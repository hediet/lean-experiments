import Mathlib
import Aesop
open Std

structure Position where
  lineNumber : Nat
  column : Nat
deriving Repr, DecidableEq, Inhabited

instance : Ord Position where
  compare p1 p2 :=
    if p1.lineNumber < p2.lineNumber then .lt
    else if p1.lineNumber > p2.lineNumber then .gt
    else compare p1.column p2.column

instance : LE Position where
  le p1 p2 := (compare p1 p2) != .gt

instance : LT Position where
  lt p1 p2 := (compare p1 p2) == .lt

instance : DecidableRel (· ≤ · : Position → Position → Prop) :=
  fun p1 p2 =>
    if h : compare p1 p2 != .gt then isTrue h else isFalse h

instance : DecidableRel (· < · : Position → Position → Prop) :=
  fun p1 p2 =>
    if h : compare p1 p2 == .lt then isTrue h else isFalse h

def Position.min (p1 p2 : Position) : Position := if p1 <= p2 then p1 else p2
def Position.max (p1 p2 : Position) : Position := if p1 >= p2 then p1 else p2

structure TextRange where
  start : Position
  end_ : Position
deriving Repr, DecidableEq, Inhabited

def TextRange.isEmpty (r : TextRange) : Bool := r.start == r.end_

def TextRange.plusRange (r1 r2 : TextRange) : TextRange :=
  { start := r1.start, end_ := r2.end_ }

structure TextReplacement where
  range : TextRange
  text : String
deriving Repr, DecidableEq, Inhabited

structure TextEdit where
  replacements : List TextReplacement
deriving Repr, DecidableEq, Inhabited

structure TextLength where
  lineCount : Nat
  columnCount : Nat
deriving Repr, DecidableEq, Inhabited

def TextLength.ofText (s : String) : TextLength :=
  let lines := s.split (· == '\n')
  match lines with
  | [] => { lineCount := 0, columnCount := 0 }
  | [l] => { lineCount := 0, columnCount := l.length }
  | (_ :: ls) => { lineCount := ls.length, columnCount := ls.getLast!.length }

def TextLength.addToPosition (l : TextLength) (p : Position) : Position :=
  if l.lineCount == 0 then
    { lineNumber := p.lineNumber, column := p.column + l.columnCount }
  else
    { lineNumber := p.lineNumber + l.lineCount, column := l.columnCount + 1 }

def TextLength.between (p1 p2 : Position) : TextLength :=
  if p1.lineNumber == p2.lineNumber then
    { lineCount := 0, columnCount := p2.column - p1.column }
  else
    { lineCount := p2.lineNumber - p1.lineNumber, columnCount := p2.column - 1 }

partial def String.getLineStartPos (s : String) (line : Nat) : String.Pos :=
  let rec find (idx : String.Pos) (cur : Nat) : String.Pos :=
    if cur == line then idx
    else if idx == s.endPos then idx
    else
      let c := s.get idx
      let nextIdx := s.next idx
      if c == '\n' then find nextIdx (cur + 1)
      else find nextIdx cur
  find 0 1

def String.nextn (s : String) (p : String.Pos) (n : Nat) : String.Pos :=
  match n with
  | 0 => p
  | n+1 => s.nextn (s.next p) n

def Position.toStringPos (s : String) (p : Position) : String.Pos :=
  let lineStart := s.getLineStartPos p.lineNumber
  s.nextn lineStart (p.column - 1)

def String.getValueOfRange (s : String) (r : TextRange) : String :=
  let startPos := r.start.toStringPos s
  let endPos := r.end_.toStringPos s
  s.extract startPos endPos

def String.endPosition (s : String) : Position :=
  let lines := s.split (· == '\n')
  match lines with
  | [] => { lineNumber := 1, column := 1 }
  | _ => { lineNumber := lines.length, column := lines.getLast!.length + 1 }

def TextEdit.applyLoop (s : String) (replacements : List TextReplacement) (lastEnd : Position) (acc : String) : String :=
  match replacements with
  | [] =>
    acc ++ s.getValueOfRange { start := lastEnd, end_ := s.endPosition }
  | r :: rs =>
    let gap := s.getValueOfRange { start := lastEnd, end_ := r.range.start }
    TextEdit.applyLoop s rs r.range.end_ (acc ++ gap ++ r.text)

def TextEdit.apply (e : TextEdit) (s : String) : String :=
  TextEdit.applyLoop s e.replacements { lineNumber := 1, column := 1 } ""

def TextEdit.normalize (e : TextEdit) : TextEdit :=
  let rec loop (replacements : List TextReplacement) (acc : List TextReplacement) : List TextReplacement :=
    match replacements with
    | [] => acc.reverse
    | r :: rs =>
      if r.range.isEmpty && r.text == "" then
        loop rs acc
      else
        match acc with
        | [] => loop rs [r]
        | last :: rest =>
          if last.range.end_ == r.range.start then
             let merged : TextReplacement := { range := last.range.plusRange r.range, text := last.text ++ r.text }
             loop rs (merged :: rest)
          else
             loop rs (r :: acc)
  { replacements := loop e.replacements [] }

structure ComposeState where
  edits1 : List TextReplacement
  edits2 : List TextReplacement
  lastEdit1EndS0 : Position
  headSrcRangeStart : Position
  headSrcRangeEnd : Position
  headText : Option String
  headLength : TextLength
  headHasValue : Bool
  headIsInfinite : Bool
  currentPosInS1 : Position
  resultReplacements : List TextReplacement
  consumedStartS0 : Option Position
  consumedEndS0 : Option Position
deriving Repr, Inhabited

def ComposeState.init (e1 e2 : TextEdit) : ComposeState :=
  { edits1 := e1.replacements
    edits2 := e2.replacements
    lastEdit1EndS0 := { lineNumber := 1, column := 1 }
    headSrcRangeStart := { lineNumber := 1, column := 1 }
    headSrcRangeEnd := { lineNumber := 1, column := 1 }
    headText := none
    headLength := { lineCount := 0, columnCount := 0 }
    headHasValue := false
    headIsInfinite := false
    currentPosInS1 := { lineNumber := 1, column := 1 }
    resultReplacements := []
    consumedStartS0 := none
    consumedEndS0 := none
  }

def ComposeState.ensureHead (st : ComposeState) : ComposeState :=
  if st.headHasValue then st
  else
    match st.edits1 with
    | [] => { st with headIsInfinite := true, headHasValue := true, headText := none }
    | nextEdit :: rest =>
      let nextEditStart := nextEdit.range.start
      let gapIsEmpty := st.lastEdit1EndS0 == nextEditStart

      if !gapIsEmpty then
        { st with
          headSrcRangeStart := st.lastEdit1EndS0
          headSrcRangeEnd := nextEditStart
          headText := none
          headLength := TextLength.between st.lastEdit1EndS0 nextEditStart
          headHasValue := true
          lastEdit1EndS0 := nextEditStart
        }
      else
        let nextEditEnd := nextEdit.range.end_
        { st with
          headSrcRangeStart := nextEditStart
          headSrcRangeEnd := nextEditEnd
          headText := some nextEdit.text
          headLength := TextLength.ofText nextEdit.text
          headHasValue := true
          lastEdit1EndS0 := nextEditEnd
          edits1 := rest
        }

def String.splitAtLength (s : String) (l : TextLength) : String × String :=
  let pos := l.addToPosition { lineNumber := 1, column := 1 }
  let idx := pos.toStringPos s
  (s.extract 0 idx, s.extract idx s.endPos)

def ComposeState.gapExists (st : ComposeState) : Nat :=
  match st.edits1 with
  | [] => 0
  | e :: _ => if st.lastEdit1EndS0 != e.range.start then 1 else 0

def ComposeState.measure (st : ComposeState) : Nat :=
  st.edits1.length * 4 + st.gapExists * 2 + (if st.headHasValue then 1 else 0)

theorem measure_eq_of_fields_eq (st1 st2 : ComposeState)
  (h_edits : st1.edits1 = st2.edits1)
  (h_last : st1.lastEdit1EndS0 = st2.lastEdit1EndS0)
  (h_head : st1.headHasValue = st2.headHasValue) :
  st1.measure = st2.measure := by
  unfold ComposeState.measure
  unfold ComposeState.gapExists
  simp [*]

lemma gapExists_le_1 (st : ComposeState) : st.gapExists ≤ 1 := by
  unfold ComposeState.gapExists
  split
  · simp
  · split <;> simp

theorem ensureHead_measure_decrease (st : ComposeState)
  (h_inf : (st.ensureHead).headIsInfinite = false) :
  ComposeState.measure { st.ensureHead with headHasValue := false } < ComposeState.measure st := by
  unfold ComposeState.measure
  unfold ComposeState.ensureHead
  split
  · rename_i h_true
    simp
    have h_gap : { st with headHasValue := false }.gapExists = st.gapExists := by
      unfold ComposeState.gapExists
      simp
    rw [h_gap]
    omega
  · rename_i h_false
    dsimp
    match h_edits : st.edits1 with
    | [] =>
      simp [h_edits, ComposeState.ensureHead, h_false] at h_inf
    | nextEdit :: rest =>
      by_cases h_gap_empty : st.lastEdit1EndS0 = nextEdit.range.start
      · have h_gap_st : st.gapExists = 0 := by
          unfold ComposeState.gapExists
          simp [h_edits, h_gap_empty]

        let res := { st with
          headSrcRangeStart := nextEdit.range.start
          headSrcRangeEnd := nextEdit.range.end_
          headText := some nextEdit.text
          headLength := TextLength.ofText nextEdit.text
          headHasValue := true
          lastEdit1EndS0 := nextEdit.range.end_
          edits1 := rest
        }

        simp [h_gap_empty]
        rw [h_gap_st]

        have h_le := gapExists_le_1 { res with headHasValue := false }
        change rest.length * 4 + { res with headHasValue := false }.gapExists * 2 < (rest.length + 1) * 4
        omega

      · have h_gap_st : st.gapExists = 1 := by
          unfold ComposeState.gapExists
          simp [h_edits]
          simp [h_gap_empty]

        let res := { st with
          headSrcRangeStart := st.lastEdit1EndS0
          headSrcRangeEnd := nextEdit.range.start
          headText := none
          headLength := TextLength.between st.lastEdit1EndS0 nextEdit.range.start
          headHasValue := true
          lastEdit1EndS0 := nextEdit.range.start
        }

        simp [h_gap_empty]
        rw [h_gap_st]

        have h_gap_res : { res with headHasValue := false }.gapExists = 0 := by
           unfold ComposeState.gapExists
           rw [h_edits]
           dsimp [res]
           simp

        let res' := { res with edits1 := nextEdit :: rest }
        have h_res_eq : res = res' := by
           dsimp [res, res']
           simp [h_edits]
        rw [h_res_eq] at h_gap_res

        change { res' with headHasValue := false }.gapExists < 1
        rw [h_gap_res]
        simp

def ComposeState.consumeUntil (st : ComposeState) (targetPos : Position) (mode : Bool) : ComposeState :=
  let rec loop (curr : ComposeState) : ComposeState :=
    if curr.currentPosInS1 == targetPos then curr
    else
      let st := curr.ensureHead
      if st.headIsInfinite then
        let dist := TextLength.between st.currentPosInS1 targetPos
        let rangeInS0End := dist.addToPosition st.headSrcRangeStart

        let st := if mode then
          { st with
            consumedStartS0 := st.consumedStartS0.orElse (fun _ => some st.headSrcRangeStart)
            consumedEndS0 := some rangeInS0End
          }
        else
          { st with
            headSrcRangeStart := rangeInS0End
          }

        { st with
          currentPosInS1 := targetPos
          headSrcRangeStart := rangeInS0End
        }
      else
        let headEndInS1 := st.headLength.addToPosition st.currentPosInS1
        let targetIsBeforeHeadEnd := targetPos < headEndInS1

        if targetIsBeforeHeadEnd then
          let splitLen := TextLength.between st.currentPosInS1 targetPos

          match st.headText with
          | some text =>
            let (t1, t2) := text.splitAtLength splitLen
            if mode then
               { st with
                 consumedStartS0 := st.consumedStartS0.orElse (fun _ => some st.headSrcRangeStart)
                 consumedEndS0 := some st.headSrcRangeEnd
                 headText := some t2
                 headLength := TextLength.ofText t2
                 headSrcRangeStart := st.headSrcRangeEnd
                 currentPosInS1 := targetPos
               }
            else
               let res : TextReplacement := { range := { start := st.headSrcRangeStart, end_ := st.headSrcRangeEnd }, text := t1 }
               { st with
                 resultReplacements := res :: st.resultReplacements
                 headText := some t2
                 headLength := TextLength.ofText t2
                 headSrcRangeStart := st.headSrcRangeEnd
                 currentPosInS1 := targetPos
               }
          | none =>
             let splitPos := splitLen.addToPosition st.headSrcRangeStart

             if mode then
               { st with
                 consumedStartS0 := st.consumedStartS0.orElse (fun _ => some st.headSrcRangeStart)
                 consumedEndS0 := some splitPos
                 headSrcRangeStart := splitPos
                 headLength := TextLength.between splitPos st.headSrcRangeEnd
                 currentPosInS1 := targetPos
               }
             else
               { st with
                 headSrcRangeStart := splitPos
                 headLength := TextLength.between splitPos st.headSrcRangeEnd
                 currentPosInS1 := targetPos
               }

        else
          let st := if mode then
             { st with
               consumedStartS0 := st.consumedStartS0.orElse (fun _ => some st.headSrcRangeStart)
               consumedEndS0 := some st.headSrcRangeEnd
             }
          else
             match st.headText with
             | some text =>
               let res : TextReplacement := { range := { start := st.headSrcRangeStart, end_ := st.headSrcRangeEnd }, text := text }
               { st with resultReplacements := res :: st.resultReplacements }
             | none => st

          let st := { st with
            currentPosInS1 := headEndInS1
            headHasValue := false
          }
          loop st
    termination_by curr.measure
    decreasing_by
      simp_all
      repeat split
      all_goals
        refine lt_of_eq_of_lt ?_ (ensureHead_measure_decrease curr ?_)
        · apply measure_eq_of_fields_eq _ { curr.ensureHead with headHasValue := false }
          · try cases h : curr.ensureHead.headText <;> simp_all
          · try cases h : curr.ensureHead.headText <;> simp_all
          · try cases h : curr.ensureHead.headText <;> simp_all
        · assumption
  loop st

def ComposeState.flush (curr : ComposeState) : ComposeState :=
  let st := curr.ensureHead
  if st.headIsInfinite then st
  else
    let st := match st.headText with
      | some text =>
        let res : TextReplacement := { range := { start := st.headSrcRangeStart, end_ := st.headSrcRangeEnd }, text := text }
        { st with resultReplacements := res :: st.resultReplacements }
      | none => st
    ComposeState.flush { st with headHasValue := false }
  termination_by curr.measure
  decreasing_by
    simp_all
    refine lt_of_eq_of_lt ?_ (ensureHead_measure_decrease curr ?_)
    · apply measure_eq_of_fields_eq _ { curr.ensureHead with headHasValue := false }
      · try cases h : curr.ensureHead.headText <;> simp_all
      · try cases h : curr.ensureHead.headText <;> simp_all
      · try cases h : curr.ensureHead.headText <;> simp_all
    · assumption

def ComposeState.processEdits (st : ComposeState) : ComposeState :=
  match h : st.edits2 with
  | [] => st.flush
  | r2 :: rest =>
    let st := st.consumeUntil r2.range.start false
    let st := { st with consumedStartS0 := none, consumedEndS0 := none }
    let st := st.consumeUntil r2.range.end_ true

    let st := match st.consumedStartS0 with
      | some startS0 =>
        let endS0 := st.consumedEndS0.getD startS0
        let res : TextReplacement := { range := { start := startS0, end_ := endS0 }, text := r2.text }
        { st with resultReplacements := res :: st.resultReplacements }
      | none =>
        let st := st.ensureHead
        let insertPos := st.headSrcRangeStart
        let res : TextReplacement := { range := { start := insertPos, end_ := insertPos }, text := r2.text }
        { st with resultReplacements := res :: st.resultReplacements }

    ComposeState.processEdits { st with edits2 := rest }
termination_by st.edits2.length
decreasing_by simp_all

def TextEdit.compose (e1 e2 : TextEdit) : TextEdit :=
  let e1 := e1.normalize
  let e2 := e2.normalize

  let finalState := ComposeState.processEdits (ComposeState.init e1 e2)
  let finalEdit : TextEdit := { replacements := finalState.resultReplacements.reverse }
  finalEdit.normalize

def TextRange.isValid (r : TextRange) (s : String) : Bool :=
  let lines := s.split (· == '\n')
  let checkPos (p : Position) : Bool :=
    if p.lineNumber == 0 then false
    else
      match lines[p.lineNumber - 1]? with
      | some line => p.column <= line.length + 1
      | none => false
  checkPos r.start && checkPos r.end_ && r.start <= r.end_

def TextEdit.isValid (e : TextEdit) (s : String) : Bool :=
  e.replacements.all (fun r => r.range.isValid s)

theorem compose_correct (e1 e2 : TextEdit) (s : String)
  (h1 : e1.isValid s) (h2 : e2.isValid (e1.apply s)) :
  (e1.compose e2).apply s = e2.apply (e1.apply s) := by
  sorry

def ComposeState.allReplacements (st : ComposeState) : List TextReplacement :=
  st.resultReplacements.reverse ++
  (if st.headHasValue then
    match st.headText with
    | some t => [{ range := { start := st.headSrcRangeStart, end_ := st.headSrcRangeEnd }, text := t }]
    | none => []
   else []) ++
  st.edits1

def ComposeState.toTextEdit (st : ComposeState) : TextEdit :=
  { replacements := st.allReplacements }

def ComposeState.invariant (st : ComposeState) (e1 : TextEdit) (processed_e2 : List TextReplacement) (s : String) : Prop :=
  st.toTextEdit.apply s = (TextEdit.mk processed_e2).apply (e1.apply s)

theorem flush_adds_edits (st : ComposeState) (h_head : st.headHasValue = false) (h_inf : st.headIsInfinite = false) :
  st.flush.resultReplacements = st.edits1.reverse ++ st.resultReplacements := by
  let m := st.measure
  induction m using Nat.strong_induction_on generalizing st
  rename_i n ih
  rw [ComposeState.flush]
  let st_ens := st.ensureHead
  have h_ens_def : st_ens = st.ensureHead := rfl

  match h_edits : st.edits1 with
  | [] =>
    simp [ComposeState.ensureHead, h_head, h_edits]
  | nextEdit :: rest =>
    by_cases h_gap : st.lastEdit1EndS0 = nextEdit.range.start
    · -- Gap is empty
      simp [ComposeState.ensureHead, h_head, h_edits, h_gap]
      simp [h_inf]
      simp
      let st_next := { st with
          headSrcRangeStart := nextEdit.range.start,
          headSrcRangeEnd := nextEdit.range.end_,
          headText := some nextEdit.text,
          headLength := TextLength.ofText nextEdit.text,
          headHasValue := true,
          lastEdit1EndS0 := nextEdit.range.end_,
          edits1 := rest
        }
      let st_next_no_head := { st_next with headHasValue := false }

      have h_meas : st_next_no_head.measure < n := by
        rw [← (show st.measure = n from rfl)]
        apply ensureHead_measure_decrease
        simp [ComposeState.ensureHead, h_head, h_edits, h_gap, h_inf]

      have h_inf_next : st_next_no_head.headIsInfinite = false := by
        simp [st_next, st_next_no_head, h_inf]

      specialize ih st_next_no_head.measure h_meas st_next_no_head rfl h_inf_next

      change st_next_no_head.flush.resultReplacements = _
      rw [ih]
      simp [st_next_no_head, st_next]
      rw [List.reverse_cons]
      simp
    · -- Gap is not empty
      simp [ComposeState.ensureHead, h_head, h_edits, h_gap]
      simp [h_inf]
      let st_next := { st with
          headSrcRangeStart := st.lastEdit1EndS0,
          headSrcRangeEnd := nextEdit.range.start,
          headText := none,
          headLength := TextLength.between st.lastEdit1EndS0 nextEdit.range.start,
          headHasValue := true,
          lastEdit1EndS0 := nextEdit.range.start
        }
      let st_next_no_head := { st_next with headHasValue := false }

      have h_meas : st_next_no_head.measure < n := by
        rw [← (show st.measure = n from rfl)]
        apply ensureHead_measure_decrease
        simp [ComposeState.ensureHead, h_head, h_edits, h_gap, h_inf]

      have h_inf_next : st_next_no_head.headIsInfinite = false := by
        simp [st_next, st_next_no_head, h_inf]

      specialize ih st_next_no_head.measure h_meas st_next_no_head rfl h_inf_next

      change st_next_no_head.flush.resultReplacements = _
      rw [ih]
      simp [st_next_no_head, st_next]

theorem flush_equiv_allReplacements (st : ComposeState) (h_inf : st.headIsInfinite = false) :
  st.flush.resultReplacements.reverse = st.allReplacements := by
  unfold ComposeState.allReplacements
  by_cases h_head : st.headHasValue = true
  · rw [ComposeState.flush]
    simp [ComposeState.ensureHead, h_head]
    simp [h_inf]

    let st_next := { st with headHasValue := false }
    have h_inf_next : st_next.headIsInfinite = false := by simp [st_next, h_inf]

    cases h_text : st.headText
    · simp [h_text]
      rw [flush_adds_edits st_next rfl h_inf_next]
      simp [st_next]
    · rename_i text
      simp [h_text]
      rw [flush_adds_edits st_next rfl h_inf_next]
      simp [st_next]
      rw [List.reverse_cons]
      simp
  · have h_head_false : st.headHasValue = false := by simp [h_head]
    rw [flush_adds_edits st h_head_false h_inf]
    simp [h_head_false]
    rw [List.reverse_append]
    simp

lemma apply_split_edit (r : TextRange) (t1 t2 : String) (s : String) :
  (TextEdit.mk [{ range := r, text := t1 ++ t2 }]).apply s =
  (TextEdit.mk [{ range := r, text := t1 }, { range := { start := r.end_, end_ := r.end_ }, text := t2 }]).apply s := by
  unfold TextEdit.apply
  unfold TextEdit.applyLoop
  simp
  let endPos := s.endPosition
  let gap1 := s.getValueOfRange { start := { lineNumber := 1, column := 1 }, end_ := r.start }
  let gap2 := s.getValueOfRange { start := r.end_, end_ := r.end_ }
  let tail := s.getValueOfRange { start := r.end_, end_ := endPos }
  have h_gap2 : gap2 = "" := by
    simp [gap2, String.getValueOfRange]
    exact String.extract_eq_empty (Position.toStringPos s r.end_)
  rw [h_gap2]
  simp
  rw [String.append_assoc]

lemma applyLoop_cons_cons_equiv_cons (post : List TextReplacement) (lastEnd : Position) (acc : String) (r : TextRange) (t1 t2 : String) (s : String) :
  TextEdit.applyLoop s ([{ range := r, text := t1 }, { range := { start := r.end_, end_ := r.end_ }, text := t2 }] ++ post) lastEnd acc =
  TextEdit.applyLoop s ([{ range := r, text := t1 ++ t2 }] ++ post) lastEnd acc := by
  unfold TextEdit.applyLoop
  simp
  let gap1 := s.getValueOfRange { start := lastEnd, end_ := r.start }
  let gap2 := s.getValueOfRange { start := r.end_, end_ := r.end_ }
  have h_gap2 : gap2 = "" := by
    simp [gap2, String.getValueOfRange]
    exact String.extract_eq_empty (Position.toStringPos s r.end_)
  rw [h_gap2]
  simp
  rw [String.append_assoc]

lemma applyLoop_append_cons_cons_equiv_cons (pre post : List TextReplacement) (lastEnd : Position) (acc : String) (r : TextRange) (t1 t2 : String) (s : String) :
  TextEdit.applyLoop s (pre ++ [{ range := r, text := t1 }, { range := { start := r.end_, end_ := r.end_ }, text := t2 }] ++ post) lastEnd acc =
  TextEdit.applyLoop s (pre ++ [{ range := r, text := t1 ++ t2 }] ++ post) lastEnd acc := by
  induction pre generalizing lastEnd acc
  · simp
    apply applyLoop_cons_cons_equiv_cons
  · rename_i head tail ih
    simp [TextEdit.applyLoop]
    simp only [List.append_assoc, List.singleton_append, List.cons_append] at ih
    rw [ih]

lemma apply_cons_cons_equiv_cons (pre post : List TextReplacement) (r : TextRange) (t1 t2 : String) (s : String) :
  (TextEdit.mk (pre ++ [{ range := r, text := t1 }, { range := { start := r.end_, end_ := r.end_ }, text := t2 }] ++ post)).apply s =
  (TextEdit.mk (pre ++ [{ range := r, text := t1 ++ t2 }] ++ post)).apply s := by
  unfold TextEdit.apply
  apply applyLoop_append_cons_cons_equiv_cons

lemma consumeUntil_false_preserves_semantics (st : ComposeState) (target : Position) (s : String)
  (h_valid : st.headIsInfinite → st.headText = none)
  (h_valid_inf : st.headIsInfinite → st.headHasValue = true) :
  (TextEdit.mk (st.consumeUntil target false).allReplacements).apply s = (TextEdit.mk st.allReplacements).apply s := by
  let m := st.measure
  induction m using Nat.strong_induction_on generalizing st
  rename_i n ih
  rw [ComposeState.consumeUntil]

  by_cases h_pos : st.currentPosInS1 = target
  · simp [h_pos]
  · simp [h_pos]
    let st_ens := st.ensureHead
    have h_ens_def : st_ens = st.ensureHead := rfl

    have h_text_none_if_inf : st_ens.headIsInfinite → st_ens.headText = none := by
      intro h_inf_ens
      unfold ComposeState.ensureHead at h_ens_def
      by_cases h_val : st.headHasValue
      · rw [h_val] at h_ens_def
        simp at h_ens_def
        rw [← h_ens_def] at h_inf_ens
        rw [← h_ens_def]
        apply h_valid h_inf_ens
      · rw [h_val] at h_ens_def
        simp at h_ens_def
        split at h_ens_def
        · rw [← h_ens_def]
          rfl
        · rw [← h_ens_def] at h_inf_ens
          simp at h_inf_ens
          have h_inf_st : st.headIsInfinite = true := h_inf_ens
          have h_val_st := h_valid_inf h_inf_st
          contradiction

    by_cases h_inf : st_ens.headIsInfinite
    · simp [h_inf]
      have h_text_none := h_text_none_if_inf h_inf
      cases h_text : st_ens.headText
      · simp [h_text]
        rw [← ensureHead_preserves_allReplacements st]
        simp [ComposeState.allReplacements, h_text]
      · rw [h_text] at h_text_none
        contradiction

    · simp [h_inf]
      let headEndInS1 := st_ens.headLength.addToPosition st_ens.currentPosInS1
      by_cases h_before : target < headEndInS1
      · simp [h_before]
        cases h_text : st_ens.headText
        · rename_i text
          simp [h_text]
          rw [← ensureHead_preserves_allReplacements st]
          simp [ComposeState.allReplacements, h_text]
          rw [List.reverse_cons]
          simp
          apply apply_cons_cons_equiv_cons
        · simp [h_text]
          rw [← ensureHead_preserves_allReplacements st]
          simp [ComposeState.allReplacements, h_text]
      · simp [h_before]
        cases h_text : st_ens.headText
        · rename_i text
          simp [h_text]
          rw [ih]
          · rw [← ensureHead_preserves_allReplacements st]
            simp [ComposeState.allReplacements, h_text]
            rw [List.reverse_cons]
            simp
          · apply ensureHead_measure_decrease
            simp [h_inf]
          · simp [h_inf]
          · simp [h_inf]
        · simp [h_text]
          rw [ih]
          · rw [← ensureHead_preserves_allReplacements st]
            simp [ComposeState.allReplacements, h_text]
          · apply ensureHead_measure_decrease
            simp [h_inf]
          · simp [h_inf]
          · simp [h_inf]

lemma apply_split_edit (r : TextRange) (t1 t2 : String) (s : String) :
  (TextEdit.mk [{ range := r, text := t1 ++ t2 }]).apply s =
  (TextEdit.mk [{ range := r, text := t1 }, { range := { start := r.end_, end_ := r.end_ }, text := t2 }]).apply s := by
  unfold TextEdit.apply
  unfold TextEdit.applyLoop
  simp
  let endPos := s.endPosition
  let gap1 := s.getValueOfRange { start := { lineNumber := 1, column := 1 }, end_ := r.start }
  let gap2 := s.getValueOfRange { start := r.end_, end_ := r.end_ }
  let tail := s.getValueOfRange { start := r.end_, end_ := endPos }
  have h_gap2 : gap2 = "" := by
    simp [gap2, String.getValueOfRange]
    rfl
  rw [h_gap2]
  simp
  rw [String.append_assoc]

lemma applyLoop_cons_cons_equiv_cons (post : List TextReplacement) (lastEnd : Position) (acc : String) (r : TextRange) (t1 t2 : String) (s : String) :
  TextEdit.applyLoop s ([{ range := r, text := t1 }, { range := { start := r.end_, end_ := r.end_ }, text := t2 }] ++ post) lastEnd acc =
  TextEdit.applyLoop s ([{ range := r, text := t1 ++ t2 }] ++ post) lastEnd acc := by
  unfold TextEdit.applyLoop
  simp
  let gap1 := s.getValueOfRange { start := lastEnd, end_ := r.start }
  let gap2 := s.getValueOfRange { start := r.end_, end_ := r.end_ }
  have h_gap2 : gap2 = "" := by
    simp [gap2, String.getValueOfRange]
    rfl
  rw [h_gap2]
  simp
  rw [String.append_assoc]

lemma applyLoop_append_cons_cons_equiv_cons (pre post : List TextReplacement) (lastEnd : Position) (acc : String) (r : TextRange) (t1 t2 : String) (s : String) :
  TextEdit.applyLoop s (pre ++ [{ range := r, text := t1 }, { range := { start := r.end_, end_ := r.end_ }, text := t2 }] ++ post) lastEnd acc =
  TextEdit.applyLoop s (pre ++ [{ range := r, text := t1 ++ t2 }] ++ post) lastEnd acc := by
  induction pre generalizing lastEnd acc
  · simp
    apply applyLoop_cons_cons_equiv_cons
  · rename_i head tail ih
    simp [TextEdit.applyLoop]
    rw [ih]

lemma apply_cons_cons_equiv_cons (pre post : List TextReplacement) (r : TextRange) (t1 t2 : String) (s : String) :
  (TextEdit.mk (pre ++ [{ range := r, text := t1 }, { range := { start := r.end_, end_ := r.end_ }, text := t2 }] ++ post)).apply s =
  (TextEdit.mk (pre ++ [{ range := r, text := t1 ++ t2 }] ++ post)).apply s := by
  unfold TextEdit.apply
  apply applyLoop_append_cons_cons_equiv_cons

lemma ensureHead_preserves_allReplacements (st : ComposeState) :
  st.ensureHead.allReplacements = st.allReplacements := by
  unfold ComposeState.ensureHead
  by_cases h_head : st.headHasValue
  · simp [h_head]
  · simp [h_head]
    match h_edits : st.edits1 with
    | [] =>
      simp [ComposeState.allReplacements, h_head, h_edits]
    | nextEdit :: rest =>
      by_cases h_gap : st.lastEdit1EndS0 = nextEdit.range.start
      · simp [h_gap]
        simp [ComposeState.allReplacements, h_head, h_edits]
        have h_eq : [{ range := { start := nextEdit.range.start, end_ := nextEdit.range.end_ }, text := nextEdit.text }] = [nextEdit] := by
          cases nextEdit
          simp
        rw [h_eq]
        rfl
      · simp [h_gap]
        simp [ComposeState.allReplacements, h_head, h_edits]

lemma consumeUntil_false_preserves_semantics (st : ComposeState) (target : Position) (s : String)
  (h_valid : st.headIsInfinite → st.headText = none)
  (h_valid_inf : st.headIsInfinite → st.headHasValue = true) :
  (TextEdit.mk (st.consumeUntil target false).allReplacements).apply s = (TextEdit.mk st.allReplacements).apply s := by
  let m := st.measure
  induction m using Nat.strong_induction_on generalizing st
  rename_i n ih
  rw [ComposeState.consumeUntil]

  by_cases h_pos : st.currentPosInS1 = target
  · simp [h_pos]
  · simp [h_pos]
    let st_ens := st.ensureHead
    have h_ens_def : st_ens = st.ensureHead := rfl

    have h_text_none_if_inf : st_ens.headIsInfinite → st_ens.headText = none := by
      intro h_inf_ens
      unfold ComposeState.ensureHead at h_ens_def
      by_cases h_val : st.headHasValue
      · rw [h_val] at h_ens_def
        simp at h_ens_def
        rw [← h_ens_def] at h_inf_ens
        rw [← h_ens_def]
        apply h_valid h_inf_ens
      · rw [h_val] at h_ens_def
        simp at h_ens_def
        split at h_ens_def
        · rw [← h_ens_def]
          rfl
        · rw [← h_ens_def] at h_inf_ens
          simp at h_inf_ens
          have h_inf_st : st.headIsInfinite = true := h_inf_ens
          have h_val_st := h_valid_inf h_inf_st
          contradiction

    by_cases h_inf : st_ens.headIsInfinite
    · simp [h_inf]
      have h_text_none := h_text_none_if_inf h_inf
      cases h_text : st_ens.headText
      · simp [h_text]
        rw [← ensureHead_preserves_allReplacements st]
        simp [ComposeState.allReplacements, h_text]
      · rw [h_text] at h_text_none
        contradiction

    · simp [h_inf]
      let headEndInS1 := st_ens.headLength.addToPosition st_ens.currentPosInS1
      by_cases h_before : target < headEndInS1
      · simp [h_before]
        cases h_text : st_ens.headText
        · rename_i text
          simp [h_text]
          rw [← ensureHead_preserves_allReplacements st]
          simp [ComposeState.allReplacements, h_text]
          rw [List.reverse_cons]
          simp
          apply apply_cons_cons_equiv_cons
        · simp [h_text]
          rw [← ensureHead_preserves_allReplacements st]
          simp [ComposeState.allReplacements, h_text]
      · simp [h_before]
        cases h_text : st_ens.headText
        · rename_i text
          simp [h_text]
          rw [ih]
          · rw [← ensureHead_preserves_allReplacements st]
            simp [ComposeState.allReplacements, h_text]
            rw [List.reverse_cons]
            simp
          · apply ensureHead_measure_decrease
            simp [h_inf]
          · simp [h_inf]
          · simp [h_inf]
        · simp [h_text]
          rw [ih]
          · rw [← ensureHead_preserves_allReplacements st]
            simp [ComposeState.allReplacements, h_text]
          · apply ensureHead_measure_decrease
            simp [h_inf]
          · simp [h_inf]
          · simp [h_inf]
