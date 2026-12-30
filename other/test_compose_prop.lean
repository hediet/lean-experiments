import compose
import Plausible

open Plausible
open Plausible.Gen

-- Shrinkable instances

instance : Shrinkable Position where
  shrink p :=
    let shrinkLine := Shrinkable.shrink p.lineNumber
    let shrinkCol := Shrinkable.shrink p.column
    (shrinkLine.map fun l => { p with lineNumber := l }).append
    (shrinkCol.map fun c => { p with column := c })

instance : Arbitrary Position where
  arbitrary := do
    let l ← choose Nat 1 10 (by decide)
    let c ← choose Nat 1 10 (by decide)
    return { lineNumber := l, column := c }

instance : Shrinkable TextRange where
  shrink r := []

instance : Shrinkable TextReplacement where
  shrink r :=
    (Shrinkable.shrink r.range).map (fun rng => { r with range := rng }) ++
    (Shrinkable.shrink r.text).map (fun t => { r with text := t })

instance : Shrinkable TextEdit where
  shrink e := Shrinkable.shrink e.replacements |>.map fun rs => { replacements := rs }

-- Generator

partial def genSortedRangesPartial (n : Nat) : Gen (List TextRange) := do
  let rec step (lastPos : Position) (count : Nat) : Gen (List TextRange) := do
    if count == 0 then return []
    else
      let gapLines ← choose Nat 0 2 (by decide)
      let gapCols ← choose Nat 0 5 (by decide)
      let startPos :=
        if gapLines.val == 0 then { lastPos with column := lastPos.column + gapCols.val }
        else { lineNumber := lastPos.lineNumber + gapLines.val, column := 1 + gapCols.val }

      let lenLines ← choose Nat 0 2 (by decide)
      let lenCols ← choose Nat 0 5 (by decide)
      let endPos :=
        if lenLines.val == 0 then { startPos with column := startPos.column + lenCols.val }
        else { lineNumber := startPos.lineNumber + lenLines.val, column := 1 + lenCols.val }

      let r := { start := startPos, end_ := endPos }
      let rest ← step endPos (count - 1)
      return r :: rest
  step { lineNumber := 1, column := 1 } n

instance : Arbitrary TextEdit where
  arbitrary := do
    let n ← choose Nat 0 3 (by decide)
    let ranges ← genSortedRangesPartial n
    let replacements ← ranges.mapM fun r => do
      let chars := ['a', 'b', 'c', '\n']
      let textList ← listOf (elements chars (by decide))
      let text := String.mk textList
      return { range := r, text := text : TextReplacement }
    return { replacements := replacements }

-- Property

def compose_correct_prop (e1 e2 : TextEdit) (s : String) : Bool :=
  let e1 := e1.normalize
  let e2 := e2.normalize
  let res1 := (e1.compose e2).apply s
  let res2 := e2.apply (e1.apply s)
  res1 == res2

-- Custom string generator

def simpleStringGen : Gen String := do
  let chars := ['x', 'y', 'z', '\n']
  let textList ← listOf (elements chars (by decide))
  return String.mk textList

structure SimpleString where
  val : String
deriving Repr

instance : Shrinkable SimpleString where
  shrink s := (Shrinkable.shrink s.val).map SimpleString.mk

instance : Arbitrary SimpleString where
  arbitrary := SimpleString.mk <$> simpleStringGen

instance : SampleableExt TextEdit := SampleableExt.mkSelfContained Arbitrary.arbitrary
instance : SampleableExt SimpleString := SampleableExt.mkSelfContained Arbitrary.arbitrary

def compose_correct_prop_wrapper_bool (e1 e2 : TextEdit) (s : SimpleString) : Bool :=
  if e1.isValid s.val && e2.isValid (e1.apply s.val) then
    compose_correct_prop e1 e2 s.val
  else
    true

#eval! Testable.check (∀ (e1 e2 : TextEdit) (s : SimpleString), compose_correct_prop_wrapper_bool e1 e2 s = true)
