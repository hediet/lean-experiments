import compose

def mkPos (l c : Nat) : Position := { lineNumber := l, column := c }
def mkRange (l1 c1 l2 c2 : Nat) : TextRange := { start := mkPos l1 c1, end_ := mkPos l2 c2 }
def mkRep (l1 c1 l2 c2 : Nat) (t : String) : TextReplacement := { range := mkRange l1 c1 l2 c2, text := t }
def mkEdit (rs : List TextReplacement) : TextEdit := { replacements := rs }

def e1 := mkEdit [
  mkRep 1 6 3 5 "b",
  mkRep 4 5 6 5 "",
  mkRep 6 5 7 6 ""
]

def e2 := mkEdit [
  mkRep 1 4 1 9 "",
  mkRep 2 6 3 4 "",
  mkRep 3 7 4 5 "c"
]

def s := ""

def debugTest : Bool :=
  let e1 := e1.normalize
  let e2 := e2.normalize
  let res1 := (e1.compose e2).apply s
  let res2 := e2.apply (e1.apply s)
  if res1 != res2 then
    dbg_trace s!"res1: {res1}"
    dbg_trace s!"res2: {res2}"
    false
  else
    true

#eval debugTest
