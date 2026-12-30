import compose

def mkPos (l c : Nat) : Position := { lineNumber := l, column := c }
def mkRange (l1 c1 l2 c2 : Nat) : TextRange := { start := mkPos l1 c1, end_ := mkPos l2 c2 }
def mkRep (l1 c1 l2 c2 : Nat) (t : String) : TextReplacement := { range := mkRange l1 c1 l2 c2, text := t }
def mkEdit (rs : List TextReplacement) : TextEdit := { replacements := rs }

def test1 : Bool :=
  let e1 := mkEdit [mkRep 1 1 1 2 "a"] -- Replace 1:1-1:2 with "a"
  let e2 := mkEdit [mkRep 1 1 1 2 "b"] -- Replace 1:1-1:2 (in result of e1) with "b"
  -- s = "x"
  -- e1(s) = "ax" (if range was 1:1-1:1)
  -- Wait, range 1:1-1:2 means length 1.
  -- s = "xy"
  -- e1(s) = "ay"
  -- e2("ay") = "by"
  -- compose(e1, e2) should be replace 1:1-1:2 with "b"
  let composed := e1.compose e2
  composed.replacements.length == 1 && composed.replacements.head!.text == "b"

#eval! test1

def test2 : Bool :=
  -- Insert "a" at 1:1
  let e1 := mkEdit [mkRep 1 1 1 1 "a"]
  -- Insert "b" at 1:1 (before "a")
  let e2 := mkEdit [mkRep 1 1 1 1 "b"]
  -- s = "x"
  -- e1(s) = "ax"
  -- e2("ax") = "bax"
  -- compose(e1, e2) should be insert "ba" at 1:1
  let composed := e1.compose e2
  composed.replacements.length == 1 && composed.replacements.head!.text == "ba"

#eval! test2

def test3 : Bool :=
  -- Insert "a" at 1:1
  let e1 := mkEdit [mkRep 1 1 1 1 "a"]
  -- Insert "b" at 1:2 (after "a")
  let e2 := mkEdit [mkRep 1 2 1 2 "b"]
  -- s = "x"
  -- e1(s) = "ax"
  -- e2("ax") = "abx"
  -- compose(e1, e2) should be insert "ab" at 1:1
  let composed := e1.compose e2
  composed.replacements.length == 1 && composed.replacements.head!.text == "ab"

#eval! test3

def test4 : Bool :=
  let e1 := mkEdit []
  let e2 := mkEdit [mkRep 3 2 5 6 "foo", mkRep 6 1 6 2 "bar"]
  let s := "xxyyyyxzy\nzx\ny\nz\nyzxzxy\nzx"
  -- e1 is empty, so compose should be e2 (normalized)
  let composed := e1.compose e2
  let res1 := composed.apply s
  let res2 := e2.apply s
  res1 == res2

#eval! test4

