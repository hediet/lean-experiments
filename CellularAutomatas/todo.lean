import Mathlib
import CellularAutomatas.defs
import CellularAutomatas.common
import CellularAutomatas.find_some
import CellularAutomatas.ca


variable [A: Alphabet]

def ProductAlphabet (a b: Alphabet) : Alphabet where
  α := (a.α × b.α)
  fin := sorry

structure OCellAutomata extends LCellAutomata where
  Γ: Alphabet
  o: @Word A → @Word Γ
  C: @tCellAutomata (ProductAlphabet A Γ)

def zip (w1: @Word A) (w2: @Word Γ): @Word (ProductAlphabet A Γ) :=
  List.zipWith (·,·) w1 w2

def OCellAutomata.L (C: @OCellAutomata A): Language α := fun w =>
  (zip w (C.o w)) ∈ @C.C.L (ProductAlphabet A C.Γ)




/-







--instance : Fintype { w: List α | w.length = n } where
--  elems := (Fintype.elems (Vector α n)).image (λ v => ⟨v.toList, by simp⟩)







noncomputable def t_max' [DefinesTime CA] (ca: CA) (h: halts ca) (n: ℕ): ℕ :=
  (t_max ca n).get (by simp_all[h, halts, Option.isSome_iff_ne_none])

def OCA_L { β: Type u } [Coe β CellAutomata] (set: Set β): Set β :=
  fun ca => ca ∈ set ∧ CellAutomata.left_independent ca

def OCA_R { β: Type u } [Coe β CellAutomata] (set: Set β): Set β :=
  fun ca => ca ∈ set ∧ CellAutomata.right_independent ca








theorem OCA_L_equiv_FCA: ℒ (FCellAutomatas) = ℒ (FCellAutomatas |> OCA_L) := sorry

-- Open problems!
theorem X: ℒ (RT) ≠ ℒ (FCellAutomatas |> t⦃ 2 * n ⦄) := sorry

-/
