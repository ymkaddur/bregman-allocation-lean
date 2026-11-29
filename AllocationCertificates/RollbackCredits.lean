import Mathlib.Tactic

/-! Byte costs for exact one-step proposals, delayed verification and rollback. -/
namespace RollbackCredits

/-- The counts refer to histories for which these marginal costs are fixed. -/
structure Account where
  accepted : ℤ
  rejected : ℤ
  current : ℤ
  proposedTail : ℤ
  otherTail : ℤ
  joint : ℤ
  replay : ℤ
  draft : ℤ

def serial (x : Account) : ℤ :=
  x.accepted * (x.current + x.proposedTail) + x.rejected * (x.current + x.otherTail)

def speculative (x : Account) : ℤ :=
  (x.accepted + x.rejected) * (x.joint + x.draft) + x.rejected * x.replay

/-- The third term accounts for speculative data that remain useful after rejection. -/
def credit (x : Account) : ℤ :=
  (x.accepted + x.rejected) * (x.current + x.proposedTail - x.joint - x.draft)
  - x.rejected * x.proposedTail + x.rejected * (x.otherTail - x.replay)

theorem balance (x : Account) : speculative x + credit x = serial x := by
  unfold speculative credit serial
  ring

theorem beneficial_iff (x : Account) : speculative x < serial x ↔ 0 < credit x := by
  have h := balance x
  omega

theorem equal_target_order (x y : Account) (h : serial x = serial y) :
    speculative x < speculative y ↔ credit y < credit x := by
  have hx := balance x
  have hy := balance y
  omega

theorem fixed_fallback (x : Account) (h : x.replay = x.otherTail) :
    credit x = (x.accepted + x.rejected) * (x.current + x.proposedTail - x.joint - x.draft)
      - x.rejected * x.proposedTail := by
  simp [credit, h]

theorem price_of_full_rollback (x : Account) (h : 0 ≤ x.rejected) (d : ℤ) (hd : 0 ≤ d) :
    speculative x ≤ speculative { x with replay := x.replay + d } := by
  simp only [speculative]
  have hn := mul_nonneg h hd
  nlinarith

theorem pooled_balance (rows : List Account) :
    (rows.map speculative).sum + (rows.map credit).sum = (rows.map serial).sum := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := balance x
    omega

/-- The root asks for x and y (weights 2 and 5). H asks for x and z (2 and 2);
L asks for y. H occurs three times and L once. -/
def coldH : Account := ⟨3, 1, 7, 4, 5, 9, 5, 0⟩
def coldL : Account := ⟨1, 3, 7, 5, 4, 7, 4, 0⟩
def residentH : Account := ⟨3, 1, 2, 4, 0, 4, 0, 0⟩
def residentL : Account := ⟨1, 3, 2, 0, 4, 2, 4, 0⟩

theorem less_likely_can_win :
    serial coldH = 45 ∧ serial coldL = 45 ∧ speculative coldH = 41 ∧ speculative coldL = 40 := by decide

theorem residency_reverses_choice :
    speculative coldL < speculative coldH ∧
    speculative residentH < speculative residentL ∧ serial residentH = serial residentL := by decide

/-- A verifier may append provisional writes if each layer truncates to its own old length. -/
theorem truncate_append {α : Type*} (prior provisional : List α) :
    (prior ++ provisional).take prior.length = prior := by
  induction prior with
  | nil => rfl
  | cons x xs ih => simp [ih]

end RollbackCredits
