import Mathlib

/-! Rectangle representations of order. The diagonal witnesses give an exact lower bound
and merging two comparable principal cuts costs exactly one spurious ordered pair. -/

namespace OrderRectangles

variable {P I : Type*} [PartialOrder P]

def covered (l r : I → Set P) (a b : P) : Prop := ∃ i, a ∈ l i ∧ b ∈ r i

/-- A sound rectangle containing two diagonal entries identifies their indices. -/
theorem diagonal_injective (l r : I → Set P) (pick : P → I)
    (hl : ∀ a, a ∈ l (pick a)) (hr : ∀ a, a ∈ r (pick a))
    (sound : ∀ a b, covered l r a b → a ≤ b) : Function.Injective pick := by
  intro a b eq
  apply le_antisymm
  · exact sound a b ⟨pick a, hl a, eq.symm ▸ hr b⟩
  · exact sound b a ⟨pick b, hl b, eq ▸ hr a⟩

theorem exact_card_lower [Fintype P] [Fintype I] (l r : I → Set P)
    (h : ∀ a b, covered l r a b ↔ a ≤ b) : Fintype.card P ≤ Fintype.card I := by
  classical
  have hd (a : P) := (h a a).2 le_rfl
  choose pick hl hr using hd
  exact Fintype.card_le_of_injective pick (diagonal_injective l r pick hl hr (fun a b => (h a b).1))

theorem principal_exact (a b : P) :
    covered (fun t : P => Set.Iic t) (fun t => Set.Ici t) a b ↔ a ≤ b := by
  constructor
  · rintro ⟨t,h,k⟩
    exact le_trans h k
  · intro h
    exact ⟨a,le_rfl,h⟩

/-- Either use one of the untouched principal cuts, or use the square on the two endpoints. -/
def merged (x y a b : P) : Prop :=
  (∃ t, t ≠ x ∧ t ≠ y ∧ a ≤ t ∧ t ≤ b) ∨
  ((a=x ∨ a=y) ∧ (b=x ∨ b=y))

theorem merged_iff (x y a b : P) (hxy : x < y) :
    merged x y a b ↔ a ≤ b ∨ (a=y ∧ b=x) := by
  classical
  constructor
  · rintro (⟨t,_,_,h,k⟩ | ⟨ha,hb⟩)
    · exact Or.inl (le_trans h k)
    · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact Or.inl le_rfl
      · exact Or.inl hxy.le
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inl le_rfl
  · rintro (hab | ⟨rfl,rfl⟩)
    · by_cases ha : a=x ∨ a=y
      · by_cases hb : b=x ∨ b=y
        · exact Or.inr ⟨ha,hb⟩
        · exact Or.inl ⟨b,fun h => hb (.inl h),fun h => hb (.inr h),hab,le_rfl⟩
      · exact Or.inl ⟨a,fun h => ha (.inl h),fun h => ha (.inr h),le_rfl,hab⟩
    · exact Or.inr ⟨Or.inr rfl,Or.inl rfl⟩

/-- The sole additional incidence is genuinely false in the original order. -/
theorem unique_false (x y a b : P) (hxy : x < y) :
    (merged x y a b ∧ ¬a≤b) ↔ a=y ∧ b=x := by
  rw [merged_iff x y a b hxy]
  constructor
  · intro ⟨h,n⟩
    exact h.resolve_left n
  · rintro ⟨rfl,rfl⟩
    exact ⟨Or.inr ⟨rfl,rfl⟩,not_le_of_gt hxy⟩

/-- Every remaining index supplies one actual rectangle. The index at the first endpoint
    takes the square on the merged pair. -/
theorem concrete_cover [DecidableEq P] (x y a b : P) (hxy : x < y) :
    covered (fun i : {t : P // t ≠ y} =>
      if i.val=x then {s | s=x ∨ s=y} else Set.Iic i.val)
      (fun i : {t : P // t ≠ y} =>
      if i.val=x then {s | s=x ∨ s=y} else Set.Ici i.val) a b ↔
    a ≤ b ∨ (a=y ∧ b=x) := by
  rw [← merged_iff x y a b hxy]
  constructor
  · rintro ⟨i,h,k⟩
    by_cases hi : i.val=x
    · exact Or.inr ⟨by simpa [hi] using h,by simpa [hi] using k⟩
    · exact Or.inl ⟨i.val,hi,i.property,by simpa [hi] using h,by simpa [hi] using k⟩
  · rintro (⟨t,h,k,h₁,h₂⟩ | ⟨h,k⟩)
    · exact ⟨⟨t,k⟩,by simpa [h] using h₁,by simpa [h] using h₂⟩
    · exact ⟨⟨x,hxy.ne⟩,by simpa using h,by simpa using k⟩

omit [PartialOrder P] in
theorem reduced_card [Fintype P] [DecidableEq P] (y : P) :
    Fintype.card {t : P // t ≠ y} = Fintype.card P - 1 := by
  simp

end OrderRectangles
