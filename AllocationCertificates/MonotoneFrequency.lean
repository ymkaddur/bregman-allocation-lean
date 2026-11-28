import Mathlib

/-!
# Frequency in monotone families: the excess over one half is the swing count

A family `F` of subsets of a finite set of producers is *monotone* (up-closed) when adding a
producer to a member keeps it a member. This is the shape of the family of *sufficient*
selections: if `S` meets every obligation, so does every `T ⊇ S`. Monotone families are
union-closed, so Frankl's question (is some element in at least half of the members?) can be
asked for them, but there it has a trivial and uninformative answer.

* `card_mem_eq` (**exact identity**): for every producer `p`,
  `#{S ∈ F : p ∈ S} = #{S ∈ F : p ∉ S} + #swing(p)`, where `swing(p)` is the set of selections
  `S ∌ p` that are insufficient but become sufficient when `p` is added (the selections for
  which `p` is *pivotal*, as in the Banzhaf index).
* `abundant`: hence every producer lies in at least half of the members. Frequency therefore
  cannot tell useful producers from useless ones.
* `half_of_never_pivotal`: a producer that is never pivotal lies in *exactly* half of the
  members.
* `budget_breaks_frequency` (**refutation**): imposing a budget destroys this. With three
  producers, every non-empty selection sufficient and a budget of one producer, each producer
  lies in one of the three affordable sufficient selections, fewer than half, and the affordable
  family is not union-closed.
-/

namespace MonotoneFrequency

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family of selections is monotone (up-closed). -/
def UpClosed (F : Finset (Finset α)) : Prop :=
  ∀ S ∈ F, ∀ T : Finset α, S ⊆ T → T ∈ F

/-- Selections avoiding `p` that are not in `F` but enter `F` once `p` is added. -/
def swing (F : Finset (Finset α)) (p : α) : Finset (Finset α) :=
  univ.filter fun S => p ∉ S ∧ S ∉ F ∧ insert p S ∈ F

/-- Adding `p` is a bijection from the selections avoiding `p` that become members to the
members containing `p`. -/
theorem card_mem_eq_card_insert (F : Finset (Finset α)) (p : α) :
    (F.filter (p ∈ ·)).card = (univ.filter fun S => p ∉ S ∧ insert p S ∈ F).card := by
  refine Finset.card_nbij' (fun T => T.erase p) (fun S => insert p S) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq] at hT
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_erase, ne_eq,
      not_true_eq_false, false_and, not_false_eq_true, insert_erase hT.2, hT.1]
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS
    simp only [coe_filter, Set.mem_ofPred_eq, mem_insert_self, and_true, hS.2]
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq] at hT
    exact insert_erase hT.2
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS
    exact erase_insert hS.1

/-- **Exact identity.** In a monotone family, the members containing `p` outnumber those
avoiding `p` by exactly the number of selections for which `p` is pivotal. -/
theorem card_mem_eq {F : Finset (Finset α)} (hF : UpClosed F) (p : α) :
    (F.filter (p ∈ ·)).card = (F.filter (p ∉ ·)).card + (swing F p).card := by
  rw [card_mem_eq_card_insert]
  set s := univ.filter fun S : Finset α => p ∉ S ∧ insert p S ∈ F
  have h₁ : s.filter (· ∈ F) = F.filter (p ∉ ·) := by
    ext S
    simp only [s, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hp, -⟩, hS⟩
      exact ⟨hS, hp⟩
    · rintro ⟨hS, hp⟩
      exact ⟨⟨hp, hF S hS _ (subset_insert p S)⟩, hS⟩
  have h₂ : s.filter (· ∉ F) = swing F p := by
    ext S
    simp only [s, swing, mem_filter, mem_univ, true_and]
    tauto
  rw [← h₁, ← h₂, card_filter_add_card_filter_not]

/-- **Every producer is abundant** in a monotone family. -/
theorem abundant {F : Finset (Finset α)} (hF : UpClosed F) (p : α) :
    F.card ≤ 2 * (F.filter (p ∈ ·)).card := by
  have h := card_mem_eq hF p
  have hsplit := card_filter_add_card_filter_not (s := F) (p := fun S => p ∈ S)
  omega

/-- The frequency excess is the swing count: `2·#{S ∈ F : p ∈ S} = #F + #swing(p)`. -/
theorem two_mul_card_mem {F : Finset (Finset α)} (hF : UpClosed F) (p : α) :
    2 * (F.filter (p ∈ ·)).card = F.card + (swing F p).card := by
  have h := card_mem_eq hF p
  have hsplit := card_filter_add_card_filter_not (s := F) (p := fun S => p ∈ S)
  omega

/-- A producer that is never pivotal lies in exactly half of the members. -/
theorem half_of_never_pivotal {F : Finset (Finset α)} (hF : UpClosed F) {p : α}
    (hp : swing F p = ∅) : 2 * (F.filter (p ∈ ·)).card = F.card := by
  rw [two_mul_card_mem hF p, hp, card_empty, add_zero]

/-- The family of non-empty selections of three producers (every producer suffices alone). -/
def anyProducer : Finset (Finset (Fin 3)) := univ.filter fun S => S.Nonempty

theorem anyProducer_upClosed : UpClosed anyProducer := by
  intro S hS T hST
  simp only [anyProducer, mem_filter, mem_univ, true_and] at hS ⊢
  exact hS.mono hST

/-- **Refutation under a budget.** Keeping only the affordable sufficient selections (at most
one producer) leaves three members, and every producer lies in only one of them; the
affordable family is not union-closed. -/
theorem budget_breaks_frequency :
    let B := anyProducer.filter fun S => S.card ≤ 1
    B.card = 3 ∧ (∀ p : Fin 3, 2 * (B.filter (p ∈ ·)).card < B.card) ∧
      ¬ (∀ S ∈ B, ∀ T ∈ B, S ∪ T ∈ B) := by
  decide

end MonotoneFrequency
