import Std.Tactic

namespace ResidualPairs

structure Tile where
  weight : Nat
  resident : Bool
  left : Bool
  right : Bool

def pay (w : Nat) (d : Bool) := if d then w else 0
def residual (t : Tile) (b : Bool) := b && !t.resident
def separate (t : Tile) := pay t.weight (residual t t.left) + pay t.weight (residual t t.right)
def joined (t : Tile) := pay t.weight (residual t (t.left || t.right))
def credit (t : Tile) := pay t.weight (residual t (t.left && t.right))

theorem tile_balance (t : Tile) : joined t + credit t = separate t := by
  obtain ⟨w,r,a,b⟩ := t
  cases r <;> cases a <;> cases b <;> simp [joined, credit, separate, pay, residual]

def total (cost : Tile → Nat) (rows : List Tile) := (rows.map cost).sum

theorem schedule_balance (rows : List Tile) :
    total joined rows + total credit rows = total separate rows := by
  induction rows with
  | nil => rfl
  | cons t ts ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    have h := tile_balance t
    omega

theorem matching_order (xs ys : List Tile)
    (h : total separate xs = total separate ys) :
    total joined xs ≤ total joined ys ↔ total credit ys ≤ total credit xs := by
  have hx := schedule_balance xs
  have hy := schedule_balance ys
  omega

theorem waiting_price (xs ys : List Tile) (p q : Nat)
    (h : total separate xs = total separate ys) :
    total joined xs + p ≤ total joined ys + q ↔
      total credit ys + p ≤ total credit xs + q := by
  have hx := schedule_balance xs
  have hy := schedule_balance ys
  omega

theorem resident_credit (w : Nat) (l r : Bool) :
    credit ⟨w,true,l,r⟩ = 0 := by cases l <;> cases r <;> rfl

theorem disjoint_credit (w : Nat) (s : Bool) :
    credit ⟨w,s,true,false⟩ = 0 := by cases s <;> rfl

theorem two_demands_one_read (w : Nat) :
    joined ⟨w,false,true,true⟩ = w ∧ separate ⟨w,false,true,true⟩ = w+w := by
  exact ⟨rfl, rfl⟩

-- An optimum for pairs AB and CD can strictly reverse under a physical change of residency.
-- Four requests use x, xy, z, and zy. Their common byte weights are x=5, y=3, z=2.
def creditsABCD (xResident : Bool) :=
  credit ⟨5,xResident,true,true⟩ + credit ⟨2,false,true,true⟩
def creditsBD := credit ⟨3,false,true,true⟩
theorem strict_switch :
    creditsBD < creditsABCD false ∧ creditsABCD true < creditsBD := by decide

end ResidualPairs
