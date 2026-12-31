/- A parity obstruction for simultaneous disjoint interval repairs. Pure Init.
   Two colourings of the same frozen endpoints give the same signed imbalance,
   even after changing the order and orientation of the retained fragments. -/
namespace PortBalance

def Alternates : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b = !a ∧ Alternates (b :: rest)

def delta : Bool → Int
  | false => 1
  | true => -1

def charge : List Bool → Int
  | [] => 0
  | a :: xs => delta a + charge xs

def finish (a : Bool) : List Bool → Bool
  | [] => a
  | b :: rest => finish b rest

theorem endpoints (a : Bool) (xs : List Bool) (h : Alternates (a :: xs)) :
    2 * charge (a :: xs) = delta a + delta (finish a xs) := by
  induction xs generalizing a with
  | nil => simp [charge, finish]; omega
  | cons b tail ih =>
    have hb : b = !a ∧ Alternates (b :: tail) := h
    have cancel : delta a + delta b = 0 := by
      rw [hb.1]; cases a <;> decide
    have recStep := ih b hb.2
    rw [charge, finish]
    omega

theorem common (a : Bool) (xs ys : List Bool)
    (hx : Alternates (a :: xs)) (hy : Alternates (a :: ys))
    (e : finish a xs = finish a ys) : charge (a :: xs) = charge (a :: ys) := by
  have h := endpoints a xs hx
  rw [e] at h
  have g := endpoints a ys hy
  omega

-- The unchanged part contributes the same signed charge to both paths.
-- This formulation is independent of how many ports were cut.
theorem twoBuckets (a : Bool) (xs ys : List Bool)
    (hx : Alternates (a :: xs)) (hy : Alternates (a :: ys))
    (e : finish a xs = finish a ys) (frozen : Int) (b w b' w' : Nat)
    (old : charge (a :: xs) = frozen + b - w)
    (new : charge (a :: ys) = frozen + b' - w')
    (gain : b + w < b' + w') : b + 1 ≤ b' ∧ w + 1 ≤ w' := by
  have h := common a xs ys hx hy e
  omega

#print axioms twoBuckets
end PortBalance
