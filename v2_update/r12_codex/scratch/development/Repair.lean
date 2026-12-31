import Init
/- A necessary test for repairing a union of translation lines by two
   arbitrary words. Each of the seven moving coordinates runs through F5.
   A centre has only seven matches to distribute over those coordinates. -/
namespace TwoBalls
abbrev D := Fin 5
abbrev Fixed := D × D × D
def hit (a b : D) : Nat := if a = b then 1 else 0
def agree (u v : Fixed) := hit u.1 v.1 + hit u.2.1 v.2.1 + hit u.2.2 v.2.2
def ball (f n : Nat) : Nat := if 5 ≤ f + n then 1 else 0
def score (f a b c d e : Nat) :=
  ball f a + ball f b + ball f c + ball f d + ball f e

theorem hitBound (x y : D) : hit x y ≤ 1 := by unfold hit; split <;> omega
theorem fixedBound (x y : Fixed) : agree x y ≤ 3 := by
  have h0 := hitBound x.1 y.1
  have h1 := hitBound x.2.1 y.2.1
  have h2 := hitBound x.2.2 y.2.2
  unfold agree
  omega

theorem allMatch (x y : Fixed) (h : agree x y = 3) : x = y := by
  unfold agree hit at h
  split at h <;> split at h <;> split at h <;> first | omega | exact Prod.ext (by assumption) (Prod.ext (by assumption) (by assumption))

theorem cost (f a : Nat) (hf : f ≤ 3) :
    2 * ball f a ≤ a ∧ (f ≤ 2 → 3 * ball f a ≤ a) ∧ (f ≤ 1 → 4 * ball f a ≤ a) := by
  unfold ball
  split <;> omega

theorem capacity {a b c d e f : Nat} (hf : f ≤ 3) (h : a+b+c+d+e ≤ 7) :
    score f a b c d e ≤ 3 ∧
    (f ≤ 2 → score f a b c d e ≤ 2) ∧
    (f ≤ 1 → score f a b c d e ≤ 1) := by
  unfold score
  constructor
  · have A := (cost _ a hf).1
    have B := (cost _ b hf).1
    have C := (cost _ c hf).1
    have D := (cost _ d hf).1
    have E := (cost _ e hf).1
    omega
  constructor
  · intro w
    have A := (cost _ a hf).2.1 w
    have B := (cost _ b hf).2.1 w
    have C := (cost _ c hf).2.1 w
    have D := (cost _ d hf).2.1 w
    have E := (cost _ e hf).2.1 w
    omega
  · intro w
    have A := (cost _ a hf).2.2 w
    have B := (cost _ b hf).2.2 w
    have C := (cost _ c hf).2.2 w
    have D := (cost _ d hf).2.2 w
    have E := (cost _ e hf).2.2 w
    omega

def canCover (x y z : Fixed) : Prop :=
  ∃ a b c d e i j k l m : Nat, a+b+c+d+e ≤ 7 ∧ i+j+k+l+m ≤ 7 ∧
    5 ≤ score (agree x z) a b c d e + score (agree y z) i j k l m

theorem projection (x y z : Fixed) (h : canCover x y z) :
    (z = x ∨ z = y) ∧ 2 ≤ agree x z ∧ 2 ≤ agree y z := by
  obtain ⟨a,b,c,d,e,i,j,k,l,m,h₁,h₂,h₃⟩ := h
  have u := fixedBound x z
  have v := fixedBound y z
  have s := capacity u h₁
  have t := capacity v h₂
  have X : 2 ≤ agree x z := by
    apply Nat.le_of_not_lt
    intro bad
    have hx := s.2.2 (by omega)
    have hy := t.1
    omega
  have Y : 2 ≤ agree y z := by
    apply Nat.le_of_not_lt
    intro bad
    have hx := s.1
    have hy := t.2.2 (by omega)
    omega
  have h4 : agree x z = 3 ∨ agree y z = 3 := by
    by_cases a₁ : agree x z = 3
    · exact Or.inl a₁
    by_cases a₂ : agree y z = 3
    · exact Or.inr a₂
    have hx := s.2.1 (by omega)
    have hy := t.2.1 (by omega)
    omega
  refine ⟨?_, X, Y⟩
  exact h4.imp (fun f => (allMatch x z f).symm) (fun f => (allMatch y z f).symm)

theorem threeLines (x y z w r : Fixed)
    (a : canCover x y z) (b : canCover x y w) (c : canCover x y r) :
    z = w ∨ w = r ∨ z = r := by
  rcases (projection _ _ _ a).1 with h|h <;>
    rcases (projection _ _ _ b).1 with j|j <;>
    rcases (projection _ _ _ c).1 with k|k <;> simp [h,j,k]

#print axioms TwoBalls.threeLines
end TwoBalls
