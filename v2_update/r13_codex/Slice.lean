import Init
set_option maxHeartbeats 800000
namespace Slice

structure Word where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  d : Fin 5
  e : Fin 5
  f : Fin 5
  g : Fin 5
  h : Fin 5
  label : Fin 5
  j : Fin 5

def delta (x y : Fin 5) : Nat := if x = y then 0 else 1

def rest (x y : Word) : Nat :=
  delta x.a y.a + delta x.b y.b + delta x.c y.c + delta x.d y.d +
  delta x.e y.e + delta x.f y.f + delta x.g y.g + delta x.h y.h + delta x.j y.j

def dist (x y : Word) : Nat := rest x y + delta x.label y.label

def hit (c x : Word) := decide (dist c x ≤ 5)

theorem tri (x y z : Fin 5) : delta x y ≤ delta z x + delta z y := by
  unfold delta
  split <;> split <;> split <;> first | omega | simp_all

theorem one (c x y : Word) (hx : c.label ≠ x.label) (hy : c.label ≠ y.label)
    (hsep : 9 ≤ rest x y) (a : hit c x = true) (b : hit c y = true) : False := by
  have ha := tri x.a y.a c.a
  have hb := tri x.b y.b c.b
  have hc := tri x.c y.c c.c
  have hd := tri x.d y.d c.d
  have he := tri x.e y.e c.e
  have hf := tri x.f y.f c.f
  have hg := tri x.g y.g c.g
  have hh := tri x.h y.h c.h
  have hj := tri x.j y.j c.j
  have ax : delta c.label x.label = 1 := by simp [delta,hx]
  have ay : delta c.label y.label = 1 := by simp [delta,hy]
  simp only [hit, decide_eq_true_eq, dist, ax, ay, rest] at a b
  unfold rest at hsep
  omega

def sep (L : List Word) := L.Pairwise (fun x y => 9 ≤ rest x y)

theorem capacity (c : Word) (L : List Word) (s : sep L)
    (d : ∀ x ∈ L, c.label ≠ x.label) : (L.filter (hit c)).length ≤ 1 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨pair,tail⟩ := List.pairwise_cons.mp s
    have dx := d x (by simp)
    have dl : ∀ y ∈ L, c.label ≠ y.label := fun y hy => d y (by simp [hy])
    cases h : hit c x with
    | false => simpa [List.filter,h] using ih tail dl
    | true =>
      have empty : L.filter (hit c) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨m,t⟩ := List.mem_filter.mp hy
        exact one c x y dx (dl y m) (pair y m) h t
      simp [List.filter,h,empty]

def covers (B : List Word) (x : Word) := ∃ c ∈ B, hit c x = true

theorem size (B L : List Word) (s : sep L)
    (d : ∀ c ∈ B, ∀ x ∈ L, c.label ≠ x.label)
    (h : ∀ x ∈ L, covers B x) : L.length ≤ B.length := by
  induction B generalizing L with
  | nil =>
    have z : L = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨c,hc,_⟩ := h x hx
      simp at hc
    simp [z]
  | cons c B ih =>
    let A := fun x => !(hit c x)
    have cap := capacity c L s (d c (by simp))
    have sa : sep (L.filter A) := List.Pairwise.filter A s
    have small := ih (L.filter A) sa (by
      intro b hb x hx
      exact d b (by simp [hb]) x (List.mem_filter.mp hx).1) (by
      intro x hx
      obtain ⟨m,n⟩ := List.mem_filter.mp hx
      obtain ⟨b,hb,t⟩ := h x m
      rcases List.mem_cons.mp hb with rfl | hb
      · simp [A,t] at n
      · exact ⟨b,hb,t⟩)
    have split : (L.filter (hit c)).length + (L.filter A).length = L.length := by
      clear small sa cap d h s
      induction L with
      | nil => rfl
      | cons x L ih' =>
        unfold A at *
        cases t : hit c x <;> simp [List.filter,t] <;> omega
    rw [List.length_cons]
    omega

/-- A missing five-point line forces at least one centre of its label. -/
theorem required (P B L : List Word) (b : Fin 5)
    (h : ∀ x, covers (P ++ B) x) (budget : B.length ≤ 4)
    (s : sep L) (n : L.length = 5)
    (hole : ∀ x ∈ L, x.label = b ∧ ¬covers P x) : b ∈ B.map Word.label := by
  apply Classical.byContradiction
  intro miss
  have k := size B L s (by
    intro c hc x hx eq
    exact miss (List.mem_map.mpr ⟨c,hc,eq.trans (hole x hx).1⟩)) (by
    intro x hx
    obtain ⟨c,hc,t⟩ := h x
    rcases List.mem_append.mp hc with p | q
    · exact ((hole x hx).2 ⟨c,p,t⟩).elim
    · exact ⟨c,q,t⟩)
  omega

def obstructs (P : List Word) : Prop := ∀ b : Fin 5, ∃ L : List Word,
    sep L ∧ L.length = 5 ∧ ∀ x ∈ L, x.label = b ∧ ¬covers P x

theorem five (P B : List Word) (w : obstructs P) (h : ∀ x, covers (P ++ B) x) :
    5 ≤ B.length := by
  by_cases big : 5 ≤ B.length
  · exact big
  have all : ∀ b : Fin 5, b ∈ B.map Word.label := by
    intro b
    obtain ⟨L,s,n,p⟩ := w b
    exact required P B L b h (by omega) s n p
  have lower := List.Nodup.length_le_of_subset
    (show ([0,1,2,3,4] : List (Fin 5)).Nodup by decide)
    (show ([0,1,2,3,4] : List (Fin 5)) ⊆ B.map Word.label from fun {x} _ => all x)
  simpa using lower

#print axioms five
end Slice
