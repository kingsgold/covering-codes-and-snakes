/- Pure Init. A conditional obstruction for extending a FIXED core, not a
   lower bound on unrestricted K₄(10,4). No computational search is trusted. -/
namespace PatchBarrier

variable {α : Type} (hit : α → α → Bool)

def Covered (s u : List α) : Prop :=
  ∀ x ∈ u, ∃ c ∈ s, hit c x = true

theorem partition (p : α → Bool) (u : List α) :
    (u.filter p).length + (u.filter fun x => !(p x)).length = u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter, h] <;> omega

theorem filter_le (p q : α → Bool) (u : List α) :
    ((u.filter p).filter q).length ≤ (u.filter q).length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [List.filter, hp, hq] <;> omega

theorem capacity (u s : List α) (cap : Nat)
    (limit : ∀ c, (u.filter (hit c)).length ≤ cap)
    (cover : Covered hit s u) : u.length ≤ s.length * cap := by
  induction s generalizing u with
  | nil =>
    cases u with
    | nil => simp
    | cons x xs =>
      obtain ⟨c, hc, _⟩ := cover x (by simp)
      simp at hc
  | cons c s ih =>
    let keep := fun x => !(hit c x)
    have smaller : Covered hit s (u.filter keep) := by
      intro x hx
      obtain ⟨hx, hmiss⟩ := List.mem_filter.mp hx
      obtain ⟨d, hd, yes⟩ := cover x hx
      rcases List.mem_cons.mp hd with hd | hd
      · subst d; simp [keep, yes] at hmiss
      · exact ⟨d, hd, yes⟩
    have h := ih (u.filter keep) (fun d => Nat.le_trans (filter_le keep (hit d) u) (limit d)) smaller
    have count : (u.filter (hit c)).length + (u.filter keep).length = u.length := partition _ _
    have bound := limit c
    rw [List.length_cons, Nat.succ_mul]
    omega

abbrev Word := Fin 10 → Fin 4

def ball (c x : Word) : Bool :=
  decide (((List.finRange 10).filter fun i => decide (c i ≠ x i)).length ≤ 4)

theorem fixedCore (core holes extra : List Word)
    (size : core.length = 192) (num : holes.length = 128)
    (miss : ∀ x ∈ holes, ∀ c ∈ core, ball c x = false)
    (peak : ∀ c, (holes.filter (ball c)).length ≤ 7)
    (cover : ∀ x, ∃ c ∈ core ++ extra, ball c x = true) :
    211 ≤ (core ++ extra).length := by
  have h : Covered ball extra holes := by
    intro x hx
    obtain ⟨c, hc, yes⟩ := cover x
    rcases List.mem_append.mp hc with hc | hc
    · rw [miss x hx c hc] at yes; contradiction
    · exact ⟨c, hc, yes⟩
  have vol := capacity ball holes extra 7 peak h
  rw [List.length_append]
  omega

#print axioms fixedCore
end PatchBarrier
