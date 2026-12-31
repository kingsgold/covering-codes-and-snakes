/- A weighted certificate is represented by repeating a word according to its
   positive integer weight. The two physical-space hypotheses are checked
   separately by the audit, not axioms of this theorem. Uses Lean Init only. -/
namespace FixedPrefix

abbrev Word := Fin 9 → Fin 5

def hit (c x : Word) : Bool :=
  decide (((List.finRange 9).filter (fun j => decide (c j ≠ x j))).length ≤ 4)

def score (c : Word) (U : List Word) : Nat := (U.filter (hit c)).length

def total (S : List Word) (U : List Word) : Nat :=
  (S.map (fun c => score c U)).sum

theorem addWord (x : Word) (U S : List Word) :
    total S (x :: U) = total S U + (S.filter (fun c => hit c x)).length := by
  induction S with
  | nil => simp [total]
  | cons c S ih =>
    unfold total at *
    cases h : hit c x <;> simp [score, List.filter, h] at * <;> omega

theorem covered (S U : List Word)
    (h : ∀ x ∈ U, ∃ c ∈ S, hit c x = true) : U.length ≤ total S U := by
  induction U with
  | nil => exact Nat.zero_le _
  | cons x U ih =>
    obtain ⟨c,hc,t⟩ := h x (by simp)
    have member : c ∈ S.filter (fun a => hit a x) := List.mem_filter.mpr ⟨hc,t⟩
    have positive := List.length_pos_of_mem member
    have rest := ih (fun y hy => h y (by simp [hy]))
    rw [addWord, List.length_cons]
    omega

theorem bounded (S U : List Word) (cap : ∀ c, score c U ≤ 8) :
    total S U ≤ S.length * 8 := by
  induction S with
  | nil => simp [total]
  | cons c S ih =>
    have bound := cap c
    simp [total] at ih ⊢
    omega

theorem seven (core tail U : List Word)
    (len : core.length = 240) (weight : U.length = 50)
    (holes : ∀ x ∈ U, ∀ c ∈ core, hit c x = false)
    (cap : ∀ c, score c U ≤ 8)
    (full : ∀ x, ∃ c ∈ core ++ tail, hit c x = true) :
    247 ≤ (core ++ tail).length := by
  have h : ∀ x ∈ U, ∃ c ∈ tail, hit c x = true := by
    intro x hx
    obtain ⟨c,hc,t⟩ := full x
    rcases List.mem_append.mp hc with pre | post
    · rw [holes x hx c pre] at t
      contradiction
    · exact ⟨c,post,t⟩
  have lower := covered tail U h
  have upper := bounded tail U cap
  rw [List.length_append]
  omega
#print axioms seven
end FixedPrefix
