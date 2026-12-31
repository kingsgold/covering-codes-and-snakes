import Init
/- Integer weighted counting with repeated target words allowed.
   Input hypotheses are evaluated separately by the two integer checkers. -/
namespace Trade
variable {α : Type} (hit : α → α → Bool)

def score (c : α) (rows : List (α × Nat)) : Nat :=
  (rows.map (fun r => if hit c r.1 then r.2 else 0)).sum

def cost (B : List α) (rows : List (α × Nat)) : Nat :=
  (B.map (fun c => score hit c rows)).sum

theorem addRow (x : α) (w : Nat) (B : List α) (rows : List (α × Nat)) :
    cost hit B ((x,w)::rows) =
      (B.filter (fun c => hit c x)).length * w + cost hit B rows := by
  induction B with
  | nil => simp [cost]
  | cons c B ih =>
    unfold cost at *
    cases e : hit c x <;> simp [score, List.filter, e, Nat.add_mul] at * <;> omega

theorem covered (B : List α) (rows : List (α × Nat))
    (h : ∀ r ∈ rows, ∃ c ∈ B, hit c r.1 = true) :
    (rows.map Prod.snd).sum ≤ cost hit B rows := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    obtain ⟨x,w⟩ := r
    obtain ⟨c,m,t⟩ := h (x,w) (by simp)
    have cm : c ∈ B.filter (fun y => hit y x) := List.mem_filter.mpr ⟨m,t⟩
    have pos : 1 ≤ (B.filter (fun y => hit y x)).length := List.length_pos_of_mem cm
    have mul := Nat.mul_le_mul_right w pos
    have rest := ih (fun y hy => h y (by simp [hy]))
    rw [addRow, List.map_cons, List.sum_cons]
    simpa only [Nat.one_mul] using Nat.add_le_add mul rest

theorem bounded (B : List α) (rows : List (α × Nat)) (M : Nat)
    (cap : ∀ c, score hit c rows ≤ M) : cost hit B rows ≤ B.length * M := by
  induction B with
  | nil => simp [cost]
  | cons c B ih =>
    unfold cost at *
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ M]
    exact Nat.add_le_add (cap c) ih

theorem noShorter (P B : List α) (rows : List (α × Nat)) (M : Nat)
    (holes : ∀ r ∈ rows, ∀ c ∈ P, hit c r.1 = false)
    (cap : ∀ c, score hit c rows ≤ M)
    (gap : (154 - P.length) * M < (rows.map Prod.snd).sum)
    (full : ∀ x, ∃ c ∈ P ++ B, hit c x = true) : 155 ≤ (P ++ B).length := by
  have h : ∀ r ∈ rows, ∃ c ∈ B, hit c r.1 = true := by
    intro r hr
    obtain ⟨c,m,t⟩ := full r.1
    rcases List.mem_append.mp m with p | q
    · rw [holes r hr c p] at t
      contradiction
    · exact ⟨c,q,t⟩
  have lower := covered hit B rows h
  have upper := bounded hit B rows M cap
  rw [List.length_append]
  by_cases small : B.length ≤ 154 - P.length
  · have z := Nat.mul_le_mul_right M small
    omega
  · omega
#print axioms noShorter
end Trade
