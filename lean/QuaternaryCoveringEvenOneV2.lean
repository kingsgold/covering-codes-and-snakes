/-!
# Sharpened lower bounds on `K_4(2m, 1)` via local 2-shell discharging (alpha = 4/5, pure Lean 4.36.0)

For every even `n ≥ 2` and every quaternary radius-1 covering code `C ⊆ (Fin n → Fin 4)`
(represented as a duplicate-free list, isomorphic to `Finset (Fin n → Fin 4)` via `Finset.toList`):

  `(45 * n^2 - 12 * n - 4) * |C| ≥ (15 * n - 4) * 4^n`.

Corollaries:
- `K_4(6, 1)  ≥ 229`    (ties Hashimoto 2026 exact SDP)
- `K_4(8, 1)  ≥ 2735`   (beats 2731 by +4; beats r03 2734 by +1)
- `K_4(10, 1) ≥ 34985`  (beats 34953 by +32; beats r03 34980 by +5)
- `K_4(12, 1) ≥ 466329` (beats 466034 by +295; beats r03 466279 by +50)

Zero Mathlib dependency, zero `sorry`, zero `native_decide`.
-/

namespace QuaternaryCoveringEvenOneV2

set_option linter.unusedSimpArgs false

abbrev Sym := Fin 4
abbrev Word (n : Nat) := Fin n → Sym

instance instDecEqWord {n : Nat} : DecidableEq (Word n) := fun x y =>
  match h : (List.finRange n).all (fun i => decide (x i = y i)) with
  | true => isTrue (by
      funext i
      exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i)))
  | false => isFalse (by
      intro hxy
      have ht : (List.finRange n).all (fun i => decide (x i = y i)) = true :=
        List.all_eq_true.mpr (fun i _ => decide_eq_true (congrFun hxy i))
      rw [ht] at h; exact Bool.noConfusion h)

def diffList {n : Nat} (x y : Word n) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (x i ≠ y i))

def ham {n : Nat} (x y : Word n) : Nat := (diffList x y).length

def IsCovering {n : Nat} (R : Nat) (C : List (Word n)) : Prop :=
  ∀ x : Word n, ∃ c ∈ C, ham x c ≤ R

def LowerBound (n R k : Nat) : Prop :=
  ∀ C : List (Word n), C.Nodup → IsCovering R C → k ≤ C.length

def upd {n : Nat} (x : Word n) (i : Fin n) (a : Sym) : Word n :=
  fun j => if j = i then a else x j

@[simp] theorem upd_same {n : Nat} (x : Word n) (i : Fin n) (a : Sym) : upd x i a i = a := by
  simp [upd]

theorem upd_ne {n : Nat} (x : Word n) {i j : Fin n} (h : j ≠ i) (a : Sym) :
    upd x i a j = x j := by simp [upd, h]

theorem upd_upd_same {n : Nat} (x : Word n) (i : Fin n) (a b : Sym) :
    upd (upd x i a) i b = upd x i b := by
  funext j; by_cases hj : j = i <;> simp [upd, hj]

theorem upd_self {n : Nat} (x : Word n) (i : Fin n) : upd x i (x i) = x := by
  funext j; by_cases hj : j = i <;> simp [upd, hj]

theorem upd_comm {n : Nat} (x : Word n) {i j : Fin n} (hij : i ≠ j) (a b : Sym) :
    upd (upd x i a) j b = upd (upd x j b) i a := by
  funext k; by_cases hkj : k = j
  · subst hkj; simp [upd, hij.symm]
  · simp [upd, hkj]

theorem upd_inj {n : Nat} {x : Word n} {i j : Fin n} {a b : Sym}
    (ha : a ≠ x i) (heq : upd x i a = upd x j b) : i = j ∧ a = b := by
  by_cases hij : i = j
  · subst hij; exact ⟨rfl, by simpa using congrFun heq i⟩
  · exfalso; exact ha (by simpa [upd, hij] using congrFun heq i)

theorem upd2_inj {n : Nat} {x : Word n} {i1 j1 i2 j2 : Fin n} {a1 b1 a2 b2 : Sym}
    (h1 : i1.val < j1.val) (h2 : i2.val < j2.val)
    (ha1 : a1 ≠ x i1) (hb1 : b1 ≠ x j1) (ha2 : a2 ≠ x i2) (hb2 : b2 ≠ x j2)
    (heq : upd (upd x i1 a1) j1 b1 = upd (upd x i2 a2) j2 b2) :
    i1 = i2 ∧ j1 = j2 ∧ a1 = a2 ∧ b1 = b2 := by
  have ne1 : i1 ≠ j1 := fun h => by subst h; omega
  have ne2 : i2 ≠ j2 := fun h => by subst h; omega
  have hi1 : i1 = i2 ∨ i1 = j2 := by
    apply Classical.byContradiction; intro h; rw [not_or] at h
    exact ha1 (by simpa [upd, ne1, h.1, h.2] using congrFun heq i1)
  have hj1 : j1 = i2 ∨ j1 = j2 := by
    apply Classical.byContradiction; intro h; rw [not_or] at h
    exact hb1 (by simpa [upd, ne1.symm, h.1, h.2] using congrFun heq j1)
  have hi : i1 = i2 := by
    rcases hi1 with rfl | rfl
    · rfl
    · rcases hj1 with rfl | rfl <;> omega
  subst hi
  have hj : j1 = j2 := by
    rcases hj1 with rfl | rfl
    · omega
    · rfl
  subst hj
  have ha : a1 = a2 := by simpa [upd, ne1] using congrFun heq i1
  have hb : b1 = b2 := by simpa [upd] using congrFun heq j1
  exact ⟨rfl, rfl, ha, hb⟩

/-! ### List arithmetic & cardinality helpers -/

theorem sum_map_add {α : Type _} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem sum_map_const {α : Type _} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih, Nat.succ_mul]; omega

theorem sum_map_mul_left {α : Type _} (L : List α) (c : Nat) (f : α → Nat) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih, Nat.mul_add]

theorem sum_map_le {α : Type _} {L : List α} {f g : α → Nat}
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sum_map_congr {α : Type _} {L : List α} {f g : α → Nat}
    (h : ∀ x ∈ L, f x = g x) : (L.map f).sum = (L.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

theorem sum_map_filter_add {α : Type _} (L : List α) (p : α → Bool) (f : α → Nat) :
    ((L.filter p).map f).sum + ((L.filter (fun x => !p x)).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih => cases hp : p a <;> simp [hp] <;> omega

theorem length_filter_add {α : Type _} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons a t ih => cases hp : p a <;> simp [hp] <;> omega

theorem sum_map_filter_eq {α : Type _} (L : List α) (p : α → Bool) (f : α → Nat) :
    ((L.filter p).map f).sum = (L.map (fun x => if p x then f x else 0)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => cases hp : p a <;> simp [hp, ih]

theorem sum_filter_one {α : Type _} (L : List α) (p : α → Bool) :
    (L.filter p).length = (L.map (fun x => if p x then 1 else 0)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => cases hp : p a <;> simp [hp, ih] <;> omega

theorem sum_map_comm {α β : Type _} (A : List α) (B : List β) (f : α → β → Nat) :
    (A.map (fun a => (B.map (fun b => f a b)).sum)).sum =
    (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
  induction A with
  | nil => simp [sum_map_const]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [sum_map_add]

theorem sum_perm {L M : List Nat} (h : L.Perm M) : L.sum = M.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sum_map_perm {α : Type _} {L M : List α} (h : L.Perm M) (f : α → Nat) :
    (L.map f).sum = (M.map f).sum :=
  sum_perm (h.map f)

theorem nodup_map_on {α β : Type _} {f : α → β} {L : List α}
    (hf : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) (hL : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hL.2⟩
    intro hm; obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact hL.1 ((hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he) ▸ hb)

theorem le_sum_map_of_mem {α : Type _} {L : List α} {a : α} (ha : a ∈ L) (f : α → Nat) :
    f a ≤ (L.map f).sum := by
  induction L with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · omega
    · have := ih ht; omega

theorem sum_map_eq_zero {α : Type _} {L : List α} {f : α → Nat}
    (h : ∀ x ∈ L, f x = 0) : (L.map f).sum = 0 := by
  rw [sum_map_congr h, sum_map_const]; simp

theorem sum_map_single {α : Type _} {L : List α} (hL : L.Nodup) {a : α} (ha : a ∈ L)
    (f : α → Nat) (hz : ∀ x ∈ L, x ≠ a → f x = 0) : (L.map f).sum = f a := by
  induction L with
  | nil => simp at ha
  | cons b t ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · have : (t.map f).sum = 0 := sum_map_eq_zero (fun x hx => hz x (List.mem_cons_of_mem _ hx) (fun h => hL.1 (h ▸ hx)))
      omega
    · have hb : f b = 0 := hz b List.mem_cons_self (fun h => hL.1 (h ▸ ht))
      rw [hb, ih hL.2 ht (fun x hx => hz x (List.mem_cons_of_mem _ hx))]; omega

theorem le_sum_map_two {α : Type _} {L : List α} (hL : L.Nodup) {a b : α} (hab : a ≠ b)
    (ha : a ∈ L) (hb : b ∈ L) (f : α → Nat) : f a + f b ≤ (L.map f).sum := by
  induction L with
  | nil => simp at ha
  | cons x t ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact absurd rfl hab
      · have := le_sum_map_of_mem hbt f; omega
    · rcases List.mem_cons.mp hb with rfl | hbt
      · have := le_sum_map_of_mem hat f; omega
      · have := ih hL.2 hat hbt; omega

theorem length_eq_of_nodup_equiv {α : Type _} {L M : List α}
    (hL : L.Nodup) (hM : M.Nodup) (h : ∀ x, x ∈ L ↔ x ∈ M) : L.length = M.length :=
  ((List.perm_ext_iff_of_nodup hL hM).mpr h).length_eq

theorem length_le_of_nodup_sub {α : Type _} [DecidableEq α] {L M : List α}
    (hL : L.Nodup) (h : ∀ x ∈ L, x ∈ M) : L.length ≤ M.length := by
  induction L generalizing M with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    have haM : a ∈ M := h a List.mem_cons_self
    let M' := M.filter (fun x => decide (x ≠ a))
    have hlt : M'.length < M.length := by
      have ha1 := length_filter_add M (fun x => decide (x = a))
      have hpos : 0 < (M.filter (fun x => decide (x = a))).length := by
        have hm : a ∈ M.filter (fun x => decide (x = a)) := by simp [haM]
        cases hf : M.filter (fun x => decide (x = a)) with
        | nil => rw [hf] at hm; simp at hm
        | cons _ _ => simp
      have heq : M.filter (fun x => !decide (x = a)) = M' := by
        apply List.filter_congr; intro x _; simp
      rw [heq] at ha1; omega
    have hsub : ∀ x ∈ t, x ∈ M' := by
      intro x hx
      simp only [M', List.mem_filter, decide_eq_true_eq]
      exact ⟨h x (List.mem_cons_of_mem _ hx), fun e => hL.1 (e ▸ hx)⟩
    have := ih hL.2 hsub
    simp; omega

theorem sum_eq_of_nodup_equiv {α : Type _} {L M : List α}
    (hL : L.Nodup) (hM : M.Nodup) (h : ∀ x, x ∈ L ↔ x ∈ M) (f : α → Nat) :
    (L.map f).sum = (M.map f).sum :=
  sum_map_perm ((List.perm_ext_iff_of_nodup hL hM).mpr h) f

theorem card_le_of_inj {α β : Type _} [DecidableEq β] {L : List α} {M : List β} (f : α → β)
    (hL : L.Nodup) (hm : ∀ x ∈ L, f x ∈ M)
    (hi : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : L.length ≤ M.length := by
  have h1 := length_le_of_nodup_sub (nodup_map_on hi hL) (by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hm x hx)
  simpa using h1

theorem nodup_flatMap {α β : Type _} {L : List α} {f : α → List β}
    (hL : L.Nodup) (hf : ∀ a ∈ L, (f a).Nodup)
    (hd : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) : (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.nodup_append]
    rw [List.nodup_cons] at hL
    refine ⟨hf a List.mem_cons_self,
      ih hL.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun x hx y hy hxy => hd x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy),
      ?_⟩
    intro y hya z hzt hyz; subst hyz
    obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hzt
    exact hd a List.mem_cons_self b (List.mem_cons_of_mem a hb) (fun h => hL.1 (h ▸ hb)) y hya hyb

theorem nodup_singleton_iff {α : Type _} {L : List α} (hL : L.Nodup) :
    L.length = 1 ↔ ∃ a, ∀ x, x ∈ L ↔ x = a := by
  cases L with
  | nil => exact ⟨by simp, fun ⟨a, ha⟩ => absurd ((ha a).mpr rfl) (by simp)⟩
  | cons a t =>
    cases t with
    | nil => exact ⟨fun _ => ⟨a, fun x => by simp⟩, fun _ => rfl⟩
    | cons b r =>
      refine ⟨by simp, fun ⟨c, hc⟩ => ?_⟩
      rw [List.nodup_cons] at hL
      have ha := (hc a).mp List.mem_cons_self
      have hb := (hc b).mp (List.mem_cons_of_mem a List.mem_cons_self)
      rw [ha, ← hb] at hL; exact absurd List.mem_cons_self hL.1

theorem nodup_two_iff {α : Type _} {L : List α} (hL : L.Nodup) :
    L.length = 2 ↔ ∃ a b, a ≠ b ∧ ∀ x, x ∈ L ↔ x = a ∨ x = b := by
  constructor
  · intro hlen
    cases L with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b r =>
        cases r with
        | nil =>
          rw [List.nodup_cons] at hL
          exact ⟨a, b, fun h => hL.1 (by simp [h]), fun x => by simp⟩
        | cons _ _ => simp at hlen
  · rintro ⟨a, b, hab, hmem⟩
    rw [length_eq_of_nodup_equiv hL (by simp [hab] : ([a, b] : List α).Nodup) (fun x => by simp [hmem])]
    rfl

theorem nodup_three_iff {α : Type _} {L : List α} (hL : L.Nodup) :
    L.length = 3 ↔ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x, x ∈ L ↔ x = a ∨ x = b ∨ x = c := by
  constructor
  · intro hlen
    cases L with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b r =>
        cases r with
        | nil => simp at hlen
        | cons c s =>
          cases s with
          | nil =>
            rw [List.nodup_cons, List.nodup_cons] at hL
            exact ⟨a, b, c, fun h => hL.1 (by simp [h]), fun h => hL.1 (by simp [h]),
              fun h => hL.2.1 (by simp [h]), fun x => by simp⟩
          | cons _ _ => simp at hlen
  · rintro ⟨a, b, c, hab, hac, hbc, hmem⟩
    rw [length_eq_of_nodup_equiv hL (by simp [hab, hac, hbc] : ([a, b, c] : List α).Nodup) (fun x => by simp [hmem])]
    rfl

/-! ### Hamming distance lemmas -/

theorem mem_diffList {n : Nat} {x y : Word n} {i : Fin n} : i ∈ diffList x y ↔ x i ≠ y i := by
  simp [diffList]

theorem diffList_nodup {n : Nat} (x y : Word n) : (diffList x y).Nodup :=
  (List.nodup_finRange n).filter _

theorem ham_symm {n : Nat} (x y : Word n) : ham x y = ham y x := by
  unfold ham diffList
  congr 1; apply List.filter_congr; intro i _; simp [ne_comm]

@[simp] theorem ham_self {n : Nat} (x : Word n) : ham x x = 0 := by simp [ham, diffList]

theorem ham_eq_zero_iff {n : Nat} {x y : Word n} : ham x y = 0 ↔ x = y := by
  constructor
  · intro h; funext i; apply Classical.byContradiction; intro hne
    have hnil := List.eq_nil_of_length_eq_zero h
    have hm : i ∈ diffList x y := mem_diffList.mpr hne
    rw [hnil] at hm; simp at hm
  · rintro rfl; exact ham_self x

theorem ham_eq_one_iff {n : Nat} {x y : Word n} :
    ham x y = 1 ↔ ∃ i a, a ≠ x i ∧ y = upd x i a := by
  unfold ham; rw [nodup_singleton_iff (diffList_nodup x y)]
  constructor
  · rintro ⟨i, hi⟩
    have hne : x i ≠ y i := mem_diffList.mp ((hi i).mpr rfl)
    refine ⟨i, y i, hne.symm, ?_⟩
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp only [upd, hj, ↓reduceIte]; apply Classical.byContradiction; intro h2
      exact hj ((hi j).mp (mem_diffList.mpr (Ne.symm h2)))
  · rintro ⟨i, a, ha, rfl⟩
    refine ⟨i, fun j => ?_⟩; rw [mem_diffList]
    by_cases hj : j = i
    · subst hj; simp [ha.symm]
    · simp [upd, hj]

theorem ham_eq_two_iff {n : Nat} {x y : Word n} :
    ham x y = 2 ↔ ∃ i j a b, i ≠ j ∧ a ≠ x i ∧ b ≠ x j ∧ y = upd (upd x i a) j b := by
  unfold ham; rw [nodup_two_iff (diffList_nodup x y)]
  constructor
  · rintro ⟨i, j, hij, h⟩
    refine ⟨i, j, y i, y j, hij, (mem_diffList.mp ((h i).mpr (Or.inl rfl))).symm,
      (mem_diffList.mp ((h j).mpr (Or.inr rfl))).symm, ?_⟩
    funext k; by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [upd, hij]
      · simp only [upd, hkj, hki, ↓reduceIte]; apply Classical.byContradiction; intro h2
        rcases (h k).mp (mem_diffList.mpr (Ne.symm h2)) with rfl | rfl <;> contradiction
  · rintro ⟨i, j, a, b, hij, ha, hb, rfl⟩
    refine ⟨i, j, hij, fun k => ?_⟩; rw [mem_diffList]
    by_cases hkj : k = j
    · subst hkj; simp [hb.symm]
    · by_cases hki : k = i
      · subst hki; simp [upd, hij, ha.symm]
      · simp [upd, hkj, hki]

theorem ham_eq_three_iff {n : Nat} {x y : Word n} :
    ham x y = 3 ↔ ∃ i j k a b c, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      a ≠ x i ∧ b ≠ x j ∧ c ≠ x k ∧ y = upd (upd (upd x i a) j b) k c := by
  unfold ham; rw [nodup_three_iff (diffList_nodup x y)]
  constructor
  · rintro ⟨i, j, k, hij, hik, hjk, h⟩
    refine ⟨i, j, k, y i, y j, y k, hij, hik, hjk,
      (mem_diffList.mp ((h i).mpr (Or.inl rfl))).symm,
      (mem_diffList.mp ((h j).mpr (Or.inr (Or.inl rfl)))).symm,
      (mem_diffList.mp ((h k).mpr (Or.inr (Or.inr rfl)))).symm, ?_⟩
    funext t; by_cases htk : t = k
    · subst htk; simp
    · by_cases htj : t = j
      · subst htj; simp [upd, hjk]
      · by_cases hti : t = i
        · subst hti; simp [upd, hij, hik]
        · simp only [upd, htk, htj, hti, ↓reduceIte]; apply Classical.byContradiction; intro h2
          rcases (h t).mp (mem_diffList.mpr (Ne.symm h2)) with rfl | rfl | rfl <;> contradiction
  · rintro ⟨i, j, k, a, b, c, hij, hik, hjk, ha, hb, hc, rfl⟩
    refine ⟨i, j, k, hij, hik, hjk, fun t => ?_⟩; rw [mem_diffList]
    by_cases htk : t = k
    · subst htk; simp [hc.symm]
    · by_cases htj : t = j
      · subst htj; simp [upd, hjk, hb.symm]
      · by_cases hti : t = i
        · subst hti; simp [upd, hij, hik, ha.symm]
        · simp [upd, htk, htj, hti]

theorem ham_triangle {n : Nat} (x y z : Word n) : ham x z ≤ ham x y + ham y z := by
  have hsub : ∀ i ∈ diffList x z, i ∈ diffList x y ++ diffList y z := by
    intro i hi; rw [mem_diffList] at hi; rw [List.mem_append, mem_diffList, mem_diffList]
    by_cases hxy : x i = y i
    · exact Or.inr (hxy ▸ hi)
    · exact Or.inl hxy
  simpa [ham] using length_le_of_nodup_sub (diffList_nodup x z) hsub

/-! ### Enumerating all `4^n` words -/

def allSyms : List Sym := [0, 1, 2, 3]
theorem allSyms_nodup : allSyms.Nodup := by decide
@[simp] theorem mem_allSyms (a : Sym) : a ∈ allSyms := by
  have : ∀ x : Sym, x ∈ allSyms := by decide
  exact this a
theorem otherSyms_length (a : Sym) : (allSyms.filter (fun b => decide (b ≠ a))).length = 3 := by
  have : ∀ x : Sym, (allSyms.filter (fun b => decide (b ≠ x))).length = 3 := by decide
  exact this a
theorem otherSyms2_length (a b : Sym) (hab : a ≠ b) :
    (allSyms.filter (fun c => decide (c ≠ a) && decide (c ≠ b))).length = 2 := by
  have : ∀ x y : Sym, x ≠ y → (allSyms.filter (fun c => decide (c ≠ x) && decide (c ≠ y))).length = 2 := by decide
  exact this a b hab

def consWord {n : Nat} (a : Sym) (w : Word n) : Word (n + 1) := Fin.cases a w

theorem consWord_inj {n : Nat} {a b : Sym} {u v : Word n}
    (h : consWord a u = consWord b v) : a = b ∧ u = v :=
  ⟨by simpa [consWord] using congrFun h 0, funext fun i => by simpa [consWord] using congrFun h i.succ⟩

def allWords : (n : Nat) → List (Word n)
  | 0 => [Fin.elim0]
  | n + 1 => allSyms.flatMap (fun a => (allWords n).map (consWord a))

theorem allWords_nodup : (n : Nat) → (allWords n).Nodup
  | 0 => by simp [allWords]
  | n + 1 => by
    apply nodup_flatMap allSyms_nodup
    · intro a _; exact nodup_map_on (fun _ _ _ _ h => (consWord_inj h).2) (allWords_nodup n)
    · intro a _ b _ hab y hya hyb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hya
      obtain ⟨_, _, hv⟩ := List.mem_map.mp hyb
      exact hab (consWord_inj hv).1.symm

theorem mem_allWords : {n : Nat} → (w : Word n) → w ∈ allWords n
  | 0, w => by simp only [allWords, List.mem_singleton]; funext i; exact i.elim0
  | n + 1, w => by
    simp only [allWords, List.mem_flatMap, List.mem_map]
    exact ⟨w 0, mem_allSyms (w 0), fun i => w i.succ, mem_allWords _,
      funext (Fin.cases rfl (fun _ => rfl))⟩

theorem allWords_length : (n : Nat) → (allWords n).length = 4 ^ n
  | 0 => rfl
  | n + 1 => by simp [allWords, allSyms, allWords_length n, Nat.pow_succ]; omega

/-! ### Spheres, balls, and exact shell-ball intersections -/

def sph1 {n : Nat} (x : Word n) : List (Word n) := (allWords n).filter (fun y => decide (ham x y = 1))
def sph2 {n : Nat} (x : Word n) : List (Word n) := (allWords n).filter (fun y => decide (ham x y = 2))
def ball1 {n : Nat} (x : Word n) : List (Word n) := (allWords n).filter (fun y => decide (ham x y ≤ 1))

theorem mem_sph1 {n : Nat} {x y : Word n} : y ∈ sph1 x ↔ ham x y = 1 := by simp [sph1, mem_allWords]
theorem mem_sph2 {n : Nat} {x y : Word n} : y ∈ sph2 x ↔ ham x y = 2 := by simp [sph2, mem_allWords]
theorem mem_ball1 {n : Nat} {x y : Word n} : y ∈ ball1 x ↔ ham x y ≤ 1 := by simp [ball1, mem_allWords]
theorem sph1_nodup {n : Nat} (x : Word n) : (sph1 x).Nodup := (allWords_nodup n).filter _
theorem sph2_nodup {n : Nat} (x : Word n) : (sph2 x).Nodup := (allWords_nodup n).filter _
theorem ball1_nodup {n : Nat} (x : Word n) : (ball1 x).Nodup := (allWords_nodup n).filter _

def sph1Explicit {n : Nat} (x : Word n) : List (Word n) :=
  (List.finRange n).flatMap (fun i => (allSyms.filter (fun a => decide (a ≠ x i))).map (upd x i))

theorem sph1_length {n : Nat} (x : Word n) : (sph1 x).length = 3 * n := by
  have hnd : (sph1Explicit x).Nodup := by
    apply nodup_flatMap (List.nodup_finRange n)
    · intro i _
      exact nodup_map_on (fun a ha _ _ h => (upd_inj (by simpa using ha) h).2) (allSyms_nodup.filter _)
    · intro i _ j _ hij _ hyi hyj
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hyi
      obtain ⟨_, _, h⟩ := List.mem_map.mp hyj
      exact hij (upd_inj (by simpa using ha) h.symm).1
  have heq : ∀ y, y ∈ sph1 x ↔ y ∈ sph1Explicit x := by
    intro y; rw [mem_sph1, ham_eq_one_iff]
    simp only [sph1Explicit, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, mem_allSyms]
    exact ⟨fun ⟨i, a, ha, hy⟩ => ⟨i, a, ha, hy.symm⟩, fun ⟨i, a, ha, hy⟩ => ⟨i, a, ha, hy.symm⟩⟩
  rw [length_eq_of_nodup_equiv (sph1_nodup x) hnd heq, sph1Explicit, List.length_flatMap]
  rw [sum_map_congr (fun i _ => by rw [List.length_map, otherSyms_length]), sum_map_const,
    List.length_finRange, Nat.mul_comm]

theorem ball1_length {n : Nat} (x : Word n) : (ball1 x).length = 3 * n + 1 := by
  have hnd : (x :: sph1 x).Nodup := List.nodup_cons.mpr ⟨by simp [mem_sph1], sph1_nodup x⟩
  have heq : ∀ y, y ∈ ball1 x ↔ y ∈ x :: sph1 x := by
    intro y; simp only [mem_ball1, List.mem_cons, mem_sph1]
    constructor
    · intro h; by_cases h0 : ham x y = 0
      · exact Or.inl (ham_eq_zero_iff.mp h0).symm
      · exact Or.inr (by omega)
    · rintro (rfl | h1) <;> simp [*]
  rw [length_eq_of_nodup_equiv (ball1_nodup x) hnd heq, List.length_cons, sph1_length]

theorem sum_mod3_zero {α : Type _} (L : List α) (f : α → Nat) (h : ∀ x ∈ L, f x % 3 = 0) :
    (L.map f).sum % 3 = 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

def sph2Explicit {n : Nat} (x : Word n) : List (Word n) :=
  (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => decide (i.val < j.val))).flatMap (fun j =>
      (allSyms.filter (fun a => decide (a ≠ x i))).flatMap (fun a =>
        (allSyms.filter (fun b => decide (b ≠ x j))).map (fun b => upd (upd x i a) j b))))

theorem sph2_length_mod3 {n : Nat} (x : Word n) : (sph2 x).length % 3 = 0 := by
  have hnd : (sph2Explicit x).Nodup := by
    apply nodup_flatMap (List.nodup_finRange n)
    · intro i _
      apply nodup_flatMap ((List.nodup_finRange n).filter _)
      · intro j hj; simp at hj
        apply nodup_flatMap (allSyms_nodup.filter _)
        · intro a ha; simp at ha
          exact nodup_map_on (fun b1 hb1 b2 hb2 h =>
            (upd2_inj hj hj ha (by simpa using hb1) ha (by simpa using hb2) h).2.2.2) (allSyms_nodup.filter _)
        · intro a1 ha1 a2 ha2 h12 _ hy1 hy2
          simp at ha1 ha2
          obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hy1
          obtain ⟨b2, hb2, h⟩ := List.mem_map.mp hy2
          exact h12 (upd2_inj hj hj ha1 (by simpa using hb1) ha2 (by simpa using hb2) h.symm).2.2.1
      · intro j1 hj1 j2 hj2 h12 _ hy1 hy2
        simp at hj1 hj2
        obtain ⟨a1, ha1, hy1⟩ := List.mem_flatMap.mp hy1
        obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hy1
        obtain ⟨a2, ha2, hy2⟩ := List.mem_flatMap.mp hy2
        obtain ⟨b2, hb2, h⟩ := List.mem_map.mp hy2
        simp at ha1 hb1 ha2 hb2
        exact h12 (upd2_inj hj1 hj2 ha1 hb1 ha2 hb2 h.symm).2.1
    · intro i1 _ i2 _ h12 _ hy1 hy2
      obtain ⟨j1, hj1, hy1⟩ := List.mem_flatMap.mp hy1
      obtain ⟨a1, ha1, hy1⟩ := List.mem_flatMap.mp hy1
      obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hy1
      obtain ⟨j2, hj2, hy2⟩ := List.mem_flatMap.mp hy2
      obtain ⟨a2, ha2, hy2⟩ := List.mem_flatMap.mp hy2
      obtain ⟨b2, hb2, h⟩ := List.mem_map.mp hy2
      simp at hj1 hj2 ha1 hb1 ha2 hb2
      exact h12 (upd2_inj hj1 hj2 ha1 hb1 ha2 hb2 h.symm).1
  have heq : ∀ y, y ∈ sph2 x ↔ y ∈ sph2Explicit x := by
    intro y; rw [mem_sph2, ham_eq_two_iff]
    simp only [sph2Explicit, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, mem_allSyms]
    constructor
    · rintro ⟨i, j, a, b, hij, ha, hb, rfl⟩
      by_cases hlt : i.val < j.val
      · exact ⟨i, j, hlt, a, ha, b, hb, rfl⟩
      · have hgt : j.val < i.val := by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
        exact ⟨j, i, hgt, b, hb, a, ha, upd_comm x hij a b |>.symm⟩
    · rintro ⟨i, j, hlt, a, ha, b, hb, hy⟩
      exact ⟨i, j, a, b, fun h => by subst h; omega, ha, hb, hy.symm⟩
  rw [length_eq_of_nodup_equiv (sph2_nodup x) hnd heq, sph2Explicit, List.length_flatMap]
  apply sum_mod3_zero; intro i _
  rw [List.length_flatMap]; apply sum_mod3_zero; intro j _
  rw [List.length_flatMap]; apply sum_mod3_zero; intro a _
  rw [List.length_map, otherSyms_length]

theorem inter_sph1_ball1_d1 {n : Nat} {v c : Word n} (h : ham v c = 1) :
    ((sph1 v).filter (fun y => decide (ham y c ≤ 1))).length = 3 := by
  obtain ⟨i, a, ha, rfl⟩ := ham_eq_one_iff.mp h
  let L := (allSyms.filter (fun b => decide (b ≠ v i))).map (upd v i)
  have hnd : L.Nodup := nodup_map_on (fun b1 hb1 _ _ he => (upd_inj (by simpa using hb1) he).2) (allSyms_nodup.filter _)
  have heq : ∀ y, y ∈ (sph1 v).filter (fun y => decide (ham y (upd v i a) ≤ 1)) ↔ y ∈ L := by
    intro y
    simp only [L, List.mem_filter, mem_sph1, decide_eq_true_eq, List.mem_map, mem_allSyms, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, b, hb, rfl⟩ := ham_eq_one_iff.mp h1
      by_cases hij : j = i
      · subst hij; exact ⟨b, hb, rfl⟩
      · exfalso
        have hdi : i ∈ diffList (upd v j b) (upd v i a) := by simp [mem_diffList, upd, Ne.symm hij, ha.symm]
        have hdj : j ∈ diffList (upd v j b) (upd v i a) := by simp [mem_diffList, upd, hij, hb]
        have hle := length_le_of_nodup_sub (by simp [Ne.symm hij] : ([i, j] : List (Fin n)).Nodup) (by
          intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
        simp [ham] at h2 hle; omega
    · rintro ⟨b, hb, rfl⟩
      refine ⟨ham_eq_one_iff.mpr ⟨i, b, hb, rfl⟩, ?_⟩
      by_cases hba : b = a
      · subst hba; simp
      · have : ham (upd v i b) (upd v i a) = 1 :=
          ham_eq_one_iff.mpr ⟨i, a, by simp [Ne.symm hba], (upd_upd_same v i b a).symm⟩
        omega
  rw [length_eq_of_nodup_equiv ((sph1_nodup v).filter _) hnd heq, List.length_map, otherSyms_length]

theorem inter_sph1_ball1_d2 {n : Nat} {v c : Word n} (h : ham v c = 2) :
    ((sph1 v).filter (fun y => decide (ham y c ≤ 1))).length = 2 := by
  obtain ⟨i, j, a, b, hij, ha, hb, rfl⟩ := ham_eq_two_iff.mp h
  let u1 := upd v i a; let u2 := upd v j b
  have hu : u1 ≠ u2 := fun he => hij (upd_inj ha he).1
  have hnd : ([u1, u2] : List (Word n)).Nodup := by simp [hu]
  have heq : ∀ y, y ∈ (sph1 v).filter (fun y => decide (ham y (upd (upd v i a) j b) ≤ 1)) ↔ y ∈ [u1, u2] := by
    intro y
    simp only [List.mem_filter, mem_sph1, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k, d, hd, rfl⟩ := ham_eq_one_iff.mp h1
      by_cases hki : k = i
      · subst k; left
        apply Classical.byContradiction; intro hne
        have hda : d ≠ a := fun e => hne (by simp [u1, e])
        have : ([i, j] : List (Fin n)).length ≤ ham (upd v i d) (upd (upd v i a) j b) :=
          length_le_of_nodup_sub (by simp [hij]) (fun t ht => by
            simp at ht; rcases ht with rfl | rfl <;> simp [mem_diffList, upd, hij, hij.symm, hda, hb.symm])
        simp at this; omega
      · by_cases hkj : k = j
        · subst k; right
          apply Classical.byContradiction; intro hne
          have hdb : d ≠ b := fun e => hne (by simp [u2, e])
          have : ([i, j] : List (Fin n)).length ≤ ham (upd v j d) (upd (upd v i a) j b) :=
            length_le_of_nodup_sub (by simp [hij]) (fun t ht => by
              simp at ht; rcases ht with rfl | rfl <;> simp [mem_diffList, upd, hij, hij.symm, hdb, ha.symm])
          simp at this; omega
        · exfalso
          have : ([i, j] : List (Fin n)).length ≤ ham (upd v k d) (upd (upd v i a) j b) :=
            length_le_of_nodup_sub (by simp [hij]) (fun t ht => by
              simp at ht; rcases ht with rfl | rfl <;>
                simp [mem_diffList, upd, hij, hij.symm, Ne.symm hki, Ne.symm hkj, ha.symm, hb.symm])
          simp at this; omega
    · rintro (rfl | rfl)
      · exact ⟨ham_eq_one_iff.mpr ⟨i, a, ha, rfl⟩,
          by have : ham u1 (upd (upd v i a) j b) = 1 := ham_eq_one_iff.mpr ⟨j, b, by simp [u1, upd, hij.symm, hb], rfl⟩; omega⟩
      · exact ⟨ham_eq_one_iff.mpr ⟨j, b, hb, rfl⟩,
          by have : ham u2 (upd (upd v i a) j b) = 1 := ham_eq_one_iff.mpr ⟨i, a, by simp [u2, upd, hij, ha], upd_comm v hij a b⟩; omega⟩
  rw [length_eq_of_nodup_equiv ((sph1_nodup v).filter _) hnd heq]; rfl

theorem inter_sph1_ball1_ge3 {n : Nat} {v c : Word n} (h : 3 ≤ ham v c) :
    ((sph1 v).filter (fun y => decide (ham y c ≤ 1))).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro y hy hd
  rw [mem_sph1] at hy; simp at hd
  have := ham_triangle v y c; omega

theorem inter_sph2_ball1_d1_mod3 {n : Nat} {v c : Word n} (h : ham v c = 1) :
    ((sph2 v).filter (fun y => decide (ham y c ≤ 1))).length % 3 = 0 := by
  obtain ⟨i, a, ha, rfl⟩ := ham_eq_one_iff.mp h
  let L := ((List.finRange n).filter (fun j => decide (j ≠ i))).flatMap (fun j =>
    (allSyms.filter (fun b => decide (b ≠ v j))).map (fun b => upd (upd v i a) j b))
  have hnd : L.Nodup := by
    apply nodup_flatMap ((List.nodup_finRange n).filter _)
    · intro j hj; simp at hj
      exact nodup_map_on (fun b1 _ _ _ he => by simpa [upd] using congrFun he j) (allSyms_nodup.filter _)
    · intro j1 hj1 j2 hj2 h12 _ hy1 hy2
      simp at hj1 hj2
      obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hy1
      obtain ⟨b2, _, he⟩ := List.mem_map.mp hy2
      simp at hb1
      exact hb1 (by simpa [upd, h12, hj1] using congrFun he.symm j1)
  have heq : ∀ y, y ∈ (sph2 v).filter (fun y => decide (ham y (upd v i a) ≤ 1)) ↔ y ∈ L := by
    intro y
    simp only [L, List.mem_filter, mem_sph2, decide_eq_true_eq, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and, mem_allSyms]
    constructor
    · rintro ⟨h2, h1⟩
      have hne0 : ham y (upd v i a) ≠ 0 := by
        intro h0; have := ham_eq_zero_iff.mp h0; subst this
        have := ham_eq_one_iff.mpr ⟨i, a, ha, rfl⟩; omega
      obtain ⟨j, b, hb, hy⟩ := ham_eq_one_iff.mp (by rw [ham_symm]; omega : ham (upd v i a) y = 1)
      subst hy
      by_cases hji : j = i
      · subst j; exfalso; rw [upd_upd_same] at h2
        by_cases hbv : b = v i
        · rw [hbv, upd_self] at h2; simp at h2
        · have := ham_eq_one_iff.mpr ⟨i, b, hbv, rfl⟩; omega
      · exact ⟨j, hji, b, by simpa [upd, hji] using hb, rfl⟩
    · rintro ⟨j, hji, b, hb, rfl⟩
      exact ⟨ham_eq_two_iff.mpr ⟨i, j, a, b, hji.symm, ha, hb, rfl⟩,
        by have : ham (upd (upd v i a) j b) (upd v i a) = 1 := by
             rw [ham_symm]; exact ham_eq_one_iff.mpr ⟨j, b, by simp [upd, hji, hb], rfl⟩
           omega⟩
  rw [length_eq_of_nodup_equiv ((sph2_nodup v).filter _) hnd heq, List.length_flatMap]
  apply sum_mod3_zero; intro j _; rw [List.length_map, otherSyms_length]

theorem inter_sph2_ball1_d2 {n : Nat} {v c : Word n} (h : ham v c = 2) :
    ((sph2 v).filter (fun y => decide (ham y c ≤ 1))).length = 5 := by
  obtain ⟨i, j, a, b, hij, ha, hb, rfl⟩ := ham_eq_two_iff.mp h
  let w0 := upd (upd v i a) j b
  let Li := (allSyms.filter (fun d => decide (d ≠ v i) && decide (d ≠ a))).map (upd w0 i)
  let Lj := (allSyms.filter (fun d => decide (d ≠ v j) && decide (d ≠ b))).map (upd w0 j)
  let L := w0 :: (Li ++ Lj)
  have hLi_nd : Li.Nodup := nodup_map_on (fun _ _ _ _ he => by simpa [upd] using congrFun he i) (allSyms_nodup.filter _)
  have hLj_nd : Lj.Nodup := nodup_map_on (fun _ _ _ _ he => by simpa [upd] using congrFun he j) (allSyms_nodup.filter _)
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_append, List.nodup_append, not_or]
    refine ⟨⟨?_, ?_⟩, hLi_nd, hLj_nd, ?_⟩
    · intro hm; obtain ⟨d, hd, he⟩ := List.mem_map.mp hm; simp at hd
      exact hd.2 (by simpa [w0, upd, hij] using congrFun he i)
    · intro hm; obtain ⟨d, hd, he⟩ := List.mem_map.mp hm; simp at hd
      exact hd.2 (by simpa [w0, upd] using congrFun he j)
    · intro y hyi z hyj hyz; subst hyz
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hyi; obtain ⟨e, _, he⟩ := List.mem_map.mp hyj
      simp at hd; exact hd.2 (by simpa [w0, upd, hij] using congrFun he.symm i)
  have heq : ∀ y, y ∈ (sph2 v).filter (fun y => decide (ham y w0 ≤ 1)) ↔ y ∈ L := by
    intro y
    simp only [L, Li, Lj, List.mem_filter, mem_sph2, decide_eq_true_eq, List.mem_cons,
      List.mem_append, List.mem_map, mem_allSyms, true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨h2, h1⟩
      by_cases h0 : ham y w0 = 0
      · exact Or.inl (ham_eq_zero_iff.mp h0)
      · obtain ⟨k, d, hd, rfl⟩ := ham_eq_one_iff.mp (by rw [ham_symm]; omega : ham w0 y = 1)
        by_cases hki : k = i
        · subst k; right; left
          have hda : d ≠ a := by simpa [w0, upd, hij] using hd
          have hdv : d ≠ v i := by
            intro e; rw [e] at h2
            have hw : upd w0 i (v i) = upd v j b := by
              funext t; by_cases htj : t = j
              · subst htj; simp [w0, upd, hij.symm]
              · by_cases hti : t = i <;> simp [w0, upd, htj, hti, hij]
            rw [hw] at h2; have := ham_eq_one_iff.mpr ⟨j, b, hb, rfl⟩; omega
          exact ⟨d, ⟨hdv, hda⟩, rfl⟩
        · by_cases hkj : k = j
          · subst k; right; right
            have hdb : d ≠ b := by simpa [w0, upd] using hd
            have hdv : d ≠ v j := by
              intro e; rw [e] at h2
              have hw : upd w0 j (v j) = upd v i a := by
                funext t; by_cases htj : t = j
                · subst htj; simp [w0, upd, hij.symm]
                · simp [w0, upd, htj]
              rw [hw] at h2; have := ham_eq_one_iff.mpr ⟨i, a, ha, rfl⟩; omega
            exact ⟨d, ⟨hdv, hdb⟩, rfl⟩
          · exfalso
            have hdv : d ≠ v k := by simpa [w0, upd, hki, hkj] using hd
            have h3 : ham v (upd w0 k d) = 3 := ham_eq_three_iff.mpr ⟨i, j, k, a, b, d, hij, Ne.symm hki, Ne.symm hkj, ha, hb, hdv, rfl⟩
            omega
    · rintro (rfl | ⟨d, ⟨hdv, hda⟩, rfl⟩ | ⟨d, ⟨hdv, hdb⟩, rfl⟩)
      · exact ⟨ham_eq_two_iff.mpr ⟨i, j, a, b, hij, ha, hb, rfl⟩, by simp⟩
      · refine ⟨ham_eq_two_iff.mpr ⟨i, j, d, b, hij, hdv, hb, ?_⟩, ?_⟩
        · funext t; by_cases htj : t = j
          · subst htj; simp [w0, upd, hij.symm]
          · by_cases hti : t = i <;> simp [w0, upd, htj, hti, hij]
        · have : ham w0 (upd w0 i d) = 1 := ham_eq_one_iff.mpr ⟨i, d, by simp [w0, upd, hij, hda], rfl⟩
          rw [ham_symm]; omega
      · refine ⟨ham_eq_two_iff.mpr ⟨i, j, a, d, hij, ha, hdv, ?_⟩, ?_⟩
        · simp [w0, upd_upd_same]
        · have : ham w0 (upd w0 j d) = 1 := ham_eq_one_iff.mpr ⟨j, d, by simp [w0, upd, hdb], rfl⟩
          rw [ham_symm]; omega
  rw [length_eq_of_nodup_equiv ((sph2_nodup v).filter _) hnd heq]
  simp only [L, Li, Lj, List.length_cons, List.length_append, List.length_map,
    otherSyms2_length _ _ ha.symm, otherSyms2_length _ _ hb.symm]

theorem inter_sph2_ball1_d3 {n : Nat} {v c : Word n} (h : ham v c = 3) :
    ((sph2 v).filter (fun y => decide (ham y c ≤ 1))).length = 3 := by
  obtain ⟨i, j, k, a, b, d, hij, hik, hjk, ha, hb, hd, rfl⟩ := ham_eq_three_iff.mp h
  let w0 := upd (upd (upd v i a) j b) k d
  let ui := upd w0 i (v i); let uj := upd w0 j (v j); let uk := upd w0 k (v k)
  have ne_ij : ui ≠ uj := fun he => ha (by simpa [ui, uj, w0, upd, hij, hik] using congrFun he.symm i)
  have ne_ik : ui ≠ uk := fun he => ha (by simpa [ui, uk, w0, upd, hij, hik] using congrFun he.symm i)
  have ne_jk : uj ≠ uk := fun he => hb (by simpa [uj, uk, w0, upd, hij, hjk] using congrFun he.symm j)
  have hnd : ([ui, uj, uk] : List (Word n)).Nodup := by simp [ne_ij, ne_ik, ne_jk]
  have heq : ∀ y, y ∈ (sph2 v).filter (fun y => decide (ham y w0 ≤ 1)) ↔ y ∈ [ui, uj, uk] := by
    intro y
    simp only [List.mem_filter, mem_sph2, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h2, h1⟩
      have hne0 : ham w0 y ≠ 0 := by
        intro h0; have := ham_eq_zero_iff.mp h0; subst this
        have h3 : ham v w0 = 3 := ham_eq_three_iff.mpr ⟨i, j, k, a, b, d, hij, hik, hjk, ha, hb, hd, rfl⟩; omega
      obtain ⟨t, e, he, rfl⟩ := ham_eq_one_iff.mp (by rw [ham_symm] at h1; omega : ham w0 y = 1)
      have mk_ge3 : ∀ (he_v : e ≠ v t), False := by
        intro hev
        have hsub : ∀ p ∈ ([i, j, k] : List (Fin n)), p ∈ diffList v (upd w0 t e) := by
          intro p hp; rw [mem_diffList]; simp at hp
          rcases hp with rfl | rfl | rfl
          · by_cases hti : p = t
            · subst hti; simpa using hev.symm
            · simp [w0, upd, hti, hij, hik, ha.symm]
          · by_cases htj : p = t
            · subst htj; simpa using hev.symm
            · simp [w0, upd, htj, hjk, hb.symm]
          · by_cases htk : p = t
            · subst htk; simpa using hev.symm
            · simp [w0, upd, htk, hd.symm]
        have := length_le_of_nodup_sub (by simp [hij, hik, hjk] : ([i, j, k] : List (Fin n)).Nodup) hsub
        simp [ham] at h2 this; omega
      by_cases hev : e = v t
      · subst hev
        by_cases hti : t = i
        · subst hti; exact Or.inl rfl
        · by_cases htj : t = j
          · subst htj; exact Or.inr (Or.inl rfl)
          · by_cases htk : t = k
            · subst htk; exact Or.inr (Or.inr rfl)
            · exfalso; exact he (by simp [w0, upd, hti, htj, htk])
      · exact (mk_ge3 hev).elim
    · rintro (rfl | rfl | rfl)
      · refine ⟨ham_eq_two_iff.mpr ⟨j, k, b, d, hjk, hb, hd, ?_⟩, ?_⟩
        · funext t; by_cases htk : t = k
          · subst htk; simp [ui, w0, upd, hik.symm]
          · by_cases htj : t = j
            · subst htj; simp [ui, w0, upd, hij.symm]
            · by_cases hti : t = i <;> simp [ui, w0, upd, htk, htj, hti, hij, hik]
        · have : ham w0 ui = 1 := ham_eq_one_iff.mpr ⟨i, v i, by simp [w0, upd, hij, hik, ha.symm], rfl⟩
          rw [ham_symm]; omega
      · refine ⟨ham_eq_two_iff.mpr ⟨i, k, a, d, hik, ha, hd, ?_⟩, ?_⟩
        · funext t; by_cases htk : t = k
          · subst htk; simp [uj, w0, upd, hjk.symm]
          · by_cases hti : t = i
            · subst hti; simp [uj, w0, upd, hij, hik]
            · by_cases htj : t = j <;> simp [uj, w0, upd, htk, hti, htj, hjk, hij.symm]
        · have : ham w0 uj = 1 := ham_eq_one_iff.mpr ⟨j, v j, by simp [w0, upd, hjk, hb.symm], rfl⟩
          rw [ham_symm]; omega
      · refine ⟨ham_eq_two_iff.mpr ⟨i, j, a, b, hij, ha, hb, ?_⟩, ?_⟩
        · funext t; by_cases htk : t = k
          · subst htk; simp [uk, w0, upd, hik.symm, hjk.symm]
          · simp [uk, w0, upd, htk]
        · have : ham w0 uk = 1 := ham_eq_one_iff.mpr ⟨k, v k, by simp [w0, upd, hd.symm], rfl⟩
          rw [ham_symm]; omega
  rw [length_eq_of_nodup_equiv ((sph2_nodup v).filter _) hnd heq]; rfl

theorem inter_sph2_ball1_ge4 {n : Nat} {v c : Word n} (h : 4 ≤ ham v c) :
    ((sph2 v).filter (fun y => decide (ham y c ≤ 1))).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro y hy hd; rw [mem_sph2] at hy; simp at hd
  have := ham_triangle v y c; omega

/-! ### Main discharging theorem -/

section Discharging
variable {n : Nat} (C : List (Word n))

def inC (x : Word n) : Bool := decide (x ∈ C)
def cov (x : Word n) : Nat := (C.filter (fun c => decide (ham x c ≤ 1))).length
def exc (x : Word n) : Nat := cov C x - 1
def H (x : Word n) : Nat := ((sph1 x).map (exc C)).sum
def T (x : Word n) : Nat := ((sph2 x).map (exc C)).sum
def kw (x : Word n) : Nat := ((sph1 x).filter (fun y => !inC C y && decide (1 ≤ exc C y))).length

theorem cov_pos (hcov : IsCovering 1 C) (x : Word n) : 1 ≤ cov C x := by
  obtain ⟨c, hc, hd⟩ := hcov x
  have hmem : c ∈ C.filter (fun c => decide (ham x c ≤ 1)) := by simp [hc, hd]
  cases hf : C.filter (fun c => decide (ham x c ≤ 1)) with
  | nil => rw [hf] at hmem; simp at hmem
  | cons _ _ => simp [cov, hf]

theorem cov_eq_sph1_if_not_mem {x : Word n} (hx : x ∉ C) :
    cov C x = (C.filter (fun c => decide (ham x c = 1))).length := by
  unfold cov; congr 1; apply List.filter_congr; intro c hc
  by_cases h0 : ham x c = 0
  · exact absurd (ham_eq_zero_iff.mp h0 ▸ hc) hx
  · simp; omega

theorem cov_eq_succ_sph1_if_mem (hnd : C.Nodup) {x : Word n} (hx : x ∈ C) :
    cov C x = 1 + (C.filter (fun c => decide (ham x c = 1))).length := by
  let S := C.filter (fun c => decide (ham x c = 1))
  have hndS : (x :: S).Nodup := List.nodup_cons.mpr ⟨by simp [S], hnd.filter _⟩
  have heq : ∀ c, c ∈ C.filter (fun c => decide (ham x c ≤ 1)) ↔ c ∈ x :: S := by
    intro c; simp only [S, List.mem_filter, List.mem_cons, decide_eq_true_eq]
    constructor
    · rintro ⟨hc, hd⟩; by_cases h0 : ham x c = 0
      · exact Or.inl (ham_eq_zero_iff.mp h0).symm
      · exact Or.inr ⟨hc, by omega⟩
    · rintro (rfl | ⟨hc, h1⟩)
      · exact ⟨hx, by simp⟩
      · exact ⟨hc, by omega⟩
  rw [cov, length_eq_of_nodup_equiv (hnd.filter _) hndS heq, List.length_cons]; dsimp [S]; omega

theorem shell_sum_eq (hcov : IsCovering 1 C) (L : List (Word n)) :
    (L.map (exc C)).sum + L.length =
    (C.map (fun c => (L.filter (fun y => decide (ham y c ≤ 1))).length)).sum := by
  have h1 : (L.map (exc C)).sum + L.length = (L.map (cov C)).sum := by
    rw [← Nat.mul_one L.length, ← sum_map_const L 1, ← sum_map_add]
    exact sum_map_congr (fun y _ => by have := cov_pos C hcov y; simp [exc]; omega)
  rw [h1]
  have h2 : (L.map (cov C)).sum =
      (L.map (fun y => (C.map (fun c => if decide (ham y c ≤ 1) then 1 else 0)).sum)).sum :=
    sum_map_congr (fun y _ => sum_filter_one C _)
  rw [h2, sum_map_comm]
  exact sum_map_congr (fun c _ => (sum_filter_one L _).symm)

theorem shell1_id (hcov : IsCovering 1 C) {v : Word n} (hv : v ∉ C) :
    H C v + 3 * n = 3 * (1 + exc C v) + 2 * (C.filter (fun c => decide (ham v c = 2))).length := by
  have hs := shell_sum_eq C hcov (sph1 v)
  rw [sph1_length] at hs
  change H C v + 3 * n = _ at hs
  rw [hs]
  have hf : ∀ c ∈ C, ((sph1 v).filter (fun y => decide (ham y c ≤ 1))).length =
      (if decide (ham v c = 1) then 3 else 0) + (if decide (ham v c = 2) then 2 else 0) := by
    intro c hc
    have h0 : ham v c ≠ 0 := fun h => hv (ham_eq_zero_iff.mp h ▸ hc)
    match hd : ham v c with
    | 0 => exact absurd hd h0
    | 1 => simp [inter_sph1_ball1_d1 hd]
    | 2 => simp [inter_sph1_ball1_d2 hd]
    | k + 3 => simp [inter_sph1_ball1_ge3 (by omega : 3 ≤ ham v c)]
  rw [sum_map_congr hf, sum_map_add]
  have s1eq : (C.map (fun c => if decide (ham v c = 1) then 3 else 0)).sum = 3 * (1 + exc C v) := by
    have : ∀ c ∈ C, (if decide (ham v c = 1) then 3 else 0) = 3 * (if decide (ham v c = 1) then 1 else 0) := by
      intro c _; split <;> rfl
    rw [sum_map_congr this, sum_map_mul_left, ← sum_filter_one, ← cov_eq_sph1_if_not_mem C hv]
    have := cov_pos C hcov v; simp [exc]; omega
  have s2eq : (C.map (fun c => if decide (ham v c = 2) then 2 else 0)).sum =
      2 * (C.filter (fun c => decide (ham v c = 2))).length := by
    have : ∀ c ∈ C, (if decide (ham v c = 2) then 2 else 0) = 2 * (if decide (ham v c = 2) then 1 else 0) := by
      intro c _; split <;> rfl
    rw [sum_map_congr this, sum_map_mul_left, ← sum_filter_one]
  omega

theorem shell_congruences (hcov : IsCovering 1 C) (heven : n % 2 = 0) {v : Word n} (hv : v ∉ C) :
    (exc C v + H C v) % 2 = 1 ∧ (H C v + 2 * T C v) % 3 = 0 := by
  have h1 := shell1_id C hcov hv
  refine ⟨by omega, ?_⟩
  have hs := shell_sum_eq C hcov (sph2 v)
  change T C v + (sph2 v).length = _ at hs
  let s2 := (C.filter (fun c => decide (ham v c = 2))).length
  have hmod : ((C.map (fun c => ((sph2 v).filter (fun y => decide (ham y c ≤ 1))).length)).sum) % 3 = (2 * s2) % 3 := by
    have hsplit : ∀ L : List (Word n), (∀ c ∈ L, v ≠ c) →
        (L.map (fun c => ((sph2 v).filter (fun y => decide (ham y c ≤ 1))).length)).sum % 3 =
        (2 * (L.filter (fun c => decide (ham v c = 2))).length) % 3 := by
      intro L hL
      induction L with
      | nil => simp
      | cons c t ih =>
        have hvc := hL c List.mem_cons_self
        have iht := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        have h0 : ham v c ≠ 0 := fun h => hvc (ham_eq_zero_iff.mp h)
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        match hd : ham v c with
        | 0 => exact absurd hd h0
        | 1 => have := inter_sph2_ball1_d1_mod3 hd; simp [hd]; omega
        | 2 => have := inter_sph2_ball1_d2 hd; simp [hd]; omega
        | 3 => have := inter_sph2_ball1_d3 hd; simp [hd]; omega
        | k + 4 => have := inter_sph2_ball1_ge4 (by omega : 4 ≤ ham v c); simp [hd]; omega
    exact hsplit C (fun c hc hvc => hv (hvc ▸ hc))
  have hl3 := sph2_length_mod3 v
  omega

theorem total_exc_id (hcov : IsCovering 1 C) :
    ((allWords n).map (exc C)).sum + 4 ^ n = (3 * n + 1) * C.length := by
  have hs := shell_sum_eq C hcov (allWords n)
  rw [allWords_length] at hs
  rw [hs]
  have hf : ∀ c ∈ C, ((allWords n).filter (fun y => decide (ham y c ≤ 1))).length = 3 * n + 1 := by
    intro c _
    have heq : (allWords n).filter (fun y => decide (ham y c ≤ 1)) = ball1 c := by
      apply List.filter_congr; intro y _; simp [ham_symm]
    rw [heq, ball1_length]
  rw [sum_map_congr hf, sum_map_const, Nat.mul_comm]

theorem filter_C_length (hnd : C.Nodup) :
    ((allWords n).filter (inC C)).length = C.length :=
  length_eq_of_nodup_equiv ((allWords_nodup n).filter _) hnd (fun x => by simp [inC, mem_allWords])

theorem sph1_C_length (hnd : C.Nodup) (x : Word n) :
    ((sph1 x).filter (inC C)).length = (C.filter (fun c => decide (ham x c = 1))).length :=
  length_eq_of_nodup_equiv ((sph1_nodup x).filter _) (hnd.filter _) (fun c => by
    simp [inC, mem_sph1, and_comm])

def isU0 (x : Word n) : Bool := !inC C x && decide (exc C x = 0)
def isU1 (x : Word n) : Bool := !inC C x && decide (1 ≤ exc C x)
def isCpos (x : Word n) : Bool := inC C x && decide (1 ≤ exc C x)

def zeta (x : Word n) : Nat := if isU0 C x then H C x - 1 else 0
def loss (x : Word n) : Nat :=
  let r := exc C x
  if inC C x then
    if 1 ≤ r then r * (r - 1 + kw C x) else 0
  else
    if 1 ≤ r then r * (r + kw C x) - 1 else 0

theorem sph1_partition (hnd : C.Nodup) (w : Word n) :
    ((sph1 w).filter (isU0 C)).length + ((sph1 w).filter (inC C)).length + kw C w = 3 * n := by
  have h1 := length_filter_add (sph1 w) (inC C)
  rw [sph1_length] at h1
  let notC := (sph1 w).filter (fun y => !inC C y)
  have h2 := length_filter_add notC (fun y => decide (exc C y = 0))
  have ha : notC.filter (fun y => decide (exc C y = 0)) = (sph1 w).filter (isU0 C) := by
    simp only [notC, isU0, List.filter_filter]; apply List.filter_congr; intro y _; exact Bool.and_comm _ _
  have hb : notC.filter (fun y => !decide (exc C y = 0)) =
      (sph1 w).filter (fun y => !inC C y && decide (1 ≤ exc C y)) := by
    simp only [notC, List.filter_filter]; apply List.filter_congr; intro y _
    cases inC C y <;> cases h_ex : exc C y <;> simp
  rw [ha, hb] at h2; dsimp only [notC] at h2; unfold kw; omega

theorem van_wee_identity (hnd : C.Nodup) (hcov : IsCovering 1 C) (heven : n % 2 = 0) (hn : 1 ≤ n) :
    ((allWords n).map (zeta C)).sum + ((allWords n).map (loss C)).sum + 4 ^ n =
    (3 * n - 1) * ((allWords n).map (exc C)).sum + C.length := by
  let U0 := (allWords n).filter (isU0 C)
  let U1 := (allWords n).filter (isU1 C)
  -- Partition of allWords n into C, U0, U1
  have hpart : U0.length + U1.length + C.length = 4 ^ n := by
    have h1 := length_filter_add (allWords n) (inC C)
    rw [allWords_length, filter_C_length C hnd] at h1
    let notC := (allWords n).filter (fun y => !inC C y)
    have h2 := length_filter_add notC (fun y => decide (exc C y = 0))
    have ha : notC.filter (fun y => decide (exc C y = 0)) = U0 := by simp only [notC, U0, isU0, List.filter_filter]; apply List.filter_congr; intro y _; exact Bool.and_comm _ _
    have hb : notC.filter (fun y => !decide (exc C y = 0)) = U1 := by
      simp only [notC, U1, List.filter_filter]; apply List.filter_congr; intro y _
      simp only [isU1]; cases inC C y <;> cases h_ex : exc C y <;> simp [h_ex]
    rw [ha, hb] at h2; dsimp only [notC] at h2; omega
  -- ∑ zeta + |U0| = ∑_{v ∈ U0} H(v)
  have hzh : ((allWords n).map (zeta C)).sum + U0.length = (U0.map (H C)).sum := by
    have hz1 : ((allWords n).map (zeta C)).sum = (U0.map (fun x => H C x - 1)).sum := by
      rw [sum_map_filter_eq]; rfl
    rw [hz1, ← Nat.mul_one U0.length, ← sum_map_const U0 1, ← sum_map_add]
    apply sum_map_congr; intro x hx
    simp only [U0, List.mem_filter, isU0, Bool.and_eq_true, Bool.not_eq_true', inC,
      decide_eq_false_iff_not, decide_eq_true_eq] at hx
    have ⟨hp, _⟩ := shell_congruences C hcov heven hx.2.1
    omega
  -- ∑_{v ∈ U0} H(v) = ∑_{w ∈ allWords} exc(w) * |sph1(w) ∩ U0|
  have hcomm : (U0.map (H C)).sum =
      ((allWords n).map (fun w => exc C w * ((sph1 w).filter (isU0 C)).length)).sum := by
    have hl : (U0.map (H C)).sum =
        ((allWords n).map (fun v => ((allWords n).map (fun w =>
          if isU0 C v && decide (ham v w = 1) then exc C w else 0)).sum)).sum := by
      rw [sum_map_filter_eq]
      apply sum_map_congr; intro v _
      cases hu : isU0 C v
      · simp [sum_map_eq_zero]
      · simp only [Bool.true_and, ↓reduceIte, H, sph1, sum_map_filter_eq]
    rw [hl, sum_map_comm]
    apply sum_map_congr; intro w _
    rw [sph1, List.filter_filter, sum_filter_one, ← sum_map_mul_left]
    apply sum_map_congr; intro v _
    rw [ham_symm w v]
    cases isU0 C v <;> cases decide (ham v w = 1) <;> simp
  -- Pointwise identity for each w:
  --   exc(w) * |sph1(w) ∩ U0| + loss(w) + (if isU1 w then 1 else 0) = (3*n - 1) * exc(w)
  have hpt : ∀ w ∈ allWords n,
      exc C w * ((sph1 w).filter (isU0 C)).length + loss C w + (if isU1 C w then 1 else 0) =
      (3 * n - 1) * exc C w := by
    intro w _
    have hsp := sph1_partition C hnd w
    rw [sph1_C_length C hnd] at hsp
    by_cases hwC : w ∈ C
    · have hcovw := cov_eq_succ_sph1_if_mem C hnd hwC
      have hinc : inC C w = true := decide_eq_true hwC
      have hr : exc C w = (C.filter (fun c => decide (ham w c = 1))).length := by simp [exc, hcovw]
      have hu1 : isU1 C w = false := by simp [isU1, hinc]
      simp only [loss, hinc, hu1, ↓reduceIte, Bool.false_eq_true]
      by_cases hr1 : 1 ≤ exc C w
      · simp only [hr1, ↓reduceIte]
        have hle : exc C w + kw C w ≤ 3 * n := by omega
        have ha : ((sph1 w).filter (isU0 C)).length = 3 * n - exc C w - kw C w := by omega
        rw [ha, ← Nat.mul_add]
        have hsub : 3 * n - exc C w - kw C w + (exc C w - 1 + kw C w) = 3 * n - 1 := by omega
        rw [hsub, Nat.mul_comm, Nat.add_zero]
      · have hr0 : exc C w = 0 := by omega
        simp [hr0]
    · have hcovw := cov_eq_sph1_if_not_mem C hwC
      have hinc : inC C w = false := decide_eq_false hwC
      have hcp := cov_pos C hcov w
      have hr : exc C w + 1 = (C.filter (fun c => decide (ham w c = 1))).length := by simp [exc]; omega
      simp only [loss, hinc, Bool.false_eq_true, ↓reduceIte]
      by_cases hr1 : 1 ≤ exc C w
      · have hu1 : isU1 C w = true := by simp [isU1, hinc, hr1]
        simp only [hr1, hu1, ↓reduceIte]
        have ha : ((sph1 w).filter (isU0 C)).length = 3 * n - (exc C w + 1) - kw C w := by omega
        have hprod : 1 ≤ exc C w * (exc C w + kw C w) := Nat.mul_pos hr1 (by omega)
        rw [ha]
        have hmul : exc C w * (3 * n - (exc C w + 1) - kw C w) + exc C w * (exc C w + kw C w) =
            (3 * n - 1) * exc C w := by
          rw [← Nat.mul_add, Nat.mul_comm]
          congr 1; omega
        omega
      · have hr0 : exc C w = 0 := by omega
        simp [isU1, hinc, hr0]
  have hsum_pt := sum_map_congr hpt
  rw [sum_map_add, sum_map_add, sum_map_mul_left, ← sum_filter_one] at hsum_pt
  dsimp only [U1] at hpart; omega

/-- Key Lemma (Case 1): Every `c ∈ C` with `exc c ≥ 1` has `exc c + kw c ≥ 3`. -/
theorem cpos_line_bound (hnd : C.Nodup) {c : Word n} (hc : c ∈ C) (hr : 1 ≤ exc C c) :
    3 ≤ exc C c + kw C c := by
  have hcovc := cov_eq_succ_sph1_if_mem C hnd hc
  have hlen : 1 ≤ (C.filter (fun c' => decide (ham c c' = 1))).length := by simp [exc, hcovc] at hr; omega
  cases hf : C.filter (fun c' => decide (ham c c' = 1)) with
  | nil => rw [hf] at hlen; simp at hlen
  | cons c' _ =>
    have hm : c' ∈ C.filter (fun c' => decide (ham c c' = 1)) := by rw [hf]; exact List.mem_cons_self
    simp only [List.mem_filter, decide_eq_true_eq] at hm
    obtain ⟨i, a, ha, rfl⟩ := ham_eq_one_iff.mp hm.2
    let line := (allSyms.filter (fun b => decide (b ≠ c i))).map (upd c i)
    have hndL : line.Nodup := nodup_map_on (fun b1 hb1 _ _ he => (upd_inj (by simpa using hb1) he).2) (allSyms_nodup.filter _)
    have hsub : ∀ y ∈ line, y ∈ C.filter (fun x => decide (ham c x = 1)) ++
        (sph1 c).filter (fun y => !inC C y && decide (1 ≤ exc C y)) := by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      simp at hb
      have hcy : ham c (upd c i b) = 1 := ham_eq_one_iff.mpr ⟨i, b, hb, rfl⟩
      rw [List.mem_append]
      by_cases hyC : upd c i b ∈ C
      · exact Or.inl (by simp [hyC, hcy])
      · right
        simp only [List.mem_filter, mem_sph1, Bool.and_eq_true, Bool.not_eq_true', inC,
          decide_eq_false_iff_not, decide_eq_true_eq]
        refine ⟨hcy, hyC, ?_⟩
        have hne : c ≠ upd c i a := fun he => ha (by simpa using congrFun he i |>.symm)
        have hd1 : ham (upd c i b) c ≤ 1 := by rw [ham_symm]; omega
        have hd2 : ham (upd c i b) (upd c i a) ≤ 1 := by
          by_cases hba : b = a
          · subst hba; simp
          · have := ham_eq_one_iff.mpr ⟨i, a, by simp [Ne.symm hba], (upd_upd_same c i b a).symm⟩; omega
        have h2 : ([c, upd c i a] : List (Word n)).length ≤ (C.filter (fun x => decide (ham (upd c i b) x ≤ 1))).length :=
          length_le_of_nodup_sub (by simp [hne] : ([c, upd c i a] : List (Word n)).Nodup) (by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [hc, hm.1, hd1, hd2])
        simp [exc, cov] at h2 ⊢; omega
    have hle := length_le_of_nodup_sub hndL hsub
    rw [List.length_append, List.length_map, otherSyms_length] at hle
    simp only [exc, hcovc, kw] at *; omega

def isCase4 (w : Word n) : Bool :=
  isU1 C w && decide (exc C w = 1) && decide (kw C w = 0) && decide (1 ≤ H C w)

def isCleanPair (w : Word n) : Bool :=
  isU1 C w && decide (exc C w = 1) && decide (kw C w = 0) && decide (H C w = 0)

def pairOpp (w : Word n) : Word n :=
  match C.filter (fun c => decide (ham w c = 1)) with
  | c1 :: c2 :: _ => fun t => if c1 t ≠ w t then c1 t else c2 t
  | _ => w

def isCase5 (w : Word n) : Bool :=
  isCleanPair C w && decide (isU1 C (pairOpp C w)) && decide (3 ≤ exc C (pairOpp C w))

def isCase6 (w : Word n) : Bool :=
  isCleanPair C w && !(decide (isU1 C (pairOpp C w)) && decide (3 ≤ exc C (pairOpp C w)))

def isVz (x : Word n) : Bool := isU0 C x && decide (3 ≤ H C x)

theorem cleanPair_spec (hnd : C.Nodup) (hcov : IsCovering 1 C) {w : Word n}
    (hw : isCleanPair C w = true) :
    ∃ c1 c2 : Word n, ∃ i j : Fin n, ∃ a b : Sym,
      c1 ∈ C ∧ c2 ∈ C ∧ i ≠ j ∧ a ≠ w i ∧ b ≠ w j ∧
      c1 = upd w i a ∧ c2 = upd w j b ∧
      pairOpp C w = upd (upd w i a) j b ∧
      (∀ c, c ∈ C ∧ ham w c = 1 ↔ c = c1 ∨ c = c2) ∧
      isU1 C (pairOpp C w) = true ∧
      ham w (pairOpp C w) = 2 := by
  simp only [isCleanPair, isU1, Bool.and_eq_true, Bool.not_eq_true', inC,
    decide_eq_false_iff_not, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨hwC, _⟩, he1⟩, _⟩, hH0⟩ := hw
  have hcovw := cov_eq_sph1_if_not_mem C hwC
  have hlen : (C.filter (fun c => decide (ham w c = 1))).length = 2 := by
    have := cov_pos C hcov w; simp [exc] at he1; omega
  have hndf := hnd.filter (fun c => decide (ham w c = 1))
  cases hf : C.filter (fun c => decide (ham w c = 1)) with
  | nil => rw [hf] at hlen; simp at hlen
  | cons c1 rest =>
    cases rest with
    | nil => rw [hf] at hlen; simp at hlen
    | cons c2 tail =>
      cases tail with
      | cons _ _ => rw [hf] at hlen; simp at hlen
      | nil =>
        rw [hf, List.pairwise_cons] at hndf
        have h12 : c1 ≠ c2 := fun e => hndf.1 c2 (by simp) e
        have hiff : ∀ c, c ∈ C ∧ ham w c = 1 ↔ c = c1 ∨ c = c2 := by
          intro c
          have := (List.mem_filter (p := fun c => decide (ham w c = 1)) (x := c) (as := C))
          rw [hf] at this; simpa using this.symm
        have hc1 := (hiff c1).mpr (Or.inl rfl)
        have hc2 := (hiff c2).mpr (Or.inr rfl)
        obtain ⟨i, a, ha, heq1⟩ := ham_eq_one_iff.mp hc1.2
        obtain ⟨j, b, hb, heq2⟩ := ham_eq_one_iff.mp hc2.2
        have hec1 : exc C c1 = 0 := by
          have hmem : c1 ∈ sph1 w := mem_sph1.mpr hc1.2
          have hle := by
            have h0 : H C w = 0 := hH0
            exact sum_map_eq_zero (L := sph1 w) (f := exc C)
          have hle1 : exc C c1 ≤ H C w := by
            unfold H; clear hle
            generalize sph1 w = L at hmem ⊢
            induction L with
            | nil => simp at hmem
            | cons x t ih =>
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hmem with rfl | ht
              · omega
              · have := ih ht; omega
          omega
        have hij : i ≠ j := by
          intro e; subst e
          have hd : ham c1 c2 = 1 := by
            rw [heq1, heq2]
            have hab : a ≠ b := fun e => h12 (by rw [heq1, heq2, e])
            exact ham_eq_one_iff.mpr ⟨i, b, by simp [hab.symm], (upd_upd_same w i a b).symm⟩
          have hcv := cov_eq_succ_sph1_if_mem C hnd hc1.1
          have hpos : 1 ≤ (C.filter (fun c => decide (ham c1 c = 1))).length := by
            have hm : c2 ∈ C.filter (fun c => decide (ham c1 c = 1)) := by simp [hc2.1, hd]
            exact Nat.pos_of_ne_zero (fun h0 => by simp [List.eq_nil_of_length_eq_zero h0] at hm)
          unfold exc at hec1; omega
        let z := upd (upd w i a) j b
        have hpop : pairOpp C w = z := by
          unfold pairOpp; rw [hf]; funext t
          rw [heq1, heq2]
          by_cases hti : t = i
          · subst hti; simp [z, upd, hij, ha]
          · by_cases htj : t = j
            · subst htj; simp [z, upd, hij.symm]
            · simp [z, upd, hti, htj]
        have hdz1 : ham c1 z = 1 := by
          rw [heq1]; exact ham_eq_one_iff.mpr ⟨j, b, by simp [upd, hij.symm, hb], rfl⟩
        have hdz2 : ham c2 z = 1 := by
          rw [heq2]; exact ham_eq_one_iff.mpr ⟨i, a, by simp [upd, hij, ha], upd_comm w hij a b⟩
        have hzC : z ∉ C := by
          intro hm
          have hcv := cov_eq_succ_sph1_if_mem C hnd hc1.1
          have hpos : 1 ≤ (C.filter (fun c => decide (ham c1 c = 1))).length := by
            have hmf : z ∈ C.filter (fun c => decide (ham c1 c = 1)) := by simp [hm, hdz1]
            exact Nat.pos_of_ne_zero (fun h0 => by simp [List.eq_nil_of_length_eq_zero h0] at hmf)
          unfold exc at hec1; omega
        have hze : 1 ≤ exc C z := by
          have h2 : ([c1, c2] : List (Word n)).length ≤ (C.filter (fun c => decide (ham z c ≤ 1))).length :=
            length_le_of_nodup_sub (by simp [h12] : ([c1, c2] : List (Word n)).Nodup) (by
              intro c hc; simp at hc; rcases hc with rfl | rfl <;>
                simp [hc1.1, hc2.1, ham_symm, hdz1, hdz2])
          simp [exc, cov] at h2 ⊢; omega
        have hzu1 : isU1 C (pairOpp C w) = true := by rw [hpop]; simp [isU1, inC, hzC, hze]
        have hdwz : ham w (pairOpp C w) = 2 := by
          rw [hpop]; exact ham_eq_two_iff.mpr ⟨i, j, a, b, hij, ha, hb, rfl⟩
        exact ⟨c1, c2, i, j, a, b, hc1.1, hc2.1, hij, ha, hb, heq1, heq2, hpop, hiff, hzu1, hdwz⟩

theorem case6_has_vz (hnd : C.Nodup) (hcov : IsCovering 1 C) (heven : n % 2 = 0) {w : Word n}
    (hw : isCase6 C w = true) :
    1 ≤ ((sph1 w).filter (isVz C)).length := by
  simp only [isCase6, Bool.and_eq_true, Bool.not_eq_true'] at hw
  obtain ⟨hcp, hnot5⟩ := hw
  obtain ⟨c1, c2, i, j, a, b, _, _, hij, ha, hb, hc1eq, hc2eq, hpop, hiff, hzu1, hdwz⟩ :=
    cleanPair_spec C hnd hcov hcp
  simp only [isU1, Bool.and_eq_true, Bool.not_eq_true', inC, decide_eq_false_iff_not, decide_eq_true_eq] at hzu1
  have hze_le : exc C (pairOpp C w) ≤ 2 := by
    apply Classical.byContradiction; intro hgt
    have : (decide (isU1 C (pairOpp C w) = true) && decide (3 ≤ exc C (pairOpp C w))) = true := by
      simp [isU1, inC, hzu1.1, hzu1.2]; omega
    exact Bool.noConfusion (hnot5.symm.trans this)
  simp only [isCleanPair, isU1, Bool.and_eq_true, Bool.not_eq_true', inC,
    decide_eq_false_iff_not, decide_eq_true_eq] at hcp
  obtain ⟨⟨⟨⟨hwC, _⟩, hwe1⟩, hkw0⟩, hH0⟩ := hcp
  apply Classical.byContradiction; intro hnone
  have hfilt_nil : (sph1 w).filter (isVz C) = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hTz : T C w = exc C (pairOpp C w) := by
    unfold T
    apply sum_map_single (sph2_nodup w) (mem_sph2.mpr hdwz)
    intro y hy hyz
    rw [mem_sph2] at hy
    obtain ⟨p, q, ap, aq, hpq, hap, haq, rfl⟩ := ham_eq_two_iff.mp hy
    let xp := upd w p ap; let xq := upd w q aq
    have hnotboth : ¬ ((xp = c1 ∨ xp = c2) ∧ (xq = c1 ∨ xq = c2)) := by
      intro ⟨hp12, hq12⟩
      apply hyz
      rw [hpop]
      rcases hp12 with h1 | h2 <;> rcases hq12 with h3 | h4
      · exact absurd (hpq (upd_inj hap (h1.trans h3.symm)).1) not_false
      · rw [hc1eq] at h1; rw [hc2eq] at h4
        obtain ⟨rfl, rfl⟩ := upd_inj hap h1; obtain ⟨rfl, rfl⟩ := upd_inj haq h4; rfl
      · rw [hc2eq] at h2; rw [hc1eq] at h3
        obtain ⟨rfl, rfl⟩ := upd_inj hap h2; obtain ⟨rfl, rfl⟩ := upd_inj haq h3
        exact upd_comm w hpq ap aq
      · exact absurd (hpq (upd_inj hap (h2.trans h4.symm)).1) not_false
    have has_bad_x : ∃ x, ham w x = 1 ∧ ham x (upd (upd w p ap) q aq) = 1 ∧ x ∉ C := by
      by_cases hpx : xp = c1 ∨ xp = c2
      · have hqx : ¬ (xq = c1 ∨ xq = c2) := fun h => hnotboth ⟨hpx, h⟩
        refine ⟨xq, ham_eq_one_iff.mpr ⟨q, aq, haq, rfl⟩,
          ham_eq_one_iff.mpr ⟨p, ap, by simp [xq, upd, hpq, hap], upd_comm w hpq ap aq⟩,
          fun h => hqx ((hiff xq).mp ⟨h, ham_eq_one_iff.mpr ⟨q, aq, haq, rfl⟩⟩)⟩
      · refine ⟨xp, ham_eq_one_iff.mpr ⟨p, ap, hap, rfl⟩,
          ham_eq_one_iff.mpr ⟨q, aq, by simp [xp, upd, hpq.symm, haq], rfl⟩,
          fun h => hpx ((hiff xp).mp ⟨h, ham_eq_one_iff.mpr ⟨p, ap, hap, rfl⟩⟩)⟩
    obtain ⟨x, hwx, hxy, hxC⟩ := has_bad_x
    have hxe0 : exc C x = 0 := by
      apply Classical.byContradiction; intro hne
      have hm : x ∈ (sph1 w).filter (fun y => !inC C y && decide (1 ≤ exc C y)) := by
        simp [mem_sph1, hwx, inC, hxC]; omega
      have hnil := List.eq_nil_of_length_eq_zero hkw0
      rw [hnil] at hm; simp at hm
    have hHx_odd := (shell_congruences C hcov heven hxC).1
    have hHx_lt3 : H C x < 3 := by
      apply Classical.byContradiction; intro hge
      have hm : x ∈ (sph1 w).filter (isVz C) := by
        simp [mem_sph1, hwx, isVz, isU0, inC, hxC, hxe0]; omega
      rw [hfilt_nil] at hm; simp at hm
    have hHx1 : H C x = 1 := by omega
    have hwy : w ≠ upd (upd w p ap) q aq := fun e => by
      have := ham_eq_two_iff.mpr ⟨p, q, ap, aq, hpq, hap, haq, e⟩; simp at this
    have htwo := le_sum_map_two (sph1_nodup x) hwy (mem_sph1.mpr (by rw [ham_symm]; exact hwx))
      (mem_sph1.mpr hxy) (exc C)
    change exc C w + exc C (upd (upd w p ap) q aq) ≤ H C x at htwo
    omega
  have ⟨_, hmod3⟩ := shell_congruences C hcov heven hwC
  rw [hH0, hTz] at hmod3
  omega

theorem cleanPair_card_bound (hnd : C.Nodup) (hcov : IsCovering 1 C) (p : Word n → Bool)
    (hp : ∀ w, p w = true → isCleanPair C w = true) (z : Word n) :
    2 * ((allWords n).filter (fun w => p w && decide (pairOpp C w = z))).length ≤
    (exc C z + 1) * exc C z := by
  let S5 := (allWords n).filter (fun w => p w && decide (pairOpp C w = z))
  let Cz := C.filter (fun c => decide (ham z c = 1))
  let pairs := Cz.flatMap (fun c1 => (Cz.filter (fun c2 => decide (c2 ≠ c1))).map (fun c2 => (c1, c2)))
  let mk (w : Word n) : List (Word n × Word n) :=
    match C.filter (fun c => decide (ham w c = 1)) with
    | c1 :: c2 :: _ => [(c1, c2), (c2, c1)]
    | _ => []
  have hmk_len : ∀ w ∈ S5, (mk w).length = 2 := by
    intro w hw
    simp only [S5, List.mem_filter, Bool.and_eq_true] at hw
    obtain ⟨c1, c2, i, j, a, b, _, _, hij, ha, _, e1, e2, _, hiff, _, _⟩ := cleanPair_spec C hnd hcov (hp w hw.2.1)
    have hlen : (C.filter (fun c => decide (ham w c = 1))).length = 2 := by
      have h12 : c1 ≠ c2 := fun e => hij (upd_inj ha (e1.symm.trans (e.trans e2))).1
      exact (nodup_two_iff (hnd.filter _)).mpr ⟨c1, c2, h12, fun c => by simpa using hiff c⟩
    unfold mk
    cases hf : C.filter (fun c => decide (ham w c = 1)) with
    | nil => rw [hf] at hlen; simp at hlen
    | cons _ t => cases t with | nil => rw [hf] at hlen; simp at hlen | cons _ _ => rfl
  have hmk_prop : ∀ w ∈ S5, ∃ c1 c2, mk w = [(c1, c2), (c2, c1)] ∧
      c1 ≠ c2 ∧ c1 ∈ Cz ∧ c2 ∈ Cz ∧
      (∀ t, w t = if c1 t = z t then c2 t else c1 t) ∧
      (∀ t, w t = if c2 t = z t then c1 t else c2 t) := by
    intro w hw
    simp only [S5, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨c1, c2, i, j, a, b, hc1, hc2, hij, ha, hb, e1, e2, hpop, hiff, _, _⟩ :=
      cleanPair_spec C hnd hcov (hp w hw.2.1)
    have hz : z = upd (upd w i a) j b := hw.2.2.symm.trans hpop
    have h12 : c1 ≠ c2 := fun e => hij (upd_inj ha (e1.symm.trans (e.trans e2))).1
    have hlen : (C.filter (fun c => decide (ham w c = 1))).length = 2 :=
      (nodup_two_iff (hnd.filter _)).mpr ⟨c1, c2, h12, fun c => by simpa using hiff c⟩
    have hc1z : c1 ∈ Cz := by
      simp only [Cz, List.mem_filter, decide_eq_true_eq]
      refine ⟨hc1, ?_⟩; rw [ham_symm, hz, e1]
      exact ham_eq_one_iff.mpr ⟨j, b, by simp [upd, hij.symm, hb], rfl⟩
    have hc2z : c2 ∈ Cz := by
      simp only [Cz, List.mem_filter, decide_eq_true_eq]
      refine ⟨hc2, ?_⟩; rw [ham_symm, hz, e2]
      exact ham_eq_one_iff.mpr ⟨i, a, by simp [upd, hij, ha], upd_comm w hij a b⟩
    have hrec : ∀ t, w t = if c1 t = z t then c2 t else c1 t := by
      intro t; rw [hz, e1, e2]
      by_cases hti : t = i
      · subst hti; simp [upd, hij]
      · by_cases htj : t = j
        · subst htj; simp [upd, hij.symm, hb.symm]
        · simp [upd, hti, htj]
    have hrec_sw : ∀ t, w t = if c2 t = z t then c1 t else c2 t := by
      intro t; rw [hz, e1, e2]
      by_cases htj : t = j
      · subst htj; simp [upd, hij.symm]
      · by_cases hti : t = i
        · subst hti; simp [upd, hij, ha.symm]
        · simp [upd, htj, hti]
    unfold mk
    cases hf : C.filter (fun c => decide (ham w c = 1)) with
    | nil => rw [hf] at hlen; simp at hlen
    | cons d1 t =>
      cases t with
      | nil => rw [hf] at hlen; simp at hlen
      | cons d2 r =>
        cases r with
        | cons _ _ => rw [hf] at hlen; simp at hlen
        | nil =>
          have hd1 : d1 = c1 ∨ d1 = c2 := (hiff d1).mp (by
            have : d1 ∈ C.filter (fun c => decide (ham w c = 1)) := by rw [hf]; exact List.mem_cons_self
            simpa using this)
          have hd2 : d2 = c1 ∨ d2 = c2 := (hiff d2).mp (by
            have : d2 ∈ C.filter (fun c => decide (ham w c = 1)) := by rw [hf]; simp
            simpa using this)
          have hndf := hnd.filter (fun c => decide (ham w c = 1))
          rw [hf, List.pairwise_cons] at hndf
          have hd12 : d1 ≠ d2 := fun e => hndf.1 d2 (by simp) e
          rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hd12
          · rw [h1, h2]; exact ⟨c1, c2, rfl, h12, hc1z, hc2z, hrec, hrec_sw⟩
          · rw [h1, h2]; exact ⟨c2, c1, rfl, h12.symm, hc2z, hc1z, hrec_sw, hrec⟩
          · exact absurd (h1.trans h2.symm) hd12
  have hfm_nd : (S5.flatMap mk).Nodup := by
    apply nodup_flatMap ((allWords_nodup n).filter _)
    · intro w hw
      obtain ⟨c1, c2, hm, h12, _, _, _, _⟩ := hmk_prop w hw
      rw [hm]; simp [Prod.mk.injEq, h12]
    · intro w1 hw1 w2 hw2 h12 y hy1 hy2
      obtain ⟨a1, b1, hm1, _, _, _, hr1, hr1s⟩ := hmk_prop w1 hw1
      obtain ⟨a2, b2, hm2, _, _, _, hr2, hr2s⟩ := hmk_prop w2 hw2
      rw [hm1] at hy1; rw [hm2] at hy2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy1 hy2
      apply h12; funext t
      rcases hy1 with rfl | rfl <;> rcases hy2 with he | he <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      · exact (hr1 t).trans (hr2 t).symm
      · exact (hr1 t).trans (hr2s t).symm
      · exact (hr1s t).trans (hr2 t).symm
      · exact (hr1s t).trans (hr2s t).symm
  have hfm_sub : ∀ y ∈ S5.flatMap mk, y ∈ pairs := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := List.mem_flatMap.mp hy
    obtain ⟨c1, c2, hm, h12, hc1z, hc2z, _, _⟩ := hmk_prop w hw
    rw [hm] at hyw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hyw
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rcases hyw with rfl | rfl
    · exact ⟨c1, hc1z, c2, ⟨hc2z, h12.symm⟩, rfl⟩
    · exact ⟨c2, hc2z, c1, ⟨hc1z, h12⟩, rfl⟩
  have hfm_len : (S5.flatMap mk).length = 2 * S5.length := by
    rw [List.length_flatMap, sum_map_congr (fun w hw => hmk_len w hw), sum_map_const, Nat.mul_comm]
  have hpairs_len : pairs.length ≤ Cz.length * (Cz.length - 1) := by
    simp only [pairs, List.length_flatMap]
    have hf : ∀ c1 ∈ Cz, ((Cz.filter (fun c2 => decide (c2 ≠ c1))).map (fun c2 => (c1, c2))).length = Cz.length - 1 := by
      intro c1 hc1
      rw [List.length_map]
      have ha := length_filter_add Cz (fun c2 => decide (c2 = c1))
      have h1 : (Cz.filter (fun c2 => decide (c2 = c1))).length = 1 :=
        (nodup_singleton_iff ((hnd.filter _).filter _)).mpr ⟨c1, fun x => by
          simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]; rintro rfl; simpa [Cz] using hc1⟩
      have h2 : Cz.filter (fun c2 => !decide (c2 = c1)) = Cz.filter (fun c2 => decide (c2 ≠ c1)) := by
        apply List.filter_congr; intro x _; simp
      rw [h1, h2] at ha; omega
    rw [sum_map_congr hf, sum_map_const]; exact Nat.le_refl _
  have hcz_le : Cz.length ≤ exc C z + 1 := by
    have hsub : ∀ c ∈ Cz, c ∈ C.filter (fun c => decide (ham z c ≤ 1)) := by
      intro c hc; simp [Cz] at hc; simp [hc.1, hc.2]
    have := length_le_of_nodup_sub (hnd.filter _) hsub
    have hcp := cov_pos C hcov z
    dsimp only [Cz] at *; simp [exc, cov] at this hcp ⊢; omega
  have hle := length_le_of_nodup_sub hfm_nd hfm_sub
  have hmul : Cz.length * (Cz.length - 1) ≤ (exc C z + 1) * exc C z :=
    Nat.mul_le_mul hcz_le (by omega)
  change 2 * S5.length ≤ (exc C z + 1) * exc C z; omega

theorem case5_card_bound (hnd : C.Nodup) (hcov : IsCovering 1 C) (z : Word n) :
    2 * ((allWords n).filter (fun w => isCase5 C w && decide (pairOpp C w = z))).length ≤
    (exc C z + 1) * exc C z :=
  cleanPair_card_bound C hnd hcov (isCase5 C) (fun _ h => by simp [isCase5] at h; exact h.1.1) z

/-- Refinement for `c ∈ C` with `exc c = 1`: the two other words on the line `{c, c'}`
    lie in `sph1 c ∩ U1` and are adjacent to each other (`kw ≥ 1`), so neither is in `Case 4`. -/
theorem cpos_eq1_case4_bound (hnd : C.Nodup) {c : Word n} (hc : c ∈ C) (hr : exc C c = 1) :
    ((sph1 c).filter (isCase4 C)).length + 2 ≤ kw C c := by
  have hcovc := cov_eq_succ_sph1_if_mem C hnd hc
  have hlen : (C.filter (fun c' => decide (ham c c' = 1))).length = 1 := by simp [exc, hcovc] at hr; omega
  obtain ⟨c', hiff'⟩ := (nodup_singleton_iff (hnd.filter _)).mp hlen
  have hcm : c' ∈ C ∧ ham c c' = 1 := by simpa using (hiff' c').mpr rfl
  obtain ⟨i, a, ha, rfl⟩ := ham_eq_one_iff.mp hcm.2
  have hsub : ∀ b, b ≠ c i → b ≠ a →
      upd c i b ∈ (sph1 c).filter (fun y => (!inC C y && decide (1 ≤ exc C y)) && !isCase4 C y) := by
    intro b hbc hba
    have hcy : ham c (upd c i b) = 1 := ham_eq_one_iff.mpr ⟨i, b, hbc, rfl⟩
    have hyC : upd c i b ∉ C := by
      intro hm
      have he : upd c i b = upd c i a := (hiff' (upd c i b)).mp (by simp [hm, hcy])
      exact hba (by simpa [upd] using congrFun he i)
    have hne : c ≠ upd c i a := fun he => ha (by simpa using (congrFun he i).symm)
    have hye : 1 ≤ exc C (upd c i b) := by
      have hd1 : ham (upd c i b) c ≤ 1 := by rw [ham_symm]; omega
      have hd2 : ham (upd c i b) (upd c i a) ≤ 1 := by
        have := ham_eq_one_iff.mpr ⟨i, a, by simp [Ne.symm hba], (upd_upd_same c i b a).symm⟩; omega
      have h2 : ([c, upd c i a] : List (Word n)).length ≤ (C.filter (fun x => decide (ham (upd c i b) x ≤ 1))).length :=
        length_le_of_nodup_sub (by simp [hne]) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [hc, hcm.1, hd1, hd2])
      simp [exc, cov] at h2 ⊢; omega
    -- Find the third symbol d ∉ {c i, a, b}
    have hex_d : ∃ d : Sym, d ≠ c i ∧ d ≠ a ∧ d ≠ b := by
      have hlen2 : (allSyms.filter (fun d => decide (d ≠ c i) && decide (d ≠ a))).length = 2 :=
        otherSyms2_length (c i) a ha.symm
      obtain ⟨d1, d2, hd12, hiffd⟩ := (nodup_two_iff (allSyms_nodup.filter _)).mp hlen2
      by_cases hb1 : d1 = b
      · have hd2p : d2 ≠ c i ∧ d2 ≠ a := by simpa using (hiffd d2).mpr (Or.inr rfl)
        exact ⟨d2, hd2p.1, hd2p.2, fun e => hd12 (hb1.trans e.symm)⟩
      · have hd1p : d1 ≠ c i ∧ d1 ≠ a := by simpa using (hiffd d1).mpr (Or.inl rfl)
        exact ⟨d1, hd1p.1, hd1p.2, hb1⟩
    obtain ⟨d, hdc, hda, hdb⟩ := hex_d
    have hcd : ham c (upd c i d) = 1 := ham_eq_one_iff.mpr ⟨i, d, hdc, rfl⟩
    have hdC : upd c i d ∉ C := by
      intro hm
      have he : upd c i d = upd c i a := (hiff' (upd c i d)).mp (by simp [hm, hcd])
      exact hda (by simpa [upd] using congrFun he i)
    have hde : 1 ≤ exc C (upd c i d) := by
      have hd1 : ham (upd c i d) c ≤ 1 := by rw [ham_symm]; omega
      have hd2 : ham (upd c i d) (upd c i a) ≤ 1 := by
        have := ham_eq_one_iff.mpr ⟨i, a, by simp [Ne.symm hda], (upd_upd_same c i d a).symm⟩; omega
      have h2 : ([c, upd c i a] : List (Word n)).length ≤ (C.filter (fun x => decide (ham (upd c i d) x ≤ 1))).length :=
        length_le_of_nodup_sub (by simp [hne]) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [hc, hcm.1, hd1, hd2])
      simp [exc, cov] at h2 ⊢; omega
    have hkw_pos : 1 ≤ kw C (upd c i b) := by
      have hbd : ham (upd c i b) (upd c i d) = 1 :=
        ham_eq_one_iff.mpr ⟨i, d, by simp [hdb], (upd_upd_same c i b d).symm⟩
      have hm : upd c i d ∈ (sph1 (upd c i b)).filter (fun y => !inC C y && decide (1 ≤ exc C y)) := by
        simp [mem_sph1, hbd, inC, hdC, hde]
      exact Nat.pos_of_ne_zero (fun h0 => by simp [List.eq_nil_of_length_eq_zero h0] at hm)
    have hnot4 : isCase4 C (upd c i b) = false := by simp [isCase4]; omega
    simp [mem_sph1, hcy, inC, hyC, hye, hnot4]
  let L2 := (allSyms.filter (fun b => decide (b ≠ c i) && decide (b ≠ a))).map (upd c i)
  have hnd2 : L2.Nodup := nodup_map_on (fun _ _ _ _ he => by simpa [upd] using congrFun he i) (allSyms_nodup.filter _)
  have hle2 : 2 ≤ ((sph1 c).filter (fun y => (!inC C y && decide (1 ≤ exc C y)) && !isCase4 C y)).length := by
    have := length_le_of_nodup_sub hnd2 (fun y hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy; simp at hb; exact hsub b hb.1 hb.2)
    rw [List.length_map, otherSyms2_length (c i) a ha.symm] at this; exact this
  have hsplit := length_filter_add ((sph1 c).filter (fun y => !inC C y && decide (1 ≤ exc C y))) (isCase4 C)
  have ha1 : (((sph1 c).filter (fun y => !inC C y && decide (1 ≤ exc C y))).filter (isCase4 C)) =
      (sph1 c).filter (isCase4 C) := by
    rw [List.filter_filter]; apply List.filter_congr; intro y _
    cases h4 : isCase4 C y
    · simp
    · simp only [isCase4, isU1, Bool.and_eq_true] at h4; simp [h4.1.1.1.1, h4.1.1.1.2]
  have ha2 : (((sph1 c).filter (fun y => !inC C y && decide (1 ≤ exc C y))).filter (fun y => !isCase4 C y)) =
      (sph1 c).filter (fun y => (!inC C y && decide (1 ≤ exc C y)) && !isCase4 C y) := by
    rw [List.filter_filter]; apply List.filter_congr; intro y _; exact Bool.and_comm _ _
  rw [ha1, ha2] at hsplit; change _ = kw C c at hsplit; omega

def isCase6a1 (w : Word n) : Bool :=
  isCase6 C w && decide (exc C (pairOpp C w) = 1) && decide (((sph1 w).filter (isVz C)).length = 1)

def isCase6a2 (w : Word n) : Bool :=
  isCase6 C w && decide (exc C (pairOpp C w) = 1) && decide (2 ≤ ((sph1 w).filter (isVz C)).length)

def isCase6b (w : Word n) : Bool :=
  isCase6 C w && decide (exc C (pairOpp C w) = 2)

theorem case6_sum_of_support {α : Type _} [DecidableEq α] {L S : List α} (hL : L.Nodup) (hS : S.Nodup)
    (hSL : ∀ s ∈ S, s ∈ L) (f : α → Nat) (hz : ∀ y ∈ L, y ∉ S → f y = 0) :
    (L.map f).sum = (S.map f).sum := by
  have hfl := sum_map_filter_add L (fun y => decide (y ∈ S)) f
  have hzero : ((L.filter (fun y => !decide (y ∈ S))).map f).sum = 0 :=
    sum_map_eq_zero (fun y hy => by simp at hy; exact hz y hy.1 hy.2)
  have hfilt_eq : ((L.filter (fun y => decide (y ∈ S))).map f).sum = (S.map f).sum := by
    apply sum_map_perm
    have hndf := hL.filter (fun y => decide (y ∈ S))
    have heq : ∀ y, y ∈ L.filter (fun y => decide (y ∈ S)) ↔ y ∈ S := by
      intro y; simp; intro h; exact hSL y h
    have hperm : ∀ (S A : List α), A.Nodup → S.Nodup → (∀ y, y ∈ A ↔ y ∈ S) → A.Perm S := by
      intro S
      induction S with
      | nil =>
        intro A _ _ heq
        cases A with
        | nil => exact List.Perm.nil
        | cons a _ => exact absurd ((heq a).mp List.mem_cons_self) (by simp)
      | cons s t ih =>
        intro A hA hS heq
        rw [List.nodup_cons] at hS
        have hsA : s ∈ A := (heq s).mpr List.mem_cons_self
        have hpe : A.Perm (s :: A.erase s) := List.perm_cons_erase hsA
        apply hpe.trans
        apply List.Perm.cons s
        apply ih (A.erase s) (hA.erase s) hS.2
        intro y
        by_cases hys : y = s
        · subst hys
          have hns : y ∉ A.erase y := (List.nodup_cons.mp (hpe.nodup_iff.mp hA)).1
          simp [hns, hS.1]
        · rw [List.mem_erase_of_ne hys, heq y]; simp [hys]
    exact hperm S _ hndf hS heq
  omega

theorem case4_has_cpos (hnd : C.Nodup) (hcov : IsCovering 1 C) {w : Word n}
    (hw : isCase4 C w = true) :
    1 ≤ ((sph1 w).filter (isCpos C)).length := by
  simp only [isCase4, isU1, Bool.and_eq_true, Bool.not_eq_true', inC,
    decide_eq_false_iff_not, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hkw0⟩, hH1⟩ := hw
  apply Classical.byContradiction; intro hnone
  have hcp_nil : (sph1 w).filter (isCpos C) = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hkw_nil : (sph1 w).filter (fun y => !inC C y && decide (1 ≤ exc C y)) = [] :=
    List.eq_nil_of_length_eq_zero hkw0
  have hHz : H C w = 0 := by
    apply sum_map_eq_zero; intro y hy
    apply Classical.byContradiction; intro hne
    by_cases hyC : y ∈ C
    · have : y ∈ (sph1 w).filter (isCpos C) := by simp [hy, isCpos, inC, hyC]; omega
      rw [hcp_nil] at this; simp at this
    · have : y ∈ (sph1 w).filter (fun y => !inC C y && decide (1 ≤ exc C y)) := by
        simp [hy, inC, hyC]; omega
      rw [hkw_nil] at this; simp at this
  omega

/-- If `w` is in `Case 6a1` (so `exc(pairOpp w) = 1` and `sph1 w ∩ Vz = {x}`),
    and `x ∈ U0` has every neighbor in `sph1 x` of excess `≤ 1`, then writing `w = upd x p d`,
    `w`'s two codewords `c1 = upd w i a`, `c2 = upd w j b` satisfy `p ≠ i, p ≠ j`,
    and both `upd x i a` and `upd x j b` have excess `1`. -/
theorem case6a1_pair_spec (hnd : C.Nodup) (hcov : IsCovering 1 C) (heven : n % 2 = 0)
    {x w : Word n} (hx : isVz C x = true) (hHle : ∀ y ∈ sph1 x, exc C y ≤ 1)
    (hxw : ham x w = 1) (hw : isCase6a1 C w = true) :
    ∃ p i j : Fin n, ∃ d a b : Sym,
      p ≠ i ∧ p ≠ j ∧ i ≠ j ∧ d ≠ x p ∧ a ≠ x i ∧ b ≠ x j ∧
      w = upd x p d ∧
      upd (upd x p d) i a ∈ C ∧
      upd (upd x p d) j b ∈ C ∧
      pairOpp C w = upd (upd (upd x p d) i a) j b ∧
      exc C (upd x i a) = 1 ∧
      exc C (upd x j b) = 1 := by
  simp only [isCase6a1, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨h6, hze1⟩, hvz1⟩ := hw
  simp only [isCase6, Bool.and_eq_true] at h6
  obtain ⟨c1, c2, i, j, a, b, hc1, hc2, hij, ha, hb, e1, e2, hpop, hiff, _, hdwz⟩ :=
    cleanPair_spec C hnd hcov h6.1
  have hcp := h6.1
  simp only [isCleanPair, isU1, Bool.and_eq_true, Bool.not_eq_true', inC,
    decide_eq_false_iff_not, decide_eq_true_eq] at hcp
  obtain ⟨⟨⟨⟨hwC, _⟩, hwe1⟩, hkw0⟩, hH0⟩ := hcp
  have hwx : ham w x = 1 := by rw [ham_symm]; exact hxw
  have hx_mem : x ∈ (sph1 w).filter (isVz C) := by simp [mem_sph1, hwx, hx]
  have hx_only : ∀ u ∈ sph1 w, isVz C u = true → u = x := by
    intro u hu hv
    obtain ⟨u0, hiff0⟩ := (nodup_singleton_iff ((sph1_nodup w).filter _)).mp hvz1
    exact ((hiff0 u).mp (by simp [hu, hv])).trans ((hiff0 x).mp hx_mem).symm
  -- Helper: any u ∈ sph1 w \ {c1, c2, x} is in U0 \ Vz, so forces all sph1 u \ {w} to have exc = 0.
  have kill_mid : ∀ u y : Word n, ham w u = 1 → ham u y = 1 → ham w y = 2 →
      u ≠ c1 → u ≠ c2 → u ≠ x → exc C y = 0 := by
    intro u y hwu huy hwy huc1 huc2 hux
    have huC : u ∉ C := fun hm => by
      rcases (hiff u).mp ⟨hm, hwu⟩ with rfl | rfl <;> contradiction
    have hue0 : exc C u = 0 := by
      apply Classical.byContradiction; intro hne
      have hm : u ∈ (sph1 w).filter (fun z => !inC C z && decide (1 ≤ exc C z)) := by
        simp [mem_sph1, hwu, inC, huC]; omega
      rw [List.eq_nil_of_length_eq_zero hkw0] at hm; simp at hm
    have hodd := (shell_congruences C hcov heven huC).1
    have hlt3 : H C u < 3 := by
      apply Classical.byContradiction; intro hge
      exact hux (hx_only u (mem_sph1.mpr hwu) (by simp [isVz, isU0, inC, huC, hue0]; omega))
    have hne_wy : w ≠ y := fun e => by subst e; simp at hwy
    have htwo := le_sum_map_two (sph1_nodup u) hne_wy (mem_sph1.mpr (by rw [ham_symm]; exact hwu))
      (mem_sph1.mpr huy) (exc C)
    change exc C w + exc C y ≤ H C u at htwo
    omega
  obtain ⟨p, d, hd, hw_eq⟩ := ham_eq_one_iff.mp hxw
  have hx_eq : x = upd w p (x p) := by
    funext t; rw [hw_eq]; by_cases htp : t = p <;> simp [upd, htp]
  have hdxp : x p ≠ w p := by rw [hw_eq]; simp [upd, hd.symm]
  have ha_ne_xp : ∀ (_ : p = i), a ≠ x i := fun hpi he => by
    subst hpi
    have hcx : c1 = x := by rw [e1, hx_eq, he]
    simp only [isVz, isU0, inC, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    exact hx.1.1 (hcx ▸ hc1)
  have hb_ne_xp : ∀ (_ : p = j), b ≠ x j := fun hpj he => by
    subst hpj
    have hcx : c2 = x := by rw [e2, hx_eq, he]
    simp only [isVz, isU0, inC, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    exact hx.1.1 (hcx ▸ hc2)
  have hx_ne_c1 : x ≠ c1 := by
    simp only [isVz, isU0, inC, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    intro e; exact hx.1.1 (e ▸ hc1)
  have hx_ne_c2 : x ≠ c2 := by
    simp only [isVz, isU0, inC, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    intro e; exact hx.1.1 (e ▸ hc2)
  -- Every y ∈ sph2 w with exc y > 0 lies in the support S of pairOpp w and upd x i a / upd x j b.
  have mem_supp : ∀ y ∈ sph2 w, exc C y ≠ 0 →
      y = pairOpp C w ∨ (p ≠ i ∧ y = upd x i a) ∨ (p ≠ j ∧ y = upd x j b) := by
    intro y hy hye
    rw [mem_sph2] at hy
    obtain ⟨r, s, ar, as_, hrs, har, has_, rfl⟩ := ham_eq_two_iff.mp hy
    let ur := upd w r ar; let us := upd w s as_
    have hr_in : ur = c1 ∨ ur = c2 ∨ ur = x := by
      apply Classical.byContradiction; intro h
      simp only [not_or] at h
      exact hye (kill_mid ur (upd (upd w r ar) s as_) (ham_eq_one_iff.mpr ⟨r, ar, har, rfl⟩)
        (ham_eq_one_iff.mpr ⟨s, as_, by simp [ur, upd, hrs.symm, has_], rfl⟩) hy h.1 h.2.1 h.2.2)
    have hs_in : us = c1 ∨ us = c2 ∨ us = x := by
      apply Classical.byContradiction; intro h
      simp only [not_or] at h
      exact hye (kill_mid us (upd (upd w r ar) s as_) (ham_eq_one_iff.mpr ⟨s, as_, has_, rfl⟩)
        (ham_eq_one_iff.mpr ⟨r, ar, by simp [us, upd, hrs, har], upd_comm w hrs ar as_⟩) hy h.1 h.2.1 h.2.2)
    have merge : ∀ r1 s1 a1 b1, r1 ≠ s1 → a1 ≠ w r1 → b1 ≠ w s1 →
        (upd w r1 a1 = c1 ∨ upd w r1 a1 = c2 ∨ upd w r1 a1 = x) →
        (upd w s1 b1 = c1 ∨ upd w s1 b1 = c2 ∨ upd w s1 b1 = x) →
        upd (upd w r1 a1) s1 b1 = pairOpp C w ∨ (p ≠ i ∧ upd (upd w r1 a1) s1 b1 = upd x i a) ∨
          (p ≠ j ∧ upd (upd w r1 a1) s1 b1 = upd x j b) := by
      intro r1 s1 a1 b1 hne ha1 hb1 h1 h2
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact absurd (upd_inj ha1 (h1.trans h2.symm)).1 hne
      · obtain ⟨e_r, e_a⟩ := upd_inj ha1 (h1.trans e1)
        obtain ⟨e_s, e_b⟩ := upd_inj hb1 (h2.trans e2)
        subst e_r e_s e_a e_b; exact Or.inl hpop.symm
      · obtain ⟨e_r, e_a⟩ := upd_inj ha1 (h1.trans e1)
        obtain ⟨e_s, e_b⟩ := upd_inj hb1 (h2.trans hx_eq)
        subst e_r e_s e_a e_b
        exact Or.inr (Or.inl ⟨Ne.symm hne, by rw [upd_comm w hne, ← hx_eq]⟩)
      · obtain ⟨e_r, e_a⟩ := upd_inj ha1 (h1.trans e2)
        obtain ⟨e_s, e_b⟩ := upd_inj hb1 (h2.trans e1)
        subst e_r e_s e_a e_b; exact Or.inl (by rw [hpop, upd_comm w (Ne.symm hne)])
      · exact absurd (upd_inj ha1 (h1.trans h2.symm)).1 hne
      · obtain ⟨e_r, e_a⟩ := upd_inj ha1 (h1.trans e2)
        obtain ⟨e_s, e_b⟩ := upd_inj hb1 (h2.trans hx_eq)
        subst e_r e_s e_a e_b
        exact Or.inr (Or.inr ⟨Ne.symm hne, by rw [upd_comm w hne, ← hx_eq]⟩)
      · obtain ⟨e_r, e_a⟩ := upd_inj ha1 (h1.trans hx_eq)
        obtain ⟨e_s, e_b⟩ := upd_inj hb1 (h2.trans e1)
        subst e_r e_s e_a e_b; exact Or.inr (Or.inl ⟨hne, by rw [← hx_eq]⟩)
      · obtain ⟨e_r, e_a⟩ := upd_inj ha1 (h1.trans hx_eq)
        obtain ⟨e_s, e_b⟩ := upd_inj hb1 (h2.trans e2)
        subst e_r e_s e_a e_b; exact Or.inr (Or.inr ⟨hne, by rw [← hx_eq]⟩)
      · exact absurd (upd_inj ha1 (h1.trans h2.symm)).1 hne
    exact merge r s ar as_ hrs har has_ hr_in hs_in
  have hmod3 := (shell_congruences C hcov heven hwC).2
  rw [hH0] at hmod3
  by_cases hpi : p = i
  · exfalso
    have hpj : p ≠ j := hpi ▸ hij
    have hbx : b ≠ x j := by simpa [hw_eq, upd, hpj.symm] using hb
    have hy2_w : ham w (upd x j b) = 2 := by
      rw [hx_eq]; exact ham_eq_two_iff.mpr ⟨p, j, x p, b, hpj, hdxp, hb, rfl⟩
    have hne : pairOpp C w ≠ upd x j b := fun e => by
      rw [hpop, hx_eq] at e
      have h1 : a = x i := by simpa [hpi, upd, hij] using congrFun e i
      exact ha_ne_xp hpi h1
    have hT : T C w = exc C (pairOpp C w) + exc C (upd x j b) := by
      have := case6_sum_of_support (sph2_nodup w) (by simp [hne] : ([pairOpp C w, upd x j b] : List (Word n)).Nodup)
        (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> simp [mem_sph2, hdwz, hy2_w])
        (exc C) (fun y hy hyn => by
          apply Classical.byContradiction; intro hne0
          rcases mem_supp y hy hne0 with rfl | ⟨h, _⟩ | ⟨_, rfl⟩
          · exact hyn (by simp)
          · exact h hpi
          · exact hyn (by simp))
      simpa [T] using this
    have hle := hHle (upd x j b) (mem_sph1.mpr (ham_eq_one_iff.mpr ⟨j, b, hbx, rfl⟩))
    omega
  · by_cases hpj : p = j
    · exfalso
      have hax : a ≠ x i := by simpa [hw_eq, upd, Ne.symm hpi] using ha
      have hy1_w : ham w (upd x i a) = 2 := by
        rw [hx_eq]; exact ham_eq_two_iff.mpr ⟨p, i, x p, a, hpi, hdxp, ha, rfl⟩
      have hne : pairOpp C w ≠ upd x i a := fun e => by
        rw [hpop, hx_eq] at e
        have h1 : b = x j := by simpa [hpj, upd, hij.symm] using congrFun e j
        exact hb_ne_xp hpj h1
      have hT : T C w = exc C (pairOpp C w) + exc C (upd x i a) := by
        have := case6_sum_of_support (sph2_nodup w) (by simp [hne] : ([pairOpp C w, upd x i a] : List (Word n)).Nodup)
          (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> simp [mem_sph2, hdwz, hy1_w])
          (exc C) (fun y hy hyn => by
            apply Classical.byContradiction; intro hne0
            rcases mem_supp y hy hne0 with rfl | ⟨_, rfl⟩ | ⟨h, _⟩
            · exact hyn (by simp)
            · exact hyn (by simp)
            · exact h hpj)
        simpa [T] using this
      have hle := hHle (upd x i a) (mem_sph1.mpr (ham_eq_one_iff.mpr ⟨i, a, hax, rfl⟩))
      omega
    · have hax : a ≠ x i := by simpa [hw_eq, upd, Ne.symm hpi] using ha
      have hbx : b ≠ x j := by simpa [hw_eq, upd, Ne.symm hpj] using hb
      let y1 := upd x i a; let y2 := upd x j b
      have hy1_w : ham w y1 = 2 := by dsimp only [y1]; rw [hx_eq]; exact ham_eq_two_iff.mpr ⟨p, i, x p, a, hpi, hdxp, ha, rfl⟩
      have hy2_w : ham w y2 = 2 := by dsimp only [y2]; rw [hx_eq]; exact ham_eq_two_iff.mpr ⟨p, j, x p, b, hpj, hdxp, hb, rfl⟩
      have hne1 : pairOpp C w ≠ y1 := fun e => by
        rw [hpop, hw_eq] at e; exact hbx (by simpa [y1, upd, hij.symm] using congrFun e j)
      have hne2 : pairOpp C w ≠ y2 := fun e => by
        rw [hpop, hw_eq] at e; exact hax (by simpa [y2, upd, hij] using congrFun e i)
      have hne12 : y1 ≠ y2 := fun e => hij (upd_inj hax e).1
      have hT : T C w = exc C (pairOpp C w) + exc C y1 + exc C y2 := by
        have := case6_sum_of_support (sph2_nodup w) (by simp [hne1, hne2, hne12] : ([pairOpp C w, y1, y2] : List (Word n)).Nodup)
          (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl <;> simp [mem_sph2, hdwz, hy1_w, hy2_w])
          (exc C) (fun y hy hyn => by
            apply Classical.byContradiction; intro hne0
            rcases mem_supp y hy hne0 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hyn (by simp)
            · exact hyn (by simp [y1])
            · exact hyn (by simp [y2]))
        simp [T] at this ⊢; omega
      have hle1 := hHle y1 (mem_sph1.mpr (ham_eq_one_iff.mpr ⟨i, a, hax, rfl⟩))
      have hle2 := hHle y2 (mem_sph1.mpr (ham_eq_one_iff.mpr ⟨j, b, hbx, rfl⟩))
      dsimp only [y1, y2] at hT hle1 hle2
      refine ⟨p, i, j, d, a, b, hpi, hpj, hij, hd, hax, hbx, hw_eq, ?_, ?_, ?_, by omega, by omega⟩
      · rw [hw_eq] at e1; exact e1 ▸ hc1
      · rw [hw_eq] at e2; exact e2 ▸ hc2
      · rw [hpop, hw_eq]

theorem case6a1_not_two_on_h3 (hnd : C.Nodup) (hcov : IsCovering 1 C) (heven : n % 2 = 0)
    {x : Word n} (hx : isVz C x = true) (hH3 : H C x = 3) :
    ((sph1 x).filter (isCase6a1 C)).length ≤ 1 := by
  apply Classical.byContradiction; intro hgt
  cases hf : (sph1 x).filter (isCase6a1 C) with
  | nil => rw [hf] at hgt; simp at hgt
  | cons w1 rest =>
    cases rest with
    | nil => rw [hf] at hgt; simp at hgt
    | cons w2 _ =>
      have hndf := (sph1_nodup x).filter (isCase6a1 C)
      rw [hf, List.pairwise_cons] at hndf
      have h12 : w1 ≠ w2 := hndf.1 w2 List.mem_cons_self
      have hm1 : w1 ∈ (sph1 x).filter (isCase6a1 C) := by rw [hf]; exact List.mem_cons_self
      have hm2 : w2 ∈ (sph1 x).filter (isCase6a1 C) := by rw [hf]; simp
      simp only [List.mem_filter, mem_sph1] at hm1 hm2
      have hwe1 : exc C w1 = 1 := by
        have h := hm1.2; simp only [isCase6a1, isCase6, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.2
      have hwe2 : exc C w2 = 1 := by
        have h := hm2.2; simp only [isCase6a1, isCase6, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.2
      have hze1 : exc C (pairOpp C w1) = 1 := by
        have h := hm1.2; simp only [isCase6a1, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
      have hHle : ∀ y ∈ sph1 x, exc C y ≤ 1 := by
        intro y hy
        by_cases hy1 : y = w1
        · subst hy1; omega
        · by_cases hy2 : y = w2
          · subst hy2; omega
          · have hnd3 : ([w1, w2, y] : List (Word n)).Nodup := by simp [h12, Ne.symm hy1, Ne.symm hy2]
            have hfl := sum_map_filter_add (sph1 x) (fun u => decide (u ∈ ([w1, w2, y] : List (Word n)))) (exc C)
            have hsub : (((sph1 x).filter (fun u => decide (u ∈ ([w1, w2, y] : List (Word n))))).map (exc C)).sum =
                ([w1, w2, y].map (exc C)).sum :=
              case6_sum_of_support ((sph1_nodup x).filter _) hnd3
                (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl <;> simp [mem_sph1, hm1.1, hm2.1, hy])
                (exc C) (fun u hu hun => by simp only [List.mem_filter, decide_eq_true_eq] at hu; exact absurd hu.2 hun)
            change _ = H C x at hfl; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsub; omega
      obtain ⟨p, i, j, d, a, b, hpi, hpj, hij, hd, hax, hbx, hw1_eq, hc1, hc2, hpop1, hey1, hey2⟩ :=
        case6a1_pair_spec C hnd hcov heven hx hHle hm1.1 hm1.2
      -- Find which of upd x i a, upd x j b equals w2 (the unique 3 exc=1 neighbors of x are w1, y1, y2!)
      have hw2_mem : ∀ y ∈ sph1 x, exc C y = 1 → y = w1 ∨ y = upd x i a ∨ y = upd x j b := by
        intro y hy hye
        apply Classical.byContradiction; intro hnot
        have hne1 : y ≠ w1 := fun e => hnot (Or.inl e)
        have hne2 : y ≠ upd x i a := fun e => hnot (Or.inr (Or.inl e))
        have hne3 : y ≠ upd x j b := fun e => hnot (Or.inr (Or.inr e))
        have hw1_y1 : w1 ≠ upd x i a := fun e => hpi (upd_inj hd (hw1_eq.symm.trans e)).1
        have hw1_y2 : w1 ≠ upd x j b := fun e => hpj (upd_inj hd (hw1_eq.symm.trans e)).1
        have hy1_y2 : upd x i a ≠ upd x j b := fun e => hij (upd_inj hax e).1
        let S4 : List (Word n) := [w1, upd x i a, upd x j b, y]
        have hnd4 : S4.Nodup := by simp [S4, hw1_y1, hw1_y2, hy1_y2, Ne.symm hne1, Ne.symm hne2, Ne.symm hne3]
        have hfl := sum_map_filter_add (sph1 x) (fun u => decide (u ∈ S4)) (exc C)
        have hsub : (((sph1 x).filter (fun u => decide (u ∈ S4))).map (exc C)).sum = (S4.map (exc C)).sum :=
          case6_sum_of_support ((sph1_nodup x).filter _) hnd4
            (fun s hs => by
              simp only [S4, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl | rfl
              · simp [mem_sph1, hm1.1, S4]
              · simp [mem_sph1, ham_eq_one_iff.mpr ⟨i, a, hax, rfl⟩, S4]
              · simp [mem_sph1, ham_eq_one_iff.mpr ⟨j, b, hbx, rfl⟩, S4]
              · simp [hy, S4])
            (exc C) (fun u hu hun => by simp only [List.mem_filter, decide_eq_true_eq] at hu; exact absurd hu.2 hun)
        change _ = H C x at hfl; dsimp only [S4] at hfl hsub
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsub; omega
      obtain ⟨p2, i2, j2, d2, a2, b2, hp2i2, hp2j2, hi2j2, hd2, ha2, hb2, hw2e, hc2_1, hc2_2, _, he2_1, he2_2⟩ :=
        case6a1_pair_spec C hnd hcov heven hx hHle hm2.1 hm2.2
      -- Obtain c3 = upd (upd x i a) j b ∈ C
      have hc3 : upd (upd x i a) j b ∈ C := by
        have h2a := hw2_mem (upd x i2 a2) (mem_sph1.mpr (ham_eq_one_iff.mpr ⟨i2, a2, ha2, rfl⟩)) he2_1
        have h2b := hw2_mem (upd x j2 b2) (mem_sph1.mpr (ham_eq_one_iff.mpr ⟨j2, b2, hb2, rfl⟩)) he2_2
        have hne_ab : upd x i2 a2 ≠ upd x j2 b2 := fun e => hi2j2 (upd_inj ha2 e).1
        have hne_pa : upd x i2 a2 ≠ w2 := fun e => hp2i2 (upd_inj ha2 (e.trans hw2e)).1.symm
        have hne_pb : upd x j2 b2 ≠ w2 := fun e => hp2j2 (upd_inj hb2 (e.trans hw2e)).1.symm
        rcases hw2_mem w2 (mem_sph1.mpr hm2.1) hwe2 with h | hw2_i | hw2_j
        · exact absurd h.symm h12
        · -- w2 = upd x i a, so {upd x i2 a2, upd x j2 b2} = {w1, upd x j b}
          have heq_pi : upd x j b = upd x i2 a2 ∨ upd x j b = upd x j2 b2 := by
            rcases h2a with h1 | h1 | h1 <;> rcases h2b with h2 | h2 | h2
            · exact absurd (h1.trans h2.symm) hne_ab
            · exact absurd (h2.trans hw2_i.symm) hne_pb
            · exact Or.inr h2.symm
            · exact absurd (h1.trans hw2_i.symm) hne_pa
            · exact absurd (h1.trans hw2_i.symm) hne_pa
            · exact absurd (h1.trans hw2_i.symm) hne_pa
            · exact Or.inl h1.symm
            · exact absurd (h2.trans hw2_i.symm) hne_pb
            · exact absurd (h1.trans h2.symm) hne_ab
          rcases heq_pi with he | he
          · obtain ⟨rfl, rfl⟩ := upd_inj hbx he; rwa [← hw2e, hw2_i] at hc2_1
          · obtain ⟨rfl, rfl⟩ := upd_inj hbx he; rwa [← hw2e, hw2_i] at hc2_2
        · -- w2 = upd x j b, symmetric
          have heq_pi : upd x i a = upd x i2 a2 ∨ upd x i a = upd x j2 b2 := by
            rcases h2a with h1 | h1 | h1 <;> rcases h2b with h2 | h2 | h2
            · exact absurd (h1.trans h2.symm) hne_ab
            · exact Or.inr h2.symm
            · exact absurd (h2.trans hw2_j.symm) hne_pb
            · exact Or.inl h1.symm
            · exact absurd (h1.trans h2.symm) hne_ab
            · exact absurd (h2.trans hw2_j.symm) hne_pb
            · exact absurd (h1.trans hw2_j.symm) hne_pa
            · exact absurd (h1.trans hw2_j.symm) hne_pa
            · exact absurd (h1.trans hw2_j.symm) hne_pa
          rcases heq_pi with he | he
          · obtain ⟨rfl, rfl⟩ := upd_inj hax he
            rw [← hw2e, hw2_j, upd_comm x (Ne.symm hij)] at hc2_1; exact hc2_1
          · obtain ⟨rfl, rfl⟩ := upd_inj hax he
            rw [← hw2e, hw2_j, upd_comm x (Ne.symm hij)] at hc2_2; exact hc2_2
      let c1' := upd (upd x p d) i a
      let c2' := upd (upd x p d) j b
      let c3' := upd (upd x i a) j b
      let z1 := upd (upd (upd x p d) i a) j b
      have hne_12 : c1' ≠ c2' := fun e => hax (by simpa [c1', c2', upd, hij, hpi.symm] using congrFun e i)
      have hne_13 : c1' ≠ c3' := fun e => hbx.symm (by simpa [c1', c3', upd, hij.symm, hpj.symm] using congrFun e j)
      have hne_23 : c2' ≠ c3' := fun e => hax.symm (by simpa [c2', c3', upd, hij, hpi.symm] using congrFun e i)
      have hd1 : ham z1 c1' ≤ 1 := by
        rw [ham_symm]
        have : ham c1' z1 = 1 := ham_eq_one_iff.mpr ⟨j, b, by simp [c1', upd, hij.symm, hpj.symm, hbx], rfl⟩
        omega
      have hd2' : ham z1 c2' ≤ 1 := by
        rw [ham_symm]
        have : ham c2' z1 = 1 := ham_eq_one_iff.mpr ⟨i, a, by simp [c2', upd, hij, hpi.symm, hax],
          (upd_comm (upd x p d) (Ne.symm hij) b a).symm⟩
        omega
      have hd3 : ham z1 c3' ≤ 1 := by
        rw [ham_symm]
        have : ham c3' z1 = 1 := ham_eq_one_iff.mpr ⟨p, d, by simp [c3', upd, hpi, hpj, hd], by
          funext t; by_cases htj : t = j
          · subst t; simp [c3', z1, upd, Ne.symm hpj]
          · by_cases hti : t = i
            · subst t; simp [c3', z1, upd, Ne.symm hpi, hij]
            · by_cases htp : t = p <;> simp [c3', z1, upd, htj, hti, htp, hpj, hpi]⟩
        omega
      have h3 : ([c1', c2', c3'] : List (Word n)).length ≤ (C.filter (fun c => decide (ham z1 c ≤ 1))).length :=
        length_le_of_nodup_sub (by simp [hne_12, hne_13, hne_23]) (fun c hc => by
          simp at hc; rcases hc with rfl | rfl | rfl <;>
            simp [List.mem_filter, c1', c2', c3', hc1, hc2, hc3, hd1, hd2', hd3])
      have : pairOpp C w1 = z1 := hpop1
      rw [this] at hze1; simp [exc, cov] at h3 hze1; omega

/-- Sharpened discharging inequality (`alpha = 4/5`): `4 * E ≤ 5 * (Z + L)`. -/
theorem discharging_ineq_45 (hnd : C.Nodup) (hcov : IsCovering 1 C) (heven : n % 2 = 0) :
    4 * ((allWords n).map (exc C)).sum ≤
    5 * (((allWords n).map (zeta C)).sum + ((allWords n).map (loss C)).sum) := by
  let W := allWords n
  let dirExc (w : Word n) : Nat :=
    if isCase4 C w || isCase5 C w || isCase6 C w then 0 else exc C w
  have hsplit_e : (W.map (exc C)).sum =
      (W.map dirExc).sum + (W.filter (isCase4 C)).length +
      (W.filter (isCase5 C)).length + (W.filter (isCase6a1 C)).length +
      (W.filter (isCase6a2 C)).length + (W.filter (isCase6b C)).length := by
    rw [sum_filter_one, sum_filter_one, sum_filter_one, sum_filter_one, sum_filter_one,
      ← sum_map_add, ← sum_map_add, ← sum_map_add, ← sum_map_add, ← sum_map_add]
    apply sum_map_congr; intro w _
    simp only [dirExc]
    cases hc4 : isCase4 C w <;> cases hc5 : isCase5 C w <;> cases hc6 : isCase6 C w
    · simp [isCase6a1, isCase6a2, isCase6b, hc6]
    · have h6p := hc6
      simp only [isCase6, Bool.and_eq_true, Bool.not_eq_true'] at h6p
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hzu1, _⟩ := cleanPair_spec C hnd hcov h6p.1
      have hze1 : 1 ≤ exc C (pairOpp C w) := by
        simp only [isU1, Bool.and_eq_true, decide_eq_true_eq] at hzu1; exact hzu1.2
      have hze_le : exc C (pairOpp C w) ≤ 2 := by
        apply Classical.byContradiction; intro hgt
        have : (decide (isU1 C (pairOpp C w) = true) && decide (3 ≤ exc C (pairOpp C w))) = true := by
          simp [hzu1]; omega
        exact Bool.noConfusion (h6p.2.symm.trans this)
      have hvz_pos := case6_has_vz C hnd hcov heven hc6
      have hwe1 : exc C w = 1 := by
        have h := h6p.1; simp only [isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2
      by_cases hz1 : exc C (pairOpp C w) = 1
      · by_cases hv1 : ((sph1 w).filter (isVz C)).length = 1
        · simp [isCase6a1, isCase6a2, isCase6b, hc6, hz1, hv1, hwe1]
        · have hv2 : 2 ≤ ((sph1 w).filter (isVz C)).length := by omega
          simp [isCase6a1, isCase6a2, isCase6b, hc6, hz1, hv1, hv2, hwe1]
      · have hz2 : exc C (pairOpp C w) = 2 := by omega
        simp [isCase6a1, isCase6a2, isCase6b, hc6, hz2, hwe1]
    · simp only [isCase5, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at hc5
      simp [isCase6a1, isCase6a2, isCase6b, hc6, hc5.1.1.1.1.2]
    · simp only [isCase5, isCase6, Bool.and_eq_true, Bool.not_eq_true'] at hc5 hc6
      simp [hc5.1.2, hc5.2] at hc6
    · simp only [isCase4, Bool.and_eq_true, decide_eq_true_eq] at hc4
      simp [isCase6a1, isCase6a2, isCase6b, hc6, hc4.1.1.2]
    · simp only [isCase4, isCase6, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at hc4 hc6; omega
    · simp only [isCase4, isCase5, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at hc4 hc5; omega
    · simp only [isCase4, isCase5, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at hc4 hc5; omega
  -- Helper: double-count pairs (w, u) with P w && ham w u = 1 && Q u
  have dcount : ∀ (P Q : Word n → Bool),
      ((W.filter P).map (fun w => ((sph1 w).filter Q).length)).sum =
      (W.map (fun u => if Q u then ((sph1 u).filter P).length else 0)).sum := by
    intro P Q
    rw [sum_map_filter_eq]
    have h1 : (W.map (fun w => if P w then ((sph1 w).filter Q).length else 0)).sum =
        (W.map (fun w => (W.map (fun u => if P w && decide (ham w u = 1) && Q u then 1 else 0)).sum)).sum := by
      apply sum_map_congr; intro w _
      cases hpw : P w
      · simp [sum_map_eq_zero]
      · simp only [↓reduceIte, Bool.true_and, sph1, List.filter_filter, sum_filter_one]
        apply sum_map_congr; intro u _; rw [Bool.and_comm]
    rw [h1, sum_map_comm]
    apply sum_map_congr; intro u _
    cases hqu : Q u
    · simp [sum_map_eq_zero]
    · simp only [↓reduceIte, Bool.and_true, sph1, List.filter_filter, sum_filter_one]
      apply sum_map_congr; intro w _; rw [ham_symm u w]
  -- Case 4 transfer: |Case4| ≤ ∑_{c ∈ Cpos} (if exc c = 1 then kw c - 2 else kw c)
  have hc4_le : (W.filter (isCase4 C)).length ≤
      (W.map (fun c => if isCpos C c then (if exc C c = 1 then kw C c - 2 else kw C c) else 0)).sum := by
    have h1 : (W.filter (isCase4 C)).length ≤
        ((W.filter (isCase4 C)).map (fun w => ((sph1 w).filter (isCpos C)).length)).sum := by
      have ha : ((W.filter (isCase4 C)).map (fun _ => 1)).sum = (W.filter (isCase4 C)).length := by rw [sum_map_const, Nat.mul_one]
      rw [← ha]; exact sum_map_le (fun w hw => case4_has_cpos C hnd hcov (List.mem_filter.mp hw).2)
    rw [dcount] at h1
    refine Nat.le_trans h1 (sum_map_le (fun c _ => ?_))
    cases hcc : isCpos C c
    · simp
    · simp only [↓reduceIte]
      have hcp := hcc; simp only [isCpos, inC, Bool.and_eq_true, decide_eq_true_eq] at hcp
      by_cases he1 : exc C c = 1
      · simp only [he1, ↓reduceIte]
        have := cpos_eq1_case4_bound C hnd hcp.1 he1; omega
      · simp only [he1, ↓reduceIte]
        exact length_le_of_nodup_sub ((sph1_nodup c).filter _) (fun w hw => by
          simp only [List.mem_filter, mem_sph1, isCase4, isU1, Bool.and_eq_true,
            Bool.not_eq_true', inC, decide_eq_false_iff_not, decide_eq_true_eq] at hw ⊢
          exact ⟨hw.1, hw.2.1.1.1.1, hw.2.1.1.1.2⟩)
  -- Case 5 transfer
  have hc5_le : 2 * (W.filter (isCase5 C)).length ≤
      (W.map (fun z => if isU1 C z && decide (3 ≤ exc C z) then (exc C z + 1) * exc C z else 0)).sum := by
    have h1 : (W.filter (isCase5 C)).length =
        (W.map (fun z => (W.filter (fun w => isCase5 C w && decide (pairOpp C w = z))).length)).sum := by
      have hc : (W.map (fun z => (W.filter (fun w => isCase5 C w && decide (pairOpp C w = z))).length)).sum =
          (W.map (fun w => (W.map (fun z => if isCase5 C w && decide (pairOpp C w = z) then 1 else 0)).sum)).sum := by
        rw [sum_map_comm]; exact sum_map_congr (fun z _ => sum_filter_one W _)
      rw [hc, sum_filter_one]; apply sum_map_congr; intro w _
      cases h5 : isCase5 C w
      · simp [sum_map_eq_zero]
      · simp only [Bool.true_and, ↓reduceIte]
        rw [sum_map_single (allWords_nodup n) (mem_allWords (pairOpp C w)) _ (fun z _ hz => by simp [hz.symm])]; simp
    rw [h1, ← sum_map_mul_left]; apply sum_map_le; intro z _
    by_cases hz : isU1 C z && decide (3 ≤ exc C z)
    · simp only [hz, ↓reduceIte]; exact case5_card_bound C hnd hcov z
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hnil : W.filter (fun w => isCase5 C w && decide (pairOpp C w = z)) = [] := by
        rw [List.filter_eq_nil_iff]; intro w _ hm
        simp only [isCase5, Bool.and_eq_true, decide_eq_true_eq] at hm; rw [hm.2] at hm
        exact hz (by simp [hm.1.1.2, hm.1.2])
      rw [hnil]; simp
  -- Case 6b transfer to z (exc z = 2): |Case6b| ≤ ∑_{z: U1, exc=2} 3
  have hc6b_z : (W.filter (isCase6b C)).length ≤
      (W.map (fun z => if isU1 C z && decide (exc C z = 2) then 3 else 0)).sum := by
    have h1 : (W.filter (isCase6b C)).length =
        (W.map (fun z => (W.filter (fun w => isCase6b C w && decide (pairOpp C w = z))).length)).sum := by
      have hc : (W.map (fun z => (W.filter (fun w => isCase6b C w && decide (pairOpp C w = z))).length)).sum =
          (W.map (fun w => (W.map (fun z => if isCase6b C w && decide (pairOpp C w = z) then 1 else 0)).sum)).sum := by
        rw [sum_map_comm]; exact sum_map_congr (fun z _ => sum_filter_one W _)
      rw [hc, sum_filter_one]; apply sum_map_congr; intro w _
      cases h6b : isCase6b C w
      · simp [sum_map_eq_zero]
      · simp only [Bool.true_and, ↓reduceIte]
        rw [sum_map_single (allWords_nodup n) (mem_allWords (pairOpp C w)) _ (fun z _ hz => by simp [hz.symm])]; simp
    rw [h1]; apply sum_map_le; intro z _
    by_cases hz : isU1 C z && decide (exc C z = 2)
    · simp only [hz, ↓reduceIte]
      have hze : exc C z = 2 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; exact hz.2
      have hb := cleanPair_card_bound C hnd hcov (isCase6b C)
        (fun _ h => by simp only [isCase6b, isCase6, Bool.and_eq_true] at h; exact h.1.1) z
      dsimp only [W]; rw [hze] at hb; omega
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hnil : W.filter (fun w => isCase6b C w && decide (pairOpp C w = z)) = [] := by
        rw [List.filter_eq_nil_iff]; intro w _ hm
        simp only [isCase6b, isCase6, Bool.and_eq_true, decide_eq_true_eq] at hm
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hzu1, _⟩ := cleanPair_spec C hnd hcov hm.1.1.1
        rw [hm.2] at hzu1 hm
        exact hz (by simp [hzu1, hm.1.2])
      rw [hnil]; simp
  -- Case 6 transfer to Vz: 4 * (6*|6a1| + 6*|6a2| + 4*|6b|) ≤ 5 * 6 * ∑ zeta
  have h6a1_le : (W.filter (isCase6a1 C)).length ≤
      (W.map (fun x => if isVz C x then ((sph1 x).filter (isCase6a1 C)).length else 0)).sum := by
    rw [← dcount]
    have ha : ((W.filter (isCase6a1 C)).map (fun _ => 1)).sum = (W.filter (isCase6a1 C)).length := by rw [sum_map_const, Nat.mul_one]
    rw [← ha]; exact sum_map_le (fun w hw => by
      have h := (List.mem_filter.mp hw).2; simp only [isCase6a1, Bool.and_eq_true, decide_eq_true_eq] at h; omega)
  have h6a2_le : 2 * (W.filter (isCase6a2 C)).length ≤
      (W.map (fun x => if isVz C x then ((sph1 x).filter (isCase6a2 C)).length else 0)).sum := by
    rw [← dcount]
    have ha : ((W.filter (isCase6a2 C)).map (fun _ => 2)).sum = 2 * (W.filter (isCase6a2 C)).length := by
      rw [sum_map_const, Nat.mul_comm]
    rw [← ha]; exact sum_map_le (fun w hw => by
      have h := (List.mem_filter.mp hw).2; simp only [isCase6a2, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2)
  have h6b_vz : (W.filter (isCase6b C)).length ≤
      (W.map (fun x => if isVz C x then ((sph1 x).filter (isCase6b C)).length else 0)).sum := by
    rw [← dcount]
    have ha : ((W.filter (isCase6b C)).map (fun _ => 1)).sum = (W.filter (isCase6b C)).length := by rw [sum_map_const, Nat.mul_one]
    rw [← ha]; exact sum_map_le (fun w hw => by
      have h := (List.mem_filter.mp hw).2; simp only [isCase6b, Bool.and_eq_true] at h
      exact case6_has_vz C hnd hcov heven h.1)
  have hc6_vz : 4 * (6 * (W.filter (isCase6a1 C)).length + 6 * (W.filter (isCase6a2 C)).length +
      4 * (W.filter (isCase6b C)).length) ≤ 30 * (W.map (zeta C)).sum := by
    have hpt : (W.map (fun x => if isVz C x then
        6 * ((sph1 x).filter (isCase6a1 C)).length +
        3 * ((sph1 x).filter (isCase6a2 C)).length +
        4 * ((sph1 x).filter (isCase6b C)).length else 0)).sum * 4 ≤ 30 * (W.map (zeta C)).sum := by
      rw [Nat.mul_comm, ← sum_map_mul_left, ← sum_map_mul_left]
      apply sum_map_le; intro x _
      cases hvz : isVz C x
      · simp
      · simp only [↓reduceIte]
        have hvzp := hvz; simp only [isVz, isU0, inC, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq] at hvzp
        have hodd := (shell_congruences C hcov heven hvzp.1.1).1
        have hsum_le : ((sph1 x).filter (isCase6a1 C)).length + ((sph1 x).filter (isCase6a2 C)).length +
            ((sph1 x).filter (isCase6b C)).length ≤ H C x := by
          rw [sum_filter_one, sum_filter_one, sum_filter_one, ← sum_map_add, ← sum_map_add]
          apply sum_map_le; intro w _
          cases h6 : isCase6 C w
          · simp [isCase6a1, isCase6a2, isCase6b, h6]
          · have hwe1 : exc C w = 1 := by
              simp only [isCase6, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at h6; exact h6.1.1.1.2
            simp only [isCase6a1, isCase6a2, isCase6b, h6, Bool.true_and, hwe1]
            by_cases hz1 : exc C (pairOpp C w) = 1
            · by_cases hv1 : ((sph1 w).filter (isVz C)).length = 1 <;> simp [hz1, hv1] <;> split <;> omega
            · by_cases hz2 : exc C (pairOpp C w) = 2 <;> simp [hz1, hz2]
        have hzx : zeta C x = H C x - 1 := by
          have : isU0 C x = true := by simp only [isVz, Bool.and_eq_true] at hvz; exact hvz.1
          simp [zeta, this]
        rw [hzx]
        by_cases hH3 : H C x = 3
        · have ha1 := case6a1_not_two_on_h3 C hnd hcov heven hvz hH3
          omega
        · omega
    have hcomb : (W.map (fun x => if isVz C x then
        6 * ((sph1 x).filter (isCase6a1 C)).length +
        3 * ((sph1 x).filter (isCase6a2 C)).length +
        4 * ((sph1 x).filter (isCase6b C)).length else 0)).sum =
      6 * (W.map (fun x => if isVz C x then ((sph1 x).filter (isCase6a1 C)).length else 0)).sum +
      3 * (W.map (fun x => if isVz C x then ((sph1 x).filter (isCase6a2 C)).length else 0)).sum +
      4 * (W.map (fun x => if isVz C x then ((sph1 x).filter (isCase6b C)).length else 0)).sum := by
      rw [← sum_map_mul_left, ← sum_map_mul_left, ← sum_map_mul_left, ← sum_map_add, ← sum_map_add]
      apply sum_map_congr; intro x _
      cases isVz C x <;> simp
    rw [hcomb] at hpt
    omega
  -- Wait: rewrite hpt combination cleanly via sum_map_add
  have hloss : 4 * (6 * (W.map dirExc).sum +
      6 * (W.map (fun c => if isCpos C c then (if exc C c = 1 then kw C c - 2 else kw C c) else 0)).sum +
      3 * (W.map (fun z => if isU1 C z && decide (3 ≤ exc C z) then (exc C z + 1) * exc C z else 0)).sum +
      2 * (W.map (fun z => if isU1 C z && decide (exc C z = 2) then 3 else 0)).sum) ≤
      30 * (W.map (loss C)).sum := by
    rw [← sum_map_mul_left, ← sum_map_mul_left, ← sum_map_mul_left, ← sum_map_mul_left,
      ← sum_map_add, ← sum_map_add, ← sum_map_add, ← sum_map_mul_left, ← sum_map_mul_left]
    apply sum_map_le; intro w _
    by_cases hwC : w ∈ C
    · have hinc : inC C w = true := decide_eq_true hwC
      have hu1 : isU1 C w = false := by simp [isU1, hinc]
      have h456 : isCase4 C w = false ∧ isCase5 C w = false ∧ isCase6 C w = false := by
        simp [isCase4, isCase5, isCase6, isCleanPair, hu1]
      simp only [dirExc, h456.1, h456.2.1, h456.2.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        isCpos, hinc, Bool.true_and, hu1, Bool.false_and, loss, Nat.add_zero, Nat.mul_zero]
      by_cases hr : 1 ≤ exc C w
      · have hline := cpos_line_bound C hnd hwC hr
        simp only [decide_eq_true hr, hr, ↓reduceIte]
        generalize exc C w = r at hr hline ⊢
        generalize kw C w = k at hline ⊢
        cases r with
        | zero => omega
        | succ m =>
          cases m with
          | zero => simp at hline ⊢; omega
          | succ p =>
            have h1 : (p + 2) * (p + 1 + k) = (p + 2) * (p + 1) + (p + 2) * k := Nat.mul_add _ _ _
            have h2 : (p + 2) * 1 ≤ (p + 2) * (p + 1) := Nat.mul_le_mul_left _ (by omega)
            have h3 : k ≤ (p + 2) * k := Nat.le_mul_of_pos_left k (by omega)
            change 4 * (6 * (p + 2) + 6 * (if p + 2 = 1 then k - 2 else k) + 0 + 0) ≤
              30 * ((p + 2) * (p + 1 + k))
            split <;> omega
      · have hr0 : exc C w = 0 := by omega
        simp [hr0]
    · have hinc : inC C w = false := decide_eq_false hwC
      simp only [isCpos, hinc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero, loss]
      by_cases hr : 1 ≤ exc C w
      · have hu1 : isU1 C w = true := by simp [isU1, hinc, hr]
        simp only [hu1, hr, Bool.true_and, ↓reduceIte]
        by_cases hr3 : 3 ≤ exc C w
        · have h456 : isCase4 C w = false ∧ isCase5 C w = false ∧ isCase6 C w = false := by
            simp [isCase4, isCase5, isCase6, isCleanPair]; omega
          have hne2 : exc C w ≠ 2 := by omega
          simp only [dirExc, h456.1, h456.2.1, h456.2.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true hr3, decide_eq_false hne2, Nat.add_zero, Nat.mul_zero]
          generalize exc C w = r at hr hr3 hne2 ⊢
          generalize kw C w = k at ⊢
          have h1 : r * (r + k) = r * r + r * k := Nat.mul_add _ _ _
          have h2 : (r + 1) * r = r * r + r := by rw [Nat.add_mul, Nat.one_mul]
          have h3 : 3 * r ≤ r * r := Nat.mul_le_mul_right r hr3
          omega
        · simp only [decide_eq_false hr3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero]
          by_cases hr2 : exc C w = 2
          · have h456 : isCase4 C w = false ∧ isCase5 C w = false ∧ isCase6 C w = false := by
              simp [isCase4, isCase5, isCase6, isCleanPair, hr2]
            simp only [dirExc, h456.1, h456.2.1, h456.2.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hr2, decide_true]
            have : 2 * (2 + kw C w) = 4 + 2 * kw C w := Nat.mul_add _ _ _
            omega
          · have hr1 : exc C w = 1 := by omega
            have hne2 : exc C w ≠ 2 := by omega
            simp only [hr1, decide_eq_false (by omega : ¬(1 = 2)), Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero]
            by_cases hkw : kw C w = 0
            · by_cases hH : H C w = 0
              · have hcp : isCleanPair C w = true := by simp [isCleanPair, hu1, hr1, hkw, hH]
                by_cases h5 : isCase5 C w = true
                · simp [dirExc, h5]
                · have h6 : isCase6 C w = true := by
                    simp only [isCase5, hcp, Bool.true_and] at h5
                    simp only [isCase6, hcp, Bool.true_and, Bool.not_eq_true']
                    cases hb : decide (isU1 C (pairOpp C w) = true) && decide (3 ≤ exc C (pairOpp C w))
                    · rfl
                    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; simp [hb.1, hb.2] at h5
                  simp [dirExc, h6]
              · have h4 : isCase4 C w = true := by simp [isCase4, hu1, hr1, hkw]; omega
                simp [dirExc, h4]
            · simp only [dirExc, hr1]
              split <;> omega
      · have hr0 : exc C w = 0 := by omega
        have hu1 : isU1 C w = false := by simp [isU1, hinc, hr0]
        simp [dirExc, isCase4, isCase5, isCase6, isCleanPair, hu1, hr0]
  dsimp only [W] at hsplit_e hc4_le hc5_le hc6b_z hc6_vz hloss; omega

theorem discharging_ineq (hnd : C.Nodup) (hcov : IsCovering 1 C) (heven : n % 2 = 0) :
    2 * ((allWords n).map (exc C)).sum ≤
    3 * (((allWords n).map (zeta C)).sum + ((allWords n).map (loss C)).sum) := by
  let W := allWords n
  -- Split exc into direct part (Cpos, U1 with r>=2, U1 with r=1 & kw>=1) and transferred part (Case4, Case5, Case6)
  let dirExc (w : Word n) : Nat :=
    if isCase4 C w || isCase5 C w || isCase6 C w then 0 else exc C w
  have hsplit_e : ((W.map (exc C)).sum) =
      (W.map dirExc).sum + (W.filter (isCase4 C)).length +
      (W.filter (isCase5 C)).length + (W.filter (isCase6 C)).length := by
    rw [sum_filter_one, sum_filter_one, sum_filter_one, ← sum_map_add, ← sum_map_add, ← sum_map_add]
    apply sum_map_congr; intro w _
    simp only [dirExc]
    cases hc4 : isCase4 C w <;> cases hc5 : isCase5 C w <;> cases hc6 : isCase6 C w
    · simp
    · simp only [isCase6, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at hc6; simp [hc6.1.1.1.2]
    · simp only [isCase5, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at hc5; simp [hc5.1.1.1.1.2]
    · simp only [isCase5, isCase6, Bool.and_eq_true, Bool.not_eq_true'] at hc5 hc6
      simp [hc5.1.2, hc5.2] at hc6
    · simp only [isCase4, Bool.and_eq_true, decide_eq_true_eq] at hc4; simp [hc4.1.1.2]
    · simp only [isCase4, isCase6, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at hc4 hc6; omega
    · simp only [isCase4, isCase5, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at hc4 hc5; omega
    · simp only [isCase4, isCase5, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at hc4 hc5; omega
  -- Case 4 transfer: |Case4| ≤ ∑_{c ∈ W} (if isCpos c then kw c else 0)
  have hc4_le : (W.filter (isCase4 C)).length ≤
      (W.map (fun c => if isCpos C c then kw C c else 0)).sum := by
    have h1 : (W.filter (isCase4 C)).length ≤
        ((W.filter (isCase4 C)).map (fun w => ((sph1 w).filter (isCpos C)).length)).sum := by
      have h1a : ((W.filter (isCase4 C)).map (fun _ => 1)).sum = (W.filter (isCase4 C)).length := by rw [sum_map_const, Nat.mul_one]
      rw [← h1a]
      exact sum_map_le (fun w hw => case4_has_cpos C hnd hcov (List.mem_filter.mp hw).2)
    have h2 : ((W.filter (isCase4 C)).map (fun w => ((sph1 w).filter (isCpos C)).length)).sum =
        (W.map (fun c => (W.map (fun w =>
          if isCase4 C w && decide (ham w c = 1) && isCpos C c then 1 else 0)).sum)).sum := by
      rw [← sum_map_comm W W, sum_map_filter_eq]
      apply sum_map_congr; intro w _
      cases hcw : isCase4 C w
      · simp [sum_map_eq_zero]
      · simp only [↓reduceIte, Bool.true_and, sph1, List.filter_filter, sum_filter_one]
        apply sum_map_congr; intro b _; rw [Bool.and_comm]
    rw [h2] at h1
    refine Nat.le_trans h1 (sum_map_le (fun c _ => ?_))
    cases hcc : isCpos C c
    · simp [sum_map_eq_zero]
    · simp only [↓reduceIte, Bool.and_true, kw, sph1, List.filter_filter, sum_filter_one]
      apply sum_map_le; intro w _
      rw [ham_symm c w]
      cases h4 : isCase4 C w
      · simp
      · simp only [isCase4, isU1, Bool.and_eq_true] at h4
        cases hd : decide (ham w c = 1) <;> simp [h4.1.1.1.1, h4.1.1.1.2]
  -- Case 5 transfer: 2 * |Case5| ≤ ∑_{z ∈ W} (if isU1 z && 3 ≤ exc z then (exc z + 1) * exc z else 0)
  have hc5_le : 2 * (W.filter (isCase5 C)).length ≤
      (W.map (fun z => if isU1 C z && decide (3 ≤ exc C z) then (exc C z + 1) * exc C z else 0)).sum := by
    have h1 : (W.filter (isCase5 C)).length =
        (W.map (fun z => (W.filter (fun w => isCase5 C w && decide (pairOpp C w = z))).length)).sum := by
      have hcomm : (W.map (fun z => (W.filter (fun w => isCase5 C w && decide (pairOpp C w = z))).length)).sum =
          (W.map (fun w => (W.map (fun z => if isCase5 C w && decide (pairOpp C w = z) then 1 else 0)).sum)).sum := by
        rw [sum_map_comm]; exact sum_map_congr (fun z _ => sum_filter_one W _)
      rw [hcomm, sum_filter_one]
      apply sum_map_congr; intro w _
      cases h5 : isCase5 C w
      · simp [sum_map_eq_zero]
      · simp only [Bool.true_and, ↓reduceIte]
        rw [sum_map_single (allWords_nodup n) (mem_allWords (pairOpp C w)) _ (fun z _ hz => by simp [hz.symm])]
        simp
    rw [h1, ← sum_map_mul_left]
    apply sum_map_le; intro z _
    by_cases hz : isU1 C z && decide (3 ≤ exc C z)
    · simp only [hz, ↓reduceIte]; exact case5_card_bound C hnd hcov z
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hnil : W.filter (fun w => isCase5 C w && decide (pairOpp C w = z)) = [] := by
        rw [List.filter_eq_nil_iff]; intro w _ hm
        simp only [isCase5, Bool.and_eq_true, decide_eq_true_eq] at hm
        rw [hm.2] at hm
        exact hz (by simp [hm.1.1.2, hm.1.2])
      rw [hnil]; simp
  -- Case 6 transfer: 2 * |Case6| ≤ 3 * ∑_{x ∈ W} zeta x
  have hc6_le : 2 * (W.filter (isCase6 C)).length ≤ 3 * (W.map (zeta C)).sum := by
    have h1 : (W.filter (isCase6 C)).length ≤
        ((W.filter (isCase6 C)).map (fun w => ((sph1 w).filter (isVz C)).length)).sum := by
      have h1a : ((W.filter (isCase6 C)).map (fun _ => 1)).sum = (W.filter (isCase6 C)).length := by rw [sum_map_const, Nat.mul_one]
      rw [← h1a]
      exact sum_map_le (fun w hw => case6_has_vz C hnd hcov heven (List.mem_filter.mp hw).2)
    have h2 : ((W.filter (isCase6 C)).map (fun w => ((sph1 w).filter (isVz C)).length)).sum =
        (W.map (fun x => (W.map (fun w =>
          if isCase6 C w && decide (ham w x = 1) && isVz C x then 1 else 0)).sum)).sum := by
      rw [← sum_map_comm W W, sum_map_filter_eq]
      apply sum_map_congr; intro w _
      cases hcw : isCase6 C w
      · simp [sum_map_eq_zero]
      · simp only [↓reduceIte, Bool.true_and, sph1, List.filter_filter, sum_filter_one]
        apply sum_map_congr; intro b _; rw [Bool.and_comm]
    rw [h2] at h1
    have h3 : 2 * (W.map (fun x => (W.map (fun w =>
          if isCase6 C w && decide (ham w x = 1) && isVz C x then 1 else 0)).sum)).sum ≤
        3 * (W.map (zeta C)).sum := by
      rw [← sum_map_mul_left, ← sum_map_mul_left]
      apply sum_map_le; intro x _
      cases hvz : isVz C x
      · simp [sum_map_eq_zero]
      · simp only [Bool.and_true]
        simp only [isVz, Bool.and_eq_true, decide_eq_true_eq] at hvz
        have hleH : (W.map (fun w => if isCase6 C w && decide (ham w x = 1) then 1 else 0)).sum ≤ H C x := by
          unfold H sph1; rw [sum_map_filter_eq]
          apply sum_map_le; intro w _
          rw [ham_symm x w]
          cases hd : decide (ham w x = 1)
          · simp
          · cases h6 : isCase6 C w
            · simp
            · simp only [isCase6, isCleanPair, Bool.and_eq_true, decide_eq_true_eq] at h6
              simp [h6.1.1.1.2]
        simp only [zeta, hvz.1, ↓reduceIte]; omega
    omega
  -- Combine with loss pointwise!
  have hloss : 2 * (W.map dirExc).sum +
      2 * (W.map (fun c => if isCpos C c then kw C c else 0)).sum +
      (W.map (fun z => if isU1 C z && decide (3 ≤ exc C z) then (exc C z + 1) * exc C z else 0)).sum ≤
      3 * (W.map (loss C)).sum := by
    rw [← sum_map_mul_left, ← sum_map_mul_left, ← sum_map_mul_left, ← sum_map_add, ← sum_map_add]
    apply sum_map_le; intro w _
    by_cases hwC : w ∈ C
    · have hinc : inC C w = true := decide_eq_true hwC
      have hu1 : isU1 C w = false := by simp [isU1, hinc]
      have h456 : isCase4 C w = false ∧ isCase5 C w = false ∧ isCase6 C w = false := by
        simp [isCase4, isCase5, isCase6, isCleanPair, hu1]
      simp only [dirExc, h456.1, h456.2.1, h456.2.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        isCpos, hinc, Bool.true_and, hu1, Bool.false_and, loss]
      by_cases hr : 1 ≤ exc C w
      · have hline := cpos_line_bound C hnd hwC hr
        simp only [decide_eq_true hr, hr, ↓reduceIte, Nat.add_zero]
        generalize exc C w = r at hr hline ⊢
        generalize kw C w = k at hline ⊢
        cases r with
        | zero => omega
        | succ m =>
          cases m with
          | zero => simp at hline ⊢; omega
          | succ p =>
            have h1 : 2 * (p + 2) ≤ (p + 2) * (p + 2) := Nat.mul_le_mul_right _ (by omega)
            have h2 : (p + 2) * (p + 1 + k) = (p + 2) * (p + 1) + (p + 2) * k := Nat.mul_add _ _ _
            have h3 : 2 * k ≤ (p + 2) * k := Nat.mul_le_mul_right _ (by omega)
            have h4 : (p + 2) * 1 ≤ (p + 2) * (p + 1) := Nat.mul_le_mul_left _ (by omega)
            simp only [Nat.add_sub_cancel, decide_true, ↓reduceIte]; change _ ≤ 3 * ((p + 2) * (p + 1 + k)); omega
      · have hr0 : exc C w = 0 := by omega
        simp [hr0]
    · have hinc : inC C w = false := decide_eq_false hwC
      simp only [isCpos, hinc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, loss]
      by_cases hr : 1 ≤ exc C w
      · have hu1 : isU1 C w = true := by simp [isU1, hinc, hr]
        simp only [hu1, hr, Bool.true_and, ↓reduceIte]
        by_cases hr3 : 3 ≤ exc C w
        · have h456 : isCase4 C w = false ∧ isCase5 C w = false ∧ isCase6 C w = false := by
            simp [isCase4, isCase5, isCase6, isCleanPair]; omega
          simp only [dirExc, h456.1, h456.2.1, h456.2.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true hr3]
          generalize exc C w = r at hr hr3 ⊢
          generalize kw C w = k at ⊢
          have h1 : r * (r + k) = r * r + r * k := Nat.mul_add _ _ _
          have h2 : (r + 1) * r = r * r + r := by rw [Nat.add_mul, Nat.one_mul]
          have h3 : 3 * r + 3 ≤ 2 * (r * r) := by
            have : 3 * r ≤ r * r := Nat.mul_le_mul_right r hr3
            omega
          omega
        · simp only [decide_eq_false hr3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases hr2 : exc C w = 2
          · have h456 : isCase4 C w = false ∧ isCase5 C w = false ∧ isCase6 C w = false := by
              simp [isCase4, isCase5, isCase6, isCleanPair, hr2]
            simp only [dirExc, h456.1, h456.2.1, h456.2.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hr2, decide_true]
            have : 2 * (2 + kw C w) = 4 + 2 * kw C w := Nat.mul_add _ _ _
            omega
          · have hr1 : exc C w = 1 := by omega
            by_cases hkw : kw C w = 0
            · by_cases hH : H C w = 0
              · have hcp : isCleanPair C w = true := by simp [isCleanPair, hu1, hr1, hkw, hH]
                by_cases h5 : isCase5 C w = true
                · simp [dirExc, h5]
                · have h6 : isCase6 C w = true := by
                    simp only [isCase5, hcp, Bool.true_and] at h5
                    simp only [isCase6, hcp, Bool.true_and, Bool.not_eq_true']
                    cases hb : decide (isU1 C (pairOpp C w) = true) && decide (3 ≤ exc C (pairOpp C w))
                    · rfl
                    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; simp [hb.1, hb.2] at h5
                  simp [dirExc, h6]
              · have h4 : isCase4 C w = true := by simp [isCase4, hu1, hr1, hkw]; omega
                simp [dirExc, h4]
            · simp only [dirExc, hr1]
              split <;> omega
      · have hr0 : exc C w = 0 := by omega
        have hu1 : isU1 C w = false := by simp [isU1, hinc, hr0]
        simp [dirExc, isCase4, isCase5, isCase6, isCleanPair, hu1, hr0]
  dsimp only [W] at hsplit_e hc4_le hc5_le hc6_le hloss; omega

/-- Main theorem: for all even `n ≥ 2`, `(27 n^2 - 6 n - 2) * |C| ≥ (9 n - 2) * 4^n`. -/
theorem k4_even_one_bound {n : Nat} (heven : n % 2 = 0) (hn : 2 ≤ n)
    (C : List (Word n)) (hnd : C.Nodup) (hcov : IsCovering 1 C) :
    (9 * n - 2) * 4 ^ n ≤ (27 * n * n - 6 * n - 2) * C.length := by
  have he := total_exc_id C hcov
  have hvw := van_wee_identity C hnd hcov heven (by omega)
  have hd := discharging_ineq C hnd hcov heven
  generalize ((allWords n).map (exc C)).sum = E at he hvw hd
  generalize ((allWords n).map (zeta C)).sum + ((allWords n).map (loss C)).sum = Z at hvw hd
  generalize C.length = M at he hvw ⊢
  -- From hvw & hd: 3 * 4^n + 2 * E ≤ 3 * (3*n - 1) * E + 3 * M, so (9*n - 5) * E + 3 * M ≥ 3 * 4^n.
  -- Multiply he by (9*n - 5): (9*n - 5) * E + (9*n - 5) * 4^n = (9*n - 5) * (3*n + 1) * M.
  have hstep1 : 3 * 4 ^ n ≤ (9 * n - 5) * E + 3 * M := by
    have : 3 * ((3 * n - 1) * E) = (9 * n - 5) * E + 2 * E := by
      rw [← Nat.mul_assoc]
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hstep2 : (9 * n - 5) * E + (9 * n - 5) * 4 ^ n = (9 * n - 5) * (3 * n + 1) * M := by
    rw [← Nat.mul_add, he, Nat.mul_assoc]
  have hstep3 : (9 * n - 2) * 4 ^ n ≤ ((9 * n - 5) * (3 * n + 1) + 3) * M := by
    have ha : (9 * n - 2) * 4 ^ n = (9 * n - 5) * 4 ^ n + 3 * 4 ^ n := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [ha, Nat.add_mul]
    omega
  have hden : (9 * n - 5) * (3 * n + 1) + 3 = 27 * n * n - 6 * n - 2 := by
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ j =>
        have h9 : 9 * (j + 2) - 5 = 9 * j + 13 := by omega
        have h3 : 3 * (j + 2) + 1 = 3 * j + 7 := by omega
        rw [h9, h3]
        have hl : (9 * j + 13) * (3 * j + 7) = 27 * (j * j) + 102 * j + 91 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have : 9 * j * (3 * j) = 27 * (j * j) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm j 3 j, ← Nat.mul_assoc]
          have : 9 * j * 7 = 63 * j := by rw [Nat.mul_comm _ 7, ← Nat.mul_assoc]
          have : 13 * (3 * j) = 39 * j := by rw [← Nat.mul_assoc]
          omega
        have hr : 27 * (j + 2) * (j + 2) = 27 * (j * j) + 108 * j + 108 := by
          rw [Nat.mul_assoc 27 (j + 2) (j + 2)]
          have hsq : (j + 2) * (j + 2) = j * j + 4 * j + 4 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          rw [hsq, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 27 4 j]
        rw [hl, hr]; omega
  rwa [hden] at hstep3

/-- Main sharpened theorem (`alpha = 4/5`): for all even `n ≥ 2`,
    `(45 n^2 - 12 n - 4) * |C| ≥ (15 n - 4) * 4^n`. -/
theorem k4_even_one_bound_45 {n : Nat} (heven : n % 2 = 0) (hn : 2 ≤ n)
    (C : List (Word n)) (hnd : C.Nodup) (hcov : IsCovering 1 C) :
    (15 * n - 4) * 4 ^ n ≤ (45 * n * n - 12 * n - 4) * C.length := by
  have he := total_exc_id C hcov
  have hvw := van_wee_identity C hnd hcov heven (by omega)
  have hd := discharging_ineq_45 C hnd hcov heven
  generalize ((allWords n).map (exc C)).sum = E at he hvw hd
  generalize ((allWords n).map (zeta C)).sum + ((allWords n).map (loss C)).sum = Z at hvw hd
  generalize C.length = M at he hvw ⊢
  have hstep1 : 5 * 4 ^ n ≤ (15 * n - 9) * E + 5 * M := by
    have : 5 * ((3 * n - 1) * E) = (15 * n - 9) * E + 4 * E := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]; congr 1; omega
    omega
  have hstep2 : (15 * n - 9) * E + (15 * n - 9) * 4 ^ n = (15 * n - 9) * (3 * n + 1) * M := by
    rw [← Nat.mul_add, he, Nat.mul_assoc]
  have hstep3 : (15 * n - 4) * 4 ^ n ≤ ((15 * n - 9) * (3 * n + 1) + 5) * M := by
    have ha : (15 * n - 4) * 4 ^ n = (15 * n - 9) * 4 ^ n + 5 * 4 ^ n := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [ha, Nat.add_mul]; omega
  have hden : (15 * n - 9) * (3 * n + 1) + 5 = 45 * n * n - 12 * n - 4 := by
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ j =>
        have h15 : 15 * (j + 2) - 9 = 15 * j + 21 := by omega
        have h3 : 3 * (j + 2) + 1 = 3 * j + 7 := by omega
        rw [h15, h3]
        have hl : (15 * j + 21) * (3 * j + 7) = 45 * (j * j) + 168 * j + 147 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have : 15 * j * (3 * j) = 45 * (j * j) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm j 3 j, ← Nat.mul_assoc]
          have : 15 * j * 7 = 105 * j := by rw [Nat.mul_comm _ 7, ← Nat.mul_assoc]
          have : 21 * (3 * j) = 63 * j := by rw [← Nat.mul_assoc]
          omega
        have hr : 45 * (j + 2) * (j + 2) = 45 * (j * j) + 180 * j + 180 := by
          rw [Nat.mul_assoc 45 (j + 2) (j + 2)]
          have hsq : (j + 2) * (j + 2) = j * j + 4 * j + 4 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          rw [hsq, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 45 4 j]
        rw [hl, hr]; omega
  rwa [hden] at hstep3

end Discharging

theorem k4_6_1_lower : LowerBound 6 1 229 := fun C hnd hcov => by
  have := k4_even_one_bound_45 (n := 6) rfl (by decide) C hnd hcov; omega

theorem k4_8_1_lower : LowerBound 8 1 2735 := fun C hnd hcov => by
  have := k4_even_one_bound_45 (n := 8) rfl (by decide) C hnd hcov; omega

theorem k4_10_1_lower : LowerBound 10 1 34985 := fun C hnd hcov => by
  have := k4_even_one_bound_45 (n := 10) rfl (by decide) C hnd hcov; omega

theorem k4_12_1_lower : LowerBound 12 1 466329 := fun C hnd hcov => by
  have := k4_even_one_bound_45 (n := 12) rfl (by decide) C hnd hcov; omega

end QuaternaryCoveringEvenOneV2

#print axioms QuaternaryCoveringEvenOneV2.k4_even_one_bound_45
#print axioms QuaternaryCoveringEvenOneV2.k4_6_1_lower
#print axioms QuaternaryCoveringEvenOneV2.k4_8_1_lower
#print axioms QuaternaryCoveringEvenOneV2.k4_10_1_lower
#print axioms QuaternaryCoveringEvenOneV2.k4_12_1_lower


