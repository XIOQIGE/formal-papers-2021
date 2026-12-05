module

public import Papers.arxiv_2109_07182.Defs
public import Papers.arxiv_2109_07182.Perturbation
public import Papers.arxiv_2109_07182.Z2Action
public import Papers.arxiv_2109_07182.RealizabilityHelpers
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
# Realizability of $(D(a, b, c), (2j + 1, 2r))$ (Remark Item 3)

This module proves item 3 of the Remark following Theorem 5 (`disconnect.tex:479-493`) of
Vladimir Petrov Kostov, *The disconnectedness of certain sets defined after uni-variate polynomials*
(`arXiv:2109.07182`, CC0 1.0):

- `isRealizable_sigmaD_odd_even`: for all $a, b, c \ge 1$ with $2a + 2b + 2c = d + 1$, every
  $j \le b$, and every $1 \le r \le a + c - 1$, the couple $(D(a, b, c), (2j + 1, 2r))$ is
  realizable.

All proofs proceed under standard Lean axioms.

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`):
  Section 2, Remark after Theorem 5 (`\label{tmDbis}`, lines 479–493, item 3).
-/

namespace Papers.arxiv_2109_07182

open Polynomial Metric Set

public section

/-! ### Ascending/descending exponent lists and sparse exponential polynomials -/

private def IsAsc : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ IsAsc (b :: rest)

private def IsDesc : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b < a ∧ IsDesc (b :: rest)

private lemma isAsc_tail {a : ℕ} {xs : List ℕ} (h : IsAsc (a :: xs)) : IsAsc xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

private lemma isDesc_tail {a : ℕ} {ds : List ℕ} (h : IsDesc (a :: ds)) : IsDesc ds := by
  cases ds with
  | nil => trivial
  | cons _ _ => exact h.2

private lemma isAsc_head_lt_mem :
    ∀ {a : ℕ} {xs : List ℕ}, IsAsc (a :: xs) → ∀ z ∈ xs, a < z
  | _, [], _, _, hz => by simp at hz
  | a, b :: tail, h, z, hz => by
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hzt
    · exact h.1
    · exact h.1.trans (isAsc_head_lt_mem h.2 z hzt)

private lemma isDesc_mem_lt :
    ∀ {a : ℕ} {ds : List ℕ}, IsDesc (a :: ds) → ∀ x ∈ ds, x < a
  | _, [], _, _, hx => by simp at hx
  | a, b :: tail, h, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact h.1
    · exact (isDesc_mem_lt h.2 x hxt).trans h.1

private lemma isAsc_of_mem_lt {xs : List ℕ} {a : ℕ} (hxs : IsAsc xs)
    (hlt : ∀ x ∈ xs, a < x) : IsAsc (a :: xs) := by
  cases xs with
  | nil => trivial
  | cons b rest => exact ⟨hlt b (by simp), hxs⟩

private lemma isAsc_append {xs ys : List ℕ} (hxs : IsAsc xs) (hys : IsAsc ys)
    (hlt : ∀ x ∈ xs, ∀ y ∈ ys, x < y) : IsAsc (xs ++ ys) := by
  induction xs with
  | nil => simpa using hys
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      exact isAsc_of_mem_lt hys fun y hy ↦ hlt a (by simp) y hy
    | cons b tail =>
      simp only [List.cons_append]
      refine ⟨hxs.1, ih hxs.2 fun x hx y hy ↦ hlt x (by simp [hx]) y hy⟩

private lemma isDesc_append {xs ys : List ℕ} (hxs : IsDesc xs) (hys : IsDesc ys)
    (hgt : ∀ x ∈ xs, ∀ y ∈ ys, y < x) : IsDesc (xs ++ ys) := by
  induction xs with
  | nil => simpa using hys
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => trivial
      | cons y ytail => exact ⟨hgt a (by simp) y (by simp), hys⟩
    | cons b tail =>
      simp only [List.cons_append]
      refine ⟨hxs.1, ih hxs.2 fun x hx y hy ↦ hgt x (by simp [hx]) y hy⟩

private lemma isDesc_reverse {xs : List ℕ} (h : IsAsc xs) : IsDesc xs.reverse := by
  induction xs with
  | nil => simp [IsDesc]
  | cons a rest ih =>
    cases rest with
    | nil => simp [IsDesc]
    | cons b tail =>
      rw [List.reverse_cons]
      refine isDesc_append (ih h.2) (by simp [IsDesc]) fun x hx y hy ↦ ?_
      simp only [List.mem_singleton] at hy
      subst hy
      exact isAsc_head_lt_mem h x (List.mem_reverse.mp hx)

private lemma isAsc_length_le :
    ∀ {xs : List ℕ}, IsAsc xs → ∀ lo hi : ℕ, (∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) → lo ≤ hi →
      xs.length ≤ hi - lo + 1
  | [], _, _, _, _, _ => by simp
  | [_], _, _, _, _, _ => by simp
  | a :: b :: tail, h, lo, hi, hbd, hlohi => by
    have ha := hbd a (by simp)
    have hb := (hbd b (by simp)).2
    have hab : a < b := h.1
    have hih := isAsc_length_le h.2 (a + 1) hi
      (fun x hx ↦ ⟨isAsc_head_lt_mem h x hx, (hbd x (by simp [hx])).2⟩)
      (by omega)
    simp only [List.length_cons] at hih ⊢
    omega

private lemma isDesc_nodup :
    ∀ {ds : List ℕ}, IsDesc ds → ds.Nodup
  | [], _ => by simp
  | a :: rest, h => List.nodup_cons.mpr ⟨fun ha ↦ lt_irrefl a (isDesc_mem_lt h a ha),
      isDesc_nodup (isDesc_tail h)⟩

private def listBoolChanges (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if f a ≠ f b then 1 else 0) + listBoolChanges f (b :: rest)

private lemma listBoolChanges_append (f : ℕ → Bool) (xs ys : List ℕ) :
    listBoolChanges f (xs ++ ys) =
      listBoolChanges f xs + listBoolChanges f ys +
        match xs.getLast?, ys.head? with
        | some a, some b => if f a ≠ f b then 1 else 0
        | _, _ => 0 := by
  induction xs with
  | nil => simp [listBoolChanges]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => simp [listBoolChanges]
      | cons y tail => simp [listBoolChanges]; omega
    | cons b tail =>
      simp only [List.cons_append] at ih ⊢
      rw [listBoolChanges, ih, listBoolChanges]
      have hlast : (a :: b :: tail).getLast? = (b :: tail).getLast? := by
        simp [List.getLast?]
      rw [hlast]
      ring

private lemma listBoolChanges_reverse (f : ℕ → Bool) (xs : List ℕ) :
    listBoolChanges f xs.reverse = listBoolChanges f xs := by
  induction xs with
  | nil => simp [listBoolChanges]
  | cons a rest ih =>
    rw [List.reverse_cons, listBoolChanges_append, ih]
    cases rest with
    | nil => simp [listBoolChanges]
    | cons b tail =>
      have hlast : (b :: tail).reverse.getLast? = some b := by
        rw [List.getLast?_reverse]; simp
      simp [listBoolChanges, ne_comm]
      omega

private noncomputable def sparsePolyDesc (ds : List ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  match ds with
  | [] => 0
  | k :: rest => C (c k) * X ^ k + sparsePolyDesc rest c

private lemma sparsePolyDesc_coeff {ds : List ℕ} (hds : IsDesc ds) (c : ℕ → ℝ) (m : ℕ) :
    (sparsePolyDesc ds c).coeff m = if m ∈ ds then c m else 0 := by
  induction ds with
  | nil => simp [sparsePolyDesc]
  | cons k rest ih =>
    rw [sparsePolyDesc, coeff_add, coeff_C_mul, coeff_X_pow, ih (isDesc_tail hds)]
    by_cases hmk : m = k
    · subst hmk
      have hk_not : m ∉ rest := fun hm ↦ lt_irrefl m (isDesc_mem_lt hds m hm)
      simp [hk_not]
    · simp [hmk, List.mem_cons]

private lemma sparsePolyDesc_eval {ds : List ℕ} (c : ℕ → ℝ) (x : ℝ) :
    (sparsePolyDesc ds c).eval x = (ds.map fun k ↦ c k * x ^ k).sum := by
  induction ds with
  | nil => simp [sparsePolyDesc]
  | cons k rest ih => simp [sparsePolyDesc, ih]

private lemma sparsePolyDesc_comp_neg {ds : List ℕ} (c : ℕ → ℝ) :
    (sparsePolyDesc ds c).comp (-X) = sparsePolyDesc ds (fun k ↦ (-1 : ℝ) ^ k * c k) := by
  induction ds with
  | nil => simp [sparsePolyDesc]
  | cons k rest ih =>
    simp only [sparsePolyDesc, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ih]
    congr 1
    have hneg : (-X : ℝ[X]) ^ k = C ((-1 : ℝ) ^ k) * X ^ k := by
      rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, mul_pow, ← C_pow]
    rw [hneg, ← mul_assoc, ← C_mul, mul_comm (c k)]

private lemma sign_eq_neg_sign_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (SignType.sign a = -SignType.sign b) ↔ (decide (0 < a) ≠ decide (0 < b)) := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb' <;>
    simp [sign_neg, sign_pos, ha', hb', not_lt.mpr ha'.le, not_lt.mpr hb'.le]

private lemma sparsePolyDesc_props {k : ℕ} {rest : List ℕ} (hds : IsDesc (k :: rest))
    {c : ℕ → ℝ} (hc : ∀ m ∈ k :: rest, c m ≠ 0) :
    (sparsePolyDesc (k :: rest) c).natDegree = k ∧
      (sparsePolyDesc (k :: rest) c).leadingCoeff = c k ∧
      (sparsePolyDesc (k :: rest) c).signVariations =
        listBoolChanges (fun m ↦ decide (0 < c m)) (k :: rest) := by
  induction rest generalizing k with
  | nil =>
    have hck : c k ≠ 0 := hc k (by simp)
    have hP : sparsePolyDesc [k] c = C (c k) * X ^ k := by simp [sparsePolyDesc]
    have hdeg : (C (c k) * X ^ k).natDegree = k :=
      Polynomial.natDegree_C_mul_X_pow k (c k) hck
    have hlc : (C (c k) * X ^ k).leadingCoeff = c k := by
      rw [leadingCoeff, hdeg, coeff_C_mul, coeff_X_pow]; simp
    have hsv : (C (c k) * X ^ k).signVariations = 0 := by
      rw [C_mul_X_pow_eq_monomial, Polynomial.signVariations_monomial]
    rw [hP]
    exact ⟨hdeg, hlc, hsv⟩
  | cons y tail ih =>
    have hck : c k ≠ 0 := hc k (by simp)
    have hcy : c y ≠ 0 := hc y (by simp)
    obtain ⟨hQ_deg, hQ_lc, hQ_sv⟩ :=
      ih hds.2 fun m hm ↦ hc m (List.mem_cons_of_mem k hm)
    let Q := sparsePolyDesc (y :: tail) c
    have hdeg_lt : Q.natDegree < k := hQ_deg.symm ▸ hds.1
    have hP_eq : sparsePolyDesc (k :: y :: tail) c = C (c k) * X ^ k + Q := rfl
    have hP_coeff : ∀ m : ℕ, (C (c k) * X ^ k + Q).coeff m =
        (if m = k then c k else 0) + Q.coeff m := fun m ↦ by
      simp [coeff_C_mul, coeff_X_pow]
    have hP_deg : (C (c k) * X ^ k + Q).natDegree = k := by
      refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
        (le_natDegree_of_ne_zero ?_)
      · rw [hP_coeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
          coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
      · rw [hP_coeff, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
          coeff_eq_zero_of_natDegree_lt hdeg_lt, add_zero]
        exact hck
    have hP_lc : (C (c k) * X ^ k + Q).leadingCoeff = c k := by
      rw [leadingCoeff, hP_deg, hP_coeff, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        coeff_eq_zero_of_natDegree_lt hdeg_lt, add_zero]
    have hP_ne : C (c k) * X ^ k + Q ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mp (by rw [hP_lc]; exact hck)
    have hP_erase : (C (c k) * X ^ k + Q).eraseLead = Q := by
      ext m
      rw [Polynomial.eraseLead_coeff, hP_deg]
      split_ifs with hmk
      · subst hmk; exact (coeff_eq_zero_of_natDegree_lt hdeg_lt).symm
      · rw [hP_coeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (hmk h)), zero_add]
    have hif : (if SignType.sign (c k) = -SignType.sign (c y) then (1 : ℕ) else 0) =
        if decide (0 < c k) ≠ decide (0 < c y) then 1 else 0 := by
      have hiff := sign_eq_neg_sign_iff hck hcy
      by_cases h1 : SignType.sign (c k) = -SignType.sign (c y)
      · have h2 : decide (0 < c k) ≠ decide (0 < c y) := hiff.mp h1
        simp [h1, h2]
      · have h2 : ¬ (decide (0 < c k) ≠ decide (0 < c y)) := fun h ↦ h1 (hiff.mpr h)
        simp [h1, h2]
    have hP_sv : (C (c k) * X ^ k + Q).signVariations =
        listBoolChanges (fun m ↦ decide (0 < c m)) (k :: y :: tail) := by
      rw [Polynomial.signVariations_eq_eraseLead_add_ite hP_ne, hP_erase, hP_lc, hQ_lc, hQ_sv,
        listBoolChanges, hif]
      omega
    rw [hP_eq]
    exact ⟨hP_deg, hP_lc, hP_sv⟩

/-! ### Change-interval extraction from ascending lists -/

private def changePairs (f : ℕ → Bool) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (if f a ≠ f b then [(a, b)] else []) ++ changePairs f (b :: rest)

private def IsPairAsc : List (ℕ × ℕ) → Prop
  | [] => True
  | [(a, b)] => a < b
  | (a₁, b₁) :: (a₂, b₂) :: rest => a₁ < b₁ ∧ b₁ ≤ a₂ ∧ IsPairAsc ((a₂, b₂) :: rest)

private lemma changePairs_length (f : ℕ → Bool) (xs : List ℕ) :
    (changePairs f xs).length = listBoolChanges f xs := by
  induction xs with
  | nil => simp [changePairs, listBoolChanges]
  | cons a rest ih =>
    cases rest with
    | nil => simp [changePairs, listBoolChanges]
    | cons b tail =>
      simp only [changePairs, listBoolChanges, List.length_append, ih]
      split_ifs <;> simp

private lemma changePairs_mem (f : ℕ → Bool) {xs : List ℕ} (hxs : IsAsc xs) :
    ∀ p ∈ changePairs f xs, p.1 ∈ xs ∧ p.2 ∈ xs ∧ p.1 < p.2 ∧ f p.1 ≠ f p.2 := by
  induction xs with
  | nil => intro p hp; simp [changePairs] at hp
  | cons a rest ih =>
    cases rest with
    | nil => intro p hp; simp [changePairs] at hp
    | cons b tail =>
      intro p hp
      simp only [changePairs, List.mem_append] at hp
      rcases hp with hp1 | hp2
      · split_ifs at hp1 with hne
        · simp only [List.mem_singleton] at hp1
          subst hp1
          exact ⟨by simp, by simp, hxs.1, hne⟩
        · simp at hp1
      · obtain ⟨h1, h2, hlt, hne⟩ := ih hxs.2 p hp2
        exact ⟨by simp [h1], by simp [h2], hlt, hne⟩

private lemma changePairs_isPairAsc (f : ℕ → Bool) :
    ∀ {xs : List ℕ}, IsAsc xs →
      IsPairAsc (changePairs f xs) ∧
        ∀ u ∈ xs, (∀ v ∈ xs, u ≤ v) → ∀ p ∈ changePairs f xs, u ≤ p.1 := by
  intro xs hxs
  induction xs with
  | nil => exact ⟨trivial, fun _ _ _ p hp ↦ by simp [changePairs] at hp⟩
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨trivial, fun _ _ _ p hp ↦ by simp [changePairs] at hp⟩
    | cons b tail =>
      obtain ⟨hpair, hmin⟩ := ih hxs.2
      have hmin_b : ∀ p ∈ changePairs f (b :: tail), b ≤ p.1 :=
        hmin b (by simp) fun v hv ↦ by
          simp only [List.mem_cons] at hv
          rcases hv with rfl | hvt
          · exact le_rfl
          · exact (isAsc_head_lt_mem hxs.2 v hvt).le
      have hasc_hd : IsPairAsc (changePairs f (a :: b :: tail)) := by
        simp only [changePairs]
        split_ifs with hne
        · cases hcp : changePairs f (b :: tail) with
          | nil => exact hxs.1
          | cons q qs =>
            have hbq : b ≤ q.1 := hmin_b q (by rw [hcp]; simp)
            have hpair' : IsPairAsc (q :: qs) := hcp ▸ hpair
            exact ⟨hxs.1, hbq, hpair'⟩
        · simpa using hpair
      refine ⟨hasc_hd, fun u hu hu_min p hp ↦ ?_⟩
      simp only [changePairs, List.mem_append] at hp
      rcases hp with hp1 | hp2
      · split_ifs at hp1
        · simp only [List.mem_singleton] at hp1
          subst hp1
          exact hu_min a (by simp)
        · simp at hp1
      · exact (hu_min b (by simp)).trans (hmin_b p hp2)

private lemma isPairAsc_mono :
    ∀ {ps : List (ℕ × ℕ)}, IsPairAsc ps →
      ∀ {i j : ℕ} (hi : i < ps.length) (hj : j < ps.length), i < j → ps[i].2 ≤ ps[j].1 := by
  intro ps
  induction ps with
  | nil => intro _ i _ hi; simp at hi
  | cons p rest ih =>
    cases rest with
    | nil => intro _ i j hi hj hij; simp at hi hj; omega
    | cons q qs =>
      intro hps i j hi hj hij
      rcases i with _ | i <;> rcases j with _ | j
      · omega
      · rcases j with _ | j
        · exact hps.2.1
        · have hlen_q : 0 < (q :: qs).length := by simp
          have hlen_j : j + 1 < (q :: qs).length := by
            simp only [List.length_cons] at hj ⊢; omega
          have hle := ih hps.2.2 hlen_q hlen_j (by omega)
          have hq_lt : q.1 < q.2 := by
            cases qs with
            | nil => exact hps.2.2
            | cons r rs => exact hps.2.2.1
          exact hps.2.1.trans (hq_lt.le.trans hle)
      · omega
      · have hi' : i < (q :: qs).length := by simp only [List.length_cons] at hi ⊢; omega
        have hj' : j < (q :: qs).length := by simp only [List.length_cons] at hj ⊢; omega
        exact ih hps.2.2 hi' hj' (by omega)

/-! ### Dominance estimate for $K^{d^2 - m^2}$ sparse polynomials -/

private lemma nat_two_mul_add_dist_sq (k m : ℕ) :
    2 * k * m + (if m ≤ k then k - m else m - k) ^ 2 = m ^ 2 + k ^ 2 := by
  split_ifs with hmk
  · obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hmk
    simp only [Nat.add_sub_cancel_left]
    ring
  · have hkm : k ≤ m := by omega
    obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hkm
    simp only [Nat.add_sub_cancel_left]
    ring

private lemma sparsePolyDesc_eval_dom {d : ℕ} (hd1 : 1 ≤ d) {ds : List ℕ} (hds : IsDesc ds)
    (hds_le : ∀ m ∈ ds, m ≤ d) (hlen : ds.length ≤ d + 1)
    (s : ℕ → ℝ) (hs : ∀ m, s m = 1 ∨ s m = -1)
    {k : ℕ} (hk_mem : k ∈ ds) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let K : ℝ := (d : ℝ) + 2
    let c : ℕ → ℝ := fun m ↦ s m * K ^ (d ^ 2 - m ^ 2)
    let x : ℝ := sgn * K ^ (2 * k)
    0 < sgn ^ k * s k * (sparsePolyDesc ds c).eval x := by
  intro K c x
  have hK_gt_d : (d : ℝ) < K := by dsimp [K]; linarith
  have hK_gt_one : 1 < K := by dsimp [K]; linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hK_pos : 0 < K := by linarith
  let term : ℕ → ℝ := fun m ↦ c m * x ^ m
  have hterm_abs : ∀ m ∈ ds, m ≠ k → |term m| ≤ K ^ (d ^ 2 + k ^ 2 - 1) := by
    intro m hm hmk
    have hm_le : m ≤ d := hds_le m hm
    have hk_le : k ≤ d := hds_le k hk_mem
    let δ : ℕ := if m ≤ k then k - m else m - k
    have hδ1 : 1 ≤ δ := by dsimp [δ]; split_ifs <;> omega
    have hδ_sq : 1 ≤ δ ^ 2 := one_le_pow₀ hδ1
    have hid : 2 * k * m + δ ^ 2 = m ^ 2 + k ^ 2 := nat_two_mul_add_dist_sq k m
    have hexp_eq : (d ^ 2 - m ^ 2) + 2 * k * m + δ ^ 2 = d ^ 2 + k ^ 2 := by
      have hm2_le : m ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hm_le 2
      omega
    have hexp_le : (d ^ 2 - m ^ 2) + 2 * k * m ≤ d ^ 2 + k ^ 2 - 1 := by omega
    have hsm_abs : |s m| = 1 := by rcases hs m with h1 | h1 <;> simp [h1]
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with h1 | h1 <;> simp [h1]
    have htm_abs : |term m| = K ^ ((d ^ 2 - m ^ 2) + 2 * k * m) := by
      dsimp [term, c, x]
      rw [abs_mul, abs_mul, hsm_abs, one_mul, abs_of_pos (pow_pos hK_pos _), abs_pow, abs_mul,
        hsgn_abs, one_mul, abs_of_pos (pow_pos hK_pos _), ← pow_mul, ← pow_add]
    rw [htm_abs]
    exact pow_le_pow_right₀ hK_gt_one.le hexp_le
  have hk_term : term k = (sgn ^ k * s k) * K ^ (d ^ 2 + k ^ 2) := by
    dsimp [term, c, x]
    have hk_le : k ≤ d := hds_le k hk_mem
    have hk2_le : k ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hk_le 2
    have h2k : 2 * k * k = 2 * k ^ 2 := by ring
    rw [mul_pow, ← pow_mul, mul_assoc (s k), ← mul_assoc (K ^ (d ^ 2 - k ^ 2)),
      mul_comm (K ^ (d ^ 2 - k ^ 2)) (sgn ^ k), mul_assoc (sgn ^ k), ← pow_add,
      show d ^ 2 - k ^ 2 + 2 * k * k = d ^ 2 + k ^ 2 by omega]
    ring
  have hnodup : ds.Nodup := isDesc_nodup hds
  have hsum_eq : (ds.map term).sum =
      term k + ((ds.erase k).map term).sum := by
    have hmap : ((k :: ds.erase k).map term).sum = (ds.map term).sum :=
      ((List.perm_cons_erase hk_mem).symm.map term).sum_eq
    simpa using hmap.symm
  have hrem_abs : |((ds.erase k).map term).sum| ≤
      ((ds.erase k).length : ℝ) * K ^ (d ^ 2 + k ^ 2 - 1) := by
    have hgen : ∀ l : List ℕ, (∀ m ∈ l, |term m| ≤ K ^ (d ^ 2 + k ^ 2 - 1)) →
        |(l.map term).sum| ≤ (l.length : ℝ) * K ^ (d ^ 2 + k ^ 2 - 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons m tail ihl =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc |term m + (tail.map term).sum|
            ≤ |term m| + |(tail.map term).sum| := abs_add_le _ _
          _ ≤ K ^ (d ^ 2 + k ^ 2 - 1) + (tail.length : ℝ) * K ^ (d ^ 2 + k ^ 2 - 1) :=
              add_le_add (hl m (by simp)) (ihl fun u hu ↦ hl u (by simp [hu]))
          _ = ((tail.length : ℝ) + 1) * K ^ (d ^ 2 + k ^ 2 - 1) := by ring
    refine hgen (ds.erase k) fun m hm ↦ ?_
    have hne : m ≠ k := fun h ↦ by subst h; exact hnodup.not_mem_erase hm
    have hmem : m ∈ ds := List.mem_of_mem_erase hm
    exact hterm_abs m hmem hne
  have hlen_erase : (ds.erase k).length ≤ d := by
    rw [List.length_erase_of_mem hk_mem]
    omega
  have hrem_lt : |((ds.erase k).map term).sum| < K ^ (d ^ 2 + k ^ 2) := by
    have h1 : ((ds.erase k).length : ℝ) * K ^ (d ^ 2 + k ^ 2 - 1) ≤
        (d : ℝ) * K ^ (d ^ 2 + k ^ 2 - 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_erase) (pow_pos hK_pos _).le
    have h2 : (d : ℝ) * K ^ (d ^ 2 + k ^ 2 - 1) < K * K ^ (d ^ 2 + k ^ 2 - 1) :=
      mul_lt_mul_of_pos_right hK_gt_d (pow_pos hK_pos _)
    have hd_sq_pos : 0 < d ^ 2 := pow_pos hd1 2
    have h3 : K * K ^ (d ^ 2 + k ^ 2 - 1) = K ^ (d ^ 2 + k ^ 2) := by
      rw [← pow_succ', show (d ^ 2 + k ^ 2 - 1) + 1 = d ^ 2 + k ^ 2 by omega]
    exact lt_of_le_of_lt (le_trans hrem_abs h1) (lt_of_lt_of_eq h2 h3)
  have hsign_sq : (sgn ^ k * s k) ^ 2 = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with h1 | h1 <;> simp [h1]
    have hsk2 : s k ^ 2 = 1 := by rcases hs k with h1 | h1 <;> simp [h1]
    simp [hsgn2, hsk2]
  have heval : (sparsePolyDesc ds c).eval x =
      (sgn ^ k * s k) * K ^ (d ^ 2 + k ^ 2) + ((ds.erase k).map term).sum := by
    rw [sparsePolyDesc_eval, hsum_eq, hk_term]
  rw [heval, mul_add, ← mul_assoc, ← sq, hsign_sq, one_mul]
  have hrem_abs2 : |sgn ^ k * s k * ((ds.erase k).map term).sum| < K ^ (d ^ 2 + k ^ 2) := by
    rw [abs_mul, abs_mul, show |sgn ^ k| = 1 by rcases hsgn with h1 | h1 <;> simp [h1],
      show |s k| = 1 by rcases hs k with h1 | h1 <;> simp [h1], one_mul, one_mul]
    exact hrem_lt
  linarith [(abs_lt.mp hrem_abs2).1]

/-! ### Explicit exponent list for $(D(a, b, c), (2j + 1, 2r))$ -/

private def sigmaDBool (b c k : ℕ) : Bool :=
  if 2 * b + 2 * c ≤ k then true else if 2 * c ≤ k then decide (Even k) else false

private lemma sigmaD_signs_eq_sigmaDBool {d a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 2 * a + 2 * b + 2 * c = d + 1) (k : ℕ) (hk : k ≤ d) :
    (sigmaD a b c ha hb hc hd).signs ⟨k, Nat.lt_succ_of_le hk⟩ = sigmaDBool b c k := by
  simp [sigmaD_signs, sigmaDBool]

private lemma listBoolChanges_const_false (l : List ℕ) (f : ℕ → Bool)
    (hf : ∀ x ∈ l, f x = false) : listBoolChanges f l = 0 := by
  induction l with
  | nil => simp [listBoolChanges]
  | cons a rest ih =>
    cases rest with
    | nil => simp [listBoolChanges]
    | cons b tail =>
      have ha : f a = false := hf a (by simp)
      have hb : f b = false := hf b (by simp)
      rw [listBoolChanges, ha, hb]
      simp [ih fun x hx ↦ hf x (by simp [hx])]

private lemma listBoolChanges_const_true (l : List ℕ) (f : ℕ → Bool)
    (hf : ∀ x ∈ l, f x = true) : listBoolChanges f l = 0 := by
  induction l with
  | nil => simp [listBoolChanges]
  | cons a rest ih =>
    cases rest with
    | nil => simp [listBoolChanges]
    | cons b tail =>
      have ha : f a = true := hf a (by simp)
      have hb : f b = true := hf b (by simp)
      rw [listBoolChanges, ha, hb]
      simp [ih fun x hx ↦ hf x (by simp [hx])]

private lemma range_map_head? (base n : ℕ) (hn : 0 < n) :
    ((List.range n).map (base + ·)).head? = some base := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [List.range_succ_eq_map]

private lemma range_map_getLast? (base n : ℕ) (hn : 0 < n) :
    ((List.range n).map (base + ·)).getLast? = some (base + n - 1) := by
  rw [List.getLast?_map, List.getLast?_range]
  simp only [hn.ne', ↓reduceIte, Option.map_some]
  congr 1; omega

private lemma range_map_succ_eq (base n : ℕ) :
    (List.range (n + 1)).map (base + ·) = base :: (List.range n).map (base + 1 + ·) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [add_zero, Function.comp_def]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  omega

private lemma listBoolChanges_alt_even (base : ℕ) (n : ℕ) (f : ℕ → Bool)
    (hf : ∀ k, k < n → f (base + k) = decide (Even (base + k))) :
    listBoolChanges f ((List.range n).map (base + ·)) = n - 1 := by
  induction n generalizing base with
  | zero => simp [listBoolChanges]
  | succ m ih =>
    cases m with
    | zero => simp [listBoolChanges]
    | succ m' =>
      rw [range_map_succ_eq base (m' + 1), range_map_succ_eq (base + 1) m', listBoolChanges]
      have h0 : f base = decide (Even base) := by simpa using hf 0 (by omega)
      have h1 : f (base + 1) = decide (Even (base + 1)) := hf 1 (by omega)
      have hne : f base ≠ f (base + 1) := by
        rw [h0, h1, ne_eq, decide_eq_decide, Nat.even_add_one]
        tauto
      rw [← range_map_succ_eq (base + 1) m']
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [ih (base + 1) fun k hk ↦ by simpa [add_assoc] using hf (1 + k) (by omega)]
      omega

private lemma listBoolChanges_alt_odd (base : ℕ) (n : ℕ) (f : ℕ → Bool)
    (hf : ∀ k, k < n → f (base + k) = decide (Odd (base + k))) :
    listBoolChanges f ((List.range n).map (base + ·)) = n - 1 := by
  induction n generalizing base with
  | zero => simp [listBoolChanges]
  | succ m ih =>
    cases m with
    | zero => simp [listBoolChanges]
    | succ m' =>
      rw [range_map_succ_eq base (m' + 1), range_map_succ_eq (base + 1) m', listBoolChanges]
      have h0 : f base = decide (Odd base) := by simpa using hf 0 (by omega)
      have h1 : f (base + 1) = decide (Odd (base + 1)) := hf 1 (by omega)
      have hne : f base ≠ f (base + 1) := by
        rw [h0, h1, ne_eq, decide_eq_decide, Nat.odd_add_one]
        tauto
      rw [← range_map_succ_eq (base + 1) m']
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [ih (base + 1) fun k hk ↦ by simpa [add_assoc] using hf (1 + k) (by omega)]
      omega

private lemma isAsc_range_map (base n : ℕ) :
    IsAsc ((List.range n).map (base + ·)) := by
  induction n generalizing base with
  | zero => simp [IsAsc]
  | succ m ih =>
    rw [range_map_succ_eq]
    exact isAsc_of_mem_lt (ih (base + 1)) fun x hx ↦ by
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨k, _, rfl⟩
      omega

/-- **Remark item 3** (`disconnect.tex:479-493`): For $a, b, c \ge 1$ with $2a + 2b + 2c = d + 1$,
every couple $(D(a, b, c), (2j + 1, 2r))$ with $0 \le j \le b$ and $1 \le r \le a + c - 1$ is
realizable. -/
theorem isRealizable_sigmaD_odd_even {d a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 2 * a + 2 * b + 2 * c = d + 1) {j r : ℕ} (hjb : j ≤ b) (hr1 : 1 ≤ r)
    (hr_max : r ≤ a + c - 1) :
    IsRealizable (sigmaD a b c ha hb hc hd) (2 * j + 1) (2 * r) := by
  let σ := sigmaD a b c ha hb hc hd
  let r₁ : ℕ := min (r - 1) (c - 1)
  let r₂ : ℕ := (r - 1) - r₁
  have hr₁_le : r₁ ≤ c - 1 := min_le_right _ _
  have hr₂_le : r₂ ≤ a - 1 := by dsimp [r₂, r₁]; omega
  have hr_eq : r₁ + r₂ + 1 = r := by dsimp [r₂, r₁]; omega
  let L₁ : List ℕ := (List.range (2 * r₁ + 2)).map (0 + ·)
  let L₂ : List ℕ := (List.range (2 * j)).map (2 * c + ·)
  let L₃ : List ℕ := (List.range (2 * r₂ + 1)).map (2 * b + 2 * c + ·)
  let L₄ : List ℕ := [d]
  let exps : List ℕ := L₁ ++ L₂ ++ L₃ ++ L₄
  have hL₁_mem : ∀ x ∈ L₁, x < 2 * c := fun x hx ↦ by
    simp only [L₁, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩; omega
  have hL₂_mem : ∀ x ∈ L₂, 2 * c ≤ x ∧ x < 2 * b + 2 * c := fun x hx ↦ by
    simp only [L₂, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩; omega
  have hL₃_mem : ∀ x ∈ L₃, 2 * b + 2 * c ≤ x ∧ x < d := fun x hx ↦ by
    simp only [L₃, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩; omega
  have hL₄_mem : ∀ x ∈ L₄, x = d := fun x hx ↦ by simpa [L₄] using hx
  have hexps_asc : IsAsc exps := by
    refine isAsc_append (isAsc_append (isAsc_append (isAsc_range_map 0 _) (isAsc_range_map _ _)
      fun x hx y hy ↦ (hL₁_mem x hx).trans_le (hL₂_mem y hy).1)
      (isAsc_range_map _ _) fun x hx y hy ↦ ?_) (by simp [L₄, IsAsc]) fun x hx y hy ↦ ?_
    · rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · exact (hL₁_mem x hx1).trans_le ((by omega : 2 * c ≤ 2 * b + 2 * c).trans (hL₃_mem y hy).1)
      · exact (hL₂_mem x hx2).2.trans_le (hL₃_mem y hy).1
    · rw [hL₄_mem y hy]
      rw [List.mem_append, List.mem_append] at hx
      rcases hx with (hx1 | hx2) | hx3
      · exact (hL₁_mem x hx1).trans (by omega)
      · exact (hL₂_mem x hx2).2.trans (by omega)
      · exact (hL₃_mem x hx3).2
  have hexps_le : ∀ m ∈ exps, m ≤ d := fun m hm ↦ by
    simp only [exps, List.mem_append] at hm
    rcases hm with ((h1 | h2) | h3) | h4
    · exact ((hL₁_mem m h1).trans (by omega)).le
    · exact ((hL₂_mem m h2).2.trans (by omega)).le
    · exact (hL₃_mem m h3).2.le
    · exact (hL₄_mem m h4).le
  have hexps_len : exps.length ≤ d + 1 :=
    isAsc_length_le hexps_asc 0 d (fun m hm ↦ ⟨Nat.zero_le m, hexps_le m hm⟩) (Nat.zero_le d)
  let ds : List ℕ := exps.reverse
  have hds_desc : IsDesc ds := isDesc_reverse hexps_asc
  have hds_le : ∀ m ∈ ds, m ≤ d := fun m hm ↦ hexps_le m (List.mem_reverse.mp hm)
  have hds_len : ds.length ≤ d + 1 := by simpa [ds] using hexps_len
  let K : ℝ := (d : ℝ) + 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let s : ℕ → ℝ := fun m ↦ if sigmaDBool b c m then 1 else -1
  have hs_pm : ∀ m, s m = 1 ∨ s m = -1 := fun m ↦ by dsimp [s]; split_ifs <;> simp
  let cfn : ℕ → ℝ := fun m ↦ s m * K ^ (d ^ 2 - m ^ 2)
  have hcfn_ne : ∀ m, cfn m ≠ 0 := fun m ↦ by
    dsimp [cfn]
    refine mul_ne_zero ?_ (pow_ne_zero _ hK_pos.ne')
    dsimp [s]; split_ifs <;> norm_num
  have hcfn_pos : ∀ m, decide (0 < cfn m) = sigmaDBool b c m := fun m ↦ by
    dsimp [cfn, s]
    by_cases hsm : sigmaDBool b c m = true
    · simp only [hsm, ↓reduceIte, one_mul, decide_eq_true_eq]
      exact pow_pos hK_pos _
    · have hsf : sigmaDBool b c m = false := Bool.eq_false_iff.mpr hsm
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
        decide_eq_false_iff_not, not_lt]
      exact neg_nonpos.mpr (pow_pos hK_pos _).le
  have hncfn_pos : ∀ m, decide (0 < (-1 : ℝ) ^ m * cfn m) =
      xor (sigmaDBool b c m) (decide (Odd m)) := fun m ↦ by
    dsimp [cfn, s]
    by_cases hsm : sigmaDBool b c m = true <;> rcases Nat.even_or_odd m with hm | hm
    · simp [hsm, hm.neg_one_pow, Nat.not_odd_iff_even.mpr hm, pow_pos hK_pos]
    · simp [hsm, hm.neg_one_pow, hm, (pow_pos hK_pos _).le]
    · have hsf : sigmaDBool b c m = false := Bool.eq_false_iff.mpr hsm
      simp [hsf, hm.neg_one_pow, Nat.not_odd_iff_even.mpr hm, (pow_pos hK_pos _).le]
    · have hsf : sigmaDBool b c m = false := Bool.eq_false_iff.mpr hsm
      simp [hsf, hm.neg_one_pow, hm, pow_pos hK_pos]
  have hds_cons : ∃ rest, ds = d :: rest := by
    refine ⟨(L₁ ++ L₂ ++ L₃).reverse, ?_⟩
    simp [ds, exps, L₄]
  obtain ⟨ds_rest, hds_eq⟩ := hds_cons
  let R : ℝ[X] := sparsePolyDesc ds cfn
  have hR_props : R.natDegree = d ∧ R.leadingCoeff = cfn d ∧
      R.signVariations = listBoolChanges (fun m ↦ decide (0 < cfn m)) ds := by
    have hP := sparsePolyDesc_props (hds_eq ▸ hds_desc) fun m _ ↦ hcfn_ne m
    rwa [← hds_eq] at hP
  have hR_deg : R.natDegree = d := hR_props.1
  have hR_lc : 0 < R.leadingCoeff := by
    rw [hR_props.2.1]
    have hsd : sigmaDBool b c d = true := by simp [sigmaDBool]; omega
    simp [cfn, s, hsd]
  have hR_ne : R ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hR_lc.ne'
  have hR_signs : ∀ k : Fin d, R.coeff k.val ≠ 0 →
      decide (0 < R.coeff k.val) = σ.signs k.castSucc := fun k hk ↦ by
    rw [sparsePolyDesc_coeff hds_desc] at hk ⊢
    by_cases hmem : k.val ∈ ds
    · simp only [hmem, ↓reduceIte]
      rw [hcfn_pos, ← sigmaD_signs_eq_sigmaDBool ha hb hc hd k.val k.isLt.le]
      rfl
    · simp only [hmem, ↓reduceIte] at hk
      exact False.elim (hk rfl)
  let sb := sigmaDBool b c
  let nb := fun m ↦ xor (sigmaDBool b c m) (decide (Odd m))
  have hL₁_last : L₁.getLast? = some (2 * r₁ + 1) := by
    simpa [L₁] using range_map_getLast? 0 (2 * r₁ + 2) (by omega)
  have hL₃_head : L₃.head? = some (2 * b + 2 * c) :=
    range_map_head? (2 * b + 2 * c) (2 * r₂ + 1) (by omega)
  have hL₃_last : L₃.getLast? = some (2 * b + 2 * c + 2 * r₂) := by
    have h := range_map_getLast? (2 * b + 2 * c) (2 * r₂ + 1) (by omega)
    simpa [L₃, show 2 * b + 2 * c + (2 * r₂ + 1) - 1 = 2 * b + 2 * c + 2 * r₂ by omega] using h
  have hL₄_head : L₄.head? = some d := by simp [L₄]
  have hs_changes : listBoolChanges sb exps = 2 * j + 1 := by
    have h1 : listBoolChanges sb L₁ = 0 := listBoolChanges_const_false L₁ sb fun x hx ↦ by
      have hx' := hL₁_mem x hx
      simp [sb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ x by omega, show ¬ 2 * c ≤ x by omega]
    have h2 : listBoolChanges sb L₂ = if j = 0 then 0 else 2 * j - 1 := by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · simp [L₂, listBoolChanges]
      · simp only [hj_pos.ne', ↓reduceIte]
        have halt := listBoolChanges_alt_even (2 * c) (2 * j) sb fun k hk ↦ by
          simp [sb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ 2 * c + k by omega,
            show 2 * c ≤ 2 * c + k by omega]
        simpa [L₂] using halt
    have h3 : listBoolChanges sb L₃ = 0 := listBoolChanges_const_true L₃ sb fun x hx ↦ by
      have hx' := hL₃_mem x hx
      simp [sb, sigmaDBool, hx'.1]
    have h4 : listBoolChanges sb L₄ = 0 := by simp [L₄, listBoolChanges]
    have hL₁₂_last :
        (L₁ ++ L₂).getLast? = some (if j = 0 then 2 * r₁ + 1 else 2 * c + 2 * j - 1) := by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · simp [L₂, hL₁_last]
      · rw [List.getLast?_append_of_ne_nil _ (by simp [L₂]; omega)]
        have h := range_map_getLast? (2 * c) (2 * j) (by omega)
        simpa [L₂, hj_pos.ne'] using h
    have h12 : listBoolChanges sb (L₁ ++ L₂) = 2 * j := by
      rw [listBoolChanges_append, h1, h2, hL₁_last]
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · simp [L₂]
      · rw [range_map_head? (2 * c) (2 * j) (by omega)]
        have hs1 : sb (2 * r₁ + 1) = false := by
          simp [sb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ 2 * r₁ + 1 by omega,
            show ¬ 2 * c ≤ 2 * r₁ + 1 by omega]
        have hs2 : sb (2 * c) = true := by
          simp [sb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ 2 * c by omega]
        simp only [hs1, hs2, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte,
          hj_pos.ne']
        omega
    have h123 : listBoolChanges sb (L₁ ++ L₂ ++ L₃) = 2 * j + 1 := by
      rw [listBoolChanges_append, h12, h3, hL₁₂_last, hL₃_head]
      have hs_end : sb (if j = 0 then 2 * r₁ + 1 else 2 * c + 2 * j - 1) = false := by
        split_ifs with hj0
        · simp [sb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ 2 * r₁ + 1 by omega,
            show ¬ 2 * c ≤ 2 * r₁ + 1 by omega]
        · have hodd : ¬ Even (2 * c + 2 * j - 1) := fun ⟨m, hm⟩ ↦ by omega
          simp [sb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ 2 * c + 2 * j - 1 by omega,
            show 2 * c ≤ 2 * c + 2 * j - 1 by omega, hodd]
      have hs_hd3 : sb (2 * b + 2 * c) = true := by simp [sb, sigmaDBool]
      simp [hs_end, hs_hd3]
    rw [show exps = (L₁ ++ L₂ ++ L₃) ++ L₄ from rfl, listBoolChanges_append, h123, h4]
    have h123_last : (L₁ ++ L₂ ++ L₃).getLast? = some (2 * b + 2 * c + 2 * r₂) := by
      rw [List.getLast?_append_of_ne_nil _ (by simp [L₃]), hL₃_last]
    rw [h123_last, hL₄_head]
    have hs_e : sb (2 * b + 2 * c + 2 * r₂) = true := by simp [sb, sigmaDBool]
    have hs_d : sb d = true := by simp [sb, sigmaDBool]; omega
    simp [hs_e, hs_d]
  have hn_changes : listBoolChanges nb exps = 2 * r := by
    have h1 : listBoolChanges nb L₁ = 2 * r₁ + 1 := by
      have halt := listBoolChanges_alt_odd 0 (2 * r₁ + 2) nb fun k hk ↦ by
        simp [nb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ k by omega, show ¬ 2 * c ≤ k by omega]
      simpa [L₁] using halt
    have h2 : listBoolChanges nb L₂ = 0 := listBoolChanges_const_true L₂ nb fun x hx ↦ by
      have hx' := hL₂_mem x hx
      rcases Nat.even_or_odd x with hx_ev | hx_odd
      · simp [nb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ x by omega, hx'.1, hx_ev,
          Nat.not_odd_iff_even.mpr hx_ev]
      · simp [nb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ x by omega, hx'.1,
          Nat.not_even_iff_odd.mpr hx_odd, hx_odd]
    have h3 : listBoolChanges nb L₃ = 2 * r₂ := by
      have halt := listBoolChanges_alt_even (2 * b + 2 * c) (2 * r₂ + 1) nb fun k hk ↦ by
        rcases Nat.even_or_odd (2 * b + 2 * c + k) with hpar | hpar
        · simp [nb, sigmaDBool, show 2 * b + 2 * c ≤ 2 * b + 2 * c + k by omega, hpar,
            Nat.not_odd_iff_even.mpr hpar]
        · simp [nb, sigmaDBool, show 2 * b + 2 * c ≤ 2 * b + 2 * c + k by omega, hpar,
            Nat.not_even_iff_odd.mpr hpar]
      simpa [L₃] using halt
    have h4 : listBoolChanges nb L₄ = 0 := by simp [L₄, listBoolChanges]
    have h12 : listBoolChanges nb (L₁ ++ L₂) = 2 * r₁ + 1 := by
      rw [listBoolChanges_append, h1, h2, hL₁_last]
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · simp [L₂]
      · rw [range_map_head? (2 * c) (2 * j) (by omega)]
        have hn1 : nb (2 * r₁ + 1) = true := by
          simp [nb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ 2 * r₁ + 1 by omega,
            show ¬ 2 * c ≤ 2 * r₁ + 1 by omega, show Odd (2 * r₁ + 1) from ⟨r₁, rfl⟩]
        have hn2 : nb (2 * c) = true := by
          simp [nb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ 2 * c by omega,
            show Even (2 * c) from ⟨c, by omega⟩,
            show ¬ Odd (2 * c) from fun ⟨m, hm⟩ ↦ by omega]
        simp [hn1, hn2]
    have hL₁₂_last :
        (L₁ ++ L₂).getLast? = some (if j = 0 then 2 * r₁ + 1 else 2 * c + 2 * j - 1) := by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · simp [L₂, hL₁_last]
      · rw [List.getLast?_append_of_ne_nil _ (by simp [L₂]; omega)]
        have h := range_map_getLast? (2 * c) (2 * j) (by omega)
        simpa [L₂, hj_pos.ne'] using h
    have h123 : listBoolChanges nb (L₁ ++ L₂ ++ L₃) = 2 * r₁ + 1 + 2 * r₂ := by
      rw [listBoolChanges_append, h12, h3, hL₁₂_last, hL₃_head]
      have hn_end : nb (if j = 0 then 2 * r₁ + 1 else 2 * c + 2 * j - 1) = true := by
        split_ifs with hj0
        · simp [nb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ 2 * r₁ + 1 by omega,
            show ¬ 2 * c ≤ 2 * r₁ + 1 by omega, show Odd (2 * r₁ + 1) from ⟨r₁, rfl⟩]
        · have hodd : Odd (2 * c + 2 * j - 1) := ⟨c + j - 1, by omega⟩
          simp [nb, sigmaDBool, show ¬ 2 * b + 2 * c ≤ 2 * c + 2 * j - 1 by omega,
            show 2 * c ≤ 2 * c + 2 * j - 1 by omega, Nat.not_even_iff_odd.mpr hodd, hodd]
      have hn_hd3 : nb (2 * b + 2 * c) = true := by
        simp [nb, sigmaDBool, show ¬ Odd (2 * b + 2 * c) from fun ⟨m, hm⟩ ↦ by omega]
      simp [hn_end, hn_hd3]
    rw [show exps = (L₁ ++ L₂ ++ L₃) ++ L₄ from rfl, listBoolChanges_append, h123, h4]
    have h123_last : (L₁ ++ L₂ ++ L₃).getLast? = some (2 * b + 2 * c + 2 * r₂) := by
      rw [List.getLast?_append_of_ne_nil _ (by simp [L₃]), hL₃_last]
    rw [h123_last, hL₄_head]
    have hn_e : nb (2 * b + 2 * c + 2 * r₂) = true := by
      simp [nb, sigmaDBool,
        show ¬ Odd (2 * b + 2 * c + 2 * r₂) from fun ⟨m, hm⟩ ↦ by omega]
    have hn_d : nb d = false := by
      have hodd_d : Odd d := ⟨a + b + c - 1, by omega⟩
      simp [nb, sigmaDBool, show 2 * b + 2 * c ≤ d by omega, hodd_d]
    simp [hn_e, hn_d]; omega
  have hR_sv : R.signVariations = 2 * j + 1 := by
    rw [hR_props.2.2, show (fun m ↦ decide (0 < cfn m)) = sb from funext hcfn_pos,
      show ds = exps.reverse from rfl, listBoolChanges_reverse, hs_changes]
  have hR_comp_sv : (R.comp (-X)).signVariations = 2 * r := by
    have hcomp_eq : R.comp (-X) = sparsePolyDesc ds (fun k ↦ (-1 : ℝ) ^ k * cfn k) :=
      sparsePolyDesc_comp_neg cfn
    have hcomp_ne : ∀ m ∈ d :: ds_rest, (-1 : ℝ) ^ m * cfn m ≠ 0 := fun m _ ↦
      mul_ne_zero (pow_ne_zero m (by norm_num)) (hcfn_ne m)
    have hcomp_props := sparsePolyDesc_props (hds_eq ▸ hds_desc) hcomp_ne
    rw [hcomp_eq, show ds = d :: ds_rest from hds_eq, hcomp_props.2.2, ← hds_eq]
    rw [show (fun m ↦ decide (0 < (-1 : ℝ) ^ m * cfn m)) = nb from funext hncfn_pos,
      show ds = exps.reverse from rfl, listBoolChanges_reverse, hn_changes]
  have hR0 : R.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, sparsePolyDesc_coeff hds_desc]
    have h0_mem : 0 ∈ ds := List.mem_reverse.mpr (by simp [exps, L₁, List.range_succ_eq_map])
    simp only [h0_mem, ↓reduceIte]
    exact hcfn_ne 0
  have hR_card : R.roots.card ≤ (2 * j + 1) + (2 * r) := by
    rw [roots_card_eq_posRoots_add_negRoots hR_ne hR0]
    have hpos := (Polynomial.descartes_rule_of_signs R).1
    have hneg := (Polynomial.descartes_rule_of_signs_neg R).1
    rw [← posRoots_def, hR_sv] at hpos
    rw [← negRoots_def, hR_comp_sv] at hneg
    omega
  have hnr : d - ((2 * j + 1) + 2 * r) ≤
      ((R.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
    have hsum := nonreal_card_eq_sub_roots_card hR_ne hR_deg
    omega
  let pPairs := changePairs sb exps
  let nPairs := changePairs nb exps
  have hpLen : pPairs.length = 2 * j + 1 := (changePairs_length sb exps).trans hs_changes
  have hnLen : nPairs.length = 2 * r := (changePairs_length nb exps).trans hn_changes
  have hpAsc := (changePairs_isPairAsc sb hexps_asc).1
  have hnAsc := (changePairs_isPairAsc nb hexps_asc).1
  have hK_gt_one : 1 < K := by dsimp [K]; linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hpos_eval : ∀ k ∈ exps, 0 < s k * R.eval (K ^ (2 * k)) := fun k hk ↦ by
    have h := sparsePolyDesc_eval_dom (by omega : 1 ≤ d) hds_desc hds_le hds_len s hs_pm
      (List.mem_reverse.mpr hk) 1 (Or.inl rfl)
    simpa [R, cfn, K] using h
  have hneg_eval : ∀ k ∈ exps,
      0 < ((-1 : ℝ) ^ k * s k) * R.eval (-(K ^ (2 * k))) := fun k hk ↦ by
    have h := sparsePolyDesc_eval_dom (by omega : 1 ≤ d) hds_desc hds_le hds_len s hs_pm
      (List.mem_reverse.mpr hk) (-1) (Or.inr rfl)
    simpa [R, cfn, K] using h
  let pPair : Fin (2 * j + 1) → ℕ × ℕ := fun i ↦ pPairs[i.val]'(by omega)
  let nPair : Fin (2 * r) → ℕ × ℕ := fun i ↦ nPairs[i.val]'(by omega)
  have hpPair_mem : ∀ i, pPair i ∈ pPairs := fun i ↦ List.getElem_mem (by omega)
  have hnPair_mem : ∀ i, nPair i ∈ nPairs := fun i ↦ List.getElem_mem (by omega)
  let aP : Fin (2 * j + 1) → ℝ := fun i ↦ K ^ (2 * (pPair i).1)
  let bP : Fin (2 * j + 1) → ℝ := fun i ↦ K ^ (2 * (pPair i).2)
  let aN : Fin (2 * r) → ℝ := fun i ↦ -(K ^ (2 * (nPair i).2))
  let bN : Fin (2 * r) → ℝ := fun i ↦ -(K ^ (2 * (nPair i).1))
  have haP_pos : ∀ i, 0 < aP i := fun i ↦ pow_pos hK_pos _
  have habP : ∀ i, aP i < bP i := fun i ↦ by
    have hmem := changePairs_mem sb hexps_asc _ (hpPair_mem i)
    exact pow_lt_pow_right₀ hK_gt_one (by omega)
  have hP_disj : ∀ i₁ i₂ : Fin (2 * j + 1), i₁ ≠ i₂ → bP i₁ ≤ aP i₂ ∨ bP i₂ ≤ aP i₁ := by
    intro i₁ i₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · left
      have hle := isPairAsc_mono hpAsc (by omega : i₁.val < pPairs.length)
        (by omega : i₂.val < pPairs.length) hlt
      exact pow_le_pow_right₀ hK_gt_one.le (Nat.mul_le_mul_left 2 hle)
    · right
      have hle := isPairAsc_mono hpAsc (by omega : i₂.val < pPairs.length)
        (by omega : i₁.val < pPairs.length) hgt
      exact pow_le_pow_right₀ hK_gt_one.le (Nat.mul_le_mul_left 2 hle)
  have hP_mul : ∀ i, R.eval (aP i) * R.eval (bP i) < 0 := fun i ↦ by
    have hmem := changePairs_mem sb hexps_asc _ (hpPair_mem i)
    rcases hmem with ⟨hm1, hm2, _, hdiff⟩
    have hp1 := hpos_eval _ hm1
    have hp2 := hpos_eval _ hm2
    have hps_sgn : ∀ k, (if sb k then (1 : ℝ) else -1) = s k := fun _ ↦ rfl
    rw [← hps_sgn] at hp1 hp2
    dsimp [aP, bP]
    cases hs1 : sb (pPair i).1 <;> cases hs2 : sb (pPair i).2
    · exact False.elim (hdiff (hs1.trans hs2.symm))
    · simp only [hs1, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_pos] at hp1
      simp only [hs2, ↓reduceIte, one_mul] at hp2
      exact mul_neg_of_neg_of_pos hp1 hp2
    · simp only [hs1, ↓reduceIte, one_mul] at hp1
      simp only [hs2, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_pos] at hp2
      exact mul_neg_of_pos_of_neg hp1 hp2
    · exact False.elim (hdiff (hs1.trans hs2.symm))
  have hbN_neg : ∀ i, bN i < 0 := fun i ↦ neg_lt_zero.mpr (pow_pos hK_pos _)
  have habN : ∀ i, aN i < bN i := fun i ↦ by
    have hmem := changePairs_mem nb hexps_asc _ (hnPair_mem i)
    exact neg_lt_neg (pow_lt_pow_right₀ hK_gt_one (by omega))
  have hN_disj : ∀ i₁ i₂ : Fin (2 * r), i₁ ≠ i₂ → bN i₁ ≤ aN i₂ ∨ bN i₂ ≤ aN i₁ := by
    intro i₁ i₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · right
      have hle := isPairAsc_mono hnAsc (by omega : i₁.val < nPairs.length)
        (by omega : i₂.val < nPairs.length) hlt
      exact neg_le_neg (pow_le_pow_right₀ hK_gt_one.le (Nat.mul_le_mul_left 2 hle))
    · left
      have hle := isPairAsc_mono hnAsc (by omega : i₂.val < nPairs.length)
        (by omega : i₁.val < nPairs.length) hgt
      exact neg_le_neg (pow_le_pow_right₀ hK_gt_one.le (Nat.mul_le_mul_left 2 hle))
  have hN_mul : ∀ i, R.eval (aN i) * R.eval (bN i) < 0 := fun i ↦ by
    have hmem := changePairs_mem nb hexps_asc _ (hnPair_mem i)
    rcases hmem with ⟨hm1, hm2, _, hdiff⟩
    have hn1 := hneg_eval _ hm1
    have hn2 := hneg_eval _ hm2
    have hns_sgn : ∀ k, (if nb k then (1 : ℝ) else -1) = (-1 : ℝ) ^ k * s k := fun k ↦ by
      dsimp [nb, s]
      by_cases hsk : sigmaDBool b c k = true <;> rcases Nat.even_or_odd k with hk | hk
      · simp [hsk, hk.neg_one_pow, Nat.not_odd_iff_even.mpr hk]
      · simp [hsk, hk.neg_one_pow, hk]
      · have hsf : sigmaDBool b c k = false := Bool.eq_false_iff.mpr hsk
        simp [hsf, hk.neg_one_pow, Nat.not_odd_iff_even.mpr hk]
      · have hsf : sigmaDBool b c k = false := Bool.eq_false_iff.mpr hsk
        simp [hsf, hk.neg_one_pow, hk]
    rw [← hns_sgn] at hn1 hn2
    dsimp [aN, bN]
    rw [mul_comm (R.eval (-(K ^ (2 * (nPair i).2))))]
    cases hs1 : nb (nPair i).1 <;> cases hs2 : nb (nPair i).2
    · exact False.elim (hdiff (hs1.trans hs2.symm))
    · simp only [hs1, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_pos] at hn1
      simp only [hs2, ↓reduceIte, one_mul] at hn2
      exact mul_neg_of_neg_of_pos hn1 hn2
    · simp only [hs1, ↓reduceIte, one_mul] at hn1
      simp only [hs2, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_pos] at hn2
      exact mul_neg_of_pos_of_neg hn1 hn2
    · exact False.elim (hdiff (hs1.trans hs2.symm))
  obtain ⟨avec, ha_real, _, _⟩ :=
    exists_realizes_of_intervals R σ hR_deg hR_lc hR_signs hnr
      aP bP haP_pos habP hP_disj hP_mul
      aN bN hbN_neg habN hN_disj hN_mul
  exact isRealizable_iff.mpr ⟨avec, ha_real⟩

end

end Papers.arxiv_2109_07182
