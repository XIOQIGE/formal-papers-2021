module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08858.StronglyConvexMain

/-!
# Strongly Convex ARCS: Non-Asymptotic Oracle Call Bounds

Formalizes the non-asymptotic gradient query (`GQO`), function query (`FQO`), and linear
optimization (`LO`) call upper bounds for strongly convex `ARCS` across all three epoch regimes
(`Corollary 8`, `main.tex:446-469`) from `arXiv:2109.08858v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_08858.sc_arcsGQOCalls_le_of_le`,
  `Papers.arxiv_2109_08858.sc_arcsGQOCalls_le_of_gt`,
  `Papers.arxiv_2109_08858.sc_arcsFQOCalls_eq`,
  `Papers.arxiv_2109_08858.sc_arcsLOCalls_le_of_le`,
  `Papers.arxiv_2109_08858.sc_arcsLOCalls_le_of_gt_large`,
  `Papers.arxiv_2109_08858.sc_arcsLOCalls_le_of_gt_small`:
  explicit non-asymptotic bounds on gradient, function, and linear-minimization oracle calls
  across the warm-up (`S ≤ s₀`), large-sample (`s₀ < S`, rate `4 / 5`), and small-sample
  (`s₀ < S`, rate `1 / ΓT`) regimes.

## Source correspondence

* `main.tex:446-469` (`Corollary 8`): `sc_arcsGQOCalls_*`, `sc_arcsFQOCalls_eq`,
  `sc_arcsLOCalls_*`.

## Formalization Notes

None in the oracle-call bounds formalized here (the zeroth-order step-size repair `γ_s =
1 / (5 * L * α_s)` used in `Corollary 8` is recorded in `StronglyConvexMain.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory NumericalAnalysis Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

section Helpers

private lemma sum_Icc_four_pow_sub_one_le (m : ℕ) :
    ∑ s ∈ Finset.Icc 1 m, (4 : ℝ) ^ (s - 1) ≤ (4 : ℝ) ^ m / 3 := by
  have heq : ∑ s ∈ Finset.Icc 1 m, (4 : ℝ) ^ (s - 1) = ((4 : ℝ) ^ m - 1) / 3 := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel, pow_succ]; ring
  rw [heq]; linarith

private lemma sum_Icc_two_pow_sub_one_nat (m : ℕ) :
    ∑ s ∈ Finset.Icc 1 m, 2 ^ (s - 1) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel, pow_succ']
    have := Nat.one_le_two_pow (n := m); omega

private lemma sum_Icc_split_epochThreshold {β : Type*} [AddCommMonoid β] (n S : ℕ)
    (hS : epochThreshold n < S) (φ : ℕ → β) :
    ∑ s ∈ Finset.Icc 1 S, φ s =
      ∑ s ∈ Finset.Icc 1 (epochThreshold n), φ s +
        ∑ s ∈ Finset.Icc (epochThreshold n + 1) S, φ s := by
  set s0 := epochThreshold n
  have hsplit : Finset.Icc 1 S = Finset.Icc 1 s0 ∪ Finset.Icc (s0 + 1) S := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 s0) (Finset.Icc (s0 + 1) S) :=
    Finset.disjoint_left.2 fun s h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]

private lemma sum_Icc_pow_ge_one {q : ℝ} (hq : 1 < q) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ j ≤ (q / (q - 1)) * q ^ (m - 1) := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hid : (q - 1) * ∑ j ∈ Finset.range m, q ^ j = q ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.range_zero, Finset.sum_empty]; positivity
  · have hqm : q ^ m = q * q ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hle : (q - 1) * ∑ j ∈ Finset.range m, q ^ j ≤ q * q ^ (m - 1) := by linarith
    exact ((le_div_iff₀' hq1).2 hle).trans_eq (by ring)

private lemma sum_Icc_five_fourths_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (5 / 4 : ℝ) ^ j ≤ 5 * (5 / 4 : ℝ) ^ (m - 1) := by
  refine (sum_Icc_pow_ge_one (by norm_num : (1 : ℝ) < 5 / 4) m).trans_eq ?_; ring

end Helpers

section OracleCalls

/-- Non-asymptotic gradient query oracle complexity for `S ≤ epochThreshold n`:
`arcsGQOCalls (scArcsT n) n S ≤ (S + 4) * n`. -/
theorem sc_arcsGQOCalls_le_of_le {n S : ℕ} (hn : 0 < n) (hS : S ≤ epochThreshold n) :
    arcsGQOCalls (scArcsT n) n S ≤ (S + 4) * n := by
  rw [arcsGQOCalls_def]
  have hcongr : ∑ s ∈ Finset.Icc 1 S, (n + 2 * scArcsT n s) =
      ∑ s ∈ Finset.Icc 1 S, (n + 2 * 2 ^ (s - 1)) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [scArcsT_of_le ((Finset.mem_Icc.1 hs).2.trans hS)]
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    smul_eq_mul, ← Finset.mul_sum, sum_Icc_two_pow_sub_one_nat]
  have h2n := (Nat.pow_le_pow_right (by norm_num) hS).trans (two_pow_epochThreshold_le_two_mul hn)
  have hsub : 2 * (2 ^ S - 1) ≤ 2 * 2 ^ S := by omega
  nlinarith

/-- Non-asymptotic gradient query oracle complexity for `epochThreshold n < S`:
`arcsGQOCalls (scArcsT n) n S ≤ (epochThreshold n + 4) * n + 3 * (S - epochThreshold n) * n`. -/
theorem sc_arcsGQOCalls_le_of_gt {n S : ℕ} (hn : 0 < n) (hS : epochThreshold n < S) :
    arcsGQOCalls (scArcsT n) n S ≤
      (epochThreshold n + 4) * n + 3 * (S - epochThreshold n) * n := by
  set s0 := epochThreshold n
  have h1 : ∑ s ∈ Finset.Icc 1 s0, (n + 2 * scArcsT n s) ≤ (s0 + 4) * n := by
    simpa only [arcsGQOCalls_def] using sc_arcsGQOCalls_le_of_le hn le_rfl
  have h2 : ∑ s ∈ Finset.Icc (s0 + 1) S, (n + 2 * scArcsT n s) ≤ 3 * (S - s0) * n := by
    calc ∑ s ∈ Finset.Icc (s0 + 1) S, (n + 2 * scArcsT n s)
        ≤ ∑ _s ∈ Finset.Icc (s0 + 1) S, (3 * n) := Finset.sum_le_sum fun s hs ↦ by
            have := scArcsT_le_of_gt (s := s) hn
              (by dsimp only [s0] at hs; have := (Finset.mem_Icc.1 hs).1; omega)
            omega
      _ = 3 * (S - s0) * n := by
            rw [Finset.sum_const, Nat.card_Icc,
              show S + 1 - (s0 + 1) = S - s0 by omega, smul_eq_mul]; ring
  rw [arcsGQOCalls_def, sum_Icc_split_epochThreshold n S hS]
  exact Nat.add_le_add h1 h2

/-- Function query oracle complexity `arcsFQOCalls (scArcsT n) n d S = 2 * d * arcsGQOCalls`. -/
theorem sc_arcsFQOCalls_eq (n d S : ℕ) :
    arcsFQOCalls (scArcsT n) n d S = 2 * d * arcsGQOCalls (scArcsT n) n S :=
  arcsFQOCalls_def (scArcsT n) n d S

private lemma sc_arcsLOCalls_row_le {n s : ℕ} {τ D ηs : ℝ} (hτ : 0 ≤ τ)
    (hη_pos : 0 < ηs) (sched : ArcsSchedule) (hT : sched.T = scArcsT n)
    (hγ_nn : 0 ≤ sched.γ s) (hγτ : sched.γ s * τ ≤ 1) (hη : ∀ t, sched.η s t = ηs)
    {B : ℝ} (hB : 12 * D ^ 2 / ηs ≤ B) :
    ∑ t ∈ Finset.Icc 1 (sched.T s),
        ((condGStepsBound (sched.γ s) τ D (sched.η s t) + 1 : ℕ) : ℝ) ≤
      (scArcsT n s : ℝ) * B + 4 * (scArcsT n s : ℝ) := by
  have hterm : ∀ t ∈ Finset.Icc 1 (sched.T s),
      ((condGStepsBound (sched.γ s) τ D (sched.η s t) + 1 : ℕ) : ℝ) ≤ B + 4 := fun t _ ↦ by
    rw [condGStepsBound_def, hη t, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have h6 : 6 * (1 + sched.γ s * τ) * D ^ 2 / ηs ≤ 12 * D ^ 2 / ηs := by
      refine div_le_div_of_nonneg_right ?_ hη_pos.le
      exact mul_le_mul_of_nonneg_right (by linarith : 6 * (1 + sched.γ s * τ) ≤ 12) (sq_nonneg D)
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 6 * (1 + sched.γ s * τ) * D ^ 2 / ηs by
      have : 0 ≤ 1 + sched.γ s * τ := by positivity
      positivity)
    linarith
  calc ∑ t ∈ Finset.Icc 1 (sched.T s),
        ((condGStepsBound (sched.γ s) τ D (sched.η s t) + 1 : ℕ) : ℝ)
      ≤ ∑ _t ∈ Finset.Icc 1 (sched.T s), (B + 4) := Finset.sum_le_sum hterm
    _ = (scArcsT n s : ℝ) * (B + 4) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hT]
    _ = (scArcsT n s : ℝ) * B + 4 * (scArcsT n s : ℝ) := by ring

private lemma sc_arcsLOCalls_warmup_le {n S : ℕ} {L τ D D0 : ℝ} (hL : 0 < L) (hτ : 0 ≤ τ)
    (hD0 : 0 < D0) (sched : ArcsSchedule) (hT : sched.T = scArcsT n)
    (hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1)
    (hη : ∀ s ≤ epochThreshold n, ∀ t, sched.η s t = D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L))
    (hS : S ≤ epochThreshold n) :
    (arcsLOCalls sched τ D S : ℝ) ≤
      4 * (L * D ^ 2 / D0) * (S : ℝ) * (4 : ℝ) ^ S + 4 * (2 : ℝ) ^ S := by
  rw [arcsLOCalls_def, Nat.cast_sum]; simp_rw [Nat.cast_sum]
  have h1 : ∑ s ∈ Finset.Icc 1 S, ∑ t ∈ Finset.Icc 1 (sched.T s),
        ((condGStepsBound (sched.γ s) τ D (sched.η s t) + 1 : ℕ) : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 S, ((12 * L * D ^ 2 / D0) * (s : ℝ) * ((2 : ℝ) ^ (s - 1)) ^ 2 +
        4 * (2 : ℝ) ^ (s - 1)) := Finset.sum_le_sum fun s hs ↦ by
    have hm := Finset.mem_Icc.1 hs
    have hs_posR : (0 : ℝ) < s := Nat.cast_pos.2 hm.1
    have hTs_eq : (scArcsT n s : ℝ) = (2 : ℝ) ^ (s - 1) := by
      rw [scArcsT_of_le (hm.2.trans hS)]; push_cast; rfl
    have hTs_posR : (0 : ℝ) < scArcsT n s := by rw [hTs_eq]; positivity
    have hdiv : 12 * D ^ 2 / (D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L)) =
        (12 * L * D ^ 2 / D0) * (s : ℝ) * (scArcsT n s : ℝ) := by
      field_simp [hD0.ne', hs_posR.ne', hTs_posR.ne', hL.ne']
    have hrow := sc_arcsLOCalls_row_le (s := s) hτ
      (show 0 < D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L) by positivity) sched hT
      (hγτ s).1 (hγτ s).2 (hη s (hm.2.trans hS)) hdiv.le
    rw [hTs_eq] at hrow
    exact hrow.trans_eq (by ring)
  have h4 : ∑ s ∈ Finset.Icc 1 S, (s : ℝ) * ((2 : ℝ) ^ (s - 1)) ^ 2 ≤
      (S : ℝ) * ((4 : ℝ) ^ S / 3) := by
    calc ∑ s ∈ Finset.Icc 1 S, (s : ℝ) * ((2 : ℝ) ^ (s - 1)) ^ 2
        = ∑ s ∈ Finset.Icc 1 S, (s : ℝ) * (4 : ℝ) ^ (s - 1) :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [← pow_mul, mul_comm (s - 1) 2, pow_mul]; norm_num
      _ ≤ ∑ s ∈ Finset.Icc 1 S, (S : ℝ) * (4 : ℝ) ^ (s - 1) := Finset.sum_le_sum fun s hs ↦
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_Icc.1 hs).2) (by positivity)
      _ = (S : ℝ) * ∑ s ∈ Finset.Icc 1 S, (4 : ℝ) ^ (s - 1) := (Finset.mul_sum ..).symm
      _ ≤ (S : ℝ) * ((4 : ℝ) ^ S / 3) :=
            mul_le_mul_of_nonneg_left (sum_Icc_four_pow_sub_one_le S) (Nat.cast_nonneg S)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 : (4 : ℝ) * ∑ s ∈ Finset.Icc 1 S, (2 : ℝ) ^ (s - 1) ≤ 4 * (2 : ℝ) ^ S := by
    have heq : ∀ m : ℕ, ∑ s ∈ Finset.Icc 1 m, (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ m - 1 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel, pow_succ]; ring
    rw [heq S]; linarith
  have hA : ∑ s ∈ Finset.Icc 1 S, (12 * L * D ^ 2 / D0) * (s : ℝ) * ((2 : ℝ) ^ (s - 1)) ^ 2 =
      (12 * L * D ^ 2 / D0) * ∑ s ∈ Finset.Icc 1 S, (s : ℝ) * ((2 : ℝ) ^ (s - 1)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hA] at h1
  have h3 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 12 * L * D ^ 2 / D0)
  linarith [show (12 * L * D ^ 2 / D0) * ((S : ℝ) * ((4 : ℝ) ^ S / 3)) =
    4 * (L * D ^ 2 / D0) * (S : ℝ) * (4 : ℝ) ^ S by ring]

/-- Non-asymptotic linear optimization oracle complexity for `S ≤ epochThreshold n` (`0 < D0`):
`arcsLOCalls sched τ D S ≤ 4 * (L * D^2 / D0) * S * 4^S + 4 * 2^S`. -/
theorem sc_arcsLOCalls_le_of_le {n S : ℕ} {L τ D D0 : ℝ} (hL : 0 < L) (hτ : 0 ≤ τ)
    (hD0 : 0 < D0) (sched : ArcsSchedule) (hT : sched.T = scArcsT n)
    (hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1)
    (hη : ∀ s ≤ epochThreshold n, ∀ t, sched.η s t = D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L))
    (hS : S ≤ epochThreshold n) :
    (arcsLOCalls sched τ D S : ℝ) ≤
      4 * (L * D ^ 2 / D0) * (S : ℝ) * (4 : ℝ) ^ S + 4 * (2 : ℝ) ^ S :=
  sc_arcsLOCalls_warmup_le hL hτ hD0 sched hT hγτ hη hS

private lemma sc_arcsLOCalls_warmup_sq_le {n : ℕ} (hn : 0 < n) {L τ D D0 : ℝ} (hL : 0 < L)
    (hτ : 0 ≤ τ) (hD0 : 0 < D0) (sched : ArcsSchedule) (hT : sched.T = scArcsT n)
    (hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1)
    (hη : ∀ s ≤ epochThreshold n, ∀ t, sched.η s t = D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L)) :
    ∑ s ∈ Finset.Icc 1 (epochThreshold n), ∑ t ∈ Finset.Icc 1 (sched.T s),
        ((condGStepsBound (sched.γ s) τ D (sched.η s t) + 1 : ℕ) : ℝ) ≤
      (16 * (L * D ^ 2 / D0) * (epochThreshold n : ℝ) ^ 2 + 8) * (n : ℝ) ^ 2 := by
  set s0 := epochThreshold n
  have hs0_1 : (1 : ℝ) ≤ s0 := by exact_mod_cast epochThreshold_pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle := sc_arcsLOCalls_warmup_le (D := D) (S := s0) hL hτ hD0 sched hT hγτ hη le_rfl
  rw [arcsLOCalls_def, Nat.cast_sum] at hle; simp_rw [Nat.cast_sum] at hle
  have h2n : (2 : ℝ) ^ s0 ≤ 2 * (n : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ).2 (two_pow_epochThreshold_le_two_mul hn))
  have h4n : (4 : ℝ) ^ s0 ≤ 4 * (n : ℝ) ^ 2 := by
    calc (4 : ℝ) ^ s0 = ((2 : ℝ) ^ s0) ^ 2 := by rw [← pow_mul, mul_comm s0 2, pow_mul]; norm_num
      _ ≤ (2 * (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2n 2
      _ = 4 * (n : ℝ) ^ 2 := by ring
  have hs0_sq : (s0 : ℝ) ≤ (s0 : ℝ) ^ 2 := by nlinarith
  have hs4 : (s0 : ℝ) * (4 : ℝ) ^ s0 ≤ (s0 : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2) :=
    mul_le_mul hs0_sq h4n (by positivity) (by positivity)
  have ht1 : 4 * (L * D ^ 2 / D0) * (s0 : ℝ) * (4 : ℝ) ^ s0 ≤
      16 * (L * D ^ 2 / D0) * (s0 : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    calc 4 * (L * D ^ 2 / D0) * (s0 : ℝ) * (4 : ℝ) ^ s0
        = 4 * (L * D ^ 2 / D0) * ((s0 : ℝ) * (4 : ℝ) ^ s0) := by ring
      _ ≤ 4 * (L * D ^ 2 / D0) * ((s0 : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hs4 (by positivity)
      _ = 16 * (L * D ^ 2 / D0) * (s0 : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
  have h2n2 : (2 : ℝ) ^ s0 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  linarith

private lemma sc_arcsLOCalls_post_geom_le {n S : ℕ} (hn : 0 < n) {L τ D D0 q : ℝ} (hL : 0 < L)
    (hτ : 0 ≤ τ) (hD0 : 0 < D0) (hq : 1 < q) (sched : ArcsSchedule)
    (hT : sched.T = scArcsT n) (hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1)
    (hη_post : ∀ s, epochThreshold n < s → ∀ t,
      sched.η s t = (1 / q) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L))
    (hS : epochThreshold n < S) :
    ∑ s ∈ Finset.Icc (epochThreshold n + 1) S, ∑ t ∈ Finset.Icc 1 (sched.T s),
        ((condGStepsBound (sched.γ s) τ D (sched.η s t) + 1 : ℕ) : ℝ) ≤
      (12 * L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2 * (∑ j ∈ Finset.range (S - epochThreshold n),
        q ^ j) + 4 * ((S - epochThreshold n : ℕ) : ℝ) * (n : ℝ) := by
  set s0 := epochThreshold n
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hterm : ∀ s ∈ Finset.Icc (s0 + 1) S, ∑ t ∈ Finset.Icc 1 (sched.T s),
        ((condGStepsBound (sched.γ s) τ D (sched.η s t) + 1 : ℕ) : ℝ) ≤
      (12 * L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2 * q ^ (s - s0 - 1) + 4 * (n : ℝ) := by
    intro s hs
    have hm := Finset.mem_Icc.1 hs
    have hs_gt : s0 < s := by omega
    have hs_pos : (s : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega)).ne'
    have hdiv : 12 * D ^ 2 / ((1 / q) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ) * L)) =
        (12 * L * D ^ 2 / D0) * (s : ℝ) * (n : ℝ) * q ^ (s - s0 - 1) := by
      rw [one_div, inv_pow, div_div_eq_mul_div, div_mul_eq_mul_div,
        show (q ^ (s - s0 - 1))⁻¹ * D0 = D0 / q ^ (s - s0 - 1) by rw [inv_mul_eq_div]]
      field_simp [hD0.ne', hs_pos, hn_pos.ne', hL.ne', hq_pos.ne']
    have hη_pos : 0 < (1 / q) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ) * L) := by
      have hs_posR : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
      positivity
    have hrow := sc_arcsLOCalls_row_le (s := s) hτ hη_pos sched hT (hγτ s).1 (hγτ s).2
      (hη_post s hs_gt) hdiv.le
    have hTn : (scArcsT n s : ℝ) ≤ n := by exact_mod_cast scArcsT_le_of_gt hn hs_gt
    have hsS : (s : ℝ) ≤ S := Nat.cast_le.2 hm.2
    have hmul1 : (scArcsT n s : ℝ) * ((12 * L * D ^ 2 / D0) * (s : ℝ) * (n : ℝ) *
        q ^ (s - s0 - 1)) ≤ (12 * L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2 * q ^ (s - s0 - 1) := by
      have hprod := mul_le_mul hTn hsS (by positivity) hn_pos.le
      have hm2 := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ q ^ (s - s0 - 1))
      have hm3 := mul_le_mul_of_nonneg_left hm2
        (by positivity : 0 ≤ (12 * L * D ^ 2 / D0) * (n : ℝ))
      linarith [show (12 * L * D ^ 2 / D0) * (n : ℝ) * ((scArcsT n s : ℝ) * (s : ℝ) *
          q ^ (s - s0 - 1)) = (scArcsT n s : ℝ) * ((12 * L * D ^ 2 / D0) * (s : ℝ) * (n : ℝ) *
          q ^ (s - s0 - 1)) by ring,
        show (12 * L * D ^ 2 / D0) * (n : ℝ) * ((n : ℝ) * (S : ℝ) * q ^ (s - s0 - 1)) =
          (12 * L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2 * q ^ (s - s0 - 1) by ring]
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hreindex : ∑ s ∈ Finset.Icc (s0 + 1) S, q ^ (s - s0 - 1) =
      ∑ j ∈ Finset.range (S - s0), q ^ j := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hS.le
    rw [show s0 + m - s0 = m by omega]
    clear hS hterm hsum
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show s0 + (m + 1) = (s0 + m) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_range_succ, ih, show s0 + m + 1 - s0 - 1 = m by omega]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hreindex, Finset.sum_const, Nat.card_Icc,
    show S + 1 - (s0 + 1) = S - s0 by omega, nsmul_eq_mul] at hsum
  exact hsum.trans_eq (by ring)

private lemma sc_arcsLOCalls_post_combine {n S : ℕ} (hn : 0 < n) {L τ D D0 q G : ℝ} (hL : 0 < L)
    (hτ : 0 ≤ τ) (hD0 : 0 < D0) (hq : 1 < q) (sched : ArcsSchedule)
    (hT : sched.T = scArcsT n) (hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1)
    (hη_le : ∀ s ≤ epochThreshold n, ∀ t, sched.η s t = D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L))
    (hη_gt : ∀ s, epochThreshold n < s → ∀ t,
      sched.η s t = (1 / q) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L))
    (hS : epochThreshold n < S) (hG : ∑ j ∈ Finset.range (S - epochThreshold n), q ^ j ≤ G) :
    (arcsLOCalls sched τ D S : ℝ) ≤
      (16 * (L * D ^ 2 / D0) * (epochThreshold n : ℝ) ^ 2 + 8) * (n : ℝ) ^ 2 +
        (12 * L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2 * G +
        4 * ((S - epochThreshold n : ℕ) : ℝ) * (n : ℝ) := by
  have hp1 := sc_arcsLOCalls_warmup_sq_le (D := D) hn hL hτ hD0 sched hT hγτ hη_le
  have hp2 := sc_arcsLOCalls_post_geom_le (D := D) hn hL hτ hD0 hq sched hT hγτ hη_gt hS
  have hgeom := mul_le_mul_of_nonneg_left hG
    (by positivity : 0 ≤ (12 * L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2)
  rw [arcsLOCalls_def, sum_Icc_split_epochThreshold n S hS, Nat.cast_add, Nat.cast_sum,
    Nat.cast_sum]
  simp_rw [Nat.cast_sum]
  linarith

/-- Non-asymptotic linear optimization oracle complexity for `epochThreshold n < S` (`0 < D0`)
in the large-`n` regime `(4 / 5) ^ (s - s0 - 1)` geometric tolerance decay. -/
theorem sc_arcsLOCalls_le_of_gt_large {n S : ℕ} (hn : 0 < n) {L τ D D0 : ℝ} (hL : 0 < L)
    (hτ : 0 ≤ τ) (hD0 : 0 < D0) (sched : ArcsSchedule) (hT : sched.T = scArcsT n)
    (hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1)
    (hη_le : ∀ s ≤ epochThreshold n, ∀ t, sched.η s t = D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L))
    (hη_gt : ∀ s, epochThreshold n < s → ∀ t,
      sched.η s t = (4 / 5 : ℝ) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L))
    (hS : epochThreshold n < S) :
    (arcsLOCalls sched τ D S : ℝ) ≤
      (16 * (L * D ^ 2 / D0) * (epochThreshold n : ℝ) ^ 2 + 8) * (n : ℝ) ^ 2 +
        60 * (L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2 * (5 / 4 : ℝ) ^ (S - epochThreshold n - 1) +
        4 * ((S - epochThreshold n : ℕ) : ℝ) * (n : ℝ) := by
  have hη_gt' : ∀ s, epochThreshold n < s → ∀ t,
      sched.η s t = (1 / (5 / 4 : ℝ)) ^ (s - epochThreshold n - 1) * D0 /
        ((s : ℝ) * (n : ℝ) * L) := fun s hs t ↦ by
    rw [hη_gt s hs t, show (1 / (5 / 4 : ℝ) : ℝ) = 4 / 5 by norm_num]
  refine (sc_arcsLOCalls_post_combine hn hL hτ hD0 (by norm_num : (1 : ℝ) < 5 / 4) sched hT
    hγτ hη_le hη_gt' hS (sum_Icc_five_fourths_le (S - epochThreshold n))).trans_eq ?_; ring

/-- Non-asymptotic linear optimization oracle complexity for `epochThreshold n < S` (`0 < D0`)
in the small-`n` regime `(1 / ΓT) ^ (s - s0 - 1)` geometric tolerance decay (`1 < ΓT`). -/
theorem sc_arcsLOCalls_le_of_gt_small {n S : ℕ} (hn : 0 < n) {L τ D D0 ΓT : ℝ} (hL : 0 < L)
    (hτ : 0 ≤ τ) (hD0 : 0 < D0) (hΓ : 1 < ΓT) (sched : ArcsSchedule)
    (hT : sched.T = scArcsT n) (hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1)
    (hη_le : ∀ s ≤ epochThreshold n, ∀ t, sched.η s t = D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L))
    (hη_gt : ∀ s, epochThreshold n < s → ∀ t,
      sched.η s t = (1 / ΓT) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L))
    (hS : epochThreshold n < S) :
    (arcsLOCalls sched τ D S : ℝ) ≤
      (16 * (L * D ^ 2 / D0) * (epochThreshold n : ℝ) ^ 2 + 8) * (n : ℝ) ^ 2 +
        12 * (L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2 * (ΓT / (ΓT - 1)) *
          ΓT ^ (S - epochThreshold n - 1) +
        4 * ((S - epochThreshold n : ℕ) : ℝ) * (n : ℝ) :=
  (sc_arcsLOCalls_post_combine hn hL hτ hD0 hΓ sched hT hγτ hη_le hη_gt hS
    (sum_Icc_pow_ge_one hΓ (S - epochThreshold n))).trans_eq (by ring)

end OracleCalls

end Papers.arxiv_2109_08858
