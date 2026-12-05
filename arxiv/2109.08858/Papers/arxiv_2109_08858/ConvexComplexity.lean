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

public import Papers.arxiv_2109_08858.ConvexConvergence

/-!
# Convex ARCS: Non-Asymptotic Oracle Complexity

Formalizes the first-order and zeroth-order oracle complexity bounds (`Corollary 6`,
``) for convex `ARCS` from `arXiv:2109.08858v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_08858.cvx_arcsGQOCalls_le_of_le`,
  `Papers.arxiv_2109_08858.cvx_arcsGQOCalls_le_of_gt`,
  `Papers.arxiv_2109_08858.cvx_arcsFQOCalls_eq`,
  `Papers.arxiv_2109_08858.cvx_arcsLOCalls_le_of_le`,
  `Papers.arxiv_2109_08858.cvx_arcsLOCalls_le_of_gt`:
  explicit non-asymptotic bounds on gradient, function, and linear-minimization oracle calls.
* `Papers.arxiv_2109_08858.arcs_coro1_fo`, `Papers.arxiv_2109_08858.arcs_coro1_zo`:
  full first-order and zeroth-order oracle complexity corollaries (`Corollary 6`, ``).

## Source correspondence

* `main.tex:379-396` (`Corollary 6`, ``): `cvx_arcsGQOCalls_*`,
  `cvx_arcsFQOCalls_eq`, `cvx_arcsLOCalls_*`, `arcs_coro1_fo`, `arcs_coro1_zo`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory NumericalAnalysis Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

/-! ### Oracle Complexities (`Corollary 6`, ``) -/

section Corollary3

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

private lemma sq_le_two_mul_two_pow (m : ℕ) : m ^ 2 ≤ 2 * 2 ^ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases le_or_gt m 3 with hle | hgt
    · interval_cases m <;> norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
      rw [add_comm 1 k]; have hk : 3 ≤ k := by omega
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        _ ≤ 2 * (2 * 2 ^ k) := Nat.mul_le_mul_left 2 (ih k (by omega))
        _ = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have hexp := Real.sum_le_exp_of_nonneg zero_le_one 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
  norm_num at hexp
  simpa [Real.log_exp] using Real.log_lt_log (by norm_num) (by linarith : (2 : ℝ) < Real.exp 1)

private lemma two_lt_three_mul_log_two : 2 < 3 * Real.log 2 := by
  have hexp1 := Real.exp_bound' zero_le_one le_rfl (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp1
  norm_num at hexp1
  have h2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hlog := Real.log_lt_log (Real.exp_pos 2) h2
  rw [Real.log_exp, Real.log_pow] at hlog; simpa using hlog

private lemma log_le_half_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have hmul : Real.log x = Real.log 2 + Real.log (x / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num)]
  linarith [log_two_lt_one, Real.log_le_sub_one_of_pos (by positivity : 0 < x / 2)]

private lemma epochThreshold_le_log {n : ℕ} (hn : 0 < n) :
    (epochThreshold n : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have := (le_div_iff₀ (Real.log_pos one_lt_two)).2 hlog
  rw [epochThreshold_def]; push_cast; linarith

/-- Non-asymptotic gradient query oracle complexity for `S ≤ epochThreshold n`:
`arcsGQOCalls (cvxArcsT n) n S ≤ (S + 4) * n`. -/
theorem cvx_arcsGQOCalls_le_of_le {n S : ℕ} (hn : 0 < n) (hS : S ≤ epochThreshold n) :
    arcsGQOCalls (cvxArcsT n) n S ≤ (S + 4) * n := by
  rw [arcsGQOCalls_def]
  have hcongr : ∑ s ∈ Finset.Icc 1 S, (n + 2 * cvxArcsT n s) =
      ∑ s ∈ Finset.Icc 1 S, (n + 2 * 2 ^ (s - 1)) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [cvxArcsT_of_le ((Finset.mem_Icc.1 hs).2.trans hS)]
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    smul_eq_mul, ← Finset.mul_sum, sum_Icc_two_pow_sub_one_nat]
  have h2n := (Nat.pow_le_pow_right (by norm_num) hS).trans (two_pow_epochThreshold_le_two_mul hn)
  have hsub : 2 * (2 ^ S - 1) ≤ 2 * 2 ^ S := by omega
  nlinarith

/-- Non-asymptotic gradient query oracle complexity for `epochThreshold n < S`:
`arcsGQOCalls (cvxArcsT n) n S ≤ (epochThreshold n + 4) * n + 3 * (S - epochThreshold n) * n`. -/
theorem cvx_arcsGQOCalls_le_of_gt {n S : ℕ} (hn : 0 < n) (hS : epochThreshold n < S) :
    arcsGQOCalls (cvxArcsT n) n S ≤
      (epochThreshold n + 4) * n + 3 * (S - epochThreshold n) * n := by
  set s0 := epochThreshold n
  have hsplit : Finset.Icc 1 S = Finset.Icc 1 s0 ∪ Finset.Icc (s0 + 1) S := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 s0) (Finset.Icc (s0 + 1) S) :=
    Finset.disjoint_left.2 fun s h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have h1 : ∑ s ∈ Finset.Icc 1 s0, (n + 2 * cvxArcsT n s) ≤ (s0 + 4) * n := by
    simpa only [arcsGQOCalls_def] using cvx_arcsGQOCalls_le_of_le hn le_rfl
  have h2 : ∑ s ∈ Finset.Icc (s0 + 1) S, (n + 2 * cvxArcsT n s) ≤ 3 * (S - s0) * n := by
    calc ∑ s ∈ Finset.Icc (s0 + 1) S, (n + 2 * cvxArcsT n s)
        ≤ ∑ _s ∈ Finset.Icc (s0 + 1) S, (3 * n) := Finset.sum_le_sum fun s hs ↦ by
            have := cvxArcsT_le_of_gt (s := s) hn
              (by dsimp only [s0] at hs; have := (Finset.mem_Icc.1 hs).1; omega)
            omega
      _ = 3 * (S - s0) * n := by
            rw [Finset.sum_const, Nat.card_Icc,
              show S + 1 - (s0 + 1) = S - s0 by omega, smul_eq_mul]
            ring
  rw [arcsGQOCalls_def, hsplit, Finset.sum_union hdisj]; exact Nat.add_le_add h1 h2

/-- Function query oracle complexity `arcsFQOCalls (cvxArcsT n) n d S = 2 * d * arcsGQOCalls`. -/
theorem cvx_arcsFQOCalls_eq (n d S : ℕ) :
    arcsFQOCalls (cvxArcsT n) n d S = 2 * d * arcsGQOCalls (cvxArcsT n) n S :=
  arcsFQOCalls_def (cvxArcsT n) n d S

private lemma cvx_arcsLOCalls_row_le {n : ℕ} {L D D0 : ℝ} (hL : 0 < L) (hD0 : 0 < D0)
    (sched : ArcsSchedule) (hT : sched.T = cvxArcsT n) (hη : sched.η = cvxEta n D0 L)
    {s : ℕ} (hs : 1 ≤ s) :
    ∑ t ∈ Finset.Icc 1 (sched.T s),
        ((condGStepsBound (sched.γ s) 0 D (sched.η s t) + 1 : ℕ) : ℝ) ≤
      (6 * L * D ^ 2 / D0) * (s : ℝ) * (cvxArcsT n s : ℝ) ^ 2 + 4 * (cvxArcsT n s : ℝ) := by
  have hs_pos : (s : ℝ) ≠ 0 := (Nat.cast_pos.2 hs).ne'
  have hT_pos : (cvxArcsT n s : ℝ) ≠ 0 := (Nat.cast_pos.2 (cvxArcsT_pos n s)).ne'
  have hterm : ∀ t ∈ Finset.Icc 1 (sched.T s),
      ((condGStepsBound (sched.γ s) 0 D (sched.η s t) + 1 : ℕ) : ℝ) ≤
        (6 * L * D ^ 2 / D0) * (s : ℝ) * (cvxArcsT n s : ℝ) + 4 := fun t _ ↦ by
    rw [condGStepsBound_def, hη, cvxEta_def]
    have heq : 6 * (1 + sched.γ s * 0) * D ^ 2 / (D0 / ((s : ℝ) * (cvxArcsT n s : ℝ) * L)) =
        (6 * L * D ^ 2 / D0) * (s : ℝ) * (cvxArcsT n s : ℝ) := by
      field_simp [hD0.ne', hs_pos, hT_pos, hL.ne']; ring
    rw [heq, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (by positivity :
      0 ≤ (6 * L * D ^ 2 / D0) * (s : ℝ) * (cvxArcsT n s : ℝ))]
  calc ∑ t ∈ Finset.Icc 1 (sched.T s),
        ((condGStepsBound (sched.γ s) 0 D (sched.η s t) + 1 : ℕ) : ℝ)
      ≤ ∑ _t ∈ Finset.Icc 1 (sched.T s),
          ((6 * L * D ^ 2 / D0) * (s : ℝ) * (cvxArcsT n s : ℝ) + 4) := Finset.sum_le_sum hterm
    _ = (cvxArcsT n s : ℝ) * ((6 * L * D ^ 2 / D0) * (s : ℝ) * (cvxArcsT n s : ℝ) + 4) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hT]
    _ = (6 * L * D ^ 2 / D0) * (s : ℝ) * (cvxArcsT n s : ℝ) ^ 2 + 4 * (cvxArcsT n s : ℝ) := by ring

/-- Non-asymptotic linear optimization oracle complexity for `S ≤ epochThreshold n` (`0 < D0`):
`arcsLOCalls sched 0 D S ≤ 2 * (L * D^2 / D0) * S * 4^S + 4 * 2^S`. -/
theorem cvx_arcsLOCalls_le_of_le {n S : ℕ} {L D D0 : ℝ} (hL : 0 < L) (hD0 : 0 < D0)
    (sched : ArcsSchedule) (hT : sched.T = cvxArcsT n) (hη : sched.η = cvxEta n D0 L)
    (hS : S ≤ epochThreshold n) :
    (arcsLOCalls sched 0 D S : ℝ) ≤
      2 * (L * D ^ 2 / D0) * (S : ℝ) * (4 : ℝ) ^ S + 4 * (2 : ℝ) ^ S := by
  rw [arcsLOCalls_def, Nat.cast_sum]; simp_rw [Nat.cast_sum]
  have h1 : ∑ s ∈ Finset.Icc 1 S, ∑ t ∈ Finset.Icc 1 (sched.T s),
        ((condGStepsBound (sched.γ s) 0 D (sched.η s t) + 1 : ℕ) : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 S, ((6 * L * D ^ 2 / D0) * (s : ℝ) * ((2 : ℝ) ^ (s - 1)) ^ 2 +
        4 * (2 : ℝ) ^ (s - 1)) := Finset.sum_le_sum fun s hs ↦ by
    have hm := Finset.mem_Icc.1 hs
    have hrow := cvx_arcsLOCalls_row_le (D := D) hL hD0 sched hT hη hm.1
    rwa [cvxArcsT_of_le (hm.2.trans hS), Nat.cast_pow, Nat.cast_ofNat] at hrow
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
  have hA : ∑ s ∈ Finset.Icc 1 S, (6 * L * D ^ 2 / D0) * (s : ℝ) * ((2 : ℝ) ^ (s - 1)) ^ 2 =
      (6 * L * D ^ 2 / D0) * ∑ s ∈ Finset.Icc 1 S, (s : ℝ) * ((2 : ℝ) ^ (s - 1)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hA] at h1
  have h3 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 6 * L * D ^ 2 / D0)
  linarith [show (6 * L * D ^ 2 / D0) * ((S : ℝ) * ((4 : ℝ) ^ S / 3)) =
    2 * (L * D ^ 2 / D0) * (S : ℝ) * (4 : ℝ) ^ S by ring]

/-- Non-asymptotic linear optimization oracle complexity for `epochThreshold n < S` (`0 < D0`):
`arcsLOCalls sched 0 D S ≤ (11 * (L * D^2 / D0) * s0^2 + 10) * n^2 +`
`(9 * (L * D^2 / D0) + 2) * n^2 * (S - s0)^2`. -/
theorem cvx_arcsLOCalls_le_of_gt {n S : ℕ} {L D D0 : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hD0 : 0 < D0) (sched : ArcsSchedule) (hT : sched.T = cvxArcsT n)
    (hη : sched.η = cvxEta n D0 L) (hS : epochThreshold n < S) :
    (arcsLOCalls sched 0 D S : ℝ) ≤
      (11 * (L * D ^ 2 / D0) * (epochThreshold n : ℝ) ^ 2 + 10) * (n : ℝ) ^ 2 +
        (9 * (L * D ^ 2 / D0) + 2) * (n : ℝ) ^ 2 * ((S - epochThreshold n : ℕ) : ℝ) ^ 2 := by
  set s0 := epochThreshold n; set m : ℝ := ((S - s0 : ℕ) : ℝ); set M : ℝ := L * D ^ 2 / D0
  have hM : 0 ≤ M := by positivity
  have hs0_1 : (1 : ℝ) ≤ s0 := by exact_mod_cast epochThreshold_pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsplit : Finset.Icc 1 S = Finset.Icc 1 s0 ∪ Finset.Icc (s0 + 1) S := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 s0) (Finset.Icc (s0 + 1) S) :=
    Finset.disjoint_left.2 fun s h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hp1 : ∑ s ∈ Finset.Icc 1 s0, ∑ t ∈ Finset.Icc 1 (sched.T s),
        ((condGStepsBound (sched.γ s) 0 D (sched.η s t) + 1 : ℕ) : ℝ) ≤
      8 * M * (s0 : ℝ) ^ 2 * (n : ℝ) ^ 2 + 8 * (n : ℝ) ^ 2 := by
    have hle := cvx_arcsLOCalls_le_of_le (D := D) (S := s0) hL hD0 sched hT hη le_rfl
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
    have ht1 : 2 * M * (s0 : ℝ) * (4 : ℝ) ^ s0 ≤ 8 * M * (s0 : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hs4 (by positivity : 0 ≤ 2 * M)).trans_eq' (by ring) |>.trans_eq
        (by ring)
    have h2n2 : (2 : ℝ) ^ s0 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    dsimp only [M] at hle ht1 ⊢; linarith
  have hp2 : ∑ s ∈ Finset.Icc (s0 + 1) S, ∑ t ∈ Finset.Icc 1 (sched.T s),
        ((condGStepsBound (sched.γ s) 0 D (sched.η s t) + 1 : ℕ) : ℝ) ≤
      (3 * M * (s0 : ℝ) ^ 2 + 2) * (n : ℝ) ^ 2 + (9 * M + 2) * (n : ℝ) ^ 2 * m ^ 2 := by
    have hsum : ∑ s ∈ Finset.Icc (s0 + 1) S, ∑ t ∈ Finset.Icc 1 (sched.T s),
          ((condGStepsBound (sched.γ s) 0 D (sched.η s t) + 1 : ℕ) : ℝ) ≤
        ∑ _s ∈ Finset.Icc (s0 + 1) S, (6 * M * ((s0 : ℝ) + m) * (n : ℝ) ^ 2 + 4 * (n : ℝ)) :=
      Finset.sum_le_sum fun s hs ↦ by
        have hm := Finset.mem_Icc.1 hs
        have hgt : epochThreshold n < s := by dsimp only [s0] at hm; omega
        have hrow := cvx_arcsLOCalls_row_le (D := D) hL hD0 sched hT hη (s := s) (by omega)
        have hrow' : ∑ t ∈ Finset.Icc 1 (sched.T s),
              ((condGStepsBound (sched.γ s) 0 D (sched.η s t) + 1 : ℕ) : ℝ) ≤
            6 * M * (s : ℝ) * (cvxArcsT n s : ℝ) ^ 2 + 4 * (cvxArcsT n s : ℝ) :=
          hrow.trans_eq (by dsimp only [M]; ring)
        have hTn : (cvxArcsT n s : ℝ) ≤ n := by exact_mod_cast cvxArcsT_le_of_gt hn hgt
        have hs_le : (s : ℝ) ≤ (s0 : ℝ) + m := by
          dsimp only [m]; rw [Nat.cast_sub hS.le]; linarith [Nat.cast_le (α := ℝ).2 hm.2]
        have hm1 := mul_le_mul hs_le (pow_le_pow_left₀ (Nat.cast_nonneg _) hTn 2)
          (by positivity) (by positivity)
        have hm2 : 6 * M * (s : ℝ) * (cvxArcsT n s : ℝ) ^ 2 ≤
            6 * M * ((s0 : ℝ) + m) * (n : ℝ) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 6 * M)
          linarith
        linarith
    rw [Finset.sum_const, Nat.card_Icc, show S + 1 - (s0 + 1) = S - s0 by omega,
      nsmul_eq_mul] at hsum
    change _ ≤ m * (6 * M * ((s0 : ℝ) + m) * (n : ℝ) ^ 2 + 4 * (n : ℝ)) at hsum
    have ham : 2 * (m * (s0 : ℝ)) ≤ (s0 : ℝ) ^ 2 + m ^ 2 := by nlinarith [sq_nonneg (m - s0)]
    have hmn : 2 * m * (n : ℝ) ≤ (1 + m ^ 2) * (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (m - 1), mul_nonneg (sub_nonneg.2 hn1) (Nat.cast_nonneg n)]
    nlinarith [sq_nonneg (n : ℝ), mul_nonneg hM (sq_nonneg (n : ℝ))]
  rw [arcsLOCalls_def, hsplit, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  simp_rw [Nat.cast_sum]; linarith

private def cvxObjBound (c : ℝ) (n : ℕ) (D0 : ℝ) (S : ℕ) : ℝ :=
  if S ≤ epochThreshold n then c * D0 * (Real.log S + 2) / (2 : ℝ) ^ (S + 1)
  else 16 * c * D0 * (Real.log S + 2) / ((n : ℝ) * ((S : ℝ) - (epochThreshold n : ℝ) + 4) ^ 2)

private lemma cvxObjBound_anti_le {c : ℝ} (hc : 0 ≤ c) {D0 : ℝ} (hD0 : 0 ≤ D0)
    {s1 s2 : ℕ} (h1 : 1 ≤ s1) (hle : s1 ≤ s2) :
    c * D0 * (Real.log s2 + 2) / (2 : ℝ) ^ (s2 + 1) ≤
      c * D0 * (Real.log s1 + 2) / (2 : ℝ) ^ (s1 + 1) := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm1 : 1 ≤ m := h1.trans hm; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
    have hlog_sub : Real.log ((m + 1 : ℕ) : ℝ) - Real.log m ≤ 1 := by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have hinv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
      have hdiv : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = (m : ℝ)⁻¹ := by
        push_cast; field_simp [hm_pos.ne']; ring
      linarith [Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)]
    have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
    have hlog2 : Real.log ((m + 1 : ℕ) : ℝ) + 2 ≤ 2 * (Real.log m + 2) := by linarith
    have hnum : c * D0 * (Real.log ((m + 1 : ℕ) : ℝ) + 2) ≤ 2 * (c * D0 * (Real.log m + 2)) :=
      (mul_le_mul_of_nonneg_left hlog2 (mul_nonneg hc hD0)).trans_eq (by ring)
    have hstep : c * D0 * (Real.log ((m + 1 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (m + 1 + 1) ≤
        c * D0 * (Real.log m + 2) / (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ ((2 : ℝ)) (m + 1)]
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
    exact hstep.trans ih

private lemma cvx_small_epoch_S_bound {c D0 δ : ℝ} (hc : 1 ≤ c) (hD0 : 0 < D0) (hδ : 0 < δ)
    {S : ℕ} (hS2 : 2 ≤ S) (h2δ : 2 * δ ≤ c * D0)
    (hfail : δ < c * D0 * (Real.log ((S - 1 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ S) :
    let R := Real.log (max 1 (2 * c * D0 / δ))
    (S : ℝ) ≤ 3 * R ∧ (2 : ℝ) ^ S ≤ c * D0 * (R + 2) / δ := by
  dsimp only; set R := Real.log (max 1 (2 * c * D0 / δ))
  have hS1 : 1 ≤ S := by omega
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS1
  have hSm1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S - 1)
  have hsub : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by rw [Nat.cast_sub hS1, Nat.cast_one]
  have hlog_le : Real.log ((S - 1 : ℕ) : ℝ) + 2 ≤ (S : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hSm1_pos]
  have hfail_mul : δ * (2 : ℝ) ^ S < c * D0 * (Real.log ((S - 1 : ℕ) : ℝ) + 2) := by
    have := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ S)).1 hfail; linarith
  have h2S : (2 : ℝ) ^ S < c * D0 * (S : ℝ) / δ := by
    rw [lt_div_iff₀ hδ]
    have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ c * D0); linarith
  have hsq : (S : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ S := by exact_mod_cast sq_le_two_mul_two_pow S
  have hS_crude : (S : ℝ) ≤ 2 * c * D0 / δ := by
    have hmul : (S : ℝ) * (S : ℝ) ≤ (2 * c * D0 / δ) * (S : ℝ) := by
      linarith [hsq, h2S, show (S : ℝ) ^ 2 = (S : ℝ) * (S : ℝ) by ring,
        show 2 * (c * D0 * (S : ℝ) / δ) = (2 * c * D0 / δ) * (S : ℝ) by ring]
    exact le_of_mul_le_mul_right hmul hS_pos
  have hmax : max 1 (2 * c * D0 / δ) = 2 * c * D0 / δ :=
    max_eq_right (by rw [le_div_iff₀ hδ]; linarith)
  have h2S_log : (S : ℝ) * Real.log 2 ≤ 2 * R := by
    have hl := Real.log_le_log (by positivity)
      (h2S.le.trans_eq (by ring : c * D0 * (S : ℝ) / δ = c * D0 / δ * (S : ℝ)))
    rw [Real.log_pow, Real.log_mul (by positivity) hS_pos.ne'] at hl
    have hc_pos : 0 < c := by linarith
    have hl1 : Real.log (c * D0 / δ) ≤ R := by
      dsimp only [R]; rw [hmax]
      exact Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by nlinarith) hδ.le)
    have hl2 : Real.log (S : ℝ) ≤ R := by
      dsimp only [R]; rw [hmax]; exact Real.log_le_log hS_pos hS_crude
    linarith
  have hR_nn : 0 ≤ R := Real.log_nonneg (le_max_left _ _)
  have hS_3R : (S : ℝ) ≤ 3 * R := by nlinarith [two_lt_three_mul_log_two]
  have hlog_R : Real.log ((S - 1 : ℕ) : ℝ) ≤ R := by
    dsimp only [R]; rw [hmax]
    exact Real.log_le_log hSm1_pos (le_trans (by exact_mod_cast Nat.sub_le S 1) hS_crude)
  have h2S_bd : (2 : ℝ) ^ S ≤ c * D0 * (R + 2) / δ := by
    rw [le_div_iff₀ hδ]
    have := mul_le_mul_of_nonneg_left (by linarith : Real.log ((S - 1 : ℕ) : ℝ) + 2 ≤ R + 2)
      (by positivity : 0 ≤ c * D0)
    linarith
  exact ⟨hS_3R, h2S_bd⟩

private lemma cvx_coro1_core (c : ℝ) (hc : 1 ≤ c) {n : ℕ} (hn : 0 < n) {L D D0 δ : ℝ}
    (hL : 0 < L) (hD0 : 0 < D0) (hδ : 0 < δ) (sched : ArcsSchedule)
    (hT : sched.T = cvxArcsT n) (hη : sched.η = cvxEta n D0 L) :
    let s0 := epochThreshold n
    let R := Real.log (max 1 (2 * c * D0 / δ))
    let Λ := Real.log (Real.log n / Real.log 2 + 2 +
      16 * c * D0 * (Real.log (Real.log n / Real.log 2 + 1) + 3.5) / ((n : ℝ) * δ)) + 2
    ∃ S : ℕ, 1 ≤ S ∧ cvxObjBound c n D0 S ≤ δ ∧
      (c * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) ≤ δ → S ≤ s0 ∧
        (arcsGQOCalls (cvxArcsT n) n S : ℝ) ≤ (3 * R + 5) * (n : ℝ) ∧
        (arcsLOCalls sched 0 D S : ℝ) ≤ 8 * (L * D ^ 2 / D0) + 8 +
          (6 * c ^ 2 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 + 2 * c ^ 2 * D0 ^ 2 * (R + 2)) / δ ^ 2) ∧
      (δ < c * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) → s0 < S ∧
        (arcsGQOCalls (cvxArcsT n) n S : ℝ) ≤
          (Real.log n / Real.log 2 + 5) * (n : ℝ) + 3 * Real.sqrt (16 * c * (n : ℝ) * D0 * Λ / δ) ∧
        (arcsLOCalls sched 0 D S : ℝ) ≤
          (11 * (L * D ^ 2 / D0) * (Real.log n / Real.log 2 + 1) ^ 2 + 10) * (n : ℝ) ^ 2 +
          16 * c * (9 * L * D ^ 2 + 2 * D0) * Λ * ((n : ℝ) / δ)) := by
  classical
  dsimp only
  set s0 := epochThreshold n; set R := Real.log (max 1 (2 * c * D0 / δ))
  set Λ := Real.log (Real.log n / Real.log 2 + 2 +
    16 * c * D0 * (Real.log (Real.log n / Real.log 2 + 1) + 3.5) / ((n : ℝ) * δ)) + 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; have hs0_1 : 1 ≤ s0 := epochThreshold_pos n
  have hex : ∃ S : ℕ, 1 ≤ S ∧ cvxObjBound c n D0 S ≤ δ := by
    set m : ℕ := Nat.ceil (16 * c * D0 * ((s0 : ℝ) + 2) / ((n : ℝ) * δ)) + 1
    refine ⟨s0 + m, by omega, ?_⟩
    rw [cvxObjBound, ite_eq_right_iff.2 fun h ↦ by omega]
    have hm_gt : 16 * c * D0 * ((s0 : ℝ) + 2) / ((n : ℝ) * δ) < (m : ℝ) + 4 := by
      have hceil := Nat.le_ceil (16 * c * D0 * ((s0 : ℝ) + 2) / ((n : ℝ) * δ))
      have hm_eq : (m : ℝ) =
          (Nat.ceil (16 * c * D0 * ((s0 : ℝ) + 2) / ((n : ℝ) * δ)) : ℝ) + 1 := by simp [m]
      linarith
    have hcast : ((s0 + m : ℕ) : ℝ) = (s0 : ℝ) + (m : ℝ) := by push_cast; ring
    have hlog : Real.log ((s0 + m : ℕ) : ℝ) + 2 ≤ ((s0 : ℝ) + 2) * ((m : ℝ) + 4) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((s0 + m : ℕ) : ℝ))
      nlinarith [show (0 : ℝ) ≤ s0 by positivity, show (0 : ℝ) ≤ m by positivity,
        show (0 : ℝ) ≤ (s0 : ℝ) * (m : ℝ) by positivity]
    have hsub : ((s0 + m : ℕ) : ℝ) - (s0 : ℝ) + 4 = (m : ℝ) + 4 := by push_cast; ring
    have hm4_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
    have h1 : 16 * c * D0 * ((s0 : ℝ) + 2) / ((n : ℝ) * ((m : ℝ) + 4)) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity)).1 hm_gt; linarith
    rw [hsub]
    calc 16 * c * D0 * (Real.log ((s0 + m : ℕ) : ℝ) + 2) / ((n : ℝ) * ((m : ℝ) + 4) ^ 2)
        ≤ 16 * c * D0 * (((s0 : ℝ) + 2) * ((m : ℝ) + 4)) / ((n : ℝ) * ((m : ℝ) + 4) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity))
              (by positivity)
      _ = 16 * c * D0 * ((s0 : ℝ) + 2) / ((n : ℝ) * ((m : ℝ) + 4)) := by
            field_simp [hn_pos.ne', hm4_pos.ne']
      _ ≤ δ := h1
  set S := Nat.find hex; have hS_spec := Nat.find_spec hex
  have hS1 : 1 ≤ S := hS_spec.1; have hS_bd : cvxObjBound c n D0 S ≤ δ := hS_spec.2
  have hmin_lt : ∀ k : ℕ, 1 ≤ k → k < S → δ < cvxObjBound c n D0 k := fun k hk1 hklt ↦ by
    by_contra hle; exact absurd (Nat.find_min' hex ⟨hk1, not_lt.1 hle⟩) (not_le.2 hklt)
  refine ⟨S, hS1, hS_bd, fun hth ↦ ?_, fun hth ↦ ?_⟩
  · have hS_le : S ≤ s0 := Nat.find_min' hex ⟨hs0_1, by
      rwa [cvxObjBound, ite_eq_left_iff.2 fun h ↦ (h le_rfl).elim]⟩
    have hR_nn : 0 ≤ R := Real.log_nonneg (le_max_left _ _)
    by_cases hS_eq : S = 1
    · have hGQO : (arcsGQOCalls (cvxArcsT n) n S : ℝ) ≤ (3 * R + 5) * (n : ℝ) := by
        have hg : (arcsGQOCalls (cvxArcsT n) n S : ℝ) ≤ ((S : ℝ) + 4) * (n : ℝ) := by
          exact_mod_cast cvx_arcsGQOCalls_le_of_le hn hS_le
        rw [hS_eq] at hg ⊢; rw [Nat.cast_one] at hg
        nlinarith [hR_nn, hn_pos]
      have hLO : (arcsLOCalls sched 0 D S : ℝ) ≤ 8 * (L * D ^ 2 / D0) + 8 +
          (6 * c ^ 2 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 +
            2 * c ^ 2 * D0 ^ 2 * (R + 2)) / δ ^ 2 := by
        have hl := cvx_arcsLOCalls_le_of_le (D := D) hL hD0 sched hT hη hS_le
        rw [hS_eq] at hl ⊢; norm_num at hl
        have hrem : 0 ≤ (6 * c ^ 2 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 +
            2 * c ^ 2 * D0 ^ 2 * (R + 2)) / δ ^ 2 := by positivity
        linarith [show 2 * (L * D ^ 2 / D0) * 1 * 4 + 4 * 2 = 8 * (L * D ^ 2 / D0) + 8 by ring]
      exact ⟨hS_le, hGQO, hLO⟩
    · have hS2 : 2 ≤ S := by omega
      have h1 := hmin_lt 1 le_rfl hS2
      rw [cvxObjBound, ite_eq_left_iff.2 fun h ↦ (h hs0_1).elim] at h1; norm_num at h1
      have hfail := hmin_lt (S - 1) (by omega) (by omega)
      rw [cvxObjBound, ite_eq_left_iff.2 fun h ↦ (h (by omega)).elim,
        Nat.sub_add_cancel hS1] at hfail
      obtain ⟨hS_3R, h2S_bd⟩ := cvx_small_epoch_S_bound hc hD0 hδ hS2 (by linarith) hfail
      have hg : (arcsGQOCalls (cvxArcsT n) n S : ℝ) ≤ ((S : ℝ) + 4) * (n : ℝ) := by
        exact_mod_cast cvx_arcsGQOCalls_le_of_le hn hS_le
      have hGQO : (arcsGQOCalls (cvxArcsT n) n S : ℝ) ≤ (3 * R + 5) * (n : ℝ) := by
        nlinarith [hn_pos]
      have hl := cvx_arcsLOCalls_le_of_le (D := D) hL hD0 sched hT hη hS_le
      have h4S : (4 : ℝ) ^ S ≤ (c * D0 * (R + 2) / δ) ^ 2 := by
        rw [show (4 : ℝ) ^ S = ((2 : ℝ) ^ S) ^ 2 by rw [← pow_mul, mul_comm S 2, pow_mul]; norm_num]
        exact pow_le_pow_left₀ (by positivity) h2S_bd 2
      have ht1 : 2 * (L * D ^ 2 / D0) * (S : ℝ) * (4 : ℝ) ^ S ≤
          6 * c ^ 2 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 / δ ^ 2 :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hS_3R (by positivity)) h4S
          (by positivity) (by positivity)).trans_eq (by
            dsimp only [R]; field_simp [hD0.ne', hδ.ne']; ring)
      have h4_le : (4 : ℝ) ≤ 2 * c * D0 / δ := by rw [le_div_iff₀ hδ]; linarith
      have ht2 : 4 * (2 : ℝ) ^ S ≤ 2 * c ^ 2 * D0 ^ 2 * (R + 2) / δ ^ 2 := by
        have hstep1 := mul_le_mul_of_nonneg_left h2S_bd (by norm_num : (0 : ℝ) ≤ 4)
        have hstep2 := mul_le_mul_of_nonneg_right h4_le
          (by positivity : 0 ≤ c * D0 * (R + 2) / δ)
        have heq : (2 * c * D0 / δ) * (c * D0 * (R + 2) / δ) =
            2 * c ^ 2 * D0 ^ 2 * (R + 2) / δ ^ 2 := by ring
        dsimp only [R] at hstep1 hstep2 heq ⊢
        linarith
      have h8nn : 0 ≤ 8 * (L * D ^ 2 / D0) + 8 := by positivity
      have hhl_split : 2 * (L * D ^ 2 / D0) * (S : ℝ) * (4 : ℝ) ^ S + 4 * (2 : ℝ) ^ S ≤
          (6 * c ^ 2 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 +
            2 * c ^ 2 * D0 ^ 2 * (R + 2)) / δ ^ 2 := by
        rw [add_div]; exact add_le_add ht1 ht2
      exact ⟨hS_le, hGQO, by linarith⟩
  · have hs0_lt_S : s0 < S := by
      by_contra hle; have hS_le := not_lt.1 hle
      have hbd := hS_bd; rw [cvxObjBound, ite_eq_left_iff.2 fun h ↦ (h hS_le).elim] at hbd
      linarith [cvxObjBound_anti_le (by linarith : 0 ≤ c) hD0.le hS1 hS_le]
    set m : ℕ := S - s0
    have hm1 : 1 ≤ m := by omega
    have hSm : S = s0 + m := by omega
    have hnm2 : (n : ℝ) * (m : ℝ) ^ 2 ≤ 16 * c * D0 * (Real.log S + 2) / δ := by
      by_cases hm_eq : m = 1
      · have hfail := hmin_lt s0 hs0_1 hs0_lt_S
        rw [cvxObjBound, ite_eq_left_iff.2 fun h ↦ (h le_rfl).elim] at hfail
        have h2n : 2 * (n : ℝ) < (2 : ℝ) ^ (s0 + 1) := by
          have hlt := half_lt_two_pow_epochThreshold_sub_one n
          rw [pow_succ, show (2 : ℝ) ^ s0 = 2 * (2 : ℝ) ^ (s0 - 1) by
            rw [← pow_succ', Nat.sub_add_cancel hs0_1]]
          linarith
        have hlog_le : Real.log (s0 : ℝ) + 2 ≤ Real.log (S : ℝ) + 2 := by
          linarith [Real.log_le_log (Nat.cast_pos.2 hs0_1) (Nat.cast_le.2 hs0_lt_S.le)]
        have h1 := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (s0 + 1))).1 hfail
        have h2 : (n : ℝ) * δ ≤ 2 * (n : ℝ) * δ := by nlinarith
        have h3 : 2 * (n : ℝ) * δ < (2 : ℝ) ^ (s0 + 1) * δ := mul_lt_mul_of_pos_right h2n hδ
        have hlog_nn : 0 ≤ Real.log (s0 : ℝ) + 2 := by
          linarith [Real.log_nonneg (by exact_mod_cast hs0_1 : (1 : ℝ) ≤ s0)]
        have h4 : c * D0 * (Real.log (s0 : ℝ) + 2) ≤ 16 * c * D0 * (Real.log (S : ℝ) + 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ c * D0)]
        rw [hm_eq, Nat.cast_one, one_pow, mul_one, le_div_iff₀ hδ]; linarith
      · have hs0_lt_prev : s0 < S - 1 := by omega
        have hfail := hmin_lt (S - 1) (by omega) (by omega)
        rw [cvxObjBound, ite_eq_right_iff.2 fun h ↦ (not_le.2 hs0_lt_prev h).elim] at hfail
        have hsub_le : (m : ℝ) ≤ ((S - 1 : ℕ) : ℝ) - (epochThreshold n : ℝ) + 4 := by
          dsimp only [m, s0]; rw [Nat.cast_sub hs0_lt_S.le, Nat.cast_sub (by omega : 1 ≤ S)]
          push_cast; linarith
        have hsub_pos : 0 < ((S - 1 : ℕ) : ℝ) - (epochThreshold n : ℝ) + 4 := by
          have : (epochThreshold n : ℝ) < (S - 1 : ℕ) := Nat.cast_lt.2 hs0_lt_prev
          linarith
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hsub_le 2
        have hlog_le : Real.log ((S - 1 : ℕ) : ℝ) + 2 ≤ Real.log (S : ℝ) + 2 := by
          linarith [Real.log_le_log (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 (Nat.sub_le S 1))]
        have h1 := (lt_div_iff₀ (by positivity :
          0 < (n : ℝ) * (((S - 1 : ℕ) : ℝ) - (epochThreshold n : ℝ) + 4) ^ 2)).1 hfail
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hn_pos.le) hδ.le
        have h4 : 0 ≤ Real.log (S : ℝ) + 2 := by
          linarith [Real.log_nonneg (by exact_mod_cast hS1 : (1 : ℝ) ≤ S)]
        rw [le_div_iff₀ hδ]
        nlinarith [mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 16 * c * D0)]
    have hlogS : Real.log (S : ℝ) + 2 ≤ Λ := by
      have hS_prod : (S : ℝ) ≤ 2 * (s0 : ℝ) * (m : ℝ) := by
        have hSc : (S : ℝ) = (s0 : ℝ) + (m : ℝ) := by rw [hSm, Nat.cast_add]
        nlinarith [show (1 : ℝ) ≤ s0 by exact_mod_cast hs0_1,
          show (1 : ℝ) ≤ m by exact_mod_cast hm1]
      have hlog_prod : Real.log (S : ℝ) ≤ Real.log (s0 : ℝ) + (m : ℝ) / 2 + 1 := by
        have h1 := Real.log_le_log (Nat.cast_pos.2 hS1) hS_prod
        rw [Real.log_mul (by positivity) (Nat.cast_ne_zero.2 (by omega)),
          Real.log_mul (by norm_num) (Nat.cast_ne_zero.2 (by omega))] at h1
        linarith [log_two_lt_one, log_le_half_self (Nat.cast_pos.2 hm1 : (0 : ℝ) < m)]
      have hquad : (m : ℝ) ^ 2 ≤ 16 * c * D0 * (Real.log (s0 : ℝ) + 3) / ((n : ℝ) * δ) +
          (8 * c * D0 / ((n : ℝ) * δ)) * (m : ℝ) := by
        have h1 : (n : ℝ) * (m : ℝ) ^ 2 ≤
            16 * c * D0 * (Real.log (s0 : ℝ) + (m : ℝ) / 2 + 3) / δ :=
          hnm2.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hδ.le)
        refine ((le_div_iff₀' hn_pos).2 h1).trans_eq ?_
        field_simp [hn_pos.ne', hδ.ne']; ring
      have hm_crude : (m : ℝ) ≤ 1 + 16 * c * D0 * (Real.log (s0 : ℝ) + 3.5) / ((n : ℝ) * δ) := by
        by_contra hlt; push Not at hlt
        set A := 16 * c * D0 * (Real.log (s0 : ℝ) + 3) / ((n : ℝ) * δ)
        set B := 8 * c * D0 / ((n : ℝ) * δ)
        have hlog0 : 0 ≤ Real.log (s0 : ℝ) := Real.log_nonneg (by exact_mod_cast hs0_1)
        have hA_nn : 0 ≤ A := by positivity
        have hB_nn : 0 ≤ B := by positivity
        have hnn : 0 ≤ 16 * c * D0 * (Real.log (s0 : ℝ) + 3.5) / ((n : ℝ) * δ) := by positivity
        have hAB : A + B < (m : ℝ) := by
          have : A + B ≤ 1 + 16 * c * D0 * (Real.log (s0 : ℝ) + 3.5) / ((n : ℝ) * δ) := by
            dsimp only [A, B]; field_simp [hn_pos.ne', hδ.ne']; nlinarith
          linarith
        have hm1R : (1 : ℝ) < (m : ℝ) := by linarith
        have hsq_lt : A + B * (m : ℝ) < (m : ℝ) * (m : ℝ) := by nlinarith
        linarith [hquad, show (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 by ring]
      have hs0_log := epochThreshold_le_log hn
      have hl_mono := Real.log_le_log (by exact_mod_cast hs0_1) hs0_log
      have h1 : (S : ℝ) = (s0 : ℝ) + (m : ℝ) := by rw [hSm, Nat.cast_add]
      have h2 : 16 * c * D0 * (Real.log (s0 : ℝ) + 3.5) / ((n : ℝ) * δ) ≤
          16 * c * D0 * (Real.log (Real.log n / Real.log 2 + 1) + 3.5) / ((n : ℝ) * δ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (by positivity)
      have hS_bound : (S : ℝ) ≤ Real.log n / Real.log 2 + 2 +
          16 * c * D0 * (Real.log (Real.log n / Real.log 2 + 1) + 3.5) / ((n : ℝ) * δ) := by
        linarith
      dsimp only [Λ]; linarith [Real.log_le_log (Nat.cast_pos.2 hS1) hS_bound]
    have hnm2_Λ : (n : ℝ) * (m : ℝ) ^ 2 ≤ 16 * c * D0 * Λ / δ :=
      hnm2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogS (by positivity)) hδ.le)
    have hGQO : (arcsGQOCalls (cvxArcsT n) n S : ℝ) ≤
        (Real.log n / Real.log 2 + 5) * (n : ℝ) +
          3 * Real.sqrt (16 * c * (n : ℝ) * D0 * Λ / δ) := by
      have hg : (arcsGQOCalls (cvxArcsT n) n S : ℝ) ≤
          ((s0 : ℝ) + 4) * (n : ℝ) + 3 * (m : ℝ) * (n : ℝ) := by
        exact_mod_cast cvx_arcsGQOCalls_le_of_gt hn hs0_lt_S
      have h1 := mul_le_mul_of_nonneg_right (by linarith [epochThreshold_le_log hn] :
        (s0 : ℝ) + 4 ≤ Real.log n / Real.log 2 + 5) hn_pos.le
      have hmn_sq : ((m : ℝ) * (n : ℝ)) ^ 2 ≤ 16 * c * (n : ℝ) * D0 * Λ / δ := by
        have := mul_le_mul_of_nonneg_left hnm2_Λ hn_pos.le
        linarith [show ((m : ℝ) * (n : ℝ)) ^ 2 = (n : ℝ) * ((n : ℝ) * (m : ℝ) ^ 2) by ring,
          show (n : ℝ) * (16 * c * D0 * Λ / δ) = 16 * c * (n : ℝ) * D0 * Λ / δ by ring]
      linarith [Real.le_sqrt_of_sq_le hmn_sq]
    have hLO : (arcsLOCalls sched 0 D S : ℝ) ≤
        (11 * (L * D ^ 2 / D0) * (Real.log n / Real.log 2 + 1) ^ 2 + 10) * (n : ℝ) ^ 2 +
        16 * c * (9 * L * D ^ 2 + 2 * D0) * Λ * ((n : ℝ) / δ) := by
      have hl := cvx_arcsLOCalls_le_of_gt (D := D) hn hL hD0 sched hT hη hs0_lt_S
      have hs0_sq := pow_le_pow_left₀ (Nat.cast_nonneg _) (epochThreshold_le_log hn) 2
      have hs0_m := mul_le_mul_of_nonneg_left hs0_sq (by positivity : 0 ≤ 11 * (L * D ^ 2 / D0))
      have hp1 : (11 * (L * D ^ 2 / D0) * (s0 : ℝ) ^ 2 + 10) * (n : ℝ) ^ 2 ≤
          (11 * (L * D ^ 2 / D0) * (Real.log n / Real.log 2 + 1) ^ 2 + 10) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hn2m2 : (n : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ 16 * c * D0 * Λ * ((n : ℝ) / δ) := by
        rw [show (n : ℝ) ^ 2 * (m : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) * (m : ℝ) ^ 2) by ring]
        exact (mul_le_mul_of_nonneg_left hnm2_Λ hn_pos.le).trans_eq (by ring)
      have hp2 : (9 * (L * D ^ 2 / D0) + 2) * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤
          16 * c * (9 * L * D ^ 2 + 2 * D0) * Λ * ((n : ℝ) / δ) := by
        rw [mul_assoc (9 * (L * D ^ 2 / D0) + 2)]
        exact (mul_le_mul_of_nonneg_left hn2m2 (by positivity)).trans_eq
          (by field_simp [hD0.ne', hδ.ne'])
      linarith
    exact ⟨hs0_lt_S, hGQO, hLO⟩

private lemma cvx_init_eq_of_d0_eq_zero {E : Type*} [NormedAddCommGroup E] {C : Set E}
    {n : ℕ} {f : Fin n → E → ℝ} {k L : ℝ} (hk : 0 < k) (hL : 0 < L) {x0 xTil0 xStar : E}
    (hxTil0 : xTil0 ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    (hD0 : 4 * (finiteSumObj f xTil0 - finiteSumObj f xStar) + k * L * ‖x0 - xStar‖ ^ 2 = 0) :
    x0 = xStar ∧ finiteSumObj f xTil0 = finiteSumObj f xStar := by
  have hf : 0 ≤ finiteSumObj f xTil0 - finiteSumObj f xStar := sub_nonneg.2 (hmin hxTil0)
  have hx_le : k * L * ‖x0 - xStar‖ ^ 2 ≤ 0 := by linarith
  have hx_nn : 0 ≤ k * L * ‖x0 - xStar‖ ^ 2 := by positivity
  have hx0_sq : k * L * ‖x0 - xStar‖ ^ 2 = 0 := le_antisymm hx_le hx_nn
  have hkL : 0 < k * L := mul_pos hk hL
  have hnorm0 : ‖x0 - xStar‖ = 0 := by
    rcases mul_eq_zero.1 hx0_sq with h0 | h0
    · exact absurd h0 hkL.ne'
    · exact sq_eq_zero_iff.1 h0
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 hnorm0), sub_eq_zero.1 (by linarith [hx0_sq])⟩

/-- Non-asymptotic first-order convex oracle complexity: either `D0 = 0` (so initialization is
exact: `x0 = xStar` and `finiteSumObj f xTil0 = finiteSumObj f xStar`), or `0 < D0` and for any
`0 < ε`, there exists `S ≥ 1` with strictly positive tolerances `η s t`,
`𝔼[f(x̃^S) - f(x*)] ≤ ε`, and explicit `GQO` and `LO` bounds. -/
theorem arcs_coro1_fo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (hfs : IsConvexSmoothFiniteSum L f g)
    {x0 xTil0 xStar : E} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {ε : ℝ} (hε : 0 < ε) :
    let D0 := cvxFOD0 f L x0 xTil0 xStar; let sched := convexFOSchedule n L D0
    (D0 = 0 → x0 = xStar ∧ finiteSumObj f xTil0 = finiteSumObj f xStar) ∧
    (0 < D0 →
      let s0 := epochThreshold n; let R := Real.log (max 1 (6 * D0 / ε))
      let Λ := Real.log (Real.log n / Real.log 2 + 2 +
        48 * D0 * (Real.log (Real.log n / Real.log 2 + 1) + 3.5) / ((n : ℝ) * ε)) + 2
      (∀ s t : ℕ, 1 ≤ s → 0 < sched.η s t) ∧
      ∃ S : ℕ, 1 ≤ S ∧
        ∫ ω, (finiteSumObj f (arcsRun C D 0 sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
            ∂arcsMeasure sched.T n S ≤ ε ∧
        (3 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) ≤ ε → S ≤ s0 ∧
          (arcsGQOCalls (cvxArcsT n) n S : ℝ) ≤ (3 * R + 5) * (n : ℝ) ∧
          (arcsLOCalls sched 0 D S : ℝ) ≤ 8 * (L * D ^ 2 / D0) + 8 +
            (54 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 + 18 * D0 ^ 2 * (R + 2)) / ε ^ 2) ∧
        (ε < 3 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) → s0 < S ∧
          (arcsGQOCalls (cvxArcsT n) n S : ℝ) ≤
            (Real.log n / Real.log 2 + 5) * (n : ℝ) +
              3 * Real.sqrt (48 * (n : ℝ) * D0 * Λ / ε) ∧
          (arcsLOCalls sched 0 D S : ℝ) ≤
            (11 * (L * D ^ 2 / D0) * (Real.log n / Real.log 2 + 1) ^ 2 + 10) * (n : ℝ) ^ 2 +
            48 * (9 * L * D ^ 2 + 2 * D0) * Λ * ((n : ℝ) / ε))) := by
  dsimp only; set D0 := cvxFOD0 f L x0 xTil0 xStar; set sched := convexFOSchedule n L D0
  refine ⟨fun hD0_eq ↦ cvx_init_eq_of_d0_eq_zero (k := 3) (by norm_num) hfs.L_pos hxTil0 hmin
      (by simpa [D0, cvxFOD0_def] using hD0_eq),
    fun hD0_pos ↦ ?_⟩
  have hη_pos : ∀ s t : ℕ, 1 ≤ s → 0 < sched.η s t := fun s t hs ↦ by
    have hL := hfs.L_pos; have hT := cvxArcsT_pos n s
    simp only [sched, convexFOSchedule_η, cvxEta_apply]; positivity
  have hcore := cvx_coro1_core (D := D) 3 (by norm_num) hfs.n_pos hfs.L_pos hD0_pos hε sched
    (convexFOSchedule_T n L D0) (convexFOSchedule_η n L D0)
  dsimp only at hcore
  rw [show 2 * (3 : ℝ) * D0 / ε = 6 * D0 / ε by ring, show (16 : ℝ) * 3 = 48 by norm_num,
    show (6 : ℝ) * 3 ^ 2 = 54 by norm_num, show (2 : ℝ) * 3 ^ 2 = 18 by norm_num] at hcore
  obtain ⟨S, hS1, hbd, h1, h2⟩ := hcore
  refine ⟨hη_pos, S, hS1, ?_, h1, h2⟩
  have ht1 := arcs_theorem1_fo hC hfs hx0 hxTil0 hxStar hmin S hS1; dsimp only at ht1
  by_cases hle : S ≤ epochThreshold n
  · rw [cvxObjBound, ite_eq_left_iff.2 fun h ↦ (h hle).elim] at hbd; exact (ht1.1 hle).trans hbd
  · rw [cvxObjBound, ite_eq_right_iff.2 fun h ↦ absurd h hle] at hbd
    exact ((ht1.2 (not_le.1 hle)).trans_eq (by ring)).trans hbd

/-- Non-asymptotic zeroth-order convex oracle complexity: either `D0 = 0` (so initialization is
exact: `x0 = xStar` and `finiteSumObj f xTil0 = finiteSumObj f xStar`), or `0 < D0` and for any
`0 < ε`, there exist `S ≥ 1` and threshold `0 < μ0` with strictly positive tolerances `η s t`,
`𝔼[f(x̃^S) - f(x*)] ≤ ε` for all `0 < μ ≤ μ0`, and explicit `FQO` and `LO` bounds. -/
theorem arcs_coro1_zo {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsConvexSmoothFiniteSum L f g) {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {ε : ℝ} (hε : 0 < ε) :
    let D0 := cvxZOD0 f L x0 xTil0 xStar; let sched := convexZOSchedule n L D0
    (D0 = 0 → x0 = xStar ∧ finiteSumObj f xTil0 = finiteSumObj f xStar) ∧
    (0 < D0 →
      let s0 := epochThreshold n; let R := Real.log (max 1 (20 * D0 / ε))
      let Λ := Real.log (Real.log n / Real.log 2 + 2 +
        160 * D0 * (Real.log (Real.log n / Real.log 2 + 1) + 3.5) / ((n : ℝ) * ε)) + 2
      (∀ s t : ℕ, 1 ≤ s → 0 < sched.η s t) ∧
      ∃ S : ℕ, 1 ≤ S ∧ ∃ μ0 : ℝ, 0 < μ0 ∧
        (∀ μ : ℝ, 0 < μ → μ ≤ μ0 →
          ∫ ω, (finiteSumObj f (arcsRun C D 0 sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
              finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤ ε) ∧
        (5 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) ≤ ε / 2 → S ≤ s0 ∧
          (arcsFQOCalls (cvxArcsT n) n d S : ℝ) ≤ 2 * (d : ℝ) * ((3 * R + 5) * (n : ℝ)) ∧
          (arcsLOCalls sched 0 D S : ℝ) ≤ 8 * (L * D ^ 2 / D0) + 8 +
            (600 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 + 200 * D0 ^ 2 * (R + 2)) / ε ^ 2) ∧
        (ε / 2 < 5 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) → s0 < S ∧
          (arcsFQOCalls (cvxArcsT n) n d S : ℝ) ≤ 2 * (d : ℝ) *
            ((Real.log n / Real.log 2 + 5) * (n : ℝ) +
              3 * Real.sqrt (160 * (n : ℝ) * D0 * Λ / ε)) ∧
          (arcsLOCalls sched 0 D S : ℝ) ≤
            (11 * (L * D ^ 2 / D0) * (Real.log n / Real.log 2 + 1) ^ 2 + 10) * (n : ℝ) ^ 2 +
            160 * (9 * L * D ^ 2 + 2 * D0) * Λ * ((n : ℝ) / ε))) := by
  dsimp only; set D0 := cvxZOD0 f L x0 xTil0 xStar; set sched := convexZOSchedule n L D0
  refine ⟨fun hD0_eq ↦ cvx_init_eq_of_d0_eq_zero (k := 5) (by norm_num) hfs.L_pos hxTil0 hmin
      (by simpa [D0, cvxZOD0_def] using hD0_eq),
    fun hD0_pos ↦ ?_⟩
  have hη_pos : ∀ s t : ℕ, 1 ≤ s → 0 < sched.η s t := fun s t hs ↦ by
    have hL := hfs.L_pos; have hT := cvxArcsT_pos n s
    simp only [sched, convexZOSchedule_η, cvxEta_apply]; positivity
  set Λ := Real.log (Real.log n / Real.log 2 + 2 +
    160 * D0 * (Real.log (Real.log n / Real.log 2 + 1) + 3.5) / ((n : ℝ) * ε)) + 2
  have hL := hfs.L_pos; have hD := hC.diam_nonneg
  have hcore := cvx_coro1_core (D := D) 5 (by norm_num) hfs.n_pos hL hD0_pos
    (by positivity : 0 < ε / 2) sched (convexZOSchedule_T n L D0) (convexZOSchedule_η n L D0)
  dsimp only at hcore
  have hR_eq : 2 * 5 * D0 / (ε / 2) = 20 * D0 / ε := by ring
  have hΛ_eq1 : 16 * 5 * D0 * (Real.log (Real.log n / Real.log 2 + 1) + 3.5) / ((n : ℝ) * (ε / 2)) =
      160 * D0 * (Real.log (Real.log n / Real.log 2 + 1) + 3.5) / ((n : ℝ) * ε) := by ring
  rw [hR_eq, hΛ_eq1] at hcore
  obtain ⟨S, hS1, hbd, h1, h2⟩ := hcore
  set Kmax : ℝ := max 1 ((S : ℝ) - (epochThreshold n : ℝ) + 4)
  set denom : ℝ := 4 * Kmax * D * L * Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d) +
    2 * Kmax * L * (d : ℝ) + 1
  set μ0 : ℝ := min 1 ((ε / 2) / denom)
  have hdenom_pos : 0 < denom := by
    have hK0 : 0 ≤ Kmax := by positivity
    have hnn : 0 ≤ 4 * Kmax * D * L * Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d) +
        2 * Kmax * L * (d : ℝ) := by positivity
    linarith
  refine ⟨hη_pos, S, hS1, μ0, lt_min one_pos (div_pos (by positivity) hdenom_pos),
    fun μ hμ hμ_le ↦ ?_, fun hth ↦ ?_, fun hth ↦ ?_⟩
  · have ht1 := arcs_theorem1_zo hC hfs hμ hx0 hxTil0 hxStar hmin S hS1; dsimp only at ht1
    have hμ1 : μ ≤ 1 := hμ_le.trans (min_le_left _ _)
    have hμ_sq : μ ^ 2 ≤ μ := by nlinarith
    have hμ_denom : μ * denom ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right (hμ_le.trans (min_le_right _ _)) hdenom_pos.le).trans_eq
        (div_mul_cancel₀ _ hdenom_pos.ne')
    have hK1 : 1 ≤ Kmax := le_max_left _ _
    by_cases hle : S ≤ epochThreshold n
    · rw [cvxObjBound, ite_eq_left_iff.2 fun h ↦ (h hle).elim] at hbd
      have hA : D * μ * L * Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d) ≤
          μ * (4 * Kmax * D * L * Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d)) :=
        (mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 4 * Kmax)
          (by positivity : 0 ≤ μ * D * L * Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d))).trans_eq
            (by ring) |>.trans_eq' (by ring)
      have hB : μ ^ 2 * L * (d : ℝ) / 2 ≤ μ * (2 * Kmax * L * (d : ℝ)) := by
        have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 2 * Kmax)
          (by positivity : 0 ≤ μ * L * (d : ℝ))
        have := mul_le_mul_of_nonneg_right hμ_sq (by positivity : 0 ≤ L * (d : ℝ) / 2)
        linarith
      dsimp only [denom] at hμ_denom; linarith [ht1.1 hle]
    · have hgt := not_le.1 hle
      rw [cvxObjBound, ite_eq_right_iff.2 fun h ↦ absurd h hle] at hbd
      have hK_le : (S : ℝ) - (epochThreshold n : ℝ) + 4 ≤ Kmax := le_max_right _ _
      have hA : 4 * ((S : ℝ) - (epochThreshold n : ℝ) + 4) * D * μ * L *
            Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d) ≤
          μ * (4 * Kmax * D * L * Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d)) :=
        (mul_le_mul_of_nonneg_right hK_le
          (by positivity : 0 ≤ 4 * μ * D * L * Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d))).trans_eq
            (by ring) |>.trans_eq' (by ring)
      have hB : 2 * ((S : ℝ) - (epochThreshold n : ℝ) + 4) * μ ^ 2 * L * (d : ℝ) ≤
          μ * (2 * Kmax * L * (d : ℝ)) := by
        have hKnn : 0 ≤ (S : ℝ) - (epochThreshold n : ℝ) + 4 := by
          have hcast : (epochThreshold n : ℝ) + 1 ≤ S := by
            exact_mod_cast (hgt : epochThreshold n + 1 ≤ S)
          linarith
        have h1' := mul_le_mul_of_nonneg_right hμ_sq
          (by positivity : 0 ≤ 2 * ((S : ℝ) - (epochThreshold n : ℝ) + 4) * L * (d : ℝ))
        have h2' := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ 2 * μ * L * (d : ℝ))
        linarith
      dsimp only [denom] at hμ_denom
      linarith [ht1.2 hgt, show 80 * D0 * (Real.log S + 2) /
          ((n : ℝ) * ((S : ℝ) - (epochThreshold n : ℝ) + 4) ^ 2) =
        16 * 5 * D0 * (Real.log S + 2) /
          ((n : ℝ) * ((S : ℝ) - (epochThreshold n : ℝ) + 4) ^ 2) by ring]
  · obtain ⟨hS_le, hGQO, hLO⟩ := h1 hth
    refine ⟨hS_le, ?_, hLO.trans_eq (by field_simp [hε.ne']; ring)⟩
    rw [cvx_arcsFQOCalls_eq]; push_cast; exact mul_le_mul_of_nonneg_left hGQO (by positivity)
  · obtain ⟨hS_gt, hGQO, hLO⟩ := h2 hth
    have hΛ_g : 16 * 5 * (n : ℝ) * D0 * Λ / (ε / 2) = 160 * (n : ℝ) * D0 * Λ / ε := by ring
    have hΛ_l : 16 * 5 * (9 * L * D ^ 2 + 2 * D0) * Λ * ((n : ℝ) / (ε / 2)) =
        160 * (9 * L * D ^ 2 + 2 * D0) * Λ * ((n : ℝ) / ε) := by
      field_simp [hε.ne']; ring
    dsimp only [D0, Λ] at hΛ_g hΛ_l
    refine ⟨hS_gt, ?_, hLO.trans_eq (by rw [← hΛ_l])⟩
    rw [cvx_arcsFQOCalls_eq]; push_cast
    exact mul_le_mul_of_nonneg_left (hGQO.trans_eq (by rw [hΛ_g])) (by positivity)

end Corollary3

end Papers.arxiv_2109_08858
