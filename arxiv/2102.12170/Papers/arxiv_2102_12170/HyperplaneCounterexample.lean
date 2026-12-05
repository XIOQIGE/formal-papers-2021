module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amouch, Otmane Benchiheb, "On
   super-recurrent operators", arXiv:2102.12170v1, https://arxiv.org/abs/2102.12170v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Banach
public import Papers.arxiv_2102_12170.AdjointSpectrum

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Pairing

/-!
# Counterexample to Arbitrary-Eigenvector Restriction in Theorem 4.4

This module constructs an explicit bounded linear operator $S$ on the separable complex Hilbert
space $\ell^2(\mathbb{N}, \mathbb{C})$ (via a conjugate model on $\mathbb{C} \times
(\ell^2(\mathbb{N}, \mathbb{C}) \times \mathbb{C})$) such that:

1. $S$ is **recurrent** (hence super-recurrent);
2. $1 \in \sigma_p(S^*)$, with an explicit nonzero adjoint eigenvector
   $x_0^* \in (\ell^2)^*$ satisfying $x_0^* \circ S = x_0^*$; yet
3. the restriction $S|_{\ker x_0^*}$ to the closed $S$-invariant hyperplane $\ker x_0^*$ is
   **not recurrent**.

This refutes the proof strategy of Theorem 4.4 in `main.tex`
(`L680–709`), which selects an arbitrary eigenvector $x_0^* \in \ker(T^* - \lambda I) \setminus
\{0\}$ rather than exhibiting a suitable hyperplane within the eigenspace when
$\dim \ker(T^* - \lambda I) \ge 2$ (compare `HyperplaneRecurrence.lean`).

## Source correspondence

- Note 5 counterexample (`main.tex` L680–709):
  `recurrentCounterexampleCLM`, `recurrentCounterexampleDual`,
  `recurrentCounterexampleCLM_isRecurrentOperator`,
  `recurrentCounterexampleCLM_isSuperRecurrent`,
  `recurrentCounterexampleCLM_adjointEigenvector`,
  `recurrentCounterexampleCLM_hyperplane_not_isRecurrentOperator`,
  `exists_recurrentCLM_adjointEigenvector_hyperplane_not_isRecurrentOperator`.
-/

public section

open Filter Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2102_12170

section ModelOperators

private noncomputable abbrev H2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma sum_Ico_inv_sq_le (N K : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Ico N (N + K), (((m : ℝ) + 1) ^ 2)⁻¹ ≤ (N : ℝ)⁻¹ - ((N + K : ℕ) : ℝ)⁻¹ := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have hstep : ((((N + k : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
        ((N + k : ℕ) : ℝ)⁻¹ - (((N + k + 1 : ℕ) : ℝ))⁻¹ := by
      have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + k)
      have hpos2 : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 1 := by linarith
      have hid : ((N + k : ℕ) : ℝ)⁻¹ - (((N + k + 1 : ℕ) : ℝ))⁻¹ =
          (((N + k : ℕ) : ℝ) * (((N + k : ℕ) : ℝ) + 1))⁻¹ := by
        push_cast; field_simp; ring
      rw [hid, inv_le_inv₀ (by positivity) (by positivity)]
      nlinarith
    calc (∑ m ∈ Finset.Ico N (N + k), (((m : ℝ) + 1) ^ 2)⁻¹) + ((((N + k : ℕ) : ℝ) + 1) ^ 2)⁻¹
        ≤ ((N : ℝ)⁻¹ - ((N + k : ℕ) : ℝ)⁻¹) +
            (((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹) := add_le_add ih hstep
      _ = (N : ℝ)⁻¹ - ((N + (k + 1) : ℕ) : ℝ)⁻¹ := by push_cast; ring

private lemma sum_Ico_inv_sq_lt_bound (N M : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Ico N M, (((m : ℝ) + 1) ^ 2)⁻¹ ≤ (N : ℝ)⁻¹ := by
  by_cases hNM : N ≤ M
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hNM
    have h := sum_Ico_inv_sq_le N K hN
    have hnonneg : (0 : ℝ) ≤ ((N + K : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
    positivity

private lemma lp_norm_sq_eq_tsum (x : H2) : ‖x‖ ^ (2 : ℝ) = ∑' m : ℕ, ‖x m‖ ^ (2 : ℝ) := by
  have hp_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hp_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum hp_pos x
  rwa [hp_eq] at h

private lemma lp_summable_norm_sq (x : H2) : Summable fun m : ℕ ↦ ‖x m‖ ^ (2 : ℝ) := by
  have hp_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hp_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa only [hp_eq] using x.2.summable hp_pos

private lemma lp_coord_norm_le (x : H2) (m : ℕ) : ‖x m‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x m

private noncomputable def diagAngle (m : ℕ) : ℂ :=
  Complex.exp (((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)

private lemma norm_diagAngle (m : ℕ) : ‖diagAngle m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma diagAngle_ne_one (m : ℕ) : diagAngle m ≠ 1 := by
  intro h1
  have him : (diagAngle m).im = (1 : ℂ).im := congrArg Complex.im h1
  have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
  have hlt_pi : ((m : ℝ) + 1)⁻¹ < Real.pi := by
    have hle : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith [Real.pi_gt_three]
  have hsin : 0 < Real.sin ((m : ℝ) + 1)⁻¹ := Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
  have hdiag_im : (diagAngle m).im = Real.sin ((m : ℝ) + 1)⁻¹ := by
    dsimp [diagAngle]
    rw [Complex.exp_ofReal_mul_I_im]
  rw [hdiag_im, Complex.one_im] at him
  linarith

private lemma diagAngle_pow_re {j m : ℕ} (hjm : j ≤ m + 1) :
    (1 / 2 : ℝ) ≤ (diagAngle m ^ j).re := by
  have hexp : diagAngle m ^ j =
      Complex.exp (((((j : ℝ) * ((m : ℝ) + 1)⁻¹ : ℝ) : ℂ)) * Complex.I) := by
    dsimp [diagAngle]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]
  have h0 : 0 ≤ (j : ℝ) * ((m : ℝ) + 1)⁻¹ := by positivity
  have h1 : (j : ℝ) * ((m : ℝ) + 1)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hjm
  have hpi3 : (1 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hpi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
    _ ≤ Real.cos 1 := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hpi hpi3
    _ ≤ Real.cos ((j : ℝ) * ((m : ℝ) + 1)⁻¹) :=
        Real.cos_le_cos_of_nonneg_of_le_pi h0 (hpi3.trans hpi) h1

private noncomputable def invShiftVec : H2 :=
  ⟨fun m : ℕ ↦ ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ), by
    change Memℓp _ (2 : ℝ≥0∞)
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    refine summable_of_sum_range_le (c := 2) (fun m ↦ by positivity) fun K ↦ ?_
    rcases K with _ | K
    · simp
    · rw [Finset.sum_range_succ']
      have h0 : ‖((((((0 : ℕ) : ℝ) + 1)⁻¹ : ℝ) : ℂ))‖ ^ (2 : ℝ) = 1 := by norm_num
      have hrest :
          (∑ k ∈ Finset.range K,
            ‖((((((k + 1 : ℕ) : ℝ) + 1)⁻¹ : ℝ) : ℂ))‖ ^ (2 : ℝ)) ≤ 1 := by
        have heq :
            (∑ k ∈ Finset.range K,
              ‖((((((k + 1 : ℕ) : ℝ) + 1)⁻¹ : ℝ) : ℂ))‖ ^ (2 : ℝ)) =
              ∑ m ∈ Finset.Ico 1 (1 + K), (((m : ℝ) + 1) ^ 2)⁻¹ := by
          rw [show Finset.Ico 1 (1 + K) = Finset.Ico (0 + 1) (K + 1) by simp [Nat.add_comm],
            ← Finset.sum_Ico_add' (fun m : ℕ ↦ (((m : ℝ) + 1) ^ 2)⁻¹) 0 K 1,
            Nat.Ico_zero_eq_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.rpow_two, inv_pow]
        rw [heq]
        have hle := sum_Ico_inv_sq_le 1 K le_rfl
        have hsub : ((1 : ℕ) : ℝ)⁻¹ - ((1 + K : ℕ) : ℝ)⁻¹ ≤ 1 := by
          have : (0 : ℝ) ≤ ((1 + K : ℕ) : ℝ)⁻¹ := by positivity
          rw [Nat.cast_one, inv_one]
          linarith
        exact hle.trans hsub
      linarith⟩

private lemma invShiftVec_apply (m : ℕ) :
    invShiftVec m = ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) :=
  rfl

private noncomputable def diagRotOp : H2 →L[ℂ] H2 := diagLpCLM diagAngle

private lemma diagRotOp_bdd : BddAbove (Set.range fun m : ℕ ↦ ‖diagAngle m‖) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact (norm_diagAngle m).le⟩

private lemma diagRotOp_apply (h : H2) (m : ℕ) : diagRotOp h m = diagAngle m * h m :=
  diagLpCLM_apply diagAngle diagRotOp_bdd h m

private lemma diagRotOp_pow_apply (j : ℕ) (h : H2) (m : ℕ) :
    (diagRotOp ^ j) h m = diagAngle m ^ j * h m := by
  induction j generalizing h with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, diagRotOp_apply, ih]
    ring

private lemma norm_diagRotOp (h : H2) : ‖diagRotOp h‖ = ‖h‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖diagRotOp h‖ ^ (2 : ℝ) = ‖h‖ ^ (2 : ℝ) := by
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    rw [diagRotOp_apply, norm_mul, norm_diagAngle, one_mul]
  exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) hsq

private lemma norm_diagRotOp_pow (j : ℕ) (h : H2) : ‖(diagRotOp ^ j) h‖ = ‖h‖ := by
  induction j with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, norm_diagRotOp, ih]

private noncomputable def nonRecRestrictOp : (H2 × ℂ) →L[ℂ] (H2 × ℂ) :=
  (diagRotOp.comp (ContinuousLinearMap.fst ℂ H2 ℂ) +
      (ContinuousLinearMap.snd ℂ H2 ℂ).smulRight invShiftVec).prod
    (ContinuousLinearMap.snd ℂ H2 ℂ)

private noncomputable def driftSumVec (n : ℕ) : H2 :=
  ∑ j ∈ Finset.range n, (diagRotOp ^ j) invShiftVec

private lemma nonRecRestrictOp_pow_apply (n : ℕ) (h : H2) (t : ℂ) :
    (nonRecRestrictOp ^ n) (h, t) = ((diagRotOp ^ n) h + t • driftSumVec n, t) := by
  induction n with
  | zero => simp [driftSumVec]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    refine Prod.ext ?_ rfl
    have happ : (nonRecRestrictOp ((diagRotOp ^ k) h + t • driftSumVec k, t)).1 =
        diagRotOp ((diagRotOp ^ k) h + t • driftSumVec k) + t • invShiftVec := rfl
    rw [happ, map_add, map_smul, pow_succ', mul_apply_eq_comp]
    have hstep : diagRotOp (driftSumVec k) + invShiftVec = driftSumVec (k + 1) := by
      dsimp [driftSumVec]
      rw [map_sum, Finset.sum_range_succ']
      have hcongr : (∑ j ∈ Finset.range k, diagRotOp ((diagRotOp ^ j) invShiftVec)) =
          ∑ j ∈ Finset.range k, (diagRotOp ^ (j + 1)) invShiftVec := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ', mul_apply_eq_comp]
      rw [hcongr, pow_zero, one_apply_eq_self, add_comm]
    calc diagRotOp ((diagRotOp ^ k) h) + t • diagRotOp (driftSumVec k) + t • invShiftVec
        = diagRotOp ((diagRotOp ^ k) h) + t • (diagRotOp (driftSumVec k) + invShiftVec) := by
            rw [smul_add]; abel
      _ = diagRotOp ((diagRotOp ^ k) h) + t • driftSumVec (k + 1) := by rw [hstep]

private lemma norm_driftSumVec_ge {n : ℕ} (hn : 1 ≤ n) : (1 / 4 : ℝ) ≤ ‖driftSumVec n‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : (1 / 4 : ℝ) ^ (2 : ℝ) ≤ ‖driftSumVec n‖ ^ (2 : ℝ) := by
    rw [lp_norm_sq_eq_tsum]
    have hsum_part : ∑ m ∈ Finset.Ico n (2 * n), ‖driftSumVec n m‖ ^ (2 : ℝ) ≤
        ∑' m : ℕ, ‖driftSumVec n m‖ ^ (2 : ℝ) :=
      (lp_summable_norm_sq (driftSumVec n)).sum_le_tsum (Finset.Ico n (2 * n))
        fun _ _ ↦ by positivity
    have hterm : ∀ m ∈ Finset.Ico n (2 * n), (1 / 16 : ℝ) ≤ ‖driftSumVec n m‖ ^ (2 : ℝ) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hre : (1 / 4 : ℝ) ≤ (driftSumVec n m).re := by
        have heq : driftSumVec n m =
            ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range n, diagAngle m ^ j := by
          dsimp [driftSumVec]
          rw [lp.coeFn_sum, Finset.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [diagRotOp_pow_apply, invShiftVec_apply, mul_comm]
        rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
        have hsum_re : (n : ℝ) * (1 / 2 : ℝ) ≤
            ∑ j ∈ Finset.range n, (diagAngle m ^ j).re := by
          have hconst : (n : ℝ) * (1 / 2 : ℝ) = ∑ _ ∈ Finset.range n, (1 / 2 : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          exact diagAngle_pow_re (by omega)
        have hdiv : ((m : ℝ) + 1) ≤ 2 * (n : ℝ) := by
          have : m + 1 ≤ 2 * n := by omega
          exact_mod_cast this
        calc (1 / 4 : ℝ) = ((2 * (n : ℝ))⁻¹) * ((n : ℝ) * (1 / 2)) := by
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp; ring
          _ ≤ ((m : ℝ) + 1)⁻¹ * ((n : ℝ) * (1 / 2)) :=
              mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hdiv) (by positivity)
          _ ≤ ((m : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range n, (diagAngle m ^ j).re :=
              mul_le_mul_of_nonneg_left hsum_re (by positivity)
      have hre_le : (1 / 4 : ℝ) ≤ ‖driftSumVec n m‖ :=
        hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      calc (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ ‖driftSumVec n m‖ ^ (2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) hre_le (by norm_num)
    have hcard : (Finset.Ico n (2 * n)).card = n := by simp; omega
    have hlow : (1 / 16 : ℝ) ≤ ∑ m ∈ Finset.Ico n (2 * n), ‖driftSumVec n m‖ ^ (2 : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc (1 / 16 : ℝ) ≤ (n : ℝ) * (1 / 16) := by nlinarith
        _ = ∑ _ ∈ Finset.Ico n (2 * n), (1 / 16 : ℝ) := by
            simp [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.Ico n (2 * n), ‖driftSumVec n m‖ ^ (2 : ℝ) :=
            Finset.sum_le_sum hterm
    calc (1 / 4 : ℝ) ^ (2 : ℝ) = 1 / 16 := by norm_num
      _ ≤ ∑ m ∈ Finset.Ico n (2 * n), ‖driftSumVec n m‖ ^ (2 : ℝ) := hlow
      _ ≤ ∑' m : ℕ, ‖driftSumVec n m‖ ^ (2 : ℝ) := hsum_part
  exact (Real.rpow_le_rpow_iff (by norm_num) (norm_nonneg _) hp).mp hsq

private lemma not_isRecurrentOperator_nonRecRestrictOp :
    ¬ IsRecurrentOperator nonRecRestrictOp := by
  intro hrec
  let p₀ : H2 × ℂ := (0, 1)
  obtain ⟨n, hn1, _, ⟨⟨h, t⟩, hp_ball, hpow_eq⟩, hres_ball⟩ :=
    hrec (Metric.ball p₀ (1 / 16)) Metric.isOpen_ball ⟨p₀, Metric.mem_ball_self (by norm_num)⟩
  rw [← hpow_eq, nonRecRestrictOp_pow_apply] at hres_ball
  rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hp_ball hres_ball
  have hh_lt : ‖h‖ < 1 / 16 := by
    have := (max_lt_iff.mp hp_ball).1
    simpa [p₀] using this
  have ht_sub : ‖t - 1‖ < 1 / 16 := by
    have := (max_lt_iff.mp hp_ball).2
    simpa [p₀] using this
  have ht_low : 15 / 16 < ‖t‖ := by
    have := norm_sub_norm_le (1 : ℂ) t
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hsum_lt : ‖(diagRotOp ^ n) h + t • driftSumVec n‖ < 1 / 16 := by
    have := (max_lt_iff.mp hres_ball).1
    simpa [p₀] using this
  have htw_le : ‖t‖ * ‖driftSumVec n‖ ≤
      ‖(diagRotOp ^ n) h + t • driftSumVec n‖ + ‖h‖ := by
    rw [← norm_smul, ← norm_diagRotOp_pow n h]
    calc ‖t • driftSumVec n‖
        = ‖((diagRotOp ^ n) h + t • driftSumVec n) - (diagRotOp ^ n) h‖ := by
            congr 1; abel
      _ ≤ ‖(diagRotOp ^ n) h + t • driftSumVec n‖ + ‖(diagRotOp ^ n) h‖ := norm_sub_le _ _
  have hlow : 15 / 64 < ‖t‖ * ‖driftSumVec n‖ := by
    have hw := norm_driftSumVec_ge hn1
    nlinarith
  linarith

end ModelOperators

section RecurrentExtensionConstruction

private noncomputable def denseRatComplexSeq : ℕ → ℂ :=
  let hsurj := exists_surjective_nat (ℚ × ℚ)
  let q₀ : ℕ → ℚ × ℚ := Classical.choose hsurj
  fun k ↦ ((q₀ (Nat.unpair k).1).1 : ℂ) + ((q₀ (Nat.unpair k).1).2 : ℂ) * Complex.I

private lemma denseRatComplexSeq_dense_infinitely_often (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r₀ : ℕ, ‖denseRatComplexSeq (Nat.pair r₀ 0) - z‖ < ε ∧
      ∀ K : ℕ, denseRatComplexSeq (Nat.pair r₀ K) = denseRatComplexSeq (Nat.pair r₀ 0) := by
  obtain ⟨a, ha⟩ := Rat.denseRange_cast.exists_dist_lt z.re (half_pos hε)
  obtain ⟨b, hb⟩ := Rat.denseRange_cast.exists_dist_lt z.im (half_pos hε)
  have hsurj := Classical.choose_spec (exists_surjective_nat (ℚ × ℚ))
  obtain ⟨r₀, hr₀⟩ := hsurj (a, b)
  refine ⟨r₀, ?_, fun K ↦ ?_⟩
  · have hq : denseRatComplexSeq (Nat.pair r₀ 0) = (a : ℂ) + (b : ℂ) * Complex.I := by
      dsimp [denseRatComplexSeq]; rw [Nat.unpair_pair, hr₀]
    rw [hq]
    have hdiff : ((a : ℂ) + (b : ℂ) * Complex.I) - z =
        (((a : ℝ) - z.re : ℝ) : ℂ) + (((b : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hdiff]
    calc ‖(((a : ℝ) - z.re : ℝ) : ℂ) + (((b : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((a : ℝ) - z.re : ℝ) : ℂ)‖ + ‖(((b : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ :=
            norm_add_le _ _
      _ = |(a : ℝ) - z.re| + |(b : ℝ) - z.im| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa [Real.dist_eq, abs_sub_comm] using ha)
            (by simpa [Real.dist_eq, abs_sub_comm] using hb)
      _ = ε := add_halves ε
  · dsimp [denseRatComplexSeq]; rw [Nat.unpair_pair, Nat.unpair_pair]

private lemma exists_kronecker_kill_step (k N : ℕ) (hN : 1 ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ m : Fin N,
      ‖diagAngle m ^ n - 1‖ ≤
        ‖diagAngle m - 1‖ / ((2 : ℝ) ^ k * (‖denseRatComplexSeq k‖ + 1)) := by
  let z : Fin N → ℂ := fun m ↦ diagAngle m
  obtain ⟨s, _, hs1, hlim⟩ := exists_strictMono_tendsto_pow_one z fun m ↦ norm_diagAngle m
  have hpos : ∀ m : Fin N,
      0 < ‖diagAngle m - 1‖ / ((2 : ℝ) ^ k * (‖denseRatComplexSeq k‖ + 1)) := fun m ↦ by
    have hm : 0 < ‖diagAngle m - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (diagAngle_ne_one m))
    positivity
  let δ : ℝ :=
    (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      fun m ↦ ‖diagAngle m - 1‖ / ((2 : ℝ) ^ k * (‖denseRatComplexSeq k‖ + 1))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact (Finset.lt_inf'_iff _).mpr fun m _ ↦ hpos m
  have hev : ∀ᶠ j : ℕ in atTop, ∀ m : Fin N, ‖z m ^ s j - 1‖ < δ := by
    have hev_all : ∀ m : Fin N, ∀ᶠ j : ℕ in atTop, ‖z m ^ s j - 1‖ < δ := fun m ↦
      (tendsto_iff_norm_sub_tendsto_zero.mp (hlim m)).eventually (gt_mem_nhds hδ_pos)
    exact Filter.eventually_all.mpr hev_all
  obtain ⟨j, hj⟩ := hev.exists
  refine ⟨s j, hs1 j, fun m ↦ ?_⟩
  have hm_le : δ ≤ ‖diagAngle m - 1‖ / ((2 : ℝ) ^ k * (‖denseRatComplexSeq k‖ + 1)) :=
    Finset.inf'_le _ (Finset.mem_univ m)
  exact (hj m).le.trans hm_le

private noncomputable def stepBlock (k : ℕ) (M_prev P_prev : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let c : ℕ := Nat.ceil (‖denseRatComplexSeq k‖)
  let N : ℕ := max (M_prev + 1) (max (k + 1) (4 ^ k * (c ^ 2 + 1) * (P_prev + 1) ^ 2 + 1))
  have hN : 1 ≤ N :=
    le_trans (Nat.succ_le_succ (Nat.zero_le k)) (le_trans (le_max_left _ _) (le_max_right _ _))
  let hkr := exists_kronecker_kill_step k N hN
  let n : ℕ := Classical.choose hkr
  let P_next : ℕ := P_prev + n
  let M : ℕ := max (N + 1) (4 ^ k * (c ^ 2 + 1) * (n + 1) ^ 2 + 1)
  (N, n, M, P_next)

private noncomputable def blockTuple : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => stepBlock 0 0 0
  | k + 1 =>
      let prev := blockTuple k
      stepBlock (k + 1) prev.2.2.1 prev.2.2.2

private noncomputable def blkN (k : ℕ) : ℕ := (blockTuple k).1
private noncomputable def blkExp (k : ℕ) : ℕ := (blockTuple k).2.1
private noncomputable def blkM (k : ℕ) : ℕ := (blockTuple k).2.2.1
private noncomputable def blkP (k : ℕ) : ℕ := (blockTuple k).2.2.2

private noncomputable def blkPrevP : ℕ → ℕ
  | 0 => 0
  | k + 1 => blkP k

private lemma blk_local (k : ℕ) :
    1 ≤ blkN k ∧ k + 1 ≤ blkN k ∧ blkN k < blkM k ∧ 1 ≤ blkExp k ∧
      (∀ m < blkN k,
        ‖diagAngle m ^ blkExp k - 1‖ ≤
          ‖diagAngle m - 1‖ / ((2 : ℝ) ^ k * (‖denseRatComplexSeq k‖ + 1))) ∧
      (4 ^ k * (Nat.ceil ‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkPrevP k + 1) ^ 2 ≤ blkN k) ∧
      (4 ^ k * (Nat.ceil ‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkExp k + 1) ^ 2 ≤ blkM k) ∧
      blkP k = blkPrevP k + blkExp k := by
  cases k with
  | zero =>
    dsimp [blkN, blkExp, blkM, blkP, blkPrevP, blockTuple, stepBlock]
    have hkr := Classical.choose_spec (exists_kronecker_kill_step 0
      (max 1 (max 1 (4 ^ 0 * (Nat.ceil ‖denseRatComplexSeq 0‖ ^ 2 + 1) * 1 ^ 2 + 1)))
      (le_max_left _ _))
    refine ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _), ?_, hkr.1,
      fun m hm ↦ hkr.2 ⟨m, hm⟩, ?_, ?_, rfl⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (Nat.le_succ _) (le_max_right _ _)
  | succ k =>
    dsimp [blkN, blkExp, blkM, blkP, blkPrevP, blockTuple, stepBlock]
    set N := max ((blockTuple k).2.2.1 + 1)
      (max (k + 1 + 1)
        (4 ^ (k + 1) * (Nat.ceil ‖denseRatComplexSeq (k + 1)‖ ^ 2 + 1) *
          ((blockTuple k).2.2.2 + 1) ^ 2 + 1))
    have hN : 1 ≤ N :=
      le_trans (Nat.succ_le_succ (Nat.zero_le (k + 1)))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hkr := Classical.choose_spec (exists_kronecker_kill_step (k + 1) N hN)
    refine ⟨hN, le_trans (le_max_left _ _) (le_max_right _ _), ?_, hkr.1,
      fun m hm ↦ hkr.2 ⟨m, hm⟩, ?_, ?_, rfl⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (Nat.le_succ _) (le_max_right _ _)

private lemma blkM_lt_blkN_succ (k : ℕ) : blkM k < blkN (k + 1) := by
  dsimp [blkM, blkN, blockTuple, stepBlock]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma blkM_lt_blkN_of_lt {a b : ℕ} (hab : a < b) : blkM a < blkN b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · exact (ih hlt).trans ((blk_local b).2.2.1.trans (blkM_lt_blkN_succ b))
    · exact blkM_lt_blkN_succ a

private lemma blkP_mono {a b : ℕ} (hab : a ≤ b) : blkP a ≤ blkP b := by
  induction b with
  | zero => obtain rfl := Nat.le_zero.mp hab; rfl
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (by
        have h := (blk_local (b + 1)).2.2.2.2.2.2.2
        change blkP b ≤ blkP (b + 1)
        dsimp [blkPrevP] at h; omega)
    · rfl

private lemma blkExp_le_blkPrevP_of_lt {k r : ℕ} (hkr : k < r) : blkExp k ≤ blkPrevP r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  dsimp [blkPrevP]
  have h1 : blkExp k ≤ blkP k := by
    have := (blk_local k).2.2.2.2.2.2.2
    omega
  exact h1.trans (blkP_mono (by omega))

private lemma blkN_real_bound (k : ℕ) :
    (4 : ℝ) ^ k * (‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkPrevP k + 1 : ℝ) ^ 2 ≤ (blkN k : ℝ) := by
  have hnat : (4 ^ k * (Nat.ceil ‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkPrevP k + 1) ^ 2 : ℕ) ≤
      blkN k := (blk_local k).2.2.2.2.2.1
  have hceil : ‖denseRatComplexSeq k‖ ≤ (Nat.ceil ‖denseRatComplexSeq k‖ : ℝ) := Nat.le_ceil _
  have hsq : ‖denseRatComplexSeq k‖ ^ 2 ≤ (Nat.ceil ‖denseRatComplexSeq k‖ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hceil 2
  calc (4 : ℝ) ^ k * (‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkPrevP k + 1 : ℝ) ^ 2
      ≤ (4 : ℝ) ^ k * ((Nat.ceil ‖denseRatComplexSeq k‖ : ℝ) ^ 2 + 1) *
          (blkPrevP k + 1 : ℝ) ^ 2 := by
        gcongr
    _ = ((4 ^ k * (Nat.ceil ‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkPrevP k + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ (blkN k : ℝ) := by exact_mod_cast hnat

private lemma blkM_real_bound (k : ℕ) :
    (4 : ℝ) ^ k * (‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkExp k + 1 : ℝ) ^ 2 ≤ (blkM k : ℝ) := by
  have hnat : (4 ^ k * (Nat.ceil ‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkExp k + 1) ^ 2 : ℕ) ≤
      blkM k := (blk_local k).2.2.2.2.2.2.1
  have hceil : ‖denseRatComplexSeq k‖ ≤ (Nat.ceil ‖denseRatComplexSeq k‖ : ℝ) := Nat.le_ceil _
  have hsq : ‖denseRatComplexSeq k‖ ^ 2 ≤ (Nat.ceil ‖denseRatComplexSeq k‖ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hceil 2
  calc (4 : ℝ) ^ k * (‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkExp k + 1 : ℝ) ^ 2
      ≤ (4 : ℝ) ^ k * ((Nat.ceil ‖denseRatComplexSeq k‖ : ℝ) ^ 2 + 1) *
          (blkExp k + 1 : ℝ) ^ 2 := by
        gcongr
    _ = ((4 ^ k * (Nat.ceil ‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkExp k + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ (blkM k : ℝ) := by exact_mod_cast hnat

private noncomputable def y0Fun (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    if blkN k ≤ m ∧ m < blkM k then -(denseRatComplexSeq k) * invShiftVec m else 0

private lemma y0Fun_of_mem {k m : ℕ} (hk1 : blkN k ≤ m) (hk2 : m < blkM k) :
    y0Fun m = -(denseRatComplexSeq k) * invShiftVec m := by
  dsimp [y0Fun]
  have hk_lt : k ∈ Finset.range (m + 1) := by
    have := (blk_local k).2.1
    rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single k]
  · simp [hk1, hk2]
  · intro k' _ hk'k
    rcases lt_or_gt_of_ne hk'k with hlt | hgt
    · have hM := blkM_lt_blkN_of_lt hlt
      have hnot : ¬ (blkN k' ≤ m ∧ m < blkM k') := fun h ↦ by omega
      simp [hnot]
    · have hM := blkM_lt_blkN_of_lt hgt
      have hnot : ¬ (blkN k' ≤ m ∧ m < blkM k') := fun h ↦ by omega
      simp [hnot]
  · intro hk_not; exact False.elim (hk_not hk_lt)

private lemma y0Fun_norm_sq_eq (L m : ℕ) (hm : m ∈ Finset.range L) :
    ‖y0Fun m‖ ^ (2 : ℝ) = ∑ k ∈ Finset.range L,
      if blkN k ≤ m ∧ m < blkM k then
        ‖denseRatComplexSeq k‖ ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ else 0 := by
  by_cases hex : ∃ k ∈ Finset.range L, blkN k ≤ m ∧ m < blkM k
  · obtain ⟨k, hkL, hk1, hk2⟩ := hex
    rw [y0Fun_of_mem hk1 hk2, Finset.sum_eq_single k]
    · simp only [hk1, hk2, and_self, ite_true, norm_neg, norm_mul, invShiftVec_apply,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ((m : ℝ) + 1)⁻¹)]
      rw [Real.rpow_two, mul_pow, inv_pow]
    · intro k' _ hk'k
      rcases lt_or_gt_of_ne hk'k with hlt | hgt
      · have := blkM_lt_blkN_of_lt hlt; simp [show ¬ (blkN k' ≤ m ∧ m < blkM k') by omega]
      · have := blkM_lt_blkN_of_lt hgt; simp [show ¬ (blkN k' ≤ m ∧ m < blkM k') by omega]
    · intro hk_not; exact False.elim (hk_not hkL)
  · push Not at hex
    have hy0 : y0Fun m = 0 := by
      dsimp [y0Fun]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkL : k ∈ Finset.range L := by
        rw [Finset.mem_range] at hk hm ⊢; omega
      have := hex k hkL
      simp [show ¬ (blkN k ≤ m ∧ m < blkM k) by omega]
    rw [hy0, norm_zero, Real.zero_rpow (by norm_num), Finset.sum_eq_zero]
    intro k hk
    have := hex k hk
    simp [show ¬ (blkN k ≤ m ∧ m < blkM k) by omega]

private lemma sum_Ico_y0Fun_block (k L : ℕ) :
    (∑ m ∈ Finset.range L, if blkN k ≤ m ∧ m < blkM k
      then ‖denseRatComplexSeq k‖ ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ else 0) ≤
        (1 / 4 : ℝ) ^ k * ((blkPrevP k + 1 : ℝ) ^ 2)⁻¹ := by
  have h1 : (∑ m ∈ Finset.range L, if blkN k ≤ m ∧ m < blkM k
      then ‖denseRatComplexSeq k‖ ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ else 0) ≤
      ∑ m ∈ Finset.Ico (blkN k) (blkM k), ‖denseRatComplexSeq k‖ ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun _ _ _ ↦ by positivity
    rw [Finset.mem_filter] at hm
    exact Finset.mem_Ico.mpr hm.2
  rw [← Finset.mul_sum] at h1
  have h2 := sum_Ico_inv_sq_lt_bound (blkN k) (blkM k) (blk_local k).1
  have h3 := blkN_real_bound k
  have hpos_den : 0 < (4 : ℝ) ^ k * ((blkPrevP k + 1 : ℝ) ^ 2) := by positivity
  have hinv_le : (blkN k : ℝ)⁻¹ ≤
      ((4 : ℝ) ^ k * (‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkPrevP k + 1 : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) h3
  calc (∑ m ∈ Finset.range L, if blkN k ≤ m ∧ m < blkM k
        then ‖denseRatComplexSeq k‖ ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ else 0)
      ≤ ‖denseRatComplexSeq k‖ ^ 2 * (blkN k : ℝ)⁻¹ :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ (‖denseRatComplexSeq k‖ ^ 2 + 1) *
          ((4 : ℝ) ^ k * (‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkPrevP k + 1 : ℝ) ^ 2)⁻¹ := by
          refine mul_le_mul (by linarith) hinv_le (by positivity) (by positivity)
    _ = (1 / 4 : ℝ) ^ k * ((blkPrevP k + 1 : ℝ) ^ 2)⁻¹ := by
          have hq : ‖denseRatComplexSeq k‖ ^ 2 + 1 ≠ 0 := by positivity
          rw [one_div, inv_pow]
          field_simp [hq]

private noncomputable def y0Vec : H2 :=
  ⟨y0Fun, by
    change Memℓp _ (2 : ℝ≥0∞)
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    refine summable_of_sum_range_le (c := 2) (fun _ ↦ by positivity) fun L ↦ ?_
    have heq : (∑ m ∈ Finset.range L, ‖y0Fun m‖ ^ (2 : ℝ)) =
        ∑ k ∈ Finset.range L, ∑ m ∈ Finset.range L,
          if blkN k ≤ m ∧ m < blkM k
            then ‖denseRatComplexSeq k‖ ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ else 0 := by
      calc (∑ m ∈ Finset.range L, ‖y0Fun m‖ ^ (2 : ℝ))
          = ∑ m ∈ Finset.range L, ∑ k ∈ Finset.range L,
              if blkN k ≤ m ∧ m < blkM k
                then ‖denseRatComplexSeq k‖ ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ else 0 :=
              Finset.sum_congr rfl fun m hm ↦ y0Fun_norm_sq_eq L m hm
        _ = _ := Finset.sum_comm
    rw [heq]
    have hsum_le : (∑ k ∈ Finset.range L, ∑ m ∈ Finset.range L,
        if blkN k ≤ m ∧ m < blkM k
          then ‖denseRatComplexSeq k‖ ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ else 0) ≤
        ∑ k ∈ Finset.range L, (1 / 4 : ℝ) ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hblk := sum_Ico_y0Fun_block k L
      have hle1 : ((blkPrevP k + 1 : ℝ) ^ 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (blkPrevP k)]))
      exact hblk.trans (mul_le_of_le_one_right (by positivity) hle1)
    have hgeom : ∑ k ∈ Finset.range L, (1 / 4 : ℝ) ^ k ≤ 2 := by
      have hts := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).sum_le_tsum (Finset.range L) fun _ _ ↦ by positivity
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hts
      linarith
    exact hsum_le.trans hgeom⟩

private lemma y0Vec_apply (m : ℕ) : y0Vec m = y0Fun m := rfl

private lemma y0Vec_tail_bound (k : ℕ) :
    (∑' m : ℕ, if blkM k ≤ m then ‖y0Vec m‖ ^ (2 : ℝ) else 0) ≤
      (blkExp k + 1 : ℝ)⁻¹ ^ 2 * (1 / 4 : ℝ) ^ k := by
  have hs_y := lp_summable_norm_sq y0Vec
  have hs_ite : Summable (fun m : ℕ ↦ if blkM k ≤ m then ‖y0Vec m‖ ^ (2 : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) hs_y
  refine hs_ite.tsum_le_of_sum_range_le fun L ↦ ?_
  have h1 : (∑ m ∈ Finset.range L, if blkM k ≤ m then ‖y0Vec m‖ ^ (2 : ℝ) else 0) =
      ∑ m ∈ Finset.range L, ∑ r ∈ Finset.Ico (k + 1) L,
        if blkN r ≤ m ∧ m < blkM r
          then ‖denseRatComplexSeq r‖ ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [y0Vec_apply, y0Fun_norm_sq_eq L m hm]
    split_ifs with hmM
    · rw [← Finset.sum_filter (s := Finset.range L),
        ← Finset.sum_filter (s := Finset.Ico (k + 1) L)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hrL, hrN, hrM⟩
        refine ⟨⟨?_, hrL⟩, hrN, hrM⟩
        by_contra hle
        have hM_le : blkM r ≤ blkM k := by
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (not_le.mp hle)) with rfl | hlt
          · exact le_rfl
          · exact (blkM_lt_blkN_of_lt hlt).le.trans (blk_local k).2.2.1.le
        omega
      · rintro ⟨⟨_, hrL⟩, hrN, hrM⟩; exact ⟨hrL, hrN, hrM⟩
    · rw [Finset.sum_eq_zero]; intro r hr
      rw [Finset.mem_Ico] at hr
      have hM_gt : blkM k < blkN r := blkM_lt_blkN_of_lt hr.1
      simp [show ¬ (blkN r ≤ m ∧ m < blkM r) by omega]
  rw [h1, Finset.sum_comm]
  have h2 : (∑ r ∈ Finset.Ico (k + 1) L, ∑ m ∈ Finset.range L,
      if blkN r ≤ m ∧ m < blkM r
        then ‖denseRatComplexSeq r‖ ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ else 0) ≤
      ∑ r ∈ Finset.Ico (k + 1) L, (blkExp k + 1 : ℝ)⁻¹ ^ 2 * (1 / 4 : ℝ) ^ r := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have hblk := sum_Ico_y0Fun_block r L
    have hexp_le : (blkExp k + 1 : ℝ) ≤ (blkPrevP r + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (blkExp_le_blkPrevP_of_lt hr.1)
    have hinv_le : ((blkPrevP r + 1 : ℝ) ^ 2)⁻¹ ≤ (blkExp k + 1 : ℝ)⁻¹ ^ 2 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hexp_le) 2
    calc (∑ m ∈ Finset.range L, if blkN r ≤ m ∧ m < blkM r
          then ‖denseRatComplexSeq r‖ ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ else 0)
        ≤ (1 / 4 : ℝ) ^ r * ((blkPrevP r + 1 : ℝ) ^ 2)⁻¹ := hblk
      _ ≤ (1 / 4 : ℝ) ^ r * (blkExp k + 1 : ℝ)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (blkExp k + 1 : ℝ)⁻¹ ^ 2 * (1 / 4 : ℝ) ^ r := mul_comm _ _
  have h3 : (∑ r ∈ Finset.Ico (k + 1) L, (blkExp k + 1 : ℝ)⁻¹ ^ 2 * (1 / 4 : ℝ) ^ r) ≤
      (blkExp k + 1 : ℝ)⁻¹ ^ 2 * (1 / 4 : ℝ) ^ k := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs_geom : Summable fun r : ℕ ↦ (1 / 4 : ℝ) ^ r :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsub : (∑ r ∈ Finset.Ico (k + 1) L, (1 / 4 : ℝ) ^ r) ≤
        ∑' r : ℕ, (1 / 4 : ℝ) ^ (r + (k + 1)) := by
      have hshift : (∑ r ∈ Finset.Ico (k + 1) L, (1 / 4 : ℝ) ^ r) =
          ∑ r ∈ Finset.range (L - (k + 1)), (1 / 4 : ℝ) ^ (r + (k + 1)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [add_comm (k + 1) r]
      rw [hshift]
      exact ((summable_nat_add_iff (k + 1)).mpr hs_geom).sum_le_tsum _ fun _ _ ↦ by positivity
    have htsum_eq : (∑' r : ℕ, (1 / 4 : ℝ) ^ (r + (k + 1))) =
        (1 / 4 : ℝ) ^ (k + 1) * (4 / 3) := by
      have hpow : (fun r : ℕ ↦ (1 / 4 : ℝ) ^ (r + (k + 1))) =
          fun r : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ r := by
        ext r; rw [pow_add, mul_comm]
      rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have htail_le : (1 / 4 : ℝ) ^ (k + 1) * (4 / 3) ≤ (1 / 4 : ℝ) ^ k := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]
    exact hsub.trans (htsum_eq ▸ htail_le)
  exact h2.trans h3

private lemma invShiftVec_tail_bound (k : ℕ) :
    (∑' m : ℕ, if blkM k ≤ m then ‖invShiftVec m‖ ^ (2 : ℝ) else 0) ≤
      (‖denseRatComplexSeq k‖ ^ 2 + 1)⁻¹ * (blkExp k + 1 : ℝ)⁻¹ ^ 2 * (1 / 4 : ℝ) ^ k := by
  have hs_v := lp_summable_norm_sq invShiftVec
  have hs_ite : Summable (fun m : ℕ ↦ if blkM k ≤ m then ‖invShiftVec m‖ ^ (2 : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) hs_v
  refine hs_ite.tsum_le_of_sum_range_le fun L ↦ ?_
  have h1' : (∑ m ∈ Finset.range L, if blkM k ≤ m then ‖invShiftVec m‖ ^ (2 : ℝ) else 0) ≤
      (blkM k : ℝ)⁻¹ := by
    have hcongr : (∑ m ∈ Finset.range L, if blkM k ≤ m then ‖invShiftVec m‖ ^ (2 : ℝ) else 0) =
        ∑ m ∈ (Finset.range L).filter (fun m ↦ blkM k ≤ m), (((m : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [invShiftVec_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.rpow_two, inv_pow]
    rw [hcongr]
    have hsub : (Finset.range L).filter (fun m ↦ blkM k ≤ m) ⊆ Finset.Ico (blkM k) L := by
      intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
      exact Finset.mem_Ico.mpr ⟨hm.2, hm.1⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_Ico_inv_sq_lt_bound (blkM k) L ((blk_local k).1.trans (blk_local k).2.2.1.le))
  have hM_pos : (0 : ℝ) < (4 : ℝ) ^ k * (‖denseRatComplexSeq k‖ ^ 2 + 1) * (blkExp k + 1 : ℝ) ^ 2 :=
    by positivity
  have hinv := inv_anti₀ hM_pos (blkM_real_bound k)
  refine h1'.trans (hinv.trans_eq ?_)
  rw [one_div, inv_pow, mul_inv, mul_inv, inv_pow]
  ring

private noncomputable def modelS : (ℂ × (H2 × ℂ)) →L[ℂ] (ℂ × (H2 × ℂ)) :=
  (ContinuousLinearMap.fst ℂ ℂ (H2 × ℂ)).prod
    ((diagRotOp.comp (ContinuousLinearMap.fst ℂ H2 ℂ ∘L
        ContinuousLinearMap.snd ℂ ℂ (H2 × ℂ)) +
      (ContinuousLinearMap.fst ℂ ℂ (H2 × ℂ)).smulRight y0Vec +
      (ContinuousLinearMap.snd ℂ H2 ℂ ∘L ContinuousLinearMap.snd ℂ ℂ (H2 × ℂ)).smulRight
        invShiftVec).prod
      (ContinuousLinearMap.snd ℂ H2 ℂ ∘L ContinuousLinearMap.snd ℂ ℂ (H2 × ℂ)))

private lemma modelS_apply (c : ℂ) (h : H2) (t : ℂ) :
    modelS (c, h, t) = (c, diagRotOp h + c • y0Vec + t • invShiftVec, t) :=
  rfl

private lemma modelS_pow_apply (n : ℕ) (c : ℂ) (h : H2) (t : ℂ) :
    (modelS ^ n) (c, h, t) =
      (c, (diagRotOp ^ n) h + ∑ j ∈ Finset.range n, (diagRotOp ^ j) (c • y0Vec + t • invShiftVec),
        t) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, modelS_apply]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    rw [pow_succ', mul_apply_eq_comp, map_add, map_sum, Finset.sum_range_succ']
    have hcongr :
        (∑ j ∈ Finset.range k, diagRotOp ((diagRotOp ^ j) (c • y0Vec + t • invShiftVec))) =
        ∑ j ∈ Finset.range k, (diagRotOp ^ (1 + j)) (c • y0Vec + t • invShiftVec) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm 1 j, pow_succ', mul_apply_eq_comp]
    rw [hcongr, pow_zero, one_apply_eq_self]
    abel_nf

private lemma exists_finSupp_lp_dist_lt (h₀ : H2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₀ : ℕ) (h : H2), ‖h - h₀‖ < ε ∧ ∀ m : ℕ, K₀ ≤ m → h m = 0 := by
  have hs := lp_summable_norm_sq h₀
  have htail : Tendsto (fun K : ℕ ↦ ∑' m : ℕ, ‖h₀ (m + K)‖ ^ (2 : ℝ)) atTop (nhds 0) := by
    have heq : (fun K : ℕ ↦ ∑' m : ℕ, ‖h₀ (m + K)‖ ^ (2 : ℝ)) =
        fun K : ℕ ↦ (∑' m : ℕ, ‖h₀ m‖ ^ (2 : ℝ)) - ∑ m ∈ Finset.range K, ‖h₀ m‖ ^ (2 : ℝ) := by
      ext K; linarith [hs.sum_add_tsum_nat_add K]
    rw [heq]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' m : ℕ, ‖h₀ m‖ ^ (2 : ℝ))).sub hs.hasSum.tendsto_sum_nat
  obtain ⟨K₀, hK₀⟩ :=
    (htail.eventually (gt_mem_nhds (by positivity : 0 < (ε / 2) ^ (2 : ℝ)))).exists
  let h : H2 := ⟨fun m ↦ if m < K₀ then h₀ m else 0, by
    change Memℓp _ (2 : ℝ≥0∞)
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    refine summable_of_ne_finset_zero (s := Finset.range K₀) fun m hm ↦ ?_
    have : ¬ m < K₀ := fun hlt ↦ hm (Finset.mem_range.mpr hlt)
    simp [this]⟩
  refine ⟨K₀, h, ?_, fun m hm ↦ by simp [h, show ¬ m < K₀ by omega]⟩
  have hsq : ‖h - h₀‖ ^ (2 : ℝ) ≤ (ε / 2) ^ (2 : ℝ) := by
    rw [lp_norm_sq_eq_tsum]
    have hsplit := (lp_summable_norm_sq (h - h₀)).sum_add_tsum_nat_add K₀
    have hzero : ∑ m ∈ Finset.range K₀, ‖(h - h₀) m‖ ^ (2 : ℝ) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply]
        have hm' : m < K₀ := Finset.mem_range.mp hm
        simp [h, hm']
    have hcongr : (∑' m : ℕ, ‖(h - h₀) (m + K₀)‖ ^ (2 : ℝ)) =
        ∑' m : ℕ, ‖h₀ (m + K₀)‖ ^ (2 : ℝ) := tsum_congr fun m ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply]
      have hnot : ¬ m + K₀ < K₀ := by omega
      simp [h, hnot]
    rw [hzero, zero_add, hcongr] at hsplit
    linarith [hK₀.le]
  have hle : ‖h - h₀‖ ≤ ε / 2 :=
    (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) (by norm_num : (0 : ℝ) < 2)).mp hsq
  linarith

private lemma geom_sum_div_eq {z : ℂ} (hz : z ≠ 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, z ^ j) = (z ^ n - 1) / (z - 1) := by
  have h := mul_geom_sum z n
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact h)

private lemma isRecurrentOperator_modelS : IsRecurrentOperator modelS := by
  intro U hU ⟨⟨c₀, h₀, t₀⟩, hp₀U⟩
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hU (c₀, h₀, t₀) hp₀U
  let c : ℂ := if c₀ = 0 then (((r / 4 : ℝ) : ℂ)) else c₀
  have hc_ne : c ≠ 0 := by
    by_cases hc₀ : c₀ = 0 <;> simp [c, hc₀, hr.ne']
  have hc_dist : ‖c - c₀‖ < r / 2 := by
    by_cases hc₀ : c₀ = 0
    · dsimp only [c]
      rw [hc₀]
      simp only [↓reduceIte, sub_zero, Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity)]
      linarith
    · have hc_eq : c = c₀ := ite_eq_right_iff.mpr fun h ↦ False.elim (hc₀ h)
      rw [hc_eq, sub_self, norm_zero]
      exact half_pos hr
  obtain ⟨K₀, h, hh_dist, hh_supp⟩ := exists_finSupp_lp_dist_lt h₀ (half_pos hr)
  obtain ⟨r₀, hq_dist, hq_const⟩ :=
    denseRatComplexSeq_dense_infinitely_often (t₀ / c) ((r / 2) / ‖c‖)
      (div_pos (half_pos hr) (norm_pos_iff.mpr hc_ne))
  let q : ℂ := denseRatComplexSeq (Nat.pair r₀ 0)
  let t : ℂ := c * q
  have ht_dist : ‖t - t₀‖ < r / 2 := by
    calc ‖c * q - t₀‖ = ‖c * (q - t₀ / c)‖ := by field_simp [hc_ne]
      _ = ‖c‖ * ‖q - t₀ / c‖ := norm_mul _ _
      _ < ‖c‖ * ((r / 2) / ‖c‖) := mul_lt_mul_of_pos_left hq_dist (norm_pos_iff.mpr hc_ne)
      _ = r / 2 := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hc_ne)
  have hp_mem : (c, h, t) ∈ Metric.ball (c₀, h₀, t₀) (r / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, max_lt_iff]
    exact ⟨hc_dist, hh_dist, ht_dist⟩
  let hC1 : ℝ := ‖c‖ * Real.sqrt (2 * (‖y0Vec‖ ^ (2 : ℝ) + ‖invShiftVec‖ ^ (2 : ℝ) + 4)) +
    2 * ‖h‖ + 1
  have hC1_pos : 0 < hC1 := by positivity
  let K : ℕ := max K₀ (Nat.ceil (4 * hC1 / r) + 1)
  let k : ℕ := Nat.pair r₀ K
  have hk_ge : K ≤ k := Nat.right_le_pair r₀ K
  have hqk : denseRatComplexSeq k = q := hq_const K
  have hK0_lt_N : K₀ ≤ blkN k := by
    have h1 := (blk_local k).2.1
    omega
  have h2pow_gt : 4 * hC1 / r < (2 : ℝ) ^ k := by
    have hk_ge_ceil : 4 * hC1 / r ≤ (k : ℝ) := by
      have hle : Nat.ceil (4 * hC1 / r) ≤ k :=
        le_trans (le_trans (Nat.le_succ _) (le_max_right _ _)) hk_ge
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have hpow_ge : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  let n : ℕ := blkExp k
  have hn1 : 1 ≤ n := (blk_local k).2.2.2.1
  let w : H2 := ∑ j ∈ Finset.range n, (diagRotOp ^ j) (y0Vec + q • invShiftVec)
  have hdiff_coord : ‖(diagRotOp ^ n) h - h‖ ≤ (2 / (2 : ℝ) ^ k) * ‖h‖ := by
    have hsq : ‖(diagRotOp ^ n) h - h‖ ^ (2 : ℝ) ≤ ((2 / (2 : ℝ) ^ k) * ‖h‖) ^ (2 : ℝ) := by
      rw [lp_norm_sq_eq_tsum, Real.mul_rpow (by positivity) (norm_nonneg _), lp_norm_sq_eq_tsum,
        ← tsum_mul_left]
      refine (lp_summable_norm_sq ((diagRotOp ^ n) h - h)).tsum_le_tsum (fun m ↦ ?_)
        ((lp_summable_norm_sq h).mul_left ((2 / (2 : ℝ) ^ k) ^ (2 : ℝ)))
      rw [lp.coeFn_sub, Pi.sub_apply, diagRotOp_pow_apply]
      by_cases hmN : m < blkN k
      · rw [show diagAngle m ^ n * h m - h m = (diagAngle m ^ n - 1) * h m by ring,
          norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hkr := (blk_local k).2.2.2.2.1 m hmN
        have hdm_le : ‖diagAngle m - 1‖ ≤ 2 := by
          calc ‖diagAngle m - 1‖ ≤ ‖diagAngle m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_diagAngle, norm_one]; norm_num
        have hle2 : ‖diagAngle m ^ n - 1‖ ≤ 2 / (2 : ℝ) ^ k := by
          refine hkr.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc ‖diagAngle m - 1‖ * (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_right hdm_le (by positivity)
            _ ≤ 2 * ((2 : ℝ) ^ k * (‖denseRatComplexSeq k‖ + 1)) := by
                nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k,
                  norm_nonneg (denseRatComplexSeq k)]
        exact Real.rpow_le_rpow (norm_nonneg _) hle2 (by norm_num)
      · have hmK₀ : K₀ ≤ m := hK0_lt_N.trans (not_lt.mp hmN)
        rw [hh_supp m hmK₀, mul_zero, sub_zero, norm_zero, Real.zero_rpow (by norm_num)]
        positivity
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) (by norm_num : (0 : ℝ) < 2)).mp hsq
  have hw_sq : ‖w‖ ^ (2 : ℝ) ≤
      (2 * (‖y0Vec‖ ^ (2 : ℝ) + ‖invShiftVec‖ ^ (2 : ℝ) + 4)) * ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) := by
    rw [lp_norm_sq_eq_tsum]
    have hw_coord : ∀ m : ℕ, w m = (∑ j ∈ Finset.range n, diagAngle m ^ j) *
        (y0Vec m + q * invShiftVec m) := fun m ↦ by
      dsimp [w]; rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [diagRotOp_pow_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul]
    have hw_head : ∀ m : ℕ, m < blkN k →
        ‖w m‖ ^ (2 : ℝ) ≤
          2 * ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) * (‖y0Vec m‖ ^ (2 : ℝ) + ‖invShiftVec m‖ ^ (2 : ℝ)) := by
      intro m hmN
      have hgeom := geom_sum_div_eq (diagAngle_ne_one m) n
      have hrat : ‖∑ j ∈ Finset.range n, diagAngle m ^ j‖ ≤
          (2 : ℝ)⁻¹ ^ k * (‖q‖ + 1)⁻¹ := by
        rw [hgeom, norm_div]
        have hkr := (blk_local k).2.2.2.2.1 m hmN
        rw [hqk] at hkr
        have hpos_d : 0 < ‖diagAngle m - 1‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (diagAngle_ne_one m))
        rw [div_le_iff₀ hpos_d]
        calc ‖diagAngle m ^ n - 1‖ ≤ ‖diagAngle m - 1‖ / ((2 : ℝ) ^ k * (‖q‖ + 1)) := hkr
          _ = ((2 : ℝ)⁻¹ ^ k * (‖q‖ + 1)⁻¹) * ‖diagAngle m - 1‖ := by
              rw [div_eq_mul_inv, mul_inv, inv_pow]; ring
      have hterm_le : ‖y0Vec m + q * invShiftVec m‖ ≤
          (‖q‖ + 1) * (‖y0Vec m‖ + ‖invShiftVec m‖) := by
        calc ‖y0Vec m + q * invShiftVec m‖ ≤ ‖y0Vec m‖ + ‖q‖ * ‖invShiftVec m‖ := by
              simpa only [norm_mul] using norm_add_le (y0Vec m) (q * invShiftVec m)
          _ ≤ (‖q‖ + 1) * ‖y0Vec m‖ + (‖q‖ + 1) * ‖invShiftVec m‖ := by
              nlinarith [norm_nonneg (y0Vec m), norm_nonneg (invShiftVec m), norm_nonneg q]
          _ = (‖q‖ + 1) * (‖y0Vec m‖ + ‖invShiftVec m‖) := by ring
      have hw_m : ‖w m‖ ≤ (1 / 2 : ℝ) ^ k * (‖y0Vec m‖ + ‖invShiftVec m‖) := by
        rw [hw_coord m, norm_mul]
        calc ‖∑ j ∈ Finset.range n, diagAngle m ^ j‖ * ‖y0Vec m + q * invShiftVec m‖
            ≤ ((2 : ℝ)⁻¹ ^ k * (‖q‖ + 1)⁻¹) * ((‖q‖ + 1) * (‖y0Vec m‖ + ‖invShiftVec m‖)) :=
                mul_le_mul hrat hterm_le (norm_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) ^ k * (‖y0Vec m‖ + ‖invShiftVec m‖) := by
              have hq1 : ‖q‖ + 1 ≠ 0 := by positivity
              rw [one_div]; field_simp [hq1]
      have hsq2 : (‖y0Vec m‖ + ‖invShiftVec m‖) ^ 2 ≤
          2 * (‖y0Vec m‖ ^ (2 : ℝ) + ‖invShiftVec m‖ ^ (2 : ℝ)) := by
        have h1 : 0 ≤ (‖y0Vec m‖ - ‖invShiftVec m‖) ^ 2 := sq_nonneg _
        have hsqa : ‖y0Vec m‖ ^ (2 : ℝ) = ‖y0Vec m‖ ^ (2 : ℕ) := Real.rpow_two _
        have hsqb : ‖invShiftVec m‖ ^ (2 : ℝ) = ‖invShiftVec m‖ ^ (2 : ℕ) := Real.rpow_two _
        rw [hsqa, hsqb]; nlinarith
      calc ‖w m‖ ^ (2 : ℝ) = ‖w m‖ ^ (2 : ℕ) := Real.rpow_two _
        _ ≤ ((1 / 2 : ℝ) ^ k * (‖y0Vec m‖ + ‖invShiftVec m‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hw_m 2
        _ = ((1 / 2 : ℝ) ^ k) ^ 2 * (‖y0Vec m‖ + ‖invShiftVec m‖) ^ 2 := by ring
        _ ≤ ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) *
              (2 * (‖y0Vec m‖ ^ (2 : ℝ) + ‖invShiftVec m‖ ^ (2 : ℝ))) := by
            rw [Real.rpow_two]
            exact mul_le_mul_of_nonneg_left hsq2 (by positivity)
        _ = 2 * ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) *
              (‖y0Vec m‖ ^ (2 : ℝ) + ‖invShiftVec m‖ ^ (2 : ℝ)) := by
            ring
    have hw_mid : ∀ m : ℕ, blkN k ≤ m → m < blkM k → ‖w m‖ ^ (2 : ℝ) = 0 := fun m hm1 hm2 ↦ by
      rw [hw_coord m, y0Vec_apply, y0Fun_of_mem hm1 hm2, hqk]
      simp
    have hw_tail : ∀ m : ℕ, blkM k ≤ m →
        ‖w m‖ ^ (2 : ℝ) ≤
          2 * (n : ℝ) ^ 2 * (‖y0Vec m‖ ^ (2 : ℝ) + ‖q‖ ^ 2 * ‖invShiftVec m‖ ^ (2 : ℝ)) := by
      intro m _
      have hgeom_norm : ‖∑ j ∈ Finset.range n, diagAngle m ^ j‖ ≤ (n : ℝ) := by
        calc ‖∑ j ∈ Finset.range n, diagAngle m ^ j‖
            ≤ ∑ j ∈ Finset.range n, ‖diagAngle m ^ j‖ := norm_sum_le _ _
          _ = ∑ _ ∈ Finset.range n, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_pow, norm_diagAngle, one_pow]
          _ = (n : ℝ) := by simp
      have hw_m : ‖w m‖ ≤ (n : ℝ) * (‖y0Vec m‖ + ‖q‖ * ‖invShiftVec m‖) := by
        rw [hw_coord m, norm_mul]
        refine mul_le_mul hgeom_norm ?_ (norm_nonneg _) (by positivity)
        simpa only [norm_mul] using norm_add_le (y0Vec m) (q * invShiftVec m)
      have hsq2 : (‖y0Vec m‖ + ‖q‖ * ‖invShiftVec m‖) ^ 2 ≤
          2 * (‖y0Vec m‖ ^ (2 : ℝ) + ‖q‖ ^ 2 * ‖invShiftVec m‖ ^ (2 : ℝ)) := by
        have h1 : 0 ≤ (‖y0Vec m‖ - ‖q‖ * ‖invShiftVec m‖) ^ 2 := sq_nonneg _
        have hsqa : ‖y0Vec m‖ ^ (2 : ℝ) = ‖y0Vec m‖ ^ (2 : ℕ) := Real.rpow_two _
        have hsqb : ‖invShiftVec m‖ ^ (2 : ℝ) = ‖invShiftVec m‖ ^ (2 : ℕ) := Real.rpow_two _
        rw [hsqa, hsqb]; nlinarith
      calc ‖w m‖ ^ (2 : ℝ) = ‖w m‖ ^ (2 : ℕ) := Real.rpow_two _
        _ ≤ ((n : ℝ) * (‖y0Vec m‖ + ‖q‖ * ‖invShiftVec m‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hw_m 2
        _ = (n : ℝ) ^ 2 * (‖y0Vec m‖ + ‖q‖ * ‖invShiftVec m‖) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ 2 * (2 * (‖y0Vec m‖ ^ (2 : ℝ) + ‖q‖ ^ 2 * ‖invShiftVec m‖ ^ (2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq2 (by positivity)
        _ = 2 * (n : ℝ) ^ 2 * (‖y0Vec m‖ ^ (2 : ℝ) + ‖q‖ ^ 2 * ‖invShiftVec m‖ ^ (2 : ℝ)) := by
            ring
    let headF : ℕ → ℝ := fun m ↦
      2 * ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) * (‖y0Vec m‖ ^ (2 : ℝ) + ‖invShiftVec m‖ ^ (2 : ℝ))
    let tailF : ℕ → ℝ := fun m ↦
      if blkM k ≤ m then
        2 * (n : ℝ) ^ 2 * (‖y0Vec m‖ ^ (2 : ℝ) + ‖q‖ ^ 2 * ‖invShiftVec m‖ ^ (2 : ℝ)) else 0
    have hs_y := lp_summable_norm_sq y0Vec
    have hs_v := lp_summable_norm_sq invShiftVec
    have hs_head : Summable headF := (hs_y.add hs_v).mul_left _
    have hs_y_tail : Summable fun m : ℕ ↦ if blkM k ≤ m then ‖y0Vec m‖ ^ (2 : ℝ) else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) hs_y
    have hs_v_tail : Summable fun m : ℕ ↦ if blkM k ≤ m then ‖invShiftVec m‖ ^ (2 : ℝ) else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) hs_v
    have hs_tail : Summable tailF := by
      have heq : tailF = fun m ↦ 2 * (n : ℝ) ^ 2 *
          ((if blkM k ≤ m then ‖y0Vec m‖ ^ (2 : ℝ) else 0) +
            ‖q‖ ^ 2 * (if blkM k ≤ m then ‖invShiftVec m‖ ^ (2 : ℝ) else 0)) := by
        ext m; dsimp [tailF]; split_ifs <;> ring
      rw [heq]; exact (hs_y_tail.add (hs_v_tail.mul_left _)).mul_left _
    have hpt_le : ∀ m : ℕ, ‖w m‖ ^ (2 : ℝ) ≤ headF m + tailF m := fun m ↦ by
      by_cases hmN : m < blkN k
      · have hnot : ¬ blkM k ≤ m := by have := (blk_local k).2.2.1; omega
        have htail0 : tailF m = 0 := by simp [tailF, hnot]
        rw [htail0, add_zero]; exact hw_head m hmN
      · by_cases hmM : m < blkM k
        · rw [hw_mid m (not_lt.mp hmN) hmM]
          have : 0 ≤ headF m := by dsimp [headF]; positivity
          have : 0 ≤ tailF m := by dsimp [tailF]; split_ifs <;> positivity
          linarith
        · have hmM' : blkM k ≤ m := not_lt.mp hmM
          have hhead_nonneg : 0 ≤ headF m := by dsimp [headF]; positivity
          have htail_eq : tailF m =
              2 * (n : ℝ) ^ 2 * (‖y0Vec m‖ ^ (2 : ℝ) + ‖q‖ ^ 2 * ‖invShiftVec m‖ ^ (2 : ℝ)) := by
            simp [tailF, hmM']
          linarith [hw_tail m hmM']
    have htsum_le : (∑' m : ℕ, ‖w m‖ ^ (2 : ℝ)) ≤ (∑' m : ℕ, headF m) + (∑' m : ℕ, tailF m) :=
      ((lp_summable_norm_sq w).tsum_le_tsum hpt_le (hs_head.add hs_tail)).trans_eq
        (hs_head.tsum_add hs_tail)
    have hhead_tsum : (∑' m : ℕ, headF m) =
        2 * ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) * (‖y0Vec‖ ^ (2 : ℝ) + ‖invShiftVec‖ ^ (2 : ℝ)) := by
      dsimp [headF]; rw [tsum_mul_left, hs_y.tsum_add hs_v, ← lp_norm_sq_eq_tsum,
        ← lp_norm_sq_eq_tsum]
    have htail_tsum : (∑' m : ℕ, tailF m) ≤ 4 * ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) := by
      have heq : (∑' m : ℕ, tailF m) = 2 * (n : ℝ) ^ 2 *
          ((∑' m : ℕ, if blkM k ≤ m then ‖y0Vec m‖ ^ (2 : ℝ) else 0) +
            ‖q‖ ^ 2 * (∑' m : ℕ, if blkM k ≤ m then ‖invShiftVec m‖ ^ (2 : ℝ) else 0)) := by
        have hcongr : tailF = fun m ↦ 2 * (n : ℝ) ^ 2 *
            ((if blkM k ≤ m then ‖y0Vec m‖ ^ (2 : ℝ) else 0) +
              ‖q‖ ^ 2 * (if blkM k ≤ m then ‖invShiftVec m‖ ^ (2 : ℝ) else 0)) := by
          ext m; dsimp [tailF]; split_ifs <;> ring
        rw [hcongr, tsum_mul_left, hs_y_tail.tsum_add (hs_v_tail.mul_left _), tsum_mul_left]
      rw [heq]
      have hy_t := y0Vec_tail_bound k
      have hv_t := invShiftVec_tail_bound k
      rw [hqk] at hv_t
      have hfactor : (n : ℝ) ^ 2 * (n + 1 : ℝ)⁻¹ ^ 2 ≤ 1 := by
        have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [← mul_pow, inv_eq_one_div, mul_one_div, div_pow, div_le_one (by positivity)]
        exact pow_le_pow_left₀ (by positivity) hle 2
      have hq_le : ‖q‖ ^ 2 * (‖q‖ ^ 2 + 1)⁻¹ ≤ 1 := by
        rw [inv_eq_one_div, mul_one_div, div_le_one (by positivity)]; linarith
      have hpow_half : ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) = (1 / 4 : ℝ) ^ k := by
        rw [Real.rpow_two, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have h1_bound : (n : ℝ) ^ 2 *
          ((∑' m : ℕ, if blkM k ≤ m then ‖y0Vec m‖ ^ (2 : ℝ) else 0) +
            ‖q‖ ^ 2 * (∑' m : ℕ, if blkM k ≤ m then ‖invShiftVec m‖ ^ (2 : ℝ) else 0)) ≤
          2 * (1 / 4 : ℝ) ^ k := by
        calc (n : ℝ) ^ 2 *
            ((∑' m : ℕ, if blkM k ≤ m then ‖y0Vec m‖ ^ (2 : ℝ) else 0) +
              ‖q‖ ^ 2 * (∑' m : ℕ, if blkM k ≤ m then ‖invShiftVec m‖ ^ (2 : ℝ) else 0))
            ≤ (n : ℝ) ^ 2 * ((n + 1 : ℝ)⁻¹ ^ 2 * (1 / 4 : ℝ) ^ k +
                ‖q‖ ^ 2 * ((‖q‖ ^ 2 + 1)⁻¹ * (n + 1 : ℝ)⁻¹ ^ 2 * (1 / 4 : ℝ) ^ k)) := by
              gcongr
          _ = ((n : ℝ) ^ 2 * (n + 1 : ℝ)⁻¹ ^ 2) * (1 / 4 : ℝ) ^ k *
                (1 + ‖q‖ ^ 2 * (‖q‖ ^ 2 + 1)⁻¹) := by ring
          _ ≤ 1 * (1 / 4 : ℝ) ^ k * (1 + 1) := by
              gcongr
          _ = 2 * (1 / 4 : ℝ) ^ k := by ring
      rw [hpow_half]; linarith
    calc (∑' m : ℕ, ‖w m‖ ^ (2 : ℝ)) ≤ (∑' m : ℕ, headF m) + (∑' m : ℕ, tailF m) := htsum_le
      _ ≤ 2 * ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) * (‖y0Vec‖ ^ (2 : ℝ) + ‖invShiftVec‖ ^ (2 : ℝ)) +
            4 * ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) := add_le_add hhead_tsum.le htail_tsum
      _ ≤ (2 * (‖y0Vec‖ ^ (2 : ℝ) + ‖invShiftVec‖ ^ (2 : ℝ) + 4)) *
            ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k) 2]
  have hw_norm : ‖w‖ ≤
      Real.sqrt (2 * (‖y0Vec‖ ^ (2 : ℝ) + ‖invShiftVec‖ ^ (2 : ℝ) + 4)) * (1 / 2 : ℝ) ^ k := by
    have hsqrt : ‖w‖ = Real.sqrt (‖w‖ ^ (2 : ℝ)) := by
      rw [Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt]
    calc Real.sqrt (‖w‖ ^ (2 : ℝ))
        ≤ Real.sqrt ((2 * (‖y0Vec‖ ^ (2 : ℝ) + ‖invShiftVec‖ ^ (2 : ℝ) + 4)) *
            ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ)) := Real.sqrt_le_sqrt hw_sq
      _ = Real.sqrt (2 * (‖y0Vec‖ ^ (2 : ℝ) + ‖invShiftVec‖ ^ (2 : ℝ) + 4)) *
            Real.sqrt (((1 / 2 : ℝ) ^ k) ^ (2 : ℝ)) := Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (2 * (‖y0Vec‖ ^ (2 : ℝ) + ‖invShiftVec‖ ^ (2 : ℝ) + 4)) * (1 / 2 : ℝ) ^ k := by
          rw [Real.rpow_two ((1 / 2 : ℝ) ^ k), Real.sqrt_sq (by positivity)]
  have hS_dist : ‖(modelS ^ n) (c, h, t) - (c, h, t)‖ < r / 2 := by
    rw [modelS_pow_apply, Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_lt_iff, half_pos hr, true_and,
      and_true]
    have hdiff_eq : ((diagRotOp ^ n) h +
          ∑ j ∈ Finset.range n, (diagRotOp ^ j) (c • y0Vec + t • invShiftVec)) - h =
        ((diagRotOp ^ n) h - h) + c • w := by
      have hcw : ∑ j ∈ Finset.range n, (diagRotOp ^ j) (c • y0Vec + t • invShiftVec) = c • w := by
        dsimp [w]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← map_smul]; congr 1
        simp only [t, smul_add, smul_smul]
      rw [hcw]; abel
    rw [hdiff_eq]
    calc ‖((diagRotOp ^ n) h - h) + c • w‖ ≤ ‖(diagRotOp ^ n) h - h‖ + ‖c‖ * ‖w‖ := by
          simpa only [norm_smul] using norm_add_le ((diagRotOp ^ n) h - h) (c • w)
      _ ≤ (2 / (2 : ℝ) ^ k) * ‖h‖ +
            ‖c‖ * (Real.sqrt (2 * (‖y0Vec‖ ^ (2 : ℝ) + ‖invShiftVec‖ ^ (2 : ℝ) + 4)) *
              (1 / 2 : ℝ) ^ k) := add_le_add hdiff_coord (mul_le_mul_of_nonneg_left hw_norm
                (norm_nonneg _))
      _ ≤ hC1 / (2 : ℝ) ^ k := by
          dsimp [hC1]
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          rw [le_div_iff₀ hpow_pos, one_div, inv_pow, add_mul, mul_comm (2 / (2 : ℝ) ^ k) ‖h‖,
            mul_assoc ‖h‖, div_mul_cancel₀ _ hpow_pos.ne', mul_assoc ‖c‖,
            mul_assoc (Real.sqrt _), inv_mul_cancel₀ hpow_pos.ne', mul_one]
          linarith
      _ < r / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have hmul := (div_lt_iff₀ hr).mp h2pow_gt
          linarith
  have hpow_mem : (modelS ^ n) (c, h, t) ∈ Metric.ball (c₀, h₀, t₀) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (modelS ^ n) (c, h, t) - (c₀, h₀, t₀) =
        ((modelS ^ n) (c, h, t) - (c, h, t)) + ((c, h, t) - (c₀, h₀, t₀)) := by abel
    rw [hsub]
    calc ‖((modelS ^ n) (c, h, t) - (c, h, t)) + ((c, h, t) - (c₀, h₀, t₀))‖
        ≤ ‖(modelS ^ n) (c, h, t) - (c, h, t)‖ + ‖(c, h, t) - (c₀, h₀, t₀)‖ := norm_add_le _ _
      _ < r / 2 + r / 2 :=
          add_lt_add hS_dist (by simpa [Metric.mem_ball, dist_eq_norm] using hp_mem)
      _ = r := add_halves r
  exact ⟨n, hn1, (modelS ^ n) (c, h, t),
    ⟨(c, h, t), hr_ball (Metric.ball_subset_ball (half_le_self hr.le) hp_mem), rfl⟩,
    hr_ball hpow_mem⟩

end RecurrentExtensionConstruction

section HilbertSpaceTransport

private noncomputable def toH2Fun (p : ℂ × (H2 × ℂ)) : H2 :=
  ⟨fun m ↦ match m with
    | 0 => p.1
    | 1 => p.2.2
    | n + 2 => p.2.1 n, by
    change Memℓp _ (2 : ℝ≥0∞)
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    refine summable_of_sum_range_le (c := ‖p.1‖ ^ (2 : ℝ) + ‖p.2.2‖ ^ (2 : ℝ) + ‖p.2.1‖ ^ (2 : ℝ))
      (fun _ ↦ by positivity) fun L ↦ ?_
    have hsplit : ∀ K : ℕ, (∑ m ∈ Finset.range K,
        ‖match m with | 0 => p.1 | 1 => p.2.2 | n + 2 => p.2.1 n‖ ^ (2 : ℝ)) ≤
        ‖p.1‖ ^ (2 : ℝ) + ‖p.2.2‖ ^ (2 : ℝ) + ‖p.2.1‖ ^ (2 : ℝ) := fun K ↦ by
      rcases K with _ | K
      · simp only [Finset.range_zero, Finset.sum_empty]; positivity
      · rw [Finset.sum_range_succ']
        rcases K with _ | K
        · simp only [Finset.range_zero, Finset.sum_empty, zero_add]
          linarith [Real.rpow_nonneg (norm_nonneg p.2.2) (2 : ℝ),
            Real.rpow_nonneg (norm_nonneg p.2.1) (2 : ℝ)]
        · rw [Finset.sum_range_succ']
          have htail : (∑ n ∈ Finset.range K, ‖p.2.1 n‖ ^ (2 : ℝ)) ≤ ‖p.2.1‖ ^ (2 : ℝ) := by
            rw [lp_norm_sq_eq_tsum]
            exact (lp_summable_norm_sq p.2.1).sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity
          have heq : (∑ k ∈ Finset.range K,
              ‖match k + 1 + 1 with | 0 => p.1 | 1 => p.2.2 | n + 2 => p.2.1 n‖ ^ (2 : ℝ)) =
              ∑ n ∈ Finset.range K, ‖p.2.1 n‖ ^ (2 : ℝ) := by
            refine Finset.sum_congr rfl fun k _ ↦ rfl
          change _ + _ + _ ≤ _
          rw [heq]; linarith
    exact hsplit L⟩

private lemma toH2Fun_norm_le (p : ℂ × (H2 × ℂ)) : ‖toH2Fun p‖ ≤ 2 * ‖p‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_tsum_le hp (by positivity) ?_
  have hsum : (∑' m : ℕ, ‖toH2Fun p m‖ ^ (2 : ℝ)) ≤
      ‖p.1‖ ^ (2 : ℝ) + ‖p.2.2‖ ^ (2 : ℝ) + ‖p.2.1‖ ^ (2 : ℝ) := by
    refine (lp_summable_norm_sq (toH2Fun p)).tsum_le_of_sum_range_le fun L ↦ ?_
    rcases L with _ | L
    · simp only [Finset.range_zero, Finset.sum_empty]; positivity
    · rw [Finset.sum_range_succ']
      rcases L with _ | L
      · simp only [Finset.range_zero, Finset.sum_empty, zero_add]
        have h0 : toH2Fun p 0 = p.1 := rfl
        rw [h0]
        linarith [Real.rpow_nonneg (norm_nonneg p.2.2) (2 : ℝ),
          Real.rpow_nonneg (norm_nonneg p.2.1) (2 : ℝ)]
      · rw [Finset.sum_range_succ']
        have htail : (∑ n ∈ Finset.range L, ‖p.2.1 n‖ ^ (2 : ℝ)) ≤ ‖p.2.1‖ ^ (2 : ℝ) := by
          rw [lp_norm_sq_eq_tsum]
          exact (lp_summable_norm_sq p.2.1).sum_le_tsum (Finset.range L) fun _ _ ↦ by positivity
        change (∑ k ∈ Finset.range L, ‖p.2.1 k‖ ^ (2 : ℝ)) + ‖p.2.2‖ ^ (2 : ℝ) +
          ‖p.1‖ ^ (2 : ℝ) ≤ ‖p.1‖ ^ (2 : ℝ) + ‖p.2.2‖ ^ (2 : ℝ) + ‖p.2.1‖ ^ (2 : ℝ)
        linarith
  have h1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have h2 : ‖p.2.1‖ ≤ ‖p‖ := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : ‖p.2.2‖ ≤ ‖p‖ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsq1 : ‖p.1‖ ^ (2 : ℝ) ≤ ‖p‖ ^ (2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
  have hsq2 : ‖p.2.1‖ ^ (2 : ℝ) ≤ ‖p‖ ^ (2 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) h2 (by norm_num)
  have hsq3 : ‖p.2.2‖ ^ (2 : ℝ) ≤ ‖p‖ ^ (2 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) h3 (by norm_num)
  have h4 : (2 * ‖p‖) ^ (2 : ℝ) = 4 * ‖p‖ ^ (2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]; norm_num
  rw [ENNReal.toReal_ofNat, h4]
  linarith [Real.rpow_nonneg (norm_nonneg p) (2 : ℝ)]

private noncomputable def fromH2Tail (x : H2) : H2 :=
  ⟨fun n ↦ x (n + 2), by
    change Memℓp _ (2 : ℝ≥0∞)
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    exact (summable_nat_add_iff 2).mpr (lp_summable_norm_sq x)⟩

private lemma fromH2Tail_norm_le (x : H2) : ‖fromH2Tail x‖ ≤ ‖x‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_tsum_le hp (norm_nonneg x) ?_
  rw [ENNReal.toReal_ofNat, lp_norm_sq_eq_tsum]
  have hsplit := (lp_summable_norm_sq x).sum_add_tsum_nat_add 2
  have hnonneg : 0 ≤ ∑ n ∈ Finset.range 2, ‖x n‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  exact (le_add_of_nonneg_left hnonneg).trans_eq hsplit

private noncomputable def equivH2 : (ℂ × (H2 × ℂ)) ≃L[ℂ] H2 :=
  let toL : (ℂ × (H2 × ℂ)) →ₗ[ℂ] H2 :=
    { toFun := toH2Fun
      map_add' := fun p q ↦ by
        ext m; rw [lp.coeFn_add, Pi.add_apply]; rcases m with _ | _ | n <;> rfl
      map_smul' := fun c p ↦ by
        ext m; rw [lp.coeFn_smul, Pi.smul_apply]; rcases m with _ | _ | n <;> rfl }
  let toCLM : (ℂ × (H2 × ℂ)) →L[ℂ] H2 := toL.mkContinuous 2 toH2Fun_norm_le
  let invL : H2 →ₗ[ℂ] (ℂ × (H2 × ℂ)) :=
    { toFun := fun x ↦ (x 0, fromH2Tail x, x 1)
      map_add' := fun x y ↦
        Prod.ext rfl (Prod.ext (Subtype.ext (funext fun _ ↦ rfl)) rfl)
      map_smul' := fun c x ↦
        Prod.ext rfl (Prod.ext (Subtype.ext (funext fun _ ↦ rfl)) rfl) }
  let invCLM : H2 →L[ℂ] (ℂ × (H2 × ℂ)) :=
    invL.mkContinuous 1 fun x ↦ by
      rw [one_mul, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
      exact ⟨lp_coord_norm_le x 0, fromH2Tail_norm_le x, lp_coord_norm_le x 1⟩
  { toLinearEquiv :=
      { toFun := toCLM
        invFun := invCLM
        left_inv := fun ⟨c, h, t⟩ ↦ Prod.ext rfl (Prod.ext (Subtype.ext rfl) rfl)
        right_inv := fun x ↦ by ext m; rcases m with _ | _ | n <;> rfl
        map_add' := toCLM.map_add
        map_smul' := toCLM.map_smul }
    continuous_toFun := toCLM.continuous
    continuous_invFun := invCLM.continuous }

/-- Explicit bounded linear operator on $\ell^2(\mathbb{N}, \mathbb{C})$ that is recurrent (hence
super-recurrent) yet fails recurrence on the closed invariant hyperplane $\ker x_0^*$ of an
explicit adjoint eigenvector $x_0^*$ with eigenvalue $1$. -/
noncomputable def recurrentCounterexampleCLM :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  equivH2.toContinuousLinearMap.comp (modelS.comp equivH2.symm.toContinuousLinearMap)

/-- Explicit nonzero continuous linear functional on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfying
$x_0^* \circ S = x_0^*$ whose kernel fails recurrence for $S = \mathrm{recurrentCounterexampleCLM}$.
-/
noncomputable def recurrentCounterexampleDual : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  (ContinuousLinearMap.fst ℂ ℂ (H2 × ℂ)).comp equivH2.symm.toContinuousLinearMap

private lemma isRecurrentOperator_of_conjugate {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (e : E ≃L[ℂ] F) {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hconj : ∀ x : E, B (e x) = e (A x)) (hA : IsRecurrentOperator A) :
    IsRecurrentOperator B := by
  have hpow : ∀ (n : ℕ) (x : E), (B ^ n) (e x) = e ((A ^ n) x) := fun n ↦ by
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro x; rw [pow_succ', mul_apply_eq_comp, ih, hconj, pow_succ', mul_apply_eq_comp]
  intro V hV ⟨y, hyV⟩
  let U : Set E := e ⁻¹' V
  have hU : IsOpen U := hV.preimage e.continuous
  have hUne : U.Nonempty := ⟨e.symm y, by simp [U, hyV]⟩
  obtain ⟨n, hn, _, ⟨x, hxU, rfl⟩, hAxU⟩ := hA U hU hUne
  exact ⟨n, hn, (B ^ n) (e x), ⟨e x, hxU, rfl⟩, by rw [hpow n x]; exact hAxU⟩

/-- `recurrentCounterexampleCLM` is recurrent on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem recurrentCounterexampleCLM_isRecurrentOperator :
    IsRecurrentOperator recurrentCounterexampleCLM :=
  isRecurrentOperator_of_conjugate equivH2 (fun p ↦ by simp [recurrentCounterexampleCLM])
    isRecurrentOperator_modelS

/-- `recurrentCounterexampleCLM` is super-recurrent on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem recurrentCounterexampleCLM_isSuperRecurrent :
    IsSuperRecurrent recurrentCounterexampleCLM :=
  recurrentCounterexampleCLM_isRecurrentOperator.isSuperRecurrent

/-- `recurrentCounterexampleDual` is a nonzero adjoint eigenvector of `recurrentCounterexampleCLM`
with eigenvalue $1$. -/
theorem recurrentCounterexampleCLM_adjointEigenvector :
    recurrentCounterexampleDual ≠ 0 ∧
      recurrentCounterexampleDual.comp recurrentCounterexampleCLM =
        (1 : ℂ) • recurrentCounterexampleDual ∧
      (1 : ℂ) ∈ adjointPointSpectrum recurrentCounterexampleCLM := by
  have hne : recurrentCounterexampleDual ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 (equivH2 (1, 0, 0))
    have heval : recurrentCounterexampleDual (equivH2 (1, 0, 0)) = 1 := by
      simp [recurrentCounterexampleDual]
    rw [heval] at h1
    exact one_ne_zero h1
  have heig : recurrentCounterexampleDual.comp recurrentCounterexampleCLM =
      (1 : ℂ) • recurrentCounterexampleDual := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, one_smul,
      recurrentCounterexampleDual, recurrentCounterexampleCLM, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  exact ⟨hne, heig, ⟨recurrentCounterexampleDual, hne, heig⟩⟩

/-- Hyperplane restriction counterexample: on the separable complex Hilbert space
$\ell^2(\mathbb{N}, \mathbb{C})$, the restriction of $S = \mathrm{recurrentCounterexampleCLM}$ to
the $S$-invariant hyperplane $\ker(\mathrm{recurrentCounterexampleDual})$ is **not** recurrent,
even though $S$ itself is recurrent (hence super-recurrent). -/
theorem recurrentCounterexampleCLM_hyperplane_not_isRecurrentOperator :
    ∀ hinv : ∀ x ∈ LinearMap.ker recurrentCounterexampleDual.toLinearMap,
      ((1 : ℂ)⁻¹ • recurrentCounterexampleCLM) x ∈
        LinearMap.ker recurrentCounterexampleDual.toLinearMap,
      ¬ IsRecurrentOperator
        (((1 : ℂ)⁻¹ • recurrentCounterexampleCLM).restrict hinv) := by
  intro hinv hrec
  let X₀ := LinearMap.ker recurrentCounterexampleDual.toLinearMap
  have hzero_mem : ∀ p : H2 × ℂ, equivH2 (0, p) ∈ X₀ := fun p ↦ by
    simp [X₀, LinearMap.mem_ker, recurrentCounterexampleDual]
  let φ_to : (H2 × ℂ) →L[ℂ] X₀ :=
    { toFun := fun p ↦ ⟨equivH2 (0, p), hzero_mem p⟩
      map_add' := fun p q ↦ Subtype.ext (by simp [← map_add])
      map_smul' := fun a p ↦ Subtype.ext (by simp [← map_smul])
      cont :=
        (equivH2.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _ }
  let φ_inv : X₀ →L[ℂ] (H2 × ℂ) :=
    { toFun := fun w ↦ (equivH2.symm (w : H2)).2
      map_add' := fun u v ↦ by simp [map_add]
      map_smul' := fun a u ↦ by simp [map_smul]
      cont :=
        continuous_snd.comp (equivH2.symm.continuous.comp continuous_subtype_val) }
  let iso : (H2 × ℂ) ≃L[ℂ] X₀ :=
    { toFun := φ_to
      invFun := φ_inv
      left_inv := fun p ↦ by simp [φ_to, φ_inv]
      right_inv := fun ⟨w, hw⟩ ↦ by
        refine Subtype.ext ?_
        have hw1 : (equivH2.symm w).1 = 0 := by
          simpa [X₀, LinearMap.mem_ker, recurrentCounterexampleDual] using hw
        calc equivH2 (0, (equivH2.symm w).2)
            = equivH2 ((equivH2.symm w).1, (equivH2.symm w).2) := by rw [hw1]
          _ = w := equivH2.apply_symm_apply w
      map_add' := φ_to.map_add
      map_smul' := φ_to.map_smul
      continuous_toFun := φ_to.continuous
      continuous_invFun := φ_inv.continuous }
  have hconj : ∀ p : H2 × ℂ,
      iso.symm (((((1 : ℂ)⁻¹ • recurrentCounterexampleCLM).restrict hinv)) (iso p)) =
        nonRecRestrictOp p := fun ⟨h, t⟩ ↦ by
    change (equivH2.symm ((1 : ℂ)⁻¹ • recurrentCounterexampleCLM (equivH2 (0, h, t)))).2 =
      nonRecRestrictOp (h, t)
    simp only [inv_one, one_smul, recurrentCounterexampleCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    simp [modelS_apply, nonRecRestrictOp]
  exact not_isRecurrentOperator_nonRecRestrictOp
    (isRecurrentOperator_of_conjugate iso.symm
      (fun w ↦ by
        have := hconj (iso.symm w)
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using this.symm) hrec)

/-- Existential summary of Note 5 on the separable complex Hilbert space
$H = \ell^2(\mathbb{N}, \mathbb{C})$: there exists a recurrent (hence super-recurrent) operator
$S \in \mathcal{B}(H)$ and a nonzero adjoint eigenvector $x_0^* \in H^*$ with $x_0^* \circ S =
x_0^*$ such that $S|_{\ker x_0^*}$ is not recurrent. -/
theorem exists_recurrentCLM_adjointEigenvector_hyperplane_not_isRecurrentOperator :
    ∃ (S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (xStar : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (heig : xStar.comp S = (1 : ℂ) • xStar),
      xStar ≠ 0 ∧ IsRecurrentOperator S ∧ IsSuperRecurrent S ∧
        ¬ IsRecurrentOperator
            (((1 : ℂ)⁻¹ • S).restrict (ker_restrict_invariant heig)) := by
  obtain ⟨hne, heig, _⟩ := recurrentCounterexampleCLM_adjointEigenvector
  exact ⟨recurrentCounterexampleCLM, recurrentCounterexampleDual, heig, hne,
    recurrentCounterexampleCLM_isRecurrentOperator, recurrentCounterexampleCLM_isSuperRecurrent,
    recurrentCounterexampleCLM_hyperplane_not_isRecurrentOperator _⟩

end HilbertSpaceTransport

end Papers.arxiv_2102_12170
