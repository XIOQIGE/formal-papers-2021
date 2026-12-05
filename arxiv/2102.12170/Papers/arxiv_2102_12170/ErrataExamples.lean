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

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2102_12170.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Counterexamples for Source Discrepancies

This module formalizes four concrete counterexamples on canonical complex normed and Hilbert
spaces demonstrating why the hypotheses repaired in `README.md#formalization-notes` are
necessary:

1. `zeroCLM_complex_isSupercyclic_not_isSuperRecurrent`: on $\mathbb{C}$, the zero operator
   $T = 0$ is supercyclic (via the $n = 0$ projective orbit $\mathbb{C} \cdot 1$) yet fails
   super-recurrence because $T^n = 0$ for all $n \ge 1$.
2. `commute_zeroCLM_not_mapsTo_superRecurrentVectors`: on $\mathbb{C}$, $T = I$ and $S = 0$
   commute and $1 \in \mathrm{SRec}(I)$, yet $S(1) = 0 \notin \mathrm{SRec}(I)$.
3. `quasinilpotentShiftCLM` and `quasinilpotentShiftCLM_isSuperRecurrent_and_spectrum`: the
   weighted backward shift $(T x)_n = \frac{1}{n + 1} x_{n + 1}$ on $\ell^2(\mathbb{N}, \mathbb{C})$
   is super-recurrent and quasinilpotent ($\sigma(T) = \{0\}$), showing that a super-recurrent
   operator need not have every connected component of its spectrum intersect a fixed circle
   $\{|z| = R\}$ with $R > 0$.
4. `id_euclidean_three_hyperplane_sub_id_not_denseRange`: on $\mathbb{C}^3$, $T = I$ is
   super-recurrent with $\dim_{\mathbb{C}} \mathbb{C}^3 \ge 3$ and $1 \in \sigma_p(T^*)$, yet for
   every $T$-invariant closed hyperplane $X_0 = \ker x^*$, $(T|_{X_0} - I_{X_0}) = 0$ does not
   have dense range.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.12170v1`):
- Remark 2.2(1) (`main.tex` L264):
  `zeroCLM_complex_isSupercyclic_not_isSuperRecurrent`.
- Proposition 3.1 (`main.tex` L311–313):
  `commute_zeroCLM_not_mapsTo_superRecurrentVectors`.
- Theorem 4.1 (`main.tex` L590–593): `quasinilpotentShiftCLM`,
  `quasinilpotentShiftCLM_isSuperRecurrent_and_spectrum`.
- Theorem 4.4 intermediate claim (`main.tex` L671–710, specifically L691):
  `id_euclidean_three_hyperplane_sub_id_not_denseRange`.
-/

public section

open Filter Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2102_12170

section ZeroOperatorCounterexamples

/-- **Note 1 counterexample (Remark 2.2(1), `main.tex` L264)**: on the one-dimensional
complex space $\mathbb{C}$, the zero operator $(0 : \mathbb{C} \to_L[\mathbb{C}] \mathbb{C})$ is
supercyclic (via $x = 1$ at $n = 0$) yet is not super-recurrent. -/
theorem zeroCLM_complex_isSupercyclic_not_isSuperRecurrent :
    IsSupercyclic (0 : ℂ →L[ℂ] ℂ) ∧ ¬ IsSuperRecurrent (0 : ℂ →L[ℂ] ℂ) := by
  constructor
  · refine isSupercyclic_iff.mpr
      ⟨1, isSupercyclicVector_iff.mpr (dense_iff_inter_open.mpr fun U _ ⟨z, hzU⟩ ↦ ?_)⟩
    exact ⟨z, hzU, ⟨z, 0⟩, by simp⟩
  · intro hsr
    obtain ⟨n, hn1, c, y, ⟨x, _, hxy⟩, hyU⟩ :=
      hsr (Metric.ball (1 : ℂ) (1 / 2)) Metric.isOpen_ball ⟨1, Metric.mem_ball_self (by norm_num)⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
    have hy0 : y = 0 := by
      rw [← hxy, add_comm 1 m, pow_succ']
      simp
    rw [hy0, Metric.mem_ball, dist_zero_left, norm_one] at hyU
    norm_num at hyU

/-- **Note 2 counterexample (Proposition 3.1, `main.tex` L311–313)**: on $\mathbb{C}$,
the commuting operators $T = I$ and $S = 0$ satisfy $1 \in \mathrm{SRec}(T)$ while
$S(1) = 0 \notin \mathrm{SRec}(T)$. -/
theorem commute_zeroCLM_not_mapsTo_superRecurrentVectors :
    Commute (ContinuousLinearMap.id ℂ ℂ) (0 : ℂ →L[ℂ] ℂ) ∧
      (1 : ℂ) ∈ superRecurrentVectors (ContinuousLinearMap.id ℂ ℂ) ∧
      (0 : ℂ →L[ℂ] ℂ) (1 : ℂ) ∉ superRecurrentVectors (ContinuousLinearMap.id ℂ ℂ) := by
  refine ⟨Commute.zero_right _, ?_, ?_⟩
  · rw [mem_superRecurrentVectors_iff, isSuperRecurrentVector_iff]
    refine ⟨one_ne_zero, fun n : ℕ ↦ n + 1, fun _ : ℕ ↦ (1 : ℂ),
      fun a b hab ↦ Nat.add_lt_add_right hab 1, fun n ↦ Nat.le_add_left 1 n, ?_⟩
    have hconst : (fun n : ℕ ↦ (1 : ℂ) • ((ContinuousLinearMap.id ℂ ℂ) ^ (n + 1)) (1 : ℂ)) =
        fun _ : ℕ ↦ (1 : ℂ) := by
      ext n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.id_apply]
        simpa using ih
    rw [hconst]
    exact tendsto_const_nhds
  · intro hmem
    have hne := (mem_superRecurrentVectors_iff.mp hmem).ne_zero
    simp at hne

end ZeroOperatorCounterexamples

section QuasinilpotentShiftCounterexample

private noncomputable def shiftWeight (n : ℕ) : ℂ :=
  (((n : ℝ) + 1)⁻¹ : ℝ)

private lemma shiftWeight_ne_zero (n : ℕ) : shiftWeight n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity : ((n : ℝ) + 1) ≠ 0))

private lemma norm_shiftWeight (n : ℕ) : ‖shiftWeight n‖ = ((n : ℝ) + 1)⁻¹ := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [shiftWeight, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]

private lemma norm_shiftWeight_le_one (n : ℕ) : ‖shiftWeight n‖ ≤ 1 := by
  rw [norm_shiftWeight]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma shift_memℓp (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ shiftWeight n * x (n + 1)) 2 := by
  have hx := lp.memℓp x
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp] at hx ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).mpr hx)
  rw [norm_mul]
  have hle : ‖shiftWeight n‖ * ‖x (n + 1)‖ ≤ ‖x (n + 1)‖ := by
    calc ‖shiftWeight n‖ * ‖x (n + 1)‖ ≤ 1 * ‖x (n + 1)‖ :=
          mul_le_mul_of_nonneg_right (norm_shiftWeight_le_one n) (norm_nonneg _)
      _ = ‖x (n + 1)‖ := one_mul _
  exact Real.rpow_le_rpow (by positivity) hle hp.le

private noncomputable def quasinilpotentShiftLM :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun n : ℕ ↦ shiftWeight n * x (n + 1), shift_memℓp x⟩
  map_add' x y := by
    ext n
    dsimp only
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    ext n
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma lp_summable_rpow_two (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal := by
  have := lp.memℓp x
  rwa [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at this

private lemma norm_le_of_coord_shift_le {x y : lp (fun _ : ℕ ↦ ℂ) 2} {C : ℝ} (hC : 0 ≤ C)
    (k : ℕ) (hcoord : ∀ n : ℕ, ‖y n‖ ≤ C * ‖x (n + k)‖) : ‖y‖ ≤ C * ‖x‖ := by
  have hpreal : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_tsum_le hpreal (mul_nonneg hC (norm_nonneg x)) ?_
  have hx := lp_summable_rpow_two x
  have hx_shift : Summable (fun n : ℕ ↦ ‖x (n + k)‖ ^ (2 : ℝ≥0∞).toReal) :=
    (summable_nat_add_iff k).mpr hx
  have hy_summ := lp_summable_rpow_two y
  have h12 :
      (∑' n : ℕ, ‖y n‖ ^ (2 : ℝ≥0∞).toReal) ≤
        C ^ (2 : ℝ≥0∞).toReal * ∑' n : ℕ, ‖x (n + k)‖ ^ (2 : ℝ≥0∞).toReal := by
    have hcongr :
        (fun n : ℕ ↦ (C * ‖x (n + k)‖) ^ (2 : ℝ≥0∞).toReal) =
          fun n : ℕ ↦ C ^ (2 : ℝ≥0∞).toReal * ‖x (n + k)‖ ^ (2 : ℝ≥0∞).toReal := by
      ext n
      rw [Real.mul_rpow hC (norm_nonneg _)]
    have hrhs_summ : Summable (fun n : ℕ ↦ (C * ‖x (n + k)‖) ^ (2 : ℝ≥0∞).toReal) := by
      rw [hcongr]
      exact hx_shift.mul_left _
    calc (∑' n : ℕ, ‖y n‖ ^ (2 : ℝ≥0∞).toReal)
        ≤ ∑' n : ℕ, (C * ‖x (n + k)‖) ^ (2 : ℝ≥0∞).toReal :=
          hy_summ.tsum_le_tsum (fun n ↦ Real.rpow_le_rpow (norm_nonneg _) (hcoord n) hpreal.le)
            hrhs_summ
      _ = C ^ (2 : ℝ≥0∞).toReal * ∑' n : ℕ, ‖x (n + k)‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [hcongr, tsum_mul_left]
  have h3 :
      (∑' n : ℕ, ‖x (n + k)‖ ^ (2 : ℝ≥0∞).toReal) ≤ ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ≥0∞).toReal := by
    have hsplit := hx.sum_add_tsum_nat_add k
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range k, ‖x i‖ ^ (2 : ℝ≥0∞).toReal :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  calc (∑' n : ℕ, ‖y n‖ ^ (2 : ℝ≥0∞).toReal)
      ≤ C ^ (2 : ℝ≥0∞).toReal * ∑' n : ℕ, ‖x (n + k)‖ ^ (2 : ℝ≥0∞).toReal := h12
    _ ≤ C ^ (2 : ℝ≥0∞).toReal * ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ≥0∞).toReal :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hC _)
    _ = (C * ‖x‖) ^ (2 : ℝ≥0∞).toReal := by
        rw [Real.mul_rpow hC (norm_nonneg x), lp.norm_rpow_eq_tsum hpreal]

private lemma norm_quasinilpotentShiftLM_le (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖quasinilpotentShiftLM x‖ ≤ 1 * ‖x‖ := by
  refine norm_le_of_coord_shift_le zero_le_one 1 fun n ↦ ?_
  dsimp [quasinilpotentShiftLM]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_shiftWeight_le_one n) (norm_nonneg _)

/-- The weighted backward shift $(T x)_n = \frac{1}{n + 1} x_{n + 1}$ on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def quasinilpotentShiftCLM :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  quasinilpotentShiftLM.mkContinuous 1 norm_quasinilpotentShiftLM_le

private lemma quasinilpotentShiftCLM_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    quasinilpotentShiftCLM x n = shiftWeight n * x (n + 1) :=
  rfl

private lemma quasinilpotentShiftCLM_pow_apply (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (quasinilpotentShiftCLM ^ k) x n =
      (∏ m ∈ Finset.range k, shiftWeight (n + m)) * x (n + k) := by
  induction k generalizing x n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, quasinilpotentShiftCLM_apply, ih, Finset.prod_range_succ']
    have hshift :
        (∏ m ∈ Finset.range k, shiftWeight (n + 1 + m)) =
          ∏ m ∈ Finset.range k, shiftWeight (n + (m + 1)) :=
      Finset.prod_congr rfl fun m _ ↦ by ring_nf
    have hidx : n + 1 + k = n + (k + 1) := by omega
    rw [hshift, add_zero, hidx]
    ring

private noncomputable def prefixWeightProd (k : ℕ) : ℝ :=
  ∏ m ∈ Finset.range k, ((m : ℝ) + 1)⁻¹

private lemma prefixWeightProd_nonneg (k : ℕ) : 0 ≤ prefixWeightProd k :=
  Finset.prod_nonneg fun _ _ ↦ by positivity

private lemma prod_norm_shiftWeight_le (n k : ℕ) :
    (∏ m ∈ Finset.range k, ‖shiftWeight (n + m)‖) ≤ prefixWeightProd k := by
  induction k with
  | zero => simp [prefixWeightProd]
  | succ k ih =>
    dsimp [prefixWeightProd] at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul ih ?_ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    rw [norm_shiftWeight]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : (k : ℝ) + 1 ≤ ((n + k : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact inv_anti₀ hpos hle

private lemma norm_quasinilpotentShiftCLM_pow_le (k : ℕ) :
    ‖quasinilpotentShiftCLM ^ k‖ ≤ prefixWeightProd k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (prefixWeightProd_nonneg k) fun x ↦
    norm_le_of_coord_shift_le (prefixWeightProd_nonneg k) k fun n ↦ ?_
  rw [quasinilpotentShiftCLM_pow_apply, norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_right (prod_norm_shiftWeight_le n k) (norm_nonneg _)

private lemma prefixWeightProd_eventually_le {r : ℝ} (hr : 0 < r) :
    ∃ M : ℕ, ∀ k : ℕ, M ≤ k → prefixWeightProd k ≤ prefixWeightProd M * r ^ (k - M) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
  rw [one_div] at hM
  refine ⟨M, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : prefixWeightProd (M + (d + 1)) =
        prefixWeightProd (M + d) * (((M + d : ℕ) : ℝ) + 1)⁻¹ := by
      dsimp [prefixWeightProd]
      rw [← add_assoc, Finset.prod_range_succ]
    have hinv_le : (((M + d : ℕ) : ℝ) + 1)⁻¹ ≤ r := by
      rw [inv_le_comm₀ (by positivity : (0 : ℝ) < ((M + d : ℕ) : ℝ) + 1) hr]
      have hM_le : (M : ℝ) ≤ ((M + d : ℕ) : ℝ) + 1 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) d]
      linarith
    calc prefixWeightProd (M + (d + 1))
        = prefixWeightProd (M + d) * (((M + d : ℕ) : ℝ) + 1)⁻¹ := hstep
      _ ≤ (prefixWeightProd M * r ^ d) * r :=
          mul_le_mul ih hinv_le (by positivity)
            (mul_nonneg (prefixWeightProd_nonneg M) (pow_nonneg hr.le d))
      _ = prefixWeightProd M * r ^ (d + 1) := by rw [pow_succ']; ring

private lemma isUnit_one_sub_of_summable_norm_pow
    {R : Type*} [NormedRing R] [CompleteSpace R] (A : R)
    (hs : Summable fun k : ℕ ↦ ‖A ^ k‖) : IsUnit (1 - A) := by
  have hsumA : Summable fun k : ℕ ↦ A ^ k := hs.of_norm
  have hdiff_norm : Summable fun k : ℕ ↦ ‖A ^ k - A ^ (k + 1)‖ :=
    (hs.add ((summable_nat_add_iff 1).mpr hs)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun k ↦ norm_sub_le _ _)
  let S : R := ∑' k : ℕ, A ^ k
  have hS : HasSum (fun k : ℕ ↦ A ^ k) S := hsumA.hasSum
  have htel : HasSum (fun k : ℕ ↦ A ^ k - A ^ (k + 1)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hdiff_norm]
    have hlim : Tendsto (fun n : ℕ ↦ (1 : R) - A ^ n) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hsumA.tendsto_atTop_zero)
    simpa only [Finset.sum_range_sub', pow_zero] using hlim
  have hleft : (1 - A) * S = 1 := by
    have hAS' : HasSum (fun k : ℕ ↦ A ^ (k + 1)) (A * S) := by simpa [pow_succ'] using hS.mul_left A
    have heq : S - A * S = 1 := (hS.sub hAS').unique htel
    rw [sub_mul, one_mul, heq]
  have hright : S * (1 - A) = 1 := by
    have hSA' : HasSum (fun k : ℕ ↦ A ^ (k + 1)) (S * A) := by simpa [pow_succ] using hS.mul_right A
    have heq : S - S * A = 1 := (hS.sub hSA').unique htel
    rw [mul_sub, mul_one, heq]
  exact ⟨⟨1 - A, S, hleft, hright⟩, rfl⟩

private lemma spectrum_quasinilpotentShiftCLM :
    spectrum ℂ quasinilpotentShiftCLM = {(0 : ℂ)} := by
  ext μ
  rw [mem_singleton_iff, spectrum.mem_iff, not_iff_comm]
  constructor
  · intro hμ
    rw [Algebra.algebraMap_eq_smul_one]
    let A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := μ⁻¹ • quasinilpotentShiftCLM
    have hsplit : μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) -
        quasinilpotentShiftCLM = μ • (1 - A) := by
      dsimp [A]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    rw [hsplit]
    have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
    obtain ⟨M, hM⟩ := prefixWeightProd_eventually_le (r := ‖μ‖ / 2) (by positivity)
    have hsumm : Summable fun k : ℕ ↦ ‖A ^ k‖ := by
      have hgeom : Summable fun k : ℕ ↦
          (prefixWeightProd M * (‖μ‖⁻¹) ^ M * (2 : ℝ) ^ M) * ((1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine hgeom.of_norm_bounded_eventually ?_
      rw [Nat.cofinite_eq_atTop, eventually_atTop]
      refine ⟨M, fun k hk ↦ ?_⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hApow : ‖A ^ k‖ ≤ (‖μ‖⁻¹) ^ k * prefixWeightProd k := by
        dsimp [A]; rw [smul_pow, norm_smul, norm_pow, norm_inv]
        exact mul_le_mul_of_nonneg_left (norm_quasinilpotentShiftCLM_pow_le k) (by positivity)
      have hsplit1 : (‖μ‖⁻¹) ^ k = (‖μ‖⁻¹) ^ M * (‖μ‖⁻¹) ^ (k - M) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      have hsplit2 : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (k - M) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      have hdiv_pow : (‖μ‖ / 2) ^ (k - M) = ‖μ‖ ^ (k - M) * (1 / 2 : ℝ) ^ (k - M) := by
        rw [div_eq_mul_inv, one_div, mul_pow]
      have h2half : (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
      calc ‖A ^ k‖ ≤ (‖μ‖⁻¹) ^ k * prefixWeightProd k := hApow
        _ ≤ (‖μ‖⁻¹) ^ k * (prefixWeightProd M * (‖μ‖ / 2) ^ (k - M)) :=
            mul_le_mul_of_nonneg_left (hM k hk) (by positivity)
        _ = (prefixWeightProd M * (‖μ‖⁻¹) ^ M * (2 : ℝ) ^ M) * ((1 / 2 : ℝ) ^ k) := by
            rw [hsplit1, hsplit2, hdiv_pow]
            calc ((‖μ‖⁻¹) ^ M * (‖μ‖⁻¹) ^ (k - M)) *
                    (prefixWeightProd M * (‖μ‖ ^ (k - M) * (1 / 2 : ℝ) ^ (k - M)))
                = (‖μ‖⁻¹) ^ M * ((‖μ‖⁻¹ * ‖μ‖) ^ (k - M)) *
                    prefixWeightProd M * (1 / 2 : ℝ) ^ (k - M) := by rw [mul_pow]; ring
              _ = (‖μ‖⁻¹) ^ M * (prefixWeightProd M * ((2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M)) *
                    (1 / 2 : ℝ) ^ (k - M) := by
                  rw [inv_mul_cancel₀ hμ_pos.ne', one_pow, h2half, mul_one]; ring
              _ = (prefixWeightProd M * (‖μ‖⁻¹) ^ M * (2 : ℝ) ^ M) *
                    ((1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (k - M)) := by ring
    exact (isUnit_one_sub_of_summable_norm_pow A hsumm).smul (Units.mk0 μ hμ)
  · intro hunit
    by_contra hμ
    rw [hμ, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub] at hunit
    obtain ⟨u, hu⟩ := hunit
    let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    have he0_ne : e0 ≠ 0 := fun h0 ↦ by
      have hval := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h0
      simp [e0, lp.single_apply] at hval
    have hTe0 : quasinilpotentShiftCLM e0 = 0 := by
      ext n; rw [quasinilpotentShiftCLM_apply]; simp [e0, lp.single_apply]
    have hue0 : u.val e0 = 0 := by
      have hcoe : u.val e0 = (-quasinilpotentShiftCLM) e0 := DFunLike.congr_fun hu e0
      simpa [hTe0] using hcoe
    have hinv : e0 = 0 := by
      calc e0 = (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) e0 := rfl
        _ = (u.inv * u.val) e0 := DFunLike.congr_fun u.inv_mul.symm e0
        _ = u.inv (u.val e0) := mul_apply_eq_comp u.inv u.val e0
        _ = 0 := by rw [hue0, map_zero]
    exact he0_ne hinv

private noncomputable def finSuppLp (N : ℕ) (f : ℕ → ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n : ℕ ↦ if n < N then f n else 0, by
    change Memℓp (fun n : ℕ ↦ if n < N then f n else 0) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
    have hnot : ¬ n < N := fun h ↦ hn (Finset.mem_range.mpr h)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), norm_zero,
      Real.zero_rpow (by norm_num)]⟩

private lemma finSuppLp_apply (N : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    finSuppLp N f n = if n < N then f n else 0 :=
  rfl

private lemma sum_sq_le_sq_sum_of_nonneg (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma norm_finSuppLp_le_sum (N : ℕ) (f : ℕ → ℂ) :
    ‖finSuppLp N f‖ ≤ ∑ n ∈ Finset.range N, ‖f n‖ := by
  refine lp.norm_le_of_tsum_le (by norm_num) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
  have htsum_eq :
      (∑' n : ℕ, ‖(finSuppLp N f) n‖ ^ (2 : ℝ≥0∞).toReal) = ∑ n ∈ Finset.range N, ‖f n‖ ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [finSuppLp_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_range.mp hn)))]
      norm_num
    · intro n hn
      have hnot : ¬ n < N := fun h ↦ hn (Finset.mem_range.mpr h)
      rw [finSuppLp_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), norm_zero,
        Real.zero_rpow (by norm_num)]
  rw [htsum_eq, show (∑ n ∈ Finset.range N, ‖f n‖) ^ (2 : ℝ≥0∞).toReal =
    (∑ n ∈ Finset.range N, ‖f n‖) ^ (2 : ℕ) by norm_num]
  exact sum_sq_le_sq_sum_of_nonneg (Finset.range N) (fun n ↦ ‖f n‖) (fun _ _ ↦ norm_nonneg _)

private lemma isSuperRecurrent_quasinilpotentShiftCLM :
    IsSuperRecurrent quasinilpotentShiftCLM := by
  intro U hU ⟨x, hxU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  have hx_summ := lp_summable_rpow_two x
  have htail_lim :
      Tendsto (fun M : ℕ ↦ ∑' n : ℕ, ‖x (n + M)‖ ^ (2 : ℝ≥0∞).toReal) atTop (nhds 0) := by
    have heq :
        (fun M : ℕ ↦ ∑' n : ℕ, ‖x (n + M)‖ ^ (2 : ℝ≥0∞).toReal) =
          fun M : ℕ ↦ (∑' i : ℕ, ‖x i‖ ^ (2 : ℝ≥0∞).toReal) -
            ∑ i ∈ Finset.range M, ‖x i‖ ^ (2 : ℝ≥0∞).toReal := by
      ext M; linarith [hx_summ.sum_add_tsum_nat_add M]
    rw [heq]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' i : ℕ, ‖x i‖ ^ (2 : ℝ≥0∞).toReal)).sub
        hx_summ.hasSum.tendsto_sum_nat
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (htail_lim.eventually (gt_mem_nhds (by positivity : 0 < (ε / 2) ^ (2 : ℝ≥0∞).toReal)))
  let M : ℕ := M₀ + 1
  have htail_lt := hM₀ M (by omega)
  let x₀ : lp (fun _ : ℕ ↦ ℂ) 2 := finSuppLp M (fun n ↦ x n)
  have hx_sub_x₀_norm : ‖x - x₀‖ ≤ ε / 2 := by
    refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
    have hsplit := (lp_summable_rpow_two (x - x₀)).sum_add_tsum_nat_add M
    have hhead0 : ∑ i ∈ Finset.range M, ‖(x - x₀) i‖ ^ (2 : ℝ≥0∞).toReal = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [x₀, finSuppLp_apply, Finset.mem_range.mp hi]
    have htail_congr :
        (∑' n : ℕ, ‖(x - x₀) (n + M)‖ ^ (2 : ℝ≥0∞).toReal) =
          ∑' n : ℕ, ‖x (n + M)‖ ^ (2 : ℝ≥0∞).toReal :=
      tsum_congr fun n ↦ by simp [x₀, finSuppLp_apply]
    rw [hhead0, zero_add, htail_congr] at hsplit
    linarith
  have hTx₀ : (quasinilpotentShiftCLM ^ M) x₀ = 0 := by
    ext n; rw [quasinilpotentShiftCLM_pow_apply]
    simp [x₀, finSuppLp_apply]
  let p : ℕ → ℂ := fun j ↦ ∏ m ∈ Finset.range M, shiftWeight (j + m)
  have hp_ne : ∀ j : ℕ, p j ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ shiftWeight_ne_zero (j + m)
  let B : ℝ := ∑ j ∈ Finset.range M, ‖x j‖ / ‖p j‖
  let C : ℝ := 2 * B / ε + 1
  have hC_pos : 0 < C := by
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
    dsimp [C]; positivity
  let c : ℂ := (C : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
  let tailFun : ℕ → ℂ := fun n ↦ if M ≤ n then c⁻¹ * (p (n - M))⁻¹ * x (n - M) else 0
  let tailVec : lp (fun _ : ℕ ↦ ℂ) 2 := finSuppLp (M + M) tailFun
  have htailVec_norm : ‖tailVec‖ < ε / 2 := by
    have hle := norm_finSuppLp_le_sum (M + M) tailFun
    rw [Finset.sum_range_add] at hle
    have hfirst : ∑ j ∈ Finset.range M, ‖tailFun j‖ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjM : ¬ M ≤ j := by have := Finset.mem_range.mp hj; omega
      simp [tailFun, hjM]
    have hsecond : ∑ j ∈ Finset.range M, ‖tailFun (M + j)‖ = C⁻¹ * B := by
      have hcongr :
          (∑ j ∈ Finset.range M, ‖tailFun (M + j)‖) =
            ∑ j ∈ Finset.range M, C⁻¹ * (‖x j‖ / ‖p j‖) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hge : M ≤ M + j := Nat.le_add_right M j
        simp only [c, tailFun, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hge)),
          Nat.add_sub_cancel_left, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hC_pos.le]
        ring
      rw [hcongr, ← Finset.mul_sum]
    rw [hfirst, zero_add, hsecond] at hle
    have hlt : C⁻¹ * B < ε / 2 := by
      have hCB : B < C * (ε / 2) := by
        dsimp [C]
        have h1 : (2 * B / ε + 1) * (ε / 2) = B + ε / 2 := by field_simp [hε.ne']
        linarith
      rw [inv_mul_eq_div, div_lt_iff₀ hC_pos]
      linarith
    exact lt_of_le_of_lt hle hlt
  have hy_in_U : x₀ + tailVec ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖x₀ + tailVec - x‖ = ‖tailVec - (x - x₀)‖ := by congr 1; abel
      _ ≤ ‖tailVec‖ + ‖x - x₀‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le htailVec_norm hx_sub_x₀_norm
      _ = ε := add_halves ε
  have hcTy_eq : c • (quasinilpotentShiftCLM ^ M) (x₀ + tailVec) = x₀ := by
    rw [map_add, hTx₀, zero_add]
    ext n
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, quasinilpotentShiftCLM_pow_apply]
    by_cases hn : n < M
    · have hnM : n + M < M + M := by omega
      have hge : M ≤ n + M := Nat.le_add_left M n
      simp only [x₀, tailVec, tailFun, finSuppLp_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnM)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hge)),
        Nat.add_sub_cancel]
      change c * (p n * (c⁻¹ * (p n)⁻¹ * x n)) = x n
      calc c * (p n * (c⁻¹ * (p n)⁻¹ * x n))
          = (c * c⁻¹) * (p n * (p n)⁻¹) * x n := by ring
        _ = x n := by rw [mul_inv_cancel₀ hc_ne, mul_inv_cancel₀ (hp_ne n), one_mul, one_mul]
    · have hnM : ¬ (n + M < M + M) := by omega
      simp [x₀, tailVec, finSuppLp_apply, hn, hnM]
  have hx₀_in_U : x₀ ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt hx_sub_x₀_norm (half_lt_self hε)
  exact ⟨M, by omega, c, x₀, ⟨x₀ + tailVec, hy_in_U, hcTy_eq⟩, hx₀_in_U⟩

/-- **Note 3 counterexample (Theorem 4.1, `main.tex` L590–593)**: on
$\ell^2(\mathbb{N}, \mathbb{C})$, the weighted backward shift `quasinilpotentShiftCLM` is
super-recurrent and has spectrum $\sigma(T) = \{0\}$, so no circle $\{|z| = R\}$ with $R > 0$
meets every connected component of $\sigma(T)$. -/
theorem quasinilpotentShiftCLM_isSuperRecurrent_and_spectrum :
    IsSuperRecurrent quasinilpotentShiftCLM ∧
      spectrum ℂ quasinilpotentShiftCLM = {(0 : ℂ)} ∧
      ¬ ∃ R : ℝ, 0 < R ∧ ∀ z ∈ spectrum ℂ quasinilpotentShiftCLM,
        (connectedComponentIn (spectrum ℂ quasinilpotentShiftCLM) z ∩
          Metric.sphere (0 : ℂ) R).Nonempty := by
  refine ⟨isSuperRecurrent_quasinilpotentShiftCLM, spectrum_quasinilpotentShiftCLM, ?_⟩
  rintro ⟨R, hR, hcirc⟩
  rw [spectrum_quasinilpotentShiftCLM] at hcirc
  obtain ⟨z, hz_comp, hz_sph⟩ := hcirc 0 (mem_singleton 0)
  have hz0 : z = 0 := mem_singleton_iff.mp (connectedComponentIn_subset _ _ hz_comp)
  rw [hz0, Metric.mem_sphere, dist_self] at hz_sph
  linarith

end QuasinilpotentShiftCounterexample

section HyperplaneRestrictionCounterexample

/-- **Note 4 counterexample (Theorem 4.4 intermediate claim, `main.tex` L691)**: on
$X = \mathbb{C}^3$ (`EuclideanSpace ℂ (Fin 3)`), $T = I$ is super-recurrent with
$\dim_{\mathbb{C}} X \ge 3$ and $1$ is an eigenvalue of $T^*$, yet for every $T$-invariant closed
hyperplane $X_0 = \ker x^*$, $(T|_{X_0}) - I_{X_0} = 0$ does not have dense range. -/
theorem id_euclidean_three_hyperplane_sub_id_not_denseRange :
    let X := EuclideanSpace ℂ (Fin 3)
    let T : X →L[ℂ] X := ContinuousLinearMap.id ℂ X
    IsSuperRecurrent T ∧
      3 ≤ Module.finrank ℂ X ∧
      Module.End.HasEigenvalue
        ((ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap)
        (1 : ℂ) ∧
      ∀ (xStar : StrongDual ℂ X), xStar ≠ 0 →
        ∀ (hX₀ : ∀ x ∈ LinearMap.ker xStar.toLinearMap, T x ∈ LinearMap.ker xStar.toLinearMap),
          (T.restrict hX₀) - ContinuousLinearMap.id ℂ (LinearMap.ker xStar.toLinearMap) = 0 ∧
            ¬ DenseRange
              ((T.restrict hX₀) - ContinuousLinearMap.id ℂ (LinearMap.ker xStar.toLinearMap)) := by
  dsimp only
  let X := EuclideanSpace ℂ (Fin 3)
  let T : X →L[ℂ] X := ContinuousLinearMap.id ℂ X
  refine ⟨fun U _ ⟨z, hzU⟩ ↦ ⟨1, le_rfl, 1, z, ⟨z, hzU, by simp⟩, hzU⟩, by simp, ?_, ?_⟩
  · let e : X →L[ℂ] (Fin 3 → ℂ) :=
      (WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ)).toContinuousLinearEquiv.toContinuousLinearMap
    let φ₀ : StrongDual ℂ X := (ContinuousLinearMap.proj (0 : Fin 3)).comp e
    have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by
      have hv := DFunLike.congr_fun h0 (WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℂ)))
      simp [φ₀, e] at hv
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hφ₀_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    ext x; simp
  · intro xStar _ hX₀
    have hsub0 :
        (T.restrict hX₀) - ContinuousLinearMap.id ℂ (LinearMap.ker xStar.toLinearMap) = 0 :=
      sub_eq_zero.mpr (by ext ⟨x, _⟩; rfl)
    refine ⟨hsub0, fun hdense ↦ ?_⟩
    rw [hsub0] at hdense
    have hdim_rng : Module.finrank ℂ (LinearMap.range xStar.toLinearMap) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range xStar.toLinearMap)
    have hrk := LinearMap.finrank_range_add_finrank_ker xStar.toLinearMap
    rw [finrank_euclideanSpace_fin] at hrk
    have : Nontrivial (LinearMap.ker xStar.toLinearMap) :=
      Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ (LinearMap.ker xStar.toLinearMap))
    obtain ⟨y, hy_ne⟩ := exists_ne (0 : LinearMap.ker xStar.toLinearMap)
    have huniv : ({0} : Set (LinearMap.ker xStar.toLinearMap)) = Set.univ := by
      refine Subset.antisymm (subset_univ _) ?_
      rw [← hdense.closure_eq]
      exact isClosed_singleton.closure_subset_iff.mpr (by rintro _ ⟨_, rfl⟩; simp)
    have hymem := huniv ▸ mem_univ y
    simp only [mem_singleton_iff] at hymem
    exact hy_ne hymem

end HyperplaneRestrictionCounterexample

end Papers.arxiv_2102_12170
