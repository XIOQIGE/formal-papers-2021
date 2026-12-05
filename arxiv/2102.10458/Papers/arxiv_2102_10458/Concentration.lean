module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, "Efficient
   Tomography of Non-Interacting Fermion States", arXiv:2102.10458,
   https://arxiv.org/abs/2102.10458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2102_10458.Beamsplitters
public import Papers.arxiv_2102_10458.Defs

import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2102_10458.ErrorAnalysis

/-!
# Concentration and Covering-Net Machinery for Algorithm 1

This module provides the probability and matrix-concentration tools used to prove the
probabilistic form of Theorem 3.7 and the headline Theorem 1.1 (`main_result`):

* `pmf_pi_bernstein`: elementary scalar Bernstein inequality on finite product `PMF`s.
* `hermitian_spectralOpNorm_le_two_mul_net` and `exists_quarter_net_complex_ball`: `(1/4)`-net
  reduction for the spectral norm of complex Hermitian matrices (size `≤ 81^m`).
* `roundRealMat`, `roundImagMat`, `roundRealWeight`, `roundImagWeight` and their exact
  quadratic-form, range (`≤ 1/2`), and summed-variance (`≤ 1`) bounds.
-/

public section

namespace Papers.arxiv_2102_10458

open Matrix Finset
open scoped BigOperators NNReal ENNReal

/-! ### Elementary scalar Bernstein inequality on `PMF.pi` -/

private theorem toEuclideanLin_ofLp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin M x).ofLp i = ∑ j : Fin n, M i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private theorem real_exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Complex.exp_bound (x := (x : ℂ)) (by simpa [Complex.norm_real] using hx) (n := 2)
    (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have hcast :
      Complex.exp (x : ℂ) - ((x : ℂ) ^ 0 / ↑(Nat.factorial 0) + (x : ℂ) ^ 1 / ↑(Nat.factorial 1)) =
        ((Real.exp x - (1 + x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
  have hfac : (((Nat.succ 2 : ℕ) : ℝ) * ((Nat.factorial 2 : ℕ) * (2 : ℕ) : ℝ)⁻¹) = 3 / 4 := by
    norm_num [Nat.factorial]
  rw [hfac, sq_abs] at h
  have hle := (abs_le.mp h).2
  nlinarith [sq_nonneg x]

private theorem sum_pi_toReal_mul_prod {ι : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (g : ∀ i, α i → ℝ) :
    ∑ ω : ∀ i, α i, (Cslib.Probability.PMF.pi p ω).toReal * ∏ i, g i (ω i) =
      ∏ i, ∑ a : α i, (p i a).toReal * g i a := by
  have hterm : ∀ ω : ∀ i, α i,
      (Cslib.Probability.PMF.pi p ω).toReal * ∏ i, g i (ω i) =
        ∏ i, (p i (ω i)).toReal * g i (ω i) := fun ω => by
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  exact (Fintype.prod_sum fun i a => (p i a).toReal * g i a).symm

private theorem pmf_pi_bernstein_upper {ι : Type*} {α : ι → Type*}
    [Fintype ι] [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (Y : ∀ i, α i → ℝ)
    (hmean : ∀ i, ∑ a, (p i a).toReal * Y i a = 0)
    (hbdd : ∀ i a, |Y i a| ≤ 1)
    {V t : ℝ} (hV : 0 < V)
    (hvar : ∑ i, ∑ a, (p i a).toReal * Y i a ^ 2 ≤ V)
    (ht0 : 0 ≤ t) (htV : t ≤ 2 * V) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | t ≤ ∑ i, Y i (ω i)}).toReal ≤
      Real.exp (-t ^ 2 / (4 * V)) := by
  classical
  set lam : ℝ := t / (2 * V)
  have hlam0 : 0 ≤ lam := div_nonneg ht0 (by positivity)
  have hlam1 : lam ≤ 1 := (div_le_one (by positivity)).mpr htV
  have hmgf_coord : ∀ i : ι,
      ∑ a : α i, (p i a).toReal * Real.exp (lam * Y i a) ≤
        Real.exp (lam ^ 2 * ∑ a : α i, (p i a).toReal * Y i a ^ 2) := by
    intro i
    have hsum1 : ∑ a : α i, (p i a).toReal = 1 := by
      have hts := (p i).tsum_coe
      rw [tsum_fintype] at hts
      have h1 := congrArg ENNReal.toReal hts
      rw [ENNReal.toReal_sum (fun a _ => (p i).apply_ne_top a), ENNReal.toReal_one] at h1
      exact h1
    have hle :
        ∑ a : α i, (p i a).toReal * Real.exp (lam * Y i a) ≤
          ∑ a : α i, (p i a).toReal * (1 + lam * Y i a + (lam * Y i a) ^ 2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      refine mul_le_mul_of_nonneg_left (real_exp_le_one_add_add_sq ?_) ENNReal.toReal_nonneg
      rw [abs_mul, abs_of_nonneg hlam0]
      nlinarith [hbdd i a, abs_nonneg (Y i a)]
    have hexpand :
        ∑ a : α i, (p i a).toReal * (1 + lam * Y i a + (lam * Y i a) ^ 2) =
          1 + lam ^ 2 * ∑ a : α i, (p i a).toReal * Y i a ^ 2 := by
      have hpt : ∀ a : α i,
          (p i a).toReal * (1 + lam * Y i a + (lam * Y i a) ^ 2) =
            (p i a).toReal + lam * ((p i a).toReal * Y i a) +
              lam ^ 2 * ((p i a).toReal * Y i a ^ 2) := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, hmean i, mul_zero, add_zero]
    rw [hexpand] at hle
    have hadd := Real.add_one_le_exp (lam ^ 2 * ∑ a : α i, (p i a).toReal * Y i a ^ 2)
    linarith
  have hmgf :
      ∑ ω : ∀ i, α i,
        (Cslib.Probability.PMF.pi p ω).toReal * Real.exp (lam * ∑ i, Y i (ω i)) ≤
        Real.exp (lam ^ 2 * V) := by
    have hrew : ∀ ω : ∀ i, α i,
        Real.exp (lam * ∑ i, Y i (ω i)) = ∏ i, Real.exp (lam * Y i (ω i)) := fun ω => by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hrew]
    rw [sum_pi_toReal_mul_prod p (fun i a => Real.exp (lam * Y i a))]
    calc ∏ i, ∑ a : α i, (p i a).toReal * Real.exp (lam * Y i a)
        ≤ ∏ i, Real.exp (lam ^ 2 * ∑ a : α i, (p i a).toReal * Y i a ^ 2) := by
          refine Finset.induction_on (Finset.univ : Finset ι) (by simp) fun j s hj ih => ?_
          rw [Finset.prod_insert hj, Finset.prod_insert hj]
          exact mul_le_mul (hmgf_coord j) ih
            (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
              mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * ∑ i, ∑ a : α i, (p i a).toReal * Y i a ^ 2) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (lam ^ 2 * V) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvar (sq_nonneg lam))
  have hmarkov :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | t ≤ ∑ i, Y i (ω i)}).toReal *
          Real.exp (lam * t) ≤
        ∑ ω : ∀ i, α i,
          (Cslib.Probability.PMF.pi p ω).toReal * Real.exp (lam * ∑ i, Y i (ω i)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hω
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam0)) ENNReal.toReal_nonneg
    · rw [zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hstep :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | t ≤ ∑ i, Y i (ω i)}).toReal ≤
        Real.exp (lam ^ 2 * V - lam * t) := by
    have hpos : 0 < Real.exp (lam * t) := Real.exp_pos _
    rw [Real.exp_sub, le_div_iff₀ hpos]
    exact hmarkov.trans hmgf
  refine hstep.trans_eq (congrArg Real.exp ?_)
  dsimp only [lam]
  field_simp [ne_of_gt hV]
  ring

theorem pmf_pi_bernstein {ι : Type*} {α : ι → Type*}
    [Fintype ι] [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (Y : ∀ i, α i → ℝ)
    (hmean : ∀ i, ∑ a, (p i a).toReal * Y i a = 0)
    (hbdd : ∀ i a, |Y i a| ≤ 1)
    {V t : ℝ} (hV : 0 < V)
    (hvar : ∑ i, ∑ a, (p i a).toReal * Y i a ^ 2 ≤ V)
    (ht0 : 0 ≤ t) (htV : t ≤ 2 * V) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | t ≤ |∑ i, Y i (ω i)|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (4 * V)) := by
  classical
  have hsplit := Cslib.Probability.PMF.toOuterMeasure_abs_sub_ge_toReal_le
    (Cslib.Probability.PMF.pi p) (fun ω => ∑ i, Y i (ω i)) 0 t
  simp only [sub_zero, zero_add, zero_sub] at hsplit
  have hup := pmf_pi_bernstein_upper p Y hmean hbdd hV hvar ht0 htV
  have hneg := pmf_pi_bernstein_upper p (fun i a => -Y i a)
    (fun i => by simp [mul_neg, Finset.sum_neg_distrib, hmean i])
    (fun i a => by simpa [abs_neg] using hbdd i a)
    hV (by simpa [neg_sq] using hvar) ht0 htV
  have hlow_eq : {ω : ∀ i, α i | ∑ i, Y i (ω i) ≤ -t} =
      {ω : ∀ i, α i | t ≤ ∑ i, -Y i (ω i)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  rw [hlow_eq] at hsplit
  linarith

/-! ### Hermitian `(1/4)`-net spectral norm bound -/

private theorem hermitian_exists_unit_eigvec_spectralOpNorm {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) :
    ∃ u : EuclideanSpace ℂ (Fin m), ‖u‖ = 1 ∧
      Matrix.OrderedSVD.spectralOpNorm H = |(inner ℂ u (Matrix.toEuclideanLin H u)).re| := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => |hH.eigenvalues i|) hne
  let u : EuclideanSpace ℂ (Fin m) := hH.eigenvectorBasis i0
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i0
  have hHu : Matrix.toEuclideanLin H u = (hH.eigenvalues i0 : ℂ) • u := by
    ext j
    rw [toEuclideanLin_ofLp]
    have hmv := congrFun (hH.mulVec_eigenvectorBasis i0) j
    simpa [u, Matrix.mulVec, dotProduct, RCLike.ofReal_eq_complex_ofReal] using hmv
  have hinner : |(inner ℂ u (Matrix.toEuclideanLin H u)).re| = |hH.eigenvalues i0| := by
    rw [hHu, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
    simp
  have hle1 : |hH.eigenvalues i0| ≤ Matrix.OrderedSVD.spectralOpNorm H := by
    have h := Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul H u
    rw [hHu, norm_smul, hu_norm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hle2 : Matrix.OrderedSVD.spectralOpNorm H ≤ |hH.eigenvalues i0| := by
    let U : Matrix.unitaryGroup (Fin m) ℂ := hH.eigenvectorUnitary
    have hSpec : H = (U : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun i : Fin m => (hH.eigenvalues i : ℂ)) *
        ((star U : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
    conv_lhs => rw [hSpec]
    rw [Matrix.OrderedSVD.spectralOpNorm_unitary_mul_mul_unitary,
      Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
    have hsq : ‖Matrix.toEuclideanLin (Matrix.diagonal fun i => (hH.eigenvalues i : ℂ)) x‖ ^ 2 ≤
        (|hH.eigenvalues i0| * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hxi :
          (Matrix.toEuclideanLin (Matrix.diagonal fun k => (hH.eigenvalues k : ℂ)) x).ofLp i =
            (hH.eigenvalues i : ℂ) * x.ofLp i := by
        rw [toEuclideanLin_ofLp]
        simp [Matrix.diagonal_apply]
      rw [hxi, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hi0_max i (Finset.mem_univ i)) 2) (sq_nonneg _)
    have hrhs_nn : 0 ≤ |hH.eigenvalues i0| * ‖x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg x)
    change ‖Matrix.toEuclideanLin (Matrix.diagonal fun i => (hH.eigenvalues i : ℂ)) x‖ ≤ _
    nlinarith [norm_nonneg
      (Matrix.toEuclideanLin (Matrix.diagonal fun i => (hH.eigenvalues i : ℂ)) x)]
  exact ⟨u, hu_norm, by rw [hinner]; exact le_antisymm hle2 hle1⟩

theorem hermitian_spectralOpNorm_le_two_mul_net {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {T : Finset (EuclideanSpace ℂ (Fin m))}
    (hT_ball : ∀ y ∈ T, ‖y‖ ≤ 1)
    (hT_cov : ∀ x : EuclideanSpace ℂ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ T, dist x y ≤ 1 / 4) :
    ∃ y ∈ T,
      Matrix.OrderedSVD.spectralOpNorm H ≤ 2 * |(inner ℂ y (Matrix.toEuclideanLin H y)).re| := by
  obtain ⟨u, hu_norm, hnorm_eq⟩ := hermitian_exists_unit_eigvec_spectralOpNorm hm hH
  obtain ⟨y, hyT, hdist⟩ := hT_cov u hu_norm.le
  have hy_norm : ‖y‖ ≤ 1 := hT_ball y hyT
  have hsub_norm : ‖u - y‖ ≤ 1 / 4 := by rwa [dist_eq_norm] at hdist
  have hdiff :
      inner ℂ u (Matrix.toEuclideanLin H u) - inner ℂ y (Matrix.toEuclideanLin H y) =
        inner ℂ (u - y) (Matrix.toEuclideanLin H u) +
          inner ℂ y (Matrix.toEuclideanLin H (u - y)) := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  have habs_diff :
      |(inner ℂ u (Matrix.toEuclideanLin H u)).re -
        (inner ℂ y (Matrix.toEuclideanLin H y)).re| ≤
        (1 / 2 : ℝ) * Matrix.OrderedSVD.spectralOpNorm H := by
    have hre : (inner ℂ u (Matrix.toEuclideanLin H u)).re -
        (inner ℂ y (Matrix.toEuclideanLin H y)).re =
        (inner ℂ u (Matrix.toEuclideanLin H u) - inner ℂ y (Matrix.toEuclideanLin H y)).re := by
      simp
    rw [hre]
    calc |(inner ℂ u (Matrix.toEuclideanLin H u) - inner ℂ y (Matrix.toEuclideanLin H y)).re|
        ≤ ‖inner ℂ u (Matrix.toEuclideanLin H u) - inner ℂ y (Matrix.toEuclideanLin H y)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖inner ℂ (u - y) (Matrix.toEuclideanLin H u) +
            inner ℂ y (Matrix.toEuclideanLin H (u - y))‖ := by rw [hdiff]
      _ ≤ ‖inner ℂ (u - y) (Matrix.toEuclideanLin H u)‖ +
            ‖inner ℂ y (Matrix.toEuclideanLin H (u - y))‖ := norm_add_le _ _
      _ ≤ ‖u - y‖ * ‖Matrix.toEuclideanLin H u‖ +
            ‖y‖ * ‖Matrix.toEuclideanLin H (u - y)‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖u - y‖ * (Matrix.OrderedSVD.spectralOpNorm H * ‖u‖) +
            ‖y‖ * (Matrix.OrderedSVD.spectralOpNorm H * ‖u - y‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul H u) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left
              (Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul H (u - y))
              (norm_nonneg _))
      _ ≤ (1 / 4 : ℝ) * (Matrix.OrderedSVD.spectralOpNorm H * 1) +
            1 * (Matrix.OrderedSVD.spectralOpNorm H * (1 / 4 : ℝ)) := by
          have hsp := Matrix.OrderedSVD.spectralOpNorm_nonneg H
          rw [hu_norm]
          have h1 : ‖u - y‖ * (Matrix.OrderedSVD.spectralOpNorm H * 1) ≤
              (1 / 4 : ℝ) * (Matrix.OrderedSVD.spectralOpNorm H * 1) :=
            mul_le_mul_of_nonneg_right hsub_norm (by positivity)
          have h2 : ‖y‖ * (Matrix.OrderedSVD.spectralOpNorm H * ‖u - y‖) ≤
              1 * (Matrix.OrderedSVD.spectralOpNorm H * (1 / 4 : ℝ)) :=
            mul_le_mul hy_norm (mul_le_mul_of_nonneg_left hsub_norm hsp)
              (mul_nonneg hsp (norm_nonneg _)) (by norm_num)
          linarith
      _ = (1 / 2 : ℝ) * Matrix.OrderedSVD.spectralOpNorm H := by ring
  refine ⟨y, hyT, ?_⟩
  have htri : |(inner ℂ u (Matrix.toEuclideanLin H u)).re| ≤
      |(inner ℂ y (Matrix.toEuclideanLin H y)).re| +
        |(inner ℂ u (Matrix.toEuclideanLin H u)).re -
          (inner ℂ y (Matrix.toEuclideanLin H y)).re| := by
    have := abs_sub_abs_le_abs_sub
      (inner ℂ u (Matrix.toEuclideanLin H u)).re (inner ℂ y (Matrix.toEuclideanLin H y)).re
    linarith
  linarith

theorem exists_quarter_net_complex_ball (m : ℕ) :
    ∃ T : Finset (EuclideanSpace ℂ (Fin m)),
      (T.card : ℝ) ≤ (81 : ℝ) ^ m ∧
      (∀ y ∈ T, ‖y‖ ≤ 1) ∧
      (∀ x : EuclideanSpace ℂ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ T, dist x y ≤ 1 / 4) := by
  have hlt_top :
      Cslib.Metric.internalCoveringNumber
        (Metric.closedBall (0 : EuclideanSpace ℂ (Fin m)) 1) (1 / 4 : ℝ) < ⊤ :=
    lt_of_le_of_lt
      (Cslib.Metric.internalCoveringNumber_le_packingNumber _ (by norm_num))
      (Cslib.Metric.packingNumber_closedBall_lt_top (0 : EuclideanSpace ℂ (Fin m))
        (by norm_num) (by norm_num))
  obtain ⟨T, hT_card, hT_mem, hT_cov⟩ := Cslib.Metric.exists_internalCover_of_lt_top hlt_top
  have hcard_le := Cslib.Metric.internalCoveringNumber_closedBall_toNat_le
    (0 : EuclideanSpace ℂ (Fin m)) (R := 1) (ε := 1 / 4) (by norm_num) (by norm_num)
  have htoNat : (Cslib.Metric.internalCoveringNumber
      (Metric.closedBall (0 : EuclideanSpace ℂ (Fin m)) 1) (1 / 4 : ℝ)).toNat = T.card := by
    rw [← hT_card]
    simp
  rw [htoNat] at hcard_le
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) = 2 * m := by
    have hmul := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin m))
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at hmul
    exact hmul.symm
  rw [hfinrank] at hcard_le
  have h81 : ((1 : ℝ) + 2 * 1 / (1 / 4 : ℝ)) ^ (2 * m) = (81 : ℝ) ^ m := by
    rw [show (1 : ℝ) + 2 * 1 / (1 / 4 : ℝ) = 9 by norm_num, pow_mul]
    norm_num
  rw [h81] at hcard_le
  refine ⟨T, hcard_le, fun y hy => ?_, fun x hx => ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hT_mem y hy
  · exact hT_cov x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

/-! ### Decomposition of `rawKernelEstimate - K` and off-diagonal quadratic-form bounds -/

/-- Single-sample real-beamsplitter estimator matrix for matching round `ℓ` and outcome `S`,
putting `(1_{i ∈ S} - 1_{j ∈ S}) / 2` in both `(i, j)` and `(j, i)` entries of each matched
pair `i < j`. -/
noncomputable def roundRealMat (m n : ℕ) (ℓ : Fin (matchingCount m))
    (S : FermionConfig m n) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j =>
    if matchingPartner m ℓ i = j ∧ i < j then
      ((((if i ∈ S.val then (1 : ℝ) else 0) - (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ)
    else if matchingPartner m ℓ j = i ∧ j < i then
      ((((if j ∈ S.val then (1 : ℝ) else 0) - (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ)
    else 0

/-- Single-sample imaginary-beamsplitter estimator matrix for matching round `ℓ` and outcome `S`,
putting `± i (1_{i ∈ S} - 1_{j ∈ S}) / 2` in the `(i, j)` and `(j, i)` entries of each matched
pair `i < j`. -/
noncomputable def roundImagMat (m n : ℕ) (ℓ : Fin (matchingCount m))
    (S : FermionConfig m n) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j =>
    if matchingPartner m ℓ i = j ∧ i < j then
      ((((if i ∈ S.val then (1 : ℝ) else 0) - (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) *
        Complex.I
    else if matchingPartner m ℓ j = i ∧ j < i then
      -((((if j ∈ S.val then (1 : ℝ) else 0) - (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) *
        Complex.I
    else 0

theorem roundRealMat_apply (m n : ℕ) (ℓ : Fin (matchingCount m))
    (S : FermionConfig m n) (i j : Fin m) :
    roundRealMat m n ℓ S i j =
      if matchingPartner m ℓ i = j ∧ i < j then
        ((((if i ∈ S.val then (1 : ℝ) else 0) - (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ)
      else if matchingPartner m ℓ j = i ∧ j < i then
        ((((if j ∈ S.val then (1 : ℝ) else 0) - (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ)
      else 0 := by rfl

theorem roundImagMat_apply (m n : ℕ) (ℓ : Fin (matchingCount m))
    (S : FermionConfig m n) (i j : Fin m) :
    roundImagMat m n ℓ S i j =
      if matchingPartner m ℓ i = j ∧ i < j then
        ((((if i ∈ S.val then (1 : ℝ) else 0) - (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) *
          Complex.I
      else if matchingPartner m ℓ j = i ∧ j < i then
        -((((if j ∈ S.val then (1 : ℝ) else 0) - (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) *
          Complex.I
      else 0 := by rfl

/-- Mode-wise real weight `w_a` satisfying `⟨u, roundRealMat ℓ S u⟩ = ∑_{a ∈ S} w_a` for the
real-beamsplitter matching round `ℓ`. -/
noncomputable def roundRealWeight (m : ℕ) (ℓ : Fin (matchingCount m))
    (u : EuclideanSpace ℂ (Fin m)) (a : Fin m) : ℝ :=
  let p := matchingPartner m ℓ a
  if a < p then (star (u.ofLp a) * u.ofLp p).re
  else if p < a then -(star (u.ofLp p) * u.ofLp a).re
  else 0

/-- Mode-wise real weight `w_a` satisfying `⟨u, roundImagMat ℓ S u⟩ = ∑_{a ∈ S} w_a` for the
imaginary-beamsplitter matching round `ℓ`. -/
noncomputable def roundImagWeight (m : ℕ) (ℓ : Fin (matchingCount m))
    (u : EuclideanSpace ℂ (Fin m)) (a : Fin m) : ℝ :=
  let p := matchingPartner m ℓ a
  if a < p then -(star (u.ofLp a) * u.ofLp p).im
  else if p < a then (star (u.ofLp p) * u.ofLp a).im
  else 0

private theorem inner_toEuclideanLin_eq_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (u : EuclideanSpace ℂ (Fin m)) :
    inner ℂ u (Matrix.toEuclideanLin M u) =
      ∑ i : Fin m, ∑ j : Fin m, star (u.ofLp i) * M i j * u.ofLp j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_ofLp, RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def]
  ring

theorem inner_roundRealMat_re {m n : ℕ} (ℓ : Fin (matchingCount m))
    (u : EuclideanSpace ℂ (Fin m)) (S : FermionConfig m n) :
    (inner ℂ u (Matrix.toEuclideanLin (roundRealMat m n ℓ S) u)).re =
      ∑ a : Fin m, roundRealWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) := by
  rw [inner_toEuclideanLin_eq_sum, Complex.re_sum]
  set p := matchingPartner m ℓ
  have hinv : ∀ a, p (p a) = a := matchingPartner_involutive m ℓ
  have hrow : ∀ i : Fin m,
      (∑ j : Fin m, star (u.ofLp i) * roundRealMat m n ℓ S i j * u.ofLp j).re =
        if i < p i then
          ((if i ∈ S.val then (1 : ℝ) else 0) - (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp i) * u.ofLp (p i)).re
        else if p i < i then
          ((if p i ∈ S.val then (1 : ℝ) else 0) - (if i ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp i) * u.ofLp (p i)).re
        else 0 := by
    intro i
    have hsum :
        ∑ j : Fin m, star (u.ofLp i) * roundRealMat m n ℓ S i j * u.ofLp j =
          star (u.ofLp i) * roundRealMat m n ℓ S i (p i) * u.ofLp (p i) := by
      refine Finset.sum_eq_single (p i) (fun j _ hjp => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      have h0 : roundRealMat m n ℓ S i j = 0 := by
        simp only [roundRealMat, Matrix.of_apply]
        have h1 : ¬ (matchingPartner m ℓ i = j ∧ i < j) := fun h => hjp h.1.symm
        have h2 : ¬ (matchingPartner m ℓ j = i ∧ j < i) := fun h =>
          hjp (by dsimp only [p]; rw [← h.1, matchingPartner_involutive])
        simp [h1, h2]
      simp [h0]
    rw [hsum]
    simp only [roundRealMat, Matrix.of_apply]
    by_cases hlt : i < p i
    · have hmatch : matchingPartner m ℓ i = p i := rfl
      simp only [hmatch, hlt, and_self, ↓reduceIte]
      have hcomm : star (u.ofLp i) *
          ((((if i ∈ S.val then (1 : ℝ) else 0) -
              (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * u.ofLp (p i) =
          ((((if i ∈ S.val then (1 : ℝ) else 0) -
              (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) *
            (star (u.ofLp i) * u.ofLp (p i)) := by ring
      rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    · by_cases hgt : p i < i
      · have hnot1 : ¬ (matchingPartner m ℓ i = p i ∧ i < p i) := fun h => hlt h.2
        have hmatch2 : matchingPartner m ℓ (p i) = i := hinv i
        rw [ite_eq_right hnot1, ite_eq_left ⟨hmatch2, hgt⟩, ite_eq_right hlt, ite_eq_left hgt]
        have hcomm : star (u.ofLp i) *
            ((((if p i ∈ S.val then (1 : ℝ) else 0) -
                (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * u.ofLp (p i) =
            ((((if p i ∈ S.val then (1 : ℝ) else 0) -
                (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) *
              (star (u.ofLp i) * u.ofLp (p i)) := by ring
        rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      · have heq : p i = i := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
        simp [heq]
  simp_rw [hrow]
  -- Pair `i` with `p i` using `Fintype.sum_equiv` via the involution `p`
  let e : Fin m ≃ Fin m := ⟨p, p, hinv, hinv⟩
  have hpair :
      ∀ f : Fin m → ℝ, ∑ i : Fin m, f i = (∑ i : Fin m, (f i + f (p i))) / 2 := fun f => by
    have he : ∑ i : Fin m, f (p i) = ∑ i : Fin m, f i := Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, he]; ring
  rw [hpair]
  have hsym : ∀ a : Fin m,
      (star (u.ofLp (p a)) * u.ofLp a).re = (star (u.ofLp a) * u.ofLp (p a)).re := fun a => by
    have : star (u.ofLp (p a)) * u.ofLp a = star (star (u.ofLp a) * u.ofLp (p a)) := by
      simp [star_mul, mul_comm]
    rw [this, Complex.star_def, Complex.conj_re]
  have hcombine : ∀ i : Fin m,
      ((if i < p i then
          ((if i ∈ S.val then (1 : ℝ) else 0) - (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp i) * u.ofLp (p i)).re
        else if p i < i then
          ((if p i ∈ S.val then (1 : ℝ) else 0) - (if i ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp i) * u.ofLp (p i)).re
        else 0) +
       (if p i < p (p i) then
          ((if p i ∈ S.val then (1 : ℝ) else 0) - (if p (p i) ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp (p i)) * u.ofLp (p (p i))).re
        else if p (p i) < p i then
          ((if p (p i) ∈ S.val then (1 : ℝ) else 0) - (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp (p i)) * u.ofLp (p (p i))).re
        else 0)) / 2 =
      (roundRealWeight m ℓ u i * (if i ∈ S.val then (1 : ℝ) else 0) +
       roundRealWeight m ℓ u (p i) * (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 := by
    intro i
    simp only [roundRealWeight, p, matchingPartner_involutive]
    by_cases hlt : i < matchingPartner m ℓ i
    · have hnot : ¬ matchingPartner m ℓ i < i := not_lt.mpr hlt.le
      simp only [hlt, hnot, ↓reduceIte, show (star (u.ofLp (matchingPartner m ℓ i)) * u.ofLp i).re =
        (star (u.ofLp i) * u.ofLp (matchingPartner m ℓ i)).re from hsym i]
      ring
    · by_cases hgt : matchingPartner m ℓ i < i
      · simp only [hlt, hgt, ↓reduceIte,
          show (star (u.ofLp (matchingPartner m ℓ i)) * u.ofLp i).re =
            (star (u.ofLp i) * u.ofLp (matchingPartner m ℓ i)).re from hsym i]
        ring
      · simp [hlt, hgt]
  rw [Finset.sum_div]
  calc ∑ i : Fin m, _
      = ∑ i : Fin m,
          (roundRealWeight m ℓ u i * (if i ∈ S.val then (1 : ℝ) else 0) +
           roundRealWeight m ℓ u (p i) * (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 :=
        Finset.sum_congr rfl fun i _ => hcombine i
    _ = (∑ i : Fin m,
          (roundRealWeight m ℓ u i * (if i ∈ S.val then (1 : ℝ) else 0) +
           roundRealWeight m ℓ u (p i) * (if p i ∈ S.val then (1 : ℝ) else 0))) / 2 := by
        rw [Finset.sum_div]
    _ = ∑ a : Fin m, roundRealWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) :=
        (hpair (fun a => roundRealWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0))).symm

theorem inner_roundImagMat_re {m n : ℕ} (ℓ : Fin (matchingCount m))
    (u : EuclideanSpace ℂ (Fin m)) (S : FermionConfig m n) :
    (inner ℂ u (Matrix.toEuclideanLin (roundImagMat m n ℓ S) u)).re =
      ∑ a : Fin m, roundImagWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) := by
  rw [inner_toEuclideanLin_eq_sum, Complex.re_sum]
  set p := matchingPartner m ℓ
  have hinv : ∀ a, p (p a) = a := matchingPartner_involutive m ℓ
  have hrow : ∀ i : Fin m,
      (∑ j : Fin m, star (u.ofLp i) * roundImagMat m n ℓ S i j * u.ofLp j).re =
        if i < p i then
          -((if i ∈ S.val then (1 : ℝ) else 0) - (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp i) * u.ofLp (p i)).im
        else if p i < i then
          ((if p i ∈ S.val then (1 : ℝ) else 0) - (if i ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp i) * u.ofLp (p i)).im
        else 0 := by
    intro i
    have hsum :
        ∑ j : Fin m, star (u.ofLp i) * roundImagMat m n ℓ S i j * u.ofLp j =
          star (u.ofLp i) * roundImagMat m n ℓ S i (p i) * u.ofLp (p i) := by
      refine Finset.sum_eq_single (p i) (fun j _ hjp => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      have h0 : roundImagMat m n ℓ S i j = 0 := by
        simp only [roundImagMat, Matrix.of_apply]
        have h1 : ¬ (matchingPartner m ℓ i = j ∧ i < j) := fun h => hjp h.1.symm
        have h2 : ¬ (matchingPartner m ℓ j = i ∧ j < i) := fun h =>
          hjp (by dsimp only [p]; rw [← h.1, matchingPartner_involutive])
        simp [h1, h2]
      simp [h0]
    rw [hsum]
    simp only [roundImagMat, Matrix.of_apply]
    by_cases hlt : i < p i
    · have hmatch : matchingPartner m ℓ i = p i := rfl
      simp only [hmatch, hlt, and_self, ↓reduceIte]
      have hcomm : star (u.ofLp i) *
          (((((if i ∈ S.val then (1 : ℝ) else 0) -
              (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I) * u.ofLp (p i) =
          ((((if i ∈ S.val then (1 : ℝ) else 0) -
              (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) *
            (Complex.I * (star (u.ofLp i) * u.ofLp (p i))) := by ring
      rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, Complex.I_re, Complex.I_im]
      ring
    · by_cases hgt : p i < i
      · have hnot1 : ¬ (matchingPartner m ℓ i = p i ∧ i < p i) := fun h => hlt h.2
        have hmatch2 : matchingPartner m ℓ (p i) = i := hinv i
        rw [ite_eq_right hnot1, ite_eq_left ⟨hmatch2, hgt⟩, ite_eq_right hlt, ite_eq_left hgt]
        have hcomm : star (u.ofLp i) *
            (-((((if p i ∈ S.val then (1 : ℝ) else 0) -
                (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I) * u.ofLp (p i) =
            (-((((if p i ∈ S.val then (1 : ℝ) else 0) -
                (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ)) *
              (Complex.I * (star (u.ofLp i) * u.ofLp (p i))) := by ring
        rw [hcomm, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.mul_re, Complex.I_re,
          Complex.I_im]
        ring
      · have heq : p i = i := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
        simp [heq]
  simp_rw [hrow]
  let e : Fin m ≃ Fin m := ⟨p, p, hinv, hinv⟩
  have hpair :
      ∀ f : Fin m → ℝ, ∑ i : Fin m, f i = (∑ i : Fin m, (f i + f (p i))) / 2 := fun f => by
    have he : ∑ i : Fin m, f (p i) = ∑ i : Fin m, f i := Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, he]; ring
  rw [hpair]
  have hasym : ∀ a : Fin m,
      (star (u.ofLp (p a)) * u.ofLp a).im = -(star (u.ofLp a) * u.ofLp (p a)).im := fun a => by
    have : star (u.ofLp (p a)) * u.ofLp a = star (star (u.ofLp a) * u.ofLp (p a)) := by
      simp [star_mul, mul_comm]
    rw [this, Complex.star_def, Complex.conj_im]
  have hcombine : ∀ i : Fin m,
      ((if i < p i then
          -((if i ∈ S.val then (1 : ℝ) else 0) - (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp i) * u.ofLp (p i)).im
        else if p i < i then
          ((if p i ∈ S.val then (1 : ℝ) else 0) - (if i ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp i) * u.ofLp (p i)).im
        else 0) +
       (if p i < p (p i) then
          -((if p i ∈ S.val then (1 : ℝ) else 0) - (if p (p i) ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp (p i)) * u.ofLp (p (p i))).im
        else if p (p i) < p i then
          ((if p (p i) ∈ S.val then (1 : ℝ) else 0) - (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 *
            (star (u.ofLp (p i)) * u.ofLp (p (p i))).im
        else 0)) / 2 =
      (roundImagWeight m ℓ u i * (if i ∈ S.val then (1 : ℝ) else 0) +
       roundImagWeight m ℓ u (p i) * (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 := by
    intro i
    simp only [roundImagWeight, p, matchingPartner_involutive]
    by_cases hlt : i < matchingPartner m ℓ i
    · have hnot : ¬ matchingPartner m ℓ i < i := not_lt.mpr hlt.le
      simp only [hlt, hnot, ↓reduceIte,
        show (star (u.ofLp (matchingPartner m ℓ i)) * u.ofLp i).im =
          -(star (u.ofLp i) * u.ofLp (matchingPartner m ℓ i)).im from hasym i]
      ring
    · by_cases hgt : matchingPartner m ℓ i < i
      · simp only [hlt, hgt, ↓reduceIte,
          show (star (u.ofLp (matchingPartner m ℓ i)) * u.ofLp i).im =
            -(star (u.ofLp i) * u.ofLp (matchingPartner m ℓ i)).im from hasym i]
        ring
      · simp [hlt, hgt]
  rw [Finset.sum_div]
  calc ∑ i : Fin m, _
      = ∑ i : Fin m,
          (roundImagWeight m ℓ u i * (if i ∈ S.val then (1 : ℝ) else 0) +
           roundImagWeight m ℓ u (p i) * (if p i ∈ S.val then (1 : ℝ) else 0)) / 2 :=
        Finset.sum_congr rfl fun i _ => hcombine i
    _ = (∑ i : Fin m,
          (roundImagWeight m ℓ u i * (if i ∈ S.val then (1 : ℝ) else 0) +
           roundImagWeight m ℓ u (p i) * (if p i ∈ S.val then (1 : ℝ) else 0))) / 2 := by
        rw [Finset.sum_div]
    _ = ∑ a : Fin m, roundImagWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) :=
        (hpair (fun a => roundImagWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0))).symm

theorem abs_roundRealQuad_le_half {m n : ℕ} (ℓ : Fin (matchingCount m))
    {u : EuclideanSpace ℂ (Fin m)} (hu : ‖u‖ ≤ 1) (S : FermionConfig m n) :
    |∑ a : Fin m, roundRealWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0)| ≤ 1 / 2 := by
  set p := matchingPartner m ℓ
  have hinv : ∀ a, p (p a) = a := matchingPartner_involutive m ℓ
  let e : Fin m ≃ Fin m := ⟨p, p, hinv, hinv⟩
  have hpair :
      ∑ a : Fin m, roundRealWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) =
        (∑ a : Fin m,
          (roundRealWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) +
           roundRealWeight m ℓ u (p a) * (if p a ∈ S.val then (1 : ℝ) else 0))) / 2 := by
    have he : ∑ a : Fin m, roundRealWeight m ℓ u (p a) * (if p a ∈ S.val then (1 : ℝ) else 0) =
        ∑ a : Fin m, roundRealWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, he]; ring
  rw [hpair, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbound :
      |∑ a : Fin m,
        (roundRealWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) +
         roundRealWeight m ℓ u (p a) * (if p a ∈ S.val then (1 : ℝ) else 0))| ≤ 1 := by
    calc |∑ a : Fin m, _|
        ≤ ∑ a : Fin m,
            |roundRealWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) +
             roundRealWeight m ℓ u (p a) * (if p a ∈ S.val then (1 : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin m, (‖u.ofLp a‖ ^ 2 + ‖u.ofLp (p a)‖ ^ 2) / 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hsym : (star (u.ofLp (p a)) * u.ofLp a).re =
              (star (u.ofLp a) * u.ofLp (p a)).re := by
            have : star (u.ofLp (p a)) * u.ofLp a = star (star (u.ofLp a) * u.ofLp (p a)) := by
              simp [star_mul, mul_comm]
            rw [this, Complex.star_def, Complex.conj_re]
          have hind : |(if a ∈ S.val then (1 : ℝ) else 0) -
              (if p a ∈ S.val then (1 : ℝ) else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          have hre_le : |(star (u.ofLp a) * u.ofLp (p a)).re| ≤
              ‖u.ofLp a‖ * ‖u.ofLp (p a)‖ := by
            calc |(star (u.ofLp a) * u.ofLp (p a)).re|
                ≤ ‖star (u.ofLp a) * u.ofLp (p a)‖ := Complex.abs_re_le_norm _
              _ = ‖u.ofLp a‖ * ‖u.ofLp (p a)‖ := by rw [norm_mul, norm_star]
          have hsq : ‖u.ofLp a‖ * ‖u.ofLp (p a)‖ ≤
              (‖u.ofLp a‖ ^ 2 + ‖u.ofLp (p a)‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖u.ofLp a‖ - ‖u.ofLp (p a)‖)]
          simp only [roundRealWeight, p, matchingPartner_involutive]
          by_cases hlt : a < matchingPartner m ℓ a
          · have hnot : ¬ matchingPartner m ℓ a < a := not_lt.mpr hlt.le
            simp only [hlt, hnot, ↓reduceIte]
            have hfac :
                (star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).re *
                    (if a ∈ S.val then (1 : ℝ) else 0) +
                  -(star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).re *
                    (if matchingPartner m ℓ a ∈ S.val then (1 : ℝ) else 0) =
                (star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).re *
                  ((if a ∈ S.val then (1 : ℝ) else 0) -
                    (if matchingPartner m ℓ a ∈ S.val then (1 : ℝ) else 0)) := by
              ring
            rw [hfac, abs_mul]
            nlinarith [abs_nonneg (star (u.ofLp a) * u.ofLp (p a)).re,
              abs_nonneg ((if a ∈ S.val then (1 : ℝ) else 0) -
                (if p a ∈ S.val then (1 : ℝ) else 0))]
          · by_cases hgt : matchingPartner m ℓ a < a
            · simp only [hlt, hgt, ↓reduceIte,
                show (star (u.ofLp (matchingPartner m ℓ a)) * u.ofLp a).re =
                  (star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).re from hsym]
              have hfac :
                  -(star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).re *
                      (if a ∈ S.val then (1 : ℝ) else 0) +
                    (star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).re *
                      (if matchingPartner m ℓ a ∈ S.val then (1 : ℝ) else 0) =
                  -((star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).re *
                    ((if a ∈ S.val then (1 : ℝ) else 0) -
                      (if matchingPartner m ℓ a ∈ S.val then (1 : ℝ) else 0))) := by ring
              rw [hfac, abs_neg, abs_mul]
              nlinarith [abs_nonneg (star (u.ofLp a) * u.ofLp (p a)).re,
                abs_nonneg ((if a ∈ S.val then (1 : ℝ) else 0) -
                  (if p a ∈ S.val then (1 : ℝ) else 0))]
            · simp only [hlt, hgt, ↓reduceIte, zero_mul, add_zero, abs_zero]
              positivity
      _ = ‖u‖ ^ 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          have he : ∑ a : Fin m, ‖u.ofLp (p a)‖ ^ 2 = ∑ a : Fin m, ‖u.ofLp a‖ ^ 2 :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
          rw [he, ← EuclideanSpace.norm_sq_eq]; ring
      _ ≤ 1 := by nlinarith [norm_nonneg u]
  linarith

theorem abs_roundImagQuad_le_half {m n : ℕ} (ℓ : Fin (matchingCount m))
    {u : EuclideanSpace ℂ (Fin m)} (hu : ‖u‖ ≤ 1) (S : FermionConfig m n) :
    |∑ a : Fin m, roundImagWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0)| ≤ 1 / 2 := by
  set p := matchingPartner m ℓ
  have hinv : ∀ a, p (p a) = a := matchingPartner_involutive m ℓ
  let e : Fin m ≃ Fin m := ⟨p, p, hinv, hinv⟩
  have hpair :
      ∑ a : Fin m, roundImagWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) =
        (∑ a : Fin m,
          (roundImagWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) +
           roundImagWeight m ℓ u (p a) * (if p a ∈ S.val then (1 : ℝ) else 0))) / 2 := by
    have he : ∑ a : Fin m, roundImagWeight m ℓ u (p a) * (if p a ∈ S.val then (1 : ℝ) else 0) =
        ∑ a : Fin m, roundImagWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, he]; ring
  rw [hpair, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbound :
      |∑ a : Fin m,
        (roundImagWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) +
         roundImagWeight m ℓ u (p a) * (if p a ∈ S.val then (1 : ℝ) else 0))| ≤ 1 := by
    calc |∑ a : Fin m, _|
        ≤ ∑ a : Fin m,
            |roundImagWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0) +
             roundImagWeight m ℓ u (p a) * (if p a ∈ S.val then (1 : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin m, (‖u.ofLp a‖ ^ 2 + ‖u.ofLp (p a)‖ ^ 2) / 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hasym : (star (u.ofLp (p a)) * u.ofLp a).im =
              -(star (u.ofLp a) * u.ofLp (p a)).im := by
            have : star (u.ofLp (p a)) * u.ofLp a = star (star (u.ofLp a) * u.ofLp (p a)) := by
              simp [star_mul, mul_comm]
            rw [this, Complex.star_def, Complex.conj_im]
          have hind : |(if a ∈ S.val then (1 : ℝ) else 0) -
              (if p a ∈ S.val then (1 : ℝ) else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          have him_le : |(star (u.ofLp a) * u.ofLp (p a)).im| ≤
              ‖u.ofLp a‖ * ‖u.ofLp (p a)‖ := by
            calc |(star (u.ofLp a) * u.ofLp (p a)).im|
                ≤ ‖star (u.ofLp a) * u.ofLp (p a)‖ := Complex.abs_im_le_norm _
              _ = ‖u.ofLp a‖ * ‖u.ofLp (p a)‖ := by rw [norm_mul, norm_star]
          have hsq : ‖u.ofLp a‖ * ‖u.ofLp (p a)‖ ≤
              (‖u.ofLp a‖ ^ 2 + ‖u.ofLp (p a)‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖u.ofLp a‖ - ‖u.ofLp (p a)‖)]
          simp only [roundImagWeight, p, matchingPartner_involutive]
          by_cases hlt : a < matchingPartner m ℓ a
          · have hnot : ¬ matchingPartner m ℓ a < a := not_lt.mpr hlt.le
            simp only [hlt, hnot, ↓reduceIte]
            have hfac :
                -(star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).im *
                    (if a ∈ S.val then (1 : ℝ) else 0) +
                  (star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).im *
                    (if matchingPartner m ℓ a ∈ S.val then (1 : ℝ) else 0) =
                -((star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).im *
                  ((if a ∈ S.val then (1 : ℝ) else 0) -
                    (if matchingPartner m ℓ a ∈ S.val then (1 : ℝ) else 0))) := by ring
            rw [hfac, abs_neg, abs_mul]
            nlinarith [abs_nonneg (star (u.ofLp a) * u.ofLp (p a)).im,
              abs_nonneg ((if a ∈ S.val then (1 : ℝ) else 0) -
                (if p a ∈ S.val then (1 : ℝ) else 0))]
          · by_cases hgt : matchingPartner m ℓ a < a
            · simp only [hlt, hgt, ↓reduceIte,
                show (star (u.ofLp (matchingPartner m ℓ a)) * u.ofLp a).im =
                  -(star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).im from hasym, neg_neg]
              have hfac :
                  -(star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).im *
                      (if a ∈ S.val then (1 : ℝ) else 0) +
                    (star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).im *
                      (if matchingPartner m ℓ a ∈ S.val then (1 : ℝ) else 0) =
                  -((star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).im *
                    ((if a ∈ S.val then (1 : ℝ) else 0) -
                      (if matchingPartner m ℓ a ∈ S.val then (1 : ℝ) else 0))) := by ring
              rw [hfac, abs_neg, abs_mul]
              nlinarith [abs_nonneg (star (u.ofLp a) * u.ofLp (p a)).im,
                abs_nonneg ((if a ∈ S.val then (1 : ℝ) else 0) -
                  (if p a ∈ S.val then (1 : ℝ) else 0))]
            · simp only [hlt, hgt, ↓reduceIte, zero_mul, add_zero, abs_zero]
              positivity
      _ = ‖u‖ ^ 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          have he : ∑ a : Fin m, ‖u.ofLp (p a)‖ ^ 2 = ∑ a : Fin m, ‖u.ofLp a‖ ^ 2 :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
          rw [he, ← EuclideanSpace.norm_sq_eq]; ring
      _ ≤ 1 := by nlinarith [norm_nonneg u]
  linarith

theorem sum_roundRealWeight_sq_le {m : ℕ} {u : EuclideanSpace ℂ (Fin m)} (hu : ‖u‖ ≤ 1) :
    ∑ ℓ : Fin (matchingCount m), ∑ a : Fin m, roundRealWeight m ℓ u a ^ 2 ≤ 1 := by
  rw [Finset.sum_comm]
  have hmode : ∀ a : Fin m,
      ∑ ℓ : Fin (matchingCount m), roundRealWeight m ℓ u a ^ 2 ≤
        ‖u.ofLp a‖ ^ 2 * ‖u‖ ^ 2 := by
    intro a
    have hpt : ∀ ℓ : Fin (matchingCount m),
        roundRealWeight m ℓ u a ^ 2 ≤
          if matchingPartner m ℓ a = a then 0
          else ‖u.ofLp a‖ ^ 2 * ‖u.ofLp (matchingPartner m ℓ a)‖ ^ 2 := by
      intro ℓ
      simp only [roundRealWeight]
      by_cases hlt : a < matchingPartner m ℓ a
      · have hne : matchingPartner m ℓ a ≠ a := ne_of_gt hlt
        simp only [hlt, hne, ↓reduceIte]
        have h1 : |(star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).re| ≤
            ‖u.ofLp a‖ * ‖u.ofLp (matchingPartner m ℓ a)‖ :=
          (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow] at h2
        exact h2
      · by_cases hgt : matchingPartner m ℓ a < a
        · have hne : matchingPartner m ℓ a ≠ a := ne_of_lt hgt
          simp only [hlt, hgt, hne, ↓reduceIte, neg_sq]
          have h1 : |(star (u.ofLp (matchingPartner m ℓ a)) * u.ofLp a).re| ≤
              ‖u.ofLp (matchingPartner m ℓ a)‖ * ‖u.ofLp a‖ :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs, mul_pow] at h2
          linarith
        · have heq : matchingPartner m ℓ a = a := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
          simp [heq]
    let S_act := Finset.univ.filter (fun ℓ : Fin (matchingCount m) => matchingPartner m ℓ a ≠ a)
    have hinj :
        Set.InjOn (fun ℓ => matchingPartner m ℓ a) (S_act : Set (Fin (matchingCount m))) := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      have hne : a ≠ matchingPartner m ℓ₁ a := Ne.symm (Finset.mem_filter.mp hℓ₁).2
      have h1 := pairRound_unique m a (matchingPartner m ℓ₁ a) hne ℓ₁ rfl
      have h2 := pairRound_unique m a (matchingPartner m ℓ₁ a) hne ℓ₂ heq.symm
      exact h1.trans h2.symm
    calc ∑ ℓ : Fin (matchingCount m), roundRealWeight m ℓ u a ^ 2
        ≤ ∑ ℓ : Fin (matchingCount m),
            if matchingPartner m ℓ a = a then 0
            else ‖u.ofLp a‖ ^ 2 * ‖u.ofLp (matchingPartner m ℓ a)‖ ^ 2 :=
          Finset.sum_le_sum fun ℓ _ => hpt ℓ
      _ = ∑ ℓ ∈ S_act, ‖u.ofLp a‖ ^ 2 * ‖u.ofLp (matchingPartner m ℓ a)‖ ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun ℓ => matchingPartner m ℓ a = a)]
          have hz : ∑ ℓ ∈ Finset.univ.filter (fun ℓ => matchingPartner m ℓ a = a),
              (if matchingPartner m ℓ a = a then (0 : ℝ)
              else ‖u.ofLp a‖ ^ 2 * ‖u.ofLp (matchingPartner m ℓ a)‖ ^ 2) = 0 :=
            Finset.sum_eq_zero fun ℓ hℓ => by simp [(Finset.mem_filter.mp hℓ).2]
          rw [hz, zero_add]
          refine Finset.sum_congr rfl fun ℓ hℓ => by simp [(Finset.mem_filter.mp hℓ).2]
      _ = ∑ b ∈ S_act.image (fun ℓ => matchingPartner m ℓ a),
            ‖u.ofLp a‖ ^ 2 * ‖u.ofLp b‖ ^ 2 :=
          (Finset.sum_image (f := fun b : Fin m => ‖u.ofLp a‖ ^ 2 * ‖u.ofLp b‖ ^ 2)
            (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ h => hinj hℓ₁ hℓ₂ h)).symm
      _ ≤ ∑ b : Fin m, ‖u.ofLp a‖ ^ 2 * ‖u.ofLp b‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ‖u.ofLp a‖ ^ 2 * ‖u‖ ^ 2 := by
          rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  calc ∑ a : Fin m, ∑ ℓ : Fin (matchingCount m), roundRealWeight m ℓ u a ^ 2
      ≤ ∑ a : Fin m, ‖u.ofLp a‖ ^ 2 * ‖u‖ ^ 2 := Finset.sum_le_sum fun a _ => hmode a
    _ = ‖u‖ ^ 2 * ‖u‖ ^ 2 := by rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]
    _ ≤ 1 := by nlinarith [sq_nonneg ‖u‖]

theorem sum_roundImagWeight_sq_le {m : ℕ} {u : EuclideanSpace ℂ (Fin m)} (hu : ‖u‖ ≤ 1) :
    ∑ ℓ : Fin (matchingCount m), ∑ a : Fin m, roundImagWeight m ℓ u a ^ 2 ≤ 1 := by
  rw [Finset.sum_comm]
  have hmode : ∀ a : Fin m,
      ∑ ℓ : Fin (matchingCount m), roundImagWeight m ℓ u a ^ 2 ≤
        ‖u.ofLp a‖ ^ 2 * ‖u‖ ^ 2 := by
    intro a
    have hpt : ∀ ℓ : Fin (matchingCount m),
        roundImagWeight m ℓ u a ^ 2 ≤
          if matchingPartner m ℓ a = a then 0
          else ‖u.ofLp a‖ ^ 2 * ‖u.ofLp (matchingPartner m ℓ a)‖ ^ 2 := by
      intro ℓ
      simp only [roundImagWeight]
      by_cases hlt : a < matchingPartner m ℓ a
      · have hne : matchingPartner m ℓ a ≠ a := ne_of_gt hlt
        simp only [hlt, hne, ↓reduceIte, neg_sq]
        have h1 : |(star (u.ofLp a) * u.ofLp (matchingPartner m ℓ a)).im| ≤
            ‖u.ofLp a‖ * ‖u.ofLp (matchingPartner m ℓ a)‖ :=
          (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_star])
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow] at h2
        exact h2
      · by_cases hgt : matchingPartner m ℓ a < a
        · have hne : matchingPartner m ℓ a ≠ a := ne_of_lt hgt
          simp only [hlt, hgt, hne, ↓reduceIte]
          have h1 : |(star (u.ofLp (matchingPartner m ℓ a)) * u.ofLp a).im| ≤
              ‖u.ofLp (matchingPartner m ℓ a)‖ * ‖u.ofLp a‖ :=
            (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_star])
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs, mul_pow] at h2
          linarith
        · have heq : matchingPartner m ℓ a = a := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
          simp [heq]
    let S_act := Finset.univ.filter (fun ℓ : Fin (matchingCount m) => matchingPartner m ℓ a ≠ a)
    have hinj :
        Set.InjOn (fun ℓ => matchingPartner m ℓ a) (S_act : Set (Fin (matchingCount m))) := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      have hne : a ≠ matchingPartner m ℓ₁ a := Ne.symm (Finset.mem_filter.mp hℓ₁).2
      have h1 := pairRound_unique m a (matchingPartner m ℓ₁ a) hne ℓ₁ rfl
      have h2 := pairRound_unique m a (matchingPartner m ℓ₁ a) hne ℓ₂ heq.symm
      exact h1.trans h2.symm
    calc ∑ ℓ : Fin (matchingCount m), roundImagWeight m ℓ u a ^ 2
        ≤ ∑ ℓ : Fin (matchingCount m),
            if matchingPartner m ℓ a = a then 0
            else ‖u.ofLp a‖ ^ 2 * ‖u.ofLp (matchingPartner m ℓ a)‖ ^ 2 :=
          Finset.sum_le_sum fun ℓ _ => hpt ℓ
      _ = ∑ ℓ ∈ S_act, ‖u.ofLp a‖ ^ 2 * ‖u.ofLp (matchingPartner m ℓ a)‖ ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun ℓ => matchingPartner m ℓ a = a)]
          have hz : ∑ ℓ ∈ Finset.univ.filter (fun ℓ => matchingPartner m ℓ a = a),
              (if matchingPartner m ℓ a = a then (0 : ℝ)
              else ‖u.ofLp a‖ ^ 2 * ‖u.ofLp (matchingPartner m ℓ a)‖ ^ 2) = 0 :=
            Finset.sum_eq_zero fun ℓ hℓ => by simp [(Finset.mem_filter.mp hℓ).2]
          rw [hz, zero_add]
          refine Finset.sum_congr rfl fun ℓ hℓ => by simp [(Finset.mem_filter.mp hℓ).2]
      _ = ∑ b ∈ S_act.image (fun ℓ => matchingPartner m ℓ a),
            ‖u.ofLp a‖ ^ 2 * ‖u.ofLp b‖ ^ 2 :=
          (Finset.sum_image (f := fun b : Fin m => ‖u.ofLp a‖ ^ 2 * ‖u.ofLp b‖ ^ 2)
            (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ h => hinj hℓ₁ hℓ₂ h)).symm
      _ ≤ ∑ b : Fin m, ‖u.ofLp a‖ ^ 2 * ‖u.ofLp b‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ‖u.ofLp a‖ ^ 2 * ‖u‖ ^ 2 := by
          rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  calc ∑ a : Fin m, ∑ ℓ : Fin (matchingCount m), roundImagWeight m ℓ u a ^ 2
      ≤ ∑ a : Fin m, ‖u.ofLp a‖ ^ 2 * ‖u‖ ^ 2 := Finset.sum_le_sum fun a _ => hmode a
    _ = ‖u‖ ^ 2 * ‖u‖ ^ 2 := by rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]
    _ ≤ 1 := by nlinarith [sq_nonneg ‖u‖]


end Papers.arxiv_2102_10458
