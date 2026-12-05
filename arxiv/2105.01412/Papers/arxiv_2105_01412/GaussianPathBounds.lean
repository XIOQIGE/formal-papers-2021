module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Modulus
public import PaperLib.Probability.FunctionalLimit.PathFunctionals
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Pathwise Calculus, Multivariate Gaussian Box Bounds, and Bulinskaya Lemma

Reusable pathwise calculus, Gaussian covariance/density upper bounds, and Bulinskaya's
close-zeros estimate on `C(unitInterval, ℝ)` supporting Proposition `gauss-lemm`.
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

public section

section Definitions

/-- Pathwise continuous differentiability on `[0, 1]`. -/
@[expose]
def HasPathDeriv (y y' : C(unitInterval, ℝ)) : Prop :=
  ∀ t : unitInterval,
    HasDerivWithinAt (Set.IccExtend zero_le_one y) (y' t) (Set.Icc (0 : ℝ) 1) t.1

theorem hasPathDeriv_iff (y y' : C(unitInterval, ℝ)) :
    HasPathDeriv y y' ↔ ∀ t : unitInterval,
      HasDerivWithinAt (Set.IccExtend zero_le_one y) (y' t) (Set.Icc (0 : ℝ) 1) t.1 :=
  Iff.rfl

/-- Covariance kernel `C_Y(t, s) = Cov(Y(t), Y(s))`. -/
@[expose]
noncomputable def covKernel {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → C(unitInterval, ℝ)) (P : Measure Ω) (t s : unitInterval) : ℝ :=
  cov[fun ω ↦ Y ω t, fun ω ↦ Y ω s; P]

theorem covKernel_def {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → C(unitInterval, ℝ)) (P : Measure Ω) (t s : unitInterval) :
    covKernel Y P t s = cov[fun ω ↦ Y ω t, fun ω ↦ Y ω s; P] :=
  rfl

/-- Correlation kernel `r_Y(t, s) = C_Y(t, s) / sqrt(C_Y(t, t) * C_Y(s, s))`. -/
@[expose]
noncomputable def corrKernel {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → C(unitInterval, ℝ)) (P : Measure Ω) (t s : unitInterval) : ℝ :=
  covKernel Y P t s / Real.sqrt (covKernel Y P t t * covKernel Y P s s)

theorem corrKernel_def {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → C(unitInterval, ℝ)) (P : Measure Ω) (t s : unitInterval) :
    corrKernel Y P t s =
      covKernel Y P t s / Real.sqrt (covKernel Y P t t * covKernel Y P s s) :=
  rfl

/-- Finite-dimensional correlation matrix `R_{t_1, ..., t_l}`. -/
@[expose]
noncomputable def corrMatrix {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → C(unitInterval, ℝ)) (P : Measure Ω) {l : ℕ}
    (t : Fin l → unitInterval) : Matrix (Fin l) (Fin l) ℝ :=
  fun i j ↦ corrKernel Y P (t i) (t j)

theorem corrMatrix_apply {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → C(unitInterval, ℝ)) (P : Measure Ω) {l : ℕ}
    (t : Fin l → unitInterval) (i j : Fin l) :
    corrMatrix Y P t i j = corrKernel Y P (t i) (t j) :=
  rfl

/-- Minimum pairwise separation `min_{i ≠ j} |t_i - t_j|` for `l ≥ 2` points in `[0, 1]`. -/
@[expose]
noncomputable def minGap {l : ℕ} (t : Fin l → unitInterval) : ℝ :=
  if h : 2 ≤ l then
    Finset.inf'
      (Finset.univ.filter fun p : Fin l × Fin l ↦ p.1 ≠ p.2)
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
      (fun p ↦ |(t p.1 : ℝ) - (t p.2 : ℝ)|)
  else 0

theorem le_minGap_of_forall {l : ℕ} (hl : 2 ≤ l) (t : Fin l → unitInterval) {d : ℝ}
    (hd : ∀ i j : Fin l, i ≠ j → d ≤ |(t i : ℝ) - (t j : ℝ)|) :
    d ≤ minGap t := by
  rw [minGap]
  split_ifs
  refine Finset.le_inf' _ _ fun p hp ↦ hd p.1 p.2 (Finset.mem_filter.mp hp).2

/-- Joint `(Y, Y', Y'')` process indexed by `Fin 3 × unitInterval`. -/
@[expose]
def jetProcess {Ω : Type*} (Y Y' Y'' : Ω → C(unitInterval, ℝ)) :
    Fin 3 × unitInterval → Ω → ℝ
  | (0, t), ω => Y ω t
  | (1, t), ω => Y' ω t
  | (2, t), ω => Y'' ω t

@[simp]
theorem jetProcess_zero {Ω : Type*} (Y Y' Y'' : Ω → C(unitInterval, ℝ))
    (t : unitInterval) (ω : Ω) : jetProcess Y Y' Y'' (0, t) ω = Y ω t := rfl

@[simp]
theorem jetProcess_one {Ω : Type*} (Y Y' Y'' : Ω → C(unitInterval, ℝ))
    (t : unitInterval) (ω : Ω) : jetProcess Y Y' Y'' (1, t) ω = Y' ω t := rfl

@[simp]
theorem jetProcess_two {Ω : Type*} (Y Y' Y'' : Ω → C(unitInterval, ℝ))
    (t : unitInterval) (ω : Ω) : jetProcess Y Y' Y'' (2, t) ω = Y'' ω t := rfl

/-- Joint `3l × 3l` covariance matrix of `(Y(t_i), Y'(t_i), Y''(t_i))`. -/
@[expose]
noncomputable def jetCovMatrix {Ω : Type*} [MeasurableSpace Ω]
    (Y Y' Y'' : Ω → C(unitInterval, ℝ)) (P : Measure Ω) {l : ℕ}
    (t : Fin l → unitInterval) : Matrix (Fin 3 × Fin l) (Fin 3 × Fin l) ℝ :=
  fun a b ↦ cov[jetProcess Y Y' Y'' (a.1, t a.2), jetProcess Y Y' Y'' (b.1, t b.2); P]

theorem jetCovMatrix_apply {Ω : Type*} [MeasurableSpace Ω]
    (Y Y' Y'' : Ω → C(unitInterval, ℝ)) (P : Measure Ω) {l : ℕ}
    (t : Fin l → unitInterval) (a b : Fin 3 × Fin l) :
    jetCovMatrix Y Y' Y'' P t a b =
      cov[jetProcess Y Y' Y'' (a.1, t a.2), jetProcess Y Y' Y'' (b.1, t b.2); P] :=
  rfl

end Definitions

section CalculusBounds

private lemma iccExtend_apply_coe (y : C(unitInterval, ℝ)) (t : unitInterval) :
    Set.IccExtend zero_le_one y t.1 = y t :=
  Set.IccExtend_of_mem zero_le_one y t.2

theorem exists_hasDerivAt_eq_zero_of_hasPathDeriv {y y' : C(unitInterval, ℝ)}
    (hy : HasPathDeriv y y') {u v : unitInterval} (huv : u < v) (heq : y u = y v) :
    ∃ c : unitInterval, u < c ∧ c < v ∧ y' c = 0 := by
  have hcont : ContinuousOn (Set.IccExtend zero_le_one y) (Set.Icc (u : ℝ) v) :=
    (y.continuous.comp continuous_projIcc).continuousOn
  have heq' : Set.IccExtend zero_le_one y u.1 = Set.IccExtend zero_le_one y v.1 := by
    simpa only [iccExtend_apply_coe] using heq
  let f' : ℝ → ℝ := fun x ↦ y' (Set.projIcc 0 1 zero_le_one x)
  have hderiv : ∀ x ∈ Set.Ioo (u : ℝ) v, HasDerivAt (Set.IccExtend zero_le_one y) (f' x) x := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨u.2.1.trans hx.1.le, hx.2.le.trans v.2.2⟩
    have hpt : Set.projIcc 0 1 zero_le_one x = ⟨x, hx01⟩ := Set.projIcc_of_mem zero_le_one hx01
    simpa only [f', hpt] using ((hasPathDeriv_iff y y').mp hy ⟨x, hx01⟩).hasDerivAt
      (Icc_mem_nhds (u.2.1.trans_lt hx.1) (hx.2.trans_le v.2.2))
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero huv hcont heq' hderiv
  have hc01 : c ∈ Set.Icc (0 : ℝ) 1 := ⟨u.2.1.trans hc.1.le, hc.2.le.trans v.2.2⟩
  refine ⟨⟨c, hc01⟩, hc.1, hc.2, ?_⟩
  simpa only [f', Set.projIcc_of_mem zero_le_one hc01] using hc0

theorem abs_sub_le_of_hasPathDeriv_bound {y y' : C(unitInterval, ℝ)}
    (hy : HasPathDeriv y y') {u v : unitInterval} (huv : u ≤ v) {M : ℝ}
    (hM : ∀ s : unitInterval, u ≤ s → s ≤ v → |y' s| ≤ M) :
    |y u - y v| ≤ M * |(u : ℝ) - v| := by
  have hsub : Set.Icc (u : ℝ) v ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc u.2.1 v.2.2
  let f' : ℝ → ℝ := fun x ↦ y' (Set.projIcc 0 1 zero_le_one x)
  have hder : ∀ x ∈ Set.Icc (u : ℝ) v,
      HasDerivWithinAt (Set.IccExtend zero_le_one y) (f' x) (Set.Icc (u : ℝ) v) x := fun x hx ↦ by
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := hsub hx
    have hpt : Set.projIcc 0 1 zero_le_one x = ⟨x, hx01⟩ := Set.projIcc_of_mem zero_le_one hx01
    simpa only [f', hpt] using ((hasPathDeriv_iff y y').mp hy ⟨x, hx01⟩).mono hsub
  have hbd : ∀ x ∈ Set.Icc (u : ℝ) v, ‖f' x‖ ≤ M := fun x hx ↦ by
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := hsub hx
    have hpt : Set.projIcc 0 1 zero_le_one x = ⟨x, hx01⟩ := Set.projIcc_of_mem zero_le_one hx01
    simpa only [f', hpt, Real.norm_eq_abs] using hM ⟨x, hx01⟩ hx.1 hx.2
  have hmvt := (convex_Icc (u : ℝ) v).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbd (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv)
  rw [iccExtend_apply_coe, iccExtend_apply_coe, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  simpa only [abs_sub_comm] using hmvt

theorem hasDeriv_eq_zero_of_supVal_interior {y y' : C(unitInterval, ℝ)}
    (hy : HasPathDeriv y y') {t₀ : unitInterval} (ht0 : 0 < (t₀ : ℝ)) (ht1 : (t₀ : ℝ) < 1)
    (hmax : y t₀ = y.supVal) : y' t₀ = 0 := by
  have hderiv : HasDerivAt (Set.IccExtend zero_le_one y) (y' t₀) t₀.1 :=
    ((hasPathDeriv_iff y y').mp hy t₀).hasDerivAt (Icc_mem_nhds ht0 ht1)
  have hloc : IsLocalMax (Set.IccExtend zero_le_one y) t₀.1 :=
    Filter.Eventually.of_forall fun s ↦ by
      change y (Set.projIcc 0 1 zero_le_one s) ≤ y (Set.projIcc 0 1 zero_le_one t₀.1)
      rw [Set.projIcc_val, hmax]
      exact y.apply_le_supVal _
  exact hloc.hasDerivAt_eq_zero hderiv

private lemma gridFloor_le_unit (n : ℕ) (t : unitInterval) :
    Nat.floor ((n : ℝ) * t.1) ≤ n :=
  Nat.floor_le_of_le (by simpa using mul_le_of_le_one_right (Nat.cast_nonneg n) t.2.2)

theorem gridFloor_lt_of_lt_one {n : ℕ} (hn : 0 < n) {t : unitInterval} (ht : (t : ℝ) < 1) :
    Nat.floor ((n : ℝ) * t.1) < n := by
  rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) t.2.1)]
  exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hn) ht

/-- Rational grid point `j / n` in `unitInterval` for `j ≤ n`. -/
@[expose]
noncomputable def gridPt (n j : ℕ) (hj : j ≤ n) : unitInterval :=
  ⟨(j : ℝ) / n, div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg n),
    div_le_one_of_le₀ (Nat.cast_le.mpr hj) (Nat.cast_nonneg n)⟩

@[simp]
theorem gridPt_coe (n j : ℕ) (hj : j ≤ n) : (gridPt n j hj : ℝ) = (j : ℝ) / n := rfl

theorem gridPt_dist_le {n : ℕ} (hn : 0 < n) (t : unitInterval) :
    (Nat.floor ((n : ℝ) * t.1) : ℝ) / n ≤ t.1 ∧
      t.1 - (Nat.floor ((n : ℝ) * t.1) : ℝ) / n ≤ 1 / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (Nat.floor ((n : ℝ) * t.1) : ℝ) ≤ (n : ℝ) * t.1 :=
    Nat.floor_le (mul_nonneg hn_pos.le t.2.1)
  have h2 : (n : ℝ) * t.1 < (Nat.floor ((n : ℝ) * t.1) : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨(div_le_iff₀ hn_pos).mpr (by linarith), ?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
  linarith

end CalculusBounds

section GaussianBounds

/-- Finite-dimensional covariance matrix `Cov(X_i, X_j)` of a tuple of real random variables. -/
@[expose]
noncomputable def covMatrixFin {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} (X : Fin k → Ω → ℝ) (P : Measure Ω) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j ↦ cov[X i, X j; P]

theorem covMatrixFin_apply {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} (X : Fin k → Ω → ℝ) (P : Measure Ω) (i j : Fin k) :
    covMatrixFin X P i j = cov[X i, X j; P] := rfl

theorem covMatrix_map_toLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : Fin k → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) P) :
    TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω))) = covMatrixFin X P := by
  ext i j
  rw [TauCeti.covMatrix_apply, covMatrixFin_apply,
    covariance_map (by fun_prop) (by fun_prop) hX.aemeasurable]
  rfl

private lemma map_eq_multivariateGaussian_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P) :
    P.map X = multivariateGaussian (∫ x, x ∂(P.map X)) (TauCeti.covMatrix (P.map X)) := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmem : MemLp id 2 (P.map X) := IsGaussian.hasGaussianLaw_id.memLp_two
  have hS : (TauCeti.covMatrix (P.map X)).PosSemidef := TauCeti.posSemidef_covMatrix (P.map X) hmem
  refine IsGaussian.ext (by simp) ?_
  ext x y
  change covarianceBilin (P.map X) x y =
    covarianceBilin (multivariateGaussian (∫ z, z ∂P.map X) (TauCeti.covMatrix (P.map X))) x y
  rw [TauCeti.covarianceBilin_eq_covMatrix (P.map X) hmem x y,
    covarianceBilin_multivariateGaussian hS x y]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma volume_euclidean_box {k : ℕ} (a b : Fin k → ℝ) (hab : ∀ i, a i ≤ b i) :
    (volume : Measure (EuclideanSpace ℝ (Fin k)))
      {x | ∀ i : Fin k, a i ≤ x i ∧ x i ≤ b i} = ENNReal.ofReal (∏ i : Fin k, (b i - a i)) := by
  have hvol : (volume : Measure (Fin k → ℝ)).map ⇑(MeasurableEquiv.toLp 2 (Fin k → ℝ)) =
      volume :=
    (PiLp.volume_preserving_toLp (Fin k)).map_eq
  have hmeas :
      MeasurableSet {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, a i ≤ x i ∧ x i ≤ b i} := by
    have : {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, a i ≤ x i ∧ x i ≤ b i} =
        ⋂ i : Fin k, {x : EuclideanSpace ℝ (Fin k) | a i ≤ x i ∧ x i ≤ b i} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_Ici.preimage (EuclideanSpace.proj i).continuous.measurable).inter
        (measurableSet_Iic.preimage (EuclideanSpace.proj i).continuous.measurable)
  have hpre : (MeasurableEquiv.toLp 2 (Fin k → ℝ)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, a i ≤ x i ∧ x i ≤ b i} = Set.Icc a b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.toLp_apply, Set.mem_Icc,
      Pi.le_def, forall_and]
  rw [← hvol, Measure.map_apply (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurable hmeas, hpre,
    Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)]

theorem measureReal_box_le_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)}
    (hX : HasGaussianLaw X P) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hdet : d₀ ≤ (TauCeti.covMatrix (P.map X)).det)
    (c r : Fin k → ℝ) (hr : ∀ i, 0 ≤ r i) :
    P.real {ω | ∀ i : Fin k, |X ω i - c i| ≤ r i} ≤
      (2 * Real.pi) ^ (-(k : ℝ) / 2) * d₀ ^ (-(1 : ℝ) / 2) * ∏ i : Fin k, (2 * r i) := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmem : MemLp id 2 (P.map X) := IsGaussian.hasGaussianLaw_id.memLp_two
  let S := TauCeti.covMatrix (P.map X)
  let m := ∫ x, x ∂(P.map X)
  have hS_pd : S.PosDef := (TauCeti.posSemidef_covMatrix (P.map X) hmem).posDef_iff_det_ne_zero.mpr
    (hd₀.trans_le hdet).ne'
  have hS_det : 0 < S.det := hS_pd.det_pos
  let Q : Set (EuclideanSpace ℝ (Fin k)) := {x | ∀ i : Fin k, c i - r i ≤ x i ∧ x i ≤ c i + r i}
  have hQ_eq : Q = {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, |x i - c i| ≤ r i} := by
    ext x; simp only [Q, Set.mem_ofPred_eq, abs_sub_le_iff]
    exact ⟨fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩,
      fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩⟩
  have hQ_meas : MeasurableSet Q := by
    have : Q = ⋂ i : Fin k, {x : EuclideanSpace ℝ (Fin k) | c i - r i ≤ x i ∧ x i ≤ c i + r i} := by
      ext x; simp [Q]
    rw [this]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_Ici.preimage (EuclideanSpace.proj i).continuous.measurable).inter
        (measurableSet_Iic.preimage (EuclideanSpace.proj i).continuous.measurable)
  have hpre : {ω | ∀ i : Fin k, |X ω i - c i| ≤ r i} = X ⁻¹' Q := by
    ext ω; rw [hQ_eq]; rfl
  rw [hpre, Measure.real_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hQ_meas,
    map_eq_multivariateGaussian_of_hasGaussianLaw hX,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pd m, withDensity_apply _ hQ_meas]
  let C : ℝ := (2 * Real.pi) ^ (-(k : ℝ) / 2) * d₀ ^ (-(1 : ℝ) / 2)
  have hC_nonneg : 0 ≤ C := by positivity
  have hpdf_le : ∀ x : EuclideanSpace ℝ (Fin k),
      TauCeti.Probability.multivariateGaussianPDF m S x ≤ ENNReal.ofReal C := fun x ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
    dsimp only
    have hquad : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
      have hdot := hS_pd.inv.posSemidef.dotProduct_mulVec_nonneg (x - m).ofLp
      simpa [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hdot
    have hexp : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hrpow : S.det ^ (-(1 : ℝ) / 2) ≤ d₀ ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hd₀ hdet (by norm_num)
    calc (2 * Real.pi) ^ (-(k : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)
        ≤ (2 * Real.pi) ^ (-(k : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ C := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hrpow (by positivity)
  have hlint : (∫⁻ x in Q, TauCeti.Probability.multivariateGaussianPDF m S x) ≤
      ENNReal.ofReal C * volume Q :=
    (setLIntegral_mono' hQ_meas fun x _ ↦ hpdf_le x).trans_eq (by simp)
  have hvolQ : volume Q = ENNReal.ofReal (∏ i : Fin k, (2 * r i)) := by
    rw [volume_euclidean_box (fun i ↦ c i - r i) (fun i ↦ c i + r i)
      (fun i ↦ by linarith [hr i])]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hvolQ, ← ENNReal.ofReal_mul hC_nonneg] at hlint
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rw [ENNReal.toReal_ofReal (mul_nonneg hC_nonneg
    (Finset.prod_nonneg fun i _ ↦ by linarith [hr i]))] at htoReal
  simpa [C] using htoReal

theorem measure_eq_zero_of_hasGaussianLaw_posVar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P) (hvar : 0 < Var[X; P]) (α : ℝ) :
    P {ω | X ω = α} = 0 := by
  let v : ℝ≥0 := Var[X; P].toNNReal
  have hv_coe : (v : ℝ) = Var[X; P] := Real.coe_toNNReal _ (variance_nonneg X P)
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, NNReal.coe_zero] at hv_coe; linarith
  have hpre : {ω | X ω = α} = X ⁻¹' {α} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton α),
    hX.map_eq_gaussianReal]
  have : NullSingletonClass (gaussianReal P[X] v) := nullSingletonClass_gaussianReal hv_ne
  exact measure_singleton α

theorem continuous_variance_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : unitInterval → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hgauss : ∀ t : unitInterval, HasGaussianLaw (W t) P) :
    Continuous (fun t : unitInterval ↦ Var[W t; P]) := by
  rw [continuous_iff_seqContinuous]
  intro u t hu
  have hcf : Tendsto (fun n ↦ charFun (P.map (W (u n))) (1 : ℝ)) atTop
      (𝓝 (charFun (P.map (W t)) (1 : ℝ))) := by
    have heq : ∀ s : unitInterval,
        charFun (P.map (W s)) (1 : ℝ) = ∫ ω, Complex.exp ((W s ω : ℂ) * Complex.I) ∂P := fun s ↦ by
      rw [charFun_apply_real, integral_map (hgauss s).aemeasurable (by fun_prop)]
      simp
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
      (fun n ↦ (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_id).mul_const Complex.I)).measurable
          |>.comp_aemeasurable (hgauss (u n)).aemeasurable |>.aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ .of_forall fun ω ↦ by
        rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im])
      (.of_forall fun ω ↦ Complex.continuous_exp.continuousAt.tendsto.comp
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((hcont ω).continuousAt.tendsto.comp hu)).mul_const Complex.I)))
  have hnorm := hcf.norm
  have hnorm_eq : ∀ s : unitInterval,
      ‖charFun (P.map (W s)) (1 : ℝ)‖ = Real.exp (-Var[W s; P] / 2) := fun s ↦ by
    rw [(hgauss s).map_eq_gaussianReal, charFun_gaussianReal, Complex.norm_exp]
    simp only [Complex.ofReal_one, one_mul, one_pow, mul_one, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self,
      Complex.div_ofNat_re, zero_sub, neg_div]
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  simp_rw [hnorm_eq] at hnorm
  have hlog := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hnorm
  simp only [Function.comp_def, Real.log_exp] at hlog
  change Tendsto (fun n ↦ Var[W (u n); P]) atTop (𝓝 (Var[W t; P]))
  rw [show (fun n ↦ Var[W (u n); P]) = fun n ↦ -2 * (-Var[W (u n); P] / 2) from
    funext fun n ↦ by ring, show Var[W t; P] = -2 * (-Var[W t; P] / 2) by ring]
  exact tendsto_const_nhds.mul hlog

theorem continuous_cov_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : unitInterval → Ω → ℝ}
    (hU_cont : ∀ ω, Continuous (fun t ↦ U t ω)) (hV_cont : ∀ ω, Continuous (fun t ↦ V t ω))
    (hU_g : ∀ t, HasGaussianLaw (U t) P) (hV_g : ∀ t, HasGaussianLaw (V t) P)
    (hUV_g : ∀ t, HasGaussianLaw (fun ω ↦ U t ω + V t ω) P) :
    Continuous (fun t : unitInterval ↦ cov[U t, V t; P]) := by
  have hcU := continuous_variance_of_hasGaussianLaw hU_cont hU_g
  have hcV := continuous_variance_of_hasGaussianLaw hV_cont hV_g
  have hcUV := continuous_variance_of_hasGaussianLaw (fun ω ↦ (hU_cont ω).add (hV_cont ω)) hUV_g
  have heq : (fun t : unitInterval ↦ cov[U t, V t; P]) =
      fun t ↦ (Var[fun ω ↦ U t ω + V t ω; P] - Var[U t; P] - Var[V t; P]) / 2 := by
    ext t
    have hadd := variance_add (hU_g t).memLp_two (hV_g t).memLp_two
    change Var[fun ω ↦ U t ω + V t ω; P] = _ at hadd
    linarith
  rw [heq]
  exact ((hcUV.sub hcU).sub hcV).div_const 2

theorem exists_pos_le_continuous_unitInterval {f : unitInterval → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ t : unitInterval, 0 < f t) :
    ∃ c > 0, ∀ t : unitInterval, c ≤ f t := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  exact ⟨f t₀, hf_pos t₀, fun t ↦ ht₀ (Set.mem_univ t)⟩

theorem tendsto_measureReal_norm_gt_zero {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {F : Ω → E} (hF : Measurable F) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < ‖F ω‖}) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | (n : ℝ) < ‖F ω‖} := fun n ↦
    measurableSet_Ioi.preimage (continuous_norm.measurable.comp hF)
  have hinter : ⋂ n : ℕ, {ω | (n : ℝ) < ‖F ω‖} = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact exists_nat_ge ‖F ω‖
  have hlim : Tendsto (fun n : ℕ ↦ P {ω | (n : ℝ) < ‖F ω‖}) atTop (𝓝 (P ∅)) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hmeas n).nullMeasurableSet)
      (fun n m hnm ω hω ↦ show (n : ℝ) < ‖F ω‖ from lt_of_le_of_lt (Nat.cast_le.mpr hnm) hω)
      ⟨0, measure_ne_top P _⟩
  rw [measure_empty] at hlim
  simpa [Measure.real_def, Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp hlim

theorem hasGaussianLaw_fin_of_isGaussianProcess {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ι → Ω → ℝ} (hGP : IsGaussianProcess Z P)
    {k : ℕ} (idx : Fin k → ι) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ Z (idx i) ω)) P := by
  classical
  let I : Finset ι := Finset.univ.image idx
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦
          WithLp.toLp 2 (fun i ↦ x ⟨idx i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun c x ↦ by ext i; simp }
  have hcomp : (fun ω ↦ WithLp.toLp 2 (fun i ↦ Z (idx i) ω)) =
      L ∘ (fun ω ↦ I.restrict (fun s ↦ Z s ω)) := by
    ext ω i; simp [L, Finset.restrict_def]
  rw [hcomp]
  exact (hGP.hasGaussianLaw I).map L

theorem covMatrix_eval_fin_det {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → C(unitInterval, ℝ)} {k : ℕ} (t : Fin k → unitInterval)
    (hvar : ∀ s : unitInterval, 0 < covKernel Y P s s) :
    (covMatrixFin (fun i ω ↦ Y ω (t i)) P).det =
      (∏ i : Fin k, covKernel Y P (t i) (t i)) * (corrMatrix Y P t).det := by
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (covKernel Y P (t i) (t i))
  have hmat : covMatrixFin (fun i ω ↦ Y ω (t i)) P = D * corrMatrix Y P t * D := by
    ext i j
    simp only [covMatrixFin_apply, corrMatrix_apply, corrKernel_def, D, Matrix.mul_apply,
      Matrix.diagonal_apply]
    have hi : 0 ≤ covKernel Y P (t i) (t i) := (hvar (t i)).le
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
      Finset.sum_ite_eq, ite_mul, zero_mul]
    rw [Real.sqrt_mul hi]
    simp only [covKernel_def]
    have hsi : Real.sqrt cov[fun ω ↦ Y ω (t i), fun ω ↦ Y ω (t i); P] ≠ 0 :=
      (Real.sqrt_pos.mpr (hvar (t i))).ne'
    have hsj : Real.sqrt cov[fun ω ↦ Y ω (t j), fun ω ↦ Y ω (t j); P] ≠ 0 :=
      (Real.sqrt_pos.mpr (hvar (t j))).ne'
    field_simp
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hsq : (∏ i : Fin k, Real.sqrt (covKernel Y P (t i) (t i))) *
      (∏ i : Fin k, Real.sqrt (covKernel Y P (t i) (t i))) =
      ∏ i : Fin k, covKernel Y P (t i) (t i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (hvar (t i)).le
  calc (∏ i : Fin k, Real.sqrt (covKernel Y P (t i) (t i))) *
        (corrMatrix Y P t).det * (∏ i : Fin k, Real.sqrt (covKernel Y P (t i) (t i)))
      = ((∏ i : Fin k, Real.sqrt (covKernel Y P (t i) (t i))) *
          (∏ i : Fin k, Real.sqrt (covKernel Y P (t i) (t i)))) * (corrMatrix Y P t).det := by ring
    _ = (∏ i : Fin k, covKernel Y P (t i) (t i)) * (corrMatrix Y P t).det := by rw [hsq]

end GaussianBounds

section Bulinskaya

theorem bulinskaya_close_zeros {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Y' : Ω → C(unitInterval, ℝ)} (hY'_meas : Measurable Y')
    (hderiv : ∀ ω, HasPathDeriv (Y ω) (Y' ω))
    (hGP : IsGaussianProcess (fun t ω ↦ Y ω t) P)
    (hvar : ∀ t : unitInterval, 0 < covKernel Y P t t) (α : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, P.real {ω | ∃ u v : unitInterval,
      u ≠ v ∧ Y ω u = α ∧ Y ω v = α ∧ |(u : ℝ) - (v : ℝ)| < δ} < ε := by
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have hvar_cont : Continuous (fun t : unitInterval ↦ covKernel Y P t t) := by
    have heq : (fun t : unitInterval ↦ covKernel Y P t t) = fun t ↦ Var[fun ω ↦ Y ω t; P] :=
      funext fun t ↦ by rw [covKernel_def, covariance_self (hGP.hasGaussianLaw_eval t).aemeasurable]
    rw [heq]
    exact continuous_variance_of_hasGaussianLaw (fun ω ↦ (Y ω).continuous)
      (fun t ↦ hGP.hasGaussianLaw_eval t)
  obtain ⟨σ₀, hσ₀, hσ₀_le⟩ := exists_pos_le_continuous_unitInterval hvar_cont hvar
  let Cσ : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2) * σ₀ ^ (-(1 : ℝ) / 2)
  have hCσ_pos : 0 < Cσ := by positivity
  let η : ℝ := ε / (8 * Cσ)
  have hη : 0 < η := by positivity
  let E_mod_n (n : ℕ) : Set Ω :=
    (fun ω ↦ (Y' ω).modulusOfContinuity (2 / ((n : ℝ) + 1))) ⁻¹' Set.Ioi η
  have hE_meas : ∀ n : ℕ, MeasurableSet (E_mod_n n) := fun n ↦
    measurableSet_Ioi.preimage ((ContinuousMap.measurable_modulusOfContinuity _).comp hY'_meas)
  have hmod_tend : Tendsto (fun n : ℕ ↦ P.real (E_mod_n n)) atTop (𝓝 0) := by
    have hint : Tendsto (fun n ↦ ∫ ω, (E_mod_n n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P)
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun n ↦ ∫ ω, (E_mod_n n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P)
          atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
        tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
          (fun n ↦ (measurable_const.indicator (hE_meas n)).aestronglyMeasurable)
          (integrable_const 1)
          (fun n ↦ .of_forall fun ω ↦ by
            by_cases h : ω ∈ E_mod_n n
            · simp [Set.indicator_of_mem h]
            · simp [Set.indicator_of_notMem h])
          (.of_forall fun ω ↦ by
            have harg : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
              simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul
                tendsto_one_div_add_atTop_nhds_zero_nat
            refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
            filter_upwards [((Y' ω).tendsto_modulusOfContinuity_zero.comp harg)
              (Iio_mem_nhds hη)] with n hn
            have hnot : ω ∉ E_mod_n n := fun hmem ↦ not_lt.mpr hn.le hmem
            simp [Set.indicator_of_notMem hnot])
      simpa only [integral_zero] using hdom
    refine hint.congr fun n ↦ ?_
    rw [integral_indicator (hE_meas n), setIntegral_const, smul_eq_mul, mul_one]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmod_tend.eventually (Iio_mem_nhds (half_pos hε)))
  let n : ℕ := N + 1
  have hn_pos : 0 < n := Nat.succ_pos N
  have hN_lt : P.real {ω | η < (Y' ω).modulusOfContinuity (2 / (n : ℝ))} < ε / 2 := by
    have heq : {ω | η < (Y' ω).modulusOfContinuity (2 / (n : ℝ))} = E_mod_n N := by
      ext ω; simp [E_mod_n, n, Nat.cast_add, Nat.cast_one]
    rw [heq]
    exact hN N le_rfl
  refine ⟨1 / (n : ℝ), by positivity, ?_⟩
  let E_close : Set Ω := {ω | ∃ u v : unitInterval,
    u ≠ v ∧ Y ω u = α ∧ Y ω v = α ∧ |(u : ℝ) - (v : ℝ)| < 1 / (n : ℝ)}
  let E_mod : Set Ω := {ω | η < (Y' ω).modulusOfContinuity (2 / (n : ℝ))}
  let E_grid (j : Fin (n + 1)) : Set Ω :=
    {ω | |Y ω (gridPt n j.1 (Nat.le_of_lt_succ j.2)) - α| ≤ η / (n : ℝ)}
  have hsub : E_close ⊆ E_mod ∪ ⋃ j : Fin (n + 1), E_grid j := by
    intro ω hω
    by_cases hmod : η < (Y' ω).modulusOfContinuity (2 / (n : ℝ))
    · exact Or.inl hmod
    right
    rw [not_lt] at hmod
    obtain ⟨u, v, huv, hyu, hyv, hdist⟩ := hω
    wlog hlt : u < v generalizing u v
    · exact this v u huv.symm hyv hyu (by rwa [abs_sub_comm])
        (lt_of_le_of_ne (not_lt.mp hlt) huv.symm)
    obtain ⟨c, huc, hcv, hYc⟩ := exists_hasDerivAt_eq_zero_of_hasPathDeriv (hderiv ω) hlt
      (hyu.trans hyv.symm)
    let j : Fin (n + 1) := ⟨Nat.floor ((n : ℝ) * u.1), Nat.lt_succ_of_le (gridFloor_le_unit n u)⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    let gj := gridPt n j.1 (Nat.le_of_lt_succ j.2)
    have hgj := gridPt_dist_le hn_pos u
    have hgj_le_u : gj ≤ u := hgj.1
    have hmvt := abs_sub_le_of_hasPathDeriv_bound (hderiv ω) hgj_le_u fun s hgs hsu ↦ by
      have hsc : dist s c ≤ 2 / (n : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr (hsu.trans huc.le)))]
        have huv_dist : (v : ℝ) - (u : ℝ) < 1 / (n : ℝ) := by
          rwa [abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr hlt.le)), neg_sub] at hdist
        have hcv' : (c : ℝ) ≤ (v : ℝ) := hcv.le
        have hgs' : (gj : ℝ) ≤ (s : ℝ) := hgs
        have h1 : (c : ℝ) - (s : ℝ) ≤ (v : ℝ) - (gj : ℝ) := by linarith
        have h2 : (u : ℝ) - (gj : ℝ) ≤ 1 / (n : ℝ) := by simpa [gj, gridPt_coe] using hgj.2
        rw [show (2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring]
        linarith
      have hdist_y' := (Y' ω).dist_le_modulusOfContinuity (by positivity : (0 : ℝ) ≤ 2 / n) hsc
      rw [Real.dist_eq, hYc, sub_zero] at hdist_y'
      exact hdist_y'.trans hmod
    change |Y ω gj - α| ≤ η / (n : ℝ)
    rw [← hyu, abs_sub_comm]
    have habs : |(gj : ℝ) - u.1| ≤ 1 / (n : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hgj_le_u))]
      simpa [gj, gridPt_coe] using hgj.2
    calc |Y ω u - Y ω gj| ≤ η * |(gj : ℝ) - u.1| := by simpa [abs_sub_comm] using hmvt
      _ ≤ η * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left habs hη.le
      _ = η / (n : ℝ) := by ring
  have hmeas_close_le : P.real E_close ≤ P.real E_mod + ∑ j : Fin (n + 1), P.real (E_grid j) := by
    have h1 := measureReal_mono (μ := P) hsub
    have h2 := measureReal_union_le (μ := P) E_mod (⋃ j : Fin (n + 1), E_grid j)
    have h3 := measureReal_iUnion_fintype_le (μ := P) E_grid
    linarith
  have hsum_le : ∑ j : Fin (n + 1), P.real (E_grid j) ≤ ε / 2 := by
    have h1 : ∑ j : Fin (n + 1), P.real (E_grid j) ≤
        ∑ _j : Fin (n + 1), (Cσ * (2 * (η / (n : ℝ)))) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let gj := gridPt n j.1 (Nat.le_of_lt_succ j.2)
      let X : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ WithLp.toLp 2 (fun _ ↦ Y ω gj)
      have hX := hasGaussianLaw_fin_of_isGaussianProcess hGP (fun _ : Fin 1 ↦ gj)
      have hdet : σ₀ ≤ (TauCeti.covMatrix (P.map X)).det := by
        rw [covMatrix_map_toLp hX, Matrix.det_fin_one, covMatrixFin_apply]
        exact hσ₀_le gj
      have hbox := measureReal_box_le_of_hasGaussianLaw hX hσ₀ hdet (fun _ ↦ α)
        (fun _ ↦ η / (n : ℝ)) (fun _ ↦ by positivity)
      simpa [X, E_grid, Cσ, Fin.prod_univ_one] using hbox
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
    have h2 : ((n : ℝ) + 1) * (Cσ * (2 * (η / (n : ℝ)))) ≤ 2 * (n : ℝ) * (Cσ * (2 * (η / n))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have h3 : 2 * (n : ℝ) * (Cσ * (2 * (η / (n : ℝ)))) = ε / 2 := by
      dsimp only [η]; field_simp; ring
    linarith
  linarith

theorem measure_infinite_zeros_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Y' : Ω → C(unitInterval, ℝ)} (hY'_meas : Measurable Y')
    (hderiv : ∀ ω, HasPathDeriv (Y ω) (Y' ω))
    (hGP : IsGaussianProcess (fun t ω ↦ Y ω t) P)
    (hvar : ∀ t : unitInterval, 0 < covKernel Y P t t) (α : ℝ) :
    P {ω | Set.Infinite {t : unitInterval | Y ω t = α}} = 0 := by
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  rw [le_iff_forall_pos_le_add]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := bulinskaya_close_zeros hY'_meas hderiv hGP hvar α hε
  have hsub : {ω | Set.Infinite {t : unitInterval | Y ω t = α}} ⊆
      {ω | ∃ u v : unitInterval, u ≠ v ∧ Y ω u = α ∧ Y ω v = α ∧ |(u : ℝ) - (v : ℝ)| < δ} := by
    intro ω hinf
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    let f : {t : unitInterval | Y ω t = α} → Fin (m + 1) := fun t ↦
      ⟨min (Nat.floor ((m + 1 : ℝ) * t.1.1)) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hinf_coe : Infinite {t : unitInterval | Y ω t = α} := Set.infinite_coe_iff.mpr hinf
    obtain ⟨u, v, huv, heqf⟩ := @Finite.exists_ne_map_eq_of_infinite _ _ hinf_coe _ f
    refine ⟨u.1, v.1, Subtype.coe_ne_coe.mpr huv, u.2, v.2, ?_⟩
    have hbounds : ∀ w : {t : unitInterval | Y ω t = α},
        ((f w).1 : ℝ) ≤ (m + 1 : ℝ) * w.1.1 ∧ (m + 1 : ℝ) * w.1.1 ≤ ((f w).1 : ℝ) + 1 := by
      intro w
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      by_cases hlt : Nat.floor ((m + 1 : ℝ) * w.1.1) ≤ m
      · have hfw : (f w).1 = Nat.floor ((m + 1 : ℝ) * w.1.1) := min_eq_left hlt
        rw [hfw]
        exact ⟨Nat.floor_le (mul_nonneg hm1.le w.1.2.1), (Nat.lt_floor_add_one _).le⟩
      · have hle : m ≤ Nat.floor ((m + 1 : ℝ) * w.1.1) := (not_le.mp hlt).le
        have hfw : (f w).1 = m := min_eq_right hle
        rw [hfw]
        have h1 : (m : ℝ) ≤ (m + 1 : ℝ) * w.1.1 := by
          exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (mul_nonneg hm1.le w.1.2.1))
        have h2 : (m + 1 : ℝ) * w.1.1 ≤ (m : ℝ) + 1 := by
          simpa using mul_le_of_le_one_right hm1.le w.1.2.2
        exact ⟨h1, h2⟩
    have hu := hbounds u
    have hv := hbounds v
    rw [heqf] at hu
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have habs : |(m + 1 : ℝ) * ((u.1 : ℝ) - (v.1 : ℝ))| ≤ 1 := by
      rw [mul_sub, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hm1] at habs
    have hle' : |(u.1 : ℝ) - (v.1 : ℝ)| ≤ 1 / ((m : ℝ) + 1) := by
      rw [le_div_iff₀ hm1, mul_comm]; exact habs
    exact hle'.trans_lt hm
  exact (measureReal_mono hsub).trans hclose.le |>.trans (by linarith)

end Bulinskaya

end

end Papers.arxiv_2105_01412
