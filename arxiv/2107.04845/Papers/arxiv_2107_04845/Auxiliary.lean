module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wiktor Ejsmont, Bojana Milošević, Marko
   Obradović, "A test for normality and independence based on characteristic function",
   arXiv:2107.04845, https://arxiv.org/abs/2107.04845, DOI:
   https://doi.org/10.1007/s00362-022-01365-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Auxiliary Euclidean, Functional-Equation, Standardization, and Test-Statistic Infrastructure

Shared Euclidean splitting isometries, half-line exponential Cauchy characterization, Gaussian
moment and nondegeneracy lemmas, finite-sample columnwise z-score standardization, and the
spherical characteristic-function test statistic `M_m` (`\eqref{Mm}`) for Ejsmont, Milošević,
and Obradović, *"A test for normality and independence based on characteristic function"*,
arXiv:2107.04845, anchored to `main.tex`.

## Main declarations

- `concatEuclideanEquiv`, `doubleEuclideanEquiv`, `doubleSplitLeft`, `doubleSplitRight`,
  `signFlipEquiv`: linear isometric concatenations, projections, and coordinate sign-reflection
  symmetries on `EuclideanSpace ℝ`.
- `exp_cauchy_continuousOn_Ici`: continuous solutions on `[0, ∞)` to `h (r + s) = h r * h s` with
  `h 0 = 1` have exponential form `r ↦ exp (c * r)`.
- `integral_sq_gaussianReal_zero`, `ae_eq_const_iff_map_eq_dirac`,
  `not_ae_eq_const_gaussianReal_of_pos`: second moment and nondegeneracy of non-Dirac real
  Gaussian laws.
- `standardizeSampleVec`, `standardizeColumns`: columnwise z-score standardization built on
  `ProbabilityTheory.sampleStdDev` and `ProbabilityTheory.sampleVariance`.
- `normalityTestStatFromStd`, `normalityTestStat`, `normalityTestStatFromStd_nonneg`,
  `normalityTestStat_nonneg`, `normalityTestStat_columnwise_affine_invariant`: spherical
  characteristic test statistic `M_m` (`\eqref{Mm}`), nonnegativity, and full columnwise affine
  invariance.

## Source correspondence

- Section 2 (`main.tex` L133–140, L192–196): `concatEuclideanEquiv`,
  `exp_cauchy_continuousOn_Ici`, `integral_sq_gaussianReal_zero`,
  `not_ae_eq_const_gaussianReal_of_pos`.
- Section 3 (`\eqref{Mm}`, `main.tex` L264–308): `standardizeSampleVec`, `standardizeColumns`,
  `normalityTestStatFromStd`, `normalityTestStat`, `normalityTestStat_nonneg`,
  `normalityTestStat_columnwise_affine_invariant`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Real
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_04845

section EuclideanSplit

/-- Linear isometric concatenation `(a, b) ↦ (a, b) ∈ EuclideanSpace ℝ (Fin (m + n))` of two
real Euclidean vectors. -/
def concatEuclideanEquiv (m n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + n)) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin n ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)

/-- Unfolding lemma for `Papers.arxiv_2107_04845.concatEuclideanEquiv`. -/
lemma concatEuclideanEquiv_def (m n : ℕ) :
    concatEuclideanEquiv m n =
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin n ↦ ℝ)).symm.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv) := rfl

private lemma piLpCongrLeft_finSumFinEquiv_castAdd {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m ⊕ Fin n)) (i : Fin m) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv x) (Fin.castAdd n i) =
      x (Sum.inl i) := by
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

private lemma piLpCongrLeft_finSumFinEquiv_natAdd {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m ⊕ Fin n)) (j : Fin n) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv x) (Fin.natAdd m j) =
      x (Sum.inr j) := by
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- First `m` coordinates of `Papers.arxiv_2107_04845.concatEuclideanEquiv`. -/
@[simp]
lemma concatEuclideanEquiv_apply_castAdd {m n : ℕ}
    (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    concatEuclideanEquiv m n (WithLp.toLp 2 (a, b)) (Fin.castAdd n i) = a i := by
  rw [concatEuclideanEquiv_def, LinearIsometryEquiv.trans_apply,
    piLpCongrLeft_finSumFinEquiv_castAdd]
  rfl

/-- Last `n` coordinates of `Papers.arxiv_2107_04845.concatEuclideanEquiv`. -/
@[simp]
lemma concatEuclideanEquiv_apply_natAdd {m n : ℕ}
    (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    concatEuclideanEquiv m n (WithLp.toLp 2 (a, b)) (Fin.natAdd m j) = b j := by
  rw [concatEuclideanEquiv_def, LinearIsometryEquiv.trans_apply,
    piLpCongrLeft_finSumFinEquiv_natAdd]
  rfl

/-- Coordinate decomposition of `(concatEuclideanEquiv m n).symm v`. -/
@[simp]
lemma concatEuclideanEquiv_symm_apply {m n : ℕ} (v : EuclideanSpace ℝ (Fin (m + n))) :
    (concatEuclideanEquiv m n).symm v =
      WithLp.toLp 2
        (WithLp.toLp 2 fun i : Fin m ↦ v (Fin.castAdd n i),
         WithLp.toLp 2 fun j : Fin n ↦ v (Fin.natAdd m j)) := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp
  · simp

/-- Inner product decomposition under `Papers.arxiv_2107_04845.concatEuclideanEquiv`. -/
theorem inner_concatEuclideanEquiv {m n : ℕ}
    (a₁ a₂ : EuclideanSpace ℝ (Fin m)) (b₁ b₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪concatEuclideanEquiv m n (WithLp.toLp 2 (a₁, b₁)),
      concatEuclideanEquiv m n (WithLp.toLp 2 (a₂, b₂))⟫_ℝ = ⟪a₁, a₂⟫_ℝ + ⟪b₁, b₂⟫_ℝ := by
  rw [(concatEuclideanEquiv m n).inner_map_map, WithLp.prod_inner_apply]

/-- Squared Euclidean norm under `Papers.arxiv_2107_04845.concatEuclideanEquiv`. -/
theorem norm_sq_concatEuclideanEquiv {m n : ℕ}
    (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)) :
    ‖concatEuclideanEquiv m n (WithLp.toLp 2 (a, b))‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_concatEuclideanEquiv,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Unit-sphere membership characterization under
`Papers.arxiv_2107_04845.concatEuclideanEquiv`. -/
theorem mem_sphere_concatEuclideanEquiv_iff {m n : ℕ}
    (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)) :
    concatEuclideanEquiv m n (WithLp.toLp 2 (a, b)) ∈
        sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1 ↔
      ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_sq_concatEuclideanEquiv]

/-- Linear isometric identification of `WithLp 2 (ℝᵐ × ℝᵐ)` with `EuclideanSpace ℝ (Fin (2 * m))`.
-/
def doubleEuclideanEquiv (m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * m)) :=
  (concatEuclideanEquiv m m).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (two_mul m).symm))

/-- Unfolding lemma for `Papers.arxiv_2107_04845.doubleEuclideanEquiv`. -/
lemma doubleEuclideanEquiv_def (m : ℕ) :
    doubleEuclideanEquiv m =
      (concatEuclideanEquiv m m).trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (two_mul m).symm)) := rfl

/-- First `m`-dimensional component projection of `v : EuclideanSpace ℝ (Fin (2 * m))`. -/
def doubleSplitLeft {m : ℕ} (v : EuclideanSpace ℝ (Fin (2 * m))) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.ofLp ((doubleEuclideanEquiv m).symm v)).1

/-- Second `m`-dimensional component projection of `v : EuclideanSpace ℝ (Fin (2 * m))`. -/
def doubleSplitRight {m : ℕ} (v : EuclideanSpace ℝ (Fin (2 * m))) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.ofLp ((doubleEuclideanEquiv m).symm v)).2

/-- Unfolding lemma for `Papers.arxiv_2107_04845.doubleSplitLeft`. -/
lemma doubleSplitLeft_def {m : ℕ} (v : EuclideanSpace ℝ (Fin (2 * m))) :
    doubleSplitLeft v = (WithLp.ofLp ((doubleEuclideanEquiv m).symm v)).1 := rfl

/-- Unfolding lemma for `Papers.arxiv_2107_04845.doubleSplitRight`. -/
lemma doubleSplitRight_def {m : ℕ} (v : EuclideanSpace ℝ (Fin (2 * m))) :
    doubleSplitRight v = (WithLp.ofLp ((doubleEuclideanEquiv m).symm v)).2 := rfl

/-- Coordinate evaluation of `Papers.arxiv_2107_04845.doubleSplitLeft`. -/
@[simp]
lemma doubleSplitLeft_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin (2 * m))) (i : Fin m) :
    doubleSplitLeft v i = v (Fin.cast (two_mul m).symm (Fin.castAdd m i)) := by
  rw [doubleSplitLeft_def, doubleEuclideanEquiv_def, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
    concatEuclideanEquiv_symm_apply]
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- Coordinate evaluation of `Papers.arxiv_2107_04845.doubleSplitRight`. -/
@[simp]
lemma doubleSplitRight_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin (2 * m))) (j : Fin m) :
    doubleSplitRight v j = v (Fin.cast (two_mul m).symm (Fin.natAdd m j)) := by
  rw [doubleSplitRight_def, doubleEuclideanEquiv_def, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
    concatEuclideanEquiv_symm_apply]
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- Reconstruction of `v` from `doubleSplitLeft v` and `doubleSplitRight v`. -/
@[simp]
lemma doubleEuclideanEquiv_doubleSplit {m : ℕ} (v : EuclideanSpace ℝ (Fin (2 * m))) :
    doubleEuclideanEquiv m (WithLp.toLp 2 (doubleSplitLeft v, doubleSplitRight v)) = v := by
  change doubleEuclideanEquiv m ((doubleEuclideanEquiv m).symm v) = v
  exact (doubleEuclideanEquiv m).apply_symm_apply v

/-- Left roundtrip for `Papers.arxiv_2107_04845.doubleSplitLeft`. -/
@[simp]
lemma doubleSplitLeft_doubleEuclideanEquiv {m : ℕ}
    (a b : EuclideanSpace ℝ (Fin m)) :
    doubleSplitLeft (doubleEuclideanEquiv m (WithLp.toLp 2 (a, b))) = a := by
  simp [doubleSplitLeft_def]

/-- Right roundtrip for `Papers.arxiv_2107_04845.doubleSplitRight`. -/
@[simp]
lemma doubleSplitRight_doubleEuclideanEquiv {m : ℕ}
    (a b : EuclideanSpace ℝ (Fin m)) :
    doubleSplitRight (doubleEuclideanEquiv m (WithLp.toLp 2 (a, b))) = b := by
  simp [doubleSplitRight_def]

/-- Sum of squared norms of `doubleSplitLeft v` and `doubleSplitRight v` equals `‖v‖ ^ 2`. -/
@[simp]
theorem norm_sq_doubleSplit {m : ℕ} (v : EuclideanSpace ℝ (Fin (2 * m))) :
    ‖doubleSplitLeft v‖ ^ 2 + ‖doubleSplitRight v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (doubleSplitLeft v, doubleSplitRight v))
  have h2 : ‖WithLp.toLp 2 (doubleSplitLeft v, doubleSplitRight v)‖ = ‖v‖ := by
    calc ‖WithLp.toLp 2 (doubleSplitLeft v, doubleSplitRight v)‖
        = ‖doubleEuclideanEquiv m (WithLp.toLp 2 (doubleSplitLeft v, doubleSplitRight v))‖ :=
            ((doubleEuclideanEquiv m).norm_map _).symm
      _ = ‖v‖ := by rw [doubleEuclideanEquiv_doubleSplit]
  simpa [h2] using h1.symm

/-- Continuity of `Papers.arxiv_2107_04845.doubleSplitLeft`. -/
@[fun_prop]
lemma continuous_doubleSplitLeft {m : ℕ} :
    Continuous (doubleSplitLeft (m := m)) := by
  change Continuous fun v ↦ WithLp.fst ((doubleEuclideanEquiv m).symm v)
  exact (WithLp.continuous_fst 2 _ _).comp (doubleEuclideanEquiv m).symm.continuous

/-- Continuity of `Papers.arxiv_2107_04845.doubleSplitRight`. -/
@[fun_prop]
lemma continuous_doubleSplitRight {m : ℕ} :
    Continuous (doubleSplitRight (m := m)) := by
  change Continuous fun v ↦ WithLp.snd ((doubleEuclideanEquiv m).symm v)
  exact (WithLp.continuous_snd 2 _ _).comp (doubleEuclideanEquiv m).symm.continuous

/-- Measurability of `Papers.arxiv_2107_04845.doubleSplitLeft`. -/
@[fun_prop]
lemma measurable_doubleSplitLeft {m : ℕ} : Measurable (doubleSplitLeft (m := m)) :=
  continuous_doubleSplitLeft.measurable

/-- Measurability of `Papers.arxiv_2107_04845.doubleSplitRight`. -/
@[fun_prop]
lemma measurable_doubleSplitRight {m : ℕ} : Measurable (doubleSplitRight (m := m)) :=
  continuous_doubleSplitRight.measurable

/-- Coordinate value of `doubleSplitLeft` in dimension `m = 1`. -/
lemma doubleSplitLeft_finOne (v : EuclideanSpace ℝ (Fin (2 * 1))) :
    doubleSplitLeft v 0 = v 0 := by
  rw [doubleSplitLeft_apply]; rfl

/-- Coordinate value of `doubleSplitRight` in dimension `m = 1`. -/
lemma doubleSplitRight_finOne (v : EuclideanSpace ℝ (Fin (2 * 1))) :
    doubleSplitRight v 0 = v 1 := by
  rw [doubleSplitRight_apply]; rfl

/-- Coordinate values of `doubleSplitLeft` in dimension `m = 2`. -/
lemma doubleSplitLeft_finTwo (v : EuclideanSpace ℝ (Fin (2 * 2))) (i : Fin 2) :
    doubleSplitLeft v i = v (Fin.castAdd 2 i) := by
  rw [doubleSplitLeft_apply]; rfl

/-- Coordinate values of `doubleSplitRight` in dimension `m = 2`. -/
lemma doubleSplitRight_finTwo (v : EuclideanSpace ℝ (Fin (2 * 2))) (j : Fin 2) :
    doubleSplitRight v j = v (Fin.natAdd 2 j) := by
  rw [doubleSplitRight_apply]; rfl

/-- Coordinatewise sign-flip linear isometric equivalence on `EuclideanSpace ℝ (Fin d)`. -/
def signFlipEquiv {d : ℕ} (σ : Fin d → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
    { toFun := fun x ↦ σ i * x
      invFun := fun x ↦ σ i * x
      left_inv := fun x ↦ by
        rcases hσ i with h | h <;> simp [h]
      right_inv := fun x ↦ by
        rcases hσ i with h | h <;> simp [h]
      map_add' := fun x y ↦ mul_add (σ i) x y
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring
      norm_map' := fun x ↦ by
        rcases hσ i with h | h <;> simp [h] }

/-- Pointwise coordinate formula for `Papers.arxiv_2107_04845.signFlipEquiv`. -/
@[simp]
lemma signFlipEquiv_apply {d : ℕ} (σ : Fin d → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    signFlipEquiv σ hσ x i = σ i * x i := rfl

end EuclideanSplit

section CauchyAndGaussian

/-- **Half-line exponential Cauchy equation**: every continuous map `h` on `[0, ∞)` satisfying
`h 0 = 1` and `h (r + s) = h r * h s` for `r, s ≥ 0` has the exponential form
`h r = Real.exp (c * r)` on `[0, ∞)`. -/
theorem exp_cauchy_continuousOn_Ici {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 0)) (h0 : h 0 = 1)
    (hmul : ∀ r ≥ 0, ∀ s ≥ 0, h (r + s) = h r * h s) :
    ∃ c : ℝ, ∀ r ≥ 0, h r = Real.exp (c * r) := by
  have hpow : ∀ k : ℕ, ∀ t ≥ 0, h (k * t) = h t ^ k := by
    intro k t ht
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hmul _ (mul_nonneg (Nat.cast_nonneg k) ht) _ ht, ih,
        pow_succ]
  have hpos_near : ∃ δ > 0, ∀ t ∈ Ico (0 : ℝ) δ, 0 < h t := by
    have htend : Tendsto h (𝓝[≥] 0) (𝓝 1) := by
      simpa [h0] using (hc.continuousWithinAt (mem_Ici.mpr le_rfl)).tendsto
    obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (1 / 2) (by norm_num)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hdist : dist (h t) 1 < 1 / 2 :=
      hlt ht.1 (by simpa [Real.dist_eq, abs_of_nonneg ht.1] using ht.2)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  obtain ⟨δ, hδ, hpos_δ⟩ := hpos_near
  have hpos : ∀ r ≥ 0, 0 < h r := by
    intro r hr
    obtain ⟨n, hn⟩ := exists_nat_gt (r / δ)
    have hn_pos : 0 < (n + 1 : ℕ) := Nat.succ_pos n
    have hn_real : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn_pos
    have hdiv_nonneg : 0 ≤ r / ((n + 1 : ℕ) : ℝ) := div_nonneg hr hn_real.le
    have hdiv_lt : r / ((n + 1 : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hn_real]
      have hrd : r < n * δ := (div_lt_iff₀ hδ).mp hn
      nlinarith [show (n : ℝ) ≤ (n + 1 : ℕ) by push_cast; linarith]
    have hpow_pos := pow_pos (hpos_δ _ ⟨hdiv_nonneg, hdiv_lt⟩) (n + 1)
    rw [← hpow (n + 1) _ hdiv_nonneg, mul_div_cancel₀ _ hn_real.ne'] at hpow_pos
    exact hpow_pos
  let f : ℝ → ℝ := fun x ↦ if 0 ≤ x then h x else (h (-x))⁻¹
  have hf_nonneg : ∀ r ≥ 0, f r = h r := fun r hr ↦ by simp [f, hr]
  have hf_neg : ∀ x < 0, f x = (h (-x))⁻¹ := fun x hx ↦ by simp [f, hx.not_ge]
  have hf_cont : Continuous f := by
    have hleft : ContinuousOn f (Iic 0) := by
      have hne : ∀ x ∈ Iic (0 : ℝ), h (-x) ≠ 0 := fun x hx ↦ (hpos (-x) (neg_nonneg.mpr hx)).ne'
      have hcont_inv : ContinuousOn (fun x ↦ (h (-x))⁻¹) (Iic 0) :=
        (hc.comp continuous_neg.continuousOn fun x hx ↦ neg_nonneg.mpr hx).inv₀ hne
      refine hcont_inv.congr fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx with rfl | hxlt
      · simp [f, h0]
      · exact hf_neg x hxlt
    have hright : ContinuousOn f (Ici 0) := hc.congr fun x hx ↦ hf_nonneg x hx
    simpa [Iic_union_Ici] using hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
  have hf_mul : ∀ x y : ℝ, f (x + y) = f x * f y := by
    have hdiv : ∀ r ≥ 0, ∀ s ≥ 0, f (r - s) = h r * (h s)⁻¹ := by
      intro r hr s hs
      by_cases hrs : 0 ≤ r - s
      · rw [hf_nonneg _ hrs]
        apply mul_right_cancel₀ (hpos s hs).ne'
        rw [← hmul _ hrs _ hs, sub_add_cancel, mul_assoc, inv_mul_cancel₀ (hpos s hs).ne', mul_one]
      · push Not at hrs
        have hsr : 0 ≤ s - r := by linarith
        rw [hf_neg _ hrs, show -(r - s) = s - r by ring]
        have hadd := hmul r hr (s - r) hsr
        rw [add_sub_cancel] at hadd
        rw [hadd, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hpos r hr).ne', one_mul]
    intro x y
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · rw [hf_nonneg (x + y) (add_nonneg hx hy), hf_nonneg x hx, hf_nonneg y hy, hmul x hx y hy]
    · rw [show x + y = x - -y by ring, hdiv x hx (-y) (neg_nonneg.mpr hy.le),
        hf_nonneg x hx, hf_neg y hy]
    · rw [add_comm, show y + x = y - -x by ring, hdiv y hy (-x) (neg_nonneg.mpr hx.le),
        hf_neg x hx, hf_nonneg y hy, mul_comm]
    · rw [hf_neg (x + y) (add_neg hx hy), hf_neg x hx, hf_neg y hy,
        show -(x + y) = -x + -y by ring, hmul (-x) (neg_nonneg.mpr hx.le) (-y)
        (neg_nonneg.mpr hy.le), mul_inv]
  rcases Real.exp_cauchy_continuous_iff.mp ⟨hf_cont, hf_mul⟩ with hall0 | ⟨c, hc_eq⟩
  · exfalso
    have h1 : f 0 = 0 := hall0 0
    rw [hf_nonneg 0 le_rfl, h0] at h1
    exact one_ne_zero h1
  · exact ⟨c, fun r hr ↦ by rw [← hf_nonneg r hr, hc_eq r]⟩

/-- Second raw moment of a zero-mean real Gaussian equals its variance parameter `v`. -/
theorem integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have hmean : ∫ x : ℝ, id x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  have hvar := variance_of_integral_eq_zero measurable_id.aemeasurable hmean
  simp only [id_eq, variance_id_gaussianReal] at hvar
  exact hvar.symm

/-- A real random variable is almost surely equal to `c` if and only if its law is `dirac c`. -/
theorem ae_eq_const_iff_map_eq_dirac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (c : ℝ) :
    (Z =ᵐ[P] fun _ ↦ c) ↔ P.map Z = Measure.dirac c := by
  constructor
  · intro hae
    calc P.map Z = P.map (fun _ ↦ c) := Measure.map_congr hae
      _ = Measure.dirac c := by simp [Measure.map_const]
  · intro hmap
    rw [Filter.EventuallyEq, ae_iff]
    have hcompl : {ω : Ω | ¬ Z ω = c} = Z ⁻¹' ({c}ᶜ : Set ℝ) := by ext ω; simp
    rw [hcompl, ← Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton c).compl, hmap]
    simp

/-- A real Gaussian variable with strictly positive variance parameter is nondegenerate. -/
theorem not_ae_eq_const_gaussianReal_of_pos (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) (c : ℝ) :
    ¬ ((id : ℝ → ℝ) =ᵐ[gaussianReal μ v] fun _ ↦ c) := by
  intro hae
  have hvar0 : Var[id; gaussianReal μ v] = 0 := by
    rw [variance_congr hae, variance_eq_integral aestronglyMeasurable_const.aemeasurable]
    simp
  rw [variance_id_gaussianReal] at hvar0
  exact hv.ne' (NNReal.coe_eq_zero.mp hvar0)

end CauchyAndGaussian

section Standardization

variable {ι : Type*} [Fintype ι]

/-- Columnwise z-score standardized vector `i ↦ (x i - x̄) / sampleStdDev x`, totalized to `0` when
constant. -/
def standardizeSampleVec (x : ι → ℝ) : ι → ℝ := fun i ↦ centerVec x i / sampleStdDev x

/-- Unfolding lemma for `Papers.arxiv_2107_04845.standardizeSampleVec`. -/
lemma standardizeSampleVec_def (x : ι → ℝ) :
    standardizeSampleVec x = fun i ↦ centerVec x i / sampleStdDev x := rfl

/-- Pointwise evaluation of `Papers.arxiv_2107_04845.standardizeSampleVec`. -/
@[simp]
lemma standardizeSampleVec_apply (x : ι → ℝ) (i : ι) :
    standardizeSampleVec x i = centerVec x i / sampleStdDev x := rfl

/-- Shift invariance of `Papers.arxiv_2107_04845.standardizeSampleVec`. -/
@[simp]
theorem standardizeSampleVec_add_const (x : ι → ℝ) (c : ℝ) :
    standardizeSampleVec (fun i ↦ x i + c) = standardizeSampleVec x := by
  ext i
  rw [standardizeSampleVec_apply, standardizeSampleVec_apply, centerVec_add_const,
    sampleStdDev_add_const]

/-- Positive scaling invariance of `Papers.arxiv_2107_04845.standardizeSampleVec`. -/
theorem standardizeSampleVec_const_mul_pos {c : ℝ} (hc : 0 < c) (x : ι → ℝ) :
    standardizeSampleVec (fun i ↦ c * x i) = standardizeSampleVec x := by
  ext i
  simp only [standardizeSampleVec_apply, centerVec_const_mul, sampleStdDev_const_mul, abs_of_pos hc]
  exact mul_div_mul_left _ _ hc.ne'

/-- Negative scaling flips the sign of `Papers.arxiv_2107_04845.standardizeSampleVec`. -/
theorem standardizeSampleVec_const_mul_neg {c : ℝ} (hc : c < 0) (x : ι → ℝ) :
    standardizeSampleVec (fun i ↦ c * x i) = -standardizeSampleVec x := by
  ext i
  simp only [standardizeSampleVec_apply, Pi.neg_apply, centerVec_const_mul, sampleStdDev_const_mul,
    abs_of_neg hc]
  rw [show c * centerVec x i / (-c * sampleStdDev x) =
      -(((-c) * centerVec x i) / ((-c) * sampleStdDev x)) by ring,
    mul_div_mul_left _ _ (neg_pos.mpr hc).ne']

/-- Combined nondegenerate affine transformation rule for
`Papers.arxiv_2107_04845.standardizeSampleVec`. -/
theorem standardizeSampleVec_affine {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x : ι → ℝ) :
    standardizeSampleVec (fun i ↦ c * x i + d) =
      (if 0 < c then (1 : ℝ) else -1) • standardizeSampleVec x := by
  rw [standardizeSampleVec_add_const]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · simp [hneg.not_gt, standardizeSampleVec_const_mul_neg hneg]
  · simp [hpos, standardizeSampleVec_const_mul_pos hpos]

/-- Standardized coordinates always sum to zero. -/
theorem sum_standardizeSampleVec (x : ι → ℝ) : ∑ i, standardizeSampleVec x i = 0 := by
  simp only [standardizeSampleVec_apply, ← Finset.sum_div, sum_centerVec, zero_div]

/-- Empirical mean of `Papers.arxiv_2107_04845.standardizeSampleVec x` is unconditionally zero. -/
theorem sampleMean_standardizeSampleVec (x : ι → ℝ) :
    sampleMean (standardizeSampleVec x) = 0 := by
  rw [sampleMean_apply, sum_standardizeSampleVec, zero_div]

/-- For any nonconstant vector `x`, `Papers.arxiv_2107_04845.standardizeSampleVec x` has empirical
variance `1`. -/
theorem sampleVariance_standardizeSampleVec_of_exists_ne {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) :
    sampleVariance (standardizeSampleVec x) = 1 := by
  have hv_pos : 0 < sampleVariance x := (sampleVariance_pos_iff x).mpr hx
  rw [sampleVariance_eq_centeredL2Norm_sq_div, ← sum_sq_centerVec]
  simp_rw [centerVec_apply, sampleMean_standardizeSampleVec, sub_zero, standardizeSampleVec_apply,
    div_pow, ← Finset.sum_div, div_div, mul_comm (sampleStdDev x ^ 2), ← div_div,
    sum_sq_centerVec, ← sampleVariance_eq_centeredL2Norm_sq_div, sampleStdDev_sq]
  exact div_self hv_pos.ne'

/-- Columnwise z-score standardization of a `κ × ι` sample matrix. -/
def standardizeColumns {κ ι' : Type*} [Fintype κ] (X : Matrix κ ι' ℝ) : Matrix κ ι' ℝ :=
  Matrix.of fun k j ↦ standardizeSampleVec (fun i ↦ X i j) k

/-- Unfolding lemma for `Papers.arxiv_2107_04845.standardizeColumns`. -/
lemma standardizeColumns_def {κ ι' : Type*} [Fintype κ] (X : Matrix κ ι' ℝ) :
    standardizeColumns X = Matrix.of fun k j ↦ standardizeSampleVec (fun i ↦ X i j) k := rfl

/-- Entrywise evaluation of `Papers.arxiv_2107_04845.standardizeColumns`. -/
@[simp]
lemma standardizeColumns_apply {κ ι' : Type*} [Fintype κ] (X : Matrix κ ι' ℝ) (k : κ) (j : ι') :
    standardizeColumns X k j = standardizeSampleVec (fun i ↦ X i j) k := rfl

/-- Nondegenerate columnwise affine transformation rule for
`Papers.arxiv_2107_04845.standardizeColumns`. -/
theorem standardizeColumns_affine {κ ι' : Type*} [Fintype κ]
    (c d : ι' → ℝ) (hc : ∀ j, c j ≠ 0) (X : Matrix κ ι' ℝ) :
    standardizeColumns (Matrix.of fun k j ↦ c j * X k j + d j) =
      Matrix.of fun k j ↦ (if 0 < c j then (1 : ℝ) else -1) * standardizeColumns X k j := by
  ext k j
  simp only [standardizeColumns_apply, Matrix.of_apply]
  have hvec := standardizeSampleVec_affine (hc j) (d j) (fun i ↦ X i j)
  exact congrFun hvec k

end Standardization

section TestStatistic

private noncomputable def empCharProd {N m : ℕ} (Xtilde : Matrix (Fin N) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin (2 * m))) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin N, ∑ k : Fin N,
    Complex.exp (Complex.I *
      (((⟪doubleSplitLeft v, WithLp.toLp 2 (Xtilde j)⟫_ℝ +
         ⟪doubleSplitRight v, WithLp.toLp 2 (Xtilde k)⟫_ℝ : ℝ) : ℂ)))

private noncomputable def normalityIntegrand {N m : ℕ} (Xtilde : Matrix (Fin N) (Fin m) ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1) : ℝ :=
  ‖empCharProd Xtilde (u : EuclideanSpace ℝ (Fin (2 * m))) -
    ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2

private lemma continuous_empCharProd {N m : ℕ} (Xtilde : Matrix (Fin N) (Fin m) ℝ) :
    Continuous (empCharProd Xtilde) := by
  refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun k _ ↦ Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_doubleSplitLeft.inner continuous_const).add
          (continuous_doubleSplitRight.inner continuous_const)))))

private lemma norm_empCharProd_le_one {N m : ℕ} (Xtilde : Matrix (Fin N) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin (2 * m))) :
    ‖empCharProd Xtilde v‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [empCharProd]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc ‖empCharProd Xtilde v‖
        = ((N : ℝ) ^ 2)⁻¹ * ‖∑ j : Fin N, ∑ k : Fin N,
            Complex.exp (Complex.I * (((⟪doubleSplitLeft v, WithLp.toLp 2 (Xtilde j)⟫_ℝ +
              ⟪doubleSplitRight v, WithLp.toLp 2 (Xtilde k)⟫_ℝ : ℝ) : ℂ)))‖ := by
          simp [empCharProd]
      _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _j : Fin N, ∑ _k : Fin N, (1 : ℝ) := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          rw [← sq, inv_mul_cancel₀ (sq_pos_of_pos hNpos).ne']

/-- Integrability of the spherical integrand of `M_m` with respect to `volume.toSphere`. -/
theorem integrable_normalityTestIntegrand {N m : ℕ} (Xtilde : Matrix (Fin N) (Fin m) ℝ) :
    Integrable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 ↦
        ‖((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
            Complex.exp (Complex.I *
              (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * m))),
                  WithLp.toLp 2 (Xtilde j)⟫_ℝ +
                ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * m))),
                  WithLp.toLp 2 (Xtilde k)⟫_ℝ : ℝ) : ℂ))) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2)
      ((volume : Measure (EuclideanSpace ℝ (Fin (2 * m)))).toSphere) := by
  have heq : (fun u : sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 ↦
      ‖((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
          Complex.exp (Complex.I *
            (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * m))),
                WithLp.toLp 2 (Xtilde j)⟫_ℝ +
              ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * m))),
                WithLp.toLp 2 (Xtilde k)⟫_ℝ : ℝ) : ℂ))) -
        ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2) = normalityIntegrand Xtilde := by
    ext u
    simp [normalityIntegrand, empCharProd, inv_pow]
  rw [heq]
  refine Integrable.of_bound
    (((((continuous_empCharProd Xtilde).comp continuous_subtype_val).sub
      continuous_const).norm.pow 2).aestronglyMeasurable)
    ((1 + Real.exp (-1 / 2)) ^ 2) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hnorm_le : ‖empCharProd Xtilde (u : EuclideanSpace ℝ (Fin (2 * m))) -
      ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ≤ 1 + Real.exp (-1 / 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact norm_empCharProd_le_one Xtilde u
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- Test statistic `M_m` evaluated on an already standardized sample matrix
`Xtilde : Matrix (Fin N) (Fin m) ℝ`. -/
def normalityTestStatFromStd {N m : ℕ} (Xtilde : Matrix (Fin N) (Fin m) ℝ) : ℝ :=
  (N : ℝ) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1,
    ‖((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
        Complex.exp (Complex.I *
          (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * m))),
              WithLp.toLp 2 (Xtilde j)⟫_ℝ +
            ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * m))),
              WithLp.toLp 2 (Xtilde k)⟫_ℝ : ℝ) : ℂ))) -
      ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
    ∂((volume : Measure (EuclideanSpace ℝ (Fin (2 * m)))).toSphere)

/-- Unfolding lemma for `Papers.arxiv_2107_04845.normalityTestStatFromStd`. -/
lemma normalityTestStatFromStd_def {N m : ℕ} (Xtilde : Matrix (Fin N) (Fin m) ℝ) :
    normalityTestStatFromStd Xtilde =
      (N : ℝ) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1,
        ‖((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
            Complex.exp (Complex.I *
              (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * m))),
                  WithLp.toLp 2 (Xtilde j)⟫_ℝ +
                ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * m))),
                  WithLp.toLp 2 (Xtilde k)⟫_ℝ : ℝ) : ℂ))) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
        ∂((volume : Measure (EuclideanSpace ℝ (Fin (2 * m)))).toSphere) := rfl

/-- Test statistic `M_m` on a raw sample matrix `X : Matrix (Fin N) (Fin m) ℝ` via columnwise
z-score standardization. -/
def normalityTestStat {N m : ℕ} (X : Matrix (Fin N) (Fin m) ℝ) : ℝ :=
  normalityTestStatFromStd (standardizeColumns X)

/-- Unfolding lemma for `Papers.arxiv_2107_04845.normalityTestStat`. -/
lemma normalityTestStat_def {N m : ℕ} (X : Matrix (Fin N) (Fin m) ℝ) :
    normalityTestStat X = normalityTestStatFromStd (standardizeColumns X) := rfl

/-- Nonnegativity of `Papers.arxiv_2107_04845.normalityTestStatFromStd`. -/
theorem normalityTestStatFromStd_nonneg {N m : ℕ} (Xtilde : Matrix (Fin N) (Fin m) ℝ) :
    0 ≤ normalityTestStatFromStd Xtilde := by
  rw [normalityTestStatFromStd_def]
  exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Nonnegativity of `Papers.arxiv_2107_04845.normalityTestStat`. -/
theorem normalityTestStat_nonneg {N m : ℕ} (X : Matrix (Fin N) (Fin m) ℝ) :
    0 ≤ normalityTestStat X :=
  normalityTestStatFromStd_nonneg (standardizeColumns X)

private def signFlipDouble {m : ℕ} (σ : Fin m → ℝ) (k : Fin (2 * m)) : ℝ :=
  if hk : k.val < m then σ ⟨k.val, hk⟩ else σ ⟨k.val - m, by omega⟩

private lemma signFlipDouble_spec {m : ℕ} (σ : Fin m → ℝ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) :
    ∀ k : Fin (2 * m), signFlipDouble σ k = 1 ∨ signFlipDouble σ k = -1 := by
  intro k
  dsimp [signFlipDouble]
  split_ifs with hk
  · exact hσ ⟨k.val, hk⟩
  · exact hσ ⟨k.val - m, by omega⟩

private lemma signFlipDouble_castAdd {m : ℕ} (σ : Fin m → ℝ) (i : Fin m) :
    signFlipDouble σ (Fin.cast (two_mul m).symm (Fin.castAdd m i)) = σ i := by
  simp [signFlipDouble, Fin.is_lt]

private lemma signFlipDouble_natAdd {m : ℕ} (σ : Fin m → ℝ) (j : Fin m) :
    signFlipDouble σ (Fin.cast (two_mul m).symm (Fin.natAdd m j)) = σ j := by
  simp [signFlipDouble]

/-- Sign-flip invariance of `Papers.arxiv_2107_04845.normalityTestStatFromStd` under
coordinatewise sign reflections `σ : Fin m → {±1}`. -/
theorem normalityTestStatFromStd_signFlip {N m : ℕ} (σ : Fin m → ℝ)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (Xtilde : Matrix (Fin N) (Fin m) ℝ) :
    normalityTestStatFromStd (Matrix.of fun k j ↦ σ j * Xtilde k j) =
      normalityTestStatFromStd Xtilde := by
  let U : EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    signFlipEquiv (signFlipDouble σ) (signFlipDouble_spec σ hσ)
  let g : sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 :=
    Subtype.map U fun x hx ↦ by simpa [mem_sphere_zero_iff_norm] using hx
  have hg : Measurable g := U.continuous.measurable.subtype_map _
  have hmap : ((volume : Measure (EuclideanSpace ℝ (Fin (2 * m)))).toSphere).map g =
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * m)))).toSphere := by
    rw [U.map_toSphere, U.measurePreserving.map_eq]
  let f : sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 → ℝ :=
    fun u ↦ ‖((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
        Complex.exp (Complex.I *
          (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * m))),
              WithLp.toLp 2 (Xtilde j)⟫_ℝ +
            ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * m))),
              WithLp.toLp 2 (Xtilde k)⟫_ℝ : ℝ) : ℂ))) -
      ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
  have hf_meas : AEStronglyMeasurable f
      ((volume : Measure (EuclideanSpace ℝ (Fin (2 * m)))).toSphere) :=
    (integrable_normalityTestIntegrand Xtilde).aestronglyMeasurable
  have hf_meas_map : AEStronglyMeasurable f
      (((volume : Measure (EuclideanSpace ℝ (Fin (2 * m)))).toSphere).map g) := by
    rw [hmap]
    exact hf_meas
  have hf_map : ∫ u, f (g u)
      ∂((volume : Measure (EuclideanSpace ℝ (Fin (2 * m)))).toSphere) =
      ∫ u, f u ∂((volume : Measure (EuclideanSpace ℝ (Fin (2 * m)))).toSphere) := by
    rw [← integral_map hg.aemeasurable hf_meas_map, hmap]
  rw [normalityTestStatFromStd_def, normalityTestStatFromStd_def]
  congr 1
  refine (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)).trans hf_map
  dsimp only [f, g]
  have hL : ∀ j : Fin N,
      ⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * m))),
        WithLp.toLp 2 ((Matrix.of fun k i ↦ σ i * Xtilde k i) j)⟫_ℝ =
      ⟪doubleSplitLeft (U (u : EuclideanSpace ℝ (Fin (2 * m)))),
        WithLp.toLp 2 (Xtilde j)⟫_ℝ := fun j ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      doubleSplitLeft_apply, U, signFlipEquiv_apply, signFlipDouble_castAdd, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hR : ∀ k : Fin N,
      ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * m))),
        WithLp.toLp 2 ((Matrix.of fun r i ↦ σ i * Xtilde r i) k)⟫_ℝ =
      ⟪doubleSplitRight (U (u : EuclideanSpace ℝ (Fin (2 * m)))),
        WithLp.toLp 2 (Xtilde k)⟫_ℝ := fun k ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      doubleSplitRight_apply, U, signFlipEquiv_apply, signFlipDouble_natAdd, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hL, hR]
  rfl

/-- **Location-scale invariance**: `M_m` (`Papers.arxiv_2107_04845.normalityTestStat`) is
invariant under arbitrary nondegenerate columnwise affine transformations
`X_{k, j} ↦ c_j X_{k, j} + d_j` with `c_j ≠ 0`. -/
theorem normalityTestStat_columnwise_affine_invariant {N m : ℕ}
    (c d : Fin m → ℝ) (hc : ∀ j, c j ≠ 0) (X : Matrix (Fin N) (Fin m) ℝ) :
    normalityTestStat (Matrix.of fun k j ↦ c j * X k j + d j) = normalityTestStat X := by
  rw [normalityTestStat_def, normalityTestStat_def, standardizeColumns_affine c d hc X]
  refine normalityTestStatFromStd_signFlip (fun j ↦ if 0 < c j then 1 else -1) (fun j ↦ ?_) _
  split_ifs <;> simp

end TestStatistic

end Papers.arxiv_2107_04845

end
