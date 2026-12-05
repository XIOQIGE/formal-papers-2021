module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Matti Lassas, Salla-Maaria
   Latva-Äijö, Samuli Siltanen, Filippo Zanetti, "Material-separating regularizer for
   multi-energy X-ray tomography", arXiv:2107.03535, https://arxiv.org/abs/2107.03535, DOI:
   https://doi.org/10.1088/1361-6420/ac4427. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.RealPlanar
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Continuous Dual-Energy Spaces, Radon Bridge, and Pixel Discretization

This module formalizes the function-space, forward-operator, and discretization foundations for
Section 2 of Gondzio, Lassas, Latva-Äijö, Siltanen, and Zanetti (`arXiv:2107.03535`):
1. The infinite-dimensional Hilbert space `L²(Ω)²`, nonnegative cone `L²_+(Ω)²`, extended-real
   indicator `χ_{L²_+(Ω)²}`, and continuous regularization penalties `R(g)` and `S(g)` with
   Cauchy–Schwarz/AM–GM bounds.
2. Boundedness of the real planar Radon transform from `L²(Ω)` (`Ω ⊆ closedBall 0 R`) to
   `L²(S¹ × ℝ, σ ⊗ vol)` and the continuous dual-energy forward operator.
3. Piecewise-constant pixel discretizations `P_N` onto orthonormal step functions `φ_{j,N}`,
   nonnegativity preservation, contractivity, and strong convergence `P_N u → u` in `L²(Ω)` and
   `L²(Ω)²`.

## Main declarations

- **Function spaces, cone, and penalties**: `Papers.arxiv_2107_03535.L2Omega`,
  `Papers.arxiv_2107_03535.DualEnergySpace`, `Papers.arxiv_2107_03535.norm_sq_dualEnergySpace`,
  `Papers.arxiv_2107_03535.inner_dualEnergySpace`, `Papers.arxiv_2107_03535.nonnegL2Cone`,
  `Papers.arxiv_2107_03535.nonnegL2Cone_def`, `Papers.arxiv_2107_03535.mem_nonnegL2Cone_iff`,
  `Papers.arxiv_2107_03535.isClosed_nonnegL2Cone`, `Papers.arxiv_2107_03535.convex_nonnegL2Cone`,
  `Papers.arxiv_2107_03535.nonnegL2PairCone`, `Papers.arxiv_2107_03535.nonnegL2PairCone_def`,
  `Papers.arxiv_2107_03535.mem_nonnegL2PairCone_iff`,
  `Papers.arxiv_2107_03535.zero_mem_nonnegL2PairCone`,
  `Papers.arxiv_2107_03535.nonempty_nonnegL2PairCone`,
  `Papers.arxiv_2107_03535.convex_nonnegL2PairCone`,
  `Papers.arxiv_2107_03535.isClosed_nonnegL2PairCone`,
  `Papers.arxiv_2107_03535.isWeakSeqClosed_nonnegL2PairCone`.
- **Indicator & penalties**: `Papers.arxiv_2107_03535.indicatorNonnegL2PairCone`,
  `Papers.arxiv_2107_03535.indicatorNonnegL2PairCone_def`,
  `Papers.arxiv_2107_03535.indicatorNonnegL2PairCone_of_mem`,
  `Papers.arxiv_2107_03535.indicatorNonnegL2PairCone_of_notMem`,
  `Papers.arxiv_2107_03535.isWeakSeqLowerSemicontinuous_indicatorNonnegL2PairCone`,
  `Papers.arxiv_2107_03535.contRegR`, `Papers.arxiv_2107_03535.contRegR_def`,
  `Papers.arxiv_2107_03535.contRegR_eq_norm_sq`, `Papers.arxiv_2107_03535.contSepS`,
  `Papers.arxiv_2107_03535.contSepS_def`, `Papers.arxiv_2107_03535.contSepS_eq_inner`,
  `Papers.arxiv_2107_03535.abs_contSepS_le_half_norm_sq`.
- **Radon transform bridge**: `Papers.arxiv_2107_03535.realRadonL2CLM`,
  `Papers.arxiv_2107_03535.realRadonL2CLM_coeFn_ae`,
  `Papers.arxiv_2107_03535.norm_realRadonL2CLM_le`, `Papers.arxiv_2107_03535.dualEnergyRadonCLM`,
  `dualEnergyRadonCLM_zero`, `dualEnergyRadonCLM_one`.
- **Pixel discretization**: `Papers.arxiv_2107_03535.pixelBasisFun`,
  `pixelBasisFun_def`, `mem_nonnegL2Cone_pixelBasisFun`,
  `Papers.arxiv_2107_03535.inner_nonnegL2Cone_pixelBasisFun_nonneg`,
  `Papers.arxiv_2107_03535.norm_pixelBasisFun_eq_one`,
  `Papers.arxiv_2107_03535.inner_pixelBasisFun_eq_zero`, `Papers.arxiv_2107_03535.approxSubspace`,
  `Papers.arxiv_2107_03535.approxSubspace_def`,
  `instFiniteDimensionalApproxSubspace`, `pixelProj`,
  `Papers.arxiv_2107_03535.pixelProj_def`, `Papers.arxiv_2107_03535.pixelProj_eq_sum`,
  `Papers.arxiv_2107_03535.pixelProj_mem_nonnegL2Cone`, `Papers.arxiv_2107_03535.pixelProj_tendsto`,
  `Papers.arxiv_2107_03535.dualPixelProj`, `Papers.arxiv_2107_03535.dualPixelProj_def`,
  `Papers.arxiv_2107_03535.dualPixelProj_apply`, `Papers.arxiv_2107_03535.dualApproxSubspace`,
  `Papers.arxiv_2107_03535.dualApproxSubspace_def`,
  `Papers.arxiv_2107_03535.mem_dualApproxSubspace_iff`,
  `isClosed_dualApproxSubspace`, `dualPixelProj_idem`,
  `Papers.arxiv_2107_03535.dualPixelProj_mem_subspace`,
  `Papers.arxiv_2107_03535.dualPixelProj_eq_self_iff`,
  `Papers.arxiv_2107_03535.inner_dualPixelProj_eq`,
  `Papers.arxiv_2107_03535.dualPixelProj_mem_nonnegL2PairCone`,
  `Papers.arxiv_2107_03535.dualPixelProj_tendsto`,
  `Papers.arxiv_2107_03535.dualPixelProj_sub_orthogonal`,
  `Papers.arxiv_2107_03535.norm_dualPixelProj_le_norm`.

## Source correspondence

- Section 2 (`main.tex` lines 294–357): `L2Omega`, `DualEnergySpace`,
  `nonnegL2Cone`, `nonnegL2PairCone`, `indicatorNonnegL2PairCone`, `contRegR`, `contSepS`,
  `realRadonL2CLM`, `realRadonL2CLM_coeFn_ae`, `dualEnergyRadonCLM`, `pixelBasisFun`,
  `approxSubspace`, `pixelProj`, `dualPixelProj`, `dualApproxSubspace`.
- Theorem 2.1 (`main.tex` lines 438–451): `pixelProj_tendsto`,
  `dualPixelProj_tendsto`, `norm_dualPixelProj_le_norm`.
-/

noncomputable section

open Function MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2107_03535

/-! ### Function Spaces, Nonnegative Cone, and Continuous Regularizers -/

@[expose] public section

section SpacesAndPenalties

/-- Real square-integrable function space `L²(Ω)` with respect to restricted Lebesgue measure on
`Ω ⊆ ℝ²`. -/
abbrev L2Omega (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Type :=
  MeasureTheory.Lp ℝ 2 (volume.restrict Ω)

/-- Dual-energy product Hilbert space `L²(Ω)² = PiLp 2 (fun _ : Fin 2 ↦ L2Omega Ω)`. -/
abbrev DualEnergySpace (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Type :=
  PiLp 2 (fun _ : Fin 2 ↦ L2Omega Ω)

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Squared `L²` norm on `DualEnergySpace Ω` equals the sum of component squared norms. -/
theorem norm_sq_dualEnergySpace (g : DualEnergySpace Ω) :
    ‖g‖ ^ 2 = ‖g 0‖ ^ 2 + ‖g 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

/-- Inner product on `DualEnergySpace Ω` splits as the sum of component `L²(Ω)` inner products. -/
theorem inner_dualEnergySpace (g h : DualEnergySpace Ω) :
    ⟪g, h⟫_ℝ = ⟪g 0, h 0⟫_ℝ + ⟪g 1, h 1⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, add_comm]

/-- Nonnegative cone `L²_+(Ω) = {f ∈ L²(Ω) | 0 ≤ f}` in `L²(Ω)`. -/
def nonnegL2Cone (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Set (L2Omega Ω) := {f | 0 ≤ f}

/-- Definitional characterization of `nonnegL2Cone`. -/
theorem nonnegL2Cone_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    nonnegL2Cone Ω = {f : L2Omega Ω | 0 ≤ f} := rfl

/-- Membership in `nonnegL2Cone Ω` is equivalent to `0 ≤ f` almost everywhere on `Ω`. -/
@[simp, grind =]
theorem mem_nonnegL2Cone_iff {f : L2Omega Ω} :
    f ∈ nonnegL2Cone Ω ↔ 0 ≤ᵐ[volume.restrict Ω] f :=
  (Lp.coeFn_nonneg f).symm

/-- Nonnegativity cone `nonnegL2Cone Ω` is norm-closed in `L2Omega Ω`. -/
theorem isClosed_nonnegL2Cone (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClosed (nonnegL2Cone Ω) :=
  isClosed_le continuous_const continuous_id

/-- Nonnegativity cone `nonnegL2Cone Ω` is convex in `L2Omega Ω`. -/
theorem convex_nonnegL2Cone (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    Convex ℝ (nonnegL2Cone Ω) := fun f hf g hg a b ha hb _ ↦ by
  rw [mem_nonnegL2Cone_iff] at hf hg ⊢
  filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g, hf, hg]
    with x hx_add hx_af hx_bg hfx hgx
  rw [hx_add, Pi.add_apply, hx_af, hx_bg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hfx) (mul_nonneg hb hgx)

/-- Product nonnegative cone `L²_+(Ω)²` in `DualEnergySpace Ω`. -/
def nonnegL2PairCone (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Set (DualEnergySpace Ω) :=
  {g | g 0 ∈ nonnegL2Cone Ω ∧ g 1 ∈ nonnegL2Cone Ω}

/-- Definitional characterization of `nonnegL2PairCone`. -/
theorem nonnegL2PairCone_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    nonnegL2PairCone Ω = {g : DualEnergySpace Ω | g 0 ∈ nonnegL2Cone Ω ∧ g 1 ∈ nonnegL2Cone Ω} :=
  rfl

/-- Membership characterization of `nonnegL2PairCone`. -/
@[simp, grind =]
theorem mem_nonnegL2PairCone_iff {g : DualEnergySpace Ω} :
    g ∈ nonnegL2PairCone Ω ↔ g 0 ∈ nonnegL2Cone Ω ∧ g 1 ∈ nonnegL2Cone Ω := Iff.rfl

/-- Zero belongs to `nonnegL2PairCone Ω`. -/
theorem zero_mem_nonnegL2PairCone (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    (0 : DualEnergySpace Ω) ∈ nonnegL2PairCone Ω := by
  refine ⟨?_, ?_⟩ <;> rw [mem_nonnegL2Cone_iff] <;>
    exact ((Lp.coeFn_zero ℝ 2 (volume.restrict Ω)).symm).le

/-- `nonnegL2PairCone Ω` is nonempty. -/
theorem nonempty_nonnegL2PairCone (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    (nonnegL2PairCone Ω).Nonempty :=
  ⟨0, zero_mem_nonnegL2PairCone Ω⟩

/-- `nonnegL2PairCone Ω` is convex in `DualEnergySpace Ω`. -/
theorem convex_nonnegL2PairCone (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    Convex ℝ (nonnegL2PairCone Ω) := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨(convex_nonnegL2Cone Ω) hx.1 hy.1 ha hb hab, (convex_nonnegL2Cone Ω) hx.2 hy.2 ha hb hab⟩

/-- `nonnegL2PairCone Ω` is norm-closed in `DualEnergySpace Ω`. -/
theorem isClosed_nonnegL2PairCone (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClosed (nonnegL2PairCone Ω) :=
  ((isClosed_nonnegL2Cone Ω).preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ L2Omega Ω) 0)).inter
    ((isClosed_nonnegL2Cone Ω).preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ L2Omega Ω) 1))

/-- `nonnegL2PairCone Ω` is sequentially weakly closed in `DualEnergySpace Ω` by Mazur's lemma. -/
theorem isWeakSeqClosed_nonnegL2PairCone (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.IsWeakSeqClosed (nonnegL2PairCone Ω) :=
  (isClosed_nonnegL2PairCone Ω).isWeakSeqClosed_of_convex (convex_nonnegL2PairCone Ω)

/-- Extended-real indicator function `χ_{L²_+(Ω)²}` (`0` on the cone, `⊤` outside). -/
def indicatorNonnegL2PairCone (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : DualEnergySpace Ω) : EReal := by
  classical exact if g ∈ nonnegL2PairCone Ω then 0 else ⊤

/-- Definitional unfolding of `indicatorNonnegL2PairCone`. -/
theorem indicatorNonnegL2PairCone_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g : DualEnergySpace Ω) :
    indicatorNonnegL2PairCone Ω g =
      @ite EReal (g ∈ nonnegL2PairCone Ω) (Classical.propDecidable _) 0 ⊤ := rfl

/-- Evaluation of `indicatorNonnegL2PairCone` on elements inside `nonnegL2PairCone Ω`. -/
@[simp, grind =]
theorem indicatorNonnegL2PairCone_of_mem {g : DualEnergySpace Ω} (hg : g ∈ nonnegL2PairCone Ω) :
    indicatorNonnegL2PairCone Ω g = 0 := by
  rw [indicatorNonnegL2PairCone_def]; exact ite_eq_left hg

/-- Evaluation of `indicatorNonnegL2PairCone` on elements outside `nonnegL2PairCone Ω`. -/
@[simp, grind =]
theorem indicatorNonnegL2PairCone_of_notMem {g : DualEnergySpace Ω} (hg : g ∉ nonnegL2PairCone Ω) :
    indicatorNonnegL2PairCone Ω g = ⊤ := by
  rw [indicatorNonnegL2PairCone_def]; exact ite_eq_right hg

/-- `indicatorNonnegL2PairCone` is sequentially weakly lower semicontinuous. -/
theorem isWeakSeqLowerSemicontinuous_indicatorNonnegL2PairCone
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.IsWeakSeqLowerSemicontinuous (indicatorNonnegL2PairCone Ω) := by
  rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
  intro g u hu
  by_cases hg : g ∈ nonnegL2PairCone Ω
  · rw [indicatorNonnegL2PairCone_of_mem hg]
    refine (liminf_const (0 : EReal)).symm.trans_le
      (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
    by_cases hn : u n ∈ nonnegL2PairCone Ω <;> simp [hn]
  · rw [indicatorNonnegL2PairCone_of_notMem hg]
    have hnot_ev : ∀ᶠ n in atTop, u n ∉ nonnegL2PairCone Ω := by
      by_contra hfreq
      rw [Filter.not_eventually, Filter.frequently_iff_seq_forall] at hfreq
      obtain ⟨σ, hσ_mono, hσ_mem⟩ := hfreq
      push Not at hσ_mem
      exact hg (TauCeti.isWeakSeqClosed_iff.mp (isWeakSeqClosed_nonnegL2PairCone Ω)
        hσ_mem (hu.comp hσ_mono))
    have hev_top : ∀ᶠ n in atTop, indicatorNonnegL2PairCone Ω (u n) = ⊤ :=
      hnot_ev.mono fun _ hn ↦ indicatorNonnegL2PairCone_of_notMem hn
    exact ((Filter.liminf_congr hev_top).trans (liminf_const ⊤)).ge

/-- Continuous Tikhonov regularizer `R(g) = ∫_Ω (g₀(x)² + g₁(x)²) dx`. -/
def contRegR (g : DualEnergySpace Ω) : ℝ :=
  ∫ x in Ω, (g 0 x) ^ 2 + (g 1 x) ^ 2

/-- Definitional unfolding of `contRegR`. -/
theorem contRegR_def (g : DualEnergySpace Ω) :
    contRegR g = ∫ x in Ω, (g 0 x) ^ 2 + (g 1 x) ^ 2 := rfl

/-- `contRegR g` equals the squared `L²(Ω)²` Hilbert norm `‖g‖²`. -/
@[simp, grind =]
theorem contRegR_eq_norm_sq (g : DualEnergySpace Ω) : contRegR g = ‖g‖ ^ 2 := by
  have hsq (i : Fin 2) : Integrable (fun x ↦ (g i x) ^ 2) (volume.restrict Ω) := by
    simpa [sq, mul_comm] using L2.integrable_inner (𝕜 := ℝ) (g i) (g i)
  have hint (i : Fin 2) : (∫ x in Ω, (g i x) ^ 2) = ‖g i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (g i), L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
  rw [contRegR_def, integral_add (hsq 0) (hsq 1), hint 0, hint 1, norm_sq_dualEnergySpace]

/-- Continuous material-separating inner-product penalty `S(g) = ∫_Ω g₀(x) g₁(x) dx`. -/
def contSepS (g : DualEnergySpace Ω) : ℝ := ∫ x in Ω, g 0 x * g 1 x

/-- Definitional unfolding of `contSepS`. -/
theorem contSepS_def (g : DualEnergySpace Ω) :
    contSepS g = ∫ x in Ω, g 0 x * g 1 x := rfl

/-- `contSepS g` equals the `L²(Ω)` inner product `⟪g 0, g 1⟫`. -/
@[simp, grind =]
theorem contSepS_eq_inner (g : DualEnergySpace Ω) : contSepS g = ⟪g 0, g 1⟫_ℝ := by
  rw [contSepS_def, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])

/-- Sharp Cauchy–Schwarz / AM–GM bound `|S(g)| ≤ (1/2) ‖g‖²` on `DualEnergySpace Ω`. -/
theorem abs_contSepS_le_half_norm_sq (g : DualEnergySpace Ω) :
    |contSepS g| ≤ (1 / 2 : ℝ) * ‖g‖ ^ 2 := by
  rw [contSepS_eq_inner, norm_sq_dualEnergySpace]
  have hcs : |⟪g 0, g 1⟫_ℝ| ≤ ‖g 0‖ * ‖g 1‖ := abs_real_inner_le_norm (g 0) (g 1)
  nlinarith [sq_nonneg (‖g 0‖ - ‖g 1‖)]

end SpacesAndPenalties

end

/-! ### Real Planar Radon Transform Bridge to `DualEnergySpace Ω` -/

section RadonBridge

private lemma ray_param_mem_Icc_of_mem_closedBall
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s t R : ℝ) (hR : 0 ≤ R)
    (hx : s • ω.1 + t • perpUnit2 ω.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :
    t ∈ Set.Icc (-R) R := by
  have hnorm : ‖s • ω.1 + t • perpUnit2 ω.1‖ ≤ R := by simpa [dist_zero_right] using hx
  have hsq : s ^ 2 + t ^ 2 ≤ R ^ 2 := by
    have h1 : ‖s • ω.1 + t • perpUnit2 ω.1‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have horth : ⟪s • ω.1, t • perpUnit2 ω.1⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_comm, inner_perpUnit2_left, mul_zero, mul_zero]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_perpUnit2, norm_eq_of_mem_sphere,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, ← sq, ← sq, sq_abs, sq_abs] at h1
    exact h1
  have ht_abs : |t| ≤ R := by
    rw [← Real.sqrt_sq hR, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  exact abs_le.mp ht_abs

private lemma eLpNorm_realRadon_indicator_le
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩm : MeasurableSet Ω)
    {R : ℝ} (hR : 0 < R) (hΩb : Ω ⊆ Metric.closedBall 0 R) (f : L2Omega Ω) :
    AEStronglyMeasurable (Function.uncurry (realRadonTransform (Ω.indicator f))) radonMeasure2 ∧
      eLpNorm (Function.uncurry (realRadonTransform (Ω.indicator f))) 2 radonMeasure2 ≤
        ENNReal.ofReal (Real.sqrt (4 * Real.pi * R)) * eLpNorm f 2 (volume.restrict Ω) := by
  have hsm := Lp.aestronglyMeasurable f
  have hf_ind_sm : AEStronglyMeasurable (Ω.indicator (f : EuclideanSpace ℝ (Fin 2) → ℝ)) volume :=
    (aestronglyMeasurable_indicator_iff₀ hΩm.nullMeasurableSet).mpr hsm
  have hRf_sm : AEStronglyMeasurable
      (Function.uncurry (realRadonTransform (Ω.indicator f))) radonMeasure2 :=
    aestronglyMeasurable_realRadonTransform hf_ind_sm
  refine ⟨hRf_sm, ?_⟩
  let g0 : EuclideanSpace ℝ (Fin 2) → ℝ := hsm.mk f
  let F0 : EuclideanSpace ℝ (Fin 2) → ℝ := Ω.indicator g0
  have hF0_meas : Measurable F0 := hsm.stronglyMeasurable_mk.measurable.indicator hΩm
  have hF0_ae : Ω.indicator (f : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] F0 := by
    have hae := (ae_restrict_iff' hΩm).mp hsm.ae_eq_mk
    filter_upwards [hae] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp only [F0, g0, Set.indicator_of_mem hxΩ, hx hxΩ]
    · simp only [F0, Set.indicator_of_notMem hxΩ]
  have hRF0_sm : AEStronglyMeasurable (Function.uncurry (realRadonTransform F0)) radonMeasure2 :=
    aestronglyMeasurable_realRadonTransform hF0_meas.aestronglyMeasurable
  rw [eLpNorm_congr_ae (ae_realRadonTransform_congr hF0_ae)]
  have hef_eq : eLpNorm F0 2 volume = eLpNorm f 2 (volume.restrict Ω) := by
    rw [← eLpNorm_congr_ae hF0_ae, eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet]
  rw [← hef_eq]
  have hslice (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) :
      ‖Function.uncurry (realRadonTransform F0) p‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * R) *
          ∫⁻ t : ℝ, ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ ^ (2 : ℝ) := by
    let indR : ℝ → ℝ≥0∞ := (Set.Icc (-R) R).indicator 1
    have hindR : Measurable indR := measurable_const.indicator measurableSet_Icc
    have hg2 : Measurable (fun t : ℝ ↦ ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ) :=
      (hF0_meas.comp (measurable_const.add (measurable_id.smul_const (perpUnit2 p.1.1)))).eNorm
    have hmul_eq (t : ℝ) : ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ =
        indR t * ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ := by
      by_cases ht : t ∈ Set.Icc (-R) R
      · simp [indR, Set.indicator_of_mem ht]
      · have hnotΩ : p.2 • p.1.1 + t • perpUnit2 p.1.1 ∉ Ω := fun hm ↦
          ht (ray_param_mem_Icc_of_mem_closedBall p.1 p.2 t R hR.le (hΩb hm))
        simp [F0, Set.indicator_of_notMem hnotΩ]
    have hconj : Real.HolderConjugate 2 2 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hindR.aemeasurable hg2.aemeasurable
    have h1 : ‖Function.uncurry (realRadonTransform F0) p‖ₑ ≤
        ∫⁻ t : ℝ, indR t * ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ := by
      simpa only [Function.uncurry, realRadonTransform_apply, ← hmul_eq] using
        eNorm_integral_le_lintegral_eNorm (fun t : ℝ ↦ F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1))
    have hindR_sq : (∫⁻ t : ℝ, indR t ^ (2 : ℝ)) = ENNReal.ofReal (2 * R) := by
      have hsq_id : (fun t : ℝ ↦ indR t ^ (2 : ℝ)) = indR := by
        ext t; by_cases ht : t ∈ Set.Icc (-R) R <;> simp [indR, ht]
      rw [hsq_id, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
      congr 1; ring
    calc ‖Function.uncurry (realRadonTransform F0) p‖ₑ ^ (2 : ℝ)
        ≤ (∫⁻ t : ℝ, indR t * ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h1 zero_le_two
      _ ≤ (((∫⁻ t, indR t ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) *
            ((∫⁻ t, ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))) ^
            (2 : ℝ) := ENNReal.rpow_le_rpow hcs zero_le_two
      _ = ENNReal.ofReal (2 * R) *
            ∫⁻ t : ℝ, ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one, hindR_sq]
  let mω : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ p.1.1.1
  have hmω : Measurable mω := measurable_subtype_coe.comp measurable_fst.fst
  have hray_meas : Measurable (fun p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) × ℝ ↦
      p.1.2 • p.1.1.1 + p.2 • perpUnit2 p.1.1.1) :=
    (measurable_fst.snd.smul hmω).add
      (measurable_snd.smul (continuous_perpUnit2.measurable.comp hmω))
  have hrhs_meas : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ENNReal.ofReal (2 * R) *
        ∫⁻ t : ℝ, ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ ^ (2 : ℝ)) :=
    measurable_const.mul
      ((((hF0_meas.comp hray_meas).eNorm).pow_const (2 : ℝ)).lintegral_prod_right')
  have h_total : (∫⁻ p, ‖Function.uncurry (realRadonTransform F0) p‖ₑ ^ (2 : ℝ) ∂radonMeasure2) ≤
      ENNReal.ofReal (4 * Real.pi * R) * ∫⁻ x, ‖F0 x‖ₑ ^ (2 : ℝ) := by
    refine (lintegral_mono hslice).trans ?_
    rw [radonMeasure2_def, lintegral_prod _ hrhs_meas.aemeasurable]
    have h_inner (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        (∫⁻ s : ℝ, ENNReal.ofReal (2 * R) *
          ∫⁻ t : ℝ, ‖F0 (s • ω.1 + t • perpUnit2 ω.1)‖ₑ ^ (2 : ℝ)) =
          ENNReal.ofReal (2 * R) * ∫⁻ x, ‖F0 x‖ₑ ^ (2 : ℝ) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦ ‖F0 (planarFrameEquiv ω q)‖ₑ ^ (2 : ℝ)) :=
        ((hF0_meas.comp (planarFrameEquiv ω).measurable).eNorm).pow_const (2 : ℝ)
      change (∫⁻ s : ℝ, ENNReal.ofReal (2 * R) *
        ∫⁻ t : ℝ, ‖F0 (planarFrameEquiv ω (s, t))‖ₑ ^ (2 : ℝ)) = _
      rw [lintegral_const_mul _ hm.lintegral_prod_right']
      congr 1
      rw [← lintegral_prod _ hm.aemeasurable,
        (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
          (planarFrameEquiv ω).measurableEmbedding (fun x ↦ ‖F0 x‖ₑ ^ (2 : ℝ))]
    simp_rw [h_inner]
    rw [lintegral_const, toSphere_volume_two_univ, mul_comm (_ * _), ← mul_assoc,
      ← ENNReal.ofReal_mul Real.two_pi_pos.le]
    refine le_of_eq ?_
    congr 2; ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hRF0_sm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF0_meas.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  calc (∫⁻ p, ‖Function.uncurry (realRadonTransform F0) p‖ₑ ^ (2 : ℝ) ∂radonMeasure2) ^ (2 : ℝ)⁻¹
      ≤ (ENNReal.ofReal (4 * Real.pi * R) * ∫⁻ x, ‖F0 x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow h_total (by positivity)
    _ = ENNReal.ofReal (Real.sqrt (4 * Real.pi * R)) *
          (∫⁻ x, ‖F0 x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), Real.sqrt_eq_rpow, one_div,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

private lemma integrable_slice_ae_of_memLp_omega
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩm : MeasurableSet Ω)
    {R : ℝ} (hR : 0 < R) (hΩb : Ω ⊆ Metric.closedBall 0 R) (f : L2Omega Ω) :
    ∀ᵐ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ∂radonMeasure2,
      Integrable (fun t : ℝ ↦ Ω.indicator (f : EuclideanSpace ℝ (Fin 2) → ℝ)
        (p.2 • p.1.1 + t • perpUnit2 p.1.1)) volume := by
  have hsm := Lp.aestronglyMeasurable f
  let g0 : EuclideanSpace ℝ (Fin 2) → ℝ := hsm.mk f
  let F0 : EuclideanSpace ℝ (Fin 2) → ℝ := Ω.indicator g0
  have hF0_meas : Measurable F0 := hsm.stronglyMeasurable_mk.measurable.indicator hΩm
  have hF0_ae : Ω.indicator (f : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] F0 := by
    have hae := (ae_restrict_iff' hΩm).mp hsm.ae_eq_mk
    filter_upwards [hae] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp only [F0, g0, Set.indicator_of_mem hxΩ, hx hxΩ]
    · simp only [F0, Set.indicator_of_notMem hxΩ]
  have hF0_memLp : MemLp F0 2 volume :=
    ((memLp_indicator_iff_restrict hΩm.nullMeasurableSet).mpr (Lp.memLp f)).ae_eq hF0_ae
  have hF0_sq_lt_top : ∫⁻ x, ‖F0 x‖ₑ ^ (2 : ℝ) < ⊤ := by
    have he := hF0_memLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF0_meas.aestronglyMeasurable] at he
    simp only [ENNReal.toReal_ofNat, one_div] at he
    have hpow := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2) he.ne
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one] at hpow
  let mω : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ p.1.1.1
  have hmω : Measurable mω := measurable_subtype_coe.comp measurable_fst.fst
  have hray_meas : Measurable (fun p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) × ℝ ↦
      p.1.2 • p.1.1.1 + p.2 • perpUnit2 p.1.1.1) :=
    (measurable_fst.snd.smul hmω).add
      (measurable_snd.smul (continuous_perpUnit2.measurable.comp hmω))
  have hint_sq_meas : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ∫⁻ t : ℝ, ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ ^ (2 : ℝ)) :=
    (((hF0_meas.comp hray_meas).eNorm).pow_const (2 : ℝ)).lintegral_prod_right'
  have hprod_lt_top : (∫⁻ p, (∫⁻ t : ℝ, ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ ^ (2 : ℝ))
      ∂radonMeasure2) < ⊤ := by
    rw [radonMeasure2_def, lintegral_prod _ hint_sq_meas.aemeasurable]
    have h_inner (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        (∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖F0 (s • ω.1 + t • perpUnit2 ω.1)‖ₑ ^ (2 : ℝ)) =
          ∫⁻ x, ‖F0 x‖ₑ ^ (2 : ℝ) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦ ‖F0 (planarFrameEquiv ω q)‖ₑ ^ (2 : ℝ)) :=
        ((hF0_meas.comp (planarFrameEquiv ω).measurable).eNorm).pow_const (2 : ℝ)
      change (∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖F0 (planarFrameEquiv ω (s, t))‖ₑ ^ (2 : ℝ)) = _
      rw [← lintegral_prod _ hm.aemeasurable,
        (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
          (planarFrameEquiv ω).measurableEmbedding (fun x ↦ ‖F0 x‖ₑ ^ (2 : ℝ))]
    simp_rw [h_inner]
    rw [lintegral_const, toSphere_volume_two_univ]
    exact ENNReal.mul_lt_top hF0_sq_lt_top ENNReal.ofReal_lt_top
  have hae_sq_lt_top : ∀ᵐ p ∂radonMeasure2,
      (∫⁻ t : ℝ, ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ ^ (2 : ℝ)) < ⊤ :=
    ae_lt_top hint_sq_meas hprod_lt_top.ne
  have hae_slice_eq : ∀ᵐ p ∂radonMeasure2,
      (fun t : ℝ ↦ Ω.indicator (f : EuclideanSpace ℝ (Fin 2) → ℝ)
        (p.2 • p.1.1 + t • perpUnit2 p.1.1)) =ᵐ[volume]
      (fun t : ℝ ↦ F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)) := by
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hF0_ae
    let indN : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := N.indicator 1
    have hindN : Measurable indN := measurable_const.indicator hN_meas
    have h_lint_meas : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        ∫⁻ t : ℝ, indN (p.2 • p.1.1 + t • perpUnit2 p.1.1)) :=
      (hindN.comp hray_meas).lintegral_prod_right'
    have h_zero :
        ∫⁻ p, (∫⁻ t : ℝ, indN (p.2 • p.1.1 + t • perpUnit2 p.1.1)) ∂radonMeasure2 = 0 := by
      rw [radonMeasure2_def, lintegral_prod _ h_lint_meas.aemeasurable]
      refine (lintegral_eq_zero_iff h_lint_meas.lintegral_prod_right').mpr (.of_forall fun ω ↦ ?_)
      have hm : Measurable (fun q : ℝ × ℝ ↦ indN (planarFrameEquiv ω q)) :=
        hindN.comp (planarFrameEquiv ω).measurable
      change (∫⁻ s : ℝ, ∫⁻ t : ℝ, indN (planarFrameEquiv ω (s, t))) = 0
      rw [← lintegral_prod _ hm.aemeasurable,
        (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
          (planarFrameEquiv ω).measurableEmbedding indN, lintegral_indicator_one hN_meas, hN_zero]
    refine ((lintegral_eq_zero_iff h_lint_meas).mp h_zero).mono fun p hp ↦ ?_
    have h_ae_t := (lintegral_eq_zero_iff (hindN.comp
      (measurable_const.add (measurable_id.smul_const (perpUnit2 p.1.1))))).mp hp
    exact h_ae_t.mono fun t ht ↦ by_contra fun hne ↦ by
      simp [indN, Set.indicator_of_mem (hN_sub hne)] at ht
  filter_upwards [hae_sq_lt_top, hae_slice_eq] with p hp_sq hp_eq
  refine Integrable.congr ?_ hp_eq.symm
  have hslice_meas : Measurable (fun t : ℝ ↦ F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)) :=
    hF0_meas.comp (measurable_const.add (measurable_id.smul_const (perpUnit2 p.1.1)))
  refine ⟨hslice_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let indR : ℝ → ℝ≥0∞ := (Set.Icc (-R) R).indicator 1
  have hindR : Measurable indR := measurable_const.indicator measurableSet_Icc
  have hmul_eq (t : ℝ) : ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ =
      indR t * ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ := by
    by_cases ht : t ∈ Set.Icc (-R) R
    · simp [indR, Set.indicator_of_mem ht]
    · have hnotΩ : p.2 • p.1.1 + t • perpUnit2 p.1.1 ∉ Ω := fun hm ↦
        ht (ray_param_mem_Icc_of_mem_closedBall p.1 p.2 t R hR.le (hΩb hm))
      simp [F0, Set.indicator_of_notMem hnotΩ]
  have hconj : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    hindR.aemeasurable hslice_meas.eNorm.aemeasurable
  have hindR_sq : (∫⁻ t : ℝ, indR t ^ (2 : ℝ)) = ENNReal.ofReal (2 * R) := by
    have hsq_id : (fun t : ℝ ↦ indR t ^ (2 : ℝ)) = indR := by
      ext t; by_cases ht : t ∈ Set.Icc (-R) R <;> simp [indR, ht]
    rw [hsq_id, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    congr 1; ring
  have hle : (∫⁻ t : ℝ, ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ) ≤
      (ENNReal.ofReal (2 * R)) ^ (1 / (2 : ℝ)) *
        (∫⁻ t : ℝ, ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    calc ∫⁻ t : ℝ, ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ
        = ∫⁻ t : ℝ, indR t * ‖F0 (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ :=
          lintegral_congr hmul_eq
      _ ≤ _ := hcs
      _ = _ := by rw [hindR_sq]
  refine hle.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hp_sq.ne

private def realRadonL2LM
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩm : MeasurableSet Ω)
    {R : ℝ} (hR : 0 < R) (hΩb : Ω ⊆ Metric.closedBall 0 R) :
    L2Omega Ω →ₗ[ℝ] MeasureTheory.Lp ℝ 2 MeasureTheory.radonMeasure2 where
  toFun f :=
    let h := eLpNorm_realRadon_indicator_le Ω hΩm hR hΩb f
    MemLp.toLp _ (h.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)))
  map_add' f g := by
    apply Lp.ext
    have hcoe_add : Ω.indicator ((↑(f + g) : L2Omega Ω) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
        Ω.indicator (f : EuclideanSpace ℝ (Fin 2) → ℝ) +
          Ω.indicator (g : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      have hae := (ae_restrict_iff' hΩm).mp (Lp.coeFn_add f g)
      filter_upwards [hae] with x hx
      by_cases hxΩ : x ∈ Ω
      · rw [Set.indicator_of_mem hxΩ, Pi.add_apply, Set.indicator_of_mem hxΩ,
          Set.indicator_of_mem hxΩ, hx hxΩ, Pi.add_apply]
      · simp [Set.indicator_of_notMem hxΩ]
    have hRadd := ae_realRadonTransform_congr hcoe_add
    have hf_int := integrable_slice_ae_of_memLp_omega Ω hΩm hR hΩb f
    have hg_int := integrable_slice_ae_of_memLp_omega Ω hΩm hR hΩb g
    have hsum_ae : Function.uncurry (realRadonTransform
        (Ω.indicator (f : EuclideanSpace ℝ (Fin 2) → ℝ) +
          Ω.indicator (g : EuclideanSpace ℝ (Fin 2) → ℝ))) =ᵐ[radonMeasure2]
        Function.uncurry (realRadonTransform (Ω.indicator f)) +
          Function.uncurry (realRadonTransform (Ω.indicator g)) := by
      filter_upwards [hf_int, hg_int] with p hp_f hp_g
      exact realRadonTransform_add p.1 p.2 hp_f hp_g
    exact (MemLp.coeFn_toLp _).trans ((hRadd.trans hsum_ae).trans
      (((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans (Lp.coeFn_add _ _).symm))
  map_smul' c f := by
    apply Lp.ext
    have hcoe_smul :
        Ω.indicator ((↑(c • f) : L2Omega Ω) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
          c • Ω.indicator (f : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      have hae := (ae_restrict_iff' hΩm).mp (Lp.coeFn_smul c f)
      filter_upwards [hae] with x hx
      by_cases hxΩ : x ∈ Ω
      · simp [Set.indicator_of_mem hxΩ, hx hxΩ]
      · simp [Set.indicator_of_notMem hxΩ]
    have hRsmul := ae_realRadonTransform_congr hcoe_smul
    have hsmul_ae : Function.uncurry (realRadonTransform
        (c • Ω.indicator (f : EuclideanSpace ℝ (Fin 2) → ℝ))) =ᵐ[radonMeasure2]
        c • Function.uncurry (realRadonTransform (Ω.indicator f)) :=
      Eventually.of_forall fun p ↦ realRadonTransform_smul c _ p.1 p.2
    exact (MemLp.coeFn_toLp _).trans ((hRsmul.trans hsmul_ae).trans
      (((MemLp.coeFn_toLp _).const_smul c).symm.trans (Lp.coeFn_smul c _).symm))

private lemma realRadonL2LM_coeFn_ae
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩm : MeasurableSet Ω)
    {R : ℝ} (hR : 0 < R) (hΩb : Ω ⊆ Metric.closedBall 0 R) (f : L2Omega Ω) :
    (realRadonL2LM Ω hΩm hR hΩb f :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ) =ᵐ[radonMeasure2]
      Function.uncurry (realRadonTransform (Ω.indicator f)) := by
  dsimp [realRadonL2LM]
  exact MemLp.coeFn_toLp _

public section

/-- Continuous linear planar Radon operator
`L²(Ω) →L[ℝ] L²(S¹ × ℝ, radonMeasure2)` for a measurable bounded domain `Ω ⊆ closedBall 0 R`. -/
def realRadonL2CLM
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩm : MeasurableSet Ω)
    {R : ℝ} (hR : 0 < R) (hΩb : Ω ⊆ Metric.closedBall 0 R) :
    L2Omega Ω →L[ℝ] MeasureTheory.Lp ℝ 2 MeasureTheory.radonMeasure2 :=
  (realRadonL2LM Ω hΩm hR hΩb).mkContinuous (Real.sqrt (4 * Real.pi * R)) fun f ↦ by
    have hbound := (eLpNorm_realRadon_indicator_le Ω hΩm hR hΩb f).2
    have hnorm : ‖realRadonL2LM Ω hΩm hR hΩb f‖ =
        (eLpNorm (Function.uncurry (realRadonTransform (Ω.indicator f)))
          2 radonMeasure2).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (realRadonL2LM_coeFn_ae Ω hΩm hR hΩb f)]
    rw [hnorm, Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound.trans_eq ?_)
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

/-- Almost-everywhere pointwise representation of `realRadonL2CLM` on `S¹ × ℝ`. -/
theorem realRadonL2CLM_coeFn_ae
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩm : MeasurableSet Ω)
    {R : ℝ} (hR : 0 < R) (hΩb : Ω ⊆ Metric.closedBall 0 R) (f : L2Omega Ω) :
    (realRadonL2CLM Ω hΩm hR hΩb f :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ) =ᵐ[radonMeasure2]
      Function.uncurry (realRadonTransform (Ω.indicator f)) := by
  change (realRadonL2LM Ω hΩm hR hΩb f : _) =ᵐ[radonMeasure2] _
  exact realRadonL2LM_coeFn_ae Ω hΩm hR hΩb f

/-- Operator-norm bound `‖realRadonL2CLM Ω hΩm hR hΩb‖ ≤ √(4 π R)` from support length `2 R`
and `σ(S¹) = 2 π`. -/
theorem norm_realRadonL2CLM_le
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩm : MeasurableSet Ω)
    {R : ℝ} (hR : 0 < R) (hΩb : Ω ⊆ Metric.closedBall 0 R) :
    ‖realRadonL2CLM Ω hΩm hR hΩb‖ ≤ Real.sqrt (4 * Real.pi * R) := by
  change ‖(realRadonL2LM Ω hΩm hR hΩb).mkContinuous _ _‖ ≤ _
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end

@[expose] public section

/-- Continuous dual-energy Radon forward operator `A : L²(Ω)² →L[ℝ] L²(S¹ × ℝ)²` defined by
`A(g₀, g₁) = (c₁₁ R g₀ + c₁₂ R g₁, c₂₁ R g₀ + c₂₂ R g₁)`. -/
def dualEnergyRadonCLM
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩm : MeasurableSet Ω)
    {R : ℝ} (hR : 0 < R) (hΩb : Ω ⊆ Metric.closedBall 0 R)
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    DualEnergySpace Ω →L[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ MeasureTheory.Lp ℝ 2 MeasureTheory.radonMeasure2) :=
  let Rop := realRadonL2CLM Ω hΩm hR hΩb
  let p₀ := PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) 0
  let p₁ := PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) 1
  let row₀ := c₁₁ • (Rop.comp p₀) + c₁₂ • (Rop.comp p₁)
  let row₁ := c₂₁ • (Rop.comp p₀) + c₂₂ • (Rop.comp p₁)
  let e := PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 2 ↦ MeasureTheory.Lp ℝ 2 MeasureTheory.radonMeasure2)
  e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ Fin.cases row₀ (fun _ ↦ row₁) i)

/-- Coordinate evaluation of `dualEnergyRadonCLM` at energy index `0`. -/
@[simp, grind =]
theorem dualEnergyRadonCLM_zero
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩm : MeasurableSet Ω)
    {R : ℝ} (hR : 0 < R) (hΩb : Ω ⊆ Metric.closedBall 0 R)
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (g : DualEnergySpace Ω) :
    dualEnergyRadonCLM Ω hΩm hR hΩb c₁₁ c₁₂ c₂₁ c₂₂ g 0 =
      c₁₁ • realRadonL2CLM Ω hΩm hR hΩb (g 0) + c₁₂ • realRadonL2CLM Ω hΩm hR hΩb (g 1) := rfl

/-- Coordinate evaluation of `dualEnergyRadonCLM` at energy index `1`. -/
@[simp, grind =]
theorem dualEnergyRadonCLM_one
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩm : MeasurableSet Ω)
    {R : ℝ} (hR : 0 < R) (hΩb : Ω ⊆ Metric.closedBall 0 R)
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (g : DualEnergySpace Ω) :
    dualEnergyRadonCLM Ω hΩm hR hΩb c₁₁ c₁₂ c₂₁ c₂₂ g 1 =
      c₂₁ • realRadonL2CLM Ω hΩm hR hΩb (g 0) + c₂₂ • realRadonL2CLM Ω hΩm hR hΩb (g 1) := rfl

end

end RadonBridge

/-! ### Piecewise-Constant Discretization and Orthogonal Projectors `P_N` -/

@[expose] public section

section PixelDiscretization

/-- `L²(Ω)`-normalized pixel basis function `φ_{j,N} = |U(j,N)|^{-1/2} 1_{U(j,N)}`. -/
def pixelBasisFun (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) (j : ι N) : L2Omega Ω :=
  (Real.sqrt (volume.real (U N j)))⁻¹ •
    indicatorConstLp 2 (hU_meas N j)
      (((Measure.restrict_apply_le Ω (U N j)).trans_lt (hU_lt_top N j)).ne) (1 : ℝ)

/-- Definitional unfolding of `pixelBasisFun`. -/
theorem pixelBasisFun_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) (j : ι N) :
    pixelBasisFun Ω U hU_meas hU_lt_top N j =
      (Real.sqrt (volume.real (U N j)))⁻¹ •
        indicatorConstLp 2 (hU_meas N j)
          (((Measure.restrict_apply_le Ω (U N j)).trans_lt (hU_lt_top N j)).ne) (1 : ℝ) := rfl

/-- Each pixel basis function `φ_{j,N}` is nonnegative a.e. on `Ω`. -/
theorem mem_nonnegL2Cone_pixelBasisFun (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) (j : ι N) :
    pixelBasisFun Ω U hU_meas hU_lt_top N j ∈ nonnegL2Cone Ω := by
  rw [pixelBasisFun_def, mem_nonnegL2Cone_iff]
  let ind1 : L2Omega Ω := indicatorConstLp 2 (hU_meas N j)
    (((Measure.restrict_apply_le Ω (U N j)).trans_lt (hU_lt_top N j)).ne) (1 : ℝ)
  have hcoe : (ind1 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω]
      (U N j).indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (volume.real (U N j)))⁻¹) ind1, hcoe] with x hx1 hx2
  rw [Pi.zero_apply, hx1, Pi.smul_apply, hx2, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
  by_cases hx : x ∈ U N j <;> simp [hx]

/-- Every nonnegative `u ∈ L²_+(Ω)` has nonnegative inner product with `φ_{j,N}`. -/
theorem inner_nonnegL2Cone_pixelBasisFun_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {ι : ℕ → Type*} (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) (j : ι N) {u : L2Omega Ω} (hu : u ∈ nonnegL2Cone Ω) :
    0 ≤ ⟪u, pixelBasisFun Ω U hU_meas hU_lt_top N j⟫_ℝ := by
  rw [mem_nonnegL2Cone_iff] at hu
  rw [real_inner_comm, pixelBasisFun_def, inner_smul_left, RCLike.conj_to_real,
    L2.inner_indicatorConstLp_one (hU_meas N j)
      (((Measure.restrict_apply_le Ω (U N j)).trans_lt (hU_lt_top N j)).ne) u]
  refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
  exact setIntegral_nonneg_ae (hU_meas N j) (hu.mono fun x hx _ ↦ hx)

/-- Every pixel basis function `φ_{j,N}` has unit norm in `L²(Ω)`. -/
theorem norm_pixelBasisFun_eq_one (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) (j : ι N) :
    ‖pixelBasisFun Ω U hU_meas hU_lt_top N j‖ = 1 := by
  have hsub : U N j ⊆ Ω := (hU_cover N) ▸ subset_iUnion (U N) j
  have hvol_eq : (volume.restrict Ω).real (U N j) = volume.real (U N j) := by
    rw [Measure.real_def, Measure.real_def, Measure.restrict_apply (hU_meas N j),
      Set.inter_eq_self_of_subset_left hsub]
  have hv_pos : 0 < volume.real (U N j) := ENNReal.toReal_pos (hU_pos N j).ne' (hU_lt_top N j).ne
  have hfin : (volume.restrict Ω) (U N j) ≠ ⊤ :=
    ((Measure.restrict_apply_le Ω (U N j)).trans_lt (hU_lt_top N j)).ne
  have hsq : ‖pixelBasisFun Ω U hU_meas hU_lt_top N j‖ ^ 2 = 1 := by
    rw [pixelBasisFun_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, ← real_inner_self_eq_norm_sq,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hU_meas N j) (hU_meas N j)
        (hμs := hfin) (hμt := hfin),
      Set.inter_self, hvol_eq, inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  nlinarith [norm_nonneg (pixelBasisFun Ω U hU_meas hU_lt_top N j)]

/-- Distinct pixel basis functions `φ_{j,N}` and `φ_{k,N}` are orthogonal in `L²(Ω)`. -/
theorem inner_pixelBasisFun_eq_zero (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) {j k : ι N} (hjk : j ≠ k) :
    ⟪pixelBasisFun Ω U hU_meas hU_lt_top N j, pixelBasisFun Ω U hU_meas hU_lt_top N k⟫_ℝ = 0 := by
  have hj_fin : (volume.restrict Ω) (U N j) ≠ ⊤ :=
    ((Measure.restrict_apply_le Ω (U N j)).trans_lt (hU_lt_top N j)).ne
  have hk_fin : (volume.restrict Ω) (U N k) ≠ ⊤ :=
    ((Measure.restrict_apply_le Ω (U N k)).trans_lt (hU_lt_top N k)).ne
  rw [pixelBasisFun_def, pixelBasisFun_def, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (hU_meas N j) (hU_meas N k) (hμs := hj_fin) (hμt := hk_fin),
    (hU_disj N hjk).inter_eq]
  simp

/-- Finite-dimensional piecewise-constant subspace `P_N = span {φ_{j,N}} ⊆ L²(Ω)`. -/
def approxSubspace (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) : Submodule ℝ (L2Omega Ω) :=
  Submodule.span ℝ (Set.range (pixelBasisFun Ω U hU_meas hU_lt_top N))

/-- Definitional unfolding of `approxSubspace`. -/
theorem approxSubspace_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) :
    approxSubspace Ω U hU_meas hU_lt_top N =
      Submodule.span ℝ (Set.range (pixelBasisFun Ω U hU_meas hU_lt_top N)) := rfl

/-- Finite-dimensionality of `approxSubspace ... N` when the pixel index type `ι N` is finite. -/
instance instFiniteDimensionalApproxSubspace (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {ι : ℕ → Type*} (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) [Finite (ι N)] :
    FiniteDimensional ℝ (approxSubspace Ω U hU_meas hU_lt_top N) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Orthogonal projector `P_N : L²(Ω) →L[ℝ] L²(Ω)` onto `approxSubspace ... N`. -/
def pixelProj (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) [Fintype (ι N)] :
    L2Omega Ω →L[ℝ] L2Omega Ω :=
  (approxSubspace Ω U hU_meas hU_lt_top N).starProjection

/-- Definitional unfolding of `pixelProj`. -/
theorem pixelProj_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) [Fintype (ι N)] :
    pixelProj Ω U hU_meas hU_lt_top N =
      (approxSubspace Ω U hU_meas hU_lt_top N).starProjection := rfl

/-- Explicit orthonormal expansion `P_N u = ∑ j, ⟪u, φ_{j,N}⟫ • φ_{j,N}` for disjoint finite
measurable partitions covering `Ω`. -/
theorem pixelProj_eq_sum (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) (u : L2Omega Ω) :
    pixelProj Ω U hU_meas hU_lt_top N u =
      ∑ j : ι N, ⟪u, pixelBasisFun Ω U hU_meas hU_lt_top N j⟫_ℝ •
        pixelBasisFun Ω U hU_meas hU_lt_top N j := by
  classical
  let φ := pixelBasisFun Ω U hU_meas hU_lt_top N
  let w : L2Omega Ω := ∑ j : ι N, ⟪u, φ j⟫_ℝ • φ j
  have hw_mem : w ∈ approxSubspace Ω U hU_meas hU_lt_top N :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth_basis (k : ι N) : ⟪u - w, φ k⟫_ℝ = 0 := by
    rw [inner_sub_left, sum_inner]
    have hsum : (∑ j : ι N, ⟪⟪u, φ j⟫_ℝ • φ j, φ k⟫_ℝ) = ⟪u, φ k⟫_ℝ := by
      rw [Finset.sum_eq_single k]
      · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          norm_pixelBasisFun_eq_one Ω U hU_meas hU_cover hU_pos hU_lt_top N k, one_pow, mul_one]
      · intro j _ hjk
        rw [inner_smul_left, RCLike.conj_to_real,
          inner_pixelBasisFun_eq_zero Ω U hU_meas hU_disj hU_lt_top N hjk, mul_zero]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rw [hsum, sub_self]
  have horth : ∀ z ∈ approxSubspace Ω U hU_meas hU_lt_top N, ⟪u - w, z⟫_ℝ = 0 := by
    intro z hz
    rw [approxSubspace_def] at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact horth_basis k
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  rw [pixelProj_def]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem horth

/-- `P_N` preserves the nonnegative cone `nonnegL2Cone Ω`. -/
theorem pixelProj_mem_nonnegL2Cone (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) {u : L2Omega Ω} (hu : u ∈ nonnegL2Cone Ω) :
    pixelProj Ω U hU_meas hU_lt_top N u ∈ nonnegL2Cone Ω := by
  rw [pixelProj_eq_sum Ω U hU_meas hU_disj hU_cover hU_pos hU_lt_top N u, mem_nonnegL2Cone_iff]
  let φ := pixelBasisFun Ω U hU_meas hU_lt_top N
  have hterm (j : ι N) :
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ≤ᵐ[volume.restrict Ω]
        (⟪u, φ j⟫_ℝ • φ j : L2Omega Ω) := by
    have hcoeff := inner_nonnegL2Cone_pixelBasisFun_nonneg Ω U hU_meas hU_lt_top N j hu
    have hbasis :=
      mem_nonnegL2Cone_iff.mp (mem_nonnegL2Cone_pixelBasisFun Ω U hU_meas hU_lt_top N j)
    filter_upwards [Lp.coeFn_smul ⟪u, φ j⟫_ℝ (φ j), hbasis] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hcoeff hx2
  have hall := ae_all_iff.mpr hterm
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ ⟪u, φ j⟫_ℝ • φ j), hall] with
    x hx_sum hx_terms
  rw [Pi.zero_apply, hx_sum]
  exact Finset.sum_nonneg fun j _ ↦ hx_terms j

/-- Strong convergence `P_N u → u` in `L²(Ω)` as the maximal pixel diameter `δ N` vanishes. -/
theorem pixelProj_tendsto (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N)
    (u : L2Omega Ω) :
    Tendsto (fun N ↦ pixelProj Ω U hU_meas hU_lt_top N u) atTop (𝓝 u) := by
  have hΩm : MeasurableSet Ω := hU_cover 0 ▸ MeasurableSet.iUnion (hU_meas 0)
  have hΩ_fin : volume Ω < ⊤ := by
    rw [← hU_cover 0]
    exact (measure_iUnion_fintype_le volume (U 0)).trans_lt
      (ENNReal.sum_lt_top.mpr fun j _ ↦ hU_lt_top 0 j)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : (0 : ℝ) < ε / 4 := by positivity
  have hu_ext : MemLp (Ω.indicator (u : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).mpr (Lp.memLp u)
  obtain ⟨φ, hφ_supp, hφ_err, hφ_cont, hφ_mem⟩ :=
    hu_ext.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hε4).ne'
  have hφ_res : MemLp φ 2 (volume.restrict Ω) := hφ_mem.restrict Ω
  let φL2 : L2Omega Ω := hφ_res.toLp φ
  have huφ_norm : ‖u - φL2‖ ≤ ε / 4 := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal hε4.le ?_
    have hcoe : (↑(u - φL2) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ u x - φ x :=
      (Lp.coeFn_sub u φL2).trans (Filter.EventuallyEq.rfl.sub hφ_res.coeFn_toLp)
    rw [eLpNorm_congr_ae hcoe, ← eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet]
    have heq : (Ω.indicator fun x ↦ u x - φ x) =
        Ω.indicator (Ω.indicator (u : EuclideanSpace ℝ (Fin 2) → ℝ) - φ) := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    rw [heq]
    exact (eLpNorm_indicator_le _ hΩm.nullMeasurableSet).trans hφ_err
  let CΩ : ℝ := Real.sqrt (volume.real Ω) + 1
  have hCΩ : 0 < CΩ := by positivity
  have hη_pos_target : 0 < (ε / 4) / CΩ := div_pos hε4 hCΩ
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuous_iff.mp
    (hφ_supp.uniformContinuous_of_continuous hφ_cont) ((ε / 4) / CΩ) hη_pos_target
  obtain ⟨δ, hδ_lim, hδ_diam⟩ := hU_diam
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hδ_lim.eventually (gt_mem_nhds hη_pos))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hδN : δ N < η := hN₀ N hN
  have hne (j : ι N) : (U N j).Nonempty := nonempty_of_measure_ne_zero (hU_pos N j).ne'
  choose xpt hxpt using hne
  let wN : L2Omega Ω :=
    ∑ j : ι N, (φ (xpt j) * Real.sqrt (volume.real (U N j))) •
      pixelBasisFun Ω U hU_meas hU_lt_top N j
  have hwN_mem : wN ∈ approxSubspace Ω U hU_meas hU_lt_top N :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hproj_le : ‖φL2 - pixelProj Ω U hU_meas hU_lt_top N φL2‖ ≤ ‖φL2 - wN‖ := by
    let K := approxSubspace Ω U hU_meas hU_lt_top N
    have hpyth := K.norm_sq_eq_add_norm_sq_starProjection (φL2 - wN)
    have horth : Kᗮ.starProjection (φL2 - wN) = φL2 - K.starProjection φL2 := by
      rw [K.starProjection_orthogonal_val, map_sub, K.starProjection_eq_self_iff.mpr hwN_mem,
        sub_sub_sub_cancel_right]
    rw [horth] at hpyth
    have hsq : ‖φL2 - pixelProj Ω U hU_meas hU_lt_top N φL2‖ ^ 2 ≤ ‖φL2 - wN‖ ^ 2 := by
      rw [pixelProj_def]
      linarith [sq_nonneg ‖K.starProjection (φL2 - wN)‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hwN_err : ‖φL2 - wN‖ ≤ ε / 4 := by
    have hterm_ae (j : ι N) :
        ((φ (xpt j) * Real.sqrt (volume.real (U N j))) •
          pixelBasisFun Ω U hU_meas hU_lt_top N j : L2Omega Ω) =ᵐ[volume.restrict Ω]
        (U N j).indicator (fun _ ↦ φ (xpt j)) := by
      have hv_pos : 0 < volume.real (U N j) :=
        ENNReal.toReal_pos (hU_pos N j).ne' (hU_lt_top N j).ne
      have hsqrt_ne : Real.sqrt (volume.real (U N j)) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
      let ind1 : L2Omega Ω := indicatorConstLp 2 (hU_meas N j)
        (((Measure.restrict_apply_le Ω (U N j)).trans_lt (hU_lt_top N j)).ne) (1 : ℝ)
      have hsmul : (φ (xpt j) * Real.sqrt (volume.real (U N j))) •
          pixelBasisFun Ω U hU_meas hU_lt_top N j = φ (xpt j) • ind1 := by
        rw [pixelBasisFun_def]
        change _ • (_ • ind1) = _
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hsqrt_ne, mul_one]
      rw [hsmul]
      have hind_coe : (ind1 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω]
          (U N j).indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
      filter_upwards [Lp.coeFn_smul (φ (xpt j)) ind1, hind_coe] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2]
      by_cases hxj : x ∈ U N j <;> simp [hxj]
    have hwN_ae : (wN : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ ∑ j : ι N, (U N j).indicator (fun _ ↦ φ (xpt j)) x := by
      refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
      have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ j : ι N,
          ((φ (xpt j) * Real.sqrt (volume.real (U N j))) •
            pixelBasisFun Ω U hU_meas hU_lt_top N j : L2Omega Ω) x =
          (U N j).indicator (fun _ ↦ φ (xpt j)) x :=
        ae_all_iff.mpr hterm_ae
      filter_upwards [hall] with x hx
      exact Finset.sum_congr rfl fun j _ ↦ hx j
    have hdiff_ae : ∀ᵐ x ∂(volume.restrict Ω), ‖(φL2 - wN) x‖ ≤ (ε / 4) / CΩ := by
      filter_upwards [Lp.coeFn_sub φL2 wN, hφ_res.coeFn_toLp, hwN_ae, ae_restrict_mem hΩm]
        with x hx_sub hx_φ hx_w hxΩ
      rw [hx_sub, Pi.sub_apply, hx_φ, hx_w]
      have hx_union : x ∈ ⋃ j, U N j := (hU_cover N).symm ▸ hxΩ
      obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hx_union
      have hsum_eq : (∑ j : ι N, (U N j).indicator (fun _ ↦ φ (xpt j)) x) = φ (xpt j₀) := by
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem hj₀ _
        · intro j _ hne_j
          exact Set.indicator_of_notMem
            (Set.disjoint_left.mp (hU_disj N hne_j.symm) hj₀) _
        · intro hj₀_abs; exact False.elim (hj₀_abs (Finset.mem_univ j₀))
      rw [hsum_eq, ← dist_eq_norm]
      exact (hη_uc (lt_of_le_of_lt (hδ_diam N j₀ x hj₀ (xpt j₀) (hxpt j₀)) hδN)).le
    have heLp : eLpNorm (φL2 - wN) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal (((ε / 4) / CΩ) * Real.sqrt (volume.real Ω)) := by
      calc eLpNorm (φL2 - wN) 2 (volume.restrict Ω)
          ≤ eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (ε / 4) / CΩ) 2 (volume.restrict Ω) :=
            eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hdiff_ae
        _ ≤ ‖(ε / 4) / CΩ‖ₑ * (volume.restrict Ω) Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) := by
            simpa only [Set.indicator_univ] using
              eLpNorm_indicator_const_le ((ε / 4) / CΩ) (2 : ℝ≥0∞)
                (MeasurableSet.univ.nullMeasurableSet)
        _ = ENNReal.ofReal (((ε / 4) / CΩ) * Real.sqrt (volume.real Ω)) := by
            rw [Measure.restrict_apply_univ, Real.eNorm_eq_ofReal hη_pos_target.le,
              ENNReal.toReal_ofNat, one_div]
            have hvol_eq : (volume Ω) ^ (2 : ℝ)⁻¹ = ENNReal.ofReal (Real.sqrt (volume.real Ω)) := by
              rw [← ENNReal.ofReal_toReal hΩ_fin.ne,
                ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
                Real.sqrt_eq_rpow, one_div, Measure.real_def]
            rw [hvol_eq, ← ENNReal.ofReal_mul hη_pos_target.le]
    rw [Lp.norm_def]
    have h1 : (eLpNorm (φL2 - wN) 2 (volume.restrict Ω)).toReal ≤
        ((ε / 4) / CΩ) * Real.sqrt (volume.real Ω) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) heLp
    have h2 : ((ε / 4) / CΩ) * Real.sqrt (volume.real Ω) ≤ ε / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hCΩ]
      have : Real.sqrt (volume.real Ω) ≤ CΩ := by dsimp [CΩ]; linarith
      nlinarith
    exact h1.trans h2
  rw [dist_eq_norm]
  have hsplit : pixelProj Ω U hU_meas hU_lt_top N u - u =
      pixelProj Ω U hU_meas hU_lt_top N (u - φL2) -
        (φL2 - pixelProj Ω U hU_meas hU_lt_top N φL2) - (u - φL2) := by
    rw [map_sub]; abel
  have hP_lip : ‖pixelProj Ω U hU_meas hU_lt_top N (u - φL2)‖ ≤ ‖u - φL2‖ := by
    rw [pixelProj_def]
    exact (approxSubspace Ω U hU_meas hU_lt_top N).norm_starProjection_apply_le (u - φL2)
  calc ‖pixelProj Ω U hU_meas hU_lt_top N u - u‖
      = ‖pixelProj Ω U hU_meas hU_lt_top N (u - φL2) -
          (φL2 - pixelProj Ω U hU_meas hU_lt_top N φL2) - (u - φL2)‖ := by rw [hsplit]
    _ ≤ ‖pixelProj Ω U hU_meas hU_lt_top N (u - φL2) -
          (φL2 - pixelProj Ω U hU_meas hU_lt_top N φL2)‖ + ‖u - φL2‖ := norm_sub_le _ _
    _ ≤ ‖pixelProj Ω U hU_meas hU_lt_top N (u - φL2)‖ +
          ‖φL2 - pixelProj Ω U hU_meas hU_lt_top N φL2‖ + ‖u - φL2‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ε / 4 + ε / 4 + ε / 4 := by
        linarith [hP_lip, hproj_le, hwN_err, huφ_norm]
    _ < ε := by linarith

/-- Product orthogonal projector `P_N g = (P_N g₀, P_N g₁)` on `DualEnergySpace Ω`. -/
def dualPixelProj (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) [Fintype (ι N)] :
    DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω :=
  let P := pixelProj Ω U hU_meas hU_lt_top N
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ L2Omega Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      P.comp (PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) i))

/-- Definitional unfolding of `dualPixelProj`. -/
theorem dualPixelProj_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) [Fintype (ι N)] :
    dualPixelProj Ω U hU_meas hU_lt_top N =
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 2 ↦ L2Omega Ω)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          (pixelProj Ω U hU_meas hU_lt_top N).comp
            (PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) i)) := rfl

/-- Component evaluation of `dualPixelProj`. -/
@[simp, grind =]
theorem dualPixelProj_apply (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) [Fintype (ι N)]
    (g : DualEnergySpace Ω) (i : Fin 2) :
    dualPixelProj Ω U hU_meas hU_lt_top N g i = pixelProj Ω U hU_meas hU_lt_top N (g i) := rfl

/-- Product subspace `P_N² = {g ∈ DualEnergySpace Ω | g 0 ∈ P_N ∧ g 1 ∈ P_N}`. -/
def dualApproxSubspace (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) :
    Submodule ℝ (DualEnergySpace Ω) where
  carrier := {g | g 0 ∈ approxSubspace Ω U hU_meas hU_lt_top N ∧
    g 1 ∈ approxSubspace Ω U hU_meas hU_lt_top N}
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  smul_mem' c _ hx := ⟨Submodule.smul_mem _ c hx.1, Submodule.smul_mem _ c hx.2⟩

/-- Definitional carrier unfolding of `dualApproxSubspace`. -/
theorem dualApproxSubspace_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) :
    (dualApproxSubspace Ω U hU_meas hU_lt_top N : Set (DualEnergySpace Ω)) =
      {g | g 0 ∈ approxSubspace Ω U hU_meas hU_lt_top N ∧
        g 1 ∈ approxSubspace Ω U hU_meas hU_lt_top N} := rfl

/-- Membership characterization of `dualApproxSubspace`. -/
@[simp, grind =]
theorem mem_dualApproxSubspace_iff (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) (g : DualEnergySpace Ω) :
    g ∈ dualApproxSubspace Ω U hU_meas hU_lt_top N ↔
      g 0 ∈ approxSubspace Ω U hU_meas hU_lt_top N ∧
        g 1 ∈ approxSubspace Ω U hU_meas hU_lt_top N := Iff.rfl

/-- `dualApproxSubspace` is norm-closed in `DualEnergySpace Ω` since each factor is
finite-dimensional. -/
theorem isClosed_dualApproxSubspace (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) [Finite (ι N)] :
    IsClosed (dualApproxSubspace Ω U hU_meas hU_lt_top N : Set (DualEnergySpace Ω)) :=
  ((approxSubspace Ω U hU_meas hU_lt_top N).isClosed_of_finiteDimensional.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ L2Omega Ω) 0)).inter
    ((approxSubspace Ω U hU_meas hU_lt_top N).isClosed_of_finiteDimensional.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ L2Omega Ω) 1))

/-- Idempotence `P_N (P_N g) = P_N g` on `DualEnergySpace Ω`. -/
theorem dualPixelProj_idem (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) (g : DualEnergySpace Ω) :
    dualPixelProj Ω U hU_meas hU_lt_top N (dualPixelProj Ω U hU_meas hU_lt_top N g) =
      dualPixelProj Ω U hU_meas hU_lt_top N g := by
  refine PiLp.ext fun i ↦ ?_
  rw [dualPixelProj_apply, dualPixelProj_apply, pixelProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr
    ((approxSubspace Ω U hU_meas hU_lt_top N).starProjection_apply_mem _)

/-- `dualPixelProj` maps `DualEnergySpace Ω` into `dualApproxSubspace`. -/
theorem dualPixelProj_mem_subspace (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) (g : DualEnergySpace Ω) :
    dualPixelProj Ω U hU_meas hU_lt_top N g ∈ dualApproxSubspace Ω U hU_meas hU_lt_top N := by
  rw [mem_dualApproxSubspace_iff, dualPixelProj_apply, dualPixelProj_apply, pixelProj_def]
  exact ⟨Submodule.starProjection_apply_mem _ _, Submodule.starProjection_apply_mem _ _⟩

/-- Characterization `P_N g = g ↔ g ∈ P_N²`. -/
theorem dualPixelProj_eq_self_iff (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) (g : DualEnergySpace Ω) :
    dualPixelProj Ω U hU_meas hU_lt_top N g = g ↔
      g ∈ dualApproxSubspace Ω U hU_meas hU_lt_top N := by
  rw [mem_dualApproxSubspace_iff, PiLp.ext_iff]
  simp_rw [dualPixelProj_apply, pixelProj_def, Submodule.starProjection_eq_self_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Self-adjointness of `dualPixelProj`: `⟪P_N g, h⟫ = ⟪g, P_N h⟫`. -/
theorem inner_dualPixelProj_eq (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) (g h : DualEnergySpace Ω) :
    ⟪dualPixelProj Ω U hU_meas hU_lt_top N g, h⟫_ℝ =
      ⟪g, dualPixelProj Ω U hU_meas hU_lt_top N h⟫_ℝ := by
  rw [inner_dualEnergySpace, inner_dualEnergySpace]
  simp_rw [dualPixelProj_apply, pixelProj_def, Submodule.inner_starProjection_left_eq_right]

/-- `dualPixelProj` preserves the nonnegative cone `nonnegL2PairCone Ω`. -/
theorem dualPixelProj_mem_nonnegL2PairCone (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) {g : DualEnergySpace Ω} (hg : g ∈ nonnegL2PairCone Ω) :
    dualPixelProj Ω U hU_meas hU_lt_top N g ∈ nonnegL2PairCone Ω :=
  ⟨pixelProj_mem_nonnegL2Cone Ω U hU_meas hU_disj hU_cover hU_pos hU_lt_top N hg.1,
    pixelProj_mem_nonnegL2Cone Ω U hU_meas hU_disj hU_cover hU_pos hU_lt_top N hg.2⟩

/-- Strong convergence `P_N g → g` in `DualEnergySpace Ω` as pixel diameters vanish. -/
theorem dualPixelProj_tendsto (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N)
    (g : DualEnergySpace Ω) :
    Tendsto (fun N ↦ dualPixelProj Ω U hU_meas hU_lt_top N g) atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun N ↦ ‖dualPixelProj Ω U hU_meas hU_lt_top N g - g‖ ^ 2) atTop (𝓝 0) := by
    have hcomp (i : Fin 2) :
        Tendsto (fun N ↦ ‖pixelProj Ω U hU_meas hU_lt_top N (g i) - g i‖ ^ 2) atTop (𝓝 0) := by
      have hi := tendsto_iff_norm_sub_tendsto_zero.mp
        (pixelProj_tendsto Ω U hU_meas hU_disj hU_cover hU_pos hU_lt_top hU_diam (g i))
      simpa only [Function.comp_def, zero_pow two_ne_zero] using
        ((continuous_pow 2).tendsto 0).comp hi
    have hsum_eq (N : ℕ) :
        ‖dualPixelProj Ω U hU_meas hU_lt_top N g - g‖ ^ 2 =
          ‖pixelProj Ω U hU_meas hU_lt_top N (g 0) - g 0‖ ^ 2 +
            ‖pixelProj Ω U hU_meas hU_lt_top N (g 1) - g 1‖ ^ 2 := by
      rw [norm_sq_dualEnergySpace]; rfl
    simp_rw [hsum_eq]
    simpa using (hcomp 0).add (hcomp 1)
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Pythagorean decomposition `‖g‖² = ‖P_N g‖² + ‖g - P_N g‖²` on `DualEnergySpace Ω`. -/
theorem dualPixelProj_sub_orthogonal (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) (g : DualEnergySpace Ω) :
    ‖g‖ ^ 2 =
      ‖dualPixelProj Ω U hU_meas hU_lt_top N g‖ ^ 2 +
        ‖g - dualPixelProj Ω U hU_meas hU_lt_top N g‖ ^ 2 := by
  have hcomp (i : Fin 2) :
      ‖g i‖ ^ 2 = ‖pixelProj Ω U hU_meas hU_lt_top N (g i)‖ ^ 2 +
        ‖g i - pixelProj Ω U hU_meas hU_lt_top N (g i)‖ ^ 2 := by
    let K := approxSubspace Ω U hU_meas hU_lt_top N
    rw [pixelProj_def, K.norm_sq_eq_add_norm_sq_starProjection (g i),
      K.starProjection_orthogonal_val]
  rw [norm_sq_dualEnergySpace, norm_sq_dualEnergySpace, norm_sq_dualEnergySpace]
  have h0 := hcomp 0
  have h1 := hcomp 1
  simp only [dualPixelProj_apply, PiLp.sub_apply]
  linarith

/-- Contractivity `‖P_N g‖ ≤ ‖g‖` on `DualEnergySpace Ω`. -/
theorem norm_dualPixelProj_le_norm (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ι : ℕ → Type*}
    [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) (g : DualEnergySpace Ω) :
    ‖dualPixelProj Ω U hU_meas hU_lt_top N g‖ ≤ ‖g‖ := by
  have hpy := dualPixelProj_sub_orthogonal Ω U hU_meas hU_lt_top N g
  have hsq : ‖dualPixelProj Ω U hU_meas hU_lt_top N g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    linarith [sq_nonneg ‖g - dualPixelProj Ω U hU_meas hU_lt_top N g‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end PixelDiscretization

end

end Papers.arxiv_2107_03535
