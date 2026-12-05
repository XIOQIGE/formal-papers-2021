module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachScale
public import Papers.arxiv_2107_11875.GlobalExistence
public import Papers.arxiv_2107_11875.SpinInteractions
public import Papers.arxiv_2107_11875.SpinSpaces

/-!
# Global Existence, Uniqueness, and Coordinate Dynamics for Quenched Spin Systems

This file imports `SpinSpaces`, `SpinInteractions`, and `GlobalExistence` and formalizes the
main spin-system existence, uniqueness, path-continuity, and coordinate-equation results from
Section 7.1 (`main.tex:956-988`) of `arXiv:2107.11875`:
- **Componentwise coordinate equation (`\ref{system}`, `main.tex:821-834`)**:
  `spin_coordinate_sde_integral_equation`, projecting the scale-valued Picard fixed-point equation
  onto each particle site `x : γ` via `spinCoordCLM`.
- **Global existence, uniqueness, and continuity (`Theorem \ref{theor-particles}`,
  `main.tex:977-987`)**: `spin_global_existence_uniqueness` and `spin_coordinate_continuous`,
  applying `global_existence_uniqueness` together with Lemma `\ref{lemma-gl}`
  (`spinDriftOp_hasGeneralizedLipschitzConst`, `spinDiffusionOp_hasGeneralizedLipschitzConst`) to
  system `(\ref{system})`–`(\ref{system-coef})`.

## Main declarations

- `Papers.«arxiv-2107.11875».spin_coordinate_sde_integral_equation`.
- `Papers.«arxiv-2107.11875».spin_global_existence_uniqueness`.
- `Papers.«arxiv-2107.11875».spin_coordinate_continuous`.

## Source correspondence

- System `(\ref{system})`–`(\ref{system-coef})` (`main.tex:821-834, 965-975`):
  `spin_coordinate_sde_integral_equation`.
- Theorem `\ref{theor-particles}` (`main.tex:977-987`):
  `spin_global_existence_uniqueness`, `spin_coordinate_continuous`.

## Formalization notes

- Theorem `\ref{theor-particles}` invokes Lemma `\ref{lemma-gl}` (`\overline{φ} ∈ GL_q(X)`,
  `\widehat{Ψ} ∈ GL_q(X, H)`), which requires uniform bounds on the zero-spin interaction values
  `\sup_{x, y ∈ γ} |φ_{xy}(0, 0)| < ∞` and `\sup_{x, y ∈ γ} |Ψ_{xy}(0, 0)| < ∞` omitted from
  Definition `\ref{def-admiss}` (see `SpinInteractions.spin_lemma_gl_counterexample`). These
  bounds are supplied explicitly as `hφ0` and `hΨ0` in `spin_coordinate_sde_integral_equation` and
  `spin_global_existence_uniqueness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11875

section SpinDynamicsExistence

/-- Componentwise coordinate equation: projecting the scale-valued integral equation
`picardMap ... u_α t ω = u t ω` onto each particle site `x : γ` via `spinCoordCLM` yields the
scalar integral equation for `(u t ω : γ → ℝ) x` driven by the local drift
`∑ y ∈ neighborFinset hγ r x.1, φ x y ...` and the `x`-th cylindrical Wiener component. -/
theorem spin_coordinate_sde_integral_equation
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ)
    {r q a_γ C_φ C_Ψ a b : ℝ}
    {φ Ψ : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hsys : IsAdmissibleSpinSystem γ r C_φ C_Ψ φ Ψ)
    (hφ0 : ∃ C₀ ≥ 0, ∀ x y : γ, |φ x y 0 0| ≤ C₀)
    (hΨ0 : ∃ C₀ ≥ 0, ∀ x y : γ, |Ψ x y 0 0| ≤ C₀)
    (ha0 : 0 < a) {α₀ α : Set.Icc a b} (hα₀α : α₀ < α) (hαb : (α : ℝ) < b)
    (σ₀ : SpinSpace γ α₀.1)
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : γ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P) (T : ℝ≥0)
    {u : ℝ≥0 → Ω → SpinSpace γ (spinTopIdx hα₀α hαb).1}
    {u_α : ℝ≥0 → Ω → SpinSpace γ α.1}
    (hu_α : IsInProcessSpace ℱ P T 2 (SpinSpace γ α.1) u_α)
    (hfix : ∀ t ≤ T, ∀ᵐ ω ∂P,
      picardMap (X := spinHilbertScale γ a b) ℱ P W (@spinNoiseHilbertBasis d γ hγ.countable) T
        (f := fun {_ _} h u ↦ spinDriftOp hγ hdens hsys.drift_adm ha0 hφ0 h u)
        (B := fun {_ _} h u ↦ spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0 h u)
        σ₀ (Subtype.mk_le_mk.mpr (le_trans (Subtype.mk_le_mk.mpr hα₀α.le) hαb.le))
        (Subtype.mk_lt_mk.mpr hαb : α < spinTopIdx hα₀α hαb)
        u_α t ω = u t ω)
    (x : γ) {t : ℝ≥0} (ht : t ≤ T) :
    IsCylindricalHSWienerIntegral ℱ P W (@spinNoiseHilbertBasis d γ hγ.countable) T
      (fun s ω ↦ (@spinCoordCLM d γ hγ.countable (spinTopIdx hα₀α hαb).1 x).comp
        ((spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0
          (Subtype.mk_lt_mk.mpr hαb : α < spinTopIdx hα₀α hαb)
          (u_α s ω)).toContinuousLinearMap))
      (fun s ω ↦ @spinCoordCLM d γ hγ.countable (spinTopIdx hα₀α hαb).1 x
        (picardWienerIntegral (X := spinHilbertScale γ a b) ℱ P W
          (@spinNoiseHilbertBasis d γ hγ.countable) T
          (fun {_ _} h u ↦ spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0 h u)
          (Subtype.mk_lt_mk.mpr hαb : α < spinTopIdx hα₀α hαb) u_α s ω)) ∧
    ∀ᵐ ω ∂P,
      (u t ω : γ → ℝ) x =
        (σ₀ : γ → ℝ) x +
          (∫ s in Set.Icc (0 : ℝ) t,
            ∑ y ∈ neighborFinset hγ r x.1,
              φ x y ((u_α s.toNNReal ω : γ → ℝ) x) ((u_α s.toNNReal ω : γ → ℝ) y)) +
          @spinCoordCLM d γ hγ.countable (spinTopIdx hα₀α hαb).1 x
            (picardWienerIntegral (X := spinHilbertScale γ a b) ℱ P W
              (@spinNoiseHilbertBasis d γ hγ.countable) T
              (fun {_ _} h u ↦ spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0 h u)
              (Subtype.mk_lt_mk.mpr hαb : α < spinTopIdx hα₀α hαb) u_α t ω) := by
  let _ : Countable γ := hγ.countable
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let _ : TopologicalSpace.SeparableSpace (SpinNoiseSpace γ) := spinNoiseSpace_separable γ
  let _ (α' : Set.Icc a b) : TopologicalSpace.SeparableSpace ((spinHilbertScale γ a b).space α') :=
    spinSpace_separable γ α'.1
  let f : ∀ {α' β' : Set.Icc a b}, α' < β' →
      (spinHilbertScale γ a b).space α' → (spinHilbertScale γ a b).space β' :=
    fun h u ↦ spinDriftOp hγ hdens hsys.drift_adm ha0 hφ0 h u
  have hα₀b_le : α₀ ≤ spinTopIdx hα₀α hαb :=
    Subtype.mk_le_mk.mpr (le_trans (Subtype.mk_le_mk.mpr hα₀α.le) hαb.le)
  have hαTop : α < spinTopIdx hα₀α hαb := Subtype.mk_lt_mk.mpr hαb
  have hwiener := (isCylindricalHSWienerIntegral_picardWienerIntegral
    (X := spinHilbertScale γ a b) hW (spinNoiseHilbertBasis γ) T le_rfl
    (spinDiffusionOp_hasGeneralizedLipschitzConst hγ hdens hsys.diffusion_adm ha0 hΨ0)
    hαTop hu_α).comp_left hW (spinCoordCLM γ (spinTopIdx hα₀α hαb).1 x)
  refine ⟨hwiener, ?_⟩
  have hdrift_int_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ f hαTop (u_α s.toNNReal ω)) (Set.Icc 0 t) := by
    have hf_gl := spinDriftOp_hasGeneralizedLipschitzConst (b := b) hγ hdens hsys.drift_adm ha0 hφ0
    have hprog := (isInProcessSpace_def _ _ _ _ _).mp hu_α |>.1
    have hf_cont : Continuous (fun w : SpinSpace γ α.1 ↦ f hαTop w) :=
      hf_gl.continuous hαTop
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    filter_upwards [(process_rpow_integrable_Icc ht (by norm_num : (1 : ℝ) ≤ 2) hu_α).1] with ω hω
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ f hαTop (u_α s.toNNReal ω))
        (volume.restrict (Set.Icc (0 : ℝ) t)) :=
      (((hprog.comp_continuous hf_cont).stronglyMeasurable_indicator_Icc).comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hsub le_rfl)
        |>.congr ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          dsimp only [Function.comp_apply, id_eq]; exact Set.indicator_of_mem (hsub hs) _)
    let C_lip : ℝ :=
      spinDriftLipConst b r C_φ q a_γ / ((spinTopIdx hα₀α hαb : ℝ) - (α : ℝ)) ^ (1 / q)
    have hClip_nn : 0 ≤ C_lip := by
      have := hf_gl.L_pos
      have : 0 < (spinTopIdx hα₀α hαb : ℝ) - (α : ℝ) := sub_pos.mpr hαTop
      positivity
    refine ((integrableOn_const (C := ‖f hαTop 0‖ + C_lip)
      (hs := measure_Icc_lt_top.ne)).add (hω.const_mul C_lip)).mono' hsm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    have hnorm : ‖f hαTop (u_α s.toNNReal ω)‖ ≤ ‖f hαTop 0‖ + C_lip * ‖u_α s.toNNReal ω‖ :=
      hf_gl.norm_apply_le hαTop (u_α s.toNNReal ω)
    have hx_sq : ‖u_α s.toNNReal ω‖ ≤ 1 + ‖u_α s.toNNReal ω‖ ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith [sq_nonneg (‖u_α s.toNNReal ω‖ - 1)]
    calc ‖f hαTop (u_α s.toNNReal ω)‖
        ≤ ‖f hαTop 0‖ + C_lip * ‖u_α s.toNNReal ω‖ := hnorm
      _ ≤ ‖f hαTop 0‖ + C_lip * (1 + ‖u_α s.toNNReal ω‖ ^ (2 : ℝ)) := by gcongr
      _ = (‖f hαTop 0‖ + C_lip) + C_lip * ‖u_α s.toNNReal ω‖ ^ (2 : ℝ) := by ring
  filter_upwards [hfix t ht, hdrift_int_ae] with ω hω_fix hω_int
  have hpm := picardMap_def (X := spinHilbertScale γ a b) ℱ P W (spinNoiseHilbertBasis γ) T
    f (fun {_ _} h u ↦ spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0 h u)
    σ₀ (Subtype.mk_le_mk.mpr (le_trans (Subtype.mk_le_mk.mpr hα₀α.le) hαb.le))
    (Subtype.mk_lt_mk.mpr hαb : α < spinTopIdx hα₀α hαb) u_α t ω
  have hpm' : u t ω =
      (spinHilbertScale γ a b).embed hα₀b_le σ₀ +
        driftIntegral (X := spinHilbertScale γ a b) f hαTop u_α t ω +
        picardWienerIntegral (X := spinHilbertScale γ a b) ℱ P W (spinNoiseHilbertBasis γ) T
          (fun {_ _} h u ↦ spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0 h u)
          hαTop u_α t ω :=
    hω_fix.symm.trans hpm
  let coord : SpinSpace γ (spinTopIdx hα₀α hαb).1 →L[ℝ] ℝ :=
    spinCoordCLM γ (spinTopIdx hα₀α hαb).1 x
  let term₁ : SpinSpace γ (spinTopIdx hα₀α hαb).1 :=
    (spinHilbertScale γ a b).embed hα₀b_le σ₀
  let term₂ : SpinSpace γ (spinTopIdx hα₀α hαb).1 :=
    driftIntegral (X := spinHilbertScale γ a b) f hαTop u_α t ω
  let term₃ : SpinSpace γ (spinTopIdx hα₀α hαb).1 :=
    picardWienerIntegral (X := spinHilbertScale γ a b) ℱ P W (spinNoiseHilbertBasis γ) T
      (fun {_ _} h u ↦ spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0 h u)
      hαTop u_α t ω
  have hpm'' : u t ω = term₁ + term₂ + term₃ := hpm'
  have hcoord : (u t ω : γ → ℝ) x = coord term₁ + coord term₂ + coord term₃ := by
    calc (u t ω : γ → ℝ) x
        = coord (u t ω) := (spinCoordCLM_apply γ (spinTopIdx hα₀α hαb).1 x (u t ω)).symm
      _ = coord (term₁ + term₂ + term₃) := congrArg coord hpm''
      _ = coord (term₁ + term₂) + coord term₃ := map_add coord _ _
      _ = coord term₁ + coord term₂ + coord term₃ := by rw [map_add coord term₁ term₂]
  have hemb : coord term₁ = (σ₀ : γ → ℝ) x := by
    change spinCoordCLM γ (spinTopIdx hα₀α hαb).1 x
        (spinLpEmbed γ (Subtype.coe_le_coe.mpr hα₀b_le) σ₀) = (σ₀ : γ → ℝ) x
    rw [spinCoordCLM_apply, spinHilbertScale_embed_apply γ hα₀b_le σ₀ x]
  have hcomm : coord term₂ =
      ∫ s in Set.Icc (0 : ℝ) t,
        ∑ y ∈ neighborFinset hγ r x.1,
          φ x y ((u_α s.toNNReal ω : γ → ℝ) x) ((u_α s.toNNReal ω : γ → ℝ) y) := by
    let g : ℝ → SpinSpace γ (spinTopIdx hα₀α hαb).1 :=
      fun s ↦ spinDriftOp hγ hdens hsys.drift_adm ha0 hφ0 hαTop (u_α s.toNNReal ω)
    have hd : term₂ = ∫ s in Set.Icc (0 : ℝ) t, g s :=
      driftIntegral_def (X := spinHilbertScale γ a b) f hαTop u_α t ω
    have hω_int' : IntegrableOn g (Set.Icc 0 t) := hω_int
    have hcomm0 : coord term₂ = ∫ s in Set.Icc (0 : ℝ) t, coord (g s) :=
      (congrArg coord hd).trans (coord.integral_comp_comm hω_int').symm
    rw [hcomm0]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    dsimp only [g, coord]
    rw [spinCoordCLM_apply, spinDriftOp_apply, spinDriftRaw_def]
  rw [hcoord, hemb, hcomm]

/-- Global existence, uniqueness, $L^p$-regularity, and coordinate dynamics for quenched spin
systems: under `HasPolynomialDensityBound` and `IsAdmissibleSpinSystem` together with the uniform
zero-spin interaction bounds `hφ0` and `hΨ0`, for any initial datum `σ₀ ∈ S_{α₀}^γ`
(`0 < a ≤ α₀ < b`) and horizon `T : ℝ≥0`, there exists a `StronglyAdapted ℱ` process `u` at
`βTop = ⟨b, _⟩` such that:
1. `u ∈ Z_{βTop, T}^2` solves the scale-valued and sitewise coordinate integral equations, embeds
   compatible `u_α`, and is unique among scale-compatible families in `Z_{β, T}^2`;
2. `u ∈ Z_{βTop, T}^p` for every `p ∈ [2, q)` and embeds consistent `Z_{β, T}^p` solutions for
   every `α₀ < β ≤ βTop`;
3. `u` has continuous sample paths everywhere (`∀ ω, Continuous (fun t ↦ u t ω)`). -/
theorem spin_global_existence_uniqueness
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ)
    {r q a_γ C_φ C_Ψ a b : ℝ}
    {φ Ψ : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hsys : IsAdmissibleSpinSystem γ r C_φ C_Ψ φ Ψ)
    (hφ0 : ∃ C₀ ≥ 0, ∀ x y : γ, |φ x y 0 0| ≤ C₀)
    (hΨ0 : ∃ C₀ ≥ 0, ∀ x y : γ, |Ψ x y 0 0| ≤ C₀)
    (ha0 : 0 < a) {α₀ : Set.Icc a b} (hα₀b : (α₀ : ℝ) < b)
    (σ₀ : SpinSpace γ α₀.1)
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : γ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P) (T : ℝ≥0) :
    let βTop : Set.Icc a b := ⟨b, le_trans α₀.2.1 hα₀b.le, le_rfl⟩
    ∃ u : ℝ≥0 → Ω → SpinSpace γ βTop.1, StronglyAdapted ℱ u ∧
      IsInProcessSpace ℱ P T 2 (SpinSpace γ βTop.1) u ∧
      (∀ {α : Set.Icc a b} (hα₀α : α₀ < α) (hαb : (α : ℝ) < b),
        ∃ u_α : ℝ≥0 → Ω → SpinSpace γ α.1,
          IsInProcessSpace ℱ P T 2 (SpinSpace γ α.1) u_α ∧
          (∀ t ≤ T, ∀ᵐ ω ∂P, spinLpEmbed γ hαb.le (u_α t ω) = u t ω) ∧
          (∀ t ≤ T, ∀ᵐ ω ∂P,
            picardMap (X := spinHilbertScale γ a b) ℱ P W
              (@spinNoiseHilbertBasis d γ hγ.countable) T
              (f := fun {_ _} h v ↦ spinDriftOp hγ hdens hsys.drift_adm ha0 hφ0 h v)
              (B := fun {_ _} h v ↦ spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0 h v)
              σ₀ (Subtype.mk_le_mk.mpr (le_trans (Subtype.mk_le_mk.mpr hα₀α.le) hαb.le))
              (Subtype.mk_lt_mk.mpr hαb : α < spinTopIdx hα₀α hαb) u_α t ω = u t ω) ∧
          (∀ (x : γ) {t : ℝ≥0}, t ≤ T →
            IsCylindricalHSWienerIntegral ℱ P W (@spinNoiseHilbertBasis d γ hγ.countable) T
              (fun s ω ↦ (@spinCoordCLM d γ hγ.countable (spinTopIdx hα₀α hαb).1 x).comp
                ((spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0
                  (Subtype.mk_lt_mk.mpr hαb : α < spinTopIdx hα₀α hαb)
                  (u_α s ω)).toContinuousLinearMap))
              (fun s ω ↦ @spinCoordCLM d γ hγ.countable (spinTopIdx hα₀α hαb).1 x
                (picardWienerIntegral (X := spinHilbertScale γ a b) ℱ P W
                  (@spinNoiseHilbertBasis d γ hγ.countable) T
                  (fun {_ _} h v ↦ spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0 h v)
                  (Subtype.mk_lt_mk.mpr hαb : α < spinTopIdx hα₀α hαb) u_α s ω)) ∧
            ∀ᵐ ω ∂P,
              (u t ω : γ → ℝ) x =
                (σ₀ : γ → ℝ) x +
                  (∫ s in Set.Icc (0 : ℝ) t,
                    ∑ y ∈ neighborFinset hγ r x.1,
                      φ x y ((u_α s.toNNReal ω : γ → ℝ) x) ((u_α s.toNNReal ω : γ → ℝ) y)) +
                  @spinCoordCLM d γ hγ.countable (spinTopIdx hα₀α hαb).1 x
                    (picardWienerIntegral (X := spinHilbertScale γ a b) ℱ P W
                      (@spinNoiseHilbertBasis d γ hγ.countable) T
                      (fun {_ _} h v ↦ spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0 h v)
                      (Subtype.mk_lt_mk.mpr hαb : α < spinTopIdx hα₀α hαb) u_α t ω))) ∧
      (∀ {η : ∀ β : Set.Icc a b, α₀ < β → ℝ≥0 → Ω → SpinSpace γ β.1},
        (∀ β (hβ : α₀ < β), IsInProcessSpace ℱ P T 2 (SpinSpace γ β.1) (η β hβ)) →
        (∀ {α β : Set.Icc a b} (hα : α₀ < α) (hαβ : α ≤ β) {t : ℝ≥0},
          t ≤ T → ∀ᵐ ω ∂P,
            spinLpEmbed γ (Subtype.coe_le_coe.mpr hαβ) (η α hα t ω) =
              η β (lt_of_lt_of_le hα hαβ) t ω) →
        (∀ {α β : Set.Icc a b} (hα : α₀ < α) (hαβ : α < β) {t : ℝ≥0},
          t ≤ T → ∀ᵐ ω ∂P,
            picardMap (X := spinHilbertScale γ a b) ℱ P W
              (@spinNoiseHilbertBasis d γ hγ.countable) T
              (f := fun {_ _} h v ↦ spinDriftOp hγ hdens hsys.drift_adm ha0 hφ0 h v)
              (B := fun {_ _} h v ↦ spinDiffusionOp hγ hdens hsys.diffusion_adm ha0 hΨ0 h v)
              σ₀ (hα.le.trans hαβ.le) hαβ (η α hα) t ω =
              η β (lt_trans hα hαβ) t ω) →
        ∀ t ≤ T, ∀ᵐ ω ∂P, η βTop (hα₀b : α₀ < βTop) t ω = u t ω) ∧
      (∀ {p : ℝ}, 2 ≤ p → p < q → ∀ {β : Set.Icc a b}, α₀ < β →
        ∃ u_β : ℝ≥0 → Ω → SpinSpace γ β.1,
          IsInProcessSpace ℱ P T p (SpinSpace γ β.1) u_β ∧
          (∀ t ≤ T, ∀ᵐ ω ∂P,
            spinLpEmbed γ (Subtype.coe_le_coe.mpr β.2.2) (u_β t ω) = u t ω)) ∧
      (∀ {p : ℝ}, 2 ≤ p → p < q → IsInProcessSpace ℱ P T p (SpinSpace γ βTop.1) u) ∧
      (∀ ω : Ω, Continuous (fun t ↦ u t ω)) := by
  let _ : Countable γ := hγ.countable
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let _ : TopologicalSpace.SeparableSpace (SpinNoiseSpace γ) := spinNoiseSpace_separable γ
  let _ (α' : Set.Icc a b) : TopologicalSpace.SeparableSpace ((spinHilbertScale γ a b).space α') :=
    spinSpace_separable γ α'.1
  have hq : 2 < q := (hasPolynomialDensityBound_iff γ r q a_γ).mp hdens |>.1
  have hf_gl := spinDriftOp_hasGeneralizedLipschitzConst (b := b) hγ hdens hsys.drift_adm ha0 hφ0
  have hB_gl :=
    spinDiffusionOp_hasGeneralizedLipschitzConst (b := b) hγ hdens hsys.diffusion_adm ha0 hΨ0
  obtain ⟨u, hu_adapt, hu_mem2, hu_eq, hu_uniq, hu_p, hu_all_p, hu_cont⟩ :=
    global_existence_uniqueness (X := spinHilbertScale γ a b) hW (spinNoiseHilbertBasis γ) T
      hf_gl hB_gl hq hα₀b σ₀
  refine ⟨u, hu_adapt, hu_mem2, ?_, ?_, hu_p, hu_all_p, hu_cont⟩
  · intro α hα₀α hαb
    have hαTop : α < ⟨b, le_trans α₀.2.1 hα₀b.le, le_rfl⟩ := Subtype.mk_lt_mk.mpr hαb
    obtain ⟨u_α, hu_α_mem, hu_α_embed, hu_α_fix⟩ := hu_eq hα₀α hαTop
    exact ⟨u_α, hu_α_mem, fun t ht ↦ hu_α_embed t ht, fun t ht ↦ hu_α_fix t ht, fun x {t} ht ↦
      spin_coordinate_sde_integral_equation hγ hdens hsys hφ0 hΨ0 ha0 hα₀α hαb σ₀ hW T
        hu_α_mem (fun s hs ↦ hu_α_fix s hs) x ht⟩
  · intro η hη_mem hη_embed hη_fix t ht
    exact hu_uniq hη_mem hη_embed hη_fix t ht

/-- Each coordinate trajectory `t ↦ (u t ω : γ → ℝ) x` of any continuous scale-valued solution
is continuous for every `ω : Ω`. -/
theorem spin_coordinate_continuous {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))} [Countable γ]
    {Ω : Type*} {β : ℝ} {u : ℝ≥0 → Ω → SpinSpace γ β}
    (hu : ∀ ω : Ω, Continuous (fun t ↦ u t ω)) (x : γ) (ω : Ω) :
    Continuous (fun t ↦ (u t ω : γ → ℝ) x) := by
  simpa only [Function.comp_def, spinCoordCLM_apply] using
    (spinCoordCLM γ β x).continuous.comp (hu ω)

end SpinDynamicsExistence

end Papers.arxiv_2107_11875

end
