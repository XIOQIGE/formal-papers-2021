module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. R. W. Quispel, D. I. McLaren, C.
   Evripidou, "Deducing properties of ODEs from their discretization", arXiv:2104.05951 (v1),
   https://arxiv.org/abs/2104.05951. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05951.ExampleDarboux

/-!
# Inverse-Density Preserved Measure and Divergence Identity for the 3D Benchmark ODE

Formalization under standard Lean axioms of the quartic inverse-density polynomial
`exampleDensityPoly = P₁ P₂ P₃ P₄`, the weighted Lebesgue measure `examplePreservedMeasure`,
setwise measure preservation under Kahan's discretization `exampleQuadraticField.kahanMap h`
with a nonempty finite-measure open-ball witness, and the continuous divergence-cofactor identity
(both directly and via `sum_contCofactors_eq_vectorFieldDiv_of_kahan_prod`) from Section 3
(Note (b)), Section 4 (Implication (c), Eq. 20) of `main.tex`
(`arXiv:2104.05951v1`).

## Main declarations

- **Inverse-density polynomial and weighted Lebesgue measure**: `exampleDensityPoly`,
  `exampleDensityPoly_eq_coord`, `continuous_exampleDensityPoly`, `examplePreservedMeasure`.
- **Discrete Kahan measure preservation**:
  `det_jacobianMatrix_kahanMap_eq_prod_discreteCofactors`, `exampleDensityPoly_kahanMap_eq`,
  `isDiscreteDarbouxFunOn_exampleDensityPoly`, `examplePreservedMeasure_image_kahanMap`,
  `isOpen_kahanMeasureLocus`, `exists_open_ball_examplePreservedMeasure_kahanMap`.
- **Continuous divergence identity and Kahan bridge**: `vectorFieldDiv_exampleOde`,
  `sum_contCofactors_eq_vectorFieldDiv`, `sum_contCofactors_eq_vectorFieldDiv_via_kahan`,
  `lieDeriv_exampleDensityPoly`, `isContinuousDarbouxOn_exampleDensityPoly`.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators Matrix Topology ENNReal

namespace Papers.arxiv_2104_05951

noncomputable section

/-! ### 1. Inverse-Density Polynomial and Weighted Lebesgue Measure -/

section PreservedMeasureAndDivergence

/-- Quartic Darboux product `P₁(u) P₂(u) P₃(u) P₄(u)` serving as the inverse measure density for
both Kahan's discretization and the continuous flow of `exampleOde`. -/
@[expose] def exampleDensityPoly (u : Fin 3 → ℝ) : ℝ :=
  darbouxP1 u * darbouxP2 u * darbouxP3 u * darbouxP4 u
lemma exampleDensityPoly_def :
    exampleDensityPoly = fun u ↦ darbouxP1 u * darbouxP2 u * darbouxP3 u * darbouxP4 u := rfl
@[simp, grind =] lemma exampleDensityPoly_apply (u : Fin 3 → ℝ) :
    exampleDensityPoly u = darbouxP1 u * darbouxP2 u * darbouxP3 u * darbouxP4 u := rfl

/-- Explicit factored coordinate expression `y (2z + y) (z - y - 3) (x + y + z - 1)` for
`exampleDensityPoly u`. -/
theorem exampleDensityPoly_eq_coord (u : Fin 3 → ℝ) :
    exampleDensityPoly u =
      u 1 * (2 * u 2 + u 1) * (u 2 - u 1 - 3) * (u 0 + u 1 + u 2 - 1) := by
  simp only [exampleDensityPoly_apply, darbouxP1_apply, darbouxP2_apply, darbouxP3_apply,
    darbouxP4_apply]; ring

/-- Continuity of `exampleDensityPoly`. -/
theorem continuous_exampleDensityPoly : Continuous exampleDensityPoly :=
  ((continuous_darbouxP1.mul continuous_darbouxP2).mul continuous_darbouxP3).mul
    continuous_darbouxP4

/-- Weighted Lebesgue measure `|P₁ P₂ P₃ P₄|⁻¹ dx dy dz` on `Fin 3 → ℝ` preserved by Kahan's
discretization and by the continuous flow of `exampleOde`. -/
@[expose] def examplePreservedMeasure : Measure (Fin 3 → ℝ) :=
  invDensityMeasure exampleDensityPoly
lemma examplePreservedMeasure_def :
    examplePreservedMeasure = invDensityMeasure exampleDensityPoly := rfl
@[simp, grind =] lemma examplePreservedMeasure_apply {s : Set (Fin 3 → ℝ)}
    (hs : MeasurableSet s) :
    examplePreservedMeasure s = ∫⁻ u in s, ENNReal.ofReal (|exampleDensityPoly u|)⁻¹ := by
  rw [examplePreservedMeasure_def, invDensityMeasure_apply exampleDensityPoly hs]

/-! ### 2. Discrete Measure Preservation under Kahan's Map -/

/-- On `exampleRegularDomain h`, the Kahan Jacobian determinant equals the product
`C₁ C₂ C₃ C₄` of the four discrete Darboux cofactors. -/
theorem det_jacobianMatrix_kahanMap_eq_prod_discreteCofactors {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u).det =
      discreteCofactor1 u h * discreteCofactor2 u h * discreteCofactor3 u h *
        discreteCofactor4 u h := by
  rw [det_jacobianMatrix_kahanMap_exampleOde hD1 hD2]
  simp only [discreteCofactor1_apply, discreteCofactor2_apply, discreteCofactor3_apply,
    discreteCofactor4_apply]; ring

/-- Discrete Jacobian-cofactor Darboux identity for `exampleDensityPoly` under Kahan's map. -/
theorem exampleDensityPoly_kahanMap_eq {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    exampleDensityPoly (exampleQuadraticField.kahanMap h u) =
      (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u).det *
        exampleDensityPoly u := by
  rw [exampleDensityPoly_apply, darbouxP1_kahanMap_eq hD1 hD2, darbouxP2_kahanMap_eq hD1 hD2,
    darbouxP3_kahanMap_eq hD1 hD2, darbouxP4_kahanMap_eq hD1 hD2,
    det_jacobianMatrix_kahanMap_eq_prod_discreteCofactors hD1 hD2, exampleDensityPoly_apply]
  ring

/-- `IsDiscreteDarbouxFunOn` formulation of `exampleDensityPoly_kahanMap_eq` on
`exampleRegularDomain h`. -/
theorem isDiscreteDarbouxFunOn_exampleDensityPoly (h : ℝ) :
    IsDiscreteDarbouxFunOn (exampleQuadraticField.kahanMap h) (exampleRegularDomain h)
      exampleDensityPoly
      (fun u ↦ (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u).det) := by
  rw [isDiscreteDarbouxFunOn_iff]; exact fun _ hu ↦ exampleDensityPoly_kahanMap_eq hu.1 hu.2

/-- Setwise preservation of `examplePreservedMeasure` by `exampleQuadraticField.kahanMap h` on
every measurable subset `s` of the birational nonsingular nonvanishing locus. -/
theorem examplePreservedMeasure_image_kahanMap {h : ℝ} {s : Set (Fin 3 → ℝ)}
    (hs : MeasurableSet s)
    (hs_sub : s ⊆ { u | IsUnit (exampleQuadraticField.kahanMatrix h u).det ∧
      IsUnit (exampleQuadraticField.kahanMatrix (-h) (exampleQuadraticField.kahanMap h u)).det ∧
      exampleDensityPoly u ≠ 0 ∧
      (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u).det ≠ 0 }) :
    MeasurableSet (exampleQuadraticField.kahanMap h '' s) ∧
      examplePreservedMeasure (exampleQuadraticField.kahanMap h '' s) =
        examplePreservedMeasure s := by
  have hreg : ∀ u ∈ s, factorD1 u h ≠ 0 ∧ factorD2 u h ≠ 0 := fun u hu ↦
    (isUnit_det_kahanMatrix_exampleOde_iff u h).mp (hs_sub hu).1
  have hinj : Set.InjOn (exampleQuadraticField.kahanMap h) s := fun _ hu₁ _ hu₂ h12 ↦
    injOn_kahanMap exampleQuadraticField h
      ⟨(hs_sub hu₁).1, (hs_sub hu₁).2.1⟩ ⟨(hs_sub hu₂).1, (hs_sub hu₂).2.1⟩ h12
  rw [examplePreservedMeasure_def]
  exact invDensityMeasure_image_eq hs
    (fun u hu ↦ differentiableAt_kahanMap_exampleOde (hreg u hu).1 (hreg u hu).2)
    hinj
    (isDiscreteDarbouxFunOn_iff.mpr fun u hu ↦
      exampleDensityPoly_kahanMap_eq (hreg u hu).1 (hreg u hu).2)
    (fun u hu ↦ (hs_sub hu).2.2.1)
    (fun u hu ↦ (hs_sub hu).2.2.2)

/-- Openness of the birational nonsingular nonvanishing measure-preservation locus of
`exampleQuadraticField.kahanMap h` for every step size `h : ℝ`. -/
theorem isOpen_kahanMeasureLocus (h : ℝ) :
    IsOpen { u : Fin 3 → ℝ | IsUnit (exampleQuadraticField.kahanMatrix h u).det ∧
      IsUnit (exampleQuadraticField.kahanMatrix (-h) (exampleQuadraticField.kahanMap h u)).det ∧
      exampleDensityPoly u ≠ 0 ∧
      (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u).det ≠ 0 } := by
  rw [isOpen_iff_eventually]; rintro u ⟨hfwd, hbwd, hdens, hJ⟩
  obtain ⟨hD1, hD2⟩ := (isUnit_det_kahanMatrix_exampleOde_iff u h).mp hfwd
  have hmem_reg : ∀ᶠ v in 𝓝 u, factorD1 v h ≠ 0 ∧ factorD2 v h ≠ 0 :=
    (isOpen_exampleRegularDomain h).mem_nhds ⟨hD1, hD2⟩
  have hcont_phi := (differentiableAt_kahanMap_exampleOde hD1 hD2).continuousAt
  have hbwd_reg : exampleQuadraticField.kahanMap h u ∈ exampleRegularDomain (-h) :=
    (isUnit_det_kahanMatrix_exampleOde_iff _ (-h)).mp hbwd
  have hmem_bwd : ∀ᶠ v in 𝓝 u, exampleQuadraticField.kahanMap h v ∈ exampleRegularDomain (-h) :=
    hcont_phi.eventually ((isOpen_exampleRegularDomain (-h)).mem_nhds hbwd_reg)
  let Jrat : (Fin 3 → ℝ) → ℝ := fun v ↦
    (factorK1 v h * factorK2 v h * factorK3 v h * factorK4 v h) /
      (factorD1 v h * factorD2 v h ^ 4)
  have hcont_Jrat : ContinuousAt Jrat u :=
    ((((continuous_factorK1 h).mul (continuous_factorK2 h)).mul
      (continuous_factorK3 h)).mul (continuous_factorK4 h)).continuousAt.div
      ((continuous_factorD1 h).mul ((continuous_factorD2 h).pow 4)).continuousAt
      (mul_ne_zero hD1 (pow_ne_zero 4 hD2))
  have hJrat_ne : Jrat u ≠ 0 := by
    dsimp [Jrat]; rwa [← det_jacobianMatrix_kahanMap_exampleOde hD1 hD2]
  filter_upwards [hmem_reg, hmem_bwd,
    continuous_exampleDensityPoly.continuousAt.eventually_ne hdens,
    hcont_Jrat.eventually_ne hJrat_ne] with v hv_reg hv_bwd hv_dens hv_Jrat
  refine ⟨(isUnit_det_kahanMatrix_exampleOde_iff v h).mpr hv_reg,
    (isUnit_det_kahanMatrix_exampleOde_iff _ (-h)).mpr hv_bwd, hv_dens, ?_⟩
  rwa [det_jacobianMatrix_kahanMap_exampleOde hv_reg.1 hv_reg.2]

/-- Non-vacuity of Kahan measure preservation: at `h = 1 / 10`, there exists a nonempty open ball
around `![2, -1, 1]` inside the birational nonsingular locus with strictly positive finite
preserved measure. -/
theorem exists_open_ball_examplePreservedMeasure_kahanMap :
    let u₀ : Fin 3 → ℝ := ![2, -1, 1]
    let h : ℝ := 1 / 10
    ∃ r > (0 : ℝ),
      let s := Metric.ball u₀ r
      IsOpen s ∧ s.Nonempty ∧
        s ⊆ { u | IsUnit (exampleQuadraticField.kahanMatrix h u).det ∧
          IsUnit (exampleQuadraticField.kahanMatrix (-h)
            (exampleQuadraticField.kahanMap h u)).det ∧
          exampleDensityPoly u ≠ 0 ∧
          (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u).det ≠ 0 } ∧
        0 < examplePreservedMeasure s ∧ examplePreservedMeasure s < ⊤ ∧
        MeasurableSet (exampleQuadraticField.kahanMap h '' s) ∧
        examplePreservedMeasure (exampleQuadraticField.kahanMap h '' s) =
          examplePreservedMeasure s := by
  intro u₀ h
  have hD1 : factorD1 u₀ h ≠ 0 := by norm_num [u₀, h, factorD1_def]
  have hD2 : factorD2 u₀ h ≠ 0 := by norm_num [u₀, h, factorD2_def]
  have hfwd := (isUnit_det_kahanMatrix_exampleOde_iff u₀ h).mpr ⟨hD1, hD2⟩
  have hD1_bwd : factorD1 (exampleQuadraticField.kahanMap h u₀) (-h) ≠ 0 := by
    rw [kahanMap_exampleOde_eq hD1 hD2]
    norm_num [u₀, h, factorK1_def, factorK2_def, factorK4_def, factorD1_def, factorD2_def]
  have hD2_bwd : factorD2 (exampleQuadraticField.kahanMap h u₀) (-h) ≠ 0 := by
    rw [kahanMap_exampleOde_eq hD1 hD2]
    norm_num [u₀, h, factorK1_def, factorK2_def, factorK4_def, factorD1_def, factorD2_def]
  have hbwd := (isUnit_det_kahanMatrix_exampleOde_iff _ (-h)).mpr ⟨hD1_bwd, hD2_bwd⟩
  have hdens_val : |exampleDensityPoly u₀| = 1 := by norm_num [u₀]
  have hdens : exampleDensityPoly u₀ ≠ 0 := by norm_num [u₀]
  have hJ : (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u₀).det ≠ 0 := by
    rw [det_jacobianMatrix_kahanMap_exampleOde hD1 hD2]
    norm_num [u₀, h, factorK1_def, factorK2_def, factorK3_def, factorK4_def,
      factorD1_def, factorD2_def]
  have hmem_loc : ∀ᶠ u in 𝓝 u₀, IsUnit (exampleQuadraticField.kahanMatrix h u).det ∧
      IsUnit (exampleQuadraticField.kahanMatrix (-h) (exampleQuadraticField.kahanMap h u)).det ∧
      exampleDensityPoly u ≠ 0 ∧
      (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u).det ≠ 0 :=
    (isOpen_kahanMeasureLocus h).mem_nhds ⟨hfwd, hbwd, hdens, hJ⟩
  have hmem_half : ∀ᶠ u in 𝓝 u₀, (1 / 2 : ℝ) < |exampleDensityPoly u| :=
    continuous_exampleDensityPoly.abs.continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by change (1 / 2 : ℝ) < |exampleDensityPoly u₀|; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hmem_loc.and hmem_half)
  let s : Set (Fin 3 → ℝ) := Metric.ball u₀ r
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_ne : s.Nonempty := Metric.nonempty_ball.mpr hr
  have hs_sub : s ⊆ { u | IsUnit (exampleQuadraticField.kahanMatrix h u).det ∧
      IsUnit (exampleQuadraticField.kahanMatrix (-h) (exampleQuadraticField.kahanMap h u)).det ∧
      exampleDensityPoly u ≠ 0 ∧
      (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u).det ≠ 0 } :=
    fun u hu ↦ (hball u hu).1
  have hg_meas : Measurable (fun u : Fin 3 → ℝ ↦ ENNReal.ofReal (|exampleDensityPoly u|)⁻¹) :=
    ENNReal.measurable_ofReal.comp continuous_exampleDensityPoly.abs.measurable.inv
  have hs_pos : 0 < examplePreservedMeasure s := by
    rw [examplePreservedMeasure_apply hs_open.measurableSet, setLIntegral_pos_iff hg_meas]
    have hinter :
        (Function.support fun u ↦ ENNReal.ofReal (|exampleDensityPoly u|)⁻¹) ∩ s = s :=
      Set.inter_eq_self_of_subset_right fun u hu ↦
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr (hs_sub hu).2.2.1))).ne'
    rw [hinter]; exact hs_open.measure_pos volume hs_ne
  have hs_lt_top : examplePreservedMeasure s < ⊤ := by
    rw [examplePreservedMeasure_apply hs_open.measurableSet]
    have hle : ∫⁻ u in s, ENNReal.ofReal (|exampleDensityPoly u|)⁻¹ ≤
        ∫⁻ _ in s, ENNReal.ofReal 2 := by
      refine setLIntegral_mono measurable_const fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
      have hhalf : (1 / 2 : ℝ) < |exampleDensityPoly u| := (hball u hu).2
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
    refine hle.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  obtain ⟨himg_meas, himg_eq⟩ :=
    examplePreservedMeasure_image_kahanMap hs_open.measurableSet hs_sub
  exact ⟨r, hr, hs_open, hs_ne, hs_sub, hs_pos, hs_lt_top, himg_meas, himg_eq⟩

/-! ### 3. Continuous Divergence Identity and Kahan Divergence Bridge -/

/-- Explicit divergence `vectorFieldDiv exampleOde u = 4 * u 2 - 6` of `exampleOde`. -/
theorem vectorFieldDiv_exampleOde (u : Fin 3 → ℝ) :
    vectorFieldDiv exampleOde u = 4 * u 2 - 6 := by
  rw [vectorFieldDiv_apply, Matrix.trace, Fin.sum_univ_three]
  simp only [jacobianMatrix_exampleOde, Matrix.diag_apply, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two]; ring

/-- Sum of the four continuous Darboux cofactors equals the divergence of `exampleOde`. -/
theorem sum_contCofactors_eq_vectorFieldDiv (u : Fin 3 → ℝ) :
    contCofactor1 u + contCofactor2 u + contCofactor3 u + contCofactor4 u =
      vectorFieldDiv exampleOde u := by
  rw [vectorFieldDiv_exampleOde]
  simp only [contCofactor1_apply, contCofactor2_apply, contCofactor3_apply, contCofactor4_apply]
  ring

private lemma eventually_regular_nhdsWithin_zero (u : Fin 3 → ℝ) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, factorD1 u h ≠ 0 ∧ factorD2 u h ≠ 0 := by
  have h1 : ContinuousAt (fun h : ℝ ↦ factorD1 u h) 0 := by
    simp only [factorD1_def]; fun_prop
  have h2 : ContinuousAt (fun h : ℝ ↦ factorD2 u h) 0 := by
    simp only [factorD2_def]; fun_prop
  exact nhdsWithin_le_nhds
    ((h1.eventually_ne (factorD1_zero u ▸ one_ne_zero)).and
      (h2.eventually_ne (factorD2_zero u ▸ one_ne_zero)))

/-- Derivation of the continuous cofactor-divergence identity
`contCofactor1 u + contCofactor2 u + contCofactor3 u + contCofactor4 u`
`= vectorFieldDiv exampleOde u` from `det_jacobianMatrix_kahanMap_eq_prod_discreteCofactors` and the
general Kahan divergence bridge `sum_contCofactors_eq_vectorFieldDiv_of_kahan_prod`. -/
theorem sum_contCofactors_eq_vectorFieldDiv_via_kahan (u : Fin 3 → ℝ) :
    contCofactor1 u + contCofactor2 u + contCofactor3 u + contCofactor4 u =
      vectorFieldDiv exampleOde u := by
  let C : Fin 4 → ℝ → (Fin 3 → ℝ) → ℝ := fun r h v ↦
    ![discreteCofactor1 v h, discreteCofactor2 v h, discreteCofactor3 v h, discreteCofactor4 v h] r
  let cbar : Fin 4 → (Fin 3 → ℝ) → ℝ := fun r v ↦
    ![contCofactor1 v, contCofactor2 v, contCofactor3 v, contCofactor4 v] r
  have hJ_eq : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u).det =
        ∏ r ∈ (Finset.univ : Finset (Fin 4)), C r h u := by
    filter_upwards [eventually_regular_nhdsWithin_zero u] with h ⟨hD1, hD2⟩
    rw [det_jacobianMatrix_kahanMap_eq_prod_discreteCofactors hD1 hD2, Fin.prod_univ_four]
    rfl
  have hC : ∀ r ∈ (Finset.univ : Finset (Fin 4)),
      Tendsto (fun h : ℝ ↦ (C r h u - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (cbar r u)) := by
    intro r _
    fin_cases r
    · exact tendsto_discreteCofactor1_slope u
    · exact tendsto_discreteCofactor2_slope u
    · exact tendsto_discreteCofactor3_slope u
    · exact tendsto_discreteCofactor4_slope u
  have hsum := sum_contCofactors_eq_vectorFieldDiv_of_kahan_prod exampleQuadraticField u
    Finset.univ C cbar hJ_eq hC
  have hode : exampleQuadraticField.eval = exampleOde := (funext exampleOde_def).symm
  rw [Fin.sum_univ_four, hode] at hsum
  exact hsum

private lemma isContinuousDarbouxOn_mul_univ {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {p₁ p₂ c₁ c₂ : (Fin 3 → ℝ) → ℝ}
    (h₁ : IsContinuousDarbouxOn f Set.univ p₁ c₁)
    (h₂ : IsContinuousDarbouxOn f Set.univ p₂ c₂) :
    IsContinuousDarbouxOn f Set.univ (fun u ↦ p₁ u * p₂ u) (fun u ↦ c₁ u + c₂ u) :=
  isContinuousDarbouxOn_iff.mpr fun u hu ↦ by
    obtain ⟨hd₁, hl₁⟩ := isContinuousDarbouxOn_iff.mp h₁ u hu
    obtain ⟨hd₂, hl₂⟩ := isContinuousDarbouxOn_iff.mp h₂ u hu
    refine ⟨hd₁.mul hd₂, ?_⟩
    rw [lieDeriv_mul f p₁ p₂ u hd₁ hd₂, hl₁, hl₂]; ring

/-- Pointwise orbital Lie derivative of `exampleDensityPoly` along `exampleOde` equals
`vectorFieldDiv exampleOde u * exampleDensityPoly u`. -/
theorem lieDeriv_exampleDensityPoly (u : Fin 3 → ℝ) :
    lieDeriv exampleOde exampleDensityPoly u =
      vectorFieldDiv exampleOde u * exampleDensityPoly u := by
  have h12 := isContinuousDarbouxOn_mul_univ isContinuousDarbouxOn_darbouxP1
    isContinuousDarbouxOn_darbouxP2
  have h123 := isContinuousDarbouxOn_mul_univ h12 isContinuousDarbouxOn_darbouxP3
  have h1234 := isContinuousDarbouxOn_mul_univ h123 isContinuousDarbouxOn_darbouxP4
  simpa only [exampleDensityPoly_def, sum_contCofactors_eq_vectorFieldDiv u] using
    (isContinuousDarbouxOn_iff.mp h1234 u (Set.mem_univ u)).2

/-- Global `IsContinuousDarbouxOn` property of `exampleDensityPoly` for `exampleOde` with
divergence cofactor `vectorFieldDiv exampleOde`. -/
theorem isContinuousDarbouxOn_exampleDensityPoly :
    IsContinuousDarbouxOn exampleOde Set.univ exampleDensityPoly (vectorFieldDiv exampleOde) :=
  isContinuousDarbouxOn_iff.mpr fun u _ ↦
    ⟨(((differentiable_darbouxP1 u).mul (differentiable_darbouxP2 u)).mul
      (differentiable_darbouxP3 u)).mul (differentiable_darbouxP4 u),
      lieDeriv_exampleDensityPoly u⟩

end PreservedMeasureAndDivergence

end

end Papers.arxiv_2104_05951
