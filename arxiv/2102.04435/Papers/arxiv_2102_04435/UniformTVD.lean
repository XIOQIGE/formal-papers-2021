module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ling Zou, "Understand Slope Limiter - Graphically", arXiv:2102.04435,
https://arxiv.org/abs/2102.04435 (source dated 2021-02-08). Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

/-!
# Graphical Slope Limiters and the Uniform-Mesh TVD Region

Lean 4 formalization (with standard axioms) of Section 3 and Subsection 3.1 of Ling Zou,
*Understand Slope Limiter - Graphically* (`arXiv:2102.04435`,
`slope-limiter-arxiv.tex`, lines 188--432), directly on canonical
`ℝ` and `ℤ → ℝ` carriers in namespace `Papers.arxiv_2102_04435`, reusing uniform-cell
geometry (`cellCenter`, `cellLeftEdge`, `cellRightEdge`) from
`PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs`.

## Main declarations

- **Cell-average differences and location indicator (Eqs. (11)--(13), lines 262--283)**:
  - `Papers.arxiv_2102_04435.diffMinus`, `Papers.arxiv_2102_04435.diffPlus`,
    `Papers.arxiv_2102_04435.diffTotal`, `Papers.arxiv_2102_04435.locIndicator`,
    `Papers.arxiv_2102_04435.swebyRatio`, with `_def`, `diffMinus_const`, `diffPlus_const`,
    `diffTotal_const`, `diffTotal_eq_sub`, `one_sub_locIndicator`, `one_add_swebyRatio`,
    `locIndicator_mem_Icc_of_mono`, `locIndicator_outside_Icc_of_strictExtremum`,
    `diffMinus_mul_diffPlus_pos_iff`, `swebyRatio_eq_locIndicator`,
    `locIndicator_eq_swebyRatio`.
- **Bounding slopes and reference slope (Eqs. (14)--(17), lines 284--351, Figs. 4--5)**:
  - `Papers.arxiv_2102_04435.slopeMinus`, `Papers.arxiv_2102_04435.slopePlus`,
    `Papers.arxiv_2102_04435.refSlope`, `Papers.arxiv_2102_04435.phiMinus`,
    `Papers.arxiv_2102_04435.phiPlus`, `Papers.arxiv_2102_04435.phiLeftUniform`,
    `Papers.arxiv_2102_04435.phiRightUniform`, with `_def`, `_const`,
    `refSlope_eq_diffTotal_div`, `cellLeftEdge_sub_cellCenter`, `cellRightEdge_sub_cellCenter`,
    `slopeMinus_div_refSlope`, `slopePlus_div_refSlope`, `two_mul_slopeMinus_div_refSlope`,
    `two_mul_slopePlus_div_refSlope`, the `phi` crossover identities
    (`phiPlus_one_third_eq_phiLeftUniform`, `phiPlus_half_eq_phiMinus`,
    `phiMinus_two_thirds_eq_phiRightUniform`), and the three slope crossover equivalences
    (`slopePlus_eq_two_mul_slopeMinus_iff`, `slopePlus_eq_slopeMinus_iff`,
    `slopeMinus_eq_two_mul_slopePlus_iff`).
- **TVD region, edge-value equivalence, and slope operator (Subsection 3.1, Eqs. (18)--(19))**:
  - `Papers.arxiv_2102_04435.IsUniformTVD`, `isUniformTVD_def`, `isUniformTVD_iff`,
    `isUniformTVD_iff_piecewise`, `IsUniformTVD.apply_zero`, `IsUniformTVD.apply_one`,
    `IsUniformTVD.apply_nonneg`, `isUniformTVD_edgeValues_iff`, `swebyTVD_iff_uniformTVD`,
    `Papers.arxiv_2102_04435.limitedSlopeUniform`, `limitedSlopeUniform_def`,
    `limitedSlopeUniform_const`, `limitedSlopeUniform_eq_zero_of_mul_nonpos`,
    `limitedSlopeUniform_eq_zero_of_extremum`, `limitedSlopeUniform_affine_of_apply_half`,
    `limitedSlopeUniform_factor_bounds`, `limitedSlopeUniform_edgeValues_mem_uIcc`, and concrete
    positive/negative witnesses (`isUniformTVD_zero`, `isUniformTVD_vanLeer`,
    `isUniformTVD_minmod`, `limitedSlopeUniform_minmod_affine`,
    `not_isUniformTVD_const_one`, `not_isUniformTVD_five_tent`,
    `not_isUniformTVD_unclipped_tent`).

## Source correspondence

- `slope-limiter-arxiv.tex` (`arXiv:2102.04435`, Section 3 &
  Subsection 3.1, lines 188--432):
  - Eqs. (11)--(13) (lines 262--283): `diffMinus`, `diffPlus`, `diffTotal`, `locIndicator`,
    `swebyRatio`, `locIndicator_mem_Icc_of_mono`, `locIndicator_outside_Icc_of_strictExtremum`,
    `diffMinus_mul_diffPlus_pos_iff`, `swebyRatio_eq_locIndicator`, `locIndicator_eq_swebyRatio`.
  - Eqs. (14)--(17) & Figs. 4--5 (lines 284--351): `slopeMinus`, `slopePlus`, `refSlope`,
    `phiMinus`, `phiPlus`, `phiLeftUniform`, `phiRightUniform`, `refSlope_eq_diffTotal_div`,
    `slopeMinus_div_refSlope`, `slopePlus_div_refSlope`, `two_mul_slopeMinus_div_refSlope`,
    `two_mul_slopePlus_div_refSlope`, `slopePlus_eq_two_mul_slopeMinus_iff`,
    `slopePlus_eq_slopeMinus_iff`, `slopeMinus_eq_two_mul_slopePlus_iff`.
  - Subsection 3.1 & Eqs. (18)--(19) (lines 353--432): `IsUniformTVD`,
    `isUniformTVD_iff_piecewise`, `isUniformTVD_edgeValues_iff`, `swebyTVD_iff_uniformTVD`,
    `limitedSlopeUniform`, `limitedSlopeUniform_eq_zero_of_extremum`,
    `limitedSlopeUniform_affine_of_apply_half`, `limitedSlopeUniform_factor_bounds`.

## Formalization Notes

None (routine nondegeneracy guards `dx ≠ 0`, `0 < dx`, and `diffTotal U i ≠ 0` are stated
explicitly; in particular, at a symmetric strict extremum $U_{i-1} = U_{i+1} \ne U_i$ where
$\Delta_t = 0$, `limitedSlopeUniform` still evaluates to `0` via the sign-product test
$\Delta_- \Delta_+ \le 0$).
-/

@[expose] public section

namespace Papers.arxiv_2102_04435

open NumericalAnalysis.FiniteVolume

/-! ### Cell-Average Differences and Location Indicator -/

section DifferencesAndIndicator

/-- Backward cell-average difference $\Delta_- = U_i - U_{i-1}$ at cell $i$. -/
def diffMinus (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  U i - U (i - 1)

/-- Forward cell-average difference $\Delta_+ = U_{i+1} - U_i$ at cell $i$. -/
def diffPlus (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  U (i + 1) - U i

/-- Total two-cell difference $\Delta_t = \Delta_- + \Delta_+$ across cell $i$. -/
def diffTotal (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  diffMinus U i + diffPlus U i

/-- Non-dimensional location indicator $f = \Delta_- / \Delta_t$ locating $U_i$ between $U_{i-1}$
and $U_{i+1}$. -/
noncomputable def locIndicator (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  diffMinus U i / diffTotal U i

/-- Classical Sweby consecutive-gradient ratio $r = \Delta_- / \Delta_+$ at cell $i$. -/
noncomputable def swebyRatio (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  diffMinus U i / diffPlus U i

theorem diffMinus_def (U : ℤ → ℝ) (i : ℤ) :
    diffMinus U i = U i - U (i - 1) := rfl

theorem diffPlus_def (U : ℤ → ℝ) (i : ℤ) :
    diffPlus U i = U (i + 1) - U i := rfl

theorem diffTotal_def (U : ℤ → ℝ) (i : ℤ) :
    diffTotal U i = diffMinus U i + diffPlus U i := rfl

theorem locIndicator_def (U : ℤ → ℝ) (i : ℤ) :
    locIndicator U i = diffMinus U i / diffTotal U i := rfl

theorem swebyRatio_def (U : ℤ → ℝ) (i : ℤ) :
    swebyRatio U i = diffMinus U i / diffPlus U i := rfl

@[simp]
theorem diffMinus_const (c : ℝ) (i : ℤ) :
    diffMinus (fun _ ↦ c) i = 0 := by
  simp [diffMinus_def]

@[simp]
theorem diffPlus_const (c : ℝ) (i : ℤ) :
    diffPlus (fun _ ↦ c) i = 0 := by
  simp [diffPlus_def]

@[simp]
theorem diffTotal_const (c : ℝ) (i : ℤ) :
    diffTotal (fun _ ↦ c) i = 0 := by
  simp [diffTotal_def]

/-- Telescoping identity $\Delta_t = U_{i+1} - U_{i-1}$. -/
theorem diffTotal_eq_sub (U : ℤ → ℝ) (i : ℤ) :
    diffTotal U i = U (i + 1) - U (i - 1) := by
  rw [diffTotal_def, diffMinus_def, diffPlus_def]
  ring

/-- Complement identity $1 - f = \Delta_+ / \Delta_t$ whenever $\Delta_t \neq 0$. -/
theorem one_sub_locIndicator {U : ℤ → ℝ} {i : ℤ} (hdt : diffTotal U i ≠ 0) :
    1 - locIndicator U i = diffPlus U i / diffTotal U i := by
  rw [locIndicator_def]
  have hsum : diffMinus U i + diffPlus U i = diffTotal U i := (diffTotal_def U i).symm
  field_simp [hdt]
  linarith

/-- Sum identity $1 + r = \Delta_t / \Delta_+$ whenever $\Delta_+ \neq 0$. -/
theorem one_add_swebyRatio {U : ℤ → ℝ} {i : ℤ} (hdp : diffPlus U i ≠ 0) :
    1 + swebyRatio U i = diffTotal U i / diffPlus U i := by
  rw [swebyRatio_def, diffTotal_def]
  field_simp [hdp]
  ring

/-- For monotone cell averages $(U_{i-1} \le U_i \le U_{i+1})$ or $(U_{i+1} \le U_i \le U_{i-1})$
with $\Delta_t \neq 0$, the location indicator satisfies $f \in [0, 1]$. -/
theorem locIndicator_mem_Icc_of_mono {U : ℤ → ℝ} {i : ℤ}
    (hmono : (U (i - 1) ≤ U i ∧ U i ≤ U (i + 1)) ∨
      (U (i + 1) ≤ U i ∧ U i ≤ U (i - 1)))
    (hdt : diffTotal U i ≠ 0) :
    locIndicator U i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, locIndicator_def]
  rcases hmono with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm : 0 ≤ diffMinus U i := sub_nonneg.mpr h1
    have hp : 0 ≤ diffPlus U i := sub_nonneg.mpr h2
    have hdt_pos : 0 < diffTotal U i := by
      have ht : 0 ≤ diffTotal U i := by rw [diffTotal_def]; linarith
      exact lt_of_le_of_ne ht hdt.symm
    have hm_le : diffMinus U i ≤ diffTotal U i := by rw [diffTotal_def]; linarith
    exact ⟨div_nonneg hm hdt_pos.le, (div_le_one hdt_pos).mpr hm_le⟩
  · have hm : diffMinus U i ≤ 0 := sub_nonpos.mpr h2
    have hp : diffPlus U i ≤ 0 := sub_nonpos.mpr h1
    have hdt_neg : diffTotal U i < 0 := by
      have ht : diffTotal U i ≤ 0 := by rw [diffTotal_def]; linarith
      exact lt_of_le_of_ne ht hdt
    have hdt_le : diffTotal U i ≤ diffMinus U i := by rw [diffTotal_def]; linarith
    have hpos : 0 < -diffTotal U i := neg_pos.mpr hdt_neg
    rw [← neg_div_neg_eq (diffMinus U i) (diffTotal U i)]
    exact ⟨div_nonneg (neg_nonneg.mpr hm) hpos.le, (div_le_one hpos).mpr (neg_le_neg hdt_le)⟩

/-- At a strict local extremum (strict peak or strict trough) with $\Delta_t \neq 0$, the location
indicator lies outside $[0, 1]$, satisfying $f < 0$ or $1 < f$. -/
theorem locIndicator_outside_Icc_of_strictExtremum {U : ℤ → ℝ} {i : ℤ}
    (hext : (U (i - 1) < U i ∧ U (i + 1) < U i) ∨
      (U i < U (i - 1) ∧ U i < U (i + 1)))
    (hdt : diffTotal U i ≠ 0) :
    locIndicator U i < 0 ∨ 1 < locIndicator U i := by
  rw [locIndicator_def]
  rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm : 0 < diffMinus U i := sub_pos.mpr h1
    have hp : diffPlus U i < 0 := sub_neg.mpr h2
    rcases lt_or_gt_of_ne hdt with hneg | hpos
    · exact Or.inl (div_neg_of_pos_of_neg hm hneg)
    · have hlt : diffTotal U i < diffMinus U i := by rw [diffTotal_def]; linarith
      exact Or.inr ((one_lt_div hpos).mpr hlt)
  · have hm : diffMinus U i < 0 := sub_neg.mpr h1
    have hp : 0 < diffPlus U i := sub_pos.mpr h2
    rcases lt_or_gt_of_ne hdt with hneg | hpos
    · have hlt : diffMinus U i < diffTotal U i := by rw [diffTotal_def]; linarith
      rw [← neg_div_neg_eq (diffMinus U i) (diffTotal U i)]
      exact Or.inr ((one_lt_div (neg_pos.mpr hneg)).mpr (neg_lt_neg hlt))
    · exact Or.inl (div_neg_of_neg_of_pos hm hpos)

/-- Strict monotonicity equivalence: $\Delta_- \Delta_+ > 0$ holds if and only if
$\Delta_t \neq 0$ and $f \in (0, 1)$. -/
theorem diffMinus_mul_diffPlus_pos_iff (U : ℤ → ℝ) (i : ℤ) :
    0 < diffMinus U i * diffPlus U i ↔
      diffTotal U i ≠ 0 ∧ locIndicator U i ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · intro hmul
    rcases mul_pos_iff.mp hmul with ⟨hm, hp⟩ | ⟨hm, hp⟩
    · have hdt : 0 < diffTotal U i := by rw [diffTotal_def]; linarith
      refine ⟨hdt.ne', ?_⟩
      rw [Set.mem_Ioo, locIndicator_def]
      exact ⟨div_pos hm hdt, (div_lt_one hdt).mpr (by rw [diffTotal_def]; linarith)⟩
    · have hdt : diffTotal U i < 0 := by rw [diffTotal_def]; linarith
      refine ⟨hdt.ne, ?_⟩
      rw [Set.mem_Ioo, locIndicator_def, ← neg_div_neg_eq]
      have hpos : 0 < -diffTotal U i := neg_pos.mpr hdt
      exact ⟨div_pos (neg_pos.mpr hm) hpos,
        (div_lt_one hpos).mpr (by rw [diffTotal_def]; linarith)⟩
  · rintro ⟨hdt, hf⟩
    rw [Set.mem_Ioo] at hf
    have hf1 : 0 < 1 - locIndicator U i := sub_pos.mpr hf.2
    have hm : diffMinus U i = locIndicator U i * diffTotal U i := by
      rw [locIndicator_def, div_mul_cancel₀ _ hdt]
    have hp : diffPlus U i = (1 - locIndicator U i) * diffTotal U i := by
      rw [one_sub_locIndicator hdt, div_mul_cancel₀ _ hdt]
    rw [hm, hp]
    have hsq : 0 < diffTotal U i * diffTotal U i := mul_self_pos.mpr hdt
    nlinarith [mul_pos hf.1 hf1]

/-- Conversion from the location indicator $f$ to the Sweby ratio $r = f / (1 - f)$ when
$\Delta_+ \neq 0$ and $\Delta_t \neq 0$. -/
theorem swebyRatio_eq_locIndicator {U : ℤ → ℝ} {i : ℤ}
    (hdp : diffPlus U i ≠ 0) (hdt : diffTotal U i ≠ 0) :
    swebyRatio U i = locIndicator U i / (1 - locIndicator U i) := by
  have h1f : 1 - locIndicator U i ≠ 0 := by
    rw [one_sub_locIndicator hdt]
    exact div_ne_zero hdp hdt
  rw [eq_div_iff h1f, swebyRatio_def, one_sub_locIndicator hdt, locIndicator_def]
  field_simp [hdp, hdt]

/-- Conversion from the Sweby ratio $r$ to the location indicator $f = r / (1 + r)$ when
$\Delta_+ \neq 0$ and $\Delta_t \neq 0$. -/
theorem locIndicator_eq_swebyRatio {U : ℤ → ℝ} {i : ℤ}
    (hdp : diffPlus U i ≠ 0) (hdt : diffTotal U i ≠ 0) :
    locIndicator U i = swebyRatio U i / (1 + swebyRatio U i) := by
  have h1r : 1 + swebyRatio U i ≠ 0 := by
    rw [one_add_swebyRatio hdp]
    exact div_ne_zero hdt hdp
  rw [eq_div_iff h1r, locIndicator_def, one_add_swebyRatio hdp, swebyRatio_def]
  field_simp [hdp, hdt]

end DifferencesAndIndicator

/-! ### Bounding Slopes and Reference Slope -/

section SlopesAndBounds

/-- Left one-sided slope $s_- = \Delta_- / \Delta x$. -/
noncomputable def slopeMinus (dx : ℝ) (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  diffMinus U i / dx

/-- Right one-sided slope $s_+ = \Delta_+ / \Delta x$. -/
noncomputable def slopePlus (dx : ℝ) (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  diffPlus U i / dx

/-- Centered reference slope $s_R = (U_{i+1} - U_{i-1}) / (x_{i+1} - x_{i-1})$ connecting the
neighboring cell centers `cellCenter dx (i - 1)` and `cellCenter dx (i + 1)`. -/
noncomputable def refSlope (dx : ℝ) (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  (U (i + 1) - U (i - 1)) / (cellCenter dx (i + 1) - cellCenter dx (i - 1))

/-- Non-dimensional left slope $\phi_-(f) = 2 f$. -/
def phiMinus (f : ℝ) : ℝ :=
  2 * f

/-- Non-dimensional right slope $\phi_+(f) = 2 (1 - f)$. -/
def phiPlus (f : ℝ) : ℝ :=
  2 * (1 - f)

/-- Non-dimensional uniform-mesh left bounding slope $\phi_{\mathrm{left}}(f) = 4 f$. -/
def phiLeftUniform (f : ℝ) : ℝ :=
  4 * f

/-- Non-dimensional uniform-mesh right bounding slope $\phi_{\mathrm{right}}(f) = 4 (1 - f)$. -/
def phiRightUniform (f : ℝ) : ℝ :=
  4 * (1 - f)

theorem slopeMinus_def (dx : ℝ) (U : ℤ → ℝ) (i : ℤ) :
    slopeMinus dx U i = diffMinus U i / dx := rfl

theorem slopePlus_def (dx : ℝ) (U : ℤ → ℝ) (i : ℤ) :
    slopePlus dx U i = diffPlus U i / dx := rfl

theorem refSlope_def (dx : ℝ) (U : ℤ → ℝ) (i : ℤ) :
    refSlope dx U i =
      (U (i + 1) - U (i - 1)) / (cellCenter dx (i + 1) - cellCenter dx (i - 1)) := rfl

theorem phiMinus_def (f : ℝ) : phiMinus f = 2 * f := rfl

theorem phiPlus_def (f : ℝ) : phiPlus f = 2 * (1 - f) := rfl

theorem phiLeftUniform_def (f : ℝ) : phiLeftUniform f = 4 * f := rfl

theorem phiRightUniform_def (f : ℝ) : phiRightUniform f = 4 * (1 - f) := rfl

/-- Left one-sided slope vanishes on a constant profile when $\Delta x \neq 0$. -/
@[simp]
theorem slopeMinus_const {dx : ℝ} (hdx : dx ≠ 0) (c : ℝ) (i : ℤ) :
    slopeMinus dx (fun _ ↦ c) i = 0 := by
  rw [slopeMinus_def, diffMinus_const, div_eq_iff hdx, zero_mul]

/-- Right one-sided slope vanishes on a constant profile when $\Delta x \neq 0$. -/
@[simp]
theorem slopePlus_const {dx : ℝ} (hdx : dx ≠ 0) (c : ℝ) (i : ℤ) :
    slopePlus dx (fun _ ↦ c) i = 0 := by
  rw [slopePlus_def, diffPlus_const, div_eq_iff hdx, zero_mul]

/-- Uniform-mesh simplification $s_R = \Delta_t / (2 \Delta x)$ for $\Delta x \neq 0$. -/
theorem refSlope_eq_diffTotal_div {dx : ℝ} (hdx : dx ≠ 0) (U : ℤ → ℝ) (i : ℤ) :
    refSlope dx U i = diffTotal U i / (2 * dx) := by
  have hden : cellCenter dx (i + 1) - cellCenter dx (i - 1) = 2 * dx := by
    rw [cellCenter_def, cellCenter_def, Int.cast_add, Int.cast_sub, Int.cast_one]
    ring
  have hne : (2 : ℝ) * dx ≠ 0 := mul_ne_zero two_ne_zero hdx
  rw [refSlope_def, hden, div_eq_div_iff hne hne, ← diffTotal_eq_sub]

/-- Centered reference slope vanishes on a constant profile when $\Delta x \neq 0$. -/
@[simp]
theorem refSlope_const {dx : ℝ} (hdx : dx ≠ 0) (c : ℝ) (i : ℤ) :
    refSlope dx (fun _ ↦ c) i = 0 := by
  rw [refSlope_eq_diffTotal_div hdx, diffTotal_const,
    div_eq_iff (mul_ne_zero two_ne_zero hdx), zero_mul]

private lemma refSlope_ne_zero {dx : ℝ} (hdx : dx ≠ 0) {U : ℤ → ℝ} {i : ℤ}
    (hdt : diffTotal U i ≠ 0) :
    refSlope dx U i ≠ 0 := by
  rw [refSlope_eq_diffTotal_div hdx]
  exact div_ne_zero hdt (mul_ne_zero two_ne_zero hdx)

/-- Displacement from cell center to left cell edge: $x_{i - 1/2} - x_i = -\Delta x / 2$. -/
theorem cellLeftEdge_sub_cellCenter (dx : ℝ) (i : ℤ) :
    cellLeftEdge dx i - cellCenter dx i = -(dx / 2) := by
  rw [cellLeftEdge_def, cellCenter_def]
  ring

/-- Displacement from cell center to right cell edge: $x_{i + 1/2} - x_i = \Delta x / 2$. -/
theorem cellRightEdge_sub_cellCenter (dx : ℝ) (i : ℤ) :
    cellRightEdge dx i - cellCenter dx i = dx / 2 := by
  rw [cellRightEdge_def, cellCenter_def]
  ring

/-- Non-dimensionalization of the left slope: $s_- / s_R = \phi_-(f) = 2 f$. -/
theorem slopeMinus_div_refSlope {dx : ℝ} (hdx : dx ≠ 0) {U : ℤ → ℝ} {i : ℤ}
    (hdt : diffTotal U i ≠ 0) :
    slopeMinus dx U i / refSlope dx U i = phiMinus (locIndicator U i) := by
  rw [slopeMinus_def, refSlope_eq_diffTotal_div hdx, phiMinus_def, locIndicator_def]
  field_simp [hdx, hdt]

/-- Non-dimensionalization of the right slope: $s_+ / s_R = \phi_+(f) = 2 (1 - f)$. -/
theorem slopePlus_div_refSlope {dx : ℝ} (hdx : dx ≠ 0) {U : ℤ → ℝ} {i : ℤ}
    (hdt : diffTotal U i ≠ 0) :
    slopePlus dx U i / refSlope dx U i = phiPlus (locIndicator U i) := by
  rw [slopePlus_def, refSlope_eq_diffTotal_div hdx, phiPlus_def, one_sub_locIndicator hdt]
  field_simp [hdx, hdt]

/-- Non-dimensionalization of the left bounding slope: $2 s_- / s_R = 4 f$. -/
theorem two_mul_slopeMinus_div_refSlope {dx : ℝ} (hdx : dx ≠ 0) {U : ℤ → ℝ} {i : ℤ}
    (hdt : diffTotal U i ≠ 0) :
    (2 * slopeMinus dx U i) / refSlope dx U i = phiLeftUniform (locIndicator U i) := by
  rw [mul_div_assoc, slopeMinus_div_refSlope hdx hdt, phiMinus_def, phiLeftUniform_def]
  ring

/-- Non-dimensionalization of the right bounding slope: $2 s_+ / s_R = 4 (1 - f)$. -/
theorem two_mul_slopePlus_div_refSlope {dx : ℝ} (hdx : dx ≠ 0) {U : ℤ → ℝ} {i : ℤ}
    (hdt : diffTotal U i ≠ 0) :
    (2 * slopePlus dx U i) / refSlope dx U i = phiRightUniform (locIndicator U i) := by
  rw [mul_div_assoc, slopePlus_div_refSlope hdx hdt, phiPlus_def, phiRightUniform_def]
  ring

/-- Crossover value $f = 1/3$: $\phi_+(1/3) = \phi_{\mathrm{left}}(1/3)$. -/
theorem phiPlus_one_third_eq_phiLeftUniform :
    phiPlus (1 / 3) = phiLeftUniform (1 / 3) := by
  rw [phiPlus_def, phiLeftUniform_def]
  norm_num

/-- Crossover value $f = 1/2$: $\phi_+(1/2) = \phi_-(1/2)$. -/
theorem phiPlus_half_eq_phiMinus :
    phiPlus (1 / 2) = phiMinus (1 / 2) := by
  rw [phiPlus_def, phiMinus_def]
  norm_num

/-- Crossover value $f = 2/3$: $\phi_-(2/3) = \phi_{\mathrm{right}}(2/3)$. -/
theorem phiMinus_two_thirds_eq_phiRightUniform :
    phiMinus (2 / 3) = phiRightUniform (2 / 3) := by
  rw [phiMinus_def, phiRightUniform_def]
  norm_num

/-- Slope crossover at $f = 1/3$: $s_+ = 2 s_- \iff f = 1/3$ when $\Delta x \neq 0$ and
$\Delta_t \neq 0$. -/
theorem slopePlus_eq_two_mul_slopeMinus_iff {dx : ℝ} (hdx : dx ≠ 0) {U : ℤ → ℝ} {i : ℤ}
    (hdt : diffTotal U i ≠ 0) :
    slopePlus dx U i = 2 * slopeMinus dx U i ↔ locIndicator U i = 1 / 3 := by
  have href : refSlope dx U i ≠ 0 := refSlope_ne_zero hdx hdt
  rw [← div_left_inj₀ href, slopePlus_div_refSlope hdx hdt, two_mul_slopeMinus_div_refSlope hdx hdt,
    phiPlus_def, phiLeftUniform_def]
  constructor <;> intro h <;> linarith

/-- Slope crossover at $f = 1/2$: $s_+ = s_- \iff f = 1/2$ when $\Delta x \neq 0$ and
$\Delta_t \neq 0$. -/
theorem slopePlus_eq_slopeMinus_iff {dx : ℝ} (hdx : dx ≠ 0) {U : ℤ → ℝ} {i : ℤ}
    (hdt : diffTotal U i ≠ 0) :
    slopePlus dx U i = slopeMinus dx U i ↔ locIndicator U i = 1 / 2 := by
  have href : refSlope dx U i ≠ 0 := refSlope_ne_zero hdx hdt
  rw [← div_left_inj₀ href, slopePlus_div_refSlope hdx hdt, slopeMinus_div_refSlope hdx hdt,
    phiPlus_def, phiMinus_def]
  constructor <;> intro h <;> linarith

/-- Slope crossover at $f = 2/3$: $s_- = 2 s_+ \iff f = 2/3$ when $\Delta x \neq 0$ and
$\Delta_t \neq 0$. -/
theorem slopeMinus_eq_two_mul_slopePlus_iff {dx : ℝ} (hdx : dx ≠ 0) {U : ℤ → ℝ} {i : ℤ}
    (hdt : diffTotal U i ≠ 0) :
    slopeMinus dx U i = 2 * slopePlus dx U i ↔ locIndicator U i = 2 / 3 := by
  have href : refSlope dx U i ≠ 0 := refSlope_ne_zero hdx hdt
  rw [← div_left_inj₀ href, slopeMinus_div_refSlope hdx hdt, two_mul_slopePlus_div_refSlope hdx hdt,
    phiMinus_def, phiRightUniform_def]
  constructor <;> intro h <;> linarith

end SlopesAndBounds

/-! ### Uniform-Mesh TVD Region and Edge-Value Graphical Equivalence -/

section UniformTVDRegion

/-- Uniform-mesh TVD region predicate in the $(\phi, f)$ plane:
$0 \le \phi(f) \le \min(4f, 4(1 - f))$ for $f \in [0, 1]$, and $\phi(f) = 0$ otherwise. -/
def IsUniformTVD (φ : ℝ → ℝ) : Prop :=
  (∀ f ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ f ∧ φ f ≤ min (4 * f) (4 * (1 - f))) ∧
    (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0)

theorem isUniformTVD_def (φ : ℝ → ℝ) :
    IsUniformTVD φ ↔
      (∀ f ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ f ∧ φ f ≤ min (4 * f) (4 * (1 - f))) ∧
        (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0) :=
  Iff.rfl

@[simp, grind =]
theorem isUniformTVD_iff (φ : ℝ → ℝ) :
    IsUniformTVD φ ↔
      (∀ f ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ f ∧ φ f ≤ min (4 * f) (4 * (1 - f))) ∧
        (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0) :=
  Iff.rfl

/-- Piecewise characterization of `IsUniformTVD` split at $f = 1/2$:
$0 \le \phi(f) \le 4f$ on $[0, 1/2]$, $0 \le \phi(f) \le 4(1 - f)$ on $(1/2, 1]$, and
$\phi(f) = 0$ outside $[0, 1]$. -/
theorem isUniformTVD_iff_piecewise (φ : ℝ → ℝ) :
    IsUniformTVD φ ↔
      (∀ f, 0 ≤ f → f ≤ 1 / 2 → 0 ≤ φ f ∧ φ f ≤ 4 * f) ∧
      (∀ f, 1 / 2 < f → f ≤ 1 → 0 ≤ φ f ∧ φ f ≤ 4 * (1 - f)) ∧
      (∀ f, f < 0 ∨ 1 < f → φ f = 0) := by
  rw [isUniformTVD_def]
  constructor
  · rintro ⟨hin, hout⟩
    refine ⟨?_, ?_, ?_⟩
    · intro f hf0 hfhalf
      have hmem : f ∈ Set.Icc (0 : ℝ) 1 := ⟨hf0, by linarith⟩
      have hbd := hin f hmem
      exact ⟨hbd.1, hbd.2.trans (min_le_left _ _)⟩
    · intro f hfhalf hf1
      have hmem : f ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hf1⟩
      have hbd := hin f hmem
      exact ⟨hbd.1, hbd.2.trans (min_le_right _ _)⟩
    · intro f hf
      apply hout f
      rw [Set.mem_Icc, not_and_or, not_le, not_le]
      exact hf
  · rintro ⟨hL, hR, hout⟩
    refine ⟨?_, ?_⟩
    · intro f hf
      rw [Set.mem_Icc] at hf
      rcases le_or_gt f (1 / 2) with hle | hgt
      · have hbd := hL f hf.1 hle
        refine ⟨hbd.1, le_min hbd.2 (by linarith)⟩
      · have hbd := hR f hgt hf.2
        refine ⟨hbd.1, le_min (by linarith) hbd.2⟩
    · intro f hf
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hf
      exact hout f hf

namespace IsUniformTVD

/-- Any uniform-TVD limiter vanishes at $f = 0$. -/
theorem apply_zero {φ : ℝ → ℝ} (hφ : IsUniformTVD φ) : φ 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbd := hφ.1 0 h0
  have hle : min (4 * (0 : ℝ)) (4 * (1 - 0)) ≤ 0 := (min_le_left _ _).trans (by norm_num)
  linarith

/-- Any uniform-TVD limiter vanishes at $f = 1$. -/
theorem apply_one {φ : ℝ → ℝ} (hφ : IsUniformTVD φ) : φ 1 = 0 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hbd := hφ.1 1 h1
  have hle : min (4 * (1 : ℝ)) (4 * (1 - 1)) ≤ 0 := (min_le_right _ _).trans (by norm_num)
  linarith

/-- Any uniform-TVD limiter is everywhere nonnegative. -/
theorem apply_nonneg {φ : ℝ → ℝ} (hφ : IsUniformTVD φ) (f : ℝ) : 0 ≤ φ f := by
  by_cases hf : f ∈ Set.Icc (0 : ℝ) 1
  · exact (hφ.1 f hf).1
  · rw [hφ.2 f hf]

end IsUniformTVD

/-- Graphical edge-value equivalence for uniform-mesh TVD limiters: for $\Delta x > 0$ and monotone
cell averages with $\Delta_t \neq 0$, slope sign-consistency and containment of the reconstructed
left and right edge values $U_i \mp (\Delta x / 2) s$ in the neighboring cell-average intervals
hold if and only if $0 \le \phi(f) \le \min(4 f, 4(1 - f))$. -/
theorem isUniformTVD_edgeValues_iff {dx : ℝ} (hdx : 0 < dx) (φ : ℝ → ℝ)
    {U : ℤ → ℝ} {i : ℤ}
    (hmono : (U (i - 1) ≤ U i ∧ U i ≤ U (i + 1)) ∨
      (U (i + 1) ≤ U i ∧ U i ≤ U (i - 1)))
    (hdt : diffTotal U i ≠ 0) :
    let s := φ (locIndicator U i) * refSlope dx U i
    (0 ≤ s * diffTotal U i ∧
      U i - (dx / 2) * s ∈ Set.uIcc (U (i - 1)) (U i) ∧
      U i + (dx / 2) * s ∈ Set.uIcc (U i) (U (i + 1))) ↔
      (0 ≤ φ (locIndicator U i) ∧
        φ (locIndicator U i) ≤
          min (4 * locIndicator U i) (4 * (1 - locIndicator U i))) := by
  intro s
  have hs_mul : (dx / 2) * s = (φ (locIndicator U i) / 4) * diffTotal U i := by
    dsimp only [s]
    rw [refSlope_eq_diffTotal_div hdx.ne']
    field_simp [hdx.ne']
    ring
  have hs_dt : s * diffTotal U i =
      φ (locIndicator U i) * ((diffTotal U i * diffTotal U i) / (2 * dx)) := by
    dsimp only [s]
    rw [refSlope_eq_diffTotal_div hdx.ne']
    ring
  have hfac_pos : 0 < (diffTotal U i * diffTotal U i) / (2 * dx) :=
    div_pos (mul_self_pos.mpr hdt) (by linarith)
  have hsign_iff : 0 ≤ s * diffTotal U i ↔ 0 ≤ φ (locIndicator U i) := by
    rw [hs_dt]
    exact mul_nonneg_iff_of_pos_right hfac_pos
  have hm_eq : U i - U (i - 1) = locIndicator U i * diffTotal U i := by
    rw [← diffMinus_def, locIndicator_def, div_mul_cancel₀ _ hdt]
  have hp_eq : U (i + 1) - U i = (1 - locIndicator U i) * diffTotal U i := by
    rw [← diffPlus_def, one_sub_locIndicator hdt, div_mul_cancel₀ _ hdt]
  rcases hmono with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hdt_pos : 0 < diffTotal U i := by
      have ht : 0 ≤ diffTotal U i := by rw [diffTotal_eq_sub]; linarith
      exact lt_of_le_of_ne ht hdt.symm
    rw [Set.uIcc_of_le h1, Set.uIcc_of_le h2, Set.mem_Icc, Set.mem_Icc, hs_mul, hsign_iff]
    constructor
    · rintro ⟨hφ0, ⟨hl1, _⟩, ⟨_, hr2⟩⟩
      refine ⟨hφ0, le_min ?_ ?_⟩
      · have hle : (φ (locIndicator U i) / 4) * diffTotal U i ≤
            locIndicator U i * diffTotal U i := by linarith [hm_eq]
        have hle' := (mul_le_mul_iff_left₀ hdt_pos).mp hle
        linarith
      · have hle : (φ (locIndicator U i) / 4) * diffTotal U i ≤
            (1 - locIndicator U i) * diffTotal U i := by linarith [hp_eq]
        have hle' := (mul_le_mul_iff_left₀ hdt_pos).mp hle
        linarith
    · rintro ⟨hφ0, hφ_min⟩
      have hφL : φ (locIndicator U i) ≤ 4 * locIndicator U i := hφ_min.trans (min_le_left _ _)
      have hφR : φ (locIndicator U i) ≤ 4 * (1 - locIndicator U i) :=
        hφ_min.trans (min_le_right _ _)
      have hd_nonneg : 0 ≤ (φ (locIndicator U i) / 4) * diffTotal U i :=
        mul_nonneg (by linarith) hdt_pos.le
      have hd_le_m : (φ (locIndicator U i) / 4) * diffTotal U i ≤ U i - U (i - 1) := by
        rw [hm_eq]
        exact mul_le_mul_of_nonneg_right (by linarith) hdt_pos.le
      have hd_le_p : (φ (locIndicator U i) / 4) * diffTotal U i ≤ U (i + 1) - U i := by
        rw [hp_eq]
        exact mul_le_mul_of_nonneg_right (by linarith) hdt_pos.le
      exact ⟨hφ0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hdt_neg : diffTotal U i < 0 := by
      have ht : diffTotal U i ≤ 0 := by rw [diffTotal_eq_sub]; linarith
      exact lt_of_le_of_ne ht hdt
    rw [Set.uIcc_of_ge h2, Set.uIcc_of_ge h1, Set.mem_Icc, Set.mem_Icc, hs_mul, hsign_iff]
    constructor
    · rintro ⟨hφ0, ⟨_, hl2⟩, ⟨hr1, _⟩⟩
      refine ⟨hφ0, le_min ?_ ?_⟩
      · have hle : locIndicator U i * diffTotal U i ≤
            (φ (locIndicator U i) / 4) * diffTotal U i := by linarith [hm_eq]
        nlinarith
      · have hle : (1 - locIndicator U i) * diffTotal U i ≤
            (φ (locIndicator U i) / 4) * diffTotal U i := by linarith [hp_eq]
        nlinarith
    · rintro ⟨hφ0, hφ_min⟩
      have hφL : φ (locIndicator U i) ≤ 4 * locIndicator U i := hφ_min.trans (min_le_left _ _)
      have hφR : φ (locIndicator U i) ≤ 4 * (1 - locIndicator U i) :=
        hφ_min.trans (min_le_right _ _)
      have hd_nonpos : (φ (locIndicator U i) / 4) * diffTotal U i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hdt_neg.le
      have hm_le_d : U i - U (i - 1) ≤ (φ (locIndicator U i) / 4) * diffTotal U i := by
        rw [hm_eq]
        exact mul_le_mul_of_nonpos_right (by linarith) hdt_neg.le
      have hp_le_d : U (i + 1) - U i ≤ (φ (locIndicator U i) / 4) * diffTotal U i := by
        rw [hp_eq]
        exact mul_le_mul_of_nonpos_right (by linarith) hdt_neg.le
      exact ⟨hφ0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Equivalence between Zou's uniform-mesh $(\phi, f)$ TVD bounds and Sweby's $(\psi, r)$ TVD
bounds for $r > 0$, $f = r / (1 + r)$, and $\phi(f) = 2 (1 - f) \psi(r)$. -/
theorem swebyTVD_iff_uniformTVD {r : ℝ} (hr : 0 < r) (φ ψ : ℝ → ℝ) :
    let f := r / (1 + r)
    φ f = 2 * (1 - f) * ψ r →
      ((0 ≤ φ f ∧ φ f ≤ min (4 * f) (4 * (1 - f))) ↔
        (0 ≤ ψ r ∧ ψ r ≤ min (2 * r) 2)) := by
  intro f hφ
  have h1r : 0 < 1 + r := by linarith
  have h1f : 1 - f = 1 / (1 + r) := by
    dsimp only [f]
    field_simp [h1r.ne']
    ring
  have hc_pos : 0 < 2 * (1 - f) := by
    rw [h1f]
    positivity
  have h4f : 4 * f = 2 * (1 - f) * (2 * r) := by
    dsimp only [f]
    rw [h1f]
    field_simp [h1r.ne']
    ring
  have h41f : 4 * (1 - f) = 2 * (1 - f) * 2 := by ring
  rw [hφ, h4f, h41f, ← mul_min_of_nonneg _ _ hc_pos.le,
    mul_nonneg_iff_of_pos_left hc_pos, mul_le_mul_iff_right₀ hc_pos]

/-- Physical limited slope $s = \phi(f) s_R$ on a uniform grid of width `dx`, returning $0$ at any
local extremum or flat stencil ($\Delta_- \Delta_+ \le 0$). -/
noncomputable def limitedSlopeUniform (dx : ℝ) (φ : ℝ → ℝ) (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  if diffMinus U i * diffPlus U i ≤ 0 then 0 else φ (locIndicator U i) * refSlope dx U i

theorem limitedSlopeUniform_def (dx : ℝ) (φ : ℝ → ℝ) (U : ℤ → ℝ) (i : ℤ) :
    limitedSlopeUniform dx φ U i =
      if diffMinus U i * diffPlus U i ≤ 0 then 0 else φ (locIndicator U i) * refSlope dx U i :=
  rfl

@[simp]
theorem limitedSlopeUniform_const (dx : ℝ) (φ : ℝ → ℝ) (c : ℝ) (i : ℤ) :
    limitedSlopeUniform dx φ (fun _ ↦ c) i = 0 := by
  simp [limitedSlopeUniform_def]

/-- `limitedSlopeUniform` vanishes whenever $\Delta_- \Delta_+ \le 0$. -/
theorem limitedSlopeUniform_eq_zero_of_mul_nonpos (dx : ℝ) (φ : ℝ → ℝ) {U : ℤ → ℝ} {i : ℤ}
    (h : diffMinus U i * diffPlus U i ≤ 0) :
    limitedSlopeUniform dx φ U i = 0 := by
  rw [limitedSlopeUniform_def]
  split_ifs
  rfl

/-- `limitedSlopeUniform` vanishes at any local extremum $(U_{i-1} \le U_i \ge U_{i+1})$ or
$(U_{i-1} \ge U_i \le U_{i+1})$. -/
theorem limitedSlopeUniform_eq_zero_of_extremum (dx : ℝ) (φ : ℝ → ℝ) {U : ℤ → ℝ} {i : ℤ}
    (hext : (U (i - 1) ≤ U i ∧ U (i + 1) ≤ U i) ∨
      (U i ≤ U (i - 1) ∧ U i ≤ U (i + 1))) :
    limitedSlopeUniform dx φ U i = 0 := by
  apply limitedSlopeUniform_eq_zero_of_mul_nonpos
  rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sub_nonneg.mpr h2)

/-- Linear exactness: if $\phi(1/2) = 1$ and $\Delta x \neq 0$, then `limitedSlopeUniform`
recovers the exact slope $m$ on any affine cell-average profile $U_j = m x_j + c$. -/
theorem limitedSlopeUniform_affine_of_apply_half {dx : ℝ} (hdx : dx ≠ 0) {φ : ℝ → ℝ}
    (hhalf : φ (1 / 2) = 1) (m c : ℝ) (i : ℤ) :
    limitedSlopeUniform dx φ (fun j ↦ m * cellCenter dx j + c) i = m := by
  let U : ℤ → ℝ := fun j ↦ m * cellCenter dx j + c
  have hcell_minus : cellCenter dx i - cellCenter dx (i - 1) = dx := by
    rw [cellCenter_def, cellCenter_def, Int.cast_sub, Int.cast_one]
    ring
  have hcell_plus : cellCenter dx (i + 1) - cellCenter dx i = dx := by
    rw [cellCenter_def, cellCenter_def, Int.cast_add, Int.cast_one]
    ring
  have hm_eq : diffMinus U i = m * dx := by
    rw [diffMinus_def]
    dsimp only [U]
    rw [show m * cellCenter dx i + c - (m * cellCenter dx (i - 1) + c) =
      m * (cellCenter dx i - cellCenter dx (i - 1)) by ring, hcell_minus]
  have hp_eq : diffPlus U i = m * dx := by
    rw [diffPlus_def]
    dsimp only [U]
    rw [show m * cellCenter dx (i + 1) + c - (m * cellCenter dx i + c) =
      m * (cellCenter dx (i + 1) - cellCenter dx i) by ring, hcell_plus]
  rcases eq_or_ne m 0 with rfl | hm0
  · have hmul : diffMinus U i * diffPlus U i ≤ 0 := by rw [hm_eq, hp_eq]; norm_num
    exact limitedSlopeUniform_eq_zero_of_mul_nonpos dx φ hmul
  · have hmul_pos : 0 < diffMinus U i * diffPlus U i := by
      rw [hm_eq, hp_eq]
      exact mul_self_pos.mpr (mul_ne_zero hm0 hdx)
    have hdt_eq : diffTotal U i = 2 * (m * dx) := by
      rw [diffTotal_def, hm_eq, hp_eq]
      ring
    have hloc : locIndicator U i = 1 / 2 := by
      rw [locIndicator_def, hm_eq, hdt_eq]
      field_simp [hm0, hdx]
    have href : refSlope dx U i = m := by
      rw [refSlope_eq_diffTotal_div hdx, hdt_eq]
      field_simp [hdx]
    rw [limitedSlopeUniform_def]
    split_ifs with hle
    · exact absurd hmul_pos (not_lt.mpr hle)
    · rw [hloc, hhalf, one_mul, href]

/-- Harten/Sweby algebraic slope-factor bounds: for any uniform-TVD limiter $\phi$, $\Delta x > 0$,
and arbitrary stencil $U : \mathbb{Z} \to \mathbb{R}$, the limited increment $s \Delta x$ lies in
$[0, 2] \cdot \Delta_-$ and $[0, 2] \cdot \Delta_+$. -/
theorem limitedSlopeUniform_factor_bounds {dx : ℝ} (hdx : 0 < dx) {φ : ℝ → ℝ}
    (hφ : IsUniformTVD φ) (U : ℤ → ℝ) (i : ℤ) :
    (∃ α ∈ Set.Icc (0 : ℝ) 2, limitedSlopeUniform dx φ U i * dx = α * diffMinus U i) ∧
      (∃ β ∈ Set.Icc (0 : ℝ) 2, limitedSlopeUniform dx φ U i * dx = β * diffPlus U i) := by
  by_cases hmul : diffMinus U i * diffPlus U i ≤ 0
  · rw [limitedSlopeUniform_eq_zero_of_mul_nonpos dx φ hmul, zero_mul]
    exact ⟨⟨0, ⟨le_rfl, by norm_num⟩, by ring⟩, ⟨0, ⟨le_rfl, by norm_num⟩, by ring⟩⟩
  · have hmul_pos : 0 < diffMinus U i * diffPlus U i := lt_of_not_ge hmul
    obtain ⟨hdt, hf_oo⟩ := (diffMinus_mul_diffPlus_pos_iff U i).mp hmul_pos
    have hf_cc : locIndicator U i ∈ Set.Icc (0 : ℝ) 1 := ⟨hf_oo.1.le, hf_oo.2.le⟩
    obtain ⟨hφ0, hφ_min⟩ := hφ.1 (locIndicator U i) hf_cc
    have hφL : φ (locIndicator U i) ≤ 4 * locIndicator U i := hφ_min.trans (min_le_left _ _)
    have hφR : φ (locIndicator U i) ≤ 4 * (1 - locIndicator U i) :=
      hφ_min.trans (min_le_right _ _)
    have hsdx : limitedSlopeUniform dx φ U i * dx =
        (φ (locIndicator U i) / 2) * diffTotal U i := by
      rw [limitedSlopeUniform_def]
      split_ifs
      rw [refSlope_eq_diffTotal_div hdx.ne']
      field_simp [hdx.ne']
    have hf_pos : 0 < locIndicator U i := hf_oo.1
    have h1f_pos : 0 < 1 - locIndicator U i := sub_pos.mpr hf_oo.2
    have hm_eq : diffMinus U i = locIndicator U i * diffTotal U i := by
      rw [locIndicator_def, div_mul_cancel₀ _ hdt]
    have hp_eq : diffPlus U i = (1 - locIndicator U i) * diffTotal U i := by
      rw [one_sub_locIndicator hdt, div_mul_cancel₀ _ hdt]
    constructor
    · refine ⟨φ (locIndicator U i) / (2 * locIndicator U i), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg hφ0 (by linarith)
      · rw [div_le_iff₀ (by linarith)]
        linarith
      · rw [hsdx, hm_eq]
        field_simp [hf_pos.ne']
    · refine ⟨φ (locIndicator U i) / (2 * (1 - locIndicator U i)), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg hφ0 (by linarith)
      · rw [div_le_iff₀ (by linarith)]
        linarith
      · rw [hsdx, hp_eq]
        field_simp [h1f_pos.ne']

/-- Unconditional edge-value monotonicity: for any uniform-TVD limiter $\phi$ and $\Delta x > 0$,
the limited cell-edge values $U_i \mp (\Delta x / 2) s$ always lie between $U_i$ and the
corresponding neighbor cell average for arbitrary (even non-monotone) profiles $U$. -/
theorem limitedSlopeUniform_edgeValues_mem_uIcc {dx : ℝ} (hdx : 0 < dx) {φ : ℝ → ℝ}
    (hφ : IsUniformTVD φ) (U : ℤ → ℝ) (i : ℤ) :
    U i - (dx / 2) * limitedSlopeUniform dx φ U i ∈ Set.uIcc (U (i - 1)) (U i) ∧
      U i + (dx / 2) * limitedSlopeUniform dx φ U i ∈ Set.uIcc (U i) (U (i + 1)) := by
  obtain ⟨⟨α, hα, hαeq⟩, ⟨β, hβ, hβeq⟩⟩ := limitedSlopeUniform_factor_bounds hdx hφ U i
  rw [Set.mem_Icc] at hα hβ
  have hL : U i - (dx / 2) * limitedSlopeUniform dx φ U i =
      U i - (α / 2) * (U i - U (i - 1)) := by
    rw [show (dx / 2) * limitedSlopeUniform dx φ U i =
      (limitedSlopeUniform dx φ U i * dx) / 2 by ring, hαeq, diffMinus_def]
    ring
  have hR : U i + (dx / 2) * limitedSlopeUniform dx φ U i =
      U i + (β / 2) * (U (i + 1) - U i) := by
    rw [show (dx / 2) * limitedSlopeUniform dx φ U i =
      (limitedSlopeUniform dx φ U i * dx) / 2 by ring, hβeq, diffPlus_def]
    ring
  constructor
  · rw [hL]
    rcases le_total (U (i - 1)) (U i) with hle | hle
    · rw [Set.uIcc_of_le hle, Set.mem_Icc]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [Set.uIcc_of_ge hle, Set.mem_Icc]
      exact ⟨by nlinarith, by nlinarith⟩
  · rw [hR]
    rcases le_total (U i) (U (i + 1)) with hle | hle
    · rw [Set.uIcc_of_le hle, Set.mem_Icc]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [Set.uIcc_of_ge hle, Set.mem_Icc]
      exact ⟨by nlinarith, by nlinarith⟩

/-- Positive witness: the identically zero limiter (first-order upwind) lies in `IsUniformTVD`. -/
theorem isUniformTVD_zero : IsUniformTVD (fun _ ↦ 0) := by
  rw [isUniformTVD_def]
  refine ⟨fun f hf ↦ ⟨le_rfl, le_min ?_ ?_⟩, fun _ _ ↦ rfl⟩
  · linarith [hf.1]
  · linarith [hf.2]

/-- Positive witness: the van Leer limiter $\phi(f) = 4 f (1 - f)$ on $[0, 1]$ (extended by $0$
outside $[0, 1]$) satisfies `IsUniformTVD`. -/
theorem isUniformTVD_vanLeer :
    IsUniformTVD (fun f ↦ if f ∈ Set.Icc (0 : ℝ) 1 then 4 * f * (1 - f) else 0) := by
  rw [isUniformTVD_def]
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ by simp only [hf, ↓reduceIte]⟩
  simp only [hf, ↓reduceIte]
  rw [Set.mem_Icc] at hf
  refine ⟨by nlinarith, le_min (by nlinarith) (by nlinarith)⟩

/-- Positive witness: the `minmod` limiter $\phi(f) = \min(2 f, 2 (1 - f))$ on $[0, 1]$ (extended
by $0$ outside $[0, 1]$) satisfies `IsUniformTVD`. -/
theorem isUniformTVD_minmod :
    IsUniformTVD (fun f ↦ if f ∈ Set.Icc (0 : ℝ) 1 then min (2 * f) (2 * (1 - f)) else 0) := by
  rw [isUniformTVD_def]
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ by simp only [hf, ↓reduceIte]⟩
  simp only [hf, ↓reduceIte]
  rw [Set.mem_Icc] at hf
  exact ⟨le_min (by linarith) (by linarith),
    le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))⟩

/-- Concrete exactness witness: the `minmod` limiter satisfies $\phi(1/2) = 1$ and hence recovers
the exact slope $m$ of any affine cell-average profile for $\Delta x \neq 0$. -/
theorem limitedSlopeUniform_minmod_affine {dx : ℝ} (hdx : dx ≠ 0) (m c : ℝ) (i : ℤ) :
    limitedSlopeUniform dx
        (fun f ↦ if f ∈ Set.Icc (0 : ℝ) 1 then min (2 * f) (2 * (1 - f)) else 0)
        (fun j ↦ m * cellCenter dx j + c) i = m := by
  apply limitedSlopeUniform_affine_of_apply_half hdx
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hhalf hnot)]
  norm_num

/-- Negative witness: the unlimited centered limiter $\phi \equiv 1$ violates `IsUniformTVD`. -/
theorem not_isUniformTVD_const_one : ¬ IsUniformTVD (fun _ ↦ 1) := by
  intro h
  have h0 := h.apply_zero
  norm_num at h0

/-- Negative witness: a tent limiter with slope $5$ vanishing at $0$, $1$, and outside $[0, 1]$
still violates `IsUniformTVD` because $5/2 > 2$ at $f = 1/2$. -/
theorem not_isUniformTVD_five_tent :
    ¬ IsUniformTVD (fun f ↦ if f ∈ Set.Icc (0 : ℝ) 1 then min (5 * f) (5 * (1 - f)) else 0) := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hbd := (h.1 (1 / 2) hhalf).2
  dsimp only at hbd
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hhalf hnot)] at hbd
  norm_num at hbd

/-- Negative witness: the unclipped tent $\min(4f, 4(1 - f))$ violates `IsUniformTVD` outside
$[0, 1]$. -/
theorem not_isUniformTVD_unclipped_tent :
    ¬ IsUniformTVD (fun f ↦ min (4 * f) (4 * (1 - f))) := by
  intro h
  have hout : (2 : ℝ) ∉ Set.Icc (0 : ℝ) 1 := by norm_num
  have h2 := h.2 2 hout
  norm_num at h2

end UniformTVDRegion

end Papers.arxiv_2102_04435
