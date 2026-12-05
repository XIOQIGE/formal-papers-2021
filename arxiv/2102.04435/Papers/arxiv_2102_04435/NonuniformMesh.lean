module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ling Zou, "Understand Slope Limiter - Graphically", arXiv:2102.04435,
https://arxiv.org/abs/2102.04435 (source dated 2021-02-08). Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Papers.arxiv_2102_04435.UniformTVD
public import Papers.arxiv_2102_04435.HighResLimiters

/-!
# Non-Uniform Mesh TVD Region, Conjecture 1, and Repaired Berger-Aftosmis-Murman Limiter

Lean 4 formalization (with standard axioms) of Section 4 ("Non-uniform Mesh", lines 616--748,
Eqs. (28)--(31), Conjecture 1, and the repaired Eq. (32) / Berger--Aftosmis--Murman Eq. (38)
limiter) of Ling Zou, *Understand Slope Limiter - Graphically* (`arXiv:2102.04435`,
`slope-limiter-arxiv.tex`).

## Main declarations

- **Non-uniform cell geometry**: `nonuniformCellWidth`, `nonuniformCellCenter`,
  `IsNonuniformCellIndex`, `existsUnique_isNonuniformCellIndex`, `nonuniformCellIndex`.
- **Stretching ratios, bounding slopes, and crossover points (Eqs. (28)--(31))**: `stretchLeft`,
  `stretchRight`, `nonuniformRefSlope`, `nonuniformSlopeMinus`, `nonuniformSlopeLeft`,
  `nonuniformSlopePlus`, `nonuniformSlopeRight`, `nonuniformPhiMinus`, `nonuniformPhiLeft`,
  `nonuniformPhiPlus`, `nonuniformPhiRight`, `nonuniformF1`, `nonuniformF2`, `nonuniformF3`.
- **Non-uniform TVD, High-Resolution TVD (Conjecture 1), and Limited Slopes**:
  `IsNonuniformTVD`, `nonuniformHighResLower`, `nonuniformHighResUpper`,
  `IsNonuniformHighResTVD`, `limitedSlopeNonuniform`.
- **Concrete non-uniform limiters and asymmetric grid witness**: `nonuniformMinmodLimiter`,
  `nonuniformSuperbeeLimiter`, `repairedBergerVanLeer`, `nonuniformTwoStepGrid`.

## Source correspondence

- `slope-limiter-arxiv.tex` (`arXiv:2102.04435`, Section 4,
  lines 616--748):
  - Eq. (28) (lines 637--642): `stretchLeft`, `stretchRight`.
  - Eq. (29) (lines 669--672): `nonuniformRefSlope`, `nonuniformRefSlope_eq_diffTotal_div`.
  - Eq. (30) & Fig. 11 (lines 646--682): `nonuniformSlopeMinus`, `nonuniformSlopeLeft`,
    `nonuniformSlopePlus`, `nonuniformSlopeRight`, `nonuniformPhiMinus`, `nonuniformPhiLeft`,
    `nonuniformPhiPlus`, `nonuniformPhiRight`.
  - Eq. (31) (lines 685--692): `nonuniformF1`, `nonuniformF2`, `nonuniformF3`.
  - Conjecture 1 & Fig. 12 (lines 628--633, 694--747): `IsNonuniformHighResTVD`,
    `nonuniformHighResLower`, `nonuniformHighResUpper`, `limitedSlopeNonuniform`.
  - Repaired Eq. (32) / Berger--Aftosmis--Murman Eq. (38) (lines 714--722):
    `repairedBergerVanLeer`.

## Formalization Notes

- In Eq. (32) of `slope-limiter-arxiv.tex` (lines 716--720), which reproduces Eq. (38) of
  Berger--Aftosmis--Murman (2005), the printed formula has two typos: (i) the outer factor is
  written `(2 + a + b) / 2` instead of `2 + a + b` (at `a = b = 1` this produces `2 f (1 - f)`
  instead of `4 f (1 - f)` and violates linear exactness `phi(1/2) = 1`), and (ii) the second
  branch (`f > f_2`) divides `(1 - f)` by `f_2` instead of `1 - f_2`. Here
  `repairedBergerVanLeer` formalizes the corrected limiter.
-/

@[expose] public section

namespace Papers.arxiv_2102_04435

open NumericalAnalysis.FiniteVolume

/-! ### Non-Uniform Cell Geometry -/

section NonuniformGeometry

/-- Cell width $\Delta x_i = x_{i + 1/2} - x_{i - 1/2}$ of non-uniform cell $i$. -/
def nonuniformCellWidth (xEdge : ℤ → ℝ) (i : ℤ) : ℝ := xEdge (i + 1) - xEdge i

theorem nonuniformCellWidth_def (xEdge : ℤ → ℝ) (i : ℤ) :
    nonuniformCellWidth xEdge i = xEdge (i + 1) - xEdge i := rfl

/-- Strictly increasing cell edges give strictly positive cell widths. -/
theorem nonuniformCellWidth_pos_of_strictMono {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    (i : ℤ) : 0 < nonuniformCellWidth xEdge i := sub_pos.mpr (hmono (lt_add_one i))

@[simp] theorem nonuniformCellWidth_cellLeftEdge (dx : ℝ) (i : ℤ) :
    nonuniformCellWidth (cellLeftEdge dx) i = dx := by
  rw [nonuniformCellWidth_def, cellLeftEdge_def, cellLeftEdge_def, Int.cast_add, Int.cast_one]
  ring

/-- Cell center $x_i = (x_{i - 1/2} + x_{i + 1/2}) / 2$ of non-uniform cell $i$. -/
noncomputable def nonuniformCellCenter (xEdge : ℤ → ℝ) (i : ℤ) : ℝ :=
  (xEdge i + xEdge (i + 1)) / 2

theorem nonuniformCellCenter_def (xEdge : ℤ → ℝ) (i : ℤ) :
    nonuniformCellCenter xEdge i = (xEdge i + xEdge (i + 1)) / 2 := rfl

@[simp] theorem nonuniformCellCenter_cellLeftEdge (dx : ℝ) (i : ℤ) :
    nonuniformCellCenter (cellLeftEdge dx) i = cellCenter dx i := by
  rw [nonuniformCellCenter_def, cellLeftEdge_def, cellLeftEdge_def, cellCenter_def, Int.cast_add,
    Int.cast_one]; ring

/-- Left half-width displacement $x_i - x_{i - 1/2} = \Delta x_i / 2$. -/
theorem nonuniformCellCenter_sub_left (xEdge : ℤ → ℝ) (i : ℤ) :
    nonuniformCellCenter xEdge i - xEdge i = nonuniformCellWidth xEdge i / 2 := by
  rw [nonuniformCellCenter_def, nonuniformCellWidth_def]; ring

/-- Right half-width displacement $x_{i + 1/2} - x_i = \Delta x_i / 2$. -/
theorem right_sub_nonuniformCellCenter (xEdge : ℤ → ℝ) (i : ℤ) :
    xEdge (i + 1) - nonuniformCellCenter xEdge i = nonuniformCellWidth xEdge i / 2 := by
  rw [nonuniformCellCenter_def, nonuniformCellWidth_def]; ring

/-- Cell center $x_i$ lies in $[x_{i - 1/2}, x_{i + 1/2})$ for strictly increasing edges. -/
theorem nonuniformCellCenter_mem_Ico {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge) (i : ℤ) :
    nonuniformCellCenter xEdge i ∈ Set.Ico (xEdge i) (xEdge (i + 1)) := by
  have hlt := hmono (lt_add_one i)
  rw [Set.mem_Ico, nonuniformCellCenter_def]; exact ⟨by linarith, by linarith⟩

/-- Strictly increasing cell edges induce strictly increasing cell centers. -/
theorem nonuniformCellCenter_strictMono {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge) :
    StrictMono (nonuniformCellCenter xEdge) := fun i j hij ↦ by
  have h1 := hmono hij; have h2 := hmono (Int.add_lt_add_right hij 1)
  rw [nonuniformCellCenter_def, nonuniformCellCenter_def]; linarith

/-- Predicate stating that `x` lies in cell `j`'s half-open interval $[x_{j-1/2}, x_{j+1/2})$. -/
def IsNonuniformCellIndex (xEdge : ℤ → ℝ) (x : ℝ) (j : ℤ) : Prop :=
  xEdge j ≤ x ∧ x < xEdge (j + 1)

@[simp, grind =] theorem isNonuniformCellIndex_iff (xEdge : ℤ → ℝ) (x : ℝ) (j : ℤ) :
    IsNonuniformCellIndex xEdge x j ↔ xEdge j ≤ x ∧ x < xEdge (j + 1) := Iff.rfl

/-- Set-interval form of `IsNonuniformCellIndex`. -/
theorem isNonuniformCellIndex_mem_Ico (xEdge : ℤ → ℝ) (x : ℝ) (j : ℤ) :
    IsNonuniformCellIndex xEdge x j ↔ x ∈ Set.Ico (xEdge j) (xEdge (j + 1)) := Iff.rfl

theorem isNonuniformCellIndex_cellLeftEdge_iff {dx : ℝ} (hdx : 0 < dx) (x : ℝ) (j : ℤ) :
    IsNonuniformCellIndex (cellLeftEdge dx) x j ↔ cellIndex dx x = j := by
  rw [isNonuniformCellIndex_iff, cellLeftEdge_def, cellLeftEdge_def, cellIndex_def,
    Int.floor_eq_iff, Int.cast_add, Int.cast_one]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← sub_le_iff_le_add, le_div_iff₀ hdx]; linarith,
      by rw [← lt_sub_iff_add_lt, div_lt_iff₀ hdx]; linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← le_div_iff₀ hdx]; linarith, by rw [← div_lt_iff₀ hdx]; linarith⟩

/-- Every `x : ℝ` belongs to a unique cell `[xEdge j, xEdge (j + 1))` for strictly increasing
bi-unbounded `xEdge : ℤ → ℝ`. -/
theorem existsUnique_isNonuniformCellIndex {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    (htop : Filter.Tendsto xEdge Filter.atTop Filter.atTop)
    (hbot : Filter.Tendsto xEdge Filter.atBot Filter.atBot) (x : ℝ) :
    ∃! j : ℤ, IsNonuniformCellIndex xEdge x j := by
  obtain ⟨n₀, hn₀⟩ := (hbot.eventually_le_atBot x).exists
  obtain ⟨n₁, hn₁⟩ := (htop.eventually_gt_atTop x).exists
  have hn₀₁ : n₀ ≤ n₁ := by
    by_contra hlt; have : xEdge n₁ ≤ xEdge n₀ := hmono.monotone (le_of_not_ge hlt); linarith
  let S : Finset ℤ := (Finset.Icc n₀ n₁).filter (fun k ↦ xEdge k ≤ x)
  have hS : S.Nonempty := ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn₀₁⟩, hn₀⟩⟩
  let j : ℤ := S.max' hS
  have hj_mem := Finset.max'_mem S hS; have hj_Icc := (Finset.mem_filter.mp hj_mem).1
  have hj_le : xEdge j ≤ x := (Finset.mem_filter.mp hj_mem).2
  have hj_lt_n₁ : j < n₁ :=
    lt_of_le_of_ne (Finset.mem_Icc.mp hj_Icc).2 (fun h ↦ by rw [h] at hj_le; linarith)
  have hj_ge_n₀ : n₀ ≤ j := (Finset.mem_Icc.mp hj_Icc).1
  have hj1_gt : x < xEdge (j + 1) := by
    by_contra hle
    have := Finset.le_max' S (j + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, not_lt.mp hle⟩)
    omega
  refine ⟨j, ⟨hj_le, hj1_gt⟩, fun k hk ↦ ?_⟩
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · have := hmono.monotone (show k + 1 ≤ j by omega); linarith [hk.2]
  · rfl
  · have := hmono.monotone (show j + 1 ≤ k by omega); linarith [hk.1]

/-- Cell index containing `x` on non-uniform grid `xEdge`, defaulting to `0` if none. -/
noncomputable def nonuniformCellIndex (xEdge : ℤ → ℝ) (x : ℝ) : ℤ :=
  @dite _ (∃ j, IsNonuniformCellIndex xEdge x j) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- `nonuniformCellIndex xEdge x` satisfies `IsNonuniformCellIndex`. -/
theorem isNonuniformCellIndex_nonuniformCellIndex {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    (htop : Filter.Tendsto xEdge Filter.atTop Filter.atTop)
    (hbot : Filter.Tendsto xEdge Filter.atBot Filter.atBot) (x : ℝ) :
    IsNonuniformCellIndex xEdge x (nonuniformCellIndex xEdge x) := by
  obtain ⟨j, hj, -⟩ := existsUnique_isNonuniformCellIndex hmono htop hbot x
  have hex : ∃ k, IsNonuniformCellIndex xEdge x k := ⟨j, hj⟩
  unfold nonuniformCellIndex; split_ifs; exact Classical.choose_spec hex

/-- Uniqueness characterization of `nonuniformCellIndex` for strictly increasing `xEdge`. -/
theorem eq_nonuniformCellIndex_of_isNonuniformCellIndex {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {x : ℝ} {j : ℤ} (hj : IsNonuniformCellIndex xEdge x j) :
    j = nonuniformCellIndex xEdge x := by
  have hex : ∃ k, IsNonuniformCellIndex xEdge x k := ⟨j, hj⟩
  have hspec := Classical.choose_spec hex
  have heq : j = Classical.choose hex := by
    rcases lt_trichotomy j (Classical.choose hex) with hlt | heq | hgt
    · have := hmono.monotone (show j + 1 ≤ Classical.choose hex by omega); linarith [hj.2, hspec.1]
    · exact heq
    · have := hmono.monotone (show Classical.choose hex + 1 ≤ j by omega); linarith [hj.1, hspec.2]
  unfold nonuniformCellIndex; split_ifs; exact heq

/-- Cell center `nonuniformCellCenter xEdge i` has cell index `i`. -/
theorem nonuniformCellIndex_cellCenter {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge) (i : ℤ) :
    nonuniformCellIndex xEdge (nonuniformCellCenter xEdge i) = i :=
  (eq_nonuniformCellIndex_of_isNonuniformCellIndex hmono
    ((isNonuniformCellIndex_mem_Ico xEdge _ i).mpr (nonuniformCellCenter_mem_Ico hmono i))).symm

/-- Uniform-grid reduction of `nonuniformCellIndex (cellLeftEdge dx)` for $\Delta x > 0$. -/
theorem nonuniformCellIndex_cellLeftEdge {dx : ℝ} (hdx : 0 < dx) (x : ℝ) :
    nonuniformCellIndex (cellLeftEdge dx) x = cellIndex dx x := by
  have hmono : StrictMono (cellLeftEdge dx) := fun i j hij ↦ by
    rw [cellLeftEdge_def, cellLeftEdge_def]
    exact mul_lt_mul_of_pos_right (by linarith [Int.cast_lt (R := ℝ).mpr hij]) hdx
  exact (eq_nonuniformCellIndex_of_isNonuniformCellIndex hmono
    ((isNonuniformCellIndex_cellLeftEdge_iff hdx x (cellIndex dx x)).mpr rfl)).symm

end NonuniformGeometry

/-! ### Stretching Ratios, Bounding Slopes, and Crossover Points -/

section StretchingAndSlopes

/-- Left mesh stretching ratio $a = \Delta x_{i-1} / \Delta x_i$ (Eq. (28)). -/
noncomputable def stretchLeft (xEdge : ℤ → ℝ) (i : ℤ) : ℝ :=
  nonuniformCellWidth xEdge (i - 1) / nonuniformCellWidth xEdge i

/-- Right mesh stretching ratio $b = \Delta x_{i+1} / \Delta x_i$ (Eq. (28)). -/
noncomputable def stretchRight (xEdge : ℤ → ℝ) (i : ℤ) : ℝ :=
  nonuniformCellWidth xEdge (i + 1) / nonuniformCellWidth xEdge i

theorem stretchLeft_def (xEdge : ℤ → ℝ) (i : ℤ) :
    stretchLeft xEdge i = nonuniformCellWidth xEdge (i - 1) / nonuniformCellWidth xEdge i := rfl

theorem stretchRight_def (xEdge : ℤ → ℝ) (i : ℤ) :
    stretchRight xEdge i = nonuniformCellWidth xEdge (i + 1) / nonuniformCellWidth xEdge i := rfl

/-- Positivity of left stretching ratio $a > 0$ for strictly increasing edges. -/
theorem stretchLeft_pos {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge) (i : ℤ) :
    0 < stretchLeft xEdge i :=
  div_pos (nonuniformCellWidth_pos_of_strictMono hmono (i - 1))
    (nonuniformCellWidth_pos_of_strictMono hmono i)

/-- Positivity of right stretching ratio $b > 0$ for strictly increasing edges. -/
theorem stretchRight_pos {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge) (i : ℤ) :
    0 < stretchRight xEdge i :=
  div_pos (nonuniformCellWidth_pos_of_strictMono hmono (i + 1))
    (nonuniformCellWidth_pos_of_strictMono hmono i)

@[simp] theorem stretchLeft_cellLeftEdge {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    stretchLeft (cellLeftEdge dx) i = 1 := by
  rw [stretchLeft_def, nonuniformCellWidth_cellLeftEdge, nonuniformCellWidth_cellLeftEdge,
    div_self hdx]

@[simp] theorem stretchRight_cellLeftEdge {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    stretchRight (cellLeftEdge dx) i = 1 := by
  rw [stretchRight_def, nonuniformCellWidth_cellLeftEdge, nonuniformCellWidth_cellLeftEdge,
    div_self hdx]

/-- Non-uniform reference slope $s_R = (U_{i+1} - U_{i-1}) / (x_{i+1} - x_{i-1})$ (Eq. (29)). -/
noncomputable def nonuniformRefSlope (xEdge : ℤ → ℝ) (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  (U (i + 1) - U (i - 1)) /
    (nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge (i - 1))

theorem nonuniformRefSlope_def (xEdge : ℤ → ℝ) (U : ℤ → ℝ) (i : ℤ) :
    nonuniformRefSlope xEdge U i =
      (U (i + 1) - U (i - 1)) /
        (nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge (i - 1)) := rfl

private lemma center_diff_minus (xEdge : ℤ → ℝ) (i : ℤ) :
    nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1) =
      (nonuniformCellWidth xEdge (i - 1) + nonuniformCellWidth xEdge i) / 2 := by
  rw [nonuniformCellCenter_def, nonuniformCellCenter_def, nonuniformCellWidth_def,
    nonuniformCellWidth_def, show (i - 1 + 1 : ℤ) = i from sub_add_cancel i 1]; ring

private lemma center_diff_plus (xEdge : ℤ → ℝ) (i : ℤ) :
    nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge i =
      (nonuniformCellWidth xEdge i + nonuniformCellWidth xEdge (i + 1)) / 2 := by
  rw [nonuniformCellCenter_def, nonuniformCellCenter_def, nonuniformCellWidth_def,
    nonuniformCellWidth_def]; ring

private lemma center_diff_total (xEdge : ℤ → ℝ) (i : ℤ) :
    nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge (i - 1) =
      (nonuniformCellWidth xEdge (i - 1) + 2 * nonuniformCellWidth xEdge i +
        nonuniformCellWidth xEdge (i + 1)) / 2 := by
  linarith [center_diff_minus xEdge i, center_diff_plus xEdge i]

/-- Eq. (29) identity: $s_R = 2 \Delta_t / ((2 + a + b) \Delta x_i)$. -/
theorem nonuniformRefSlope_eq_diffTotal_div {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    (U : ℤ → ℝ) (i : ℤ) :
    nonuniformRefSlope xEdge U i =
      (2 * diffTotal U i) /
        ((2 + stretchLeft xEdge i + stretchRight xEdge i) * nonuniformCellWidth xEdge i) := by
  have hw0 := (nonuniformCellWidth_pos_of_strictMono hmono i).ne'
  have hden_eq :
      nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge (i - 1) =
        ((2 + stretchLeft xEdge i + stretchRight xEdge i) * nonuniformCellWidth xEdge i) / 2 := by
    rw [center_diff_total, stretchLeft_def, stretchRight_def]; field_simp [hw0]; ring
  rw [nonuniformRefSlope_def, hden_eq, ← diffTotal_eq_sub, div_div_eq_mul_div,
    mul_comm (diffTotal U i) 2]

private lemma nonuniformRefSlope_ne_zero {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {U : ℤ → ℝ} {i : ℤ} (hdt : diffTotal U i ≠ 0) : nonuniformRefSlope xEdge U i ≠ 0 := by
  have ha := stretchLeft_pos hmono i
  have hb := stretchRight_pos hmono i
  have hw := nonuniformCellWidth_pos_of_strictMono hmono i
  rw [nonuniformRefSlope_eq_diffTotal_div hmono]
  exact div_ne_zero (mul_ne_zero two_ne_zero hdt) (mul_ne_zero (by linarith) hw.ne')

@[simp] theorem nonuniformRefSlope_cellLeftEdge (dx : ℝ) (U : ℤ → ℝ) (i : ℤ) :
    nonuniformRefSlope (cellLeftEdge dx) U i = refSlope dx U i := by
  rw [nonuniformRefSlope_def, refSlope_def, nonuniformCellCenter_cellLeftEdge,
    nonuniformCellCenter_cellLeftEdge]

/-- Left one-sided slope $s_- = (U_i - U_{i-1}) / (x_i - x_{i-1})$. -/
noncomputable def nonuniformSlopeMinus (xEdge : ℤ → ℝ) (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  (U i - U (i - 1)) / (nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1))

/-- Left face bounding slope $s_{\mathrm{left}} = (U_i - U_{i-1}) / (x_i - x_{i-1/2})$. -/
noncomputable def nonuniformSlopeLeft (xEdge : ℤ → ℝ) (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  (U i - U (i - 1)) / (nonuniformCellCenter xEdge i - xEdge i)

/-- Right one-sided slope $s_+ = (U_{i+1} - U_i) / (x_{i+1} - x_i)$. -/
noncomputable def nonuniformSlopePlus (xEdge : ℤ → ℝ) (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  (U (i + 1) - U i) / (nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge i)

/-- Right face bounding slope $s_{\mathrm{right}} = (U_{i+1} - U_i) / (x_{i+1/2} - x_i)$. -/
noncomputable def nonuniformSlopeRight (xEdge : ℤ → ℝ) (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  (U (i + 1) - U i) / (xEdge (i + 1) - nonuniformCellCenter xEdge i)

theorem nonuniformSlopeMinus_def (xEdge : ℤ → ℝ) (U : ℤ → ℝ) (i : ℤ) :
    nonuniformSlopeMinus xEdge U i = (U i - U (i - 1)) /
      (nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1)) := rfl

theorem nonuniformSlopeLeft_def (xEdge : ℤ → ℝ) (U : ℤ → ℝ) (i : ℤ) :
    nonuniformSlopeLeft xEdge U i =
      (U i - U (i - 1)) / (nonuniformCellCenter xEdge i - xEdge i) := rfl

theorem nonuniformSlopePlus_def (xEdge : ℤ → ℝ) (U : ℤ → ℝ) (i : ℤ) :
    nonuniformSlopePlus xEdge U i = (U (i + 1) - U i) /
      (nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge i) := rfl

theorem nonuniformSlopeRight_def (xEdge : ℤ → ℝ) (U : ℤ → ℝ) (i : ℤ) :
    nonuniformSlopeRight xEdge U i =
      (U (i + 1) - U i) / (xEdge (i + 1) - nonuniformCellCenter xEdge i) := rfl

/-- Non-dimensional left slope $\phi_-(a, b, f) = \frac{2 + a + b}{1 + a} f$ (Eq. (30)). -/
noncomputable def nonuniformPhiMinus (a b f : ℝ) : ℝ := ((2 + a + b) / (1 + a)) * f

/-- Non-dimensional left bounding slope $\phi_{\mathrm{left}}(a, b, f) = (2 + a + b) f$. -/
def nonuniformPhiLeft (a b f : ℝ) : ℝ := (2 + a + b) * f

/-- Non-dimensional right slope $\phi_+(a, b, f) = \frac{2 + a + b}{1 + b} (1 - f)$ (Eq. (30)). -/
noncomputable def nonuniformPhiPlus (a b f : ℝ) : ℝ := ((2 + a + b) / (1 + b)) * (1 - f)

/-- Non-dimensional right bounding slope $\phi_{\mathrm{right}}(a, b, f) = (2 + a + b)(1 - f)$. -/
def nonuniformPhiRight (a b f : ℝ) : ℝ := (2 + a + b) * (1 - f)

theorem nonuniformPhiMinus_def (a b f : ℝ) :
    nonuniformPhiMinus a b f = ((2 + a + b) / (1 + a)) * f := rfl

theorem nonuniformPhiLeft_def (a b f : ℝ) :
    nonuniformPhiLeft a b f = (2 + a + b) * f := rfl

theorem nonuniformPhiPlus_def (a b f : ℝ) :
    nonuniformPhiPlus a b f = ((2 + a + b) / (1 + b)) * (1 - f) := rfl

theorem nonuniformPhiRight_def (a b f : ℝ) :
    nonuniformPhiRight a b f = (2 + a + b) * (1 - f) := rfl

/-- Eq. (30) non-dimensionalization $s_- / s_R = \phi_-(a, b, f)$. -/
theorem nonuniformSlopeMinus_div_refSlope {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {U : ℤ → ℝ} {i : ℤ} (hdt : diffTotal U i ≠ 0) :
    nonuniformSlopeMinus xEdge U i / nonuniformRefSlope xEdge U i =
      nonuniformPhiMinus (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i) := by
  have hw0 := (nonuniformCellWidth_pos_of_strictMono hmono i).ne'
  have ha := stretchLeft_pos hmono i; have hb := stretchRight_pos hmono i
  have hden : nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1) =
      ((1 + stretchLeft xEdge i) * nonuniformCellWidth xEdge i) / 2 := by
    rw [center_diff_minus, stretchLeft_def]; field_simp [hw0]; ring
  rw [nonuniformSlopeMinus_def, hden, ← diffMinus_def, nonuniformRefSlope_eq_diffTotal_div hmono,
    nonuniformPhiMinus_def, locIndicator_def]
  field_simp [hw0, hdt, (by linarith : 1 + stretchLeft xEdge i ≠ 0),
    (by linarith : 2 + stretchLeft xEdge i + stretchRight xEdge i ≠ 0)]

/-- Eq. (30) non-dimensionalization $s_{\mathrm{left}} / s_R = \phi_{\mathrm{left}}(a, b, f)$. -/
theorem nonuniformSlopeLeft_div_refSlope {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {U : ℤ → ℝ} {i : ℤ} (hdt : diffTotal U i ≠ 0) :
    nonuniformSlopeLeft xEdge U i / nonuniformRefSlope xEdge U i =
      nonuniformPhiLeft (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i) := by
  have hw0 := (nonuniformCellWidth_pos_of_strictMono hmono i).ne'
  have ha := stretchLeft_pos hmono i; have hb := stretchRight_pos hmono i
  rw [nonuniformSlopeLeft_def, nonuniformCellCenter_sub_left, ← diffMinus_def,
    nonuniformRefSlope_eq_diffTotal_div hmono, nonuniformPhiLeft_def, locIndicator_def]
  field_simp [hw0, hdt, (by linarith : 2 + stretchLeft xEdge i + stretchRight xEdge i ≠ 0)]

/-- Eq. (30) non-dimensionalization $s_+ / s_R = \phi_+(a, b, f)$. -/
theorem nonuniformSlopePlus_div_refSlope {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {U : ℤ → ℝ} {i : ℤ} (hdt : diffTotal U i ≠ 0) :
    nonuniformSlopePlus xEdge U i / nonuniformRefSlope xEdge U i =
      nonuniformPhiPlus (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i) := by
  have hw0 := (nonuniformCellWidth_pos_of_strictMono hmono i).ne'
  have ha := stretchLeft_pos hmono i; have hb := stretchRight_pos hmono i
  have hden : nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge i =
      ((1 + stretchRight xEdge i) * nonuniformCellWidth xEdge i) / 2 := by
    rw [center_diff_plus, stretchRight_def]; field_simp [hw0]
  rw [nonuniformSlopePlus_def, hden, ← diffPlus_def, nonuniformRefSlope_eq_diffTotal_div hmono,
    nonuniformPhiPlus_def, one_sub_locIndicator hdt]
  field_simp [hw0, hdt, (by linarith : 1 + stretchRight xEdge i ≠ 0),
    (by linarith : 2 + stretchLeft xEdge i + stretchRight xEdge i ≠ 0)]

/-- Eq. (30) non-dimensionalization $s_{\mathrm{right}} / s_R = \phi_{\mathrm{right}}(a, b, f)$. -/
theorem nonuniformSlopeRight_div_refSlope {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {U : ℤ → ℝ} {i : ℤ} (hdt : diffTotal U i ≠ 0) :
    nonuniformSlopeRight xEdge U i / nonuniformRefSlope xEdge U i =
      nonuniformPhiRight (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i) := by
  have hw0 := (nonuniformCellWidth_pos_of_strictMono hmono i).ne'
  have ha := stretchLeft_pos hmono i; have hb := stretchRight_pos hmono i
  rw [nonuniformSlopeRight_def, right_sub_nonuniformCellCenter, ← diffPlus_def,
    nonuniformRefSlope_eq_diffTotal_div hmono, nonuniformPhiRight_def, one_sub_locIndicator hdt]
  field_simp [hw0, hdt, (by linarith : 2 + stretchLeft xEdge i + stretchRight xEdge i ≠ 0)]

@[simp] theorem nonuniformPhiMinus_one_one (f : ℝ) : nonuniformPhiMinus 1 1 f = phiMinus f := by
  rw [nonuniformPhiMinus_def, phiMinus_def]; ring

@[simp] theorem nonuniformPhiLeft_one_one (f : ℝ) :
    nonuniformPhiLeft 1 1 f = phiLeftUniform f := by
  rw [nonuniformPhiLeft_def, phiLeftUniform_def]; ring

@[simp] theorem nonuniformPhiPlus_one_one (f : ℝ) : nonuniformPhiPlus 1 1 f = phiPlus f := by
  rw [nonuniformPhiPlus_def, phiPlus_def]; ring

@[simp] theorem nonuniformPhiRight_one_one (f : ℝ) :
    nonuniformPhiRight 1 1 f = phiRightUniform f := by
  rw [nonuniformPhiRight_def, phiRightUniform_def]; ring

/-- First crossover abscissa $f_1 = 1 / (2 + b)$ (Eq. (31)). -/
noncomputable def nonuniformF1 (b : ℝ) : ℝ := 1 / (2 + b)

/-- Second (affine-exactness) crossover abscissa $f_2 = (1 + a) / (2 + a + b)$ (Eq. (31)). -/
noncomputable def nonuniformF2 (a b : ℝ) : ℝ := (1 + a) / (2 + a + b)

/-- Third crossover abscissa $f_3 = (1 + a) / (2 + a)$ (Eq. (31)). -/
noncomputable def nonuniformF3 (a : ℝ) : ℝ := (1 + a) / (2 + a)

theorem nonuniformF1_def (b : ℝ) : nonuniformF1 b = 1 / (2 + b) := rfl
theorem nonuniformF2_def (a b : ℝ) : nonuniformF2 a b = (1 + a) / (2 + a + b) := rfl
theorem nonuniformF3_def (a : ℝ) : nonuniformF3 a = (1 + a) / (2 + a) := rfl

/-- Positivity $0 < f_1$ for $b > 0$. -/
theorem nonuniformF1_pos {b : ℝ} (hb : 0 < b) : 0 < nonuniformF1 b := by
  rw [nonuniformF1_def]; positivity

/-- Strict ordering $f_1 < f_2$ for $a, b > 0$. -/
theorem nonuniformF1_lt_nonuniformF2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    nonuniformF1 b < nonuniformF2 a b := by
  rw [nonuniformF1_def, nonuniformF2_def, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Strict ordering $f_2 < f_3$ for $a, b > 0$. -/
theorem nonuniformF2_lt_nonuniformF3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    nonuniformF2 a b < nonuniformF3 a := by
  rw [nonuniformF2_def, nonuniformF3_def, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Strict ordering $f_3 < 1$ for $a > 0$. -/
theorem nonuniformF3_lt_one {a : ℝ} (ha : 0 < a) : nonuniformF3 a < 1 := by
  rw [nonuniformF3_def, div_lt_one (by linarith)]; linarith

/-- Complement identity $1 - f_2(a, b) = (1 + b) / (2 + a + b)$. -/
theorem one_sub_nonuniformF2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - nonuniformF2 a b = (1 + b) / (2 + a + b) := by
  rw [nonuniformF2_def]; field_simp [(by linarith : 2 + a + b ≠ 0)]; ring

/-- Crossover identity at $f_1$: $\phi_{\mathrm{left}}(a, b, f_1) = \phi_+(a, b, f_1)$. -/
theorem nonuniformPhiLeft_f1_eq_phiPlus {b : ℝ} (a : ℝ) (hb : 0 < b) :
    nonuniformPhiLeft a b (nonuniformF1 b) = nonuniformPhiPlus a b (nonuniformF1 b) := by
  rw [nonuniformPhiLeft_def, nonuniformPhiPlus_def, nonuniformF1_def]
  field_simp [(by linarith : 2 + b ≠ 0), (by linarith : 1 + b ≠ 0)]; ring

/-- Crossover identity at $f_2$: $\phi_-(a, b, f_2) = 1$. -/
theorem nonuniformPhiMinus_f2_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    nonuniformPhiMinus a b (nonuniformF2 a b) = 1 := by
  rw [nonuniformPhiMinus_def, nonuniformF2_def]
  field_simp [(by linarith : 1 + a ≠ 0), (by linarith : 2 + a + b ≠ 0)]

/-- Crossover identity at $f_2$: $\phi_+(a, b, f_2) = 1$. -/
theorem nonuniformPhiPlus_f2_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    nonuniformPhiPlus a b (nonuniformF2 a b) = 1 := by
  rw [nonuniformPhiPlus_def, one_sub_nonuniformF2 ha hb]
  field_simp [(by linarith : 1 + b ≠ 0), (by linarith : 2 + a + b ≠ 0)]

/-- Crossover identity at $f_3$: $\phi_-(a, b, f_3) = \phi_{\mathrm{right}}(a, b, f_3)$. -/
theorem nonuniformPhiMinus_f3_eq_phiRight {a : ℝ} (b : ℝ) (ha : 0 < a) :
    nonuniformPhiMinus a b (nonuniformF3 a) = nonuniformPhiRight a b (nonuniformF3 a) := by
  rw [nonuniformPhiMinus_def, nonuniformPhiRight_def, nonuniformF3_def]
  field_simp [(by linarith : 1 + a ≠ 0), (by linarith : 2 + a ≠ 0)]; ring

@[simp] theorem nonuniformF1_one : nonuniformF1 1 = 1 / 3 := by rw [nonuniformF1_def]; norm_num
@[simp] theorem nonuniformF2_one_one : nonuniformF2 1 1 = 1 / 2 := by
  rw [nonuniformF2_def]; norm_num
@[simp] theorem nonuniformF3_one : nonuniformF3 1 = 2 / 3 := by rw [nonuniformF3_def]; norm_num

end StretchingAndSlopes

/-! ### Non-Uniform TVD, High-Resolution TVD (Conjecture 1), and Limited Slopes -/

section NonuniformTVD

/-- Non-uniform TVD region predicate in the $(\phi, f)$ plane:
$0 \le \phi(f) \le \min((2 + a + b)f, (2 + a + b)(1 - f))$ on $[0, 1]$, and $0$ outside. -/
def IsNonuniformTVD (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ f ∈ Set.Icc (0 : ℝ) 1,
    0 ≤ φ f ∧ φ f ≤ min (nonuniformPhiLeft a b f) (nonuniformPhiRight a b f)) ∧
    (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0)

theorem isNonuniformTVD_def (a b : ℝ) (φ : ℝ → ℝ) : IsNonuniformTVD a b φ ↔
    (∀ f ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ φ f ∧ φ f ≤ min (nonuniformPhiLeft a b f) (nonuniformPhiRight a b f)) ∧
      (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0) := Iff.rfl

@[simp, grind =] theorem isNonuniformTVD_iff (a b : ℝ) (φ : ℝ → ℝ) : IsNonuniformTVD a b φ ↔
    (∀ f ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ φ f ∧ φ f ≤ min (nonuniformPhiLeft a b f) (nonuniformPhiRight a b f)) ∧
      (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0) := Iff.rfl

theorem isNonuniformTVD_one_one_iff (φ : ℝ → ℝ) : IsNonuniformTVD 1 1 φ ↔ IsUniformTVD φ := by
  simp only [isNonuniformTVD_def, isUniformTVD_def, nonuniformPhiLeft_one_one,
    nonuniformPhiRight_one_one, phiLeftUniform_def, phiRightUniform_def]

namespace IsNonuniformTVD

/-- Any non-uniform TVD limiter vanishes at $f = 0$. -/
theorem apply_zero {a b : ℝ} {φ : ℝ → ℝ} (hφ : IsNonuniformTVD a b φ) : φ 0 = 0 := by
  have h0 := hφ.1 0 ⟨le_rfl, zero_le_one⟩
  have hle : min (nonuniformPhiLeft a b 0) (nonuniformPhiRight a b 0) ≤ 0 :=
    (min_le_left _ _).trans (by rw [nonuniformPhiLeft_def]; ring_nf; rfl)
  linarith

/-- Any non-uniform TVD limiter vanishes at $f = 1$. -/
theorem apply_one {a b : ℝ} {φ : ℝ → ℝ} (hφ : IsNonuniformTVD a b φ) : φ 1 = 0 := by
  have h1 := hφ.1 1 ⟨zero_le_one, le_rfl⟩
  have hle : min (nonuniformPhiLeft a b 1) (nonuniformPhiRight a b 1) ≤ 0 :=
    (min_le_right _ _).trans (by rw [nonuniformPhiRight_def]; ring_nf; rfl)
  linarith

/-- Any non-uniform TVD limiter is everywhere nonnegative. -/
theorem apply_nonneg {a b : ℝ} {φ : ℝ → ℝ} (hφ : IsNonuniformTVD a b φ) (f : ℝ) : 0 ≤ φ f := by
  by_cases hf : f ∈ Set.Icc (0 : ℝ) 1
  · exact (hφ.1 f hf).1
  · rw [hφ.2 f hf]

end IsNonuniformTVD

/-- Graphical edge-value equivalence for non-uniform TVD limiters. -/
theorem isNonuniformTVD_edgeValues_iff {xEdge : ℤ → ℝ} (hmono_grid : StrictMono xEdge)
    (φ : ℝ → ℝ) {U : ℤ → ℝ} {i : ℤ}
    (hmono : (U (i - 1) ≤ U i ∧ U i ≤ U (i + 1)) ∨
      (U (i + 1) ≤ U i ∧ U i ≤ U (i - 1)))
    (hdt : diffTotal U i ≠ 0) :
    let a := stretchLeft xEdge i; let b := stretchRight xEdge i
    let dx := nonuniformCellWidth xEdge i
    let s := φ (locIndicator U i) * nonuniformRefSlope xEdge U i
    (0 ≤ s * diffTotal U i ∧
      U i - (dx / 2) * s ∈ Set.uIcc (U (i - 1)) (U i) ∧
      U i + (dx / 2) * s ∈ Set.uIcc (U i) (U (i + 1))) ↔
      (0 ≤ φ (locIndicator U i) ∧
        φ (locIndicator U i) ≤
          min (nonuniformPhiLeft a b (locIndicator U i))
            (nonuniformPhiRight a b (locIndicator U i))) := by
  intro a b dx s
  have ha := stretchLeft_pos hmono_grid i; have hb := stretchRight_pos hmono_grid i
  have hdx := nonuniformCellWidth_pos_of_strictMono hmono_grid i
  have h2ab : 0 < 2 + a + b := by linarith
  have hdx0 : dx ≠ 0 := hdx.ne'
  have hs_mul : (dx / 2) * s = (φ (locIndicator U i) / (2 + a + b)) * diffTotal U i := by
    dsimp only [s]; rw [nonuniformRefSlope_eq_diffTotal_div hmono_grid]
    change (dx / 2) * (φ (locIndicator U i) * (2 * diffTotal U i / ((2 + a + b) * dx))) = _
    field_simp [hdx0, h2ab.ne']
  have hs_dt : s * diffTotal U i =
      φ (locIndicator U i) * (2 * (diffTotal U i * diffTotal U i) / ((2 + a + b) * dx)) := by
    dsimp only [s]; rw [nonuniformRefSlope_eq_diffTotal_div hmono_grid]
    change φ (locIndicator U i) * (2 * diffTotal U i / ((2 + a + b) * dx)) * diffTotal U i = _
    ring
  have hsign_iff : 0 ≤ s * diffTotal U i ↔ 0 ≤ φ (locIndicator U i) := by
    rw [hs_dt]; exact mul_nonneg_iff_of_pos_right
      (div_pos (mul_pos two_pos (mul_self_pos.mpr hdt)) (mul_pos h2ab hdx))
  have hm_eq : U i - U (i - 1) = locIndicator U i * diffTotal U i := by
    rw [← diffMinus_def, locIndicator_def, div_mul_cancel₀ _ hdt]
  have hp_eq : U (i + 1) - U i = (1 - locIndicator U i) * diffTotal U i := by
    rw [← diffPlus_def, one_sub_locIndicator hdt, div_mul_cancel₀ _ hdt]
  rw [nonuniformPhiLeft_def, nonuniformPhiRight_def]
  rcases hmono with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hdt_pos : 0 < diffTotal U i := lt_of_le_of_ne (by rw [diffTotal_eq_sub]; linarith) hdt.symm
    rw [Set.uIcc_of_le h1, Set.uIcc_of_le h2, Set.mem_Icc, Set.mem_Icc, hs_mul, hsign_iff]
    constructor
    · rintro ⟨hφ0, ⟨hl1, _⟩, ⟨_, hr2⟩⟩
      refine ⟨hφ0, le_min ?_ ?_⟩
      · have hle : (φ (locIndicator U i) / (2 + a + b)) * diffTotal U i ≤
            locIndicator U i * diffTotal U i := by linarith [hm_eq]
        exact ((div_le_iff₀ h2ab).mp ((mul_le_mul_iff_left₀ hdt_pos).mp hle)).trans_eq (by ring)
      · have hle : (φ (locIndicator U i) / (2 + a + b)) * diffTotal U i ≤
            (1 - locIndicator U i) * diffTotal U i := by linarith [hp_eq]
        exact ((div_le_iff₀ h2ab).mp ((mul_le_mul_iff_left₀ hdt_pos).mp hle)).trans_eq (by ring)
    · rintro ⟨hφ0, hφ_min⟩
      have hφL := hφ_min.trans (min_le_left _ _); have hφR := hφ_min.trans (min_le_right _ _)
      have hd_nn : 0 ≤ (φ (locIndicator U i) / (2 + a + b)) * diffTotal U i :=
        mul_nonneg (div_nonneg hφ0 h2ab.le) hdt_pos.le
      have hdl : (φ (locIndicator U i) / (2 + a + b)) * diffTotal U i ≤ U i - U (i - 1) := by
        rw [hm_eq]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h2ab).mpr (by linarith)) hdt_pos.le
      have hdr : (φ (locIndicator U i) / (2 + a + b)) * diffTotal U i ≤ U (i + 1) - U i := by
        rw [hp_eq]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h2ab).mpr (by linarith)) hdt_pos.le
      exact ⟨hφ0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hdt_neg : diffTotal U i < 0 := lt_of_le_of_ne (by rw [diffTotal_eq_sub]; linarith) hdt
    rw [Set.uIcc_of_ge h2, Set.uIcc_of_ge h1, Set.mem_Icc, Set.mem_Icc, hs_mul, hsign_iff]
    constructor
    · rintro ⟨hφ0, ⟨_, hl2⟩, ⟨hr1, _⟩⟩
      refine ⟨hφ0, le_min ?_ ?_⟩
      · have hle : locIndicator U i * diffTotal U i ≤
            (φ (locIndicator U i) / (2 + a + b)) * diffTotal U i := by linarith [hm_eq]
        have h1' : φ (locIndicator U i) / (2 + a + b) ≤ locIndicator U i := by nlinarith
        exact ((div_le_iff₀ h2ab).mp h1').trans_eq (by ring)
      · have hle : (1 - locIndicator U i) * diffTotal U i ≤
            (φ (locIndicator U i) / (2 + a + b)) * diffTotal U i := by linarith [hp_eq]
        have h1' : φ (locIndicator U i) / (2 + a + b) ≤ 1 - locIndicator U i := by nlinarith
        exact ((div_le_iff₀ h2ab).mp h1').trans_eq (by ring)
    · rintro ⟨hφ0, hφ_min⟩
      have hφL := hφ_min.trans (min_le_left _ _); have hφR := hφ_min.trans (min_le_right _ _)
      have hd_np : (φ (locIndicator U i) / (2 + a + b)) * diffTotal U i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hφ0 h2ab.le) hdt_neg.le
      have hdl : U i - U (i - 1) ≤ (φ (locIndicator U i) / (2 + a + b)) * diffTotal U i := by
        rw [hm_eq]
        exact mul_le_mul_of_nonpos_right ((div_le_iff₀ h2ab).mpr (by linarith)) hdt_neg.le
      have hdr : U (i + 1) - U i ≤ (φ (locIndicator U i) / (2 + a + b)) * diffTotal U i := by
        rw [hp_eq]
        exact mul_le_mul_of_nonpos_right ((div_le_iff₀ h2ab).mpr (by linarith)) hdt_neg.le
      exact ⟨hφ0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Lower boundary of the non-uniform high-resolution TVD region (Conjecture 1). -/
noncomputable def nonuniformHighResLower (a b f : ℝ) : ℝ :=
  min (nonuniformPhiMinus a b f) (nonuniformPhiPlus a b f)

/-- Upper boundary of the non-uniform high-resolution TVD region (Conjecture 1). -/
noncomputable def nonuniformHighResUpper (a b f : ℝ) : ℝ :=
  max (min (nonuniformPhiLeft a b f) (nonuniformPhiPlus a b f))
    (min (nonuniformPhiMinus a b f) (nonuniformPhiRight a b f))

theorem nonuniformHighResLower_def (a b f : ℝ) :
    nonuniformHighResLower a b f = min (nonuniformPhiMinus a b f) (nonuniformPhiPlus a b f) := rfl

theorem nonuniformHighResUpper_def (a b f : ℝ) :
    nonuniformHighResUpper a b f =
      max (min (nonuniformPhiLeft a b f) (nonuniformPhiPlus a b f))
        (min (nonuniformPhiMinus a b f) (nonuniformPhiRight a b f)) := rfl

@[simp] theorem nonuniformHighResLower_one_one (f : ℝ) :
    nonuniformHighResLower 1 1 f = uniformHighResLower f := by
  rw [nonuniformHighResLower_def, uniformHighResLower_def, nonuniformPhiMinus_one_one,
    nonuniformPhiPlus_one_one]

@[simp] theorem nonuniformHighResUpper_one_one (f : ℝ) :
    nonuniformHighResUpper 1 1 f = uniformHighResUpper f := by
  rw [nonuniformHighResUpper_def, uniformHighResUpper_def, nonuniformPhiLeft_one_one,
    nonuniformPhiPlus_one_one, nonuniformPhiMinus_one_one, nonuniformPhiRight_one_one]

private lemma phiMinus_le_phiPlus_iff {a b f : ℝ} (ha : 0 < a) (hb : 0 < b) :
    nonuniformPhiMinus a b f ≤ nonuniformPhiPlus a b f ↔ f ≤ nonuniformF2 a b := by
  rw [nonuniformPhiMinus_def, nonuniformPhiPlus_def, nonuniformF2_def]
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have h2ab : 0 < 2 + a + b := by linarith
  calc ((2 + a + b) / (1 + a)) * f ≤ ((2 + a + b) / (1 + b)) * (1 - f)
      ↔ f / (1 + a) ≤ (1 - f) / (1 + b) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc,
          mul_le_mul_iff_right₀ h2ab]
    _ ↔ f * (1 + b) ≤ (1 - f) * (1 + a) := div_le_div_iff₀ h1a h1b
    _ ↔ f * (2 + a + b) ≤ 1 + a := by constructor <;> intro h <;> linarith
    _ ↔ f ≤ (1 + a) / (2 + a + b) := (le_div_iff₀ h2ab).symm

private lemma phiLeft_le_phiPlus_iff {a b f : ℝ} (ha : 0 < a) (hb : 0 < b) :
    nonuniformPhiLeft a b f ≤ nonuniformPhiPlus a b f ↔ f ≤ nonuniformF1 b := by
  rw [nonuniformPhiLeft_def, nonuniformPhiPlus_def, nonuniformF1_def]
  have h1b : 0 < 1 + b := by linarith
  have h2b : 0 < 2 + b := by linarith
  have h2ab : 0 < 2 + a + b := by linarith
  calc (2 + a + b) * f ≤ ((2 + a + b) / (1 + b)) * (1 - f)
      ↔ f ≤ (1 - f) / (1 + b) := by
        rw [div_mul_eq_mul_div, mul_div_assoc, mul_le_mul_iff_right₀ h2ab]
    _ ↔ f * (1 + b) ≤ 1 - f := le_div_iff₀ h1b
    _ ↔ f * (2 + b) ≤ 1 := by constructor <;> intro h <;> linarith
    _ ↔ f ≤ 1 / (2 + b) := (le_div_iff₀ h2b).symm

private lemma phiMinus_le_phiRight_iff {a b f : ℝ} (ha : 0 < a) (hb : 0 < b) :
    nonuniformPhiMinus a b f ≤ nonuniformPhiRight a b f ↔ f ≤ nonuniformF3 a := by
  rw [nonuniformPhiMinus_def, nonuniformPhiRight_def, nonuniformF3_def]
  have h1a : 0 < 1 + a := by linarith
  have h2a : 0 < 2 + a := by linarith
  have h2ab : 0 < 2 + a + b := by linarith
  calc ((2 + a + b) / (1 + a)) * f ≤ (2 + a + b) * (1 - f)
      ↔ f / (1 + a) ≤ 1 - f := by
        rw [div_mul_eq_mul_div, mul_div_assoc, mul_le_mul_iff_right₀ h2ab]
    _ ↔ f ≤ (1 - f) * (1 + a) := div_le_iff₀ h1a
    _ ↔ f * (2 + a) ≤ 1 + a := by constructor <;> intro h <;> linarith
    _ ↔ f ≤ (1 + a) / (2 + a) := (le_div_iff₀ h2a).symm

private lemma phiMinus_le_phiLeft {a b f : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : 0 ≤ f) :
    nonuniformPhiMinus a b f ≤ nonuniformPhiLeft a b f := by
  rw [nonuniformPhiMinus_def, nonuniformPhiLeft_def, div_mul_eq_mul_div, mul_comm (2 + a + b) f]
  exact div_le_self (mul_nonneg hf (by linarith)) (by linarith)

private lemma phiPlus_le_phiRight {a b f : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : f ≤ 1) :
    nonuniformPhiPlus a b f ≤ nonuniformPhiRight a b f := by
  rw [nonuniformPhiPlus_def, nonuniformPhiRight_def]
  exact mul_le_mul_of_nonneg_right (div_le_self (by linarith) (by linarith)) (sub_nonneg.mpr hf)

/-- Piecewise evaluation of `nonuniformHighResLower` split at $f_2$. -/
theorem nonuniformHighResLower_eq_piecewise {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ) :
    nonuniformHighResLower a b f =
      if f ≤ nonuniformF2 a b then nonuniformPhiMinus a b f else nonuniformPhiPlus a b f := by
  rw [nonuniformHighResLower_def]; split_ifs with h
  · exact min_eq_left ((phiMinus_le_phiPlus_iff ha hb).mpr h)
  · exact min_eq_right (le_of_not_ge fun h' ↦ h ((phiMinus_le_phiPlus_iff ha hb).mp h'))

/-- Piecewise evaluation of `nonuniformHighResUpper` on $[0, 1]$ across $f_1, f_2, f_3$. -/
theorem nonuniformHighResUpper_eq_piecewise {a b f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    nonuniformHighResUpper a b f =
      if f ≤ nonuniformF1 b then nonuniformPhiLeft a b f
      else if f ≤ nonuniformF2 a b then nonuniformPhiPlus a b f
      else if f ≤ nonuniformF3 a then nonuniformPhiMinus a b f
      else nonuniformPhiRight a b f := by
  rw [Set.mem_Icc] at hf
  have h12 := nonuniformF1_lt_nonuniformF2 ha hb; have h23 := nonuniformF2_lt_nonuniformF3 ha hb
  rw [nonuniformHighResUpper_def]; split_ifs with h1 h2 h3
  · rw [min_eq_left ((phiLeft_le_phiPlus_iff ha hb).mpr h1),
      min_eq_left ((phiMinus_le_phiRight_iff ha hb).mpr (by linarith))]
    exact max_eq_left (phiMinus_le_phiLeft ha hb hf.1)
  · rw [min_eq_right (le_of_not_ge fun h' ↦ h1 ((phiLeft_le_phiPlus_iff ha hb).mp h')),
      min_eq_left ((phiMinus_le_phiRight_iff ha hb).mpr (by linarith))]
    exact max_eq_left ((phiMinus_le_phiPlus_iff ha hb).mpr h2)
  · rw [min_eq_right (le_of_not_ge fun h' ↦ h1 ((phiLeft_le_phiPlus_iff ha hb).mp h')),
      min_eq_left ((phiMinus_le_phiRight_iff ha hb).mpr h3)]
    exact max_eq_right (le_of_not_ge fun h' ↦ h2 ((phiMinus_le_phiPlus_iff ha hb).mp h'))
  · rw [min_eq_right (le_of_not_ge fun h' ↦ h1 ((phiLeft_le_phiPlus_iff ha hb).mp h')),
      min_eq_right (le_of_not_ge fun h' ↦ h3 ((phiMinus_le_phiRight_iff ha hb).mp h'))]
    exact max_eq_right (phiPlus_le_phiRight ha hb hf.2)

/-- Lower boundary lies below upper boundary on $[0, 1]$ for $a, b > 0$. -/
theorem nonuniformHighResLower_le_upper {a b f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    nonuniformHighResLower a b f ≤ nonuniformHighResUpper a b f := by
  rw [nonuniformHighResLower_eq_piecewise ha hb, nonuniformHighResUpper_eq_piecewise ha hb hf]
  have h12 := nonuniformF1_lt_nonuniformF2 ha hb; have h23 := nonuniformF2_lt_nonuniformF3 ha hb
  rcases le_or_gt f (nonuniformF1 b) with h1 | h1
  · have h2 : f ≤ nonuniformF2 a b := by linarith
    simp only [h1, h2, ↓reduceIte]; exact phiMinus_le_phiLeft ha hb hf.1
  · rcases le_or_gt f (nonuniformF2 a b) with h2 | h2
    · simp only [not_le.mpr h1, h2, ↓reduceIte]; exact (phiMinus_le_phiPlus_iff ha hb).mpr h2
    · rcases le_or_gt f (nonuniformF3 a) with h3 | h3
      · have h1' : ¬ f ≤ nonuniformF1 b := by linarith
        simp only [h1', not_le.mpr h2, h3, ↓reduceIte]
        exact le_of_not_ge fun h' ↦ not_le.mpr h2 ((phiMinus_le_phiPlus_iff ha hb).mp h')
      · have h1' : ¬ f ≤ nonuniformF1 b := by linarith
        have h2' : ¬ f ≤ nonuniformF2 a b := by linarith
        simp only [h1', h2', not_le.mpr h3, ↓reduceIte]; exact phiPlus_le_phiRight ha hb hf.2

/-- Conjecture 1 order-statistic characterization: on $f \in [0, 1]$ with $a, b > 0$,
`nonuniformHighResLower a b f` and `nonuniformHighResUpper a b f` are the two smallest of the
four non-dimensional bounding slopes. -/
theorem nonuniformHighRes_eq_two_smallest {a b f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    let slopes := [nonuniformPhiMinus a b f, nonuniformPhiLeft a b f,
      nonuniformPhiPlus a b f, nonuniformPhiRight a b f]
    (nonuniformHighResLower a b f ∈ slopes ∧ ∀ s ∈ slopes, nonuniformHighResLower a b f ≤ s) ∧
      (nonuniformHighResUpper a b f ∈ slopes ∧
        ∃ s₃ s₄ : ℝ,
          nonuniformHighResLower a b f ≤ nonuniformHighResUpper a b f ∧
          nonuniformHighResUpper a b f ≤ s₃ ∧
          s₃ ≤ s₄ ∧
          slopes.Perm [nonuniformHighResLower a b f, nonuniformHighResUpper a b f, s₃, s₄]) := by
  intro slopes
  have h12 := nonuniformF1_lt_nonuniformF2 ha hb; have h23 := nonuniformF2_lt_nonuniformF3 ha hb
  have hlo := nonuniformHighResLower_eq_piecewise ha hb f
  have hhi := nonuniformHighResUpper_eq_piecewise ha hb hf
  rw [Set.mem_Icc] at hf
  have hsort : ∃ s₃ s₄ : ℝ,
      nonuniformHighResLower a b f ≤ nonuniformHighResUpper a b f ∧
      nonuniformHighResUpper a b f ≤ s₃ ∧ s₃ ≤ s₄ ∧
      slopes.Perm [nonuniformHighResLower a b f, nonuniformHighResUpper a b f, s₃, s₄] := by
    dsimp only [slopes]; rw [hlo, hhi]
    rcases le_or_gt f (nonuniformF1 b) with h1 | h1
    · have h2 : f ≤ nonuniformF2 a b := by linarith
      simp only [h1, h2, ↓reduceIte]
      exact ⟨nonuniformPhiPlus a b f, nonuniformPhiRight a b f, phiMinus_le_phiLeft ha hb hf.1,
        (phiLeft_le_phiPlus_iff ha hb).mpr h1, phiPlus_le_phiRight ha hb hf.2, List.Perm.refl _⟩
    · rcases le_or_gt f (nonuniformF2 a b) with h2 | h2
      · simp only [not_le.mpr h1, h2, ↓reduceIte]
        have hpl : nonuniformPhiPlus a b f ≤ nonuniformPhiLeft a b f :=
          le_of_not_ge fun h' ↦ not_le.mpr h1 ((phiLeft_le_phiPlus_iff ha hb).mp h')
        rcases le_total (nonuniformPhiLeft a b f) (nonuniformPhiRight a b f) with hlr | hlr
        · exact ⟨nonuniformPhiLeft a b f, nonuniformPhiRight a b f,
            (phiMinus_le_phiPlus_iff ha hb).mpr h2, hpl, hlr, (List.Perm.swap _ _ _).cons _⟩
        · refine ⟨nonuniformPhiRight a b f, nonuniformPhiLeft a b f,
            (phiMinus_le_phiPlus_iff ha hb).mpr h2, phiPlus_le_phiRight ha hb hf.2, hlr, ?_⟩
          exact ((List.Perm.swap _ _ _).trans
            ((List.Perm.swap _ _ _).cons _)).cons _
      · rcases le_or_gt f (nonuniformF3 a) with h3 | h3
        · have h1' : ¬ f ≤ nonuniformF1 b := by linarith
          simp only [h1', not_le.mpr h2, h3, ↓reduceIte]
          have hpm : nonuniformPhiPlus a b f ≤ nonuniformPhiMinus a b f :=
            le_of_not_ge fun h' ↦ not_le.mpr h2 ((phiMinus_le_phiPlus_iff ha hb).mp h')
          rcases le_total (nonuniformPhiLeft a b f) (nonuniformPhiRight a b f) with hlr | hlr
          · refine ⟨nonuniformPhiLeft a b f, nonuniformPhiRight a b f, hpm,
              phiMinus_le_phiLeft ha hb hf.1, hlr, ?_⟩
            exact ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
          · refine ⟨nonuniformPhiRight a b f, nonuniformPhiLeft a b f, hpm,
              (phiMinus_le_phiRight_iff ha hb).mpr h3, hlr, ?_⟩
            exact (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _])).trans
              ((List.Perm.swap _ _ _).cons _)
        · have h1' : ¬ f ≤ nonuniformF1 b := by linarith
          have h2' : ¬ f ≤ nonuniformF2 a b := by linarith
          simp only [h1', h2', not_le.mpr h3, ↓reduceIte]
          exact ⟨nonuniformPhiMinus a b f, nonuniformPhiLeft a b f, phiPlus_le_phiRight ha hb hf.2,
            le_of_not_ge fun h' ↦ not_le.mpr h3 ((phiMinus_le_phiRight_iff ha hb).mp h'),
            phiMinus_le_phiLeft ha hb hf.1,
            List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _])⟩
  obtain ⟨s₃, s₄, h12', h23', h34', hperm⟩ := hsort
  refine ⟨⟨hperm.mem_iff.mpr List.mem_cons_self, fun s hs ↦ ?_⟩,
    ⟨hperm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self), s₃, s₄, h12', h23', h34',
      hperm⟩⟩
  have hs' := hperm.mem_iff.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl | rfl | rfl <;> linarith

/-- Non-uniform high-resolution TVD region predicate (Conjecture 1). -/
def IsNonuniformHighResTVD (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ f ∈ Set.Icc (0 : ℝ) 1,
    nonuniformHighResLower a b f ≤ φ f ∧ φ f ≤ nonuniformHighResUpper a b f) ∧
    (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0)

theorem isNonuniformHighResTVD_def (a b : ℝ) (φ : ℝ → ℝ) : IsNonuniformHighResTVD a b φ ↔
    (∀ f ∈ Set.Icc (0 : ℝ) 1,
      nonuniformHighResLower a b f ≤ φ f ∧ φ f ≤ nonuniformHighResUpper a b f) ∧
      (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0) := Iff.rfl

@[simp, grind =] theorem isNonuniformHighResTVD_iff (a b : ℝ) (φ : ℝ → ℝ) :
    IsNonuniformHighResTVD a b φ ↔
      (∀ f ∈ Set.Icc (0 : ℝ) 1,
        nonuniformHighResLower a b f ≤ φ f ∧ φ f ≤ nonuniformHighResUpper a b f) ∧
        (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0) := Iff.rfl

theorem isNonuniformHighResTVD_one_one_iff (φ : ℝ → ℝ) :
    IsNonuniformHighResTVD 1 1 φ ↔ IsUniformHighResTVD φ := by
  simp only [isNonuniformHighResTVD_def, isUniformHighResTVD_def,
    nonuniformHighResLower_one_one, nonuniformHighResUpper_one_one]

namespace IsNonuniformHighResTVD

/-- Every non-uniform high-resolution TVD limiter is a non-uniform TVD limiter. -/
theorem isNonuniformTVD {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {φ : ℝ → ℝ}
    (hφ : IsNonuniformHighResTVD a b φ) : IsNonuniformTVD a b φ := by
  refine ⟨fun f hf ↦ ?_, hφ.2⟩
  obtain ⟨hlo, hhi⟩ := hφ.1 f hf; rw [Set.mem_Icc] at hf
  have h0 : 0 ≤ nonuniformHighResLower a b f := by
    rw [nonuniformHighResLower_def, nonuniformPhiMinus_def, nonuniformPhiPlus_def]
    exact le_min (mul_nonneg (div_nonneg (by linarith) (by linarith)) hf.1)
      (mul_nonneg (div_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hf.2))
  have hub : nonuniformHighResUpper a b f ≤
      min (nonuniformPhiLeft a b f) (nonuniformPhiRight a b f) := by
    rw [nonuniformHighResUpper_eq_piecewise ha hb hf]
    have h12 := nonuniformF1_lt_nonuniformF2 ha hb; have h23 := nonuniformF2_lt_nonuniformF3 ha hb
    split_ifs with h1 h2 h3
    · exact le_min le_rfl (le_trans ((phiLeft_le_phiPlus_iff ha hb).mpr h1)
        (phiPlus_le_phiRight ha hb hf.2))
    · have hpl : nonuniformPhiPlus a b f ≤ nonuniformPhiLeft a b f :=
        le_of_not_ge fun h' ↦ h1 ((phiLeft_le_phiPlus_iff ha hb).mp h')
      exact le_min hpl (phiPlus_le_phiRight ha hb hf.2)
    · exact le_min (phiMinus_le_phiLeft ha hb hf.1) ((phiMinus_le_phiRight_iff ha hb).mpr h3)
    · have hrm : nonuniformPhiRight a b f ≤ nonuniformPhiMinus a b f :=
        le_of_not_ge fun h' ↦ h3 ((phiMinus_le_phiRight_iff ha hb).mp h')
      exact le_min (le_trans hrm (phiMinus_le_phiLeft ha hb hf.1)) le_rfl
  exact ⟨h0.trans hlo, hhi.trans hub⟩

/-- Every non-uniform high-resolution TVD limiter satisfies $\phi(f_2) = 1$. -/
theorem apply_f2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {φ : ℝ → ℝ}
    (hφ : IsNonuniformHighResTVD a b φ) : φ (nonuniformF2 a b) = 1 := by
  have hmem : nonuniformF2 a b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (nonuniformF1_pos hb).le (nonuniformF1_lt_nonuniformF2 ha hb).le,
      le_trans (nonuniformF2_lt_nonuniformF3 ha hb).le (nonuniformF3_lt_one ha).le⟩
  obtain ⟨hlo, hhi⟩ := hφ.1 (nonuniformF2 a b) hmem
  have hlo1 : nonuniformHighResLower a b (nonuniformF2 a b) = 1 := by
    rw [nonuniformHighResLower_eq_piecewise ha hb]
    simp only [le_refl, ↓reduceIte, nonuniformPhiMinus_f2_eq_one ha hb]
  have hhi1 : nonuniformHighResUpper a b (nonuniformF2 a b) = 1 := by
    rw [nonuniformHighResUpper_eq_piecewise ha hb hmem]
    simp only [not_le.mpr (nonuniformF1_lt_nonuniformF2 ha hb), le_refl, ↓reduceIte,
      nonuniformPhiPlus_f2_eq_one ha hb]
  linarith

/-- Any non-uniform high-resolution TVD limiter vanishes at $f = 0$. -/
theorem apply_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {φ : ℝ → ℝ}
    (hφ : IsNonuniformHighResTVD a b φ) : φ 0 = 0 := (hφ.isNonuniformTVD ha hb).apply_zero

/-- Any non-uniform high-resolution TVD limiter vanishes at $f = 1$. -/
theorem apply_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {φ : ℝ → ℝ}
    (hφ : IsNonuniformHighResTVD a b φ) : φ 1 = 0 := (hφ.isNonuniformTVD ha hb).apply_one

/-- Any non-uniform high-resolution TVD limiter is everywhere nonnegative. -/
theorem apply_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {φ : ℝ → ℝ}
    (hφ : IsNonuniformHighResTVD a b φ) (f : ℝ) : 0 ≤ φ f :=
  (hφ.isNonuniformTVD ha hb).apply_nonneg f

end IsNonuniformHighResTVD

/-- Physical limited slope $s = \phi(f) s_R$ on non-uniform grid `xEdge`, returning `0` at any
local extremum or flat stencil ($\Delta_- \Delta_+ \le 0$). -/
noncomputable def limitedSlopeNonuniform (xEdge : ℤ → ℝ) (φ : ℝ → ℝ) (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  if diffMinus U i * diffPlus U i ≤ 0 then 0
  else φ (locIndicator U i) * nonuniformRefSlope xEdge U i

theorem limitedSlopeNonuniform_def (xEdge : ℤ → ℝ) (φ : ℝ → ℝ) (U : ℤ → ℝ) (i : ℤ) :
    limitedSlopeNonuniform xEdge φ U i =
      if diffMinus U i * diffPlus U i ≤ 0 then 0
      else φ (locIndicator U i) * nonuniformRefSlope xEdge U i := rfl

@[simp] theorem limitedSlopeNonuniform_const (xEdge : ℤ → ℝ) (φ : ℝ → ℝ) (c : ℝ) (i : ℤ) :
    limitedSlopeNonuniform xEdge φ (fun _ ↦ c) i = 0 := by simp [limitedSlopeNonuniform_def]

/-- `limitedSlopeNonuniform` vanishes whenever $\Delta_- \Delta_+ \le 0$. -/
theorem limitedSlopeNonuniform_eq_zero_of_mul_nonpos (xEdge : ℤ → ℝ) (φ : ℝ → ℝ)
    {U : ℤ → ℝ} {i : ℤ} (h : diffMinus U i * diffPlus U i ≤ 0) :
    limitedSlopeNonuniform xEdge φ U i = 0 := by rw [limitedSlopeNonuniform_def]; split_ifs; rfl

/-- `limitedSlopeNonuniform` vanishes at any local extremum. -/
theorem limitedSlopeNonuniform_eq_zero_of_extremum (xEdge : ℤ → ℝ) (φ : ℝ → ℝ)
    {U : ℤ → ℝ} {i : ℤ}
    (hext : (U (i - 1) ≤ U i ∧ U (i + 1) ≤ U i) ∨ (U i ≤ U (i - 1) ∧ U i ≤ U (i + 1))) :
    limitedSlopeNonuniform xEdge φ U i = 0 := by
  apply limitedSlopeNonuniform_eq_zero_of_mul_nonpos
  rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sub_nonneg.mpr h2)

/-- Affine exactness on a non-uniform mesh: if $\phi(f_2) = 1$, then `limitedSlopeNonuniform`
recovers $m$ on $U_j = m x_j + c$. -/
theorem limitedSlopeNonuniform_affine_of_apply_f2 {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {φ : ℝ → ℝ} (i : ℤ)
    (hf2 : φ (nonuniformF2 (stretchLeft xEdge i) (stretchRight xEdge i)) = 1) (m c : ℝ) :
    limitedSlopeNonuniform xEdge φ (fun j ↦ m * nonuniformCellCenter xEdge j + c) i = m := by
  let U : ℤ → ℝ := fun j ↦ m * nonuniformCellCenter xEdge j + c
  have hcm := nonuniformCellCenter_strictMono hmono
  have hdm_pos : 0 < nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1) :=
    sub_pos.mpr (hcm (sub_lt_self i one_pos))
  have hdp_pos : 0 < nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge i :=
    sub_pos.mpr (hcm (lt_add_one i))
  have hm_eq : diffMinus U i =
      m * (nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1)) := by
    rw [diffMinus_def]; dsimp only [U]; ring
  have hp_eq : diffPlus U i =
      m * (nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge i) := by
    rw [diffPlus_def]; dsimp only [U]; ring
  rcases eq_or_ne m 0 with rfl | hm0
  · exact limitedSlopeNonuniform_eq_zero_of_mul_nonpos xEdge φ (by rw [hm_eq, hp_eq]; norm_num)
  · have hmul_pos : 0 < diffMinus U i * diffPlus U i := by
      rw [hm_eq, hp_eq, mul_mul_mul_comm]
      exact mul_pos (mul_self_pos.mpr hm0) (mul_pos hdm_pos hdp_pos)
    have hdt_eq : diffTotal U i =
        m * (nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge (i - 1)) := by
      rw [diffTotal_def, hm_eq, hp_eq]; ring
    have hw0 := (nonuniformCellWidth_pos_of_strictMono hmono i).ne'
    have ha := stretchLeft_pos hmono i; have hb := stretchRight_pos hmono i
    have hloc : locIndicator U i = nonuniformF2 (stretchLeft xEdge i) (stretchRight xEdge i) := by
      rw [locIndicator_def, hm_eq, hdt_eq, center_diff_minus, center_diff_total, stretchLeft_def,
        stretchRight_def, nonuniformF2_def]
      field_simp [hm0, hw0, (by linarith : 2 + stretchLeft xEdge i + stretchRight xEdge i ≠ 0)]
      ring
    have href : nonuniformRefSlope xEdge U i = m := by
      rw [nonuniformRefSlope_def]
      change (m * nonuniformCellCenter xEdge (i + 1) + c -
        (m * nonuniformCellCenter xEdge (i - 1) + c)) / _ = m
      have hne : nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge (i - 1) ≠ 0 :=
        (sub_pos.mpr (hcm (lt_trans (sub_lt_self i one_pos) (lt_add_one i)))).ne'
      rw [show m * nonuniformCellCenter xEdge (i + 1) + c -
          (m * nonuniformCellCenter xEdge (i - 1) + c) =
        m * (nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge (i - 1)) by ring,
        mul_div_cancel_right₀ _ hne]
    rw [limitedSlopeNonuniform_def]
    split_ifs with hle
    · exact absurd hmul_pos (not_lt.mpr hle)
    · rw [hloc, hf2, one_mul, href]

/-- Conjecture 1 physical two-smallest-slopes rule on monotonically increasing data. -/
theorem limitedSlopeNonuniform_mem_two_smallest {xEdge : ℤ → ℝ} (hmono_grid : StrictMono xEdge)
    {φ : ℝ → ℝ} {U : ℤ → ℝ} {i : ℤ}
    (hφ : IsNonuniformHighResTVD (stretchLeft xEdge i) (stretchRight xEdge i) φ)
    (hmono : U (i - 1) ≤ U i ∧ U i ≤ U (i + 1)) (hdt : diffTotal U i ≠ 0) :
    let physSlopes := [nonuniformSlopeMinus xEdge U i, nonuniformSlopeLeft xEdge U i,
      nonuniformSlopePlus xEdge U i, nonuniformSlopeRight xEdge U i]
    ∃ s₁ s₂ s₃ s₄ : ℝ, s₁ ≤ s₂ ∧ s₂ ≤ s₃ ∧ s₃ ≤ s₄ ∧ physSlopes.Perm [s₁, s₂, s₃, s₄] ∧
      s₁ ≤ limitedSlopeNonuniform xEdge φ U i ∧ limitedSlopeNonuniform xEdge φ U i ≤ s₂ := by
  intro physSlopes
  have ha := stretchLeft_pos hmono_grid i; have hb := stretchRight_pos hmono_grid i
  have hw := nonuniformCellWidth_pos_of_strictMono hmono_grid i
  have hf := locIndicator_mem_Icc_of_mono (Or.inl hmono) hdt
  have hdt_pos : 0 < diffTotal U i := lt_of_le_of_ne (by rw [diffTotal_eq_sub]; linarith) hdt.symm
  have href_pos : 0 < nonuniformRefSlope xEdge U i := by
    rw [nonuniformRefSlope_eq_diffTotal_div hmono_grid]
    exact div_pos (mul_pos two_pos hdt_pos) (mul_pos (by linarith) hw)
  have hs_eq : limitedSlopeNonuniform xEdge φ U i =
      φ (locIndicator U i) * nonuniformRefSlope xEdge U i := by
    rw [limitedSlopeNonuniform_def]; split_ifs with hmul
    · have hdm : 0 ≤ diffMinus U i := by rw [diffMinus_def]; linarith
      have hdp : 0 ≤ diffPlus U i := by rw [diffPlus_def]; linarith
      have hprod0 : diffMinus U i * diffPlus U i = 0 := le_antisymm hmul (mul_nonneg hdm hdp)
      rcases mul_eq_zero.mp hprod0 with hdm | hdp
      · rw [show locIndicator U i = 0 by rw [locIndicator_def, hdm, zero_div],
          hφ.apply_zero ha hb, zero_mul]
      · have h1sub : 1 - locIndicator U i = 0 := by rw [one_sub_locIndicator hdt, hdp, zero_div]
        rw [show locIndicator U i = 1 by linarith, hφ.apply_one ha hb, zero_mul]
    · rfl
  obtain ⟨_, _, s₃, s₄, h12, h23, h34, hperm⟩ := nonuniformHighRes_eq_two_smallest ha hb hf
  have hmap := hperm.map (· * nonuniformRefSlope xEdge U i)
  have hm_eq : nonuniformPhiMinus (stretchLeft xEdge i) (stretchRight xEdge i)
      (locIndicator U i) * nonuniformRefSlope xEdge U i = nonuniformSlopeMinus xEdge U i := by
    rw [← nonuniformSlopeMinus_div_refSlope hmono_grid hdt, div_mul_cancel₀ _ href_pos.ne']
  have hl_eq : nonuniformPhiLeft (stretchLeft xEdge i) (stretchRight xEdge i)
      (locIndicator U i) * nonuniformRefSlope xEdge U i = nonuniformSlopeLeft xEdge U i := by
    rw [← nonuniformSlopeLeft_div_refSlope hmono_grid hdt, div_mul_cancel₀ _ href_pos.ne']
  have hp_eq : nonuniformPhiPlus (stretchLeft xEdge i) (stretchRight xEdge i)
      (locIndicator U i) * nonuniformRefSlope xEdge U i = nonuniformSlopePlus xEdge U i := by
    rw [← nonuniformSlopePlus_div_refSlope hmono_grid hdt, div_mul_cancel₀ _ href_pos.ne']
  have hr_eq : nonuniformPhiRight (stretchLeft xEdge i) (stretchRight xEdge i)
      (locIndicator U i) * nonuniformRefSlope xEdge U i = nonuniformSlopeRight xEdge U i := by
    rw [← nonuniformSlopeRight_div_refSlope hmono_grid hdt, div_mul_cancel₀ _ href_pos.ne']
  simp only [List.map_cons, List.map_nil, hm_eq, hl_eq, hp_eq, hr_eq] at hmap
  obtain ⟨hφlo, hφhi⟩ := hφ.1 (locIndicator U i) hf
  exact ⟨_, _, _, _, mul_le_mul_of_nonneg_right h12 href_pos.le,
    mul_le_mul_of_nonneg_right h23 href_pos.le, mul_le_mul_of_nonneg_right h34 href_pos.le, hmap,
    by rw [hs_eq]; exact mul_le_mul_of_nonneg_right hφlo href_pos.le,
    by rw [hs_eq]; exact mul_le_mul_of_nonneg_right hφhi href_pos.le⟩

/-- Harten/Sweby algebraic slope-factor bounds on a non-uniform mesh. -/
theorem limitedSlopeNonuniform_factor_bounds {xEdge : ℤ → ℝ} (hmono_grid : StrictMono xEdge)
    {φ : ℝ → ℝ} {i : ℤ}
    (hφ : IsNonuniformTVD (stretchLeft xEdge i) (stretchRight xEdge i) φ) (U : ℤ → ℝ) :
    (∃ α ∈ Set.Icc (0 : ℝ) 2,
      limitedSlopeNonuniform xEdge φ U i * nonuniformCellWidth xEdge i = α * diffMinus U i) ∧
      (∃ β ∈ Set.Icc (0 : ℝ) 2,
        limitedSlopeNonuniform xEdge φ U i * nonuniformCellWidth xEdge i = β * diffPlus U i) := by
  by_cases hmul : diffMinus U i * diffPlus U i ≤ 0
  · rw [limitedSlopeNonuniform_eq_zero_of_mul_nonpos xEdge φ hmul, zero_mul]
    exact ⟨⟨0, ⟨le_rfl, by norm_num⟩, by ring⟩, ⟨0, ⟨le_rfl, by norm_num⟩, by ring⟩⟩
  · have ha := stretchLeft_pos hmono_grid i; have hb := stretchRight_pos hmono_grid i
    have hdx := nonuniformCellWidth_pos_of_strictMono hmono_grid i
    have h2ab : 0 < 2 + stretchLeft xEdge i + stretchRight xEdge i := by linarith
    obtain ⟨hdt, hf_oo⟩ := (diffMinus_mul_diffPlus_pos_iff U i).mp (lt_of_not_ge hmul)
    obtain ⟨hφ0, hφ_min⟩ := hφ.1 (locIndicator U i) ⟨hf_oo.1.le, hf_oo.2.le⟩
    have hφL := (hφ_min.trans (min_le_left _ _)).trans_eq (nonuniformPhiLeft_def _ _ _)
    have hφR := (hφ_min.trans (min_le_right _ _)).trans_eq (nonuniformPhiRight_def _ _ _)
    have hsdx : limitedSlopeNonuniform xEdge φ U i * nonuniformCellWidth xEdge i =
        (2 * φ (locIndicator U i) / (2 + stretchLeft xEdge i + stretchRight xEdge i)) *
          diffTotal U i := by
      rw [limitedSlopeNonuniform_def]
      simp only [hmul, ↓reduceIte, nonuniformRefSlope_eq_diffTotal_div hmono_grid]
      field_simp [hdx.ne', h2ab.ne']
    have hf_pos : 0 < locIndicator U i := hf_oo.1
    have h1f_pos : 0 < 1 - locIndicator U i := sub_pos.mpr hf_oo.2
    have hm_eq : diffMinus U i = locIndicator U i * diffTotal U i := by
      rw [locIndicator_def, div_mul_cancel₀ _ hdt]
    have hp_eq : diffPlus U i = (1 - locIndicator U i) * diffTotal U i := by
      rw [one_sub_locIndicator hdt, div_mul_cancel₀ _ hdt]
    constructor
    · refine ⟨2 * φ (locIndicator U i) /
          ((2 + stretchLeft xEdge i + stretchRight xEdge i) * locIndicator U i),
        ⟨div_nonneg (mul_nonneg two_pos.le hφ0) (mul_nonneg h2ab.le hf_pos.le),
          (div_le_iff₀ (mul_pos h2ab hf_pos)).mpr (by nlinarith)⟩, ?_⟩
      rw [hsdx, hm_eq]; field_simp [hf_pos.ne', h2ab.ne']
    · refine ⟨2 * φ (locIndicator U i) /
          ((2 + stretchLeft xEdge i + stretchRight xEdge i) * (1 - locIndicator U i)),
        ⟨div_nonneg (mul_nonneg two_pos.le hφ0) (mul_nonneg h2ab.le h1f_pos.le),
          (div_le_iff₀ (mul_pos h2ab h1f_pos)).mpr (by nlinarith)⟩, ?_⟩
      rw [hsdx, hp_eq]; field_simp [h1f_pos.ne', h2ab.ne']

/-- Unconditional edge-value monotonicity for non-uniform TVD limiters. -/
theorem limitedSlopeNonuniform_edgeValues_mem_uIcc {xEdge : ℤ → ℝ} (hmono_grid : StrictMono xEdge)
    {φ : ℝ → ℝ} {i : ℤ}
    (hφ : IsNonuniformTVD (stretchLeft xEdge i) (stretchRight xEdge i) φ) (U : ℤ → ℝ) :
    U i - (nonuniformCellWidth xEdge i / 2) * limitedSlopeNonuniform xEdge φ U i ∈
        Set.uIcc (U (i - 1)) (U i) ∧
      U i + (nonuniformCellWidth xEdge i / 2) * limitedSlopeNonuniform xEdge φ U i ∈
        Set.uIcc (U i) (U (i + 1)) := by
  obtain ⟨⟨α, hα, hαeq⟩, ⟨β, hβ, hβeq⟩⟩ :=
    limitedSlopeNonuniform_factor_bounds hmono_grid hφ U
  rw [Set.mem_Icc] at hα hβ
  have hL : U i - (nonuniformCellWidth xEdge i / 2) * limitedSlopeNonuniform xEdge φ U i =
      U i - (α / 2) * (U i - U (i - 1)) := by
    rw [show (nonuniformCellWidth xEdge i / 2) * limitedSlopeNonuniform xEdge φ U i =
      (limitedSlopeNonuniform xEdge φ U i * nonuniformCellWidth xEdge i) / 2 by ring, hαeq,
      diffMinus_def]; ring
  have hR : U i + (nonuniformCellWidth xEdge i / 2) * limitedSlopeNonuniform xEdge φ U i =
      U i + (β / 2) * (U (i + 1) - U i) := by
    rw [show (nonuniformCellWidth xEdge i / 2) * limitedSlopeNonuniform xEdge φ U i =
      (limitedSlopeNonuniform xEdge φ U i * nonuniformCellWidth xEdge i) / 2 by ring, hβeq,
      diffPlus_def]; ring
  constructor
  · rw [hL]; rcases le_total (U (i - 1)) (U i) with hle | hle
    · rw [Set.uIcc_of_le hle, Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [Set.uIcc_of_ge hle, Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩
  · rw [hR]; rcases le_total (U i) (U (i + 1)) with hle | hle
    · rw [Set.uIcc_of_le hle, Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [Set.uIcc_of_ge hle, Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩

end NonuniformTVD

/-! ### Concrete Non-Uniform Limiters and Asymmetric Grid Witness -/

section ConcreteLimitersAndGrid

/-- Non-uniform `minmod` limiter forming the lower envelope of the Conjecture 1 high-resolution
TVD region on $[0, 1]$ and vanishing outside $[0, 1]$. -/
noncomputable def nonuniformMinmodLimiter (a b f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then nonuniformHighResLower a b f else 0

theorem nonuniformMinmodLimiter_def (a b f : ℝ) :
    nonuniformMinmodLimiter a b f =
      if f ∈ Set.Icc (0 : ℝ) 1 then nonuniformHighResLower a b f else 0 := rfl

@[simp] theorem nonuniformMinmodLimiter_one_one (f : ℝ) :
    nonuniformMinmodLimiter 1 1 f = minmodLimiter f := by
  rw [nonuniformMinmodLimiter_def, minmodLimiter_def]
  split_ifs with hf
  · rw [nonuniformHighResLower_one_one, uniformHighResLower_def, phiMinus_def, phiPlus_def]
  · rfl

/-- `nonuniformMinmodLimiter a b` lies in `IsNonuniformHighResTVD a b` for $a, b > 0$. -/
theorem isNonuniformHighResTVD_nonuniformMinmodLimiter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsNonuniformHighResTVD a b (nonuniformMinmodLimiter a b) := by
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ by simp only [nonuniformMinmodLimiter, hf, ↓reduceIte]⟩
  simp only [nonuniformMinmodLimiter, hf, ↓reduceIte]
  exact ⟨le_rfl, nonuniformHighResLower_le_upper ha hb hf⟩

/-- Non-uniform `superbee` limiter forming the upper envelope of the Conjecture 1 high-resolution
TVD region on $[0, 1]$ and vanishing outside $[0, 1]$. -/
noncomputable def nonuniformSuperbeeLimiter (a b f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then nonuniformHighResUpper a b f else 0

theorem nonuniformSuperbeeLimiter_def (a b f : ℝ) :
    nonuniformSuperbeeLimiter a b f =
      if f ∈ Set.Icc (0 : ℝ) 1 then nonuniformHighResUpper a b f else 0 := rfl

@[simp] theorem nonuniformSuperbeeLimiter_one_one (f : ℝ) :
    nonuniformSuperbeeLimiter 1 1 f = superbeeLimiter f := by
  rw [nonuniformSuperbeeLimiter_def, superbeeLimiter_def]
  by_cases hf : f ∈ Set.Icc (0 : ℝ) 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hf h), ite_eq_left_iff.mpr (fun h ↦ absurd hf h),
      nonuniformHighResUpper_one_one, uniformHighResUpper_eq_piecewise hf]
  · simp only [hf, ↓reduceIte]

/-- `nonuniformSuperbeeLimiter a b` lies in `IsNonuniformHighResTVD a b` for $a, b > 0$. -/
theorem isNonuniformHighResTVD_nonuniformSuperbeeLimiter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsNonuniformHighResTVD a b (nonuniformSuperbeeLimiter a b) := by
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ by simp only [nonuniformSuperbeeLimiter, hf, ↓reduceIte]⟩
  simp only [nonuniformSuperbeeLimiter, hf, ↓reduceIte]
  exact ⟨nonuniformHighResLower_le_upper ha hb hf, le_rfl⟩

/-- Repaired Berger--Aftosmis--Murman Eq. (38) (Zou Eq. (32)) smooth non-uniform van Leer
limiter: fixes both the missing factor of $2$ and the $(1 - f_2)$ denominator in the right
branch. -/
noncomputable def repairedBergerVanLeer (a b f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then
    if f ≤ nonuniformF2 a b then
      (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a))
    else
      (2 + a + b) * (1 - f) *
        (1 - (b / (1 + b)) * ((1 - f) / (1 - nonuniformF2 a b)) ^ (1 / b))
  else 0

theorem repairedBergerVanLeer_def (a b f : ℝ) :
    repairedBergerVanLeer a b f =
      if f ∈ Set.Icc (0 : ℝ) 1 then
        if f ≤ nonuniformF2 a b then
          (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a))
        else
          (2 + a + b) * (1 - f) *
            (1 - (b / (1 + b)) * ((1 - f) / (1 - nonuniformF2 a b)) ^ (1 / b))
      else 0 := rfl

/-- Left branch evaluation of `repairedBergerVanLeer` on $[0, f_2]$. -/
theorem repairedBergerVanLeer_eq_of_mem_left {a b f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (hf2 : f ≤ nonuniformF2 a b) : repairedBergerVanLeer a b f =
      (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a)) := by
  rw [repairedBergerVanLeer_def]; simp only [hf, hf2, ↓reduceIte]

/-- Right branch evaluation of `repairedBergerVanLeer` on $(f_2, 1]$. -/
theorem repairedBergerVanLeer_eq_of_mem_right {a b f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (hf2 : nonuniformF2 a b < f) : repairedBergerVanLeer a b f =
      (2 + a + b) * (1 - f) *
        (1 - (b / (1 + b)) * ((1 - f) / (1 - nonuniformF2 a b)) ^ (1 / b)) := by
  rw [repairedBergerVanLeer_def]; simp only [hf, not_le.mpr hf2, ↓reduceIte]

/-- `repairedBergerVanLeer` vanishes outside $[0, 1]$. -/
theorem repairedBergerVanLeer_eq_zero_of_notMem_Icc {a b f : ℝ} (hf : f ∉ Set.Icc (0 : ℝ) 1) :
    repairedBergerVanLeer a b f = 0 := by
  rw [repairedBergerVanLeer_def]; simp only [hf, ↓reduceIte]

@[simp] theorem repairedBergerVanLeer_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    repairedBergerVanLeer a b 0 = 0 := by
  have hf2 : (0 : ℝ) ≤ nonuniformF2 a b :=
    le_trans (nonuniformF1_pos hb).le (nonuniformF1_lt_nonuniformF2 ha hb).le
  rw [repairedBergerVanLeer_eq_of_mem_left ⟨le_rfl, zero_le_one⟩ hf2]; ring

@[simp] theorem repairedBergerVanLeer_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    repairedBergerVanLeer a b 1 = 0 := by
  have hf2 : nonuniformF2 a b < 1 :=
    lt_trans (nonuniformF2_lt_nonuniformF3 ha hb) (nonuniformF3_lt_one ha)
  rw [repairedBergerVanLeer_eq_of_mem_right ⟨zero_le_one, le_rfl⟩ hf2]; ring

@[simp] theorem repairedBergerVanLeer_f2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    repairedBergerVanLeer a b (nonuniformF2 a b) = 1 := by
  have hmem : nonuniformF2 a b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (nonuniformF1_pos hb).le (nonuniformF1_lt_nonuniformF2 ha hb).le,
      le_trans (nonuniformF2_lt_nonuniformF3 ha hb).le (nonuniformF3_lt_one ha).le⟩
  have hf2_ne : nonuniformF2 a b ≠ 0 :=
    (lt_of_lt_of_le (nonuniformF1_pos hb) (nonuniformF1_lt_nonuniformF2 ha hb).le).ne'
  rw [repairedBergerVanLeer_eq_of_mem_left hmem le_rfl, div_self hf2_ne, Real.one_rpow, mul_one,
    nonuniformF2_def]
  field_simp [(by linarith : 1 + a ≠ 0), (by linarith : 2 + a + b ≠ 0)]; ring

/-- Reflection symmetry `repairedBergerVanLeer b a (1 - f) = repairedBergerVanLeer a b f`. -/
theorem repairedBergerVanLeer_swap {a b f : ℝ} (ha : 0 < a) (hb : 0 < b) :
    repairedBergerVanLeer b a (1 - f) = repairedBergerVanLeer a b f := by
  have hsum : 2 + b + a = 2 + a + b := by ring
  have hf2_swap : nonuniformF2 b a = 1 - nonuniformF2 a b := by
    rw [one_sub_nonuniformF2 ha hb, nonuniformF2_def, hsum]
  have h1sub_f2 : 1 - nonuniformF2 b a = nonuniformF2 a b := by linarith
  by_cases hf : f ∈ Set.Icc (0 : ℝ) 1
  · have hf' : 1 - f ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hf.2], by linarith [hf.1]⟩
    rcases lt_trichotomy f (nonuniformF2 a b) with hlt | rfl | hgt
    · have hgt' : nonuniformF2 b a < 1 - f := by linarith
      rw [repairedBergerVanLeer_eq_of_mem_right hf' hgt',
        repairedBergerVanLeer_eq_of_mem_left hf hlt.le, h1sub_f2, hsum]; ring_nf
    · rw [← hf2_swap, repairedBergerVanLeer_f2 hb ha, repairedBergerVanLeer_f2 ha hb]
    · have hle' : 1 - f ≤ nonuniformF2 b a := by linarith
      rw [repairedBergerVanLeer_eq_of_mem_left hf' hle',
        repairedBergerVanLeer_eq_of_mem_right hf hgt, hf2_swap, hsum]
  · have hf' : 1 - f ∉ Set.Icc (0 : ℝ) 1 :=
      fun hmem ↦ hf ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    rw [repairedBergerVanLeer_eq_zero_of_notMem_Icc hf',
      repairedBergerVanLeer_eq_zero_of_notMem_Icc hf]

@[simp] theorem repairedBergerVanLeer_one_one_eq_vanLeerLimiter (f : ℝ) :
    repairedBergerVanLeer 1 1 f = vanLeerLimiter f := by
  rw [repairedBergerVanLeer_def, vanLeerLimiter_def]
  split_ifs with hf hle
  · rw [nonuniformF2_one_one, div_one, Real.rpow_one]; ring
  · rw [nonuniformF2_one_one, div_one, Real.rpow_one]; ring
  · rfl

/-- Continuity of `repairedBergerVanLeer a b` on `[0, 1]`. -/
theorem continuousOn_repairedBergerVanLeer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (repairedBergerVanLeer a b) (Set.Icc (0 : ℝ) 1) := by
  let L : ℝ → ℝ := fun f ↦
    (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a))
  let R : ℝ → ℝ := fun f ↦
    (2 + a + b) * (1 - f) *
      (1 - (b / (1 + b)) * ((1 - f) / (1 - nonuniformF2 a b)) ^ (1 / b))
  have hL : Continuous L := by
    refine Continuous.mul (continuous_const.mul continuous_id) (continuous_const.sub ?_)
    exact continuous_const.mul
      ((continuous_id.div_const _).rpow_const (fun _ ↦ Or.inr (one_div_pos.mpr ha).le))
  have hR : Continuous R := by
    refine Continuous.mul (continuous_const.mul (continuous_const.sub continuous_id))
      (continuous_const.sub ?_)
    exact continuous_const.mul (((continuous_const.sub continuous_id).div_const _).rpow_const
      (fun _ ↦ Or.inr (one_div_pos.mpr hb).le))
  have hL_f2 : L (nonuniformF2 a b) = 1 := by
    have hf2_ne : nonuniformF2 a b ≠ 0 :=
      (lt_of_lt_of_le (nonuniformF1_pos hb) (nonuniformF1_lt_nonuniformF2 ha hb).le).ne'
    dsimp only [L]; rw [div_self hf2_ne, Real.one_rpow, mul_one, nonuniformF2_def]
    field_simp [(by linarith : 1 + a ≠ 0), (by linarith : 2 + a + b ≠ 0)]; ring
  have hR_f2 : R (nonuniformF2 a b) = 1 := by
    have h1f2_ne : 1 - nonuniformF2 a b ≠ 0 := by rw [one_sub_nonuniformF2 ha hb]; positivity
    dsimp only [R]; rw [div_self h1f2_ne, Real.one_rpow, mul_one, one_sub_nonuniformF2 ha hb]
    field_simp [(by linarith : 1 + b ≠ 0), (by linarith : 2 + a + b ≠ 0)]; ring
  have h_if : ContinuousOn (fun f ↦ if f ≤ nonuniformF2 a b then L f else R f)
      (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.if (fun x hx ↦ ?_) hL.continuousOn hR.continuousOn
    change x ∈ Set.Icc (0 : ℝ) 1 ∩ frontier (Set.Iic (nonuniformF2 a b)) at hx
    rw [frontier_Iic] at hx; rcases hx.2 with rfl; exact hL_f2.trans hR_f2.symm
  refine h_if.congr (fun f hf ↦ ?_)
  rw [repairedBergerVanLeer_def, ite_eq_left_iff.mpr (fun h ↦ absurd hf h)]

private lemma repairedBergerVanLeer_left_le_one {a b f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf0 : 0 ≤ f) :
    (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a)) ≤ 1 := by
  let u := f / nonuniformF2 a b
  have hf2_pos : 0 < nonuniformF2 a b :=
    lt_trans (nonuniformF1_pos hb) (nonuniformF1_lt_nonuniformF2 ha hb)
  have hu : 0 ≤ u := div_nonneg hf0 hf2_pos.le
  have hpq : (1 + 1 / a).HolderConjugate (1 + a) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith [one_div_pos.mpr ha], ?_⟩
    field_simp [ha.ne', (by linarith : 1 + a ≠ 0)]; ring
  have hy := Real.young_inequality_of_nonneg hu zero_le_one hpq
  rw [mul_one, Real.one_rpow] at hy
  have hmul := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 1 + a)
  have hpow : u ^ (1 + 1 / a) = u * u ^ (1 / a) := by
    rw [Real.rpow_add' hu (by positivity), Real.rpow_one]
  have hfac : (1 + a) / (1 + 1 / a) = a := by
    field_simp [ha.ne', (by linarith : 1 + a ≠ 0)]; ring
  have hy' : (1 + a) * u - a * (u * u ^ (1 / a)) ≤ 1 := by
    calc (1 + a) * u - a * (u * u ^ (1 / a))
        = (1 + a) * u - ((1 + a) / (1 + 1 / a)) * u ^ (1 + 1 / a) := by rw [hpow, hfac]
      _ ≤ (1 + a) * (u ^ (1 + 1 / a) / (1 + 1 / a) + 1 / (1 + a)) -
            ((1 + a) / (1 + 1 / a)) * u ^ (1 + 1 / a) := by linarith
      _ = 1 := by field_simp [(by linarith : 1 + a ≠ 0), (by linarith [one_div_pos.mpr ha] :
            1 + 1 / a ≠ 0)]; ring
  have hlhs : (2 + a + b) * f * (1 - (a / (1 + a)) * u ^ (1 / a)) =
      (1 + a) * u - a * (u * u ^ (1 / a)) := by
    dsimp only [u]; rw [nonuniformF2_def]
    field_simp [ha.ne', (by linarith : 1 + a ≠ 0), (by linarith : 2 + a + b ≠ 0)]
  rw [hlhs]; exact hy'

/-- Global upper bound `repairedBergerVanLeer a b f ≤ 1`. -/
theorem repairedBergerVanLeer_le_one {a b f : ℝ} (ha : 0 < a) (hb : 0 < b) :
    repairedBergerVanLeer a b f ≤ 1 := by
  by_cases hf : f ∈ Set.Icc (0 : ℝ) 1
  · rcases le_or_gt f (nonuniformF2 a b) with hle | hgt
    · rw [repairedBergerVanLeer_eq_of_mem_left hf hle]
      exact repairedBergerVanLeer_left_le_one ha hb hf.1
    · rw [← repairedBergerVanLeer_swap ha hb]
      have hf' : 1 - f ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hf.2], by linarith [hf.1]⟩
      have hle' : 1 - f ≤ nonuniformF2 b a := by
        rw [nonuniformF2_def, show 2 + b + a = 2 + a + b by ring, ← one_sub_nonuniformF2 ha hb]
        linarith
      rw [repairedBergerVanLeer_eq_of_mem_left hf' hle']
      exact repairedBergerVanLeer_left_le_one hb ha hf'.1
  · rw [repairedBergerVanLeer_eq_zero_of_notMem_Icc hf]; exact zero_le_one

private lemma highResLower_swap {a b f : ℝ} :
    nonuniformHighResLower b a (1 - f) = nonuniformHighResLower a b f := by
  rw [nonuniformHighResLower_def, nonuniformHighResLower_def, nonuniformPhiMinus_def,
    nonuniformPhiPlus_def, nonuniformPhiMinus_def, nonuniformPhiPlus_def]
  simp only [sub_sub_cancel, show 2 + b + a = 2 + a + b by ring, min_comm]

private lemma highResUpper_swap {a b f : ℝ} :
    nonuniformHighResUpper b a (1 - f) = nonuniformHighResUpper a b f := by
  rw [nonuniformHighResUpper_def, nonuniformHighResUpper_def, nonuniformPhiLeft_def,
    nonuniformPhiPlus_def, nonuniformPhiMinus_def, nonuniformPhiRight_def,
    nonuniformPhiLeft_def, nonuniformPhiPlus_def, nonuniformPhiMinus_def, nonuniformPhiRight_def]
  simp only [sub_sub_cancel, show 2 + b + a = 2 + a + b by ring, min_comm, max_comm]

private lemma repairedBergerVanLeer_left_in_highRes {a b f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : f ∈ Set.Icc (0 : ℝ) 1) (hf2 : f ≤ nonuniformF2 a b) :
    nonuniformHighResLower a b f ≤ repairedBergerVanLeer a b f ∧
      repairedBergerVanLeer a b f ≤ nonuniformHighResUpper a b f := by
  rw [repairedBergerVanLeer_eq_of_mem_left hf hf2]
  have hf2_pos : 0 < nonuniformF2 a b :=
    lt_trans (nonuniformF1_pos hb) (nonuniformF1_lt_nonuniformF2 ha hb)
  have hu_nn : 0 ≤ f / nonuniformF2 a b := div_nonneg hf.1 hf2_pos.le
  have hu_le1 : f / nonuniformF2 a b ≤ 1 := (div_le_one hf2_pos).mpr hf2
  have hrpow_nn : 0 ≤ (f / nonuniformF2 a b) ^ (1 / a) := Real.rpow_nonneg hu_nn _
  have hrpow_le1 : (f / nonuniformF2 a b) ^ (1 / a) ≤ 1 :=
    Real.rpow_le_one hu_nn hu_le1 (one_div_pos.mpr ha).le
  have h1a : 0 < 1 + a := by linarith
  have h2ab : 0 < 2 + a + b := by linarith
  have h_fac_lo : 1 / (1 + a) ≤ 1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a) := by
    have hmul := mul_le_of_le_one_right (div_nonneg ha.le h1a.le) hrpow_le1
    have h1 : 1 - a / (1 + a) = 1 / (1 + a) := by field_simp [h1a.ne']; ring
    linarith
  have hlo : nonuniformHighResLower a b f ≤
      (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a)) := by
    rw [nonuniformHighResLower_eq_piecewise ha hb, ite_eq_left_iff.mpr (fun h ↦ absurd hf2 h),
      nonuniformPhiMinus_def]
    calc ((2 + a + b) / (1 + a)) * f
        = (2 + a + b) * f * (1 / (1 + a)) := by ring
      _ ≤ (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a)) :=
          mul_le_mul_of_nonneg_left h_fac_lo (mul_nonneg h2ab.le hf.1)
  have hhi : (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a)) ≤
      nonuniformHighResUpper a b f := by
    rw [nonuniformHighResUpper_eq_piecewise ha hb hf]
    rcases le_or_gt f (nonuniformF1 b) with h1 | h1
    · simp only [h1, ↓reduceIte, nonuniformPhiLeft_def]
      have h_fac_hi : 1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a) ≤ 1 := by
        have := mul_nonneg (div_nonneg ha.le h1a.le) hrpow_nn; linarith
      exact mul_le_of_le_one_right (mul_nonneg h2ab.le hf.1) h_fac_hi
    · simp only [not_le.mpr h1, hf2, ↓reduceIte]
      have hle1 : (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a)) ≤ 1 :=
        repairedBergerVanLeer_left_le_one ha hb hf.1
      have h1_le : 1 ≤ nonuniformPhiPlus a b f := by
        rw [← nonuniformPhiPlus_f2_eq_one ha hb, nonuniformPhiPlus_def, nonuniformPhiPlus_def]
        exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg h2ab.le (by linarith))
      exact hle1.trans h1_le
  exact ⟨hlo, hhi⟩

/-- `repairedBergerVanLeer a b` lies in `IsNonuniformHighResTVD a b` for all $a, b > 0$. -/
theorem isNonuniformHighResTVD_repairedBergerVanLeer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsNonuniformHighResTVD a b (repairedBergerVanLeer a b) := by
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ repairedBergerVanLeer_eq_zero_of_notMem_Icc hf⟩
  rcases le_or_gt f (nonuniformF2 a b) with hle | hgt
  · exact repairedBergerVanLeer_left_in_highRes ha hb hf hle
  · have hf' : 1 - f ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hf.2], by linarith [hf.1]⟩
    have hle' : 1 - f ≤ nonuniformF2 b a := by
      rw [nonuniformF2_def, show 2 + b + a = 2 + a + b by ring, ← one_sub_nonuniformF2 ha hb]
      linarith
    have hbd := repairedBergerVanLeer_left_in_highRes hb ha hf' hle'
    rwa [repairedBergerVanLeer_swap ha hb, highResLower_swap, highResUpper_swap] at hbd

/-- `repairedBergerVanLeer a b` is a non-uniform TVD limiter for all $a, b > 0$. -/
theorem isNonuniformTVD_repairedBergerVanLeer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsNonuniformTVD a b (repairedBergerVanLeer a b) :=
  (isNonuniformHighResTVD_repairedBergerVanLeer ha hb).isNonuniformTVD ha hb

/-- Concrete asymmetric non-uniform grid with unit spacing for $j \le 0$ and doubled spacing for
$j > 0$. -/
def nonuniformTwoStepGrid (j : ℤ) : ℝ :=
  if j ≤ 0 then (j : ℝ) else 2 * (j : ℝ)

theorem nonuniformTwoStepGrid_def (j : ℤ) :
    nonuniformTwoStepGrid j = if j ≤ 0 then (j : ℝ) else 2 * (j : ℝ) := rfl

/-- `nonuniformTwoStepGrid` is strictly increasing. -/
theorem strictMono_nonuniformTwoStepGrid : StrictMono nonuniformTwoStepGrid := by
  intro i j hij; rw [nonuniformTwoStepGrid_def, nonuniformTwoStepGrid_def]
  have hij' : (i : ℝ) < (j : ℝ) := Int.cast_lt.mpr hij
  split_ifs with hi hj hj
  · exact hij'
  · have hj_pos : (0 : ℝ) < (j : ℝ) := Int.cast_pos.mpr (lt_of_not_ge hj)
    have hi_le : (i : ℝ) ≤ 0 := Int.cast_nonpos.mpr hi; linarith
  · omega
  · linarith

/-- `nonuniformTwoStepGrid` tends to $+\infty$ at $+\infty$. -/
theorem tendsto_atTop_nonuniformTwoStepGrid :
    Filter.Tendsto nonuniformTwoStepGrid Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro y; obtain ⟨n, hn⟩ := exists_nat_gt y
  refine ⟨(n : ℤ) + 1, fun k hk ↦ ?_⟩
  rw [nonuniformTwoStepGrid_def]; simp only [show ¬ k ≤ 0 by omega, ↓reduceIte]
  have hk' : (y : ℝ) < (k : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast (by omega : (n : ℤ) ≤ k))
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k)
  linarith

/-- `nonuniformTwoStepGrid` tends to $-\infty$ at $-\infty$. -/
theorem tendsto_atBot_nonuniformTwoStepGrid :
    Filter.Tendsto nonuniformTwoStepGrid Filter.atBot Filter.atBot := by
  rw [Filter.tendsto_atBot_atBot]; intro y; obtain ⟨n, hn⟩ := exists_nat_gt (-y)
  refine ⟨-(n : ℤ), fun k hk ↦ ?_⟩
  rw [nonuniformTwoStepGrid_def]; simp only [show k ≤ 0 by omega, ↓reduceIte]
  have hk' : (k : ℝ) ≤ -(n : ℝ) := by exact_mod_cast hk
  linarith

/-- At cell $i = 0$, `nonuniformTwoStepGrid` has widths $\Delta x_{-1} = 1$, $\Delta x_0 = 2$,
$\Delta x_1 = 2$, so `stretchLeft nonuniformTwoStepGrid 0 = 1 / 2`. -/
theorem stretchLeft_nonuniformTwoStepGrid_zero :
    stretchLeft nonuniformTwoStepGrid 0 = 1 / 2 := by
  simp only [stretchLeft_def, nonuniformCellWidth_def, nonuniformTwoStepGrid_def]; norm_num

/-- At cell $i = 0$, `nonuniformTwoStepGrid` has `stretchRight nonuniformTwoStepGrid 0 = 1`. -/
theorem stretchRight_nonuniformTwoStepGrid_zero :
    stretchRight nonuniformTwoStepGrid 0 = 1 := by
  simp only [stretchRight_def, nonuniformCellWidth_def, nonuniformTwoStepGrid_def]; norm_num

/-- At cell $i = -1$, `nonuniformTwoStepGrid` has widths $\Delta x_{-2} = 1$, $\Delta x_{-1} = 1$,
$\Delta x_0 = 2$, so `stretchLeft nonuniformTwoStepGrid (-1) = 1`. -/
theorem stretchLeft_nonuniformTwoStepGrid_neg_one :
    stretchLeft nonuniformTwoStepGrid (-1) = 1 := by
  simp only [stretchLeft_def, nonuniformCellWidth_def, nonuniformTwoStepGrid_def]; norm_num

/-- At cell $i = -1$, `nonuniformTwoStepGrid` has `stretchRight nonuniformTwoStepGrid (-1) = 2`. -/
theorem stretchRight_nonuniformTwoStepGrid_neg_one :
    stretchRight nonuniformTwoStepGrid (-1) = 2 := by
  simp only [stretchRight_def, nonuniformCellWidth_def, nonuniformTwoStepGrid_def]; norm_num

/-- Joint non-vacuity check: at every cell of `nonuniformTwoStepGrid`, `repairedBergerVanLeer`
lies in the Conjecture 1 high-resolution TVD region. -/
theorem isNonuniformHighResTVD_repairedBergerVanLeer_twoStepGrid (i : ℤ) :
    IsNonuniformHighResTVD (stretchLeft nonuniformTwoStepGrid i)
      (stretchRight nonuniformTwoStepGrid i)
      (repairedBergerVanLeer (stretchLeft nonuniformTwoStepGrid i)
        (stretchRight nonuniformTwoStepGrid i)) :=
  isNonuniformHighResTVD_repairedBergerVanLeer
    (stretchLeft_pos strictMono_nonuniformTwoStepGrid i)
    (stretchRight_pos strictMono_nonuniformTwoStepGrid i)

end ConcreteLimitersAndGrid

end Papers.arxiv_2102_04435
