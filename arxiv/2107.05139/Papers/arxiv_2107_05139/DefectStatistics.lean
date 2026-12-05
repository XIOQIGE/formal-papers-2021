module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koshiro Yamaguchi, Hiromi Yasuda, Kosei
   Tsujikawa, Takahiro Kunimine, and Jinkyu Yang, "Graph-theoretic estimation of reconfigurability
   in origami-based metamaterials", arXiv:2107.05139 (v1), https://arxiv.org/abs/2107.05139.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2107_05139.TessellationGraph

/-!
# Defect Mode Statistics, Asymptotic Concentration, and Spatial Peak Transitions

Formalizes the defect-mode volume and density theory, large-tessellation concentration at $1 / 4$,
and position-dependent defect occurrence transitions on $6 \times 6$ tessellations for
Tachi–Miura Polyhedron (TMP) origami metamaterials from Koshiro Yamaguchi, Hiromi Yasuda, Kosei
Tsujikawa, Takahiro Kunimine, and Jinkyu Yang, *Graph-theoretic estimation of reconfigurability in
origami-based metamaterials* (`arXiv:2107.05139v1`, `main.tex`
Section 3.1 and companion Supplementary Materials `si.tex`
Section 1.2, Figures S3–S4).

## Main declarations

- **Defect count, non-voluminous property, and exact `1 / 4` mean density
  (`main.tex` Section 3.1, `si.tex` Section 1.2)**:
  `Papers.arxiv_2107_05139.defectCount`, `Papers.arxiv_2107_05139.defectCount_le`,
  `Papers.arxiv_2107_05139.defectRatio`, `Papers.arxiv_2107_05139.defectRatio_nonneg`,
  `Papers.arxiv_2107_05139.defectRatio_le_one`, `Papers.arxiv_2107_05139.tessellationVolume`,
  `Papers.arxiv_2107_05139.tessellationVolume_nonneg`,
  `Papers.arxiv_2107_05139.tessellationVolume_eq_sum_nonDefect`,
  `Papers.arxiv_2107_05139.tessellationVolume_le_of_nonDefect_eq`,
  `Papers.arxiv_2107_05139.tessellationVolume_eq_zero_iff`,
  `Papers.arxiv_2107_05139.four_mul_card_validConfigs_cell_eq`,
  `Papers.arxiv_2107_05139.four_mul_sum_defectCount_validConfigs`,
  `Papers.arxiv_2107_05139.mean_defectRatio_eq_quarter`.
- **Pairwise independence off rows/anti-diagonals and `1 / 4` concentration as `N → ∞`
  (`si.tex` Section 1.2, Figure S3)**:
  `Papers.arxiv_2107_05139.sixteen_mul_card_validConfigs_defect_pair`,
  `Papers.arxiv_2107_05139.sum_centered_defect_indicator_mul_eq_zero`,
  `Papers.arxiv_2107_05139.sum_sq_defectRatio_sub_quarter_le`,
  `Papers.arxiv_2107_05139.tendsto_prop_defectRatio_near_quarter`.
- **Position-dependent defect occurrence, subset-sum DP, Figure S3 finite-`N` peaks, and `6 × 6`
  spatial peak transitions (`si.tex` Section 1.2, Figures S3 and S4a–f)**:
  `Papers.arxiv_2107_05139.defectOccurrenceAt`, `Papers.arxiv_2107_05139.defectBudgetTotal`,
  `Papers.arxiv_2107_05139.diagZeroWeight`,
  `Papers.arxiv_2107_05139.defectCount_validConfigsEquivBits_symm`,
  `Papers.arxiv_2107_05139.defectBudgetTotalDP`, `Papers.arxiv_2107_05139.defectOccurrenceAtDP`,
  `Papers.arxiv_2107_05139.defectBudgetTotal_eq_dp`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_eq_dp`,
  `Papers.arxiv_2107_05139.defectBudgetTotal_three_peak`–`defectBudgetTotal_seven_peak`,
  `Papers.arxiv_2107_05139.figS3_finite_peak_nonmonotone`,
  `Papers.arxiv_2107_05139.defectBudgetTotal_six_ten`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_one_zero_zero`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_one_argmax`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_ten_zero_zero`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_ten_zero_zero_ne_2650`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_ten_five_five`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_ten_two_three`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_ten_two_three_ne_2475`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_ten_three_two`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_ten_three_two_ne_2475`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_ten_argmax`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_eleven_zero_five`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_eleven_argmax`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_twenty_two_three`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_twenty_argmax`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_twentyFive_two_three`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_twentyFive_argmax`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_thirty_two_three`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_thirty_corners_lt`,
  `Papers.arxiv_2107_05139.defectOccurrenceAt_six_thirty_argmax`.

## Source correspondence

- `main.tex` Section 3.1 (line 170, zero-volume defect states,
  citing Supplementary Note B) and companion Supplementary Materials
  `si.tex` Section 1.2 (`Analysis on the effect of defect modes`,
  lines 71–75, Figures S3–S4):
  - Zero-volume defect cells and exact `1 / 4` mean defect fraction: `tessellationVolume`,
    `tessellationVolume_eq_sum_nonDefect`, `four_mul_card_validConfigs_cell_eq`,
    `mean_defectRatio_eq_quarter`.
  - Asymptotic `1 / 4` concentration and exact finite-`N` (`N = 3..7`) peaks of defect count on
    `N × N` tessellations (Figure S3): `sixteen_mul_card_validConfigs_defect_pair`,
    `sum_sq_defectRatio_sub_quarter_le`, `tendsto_prop_defectRatio_near_quarter`,
    `defectBudgetTotal_three_peak`–`defectBudgetTotal_seven_peak`, `figS3_finite_peak_nonmonotone`.
  - Spatial argmax transition of defect occurrence on `6 × 6` tessellations from bottom-left /
    top-right corners (`k = 1, 10`, Figures S4a–b) to top-left / bottom-right corners (`k = 11`,
    Figure S4c), central pair (`k = 20, 25`, Figures S4d–e), and four-cell interior anti-diagonal
    (`k = 30`, Figure S4f): `defectOccurrenceAt`, `defectOccurrenceAt_six_one_argmax`,
    `defectOccurrenceAt_six_ten_argmax`, `defectOccurrenceAt_six_eleven_argmax`,
    `defectOccurrenceAt_six_twenty_argmax`, `defectOccurrenceAt_six_twentyFive_argmax`,
    `defectOccurrenceAt_six_thirty_argmax`.

## Formalization Notes

- **Figure S3 finite-`N` peak monotonicity (`si.tex` Section 1.2, line 73)**: The text states that
  in Figure S3 (`N = 3, 4, 5, 6, 7`), `"the peak of the number of configurations moves`
  `rightward as the size of the tessellation enlarges"`. Exact DP enumeration establishes that the
  finite-`N` peaks for `N = 3, 4, 5, 6, 7` occur at `k = 2` (`58`, ratio `2/9`), `k = 3` (`326`,
  ratio `3/16`), `k = 3` (`1743`, ratio `3/25`), `k = 7` (`10948`, ratio `7/36`), and `k = 9`
  (`69685`, ratio `9/49`), which is non-monotone (`2/9 > 3/16 > 3/25 < 7/36 > 9/49`,
  `figS3_finite_peak_nonmonotone`), while the asymptotic proportion concentrates at `1 / 4`
  (`tendsto_prop_defectRatio_near_quarter`).
- **Figure S4b 10-defect occurrence counts (`si.tex` Section 1.2, line 75)**: The prose cites
  approximate colorbar values `2650` at 1-based `(1, 1)` (0-based `(0, 0)`) and `2475` at
  1-based `(3, 4)` and `(4, 3)` (0-based `(2, 3)` and `(3, 2)`). Exact enumeration over all
  `2^17 = 131,072` valid `6 × 6` configurations gives `9138` total 10-defect configurations
  (`defectBudgetTotal_six_ten`), `2657 ≠ 2650` at `(0, 0)` and `(5, 5)`, and `2466 ≠ 2475` at
  `(2, 3)` and `(3, 2)`. Moreover, at `k = 30` (Figure S4f), the maximum occurrence `27` is shared
  by all four interior anti-diagonal cells `(1, 4), (2, 3), (3, 2), (4, 1)` rather than solely
  `(2, 3)` and `(3, 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2107_05139

open scoped Finset

/-! ### 1. Defect Mode Count, Volume Invariance, and Exact `1 / 4` Mean Density -/

/-- Number of cells in the flat `defect` phase across an `X × Y` tessellation configuration. -/
def defectCount {X Y : ℕ} (cfg : TessConfig X Y) : ℕ :=
  #(Finset.univ.filter fun p : Fin X × Fin Y ↦ cfg p.1 p.2 = .defect)

/-- Definitional expansion of `Papers.arxiv_2107_05139.defectCount`. -/
theorem defectCount_def {X Y : ℕ} (cfg : TessConfig X Y) :
    defectCount cfg = #(Finset.univ.filter fun p : Fin X × Fin Y ↦ cfg p.1 p.2 = .defect) := rfl

/-- Indicator-sum expansion of `defectCount` over `Fin X × Fin Y`. -/
theorem defectCount_eq_sum_ite {X Y : ℕ} (cfg : TessConfig X Y) :
    defectCount cfg = ∑ p : Fin X × Fin Y, if cfg p.1 p.2 = .defect then 1 else 0 := by
  rw [defectCount_def, Finset.card_filter]

/-- The number of defect cells in an `X × Y` tessellation never exceeds `X * Y`. -/
theorem defectCount_le {X Y : ℕ} (cfg : TessConfig X Y) : defectCount cfg ≤ X * Y := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp [Fintype.card_prod]

/-- Normalized fraction `N_defect / N_cell` of defect cells in an `X × Y` tessellation. -/
noncomputable def defectRatio {X Y : ℕ} (cfg : TessConfig X Y) : ℝ :=
  (defectCount cfg : ℝ) / ((X * Y : ℕ) : ℝ)

/-- Definitional expansion of `Papers.arxiv_2107_05139.defectRatio`. -/
theorem defectRatio_def {X Y : ℕ} (cfg : TessConfig X Y) :
    defectRatio cfg = (defectCount cfg : ℝ) / ((X * Y : ℕ) : ℝ) := rfl

/-- The normalized defect ratio is nonnegative. -/
theorem defectRatio_nonneg {X Y : ℕ} (cfg : TessConfig X Y) : 0 ≤ defectRatio cfg :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty `X × Y` tessellation (`0 < X`, `0 < Y`), the normalized defect ratio is at most
`1`. -/
theorem defectRatio_le_one {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (cfg : TessConfig X Y) :
    defectRatio cfg ≤ 1 := by
  rw [defectRatio_def, div_le_one (Nat.cast_pos.mpr (Nat.mul_pos hX hY))]
  exact Nat.cast_le.mpr (defectCount_le cfg)

/-- Total enclosed 3D volume of an `X × Y` TMP tessellation configuration. -/
noncomputable def tessellationVolume (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y) : ℝ :=
  ∑ x : Fin X, ∑ y : Fin Y, cellVolume P (cfg x y)

/-- Definitional expansion of `Papers.arxiv_2107_05139.tessellationVolume`. -/
theorem tessellationVolume_def (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y) :
    tessellationVolume P cfg = ∑ x : Fin X, ∑ y : Fin Y, cellVolume P (cfg x y) := rfl

/-- Total tessellation volume is nonnegative for every configuration. -/
theorem tessellationVolume_nonneg (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y) :
    0 ≤ tessellationVolume P cfg :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ cellVolume_nonneg P (cfg x y)

/-- Because flat `defect` cells have zero enclosed volume (`cellVolume P .defect = 0`), the total
tessellation volume equals the sum of cell volumes restricted to non-defect cells. -/
theorem tessellationVolume_eq_sum_nonDefect (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y) :
    tessellationVolume P cfg =
      ∑ p ∈ Finset.univ.filter (fun p : Fin X × Fin Y ↦ cfg p.1 p.2 ≠ .defect),
        cellVolume P (cfg p.1 p.2) := by
  rw [tessellationVolume_def, ← Fintype.sum_prod_type']
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
  have hdef : cfg p.1 p.2 = .defect := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hp
  rw [hdef, cellVolume_defect]

/-- Inducing defect states without altering the remaining non-defect cells never increases total
tessellation volume. -/
theorem tessellationVolume_le_of_nonDefect_eq (P : TMPParams) {X Y : ℕ}
    {cfg' cfg : TessConfig X Y}
    (h : ∀ (x : Fin X) (y : Fin Y), cfg' x y ≠ .defect → cfg' x y = cfg x y) :
    tessellationVolume P cfg' ≤ tessellationVolume P cfg := by
  rw [tessellationVolume_def, tessellationVolume_def]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hd : cfg' x y = .defect
  · rw [hd, cellVolume_defect]
    exact cellVolume_nonneg P (cfg x y)
  · rw [h x y hd]

/-- Total 3D volume of an `X × Y` tessellation vanishes if and only if every cell is in the flat
`defect` phase. -/
theorem tessellationVolume_eq_zero_iff (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y) :
    tessellationVolume P cfg = 0 ↔ ∀ (x : Fin X) (y : Fin Y), cfg x y = .defect := by
  rw [tessellationVolume_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ cellVolume_nonneg P (cfg x y))]
  constructor
  · intro h x y
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
      cellVolume_nonneg P (cfg x y')).mp (h x (Finset.mem_univ x)) y (Finset.mem_univ y)
    exact (cellVolume_eq_zero_iff P (cfg x y)).mp hx
  · intro h x _
    exact Finset.sum_eq_zero fun y _ ↦ (cellVolume_eq_zero_iff P (cfg x y)).mpr (h x y)

private lemma validConfigs_nonempty_aux (P : TMPParams) (X Y : ℕ) :
    (validConfigs P X Y).Nonempty := by
  refine ⟨fun _ _ ↦ .tmp, ?_⟩
  rw [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent]
  exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

private lemma card_validConfigs_pos_aux (P : TMPParams) (X Y : ℕ) :
    0 < #(validConfigs P X Y) :=
  Finset.card_pos.mpr (validConfigs_nonempty_aux P X Y)

private lemma flipTessConfig_mem_validConfigs (P : TMPParams) (fb fg : Bool) {X Y : ℕ}
    {cfg : TessConfig X Y} (hcfg : cfg ∈ validConfigs P X Y) :
    flipTessConfig fb fg cfg ∈ validConfigs P X Y := by
  rw [mem_validConfigs_iff] at hcfg ⊢
  exact (isFaceBoundaryValid_flipTessConfig_iff P fb fg cfg).mpr hcfg

/-- **Uniform single-cell marginal**: by the regular Klein four-group symmetry `flipTessConfig`,
for every cell `(x₀, y₀)` and phase `s : CellPhase`, exactly one-fourth of all valid `X × Y`
configurations assign phase `s` to cell `(x₀, y₀)`. -/
theorem four_mul_card_validConfigs_cell_eq (P : TMPParams) {X Y : ℕ}
    (x₀ : Fin X) (y₀ : Fin Y) (s : CellPhase) :
    4 * #((validConfigs P X Y).filter fun cfg ↦ cfg x₀ y₀ = s) = #(validConfigs P X Y) := by
  have hfiber_eq : ∀ s' : CellPhase,
      #((validConfigs P X Y).filter fun cfg ↦ cfg x₀ y₀ = s') =
        #((validConfigs P X Y).filter fun cfg ↦ cfg x₀ y₀ = s) := by
    intro s'
    obtain ⟨fb, fg, hflip⟩ := CellPhase.exists_flipCreases_eq s' s
    refine Finset.card_bij (fun cfg _ ↦ flipTessConfig fb fg cfg) ?_ ?_ ?_
    · intro cfg hcfg
      rcases Finset.mem_filter.mp hcfg with ⟨hv, hval⟩
      exact Finset.mem_filter.mpr ⟨flipTessConfig_mem_validConfigs P fb fg hv, by
        rw [flipTessConfig_apply, hval, hflip]⟩
    · intro c₁ _ c₂ _ heq
      have hinv := congrArg (flipTessConfig fb fg) heq
      simpa only [flipTessConfig_involutive] using hinv
    · intro cfg hcfg
      rcases Finset.mem_filter.mp hcfg with ⟨hv, hval⟩
      refine ⟨flipTessConfig fb fg cfg, Finset.mem_filter.mpr
        ⟨flipTessConfig_mem_validConfigs P fb fg hv, ?_⟩, flipTessConfig_involutive fb fg cfg⟩
      rw [flipTessConfig_apply, hval, ← hflip, CellPhase.flipCreases_involutive]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := validConfigs P X Y) (t := Finset.univ)
    (f := fun cfg : TessConfig X Y ↦ cfg x₀ y₀) (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart, Finset.sum_congr rfl (fun s' _ ↦ hfiber_eq s'), Finset.sum_const,
    Finset.card_univ, card_cellPhase, smul_eq_mul]

/-- Across all valid `X × Y` configurations, the sum of `defectCount` multiplied by `4` equals
`(X * Y) * #(validConfigs P X Y)`. -/
theorem four_mul_sum_defectCount_validConfigs (P : TMPParams) (X Y : ℕ) :
    4 * (∑ cfg ∈ validConfigs P X Y, defectCount cfg) =
      (X * Y) * #(validConfigs P X Y) := by
  have hsum : ∑ cfg ∈ validConfigs P X Y, defectCount cfg =
      ∑ p : Fin X × Fin Y, #((validConfigs P X Y).filter fun cfg ↦ cfg p.1 p.2 = .defect) := by
    simp_rw [defectCount_eq_sum_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_filter]
  rw [hsum, Finset.mul_sum]
  simp_rw [four_mul_card_validConfigs_cell_eq P _ _ .defect]
  simp [Finset.sum_const, Fintype.card_prod]

/-- **Exact `1 / 4` mean defect fraction**: for every `0 < X` and `0 < Y`, the arithmetic mean of
`defectRatio` over `validConfigs P X Y` equals `1 / 4`. -/
theorem mean_defectRatio_eq_quarter (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    (∑ cfg ∈ validConfigs P X Y, defectRatio cfg) / (#(validConfigs P X Y) : ℝ) = 1 / 4 := by
  have hXY_ne : ((X * Y : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hX hY).ne'
  have hV_ne : (#(validConfigs P X Y) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_validConfigs_pos_aux P X Y).ne'
  have hcast : (4 : ℝ) * (∑ cfg ∈ validConfigs P X Y, (defectCount cfg : ℝ)) =
      ((X * Y : ℕ) : ℝ) * (#(validConfigs P X Y) : ℝ) := by
    exact_mod_cast four_mul_sum_defectCount_validConfigs P X Y
  simp_rw [defectRatio_def, ← Finset.sum_div]
  rw [div_div, div_eq_iff (mul_ne_zero hXY_ne hV_ne)]
  linarith

/-! ### 2. Pairwise Independence Off Rows/Anti-Diagonals and `1 / 4` Concentration as `N → ∞` -/

private lemma card_validConfigs_filter_eq_card_bits (P : TMPParams) {X Y : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (q : TessConfig X Y → Prop) [DecidablePred q] :
    #((validConfigs P X Y).filter q) =
      #(Finset.univ.filter fun bits : (Fin Y → Bool) × (Fin (X + Y - 1) → Bool) ↦
        q ((validConfigsEquivBits P hX hY).symm bits).1) := by
  symm
  refine Finset.card_bij (fun bits _ ↦ ((validConfigsEquivBits P hX hY).symm bits).1) ?_ ?_ ?_
  · intro bits hbits
    have hq := (Finset.mem_filter.mp hbits).2
    exact Finset.mem_filter.mpr
      ⟨(mem_validConfigs_iff P _).mpr ((validConfigsEquivBits P hX hY).symm bits).2, hq⟩
  · intro b₁ _ b₂ _ heq
    exact (validConfigsEquivBits P hX hY).symm.injective (Subtype.ext heq)
  · intro cfg hcfg
    rcases Finset.mem_filter.mp hcfg with ⟨hmem, hq⟩
    have hv : IsFaceBoundaryValid P cfg := (mem_validConfigs_iff P cfg).mp hmem
    refine ⟨validConfigsEquivBits P hX hY ⟨cfg, hv⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [Equiv.symm_apply_apply] using hq
    · simp only [Equiv.symm_apply_apply]

/-- **Pairwise defect independence off shared rows and anti-diagonals**: if two cells `(x₁, y₁)`
and `(x₂, y₂)` lie in distinct rows (`y₁ ≠ y₂`) and on distinct anti-diagonals
(`(x₁ : ℕ) + (y₁ : ℕ) ≠ (x₂ : ℕ) + (y₂ : ℕ)`), then exactly `1 / 16` of all valid configurations
have both cells in the `defect` phase. -/
theorem sixteen_mul_card_validConfigs_defect_pair (P : TMPParams) {X Y : ℕ}
    {x₁ x₂ : Fin X} {y₁ y₂ : Fin Y} (hy : y₁ ≠ y₂)
    (hd : (x₁ : ℕ) + (y₁ : ℕ) ≠ (x₂ : ℕ) + (y₂ : ℕ)) :
    16 * #((validConfigs P X Y).filter fun cfg ↦ cfg x₁ y₁ = .defect ∧ cfg x₂ y₂ = .defect) =
      #(validConfigs P X Y) := by
  have hX : 0 < X := Nat.zero_lt_of_lt x₁.isLt
  have hY : 0 < Y := Nat.zero_lt_of_lt y₁.isLt
  let d₁ : Fin (X + Y - 1) := antiDiagIdx x₁ y₁
  let d₂ : Fin (X + Y - 1) := antiDiagIdx x₂ y₂
  have hd' : d₁ ≠ d₂ := fun heq ↦ hd (by
    have hval := congrArg Fin.val heq
    simpa only [d₁, d₂, val_antiDiagIdx] using hval)
  let Bits := (Fin Y → Bool) × (Fin (X + Y - 1) → Bool)
  let Quad := (Bool × Bool) × (Bool × Bool)
  let proj : Bits → Quad := fun bits ↦ ((bits.1 y₁, bits.1 y₂), (bits.2 d₁, bits.2 d₂))
  let zeroQ : Quad := ((false, false), (false, false))
  let toggle : Quad → Bits → Bits := fun t bits ↦
    (fun y ↦ if y = y₁ then bne t.1.1 (bits.1 y)
        else if y = y₂ then bne t.1.2 (bits.1 y) else bits.1 y,
     fun d ↦ if d = d₁ then bne t.2.1 (bits.2 d)
        else if d = d₂ then bne t.2.2 (bits.2 d) else bits.2 d)
  have htoggle_inv : ∀ (t : Quad) (bits : Bits), toggle t (toggle t bits) = bits := by
    intro t ⟨g, b⟩
    ext y <;> dsimp only [toggle]
    · split_ifs <;> cases t.1.1 <;> cases t.1.2 <;> cases g y <;> rfl
    · split_ifs <;> cases t.2.1 <;> cases t.2.2 <;> cases b _ <;> rfl
  have hproj_toggle : ∀ (t : Quad) (bits : Bits),
      proj (toggle t bits) =
        ((bne t.1.1 (bits.1 y₁), bne t.1.2 (bits.1 y₂)),
         (bne t.2.1 (bits.2 d₁), bne t.2.2 (bits.2 d₂))) := by
    intro t bits
    simp only [proj, toggle, ↓reduceIte, hy.symm, hd'.symm]
  have hfiber_eq : ∀ t : Quad,
      #(Finset.univ.filter fun bits : Bits ↦ proj bits = t) =
        #(Finset.univ.filter fun bits : Bits ↦ proj bits = zeroQ) := by
    intro t
    symm
    refine Finset.card_bij (fun bits _ ↦ toggle t bits) ?_ ?_ ?_
    · intro bits hbits
      have hz : proj bits = zeroQ := (Finset.mem_filter.mp hbits).2
      have hy1 : bits.1 y₁ = false := congrArg (fun q : Quad ↦ q.1.1) hz
      have hy2 : bits.1 y₂ = false := congrArg (fun q : Quad ↦ q.1.2) hz
      have hd1 : bits.2 d₁ = false := congrArg (fun q : Quad ↦ q.2.1) hz
      have hd2 : bits.2 d₂ = false := congrArg (fun q : Quad ↦ q.2.2) hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hproj_toggle, hy1, hy2, hd1, hd2]
      rcases t with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    · intro b₁ _ b₂ _ heq
      have hinv := congrArg (toggle t) heq
      simpa only [htoggle_inv] using hinv
    · intro bits hbits
      have ht : proj bits = t := (Finset.mem_filter.mp hbits).2
      refine ⟨toggle t bits, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htoggle_inv t bits⟩
      rw [hproj_toggle, ← ht]
      rcases bits with ⟨g, b⟩
      dsimp only [proj, zeroQ]
      simp
  have hcard_all : #(validConfigs P X Y) = #(Finset.univ : Finset Bits) := by
    have hall := card_validConfigs_filter_eq_card_bits P hX hY (fun _ ↦ True)
    simpa only [Finset.filter_true_of_mem (fun _ _ ↦ trivial)] using hall
  have hcard_def :
      #((validConfigs P X Y).filter fun cfg ↦ cfg x₁ y₁ = .defect ∧ cfg x₂ y₂ = .defect) =
        #(Finset.univ.filter fun bits : Bits ↦ proj bits = zeroQ) := by
    rw [card_validConfigs_filter_eq_card_bits P hX hY]
    congr 1
    ext ⟨g, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, validConfigsEquivBits_symm_apply_coe,
      CellPhase.eq_iff_blueOpen_and_greenOpen, CellPhase.blueOpen_ofCreases,
      CellPhase.greenOpen_ofCreases, CellPhase.blueOpen_defect, CellPhase.greenOpen_defect]
    dsimp only [proj, zeroQ, d₁, d₂]
    cases g y₁ <;> cases g y₂ <;>
      cases b (antiDiagIdx x₁ y₁) <;> cases b (antiDiagIdx x₂ y₂) <;> decide
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset Bits)) (t := (Finset.univ : Finset Quad))
    (f := proj) (fun _ _ ↦ Finset.mem_univ _)
  have hquad_card : Fintype.card Quad = 16 := by decide
  rw [hcard_def, hcard_all, hpart, Finset.sum_congr rfl (fun t _ ↦ hfiber_eq t),
    Finset.sum_const, Finset.card_univ, hquad_card, smul_eq_mul]

/-- Centered defect indicators at `(x₁, y₁)` and `(x₂, y₂)` are uncorrelated over
`validConfigs P X Y` whenever `y₁ ≠ y₂` and `(x₁ : ℕ) + (y₁ : ℕ) ≠ (x₂ : ℕ) + (y₂ : ℕ)`. -/
theorem sum_centered_defect_indicator_mul_eq_zero (P : TMPParams) {X Y : ℕ}
    {x₁ x₂ : Fin X} {y₁ y₂ : Fin Y} (hy : y₁ ≠ y₂)
    (hd : (x₁ : ℕ) + (y₁ : ℕ) ≠ (x₂ : ℕ) + (y₂ : ℕ)) :
    ∑ cfg ∈ validConfigs P X Y,
      ((if cfg x₁ y₁ = .defect then (1 : ℝ) else 0) - 1 / 4) *
        ((if cfg x₂ y₂ = .defect then (1 : ℝ) else 0) - 1 / 4) = 0 := by
  have h1 : (4 : ℝ) *
      (#((validConfigs P X Y).filter fun cfg ↦ cfg x₁ y₁ = .defect) : ℝ) =
      (#(validConfigs P X Y) : ℝ) := by
    exact_mod_cast four_mul_card_validConfigs_cell_eq P x₁ y₁ .defect
  have h2 : (4 : ℝ) *
      (#((validConfigs P X Y).filter fun cfg ↦ cfg x₂ y₂ = .defect) : ℝ) =
      (#(validConfigs P X Y) : ℝ) := by
    exact_mod_cast four_mul_card_validConfigs_cell_eq P x₂ y₂ .defect
  have h12 : (16 : ℝ) *
      (#((validConfigs P X Y).filter fun cfg ↦
        cfg x₁ y₁ = .defect ∧ cfg x₂ y₂ = .defect) : ℝ) =
      (#(validConfigs P X Y) : ℝ) := by
    exact_mod_cast sixteen_mul_card_validConfigs_defect_pair P hy hd
  have hprod_ind : ∀ cfg : TessConfig X Y,
      (if cfg x₁ y₁ = .defect then (1 : ℝ) else 0) *
        (if cfg x₂ y₂ = .defect then (1 : ℝ) else 0) =
      if cfg x₁ y₁ = .defect ∧ cfg x₂ y₂ = .defect then 1 else 0 := by
    intro cfg
    by_cases ha : cfg x₁ y₁ = .defect <;> by_cases hb : cfg x₂ y₂ = .defect <;> simp [ha, hb]
  have hexpand : ∀ cfg : TessConfig X Y,
      ((if cfg x₁ y₁ = .defect then (1 : ℝ) else 0) - 1 / 4) *
        ((if cfg x₂ y₂ = .defect then (1 : ℝ) else 0) - 1 / 4) =
      (if cfg x₁ y₁ = .defect ∧ cfg x₂ y₂ = .defect then (1 : ℝ) else 0) -
        (1 / 4 : ℝ) * (if cfg x₁ y₁ = .defect then (1 : ℝ) else 0) -
        (1 / 4 : ℝ) * (if cfg x₂ y₂ = .defect then (1 : ℝ) else 0) + (1 / 16 : ℝ) := by
    intro cfg
    calc ((if cfg x₁ y₁ = .defect then (1 : ℝ) else 0) - 1 / 4) *
          ((if cfg x₂ y₂ = .defect then (1 : ℝ) else 0) - 1 / 4)
        = (if cfg x₁ y₁ = .defect then (1 : ℝ) else 0) *
            (if cfg x₂ y₂ = .defect then (1 : ℝ) else 0) -
          (1 / 4 : ℝ) * (if cfg x₁ y₁ = .defect then (1 : ℝ) else 0) -
          (1 / 4 : ℝ) * (if cfg x₂ y₂ = .defect then (1 : ℝ) else 0) + (1 / 16 : ℝ) := by ring
      _ = _ := by rw [hprod_ind cfg]
  have hsum_ind : ∀ p : TessConfig X Y → Prop, ∀ [DecidablePred p],
      (∑ cfg ∈ validConfigs P X Y, if p cfg then (1 : ℝ) else 0) =
        (#((validConfigs P X Y).filter p) : ℝ) := by
    intro p _
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    by_cases hp : p cfg <;> simp [hp]
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hsum_ind, hsum_ind, hsum_ind,
    Finset.sum_const, nsmul_eq_mul]
  linarith

private lemma card_correlated_cell_pairs_le (N : ℕ) :
    #(Finset.univ.filter fun pq : (Fin N × Fin N) × (Fin N × Fin N) ↦
        pq.1.2 = pq.2.2 ∨ (pq.1.1 : ℕ) + (pq.1.2 : ℕ) = (pq.2.1 : ℕ) + (pq.2.2 : ℕ)) ≤
      2 * (N * N * N) := by
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  have hrow : #(Finset.univ.filter fun pq : (Fin N × Fin N) × (Fin N × Fin N) ↦
      pq.1.2 = pq.2.2) ≤ N * N * N := by
    have hinj : #(Finset.univ.filter fun pq : (Fin N × Fin N) × (Fin N × Fin N) ↦
        pq.1.2 = pq.2.2) ≤ #(Finset.univ : Finset (Fin N × Fin N × Fin N)) := by
      refine Finset.card_le_card_of_injOn (fun pq ↦ (pq.1.1, pq.1.2, pq.2.1))
        (fun _ _ ↦ Finset.mem_univ _) ?_
      rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hp ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ hq heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hp hq
      rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
      rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
      subst hp hq
      rfl
    simpa [Fintype.card_prod, mul_assoc] using hinj
  have hdiag : #(Finset.univ.filter fun pq : (Fin N × Fin N) × (Fin N × Fin N) ↦
      (pq.1.1 : ℕ) + (pq.1.2 : ℕ) = (pq.2.1 : ℕ) + (pq.2.2 : ℕ)) ≤ N * N * N := by
    have hinj : #(Finset.univ.filter fun pq : (Fin N × Fin N) × (Fin N × Fin N) ↦
        (pq.1.1 : ℕ) + (pq.1.2 : ℕ) = (pq.2.1 : ℕ) + (pq.2.2 : ℕ)) ≤
        #(Finset.univ : Finset (Fin N × Fin N × Fin N)) := by
      refine Finset.card_le_card_of_injOn (fun pq ↦ (pq.1.1, pq.1.2, pq.2.1))
        (fun _ _ ↦ Finset.mem_univ _) ?_
      rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hp ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ hq heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hp hq
      rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
      rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
      change (x₁ : ℕ) + (y₁ : ℕ) = (x₂ : ℕ) + (y₂ : ℕ) at hp
      change (x₁ : ℕ) + (y₁ : ℕ) = (x₂ : ℕ) + (y₂' : ℕ) at hq
      have hy2 : y₂ = y₂' := Fin.ext (by omega)
      subst hy2
      rfl
    simpa [Fintype.card_prod, mul_assoc] using hinj
  omega

/-- **Variance bound for `defectRatio` on `N × N` tessellations**: for every `0 < N`, the average
squared deviation of `defectRatio` from `1 / 4` over `validConfigs P N N` is at most `2 / N`. -/
theorem sum_sq_defectRatio_sub_quarter_le (P : TMPParams) {N : ℕ} (hN : 0 < N) :
    (∑ cfg ∈ validConfigs P N N, (defectRatio cfg - 1 / 4) ^ 2) /
      (#(validConfigs P N N) : ℝ) ≤ 2 / (N : ℝ) := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNN_pos : (0 : ℝ) < ((N * N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hN hN)
  have hV_pos : (0 : ℝ) < (#(validConfigs P N N) : ℝ) :=
    Nat.cast_pos.mpr (card_validConfigs_pos_aux P N N)
  let Z : TessConfig N N → Fin N × Fin N → ℝ :=
    fun cfg p ↦ (if cfg p.1 p.2 = .defect then (1 : ℝ) else 0) - 1 / 4
  have hZ_mul_le : ∀ (cfg : TessConfig N N) (p q : Fin N × Fin N), Z cfg p * Z cfg q ≤ 1 := by
    intro cfg p q
    dsimp only [Z]
    by_cases hp : cfg p.1 p.2 = .defect <;> by_cases hq : cfg q.1 q.2 = .defect <;>
      simp only [hp, hq, ↓reduceIte] <;> norm_num
  have hratio_eq : ∀ cfg : TessConfig N N,
      defectRatio cfg - 1 / 4 = (∑ p : Fin N × Fin N, Z cfg p) / ((N * N : ℕ) : ℝ) := by
    intro cfg
    have hcard : (#(Finset.univ : Finset (Fin N × Fin N)) : ℝ) = ((N * N : ℕ) : ℝ) := by
      simp [Fintype.card_prod]
    have hcnt : (defectCount cfg : ℝ) =
        ∑ p : Fin N × Fin N, if cfg p.1 p.2 = .defect then (1 : ℝ) else 0 := by
      rw [defectCount_eq_sum_ite, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : cfg p.1 p.2 = .defect <;> simp [hp]
    dsimp only [Z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← hcnt, defectRatio_def,
      sub_div, mul_comm ((N * N : ℕ) : ℝ), mul_div_cancel_right₀ _ hNN_pos.ne']
  have hsq_expand : ∀ cfg : TessConfig N N,
      (defectRatio cfg - 1 / 4) ^ 2 =
        (∑ pq : (Fin N × Fin N) × (Fin N × Fin N), Z cfg pq.1 * Z cfg pq.2) /
          (((N * N : ℕ) : ℝ) ^ 2) := by
    intro cfg
    rw [hratio_eq cfg, div_pow]
    congr 1
    rw [sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let corr := Finset.univ.filter fun pq : (Fin N × Fin N) × (Fin N × Fin N) ↦
    pq.1.2 = pq.2.2 ∨ (pq.1.1 : ℕ) + (pq.1.2 : ℕ) = (pq.2.1 : ℕ) + (pq.2.2 : ℕ)
  have hsum_num :
      ∑ cfg ∈ validConfigs P N N,
        (∑ pq : (Fin N × Fin N) × (Fin N × Fin N), Z cfg pq.1 * Z cfg pq.2) ≤
      (2 * (N : ℝ) ^ 3) * (#(validConfigs P N N) : ℝ) := by
    rw [Finset.sum_comm]
    have hsplit : ∑ pq : (Fin N × Fin N) × (Fin N × Fin N),
          (∑ cfg ∈ validConfigs P N N, Z cfg pq.1 * Z cfg pq.2) =
        ∑ pq ∈ corr, (∑ cfg ∈ validConfigs P N N, Z cfg pq.1 * Z cfg pq.2) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun pq _ hpq ↦ ?_
      have hnot : ¬ (pq.1.2 = pq.2.2 ∨
          (pq.1.1 : ℕ) + (pq.1.2 : ℕ) = (pq.2.1 : ℕ) + (pq.2.2 : ℕ)) := by
        simpa only [corr, Finset.mem_filter, Finset.mem_univ, true_and] using hpq
      push Not at hnot
      exact sum_centered_defect_indicator_mul_eq_zero P hnot.1 hnot.2
    rw [hsplit]
    calc ∑ pq ∈ corr, (∑ cfg ∈ validConfigs P N N, Z cfg pq.1 * Z cfg pq.2)
        ≤ ∑ _ ∈ corr, (#(validConfigs P N N) : ℝ) := by
          refine Finset.sum_le_sum fun pq _ ↦ ?_
          calc ∑ cfg ∈ validConfigs P N N, Z cfg pq.1 * Z cfg pq.2
              ≤ ∑ _ ∈ validConfigs P N N, (1 : ℝ) :=
                Finset.sum_le_sum fun cfg _ ↦ hZ_mul_le cfg pq.1 pq.2
            _ = (#(validConfigs P N N) : ℝ) := by simp
      _ = (#corr : ℝ) * (#(validConfigs P N N) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (N : ℝ) ^ 3) * (#(validConfigs P N N) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hV_pos.le
          have hcorr_nat := card_correlated_cell_pairs_le N
          have hcorr_real : (#corr : ℝ) ≤ (2 * (N * N * N) : ℕ) := Nat.cast_le.mpr hcorr_nat
          simpa [pow_three, mul_assoc] using hcorr_real
  simp_rw [hsq_expand, ← Finset.sum_div]
  rw [div_div]
  have hden_pos : 0 < ((N * N : ℕ) : ℝ) ^ 2 * (#(validConfigs P N N) : ℝ) :=
    mul_pos (pow_pos hNN_pos 2) hV_pos
  rw [div_le_div_iff₀ hden_pos hNR_pos]
  have hNN_cast : ((N * N : ℕ) : ℝ) = (N : ℝ) * (N : ℝ) := Nat.cast_mul N N
  rw [hNN_cast]
  nlinarith [mul_le_mul_of_nonneg_right hsum_num hNR_pos.le]

private lemma tendsto_const_div_nat_atTop_zero (c : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ c / (N : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|c| / ε)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_gt : |c| / ε < (N : ℝ) := hN₀.trans_le (by exact_mod_cast (le_max_left N₀ 1).trans hN)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
  have hmul := (div_lt_iff₀ hε).mp hN_gt
  linarith

/-- **Asymptotic `1 / 4` concentration of defect density**: for every `ε > 0`, as `N → ∞`, the
proportion of valid `N × N` configurations satisfying `|defectRatio cfg - 1 / 4| < ε` converges to
`1`. -/
theorem tendsto_prop_defectRatio_near_quarter (P : TMPParams) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (#((validConfigs P N N).filter fun cfg ↦ |defectRatio cfg - 1 / 4| < ε) : ℝ) /
          (#(validConfigs P N N) : ℝ))
      Filter.atTop (nhds 1) := by
  have hlow_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ 1 - (2 / ε ^ 2) / (N : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_div_nat_atTop_zero (2 / ε ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN : 0 < N := Nat.pos_of_ne_zero (by omega)
    have hV_pos : (0 : ℝ) < (#(validConfigs P N N) : ℝ) :=
      Nat.cast_pos.mpr (card_validConfigs_pos_aux P N N)
    let good := (validConfigs P N N).filter fun cfg ↦ |defectRatio cfg - 1 / 4| < ε
    let bad := (validConfigs P N N).filter fun cfg ↦ ¬ |defectRatio cfg - 1 / 4| < ε
    have hpart_nat : #good + #bad = #(validConfigs P N N) :=
      Finset.card_filter_add_card_filter_not _
    have hpart : (#good : ℝ) / (#(validConfigs P N N) : ℝ) =
        1 - (#bad : ℝ) / (#(validConfigs P N N) : ℝ) := by
      have hcast : (#good : ℝ) + (#bad : ℝ) = (#(validConfigs P N N) : ℝ) := by
        exact_mod_cast hpart_nat
      rw [eq_sub_iff_add_eq, ← add_div, hcast, div_self hV_pos.ne']
    have hmarkov : (#bad : ℝ) * ε ^ 2 ≤
        ∑ cfg ∈ validConfigs P N N, (defectRatio cfg - 1 / 4) ^ 2 := by
      calc (#bad : ℝ) * ε ^ 2
          = ∑ _ ∈ bad, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ cfg ∈ bad, (defectRatio cfg - 1 / 4) ^ 2 := by
            refine Finset.sum_le_sum fun cfg hcfg ↦ ?_
            have hge : ε ≤ |defectRatio cfg - 1 / 4| :=
              le_of_not_gt (Finset.mem_filter.mp hcfg).2
            calc ε ^ 2 ≤ |defectRatio cfg - 1 / 4| ^ 2 := pow_le_pow_left₀ hε.le hge 2
              _ = (defectRatio cfg - 1 / 4) ^ 2 := sq_abs _
        _ ≤ ∑ cfg ∈ validConfigs P N N, (defectRatio cfg - 1 / 4) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ sq_nonneg _)
    have hbad_div : (#bad : ℝ) / (#(validConfigs P N N) : ℝ) ≤ (2 / ε ^ 2) / (N : ℝ) := by
      have hε2_pos : 0 < ε ^ 2 := pow_pos hε 2
      have hdiv1 : (#bad : ℝ) * ε ^ 2 / (#(validConfigs P N N) : ℝ) ≤ 2 / (N : ℝ) :=
        (div_le_div_iff_of_pos_right hV_pos).mpr hmarkov |>.trans
          (sum_sq_defectRatio_sub_quarter_le P hN)
      rw [mul_div_right_comm] at hdiv1
      have hdiv2 := (le_div_iff₀ hε2_pos).mpr hdiv1
      rwa [div_right_comm] at hdiv2
    change 1 - (2 / ε ^ 2) / (N : ℝ) ≤ (#good : ℝ) / (#(validConfigs P N N) : ℝ)
    rw [hpart]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N _
    have hV_pos : (0 : ℝ) < (#(validConfigs P N N) : ℝ) :=
      Nat.cast_pos.mpr (card_validConfigs_pos_aux P N N)
    rw [div_le_one hV_pos]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-! ### 3. Position-Dependent Defect Occurrence and `6 × 6` Spatial Peak Transition -/

/-- Number of valid `X × Y` configurations with exactly `k` defect cells in which cell `(x, y)` is
in the `defect` phase. -/
noncomputable def defectOccurrenceAt (P : TMPParams) (X Y k : ℕ) (x : Fin X) (y : Fin Y) : ℕ :=
  #((validConfigs P X Y).filter fun cfg ↦ defectCount cfg = k ∧ cfg x y = .defect)

/-- Definitional expansion of `Papers.arxiv_2107_05139.defectOccurrenceAt`. -/
theorem defectOccurrenceAt_def (P : TMPParams) (X Y k : ℕ) (x : Fin X) (y : Fin Y) :
    defectOccurrenceAt P X Y k x y =
      #((validConfigs P X Y).filter fun cfg ↦ defectCount cfg = k ∧ cfg x y = .defect) := rfl

/-- Total number of valid `X × Y` configurations having exactly `k` defect cells. -/
noncomputable def defectBudgetTotal (P : TMPParams) (X Y k : ℕ) : ℕ :=
  #((validConfigs P X Y).filter fun cfg ↦ defectCount cfg = k)

/-- Definitional expansion of `Papers.arxiv_2107_05139.defectBudgetTotal`. -/
theorem defectBudgetTotal_def (P : TMPParams) (X Y k : ℕ) :
    defectBudgetTotal P X Y k = #((validConfigs P X Y).filter fun cfg ↦ defectCount cfg = k) := rfl

/-- Anti-diagonal defect weight for fixed row green bits `g : Fin Y → Bool`: the number of cells on
anti-diagonal `d` whose row has `g y = false`. -/
def diagZeroWeight (X : ℕ) {Y : ℕ} (g : Fin Y → Bool) (d : Fin (X + Y - 1)) : ℕ :=
  #(Finset.univ.filter fun p : Fin X × Fin Y ↦ (p.1 : ℕ) + (p.2 : ℕ) = (d : ℕ) ∧ g p.2 = false)

/-- Definitional expansion of `Papers.arxiv_2107_05139.diagZeroWeight`. -/
theorem diagZeroWeight_def (X : ℕ) {Y : ℕ} (g : Fin Y → Bool) (d : Fin (X + Y - 1)) :
    diagZeroWeight X g d =
      #(Finset.univ.filter fun p : Fin X × Fin Y ↦
        (p.1 : ℕ) + (p.2 : ℕ) = (d : ℕ) ∧ g p.2 = false) := rfl

/-- Under `validConfigsEquivBits P hX hY`, the defect count of the configuration generated by
`(g, b)` decomposes additively over anti-diagonals `d` with `b d = false`. -/
theorem defectCount_validConfigsEquivBits_symm (P : TMPParams) {X Y : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (g : Fin Y → Bool) (b : Fin (X + Y - 1) → Bool) :
    defectCount ((validConfigsEquivBits P hX hY).symm (g, b)).1 =
      ∑ d : Fin (X + Y - 1), if b d then 0 else diagZeroWeight X g d := by
  rw [defectCount_def]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun p : Fin X × Fin Y ↦
      ((validConfigsEquivBits P hX hY).symm (g, b)).1 p.1 p.2 = .defect)
    (t := (Finset.univ : Finset (Fin (X + Y - 1))))
    (f := fun p : Fin X × Fin Y ↦ antiDiagIdx p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.filter_filter]
  have hcond : ∀ p : Fin X × Fin Y,
      (((validConfigsEquivBits P hX hY).symm (g, b)).1 p.1 p.2 = .defect ∧
        antiDiagIdx p.1 p.2 = d) ↔
      (b d = false ∧ ((p.1 : ℕ) + (p.2 : ℕ) = (d : ℕ) ∧ g p.2 = false)) := by
    intro p
    rw [validConfigsEquivBits_symm_apply_coe, CellPhase.eq_iff_blueOpen_and_greenOpen,
      CellPhase.blueOpen_ofCreases, CellPhase.greenOpen_ofCreases,
      CellPhase.blueOpen_defect, CellPhase.greenOpen_defect, Fin.ext_iff, val_antiDiagIdx]
    constructor
    · rintro ⟨⟨hb, hg⟩, hd⟩
      have hbd : b d = false := by
        have heq : antiDiagIdx p.1 p.2 = d := Fin.ext hd
        rwa [← heq]
      exact ⟨hbd, hd, hg⟩
    · rintro ⟨hbd, hd, hg⟩
      have heq : antiDiagIdx p.1 p.2 = d := Fin.ext hd
      exact ⟨⟨heq.symm ▸ hbd, hg⟩, hd⟩
  simp_rw [hcond]
  cases hbd : b d
  · simp only [Bool.false_eq_true, ↓reduceIte, true_and, diagZeroWeight_def]
  · simp

/-- Coefficient at degree `k` of a univariate generating polynomial represented as `List ℕ`. -/
def dpPolyCoeff : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => dpPolyCoeff xs k

/-- Coefficientwise sum of two generating polynomials represented as `List ℕ`. -/
def dpPolyAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: dpPolyAdd xs ys

private lemma dpPolyCoeff_dpPolyAdd (xs ys : List ℕ) (k : ℕ) :
    dpPolyCoeff (dpPolyAdd xs ys) k = dpPolyCoeff xs k + dpPolyCoeff ys k := by
  induction xs generalizing ys k with
  | nil => simp [dpPolyAdd, dpPolyCoeff]
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases k <;> simp [dpPolyAdd, dpPolyCoeff]
    | cons y ys =>
      cases k with
      | zero => simp [dpPolyAdd, dpPolyCoeff]
      | succ k => simp [dpPolyAdd, dpPolyCoeff, ih]

private lemma dpPolyCoeff_replicate_zero_append (w : ℕ) (xs : List ℕ) (k : ℕ) :
    dpPolyCoeff (List.replicate w 0 ++ xs) k = if w ≤ k then dpPolyCoeff xs (k - w) else 0 := by
  induction w generalizing k with
  | zero => simp
  | succ w ih =>
    cases k with
    | zero => simp [List.replicate_succ, dpPolyCoeff]
    | succ k =>
      simp only [List.replicate_succ, List.cons_append, dpPolyCoeff, ih,
        Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

/-- Subset-sum generating polynomial for `b : Fin D → Bool`, where `allow d = false` forces
`b d = false` and `b d = false` contributes weight `w d`. -/
def dpSubsetSumPoly : (D : ℕ) → (Fin D → Bool) → (Fin D → ℕ) → List ℕ
  | 0, _, _ => [1]
  | D + 1, allow, w =>
      let rest := dpSubsetSumPoly D (fun i ↦ allow i.succ) (fun i ↦ w i.succ)
      let shifted := List.replicate (w 0) 0 ++ rest
      if allow 0 then dpPolyAdd rest shifted else shifted

private lemma dpPolyCoeff_dpSubsetSumPoly (D : ℕ) (allow : Fin D → Bool) (w : Fin D → ℕ)
    (k : ℕ) :
    dpPolyCoeff (dpSubsetSumPoly D allow w) k =
      #(Finset.univ.filter fun b : Fin D → Bool ↦
        (∀ d, b d = true → allow d = true) ∧ (∑ d : Fin D, if b d then 0 else w d) = k) := by
  induction D generalizing k with
  | zero =>
    have huniq : #(Finset.univ : Finset (Fin 0 → Bool)) = 1 := by simp
    cases k with
    | zero =>
      have htrue : (Finset.univ.filter fun b : Fin 0 → Bool ↦
          (∀ d, b d = true → allow d = true) ∧ (∑ d : Fin 0, if b d then 0 else w d) = 0) =
          Finset.univ := by
        ext b
        simp
      rw [htrue, huniq]
      rfl
    | succ k =>
      have hempty : (Finset.univ.filter fun b : Fin 0 → Bool ↦
          (∀ d, b d = true → allow d = true) ∧ (∑ d : Fin 0, if b d then 0 else w d) = k + 1) =
          ∅ := by
        ext b
        simp
      rw [hempty]
      rfl
  | succ D ih =>
    let P_pred (b : Fin (D + 1) → Bool) : Prop :=
      (∀ d, b d = true → allow d = true) ∧ (∑ d : Fin (D + 1), if b d then 0 else w d) = k
    have hsplit : #(Finset.univ.filter P_pred) =
        #((Finset.univ.filter P_pred).filter fun b ↦ b 0 = true) +
        #((Finset.univ.filter P_pred).filter fun b ↦ ¬ b 0 = true) :=
      (Finset.card_filter_add_card_filter_not _).symm
    have htrue_branch :
        #((Finset.univ.filter P_pred).filter fun b ↦ b 0 = true) =
          if allow 0 then
            #(Finset.univ.filter fun b' : Fin D → Bool ↦
              (∀ d, b' d = true → allow d.succ = true) ∧
              (∑ d : Fin D, if b' d then 0 else w d.succ) = k)
          else 0 := by
      cases h0 : allow 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
          Finset.mem_filter, Finset.mem_univ, true_and, P_pred]
        rintro b ⟨hall, _⟩ hb0
        have := hall 0 hb0
        rw [h0] at this
        exact Bool.noConfusion this
      · simp only [↓reduceIte]
        symm
        refine Finset.card_bij (fun b' _ ↦ Fin.cons true b') ?_ ?_ ?_
        · intro b' hb'
          rcases Finset.mem_filter.mp hb' with ⟨_, hall', hsum'⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
          · intro d hd
            refine Fin.cases ?_ ?_ d hd
            · intro _; exact h0
            · intro i hi; exact hall' i hi
          · rw [Fin.sum_univ_succ]
            simpa using hsum'
        · intro b₁ _ b₂ _ heq
          funext i
          simpa using congrFun heq i.succ
        · intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbP, hb0⟩
          rcases Finset.mem_filter.mp hbP with ⟨_, hall, hsum⟩
          refine ⟨Fin.tail b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · intro i hi; exact hall i.succ hi
          · rw [Fin.sum_univ_succ] at hsum
            simp only [hb0, ↓reduceIte, zero_add] at hsum
            exact hsum
          · simpa only [hb0] using Fin.cons_self_tail b
    have hfalse_branch :
        #((Finset.univ.filter P_pred).filter fun b ↦ ¬ b 0 = true) =
          if w 0 ≤ k then
            #(Finset.univ.filter fun b' : Fin D → Bool ↦
              (∀ d, b' d = true → allow d.succ = true) ∧
              (∑ d : Fin D, if b' d then 0 else w d.succ) = k - w 0)
          else 0 := by
      by_cases hwk : w 0 ≤ k
      · simp only [hwk, ↓reduceIte]
        symm
        refine Finset.card_bij (fun b' _ ↦ Fin.cons false b') ?_ ?_ ?_
        · intro b' hb'
          rcases Finset.mem_filter.mp hb' with ⟨_, hall', hsum'⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
          · intro d hd
            refine Fin.cases ?_ ?_ d hd
            · intro hf; exact Bool.noConfusion hf
            · intro i hi; exact hall' i hi
          · rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.cons_succ, hsum']
            omega
        · intro b₁ _ b₂ _ heq
          funext i
          simpa using congrFun heq i.succ
        · intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbP, hb0_not⟩
          have hb0 : b 0 = false := Bool.eq_false_iff.mpr hb0_not
          rcases Finset.mem_filter.mp hbP with ⟨_, hall, hsum⟩
          refine ⟨Fin.tail b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · intro i hi; exact hall i.succ hi
          · rw [Fin.sum_univ_succ] at hsum
            simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hsum
            have hsum' : w 0 + (∑ d : Fin D, if Fin.tail b d then 0 else w d.succ) = k := hsum
            omega
          · simpa only [hb0] using Fin.cons_self_tail b
      · simp only [hwk, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
          Finset.mem_filter, Finset.mem_univ, true_and, P_pred]
        rintro b ⟨_, hsum⟩ hb0_not
        have hb0 : b 0 = false := Bool.eq_false_iff.mpr hb0_not
        rw [Fin.sum_univ_succ] at hsum
        simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hsum
        omega
    change dpPolyCoeff (dpSubsetSumPoly (D + 1) allow w) k = #(Finset.univ.filter P_pred)
    rw [hsplit, htrue_branch, hfalse_branch]
    dsimp only [dpSubsetSumPoly]
    cases h0 : allow 0
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, dpPolyCoeff_replicate_zero_append]
      split_ifs with hwk
      · exact ih (fun i ↦ allow i.succ) (fun i ↦ w i.succ) (k - w 0)
      · rfl
    · simp only [↓reduceIte, dpPolyCoeff_dpPolyAdd, dpPolyCoeff_replicate_zero_append]
      rw [ih (fun i ↦ allow i.succ) (fun i ↦ w i.succ) k]
      split_ifs with hwk
      · rw [ih (fun i ↦ allow i.succ) (fun i ↦ w i.succ) (k - w 0)]
      · rfl

/-- Computable structural-recursion sum over `Fin n`. -/
def dpSumFin : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + dpSumFin n (fun i ↦ f i.succ)

private lemma dpSumFin_eq_sum (n : ℕ) (f : Fin n → ℕ) :
    dpSumFin n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [dpSumFin]
  | succ n ih => rw [dpSumFin, Fin.sum_univ_succ, ih]

/-- Computable structural-recursion sum over Boolean bitvectors `Fin n → Bool`. -/
def dpSumBoolVecs : (n : ℕ) → ((Fin n → Bool) → ℕ) → ℕ
  | 0, f => f Fin.elim0
  | n + 1, f =>
      dpSumBoolVecs n (fun g ↦ f (Fin.cons false g)) +
      dpSumBoolVecs n (fun g ↦ f (Fin.cons true g))

private lemma dpSumBoolVecs_eq_sum (n : ℕ) (f : (Fin n → Bool) → ℕ) :
    dpSumBoolVecs n f = ∑ g : Fin n → Bool, f g := by
  induction n with
  | zero =>
    have huniq : ∀ g : Fin 0 → Bool, g = Fin.elim0 := fun g ↦ funext fun i ↦ i.elim0
    rw [dpSumBoolVecs, Fintype.sum_unique]
    exact congrArg f (huniq _).symm
  | succ n ih =>
    rw [dpSumBoolVecs, ih, ih, ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool)
      (fun p : Bool × (Fin n → Bool) ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

/-- Computable anti-diagonal weight evaluator equivalent to `diagZeroWeight`. -/
def dpDiagZeroWeight (X : ℕ) {Y : ℕ} (g : Fin Y → Bool) (d : ℕ) : ℕ :=
  dpSumFin Y fun y ↦ if !g y && decide ((y : ℕ) ≤ d ∧ d - (y : ℕ) < X) then 1 else 0

private lemma dpDiagZeroWeight_eq (X : ℕ) {Y : ℕ} (g : Fin Y → Bool) (d : Fin (X + Y - 1)) :
    dpDiagZeroWeight X g (d : ℕ) = diagZeroWeight X g d := by
  rw [dpDiagZeroWeight, dpSumFin_eq_sum, diagZeroWeight_def, Finset.card_filter,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  cases hgy : g y
  · simp only [Bool.not_false, Bool.true_and]
    by_cases hrange : (y : ℕ) ≤ (d : ℕ) ∧ (d : ℕ) - (y : ℕ) < X
    · simp only [hrange, and_self, decide_true, ↓reduceIte]
      symm
      rw [Finset.sum_eq_single ⟨(d : ℕ) - (y : ℕ), hrange.2⟩]
      · simp [Nat.sub_add_cancel hrange.1, hgy]
      · intro x _ hxne
        have hsum_ne : (x : ℕ) + (y : ℕ) ≠ (d : ℕ) := fun heq ↦
          hxne (Fin.ext (by dsimp only; omega))
        simp [hsum_ne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hrange, decide_false, Bool.false_eq_true, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hsum_ne : (x : ℕ) + (y : ℕ) ≠ (d : ℕ) := fun heq ↦
        hrange ⟨by omega, by have := x.isLt; omega⟩
      simp [hsum_ne]
  · simp [hgy]

/-- Computable subset-sum dynamic programming formula for `defectBudgetTotal P X Y k`, summing over
the `2^Y` row green bitvectors `g : Fin Y → Bool`. -/
def defectBudgetTotalDP (X Y k : ℕ) : ℕ :=
  dpSumBoolVecs Y fun g ↦
    dpPolyCoeff
      (dpSubsetSumPoly (X + Y - 1) (fun _ ↦ true) (fun d ↦ dpDiagZeroWeight X g (d : ℕ))) k

/-- Computable subset-sum dynamic programming formula for `defectOccurrenceAt P X Y k x y`, summing
over the `2^Y` row green bitvectors `g : Fin Y → Bool` with `g y = false` and forcing
`b (antiDiagIdx x y) = false`. -/
def defectOccurrenceAtDP (X Y k : ℕ) (x : Fin X) (y : Fin Y) : ℕ :=
  dpSumBoolVecs Y fun g ↦
    if g y then 0
    else
      dpPolyCoeff
        (dpSubsetSumPoly (X + Y - 1)
          (fun d ↦ decide ((d : ℕ) ≠ (x : ℕ) + (y : ℕ)))
          (fun d ↦ dpDiagZeroWeight X g (d : ℕ))) k

/-- Equivalence between `defectBudgetTotal P X Y k` and `defectBudgetTotalDP X Y k` for all
`0 < X`, `0 < Y`. -/
theorem defectBudgetTotal_eq_dp (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (k : ℕ) :
    defectBudgetTotal P X Y k = defectBudgetTotalDP X Y k := by
  rw [defectBudgetTotal_def, card_validConfigs_filter_eq_card_bits P hX hY,
    defectBudgetTotalDP, dpSumBoolVecs_eq_sum]
  simp_rw [dpPolyCoeff_dpSubsetSumPoly, dpDiagZeroWeight_eq]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [defectCount_validConfigsEquivBits_symm P hX hY g b]
  simp

/-- Equivalence between `defectOccurrenceAt P X Y k x y` and `defectOccurrenceAtDP X Y k x y` for
all `0 < X`, `0 < Y`. -/
theorem defectOccurrenceAt_eq_dp (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (k : ℕ)
    (x : Fin X) (y : Fin Y) :
    defectOccurrenceAt P X Y k x y = defectOccurrenceAtDP X Y k x y := by
  rw [defectOccurrenceAt_def, card_validConfigs_filter_eq_card_bits P hX hY,
    defectOccurrenceAtDP, dpSumBoolVecs_eq_sum]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  cases hgy : g y
  · simp only [Bool.false_eq_true, ↓reduceIte, dpPolyCoeff_dpSubsetSumPoly, dpDiagZeroWeight_eq,
      Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hall_iff :
        (∀ d : Fin (X + Y - 1), b d = true → decide ((d : ℕ) ≠ (x : ℕ) + (y : ℕ)) = true) ↔
          b (antiDiagIdx x y) = false := by
      constructor
      · intro hall
        cases hbd : b (antiDiagIdx x y)
        · rfl
        · have hc := hall (antiDiagIdx x y) hbd
          simp at hc
      · intro hb0 d hd
        rw [decide_eq_true_eq]
        intro heq
        have hd_eq : d = antiDiagIdx x y := Fin.ext heq
        rw [hd_eq, hb0] at hd
        exact Bool.noConfusion hd
    simp only [defectCount_validConfigsEquivBits_symm P hX hY g b,
      validConfigsEquivBits_symm_apply_coe, CellPhase.eq_iff_blueOpen_and_greenOpen,
      CellPhase.blueOpen_ofCreases, CellPhase.greenOpen_ofCreases,
      CellPhase.blueOpen_defect, CellPhase.greenOpen_defect, hgy, and_true, hall_iff]
    by_cases hsum : (∑ d : Fin (X + Y - 1), if b d then 0 else diagZeroWeight X g d) = k <;>
      by_cases hb0 : b (antiDiagIdx x y) = false <;> simp [hsum, hb0]
  · simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [validConfigsEquivBits_symm_apply_coe, CellPhase.eq_iff_blueOpen_and_greenOpen, hgy]

/-- Computable structural-recursion generating-polynomial sum over Boolean bitvectors
`Fin n → Bool`. -/
def dpSumList : (n : ℕ) → ((Fin n → Bool) → List ℕ) → List ℕ
  | 0, f => f Fin.elim0
  | n + 1, f =>
      dpPolyAdd (dpSumList n fun g ↦ f (Fin.cons false g))
        (dpSumList n fun g ↦ f (Fin.cons true g))

private lemma dpPolyCoeff_dpSumList (n : ℕ) (f : (Fin n → Bool) → List ℕ) (k : ℕ) :
    dpPolyCoeff (dpSumList n f) k = dpSumBoolVecs n (fun g ↦ dpPolyCoeff (f g) k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dpSumList, dpSumBoolVecs, dpPolyCoeff_dpPolyAdd, ih]

/-- Single-pass generating polynomial DP computing `defectBudgetTotal P X Y k` across all defect
budgets `k` simultaneously as a coefficient list. -/
def defectBudgetPolyDP (X Y : ℕ) : List ℕ :=
  dpSumList Y fun g ↦
    dpSubsetSumPoly (X + Y - 1) (fun _ ↦ true) (fun d ↦ dpDiagZeroWeight X g (d : ℕ))

private lemma dpPolyCoeff_defectBudgetPolyDP (X Y k : ℕ) :
    dpPolyCoeff (defectBudgetPolyDP X Y) k = defectBudgetTotalDP X Y k := by
  unfold defectBudgetPolyDP defectBudgetTotalDP
  exact dpPolyCoeff_dpSumList Y _ k

/-- Any valid `X × Y` configuration has at most `X * Y` defect cells, so `defectBudgetTotal`
vanishes for `X * Y < k`. -/
theorem defectBudgetTotal_eq_zero_of_lt (P : TMPParams) {X Y k : ℕ} (hk : X * Y < k) :
    defectBudgetTotal P X Y k = 0 := by
  rw [defectBudgetTotal_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro cfg _ hcnt
  have hle := defectCount_le cfg
  omega

private lemma defectBudgetTotal_peak_of_dp (P : TMPParams) {N kPeak maxVal : ℕ}
    (hN : 0 < N) (hmax : 0 < maxVal) (hk : kPeak ≤ N * N)
    (hval : dpPolyCoeff (defectBudgetPolyDP N N) kPeak = maxVal)
    (hall : ∀ j : Fin (N * N + 1),
      dpPolyCoeff (defectBudgetPolyDP N N) j.1 ≤ maxVal ∧
        (dpPolyCoeff (defectBudgetPolyDP N N) j.1 = maxVal ↔ j.1 = kPeak)) :
    defectBudgetTotal P N N kPeak = maxVal ∧
      ∀ k : ℕ, defectBudgetTotal P N N k ≤ maxVal ∧
        (defectBudgetTotal P N N k = maxVal ↔ k = kPeak) := by
  have hpeak : defectBudgetTotal P N N kPeak = maxVal := by
    rw [defectBudgetTotal_eq_dp P hN hN, ← dpPolyCoeff_defectBudgetPolyDP, hval]
  refine ⟨hpeak, fun k ↦ ?_⟩
  by_cases hkle : k ≤ N * N
  · have hstep := hall ⟨k, Nat.lt_succ_of_le hkle⟩
    simpa only [defectBudgetTotal_eq_dp P hN hN, ← dpPolyCoeff_defectBudgetPolyDP] using hstep
  · have hz : defectBudgetTotal P N N k = 0 :=
      defectBudgetTotal_eq_zero_of_lt P (Nat.lt_of_not_ge hkle)
    rw [hz]
    exact ⟨Nat.zero_le _, ⟨fun h ↦ by omega, fun h ↦ by subst h; omega⟩⟩

/-- Figure S3 (`3 × 3` defect-budget peak): unique maximum `58` at `k = 2` defects
(`defectRatio = 2 / 9`). -/
theorem defectBudgetTotal_three_peak (P : TMPParams) :
    defectBudgetTotal P 3 3 2 = 58 ∧
      ∀ k : ℕ, defectBudgetTotal P 3 3 k ≤ 58 ∧ (defectBudgetTotal P 3 3 k = 58 ↔ k = 2) :=
  defectBudgetTotal_peak_of_dp P (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Figure S3 (`4 × 4` defect-budget peak): unique maximum `326` at `k = 3` defects
(`defectRatio = 3 / 16`). -/
theorem defectBudgetTotal_four_peak (P : TMPParams) :
    defectBudgetTotal P 4 4 3 = 326 ∧
      ∀ k : ℕ, defectBudgetTotal P 4 4 k ≤ 326 ∧ (defectBudgetTotal P 4 4 k = 326 ↔ k = 3) :=
  defectBudgetTotal_peak_of_dp P (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Figure S3 (`5 × 5` defect-budget peak): unique maximum `1743` at `k = 3` defects
(`defectRatio = 3 / 25`). -/
theorem defectBudgetTotal_five_peak (P : TMPParams) :
    defectBudgetTotal P 5 5 3 = 1743 ∧
      ∀ k : ℕ, defectBudgetTotal P 5 5 k ≤ 1743 ∧ (defectBudgetTotal P 5 5 k = 1743 ↔ k = 3) :=
  defectBudgetTotal_peak_of_dp P (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Figure S3 (`6 × 6` defect-budget peak): unique maximum `10948` at `k = 7` defects
(`defectRatio = 7 / 36`). -/
theorem defectBudgetTotal_six_peak (P : TMPParams) :
    defectBudgetTotal P 6 6 7 = 10948 ∧
      ∀ k : ℕ, defectBudgetTotal P 6 6 k ≤ 10948 ∧ (defectBudgetTotal P 6 6 k = 10948 ↔ k = 7) :=
  defectBudgetTotal_peak_of_dp P (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Figure S3 (`7 × 7` defect-budget peak): unique maximum `69685` at `k = 9` defects
(`defectRatio = 9 / 49`). -/
theorem defectBudgetTotal_seven_peak (P : TMPParams) :
    defectBudgetTotal P 7 7 9 = 69685 ∧
      ∀ k : ℕ, defectBudgetTotal P 7 7 k ≤ 69685 ∧ (defectBudgetTotal P 7 7 k = 69685 ↔ k = 9) :=
  defectBudgetTotal_peak_of_dp P (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Non-monotonicity of finite-`N` Figure S3 defect-fraction peaks (`N = 3, 4, 5, 6, 7`):
`2 / 9 > 3 / 16 > 3 / 25 < 7 / 36 > 9 / 49`. -/
theorem figS3_finite_peak_nonmonotone :
    ((3 : ℝ) / 16 < 2 / 9) ∧ ((3 : ℝ) / 25 < 3 / 16) ∧
      ((3 : ℝ) / 25 < 7 / 36) ∧ ((9 : ℝ) / 49 < 7 / 36) := by
  norm_num

/-- Total number of valid 10-defect configurations on a `6 × 6` TMP tessellation (`9138`). -/
theorem defectBudgetTotal_six_ten (P : TMPParams) :
    defectBudgetTotal P 6 6 10 = 9138 := by
  rw [defectBudgetTotal_eq_dp P (by decide) (by decide)]
  decide

/-- Figure S4a (`k = 1` defect): on `6 × 6`, bottom-left `(0, 0)` (1-based `(1, 1)`) has defect
occurrence `112`. -/
theorem defectOccurrenceAt_six_one_zero_zero (P : TMPParams) :
    defectOccurrenceAt P 6 6 1 0 0 = 112 := by
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  decide

/-- **Figure S4a (`k = 1`, single defect)**: on `6 × 6`, bottom-left `(0, 0)` and top-right
`(5, 5)` strictly maximize defect occurrence (`112`) across all 36 unit cells. -/
theorem defectOccurrenceAt_six_one_argmax (P : TMPParams) (x y : Fin 6) :
    defectOccurrenceAt P 6 6 1 x y ≤ 112 ∧
      (defectOccurrenceAt P 6 6 1 x y = 112 ↔ (x = 0 ∧ y = 0) ∨ (x = 5 ∧ y = 5)) := by
  have hdp : ∀ p : Fin 6 × Fin 6,
      defectOccurrenceAtDP 6 6 1 p.1 p.2 ≤ 112 ∧
        (defectOccurrenceAtDP 6 6 1 p.1 p.2 = 112 ↔
          (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 5 ∧ p.2 = 5)) := by decide
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  exact hdp (x, y)

/-- Figure S4b (`k = 10` defects): bottom-left corner `(0, 0)` (1-based `(1, 1)`) has defect
occurrence `2657`. -/
theorem defectOccurrenceAt_six_ten_zero_zero (P : TMPParams) :
    defectOccurrenceAt P 6 6 10 0 0 = 2657 := by
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  decide

/-- Figure S4b erratum disproof at `(0, 0)` (1-based `(1, 1)`): exact occurrence is `2657`, not
`2650`. -/
theorem defectOccurrenceAt_six_ten_zero_zero_ne_2650 (P : TMPParams) :
    defectOccurrenceAt P 6 6 10 0 0 = 2657 ∧ defectOccurrenceAt P 6 6 10 0 0 ≠ 2650 := by
  have h := defectOccurrenceAt_six_ten_zero_zero P
  exact ⟨h, by omega⟩

/-- Figure S4b (`k = 10` defects): top-right corner `(5, 5)` (1-based `(6, 6)`) has defect
occurrence `2657`. -/
theorem defectOccurrenceAt_six_ten_five_five (P : TMPParams) :
    defectOccurrenceAt P 6 6 10 5 5 = 2657 := by
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  decide

/-- Figure S4b (`k = 10` defects): interior cell `(2, 3)` (1-based `(3, 4)`) has defect
occurrence `2466`. -/
theorem defectOccurrenceAt_six_ten_two_three (P : TMPParams) :
    defectOccurrenceAt P 6 6 10 2 3 = 2466 := by
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  decide

/-- Figure S4b erratum disproof at `(2, 3)` (1-based `(3, 4)`): exact occurrence is `2466`, not
`2475`. -/
theorem defectOccurrenceAt_six_ten_two_three_ne_2475 (P : TMPParams) :
    defectOccurrenceAt P 6 6 10 2 3 = 2466 ∧ defectOccurrenceAt P 6 6 10 2 3 ≠ 2475 := by
  have h := defectOccurrenceAt_six_ten_two_three P
  exact ⟨h, by omega⟩

/-- Figure S4b (`k = 10` defects): interior cell `(3, 2)` (1-based `(4, 3)`) has defect
occurrence `2466`. -/
theorem defectOccurrenceAt_six_ten_three_two (P : TMPParams) :
    defectOccurrenceAt P 6 6 10 3 2 = 2466 := by
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  decide

/-- Figure S4b erratum disproof at `(3, 2)` (1-based `(4, 3)`): exact occurrence is `2466`, not
`2475`. -/
theorem defectOccurrenceAt_six_ten_three_two_ne_2475 (P : TMPParams) :
    defectOccurrenceAt P 6 6 10 3 2 = 2466 ∧ defectOccurrenceAt P 6 6 10 3 2 ≠ 2475 := by
  have h := defectOccurrenceAt_six_ten_three_two P
  exact ⟨h, by omega⟩

/-- **Figure S4b (`k = 10` defects)**: on `6 × 6`, bottom-left `(0, 0)` and top-right `(5, 5)`
strictly maximize defect occurrence (`2657`) across all 36 unit cells. -/
theorem defectOccurrenceAt_six_ten_argmax (P : TMPParams) (x y : Fin 6) :
    defectOccurrenceAt P 6 6 10 x y ≤ defectOccurrenceAt P 6 6 10 0 0 ∧
      (defectOccurrenceAt P 6 6 10 x y = defectOccurrenceAt P 6 6 10 0 0 ↔
        (x = 0 ∧ y = 0) ∨ (x = 5 ∧ y = 5)) := by
  have hdp : ∀ p : Fin 6 × Fin 6,
      defectOccurrenceAtDP 6 6 10 p.1 p.2 ≤ defectOccurrenceAtDP 6 6 10 0 0 ∧
        (defectOccurrenceAtDP 6 6 10 p.1 p.2 = defectOccurrenceAtDP 6 6 10 0 0 ↔
          (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 5 ∧ p.2 = 5)) := by decide
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide),
    defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  exact hdp (x, y)

/-- Figure S4c (`k = 11` defects): top-left corner `(0, 5)` (1-based `(1, 6)`) has defect
occurrence `2548`. -/
theorem defectOccurrenceAt_six_eleven_zero_five (P : TMPParams) :
    defectOccurrenceAt P 6 6 11 0 5 = 2548 := by
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  decide

/-- **Figure S4c (`k = 11` defects)**: on `6 × 6`, the defect occurrence peak shifts to top-left
`(0, 5)` and bottom-right `(5, 0)` (`2548`), strictly exceeding all other cells. -/
theorem defectOccurrenceAt_six_eleven_argmax (P : TMPParams) (x y : Fin 6) :
    defectOccurrenceAt P 6 6 11 x y ≤ 2548 ∧
      (defectOccurrenceAt P 6 6 11 x y = 2548 ↔ (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0)) := by
  have hdp : ∀ p : Fin 6 × Fin 6,
      defectOccurrenceAtDP 6 6 11 p.1 p.2 ≤ 2548 ∧
        (defectOccurrenceAtDP 6 6 11 p.1 p.2 = 2548 ↔
          (p.1 = 0 ∧ p.2 = 5) ∨ (p.1 = 5 ∧ p.2 = 0)) := by decide
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  exact hdp (x, y)

/-- Figure S4d (`k = 20` defects): central cell `(2, 3)` (1-based `(3, 4)`) has defect occurrence
`788`. -/
theorem defectOccurrenceAt_six_twenty_two_three (P : TMPParams) :
    defectOccurrenceAt P 6 6 20 2 3 = 788 := by
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  decide

/-- **Figure S4d (`k = 20` defects)**: on `6 × 6`, the defect occurrence peak transitions to the
central cell pair `(2, 3)` and `(3, 2)` (`788`), strictly exceeding all other cells. -/
theorem defectOccurrenceAt_six_twenty_argmax (P : TMPParams) (x y : Fin 6) :
    defectOccurrenceAt P 6 6 20 x y ≤ 788 ∧
      (defectOccurrenceAt P 6 6 20 x y = 788 ↔ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)) := by
  have hdp : ∀ p : Fin 6 × Fin 6,
      defectOccurrenceAtDP 6 6 20 p.1 p.2 ≤ 788 ∧
        (defectOccurrenceAtDP 6 6 20 p.1 p.2 = 788 ↔
          (p.1 = 2 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 2)) := by decide
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  exact hdp (x, y)

/-- Figure S4e (`k = 25` defects): central cell `(2, 3)` (1-based `(3, 4)`) has defect occurrence
`180`. -/
theorem defectOccurrenceAt_six_twentyFive_two_three (P : TMPParams) :
    defectOccurrenceAt P 6 6 25 2 3 = 180 := by
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  decide

/-- **Figure S4e (`k = 25` defects)**: on `6 × 6`, the defect occurrence peak remains at the
central cell pair `(2, 3)` and `(3, 2)` (`180`), strictly exceeding all other cells. -/
theorem defectOccurrenceAt_six_twentyFive_argmax (P : TMPParams) (x y : Fin 6) :
    defectOccurrenceAt P 6 6 25 x y ≤ 180 ∧
      (defectOccurrenceAt P 6 6 25 x y = 180 ↔ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)) := by
  have hdp : ∀ p : Fin 6 × Fin 6,
      defectOccurrenceAtDP 6 6 25 p.1 p.2 ≤ 180 ∧
        (defectOccurrenceAtDP 6 6 25 p.1 p.2 = 180 ↔
          (p.1 = 2 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 2)) := by decide
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  exact hdp (x, y)

/-- Figure S4f (`k = 30` defects): interior anti-diagonal cell `(2, 3)` has defect occurrence `27`.
-/
theorem defectOccurrenceAt_six_thirty_two_three (P : TMPParams) :
    defectOccurrenceAt P 6 6 30 2 3 = 27 := by
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  decide

/-- Figure S4f (`k = 30` defects): corners `(0, 5)` and `(5, 0)` have defect occurrence `26 < 27`.
-/
theorem defectOccurrenceAt_six_thirty_corners_lt (P : TMPParams) :
    defectOccurrenceAt P 6 6 30 0 5 = 26 ∧ defectOccurrenceAt P 6 6 30 5 0 = 26 := by
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide),
    defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  decide

/-- **Figure S4f (`k = 30` defects)**: on `6 × 6`, the maximum defect occurrence `27` is attained
across all four interior cells `(1, 4), (2, 3), (3, 2), (4, 1)` on the main anti-diagonal. -/
theorem defectOccurrenceAt_six_thirty_argmax (P : TMPParams) (x y : Fin 6) :
    defectOccurrenceAt P 6 6 30 x y ≤ 27 ∧
      (defectOccurrenceAt P 6 6 30 x y = 27 ↔
        (x = 1 ∧ y = 4) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 4 ∧ y = 1)) := by
  have hdp : ∀ p : Fin 6 × Fin 6,
      defectOccurrenceAtDP 6 6 30 p.1 p.2 ≤ 27 ∧
        (defectOccurrenceAtDP 6 6 30 p.1 p.2 = 27 ↔
          (p.1 = 1 ∧ p.2 = 4) ∨ (p.1 = 2 ∧ p.2 = 3) ∨
            (p.1 = 3 ∧ p.2 = 2) ∨ (p.1 = 4 ∧ p.2 = 1)) := by decide
  rw [defectOccurrenceAt_eq_dp P (by decide) (by decide)]
  exact hdp (x, y)

end Papers.arxiv_2107_05139
