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

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2107_05139.TessellationGraph

/-!
# Reconfigurability Counting, Sequential Search, Scaling Laws, and Directional Growth

Combinatorial enumeration, sequential three-cell library search, $\log_2$ scaling laws, and
directional column/row extension growth for valid $X \times Y$ Tachi–Miura Polyhedron (TMP)
tessellations.

## Main declarations

- **Candidate space & reduction**: `card_tessConfig`, `card_validConfigs`,
  `two_mul_mul_sub_add_eq`, `two_pow_mul_card_validConfigs_eq`, `card_validConfigs_one_left`,
  `card_validConfigs_lt_card_tessConfig_iff`, `card_validConfigs_seven_seven`.
- **Sequential search & Figure 5 (`3 × 3`)**: `IsSearchWaveValid`, `IsSequentialSearchUpTo`,
  `IsSequentialSearchValid`, `isSequentialSearchValid_iff_isThreeCellLibraryValid`,
  `isSequentialSearchValid_iff_mem_validConfigs`, `fig5Config3x3` (9 phases, validity,
  sequential search, and all 8 Figure 5b library steps).
- **Scaling laws (Figure 6a)**: `card_validConfigs_x_two`, `card_validConfigs_two_y`,
  `card_validConfigs_square`, `log2_card_validConfigs_*`, `perCellLogRate`,
  `marginalPerCellLogRate` (strictly decreasing and tending to `0`).
- **Directional `2×`/`4×` growth & Figure 7**: `card_validConfigs_add_col`,
  `card_validConfigs_add_row`, `restrictCol`, `restrictRow`, `card_filter_restrictCol_eq_two`,
  `card_filter_restrictRow_eq_four`, `allTmp2x2`, `extensionsCol_allTmp2x2_eq`,
  `extensionsRow_allTmp2x2_eq`.

## Source correspondence

- `main.tex` §§1, 2.1 (`4^9 = 262,144`), 2.3 (Fig. 5), 3.1
  (`4^49 ≈ 10^29`, Fig. 6a, Fig. 7a–c) in `arXiv:2107.05139v1`.

## Formalization Notes

None. Note `2 * X * Y - (X + 2 * Y - 1) = (X - 1) * (2 * Y - 1)` for `0 < X, 0 < Y`; when
`X = 1` every vertical stack is valid (`#(validConfigs P 1 Y) = 4 ^ Y`), so strict inequality
`#(validConfigs P X Y) < Fintype.card (TessConfig X Y)` holds iff `2 ≤ X ∧ 0 < Y`.
-/

public section

namespace Papers.arxiv_2107_05139

open scoped Finset

/-! ### 1. Brute-force candidate space and exponential reduction -/

/-- Total number of brute-force phase assignments in an `X × Y` TMP tessellation is `4 ^ (X * Y)`.
-/
theorem card_tessConfig (X Y : ℕ) : Fintype.card (TessConfig X Y) = 4 ^ (X * Y) := by
  rw [Fintype.card_fun]
  simp only [Fintype.card_fun, Fintype.card_fin, card_cellPhase, ← pow_mul, mul_comm]

/-- A `3 × 3` TMP tessellation has `4 ^ 9 = 262,144` brute-force phase combinations. -/
theorem card_tessConfig_three_three : Fintype.card (TessConfig 3 3) = 262144 := by
  rw [card_tessConfig]; norm_num

/-- A `7 × 7` TMP tessellation has `4 ^ 49` brute-force candidates, strictly exceeding
`10 ^ 29`. -/
theorem ten_pow_29_lt_card_tessConfig_seven_seven :
    10 ^ 29 < Fintype.card (TessConfig 7 7) := by
  rw [card_tessConfig]; norm_num

/-- Exact number of geometrically valid `X × Y` configurations (`0 < X`, `0 < Y`):
`#(validConfigs P X Y) = 2 ^ (X + 2 * Y - 1)`. -/
theorem card_validConfigs (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    #(validConfigs P X Y) = 2 ^ (X + 2 * Y - 1) := by
  have heqv :
      {cfg : TessConfig X Y // cfg ∈ validConfigs P X Y} ≃
        (Fin Y → Bool) × (Fin (X + Y - 1) → Bool) :=
    (Equiv.subtypeEquivRight fun cfg ↦ mem_validConfigs_iff P cfg).trans
      (validConfigsEquivBits P hX hY)
  rw [← Fintype.card_coe (validConfigs P X Y), Fintype.card_congr heqv]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_add]
  congr 1; omega

/-- Every valid configuration belongs to the brute-force candidate space `TessConfig X Y`. -/
theorem card_validConfigs_le_card_tessConfig (P : TMPParams) (X Y : ℕ) :
    #(validConfigs P X Y) ≤ Fintype.card (TessConfig X Y) :=
  Finset.card_le_univ (validConfigs P X Y)

/-- Exponent identity `2 * X * Y - (X + 2 * Y - 1) = (X - 1) * (2 * Y - 1)` for `0 < X, 0 < Y`. -/
theorem two_mul_mul_sub_add_eq {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    2 * X * Y - (X + 2 * Y - 1) = (X - 1) * (2 * Y - 1) := by
  rcases X with _ | x; · exact absurd hX (lt_irrefl 0)
  rcases Y with _ | y; · exact absurd hY (lt_irrefl 0)
  refine Nat.sub_eq_of_eq_add ?_
  rw [Nat.add_sub_cancel, show x + 1 + 2 * (y + 1) - 1 = x + 2 * y + 2 by omega,
    show 2 * (y + 1) - 1 = 2 * y + 1 by omega]
  ring

/-- Exact exponential reduction factor from `validConfigs P X Y` to `TessConfig X Y`:
`2 ^ ((X - 1) * (2 * Y - 1)) * #(validConfigs P X Y) = Fintype.card (TessConfig X Y)`. -/
theorem two_pow_mul_card_validConfigs_eq (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    2 ^ ((X - 1) * (2 * Y - 1)) * #(validConfigs P X Y) = Fintype.card (TessConfig X Y) := by
  have hle : X + 2 * Y - 1 ≤ 2 * X * Y := by
    rcases X with _ | x; · exact absurd hX (lt_irrefl 0)
    rcases Y with _ | y; · exact absurd hY (lt_irrefl 0)
    exact Nat.sub_le_of_le_add (by nlinarith)
  rw [card_validConfigs P hX hY, card_tessConfig, ← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num,
    ← pow_mul, ← mul_assoc, ← two_mul_mul_sub_add_eq hX hY, Nat.sub_add_cancel hle]

private lemma validConfigs_eq_univ_of_cases (P : TMPParams) {X Y : ℕ}
    (h : X = 0 ∨ X = 1 ∨ Y = 0) : validConfigs P X Y = Finset.univ := by
  ext cfg
  simp only [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent,
    Finset.mem_univ, iff_true]
  rcases h with rfl | rfl | rfl
  · exact ⟨fun x₁ _ _ ↦ x₁.elim0, fun x₁ _ _ _ _ ↦ x₁.elim0⟩
  · exact ⟨fun x₁ x₂ y ↦ by rw [Subsingleton.elim x₁ x₂], fun x₁ x₂ y₁ y₂ hsum ↦ by
      rw [Subsingleton.elim x₁ x₂, Fin.ext (show (y₁ : ℕ) = y₂ by omega)]⟩
  · exact ⟨fun _ _ y ↦ y.elim0, fun _ _ y₁ _ _ ↦ y₁.elim0⟩

/-- On a single-column (`1 × Y`) tessellation, no `2 × 2` holonomy loops exist and every
assignment of `4 ^ Y` phases is valid. -/
theorem card_validConfigs_one_left (P : TMPParams) (Y : ℕ) :
    #(validConfigs P 1 Y) = 4 ^ Y := by
  rw [validConfigs_eq_univ_of_cases P (Or.inr (Or.inl rfl)), Finset.card_univ, card_tessConfig,
    one_mul]

/-- For `X = 1`, `#(validConfigs P 1 Y)` equals the full candidate count `Fintype.card`. -/
theorem card_validConfigs_one_left_eq_card_tessConfig (P : TMPParams) (Y : ℕ) :
    #(validConfigs P 1 Y) = Fintype.card (TessConfig 1 Y) := by
  rw [card_validConfigs_one_left, card_tessConfig, one_mul]

/-- Strict inequality `#(validConfigs P X Y) < Fintype.card (TessConfig X Y)` holds if and only if
`2 ≤ X` and `0 < Y`. -/
theorem card_validConfigs_lt_card_tessConfig_iff (P : TMPParams) (X Y : ℕ) :
    #(validConfigs P X Y) < Fintype.card (TessConfig X Y) ↔ 2 ≤ X ∧ 0 < Y := by
  constructor
  · intro hlt; by_contra hnot
    rw [validConfigs_eq_univ_of_cases P (by omega), Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hX, hY⟩
    have hpow : 1 < 2 ^ ((X - 1) * (2 * Y - 1)) :=
      Nat.one_lt_pow (Nat.mul_pos (by omega) (by omega)).ne' (by norm_num)
    have hpos : 0 < #(validConfigs P X Y) := by
      rw [card_validConfigs P (by omega) hY]; exact pow_pos (by norm_num) _
    rw [← two_pow_mul_card_validConfigs_eq P (by omega) hY]
    exact lt_mul_of_one_lt_left hpos hpow

/-- A `7 × 7` TMP tessellation admits exactly `2 ^ 20 = 1,048,576` valid configurations. -/
theorem card_validConfigs_seven_seven (P : TMPParams) :
    #(validConfigs P 7 7) = 1048576 := by
  rw [card_validConfigs P (by norm_num) (by norm_num)]; norm_num

/-- On a `7 × 7` tessellation, graph-theoretic validity reduces the search space by `2 ^ 78`. -/
theorem two_pow_78_mul_card_validConfigs_seven_seven (P : TMPParams) :
    2 ^ 78 * #(validConfigs P 7 7) = Fintype.card (TessConfig 7 7) := by
  simpa using two_pow_mul_card_validConfigs_eq P (by norm_num : 0 < 7) (by norm_num : 0 < 7)

/-! ### 2. Sequential combinatorial search from lower-left 3-cell library seed -/

/-- Wave `d` of the sequential 3-cell library search: every `2 × 2` block `(x, y)` with
`x + y = d` satisfies its Type-B (`leftTwoLibrary`) and Type-A (`rightTwoLibrary`) triangles. -/
def IsSearchWaveValid {X Y : ℕ} (cfg : TessConfig X Y) (d : ℕ) : Prop :=
  ∀ (x : Fin X) (y : Fin Y) (hx : (x : ℕ) + 1 < X) (hy : (y : ℕ) + 1 < Y),
    (x : ℕ) + (y : ℕ) = d →
      (cfg x y, cfg x ⟨(y : ℕ) + 1, hy⟩, cfg ⟨(x : ℕ) + 1, hx⟩ y) ∈ leftTwoLibrary ∧
      (cfg x ⟨(y : ℕ) + 1, hy⟩, cfg ⟨(x : ℕ) + 1, hx⟩ y,
        cfg ⟨(x : ℕ) + 1, hx⟩ ⟨(y : ℕ) + 1, hy⟩) ∈ rightTwoLibrary

/-- Unfolding iff for `IsSearchWaveValid`. -/
theorem isSearchWaveValid_iff {X Y : ℕ} (cfg : TessConfig X Y) (d : ℕ) :
    IsSearchWaveValid cfg d ↔
      ∀ (x : Fin X) (y : Fin Y) (hx : (x : ℕ) + 1 < X) (hy : (y : ℕ) + 1 < Y),
        (x : ℕ) + (y : ℕ) = d →
          (cfg x y, cfg x ⟨(y : ℕ) + 1, hy⟩, cfg ⟨(x : ℕ) + 1, hx⟩ y) ∈ leftTwoLibrary ∧
          (cfg x ⟨(y : ℕ) + 1, hy⟩, cfg ⟨(x : ℕ) + 1, hx⟩ y,
            cfg ⟨(x : ℕ) + 1, hx⟩ ⟨(y : ℕ) + 1, hy⟩) ∈ rightTwoLibrary :=
  Iff.rfl

/-- Inductive sequential 3-cell library propagation from the lower-left Type-B seed
`((0, 0), (0, 1), (1, 0)) ∈ leftTwoLibrary` and Type-A completion
`((0, 1), (1, 0), (1, 1)) ∈ rightTwoLibrary` through anti-diagonal waves `0, 1, ..., d`. -/
def IsSequentialSearchUpTo {X Y : ℕ} (cfg : TessConfig X Y) : ℕ → Prop
  | 0 => ∀ (hX : 1 < X) (hY : 1 < Y),
      (cfg ⟨0, Nat.zero_lt_of_lt hX⟩ ⟨0, Nat.zero_lt_of_lt hY⟩,
        cfg ⟨0, Nat.zero_lt_of_lt hX⟩ ⟨1, hY⟩,
        cfg ⟨1, hX⟩ ⟨0, Nat.zero_lt_of_lt hY⟩) ∈ leftTwoLibrary ∧
      (cfg ⟨0, Nat.zero_lt_of_lt hX⟩ ⟨1, hY⟩,
        cfg ⟨1, hX⟩ ⟨0, Nat.zero_lt_of_lt hY⟩,
        cfg ⟨1, hX⟩ ⟨1, hY⟩) ∈ rightTwoLibrary
  | d + 1 => IsSequentialSearchUpTo cfg d ∧ IsSearchWaveValid cfg (d + 1)

@[simp]
theorem isSequentialSearchUpTo_zero {X Y : ℕ} (cfg : TessConfig X Y) :
    IsSequentialSearchUpTo cfg 0 ↔
      ∀ (hX : 1 < X) (hY : 1 < Y),
        (cfg ⟨0, Nat.zero_lt_of_lt hX⟩ ⟨0, Nat.zero_lt_of_lt hY⟩,
          cfg ⟨0, Nat.zero_lt_of_lt hX⟩ ⟨1, hY⟩,
          cfg ⟨1, hX⟩ ⟨0, Nat.zero_lt_of_lt hY⟩) ∈ leftTwoLibrary ∧
        (cfg ⟨0, Nat.zero_lt_of_lt hX⟩ ⟨1, hY⟩,
          cfg ⟨1, hX⟩ ⟨0, Nat.zero_lt_of_lt hY⟩,
          cfg ⟨1, hX⟩ ⟨1, hY⟩) ∈ rightTwoLibrary :=
  Iff.rfl

@[simp]
theorem isSequentialSearchUpTo_succ {X Y : ℕ} (cfg : TessConfig X Y) (d : ℕ) :
    IsSequentialSearchUpTo cfg (d + 1) ↔
      IsSequentialSearchUpTo cfg d ∧ IsSearchWaveValid cfg (d + 1) :=
  Iff.rfl

/-- Full sequential 3-cell library validity on an `X × Y` tessellation. -/
def IsSequentialSearchValid {X Y : ℕ} (cfg : TessConfig X Y) : Prop :=
  IsSequentialSearchUpTo cfg (X + Y)

/-- Unfolding iff for `IsSequentialSearchValid`. -/
theorem isSequentialSearchValid_iff {X Y : ℕ} (cfg : TessConfig X Y) :
    IsSequentialSearchValid cfg ↔ IsSequentialSearchUpTo cfg (X + Y) :=
  Iff.rfl

private lemma isSequentialSearchUpTo_iff_le {X Y : ℕ} (cfg : TessConfig X Y) (d : ℕ) :
    IsSequentialSearchUpTo cfg d ↔
      ∀ (x : Fin X) (y : Fin Y) (hx : (x : ℕ) + 1 < X) (hy : (y : ℕ) + 1 < Y),
        (x : ℕ) + (y : ℕ) ≤ d →
          (cfg x y, cfg x ⟨(y : ℕ) + 1, hy⟩, cfg ⟨(x : ℕ) + 1, hx⟩ y) ∈ leftTwoLibrary ∧
          (cfg x ⟨(y : ℕ) + 1, hy⟩, cfg ⟨(x : ℕ) + 1, hx⟩ y,
            cfg ⟨(x : ℕ) + 1, hx⟩ ⟨(y : ℕ) + 1, hy⟩) ∈ rightTwoLibrary := by
  induction d with
  | zero =>
    rw [isSequentialSearchUpTo_zero]
    refine ⟨fun h0 x y hx hy hle ↦ ?_,
      fun hall hX hY ↦ hall ⟨0, by omega⟩ ⟨0, by omega⟩ hX hY (by simp)⟩
    have hX1 : 1 < X := by omega
    have hY1 : 1 < Y := by omega
    have hx0 : x = ⟨0, Nat.zero_lt_of_lt hX1⟩ := Fin.ext (show (x : ℕ) = 0 by omega)
    have hy0 : y = ⟨0, Nat.zero_lt_of_lt hY1⟩ := Fin.ext (show (y : ℕ) = 0 by omega)
    subst hx0 hy0; exact h0 hX1 hY1
  | succ k ih =>
    rw [isSequentialSearchUpTo_succ, ih, isSearchWaveValid_iff]
    exact ⟨fun ⟨hle, heq⟩ x y hx hy h ↦ (Nat.lt_or_eq_of_le h).elim
        (fun hlt ↦ hle x y hx hy (Nat.lt_succ_iff.mp hlt)) (heq x y hx hy),
      fun hall ↦ ⟨fun x y hx hy hle ↦ hall x y hx hy (Nat.le_succ_of_le hle),
        fun x y hx hy heq ↦ hall x y hx hy heq.le⟩⟩

/-- Extracting the lower-left Type-B and Type-A seed from `IsSequentialSearchValid` when
`2 ≤ X` and `2 ≤ Y`. -/
theorem IsSequentialSearchValid.seed {X Y : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y)
    {cfg : TessConfig X Y} (h : IsSequentialSearchValid cfg) :
    (cfg ⟨0, by omega⟩ ⟨0, by omega⟩, cfg ⟨0, by omega⟩ ⟨1, hY⟩,
        cfg ⟨1, hX⟩ ⟨0, by omega⟩) ∈ leftTwoLibrary ∧
      (cfg ⟨0, by omega⟩ ⟨1, hY⟩, cfg ⟨1, hX⟩ ⟨0, by omega⟩,
        cfg ⟨1, hX⟩ ⟨1, hY⟩) ∈ rightTwoLibrary := by
  rw [isSequentialSearchValid_iff, isSequentialSearchUpTo_iff_le] at h
  exact h ⟨0, by omega⟩ ⟨0, by omega⟩ hX hY (by simp)

/-- Sequential combinatorial search from the lower-left 3-cell library seed is equivalent to
`IsThreeCellLibraryValid` across all tessellation dimensions `(X, Y)`. -/
theorem isSequentialSearchValid_iff_isThreeCellLibraryValid {X Y : ℕ} (cfg : TessConfig X Y) :
    IsSequentialSearchValid cfg ↔ IsThreeCellLibraryValid cfg := by
  rw [isSequentialSearchValid_iff, isSequentialSearchUpTo_iff_le]
  exact ⟨fun h x y hx hy ↦ h x y hx hy (by omega), fun h x y hx hy _ ↦ h x y hx hy⟩

/-- For `2 ≤ Y` (in particular for `2 ≤ X, 2 ≤ Y`), sequential combinatorial search is equivalent
to membership in `validConfigs P X Y`. -/
theorem isSequentialSearchValid_iff_mem_validConfigs (P : TMPParams) {X Y : ℕ} (hY : 2 ≤ Y)
    (cfg : TessConfig X Y) :
    IsSequentialSearchValid cfg ↔ cfg ∈ validConfigs P X Y := by
  rw [isSequentialSearchValid_iff_isThreeCellLibraryValid,
    isThreeCellLibraryValid_iff_isCreaseConsistent hY,
    ← isFaceBoundaryValid_iff_isCreaseConsistent P cfg, mem_validConfigs_iff]

/-- Row green-openness bits `g = ![false, true, false]` of the Figure 5 `3 × 3` search example. -/
def fig5GreenBits : Fin 3 → Bool := ![false, true, false]

/-- Anti-diagonal blue-openness bits `b = ![true, true, false, true, true]` of the Figure 5
`3 × 3` search example. -/
def fig5BlueBits : Fin 5 → Bool := ![true, true, false, true, true]

/-- Exact `3 × 3` valid configuration discovered in Figure 5 of `main.tex`. -/
def fig5Config3x3 : TessConfig 3 3 :=
  fun x y ↦ CellPhase.ofCreases (fig5BlueBits (antiDiagIdx x y)) (fig5GreenBits y)

theorem fig5Config3x3_apply (x y : Fin 3) :
    fig5Config3x3 x y =
      CellPhase.ofCreases (fig5BlueBits (antiDiagIdx x y)) (fig5GreenBits y) := by
  rfl

@[simp] theorem fig5Config3x3_zero_zero : fig5Config3x3 0 0 = .otMinus := by rfl
@[simp] theorem fig5Config3x3_one_zero : fig5Config3x3 1 0 = .otMinus := by rfl
@[simp] theorem fig5Config3x3_two_zero : fig5Config3x3 2 0 = .defect := by rfl
@[simp] theorem fig5Config3x3_zero_one : fig5Config3x3 0 1 = .tmp := by rfl
@[simp] theorem fig5Config3x3_one_one : fig5Config3x3 1 1 = .otPlus := by rfl
@[simp] theorem fig5Config3x3_two_one : fig5Config3x3 2 1 = .tmp := by rfl
@[simp] theorem fig5Config3x3_zero_two : fig5Config3x3 0 2 = .defect := by rfl
@[simp] theorem fig5Config3x3_one_two : fig5Config3x3 1 2 = .otMinus := by rfl
@[simp] theorem fig5Config3x3_two_two : fig5Config3x3 2 2 = .otMinus := by rfl

/-- All 9 cell phases of `fig5Config3x3` matching Figure 5b in row-major order from `(0, 0)`. -/
theorem fig5Config3x3_cells :
    fig5Config3x3 0 0 = .otMinus ∧ fig5Config3x3 1 0 = .otMinus ∧ fig5Config3x3 2 0 = .defect ∧
    fig5Config3x3 0 1 = .tmp ∧ fig5Config3x3 1 1 = .otPlus ∧ fig5Config3x3 2 1 = .tmp ∧
    fig5Config3x3 0 2 = .defect ∧ fig5Config3x3 1 2 = .otMinus ∧ fig5Config3x3 2 2 = .otMinus :=
  ⟨fig5Config3x3_zero_zero, fig5Config3x3_one_zero, fig5Config3x3_two_zero,
   fig5Config3x3_zero_one, fig5Config3x3_one_one, fig5Config3x3_two_one,
   fig5Config3x3_zero_two, fig5Config3x3_one_two, fig5Config3x3_two_two⟩

/-- Figure 5b initial Type-B seed on cells `(1, 4, 2) = ((0, 0), (0, 1), (1, 0))`. -/
theorem fig5Config3x3_step1_seed :
    (fig5Config3x3 0 0, fig5Config3x3 0 1, fig5Config3x3 1 0) ∈ leftTwoLibrary := by decide

/-- Figure 5b step 2: Type-A lookup `(4, 2, 5) = ((0, 1), (1, 0), (1, 1))` assigning cell `5`. -/
theorem fig5Config3x3_step2_cell5 :
    (fig5Config3x3 0 1, fig5Config3x3 1 0, fig5Config3x3 1 1) ∈ rightTwoLibrary := by decide

/-- Figure 5b step 3: Type-B lookup `(2, 5, 3) = ((1, 0), (1, 1), (2, 0))` assigning cell `3`. -/
theorem fig5Config3x3_step3_cell3 :
    (fig5Config3x3 1 0, fig5Config3x3 1 1, fig5Config3x3 2 0) ∈ leftTwoLibrary := by decide

/-- Figure 5b step 4: Type-B lookup `(4, 7, 5) = ((0, 1), (0, 2), (1, 1))` assigning cell `7`. -/
theorem fig5Config3x3_step4_cell7 :
    (fig5Config3x3 0 1, fig5Config3x3 0 2, fig5Config3x3 1 1) ∈ leftTwoLibrary := by decide

/-- Figure 5b step 5: Type-A lookup `(5, 3, 6) = ((1, 1), (2, 0), (2, 1))` assigning cell `6`. -/
theorem fig5Config3x3_step5_cell6 :
    (fig5Config3x3 1 1, fig5Config3x3 2 0, fig5Config3x3 2 1) ∈ rightTwoLibrary := by decide

/-- Figure 5b step 6 (upper-left block): Type-A `(7, 5, 8) = ((0, 2), (1, 1), (1, 2))`. -/
theorem fig5Config3x3_step6_cell8_right :
    (fig5Config3x3 0 2, fig5Config3x3 1 1, fig5Config3x3 1 2) ∈ rightTwoLibrary := by decide

/-- Figure 5b step 6 (upper-right block): Type-B `(5, 8, 6) = ((1, 1), (1, 2), (2, 1))`. -/
theorem fig5Config3x3_step6_cell8_left :
    (fig5Config3x3 1 1, fig5Config3x3 1 2, fig5Config3x3 2 1) ∈ leftTwoLibrary := by decide

/-- Figure 5b step 7: Type-A lookup `(8, 6, 9) = ((1, 2), (2, 1), (2, 2))` assigning cell `9`. -/
theorem fig5Config3x3_step7_cell9 :
    (fig5Config3x3 1 2, fig5Config3x3 2 1, fig5Config3x3 2 2) ∈ rightTwoLibrary := by decide

/-- `fig5Config3x3` satisfies `IsSequentialSearchValid`, proved directly from the 8 Figure 5b
library steps. -/
theorem fig5Config3x3_isSequentialSearchValid : IsSequentialSearchValid fig5Config3x3 := by
  rw [isSequentialSearchValid_iff_isThreeCellLibraryValid]
  rintro ⟨xv, hxv⟩ ⟨yv, hyv⟩ hx hy
  dsimp only at hx hy
  have hxv' : xv = 0 ∨ xv = 1 := by omega
  have hyv' : yv = 0 ∨ yv = 1 := by omega
  rcases hxv' with rfl | rfl <;> rcases hyv' with rfl | rfl
  · exact ⟨fig5Config3x3_step1_seed, fig5Config3x3_step2_cell5⟩
  · exact ⟨fig5Config3x3_step4_cell7, fig5Config3x3_step6_cell8_right⟩
  · exact ⟨fig5Config3x3_step3_cell3, fig5Config3x3_step5_cell6⟩
  · exact ⟨fig5Config3x3_step6_cell8_left, fig5Config3x3_step7_cell9⟩

/-- `fig5Config3x3` is geometrically valid for every `P : TMPParams`. -/
theorem fig5Config3x3_mem_validConfigs (P : TMPParams) :
    fig5Config3x3 ∈ validConfigs P 3 3 := by
  rw [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent]
  exact ((isThreeCellLibraryValid_iff_isCreaseConsistent (by norm_num : 2 ≤ 3) _).mp
    ((isSequentialSearchValid_iff_isThreeCellLibraryValid _).mp
      fig5Config3x3_isSequentialSearchValid))

/-! ### 3. Exponential vs. decaying `log₂` growth -/

/-- Exact count along the horizontal family `X × 2`: `2 ^ (X + 3)` for `0 < X`. -/
theorem card_validConfigs_x_two (P : TMPParams) {X : ℕ} (hX : 0 < X) :
    #(validConfigs P X 2) = 2 ^ (X + 3) := by
  rw [card_validConfigs P hX (by norm_num), show X + 2 * 2 - 1 = X + 3 by omega]

/-- Exact count along the vertical family `2 × Y`: `2 ^ (2 * Y + 1)` for `0 < Y`. -/
theorem card_validConfigs_two_y (P : TMPParams) {Y : ℕ} (hY : 0 < Y) :
    #(validConfigs P 2 Y) = 2 ^ (2 * Y + 1) := by
  rw [card_validConfigs P (by norm_num) hY]; congr 1; omega

/-- Exact count along the square family `N × N`: `2 ^ (3 * N - 1)` for `0 < N`. -/
theorem card_validConfigs_square (P : TMPParams) {N : ℕ} (hN : 0 < N) :
    #(validConfigs P N N) = 2 ^ (3 * N - 1) := by
  rw [card_validConfigs P hN hN]; congr 1; omega

/-- Exact linear `log₂` growth `X + 3` for `X × 2` tessellations (`0 < X`). -/
theorem log2_card_validConfigs_x_two (P : TMPParams) {X : ℕ} (hX : 0 < X) :
    Nat.log 2 #(validConfigs P X 2) = X + 3 := by
  rw [card_validConfigs_x_two P hX, Nat.log_pow (by norm_num)]

/-- Exact linear `log₂` growth `2 * Y + 1` for `2 × Y` tessellations (`0 < Y`). -/
theorem log2_card_validConfigs_two_y (P : TMPParams) {Y : ℕ} (hY : 0 < Y) :
    Nat.log 2 #(validConfigs P 2 Y) = 2 * Y + 1 := by
  rw [card_validConfigs_two_y P hY, Nat.log_pow (by norm_num)]

/-- Exact `log₂` count `3 * N - 1` for `N × N` tessellations (`0 < N`). -/
theorem log2_card_validConfigs_square (P : TMPParams) {N : ℕ} (hN : 0 < N) :
    Nat.log 2 #(validConfigs P N N) = 3 * N - 1 := by
  rw [card_validConfigs_square P hN, Nat.log_pow (by norm_num)]

/-- Average `log₂` valid configurations per unit cell on an `N × N` tessellation:
`(3 * N - 1) / N ^ 2`. -/
noncomputable def perCellLogRate (N : ℕ) : ℝ :=
  ((3 * N - 1 : ℕ) : ℝ) / ((N * N : ℕ) : ℝ)

/-- Unfolding formula for `perCellLogRate`. -/
theorem perCellLogRate_def (N : ℕ) :
    perCellLogRate N = ((3 * N - 1 : ℕ) : ℝ) / ((N * N : ℕ) : ℝ) := by rfl

/-- Connection between `perCellLogRate` and `Nat.log 2 #(validConfigs P N N) / N ^ 2`. -/
theorem perCellLogRate_eq_log2_div (P : TMPParams) {N : ℕ} (hN : 0 < N) :
    (Nat.log 2 #(validConfigs P N N) : ℝ) / ((N * N : ℕ) : ℝ) = perCellLogRate N := by
  rw [log2_card_validConfigs_square P hN, perCellLogRate_def]

private lemma perCellLogRate_eq_sub {N : ℕ} (hN : 1 ≤ N) :
    perCellLogRate N = 3 / (N : ℝ) - 1 / ((N : ℝ) * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [perCellLogRate_def, show ((3 * N - 1 : ℕ) : ℝ) = 3 * N - 1 by
    rw [Nat.cast_sub (by omega)]; push_cast; ring, Nat.cast_mul]
  field_simp

/-- The per-cell `log₂` configuration rate `perCellLogRate` is strictly decreasing on `1 ≤ N`. -/
theorem strictAntiOn_perCellLogRate : StrictAntiOn perCellLogRate (Set.Ici 1) := by
  intro N (hN : 1 ≤ N) M (hM : 1 ≤ M) hNM
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [perCellLogRate_def, perCellLogRate_def,
    show ((3 * N - 1 : ℕ) : ℝ) = 3 * N - 1 by rw [Nat.cast_sub (by omega)]; push_cast; ring,
    show ((3 * M - 1 : ℕ) : ℝ) = 3 * M - 1 by rw [Nat.cast_sub (by omega)]; push_cast; ring,
    Nat.cast_mul, Nat.cast_mul, div_lt_div_iff₀ (mul_pos hMr hMr) (mul_pos hNr hNr)]
  have hNle : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNltM : (N : ℝ) < M := by exact_mod_cast hNM
  nlinarith [mul_pos (sub_pos.mpr hNltM) (by nlinarith : (0 : ℝ) < 3 * N * M - M - N)]

/-- The per-cell `log₂` configuration rate decays to `0` as `N → ∞`. -/
theorem tendsto_perCellLogRate : Filter.Tendsto perCellLogRate Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ ↦ 3 / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) * (N : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop)
  refine (sub_zero (0 : ℝ) ▸ h1.sub h2).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (perCellLogRate_eq_sub hN).symm

/-- Marginal `log₂` growth per added unit cell when stepping from `N × N` to `(N + 1) × (N + 1)`:
`3 / (2 * N + 1)`. -/
noncomputable def marginalPerCellLogRate (N : ℕ) : ℝ :=
  (3 : ℝ) / (2 * (N : ℝ) + 1)

/-- Unfolding formula for `marginalPerCellLogRate`. -/
theorem marginalPerCellLogRate_def (N : ℕ) :
    marginalPerCellLogRate N = (3 : ℝ) / (2 * (N : ℝ) + 1) := by rfl

/-- Exact bridge relating the marginal `log₂` step increment `(3 * (N + 1) - 1) - (3 * N - 1) = 3`
and the added cell count `(N + 1) ^ 2 - N ^ 2 = 2 * N + 1` to `marginalPerCellLogRate N`. -/
theorem marginalPerCellLogRate_eq_log2_step_div (P : TMPParams) {N : ℕ} (hN : 0 < N) :
    ((Nat.log 2 #(validConfigs P (N + 1) (N + 1)) -
        Nat.log 2 #(validConfigs P N N) : ℕ) : ℝ) /
      (((N + 1) * (N + 1) - N * N : ℕ) : ℝ) = marginalPerCellLogRate N := by
  rw [log2_card_validConfigs_square P (by omega), log2_card_validConfigs_square P hN,
    marginalPerCellLogRate_def, show 3 * (N + 1) - 1 - (3 * N - 1) = 3 by omega,
    Nat.sub_eq_of_eq_add (show (N + 1) * (N + 1) = 2 * N + 1 + N * N by ring)]
  push_cast; rfl

/-- The marginal per-cell `log₂` step increase is strictly decreasing on `ℕ`. -/
theorem strictAnti_marginalPerCellLogRate : StrictAnti marginalPerCellLogRate := by
  intro a b hab
  rw [marginalPerCellLogRate_def, marginalPerCellLogRate_def]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity)
    (by linarith [show (a : ℝ) < b by exact_mod_cast hab])

/-- The marginal per-cell `log₂` step increase is strictly decreasing on `Set.Ici 1`. -/
theorem strictAntiOn_marginalPerCellLogRate : StrictAntiOn marginalPerCellLogRate (Set.Ici 1) :=
  strictAnti_marginalPerCellLogRate.strictAntiOn _

/-- The marginal per-cell `log₂` step increase decays to `0` as `N → ∞`. -/
theorem tendsto_marginalPerCellLogRate :
    Filter.Tendsto marginalPerCellLogRate Filter.atTop (nhds 0) := by
  rw [show marginalPerCellLogRate = fun N : ℕ ↦ (3 : ℝ) / (2 * (N : ℝ) + 1) from
    funext marginalPerCellLogRate_def]
  exact tendsto_const_nhds.div_atTop
    ((Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).atTop_add
      tendsto_const_nhds)

/-! ### 4. Directional column-doubling (`2×`), row-quadrupling (`4×`), and Figure 7(a)–(c) -/

/-- Adding one column (`X → X + 1`) doubles the number of valid TMP configurations. -/
theorem card_validConfigs_add_col (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    #(validConfigs P (X + 1) Y) = 2 * #(validConfigs P X Y) := by
  rw [card_validConfigs P (by omega) hY, card_validConfigs P hX hY,
    show (X + 1) + 2 * Y - 1 = (X + 2 * Y - 1) + 1 by omega, pow_succ']

/-- Adding one row (`Y → Y + 1`) quadruples the number of valid TMP configurations. -/
theorem card_validConfigs_add_row (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    #(validConfigs P X (Y + 1)) = 4 * #(validConfigs P X Y) := by
  rw [card_validConfigs P hX (by omega), card_validConfigs P hX hY,
    show X + 2 * (Y + 1) - 1 = (X + 2 * Y - 1) + 2 by omega, pow_add]
  norm_num [mul_comm]

/-- Restriction of an `(X + 1) × Y` configuration to its left `X × Y` sub-tessellation. -/
def restrictCol {X Y : ℕ} (cfg : TessConfig (X + 1) Y) : TessConfig X Y :=
  fun x y ↦ cfg x.castSucc y

/-- Unfolding formula for `restrictCol`. -/
theorem restrictCol_def {X Y : ℕ} (cfg : TessConfig (X + 1) Y) :
    restrictCol cfg = fun x y ↦ cfg x.castSucc y := by rfl

@[simp]
theorem restrictCol_apply {X Y : ℕ} (cfg : TessConfig (X + 1) Y) (x : Fin X) (y : Fin Y) :
    restrictCol cfg x y = cfg x.castSucc y := by rfl

/-- Restriction of an `X × (Y + 1)` configuration to its bottom `X × Y` sub-tessellation. -/
def restrictRow {X Y : ℕ} (cfg : TessConfig X (Y + 1)) : TessConfig X Y :=
  fun x y ↦ cfg x y.castSucc

/-- Unfolding formula for `restrictRow`. -/
theorem restrictRow_def {X Y : ℕ} (cfg : TessConfig X (Y + 1)) :
    restrictRow cfg = fun x y ↦ cfg x y.castSucc := by rfl

@[simp]
theorem restrictRow_apply {X Y : ℕ} (cfg : TessConfig X (Y + 1)) (x : Fin X) (y : Fin Y) :
    restrictRow cfg x y = cfg x y.castSucc := by rfl

/-- Column restriction preserves validity. -/
theorem restrictCol_mem_validConfigs (P : TMPParams) {X Y : ℕ} {cfg : TessConfig (X + 1) Y}
    (hcfg : cfg ∈ validConfigs P (X + 1) Y) :
    restrictCol cfg ∈ validConfigs P X Y := by
  rw [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent] at hcfg ⊢
  exact ⟨fun x₁ x₂ y ↦ hcfg.1 x₁.castSucc x₂.castSucc y,
    fun x₁ x₂ y₁ y₂ hsum ↦ hcfg.2 x₁.castSucc x₂.castSucc y₁ y₂ hsum⟩

/-- Row restriction preserves validity. -/
theorem restrictRow_mem_validConfigs (P : TMPParams) {X Y : ℕ} {cfg : TessConfig X (Y + 1)}
    (hcfg : cfg ∈ validConfigs P X (Y + 1)) :
    restrictRow cfg ∈ validConfigs P X Y := by
  rw [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent] at hcfg ⊢
  exact ⟨fun x₁ x₂ y ↦ hcfg.1 x₁ x₂ y.castSucc,
    fun x₁ x₂ y₁ y₂ hsum ↦ hcfg.2 x₁ x₂ y₁.castSucc y₂.castSucc hsum⟩

private def extBit {M : ℕ} (f₀ : Fin M → Bool) (lastBit : Bool) (k : Fin (M + 1)) : Bool :=
  if hk : (k : ℕ) < M then f₀ ⟨k.1, hk⟩ else lastBit

private lemma extBit_castSucc {M : ℕ} (f₀ : Fin M → Bool) (lastBit : Bool) (k : Fin M) :
    extBit f₀ lastBit k.castSucc = f₀ k := by
  simp [extBit, k.isLt]

private lemma extBit_last {M : ℕ} (f₀ : Fin M → Bool) (lastBit : Bool) :
    extBit f₀ lastBit (Fin.last M) = lastBit := by
  simp [extBit]

private lemma extBlueBits_eq {X Y M : ℕ} (hX : 0 < X) (hY : 0 < Y) (hM : (X + Y - 1) + 1 = M)
    (b₀ : Fin (X + Y - 1) → Bool) (b : Fin M → Bool)
    (hagree : ∀ c : Fin X × Fin Y,
      b ⟨(c.1 : ℕ) + (c.2 : ℕ), by have := c.1.isLt; have := c.2.isLt; omega⟩ =
        b₀ (antiDiagIdx c.1 c.2)) :
    b = fun k ↦ extBit b₀ (b ((Fin.last (X + Y - 1)).cast hM)) (k.cast hM.symm) := by
  funext k
  by_cases hk : (k : ℕ) < X + Y - 1
  · let c := antiDiagCell hX hY ⟨k.1, hk⟩
    have hsum := antiDiagCell_sum hX hY ⟨k.1, hk⟩
    rw [show k.cast hM.symm = (antiDiagIdx c.1 c.2).castSucc from
        Fin.ext (by dsimp [c]; exact hsum.symm),
      extBit_castSucc, show k = ⟨(c.1 : ℕ) + (c.2 : ℕ), by omega⟩ from
        Fin.ext (by dsimp [c]; exact hsum.symm), hagree c]
  · rw [show k.cast hM.symm = Fin.last (X + Y - 1) from
        Fin.ext (by simp only [Fin.val_cast, Fin.val_last]; have := k.isLt; omega),
      extBit_last, show k = (Fin.last (X + Y - 1)).cast hM from
        Fin.ext (by simp only [Fin.val_cast, Fin.val_last]; have := k.isLt; omega)]

/-- Every valid `X × Y` configuration (`0 < X`, `0 < Y`) has exactly `2` valid column
extensions in `validConfigs P (X + 1) Y`. -/
theorem card_filter_restrictCol_eq_two (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    {cfg₀ : TessConfig X Y} (hcfg₀ : cfg₀ ∈ validConfigs P X Y) :
    #((validConfigs P (X + 1) Y).filter fun cfg ↦ restrictCol cfg = cfg₀) = 2 := by
  have hval₀ : IsFaceBoundaryValid P cfg₀ := (mem_validConfigs_iff P cfg₀).mp hcfg₀
  let bits₀ := validConfigsEquivBits P hX hY ⟨cfg₀, hval₀⟩
  have hdim : (X + Y - 1) + 1 = X + 1 + Y - 1 := by omega
  let extFn : Bool → TessConfig (X + 1) Y := fun bLast ↦
    ((validConfigsEquivBits P (by omega) hY).symm
      (bits₀.1, fun k ↦ extBit bits₀.2 bLast (k.cast hdim.symm))).1
  rw [show (2 : ℕ) = #(Finset.univ : Finset Bool) by simp]
  refine (Finset.card_bij (fun b _ ↦ extFn b) ?_ ?_ ?_).symm
  · intro b _
    refine Finset.mem_filter.mpr ⟨(mem_validConfigs_iff P _).mpr
      ((validConfigsEquivBits P (by omega) hY).symm _).2, ?_⟩
    ext x y
    rw [show cfg₀ = ((validConfigsEquivBits P hX hY).symm bits₀).1 from by simp [bits₀],
      restrictCol_apply]
    simp only [extFn, validConfigsEquivBits_symm_apply_coe]
    rw [show (antiDiagIdx x.castSucc y).cast hdim.symm = (antiDiagIdx x y).castSucc from
      Fin.ext (by simp [val_antiDiagIdx]), extBit_castSucc]
  · intro b₁ _ b₂ _ heq
    have hcast :
        (antiDiagIdx (Fin.last X) ⟨Y - 1, Nat.sub_lt hY Nat.one_pos⟩).cast hdim.symm =
          Fin.last (X + Y - 1) :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_last]; omega)
    simpa only [extFn, validConfigsEquivBits_symm_apply_coe, CellPhase.blueOpen_ofCreases,
      hcast, extBit_last] using congr_arg CellPhase.blueOpen
        (congr_fun₂ heq (Fin.last X) ⟨Y - 1, Nat.sub_lt hY Nat.one_pos⟩)
  · intro cfg hmem
    rcases Finset.mem_filter.mp hmem with ⟨hval, hres⟩
    have hv : IsFaceBoundaryValid P cfg := (mem_validConfigs_iff P cfg).mp hval
    let bits := validConfigsEquivBits P (by omega) hY ⟨cfg, hv⟩
    let bLast := bits.2 ((Fin.last (X + Y - 1)).cast hdim)
    refine ⟨bLast, Finset.mem_univ _, ?_⟩
    have hbits : bits = (bits₀.1, fun k ↦ extBit bits₀.2 bLast (k.cast hdim.symm)) := by
      refine Prod.ext (funext fun y ↦ ?_) ?_
      · change (cfg ⟨0, by omega⟩ y).greenOpen = (cfg₀ ⟨0, hX⟩ y).greenOpen
        rw [← hres, restrictCol_apply]; rfl
      · refine extBlueBits_eq hX hY hdim bits₀.2 bits.2 fun c ↦ ?_
        rw [show (⟨(c.1 : ℕ) + (c.2 : ℕ), by have := c.1.isLt; have := c.2.isLt; omega⟩ :
            Fin (X + 1 + Y - 1)) = antiDiagIdx c.1.castSucc c.2 from rfl]
        simp only [bits, validConfigsEquivBits_apply_snd_antiDiagIdx]
        rw [show cfg c.1.castSucc c.2 = cfg₀ c.1 c.2 from by
          simpa [restrictCol_apply] using congr_fun₂ hres c.1 c.2]
        exact (validConfigsEquivBits_apply_snd_antiDiagIdx P hX hY ⟨cfg₀, hval₀⟩ c.1 c.2).symm
    exact congrArg Subtype.val
      ((validConfigsEquivBits P (by omega) hY).symm_apply_eq.mpr hbits.symm)

/-- Every valid `X × Y` configuration (`0 < X`, `0 < Y`) has exactly `4` valid row extensions in
`validConfigs P X (Y + 1)`. -/
theorem card_filter_restrictRow_eq_four (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    {cfg₀ : TessConfig X Y} (hcfg₀ : cfg₀ ∈ validConfigs P X Y) :
    #((validConfigs P X (Y + 1)).filter fun cfg ↦ restrictRow cfg = cfg₀) = 4 := by
  have hval₀ : IsFaceBoundaryValid P cfg₀ := (mem_validConfigs_iff P cfg₀).mp hcfg₀
  let bits₀ := validConfigsEquivBits P hX hY ⟨cfg₀, hval₀⟩
  have hdim : (X + Y - 1) + 1 = X + (Y + 1) - 1 := by omega
  let extFn : Bool × Bool → TessConfig X (Y + 1) := fun gb ↦
    ((validConfigsEquivBits P hX (by omega)).symm
      (extBit bits₀.1 gb.1, fun k ↦ extBit bits₀.2 gb.2 (k.cast hdim.symm))).1
  rw [show (4 : ℕ) = #(Finset.univ : Finset (Bool × Bool)) by simp]
  refine (Finset.card_bij (fun gb _ ↦ extFn gb) ?_ ?_ ?_).symm
  · intro gb _
    refine Finset.mem_filter.mpr ⟨(mem_validConfigs_iff P _).mpr
      ((validConfigsEquivBits P hX (by omega)).symm _).2, ?_⟩
    ext x y
    rw [show cfg₀ = ((validConfigsEquivBits P hX hY).symm bits₀).1 from by simp [bits₀],
      restrictRow_apply]
    simp only [extFn, validConfigsEquivBits_symm_apply_coe, extBit_castSucc]
    rw [show (antiDiagIdx x y.castSucc).cast hdim.symm = (antiDiagIdx x y).castSucc from
      Fin.ext (by simp [val_antiDiagIdx]), extBit_castSucc]
  · intro gb₁ _ gb₂ _ heq
    have hcell := congr_fun₂ heq ⟨X - 1, Nat.sub_lt hX Nat.one_pos⟩ (Fin.last Y)
    have hcast :
        (antiDiagIdx ⟨X - 1, Nat.sub_lt hX Nat.one_pos⟩ (Fin.last Y)).cast hdim.symm =
          Fin.last (X + Y - 1) :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_last]; omega)
    exact Prod.ext
      (by simpa only [extFn, validConfigsEquivBits_symm_apply_coe, CellPhase.greenOpen_ofCreases,
        extBit_last] using congr_arg CellPhase.greenOpen hcell)
      (by simpa only [extFn, validConfigsEquivBits_symm_apply_coe, CellPhase.blueOpen_ofCreases,
        hcast, extBit_last] using congr_arg CellPhase.blueOpen hcell)
  · intro cfg hmem
    rcases Finset.mem_filter.mp hmem with ⟨hval, hres⟩
    have hv : IsFaceBoundaryValid P cfg := (mem_validConfigs_iff P cfg).mp hval
    let bits := validConfigsEquivBits P hX (by omega) ⟨cfg, hv⟩
    let gLast := bits.1 (Fin.last Y)
    let bLast := bits.2 ((Fin.last (X + Y - 1)).cast hdim)
    refine ⟨(gLast, bLast), Finset.mem_univ _, ?_⟩
    have hbits : bits =
        (extBit bits₀.1 gLast, fun k ↦ extBit bits₀.2 bLast (k.cast hdim.symm)) := by
      refine Prod.ext (funext fun y ↦ ?_) ?_
      · dsimp only
        by_cases hy : (y : ℕ) < Y
        · let y₀ : Fin Y := ⟨y.1, hy⟩
          rw [show y = y₀.castSucc from Fin.ext rfl, extBit_castSucc]
          change (cfg ⟨0, hX⟩ y₀.castSucc).greenOpen = (cfg₀ ⟨0, hX⟩ y₀).greenOpen
          rw [show cfg₀ ⟨0, hX⟩ y₀ = cfg ⟨0, hX⟩ y₀.castSucc from by
            simpa [restrictRow_apply] using (congr_fun₂ hres ⟨0, hX⟩ y₀).symm]
        · rw [show y = Fin.last Y from Fin.ext (by simp; have := y.isLt; omega), extBit_last]
      · refine extBlueBits_eq hX hY hdim bits₀.2 bits.2 fun c ↦ ?_
        rw [show (⟨(c.1 : ℕ) + (c.2 : ℕ), by have := c.1.isLt; have := c.2.isLt; omega⟩ :
            Fin (X + (Y + 1) - 1)) = antiDiagIdx c.1 c.2.castSucc from rfl]
        simp only [bits, validConfigsEquivBits_apply_snd_antiDiagIdx]
        rw [show cfg c.1 c.2.castSucc = cfg₀ c.1 c.2 from by
          simpa [restrictRow_apply] using congr_fun₂ hres c.1 c.2]
        exact (validConfigsEquivBits_apply_snd_antiDiagIdx P hX hY ⟨cfg₀, hval₀⟩ c.1 c.2).symm
    exact congrArg Subtype.val
      ((validConfigsEquivBits P hX (by omega)).symm_apply_eq.mpr hbits.symm)

/-- Figure 7(a) homogeneous `2 × 2` tessellation with four `.tmp` unit cells. -/
def allTmp2x2 : TessConfig 2 2 := fun _ _ ↦ .tmp

@[simp] theorem allTmp2x2_apply (x y : Fin 2) : allTmp2x2 x y = .tmp := by rfl

/-- `allTmp2x2` belongs to `validConfigs P 2 2` for every `P : TMPParams`. -/
theorem allTmp2x2_mem_validConfigs (P : TMPParams) : allTmp2x2 ∈ validConfigs P 2 2 := by
  rw [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent]
  exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Figure 7(b) `3 × 2` all-`.tmp` column extension of `allTmp2x2`. -/
def fig7bTmp : TessConfig 3 2 := fun _ _ ↦ .tmp

/-- Figure 7(b) `3 × 2` column extension of `allTmp2x2` with `(2, 1) = .otPlus`. -/
def fig7bOtPlus : TessConfig 3 2 := fun x y ↦ if x = 2 ∧ y = 1 then .otPlus else .tmp

@[simp] theorem fig7bTmp_apply (x : Fin 3) (y : Fin 2) : fig7bTmp x y = .tmp := by rfl
@[simp] theorem fig7bOtPlus_apply (x : Fin 3) (y : Fin 2) :
    fig7bOtPlus x y = if x = 2 ∧ y = 1 then .otPlus else .tmp := by rfl

/-- Figure 7(c) `2 × 3` all-`.tmp` row extension of `allTmp2x2`. -/
def fig7cTmpTmp : TessConfig 2 3 := fun _ _ ↦ .tmp

/-- Figure 7(c) `2 × 3` row extension of `allTmp2x2` with top row `.tmp`, `.otPlus`. -/
def fig7cTmpOtPlus : TessConfig 2 3 := fun x y ↦ if x = 1 ∧ y = 2 then .otPlus else .tmp

/-- Figure 7(c) `2 × 3` row extension of `allTmp2x2` with top row `.otMinus`, `.otMinus`. -/
def fig7cOtMinusOtMinus : TessConfig 2 3 := fun _ y ↦ if y = 2 then .otMinus else .tmp

/-- Figure 7(c) `2 × 3` row extension of `allTmp2x2` with top row `.otMinus`, `.defect`. -/
def fig7cOtMinusDefect : TessConfig 2 3 :=
  fun x y ↦ if y = 2 then (if x = 0 then .otMinus else .defect) else .tmp

@[simp] theorem fig7cTmpTmp_apply (x : Fin 2) (y : Fin 3) : fig7cTmpTmp x y = .tmp := by rfl
@[simp] theorem fig7cTmpOtPlus_apply (x : Fin 2) (y : Fin 3) :
    fig7cTmpOtPlus x y = if x = 1 ∧ y = 2 then .otPlus else .tmp := by rfl
@[simp] theorem fig7cOtMinusOtMinus_apply (x : Fin 2) (y : Fin 3) :
    fig7cOtMinusOtMinus x y = if y = 2 then .otMinus else .tmp := by rfl
@[simp] theorem fig7cOtMinusDefect_apply (x : Fin 2) (y : Fin 3) :
    fig7cOtMinusDefect x y =
      if y = 2 then (if x = 0 then .otMinus else .defect) else .tmp := by rfl

/-- Exact 2-element set of valid `3 × 2` column extensions of `allTmp2x2` (Figure 7b). -/
theorem extensionsCol_allTmp2x2_eq (P : TMPParams) :
    (validConfigs P 3 2).filter (fun cfg ↦ restrictCol cfg = allTmp2x2) =
      {fig7bTmp, fig7bOtPlus} := by
  have hsub :
      ({fig7bTmp, fig7bOtPlus} : Finset (TessConfig 3 2)) ⊆
        (validConfigs P 3 2).filter (fun cfg ↦ restrictCol cfg = allTmp2x2) := by
    intro cfg hmem
    rw [Finset.mem_filter, mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨by decide, by ext x y; rfl⟩
    · exact ⟨by decide, by ext x y; fin_cases x <;> fin_cases y <;> rfl⟩
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_pair (fun h ↦ by simpa using congr_fun₂ h 2 1),
    card_filter_restrictCol_eq_two P (by norm_num) (by norm_num) (allTmp2x2_mem_validConfigs P)]

/-- Figure 7(b) cardinality: `allTmp2x2` has exactly `2` valid column extensions. -/
theorem card_extensionsCol_allTmp2x2 (P : TMPParams) :
    #((validConfigs P 3 2).filter fun cfg ↦ restrictCol cfg = allTmp2x2) = 2 :=
  card_filter_restrictCol_eq_two P (by norm_num) (by norm_num) (allTmp2x2_mem_validConfigs P)

/-- Every cell in either Figure 7(b) column extension of `allTmp2x2` is `.tmp` or `.otPlus`. -/
theorem fig7b_phases_tmp_or_otPlus :
    ∀ cfg ∈ ({fig7bTmp, fig7bOtPlus} : Finset (TessConfig 3 2)),
      ∀ (x : Fin 3) (y : Fin 2), cfg x y = .tmp ∨ cfg x y = .otPlus := by
  intro cfg hmem x y
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact Or.inl rfl
  · simp only [fig7bOtPlus_apply]; split_ifs <;> simp

/-- Exact 4-element set of valid `2 × 3` row extensions of `allTmp2x2` (Figure 7c). -/
theorem extensionsRow_allTmp2x2_eq (P : TMPParams) :
    (validConfigs P 2 3).filter (fun cfg ↦ restrictRow cfg = allTmp2x2) =
      {fig7cTmpTmp, fig7cTmpOtPlus, fig7cOtMinusOtMinus, fig7cOtMinusDefect} := by
  have hsub :
      ({fig7cTmpTmp, fig7cTmpOtPlus, fig7cOtMinusOtMinus, fig7cOtMinusDefect} :
          Finset (TessConfig 2 3)) ⊆
        (validConfigs P 2 3).filter (fun cfg ↦ restrictRow cfg = allTmp2x2) := by
    intro cfg hmem
    rw [Finset.mem_filter, mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨by decide, by ext x y; rfl⟩
    · exact ⟨by decide, by ext x y; fin_cases x <;> fin_cases y <;> rfl⟩
    · exact ⟨by decide, by ext x y; fin_cases x <;> fin_cases y <;> rfl⟩
    · exact ⟨by decide, by ext x y; fin_cases x <;> fin_cases y <;> rfl⟩
  have h12 : fig7cTmpTmp ≠ fig7cTmpOtPlus := fun h ↦ by simpa using congr_fun₂ h 1 2
  have h13 : fig7cTmpTmp ≠ fig7cOtMinusOtMinus := fun h ↦ by simpa using congr_fun₂ h 0 2
  have h14 : fig7cTmpTmp ≠ fig7cOtMinusDefect := fun h ↦ by simpa using congr_fun₂ h 0 2
  have h23 : fig7cTmpOtPlus ≠ fig7cOtMinusOtMinus := fun h ↦ by simpa using congr_fun₂ h 0 2
  have h24 : fig7cTmpOtPlus ≠ fig7cOtMinusDefect := fun h ↦ by simpa using congr_fun₂ h 0 2
  have h34 : fig7cOtMinusOtMinus ≠ fig7cOtMinusDefect := fun h ↦ by simpa using congr_fun₂ h 1 2
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34,
    card_filter_restrictRow_eq_four P (by norm_num) (by norm_num) (allTmp2x2_mem_validConfigs P)]

/-- Figure 7(c) cardinality: `allTmp2x2` has exactly `4` valid row extensions. -/
theorem card_extensionsRow_allTmp2x2 (P : TMPParams) :
    #((validConfigs P 2 3).filter fun cfg ↦ restrictRow cfg = allTmp2x2) = 4 :=
  card_filter_restrictRow_eq_four P (by norm_num) (by norm_num) (allTmp2x2_mem_validConfigs P)

/-- Across the 4 Figure 7(c) row extensions of `allTmp2x2`, all four `CellPhase` states appear in
the newly added top row `y = 2`. -/
theorem fig7c_realizes_all_phases :
    ∀ s : CellPhase,
      ∃ cfg ∈ ({fig7cTmpTmp, fig7cTmpOtPlus, fig7cOtMinusOtMinus, fig7cOtMinusDefect} :
          Finset (TessConfig 2 3)),
        ∃ x : Fin 2, cfg x 2 = s := by
  rintro (_ | _ | _ | _)
  exacts [⟨fig7cTmpTmp, by simp, 0, rfl⟩, ⟨fig7cTmpOtPlus, by simp, 1, rfl⟩,
    ⟨fig7cOtMinusOtMinus, by simp, 0, rfl⟩, ⟨fig7cOtMinusDefect, by simp, 1, rfl⟩]

end Papers.arxiv_2107_05139
