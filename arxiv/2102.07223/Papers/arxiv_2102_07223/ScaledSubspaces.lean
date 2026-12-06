module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Kheirfam, "A new search direction for
   full-Newton step infeasible interior-point method in linear optimization", arXiv:2102.07223v1,
   https://arxiv.org/abs/2102.07223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07223.Preliminaries
public import Papers.arxiv_2102_07223.SearchDirections

/-!
# Scaled Subspaces, Orthogonal Meet, and Roos Step-Energy Bounds

This module formalizes the orthogonal subspace decomposition and Roos's step-energy bound for the
rescaled search-direction energy `ω = (‖d_x‖² + ‖d_s‖²) / 2` in the full-Newton step infeasible
interior-point method of B. Kheirfam (`arXiv:2102.07223v1`), proved under standard Lean axioms:

1. **Scaled null space, scaled row space, and unique orthogonal meet** (`OrthogonalMeet`): the
   scaled null space `inScaledNullSpace`, its orthogonal complement `inScaledRowSpace`, bridge
   characterizations via `scaledMatrix`, unique orthogonal intersection `orthoMeetPoint`
   (`existsUnique_orthoMeetPoint`, `orthoMeetPoint_spec`, `orthoMeetPoint_unique`), and the energy
   upper bound `two_mul_omegaVal_le`.
2. **Roos's bound and proximity-based norm estimates** (`RoosAndProximityBounds`): upper bound on
   `‖q‖` via the minimum entry of `v` (`vecNorm_orthoMeetPoint_le_div_inf`), proximity control on
   `‖e - v‖`, `‖v‖`, and `min_j v_j` (`vecNorm_one_sub_le_four_mul_proximity`,
   `vecNorm_le_sqrt_card_add_four_mul_proximity`, `one_sub_four_mul_proximity_le_apply`), and the
   combined bound `vecNorm_orthoMeetPoint_le`.

## Main declarations

- `Papers.arxiv_2102_07223.inScaledNullSpace`,
  `Papers.arxiv_2102_07223.inScaledRowSpace`,
  `Papers.arxiv_2102_07223.inScaledNullSpace_iff_scaledMatrix_mulVec`,
  `Papers.arxiv_2102_07223.inScaledRowSpace_iff_exists_transpose_scaledMatrix_mulVec`,
  `Papers.arxiv_2102_07223.inScaledRowSpace_iff_dotProduct_eq_zero`,
  `Papers.arxiv_2102_07223.existsUnique_orthoMeetPoint`,
  `Papers.arxiv_2102_07223.orthoMeetPoint`,
  `Papers.arxiv_2102_07223.orthoMeetPoint_spec`,
  `Papers.arxiv_2102_07223.orthoMeetPoint_unique`,
  `Papers.arxiv_2102_07223.two_mul_omegaVal_eq`,
  `Papers.arxiv_2102_07223.two_mul_omegaVal_le_of_ortho`,
  `Papers.arxiv_2102_07223.two_mul_omegaVal_le`.
- `Papers.arxiv_2102_07223.inf'_scaledV_pos`,
  `Papers.arxiv_2102_07223.vecNorm_orthoMeetPoint_le_div_inf`,
  `Papers.arxiv_2102_07223.vecNorm_one_sub_le_four_mul_proximity`,
  `Papers.arxiv_2102_07223.vecNorm_le_sqrt_card_add_four_mul_proximity`,
  `Papers.arxiv_2102_07223.one_sub_four_mul_proximity_le_apply`,
  `Papers.arxiv_2102_07223.one_sub_four_mul_proximity_le_inf`,
  `Papers.arxiv_2102_07223.vecNorm_orthoMeetPoint_le`.

## Source correspondence

Corresponds to Section 4.2 (`main.tex`, lines 421–453) of `arXiv:2102.07223v1`:
- Section 4.2, Equation `(28)` (`main.tex:421–434`): `inScaledNullSpace`,
  `inScaledRowSpace`, `existsUnique_orthoMeetPoint`, `orthoMeetPoint`, `two_mul_omegaVal_eq`,
  `two_mul_omegaVal_le`.
- Section 4.2, Equation `(29)` (`main.tex:435–438`):
  `vecNorm_orthoMeetPoint_le_div_inf`.
- Section 4.2, Equation `(30)` (`main.tex:439–453`):
  `vecNorm_one_sub_le_four_mul_proximity`, `vecNorm_le_sqrt_card_add_four_mul_proximity`,
  `one_sub_four_mul_proximity_le_apply`, `vecNorm_orthoMeetPoint_le`.
-/

public section

open scoped Matrix
open Optimization.InteriorPoint (vecNorm vecNorm_def vecNorm_zero vecNorm_nonneg vecNorm_sq
  vecNorm_smul vecNorm_neg vecNorm_add_le vecNorm_eq_zero_iff)

namespace Papers.arxiv_2102_07223

/-! ### 1. Scaled Subspaces, Unique Orthogonal Meet, and Energy Bound -/

section OrthogonalMeet

variable {m n : Type*}

/-- Membership in the null space `N(Ā)` of the scaled matrix `Ā = A diag(x / v)`, stated without
decidable equality on `n`: `A *ᵥ (fun j ↦ (x j / v j) * u j) = 0`. -/
@[expose] def inScaledNullSpace [Fintype n] (A : Matrix m n ℝ) (x v u : n → ℝ) : Prop :=
  A *ᵥ (fun j ↦ (x j / v j) * u j) = 0

/-- Definitional unfolding of `inScaledNullSpace`. -/
theorem inScaledNullSpace_def [Fintype n] (A : Matrix m n ℝ) (x v u : n → ℝ) :
    inScaledNullSpace A x v u = (A *ᵥ (fun j ↦ (x j / v j) * u j) = 0) := rfl

/-- Characterization of `inScaledNullSpace`. -/
@[simp, grind =] theorem inScaledNullSpace_iff [Fintype n] {A : Matrix m n ℝ} {x v u : n → ℝ} :
    inScaledNullSpace A x v u ↔ A *ᵥ (fun j ↦ (x j / v j) * u j) = 0 := Iff.rfl

/-- Membership in the row space `N(Ā)⊥` of the scaled matrix `Ā = A diag(x / v)`, stated without
decidable equality on `n`: `∃ y, w = fun j ↦ (x j / v j) * (Aᵀ *ᵥ y) j`. -/
@[expose] def inScaledRowSpace [Fintype m] (A : Matrix m n ℝ) (x v w : n → ℝ) : Prop :=
  ∃ y : m → ℝ, w = fun j ↦ (x j / v j) * (Aᵀ *ᵥ y) j

/-- Definitional unfolding of `inScaledRowSpace`. -/
theorem inScaledRowSpace_def [Fintype m] (A : Matrix m n ℝ) (x v w : n → ℝ) :
    inScaledRowSpace A x v w = (∃ y : m → ℝ, w = fun j ↦ (x j / v j) * (Aᵀ *ᵥ y) j) := rfl

/-- Characterization of `inScaledRowSpace`. -/
@[simp, grind =] theorem inScaledRowSpace_iff [Fintype m] {A : Matrix m n ℝ} {x v w : n → ℝ} :
    inScaledRowSpace A x v w ↔ ∃ y : m → ℝ, w = fun j ↦ (x j / v j) * (Aᵀ *ᵥ y) j := Iff.rfl

/-- Equivalence between `inScaledNullSpace A x v u` and `scaledMatrix A x v *ᵥ u = 0` under
`[DecidableEq n]`. -/
theorem inScaledNullSpace_iff_scaledMatrix_mulVec [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x v u : n → ℝ) :
    inScaledNullSpace A x v u ↔ scaledMatrix A x v *ᵥ u = 0 := by
  rw [inScaledNullSpace_iff, scaledMatrix_mulVec]

/-- Equivalence between `inScaledRowSpace A x v w` and membership in the range of
`(scaledMatrix A x v)ᵀ *ᵥ ·` under `[DecidableEq n]`. -/
theorem inScaledRowSpace_iff_exists_transpose_scaledMatrix_mulVec [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x v w : n → ℝ) :
    inScaledRowSpace A x v w ↔ ∃ y : m → ℝ, w = (scaledMatrix A x v)ᵀ *ᵥ y := by
  simp only [inScaledRowSpace_iff, transpose_scaledMatrix_mulVec]

private theorem dotProduct_eq_zero_of_inScaledNullSpace_of_inScaledRowSpace
    [Fintype m] [Fintype n] {A : Matrix m n ℝ} {x v u w : n → ℝ}
    (hu : inScaledNullSpace A x v u) (hw : inScaledRowSpace A x v w) :
    u ⬝ᵥ w = 0 := by
  rw [inScaledNullSpace_iff] at hu
  rw [inScaledRowSpace_iff] at hw
  obtain ⟨y, rfl⟩ := hw
  have h1 : u ⬝ᵥ (fun j ↦ (x j / v j) * (Aᵀ *ᵥ y) j) =
      (fun j ↦ (x j / v j) * u j) ⬝ᵥ (Aᵀ *ᵥ y) := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hu, dotProduct_zero]

private theorem inScaledNullSpace_zero [Fintype n] (A : Matrix m n ℝ) (x v : n → ℝ) :
    inScaledNullSpace A x v 0 := by
  rw [inScaledNullSpace_iff]
  have hz : (fun j : n ↦ (x j / v j) * (0 : n → ℝ) j) = 0 := by ext j; simp
  rw [hz, Matrix.mulVec_zero]

private theorem inScaledNullSpace_add [Fintype n] {A : Matrix m n ℝ} {x v u₁ u₂ : n → ℝ}
    (h₁ : inScaledNullSpace A x v u₁) (h₂ : inScaledNullSpace A x v u₂) :
    inScaledNullSpace A x v (u₁ + u₂) := by
  rw [inScaledNullSpace_iff] at h₁ h₂ ⊢
  have hadd : (fun j : n ↦ (x j / v j) * (u₁ + u₂) j) =
      (fun j ↦ (x j / v j) * u₁ j) + fun j ↦ (x j / v j) * u₂ j := by
    ext j; simp only [Pi.add_apply]; ring
  rw [hadd, Matrix.mulVec_add, h₁, h₂, add_zero]

private theorem inScaledNullSpace_sub [Fintype n] {A : Matrix m n ℝ} {x v u₁ u₂ : n → ℝ}
    (h₁ : inScaledNullSpace A x v u₁) (h₂ : inScaledNullSpace A x v u₂) :
    inScaledNullSpace A x v (u₁ - u₂) := by
  rw [inScaledNullSpace_iff] at h₁ h₂ ⊢
  have hsub : (fun j : n ↦ (x j / v j) * (u₁ - u₂) j) =
      (fun j ↦ (x j / v j) * u₁ j) - fun j ↦ (x j / v j) * u₂ j := by
    ext j; simp only [Pi.sub_apply]; ring
  rw [hsub, Matrix.mulVec_sub, h₁, h₂, sub_zero]

private theorem inScaledRowSpace_add [Fintype m] {A : Matrix m n ℝ} {x v w₁ w₂ : n → ℝ}
    (h₁ : inScaledRowSpace A x v w₁) (h₂ : inScaledRowSpace A x v w₂) :
    inScaledRowSpace A x v (w₁ + w₂) := by
  rw [inScaledRowSpace_iff] at h₁ h₂ ⊢
  obtain ⟨y₁, rfl⟩ := h₁
  obtain ⟨y₂, rfl⟩ := h₂
  refine ⟨y₁ + y₂, ?_⟩
  ext j
  simp only [Pi.add_apply, Matrix.mulVec_add]
  ring

private theorem inScaledRowSpace_sub [Fintype m] {A : Matrix m n ℝ} {x v w₁ w₂ : n → ℝ}
    (h₁ : inScaledRowSpace A x v w₁) (h₂ : inScaledRowSpace A x v w₂) :
    inScaledRowSpace A x v (w₁ - w₂) := by
  rw [inScaledRowSpace_iff] at h₁ h₂ ⊢
  obtain ⟨y₁, rfl⟩ := h₁
  obtain ⟨y₂, rfl⟩ := h₂
  refine ⟨y₁ - y₂, ?_⟩
  ext j
  simp only [Pi.sub_apply, Matrix.mulVec_sub]
  ring

private theorem eq_zero_of_inScaledNullSpace_of_inScaledRowSpace [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {x v u : n → ℝ}
    (hn : inScaledNullSpace A x v u) (hr : inScaledRowSpace A x v u) : u = 0 :=
  dotProduct_self_eq_zero.mp (dotProduct_eq_zero_of_inScaledNullSpace_of_inScaledRowSpace hn hr)

private theorem exists_orthoDecomp [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {x v : n → ℝ} (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j) (hv : ∀ j, 0 < v j)
    (z : n → ℝ) :
    ∃ u w : n → ℝ, z = u + w ∧ inScaledNullSpace A x v u ∧ inScaledRowSpace A x v w := by
  classical
  let B := scaledMatrix A x v
  have hB : B.HasFullRowRank := hasFullRowRank_scaledMatrix hA hx hv
  obtain ⟨Gunit, hGeq⟩ := hB.posDef_mul_transpose.isUnit
  let y : m → ℝ := (↑Gunit⁻¹ : Matrix m m ℝ) *ᵥ (B *ᵥ z)
  let w : n → ℝ := Bᵀ *ᵥ y
  let u : n → ℝ := z - w
  refine ⟨u, w, by ext j; simp [u], ?_, ?_⟩
  · rw [inScaledNullSpace_iff_scaledMatrix_mulVec]
    dsimp [u, w, y]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← hGeq, Matrix.mulVec_mulVec, Units.mul_inv,
      Matrix.one_mulVec, sub_self]
  · rw [inScaledRowSpace_iff_exists_transpose_scaledMatrix_mulVec]
    exact ⟨y, rfl⟩

/-- Orthogonality characterization of `inScaledRowSpace A x v w`: under full row rank of `A` and
strict positivity of `x` and `v`, `w` lies in the scaled row space if and only if it is orthogonal
to every vector in `inScaledNullSpace A x v`. -/
theorem inScaledRowSpace_iff_dotProduct_eq_zero [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {x v w : n → ℝ} (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j) (hv : ∀ j, 0 < v j) :
    inScaledRowSpace A x v w ↔ ∀ u, inScaledNullSpace A x v u → u ⬝ᵥ w = 0 := by
  refine ⟨fun hw u hu ↦ dotProduct_eq_zero_of_inScaledNullSpace_of_inScaledRowSpace hu hw, ?_⟩
  intro horth
  obtain ⟨u, wRow, hdecomp, huN, hwR⟩ := exists_orthoDecomp hA hx hv w
  have hu_dot_self : u ⬝ᵥ u = 0 := by
    have h1 : u ⬝ᵥ w = 0 := horth u huN
    have h2 : u ⬝ᵥ wRow = 0 :=
      dotProduct_eq_zero_of_inScaledNullSpace_of_inScaledRowSpace huN hwR
    have hu_eq : u = w - wRow := by rw [hdecomp]; ext j; simp
    nth_rw 2 [hu_eq]
    rw [dotProduct_sub, h1, h2, sub_zero]
  have hu0 : u = 0 := dotProduct_self_eq_zero.mp hu_dot_self
  have hw_eq : w = wRow := by rw [hdecomp, hu0, zero_add]
  rwa [hw_eq]

/-- Existence and uniqueness of the point `q` where the affine subspace `dxScaled + N(Ā)` meets
`dsScaled + N(Ā)⊥` whenever `A` has full row rank and `x`, `v` are coordinatewise positive. -/
theorem existsUnique_orthoMeetPoint [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {x v : n → ℝ} (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j) (hv : ∀ j, 0 < v j)
    (dxScaled dsScaled : n → ℝ) :
    ∃! q : n → ℝ,
      inScaledNullSpace A x v (dxScaled - q) ∧ inScaledRowSpace A x v (dsScaled - q) := by
  obtain ⟨uDs, wDs, hDs, huDs, hwDs⟩ := exists_orthoDecomp hA hx hv dsScaled
  obtain ⟨uDx, wDx, hDx, huDx, hwDx⟩ := exists_orthoDecomp hA hx hv dxScaled
  let q := uDs + wDx
  have hdxq : dxScaled - q = uDx - uDs := by
    have h1 : dxScaled - (uDs + wDx) = (uDx + wDx) - (uDs + wDx) := by rw [hDx]
    rw [h1]; ext j; simp
  have hdsq : dsScaled - q = wDs - wDx := by
    have h1 : dsScaled - (uDs + wDx) = (uDs + wDs) - (uDs + wDx) := by rw [hDs]
    rw [h1]; ext j; simp
  refine ⟨q, ⟨hdxq ▸ inScaledNullSpace_sub huDx huDs,
      hdsq ▸ inScaledRowSpace_sub hwDs hwDx⟩, ?_⟩
  rintro q' ⟨hqN, hqR⟩
  have hsubN : inScaledNullSpace A x v (q' - q) := by
    have heq : q' - q = (dxScaled - q) - (dxScaled - q') := by ext j; simp
    rw [heq]
    exact inScaledNullSpace_sub (hdxq ▸ inScaledNullSpace_sub huDx huDs) hqN
  have hsubR : inScaledRowSpace A x v (q' - q) := by
    have heq : q' - q = (dsScaled - q) - (dsScaled - q') := by ext j; simp
    rw [heq]
    exact inScaledRowSpace_sub (hdsq ▸ inScaledRowSpace_sub hwDs hwDx) hqR
  exact sub_eq_zero.mp (eq_zero_of_inScaledNullSpace_of_inScaledRowSpace hsubN hsubR)

/-- Totalized selector for the unique intersection point `q` of `dxScaled + N(Ā)` and
`dsScaled + N(Ā)⊥`, defaulting to `0` when no such point exists. -/
@[expose]
noncomputable def orthoMeetPoint [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (x v dxScaled dsScaled : n → ℝ) : n → ℝ :=
  @dite _
    (∃ q : n → ℝ,
      inScaledNullSpace A x v (dxScaled - q) ∧ inScaledRowSpace A x v (dsScaled - q))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `orthoMeetPoint`. -/
theorem orthoMeetPoint_def [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (x v dxScaled dsScaled : n → ℝ) :
    orthoMeetPoint A x v dxScaled dsScaled =
      @dite _
        (∃ q : n → ℝ,
          inScaledNullSpace A x v (dxScaled - q) ∧ inScaledRowSpace A x v (dsScaled - q))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Characterization of `orthoMeetPoint`: when `A` has full row rank and `x`, `v` are
coordinatewise strictly positive, `dxScaled - q ∈ N(Ā)` and `dsScaled - q ∈ N(Ā)⊥`. -/
theorem orthoMeetPoint_spec [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {x v : n → ℝ} (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j) (hv : ∀ j, 0 < v j)
    (dxScaled dsScaled : n → ℝ) :
    inScaledNullSpace A x v (dxScaled - orthoMeetPoint A x v dxScaled dsScaled) ∧
      inScaledRowSpace A x v (dsScaled - orthoMeetPoint A x v dxScaled dsScaled) := by
  rw [orthoMeetPoint_def]
  split_ifs with hex
  · exact Classical.choose_spec hex
  · exact absurd (existsUnique_orthoMeetPoint hA hx hv dxScaled dsScaled).exists hex

/-- Uniqueness characterization of `orthoMeetPoint`: any point `q` satisfying
`dxScaled - q ∈ N(Ā)` and `dsScaled - q ∈ N(Ā)⊥` coincides with `orthoMeetPoint`. -/
theorem orthoMeetPoint_unique [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {x v dxScaled dsScaled q : n → ℝ} (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j)
    (hv : ∀ j, 0 < v j) (hqN : inScaledNullSpace A x v (dxScaled - q))
    (hqR : inScaledRowSpace A x v (dsScaled - q)) :
    orthoMeetPoint A x v dxScaled dsScaled = q :=
  (existsUnique_orthoMeetPoint hA hx hv dxScaled dsScaled).unique
    (orthoMeetPoint_spec hA hx hv dxScaled dsScaled) ⟨hqN, hqR⟩

/-- Exact algebraic energy identity `2 ω = ‖q‖² + ‖p_v - q‖²` whenever `dxScaled - q` and
`dsScaled - q` are orthogonal and `dxScaled + dsScaled = pvVec v`. -/
theorem two_mul_omegaVal_eq [Fintype n] {v dxScaled dsScaled q : n → ℝ}
    (horth : (dxScaled - q) ⬝ᵥ (dsScaled - q) = 0) (hsum : dxScaled + dsScaled = pvVec v) :
    2 * omegaVal dxScaled dsScaled = vecNorm q ^ 2 + vecNorm (pvVec v - q) ^ 2 := by
  rw [omegaVal_def, ← hsum, vecNorm_sq, vecNorm_sq, vecNorm_sq, vecNorm_sq]
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at horth ⊢
  rw [dotProduct_comm q dsScaled] at horth
  rw [dotProduct_comm dsScaled dxScaled, dotProduct_comm q dxScaled, dotProduct_comm q dsScaled]
  linarith

/-- Triangle-inequality bound `2 ω ≤ ‖q‖² + (‖q‖ + 2 δ(v))²` for any vector `q` satisfying
`(dxScaled - q) ⬝ᵥ (dsScaled - q) = 0` when `dxScaled + dsScaled = pvVec v`. -/
theorem two_mul_omegaVal_le_of_ortho [Fintype n] {v dxScaled dsScaled q : n → ℝ}
    (horth : (dxScaled - q) ⬝ᵥ (dsScaled - q) = 0) (hsum : dxScaled + dsScaled = pvVec v) :
    2 * omegaVal dxScaled dsScaled ≤ vecNorm q ^ 2 + (vecNorm q + 2 * proximity v) ^ 2 := by
  rw [two_mul_omegaVal_eq horth hsum]
  have htri : vecNorm (pvVec v - q) ≤ vecNorm q + 2 * proximity v := by
    have h1 : vecNorm (pvVec v - q) = vecNorm (pvVec v + (-q)) := by rw [sub_eq_add_neg]
    have h2 := vecNorm_add_le (pvVec v) (-q)
    rw [vecNorm_neg] at h2
    rw [proximity_def]
    linarith
  have hsq : vecNorm (pvVec v - q) ^ 2 ≤ (vecNorm q + 2 * proximity v) ^ 2 :=
    sq_le_sq' (by linarith [vecNorm_nonneg (pvVec v - q), vecNorm_nonneg q, proximity_nonneg v])
      htri
  linarith

/-- Energy upper bound `2 ω ≤ ‖q‖² + (‖q‖ + 2 δ(v))²` at the unique orthogonal meet point
`q = orthoMeetPoint A x v dxScaled dsScaled`. -/
theorem two_mul_omegaVal_le [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {x v dxScaled dsScaled : n → ℝ} (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j)
    (hv : ∀ j, 0 < v j) (hsum : dxScaled + dsScaled = pvVec v) :
    2 * omegaVal dxScaled dsScaled ≤
      vecNorm (orthoMeetPoint A x v dxScaled dsScaled) ^ 2 +
        (vecNorm (orthoMeetPoint A x v dxScaled dsScaled) + 2 * proximity v) ^ 2 := by
  obtain ⟨hqN, hqR⟩ := orthoMeetPoint_spec hA hx hv dxScaled dsScaled
  have horth : (dxScaled - orthoMeetPoint A x v dxScaled dsScaled) ⬝ᵥ
      (dsScaled - orthoMeetPoint A x v dxScaled dsScaled) = 0 :=
    dotProduct_eq_zero_of_inScaledNullSpace_of_inScaledRowSpace hqN hqR
  exact two_mul_omegaVal_le_of_ortho horth hsum

end OrthogonalMeet

/-! ### 2. Roos's Bound and Proximity-Based Norm Estimates -/

section RoosAndProximityBounds

variable {m n : Type*}

private theorem vecNorm_le_sum_of_nonneg [Fintype n] {a : n → ℝ} (ha : ∀ j, 0 ≤ a j) :
    vecNorm a ≤ ∑ j, a j := by
  have hsq : vecNorm a ^ 2 ≤ (∑ j, a j) ^ 2 := by
    rw [vecNorm_sq, dotProduct, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (ha j)
    exact Finset.single_le_sum (fun i _ ↦ ha i) (Finset.mem_univ j)
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun j _ ↦ ha j)

private theorem vecNorm_abs [Fintype n] (a : n → ℝ) :
    vecNorm (fun j ↦ |a j|) = vecNorm a := by
  rw [vecNorm_def, vecNorm_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ abs_mul_abs_self (a j)

private theorem vecNorm_one_eq_sqrt_card [Fintype n] :
    vecNorm (1 : n → ℝ) = Real.sqrt (Fintype.card n) := by
  rw [vecNorm_def]; congr 1; simp [dotProduct]

private theorem vecNorm_sq_add_of_dot_zero [Fintype n] {u w : n → ℝ} (huw : u ⬝ᵥ w = 0) :
    vecNorm (u + w) ^ 2 = vecNorm u ^ 2 + vecNorm w ^ 2 := by
  rw [vecNorm_sq, vecNorm_sq, vecNorm_sq, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm w u, huw]
  ring

/-- Strict positivity of the minimum coordinate `min_j v_j` of `scaledV x s μ` on a nonempty
index set when `x > 0`, `s > 0`, and `μ > 0`. -/
theorem inf'_scaledV_pos [Fintype n] [Nonempty n] {x s : n → ℝ} {μ : ℝ}
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) (hμ : 0 < μ) :
    0 < Finset.univ.inf' Finset.univ_nonempty (scaledV x s μ) :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ scaledV_pos (hx j) (hs j) hμ

/-- Roos's upper bound `‖q‖ ≤ θ (n + ‖v‖²) / min(v)` on the orthogonal meet point
`q = orthoMeetPoint A x v dxS dsS` of the scaled Newton subspaces. -/
theorem vecNorm_orthoMeetPoint_le_div_inf [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ}
    {ξ θ ν μ : ℝ} {x : n → ℝ} {y : m → ℝ} {s dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ) (hθ : 0 ≤ θ) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hμ : μ = ν * ξ ^ 2)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ)
    (hxFeas : LinearProgramming.IsStrictPrimalFeasible A (perturbedB A b ξ ν) x)
    (hdFeas : IsStrictDualSlackFeasible A (perturbedC c ξ ν) y s)
    (hstep : IsNewtonStep A x s (rB0 A b ξ) (rC0 c ξ) θ ν μ dx dy ds) :
    let v := scaledV x s μ
    let dxS := fun j ↦ v j * dx j / x j
    let dsS := fun j ↦ v j * ds j / s j
    let q := orthoMeetPoint A x v dxS dsS
    let vmin := Finset.univ.inf' Finset.univ_nonempty v
    vecNorm q ≤ θ * ((Fintype.card n : ℝ) + vecNorm v ^ 2) / vmin := by
  intro v dxS dsS q vmin
  have hμ_pos : 0 < μ := by rw [hμ]; positivity
  have hx_pos : ∀ j, 0 < x j := hxFeas.pos
  have hs_pos : ∀ j, 0 < s j := hdFeas.pos
  have hv_pos : ∀ j, 0 < v j := fun j ↦ scaledV_pos (hx_pos j) (hs_pos j) hμ_pos
  have hvmin_pos : 0 < vmin := inf'_scaledV_pos hx_pos hs_pos hμ_pos
  have hv_sq : ∀ j, v j ^ 2 = x j * s j / μ :=
    fun j ↦ scaledV_sq (hx_pos j).le (hs_pos j).le hμ_pos.le
  let a : n → ℝ := fun j ↦ θ * ν * (v j / x j) * (xStar j - ξ)
  let bVec : n → ℝ := fun j ↦ θ * ν * (v j / s j) * (sStar j - ξ)
  have ha_null : inScaledNullSpace A x v (dxS - a) := by
    rw [inScaledNullSpace_iff]
    have hvec : (fun j ↦ (x j / v j) * (dxS - a) j) =
        dx - (θ * ν) • (xStar - initX ξ) := by
      ext j
      have hxj : x j ≠ 0 := (hx_pos j).ne'
      have hvj : v j ≠ 0 := (hv_pos j).ne'
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, initX_apply, dxS, a]
      field_simp
    have hsub : A *ᵥ ((θ * ν) • (xStar - initX ξ)) = (θ * ν) • rB0 A b ξ := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hxStar.isPrimalFeasible.mulVec_eq, rB0_def]
    rw [hvec, Matrix.mulVec_sub, hstep.primal_eq, hsub, sub_self]
  have hb_row : inScaledRowSpace A x v (dsS - bVec) := by
    rw [inScaledRowSpace_iff]
    refine ⟨(θ * ν / μ) • yStar - (1 / μ) • dy, ?_⟩
    ext j
    have hxj : x j ≠ 0 := (hx_pos j).ne'
    have hsj : s j ≠ 0 := (hs_pos j).ne'
    have hvj : v j ≠ 0 := (hv_pos j).ne'
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    have hv_rat : v j / s j = (x j / v j) / μ := by
      calc
        v j / s j = v j ^ 2 / (s j * v j) := by field_simp
        _ = (x j * s j / μ) / (s j * v j) := by rw [hv_sq j]
        _ = (x j / v j) / μ := by field_simp
    have hdual_j := congrFun hstep.dual_eq j
    have hstar_j := congrFun hdStar.isDualSlackFeasible.eq_c j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rC0_apply] at hdual_j hstar_j
    have hds_eq : ds j - θ * ν * (sStar j - ξ) =
        θ * ν * (Aᵀ *ᵥ yStar) j - (Aᵀ *ᵥ dy) j := by
      linear_combination hdual_j - (θ * ν) * hstar_j
    simp only [Pi.sub_apply, dsS, bVec, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul]
    calc
      v j * ds j / s j - θ * ν * (v j / s j) * (sStar j - ξ)
          = (v j / s j) * (ds j - θ * ν * (sStar j - ξ)) := by ring
      _ = ((x j / v j) / μ) * (ds j - θ * ν * (sStar j - ξ)) := by rw [hv_rat]
      _ = (x j / v j) * ((ds j - θ * ν * (sStar j - ξ)) / μ) := by ring
      _ = (x j / v j) * ((θ * ν * (Aᵀ *ᵥ yStar) j - (Aᵀ *ᵥ dy) j) / μ) := by rw [hds_eq]
      _ = (x j / v j) * (θ * ν / μ * (Aᵀ *ᵥ yStar) j - 1 / μ * (Aᵀ *ᵥ dy) j) := by ring
  obtain ⟨hqN, hqR⟩ := orthoMeetPoint_spec hA hx_pos hv_pos dxS dsS
  obtain ⟨u, w, hq_eq, huN, hwR⟩ := exists_orthoDecomp hA hx_pos hv_pos q
  have hawN : inScaledNullSpace A x v (a - w) := by
    have heq : a - w = ((dxS - q) + u) - (dxS - a) := by
      rw [hq_eq]; ext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [heq]
    exact inScaledNullSpace_sub (inScaledNullSpace_add hqN huN) ha_null
  have hbuR : inScaledRowSpace A x v (bVec - u) := by
    have heq : bVec - u = ((dsS - q) + w) - (dsS - bVec) := by
      rw [hq_eq]; ext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [heq]
    exact inScaledRowSpace_sub (inScaledRowSpace_add hqR hwR) hb_row
  have hw_le_a : vecNorm w ^ 2 ≤ vecNorm a ^ 2 := by
    have hdecomp_a : a = w + (a - w) := by ext j; simp
    have hdot : w ⬝ᵥ (a - w) = 0 := by
      rw [dotProduct_comm]
      exact dotProduct_eq_zero_of_inScaledNullSpace_of_inScaledRowSpace hawN hwR
    rw [hdecomp_a, vecNorm_sq_add_of_dot_zero hdot]
    linarith [sq_nonneg (vecNorm (a - w))]
  have hu_le_b : vecNorm u ^ 2 ≤ vecNorm bVec ^ 2 := by
    have hdecomp_b : bVec = u + (bVec - u) := by ext j; simp
    have hdot : u ⬝ᵥ (bVec - u) = 0 :=
      dotProduct_eq_zero_of_inScaledNullSpace_of_inScaledRowSpace huN hbuR
    rw [hdecomp_b, vecNorm_sq_add_of_dot_zero hdot]
    linarith [sq_nonneg (vecNorm (bVec - u))]
  have hq_sq_le : vecNorm q ^ 2 ≤ (∑ j, (|a j| + |bVec j|)) ^ 2 := by
    have hdot : u ⬝ᵥ w = 0 :=
      dotProduct_eq_zero_of_inScaledNullSpace_of_inScaledRowSpace huN hwR
    have hq_sq : vecNorm q ^ 2 = vecNorm u ^ 2 + vecNorm w ^ 2 := by
      rw [hq_eq, vecNorm_sq_add_of_dot_zero hdot]
    have ha_sum : vecNorm a ≤ ∑ j, |a j| :=
      (vecNorm_abs a).symm.trans_le (vecNorm_le_sum_of_nonneg fun j ↦ abs_nonneg (a j))
    have hb_sum : vecNorm bVec ≤ ∑ j, |bVec j| :=
      (vecNorm_abs bVec).symm.trans_le (vecNorm_le_sum_of_nonneg fun j ↦ abs_nonneg (bVec j))
    have hsum_a_nonneg : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hsum_b_nonneg : 0 ≤ ∑ j, |bVec j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hsq_a : vecNorm a ^ 2 ≤ (∑ j, |a j|) ^ 2 :=
      sq_le_sq' (by linarith [vecNorm_nonneg a]) ha_sum
    have hsq_b : vecNorm bVec ^ 2 ≤ (∑ j, |bVec j|) ^ 2 :=
      sq_le_sq' (by linarith [vecNorm_nonneg bVec]) hb_sum
    have hcross : 0 ≤ 2 * (∑ j, |a j|) * (∑ j, |bVec j|) := by positivity
    have hsum_eq : (∑ j, (|a j| + |bVec j|)) = (∑ j, |a j|) + (∑ j, |bVec j|) :=
      Finset.sum_add_distrib
    rw [hq_sq, hsum_eq]
    nlinarith
  have hq_le_sum : vecNorm q ≤ ∑ j, (|a j| + |bVec j|) :=
    le_of_sq_le_sq hq_sq_le (Finset.sum_nonneg fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
  obtain ⟨hxBox, hsBox⟩ :=
    (norm_pair_le_iff_box hξ.le hxStar.isPrimalFeasible hdStar.isDualSlackFeasible).mp hbox
  have hcs := (optimal_compSlack_eq_zero hxStar hdStar).2.2
  have hx_add_s_le : ∀ j, xStar j + sStar j ≤ ξ := fun j ↦ by
    rcases mul_eq_zero.mp (hcs j) with h0 | h0 <;> linarith [hxBox j, hsBox j]
  let xHat : n → ℝ := fun j ↦ (1 - ν) * xStar j + ν * ξ
  let sHat : n → ℝ := fun j ↦ (1 - ν) * sStar j + ν * ξ
  have hAx_hat : A *ᵥ (x - xHat) = 0 := by
    have hAx_eq : A *ᵥ x = (1 - ν) • b + ν • (A *ᵥ initX ξ) := by
      rw [hxFeas.mulVec_eq, perturbedB_def, rB0_def]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hAxHat_eq : A *ᵥ xHat = (1 - ν) • b + ν • (A *ᵥ initX ξ) := by
      have hxHat_vec : xHat = (1 - ν) • xStar + ν • initX ξ := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, initX_apply, xHat]
      rw [hxHat_vec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hxStar.isPrimalFeasible.mulVec_eq]
    rw [Matrix.mulVec_sub, hAx_eq, hAxHat_eq, sub_self]
  have hs_hat_eq : s - sHat = Aᵀ *ᵥ ((1 - ν) • yStar - y) := by
    have hs_eq := hdFeas.eq_c
    have hc_eq := hdStar.isDualSlackFeasible.eq_c
    rw [perturbedC_def, rC0_def] at hs_eq
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    ext j
    have h1 := congrFun hs_eq j
    have h2 := congrFun hc_eq j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, initS_apply] at h1 h2 ⊢
    dsimp [sHat]
    linear_combination h1 - (1 - ν) * h2
  have hdot_hat : (x - xHat) ⬝ᵥ (s - sHat) = 0 := by
    rw [hs_hat_eq, dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hAx_hat,
      dotProduct_zero]
  have hsum_hat : xHat ⬝ᵥ s + x ⬝ᵥ sHat = x ⬝ᵥ s + xHat ⬝ᵥ sHat := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub] at hdot_hat
    linarith
  have hxHat_ge : ∀ j, ν * (ξ - xStar j) ≤ xHat j := fun j ↦ by
    have : 0 ≤ xStar j := (hxBox j).1
    dsimp [xHat]; linarith
  have hsHat_ge : ∀ j, ν * (ξ - sStar j) ≤ sHat j := fun j ↦ by
    have : 0 ≤ sStar j := (hsBox j).1
    dsimp [sHat]; linarith
  have hxsHat_le : ∀ j, xHat j * sHat j ≤ μ := fun j ↦ by
    have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν1
    have hprod_eq : xHat j * sHat j =
        (1 - ν) ^ 2 * (xStar j * sStar j) + ν * (1 - ν) * ξ * (xStar j + sStar j) +
          ν ^ 2 * ξ ^ 2 := by
      dsimp [xHat, sHat]; ring
    have hterm : ν * (1 - ν) * ξ * (xStar j + sStar j) ≤ ν * (1 - ν) * ξ * ξ :=
      mul_le_mul_of_nonneg_left (hx_add_s_le j) (by positivity)
    rw [hprod_eq, hcs j, mul_zero, zero_add]
    have hsum_le : ν * (1 - ν) * ξ * (xStar j + sStar j) + ν ^ 2 * ξ ^ 2 ≤
        ν * (1 - ν) * ξ * ξ + ν ^ 2 * ξ ^ 2 := add_le_add_left hterm _
    have hμ_eq : ν * (1 - ν) * ξ * ξ + ν ^ 2 * ξ ^ 2 = μ := by rw [hμ]; ring
    exact hsum_le.trans_eq hμ_eq
  have hxHat_dot_sHat : xHat ⬝ᵥ sHat ≤ (Fintype.card n : ℝ) * μ := by
    calc
      xHat ⬝ᵥ sHat = ∑ j : n, xHat j * sHat j := rfl
      _ ≤ ∑ _j : n, μ := Finset.sum_le_sum fun j _ ↦ hxsHat_le j
      _ = (Fintype.card n : ℝ) * μ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hx_dot_s : x ⬝ᵥ s = μ * vecNorm v ^ 2 := by
    rw [vecNorm_sq]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq := hv_sq j
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    rw [← sq (v j)]
    field_simp at hsq ⊢; linarith
  have hab_le : ∀ j, |a j| + |bVec j| ≤ θ * (xHat j * s j + x j * sHat j) / (μ * vmin) := by
    intro j
    have hxj_pos : 0 < x j := hx_pos j
    have hsj_pos : 0 < s j := hs_pos j
    have hvj_pos : 0 < v j := hv_pos j
    have hxj : x j ≠ 0 := hxj_pos.ne'
    have hsj : s j ≠ 0 := hsj_pos.ne'
    have hvj : v j ≠ 0 := hvj_pos.ne'
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    have ha_abs : |a j| = θ * (ν * (ξ - xStar j) * s j) / (μ * v j) := by
      have ha_nonpos : a j ≤ 0 := by
        have hsub : xStar j - ξ ≤ 0 := sub_nonpos.mpr (hxBox j).2
        have hfac : 0 ≤ θ * ν * (v j / x j) := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos hfac hsub
      rw [abs_of_nonpos ha_nonpos]
      dsimp [a]
      calc
        -(θ * ν * (v j / x j) * (xStar j - ξ))
            = θ * (ν * (ξ - xStar j) * v j ^ 2) / (x j * v j) := by
              field_simp; ring
        _ = θ * (ν * (ξ - xStar j) * (x j * s j / μ)) / (x j * v j) := by
              rw [hv_sq j]
        _ = θ * (ν * (ξ - xStar j) * s j) / (μ * v j) := by field_simp
    have hb_abs : |bVec j| = θ * (ν * (ξ - sStar j) * x j) / (μ * v j) := by
      have hb_nonpos : bVec j ≤ 0 := by
        have hsub : sStar j - ξ ≤ 0 := sub_nonpos.mpr (hsBox j).2
        have hfac : 0 ≤ θ * ν * (v j / s j) := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos hfac hsub
      rw [abs_of_nonpos hb_nonpos]
      dsimp [bVec]
      calc
        -(θ * ν * (v j / s j) * (sStar j - ξ))
            = θ * (ν * (ξ - sStar j) * v j ^ 2) / (s j * v j) := by
              field_simp; ring
        _ = θ * (ν * (ξ - sStar j) * (x j * s j / μ)) / (s j * v j) := by
              rw [hv_sq j]
        _ = θ * (ν * (ξ - sStar j) * x j) / (μ * v j) := by field_simp
    have hnum_le : ν * (ξ - xStar j) * s j + ν * (ξ - sStar j) * x j ≤
        xHat j * s j + x j * sHat j := by
      have h1 : ν * (ξ - xStar j) * s j ≤ xHat j * s j :=
        mul_le_mul_of_nonneg_right (hxHat_ge j) hsj_pos.le
      have h2 : ν * (ξ - sStar j) * x j ≤ x j * sHat j := by
        rw [mul_comm (x j) (sHat j)]
        exact mul_le_mul_of_nonneg_right (hsHat_ge j) hxj_pos.le
      exact add_le_add h1 h2
    have hden_le : μ * vmin ≤ μ * v j :=
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j)) hμ_pos.le
    calc
      |a j| + |bVec j|
          = θ * (ν * (ξ - xStar j) * s j + ν * (ξ - sStar j) * x j) / (μ * v j) := by
              rw [ha_abs, hb_abs, ← add_div]; congr 1; ring
      _ ≤ θ * (xHat j * s j + x j * sHat j) / (μ * v j) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le hθ)
            (mul_pos hμ_pos hvj_pos).le
      _ ≤ θ * (xHat j * s j + x j * sHat j) / (μ * vmin) := by
          refine div_le_div_of_nonneg_left ?_ (mul_pos hμ_pos hvmin_pos) hden_le
          have hx_s : 0 ≤ ξ - xStar j := sub_nonneg.mpr (hxBox j).2
          have hs_s : 0 ≤ ξ - sStar j := sub_nonneg.mpr (hsBox j).2
          have h1 : 0 ≤ ν * (ξ - xStar j) * s j + ν * (ξ - sStar j) * x j := by positivity
          exact mul_nonneg hθ (h1.trans hnum_le)
  have hsum_ab : ∑ j, (|a j| + |bVec j|) ≤ θ * (x ⬝ᵥ s + xHat ⬝ᵥ sHat) / (μ * vmin) := by
    calc
      ∑ j, (|a j| + |bVec j|)
          ≤ ∑ j, θ * (xHat j * s j + x j * sHat j) / (μ * vmin) :=
            Finset.sum_le_sum fun j _ ↦ hab_le j
      _ = θ * (xHat ⬝ᵥ s + x ⬝ᵥ sHat) / (μ * vmin) := by
          rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
          rfl
      _ = θ * (x ⬝ᵥ s + xHat ⬝ᵥ sHat) / (μ * vmin) := by rw [hsum_hat]
  have hfinal : θ * (x ⬝ᵥ s + xHat ⬝ᵥ sHat) / (μ * vmin) ≤
      θ * ((Fintype.card n : ℝ) + vecNorm v ^ 2) / vmin := by
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    have hle_num : x ⬝ᵥ s + xHat ⬝ᵥ sHat ≤ μ * ((Fintype.card n : ℝ) + vecNorm v ^ 2) := by
      rw [hx_dot_s]; linarith
    calc
      θ * (x ⬝ᵥ s + xHat ⬝ᵥ sHat) / (μ * vmin)
          ≤ θ * (μ * ((Fintype.card n : ℝ) + vecNorm v ^ 2)) / (μ * vmin) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle_num hθ)
              (mul_pos hμ_pos hvmin_pos).le
      _ = θ * ((Fintype.card n : ℝ) + vecNorm v ^ 2) / vmin := by
          field_simp
  exact hq_le_sum.trans (hsum_ab.trans hfinal)

/-- Deviation bound `‖e - v‖ ≤ 4 δ(v)` whenever `v > (1 / √2) e` coordinatewise. -/
theorem vecNorm_one_sub_le_four_mul_proximity [Fintype n] {v : n → ℝ}
    (hv : ∀ j, 1 / Real.sqrt 2 < v j) :
    vecNorm ((1 : n → ℝ) - v) ≤ 4 * proximity v := by
  have hsq : vecNorm ((1 : n → ℝ) - v) ^ 2 ≤ (4 * proximity v) ^ 2 := by
    have hquad : (4 * proximity v) ^ 2 = 4 * vecNorm (pvVec v) ^ 2 := by
      rw [mul_pow, proximity_sq_eq]; ring
    rw [hquad, vecNorm_sq, vecNorm_sq, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpos_inv : 0 < 1 / Real.sqrt 2 := by positivity
    have hv_pos : 0 < v j := hpos_inv.trans (hv j)
    have hsq_inv : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hv_sq : 1 / 2 < v j ^ 2 := by
      rw [← hsq_inv]
      exact sq_lt_sq.mpr (by rw [abs_of_pos hpos_inv, abs_of_pos hv_pos]; exact hv j)
    have hden_pos : 0 < 2 * v j ^ 2 - 1 := by linarith
    have hcoeff_gt : 1 / 2 < (v j ^ 2 + v j) / (2 * v j ^ 2 - 1) := by
      rw [lt_div_iff₀ hden_pos]; linarith
    have hcoeff_sq : 1 / 4 ≤ ((v j ^ 2 + v j) / (2 * v j ^ 2 - 1)) ^ 2 := by
      have : (1 / 2 : ℝ) ^ 2 ≤ ((v j ^ 2 + v j) / (2 * v j ^ 2 - 1)) ^ 2 :=
        sq_le_sq' (by linarith) hcoeff_gt.le
      linarith
    have hpv_fac : pvVec v j = ((v j ^ 2 + v j) / (2 * v j ^ 2 - 1)) * (1 - v j) := by
      rw [pvVec_apply]; ring
    simp only [Pi.sub_apply, Pi.one_apply]
    rw [hpv_fac]
    have hterm : (1 - v j) * (1 - v j) ≤
        4 * (((v j ^ 2 + v j) / (2 * v j ^ 2 - 1)) ^ 2 * ((1 - v j) * (1 - v j))) := by
      have h4 : 1 ≤ 4 * ((v j ^ 2 + v j) / (2 * v j ^ 2 - 1)) ^ 2 := by linarith
      calc
        (1 - v j) * (1 - v j) = 1 * ((1 - v j) * (1 - v j)) := (one_mul _).symm
        _ ≤ 4 * ((v j ^ 2 + v j) / (2 * v j ^ 2 - 1)) ^ 2 * ((1 - v j) * (1 - v j)) :=
            mul_le_mul_of_nonneg_right h4 (mul_self_nonneg _)
        _ = 4 * (((v j ^ 2 + v j) / (2 * v j ^ 2 - 1)) ^ 2 * ((1 - v j) * (1 - v j))) := by ring
    exact hterm.trans_eq (by ring)
  exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (proximity_nonneg v))

/-- Upper norm bound `‖v‖ ≤ √n + 4 δ(v)` whenever `v > (1 / √2) e` coordinatewise. -/
theorem vecNorm_le_sqrt_card_add_four_mul_proximity [Fintype n] {v : n → ℝ}
    (hv : ∀ j, 1 / Real.sqrt 2 < v j) :
    vecNorm v ≤ Real.sqrt (Fintype.card n) + 4 * proximity v := by
  have hv_eq : v = (1 : n → ℝ) + (-((1 : n → ℝ) - v)) := by ext j; simp
  have htri : vecNorm v ≤ vecNorm (1 : n → ℝ) + vecNorm (-((1 : n → ℝ) - v)) := by
    nth_rw 1 [hv_eq]
    exact vecNorm_add_le (1 : n → ℝ) (-((1 : n → ℝ) - v))
  rw [vecNorm_one_eq_sqrt_card, vecNorm_neg] at htri
  linarith [vecNorm_one_sub_le_four_mul_proximity hv]

/-- Coordinatewise lower bound `1 - 4 δ(v) ≤ v j` whenever `v > (1 / √2) e` coordinatewise. -/
theorem one_sub_four_mul_proximity_le_apply [Fintype n] {v : n → ℝ}
    (hv : ∀ j, 1 / Real.sqrt 2 < v j) (j : n) :
    1 - 4 * proximity v ≤ v j := by
  have hsq : (1 - v j) ^ 2 ≤ (4 * proximity v) ^ 2 := by
    have hcoord : (1 - v j) ^ 2 ≤ vecNorm ((1 : n → ℝ) - v) ^ 2 := by
      rw [vecNorm_sq, dotProduct, sq]
      simp only [Pi.sub_apply, Pi.one_apply]
      exact Finset.single_le_sum (f := fun i ↦ (1 - v i) * (1 - v i))
        (fun i _ ↦ mul_self_nonneg (1 - v i)) (Finset.mem_univ j)
    have hnorm := vecNorm_one_sub_le_four_mul_proximity hv
    have hnorm_sq : vecNorm ((1 : n → ℝ) - v) ^ 2 ≤ (4 * proximity v) ^ 2 :=
      sq_le_sq' (by linarith [vecNorm_nonneg ((1 : n → ℝ) - v), proximity_nonneg v]) hnorm
    exact hcoord.trans hnorm_sq
  have habs := abs_le_of_sq_le_sq' hsq (mul_nonneg (by positivity) (proximity_nonneg v))
  linarith [habs.2]

/-- Lower bound `1 - 4 δ(v) ≤ min_j v_j` on a nonempty index set whenever `v > (1 / √2) e`
coordinatewise. -/
theorem one_sub_four_mul_proximity_le_inf [Fintype n] [Nonempty n] {v : n → ℝ}
    (hv : ∀ j, 1 / Real.sqrt 2 < v j) :
    1 - 4 * proximity v ≤ Finset.univ.inf' Finset.univ_nonempty v :=
  Finset.le_inf' Finset.univ_nonempty v fun j _ ↦ one_sub_four_mul_proximity_le_apply hv j

/-- Combined upper bound `‖q‖ ≤ θ (n + (√n + 4 δ(v))²) / (1 - 4 δ(v))` on the orthogonal meet
point `q = orthoMeetPoint A x v dxS dsS` when `v > (1 / √2) e` and `δ(v) < 1 / 4`. -/
theorem vecNorm_orthoMeetPoint_le [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ}
    {ξ θ ν μ : ℝ} {x : n → ℝ} {y : m → ℝ} {s dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ) (hθ : 0 ≤ θ) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hμ : μ = ν * ξ ^ 2)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ)
    (hxFeas : LinearProgramming.IsStrictPrimalFeasible A (perturbedB A b ξ ν) x)
    (hdFeas : IsStrictDualSlackFeasible A (perturbedC c ξ ν) y s)
    (hstep : IsNewtonStep A x s (rB0 A b ξ) (rC0 c ξ) θ ν μ dx dy ds)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hδ : proximity (scaledV x s μ) < 1 / 4) :
    let v := scaledV x s μ
    let dxS := fun j ↦ v j * dx j / x j
    let dsS := fun j ↦ v j * ds j / s j
    let q := orthoMeetPoint A x v dxS dsS
    vecNorm q ≤
      θ * ((Fintype.card n : ℝ) + (Real.sqrt (Fintype.card n) + 4 * proximity v) ^ 2) /
        (1 - 4 * proximity v) := by
  intro v dxS dsS q
  have hden_pos : 0 < 1 - 4 * proximity v := by linarith
  by_cases hn : Nonempty n
  · have hroos := vecNorm_orthoMeetPoint_le_div_inf hA hξ hθ hν0 hν1 hμ hxStar hdStar hbox
      hxFeas hdFeas hstep
    have hv_norm : vecNorm v ≤ Real.sqrt (Fintype.card n) + 4 * proximity v :=
      vecNorm_le_sqrt_card_add_four_mul_proximity hv
    have hv_sq : vecNorm v ^ 2 ≤ (Real.sqrt (Fintype.card n) + 4 * proximity v) ^ 2 :=
      sq_le_sq' (by linarith [vecNorm_nonneg v, Real.sqrt_nonneg (Fintype.card n),
        proximity_nonneg v]) hv_norm
    have hinf_ge : 1 - 4 * proximity v ≤ Finset.univ.inf' Finset.univ_nonempty v :=
      one_sub_four_mul_proximity_le_inf hv
    have hnum_le : θ * ((Fintype.card n : ℝ) + vecNorm v ^ 2) ≤
        θ * ((Fintype.card n : ℝ) + (Real.sqrt (Fintype.card n) + 4 * proximity v) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hv_sq) hθ
    have hrhs_nonneg :
        0 ≤ θ * ((Fintype.card n : ℝ) + (Real.sqrt (Fintype.card n) + 4 * proximity v) ^ 2) := by
      positivity
    exact hroos.trans (div_le_div₀ hrhs_nonneg hnum_le hden_pos hinf_ge)
  · have hq_zero : vecNorm q = 0 := by
      rw [vecNorm_def, dotProduct, Finset.sum_eq_zero fun j _ ↦ False.elim (hn ⟨j⟩),
        Real.sqrt_zero]
    rw [hq_zero]
    positivity

end RoosAndProximityBounds

end Papers.arxiv_2102_07223
