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

public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# New Search Directions and Proximity Bounds

Formalization of the Darvay-type algebraic equivalent transformation (AET) search directions,
rescaled primal–dual Newton systems, proximity measure identities, strict feasibility of a full
Newton step, and post-step proximity bounds for the infeasible interior-point method of
B. Kheirfam (`arXiv:2102.07223v1`), proved under standard Lean axioms.

## Main declarations

- Darvay-type AET admissibility and quadratic specialization:
  `Papers.arxiv_2102_07223.IsAdmissibleAET`,
  `Papers.arxiv_2102_07223.IsAdmissibleAET.denom_pos`,
  `Papers.arxiv_2102_07223.IsAdmissibleAET.strictMonoOn`,
  `Papers.arxiv_2102_07223.IsAdmissibleAET.apply_eq_sqrt_iff`,
  `Papers.arxiv_2102_07223.isAdmissibleAET_sq`,
  `Papers.arxiv_2102_07223.rpow_one_fourth_half_sq`,
  `Papers.arxiv_2102_07223.sq_eq_sq_sqrt_iff`.
- Primal–dual scaling and centrality direction vectors:
  `Papers.arxiv_2102_07223.scaledV`, `Papers.arxiv_2102_07223.scaledMatrix`,
  `Papers.arxiv_2102_07223.hasFullRowRank_scaledMatrix`, `Papers.arxiv_2102_07223.aetPv`,
  `Papers.arxiv_2102_07223.pvVec`, `Papers.arxiv_2102_07223.aetPv_sq_eq_pvVec`.
- General and quadratic-AET Newton systems and single-step selector:
  `Papers.arxiv_2102_07223.hasDerivAt_aetCentering`,
  `Papers.arxiv_2102_07223.IsGeneralAETNewtonStep`,
  `Papers.arxiv_2102_07223.IsGeneralScaledNewtonStep`,
  `Papers.arxiv_2102_07223.isGeneralAETNewtonStep_iff_isGeneralScaledNewtonStep`,
  `Papers.arxiv_2102_07223.existsUnique_isGeneralAETNewtonStep`,
  `Papers.arxiv_2102_07223.existsUnique_isGeneralScaledNewtonStep`,
  `Papers.arxiv_2102_07223.IsNewtonStep`, `Papers.arxiv_2102_07223.IsScaledNewtonStep`,
  `Papers.arxiv_2102_07223.isNewtonStep_iff_isScaledNewtonStep`,
  `Papers.arxiv_2102_07223.isNewtonStep_iff_backTransformed_isScaledNewtonStep`,
  `Papers.arxiv_2102_07223.existsUnique_isNewtonStep`,
  `Papers.arxiv_2102_07223.existsUnique_isScaledNewtonStep`,
  `Papers.arxiv_2102_07223.newtonStep`, `Papers.arxiv_2102_07223.newtonStep_spec`,
  `Papers.arxiv_2102_07223.newtonStep_eq_of_isNewtonStep`,
  `Papers.arxiv_2102_07223.fullNewtonIterate`.
- Proximity measure, auxiliary scaled quantities, and parallelogram identities:
  `Papers.arxiv_2102_07223.proximity`, `Papers.arxiv_2102_07223.proximity_eq_zero_iff`,
  `Papers.arxiv_2102_07223.qvVec`, `Papers.arxiv_2102_07223.omegaVal`,
  `Papers.arxiv_2102_07223.vecNorm_qvVec_sq_div_four_eq`,
  `Papers.arxiv_2102_07223.proximity_sq_add_qvVec_sq_div_four`.
- Full-Newton step strict feasibility, post-step proximity bounds, and witness:
  `Papers.arxiv_2102_07223.lineSearch_product_div_mu_eq`,
  `Papers.arxiv_2102_07223.sq_add_mul_pvVec_sub_one_eq`,
  `Papers.arxiv_2102_07223.nextIterate_strictFeasible`,
  `Papers.arxiv_2102_07223.nextIterate_primalResidual_eq`,
  `Papers.arxiv_2102_07223.nextIterate_dualResidual_eq`,
  `Papers.arxiv_2102_07223.sqrt_le_nextScaledV`,
  `Papers.arxiv_2102_07223.inv_sqrt_two_lt_nextScaledV`,
  `Papers.arxiv_2102_07223.vecNorm_one_sub_nextScaledV_sq_le`,
  `Papers.arxiv_2102_07223.proximity_next_le_eight`,
  `Papers.arxiv_2102_07223.proximity_next_le`,
  `Papers.arxiv_2102_07223.exists_newtonStep_and_proximity_witness_fin2`.

## Source correspondence

Corresponds to Section 3 (`main.tex`, lines 211–321, excluding the global `while` loop of
Algorithm 1) and Section 4.1 (`main.tex`, lines 324–419) of `arXiv:2102.07223v1`:
- Section 3 (Equations `(9)`–`(11)` and `(19)`, `main.tex:212–221, 263–267`): `IsAdmissibleAET`,
  `IsAdmissibleAET.denom_pos`, `IsAdmissibleAET.strictMonoOn`,
  `IsAdmissibleAET.apply_eq_sqrt_iff`, `isAdmissibleAET_sq`, `rpow_one_fourth_half_sq`,
  `sq_eq_sq_sqrt_iff`.
- Equations `(12)`–`(20)` (`main.tex:239–271`): `scaledV`, `scaledMatrix`,
  `aetPv`, `pvVec`, `aetPv_sq_eq_pvVec`, `hasDerivAt_aetCentering`, `IsGeneralAETNewtonStep`,
  `IsGeneralScaledNewtonStep`, `isGeneralAETNewtonStep_iff_isGeneralScaledNewtonStep`,
  `existsUnique_isGeneralAETNewtonStep`, `existsUnique_isGeneralScaledNewtonStep`, `IsNewtonStep`,
  `IsScaledNewtonStep`, `isNewtonStep_iff_isScaledNewtonStep`,
  `isNewtonStep_iff_backTransformed_isScaledNewtonStep`, `existsUnique_isNewtonStep`,
  `existsUnique_isScaledNewtonStep`, `newtonStep`, `fullNewtonIterate`.
- Equations `(21)`–`(23)` (`main.tex:272–289`): `proximity`, `qvVec`,
  `omegaVal`, `dxScaled_eq_half_add`, `dsScaled_eq_half_sub`, `dxScaled_mul_dsScaled_eq`,
  `vecNorm_qvVec_sq_div_four_eq`, `proximity_sq_add_qvVec_sq_div_four`.
- Section 4.1, Equations `(24)`–`(25)` and Lemma 2 (`main.tex:332–371`):
  `lineSearch_product_div_mu_eq`, `lineSearch_product_div_mu_ge`,
  `sq_add_mul_pvVec_sub_one_eq`, `sq_add_mul_pvVec_sub_one_nonneg`,
  `nextIterate_strictFeasible`, `nextIterate_primalResidual_eq`, `nextIterate_dualResidual_eq`.
- Section 4.1, Equations `(26)`–`(27)`, Lemma 3 (`main.tex:373–419`), and `Fin 2` witness:
  `pvVec_aux_comb_eq`, `nine_mul_sq_sub_four_pos`,
  `sqrt_le_nextScaledV`, `inv_sqrt_two_lt_nextScaledV`, `div_two_mul_sq_sub_one_antitone`,
  `vecNorm_one_sub_nextScaledV_sq_le`, `proximity_next_le_eight`, `proximity_next_le`,
  `exists_newtonStep_and_proximity_witness_fin2`.

## Formalization Notes

None.
-/

public section

open scoped Matrix
open Optimization.InteriorPoint (vecNorm vecNorm_def vecNorm_zero vecNorm_nonneg vecNorm_sq
  vecNorm_smul vecNorm_neg vecNorm_add_le vecNorm_eq_zero_iff IsUnreducedNewtonStep
  isUnreducedNewtonStep_iff existsUnique_isUnreducedNewtonStep)

namespace Papers.arxiv_2102_07223

/-! ### 1. Darvay-Type AET Function and Quadratic Specialization -/

section AET

/-- Admissibility condition for a Darvay-type algebraic equivalent transformation (AET) function
`ψ` with threshold `k ∈ [0, 1)`: `ψ` is continuously differentiable on `(k², ∞)` and satisfies
`2 * t * ψ'(t²) - ψ'(t) > 0` for all `t > k²`. -/
@[expose] def IsAdmissibleAET (ψ : ℝ → ℝ) (k : ℝ) : Prop :=
  0 ≤ k ∧ k < 1 ∧ ContDiffOn ℝ 1 ψ (Set.Ioi (k ^ 2)) ∧
    ∀ t, k ^ 2 < t → 0 < 2 * t * deriv ψ (t ^ 2) - deriv ψ t

/-- Definitional unfolding of `IsAdmissibleAET`. -/
theorem isAdmissibleAET_def (ψ : ℝ → ℝ) (k : ℝ) :
    IsAdmissibleAET ψ k = (0 ≤ k ∧ k < 1 ∧ ContDiffOn ℝ 1 ψ (Set.Ioi (k ^ 2)) ∧
      ∀ t, k ^ 2 < t → 0 < 2 * t * deriv ψ (t ^ 2) - deriv ψ t) := rfl

/-- Characterization of `IsAdmissibleAET`. -/
@[simp, grind =] theorem isAdmissibleAET_iff {ψ : ℝ → ℝ} {k : ℝ} :
    IsAdmissibleAET ψ k ↔ 0 ≤ k ∧ k < 1 ∧ ContDiffOn ℝ 1 ψ (Set.Ioi (k ^ 2)) ∧
      ∀ t, k ^ 2 < t → 0 < 2 * t * deriv ψ (t ^ 2) - deriv ψ t := Iff.rfl

private theorem deriv_sq_eq (t : ℝ) : deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t := by simp

/-- The square of `(1 / 2) ^ (1 / 4)` equals `1 / √2`. -/
theorem rpow_one_fourth_half_sq : ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 1 / Real.sqrt 2 := by
  have h1 : (((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = 1 / 2 := by
    have hexp : (((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 =
        ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by ring
    rw [hexp, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  exact (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp (h1.trans h2.symm)

private theorem gt_inv_sqrt_two_imp {t : ℝ} (ht : 1 / Real.sqrt 2 < t) :
    0 < t ∧ 1 / 2 < t ^ 2 ∧ 0 < 2 * t ^ 2 - 1 := by
  have hpos_inv : 0 < 1 / Real.sqrt 2 := by positivity
  have ht_pos : 0 < t := hpos_inv.trans ht
  have hsq_inv : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hsq_lt : 1 / 2 < t ^ 2 := by
    rw [← hsq_inv]
    exact sq_lt_sq.mpr (by rw [abs_of_pos hpos_inv, abs_of_pos ht_pos]; exact ht)
  exact ⟨ht_pos, hsq_lt, by linarith⟩

/-- The quadratic function `ψ(t) = t²` is an admissible Darvay AET function with threshold
`k = (1 / 2) ^ (1 / 4)` (so `k² = 1 / √2`). -/
theorem isAdmissibleAET_sq :
    IsAdmissibleAET (fun t : ℝ ↦ t ^ 2) ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) := by
  rw [isAdmissibleAET_iff]
  refine ⟨Real.rpow_nonneg (by positivity) _,
    Real.rpow_lt_one (by positivity) (by norm_num) (by positivity),
    (contDiff_id.pow 2).contDiffOn, fun t ht ↦ ?_⟩
  rw [rpow_one_fourth_half_sq] at ht
  obtain ⟨ht_pos, _, h2t⟩ := gt_inv_sqrt_two_imp ht
  rw [deriv_sq_eq, deriv_sq_eq]
  have hfactor : 2 * t * (2 * t ^ 2) - 2 * t = 2 * t * (2 * t ^ 2 - 1) := by ring
  rw [hfactor]; positivity

/-- For `u > 0`, the quadratic AET centering equation `u² = (√u)²` holds if and only if `u = 1`. -/
theorem sq_eq_sq_sqrt_iff {u : ℝ} (hu : 0 < u) : u ^ 2 = Real.sqrt u ^ 2 ↔ u = 1 := by
  rw [Real.sq_sqrt hu.le]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩
  rcases mul_eq_zero.mp (by linarith : u * (u - 1) = 0) with hu0 | hu1
  · exact absurd hu0 hu.ne'
  · linarith

/-- For an admissible AET function `ψ` with threshold `k`, the denominator
`2 t ψ'(t²) - ψ'(t)` is strictly positive for every `t > k²`. -/
theorem IsAdmissibleAET.denom_pos {ψ : ℝ → ℝ} {k t : ℝ} (hψ : IsAdmissibleAET ψ k)
    (ht : k ^ 2 < t) : 0 < 2 * t * deriv ψ (t ^ 2) - deriv ψ t :=
  hψ.2.2.2 t ht

/-- For an admissible AET function `ψ` with threshold `k ∈ [0, 1)`, the map
`t ↦ ψ(t²) - ψ(t)` is strictly increasing on `(k, ∞)`. -/
theorem IsAdmissibleAET.strictMonoOn {ψ : ℝ → ℝ} {k : ℝ} (hψ : IsAdmissibleAET ψ k) :
    StrictMonoOn (fun t : ℝ ↦ ψ (t ^ 2) - ψ t) (Set.Ioi k) := by
  have ⟨hk0, hk1, hcd, _⟩ := hψ
  have hdiff : DifferentiableOn ℝ ψ (Set.Ioi (k ^ 2)) := hcd.differentiableOn one_ne_zero
  have hderiv : ∀ t ∈ Set.Ioi k,
      HasDerivAt (fun s : ℝ ↦ ψ (s ^ 2) - ψ s) (2 * t * deriv ψ (t ^ 2) - deriv ψ t) t := by
    intro t ht
    have hkt : k < t := ht
    have hk2_lt_t : k ^ 2 < t := lt_of_le_of_lt (by nlinarith) hkt
    have hk2_lt_t2 : k ^ 2 < t ^ 2 := by nlinarith
    have hd1 : DifferentiableAt ℝ ψ t := hdiff.differentiableAt (isOpen_Ioi.mem_nhds hk2_lt_t)
    have hd2 : DifferentiableAt ℝ ψ (t ^ 2) :=
      hdiff.differentiableAt (isOpen_Ioi.mem_nhds hk2_lt_t2)
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hsub := (hd2.hasDerivAt.comp_of_eq t hpow rfl).sub hd1.hasDerivAt
    rwa [mul_comm (deriv ψ (t ^ 2)) (2 * t)] at hsub
  refine strictMonoOn_of_deriv_pos (convex_Ioi k)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [(hderiv t ht).deriv]
  exact hψ.denom_pos (lt_of_le_of_lt (by nlinarith) (ht : k < t))

/-- For an admissible AET function `ψ` with threshold `k ∈ [0, 1)` and any `u` with
`k < √u`, the AET centering equation `ψ(u) = ψ(√u)` holds if and only if `u = 1`. -/
theorem IsAdmissibleAET.apply_eq_sqrt_iff {ψ : ℝ → ℝ} {k u : ℝ} (hψ : IsAdmissibleAET ψ k)
    (hu : k < Real.sqrt u) : ψ u = ψ (Real.sqrt u) ↔ u = 1 := by
  have ⟨hk0, hk1, _, _⟩ := hψ
  have hu_pos : 0 < u := Real.sqrt_pos.mp (hk0.trans_lt hu)
  have h1 : ψ (1 ^ 2) - ψ 1 = 0 := by rw [one_pow, sub_self]
  conv_lhs => lhs; rw [← Real.sq_sqrt hu_pos.le]
  rw [← sub_eq_zero, ← h1, hψ.strictMonoOn.eq_iff_eq hu hk1]
  exact ⟨fun h ↦ by rw [← Real.sq_sqrt hu_pos.le, h, one_pow],
    fun h ↦ by subst h; exact Real.sqrt_one⟩

end AET

/-! ### 2. Scaled Vector `v`, Scaled Matrix `Ā`, and Centrality Direction `p_v` -/

section ScalingAndDirections

variable {m n : Type*}

/-- Scaled primal–dual vector `v_j = √(x_j s_j / μ)` associated with `(x, s)` and barrier `μ`. -/
@[expose]
noncomputable def scaledV (x s : n → ℝ) (μ : ℝ) : n → ℝ := fun j ↦ Real.sqrt (x j * s j / μ)

/-- Definitional unfolding of `scaledV`. -/
theorem scaledV_def (x s : n → ℝ) (μ : ℝ) :
    scaledV x s μ = fun j ↦ Real.sqrt (x j * s j / μ) := rfl

/-- Coordinate evaluation of `scaledV`. -/
@[simp, grind =] theorem scaledV_apply (x s : n → ℝ) (μ : ℝ) (j : n) :
    scaledV x s μ j = Real.sqrt (x j * s j / μ) := rfl

/-- Every coordinate of `scaledV x s μ` is nonnegative. -/
theorem scaledV_nonneg (x s : n → ℝ) (μ : ℝ) (j : n) : 0 ≤ scaledV x s μ j := Real.sqrt_nonneg _

/-- Strict positivity of `scaledV x s μ j` when `x j > 0`, `s j > 0`, and `μ > 0`. -/
theorem scaledV_pos {x s : n → ℝ} {μ : ℝ} {j : n} (hx : 0 < x j) (hs : 0 < s j) (hμ : 0 < μ) :
    0 < scaledV x s μ j := Real.sqrt_pos.mpr (div_pos (mul_pos hx hs) hμ)

/-- Square of `scaledV x s μ j` when `x j ≥ 0`, `s j ≥ 0`, and `μ ≥ 0`. -/
theorem scaledV_sq {x s : n → ℝ} {μ : ℝ} {j : n} (hx : 0 ≤ x j) (hs : 0 ≤ s j) (hμ : 0 ≤ μ) :
    scaledV x s μ j ^ 2 = x j * s j / μ := Real.sq_sqrt (div_nonneg (mul_nonneg hx hs) hμ)

/-- Scaled constraint matrix `Ā = A * diag(x / v)` in the rescaled primal–dual space. -/
@[expose]
noncomputable def scaledMatrix [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (x v : n → ℝ) :
    Matrix m n ℝ := A * Matrix.diagonal (fun j ↦ x j / v j)

/-- Definitional unfolding of `scaledMatrix`. -/
theorem scaledMatrix_def [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (x v : n → ℝ) :
    scaledMatrix A x v = A * Matrix.diagonal (fun j ↦ x j / v j) := rfl

/-- Matrix-vector product of `scaledMatrix A x v` with a vector `u`. -/
theorem scaledMatrix_mulVec [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (x v u : n → ℝ) :
    scaledMatrix A x v *ᵥ u = A *ᵥ (fun j ↦ (x j / v j) * u j) := by
  rw [scaledMatrix_def, ← Matrix.mulVec_mulVec]; congr 1; ext j; exact Matrix.mulVec_diagonal _ _ _

/-- Matrix-vector product of `(scaledMatrix A x v)ᵀ` with a dual vector `w`. -/
theorem transpose_scaledMatrix_mulVec [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x v : n → ℝ) (w : m → ℝ) :
    (scaledMatrix A x v)ᵀ *ᵥ w = fun j ↦ (x j / v j) * (Aᵀ *ᵥ w) j := by
  rw [scaledMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
  ext j; exact Matrix.mulVec_diagonal _ _ _

/-- `scaledMatrix A x v` preserves full row rank whenever `A` has full row rank and `x`, `v` are
coordinatewise strictly positive. -/
theorem hasFullRowRank_scaledMatrix [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {x v : n → ℝ}
    (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j) (hv : ∀ j, 0 < v j) :
    (scaledMatrix A x v).HasFullRowRank := by
  rw [scaledMatrix_def]
  refine hA.mul_right_of_isUnit ?_
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  exact fun j ↦ isUnit_iff_ne_zero.mpr (div_ne_zero (hx j).ne' (hv j).ne')

/-- Rescaled centrality direction `p_v(j) = (2 ψ(v_j) - 2 ψ(v_j²)) / (2 v_j ψ'(v_j²) - ψ'(v_j))`
for a general Darvay AET function `ψ`. -/
@[expose] noncomputable def aetPv (ψ : ℝ → ℝ) (v : n → ℝ) : n → ℝ :=
  fun j ↦ (2 * ψ (v j) - 2 * ψ (v j ^ 2)) / (2 * v j * deriv ψ (v j ^ 2) - deriv ψ (v j))

/-- Definitional unfolding of `aetPv`. -/
theorem aetPv_def (ψ : ℝ → ℝ) (v : n → ℝ) :
    aetPv ψ v = fun j ↦ (2 * ψ (v j) - 2 * ψ (v j ^ 2)) /
      (2 * v j * deriv ψ (v j ^ 2) - deriv ψ (v j)) := rfl

/-- Coordinate evaluation of `aetPv`. -/
@[simp, grind =] theorem aetPv_apply (ψ : ℝ → ℝ) (v : n → ℝ) (j : n) :
    aetPv ψ v j =
      (2 * ψ (v j) - 2 * ψ (v j ^ 2)) / (2 * v j * deriv ψ (v j ^ 2) - deriv ψ (v j)) := rfl

/-- Rescaled centrality direction `p_v(j) = (v_j - v_j³) / (2 v_j² - 1)` for `ψ(t) = t²`. -/
@[expose]
noncomputable def pvVec (v : n → ℝ) : n → ℝ := fun j ↦ (v j - v j ^ 3) / (2 * v j ^ 2 - 1)

/-- Definitional unfolding of `pvVec`. -/
theorem pvVec_def (v : n → ℝ) : pvVec v = fun j ↦ (v j - v j ^ 3) / (2 * v j ^ 2 - 1) := rfl

/-- Coordinate evaluation of `pvVec`. -/
@[simp, grind =] theorem pvVec_apply (v : n → ℝ) (j : n) :
    pvVec v j = (v j - v j ^ 3) / (2 * v j ^ 2 - 1) := rfl

/-- At the all-ones vector `1`, the centrality direction `pvVec 1` vanishes. -/
@[simp, grind =] theorem pvVec_one : pvVec (1 : n → ℝ) = 0 := by ext j; simp [pvVec_apply]

/-- For a coordinatewise strictly positive scaled vector `v`, specializing `aetPv` to `ψ(t) = t²`
yields `pvVec v`. -/
theorem aetPv_sq_eq_pvVec {v : n → ℝ} (hv : ∀ j, 0 < v j) :
    aetPv (fun t : ℝ ↦ t ^ 2) v = pvVec v := by
  ext j
  rw [aetPv_apply, pvVec_apply, deriv_sq_eq, deriv_sq_eq]
  have hvj : 2 * v j ≠ 0 := mul_ne_zero two_ne_zero (hv j).ne'
  have hnum : 2 * v j ^ 2 - 2 * (v j ^ 2) ^ 2 = (2 * v j) * (v j - v j ^ 3) := by ring
  have hden : 2 * v j * (2 * v j ^ 2) - 2 * v j = (2 * v j) * (2 * v j ^ 2 - 1) := by ring
  rw [hnum, hden]; exact mul_div_mul_left _ _ hvj

end ScalingAndDirections

/-! ### 3. Unreduced and Scaled Newton Systems -/

section NewtonSystems

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Unreduced primal–dual Newton system for a general Darvay AET function `ψ`. -/
@[expose]
def IsGeneralAETNewtonStep (ψ : ℝ → ℝ) (A : Matrix m n ℝ) (x s : n → ℝ) (rB0 : m → ℝ)
    (rC0 : n → ℝ) (θ ν μ : ℝ) (dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) : Prop :=
  A *ᵥ dx = (θ * ν) • rB0 ∧ Aᵀ *ᵥ dy + ds = (θ * ν) • rC0 ∧
    ∀ j, (s j * dx j + x j * ds j) / μ =
      (-ψ (x j * s j / μ) + ψ (Real.sqrt (x j * s j / μ))) /
        (deriv ψ (x j * s j / μ) -
          1 / (2 * Real.sqrt (x j * s j / μ)) * deriv ψ (Real.sqrt (x j * s j / μ)))

/-- Definitional unfolding of `IsGeneralAETNewtonStep`. -/
theorem isGeneralAETNewtonStep_def (ψ : ℝ → ℝ) (A : Matrix m n ℝ) (x s : n → ℝ) (rB0 : m → ℝ)
    (rC0 : n → ℝ) (θ ν μ : ℝ) (dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) :
    IsGeneralAETNewtonStep ψ A x s rB0 rC0 θ ν μ dx dy ds =
      (A *ᵥ dx = (θ * ν) • rB0 ∧ Aᵀ *ᵥ dy + ds = (θ * ν) • rC0 ∧
        ∀ j, (s j * dx j + x j * ds j) / μ =
          (-ψ (x j * s j / μ) + ψ (Real.sqrt (x j * s j / μ))) /
            (deriv ψ (x j * s j / μ) -
              1 / (2 * Real.sqrt (x j * s j / μ)) * deriv ψ (Real.sqrt (x j * s j / μ)))) := rfl

/-- Characterization of `IsGeneralAETNewtonStep`. -/
@[simp, grind =] theorem isGeneralAETNewtonStep_iff {ψ : ℝ → ℝ} {A : Matrix m n ℝ} {x s : n → ℝ}
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    IsGeneralAETNewtonStep ψ A x s rB0 rC0 θ ν μ dx dy ds ↔
      A *ᵥ dx = (θ * ν) • rB0 ∧ Aᵀ *ᵥ dy + ds = (θ * ν) • rC0 ∧
        ∀ j, (s j * dx j + x j * ds j) / μ =
          (-ψ (x j * s j / μ) + ψ (Real.sqrt (x j * s j / μ))) /
            (deriv ψ (x j * s j / μ) -
              1 / (2 * Real.sqrt (x j * s j / μ)) * deriv ψ (Real.sqrt (x j * s j / μ))) := Iff.rfl

/-- Primal feasibility block equation of `IsGeneralAETNewtonStep`. -/
theorem IsGeneralAETNewtonStep.primal_eq {ψ : ℝ → ℝ} {A : Matrix m n ℝ} {x s : n → ℝ}
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsGeneralAETNewtonStep ψ A x s rB0 rC0 θ ν μ dx dy ds) : A *ᵥ dx = (θ * ν) • rB0 := h.1

/-- Dual feasibility block equation of `IsGeneralAETNewtonStep`. -/
theorem IsGeneralAETNewtonStep.dual_eq {ψ : ℝ → ℝ} {A : Matrix m n ℝ} {x s : n → ℝ}
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsGeneralAETNewtonStep ψ A x s rB0 rC0 θ ν μ dx dy ds) :
    Aᵀ *ᵥ dy + ds = (θ * ν) • rC0 := h.2.1

/-- Complementarity block equation of `IsGeneralAETNewtonStep`. -/
theorem IsGeneralAETNewtonStep.comp_eq {ψ : ℝ → ℝ} {A : Matrix m n ℝ} {x s : n → ℝ}
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsGeneralAETNewtonStep ψ A x s rB0 rC0 θ ν μ dx dy ds) (j : n) :
    (s j * dx j + x j * ds j) / μ =
      (-ψ (x j * s j / μ) + ψ (Real.sqrt (x j * s j / μ))) /
        (deriv ψ (x j * s j / μ) -
          1 / (2 * Real.sqrt (x j * s j / μ)) * deriv ψ (Real.sqrt (x j * s j / μ))) := h.2.2 j

/-- Scaled primal–dual Newton system for a general Darvay AET function `ψ`. -/
@[expose]
def IsGeneralScaledNewtonStep [DecidableEq n] (ψ : ℝ → ℝ) (A : Matrix m n ℝ) (x s : n → ℝ)
    (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν μ : ℝ) (dxScaled : n → ℝ) (dy : m → ℝ)
    (dsScaled : n → ℝ) : Prop :=
  scaledMatrix A x (scaledV x s μ) *ᵥ dxScaled = (θ * ν) • rB0 ∧
    (scaledMatrix A x (scaledV x s μ))ᵀ *ᵥ ((1 / μ) • dy) + dsScaled =
      (fun j ↦ θ * ν * scaledV x s μ j * (s j)⁻¹ * rC0 j) ∧
    dxScaled + dsScaled = aetPv ψ (scaledV x s μ)

/-- Definitional unfolding of `IsGeneralScaledNewtonStep`. -/
theorem isGeneralScaledNewtonStep_def [DecidableEq n] (ψ : ℝ → ℝ) (A : Matrix m n ℝ) (x s : n → ℝ)
    (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν μ : ℝ) (dxScaled : n → ℝ) (dy : m → ℝ)
    (dsScaled : n → ℝ) :
    IsGeneralScaledNewtonStep ψ A x s rB0 rC0 θ ν μ dxScaled dy dsScaled =
      (scaledMatrix A x (scaledV x s μ) *ᵥ dxScaled = (θ * ν) • rB0 ∧
        (scaledMatrix A x (scaledV x s μ))ᵀ *ᵥ ((1 / μ) • dy) + dsScaled =
          (fun j ↦ θ * ν * scaledV x s μ j * (s j)⁻¹ * rC0 j) ∧
        dxScaled + dsScaled = aetPv ψ (scaledV x s μ)) := rfl

/-- Characterization of `IsGeneralScaledNewtonStep`. -/
@[simp, grind =] theorem isGeneralScaledNewtonStep_iff [DecidableEq n] {ψ : ℝ → ℝ}
    {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ}
    {dxScaled : n → ℝ} {dy : m → ℝ} {dsScaled : n → ℝ} :
    IsGeneralScaledNewtonStep ψ A x s rB0 rC0 θ ν μ dxScaled dy dsScaled ↔
      scaledMatrix A x (scaledV x s μ) *ᵥ dxScaled = (θ * ν) • rB0 ∧
        (scaledMatrix A x (scaledV x s μ))ᵀ *ᵥ ((1 / μ) • dy) + dsScaled =
          (fun j ↦ θ * ν * scaledV x s μ j * (s j)⁻¹ * rC0 j) ∧
        dxScaled + dsScaled = aetPv ψ (scaledV x s μ) := Iff.rfl

/-- Primal block equation of `IsGeneralScaledNewtonStep`. -/
theorem IsGeneralScaledNewtonStep.primal_eq [DecidableEq n] {ψ : ℝ → ℝ} {A : Matrix m n ℝ}
    {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ}
    {dxScaled : n → ℝ} {dy : m → ℝ} {dsScaled : n → ℝ}
    (h : IsGeneralScaledNewtonStep ψ A x s rB0 rC0 θ ν μ dxScaled dy dsScaled) :
    scaledMatrix A x (scaledV x s μ) *ᵥ dxScaled = (θ * ν) • rB0 := h.1

/-- Dual block equation of `IsGeneralScaledNewtonStep`. -/
theorem IsGeneralScaledNewtonStep.dual_eq [DecidableEq n] {ψ : ℝ → ℝ} {A : Matrix m n ℝ}
    {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ}
    {dxScaled : n → ℝ} {dy : m → ℝ} {dsScaled : n → ℝ}
    (h : IsGeneralScaledNewtonStep ψ A x s rB0 rC0 θ ν μ dxScaled dy dsScaled) :
    (scaledMatrix A x (scaledV x s μ))ᵀ *ᵥ ((1 / μ) • dy) + dsScaled =
      (fun j ↦ θ * ν * scaledV x s μ j * (s j)⁻¹ * rC0 j) := h.2.1

/-- Sum block equation `d_x + d_s = p_v` of `IsGeneralScaledNewtonStep`. -/
theorem IsGeneralScaledNewtonStep.sum_eq [DecidableEq n] {ψ : ℝ → ℝ} {A : Matrix m n ℝ}
    {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ}
    {dxScaled : n → ℝ} {dy : m → ℝ} {dsScaled : n → ℝ}
    (h : IsGeneralScaledNewtonStep ψ A x s rB0 rC0 θ ν μ dxScaled dy dsScaled) :
    dxScaled + dsScaled = aetPv ψ (scaledV x s μ) := h.2.2

omit [Fintype m] in
private theorem scaledMatrix_mulVec_scaledDx [DecidableEq n] (A : Matrix m n ℝ) {x s : n → ℝ}
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) {μ : ℝ} (hμ : 0 < μ) (dx : n → ℝ) :
    scaledMatrix A x (scaledV x s μ) *ᵥ (fun j ↦ scaledV x s μ j * dx j / x j) = A *ᵥ dx := by
  rw [scaledMatrix_mulVec]; congr 1; ext j
  have hxj : x j ≠ 0 := (hx j).ne'
  have hvj : scaledV x s μ j ≠ 0 := (scaledV_pos (hx j) (hs j) hμ).ne'
  field_simp

private theorem scaledDual_eq_iff [DecidableEq n] {A : Matrix m n ℝ} {x s : n → ℝ}
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) {μ : ℝ} (hμ : 0 < μ)
    {rC0 : n → ℝ} {θ ν : ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    Aᵀ *ᵥ dy + ds = (θ * ν) • rC0 ↔
      (scaledMatrix A x (scaledV x s μ))ᵀ *ᵥ ((1 / μ) • dy) +
          (fun j ↦ scaledV x s μ j * ds j / s j) =
        (fun j ↦ θ * ν * scaledV x s μ j * (s j)⁻¹ * rC0 j) := by
  simp only [funext_iff, Matrix.mulVec_smul, transpose_scaledMatrix_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun j ↦ ?_
  set v := scaledV x s μ j
  have hvj : v ≠ 0 := (scaledV_pos (hx j) (hs j) hμ).ne'
  have hsj : s j ≠ 0 := (hs j).ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hv_sq : v ^ 2 = x j * s j / μ := scaledV_sq (hx j).le (hs j).le hμ.le
  have hx_eq : x j = μ * v ^ 2 / s j := by field_simp at hv_sq ⊢; linarith
  have hscale : 1 / μ * (x j / v * (Aᵀ *ᵥ dy) j) + v * ds j / s j =
      (v / s j) * ((Aᵀ *ᵥ dy) j + ds j) := by rw [hx_eq]; field_simp
  have hrhs : θ * ν * v * (s j)⁻¹ * rC0 j = (v / s j) * (θ * ν * rC0 j) := by field_simp
  rw [hscale, hrhs]
  exact (mul_right_inj' (div_ne_zero hvj hsj)).symm

omit [Fintype m] [Fintype n] in
private theorem comp_div_mu_eq_scaled_sum {x s : n → ℝ} {μ : ℝ} {dx ds : n → ℝ} {j : n}
    (hx : 0 < x j) (hs : 0 < s j) (hμ : 0 < μ) :
    (s j * dx j + x j * ds j) / μ =
      scaledV x s μ j * (scaledV x s μ j * dx j / x j + scaledV x s μ j * ds j / s j) := by
  set v := scaledV x s μ j
  have hxj : x j ≠ 0 := hx.ne'
  have hsj : s j ≠ 0 := hs.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hv_sq : v ^ 2 = x j * s j / μ := scaledV_sq hx.le hs.le hμ.le
  have hxs : x j * s j = μ * v ^ 2 := by field_simp at hv_sq ⊢; linarith
  field_simp; linear_combination (s j * dx j + x j * ds j) * hxs

omit [Fintype m] [Fintype n] in
private theorem general_aet_rhs_eq_mul_aetPv (ψ : ℝ → ℝ) {x s : n → ℝ} {μ : ℝ} {j : n}
    (hx : 0 < x j) (hs : 0 < s j) (hμ : 0 < μ) :
    (-ψ (x j * s j / μ) + ψ (Real.sqrt (x j * s j / μ))) /
        (deriv ψ (x j * s j / μ) -
          1 / (2 * Real.sqrt (x j * s j / μ)) * deriv ψ (Real.sqrt (x j * s j / μ))) =
      scaledV x s μ j * aetPv ψ (scaledV x s μ) j := by
  have hv_def : Real.sqrt (x j * s j / μ) = scaledV x s μ j := rfl
  have hv_sq : x j * s j / μ = scaledV x s μ j ^ 2 := (scaledV_sq hx.le hs.le hμ.le).symm
  rw [hv_def, hv_sq, aetPv_apply]
  set v := scaledV x s μ j
  have hvj : v ≠ 0 := (scaledV_pos hx hs hμ).ne'
  set d1 := deriv ψ (v ^ 2) - 1 / (2 * v) * deriv ψ v
  have hd2_eq : 2 * v * deriv ψ (v ^ 2) - deriv ψ v = (2 * v) * d1 := by dsimp only [d1]; field_simp
  rw [hd2_eq]
  by_cases hd1 : d1 = 0
  · simp [hd1]
  · have h2v : 2 * v ≠ 0 := mul_ne_zero two_ne_zero hvj
    field_simp; ring

/-- Equivalence between the unreduced general Darvay AET Newton system and the scaled general
Darvay AET Newton system under the rescaling `d_x = v Δx / x`, `d_s = v Δs / s`. -/
theorem isGeneralAETNewtonStep_iff_isGeneralScaledNewtonStep [DecidableEq n] {ψ : ℝ → ℝ}
    {A : Matrix m n ℝ} {x s : n → ℝ} (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) {μ : ℝ} (hμ : 0 < μ)
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    IsGeneralAETNewtonStep ψ A x s rB0 rC0 θ ν μ dx dy ds ↔
      IsGeneralScaledNewtonStep ψ A x s rB0 rC0 θ ν μ
        (fun j ↦ scaledV x s μ j * dx j / x j) dy (fun j ↦ scaledV x s μ j * ds j / s j) := by
  rw [isGeneralAETNewtonStep_iff, isGeneralScaledNewtonStep_iff,
    scaledMatrix_mulVec_scaledDx A hx hs hμ dx, ← scaledDual_eq_iff hx hs hμ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  rw [Pi.add_apply, comp_div_mu_eq_scaled_sum (hx j) (hs j) hμ,
    general_aet_rhs_eq_mul_aetPv ψ (hx j) (hs j) hμ]
  exact mul_right_inj' (scaledV_pos (hx j) (hs j) hμ).ne'

/-- Unreduced primal–dual Newton system specialized to `ψ(t) = t²`. -/
@[expose] def IsNewtonStep (A : Matrix m n ℝ) (x s : n → ℝ) (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν μ : ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) : Prop :=
  A *ᵥ dx = (θ * ν) • rB0 ∧ Aᵀ *ᵥ dy + ds = (θ * ν) • rC0 ∧
    ∀ j, (s j * dx j + x j * ds j) / μ = scaledV x s μ j * pvVec (scaledV x s μ) j

/-- Definitional unfolding of `IsNewtonStep`. -/
theorem isNewtonStep_def (A : Matrix m n ℝ) (x s : n → ℝ) (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν μ : ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) :
    IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds =
      (A *ᵥ dx = (θ * ν) • rB0 ∧ Aᵀ *ᵥ dy + ds = (θ * ν) • rC0 ∧
        ∀ j, (s j * dx j + x j * ds j) / μ = scaledV x s μ j * pvVec (scaledV x s μ) j) := rfl

/-- Characterization of `IsNewtonStep`. -/
@[simp, grind =] theorem isNewtonStep_iff {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ}
    {rC0 : n → ℝ} {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds ↔
      A *ᵥ dx = (θ * ν) • rB0 ∧ Aᵀ *ᵥ dy + ds = (θ * ν) • rC0 ∧
        ∀ j, (s j * dx j + x j * ds j) / μ = scaledV x s μ j * pvVec (scaledV x s μ) j := Iff.rfl

/-- Primal block equation of `IsNewtonStep`. -/
theorem IsNewtonStep.primal_eq {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds) : A *ᵥ dx = (θ * ν) • rB0 := h.1

/-- Dual block equation of `IsNewtonStep`. -/
theorem IsNewtonStep.dual_eq {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds) : Aᵀ *ᵥ dy + ds = (θ * ν) • rC0 := h.2.1

/-- Complementarity block equation of `IsNewtonStep`. -/
theorem IsNewtonStep.comp_eq {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds) (j : n) :
    (s j * dx j + x j * ds j) / μ = scaledV x s μ j * pvVec (scaledV x s μ) j := h.2.2 j

/-- Scaled primal–dual Newton system specialized to `ψ(t) = t²`. -/
@[expose]
def IsScaledNewtonStep [DecidableEq n] (A : Matrix m n ℝ) (x s : n → ℝ) (rB0 : m → ℝ)
    (rC0 : n → ℝ) (θ ν μ : ℝ) (dxScaled : n → ℝ) (dy : m → ℝ) (dsScaled : n → ℝ) : Prop :=
  scaledMatrix A x (scaledV x s μ) *ᵥ dxScaled = (θ * ν) • rB0 ∧
    (scaledMatrix A x (scaledV x s μ))ᵀ *ᵥ ((1 / μ) • dy) + dsScaled =
      (fun j ↦ θ * ν * scaledV x s μ j * (s j)⁻¹ * rC0 j) ∧
    dxScaled + dsScaled = pvVec (scaledV x s μ)

/-- Definitional unfolding of `IsScaledNewtonStep`. -/
theorem isScaledNewtonStep_def [DecidableEq n] (A : Matrix m n ℝ) (x s : n → ℝ) (rB0 : m → ℝ)
    (rC0 : n → ℝ) (θ ν μ : ℝ) (dxScaled : n → ℝ) (dy : m → ℝ) (dsScaled : n → ℝ) :
    IsScaledNewtonStep A x s rB0 rC0 θ ν μ dxScaled dy dsScaled =
      (scaledMatrix A x (scaledV x s μ) *ᵥ dxScaled = (θ * ν) • rB0 ∧
        (scaledMatrix A x (scaledV x s μ))ᵀ *ᵥ ((1 / μ) • dy) + dsScaled =
          (fun j ↦ θ * ν * scaledV x s μ j * (s j)⁻¹ * rC0 j) ∧
        dxScaled + dsScaled = pvVec (scaledV x s μ)) := rfl

/-- Characterization of `IsScaledNewtonStep`. -/
@[simp, grind =] theorem isScaledNewtonStep_iff [DecidableEq n] {A : Matrix m n ℝ} {x s : n → ℝ}
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ}
    {dxScaled : n → ℝ} {dy : m → ℝ} {dsScaled : n → ℝ} :
    IsScaledNewtonStep A x s rB0 rC0 θ ν μ dxScaled dy dsScaled ↔
      scaledMatrix A x (scaledV x s μ) *ᵥ dxScaled = (θ * ν) • rB0 ∧
        (scaledMatrix A x (scaledV x s μ))ᵀ *ᵥ ((1 / μ) • dy) + dsScaled =
          (fun j ↦ θ * ν * scaledV x s μ j * (s j)⁻¹ * rC0 j) ∧
        dxScaled + dsScaled = pvVec (scaledV x s μ) := Iff.rfl

/-- Primal block equation of `IsScaledNewtonStep`. -/
theorem IsScaledNewtonStep.primal_eq [DecidableEq n] {A : Matrix m n ℝ} {x s : n → ℝ}
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ}
    {dxScaled : n → ℝ} {dy : m → ℝ} {dsScaled : n → ℝ}
    (h : IsScaledNewtonStep A x s rB0 rC0 θ ν μ dxScaled dy dsScaled) :
    scaledMatrix A x (scaledV x s μ) *ᵥ dxScaled = (θ * ν) • rB0 := h.1

/-- Dual block equation of `IsScaledNewtonStep`. -/
theorem IsScaledNewtonStep.dual_eq [DecidableEq n] {A : Matrix m n ℝ} {x s : n → ℝ}
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ}
    {dxScaled : n → ℝ} {dy : m → ℝ} {dsScaled : n → ℝ}
    (h : IsScaledNewtonStep A x s rB0 rC0 θ ν μ dxScaled dy dsScaled) :
    (scaledMatrix A x (scaledV x s μ))ᵀ *ᵥ ((1 / μ) • dy) + dsScaled =
      (fun j ↦ θ * ν * scaledV x s μ j * (s j)⁻¹ * rC0 j) := h.2.1

/-- Sum block equation `d_x + d_s = p_v` of `IsScaledNewtonStep`. -/
theorem IsScaledNewtonStep.sum_eq [DecidableEq n] {A : Matrix m n ℝ} {x s : n → ℝ}
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ}
    {dxScaled : n → ℝ} {dy : m → ℝ} {dsScaled : n → ℝ}
    (h : IsScaledNewtonStep A x s rB0 rC0 θ ν μ dxScaled dy dsScaled) :
    dxScaled + dsScaled = pvVec (scaledV x s μ) := h.2.2

/-- When `x > 0`, `s > 0`, and `μ > 0`, the general Darvay AET Newton step for `ψ(t) = t²`
coincides with `IsNewtonStep`. -/
theorem isGeneralAETNewtonStep_sq_iff_isNewtonStep {A : Matrix m n ℝ} {x s : n → ℝ}
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) {μ : ℝ} (hμ : 0 < μ)
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    IsGeneralAETNewtonStep (fun t : ℝ ↦ t ^ 2) A x s rB0 rC0 θ ν μ dx dy ds ↔
      IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds := by
  rw [isGeneralAETNewtonStep_iff, isNewtonStep_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [general_aet_rhs_eq_mul_aetPv (fun t : ℝ ↦ t ^ 2) (hx j) (hs j) hμ,
    aetPv_sq_eq_pvVec (fun i ↦ scaledV_pos (hx i) (hs i) hμ)]

/-- For any solution of `IsNewtonStep` with `x > 0`, `s > 0`, and `μ > 0`, the rescaled steps
`d_x = v Δx / x` and `d_s = v Δs / s` satisfy `d_x + d_s = pvVec v` without `DecidableEq n`. -/
theorem IsNewtonStep.scaled_sum_eq {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) (hμ : 0 < μ)
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds) :
    (fun j ↦ scaledV x s μ j * dx j / x j) + (fun j ↦ scaledV x s μ j * ds j / s j) =
      pvVec (scaledV x s μ) := by
  ext j; have hcomp := hstep.comp_eq j
  rw [comp_div_mu_eq_scaled_sum (hx j) (hs j) hμ] at hcomp
  exact (mul_right_inj' (scaledV_pos (hx j) (hs j) hμ).ne').mp hcomp

/-- Equivalence between the unreduced `ψ(t) = t²` Newton system `IsNewtonStep` and the scaled
system `IsScaledNewtonStep` under `d_x = v Δx / x`, `d_s = v Δs / s`. -/
theorem isNewtonStep_iff_isScaledNewtonStep [DecidableEq n] {A : Matrix m n ℝ} {x s : n → ℝ}
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) {μ : ℝ} (hμ : 0 < μ)
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds ↔
      IsScaledNewtonStep A x s rB0 rC0 θ ν μ
        (fun j ↦ scaledV x s μ j * dx j / x j) dy (fun j ↦ scaledV x s μ j * ds j / s j) := by
  rw [← isGeneralAETNewtonStep_sq_iff_isNewtonStep hx hs hμ,
    isGeneralAETNewtonStep_iff_isGeneralScaledNewtonStep hx hs hμ,
    isGeneralScaledNewtonStep_iff, isScaledNewtonStep_iff,
    aetPv_sq_eq_pvVec (fun j ↦ scaledV_pos (hx j) (hs j) hμ)]

private theorem isNewtonStep_iff_isUnreducedNewtonStep {A : Matrix m n ℝ} {x s : n → ℝ}
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ} (hμ : 0 < μ)
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds ↔
      IsUnreducedNewtonStep 0 A x s ((θ * ν) • rB0) ((θ * ν) • rC0)
        (fun j ↦ μ * (scaledV x s μ j * pvVec (scaledV x s μ) j)) dx dy ds := by
  rw [isNewtonStep_iff, isUnreducedNewtonStep_iff]
  simp only [neg_zero, Matrix.zero_mulVec, zero_add, funext_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [div_eq_iff hμ.ne', mul_comm _ μ]

/-- Existence and uniqueness of the unreduced Newton step `(Δx, Δy, Δs)` when `A` has full row
rank, `x > 0`, `s > 0`, and `μ > 0`. -/
theorem existsUnique_isNewtonStep {A : Matrix m n ℝ} {x s : n → ℝ} (hA : A.HasFullRowRank)
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) {μ : ℝ} (hμ : 0 < μ)
    (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν : ℝ) :
    ∃! sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      IsNewtonStep A x s rB0 rC0 θ ν μ sol.1 sol.2.1 sol.2.2 := by
  simpa only [isNewtonStep_iff_isUnreducedNewtonStep hμ] using
    existsUnique_isUnreducedNewtonStep Matrix.PosSemidef.zero hA
      (fun j ↦ ⟨hx j, hs j⟩) ((θ * ν) • rB0) ((θ * ν) • rC0)
      (fun j ↦ μ * (scaledV x s μ j * pvVec (scaledV x s μ) j))

/-- Existence and uniqueness of the scaled Newton step `(d_x, Δy, d_s)` when `A` has full row
rank, `x > 0`, `s > 0`, and `μ > 0`. -/
theorem existsUnique_isScaledNewtonStep [DecidableEq n] {A : Matrix m n ℝ} {x s : n → ℝ}
    (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) {μ : ℝ} (hμ : 0 < μ)
    (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν : ℝ) :
    ∃! sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      IsScaledNewtonStep A x s rB0 rC0 θ ν μ sol.1 sol.2.1 sol.2.2 := by
  obtain ⟨⟨dx, dy, ds⟩, hsol, huniq⟩ := existsUnique_isNewtonStep hA hx hs hμ rB0 rC0 θ ν
  set v := scaledV x s μ
  refine ⟨(fun j ↦ v j * dx j / x j, dy, fun j ↦ v j * ds j / s j),
    (isNewtonStep_iff_isScaledNewtonStep hx hs hμ).mp hsol, ?_⟩
  rintro ⟨dxS, dy', dsS⟩ hS
  have hdxS_back : (fun j ↦ v j * (x j * dxS j / v j) / x j) = dxS := by
    ext j
    have hxj : x j ≠ 0 := (hx j).ne'
    have hvj : v j ≠ 0 := (scaledV_pos (hx j) (hs j) hμ).ne'
    field_simp
  have hdsS_back : (fun j ↦ v j * (s j * dsS j / v j) / s j) = dsS := by
    ext j
    have hsj : s j ≠ 0 := (hs j).ne'
    have hvj : v j ≠ 0 := (scaledV_pos (hx j) (hs j) hμ).ne'
    field_simp
  have hunred : IsNewtonStep A x s rB0 rC0 θ ν μ
      (fun j ↦ x j * dxS j / v j) dy' (fun j ↦ s j * dsS j / v j) := by
    rw [isNewtonStep_iff_isScaledNewtonStep hx hs hμ, hdxS_back, hdsS_back]; exact hS
  have heq := huniq (fun j ↦ x j * dxS j / v j, dy', fun j ↦ s j * dsS j / v j) hunred
  simp only [Prod.mk.injEq] at heq ⊢
  obtain ⟨h1, h2, h3⟩ := heq
  exact ⟨by rw [← h1, hdxS_back], h2, by rw [← h3, hdsS_back]⟩

omit [Fintype m] [Fintype n] in
private theorem scaled_back_id {a v : n → ℝ} (ha : ∀ j, 0 < a j) (hv : ∀ j, 0 < v j)
    (u : n → ℝ) : (fun j ↦ v j * (a j * u j / v j) / a j) = u := by
  ext j; have haj := (ha j).ne'; have hvj := (hv j).ne'; field_simp

omit [Fintype m] [Fintype n] in
private theorem unscaled_back_id {a v : n → ℝ} (ha : ∀ j, 0 < a j) (hv : ∀ j, 0 < v j)
    (u : n → ℝ) : (fun j ↦ a j * (v j * u j / a j) / v j) = u := by
  ext j; have haj := (ha j).ne'; have hvj := (hv j).ne'; field_simp

/-- Existence and uniqueness of the unreduced general Darvay AET Newton step `(Δx, Δy, Δs)`
when `A` has full row rank, `x > 0`, `s > 0`, and `μ > 0`. -/
theorem existsUnique_isGeneralAETNewtonStep (ψ : ℝ → ℝ) {A : Matrix m n ℝ} {x s : n → ℝ}
    (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) {μ : ℝ} (hμ : 0 < μ)
    (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν : ℝ) :
    ∃! sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      IsGeneralAETNewtonStep ψ A x s rB0 rC0 θ ν μ sol.1 sol.2.1 sol.2.2 := by
  set rhs : n → ℝ := fun j ↦ μ * ((-ψ (x j * s j / μ) + ψ (Real.sqrt (x j * s j / μ))) /
    (deriv ψ (x j * s j / μ) -
      1 / (2 * Real.sqrt (x j * s j / μ)) * deriv ψ (Real.sqrt (x j * s j / μ))))
  have heq : ∀ dx dy ds, IsGeneralAETNewtonStep ψ A x s rB0 rC0 θ ν μ dx dy ds ↔
      IsUnreducedNewtonStep 0 A x s ((θ * ν) • rB0) ((θ * ν) • rC0) rhs dx dy ds := by
    intro dx dy ds
    rw [isGeneralAETNewtonStep_iff, isUnreducedNewtonStep_iff]
    simp only [neg_zero, Matrix.zero_mulVec, zero_add, funext_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    rw [div_eq_iff hμ.ne', mul_comm _ μ]
  simpa only [heq] using existsUnique_isUnreducedNewtonStep Matrix.PosSemidef.zero hA
    (fun j ↦ ⟨hx j, hs j⟩) ((θ * ν) • rB0) ((θ * ν) • rC0) rhs

/-- Existence and uniqueness of the scaled general Darvay AET Newton step `(d_x, Δy, d_s)`
when `A` has full row rank, `x > 0`, `s > 0`, and `μ > 0`. -/
theorem existsUnique_isGeneralScaledNewtonStep [DecidableEq n] (ψ : ℝ → ℝ)
    {A : Matrix m n ℝ} {x s : n → ℝ} (hA : A.HasFullRowRank) (hx : ∀ j, 0 < x j)
    (hs : ∀ j, 0 < s j) {μ : ℝ} (hμ : 0 < μ) (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν : ℝ) :
    ∃! sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      IsGeneralScaledNewtonStep ψ A x s rB0 rC0 θ ν μ sol.1 sol.2.1 sol.2.2 := by
  obtain ⟨⟨dx, dy, ds⟩, hsol, huniq⟩ :=
    existsUnique_isGeneralAETNewtonStep ψ hA hx hs hμ rB0 rC0 θ ν
  set v := scaledV x s μ
  have hv : ∀ j, 0 < v j := fun j ↦ scaledV_pos (hx j) (hs j) hμ
  refine ⟨(fun j ↦ v j * dx j / x j, dy, fun j ↦ v j * ds j / s j),
    (isGeneralAETNewtonStep_iff_isGeneralScaledNewtonStep hx hs hμ).mp hsol, ?_⟩
  rintro ⟨dxS, dy', dsS⟩ hS
  have hunred : IsGeneralAETNewtonStep ψ A x s rB0 rC0 θ ν μ
      (fun j ↦ x j * dxS j / v j) dy' (fun j ↦ s j * dsS j / v j) := by
    rw [isGeneralAETNewtonStep_iff_isGeneralScaledNewtonStep hx hs hμ,
      scaled_back_id hx hv dxS, scaled_back_id hs hv dsS]
    exact hS
  have heq := huniq (fun j ↦ x j * dxS j / v j, dy', fun j ↦ s j * dsS j / v j) hunred
  simp only [Prod.mk.injEq] at heq ⊢
  obtain ⟨h1, h2, h3⟩ := heq
  exact ⟨by rw [← h1, scaled_back_id hx hv dxS], h2, by rw [← h3, scaled_back_id hs hv dsS]⟩

/-- Equivalence between solving the unreduced quadratic-AET Newton system `IsNewtonStep` and
solving the scaled system `IsScaledNewtonStep` followed by the back-transformation
`Δx = x d_x / v`, `Δs = s d_s / v` (Algorithm 1, Equations `(15)` and `(16)`–`(18)`). -/
theorem isNewtonStep_iff_backTransformed_isScaledNewtonStep [DecidableEq n]
    {A : Matrix m n ℝ} {x s : n → ℝ} (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j)
    {μ : ℝ} (hμ : 0 < μ) {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν : ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds ↔
      ∃ dxScaled dsScaled : n → ℝ,
        IsScaledNewtonStep A x s rB0 rC0 θ ν μ dxScaled dy dsScaled ∧
          dx = (fun j ↦ x j * dxScaled j / scaledV x s μ j) ∧
          ds = (fun j ↦ s j * dsScaled j / scaledV x s μ j) := by
  have hv : ∀ j, 0 < scaledV x s μ j := fun j ↦ scaledV_pos (hx j) (hs j) hμ
  refine ⟨fun h ↦ ⟨fun j ↦ scaledV x s μ j * dx j / x j,
      fun j ↦ scaledV x s μ j * ds j / s j,
      (isNewtonStep_iff_isScaledNewtonStep hx hs hμ).mp h,
      (unscaled_back_id hx hv dx).symm, (unscaled_back_id hs hv ds).symm⟩, ?_⟩
  rintro ⟨dxScaled, dsScaled, hscaled, rfl, rfl⟩
  rwa [isNewtonStep_iff_isScaledNewtonStep hx hs hμ,
    scaled_back_id hx hv dxScaled, scaled_back_id hs hv dsScaled]

omit [Fintype m] [Fintype n] in
/-- Exact derivative of the AET centering residual `t ↦ ψ(t / μ) - ψ(√(t / μ))` at
`t = x_j s_j`, justifying the third block equation of the Newton system `(12)`–`(14)`. -/
theorem hasDerivAt_aetCentering {ψ : ℝ → ℝ} {k : ℝ} (hψ : IsAdmissibleAET ψ k)
    {x s : n → ℝ} {μ : ℝ} {j : n} (hx : 0 < x j) (hs : 0 < s j) (hμ : 0 < μ)
    (hv : k < Real.sqrt (x j * s j / μ)) :
    HasDerivAt (fun t : ℝ ↦ ψ (t / μ) - ψ (Real.sqrt (t / μ)))
      ((deriv ψ (x j * s j / μ) -
          1 / (2 * Real.sqrt (x j * s j / μ)) * deriv ψ (Real.sqrt (x j * s j / μ))) / μ)
      (x j * s j) := by
  have ⟨hk0, hk1, hcd, _⟩ := hψ
  set u := x j * s j / μ
  have hu : 0 < u := div_pos (mul_pos hx hs) hμ
  have hsqrt_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hdiff : DifferentiableOn ℝ ψ (Set.Ioi (k ^ 2)) := hcd.differentiableOn one_ne_zero
  have hdu : DifferentiableAt ℝ ψ u :=
    hdiff.differentiableAt (isOpen_Ioi.mem_nhds (hsqrt_sq ▸ pow_lt_pow_left₀ hv hk0 two_ne_zero))
  have hdsqrt : DifferentiableAt ℝ ψ (Real.sqrt u) :=
    hdiff.differentiableAt (isOpen_Ioi.mem_nhds (lt_of_le_of_lt (by nlinarith) hv))
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / μ) (1 / μ) (x j * s j) :=
    (hasDerivAt_id (x j * s j)).div_const μ
  have h1 := hdu.hasDerivAt.comp (x j * s j) hdiv
  have h2 := hdsqrt.hasDerivAt.comp (x j * s j)
    ((Real.hasDerivAt_sqrt hu.ne').comp (x j * s j) hdiv)
  have hderiv_eq :
      deriv ψ u * (1 / μ) - deriv ψ (Real.sqrt u) * ((1 / (2 * Real.sqrt u)) * (1 / μ)) =
        (deriv ψ u - 1 / (2 * Real.sqrt u) * deriv ψ (Real.sqrt u)) / μ := by ring
  rw [← hderiv_eq]; exact h1.sub h2

/-- Totalized selector for the primal–dual Newton step `(Δx, Δy, Δs)` solving `IsNewtonStep`,
defaulting to `(0, 0, 0)` when no solution exists. -/
@[expose]
noncomputable def newtonStep (A : Matrix m n ℝ) (x s : n → ℝ) (rB0 : m → ℝ) (rC0 : n → ℝ)
    (θ ν μ : ℝ) : (n → ℝ) × (m → ℝ) × (n → ℝ) :=
  @dite _
    (∃ sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      IsNewtonStep A x s rB0 rC0 θ ν μ sol.1 sol.2.1 sol.2.2)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ (0, 0, 0))

/-- Definitional unfolding of `newtonStep`. -/
theorem newtonStep_def (A : Matrix m n ℝ) (x s : n → ℝ) (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν μ : ℝ) :
    newtonStep A x s rB0 rC0 θ ν μ =
      @dite _
        (∃ sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
          IsNewtonStep A x s rB0 rC0 θ ν μ sol.1 sol.2.1 sol.2.2)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ (0, 0, 0)) := rfl

/-- When `A` has full row rank, `x > 0`, `s > 0`, and `μ > 0`, `newtonStep` satisfies
`IsNewtonStep`. -/
theorem newtonStep_spec {A : Matrix m n ℝ} {x s : n → ℝ} (hA : A.HasFullRowRank)
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) {μ : ℝ} (hμ : 0 < μ)
    (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν : ℝ) :
    IsNewtonStep A x s rB0 rC0 θ ν μ (newtonStep A x s rB0 rC0 θ ν μ).1
      (newtonStep A x s rB0 rC0 θ ν μ).2.1 (newtonStep A x s rB0 rC0 θ ν μ).2.2 := by
  rw [newtonStep_def]; split_ifs with hex
  · exact Classical.choose_spec hex
  · exact absurd (existsUnique_isNewtonStep hA hx hs hμ rB0 rC0 θ ν).exists hex

/-- Uniqueness characterization of `newtonStep`: under `A.HasFullRowRank`, `x > 0`, `s > 0`, and
`μ > 0`, any solution `(dx, dy, ds)` of `IsNewtonStep` equals `newtonStep`. -/
theorem newtonStep_eq_of_isNewtonStep {A : Matrix m n ℝ} {x s : n → ℝ} (hA : A.HasFullRowRank)
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) {μ : ℝ} (hμ : 0 < μ)
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds) :
    newtonStep A x s rB0 rC0 θ ν μ = (dx, dy, ds) :=
  (existsUnique_isNewtonStep hA hx hs hμ rB0 rC0 θ ν).unique
    (newtonStep_spec hA hx hs hμ rB0 rC0 θ ν) hstep

/-- Single full-Newton primal–dual iterate update `(x + Δx, y + Δy, s + Δs)` via `newtonStep`. -/
@[expose]
noncomputable def fullNewtonIterate (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ)
    (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν μ : ℝ) : (n → ℝ) × (m → ℝ) × (n → ℝ) :=
  let step := newtonStep A x s rB0 rC0 θ ν μ
  (x + step.1, y + step.2.1, s + step.2.2)

/-- Definitional unfolding of `fullNewtonIterate`. -/
theorem fullNewtonIterate_def (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ)
    (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν μ : ℝ) :
    fullNewtonIterate A x y s rB0 rC0 θ ν μ =
      (x + (newtonStep A x s rB0 rC0 θ ν μ).1, y + (newtonStep A x s rB0 rC0 θ ν μ).2.1,
        s + (newtonStep A x s rB0 rC0 θ ν μ).2.2) := rfl

/-- Primal component `x_+ = x + Δx` of `fullNewtonIterate`. -/
@[simp, grind =] theorem fullNewtonIterate_fst (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ)
    (s : n → ℝ) (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν μ : ℝ) :
    (fullNewtonIterate A x y s rB0 rC0 θ ν μ).1 = x + (newtonStep A x s rB0 rC0 θ ν μ).1 := rfl

/-- Dual multiplier component `y_+ = y + Δy` of `fullNewtonIterate`. -/
@[simp, grind =] theorem fullNewtonIterate_snd_fst (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ)
    (s : n → ℝ) (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν μ : ℝ) :
    (fullNewtonIterate A x y s rB0 rC0 θ ν μ).2.1 = y + (newtonStep A x s rB0 rC0 θ ν μ).2.1 := rfl

/-- Dual slack component `s_+ = s + Δs` of `fullNewtonIterate`. -/
@[simp, grind =] theorem fullNewtonIterate_snd_snd (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ)
    (s : n → ℝ) (rB0 : m → ℝ) (rC0 : n → ℝ) (θ ν μ : ℝ) :
    (fullNewtonIterate A x y s rB0 rC0 θ ν μ).2.2 = s + (newtonStep A x s rB0 rC0 θ ν μ).2.2 := rfl

end NewtonSystems

/-! ### 4. Proximity Measure, Rescaled Differences, and Parallelogram Identities -/

section ProximityAndIdentities

variable {n : Type*}

/-- Proximity measure `δ(v) = ‖p_v‖ / 2 = (1 / 2) ‖(v - v³) / (2 v² - e)‖`. -/
@[expose] noncomputable def proximity [Fintype n] (v : n → ℝ) : ℝ := vecNorm (pvVec v) / 2

/-- Definitional unfolding of `proximity`. -/
theorem proximity_def [Fintype n] (v : n → ℝ) : proximity v = vecNorm (pvVec v) / 2 := rfl

/-- Nonnegativity of `proximity v`. -/
theorem proximity_nonneg [Fintype n] (v : n → ℝ) : 0 ≤ proximity v :=
  div_nonneg (vecNorm_nonneg _) (by positivity)

/-- Squared proximity identity `δ(v)² = ‖p_v‖² / 4`. -/
theorem proximity_sq_eq [Fintype n] (v : n → ℝ) : proximity v ^ 2 = vecNorm (pvVec v) ^ 2 / 4 := by
  rw [proximity_def]; ring

/-- The proximity measure vanishes at the all-ones vector `1`. -/
@[simp, grind =] theorem proximity_one [Fintype n] : proximity (1 : n → ℝ) = 0 := by
  rw [proximity_def, pvVec_one, vecNorm_zero, zero_div]

/-- For `v > (1 / √2) e` coordinatewise, `proximity v = 0` holds if and only if `v = 1`. -/
theorem proximity_eq_zero_iff [Fintype n] {v : n → ℝ} (hv : ∀ j, 1 / Real.sqrt 2 < v j) :
    proximity v = 0 ↔ v = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact proximity_one⟩
  rw [proximity_def, div_eq_zero_iff] at h0
  rcases h0 with hnorm | htwo
  · have hpv : pvVec v = 0 := vecNorm_eq_zero_iff.mp hnorm
    ext j
    obtain ⟨hv_pos, _, hden_pos⟩ := gt_inv_sqrt_two_imp (hv j)
    have hj : pvVec v j = 0 := congrFun hpv j
    rw [pvVec_apply, div_eq_zero_iff] at hj
    rcases hj with hnum | hden
    · rcases mul_eq_zero.mp (by linear_combination hnum : v j * (1 + v j) * (1 - v j) = 0) with
        h1 | h2
      · exact absurd h1 (by positivity : 0 < v j * (1 + v j)).ne'
      · simp only [Pi.one_apply]; linarith
    · exact absurd hden hden_pos.ne'
  · norm_num at htwo

/-- Difference vector `q_v = d_x - d_s` of the rescaled search directions. -/
@[expose] def qvVec (dxScaled dsScaled : n → ℝ) : n → ℝ := dxScaled - dsScaled

/-- Definitional unfolding of `qvVec`. -/
theorem qvVec_def (dxScaled dsScaled : n → ℝ) : qvVec dxScaled dsScaled = dxScaled - dsScaled :=
  rfl

/-- Coordinate evaluation of `qvVec`. -/
@[simp, grind =] theorem qvVec_apply (dxScaled dsScaled : n → ℝ) (j : n) :
    qvVec dxScaled dsScaled j = dxScaled j - dsScaled j := rfl

/-- Half squared-norm sum `ω = (‖d_x‖² + ‖d_s‖²) / 2` of the rescaled search directions. -/
@[expose] noncomputable def omegaVal [Fintype n] (dxScaled dsScaled : n → ℝ) : ℝ :=
  (vecNorm dxScaled ^ 2 + vecNorm dsScaled ^ 2) / 2

/-- Definitional unfolding of `omegaVal`. -/
theorem omegaVal_def [Fintype n] (dxScaled dsScaled : n → ℝ) :
    omegaVal dxScaled dsScaled = (vecNorm dxScaled ^ 2 + vecNorm dsScaled ^ 2) / 2 := rfl

/-- Nonnegativity of `omegaVal dxScaled dsScaled`. -/
theorem omegaVal_nonneg [Fintype n] (dxScaled dsScaled : n → ℝ) :
    0 ≤ omegaVal dxScaled dsScaled := by rw [omegaVal_def]; positivity

/-- Recovery of `d_x(j) = (p_v(j) + q_v(j)) / 2` from `d_x + d_s = p_v`. -/
theorem dxScaled_eq_half_add {v dxScaled dsScaled : n → ℝ}
    (hsum : dxScaled + dsScaled = pvVec v) (j : n) :
    dxScaled j = (pvVec v j + qvVec dxScaled dsScaled j) / 2 := by
  have hj := congrFun hsum j; simp only [Pi.add_apply] at hj; rw [qvVec_apply, ← hj]; ring

/-- Recovery of `d_s(j) = (p_v(j) - q_v(j)) / 2` from `d_x + d_s = p_v`. -/
theorem dsScaled_eq_half_sub {v dxScaled dsScaled : n → ℝ}
    (hsum : dxScaled + dsScaled = pvVec v) (j : n) :
    dsScaled j = (pvVec v j - qvVec dxScaled dsScaled j) / 2 := by
  have hj := congrFun hsum j; simp only [Pi.add_apply] at hj; rw [qvVec_apply, ← hj]; ring

/-- Coordinatewise product identity `d_x(j) d_s(j) = (p_v(j)² - q_v(j)²) / 4` when
`d_x + d_s = p_v`. -/
theorem dxScaled_mul_dsScaled_eq {v dxScaled dsScaled : n → ℝ}
    (hsum : dxScaled + dsScaled = pvVec v) (j : n) :
    dxScaled j * dsScaled j = (pvVec v j ^ 2 - qvVec dxScaled dsScaled j ^ 2) / 4 := by
  rw [dxScaled_eq_half_add hsum j, dsScaled_eq_half_sub hsum j]; ring

/-- Norm-inner-product identity `‖q_v‖² / 4 = δ(v)² - d_x ⬝ᵥ d_s` when `d_x + d_s = p_v`. -/
theorem vecNorm_qvVec_sq_div_four_eq [Fintype n] {v dxScaled dsScaled : n → ℝ}
    (hsum : dxScaled + dsScaled = pvVec v) :
    vecNorm (qvVec dxScaled dsScaled) ^ 2 / 4 = proximity v ^ 2 - dxScaled ⬝ᵥ dsScaled := by
  rw [qvVec_def, proximity_sq_eq, ← hsum, vecNorm_sq, vecNorm_sq, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm dsScaled]
  linarith

private theorem vecNorm_add_sq_div_four_add_qvVec_sq_div_four [Fintype n]
    (dxScaled dsScaled : n → ℝ) :
    vecNorm (dxScaled + dsScaled) ^ 2 / 4 + vecNorm (qvVec dxScaled dsScaled) ^ 2 / 4 =
      omegaVal dxScaled dsScaled := by
  rw [qvVec_def, omegaVal_def, vecNorm_sq, vecNorm_sq, vecNorm_sq, vecNorm_sq, add_dotProduct,
    dotProduct_add, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm dsScaled]
  linarith

/-- Exact parallelogram identity `δ(v)² + ‖q_v‖² / 4 = ω` when `d_x + d_s = p_v`. -/
theorem proximity_sq_add_qvVec_sq_div_four [Fintype n] {v dxScaled dsScaled : n → ℝ}
    (hsum : dxScaled + dsScaled = pvVec v) :
    proximity v ^ 2 + vecNorm (qvVec dxScaled dsScaled) ^ 2 / 4 = omegaVal dxScaled dsScaled := by
  rw [proximity_sq_eq, ← hsum]
  exact vecNorm_add_sq_div_four_add_qvVec_sq_div_four dxScaled dsScaled

/-- Upper bound `‖q_v‖² / 4 ≤ ω` for any pair of rescaled search directions. -/
theorem qvVec_sq_div_four_le_omegaVal [Fintype n] (dxScaled dsScaled : n → ℝ) :
    vecNorm (qvVec dxScaled dsScaled) ^ 2 / 4 ≤ omegaVal dxScaled dsScaled := by
  have hpar := vecNorm_add_sq_div_four_add_qvVec_sq_div_four dxScaled dsScaled
  have hnonneg : 0 ≤ vecNorm (dxScaled + dsScaled) ^ 2 / 4 := by positivity
  linarith

/-- Upper bound `‖q_v‖² / 4 ≤ δ(v)² + ω`. -/
theorem qvVec_sq_div_four_le_proximity_sq_add_omegaVal [Fintype n] (v dxScaled dsScaled : n → ℝ) :
    vecNorm (qvVec dxScaled dsScaled) ^ 2 / 4 ≤ proximity v ^ 2 + omegaVal dxScaled dsScaled := by
  linarith [qvVec_sq_div_four_le_omegaVal dxScaled dsScaled, sq_nonneg (proximity v)]

end ProximityAndIdentities

/-! ### 5. Full-Newton Step Strict Feasibility and Post-Step Proximity Bounds -/

section PointwiseIdentities

variable {n : Type*}

/-- Rational identity `v_j² + v_j p_v(j) - 1 = (v_j² - 1)² / (2 v_j² - 1)` for `v_j > 1 / √2`. -/
theorem sq_add_mul_pvVec_sub_one_eq {v : n → ℝ} {j : n} (hv : 1 / Real.sqrt 2 < v j) :
    v j ^ 2 + v j * pvVec v j - 1 = (v j ^ 2 - 1) ^ 2 / (2 * v j ^ 2 - 1) := by
  obtain ⟨_, _, hden_pos⟩ := gt_inv_sqrt_two_imp hv
  rw [pvVec_apply, eq_div_iff hden_pos.ne']
  calc
    (v j ^ 2 + v j * ((v j - v j ^ 3) / (2 * v j ^ 2 - 1)) - 1) * (2 * v j ^ 2 - 1)
        = (v j ^ 2 - 1) * (2 * v j ^ 2 - 1) +
            v j * (((v j - v j ^ 3) / (2 * v j ^ 2 - 1)) * (2 * v j ^ 2 - 1)) := by ring
    _ = (v j ^ 2 - 1) * (2 * v j ^ 2 - 1) + v j * (v j - v j ^ 3) := by
          rw [div_mul_cancel₀ _ hden_pos.ne']
    _ = (v j ^ 2 - 1) ^ 2 := by ring

/-- Nonnegativity `0 ≤ v_j² + v_j p_v(j) - 1` whenever `v_j > 1 / √2`. -/
theorem sq_add_mul_pvVec_sub_one_nonneg {v : n → ℝ} {j : n} (hv : 1 / Real.sqrt 2 < v j) :
    0 ≤ v j ^ 2 + v j * pvVec v j - 1 := by
  rw [sq_add_mul_pvVec_sub_one_eq hv]; obtain ⟨_, _, hden_pos⟩ := gt_inv_sqrt_two_imp hv; positivity

/-- Strict positivity `0 < 9 v_j² - 4` whenever `v_j > 1 / √2`. -/
theorem nine_mul_sq_sub_four_pos {v : n → ℝ} {j : n} (hv : 1 / Real.sqrt 2 < v j) :
    0 < 9 * v j ^ 2 - 4 := by obtain ⟨_, hsq, _⟩ := gt_inv_sqrt_two_imp hv; linarith

/-- Rational combination identity
`(v_j² - 1)² / (2 v_j² - 1) + p_v(j)² / 4 = ((9 v_j² - 4) / v_j²) (p_v(j)² / 4)`
for `v_j > 1 / √2`. -/
theorem pvVec_aux_comb_eq {v : n → ℝ} {j : n} (hv : 1 / Real.sqrt 2 < v j) :
    (v j ^ 2 - 1) ^ 2 / (2 * v j ^ 2 - 1) + pvVec v j ^ 2 / 4 =
      ((9 * v j ^ 2 - 4) / v j ^ 2) * (pvVec v j ^ 2 / 4) := by
  obtain ⟨hv_pos, _, hden_pos⟩ := gt_inv_sqrt_two_imp hv
  have hv_ne : v j ≠ 0 := hv_pos.ne'
  have hden_ne : 2 * v j ^ 2 - 1 ≠ 0 := hden_pos.ne'
  rw [pvVec_apply]; field_simp; ring

/-- The rational function `t ↦ t / (2 t² - 1)` is antitone on `(1 / √2, ∞)`. -/
theorem div_two_mul_sq_sub_one_antitone {a b : ℝ} (ha : 1 / Real.sqrt 2 < a) (hab : a ≤ b) :
    b / (2 * b ^ 2 - 1) ≤ a / (2 * a ^ 2 - 1) := by
  obtain ⟨ha_pos, _, hda_pos⟩ := gt_inv_sqrt_two_imp ha
  obtain ⟨hb_pos, _, hdb_pos⟩ := gt_inv_sqrt_two_imp (ha.trans_le hab)
  have hdiff : a / (2 * a ^ 2 - 1) - b / (2 * b ^ 2 - 1) =
      (b - a) * (2 * a * b + 1) / ((2 * a ^ 2 - 1) * (2 * b ^ 2 - 1)) := by
    rw [div_sub_div _ _ hda_pos.ne' hdb_pos.ne']; congr 1; ring
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hnonneg : 0 ≤ (b - a) * (2 * a * b + 1) / ((2 * a ^ 2 - 1) * (2 * b ^ 2 - 1)) := by
    positivity
  linarith

end PointwiseIdentities

section FeasibilityAndProximityBounds

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
private theorem sq_apply_le_vecNorm_sq (u : n → ℝ) (j : n) : u j ^ 2 ≤ vecNorm u ^ 2 := by
  rw [vecNorm_sq, sq]
  exact Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (u i)) (Finset.mem_univ j)

omit [Fintype m] in
private theorem vecNorm_le_sum_of_nonneg {a : n → ℝ} (ha : ∀ j, 0 ≤ a j) :
    vecNorm a ≤ ∑ j, a j := by
  have hsq : vecNorm a ^ 2 ≤ (∑ j, a j) ^ 2 := by
    rw [vecNorm_sq, dotProduct, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (ha j)
    exact Finset.single_le_sum (fun i _ ↦ ha i) (Finset.mem_univ j)
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun j _ ↦ ha j)

omit [Fintype m] in
private theorem vecNorm_one_eq_sqrt_card : vecNorm (1 : n → ℝ) = Real.sqrt (Fintype.card n) := by
  rw [vecNorm_def]; congr 1; simp [dotProduct]

omit [Fintype m] in
private theorem vecNorm_add_sub_le (a b c : n → ℝ) :
    vecNorm (a + (b - c)) ≤ vecNorm a + vecNorm b + vecNorm c := by
  have h1 := vecNorm_add_le a (b - c)
  have h2 : vecNorm (b - c) ≤ vecNorm b + vecNorm c := by
    simpa only [sub_eq_add_neg, vecNorm_neg] using vecNorm_add_le b (-c)
  linarith

/-- Exact quadratic expansion of `(x_j + α Δx_j)(s_j + α Δs_j) / μ` along the Newton step. -/
theorem lineSearch_product_div_mu_eq {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) (hμ : 0 < μ)
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds) (α : ℝ) (j : n) :
    ((x j + α * dx j) * (s j + α * ds j)) / μ =
      (1 - α) * scaledV x s μ j ^ 2 +
        α * (scaledV x s μ j ^ 2 + scaledV x s μ j * pvVec (scaledV x s μ) j) +
        α ^ 2 * ((pvVec (scaledV x s μ) j ^ 2 -
          qvVec (fun i ↦ scaledV x s μ i * dx i / x i)
            (fun i ↦ scaledV x s μ i * ds i / s i) j ^ 2) / 4) := by
  have hprod := dxScaled_mul_dsScaled_eq (hstep.scaled_sum_eq hx hs hμ) j
  have hv_sq : scaledV x s μ j ^ 2 = x j * s j / μ := scaledV_sq (hx j).le (hs j).le hμ.le
  have hdxds : (scaledV x s μ j * dx j / x j) * (scaledV x s μ j * ds j / s j) =
      dx j * ds j / μ := by
    have hxj : x j ≠ 0 := (hx j).ne'
    have hsj : s j ≠ 0 := (hs j).ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hxs : scaledV x s μ j ^ 2 * μ = x j * s j := by field_simp at hv_sq ⊢; linarith
    calc
      (scaledV x s μ j * dx j / x j) * (scaledV x s μ j * ds j / s j)
          = (scaledV x s μ j ^ 2 * μ) * (dx j * ds j) / (x j * s j * μ) := by field_simp
      _ = (x j * s j) * (dx j * ds j) / (x j * s j * μ) := by rw [hxs]
      _ = dx j * ds j / μ := by field_simp
  rw [← hprod, hdxds]
  have hexpand : ((x j + α * dx j) * (s j + α * ds j)) / μ =
      x j * s j / μ + α * ((s j * dx j + x j * ds j) / μ) + α ^ 2 * (dx j * ds j / μ) := by ring
  rw [hexpand, ← hv_sq, hstep.comp_eq j]; ring

/-- Lower bound on `(x_j + α Δx_j)(s_j + α Δs_j) / μ` for `α ∈ [0, 1]` and `v > (1 / √2) e`. -/
theorem lineSearch_product_div_mu_ge {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) (hμ : 0 < μ)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (j : n) :
    (1 - α) * scaledV x s μ j ^ 2 +
        α ^ 2 * (1 + pvVec (scaledV x s μ) j ^ 2 / 4 -
          qvVec (fun i ↦ scaledV x s μ i * dx i / x i)
            (fun i ↦ scaledV x s μ i * ds i / s i) j ^ 2 / 4) ≤
      ((x j + α * dx j) * (s j + α * ds j)) / μ := by
  rw [lineSearch_product_div_mu_eq hx hs hμ hstep α j]
  have hv1 : 1 ≤ scaledV x s μ j ^ 2 + scaledV x s μ j * pvVec (scaledV x s μ) j := by
    linarith [sq_add_mul_pvVec_sub_one_nonneg (hv j)]
  have hmid : α ^ 2 ≤ α * (scaledV x s μ j ^ 2 + scaledV x s μ j * pvVec (scaledV x s μ) j) :=
    (by nlinarith : α ^ 2 ≤ α).trans (le_mul_of_one_le_right hα0 hv1)
  linarith

omit [Fintype m] [Fintype n] in
private theorem pos_add_of_segment_prod_pos {a da b db : ℝ} (ha : 0 < a)
    (hseg : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → 0 < (a + α * da) * (b + α * db)) : 0 < a + da := by
  by_contra hle
  push Not at hle
  have hda : da < 0 := by linarith
  set α0 := -a / da
  have hα0_pos : 0 < α0 := div_pos_of_neg_of_neg (neg_lt_zero.mpr ha) hda
  have hα0_le : α0 ≤ 1 := by rw [div_le_one_of_neg hda]; linarith
  have hprod_pos := hseg α0 hα0_pos.le hα0_le
  have hzero : a + α0 * da = 0 := by dsimp only [α0]; have hda_ne := hda.ne; field_simp; ring
  rw [hzero, zero_mul] at hprod_pos
  exact lt_irrefl 0 hprod_pos

/-- Strict primal–dual positivity of the full-Newton iterate `(x + Δx, s + Δs)` whenever
`v > (1 / √2) e` and `δ(v)² + ω < 1`. -/
theorem nextIterate_strictFeasible {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) (hμ : 0 < μ)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds)
    (hbound : proximity (scaledV x s μ) ^ 2 +
      omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
        (fun j ↦ scaledV x s μ j * ds j / s j) < 1) :
    ∀ j, 0 < (x + dx) j ∧ 0 < (s + ds) j := by
  intro j
  set v := scaledV x s μ
  set dxS := fun i ↦ v i * dx i / x i
  set dsS := fun i ↦ v i * ds i / s i
  have hqv_lt : qvVec dxS dsS j ^ 2 / 4 < 1 := by
    linarith [sq_apply_le_vecNorm_sq (qvVec dxS dsS) j,
      qvVec_sq_div_four_le_proximity_sq_add_omegaVal v dxS dsS]
  obtain ⟨hv_pos, _, _⟩ := gt_inv_sqrt_two_imp (hv j)
  have hseg : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → 0 < (x j + α * dx j) * (s j + α * ds j) := by
    intro α hα0 hα1
    have hge := lineSearch_product_div_mu_ge hx hs hμ hv hstep hα0 hα1 j
    have hdiv_pos : 0 < ((x j + α * dx j) * (s j + α * ds j)) / μ := by
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · linarith [sq_pos_of_pos hv_pos]
      · have hterm1 : 0 ≤ (1 - α) * v j ^ 2 := mul_nonneg (sub_nonneg.mpr hα1) (sq_nonneg _)
        have hpv_nonneg : 0 ≤ pvVec v j ^ 2 / 4 := by positivity
        have hterm2 : 0 < α ^ 2 * (1 + pvVec v j ^ 2 / 4 - qvVec dxS dsS j ^ 2 / 4) :=
          mul_pos (sq_pos_of_pos hα_pos) (by linarith)
        linarith
    exact (div_pos_iff_of_pos_right hμ).mp hdiv_pos
  simp only [Pi.add_apply]
  exact ⟨pos_add_of_segment_prod_pos (hx j) hseg,
    pos_add_of_segment_prod_pos (hs j) (fun α hα0 hα1 ↦ by rw [mul_comm]; exact hseg α hα0 hα1)⟩

/-- Primal residual reduction after a full-Newton step: if `b - A x = ν r_b⁰`, then
`b - A (x + Δx) = ((1 - θ) ν) r_b⁰`. -/
theorem nextIterate_primalResidual_eq {A : Matrix m n ℝ} {b : m → ℝ} {x s : n → ℝ}
    {rB0 : m → ℝ} {rC0 : n → ℝ} {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds) (hb : b - A *ᵥ x = ν • rB0) :
    b - A *ᵥ (x + dx) = ((1 - θ) * ν) • rB0 := by
  rw [Matrix.mulVec_add, ← sub_sub, hb, hstep.primal_eq, ← sub_smul]; congr 1; ring

/-- Dual residual reduction after a full-Newton step: if `c - Aᵀ y - s = ν r_c⁰`, then
`c - Aᵀ (y + Δy) - (s + Δs) = ((1 - θ) ν) r_c⁰`. -/
theorem nextIterate_dualResidual_eq {A : Matrix m n ℝ} {c x s : n → ℝ} {y rB0 : m → ℝ}
    {rC0 : n → ℝ} {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds) (hc : c - Aᵀ *ᵥ y - s = ν • rC0) :
    c - Aᵀ *ᵥ (y + dy) - (s + ds) = ((1 - θ) * ν) • rC0 := by
  have hsub : c - Aᵀ *ᵥ (y + dy) - (s + ds) = (c - Aᵀ *ᵥ y - s) - (Aᵀ *ᵥ dy + ds) := by
    rw [Matrix.mulVec_add]; ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [hsub, hc, hstep.dual_eq, ← sub_smul]; congr 1; ring

private theorem nextScaledV_sq_eq {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) (hμ : 0 < μ)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds)
    (hbound : proximity (scaledV x s μ) ^ 2 +
      omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
        (fun j ↦ scaledV x s μ j * ds j / s j) < (1 - θ) / 2)
    (j : n) :
    scaledV (x + dx) (s + ds) ((1 - θ) * μ) j ^ 2 =
      (1 + ((9 * scaledV x s μ j ^ 2 - 4) / scaledV x s μ j ^ 2) *
          (pvVec (scaledV x s μ) j ^ 2 / 4) -
        qvVec (fun i ↦ scaledV x s μ i * dx i / x i)
          (fun i ↦ scaledV x s μ i * ds i / s i) j ^ 2 / 4) / (1 - θ) := by
  have hbound1 : proximity (scaledV x s μ) ^ 2 +
      omegaVal (fun i ↦ scaledV x s μ i * dx i / x i)
        (fun i ↦ scaledV x s μ i * ds i / s i) < 1 := by linarith
  have hfeas := nextIterate_strictFeasible hx hs hμ hv hstep hbound1 j
  rw [scaledV_sq hfeas.1.le hfeas.2.le (mul_pos (sub_pos.mpr hθ1) hμ).le]
  have hdiv : (x + dx) j * (s + ds) j / ((1 - θ) * μ) =
      (((x j + 1 * dx j) * (s j + 1 * ds j)) / μ) / (1 - θ) := by
    simp only [Pi.add_apply, one_mul]; rw [div_div, mul_comm (1 - θ) μ]
  rw [hdiv, lineSearch_product_div_mu_eq hx hs hμ hstep 1 j]; congr 1
  linarith [sq_add_mul_pvVec_sub_one_eq (hv j), pvVec_aux_comb_eq (hv j)]

/-- Coordinatewise lower bound `√((1 - δ(v)² - ω) / (1 - θ)) ≤ v_+(j)` after a full-Newton step. -/
theorem sqrt_le_nextScaledV {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) (hμ : 0 < μ)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds)
    (hbound : proximity (scaledV x s μ) ^ 2 +
      omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
        (fun j ↦ scaledV x s μ j * ds j / s j) < (1 - θ) / 2)
    (j : n) :
    Real.sqrt ((1 - proximity (scaledV x s μ) ^ 2 -
        omegaVal (fun i ↦ scaledV x s μ i * dx i / x i)
          (fun i ↦ scaledV x s μ i * ds i / s i)) / (1 - θ)) ≤
      scaledV (x + dx) (s + ds) ((1 - θ) * μ) j := by
  set v := scaledV x s μ
  set dxS := fun i ↦ v i * dx i / x i
  set dsS := fun i ↦ v i * ds i / s i
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hsq_eq := nextScaledV_sq_eq hθ0 hθ1 hx hs hμ hv hstep hbound j
  have h9pos : 0 < 9 * v j ^ 2 - 4 := nine_mul_sq_sub_four_pos (hv j)
  have hnonneg_term : 0 ≤ ((9 * v j ^ 2 - 4) / v j ^ 2) * (pvVec v j ^ 2 / 4) := by positivity
  have hqv_le : qvVec dxS dsS j ^ 2 / 4 ≤ proximity v ^ 2 + omegaVal dxS dsS := by
    linarith [sq_apply_le_vecNorm_sq (qvVec dxS dsS) j,
      qvVec_sq_div_four_le_proximity_sq_add_omegaVal v dxS dsS]
  have hsq_le : (1 - proximity v ^ 2 - omegaVal dxS dsS) / (1 - θ) ≤
      scaledV (x + dx) (s + ds) ((1 - θ) * μ) j ^ 2 := by
    rw [hsq_eq]; exact div_le_div_of_nonneg_right (by linarith) h1θ.le
  rw [← Real.sqrt_sq (scaledV_nonneg (x + dx) (s + ds) ((1 - θ) * μ) j)]
  exact Real.sqrt_le_sqrt hsq_le

/-- Preservation of the Darvay domain `1 / √2 < v_+(j)` after a full-Newton step when
`δ(v)² + ω < (1 - θ) / 2`. -/
theorem inv_sqrt_two_lt_nextScaledV {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) (hμ : 0 < μ)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds)
    (hbound : proximity (scaledV x s μ) ^ 2 +
      omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
        (fun j ↦ scaledV x s μ j * ds j / s j) < (1 - θ) / 2)
    (j : n) :
    1 / Real.sqrt 2 < scaledV (x + dx) (s + ds) ((1 - θ) * μ) j := by
  have hle := sqrt_le_nextScaledV hθ0 hθ1 hx hs hμ hv hstep hbound j
  have hquot_gt : 1 / 2 <
      (1 - proximity (scaledV x s μ) ^ 2 -
        omegaVal (fun i ↦ scaledV x s μ i * dx i / x i)
          (fun i ↦ scaledV x s μ i * ds i / s i)) / (1 - θ) := by
    rw [lt_div_iff₀ (sub_pos.mpr hθ1)]; linarith
  have hinv_eq : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  refine (?_ : 1 / Real.sqrt 2 < _).trans_le hle
  rw [hinv_eq]; exact Real.sqrt_lt_sqrt (by positivity) hquot_gt

/-- Sharp norm bound `‖e - v_+²‖ ≤ (θ √n + 8 δ(v)² + ω) / (1 - θ)` derived via the exact
parallelogram identity `9 (‖p_v‖² / 4) + ‖q_v‖² / 4 = 8 δ(v)² + ω`. -/
theorem vecNorm_one_sub_nextScaledV_sq_le {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ}
    {rC0 : n → ℝ} {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) (hμ : 0 < μ)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds)
    (hbound : proximity (scaledV x s μ) ^ 2 +
      omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
        (fun j ↦ scaledV x s μ j * ds j / s j) < (1 - θ) / 2) :
    vecNorm ((1 : n → ℝ) - fun j ↦ scaledV (x + dx) (s + ds) ((1 - θ) * μ) j ^ 2) ≤
      (θ * Real.sqrt (Fintype.card n) + 8 * proximity (scaledV x s μ) ^ 2 +
          omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
            (fun j ↦ scaledV x s μ j * ds j / s j)) / (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1θ_ne : 1 - θ ≠ 0 := h1θ.ne'
  let v := scaledV x s μ
  let dxS := fun i ↦ v i * dx i / x i
  let dsS := fun i ↦ v i * ds i / s i
  let u1 : n → ℝ := θ • (1 : n → ℝ)
  let u2 : n → ℝ := fun j ↦ ((9 * v j ^ 2 - 4) / v j ^ 2) * (pvVec v j ^ 2 / 4)
  let u3 : n → ℝ := fun j ↦ qvVec dxS dsS j ^ 2 / 4
  have hvec_eq : ((1 : n → ℝ) - fun j ↦ scaledV (x + dx) (s + ds) ((1 - θ) * μ) j ^ 2) =
      -((1 / (1 - θ)) • (u1 + (u2 - u3))) := by
    ext j
    simp only [Pi.sub_apply, Pi.one_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, u1, u2, u3]
    rw [nextScaledV_sq_eq hθ0 hθ1 hx hs hμ hv hstep hbound j]; field_simp; ring
  rw [hvec_eq, vecNorm_neg, vecNorm_smul, abs_of_pos (one_div_pos.mpr h1θ)]
  have htri := vecNorm_add_sub_le u1 u2 u3
  have hu1 : vecNorm u1 = θ * Real.sqrt (Fintype.card n) := by
    change vecNorm (θ • (1 : n → ℝ)) = _
    rw [vecNorm_smul, abs_of_nonneg hθ0, vecNorm_one_eq_sqrt_card]
  have hu2 : vecNorm u2 ≤ 9 * (vecNorm (pvVec v) ^ 2 / 4) := by
    have hu2_nonneg : ∀ j, 0 ≤ u2 j := fun j ↦
      mul_nonneg (div_nonneg (nine_mul_sq_sub_four_pos (hv j)).le (sq_nonneg _)) (by positivity)
    have hu2_le : ∀ j, u2 j ≤ 9 * (pvVec v j ^ 2 / 4) := fun j ↦ by
      obtain ⟨hv_pos, _, _⟩ := gt_inv_sqrt_two_imp (hv j)
      have hcoeff : (9 * v j ^ 2 - 4) / v j ^ 2 ≤ 9 := by
        rw [div_le_iff₀ (sq_pos_of_pos hv_pos)]; linarith
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    calc
      vecNorm u2 ≤ ∑ j, u2 j := vecNorm_le_sum_of_nonneg hu2_nonneg
      _ ≤ ∑ j, 9 * (pvVec v j ^ 2 / 4) := Finset.sum_le_sum fun j _ ↦ hu2_le j
      _ = 9 * ((∑ j, pvVec v j * pvVec v j) / 4) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]; simp only [sq]
      _ = 9 * (vecNorm (pvVec v) ^ 2 / 4) := by rw [vecNorm_sq, dotProduct]
  have hu3 : vecNorm u3 ≤ vecNorm (qvVec dxS dsS) ^ 2 / 4 := by
    calc
      vecNorm u3 ≤ ∑ j, u3 j :=
        vecNorm_le_sum_of_nonneg (fun _ ↦ div_nonneg (sq_nonneg _) (by positivity))
      _ = (∑ j, qvVec dxS dsS j * qvVec dxS dsS j) / 4 := by
          change (∑ j, qvVec dxS dsS j ^ 2 / 4) = _; rw [← Finset.sum_div]; simp only [sq]
      _ = vecNorm (qvVec dxS dsS) ^ 2 / 4 := by rw [vecNorm_sq, dotProduct]
  have hpar := proximity_sq_add_qvVec_sq_div_four (hstep.scaled_sum_eq hx hs hμ)
  have hpv_prox : vecNorm (pvVec v) ^ 2 / 4 = proximity v ^ 2 := (proximity_sq_eq v).symm
  have htotal : vecNorm (u1 + (u2 - u3)) ≤
      θ * Real.sqrt (Fintype.card n) + 8 * proximity v ^ 2 + omegaVal dxS dsS := by linarith
  calc
    1 / (1 - θ) * vecNorm (u1 + (u2 - u3))
        ≤ 1 / (1 - θ) * (θ * Real.sqrt (Fintype.card n) + 8 * proximity v ^ 2 + omegaVal dxS dsS) :=
          mul_le_mul_of_nonneg_left htotal (one_div_pos.mpr h1θ).le
    _ = (θ * Real.sqrt (Fintype.card n) + 8 * proximity v ^ 2 + omegaVal dxS dsS) / (1 - θ) :=
          one_div_mul_eq_div _ _

/-- Sharp post-step proximity upper bound with coefficient `8` on `δ(v)²` when `v > (1 / √2) e`
and `δ(v)² + ω < (1 - θ) / 2`. -/
theorem proximity_next_le_eight {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) (hμ : 0 < μ)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds)
    (hbound : proximity (scaledV x s μ) ^ 2 +
      omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
        (fun j ↦ scaledV x s μ j * ds j / s j) < (1 - θ) / 2) :
    proximity (scaledV (x + dx) (s + ds) ((1 - θ) * μ)) ≤
      Real.sqrt (1 - proximity (scaledV x s μ) ^ 2 -
          omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
            (fun j ↦ scaledV x s μ j * ds j / s j)) *
        (θ * Real.sqrt (Fintype.card n) + 8 * proximity (scaledV x s μ) ^ 2 +
          omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
            (fun j ↦ scaledV x s μ j * ds j / s j)) /
        (2 * Real.sqrt (1 - θ) *
          (2 * (1 - proximity (scaledV x s μ) ^ 2 -
              omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
                (fun j ↦ scaledV x s μ j * ds j / s j)) - (1 - θ))) := by
  let v := scaledV x s μ
  let dxS := fun i ↦ v i * dx i / x i
  let dsS := fun i ↦ v i * ds i / s i
  let vPlus := scaledV (x + dx) (s + ds) ((1 - θ) * μ)
  let S := 1 - proximity v ^ 2 - omegaVal dxS dsS
  let a := Real.sqrt (S / (1 - θ))
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h2S_pos : 0 < 2 * S - (1 - θ) := by change 0 < 2 * (1 - _ - _) - _; linarith
  have hS_pos : 0 < S := by linarith
  have ha_gt : 1 / Real.sqrt 2 < a := by
    have hquot_gt : 1 / 2 < S / (1 - θ) := by rw [lt_div_iff₀ h1θ]; linarith
    have hinv_eq : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hinv_eq]; exact Real.sqrt_lt_sqrt (by positivity) hquot_gt
  obtain ⟨ha_pos, _, hda_pos⟩ := gt_inv_sqrt_two_imp ha_gt
  let c := a / (2 * a ^ 2 - 1)
  have hc_pos : 0 < c := div_pos ha_pos hda_pos
  have hpv_norm_le : vecNorm (pvVec vPlus) ≤ c * vecNorm ((1 : n → ℝ) - fun j ↦ vPlus j ^ 2) := by
    have hsq : vecNorm (pvVec vPlus) ^ 2 ≤
        (c * vecNorm ((1 : n → ℝ) - fun j ↦ vPlus j ^ 2)) ^ 2 := by
      rw [vecNorm_sq, mul_pow, vecNorm_sq, dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hvPlus_ge : a ≤ vPlus j := sqrt_le_nextScaledV hθ0 hθ1 hx hs hμ hv hstep hbound j
      obtain ⟨hvP_pos, _, hdvP_pos⟩ := gt_inv_sqrt_two_imp (ha_gt.trans_le hvPlus_ge)
      have hratio_le : vPlus j / (2 * vPlus j ^ 2 - 1) ≤ c :=
        div_two_mul_sq_sub_one_antitone ha_gt hvPlus_ge
      have hratio_nonneg : 0 ≤ vPlus j / (2 * vPlus j ^ 2 - 1) := div_nonneg hvP_pos.le hdvP_pos.le
      have hpv_eq : pvVec vPlus j = (vPlus j / (2 * vPlus j ^ 2 - 1)) * (1 - vPlus j ^ 2) := by
        rw [pvVec_apply]; ring
      rw [hpv_eq]; simp only [Pi.sub_apply, Pi.one_apply]
      have hcsq : (vPlus j / (2 * vPlus j ^ 2 - 1)) ^ 2 ≤ c ^ 2 :=
        sq_le_sq' (by linarith) hratio_le
      calc
        ((vPlus j / (2 * vPlus j ^ 2 - 1)) * (1 - vPlus j ^ 2)) *
            ((vPlus j / (2 * vPlus j ^ 2 - 1)) * (1 - vPlus j ^ 2))
            = (vPlus j / (2 * vPlus j ^ 2 - 1)) ^ 2 * ((1 - vPlus j ^ 2) * (1 - vPlus j ^ 2)) := by
              ring
        _ ≤ c ^ 2 * ((1 - vPlus j ^ 2) * (1 - vPlus j ^ 2)) :=
            mul_le_mul_of_nonneg_right hcsq (mul_self_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg hc_pos.le (vecNorm_nonneg _))
  have hnorm_diff := vecNorm_one_sub_nextScaledV_sq_le hθ0 hθ1 hx hs hμ hv hstep hbound
  let N := θ * Real.sqrt (Fintype.card n) + 8 * proximity v ^ 2 + omegaVal dxS dsS
  have hstep1 : proximity vPlus ≤ (c / 2) * (N / (1 - θ)) := by
    rw [proximity_def]
    calc
      vecNorm (pvVec vPlus) / 2
          ≤ (c * vecNorm ((1 : n → ℝ) - fun j ↦ vPlus j ^ 2)) / 2 :=
            div_le_div_of_nonneg_right hpv_norm_le (by positivity)
      _ = (c / 2) * vecNorm ((1 : n → ℝ) - fun j ↦ vPlus j ^ 2) := by ring
      _ ≤ (c / 2) * (N / (1 - θ)) := mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
  have hsimp_rhs : (c / 2) * (N / (1 - θ)) =
      Real.sqrt S * N / (2 * Real.sqrt (1 - θ) * (2 * S - (1 - θ))) := by
    have ha_div : a = Real.sqrt S / Real.sqrt (1 - θ) := Real.sqrt_div hS_pos.le (1 - θ)
    have ha_sq : a ^ 2 = S / (1 - θ) := Real.sq_sqrt (div_nonneg hS_pos.le h1θ.le)
    have h1θ_ne : 1 - θ ≠ 0 := h1θ.ne'
    have hc_eq : c = (Real.sqrt S / Real.sqrt (1 - θ)) / ((2 * S - (1 - θ)) / (1 - θ)) := by
      change a / (2 * a ^ 2 - 1) = _; rw [ha_sq, ha_div]; congr 1; field_simp
    rw [hc_eq]
    have hsqrt_ne : Real.sqrt (1 - θ) ≠ 0 := (Real.sqrt_pos.mpr h1θ).ne'
    have h2S_ne : 2 * S - (1 - θ) ≠ 0 := h2S_pos.ne'
    field_simp
  exact hstep1.trans_eq hsimp_rhs

/-- Post-step proximity upper bound with coefficient `10` on `δ(v)²` when `v > (1 / √2) e`
and `δ(v)² + ω < (1 - θ) / 2`. -/
theorem proximity_next_le {A : Matrix m n ℝ} {x s : n → ℝ} {rB0 : m → ℝ} {rC0 : n → ℝ}
    {θ ν μ : ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) (hμ : 0 < μ)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hstep : IsNewtonStep A x s rB0 rC0 θ ν μ dx dy ds)
    (hbound : proximity (scaledV x s μ) ^ 2 +
      omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
        (fun j ↦ scaledV x s μ j * ds j / s j) < (1 - θ) / 2) :
    proximity (scaledV (x + dx) (s + ds) ((1 - θ) * μ)) ≤
      Real.sqrt (1 - proximity (scaledV x s μ) ^ 2 -
          omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
            (fun j ↦ scaledV x s μ j * ds j / s j)) *
        (θ * Real.sqrt (Fintype.card n) + 10 * proximity (scaledV x s μ) ^ 2 +
          omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
            (fun j ↦ scaledV x s μ j * ds j / s j)) /
        (2 * Real.sqrt (1 - θ) *
          (2 * (1 - proximity (scaledV x s μ) ^ 2 -
              omegaVal (fun j ↦ scaledV x s μ j * dx j / x j)
                (fun j ↦ scaledV x s μ j * ds j / s j)) - (1 - θ))) := by
  refine (proximity_next_le_eight hθ0 hθ1 hx hs hμ hv hstep hbound).trans ?_
  let v := scaledV x s μ
  let dxS := fun i ↦ v i * dx i / x i
  let dsS := fun i ↦ v i * ds i / s i
  let S := 1 - proximity v ^ 2 - omegaVal dxS dsS
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h2S_pos : 0 < 2 * S - (1 - θ) := by change 0 < 2 * (1 - _ - _) - _; linarith
  have hden_pos : 0 < 2 * Real.sqrt (1 - θ) * (2 * S - (1 - θ)) :=
    mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr h1θ)) h2S_pos
  have hp_sq : 0 ≤ proximity v ^ 2 := sq_nonneg (proximity v)
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg S)

end FeasibilityAndProximityBounds

section Witnesses

/-- Unconditional non-degenerate `Fin 2` witness inhabiting the full-row-rank, strict
feasibility, proximity-neighbourhood, and post-step positivity hypotheses of Section 3 and
Section 4.1. -/
theorem exists_newtonStep_and_proximity_witness_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x s : Fin 2 → ℝ) (rB0 rC0 : Fin 2 → ℝ) (θ ν μ : ℝ),
      A.HasFullRowRank ∧
        0 < θ ∧ θ < 1 ∧ 0 < ν ∧ 0 < μ ∧
        (∀ j, 0 < x j ∧ 0 < s j) ∧
        (∀ j, 1 / Real.sqrt 2 < scaledV x s μ j) ∧
        proximity (scaledV x s μ) ^ 2 +
          omegaVal (fun j ↦ scaledV x s μ j * (newtonStep A x s rB0 rC0 θ ν μ).1 j / x j)
            (fun j ↦ scaledV x s μ j * (newtonStep A x s rB0 rC0 θ ν μ).2.2 j / s j) <
          (1 - θ) / 2 ∧
        (∀ j, 0 < (fullNewtonIterate A x 0 s rB0 rC0 θ ν μ).1 j ∧
          0 < (fullNewtonIterate A x 0 s rB0 rC0 θ ν μ).2.2 j) := by
  have hA : (1 : Matrix (Fin 2) (Fin 2) ℝ).HasFullRowRank :=
    Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun z ↦ ⟨z, Matrix.one_mulVec z⟩
  have hx : ∀ _ : Fin 2, (0 : ℝ) < 2 := fun _ ↦ by norm_num
  have hv : scaledV (fun _ : Fin 2 ↦ (2 : ℝ)) (fun _ ↦ 2) 4 = 1 := by
    ext j; simp only [scaledV_apply, Pi.one_apply]; norm_num
  have hstep_eq : newtonStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ ↦ 2) (fun _ ↦ 2) 0 0 (1 / 88) 1 4 = (0, 0, 0) :=
    newtonStep_eq_of_isNewtonStep hA hx hx (by norm_num)
      ((isNewtonStep_iff).mpr ⟨by simp, by simp, fun j ↦ by simp [hv]⟩)
  refine ⟨1, fun _ ↦ 2, fun _ ↦ 2, 0, 0, 1 / 88, 1, 4, hA, by norm_num, by norm_num,
    by norm_num, by norm_num, fun j ↦ ⟨hx j, hx j⟩, fun j ↦ ?_, ?_, fun j ↦ ?_⟩
  · rw [hv, Pi.one_apply, div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · simp only [hv, proximity_one, hstep_eq, Pi.zero_apply, mul_zero, zero_div]
    have homega : omegaVal (0 : Fin 2 → ℝ) 0 = 0 := by simp [omegaVal_def, vecNorm_zero]
    change (0 : ℝ) ^ 2 + omegaVal (0 : Fin 2 → ℝ) 0 < (1 - (1 / 88 : ℝ)) / 2
    rw [homega]; norm_num
  · rw [fullNewtonIterate_fst, fullNewtonIterate_snd_snd, hstep_eq]; simp

end Witnesses

end Papers.arxiv_2102_07223
