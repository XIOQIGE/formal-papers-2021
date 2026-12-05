module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis, Fulvio Forni,
   "Polyhedral Lyapunov Functions with Fixed Complexity", arXiv:2103.03613 (v1),
   https://arxiv.org/abs/2103.03613. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Papers.arxiv_2103_03613.Contraction
public import Papers.arxiv_2103_03613.Prelims

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 4 (Part I): Rate Existence, Linearized Rate Step, and Optimal BFS

Formalizes the LP foundations of Section 4 of Kousoulidis and Forni, *Polyhedral Lyapunov
Functions with Fixed Complexity* (`arXiv:2103.03613v1`), under standard Lean axioms (see
`AlgorithmInit` for `` vertex initialization and `Algorithm` for sensitivity
Jacobians and iterative verification):

1. **Entrywise matrix $\ell_1$ norm and openness of `(A2)`**: `matrixL1Norm`, openness of
   `HasZeroMemInterior`, and quantitative `matrixL1Norm`-ball persistence around any `V` with
   `0 ∈ int(vPolyhedron V)`.
2. **Contraction-rate existence and linearized rate step**: finite-rate feasibility and downward
   rate monotonicity under `HasZeroMemInterior V`, together with `IsLinearizedRateStep` and its
   exact quadratic perturbation residual `A (V + δV) - (V + δV)(M + δM) = -(δV δM)`.
3. **Standard-form LP transformation and optimal BFS attainment**: `sfMat`, `sfRhs`, `sfCost`,
   exact equivalence with Metzler contraction feasibility, dual full-row-rank (`vecMul`)
   injectivity under `HasZeroMemInterior V`, `IsBasicFeasibleSol`, the fundamental LP attainment
   theorem `exists_isBasicFeasibleSol_of_isPrimalOptimal`, and unconditional optimal BFS
   attainment achieving `sfCost m ⬝ᵥ xBFS = contractingGap V A`.

## Main declarations

- `matrixL1Norm`, `isOpen_setOf_hasZeroMemInterior`, `exists_pos_forall_hasZeroMemInterior_add`.
- `exists_isContractingMatrix_of_hasZeroMemInterior`, `exists_isContractingMatrix_of_le`,
  `IsLinearizedRateStep`, `isLinearizedRateStep_zero`, `bilinear_residual_of_isLinearizedRateStep`.
- `SfRow`, `SfCol`, `sfMat`, `sfRhs`, `sfCost`, `sfVec`, `sfExtractM`, `sfExtractEta`,
  `isPrimalFeasible_sf_iff`, `isContractingMatrix_iff_exists_sfFeasible`, `injective_vecMul_sfMat`,
  `IsBasicFeasibleSol`, `basisMatrix`, `basicPart`, `extendBasic`,
  `exists_isBasicFeasibleSol_of_isPrimalOptimal`, `exists_optimal_bfs_sf_of_hasZeroMemInterior`.

## Source correspondence

- `paper.tex` (`arXiv:2103.03613v1`),
  Section ``:
  - ``: `exists_isContractingMatrix_of_hasZeroMemInterior`,
    `exists_isContractingMatrix_of_le`.
  - ``: `IsLinearizedRateStep`, `bilinear_residual_of_isLinearizedRateStep`,
    `exists_pos_forall_hasZeroMemInterior_add`.
  - ``, ``:
    `sfMat`, `sfRhs`, `sfCost`, `isContractingMatrix_iff_exists_sfFeasible`,
    `IsBasicFeasibleSol`, `exists_isBasicFeasibleSol_of_isPrimalOptimal`,
    `exists_optimal_bfs_sf_of_hasZeroMemInterior`.

## Formalization Notes

None. (See `AlgorithmInit` and `README.md#formalization-notes` for ``.)
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Kronecker Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2103_03613

/-! ### 1. Matrix Entrywise $\ell_1$ Norm and Openness of `HasZeroMemInterior` -/

section L1NormAndOpenness

/-- Entrywise `ℓ₁` norm `∑ i j, |X i j|` on `Matrix (Fin n) (Fin m) ℝ`. -/
def matrixL1Norm {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, |X i j|

/-- Definitional unfolding of `matrixL1Norm`. -/
theorem matrixL1Norm_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    matrixL1Norm X = ∑ i : Fin n, ∑ j : Fin m, |X i j| :=
  rfl

/-- Nonnegativity of `matrixL1Norm`. -/
theorem matrixL1Norm_nonneg {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ matrixL1Norm X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Each entry magnitude `|X i j|` is bounded above by `matrixL1Norm X`. -/
theorem abs_apply_le_matrixL1Norm {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n)
    (j : Fin m) : |X i j| ≤ matrixL1Norm X :=
  (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (X i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
      abs_nonneg (X i' j')) (Finset.mem_univ i))

/-- Characterization of `matrixL1Norm X = 0`. -/
@[simp, grind =]
theorem matrixL1Norm_eq_zero_iff {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} :
    matrixL1Norm X = 0 ↔ X = 0 :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ abs_nonpos_iff.mp (h ▸ abs_apply_le_matrixL1Norm X i j),
   fun h ↦ by subst h; simp [matrixL1Norm]⟩

/-- The `ℓ₁` norm of the zero matrix vanishes. -/
@[simp]
theorem matrixL1Norm_zero {n m : ℕ} : matrixL1Norm (0 : Matrix (Fin n) (Fin m) ℝ) = 0 :=
  matrixL1Norm_eq_zero_iff.mpr rfl

/-- Triangle inequality for `matrixL1Norm`. -/
theorem matrixL1Norm_add_le {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) ℝ) :
    matrixL1Norm (X + Y) ≤ matrixL1Norm X + matrixL1Norm Y := by
  simp only [matrixL1Norm, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_add_le (X i j) (Y i j)

/-- Sign invariance of `matrixL1Norm`. -/
@[simp]
theorem matrixL1Norm_neg {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    matrixL1Norm (-X) = matrixL1Norm X := by
  simp [matrixL1Norm]

/-- Positive homogeneity of `matrixL1Norm`. -/
theorem matrixL1Norm_smul {n m : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    matrixL1Norm (c • X) = |c| * matrixL1Norm X := by
  simp only [matrixL1Norm, Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

/-- Submultiplicativity `matrixL1Norm (X * Y) ≤ matrixL1Norm X * matrixL1Norm Y`. -/
theorem matrixL1Norm_mul_le {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin k) (Fin m) ℝ) :
    matrixL1Norm (X * Y) ≤ matrixL1Norm X * matrixL1Norm Y := by
  have h1 : matrixL1Norm (X * Y) ≤ ∑ i, ∑ j, ∑ r, |X i r| * |Y r j| :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      simpa only [Matrix.mul_apply, abs_mul] using
        Finset.abs_sum_le_sum_abs (fun r ↦ X i r * Y r j) Finset.univ
  have h2 : (∑ i : Fin n, ∑ j : Fin m, ∑ r : Fin k, |X i r| * |Y r j|) =
      ∑ r : Fin k, (∑ i : Fin n, |X i r|) * (∑ j : Fin m, |Y r j|) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have h3 : (∑ r : Fin k, (∑ i, |X i r|) * (∑ j, |Y r j|)) ≤ matrixL1Norm X * matrixL1Norm Y := by
    calc (∑ r : Fin k, (∑ i, |X i r|) * (∑ j, |Y r j|))
        ≤ ∑ r : Fin k, (∑ i, |X i r|) * matrixL1Norm Y := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun r' ↦ ∑ j : Fin m, |Y r' j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r))
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = matrixL1Norm X * matrixL1Norm Y := by
          rw [← Finset.sum_mul]; congr 1; exact Finset.sum_comm
  exact h1.trans (h2 ▸ h3)

/-- Continuity of `matrixL1Norm` in the product topology on matrices. -/
theorem continuous_matrixL1Norm {n m : ℕ} : Continuous (matrixL1Norm (n := n) (m := m)) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
    continuous_abs.comp (continuous_apply_apply _ _)

/-- Standing assumption `HasZeroMemInterior V` (`0 ∈ int(vPolyhedron V)`) is open in `V`. -/
theorem isOpen_setOf_hasZeroMemInterior {n m : ℕ} :
    IsOpen {V : Matrix (Fin n) (Fin m) ℝ | HasZeroMemInterior V} := by
  rw [isOpen_iff_mem_nhds]; intro V₀ hV₀
  have hne : Nonempty (Fin m) := hV₀.nonempty_cols
  obtain ⟨p₀, hp₀_pos, -, hp₀_zero⟩ := hV₀.exists_pos_sum_eq_one_mulVec_eq_zero
  choose u hu using fun j : Fin n ↦ hV₀.surjective_mulVec (Pi.single j 1)
  let U : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ u j i
  have hV₀U : V₀ * U = 1 := by
    ext a b; simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Pi.single_apply, eq_comm] using (congrFun (hu b) a).symm
  let pMap : Matrix (Fin n) (Fin m) ℝ → Fin m → ℝ := fun V ↦ p₀ - U *ᵥ ((V * U)⁻¹ *ᵥ (V *ᵥ p₀))
  have hdet_cont : Continuous (fun V : Matrix (Fin n) (Fin m) ℝ ↦ (V * U).det) :=
    (continuous_id.matrix_mul continuous_const).matrix_det
  have hp_contAt : ContinuousAt pMap V₀ := by
    have hinvAt : ContinuousAt (fun V : Matrix (Fin n) (Fin m) ℝ ↦ (V * U)⁻¹) V₀ := by
      simp_rw [show ∀ W : Matrix (Fin n) (Fin n) ℝ, W⁻¹ = W.det⁻¹ • W.adjugate from
        fun W ↦ by rw [Matrix.inv_def]; simp]
      exact (hdet_cont.continuousAt.inv₀ (by simp [hV₀U])).smul
        (continuous_id.matrix_mul continuous_const).matrix_adjugate.continuousAt
    exact continuousAt_const.sub ((continuous_const.matrix_mulVec continuous_id).continuousAt.comp
      ((continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp
        (hinvAt.prodMk (continuous_id.matrix_mulVec continuous_const).continuousAt)))
  filter_upwards [(isOpen_ne_fun hdet_cont
      (continuous_const : Continuous fun _ : Matrix (Fin n) (Fin m) ℝ ↦ (0 : ℝ))).mem_nhds
      (by simp [hV₀U]),
    Filter.eventually_all.mpr fun j : Fin m ↦
      (continuous_apply j |>.continuousAt.comp hp_contAt).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by
          have h0 : pMap V₀ j = p₀ j := by
            dsimp [pMap]; rw [hp₀_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]; simp
          simpa [h0] using hp₀_pos j))] with V hV_det hV_pos
  rw [hasZeroMemInterior_iff_nonempty_and_surjective_and_exists_pos]
  have hV_unit : (V * U) * (V * U)⁻¹ = 1 := Matrix.mul_nonsing_inv (V * U) (Ne.isUnit hV_det)
  refine ⟨hne, fun y ↦ ⟨(U * (V * U)⁻¹) *ᵥ y, ?_⟩, ⟨pMap V, hV_pos, ?_⟩⟩
  · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hV_unit, Matrix.one_mulVec]
  · simp only [pMap, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hV_unit,
      Matrix.one_mul, sub_self]

/-- Any `V` satisfying `HasZeroMemInterior V` retains `HasZeroMemInterior (V + δV)` for all
perturbations `δV` in a sufficiently small `matrixL1Norm`-ball. -/
theorem exists_pos_forall_hasZeroMemInterior_add {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    ∃ ε > 0, ∀ δV : Matrix (Fin n) (Fin m) ℝ,
      matrixL1Norm δV ≤ ε → HasZeroMemInterior (V + δV) := by
  let toMat : (Fin m × Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ := fun v ↦ Matrix.of fun i j ↦ v (j, i)
  have htoMat_vec : ∀ W : Matrix (Fin n) (Fin m) ℝ, toMat W.vec = W :=
    fun _ ↦ Matrix.ext fun _ _ ↦ rfl
  have hmem : V.vec ∈ toMat ⁻¹' {W | HasZeroMemInterior W} := by
    change HasZeroMemInterior (toMat V.vec); rwa [htoMat_vec V]
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (isOpen_setOf_hasZeroMemInterior.preimage
    (continuous_matrix fun i j ↦ continuous_apply (j, i))) V.vec hmem
  refine ⟨r / 2, half_pos hr_pos, fun δV hδV ↦ ?_⟩
  have hmem' := hr_ball (show (V + δV).vec ∈ Metric.ball V.vec r by
    rw [Metric.mem_ball, dist_eq_norm, ← Matrix.vec_sub, add_sub_cancel_left, pi_norm_lt_iff hr_pos]
    rintro ⟨j, i⟩
    exact ((abs_apply_le_matrixL1Norm δV i j).trans hδV).trans_lt (half_lt_self hr_pos))
  change toMat (V + δV).vec ∈ {W | HasZeroMemInterior W} at hmem'
  rwa [htoMat_vec (V + δV)] at hmem'

end L1NormAndOpenness

/-! ### 2. Contraction-Rate Existence and Linearized Rate Step -/

section RateExistenceAndLP2

/-- Under `HasZeroMemInterior V`, every `A : Matrix (Fin n) (Fin n) ℝ` admits some finite rate
`η` and Metzler matrix `M` satisfying `IsContractingMatrix V A η M`. -/
theorem exists_isContractingMatrix_of_hasZeroMemInterior {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (η : ℝ) (M : Matrix (Fin m) (Fin m) ℝ), IsContractingMatrix V A η M := by
  have hne : Nonempty (Fin m) := hV.nonempty_cols
  choose pb hpb using fun j : Fin m ↦ hV.surjective_mulVec (A *ᵥ (colVec V j).ofLp)
  let Mb : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ pb j i
  obtain ⟨pPlus, hp_pos, hp_sum, hp_zero⟩ := hV.exists_pos_sum_eq_one_mulVec_eq_zero
  let c : ℝ := ∑ i : Fin m, ∑ j : Fin m, max 0 (-Mb i j) / pPlus i
  let Mc : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ Mb i j + c * pPlus i
  have hMc_nonneg : ∀ i j : Fin m, 0 ≤ Mc i j := fun i j ↦ by
    have hle : max 0 (-Mb i j) / pPlus i ≤ c :=
      (Finset.single_le_sum (f := fun j' : Fin m ↦ max 0 (-Mb i j') / pPlus i)
        (fun j' _ ↦ div_nonneg (le_max_left _ _) (hp_pos i).le)
        (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i' : Fin m ↦ ∑ j' : Fin m, max 0 (-Mb i' j') / pPlus i')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ div_nonneg (le_max_left _ _) (hp_pos i').le)
        (Finset.mem_univ i))
    have hmul := mul_le_mul_of_nonneg_right hle (hp_pos i).le
    rw [div_mul_cancel₀ _ (hp_pos i).ne'] at hmul
    change 0 ≤ Mb i j + c * pPlus i; linarith [le_max_right (0 : ℝ) (-Mb i j)]
  let smax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ ∑ i : Fin m, Mc i j)
  let M : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ Mc i j + (smax - ∑ k : Fin m, Mc k j) * pPlus i
  refine ⟨-smax, M, fun j ↦ ?_, ?_, fun i j _ ↦ ?_⟩
  · simp [M, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum]
  · ext r j
    have hmul : (V * M) r j = (V * Mb) r j + (c + (smax - ∑ k, Mc k j)) * (V *ᵥ pPlus) r := by
      calc (V * M) r j = ∑ x : Fin m, V r x * (Mb x j + (c + (smax - ∑ k, Mc k j)) * pPlus x) := by
            rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun x _ ↦ by dsimp [M, Mc]; ring
        _ = (V * Mb) r j + (c + (smax - ∑ k, Mc k j)) * (V *ᵥ pPlus) r := by
            simp only [mul_add, Finset.sum_add_distrib, Matrix.mul_apply, Matrix.mulVec,
              dotProduct, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hmul, hp_zero, Pi.zero_apply, mul_zero, add_zero,
      show (V * Mb) r j = (V *ᵥ pb j) r by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Mb],
      hpb j]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · exact add_nonneg (hMc_nonneg i j) (mul_nonneg (sub_nonneg.mpr
      (Finset.le_sup' (fun j' : Fin m ↦ ∑ k, Mc k j') (Finset.mem_univ j))) (hp_pos i).le)

/-- Downward monotonicity of feasible contraction rates: under `HasZeroMemInterior V`, any
certified rate `ηStar` implies existence of a Metzler certificate for every `η ≤ ηStar`. -/
theorem exists_isContractingMatrix_of_le {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A : Matrix (Fin n) (Fin n) ℝ} {ηStar η : ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsContractingMatrix V A ηStar M) (hle : η ≤ ηStar) :
    ∃ M' : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M' :=
  hM.exists_isContractingMatrix_of_le hV hle

/-- Tangent-space rate-improvement LP predicate for variations `(δη, δV, δM)` around `(V, M)`
with `ℓ₁` trust-region radius `ε`. -/
def IsLinearizedRateStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (ε δη : ℝ)
    (δV : Matrix (Fin n) (Fin m) ℝ) (δM : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ j : Fin m, ∑ i : Fin m, δM i j = -δη) ∧ A * δV = δV * M + V * δM ∧
    (M + δM).IsMetzler ∧ matrixL1Norm δV ≤ ε ∧ matrixL1Norm δM ≤ ε

/-- Definitional unfolding of `IsLinearizedRateStep`. -/
theorem isLinearizedRateStep_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (ε δη : ℝ)
    (δV : Matrix (Fin n) (Fin m) ℝ) (δM : Matrix (Fin m) (Fin m) ℝ) :
    IsLinearizedRateStep A V M ε δη δV δM = ((∀ j : Fin m, ∑ i : Fin m, δM i j = -δη) ∧
      A * δV = δV * M + V * δM ∧ (M + δM).IsMetzler ∧
      matrixL1Norm δV ≤ ε ∧ matrixL1Norm δM ≤ ε) :=
  rfl

/-- Characterization of `IsLinearizedRateStep`. -/
@[simp, grind =]
theorem isLinearizedRateStep_iff {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {ε δη : ℝ}
    {δV : Matrix (Fin n) (Fin m) ℝ} {δM : Matrix (Fin m) (Fin m) ℝ} :
    IsLinearizedRateStep A V M ε δη δV δM ↔ (∀ j : Fin m, ∑ i : Fin m, δM i j = -δη) ∧
      A * δV = δV * M + V * δM ∧ (M + δM).IsMetzler ∧
      matrixL1Norm δV ≤ ε ∧ matrixL1Norm δM ≤ ε :=
  Iff.rfl

/-- The zero perturbation `(0, 0, 0)` is always feasible for `IsLinearizedRateStep` whenever
`M.IsMetzler` and `0 ≤ ε`. -/
theorem isLinearizedRateStep_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsMetzler)
    {ε : ℝ} (hε : 0 ≤ ε) : IsLinearizedRateStep A V M ε 0 0 0 := by
  refine ⟨fun _ ↦ by simp, by simp, by simpa using hM, ?_, ?_⟩ <;> simpa [matrixL1Norm] using hε

/-- Exact bilinear residual identity along a linearized rate step: `(M + δM)` has column sums
`-(η + δη)`, remains Metzler, and `A * (V + δV) - (V + δV) * (M + δM) = -(δV * δM)` with `ℓ₁`
norm bounded by `ε ^ 2`. -/
theorem bilinear_residual_of_isLinearizedRateStep {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsContractingMatrix V A η M) {ε δη : ℝ} (hε : 0 ≤ ε)
    {δV : Matrix (Fin n) (Fin m) ℝ} {δM : Matrix (Fin m) (Fin m) ℝ}
    (hstep : IsLinearizedRateStep A V M ε δη δV δM) :
    (∀ j : Fin m, ∑ i : Fin m, (M + δM) i j = -(η + δη)) ∧ (M + δM).IsMetzler ∧
      A * (V + δV) - (V + δV) * (M + δM) = -(δV * δM) ∧
      matrixL1Norm (A * (V + δV) - (V + δV) * (M + δM)) ≤ ε ^ 2 := by
  have hres : A * (V + δV) - (V + δV) * (M + δM) = -(δV * δM) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hM.mul_eq, hstep.2.1]; abel
  refine ⟨fun j ↦ by simp [Finset.sum_add_distrib, hM.colSum_eq j, hstep.1 j]; ring,
    hstep.2.2.1, hres, ?_⟩
  rw [hres, matrixL1Norm_neg, sq]; exact (matrixL1Norm_mul_le δV δM).trans
    (mul_le_mul hstep.2.2.2.1 hstep.2.2.2.2 (matrixL1Norm_nonneg δM) hε)

end RateExistenceAndLP2

/-! ### 3. Standard-Form LP and Optimal BFS Attainment -/

section StandardFormAndBFS

/-- Row index type `(Fin m × Fin n) ⊕ Fin m` of the standard-form contraction LP matrix. -/
abbrev SfRow (n m : ℕ) := (Fin m × Fin n) ⊕ Fin m

/-- Column index type `(Fin m × Fin m) ⊕ Fin 3` of the standard-form contraction LP variables
`(vec(P), -δ, η₊, η₋)`. -/
abbrev SfCol (m : ℕ) := (Fin m × Fin m) ⊕ Fin 3

/-- Standard-form constraint matrix `Â(V)` encoding `V * (P - δ I) = A * V` and
`1ᵀ (P - δ I) + (η₊ - η₋) 1ᵀ = 0`. -/
def sfMat {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) : Matrix (SfRow n m) (SfCol m) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl (j, i), .inl (j', i') => if j = j' then V i i' else 0
    | .inl (j, i), .inr 0 => -V i j | .inl _, .inr 1 => 0 | .inl _, .inr 2 => 0
    | .inr j, .inl (j', _) => if j = j' then 1 else 0
    | .inr _, .inr 0 => -1 | .inr _, .inr 1 => 1 | .inr _, .inr 2 => -1

/-- Upper-left block of `sfMat V` equals `1 ⊗ₖ V`. -/
@[simp, grind =]
theorem sfMat_inl_inl {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (r : Fin m × Fin n) (c : Fin m × Fin m) :
    sfMat V (.inl r) (.inl c) = ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ V) r c := by
  simp [sfMat, Matrix.one_apply]

/-- Lower-left block of `sfMat V` equals `1 ⊗ₖ 1₁ₓₘ`. -/
@[simp, grind =]
theorem sfMat_inr_inl {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m)
    (c : Fin m × Fin m) :
    sfMat V (.inr j) (.inl c) = ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ
      Matrix.of (fun (_ : Fin 1) (_ : Fin m) ↦ (1 : ℝ))) (j, 0) c := by
  simp [sfMat, Matrix.one_apply]

/-- Entrywise evaluation of the upper-left block of `sfMat V`. -/
theorem sfMat_inl_inl_apply {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j j' : Fin m)
    (i : Fin n) (i' : Fin m) :
    sfMat V (.inl (j, i)) (.inl (j', i')) = if j = j' then V i i' else 0 :=
  rfl

/-- Entrywise evaluation of the lower-left block of `sfMat V`. -/
theorem sfMat_inr_inl_apply {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j j' i' : Fin m) :
    sfMat V (.inr j) (.inl (j', i')) = if j = j' then 1 else 0 :=
  rfl

/-- Entry of `sfMat V` on upper rows and `-δ` column. -/
@[simp, grind =]
theorem sfMat_inl_inr_zero {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (i : Fin n) :
    sfMat V (.inl (j, i)) (.inr 0) = -V i j :=
  rfl

/-- Entry of `sfMat V` on upper rows and `η₊` column vanishes. -/
@[simp, grind =]
theorem sfMat_inl_inr_one {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (i : Fin n) :
    sfMat V (.inl (j, i)) (.inr 1) = 0 :=
  rfl

/-- Entry of `sfMat V` on upper rows and `η₋` column vanishes. -/
@[simp, grind =]
theorem sfMat_inl_inr_two {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (i : Fin n) :
    sfMat V (.inl (j, i)) (.inr 2) = 0 :=
  rfl

/-- Entry of `sfMat V` on lower rows and `-δ` column equals `-1`. -/
@[simp, grind =]
theorem sfMat_inr_inr_zero {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    sfMat V (.inr j) (.inr 0) = -1 :=
  rfl

/-- Entry of `sfMat V` on lower rows and `η₊` column equals `1`. -/
@[simp, grind =]
theorem sfMat_inr_inr_one {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    sfMat V (.inr j) (.inr 1) = 1 :=
  rfl

/-- Entry of `sfMat V` on lower rows and `η₋` column equals `-1`. -/
@[simp, grind =]
theorem sfMat_inr_inr_two {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    sfMat V (.inr j) (.inr 2) = -1 :=
  rfl

/-- Right-hand side vector `b̂(A, V)` of the standard-form contraction LP (`vec(A * V)` stacked
above `0`). -/
def sfRhs {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin m) ℝ) :
    SfRow n m → ℝ | .inl r => (A * V).vec r | .inr _ => 0

/-- Evaluation of `sfRhs` on the upper block. -/
@[simp, grind =]
theorem sfRhs_inl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (r : Fin m × Fin n) : sfRhs A V (.inl r) = (A * V).vec r :=
  rfl

/-- Evaluation of `sfRhs` on the lower column-sum block. -/
@[simp, grind =]
theorem sfRhs_inr {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) : sfRhs A V (.inr j) = 0 :=
  rfl

/-- Standard-form cost vector `ĉ` selecting `η = η₊ - η₋` via `sfCost m ⬝ᵥ x`. -/
def sfCost (m : ℕ) : SfCol m → ℝ
  | .inl _ => 0 | .inr 0 => 0 | .inr 1 => 1 | .inr 2 => -1

/-- Cost entry on `P`-variables vanishes. -/
@[simp, grind =]
theorem sfCost_inl (m : ℕ) (c : Fin m × Fin m) : sfCost m (.inl c) = 0 :=
  rfl

/-- Cost entry on `-δ` vanishes. -/
@[simp, grind =]
theorem sfCost_inr_zero (m : ℕ) : sfCost m (.inr 0) = 0 :=
  rfl

/-- Cost entry on `η₊` equals `1`. -/
@[simp, grind =]
theorem sfCost_inr_one (m : ℕ) : sfCost m (.inr 1) = 1 :=
  rfl

/-- Cost entry on `η₋` equals `-1`. -/
@[simp, grind =]
theorem sfCost_inr_two (m : ℕ) : sfCost m (.inr 2) = -1 :=
  rfl

/-- Pack `(P, negDelta, etaPos, etaNeg)` into a standard-form variable vector `SfCol m → ℝ`. -/
def sfVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (negDelta etaPos etaNeg : ℝ) : SfCol m → ℝ
  | .inl ji => P.vec ji | .inr 0 => negDelta | .inr 1 => etaPos | .inr 2 => etaNeg

/-- Extract the nonnegative matrix `P` from a standard-form vector `x : SfCol m → ℝ`. -/
def sfExtractP {m : ℕ} (x : SfCol m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ x (.inl (j, i))

/-- Entrywise evaluation of `sfExtractP`. -/
theorem sfExtractP_apply {m : ℕ} (x : SfCol m → ℝ) (i j : Fin m) :
    sfExtractP x i j = x (.inl (j, i)) :=
  rfl

/-- Extract `-δ` from a standard-form vector `x : SfCol m → ℝ`. -/
def sfExtractNegDelta {m : ℕ} (x : SfCol m → ℝ) : ℝ :=
  x (.inr 0)

/-- Definitional unfolding of `sfExtractNegDelta`. -/
theorem sfExtractNegDelta_def {m : ℕ} (x : SfCol m → ℝ) :
    sfExtractNegDelta x = x (.inr 0) :=
  rfl

/-- Extract `η₊` from a standard-form vector `x : SfCol m → ℝ`. -/
def sfExtractEtaPos {m : ℕ} (x : SfCol m → ℝ) : ℝ :=
  x (.inr 1)

/-- Definitional unfolding of `sfExtractEtaPos`. -/
theorem sfExtractEtaPos_def {m : ℕ} (x : SfCol m → ℝ) :
    sfExtractEtaPos x = x (.inr 1) :=
  rfl

/-- Extract `η₋` from a standard-form vector `x : SfCol m → ℝ`. -/
def sfExtractEtaNeg {m : ℕ} (x : SfCol m → ℝ) : ℝ :=
  x (.inr 2)

/-- Definitional unfolding of `sfExtractEtaNeg`. -/
theorem sfExtractEtaNeg_def {m : ℕ} (x : SfCol m → ℝ) :
    sfExtractEtaNeg x = x (.inr 2) :=
  rfl

/-- Reconstruct `M = P + (-negDelta) • 1` from a standard-form vector `x`. -/
def sfExtractM {m : ℕ} (x : SfCol m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  sfExtractP x + (-sfExtractNegDelta x) • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Definitional unfolding of `sfExtractM`. -/
theorem sfExtractM_def {m : ℕ} (x : SfCol m → ℝ) :
    sfExtractM x = sfExtractP x + (-sfExtractNegDelta x) • (1 : Matrix (Fin m) (Fin m) ℝ) :=
  rfl

/-- Extracting `M` from `0` vanishes. -/
@[simp]
theorem sfExtractM_zero {m : ℕ} : sfExtractM (0 : SfCol m → ℝ) = 0 := by
  ext i j; simp [sfExtractM, sfExtractP, sfExtractNegDelta]

/-- Off-diagonal entrywise evaluation of `sfExtractM`. -/
@[simp, grind =]
theorem sfExtractM_apply_ne {m : ℕ} (x : SfCol m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    sfExtractM x i j = x (.inl (j, i)) := by
  simp [sfExtractM, sfExtractP, hij]

/-- Diagonal entrywise evaluation of `sfExtractM`. -/
@[simp, grind =]
theorem sfExtractM_apply_self {m : ℕ} (x : SfCol m → ℝ) (i : Fin m) :
    sfExtractM x i i = x (.inl (i, i)) - x (.inr 0) := by
  simp [sfExtractM, sfExtractP, sfExtractNegDelta, sub_eq_add_neg]

/-- Reconstruct `η = η₊ - η₋` from a standard-form vector `x`. -/
def sfExtractEta {m : ℕ} (x : SfCol m → ℝ) : ℝ :=
  sfExtractEtaPos x - sfExtractEtaNeg x

/-- Definitional unfolding of `sfExtractEta`. -/
theorem sfExtractEta_def {m : ℕ} (x : SfCol m → ℝ) :
    sfExtractEta x = sfExtractEtaPos x - sfExtractEtaNeg x :=
  rfl

/-- Extracting `η` from `0` vanishes. -/
@[simp]
theorem sfExtractEta_zero {m : ℕ} : sfExtractEta (0 : SfCol m → ℝ) = 0 := by
  simp [sfExtractEta, sfExtractEtaPos, sfExtractEtaNeg]

/-- Extracting `P` from `sfVec` recovers `P`. -/
@[simp]
theorem sfExtractP_sfVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (nd ep en : ℝ) :
    sfExtractP (sfVec P nd ep en) = P := by
  ext i j; rfl

/-- Extracting `-δ` from `sfVec` recovers `nd`. -/
@[simp]
theorem sfExtractNegDelta_sfVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (nd ep en : ℝ) :
    sfExtractNegDelta (sfVec P nd ep en) = nd :=
  rfl

/-- Extracting `η₊` from `sfVec` recovers `ep`. -/
@[simp]
theorem sfExtractEtaPos_sfVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (nd ep en : ℝ) :
    sfExtractEtaPos (sfVec P nd ep en) = ep :=
  rfl

/-- Extracting `η₋` from `sfVec` recovers `en`. -/
@[simp]
theorem sfExtractEtaNeg_sfVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (nd ep en : ℝ) :
    sfExtractEtaNeg (sfVec P nd ep en) = en :=
  rfl

/-- Extracting `M` from `sfVec` yields `P + (-nd) • 1`. -/
@[simp]
theorem sfExtractM_sfVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (nd ep en : ℝ) :
    sfExtractM (sfVec P nd ep en) = P + (-nd) • (1 : Matrix (Fin m) (Fin m) ℝ) :=
  rfl

/-- Extracting `η` from `sfVec` yields `ep - en`. -/
@[simp]
theorem sfExtractEta_sfVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (nd ep en : ℝ) :
    sfExtractEta (sfVec P nd ep en) = ep - en :=
  rfl

/-- The dot product `sfCost m ⬝ᵥ x` equals `sfExtractEta x`. -/
@[simp, grind =]
theorem sfCost_dotProduct {m : ℕ} (x : SfCol m → ℝ) :
    sfCost m ⬝ᵥ x = sfExtractEta x := by
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, sfCost_inl, zero_mul,
    Finset.sum_const_zero, zero_add, sfCost_inr_zero, sfCost_inr_one, sfCost_inr_two,
    one_mul, neg_mul, sfExtractEta, sfExtractEtaPos, sfExtractEtaNeg]; ring

/-- Action of `sfMat V` on upper rows yields `(V * sfExtractM x).vec r`. -/
@[simp]
theorem sfMat_mulVec_inl {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (x : SfCol m → ℝ)
    (r : Fin m × Fin n) : (sfMat V *ᵥ x) (.inl r) = (V * sfExtractM x).vec r := by
  rcases r with ⟨j, i⟩
  have h1 : (∑ p : Fin m × Fin m, (if j = p.1 then V i p.2 else 0) * x (.inl p)) =
      ∑ i' : Fin m, V i i' * x (.inl (j, i')) := by rw [Fintype.sum_prod_type]; simp [ite_mul]
  have h2 : (V * sfExtractM x).vec (j, i) =
      (∑ i' : Fin m, V i i' * x (.inl (j, i'))) - V i j * x (.inr 0) := by
    simp only [Matrix.vec, Matrix.mul_apply, sfExtractM, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, sfExtractP, Matrix.of_apply, sfExtractNegDelta, mul_add,
      Finset.sum_add_distrib, mul_neg, mul_ite, mul_one, mul_zero]
    simp [eq_comm, sub_eq_add_neg]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]
  simp only [sfMat, Matrix.of_apply]; rw [h1, h2]; ring

/-- Action of `sfMat V` on lower column-sum rows yields `(∑ i, sfExtractM x i j) + sfExtractEta x`.
-/
@[simp]
theorem sfMat_mulVec_inr {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (x : SfCol m → ℝ)
    (j : Fin m) : (sfMat V *ᵥ x) (.inr j) = (∑ i : Fin m, sfExtractM x i j) + sfExtractEta x := by
  have h1 : (∑ p : Fin m × Fin m, (if j = p.1 then (1 : ℝ) else 0) * x (.inl p)) =
      ∑ i : Fin m, x (.inl (j, i)) := by rw [Fintype.sum_prod_type]; simp [ite_mul]
  have h2 : (∑ i : Fin m, sfExtractM x i j) = (∑ i : Fin m, x (.inl (j, i))) - x (.inr 0) := by
    simp only [sfExtractM, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      sfExtractP, Matrix.of_apply, sfExtractNegDelta, Finset.sum_add_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_eq_add_neg]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]
  simp only [sfMat, Matrix.of_apply, sfExtractEta, sfExtractEtaPos, sfExtractEtaNeg]
  rw [h1, h2]; ring

/-- Componentwise nonnegativity of `x` implies `(sfExtractM x).IsMetzler`. -/
theorem isMetzler_sfExtractM_of_nonneg {m : ℕ} {x : SfCol m → ℝ} (hx : ∀ c, 0 ≤ x c) :
    (sfExtractM x).IsMetzler := fun i j hij ↦ by
  simp [sfExtractM, sfExtractP, hij, hx (.inl (j, i))]

/-- Exact decoding of `IsPrimalFeasible (sfMat V) (sfRhs A V) x` in terms of `sfExtractM x`,
`sfExtractEta x`, and entrywise nonnegativity. -/
theorem isPrimalFeasible_sf_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (x : SfCol m → ℝ) :
    LinearProgramming.IsPrimalFeasible (sfMat V) (sfRhs A V) x ↔
      (A * V = V * sfExtractM x ∧
        (∀ j : Fin m, ∑ i : Fin m, sfExtractM x i j = -sfExtractEta x) ∧
        (∀ i j : Fin m, 0 ≤ sfExtractP x i j) ∧
        0 ≤ sfExtractNegDelta x ∧ 0 ≤ sfExtractEtaPos x ∧ 0 ≤ sfExtractEtaNeg x) := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨fun ⟨hAx, hx0⟩ ↦ ⟨Matrix.ext fun i j ↦ by simpa using (congrFun hAx (.inl (j, i))).symm,
      fun j ↦ by have hj := congrFun hAx (.inr j); rw [sfMat_mulVec_inr, sfRhs_inr] at hj; linarith,
      fun i j ↦ hx0 (.inl (j, i)), hx0 (.inr 0), hx0 (.inr 1), hx0 (.inr 2)⟩,
    fun ⟨hAV, hsum, hP0, hnd, hep, hen⟩ ↦
      ⟨funext fun r ↦ match r with
        | .inl _ => by simp [← hAV]
        | .inr j => by rw [sfMat_mulVec_inr, sfRhs_inr, hsum j, neg_add_cancel],
       fun c ↦ match c with | .inl (j, i) => hP0 i j | .inr k => by fin_cases k <;> assumption⟩⟩

/-- Lifting any Metzler contraction matrix `(M, η)` to a primal-feasible standard-form vector
`x` recovering `sfExtractM x = M` and `sfExtractEta x = η`. -/
theorem exists_sfFeasible_of_contracting_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hsum : ∀ j : Fin m, ∑ i : Fin m, M i j = -η) (hAV : A * V = V * M) (hM : M.IsMetzler) :
    ∃ x : SfCol m → ℝ, LinearProgramming.IsPrimalFeasible (sfMat V) (sfRhs A V) x ∧
        sfExtractM x = M ∧ sfExtractEta x = η := by
  let nd : ℝ := ∑ i : Fin m, max 0 (-M i i)
  let P : Matrix (Fin m) (Fin m) ℝ := M + nd • (1 : Matrix (Fin m) (Fin m) ℝ)
  let ep : ℝ := max η 0; let en : ℝ := max (-η) 0
  have hM_eq : sfExtractM (sfVec P nd ep en) = M := by simp [P, add_assoc]
  have hη_eq : sfExtractEta (sfVec P nd ep en) = η := by
    simp only [sfExtractEta_sfVec, ep, en, max_def]; split_ifs <;> linarith
  have hnd0 : 0 ≤ nd := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  refine ⟨sfVec P nd ep en, (isPrimalFeasible_sf_iff A V _).mpr ?_, hM_eq, hη_eq⟩
  refine ⟨hM_eq ▸ hAV, fun j ↦ by rw [hM_eq, hη_eq, hsum j], fun i j ↦ ?_,
    by simpa only [sfExtractNegDelta_sfVec] using hnd0, le_max_right _ _, le_max_right _ _⟩
  by_cases hij : i = j
  · subst hij; have hle := Finset.single_le_sum (f := fun k ↦ max 0 (-M k k))
      (fun k _ ↦ le_max_left 0 (-M k k)) (Finset.mem_univ i)
    simp only [sfExtractP_sfVec, P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one]; linarith [le_max_right (0 : ℝ) (-M i i)]
  · simp [P, hij, hM i j hij]

/-- Exact equivalence between Metzler contraction existence and feasibility of `sfMat`. -/
theorem isContractingMatrix_iff_exists_sfFeasible {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin m) ℝ) (η : ℝ) :
    (∃ M : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M) ↔
      ∃ x : SfCol m → ℝ,
        LinearProgramming.IsPrimalFeasible (sfMat V) (sfRhs A V) x ∧ sfCost m ⬝ᵥ x = η := by
  refine ⟨fun ⟨M, hsum, hAV, hmetz⟩ ↦ ?_, fun ⟨x, hx, hcost⟩ ↦ ?_⟩
  · obtain ⟨x, hx, -, hη⟩ := exists_sfFeasible_of_contracting_eq hsum hAV hmetz
    exact ⟨x, hx, by simp [hη]⟩
  · have hx' := (isPrimalFeasible_sf_iff A V x).mp hx
    refine ⟨sfExtractM x, fun j ↦ ?_, hx'.1, isMetzler_sfExtractM_of_nonneg hx.nonneg⟩
    simpa [show sfExtractEta x = η by simpa using hcost] using hx'.2.1 j

private lemma sum_mul_sum_mulVec {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (w : Fin n → ℝ) :
    ∑ i : Fin m, p i * ∑ r : Fin n, w r * V r i = ∑ r : Fin n, w r * (V *ᵥ p) r := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Under `HasZeroMemInterior V`, `sfMat V` has full row rank
(`Function.Injective (sfMat V).vecMul`). -/
theorem injective_vecMul_sfMat {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) : Function.Injective (sfMat V).vecMul := by
  intro y₁ y₂ hy; let y := y₁ - y₂
  have hy_sub : y ᵥ* sfMat V = 0 := by
    change y₁ ᵥ* sfMat V = y₂ ᵥ* sfMat V at hy
    change (y₁ - y₂) ᵥ* sfMat V = 0; rw [Matrix.sub_vecMul, hy, sub_self]
  obtain ⟨p, -, hp_sum, hp_zero⟩ := hV.exists_pos_sum_eq_one_mulVec_eq_zero
  have hy_col : ∀ j i : Fin m, (∑ r : Fin n, y (.inl (j, r)) * V r i) + y (.inr j) = 0 :=
    fun j i ↦ by
    have hc := congrFun hy_sub (.inl (j, i))
    rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type] at hc
    simpa [sfMat, mul_ite, mul_one, mul_zero, ite_mul, zero_mul] using hc
  have hy_inr : ∀ j : Fin m, y (.inr j) = 0 := fun j ↦ by
    have hsum : ∑ i : Fin m, p i * ((∑ r : Fin n, y (.inl (j, r)) * V r i) + y (.inr j)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hy_col j i, mul_zero]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul] at hsum
    rw [sum_mul_sum_mulVec, hp_zero] at hsum; simpa using hsum
  have hy_inl : ∀ j : Fin m, ∀ r : Fin n, y (.inl (j, r)) = 0 := fun j r ↦ by
    obtain ⟨q, hq⟩ := hV.surjective_mulVec (Pi.single r 1)
    have hsum : ∑ i : Fin m, q i * (∑ r' : Fin n, y (.inl (j, r')) * V r' i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h0 : ∑ r' : Fin n, y (.inl (j, r')) * V r' i = 0 := by linarith [hy_col j i, hy_inr j]
        rw [h0, mul_zero]
    rw [sum_mul_sum_mulVec, hq] at hsum; simpa [Pi.single_apply] using hsum
  exact sub_eq_zero.mp (funext fun | .inl jr => hy_inl jr.1 jr.2 | .inr j => hy_inr j)

/-- Basic Feasible Solution (BFS) of a standard-form LP `A x = b, x ≥ 0` with basis `B : Finset J`:
`x` is primal feasible, `B.card = Fintype.card I`, nonbasic components vanish, and the basic
columns form a bijective square linear operator. -/
def IsBasicFeasibleSol {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (B : Finset J) (x : J → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible A b x ∧ B.card = Fintype.card I ∧
    (∀ j ∉ B, x j = 0) ∧ Function.Bijective (A.submatrix id (Subtype.val : B → J)).mulVec

/-- Definitional unfolding of `IsBasicFeasibleSol`. -/
theorem isBasicFeasibleSol_def {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (B : Finset J) (x : J → ℝ) :
    IsBasicFeasibleSol A b B x = (LinearProgramming.IsPrimalFeasible A b x ∧
      B.card = Fintype.card I ∧ (∀ j ∉ B, x j = 0) ∧
      Function.Bijective (A.submatrix id (Subtype.val : B → J)).mulVec) :=
  rfl

/-- Characterization of `IsBasicFeasibleSol`. -/
@[simp, grind =]
theorem isBasicFeasibleSol_iff {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {B : Finset J} {x : J → ℝ} :
    IsBasicFeasibleSol A b B x ↔ LinearProgramming.IsPrimalFeasible A b x ∧
      B.card = Fintype.card I ∧ (∀ j ∉ B, x j = 0) ∧
      Function.Bijective (A.submatrix id (Subtype.val : B → J)).mulVec :=
  Iff.rfl

/-- Projection from `IsBasicFeasibleSol` to `IsPrimalFeasible`. -/
theorem IsBasicFeasibleSol.isPrimalFeasible {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {B : Finset J} {x : J → ℝ}
    (h : IsBasicFeasibleSol A b B x) : LinearProgramming.IsPrimalFeasible A b x :=
  h.1

/-- Projection from `IsBasicFeasibleSol` to basis cardinality `B.card = Fintype.card I`. -/
theorem IsBasicFeasibleSol.card_eq {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {B : Finset J} {x : J → ℝ}
    (h : IsBasicFeasibleSol A b B x) : B.card = Fintype.card I :=
  h.2.1

/-- Projection from `IsBasicFeasibleSol` to vanishing of nonbasic coordinates. -/
theorem IsBasicFeasibleSol.eq_zero_of_notMem {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {B : Finset J} {x : J → ℝ}
    (h : IsBasicFeasibleSol A b B x) {j : J} (hj : j ∉ B) : x j = 0 :=
  h.2.2.1 j hj

/-- Projection from `IsBasicFeasibleSol` to bijectivity of the basic submatrix. -/
theorem IsBasicFeasibleSol.bijective_submatrix {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {B : Finset J} {x : J → ℝ}
    (h : IsBasicFeasibleSol A b B x) :
    Function.Bijective (A.submatrix id (Subtype.val : B → J)).mulVec :=
  h.2.2.2

/-- Square basis matrix `B̂` indexed by `I × I` via a basis enumeration `σ : I ≃ B`. -/
def basisMatrix {I J : Type*} (A : Matrix I J ℝ) {B : Finset J} (σ : I ≃ B) : Matrix I I ℝ :=
  A.submatrix id (fun i ↦ (σ i).1)

/-- Entrywise evaluation of `basisMatrix`. -/
@[simp, grind =]
theorem basisMatrix_apply {I J : Type*} (A : Matrix I J ℝ) {B : Finset J}
    (σ : I ≃ B) (i k : I) : basisMatrix A σ i k = A i (σ k).1 :=
  rfl

/-- Restriction `ŷ` of `x : J → ℝ` to the basic index set `B` along `σ : I ≃ B`. -/
def basicPart {I J : Type*} {B : Finset J} (σ : I ≃ B) (x : J → ℝ) : I → ℝ :=
  fun i ↦ x (σ i).1

/-- Entrywise evaluation of `basicPart`. -/
@[simp, grind =]
theorem basicPart_apply {I J : Type*} {B : Finset J} (σ : I ≃ B) (x : J → ℝ)
    (i : I) : basicPart σ x i = x (σ i).1 :=
  rfl

/-- Extension of basic coordinates `y : I → ℝ` by `0` outside `B`. -/
def extendBasic {I J : Type*} [DecidableEq J] {B : Finset J} (σ : I ≃ B) (y : I → ℝ) :
    J → ℝ :=
  fun j ↦ if hj : j ∈ B then y (σ.symm ⟨j, hj⟩) else 0

/-- Entrywise evaluation of `extendBasic`. -/
theorem extendBasic_apply {I J : Type*} [DecidableEq J] {B : Finset J} (σ : I ≃ B)
    (y : I → ℝ) (j : J) :
    extendBasic σ y j = if hj : j ∈ B then y (σ.symm ⟨j, hj⟩) else 0 :=
  rfl

/-- Extending `0` by zero outside the basis yields `0`. -/
@[simp]
theorem extendBasic_zero {I J : Type*} [DecidableEq J] {B : Finset J} (σ : I ≃ B) :
    extendBasic σ (0 : I → ℝ) = 0 := by
  ext j; by_cases hj : j ∈ B <;> simp [extendBasic, hj]

/-- Evaluation of `extendBasic` at a basic index `(σ i).1`. -/
@[simp, grind =]
theorem extendBasic_apply_mem {I J : Type*} [DecidableEq J] {B : Finset J}
    (σ : I ≃ B) (y : I → ℝ) (i : I) : extendBasic σ y (σ i).1 = y i := by
  simp [extendBasic, (σ i).2]

/-- Evaluation of `extendBasic` outside the basis `B` vanishes. -/
@[simp, grind =]
theorem extendBasic_apply_notMem {I J : Type*} [DecidableEq J] {B : Finset J}
    (σ : I ≃ B) (y : I → ℝ) {j : J} (hj : j ∉ B) : extendBasic σ y j = 0 := by
  simp [extendBasic, hj]

/-- Left inverse relation `basicPart σ (extendBasic σ y) = y`. -/
@[simp]
theorem basicPart_extendBasic {I J : Type*} [DecidableEq J] {B : Finset J} (σ : I ≃ B)
    (y : I → ℝ) : basicPart σ (extendBasic σ y) = y := by
  ext i; simp

/-- Right inverse relation `extendBasic σ (basicPart σ x) = x` when `x` vanishes off `B`. -/
theorem extendBasic_basicPart {I J : Type*} [DecidableEq J] {B : Finset J} (σ : I ≃ B)
    {x : J → ℝ} (hx : ∀ j ∉ B, x j = 0) : extendBasic σ (basicPart σ x) = x := by
  ext j; by_cases hj : j ∈ B <;> simp [extendBasic, hj, basicPart, hx]

/-- Multiplying `A` by `extendBasic σ y` equals `basisMatrix A σ *ᵥ y`. -/
theorem mulVec_extendBasic {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) {B : Finset J} (σ : I ≃ B) (y : I → ℝ) :
    A *ᵥ extendBasic σ y = basisMatrix A σ *ᵥ y := by
  ext r; simp only [Matrix.mulVec, dotProduct, basisMatrix_apply]
  have hsum : ∑ j : J, A r j * extendBasic σ y j = ∑ j ∈ B, A r j * extendBasic σ y j := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J) (· ∈ B)]
    have hzero : ∑ j ∈ Finset.univ.filter (· ∉ B), A r j * extendBasic σ y j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [extendBasic_apply_notMem σ y (Finset.mem_filter.mp hj).2, mul_zero]
    simp [hzero]
  rw [hsum, ← Finset.sum_coe_sort B]; exact (Fintype.sum_equiv σ _ _ fun i ↦ by simp).symm

/-- Reindexing relation between `(basisMatrix A σ).mulVec` and
`(A.submatrix id Subtype.val).mulVec`. -/
theorem basisMatrix_mulVec_eq_submatrix_comp {I J : Type*} [Fintype I]
    (A : Matrix I J ℝ) {B : Finset J} (σ : I ≃ B) : (basisMatrix A σ).mulVec =
      (A.submatrix id (Subtype.val : B → J)).mulVec ∘ (fun y (k : B) ↦ y (σ.symm k)) := by
  ext y i; simp only [Function.comp_apply, Matrix.mulVec, dotProduct, basisMatrix_apply,
    Matrix.submatrix_apply, id_eq]; exact Fintype.sum_equiv σ _ _ fun k ↦ by simp

/-- For any BFS `(B, x)` and enumeration `σ : I ≃ B`, `basisMatrix A σ` has bijective `mulVec`. -/
theorem IsBasicFeasibleSol.bijective_basisMatrix {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {B : Finset J} {x : J → ℝ}
    (h : IsBasicFeasibleSol A b B x) (σ : I ≃ B) : Function.Bijective (basisMatrix A σ).mulVec :=
  basisMatrix_mulVec_eq_submatrix_comp A σ ▸
    h.bijective_submatrix.comp (Equiv.piCongrLeft' (fun _ ↦ ℝ) σ).bijective

/-- For any BFS `(B, x)` and enumeration `σ : I ≃ B`, the square basis matrix `basisMatrix A σ`
is invertible (`IsUnit`). -/
theorem IsBasicFeasibleSol.isUnit_basisMatrix {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] {A : Matrix I J ℝ} {b : I → ℝ} {B : Finset J} {x : J → ℝ}
    (h : IsBasicFeasibleSol A b B x) (σ : I ≃ B) : IsUnit (basisMatrix A σ) :=
  Matrix.mulVec_injective_iff_isUnit.mp (h.bijective_basisMatrix σ).1

/-- For any BFS `(B, x)`, the basic coordinates solve `basisMatrix A σ *ᵥ basicPart σ x = b`. -/
theorem IsBasicFeasibleSol.basisMatrix_mulVec_basicPart {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {B : Finset J} {x : J → ℝ}
    (h : IsBasicFeasibleSol A b B x) (σ : I ≃ B) : basisMatrix A σ *ᵥ basicPart σ x = b := by
  classical
  rw [← mulVec_extendBasic A σ (basicPart σ x), extendBasic_basicPart σ h.2.2.1,
    h.isPrimalFeasible.mulVec_eq]

/-- **Fundamental Theorem of Linear Programming (Optimal BFS Attainment)**: whenever `A` has full
row rank (`Function.Injective A.vecMul`) and `xOpt` is primal optimal, there exists a basic
feasible solution `(B, xBFS)` that is also primal optimal. -/
theorem exists_isBasicFeasibleSol_of_isPrimalOptimal {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {c xOpt : J → ℝ} (hfull : Function.Injective A.vecMul)
    (hOpt : LinearProgramming.IsPrimalOptimal A b c xOpt) :
    ∃ (B : Finset J) (xBFS : J → ℝ),
      IsBasicFeasibleSol A b B xBFS ∧ LinearProgramming.IsPrimalOptimal A b c xBFS := by
  classical
  let supp : (J → ℝ) → Finset J := fun x ↦ Finset.univ.filter fun j ↦ x j ≠ 0
  let S : Set ℕ := {k | ∃ x : J → ℝ, LinearProgramming.IsPrimalOptimal A b c x ∧ (supp x).card = k}
  have hS_ne : S.Nonempty := ⟨(supp xOpt).card, xOpt, hOpt, rfl⟩
  obtain ⟨x, hxOpt, hxCard⟩ := Nat.find_spec hS_ne
  have hxMin : ∀ x' : J → ℝ, LinearProgramming.IsPrimalOptimal A b c x' →
      (supp x).card ≤ (supp x').card := fun x' hx' ↦ hxCard ▸ Nat.find_min' hS_ne ⟨x', hx', rfl⟩
  have hli : LinearIndependent ℝ (fun j : supp x ↦ A.col j.1) := by
    rw [Fintype.linearIndependent_iff]; intro dSub hdSum; by_contra hnonzero; push Not at hnonzero
    let d : J → ℝ := fun j ↦ if hj : j ∈ supp x then dSub ⟨j, hj⟩ else 0
    have hd_mulVec : A *ᵥ d = 0 := by
      rw [show A *ᵥ d = ∑ j : supp x, dSub j • A.col j.1 by
        ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
          Matrix.col_apply, smul_eq_mul, d]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J) (· ∈ supp x)]
        have hzero : ∑ j ∈ Finset.univ.filter (· ∉ supp x),
            A i j * (if hj : j ∈ supp x then dSub ⟨j, hj⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
        rw [hzero, add_zero, show Finset.univ.filter (· ∈ supp x) = supp x by ext j; simp,
          ← Finset.sum_coe_sort (supp x)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm], hdSum]
    have hd_zero : ∀ j ∉ supp x, d j = 0 := fun j hj ↦ by simp [d, hj]
    have hstep_feas : ∀ (u : ℝ) (du : J → ℝ), A *ᵥ du = 0 → (∀ j ∉ supp x, du j = 0) →
        (∀ j ∈ supp x, 0 ≤ x j + u * du j) → LinearProgramming.IsPrimalFeasible A b (x + u • du) :=
      fun u du hdu h0 hpos ↦ ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hdu, smul_zero,
        add_zero, hxOpt.isPrimalFeasible.mulVec_eq], fun j ↦ by
          by_cases hj : j ∈ supp x; · simpa [smul_eq_mul] using hpos j hj
          · simp [not_not.mp fun hne ↦
              hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩), h0 j hj]⟩
    have hcd : c ⬝ᵥ d = 0 := by
      by_contra hcd_ne
      let d' : J → ℝ := (if c ⬝ᵥ d < 0 then (1 : ℝ) else -1) • d
      have hd'_neg : c ⬝ᵥ d' < 0 := by
        simp only [d', dotProduct_smul, smul_eq_mul]; split_ifs with h
        · linarith
        · linarith [lt_of_le_of_ne (not_lt.mp h) (Ne.symm hcd_ne)]
      have hx_pos : ∀ j ∈ supp x, 0 < x j := fun j hj ↦
        lt_of_le_of_ne (hxOpt.isPrimalFeasible.nonneg j) (Ne.symm (Finset.mem_filter.mp hj).2)
      have hden_pos : 0 < 1 + ∑ j ∈ supp x, |d' j| / x j := by
        linarith [Finset.sum_nonneg (fun j hj ↦ div_nonneg (abs_nonneg (d' j)) (hx_pos j hj).le)]
      let t : ℝ := 1 / (1 + ∑ j ∈ supp x, |d' j| / x j)
      have ht_pos : 0 < t := one_div_pos.mpr hden_pos
      have hx'_feas := hstep_feas t d' (by rw [Matrix.mulVec_smul, hd_mulVec, smul_zero])
        (fun j hj ↦ by dsimp [d']; simp [hd_zero j hj]) fun j hj ↦ by
        have hlt1 : t * (|d' j| / x j) < 1 := by
          rw [show t * (|d' j| / x j) = (|d' j| / x j) / (1 + ∑ k ∈ supp x, |d' k| / x k) by
            dsimp [t]; ring]
          have hle := Finset.single_le_sum
            (fun k hk ↦ div_nonneg (abs_nonneg (d' k)) (hx_pos k hk).le) hj
          exact (div_lt_one hden_pos).mpr (by linarith)
        have hmul : t * |d' j| < x j := by
          have h1 := mul_lt_mul_of_pos_right hlt1 (hx_pos j hj); rw [one_mul] at h1
          have h2 : t * (|d' j| / x j) * x j = t * |d' j| := by field_simp [(hx_pos j hj).ne']
          linarith
        linarith [mul_le_mul_of_nonneg_left (neg_le_abs (d' j)) ht_pos.le]
      have hbetter := hxOpt.le_dotProduct hx'_feas
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hbetter; nlinarith
    obtain ⟨j₀, hj₀⟩ := hnonzero
    let d' : J → ℝ := (if d j₀.1 < 0 then (1 : ℝ) else -1) • d
    have hd'j₀ : d' j₀.1 < 0 := by
      have hd_ne : d j₀.1 ≠ 0 := by simp [d, j₀.2, hj₀]
      simp only [d', Pi.smul_apply, smul_eq_mul]; split_ifs with h
      · linarith
      · linarith [lt_of_le_of_ne (not_lt.mp h) (Ne.symm hd_ne)]
    let negSet : Finset J := (supp x).filter fun j ↦ d' j < 0
    have hneg_ne : negSet.Nonempty := ⟨j₀.1, Finset.mem_filter.mpr ⟨j₀.2, hd'j₀⟩⟩
    let tStar : ℝ := negSet.inf' hneg_ne fun j ↦ x j / (-d' j)
    have htStar_pos : 0 < tStar := (Finset.lt_inf'_iff hneg_ne).mpr fun j hj ↦ div_pos
      (lt_of_le_of_ne (hxOpt.isPrimalFeasible.nonneg j)
        (Ne.symm (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2))
      (neg_pos.mpr (Finset.mem_filter.mp hj).2)
    obtain ⟨j₁, hj₁_mem, hj₁_eq⟩ := Finset.exists_mem_eq_inf' hneg_ne fun j ↦ x j / (-d' j)
    have hx'_feas := hstep_feas tStar d' (by rw [Matrix.mulVec_smul, hd_mulVec, smul_zero])
      (fun j hj ↦ by dsimp [d']; simp [hd_zero j hj]) fun j hj ↦ by
      by_cases hdj : d' j < 0
      · have hle : tStar ≤ x j / (-d' j) := Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hj, hdj⟩)
        linarith [(le_div_iff₀ (neg_pos.mpr hdj)).mp hle]
      · exact add_nonneg (hxOpt.isPrimalFeasible.nonneg j)
          (mul_nonneg htStar_pos.le (not_lt.mp hdj))
    have hx'_opt : LinearProgramming.IsPrimalOptimal A b c (x + tStar • d') :=
      ⟨hx'_feas, fun x' hx' ↦ by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
          show c ⬝ᵥ d' = 0 by dsimp [d']; rw [dotProduct_smul, hcd, smul_zero], mul_zero, add_zero]
        exact hxOpt.le_dotProduct hx'⟩
    have hsub : supp (x + tStar • d') ⊂ supp x := by
      rw [Finset.ssubset_iff_subset_ne]; refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
      · by_contra hj_not
        exact (Finset.mem_filter.mp hj).2 (by
          simp [not_not.mp fun hne ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩),
            show d' j = 0 by dsimp [d']; simp [hd_zero j hj_not]])
      · have hj₁_neg : d' j₁ < 0 := (Finset.mem_filter.mp hj₁_mem).2
        have ht_eq : tStar = x j₁ / (-d' j₁) := hj₁_eq
        exact (Finset.mem_filter.mp (heq ▸ (Finset.mem_filter.mp hj₁_mem).1 :
          j₁ ∈ supp (x + tStar • d'))).2 (by rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht_eq,
            div_neg, neg_mul, div_mul_cancel₀ _ hj₁_neg.ne, add_neg_cancel])
    exact absurd (hxMin _ hx'_opt) (not_le_of_gt (Finset.card_lt_card hsub))
  have hliOn : LinearIndepOn ℝ A.col (supp x : Set J) := hli
  let Bset : Set J := hliOn.extend (Set.subset_univ _); let B : Finset J := Bset.toFinset
  have hsurj : Function.Surjective A.mulVec := by
    rw [← Matrix.rank_eq_card_iff_vecMul_injective] at hfull
    change Function.Surjective A.mulVecLin; rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq
      (by rw [← Matrix.rank, hfull, Module.finrank_fintype_fun_eq_card])
  have hB_li' : LinearIndependent ℝ (fun j : B ↦ A.col j.1) := (hliOn.linearIndepOn_extend _).comp
    (fun j : B ↦ ⟨j.1, Set.mem_toFinset.mp j.2⟩) fun _ _ h ↦ by simpa using h
  have hB_span : Submodule.span ℝ (Set.range fun j : B ↦ A.col j.1) = ⊤ := by
    rw [show (Set.range fun j : B ↦ A.col j.1) = A.col '' Bset by ext v; simp [B],
      hliOn.span_image_extend_eq_span_image, Set.image_univ, eq_top_iff]
    intro y _; obtain ⟨u, hu⟩ := hsurj y
    rw [show y = ∑ j : J, u j • A.col j by
      rw [← hu]; ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hB_card : B.card = Fintype.card I := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hB_li' (le_of_eq hB_span.symm))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1; exact h1.symm
  have hsub_bij : Function.Bijective (A.submatrix id (Subtype.val : B → J)).mulVec := by
    rw [show (A.submatrix id (Subtype.val : B → J)).mulVec = fun u ↦ ∑ j : B, u j • A.col j.1 by
      ext u i; simp [Matrix.mulVec, dotProduct, mul_comm]]
    refine ⟨fun u₁ u₂ hu ↦ ?_,
      fun _ ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hB_span ▸ trivial)⟩
    have h0 : ∑ j : B, (u₁ j - u₂ j) • A.col j.1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hu, sub_self]
    ext j; exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hB_li') (u₁ - u₂) h0 j)
  refine ⟨B, x, ⟨hxOpt.isPrimalFeasible, hB_card, fun j hj ↦ ?_, hsub_bij⟩, hxOpt⟩
  by_contra hne; exact hj (Set.mem_toFinset.mpr
    (hliOn.subset_extend _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)))

/-- Existence of a primal-optimal vector maximizing `sfCost m ⬝ᵥ x` over the standard-form
contraction LP whenever feasible and bounded above. -/
theorem exists_isPrimalOptimal_sf {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ}
    (hfeas : ∃ x : SfCol m → ℝ, LinearProgramming.IsPrimalFeasible (sfMat V) (sfRhs A V) x)
    (hbdd : BddAbove ((sfCost m ⬝ᵥ ·) ''
      {x : SfCol m → ℝ | LinearProgramming.IsPrimalFeasible (sfMat V) (sfRhs A V) x})) :
    ∃ x : SfCol m → ℝ, LinearProgramming.IsPrimalOptimal (sfMat V) (sfRhs A V) (-sfCost m) x := by
  have hbddBelow : BddBelow (((-sfCost m) ⬝ᵥ ·) ''
      {x : SfCol m → ℝ | LinearProgramming.IsPrimalFeasible (sfMat V) (sfRhs A V) x}) := by
    obtain ⟨M, hM⟩ := hbdd; refine ⟨-M, fun _ ⟨x, hx, hEq⟩ ↦ ?_⟩
    simpa [← hEq, neg_dotProduct] using neg_le_neg (hM ⟨x, hx, rfl⟩)
  obtain ⟨x, _, hxOpt, -, -⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hfeas hbddBelow
  exact ⟨x, hxOpt⟩

/-- Optimal BFS attainment for the standard-form contraction LP under `HasZeroMemInterior V`,
feasibility, and upper boundedness. -/
theorem exists_optimal_bfs_sf {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    (hfeas : ∃ x : SfCol m → ℝ, LinearProgramming.IsPrimalFeasible (sfMat V) (sfRhs A V) x)
    (hbdd : BddAbove ((sfCost m ⬝ᵥ ·) ''
      {x : SfCol m → ℝ | LinearProgramming.IsPrimalFeasible (sfMat V) (sfRhs A V) x})) :
    ∃ (B : Finset (SfCol m)) (xBFS : SfCol m → ℝ),
      IsBasicFeasibleSol (sfMat V) (sfRhs A V) B xBFS ∧
        LinearProgramming.IsPrimalOptimal (sfMat V) (sfRhs A V) (-sfCost m) xBFS :=
  let ⟨_, hxOpt⟩ := exists_isPrimalOptimal_sf hfeas hbdd
  exists_isBasicFeasibleSol_of_isPrimalOptimal (injective_vecMul_sfMat hV) hxOpt

/-- Unconditional optimal BFS attainment under `[NeZero n]` and `HasZeroMemInterior V`,
achieving objective value `sfCost m ⬝ᵥ xBFS = contractingGap V A`. -/
theorem exists_optimal_bfs_sf_of_hasZeroMemInterior {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) :
    ∃ (B : Finset (SfCol m)) (xBFS : SfCol m → ℝ),
      IsBasicFeasibleSol (sfMat V) (sfRhs A V) B xBFS ∧
        LinearProgramming.IsPrimalOptimal (sfMat V) (sfRhs A V) (-sfCost m) xBFS ∧
        IsContractingMatrix V A (sfCost m ⬝ᵥ xBFS) (sfExtractM xBFS) ∧
        sfCost m ⬝ᵥ xBFS = contractingGap V A := by
  obtain ⟨η₀, M₀, hM₀⟩ := exists_isContractingMatrix_of_hasZeroMemInterior hV A
  have hfeas : ∃ x, LinearProgramming.IsPrimalFeasible (sfMat V) (sfRhs A V) x :=
    let ⟨x, hx, _⟩ := (isContractingMatrix_iff_exists_sfFeasible A V η₀).mp ⟨M₀, hM₀⟩; ⟨x, hx⟩
  have hbdd : BddAbove ((sfCost m ⬝ᵥ ·) ''
      {x | LinearProgramming.IsPrimalFeasible (sfMat V) (sfRhs A V) x}) := by
    obtain ⟨U, hU⟩ := bddAbove_contractingRates (NeZero.pos n) hV A
    exact ⟨U, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸
      hU ((isContractingMatrix_iff_exists_sfFeasible A V _).mpr ⟨x, hx, rfl⟩)⟩
  obtain ⟨B, xBFS, hBFS, hOpt⟩ := exists_optimal_bfs_sf hV hfeas hbdd
  have hM : IsContractingMatrix V A (sfCost m ⬝ᵥ xBFS) (sfExtractM xBFS) := by
    have h1 := (isPrimalFeasible_sf_iff A V xBFS).mp hBFS.isPrimalFeasible
    exact ⟨fun j ↦ by simpa [sfCost_dotProduct] using h1.2.1 j, h1.1,
      isMetzler_sfExtractM_of_nonneg hBFS.isPrimalFeasible.nonneg⟩
  refine ⟨B, xBFS, hBFS, hOpt, hM, le_antisymm
    (le_contractingGap_of_isContractingMatrix (NeZero.pos n) hV hM) (csSup_le ⟨η₀, ⟨M₀, hM₀⟩⟩ ?_)⟩
  rintro η ⟨M', hM'⟩
  obtain ⟨x', hx', hcost'⟩ := (isContractingMatrix_iff_exists_sfFeasible A V η).mp ⟨M', hM'⟩
  have hle := hOpt.le_dotProduct hx'
  change (-sfCost m) ⬝ᵥ xBFS ≤ (-sfCost m) ⬝ᵥ x' at hle
  rw [neg_dotProduct, neg_dotProduct, hcost'] at hle; linarith

end StandardFormAndBFS

end Papers.arxiv_2103_03613

end
