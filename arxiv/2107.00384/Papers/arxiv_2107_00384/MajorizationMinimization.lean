module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A Buccini, P Díaz de Alba, "A variational
   non-linear constrained model for the inversion of FDEM data", arXiv:2107.00384,
   https://arxiv.org/abs/2107.00384, DOI: https://doi.org/10.1088/1361-6420/ac3c54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.RectNeumannLaplacian
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2107_00384.Regularization

/-!
# Majorization–Minimization for the Smoothed `Ξ`-Subproblem

Formalizes the Majorization–Minimization (MM) procedure for the `Ξ`-subproblem in A. Buccini and
P. Díaz de Alba, *A variational non-linear constrained model for the inversion of FDEM data*
(`paper.tex`, Section 4.1, lines 465–515, 540–552):

1. **Smoothed `\ell_{q,\varepsilon}^q` norm (`rpowSmooth`)**: approximation bounds vs `rpowSum`
   for `0 < q ≤ 2`, global Fréchet differentiability for `ε ≠ 0`, and convexity for `1 ≤ q`.
2. **Unsmoothed & smoothed `Ξ`-subproblems (`xiSimplEnergy`, `xiSmoothEnergy`)**: arbitrary finite
   matrix `D : Matrix ι κ ℝ` (covering Dirichlet `dirichletLaplacian2DMatrix` and Neumann
   `rectNeumannLaplacian2D`), `O(|ε| ^ q)` approximation, existence, `1`-strong convexity,
   uniqueness.
3. **Quadratic tangent majorant (`mmFixedAux`, `mmMajorant`)**: all three MM conditions for
   `0 < q ≤ 2`, `0 < ε`, `0 ≤ γ`, `0 < β`, and sharpness failure for `2 < q`.
4. **Least-squares, normal equations, and 2D DCT-II step (`mmStep`, `mmNeumannStep`)**:
   equivalence of minimizing `mmMajorant`, least squares, normal equations
   `(1 + η • (Dᵀ * D)) *ᵥ ξ₁ = rhs`, and closed-form 2D DCT-II solver.
5. **MM convergence (`mmIter`)**: monotonic descent with quadratic step control, vanishing step
   differences, cluster-point stationarity (`0 < q ≤ 2`), and global convergence (`1 ≤ q ≤ 2`).
6. **Witness (`exists_mm_neumann_witness`)**: `2 × 2` Neumann Laplacian at `q = 1 / 2` and `q = 1`.

## Main declarations

* `rpowSmooth`, `rpowSmooth_def`, `rpowSmooth_nonneg`,
  `continuous_rpowSmooth`, `rpowSum_le_rpowSmooth`,
  `rpowSmooth_sub_rpowSum_le`, `hasFDerivAt_rpowSmooth`,
  `convexOn_rpowSmooth_of_one_le`.
* `xiSimplEnergy`, `xiSmoothEnergy`,
  `xiSmoothEnergy_sub_xiSimplEnergy_le`, `hasFDerivAt_xiSmoothEnergy`,
  `exists_isMin_xiSmoothEnergy`,
  `strongConvexOn_xiSmoothEnergy_of_one_le`,
  `xiSmoothEnergy_strong_convex_min_bound`,
  `existsUnique_isMin_xiSmoothEnergy_of_one_le`.
* `mmFixedAux`, `mmMajorantConst`, `mmMajorant`,
  `xiSmoothEnergy_le_mmMajorant`, `mmMajorant_self`,
  `fderiv_mmMajorant_self`,
  `not_xiSmoothEnergy_le_mmMajorant_of_two_lt`.
* `mmMajorant_eq_leastSquares`, `isMin_mmMajorant_iff_normalEq`,
  `mmStep`, `mmNeumannStep`, `mmNeumannStep_eq_mmStep`,
  `isMin_mmMajorant_neumann_iff`.
* `mmIter`, `half_euclidNormSq_sub_le_xiSmoothEnergy_mmIter`,
  `xiSmoothEnergy_mmIter_antitone`, `tendsto_mmIter_step_diff_zero`,
  `exists_subseq_tendsto_fderiv_xiSmoothEnergy_mmIter`,
  `tendsto_isMin_xiSmoothEnergy_mmIter_of_one_le`,
  `exists_mm_neumann_witness`.

## Source correspondence

* `paper.tex`:
  - `\label{eq:2probl_simpl}` (`467`): `xiSimplEnergy`.
  - Line `471`: `rpowSmooth`, `rpowSum_le_rpowSmooth`,
    `rpowSmooth_sub_rpowSum_le`, `hasFDerivAt_rpowSmooth`.
  - `\label{eq:2probl_smooth}` (`475`): `xiSmoothEnergy`,
    `xiSmoothEnergy_sub_xiSimplEnergy_le`,
    `exists_isMin_xiSmoothEnergy`.
  - Lines `479–493`: `mmFixedAux`, `mmMajorantConst`,
    `mmMajorant`, `xiSmoothEnergy_le_mmMajorant`,
    `mmMajorant_self`, `fderiv_mmMajorant_self`.
  - `\label{eq:fact}` (`494–512`): `mmMajorant_eq_leastSquares`,
    `isMin_mmMajorant_iff_normalEq`, `mmStep`,
    `mmNeumannStep`, `mmNeumannStep_eq_mmStep`,
    `isMin_mmMajorant_neumann_iff`.
  - Line `469`, `\label{algo:final}` (`543–549`): `mmIter`,
    `xiSmoothEnergy_mmIter_antitone`,
    `exists_subseq_tendsto_fderiv_xiSmoothEnergy_mmIter`,
    `tendsto_isMin_xiSmoothEnergy_mmIter_of_one_le`.

## Formalization notes

See `Papers.arxiv_2107_00384.SplittingCounterexamples` for the formal disproofs of the
extraneous factor `T` in `paper.tex:506` (`erratum_normalEq_dct_formula_mismatch`) and the
index-`j` typos in `\label{algo:final}` (`paper.tex:547–548`).
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2107_00384

/-! ### Section 1: Smoothed `\ell_{q,\varepsilon}^q` norm (`rpowSmooth`) -/

section RpowSmooth

variable {ι : Type*} [Fintype ι]

/-- Smoothed `\ell_{q,\varepsilon}^q` functional `∑ i, (x i ^ 2 + ε ^ 2) ^ (q / 2)`
(`paper.tex:471`). -/
def rpowSmooth (q ε : ℝ) (x : ι → ℝ) : ℝ := ∑ i, (x i ^ 2 + ε ^ 2) ^ (q / 2)

/-- Definitional unfolding of `rpowSmooth`. -/
theorem rpowSmooth_def (q ε : ℝ) (x : ι → ℝ) :
    rpowSmooth q ε x = ∑ i, (x i ^ 2 + ε ^ 2) ^ (q / 2) := rfl

/-- Nonnegativity of `rpowSmooth` for all `q, ε : ℝ`. -/
theorem rpowSmooth_nonneg (q ε : ℝ) (x : ι → ℝ) : 0 ≤ rpowSmooth q ε x := by
  rw [rpowSmooth_def]; exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _

/-- Setting `ε = 0` recovers `rpowSum q x`. -/
@[simp, grind =]
theorem rpowSmooth_zero_eps (q : ℝ) (x : ι → ℝ) : rpowSmooth q 0 x = rpowSum q x := by
  rw [rpowSmooth_def, rpowSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zero_pow two_ne_zero, add_zero, ← sq_abs (x i), ← Real.rpow_natCast |x i| 2,
    ← Real.rpow_mul (abs_nonneg _)]
  congr 1; ring

/-- Sign invariance of `rpowSmooth` in `ε`. -/
@[simp, grind =]
theorem rpowSmooth_neg_eps (q ε : ℝ) (x : ι → ℝ) : rpowSmooth q (-ε) x = rpowSmooth q ε x := by
  simp only [rpowSmooth_def, neg_sq]

/-- Continuity of `x ↦ rpowSmooth q ε x` whenever `0 ≤ q`. -/
@[fun_prop]
theorem continuous_rpowSmooth {q : ℝ} (hq : 0 ≤ q) (ε : ℝ) :
    Continuous (rpowSmooth q ε : (ι → ℝ) → ℝ) := by
  rw [show (rpowSmooth q ε : (ι → ℝ) → ℝ) = fun x ↦ ∑ i, (x i ^ 2 + ε ^ 2) ^ (q / 2) from
    funext fun x ↦ rpowSmooth_def q ε x]
  exact continuous_finsetSum _ fun i _ ↦
    (((continuous_apply i).pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)

/-- Continuity of `x ↦ rpowSmooth q ε x` for any `q : ℝ` whenever `ε ≠ 0`. -/
theorem continuous_rpowSmooth_of_ne_zero (q : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Continuous (rpowSmooth q ε : (ι → ℝ) → ℝ) := by
  rw [show (rpowSmooth q ε : (ι → ℝ) → ℝ) = fun x ↦ ∑ i, (x i ^ 2 + ε ^ 2) ^ (q / 2) from
    funext fun x ↦ rpowSmooth_def q ε x]
  exact continuous_finsetSum _ fun i _ ↦
    (((continuous_apply i).pow 2).add continuous_const).rpow_const fun _ ↦ Or.inl (by positivity)

/-- Lower bound `rpowSum q x ≤ rpowSmooth q ε x` for `0 ≤ q`. -/
theorem rpowSum_le_rpowSmooth {q : ℝ} (hq : 0 ≤ q) (ε : ℝ) (x : ι → ℝ) :
    rpowSum q x ≤ rpowSmooth q ε x := by
  rw [← rpowSmooth_zero_eps q x, rpowSmooth_def, rpowSmooth_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [zero_pow two_ne_zero, add_zero]
  exact Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ε]) (by positivity)

/-- Uniform `O(|ε| ^ q)` approximation bound
`rpowSmooth q ε x - rpowSum q x ≤ card ι * |ε| ^ q` for `0 < q ≤ 2`. -/
theorem rpowSmooth_sub_rpowSum_le {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) (ε : ℝ) (x : ι → ℝ) :
    rpowSmooth q ε x - rpowSum q x ≤ (Fintype.card ι : ℝ) * |ε| ^ q := by
  rw [rpowSmooth_def, rpowSum_def, ← Finset.sum_sub_distrib]
  have hrpow2 : ∀ t : ℝ, (t ^ 2) ^ (q / 2) = |t| ^ q := fun t ↦ by
    rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
  calc ∑ i : ι, ((x i ^ 2 + ε ^ 2) ^ (q / 2) - |x i| ^ q)
      ≤ ∑ _ : ι, |ε| ^ q := Finset.sum_le_sum fun i _ ↦ by
        have hadd := Real.rpow_add_le_add_rpow (sq_nonneg (x i)) (sq_nonneg ε)
          (by positivity) (by linarith : q / 2 ≤ 1)
        rw [hrpow2 (x i), hrpow2 ε] at hadd; linarith
    _ = (Fintype.card ι : ℝ) * |ε| ^ q := by simp

/-- Exact Fréchet differentiability of `rpowSmooth q ε` for `ε ≠ 0` and any `q : ℝ`. -/
theorem hasFDerivAt_rpowSmooth {ε : ℝ} (hε : ε ≠ 0) (q : ℝ) (x : ι → ℝ) :
    HasFDerivAt (rpowSmooth q ε)
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ
        (fun i ↦ q * x i * (x i ^ 2 + ε ^ 2) ^ (q / 2 - 1)))) x := by
  have hcoord : ∀ i : ι, HasFDerivAt (fun y : ι → ℝ ↦ (y i ^ 2 + ε ^ 2) ^ (q / 2))
      ((q * x i * (x i ^ 2 + ε ^ 2) ^ (q / 2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := fun i ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ε ^ 2) (2 * x i) (x i) := by
      simpa using (hasDerivAt_pow 2 (x i)).add_const (ε ^ 2)
    have houter : HasDerivAt (fun u : ℝ ↦ u ^ (q / 2))
        ((q / 2) * (x i ^ 2 + ε ^ 2) ^ (q / 2 - 1)) (x i ^ 2 + ε ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl (by positivity))
    have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + ε ^ 2) ^ (q / 2))
        (q * x i * (x i ^ 2 + ε ^ 2) ^ (q / 2 - 1)) (x i) := by
      refine (houter.comp (x i) hinner).congr_deriv ?_; ring
    have hp : HasFDerivAt (fun y : ι → ℝ ↦ y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := hasFDerivAt_apply i x
    exact h1.comp_hasFDerivAt x hp
  refine ((HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hcoord i).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [rpowSmooth_def])).congr_fderiv ?_
  ext v; simp [dotProductBilin_apply_apply, dotProduct]

private lemma convexOn_sqrt_sq_add_sq (ε : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let p : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then t else ε
  have hnorm : ∀ t : ℝ, ‖p t‖ = Real.sqrt (t ^ 2 + ε ^ 2) := fun t ↦ by
    have hsq : ‖p t‖ ^ 2 = t ^ 2 + ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p, Real.norm_eq_abs, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have haff : p (a • x + b • y) = a • p x + b • p y := by
    ext i; fin_cases i
    · simp [p]
    · simp only [p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (if (1 : Fin 2) = 0 then a * x + b * y else ε) = ε := rfl
        _ = (a + b) * ε := by rw [hab, one_mul]
        _ = _ := by change (a + b) * ε = a * ε + b * ε; ring
  dsimp only; rw [← hnorm (a • x + b • y), ← hnorm x, ← hnorm y, haff]
  calc ‖a • p x + b • p y‖ ≤ ‖a • p x‖ + ‖b • p y‖ := norm_add_le _ _
    _ = a • ‖p x‖ + b • ‖p y‖ := by
      simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma convexOn_smooth_term {q : ℝ} (hq : 1 ≤ q) (ε : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (t ^ 2 + ε ^ 2) ^ (q / 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsqrt := (convexOn_sqrt_sq_add_sq ε).2 (mem_univ x) (mem_univ y) ha hb hab
  dsimp only at hsqrt ⊢
  have hpow : ∀ t : ℝ, (t ^ 2 + ε ^ 2) ^ (q / 2) = (Real.sqrt (t ^ 2 + ε ^ 2)) ^ q := fun t ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [hpow (a • x + b • y), hpow x, hpow y]
  exact (Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt (by positivity)).trans
    ((convexOn_rpow hq).2 (mem_Ici.mpr (Real.sqrt_nonneg _))
      (mem_Ici.mpr (Real.sqrt_nonneg _)) ha hb hab)

/-- Global convexity of `x ↦ rpowSmooth q ε x` whenever `1 ≤ q`. -/
theorem convexOn_rpowSmooth_of_one_le {q : ℝ} (hq : 1 ≤ q) (ε : ℝ) :
    ConvexOn ℝ Set.univ (rpowSmooth q ε : (ι → ℝ) → ℝ) := by
  rw [show (rpowSmooth q ε : (ι → ℝ) → ℝ) = ∑ i : ι, fun x : ι → ℝ ↦
      (x i ^ 2 + ε ^ 2) ^ (q / 2) from funext fun x ↦ by rw [rpowSmooth_def, Finset.sum_apply]]
  have hterm : ∀ i : ι, ConvexOn ℝ Set.univ (fun x : ι → ℝ ↦ (x i ^ 2 + ε ^ 2) ^ (q / 2)) :=
    fun i ↦ (convexOn_smooth_term hq ε).comp_linearMap
      (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
  classical
  have hfin : ∀ s : Finset ι,
      ConvexOn ℝ Set.univ (∑ i ∈ s, fun x : ι → ℝ ↦ (x i ^ 2 + ε ^ 2) ^ (q / 2)) := fun s ↦ by
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]; change ConvexOn ℝ Set.univ (fun _ : ι → ℝ ↦ (0 : ℝ))
      exact convexOn_const 0 convex_univ
    | @insert a s has ih => rw [Finset.sum_insert has]; exact (hterm a).add ih
  exact hfin Finset.univ

end RpowSmooth

/-! ### Section 2: Unsmoothed and Smoothed `Ξ`-Subproblems -/

section XiEnergy

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Unsmoothed `Ξ`-subproblem objective
`(1 / 2) ‖ξ - σ‖₂² + (γ / (q β)) ‖D ξ‖_q^q` (`\label{eq:2probl_simpl}`, `paper.tex:467`). -/
def xiSimplEnergy (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β : ℝ) (ξ : κ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * euclidNormSq (ξ - σ) + (γ / (q * β)) * rpowSum q (D *ᵥ ξ)

/-- Definitional unfolding of `xiSimplEnergy`. -/
theorem xiSimplEnergy_def (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β : ℝ) (ξ : κ → ℝ) :
    xiSimplEnergy D σ γ q β ξ =
      (1 / 2 : ℝ) * euclidNormSq (ξ - σ) + (γ / (q * β)) * rpowSum q (D *ᵥ ξ) := rfl

/-- Nonnegativity of `xiSimplEnergy` for `0 ≤ γ`, `0 < q`, and `0 < β`. -/
theorem xiSimplEnergy_nonneg (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β : ℝ} (hγ : 0 ≤ γ)
    (hq : 0 < q) (hβ : 0 < β) (ξ : κ → ℝ) : 0 ≤ xiSimplEnergy D σ γ q β ξ := by
  rw [xiSimplEnergy_def]; exact add_nonneg (mul_nonneg (by norm_num) (euclidNormSq_nonneg _))
    (mul_nonneg (div_nonneg hγ (mul_pos hq hβ).le) (rpowSum_nonneg _ _))

/-- Smoothed `Ξ`-subproblem objective
`\widehat{\mathcal{J}}_\varepsilon(ξ) = (1 / 2) ‖ξ - σ‖₂² + (γ / (q β)) ‖D ξ‖_{q,ε}^q`
(`\label{eq:2probl_smooth}`, `paper.tex:475`). -/
def xiSmoothEnergy (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ : κ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * euclidNormSq (ξ - σ) + (γ / (q * β)) * rpowSmooth q ε (D *ᵥ ξ)

/-- Definitional unfolding of `xiSmoothEnergy`. -/
theorem xiSmoothEnergy_def (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ : κ → ℝ) :
    xiSmoothEnergy D σ γ q β ε ξ =
      (1 / 2 : ℝ) * euclidNormSq (ξ - σ) + (γ / (q * β)) * rpowSmooth q ε (D *ᵥ ξ) := rfl

/-- Nonnegativity of `xiSmoothEnergy` for `0 ≤ γ`, `0 < q`, and `0 < β`. -/
theorem xiSmoothEnergy_nonneg (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β : ℝ} (hγ : 0 ≤ γ)
    (hq : 0 < q) (hβ : 0 < β) (ε : ℝ) (ξ : κ → ℝ) : 0 ≤ xiSmoothEnergy D σ γ q β ε ξ := by
  rw [xiSmoothEnergy_def]; exact add_nonneg (mul_nonneg (by norm_num) (euclidNormSq_nonneg _))
    (mul_nonneg (div_nonneg hγ (mul_pos hq hβ).le) (rpowSmooth_nonneg _ _ _))

private lemma continuous_euclidNormSq {α : Type*} [Fintype α] :
    Continuous (euclidNormSq : (α → ℝ) → ℝ) := by
  rw [show (euclidNormSq : (α → ℝ) → ℝ) = fun x ↦ ∑ i, x i ^ 2 from
    funext fun x ↦ euclidNormSq_def x]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2

private lemma continuous_mulVec {α β : Type*} [Fintype β] (A : Matrix α β ℝ) :
    Continuous (fun ξ : β → ℝ ↦ A *ᵥ ξ) :=
  continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)

/-- Continuity of `xiSmoothEnergy D σ γ q β ε` whenever `0 ≤ q`. -/
@[fun_prop]
theorem continuous_xiSmoothEnergy (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ : ℝ) {q : ℝ} (hq : 0 ≤ q)
    (β ε : ℝ) : Continuous (xiSmoothEnergy D σ γ q β ε) := by
  rw [show xiSmoothEnergy D σ γ q β ε = fun ξ ↦
      (1 / 2 : ℝ) * euclidNormSq (ξ - σ) + (γ / (q * β)) * rpowSmooth q ε (D *ᵥ ξ) from
    funext fun ξ ↦ xiSmoothEnergy_def D σ γ q β ε ξ]
  exact (continuous_const.mul
      (continuous_euclidNormSq.comp (continuous_id.sub continuous_const))).add
    (continuous_const.mul ((continuous_rpowSmooth hq ε).comp (continuous_mulVec D)))

/-- Continuity of `xiSmoothEnergy D σ γ q β ε` for any `q : ℝ` whenever `ε ≠ 0`. -/
theorem continuous_xiSmoothEnergy_of_ne_zero (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) : Continuous (xiSmoothEnergy D σ γ q β ε) := by
  rw [show xiSmoothEnergy D σ γ q β ε = fun ξ ↦
      (1 / 2 : ℝ) * euclidNormSq (ξ - σ) + (γ / (q * β)) * rpowSmooth q ε (D *ᵥ ξ) from
    funext fun ξ ↦ xiSmoothEnergy_def D σ γ q β ε ξ]
  exact (continuous_const.mul
      (continuous_euclidNormSq.comp (continuous_id.sub continuous_const))).add
    (continuous_const.mul ((continuous_rpowSmooth_of_ne_zero q hε).comp (continuous_mulVec D)))

/-- Uniform energy approximation bound between `xiSmoothEnergy` and `xiSimplEnergy` for
`0 ≤ γ`, `0 < q ≤ 2`, and `0 < β`. -/
theorem xiSmoothEnergy_sub_xiSimplEnergy_le (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β : ℝ}
    (hγ : 0 ≤ γ) (hq0 : 0 < q) (hq2 : q ≤ 2) (hβ : 0 < β) (ε : ℝ) (ξ : κ → ℝ) :
    0 ≤ xiSmoothEnergy D σ γ q β ε ξ - xiSimplEnergy D σ γ q β ξ ∧
      xiSmoothEnergy D σ γ q β ε ξ - xiSimplEnergy D σ γ q β ξ ≤
        (γ / (q * β)) * (Fintype.card ι : ℝ) * |ε| ^ q := by
  have hdiff : xiSmoothEnergy D σ γ q β ε ξ - xiSimplEnergy D σ γ q β ξ =
      (γ / (q * β)) * (rpowSmooth q ε (D *ᵥ ξ) - rpowSum q (D *ᵥ ξ)) := by
    rw [xiSmoothEnergy_def, xiSimplEnergy_def]; ring
  have hcoef : 0 ≤ γ / (q * β) := div_nonneg hγ (mul_pos hq0 hβ).le
  rw [hdiff]
  refine ⟨mul_nonneg hcoef (sub_nonneg.mpr (rpowSum_le_rpowSmooth hq0.le ε (D *ᵥ ξ))), ?_⟩
  calc (γ / (q * β)) * (rpowSmooth q ε (D *ᵥ ξ) - rpowSum q (D *ᵥ ξ))
      ≤ (γ / (q * β)) * ((Fintype.card ι : ℝ) * |ε| ^ q) :=
        mul_le_mul_of_nonneg_left (rpowSmooth_sub_rpowSum_le hq0 hq2 ε (D *ᵥ ξ)) hcoef
    _ = (γ / (q * β)) * (Fintype.card ι : ℝ) * |ε| ^ q := by ring

private lemma hasFDerivAt_half_euclidNormSq_sub {α : Type*} [Fintype α] (σ ξ : α → ℝ) :
    HasFDerivAt (fun x : α → ℝ ↦ (1 / 2 : ℝ) * euclidNormSq (x - σ))
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (ξ - σ))) ξ := by
  have hcoord : ∀ i : α, HasFDerivAt (fun x : α → ℝ ↦ (x i - σ i) ^ 2)
      ((2 * (ξ i - σ i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) i) ξ :=
    fun i ↦ by
      have hp : HasFDerivAt (fun x : α → ℝ ↦ x i - σ i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) i) ξ :=
        ((hasFDerivAt_apply i ξ).sub (hasFDerivAt_const (σ i) ξ)).congr_fderiv (by simp)
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (ξ i - σ i)) (ξ i - σ i) := by
        simpa using hasDerivAt_pow 2 (ξ i - σ i)
      exact hsq.comp_hasFDerivAt ξ hp
  refine (((HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hcoord i).const_smul
    (1 / 2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp [euclidNormSq_def, smul_eq_mul])).congr_fderiv ?_
  ext v; simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    dotProductBilin_apply_apply, dotProduct, Finset.mul_sum, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Global Fréchet differentiability of `xiSmoothEnergy D σ γ q β ε` whenever `ε ≠ 0`. -/
theorem hasFDerivAt_xiSmoothEnergy (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (ξ : κ → ℝ) :
    HasFDerivAt (xiSmoothEnergy D σ γ q β ε)
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ
        ((ξ - σ) + (γ / (q * β)) •
          (Dᵀ *ᵥ fun j ↦ q * (D *ᵥ ξ) j * ((D *ᵥ ξ) j ^ 2 + ε ^ 2) ^ (q / 2 - 1))))) ξ := by
  have h1 := hasFDerivAt_half_euclidNormSq_sub σ ξ
  let Dlin : (κ → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin D)
  have h2 := ((hasFDerivAt_rpowSmooth hε q (D *ᵥ ξ)).comp ξ Dlin.hasFDerivAt).const_smul
    (γ / (q * β))
  refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · rw [xiSmoothEnergy_def]; rfl
  · ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, Matrix.mulVecLin_apply,
      smul_eq_mul, Dlin]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec]

/-- Simplified Fréchet derivative formula for `xiSmoothEnergy D σ γ q β ε` when `q ≠ 0` and
`ε ≠ 0`. -/
theorem hasFDerivAt_xiSmoothEnergy_of_ne_zero (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ : ℝ) {q : ℝ}
    (hq : q ≠ 0) (β : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ξ : κ → ℝ) :
    HasFDerivAt (xiSmoothEnergy D σ γ q β ε)
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ
        ((ξ - σ) + (γ / β) •
          (Dᵀ *ᵥ fun j ↦ (D *ᵥ ξ) j * ((D *ᵥ ξ) j ^ 2 + ε ^ 2) ^ (q / 2 - 1))))) ξ := by
  have hvec : (ξ - σ) + (γ / (q * β)) •
        (Dᵀ *ᵥ fun j ↦ q * (D *ᵥ ξ) j * ((D *ᵥ ξ) j ^ 2 + ε ^ 2) ^ (q / 2 - 1)) =
      (ξ - σ) + (γ / β) •
        (Dᵀ *ᵥ fun j ↦ (D *ᵥ ξ) j * ((D *ᵥ ξ) j ^ 2 + ε ^ 2) ^ (q / 2 - 1)) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; congr 1
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp
  rw [← hvec]; exact hasFDerivAt_xiSmoothEnergy D σ γ q β hε ξ

private lemma euclidNormSq_sub_box_mem {α : Type*} [Fintype α] (σ x : α → ℝ) {M : ℝ}
    (hx : (1 / 2 : ℝ) * euclidNormSq (x - σ) ≤ M) :
    x ∈ Set.pi Set.univ fun i : α ↦ Set.Icc (σ i - Real.sqrt (2 * M)) (σ i + Real.sqrt (2 * M)) :=
  fun i _ ↦ by
    rw [euclidNormSq_def] at hx; simp only [Pi.sub_apply] at hx
    have hi := Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - σ j)) (Finset.mem_univ i)
    have hle := abs_le.mp (Real.abs_le_sqrt (by linarith : (x i - σ i) ^ 2 ≤ 2 * M))
    constructor <;> linarith

/-- Global existence of a minimizer for `xiSmoothEnergy D σ γ q β ε` whenever `0 ≤ γ`, `0 < q`,
and `0 < β` (valid for every `ε : ℝ`). -/
theorem exists_isMin_xiSmoothEnergy (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β : ℝ} (hγ : 0 ≤ γ)
    (hq : 0 < q) (hβ : 0 < β) (ε : ℝ) :
    ∃ ξstar : κ → ℝ, ∀ ξ : κ → ℝ,
      xiSmoothEnergy D σ γ q β ε ξstar ≤ xiSmoothEnergy D σ γ q β ε ξ := by
  let M : ℝ := xiSmoothEnergy D σ γ q β ε 0
  let K : Set (κ → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.Icc (σ i - Real.sqrt (2 * M)) (σ i + Real.sqrt (2 * M))
  have hsub_le : ∀ ξ : κ → ℝ, xiSmoothEnergy D σ γ q β ε ξ ≤ M → ξ ∈ K := fun ξ hle ↦ by
    have hreg : 0 ≤ (γ / (q * β)) * rpowSmooth q ε (D *ᵥ ξ) :=
      mul_nonneg (div_nonneg hγ (mul_pos hq hβ).le) (rpowSmooth_nonneg _ _ _)
    rw [xiSmoothEnergy_def] at hle; exact euclidNormSq_sub_box_mem σ ξ (by linarith)
  have h0_mem : (0 : κ → ℝ) ∈ K := hsub_le 0 le_rfl
  obtain ⟨ξstar, _, hξstar_min⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
    ⟨0, h0_mem⟩ (continuous_xiSmoothEnergy D σ γ hq.le β ε).continuousOn
  refine ⟨ξstar, fun ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ K
  · exact hξstar_min hξ
  · exact (hξstar_min h0_mem).trans (not_le.mp fun hle ↦ hξ (hsub_le ξ hle)).le

private lemma half_euclidNormSq_sub_convex_id {α : Type*} [Fintype α] (σ ξ₁ ξ₂ : α → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    (1 / 2 : ℝ) * euclidNormSq ((a • ξ₁ + b • ξ₂) - σ) =
      a * ((1 / 2 : ℝ) * euclidNormSq (ξ₁ - σ)) +
        b * ((1 / 2 : ℝ) * euclidNormSq (ξ₂ - σ)) -
        (a * b / 2) * euclidNormSq (ξ₁ - ξ₂) := by
  rw [euclidNormSq_def, euclidNormSq_def, euclidNormSq_def, euclidNormSq_def]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain rfl := eq_sub_of_add_eq hab; ring

private lemma convexOn_regTerm (D : Matrix ι κ ℝ) {γ q β : ℝ} (hγ : 0 ≤ γ) (hq : 1 ≤ q)
    (hβ : 0 < β) (ε : ℝ) :
    ConvexOn ℝ Set.univ (fun ξ : κ → ℝ ↦ (γ / (q * β)) * rpowSmooth q ε (D *ᵥ ξ)) := by
  have hcomp := (convexOn_rpowSmooth_of_one_le (ι := ι) hq ε).comp_linearMap D.mulVecLin
  simpa [Set.preimage_univ, Function.comp_def, smul_eq_mul] using
    hcomp.smul (div_nonneg hγ (mul_pos (lt_of_lt_of_le zero_lt_one hq) hβ).le)

/-- Global convexity of `xiSmoothEnergy D σ γ q β ε` whenever `0 ≤ γ`, `1 ≤ q`, and `0 < β`. -/
theorem convexOn_xiSmoothEnergy_of_one_le (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β : ℝ}
    (hγ : 0 ≤ γ) (hq : 1 ≤ q) (hβ : 0 < β) (ε : ℝ) :
    ConvexOn ℝ Set.univ (xiSmoothEnergy D σ γ q β ε) := by
  have hquad : ConvexOn ℝ Set.univ (fun ξ : κ → ℝ ↦ (1 / 2 : ℝ) * euclidNormSq (ξ - σ)) := by
    refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only; rw [half_euclidNormSq_sub_convex_id σ ξ₁ ξ₂ hab]
    have hnn : 0 ≤ (a * b / 2) * euclidNormSq (ξ₁ - ξ₂) :=
      mul_nonneg (div_nonneg (mul_nonneg ha hb) zero_le_two) (euclidNormSq_nonneg _)
    simp only [smul_eq_mul]; linarith
  rw [show xiSmoothEnergy D σ γ q β ε = (fun ξ ↦ (1 / 2 : ℝ) * euclidNormSq (ξ - σ)) +
      (fun ξ ↦ (γ / (q * β)) * rpowSmooth q ε (D *ᵥ ξ)) from
    funext fun ξ ↦ xiSmoothEnergy_def D σ γ q β ε ξ]
  exact hquad.add (convexOn_regTerm D hγ hq hβ ε)

/-- `1`-strong convexity of `xiSmoothEnergy D σ γ q β ε` on `EuclideanSpace ℝ κ` whenever
`0 ≤ γ`, `1 ≤ q`, and `0 < β`. -/
theorem strongConvexOn_xiSmoothEnergy_of_one_le (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β : ℝ}
    (hγ : 0 ≤ γ) (hq : 1 ≤ q) (hβ : 0 < β) (ε : ℝ) :
    StrongConvexOn Set.univ 1 (fun ξ : EuclideanSpace ℝ κ ↦ xiSmoothEnergy D σ γ q β ε ξ) := by
  have hreg := convexOn_regTerm D hγ hq hβ ε
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  have heq : ∀ ξ : EuclideanSpace ℝ κ, xiSmoothEnergy D σ γ q β ε (WithLp.ofLp ξ) =
      (1 / 2 : ℝ) * euclidNormSq (WithLp.ofLp ξ - σ) +
        (γ / (q * β)) * rpowSmooth q ε (D *ᵥ WithLp.ofLp ξ) :=
    fun ξ ↦ xiSmoothEnergy_def D σ γ q β ε (WithLp.ofLp ξ)
  have hcoe : WithLp.ofLp (a • ξ₁ + b • ξ₂) = a • WithLp.ofLp ξ₁ + b • WithLp.ofLp ξ₂ := rfl
  dsimp only; change xiSmoothEnergy D σ γ q β ε (WithLp.ofLp (a • ξ₁ + b • ξ₂)) ≤
    a • xiSmoothEnergy D σ γ q β ε (WithLp.ofLp ξ₁) +
      b • xiSmoothEnergy D σ γ q β ε (WithLp.ofLp ξ₂) -
      a * b * ((1 / 2 : ℝ) * ‖ξ₁ - ξ₂‖ ^ 2)
  rw [heq, heq ξ₁, heq ξ₂, hcoe, half_euclidNormSq_sub_convex_id σ _ _ hab]
  have hconv := hreg.2 (mem_univ (WithLp.ofLp ξ₁)) (mem_univ (WithLp.ofLp ξ₂)) ha hb hab
  have hnorm : ‖ξ₁ - ξ₂‖ ^ 2 = euclidNormSq (WithLp.ofLp ξ₁ - WithLp.ofLp ξ₂) := by
    rw [← euclidNormSq_eq_norm_sq_toLp]; rfl
  rw [hnorm]; simp only [smul_eq_mul] at hconv ⊢; linarith

/-- Quadratic growth / `1`-strong convexity lower bound at a global minimizer `ξstar` of
`xiSmoothEnergy`: `(1 / 2) ‖ξ - ξ*‖₂² ≤ E(ξ) - E(ξ*)` for `0 ≤ γ`, `1 ≤ q`, `0 < β`. -/
theorem xiSmoothEnergy_strong_convex_min_bound (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β : ℝ}
    (hγ : 0 ≤ γ) (hq : 1 ≤ q) (hβ : 0 < β) (ε : ℝ) {ξstar : κ → ℝ}
    (hmin : ∀ ξ' : κ → ℝ, xiSmoothEnergy D σ γ q β ε ξstar ≤ xiSmoothEnergy D σ γ q β ε ξ')
    (ξ : κ → ℝ) :
    (1 / 2 : ℝ) * euclidNormSq (ξ - ξstar) ≤
      xiSmoothEnergy D σ γ q β ε ξ - xiSmoothEnergy D σ γ q β ε ξstar := by
  have hreg := convexOn_regTerm D hγ hq hβ ε
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ((1 - t) / 2) * euclidNormSq (ξ - ξstar) ≤
      xiSmoothEnergy D σ γ q β ε ξ - xiSmoothEnergy D σ γ q β ε ξstar := fun t ht ↦ by
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hmid_min := hmin ((1 - t) • ξstar + t • ξ)
    have hquad := half_euclidNormSq_sub_convex_id σ ξstar ξ hsum
    have hconv := hreg.2 (mem_univ ξstar) (mem_univ ξ) (sub_nonneg.mpr ht.2.le) ht.1.le hsum
    simp only [smul_eq_mul] at hconv
    have hcomb : xiSmoothEnergy D σ γ q β ε ((1 - t) • ξstar + t • ξ) ≤
        (1 - t) * xiSmoothEnergy D σ γ q β ε ξstar + t * xiSmoothEnergy D σ γ q β ε ξ -
          ((1 - t) * t / 2) * euclidNormSq (ξstar - ξ) := by
      rw [xiSmoothEnergy_def, xiSmoothEnergy_def, xiSmoothEnergy_def, hquad]; linarith
    rw [euclidNormSq_sub_comm] at hcomb
    exact le_of_mul_le_mul_left (by linarith :
      t * (((1 - t) / 2) * euclidNormSq (ξ - ξstar)) ≤
        t * (xiSmoothEnergy D σ γ q β ε ξ - xiSmoothEnergy D σ γ q β ε ξstar)) ht.1
  have htend : ContinuousWithinAt
      (fun t : ℝ ↦ ((1 - t) / 2) * euclidNormSq (ξ - ξstar)) (Ioi 0) 0 :=
    (by fun_prop : Continuous _).continuousWithinAt
  rw [ContinuousWithinAt, show ((1 - (0 : ℝ)) / 2) * euclidNormSq (ξ - ξstar) =
    (1 / 2 : ℝ) * euclidNormSq (ξ - ξstar) by ring] at htend
  exact le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)

/-- Existence and uniqueness of the global minimizer of `xiSmoothEnergy D σ γ q β ε` whenever
`0 ≤ γ`, `1 ≤ q`, and `0 < β`. -/
theorem existsUnique_isMin_xiSmoothEnergy_of_one_le (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β : ℝ}
    (hγ : 0 ≤ γ) (hq : 1 ≤ q) (hβ : 0 < β) (ε : ℝ) :
    ∃! ξstar : κ → ℝ, ∀ ξ : κ → ℝ,
      xiSmoothEnergy D σ γ q β ε ξstar ≤ xiSmoothEnergy D σ γ q β ε ξ := by
  obtain ⟨ξstar, hmin⟩ :=
    exists_isMin_xiSmoothEnergy D σ hγ (lt_of_lt_of_le zero_lt_one hq) hβ ε
  refine ⟨ξstar, hmin, fun ξ' hmin' ↦ ?_⟩
  have hle := xiSmoothEnergy_strong_convex_min_bound D σ hγ hq hβ ε hmin ξ'
  exact sub_eq_zero.mp (euclidNormSq_eq_zero_iff.mp (by
    linarith [euclidNormSq_nonneg (ξ' - ξstar), hmin' ξstar]))

end XiEnergy

/-! ### Section 3: Quadratic Tangent Majorant (`mmFixedAux`, `mmMajorant`) -/

section MajorantAux

variable {ι κ : Type*} [Fintype κ]

/-- Fixed-curvature auxiliary vector `\mathbf{u}^{(l)}` (`paper.tex:487`). -/
def mmFixedAux (D : Matrix ι κ ℝ) (q ε : ℝ) (ξ₀ : κ → ℝ) : ι → ℝ :=
  let uTilde := D *ᵥ ξ₀
  fun j ↦ uTilde j * (1 - ((uTilde j ^ 2 + ε ^ 2) / ε ^ 2) ^ (q / 2 - 1))

/-- Definitional unfolding of `mmFixedAux`. -/
theorem mmFixedAux_def (D : Matrix ι κ ℝ) (q ε : ℝ) (ξ₀ : κ → ℝ) :
    mmFixedAux D q ε ξ₀ =
      let uTilde := D *ᵥ ξ₀
      fun j ↦ uTilde j * (1 - ((uTilde j ^ 2 + ε ^ 2) / ε ^ 2) ^ (q / 2 - 1)) := rfl

/-- Entrywise evaluation of `mmFixedAux`. -/
@[simp, grind =]
theorem mmFixedAux_apply (D : Matrix ι κ ℝ) (q ε : ℝ) (ξ₀ : κ → ℝ) (j : ι) :
    mmFixedAux D q ε ξ₀ j =
      (D *ᵥ ξ₀) j * (1 - (((D *ᵥ ξ₀) j ^ 2 + ε ^ 2) / ε ^ 2) ^ (q / 2 - 1)) := rfl

end MajorantAux

section Majorant

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Constant term `c` (independent of `ξ` and `σ`) anchoring `mmMajorant` at `ξ = ξ₀`
(`paper.tex:491`). -/
def mmMajorantConst (D : Matrix ι κ ℝ) (γ q β ε : ℝ) (ξ₀ : κ → ℝ) : ℝ :=
  (γ / (q * β)) * rpowSmooth q ε (D *ᵥ ξ₀) -
    ((γ * ε ^ (q - 2)) / (2 * β)) *
      (euclidNormSq (D *ᵥ ξ₀) - 2 * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ ξ₀))

/-- Definitional unfolding of `mmMajorantConst`. -/
theorem mmMajorantConst_def (D : Matrix ι κ ℝ) (γ q β ε : ℝ) (ξ₀ : κ → ℝ) :
    mmMajorantConst D γ q β ε ξ₀ =
      (γ / (q * β)) * rpowSmooth q ε (D *ᵥ ξ₀) -
        ((γ * ε ^ (q - 2)) / (2 * β)) *
          (euclidNormSq (D *ᵥ ξ₀) - 2 * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ ξ₀)) := rfl

/-- Quadratic tangent majorant `\mathcal{Q}(ξ, ξ₀)` (`paper.tex:491`). -/
def mmMajorant (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ ξ₀ : κ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * euclidNormSq (ξ - σ) +
    ((γ * ε ^ (q - 2)) / (2 * β)) *
      (euclidNormSq (D *ᵥ ξ) - 2 * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ ξ)) +
    mmMajorantConst D γ q β ε ξ₀

/-- Definitional unfolding of `mmMajorant`. -/
theorem mmMajorant_def (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ ξ₀ : κ → ℝ) :
    mmMajorant D σ γ q β ε ξ ξ₀ =
      (1 / 2 : ℝ) * euclidNormSq (ξ - σ) +
        ((γ * ε ^ (q - 2)) / (2 * β)) *
          (euclidNormSq (D *ᵥ ξ) - 2 * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ ξ)) +
        mmMajorantConst D γ q β ε ξ₀ := rfl

/-- Exact majorant value match at the anchor point (`paper.tex:482`):
`mmMajorant D σ γ q β ε ξ₀ ξ₀ = xiSmoothEnergy D σ γ q β ε ξ₀`. -/
theorem mmMajorant_self (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ₀ : κ → ℝ) :
    mmMajorant D σ γ q β ε ξ₀ ξ₀ = xiSmoothEnergy D σ γ q β ε ξ₀ := by
  rw [mmMajorant_def, mmMajorantConst_def, xiSmoothEnergy_def]; ring

private lemma eps_rpow_mul_ratio (q : ℝ) {ε : ℝ} (hε : 0 < ε) (t₀ : ℝ) :
    ε ^ (q - 2) * ((t₀ ^ 2 + ε ^ 2) / ε ^ 2) ^ (q / 2 - 1) = (t₀ ^ 2 + ε ^ 2) ^ (q / 2 - 1) := by
  have he1 : ε ^ (q - 2) = (ε ^ 2) ^ (q / 2 - 1) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; ring
  rw [he1, ← Real.mul_rpow (sq_pos_of_pos hε).le (by positivity)]; congr 1; field_simp

private lemma scalar_quadratic_majorant_le {q ε : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) (hε : 0 < ε)
    (t t₀ : ℝ) :
    (1 / q) * (t ^ 2 + ε ^ 2) ^ (q / 2) - (1 / q) * (t₀ ^ 2 + ε ^ 2) ^ (q / 2) ≤
      (ε ^ (q - 2) / 2) *
        ((t ^ 2 - 2 * (t₀ * (1 - ((t₀ ^ 2 + ε ^ 2) / ε ^ 2) ^ (q / 2 - 1))) * t) -
          (t₀ ^ 2 - 2 * (t₀ * (1 - ((t₀ ^ 2 + ε ^ 2) / ε ^ 2) ^ (q / 2 - 1))) * t₀)) := by
  set p : ℝ := q / 2; set a : ℝ := t ^ 2 + ε ^ 2; set a₀ : ℝ := t₀ ^ 2 + ε ^ 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by dsimp [p]; positivity)
    (sub_nonneg.mpr (by dsimp [p]; linarith)) (div_pos ha_pos ha₀_pos).le zero_le_one
    (add_sub_cancel p 1)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow ha_pos.le ha₀_pos.le] at hamgm
  have hmul := mul_le_mul_of_nonneg_right hamgm (Real.rpow_pos_of_pos ha₀_pos p).le
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha₀_pos p).ne'] at hmul
  have hdiv : a₀ ^ (p - 1) * a₀ = a₀ ^ p := by rw [Real.rpow_sub ha₀_pos, Real.rpow_one]; field_simp
  have hdiv2 : a / a₀ * a₀ ^ p = a₀ ^ (p - 1) * a := by rw [← hdiv]; field_simp
  have ha_bound : a ^ p - a₀ ^ p ≤ p * a₀ ^ (p - 1) * (a - a₀) := by
    calc a ^ p - a₀ ^ p ≤ (p * (a / a₀) + (1 - p)) * a₀ ^ p - a₀ ^ p := by linarith
      _ = p * (a₀ ^ (p - 1) * a) - p * (a₀ ^ (p - 1) * a₀) := by rw [← hdiv2, ← hdiv]; ring
      _ = p * a₀ ^ (p - 1) * (a - a₀) := by ring
  have htang : (1 / q) * a ^ p - (1 / q) * a₀ ^ p ≤
      (1 / 2 : ℝ) * a₀ ^ (p - 1) * (t - t₀) ^ 2 + t₀ * a₀ ^ (p - 1) * (t - t₀) := by
    have h1 := mul_le_mul_of_nonneg_left ha_bound (one_div_nonneg.mpr hq0.le)
    have hdiff : a - a₀ = (t - t₀) ^ 2 + 2 * t₀ * (t - t₀) := by dsimp [a, a₀]; ring
    have hpq : (1 / q) * p = 1 / 2 := by dsimp [p]; field_simp
    calc (1 / q) * a ^ p - (1 / q) * a₀ ^ p = (1 / q) * (a ^ p - a₀ ^ p) := by ring
      _ ≤ (1 / q) * (p * a₀ ^ (p - 1) * (a - a₀)) := h1
      _ = ((1 / q) * p) * a₀ ^ (p - 1) * ((t - t₀) ^ 2 + 2 * t₀ * (t - t₀)) := by rw [hdiff]; ring
      _ = (1 / 2 : ℝ) * a₀ ^ (p - 1) * (t - t₀) ^ 2 + t₀ * a₀ ^ (p - 1) * (t - t₀) := by
          rw [hpq]; ring
  have heps_curv : a₀ ^ (p - 1) ≤ ε ^ (q - 2) := by
    rw [show ε ^ (q - 2) = (ε ^ 2) ^ (p - 1) from by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; dsimp [p]; ring]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by dsimp [a₀]; linarith [sq_nonneg t₀])
      (by dsimp [p]; linarith)
  have hcurv : (1 / 2 : ℝ) * a₀ ^ (p - 1) * (t - t₀) ^ 2 ≤ (ε ^ (q - 2) / 2) * (t - t₀) ^ 2 := by
    nlinarith [sq_nonneg (t - t₀)]
  have hrhs : (ε ^ (q - 2) / 2) *
      ((t ^ 2 - 2 * (t₀ * (1 - ((t₀ ^ 2 + ε ^ 2) / ε ^ 2) ^ (q / 2 - 1))) * t) -
        (t₀ ^ 2 - 2 * (t₀ * (1 - ((t₀ ^ 2 + ε ^ 2) / ε ^ 2) ^ (q / 2 - 1))) * t₀)) =
      (ε ^ (q - 2) / 2) * (t - t₀) ^ 2 + t₀ * a₀ ^ (p - 1) * (t - t₀) := by
    dsimp only [a₀, p]; linear_combination t₀ * (t - t₀) * (eps_rpow_mul_ratio q hε t₀)
  rw [hrhs]; exact htang.trans (by linarith)

/-- Global quadratic majorization (`paper.tex:481`):
`xiSmoothEnergy D σ γ q β ε ξ ≤ mmMajorant D σ γ q β ε ξ ξ₀` for all `0 < q ≤ 2`, `0 < ε`,
`0 ≤ γ`, and `0 < β`. -/
theorem xiSmoothEnergy_le_mmMajorant (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β ε : ℝ} (hq0 : 0 < q)
    (hq2 : q ≤ 2) (hε : 0 < ε) (hγ : 0 ≤ γ) (hβ : 0 < β) (ξ ξ₀ : κ → ℝ) :
    xiSmoothEnergy D σ γ q β ε ξ ≤ mmMajorant D σ γ q β ε ξ ξ₀ := by
  have hdiff : mmMajorant D σ γ q β ε ξ ξ₀ - xiSmoothEnergy D σ γ q β ε ξ =
      (γ / β) * ∑ j : ι, ((ε ^ (q - 2) / 2) *
          (((D *ᵥ ξ) j ^ 2 - 2 * mmFixedAux D q ε ξ₀ j * (D *ᵥ ξ) j) -
            ((D *ᵥ ξ₀) j ^ 2 - 2 * mmFixedAux D q ε ξ₀ j * (D *ᵥ ξ₀) j)) -
          ((1 / q) * ((D *ᵥ ξ) j ^ 2 + ε ^ 2) ^ (q / 2) -
            (1 / q) * ((D *ᵥ ξ₀) j ^ 2 + ε ^ 2) ^ (q / 2))) := by
    have h1 : mmMajorant D σ γ q β ε ξ ξ₀ - xiSmoothEnergy D σ γ q β ε ξ =
        ((γ * ε ^ (q - 2)) / (2 * β)) *
          ((euclidNormSq (D *ᵥ ξ) - 2 * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ ξ)) -
            (euclidNormSq (D *ᵥ ξ₀) - 2 * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ ξ₀))) -
        (γ / (q * β)) * (rpowSmooth q ε (D *ᵥ ξ) - rpowSmooth q ε (D *ᵥ ξ₀)) := by
      rw [mmMajorant_def, mmMajorantConst_def, xiSmoothEnergy_def]; ring
    rw [h1, euclidNormSq_def, euclidNormSq_def, dotProduct, dotProduct, rpowSmooth_def,
      rpowSmooth_def]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp
  rw [← sub_nonneg, hdiff]
  exact mul_nonneg (div_nonneg hγ hβ.le) (Finset.sum_nonneg fun j _ ↦
    sub_nonneg.mpr (scalar_quadratic_majorant_le hq0 hq2 hε ((D *ᵥ ξ) j) ((D *ᵥ ξ₀) j)))

/-- Exact Fréchet derivative of `ξ ↦ mmMajorant D σ γ q β ε ξ ξ₀`. -/
theorem hasFDerivAt_mmMajorant (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ₀ ξ : κ → ℝ) :
    HasFDerivAt (fun x ↦ mmMajorant D σ γ q β ε x ξ₀)
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ
        ((ξ - σ) + (γ * ε ^ (q - 2) / β) • (Dᵀ *ᵥ (D *ᵥ ξ - mmFixedAux D q ε ξ₀))))) ξ := by
  let η : ℝ := γ * ε ^ (q - 2) / β
  let Dlin : (κ → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin D)
  have h1 := hasFDerivAt_half_euclidNormSq_sub σ ξ
  have h2a : HasFDerivAt (fun x : κ → ℝ ↦ (1 / 2 : ℝ) * euclidNormSq (D *ᵥ x))
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (Dᵀ *ᵥ (D *ᵥ ξ)))) ξ := by
    refine ((hasFDerivAt_half_euclidNormSq_sub (0 : ι → ℝ) (D *ᵥ ξ)).comp ξ
      Dlin.hasFDerivAt |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_fderiv
      ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      dotProductBilin_apply_apply, sub_zero, Matrix.mulVecLin_apply, Dlin]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have h2b : HasFDerivAt (fun x : κ → ℝ ↦ dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ x))
      (LinearMap.toContinuousLinearMap
        (dotProductBilin ℝ ℝ (Dᵀ *ᵥ mmFixedAux D q ε ξ₀))) ξ := by
    let L : (κ → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (Dᵀ *ᵥ mmFixedAux D q ε ξ₀))
    exact L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [L, dotProductBilin_apply_apply, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec])
  refine ((h1.add (((h2a.const_smul 2).sub (h2b.const_smul 2)).const_smul (η / 2))).add_const
    (mmMajorantConst D γ q β ε ξ₀) |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      rw [mmMajorant_def]; dsimp [η]; ring)).congr_fderiv ?_
  ext v; simp only [add_apply, sub_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
    dotProductBilin_apply_apply, smul_eq_mul, Matrix.mulVec_sub, add_dotProduct, smul_dotProduct,
    sub_dotProduct]; dsimp [η]; ring

/-- Exact tangent derivative matching at the anchor point (`paper.tex:483`):
`fderiv ℝ (fun ξ ↦ mmMajorant D σ γ q β ε ξ ξ₀) ξ₀ = fderiv ℝ (xiSmoothEnergy D σ γ q β ε) ξ₀`. -/
theorem fderiv_mmMajorant_self (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ : ℝ) {q : ℝ} (hq : 0 < q)
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) (ξ₀ : κ → ℝ) :
    fderiv ℝ (fun ξ ↦ mmMajorant D σ γ q β ε ξ ξ₀) ξ₀ =
      fderiv ℝ (xiSmoothEnergy D σ γ q β ε) ξ₀ := by
  rw [(hasFDerivAt_mmMajorant D σ γ q β ε ξ₀ ξ₀).fderiv,
    (hasFDerivAt_xiSmoothEnergy_of_ne_zero D σ γ hq.ne' β hε.ne' ξ₀).fderiv]
  have hvec : (ξ₀ - σ) + (γ * ε ^ (q - 2) / β) • (Dᵀ *ᵥ (D *ᵥ ξ₀ - mmFixedAux D q ε ξ₀)) =
      (ξ₀ - σ) + (γ / β) •
        (Dᵀ *ᵥ fun j ↦ (D *ᵥ ξ₀) j * ((D *ᵥ ξ₀) j ^ 2 + ε ^ 2) ^ (q / 2 - 1)) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.sub_apply, mmFixedAux_apply]
    have heps := eps_rpow_mul_ratio q hε ((D *ᵥ ξ₀) j)
    calc (γ * ε ^ (q - 2) / β) * (Dᵀ i j * ((D *ᵥ ξ₀) j -
          (D *ᵥ ξ₀) j * (1 - (((D *ᵥ ξ₀) j ^ 2 + ε ^ 2) / ε ^ 2) ^ (q / 2 - 1))))
        = (γ / β) * (Dᵀ i j * ((D *ᵥ ξ₀) j *
            (ε ^ (q - 2) * (((D *ᵥ ξ₀) j ^ 2 + ε ^ 2) / ε ^ 2) ^ (q / 2 - 1)))) := by ring
      _ = (γ / β) * (Dᵀ i j * ((D *ᵥ ξ₀) j * ((D *ᵥ ξ₀) j ^ 2 + ε ^ 2) ^ (q / 2 - 1))) := by
          rw [heps]
  rw [hvec]

/-- Hypothesis-sharpness for `q ≤ 2`: whenever `2 < q`, `0 < ε`, `0 < γ`, `0 < β`, and `D ≠ 0`,
the quadratic majorant inequality `xiSmoothEnergy ... ξ ≤ mmMajorant ... ξ ξ₀` fails for large
`ξ`. -/
theorem not_xiSmoothEnergy_le_mmMajorant_of_two_lt (D : Matrix ι κ ℝ) (hD : D ≠ 0) (σ ξ₀ : κ → ℝ)
    {q ε γ β : ℝ} (hq : 2 < q) (hε : 0 < ε) (hγ : 0 < γ) (hβ : 0 < β) :
    ¬ ∀ ξ : κ → ℝ, xiSmoothEnergy D σ γ q β ε ξ ≤ mmMajorant D σ γ q β ε ξ ξ₀ := by
  classical
  obtain ⟨i₀, j₀, hDij⟩ : ∃ i₀ : ι, ∃ j₀ : κ, D i₀ j₀ ≠ 0 := by
    by_contra h0; apply hD; ext i j; push Not at h0; exact h0 i j
  let v : κ → ℝ := Pi.single j₀ 1
  have hDv : (D *ᵥ v) i₀ = D i₀ j₀ := by simp [v]
  set c₀ : ℝ := (γ / (q * β)) * |D i₀ j₀| ^ q; have hc₀ : 0 < c₀ := by positivity
  set A : ℝ := ((γ * ε ^ (q - 2)) / (2 * β)) * euclidNormSq (D *ᵥ v)
  set B : ℝ := ((γ * ε ^ (q - 2)) / β) * |dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ v)|
  set C : ℝ := |mmMajorantConst D γ q β ε ξ₀|; set M : ℝ := A + B + C + 1
  obtain ⟨t, ht1, htM⟩ := ((tendsto_rpow_atTop (sub_pos.mpr hq)).eventually
    (Ioi_mem_atTop (M / c₀))).and (Ici_mem_atTop (1 : ℝ)) |>.exists
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one htM
  have hct : M < c₀ * t ^ (q - 2) := by
    have := mul_lt_mul_of_pos_left ht1 hc₀; rwa [mul_div_cancel₀ _ hc₀.ne'] at this
  have hE_ge : c₀ * t ^ q ≤ (γ / (q * β)) * rpowSmooth q ε (D *ᵥ (t • v)) := by
    rw [rpowSmooth_def, Finset.mul_sum]
    refine le_trans ?_ (Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
      (Finset.mem_univ i₀))
    have hsq : ((t * D i₀ j₀) ^ 2) ^ (q / 2) = |D i₀ j₀| ^ q * t ^ q := by
      rw [mul_pow, ← sq_abs (D i₀ j₀), ← sq_abs t, abs_of_pos ht_pos,
        Real.mul_rpow (sq_nonneg t) (sq_nonneg _), ← Real.rpow_natCast t 2,
        ← Real.rpow_natCast |D i₀ j₀| 2, ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul (abs_nonneg _)]
      simp [show (2 : ℝ) * (q / 2) = q by ring, mul_comm]
    have hterm : |D i₀ j₀| ^ q * t ^ q ≤ ((D *ᵥ (t • v)) i₀ ^ 2 + ε ^ 2) ^ (q / 2) := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hDv, ← hsq]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ε]) (by positivity)
    exact (mul_le_mul_of_nonneg_left hterm (by positivity)).trans_eq' (by dsimp [c₀]; ring)
  have hQ_le : ((γ * ε ^ (q - 2)) / (2 * β)) *
      (euclidNormSq (D *ᵥ (t • v)) - 2 * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ (t • v))) +
      mmMajorantConst D γ q β ε ξ₀ ≤ M * t ^ 2 := by
    rw [Matrix.mulVec_smul, euclidNormSq_smul, dotProduct_smul, smul_eq_mul]
    have h1 : -(t * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ v)) ≤
        t * |dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ v)| := by
      nlinarith [neg_le_abs (dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ v))]
    have hdot_le : -((γ * ε ^ (q - 2)) / (2 * β)) *
        (2 * (t * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ v))) ≤ B * t := by
      calc -((γ * ε ^ (q - 2)) / (2 * β)) *
            (2 * (t * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ v)))
          = ((γ * ε ^ (q - 2)) / β) * -(t * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ v)) := by ring
        _ ≤ ((γ * ε ^ (q - 2)) / β) * (t * |dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ v)|) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = B * t := by dsimp [B]; ring
    have ht_le_sq : t ≤ t ^ 2 := by nlinarith [htM]
    have h1_le_sq : 1 ≤ t ^ 2 := by nlinarith [htM]
    have hBt : B * t ≤ B * t ^ 2 := mul_le_mul_of_nonneg_left ht_le_sq (by dsimp [B]; positivity)
    have hCt : mmMajorantConst D γ q β ε ξ₀ ≤ C * t ^ 2 :=
      (le_abs_self _).trans (by dsimp [C]; nlinarith [abs_nonneg (mmMajorantConst D γ q β ε ξ₀)])
    dsimp [A, M] at hdot_le ⊢; nlinarith
  have hlt : M * t ^ 2 < c₀ * t ^ q := by
    have h2 : t ^ (q - 2) * t ^ (2 : ℕ) = t ^ q := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; ring
    calc M * t ^ 2 < (c₀ * t ^ (q - 2)) * t ^ 2 :=
          mul_lt_mul_of_pos_right hct (sq_pos_of_pos ht_pos)
      _ = c₀ * t ^ q := by rw [← h2]; ring
  intro hall; have hle := hall (t • v); rw [xiSmoothEnergy_def, mmMajorant_def] at hle; linarith

/-- Concrete `2 × 1` Neumann Laplacian counterexample to majorization for every `q > 2`. -/
theorem exists_not_xiSmoothEnergy_le_mmMajorant_of_two_lt {q ε γ β : ℝ} (hq : 2 < q)
    (hε : 0 < ε) (hγ : 0 < γ) (hβ : 0 < β) :
    ∃ (σ ξ₀ ξ : Fin 2 × Fin 1 → ℝ),
      mmMajorant (Matrix.rectNeumannLaplacian2D 2 1) σ γ q β ε ξ ξ₀ <
        xiSmoothEnergy (Matrix.rectNeumannLaplacian2D 2 1) σ γ q β ε ξ := by
  have hD : Matrix.rectNeumannLaplacian2D 2 1 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun M : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ ↦ M (0, 0) (0, 0)) h0
    rw [Matrix.rectNeumannLaplacian2D_apply, Matrix.neumannLaplacian1D_two] at hval; simp at hval
  have hnot := not_xiSmoothEnergy_le_mmMajorant_of_two_lt
    (Matrix.rectNeumannLaplacian2D 2 1) hD 0 0 hq hε hγ hβ
  push Not at hnot; obtain ⟨ξ, hξ⟩ := hnot; exact ⟨0, 0, ξ, hξ⟩

end Majorant

/-! ### Section 4: Least-Squares Reformulation, Normal Equations, and 2D DCT-II Step -/

section NormalEqAndStep

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Least-squares reformulation (`paper.tex:496–498`) of `mmMajorant`:
for `0 ≤ η := γ * ε ^ (q - 2) / β`, `mmMajorant` equals
`(1 / 2) ‖[I; √η D] ξ - [σ; √η u₀]‖₂² + const`. -/
theorem mmMajorant_eq_leastSquares (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β ε : ℝ}
    (hη : 0 ≤ γ * ε ^ (q - 2) / β) (ξ ξ₀ : κ → ℝ) :
    let η : ℝ := γ * ε ^ (q - 2) / β
    mmMajorant D σ γ q β ε ξ ξ₀ =
      (1 / 2 : ℝ) * euclidNormSq
        (Matrix.fromRows (1 : Matrix κ κ ℝ) (Real.sqrt η • D) *ᵥ ξ -
          Sum.elim σ (Real.sqrt η • mmFixedAux D q ε ξ₀)) +
        (mmMajorantConst D γ q β ε ξ₀ - (η / 2) * euclidNormSq (mmFixedAux D q ε ξ₀)) := by
  intro η; rw [Matrix.fromRows_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hsum : euclidNormSq
      (Sum.elim ξ (Real.sqrt η • (D *ᵥ ξ)) - Sum.elim σ (Real.sqrt η • mmFixedAux D q ε ξ₀)) =
      ∑ i : κ, (Sum.elim ξ (Real.sqrt η • (D *ᵥ ξ)) (Sum.inl i) -
          Sum.elim σ (Real.sqrt η • mmFixedAux D q ε ξ₀) (Sum.inl i)) ^ 2 +
        ∑ j : ι, (Sum.elim ξ (Real.sqrt η • (D *ᵥ ξ)) (Sum.inr j) -
          Sum.elim σ (Real.sqrt η • mmFixedAux D q ε ξ₀) (Sum.inr j)) ^ 2 := by
    rw [euclidNormSq_def, Fintype.sum_sum_type]; rfl
  have h1 : ∑ i : κ, (Sum.elim ξ (Real.sqrt η • (D *ᵥ ξ)) (Sum.inl i) -
      Sum.elim σ (Real.sqrt η • mmFixedAux D q ε ξ₀) (Sum.inl i)) ^ 2 = euclidNormSq (ξ - σ) := by
    rw [euclidNormSq_def]; simp [Pi.sub_apply]
  have h2 : ∑ j : ι, (Sum.elim ξ (Real.sqrt η • (D *ᵥ ξ)) (Sum.inr j) -
      Sum.elim σ (Real.sqrt η • mmFixedAux D q ε ξ₀) (Sum.inr j)) ^ 2 =
      η * (euclidNormSq (D *ᵥ ξ) - 2 * dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ ξ) +
        euclidNormSq (mmFixedAux D q ε ξ₀)) := by
    simp only [euclidNormSq_def, dotProduct, mul_sub, mul_add, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    calc (Real.sqrt η * (D *ᵥ ξ) j - Real.sqrt η * mmFixedAux D q ε ξ₀ j) ^ 2
        = Real.sqrt η ^ 2 * ((D *ᵥ ξ) j ^ 2 - 2 * (mmFixedAux D q ε ξ₀ j * (D *ᵥ ξ) j) +
            mmFixedAux D q ε ξ₀ j ^ 2) := by ring
      _ = _ := by rw [Real.sq_sqrt hη]; ring
  rw [hsum, h1, h2, mmMajorant_def]; dsimp [η]; ring

private lemma mmMajorant_sub_eq_dotProduct_add (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ)
    (ξ ξ₁ ξ₀ : κ → ℝ) :
    let η : ℝ := γ * ε ^ (q - 2) / β
    mmMajorant D σ γ q β ε ξ ξ₀ - mmMajorant D σ γ q β ε ξ₁ ξ₀ =
      dotProduct ((1 + η • (Dᵀ * D)) *ᵥ ξ₁ - (σ + η • (Dᵀ *ᵥ mmFixedAux D q ε ξ₀)))
        (ξ - ξ₁) +
        (1 / 2 : ℝ) * euclidNormSq (ξ - ξ₁) + (η / 2) * euclidNormSq (D *ᵥ (ξ - ξ₁)) := by
  intro η; rw [mmMajorant_def, mmMajorant_def]
  have h1 : euclidNormSq (ξ - σ) - euclidNormSq (ξ₁ - σ) =
      2 * dotProduct (ξ₁ - σ) (ξ - ξ₁) + euclidNormSq (ξ - ξ₁) := by
    simp only [euclidNormSq_def, dotProduct, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : euclidNormSq (D *ᵥ ξ) - euclidNormSq (D *ᵥ ξ₁) =
      2 * dotProduct (D *ᵥ ξ₁) (D *ᵥ (ξ - ξ₁)) + euclidNormSq (D *ᵥ (ξ - ξ₁)) := by
    simp only [euclidNormSq_def, dotProduct, Matrix.mulVec_sub, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ ξ) -
      dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ ξ₁) =
      dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ (ξ - ξ₁)) := by rw [Matrix.mulVec_sub, dotProduct_sub]
  have h4 : dotProduct ((1 + η • (Dᵀ * D)) *ᵥ ξ₁ - (σ + η • (Dᵀ *ᵥ mmFixedAux D q ε ξ₀)))
      (ξ - ξ₁) = dotProduct (ξ₁ - σ) (ξ - ξ₁) +
        η * (dotProduct (D *ᵥ ξ₁) (D *ᵥ (ξ - ξ₁)) -
          dotProduct (mmFixedAux D q ε ξ₀) (D *ᵥ (ξ - ξ₁))) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have hsplit : (ξ₁ + η • (Dᵀ *ᵥ (D *ᵥ ξ₁))) - (σ + η • (Dᵀ *ᵥ mmFixedAux D q ε ξ₀)) =
        (ξ₁ - σ) + η • ((Dᵀ *ᵥ (D *ᵥ ξ₁)) - (Dᵀ *ᵥ mmFixedAux D q ε ξ₀)) := by
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul,
      Matrix.mulVec_transpose, Matrix.mulVec_transpose, sub_dotProduct,
      ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
  rw [h4]; dsimp [η]; linear_combination (1 / 2 : ℝ) * h1 + (η / 2) * h2 - η * h3

/-- Normal-equation optimality characterization (`paper.tex:502`): for `0 ≤ η`, `ξ₁` minimizes
`ξ ↦ mmMajorant D σ γ q β ε ξ ξ₀` iff `(1 + η • (Dᵀ * D)) *ᵥ ξ₁ = σ + η • (Dᵀ *ᵥ u₀)`. -/
theorem isMin_mmMajorant_iff_normalEq (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β ε : ℝ}
    (hη : 0 ≤ γ * ε ^ (q - 2) / β) (ξ₀ ξ₁ : κ → ℝ) :
    (∀ ξ : κ → ℝ, mmMajorant D σ γ q β ε ξ₁ ξ₀ ≤ mmMajorant D σ γ q β ε ξ ξ₀) ↔
      let η : ℝ := γ * ε ^ (q - 2) / β
      (1 + η • (Dᵀ * D)) *ᵥ ξ₁ = σ + η • (Dᵀ *ᵥ mmFixedAux D q ε ξ₀) := by
  dsimp only; constructor
  · intro hmin
    have hloc : IsLocalMin (fun x ↦ mmMajorant D σ γ q β ε x ξ₀) ξ₁ := Eventually.of_forall hmin
    have hf0 := hloc.hasFDerivAt_eq_zero (hasFDerivAt_mmMajorant D σ γ q β ε ξ₀ ξ₁)
    let r : κ → ℝ := (1 + (γ * ε ^ (q - 2) / β) • (Dᵀ * D)) *ᵥ ξ₁ -
      (σ + (γ * ε ^ (q - 2) / β) • (Dᵀ *ᵥ mmFixedAux D q ε ξ₀))
    have hgrad : (ξ₁ - σ) + (γ * ε ^ (q - 2) / β) • (Dᵀ *ᵥ (D *ᵥ ξ₁ - mmFixedAux D q ε ξ₀)) =
        r := by
      dsimp [r]; rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdot0 : dotProduct r r = 0 := by
      have hval := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L r) hf0
      rw [LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, hgrad] at hval
      simpa using hval
    exact sub_eq_zero.mp (euclidNormSq_eq_zero_iff.mp (by rw [euclidNormSq_eq_dotProduct, hdot0]))
  · intro heq ξ
    have hsub := mmMajorant_sub_eq_dotProduct_add D σ γ q β ε ξ ξ₁ ξ₀
    dsimp only at hsub; rw [heq, sub_self, zero_dotProduct, zero_add] at hsub
    have hnn : 0 ≤ (1 / 2 : ℝ) * euclidNormSq (ξ - ξ₁) +
        ((γ * ε ^ (q - 2) / β) / 2) * euclidNormSq (D *ᵥ (ξ - ξ₁)) :=
      add_nonneg (mul_nonneg (by norm_num) (euclidNormSq_nonneg _))
        (mul_nonneg (div_nonneg hη zero_le_two) (euclidNormSq_nonneg _))
    linarith

private lemma posDef_one_add_smul_transpose_mul {α β : Type*} [Fintype α] [Finite β]
    [DecidableEq β] (A : Matrix α β ℝ) {η : ℝ} (hη : 0 ≤ η) : (1 + η • (Aᵀ * A)).PosDef := by
  have hgram : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact Matrix.PosDef.one.add_posSemidef (hgram.smul hη)

/-- One Majorization–Minimization update step for an arbitrary regularization matrix `D`
(`paper.tex:502`): `mmStep D σ γ q β ε ξ₀ = (1 + η • (Dᵀ * D))⁻¹ *ᵥ (σ + η • (Dᵀ *ᵥ u₀))`. -/
def mmStep (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ₀ : κ → ℝ) : κ → ℝ :=
  let η : ℝ := γ * ε ^ (q - 2) / β
  (1 + η • (Dᵀ * D))⁻¹ *ᵥ (σ + η • (Dᵀ *ᵥ mmFixedAux D q ε ξ₀))

/-- Definitional unfolding of `mmStep`. -/
theorem mmStep_def (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ₀ : κ → ℝ) :
    mmStep D σ γ q β ε ξ₀ =
      let η : ℝ := γ * ε ^ (q - 2) / β
      (1 + η • (Dᵀ * D))⁻¹ *ᵥ (σ + η • (Dᵀ *ᵥ mmFixedAux D q ε ξ₀)) := rfl

/-- `mmStep D σ γ q β ε ξ₀` solves the normal equations whenever `0 ≤ η`. -/
theorem mmStep_normalEq (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β ε : ℝ}
    (hη : 0 ≤ γ * ε ^ (q - 2) / β) (ξ₀ : κ → ℝ) :
    let η : ℝ := γ * ε ^ (q - 2) / β
    (1 + η • (Dᵀ * D)) *ᵥ mmStep D σ γ q β ε ξ₀ = σ + η • (Dᵀ *ᵥ mmFixedAux D q ε ξ₀) := by
  dsimp only
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_one_add_smul_transpose_mul D hη).isUnit
  rw [mmStep_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Uniqueness characterization of `mmStep`: for `0 ≤ η`, `ξ₁` minimizes
`ξ ↦ mmMajorant D σ γ q β ε ξ ξ₀` if and only if `ξ₁ = mmStep D σ γ q β ε ξ₀`. -/
theorem isMin_mmMajorant_iff_mmStep (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β ε : ℝ}
    (hη : 0 ≤ γ * ε ^ (q - 2) / β) (ξ₀ ξ₁ : κ → ℝ) :
    (∀ ξ : κ → ℝ, mmMajorant D σ γ q β ε ξ₁ ξ₀ ≤ mmMajorant D σ γ q β ε ξ ξ₀) ↔
      ξ₁ = mmStep D σ γ q β ε ξ₀ := by
  rw [isMin_mmMajorant_iff_normalEq D σ hη ξ₀ ξ₁]; dsimp only; constructor
  · intro heq
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_one_add_smul_transpose_mul D hη).isUnit
    calc ξ₁ = ((1 + (γ * ε ^ (q - 2) / β) • (Dᵀ * D))⁻¹ *
          (1 + (γ * ε ^ (q - 2) / β) • (Dᵀ * D))) *ᵥ ξ₁ := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = mmStep D σ γ q β ε ξ₀ := by rw [← Matrix.mulVec_mulVec, heq, mmStep_def]
  · intro h; rw [h]; exact mmStep_normalEq D σ hη ξ₀

/-- Continuity of `ξ₀ ↦ mmStep D σ γ q β ε ξ₀` whenever `ε ≠ 0`. -/
theorem continuous_mmStep (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Continuous (mmStep D σ γ q β ε) := by
  let η : ℝ := γ * ε ^ (q - 2) / β
  rw [show mmStep D σ γ q β ε = fun ξ₀ ↦
      (1 + η • (Dᵀ * D))⁻¹ *ᵥ (σ + η • (Dᵀ *ᵥ mmFixedAux D q ε ξ₀)) from
    funext fun ξ₀ ↦ mmStep_def D σ γ q β ε ξ₀]
  have haux : Continuous (mmFixedAux D q ε) := by
    refine continuous_pi fun j ↦ ?_
    have hu : Continuous fun ξ₀ : κ → ℝ ↦ (D *ᵥ ξ₀) j :=
      (continuous_apply j).comp (continuous_mulVec D)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
    exact hu.mul (continuous_const.sub (Continuous.rpow_const
      (((hu.pow 2).add continuous_const).div_const (ε ^ 2)) fun _ ↦
        Or.inl (div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hε2) hε2).ne'))
  exact (continuous_mulVec _).comp
    (continuous_const.add (((continuous_mulVec Dᵀ).comp haux).const_smul η))

/-- Closed-form 2D DCT-II Majorization–Minimization step for the Neumann Laplacian
(`paper.tex:510`, `\label{eq:fact}`). -/
def mmNeumannStep (n N : ℕ) (σ : Fin N × Fin n → ℝ) (γ q β ε : ℝ)
    (ξ₀ : Fin N × Fin n → ℝ) : Fin N × Fin n → ℝ :=
  let η : ℝ := γ * ε ^ (q - 2) / β
  Matrix.rectDctTwoMatrix2D N n *ᵥ (fun k ↦
    (1 + η * Matrix.rectNeumannLaplacian2DEig N n k ^ 2)⁻¹ *
      ((Matrix.rectDctTwoMatrix2D N n)ᵀ *ᵥ
        (σ + η • ((Matrix.rectNeumannLaplacian2D N n)ᵀ *ᵥ
          mmFixedAux (Matrix.rectNeumannLaplacian2D N n) q ε ξ₀))) k)

/-- Definitional unfolding of `mmNeumannStep`. -/
theorem mmNeumannStep_def (n N : ℕ) (σ : Fin N × Fin n → ℝ) (γ q β ε : ℝ)
    (ξ₀ : Fin N × Fin n → ℝ) :
    mmNeumannStep n N σ γ q β ε ξ₀ =
      let η : ℝ := γ * ε ^ (q - 2) / β
      Matrix.rectDctTwoMatrix2D N n *ᵥ (fun k ↦
        (1 + η * Matrix.rectNeumannLaplacian2DEig N n k ^ 2)⁻¹ *
          ((Matrix.rectDctTwoMatrix2D N n)ᵀ *ᵥ
            (σ + η • ((Matrix.rectNeumannLaplacian2D N n)ᵀ *ᵥ
              mmFixedAux (Matrix.rectNeumannLaplacian2D N n) q ε ξ₀))) k) := rfl

/-- Equality of the 2D DCT-II step `mmNeumannStep` with `mmStep (Matrix.rectNeumannLaplacian2D N n)`
whenever `0 ≤ η`. -/
theorem mmNeumannStep_eq_mmStep (n N : ℕ) (σ : Fin N × Fin n → ℝ) {γ q β ε : ℝ}
    (hη : 0 ≤ γ * ε ^ (q - 2) / β) (ξ₀ : Fin N × Fin n → ℝ) :
    mmNeumannStep n N σ γ q β ε ξ₀ = mmStep (Matrix.rectNeumannLaplacian2D N n) σ γ q β ε ξ₀ := by
  let η : ℝ := γ * ε ^ (q - 2) / β; let D := Matrix.rectNeumannLaplacian2D N n
  have hnorm : Matrix.rectNeumannNormalOp N n η *ᵥ mmStep D σ γ q β ε ξ₀ =
      σ + η • (Dᵀ *ᵥ mmFixedAux D q ε ξ₀) := by
    rw [Matrix.rectNeumannNormalOp_def]; exact mmStep_normalEq D σ hη ξ₀
  exact ((Matrix.rectNeumannNormalOp_mulVec_solve N n hη (mmStep D σ γ q β ε ξ₀) _).mp hnorm).symm

/-- Exact optimality equivalence for `mmNeumannStep`: for `0 ≤ η`, `ξ₁` minimizes the Neumann
quadratic tangent majorant if and only if `ξ₁ = mmNeumannStep n N σ γ q β ε ξ₀`. -/
theorem isMin_mmMajorant_neumann_iff (n N : ℕ) (σ : Fin N × Fin n → ℝ) {γ q β ε : ℝ}
    (hη : 0 ≤ γ * ε ^ (q - 2) / β) (ξ₀ ξ₁ : Fin N × Fin n → ℝ) :
    (∀ ξ : Fin N × Fin n → ℝ,
      mmMajorant (Matrix.rectNeumannLaplacian2D N n) σ γ q β ε ξ₁ ξ₀ ≤
        mmMajorant (Matrix.rectNeumannLaplacian2D N n) σ γ q β ε ξ ξ₀) ↔
      ξ₁ = mmNeumannStep n N σ γ q β ε ξ₀ := by
  rw [isMin_mmMajorant_iff_mmStep _ σ hη ξ₀ ξ₁, mmNeumannStep_eq_mmStep n N σ hη ξ₀]

end NormalEqAndStep

/-! ### Section 5: Convergence of the MM Iteration (`mmIter`) -/

section MMConvergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- `l`-th Majorization–Minimization iterate starting from `ξ₀` (`paper.tex:469`, `algo:final`). -/
def mmIter (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ₀ : κ → ℝ) (l : ℕ) : κ → ℝ :=
  (mmStep D σ γ q β ε)^[l] ξ₀

/-- Definitional unfolding of `mmIter`. -/
theorem mmIter_def (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ₀ : κ → ℝ) (l : ℕ) :
    mmIter D σ γ q β ε ξ₀ l = (mmStep D σ γ q β ε)^[l] ξ₀ := rfl

/-- Zero-th iterate `mmIter ... 0 = ξ₀`. -/
@[simp, grind =]
theorem mmIter_zero (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ₀ : κ → ℝ) :
    mmIter D σ γ q β ε ξ₀ 0 = ξ₀ := rfl

/-- Successor recurrence `mmIter ... (l + 1) = mmStep ... (mmIter ... l)`. -/
theorem mmIter_succ (D : Matrix ι κ ℝ) (σ : κ → ℝ) (γ q β ε : ℝ) (ξ₀ : κ → ℝ) (l : ℕ) :
    mmIter D σ γ q β ε ξ₀ (l + 1) = mmStep D σ γ q β ε (mmIter D σ γ q β ε ξ₀ l) :=
  Function.iterate_succ_apply' _ _ _

/-- Quadratic sufficient-decrease bound for one MM step:
`(1 / 2) ‖ξ_{l+1} - ξ_l‖₂² ≤ E(ξ_l) - E(ξ_{l+1})` for all `0 < q ≤ 2`, `0 < ε`, `0 ≤ γ`,
`0 < β`. -/
theorem half_euclidNormSq_sub_le_xiSmoothEnergy_mmIter (D : Matrix ι κ ℝ) (σ : κ → ℝ)
    {γ q β ε : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) (hε : 0 < ε) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (ξ₀ : κ → ℝ) (l : ℕ) :
    (1 / 2 : ℝ) * euclidNormSq (mmIter D σ γ q β ε ξ₀ (l + 1) - mmIter D σ γ q β ε ξ₀ l) ≤
      xiSmoothEnergy D σ γ q β ε (mmIter D σ γ q β ε ξ₀ l) -
        xiSmoothEnergy D σ γ q β ε (mmIter D σ γ q β ε ξ₀ (l + 1)) := by
  have hη : 0 ≤ γ * ε ^ (q - 2) / β := by positivity
  let x₀ := mmIter D σ γ q β ε ξ₀ l; let x₁ := mmIter D σ γ q β ε ξ₀ (l + 1)
  have hmaj := xiSmoothEnergy_le_mmMajorant D σ hq0 hq2 hε hγ hβ x₁ x₀
  have hself := mmMajorant_self D σ γ q β ε x₀
  have hsub := mmMajorant_sub_eq_dotProduct_add D σ γ q β ε x₀ x₁ x₀
  have hnorm : (1 + (γ * ε ^ (q - 2) / β) • (Dᵀ * D)) *ᵥ x₁ =
      σ + (γ * ε ^ (q - 2) / β) • (Dᵀ *ᵥ mmFixedAux D q ε x₀) := by
    rw [show x₁ = mmStep D σ γ q β ε x₀ from mmIter_succ D σ γ q β ε ξ₀ l]
    exact mmStep_normalEq D σ hη x₀
  dsimp only at hsub
  rw [hnorm, sub_self, zero_dotProduct, zero_add, euclidNormSq_sub_comm x₀ x₁] at hsub
  have hnn : 0 ≤ ((γ * ε ^ (q - 2) / β) / 2) * euclidNormSq (D *ᵥ (x₀ - x₁)) :=
    mul_nonneg (div_nonneg hη zero_le_two) (euclidNormSq_nonneg _)
  change (1 / 2 : ℝ) * euclidNormSq (x₁ - x₀) ≤
    xiSmoothEnergy D σ γ q β ε x₀ - xiSmoothEnergy D σ γ q β ε x₁
  linarith

/-- Monotonicity of `xiSmoothEnergy` along MM iterates for `0 < q ≤ 2`, `0 < ε`, `0 ≤ γ`,
`0 < β`. -/
theorem xiSmoothEnergy_mmIter_antitone (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β ε : ℝ} (hq0 : 0 < q)
    (hq2 : q ≤ 2) (hε : 0 < ε) (hγ : 0 ≤ γ) (hβ : 0 < β) (ξ₀ : κ → ℝ) :
    Antitone (fun l ↦ xiSmoothEnergy D σ γ q β ε (mmIter D σ γ q β ε ξ₀ l)) :=
  antitone_nat_of_succ_le fun l ↦ by
    have hstep := half_euclidNormSq_sub_le_xiSmoothEnergy_mmIter D σ hq0 hq2 hε hγ hβ ξ₀ l
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (euclidNormSq_nonneg (mmIter D σ γ q β ε ξ₀ (l + 1) - mmIter D σ γ q β ε ξ₀ l))]

/-- Vanishing squared step differences `euclidNormSq (x_{l+1} - x_l) → 0` along MM iterates. -/
theorem tendsto_mmIter_step_diff_zero (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β ε : ℝ} (hq0 : 0 < q)
    (hq2 : q ≤ 2) (hε : 0 < ε) (hγ : 0 ≤ γ) (hβ : 0 < β) (ξ₀ : κ → ℝ) :
    Tendsto (fun l ↦ euclidNormSq (mmIter D σ γ q β ε ξ₀ (l + 1) - mmIter D σ γ q β ε ξ₀ l))
      atTop (𝓝 0) := by
  let E : ℕ → ℝ := fun l ↦ xiSmoothEnergy D σ γ q β ε (mmIter D σ γ q β ε ξ₀ l)
  have hE := tendsto_atTop_ciInf (xiSmoothEnergy_mmIter_antitone D σ hq0 hq2 hε hγ hβ ξ₀)
    ⟨0, by rintro _ ⟨l, rfl⟩; exact xiSmoothEnergy_nonneg D σ hγ hq0 hβ ε _⟩
  have hhalf : Tendsto (fun l ↦ (1 / 2 : ℝ) *
      euclidNormSq (mmIter D σ γ q β ε ξ₀ (l + 1) - mmIter D σ γ q β ε ξ₀ l)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hE.sub (hE.comp (tendsto_add_atTop_nat 1)))
      (fun l ↦ mul_nonneg (by norm_num) (euclidNormSq_nonneg _))
      (half_euclidNormSq_sub_le_xiSmoothEnergy_mmIter D σ hq0 hq2 hε hγ hβ ξ₀)
  simpa using hhalf.const_mul 2

private lemma tendsto_coord_zero_of_euclidNormSq {α : Type*} [Fintype α] {y : ℕ → α → ℝ}
    (hy : Tendsto (fun l ↦ euclidNormSq (y l)) atTop (𝓝 0)) : Tendsto y atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]; intro i
  have hsq : Tendsto (fun l ↦ y l i ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy (fun l ↦ sq_nonneg _)
      fun l ↦ by
        rw [euclidNormSq_def]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have habs : Tendsto (fun l ↦ |y l i|) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hsq
  exact (tendsto_zero_iff_abs_tendsto_zero (y · i)).mpr habs

private lemma fderiv_xiSmoothEnergy_eq_zero_of_mapClusterPt_mmIter (D : Matrix ι κ ℝ) (σ : κ → ℝ)
    {γ q β ε : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) (hε : 0 < ε) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (ξ₀ ξlim : κ → ℝ) (hclust : MapClusterPt ξlim atTop (mmIter D σ γ q β ε ξ₀)) :
    fderiv ℝ (xiSmoothEnergy D σ γ q β ε) ξlim = 0 := by
  have hη : 0 ≤ γ * ε ^ (q - 2) / β := by positivity
  let g : (κ → ℝ) → (κ → ℝ) := fun y ↦ mmStep D σ γ q β ε y - y
  have hg_cont : Continuous g := (continuous_mmStep D σ γ q β hε.ne').sub continuous_id
  have hstep : Tendsto (g ∘ mmIter D σ γ q β ε ξ₀) atTop (𝓝 0) := by
    rw [show g ∘ mmIter D σ γ q β ε ξ₀ = fun l ↦
        mmIter D σ γ q β ε ξ₀ (l + 1) - mmIter D σ γ q β ε ξ₀ l from
      funext fun l ↦ by dsimp [g]; rw [mmIter_succ]]
    exact tendsto_coord_zero_of_euclidNormSq
      (tendsto_mmIter_step_diff_zero D σ hq0 hq2 hε hγ hβ ξ₀)
  obtain ⟨ψ, hψ_mono, hψ_tendsto⟩ := hclust.tendsto_subseq
  have hfix : mmStep D σ γ q β ε ξlim = ξlim := sub_eq_zero.mp (tendsto_nhds_unique
    ((hg_cont.tendsto ξlim).comp hψ_tendsto) (hstep.comp hψ_mono.tendsto_atTop))
  have hmin : ∀ ξ : κ → ℝ, mmMajorant D σ γ q β ε ξlim ξlim ≤ mmMajorant D σ γ q β ε ξ ξlim :=
    (isMin_mmMajorant_iff_mmStep D σ hη ξlim ξlim).mpr hfix.symm
  have hloc : IsLocalMin (fun ξ ↦ mmMajorant D σ γ q β ε ξ ξlim) ξlim := Eventually.of_forall hmin
  rw [← fderiv_mmMajorant_self D σ γ hq0 β hε ξlim,
    (hasFDerivAt_mmMajorant D σ γ q β ε ξlim ξlim).fderiv,
    hloc.hasFDerivAt_eq_zero (hasFDerivAt_mmMajorant D σ γ q β ε ξlim ξlim)]

/-- **General MM subsequence convergence and cluster-point stationarity** (`paper.tex:469`):
for ALL `0 < q ≤ 2`, `0 < ε`, `0 ≤ γ`, `0 < β`, `mmIter D σ γ q β ε ξ₀` is uniformly bounded,
admits a convergent subsequence converging to a stationary point `ξ*`
(`fderiv ℝ (xiSmoothEnergy D σ γ q β ε) ξ* = 0`), and every cluster point of `mmIter` is
stationary. -/
theorem exists_subseq_tendsto_fderiv_xiSmoothEnergy_mmIter (D : Matrix ι κ ℝ) (σ : κ → ℝ)
    {γ q β ε : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) (hε : 0 < ε) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (ξ₀ : κ → ℝ) :
    (∃ M ≥ 0, ∀ l : ℕ, euclidNormSq (mmIter D σ γ q β ε ξ₀ l) ≤ M) ∧
      (∃ (φ : ℕ → ℕ) (ξstar : κ → ℝ),
        StrictMono φ ∧ Tendsto (fun k ↦ mmIter D σ γ q β ε ξ₀ (φ k)) atTop (𝓝 ξstar) ∧
        fderiv ℝ (xiSmoothEnergy D σ γ q β ε) ξstar = 0) ∧
      (∀ ξlim : κ → ℝ, MapClusterPt ξlim atTop (mmIter D σ γ q β ε ξ₀) →
        fderiv ℝ (xiSmoothEnergy D σ γ q β ε) ξlim = 0) := by
  let x : ℕ → κ → ℝ := mmIter D σ γ q β ε ξ₀
  have hanti := xiSmoothEnergy_mmIter_antitone D σ hq0 hq2 hε hγ hβ ξ₀
  let E₀ : ℝ := xiSmoothEnergy D σ γ q β ε ξ₀; let R : ℝ := Real.sqrt (2 * E₀)
  have hx_sub : ∀ l : ℕ, (1 / 2 : ℝ) * euclidNormSq (x l - σ) ≤ E₀ := fun l ↦ by
    have hle := hanti (Nat.zero_le l)
    have hreg : 0 ≤ (γ / (q * β)) * rpowSmooth q ε (D *ᵥ x l) :=
      mul_nonneg (div_nonneg hγ (mul_pos hq0 hβ).le) (rpowSmooth_nonneg _ _ _)
    change xiSmoothEnergy D σ γ q β ε (x l) ≤ E₀ at hle; rw [xiSmoothEnergy_def] at hle; linarith
  let K : Set (κ → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (σ i - R) (σ i + R)
  have hx_mem : ∀ l, x l ∈ K := fun l ↦ euclidNormSq_sub_box_mem σ (x l) (hx_sub l)
  have hM : ∃ M ≥ 0, ∀ l : ℕ, euclidNormSq (x l) ≤ M := by
    refine ⟨∑ i : κ, (|σ i| + R) ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun l ↦ ?_⟩
    rw [euclidNormSq_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := hx_mem l i (mem_univ i)
    rw [← sq_abs (x l i)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hle.1, neg_abs_le (σ i)], by linarith [hle.2, le_abs_self (σ i)]⟩) 2
  obtain ⟨ξstar, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hx_mem
  have hstat := fderiv_xiSmoothEnergy_eq_zero_of_mapClusterPt_mmIter D σ hq0 hq2 hε hγ hβ ξ₀
  exact ⟨hM, ⟨φ, ξstar, hφ_mono, hφ_tendsto,
      hstat ξstar (hφ_tendsto.mapClusterPt.of_comp hφ_mono.tendsto_atTop)⟩,
    fun ξlim hclust ↦ hstat ξlim hclust⟩

/-- **Full-sequence MM convergence to the unique global minimizer for `1 ≤ q ≤ 2`**:
when `1 ≤ q`, `q ≤ 2`, `0 < ε`, `0 ≤ γ`, and `0 < β`, the entire sequence `mmIter D σ γ q β ε ξ₀`
converges to the unique global minimizer `ξ*` of `xiSmoothEnergy D σ γ q β ε`. -/
theorem tendsto_isMin_xiSmoothEnergy_mmIter_of_one_le (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β ε : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hε : 0 < ε) (hγ : 0 ≤ γ) (hβ : 0 < β) (ξ₀ : κ → ℝ) :
    ∃ ξstar : κ → ℝ,
      (∀ ξ : κ → ℝ, xiSmoothEnergy D σ γ q β ε ξstar ≤ xiSmoothEnergy D σ γ q β ε ξ) ∧
      (∀ ξ' : κ → ℝ,
        (∀ ξ : κ → ℝ, xiSmoothEnergy D σ γ q β ε ξ' ≤ xiSmoothEnergy D σ γ q β ε ξ) →
          ξ' = ξstar) ∧
      Tendsto (mmIter D σ γ q β ε ξ₀) atTop (𝓝 ξstar) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  obtain ⟨_, ⟨φ, ξstar, hφ_mono, hφ_tendsto, hf0⟩, _⟩ :=
    exists_subseq_tendsto_fderiv_xiSmoothEnergy_mmIter D σ hq0 hq2 hε hγ hβ ξ₀
  have hconv := convexOn_xiSmoothEnergy_of_one_le D σ hγ hq1 hβ ε
  have hmin : ∀ ξ : κ → ℝ,
      xiSmoothEnergy D σ γ q β ε ξstar ≤ xiSmoothEnergy D σ γ q β ε ξ := fun ξ ↦ by
    have hfd : HasFDerivAt (xiSmoothEnergy D σ γ q β ε) (0 : (κ → ℝ) →L[ℝ] ℝ)
        (ξstar + (0 : ℝ) • (ξ - ξstar)) := by
      rw [zero_smul, add_zero, ← hf0]
      exact (hasFDerivAt_xiSmoothEnergy D σ γ q β hε.ne' ξstar).differentiableAt.hasFDerivAt
    let g : ℝ → ℝ := fun t ↦ xiSmoothEnergy D σ γ q β ε (ξstar + t • (ξ - ξstar))
    have hg0 : HasDerivAt g 0 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ ξstar + t • (ξ - ξstar)) (ξ - ξstar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ξ - ξstar)).const_add ξstar
      simpa [g, Function.comp_def] using (hfd.comp_hasDerivAt 0 hline)
    have hslope_le : ∀ t ∈ Ioo (0 : ℝ) 1,
        slope g 0 t ≤ xiSmoothEnergy D σ γ q β ε ξ - xiSmoothEnergy D σ γ q β ε ξstar :=
      fun t ht ↦ by
        have hc := hconv.2 (mem_univ ξstar) (mem_univ ξ) (sub_nonneg.mpr ht.2.le) ht.1.le
          (sub_add_cancel 1 t)
        have hxy : (1 - t) • ξstar + t • ξ = ξstar + t • (ξ - ξstar) := by module
        simp only [smul_eq_mul] at hc; rw [hxy] at hc; rw [slope_def_field, sub_zero]
        dsimp only [g]; rw [zero_smul, add_zero]; exact (div_le_iff₀ ht.1).mpr (by linarith)
    linarith [le_of_tendsto_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hg0).mono_left
      (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))) tendsto_const_nhds
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope_le)]
  have huniq : ∀ ξ' : κ → ℝ,
      (∀ ξ : κ → ℝ, xiSmoothEnergy D σ γ q β ε ξ' ≤ xiSmoothEnergy D σ γ q β ε ξ) →
      ξ' = ξstar := fun ξ' hmin' ↦ by
    have hle := xiSmoothEnergy_strong_convex_min_bound D σ hγ hq1 hβ ε hmin ξ'
    exact sub_eq_zero.mp (euclidNormSq_eq_zero_iff.mp (by
      linarith [euclidNormSq_nonneg (ξ' - ξstar), hmin' ξstar]))
  let E : ℕ → ℝ := fun l ↦ xiSmoothEnergy D σ γ q β ε (mmIter D σ γ q β ε ξ₀ l)
  let E_star : ℝ := xiSmoothEnergy D σ γ q β ε ξstar
  have hE_anti := xiSmoothEnergy_mmIter_antitone D σ hq0 hq2 hε hγ hβ ξ₀
  have hE_subseq : Tendsto (fun k ↦ E (φ k)) atTop (𝓝 E_star) :=
    ((continuous_xiSmoothEnergy D σ γ hq0.le β ε).tendsto ξstar).comp hφ_tendsto
  have hE_full : Tendsto E atTop (𝓝 E_star) := by
    rw [Metric.tendsto_atTop] at hE_subseq ⊢; intro δ hδ
    obtain ⟨k₀, hk₀⟩ := hE_subseq δ hδ; refine ⟨φ k₀, fun l hl ↦ ?_⟩
    have hlo : E_star ≤ E l := hmin _; have hhi : E l ≤ E (φ k₀) := hE_anti hl
    have hk := hk₀ k₀ le_rfl; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmin _))] at hk
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
  have hsq_tendsto : Tendsto (fun l ↦ euclidNormSq (mmIter D σ γ q β ε ξ₀ l - ξstar))
      atTop (𝓝 0) := by
    have hhalf : Tendsto (fun l ↦ (1 / 2 : ℝ) *
        euclidNormSq (mmIter D σ γ q β ε ξ₀ l - ξstar)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hE_full.sub_const E_star)
        (fun l ↦ mul_nonneg (by norm_num) (euclidNormSq_nonneg _))
        (fun l ↦ xiSmoothEnergy_strong_convex_min_bound D σ hγ hq1 hβ ε hmin _)
    simpa using hhalf.const_mul 2
  exact ⟨ξstar, hmin, huniq, by
    simpa [sub_add_cancel] using (tendsto_coord_zero_of_euclidNormSq hsq_tendsto).add_const ξstar⟩

end MMConvergence

/-! ### Section 6: Joint Intended-Domain Non-Vacuity Witness -/

section Witness

private lemma fderiv_xiSmoothEnergy_self_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : Matrix ι κ ℝ) (σ : κ → ℝ) {γ q β ε : ℝ} (hγ : 0 < γ) (hq : 0 < q) (hβ : 0 < β)
    (hε : ε ≠ 0) (hDσ : D *ᵥ σ ≠ 0) :
    fderiv ℝ (xiSmoothEnergy D σ γ q β ε) σ ≠ 0 := by
  intro hf0
  have heval := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L σ) hf0
  rw [(hasFDerivAt_xiSmoothEnergy_of_ne_zero D σ γ hq.ne' β hε σ).fderiv] at heval
  simp only [sub_self, zero_add, LinearMap.coe_toContinuousLinearMap',
    dotProductBilin_apply_apply, zero_apply, Matrix.mulVec_transpose] at heval
  rw [smul_dotProduct, ← Matrix.dotProduct_mulVec, smul_eq_mul] at heval
  have hsum : dotProduct (fun j ↦ (D *ᵥ σ) j * ((D *ᵥ σ) j ^ 2 + ε ^ 2) ^ (q / 2 - 1))
      (D *ᵥ σ) = ∑ j : ι, (D *ᵥ σ) j ^ 2 * ((D *ᵥ σ) j ^ 2 + ε ^ 2) ^ (q / 2 - 1) := by
    rw [dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum] at heval; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hDσ
  have hj₀_pos : 0 < (D *ᵥ σ) j₀ ^ 2 * ((D *ᵥ σ) j₀ ^ 2 + ε ^ 2) ^ (q / 2 - 1) :=
    mul_pos (sq_pos_of_ne_zero hj₀) (Real.rpow_pos_of_pos (by positivity) _)
  have hsum_pos : 0 < ∑ j : ι, (D *ᵥ σ) j ^ 2 * ((D *ᵥ σ) j ^ 2 + ε ^ 2) ^ (q / 2 - 1) :=
    lt_of_lt_of_le hj₀_pos (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (sq_nonneg ((D *ᵥ σ) j))
        (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg ε)) _))
      (Finset.mem_univ j₀))
  linarith [mul_pos (div_pos hγ hβ) hsum_pos]

/-- Joint intended-domain non-vacuity witness on the `2 × 2` Neumann Laplacian (`n = 2, N = 2`)
with nonconstant `σ`:
1. at `q = 1 / 2` (nonconvex `0 < q < 1`), `mmNeumannStep` satisfies exact DCT-II normal-equation
   optimality, achieves strict energy decrease in a single step from `ξ₀ = σ`, and the MM
   iteration admits a convergent subsequence to a stationary point `ξ*₁`; and
2. at `q = 1` (convex `1 ≤ q ≤ 2`), `mmNeumannStep` achieves strict energy decrease in one step
   and the full MM sequence converges to the unique global minimizer `ξ*₂` of `xiSmoothEnergy`. -/
theorem exists_mm_neumann_witness :
    ∃ (σ : Fin 2 × Fin 2 → ℝ) (ξstar₁ ξstar₂ : Fin 2 × Fin 2 → ℝ) (φ : ℕ → ℕ),
      σ (0, 0) ≠ σ (1, 0) ∧
      let D := Matrix.rectNeumannLaplacian2D 2 2
      let ξ₁ := mmNeumannStep 2 2 σ 1 (1 / 2) 1 1 σ
      let ξ₂ := mmNeumannStep 2 2 σ 1 1 1 1 σ
      (∀ ξ, mmMajorant D σ 1 (1 / 2) 1 1 ξ₁ σ ≤ mmMajorant D σ 1 (1 / 2) 1 1 ξ σ) ∧
      Matrix.rectNeumannNormalOp 2 2 (1 * (1 : ℝ) ^ ((1 / 2 : ℝ) - 2) / 1) *ᵥ ξ₁ =
        σ + (1 * (1 : ℝ) ^ ((1 / 2 : ℝ) - 2) / 1) • (Dᵀ *ᵥ mmFixedAux D (1 / 2) 1 σ) ∧
      xiSmoothEnergy D σ 1 (1 / 2) 1 1 ξ₁ < xiSmoothEnergy D σ 1 (1 / 2) 1 1 σ ∧
      StrictMono φ ∧
      Tendsto (fun k ↦ mmIter D σ 1 (1 / 2) 1 1 σ (φ k)) atTop (𝓝 ξstar₁) ∧
      fderiv ℝ (xiSmoothEnergy D σ 1 (1 / 2) 1 1) ξstar₁ = 0 ∧
      (∀ ξ, mmMajorant D σ 1 1 1 1 ξ₂ σ ≤ mmMajorant D σ 1 1 1 1 ξ σ) ∧
      Matrix.rectNeumannNormalOp 2 2 (1 * (1 : ℝ) ^ ((1 : ℝ) - 2) / 1) *ᵥ ξ₂ =
        σ + (1 * (1 : ℝ) ^ ((1 : ℝ) - 2) / 1) • (Dᵀ *ᵥ mmFixedAux D 1 1 σ) ∧
      xiSmoothEnergy D σ 1 1 1 1 ξ₂ < xiSmoothEnergy D σ 1 1 1 1 σ ∧
      (∀ ξ, xiSmoothEnergy D σ 1 1 1 1 ξstar₂ ≤ xiSmoothEnergy D σ 1 1 1 1 ξ) ∧
      (∀ ξ', (∀ ξ, xiSmoothEnergy D σ 1 1 1 1 ξ' ≤ xiSmoothEnergy D σ 1 1 1 1 ξ) →
        ξ' = ξstar₂) ∧
      Tendsto (mmIter D σ 1 1 1 1 σ) atTop (𝓝 ξstar₂) := by
  let σ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.rectNeumannLaplacian2D 2 2
  have hσ_nc : σ (0, 0) ≠ σ (1, 0) := by simp [σ]
  have hDσ0 : (D *ᵥ σ) (0, 0) = 2 := by
    simp only [D, Matrix.mulVec, dotProduct, Matrix.rectNeumannLaplacian2D_apply,
      Matrix.neumannLaplacian1D_two]
    rw [Finset.sum_eq_single ((0 : Fin 2), (0 : Fin 2))]
    · simp [σ]; norm_num
    · intro p _ hp; simp [σ, hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hDσ_ne : D *ᵥ σ ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (0, 0); rw [hDσ0, Pi.zero_apply] at hval; norm_num at hval
  have hstep_dec : ∀ {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2),
      let ξ₁ := mmNeumannStep 2 2 σ 1 q 1 1 σ
      (∀ ξ, mmMajorant D σ 1 q 1 1 ξ₁ σ ≤ mmMajorant D σ 1 q 1 1 ξ σ) ∧
      Matrix.rectNeumannNormalOp 2 2 (1 * (1 : ℝ) ^ (q - 2) / 1) *ᵥ ξ₁ =
        σ + (1 * (1 : ℝ) ^ (q - 2) / 1) • (Dᵀ *ᵥ mmFixedAux D q 1 σ) ∧
      xiSmoothEnergy D σ 1 q 1 1 ξ₁ < xiSmoothEnergy D σ 1 q 1 1 σ := fun {q} hq0 hq2 ↦ by
    have hη : 0 ≤ (1 : ℝ) * (1 : ℝ) ^ (q - 2) / 1 := by positivity
    let ξ₁ := mmNeumannStep 2 2 σ 1 q 1 1 σ
    have hopt := (isMin_mmMajorant_neumann_iff 2 2 σ hη σ ξ₁).mpr rfl
    have heq_step := mmNeumannStep_eq_mmStep 2 2 σ hη σ
    have hnorm : Matrix.rectNeumannNormalOp 2 2 (1 * (1 : ℝ) ^ (q - 2) / 1) *ᵥ ξ₁ =
        σ + (1 * (1 : ℝ) ^ (q - 2) / 1) • (Dᵀ *ᵥ mmFixedAux D q 1 σ) := by
      dsimp only [ξ₁]; rw [Matrix.rectNeumannNormalOp_def, heq_step]; exact mmStep_normalEq D σ hη σ
    have hne : ξ₁ ≠ σ := fun heq ↦ by
      have hminσ : ∀ ξ, mmMajorant D σ 1 q 1 1 σ σ ≤ mmMajorant D σ 1 q 1 1 ξ σ := by
        simpa [heq] using hopt
      have hloc : IsLocalMin (fun ξ ↦ mmMajorant D σ 1 q 1 1 ξ σ) σ := Eventually.of_forall hminσ
      have hfderiv : fderiv ℝ (xiSmoothEnergy D σ 1 q 1 1) σ = 0 := by
        rw [← fderiv_mmMajorant_self D σ 1 hq0 1 zero_lt_one σ,
          (hasFDerivAt_mmMajorant D σ 1 q 1 1 σ σ).fderiv,
          hloc.hasFDerivAt_eq_zero (hasFDerivAt_mmMajorant D σ 1 q 1 1 σ σ)]
      exact fderiv_xiSmoothEnergy_self_ne_zero D σ zero_lt_one hq0 zero_lt_one one_ne_zero hDσ_ne
        hfderiv
    have hdec := half_euclidNormSq_sub_le_xiSmoothEnergy_mmIter D σ hq0 hq2 zero_lt_one
      zero_le_one zero_lt_one σ 0
    rw [mmIter_succ, mmIter_zero, ← heq_step] at hdec
    have hpos : 0 < (1 / 2 : ℝ) * euclidNormSq (ξ₁ - σ) :=
      mul_pos (by norm_num) (lt_of_le_of_ne (euclidNormSq_nonneg _)
        (fun h0 ↦ hne (sub_eq_zero.mp (euclidNormSq_eq_zero_iff.mp h0.symm))))
    exact ⟨hopt, hnorm, by linarith⟩
  obtain ⟨hopt1, hnorm1, hdec1⟩ := hstep_dec (q := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hopt2, hnorm2, hdec2⟩ := hstep_dec (q := 1) (by norm_num) (by norm_num)
  obtain ⟨_, ⟨φ, ξstar₁, hφ_mono, hφ_tendsto, hf0₁⟩, _⟩ :=
    exists_subseq_tendsto_fderiv_xiSmoothEnergy_mmIter D σ (q := 1 / 2) (by norm_num) (by norm_num)
      zero_lt_one zero_le_one zero_lt_one σ
  obtain ⟨ξstar₂, hmin₂, huniq₂, htend₂⟩ :=
    tendsto_isMin_xiSmoothEnergy_mmIter_of_one_le D σ (q := 1) le_rfl (by norm_num) zero_lt_one
      zero_le_one zero_lt_one σ
  exact ⟨σ, ξstar₁, ξstar₂, φ, hσ_nc, hopt1, hnorm1, hdec1, hφ_mono, hφ_tendsto, hf0₁,
    hopt2, hnorm2, hdec2, hmin₂, huniq₂, htend₂⟩

end Witness

end Papers.arxiv_2107_00384

end

end
