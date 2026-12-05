module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison

import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import PaperLib.Probability.LogSobolev.Gaussian
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Johnson–Lindenstrauss Embeddings and Gaussian JLT Sketches

Formalization of the JLT framework and Gaussian JLT construction of Section 2.4.2
(``) of Cartis and Roberts, *Scalable Subspace Methods for
Derivative-Free Nonlinear Least-Squares Optimization* (`arXiv:2102.12016`): the `IsJLT`
definition and witness API, dimension-free Gaussian JLT instantiation (`gaussianJLTMatrix`),
well-alignment bridge at `(1 - α_Q, δ_S)`, Gaussian operator-norm Lipschitz concentration
(`LogSobolev.Gaussian` + Gordon–Chevet), and rejection-sampling conditioning (`condOnEvent` and
`ProbabilityTheory.cond`).

## Main declarations

* `IsJLT`, `isJLT_def`, `isJLT_iff`, `not_isJLT_zero`, `exists_isJLT_gaussianJLTMatrix_witness`
* `gaussianJLTMatrix`, `gaussianJLTMatrix_def`, `gaussianJLTMatrix_apply`,
  `continuous_gaussianJLTMatrix`, `measurable_gaussianJLTMatrix`, `isJLT_gaussianJLTMatrix`
* `wellAligned_transpose_of_isJLT`, `wellAligned_gaussianJLTMatrix`
* `l2_opNorm_le_frobenius`, `lipschitzWith_opNorm_gaussianJLTMatrix`,
  `integral_opNorm_gaussianJLTMatrix_le`, `measureReal_opNorm_gaussianJLTMatrix_gt_le`,
  `exists_opNorm_bound_gaussianJLTMatrix`
* `condOnEvent`, `condOnEvent_def`, `isProbabilityMeasure_condOnEvent`, `measureReal_condOnEvent`,
  `cond_wellAligned_and_opNorm_le_of_isJLT`, `condOnEvent_wellAligned_and_opNorm_le_of_isJLT`,
  `conditioned_gaussianJLTMatrix_sketch`

## Source correspondence

* `dfbgn.tex` (`arXiv:2102.12016`), Section 2.4.2
  (``, lines 943–971).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

private lemma continuous_toEuclideanLin_apply {m n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.toEuclideanLin v := by
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun M ↦ M.toEuclideanLin v
      map_add' := fun A B ↦ by simp [map_add]
      map_smul' := fun c A ↦ by simp [map_smul] }
  exact LinearMap.continuous_of_finiteDimensional L

section JohnsonLindenstraussEmbeddings

/-- A random matrix `S : Ω → Matrix (Fin p) (Fin n) ℝ` under measure `P` is an `(ε, δ)`-JLT
(`0 < ε < 1`, `0 < δ < 1`) if for every fixed `v : EuclideanSpace ℝ (Fin n)`,
`P.real {ω | (1 - ε) * ‖v‖^2 ≤ ‖(S ω).toEuclideanLin v‖^2 ≤ (1 + ε) * ‖v‖^2} ≥ 1 - δ`. -/
def IsJLT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    (S : Ω → Matrix (Fin p) (Fin n) ℝ) (ε δ : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
    ∀ v : EuclideanSpace ℝ (Fin n),
      1 - δ ≤ P.real {ω | (1 - ε) * ‖v‖ ^ 2 ≤ ‖(S ω).toEuclideanLin v‖ ^ 2 ∧
        ‖(S ω).toEuclideanLin v‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2}

/-- Definitional unfolding of `IsJLT`. -/
theorem isJLT_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    (S : Ω → Matrix (Fin p) (Fin n) ℝ) (ε δ : ℝ) :
    IsJLT P S ε δ ↔ 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧ ∀ v : EuclideanSpace ℝ (Fin n),
      1 - δ ≤ P.real {ω | (1 - ε) * ‖v‖ ^ 2 ≤ ‖(S ω).toEuclideanLin v‖ ^ 2 ∧
        ‖(S ω).toEuclideanLin v‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2} := Iff.rfl

/-- Simplification characterization of `IsJLT`. -/
@[simp, grind =]
theorem isJLT_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p n : ℕ}
    {S : Ω → Matrix (Fin p) (Fin n) ℝ} {ε δ : ℝ} :
    IsJLT P S ε δ ↔ 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧ ∀ v : EuclideanSpace ℝ (Fin n),
      1 - δ ≤ P.real {ω | (1 - ε) * ‖v‖ ^ 2 ≤ ‖(S ω).toEuclideanLin v‖ ^ 2 ∧
        ‖(S ω).toEuclideanLin v‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2} := Iff.rfl

/-- Scaled Gaussian JLT matrix `S = (1 / √p) • G` with i.i.d. `N(0, 1/p)` entries when `G` is
standard Gaussian. -/
def gaussianJLTMatrix (p n : ℕ) (G : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (1 / √(p : ℝ)) • G

/-- Definitional unfolding of `gaussianJLTMatrix`. -/
theorem gaussianJLTMatrix_def (p n : ℕ) (G : Matrix (Fin p) (Fin n) ℝ) :
    gaussianJLTMatrix p n G = (1 / √(p : ℝ)) • G := rfl

/-- Entrywise evaluation of `gaussianJLTMatrix`. -/
@[simp, grind =]
theorem gaussianJLTMatrix_apply (p n : ℕ) (G : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (j : Fin n) :
    gaussianJLTMatrix p n G i j = (1 / √(p : ℝ)) * G i j := rfl

/-- Continuity of `gaussianJLTMatrix p n`. -/
@[continuity, fun_prop]
theorem continuous_gaussianJLTMatrix (p n : ℕ) : Continuous (gaussianJLTMatrix p n) :=
  (continuous_const_smul (1 / √(p : ℝ))).congr fun G ↦ (gaussianJLTMatrix_def p n G).symm

/-- Measurability of `gaussianJLTMatrix p n`. -/
@[fun_prop]
theorem measurable_gaussianJLTMatrix (p n : ℕ) : Measurable (gaussianJLTMatrix p n) :=
  (continuous_gaussianJLTMatrix p n).measurable

private lemma gaussianJLTMatrix_toEuclideanLin_apply (p n : ℕ) (G : Matrix (Fin p) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (gaussianJLTMatrix p n G).toEuclideanLin v =
      ProbabilityTheory.gaussianProjectionLinearMap (fun i j ↦ G i j) v := by
  ext i; rw [ProbabilityTheory.gaussianProjectionLinearMap_apply]
  change (∑ j : Fin n, (1 / √(p : ℝ)) * G i j * v j) = _
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma measurePreserving_stdGaussianMatrix_to_gaussianMatrixMeasure (p n : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin p) (Fin n) ℝ ↦ fun i j ↦ G i j)
      (TauCeti.Probability.stdGaussianMatrix p n)
      (ProbabilityTheory.jlGaussianMatrixMeasure p n) := by
  have h1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix p n
  let e : Fin p × Fin n ≃ (Σ _ : Fin p, Fin n) := (Equiv.sigmaEquivProd (Fin p) (Fin n)).symm
  have h2 : MeasurePreserving
      (fun f : Fin p × Fin n → ℝ ↦ fun q : (Σ _ : Fin p, Fin n) ↦ f (e.symm q))
      (Measure.pi fun _ : Fin p × Fin n ↦ gaussianReal (0 : ℝ) 1)
      (Measure.pi fun _ : (Σ _ : Fin p, Fin n) ↦ gaussianReal (0 : ℝ) 1) :=
    (measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin p, Fin n) ↦ gaussianReal (0 : ℝ) 1) e).congr
      (by fun_prop) (ae_of_all _ fun f ↦ by
        funext q; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, e])
  have h3 := TauCeti.measurePreserving_piCurry (fun _ : Fin p ↦ fun _ : Fin n ↦ gaussianReal 0 1)
  have hcomp : MeasurePreserving (fun G : Matrix (Fin p) (Fin n) ℝ ↦ fun i j ↦ G i j)
      (TauCeti.Probability.stdGaussianMatrix p n)
      (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) :=
    ((h3.comp h2).comp h1).congr
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
      (ae_of_all _ fun G ↦ by funext i j; rfl)
  simpa only [ProbabilityTheory.jlGaussianMatrixMeasure_def] using hcomp

/-- Dimension-free Gaussian JLT instantiation: for `0 < ε < 1`, `0 < δ < 1`, and
`p ≥ 2 * log (2 / δ) / (ε ^ 2 / 2 - ε ^ 3 / 3)` (independent of the ambient dimension `n`),
`gaussianJLTMatrix p n` under `stdGaussianMatrix p n` is an `(ε, δ)`-JLT. -/
theorem isJLT_gaussianJLTMatrix {p n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hp : 2 * Real.log (2 / δ) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ p) :
    IsJLT (TauCeti.Probability.stdGaussianMatrix p n) (gaussianJLTMatrix p n) ε δ := by
  refine ⟨hε0, hε1, hδ0, hδ1, fun v ↦ ?_⟩
  have hdenom : 0 < ε ^ 2 / 2 - ε ^ 3 / 3 := by
    have h1 : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have h2 : 0 < 1 / 2 - ε / 3 := by linarith
    nlinarith
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hp_ge_one : 1 ≤ p :=
    Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (div_pos (by positivity) hdenom) hp))
  have hexp_le : 2 * Real.exp (-(p : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤ δ := by
    have h1 : 2 * Real.log (2 / δ) ≤ p * (ε ^ 2 / 2 - ε ^ 3 / 3) := (div_le_iff₀ hdenom).mp hp
    have h2 : -(p : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2 ≤ -Real.log (2 / δ) := by linarith
    calc
      2 * Real.exp (-(p : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2)
          ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) zero_le_two
      _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
  let mp := measurePreserving_stdGaussianMatrix_to_gaussianMatrixMeasure p n
  let badGM : Set (Fin p → Fin n → ℝ) :=
    {G | ‖ProbabilityTheory.gaussianProjectionLinearMap G v‖ ^ 2 < (1 - ε) * ‖v‖ ^ 2 ∨
      (1 + ε) * ‖v‖ ^ 2 < ‖ProbabilityTheory.gaussianProjectionLinearMap G v‖ ^ 2}
  let good : Set (Matrix (Fin p) (Fin n) ℝ) :=
    {G | (1 - ε) * ‖v‖ ^ 2 ≤ ‖(gaussianJLTMatrix p n G).toEuclideanLin v‖ ^ 2 ∧
      ‖(gaussianJLTMatrix p n G).toEuclideanLin v‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2}
  have hgood_meas : MeasurableSet good :=
    (isClosed_Icc (a := (1 - ε) * ‖v‖ ^ 2) (b := (1 + ε) * ‖v‖ ^ 2)).preimage
      ((((continuous_toEuclideanLin_apply v).comp (continuous_gaussianJLTMatrix p n)).norm).pow 2)
      |>.measurableSet
  have hcompl_eq : goodᶜ = (fun G : Matrix (Fin p) (Fin n) ℝ ↦ fun i j ↦ G i j) ⁻¹' badGM := by
    ext G; simp only [mem_compl_iff, good, mem_preimage, badGM, mem_ofPred_eq,
      gaussianJLTMatrix_toEuclideanLin_apply]
    push Not
    refine ⟨fun h ↦ ?_, fun h hle ↦ h.elim (fun h1 ↦ absurd h1 (not_lt.mpr hle)) id⟩
    by_cases h1 : ‖ProbabilityTheory.gaussianProjectionLinearMap (fun i j ↦ G i j) v‖ ^ 2 <
        (1 - ε) * ‖v‖ ^ 2
    · exact Or.inl h1
    · exact Or.inr (h (not_lt.mp h1))
  have hbad_le : (TauCeti.Probability.stdGaussianMatrix p n).real goodᶜ ≤ δ := by
    rw [hcompl_eq, measureReal_def, mp.measure_preimage ?_, ← measureReal_def]
    · exact (ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le
        hp_ge_one hε0.le hε1 v).trans hexp_le
    · have hlin_eq : (fun G : Fin p → Fin n → ℝ ↦
          ProbabilityTheory.gaussianProjectionLinearMap G v) =
          fun G ↦ (gaussianJLTMatrix p n (Matrix.of G)).toEuclideanLin v :=
        funext fun G ↦ (gaussianJLTMatrix_toEuclideanLin_apply p n (Matrix.of G) v).symm
      have hlin : Continuous fun G : Fin p → Fin n → ℝ ↦
          ProbabilityTheory.gaussianProjectionLinearMap G v := by
        rw [hlin_eq]; exact (continuous_toEuclideanLin_apply v).comp
          ((continuous_gaussianJLTMatrix p n).comp (Continuous.matrixOf continuous_id))
      have hbad_cont := (hlin.norm).pow 2
      exact ((isOpen_Iio.preimage hbad_cont).union (isOpen_Ioi.preimage hbad_cont)).measurableSet
        |>.nullMeasurableSet
  rw [probReal_compl_eq_one_sub hgood_meas] at hbad_le
  change 1 - δ ≤ (TauCeti.Probability.stdGaussianMatrix p n).real good; linarith

/-- Negative witness for `IsJLT`: the constant zero matrix is not an `(ε, δ)`-JLT on
`EuclideanSpace ℝ (Fin 1)` for any `ε, δ ∈ (0, 1)`. -/
theorem not_isJLT_zero {p : ℕ} (ε δ : ℝ) :
    ¬ IsJLT (TauCeti.Probability.stdGaussianMatrix p 1)
      (fun _ : Matrix (Fin p) (Fin 1) ℝ ↦ (0 : Matrix (Fin p) (Fin 1) ℝ)) ε δ := by
  intro h; rw [isJLT_iff] at h; obtain ⟨_, hε1, _, hδ1, hv⟩ := h
  have h1 := hv (EuclideanSpace.single 0 1)
  have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  have hempty : {ω : Matrix (Fin p) (Fin 1) ℝ |
      (1 - ε) * ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 ≤
          ‖(0 : Matrix (Fin p) (Fin 1) ℝ).toEuclideanLin (EuclideanSpace.single 0 1)‖ ^ 2 ∧
        ‖(0 : Matrix (Fin p) (Fin 1) ℝ).toEuclideanLin (EuclideanSpace.single 0 1)‖ ^ 2 ≤
          (1 + ε) * ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, map_zero, LinearMap.zero_apply, norm_zero,
      zero_pow two_ne_zero, hsingle, one_pow, mul_one, mem_empty_iff_false, iff_false]
    intro hle; linarith [hle.1]
  rw [hempty, measureReal_empty] at h1; linarith

/-- Positive witness for `IsJLT`: `gaussianJLTMatrix 150 200` is a `(1 / 2, 1 / 2)`-JLT under
`stdGaussianMatrix 150 200`. -/
theorem exists_isJLT_gaussianJLTMatrix_witness :
    ∃ p n : ℕ, p < n ∧
      IsJLT (TauCeti.Probability.stdGaussianMatrix p n)
        (gaussianJLTMatrix p n) (1 / 2) (1 / 2) := by
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog4 : Real.log ((2 : ℝ) / (1 / 2)) ≤ 2 := by
    rw [show (2 : ℝ) / (1 / 2) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith
  have hp : 2 * Real.log (2 / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) ^ 2 / 2 - (1 / 2 : ℝ) ^ 3 / 3) ≤
      (150 : ℕ) := by norm_num at *; linarith
  exact ⟨150, 200, by omega,
    isJLT_gaussianJLTMatrix (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp⟩

/-- JLT well-alignment bridge: if `S` is a `(1 - α_Q, δ_S)`-JLT with `0 < α_Q < 1`, then taking
`Q ω := (S ω)ᵀ` yields `1 - δ_S ≤ P.real {ω | α_Q * ‖v‖ ≤ ‖(Q ω).transpose.toEuclideanLin v‖}`
for every vector `v`. -/
theorem wellAligned_transpose_of_isJLT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p n : ℕ} {S : Ω → Matrix (Fin p) (Fin n) ℝ}
    {α_Q δ_S : ℝ} (hα0 : 0 < α_Q) (hα1 : α_Q < 1)
    (hS : IsJLT P S (1 - α_Q) δ_S) (v : EuclideanSpace ℝ (Fin n)) :
    1 - δ_S ≤ P.real {ω | α_Q * ‖v‖ ≤ ‖(S ω)ᵀ.transpose.toEuclideanLin v‖} := by
  rw [isJLT_iff] at hS
  refine (hS.2.2.2.2 v).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, Matrix.transpose_transpose] at hω ⊢
  have hsq : α_Q ^ 2 ≤ α_Q := by nlinarith
  have h1 : (α_Q * ‖v‖) ^ 2 ≤ ‖(S ω).toEuclideanLin v‖ ^ 2 := calc
    (α_Q * ‖v‖) ^ 2 = α_Q ^ 2 * ‖v‖ ^ 2 := by ring
    _ ≤ α_Q * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (1 - (1 - α_Q)) * ‖v‖ ^ 2 := by ring
    _ ≤ ‖(S ω).toEuclideanLin v‖ ^ 2 := hω.1
  exact (sq_le_sq₀ (mul_nonneg hα0.le (norm_nonneg v)) (norm_nonneg _)).mp h1

/-- Gaussian JLT well-alignment: under `stdGaussianMatrix p n` with `0 < α_Q < 1`, `0 < δ_S < 1`,
and `2 * log (2 / δ_S) / ((1 - α_Q) ^ 2 / 2 - (1 - α_Q) ^ 3 / 3) ≤ p`, the matrix
`Q G := (gaussianJLTMatrix p n G)ᵀ` satisfies well-alignment with probability at least `1 - δ_S`. -/
theorem wellAligned_gaussianJLTMatrix {p n : ℕ} {α_Q δ_S : ℝ}
    (hα0 : 0 < α_Q) (hα1 : α_Q < 1) (hδ0 : 0 < δ_S) (hδ1 : δ_S < 1)
    (hp : 2 * Real.log (2 / δ_S) / ((1 - α_Q) ^ 2 / 2 - (1 - α_Q) ^ 3 / 3) ≤ p)
    (v : EuclideanSpace ℝ (Fin n)) :
    1 - δ_S ≤ (TauCeti.Probability.stdGaussianMatrix p n).real
      {G | α_Q * ‖v‖ ≤ ‖(gaussianJLTMatrix p n G)ᵀ.transpose.toEuclideanLin v‖} :=
  wellAligned_transpose_of_isJLT hα0 hα1
    (isJLT_gaussianJLTMatrix (sub_pos.mpr hα1) (by linarith) hδ0 hδ1 hp) v

/-- Operator 2-norm is bounded above by the Frobenius norm `√(∑ i, ∑ j, A i j ^ 2)`. -/
theorem l2_opNorm_le_frobenius {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) :
    ‖A‖ ≤ √(∑ i : Fin p, ∑ j : Fin n, A i j ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (∑ i : Fin p, ∑ j : Fin n, A i j ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : ‖A.toEuclideanLin v i‖ ^ 2 = (∑ j : Fin n, A i j * v.ofLp j) ^ 2 := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    rw [hrow, EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun j ↦ A i j)
        (fun j ↦ v.ofLp j)
  have hsum_nonneg : 0 ≤ ∑ i : Fin p, ∑ j : Fin n, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖A.toEuclideanLin v‖ ^ 2 ≤
      (√(∑ i : Fin p, ∑ j : Fin n, A i j ^ 2) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsum_nonneg]; exact hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp hle

/-- The operator 2-norm of `gaussianJLTMatrix p n` is `(1 / √p)`-Lipschitz with respect to the
Frobenius Euclidean metric on `EuclideanSpace ℝ (Fin p × Fin n)`. -/
theorem lipschitzWith_opNorm_gaussianJLTMatrix (p n : ℕ) :
    LipschitzWith ⟨1 / √(p : ℝ), by positivity⟩
      (fun x : EuclideanSpace ℝ (Fin p × Fin n) ↦
        ‖gaussianJLTMatrix p n (Matrix.of fun i j ↦ x (i, j))‖) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  let Gx : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun i j ↦ x (i, j)
  let Gy : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun i j ↦ y (i, j)
  have hsub : gaussianJLTMatrix p n Gx - gaussianJLTMatrix p n Gy =
      (1 / √(p : ℝ)) • (Gx - Gy) := by simp only [gaussianJLTMatrix_def, smul_sub]
  calc
    |‖gaussianJLTMatrix p n Gx‖ - ‖gaussianJLTMatrix p n Gy‖|
        ≤ ‖gaussianJLTMatrix p n Gx - gaussianJLTMatrix p n Gy‖ := abs_norm_sub_norm_le _ _
    _ = (1 / √(p : ℝ)) * ‖Gx - Gy‖ := by rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / √(p : ℝ)) * √(∑ i : Fin p, ∑ j : Fin n, (Gx i j - Gy i j) ^ 2) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_le_frobenius (Gx - Gy)) (by positivity)
    _ = (1 / √(p : ℝ)) * ‖x - y‖ := by
          congr 1; rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
          exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by simp [Gx, Gy, Real.norm_eq_abs, sq_abs])

/-- Gordon–Chevet expectation bound for `gaussianJLTMatrix p n`: for `1 ≤ p`,
`∫ G, ‖gaussianJLTMatrix p n G‖ ∂stdGaussianMatrix p n ≤ 1 + √((n : ℝ) / p)`. -/
theorem integral_opNorm_gaussianJLTMatrix_le {p n : ℕ} (hp : 1 ≤ p) :
    ∫ G, ‖gaussianJLTMatrix p n G‖ ∂(TauCeti.Probability.stdGaussianMatrix p n) ≤
      1 + √((n : ℝ) / p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hsqrt_pos : 0 < √(p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hGC := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
    (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  have h1p : ‖(1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    change ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1; exact Matrix.l2_opNorm_one_le
  have h1n : ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    change ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1; exact Matrix.l2_opNorm_one_le
  have htr_p : ((1 : Matrix (Fin p) (Fin p) ℝ)ᵀ * 1).trace = (p : ℝ) := by simp [Matrix.trace]
  have htr_n : ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1).trace = (n : ℝ) := by simp [Matrix.trace]
  have hG_le : ∫ G, ‖G‖ ∂(TauCeti.Probability.stdGaussianMatrix p n) ≤ √(n : ℝ) + √(p : ℝ) := by
    have hsimp : (fun G : Matrix (Fin p) (Fin n) ℝ ↦
        ‖((1 : Matrix (Fin p) (Fin p) ℝ) * G *
          (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin.toContinuousLinearMap‖) =
        fun G ↦ ‖G‖ := funext fun G ↦ by simp only [Matrix.one_mul, Matrix.mul_one]; rfl
    rw [hsimp, htr_p, htr_n] at hGC
    calc
      ∫ G, ‖G‖ ∂(TauCeti.Probability.stdGaussianMatrix p n)
          ≤ ‖(1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin.toContinuousLinearMap‖ * √(n : ℝ) +
              √(p : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ :=
            hGC
      _ ≤ 1 * √(n : ℝ) + √(p : ℝ) * 1 := by gcongr
      _ = √(n : ℝ) + √(p : ℝ) := by ring
  have hscale : (fun G : Matrix (Fin p) (Fin n) ℝ ↦ ‖gaussianJLTMatrix p n G‖) =
      fun G ↦ (1 / √(p : ℝ)) * ‖G‖ :=
    funext fun G ↦ by rw [gaussianJLTMatrix_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hscale, integral_const_mul]
  calc
    (1 / √(p : ℝ)) * ∫ G, ‖G‖ ∂(TauCeti.Probability.stdGaussianMatrix p n)
        ≤ (1 / √(p : ℝ)) * (√(n : ℝ) + √(p : ℝ)) :=
          mul_le_mul_of_nonneg_left hG_le (by positivity)
    _ = 1 + √((n : ℝ) / p) := by
          rw [Real.sqrt_div (Nat.cast_nonneg n), mul_add, one_div]; field_simp [hsqrt_pos.ne']
          rw [add_comm]

/-- Sub-Gaussian operator-norm tail bound for `gaussianJLTMatrix p n`: for `1 ≤ p` and `0 ≤ t`,
`(stdGaussianMatrix p n).real {G | 1 + √(n / p) + t < ‖gaussianJLTMatrix p n G‖} ≤
exp (-p * t ^ 2 / 2)`. -/
theorem measureReal_opNorm_gaussianJLTMatrix_gt_le {p n : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix p n).real
        {G | 1 + √((n : ℝ) / p) + t < ‖gaussianJLTMatrix p n G‖} ≤
      Real.exp (-(p : ℝ) * t ^ 2 / 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let fE : EuclideanSpace ℝ (Fin p × Fin n) → ℝ :=
    fun x ↦ ‖gaussianJLTMatrix p n (Matrix.of fun i j ↦ x (i, j))‖
  have hlip := lipschitzWith_opNorm_gaussianJLTMatrix p n
  have hconc :=
    ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip ht
  have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix p n
  have hmean : ∫ y, fE y ∂stdGaussian (EuclideanSpace ℝ (Fin p × Fin n)) =
      ∫ G, ‖gaussianJLTMatrix p n G‖ ∂(TauCeti.Probability.stdGaussianMatrix p n) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hlip.continuous.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun G ↦ by
      have hmat : (Matrix.of fun i j ↦ (WithLp.toLp 2 fun q : Fin p × Fin n ↦ G q.1 q.2) (i, j)) =
          G := by ext i j; rfl
      simp [hmat])
  have hmean_le :
      ∫ y, fE y ∂stdGaussian (EuclideanSpace ℝ (Fin p × Fin n)) ≤ 1 + √((n : ℝ) / p) :=
    hmean ▸ integral_opNorm_gaussianJLTMatrix_le hp
  let sE : Set (EuclideanSpace ℝ (Fin p × Fin n)) :=
    {x | t ≤ fE x - ∫ y, fE y ∂stdGaussian (EuclideanSpace ℝ (Fin p × Fin n))}
  have hsE_meas : MeasurableSet sE :=
    (isClosed_Ici.preimage (hlip.continuous.sub continuous_const)).measurableSet
  have hpre_sub : {G : Matrix (Fin p) (Fin n) ℝ |
      1 + √((n : ℝ) / p) + t < ‖gaussianJLTMatrix p n G‖} ⊆
      (fun G ↦ WithLp.toLp 2 fun q : Fin p × Fin n ↦ G q.1 q.2) ⁻¹' sE := fun G hG ↦ by
    simp only [mem_preimage, sE, mem_ofPred_eq, fE] at hG ⊢
    have hmat : (Matrix.of fun i j ↦ (WithLp.toLp 2 fun q : Fin p × Fin n ↦ G q.1 q.2) (i, j)) =
        G := by ext i j; rfl
    rw [hmat]; linarith
  have hreal_sE :
      (TauCeti.Probability.stdGaussianMatrix p n).real
          ((fun G ↦ WithLp.toLp 2 fun q : Fin p × Fin n ↦ G q.1 q.2) ⁻¹' sE) =
        (stdGaussian (EuclideanSpace ℝ (Fin p × Fin n))).real sE := by
    rw [measureReal_def, hmp.measure_preimage hsE_meas.nullMeasurableSet, ← measureReal_def]
  have hexp_eq : -t ^ 2 / (2 * ((1 / √(p : ℝ) : ℝ) ^ 2)) = -(p : ℝ) * t ^ 2 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le]; field_simp [hp_pos.ne']
  calc
    (TauCeti.Probability.stdGaussianMatrix p n).real
        {G | 1 + √((n : ℝ) / p) + t < ‖gaussianJLTMatrix p n G‖}
        ≤ (TauCeti.Probability.stdGaussianMatrix p n).real
            ((fun G ↦ WithLp.toLp 2 fun q : Fin p × Fin n ↦ G q.1 q.2) ⁻¹' sE) :=
          measureReal_mono hpre_sub
    _ = (stdGaussian (EuclideanSpace ℝ (Fin p × Fin n))).real sE := hreal_sE
    _ ≤ Real.exp (-t ^ 2 / (2 * ((1 / √(p : ℝ) : ℝ) ^ 2))) := hconc
    _ = Real.exp (-(p : ℝ) * t ^ 2 / 2) := by rw [hexp_eq]

private lemma continuous_opNorm_gaussianJLTMatrix (p n : ℕ) :
    Continuous fun G : Matrix (Fin p) (Fin n) ℝ ↦ ‖gaussianJLTMatrix p n G‖ := by
  rw [show (fun G : Matrix (Fin p) (Fin n) ℝ ↦ ‖gaussianJLTMatrix p n G‖) =
      fun G ↦ ‖(gaussianJLTMatrix p n G).toEuclideanLin.toContinuousLinearMap‖ from
        funext fun G ↦ Matrix.l2_opNorm_def _]
  let φ : Matrix (Fin p) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact ((LinearMap.continuous_of_finiteDimensional φ).comp (continuous_gaussianJLTMatrix p n)).norm

/-- Existence of an explicit finite norm threshold `Qmax > 0` such that
`(stdGaussianMatrix p n).real {G | ‖gaussianJLTMatrix p n G‖ ≤ Qmax} ≥ 1 - δ_tail` for any
`δ_tail ∈ (0, 1)`. -/
theorem exists_opNorm_bound_gaussianJLTMatrix (p n : ℕ) {δ_tail : ℝ}
    (hδ0 : 0 < δ_tail) (hδ1 : δ_tail < 1) :
    ∃ Qmax : ℝ, 0 < Qmax ∧
      1 - δ_tail ≤ (TauCeti.Probability.stdGaussianMatrix p n).real
        {G | ‖gaussianJLTMatrix p n G‖ ≤ Qmax} := by
  by_cases hp : p = 0
  · subst hp; refine ⟨1, zero_lt_one, ?_⟩
    have huniv : {G : Matrix (Fin 0) (Fin n) ℝ | ‖gaussianJLTMatrix 0 n G‖ ≤ 1} = Set.univ := by
      ext G; have h0 : gaussianJLTMatrix 0 n G = 0 := by ext i; exact Fin.elim0 i
      simp [h0]
    rw [huniv, probReal_univ]; linarith
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
    let t : ℝ := √(2 * Real.log (1 / δ_tail) / p)
    let Qmax : ℝ := 1 + √((n : ℝ) / p) + t
    have hQmax_pos : 0 < Qmax := by
      have hs1 : 0 ≤ √((n : ℝ) / p) := Real.sqrt_nonneg _
      have hs2 : 0 ≤ t := Real.sqrt_nonneg _; linarith
    have htail := measureReal_opNorm_gaussianJLTMatrix_gt_le (n := n) (t := t) hp1
      (Real.sqrt_nonneg _)
    have hexp : Real.exp (-(p : ℝ) * t ^ 2 / 2) = δ_tail := by
      have hlog0 : 0 ≤ 2 * Real.log (1 / δ_tail) / p :=
        div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)))
          hp_pos.le
      have htsq : -(p : ℝ) * t ^ 2 / 2 = -Real.log (1 / δ_tail) := by
        dsimp only [t]; rw [Real.sq_sqrt hlog0]; field_simp [hp_pos.ne']
      rw [htsq, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
    rw [hexp] at htail
    have hmeas_le :
        MeasurableSet {G : Matrix (Fin p) (Fin n) ℝ | ‖gaussianJLTMatrix p n G‖ ≤ Qmax} :=
      (isClosed_Iic.preimage (continuous_opNorm_gaussianJLTMatrix p n)).measurableSet
    have hcompl : {G : Matrix (Fin p) (Fin n) ℝ | ‖gaussianJLTMatrix p n G‖ ≤ Qmax}ᶜ =
        {G | Qmax < ‖gaussianJLTMatrix p n G‖} := by ext G; simp
    rw [← hcompl, probReal_compl_eq_one_sub hmeas_le] at htail
    exact ⟨Qmax, hQmax_pos, by linarith⟩

/-- Conditioning probability measure on the subtype `{ω : Ω // ω ∈ E}` of a positive-measure event
`E`. -/
def condOnEvent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Set Ω) :
    Measure {ω : Ω // ω ∈ E} := (P E)⁻¹ • P.comap Subtype.val

/-- Definitional unfolding of `condOnEvent`. -/
theorem condOnEvent_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Set Ω) :
    condOnEvent P E = (P E)⁻¹ • P.comap Subtype.val := rfl

/-- When `P` is finite and `E` is measurable with `0 < P.real E`, `condOnEvent P E` is a
probability measure. -/
theorem isProbabilityMeasure_condOnEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E : Set Ω} (hE_meas : MeasurableSet E) (hE_pos : 0 < P.real E) :
    IsProbabilityMeasure (condOnEvent P E) := by
  have hne0 : P E ≠ 0 := fun h0 ↦ by
    simp only [measureReal_def, h0, ENNReal.toReal_zero, lt_self_iff_false] at hE_pos
  refine ⟨?_⟩
  rw [condOnEvent_def, smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe hE_meas).comap_apply, Set.image_univ, Subtype.range_coe]
  exact ENNReal.inv_mul_cancel hne0 (measure_ne_top P E)

/-- Real probability of an event on `condOnEvent P E` equals the conditional probability under
`P[|E]`. -/
theorem measureReal_condOnEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} (hE_meas : MeasurableSet E) (s : Set Ω) :
    (condOnEvent P E).real {ω : {ω : Ω // ω ∈ E} | ω.1 ∈ s} = P.real (E ∩ s) / P.real E := by
  have himg : Subtype.val '' {ω : {ω : Ω // ω ∈ E} | ω.1 ∈ s} = E ∩ s := by
    ext ω; simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
      mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [measureReal_def, condOnEvent_def, smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe hE_meas).comap_apply, himg, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]

private lemma nullMeasurableSet_le_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} {S : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hS_meas : AEMeasurable S P) (α_Q : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    NullMeasurableSet {ω | α_Q * ‖v‖ ≤ ‖(S ω).toEuclideanLin v‖} P := by
  let B : Set (Matrix (Fin p) (Fin n) ℝ) := {M | α_Q * ‖v‖ ≤ ‖M.toEuclideanLin v‖}
  have hB_meas : MeasurableSet B :=
    (isClosed_Ici.preimage (continuous_toEuclideanLin_apply v).norm).measurableSet
  have hae : ({ω | α_Q * ‖v‖ ≤ ‖(S ω).toEuclideanLin v‖} : Set Ω) =ᵐ[P]
      (hS_meas.mk S) ⁻¹' B :=
    (hS_meas.ae_eq_mk).mono fun ω hω ↦ by simp only [mem_ofPred_eq, mem_preimage, B]; rw [hω]
  exact (hB_meas.preimage hS_meas.measurable_mk).nullMeasurableSet.congr hae.symm

private lemma measureReal_lt_of_isJLT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {S : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hS_meas : AEMeasurable S P) {α_Q δ_S' : ℝ} (hα0 : 0 < α_Q) (hα1 : α_Q < 1)
    (hS : IsJLT P S (1 - α_Q) δ_S') (v : EuclideanSpace ℝ (Fin n)) :
    P.real {ω | ‖(S ω).toEuclideanLin v‖ < α_Q * ‖v‖} ≤ δ_S' := by
  have hwell := wellAligned_transpose_of_isJLT hα0 hα1 hS v
  have hgood_meas : NullMeasurableSet {ω | α_Q * ‖v‖ ≤ ‖(S ω)ᵀ.transpose.toEuclideanLin v‖} P := by
    simpa only [Matrix.transpose_transpose] using nullMeasurableSet_le_of_aemeasurable hS_meas α_Q v
  have hcompl : {ω | α_Q * ‖v‖ ≤ ‖(S ω)ᵀ.transpose.toEuclideanLin v‖}ᶜ =
      {ω | ‖(S ω).toEuclideanLin v‖ < α_Q * ‖v‖} := by ext ω; simp
  rw [← hcompl, probReal_compl_eq_one_sub₀ hgood_meas]; linarith

/-- Rejection-sampling conditioning (conditional measure `P[|E]` form): if `S` is a measurable
`(1 - α_Q, δ_S')`-JLT on probability space `(Ω, P)` and `E = {ω | ‖S ω‖ ≤ Qmax}` has positive
probability, then `Q ω := (S ω)ᵀ` satisfies `‖Q ω‖ ≤ Qmax` a.s. under `P[|E]` and alignment
failure probability is at most `δ_S' / P.real E`. -/
theorem cond_wellAligned_and_opNorm_le_of_isJLT
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} {S : Ω → Matrix (Fin p) (Fin n) ℝ} (hS_meas : AEMeasurable S P)
    {α_Q δ_S' Qmax : ℝ} (hα0 : 0 < α_Q) (hα1 : α_Q < 1) (hS : IsJLT P S (1 - α_Q) δ_S')
    (hE_meas : MeasurableSet {ω | ‖S ω‖ ≤ Qmax}) (hE_pos : 0 < P.real {ω | ‖S ω‖ ≤ Qmax})
    (v : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (P[|{ω | ‖S ω‖ ≤ Qmax}]) ∧
      (∀ᵐ ω ∂(P[|{ω | ‖S ω‖ ≤ Qmax}]), ‖(S ω)ᵀ‖ ≤ Qmax) ∧
      (P[|{ω | ‖S ω‖ ≤ Qmax}]).real {ω | ‖(S ω)ᵀ.transpose.toEuclideanLin v‖ < α_Q * ‖v‖} ≤
        δ_S' / P.real {ω | ‖S ω‖ ≤ Qmax} := by
  let E : Set Ω := {ω | ‖S ω‖ ≤ Qmax}
  have hE0 : P E ≠ 0 := fun h0 ↦ by
    simp only [measureReal_def] at hE_pos; dsimp only [E] at h0
    rw [h0, ENNReal.toReal_zero] at hE_pos; exact lt_irrefl 0 hE_pos
  have hae : ∀ᵐ ω ∂(P[|E]), ‖(S ω)ᵀ‖ ≤ Qmax := (ae_cond_mem hE_meas).mono fun ω hω ↦ by
    simpa [E, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose] using hω
  let bad : Set Ω := {ω | ‖(S ω)ᵀ.transpose.toEuclideanLin v‖ < α_Q * ‖v‖}
  have hcond_le : (P[|E]).real bad ≤ P.real bad / P.real E := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hE_meas, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_right) hE_pos.le
  have hbad_bound : P.real bad ≤ δ_S' := by
    rw [show bad = {ω | ‖(S ω).toEuclideanLin v‖ < α_Q * ‖v‖} by ext ω; simp [bad]]
    exact measureReal_lt_of_isJLT hS_meas hα0 hα1 hS v
  exact ⟨cond_isProbabilityMeasure hE0, hae,
    hcond_le.trans (div_le_div_of_nonneg_right hbad_bound hE_pos.le)⟩

/-- Rejection-sampling conditioning on the subtype `{ω : Ω // ‖S ω‖ ≤ Qmax}`: taking
`Q ω := (S ω.1)ᵀ` with `condOnEvent P E` yields a probability space on which `‖Q ω‖ ≤ Qmax`
holds **everywhere** (`∀ ω`), while the alignment failure probability is at most `δ_S' / P.real E`
and well-alignment holds with probability at least `1 - δ_S' / P.real E`. -/
theorem condOnEvent_wellAligned_and_opNorm_le_of_isJLT
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} {S : Ω → Matrix (Fin p) (Fin n) ℝ} (hS_meas : AEMeasurable S P)
    {α_Q δ_S' Qmax : ℝ} (hα0 : 0 < α_Q) (hα1 : α_Q < 1) (hS : IsJLT P S (1 - α_Q) δ_S')
    (hE_meas : MeasurableSet {ω | ‖S ω‖ ≤ Qmax}) (hE_pos : 0 < P.real {ω | ‖S ω‖ ≤ Qmax}) :
    let E : Set Ω := {ω | ‖S ω‖ ≤ Qmax}
    let P_cond : Measure {ω : Ω // ω ∈ E} := condOnEvent P E
    let Q_cond : {ω : Ω // ω ∈ E} → Matrix (Fin n) (Fin p) ℝ := fun ω ↦ (S ω.1)ᵀ
    IsProbabilityMeasure P_cond ∧ (∀ ω : {ω : Ω // ω ∈ E}, ‖Q_cond ω‖ ≤ Qmax) ∧
      (∀ v : EuclideanSpace ℝ (Fin n),
        P_cond.real {ω | ‖(Q_cond ω).transpose.toEuclideanLin v‖ < α_Q * ‖v‖} ≤
          δ_S' / P.real E) ∧
      (∀ v : EuclideanSpace ℝ (Fin n),
        1 - δ_S' / P.real E ≤
          P_cond.real {ω | α_Q * ‖v‖ ≤ ‖(Q_cond ω).transpose.toEuclideanLin v‖}) := by
  intro E P_cond Q_cond
  refine ⟨isProbabilityMeasure_condOnEvent hE_meas hE_pos, fun ω ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · have hω : ‖S ω.1‖ ≤ Qmax := ω.2; dsimp only [Q_cond]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]; exact hω
  · have hset : {ω : {ω : Ω // ω ∈ E} | ‖(Q_cond ω).transpose.toEuclideanLin v‖ < α_Q * ‖v‖} =
        {ω : {ω : Ω // ω ∈ E} | ω.1 ∈ {x | ‖(S x).toEuclideanLin v‖ < α_Q * ‖v‖}} := by
      ext ω; simp [Q_cond]
    rw [hset, measureReal_condOnEvent hE_meas]
    exact div_le_div_of_nonneg_right ((measureReal_mono Set.inter_subset_right).trans
      (measureReal_lt_of_isJLT hS_meas hα0 hα1 hS v)) hE_pos.le
  · let good : Set Ω := {x | α_Q * ‖v‖ ≤ ‖(S x).toEuclideanLin v‖}
    have hset : {ω : {ω : Ω // ω ∈ E} | α_Q * ‖v‖ ≤ ‖(Q_cond ω).transpose.toEuclideanLin v‖} =
        {ω : {ω : Ω // ω ∈ E} | ω.1 ∈ good} := by ext ω; simp [Q_cond, good]
    rw [hset, measureReal_condOnEvent hE_meas]
    have hsplit : P.real (E ∩ good) + P.real (E \ good) = P.real E :=
      measureReal_inter_add_sdiff₀ (nullMeasurableSet_le_of_aemeasurable hS_meas α_Q v)
    have hsdiff_sub : E \ good ⊆ {x | ‖(S x).toEuclideanLin v‖ < α_Q * ‖v‖} := fun x hx ↦ by
      simp only [mem_sdiff, good, mem_ofPred_eq, not_le] at hx ⊢; exact hx.2
    have hsdiff_le : P.real (E \ good) ≤ δ_S' :=
      (measureReal_mono hsdiff_sub).trans (measureReal_lt_of_isJLT hS_meas hα0 hα1 hS v)
    have hdiv := div_le_div_of_nonneg_right (by linarith : P.real E - δ_S' ≤ P.real (E ∩ good))
      hE_pos.le
    rwa [sub_div, div_self hE_pos.ne'] at hdiv

/-- Complete dimension-free rejection-conditioned Gaussian JLT sketch construction (Section 2.4.2):
for `0 < α_Q < 1`, `0 < δ_S < 1`, and `p ≥ 2 * log (4 / δ_S) / ((1 - α_Q)^2 / 2 - (1 - α_Q)^3 / 3)`
(independent of `n`), there exists `Qmax > 0` such that conditioning `stdGaussianMatrix p n` on
`E = {G | ‖gaussianJLTMatrix p n G‖ ≤ Qmax}` yields a probability space `(↥E, condOnEvent _ E)`
where `Q G := (gaussianJLTMatrix p n G.1)ᵀ` satisfies `‖Q G‖ ≤ Qmax` everywhere and
`1 - δ_S ≤ P_cond.real {G | α_Q * ‖v‖ ≤ ‖(Q G).transpose.toEuclideanLin v‖}` for every `v`. -/
theorem conditioned_gaussianJLTMatrix_sketch {p n : ℕ} {α_Q δ_S : ℝ}
    (hα0 : 0 < α_Q) (hα1 : α_Q < 1) (hδ0 : 0 < δ_S) (hδ1 : δ_S < 1)
    (hp : 2 * Real.log (4 / δ_S) / ((1 - α_Q) ^ 2 / 2 - (1 - α_Q) ^ 3 / 3) ≤ p) :
    ∃ Qmax : ℝ, 0 < Qmax ∧
      let E : Set (Matrix (Fin p) (Fin n) ℝ) := {G | ‖gaussianJLTMatrix p n G‖ ≤ Qmax}
      let P_cond : Measure {G // G ∈ E} := condOnEvent (TauCeti.Probability.stdGaussianMatrix p n) E
      let Q_cond : {G // G ∈ E} → Matrix (Fin n) (Fin p) ℝ := fun G ↦ (gaussianJLTMatrix p n G.1)ᵀ
      IsProbabilityMeasure P_cond ∧ (∀ G : {G // G ∈ E}, ‖Q_cond G‖ ≤ Qmax) ∧
        (∀ v : EuclideanSpace ℝ (Fin n),
          1 - δ_S ≤ P_cond.real {G | α_Q * ‖v‖ ≤ ‖(Q_cond G).transpose.toEuclideanLin v‖}) := by
  obtain ⟨Qmax, hQmax_pos, htail⟩ :=
    exists_opNorm_bound_gaussianJLTMatrix p n (δ_tail := 1 / 2) (by norm_num) (by norm_num)
  have hE_pos : 0 < (TauCeti.Probability.stdGaussianMatrix p n).real
      {G | ‖gaussianJLTMatrix p n G‖ ≤ Qmax} := by linarith
  have hE_meas :
      MeasurableSet {G : Matrix (Fin p) (Fin n) ℝ | ‖gaussianJLTMatrix p n G‖ ≤ Qmax} :=
    (isClosed_Iic.preimage (continuous_opNorm_gaussianJLTMatrix p n)).measurableSet
  have hhp : 2 * Real.log (2 / (δ_S / 2)) / ((1 - α_Q) ^ 2 / 2 - (1 - α_Q) ^ 3 / 3) ≤ p := by
    rw [show (2 : ℝ) / (δ_S / 2) = 4 / δ_S by ring]; exact hp
  have hJLT := isJLT_gaussianJLTMatrix (n := n) (sub_pos.mpr hα1) (by linarith)
    (by linarith : 0 < δ_S / 2) (by linarith : δ_S / 2 < 1) hhp
  obtain ⟨hprob, hbdd, _, hgood⟩ := condOnEvent_wellAligned_and_opNorm_le_of_isJLT
    (measurable_gaussianJLTMatrix p n).aemeasurable hα0 hα1 hJLT hE_meas hE_pos
  refine ⟨Qmax, hQmax_pos, hprob, hbdd, fun v ↦ ?_⟩
  have h1 := hgood v
  have hdiv : (δ_S / 2) / (TauCeti.Probability.stdGaussianMatrix p n).real
      {G | ‖gaussianJLTMatrix p n G‖ ≤ Qmax} ≤ δ_S := by rw [div_le_iff₀ hE_pos]; nlinarith
  linarith

end JohnsonLindenstraussEmbeddings

end Papers.arxiv_2102_12016
