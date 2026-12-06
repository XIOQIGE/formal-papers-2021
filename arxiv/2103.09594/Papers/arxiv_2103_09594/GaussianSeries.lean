module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safari Mukeru, "Some applications of the
   Menshov-Rademacher theorem", arXiv:2103.09594, https://arxiv.org/abs/2103.09594, DOI:
   https://doi.org/10.5802/crmath.225. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2103_09594.Defs
import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Moments.Covariance

/-!
# Almost Sure Convergence of Gaussian Random Series

Formalization of Section 6 of Safari Mukeru,
*Some applications of the Menshov–Rademacher theorem* (`arXiv:2103.09594`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.09594».sudakov_fernique_hasGaussianLaw`: finite-index Sudakov–Fernique
  comparison inequality for arbitrary centered Gaussian vectors.
- `Papers.«arxiv-2103.09594».levy_maximal_integral_real` and
  `Papers.«arxiv-2103.09594».levy_maximal_integral_complex`: Lévy maximal expectation inequalities
  for partial sums of independent centered real and complex Gaussian variables.
- `Papers.«arxiv-2103.09594».gaussian_maximal_abs_le_real` and
  `Papers.«arxiv-2103.09594».gaussian_maximal_norm_le_complex`: maximal expectation bounds
  corresponding to Eq. (5) (`main.tex:315-316`, label: `smewqweq234`).
- `Papers.«arxiv-2103.09594».theorem2_gaussian_ae_convergent_real` and
  `Papers.«arxiv-2103.09594».theorem2_gaussian_ae_convergent_complex`: **Theorem 2**
  (`main.tex:307-312`, Eq. (4), label: `Kaziba_enyanya`) establishing almost sure convergence of
  real and complex Gaussian random series `∑_{n=1}^∞ a_n X_n`.
- `Papers.«arxiv-2103.09594».counterexample_theorem2_missing_coeff`: counterexample showing that
  omitting the coefficients `a_n` in the conclusion of Theorem 2 fails for i.i.d. standard
  Gaussian variables with `a_n = 0`.
- `Papers.«arxiv-2103.09594».theorem2_nonvacuous_witness`: non-vacuity witness inhabiting the
  hypotheses of Theorem 2 on an i.i.d. standard Gaussian process.
-/

public section

namespace Papers.arxiv_2103_09594

open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Matrix

private theorem integrable_finset_sup' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ s.sup' hs (f · ω)) μ := by
  have heq : (fun ω ↦ s.sup' hs (f · ω)) = s.sup' hs f := by
    ext ω; exact (Finset.sup'_apply hs f ω).symm
  rw [heq]
  exact Finset.sup'_induction hs f (p := fun g ↦ Integrable g μ) (fun _ h₁ _ h₂ ↦ h₁.sup h₂) hf

/-! ### 1. Finite-index Sudakov–Fernique bridge for general centered Gaussian vectors -/

private theorem hasGaussianLaw_linear_rep
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    {P : Measure Ω} {Z : Ω → I → ℝ}
    (hZ : HasGaussianLaw Z P) (hZ0 : ∀ i, ∫ ω, Z ω i ∂P = 0) :
    ∃ A : I → I → ℝ,
      (∀ i j : I, ∑ a : I, (A i a - A j a) ^ 2 = ∫ ω, (Z ω i - Z ω j) ^ 2 ∂P) ∧
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (Z ω) ∂P =
        ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : I, A i a * g a)
          ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  classical
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let Z' : Ω → EuclideanSpace ℝ I := fun ω ↦ WithLp.toLp 2 (Z ω)
  have hZ' : HasGaussianLaw Z' P := hZ.toLp_pi 2
  have : IsGaussian (P.map Z') := hZ'.isGaussian_map
  have hmem_map : MemLp (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) 2 (P.map Z') :=
    (IsGaussian.hasGaussianLaw_id (μ := P.map Z')).memLp_two
  let S : Matrix I I ℝ := TauCeti.covMatrix (P.map Z')
  have hS : S.PosSemidef := TauCeti.posSemidef_covMatrix (P.map Z') hmem_map
  let A : Matrix I I ℝ := CFC.sqrt S
  have hAA : A * Aᵀ = S := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hS
  have hS_entry : ∀ i j : I, S i j = ∫ ω, Z ω i * Z ω j ∂P := by
    intro i j
    have hcov : S i j = cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] := by
      rw [show S i j = cov[fun z : EuclideanSpace ℝ I ↦ z i, fun z ↦ z j; P.map Z'] from
        TauCeti.covMatrix_apply (P.map Z') i j]
      exact covariance_map (by fun_prop) (by fun_prop) hZ'.aemeasurable
    rw [hcov, covariance_eq_sub ((hZ.eval i).memLp_two) ((hZ.eval j).memLp_two),
      hZ0 i, hZ0 j, zero_mul, sub_zero]
    rfl
  let γ : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
  let L : (I → ℝ) → I → ℝ := fun g i ↦ ∑ a : I, A i a * g a
  let T : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I := A.toEuclideanLin.toContinuousLinearMap
  have hmap_eq : P.map Z' = (stdGaussian (EuclideanSpace ℝ I)).map T := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have h1 : charFun (P.map Z') t =
        Complex.exp (-((⟪t, S.toEuclideanLin t⟫ : ℝ) : ℂ) / 2) := by
      rw [hZ'.charFun_map_eq t]
      have hint : ∫ ω, ⟪t, Z' ω⟫ ∂P = 0 := by
        have hsum : (fun ω ↦ ⟪t, Z' ω⟫) = fun ω ↦ ∑ i : I, Z ω i * t i := by
          ext ω; simp [Z', PiLp.inner_apply]
        rw [hsum, integral_finsetSum]
        · exact Finset.sum_eq_zero fun i _ ↦ by
            rw [integral_mul_const, hZ0 i, zero_mul]
        · intro i _; exact ((hZ.eval i).integrable).mul_const (t i)
      have hvar : Var[fun ω ↦ ⟪t, Z' ω⟫; P] = ⟪t, S.toEuclideanLin t⟫ := by
        have hvm : Var[fun z : EuclideanSpace ℝ I ↦ ⟪t, z⟫; P.map Z'] =
            Var[fun ω ↦ ⟪t, Z' ω⟫; P] :=
          variance_map (by fun_prop) hZ'.aemeasurable
        rw [← hvm, ← covariance_self (by fun_prop),
          ← covarianceBilin_apply_eq_cov hmem_map t t,
          TauCeti.covarianceBilin_eq_covMatrix (P.map Z') hmem_map t t]
      rw [hint, hvar]
      simp [neg_div]
    have h2 : charFun ((stdGaussian (EuclideanSpace ℝ I)).map T) t =
        Complex.exp (-((⟪t, S.toEuclideanLin t⟫ : ℝ) : ℂ) / 2) := by
      have hadj : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      have hchar : charFun ((stdGaussian (EuclideanSpace ℝ I)).map T) t =
          charFun (stdGaussian (EuclideanSpace ℝ I)) (Aᵀ.toEuclideanLin t) := by
        rw [charFun_apply, charFun_apply, integral_map T.measurable.aemeasurable (by fun_prop)]
        congr 1; ext x; congr 1; congr 1; congr 1
        change ⟪A.toEuclideanLin x, t⟫ = ⟪x, Aᵀ.toEuclideanLin t⟫
        rw [← hadj, LinearMap.adjoint_inner_right]
      rw [hchar, charFun_stdGaussian]
      have hnorm : ‖Aᵀ.toEuclideanLin t‖ ^ 2 = ⟪t, S.toEuclideanLin t⟫ := by
        rw [← real_inner_self_eq_norm_sq, ← hadj, LinearMap.adjoint_inner_left, hadj]
        congr 1
        rw [← hAA]
        ext i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [← Complex.ofReal_pow, hnorm]
    rw [h1, h2]
  have hmap_Z : P.map Z = γ.map L := by
    have hofLp : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (I → ℝ)).toContinuousLinearEquiv.continuous.measurable
    have htoLp : Measurable (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) :=
      (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable
    have h1 : P.map Z = (P.map Z').map WithLp.ofLp := by
      rw [AEMeasurable.map_map_of_aemeasurable hofLp.aemeasurable hZ'.aemeasurable]
      rfl
    have h2 : γ.map L = ((stdGaussian (EuclideanSpace ℝ I)).map T).map WithLp.ofLp := by
      rw [← map_pi_eq_stdGaussian, Measure.map_map T.measurable htoLp,
        Measure.map_map hofLp (T.measurable.comp htoLp)]
      rfl
    rw [h1, hmap_eq, ← h2]
  refine ⟨fun i a ↦ A i a, ?_, ?_⟩
  · intro i j
    have hsq : ∀ k l : I, ∑ a : I, A k a * A l a = ∫ ω, Z ω k * Z ω l ∂P := by
      intro k l
      rw [← hS_entry k l, ← hAA, Matrix.mul_apply]; rfl
    have hInt : ∀ k l : I, Integrable (fun ω ↦ Z ω k * Z ω l) P := fun k l ↦
      ((hZ.eval k).memLp_two).integrable_mul ((hZ.eval l).memLp_two)
    calc ∑ a : I, (A i a - A j a) ^ 2
        = (∑ a : I, A i a * A i a) - 2 * (∑ a : I, A i a * A j a) +
            ∑ a : I, A j a * A j a := by
            have h1 : ∀ a : I, (A i a - A j a) ^ 2 =
                A i a * A i a - 2 * (A i a * A j a) + A j a * A j a := fun a ↦ by ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∫ ω, Z ω i * Z ω i ∂P) - 2 * (∫ ω, Z ω i * Z ω j ∂P) +
            ∫ ω, Z ω j * Z ω j ∂P := by rw [hsq i i, hsq i j, hsq j j]
      _ = ∫ ω, (Z ω i - Z ω j) ^ 2 ∂P := by
            have hsub : (fun ω ↦ (Z ω i - Z ω j) ^ 2) =
                fun ω ↦ Z ω i * Z ω i - 2 * (Z ω i * Z ω j) + Z ω j * Z ω j := by
              ext ω; ring
            have hInt1 : Integrable (fun ω ↦ Z ω i * Z ω i - 2 * (Z ω i * Z ω j)) P :=
              (hInt i i).sub ((hInt i j).const_mul 2)
            rw [hsub, integral_add hInt1 (hInt j j),
              integral_sub (hInt i i) ((hInt i j).const_mul 2), integral_const_mul]
  · have hsup_cont : Continuous (fun z : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty z) := by
      have : (fun z : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty z) =
          Finset.univ.sup' Finset.univ_nonempty (fun i (z : I → ℝ) ↦ z i) := by
        ext z; exact (Finset.sup'_apply Finset.univ_nonempty (fun i (z : I → ℝ) ↦ z i) z).symm
      rw [this]
      refine Finset.sup'_induction Finset.univ_nonempty (fun i (z : I → ℝ) ↦ z i)
        (p := Continuous) (fun _ hf _ hg ↦ hf.sup hg) (fun i _ ↦ continuous_apply i)
    have hL_meas : Measurable L := by
      refine Measurable.of_eval fun i ↦ Finset.measurable_sum _ fun a _ ↦ ?_
      exact measurable_const.mul (measurable_pi_apply a)
    rw [← integral_map hZ.aemeasurable hsup_cont.aestronglyMeasurable, hmap_Z,
      integral_map hL_meas.aemeasurable hsup_cont.aestronglyMeasurable]

/-- **Sudakov–Fernique Gaussian comparison theorem** for arbitrary finite-dimensional centered
Gaussian vectors `U` and `V`. -/
theorem sudakov_fernique_hasGaussianLaw
    {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype I] [Nonempty I]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {U : Ω₁ → I → ℝ} {V : Ω₂ → I → ℝ}
    (hU : HasGaussianLaw U P₁) (hV : HasGaussianLaw V P₂)
    (hU0 : ∀ i, ∫ ω, U ω i ∂P₁ = 0) (hV0 : ∀ i, ∫ ω, V ω i ∂P₂ = 0)
    (hcomp : ∀ i j : I, ∫ ω, (U ω i - U ω j) ^ 2 ∂P₁ ≤ ∫ ω, (V ω i - V ω j) ^ 2 ∂P₂) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (U ω) ∂P₁ ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (V ω) ∂P₂ := by
  obtain ⟨A, hA_sq, hA_int⟩ := hasGaussianLaw_linear_rep hU hU0
  obtain ⟨B, hB_sq, hB_int⟩ := hasGaussianLaw_linear_rep hV hV0
  rw [hA_int, hB_int]
  refine TauCeti.Probability.integral_sup'_le_of_sq_sub_le_pi_gaussianReal A B fun i j ↦ ?_
  rw [hA_sq i j, hB_sq i j]
  exact hcomp i j

/-! ### 2. Lévy's maximal inequality for independent centered Gaussians -/

private theorem levy_maximal_prob_le
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    (S : Fin N → Ω → E) (φ : Fin N → Ω → Ω)
    (hS_meas : ∀ k, Measurable (S k))
    (hφ_mp : ∀ k, MeasurePreserving (φ k) P P)
    (hφ_past : ∀ k j, j ≤ k → ∀ ω, S j (φ k ω) = S j ω)
    (hφ_symm : ∀ k ω, S ⟨N - 1, by omega⟩ ω + S ⟨N - 1, by omega⟩ (φ k ω) = S k ω + S k ω)
    (t : ℝ) :
    P {ω | t < Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun k ↦ ‖S k ω‖)} ≤
      2 * P {ω | t < ‖S ⟨N - 1, by omega⟩ ω‖} := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let m : Fin N := ⟨N - 1, by omega⟩
  let B : Set Ω := {ω | t < ‖S m ω‖}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const (hS_meas m).norm
  let A : Fin N → Set Ω := fun k ↦ {ω | t < ‖S k ω‖ ∧ ∀ j < k, ‖S j ω‖ ≤ t}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ by
    have hEq : A k = {ω | t < ‖S k ω‖} ∩ ⋂ j : Fin N, ⋂ (_ : j < k), {ω | ‖S j ω‖ ≤ t} := by
      ext ω; simp [A]
    rw [hEq]
    exact (measurableSet_lt measurable_const (hS_meas k).norm).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (hS_meas j).norm measurable_const)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact not_lt_of_ge (hωj.2 i hlt) hωi.1
    · exact not_lt_of_ge (hωi.2 j hgt) hωj.1
  have hUnion : {ω | t < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖S k ω‖)} =
      ⋃ k : Fin N, A k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.lt_sup'_iff, Finset.mem_univ, true_and, Set.mem_iUnion, A]
    constructor
    · intro hex
      have hex' : ∃ n : ℕ, ∃ hn : n < N, t < ‖S ⟨n, hn⟩ ω‖ := by
        obtain ⟨k, hk⟩ := hex; exact ⟨k.1, k.2, hk⟩
      classical
      let n₀ := Nat.find hex'
      obtain ⟨hn₀, hlt⟩ := Nat.find_spec hex'
      refine ⟨⟨n₀, hn₀⟩, hlt, fun j hj ↦ ?_⟩
      by_contra hnot
      exact Nat.find_min hex' hj ⟨j.2, lt_of_not_ge hnot⟩
    · rintro ⟨k, hk, _⟩; exact ⟨k, hk⟩
  have hA_pre : ∀ k, φ k ⁻¹' A k = A k := by
    intro k; ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A]
    rw [hφ_past k k le_rfl ω]
    refine and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ ?_
    rw [hφ_past k j (le_of_lt hj) ω]
  have hA_le : ∀ k, P (A k) ≤ 2 * P (A k ∩ B) := by
    intro k
    have hsub : A k ⊆ (A k ∩ B) ∪ (φ k ⁻¹' (A k ∩ B)) := by
      intro ω hω
      have htri : 2 * t < ‖S m ω‖ + ‖S m (φ k ω)‖ := by
        have h1 : 2 * ‖S k ω‖ = ‖S k ω + S k ω‖ := by
          rw [← two_smul ℝ, norm_smul, Real.norm_ofNat]
        calc 2 * t < 2 * ‖S k ω‖ := by linarith [hω.1]
          _ = ‖S m ω + S m (φ k ω)‖ := by rw [h1, ← hφ_symm k ω]
          _ ≤ ‖S m ω‖ + ‖S m (φ k ω)‖ := norm_add_le _ _
      by_cases h1 : t < ‖S m ω‖
      · exact Or.inl ⟨hω, h1⟩
      · refine Or.inr ⟨?_, ?_⟩
        · change ω ∈ φ k ⁻¹' A k; rw [hA_pre k]; exact hω
        · change t < ‖S m (φ k ω)‖; linarith
    calc P (A k)
        ≤ P ((A k ∩ B) ∪ (φ k ⁻¹' (A k ∩ B))) := measure_mono hsub
      _ ≤ P (A k ∩ B) + P (φ k ⁻¹' (A k ∩ B)) := measure_union_le _ _
      _ = P (A k ∩ B) + P (A k ∩ B) := by
            rw [(hφ_mp k).measure_preimage ((hA_meas k).inter hB_meas).nullMeasurableSet]
      _ = 2 * P (A k ∩ B) := (two_mul _).symm
  have hAB_disj : Pairwise (Function.onFun Disjoint fun k ↦ A k ∩ B) :=
    hA_disj.mono fun _ _ h ↦ h.mono Set.inter_subset_left Set.inter_subset_left
  calc P {ω | t < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖S k ω‖)}
      = P (⋃ k : Fin N, A k) := by rw [hUnion]
    _ = ∑' k : Fin N, P (A k) := measure_iUnion hA_disj hA_meas
    _ = ∑ k : Fin N, P (A k) := tsum_fintype _
    _ ≤ ∑ k : Fin N, 2 * P (A k ∩ B) := Finset.sum_le_sum fun k _ ↦ hA_le k
    _ = 2 * ∑ k : Fin N, P (A k ∩ B) := (Finset.mul_sum _ _ _).symm
    _ = 2 * ∑' k : Fin N, P (A k ∩ B) := by rw [tsum_fintype]
    _ = 2 * P (⋃ k : Fin N, (A k ∩ B)) := by
          rw [measure_iUnion hAB_disj (fun k ↦ (hA_meas k).inter hB_meas)]
    _ ≤ 2 * P B := by
          gcongr; exact Set.iUnion_subset fun _ ↦ Set.inter_subset_right

private theorem levy_maximal_sq_le_of_prob
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    (S : Fin N → Ω → E) (φ : Fin N → Ω → Ω)
    (hS_meas : ∀ k, Measurable (S k)) (hφ_mp : ∀ k, MeasurePreserving (φ k) P P)
    (hφ_past : ∀ k j, j ≤ k → ∀ ω, S j (φ k ω) = S j ω)
    (hφ_symm : ∀ k ω, S ⟨N - 1, by omega⟩ ω + S ⟨N - 1, by omega⟩ (φ k ω) = S k ω + S k ω)
    (hInt_sq : Integrable (fun ω ↦ ‖S ⟨N - 1, by omega⟩ ω‖ ^ 2) P) :
    Integrable (fun ω ↦ (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun k ↦ ‖S k ω‖)) ^ 2) P ∧
      ∫ ω, (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
          (fun k ↦ ‖S k ω‖)) ^ 2 ∂P ≤
        2 * ∫ ω, ‖S ⟨N - 1, by omega⟩ ω‖ ^ 2 ∂P := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let m : Fin N := ⟨N - 1, by omega⟩
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖S k ω‖)
  let F : Ω → ℝ := fun ω ↦ ‖S m ω‖
  have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦
    le_trans (norm_nonneg _) (Finset.le_sup' (fun k ↦ ‖S k ω‖) (Finset.mem_univ m))
  have hM_meas : Measurable M := by
    rw [show M = Finset.univ.sup' Finset.univ_nonempty (fun k ω ↦ ‖S k ω‖) from
      funext fun ω ↦ (Finset.sup'_apply Finset.univ_nonempty (fun k ω ↦ ‖S k ω‖) ω).symm]
    exact Finset.sup'_induction Finset.univ_nonempty (fun k ω ↦ ‖S k ω‖)
      (p := fun f : Ω → ℝ ↦ Measurable f) (fun _ hf _ hg ↦ hf.sup hg) fun k _ ↦ (hS_meas k).norm
  have hprob_sq : ∀ t : ℝ, P {ω | t < M ω ^ 2} ≤ 2 * P {ω | t < F ω ^ 2} := fun t ↦ by
    rcases lt_or_ge t 0 with ht | ht
    · have h1 : {ω | t < M ω ^ 2} = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun _ ↦ ht.trans_le (sq_nonneg _)
      have h2 : {ω | t < F ω ^ 2} = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun _ ↦ ht.trans_le (sq_nonneg _)
      rw [h1, h2]; exact le_mul_of_one_le_left zero_le (by norm_num)
    · have hiff : ∀ {x : ℝ}, 0 ≤ x → (t < x ^ 2 ↔ Real.sqrt t < x) := fun hx ↦
        ⟨fun h ↦ (Real.sqrt_lt_sqrt ht h).trans_eq (Real.sqrt_sq hx),
          fun h ↦ (Real.sq_sqrt ht).symm.trans_lt
            (pow_lt_pow_left₀ h (Real.sqrt_nonneg t) two_ne_zero)⟩
      rw [show {ω | t < M ω ^ 2} = {ω | √t < M ω} from Set.ext fun ω ↦ hiff (hM_nn ω),
        show {ω | t < F ω ^ 2} = {ω | √t < F ω} from Set.ext fun _ ↦ hiff (norm_nonneg _)]
      exact levy_maximal_prob_le hN S φ hS_meas hφ_mp hφ_past hφ_symm (Real.sqrt t)
  have hlint : ∫⁻ ω, ENNReal.ofReal (M ω ^ 2) ∂P ≤ 2 * ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂P := by
    rw [lintegral_eq_lintegral_meas_lt P (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hM_meas.pow_const 2).aemeasurable,
      lintegral_eq_lintegral_meas_lt P (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hS_meas m).norm.pow_const 2).aemeasurable, ← lintegral_const_mul 2]
    · exact lintegral_mono hprob_sq
    · exact Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ lt_of_le_of_lt hst h
  have hF_fin : ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂P < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hM_int : Integrable (fun ω ↦ M ω ^ 2) P := by
    refine ⟨(hM_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ ω, ‖M ω ^ 2‖ₑ ∂P
        = ∫⁻ ω, ENNReal.ofReal (M ω ^ 2) ∂P := by
            congr 1; ext ω; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
      _ ≤ 2 * ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂P := hlint
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top hF_fin
  refine ⟨hM_int, ?_⟩
  have hle : ENNReal.ofReal (∫ ω, M ω ^ 2 ∂P) ≤ ENNReal.ofReal (2 * ∫ ω, F ω ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hM_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ofReal_integral_eq_lintegral_ofReal hInt_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun _ ↦ sq_nonneg _))).mp hle

private theorem measurePreserving_flip_pi_gaussianReal {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] :
    MeasurePreserving (fun (g : ι → ℝ) i ↦ if p i then g i else -g i)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine ⟨Measurable.of_eval fun i ↦ ?_, ?_⟩
  · by_cases hi : p i
    · simp only [hi, ↓reduceIte]; exact measurable_pi_apply i
    · simp only [hi, ↓reduceIte]; exact (measurable_pi_apply i).neg
  · have hmap : ∀ i : ι, (gaussianReal 0 1).map (fun x : ℝ ↦ if p i then x else -x) =
        gaussianReal 0 1 := fun i ↦ by
      by_cases hi : p i
      · simp [hi]
      · simp [hi, gaussianReal_map_neg]
    have hmeas : ∀ i : ι, AEMeasurable (fun x : ℝ ↦ if p i then x else -x) (gaussianReal 0 1) :=
      fun i ↦ by
        by_cases hi : p i
        · simp only [hi, ↓reduceIte]; exact aemeasurable_id
        · simp only [hi, ↓reduceIte]; exact measurable_neg.aemeasurable
    have : ∀ i : ι, SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ ↦ if p i then x else -x)) :=
      fun i ↦ by rw [hmap i]; infer_instance
    rw [Measure.pi_map_pi hmeas]
    congr 1; funext i; exact hmap i

private theorem integral_mul_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ g, g i * g j ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = if i = j then 1 else 0 := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hmp : MeasurePreserving (fun g : ι → ℝ ↦ g i) μ (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
    have hsq : ∫ g, g i * g i ∂μ = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
      congr 1; ext g; ring
    rw [hsq]
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
    simpa [Pi.pow_apply, integral_id_gaussianReal] using hv
  · simp only [hij, ↓reduceIte]
    let φ : (ι → ℝ) → (ι → ℝ) := fun g k ↦ if k ≠ i then g k else -g k
    have hmp : MeasurePreserving φ μ μ := measurePreserving_flip_pi_gaussianReal (fun k ↦ k ≠ i)
    have heq : ∫ g, g i * g j ∂μ = ∫ g, φ g i * φ g j ∂μ := by
      conv_lhs => rw [← hmp.map_eq]
      rw [integral_map hmp.measurable.aemeasurable (by fun_prop)]
    have hneg : ∀ g : ι → ℝ, φ g i * φ g j = -(g i * g j) := fun g ↦ by simp [φ, Ne.symm hij]
    simp_rw [hneg, integral_neg] at heq
    linarith

private theorem integral_linear_sq_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∫ g, (∑ i : ι, c i * g i) ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∑ i : ι, c i ^ 2 := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmem : ∀ i : ι, MemLp (fun g : ι → ℝ ↦ g i) 2 μ := fun i ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i)
  have hInt : ∀ i j : ι, Integrable (fun g : ι → ℝ ↦ c i * c j * (g i * g j)) μ := fun i j ↦
    ((hmem i).integrable_mul (hmem j)).const_mul _
  have hexp : (fun g : ι → ℝ ↦ (∑ i : ι, c i * g i) ^ 2) =
      fun g ↦ ∑ i : ι, ∑ j : ι, c i * c j * (g i * g j) := by
    ext g; rw [sq, Finset.sum_mul]
    congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
  rw [hexp, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hInt i j]
    simp only [μ, integral_const_mul, integral_mul_pi_gaussianReal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
  · intro i _; exact integrable_finsetSum _ fun j _ ↦ hInt i j

private theorem fin_filter_le_last {N : ℕ} (hN : 0 < N) :
    Finset.univ.filter (fun j : Fin N ↦ j ≤ ⟨N - 1, by omega⟩) = Finset.univ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Nat.le_sub_one_of_lt j.2

private theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  let c := ∫ ω, f ω ∂P
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * c * f ω + c ^ 2 :=
    funext fun _ ↦ by ring
  have h1 := integral_add (hf2.sub (hf.const_mul (2 * c))) (integrable_const (c ^ 2))
  simp only [Pi.sub_apply] at h1
  rw [integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h1
  rw [hexp, h1] at hnn; dsimp only [c] at hnn ⊢; linarith

/-- **Lévy's maximal expectation inequality** for independent centered real Gaussian variables. -/
theorem levy_maximal_integral_real {N : ℕ} (hN : 0 < N) (σ : Fin N → ℝ) :
    ∫ g, (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        fun k : Fin N ↦ |∑ j ∈ Finset.univ.filter (· ≤ k), σ j * g j|)
        ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) ≤
      2 * Real.sqrt (∑ j : Fin N, σ j ^ 2) := by
  let μ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let S : Fin N → (Fin N → ℝ) → ℝ := fun k g ↦ ∑ j ∈ Finset.univ.filter (· ≤ k), σ j * g j
  let φ : Fin N → (Fin N → ℝ) → (Fin N → ℝ) := fun k g j ↦ if j ≤ k then g j else -g j
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  have hS_last : ∀ g, S ⟨N - 1, by omega⟩ g = ∑ j : Fin N, σ j * g j := fun g ↦ by
    dsimp only [S]; rw [fin_filter_le_last hN]
  have hφ_symm : ∀ k g, S ⟨N - 1, by omega⟩ g + S ⟨N - 1, by omega⟩ (φ k g) = S k g + S k g := by
    intro k g
    rw [hS_last g, hS_last (φ k g), ← Finset.sum_add_distrib]
    dsimp only [S]
    rw [← Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k)]
    have h1 : ∑ j with j ≤ k, (σ j * g j + σ j * φ k g j) =
        ∑ j with j ≤ k, (σ j * g j + σ j * g j) :=
      Finset.sum_congr rfl fun x hx ↦ by simp [φ, (Finset.mem_filter.mp hx).2]
    have h2 : ∑ j with ¬j ≤ k, (σ j * g j + σ j * φ k g j) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [φ, (Finset.mem_filter.mp hx).2]
    rw [h1, h2, add_zero]
  have hS_mem : MemLp (S ⟨N - 1, by omega⟩) 2 μ := by
    rw [show S ⟨N - 1, by omega⟩ = fun g ↦ ∑ j : Fin N, σ j * g j from funext hS_last]
    exact memLp_finsetSum Finset.univ fun j _ ↦
      ((memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) j)).const_mul (σ j)
  obtain ⟨hM_sq_int, hM_sq_le⟩ := levy_maximal_sq_le_of_prob hN S φ
    (fun k ↦ Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
    (fun _ ↦ measurePreserving_flip_pi_gaussianReal _)
    (fun k j hjk g ↦ Finset.sum_congr rfl fun l hl ↦ by
      simp [φ, le_trans (Finset.mem_filter.mp hl).2 hjk])
    hφ_symm (hS_mem.integrable_norm_pow (by norm_num))
  have hsq_eq : ∫ g, ‖S ⟨N - 1, by omega⟩ g‖ ^ 2 ∂μ = ∑ j : Fin N, σ j ^ 2 := by
    have : (fun g ↦ ‖S ⟨N - 1, by omega⟩ g‖ ^ 2) = fun g ↦ (∑ j : Fin N, σ j * g j) ^ 2 := by
      ext g; rw [hS_last g, Real.norm_eq_abs, sq_abs]
    rw [this]; exact integral_linear_sq_pi_gaussianReal σ
  let M : (Fin N → ℝ) → ℝ := fun g ↦ Finset.univ.sup' hne fun k : Fin N ↦ |S k g|
  have hM_int : Integrable M μ := integrable_finset_sup' hne fun k _ ↦
    (integrable_finsetSum _ fun j _ ↦ (((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval _ j)).integrable one_le_two).const_mul (σ j)).abs
  have hM' : (fun g ↦ M g ^ 2) = fun g ↦ (Finset.univ.sup' hne fun k ↦ ‖S k g‖) ^ 2 :=
    funext fun _ ↦ by simp only [M, Real.norm_eq_abs]
  have h1 : ∫ g, M g ^ 2 ∂μ ≤ 2 * ∑ j : Fin N, σ j ^ 2 := by rw [hM', ← hsq_eq]; exact hM_sq_le
  have hc_sq := (sq_integral_le_integral_sq hM_int (hM'.symm ▸ hM_sq_int)).trans
    (by linarith [Fintype.sum_nonneg fun j ↦ sq_nonneg (σ j)] :
      ∫ g, M g ^ 2 ∂μ ≤ 4 * ∑ j : Fin N, σ j ^ 2)
  have hs4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs4] using Real.le_sqrt_of_sq_le hc_sq

/-- **Lévy's maximal expectation inequality** for independent centered complex Gaussian variables
`σ_j (G_j + i H_j)` with i.i.d. real standard normal components `G_j, H_j`. -/
theorem levy_maximal_integral_complex {N : ℕ} (hN : 0 < N) (σ : Fin N → ℝ) :
    ∫ g, (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        fun k : Fin N ↦ ‖∑ j ∈ Finset.univ.filter (· ≤ k),
          (σ j : ℂ) * ((g (j, 0) : ℂ) + Complex.I * (g (j, 1) : ℂ))‖)
        ∂(Measure.pi fun _ : Fin N × Fin 2 ↦ gaussianReal 0 1) ≤
      2 * Real.sqrt (∑ j : Fin N, σ j ^ 2) := by
  let μ : Measure (Fin N × Fin 2 → ℝ) := Measure.pi fun _ : Fin N × Fin 2 ↦ gaussianReal 0 1
  let S : Fin 2 → Fin N → (Fin N × Fin 2 → ℝ) → ℝ := fun idx k g ↦
    ∑ j ∈ Finset.univ.filter (· ≤ k), σ j * g (j, idx)
  let φ : Fin N → (Fin N × Fin 2 → ℝ) → (Fin N × Fin 2 → ℝ) :=
    fun k g p ↦ if p.1 ≤ k then g p else -g p
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  let m : Fin N := ⟨N - 1, by omega⟩
  have hS_last : ∀ idx g, S idx m g = ∑ j : Fin N, σ j * g (j, idx) := fun idx g ↦ by
    dsimp only [S, m]; rw [fin_filter_le_last hN]
  have hM_sq : ∀ idx : Fin 2,
      Integrable (fun g ↦ (Finset.univ.sup' hne fun k : Fin N ↦ |S idx k g|) ^ 2) μ ∧
        ∫ g, (Finset.univ.sup' hne fun k : Fin N ↦ |S idx k g|) ^ 2 ∂μ ≤
          2 * ∑ j : Fin N, σ j ^ 2 := by
    intro idx
    have hφ_symm : ∀ k g, S idx m g + S idx m (φ k g) = S idx k g + S idx k g := fun k g ↦ by
      rw [hS_last idx g, hS_last idx (φ k g), ← Finset.sum_add_distrib]
      dsimp only [S]
      rw [← Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k)]
      have h1 : ∑ j with j ≤ k, (σ j * g (j, idx) + σ j * φ k g (j, idx)) =
          ∑ j with j ≤ k, (σ j * g (j, idx) + σ j * g (j, idx)) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [φ, (Finset.mem_filter.mp hx).2]
      have h2 : ∑ j with ¬j ≤ k, (σ j * g (j, idx) + σ j * φ k g (j, idx)) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [φ, (Finset.mem_filter.mp hx).2]
      rw [h1, h2, add_zero]
    have hS_mem : MemLp (S idx m) 2 μ := by
      rw [show S idx m = fun g ↦ ∑ j : Fin N, σ j * g (j, idx) from funext (hS_last idx)]
      exact memLp_finsetSum Finset.univ fun j _ ↦
        ((memLp_id_gaussianReal 2).comp_measurePreserving
          (measurePreserving_eval _ (j, idx))).const_mul _
    have hle := levy_maximal_sq_le_of_prob hN (S idx) φ
      (fun k ↦ Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (measurable_pi_apply (j, idx)))
      (fun k ↦ measurePreserving_flip_pi_gaussianReal (fun p : Fin N × Fin 2 ↦ p.1 ≤ k))
      (fun k j hjk g ↦ Finset.sum_congr rfl fun l hl ↦ by
        simp [φ, le_trans (Finset.mem_filter.mp hl).2 hjk])
      hφ_symm (hS_mem.integrable_norm_pow (by norm_num))
    let c : Fin N × Fin 2 → ℝ := fun p ↦ if p.2 = idx then σ p.1 else 0
    have hsq_eq : ∫ g, ‖S idx m g‖ ^ 2 ∂μ = ∑ j : Fin N, σ j ^ 2 := by
      have hexp : (fun g ↦ ‖S idx m g‖ ^ 2) = fun g ↦ (∑ p : Fin N × Fin 2, c p * g p) ^ 2 := by
        ext g; rw [Real.norm_eq_abs, sq_abs, hS_last idx g, Fintype.sum_prod_type]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by fin_cases idx <;> simp [c]
      rw [hexp, integral_linear_sq_pi_gaussianReal c, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ ↦ by fin_cases idx <;> simp [c]
    exact ⟨by simpa only [Real.norm_eq_abs] using hle.1,
      by rw [← hsq_eq]; simpa only [Real.norm_eq_abs] using hle.2⟩
  let M : Fin 2 → (Fin N × Fin 2 → ℝ) → ℝ := fun idx g ↦
    Finset.univ.sup' hne fun k : Fin N ↦ |S idx k g|
  let supC : (Fin N × Fin 2 → ℝ) → ℝ := fun g ↦
    Finset.univ.sup' hne fun k : Fin N ↦
      ‖∑ j ∈ Finset.univ.filter (· ≤ k),
        (σ j : ℂ) * ((g (j, 0) : ℂ) + Complex.I * (g (j, 1) : ℂ))‖
  have hpt_sq : ∀ g, supC g ^ 2 ≤ M 0 g ^ 2 + M 1 g ^ 2 := fun g ↦ by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' hne fun k : Fin N ↦
      ‖∑ j ∈ Finset.univ.filter (· ≤ k),
        (σ j : ℂ) * ((g (j, 0) : ℂ) + Complex.I * (g (j, 1) : ℂ))‖
    have hre : (∑ j ∈ Finset.univ.filter (· ≤ k),
        (σ j : ℂ) * ((g (j, 0) : ℂ) + Complex.I * (g (j, 1) : ℂ))).re = S 0 k g := by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    have him : (∑ j ∈ Finset.univ.filter (· ≤ k),
        (σ j : ℂ) * ((g (j, 0) : ℂ) + Complex.I * (g (j, 1) : ℂ))).im = S 1 k g := by
      rw [Complex.im_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    have h0 : |S 0 k g| ≤ M 0 g := Finset.le_sup' (fun i ↦ |S 0 i g|) (Finset.mem_univ k)
    have h1 : |S 1 k g| ≤ M 1 g := Finset.le_sup' (fun i ↦ |S 1 i g|) (Finset.mem_univ k)
    rw [show supC g = _ from hk, Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith [abs_nonneg (S 0 k g), abs_nonneg (S 1 k g), sq_abs (S 0 k g), sq_abs (S 1 k g)]
  have hcoord_int : ∀ p : Fin N × Fin 2, Integrable (fun g : Fin N × Fin 2 → ℝ ↦ g p) μ :=
    fun p ↦ ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin N × Fin 2 ↦ gaussianReal 0 1) p)).integrable one_le_two
  have hsup_int : Integrable supC μ := integrable_finset_sup' hne fun k _ ↦
    (integrable_finsetSum _ fun j _ ↦
      ((Complex.ofRealCLM.integrable_comp (hcoord_int (j, 0))).add
        ((Complex.ofRealCLM.integrable_comp (hcoord_int (j, 1))).const_mul Complex.I)).const_mul
        (σ j : ℂ)).norm
  have hsup_sq_int : Integrable (fun g ↦ supC g ^ 2) μ :=
    ((hM_sq 0).1.add (hM_sq 1).1).mono' (hsup_int.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun g ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sq g)
  have hint_le : ∫ g, supC g ^ 2 ∂μ ≤ 4 * ∑ j : Fin N, σ j ^ 2 := by
    have hsum : Integrable (fun g ↦ M 0 g ^ 2 + M 1 g ^ 2) μ := (hM_sq 0).1.add (hM_sq 1).1
    have h1 := integral_mono hsup_sq_int hsum hpt_sq
    rw [integral_add (hM_sq 0).1 (hM_sq 1).1] at h1
    linarith [(hM_sq 0).2, (hM_sq 1).2]
  have hs4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs4] using
    Real.le_sqrt_of_sq_le ((sq_integral_le_integral_sq hsup_int hsup_sq_int).trans hint_le)

/-! ### 3. Maximal expectation bounds (`main.tex:315-316`, Eq. (5)) -/

private theorem am_gm_gram_bound {N : ℕ} (c : Fin N → ℝ) (W : Fin N → Fin N → ℝ)
    (hW_nn : ∀ i j, 0 ≤ W i j) (hW_symm : ∀ i j, W i j = W j i) :
    ∑ i : Fin N, ∑ j : Fin N, |c i| * |c j| * W i j ≤
      ∑ i : Fin N, c i ^ 2 * (∑ j : Fin N, W i j) := by
  have h1 : ∀ i j : Fin N, |c i| * |c j| * W i j ≤ (c i ^ 2 + c j ^ 2) / 2 * W i j :=
    fun i j ↦ mul_le_mul_of_nonneg_right (by
      nlinarith [sq_nonneg (|c i| - |c j|), sq_abs (c i), sq_abs (c j)]) (hW_nn i j)
  calc ∑ i : Fin N, ∑ j : Fin N, |c i| * |c j| * W i j
      ≤ ∑ i : Fin N, ∑ j : Fin N, (c i ^ 2 + c j ^ 2) / 2 * W i j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h1 i j
    _ = (∑ i : Fin N, ∑ j : Fin N, c i ^ 2 / 2 * W i j) +
          (∑ i : Fin N, ∑ j : Fin N, c i ^ 2 / 2 * W i j) := by
          simp_rw [add_div, add_mul, Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hW_symm j i]
    _ = ∑ i : Fin N, c i ^ 2 * (∑ j : Fin N, W i j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem finset_sum_Icc_eq_fin {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ k : Fin N, f (k.1 + 1) :=
  (Finset.sum_nbij (fun k : Fin N ↦ k.1 + 1)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by dsimp at h; omega))
    (fun n hn ↦ ⟨⟨n - 1, by simp only [Finset.mem_coe, Finset.mem_Icc] at hn; omega⟩,
      Finset.mem_coe.mpr (Finset.mem_univ _),
      by simp only [Finset.mem_coe, Finset.mem_Icc] at hn; dsimp; omega⟩)
    (fun _ _ ↦ rfl)).symm

private theorem finset_sum_Icc_eq_fin_filter {α : Type*} [AddCommMonoid α] {N : ℕ}
    (k : Fin N) (f : ℕ → α) :
    ∑ n ∈ Finset.Icc 1 (k.1 + 1), f n = ∑ j ∈ Finset.univ.filter (· ≤ k), f (j.1 + 1) :=
  (Finset.sum_nbij (fun j : Fin N ↦ j.1 + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr
      ⟨by omega, by have := (Finset.mem_filter.mp hj).2; rw [Fin.le_def] at this; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by dsimp at h; omega))
    (fun n hn ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hn
      exact ⟨⟨n - 1, by omega⟩, by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega,
        by dsimp; omega⟩)
    (fun _ _ ↦ rfl)).symm

private theorem partialSum_eq_sum_ite {Ω 𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜)
    {N : ℕ} (k : Fin N) (ω : Ω) :
    partialSum a X (k.1 + 1) ω =
      ∑ j : Fin N, (if j ≤ k then (1 : 𝕜) else 0) * (a (j.1 + 1) * X (j.1 + 1) ω) := by
  rw [partialSum_def, finset_sum_Icc_eq_fin_filter k (fun n ↦ a n * X n ω)]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]

/-- Real maximal expectation bound (`main.tex:315-316`, Eq. (5), label: `smewqweq234`) for a
centered real Gaussian process. -/
theorem gaussian_maximal_abs_le_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hmean : ∀ n : ℕ+, ∫ ω, X n ω ∂P = 0) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, ((Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun n ↦ |partialSum a X n ω|) ∂P ≤
      2 * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        |a n| * |a m| * |gramEntry P X n m|) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hN0 : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let U : Ω → Bool × Fin N → ℝ := fun ω p ↦ sgn p.1 * partialSum a X (p.2.1 + 1) ω
  let W : Fin N → Fin N → ℝ := fun i j ↦
    |a (i.1 + 1)| * |a (j.1 + 1)| * |gramEntry P X (i.1 + 1) (j.1 + 1)|
  let σ : Fin N → ℝ := fun i ↦ Real.sqrt (∑ j : Fin N, W i j)
  let B : (Bool × Fin N) → Fin N → ℝ := fun p j ↦ if j ≤ p.2 then sgn p.1 * σ j else 0
  have hU_gauss : HasGaussianLaw U P := by
    let Iset : Finset ℕ := Finset.Icc 1 N
    let L : (Iset → ℝ) →ₗ[ℝ] (Bool × Fin N → ℝ) :=
      { toFun := fun v p ↦ sgn p.1 * ∑ j ∈ Finset.univ.filter (· ≤ p.2),
          a (j.1 + 1) * v ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        map_add' := fun v w ↦ by
          ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
    have hEq : U = fun ω ↦ L.toContinuousLinearMap (Iset.restrict (X · ω)) := by
      ext ω p
      simp only [U, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        partialSum_def]
      congr 1; exact finset_sum_Icc_eq_fin_filter p.2 (fun n ↦ a n * X n ω)
    rw [hEq]
    exact (hX.hasGaussianLaw Iset).map_fun L.toContinuousLinearMap
  have hU0 : ∀ p, ∫ ω, U ω p ∂P = 0 := by
    intro p
    have hps : (fun ω ↦ U ω p) = fun ω ↦ sgn p.1 * ∑ n ∈ Finset.Icc 1 (p.2.1 + 1), a n * X n ω :=
      funext fun ω ↦ by simp [U, partialSum_def]
    rw [hps, integral_const_mul, integral_finsetSum]
    · rw [Finset.sum_eq_zero fun n hn ↦ ?_, mul_zero]
      have h0 : ∫ ω, X n ω ∂P = 0 := hmean ⟨n, (Finset.mem_Icc.mp hn).1⟩
      rw [integral_const_mul, h0, mul_zero]
    · intro n _; exact ((hX.hasGaussianLaw_eval n).integrable).const_mul (a n)
  obtain ⟨A, hA_sq, hA_int⟩ := hasGaussianLaw_linear_rep hU_gauss hU0
  have hcomp : ∀ p q : Bool × Fin N,
      ∑ r : Bool × Fin N, (A p r - A q r) ^ 2 ≤ ∑ j : Fin N, (B p j - B q j) ^ 2 := by
    intro p q
    rw [hA_sq p q]
    let c : Fin N → ℝ := fun j ↦
      (if j ≤ p.2 then sgn p.1 else 0) - (if j ≤ q.2 then sgn q.1 else 0)
    have hdiff : ∀ ω, U ω p - U ω q = ∑ j : Fin N, c j * a (j.1 + 1) * X (j.1 + 1) ω := by
      intro ω
      simp only [U, partialSum_eq_sum_ite, Finset.mul_sum, ← Finset.sum_sub_distrib, c]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have hInt_term : ∀ i j : Fin N,
        Integrable (fun ω ↦ (c i * a (i.1 + 1)) * (c j * a (j.1 + 1)) *
          (X (i.1 + 1) ω * X (j.1 + 1) ω)) P := fun i j ↦
      (((hX.hasGaussianLaw_eval (i.1 + 1)).memLp_two).integrable_mul
        ((hX.hasGaussianLaw_eval (j.1 + 1)).memLp_two)).const_mul _
    have hLHS : ∫ ω, (U ω p - U ω q) ^ 2 ∂P =
        ∑ i : Fin N, ∑ j : Fin N, (c i * a (i.1 + 1)) * (c j * a (j.1 + 1)) *
          gramEntry P X (i.1 + 1) (j.1 + 1) := by
      have hexp : (fun ω ↦ (U ω p - U ω q) ^ 2) =
          fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, (c i * a (i.1 + 1)) * (c j * a (j.1 + 1)) *
            (X (i.1 + 1) ω * X (j.1 + 1) ω) := by
        ext ω; rw [hdiff ω, sq, Finset.sum_mul]
        congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
      rw [hexp, integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hInt_term i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, gramEntry_def]; simp
      · intro i _; exact integrable_finsetSum _ fun j _ ↦ hInt_term i j
    have hRHS : ∑ j : Fin N, (B p j - B q j) ^ 2 =
        ∑ i : Fin N, c i ^ 2 * (∑ j : Fin N, W i j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hBsub : B p i - B q i = c i * σ i := by dsimp only [B, c]; split_ifs <;> ring
      rw [hBsub, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by positivity)]
    rw [hLHS, hRHS]
    calc ∑ i : Fin N, ∑ j : Fin N, (c i * a (i.1 + 1)) * (c j * a (j.1 + 1)) *
            gramEntry P X (i.1 + 1) (j.1 + 1)
        ≤ ∑ i : Fin N, ∑ j : Fin N, |c i| * |c j| * W i j := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            calc (c i * a (i.1 + 1)) * (c j * a (j.1 + 1)) * gramEntry P X (i.1 + 1) (j.1 + 1)
                ≤ |(c i * a (i.1 + 1)) * (c j * a (j.1 + 1)) *
                    gramEntry P X (i.1 + 1) (j.1 + 1)| := le_abs_self _
              _ = |c i| * |c j| * W i j := by simp only [W, abs_mul]; ring
      _ ≤ ∑ i : Fin N, c i ^ 2 * (∑ j : Fin N, W i j) :=
            am_gm_gram_bound c W (fun _ _ ↦ by positivity) fun i j ↦ by
              simp only [W]
              have hs : |gramEntry P X (i.1 + 1) (j.1 + 1)| =
                  |gramEntry P X (j.1 + 1) (i.1 + 1)| := by
                simpa [Real.norm_eq_abs] using norm_gramEntry_comm P X (i.1 + 1) (j.1 + 1)
              rw [hs]; ring
  have hSF := TauCeti.Probability.integral_sup'_le_of_sq_sub_le_pi_gaussianReal A B hcomp
  rw [← hA_int] at hSF
  have hsupU : ∀ ω, Finset.univ.sup' Finset.univ_nonempty (U ω) =
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun n ↦ |partialSum a X n ω| := by
    intro ω
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      have hp : p.2.1 + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc U ω p ≤ |U ω p| := le_abs_self _
        _ = |partialSum a X (p.2.1 + 1) ω| := by
              simp only [U, abs_mul, sgn]; split_ifs <;> simp
        _ ≤ _ := Finset.le_sup' (f := fun n ↦ |partialSum a X n ω|) hp
    · refine Finset.sup'_le _ _ fun n hn ↦ ?_
      have hn1 := Finset.mem_Icc.mp hn
      let k : Fin N := ⟨n - 1, by omega⟩
      have hk : k.1 + 1 = n := by dsimp [k]; omega
      rcases le_total 0 (partialSum a X n ω) with hpos | hneg
      · rw [abs_of_nonneg hpos, show partialSum a X n ω = U ω (true, k) by simp [U, sgn, hk]]
        exact Finset.le_sup' (U ω) (Finset.mem_univ (true, k))
      · rw [abs_of_nonpos hneg, show -partialSum a X n ω = U ω (false, k) by simp [U, sgn, hk]]
        exact Finset.le_sup' (U ω) (Finset.mem_univ (false, k))
  have hsupB : ∀ g : Fin N → ℝ,
      Finset.univ.sup' Finset.univ_nonempty (fun p : Bool × Fin N ↦ ∑ j : Fin N, B p j * g j) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin N ↦ |∑ j ∈ Finset.univ.filter (· ≤ k), σ j * g j|) := by
    intro g
    have hsumB : ∀ p : Bool × Fin N,
        ∑ j : Fin N, B p j * g j =
          sgn p.1 * ∑ j ∈ Finset.univ.filter (· ≤ p.2), σ j * g j := fun p ↦ by
      simp only [B, ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      rw [hsumB p]
      calc sgn p.1 * ∑ j ∈ Finset.univ.filter (· ≤ p.2), σ j * g j
          ≤ |sgn p.1 * ∑ j ∈ Finset.univ.filter (· ≤ p.2), σ j * g j| := le_abs_self _
        _ = |∑ j ∈ Finset.univ.filter (· ≤ p.2), σ j * g j| := by
              rw [abs_mul]; dsimp [sgn]; split_ifs <;> simp
        _ ≤ _ := Finset.le_sup'
              (f := fun k : Fin N ↦ |∑ j ∈ Finset.univ.filter (· ≤ k), σ j * g j|)
              (Finset.mem_univ p.2)
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      rcases le_total 0 (∑ j ∈ Finset.univ.filter (· ≤ k), σ j * g j) with hpos | hneg
      · rw [abs_of_nonneg hpos, show ∑ j ∈ Finset.univ.filter (· ≤ k), σ j * g j =
            ∑ j : Fin N, B (true, k) j * g j by rw [hsumB]; simp [sgn]]
        exact Finset.le_sup' (f := fun p : Bool × Fin N ↦ ∑ j : Fin N, B p j * g j)
          (Finset.mem_univ (true, k))
      · rw [abs_of_nonpos hneg, show -(∑ j ∈ Finset.univ.filter (· ≤ k), σ j * g j) =
            ∑ j : Fin N, B (false, k) j * g j by rw [hsumB]; simp [sgn]]
        exact Finset.le_sup' (f := fun p : Bool × Fin N ↦ ∑ j : Fin N, B p j * g j)
          (Finset.mem_univ (false, k))
  simp_rw [hsupU, hsupB] at hSF
  have hLevy := levy_maximal_integral_real hN0 σ
  have hσ_sq : ∑ j : Fin N, σ j ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, |a n| * |a m| * |gramEntry P X n m| := by
    rw [finset_sum_Icc_eq_fin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by positivity), finset_sum_Icc_eq_fin]
  rw [hσ_sq] at hLevy
  exact le_trans hSF hLevy

private theorem exists_angle_grid_cos_mul_norm_le {M : ℕ} (hM : 0 < M) (z : ℂ) :
    ∃ r : Fin M, Real.cos (Real.pi / M) * ‖z‖ ≤
      (Complex.exp (-(2 * Real.pi * (r : ℝ) / (M : ℝ) : ℂ) * Complex.I) * z).re := by
  by_cases hz : z = 0
  · exact ⟨⟨0, hM⟩, by simp [hz]⟩
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    let φ : ℝ := Complex.arg z
    let k : ℤ := round (φ * M / (2 * Real.pi))
    let rNat : ℕ := (k % (M : ℤ)).toNat
    have hr_lt : rNat < M := by
      have h1 : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k (by omega)
      have h2 : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k (by omega)
      omega
    refine ⟨⟨rNat, hr_lt⟩, ?_⟩
    have hre : (Complex.exp (-(2 * Real.pi * (rNat : ℝ) / (M : ℝ) : ℂ) * Complex.I) * z).re =
        ‖z‖ * Real.cos (φ - 2 * Real.pi * (rNat : ℝ) / (M : ℝ)) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      have hmul : Complex.exp (-(2 * Real.pi * (rNat : ℝ) / (M : ℝ) : ℂ) * Complex.I) *
            ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
          (‖z‖ : ℂ) * Complex.exp (((φ - 2 * Real.pi * (rNat : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            Complex.I) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hre, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    have hmod : (rNat : ℤ) = k - (k / (M : ℤ)) * (M : ℤ) := by
      have h1 : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k (by omega)
      have h2 := Int.emod_add_mul_ediv k (M : ℤ)
      have : (rNat : ℤ) = k % (M : ℤ) := Int.toNat_of_nonneg h1
      linarith
    have hshift : φ - 2 * Real.pi * (rNat : ℝ) / (M : ℝ) =
        (φ - 2 * Real.pi * (k : ℝ) / (M : ℝ)) + (k / (M : ℤ) : ℤ) * (2 * Real.pi) := by
      have hr_cast : (rNat : ℝ) = (k : ℝ) - ((k / (M : ℤ) : ℤ) : ℝ) * (M : ℝ) := by
        exact_mod_cast hmod
      rw [hr_cast]; field_simp [hM_pos.ne']; ring
    rw [hshift, Real.cos_add_int_mul_two_pi]
    have hround : |φ * M / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hdiff : |φ - 2 * Real.pi * (k : ℝ) / (M : ℝ)| ≤ Real.pi / M := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hrewrite : φ - 2 * Real.pi * (k : ℝ) / (M : ℝ) =
          (2 * Real.pi / M) * (φ * M / (2 * Real.pi) - (k : ℝ)) := by
        field_simp [hM_pos.ne', Real.pi_ne_zero]
      rw [hrewrite, abs_mul, abs_of_pos (div_pos h2pi hM_pos)]
      calc 2 * Real.pi / M * |φ * M / (2 * Real.pi) - (k : ℝ)|
          ≤ 2 * Real.pi / M * (1 / 2) := mul_le_mul_of_nonneg_left hround (by positivity)
        _ = Real.pi / M := by ring
    rw [← Real.cos_abs (φ - 2 * Real.pi * (k : ℝ) / (M : ℝ))]
    have hpiM_le : Real.pi / M ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hM)
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans hdiff hpiM_le⟩ ⟨by positivity, hpiM_le⟩ hdiff

/-- Complex maximal expectation bound (`main.tex:315-316`, Eq. (5), label: `smewqweq234`) for a
centered complex Gaussian process. -/
theorem gaussian_maximal_norm_le_complex
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → ℂ} {X : ℕ → Ω → ℂ} (hX : IsGaussianProcess X P)
    (hmean : ∀ n : ℕ+, ∫ ω, X n ω ∂P = 0) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, ((Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun n ↦ ‖partialSum a X n ω‖) ∂P ≤
      2 * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hN0 : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  let W : Fin N → Fin N → ℝ := fun i j ↦
    ‖a (i.1 + 1)‖ * ‖a (j.1 + 1)‖ * ‖gramEntry P X (i.1 + 1) (j.1 + 1)‖
  let σ : Fin N → ℝ := fun i ↦ Real.sqrt (∑ j : Fin N, W i j)
  let supNorm : Ω → ℝ := fun ω ↦
    (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun n ↦ ‖partialSum a X n ω‖
  have hsupNorm_int : Integrable supNorm P :=
    integrable_finset_sup' (Finset.nonempty_Icc.mpr hN) fun n _ ↦ by
      have hps : Integrable (fun ω ↦ partialSum a X n ω) P := by
        simp_rw [partialSum_def]
        exact integrable_finsetSum _ fun k _ ↦ ((hX.hasGaussianLaw_eval k).integrable).const_mul _
      exact hps.norm
  have hM_bound : ∀ M : ℕ, 0 < M →
      Real.cos (Real.pi / M) * ∫ ω, supNorm ω ∂P ≤
        2 * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖) := by
    intro M hM
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let θ : Fin M → ℝ := fun r ↦ 2 * Real.pi * (r : ℝ) / (M : ℝ)
    let rot : Fin M → ℂ := fun r ↦ Complex.exp (-(θ r : ℂ) * Complex.I)
    have hrot_norm : ∀ r, ‖rot r‖ = 1 := fun r ↦ by
      dsimp only [rot]
      rw [show -(θ r : ℂ) * Complex.I = ((-θ r : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-θ r)
    let U : Ω → Fin M × Fin N → ℝ := fun ω p ↦ (rot p.1 * partialSum a X (p.2.1 + 1) ω).re
    let B : (Fin M × Fin N) → Fin N × Fin 2 → ℝ := fun p q ↦
      if q.1 ≤ p.2 then
        if q.2 = 0 then (rot p.1).re * σ q.1 else -(rot p.1).im * σ q.1
      else 0
    have hU_gauss : HasGaussianLaw U P := by
      let Iset : Finset ℕ := Finset.Icc 1 N
      let L : (Iset → ℂ) →ₗ[ℝ] (Fin M × Fin N → ℝ) :=
        { toFun := fun v p ↦ (rot p.1 * ∑ j ∈ Finset.univ.filter (· ≤ p.2),
            a (j.1 + 1) * v ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).re
          map_add' := fun v w ↦ by
            ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]
          map_smul' := fun r v ↦ by
            ext p
            simp only [Pi.smul_apply, RingHom.id_apply, Complex.real_smul, smul_eq_mul]
            rw [← Complex.re_ofReal_mul]
            congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring }
      have hEq : U = fun ω ↦ L.toContinuousLinearMap (Iset.restrict (X · ω)) := by
        ext ω p
        simp only [U, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          partialSum_def]
        congr 2; exact finset_sum_Icc_eq_fin_filter p.2 (fun n ↦ a n * X n ω)
      rw [hEq]
      exact (hX.hasGaussianLaw Iset).map_fun L.toContinuousLinearMap
    have hU0 : ∀ p, ∫ ω, U ω p ∂P = 0 := by
      intro p
      have hps : (fun ω ↦ U ω p) =
          fun ω ↦ ∑ n ∈ Finset.Icc 1 (p.2.1 + 1), (rot p.1 * a n * X n ω).re := by
        ext ω; simp only [U, partialSum_def, Finset.mul_sum, Complex.re_sum, mul_assoc]
      rw [hps, integral_finsetSum]
      · refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hre_int : ∫ ω, (rot p.1 * a n * X n ω).re ∂P =
            (∫ ω, rot p.1 * a n * X n ω ∂P).re :=
          Complex.reCLM.integral_comp_comm (((hX.hasGaussianLaw_eval n).integrable).const_mul _)
        have h0 : ∫ ω, X n ω ∂P = 0 := hmean ⟨n, (Finset.mem_Icc.mp hn).1⟩
        rw [hre_int, integral_const_mul, h0, mul_zero, Complex.zero_re]
      · intro n _
        exact Complex.reCLM.integrable_comp (((hX.hasGaussianLaw_eval n).integrable).const_mul _)
    obtain ⟨A, hA_sq, hA_int⟩ := hasGaussianLaw_linear_rep hU_gauss hU0
    have hcomp : ∀ p q : Fin M × Fin N,
        ∑ r : Fin M × Fin N, (A p r - A q r) ^ 2 ≤
          ∑ s : Fin N × Fin 2, (B p s - B q s) ^ 2 := by
      intro p q
      rw [hA_sq p q]
      let c : Fin N → ℂ := fun j ↦
        (if j ≤ p.2 then rot p.1 else 0) - (if j ≤ q.2 then rot q.1 else 0)
      have hdiff : ∀ ω, U ω p - U ω q =
          (∑ j : Fin N, c j * a (j.1 + 1) * X (j.1 + 1) ω).re := by
        intro ω
        simp only [U, partialSum_eq_sum_ite, ← Complex.sub_re, Finset.mul_sum,
          ← Finset.sum_sub_distrib, c]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      have hInt_normSq : Integrable
          (fun ω ↦ ‖∑ j : Fin N, c j * a (j.1 + 1) * X (j.1 + 1) ω‖ ^ 2) P :=
        (memLp_finsetSum Finset.univ fun j _ ↦
          ((hX.hasGaussianLaw_eval (j.1 + 1)).memLp_two).const_mul _).integrable_norm_pow
          (by norm_num)
      have hInt_reSq : Integrable (fun ω ↦ (U ω p - U ω q) ^ 2) P :=
        (((hU_gauss.eval p).memLp_two).sub ((hU_gauss.eval q).memLp_two)).integrable_sq
      have hle_norm : ∫ ω, (U ω p - U ω q) ^ 2 ∂P ≤
          ∫ ω, ‖∑ j : Fin N, c j * a (j.1 + 1) * X (j.1 + 1) ω‖ ^ 2 ∂P := by
        refine integral_mono hInt_reSq hInt_normSq fun ω ↦ ?_
        rw [hdiff ω]
        have := Complex.abs_re_le_norm (∑ j : Fin N, c j * a (j.1 + 1) * X (j.1 + 1) ω)
        nlinarith [abs_nonneg (∑ j : Fin N, c j * a (j.1 + 1) * X (j.1 + 1) ω).re, sq_abs
          (∑ j : Fin N, c j * a (j.1 + 1) * X (j.1 + 1) ω).re]
      have hInt_pair : ∀ i j : Fin N, Integrable
          (fun ω ↦ (c i * a (i.1 + 1)) * starRingEnd ℂ (c j * a (j.1 + 1)) *
            (X (i.1 + 1) ω * starRingEnd ℂ (X (j.1 + 1) ω))) P := fun i j ↦
        (((hX.hasGaussianLaw_eval (i.1 + 1)).memLp_two).integrable_mul
          (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
            ((hX.hasGaussianLaw_eval (j.1 + 1)).memLp_two))).const_mul _
      have hexp_norm : ∫ ω, ‖∑ j : Fin N, c j * a (j.1 + 1) * X (j.1 + 1) ω‖ ^ 2 ∂P =
          (∑ i : Fin N, ∑ j : Fin N, (c i * a (i.1 + 1)) * starRingEnd ℂ (c j * a (j.1 + 1)) *
            gramEntry P X (i.1 + 1) (j.1 + 1)).re := by
        have hpt : ∀ ω, ‖∑ j : Fin N, c j * a (j.1 + 1) * X (j.1 + 1) ω‖ ^ 2 =
            (∑ i : Fin N, ∑ j : Fin N, (c i * a (i.1 + 1)) * starRingEnd ℂ (c j * a (j.1 + 1)) *
              (X (i.1 + 1) ω * starRingEnd ℂ (X (j.1 + 1) ω))).re := by
          intro ω
          rw [← Complex.ofReal_re (‖_‖ ^ 2), Complex.ofReal_pow, ← Complex.mul_conj',
            Finset.sum_mul, map_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul]; ring
        simp_rw [hpt]
        have hsum_int : Integrable (fun ω ↦ ∑ i : Fin N, ∑ j : Fin N,
            (c i * a (i.1 + 1)) * starRingEnd ℂ (c j * a (j.1 + 1)) *
              (X (i.1 + 1) ω * starRingEnd ℂ (X (j.1 + 1) ω))) P :=
          integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt_pair i j
        change ∫ ω, Complex.reCLM _ ∂P = Complex.reCLM _
        rw [Complex.reCLM.integral_comp_comm hsum_int]
        congr 1
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt_pair i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hInt_pair i j]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, gramEntry_def]
      have hRHS : ∑ s : Fin N × Fin 2, (B p s - B q s) ^ 2 =
          ∑ i : Fin N, ‖c i‖ ^ 2 * (∑ j : Fin N, W i j) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_two]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h0 : B p (i, 0) - B q (i, 0) = (c i).re * σ i := by
          by_cases hp : i ≤ p.2 <;> by_cases hq : i ≤ q.2 <;> simp [B, c, hp, hq]; ring
        have h1 : B p (i, 1) - B q (i, 1) = -(c i).im * σ i := by
          by_cases hp : i ≤ p.2 <;> by_cases hq : i ≤ q.2 <;> simp [B, c, hp, hq, h10]; ring
        rw [h0, h1, mul_pow, mul_pow, neg_sq, ← add_mul,
          Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by positivity),
          Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [hRHS]
      calc ∫ ω, (U ω p - U ω q) ^ 2 ∂P
          ≤ (∑ i : Fin N, ∑ j : Fin N, (c i * a (i.1 + 1)) * starRingEnd ℂ (c j * a (j.1 + 1)) *
              gramEntry P X (i.1 + 1) (j.1 + 1)).re := hle_norm.trans_eq hexp_norm
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖c i‖ * ‖c j‖ * W i j := by
              rw [Complex.re_sum]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Complex.re_sum]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              calc ((c i * a (i.1 + 1)) * starRingEnd ℂ (c j * a (j.1 + 1)) *
                      gramEntry P X (i.1 + 1) (j.1 + 1)).re
                  ≤ ‖(c i * a (i.1 + 1)) * starRingEnd ℂ (c j * a (j.1 + 1)) *
                      gramEntry P X (i.1 + 1) (j.1 + 1)‖ := Complex.re_le_norm _
                _ = ‖c i‖ * ‖c j‖ * W i j := by
                      simp only [W, norm_mul, RCLike.norm_conj]; ring
        _ ≤ ∑ i : Fin N, ‖c i‖ ^ 2 * (∑ j : Fin N, W i j) := by
              have h := am_gm_gram_bound (fun i ↦ ‖c i‖) W (fun _ _ ↦ by positivity) fun i j ↦ by
                simp only [W]; rw [norm_gramEntry_comm]; ring
              simpa only [abs_of_nonneg (norm_nonneg _)] using h
    have hSF := TauCeti.Probability.integral_sup'_le_of_sq_sub_le_pi_gaussianReal A B hcomp
    rw [← hA_int] at hSF
    have hlow : ∀ ω, Real.cos (Real.pi / M) * supNorm ω ≤
        Finset.univ.sup' Finset.univ_nonempty (U ω) := by
      intro ω
      obtain ⟨n, hn, hsup_eq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hN)
        (fun n ↦ ‖partialSum a X n ω‖)
      have hn1 := Finset.mem_Icc.mp hn
      let k : Fin N := ⟨n - 1, by omega⟩
      have hk : k.1 + 1 = n := by dsimp [k]; omega
      obtain ⟨r, hr⟩ := exists_angle_grid_cos_mul_norm_le hM (partialSum a X n ω)
      calc Real.cos (Real.pi / M) * supNorm ω
          = Real.cos (Real.pi / M) * ‖partialSum a X n ω‖ := by rw [← hsup_eq]
        _ ≤ U ω (r, k) := by dsimp only [U, rot, θ]; rw [hk]; push_cast; exact hr
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (U ω) :=
              Finset.le_sup' (U ω) (Finset.mem_univ (r, k))
    have hU_sup_int : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (U ω)) P :=
      integrable_finset_sup' Finset.univ_nonempty fun p _ ↦ (hU_gauss.eval p).integrable
    have hlow_int : Real.cos (Real.pi / M) * ∫ ω, supNorm ω ∂P ≤
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (U ω) ∂P := by
      rw [← integral_const_mul]
      exact integral_mono (hsupNorm_int.const_mul _) hU_sup_int hlow
    let μ₂ : Measure (Fin N × Fin 2 → ℝ) := Measure.pi fun _ : Fin N × Fin 2 ↦ gaussianReal 0 1
    let supT : (Fin N × Fin 2 → ℝ) → ℝ := fun g ↦
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin N ↦
        ‖∑ j ∈ Finset.univ.filter (· ≤ k),
          (σ j : ℂ) * ((g (j, 0) : ℂ) + Complex.I * (g (j, 1) : ℂ))‖
    have hB_le_T : ∀ g, Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin M × Fin N ↦ ∑ s : Fin N × Fin 2, B p s * g s) ≤ supT g := by
      intro g
      refine Finset.sup'_le _ _ fun p _ ↦ ?_
      have hre_eq : ∑ s : Fin N × Fin 2, B p s * g s =
          (rot p.1 * ∑ j ∈ Finset.univ.filter (· ≤ p.2),
            (σ j : ℂ) * ((g (j, 0) : ℂ) + Complex.I * (g (j, 1) : ℂ))).re := by
        rw [Fintype.sum_prod_type, Finset.mul_sum, Complex.re_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.sum_univ_two]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        by_cases hjp : j ≤ p.2
        · simp only [B, hjp, ↓reduceIte, h10, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im]
          ring
        · simp [B, hjp]
      rw [hre_eq]
      calc (rot p.1 * ∑ j ∈ Finset.univ.filter (· ≤ p.2),
              (σ j : ℂ) * ((g (j, 0) : ℂ) + Complex.I * (g (j, 1) : ℂ))).re
          ≤ ‖rot p.1 * ∑ j ∈ Finset.univ.filter (· ≤ p.2),
              (σ j : ℂ) * ((g (j, 0) : ℂ) + Complex.I * (g (j, 1) : ℂ))‖ := Complex.re_le_norm _
        _ = ‖∑ j ∈ Finset.univ.filter (· ≤ p.2),
              (σ j : ℂ) * ((g (j, 0) : ℂ) + Complex.I * (g (j, 1) : ℂ))‖ := by
              rw [norm_mul, hrot_norm, one_mul]
        _ ≤ supT g := Finset.le_sup'
              (f := fun k : Fin N ↦ ‖∑ j ∈ Finset.univ.filter (· ≤ k),
                (σ j : ℂ) * ((g (j, 0) : ℂ) + Complex.I * (g (j, 1) : ℂ))‖)
              (Finset.mem_univ p.2)
    have hcoord_int : ∀ s : Fin N × Fin 2, Integrable (fun g : Fin N × Fin 2 → ℝ ↦ g s) μ₂ :=
      fun s ↦ ((memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin N × Fin 2 ↦ gaussianReal 0 1) s)).integrable
        one_le_two
    have hB_int : Integrable (fun g ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin M × Fin N ↦ ∑ s : Fin N × Fin 2, B p s * g s)) μ₂ :=
      integrable_finset_sup' Finset.univ_nonempty fun p _ ↦
        integrable_finsetSum _ fun s _ ↦ (hcoord_int s).const_mul (B p s)
    have hT_int : Integrable supT μ₂ :=
      integrable_finset_sup' Finset.univ_nonempty fun k _ ↦
        (integrable_finsetSum _ fun j _ ↦
          ((Complex.ofRealCLM.integrable_comp (hcoord_int (j, 0))).add
            ((Complex.ofRealCLM.integrable_comp (hcoord_int (j, 1))).const_mul
              Complex.I)).const_mul (σ j : ℂ)).norm
    have hup_int : ∫ g, (Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin M × Fin N ↦ ∑ s : Fin N × Fin 2, B p s * g s)) ∂μ₂ ≤
        ∫ g, supT g ∂μ₂ :=
      integral_mono hB_int hT_int hB_le_T
    have hLevy := levy_maximal_integral_complex hN0 σ
    have hσ_sq : ∑ j : Fin N, σ j ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ := by
      rw [finset_sum_Icc_eq_fin]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by positivity), finset_sum_Icc_eq_fin]
    rw [hσ_sq] at hLevy
    exact le_trans (le_trans hlow_int hSF) (le_trans hup_int hLevy)
  have htend : Tendsto (fun M : ℕ ↦ Real.cos (Real.pi / (M + 1 : ℕ)) * ∫ ω, supNorm ω ∂P)
      atTop (𝓝 (1 * ∫ ω, supNorm ω ∂P)) := by
    have hdiv : Tendsto (fun M : ℕ ↦ Real.pi / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hcos : Tendsto (fun M : ℕ ↦ Real.cos (Real.pi / ((M + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hdiv
    exact hcos.mul tendsto_const_nhds
  simpa only [one_mul] using le_of_tendsto htend
    (Eventually.of_forall fun M ↦ hM_bound (M + 1) (Nat.succ_pos M))

/-! ### 4. Theorem 2 (`main.tex:307-342`), counterexample, and non-vacuity witness -/

private theorem ae_convergent_of_shifted_maximal_bound
    {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {P : Measure Ω}
    {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜} {C : ℝ} (hC : 0 ≤ C)
    (hX_int : ∀ n, Integrable (X n) P)
    (hsum : Summable fun p : ℕ+ × ℕ+ ↦ ‖a p.1‖ * ‖a p.2‖ * ‖gramEntry P X p.1 p.2‖)
    (hmax : ∀ m N : ℕ, (hN : 1 ≤ N) →
      ∫ ω, ((Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun j ↦
          ‖partialSum a X (m + j) ω - partialSum a X m ω‖) ∂P ≤
        C * Real.sqrt (∑ n ∈ Finset.Icc (m + 1) (m + N), ∑ k ∈ Finset.Icc (m + 1) (m + N),
          ‖a n‖ * ‖a k‖ * ‖gramEntry P X n k‖)) :
    ∀ᵐ ω ∂P, ∃ s : 𝕜, Tendsto (fun N ↦ partialSum a X N ω) atTop (𝓝 s) := by
  let f : ℕ+ × ℕ+ → ℝ := fun p ↦ ‖a p.1‖ * ‖a p.2‖ * ‖gramEntry P X p.1 p.2‖
  have hf_nn : ∀ p, 0 ≤ f p := fun _ ↦ by positivity
  let tailSum : ℕ → ℝ := fun m ↦
    ∑' p : ℕ+ × ℕ+, {q : ℕ+ × ℕ+ | m < (q.1 : ℕ) ∧ m < (q.2 : ℕ)}.indicator f p
  have htail_le : ∀ m N : ℕ,
      ∑ n ∈ Finset.Icc (m + 1) (m + N), ∑ k ∈ Finset.Icc (m + 1) (m + N),
        ‖a n‖ * ‖a k‖ * ‖gramEntry P X n k‖ ≤ tailSum m := by
    intro m N
    let S : Set (ℕ+ × ℕ+) := {q | m < (q.1 : ℕ) ∧ m < (q.2 : ℕ)}
    have hsumm : Summable (S.indicator f) :=
      hsum.of_nonneg_of_le (fun p ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) p)
        (fun p ↦ Set.indicator_le_self' (fun _ _ ↦ hf_nn _) p)
    let toPNat : {x // x ∈ Finset.Icc (m + 1) (m + N)} → ℕ+ := fun x ↦
      ⟨x.1, by have := (Finset.mem_Icc.mp x.2).1; omega⟩
    let I_pnat : Finset ℕ+ := (Finset.Icc (m + 1) (m + N)).attach.image toPNat
    have hbi : ∀ g : ℕ → ℝ, ∑ n ∈ Finset.Icc (m + 1) (m + N), g n = ∑ p ∈ I_pnat, g (p : ℕ) := by
      intro g
      rw [Finset.sum_image (f := fun p : ℕ+ ↦ g (p : ℕ)) (g := toPNat)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg PNat.val h))]
      exact (Finset.sum_attach (Finset.Icc (m + 1) (m + N)) g).symm
    have hmem_gt : ∀ p ∈ I_pnat, m < (p : ℕ) := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact (Finset.mem_Icc.mp x.2).1
    have hsum_eq : ∑ n ∈ Finset.Icc (m + 1) (m + N), ∑ k ∈ Finset.Icc (m + 1) (m + N),
        ‖a n‖ * ‖a k‖ * ‖gramEntry P X n k‖ = ∑ p ∈ I_pnat ×ˢ I_pnat, S.indicator f p := by
      rw [Finset.sum_product, hbi]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hbi]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      simp [S, f, hmem_gt p hp, hmem_gt q hq]
    rw [hsum_eq]
    exact hsumm.sum_le_tsum (I_pnat ×ˢ I_pnat)
      (fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) p)
  have htail_tendsto : Tendsto tailSum atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence hsum
      (f := fun m p ↦ {q : ℕ+ × ℕ+ | m < (q.1 : ℕ) ∧ m < (q.2 : ℕ)}.indicator f p)
      (g := fun _ ↦ (0 : ℝ))
      (fun p ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (p.1 : ℕ)] with m hm
        have hnot : ¬ (m < (p.1 : ℕ) ∧ m < (p.2 : ℕ)) := fun h ↦ not_lt_of_ge hm h.1
        simp [hnot]))
      (Eventually.of_forall fun m p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hf_nn _) p)]
        exact Set.indicator_le_self' (fun _ _ ↦ hf_nn _) p)
    simpa [tailSum] using h
  let M : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
    ⨆ j : ℕ, ‖partialSum a X (m + j) ω - partialSum a X m ω‖ₑ
  have hps_int : ∀ K : ℕ, Integrable (fun ω ↦ partialSum a X K ω) P := fun K ↦ by
    simp_rw [partialSum_def]
    exact integrable_finsetSum _ fun n _ ↦ (hX_int n).const_mul _
  have hdiff_aem : ∀ m j : ℕ, AEMeasurable
      (fun ω ↦ ‖partialSum a X (m + j) ω - partialSum a X m ω‖) P := fun m j ↦
    ((hps_int (m + j)).sub (hps_int m)).norm.aemeasurable
  have hM_lint : ∀ m : ℕ, ∫⁻ ω, M m ω ∂P ≤ ENNReal.ofReal (C * Real.sqrt (tailSum m)) := by
    intro m
    let F_seq : ℕ → Ω → ℝ := fun N ω ↦
      (Finset.Icc 1 (N + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos N))
        fun j ↦ ‖partialSum a X (m + j) ω - partialSum a X m ω‖
    have hF_nn : ∀ N ω, 0 ≤ F_seq N ω := fun N ω ↦
      le_trans (norm_nonneg _)
        (Finset.le_sup' (f := fun j ↦ ‖partialSum a X (m + j) ω - partialSum a X m ω‖)
          (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos N⟩))
    have hF_int : ∀ N, Integrable (F_seq N) P := fun N ↦
      integrable_finset_sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos N)) fun j _ ↦
        ((hps_int (m + j)).sub (hps_int m)).norm
    have hM_eq : ∀ ω, M m ω = ⨆ N : ℕ, ENNReal.ofReal (F_seq N ω) := fun ω ↦ by
      refine le_antisymm (iSup_le fun j ↦ ?_) (iSup_le fun N ↦ ?_)
      · rcases j with _ | j
        · simp
        · refine le_trans ?_ (le_iSup (fun N ↦ ENNReal.ofReal (F_seq N ω)) j)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal
            (Finset.le_sup' (f := fun k ↦ ‖partialSum a X (m + k) ω - partialSum a X m ω‖)
              (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, le_rfl⟩))
      · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup'
          (Finset.nonempty_Icc.mpr (Nat.succ_pos N))
          (fun k ↦ ‖partialSum a X (m + k) ω - partialSum a X m ω‖)
        rw [show F_seq N ω = ‖partialSum a X (m + j) ω - partialSum a X m ω‖ from hj, ofReal_norm]
        exact le_iSup (fun k ↦ ‖partialSum a X (m + k) ω - partialSum a X m ω‖ₑ) j
    have hF_mono : Monotone (fun N ω ↦ ENNReal.ofReal (F_seq N ω)) := fun N₁ N₂ hN ω ↦
      ENNReal.ofReal_le_ofReal
        (Finset.sup'_mono _ (Finset.Icc_subset_Icc_right (Nat.succ_le_succ hN))
          (Finset.nonempty_Icc.mpr (Nat.succ_pos N₁)))
    simp_rw [hM_eq]
    rw [lintegral_iSup' (f := fun N ω ↦ ENNReal.ofReal (F_seq N ω))
      (fun N ↦ ENNReal.measurable_ofReal.comp_aemeasurable (hF_int N).aemeasurable)
      (Eventually.of_forall fun ω N₁ N₂ hN ↦ hF_mono hN ω)]
    refine iSup_le fun N ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_int N) (Eventually.of_forall (hF_nn N))]
    refine ENNReal.ofReal_le_ofReal (le_trans (hmax m (N + 1) (Nat.succ_pos N)) ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (htail_le m (N + 1))) hC
  let Bad : ℕ → Set Ω := fun k ↦ ⋂ m : ℕ, {ω | (((k : ℝ≥0∞) + 1)⁻¹) ≤ M m ω}
  have hBad_null : ∀ k : ℕ, P (Bad k) = 0 := fun k ↦ by
    let r : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹
    have hr_ne : r ≠ 0 := (ENNReal.inv_pos.mpr (by simp)).ne'
    have hr_top : r ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
    have hle : ∀ m : ℕ, P (Bad k) ≤ ENNReal.ofReal (C * Real.sqrt (tailSum m)) / r := fun m ↦ by
      have hM_aem : AEMeasurable (M m) P := AEMeasurable.iSup fun j ↦
        (ENNReal.measurable_ofReal.comp_aemeasurable (hdiff_aem m j)).congr
          (Eventually.of_forall fun ω ↦ ofReal_norm _)
      have h2 : P {ω | r ≤ M m ω} ≤ (∫⁻ ω, M m ω ∂P) / r := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hr_ne) (Or.inl hr_top), mul_comm]
        exact mul_meas_ge_le_lintegral₀ hM_aem r
      exact le_trans (le_trans (measure_mono (Set.iInter_subset _ m)) h2)
        (ENNReal.div_le_div_right (hM_lint m) r)
    have htend : Tendsto (fun m ↦ ENNReal.ofReal (C * Real.sqrt (tailSum m)) / r) atTop (𝓝 0) := by
      have hsq : Tendsto (fun m ↦ Real.sqrt (tailSum m)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp htail_tendsto
      have hof : Tendsto (fun m ↦ ENNReal.ofReal (C * Real.sqrt (tailSum m))) atTop (𝓝 0) := by
        simpa [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp
            (by simpa [mul_zero] using tendsto_const_nhds.mul hsq)
      simpa [ENNReal.zero_div] using ENNReal.Tendsto.div_const hof (Or.inr hr_ne)
    exact le_antisymm (ge_of_tendsto' htend hle) bot_le
  filter_upwards [compl_mem_ae_iff.mpr (measure_iUnion_null hBad_null)] with ω hω
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2k : 2 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk_pos]; have := (div_lt_iff₀ hε).mp hk; nlinarith
  have hnotBad : ω ∉ Bad k := fun h ↦ hω (Set.mem_iUnion.mpr ⟨k, h⟩)
  simp only [Bad, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_le] at hnotBad
  obtain ⟨m, hm⟩ := hnotBad
  refine ⟨m, fun p hp q hq ↦ ?_⟩
  have hbound : ∀ n ≥ m, ‖partialSum a X n ω - partialSum a X m ω‖ < 1 / ((k : ℝ) + 1) := by
    intro n hn
    have hlt : ‖partialSum a X n ω - partialSum a X m ω‖ₑ < ((k : ℝ≥0∞) + 1)⁻¹ :=
      lt_of_le_of_lt (by
        have : n = m + (n - m) := by omega
        rw [this]
        exact le_iSup (fun j ↦ ‖partialSum a X (m + j) ω - partialSum a X m ω‖ₑ) (n - m)) hm
    have heq : ((k : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hk_pos, ENNReal.ofReal_add (Nat.cast_nonneg k)
        zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [← ofReal_norm, heq] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
  calc dist (partialSum a X p ω) (partialSum a X q ω)
      = ‖(partialSum a X p ω - partialSum a X m ω) -
          (partialSum a X q ω - partialSum a X m ω)‖ := by rw [dist_eq_norm]; ring_nf
    _ ≤ ‖partialSum a X p ω - partialSum a X m ω‖ +
          ‖partialSum a X q ω - partialSum a X m ω‖ := norm_sub_le _ _
    _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_lt_add (hbound p hp) (hbound q hq)
    _ = 2 / ((k : ℝ) + 1) := by ring
    _ < ε := h2k

private theorem sum_Icc_add_left {α : Type*} [AddCommMonoid α] (m N : ℕ) (g : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 N, g (m + k) = ∑ n ∈ Finset.Icc (m + 1) (m + N), g n := by
  refine Finset.sum_nbij (fun k ↦ m + k)
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun k₁ _ k₂ _ h ↦ by dsimp only at h; omega)
    (fun n hn ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hn
      exact ⟨n - m, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private theorem sum_Icc_add_left_sq {α : Type*} [AddCommMonoid α] (m N : ℕ) (g : ℕ → ℕ → α) :
    ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, g (m + n) (m + k) =
      ∑ n ∈ Finset.Icc (m + 1) (m + N), ∑ k ∈ Finset.Icc (m + 1) (m + N), g n k := by
  calc ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, g (m + n) (m + k)
      = ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc (m + 1) (m + N), g (m + n) k :=
        Finset.sum_congr rfl fun n _ ↦ sum_Icc_add_left m N (g (m + n))
    _ = ∑ n ∈ Finset.Icc (m + 1) (m + N), ∑ k ∈ Finset.Icc (m + 1) (m + N), g n k :=
        sum_Icc_add_left m N fun n ↦ ∑ k ∈ Finset.Icc (m + 1) (m + N), g n k

private theorem partialSum_shift {Ω 𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜)
    (m j : ℕ) (ω : Ω) :
    partialSum (fun k ↦ a (m + k)) (fun k ω ↦ X (m + k) ω) j ω =
      partialSum a X (m + j) ω - partialSum a X m ω := by
  rw [partialSum_sub_partialSum a X (Nat.le_add_right m j), partialSum_def]
  exact sum_Icc_add_left m j fun k ↦ a k * X k ω

/-- **Theorem 2 (real case)** (`main.tex:307-312`, Eq. (4), label: `Kaziba_enyanya`): if
`(X_n)` is a centered real Gaussian process and `∑_{n,m=1}^∞ |a_n| |a_m| |𝔼[X_n X_m]| < ∞`, then
`∑_{n=1}^∞ a_n X_n` converges almost surely. -/
theorem theorem2_gaussian_ae_convergent_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hmean : ∀ n : ℕ+, ∫ ω, X n ω ∂P = 0)
    (hsum : Summable fun p : ℕ+ × ℕ+ ↦ |a p.1| * |a p.2| * |gramEntry P X p.1 p.2|) :
    ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun N ↦ partialSum a X N ω) atTop (𝓝 s) := by
  refine ae_convergent_of_shifted_maximal_bound (C := 2) (by norm_num)
    (fun n ↦ (hX.hasGaussianLaw_eval n).integrable)
    (by simpa [Real.norm_eq_abs] using hsum) fun m N hN ↦ ?_
  let a' : ℕ → ℝ := fun k ↦ a (m + k)
  let X' : ℕ → Ω → ℝ := fun k ω ↦ X (m + k) ω
  have hX' : IsGaussianProcess X' P := hX.comp_right (fun k ↦ m + k)
  have hmean' : ∀ n : ℕ+, ∫ ω, X' n ω ∂P = 0 := fun n ↦ hmean ⟨m + n.1, by have := n.2; omega⟩
  have hsum_shift : ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
      |a' n| * |a' k| * |gramEntry P X' n k| =
      ∑ n ∈ Finset.Icc (m + 1) (m + N), ∑ k ∈ Finset.Icc (m + 1) (m + N),
        |a n| * |a k| * |gramEntry P X n k| := by
    simp_rw [show ∀ n k, gramEntry P X' n k = gramEntry P X (m + n) (m + k) from
      fun _ _ ↦ by simp only [gramEntry_def, X']]
    exact sum_Icc_add_left_sq m N fun n k ↦ |a n| * |a k| * |gramEntry P X n k|
  have hbound := gaussian_maximal_abs_le_real (a := a') hX' hmean' hN
  simpa only [a', X', partialSum_shift, hsum_shift, Real.norm_eq_abs] using hbound

/-- **Theorem 2 (complex case)** (`main.tex:307-312`, Eq. (4), label: `Kaziba_enyanya`): if `(X_n)`
is a centered complex Gaussian process and `∑_{n,m=1}^∞ ‖a_n‖ ‖a_m‖ ‖𝔼[X_n \overline{X_m}]‖ < ∞`,
then `∑_{n=1}^∞ a_n X_n` converges almost surely. -/
theorem theorem2_gaussian_ae_convergent_complex
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → ℂ} {X : ℕ → Ω → ℂ} (hX : IsGaussianProcess X P)
    (hmean : ∀ n : ℕ+, ∫ ω, X n ω ∂P = 0)
    (hsum : Summable fun p : ℕ+ × ℕ+ ↦ ‖a p.1‖ * ‖a p.2‖ * ‖gramEntry P X p.1 p.2‖) :
    ∀ᵐ ω ∂P, ∃ s : ℂ, Tendsto (fun N ↦ partialSum a X N ω) atTop (𝓝 s) := by
  refine ae_convergent_of_shifted_maximal_bound (C := 2) (by norm_num)
    (fun n ↦ (hX.hasGaussianLaw_eval n).integrable) hsum fun m N hN ↦ ?_
  let a' : ℕ → ℂ := fun k ↦ a (m + k)
  let X' : ℕ → Ω → ℂ := fun k ω ↦ X (m + k) ω
  have hX' : IsGaussianProcess X' P := hX.comp_right (fun k ↦ m + k)
  have hmean' : ∀ n : ℕ+, ∫ ω, X' n ω ∂P = 0 := fun n ↦ hmean ⟨m + n.1, by have := n.2; omega⟩
  have hsum_shift : ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
      ‖a' n‖ * ‖a' k‖ * ‖gramEntry P X' n k‖ =
      ∑ n ∈ Finset.Icc (m + 1) (m + N), ∑ k ∈ Finset.Icc (m + 1) (m + N),
        ‖a n‖ * ‖a k‖ * ‖gramEntry P X n k‖ := by
    simp_rw [show ∀ n k, gramEntry P X' n k = gramEntry P X (m + n) (m + k) from
      fun _ _ ↦ by simp only [gramEntry_def, X']]
    exact sum_Icc_add_left_sq m N fun n k ↦ ‖a n‖ * ‖a k‖ * ‖gramEntry P X n k‖
  have hbound := gaussian_maximal_norm_le_complex (a := a') hX' hmean' hN
  simpa only [a', X', partialSum_shift, hsum_shift] using hbound

private theorem isCovarianceKernel_kronecker :
    IsCovarianceKernel (fun n m : ℕ ↦ if n = m then (1 : ℝ) else 0) := by
  rw [isCovarianceKernel_iff]
  intro I
  have heq : Matrix.of (fun i j : I ↦ if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) =
      (1 : Matrix I I ℝ) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply]
    by_cases h : (i : ℕ) = (j : ℕ)
    · have hij : i = j := Subtype.ext h; simp [hij]
    · have hij : i ≠ j := fun h' ↦ h (congrArg Subtype.val h'); simp [h, hij]
  rw [heq]
  exact Matrix.PosSemidef.one

/-- Counterexample to the literal wording of `main.tex:311` (which omits `a_n` and writes
`∑_{n=1}^∞ X_n` instead of `∑_{n=1}^∞ a_n X_n`): for i.i.d. standard Gaussian variables `X_n` and
`a_n = 0`, all hypotheses hold while `∑_{n=1}^∞ X_n` fails to converge almost surely. -/
theorem counterexample_theorem2_missing_coeff :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (a : ℕ → ℝ),
      IsGaussianProcess X P ∧
      (∀ n : ℕ, P.map (X n) = gaussianReal 0 1) ∧
      (∀ n : ℕ+, ∫ ω, X n ω ∂P = 0) ∧
      (Summable fun p : ℕ+ × ℕ+ ↦ |a p.1| * |a p.2| * |gramEntry P X p.1 p.2|) ∧
      ¬ (∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, X n ω) atTop (𝓝 s)) := by
  let K : ℕ → ℕ → ℝ := fun n m ↦ if n = m then 1 else 0
  let P : Measure (ℕ → ℝ) := gaussianProcessLaw 0 K isCovarianceKernel_kronecker
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  let a : ℕ → ℝ := fun _ ↦ 0
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, a,
    isGaussianProcess_eval_gaussianProcessLaw 0 K isCovarianceKernel_kronecker,
    fun n ↦ by simp [P, X, K, map_eval_gaussianProcessLaw],
    fun n ↦ by simp [P, X, integral_eval_gaussianProcessLaw], by simp [a], fun hconv ↦ ?_⟩
  have hX_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ min |X (n + 1) ω| 1) atTop (𝓝 0) := by
    filter_upwards [hconv] with ω ⟨s, hs⟩
    have hterm : Tendsto (fun n ↦ X (n + 1) ω) atTop (𝓝 0) := by
      have hsub := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
      simp only [sub_self] at hsub
      refine hsub.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      have h1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), add_sub_cancel_right]
    have habs : Tendsto (fun n ↦ |X (n + 1) ω|) atTop (𝓝 0) := by
      simpa [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hterm
    simpa [min_eq_left zero_le_one] using habs.min (tendsto_const_nhds (x := (1 : ℝ)))
  have hint_zero : Tendsto (fun n ↦ ∫ ω, min |X (n + 1) ω| 1 ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ : ℕ → ℝ ↦ (1 : ℝ))
      (fun n ↦ ((continuous_abs.min continuous_const).measurable.comp
        (measurable_pi_apply (n + 1))).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
        exact min_le_right _ _)
      hX_zero
  have hconst : ∀ n : ℕ, ∫ ω, min |X (n + 1) ω| 1 ∂P =
      ∫ x : ℝ, min |x| 1 ∂(gaussianReal 0 1) := fun n ↦ by
    have hlaw : P.map (fun ω : ℕ → ℝ ↦ ω (n + 1)) = gaussianReal 0 1 := by
      simp [P, K, map_eval_gaussianProcessLaw]
    change ∫ ω, min |ω (n + 1)| 1 ∂P = _
    rw [← hlaw, integral_map
      (show Measurable (fun ω : ℕ → ℝ ↦ ω (n + 1)) from measurable_pi_apply (n + 1)).aemeasurable
      (continuous_abs.min continuous_const).aestronglyMeasurable]
  have hpos : 0 < ∫ x : ℝ, min |x| 1 ∂(gaussianReal 0 1) := by
    have hint : Integrable (fun x : ℝ ↦ min |x| 1) (gaussianReal 0 1) :=
      Integrable.of_bound (continuous_abs.min continuous_const).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
          exact min_le_right _ _)
    have hge : (gaussianReal 0 1).real (Set.Ioo 1 2) ≤
        ∫ x : ℝ, min |x| 1 ∂(gaussianReal 0 1) :=
      calc (gaussianReal 0 1).real (Set.Ioo 1 2)
          = ∫ _ in Set.Ioo (1 : ℝ) 2, (1 : ℝ) ∂(gaussianReal 0 1) := by simp
        _ ≤ ∫ x in Set.Ioo (1 : ℝ) 2, min |x| 1 ∂(gaussianReal 0 1) :=
              setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
                measurableSet_Ioo fun x hx ↦
                  le_min (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1.le) le_rfl
        _ ≤ ∫ x : ℝ, min |x| 1 ∂(gaussianReal 0 1) :=
              setIntegral_le_integral hint (Eventually.of_forall fun _ ↦
                le_min (abs_nonneg _) zero_le_one)
    have hmeas_pos : 0 < (gaussianReal 0 1).real (Set.Ioo 1 2) := by
      rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioo 1 2),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
          (gaussianPDFReal_pos 0 1 x one_ne_zero).le)]
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun x ↦ (gaussianPDFReal_pos 0 1 x one_ne_zero).le)
        (integrable_gaussianPDFReal 0 1).integrableOn).mpr ?_
      have hsupp : Function.support (gaussianPDFReal 0 1) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun x ↦ (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
      rw [hsupp, Set.univ_inter, Real.volume_Ioo]; norm_num
    exact lt_of_lt_of_le hmeas_pos hge
  simp_rw [hconst] at hint_zero
  linarith [tendsto_nhds_unique tendsto_const_nhds hint_zero]

/-- Non-vacuity witness showing that the hypotheses of Theorem 2
(`theorem2_gaussian_ae_convergent_real`) are jointly satisfied by an i.i.d. standard Gaussian
process with non-zero coefficients `a_n`. -/
theorem theorem2_nonvacuous_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (a : ℕ → ℝ),
      IsGaussianProcess X P ∧
      (∀ n : ℕ+, ∫ ω, X n ω ∂P = 0) ∧
      (∀ n : ℕ+, ∫ ω, (X n ω) ^ 2 ∂P = 1) ∧
      a 1 ≠ 0 ∧
      Summable fun p : ℕ+ × ℕ+ ↦ |a p.1| * |a p.2| * |gramEntry P X p.1 p.2| := by
  let K : ℕ → ℕ → ℝ := fun n m ↦ if n = m then 1 else 0
  let P : Measure (ℕ → ℝ) := gaussianProcessLaw 0 K isCovarianceKernel_kronecker
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  let a : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hgp : IsGaussianProcess X P :=
    isGaussianProcess_eval_gaussianProcessLaw 0 K isCovarianceKernel_kronecker
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, a, hgp,
    fun n ↦ by simp [P, X, integral_eval_gaussianProcessLaw], ?_, by norm_num [a], ?_⟩
  · intro n
    have hv := variance_eval_gaussianProcessLaw 0 K isCovarianceKernel_kronecker n
    have hm := integral_eval_gaussianProcessLaw 0 K isCovarianceKernel_kronecker n
    rw [variance_eq_sub (hgp.hasGaussianLaw_eval n).memLp_two, hm] at hv
    simpa [P, X, K, Pi.pow_apply] using hv
  · have hgram : ∀ n m : ℕ, |gramEntry P X n m| ≤ 1 := fun n m ↦ by
      have hcov := covariance_eval_gaussianProcessLaw 0 K isCovarianceKernel_kronecker n m
      have hmn := integral_eval_gaussianProcessLaw 0 K isCovarianceKernel_kronecker n
      have hmm := integral_eval_gaussianProcessLaw 0 K isCovarianceKernel_kronecker m
      rw [covariance_eq_sub (hgp.hasGaussianLaw_eval n).memLp_two
        (hgp.hasGaussianLaw_eval m).memLp_two, hmn, hmm, Pi.zero_apply, Pi.zero_apply,
        zero_mul, sub_zero] at hcov
      rw [show gramEntry P X n m = K n m by simpa [gramEntry_def, P, X] using hcov]
      dsimp [K]; split_ifs <;> norm_num
    have hgeom : Summable (fun n : ℕ+ ↦ (1 / 2 : ℝ) ^ (n : ℕ)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective PNat.coe_injective
    refine (hgeom.mul_of_nonneg hgeom (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
    calc |a p.1| * |a p.2| * |gramEntry P X p.1 p.2|
        ≤ |a p.1| * |a p.2| * 1 := mul_le_mul_of_nonneg_left (hgram p.1 p.2) (by positivity)
      _ = (1 / 2 : ℝ) ^ (p.1 : ℕ) * (1 / 2 : ℝ) ^ (p.2 : ℕ) := by
          simp only [a, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _), mul_one]

end Papers.arxiv_2103_09594
