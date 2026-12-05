/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.DeficiencyExtensions
public import PaperLib.Analysis.UnboundedOperator.SemiboundedSpectrum
public import Papers.arxiv_2104_09911.HalfLineNeumannResolvent

import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tricrystal Laplacian Extension Theory, Deficiency `(1, 1)`, and Complete Classification

Formalization of Appendix Theorem `\ref{d5}`, Proposition `\ref{semibounded}`,
Proposition `\ref{11}`, the Krein rank-1 δ'-resolvent, closedness and deficiency indices `(1, 1)`
of the minimal tricrystal Laplacian `T`, and Erratum #1 (the omitted uncoupled Neumann extension
`T_∞` and sharp complete classification of all self-adjoint extensions) from Angulo Pava & Plaza
(`arXiv:2104.09911`):

1. **Appendix**: `vonNeumann_decomp_theorem` (`\ref{d5}`), `semibounded_morse_index_le`
   (`\ref{semibounded}`), and `selfAdjointExtensions_param_one_one` (`\ref{11}`).
2. **Krein δ'-Resolvent & Closedness**: `tricrystalExtResolventCLM`,
   `isResolventAt_tricrystalLaplacianExt`, `isSelfAdjoint_tricrystalLaplacianExt`, and
   `isClosed_tricrystalLaplacian`.
3. **Deficiency `(1, 1)`**: `tricrystalPhiPlus`, `tricrystalPhiMinus`,
   `deficiencyIndexPlus_tricrystalLaplacian_eq_one`, and
   `deficiencyIndexMinus_tricrystalLaplacian_eq_one`.
4. **Erratum #1**: `tricrystalLaplacianNeumann_isSelfAdjoint_extension_and_ne_all_ext`,
   `tricrystalLaplacian_selfAdjoint_extensions_classification`, and
   `tricrystalLaplacian_real_selfAdjoint_extensions_classification`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Interval LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p Wkp)
open TauCeti.W1p (halfLineOpens halfLineEval)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2DerivL halfLineH2DerivToH1L halfLineH2SecondDeriv
  halfLineH2SecondDerivL halfLineH2ToH1L halfLineH2Val halfLineH2ValueL ofHalfLineH2ContDiff)

/-! ### 1. Appendix Extension Theory (Thm `\ref{d5}`, Prop `\ref{semibounded}`, Prop `\ref{11}`) -/

/-- **Theorem `\ref{d5}` (von Neumann decomposition theorem)**: for a densely defined, closed,
symmetric operator `A` on a complex Hilbert space `H`, every `u ∈ D(A†)` decomposes uniquely as
`u = x + y + z` with `x ∈ D(A)`, `y ∈ K_-(A)`, `z ∈ K_+(A)`, and `A† u = A x + (-i) y + i z`. -/
theorem vonNeumann_decomp_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hcl : A.IsClosed) :
    A†.domain = A.domain ⊔ A.deficiencyMinus ⊔ A.deficiencyPlus ∧
      ∀ u : A†.domain,
        (∃! p : A.domain × A.deficiencyMinus × A.deficiencyPlus,
          (u : H) = (p.1 : H) + (p.2.1 : H) + (p.2.2 : H)) ∧
        ∀ (x : A.domain) (y : A.deficiencyMinus) (z : A.deficiencyPlus),
          (u : H) = (x : H) + (y : H) + (z : H) →
            A† u = A x + (-Complex.I) • (y : H) + Complex.I • (z : H) := by
  refine ⟨by rw [A.adjoint_domain_eq_sup_deficiency hd hsym hcl, sup_right_comm],
    fun u ↦ ⟨?_, fun x y z hxyz ↦ ?_⟩⟩
  · obtain ⟨p, hp, huniq⟩ := A.existsUnique_decomp_adjoint_domain hd hsym hcl u
    refine ⟨(p.1, p.2.2, p.2.1), by rw [hp]; abel, ?_⟩
    rintro ⟨x, y, z⟩ hxyz
    have heq := huniq (x, z, y) (by rw [hxyz]; abel)
    rcases p with ⟨p1, p2, p3⟩
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨heq.1, heq.2.2, heq.2.1⟩
  · rw [A.adjoint_apply_of_decomp hd hsym u x z y (by rw [hxyz]; abel), neg_smul]; abel

/-- **Appendix Remark after Theorem `\ref{d5}`**: the von Neumann direct sum
`D(A) ⊕ K_-(A) ⊕ K_+(A)` (`\eqref{d6}`) is not necessarily orthogonal; whenever `A` is densely
defined and a deficiency subspace is nontrivial, that deficiency subspace cannot be orthogonal to
`D(A)`. -/
theorem vonNeumann_decomp_not_orthogonal_of_dense {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hd : Dense (A.domain : Set H)) :
    (A.deficiencyPlus ≠ ⊥ →
      ¬ ∀ (x : A.domain) (φ : A.deficiencyPlus), ⟪(x : H), (φ : H)⟫_ℂ = 0) ∧
    (A.deficiencyMinus ≠ ⊥ →
      ¬ ∀ (x : A.domain) (ψ : A.deficiencyMinus), ⟪(x : H), (ψ : H)⟫_ℂ = 0) := by
  have helper : ∀ (S : Submodule ℂ H), S ≠ ⊥ →
      ¬ ∀ (x : A.domain) (ξ : S), ⟪(x : H), (ξ : H)⟫_ℂ = 0 := by
    intro S hS h_orth
    obtain ⟨ξ, hξ_mem, hξ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    have hcont : Continuous fun z : H ↦ ⟪z, ξ⟫_ℂ := continuous_id.inner continuous_const
    have hcl : IsClosed {z : H | ⟪z, ξ⟫_ℂ = 0} := isClosed_singleton.preimage hcont
    have hsub : (A.domain : Set H) ⊆ {z : H | ⟪z, ξ⟫_ℂ = 0} := fun x hx ↦
      h_orth ⟨x, hx⟩ ⟨ξ, hξ_mem⟩
    have h0 : ⟪ξ, ξ⟫_ℂ = 0 := (hcl.closure_subset_iff.mpr hsub) (hd.closure_eq ▸ mem_univ ξ)
    exact hξ_ne ((inner_self_eq_zero (𝕜 := ℂ)).mp h0)
  exact ⟨helper A.deficiencyPlus, helper A.deficiencyMinus⟩

/-- **Proposition `\ref{semibounded}`**: for a densely defined, lower-semibounded symmetric
operator `A` (`A ≥ m I`) with finite deficiency index `n_+(A) ≤ k`, any self-adjoint extension `B`
of `A` has purely discrete spectrum in `(-∞, m)` consisting of at most `k` eigenvalues counting
multiplicities, and negative spectral subspace `ran(E_B((-∞, m)))` of dimension at most `k`. -/
theorem semibounded_morse_index_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →ₗ.[ℂ] H} {m : ℝ} {k : ℕ}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hbound : A.HasLowerBound m)
    (hdef : A.deficiencyIndexPlus ≤ (k : Cardinal))
    (hle : A ≤ B) (hB : IsSelfAdjoint B) :
    B.realNonDiscreteSpectrum ∩ Iio m = ∅ ∧
      (FiniteDimensional ℂ ((B.realSpectralPVM hB).proj (Iio m) measurableSet_Iio).range ∧
        Module.finrank ℂ ((B.realSpectralPVM hB).proj (Iio m) measurableSet_Iio).range ≤ k) ∧
      ((∀ r < m, FiniteDimensional ℂ (LinearMap.ker (B.smulSub (r : ℂ)))) ∧
        ∑ r ∈ (LinearPMap.finite_spectrum_inter_Iio_of_hasLowerBound hd hsym hbound hdef
          hle hB).1.toFinset,
          Module.finrank ℂ (LinearMap.ker (B.smulSub (r : ℂ))) ≤ k) :=
  ⟨LinearPMap.realNonDiscreteSpectrum_inter_Iio_eq_empty_of_hasLowerBound hd hsym hbound hdef
      hle hB,
   LinearPMap.finrank_range_proj_Iio_le_of_hasLowerBound hd hsym hbound hdef hle hB,
   LinearPMap.sum_finrank_ker_smulSub_le_of_hasLowerBound hd hsym hbound hdef hle hB⟩

/-- **Proposition `\ref{11}`**: for a densely defined, closed, symmetric operator `A` with
deficiency indices `n_±(A) = 1` and equal-norm deficiency generators `phiP ∈ K_+(A)`,
`phiM ∈ K_-(A)`, the `U(1)` family `A_θ = A.deficiencyExtension phiP phiM (exp (θ i))`
(`θ ∈ [0, 2π)`) parametrizes all self-adjoint extensions of `A` bijectively. -/
theorem selfAdjointExtensions_param_one_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hcl : A.IsClosed)
    (h1p : A.deficiencyIndexPlus = 1) (h1m : A.deficiencyIndexMinus = 1)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus)
    (hphi_ne : phiP ≠ 0) (hnorm : ‖phiP‖ = ‖phiM‖) :
    (∀ θ : ℝ, A ≤ A.deficiencyExtension phiP phiM (Complex.exp ((θ : ℂ) * Complex.I)) ∧
      IsSelfAdjoint (A.deficiencyExtension phiP phiM (Complex.exp ((θ : ℂ) * Complex.I)))) ∧
    (∀ B : H →ₗ.[ℂ] H, A ≤ B → IsSelfAdjoint B →
      ∃! θ : ℝ, θ ∈ Ico 0 (2 * Real.pi) ∧
        B = A.deficiencyExtension phiP phiM (Complex.exp ((θ : ℂ) * Complex.I))) :=
  ⟨fun θ ↦ ⟨A.le_deficiencyExtension hd hsym hP hM _,
    A.isSelfAdjoint_deficiencyExtension hd hsym hcl h1p h1m hP hM hphi_ne hnorm
      (Complex.norm_exp_ofReal_mul_I θ)⟩,
   fun _ hle hB ↦
    A.existsUnique_theta_deficiencyExtension_eq_of_isSelfAdjoint hd hsym hcl h1p h1m
      hP hM hphi_ne hnorm hle hB⟩

/-! ### 2. Complexification Resolvent Bridge, Krein δ'-Resolvent, and Closedness of `T` -/

theorem ofReal_mem_complexifyL2_domain {A : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    {v : TricrystalL2} (hv : v ∈ A.domain) :
    WithLp.toLp 2 (Complexification.ofReal v) ∈ A.complexifyL2.domain := by
  rw [LinearPMap.mem_complexifyL2_domain]
  simp only [Complexification.ofReal_re, Complexification.ofReal_im]
  exact ⟨hv, A.domain.zero_mem⟩

theorem isResolventAt_complexifyL2_ofReal {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {A : X →ₗ.[ℝ] X} {μ : ℝ} {R : X →L[ℝ] X}
    (hR : LinearPMap.IsResolventAt A μ R) :
    LinearPMap.IsResolventAt A.complexifyL2 (μ : ℂ) R.complexifyL2 := by
  rw [LinearPMap.isResolventAt_iff_forall_mem_graph] at hR ⊢
  refine ⟨fun y ↦ (A.mem_graph_complexifyL2_iff _ _).mpr
      ⟨by simpa using hR.1 y.ofLp.re, by simpa using hR.1 y.ofLp.im⟩, fun ⟨p, q⟩ hp ↦ ?_⟩
  rw [A.mem_graph_complexifyL2_iff] at hp
  apply WithLp.ofLp_injective 2; apply Complexification.ext
  · rw [ofLp_complexifyL2_apply, complexify_apply_re]; simpa using hR.2 (p.ofLp.re, q.ofLp.re) hp.1
  · rw [ofLp_complexifyL2_apply, complexify_apply_im]; simpa using hR.2 (p.ofLp.im, q.ofLp.im) hp.2

theorem subInv_complexifyL2_ofReal {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {A : X →ₗ.[ℝ] X} {μ : ℝ} {R : X →L[ℝ] X}
    (hR : LinearPMap.IsResolventAt A μ (-R)) :
    A.complexifyL2.subInv (μ : ℂ) = R.complexifyL2 := by
  have hC := isResolventAt_complexifyL2_ofReal hR
  have hneg : (-R).complexifyL2 = -R.complexifyL2 := by
    ext1 z; apply WithLp.ofLp_injective 2; ext <;> simp
  rw [hneg] at hC
  rw [LinearPMap.subInv_eq_neg_resolvent hC.mem_resolventSet,
    LinearPMap.resolvent_eq_of_isResolventAt hC, neg_neg]

private theorem ae_halfLineOpens_iff' {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (halfLineOpens : Set ℝ), P x) ↔
      (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P x) := by
  rw [TauCeti.W1p.coe_halfLineOpens]

private lemma halfLineH2SecondDeriv_smul_ae' (a : ℝ) (u : HalfLineH2) :
    halfLineH2SecondDeriv (a • u) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ a * halfLineH2SecondDeriv u x := by
  have h : (halfLineH2SecondDerivL (a • u) : HalfLineL2) = a • halfLineH2SecondDerivL u :=
    map_smul _ _ _
  filter_upwards [ae_halfLineOpens_iff'.mp (Lp.ext_iff.mp h),
    ae_halfLineOpens_iff'.mp (Lp.coeFn_smul a (halfLineH2SecondDerivL u))] with x hx hs
  exact hx.trans (by rw [hs]; rfl)

/-- Lift a `C²` function `f` on `ℝ` with `f, f', f'' ∈ L²(0, ∞)` to `H²(0, ∞)`. -/
def mkHalfLineH2 {f f' f'' : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (hf'' : Continuous f'') (h1 : MemLp f 2 (volume.restrict (Ioi 0)))
    (h2 : MemLp f' 2 (volume.restrict (Ioi 0))) (h3 : MemLp f'' 2 (volume.restrict (Ioi 0)))
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x) : HalfLineH2 :=
  ofHalfLineH2ContDiff hf.continuousOn hf'.continuousOn h1 h2 h3
    (fun a b _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hd1 x) (hf'.intervalIntegrable a b)).symm)
    (fun a b _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hd2 x) (hf''.intervalIntegrable a b)).symm)

lemma halfLineH2Val_mkHalfLineH2 {f f' f'' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (hf'' : Continuous f'') (h1 : MemLp f 2 (volume.restrict (Ioi 0)))
    (h2 : MemLp f' 2 (volume.restrict (Ioi 0))) (h3 : MemLp f'' 2 (volume.restrict (Ioi 0)))
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x) {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Val (mkHalfLineH2 hf hf' hf'' h1 h2 h3 hd1 hd2) x = f x :=
  TauCeti.Wkp.halfLineH2Val_ofHalfLineH2ContDiff _ _ _ _ _ _ _ hx

lemma halfLineH2Deriv_mkHalfLineH2 {f f' f'' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (hf'' : Continuous f'') (h1 : MemLp f 2 (volume.restrict (Ioi 0)))
    (h2 : MemLp f' 2 (volume.restrict (Ioi 0))) (h3 : MemLp f'' 2 (volume.restrict (Ioi 0)))
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x) {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Deriv (mkHalfLineH2 hf hf' hf'' h1 h2 h3 hd1 hd2) x = f' x :=
  TauCeti.Wkp.halfLineH2Deriv_ofHalfLineH2ContDiff _ _ _ _ _ _ _ hx

lemma halfLineH2SecondDeriv_mkHalfLineH2_ae {f f' f'' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (hf'' : Continuous f'') (h1 : MemLp f 2 (volume.restrict (Ioi 0)))
    (h2 : MemLp f' 2 (volume.restrict (Ioi 0))) (h3 : MemLp f'' 2 (volume.restrict (Ioi 0)))
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x) :
    halfLineH2SecondDeriv (mkHalfLineH2 hf hf' hf'' h1 h2 h3 hd1 hd2)
      =ᵐ[volume.restrict (Ioi 0)] f'' :=
  TauCeti.Wkp.halfLineH2SecondDeriv_ofHalfLineH2ContDiff_ae _ _ _ _ _ _ _

private lemma memLp_exp_neg_mul_h2 {k : ℝ} (hk : 0 < k) :
    MemLp (fun t : ℝ ↦ Real.exp (-k * t)) 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have heq : (fun t : ℝ ↦ (Real.exp (-k * t)) ^ 2) = fun t : ℝ ↦ Real.exp (-2 * k * t) := by
    ext t; rw [sq, ← Real.exp_add]; ring_nf
  rw [heq]; exact integrableOn_exp_mul_Ioi (by linarith) 0

/-- Scaled decaying exponential `x ↦ exp (-k x)` in `H²(0, ∞)` for `k > 0`. -/
def halfLineScaledExpH2 (k : ℝ) (hk : 0 < k) : HalfLineH2 :=
  mkHalfLineH2 (f := fun x ↦ Real.exp (-k * x)) (f' := fun x ↦ -k * Real.exp (-k * x))
    (f'' := fun x ↦ k ^ 2 * Real.exp (-k * x)) (by fun_prop) (by fun_prop) (by fun_prop)
    (memLp_exp_neg_mul_h2 hk) ((memLp_exp_neg_mul_h2 hk).const_mul (-k))
    ((memLp_exp_neg_mul_h2 hk).const_mul (k ^ 2))
    (fun x ↦ by convert ((hasDerivAt_id' x).const_mul (-k)).exp using 1; ring)
    (fun x ↦ by convert (((hasDerivAt_id' x).const_mul (-k)).exp).const_mul (-k) using 1; ring)

/-- Homogeneous exponential profile `ψ_α(j)(x) = sgn(c_j) exp (-α x / |c_j|)` in `H²(Y)`
solving `-c_j² ψ_j'' = -α² ψ_j` with `c_j ψ_j(0) = |c_j|` and `c_j ψ_j'(0) = -α`. -/
def tricrystalExtHomogH2 (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (α : ℝ) (hα : 0 < α) :
    TricrystalH2 :=
  WithLp.toLp 2 fun j ↦
    (|c j| / c j) • halfLineScaledExpH2 (α / |c j|) (div_pos hα (abs_pos.mpr (hc j)))

lemma tricrystalExtHomogH2_val_zero (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) (j : Fin 3) :
    c j * halfLineH2Val (tricrystalExtHomogH2 c hc α hα j) 0 = |c j| := by
  change c j * halfLineH2Val ((|c j| / c j) • halfLineScaledExpH2 _ _) 0 = |c j|
  rw [TauCeti.Wkp.halfLineH2Val_smul, halfLineScaledExpH2,
    halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ le_rfl]
  simp only [mul_zero, Real.exp_zero, mul_one]; exact mul_div_cancel₀ _ (hc j)

lemma tricrystalExtHomogH2_deriv_zero (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) (j : Fin 3) :
    c j * halfLineH2Deriv (tricrystalExtHomogH2 c hc α hα j) 0 = -α := by
  change c j * halfLineH2Deriv ((|c j| / c j) • halfLineScaledExpH2 _ _) 0 = -α
  rw [TauCeti.Wkp.halfLineH2Deriv_smul, halfLineScaledExpH2,
    halfLineH2Deriv_mkHalfLineH2 _ _ _ _ _ _ _ _ le_rfl]
  have hc0 := hc j; have ha0 := abs_ne_zero.mpr hc0
  simp only [mul_zero, Real.exp_zero, mul_one]; field_simp [hc0, ha0]

private lemma tricrystalSecondDeriv_eq_of_ae (c : Fin 3 → ℝ) (u v : TricrystalH2) (s : ℝ)
    (hae : ∀ j : Fin 3, (fun x ↦ -(c j ^ 2) * halfLineH2SecondDeriv (u j) x)
      =ᵐ[volume.restrict (Ioi 0)] fun x ↦ s * halfLineH2Val (v j) x) :
    tricrystalSecondDerivCLM c u = s • tricrystalH2ToL2CLM v := by
  ext j : 1
  rw [tricrystalSecondDerivCLM_apply, PiLp.smul_apply, tricrystalH2ToL2CLM_apply]
  apply Lp.ext
  have hv := TauCeti.Wkp.halfLineH2ValueL_apply (v j) ▸
    W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (v j))
  filter_upwards [Lp.coeFn_smul (-(c j ^ 2)) (halfLineH2SecondDerivL (u j)),
    Lp.coeFn_smul s (halfLineH2ValueL (v j)), ae_halfLineOpens_iff'.mpr (hae j),
    ae_halfLineOpens_iff'.mpr hv] with x hs1 hs2 hode hval
  rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  change -(c j ^ 2) * halfLineH2SecondDeriv (u j) x = s * (halfLineH2ValueL (v j) : ℝ → ℝ) x
  rw [hode, hval, ← TauCeti.Wkp.halfLineH2Val_def]

lemma tricrystalExtHomogH2_ode (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) :
    tricrystalSecondDerivCLM c (tricrystalExtHomogH2 c hc α hα) =
      -(α ^ 2) • tricrystalH2ToL2CLM (tricrystalExtHomogH2 c hc α hα) := by
  refine tricrystalSecondDeriv_eq_of_ae c _ _ (-(α ^ 2)) fun j ↦ ?_
  let k := α / |c j|
  have hk : 0 < k := div_pos hα (abs_pos.mpr (hc j))
  have hc0 := hc j
  filter_upwards [halfLineH2SecondDeriv_smul_ae' (|c j| / c j) (halfLineScaledExpH2 k hk),
    halfLineH2SecondDeriv_mkHalfLineH2_ae (f := fun x ↦ Real.exp (-k * x))
      (f' := fun x ↦ -k * Real.exp (-k * x)) (f'' := fun x ↦ k ^ 2 * Real.exp (-k * x))
      _ _ _ _ _ _ _ _, ae_restrict_mem measurableSet_Ioi] with x hsm h2 hx
  change -(c j ^ 2) * halfLineH2SecondDeriv ((|c j| / c j) • halfLineScaledExpH2 k hk) x =
    -(α ^ 2) * halfLineH2Val ((|c j| / c j) • halfLineScaledExpH2 k hk) x
  rw [hsm, halfLineScaledExpH2, h2, TauCeti.Wkp.halfLineH2Val_smul,
    halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ (mem_Ioi.mp hx).le]
  dsimp only [k]; rw [div_pow, sq_abs]; field_simp [hc0]

lemma tricrystalExtHomogH2_ne_zero (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) :
    tricrystalH2ToL2CLM (tricrystalExtHomogH2 c hc α hα) ≠ 0 := fun h0 ↦ by
  have hv := tricrystalExtHomogH2_val_zero c hc α hα 0
  rw [injective_tricrystalH2ToL2CLM (h0.trans (map_zero _).symm), PiLp.zero_apply,
    TauCeti.Wkp.halfLineH2Val_zero, mul_zero] at hv
  exact (abs_pos.mpr (hc 0)).ne hv

private lemma neumannResolvent_ode_eq (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) (g : TricrystalL2) :
    tricrystalSecondDerivCLM c (tricrystalNeumannResolventH2CLM c hc α hα g) +
      α ^ 2 • tricrystalH2ToL2CLM (tricrystalNeumannResolventH2CLM c hc α hα g) = g := by
  have hR := isResolventAt_tricrystalLaplacianNeumann c hc α hα
  have hval : (-tricrystalNeumannResolventCLM c hc α hα) (-g) =
      tricrystalH2ToL2CLM (tricrystalNeumannResolventH2CLM c hc α hα g) := by
    rw [neg_apply, map_neg, neg_neg, tricrystalNeumannResolventCLM_apply]
  have hmem : tricrystalH2ToL2CLM (tricrystalNeumannResolventH2CLM c hc α hα g) ∈
      (tricrystalLaplacianNeumann c).domain := hval ▸ hR.mem_domain (-g)
  have happ : tricrystalLaplacianNeumann c ⟨_, hR.mem_domain (-g)⟩ =
      tricrystalSecondDerivCLM c (tricrystalNeumannResolventH2CLM c hc α hα g) := by
    rw [show (⟨_, hR.mem_domain (-g)⟩ : (tricrystalLaplacianNeumann c).domain) =
      ⟨_, hmem⟩ from Subtype.ext hval, tricrystalLaplacianNeumann_apply hmem]
  have heq := congrArg Neg.neg (hR.smul_sub_apply (-g))
  rw [happ, hval, neg_smul, neg_sub, neg_neg, sub_neg_eq_add] at heq
  exact heq

private lemma inner_tricrystalExtHomogH2_eq (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) (g : TricrystalL2) :
    ⟪tricrystalH2ToL2CLM (tricrystalExtHomogH2 c hc α hα), g⟫_ℝ =
      α * ∑ j : Fin 3,
        c j * halfLineH2Val (tricrystalNeumannResolventH2CLM c hc α hα g j) 0 := by
  let ψ := tricrystalExtHomogH2 c hc α hα
  let w := tricrystalNeumannResolventH2CLM c hc α hα g
  have hgreen := tricrystalSecondDeriv_inner_sub_inner c ψ w
  rw [tricrystalExtHomogH2_ode c hc α hα, inner_smul_left, starRingEnd_apply,
    star_trivial] at hgreen
  have hsum : ∑ j : Fin 3, ((c j * halfLineH2Deriv (ψ j) 0) * (c j * halfLineH2Val (w j) 0) -
        (c j * halfLineH2Val (ψ j) 0) * (c j * halfLineH2Deriv (w j) 0)) =
      -α * ∑ j : Fin 3, c j * halfLineH2Val (w j) 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw0 : halfLineH2Deriv (w j) 0 = 0 := by
      dsimp only [w]; rw [tricrystalNeumannResolventH2CLM_apply]
      exact halfLineH2Deriv_halfLineNeumannSol_zero _ (div_pos hα (abs_pos.mpr (hc j))) _
    rw [tricrystalExtHomogH2_deriv_zero c hc α hα j, hw0, mul_zero, mul_zero, sub_zero]
  have hinner_g : ⟪tricrystalH2ToL2CLM ψ, g⟫_ℝ =
      ⟪tricrystalH2ToL2CLM ψ, tricrystalSecondDerivCLM c w⟫_ℝ +
        α ^ 2 * ⟪tricrystalH2ToL2CLM ψ, tricrystalH2ToL2CLM w⟫_ℝ := by
    rw [← neumannResolvent_ode_eq c hc α hα g, inner_add_right, inner_smul_right]
  linarith

/-- Explicit rank-1 Krein perturbation `(T_λ + α² I)⁻¹ : L²(Y) →L[ℝ] L²(Y)` for `α > 0`
satisfying `λ α + ∑ |c_j| ≠ 0`. -/
def tricrystalExtResolventCLM (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (lam α : ℝ) (hα : 0 < α) :
    TricrystalL2 →L[ℝ] TricrystalL2 :=
  let ψL2 := tricrystalH2ToL2CLM (tricrystalExtHomogH2 c hc α hα)
  let denom := α * (lam * α + ∑ j : Fin 3, |c j|)
  tricrystalNeumannResolventCLM c hc α hα + ((-denom⁻¹) • innerSL ℝ ψL2).smulRight ψL2

/-- Rank-1 Krein decomposition of `tricrystalExtResolventCLM`. -/
theorem tricrystalExtResolventCLM_eq (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (lam α : ℝ)
    (hα : 0 < α) :
    tricrystalExtResolventCLM c hc lam α hα =
      let ψL2 := tricrystalH2ToL2CLM (tricrystalExtHomogH2 c hc α hα)
      let denom := α * (lam * α + ∑ j : Fin 3, |c j|)
      tricrystalNeumannResolventCLM c hc α hα + ((-denom⁻¹) • innerSL ℝ ψL2).smulRight ψL2 := by
  rfl

/-- Explicit rank-1 Krein resolvent `IsResolventAt (tricrystalLaplacianExt c lam) (-α²)` whenever
`α > 0` and `λ α + ∑ |c_j| ≠ 0`. -/
theorem isResolventAt_tricrystalLaplacianExt (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (lam α : ℝ) (hα : 0 < α) (hdenom : lam * α + ∑ j : Fin 3, |c j| ≠ 0) :
    LinearPMap.IsResolventAt (tricrystalLaplacianExt c lam) (-(α ^ 2))
      (-tricrystalExtResolventCLM c hc lam α hα) := by
  let ψ := tricrystalExtHomogH2 c hc α hα
  let ψL2 := tricrystalH2ToL2CLM ψ
  let denom := α * (lam * α + ∑ j : Fin 3, |c j|)
  let S := tricrystalExtResolventCLM c hc lam α hα
  have hS_sym : ∀ f g : TricrystalL2, ⟪S f, g⟫_ℝ = ⟪f, S g⟫_ℝ := fun f g ↦ by
    have hR := isResolventAt_tricrystalLaplacianNeumann c hc α hα
    have hRsa := (isSelfAdjoint_tricrystalLaplacianNeumann c hc).isSelfAdjoint_resolvent
      hR.mem_resolventSet rfl
    rw [ContinuousLinearMap.isSelfAdjoint_iff',
      LinearPMap.resolvent_eq_of_isResolventAt hR] at hRsa
    have hR_sym : ⟪tricrystalNeumannResolventCLM c hc α hα f, g⟫_ℝ =
        ⟪f, tricrystalNeumannResolventCLM c hc α hα g⟫_ℝ := by
      have h := ContinuousLinearMap.adjoint_inner_right
        (-tricrystalNeumannResolventCLM c hc α hα) f g
      rw [hRsa, neg_apply, neg_apply, inner_neg_left, inner_neg_right, neg_inj] at h; exact h.symm
    change ⟪tricrystalNeumannResolventCLM c hc α hα f + ((-denom⁻¹) * ⟪ψL2, f⟫_ℝ) • ψL2, g⟫_ℝ =
      ⟪f, tricrystalNeumannResolventCLM c hc α hα g + ((-denom⁻¹) * ⟪ψL2, g⟫_ℝ) • ψL2⟫_ℝ
    rw [inner_add_left, inner_add_right, hR_sym, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_comm f ψL2]; ring
  have hmem_right : ∀ f : TricrystalL2,
      ∃ hdom : S f ∈ (tricrystalLaplacianExt c lam).domain,
        tricrystalLaplacianExt c lam ⟨S f, hdom⟩ + α ^ 2 • S f = f := fun f ↦ by
    let w := tricrystalNeumannResolventH2CLM c hc α hα f
    let coeff := -denom⁻¹ * ⟪ψL2, f⟫_ℝ
    let u : TricrystalH2 := w + coeff • ψ
    have hu_l2 : tricrystalH2ToL2CLM u = S f := by
      dsimp only [u, S, tricrystalExtResolventCLM]
      rw [map_add, map_smul, ← tricrystalNeumannResolventCLM_apply]; rfl
    have hu_deriv : ∀ j : Fin 3, c j * halfLineH2Deriv (u j) 0 = -(coeff * α) := fun j ↦ by
      have hw0 : halfLineH2Deriv (w j) 0 = 0 := by
        dsimp only [w]; rw [tricrystalNeumannResolventH2CLM_apply]
        exact halfLineH2Deriv_halfLineNeumannSol_zero _ (div_pos hα (abs_pos.mpr (hc j))) _
      dsimp only [u]; rw [PiLp.add_apply, PiLp.smul_apply, TauCeti.Wkp.halfLineH2Deriv_add,
        TauCeti.Wkp.halfLineH2Deriv_smul, hw0, zero_add, mul_left_comm,
        tricrystalExtHomogH2_deriv_zero c hc α hα j]; ring
    have hu_dom : InTricrystalDeltaPrimeDom c lam u := by
      refine ⟨(hu_deriv 0).trans (hu_deriv 1).symm, (hu_deriv 1).trans (hu_deriv 2).symm, ?_⟩
      have hterm : ∀ j : Fin 3, c j * halfLineH2Val (u j) 0 =
          c j * halfLineH2Val (w j) 0 + coeff * |c j| := fun j ↦ by
        dsimp only [u]; rw [PiLp.add_apply, PiLp.smul_apply, TauCeti.Wkp.halfLineH2Val_add,
          TauCeti.Wkp.halfLineH2Val_smul, mul_add, mul_left_comm,
          tricrystalExtHomogH2_val_zero c hc α hα j]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hu_deriv 0]
      set Sw : ℝ := ∑ j : Fin 3, c j * halfLineH2Val (w j) 0
      set Sc : ℝ := ∑ j : Fin 3, |c j|
      have hcoeff_eq : coeff = -Sw / (lam * α + Sc) := by
        have hin : ⟪ψL2, f⟫_ℝ = α * Sw := inner_tricrystalExtHomogH2_eq c hc α hα f
        change -(α * (lam * α + Sc))⁻¹ * ⟪ψL2, f⟫_ℝ = -Sw / (lam * α + Sc)
        rw [hin]; field_simp [hα.ne', hdenom]
      rw [hcoeff_eq]; field_simp [hdenom]; ring
    have hdom : S f ∈ (tricrystalLaplacianExt c lam).domain :=
      (tricrystalLaplacianExt_domain c lam).symm ▸
        (mem_tricrystalDeltaPrimeDom_iff c lam _).mpr ⟨u, hu_dom, hu_l2⟩
    refine ⟨hdom, ?_⟩
    rw [show (⟨S f, hdom⟩ : (tricrystalLaplacianExt c lam).domain) =
        ⟨tricrystalH2ToL2CLM u, hu_l2.symm ▸ hdom⟩ from Subtype.ext hu_l2.symm,
      tricrystalLaplacianExt_apply (hu_l2.symm ▸ hdom), ← hu_l2]
    dsimp only [u]
    rw [map_add, map_smul, map_add, map_smul, tricrystalExtHomogH2_ode c hc α hα,
      smul_add, smul_smul, smul_smul, show coeff * -(α ^ 2) = -(α ^ 2 * coeff) by ring, neg_smul]
    calc tricrystalSecondDerivCLM c w + -((α ^ 2 * coeff) • tricrystalH2ToL2CLM ψ) +
          (α ^ 2 • tricrystalH2ToL2CLM w + (α ^ 2 * coeff) • tricrystalH2ToL2CLM ψ)
        = tricrystalSecondDerivCLM c w + α ^ 2 • tricrystalH2ToL2CLM w := by abel
      _ = f := neumannResolvent_ode_eq c hc α hα f
  refine ⟨fun y ↦ (tricrystalLaplacianExt c lam).domain.neg_mem (hmem_right y).1, fun y ↦ ?_,
    fun x ↦ ext_inner_right ℝ fun y ↦ ?_⟩
  · obtain ⟨hdom, heq⟩ := hmem_right y
    change -(α ^ 2) • (-S y) - tricrystalLaplacianExt c lam (-⟨S y, hdom⟩) = y
    rw [(tricrystalLaplacianExt c lam).map_neg, neg_smul, smul_neg, neg_neg, sub_neg_eq_add,
      add_comm]; exact heq
  · obtain ⟨hdom, heq⟩ := hmem_right y
    rw [neg_apply, ← map_neg, neg_sub, neg_smul, sub_neg_eq_add, hS_sym, inner_add_left,
      inner_smul_left, starRingEnd_apply, star_trivial,
      isFormalAdjoint_tricrystalLaplacianExt c lam x ⟨S y, hdom⟩, ← inner_smul_right,
      ← inner_add_right, heq]

lemma exists_pos_krein_param (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (lam : ℝ) :
    ∃ α : ℝ, 0 < α ∧ lam * α + ∑ j : Fin 3, |c j| ≠ 0 := by
  by_cases h : lam + ∑ j : Fin 3, |c j| = 0
  · refine ⟨2, two_pos, ?_⟩
    have hsum : 0 < ∑ j : Fin 3, |c j| :=
      Finset.sum_pos (fun j _ ↦ abs_pos.mpr (hc j)) Finset.univ_nonempty
    linarith
  · exact ⟨1, zero_lt_one, by simpa only [mul_one] using h⟩

/-- Every δ'-interaction operator `T_λ` (`λ ∈ ℝ`) is self-adjoint on `L²(Y)`. -/
theorem isSelfAdjoint_tricrystalLaplacianExt (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (lam : ℝ) :
    IsSelfAdjoint (tricrystalLaplacianExt c lam) := by
  obtain ⟨α, hα, hden⟩ := exists_pos_krein_param c hc lam
  have hR := isResolventAt_tricrystalLaplacianExt c hc lam α hα hden
  refine LinearPMap.isSelfAdjoint_of_surjective_sub_smul
    (isFormalAdjoint_tricrystalLaplacianExt c lam) (μ := -(α ^ 2)) fun y ↦
      ⟨⟨(-tricrystalExtResolventCLM c hc lam α hα) (-y), hR.mem_domain (-y)⟩, ?_⟩
  simpa only [neg_sub, neg_neg, RCLike.ofReal_real_eq_id, id_eq] using
    congrArg Neg.neg (hR.smul_sub_apply (-y))

/-- Every complexified δ'-interaction operator `(T_λ)_ℂ` (`λ ∈ ℝ`) is self-adjoint on
`L²(Y; ℂ)`. -/
theorem isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (lam : ℝ) : IsSelfAdjoint (tricrystalLaplacianExt c lam).complexifyL2 :=
  (LinearPMap.isSelfAdjoint_complexifyL2_iff _).mpr
    (isSelfAdjoint_tricrystalLaplacianExt c hc lam)

/-- The minimal symmetric operator `T` (`tricrystalLaplacian c`) is closed on `L²(Y)`. -/
theorem isClosed_tricrystalLaplacian (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    (tricrystalLaplacian c).IsClosed := by
  let ψ := tricrystalExtHomogH2 c hc 1 zero_lt_one
  let ψL2 := tricrystalH2ToL2CLM ψ
  have hinner_neu : ∀ u : TricrystalH2, InTricrystalNeumannDom c u →
      ⟪tricrystalSecondDerivCLM c u + tricrystalH2ToL2CLM u, ψL2⟫_ℝ =
        ∑ j : Fin 3, c j * halfLineH2Val (u j) 0 := fun u hu ↦ by
    have hgreen := tricrystalSecondDeriv_inner_sub_inner c u ψ
    rw [tricrystalExtHomogH2_ode c hc 1 zero_lt_one, one_pow, neg_smul, one_smul,
      inner_neg_right, sub_neg_eq_add] at hgreen
    rw [inner_add_left, hgreen]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hu j, zero_mul, zero_sub, tricrystalExtHomogH2_deriv_zero c hc 1 zero_lt_one j]; ring
  have hgraph : ((tricrystalLaplacian c).graph : Set (TricrystalL2 × TricrystalL2)) =
      ((tricrystalLaplacianNeumann c).graph : Set (TricrystalL2 × TricrystalL2)) ∩
        (fun p : TricrystalL2 × TricrystalL2 ↦ ⟪p.2 + p.1, ψL2⟫_ℝ) ⁻¹' {0} := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hvx, hvy⟩
      have hle := tricrystalLaplacian_le_neumann c
      obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalSymDom_iff c _).mp
        (by simpa only [tricrystalLaplacian_domain] using v.2)
      have hvm : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacian c).domain := hu_eq.symm ▸ v.2
      have hvy' : y = tricrystalSecondDerivCLM c u := by
        rw [← hvy, show v = ⟨tricrystalH2ToL2CLM u, hvm⟩ from Subtype.ext hu_eq.symm,
          tricrystalLaplacian_apply hvm]
      refine ⟨⟨⟨(v : TricrystalL2), hle.1 v.2⟩, hvx,
        (hle.2 (y := ⟨(v : TricrystalL2), hle.1 v.2⟩) rfl).symm.trans hvy⟩, ?_⟩
      rw [hvx.symm.trans hu_eq.symm, hvy', hinner_neu u hu.1, hu.2]
    · rintro ⟨⟨v, hvx, hvy⟩, hinner⟩
      obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalNeumannDom_iff c _).mp
        (by simpa only [tricrystalLaplacianNeumann_domain] using v.2)
      have hvm : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacianNeumann c).domain := hu_eq.symm ▸ v.2
      have hvy' : y = tricrystalSecondDerivCLM c u := by
        rw [← hvy, show v = ⟨tricrystalH2ToL2CLM u, hvm⟩ from Subtype.ext hu_eq.symm,
          tricrystalLaplacianNeumann_apply hvm]
      have hvx' : x = tricrystalH2ToL2CLM u := hvx.symm.trans hu_eq.symm
      rw [hvx', hvy', hinner_neu u hu] at hinner
      have hx_dom : x ∈ (tricrystalLaplacian c).domain :=
        (tricrystalLaplacian_domain c).symm ▸
          (mem_tricrystalSymDom_iff c _).mpr ⟨u, ⟨hu, hinner⟩, hvx'.symm⟩
      refine ⟨⟨x, hx_dom⟩, rfl, ?_⟩
      rw [show (⟨x, hx_dom⟩ : (tricrystalLaplacian c).domain) =
          ⟨tricrystalH2ToL2CLM u, hvx' ▸ hx_dom⟩ from Subtype.ext hvx',
        tricrystalLaplacian_apply (hvx' ▸ hx_dom), hvy']
  rw [LinearPMap.IsClosed, hgraph]
  exact (isSelfAdjoint_tricrystalLaplacianNeumann c hc).isClosed.inter
    (isClosed_singleton.preimage ((continuous_snd.add continuous_fst).inner continuous_const))

/-- The complexified minimal symmetric operator `T_ℂ` is closed on `L²(Y; ℂ)`. -/
theorem isClosed_tricrystalLaplacian_complexifyL2 (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    (tricrystalLaplacian c).complexifyL2.IsClosed :=
  (LinearPMap.isClosed_complexifyL2_iff _).mpr (isClosed_tricrystalLaplacian c hc)

/-! ### 3. Deficiency Subspaces and Deficiency Indices `n_±(T_ℂ) = 1` -/

private lemma memLp_exp_cos_sin {γ : ℝ} (hγ : 0 < γ) :
    MemLp (fun x : ℝ ↦ Real.exp (-γ * x) * Real.cos (γ * x)) 2 (volume.restrict (Ioi 0)) ∧
      MemLp (fun x : ℝ ↦ Real.exp (-γ * x) * Real.sin (γ * x)) 2 (volume.restrict (Ioi 0)) := by
  have he := memLp_exp_neg_mul_h2 hγ
  refine ⟨he.mono (by fun_prop) (Eventually.of_forall fun x ↦ ?_),
    he.mono (by fun_prop) (Eventually.of_forall fun x ↦ ?_)⟩ <;>
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    first
      | exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      | exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)

private lemma hasDerivAt_exp_cos_sin (γ x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-γ * t) * Real.cos (γ * t))
      (-γ * (Real.exp (-γ * x) * Real.cos (γ * x)) -
        γ * (Real.exp (-γ * x) * Real.sin (γ * x))) x ∧
    HasDerivAt (fun t ↦ Real.exp (-γ * t) * Real.sin (γ * t))
      (-γ * (Real.exp (-γ * x) * Real.sin (γ * x)) +
        γ * (Real.exp (-γ * x) * Real.cos (γ * x))) x := by
  have h1 : HasDerivAt (fun t ↦ Real.exp (-γ * t)) (-γ * Real.exp (-γ * x)) x := by
    convert ((hasDerivAt_id' x).const_mul (-γ)).exp using 1; ring
  have h2 : HasDerivAt (fun t ↦ Real.cos (γ * t)) (-Real.sin (γ * x) * γ) x := by
    convert ((hasDerivAt_id' x).const_mul γ).cos using 1; ring
  have h3 : HasDerivAt (fun t ↦ Real.sin (γ * t)) (Real.cos (γ * x) * γ) x := by
    convert ((hasDerivAt_id' x).const_mul γ).sin using 1; ring
  exact ⟨by convert h1.mul h2 using 1; ring, by convert h1.mul h3 using 1; ring⟩

private def halfLineExpCosH2 (γ : ℝ) (hγ : 0 < γ) : HalfLineH2 :=
  mkHalfLineH2
    (f := fun x ↦ Real.exp (-γ * x) * Real.cos (γ * x))
    (f' := fun x ↦ -γ * (Real.exp (-γ * x) * Real.cos (γ * x)) -
      γ * (Real.exp (-γ * x) * Real.sin (γ * x)))
    (f'' := fun x ↦ (2 * γ ^ 2) * (Real.exp (-γ * x) * Real.sin (γ * x)))
    (by fun_prop) (by fun_prop) (by fun_prop) (memLp_exp_cos_sin hγ).1
    (((memLp_exp_cos_sin hγ).1.const_mul (-γ)).sub ((memLp_exp_cos_sin hγ).2.const_mul γ))
    ((memLp_exp_cos_sin hγ).2.const_mul (2 * γ ^ 2))
    (fun x ↦ (hasDerivAt_exp_cos_sin γ x).1)
    (fun x ↦ by
      convert (((hasDerivAt_exp_cos_sin γ x).1.const_mul (-γ)).sub
        ((hasDerivAt_exp_cos_sin γ x).2.const_mul γ)) using 1; ring)

private def halfLineExpSinH2 (γ : ℝ) (hγ : 0 < γ) : HalfLineH2 :=
  mkHalfLineH2
    (f := fun x ↦ Real.exp (-γ * x) * Real.sin (γ * x))
    (f' := fun x ↦ -γ * (Real.exp (-γ * x) * Real.sin (γ * x)) +
      γ * (Real.exp (-γ * x) * Real.cos (γ * x)))
    (f'' := fun x ↦ -(2 * γ ^ 2) * (Real.exp (-γ * x) * Real.cos (γ * x)))
    (by fun_prop) (by fun_prop) (by fun_prop) (memLp_exp_cos_sin hγ).2
    (((memLp_exp_cos_sin hγ).2.const_mul (-γ)).add ((memLp_exp_cos_sin hγ).1.const_mul γ))
    ((memLp_exp_cos_sin hγ).1.const_mul (-(2 * γ ^ 2)))
    (fun x ↦ (hasDerivAt_exp_cos_sin γ x).2)
    (fun x ↦ by
      convert (((hasDerivAt_exp_cos_sin γ x).2.const_mul (-γ)).add
        ((hasDerivAt_exp_cos_sin γ x).1.const_mul γ)) using 1; ring)

private def tricrystalDefCosH2 (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) : TricrystalH2 :=
  WithLp.toLp 2 fun j ↦
    (|c j| / c j) • halfLineExpCosH2 ((Real.sqrt 2 * |c j|)⁻¹)
      (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr two_pos) (abs_pos.mpr (hc j))))

private def tricrystalDefSinH2 (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) : TricrystalH2 :=
  WithLp.toLp 2 fun j ↦
    (|c j| / c j) • halfLineExpSinH2 ((Real.sqrt 2 * |c j|)⁻¹)
      (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr two_pos) (abs_pos.mpr (hc j))))

private lemma tricrystalDef_boundary (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (j : Fin 3) :
    c j * halfLineH2Val (tricrystalDefCosH2 c hc j) 0 = |c j| ∧
    c j * halfLineH2Val (tricrystalDefSinH2 c hc j) 0 = 0 ∧
    c j * halfLineH2Deriv (tricrystalDefCosH2 c hc j) 0 = -(Real.sqrt 2)⁻¹ ∧
    c j * halfLineH2Deriv (tricrystalDefSinH2 c hc j) 0 = (Real.sqrt 2)⁻¹ := by
  have hc0 := hc j; have ha0 := abs_ne_zero.mpr hc0; have hs0 := (Real.sqrt_pos.mpr two_pos).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · change c j * halfLineH2Val ((|c j| / c j) • halfLineExpCosH2 _ _) 0 = |c j|
    rw [TauCeti.Wkp.halfLineH2Val_smul, halfLineExpCosH2,
      halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ le_rfl]
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, mul_one]; exact mul_div_cancel₀ _ hc0
  · change c j * halfLineH2Val ((|c j| / c j) • halfLineExpSinH2 _ _) 0 = 0
    rw [TauCeti.Wkp.halfLineH2Val_smul, halfLineExpSinH2,
      halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ le_rfl]; simp
  · change c j * halfLineH2Deriv ((|c j| / c j) • halfLineExpCosH2 _ _) 0 = -(Real.sqrt 2)⁻¹
    rw [TauCeti.Wkp.halfLineH2Deriv_smul, halfLineExpCosH2,
      halfLineH2Deriv_mkHalfLineH2 _ _ _ _ _ _ _ _ le_rfl]
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
    field_simp [hc0, ha0, hs0]
  · change c j * halfLineH2Deriv ((|c j| / c j) • halfLineExpSinH2 _ _) 0 = (Real.sqrt 2)⁻¹
    rw [TauCeti.Wkp.halfLineH2Deriv_smul, halfLineExpSinH2,
      halfLineH2Deriv_mkHalfLineH2 _ _ _ _ _ _ _ _ le_rfl]
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_add]
    field_simp [hc0, ha0, hs0]

private lemma tricrystalDef_odes (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    tricrystalSecondDerivCLM c (tricrystalDefCosH2 c hc) =
        -tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc) ∧
      tricrystalSecondDerivCLM c (tricrystalDefSinH2 c hc) =
        tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc) := by
  have h2γ : ∀ j : Fin 3, c j ^ 2 * (2 * ((Real.sqrt 2 * |c j|)⁻¹) ^ 2) = 1 := fun j ↦ by
    have hc0 := hc j; rw [inv_pow, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; field_simp [hc0]
  constructor
  · rw [← neg_one_smul ℝ]
    refine tricrystalSecondDeriv_eq_of_ae c _ _ (-1) fun j ↦ ?_
    let γ := (Real.sqrt 2 * |c j|)⁻¹
    have hγ : 0 < γ := inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr two_pos) (abs_pos.mpr (hc j)))
    filter_upwards [halfLineH2SecondDeriv_smul_ae' (|c j| / c j) (halfLineExpCosH2 γ hγ),
      halfLineH2SecondDeriv_mkHalfLineH2_ae (f := fun x ↦ Real.exp (-γ * x) * Real.cos (γ * x))
        (f' := fun x ↦ -γ * (Real.exp (-γ * x) * Real.cos (γ * x)) -
          γ * (Real.exp (-γ * x) * Real.sin (γ * x)))
        (f'' := fun x ↦ (2 * γ ^ 2) * (Real.exp (-γ * x) * Real.sin (γ * x)))
        _ _ _ _ _ _ _ _, ae_restrict_mem measurableSet_Ioi] with x hsm h2 hx
    change -(c j ^ 2) * halfLineH2SecondDeriv ((|c j| / c j) • halfLineExpCosH2 γ hγ) x =
      (-1) * halfLineH2Val ((|c j| / c j) • halfLineExpSinH2 γ hγ) x
    rw [hsm, halfLineExpCosH2, h2, TauCeti.Wkp.halfLineH2Val_smul, halfLineExpSinH2,
      halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ (mem_Ioi.mp hx).le]
    linear_combination -(h2γ j) * ((|c j| / c j) * (Real.exp (-γ * x) * Real.sin (γ * x)))
  · rw [← one_smul ℝ (tricrystalH2ToL2CLM _)]
    refine tricrystalSecondDeriv_eq_of_ae c _ _ 1 fun j ↦ ?_
    let γ := (Real.sqrt 2 * |c j|)⁻¹
    have hγ : 0 < γ := inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr two_pos) (abs_pos.mpr (hc j)))
    filter_upwards [halfLineH2SecondDeriv_smul_ae' (|c j| / c j) (halfLineExpSinH2 γ hγ),
      halfLineH2SecondDeriv_mkHalfLineH2_ae (f := fun x ↦ Real.exp (-γ * x) * Real.sin (γ * x))
        (f' := fun x ↦ -γ * (Real.exp (-γ * x) * Real.sin (γ * x)) +
          γ * (Real.exp (-γ * x) * Real.cos (γ * x)))
        (f'' := fun x ↦ -(2 * γ ^ 2) * (Real.exp (-γ * x) * Real.cos (γ * x)))
        _ _ _ _ _ _ _ _, ae_restrict_mem measurableSet_Ioi] with x hsm h2 hx
    change -(c j ^ 2) * halfLineH2SecondDeriv ((|c j| / c j) • halfLineExpSinH2 γ hγ) x =
      1 * halfLineH2Val ((|c j| / c j) • halfLineExpCosH2 γ hγ) x
    rw [hsm, halfLineExpSinH2, h2, TauCeti.Wkp.halfLineH2Val_smul, halfLineExpCosH2,
      halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ (mem_Ioi.mp hx).le]
    linear_combination (h2γ j) * ((|c j| / c j) * (Real.exp (-γ * x) * Real.cos (γ * x)))

/-- Explicit generator `φ_+ ∈ K_+(T_ℂ)` aligned so that `φ_+ + φ_-` is purely real and lies in
`D(T_∞) \ D(T)`. -/
def tricrystalPhiPlus (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) : TricrystalL2C :=
  WithLp.toLp 2 ⟨tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc),
    tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc - tricrystalDefCosH2 c hc)⟩

/-- Explicit conjugate generator `φ_- = conj(φ_+) ∈ K_-(T_ℂ)` with `‖φ_-‖ = ‖φ_+‖`. -/
def tricrystalPhiMinus (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) : TricrystalL2C :=
  WithLp.toLp 2 ⟨tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc),
    tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc - tricrystalDefSinH2 c hc)⟩

private theorem norm_tricrystalPhiPlus_eq_norm_tricrystalPhiMinus (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) : ‖tricrystalPhiPlus c hc‖ = ‖tricrystalPhiMinus c hc‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq]
  change ‖tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc)‖ ^ 2 +
      ‖tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc - tricrystalDefCosH2 c hc)‖ ^ 2 =
    ‖tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc)‖ ^ 2 +
      ‖tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc - tricrystalDefSinH2 c hc)‖ ^ 2
  rw [show tricrystalDefCosH2 c hc - tricrystalDefSinH2 c hc =
    -(tricrystalDefSinH2 c hc - tricrystalDefCosH2 c hc) by abel, map_neg, norm_neg]

private theorem tricrystalPhiPlus_ne_zero (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    tricrystalPhiPlus c hc ≠ 0 := fun h0 ↦ by
  have hre : tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc) = 0 :=
    congrArg (fun z : TricrystalL2C ↦ z.ofLp.re) h0
  have hval := congrArg (fun u : TricrystalH2 ↦ c 0 * halfLineH2Val (u 0) 0)
    (injective_tricrystalH2ToL2CLM (hre.trans (map_zero _).symm))
  rw [PiLp.add_apply, PiLp.zero_apply, TauCeti.Wkp.halfLineH2Val_add,
    TauCeti.Wkp.halfLineH2Val_zero, mul_add, mul_zero, (tricrystalDef_boundary c hc 0).1,
    (tricrystalDef_boundary c hc 0).2.1, add_zero] at hval
  exact (abs_pos.mpr (hc 0)).ne' hval

private theorem tricrystalPhiMinus_ne_zero (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    tricrystalPhiMinus c hc ≠ 0 := fun h0 ↦
  tricrystalPhiPlus_ne_zero c hc (norm_eq_zero.mp
    ((norm_tricrystalPhiPlus_eq_norm_tricrystalPhiMinus c hc).trans (by rw [h0, norm_zero])))

private lemma tricrystalDefPair_green (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (w : TricrystalH2) (hw : InTricrystalSymDom c w) :
    ⟪tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc),
        tricrystalSecondDerivCLM c w⟫_ℝ =
      -⟪tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc - tricrystalDefCosH2 c hc),
        tricrystalH2ToL2CLM w⟫_ℝ ∧
    ⟪tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc - tricrystalDefCosH2 c hc),
        tricrystalSecondDerivCLM c w⟫_ℝ =
      ⟪tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc),
        tricrystalH2ToL2CLM w⟫_ℝ := by
  let a := tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc
  let b := tricrystalDefSinH2 c hc - tricrystalDefCosH2 c hc
  have hodes := tricrystalDef_odes c hc
  have ha_ode : tricrystalSecondDerivCLM c a = -tricrystalH2ToL2CLM b := by
    dsimp only [a, b]; rw [map_add, hodes.1, hodes.2, map_sub]; abel
  have hb_ode : tricrystalSecondDerivCLM c b = tricrystalH2ToL2CLM a := by
    dsimp only [a, b]; rw [map_sub, hodes.2, hodes.1, map_add]; abel
  constructor
  · have hg := tricrystalSecondDeriv_inner_sub_inner c a w
    rw [ha_ode, inner_neg_left] at hg
    have h0 : ∑ j : Fin 3, ((c j * halfLineH2Deriv (a j) 0) * (c j * halfLineH2Val (w j) 0) -
        (c j * halfLineH2Val (a j) 0) * (c j * halfLineH2Deriv (w j) 0)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hd_a : c j * halfLineH2Deriv (a j) 0 = 0 := by
          dsimp only [a]; rw [PiLp.add_apply, TauCeti.Wkp.halfLineH2Deriv_add, mul_add,
            (tricrystalDef_boundary c hc j).2.2.1, (tricrystalDef_boundary c hc j).2.2.2,
            neg_add_cancel]
        rw [hd_a, hw.1 j, zero_mul, mul_zero, sub_self]
    linarith
  · have hg := tricrystalSecondDeriv_inner_sub_inner c b w
    rw [hb_ode] at hg
    have h0 : ∑ j : Fin 3, ((c j * halfLineH2Deriv (b j) 0) * (c j * halfLineH2Val (w j) 0) -
        (c j * halfLineH2Val (b j) 0) * (c j * halfLineH2Deriv (w j) 0)) = 0 := by
      have hterm : ∀ j : Fin 3,
          (c j * halfLineH2Deriv (b j) 0) * (c j * halfLineH2Val (w j) 0) -
            (c j * halfLineH2Val (b j) 0) * (c j * halfLineH2Deriv (w j) 0) =
          (2 * (Real.sqrt 2)⁻¹) * (c j * halfLineH2Val (w j) 0) := fun j ↦ by
        have hd_b : c j * halfLineH2Deriv (b j) 0 = 2 * (Real.sqrt 2)⁻¹ := by
          dsimp only [b]; rw [PiLp.sub_apply, TauCeti.Wkp.halfLineH2Deriv_sub, mul_sub,
            (tricrystalDef_boundary c hc j).2.2.2, (tricrystalDef_boundary c hc j).2.2.1]; ring
        rw [hd_b, hw.1 j, mul_zero, sub_zero]
      simp_rw [hterm, ← Finset.mul_sum, hw.2, mul_zero]
    linarith

lemma dense_tricrystalLaplacian_complexifyL2 (c : Fin 3 → ℝ) :
    Dense ((tricrystalLaplacian c).complexifyL2.domain : Set TricrystalL2C) := by
  rw [LinearPMap.dense_domain_complexifyL2_iff, tricrystalLaplacian_domain]
  exact dense_tricrystalSymDom c

private lemma tricrystalPhi_mem_orthog (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (s : ℝ)
    (hs : s ^ 2 = 1) :
    WithLp.toLp 2 ⟨tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc),
      s • tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc - tricrystalDefCosH2 c hc)⟩ ∈
      ((tricrystalLaplacian c).complexifyL2.smulSub (-(s : ℂ) * Complex.I)).rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨x, rfl⟩
  rw [LinearPMap.smulSub_apply]
  have hx_mem := ((tricrystalLaplacian c).mem_complexifyL2_domain _).mp x.2
  obtain ⟨ur, hur, hur_eq⟩ := (mem_tricrystalSymDom_iff c _).mp
    (tricrystalLaplacian_domain c ▸ hx_mem.1)
  obtain ⟨ui, hui, hui_eq⟩ := (mem_tricrystalSymDom_iff c _).mp
    (tricrystalLaplacian_domain c ▸ hx_mem.2)
  have hTx_re : ((tricrystalLaplacian c).complexifyL2 x).ofLp.re =
      tricrystalSecondDerivCLM c ur := by
    rw [LinearPMap.complexifyL2_apply_re,
      show (⟨x.1.ofLp.re, hx_mem.1⟩ : (tricrystalLaplacian c).domain) =
        ⟨tricrystalH2ToL2CLM ur, hur_eq.symm ▸ hx_mem.1⟩ from Subtype.ext hur_eq.symm,
      tricrystalLaplacian_apply]
  have hTx_im : ((tricrystalLaplacian c).complexifyL2 x).ofLp.im =
      tricrystalSecondDerivCLM c ui := by
    rw [LinearPMap.complexifyL2_apply_im,
      show (⟨x.1.ofLp.im, hx_mem.2⟩ : (tricrystalLaplacian c).domain) =
        ⟨tricrystalH2ToL2CLM ui, hui_eq.symm ▸ hx_mem.2⟩ from Subtype.ext hui_eq.symm,
      tricrystalLaplacian_apply]
  have hgr := tricrystalDefPair_green c hc ur hur
  have hgi := tricrystalDefPair_green c hc ui hui
  have hre : ((-(s : ℂ) * Complex.I) • (x : TricrystalL2C)).ofLp.re =
      s • tricrystalH2ToL2CLM ui := by simp [Complexification.smul_re, hui_eq]
  have him : ((-(s : ℂ) * Complex.I) • (x : TricrystalL2C)).ofLp.im =
      -(s • tricrystalH2ToL2CLM ur) := by simp [Complexification.smul_im, hur_eq]
  apply Complex.ext
  · rw [WithLp.complexification_re_inner, Complex.zero_re]
    simp only [WithLp.ofLp_sub, Complexification.sub_re,
      Complexification.sub_im, hre, him, hTx_re, hTx_im, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_neg_right, starRingEnd_apply, star_trivial, hgr.1, hgi.2]
    linear_combination -hs * ⟪tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc -
      tricrystalDefCosH2 c hc), tricrystalH2ToL2CLM ur⟫_ℝ
  · rw [WithLp.complexification_im_inner, Complex.zero_im]
    simp only [WithLp.ofLp_sub, Complexification.sub_re,
      Complexification.sub_im, hre, him, hTx_re, hTx_im, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_neg_right, starRingEnd_apply, star_trivial, hgi.1, hgr.2]
    linear_combination -hs * ⟪tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc -
      tricrystalDefCosH2 c hc), tricrystalH2ToL2CLM ui⟫_ℝ

/-- `tricrystalPhiPlus c hc` lies in the positive deficiency subspace `K_+(T_ℂ)`. -/
theorem tricrystalPhiPlus_mem_deficiencyPlus (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    tricrystalPhiPlus c hc ∈ (tricrystalLaplacian c).complexifyL2.deficiencyPlus := by
  rw [LinearPMap.deficiencyPlus_eq_range_orthogonal (dense_tricrystalLaplacian_complexifyL2 c)]
  simpa only [tricrystalPhiPlus, one_smul, Complex.ofReal_one, neg_one_mul] using
    tricrystalPhi_mem_orthog c hc 1 (by norm_num)

/-- `tricrystalPhiMinus c hc` lies in the negative deficiency subspace `K_-(T_ℂ)`. -/
theorem tricrystalPhiMinus_mem_deficiencyMinus (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    tricrystalPhiMinus c hc ∈ (tricrystalLaplacian c).complexifyL2.deficiencyMinus := by
  rw [LinearPMap.deficiencyMinus_eq_range_orthogonal (dense_tricrystalLaplacian_complexifyL2 c)]
  have hneg : tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc - tricrystalDefSinH2 c hc) =
      (-1 : ℝ) • tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc - tricrystalDefCosH2 c hc) := by
    rw [neg_one_smul, ← map_neg]; congr 1; abel
  simpa only [tricrystalPhiMinus, hneg, Complex.ofReal_neg, Complex.ofReal_one, neg_neg,
    one_mul] using tricrystalPhi_mem_orthog c hc (-1) (by norm_num)

private lemma neumannDom_decomp_symDom (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    let aL2 := tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc)
    let aC : TricrystalL2C := WithLp.toLp 2 (Complexification.ofReal aL2)
    aC ∈ (tricrystalLaplacianNeumann c).complexifyL2.domain ∧
      ∀ x : (tricrystalLaplacianNeumann c).complexifyL2.domain,
        ∃ (x₀ : (tricrystalLaplacian c).complexifyL2.domain) (μ : ℂ),
          (x : TricrystalL2C) = (x₀ : TricrystalL2C) + μ • aC := by
  let a := tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc
  let aL2 := tricrystalH2ToL2CLM a
  let aC : TricrystalL2C := WithLp.toLp 2 (Complexification.ofReal aL2)
  have ha_neu : InTricrystalNeumannDom c a := fun j ↦ by
    dsimp only [a]; rw [PiLp.add_apply, TauCeti.Wkp.halfLineH2Deriv_add, mul_add,
      (tricrystalDef_boundary c hc j).2.2.1, (tricrystalDef_boundary c hc j).2.2.2, neg_add_cancel]
  have ha_sum : ∑ j : Fin 3, c j * halfLineH2Val (a j) 0 = ∑ j : Fin 3, |c j| :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [a]; rw [PiLp.add_apply, TauCeti.Wkp.halfLineH2Val_add, mul_add,
        (tricrystalDef_boundary c hc j).1, (tricrystalDef_boundary c hc j).2.1, add_zero]
  have hsum_pos : 0 < ∑ j : Fin 3, |c j| :=
    Finset.sum_pos (fun j _ ↦ abs_pos.mpr (hc j)) Finset.univ_nonempty
  have haC_mem : aC ∈ (tricrystalLaplacianNeumann c).complexifyL2.domain :=
    ofReal_mem_complexifyL2_domain ((tricrystalLaplacianNeumann_domain c).symm ▸
      (mem_tricrystalNeumannDom_iff c _).mpr ⟨a, ha_neu, rfl⟩)
  have hreal_decomp : ∀ v ∈ tricrystalNeumannDom c,
      ∃ (v₀ : TricrystalL2) (t : ℝ), v₀ ∈ tricrystalSymDom c ∧ v = v₀ + t • aL2 := fun v hv ↦ by
    obtain ⟨u, hu, rfl⟩ := (mem_tricrystalNeumannDom_iff c v).mp hv
    let t := (∑ j : Fin 3, c j * halfLineH2Val (u j) 0) / (∑ j : Fin 3, |c j|)
    let u₀ := u - t • a
    have hu₀_sym : InTricrystalSymDom c u₀ := ⟨fun j ↦ by
        dsimp only [u₀]; rw [PiLp.sub_apply, PiLp.smul_apply, TauCeti.Wkp.halfLineH2Deriv_sub,
          TauCeti.Wkp.halfLineH2Deriv_smul, mul_sub, hu j, mul_left_comm, ha_neu j, mul_zero,
          sub_zero], by
        have hterm : ∀ j : Fin 3, c j * halfLineH2Val (u₀ j) 0 =
            c j * halfLineH2Val (u j) 0 - t * (c j * halfLineH2Val (a j) 0) := fun j ↦ by
          dsimp only [u₀]; rw [PiLp.sub_apply, PiLp.smul_apply, TauCeti.Wkp.halfLineH2Val_sub,
            TauCeti.Wkp.halfLineH2Val_smul, mul_sub, mul_left_comm]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ha_sum]
        rw [div_mul_cancel₀ _ hsum_pos.ne', sub_self]⟩
    exact ⟨tricrystalH2ToL2CLM u₀, t, (mem_tricrystalSymDom_iff c _).mpr ⟨u₀, hu₀_sym, rfl⟩, by
      dsimp only [u₀, aL2]; rw [map_sub, map_smul, sub_add_cancel]⟩
  refine ⟨haC_mem, fun x ↦ ?_⟩
  have hx_mem := ((tricrystalLaplacianNeumann c).mem_complexifyL2_domain _).mp x.2
  obtain ⟨vr, tr, hvr, hre_eq⟩ := hreal_decomp _ (by simpa [tricrystalLaplacianNeumann_domain] using
    hx_mem.1)
  obtain ⟨vi, ti, hvi, him_eq⟩ := hreal_decomp _ (by simpa [tricrystalLaplacianNeumann_domain] using
    hx_mem.2)
  have hx₀_mem : WithLp.toLp 2 (⟨vr, vi⟩ : Complexification TricrystalL2) ∈
      (tricrystalLaplacian c).complexifyL2.domain :=
    (LinearPMap.mem_complexifyL2_domain _ _).mpr
      ⟨tricrystalLaplacian_domain c ▸ hvr, tricrystalLaplacian_domain c ▸ hvi⟩
  refine ⟨⟨WithLp.toLp 2 ⟨vr, vi⟩, hx₀_mem⟩, ⟨tr, ti⟩, ?_⟩
  apply WithLp.ofLp_injective 2; apply Complexification.ext
  · simp only [WithLp.ofLp_add, Complexification.add_re, WithLp.ofLp_smul,
      Complexification.smul_re, Complexification.ofReal_re, Complexification.ofReal_im,
      smul_zero, sub_zero]
    exact hre_eq
  · simp only [WithLp.ofLp_add, Complexification.add_im, WithLp.ofLp_smul,
      Complexification.smul_im, Complexification.ofReal_re, Complexification.ofReal_im,
      smul_zero, add_zero]
    exact him_eq

private lemma finrank_range_orthogonal_le_one (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    {z : ℂ} (hz : z.im ≠ 0) :
    FiniteDimensional ℂ ((tricrystalLaplacian c).complexifyL2.smulSub z).rangeᗮ ∧
      Module.finrank ℂ ((tricrystalLaplacian c).complexifyL2.smulSub z).rangeᗮ ≤ 1 := by
  obtain ⟨haC_mem, hdecomp⟩ := neumannDom_decomp_symDom c hc
  let aC : TricrystalL2C :=
    WithLp.toLp 2 (Complexification.ofReal
      (tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc)))
  let v : TricrystalL2C := z • aC - (tricrystalLaplacianNeumann c).complexifyL2 ⟨aC, haC_mem⟩
  let L : ((tricrystalLaplacian c).complexifyL2.smulSub z).rangeᗮ →ₗ[ℂ] ℂ :=
    { toFun := fun p ↦ ⟪v, (p : TricrystalL2C)⟫_ℂ
      map_add' := fun _ _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ by simp }
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp; rw [LinearMap.mem_ker] at hp; change ⟪v, (p : TricrystalL2C)⟫_ℂ = 0 at hp
    have hz_res := (isSelfAdjoint_tricrystalLaplacianNeumann_complexifyL2 c
      hc).mem_resolventSet_of_im_ne_zero hz
    obtain ⟨x, hx⟩ := (LinearPMap.smul_sub_bijective hz_res).surjective (p : TricrystalL2C)
    dsimp only at hx; obtain ⟨x₀, μ, hx_eq⟩ := hdecomp x
    have hle := le_complexifyL2 (tricrystalLaplacian_le_neumann c)
    have hTx : (tricrystalLaplacianNeumann c).complexifyL2 x =
        (tricrystalLaplacian c).complexifyL2 x₀ +
          μ • (tricrystalLaplacianNeumann c).complexifyL2 ⟨aC, haC_mem⟩ := by
      let x₀' : (tricrystalLaplacianNeumann c).complexifyL2.domain :=
        ⟨(x₀ : TricrystalL2C), hle.1 x₀.2⟩
      rw [show x = x₀' + μ • ⟨aC, haC_mem⟩ from Subtype.ext hx_eq, LinearPMap.map_add,
        LinearPMap.map_smul, hle.2 (x := x₀) (y := x₀') rfl]
    have hp_eq : (p : TricrystalL2C) =
        (z • (x₀ : TricrystalL2C) - (tricrystalLaplacian c).complexifyL2 x₀) + μ • v := by
      rw [← hx, hx_eq, hTx, smul_add, smul_sub, smul_comm z μ aC]; abel
    have hpp : ⟪(p : TricrystalL2C), (p : TricrystalL2C)⟫_ℂ = 0 := by
      nth_rw 1 [hp_eq]; rw [inner_add_left, inner_smul_left]
      have h1 : ⟪z • (x₀ : TricrystalL2C) - (tricrystalLaplacian c).complexifyL2 x₀,
          (p : TricrystalL2C)⟫_ℂ = 0 := by
        rw [← inner_conj_symm, (Submodule.mem_orthogonal' _ _).mp p.2 _
          (LinearMap.mem_range.mpr ⟨x₀, (tricrystalLaplacian c).complexifyL2.smulSub_apply z x₀⟩),
          _root_.map_zero]
      rw [h1, hp, mul_zero, add_zero]
    exact Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp hpp)
  exact ⟨Module.Finite.of_injective L hLinj,
    (LinearMap.finrank_le_finrank_of_injective hLinj).trans (by simp)⟩

private lemma rank_eq_one_of_le_one_and_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Submodule ℂ V} (hfin : FiniteDimensional ℂ S) (hle : Module.finrank ℂ S ≤ 1)
    {v : V} (hv : v ∈ S) (hne : v ≠ 0) : Module.rank ℂ S = 1 := by
  have hge : 1 ≤ Module.finrank ℂ S := (finrank_span_singleton (K := ℂ) hne) ▸
    Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  rw [← Module.finrank_eq_rank, le_antisymm hle hge]; simp

/-- **Proposition `\ref{T}` (deficiency index `n_+(T) = 1`)**: the complexified minimal tricrystal
laplacian `T_ℂ` has positive deficiency index `1`. -/
theorem deficiencyIndexPlus_tricrystalLaplacian_eq_one (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    (tricrystalLaplacian c).complexifyL2.deficiencyIndexPlus = 1 := by
  have hle := finrank_range_orthogonal_le_one c hc (z := -Complex.I) (by simp)
  rw [← LinearPMap.deficiencyPlus_eq_range_orthogonal
    (dense_tricrystalLaplacian_complexifyL2 c)] at hle
  rw [LinearPMap.deficiencyIndexPlus_def]
  exact rank_eq_one_of_le_one_and_mem hle.1 hle.2
    (tricrystalPhiPlus_mem_deficiencyPlus c hc) (tricrystalPhiPlus_ne_zero c hc)

/-- **Proposition `\ref{T}` (deficiency index `n_-(T) = 1`)**: the complexified minimal tricrystal
laplacian `T_ℂ` has negative deficiency index `1`. -/
theorem deficiencyIndexMinus_tricrystalLaplacian_eq_one (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    (tricrystalLaplacian c).complexifyL2.deficiencyIndexMinus = 1 := by
  have hle := finrank_range_orthogonal_le_one c hc (z := Complex.I) (by simp)
  rw [← LinearPMap.deficiencyMinus_eq_range_orthogonal
    (dense_tricrystalLaplacian_complexifyL2 c)] at hle
  rw [LinearPMap.deficiencyIndexMinus_def]
  exact rank_eq_one_of_le_one_and_mem hle.1 hle.2
    (tricrystalPhiMinus_mem_deficiencyMinus c hc) (tricrystalPhiMinus_ne_zero c hc)

private lemma norm_sq_halfLineExpCos_sub_sin {γ : ℝ} (hγ : 0 < γ) :
    ‖halfLineH2ValueL (halfLineExpCosH2 γ hγ)‖ ^ 2 -
        ‖halfLineH2ValueL (halfLineExpSinH2 γ hγ)‖ ^ 2 =
      (4 * γ)⁻¹ := by
  have hnorm_eq : ∀ (f : ℝ → ℝ) (h : HalfLineH2),
      (∀ x ≥ (0 : ℝ), halfLineH2Val h x = f x) →
      ‖halfLineH2ValueL h‖ ^ 2 = ∫ x in Ioi (0 : ℝ), f x ^ 2 := fun f h hf ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    change ∫ x in (halfLineOpens : Set ℝ),
      ⟪(halfLineH2ValueL h : ℝ → ℝ) x, (halfLineH2ValueL h : ℝ → ℝ) x⟫_ℝ = _
    refine integral_congr_ae ?_
    have hae := TauCeti.Wkp.value_ae_eq_halfLineH2Val h
    rw [← Wkp.value_lowerOrder_one, ← TauCeti.Wkp.halfLineH2ToH1L_eq_lowerOrder,
      ← TauCeti.Wkp.halfLineH2ValueL_apply] at hae
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with x hx hmem
    rw [hx, hf x (mem_Ioi.mp hmem).le, RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
  have hc_sq : ‖halfLineH2ValueL (halfLineExpCosH2 γ hγ)‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), (Real.exp (-γ * x) * Real.cos (γ * x)) ^ 2 :=
    hnorm_eq _ (halfLineExpCosH2 γ hγ) fun x hx ↦
      halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ hx
  have hs_sq : ‖halfLineH2ValueL (halfLineExpSinH2 γ hγ)‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), (Real.exp (-γ * x) * Real.sin (γ * x)) ^ 2 :=
    hnorm_eq _ (halfLineExpSinH2 γ hγ) fun x hx ↦
      halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ hx
  have hexp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-(2 * γ) * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint_c : IntegrableOn (fun x : ℝ ↦ (Real.exp (-γ * x) * Real.cos (γ * x)) ^ 2)
      (Ioi 0) volume := by
    refine hexp_int.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← Real.exp_nat_mul,
      show (↑(2 : ℕ) : ℝ) * (-γ * x) = -(2 * γ) * x by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (by rw [sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _)
  have hint_s : IntegrableOn (fun x : ℝ ↦ (Real.exp (-γ * x) * Real.sin (γ * x)) ^ 2)
      (Ioi 0) volume := by
    refine hexp_int.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← Real.exp_nat_mul,
      show (↑(2 : ℕ) : ℝ) * (-γ * x) = -(2 * γ) * x by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (by rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _)
  have hsub_eq :
      (fun x : ℝ ↦ (Real.exp (-γ * x) * Real.cos (γ * x)) ^ 2 -
          (Real.exp (-γ * x) * Real.sin (γ * x)) ^ 2) =
        fun x : ℝ ↦ Real.exp (-(2 * γ) * x) * Real.cos (2 * γ * x) := by
    funext x
    have hcos2 : Real.cos (γ * x) ^ 2 - Real.sin (γ * x) ^ 2 = Real.cos (2 * γ * x) := by
      rw [show 2 * γ * x = 2 * (γ * x) by ring, Real.cos_two_mul']
    rw [mul_pow, mul_pow, ← mul_sub, ← Real.exp_nat_mul,
      show (↑(2 : ℕ) : ℝ) * (-γ * x) = -(2 * γ) * x by ring, hcos2]
  have hint_diff :
      IntegrableOn (fun x : ℝ ↦ Real.exp (-(2 * γ) * x) * Real.cos (2 * γ * x)) (Ioi 0) volume :=
    hsub_eq ▸ hint_c.sub hint_s
  let F : ℝ → ℝ := fun t ↦
    (4 * γ)⁻¹ * Real.exp (-(2 * γ) * t) * (Real.sin (2 * γ * t) - Real.cos (2 * γ * t))
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-(2 * γ) * x) * Real.cos (2 * γ * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ (4 * γ)⁻¹ * Real.exp (-(2 * γ) * t))
        ((4 * γ)⁻¹ * (-(2 * γ) * Real.exp (-(2 * γ) * x))) x :=
      (((hasDerivAt_id' x).const_mul (-(2 * γ))).exp.congr_deriv
        (by simp [mul_comm])).const_mul (4 * γ)⁻¹
    have h2 : HasDerivAt (fun t ↦ Real.sin (2 * γ * t) - Real.cos (2 * γ * t))
        (2 * γ * Real.cos (2 * γ * x) + 2 * γ * Real.sin (2 * γ * x)) x := by
      have hs := ((hasDerivAt_id' x).const_mul (2 * γ)).sin
      have hc := ((hasDerivAt_id' x).const_mul (2 * γ)).cos
      convert hs.sub hc using 1; ring
    convert h1.mul h2 using 1
    field_simp [hγ.ne']
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hbound : ∀ x : ℝ, ‖F x‖ ≤ (2 * (4 * γ)⁻¹) * Real.exp (-(2 * γ) * x) := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)),
        abs_of_pos (Real.exp_pos _)]
      have hsc : |Real.sin (2 * γ * x) - Real.cos (2 * γ * x)| ≤ 2 :=
        (abs_sub_le _ 0 _).trans (by
          rw [sub_zero, zero_sub, abs_neg]
          linarith [Real.abs_sin_le_one (2 * γ * x), Real.abs_cos_le_one (2 * γ * x)])
      calc (4 * γ)⁻¹ * Real.exp (-(2 * γ) * x) * |Real.sin (2 * γ * x) - Real.cos (2 * γ * x)|
          ≤ (4 * γ)⁻¹ * Real.exp (-(2 * γ) * x) * 2 := by gcongr
        _ = 2 * (4 * γ)⁻¹ * Real.exp (-(2 * γ) * x) := by ring
    have hneg : Tendsto (fun t : ℝ ↦ -(2 * γ) * t) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))).congr
        fun t ↦ (neg_mul (2 * γ) t).symm
    have hlim : Tendsto (fun t : ℝ ↦ (2 * (4 * γ)⁻¹) * Real.exp (-(2 * γ) * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (2 * (4 * γ)⁻¹)
    exact squeeze_zero_norm hbound hlim
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_diff htend
  have hF0 : F 0 = -(4 * γ)⁻¹ := by
    simp [F]
  rw [hc_sq, hs_sq, ← integral_sub hint_c hint_s, hsub_eq, heval, hF0, zero_sub, neg_neg]

/-- **Appendix Remark after Theorem `\ref{d5}` on `T_ℂ`**: the von Neumann direct sum
`D(T_ℂ) ⊕ K_-(T_ℂ) ⊕ K_+(T_ℂ)` (`\eqref{d6}`) is not pairwise orthogonal for `c j ≠ 0`:
neither `D(T_ℂ)` is orthogonal to `K_+(T_ℂ)` or `K_-(T_ℂ)`, nor is `K_+(T_ℂ)` orthogonal to
`K_-(T_ℂ)` (in fact `0 < Im ⟪φ_+, φ_-⟫_ℂ`). -/
theorem tricrystalLaplacian_vonNeumann_decomp_not_orthogonal (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) :
    (¬ ∀ (x : (tricrystalLaplacian c).complexifyL2.domain)
        (φ : (tricrystalLaplacian c).complexifyL2.deficiencyPlus),
      ⟪(x : TricrystalL2C), (φ : TricrystalL2C)⟫_ℂ = 0) ∧
    (¬ ∀ (x : (tricrystalLaplacian c).complexifyL2.domain)
        (ψ : (tricrystalLaplacian c).complexifyL2.deficiencyMinus),
      ⟪(x : TricrystalL2C), (ψ : TricrystalL2C)⟫_ℂ = 0) ∧
    ⟪tricrystalPhiPlus c hc, tricrystalPhiMinus c hc⟫_ℂ ≠ 0 := by
  have hd := dense_tricrystalLaplacian_complexifyL2 c
  have hne_plus : (tricrystalLaplacian c).complexifyL2.deficiencyPlus ≠ ⊥ := by
    intro hbot
    have hm := tricrystalPhiPlus_mem_deficiencyPlus c hc
    rw [hbot, Submodule.mem_bot] at hm
    exact tricrystalPhiPlus_ne_zero c hc hm
  have hne_minus : (tricrystalLaplacian c).complexifyL2.deficiencyMinus ≠ ⊥ := by
    intro hbot
    have hm := tricrystalPhiMinus_mem_deficiencyMinus c hc
    rw [hbot, Submodule.mem_bot] at hm
    exact tricrystalPhiMinus_ne_zero c hc hm
  have hD_orth := vonNeumann_decomp_not_orthogonal_of_dense hd
  refine ⟨hD_orth.1 hne_plus, hD_orth.2 hne_minus, ?_⟩
  let defCosL2 := tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc)
  let defSinL2 := tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc)
  have hcos_sub_sin : 0 < ‖defCosL2‖ ^ 2 - ‖defSinL2‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_sub_distrib]
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    let γ := (Real.sqrt 2 * |c j|)⁻¹
    have hγ : 0 < γ := inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr two_pos) (abs_pos.mpr (hc j)))
    have hsgn_sq : (|c j| / c j) ^ 2 = 1 := by
      rw [div_pow, sq_abs, div_self (pow_ne_zero 2 (hc j))]
    have hc_j : defCosL2 j = (|c j| / c j) • halfLineH2ValueL (halfLineExpCosH2 γ hγ) := by
      change tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc) j = _
      rw [tricrystalH2ToL2CLM_apply]
      change halfLineH2ValueL ((|c j| / c j) • halfLineExpCosH2 γ hγ) = _
      rw [map_smul]
    have hs_j : defSinL2 j = (|c j| / c j) • halfLineH2ValueL (halfLineExpSinH2 γ hγ) := by
      change tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc) j = _
      rw [tricrystalH2ToL2CLM_apply]
      change halfLineH2ValueL ((|c j| / c j) • halfLineExpSinH2 γ hγ) = _
      rw [map_smul]
    rw [hc_j, hs_j, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, hsgn_sq,
      one_mul, one_mul, norm_sq_halfLineExpCos_sub_sin hγ]
    exact inv_pos.mpr (by positivity)
  have him_pos : 0 < (⟪tricrystalPhiPlus c hc, tricrystalPhiMinus c hc⟫_ℂ).im := by
    have hplus_re : (tricrystalPhiPlus c hc).ofLp.re = defCosL2 + defSinL2 := by
      change tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc) = _
      rw [map_add]
    have hplus_im : (tricrystalPhiPlus c hc).ofLp.im = defSinL2 - defCosL2 := by
      change tricrystalH2ToL2CLM (tricrystalDefSinH2 c hc - tricrystalDefCosH2 c hc) = _
      rw [map_sub]
    have hminus_re : (tricrystalPhiMinus c hc).ofLp.re = defCosL2 + defSinL2 := by
      change tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc) = _
      rw [map_add]
    have hminus_im : (tricrystalPhiMinus c hc).ofLp.im = -(defSinL2 - defCosL2) := by
      change tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc - tricrystalDefSinH2 c hc) = _
      rw [map_sub]; abel
    have hinner_val : ⟪defSinL2 - defCosL2, defCosL2 + defSinL2⟫_ℝ =
        ‖defSinL2‖ ^ 2 - ‖defCosL2‖ ^ 2 := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm defSinL2 defCosL2]
      ring
    rw [WithLp.complexification_im_inner, hplus_re, hplus_im, hminus_re, hminus_im,
      inner_neg_right, real_inner_comm (defSinL2 - defCosL2) (defCosL2 + defSinL2),
      hinner_val]
    linarith
  intro h0
  rw [h0, Complex.zero_im] at him_pos
  exact lt_irrefl 0 him_pos

/-! ### 4. Erratum #1: Counterexample (`T_∞`) and Sharp Complete Classification -/

/-- **Erratum #1 (Counterexample to Proposition `\ref{T}`)**: the uncoupled Neumann operator
`T_∞` (`tricrystalLaplacianNeumann c`) is a self-adjoint extension of `T` that does not belong to
the `ℝ`-indexed family `{T_λ : λ ∈ ℝ}` (either over `ℝ` or after complexification). -/
theorem tricrystalLaplacianNeumann_isSelfAdjoint_extension_and_ne_all_ext (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) :
    tricrystalLaplacian c ≤ tricrystalLaplacianNeumann c ∧
      IsSelfAdjoint (tricrystalLaplacianNeumann c) ∧
      (∀ lam : ℝ, tricrystalLaplacianNeumann c ≠ tricrystalLaplacianExt c lam) ∧
      (∀ lam : ℝ, (tricrystalLaplacianNeumann c).complexifyL2 ≠
        (tricrystalLaplacianExt c lam).complexifyL2) := by
  have hne : ∀ lam : ℝ, tricrystalLaplacianNeumann c ≠ tricrystalLaplacianExt c lam := by
    intro lam heq
    let a := tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc
    have ha_neu : InTricrystalNeumannDom c a := fun j ↦ by
      dsimp only [a]; rw [PiLp.add_apply, TauCeti.Wkp.halfLineH2Deriv_add, mul_add,
        (tricrystalDef_boundary c hc j).2.2.1, (tricrystalDef_boundary c hc j).2.2.2,
        neg_add_cancel]
    have ha_mem : tricrystalH2ToL2CLM a ∈ tricrystalDeltaPrimeDom c lam := by
      rw [← tricrystalLaplacianExt_domain, ← heq, tricrystalLaplacianNeumann_domain]
      exact (mem_tricrystalNeumannDom_iff c _).mpr ⟨a, ha_neu, rfl⟩
    obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp ha_mem
    obtain rfl := injective_tricrystalH2ToL2CLM hu_eq
    have hsum := hu.2.2; rw [ha_neu 0, mul_zero] at hsum
    have hpos : 0 < ∑ j : Fin 3, |c j| :=
      Finset.sum_pos (fun j _ ↦ abs_pos.mpr (hc j)) Finset.univ_nonempty
    have hval : ∑ j : Fin 3, c j * halfLineH2Val (a j) 0 = ∑ j : Fin 3, |c j| :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [a]; rw [PiLp.add_apply, TauCeti.Wkp.halfLineH2Val_add, mul_add,
          (tricrystalDef_boundary c hc j).1, (tricrystalDef_boundary c hc j).2.1, add_zero]
    linarith
  exact ⟨tricrystalLaplacian_le_neumann c, isSelfAdjoint_tricrystalLaplacianNeumann c hc, hne,
    fun lam hC ↦ hne lam (LinearPMap.complexifyL2_injective hC)⟩

/-- **Erratum #1 (Sharp Complete Classification on `L²(Y; ℂ)`)**: a partial linear map `B` on
`L²(Y; ℂ)` is a self-adjoint extension of `T_ℂ` if and only if `B = (T_∞)_ℂ` (corresponding to
`θ = 0` in von Neumann's `U(1)` parametrization) or `B = (T_λ)_ℂ` for some `λ ∈ ℝ` (corresponding
to `θ ∈ (0, 2π)`). -/
theorem tricrystalLaplacian_selfAdjoint_extensions_classification (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) (B : TricrystalL2C →ₗ.[ℂ] TricrystalL2C) :
    ((tricrystalLaplacian c).complexifyL2 ≤ B ∧ IsSelfAdjoint B) ↔
      B = (tricrystalLaplacianNeumann c).complexifyL2 ∨
        ∃ lam : ℝ, B = (tricrystalLaplacianExt c lam).complexifyL2 := by
  constructor
  · rintro ⟨hle, hB⟩
    have hd := dense_tricrystalLaplacian_complexifyL2 c
    obtain ⟨θ, ⟨hθ_mem, hB_eq⟩, _⟩ :=
      LinearPMap.existsUnique_theta_deficiencyExtension_eq_of_isSelfAdjoint hd
        (isFormalAdjoint_tricrystalLaplacian c).complexifyL2
        (isClosed_tricrystalLaplacian_complexifyL2 c hc)
        (deficiencyIndexPlus_tricrystalLaplacian_eq_one c hc)
        (deficiencyIndexMinus_tricrystalLaplacian_eq_one c hc)
        (tricrystalPhiPlus_mem_deficiencyPlus c hc) (tricrystalPhiMinus_mem_deficiencyMinus c hc)
        (tricrystalPhiPlus_ne_zero c hc) (norm_tricrystalPhiPlus_eq_norm_tricrystalPhiMinus c hc)
        hle hB
    let a := tricrystalDefCosH2 c hc + tricrystalDefSinH2 c hc
    let b := tricrystalDefSinH2 c hc - tricrystalDefCosH2 c hc
    let wθ : TricrystalH2 := Real.cos (θ / 2) • a + Real.sin (θ / 2) • b
    have hgen_eq : tricrystalPhiPlus c hc + Complex.exp ((θ : ℂ) * Complex.I) •
          tricrystalPhiMinus c hc =
        ((2 : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) •
          WithLp.toLp 2 (Complexification.ofReal (tricrystalH2ToL2CLM wθ)) := by
      have hneg_b : tricrystalH2ToL2CLM (tricrystalDefCosH2 c hc - tricrystalDefSinH2 c hc) =
          -tricrystalH2ToL2CLM b := by dsimp only [b]; rw [← map_neg]; congr 1; abel
      have h2θ : 2 * (θ / 2) = θ := by ring
      have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        have h := Real.cos_two_mul (θ / 2); rwa [h2θ] at h
      have hsin_id : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have h := Real.sin_two_mul (θ / 2); rwa [h2θ] at h
      have hcos_id : 1 + Real.cos θ = 2 * Real.cos (θ / 2) * Real.cos (θ / 2) := by nlinarith
      have h1mcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) * Real.sin (θ / 2) := by
        nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
      have hwθ_l2 : tricrystalH2ToL2CLM wθ =
          Real.cos (θ / 2) • tricrystalH2ToL2CLM a + Real.sin (θ / 2) • tricrystalH2ToL2CLM b := by
        dsimp only [wθ]; rw [map_add, map_smul, map_smul]
      apply WithLp.ofLp_injective 2; apply Complexification.ext
      · simp only [tricrystalPhiPlus, tricrystalPhiMinus, WithLp.ofLp_add, Complexification.add_re,
          WithLp.ofLp_smul, Complexification.smul_re, Complexification.ofReal_re,
          Complexification.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, smul_zero,
          hneg_b, smul_neg, sub_neg_eq_add]
        rw [hwθ_l2, smul_add, smul_smul, smul_smul]
        change tricrystalH2ToL2CLM a + (Real.cos θ • tricrystalH2ToL2CLM a +
            Real.sin θ • tricrystalH2ToL2CLM b) =
          (2 * Real.cos (θ / 2) * Real.cos (θ / 2)) • tricrystalH2ToL2CLM a +
            (2 * Real.cos (θ / 2) * Real.sin (θ / 2)) • tricrystalH2ToL2CLM b
        rw [← hcos_id, mul_right_comm (2 : ℝ), ← hsin_id, add_smul, one_smul]; abel
      · simp only [tricrystalPhiPlus, tricrystalPhiMinus, WithLp.ofLp_add, Complexification.add_im,
          WithLp.ofLp_smul, Complexification.smul_im, Complexification.ofReal_re,
          Complexification.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, smul_zero,
          hneg_b, smul_neg]
        rw [hwθ_l2, smul_add, smul_smul, smul_smul]
        change tricrystalH2ToL2CLM b + (Real.sin θ • tricrystalH2ToL2CLM a +
            -(Real.cos θ • tricrystalH2ToL2CLM b)) =
          (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) • tricrystalH2ToL2CLM a +
            (2 * Real.sin (θ / 2) * Real.sin (θ / 2)) • tricrystalH2ToL2CLM b
        rw [← hsin_id, ← h1mcos, sub_smul, one_smul]; abel
    have hB_eq_of_mem : ∀ {E : TricrystalL2C →ₗ.[ℂ] TricrystalL2C},
        (tricrystalLaplacian c).complexifyL2 ≤ E → IsSelfAdjoint E →
        tricrystalPhiPlus c hc + Complex.exp ((θ : ℂ) * Complex.I) •
          tricrystalPhiMinus c hc ∈ E.domain → B = E := fun {E} hTE hE hmemE ↦ by
      have hE_le_adj : E ≤ (tricrystalLaplacian c).complexifyL2† :=
        (LinearPMap.isSelfAdjoint_def.mp hE).symm.le.trans (LinearPMap.adjoint_antitone hd hTE)
      refine hB.eq_of_le hE (hB_eq ▸ ⟨fun u hu ↦ ?_, fun x y hxy ↦ ?_⟩)
      · obtain ⟨x₀, zeta, rfl⟩ := (LinearPMap.mem_deficiencyExtensionDomain_iff _ _ _ _ _).mp hu.1
        exact E.domain.add_mem (hTE.1 x₀.2) (E.domain.smul_mem zeta hmemE)
      · rw [hE_le_adj.2 (x := y) (y := ⟨(y : TricrystalL2C), hE_le_adj.1 y.2⟩) rfl]
        exact congrArg ((tricrystalLaplacian c).complexifyL2†) (Subtype.ext hxy)
    rcases hθ_mem.1.eq_or_lt with rfl | hθ_pos
    · left
      have hw0_neu : InTricrystalNeumannDom c wθ := fun j ↦ by
        dsimp only [wθ, a]
        rw [zero_div, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, PiLp.add_apply,
          TauCeti.Wkp.halfLineH2Deriv_add, mul_add, (tricrystalDef_boundary c hc j).2.2.1,
          (tricrystalDef_boundary c hc j).2.2.2, neg_add_cancel]
      refine hB_eq_of_mem (le_complexifyL2 (tricrystalLaplacian_le_neumann c))
        (isSelfAdjoint_tricrystalLaplacianNeumann_complexifyL2 c hc) ?_
      rw [hgen_eq]
      exact (tricrystalLaplacianNeumann c).complexifyL2.domain.smul_mem _
        (ofReal_mem_complexifyL2_domain ((tricrystalLaplacianNeumann_domain c).symm ▸
          (mem_tricrystalNeumannDom_iff c _).mpr ⟨wθ, hw0_neu, rfl⟩))
    · right
      have hsin_pos : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ_mem.2])
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      let lam : ℝ := (Real.cos (θ / 2) - Real.sin (θ / 2)) * (∑ j : Fin 3, |c j|) /
        (Real.sqrt 2 * Real.sin (θ / 2))
      have hw_deriv : ∀ j : Fin 3, c j * halfLineH2Deriv (wθ j) 0 =
          Real.sqrt 2 * Real.sin (θ / 2) := fun j ↦ by
        dsimp only [wθ, a, b]
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
          TauCeti.Wkp.halfLineH2Deriv_add, TauCeti.Wkp.halfLineH2Deriv_smul,
          TauCeti.Wkp.halfLineH2Deriv_smul, TauCeti.Wkp.halfLineH2Deriv_add,
          TauCeti.Wkp.halfLineH2Deriv_sub, mul_add, mul_left_comm (c j), mul_left_comm (c j),
          mul_add, mul_sub, (tricrystalDef_boundary c hc j).2.2.1,
          (tricrystalDef_boundary c hc j).2.2.2]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        field_simp [hs2_pos.ne']; nlinarith [hsq2]
      have hw_dom : InTricrystalDeltaPrimeDom c lam wθ := by
        refine ⟨(hw_deriv 0).trans (hw_deriv 1).symm, (hw_deriv 1).trans (hw_deriv 2).symm, ?_⟩
        have hterm : ∀ j : Fin 3, c j * halfLineH2Val (wθ j) 0 =
            (Real.cos (θ / 2) - Real.sin (θ / 2)) * |c j| := fun j ↦ by
          dsimp only [wθ, a, b]
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
            TauCeti.Wkp.halfLineH2Val_add, TauCeti.Wkp.halfLineH2Val_smul,
            TauCeti.Wkp.halfLineH2Val_smul, TauCeti.Wkp.halfLineH2Val_add,
            TauCeti.Wkp.halfLineH2Val_sub, mul_add, mul_left_comm (c j), mul_left_comm (c j),
            mul_add, mul_sub, (tricrystalDef_boundary c hc j).1,
            (tricrystalDef_boundary c hc j).2.1]; ring
        simp_rw [hterm, ← Finset.mul_sum, hw_deriv 0]
        exact (div_mul_cancel₀ _ (mul_pos hs2_pos hsin_pos).ne').symm
      refine ⟨lam, hB_eq_of_mem (le_complexifyL2 (tricrystalLaplacian_le_ext c lam))
        (isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c hc lam) ?_⟩
      rw [hgen_eq]
      exact (tricrystalLaplacianExt c lam).complexifyL2.domain.smul_mem _
        (ofReal_mem_complexifyL2_domain ((tricrystalLaplacianExt_domain c lam).symm ▸
          (mem_tricrystalDeltaPrimeDom_iff c lam _).mpr ⟨wθ, hw_dom, rfl⟩))
  · rintro (rfl | ⟨lam, rfl⟩)
    · exact ⟨le_complexifyL2 (tricrystalLaplacian_le_neumann c),
        isSelfAdjoint_tricrystalLaplacianNeumann_complexifyL2 c hc⟩
    · exact ⟨le_complexifyL2 (tricrystalLaplacian_le_ext c lam),
        isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c hc lam⟩

/-- **Erratum #1 (Sharp Complete Classification on `L²(Y)`)**: a real partial linear map `B` on
`L²(Y)` is a self-adjoint extension of `T` if and only if `B = T_∞` or `B = T_λ` for some `λ ∈ ℝ`.
-/
theorem tricrystalLaplacian_real_selfAdjoint_extensions_classification (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) (B : TricrystalL2 →ₗ.[ℝ] TricrystalL2) :
    (tricrystalLaplacian c ≤ B ∧ IsSelfAdjoint B) ↔
      B = tricrystalLaplacianNeumann c ∨ ∃ lam : ℝ, B = tricrystalLaplacianExt c lam := by
  constructor
  · rintro ⟨hle, hB⟩
    rcases (tricrystalLaplacian_selfAdjoint_extensions_classification c hc B.complexifyL2).mp
        ⟨le_complexifyL2 hle, (LinearPMap.isSelfAdjoint_complexifyL2_iff B).mpr hB⟩ with
      hneu | ⟨lam, hlam⟩
    · exact Or.inl (LinearPMap.complexifyL2_injective hneu)
    · exact Or.inr ⟨lam, LinearPMap.complexifyL2_injective hlam⟩
  · rintro (rfl | ⟨lam, rfl⟩)
    · exact ⟨tricrystalLaplacian_le_neumann c, isSelfAdjoint_tricrystalLaplacianNeumann c hc⟩
    · exact ⟨tricrystalLaplacian_le_ext c lam, isSelfAdjoint_tricrystalLaplacianExt c hc lam⟩

/-- **Erratum #1 (Quantified disproof of `Proposition \ref{T}` over `ℝ`)**: the claim that every
real self-adjoint extension `B` of `T` has the form `T_λ` for some `λ ∈ ℝ` under `∀ j, 0 < c j`
is false (witnessed by `c = ![1, 2, 3]` and `B = tricrystalLaplacianNeumann c`). -/
theorem proposition_T_classification_disproof :
    ¬ (∀ (c : Fin 3 → ℝ), (∀ j, 0 < c j) →
      ∀ B : TricrystalL2 →ₗ.[ℝ] TricrystalL2,
        tricrystalLaplacian c ≤ B → IsSelfAdjoint B →
        ∃ lam : ℝ, B = tricrystalLaplacianExt c lam) := by
  intro hall
  let c : Fin 3 → ℝ := ![1, 2, 3]
  have hc : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ by
    fin_cases j <;> norm_num [c]
  have hc_pos : ∀ j : Fin 3, 0 < c j := fun j ↦ by
    fin_cases j <;> norm_num [c]
  obtain ⟨hle, hSA, hne, _⟩ :=
    tricrystalLaplacianNeumann_isSelfAdjoint_extension_and_ne_all_ext c hc
  obtain ⟨lam, hlam⟩ := hall c hc_pos (tricrystalLaplacianNeumann c) hle hSA
  exact hne lam hlam

/-- **Erratum #1 (Quantified disproof of `Proposition \ref{T}` over `ℂ`)**: the claim that every
complex self-adjoint extension `B` of `T_ℂ` has the form `(T_λ)_ℂ` for some `λ ∈ ℝ` under
`∀ j, 0 < c j` is false (witnessed by `c = ![1, 2, 3]` and
`B = (tricrystalLaplacianNeumann c).complexifyL2`). -/
theorem proposition_T_complex_classification_disproof :
    ¬ (∀ (c : Fin 3 → ℝ), (∀ j, 0 < c j) →
      ∀ B : TricrystalL2C →ₗ.[ℂ] TricrystalL2C,
        (tricrystalLaplacian c).complexifyL2 ≤ B → IsSelfAdjoint B →
        ∃ lam : ℝ, B = (tricrystalLaplacianExt c lam).complexifyL2) := by
  intro hall
  let c : Fin 3 → ℝ := ![1, 2, 3]
  have hc : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ by
    fin_cases j <;> norm_num [c]
  have hc_pos : ∀ j : Fin 3, 0 < c j := fun j ↦ by
    fin_cases j <;> norm_num [c]
  obtain ⟨hle, hSA, _, hneC⟩ :=
    tricrystalLaplacianNeumann_isSelfAdjoint_extension_and_ne_all_ext c hc
  obtain ⟨lam, hlam⟩ := hall c hc_pos (tricrystalLaplacianNeumann c).complexifyL2
    (le_complexifyL2 hle) (isSelfAdjoint_tricrystalLaplacianNeumann_complexifyL2 c hc)
  exact hneC lam hlam

/-- Non-degenerate standing-hypothesis witness for `Proposition \ref{T}` and Erratum #1 on
`c = ![1, 2, 3]`, exhibiting both the omitted Neumann extension `T_∞` and a δ'-extension
`T_{-1}`. -/
theorem proposition_T_classification_nonempty_witness :
    let c : Fin 3 → ℝ := ![1, 2, 3]
    (∀ j : Fin 3, 0 < c j) ∧
      tricrystalLaplacian c ≤ tricrystalLaplacianNeumann c ∧
      IsSelfAdjoint (tricrystalLaplacianNeumann c) ∧
      (∀ lam : ℝ, tricrystalLaplacianNeumann c ≠ tricrystalLaplacianExt c lam) ∧
      tricrystalLaplacian c ≤ tricrystalLaplacianExt c (-1) ∧
      IsSelfAdjoint (tricrystalLaplacianExt c (-1)) := by
  let c : Fin 3 → ℝ := ![1, 2, 3]
  have hc_pos : ∀ j : Fin 3, 0 < c j := fun j ↦ by
    fin_cases j <;> norm_num [c]
  have hc : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ (hc_pos j).ne'
  obtain ⟨hle_neu, hSA_neu, hne_neu, _⟩ :=
    tricrystalLaplacianNeumann_isSelfAdjoint_extension_and_ne_all_ext c hc
  exact ⟨hc_pos, hle_neu, hSA_neu, hne_neu, tricrystalLaplacian_le_ext c (-1),
    isSelfAdjoint_tricrystalLaplacianExt c hc (-1)⟩

end Papers.arxiv_2104_09911

end
