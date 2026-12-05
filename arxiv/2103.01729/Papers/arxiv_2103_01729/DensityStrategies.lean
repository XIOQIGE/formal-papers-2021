module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Mančinska, Jitendra Prakash,
   Christopher Schafhauser, "Constant-sized robust self-tests for states and measurements of
   unbounded dimension", arXiv:2103.01729 (v1), https://arxiv.org/abs/2103.01729. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01729.RobustSelfTesting

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Density-Matrix Quantum Strategies and Purification (`§7`)

Formalizes general finite-dimensional bipartite density-matrix quantum strategies
(`DensityQuantumStrategy`), their pure-state embedding (`ofPure`), purification equivalence for
induced correlations (`exists_pure_strategy_correlation_eq`), non-degeneracy witnesses, and the
shared synchronous spectral-projection estimates used for density-matrix self-testing and
correlation extremality in Section 7 of Laura Mančinska, Jitendra Prakash, and Christopher
Schafhauser, *"Constant-sized robust self-tests for states and measurements of unbounded dimension"*
(`arXiv:2103.01729v1`).

## Main declarations

- `Papers.«arxiv-2103.01729».DensityQuantumStrategy`,
  `Papers.«arxiv-2103.01729».DensityQuantumStrategy.correlation`,
  `Papers.«arxiv-2103.01729».DensityQuantumStrategy.ofPure`,
  `Papers.«arxiv-2103.01729».DensityQuantumStrategy.exists_pure_strategy_correlation_eq`,
  `Papers.«arxiv-2103.01729».DensityQuantumStrategy.correlation_mem_quantumCorrelations`:
  mixed-state strategies and purification (`§7`, L878–880).
- `Papers.«arxiv-2103.01729».densityQuantumStrategy_canonical_witness`,
  `Papers.«arxiv-2103.01729».densityQuantumStrategy_mixed_witness`: non-degeneracy witnesses.
- `Papers.«arxiv-2103.01729».norm_sq_sum_measA_sub_smul_one_of_sync`,
  `Papers.«arxiv-2103.01729».tensor_canonicalOp_exp_le_and_factor`: shared synchronous and
  canonical tensor-operator spectral-gap factorization estimates (`§7`, L884–886).

## Source correspondence

`Self-testing_v17_arxiv_v1.tex` (`arXiv:2103.01729v1`),
Section 7 (L878–886).
-/

public noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2103_01729

open InnerProductSpace CStarAlgebra

local notation "ℂ^[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "idCLM[" d "]" => (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
local notation "Corr[" nA ", " nB ", " kA ", " kB "]" =>
  CStarAlgebra.BipartiteCorrelation (Fin nA) (Fin nB) (Fin kA) (Fin kB)
local notation "tpL" => TensorProduct.mapL
local notation "eFun[" d "]" => EuclideanSpace.basisFun (Fin d) ℂ

section PrivateHelpers

private lemma tpL_sub_left {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (A₁ A₂ : HA →L[ℂ] HA) (B : HB →L[ℂ] HB) :
    tpL (A₁ - A₂) B = tpL A₁ B - tpL A₂ B := ContinuousLinearMap.ext fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.sub_tmul]
  | add _ _ h₁ h₂ => simp only [map_add, sub_apply, h₁, h₂]

private lemma tpL_sum_left {ι HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (s : Finset ι) (A : ι → HA →L[ℂ] HA)
    (B : HB →L[ℂ] HB) : tpL (∑ i ∈ s, A i) B = ∑ i ∈ s, tpL (A i) B := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, TensorProduct.mapL_add_left, ih]

private lemma tpL_one_one {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] :
    tpL (1 : HA →L[ℂ] HA) (1 : HB →L[ℂ] HB) = 1 := TensorProduct.mapL_id_id

private lemma tp_inner_smul_right {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (x y : H₁ ⊗[ℂ] H₂) (c : ℂ) : ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ := inner_smul_right x y c

private lemma tp_inner_smul_left {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (x y : H₁ ⊗[ℂ] H₂) (c : ℂ) : ⟪c • x, y⟫_ℂ = starRingEnd ℂ c * ⟪x, y⟫_ℂ := inner_smul_left x y c

private lemma tp_inner_self {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (x : H₁ ⊗[ℂ] H₂) :
    ⟪x, x⟫_ℂ = (‖x‖ ^ 2 : ℂ) := by convert inner_self_eq_norm_sq_to_K x

private lemma tp_sum_inner {ι H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (s : Finset ι) (f : ι → H₁ ⊗[ℂ] H₂)
    (y : H₁ ⊗[ℂ] H₂) : ⟪∑ i ∈ s, f i, y⟫_ℂ = ∑ i ∈ s, ⟪f i, y⟫_ℂ := sum_inner s f y

private lemma tp_inner_sum {ι H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (s : Finset ι) (x : H₁ ⊗[ℂ] H₂)
    (f : ι → H₁ ⊗[ℂ] H₂) : ⟪x, ∑ i ∈ s, f i⟫_ℂ = ∑ i ∈ s, ⟪x, f i⟫_ℂ := inner_sum s f x

private lemma linearIsometryEquiv_adjoint_eq_symm {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (e : H₁ ≃ₗᵢ[ℂ] H₂) :
    e.toLinearIsometry.toContinuousLinearMap.adjoint =
      e.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]; change ⟪e x, y⟫_ℂ = ⟪x, e.symm y⟫_ℂ
  rw [← e.inner_map_map x (e.symm y), e.apply_symm_apply]

private lemma inner_map_re_of_norm_sub {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (f : E → E') (hsub : ∀ a b, f (a - b) = f a - f b) (hnorm : ∀ a, ‖f a‖ = ‖a‖)
    (x y : E) : (⟪f x, f y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
  have h1 := norm_sub_sq (𝕜 := ℂ) x y; have h2 := norm_sub_sq (𝕜 := ℂ) (f x) (f y)
  rw [← hsub, hnorm, hnorm, hnorm, RCLike.re_to_complex] at h2
  rw [RCLike.re_to_complex] at h1; linarith

private lemma trace_rankOne_comp_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (T : H →L[ℂ] H) (ψ : H) :
    LinearMap.trace ℂ H (T.toLinearMap.comp (rankOne ℂ ψ ψ).toLinearMap) = ⟪ψ, T ψ⟫_ℂ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let b := stdOrthonormalBasis ℂ H; rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ k : Fin (Module.finrank ℂ H),
      ⟪b k, (T.toLinearMap.comp (rankOne ℂ ψ ψ).toLinearMap) (b k)⟫_ℂ =
        ⟪⟪b k, ψ⟫_ℂ • b k, T ψ⟫_ℂ := fun k ↦ by
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, rankOne_apply, map_smul]
    rw [inner_smul_right, inner_smul_left, ← inner_conj_symm ψ (b k)]
  simp_rw [hterm]; rw [← sum_inner, b.sum_repr' ψ]

private lemma trace_rankOne_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ψ : H) :
    LinearMap.trace ℂ H (rankOne ℂ ψ ψ).toLinearMap = (‖ψ‖ ^ 2 : ℂ) := by
  have h := trace_rankOne_comp_clm (1 : H →L[ℂ] H) ψ
  rw [show ((1 : H →L[ℂ] H).toLinearMap).comp (rankOne ℂ ψ ψ).toLinearMap =
      (rankOne ℂ ψ ψ).toLinearMap from by ext; simp, one_apply_eq_self] at h
  rw [h, inner_self_eq_norm_sq_to_K]; norm_cast

end PrivateHelpers

section DensityStrategies

/-- General bipartite finite-dimensional quantum strategy with a mixed density-operator state
`ρ : (ℂ^[dimA] ⊗[ℂ] ℂ^[dimB]) →L[ℂ] (ℂ^[dimA] ⊗[ℂ] ℂ^[dimB])` (`§7`, L878–880). -/
structure DensityQuantumStrategy (nA nB kA kB : ℕ) where
  /-- Local Hilbert-space dimension for Alice. -/
  dimA : ℕ
  /-- Local Hilbert-space dimension for Bob. -/
  dimB : ℕ
  /-- Shared bipartite density operator `ρ` on `ℂ^{dimA} ⊗ ℂ^{dimB}`. -/
  density : (ℂ^[dimA] ⊗[ℂ] ℂ^[dimB]) →L[ℂ] (ℂ^[dimA] ⊗[ℂ] ℂ^[dimB])
  /-- Positivity `ρ ≥ 0` of the density operator. -/
  isPositive_density : density.IsPositive
  /-- Unit-trace normalization `tr(ρ) = 1`. -/
  trace_density : LinearMap.trace ℂ (ℂ^[dimA] ⊗[ℂ] ℂ^[dimB]) density.toLinearMap = 1
  /-- Alice's POVM operators `E_{v, i}` on `ℂ^{dimA}`. -/
  measA : Fin nA → Fin kA → (ℂ^[dimA] →L[ℂ] ℂ^[dimA])
  /-- Bob's POVM operators `F_{w, j}` on `ℂ^{dimB}`. -/
  measB : Fin nB → Fin kB → (ℂ^[dimB] →L[ℂ] ℂ^[dimB])
  /-- Positivity of Alice's POVM elements. -/
  isPositive_measA : ∀ v i, (measA v i).IsPositive
  /-- Positivity of Bob's POVM elements. -/
  isPositive_measB : ∀ w j, (measB w j).IsPositive
  /-- Completeness `∑_i E_{v, i} = I` of Alice's POVMs. -/
  sum_measA : ∀ v, ∑ i : Fin kA, measA v i = 1
  /-- Completeness `∑_j F_{w, j} = I` of Bob's POVMs. -/
  sum_measB : ∀ w, ∑ j : Fin kB, measB w j = 1

namespace DensityQuantumStrategy

variable {nA nB kA kB : ℕ} (S : DensityQuantumStrategy nA nB kA kB)

/-- Bipartite quantum correlation `p(i, j | v, w) = Re tr((E_{v,i} ⊗ F_{w,j}) ρ)` induced by a
density-matrix strategy `S`. -/
def correlation : Corr[nA, nB, kA, kB] :=
  fun v w i j ↦ (LinearMap.trace ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])
    (((tpL (S.measA v i) (S.measB w j)).toLinearMap).comp S.density.toLinearMap)).re

theorem correlation_def : S.correlation = fun v w i j ↦
    (LinearMap.trace ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])
      (((tpL (S.measA v i) (S.measB w j)).toLinearMap).comp S.density.toLinearMap)).re := by rfl

@[simp, grind =] theorem correlation_apply (v : Fin nA) (w : Fin nB) (i : Fin kA) (j : Fin kB) :
    S.correlation v w i j = (LinearMap.trace ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])
      (((tpL (S.measA v i) (S.measB w j)).toLinearMap).comp S.density.toLinearMap)).re := by rfl

/-- Pure-state strategies embed into `DensityQuantumStrategy` via `ρ = |ψ⟩⟨ψ|`. -/
def ofPure (S : QuantumStrategy nA nB kA kB) : DensityQuantumStrategy nA nB kA kB where
  dimA := S.dimA; dimB := S.dimB; density := rankOne ℂ S.state S.state
  isPositive_density := isPositive_rankOne_self S.state
  trace_density := by rw [trace_rankOne_eq_norm_sq, S.norm_state]; norm_num
  measA := S.measA; measB := S.measB
  isPositive_measA := S.isPositive_measA; isPositive_measB := S.isPositive_measB
  sum_measA := S.sum_measA; sum_measB := S.sum_measB

@[simp] theorem ofPure_dimA (S : QuantumStrategy nA nB kA kB) : (ofPure S).dimA = S.dimA := by rfl
@[simp] theorem ofPure_dimB (S : QuantumStrategy nA nB kA kB) : (ofPure S).dimB = S.dimB := by rfl

/-- Embedding a pure-state strategy via `ofPure` preserves its correlation. -/
theorem ofPure_correlation (S : QuantumStrategy nA nB kA kB) :
    (ofPure S).correlation = S.correlation := by
  ext v w i j; rw [correlation_apply, QuantumStrategy.correlation_apply]
  change (LinearMap.trace ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])
    (((tpL (S.measA v i) (S.measB w j)).toLinearMap).comp
      (rankOne ℂ S.state S.state).toLinearMap)).re = _
  rw [trace_rankOne_comp_clm]

/-- **Purification (`§7`, L880)**: every correlation induced by a `DensityQuantumStrategy` is
also realized by a pure-state `QuantumStrategy`. -/
theorem exists_pure_strategy_correlation_eq :
    ∃ S' : QuantumStrategy nA nB kA kB, S'.correlation = S.correlation := by
  let H_AB := ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB]; let N := Module.finrank ℂ H_AB
  let b := S.isPositive_density.isSymmetric.eigenvectorBasis rfl
  let μ := S.isPositive_density.isSymmetric.eigenvalues rfl
  have hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k :=
    S.isPositive_density.isSymmetric.apply_eigenvectorBasis rfl
  have hμ_nn : ∀ k, 0 ≤ μ k := S.isPositive_density.toLinearMap.nonneg_eigenvalues rfl
  let ψ₀ : H_AB ⊗[ℂ] ℂ^[N] := ∑ k : Fin N, (Real.sqrt (μ k) : ℂ) • (b k ⊗ₜ[ℂ] eFun[N] k)
  have hψ₀_exp : ∀ T : H_AB →L[ℂ] H_AB, ⟪ψ₀, tpL T idCLM[N] ψ₀⟫_ℂ =
      LinearMap.trace ℂ H_AB (T.toLinearMap.comp S.density.toLinearMap) := fun T ↦ by
    have htr : LinearMap.trace ℂ H_AB (T.toLinearMap.comp S.density.toLinearMap) =
        ∑ k : Fin N, (μ k : ℂ) * ⟪b k, T (b k)⟫_ℂ := by
      rw [LinearMap.trace_eq_sum_inner _ b]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪b k, T (S.density (b k))⟫_ℂ = _; rw [hb k, map_smul, tp_inner_smul_right]
    rw [htr]; dsimp only [ψ₀]; rw [map_sum, tp_sum_inner]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tp_inner_smul_left, Complex.conj_ofReal, tp_inner_sum]
    have hterm : ∀ l : Fin N, ⟪b k ⊗ₜ[ℂ] eFun[N] k,
        tpL T idCLM[N] ((Real.sqrt (μ l) : ℂ) • (b l ⊗ₜ[ℂ] eFun[N] l))⟫_ℂ =
        if l = k then (Real.sqrt (μ k) : ℂ) * ⟪b k, T (b k)⟫_ℂ else 0 := fun l ↦ by
      rw [map_smul, tp_inner_smul_right, TensorProduct.mapL_tmul, one_apply_eq_self,
        TensorProduct.inner_tmul, orthonormal_iff_ite.mp (eFun[N]).orthonormal k l]
      by_cases h : l = k
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ_nn k)]
  let Φ : H_AB ⊗[ℂ] ℂ^[N] ≃ₗᵢ[ℂ] ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB * N] :=
    (TensorProduct.assocIsometry ℂ ℂ^[S.dimA] ℂ^[S.dimB] ℂ^[N]).trans
      ((tensorEuclideanEquiv S.dimB N).lTensor ℂ^[S.dimA])
  let ψ' : ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB * N] := Φ ψ₀
  have hψ'_norm : ‖ψ'‖ = 1 := by
    have h1 := hψ₀_exp 1
    rw [tpL_one_one, one_apply_eq_self, show ((1 : H_AB →L[ℂ] H_AB).toLinearMap).comp
        S.density.toLinearMap = S.density.toLinearMap from by ext; simp, S.trace_density,
      tp_inner_self] at h1
    have hsq : ‖ψ₀‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
    rw [show ‖ψ'‖ = ‖ψ₀‖ from Φ.norm_map ψ₀]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψ₀])
  let eBN := tensorEuclideanEquiv S.dimB N
  let F' : Fin nB → Fin kB → ℂ^[S.dimB * N] →L[ℂ] ℂ^[S.dimB * N] := fun w j ↦
    eBN.toLinearIsometry.toContinuousLinearMap ∘L
      tpL (S.measB w j) idCLM[N] ∘L eBN.symm.toLinearIsometry.toContinuousLinearMap
  have hF'_sum : ∀ w, ∑ j : Fin kB, F' w j = 1 := fun w ↦ ContinuousLinearMap.ext fun y ↦ by
    have h := congrArg (fun T : ℂ^[S.dimB] →L[ℂ] ℂ^[S.dimB] ↦
      eBN (tpL T idCLM[N] (eBN.symm y))) (S.sum_measB w)
    rw [tpL_one_one, one_apply_eq_self, eBN.apply_symm_apply, tpL_sum_left,
      sum_apply, map_sum] at h
    simpa [F', sum_apply, ContinuousLinearMap.comp_apply] using h
  have hF'_pos : ∀ w j, (F' w j).IsPositive := fun w j ↦ by
    have hB0 := S.isPositive_measB w j
    have hB1 : (1 - S.measB w j).IsPositive := by
      have hsub : (1 : ℂ^[S.dimB] →L[ℂ] ℂ^[S.dimB]) - S.measB w j =
          ∑ j' ∈ Finset.univ.erase j, S.measB w j' := by
        rw [← S.sum_measB w, ← Finset.add_sum_erase Finset.univ (S.measB w) (Finset.mem_univ j),
          add_sub_cancel_left]
      exact hsub ▸ ContinuousLinearMap.isPositive_sum _ fun j' _ ↦ S.isPositive_measB w j'
    have hpos_tp : (tpL (S.measB w j) idCLM[N]).IsPositive := by
      rw [ContinuousLinearMap.isPositive_iff_complex]; intro z
      have hre := (tensorL_isPositive_estimates hB0 hB1 ContinuousLinearMap.isPositive_one
        (by simp) z).1
      have hadj : (tpL (S.measB w j) idCLM[N]).adjoint = tpL (S.measB w j) idCLM[N] := by
        rw [TensorProduct.adjoint_mapL, ← ContinuousLinearMap.star_eq_adjoint,
          hB0.isSelfAdjoint.star_eq, ContinuousLinearMap.adjoint_one]
      refine ⟨Complex.conj_eq_iff_re.mp ?_, ?_⟩
      · rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hadj]
      · rwa [← inner_conj_symm z _, Complex.conj_re] at hre
    have hconj := hpos_tp.conj_adjoint eBN.toLinearIsometry.toContinuousLinearMap
    rwa [linearIsometryEquiv_adjoint_eq_symm eBN] at hconj
  refine ⟨⟨S.dimA, S.dimB * N, ψ', hψ'_norm, S.measA, F', S.isPositive_measA,
    hF'_pos, S.sum_measA, hF'_sum⟩, ?_⟩
  ext v w i j; rw [QuantumStrategy.correlation_apply, correlation_apply]
  have hinter : ∀ z : H_AB ⊗[ℂ] ℂ^[N],
      tpL (S.measA v i) (F' w j) (Φ z) = Φ (tpL (tpL (S.measA v i) (S.measB w j)) idCLM[N] z) :=
    fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul ab k => induction ab using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        | tmul a b =>
          change (S.measA v i a) ⊗ₜ[ℂ] (eBN (tpL (S.measB w j) idCLM[N]
            (eBN.symm (eBN (b ⊗ₜ[ℂ] k))))) = _
          rw [eBN.symm_apply_apply]; rfl
  change (⟪Φ ψ₀, tpL (S.measA v i) (F' w j) (Φ ψ₀)⟫_ℂ).re = _
  rw [hinter ψ₀, inner_map_re_of_norm_sub Φ (fun _ _ ↦ Φ.map_sub _ _) Φ.norm_map, hψ₀_exp]

/-- Every correlation induced by a `DensityQuantumStrategy` lies in `QuantumCorrelations`. -/
theorem correlation_mem_quantumCorrelations : S.correlation ∈ QuantumCorrelations nA nB kA kB :=
  mem_quantumCorrelations_iff.mpr S.exists_pure_strategy_correlation_eq

end DensityQuantumStrategy

/-- Non-degeneracy witness 1: pure-state embedding of `canonicalProjSumStrategy` at
`(n, x) = (3, 3/2)` recovers `canonicalProjSumCorrelation`. -/
theorem densityQuantumStrategy_canonical_witness :
    let hx := three_halves_mem_krsSpectrumSet
    let S := DensityQuantumStrategy.ofPure (canonicalProjSumStrategy (le_rfl : 3 ≤ 3) hx)
    S.dimA = 2 ∧ S.dimB = 2 ∧
      S.correlation = canonicalProjSumCorrelation (le_rfl : 3 ≤ 3) hx := by
  refine ⟨?_, ?_, ?_⟩
  · rw [DensityQuantumStrategy.ofPure_dimA, canonicalProjSumStrategy_dimA,
      (krsIndex_spec (le_rfl : 3 ≤ 3) three_halves_mem_krsSpectrumSet).1 rfl, krsDen_three_one]
  · rw [DensityQuantumStrategy.ofPure_dimB, canonicalProjSumStrategy_dimB,
      (krsIndex_spec (le_rfl : 3 ≤ 3) three_halves_mem_krsSpectrumSet).1 rfl, krsDen_three_one]
  · rw [DensityQuantumStrategy.ofPure_correlation, canonicalProjSumStrategy_correlation]

/-- Non-degeneracy witness 2: an explicit rank-2 mixed density-matrix strategy (`ρ ≠ |u⟩⟨u|`) with
strictly interior correlation entries `1/2 ∈ (0, 1)`. -/
theorem densityQuantumStrategy_mixed_witness :
    ∃ S : DensityQuantumStrategy 1 1 2 2, S.dimA = 2 ∧ S.dimB = 2 ∧
      (∀ u : ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB], S.density ≠ rankOne ℂ u u) ∧
      (S.correlation 0 0 0 0 = 1 / 2 ∧ S.correlation 0 0 0 0 ≠ 0 ∧
        S.correlation 0 0 0 0 ≠ 1) := by
  let e₀ : ℂ^[2] := eFun[2] 0; let e₁ : ℂ^[2] := eFun[2] 1
  let v₀ : ℂ^[2] ⊗[ℂ] ℂ^[2] := e₀ ⊗ₜ[ℂ] e₀; let v₁ : ℂ^[2] ⊗[ℂ] ℂ^[2] := e₁ ⊗ₜ[ℂ] e₁
  let ρ : (ℂ^[2] ⊗[ℂ] ℂ^[2]) →L[ℂ] (ℂ^[2] ⊗[ℂ] ℂ^[2]) :=
    (1 / 2 : ℂ) • rankOne ℂ v₀ v₀ + (1 / 2 : ℂ) • rankOne ℂ v₁ v₁
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := orthonormal_iff_ite.mp (eFun[2]).orthonormal 0 1
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 := orthonormal_iff_ite.mp (eFun[2]).orthonormal 1 0
  have hv0n : ‖v₀‖ = 1 := by
    dsimp [v₀]; rw [TensorProduct.norm_tmul, (eFun[2]).orthonormal.1 0, mul_one]
  have hv1n : ‖v₁‖ = 1 := by
    dsimp [v₁]; rw [TensorProduct.norm_tmul, (eFun[2]).orthonormal.1 1, mul_one]
  have hv00 : ⟪v₀, v₀⟫_ℂ = 1 := by rw [tp_inner_self, hv0n]; norm_num
  have hv11 : ⟪v₁, v₁⟫_ℂ = 1 := by rw [tp_inner_self, hv1n]; norm_num
  have hv01 : ⟪v₀, v₁⟫_ℂ = 0 := by simp [v₀, v₁, TensorProduct.inner_tmul, he01]
  have hv10 : ⟪v₁, v₀⟫_ℂ = 0 := by simp [v₀, v₁, TensorProduct.inner_tmul, he10]
  have hρ_tr : LinearMap.trace ℂ (ℂ^[2] ⊗[ℂ] ℂ^[2]) ρ.toLinearMap = 1 := by
    change LinearMap.trace ℂ _ ((1 / 2 : ℂ) • (rankOne ℂ v₀ v₀).toLinearMap +
      (1 / 2 : ℂ) • (rankOne ℂ v₁ v₁).toLinearMap) = 1
    rw [map_add, map_smul, map_smul, trace_rankOne_eq_norm_sq, trace_rankOne_eq_norm_sq, hv0n,
      hv1n]
    norm_num
  let P : Fin 2 → ℂ^[2] →L[ℂ] ℂ^[2] := fun i ↦
    if i = 0 then rankOne ℂ e₀ e₀ else rankOne ℂ e₁ e₁
  have hP_pos : ∀ i : Fin 2, (P i).IsPositive := fun i ↦ by
    fin_cases i <;> exact isPositive_rankOne_self _
  have hP_sum : ∑ i : Fin 2, P i = 1 := ContinuousLinearMap.ext fun x ↦ by
    rw [Fin.sum_univ_two, one_apply_eq_self]
    have hx := (eFun[2]).sum_repr' x; rw [Fin.sum_univ_two] at hx
    simpa [P, e₀, e₁, rankOne_apply] using hx
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by norm_num [Complex.le_def]
  let S : DensityQuantumStrategy 1 1 2 2 :=
    { dimA := 2, dimB := 2, density := ρ
      isPositive_density := ((isPositive_rankOne_self v₀).smul_of_nonneg hhalf).add
        ((isPositive_rankOne_self v₁).smul_of_nonneg hhalf)
      trace_density := hρ_tr, measA := fun _ i ↦ P i, measB := fun _ j ↦ P j
      isPositive_measA := fun _ i ↦ hP_pos i, isPositive_measB := fun _ j ↦ hP_pos j
      sum_measA := fun _ ↦ hP_sum, sum_measB := fun _ ↦ hP_sum }
  refine ⟨S, rfl, rfl, fun u heq ↦ ?_, ?_⟩
  · have hρ0 : ρ v₀ = (1 / 2 : ℂ) • v₀ := by
      dsimp only [ρ]; rw [add_apply, smul_apply, smul_apply, rankOne_apply, rankOne_apply,
        hv00, hv10, one_smul, zero_smul, smul_zero, add_zero]
    have hρ1 : ρ v₁ = (1 / 2 : ℂ) • v₁ := by
      dsimp only [ρ]; rw [add_apply, smul_apply, smul_apply, rankOne_apply, rankOne_apply,
        hv11, hv01, one_smul, zero_smul, smul_zero, zero_add]
    have hmat : ∀ a b, ⟪a, ρ b⟫_ℂ = ⟪a, u⟫_ℂ * ⟪u, b⟫_ℂ := fun a b ↦ by
      have h := congrArg (fun T ↦ ⟪a, T b⟫_ℂ) heq
      change ⟪a, ρ b⟫_ℂ = ⟪a, rankOne ℂ u u b⟫_ℂ at h
      rwa [rankOne_apply, tp_inner_smul_right, mul_comm] at h
    have hev0 : ⟪v₀, u⟫_ℂ * ⟪u, v₀⟫_ℂ = 1 / 2 := by
      have h := (hmat v₀ v₀).symm; rwa [hρ0, tp_inner_smul_right, hv00, mul_one] at h
    have hev1 : ⟪v₁, u⟫_ℂ * ⟪u, v₁⟫_ℂ = 1 / 2 := by
      have h := (hmat v₁ v₁).symm; rwa [hρ1, tp_inner_smul_right, hv11, mul_one] at h
    have hev01 : ⟪v₁, u⟫_ℂ * ⟪u, v₀⟫_ℂ = 0 := by
      have h := (hmat v₁ v₀).symm; rwa [hρ0, tp_inner_smul_right, hv10, mul_zero] at h
    rcases mul_eq_zero.mp hev01 with hz1 | hz0
    · rw [hz1, zero_mul] at hev1; norm_num at hev1
    · rw [hz0, mul_zero] at hev0; norm_num at hev0
  · have hcorr : S.correlation 0 0 0 0 = 1 / 2 := by
      rw [DensityQuantumStrategy.correlation_apply]
      have hcomp_clm : tpL (P 0) (P 0) ∘L ρ = (1 / 2 : ℂ) • rankOne ℂ v₀ v₀ := by
        apply ContinuousLinearMap.ext; intro z
        have hp0 : tpL (P 0) (P 0) v₀ = v₀ := by
          simp [P, v₀, e₀, rankOne_apply, inner_self_eq_norm_sq_to_K]
        have hp1 : tpL (P 0) (P 0) v₁ = 0 := by simp [P, v₁, rankOne_apply, he01]
        simp [ρ, rankOne_apply, hp0, hp1]
      change (LinearMap.trace ℂ _ ((tpL (P 0) (P 0) ∘L ρ).toLinearMap)).re = 1 / 2
      rw [congrArg ContinuousLinearMap.toLinearMap hcomp_clm,
        show ((1 / 2 : ℂ) • rankOne ℂ v₀ v₀).toLinearMap =
          (1 / 2 : ℂ) • (rankOne ℂ v₀ v₀).toLinearMap from rfl, map_smul,
        trace_rankOne_eq_norm_sq, hv0n]; norm_num
    exact ⟨hcorr, by rw [hcorr]; norm_num, by rw [hcorr]; norm_num⟩

/-- Shared synchronous identity: for a synchronous binary strategy `S`,
`‖((∑_v E_{v,0} - x I) ⊗ I) ψ‖² = ∑_{v,w} p(0,0|v,w) - 2 x ∑_v p(0,0|v,v) + x²`. -/
theorem norm_sq_sum_measA_sub_smul_one_of_sync {n : ℕ} (S : QuantumStrategy n n 2 2)
    (hsyn : IsSynchronousCorrelation S.correlation) (x : ℝ) :
    ‖tpL ((∑ v : Fin n, S.measA v 0) - (x : ℂ) • idCLM[S.dimA]) idCLM[S.dimB] S.state‖ ^ 2 =
      (∑ v : Fin n, ∑ w : Fin n, S.correlation v w 0 0) -
        2 * x * (∑ v : Fin n, S.correlation v v 0 0) + x ^ 2 := by
  have hsplit : tpL ((∑ v : Fin n, S.measA v 0) - (x : ℂ) • idCLM[S.dimA]) idCLM[S.dimB] S.state =
      (∑ v : Fin n, tpL (S.measA v 0) idCLM[S.dimB] S.state) - (x : ℂ) • S.state := by
    rw [tpL_sub_left, sub_apply, tpL_sum_left, sum_apply, TensorProduct.mapL_smul_left,
      smul_apply, tpL_one_one, one_apply_eq_self]
  have hdiag : ∀ v : Fin n,
      (⟪S.state, tpL (S.measA v 0) idCLM[S.dimB] S.state⟫_ℂ).re = S.correlation v v 0 0 :=
    fun v ↦ by rw [← S.marginalA_def, S.marginalA_eq_sum v v 0, Fin.sum_univ_two,
      isSynchronousCorrelation_iff.mp hsyn v 0 1 (by decide), add_zero]
  have hpair : ∀ v w : Fin n, (⟪tpL (S.measA v 0) idCLM[S.dimB] S.state,
        tpL (S.measA w 0) idCLM[S.dimB] S.state⟫_ℂ).re = S.correlation v w 0 0 := fun v w ↦ by
    rw [(synchronous_proj_strat hsyn).1 w 0, ← ContinuousLinearMap.adjoint_inner_right
      (tpL (S.measA v 0) idCLM[S.dimB]), TensorProduct.adjoint_mapL,
      ← ContinuousLinearMap.star_eq_adjoint, (S.isPositive_measA v 0).isSelfAdjoint.star_eq,
      ContinuousLinearMap.adjoint_one, ← ContinuousLinearMap.comp_apply, ← TensorProduct.mapL_comp,
      show S.measA v 0 ∘L idCLM[S.dimA] = S.measA v 0 from by ext; simp,
      show idCLM[S.dimB] ∘L S.measB w 0 = S.measB w 0 from by ext; simp, S.correlation_apply]
  have hss : (⟪S.state, S.state⟫_ℂ).re = 1 := by
    have h := norm_sq_eq_re_inner (𝕜 := ℂ) S.state
    rw [S.norm_state, one_pow, RCLike.re_to_complex] at h; exact h.symm
  have hL : (⟪∑ v : Fin n, tpL (S.measA v 0) idCLM[S.dimB] S.state, S.state⟫_ℂ).re =
      ∑ v : Fin n, S.correlation v v 0 0 := by
    simp_rw [tp_sum_inner, Complex.re_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← inner_conj_symm _ S.state, Complex.conj_re, hdiag]
  have hR : (⟪S.state, ∑ v : Fin n, tpL (S.measA v 0) idCLM[S.dimB] S.state⟫_ℂ).re =
      ∑ v : Fin n, S.correlation v v 0 0 := by
    simp_rw [tp_inner_sum, Complex.re_sum]; exact Finset.sum_congr rfl fun v _ ↦ hdiag v
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, hsplit, inner_sub_left, inner_sub_right,
    inner_sub_right, Complex.sub_re, Complex.sub_re, Complex.sub_re, tp_inner_smul_left,
    tp_inner_smul_right, tp_inner_smul_left, tp_inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    hL, hR, hss]
  simp_rw [tp_sum_inner, tp_inner_sum, Complex.re_sum, hpair]; ring

/-- Spectral upper bound and top-eigenspace tensor factorization onto `maxEntangledState d ⊗ ψ_junk`
for a positive operator `N ≤ x I` whose `x`-eigenspace is spanned by `maxEntangledState d`. -/
theorem tensor_canonicalOp_exp_le_and_factor {d : ℕ} {x : ℝ}
    (N : (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d])) (hN_pos : N.IsPositive)
    (hN_le : ((x : ℂ) • (1 : (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d])) - N).IsPositive)
    (heig : {φ : ℂ^[d] ⊗[ℂ] ℂ^[d] | N φ = (x : ℂ) • φ} =
      (Submodule.span ℂ {maxEntangledState d} : Set (ℂ^[d] ⊗[ℂ] ℂ^[d])))
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (z : (ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] K) (hz_norm : ‖z‖ = 1) (hd : 0 < d) :
    (⟪z, tpL N (1 : K →L[ℂ] K) z⟫_ℂ).re ≤ x ∧
      ((⟪z, tpL N (1 : K →L[ℂ] K) z⟫_ℂ).re = x →
        ∃ ψ_junk : K, ‖ψ_junk‖ = 1 ∧ z = maxEntangledState d ⊗ₜ[ℂ] ψ_junk) := by
  have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  let bN := hN_pos.isSymmetric.eigenvectorBasis rfl; let μ := hN_pos.isSymmetric.eigenvalues rfl
  have hbN : ∀ k, N (bN k) = (μ k : ℂ) • bN k := hN_pos.isSymmetric.apply_eigenvectorBasis rfl
  let bK := stdOrthonormalBasis ℂ K; let b := bN.tensorProduct bK
  have hdiag := (orthonormalBasis_diagonal_re_and_norm_sq b (fun p ↦ μ p.1)
    (tpL N (1 : K →L[ℂ] K)) (fun ⟨k, l⟩ ↦ by
      simp only [b, OrthonormalBasis.tensorProduct_apply, TensorProduct.mapL_tmul, hbN,
        one_apply_eq_self, TensorProduct.smul_tmul']) z).1
  have hnorm_sq : ∑ p, ‖b.repr z p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map z, hz_norm, one_pow]
  have hμ_le : ∀ k, μ k ≤ x := fun k ↦ by
    have h1 := hN_le.re_inner_nonneg_right (bN k)
    have hbk : ⟪bN k, bN k⟫_ℂ = 1 := (orthonormal_iff_ite.mp bN.orthonormal k k).trans (by simp)
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, hbN, tp_inner_smul_right,
      tp_inner_smul_right, hbk, mul_one, mul_one, RCLike.re_to_complex, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_re] at h1; linarith
  refine ⟨by rw [hdiag]; exact (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right
    (hμ_le p.1) (sq_nonneg _)).trans_eq (by rw [← Finset.mul_sum, hnorm_sq, mul_one]),
    fun hz_exp ↦ ?_⟩
  have hsum_zero : ∑ p, (x - μ p.1) * ‖b.repr z p‖ ^ 2 = 0 := by
    have hx_sum : ∑ p, x * ‖b.repr z p‖ ^ 2 = x := by rw [← Finset.mul_sum, hnorm_sq, mul_one]
    simp_rw [sub_mul, Finset.sum_sub_distrib, hx_sum, ← hdiag, hz_exp, sub_self]
  have hsurv : ∀ p, b.repr z p ≠ 0 → μ p.1 = x := fun p hp ↦ by
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
        mul_nonneg (sub_nonneg.mpr (hμ_le q.1)) (sq_nonneg _)).mp hsum_zero p
        (Finset.mem_univ p)) with hxm | hrz
    · linarith
    · exact absurd (norm_eq_zero.mp (sq_eq_zero_iff.mp hrz)) hp
  have hcoeff : ∀ k, (∃ l, b.repr z (k, l) ≠ 0) → ∃ c : ℂ, bN k = c • maxEntangledState d := by
    rintro k ⟨l, hl⟩
    have hmem : bN k ∈ Submodule.span ℂ {maxEntangledState d} := by
      rw [← SetLike.mem_coe, ← heig, Set.mem_ofPred_eq, hbN k, hsurv (k, l) hl]
    simpa [Submodule.mem_span_singleton, eq_comm] using hmem
  let c : _ → ℂ := fun k ↦ if h : ∃ l, b.repr z (k, l) ≠ 0 then (hcoeff k h).choose else 0
  let ψ_junk : K := ∑ p, (b.repr z p * c p.1) • bK p.2
  have hz_eq : z = maxEntangledState d ⊗ₜ[ℂ] ψ_junk := by
    rw [← b.sum_repr z]; dsimp only [ψ_junk]
    simp_rw [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : b.repr z p = 0
    · simp [hp]
    · have hcp : bN p.1 = c p.1 • maxEntangledState d := by
        dsimp only [c]; split_ifs with h'
        · exact (hcoeff p.1 h').choose_spec
        · exact absurd ⟨p.2, hp⟩ h'
      rw [OrthonormalBasis.tensorProduct_apply, hcp, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_smul]
  have hψ_norm : ‖ψ_junk‖ = 1 := by
    have h1 := hz_norm
    rwa [hz_eq, TensorProduct.norm_tmul, norm_maxEntangledState hd, one_mul] at h1
  exact ⟨ψ_junk, hψ_norm, hz_eq⟩

end DensityStrategies

end Papers.arxiv_2103_01729
