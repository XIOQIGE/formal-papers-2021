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

public import Papers.arxiv_2103_01729.Defs

import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Self-Testing and Local `ε`-Dilations (`§4`)

This module formalizes the definitions and foundational properties of local `ε`-dilations, exact
local dilations, self-testing, and robust self-testing from Section 4 of Laura Mančinska, Jitendra
Prakash, and Christopher Schafhauser, *"Constant-sized robust self-tests for states and measurements
of unbounded dimension"* (`arXiv:2103.01729v1`).

## Main declarations

- `Papers.«arxiv-2103.01729».IsLocalEpsDilation`,
  `Papers.«arxiv-2103.01729».IsLocalDilation`,
  `Papers.«arxiv-2103.01729».correlation_eq_of_isLocalDilation`: local `ε`-dilation (`§4`,
  Definition 4.1), exact local dilation (`ε = 0`), monotonicity, self-dilation, Hilbert-space
  transfer helper, and correlation invariance (Remark 4.4).
- `Papers.«arxiv-2103.01729».SelfTests`,
  `Papers.«arxiv-2103.01729».RobustlySelfTests`: exact self-testing (`§4`, Definition 4.5) and
  robust self-testing (`§4`, Definition 4.6).
- `Papers.«arxiv-2103.01729».maxEntangledStrategy`: canonical synchronous maximally entangled
  strategy witness and nondegeneracy verification.

## Source correspondence

Corresponds to `Self-testing_v17_arxiv_v1.tex`
(`arXiv:2103.01729v1`):
- `§4`, Definition 4.1 (L300–310): `IsLocalEpsDilation`, `IsLocalDilation`.
- `§4`, Remark 4.2 (L312–314): tensor-factor swap via `InnerProductSpace.tensorSwapMid`.
- `§4`, Remark 4.4 (L320–322): `correlation_eq_of_isLocalDilation`.
- `§4`, Definition 4.5 (L326–328): `SelfTests`.
- `§4`, Definition 4.6 (L330–332): `RobustlySelfTests`, `RobustlySelfTests.exists_nonneg`.
-/

public noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped TensorProduct

namespace Papers.arxiv_2103_01729
open InnerProductSpace

local notation "ℂ^[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "Corr[" nA ", " nB ", " kA ", " kB "]" =>
  CStarAlgebra.BipartiteCorrelation (Fin nA) (Fin nB) (Fin kA) (Fin kB)
local notation "tpL" => TensorProduct.mapL
local notation "tpIso" => TensorProduct.mapIsometry
local notation "swapMid[" dA ", " kA ", " dB ", " kB "]" =>
  tensorSwapMid ℂ^[dA] ℂ^[kA] ℂ^[dB] ℂ^[kB]
local notation "eFun[" d "]" => EuclideanSpace.basisFun (Fin d) ℂ

section SelfTestingDefs

variable {nA nB kA kB : ℕ}

/-- **Definition 4.1**: `S_tilde` is a **local `ε`-dilation** of `S`
if there exist finite-dimensional ancillas `ℂ^[dimKA]`, `ℂ^[dimKB]`, local isometries `VA`, `VB`,
and a unit junk vector `ψ_junk` matching state and measurements within `ε`. -/
def IsLocalEpsDilation (ε : ℝ) (S_tilde S : QuantumStrategy nA nB kA kB) : Prop :=
  ∃ (dimKA dimKB : ℕ) (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[S_tilde.dimA] ⊗[ℂ] ℂ^[dimKA])
    (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[S_tilde.dimB] ⊗[ℂ] ℂ^[dimKB])
    (ψ_junk : ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]),
    ‖ψ_junk‖ = 1 ∧
      ‖swapMid[S_tilde.dimA, dimKA, S_tilde.dimB, dimKB] (tpIso VA VB S.state) -
        S_tilde.state ⊗ₜ[ℂ] ψ_junk‖ ≤ ε ∧
      ∀ v w i j,
        ‖swapMid[S_tilde.dimA, dimKA, S_tilde.dimB, dimKB]
            (tpIso VA VB (tpL (S.measA v i) (S.measB w j) S.state)) -
          (tpL (S_tilde.measA v i) (S_tilde.measB w j) S_tilde.state) ⊗ₜ[ℂ] ψ_junk‖ ≤ ε

theorem isLocalEpsDilation_def (ε : ℝ) (S_tilde S : QuantumStrategy nA nB kA kB) :
    IsLocalEpsDilation ε S_tilde S =
      ∃ (dimKA dimKB : ℕ) (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[S_tilde.dimA] ⊗[ℂ] ℂ^[dimKA])
        (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[S_tilde.dimB] ⊗[ℂ] ℂ^[dimKB])
        (ψ_junk : ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]),
        ‖ψ_junk‖ = 1 ∧
          ‖swapMid[S_tilde.dimA, dimKA, S_tilde.dimB, dimKB] (tpIso VA VB S.state) -
            S_tilde.state ⊗ₜ[ℂ] ψ_junk‖ ≤ ε ∧
          ∀ v w i j,
            ‖swapMid[S_tilde.dimA, dimKA, S_tilde.dimB, dimKB]
                (tpIso VA VB (tpL (S.measA v i) (S.measB w j) S.state)) -
              (tpL (S_tilde.measA v i) (S_tilde.measB w j) S_tilde.state) ⊗ₜ[ℂ] ψ_junk‖ ≤ ε :=
  by rfl

theorem isLocalEpsDilation_nonneg {ε : ℝ} {S_tilde S : QuantumStrategy nA nB kA kB}
    (h : IsLocalEpsDilation ε S_tilde S) : 0 ≤ ε := by
  obtain ⟨_, _, _, _, _, _, hst, _⟩ := h
  exact (norm_nonneg _).trans hst

theorem isLocalEpsDilation_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {S_tilde S : QuantumStrategy nA nB kA kB} (h : IsLocalEpsDilation ε₁ S_tilde S) :
    IsLocalEpsDilation ε₂ S_tilde S := by
  obtain ⟨dimKA, dimKB, VA, VB, ψ_junk, hjunk, hst, hmeas⟩ := h
  exact ⟨dimKA, dimKB, VA, VB, ψ_junk, hjunk, hst.trans hε,
    fun v w i j ↦ (hmeas v w i j).trans hε⟩

/-- Construct `IsLocalEpsDilation` from local isometries into arbitrary finite-dimensional complex
Hilbert-space ancillas `KA` and `KB`. -/
theorem isLocalEpsDilation_of_hilbertSpaces {ε : ℝ} {S_tilde S : QuantumStrategy nA nB kA kB}
    {KA KB : Type*} [NormedAddCommGroup KA] [InnerProductSpace ℂ KA] [FiniteDimensional ℂ KA]
    [NormedAddCommGroup KB] [InnerProductSpace ℂ KB] [FiniteDimensional ℂ KB]
    (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[S_tilde.dimA] ⊗[ℂ] KA)
    (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[S_tilde.dimB] ⊗[ℂ] KB) (ψ_junk : KA ⊗[ℂ] KB)
    (hjunk : ‖ψ_junk‖ = 1)
    (hst : ‖tensorSwapMid ℂ^[S_tilde.dimA] KA ℂ^[S_tilde.dimB] KB (tpIso VA VB S.state) -
      S_tilde.state ⊗ₜ[ℂ] ψ_junk‖ ≤ ε)
    (hmeas : ∀ v w i j,
      ‖tensorSwapMid ℂ^[S_tilde.dimA] KA ℂ^[S_tilde.dimB] KB
          (tpIso VA VB (tpL (S.measA v i) (S.measB w j) S.state)) -
        (tpL (S_tilde.measA v i) (S_tilde.measB w j) S_tilde.state) ⊗ₜ[ℂ] ψ_junk‖ ≤ ε) :
    IsLocalEpsDilation ε S_tilde S := by
  let eA : KA →ₗᵢ[ℂ] ℂ^[Module.finrank ℂ KA] :=
    (stdOrthonormalBasis ℂ KA).repr.toLinearIsometry
  let eB : KB →ₗᵢ[ℂ] ℂ^[Module.finrank ℂ KB] :=
    (stdOrthonormalBasis ℂ KB).repr.toLinearIsometry
  let idA : ℂ^[S_tilde.dimA] →ₗᵢ[ℂ] ℂ^[S_tilde.dimA] := LinearIsometry.id
  let idB : ℂ^[S_tilde.dimB] →ₗᵢ[ℂ] ℂ^[S_tilde.dimB] := LinearIsometry.id
  let fA : ℂ^[S_tilde.dimA] ⊗[ℂ] KA →ₗᵢ[ℂ]
      ℂ^[S_tilde.dimA] ⊗[ℂ] ℂ^[Module.finrank ℂ KA] := tpIso idA eA
  let fB : ℂ^[S_tilde.dimB] ⊗[ℂ] KB →ₗᵢ[ℂ]
      ℂ^[S_tilde.dimB] ⊗[ℂ] ℂ^[Module.finrank ℂ KB] := tpIso idB eB
  let fAB : KA ⊗[ℂ] KB →ₗᵢ[ℂ] ℂ^[Module.finrank ℂ KA] ⊗[ℂ] ℂ^[Module.finrank ℂ KB] :=
    tpIso eA eB
  let W : (ℂ^[S_tilde.dimA] ⊗[ℂ] ℂ^[S_tilde.dimB]) ⊗[ℂ] (KA ⊗[ℂ] KB) →ₗᵢ[ℂ]
      (ℂ^[S_tilde.dimA] ⊗[ℂ] ℂ^[S_tilde.dimB]) ⊗[ℂ]
        (ℂ^[Module.finrank ℂ KA] ⊗[ℂ] ℂ^[Module.finrank ℂ KB]) :=
    tpIso (tpIso idA idB) fAB
  have hcomp : ∀ x : ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB],
      tpIso (fA.comp VA) (fB.comp VB) x = tpIso fA fB (tpIso VA VB x) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hswap : ∀ x : ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB],
      swapMid[S_tilde.dimA, Module.finrank ℂ KA, S_tilde.dimB, Module.finrank ℂ KB]
        (tpIso (fA.comp VA) (fB.comp VB) x) =
      W (tensorSwapMid ℂ^[S_tilde.dimA] KA ℂ^[S_tilde.dimB] KB (tpIso VA VB x)) := fun x ↦ by
    rw [hcomp x]
    exact tensorSwapMid_mapIsometry idA eA idB eB (tpIso VA VB x)
  have htmul : ∀ u : ℂ^[S_tilde.dimA] ⊗[ℂ] ℂ^[S_tilde.dimB],
      W (u ⊗ₜ[ℂ] ψ_junk) = u ⊗ₜ[ℂ] (fAB ψ_junk) := fun u ↦ by
    have hid : tpIso idA idB u = u := by
      induction u using TensorProduct.inductionOn with
      | tmul a b =>
        rw [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
        rfl
      | add x y hx hy => rw [map_add, hx, hy]
    change tpIso (tpIso idA idB) fAB (u ⊗ₜ[ℂ] ψ_junk) = _
    rw [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul, LinearIsometry.coe_toLinearMap,
      LinearIsometry.coe_toLinearMap, hid]
  refine ⟨Module.finrank ℂ KA, Module.finrank ℂ KB, fA.comp VA, fB.comp VB, fAB ψ_junk,
    by rw [fAB.norm_map, hjunk], ?_, fun v w i j ↦ ?_⟩
  · rw [hswap S.state, ← htmul S_tilde.state, ← W.map_sub, W.norm_map]; exact hst
  · rw [hswap _, ← htmul _, ← W.map_sub, W.norm_map]; exact hmeas v w i j

/-- **Definition 4.1 (`ε = 0`)**: `S_tilde` is an exact **local dilation** of `S`. -/
def IsLocalDilation (S_tilde S : QuantumStrategy nA nB kA kB) : Prop :=
  IsLocalEpsDilation 0 S_tilde S

theorem isLocalDilation_def (S_tilde S : QuantumStrategy nA nB kA kB) :
    IsLocalDilation S_tilde S = IsLocalEpsDilation 0 S_tilde S := by rfl

theorem isLocalDilation_iff {S_tilde S : QuantumStrategy nA nB kA kB} :
    IsLocalDilation S_tilde S ↔
      ∃ (dimKA dimKB : ℕ) (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[S_tilde.dimA] ⊗[ℂ] ℂ^[dimKA])
        (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[S_tilde.dimB] ⊗[ℂ] ℂ^[dimKB])
        (ψ_junk : ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]),
        ‖ψ_junk‖ = 1 ∧
          swapMid[S_tilde.dimA, dimKA, S_tilde.dimB, dimKB] (tpIso VA VB S.state) =
            S_tilde.state ⊗ₜ[ℂ] ψ_junk ∧
          ∀ v w i j,
            swapMid[S_tilde.dimA, dimKA, S_tilde.dimB, dimKB]
                (tpIso VA VB (tpL (S.measA v i) (S.measB w j) S.state)) =
              (tpL (S_tilde.measA v i) (S_tilde.measB w j) S_tilde.state) ⊗ₜ[ℂ] ψ_junk := by
  simp [isLocalDilation_def, isLocalEpsDilation_def, norm_le_zero_iff, sub_eq_zero]

theorem isLocalDilation_self (S : QuantumStrategy nA nB kA kB) : IsLocalDilation S S := by
  let e : ℂ^[1] := eFun[1] 0
  have he : ‖e‖ = 1 := (eFun[1]).orthonormal.1 0
  let VA' : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[S.dimA] ⊗[ℂ] ℂ^[1] :=
    { toLinearMap :=
        { toFun := fun x ↦ x ⊗ₜ[ℂ] e
          map_add' := fun x y ↦ TensorProduct.add_tmul x y e
          map_smul' := fun c x ↦ TensorProduct.smul_tmul' c x e }
      norm_map' := fun x ↦ by
        have hsq : ‖x ⊗ₜ[ℂ] e‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [TensorProduct.norm_tmul, he, mul_one]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let VB' : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[S.dimB] ⊗[ℂ] ℂ^[1] :=
    { toLinearMap :=
        { toFun := fun y ↦ y ⊗ₜ[ℂ] e
          map_add' := fun x y ↦ TensorProduct.add_tmul x y e
          map_smul' := fun c x ↦ TensorProduct.smul_tmul' c x e }
      norm_map' := fun y ↦ by
        have hsq : ‖y ⊗ₜ[ℂ] e‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [TensorProduct.norm_tmul, he, mul_one]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hswap : ∀ z : ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB],
      swapMid[S.dimA, 1, S.dimB, 1] (tpIso VA' VB' z) = z ⊗ₜ[ℂ] (e ⊗ₜ[ℂ] e) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
      exact tensorSwapMid_tmul ℂ^[S.dimA] ℂ^[1] ℂ^[S.dimB] ℂ^[1] x e y e
    | add x y hx hy => rw [map_add, map_add, hx, hy, TensorProduct.add_tmul]
  rw [isLocalDilation_iff]
  refine ⟨1, 1, VA', VB', e ⊗ₜ[ℂ] e, by rw [TensorProduct.norm_tmul, he, mul_one],
    hswap S.state, fun v w i j ↦ hswap _⟩

/-- **Remark 4.4** (`§4`, L320–322): a local dilation preserves induced quantum correlations. -/
theorem correlation_eq_of_isLocalDilation {S_tilde S : QuantumStrategy nA nB kA kB}
    (h : IsLocalDilation S_tilde S) : S.correlation = S_tilde.correlation := by
  obtain ⟨dimKA, dimKB, VA, VB, ψ_junk, hjunk, hst, hmeas⟩ := isLocalDilation_iff.mp h
  ext v w i j
  rw [QuantumStrategy.correlation_apply, QuantumStrategy.correlation_apply]
  let u := S.state
  let w_vec := tpL (S.measA v i) (S.measB w j) S.state
  let u' := S_tilde.state ⊗ₜ[ℂ] ψ_junk
  let w' := (tpL (S_tilde.measA v i) (S_tilde.measB w j) S_tilde.state) ⊗ₜ[ℂ] ψ_junk
  have hnu : ‖u'‖ = ‖u‖ := by
    dsimp only [u', u]
    rw [← hst, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
  have hnw : ‖w'‖ = ‖w_vec‖ := by
    dsimp only [w', w_vec]
    rw [← hmeas v w i j, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
  have hnsub : ‖u' - w'‖ = ‖u - w_vec‖ := by
    dsimp only [u', w', u, w_vec]
    rw [← hst, ← hmeas v w i j,
      ← (swapMid[S_tilde.dimA, dimKA, S_tilde.dimB, dimKB]).map_sub,
      LinearIsometryEquiv.norm_map, ← (tpIso VA VB).map_sub, LinearIsometry.norm_map]
  have h1 := norm_sub_sq (𝕜 := ℂ) u w_vec
  have h2 := norm_sub_sq (𝕜 := ℂ) u' w'
  have hin : ⟪u', w'⟫_ℂ =
      ⟪S_tilde.state, tpL (S_tilde.measA v i) (S_tilde.measB w j) S_tilde.state⟫_ℂ := by
    simp [u', w', TensorProduct.inner_tmul, inner_self_eq_norm_sq_to_K, hjunk]
  rw [hnu, hnw, hnsub, hin] at h2
  rw [RCLike.re_to_complex] at h1 h2
  dsimp only [u, w_vec] at h1
  linarith

/-- **Definition 4.5**: `p_tilde` **self-tests** `S_tilde`. -/
def SelfTests (p_tilde : Corr[nA, nB, kA, kB])
    (S_tilde : QuantumStrategy nA nB kA kB) : Prop :=
  S_tilde.correlation = p_tilde ∧
    ∀ S : QuantumStrategy nA nB kA kB, S.correlation = p_tilde → IsLocalDilation S_tilde S

theorem selfTests_def (p_tilde : Corr[nA, nB, kA, kB])
    (S_tilde : QuantumStrategy nA nB kA kB) :
    SelfTests p_tilde S_tilde = (S_tilde.correlation = p_tilde ∧
      ∀ S : QuantumStrategy nA nB kA kB, S.correlation = p_tilde → IsLocalDilation S_tilde S) :=
  by rfl

@[simp, grind =] theorem selfTests_iff {p_tilde : Corr[nA, nB, kA, kB]}
    {S_tilde : QuantumStrategy nA nB kA kB} :
    SelfTests p_tilde S_tilde ↔
      S_tilde.correlation = p_tilde ∧
        ∀ S : QuantumStrategy nA nB kA kB, S.correlation = p_tilde → IsLocalDilation S_tilde S :=
  by exact Iff.rfl

/-- **Definition 4.6**: `p_tilde` **robustly self-tests**
`S_tilde`. Notice that for every `ε > 0`, `δ > 0` is strictly positive; at `ε = 0`, `δ = 0` is
implied by `SelfTests` (see `RobustlySelfTests.exists_nonneg`). -/
def RobustlySelfTests (p_tilde : Corr[nA, nB, kA, kB])
    (S_tilde : QuantumStrategy nA nB kA kB) : Prop :=
  SelfTests p_tilde S_tilde ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ S : QuantumStrategy nA nB kA kB,
        correlationL1Dist S.correlation p_tilde ≤ δ → IsLocalEpsDilation ε S_tilde S

theorem robustlySelfTests_def (p_tilde : Corr[nA, nB, kA, kB])
    (S_tilde : QuantumStrategy nA nB kA kB) :
    RobustlySelfTests p_tilde S_tilde =
      (SelfTests p_tilde S_tilde ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ S : QuantumStrategy nA nB kA kB,
            correlationL1Dist S.correlation p_tilde ≤ δ → IsLocalEpsDilation ε S_tilde S) :=
  by rfl

@[simp, grind =] theorem robustlySelfTests_iff {p_tilde : Corr[nA, nB, kA, kB]}
    {S_tilde : QuantumStrategy nA nB kA kB} :
    RobustlySelfTests p_tilde S_tilde ↔
      SelfTests p_tilde S_tilde ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ S : QuantumStrategy nA nB kA kB,
            correlationL1Dist S.correlation p_tilde ≤ δ → IsLocalEpsDilation ε S_tilde S :=
  by exact Iff.rfl

theorem RobustlySelfTests.exists_nonneg {p_tilde : Corr[nA, nB, kA, kB]}
    {S_tilde : QuantumStrategy nA nB kA kB} (h : RobustlySelfTests p_tilde S_tilde) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ δ : ℝ, 0 ≤ δ ∧
      ∀ S : QuantumStrategy nA nB kA kB,
        correlationL1Dist S.correlation p_tilde ≤ δ → IsLocalEpsDilation ε S_tilde S := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · exact ⟨0, le_rfl, fun S hS ↦
      h.1.2 S (correlationL1Dist_eq_zero_iff.mp (le_antisymm hS (correlationL1Dist_nonneg _ _)))⟩
  · obtain ⟨δ, hδ, hS⟩ := h.2 ε hpos
    exact ⟨δ, hδ.le, hS⟩

/-- Canonical synchronous strategy on `maxEntangledState d` (`0 < d`) with computational-basis
PVMs `|e_i⟩⟨e_i|`. -/
@[expose] def maxEntangledStrategy (d : ℕ) (hd : 0 < d) : QuantumStrategy 1 1 d d where
  dimA := d
  dimB := d
  state := maxEntangledState d
  norm_state := norm_maxEntangledState hd
  measA _ i := InnerProductSpace.rankOne ℂ (eFun[d] i) (eFun[d] i)
  measB _ j := InnerProductSpace.rankOne ℂ (eFun[d] j) (eFun[d] j)
  isPositive_measA _ _ := InnerProductSpace.isPositive_rankOne_self _
  isPositive_measB _ _ := InnerProductSpace.isPositive_rankOne_self _
  sum_measA _ := ContinuousLinearMap.ext fun x ↦ by
    rw [sum_apply, one_apply_eq_self]
    exact (eFun[d]).sum_repr' x
  sum_measB _ := ContinuousLinearMap.ext fun x ↦ by
    rw [sum_apply, one_apply_eq_self]
    exact (eFun[d]).sum_repr' x

theorem maxEntangledStrategy_correlation_eq (d : ℕ) (hd : 0 < d) (v w : Fin 1) (i j : Fin d) :
    (maxEntangledStrategy d hd).correlation v w i j = if i = j then (1 : ℝ) / d else 0 := by
  have hsingle : ∀ a : Fin d, (Matrix.single a a (1 : ℂ)).toEuclideanLin.toContinuousLinearMap =
      InnerProductSpace.rankOne ℂ (eFun[d] a) (eFun[d] a) := fun a ↦ by
    ext x k
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.single_apply,
      InnerProductSpace.rankOne_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) (by simp)]
    if hka : k = a then subst hka; simp else simp [hka, Ne.symm hka]
  have htr : (Matrix.single i i (1 : ℂ) * (Matrix.single j j (1 : ℂ))ᵀ).trace =
      if i = j then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.single_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi.symm]) (by simp),
        Finset.sum_eq_single i (fun c _ hci ↦ by simp [hci.symm]) (by simp)]
      simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      if hbi : i = b then subst hbi; simp [Ne.symm hij] else simp [hbi]
  rw [QuantumStrategy.correlation_apply]
  change (⟪maxEntangledState d,
      tpL (InnerProductSpace.rankOne ℂ (eFun[d] i) (eFun[d] i))
        (InnerProductSpace.rankOne ℂ (eFun[d] j) (eFun[d] j))
        (maxEntangledState d)⟫_ℂ).re = _
  rw [← hsingle i, ← hsingle j, inner_maxEntangledState_tensorL hd, htr]
  split_ifs <;> simp

theorem isSynchronousCorrelation_maxEntangledStrategy (d : ℕ) (hd : 0 < d) :
    IsSynchronousCorrelation (maxEntangledStrategy d hd).correlation := by
  rw [isSynchronousCorrelation_iff]
  intro v i j hij
  rw [maxEntangledStrategy_correlation_eq]
  simp [hij]

theorem mem_synchronousQuantumCorrelations_maxEntangledStrategy (d : ℕ) (hd : 0 < d) :
    (maxEntangledStrategy d hd).correlation ∈ SynchronousQuantumCorrelations 1 d :=
  mem_synchronousQuantumCorrelations_iff.mpr
    ⟨mem_quantumCorrelations_iff.mpr ⟨maxEntangledStrategy d hd, rfl⟩,
      isSynchronousCorrelation_maxEntangledStrategy d hd⟩

theorem isFullSchmidtRank_maxEntangledStrategy (d : ℕ) (hd : 0 < d) :
    IsFullSchmidtRank (maxEntangledStrategy d hd).state :=
  isFullSchmidtRank_maxEntangledState d

/-- Nondegeneracy sanity check: for `d ≥ 2`, `maxEntangledStrategy d` produces strictly interior
correlation entries (`1/d ∈ (0, 1)`) and an entangled (non-product) state. -/
theorem maxEntangledStrategy_nondegenerate {d : ℕ} (hd : 2 ≤ d) :
    (∃ i j : Fin d, (maxEntangledStrategy d (by omega)).correlation 0 0 i j = (1 : ℝ) / d ∧
      (maxEntangledStrategy d (by omega)).correlation 0 0 i j ≠ 0 ∧
      (maxEntangledStrategy d (by omega)).correlation 0 0 i j ≠ 1) ∧
    (∀ (u v : ℂ^[d]), (maxEntangledStrategy d (by omega)).state ≠ u ⊗ₜ[ℂ] v) := by
  have hd0 : 0 < d := by omega
  refine ⟨⟨⟨0, hd0⟩, ⟨0, hd0⟩, ?_⟩, fun u v heq ↦ ?_⟩
  · rw [maxEntangledStrategy_correlation_eq]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
    have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact ⟨rfl, div_ne_zero one_ne_zero hd_pos.ne',
      fun h ↦ hd_gt1.ne ((div_eq_one_iff_eq hd_pos.ne').mp h)⟩
  · change maxEntangledState d = u ⊗ₜ[ℂ] v at heq
    let i₀ : Fin d := ⟨0, hd0⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hmat := congrArg (fun x ↦ (opVec d d).symm x) heq
    rw [opVec_symm_maxEntangledState, opVec_symm_tmul] at hmat
    have h00 : 1 / (Real.sqrt d : ℂ) = u i₀ * v i₀ := by simpa using congr_fun₂ hmat i₀ i₀
    have h11 : 1 / (Real.sqrt d : ℂ) = u i₁ * v i₁ := by simpa using congr_fun₂ hmat i₁ i₁
    have h01 : (0 : ℂ) = u i₀ * v i₁ := by
      simpa [Matrix.one_apply_ne hi] using congr_fun₂ hmat i₀ i₁
    have hmul : (1 / (Real.sqrt d : ℂ)) * (1 / (Real.sqrt d : ℂ)) = 0 :=
      (congrArg₂ (· * ·) h00 h11).trans (by linear_combination -u i₁ * v i₀ * h01)
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd0)
    exact mul_ne_zero (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'))
      (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')) hmul

end SelfTestingDefs

end Papers.arxiv_2103_01729
