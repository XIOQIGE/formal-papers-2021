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

public import PaperLib.Analysis.FractionalEvolution.SemilinearBlowUp
public import PaperLib.Analysis.Sobolev.HalfLineHigher
public import PaperLib.Analysis.UnboundedOperator.Complexification
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Function Spaces, δ'-Domains, Operators, and Stability Definitions

Core definitions for the formalization of Jaime Angulo Pava and Ramón G. Plaza,
*Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
tricrystal boundaries* (`arXiv:2104.09911`):

1. **Tricrystal Hilbert & Sobolev spaces** on `Y = ⋃_{j=1}^3 (0, ∞)`: `HalfLineL2`, `HalfLineH1`,
   `HalfLineH2`, `TricrystalL2`, `TricrystalH1`, `TricrystalH2`, `TricrystalEnergySpace`,
   `TricrystalL2C`, and `IsHalfLineH1Loc` / `IsInTricrystalX` for `X(Y)`.
2. **Closed invariant subspaces**: the permutation-symmetric subspaces `symmetricL2Subspace` (`C₁`),
   `symmetricH1Subspace`, `symmetricEnergySubspace` (`R`), and the Kirchhoff trace-zero energy
   subspace `energyZeroSubspace` (`E₀(Y)`).
3. **δ'-interaction domains & operators**: `tricrystalSymDom` (`D(T)`),
   `tricrystalDeltaPrimeDom` (`D(T_λ)`), `tricrystalNeumannDom` (`D(T_∞)`),
   `tricrystalLaplacian` (`T`), `tricrystalLaplacianExt` (`T_λ`), `tricrystalLaplacianNeumann`
   (`T_∞`), `tricrystalSchrodingerOp` (`W_λ`, `L_λ`), and Hilbert complexification bridges for
   `LinearPMap.complexifyL2` with `HasMorseIndex`.
4. **Hamiltonian sine-Gordon system, stability definitions, and assumptions `(S₁)`–`(S₃)`**:
   `hamiltonianGenerator` (`JE`), `hamiltonianPotentialCLM` (`Z`),
   `sineGordonNonlinearity` (`F`), `perturbedSineGordonNonlinearity` (`F₁`),
   `IsSpectrallyStable`, `IsSpectrallyUnstable`, `IsNonlinearlyUnstable`,
   `IsPerturbedNonlinearlyUnstable`, `LinearInstabilityAssumptions`.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p W1p0 Wkp)
open TauCeti.Semigroups (StronglyContinuousSemigroup)
open TauCeti.W1p (halfLineOpens halfLineEval halfLineEvalCLM)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2DerivCLM halfLineH2DerivL halfLineH2DerivToH1L
  halfLineH2SecondDeriv halfLineH2SecondDerivL halfLineH2ToH1L halfLineH2Val halfLineH2ValCLM
  halfLineH2ValueL)

/-! ### 1. Tricrystal Function Spaces and Canonical Embeddings -/

/-- `L²(0, ∞)` on the canonical half-line open set. -/
abbrev HalfLineL2 : Type :=
  Lp ℝ 2 ((volume : Measure ℝ).restrict (halfLineOpens : Set ℝ))

/-- `H¹(0, ∞)` as `TauCeti.W1p volume halfLineOpens 2`. -/
abbrev HalfLineH1 : Type := W1p (volume : Measure ℝ) halfLineOpens 2

/-- `H²(0, ∞)` as `TauCeti.Wkp volume halfLineOpens 2 2`. -/
abbrev HalfLineH2 : Type := Wkp (volume : Measure ℝ) halfLineOpens 2 2

/-- Complexified Hilbert space `L²(0, ∞; ℂ)` with the `L²` inner product norm. -/
abbrev HalfLineL2C : Type := WithLp 2 (Complexification HalfLineL2)

/-- Tricrystal Hilbert space `L²(Y) = ⊕_{j=1}^3 L²(0, ∞)`. -/
abbrev TricrystalL2 : Type := PiLp 2 fun _ : Fin 3 ↦ HalfLineL2

/-- Tricrystal energy space `H¹(Y) = ⊕_{j=1}^3 H¹(0, ∞)`. -/
abbrev TricrystalH1 : Type := PiLp 2 fun _ : Fin 3 ↦ HalfLineH1

/-- Second-order tricrystal Sobolev space `H²(Y) = ⊕_{j=1}^3 H²(0, ∞)`. -/
abbrev TricrystalH2 : Type := PiLp 2 fun _ : Fin 3 ↦ HalfLineH2

/-- Phase space `H¹(Y) × L²(Y)` equipped with the `L²`-product Hilbert norm. -/
abbrev TricrystalEnergySpace : Type := WithLp 2 (TricrystalH1 × TricrystalL2)

/-- Complexified tricrystal Hilbert space `L²(Y; ℂ)`. -/
abbrev TricrystalL2C : Type := WithLp 2 (Complexification TricrystalL2)

/-- Local `H¹` membership on `(0, ∞)`: restriction to every bounded subinterval `(a, b)` with
`0 < a < b` belongs to `H¹(a, b)`. -/
@[expose] def IsHalfLineH1Loc (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    ∃ v : W1p (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f

/-- Membership in `X(Y) = H¹_loc(0, ∞) ⊕ H¹(0, ∞) ⊕ H¹(0, ∞)`. -/
@[expose] def IsInTricrystalX (u : Fin 3 → ℝ → ℝ) : Prop :=
  IsHalfLineH1Loc (u 0) ∧
    (∃ u₁ : HalfLineH1, (W1p.value u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] u 1) ∧
    (∃ u₂ : HalfLineH1, (W1p.value u₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] u 2)

/-- Continuous embedding `H¹(Y) →L[ℝ] L²(Y)` acting componentwise by `W1p.valueL`. -/
def tricrystalH1ToL2CLM : TricrystalH1 →L[ℝ] TricrystalL2 where
  toFun u := WithLp.toLp 2 fun j ↦ W1p.valueL (u j)
  map_add' u v := by ext j : 1; simp [map_add]
  map_smul' r u := by ext j : 1; simp [map_smul]
  cont :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ W1p.valueL.continuous.comp (PiLp.continuous_apply 2 _ j))

theorem tricrystalH1ToL2CLM_apply (u : TricrystalH1) (j : Fin 3) :
    tricrystalH1ToL2CLM u j = W1p.value (u j) := by
  rw [tricrystalH1ToL2CLM]
  simp [W1p.valueL_apply]

theorem norm_tricrystalH1ToL2CLM_le (u : TricrystalH1) :
    ‖tricrystalH1ToL2CLM u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [tricrystalH1ToL2CLM_apply]
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u j)]
  nlinarith [sq_nonneg ‖W1p.gradient (u j)‖]

theorem injective_tricrystalH1ToL2CLM : Function.Injective tricrystalH1ToL2CLM := by
  intro u v h
  ext j : 1
  exact W1p.ext_value (by
    simpa only [tricrystalH1ToL2CLM_apply] using congrArg (fun w : TricrystalL2 ↦ w j) h)

theorem denseRange_tricrystalH1ToL2CLM : DenseRange tricrystalH1ToL2CLM := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hex : ∀ j : Fin 3, ∃ w : HalfLineH1, ‖W1p.value w - f j‖ < ε / 3 := fun j ↦ by
    have hd := Metric.denseRange_iff.mp
      (W1p0.denseRange_valueL_two (mu := volume) (Omega := halfLineOpens)) (f j) (ε / 3) hε3
    obtain ⟨w₀, hw₀⟩ := hd
    rw [dist_comm, dist_eq_norm, W1p0.valueL_apply] at hw₀
    exact ⟨(w₀ : HalfLineH1), hw₀⟩
  choose w hw using hex
  refine ⟨WithLp.toLp 2 w, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖f - tricrystalH1ToL2CLM (WithLp.toLp 2 w)‖ ^ 2 < ε ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ j : Fin 3,
        ‖(f - tricrystalH1ToL2CLM (WithLp.toLp 2 w)) j‖ ^ 2 < (ε / 3) ^ 2 := fun j ↦ by
      rw [PiLp.sub_apply, tricrystalH1ToL2CLM_apply, PiLp.toLp_apply, norm_sub_rev]
      exact pow_lt_pow_left₀ (hw j) (norm_nonneg _) (by norm_num)
    calc ∑ j : Fin 3, ‖(f - tricrystalH1ToL2CLM (WithLp.toLp 2 w)) j‖ ^ 2
        < ∑ _ : Fin 3, (ε / 3) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hterm j
      _ = ε ^ 2 / 3 := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

/-- Continuous forgetful inclusion `H²(Y) →L[ℝ] H¹(Y)`. -/
def tricrystalH2ToH1CLM : TricrystalH2 →L[ℝ] TricrystalH1 where
  toFun u := WithLp.toLp 2 fun j ↦ halfLineH2ToH1L (u j)
  map_add' u v := by ext j : 1; simp [map_add]
  map_smul' r u := by ext j : 1; simp [map_smul]
  cont :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ halfLineH2ToH1L.continuous.comp (PiLp.continuous_apply 2 _ j))

theorem tricrystalH2ToH1CLM_apply (u : TricrystalH2) (j : Fin 3) :
    tricrystalH2ToH1CLM u j = halfLineH2ToH1L (u j) := by
  rw [tricrystalH2ToH1CLM]
  rfl

theorem injective_tricrystalH2ToH1CLM : Function.Injective tricrystalH2ToH1CLM := by
  intro u v h
  ext j : 1
  apply Wkp.ext 2
  rw [← Wkp.value_lowerOrder_one (u j), ← Wkp.value_lowerOrder_one (v j),
    ← TauCeti.Wkp.halfLineH2ToH1L_eq_lowerOrder, ← TauCeti.Wkp.halfLineH2ToH1L_eq_lowerOrder]
  exact congrArg W1p.value (by
    simpa only [tricrystalH2ToH1CLM_apply] using congrArg (fun w : TricrystalH1 ↦ w j) h)

/-- Continuous embedding `H²(Y) →L[ℝ] L²(Y)`. -/
def tricrystalH2ToL2CLM : TricrystalH2 →L[ℝ] TricrystalL2 :=
  tricrystalH1ToL2CLM.comp tricrystalH2ToH1CLM

theorem tricrystalH2ToL2CLM_apply (u : TricrystalH2) (j : Fin 3) :
    tricrystalH2ToL2CLM u j = halfLineH2ValueL (u j) := by
  rw [tricrystalH2ToL2CLM, comp_apply, tricrystalH1ToL2CLM_apply, tricrystalH2ToH1CLM_apply,
    TauCeti.Wkp.halfLineH2ValueL_apply]

theorem injective_tricrystalH2ToL2CLM : Function.Injective tricrystalH2ToL2CLM :=
  injective_tricrystalH1ToL2CLM.comp injective_tricrystalH2ToH1CLM

/-- Componentwise weak derivative `H¹(Y) →L[ℝ] L²(Y)`. -/
def tricrystalH1DerivCLM : TricrystalH1 →L[ℝ] TricrystalL2 where
  toFun u := WithLp.toLp 2 fun j ↦ W1p.gradientL (u j)
  map_add' u v := by ext j : 1; simp [map_add]
  map_smul' r u := by ext j : 1; simp [map_smul]
  cont :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ W1p.gradientL.continuous.comp (PiLp.continuous_apply 2 _ j))

theorem tricrystalH1DerivCLM_apply (u : TricrystalH1) (j : Fin 3) :
    tricrystalH1DerivCLM u j = W1p.gradient (u j) := by
  rw [tricrystalH1DerivCLM]
  simp [W1p.gradientL_apply]

/-- Boundary value trace `u ↦ (u_j(0+))_{j=0}^2` on `H¹(Y)`. -/
def tricrystalTraceCLM : TricrystalH1 →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    (halfLineEvalCLM 0 le_rfl).comp (PiLp.proj 2 (fun _ : Fin 3 ↦ HalfLineH1) j)

theorem tricrystalTraceCLM_apply (u : TricrystalH1) (j : Fin 3) :
    tricrystalTraceCLM u j = halfLineEval (u j) 0 := by
  rw [tricrystalTraceCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, TauCeti.W1p.halfLineEvalCLM_apply]

/-- Componentwise first-derivative embedding `H²(Y) →L[ℝ] H¹(Y)`. -/
def tricrystalH2DerivToH1CLM : TricrystalH2 →L[ℝ] TricrystalH1 where
  toFun u := WithLp.toLp 2 fun j ↦ halfLineH2DerivToH1L (u j)
  map_add' u v := by ext j : 1; simp [map_add]
  map_smul' r u := by ext j : 1; simp [map_smul]
  cont :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦
        halfLineH2DerivToH1L.continuous.comp (PiLp.continuous_apply 2 _ j))

theorem tricrystalH2DerivToH1CLM_apply (u : TricrystalH2) (j : Fin 3) :
    tricrystalH2DerivToH1CLM u j = halfLineH2DerivToH1L (u j) := by
  rw [tricrystalH2DerivToH1CLM]
  rfl

/-- Boundary value trace `u ↦ (u_j(0+))_{j=0}^2` on `H²(Y)`. -/
def tricrystalH2ValTraceCLM : TricrystalH2 →L[ℝ] (Fin 3 → ℝ) :=
  tricrystalTraceCLM.comp tricrystalH2ToH1CLM

theorem tricrystalH2ValTraceCLM_apply (u : TricrystalH2) (j : Fin 3) :
    tricrystalH2ValTraceCLM u j = halfLineH2Val (u j) 0 := by
  rw [tricrystalH2ValTraceCLM, comp_apply, tricrystalTraceCLM_apply, tricrystalH2ToH1CLM_apply]
  exact (TauCeti.Wkp.halfLineH2Val_def (u j) 0).symm

/-- Boundary derivative trace `u ↦ (u_j'(0+))_{j=0}^2` on `H²(Y)`. -/
def tricrystalH2DerivTraceCLM : TricrystalH2 →L[ℝ] (Fin 3 → ℝ) :=
  tricrystalTraceCLM.comp tricrystalH2DerivToH1CLM

theorem tricrystalH2DerivTraceCLM_apply (u : TricrystalH2) (j : Fin 3) :
    tricrystalH2DerivTraceCLM u j = halfLineH2Deriv (u j) 0 := by
  rw [tricrystalH2DerivTraceCLM, comp_apply, tricrystalTraceCLM_apply,
    tricrystalH2DerivToH1CLM_apply]
  exact (TauCeti.Wkp.halfLineH2Deriv_def (u j) 0).symm

theorem tricrystalL2_inner_eq (u v : TricrystalL2) :
    ⟪u, v⟫_ℝ = ∑ j : Fin 3, ⟪u j, v j⟫_ℝ := by
  rw [PiLp.inner_apply]

theorem tricrystalH1_norm_sq_eq (u : TricrystalH1) :
    ‖u‖ ^ 2 = ‖tricrystalH1ToL2CLM u‖ ^ 2 + ‖tricrystalH1DerivCLM u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [tricrystalH1ToL2CLM_apply, tricrystalH1DerivCLM_apply]
  exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u j)

/-! ### 2. Permutation-Symmetric and Energy-Zero Subspaces -/

/-- Closed permutation-symmetric subspace `C₁ = {u ∈ L²(Y) : u₀ = u₁ = u₂}` (`\label{trimain}`
and `\label{Appanti}`). -/
def symmetricL2Subspace : Submodule ℝ TricrystalL2 where
  carrier := {u | u 0 = u 1 ∧ u 1 = u 2}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
  smul_mem' r {u} hu := ⟨by simp [hu.1], by simp [hu.2]⟩

theorem mem_symmetricL2Subspace_iff (u : TricrystalL2) :
    u ∈ symmetricL2Subspace ↔ u 0 = u 1 ∧ u 1 = u 2 := by
  rw [symmetricL2Subspace]; rfl

theorem isClosed_symmetricL2Subspace : IsClosed (symmetricL2Subspace : Set TricrystalL2) := by
  have hset : (symmetricL2Subspace : Set TricrystalL2) =
      {u | u 0 = u 1} ∩ {u | u 1 = u 2} := by
    ext u; simp [mem_symmetricL2Subspace_iff]
  rw [hset]
  exact (isClosed_eq (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 1)).inter
    (isClosed_eq (PiLp.continuous_apply 2 _ 1) (PiLp.continuous_apply 2 _ 2))

/-- Closed permutation-symmetric subspace `C₁ ∩ H¹(Y)`. -/
def symmetricH1Subspace : Submodule ℝ TricrystalH1 where
  carrier := {u | u 0 = u 1 ∧ u 1 = u 2}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
  smul_mem' r {u} hu := ⟨by simp [hu.1], by simp [hu.2]⟩

theorem mem_symmetricH1Subspace_iff (u : TricrystalH1) :
    u ∈ symmetricH1Subspace ↔ u 0 = u 1 ∧ u 1 = u 2 := by
  rw [symmetricH1Subspace]; rfl

theorem isClosed_symmetricH1Subspace : IsClosed (symmetricH1Subspace : Set TricrystalH1) := by
  have hset : (symmetricH1Subspace : Set TricrystalH1) =
      {u | u 0 = u 1} ∩ {u | u 1 = u 2} := by
    ext u; simp [mem_symmetricH1Subspace_iff]
  rw [hset]
  exact (isClosed_eq (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 1)).inter
    (isClosed_eq (PiLp.continuous_apply 2 _ 1) (PiLp.continuous_apply 2 _ 2))

/-- Closed symmetric energy subspace `R = (C₁ ∩ H¹(Y)) × C₁` inside `H¹(Y) × L²(Y)`. -/
def symmetricEnergySubspace : Submodule ℝ TricrystalEnergySpace where
  carrier := {w | w.ofLp.1 ∈ symmetricH1Subspace ∧ w.ofLp.2 ∈ symmetricL2Subspace}
  zero_mem' := ⟨symmetricH1Subspace.zero_mem, symmetricL2Subspace.zero_mem⟩
  add_mem' hu hv := ⟨symmetricH1Subspace.add_mem hu.1 hv.1, symmetricL2Subspace.add_mem hu.2 hv.2⟩
  smul_mem' r _ hu := ⟨symmetricH1Subspace.smul_mem r hu.1, symmetricL2Subspace.smul_mem r hu.2⟩

theorem mem_symmetricEnergySubspace_iff (w : TricrystalEnergySpace) :
    w ∈ symmetricEnergySubspace ↔
      w.ofLp.1 ∈ symmetricH1Subspace ∧ w.ofLp.2 ∈ symmetricL2Subspace := by
  rw [symmetricEnergySubspace]; rfl

theorem isClosed_symmetricEnergySubspace :
    IsClosed (symmetricEnergySubspace : Set TricrystalEnergySpace) := by
  have hf : Continuous (fun w : TricrystalEnergySpace ↦ w.ofLp.1) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hs : Continuous (fun w : TricrystalEnergySpace ↦ w.ofLp.2) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
  exact (isClosed_symmetricH1Subspace.preimage hf).inter (isClosed_symmetricL2Subspace.preimage hs)

/-- The Kirchhoff trace-zero subspace `E₀(Y) = {u ∈ H¹(Y) : ∑ j, c_j u_j(0+) = 0}` for `λ = 0`
(the energy domain for the Kirchhoff δ'-condition). -/
def energyZeroSubspace (c : Fin 3 → ℝ) : Submodule ℝ TricrystalH1 where
  carrier := {u | ∑ j : Fin 3, c j * halfLineEval (u j) 0 = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    have hadd : ∀ j : Fin 3,
        c j * halfLineEval ((u + v) j) 0 =
          c j * halfLineEval (u j) 0 + c j * halfLineEval (v j) 0 := fun j ↦ by
      rw [PiLp.add_apply, W1p.halfLineEval_add, mul_add]
    change ∑ j : Fin 3, c j * halfLineEval ((u + v) j) 0 = 0
    simp_rw [hadd, Finset.sum_add_distrib]
    change (∑ j : Fin 3, c j * halfLineEval (u j) 0) +
      (∑ j : Fin 3, c j * halfLineEval (v j) 0) = 0
    rw [hu, hv, add_zero]
  smul_mem' r {u} hu := by
    have hsmul : ∀ j : Fin 3,
        c j * halfLineEval ((r • u) j) 0 = r * (c j * halfLineEval (u j) 0) := fun j ↦ by
      rw [WithLp.ofLp_smul 2, Pi.smul_apply, W1p.halfLineEval_smul]
      ring
    change ∑ j : Fin 3, c j * halfLineEval ((r • u) j) 0 = 0
    simp_rw [hsmul, ← Finset.mul_sum]
    change r * (∑ j : Fin 3, c j * halfLineEval (u j) 0) = 0
    rw [hu, mul_zero]

theorem mem_energyZeroSubspace_iff (c : Fin 3 → ℝ) (u : TricrystalH1) :
    u ∈ energyZeroSubspace c ↔ ∑ j : Fin 3, c j * halfLineEval (u j) 0 = 0 := by
  rw [energyZeroSubspace]; rfl

theorem isClosed_energyZeroSubspace (c : Fin 3 → ℝ) :
    IsClosed (energyZeroSubspace c : Set TricrystalH1) := by
  let L : TricrystalH1 →L[ℝ] ℝ :=
    ∑ j : Fin 3, c j • (halfLineEvalCLM 0 le_rfl).comp (PiLp.proj 2 (fun _ : Fin 3 ↦ HalfLineH1) j)
  have hker : (energyZeroSubspace c : Set TricrystalH1) = L ⁻¹' {0} := by
    ext u
    simp only [SetLike.mem_coe, mem_energyZeroSubspace_iff, Set.mem_preimage, Set.mem_singleton_iff,
      L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, TauCeti.W1p.halfLineEvalCLM_apply,
      smul_eq_mul]
  rw [hker]
  exact isClosed_singleton.preimage L.continuous

/-- Closed phase subspace `E₀(Y) × L²(Y)` for the well-posed Kirchhoff (`λ = 0`) flow. -/
def energyZeroProductSubspace (c : Fin 3 → ℝ) : Submodule ℝ TricrystalEnergySpace where
  carrier := {w | w.ofLp.1 ∈ energyZeroSubspace c}
  zero_mem' := (energyZeroSubspace c).zero_mem
  add_mem' hu hv := (energyZeroSubspace c).add_mem hu hv
  smul_mem' r _ hw := (energyZeroSubspace c).smul_mem r hw

theorem mem_energyZeroProductSubspace_iff (c : Fin 3 → ℝ) (w : TricrystalEnergySpace) :
    w ∈ energyZeroProductSubspace c ↔ w.ofLp.1 ∈ energyZeroSubspace c := by
  rw [energyZeroProductSubspace]; rfl

theorem isClosed_energyZeroProductSubspace (c : Fin 3 → ℝ) :
    IsClosed (energyZeroProductSubspace c : Set TricrystalEnergySpace) :=
  (isClosed_energyZeroSubspace c).preimage
    (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _))

/-! ### 3. δ'-Interaction Domains and Operators on `L²(Y)` and `L²(Y; ℂ)` -/

/-- Boundary condition for the closed symmetric minimal operator `D(T)` (`\eqref{tricr2}`):
`c₁ v₁'(0+) = c₂ v₂'(0+) = c₃ v₃'(0+) = 0` and `∑ c_j v_j(0+) = 0`. -/
@[expose] def InTricrystalSymDom (c : Fin 3 → ℝ) (u : TricrystalH2) : Prop :=
  (∀ j : Fin 3, c j * halfLineH2Deriv (u j) 0 = 0) ∧
    ∑ j : Fin 3, c j * halfLineH2Val (u j) 0 = 0

/-- Boundary condition for the δ'-interaction self-adjoint domain `D(T_λ)` (`\eqref{tricr3}`):
`c₁ u₁'(0+) = c₂ u₂'(0+) = c₃ u₃'(0+)` and `∑ c_j u_j(0+) = λ c₁ u₁'(0+)`. -/
@[expose] def InTricrystalDeltaPrimeDom (c : Fin 3 → ℝ) (lam : ℝ) (u : TricrystalH2) : Prop :=
  c 0 * halfLineH2Deriv (u 0) 0 = c 1 * halfLineH2Deriv (u 1) 0 ∧
    c 1 * halfLineH2Deriv (u 1) 0 = c 2 * halfLineH2Deriv (u 2) 0 ∧
    ∑ j : Fin 3, c j * halfLineH2Val (u j) 0 = lam * (c 0 * halfLineH2Deriv (u 0) 0)

/-- Boundary condition for the uncoupled Neumann extension `D(T_∞)`:
`c₁ u₁'(0+) = c₂ u₂'(0+) = c₃ u₃'(0+) = 0`. -/
@[expose] def InTricrystalNeumannDom (c : Fin 3 → ℝ) (u : TricrystalH2) : Prop :=
  ∀ j : Fin 3, c j * halfLineH2Deriv (u j) 0 = 0

theorem inTricrystalSymDom_imp_deltaPrimeDom {c : Fin 3 → ℝ} {lam : ℝ} {u : TricrystalH2}
    (hu : InTricrystalSymDom c u) : InTricrystalDeltaPrimeDom c lam u := by
  refine ⟨(hu.1 0).trans (hu.1 1).symm, (hu.1 1).trans (hu.1 2).symm, ?_⟩
  rw [hu.2, hu.1 0, mul_zero]

theorem inTricrystalSymDom_imp_neumannDom {c : Fin 3 → ℝ} {u : TricrystalH2}
    (hu : InTricrystalSymDom c u) : InTricrystalNeumannDom c u := hu.1

private def h2SubmoduleFromPred (P : TricrystalH2 → Prop)
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hsmul : ∀ (r : ℝ) u, P u → P (r • u)) : Submodule ℝ TricrystalL2 where
  carrier := {x | ∃ u : TricrystalH2, P u ∧ tricrystalH2ToL2CLM u = x}
  zero_mem' := ⟨0, h0, map_zero tricrystalH2ToL2CLM⟩
  add_mem' {x y} hx hy := by
    obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨u + v, hadd u v hu hv, map_add tricrystalH2ToL2CLM u v⟩
  smul_mem' r {x} hx := by
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨r • u, hsmul r u hu, map_smul tricrystalH2ToL2CLM r u⟩

private theorem mem_h2SubmoduleFromPred {P : TricrystalH2 → Prop}
    {h0 : P 0} {hadd : ∀ u v, P u → P v → P (u + v)}
    {hsmul : ∀ (r : ℝ) u, P u → P (r • u)} {x : TricrystalL2} :
    x ∈ h2SubmoduleFromPred P h0 hadd hsmul ↔
      ∃ u : TricrystalH2, P u ∧ tricrystalH2ToL2CLM u = x :=
  Iff.rfl

/-- The domain `D(T)` as a real submodule of `L²(Y)`. -/
def tricrystalSymDom (c : Fin 3 → ℝ) : Submodule ℝ TricrystalL2 :=
  h2SubmoduleFromPred (InTricrystalSymDom c)
    ⟨fun j ↦ by simp, by simp⟩
    (fun u v hu hv ↦
      ⟨fun j ↦ by
          rw [PiLp.add_apply, TauCeti.Wkp.halfLineH2Deriv_add, mul_add, hu.1 j, hv.1 j, add_zero],
        by
          have hval : ∀ j : Fin 3,
              c j * halfLineH2Val ((u + v) j) 0 =
                c j * halfLineH2Val (u j) 0 + c j * halfLineH2Val (v j) 0 := fun j ↦ by
            rw [PiLp.add_apply, TauCeti.Wkp.halfLineH2Val_add, mul_add]
          simp_rw [hval, Finset.sum_add_distrib]
          rw [hu.2, hv.2, add_zero]⟩)
    (fun r u hu ↦
      ⟨fun j ↦ by
          rw [WithLp.ofLp_smul 2, Pi.smul_apply, TauCeti.Wkp.halfLineH2Deriv_smul]
          calc c j * (r * halfLineH2Deriv (u j) 0)
              = r * (c j * halfLineH2Deriv (u j) 0) := by ring
            _ = 0 := by rw [hu.1 j, mul_zero],
        by
          have hval : ∀ j : Fin 3,
              c j * halfLineH2Val ((r • u) j) 0 = r * (c j * halfLineH2Val (u j) 0) := fun j ↦ by
            rw [WithLp.ofLp_smul 2, Pi.smul_apply, TauCeti.Wkp.halfLineH2Val_smul]
            ring
          simp_rw [hval, ← Finset.mul_sum, hu.2, mul_zero]⟩)

/-- The domain `D(T_λ)` as a real submodule of `L²(Y)`. -/
def tricrystalDeltaPrimeDom (c : Fin 3 → ℝ) (lam : ℝ) : Submodule ℝ TricrystalL2 :=
  h2SubmoduleFromPred (InTricrystalDeltaPrimeDom c lam)
    ⟨by simp, by simp, by simp⟩
    (fun u v hu hv ↦
      ⟨by
          rw [PiLp.add_apply, PiLp.add_apply, TauCeti.Wkp.halfLineH2Deriv_add,
            TauCeti.Wkp.halfLineH2Deriv_add, mul_add, mul_add, hu.1, hv.1],
       by
          rw [PiLp.add_apply, PiLp.add_apply, TauCeti.Wkp.halfLineH2Deriv_add,
            TauCeti.Wkp.halfLineH2Deriv_add, mul_add, mul_add, hu.2.1, hv.2.1],
       by
          have hval : ∀ j : Fin 3,
              c j * halfLineH2Val ((u + v) j) 0 =
                c j * halfLineH2Val (u j) 0 + c j * halfLineH2Val (v j) 0 := fun j ↦ by
            rw [PiLp.add_apply, TauCeti.Wkp.halfLineH2Val_add, mul_add]
          simp_rw [hval, Finset.sum_add_distrib]
          rw [PiLp.add_apply, TauCeti.Wkp.halfLineH2Deriv_add, mul_add, mul_add, hu.2.2, hv.2.2]⟩)
    (fun r u hu ↦
      ⟨by
          have hd : ∀ j : Fin 3,
              halfLineH2Deriv ((r • u) j) 0 = r * halfLineH2Deriv (u j) 0 := fun j ↦ by
            rw [WithLp.ofLp_smul 2, Pi.smul_apply, TauCeti.Wkp.halfLineH2Deriv_smul]
          rw [hd 0, hd 1]
          calc c 0 * (r * halfLineH2Deriv (u 0) 0)
              = r * (c 0 * halfLineH2Deriv (u 0) 0) := by ring
            _ = r * (c 1 * halfLineH2Deriv (u 1) 0) := by rw [hu.1]
            _ = c 1 * (r * halfLineH2Deriv (u 1) 0) := by ring,
       by
          have hd : ∀ j : Fin 3,
              halfLineH2Deriv ((r • u) j) 0 = r * halfLineH2Deriv (u j) 0 := fun j ↦ by
            rw [WithLp.ofLp_smul 2, Pi.smul_apply, TauCeti.Wkp.halfLineH2Deriv_smul]
          rw [hd 1, hd 2]
          calc c 1 * (r * halfLineH2Deriv (u 1) 0)
              = r * (c 1 * halfLineH2Deriv (u 1) 0) := by ring
            _ = r * (c 2 * halfLineH2Deriv (u 2) 0) := by rw [hu.2.1]
            _ = c 2 * (r * halfLineH2Deriv (u 2) 0) := by ring,
       by
          have hval : ∀ j : Fin 3,
              c j * halfLineH2Val ((r • u) j) 0 = r * (c j * halfLineH2Val (u j) 0) := fun j ↦ by
            rw [WithLp.ofLp_smul 2, Pi.smul_apply, TauCeti.Wkp.halfLineH2Val_smul]
            ring
          have hd : halfLineH2Deriv ((r • u) 0) 0 = r * halfLineH2Deriv (u 0) 0 := by
            rw [WithLp.ofLp_smul 2, Pi.smul_apply, TauCeti.Wkp.halfLineH2Deriv_smul]
          simp_rw [hval, ← Finset.mul_sum, hu.2.2, hd]
          ring⟩)

/-- The uncoupled Neumann domain `D(T_∞)` as a real submodule of `L²(Y)`. -/
def tricrystalNeumannDom (c : Fin 3 → ℝ) : Submodule ℝ TricrystalL2 :=
  h2SubmoduleFromPred (InTricrystalNeumannDom c)
    (fun j ↦ by simp)
    (fun u v hu hv j ↦ by
      rw [PiLp.add_apply, TauCeti.Wkp.halfLineH2Deriv_add, mul_add, hu j, hv j, add_zero])
    (fun r u hu j ↦ by
      rw [WithLp.ofLp_smul 2, Pi.smul_apply, TauCeti.Wkp.halfLineH2Deriv_smul]
      calc c j * (r * halfLineH2Deriv (u j) 0) = r * (c j * halfLineH2Deriv (u j) 0) := by ring
        _ = 0 := by rw [hu j, mul_zero])

theorem mem_tricrystalSymDom_iff (c : Fin 3 → ℝ) (x : TricrystalL2) :
    x ∈ tricrystalSymDom c ↔
      ∃ u : TricrystalH2, InTricrystalSymDom c u ∧ tricrystalH2ToL2CLM u = x := by
  rw [tricrystalSymDom]
  exact mem_h2SubmoduleFromPred

theorem mem_tricrystalDeltaPrimeDom_iff (c : Fin 3 → ℝ) (lam : ℝ) (x : TricrystalL2) :
    x ∈ tricrystalDeltaPrimeDom c lam ↔
      ∃ u : TricrystalH2, InTricrystalDeltaPrimeDom c lam u ∧ tricrystalH2ToL2CLM u = x := by
  rw [tricrystalDeltaPrimeDom]
  exact mem_h2SubmoduleFromPred

theorem mem_tricrystalNeumannDom_iff (c : Fin 3 → ℝ) (x : TricrystalL2) :
    x ∈ tricrystalNeumannDom c ↔
      ∃ u : TricrystalH2, InTricrystalNeumannDom c u ∧ tricrystalH2ToL2CLM u = x := by
  rw [tricrystalNeumannDom]
  exact mem_h2SubmoduleFromPred

theorem tricrystalSymDom_le_deltaPrimeDom (c : Fin 3 → ℝ) (lam : ℝ) :
    tricrystalSymDom c ≤ tricrystalDeltaPrimeDom c lam := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := (mem_tricrystalSymDom_iff c x).mp hx
  exact (mem_tricrystalDeltaPrimeDom_iff c lam _).mpr
    ⟨u, inTricrystalSymDom_imp_deltaPrimeDom hu, rfl⟩

theorem tricrystalSymDom_le_neumannDom (c : Fin 3 → ℝ) :
    tricrystalSymDom c ≤ tricrystalNeumannDom c := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := (mem_tricrystalSymDom_iff c x).mp hx
  exact (mem_tricrystalNeumannDom_iff c _).mpr ⟨u, inTricrystalSymDom_imp_neumannDom hu, rfl⟩

/-- Formal differential operator `u ↦ (-c_j^2 u_j'')_{j=0}^2 : H²(Y) →L[ℝ] L²(Y)`. -/
def tricrystalSecondDerivCLM (c : Fin 3 → ℝ) : TricrystalH2 →L[ℝ] TricrystalL2 where
  toFun u := WithLp.toLp 2 fun j ↦ (-(c j ^ 2)) • halfLineH2SecondDerivL (u j)
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    funext j
    rw [WithLp.ofLp_toLp, PiLp.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, PiLp.add_apply,
      map_add, smul_add]
  map_smul' r u := by
    apply WithLp.ofLp_injective 2
    funext j
    rw [RingHom.id_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul 2, Pi.smul_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_smul 2, Pi.smul_apply, map_smul, smul_comm]
  cont :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ (continuous_const_smul (-(c j ^ 2))).comp
        (halfLineH2SecondDerivL.continuous.comp (PiLp.continuous_apply 2 _ j)))

theorem tricrystalSecondDerivCLM_apply (c : Fin 3 → ℝ) (u : TricrystalH2) (j : Fin 3) :
    tricrystalSecondDerivCLM c u j = (-(c j ^ 2)) • halfLineH2SecondDerivL (u j) := by
  rw [tricrystalSecondDerivCLM]
  rfl

private def h2LiftOp {P : TricrystalH2 → Prop}
    (D : Submodule ℝ TricrystalL2)
    (hmem : ∀ {x : TricrystalL2}, x ∈ D ↔ ∃ u : TricrystalH2, P u ∧ tricrystalH2ToL2CLM u = x)
    (T : TricrystalH2 →L[ℝ] TricrystalL2) : TricrystalL2 →ₗ.[ℝ] TricrystalL2 where
  domain := D
  toFun :=
    { toFun := fun x ↦ T (Classical.choose (hmem.mp x.property))
      map_add' := fun x y ↦ by
        have hx := (Classical.choose_spec (hmem.mp x.property)).2
        have hy := (Classical.choose_spec (hmem.mp y.property)).2
        have hxy := (Classical.choose_spec (hmem.mp (x + y).property)).2
        have hu : Classical.choose (hmem.mp (x + y).property) =
            Classical.choose (hmem.mp x.property) + Classical.choose (hmem.mp y.property) :=
          injective_tricrystalH2ToL2CLM (by rw [map_add, hx, hy, hxy]; rfl)
        rw [hu, map_add]
      map_smul' := fun r x ↦ by
        have hx := (Classical.choose_spec (hmem.mp x.property)).2
        have hrx := (Classical.choose_spec (hmem.mp (r • x).property)).2
        have hu : Classical.choose (hmem.mp (r • x).property) =
            r • Classical.choose (hmem.mp x.property) :=
          injective_tricrystalH2ToL2CLM (by rw [map_smul, hx, hrx]; rfl)
        rw [hu, map_smul, RingHom.id_apply] }

private theorem h2LiftOp_domain {P : TricrystalH2 → Prop}
    (D : Submodule ℝ TricrystalL2)
    (hmem : ∀ {x : TricrystalL2}, x ∈ D ↔ ∃ u : TricrystalH2, P u ∧ tricrystalH2ToL2CLM u = x)
    (T : TricrystalH2 →L[ℝ] TricrystalL2) :
    (h2LiftOp D hmem T).domain = D := rfl

private theorem h2LiftOp_apply {P : TricrystalH2 → Prop}
    (D : Submodule ℝ TricrystalL2)
    (hmem : ∀ {x : TricrystalL2}, x ∈ D ↔ ∃ u : TricrystalH2, P u ∧ tricrystalH2ToL2CLM u = x)
    (T : TricrystalH2 →L[ℝ] TricrystalL2) (u : TricrystalH2)
    (hx : tricrystalH2ToL2CLM u ∈ D) :
    h2LiftOp D hmem T ⟨tricrystalH2ToL2CLM u, hx⟩ = T u := by
  dsimp only [h2LiftOp, LinearPMap.mk_apply, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  exact injective_tricrystalH2ToL2CLM (Classical.choose_spec (hmem.mp hx)).2

/-- Closed symmetric minimal operator `T` on `D(T)` (`\eqref{tricr2}`). -/
def tricrystalLaplacian (c : Fin 3 → ℝ) : TricrystalL2 →ₗ.[ℝ] TricrystalL2 :=
  h2LiftOp (tricrystalSymDom c) (fun {_} ↦ mem_tricrystalSymDom_iff c _)
    (tricrystalSecondDerivCLM c)

/-- δ'-interaction extension `T_λ` on `D(T_λ)` (`\eqref{tricr3}`). -/
def tricrystalLaplacianExt (c : Fin 3 → ℝ) (lam : ℝ) : TricrystalL2 →ₗ.[ℝ] TricrystalL2 :=
  h2LiftOp (tricrystalDeltaPrimeDom c lam) (fun {_} ↦ mem_tricrystalDeltaPrimeDom_iff c lam _)
    (tricrystalSecondDerivCLM c)

/-- Uncoupled Neumann extension `T_∞` on `D(T_∞)` (corresponding to `θ = 0` in von Neumann's
classification). -/
def tricrystalLaplacianNeumann (c : Fin 3 → ℝ) : TricrystalL2 →ₗ.[ℝ] TricrystalL2 :=
  h2LiftOp (tricrystalNeumannDom c) (fun {_} ↦ mem_tricrystalNeumannDom_iff c _)
    (tricrystalSecondDerivCLM c)

theorem tricrystalLaplacian_domain (c : Fin 3 → ℝ) :
    (tricrystalLaplacian c).domain = tricrystalSymDom c := by
  rw [tricrystalLaplacian]; exact h2LiftOp_domain _ _ _

theorem tricrystalLaplacianExt_domain (c : Fin 3 → ℝ) (lam : ℝ) :
    (tricrystalLaplacianExt c lam).domain = tricrystalDeltaPrimeDom c lam := by
  rw [tricrystalLaplacianExt]; exact h2LiftOp_domain _ _ _

theorem tricrystalLaplacianNeumann_domain (c : Fin 3 → ℝ) :
    (tricrystalLaplacianNeumann c).domain = tricrystalNeumannDom c := by
  rw [tricrystalLaplacianNeumann]; exact h2LiftOp_domain _ _ _

theorem tricrystalLaplacian_apply {c : Fin 3 → ℝ} {u : TricrystalH2}
    (hx : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacian c).domain) :
    tricrystalLaplacian c ⟨tricrystalH2ToL2CLM u, hx⟩ = tricrystalSecondDerivCLM c u :=
  h2LiftOp_apply _ _ _ u hx

theorem tricrystalLaplacianExt_apply {c : Fin 3 → ℝ} {lam : ℝ} {u : TricrystalH2}
    (hx : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacianExt c lam).domain) :
    tricrystalLaplacianExt c lam ⟨tricrystalH2ToL2CLM u, hx⟩ = tricrystalSecondDerivCLM c u :=
  h2LiftOp_apply _ _ _ u hx

theorem tricrystalLaplacianNeumann_apply {c : Fin 3 → ℝ} {u : TricrystalH2}
    (hx : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacianNeumann c).domain) :
    tricrystalLaplacianNeumann c ⟨tricrystalH2ToL2CLM u, hx⟩ = tricrystalSecondDerivCLM c u :=
  h2LiftOp_apply _ _ _ u hx

theorem tricrystalLaplacian_le_ext (c : Fin 3 → ℝ) (lam : ℝ) :
    tricrystalLaplacian c ≤ tricrystalLaplacianExt c lam := by
  refine ⟨?_, fun x y hxy ↦ ?_⟩
  · rw [tricrystalLaplacian_domain, tricrystalLaplacianExt_domain]
    exact tricrystalSymDom_le_deltaPrimeDom c lam
  · obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalSymDom_iff c _).mp x.property
    have hy_mem : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacianExt c lam).domain := by
      rw [tricrystalLaplacianExt_domain]
      exact (mem_tricrystalDeltaPrimeDom_iff c lam _).mpr
        ⟨u, inTricrystalSymDom_imp_deltaPrimeDom hu, rfl⟩
    have hy : y = ⟨tricrystalH2ToL2CLM u, hy_mem⟩ := Subtype.ext (hxy.symm.trans hu_eq.symm)
    have hx_mem : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacian c).domain := hu_eq ▸ x.property
    have hx : x = ⟨tricrystalH2ToL2CLM u, hx_mem⟩ := Subtype.ext hu_eq.symm
    rw [hx, hy, tricrystalLaplacian_apply hx_mem, tricrystalLaplacianExt_apply hy_mem]

theorem tricrystalLaplacian_le_neumann (c : Fin 3 → ℝ) :
    tricrystalLaplacian c ≤ tricrystalLaplacianNeumann c := by
  refine ⟨?_, fun x y hxy ↦ ?_⟩
  · rw [tricrystalLaplacian_domain, tricrystalLaplacianNeumann_domain]
    exact tricrystalSymDom_le_neumannDom c
  · obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalSymDom_iff c _).mp x.property
    have hy_mem : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacianNeumann c).domain := by
      rw [tricrystalLaplacianNeumann_domain]
      exact (mem_tricrystalNeumannDom_iff c _).mpr ⟨u, inTricrystalSymDom_imp_neumannDom hu, rfl⟩
    have hy : y = ⟨tricrystalH2ToL2CLM u, hy_mem⟩ := Subtype.ext (hxy.symm.trans hu_eq.symm)
    have hx_mem : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacian c).domain := hu_eq ▸ x.property
    have hx : x = ⟨tricrystalH2ToL2CLM u, hx_mem⟩ := Subtype.ext hu_eq.symm
    rw [hx, hy, tricrystalLaplacian_apply hx_mem, tricrystalLaplacianNeumann_apply hy_mem]

private theorem l2_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ 2 μ) : ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, ← sq]

private theorem potentialComp_memLp (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (j : Fin 3) (g : HalfLineL2) :
    MemLp (fun x ↦ V j x * g x) 2 (volume.restrict (halfLineOpens : Set ℝ)) :=
  let M := max 0 (Classical.choose (hVb j))
  have hM : ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ M :=
    (Classical.choose_spec (hVb j)).mono fun _ hx ↦ hx.trans (le_max_right _ _)
  MemLp.of_le ((Lp.memLp g).const_mul M) ((hVm j).mul (Lp.aestronglyMeasurable g))
    (by filter_upwards [hM] with x hx
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (le_max_left (0 : ℝ) _)]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg (g x)))

/-- Bounded measurable multiplication operator `f ↦ (V_j f_j)_{j=0}^2` on `L²(Y)`. -/
def potentialCLM (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    TricrystalL2 →L[ℝ] TricrystalL2 :=
  let M : Fin 3 → ℝ := fun j ↦ max 0 (Classical.choose (hVb j))
  let hM : ∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ M j := fun j ↦
    (Classical.choose_spec (hVb j)).mono fun _ hx ↦ hx.trans (le_max_right _ _)
  let compLM (j : Fin 3) : HalfLineL2 →ₗ[ℝ] HalfLineL2 :=
    { toFun := fun g ↦ (potentialComp_memLp V hVm hVb j g).toLp (fun x ↦ V j x * g x)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (potentialComp_memLp V hVm hVb j (f + g)),
          MemLp.coeFn_toLp (potentialComp_memLp V hVm hVb j f),
          MemLp.coeFn_toLp (potentialComp_memLp V hVm hVb j g),
          Lp.coeFn_add f g,
          Lp.coeFn_add ((potentialComp_memLp V hVm hVb j f).toLp _)
            ((potentialComp_memLp V hVm hVb j g).toLp _)]
          with x hfg hf hg hadd hadd2
        rw [hfg, hadd2, Pi.add_apply, hf, hg, hadd, Pi.add_apply, mul_add]
      map_smul' := fun r f ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (potentialComp_memLp V hVm hVb j (r • f)),
          MemLp.coeFn_toLp (potentialComp_memLp V hVm hVb j f), Lp.coeFn_smul r f,
          Lp.coeFn_smul r ((potentialComp_memLp V hVm hVb j f).toLp _)]
          with x hrf hf hsm hsm2
        rw [hrf, RingHom.id_apply, hsm2, Pi.smul_apply, hf, hsm, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
  let hcomp_bound : ∀ j : Fin 3, ∀ g : HalfLineL2, ‖compLM j g‖ ≤ M j * ‖g‖ := fun j g ↦ by
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_max_left (0 : ℝ) _) (norm_nonneg _))).mp ?_
    rw [mul_pow, l2_norm_sq_eq_integral_sq, l2_norm_sq_eq_integral_sq, ← integral_const_mul]
    refine integral_mono_ae ?_ ?_ ?_
    · exact (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    · exact ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)).const_mul _
    · filter_upwards [MemLp.coeFn_toLp (potentialComp_memLp V hVm hVb j g), hM j] with x hx hVx
      dsimp only [compLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hx, mul_pow]
      exact mul_le_mul_of_nonneg_right (by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hVx 2) (sq_nonneg _)
  let comp (j : Fin 3) : HalfLineL2 →L[ℝ] HalfLineL2 :=
    LinearMap.mkContinuous (compLM j) (M j) (hcomp_bound j)
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun j ↦ comp j (u j)
      map_add' := fun u v ↦ by ext j : 1; simp [map_add]
      map_smul' := fun r u ↦ by ext j : 1; simp [map_smul] }
    (M 0 + M 1 + M 2) fun u ↦ by
      have hMnn : ∀ j, 0 ≤ M j := fun j ↦ le_max_left (0 : ℝ) _
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hcomp : ∀ j : Fin 3,
          ‖comp j (u j)‖ ^ 2 ≤ (M 0 + M 1 + M 2) ^ 2 * ‖u j‖ ^ 2 := fun j ↦ by
        have h1 : ‖comp j (u j)‖ ≤ M j * ‖u j‖ :=
          (comp j).le_opNorm (u j) |>.trans
            (mul_le_mul_of_nonneg_right
              (LinearMap.mkContinuous_norm_le (compLM j) (hMnn j) (hcomp_bound j))
              (norm_nonneg _))
        have h2 : M j * ‖u j‖ ≤ (M 0 + M 1 + M 2) * ‖u j‖ := by
          fin_cases j <;>
            exact mul_le_mul_of_nonneg_right (by linarith [hMnn 0, hMnn 1, hMnn 2]) (norm_nonneg _)
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hcomp j

theorem potentialCLM_apply_ae (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (u : TricrystalL2) (j : Fin 3) :
    (potentialCLM V hVm hVb u j : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ V j x * (u j : ℝ → ℝ) x := by
  rw [potentialCLM, LinearMap.mkContinuous_apply]
  change (((WithLp.toLp 2 fun j ↦ _) j : HalfLineL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] _
  rw [PiLp.toLp_apply, LinearMap.mkContinuous_apply]
  dsimp only
  exact MemLp.coeFn_toLp (potentialComp_memLp V hVm hVb j (u j))

/-- Bounded real potential operator `V` is self-adjoint (formally symmetric) on `L²(Y)`. -/
theorem inner_potentialCLM (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (u v : TricrystalL2) :
    ⟪u, potentialCLM V hVm hVb v⟫_ℝ = ⟪potentialCLM V hVm hVb u, v⟫_ℝ := by
  rw [tricrystalL2_inner_eq, tricrystalL2_inner_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [potentialCLM_apply_ae V hVm hVb v j, potentialCLM_apply_ae V hVm hVb u j]
    with x hrv hru
  simp only [hrv, hru, RCLike.inner_apply, conj_trivial]
  ring

/-- Schrödinger operator `L_λ = T_λ + V` (`W_λ`, `L_λ`) on `D(T_λ)`. -/
def tricrystalSchrodingerOp (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    TricrystalL2 →ₗ.[ℝ] TricrystalL2 :=
  (potentialCLM V hVm hVb).toLinearMap +ᵥ tricrystalLaplacianExt c lam

/-- Minimal symmetric Schrödinger operator `T̃ = T + V` on `D(T)` (`\eqref{tricry6}`). -/
def tricrystalSymSchrodingerOp (c : Fin 3 → ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    TricrystalL2 →ₗ.[ℝ] TricrystalL2 :=
  (potentialCLM V hVm hVb).toLinearMap +ᵥ tricrystalLaplacian c

theorem tricrystalSchrodingerOp_domain (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    (tricrystalSchrodingerOp c lam V hVm hVb).domain = tricrystalDeltaPrimeDom c lam := by
  rw [tricrystalSchrodingerOp, LinearPMap.vadd_domain, tricrystalLaplacianExt_domain]

theorem tricrystalSymSchrodingerOp_domain (c : Fin 3 → ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    (tricrystalSymSchrodingerOp c V hVm hVb).domain = tricrystalSymDom c := by
  rw [tricrystalSymSchrodingerOp, LinearPMap.vadd_domain, tricrystalLaplacian_domain]

theorem tricrystalSchrodingerOp_apply {c : Fin 3 → ℝ} {lam : ℝ} {V : Fin 3 → ℝ → ℝ}
    {hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0))}
    {hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C}
    {u : TricrystalH2}
    (hx : tricrystalH2ToL2CLM u ∈ (tricrystalSchrodingerOp c lam V hVm hVb).domain) :
    tricrystalSchrodingerOp c lam V hVm hVb ⟨tricrystalH2ToL2CLM u, hx⟩ =
      potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) + tricrystalSecondDerivCLM c u := by
  change potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) +
      tricrystalLaplacianExt c lam ⟨tricrystalH2ToL2CLM u, hx⟩ = _
  rw [tricrystalLaplacianExt_apply hx]

theorem tricrystalSymSchrodingerOp_apply {c : Fin 3 → ℝ} {V : Fin 3 → ℝ → ℝ}
    {hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0))}
    {hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C}
    {u : TricrystalH2}
    (hx : tricrystalH2ToL2CLM u ∈ (tricrystalSymSchrodingerOp c V hVm hVb).domain) :
    tricrystalSymSchrodingerOp c V hVm hVb ⟨tricrystalH2ToL2CLM u, hx⟩ =
      potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) + tricrystalSecondDerivCLM c u := by
  change potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) +
      tricrystalLaplacian c ⟨tricrystalH2ToL2CLM u, hx⟩ = _
  rw [tricrystalLaplacian_apply hx]

theorem tricrystalSymSchrodingerOp_le_schrodingerOp (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    tricrystalSymSchrodingerOp c V hVm hVb ≤ tricrystalSchrodingerOp c lam V hVm hVb := by
  have hle := tricrystalLaplacian_le_ext c lam
  refine ⟨?_, fun x y hxy ↦ ?_⟩
  · rw [tricrystalSymSchrodingerOp_domain, tricrystalSchrodingerOp_domain,
      ← tricrystalLaplacian_domain, ← tricrystalLaplacianExt_domain]
    exact hle.1
  · change potentialCLM V hVm hVb (x : TricrystalL2) + tricrystalLaplacian c x =
      potentialCLM V hVm hVb (y : TricrystalL2) + tricrystalLaplacianExt c lam y
    rw [hxy, hle.2 hxy]

/-! ### 4. Hilbert Complexification Bridges for `LinearPMap.complexifyL2` and Morse Index -/

theorem complexifyL2_vadd {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (B : X →L[ℝ] X) (A : X →ₗ.[ℝ] X) :
    (B.toLinearMap +ᵥ A).complexifyL2 = B.complexifyL2.toLinearMap +ᵥ A.complexifyL2 := by
  refine LinearPMap.ext ?_ fun z _ _ ↦ ?_
  · ext z
    simp only [LinearPMap.mem_complexifyL2_domain, LinearPMap.vadd_domain]
  · apply WithLp.ofLp_injective 2
    ext <;> simp [LinearPMap.vadd_apply]

theorem le_complexifyL2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : X →ₗ.[ℝ] X} (hAB : A ≤ B) : A.complexifyL2 ≤ B.complexifyL2 := by
  refine ⟨fun z hz ↦ ?_, fun z w hzw ↦ ?_⟩
  · rw [LinearPMap.mem_complexifyL2_domain] at hz ⊢
    exact ⟨hAB.1 hz.1, hAB.1 hz.2⟩
  · apply WithLp.ofLp_injective 2
    ext
    · simpa only [LinearPMap.complexifyL2_apply_re] using
        hAB.2 (congrArg (fun p ↦ p.ofLp.re) hzw)
    · simpa only [LinearPMap.complexifyL2_apply_im] using
        hAB.2 (congrArg (fun p ↦ p.ofLp.im) hzw)

theorem complexifyL2_hasLowerBound {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A : X →ₗ.[ℝ] X} {γ : ℝ} (hγ : A.HasLowerBound γ) :
    A.complexifyL2.HasLowerBound γ := by
  intro z
  rw [RCLike.re_to_complex, WithLp.complexification_re_inner, WithLp.complexification_norm_sq_eq,
    mul_add, LinearPMap.complexifyL2_apply_re, LinearPMap.complexifyL2_apply_im]
  exact add_le_add (hγ ⟨z.1.ofLp.re, ((A.mem_complexifyL2_domain _).1 z.property).1⟩)
    (hγ ⟨z.1.ofLp.im, ((A.mem_complexifyL2_domain _).1 z.property).2⟩)

/-- Canonical `ℂ`-linear topological equivalence
`WithLp 2 (Complexification X) ≃L[ℂ] Complexification X` relating the Hilbert-norm
complexification (`LinearPMap.complexifyL2`) to the Taylor-norm complexification
(`LinearPMap.complexify`). -/
def complexificationL2ToTaylorCLE (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    WithLp 2 (Complexification X) ≃L[ℂ] Complexification X :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := fun z ↦ z.ofLp
      invFun := fun z ↦ WithLp.toLp 2 z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    2 2
    (fun z ↦ by
      have hre : ‖z.ofLp.re‖ ≤ ‖z‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [WithLp.complexification_norm_sq_eq]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have him : ‖z.ofLp.im‖ ≤ ‖z‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [WithLp.complexification_norm_sq_eq]
        exact le_add_of_nonneg_left (sq_nonneg _)
      change ‖z.ofLp‖ ≤ 2 * ‖z‖
      exact (Complexification.norm_le_norm_re_add_norm_im z.ofLp).trans (by linarith))
    (fun z ↦ by
      have hre : ‖z.re‖ ≤ ‖z‖ := Complexification.norm_re_le z
      have him : ‖z.im‖ ≤ ‖z‖ := Complexification.norm_im_le z
      change ‖WithLp.toLp 2 z‖ ≤ 2 * ‖z‖
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le (norm_nonneg _))).mp ?_
      rw [WithLp.complexification_norm_sq_eq, WithLp.ofLp_toLp, mul_pow]
      nlinarith [sq_nonneg ‖z.re‖, sq_nonneg ‖z.im‖,
        pow_le_pow_left₀ (norm_nonneg z.re) hre 2, pow_le_pow_left₀ (norm_nonneg z.im) him 2])

theorem complexificationL2ToTaylorCLE_apply {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (z : WithLp 2 (Complexification X)) :
    complexificationL2ToTaylorCLE X z = z.ofLp := by
  rw [complexificationL2ToTaylorCLE]; rfl

theorem complexificationL2ToTaylorCLE_symm_apply {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (z : Complexification X) :
    (complexificationL2ToTaylorCLE X).symm z = WithLp.toLp 2 z := by
  rw [complexificationL2ToTaylorCLE]; rfl

theorem mem_resolventSet_complexifyL2_iff_complexify {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →ₗ.[ℝ] X) (z : ℂ) :
    z ∈ A.complexifyL2.resolventSet ↔ z ∈ A.complexify.resolventSet := by
  let e := complexificationL2ToTaylorCLE X
  have he_re : ∀ x, (e x).re = x.ofLp.re := fun x ↦ by
    rw [show e x = x.ofLp from complexificationL2ToTaylorCLE_apply x]
  have he_im : ∀ x, (e x).im = x.ofLp.im := fun x ↦ by
    rw [show e x = x.ofLp from complexificationL2ToTaylorCLE_apply x]
  have hes_re : ∀ x, ((e.symm x).ofLp).re = x.re := fun x ↦ by
    rw [show e.symm x = WithLp.toLp 2 x from complexificationL2ToTaylorCLE_symm_apply x,
      WithLp.ofLp_toLp]
  have hes_im : ∀ x, ((e.symm x).ofLp).im = x.im := fun x ↦ by
    rw [show e.symm x = WithLp.toLp 2 x from complexificationL2ToTaylorCLE_symm_apply x,
      WithLp.ofLp_toLp]
  rw [LinearPMap.mem_resolventSet_iff, LinearPMap.mem_resolventSet_iff]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨e.toContinuousLinearMap.comp (R.comp e.symm.toContinuousLinearMap), ?_⟩
    rw [LinearPMap.isResolventAt_iff_forall_mem_graph] at hR ⊢
    refine ⟨fun w ↦ ?_, fun ⟨p, q⟩ hp ↦ ?_⟩
    · have hw := (A.mem_graph_complexifyL2_iff _ _).mp (hR.1 (e.symm w))
      rw [A.mem_graph_complexify_iff]
      have hdiff : z • e (R (e.symm w)) - w = e (z • R (e.symm w) - e.symm w) := by
        rw [map_sub, map_smul, e.apply_symm_apply]
      refine ⟨?_, ?_⟩
      · simpa only [comp_apply, ContinuousLinearEquiv.coe_coe, hdiff, he_re] using hw.1
      · simpa only [comp_apply, ContinuousLinearEquiv.coe_coe, hdiff, he_im] using hw.2
    · rw [A.mem_graph_complexify_iff] at hp
      have hp' : (e.symm p, e.symm q) ∈ A.complexifyL2.graph := by
        rw [A.mem_graph_complexifyL2_iff]
        exact ⟨by simpa only [hes_re] using hp.1, by simpa only [hes_im] using hp.2⟩
      have hdiff : e.symm (z • p - q) = z • e.symm p - e.symm q := by
        rw [map_sub, map_smul]
      simpa only [comp_apply, ContinuousLinearEquiv.coe_coe, hdiff, e.apply_symm_apply] using
        congrArg e (hR.2 (e.symm p, e.symm q) hp')
  · rintro ⟨R, hR⟩
    refine ⟨e.symm.toContinuousLinearMap.comp (R.comp e.toContinuousLinearMap), ?_⟩
    rw [LinearPMap.isResolventAt_iff_forall_mem_graph] at hR ⊢
    refine ⟨fun w ↦ ?_, fun ⟨p, q⟩ hp ↦ ?_⟩
    · have hw := (A.mem_graph_complexify_iff _ _).mp (hR.1 (e w))
      rw [A.mem_graph_complexifyL2_iff]
      have hdiff : z • e.symm (R (e w)) - w = e.symm (z • R (e w) - e w) := by
        rw [map_sub, map_smul, e.symm_apply_apply]
      refine ⟨?_, ?_⟩
      · simpa only [comp_apply, ContinuousLinearEquiv.coe_coe, hdiff, hes_re] using hw.1
      · simpa only [comp_apply, ContinuousLinearEquiv.coe_coe, hdiff, hes_im] using hw.2
    · rw [A.mem_graph_complexifyL2_iff] at hp
      have hp' : (e p, e q) ∈ A.complexify.graph := by
        rw [A.mem_graph_complexify_iff]
        exact ⟨by simpa only [he_re] using hp.1, by simpa only [he_im] using hp.2⟩
      have hdiff : e (z • p - q) = z • e p - e q := by
        rw [map_sub, map_smul]
      simpa only [comp_apply, ContinuousLinearEquiv.coe_coe, hdiff, e.symm_apply_apply] using
        congrArg e.symm (hR.2 (e p, e q) hp')

theorem spectrum_complexifyL2_eq_complexify {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →ₗ.[ℝ] X) :
    A.complexifyL2.spectrum = A.complexify.spectrum := by
  ext z
  simp only [LinearPMap.mem_spectrum_iff, mem_resolventSet_complexifyL2_iff_complexify]

/-- A self-adjoint operator `A` on a complex Hilbert space has Morse index `k : ℕ` if the range of
its negative spectral projection `E_A((-∞, 0))` has `Module.rank ℂ = k` (matching finite
dimension `k`). -/
@[expose] def HasMorseIndex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (k : ℕ) : Prop :=
  Module.rank ℂ ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).range = (k : Cardinal)

theorem hasMorseIndex_iff_finiteDimensional_finrank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (k : ℕ) :
    HasMorseIndex A hA k ↔
      FiniteDimensional ℂ ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).range ∧
        Module.finrank ℂ ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).range = k := by
  constructor
  · intro h
    have hfd : FiniteDimensional ℂ ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).range :=
      Module.rank_lt_aleph0_iff.mp (h ▸ Cardinal.natCast_lt_aleph0)
    refine ⟨hfd, ?_⟩
    rw [← Nat.cast_inj (R := Cardinal), Module.finrank_eq_rank]
    exact h
  · rintro ⟨_, hk⟩
    rw [HasMorseIndex, ← Module.finrank_eq_rank, hk]

/-! ### 5. Hamiltonian Operators, Stability Definitions, and Criterion Assumptions -/

/-- Domain `D(T) × H¹(Y)` inside `TricrystalEnergySpace = H¹(Y) × L²(Y)` for a base operator
domain `D₀ ≤ L²(Y)`. -/
def energyOpDomain (D₀ : Submodule ℝ TricrystalL2) : Submodule ℝ TricrystalEnergySpace where
  carrier :=
    {w | tricrystalH1ToL2CLM w.ofLp.1 ∈ D₀ ∧
      w.ofLp.2 ∈ LinearMap.range tricrystalH1ToL2CLM.toLinearMap}
  zero_mem' := by
    refine ⟨?_, ⟨0, map_zero tricrystalH1ToL2CLM⟩⟩
    change tricrystalH1ToL2CLM 0 ∈ D₀
    rw [map_zero]
    exact D₀.zero_mem
  add_mem' {w₁ w₂} h₁ h₂ := by
    refine ⟨?_, ?_⟩
    · change tricrystalH1ToL2CLM (w₁.ofLp.1 + w₂.ofLp.1) ∈ D₀
      rw [map_add]
      exact D₀.add_mem h₁.1 h₂.1
    · obtain ⟨v₁, hv₁⟩ := h₁.2; obtain ⟨v₂, hv₂⟩ := h₂.2
      refine ⟨v₁ + v₂, ?_⟩
      change tricrystalH1ToL2CLM (v₁ + v₂) = w₁.ofLp.2 + w₂.ofLp.2
      rw [ContinuousLinearMap.coe_coe] at hv₁ hv₂
      rw [map_add, hv₁, hv₂]
  smul_mem' r {w} hw := by
    refine ⟨?_, ?_⟩
    · change tricrystalH1ToL2CLM (r • w.ofLp.1) ∈ D₀
      rw [map_smul]
      exact D₀.smul_mem r hw.1
    · obtain ⟨v, hv⟩ := hw.2
      refine ⟨r • v, ?_⟩
      change tricrystalH1ToL2CLM (r • v) = r • w.ofLp.2
      rw [ContinuousLinearMap.coe_coe] at hv
      rw [map_smul, hv]

theorem mem_energyOpDomain_iff (D₀ : Submodule ℝ TricrystalL2) (w : TricrystalEnergySpace) :
    w ∈ energyOpDomain D₀ ↔
      tricrystalH1ToL2CLM w.ofLp.1 ∈ D₀ ∧
        w.ofLp.2 ∈ LinearMap.range tricrystalH1ToL2CLM.toLinearMap := by
  rw [energyOpDomain]; rfl

/-- The Hamiltonian generator `J B = (v, -L u)` on `TricrystalEnergySpace = H¹(Y) × L²(Y)` for a
spatial operator `L : L²(Y) →ₗ.[ℝ] L²(Y)`. -/
def hamiltonianGenerator (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2) :
    TricrystalEnergySpace →ₗ.[ℝ] TricrystalEnergySpace where
  domain := energyOpDomain L.domain
  toFun :=
    { toFun := fun w ↦
        WithLp.toLp 2
          ((LinearEquiv.ofInjective tricrystalH1ToL2CLM.toLinearMap
              injective_tricrystalH1ToL2CLM).symm
            ⟨w.1.ofLp.2, ((mem_energyOpDomain_iff L.domain w.1).mp w.property).2⟩,
           -L ⟨tricrystalH1ToL2CLM w.1.ofLp.1,
             ((mem_energyOpDomain_iff L.domain w.1).mp w.property).1⟩)
      map_add' := fun w₁ w₂ ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · change ((LinearEquiv.ofInjective tricrystalH1ToL2CLM.toLinearMap
            injective_tricrystalH1ToL2CLM).symm
            (⟨w₁.1.ofLp.2, ((mem_energyOpDomain_iff L.domain w₁.1).mp w₁.property).2⟩ +
             ⟨w₂.1.ofLp.2, ((mem_energyOpDomain_iff L.domain w₂.1).mp w₂.property).2⟩) :
              TricrystalH1) = _
          rw [map_add]
          rfl
        · have hs :
              (⟨tricrystalH1ToL2CLM (w₁ + w₂).1.ofLp.1,
                ((mem_energyOpDomain_iff L.domain _).mp (w₁ + w₂).property).1⟩ : L.domain) =
              ⟨tricrystalH1ToL2CLM w₁.1.ofLp.1,
                ((mem_energyOpDomain_iff L.domain _).mp w₁.property).1⟩ +
              ⟨tricrystalH1ToL2CLM w₂.1.ofLp.1,
                ((mem_energyOpDomain_iff L.domain _).mp w₂.property).1⟩ :=
            Subtype.ext (map_add tricrystalH1ToL2CLM w₁.1.ofLp.1 w₂.1.ofLp.1)
          change -L ⟨tricrystalH1ToL2CLM (w₁ + w₂).1.ofLp.1, _⟩ =
            -L ⟨tricrystalH1ToL2CLM w₁.1.ofLp.1, _⟩ + -L ⟨tricrystalH1ToL2CLM w₂.1.ofLp.1, _⟩
          rw [hs, L.map_add, neg_add]
      map_smul' := fun r w ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · change ((LinearEquiv.ofInjective tricrystalH1ToL2CLM.toLinearMap
            injective_tricrystalH1ToL2CLM).symm
            (r • ⟨w.1.ofLp.2, ((mem_energyOpDomain_iff L.domain w.1).mp w.property).2⟩) :
              TricrystalH1) = _
          rw [map_smul]
          rfl
        · have hs :
              (⟨tricrystalH1ToL2CLM (r • w).1.ofLp.1,
                ((mem_energyOpDomain_iff L.domain _).mp (r • w).property).1⟩ : L.domain) =
              r • ⟨tricrystalH1ToL2CLM w.1.ofLp.1,
                ((mem_energyOpDomain_iff L.domain _).mp w.property).1⟩ :=
            Subtype.ext (map_smul tricrystalH1ToL2CLM r w.1.ofLp.1)
          change -L ⟨tricrystalH1ToL2CLM (r • w).1.ofLp.1, _⟩ =
            r • (-L ⟨tricrystalH1ToL2CLM w.1.ofLp.1, _⟩)
          rw [hs, L.map_smul, smul_neg] }

private theorem hamiltonianGenerator_domain_aux (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2) :
    (hamiltonianGenerator L).domain = energyOpDomain L.domain := rfl

theorem hamiltonianGenerator_domain (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2) :
    (hamiltonianGenerator L).domain = energyOpDomain L.domain :=
  hamiltonianGenerator_domain_aux L

private theorem hamiltonianGenerator_apply_aux {L : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    {u v : TricrystalH1} (hu : tricrystalH1ToL2CLM u ∈ L.domain)
    (hw : WithLp.toLp 2 (u, tricrystalH1ToL2CLM v) ∈ (hamiltonianGenerator L).domain) :
    hamiltonianGenerator L ⟨WithLp.toLp 2 (u, tricrystalH1ToL2CLM v), hw⟩ =
      WithLp.toLp 2 (v, -L ⟨tricrystalH1ToL2CLM u, hu⟩) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ rfl
  exact (LinearEquiv.ofInjective tricrystalH1ToL2CLM.toLinearMap
    injective_tricrystalH1ToL2CLM).symm_apply_apply v

theorem hamiltonianGenerator_apply {L : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    {u v : TricrystalH1} (hu : tricrystalH1ToL2CLM u ∈ L.domain)
    (hw : WithLp.toLp 2 (u, tricrystalH1ToL2CLM v) ∈ (hamiltonianGenerator L).domain) :
    hamiltonianGenerator L ⟨WithLp.toLp 2 (u, tricrystalH1ToL2CLM v), hw⟩ =
      WithLp.toLp 2 (v, -L ⟨tricrystalH1ToL2CLM u, hu⟩) :=
  hamiltonianGenerator_apply_aux hu hw

/-- Bounded perturbation matrix `Z = [[0, 0], [-V, 0]]` on `H¹(Y) × L²(Y)` (`\eqref{Z}`). -/
def hamiltonianPotentialCLM (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    TricrystalEnergySpace →L[ℝ] TricrystalEnergySpace where
  toFun w := WithLp.toLp 2 (0, -(potentialCLM V hVm hVb (tricrystalH1ToL2CLM w.ofLp.1)))
  map_add' w₁ w₂ := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_add]
    refine Prod.ext (by simp) ?_
    change -(potentialCLM V hVm hVb (tricrystalH1ToL2CLM (w₁ + w₂).ofLp.1)) =
      ((0, -(potentialCLM V hVm hVb (tricrystalH1ToL2CLM w₁.ofLp.1))) +
        (0, -(potentialCLM V hVm hVb (tricrystalH1ToL2CLM w₂.ofLp.1)))).2
    rw [Prod.snd_add, WithLp.ofLp_add, Prod.fst_add, map_add, map_add]
    abel_nf
  map_smul' r w := by
    apply WithLp.ofLp_injective 2
    rw [RingHom.id_apply, WithLp.ofLp_smul]
    refine Prod.ext (by simp) ?_
    simp [WithLp.ofLp_smul, map_smul, smul_neg]
  cont := by
    refine (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk ?_)
    exact (potentialCLM V hVm hVb).continuous.neg.comp
      (tricrystalH1ToL2CLM.continuous.comp
        (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)))

theorem hamiltonianPotentialCLM_apply (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (w : TricrystalEnergySpace) :
    hamiltonianPotentialCLM V hVm hVb w =
      WithLp.toLp 2 (0, -(potentialCLM V hVm hVb (tricrystalH1ToL2CLM w.ofLp.1))) := by
  rw [hamiltonianPotentialCLM]; rfl

theorem hamiltonianGenerator_schrodinger_eq_vadd (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb) =
      (hamiltonianPotentialCLM V hVm hVb).toLinearMap +ᵥ
        hamiltonianGenerator (tricrystalLaplacianExt c lam) := by
  refine LinearPMap.ext ?_ fun w hw₁ hw₂ ↦ ?_
  · rw [LinearPMap.vadd_domain, hamiltonianGenerator_domain, hamiltonianGenerator_domain,
      tricrystalSchrodingerOp_domain, tricrystalLaplacianExt_domain]
  · have hw_snd : w.ofLp.2 ∈ LinearMap.range tricrystalH1ToL2CLM.toLinearMap :=
      ((mem_energyOpDomain_iff _ w).mp hw₁).2
    obtain ⟨v, hv⟩ := hw_snd
    rw [ContinuousLinearMap.coe_coe] at hv
    have hw_eq : w = WithLp.toLp 2 (w.ofLp.1, tricrystalH1ToL2CLM v) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl hv.symm)
    have hu₁ :
        tricrystalH1ToL2CLM w.ofLp.1 ∈ (tricrystalSchrodingerOp c lam V hVm hVb).domain :=
      ((mem_energyOpDomain_iff _ w).mp hw₁).1
    have hu₂ : tricrystalH1ToL2CLM w.ofLp.1 ∈ (tricrystalLaplacianExt c lam).domain := by
      rwa [tricrystalLaplacianExt_domain, ← tricrystalSchrodingerOp_domain]
    have hdom₁ : WithLp.toLp 2 (w.ofLp.1, tricrystalH1ToL2CLM v) ∈
        (hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb)).domain :=
      hw_eq ▸ hw₁
    have hdom₂ : WithLp.toLp 2 (w.ofLp.1, tricrystalH1ToL2CLM v) ∈
        (hamiltonianGenerator (tricrystalLaplacianExt c lam)).domain :=
      hw_eq ▸ hw₂
    have hl :
        hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb) ⟨w, hw₁⟩ =
          hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb)
            ⟨WithLp.toLp 2 (w.ofLp.1, tricrystalH1ToL2CLM v), hdom₁⟩ :=
      congrArg (hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb)) (Subtype.ext hw_eq)
    have hr :
        ((hamiltonianPotentialCLM V hVm hVb).toLinearMap +ᵥ
            hamiltonianGenerator (tricrystalLaplacianExt c lam)) ⟨w, hw₂⟩ =
          hamiltonianPotentialCLM V hVm hVb w +
            hamiltonianGenerator (tricrystalLaplacianExt c lam)
              ⟨WithLp.toLp 2 (w.ofLp.1, tricrystalH1ToL2CLM v), hdom₂⟩ := by
      rw [LinearPMap.vadd_apply]
      exact congrArg (hamiltonianPotentialCLM V hVm hVb w + ·)
        (congrArg (hamiltonianGenerator (tricrystalLaplacianExt c lam)) (Subtype.ext hw_eq))
    rw [hl, hr, hamiltonianGenerator_apply hu₁ hdom₁, hamiltonianGenerator_apply hu₂ hdom₂,
      hamiltonianPotentialCLM_apply]
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by simp) ?_
    change -((potentialCLM V hVm hVb) (tricrystalH1ToL2CLM w.ofLp.1) +
        (tricrystalLaplacianExt c lam) ⟨tricrystalH1ToL2CLM w.ofLp.1, hu₂⟩) =
      -(potentialCLM V hVm hVb) (tricrystalH1ToL2CLM w.ofLp.1) +
        -(tricrystalLaplacianExt c lam) ⟨tricrystalH1ToL2CLM w.ofLp.1, hu₂⟩
    abel

private theorem norm_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (f := Real.sin)
    (fun x _ ↦ (Real.hasDerivAt_sin x).differentiableAt) (fun x _ ↦ by
      rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
    convex_univ (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

private theorem memLp_sin_halfLine (u : HalfLineH1) :
    MemLp (fun x ↦ Real.sin (halfLineEval u x)) 2 (volume.restrict (halfLineOpens : Set ℝ)) := by
  refine (Lp.memLp (W1p.value u)).mono
    (ContinuousOn.aestronglyMeasurable
      ((Real.continuous_sin.comp_continuousOn (W1p.continuousOn_halfLineEval u)).mono
        Ioi_subset_Ici_self) measurableSet_Ioi) ?_
  filter_upwards [W1p.value_ae_eq_halfLineEval u] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hx]
  exact Real.abs_sin_le_abs

private theorem memLp_sin_sub_sin_halfLine (φ : ℝ → ℝ)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioi 0))) (p : HalfLineH1) :
    MemLp (fun x ↦ Real.sin (φ x) - Real.sin (halfLineEval p x + φ x)) 2
      (volume.restrict (halfLineOpens : Set ℝ)) := by
  have hm : AEStronglyMeasurable (fun x ↦ Real.sin (φ x) - Real.sin (halfLineEval p x + φ x))
      (volume.restrict (Ioi 0)) := by
    refine AEStronglyMeasurable.sub (Real.continuous_sin.comp_aestronglyMeasurable hφ) ?_
    exact Real.continuous_sin.comp_aestronglyMeasurable
      ((((W1p.continuousOn_halfLineEval p).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi).add hφ)
  refine (Lp.memLp (W1p.value p)).mono hm ?_
  filter_upwards [W1p.value_ae_eq_halfLineEval p] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hx]
  calc |Real.sin (φ x) - Real.sin (halfLineEval p x + φ x)|
      ≤ |φ x - (halfLineEval p x + φ x)| := norm_sin_sub_sin_le _ _
    _ = |halfLineEval p x| := by
        rw [show φ x - (halfLineEval p x + φ x) = -halfLineEval p x by ring, abs_neg]

/-- Sine-Gordon nonlinearity `F(u, v) = (0, (-sin(u_j))_{j=0}^2)` on `H¹(Y) × L²(Y)`
(`\eqref{stat2}`). -/
def sineGordonNonlinearity (w : TricrystalEnergySpace) : TricrystalEnergySpace :=
  WithLp.toLp 2 (0, WithLp.toLp 2 fun j ↦
    -((memLp_sin_halfLine (w.ofLp.1 j)).toLp fun x ↦ Real.sin (halfLineEval (w.ofLp.1 j) x)))

/-- Perturbed sine-Gordon nonlinearity `F₁(P, Q) = (0, (sin(φ_j) - sin(P_j + φ_j))_{j=0}^2)`
around a profile `φ : Fin 3 → ℝ → ℝ` (`\eqref{akmodel}`). -/
def perturbedSineGordonNonlinearity (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)))
    (w : TricrystalEnergySpace) : TricrystalEnergySpace :=
  WithLp.toLp 2 (0, WithLp.toLp 2 fun j ↦
    (memLp_sin_sub_sin_halfLine (φ j) (hφ j) (w.ofLp.1 j)).toLp
      fun x ↦ Real.sin (φ j x) - Real.sin (halfLineEval (w.ofLp.1 j) x + φ j x))

theorem sineGordonNonlinearity_fst (w : TricrystalEnergySpace) :
    (sineGordonNonlinearity w).ofLp.1 = 0 := by
  rw [sineGordonNonlinearity]

theorem sineGordonNonlinearity_snd_ae (w : TricrystalEnergySpace) (j : Fin 3) :
    ((sineGordonNonlinearity w).ofLp.2 j : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ -Real.sin (halfLineEval (w.ofLp.1 j) x) := by
  rw [sineGordonNonlinearity]
  change ((-(MemLp.toLp _ (memLp_sin_halfLine (w.ofLp.1 j))) : HalfLineL2) : ℝ → ℝ)
    =ᵐ[volume.restrict (Ioi 0)] _
  filter_upwards [Lp.coeFn_neg (MemLp.toLp _ (memLp_sin_halfLine (w.ofLp.1 j))),
    MemLp.coeFn_toLp (memLp_sin_halfLine (w.ofLp.1 j))] with x hneg hval
  rw [hneg, Pi.neg_apply, hval]

theorem perturbedSineGordonNonlinearity_fst (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)))
    (w : TricrystalEnergySpace) :
    (perturbedSineGordonNonlinearity φ hφ w).ofLp.1 = 0 := by
  rw [perturbedSineGordonNonlinearity]

theorem perturbedSineGordonNonlinearity_snd_ae (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)))
    (w : TricrystalEnergySpace) (j : Fin 3) :
    ((perturbedSineGordonNonlinearity φ hφ w).ofLp.2 j : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ Real.sin (φ j x) - Real.sin (halfLineEval (w.ofLp.1 j) x + φ j x) := by
  rw [perturbedSineGordonNonlinearity]
  exact MemLp.coeFn_toLp (memLp_sin_sub_sin_halfLine (φ j) (hφ j) (w.ofLp.1 j))

/-- Spectral stability of an evolution generator `A : X →ₗ.[ℝ] X` (Definition 2.1):
`σ(A_ℂ) ⊆ iℝ`. -/
@[expose] def IsSpectrallyStable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →ₗ.[ℝ] X) : Prop :=
  ∀ z ∈ A.complexify.spectrum, z.re = 0

/-- Spectral instability of an evolution generator `A : X →ₗ.[ℝ] X` (Definition 2.1):
`¬ IsSpectrallyStable A`. -/
@[expose] def IsSpectrallyUnstable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →ₗ.[ℝ] X) : Prop :=
  ¬ IsSpectrallyStable A

/-- Nonlinear orbital instability around an equilibrium `Υ` in `H¹(Y) × L²(Y)` (`\label{nonstab}`)
with respect to mild solutions driven by the free flow `S` of `JE`. -/
@[expose] def IsNonlinearlyUnstable (S : StronglyContinuousSemigroup TricrystalEnergySpace)
    (Υ : TricrystalEnergySpace) : Prop :=
  ∃ ε > 0, ∀ δ > 0, ∃ w₀ : TricrystalEnergySpace, ∃ T > 0, ∃ t₀ ∈ Icc 0 T,
    ∃ w : ℝ → TricrystalEnergySpace,
      ‖Υ - w₀‖ < δ ∧
      FractionalEvolution.IsSemilinearMildSolutionOn S sineGordonNonlinearity w₀ T w ∧
      ε < ‖w t₀ - Υ‖

/-- Nonlinear orbital instability of a profile `φ` in the perturbed coordinates `(P, Q)`
(`u(t) = φ + P(t)`, `v(t) = Q(t)`) in `H¹(Y) × L²(Y)` (`\eqref{akmodel}`). -/
@[expose] def IsPerturbedNonlinearlyUnstable (S : StronglyContinuousSemigroup TricrystalEnergySpace)
    (φ : Fin 3 → ℝ → ℝ) (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0))) :
    Prop :=
  ∃ ε > 0, ∀ δ > 0, ∃ z₀ : TricrystalEnergySpace, ∃ T > 0, ∃ t₀ ∈ Icc 0 T,
    ∃ z : ℝ → TricrystalEnergySpace,
      ‖z₀‖ < δ ∧
      FractionalEvolution.IsSemilinearMildSolutionOn S
        (perturbedSineGordonNonlinearity φ hφ) z₀ T z ∧
      ε < ‖z t₀‖

end Papers.arxiv_2104_09911

end
