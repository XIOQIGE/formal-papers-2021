module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Belief Propagation as
   Diffusion", arXiv:2107.12230v1, https://arxiv.org/abs/2107.12230, DOI:
   https://doi.org/10.1007/978-3-030-80209-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12230.Conservation
public import PaperLib.Order.MobiusInversion.Inversion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Finset.Interval

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Diffusions, Effective Energy Gradient, and Möbius Inversion on $A_0$

Section 4 (first half) of *Belief Propagation as Diffusion* (`arXiv:2107.12230v1`, Olivier Peltre):
differential of global and local free energy, zeta and Möbius automorphisms
$\zeta_0, \mu_0 : A_0 \to A_0$, local Gibbs belief parameterization $q(u)$, continuous diffusion
ODE $\frac{du}{dt} = \delta\Phi(u)$ and discrete Euler integrators preserving $\zeta_\Omega$, and
effective energy $\mathbb{F}^{\beta\alpha}$ together with the effective energy gradient
$\mathcal{D}$.

## Main declarations

- `Papers.arxiv_2107_12230.freeEnergy_hasDerivAt`, `freeEnergy_hasFDerivAt`: global Gibbs
  state $p_\Omega$ as the differential of free energy $F_\Omega(H) = -\ln Z_\Omega(H)$.
- `Papers.arxiv_2107_12230.zeta0`, `moebius0`, `zeta0LinearEquiv`: zeta and Möbius
  automorphisms on local potentials $A_0$.
- `Papers.arxiv_2107_12230.localPartitionFn`, `localFreeEnergy`, `localGibbsDist`,
  `normalizePotential`, `gibbsBelief`: local Gibbs belief map $A_0 \to \Delta_0$ and potential
  normalization.
- `Papers.arxiv_2107_12230.IsConsistentFlux`, `IsFaithfulFlux`, `IsDiffusionConsistent`,
  `IsDiffusionFaithful`, `IsDiffusionSolution`, `zetaOmega_const_of_isDiffusionSolution`,
  `eulerStep`, `zetaOmega_eulerStep`: continuous diffusion ODE, discrete Euler integration, and
  energy conservation along diffusion trajectories.
- `Papers.arxiv_2107_12230.effEnergy`, `effEnergy_hasDerivAt`, `effGrad`,
  `effGrad_normalizePotential_eq_log_ratio`, `effGrad_normalizePotential_eq_zero_iff`,
  `diff0_exp_neg_eq_zero_iff_effGrad_eq_zero`, `isConsistentBelief_exp_neg_iff`: effective energy
  $\mathbb{F}^{\beta\alpha}$ and effective energy gradient $\mathcal{D}$.

## Source correspondence

- Section 1 (`main.tex`, footnote 2, lines 154–156):
  `freeEnergy_hasDerivAt`, `freeEnergy_hasFDerivAt`.
- Section 4 (`main.tex`, lines 423–508):
  - Equations `\ref{eq-beliefs}` (lines 433–436): `localPartitionFn`, `localFreeEnergy`,
    `localGibbsDist`, `normalizePotential`, `gibbsBelief`, `gibbsBelief_isBelief`.
  - Diffusion ODE `\ref{eq-diffusion}` & consistency/faithfulness (lines 447–459):
    `IsConsistentFlux`, `IsFaithfulFlux`, `IsDiffusionConsistent`, `IsDiffusionFaithful`,
    `IsDiffusionSolution`, `zetaOmega_const_of_isDiffusionSolution`, `eulerStep`,
    `zetaOmega_eulerStep`.
  - Effective energy & gradient (lines 469–495): `effEnergy`, `effEnergy_apply_eq_sum_fiber`,
    `effEnergy_hasDerivAt`, `effGrad`, `effGrad_eq_log_ratio_exp`,
    `effGrad_normalizePotential_eq_log_ratio`, `effGrad_normalizePotential_eq_zero_iff`,
    `diff0_exp_neg_eq_zero_iff_effGrad_eq_zero`, `isConsistentBelief_exp_neg_iff`.
  - Zeta and Möbius automorphisms on $A_0$ (lines 496–508): `zeta0`, `moebius0`, `moebius0_zeta0`,
    `zeta0_moebius0`, `zeta0LinearEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2107_12230

/-! ### 1. Differential of Free Energy -/

section FreeEnergyDifferential

variable {Ω : Type*}

private lemma partitionFn_linear_hasDerivAt [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    [Fintype (GlobalMicrostate E)] (H v : GlobalObservable E) :
    HasDerivAt (fun t : ℝ ↦ partitionFn (H + t • v))
      (-∑ x : GlobalMicrostate E, Real.exp (-H x) * v x) 0 := by
  have hsum : (fun t : ℝ ↦ partitionFn (H + t • v)) =
      fun t : ℝ ↦ ∑ x : GlobalMicrostate E, Real.exp (-(H x + t * v x)) := by
    ext t
    rw [partitionFn_def]
    rfl
  rw [hsum]
  have hterm : ∀ x : GlobalMicrostate E,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-(H x + t * v x))) (Real.exp (-H x) * (-v x)) 0 := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ -(H x + t * v x)) (-v x) 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ H x + t * v x) (v x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (H x)
      simpa using h0.fun_neg
    simpa [zero_mul, add_zero] using hlin.exp
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ hterm x
  refine hs.congr_deriv ?_
  simp only [mul_neg, Finset.sum_neg_distrib]

/-- The directional derivative of global free energy $F_\Omega(H + t v)$ at $t = 0$ equals
the Gibbs expectation $\langle p_\Omega(H), v \rangle$. -/
theorem freeEnergy_hasDerivAt [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    [∀ i, Nonempty (E i)] (H v : GlobalObservable E) :
    HasDerivAt (fun t : ℝ ↦ freeEnergy (H + t • v)) (globalBracket (gibbsDist H) v) 0 := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
  have hZ : HasDerivAt (fun t : ℝ ↦ partitionFn (H + t • v))
      (-∑ x : GlobalMicrostate E, Real.exp (-H x) * v x) 0 :=
    partitionFn_linear_hasDerivAt H v
  have hpos : partitionFn (H + (0 : ℝ) • v) ≠ 0 := by
    rw [zero_smul, add_zero]
    exact (partitionFn_pos H).ne'
  have hlog := (hZ.log hpos).fun_neg
  have heq : (fun t : ℝ ↦ -Real.log (partitionFn (H + t • v))) =
      fun t : ℝ ↦ freeEnergy (H + t • v) := by
    ext t
    exact (freeEnergy_def _).symm
  rw [heq] at hlog
  refine hlog.congr_deriv ?_
  rw [zero_smul, add_zero, globalBracket_def]
  simp only [gibbsDist_apply, mul_assoc, ← Finset.mul_sum]
  ring

/-- The Fréchet differential of global free energy $F_\Omega : A_\Omega \to \mathbb{R}$ at $H$
is the linear functional $v \mapsto \langle p_\Omega(H), v \rangle$. -/
theorem freeEnergy_hasFDerivAt [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    [∀ i, Nonempty (E i)] (H : GlobalObservable E) :
    HasFDerivAt (freeEnergy (E := E))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦ globalBracket (gibbsDist H) v
           map_add' := fun v₁ v₂ ↦ by
             classical
             let _ := Fintype.ofFinite Ω
             let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
             simp only [globalBracket_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
           map_smul' := fun c v ↦ by
             classical
             let _ := Fintype.ofFinite Ω
             let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
             simp only [globalBracket_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
               Finset.mul_sum]
             exact Finset.sum_congr rfl fun x _ ↦ by ring } : GlobalObservable E →ₗ[ℝ] ℝ))
      H := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
  have hlin : HasFDerivAt (fun K : GlobalObservable E ↦ partitionFn K)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦ -∑ x : GlobalMicrostate E, Real.exp (-H x) * v x
           map_add' := fun v₁ v₂ ↦ by
             simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]
           map_smul' := fun c v ↦ by
             simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
             rw [mul_neg]
             congr 1
             rw [Finset.mul_sum]
             exact Finset.sum_congr rfl fun x _ ↦ by ring } : GlobalObservable E →ₗ[ℝ] ℝ)) H := by
    have hfun : (fun K : GlobalObservable E ↦ partitionFn K) =
        fun K : GlobalObservable E ↦ ∑ x : GlobalMicrostate E, Real.exp (-K x) := by
      ext K; exact partitionFn_def K
    rw [hfun]
    have hterm : ∀ x : GlobalMicrostate E,
        HasFDerivAt (fun K : GlobalObservable E ↦ Real.exp (-K x))
          (Real.exp (-H x) •
            -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GlobalMicrostate E ↦ ℝ) x)) H := by
      intro x
      have hproj : HasFDerivAt (fun K : GlobalObservable E ↦ -K x)
          (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GlobalMicrostate E ↦ ℝ) x)) H :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GlobalMicrostate E ↦ ℝ) x).hasFDerivAt.neg
      simpa [smul_eq_mul] using hproj.exp
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ hterm x
    refine hsum.congr_fderiv ?_
    ext v
    simp [Finset.sum_neg_distrib]
  have hlog := (hlin.log (partitionFn_pos H).ne').neg
  have hfe : (-fun K : GlobalObservable E ↦ Real.log (partitionFn K)) = freeEnergy := by
    ext K; exact (freeEnergy_def K).symm
  rw [hfe] at hlog
  refine hlog.congr_fderiv ?_
  ext v
  simp only [LinearMap.coe_toContinuousLinearMap', neg_apply, smul_apply, LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul, globalBracket_def, gibbsDist_apply, mul_assoc, ← Finset.mul_sum]
  ring

end FreeEnergyDifferential

/-! ### 2. Zeta and Möbius Automorphisms on $A_0$ and Local Gibbs Beliefs -/

section Zeta0AndBeliefs

variable {Ω : Type*}

/-- The zeta transform $\zeta_0 : A_0 \to A_0$ mapping local potentials $u$ to effective local
Hamiltonians $U_\alpha = \sum_{\beta \subseteq \alpha} j_{\alpha\beta}(u_\beta)$. -/
def zeta0 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Potential0 K E →ₗ[ℝ] Potential0 K E where
  toFun u α := ∑ β : K, if h : β.1 ⊆ α.1 then extend h (u β) else 0
  map_add' u₁ u₂ := by
    ext α x
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    split_ifs <;> simp
  map_smul' c u := by
    ext α x
    simp only [Pi.smul_apply, Finset.sum_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    split_ifs <;> simp

/-- Pointwise face evaluation of `zeta0`. -/
lemma zeta0_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (u : Potential0 K E) (α : K) :
    zeta0 K E u α = ∑ β : K, if h : β.1 ⊆ α.1 then extend h (u β) else 0 := rfl

/-- Subface sum formula for `zeta0`. -/
lemma zeta0_apply_subtype [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (u : Potential0 K E) (α : K) :
    zeta0 K E u α = ∑ β : {β : K // β.1 ⊆ α.1}, extend β.2 (u β.1) := by
  classical
  rw [zeta0_apply]
  let s : Finset K := Finset.univ.filter fun β : K ↦ β.1 ⊆ α.1
  have hs : (∑ β : K, if h : β.1 ⊆ α.1 then extend h (u β) else 0) =
      ∑ β ∈ s, if h : β.1 ⊆ α.1 then extend h (u β) else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    intro β _ hβ
    have hnot : ¬ β.1 ⊆ α.1 := fun hsub ↦ hβ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)
    exact dite_eq_right hnot
  rw [hs, ← Finset.sum_coe_sort s]
  let e : s ≃ {β : K // β.1 ⊆ α.1} :=
    { toFun := fun β ↦ ⟨β.1, (Finset.mem_filter.mp β.2).2⟩
      invFun := fun β ↦ ⟨β.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, β.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun β ↦ ?_
  exact dite_eq_left (Finset.mem_filter.mp β.2).2

/-- The inverse Möbius transform $\mu_0 : A_0 \to A_0$ defined by
$\mu_0(U)_\alpha = \sum_{\beta \subseteq \alpha} \mu_K(\beta, \alpha) j_{\alpha\beta}(U_\beta)$.
-/
noncomputable def moebius0 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Potential0 K E →ₗ[ℝ] Potential0 K E where
  toFun U α :=
    ∑ β : K, if h : β.1 ⊆ α.1 then (IncidenceAlgebra.mu ℤ β α : ℝ) • extend h (U β) else 0
  map_add' U₁ U₂ := by
    ext α x
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    split_ifs <;> simp [mul_add]
  map_smul' c U := by
    ext α x
    simp only [Pi.smul_apply, Finset.sum_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, map_smul]; ring
    · simp

/-- Pointwise face evaluation of `moebius0`. -/
lemma moebius0_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (U : Potential0 K E) (α : K) :
    moebius0 K E U α =
      ∑ β : K, if h : β.1 ⊆ α.1 then (IncidenceAlgebra.mu ℤ β α : ℝ) • extend h (U β) else 0 :=
  rfl

/-- Möbius left-inverse identity $\mu_0(\zeta_0(u)) = u$. -/
@[simp]
lemma moebius0_zeta0 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (u : Potential0 K E) :
    moebius0 K E (zeta0 K E u) = u := by
  classical
  ext α x
  simp only [moebius0_apply, zeta0_apply, Finset.sum_apply]
  have hrew :
      (∑ β : K, (if h : β.1 ⊆ α.1 then
        (IncidenceAlgebra.mu ℤ β α : ℝ) • extend h
          (∑ γ : K, if hγ : γ.1 ⊆ β.1 then extend hγ (u γ) else 0) else 0) x) =
      ∑ β : K, ∑ γ : K, if hγβ : γ.1 ⊆ β.1 then if hβα : β.1 ⊆ α.1 then
        (IncidenceAlgebra.mu ℤ β α : ℝ) * extend (hγβ.trans hβα) (u γ) x else 0 else 0 := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβα : β.1 ⊆ α.1
    · rw [dite_eq_left hβα, Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      by_cases hγβ : γ.1 ⊆ β.1
      · rw [dite_eq_left hγβ, dite_eq_left hγβ, dite_eq_left hβα, extend_comp]
      · rw [dite_eq_right hγβ, dite_eq_right hγβ, map_zero, Pi.zero_apply, mul_zero]
    · rw [dite_eq_right hβα, Pi.zero_apply]
      refine (Finset.sum_eq_zero fun γ _ ↦ ?_).symm
      by_cases hγβ : γ.1 ⊆ β.1
      · rw [dite_eq_left hγβ, dite_eq_right hβα]
      · rw [dite_eq_right hγβ]
  rw [hrew, Finset.sum_comm]
  have hinner : ∀ γ : K,
      (∑ β : K, if hγβ : γ.1 ⊆ β.1 then if hβα : β.1 ⊆ α.1 then
        (IncidenceAlgebra.mu ℤ β α : ℝ) * extend (hγβ.trans hβα) (u γ) x else 0 else 0) =
      if hγα : γ.1 ⊆ α.1 then
        (∑ β ∈ Finset.Icc γ α, (IncidenceAlgebra.mu ℤ β α : ℝ)) * extend hγα (u γ) x else 0 := by
    intro γ
    by_cases hγα : γ.1 ⊆ α.1
    · rw [dite_eq_left hγα, Finset.sum_mul,
        ← Finset.sum_subset (Finset.subset_univ (Finset.Icc γ α))]
      · refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hmem := Finset.mem_Icc.mp hβ
        split_ifs with h₁ h₂
        · rfl
        · exact False.elim (h₂ hmem.2)
        · exact False.elim (h₁ hmem.1)
      · intro β _ hβ
        rw [Finset.mem_Icc, not_and] at hβ
        split_ifs with h₁ h₂
        · exact False.elim (hβ h₁ h₂)
        · rfl
        · rfl
    · rw [dite_eq_right hγα]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      split_ifs with h₁ h₂
      · exact False.elim (hγα (h₁.trans h₂))
      · rfl
      · rfl
  simp_rw [hinner]
  have hsum_mu : ∀ γ : K, (∑ β ∈ Finset.Icc γ α, (IncidenceAlgebra.mu ℤ β α : ℝ)) =
      if γ = α then 1 else 0 := by
    intro γ
    rw [← Int.cast_sum, IncidenceAlgebra.sum_Icc_mu_left]
    split_ifs <;> simp
  rw [Finset.sum_eq_single α]
  · rw [dite_eq_left Finset.Subset.rfl, hsum_mu α, ite_eq_left rfl, one_mul, extend_self]
  · intro γ _ hγα_ne
    by_cases hγα : γ.1 ⊆ α.1
    · rw [dite_eq_left hγα, hsum_mu γ, ite_eq_right hγα_ne, zero_mul]
    · exact dite_eq_right hγα
  · simp

/-- Möbius right-inverse identity $\zeta_0(\mu_0(U)) = U$. -/
@[simp]
lemma zeta0_moebius0 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (U : Potential0 K E) :
    zeta0 K E (moebius0 K E U) = U := by
  classical
  ext α x
  simp only [zeta0_apply, moebius0_apply, Finset.sum_apply]
  have hrew :
      (∑ β : K, (if h : β.1 ⊆ α.1 then extend h
        (∑ γ : K, if hγ : γ.1 ⊆ β.1 then
          (IncidenceAlgebra.mu ℤ γ β : ℝ) • extend hγ (U γ) else 0) else 0) x) =
      ∑ β : K, ∑ γ : K, if hγβ : γ.1 ⊆ β.1 then if hβα : β.1 ⊆ α.1 then
        (IncidenceAlgebra.mu ℤ γ β : ℝ) * extend (hγβ.trans hβα) (U γ) x else 0 else 0 := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβα : β.1 ⊆ α.1
    · rw [dite_eq_left hβα, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      by_cases hγβ : γ.1 ⊆ β.1
      · rw [dite_eq_left hγβ, dite_eq_left hγβ, dite_eq_left hβα, map_smul, Pi.smul_apply,
          smul_eq_mul, extend_comp]
      · rw [dite_eq_right hγβ, dite_eq_right hγβ, map_zero, Pi.zero_apply]
    · rw [dite_eq_right hβα, Pi.zero_apply]
      refine (Finset.sum_eq_zero fun γ _ ↦ ?_).symm
      by_cases hγβ : γ.1 ⊆ β.1
      · rw [dite_eq_left hγβ, dite_eq_right hβα]
      · rw [dite_eq_right hγβ]
  rw [hrew, Finset.sum_comm]
  have hinner : ∀ γ : K,
      (∑ β : K, if hγβ : γ.1 ⊆ β.1 then if hβα : β.1 ⊆ α.1 then
        (IncidenceAlgebra.mu ℤ γ β : ℝ) * extend (hγβ.trans hβα) (U γ) x else 0 else 0) =
      if hγα : γ.1 ⊆ α.1 then
        (∑ β ∈ Finset.Icc γ α, (IncidenceAlgebra.mu ℤ γ β : ℝ)) * extend hγα (U γ) x else 0 := by
    intro γ
    by_cases hγα : γ.1 ⊆ α.1
    · rw [dite_eq_left hγα, Finset.sum_mul,
        ← Finset.sum_subset (Finset.subset_univ (Finset.Icc γ α))]
      · refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hmem := Finset.mem_Icc.mp hβ
        split_ifs with h₁ h₂
        · rfl
        · exact False.elim (h₂ hmem.2)
        · exact False.elim (h₁ hmem.1)
      · intro β _ hβ
        rw [Finset.mem_Icc, not_and] at hβ
        split_ifs with h₁ h₂
        · exact False.elim (hβ h₁ h₂)
        · rfl
        · rfl
    · rw [dite_eq_right hγα]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      split_ifs with h₁ h₂
      · exact False.elim (hγα (h₁.trans h₂))
      · rfl
      · rfl
  simp_rw [hinner]
  have hsum_mu : ∀ γ : K, (∑ β ∈ Finset.Icc γ α, (IncidenceAlgebra.mu ℤ γ β : ℝ)) =
      if γ = α then 1 else 0 := by
    intro γ
    rw [← Int.cast_sum, IncidenceAlgebra.sum_Icc_mu_right]
    split_ifs <;> simp
  rw [Finset.sum_eq_single α]
  · rw [dite_eq_left Finset.Subset.rfl, hsum_mu α, ite_eq_left rfl, one_mul, extend_self]
  · intro γ _ hγα_ne
    by_cases hγα : γ.1 ⊆ α.1
    · rw [dite_eq_left hγα, hsum_mu γ, ite_eq_right hγα_ne, zero_mul]
    · exact dite_eq_right hγα
  · simp

/-- Bundled $\mathbb{R}$-linear automorphism $\zeta_0 : A_0 \simeq A_0$ with inverse
$\mu_0$. -/
noncomputable def zeta0LinearEquiv [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Potential0 K E ≃ₗ[ℝ] Potential0 K E where
  toLinearMap := zeta0 K E
  invFun := moebius0 K E
  left_inv := moebius0_zeta0 K E
  right_inv := zeta0_moebius0 K E

/-- Forward application of `zeta0LinearEquiv`. -/
@[simp, grind =]
lemma zeta0LinearEquiv_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (u : Potential0 K E) :
    zeta0LinearEquiv K E u = zeta0 K E u := rfl

/-- Inverse application of `zeta0LinearEquiv`. -/
@[simp, grind =]
lemma zeta0LinearEquiv_symm_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (U : Potential0 K E) :
    (zeta0LinearEquiv K E).symm U = moebius0 K E U := rfl

/-- Local partition function $Z_\alpha(U_\alpha) = \sum_{x_\alpha \in E_\alpha}
e^{-U_\alpha(x_\alpha)}$ on a face `α : Finset Ω`. -/
noncomputable def localPartitionFn {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (Uα : Observable E α) : ℝ := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  exact ∑ x : Microstate E α, Real.exp (-Uα x)

/-- Definitional unfolding of `localPartitionFn`. -/
lemma localPartitionFn_def {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    [Fintype (Microstate E α)] (Uα : Observable E α) :
    localPartitionFn α Uα = ∑ x : Microstate E α, Real.exp (-Uα x) := by
  classical
  dsimp [localPartitionFn]
  exact @Fintype.sum_equiv _ _ ℝ Pi.instFintype ‹_› _
    (Equiv.refl (Microstate E α)) _ _ fun _ ↦ rfl

/-- Strict positivity $Z_\alpha(U_\alpha) > 0$ when every local state space $E_i$ is nonempty. -/
lemma localPartitionFn_pos {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (α : Finset Ω) (Uα : Observable E α) :
    0 < localPartitionFn α Uα := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  rw [localPartitionFn_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Shifting `Uα` by a constant `c` multiplies `localPartitionFn α Uα` by `Real.exp (-c)`. -/
lemma localPartitionFn_add_const {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (Uα : Observable E α) (c : ℝ) :
    localPartitionFn α (Uα + fun _ ↦ c) = Real.exp (-c) * localPartitionFn α Uα := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  simp only [localPartitionFn_def, Pi.add_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Local free energy $F_\alpha(U_\alpha) = -\ln Z_\alpha(U_\alpha)$. -/
noncomputable def localFreeEnergy {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (Uα : Observable E α) : ℝ :=
  -Real.log (localPartitionFn α Uα)

/-- Definitional unfolding of `localFreeEnergy`. -/
lemma localFreeEnergy_def {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (Uα : Observable E α) :
    localFreeEnergy α Uα = -Real.log (localPartitionFn α Uα) := rfl

/-- Local Gibbs probability distribution $q_\alpha(x_\alpha) = \frac{1}{Z_\alpha}
e^{-U_\alpha(x_\alpha)}$ on `Microstate E α`. -/
noncomputable def localGibbsDist {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (Uα : Observable E α) : Observable E α :=
  fun x ↦ (localPartitionFn α Uα)⁻¹ * Real.exp (-Uα x)

/-- Pointwise evaluation of `localGibbsDist`. -/
@[simp, grind =]
lemma localGibbsDist_apply {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (Uα : Observable E α) (x : Microstate E α) :
    localGibbsDist α Uα x = (localPartitionFn α Uα)⁻¹ * Real.exp (-Uα x) := rfl

/-- Strict positivity of `localGibbsDist` when all $E_i$ are nonempty. -/
lemma localGibbsDist_pos {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (α : Finset Ω) (Uα : Observable E α) (x : Microstate E α) :
    0 < localGibbsDist α Uα x :=
  mul_pos (inv_pos.mpr (localPartitionFn_pos α Uα)) (Real.exp_pos _)

/-- `localGibbsDist` is a finite probability distribution when all $E_i$ are nonempty. -/
lemma localGibbsDist_isProbDist {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (α : Finset Ω) [Fintype (Microstate E α)] (Uα : Observable E α) :
    ProbabilityTheory.IsProbDist (localGibbsDist α Uα) := by
  refine ⟨fun x ↦ (localGibbsDist_pos α Uα x).le, ?_⟩
  simp only [localGibbsDist_apply, ← Finset.mul_sum, ← localPartitionFn_def]
  exact inv_mul_cancel₀ (localPartitionFn_pos α Uα).ne'

/-- Constant shifts leave `localGibbsDist` invariant. -/
lemma localGibbsDist_add_const {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (α : Finset Ω) (Uα : Observable E α) (c : ℝ) :
    localGibbsDist α (Uα + fun _ ↦ c) = localGibbsDist α Uα := by
  ext x
  simp only [localGibbsDist_apply, localPartitionFn_add_const, Pi.add_apply, neg_add,
    Real.exp_add]
  have hZ : localPartitionFn α Uα ≠ 0 := (localPartitionFn_pos α Uα).ne'
  have hexp : Real.exp (-c) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hZ, hexp]

/-- Directional derivative of local free energy at $U_\alpha$ equals the local Gibbs expectation
$\langle q_\alpha(U_\alpha), v_\alpha \rangle$. -/
lemma localFreeEnergy_hasDerivAt {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (α : Finset Ω) (Uα vα : Observable E α) :
    HasDerivAt (fun t : ℝ ↦ localFreeEnergy α (Uα + t • vα))
      (localBracket α (localGibbsDist α Uα) vα) 0 := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  have hsum : (fun t : ℝ ↦ localPartitionFn α (Uα + t • vα)) =
      fun t : ℝ ↦ ∑ x : Microstate E α, Real.exp (-(Uα x + t * vα x)) := by
    ext t
    rw [localPartitionFn_def]
    rfl
  have hZ : HasDerivAt (fun t : ℝ ↦ localPartitionFn α (Uα + t • vα))
      (-∑ x : Microstate E α, Real.exp (-Uα x) * vα x) 0 := by
    rw [hsum]
    have hterm : ∀ x : Microstate E α,
        HasDerivAt (fun t : ℝ ↦ Real.exp (-(Uα x + t * vα x)))
          (Real.exp (-Uα x) * (-vα x)) 0 := by
      intro x
      have hlin : HasDerivAt (fun t : ℝ ↦ -(Uα x + t * vα x)) (-vα x) 0 := by
        have h0 : HasDerivAt (fun t : ℝ ↦ Uα x + t * vα x) (vα x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (vα x)).const_add (Uα x)
        simpa using h0.fun_neg
      simpa [zero_mul, add_zero] using hlin.exp
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ hterm x).congr_deriv ?_
    simp only [mul_neg, Finset.sum_neg_distrib]
  have hpos : localPartitionFn α (Uα + (0 : ℝ) • vα) ≠ 0 := by
    rw [zero_smul, add_zero]
    exact (localPartitionFn_pos α Uα).ne'
  have hlog := (hZ.log hpos).fun_neg
  have heq : (fun t : ℝ ↦ -Real.log (localPartitionFn α (Uα + t • vα))) =
      fun t : ℝ ↦ localFreeEnergy α (Uα + t • vα) := by
    ext t
    exact (localFreeEnergy_def _ _).symm
  rw [heq] at hlog
  refine hlog.congr_deriv ?_
  rw [zero_smul, add_zero, localBracket_def]
  simp only [localGibbsDist_apply, mul_assoc, ← Finset.mul_sum]
  ring

/-- Potential normalization $U_\alpha \mapsto U_\alpha + \ln Z_\alpha(U_\alpha)$ normalizing the
Boltzmann weights $e^{-\tilde{U}_\alpha} = q_\alpha(U_\alpha)$. -/
noncomputable def normalizePotential (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (U : Potential0 K E) : Potential0 K E :=
  fun α x ↦ U α x + Real.log (localPartitionFn α.1 (U α))

/-- Pointwise evaluation of `normalizePotential`. -/
@[simp, grind =]
lemma normalizePotential_apply (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (U : Potential0 K E) (α : K) (x : Microstate E α.1) :
    normalizePotential K E U α x = U α x + Real.log (localPartitionFn α.1 (U α)) := rfl

/-- Exponentiating negated normalized potentials yields exact local Gibbs beliefs
$e^{-\tilde{U}_\alpha} = q_\alpha(U_\alpha)$. -/
lemma exp_neg_normalizePotential {K : Finset (Finset Ω)} {E : Ω → Type*} [∀ i, Fintype (E i)]
    [∀ i, Nonempty (E i)] (U : Potential0 K E) (α : K) (x : Microstate E α.1) :
    Real.exp (-normalizePotential K E U α x) = localGibbsDist α.1 (U α) x := by
  rw [normalizePotential_apply, neg_add, Real.exp_add, Real.exp_neg (Real.log _),
    Real.exp_log (localPartitionFn_pos α.1 (U α)), mul_comm, localGibbsDist_apply]

/-- Local Gibbs belief collection $q(u) \in \Delta_0$ associated to a potential $u \in A_0$ by
$q(u)_\alpha = \frac{1}{Z_\alpha} e^{-\zeta_0(u)_\alpha}$. -/
noncomputable def gibbsBelief [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) : Potential0 K E :=
  fun α ↦ localGibbsDist α.1 (zeta0 K E u α)

/-- Pointwise evaluation of `gibbsBelief`. -/
@[simp, grind =]
lemma gibbsBelief_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) (α : K) :
    gibbsBelief K E u α = localGibbsDist α.1 (zeta0 K E u α) := rfl

/-- Strict positivity of every entry of `gibbsBelief K E u`. -/
lemma gibbsBelief_pos [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u : Potential0 K E) (α : K)
    (x : Microstate E α.1) :
    0 < gibbsBelief K E u α x :=
  localGibbsDist_pos α.1 (zeta0 K E u α) x

/-- Every `gibbsBelief K E u` is a valid belief in $\Delta_0$. -/
lemma gibbsBelief_isBelief [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u : Potential0 K E) :
    IsBelief K E (gibbsBelief K E u) := by
  classical
  let _ : ∀ α : K, Fintype (Microstate E α.1) := fun _ ↦ Pi.instFintype
  rw [isBelief_iff]
  intro α
  exact localGibbsDist_isProbDist α.1 (zeta0 K E u α)

/-- Normalized Gibbs densities equal `gibbsBelief`. -/
lemma exp_neg_normalizePotential_zeta0 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u : Potential0 K E) (α : K)
    (x : Microstate E α.1) :
    Real.exp (-normalizePotential K E (zeta0 K E u) α x) = gibbsBelief K E u α x :=
  exp_neg_normalizePotential (zeta0 K E u) α x

end Zeta0AndBeliefs

/-! ### 3. Diffusion ODE, Consistency, Faithfulness, and Discrete Euler Integration -/

section DiffusionEquations

variable {Ω : Type*}

/-- A flux functional $\Phi : A_0 \to A_1$ is *consistent* if $\Phi(u) = 0$ whenever the
associated Gibbs belief $q(u)$ belongs to $\Gamma$. -/
def IsConsistentFlux [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (Φ : Potential0 K E → Cochain1 K E) : Prop :=
  ∀ u : Potential0 K E, IsConsistentBelief K E (gibbsBelief K E u) → Φ u = 0

/-- Definitional unfolding of `IsConsistentFlux`. -/
lemma isConsistentFlux_def [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (Φ : Potential0 K E → Cochain1 K E) :
    IsConsistentFlux K E Φ =
      (∀ u : Potential0 K E, IsConsistentBelief K E (gibbsBelief K E u) → Φ u = 0) := rfl

/-- A flux functional $\Phi : A_0 \to A_1$ is *faithful* if it is consistent and satisfies
$\Phi(u) = 0 \implies q(u) \in \Gamma$. -/
def IsFaithfulFlux [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (Φ : Potential0 K E → Cochain1 K E) : Prop :=
  IsConsistentFlux K E Φ ∧
    ∀ u : Potential0 K E, Φ u = 0 → IsConsistentBelief K E (gibbsBelief K E u)

/-- Characterization of `IsFaithfulFlux`. -/
@[simp, grind =]
lemma isFaithfulFlux_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (Φ : Potential0 K E → Cochain1 K E) :
    IsFaithfulFlux K E Φ ↔
      ∀ u : Potential0 K E, Φ u = 0 ↔ IsConsistentBelief K E (gibbsBelief K E u) :=
  ⟨fun ⟨hc, hf⟩ u ↦ ⟨hf u, hc u⟩, fun h ↦ ⟨fun u hq ↦ (h u).mpr hq, fun u hz ↦ (h u).mp hz⟩⟩

/-- A flux functional $\Phi : A_0 \to A_1$ is *diffusion-consistent* if every consistent
belief gives a stationary point $\delta\Phi(u) = 0$ of the diffusion vector field. -/
def IsDiffusionConsistent [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (Φ : Potential0 K E → Cochain1 K E) : Prop :=
  ∀ u : Potential0 K E, IsConsistentBelief K E (gibbsBelief K E u) → div1 K E (Φ u) = 0

/-- Characterization of `IsDiffusionConsistent`. -/
@[simp, grind =]
lemma isDiffusionConsistent_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (Φ : Potential0 K E → Cochain1 K E) :
    IsDiffusionConsistent K E Φ ↔
      ∀ u : Potential0 K E, IsConsistentBelief K E (gibbsBelief K E u) → div1 K E (Φ u) = 0 :=
  Iff.rfl

/-- Every consistent flux functional is diffusion-consistent. -/
lemma IsConsistentFlux.isDiffusionConsistent [DecidableEq Ω] {K : Finset (Finset Ω)}
    {E : Ω → Type*} [∀ i, Fintype (E i)] {Φ : Potential0 K E → Cochain1 K E}
    (h : IsConsistentFlux K E Φ) :
    IsDiffusionConsistent K E Φ :=
  fun u hq ↦ by rw [h u hq, map_zero]

/-- A flux functional $\Phi : A_0 \to A_1$ is *globally diffusion-faithful* if stationary
points of the diffusion $\delta\Phi$ coincide with potentials yielding consistent beliefs:
$\delta\Phi(u) = 0 \iff q(u) \in \Gamma$. -/
def IsDiffusionFaithful [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (Φ : Potential0 K E → Cochain1 K E) : Prop :=
  ∀ u : Potential0 K E, div1 K E (Φ u) = 0 ↔ IsConsistentBelief K E (gibbsBelief K E u)

/-- Characterization of `IsDiffusionFaithful`. -/
@[simp, grind =]
lemma isDiffusionFaithful_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (Φ : Potential0 K E → Cochain1 K E) :
    IsDiffusionFaithful K E Φ ↔
      ∀ u : Potential0 K E, div1 K E (Φ u) = 0 ↔ IsConsistentBelief K E (gibbsBelief K E u) :=
  Iff.rfl

/-- Every globally diffusion-faithful flux functional is diffusion-consistent. -/
lemma IsDiffusionFaithful.isDiffusionConsistent [DecidableEq Ω] {K : Finset (Finset Ω)}
    {E : Ω → Type*} [∀ i, Fintype (E i)] {Φ : Potential0 K E → Cochain1 K E}
    (h : IsDiffusionFaithful K E Φ) :
    IsDiffusionConsistent K E Φ :=
  fun u hq ↦ (h u).mpr hq

/-- A trajectory $u : \mathbb{R} \to A_0$ solves the continuous diffusion ODE
$\frac{du}{dt} = \delta\Phi(u)$ if $\frac{du}{dt}(t) = \delta(\Phi(u(t)))$ for all $t \in
\mathbb{R}$. -/
def IsDiffusionSolution [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (Φ : Potential0 K E → Cochain1 K E) (u : ℝ → Potential0 K E) : Prop :=
  ∀ t : ℝ, HasDerivAt u (div1 K E (Φ (u t))) t

/-- Characterization of `IsDiffusionSolution`. -/
lemma isDiffusionSolution_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (Φ : Potential0 K E → Cochain1 K E) (u : ℝ → Potential0 K E) :
    IsDiffusionSolution K E Φ u ↔ ∀ t : ℝ, HasDerivAt u (div1 K E (Φ (u t))) t := Iff.rfl

/-- Total energy $\zeta_\Omega(u(t))$ is conserved along every continuous diffusion trajectory
solving $\frac{du}{dt} = \delta\Phi(u)$. -/
theorem zetaOmega_const_of_isDiffusionSolution [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) {Φ : Potential0 K E → Cochain1 K E} {u : ℝ → Potential0 K E}
    (hsol : IsDiffusionSolution K E Φ u) (t : ℝ) :
    zetaOmega K E (u t) = zetaOmega K E (u 0) := by
  ext x
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ zetaOmega K E (u r) x) 0 s := by
    intro s
    have hcomp : ∀ α : K, HasDerivAt (fun r : ℝ ↦ u r α (restrictGlobal α.1 x))
        (div1 K E (Φ (u s)) α (restrictGlobal α.1 x)) s := fun α ↦
      HasFDerivAtFilter.of_isLittleOTVS
        ((((hsol s).isLittleOTVS).proj α).proj (restrictGlobal α.1 x))
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun α _ ↦ hcomp α
    have heq_f : (fun r : ℝ ↦ ∑ α : K, u r α (restrictGlobal α.1 x)) =
        fun r : ℝ ↦ zetaOmega K E (u r) x := by
      ext r
      exact (zetaOmega_apply K E (u r) x).symm
    have heq_d : (∑ α : K, div1 K E (Φ (u s)) α (restrictGlobal α.1 x)) = 0 := by
      rw [← zetaOmega_apply K E (div1 K E (Φ (u s))) x, zetaOmega_div1_eq_zero]
      rfl
    rw [heq_f, heq_d] at hsum
    exact hsum
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Discrete time-step $\varepsilon$ Euler integrator $u \mapsto u + \varepsilon \cdot
\delta\Phi(u)$ for a flux functional $\Phi$. -/
noncomputable def eulerStep [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (ε : ℝ) (Φ : Potential0 K E → Cochain1 K E) (u : Potential0 K E) : Potential0 K E :=
  u + ε • div1 K E (Φ u)

/-- Definitional unfolding of `eulerStep`. -/
lemma eulerStep_def [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (ε : ℝ)
    (Φ : Potential0 K E → Cochain1 K E) (u : Potential0 K E) :
    eulerStep K E ε Φ u = u + ε • div1 K E (Φ u) := rfl

/-- Pointwise evaluation of `eulerStep`. -/
@[simp, grind =]
lemma eulerStep_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (ε : ℝ)
    (Φ : Potential0 K E → Cochain1 K E) (u : Potential0 K E) (α : K) (x : Microstate E α.1) :
    eulerStep K E ε Φ u α x = u α x + ε * div1 K E (Φ u) α x := rfl

/-- Discrete Euler steps preserve total energy: $\zeta_\Omega(u + \varepsilon \delta\Phi(u)) =
\zeta_\Omega(u)$. -/
@[simp]
theorem zetaOmega_eulerStep [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) (ε : ℝ)
    (Φ : Potential0 K E → Cochain1 K E) (u : Potential0 K E) :
    zetaOmega K E (eulerStep K E ε Φ u) = zetaOmega K E u := by
  rw [eulerStep, map_add, map_smul, zetaOmega_div1_eq_zero, smul_zero, add_zero]

end DiffusionEquations

/-! ### 4. Effective Energy $\mathbb{F}^{\beta\alpha}$ and Effective Gradient $\mathcal{D}$ -/

section EffectiveEnergyGradient

variable {Ω : Type*}

/-- Effective energy $\mathbb{F}^{\beta\alpha} : A_\alpha \to A_\beta$ for $\beta \subseteq
\alpha$, defined by $\mathbb{F}^{\beta\alpha}(U_\alpha)(x_\beta) = -\ln (\Sigma^{\beta\alpha}
e^{-U_\alpha})(x_\beta)$. -/
noncomputable def effEnergy {E : Ω → Type*} [∀ i, Fintype (E i)] {α β : Finset Ω}
    (hβα : β ⊆ α) (Uα : Observable E α) : Observable E β :=
  fun y ↦ -Real.log (marginal hβα (fun x ↦ Real.exp (-Uα x)) y)

/-- Explicit fiber-sum formula $\mathbb{F}^{\beta\alpha}(U_\alpha)(x_\beta) =
-\ln \sum_{z \in E_{\alpha \setminus \beta}} e^{-U_\alpha(x_\beta, z)}$. -/
lemma effEnergy_apply_eq_sum_fiber [DecidableEq Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    {α β : Finset Ω} (hβα : β ⊆ α) [Fintype (Microstate E (α \ β))]
    (Uα : Observable E α) (y : Microstate E β) :
    effEnergy hβα Uα y =
      -Real.log (∑ z : Microstate E (α \ β), Real.exp (-Uα (patchMicrostate hβα y z))) := by
  simp only [effEnergy, marginal_eq_sum_fiber]

/-- Constant shifts on $A_\alpha$ shift $\mathbb{F}^{\beta\alpha}$ by the same constant. -/
lemma effEnergy_add_const {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    {α β : Finset Ω} (hβα : β ⊆ α) (Uα : Observable E α) (c : ℝ) (y : Microstate E β) :
    effEnergy hβα (Uα + fun _ ↦ c) y = effEnergy hβα Uα y + c := by
  have hfun : (fun x : Microstate E α ↦ Real.exp (-((Uα + fun _ : Microstate E α ↦ c) x))) =
      Real.exp (-c) • (fun x : Microstate E α ↦ Real.exp (-Uα x)) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_add, Real.exp_add, mul_comm]
  have hpos : 0 < marginal hβα (fun x ↦ Real.exp (-Uα x)) y :=
    marginal_pos hβα (fun _ ↦ Real.exp_pos _) y
  rw [effEnergy, effEnergy, hfun, map_smul, Pi.smul_apply, smul_eq_mul,
    Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  ring

/-- Directional derivative of effective energy $\mathbb{F}^{\beta\alpha}$ generates conditional
expectation with respect to local Gibbs beliefs. -/
lemma effEnergy_hasDerivAt {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    {α β : Finset Ω} (hβα : β ⊆ α) (Uα vα : Observable E α) (y : Microstate E β) :
    HasDerivAt (fun t : ℝ ↦ effEnergy hβα (Uα + t • vα) y)
      (marginal hβα (fun x ↦ Real.exp (-Uα x) * vα x) y /
        marginal hβα (fun x ↦ Real.exp (-Uα x)) y) 0 := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  have hsum : (fun t : ℝ ↦ marginal hβα (fun x ↦ Real.exp (-((Uα + t • vα) x))) y) =
      fun t : ℝ ↦ ∑ x : Microstate E α,
        if restrict hβα x = y then Real.exp (-(Uα x + t * vα x)) else 0 := by
    ext t
    exact marginal_apply hβα _ y
  have hnum : HasDerivAt (fun t : ℝ ↦ marginal hβα (fun x ↦ Real.exp (-((Uα + t • vα) x))) y)
      (-marginal hβα (fun x ↦ Real.exp (-Uα x) * vα x) y) 0 := by
    rw [hsum]
    have hterm : ∀ x : Microstate E α,
        HasDerivAt (fun t : ℝ ↦ if restrict hβα x = y then Real.exp (-(Uα x + t * vα x)) else 0)
          (if restrict hβα x = y then Real.exp (-Uα x) * (-vα x) else 0) 0 := by
      intro x
      by_cases hx : restrict hβα x = y
      · simp only [ite_eq_left hx]
        have hlin : HasDerivAt (fun t : ℝ ↦ -(Uα x + t * vα x)) (-vα x) 0 := by
          have h0 : HasDerivAt (fun t : ℝ ↦ Uα x + t * vα x) (vα x) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (vα x)).const_add (Uα x)
          simpa using h0.fun_neg
        simpa [zero_mul, add_zero] using hlin.exp
      · simp only [ite_eq_right hx]
        exact hasDerivAt_const 0 0
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ hterm x).congr_deriv ?_
    rw [marginal_apply]
    simp only [mul_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  have hpos0 : marginal hβα (fun x ↦ Real.exp (-((Uα + (0 : ℝ) • vα) x))) y ≠ 0 :=
    (marginal_pos hβα (fun _ ↦ Real.exp_pos _) y).ne'
  have hlog := (hnum.log hpos0).fun_neg
  have heq : (fun t : ℝ ↦ -Real.log (marginal hβα (fun x ↦ Real.exp (-((Uα + t • vα) x))) y)) =
      fun t : ℝ ↦ effEnergy hβα (Uα + t • vα) y := rfl
  rw [heq] at hlog
  refine hlog.congr_deriv ?_
  rw [zero_smul, add_zero]
  ring

/-- Effective energy gradient $\mathcal{D} : A_0 \to A_1$ defined by
$\mathcal{D}(U)_{\alpha\beta} = U_\beta - \mathbb{F}^{\beta\alpha}(U_\alpha)$. -/
noncomputable def effGrad (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (U : Potential0 K E) : Cochain1 K E :=
  fun p ↦ U p.1.2 - effEnergy p.2.subset (U p.1.1)

/-- Pointwise evaluation of `effGrad`. -/
@[simp, grind =]
lemma effGrad_apply (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (U : Potential0 K E) (p : Chain1 K) (x : Microstate E p.1.2.1) :
    effGrad K E U p x = U p.1.2 x - effEnergy p.2.subset (U p.1.1) x := rfl

/-- Logarithmic density ratio formula $\mathcal{D}(U)_{\alpha\beta} = \ln\big((\Sigma^{\beta\alpha}
e^{-U_\alpha}) / e^{-U_\beta}\big)$. -/
lemma effGrad_eq_log_ratio_exp (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    [∀ i, Nonempty (E i)] (U : Potential0 K E) (p : Chain1 K) (x : Microstate E p.1.2.1) :
    effGrad K E U p x =
      Real.log (marginal p.2.subset (fun y ↦ Real.exp (-U p.1.1 y)) x /
        Real.exp (-U p.1.2 x)) := by
  have hm : 0 < marginal p.2.subset (fun y ↦ Real.exp (-U p.1.1 y)) x :=
    marginal_pos p.2.subset (fun _ ↦ Real.exp_pos _) x
  have he : 0 < Real.exp (-U p.1.2 x) := Real.exp_pos _
  rw [effGrad_apply, effEnergy, Real.log_div hm.ne' he.ne', Real.log_exp]
  ring

/-- Logarithmic ratio formula for `effGrad` of normalized potentials:
$\mathcal{D}(\tilde{U})_{\alpha\beta} = \ln\big(\Sigma^{\beta\alpha} q_\alpha / q_\beta\big)$.
-/
lemma effGrad_normalizePotential_eq_log_ratio (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (U : Potential0 K E) (p : Chain1 K)
    (x : Microstate E p.1.2.1) :
    effGrad K E (normalizePotential K E U) p x =
      Real.log (marginal p.2.subset (localGibbsDist p.1.1.1 (U p.1.1)) x /
        localGibbsDist p.1.2.1 (U p.1.2) x) := by
  rw [effGrad_eq_log_ratio_exp]
  have h1 : (fun y ↦ Real.exp (-normalizePotential K E U p.1.1 y)) =
      localGibbsDist p.1.1.1 (U p.1.1) :=
    funext (exp_neg_normalizePotential U p.1.1)
  have h2 : Real.exp (-normalizePotential K E U p.1.2 x) = localGibbsDist p.1.2.1 (U p.1.2) x :=
    exp_neg_normalizePotential U p.1.2 x
  rw [h1, h2]

/-- Partition-function offset identity comparing unnormalized and normalized `effGrad`:
$\mathcal{D}(U)_{\alpha\beta} = \mathcal{D}(\tilde{U})_{\alpha\beta} +
\ln Z_\alpha(U_\alpha) - \ln Z_\beta(U_\beta)$. -/
lemma effGrad_eq_effGrad_normalizePotential_add (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (U : Potential0 K E) (p : Chain1 K)
    (x : Microstate E p.1.2.1) :
    effGrad K E U p x = effGrad K E (normalizePotential K E U) p x +
      Real.log (localPartitionFn p.1.1.1 (U p.1.1)) -
      Real.log (localPartitionFn p.1.2.1 (U p.1.2)) := by
  have hnorm : normalizePotential K E U p.1.1 =
      U p.1.1 + fun _ ↦ Real.log (localPartitionFn p.1.1.1 (U p.1.1)) := rfl
  rw [effGrad_apply, effGrad_apply, normalizePotential_apply, hnorm, effEnergy_add_const]
  ring

private lemma log_div_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / b) = 0 ↔ a = b := by
  constructor
  · intro h
    have hpos : 0 < a / b := div_pos ha hb
    rcases Real.log_eq_zero.mp h with h0 | h1 | hm1
    · linarith
    · exact (div_eq_one_iff_eq hb.ne').mp h1
    · linarith
  · rintro rfl
    rw [div_self hb.ne', Real.log_one]

/-- Vanishing of `effGrad` on normalized potentials characterizes marginal consistency of local
Gibbs beliefs: $\mathcal{D}(\tilde{U}) = 0 \iff q \in \Gamma$. -/
lemma effGrad_normalizePotential_eq_zero_iff (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (U : Potential0 K E) :
    effGrad K E (normalizePotential K E U) = 0 ↔
      IsConsistentBelief K E (fun α ↦ localGibbsDist α.1 (U α)) := by
  classical
  let _ : ∀ α : K, Fintype (Microstate E α.1) := fun _ ↦ Pi.instFintype
  have hbel : IsBelief K E (fun α ↦ localGibbsDist α.1 (U α)) := by
    rw [isBelief_iff]
    exact fun α ↦ localGibbsDist_isProbDist α.1 (U α)
  rw [isConsistentBelief_iff_diff0_eq_zero, and_iff_right hbel]
  constructor
  · intro hzero
    ext p x
    have hp : effGrad K E (normalizePotential K E U) p x = 0 := congrFun (congrFun hzero p) x
    rw [effGrad_normalizePotential_eq_log_ratio] at hp
    have hm : 0 < marginal p.2.subset (localGibbsDist p.1.1.1 (U p.1.1)) x :=
      marginal_pos p.2.subset (localGibbsDist_pos p.1.1.1 (U p.1.1)) x
    have hq : 0 < localGibbsDist p.1.2.1 (U p.1.2) x := localGibbsDist_pos p.1.2.1 (U p.1.2) x
    have heq := (log_div_eq_zero_iff hm hq).mp hp
    rw [diff0_apply, Pi.sub_apply]
    change localGibbsDist p.1.2.1 (U p.1.2) x -
      marginal p.2.subset (localGibbsDist p.1.1.1 (U p.1.1)) x = 0
    rw [heq, sub_self]
  · intro hd
    ext p x
    have hx := congrFun (congrFun hd p) x
    rw [diff0_apply, Pi.sub_apply] at hx
    have hdx : marginal p.2.subset (localGibbsDist p.1.1.1 (U p.1.1)) x =
        localGibbsDist p.1.2.1 (U p.1.2) x := (sub_eq_zero.mp hx).symm
    rw [effGrad_normalizePotential_eq_log_ratio, hdx,
      div_self (localGibbsDist_pos _ _ _).ne', Real.log_one]
    rfl

/-- Vanishing of `effGrad K E U` characterizes marginal consistency $d_0(e^{-U}) = 0$ of the
unnormalized Boltzmann weights $e^{-U_\alpha}$. -/
theorem diff0_exp_neg_eq_zero_iff_effGrad_eq_zero (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (U : Potential0 K E) :
    diff0 K E (fun α x ↦ Real.exp (-U α x)) = 0 ↔ effGrad K E U = 0 := by
  constructor
  · intro hd
    ext p x
    have hx := congrFun (congrFun hd p) x
    rw [diff0_apply, Pi.sub_apply] at hx
    have heq : marginal p.2.subset (fun y ↦ Real.exp (-U p.1.1 y)) x =
        Real.exp (-U p.1.2 x) := (sub_eq_zero.mp hx).symm
    rw [effGrad_eq_log_ratio_exp, heq, div_self (Real.exp_pos _).ne', Real.log_one]
    rfl
  · intro hzero
    ext p x
    have hp : effGrad K E U p x = 0 := congrFun (congrFun hzero p) x
    rw [effGrad_eq_log_ratio_exp] at hp
    have hm : 0 < marginal p.2.subset (fun y ↦ Real.exp (-U p.1.1 y)) x :=
      marginal_pos p.2.subset (fun _ ↦ Real.exp_pos _) x
    have heq := (log_div_eq_zero_iff hm (Real.exp_pos _)).mp hp
    rw [diff0_apply, Pi.sub_apply]
    change Real.exp (-U p.1.2 x) - marginal p.2.subset (fun y ↦ Real.exp (-U p.1.1 y)) x = 0
    rw [heq, sub_self]

/-- Pointwise Boltzmann weights $q_\alpha = e^{-U_\alpha}$ form a consistent belief in $\Gamma$
if and only if they belong to the belief simplex $\Delta_0$ and $\mathcal{D}(U) = 0$. -/
theorem isConsistentBelief_exp_neg_iff (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (U : Potential0 K E) :
    IsConsistentBelief K E (fun α x ↦ Real.exp (-U α x)) ↔
      IsBelief K E (fun α x ↦ Real.exp (-U α x)) ∧ effGrad K E U = 0 := by
  rw [isConsistentBelief_iff_diff0_eq_zero, diff0_exp_neg_eq_zero_iff_effGrad_eq_zero]

end EffectiveEnergyGradient

end Papers.arxiv_2107_12230
