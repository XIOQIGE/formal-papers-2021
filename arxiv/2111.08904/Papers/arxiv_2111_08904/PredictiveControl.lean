module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Ayers, Dmitry Dmitrishin, Ami
   Radunskaya, Alexander Stokolos, Constantine Stokolos, "Search for Invariant Sets of the
   Generalized Tent Map", arXiv:2111.08904, https://arxiv.org/abs/2111.08904. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.DiscreteStability.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Dynamics.PeriodicPts.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Predictive Control Stabilization of Periodic Orbits

This module formalizes the general finite-dimensional predictive control stabilization framework
for discrete-time dynamical systems $x_{n+1} = f(x_n)$ on $\mathbb{R}^m$ from Section 1
(`arXiv:2111.08904`):

1. **Cycles and local asymptotic stability of cycles** (`Papers.arxiv_2111_08904.IsCycle`,
   `Papers.arxiv_2111_08904.IsLocallyAsymptoticallyStableCycle`): injective $T$-periodic
   sequences $\eta \colon \mathrm{Fin}\ T \to E$ with $f(\eta_k) = \eta_{(k+1) \bmod T}$,
   minimal-period characterizations, and equivalence between local asymptotic stability of a
   $T$-cycle and local asymptotic stability of each cycle point under the $T$-th iterate $F^T$
   when $F$ is continuous along the cycle.
2. **Predictive control map** (`Papers.arxiv_2111_08904.predictiveControlMap`): the controlled
   map $F(x) = f\bigl(\sum_{j=0}^{N-1} \vartheta_j f^{jT}(x)\bigr)$, preservation of $T$-cycles
   whenever $\sum_{j=0}^{N-1} \vartheta_j = 1$, and a concrete one-dimensional generalized tent-map
   witness (`Papers.arxiv_2111_08904.exists_cycle_predictiveControlMap_not_cycle`) showing that a
   cycle of the controlled system need not be a cycle of the open-loop map $f$.
3. **Cycle Jacobi matrix and multiplier criterion** (`Papers.arxiv_2111_08904.cycleJacobiMatrix`,
   `Papers.arxiv_2111_08904.controlMultiplierPoly`,
   `Papers.arxiv_2111_08904.predictiveControl_cycle_locallyAsymptoticallyStable`,
   `Papers.arxiv_2111_08904.predictiveControl_cycle_locallyAsymptoticallyStable_of_contDiff`):
   chain-rule identification of $\mathrm{d}(f^T)_{\eta_k}$ with the ordered product of coordinate
   Jacobi matrices along the cycle, and proof that if every complex multiplier
   $\mu \in \sigma_{\mathbb{C}}(J_{\mathrm{cyc}})$ satisfies
   $\|\mu \cdot (r(\mu))^T\| < 1$ for $r(\mu) = \sum_{j=0}^{N-1} \vartheta_j \mu^j$, then the
   $T$-cycle is locally asymptotically stable for the predictive control system.

## Main declarations

* `Papers.arxiv_2111_08904.IsCycle`, `Papers.arxiv_2111_08904.isCycle_def`,
  `Papers.arxiv_2111_08904.isCycle_iff`, `Papers.arxiv_2111_08904.IsCycle.pos`,
  `Papers.arxiv_2111_08904.IsCycle.injective`, `Papers.arxiv_2111_08904.IsCycle.map_eq`,
  `Papers.arxiv_2111_08904.IsCycle.iterate_eq`,
  `Papers.arxiv_2111_08904.IsCycle.isPeriodicPt`,
  `Papers.arxiv_2111_08904.IsCycle.minimalPeriod_eq`,
  `Papers.arxiv_2111_08904.isCycle_of_minimalPeriod`.
* `Papers.arxiv_2111_08904.IsLocallyAsymptoticallyStableCycle`,
  `Papers.arxiv_2111_08904.isLocallyAsymptoticallyStableCycle_def`,
  `Papers.arxiv_2111_08904.isLocallyAsymptoticallyStableCycle_iff`,
  `Papers.arxiv_2111_08904.IsLocallyAsymptoticallyStableCycle.isCycle`,
  `IsLocallyAsymptoticallyStableCycle.isDiscreteLocallyAsymptoticallyStable_iterate`,
  `Papers.arxiv_2111_08904.isLocallyAsymptoticallyStableCycle_of_forall_continuousAt_iterate`.
* `Papers.arxiv_2111_08904.predictiveControlMap`,
  `Papers.arxiv_2111_08904.predictiveControlMap_def`,
  `Papers.arxiv_2111_08904.predictiveControlMap_apply`,
  `Papers.arxiv_2111_08904.predictiveControlMap_succ`,
  `Papers.arxiv_2111_08904.isCycle_predictiveControlMap`,
  `Papers.arxiv_2111_08904.exists_cycle_predictiveControlMap_not_cycle`.
* `Papers.arxiv_2111_08904.cycleJacobiMatrix`,
  `Papers.arxiv_2111_08904.cycleJacobiMatrix_def`,
  `Papers.arxiv_2111_08904.hasFDerivAt_iterate_of_isCycle`,
  `Papers.arxiv_2111_08904.hasFDerivAt_iterate_of_isCycle_at`.
* `Papers.arxiv_2111_08904.controlMultiplierPoly`,
  `Papers.arxiv_2111_08904.controlMultiplierPoly_def`,
  `Papers.arxiv_2111_08904.aeval_controlMultiplierPoly`,
  `Papers.arxiv_2111_08904.predictiveControl_cycle_locallyAsymptoticallyStable`,
  `Papers.arxiv_2111_08904.predictiveControl_cycle_locallyAsymptoticallyStable_of_contDiff`.

## Source correspondence

Corresponds to `Tent.tex` (`arXiv:2111.08904`),
Section `\label{sec:background}`:
* Equation `\label{csys}`: `Papers.arxiv_2111_08904.predictiveControlMap`,
  `Papers.arxiv_2111_08904.predictiveControlMap_succ`,
  `Papers.arxiv_2111_08904.isCycle_predictiveControlMap`.
* Proposition `\label{Prop1}`:
  `Papers.arxiv_2111_08904.predictiveControl_cycle_locallyAsymptoticallyStable`,
  `Papers.arxiv_2111_08904.predictiveControl_cycle_locallyAsymptoticallyStable_of_contDiff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Papers.arxiv_2111_08904

/-! ### Section 1: Cycles and local asymptotic stability of cycles -/

section Cycles

/-- A sequence `η : Fin T → E` is a **$T$-cycle** of `f : E → E` if `0 < T`, `η` is injective,
and `f (η k) = η ((k + 1) mod T)` for every `k : Fin T`. -/
def IsCycle {E : Type*} (f : E → E) (T : ℕ) (η : Fin T → E) : Prop :=
  0 < T ∧ Function.Injective η ∧
    ∀ k : Fin T, f (η k) = η ⟨(k.1 + 1) % T, Nat.mod_lt _ k.pos⟩

/-- Definitional equality for `IsCycle`. -/
theorem isCycle_def {E : Type*} (f : E → E) (T : ℕ) (η : Fin T → E) :
    IsCycle f T η = (0 < T ∧ Function.Injective η ∧
      ∀ k : Fin T, f (η k) = η ⟨(k.1 + 1) % T, Nat.mod_lt _ k.pos⟩) := rfl

/-- Characterization of `IsCycle`. -/
@[simp, grind =]
theorem isCycle_iff {E : Type*} {f : E → E} {T : ℕ} {η : Fin T → E} :
    IsCycle f T η ↔ 0 < T ∧ Function.Injective η ∧
      ∀ k : Fin T, f (η k) = η ⟨(k.1 + 1) % T, Nat.mod_lt _ k.pos⟩ := Iff.rfl

/-- Positive period length of a cycle. -/
theorem IsCycle.pos {E : Type*} {f : E → E} {T : ℕ} {η : Fin T → E}
    (h : IsCycle f T η) : 0 < T := h.1

/-- Injectivity of the cyclic point indexing `η`. -/
theorem IsCycle.injective {E : Type*} {f : E → E} {T : ℕ} {η : Fin T → E}
    (h : IsCycle f T η) : Function.Injective η := h.2.1

/-- One-step transition along a cycle. -/
theorem IsCycle.map_eq {E : Type*} {f : E → E} {T : ℕ} {η : Fin T → E}
    (h : IsCycle f T η) (k : Fin T) :
    f (η k) = η ⟨(k.1 + 1) % T, Nat.mod_lt _ h.pos⟩ := h.2.2 k

/-- Iterated transition along a cycle: `f^[n] (η k) = η ((k + n) mod T)`. -/
theorem IsCycle.iterate_eq {E : Type*} {f : E → E} {T : ℕ} {η : Fin T → E}
    (h : IsCycle f T η) (n : ℕ) (k : Fin T) :
    f^[n] (η k) = η ⟨(k.1 + n) % T, Nat.mod_lt _ h.pos⟩ := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    exact congrArg η (Fin.ext (Nat.mod_eq_of_lt k.isLt).symm)
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h.map_eq]
    exact congrArg η (Fin.ext (by simp only [Nat.mod_add_mod, add_assoc]))

/-- Every point of a $T$-cycle is a $T$-periodic point of `f`. -/
theorem IsCycle.isPeriodicPt {E : Type*} {f : E → E} {T : ℕ} {η : Fin T → E}
    (h : IsCycle f T η) (k : Fin T) : Function.IsPeriodicPt f T (η k) := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, h.iterate_eq T k]
  exact congrArg η (Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt]))

/-- Every point of a $T$-cycle has minimal period `T` under `f`. -/
theorem IsCycle.minimalPeriod_eq {E : Type*} {f : E → E} {T : ℕ} {η : Fin T → E}
    (h : IsCycle f T η) (k : Fin T) : Function.minimalPeriod f (η k) = T := by
  set m := Function.minimalPeriod f (η k)
  have hm_dvd : m ∣ T := (h.isPeriodicPt k).minimalPeriod_dvd
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd h.pos
  have hm_per : f^[m] (η k) = η k := Function.isPeriodicPt_minimalPeriod f (η k)
  rw [h.iterate_eq m k] at hm_per
  have hmod : (k.1 + m) % T = k.1 := Fin.val_eq_of_eq (h.injective hm_per)
  have hmodeq : k.1 + m ≡ k.1 + 0 [MOD T] := by
    rw [Nat.ModEq, hmod, add_zero, Nat.mod_eq_of_lt k.isLt]
  have hT_dvd : T ∣ m :=
    Int.natCast_dvd.mp (dvd_neg.mp (by simpa using Nat.modEq_iff_dvd.mp hmodeq.symm))
  exact le_antisymm (Nat.le_of_dvd h.pos hm_dvd) (Nat.le_of_dvd hm_pos hT_dvd)

/-- Any point `x` with positive minimal period `T` generates a $T$-cycle `k ↦ f^[k] x`. -/
theorem isCycle_of_minimalPeriod {E : Type*} (f : E → E) (x : E) {T : ℕ}
    (hT : 0 < T) (hmin : Function.minimalPeriod f x = T) :
    IsCycle f T (fun k : Fin T ↦ f^[k.1] x) := by
  have hperT : f^[T] x = x := by
    have hp := Function.isPeriodicPt_minimalPeriod f x
    rwa [Function.IsPeriodicPt, Function.IsFixedPt, hmin] at hp
  refine ⟨hT, fun j k hjk ↦ ?_, fun k ↦ ?_⟩
  · by_contra hne
    suffices haux : ∀ a b : Fin T, a.1 < b.1 → f^[a.1] x = f^[b.1] x → False by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact haux j k hlt hjk
      · exact haux k j hlt hjk.symm
    intro a b hab hab_eq
    set d := b.1 - a.1
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
    have hd_lt : d < T := lt_of_le_of_lt (Nat.sub_le b.1 a.1) b.isLt
    have hper_d : Function.IsPeriodicPt f d x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt]
      calc f^[d] x
          = f^[d] (f^[T] x) := by rw [hperT]
        _ = f^[d + T] x := (Function.iterate_add_apply f d T x).symm
        _ = f^[(T - a.1) + b.1] x := by congr 1; omega
        _ = f^[T - a.1] (f^[b.1] x) := Function.iterate_add_apply f (T - a.1) b.1 x
        _ = f^[T - a.1] (f^[a.1] x) := by rw [hab_eq]
        _ = f^[(T - a.1) + a.1] x := (Function.iterate_add_apply f (T - a.1) a.1 x).symm
        _ = f^[T] x := by congr 1; omega
        _ = x := hperT
    have hT_dvd : T ∣ d := by have hdvd := hper_d.minimalPeriod_dvd; rwa [hmin] at hdvd
    exact hd_lt.not_ge (Nat.le_of_dvd hd_pos hT_dvd)
  · rw [← Function.iterate_succ_apply' f k.1 x]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt k.isLt) with hlt | heq
    · simp [Nat.mod_eq_of_lt hlt]
    · have heq' : k.1 + 1 = T := heq
      simp [heq', hperT]

private lemma IsCycle.shift {E : Type*} {f : E → E} {T : ℕ} {η : Fin T → E}
    (h : IsCycle f T η) (k : Fin T) :
    IsCycle f T (fun j : Fin T ↦ η ⟨(k.1 + j.1) % T, Nat.mod_lt _ h.pos⟩) := by
  refine ⟨h.pos, fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_⟩
  · have hmodeq : k.1 + j₁.1 ≡ k.1 + j₂.1 [MOD T] := Fin.val_eq_of_eq (h.injective hj)
    have hmod : j₁.1 % T = j₂.1 % T := hmodeq.add_left_cancel' k.1
    rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
    exact Fin.ext hmod
  · rw [h.map_eq]
    exact congrArg η (Fin.ext (by simp only [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]))

end Cycles

section CycleStability

/-- A sequence `η : Fin T → E` is a **locally asymptotically stable $T$-cycle** of `F : E → E`
if it is a $T$-cycle of `F`, is orbitally Lyapunov stable uniformly across cycle phases, and
attracts a uniform neighborhood of each point of the cycle along the forward orbit. -/
def IsLocallyAsymptoticallyStableCycle {E : Type*} [PseudoMetricSpace E]
    (F : E → E) (T : ℕ) (η : Fin T → E) : Prop :=
  IsCycle F T η ∧
    (∀ ε > 0, ∃ δ > 0, ∀ k : Fin T, ∀ x : E, dist x (η k) < δ →
      ∀ n : ℕ, dist (F^[n] x) (η ⟨(k.1 + n) % T, Nat.mod_lt _ k.pos⟩) < ε) ∧
    (∃ r > 0, ∀ k : Fin T, ∀ x : E, dist x (η k) < r →
      Tendsto (fun n : ℕ ↦ dist (F^[n] x) (η ⟨(k.1 + n) % T, Nat.mod_lt _ k.pos⟩))
        atTop (𝓝 0))

/-- Definitional equality for `IsLocallyAsymptoticallyStableCycle`. -/
theorem isLocallyAsymptoticallyStableCycle_def {E : Type*} [PseudoMetricSpace E]
    (F : E → E) (T : ℕ) (η : Fin T → E) :
    IsLocallyAsymptoticallyStableCycle F T η = (IsCycle F T η ∧
      (∀ ε > 0, ∃ δ > 0, ∀ k : Fin T, ∀ x : E, dist x (η k) < δ →
        ∀ n : ℕ, dist (F^[n] x) (η ⟨(k.1 + n) % T, Nat.mod_lt _ k.pos⟩) < ε) ∧
      (∃ r > 0, ∀ k : Fin T, ∀ x : E, dist x (η k) < r →
        Tendsto (fun n : ℕ ↦ dist (F^[n] x) (η ⟨(k.1 + n) % T, Nat.mod_lt _ k.pos⟩))
          atTop (𝓝 0))) := rfl

/-- Characterization of `IsLocallyAsymptoticallyStableCycle`. -/
@[simp, grind =]
theorem isLocallyAsymptoticallyStableCycle_iff {E : Type*} [PseudoMetricSpace E]
    {F : E → E} {T : ℕ} {η : Fin T → E} :
    IsLocallyAsymptoticallyStableCycle F T η ↔ IsCycle F T η ∧
      (∀ ε > 0, ∃ δ > 0, ∀ k : Fin T, ∀ x : E, dist x (η k) < δ →
        ∀ n : ℕ, dist (F^[n] x) (η ⟨(k.1 + n) % T, Nat.mod_lt _ k.pos⟩) < ε) ∧
      (∃ r > 0, ∀ k : Fin T, ∀ x : E, dist x (η k) < r →
        Tendsto (fun n : ℕ ↦ dist (F^[n] x) (η ⟨(k.1 + n) % T, Nat.mod_lt _ k.pos⟩))
          atTop (𝓝 0)) := Iff.rfl

/-- Underlying cycle projection of `IsLocallyAsymptoticallyStableCycle`. -/
theorem IsLocallyAsymptoticallyStableCycle.isCycle {E : Type*} [PseudoMetricSpace E]
    {F : E → E} {T : ℕ} {η : Fin T → E}
    (h : IsLocallyAsymptoticallyStableCycle F T η) : IsCycle F T η := h.1

/-- If `η` is a locally asymptotically stable $T$-cycle of `F`, then every point `η k` is a
discrete-time locally asymptotically stable fixed point of `F^[T]`. -/
theorem IsLocallyAsymptoticallyStableCycle.isDiscreteLocallyAsymptoticallyStable_iterate
    {E : Type*} [PseudoMetricSpace E] {F : E → E} {T : ℕ} {η : Fin T → E}
    (h : IsLocallyAsymptoticallyStableCycle F T η) (k : Fin T) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (F^[T]) (η k) := by
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_dist]
  have hidx : ∀ m : ℕ, (⟨(k.1 + T * m) % T, Nat.mod_lt _ k.pos⟩ : Fin T) = k := fun m ↦
    Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, hstab⟩ := h.2.1 ε hε
    refine ⟨δ, hδ, fun x hx m ↦ ?_⟩
    rw [← Function.iterate_mul]
    simpa only [hidx m] using hstab k x hx (T * m)
  · obtain ⟨r, hr, hattr⟩ := h.2.2
    refine ⟨r, hr, fun x hx ↦ ?_⟩
    have hmul : Tendsto (fun m : ℕ ↦ T * m) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m h.isCycle.pos) tendsto_id
    refine ((hattr k x hx).comp hmul).congr fun m ↦ ?_
    simp only [Function.comp_apply, ← Function.iterate_mul, hidx m]

private lemma continuousAt_iterate_of_isCycle {E : Type*} [TopologicalSpace E]
    {F : E → E} {T : ℕ} {η : Fin T → E} (hcyc : IsCycle F T η)
    (hcont : ∀ k : Fin T, ContinuousAt F (η k)) (j : ℕ) (k : Fin T) :
    ContinuousAt (F^[j]) (η k) := by
  induction j generalizing k with
  | zero => exact continuousAt_id
  | succ j ih =>
    have hcomp : F^[j + 1] = F^[j] ∘ F := funext fun x ↦ Function.iterate_succ_apply F j x
    rw [hcomp]
    refine ContinuousAt.comp ?_ (hcont k)
    rw [hcyc.map_eq k]
    exact ih ⟨(k.1 + 1) % T, Nat.mod_lt _ hcyc.pos⟩

/-- If `η` is a $T$-cycle of `F`, `F` is continuous at every point of `η`, and every point `η k`
is locally asymptotically stable for `F^[T]`, then `η` is a locally asymptotically stable
$T$-cycle of `F`. -/
theorem isLocallyAsymptoticallyStableCycle_of_forall_continuousAt_iterate
    {E : Type*} [PseudoMetricSpace E] {F : E → E} {T : ℕ} {η : Fin T → E}
    (hcyc : IsCycle F T η) (hcont : ∀ k : Fin T, ContinuousAt F (η k))
    (hstab : ∀ k : Fin T, Dynamics.IsDiscreteLocallyAsymptoticallyStable (F^[T]) (η k)) :
    IsLocallyAsymptoticallyStableCycle F T η := by
  classical
  have hneT : Nonempty (Fin T) := ⟨⟨0, hcyc.pos⟩⟩
  have hstab_dist : ∀ k : Fin T,
      (∀ ε > 0, ∃ δ > 0, ∀ x : E, dist x (η k) < δ → ∀ q : ℕ, dist ((F^[T])^[q] x) (η k) < ε) ∧
      (∃ r > 0, ∀ x : E, dist x (η k) < r →
        Tendsto (fun q : ℕ ↦ dist ((F^[T])^[q] x) (η k)) atTop (𝓝 0)) :=
    fun k ↦ Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_dist.mp (hstab k)
  refine ⟨hcyc, fun ε hε ↦ ?_, ?_⟩
  · have hpair : ∀ p : Fin T × Fin T, ∃ δ > 0, ∀ y : E, dist y (η p.1) < δ →
        dist (F^[p.2.1] y) (η ⟨(p.1.1 + p.2.1) % T, Nat.mod_lt _ hcyc.pos⟩) < ε := by
      rintro ⟨k, j⟩
      have hca := Metric.continuousAt_iff.mp
        (continuousAt_iterate_of_isCycle hcyc hcont j.1 k) ε hε
      rwa [hcyc.iterate_eq j.1 k] at hca
    choose δ_fn hδ_pos hδ_prop using hpair
    let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_fn
    have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hδ_pos p
    choose δ₂ hδ₂_pos hδ₂_prop using fun k ↦ (hstab_dist k).1 δ₁ hδ₁_pos
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ₂
    have hδ_pos' : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hδ₂_pos k
    refine ⟨δ, hδ_pos', fun k x hx n ↦ ?_⟩
    set q := n / T
    let j : Fin T := ⟨n % T, Nat.mod_lt n hcyc.pos⟩
    have hq_dist : dist (F^[T * q] x) (η k) < δ₁ := by
      simpa only [Function.iterate_mul] using
        hδ₂_prop k x (hx.trans_le (Finset.inf'_le δ₂ (Finset.mem_univ k))) q
    have hstep := hδ_prop (k, j) (F^[T * q] x)
      (hq_dist.trans_le (Finset.inf'_le δ_fn (Finset.mem_univ (k, j))))
    have hiter_eq : F^[j.1] (F^[T * q] x) = F^[n] x := by
      rw [← Function.iterate_add_apply, add_comm]
      exact congrArg (fun m ↦ F^[m] x) (Nat.div_add_mod n T)
    have hidx_eq : (⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩ : Fin T) =
        ⟨(k.1 + n) % T, Nat.mod_lt _ k.pos⟩ := Fin.ext (by simp [j, Nat.add_mod_mod])
    rwa [hiter_eq, hidx_eq] at hstep
  · choose r_fn hr_pos hr_prop using fun k ↦ (hstab_dist k).2
    let r : ℝ := Finset.univ.inf' Finset.univ_nonempty r_fn
    have hr_pos' : 0 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hr_pos k
    refine ⟨r, hr_pos', fun k x hx ↦ ?_⟩
    have htend_q : Tendsto (fun q : ℕ ↦ F^[T * q] x) atTop (𝓝 (η k)) := by
      refine tendsto_iff_dist_tendsto_zero.mpr ?_
      simpa only [← Function.iterate_mul] using
        hr_prop k x (hx.trans_le (Finset.inf'_le r_fn (Finset.mem_univ k)))
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hj_lim : ∀ j : Fin T, ∃ Q : ℕ, ∀ q ≥ Q,
        dist (F^[T * q + j.1] x) (η ⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩) < ε := by
      intro j
      have hcont_j := (continuousAt_iterate_of_isCycle hcyc hcont j.1 k).tendsto.comp htend_q
      rw [hcyc.iterate_eq j.1 k] at hcont_j
      obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp hcont_j ε hε
      exact ⟨Q, fun q hq ↦ by
        simpa only [Function.comp_apply, ← Function.iterate_add_apply, add_comm j.1 (T * q)]
          using hQ q hq⟩
    choose Q_fn hQ_prop using hj_lim
    let Q : ℕ := Finset.univ.sup Q_fn
    refine ⟨Q * T, fun n hn ↦ ?_⟩
    set q := n / T
    let j : Fin T := ⟨n % T, Nat.mod_lt n hcyc.pos⟩
    have hdist := hQ_prop j q ((Finset.le_sup (Finset.mem_univ j)).trans
      ((Nat.le_div_iff_mul_le hcyc.pos).mpr hn))
    have hnq : T * q + j.1 = n := Nat.div_add_mod n T
    have hidx_eq : (⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩ : Fin T) =
        ⟨(k.1 + n) % T, Nat.mod_lt _ k.pos⟩ := Fin.ext (by simp [j, Nat.add_mod_mod])
    rw [hnq, hidx_eq] at hdist
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hdist

end CycleStability

/-! ### Section 2: Predictive control map and cycle preservation -/

section PredictiveControlMap

/-- The **predictive control map** of horizon `N` and cycle period `T` with weight vector
`ϑ : Fin N → ℝ` associated with `f : E → E`:
`F(x) = f (∑ j : Fin N, ϑ j • f^[j * T] x)`. -/
def predictiveControlMap {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (T N : ℕ) (ϑ : Fin N → ℝ) (x : E) : E :=
  f (∑ j : Fin N, ϑ j • f^[j.1 * T] x)

/-- Definitional equality for `predictiveControlMap`. -/
theorem predictiveControlMap_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (T N : ℕ) (ϑ : Fin N → ℝ) (x : E) :
    predictiveControlMap f T N ϑ x = f (∑ j : Fin N, ϑ j • f^[j.1 * T] x) := rfl

/-- Evaluation of `predictiveControlMap`. -/
@[simp, grind =]
theorem predictiveControlMap_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (T N : ℕ) (ϑ : Fin N → ℝ) (x : E) :
    predictiveControlMap f T N ϑ x = f (∑ j : Fin N, ϑ j • f^[j.1 * T] x) := rfl

/-- Unfolding `predictiveControlMap` at successor horizon `N + 1` into the current state term
and future `T`-step iterate terms. -/
theorem predictiveControlMap_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (T N : ℕ) (ϑ : Fin (N + 1) → ℝ) (x : E) :
    predictiveControlMap f T (N + 1) ϑ x =
      f (ϑ 0 • x + ∑ j : Fin N, ϑ j.succ • f^[(j.1 + 1) * T] x) := by
  simp [predictiveControlMap_apply, Fin.sum_univ_succ]

private lemma predictiveControlMap_eq_on_cycle {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → E} {T N : ℕ} {η : Fin T → E} {ϑ : Fin N → ℝ}
    (hcyc : IsCycle f T η) (hsum : ∑ j : Fin N, ϑ j = 1) (k : Fin T) :
    predictiveControlMap f T N ϑ (η k) = f (η k) := by
  rw [predictiveControlMap_apply]
  have hterm : ∀ j : Fin N, ϑ j • f^[j.1 * T] (η k) = ϑ j • η k := fun j ↦ by
    rw [hcyc.iterate_eq (j.1 * T) k]
    exact congrArg (fun idx ↦ ϑ j • η idx) (Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt]))
  simp_rw [hterm, ← Finset.sum_smul, hsum, one_smul]

/-- Any $T$-cycle `η` of `f` remains a $T$-cycle of `predictiveControlMap f T N ϑ` whenever the
control weights satisfy `∑ j : Fin N, ϑ j = 1`. -/
theorem isCycle_predictiveControlMap {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → E} {T N : ℕ} {η : Fin T → E} {ϑ : Fin N → ℝ}
    (hcyc : IsCycle f T η) (hsum : ∑ j : Fin N, ϑ j = 1) :
    IsCycle (predictiveControlMap f T N ϑ) T η :=
  ⟨hcyc.pos, hcyc.injective, fun k ↦ by
    rw [predictiveControlMap_eq_on_cycle hcyc hsum k, hcyc.map_eq k]⟩

/-- Concrete one-dimensional generalized tent-map witness showing that a cycle of the predictive
control system (`∑ j, ϑ j = 1`) need not be a cycle of the uncontrolled map `f`. -/
theorem exists_cycle_predictiveControlMap_not_cycle :
    ∃ (f : ℝ → ℝ) (T N : ℕ) (ϑ : Fin N → ℝ) (η : Fin T → ℝ),
      0 < N ∧ (∑ j : Fin N, ϑ j = 1) ∧
        IsCycle (predictiveControlMap f T N ϑ) T η ∧ ¬ IsCycle f T η := by
  let f : ℝ → ℝ := fun x ↦ 3 * min x (1 - x)
  let ϑ : Fin 2 → ℝ := ![3 / 2, -1 / 2]
  let η : Fin 1 → ℝ := ![9 / 16]
  refine ⟨f, 1, 2, ϑ, η, by omega, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two, ϑ]
    norm_num
  · refine ⟨by omega, fun a b _ ↦ Subsingleton.elim a b, Fin.forall_fin_one.mpr ?_⟩
    simp only [Fin.val_zero, zero_add, Nat.mod_self, predictiveControlMap_apply, Fin.sum_univ_two,
      zero_mul, Function.iterate_zero, id_eq, Fin.isValue, smul_eq_mul, f, ϑ, η,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · intro hcyc
    have hmap := hcyc.map_eq 0
    simp only [Fin.val_zero, zero_add, Nat.mod_self, f, η, Matrix.cons_val_zero] at hmap
    norm_num at hmap

end PredictiveControlMap

/-! ### Section 3: Cycle Jacobi matrix, chain rule, and Proposition 1 -/

section CycleJacobiMatrix

/-- The **Jacobi matrix of a $T$-cycle** `η : Fin T → Fin m → ℝ` for
`f : (Fin m → ℝ) → (Fin m → ℝ)`, defined as the ordered product
`J(η_{T-1}) * J(η_{T-2}) * ⋯ * J(η_0)` of coordinate Jacobi matrices along the cycle. -/
noncomputable def cycleJacobiMatrix {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (T : ℕ) (η : Fin T → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  List.foldl (· * ·) 1 ((List.finRange T).reverse.map fun j ↦ Dynamics.jacobianMatrix f (η j))

/-- Definitional equality for `cycleJacobiMatrix`. -/
theorem cycleJacobiMatrix_def {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (T : ℕ) (η : Fin T → Fin m → ℝ) :
    cycleJacobiMatrix f T η =
      List.foldl (· * ·) 1
        ((List.finRange T).reverse.map fun j ↦ Dynamics.jacobianMatrix f (η j)) := rfl

private lemma foldl_mul_eq_mul_foldl {α : Type*} [Monoid α] (a : α) (L : List α) :
    List.foldl (· * ·) a L = a * List.foldl (· * ·) 1 L := by
  induction L generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * x), ih x, mul_assoc]

private lemma foldl_mul_one_cons {α : Type*} [Monoid α] (x : α) (L : List α) :
    List.foldl (· * ·) 1 (x :: L) = x * List.foldl (· * ·) 1 L := by
  simp only [List.foldl_cons, one_mul]
  exact foldl_mul_eq_mul_foldl x L

private lemma foldl_mul_one_append {α : Type*} [Monoid α] (L₁ L₂ : List α) :
    List.foldl (· * ·) 1 (L₁ ++ L₂) =
      List.foldl (· * ·) 1 L₁ * List.foldl (· * ·) 1 L₂ := by
  induction L₁ with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, foldl_mul_one_cons, foldl_mul_one_cons, ih, mul_assoc]

private lemma mulVecLin_jacobianMatrix_clm {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ))
    (x : Fin m → ℝ) :
    (Matrix.mulVecLin (Dynamics.jacobianMatrix F x)).toContinuousLinearMap = fderiv ℝ F x :=
  ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun (Dynamics.toLin'_jacobianMatrix F x) v

private lemma mulVecLin_mul_clm {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.mulVecLin A).toContinuousLinearMap.comp
        (Matrix.mulVecLin B).toContinuousLinearMap =
      (Matrix.mulVecLin (A * B)).toContinuousLinearMap := by
  ext v
  simp [Matrix.mulVec_mulVec]

private lemma mulVecLin_one_clm (m : ℕ) :
    (Matrix.mulVecLin (1 : Matrix (Fin m) (Fin m) ℝ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
  ext v
  simp

private noncomputable def partialCycleJacobi {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (T : ℕ) (η : Fin T → Fin m → ℝ) (n : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  List.foldl (· * ·) 1
    (((List.finRange T).take n).reverse.map fun j ↦ Dynamics.jacobianMatrix f (η j))

private lemma partialCycleJacobi_zero {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (T : ℕ) (η : Fin T → Fin m → ℝ) :
    partialCycleJacobi f T η 0 = 1 := rfl

private lemma partialCycleJacobi_succ {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (T : ℕ) (η : Fin T → Fin m → ℝ) {n : ℕ} (hn : n < T) :
    partialCycleJacobi f T η (n + 1) =
      Dynamics.jacobianMatrix f (η ⟨n, hn⟩) * partialCycleJacobi f T η n := by
  unfold partialCycleJacobi
  have hlen : n < (List.finRange T).length := by simpa using hn
  rw [List.take_succ_eq_append_getElem hlen]
  simp only [List.getElem_finRange, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons]
  exact foldl_mul_one_cons _ _

private lemma partialCycleJacobi_self {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (T : ℕ) (η : Fin T → Fin m → ℝ) :
    partialCycleJacobi f T η T = cycleJacobiMatrix f T η := by
  unfold partialCycleJacobi cycleJacobiMatrix
  rw [List.take_of_length_le (by simp)]

/-- Chain-rule identification of the Fréchet derivative of `f^[T]` at `η 0` with `cycleJacobiMatrix`
along a $T$-cycle `η`. -/
theorem hasFDerivAt_iterate_of_isCycle {m T : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {η : Fin T → Fin m → ℝ} (hcyc : IsCycle f T η)
    (hdiff : ∀ k : Fin T, DifferentiableAt ℝ f (η k)) :
    HasFDerivAt (f^[T])
      (Matrix.mulVecLin (cycleJacobiMatrix f T η)).toContinuousLinearMap
      (η ⟨0, hcyc.pos⟩) := by
  have hstep : ∀ n : ℕ, n ≤ T →
      HasFDerivAt (f^[n])
        (Matrix.mulVecLin (partialCycleJacobi f T η n)).toContinuousLinearMap
        (η ⟨0, hcyc.pos⟩) := by
    intro n hn
    induction n with
    | zero =>
      rw [partialCycleJacobi_zero, mulVecLin_one_clm]
      exact hasFDerivAt_id (η ⟨0, hcyc.pos⟩)
    | succ n ih =>
      have hn_lt : n < T := hn
      have hiter : f^[n] (η ⟨0, hcyc.pos⟩) = η ⟨n, hn_lt⟩ := by
        rw [hcyc.iterate_eq n ⟨0, hcyc.pos⟩]
        exact congrArg η (Fin.ext (by simp [Nat.mod_eq_of_lt hn_lt]))
      have hf : HasFDerivAt f
          (Matrix.mulVecLin (Dynamics.jacobianMatrix f (η ⟨n, hn_lt⟩))).toContinuousLinearMap
          (f^[n] (η ⟨0, hcyc.pos⟩)) := by
        rw [hiter, mulVecLin_jacobianMatrix_clm]
        exact (hdiff ⟨n, hn_lt⟩).hasFDerivAt
      have hcomp : f^[n + 1] = f ∘ f^[n] := funext fun x ↦ Function.iterate_succ_apply' f n x
      rw [hcomp, partialCycleJacobi_succ f T η hn_lt, ← mulVecLin_mul_clm]
      exact hf.comp (η ⟨0, hcyc.pos⟩) (ih (Nat.le_of_lt hn_lt))
  rw [← partialCycleJacobi_self f T η]
  exact hstep T le_rfl

/-- Shifted chain-rule identification of the Fréchet derivative of `f^[T]` at any cycle point
`η k` (`k : Fin T`) with the cyclically shifted `cycleJacobiMatrix`. -/
theorem hasFDerivAt_iterate_of_isCycle_at {m T : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {η : Fin T → Fin m → ℝ} (hcyc : IsCycle f T η)
    (hdiff : ∀ j : Fin T, DifferentiableAt ℝ f (η j)) (k : Fin T) :
    HasFDerivAt (f^[T])
      (Matrix.mulVecLin (cycleJacobiMatrix f T
        (fun j ↦ η ⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩))).toContinuousLinearMap
      (η k) := by
  let η' : Fin T → Fin m → ℝ := fun j ↦ η ⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩
  have h0 := hasFDerivAt_iterate_of_isCycle (hcyc.shift k) (fun j ↦ hdiff _)
  have hη0 : η' ⟨0, (hcyc.shift k).pos⟩ = η k :=
    congrArg η (Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt]))
  change HasFDerivAt (f^[T]) _ (η' ⟨0, (hcyc.shift k).pos⟩) at h0
  rwa [hη0] at h0

end CycleJacobiMatrix

/-! ### Section 4: Multiplier polynomial and Proposition 1 -/

section PropositionOne

/-- The **control multiplier polynomial** $r(\mu) = \sum_{j=0}^{N-1} \vartheta_j \mu^j$
associated with weight vector `ϑ : Fin N → ℝ`. -/
noncomputable def controlMultiplierPoly {N : ℕ} (ϑ : Fin N → ℝ) : Polynomial ℝ :=
  ∑ j : Fin N, Polynomial.C (ϑ j) * Polynomial.X ^ j.1

/-- Definitional equality for `controlMultiplierPoly`. -/
theorem controlMultiplierPoly_def {N : ℕ} (ϑ : Fin N → ℝ) :
    controlMultiplierPoly ϑ = ∑ j : Fin N, Polynomial.C (ϑ j) * Polynomial.X ^ j.1 := rfl

/-- Evaluation of `controlMultiplierPoly ϑ` in any `ℝ`-algebra `A`. -/
@[simp, grind =]
theorem aeval_controlMultiplierPoly {N : ℕ} {A : Type*} [Semiring A] [Algebra ℝ A]
    (ϑ : Fin N → ℝ) (x : A) :
    Polynomial.aeval x (controlMultiplierPoly ϑ) = ∑ j : Fin N, ϑ j • x ^ j.1 := by
  simp [controlMultiplierPoly_def, Algebra.smul_def]

private noncomputable def cycMatProd {m : ℕ} (T : ℕ)
    (J : Fin T → Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  List.foldl (· * ·) 1 ((List.finRange T).reverse.map J)

private lemma finRange_map_shift {T : ℕ} (k : Fin T) :
    (List.finRange T).map (fun j : Fin T ↦ (⟨(k.1 + j.1) % T, Nat.mod_lt _ k.pos⟩ : Fin T)) =
      (List.finRange T).drop k.1 ++ (List.finRange T).take k.1 := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp [Nat.sub_add_cancel k.isLt.le]
  · simp only [List.length_map, List.length_finRange] at hi₁
    ext
    simp only [List.getElem_map, List.getElem_finRange]
    by_cases hi : i < T - k.1
    · have hi_drop : i < ((List.finRange T).drop k.1).length := by
        simpa [List.length_drop, List.length_finRange] using hi
      rw [List.getElem_append_left hi_drop]
      simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
      exact Nat.mod_eq_of_lt (by omega)
    · have hi_drop : ¬ (i < ((List.finRange T).drop k.1).length) := by
        simpa [List.length_drop, List.length_finRange] using hi
      rw [List.getElem_append_right (not_lt.mp hi_drop)]
      simp only [List.length_drop, List.length_finRange, List.getElem_take, List.getElem_finRange,
        Fin.val_cast]
      have hdecomp : k.1 + i = T + (i - (T - k.1)) := by omega
      rw [hdecomp, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)

private lemma cycMatProd_split {m : ℕ} (T : ℕ)
    (J : Fin T → Matrix (Fin m) (Fin m) ℝ) (k : Fin T) :
    cycMatProd T J =
      List.foldl (· * ·) 1 (((List.finRange T).drop k.1).reverse.map J) *
      List.foldl (· * ·) 1 (((List.finRange T).take k.1).reverse.map J) ∧
    cycMatProd T (fun j ↦ J ⟨(k.1 + j.1) % T, Nat.mod_lt _ k.pos⟩) =
      List.foldl (· * ·) 1 (((List.finRange T).take k.1).reverse.map J) *
      List.foldl (· * ·) 1 (((List.finRange T).drop k.1).reverse.map J) := by
  let L₁ := (List.finRange T).take k.1
  let L₂ := (List.finRange T).drop k.1
  refine ⟨?_, ?_⟩
  · have hsplit : List.finRange T = L₁ ++ L₂ := (List.take_append_drop k.1 (List.finRange T)).symm
    have hmap : (List.finRange T).reverse.map J = L₂.reverse.map J ++ L₁.reverse.map J := by
      conv_lhs => rw [hsplit, List.reverse_append, List.map_append]
    unfold cycMatProd
    rw [hmap]
    exact foldl_mul_one_append _ _
  · have hcomp : (fun j : Fin T ↦ J ⟨(k.1 + j.1) % T, Nat.mod_lt _ k.pos⟩) =
        J ∘ (fun j : Fin T ↦ ⟨(k.1 + j.1) % T, Nat.mod_lt _ k.pos⟩) := rfl
    have hmap : (List.finRange T).reverse.map
        (fun j ↦ J ⟨(k.1 + j.1) % T, Nat.mod_lt _ k.pos⟩) =
        L₁.reverse.map J ++ L₂.reverse.map J := by
      rw [hcomp, ← List.map_map, List.map_reverse, finRange_map_shift k,
        List.reverse_append, List.map_append]
    unfold cycMatProd
    rw [hmap]
    exact foldl_mul_one_append _ _

private lemma mul_cycMatProd_shift {m : ℕ} (T : ℕ)
    (J : Fin T → Matrix (Fin m) (Fin m) ℝ) (k : Fin T) :
    J k * cycMatProd T (fun j ↦ J ⟨(k.1 + j.1) % T, Nat.mod_lt _ k.pos⟩) =
      cycMatProd T (fun j ↦ J ⟨((k.1 + 1) % T + j.1) % T, Nat.mod_lt _ k.pos⟩) * J k := by
  let J' : Fin T → Matrix (Fin m) (Fin m) ℝ :=
    fun j ↦ J ⟨(k.1 + j.1) % T, Nat.mod_lt _ k.pos⟩
  have hnext : (fun j : Fin T ↦ J ⟨((k.1 + 1) % T + j.1) % T, Nat.mod_lt _ k.pos⟩) =
      (fun j : Fin T ↦ J' ⟨(1 % T + j.1) % T, Nat.mod_lt _ k.pos⟩) := by
    funext j
    exact congrArg J (Fin.ext (by simp only [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]))
  rw [hnext]
  by_cases hT1 : T = 1
  · subst hT1
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hprod : cycMatProd 1 J' = J 0 := by
      unfold cycMatProd
      have hfr : List.finRange 1 = [0] := rfl
      simp [hfr, J']
    have h10 : (1 : ℕ) % 1 = 0 := rfl
    have hsame : (fun j : Fin 1 ↦ J' ⟨j.1 % 1, Nat.mod_lt _ Nat.one_pos⟩) = J' :=
      funext fun j ↦ congrArg J' (Fin.ext (by simp))
    change J 0 * cycMatProd 1 J' = _
    simp only [h10, zero_add, hsame, hprod]
  · have h1_lt : 1 < T := lt_of_le_of_ne k.pos (Ne.symm hT1)
    let k₁ : Fin T := ⟨1, h1_lt⟩
    obtain ⟨hJ', hJ'_shift⟩ := cycMatProd_split T J' k₁
    have htake : (List.finRange T).take 1 = [⟨0, k.pos⟩] := by
      have hlen : 0 < (List.finRange T).length := by simpa using k.pos
      simpa using List.take_succ_eq_append_getElem hlen
    have hB : List.foldl (· * ·) 1 (((List.finRange T).take k₁.1).reverse.map J') = J k := by
      have hk_eq : J' ⟨0, k.pos⟩ = J k :=
        congrArg J (Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt]))
      have hk1 : k₁.1 = 1 := rfl
      rw [hk1, htake]
      simpa using hk_eq
    have h1_mod : (1 : ℕ) % T = 1 := Nat.mod_eq_of_lt h1_lt
    have hfn : (fun j : Fin T ↦ J' ⟨(1 % T + j.1) % T, Nat.mod_lt _ k.pos⟩) =
        (fun j : Fin T ↦ J' ⟨(k₁.1 + j.1) % T, Nat.mod_lt _ k₁.pos⟩) :=
      funext fun j ↦ congrArg J' (Fin.ext (by simp [k₁, h1_mod]))
    change J k * cycMatProd T J' = _
    rw [hfn, hJ', hJ'_shift, hB, mul_assoc]

private lemma spectrum_mul_comm_complex {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    spectrum ℂ (A * B) = spectrum ℂ (B * A) := by
  suffices hsub : ∀ X Y : Matrix (Fin m) (Fin m) ℂ, spectrum ℂ (X * Y) ⊆ spectrum ℂ (Y * X) from
    Set.Subset.antisymm (hsub A B) (hsub B A)
  intro X Y μ hμ
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ ⊢
  obtain ⟨v, hv_ne, hXYv⟩ := hμ
  by_cases hYv : Y *ᵥ v = 0
  · have hμv : μ • v = 0 := by
      rw [← hXYv, ← Matrix.mulVec_mulVec, hYv, Matrix.mulVec_zero]
    obtain rfl : μ = 0 := (smul_eq_zero.mp hμv).resolve_right hv_ne
    have hdetY : Y.det = 0 := by
      by_contra hdet
      obtain ⟨Yinv, hYinv⟩ :=
        ((Matrix.isUnit_iff_isUnit_det Y).mpr (Ne.isUnit hdet)).exists_left_inv
      have hv0 : v = 0 := by
        calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
          _ = (Yinv * Y) *ᵥ v := by rw [hYinv]
          _ = Yinv *ᵥ (Y *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hYv, Matrix.mulVec_zero]
      exact hv_ne hv0
    have hnotu : ¬ IsUnit (Y * X) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, hdetY, zero_mul]
      simp
    have h0mem : (0 : ℂ) ∈ spectrum ℂ (Y * X) := by
      rw [spectrum.mem_iff]
      simpa using hnotu
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at h0mem
    simpa using h0mem
  · refine ⟨Y *ᵥ v, hYv, ?_⟩
    calc (Y * X) *ᵥ (Y *ᵥ v)
        = Y *ᵥ ((X * Y) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Y *ᵥ (μ • v) := by rw [hXYv]
      _ = μ • (Y *ᵥ v) := Matrix.mulVec_smul Y μ v

private lemma spectrum_cycMatProd_shift {m : ℕ} (T : ℕ)
    (J : Fin T → Matrix (Fin m) (Fin m) ℝ) (k : Fin T) :
    spectrum ℂ ((cycMatProd T (fun j ↦ J ⟨(k.1 + j.1) % T, Nat.mod_lt _ k.pos⟩)).map
        Complex.ofRealHom) =
      spectrum ℂ ((cycMatProd T J).map Complex.ofRealHom) := by
  obtain ⟨h1, h2⟩ := cycMatProd_split T J k
  rw [h1, h2, Matrix.map_mul, Matrix.map_mul]
  exact spectrum_mul_comm_complex _ _

private lemma hasFDerivAt_iterate_mul_period {m T : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {η : Fin T → Fin m → ℝ} (hcyc : IsCycle f T η)
    (hdiff : ∀ j : Fin T, DifferentiableAt ℝ f (η j)) (k : Fin T) (n : ℕ) :
    HasFDerivAt (f^[n * T])
      (Matrix.mulVecLin ((cycleJacobiMatrix f T
        (fun j ↦ η ⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩)) ^ n)).toContinuousLinearMap
      (η k) := by
  induction n with
  | zero =>
    simp only [zero_mul, Function.iterate_zero, pow_zero, mulVecLin_one_clm]
    exact hasFDerivAt_id (η k)
  | succ n ih =>
    have hcomp : f^[(n + 1) * T] = f^[T] ∘ f^[n * T] := funext fun x ↦ by
      rw [Function.comp_apply, ← Function.iterate_add_apply, add_mul, one_mul, add_comm]
    have hfix : f^[n * T] (η k) = η k := by
      rw [hcyc.iterate_eq (n * T) k]
      exact congrArg η (Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt]))
    have hT := hasFDerivAt_iterate_of_isCycle_at hcyc hdiff k
    rw [← hfix] at hT
    rw [hcomp, pow_succ', ← mulVecLin_mul_clm]
    exact hT.comp (η k) ih

private lemma hasFDerivAt_predictiveControlMap {m T N : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {η : Fin T → Fin m → ℝ} {ϑ : Fin N → ℝ}
    (hN : 0 < N) (hcyc : IsCycle f T η) (hdiff : ∀ j : Fin T, DifferentiableAt ℝ f (η j))
    (hsum : ∑ j : Fin N, ϑ j = 1) (k : Fin T) :
    HasFDerivAt (predictiveControlMap f T N ϑ)
      (Matrix.mulVecLin (Dynamics.jacobianMatrix f (η k) *
        Polynomial.aeval (cycleJacobiMatrix f T
          (fun j ↦ η ⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩))
          (controlMultiplierPoly ϑ))).toContinuousLinearMap
      (η k) := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let M_k := cycleJacobiMatrix f T (fun j ↦ η ⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩)
  let g : (Fin m → ℝ) → (Fin m → ℝ) :=
    fun x ↦ ϑ 0 • x + ∑ j : Fin N', ϑ j.succ • f^[(j.1 + 1) * T] x
  have hF_eq : predictiveControlMap f T (N' + 1) ϑ = f ∘ g :=
    funext fun x ↦ predictiveControlMap_succ f T N' ϑ x
  have hg_val : g (η k) = η k := by
    have hterm : ∀ j : Fin N', ϑ j.succ • f^[(j.1 + 1) * T] (η k) = ϑ j.succ • η k := fun j ↦ by
      rw [hcyc.iterate_eq ((j.1 + 1) * T) k]
      exact congrArg (fun idx ↦ ϑ j.succ • η idx) (Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt]))
    dsimp only [g]
    simp_rw [hterm, ← Finset.sum_smul]
    rw [← add_smul, ← Fin.sum_univ_succ, hsum, one_smul]
  have hsum_deriv : HasFDerivAt (fun x ↦ ∑ j : Fin N', ϑ j.succ • f^[(j.1 + 1) * T] x)
      (∑ j : Fin N', ϑ j.succ •
        (Matrix.mulVecLin (M_k ^ (j.1 + 1))).toContinuousLinearMap)
      (η k) :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin N') _ ↦
      (hasFDerivAt_iterate_mul_period hcyc hdiff k (j.1 + 1)).const_smul (ϑ j.succ)
  have hg_deriv : HasFDerivAt g
      (ϑ 0 • ContinuousLinearMap.id ℝ (Fin m → ℝ) +
        ∑ j : Fin N', ϑ j.succ •
          (Matrix.mulVecLin (M_k ^ (j.1 + 1))).toContinuousLinearMap)
      (η k) :=
    ((hasFDerivAt_id (η k)).const_smul (ϑ 0)).add hsum_deriv
  have hg_clm :
      (ϑ 0 • ContinuousLinearMap.id ℝ (Fin m → ℝ) +
        ∑ j : Fin N', ϑ j.succ •
          (Matrix.mulVecLin (M_k ^ (j.1 + 1))).toContinuousLinearMap) =
      (Matrix.mulVecLin
        (Polynomial.aeval M_k (controlMultiplierPoly ϑ))).toContinuousLinearMap := by
    ext v
    simp [aeval_controlMultiplierPoly, Fin.sum_univ_succ, Finset.sum_apply]
  rw [hg_clm] at hg_deriv
  have hf_deriv : HasFDerivAt f
      (Matrix.mulVecLin (Dynamics.jacobianMatrix f (η k))).toContinuousLinearMap
      (g (η k)) := by
    rw [hg_val, mulVecLin_jacobianMatrix_clm]
    exact (hdiff k).hasFDerivAt
  rw [hF_eq, ← mulVecLin_mul_clm]
  exact hf_deriv.comp (η k) hg_deriv

private lemma cycleJacobiMatrix_predictiveControlMap {m T N : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {η : Fin T → Fin m → ℝ} {ϑ : Fin N → ℝ}
    (hN : 0 < N) (hcyc : IsCycle f T η) (hdiff : ∀ j : Fin T, DifferentiableAt ℝ f (η j))
    (hsum : ∑ j : Fin N, ϑ j = 1) (k : Fin T) :
    cycleJacobiMatrix (predictiveControlMap f T N ϑ) T
        (fun j ↦ η ⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩) =
      (Polynomial.aeval (cycleJacobiMatrix f T
        (fun j ↦ η ⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩))
        (controlMultiplierPoly ϑ)) ^ T *
      cycleJacobiMatrix f T
        (fun j ↦ η ⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩) := by
  let F := predictiveControlMap f T N ϑ
  let Jf : Fin T → Matrix (Fin m) (Fin m) ℝ := fun q ↦ Dynamics.jacobianMatrix f (η q)
  let M : Fin T → Matrix (Fin m) (Fin m) ℝ :=
    fun q ↦ cycMatProd T (fun j ↦ Jf ⟨(q.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩)
  let R : Fin T → Matrix (Fin m) (Fin m) ℝ :=
    fun q ↦ Polynomial.aeval (M q) (controlMultiplierPoly ϑ)
  have hJM_step : ∀ q : Fin T,
      Jf q * M q = M ⟨(q.1 + 1) % T, Nat.mod_lt _ hcyc.pos⟩ * Jf q :=
    fun q ↦ mul_cycMatProd_shift T Jf q
  have hJR : ∀ q : Fin T,
      Jf q * R q = R ⟨(q.1 + 1) % T, Nat.mod_lt _ hcyc.pos⟩ * Jf q := by
    intro q
    dsimp only [R]
    simp_rw [aeval_controlMultiplierPoly, Finset.mul_sum, Finset.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (ϑ j • ·) ?_
    induction j.1 with
    | zero => simp
    | succ d ihd =>
      rw [pow_succ', pow_succ', ← mul_assoc, hJM_step q, mul_assoc, ihd, ← mul_assoc]
  have hJR_pow : ∀ (p : ℕ) (q : Fin T),
      Jf q * (R q) ^ p = (R ⟨(q.1 + 1) % T, Nat.mod_lt _ hcyc.pos⟩) ^ p * Jf q := by
    intro p
    induction p with
    | zero => intro q; simp
    | succ p ihp =>
      intro q
      rw [pow_succ', pow_succ', ← mul_assoc, hJR q, mul_assoc, ihp q, ← mul_assoc]
  let η_k : Fin T → Fin m → ℝ := fun j ↦ η ⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩
  have hJF_eq : ∀ q : Fin T, Dynamics.jacobianMatrix F (η q) = Jf q * R q := fun q ↦ by
    have hfd := hasFDerivAt_predictiveControlMap hN hcyc hdiff hsum q
    change HasFDerivAt F (Matrix.toLin' (Jf q * R q)).toContinuousLinearMap (η q) at hfd
    exact Dynamics.jacobianMatrix_eq_of_hasFDerivAt hfd
  have hpart : ∀ n : ℕ, n ≤ T →
      partialCycleJacobi F T η_k n =
        (R ⟨(k.1 + n) % T, Nat.mod_lt _ hcyc.pos⟩) ^ n * partialCycleJacobi f T η_k n := by
    intro n hn
    induction n with
    | zero => simp [partialCycleJacobi_zero]
    | succ n ih =>
      have hn_lt : n < T := hn
      rw [partialCycleJacobi_succ F T η_k hn_lt, partialCycleJacobi_succ f T η_k hn_lt,
        ih (Nat.le_of_lt hn_lt)]
      let q_n : Fin T := ⟨(k.1 + n) % T, Nat.mod_lt _ hcyc.pos⟩
      have hη_eq : η_k ⟨n, hn_lt⟩ = η q_n := rfl
      rw [hη_eq, hJF_eq q_n]
      have hnext_q : (⟨(q_n.1 + 1) % T, Nat.mod_lt _ hcyc.pos⟩ : Fin T) =
          ⟨(k.1 + (n + 1)) % T, Nat.mod_lt _ hcyc.pos⟩ :=
        Fin.ext (by simp only [q_n, Nat.mod_add_mod, add_assoc])
      calc (Jf q_n * R q_n) * ((R q_n) ^ n * partialCycleJacobi f T η_k n)
          = (Jf q_n * (R q_n) ^ (n + 1)) * partialCycleJacobi f T η_k n := by
            rw [pow_succ', ← mul_assoc, ← mul_assoc]
        _ = (R ⟨(k.1 + (n + 1)) % T, Nat.mod_lt _ hcyc.pos⟩) ^ (n + 1) *
              (Jf q_n * partialCycleJacobi f T η_k n) := by
            rw [hJR_pow (n + 1) q_n, hnext_q, mul_assoc]
  have hT_eq := hpart T le_rfl
  rw [partialCycleJacobi_self F T η_k, partialCycleJacobi_self f T η_k] at hT_eq
  have hkT : (⟨(k.1 + T) % T, Nat.mod_lt _ hcyc.pos⟩ : Fin T) = k :=
    Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
  rwa [hkT] at hT_eq

private lemma map_aeval_controlMultiplierPoly {m N : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (ϑ : Fin N → ℝ) :
    (Polynomial.aeval M (controlMultiplierPoly ϑ)).map Complex.ofRealHom =
      Polynomial.aeval (M.map Complex.ofRealHom)
        ((controlMultiplierPoly ϑ).map Complex.ofRealHom) := by
  let φ : Matrix (Fin m) (Fin m) ℝ →+* Matrix (Fin m) (Fin m) ℂ := Complex.ofRealHom.mapMatrix
  change φ (Polynomial.aeval M (controlMultiplierPoly ϑ)) = _
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  ext r i j
  simp only [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_boole, Complex.ofRealHom_eq_coe, φ,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

/-- **Predictive Control Cycle Stabilization Criterion**: if `0 < N`, `η` is a $T$-cycle of
`f : (Fin m → ℝ) → (Fin m → ℝ)`, `f` is Fréchet differentiable at every point of `η`,
`∑ j : Fin N, ϑ j = 1`, and every complex multiplier
`μ ∈ spectrum ℂ ((cycleJacobiMatrix f T η).map Complex.ofRealHom)` satisfies
`‖μ * (Polynomial.aeval μ (controlMultiplierPoly ϑ)) ^ T‖ < 1`, then `η` is a locally
asymptotically stable $T$-cycle of `predictiveControlMap f T N ϑ`. -/
theorem predictiveControl_cycle_locallyAsymptoticallyStable
    {m T N : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {η : Fin T → Fin m → ℝ} {ϑ : Fin N → ℝ}
    (hN : 0 < N) (hcyc : IsCycle f T η)
    (hdiff : ∀ k : Fin T, DifferentiableAt ℝ f (η k))
    (hsum : ∑ j : Fin N, ϑ j = 1)
    (hspec : ∀ μ ∈ spectrum ℂ ((cycleJacobiMatrix f T η).map Complex.ofRealHom),
      ‖μ * (Polynomial.aeval μ (controlMultiplierPoly ϑ)) ^ T‖ < 1) :
    IsLocallyAsymptoticallyStableCycle (predictiveControlMap f T N ϑ) T η := by
  let F := predictiveControlMap f T N ϑ
  have hcycF : IsCycle F T η := isCycle_predictiveControlMap hcyc hsum
  have hdiffF : ∀ k : Fin T, DifferentiableAt ℝ F (η k) :=
    fun k ↦ (hasFDerivAt_predictiveControlMap hN hcyc hdiff hsum k).differentiableAt
  have hcontF : ∀ k : Fin T, ContinuousAt F (η k) := fun k ↦ (hdiffF k).continuousAt
  refine isLocallyAsymptoticallyStableCycle_of_forall_continuousAt_iterate hcycF hcontF fun k ↦ ?_
  let η_k : Fin T → Fin m → ℝ := fun j ↦ η ⟨(k.1 + j.1) % T, Nat.mod_lt _ hcyc.pos⟩
  let M_k : Matrix (Fin m) (Fin m) ℝ := cycleJacobiMatrix f T η_k
  let J_F : Matrix (Fin m) (Fin m) ℝ := cycleJacobiMatrix F T η_k
  have hfd_iter : HasFDerivAt (F^[T]) (Matrix.mulVecLin J_F).toContinuousLinearMap (η k) :=
    hasFDerivAt_iterate_of_isCycle_at hcycF hdiffF k
  refine Dynamics.isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable
    (hcycF.isPeriodicPt k) hfd_iter (fun _ ↦ rfl) ?_
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro lam hlam
  have hJF_eq : J_F = (Polynomial.aeval M_k (controlMultiplierPoly ϑ)) ^ T * M_k :=
    cycleJacobiMatrix_predictiveControlMap hN hcyc hdiff hsum k
  have hcomm : (Polynomial.aeval M_k (controlMultiplierPoly ϑ)) ^ T * M_k =
      M_k * (Polynomial.aeval M_k (controlMultiplierPoly ϑ)) ^ T := by
    have hmul :=
      congrArg (Polynomial.aeval M_k) (mul_comm (controlMultiplierPoly ϑ ^ T) Polynomial.X)
    simpa only [map_mul, map_pow, Polynomial.aeval_X] using hmul
  change lam ∈ spectrum ℂ (J_F.map Complex.ofRealHom) at hlam
  rw [hJF_eq, hcomm] at hlam
  let M_kℂ : Matrix (Fin m) (Fin m) ℂ := M_k.map Complex.ofRealHom
  let pℂ : Polynomial ℂ := (controlMultiplierPoly ϑ).map Complex.ofRealHom
  have hlam' : lam ∈ spectrum ℂ (M_kℂ * (Polynomial.aeval M_kℂ pℂ) ^ T) := by
    rwa [Matrix.map_mul, Matrix.map_pow, map_aeval_controlMultiplierPoly M_k ϑ] at hlam
  have hpℂ_ne : pℂ ≠ 0 := by
    intro h0
    have hev : Polynomial.aeval (1 : ℂ) pℂ = 1 := by
      dsimp only [pℂ]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.aeval (1 : ℂ) (controlMultiplierPoly ϑ) = 1
      simp [← Complex.ofReal_sum, hsum]
    rw [h0, map_zero] at hev
    exact one_ne_zero hev.symm
  let q : Polynomial ℂ := Polynomial.X * pℂ ^ T
  have hq_deg : 0 < q.degree := by
    have hd : (0 : WithBot ℕ) ≤ (pℂ ^ T).degree :=
      Polynomial.zero_le_degree_iff.mpr (pow_ne_zero T hpℂ_ne)
    rw [Polynomial.degree_mul, Polynomial.degree_X]
    exact lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < 1)
      ((add_zero (1 : WithBot ℕ)).symm ▸ add_le_add_right hd 1)
  have hmap_spec := spectrum.map_polynomial_aeval_of_degree_pos M_kℂ q hq_deg
  have hqM : Polynomial.aeval M_kℂ q = M_kℂ * (Polynomial.aeval M_kℂ pℂ) ^ T := by simp [q]
  rw [← hqM, hmap_spec] at hlam'
  obtain ⟨μ, hμ_k, hlam_eq⟩ := hlam'
  have hspec_eq : spectrum ℂ M_kℂ = spectrum ℂ ((cycleJacobiMatrix f T η).map Complex.ofRealHom) :=
    spectrum_cycMatProd_shift T (fun j ↦ Dynamics.jacobianMatrix f (η j)) k
  have hμ : μ ∈ spectrum ℂ ((cycleJacobiMatrix f T η).map Complex.ofRealHom) := hspec_eq ▸ hμ_k
  have hlam_val : lam = μ * (Polynomial.aeval μ (controlMultiplierPoly ϑ)) ^ T := by
    rw [← hlam_eq]
    dsimp only [q, pℂ]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_map,
      Polynomial.aeval_def]
    rfl
  rw [hlam_val]
  exact hspec μ hμ

/-- Continuous-differentiability (`ContDiff ℝ 1`) version of
`predictiveControl_cycle_locallyAsymptoticallyStable`. -/
theorem predictiveControl_cycle_locallyAsymptoticallyStable_of_contDiff
    {m T N : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {η : Fin T → Fin m → ℝ} {ϑ : Fin N → ℝ}
    (hN : 0 < N) (hcyc : IsCycle f T η) (hf : ContDiff ℝ 1 f)
    (hsum : ∑ j : Fin N, ϑ j = 1)
    (hspec : ∀ μ ∈ spectrum ℂ ((cycleJacobiMatrix f T η).map Complex.ofRealHom),
      ‖μ * (Polynomial.aeval μ (controlMultiplierPoly ϑ)) ^ T‖ < 1) :
    IsLocallyAsymptoticallyStableCycle (predictiveControlMap f T N ϑ) T η :=
  predictiveControl_cycle_locallyAsymptoticallyStable hN hcyc
    (fun k ↦ (hf.differentiable (by simp)) (η k)) hsum hspec

end PropositionOne

end Papers.arxiv_2111_08904
