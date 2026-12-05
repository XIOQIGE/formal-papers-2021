module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2104_11987.Foundations

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.Differentiability

/-!
# Non-Smooth Relaxed Inertial Proximal Algorithm via Moreau Regularization (`IPATRE-NS`)

This module develops the Hilbert-space Moreau-envelope proximal calculus and the relaxed inertial
proximal algorithm with vanishing Tikhonov regularization `(IPATRE-NS)` for proper convex lower
semicontinuous extended-real objectives `φ : H → EReal`, following Hedy Attouch and Szilárd Csaba
László, *Convex optimization via inertial algorithms with vanishing Tikhonov regularization: fast
convergence to the minimum norm solution* (`arXiv:2104.11987v1`, CC0 1.0), on an arbitrary complete
real inner product space `H` without finite-dimensionality assumptions.

## Main declarations

* Hilbert proximal operator and Moreau envelope: `Papers.«arxiv-2104.11987».hilbertProx`,
  `Papers.«arxiv-2104.11987».hilbertProx_def`, `Papers.«arxiv-2104.11987».moreauEnv`,
  `Papers.«arxiv-2104.11987».moreauEnv_def`,
  `Papers.«arxiv-2104.11987».existsUnique_mem_moreauYosidaResolvent`,
  `Papers.«arxiv-2104.11987».hilbertProx_mem_moreauYosidaResolvent`,
  `Papers.«arxiv-2104.11987».eq_hilbertProx_iff_mem_moreauYosidaResolvent`,
  `Papers.«arxiv-2104.11987».mem_moreauYosidaResolvent_iff_mem_subdifferential`,
  `Papers.«arxiv-2104.11987».hilbertProx_mem_subdifferential`,
  `Papers.«arxiv-2104.11987».eq_hilbertProx_iff_mem_subdifferential`,
  `Papers.«arxiv-2104.11987».hilbertProx_apply_ne_top`,
  `Papers.«arxiv-2104.11987».coe_moreauEnv_eq_moreauYosida`.
* Proximal calculus of the Moreau envelope:
  `Papers.«arxiv-2104.11987».moreauYosida_eq_hilbertProx_add`,
  `Papers.«arxiv-2104.11987».moreauEnv_eq_prox_add`,
  `Papers.«arxiv-2104.11987».moreauEnv_le_toReal_add`,
  `Papers.«arxiv-2104.11987».moreauEnv_le_toReal`,
  `Papers.«arxiv-2104.11987».norm_hilbertProx_sub_sq_le_inner`,
  `Papers.«arxiv-2104.11987».lipschitzWith_one_hilbertProx`,
  `Papers.«arxiv-2104.11987».norm_sub_hilbertProx_sub_sq_le_inner`,
  `Papers.«arxiv-2104.11987».lipschitzWith_grad_moreauEnv`,
  `Papers.«arxiv-2104.11987».hasGradientAt_moreauEnv`,
  `Papers.«arxiv-2104.11987».gradient_moreauEnv`,
  `Papers.«arxiv-2104.11987».continuous_moreauEnv`,
  `Papers.«arxiv-2104.11987».convexOn_moreauEnv`,
  `Papers.«arxiv-2104.11987».subdifferential_moreauEnv_eq_singleton`,
  `Papers.«arxiv-2104.11987».hilbertProx_eq_self_iff_isMinOn`,
  `Papers.«arxiv-2104.11987».moreauEnv_eq_toReal_of_isMinOn`,
  `Papers.«arxiv-2104.11987».isMinOn_moreauEnv_iff`,
  `Papers.«arxiv-2104.11987».argminSet_moreauEnv`,
  `Papers.«arxiv-2104.11987».iInf_moreauEnv_eq`,
  `Papers.«arxiv-2104.11987».existsUnique_isMinOn_and_norm_le`,
  `Papers.«arxiv-2104.11987».hilbertProx_smul_add_smul_hilbertProx`,
  `Papers.«arxiv-2104.11987».hilbertProx_moreauEnv`.
* `(IPATRE-NS)` recurrence, `(IPATRE)` equivalence, and reduction transfers:
  `Papers.«arxiv-2104.11987».IsIpatreNsSeq`,
  `Papers.«arxiv-2104.11987».isIpatreNsSeq_def`,
  `Papers.«arxiv-2104.11987».isIpatreNsSeq_iff`,
  `Papers.«arxiv-2104.11987».existsUnique_isIpatreNsSeq`,
  `Papers.«arxiv-2104.11987».isIpatreNsSeq_iff_hilbertProx_moreauEnv`,
  `Papers.«arxiv-2104.11987».isIpatreNsSeq_iff_ipatre_moreauEnv`,
  `Papers.«arxiv-2104.11987».prox_excess_nonneg`,
  `Papers.«arxiv-2104.11987».moreauEnv_sub_eq_prox_excess_add`,
  `Papers.«arxiv-2104.11987».prox_excess_le_moreauEnv_sub`,
  `Papers.«arxiv-2104.11987».norm_sub_hilbertProx_sq_le_moreauEnv_sub`,
  `Papers.«arxiv-2104.11987».norm_sub_hilbertProx_eq_mul_norm_grad`,
  `Papers.«arxiv-2104.11987».isLittleO_prox_excess_of_moreauEnv`,
  `Papers.«arxiv-2104.11987».isLittleO_norm_sub_hilbertProx_of_grad`,
  `Papers.«arxiv-2104.11987».summable_prox_excess_of_moreauEnv`,
  `Papers.«arxiv-2104.11987».summable_norm_sub_hilbertProx_sq_of_grad`,
  `Papers.«arxiv-2104.11987».hilbertProx_norm`,
  `Papers.«arxiv-2104.11987».moreauEnv_norm`.

## Source correspondence

* `main.tex` (`arXiv:2104.11987v1`, `\label{non-smooth-prox}`):
  Moreau envelope smoothness, convexity, infimum/minimizer preservation, proximal calculus
  identities (1)–(3), `(IPATRE-NS)` algorithm, equivalence with `(IPATRE)` on `f_λ`, and value/rate
  reduction to `f(prox_{λ f}(x_k))`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11987

open Asymptotics Filter Metric Set Topology
open scoped InnerProductSpace NNReal

/-! ### Section 1: Canonical Hilbert proximal operator and Moreau envelope -/

section ProximalDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- The proximal operator `prox_{lam φ}(x)` of an extended-real function `φ : H → EReal` with
parameter `lam : ℝ` at `x : H`, defined via `TauCeti.proximalMap φ lam.toNNReal x`. -/
noncomputable abbrev hilbertProx (φ : H → EReal) (lam : ℝ) (x : H) : H :=
  TauCeti.proximalMap φ lam.toNNReal x

/-- Definitional characterization of `hilbertProx`. -/
theorem hilbertProx_def (φ : H → EReal) (lam : ℝ) (x : H) :
    hilbertProx φ lam x = TauCeti.proximalMap φ lam.toNNReal x :=
  rfl

/-- The real-valued Moreau envelope `φ_lam(x)` of `φ : H → EReal` with parameter `lam : ℝ` at `x`,
defined via `TauCeti.moreauEnvelope φ lam.toNNReal x`. -/
noncomputable abbrev moreauEnv (φ : H → EReal) (lam : ℝ) (x : H) : ℝ :=
  TauCeti.moreauEnvelope φ lam.toNNReal x

/-- Definitional characterization of `moreauEnv`. -/
theorem moreauEnv_def (φ : H → EReal) (lam : ℝ) (x : H) :
    moreauEnv φ lam x = TauCeti.moreauEnvelope φ lam.toNNReal x :=
  rfl

end ProximalDefs

section ResolventSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-order optimality (Fermat's rule) for the Moreau–Yosida resolvent of a proper convex
extended-real function on a real inner product space: for `0 < lam`, `p` minimizes
`z ↦ φ z + ‖x - z‖² / (2 lam)` if and only if `(1 / lam) • (x - p)` belongs to `∂φ(p)`. -/
theorem mem_moreauYosidaResolvent_iff_mem_subdifferential {φ : H → EReal} {lam : ℝ} {x p : H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlam : 0 < lam) :
    p ∈ TauCeti.moreauYosidaResolvent φ lam.toNNReal x ↔
      (1 / lam) • (x - p) ∈ TauCeti.subdifferential (innerₗ H) φ p := by
  simpa only [Real.coe_toNNReal lam hlam.le, inv_eq_one_div] using
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv (Real.toNNReal_pos.mpr hlam) (x := x) (p := p)

end ResolventSubdifferential

section ConvexCombDiffs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

private lemma convex_comb_diffs {lam θ : ℝ} (hsum : lam + θ ≠ 0) (x p : H) :
    ((lam / (lam + θ)) • x + (θ / (lam + θ)) • p) - p = (lam / (lam + θ)) • (x - p) ∧
      x - ((lam / (lam + θ)) • x + (θ / (lam + θ)) • p) = (θ / (lam + θ)) • (x - p) := by
  have h1 : lam / (lam + θ) + θ / (lam + θ) = 1 := by field_simp
  have ha : θ / (lam + θ) - 1 = -(lam / (lam + θ)) := by linear_combination h1
  have hb : 1 - lam / (lam + θ) = θ / (lam + θ) := by linear_combination -h1
  refine ⟨?_, ?_⟩
  · calc ((lam / (lam + θ)) • x + (θ / (lam + θ)) • p) - p
      _ = (lam / (lam + θ)) • x + (θ / (lam + θ) - 1) • p := by module
      _ = (lam / (lam + θ)) • (x - p) := by rw [ha]; module
  · calc x - ((lam / (lam + θ)) • x + (θ / (lam + θ)) • p)
      _ = (1 - lam / (lam + θ)) • x - (θ / (lam + θ)) • p := by module
      _ = (θ / (lam + θ)) • (x - p) := by rw [hb, smul_sub]

end ConvexCombDiffs

/-! ### Section 2: `(IPATRE-NS)` recurrence and global iterates -/

section IpatreNsDef

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- A sequence `x : ℕ → H` generated by the relaxed inertial proximal algorithm `(IPATRE-NS)`
for an extended-real function `φ : H → EReal` with Moreau parameter `lam : ℝ` and
inertial/Tikhonov parameters `α, c : ℝ`. -/
def IsIpatreNsSeq (φ : H → EReal) (lam α c : ℝ) (x : ℕ → H) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let yk := x k + (1 - α / (k : ℝ)) • (x k - x (k - 1))
    let zk := yk - (c / (k : ℝ) ^ 2) • x k
    x (k + 1) = (lam / (1 + lam)) • zk + (1 / (1 + lam)) • hilbertProx φ (lam + 1) zk

/-- Definitional characterization of `IsIpatreNsSeq`. -/
theorem isIpatreNsSeq_def (φ : H → EReal) (lam α c : ℝ) (x : ℕ → H) :
    IsIpatreNsSeq φ lam α c x ↔
      ∀ k : ℕ, 1 ≤ k →
        let yk := x k + (1 - α / (k : ℝ)) • (x k - x (k - 1))
        let zk := yk - (c / (k : ℝ) ^ 2) • x k
        x (k + 1) = (lam / (1 + lam)) • zk + (1 / (1 + lam)) • hilbertProx φ (lam + 1) zk :=
  Iff.rfl

/-- Unfolded characterization of `IsIpatreNsSeq`. -/
@[grind =]
theorem isIpatreNsSeq_iff {φ : H → EReal} {lam α c : ℝ} {x : ℕ → H} :
    IsIpatreNsSeq φ lam α c x ↔
      ∀ k : ℕ, 1 ≤ k →
        let yk := x k + (1 - α / (k : ℝ)) • (x k - x (k - 1))
        let zk := yk - (c / (k : ℝ) ^ 2) • x k
        x (k + 1) = (lam / (1 + lam)) • zk + (1 / (1 + lam)) • hilbertProx φ (lam + 1) zk :=
  Iff.rfl

/-- From any initial pair `(x₀, x₁)`, `(IPATRE-NS)` generates a unique sequence `x : ℕ → H`. -/
theorem existsUnique_isIpatreNsSeq (φ : H → EReal) (lam α c : ℝ) (x₀ x₁ : H) :
    ∃! x : ℕ → H, x 0 = x₀ ∧ x 1 = x₁ ∧ IsIpatreNsSeq φ lam α c x := by
  let step : ℕ → H × H → H × H := fun n pq ↦
    let k := n + 1
    let yk := pq.2 + (1 - α / (k : ℝ)) • (pq.2 - pq.1)
    let zk := yk - (c / (k : ℝ) ^ 2) • pq.2
    (pq.2, (lam / (1 + lam)) • zk + (1 / (1 + lam)) • hilbertProx φ (lam + 1) zk)
  let pairSeq : ℕ → H × H := Nat.rec (x₀, x₁) step
  let x : ℕ → H := fun n ↦ (pairSeq n).1
  have hx_rec : IsIpatreNsSeq φ lam α c x := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    have hxk : x (n + 1) = (pairSeq n).2 := rfl
    have hxk1 : x (n + 2) = (pairSeq (n + 1)).2 := rfl
    have hxprev : x (n + 1 - 1) = (pairSeq n).1 := rfl
    rw [hxk1, hxk, hxprev]
  refine ⟨x, ⟨rfl, rfl, hx_rec⟩, fun y ⟨hy0, hy1, hy_rec⟩ ↦ funext fun n ↦ ?_⟩
  suffices ∀ m : ℕ, y m = x m ∧ y (m + 1) = x (m + 1) from (this n).1
  intro m
  induction m with
  | zero => exact ⟨hy0, hy1⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hy_step := hy_rec (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have hx_step := hx_rec (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    dsimp only at hy_step hx_step
    rw [Nat.add_sub_cancel, ih.1, ih.2] at hy_step
    rw [Nat.add_sub_cancel] at hx_step
    exact hy_step.trans hx_step.symm

end IpatreNsDef

/-! ### Section 3: Proximal calculus, `(IPATRE)` equivalence, and excess reductions -/

section HilbertProximalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every proper convex lower semicontinuous function `φ : H → EReal` on a complete real Hilbert
space admits a unique proximal point in `TauCeti.moreauYosidaResolvent φ lam.toNNReal x` for
every `0 < lam` and `x : H`. -/
theorem existsUnique_mem_moreauYosidaResolvent {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x : H) :
    ∃! p : H, p ∈ TauCeti.moreauYosidaResolvent φ lam.toNNReal x :=
  TauCeti.existsUnique_mem_moreauYosidaResolvent
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam) x

/-- For `0 < lam` and proper convex lower semicontinuous `φ : H → EReal`, `hilbertProx φ lam x`
belongs to `TauCeti.moreauYosidaResolvent φ lam.toNNReal x`. -/
theorem hilbertProx_mem_moreauYosidaResolvent {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x : H) :
    hilbertProx φ lam x ∈ TauCeti.moreauYosidaResolvent φ lam.toNNReal x :=
  TauCeti.proximalMap_mem_moreauYosidaResolvent
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam) x

/-- Characterization of `hilbertProx φ lam x` as the unique element of
`TauCeti.moreauYosidaResolvent φ lam.toNNReal x`. -/
theorem eq_hilbertProx_iff_mem_moreauYosidaResolvent {φ : H → EReal} {lam : ℝ} {x p : H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    p = hilbertProx φ lam x ↔ p ∈ TauCeti.moreauYosidaResolvent φ lam.toNNReal x :=
  TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam)

/-- Subdifferential inclusion `(1 / lam) • (x - hilbertProx φ lam x) ∈ ∂φ(hilbertProx φ lam x)`
for proper convex lower semicontinuous `φ` and `0 < lam`. -/
theorem hilbertProx_mem_subdifferential {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x : H) :
    (1 / lam) • (x - hilbertProx φ lam x) ∈
      TauCeti.subdifferential (innerₗ H) φ (hilbertProx φ lam x) := by
  simpa only [Real.coe_toNNReal lam hlam.le, inv_eq_one_div] using
    TauCeti.smul_sub_proximalMap_mem_subdifferential
      (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam) x

/-- Subdifferential characterization of the Hilbert proximal operator: `p = hilbertProx φ lam x`
if and only if `(1 / lam) • (x - p) ∈ ∂φ(p)`. -/
theorem eq_hilbertProx_iff_mem_subdifferential {φ : H → EReal} {lam : ℝ} {x p : H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    p = hilbertProx φ lam x ↔
      (1 / lam) • (x - p) ∈ TauCeti.subdifferential (innerₗ H) φ p :=
  (eq_hilbertProx_iff_mem_moreauYosidaResolvent hbot hdom hconv hlsc hlam).trans
    (mem_moreauYosidaResolvent_iff_mem_subdifferential hbot hdom hconv hlam)

/-- At `hilbertProx φ lam x`, a proper convex lower semicontinuous `φ` is finite (`≠ ⊤`). -/
theorem hilbertProx_apply_ne_top {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x : H) :
    φ (hilbertProx φ lam x) ≠ ⊤ :=
  TauCeti.apply_proximalMap_ne_top
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam) x

/-- For a proper convex lower semicontinuous function `φ : H → EReal` and `0 < lam`, the
Moreau–Yosida approximation `TauCeti.moreauYosida φ lam.toNNReal x` is finite and equals the
coercion of `moreauEnv φ lam x`. -/
theorem coe_moreauEnv_eq_moreauYosida {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x : H) :
    ((moreauEnv φ lam x : ℝ) : EReal) = TauCeti.moreauYosida φ lam.toNNReal x :=
  TauCeti.coe_moreauEnvelope_eq_moreauYosida
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam) x

/-- Proximal calculus identity (1): for proper convex lower semicontinuous `φ` and `0 < lam`,
`moreauEnv φ lam x = (φ (hilbertProx φ lam x)).toReal + (1 / (2 * lam)) * ‖x - p‖²` where
`p = hilbertProx φ lam x`. -/
theorem moreauEnv_eq_prox_add {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x : H) :
    moreauEnv φ lam x =
      (φ (hilbertProx φ lam x)).toReal +
        (1 / (2 * lam)) * ‖x - hilbertProx φ lam x‖ ^ 2 := by
  have h := TauCeti.moreauEnvelope_eq_toReal_add_div
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam) x
  rwa [Real.coe_toNNReal lam hlam.le, ← one_div_mul_eq_div] at h

/-- Extended-real proximal attainment formula: `TauCeti.moreauYosida φ lam.toNNReal x` equals
`φ (hilbertProx φ lam x) + (1 / (2 * lam)) * ‖x - hilbertProx φ lam x‖ ^ 2`. -/
theorem moreauYosida_eq_hilbertProx_add {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x : H) :
    TauCeti.moreauYosida φ lam.toNNReal x =
      φ (hilbertProx φ lam x) +
        (((1 / (2 * lam)) * ‖x - hilbertProx φ lam x‖ ^ 2 : ℝ) : EReal) := by
  rw [← coe_moreauEnv_eq_moreauYosida hbot hdom hconv hlsc hlam x,
    moreauEnv_eq_prox_add hbot hdom hconv hlsc hlam x, EReal.coe_add,
    EReal.coe_toReal (hilbertProx_apply_ne_top hbot hdom hconv hlsc hlam x) (hbot _)]

/-- Upper bound for `moreauEnv φ lam x` against any competitor `z` in the effective domain of
`φ`. -/
theorem moreauEnv_le_toReal_add {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x : H) {z : H} (hz : φ z ≠ ⊤) :
    moreauEnv φ lam x ≤ (φ z).toReal + (1 / (2 * lam)) * ‖x - z‖ ^ 2 := by
  have h := TauCeti.moreauEnvelope_le_toReal_add_div
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam) x hz
  rwa [Real.coe_toNNReal lam hlam.le, ← one_div_mul_eq_div] at h

/-- At every point `x` where `φ x ≠ ⊤`, the Moreau envelope lies below `(φ x).toReal`. -/
theorem moreauEnv_le_toReal {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) {x : H} (hx : φ x ≠ ⊤) :
    moreauEnv φ lam x ≤ (φ x).toReal := by
  simpa using moreauEnv_le_toReal_add hbot hdom hconv hlsc hlam x hx

/-- Firm nonexpansiveness of the Hilbert proximal operator `hilbertProx φ lam`. -/
theorem norm_hilbertProx_sub_sq_le_inner {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x y : H) :
    ‖hilbertProx φ lam x - hilbertProx φ lam y‖ ^ 2 ≤
      ⟪x - y, hilbertProx φ lam x - hilbertProx φ lam y⟫_ℝ := by
  rw [real_inner_comm]
  exact TauCeti.norm_proximalMap_sub_sq_le_inner
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam) x y

/-- The Hilbert proximal operator `hilbertProx φ lam` is nonexpansive (`1`-Lipschitz). -/
theorem lipschitzWith_one_hilbertProx {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    LipschitzWith 1 (hilbertProx φ lam) :=
  TauCeti.lipschitzWith_proximalMap
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam)

/-- Firm nonexpansiveness of the proximal residual `x ↦ x - hilbertProx φ lam x`. -/
theorem norm_sub_hilbertProx_sub_sq_le_inner {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x y : H) :
    ‖(x - hilbertProx φ lam x) - (y - hilbertProx φ lam y)‖ ^ 2 ≤
      ⟪x - y, (x - hilbertProx φ lam x) - (y - hilbertProx φ lam y)⟫_ℝ := by
  rw [real_inner_comm]
  exact TauCeti.norm_sub_proximalMap_sub_sq_le_inner
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam) x y

/-- The Yosida approximation `x ↦ (1 / lam) • (x - hilbertProx φ lam x)` is `(1 / lam)`-Lipschitz
continuous on `H`. -/
theorem lipschitzWith_grad_moreauEnv {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    LipschitzWith (1 / lam).toNNReal (fun x ↦ (1 / lam) • (x - hilbertProx φ lam x)) := by
  have h := TauCeti.lipschitzWith_smul_sub_proximalMap
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam)
  have hlip : (lam.toNNReal)⁻¹ = (1 / lam).toNNReal := by rw [← Real.toNNReal_inv, inv_eq_one_div]
  simpa only [hlip, Real.coe_toNNReal lam hlam.le, inv_eq_one_div] using h

/-- Proximal calculus identity (2): for proper convex lower semicontinuous `φ` and `0 < lam`, the
Moreau envelope `moreauEnv φ lam` is Fréchet differentiable everywhere with gradient
`∇(moreauEnv φ lam)(x) = (1 / lam) • (x - hilbertProx φ lam x)`. -/
theorem hasGradientAt_moreauEnv {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x : H) :
    HasGradientAt (moreauEnv φ lam) ((1 / lam) • (x - hilbertProx φ lam x)) x := by
  have h := TauCeti.hasGradientAt_moreauEnvelope
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam) x
  rwa [Real.coe_toNNReal lam hlam.le, inv_eq_one_div] at h

/-- Explicit formula for `gradient (moreauEnv φ lam) x` on a complete real Hilbert space. -/
theorem gradient_moreauEnv {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x : H) :
    gradient (moreauEnv φ lam) x = (1 / lam) • (x - hilbertProx φ lam x) :=
  (hasGradientAt_moreauEnv hbot hdom hconv hlsc hlam x).gradient

/-- Continuity of the Moreau envelope `moreauEnv φ lam` on `H`. -/
theorem continuous_moreauEnv {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) : Continuous (moreauEnv φ lam) :=
  (TauCeti.differentiable_moreauEnvelope
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam)).continuous

/-- Convexity of the Moreau envelope `moreauEnv φ lam` on `H`. -/
theorem convexOn_moreauEnv {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) : ConvexOn ℝ univ (moreauEnv φ lam) :=
  TauCeti.convexOn_moreauEnvelope
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam)

private lemma convex_epigraph_moreauEnv {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    Convex ℝ {q : H × ℝ | ((moreauEnv φ lam q.1 : ℝ) : EReal) ≤ q.2} := by
  have hfm := convexOn_moreauEnv hbot hdom hconv hlsc hlam
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at hp hq ⊢
  have hc := hfm.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hc
  exact hc.trans (by nlinarith)

private lemma lowerSemicontinuous_coe_moreauEnv {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    LowerSemicontinuous (fun z ↦ ((moreauEnv φ lam z : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_moreauEnv hbot hdom hconv hlsc hlam))
    |>.lowerSemicontinuous

/-- The subdifferential of `z ↦ (moreauEnv φ lam z : EReal)` at `x` is the singleton
`{(1 / lam) • (x - hilbertProx φ lam x)}`. -/
theorem subdifferential_moreauEnv_eq_singleton {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ ((moreauEnv φ lam z : ℝ) : EReal)) x =
      {(1 / lam) • (x - hilbertProx φ lam x)} := by
  ext v
  simp only [mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have hgrad_x := hasGradientAt_moreauEnv hbot hdom hconv hlsc hlam x
    have hv_grad : HasGradientAt (moreauEnv φ lam) v x := by
      simpa only [EReal.toReal_coe] using TauCeti.hasGradientAt_toReal_of_mem_subdifferential hv
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hgrad_x.differentiableAt)
    exact hv_grad.gradient.symm.trans hgrad_x.gradient
  · rintro rfl
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H)]
    intro z
    have hsand := TauCeti.moreauEnvelope_sub_sandwich (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩)
      hconv hlsc (Real.toNNReal_pos.mpr hlam) x (z - x)
    rw [add_sub_cancel, Real.coe_toNNReal lam hlam.le, inv_eq_one_div] at hsand
    rw [innerₗ_apply_apply, real_inner_comm]
    linarith [hsand.1, hsand.2.1]

/-- Fixed points of `hilbertProx φ lam` are precisely the global minimizers of `φ`. -/
theorem hilbertProx_eq_self_iff_isMinOn {φ : H → EReal} {lam : ℝ} {x : H} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    hilbertProx φ lam x = x ↔ IsMinOn φ univ x :=
  TauCeti.proximalMap_eq_self_iff_isMinOn
    (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc (Real.toNNReal_pos.mpr hlam) x

/-- At any global minimizer `xStar` of `φ`, `moreauEnv φ lam xStar = (φ xStar).toReal`. -/
theorem moreauEnv_eq_toReal_of_isMinOn {φ : H → EReal} {lam : ℝ} {xStar : H} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (hmin : IsMinOn φ univ xStar) :
    moreauEnv φ lam xStar = (φ xStar).toReal := by
  rw [moreauEnv_eq_prox_add hbot hdom hconv hlsc hlam xStar,
    (hilbertProx_eq_self_iff_isMinOn hbot hdom hconv hlsc hlam).mpr hmin, sub_self, norm_zero]
  ring

/-- Preservation of global minimizers under Moreau regularization: `x` minimizes `moreauEnv φ lam`
if and only if `x` minimizes `φ`. -/
theorem isMinOn_moreauEnv_iff {φ : H → EReal} {lam : ℝ} {x : H} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    IsMinOn (moreauEnv φ lam) univ x ↔ IsMinOn φ univ x := by
  constructor
  · intro hmin
    rw [isMinOn_univ_iff] at hmin
    set p := hilbertProx φ lam x
    have hle_p := moreauEnv_le_toReal hbot hdom hconv hlsc hlam
      (hilbertProx_apply_ne_top hbot hdom hconv hlsc hlam x)
    have hx_eq := moreauEnv_eq_prox_add hbot hdom hconv hlsc hlam x
    have hnorm_le : ‖x - p‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
      (by linarith [hmin p]) (by positivity : (0 : ℝ) < 1 / (2 * lam))
    have hfp : hilbertProx φ lam x = x :=
      (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - p)]))).symm
    exact (hilbertProx_eq_self_iff_isMinOn hbot hdom hconv hlsc hlam).mp hfp
  · intro hmin
    rw [isMinOn_univ_iff]
    intro y
    rw [moreauEnv_eq_toReal_of_isMinOn hbot hdom hconv hlsc hlam hmin,
      moreauEnv_eq_prox_add hbot hdom hconv hlsc hlam y]
    have hval_le : (φ x).toReal ≤ (φ (hilbertProx φ lam y)).toReal := EReal.toReal_le_toReal
      (isMinOn_univ_iff.mp hmin _) (hbot x) (hilbertProx_apply_ne_top hbot hdom hconv hlsc hlam y)
    have hpen : 0 ≤ (1 / (2 * lam)) * ‖y - hilbertProx φ lam y‖ ^ 2 := by positivity
    linarith

/-- The minimizer set `argminSet (moreauEnv φ lam)` coincides with `{x : H | IsMinOn φ univ x}`. -/
theorem argminSet_moreauEnv {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    argminSet (moreauEnv φ lam) = {x : H | IsMinOn φ univ x} := by
  ext x
  rw [mem_argminSet_iff, mem_ofPred_eq]
  exact isMinOn_moreauEnv_iff hbot hdom hconv hlsc hlam

/-- Preservation of the global infimum: `⨅ x, (moreauEnv φ lam x : EReal) = ⨅ x, φ x`. -/
theorem iInf_moreauEnv_eq {φ : H → EReal} {lam : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    (⨅ x : H, ((moreauEnv φ lam x : ℝ) : EReal)) = ⨅ x : H, φ x := by
  refine le_antisymm (iInf_mono fun x ↦ ?_) (le_iInf fun x ↦ ?_)
  · rw [coe_moreauEnv_eq_moreauYosida hbot hdom hconv hlsc hlam x]
    exact TauCeti.moreauYosida_le_self φ lam.toNNReal x
  · rw [coe_moreauEnv_eq_moreauYosida hbot hdom hconv hlsc hlam x,
      moreauYosida_eq_hilbertProx_add hbot hdom hconv hlsc hlam x]
    exact (iInf_le φ (hilbertProx φ lam x)).trans
      (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity)))

/-- Every proper convex lower semicontinuous `φ : H → EReal` on a complete real Hilbert space with
nonempty global minimizer set admits a unique global minimizer of minimum norm. -/
theorem existsUnique_isMinOn_and_norm_le {φ : H → EReal} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hne : ∃ x₀ : H, IsMinOn φ univ x₀) :
    ∃! xStar : H, IsMinOn φ univ xStar ∧ ∀ y : H, IsMinOn φ univ y → ‖xStar‖ ≤ ‖y‖ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hne_env : (argminSet (moreauEnv φ 1)).Nonempty := ⟨x₀,
    (mem_argminSet_iff.trans (isMinOn_moreauEnv_iff hbot hdom hconv hlsc zero_lt_one)).mpr hx₀⟩
  have hex := existsUnique_minNormMinimizer (convexOn_moreauEnv hbot hdom hconv hlsc zero_lt_one)
    (continuous_moreauEnv hbot hdom hconv hlsc zero_lt_one) hne_env
  simpa only [mem_argminSet_iff, isMinOn_moreauEnv_iff hbot hdom hconv hlsc zero_lt_one] using hex

/-- Resolvent step identity at convex combinations: for `0 < lam` and `0 < θ`, evaluating
`hilbertProx φ lam` at `(lam / (lam + θ)) • x + (θ / (lam + θ)) • hilbertProx φ (lam + θ) x`
recovers `hilbertProx φ (lam + θ) x`. -/
theorem hilbertProx_smul_add_smul_hilbertProx {φ : H → EReal} {lam θ : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (hθ : 0 < θ) (x : H) :
    hilbertProx φ lam
        ((lam / (lam + θ)) • x + (θ / (lam + θ)) • hilbertProx φ (lam + θ) x) =
      hilbertProx φ (lam + θ) x := by
  have hsum_pos : 0 < lam + θ := add_pos hlam hθ
  set p := hilbertProx φ (lam + θ) x
  symm
  rw [eq_hilbertProx_iff_mem_subdifferential hbot hdom hconv hlsc hlam,
    (convex_comb_diffs hsum_pos.ne' x p).1, smul_smul]
  have hcoeff : (1 / lam) * (lam / (lam + θ)) = 1 / (lam + θ) := by field_simp
  rw [hcoeff]
  exact hilbertProx_mem_subdifferential hbot hdom hconv hlsc hsum_pos x

/-- Proximal calculus identity (3) (resolvent composition law for the Moreau envelope): for
`0 < lam` and `0 < θ`, `hilbertProx (fun z ↦ (moreauEnv φ lam z : EReal)) θ x` equals
`(lam / (lam + θ)) • x + (θ / (lam + θ)) • hilbertProx φ (lam + θ) x`. -/
theorem hilbertProx_moreauEnv {φ : H → EReal} {lam θ : ℝ} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (hθ : 0 < θ) (x : H) :
    hilbertProx (fun z ↦ ((moreauEnv φ lam z : ℝ) : EReal)) θ x =
      (lam / (lam + θ)) • x + (θ / (lam + θ)) • hilbertProx φ (lam + θ) x := by
  have hsum_pos : 0 < lam + θ := add_pos hlam hθ
  set p := hilbertProx φ (lam + θ) x
  set w := (lam / (lam + θ)) • x + (θ / (lam + θ)) • p
  symm
  rw [eq_hilbertProx_iff_mem_subdifferential (fun _ ↦ EReal.coe_ne_bot _)
      ⟨x, EReal.coe_ne_top _⟩ (convex_epigraph_moreauEnv hbot hdom hconv hlsc hlam)
      (lowerSemicontinuous_coe_moreauEnv hbot hdom hconv hlsc hlam) hθ,
    subdifferential_moreauEnv_eq_singleton hbot hdom hconv hlsc hlam w, mem_singleton_iff,
    hilbertProx_smul_add_smul_hilbertProx hbot hdom hconv hlsc hlam hθ x]
  have hdiffs := convex_comb_diffs hsum_pos.ne' x p
  rw [hdiffs.2, hdiffs.1, smul_smul, smul_smul]
  congr 1; field_simp

/-- `(IPATRE-NS)` for `φ` is equivalent to the proximal step
`x_{k+1} = hilbertProx (moreauEnv φ lam) 1 (y_k - (c / k²) • x_k)` of `(IPATRE)` applied to
`moreauEnv φ lam`. -/
theorem isIpatreNsSeq_iff_hilbertProx_moreauEnv {φ : H → EReal} {lam α c : ℝ} {x : ℕ → H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    IsIpatreNsSeq φ lam α c x ↔
      ∀ k : ℕ, 1 ≤ k →
        let yk := x k + (1 - α / (k : ℝ)) • (x k - x (k - 1))
        let zk := yk - (c / (k : ℝ) ^ 2) • x k
        x (k + 1) = hilbertProx (fun z ↦ ((moreauEnv φ lam z : ℝ) : EReal)) 1 zk := by
  rw [isIpatreNsSeq_iff]
  refine forall₂_congr fun k _ ↦ ?_
  dsimp only
  rw [hilbertProx_moreauEnv hbot hdom hconv hlsc hlam zero_lt_one, add_comm 1 lam]

/-- Exact bridge equivalence between `(IPATRE-NS)` for `φ` and the implicit inertial Tikhonov
recurrence `(IPATRE)` applied to `moreauEnv φ lam` with gradient
`z ↦ (1 / lam) • (z - hilbertProx φ lam z)`. -/
theorem isIpatreNsSeq_iff_ipatre_moreauEnv {φ : H → EReal} {lam α c : ℝ} {x : ℕ → H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) :
    IsIpatreNsSeq φ lam α c x ↔
      ∀ k : ℕ, 1 ≤ k →
        x (k + 1) - x k + (1 / lam) • (x (k + 1) - hilbertProx φ lam (x (k + 1))) =
          (1 - α / (k : ℝ)) • (x k - x (k - 1)) - (c / (k : ℝ) ^ 2) • x k := by
  rw [isIpatreNsSeq_iff_hilbertProx_moreauEnv hbot hdom hconv hlsc hlam]
  refine forall₂_congr fun k _ ↦ ?_
  dsimp only
  rw [eq_hilbertProx_iff_mem_subdifferential (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩
      (convex_epigraph_moreauEnv hbot hdom hconv hlsc hlam)
      (lowerSemicontinuous_coe_moreauEnv hbot hdom hconv hlsc hlam) zero_lt_one,
    subdifferential_moreauEnv_eq_singleton hbot hdom hconv hlsc hlam (x (k + 1)),
    mem_singleton_iff, div_one, one_smul]
  constructor <;> intro h
  · rw [← h]; abel
  · symm; rw [← sub_eq_zero] at h ⊢; rw [← h]; abel

/-- Nonnegativity of the proximal objective excess `(φ (hilbertProx φ lam x)).toReal - (φ xStar)`
relative to any global minimizer `xStar` of `φ`. -/
theorem prox_excess_nonneg {φ : H → EReal} {lam : ℝ} {xStar : H} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (hmin : IsMinOn φ univ xStar) (x : H) :
    0 ≤ (φ (hilbertProx φ lam x)).toReal - (φ xStar).toReal :=
  sub_nonneg.mpr (EReal.toReal_le_toReal (isMinOn_univ_iff.mp hmin _) (hbot xStar)
    (hilbertProx_apply_ne_top hbot hdom hconv hlsc hlam x))

/-- Exact Moreau excess decomposition relative to a global minimizer `xStar` of `φ`:
`moreauEnv φ lam x - moreauEnv φ lam xStar` splits into two nonnegative summands. -/
theorem moreauEnv_sub_eq_prox_excess_add {φ : H → EReal} {lam : ℝ} {xStar : H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (hmin : IsMinOn φ univ xStar) (x : H) :
    moreauEnv φ lam x - moreauEnv φ lam xStar =
      ((φ (hilbertProx φ lam x)).toReal - (φ xStar).toReal) +
        (1 / (2 * lam)) * ‖x - hilbertProx φ lam x‖ ^ 2 := by
  rw [moreauEnv_eq_prox_add hbot hdom hconv hlsc hlam x,
    moreauEnv_eq_toReal_of_isMinOn hbot hdom hconv hlsc hlam hmin]; ring

/-- The proximal objective excess `(φ (hilbertProx φ lam x)).toReal - (φ xStar).toReal` is
dominated by `moreauEnv φ lam x - moreauEnv φ lam xStar`. -/
theorem prox_excess_le_moreauEnv_sub {φ : H → EReal} {lam : ℝ} {xStar : H} (hbot : ∀ z, φ z ≠ ⊥)
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (hmin : IsMinOn φ univ xStar) (x : H) :
    (φ (hilbertProx φ lam x)).toReal - (φ xStar).toReal ≤
      moreauEnv φ lam x - moreauEnv φ lam xStar := by
  rw [moreauEnv_sub_eq_prox_excess_add hbot hdom hconv hlsc hlam hmin x]
  have hpen : 0 ≤ (1 / (2 * lam)) * ‖x - hilbertProx φ lam x‖ ^ 2 := by positivity
  linarith

/-- The squared proximal residual `‖x - hilbertProx φ lam x‖ ^ 2` is bounded by
`2 * lam * (moreauEnv φ lam x - moreauEnv φ lam xStar)`. -/
theorem norm_sub_hilbertProx_sq_le_moreauEnv_sub {φ : H → EReal} {lam : ℝ} {xStar : H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (hmin : IsMinOn φ univ xStar) (x : H) :
    ‖x - hilbertProx φ lam x‖ ^ 2 ≤
      2 * lam * (moreauEnv φ lam x - moreauEnv φ lam xStar) := by
  have hpen : (1 / (2 * lam)) * ‖x - hilbertProx φ lam x‖ ^ 2 ≤
      moreauEnv φ lam x - moreauEnv φ lam xStar := by
    linarith [prox_excess_nonneg hbot hdom hconv hlsc hlam hmin x,
      moreauEnv_sub_eq_prox_excess_add hbot hdom hconv hlsc hlam hmin x]
  have hmul := mul_le_mul_of_nonneg_left hpen (by positivity : 0 ≤ 2 * lam)
  have hid : (2 * lam) * ((1 / (2 * lam)) * ‖x - hilbertProx φ lam x‖ ^ 2) =
      ‖x - hilbertProx φ lam x‖ ^ 2 := by field_simp
  linarith

/-- Little-`o` transfer from `moreauEnv φ lam (x k) - moreauEnv φ lam xStar` to the proximal
objective excess `(φ (hilbertProx φ lam (x k))).toReal - (φ xStar).toReal`. -/
theorem isLittleO_prox_excess_of_moreauEnv {φ : H → EReal} {lam : ℝ} {xStar : H} {x : ℕ → H}
    {w : ℕ → ℝ} (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam)
    (hmin : IsMinOn φ univ xStar)
    (ho : (fun k : ℕ ↦ moreauEnv φ lam (x k) - moreauEnv φ lam xStar) =o[atTop] w) :
    (fun k : ℕ ↦ (φ (hilbertProx φ lam (x k))).toReal - (φ xStar).toReal) =o[atTop] w := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ ?_)) ho
  have h0 := prox_excess_nonneg hbot hdom hconv hlsc hlam hmin (x k)
  have hle := prox_excess_le_moreauEnv_sub hbot hdom hconv hlsc hlam hmin (x k)
  rwa [one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]

/-- Weighted summability transfer from `moreauEnv φ lam (x k) - moreauEnv φ lam xStar` to
`(φ (hilbertProx φ lam (x k))).toReal - (φ xStar).toReal`. -/
theorem summable_prox_excess_of_moreauEnv {φ : H → EReal} {lam r : ℝ} {xStar : H} {x : ℕ → H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hlam : 0 < lam) (hmin : IsMinOn φ univ xStar)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ r * (moreauEnv φ lam (x k) - moreauEnv φ lam xStar))) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ r *
      ((φ (hilbertProx φ lam (x k))).toReal - (φ xStar).toReal)) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) r)
      (prox_excess_nonneg hbot hdom hconv hlsc hlam hmin (x k)))
    (fun k ↦ mul_le_mul_of_nonneg_left
      (prox_excess_le_moreauEnv_sub hbot hdom hconv hlsc hlam hmin (x k))
      (Real.rpow_nonneg (Nat.cast_nonneg k) r)) hsum

end HilbertProximalCalculus

/-! ### Section 4: Norm-scaling transfers and non-smooth Hilbert norm benchmark -/

section NormScalingTransfers

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Exact scaling between `‖x - hilbertProx φ lam x‖` and `‖(1 / lam) • (x - hilbertProx φ lam x)‖`
for `0 < lam`. -/
theorem norm_sub_hilbertProx_eq_mul_norm_grad {φ : H → EReal} {lam : ℝ}
    (hlam : 0 < lam) (x : H) :
    ‖x - hilbertProx φ lam x‖ = lam * ‖(1 / lam) • (x - hilbertProx φ lam x)‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / lam)]; field_simp

/-- Little-`o` transfer from `‖(1 / lam) • (x k - hilbertProx φ lam (x k))‖` to
`‖x k - hilbertProx φ lam (x k)‖`. -/
theorem isLittleO_norm_sub_hilbertProx_of_grad {φ : H → EReal} {lam : ℝ} {x : ℕ → H} {w : ℕ → ℝ}
    (hlam : 0 < lam)
    (ho : (fun k : ℕ ↦ ‖(1 / lam) • (x k - hilbertProx φ lam (x k))‖) =o[atTop] w) :
    (fun k : ℕ ↦ ‖x k - hilbertProx φ lam (x k)‖) =o[atTop] w := by
  simpa only [← norm_sub_hilbertProx_eq_mul_norm_grad hlam] using ho.const_mul_left lam

/-- Weighted summability transfer from `‖(1 / lam) • (x k - hilbertProx φ lam (x k))‖ ^ 2` to
`‖x k - hilbertProx φ lam (x k)‖ ^ 2`. -/
theorem summable_norm_sub_hilbertProx_sq_of_grad {φ : H → EReal} {lam r : ℝ} {x : ℕ → H}
    (hlam : 0 < lam)
    (hsum : Summable (fun k : ℕ ↦
      (k : ℝ) ^ r * ‖(1 / lam) • (x k - hilbertProx φ lam (x k))‖ ^ 2)) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ r * ‖x k - hilbertProx φ lam (x k)‖ ^ 2) := by
  have heq : (fun k : ℕ ↦ (k : ℝ) ^ r * ‖x k - hilbertProx φ lam (x k)‖ ^ 2) =
      fun k : ℕ ↦ lam ^ 2 * ((k : ℝ) ^ r * ‖(1 / lam) • (x k - hilbertProx φ lam (x k))‖ ^ 2) := by
    ext k; rw [norm_sub_hilbertProx_eq_mul_norm_grad hlam (x k)]; ring
  rw [heq]; exact hsum.mul_left (lam ^ 2)

private lemma convex_epigraph_norm :
    Convex ℝ {q : H × ℝ | ((‖q.1‖ : ℝ) : EReal) ≤ q.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at hp hq ⊢
  calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
    _ = a * ‖p.1‖ + b * ‖q.1‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * p.2 + b * q.2 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
      (mul_le_mul_of_nonneg_left hq hb)

end NormScalingTransfers

section NormBenchmark

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Closed-form proximal operator of the non-smooth Hilbert norm `z ↦ (‖z‖ : EReal)` for `0 < lam`
(block soft-thresholding / shrinkage on an arbitrary complete real Hilbert space `H`). -/
theorem hilbertProx_norm {lam : ℝ} (hlam : 0 < lam) (x : H) :
    hilbertProx (fun z : H ↦ ((‖z‖ : ℝ) : EReal)) lam x =
      if ‖x‖ ≤ lam then 0 else (1 - lam / ‖x‖) • x := by
  have hlsc : LowerSemicontinuous (fun z : H ↦ ((‖z‖ : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
  symm
  rw [eq_hilbertProx_iff_mem_subdifferential (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩
      convex_epigraph_norm hlsc hlam, TauCeti.mem_subdifferential_coe_iff (innerₗ H)]
  split_ifs with hx
  · intro z
    rw [sub_zero, sub_zero, norm_zero, zero_add, innerₗ_apply_apply, real_inner_smul_right]
    calc (1 / lam) * ⟪z, x⟫_ℝ ≤ (1 / lam) * (‖z‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm z x) (by positivity)
      _ = (‖x‖ / lam) * ‖z‖ := by ring
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ((div_le_one hlam).mpr hx) (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := hlam.trans hx
    have hcoeff_nonneg : 0 ≤ 1 - lam / ‖x‖ := sub_nonneg.mpr ((div_le_one hx_pos).mpr hx.le)
    have hsub : x - (1 - lam / ‖x‖) • x = (lam / ‖x‖) • x := by module
    have hres : (1 / lam) • (x - (1 - lam / ‖x‖) • x) = (1 / ‖x‖) • x := by
      rw [hsub, smul_smul]; congr 1; field_simp
    rw [hres]
    intro z
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg hcoeff_nonneg]
    have hcancel : (1 - lam / ‖x‖) * ‖x‖ +
        ((1 / ‖x‖) * ⟪z, x⟫_ℝ - (1 / ‖x‖) * ((1 - lam / ‖x‖) * ‖x‖ ^ 2)) =
        (1 / ‖x‖) * ⟪z, x⟫_ℝ := by field_simp; ring
    rw [hcancel]
    exact (mul_le_mul_of_nonneg_left (real_inner_le_norm z x) (by positivity)).trans_eq
      (by field_simp)

/-- Closed-form Moreau envelope of the non-smooth Hilbert norm `z ↦ (‖z‖ : EReal)` for `0 < lam`
(the Huber functional on an arbitrary complete real Hilbert space `H`). -/
theorem moreauEnv_norm {lam : ℝ} (hlam : 0 < lam) (x : H) :
    moreauEnv (fun z : H ↦ ((‖z‖ : ℝ) : EReal)) lam x =
      if ‖x‖ ≤ lam then ‖x‖ ^ 2 / (2 * lam) else ‖x‖ - lam / 2 := by
  have hlsc : LowerSemicontinuous (fun z : H ↦ ((‖z‖ : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
  rw [moreauEnv_eq_prox_add (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩
      convex_epigraph_norm hlsc hlam x, hilbertProx_norm hlam x, EReal.toReal_coe]
  split_ifs with hx
  · rw [norm_zero, sub_zero]; ring
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := hlam.trans hx
    have hcoeff_nonneg : 0 ≤ 1 - lam / ‖x‖ := sub_nonneg.mpr ((div_le_one hx_pos).mpr hx.le)
    have hsub : x - (1 - lam / ‖x‖) • x = (lam / ‖x‖) • x := by module
    rw [hsub, norm_smul, norm_smul, Real.norm_of_nonneg hcoeff_nonneg,
      Real.norm_of_nonneg (by positivity : 0 ≤ lam / ‖x‖)]
    field_simp; ring

end NormBenchmark

end Papers.arxiv_2104_11987
