module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic Magoules, Guillaume
   Gbikpi-Benissan, "Asynchronous parareal time discretization for partial differential
   equations", arXiv:2110.10762 (v1), https://arxiv.org/abs/2110.10762. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_10762.AsyncIteration
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Parareal Synchronous and Asynchronous Computational Models

Formalization of the time-decomposed Parareal predictor-corrector scheme, its block lower-bidiagonal
preconditioned Richardson formulation, the two-argument asynchronous Parareal fixed-point mapping,
and Proposition 3 (nested invariant sets and finite-time termination) from Section 3 of Magoulès and
Gbikpi-Benissan (`arXiv:2110.10762v1`).

## Main declarations

- `Papers.arxiv_2110_10762.pararealRef`, `Papers.arxiv_2110_10762.SatisfiesInterfaceCond`:
  exact sequential fine trajectory $\lambda^*_i = F^{[i]}(u^{(0)})$ and interface continuity
  conditions across $[T_0, T_1], \ldots, [T_{p-1}, T_p]$.
- `Papers.arxiv_2110_10762.pararealInit`, `Papers.arxiv_2110_10762.syncParareal`:
  classical synchronous Parareal initialization and predictor-corrector iteration
  $\lambda^{k+1}_i = G(\lambda^{k+1}_{i-1}) + F(\lambda^k_{i-1}) - G(\lambda^k_{i-1})$.
- `Papers.arxiv_2110_10762.pararealSystemOp`, `Papers.arxiv_2110_10762.pararealPrecondOp`,
  `Papers.arxiv_2110_10762.pararealPrecondInv`,
  `Papers.arxiv_2110_10762.syncParareal_eq_richardson`: block lower-bidiagonal operator $A$,
  coarse preconditioner $M$, explicit inverse $M^{-1}$, and equivalence with preconditioned
  Richardson relaxation $\lambda^{k+1} = (I - M^{-1} A)\lambda^k + M^{-1} b$.
- `Papers.arxiv_2110_10762.asyncPararealMap`, `Papers.arxiv_2110_10762.asyncParareal`,
  `Papers.arxiv_2110_10762.asyncPararealMap_fixedPoint_iff`: two-argument asynchronous Parareal
  mapping $\widetilde{f}(\lambda^{(1)}, \lambda^{(2)})$, asynchronous Parareal iteration, and
  fixed-point equivalence $\lambda = \widetilde{f}(\lambda, \lambda) \iff \lambda = \lambda^*$.
- `Papers.arxiv_2110_10762.pararealNestedSet`,
  `Papers.arxiv_2110_10762.asyncParareal_nested_sets`,
  `Papers.arxiv_2110_10762.asyncParareal_finite_termination`,
  `Papers.arxiv_2110_10762.syncParareal_finite_termination`: Proposition 3 nested product sets
  $S^{(l)} = \prod_{i=0}^p S^{(l)}_i$ collapsing to $\{\lambda^*\}$ at $l = p$, implying
  finite-time termination without linearity or contraction hypotheses.

## Source correspondence

- `paper.tex`:
  - `\label{eq:itf_cond}`: `pararealRef`, `SatisfiesInterfaceCond`,
    `satisfiesInterfaceCond_iff_eq_pararealRef`.
  - `\label{eq:pr}`: `pararealInit`, `syncParareal`.
  - `\label{eq:si}` (linear Parareal formulation): `pararealSystemOp`, `pararealPrecondOp`,
    `pararealPrecondInv`, `syncParareal_eq_richardson`.
  - `\label{eq:apr}`, `\label{eq:apr_f}`: `asyncPararealMap`, `asyncParareal`,
    `asyncPararealMap_fixedPoint_iff`.
  - `\label{prop:pras_nset}`: `pararealNestedSet`, `asyncParareal_nested_sets`,
    `asyncParareal_finite_termination`, `syncParareal_finite_termination`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_10762

section ReferenceAndSync

/-- Exact sequential fine-propagator trajectory $\lambda^*_j = F^{[j]}(u^{(0)})$ for
$j \in \{0, \ldots, p\}$. -/
def pararealRef {X : Type*} (p : ℕ) (F : X → X) (u₀ : X) : Fin (p + 1) → X :=
  fun j => F^[j.val] u₀

@[simp, grind =]
lemma pararealRef_zero {X : Type*} (p : ℕ) (F : X → X) (u₀ : X) :
    pararealRef p F u₀ 0 = u₀ := rfl

@[simp, grind =]
lemma pararealRef_succ {X : Type*} (p : ℕ) (F : X → X) (u₀ : X) (i : Fin p) :
    pararealRef p F u₀ i.succ = F (pararealRef p F u₀ i.castSucc) :=
  Function.iterate_succ_apply' F i.val u₀

/-- Interface continuity conditions across the $p$ time subintervals:
$\lambda_0 = u^{(0)}$ and $\lambda_i = F(\lambda_{i-1})$ for $i \in \{1, \ldots, p\}$. -/
def SatisfiesInterfaceCond {X : Type*} (p : ℕ) (F : X → X) (u₀ : X)
    (lam : Fin (p + 1) → X) : Prop :=
  lam 0 = u₀ ∧ ∀ i : Fin p, lam i.succ = F (lam i.castSucc)

/-- A time-grid vector satisfies the interface continuity conditions if and only if it equals the
exact sequential trajectory `pararealRef p F u₀`. -/
theorem satisfiesInterfaceCond_iff_eq_pararealRef {X : Type*} (p : ℕ) (F : X → X) (u₀ : X)
    (lam : Fin (p + 1) → X) :
    SatisfiesInterfaceCond p F u₀ lam ↔ lam = pararealRef p F u₀ := by
  constructor
  · rintro ⟨h0, hsucc⟩
    ext ⟨j, hj⟩
    induction j with
    | zero => exact h0
    | succ j ih =>
      have hj' : j < p := Nat.lt_of_succ_lt_succ hj
      let i : Fin p := ⟨j, hj'⟩
      change lam i.succ = pararealRef p F u₀ i.succ
      rw [hsucc i, pararealRef_succ]
      exact congr_arg F (ih (Nat.lt_succ_of_lt hj'))
  · rintro rfl
    exact ⟨pararealRef_zero p F u₀, pararealRef_succ p F u₀⟩

/-- Coarse-grid initialization $\lambda^0_0 = u^{(0)}$, $\lambda^0_i = G(\lambda^0_{i-1})$. -/
def pararealInit {X : Type*} (p : ℕ) (G : X → X) (u₀ : X) : Fin (p + 1) → X :=
  pararealRef p G u₀

@[simp, grind =]
lemma pararealInit_zero {X : Type*} (p : ℕ) (G : X → X) (u₀ : X) :
    pararealInit p G u₀ 0 = u₀ := rfl

@[simp, grind =]
lemma pararealInit_succ {X : Type*} (p : ℕ) (G : X → X) (u₀ : X) (i : Fin p) :
    pararealInit p G u₀ i.succ = G (pararealInit p G u₀ i.castSucc) :=
  pararealRef_succ p G u₀ i

/-- Auxiliary natural-number recursion evaluating `syncPararealStep` at coordinate $j \le p$. -/
def syncPararealStepVal {X : Type*} [AddCommGroup X] {p : ℕ} (G F : X → X)
    (lam : Fin (p + 1) → X) : ℕ → X
  | 0 => lam 0
  | j + 1 =>
      if hj : j < p then
        G (syncPararealStepVal G F lam j) + F (lam ⟨j, Nat.lt_succ_of_lt hj⟩) -
          G (lam ⟨j, Nat.lt_succ_of_lt hj⟩)
      else
        0

/-- One sweep of the synchronous Parareal predictor-corrector recurrence:
$\lambda^{\mathrm{next}}_0 = \lambda_0$ and
$\lambda^{\mathrm{next}}_i =
G(\lambda^{\mathrm{next}}_{i-1}) + F(\lambda_{i-1}) - G(\lambda_{i-1})$. -/
def syncPararealStep {X : Type*} [AddCommGroup X] {p : ℕ} (G F : X → X)
    (lam : Fin (p + 1) → X) : Fin (p + 1) → X :=
  fun j => syncPararealStepVal G F lam j.val

@[simp, grind =]
lemma syncPararealStep_zero {X : Type*} [AddCommGroup X] {p : ℕ} (G F : X → X)
    (lam : Fin (p + 1) → X) :
    syncPararealStep G F lam 0 = lam 0 := rfl

@[simp, grind =]
lemma syncPararealStep_succ {X : Type*} [AddCommGroup X] {p : ℕ} (G F : X → X)
    (lam : Fin (p + 1) → X) (i : Fin p) :
    syncPararealStep G F lam i.succ =
      G (syncPararealStep G F lam i.castSucc) + F (lam i.castSucc) - G (lam i.castSucc) := by
  simp [syncPararealStep, syncPararealStepVal, i.isLt]
  rfl

/-- Synchronous Parareal sequence $\{\lambda^k\}_{k \in \mathbb{N}}$. -/
def syncParareal {X : Type*} [AddCommGroup X] (p : ℕ) (G F : X → X) (u₀ : X) (k : ℕ) :
    Fin (p + 1) → X :=
  (syncPararealStep G F)^[k] (pararealInit p G u₀)

@[simp, grind =]
lemma syncParareal_zero {X : Type*} [AddCommGroup X] (p : ℕ) (G F : X → X) (u₀ : X) :
    syncParareal p G F u₀ 0 = pararealInit p G u₀ := rfl

lemma syncParareal_succ {X : Type*} [AddCommGroup X] (p : ℕ) (G F : X → X) (u₀ : X) (k : ℕ) :
    syncParareal p G F u₀ (k + 1) = syncPararealStep G F (syncParareal p G F u₀ k) :=
  Function.iterate_succ_apply' (syncPararealStep G F) k (pararealInit p G u₀)

@[simp, grind =]
lemma syncParareal_apply_zero {X : Type*} [AddCommGroup X] (p : ℕ) (G F : X → X) (u₀ : X)
    (k : ℕ) :
    syncParareal p G F u₀ k 0 = u₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [syncParareal_succ, syncPararealStep_zero, ih]

@[simp, grind =]
lemma syncParareal_succ_apply_succ {X : Type*} [AddCommGroup X] (p : ℕ) (G F : X → X) (u₀ : X)
    (k : ℕ) (i : Fin p) :
    syncParareal p G F u₀ (k + 1) i.succ =
      G (syncParareal p G F u₀ (k + 1) i.castSucc) +
        F (syncParareal p G F u₀ k i.castSucc) -
        G (syncParareal p G F u₀ k i.castSucc) := by
  rw [syncParareal_succ, syncPararealStep_succ]

end ReferenceAndSync

section LinearRichardson

variable {R X : Type*} [Ring R] [AddCommGroup X] [Module R X]

/-- Affine specialization of `syncPararealStep` when $G(v) = \mathcal{G} v + \delta$ and
$F(v) = \mathcal{F} v + \zeta$: the offset $\delta$ cancels identically. -/
lemma syncPararealStep_affine_succ {p : ℕ} (𝒢 ℱ : X →ₗ[R] X) (δ ζ : X)
    (lam : Fin (p + 1) → X) (i : Fin p) :
    syncPararealStep (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) lam i.succ =
      𝒢 (syncPararealStep (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) lam i.castSucc) +
        (ℱ - 𝒢) (lam i.castSucc) + ζ := by
  rw [syncPararealStep_succ]
  simp only [LinearMap.sub_apply]
  abel

/-- Block lower-bidiagonal linear system operator $A$ (`\label{eq:si}`, line 394):
$(A\lambda)_0 = \lambda_0$ and $(A\lambda)_i = \lambda_i - \mathcal{F}\lambda_{i-1}$. -/
def pararealSystemOp (p : ℕ) (ℱ : X →ₗ[R] X) : (Fin (p + 1) → X) →ₗ[R] (Fin (p + 1) → X) where
  toFun lam := Fin.cons (lam 0) (fun i : Fin p => lam i.succ - ℱ (lam i.castSucc))
  map_add' x y := by
    ext j
    induction j using Fin.cases with
    | zero => simp
    | succ i => simp [sub_add_sub_comm]
  map_smul' c x := by
    ext j
    induction j using Fin.cases with
    | zero => simp
    | succ i => simp [smul_sub]

@[simp, grind =]
lemma pararealSystemOp_zero (p : ℕ) (ℱ : X →ₗ[R] X) (lam : Fin (p + 1) → X) :
    pararealSystemOp p ℱ lam 0 = lam 0 := rfl

@[simp, grind =]
lemma pararealSystemOp_succ (p : ℕ) (ℱ : X →ₗ[R] X) (lam : Fin (p + 1) → X) (i : Fin p) :
    pararealSystemOp p ℱ lam i.succ = lam i.succ - ℱ (lam i.castSucc) := rfl

/-- Coarse block lower-bidiagonal preconditioner $M$ (`\label{eq:si}`, line 403):
$(M\lambda)_0 = \lambda_0$ and $(M\lambda)_i = \lambda_i - \mathcal{G}\lambda_{i-1}$. -/
def pararealPrecondOp (p : ℕ) (𝒢 : X →ₗ[R] X) : (Fin (p + 1) → X) →ₗ[R] (Fin (p + 1) → X) :=
  pararealSystemOp p 𝒢

@[simp, grind =]
lemma pararealPrecondOp_zero (p : ℕ) (𝒢 : X →ₗ[R] X) (lam : Fin (p + 1) → X) :
    pararealPrecondOp p 𝒢 lam 0 = lam 0 := rfl

@[simp, grind =]
lemma pararealPrecondOp_succ (p : ℕ) (𝒢 : X →ₗ[R] X) (lam : Fin (p + 1) → X) (i : Fin p) :
    pararealPrecondOp p 𝒢 lam i.succ = lam i.succ - 𝒢 (lam i.castSucc) := rfl

/-- Explicit inverse $M^{-1}$ of the coarse preconditioner:
$(M^{-1} y)_j = \sum_{r=0}^j \mathcal{G}^{j - r} y_r$. -/
def pararealPrecondInv (p : ℕ) (𝒢 : X →ₗ[R] X) : (Fin (p + 1) → X) →ₗ[R] (Fin (p + 1) → X) where
  toFun y := fun j =>
    ∑ r : Fin (p + 1), if r.val ≤ j.val then (𝒢 ^ (j.val - r.val)) (y r) else 0
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  map_smul' c x := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp

lemma pararealPrecondInv_zero (p : ℕ) (𝒢 : X →ₗ[R] X) (y : Fin (p + 1) → X) :
    pararealPrecondInv p 𝒢 y 0 = y 0 := by
  simp only [pararealPrecondInv, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, Nat.le_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    have hval : r.val ≠ 0 := fun hv => hr (Fin.ext hv)
    simp [hval]
  · intro h0
    exact (h0 (Finset.mem_univ 0)).elim

lemma pararealPrecondInv_succ (p : ℕ) (𝒢 : X →ₗ[R] X) (y : Fin (p + 1) → X) (i : Fin p) :
    pararealPrecondInv p 𝒢 y i.succ =
      𝒢 (pararealPrecondInv p 𝒢 y i.castSucc) + y i.succ := by
  simp only [pararealPrecondInv, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_succ, Fin.val_castSucc]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.succ)]
  have hdiag : (if i.succ.val ≤ i.val + 1 then (𝒢 ^ (i.val + 1 - i.succ.val)) (y i.succ) else 0) =
      y i.succ := by
    simp
  rw [hdiag, add_comm]
  congr 1
  rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.succ)]
  have hzero : 𝒢 (if i.succ.val ≤ i.val then (𝒢 ^ (i.val - i.succ.val)) (y i.succ) else 0) = 0 := by
    have hnot : ¬ (i.val + 1 ≤ i.val) := Nat.not_succ_le_self i.val
    simp [hnot]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_ne : r.val ≠ i.val + 1 := fun hv => (Finset.mem_erase.mp hr).1 (Fin.ext hv)
  have hr_le : r.val ≤ p := Nat.le_of_lt_succ r.isLt
  have hiff : r.val ≤ i.val + 1 ↔ r.val ≤ i.val := by omega
  by_cases hri : r.val ≤ i.val
  · have hri1 : r.val ≤ i.val + 1 := hiff.mpr hri
    simp only [hri1, hri, ↓reduceIte]
    have hpow : i.val + 1 - r.val = (i.val - r.val) + 1 := by omega
    rw [hpow, pow_succ']
    rfl
  · have hri1 : ¬ (r.val ≤ i.val + 1) := mt hiff.mp hri
    simp [hri1, hri]

/-- $M \circ M^{-1} = I$. -/
theorem pararealPrecondOp_comp_inv (p : ℕ) (𝒢 : X →ₗ[R] X) :
    pararealPrecondOp p 𝒢 ∘ₗ pararealPrecondInv p 𝒢 = LinearMap.id := by
  refine LinearMap.ext fun y => funext fun j => ?_
  induction j using Fin.cases with
  | zero => simp [pararealPrecondInv_zero]
  | succ i => simp [pararealPrecondInv_succ]

/-- $M^{-1} \circ M = I$. -/
theorem pararealPrecondInv_comp_op (p : ℕ) (𝒢 : X →ₗ[R] X) :
    pararealPrecondInv p 𝒢 ∘ₗ pararealPrecondOp p 𝒢 = LinearMap.id := by
  refine LinearMap.ext fun lam => funext fun j => ?_
  induction j using Fin.induction with
  | zero => simp [pararealPrecondInv_zero]
  | succ i ih =>
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at ih ⊢
    rw [pararealPrecondInv_succ, ih, pararealPrecondOp_succ]
    abel

/-- $A\lambda = b$ characterizes the exact sequential trajectory $\lambda^*$. -/
theorem pararealSystemOp_apply_eq_iff (p : ℕ) (ℱ : X →ₗ[R] X) (u₀ ζ : X)
    (lam : Fin (p + 1) → X) :
    pararealSystemOp p ℱ lam = Fin.cons u₀ (fun _ : Fin p => ζ) ↔
      lam = pararealRef p (fun v => ℱ v + ζ) u₀ := by
  rw [← satisfiesInterfaceCond_iff_eq_pararealRef]
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · simpa using congr_fun h 0
    · have hi := congr_fun h i.succ
      simp only [pararealSystemOp_succ, Fin.cons_succ] at hi
      dsimp only
      rw [add_comm]
      exact sub_eq_iff_eq_add.mp hi
  · rintro ⟨h0, hsucc⟩
    ext j
    induction j using Fin.cases with
    | zero => simpa using h0
    | succ i => simp [hsucc i]

/-- Equivalence of synchronous affine Parareal with preconditioned Richardson
relaxation $\lambda^{k+1} = (I - M^{-1} A)\lambda^k + M^{-1} b$. -/
theorem syncParareal_eq_richardson (p : ℕ) (𝒢 ℱ : X →ₗ[R] X) (u₀ δ ζ : X) (k : ℕ) :
    syncParareal p (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) u₀ (k + 1) =
      (LinearMap.id (R := R) (M := Fin (p + 1) → X) -
        pararealPrecondInv p 𝒢 ∘ₗ pararealSystemOp p ℱ)
        (syncParareal p (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) u₀ k) +
      pararealPrecondInv p 𝒢 (Fin.cons u₀ (fun _ : Fin p => ζ)) := by
  let b : Fin (p + 1) → X := Fin.cons u₀ (fun _ : Fin p => ζ)
  let lamK := syncParareal p (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) u₀ k
  let lamNext := syncParareal p (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) u₀ (k + 1)
  have hM : pararealPrecondOp p 𝒢 lamNext =
      (pararealPrecondOp p 𝒢 - pararealSystemOp p ℱ) lamK + b := by
    ext j
    induction j using Fin.cases with
    | zero =>
      simp [lamK, lamNext, b]
    | succ i =>
      simp only [pararealPrecondOp_succ, LinearMap.sub_apply, Pi.sub_apply,
        pararealSystemOp_succ, Pi.add_apply, b, Fin.cons_succ]
      dsimp only [lamNext, lamK]
      rw [syncParareal_succ, syncPararealStep_affine_succ]
      simp only [LinearMap.sub_apply]
      abel
  calc
    lamNext = (pararealPrecondInv p 𝒢 ∘ₗ pararealPrecondOp p 𝒢) lamNext := by
      rw [pararealPrecondInv_comp_op]; rfl
    _ = pararealPrecondInv p 𝒢 ((pararealPrecondOp p 𝒢 - pararealSystemOp p ℱ) lamK + b) := by
      simp [hM]
    _ = pararealPrecondInv p 𝒢 (pararealPrecondOp p 𝒢 lamK) -
          pararealPrecondInv p 𝒢 (pararealSystemOp p ℱ lamK) + pararealPrecondInv p 𝒢 b := by
      simp [sub_eq_add_neg]
    _ = (LinearMap.id (R := R) (M := Fin (p + 1) → X) -
          pararealPrecondInv p 𝒢 ∘ₗ pararealSystemOp p ℱ) lamK +
          pararealPrecondInv p 𝒢 b := by
      have hid : pararealPrecondInv p 𝒢 (pararealPrecondOp p 𝒢 lamK) = lamK :=
        congr_fun (congr_arg DFunLike.coe (pararealPrecondInv_comp_op p 𝒢)) lamK
      simp [hid, sub_eq_add_neg]

end LinearRichardson

section AsyncParareal

/-- Two-argument asynchronous Parareal fixed-point mapping:
$\widetilde{f}_0(\lambda^{(1)}, \lambda^{(2)}) = u^{(0)}$ and
$\widetilde{f}_i(\lambda^{(1)}, \lambda^{(2)}) =
G(\lambda^{(1)}_{i-1}) + F(\lambda^{(2)}_{i-1}) - G(\lambda^{(2)}_{i-1})$. -/
def asyncPararealMap {X : Type*} [AddCommGroup X] {p : ℕ} (G F : X → X) (u₀ : X)
    (lamPair : Fin 2 → Fin (p + 1) → X) : Fin (p + 1) → X :=
  Fin.cons u₀ (fun i : Fin p =>
    G (lamPair 0 i.castSucc) + F (lamPair 1 i.castSucc) - G (lamPair 1 i.castSucc))

@[simp, grind =]
lemma asyncPararealMap_zero {X : Type*} [AddCommGroup X] {p : ℕ} (G F : X → X) (u₀ : X)
    (lamPair : Fin 2 → Fin (p + 1) → X) :
    asyncPararealMap G F u₀ lamPair 0 = u₀ := rfl

@[simp, grind =]
lemma asyncPararealMap_succ {X : Type*} [AddCommGroup X] {p : ℕ} (G F : X → X) (u₀ : X)
    (lamPair : Fin 2 → Fin (p + 1) → X) (i : Fin p) :
    asyncPararealMap G F u₀ lamPair i.succ =
      G (lamPair 0 i.castSucc) + F (lamPair 1 i.castSucc) - G (lamPair 1 i.castSucc) := rfl

/-- Fixed-point equivalence (line 465): $\lambda = \widetilde{f}(\lambda, \lambda)$ if and only
if $\lambda = \lambda^*$. -/
theorem asyncPararealMap_fixedPoint_iff {X : Type*} [AddCommGroup X] (p : ℕ)
    (G F : X → X) (u₀ : X) (lam : Fin (p + 1) → X) :
    asyncPararealMap G F u₀ (fun _ => lam) = lam ↔ lam = pararealRef p F u₀ := by
  rw [← satisfiesInterfaceCond_iff_eq_pararealRef]
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · simpa using (congr_fun h 0).symm
    · have hi := congr_fun h i.succ
      simp only [asyncPararealMap_succ, add_sub_cancel_left] at hi
      exact hi.symm
  · rintro ⟨h0, hsucc⟩
    ext j
    induction j using Fin.cases with
    | zero => simpa using h0.symm
    | succ i => simp [hsucc i]

/-- Asynchronous Parareal iterative sequence generated by `asyncPararealMap`
from initial coarse trajectory `pararealInit p G u₀`. -/
def asyncParareal {X : Type*} [AddCommGroup X] (p : ℕ) (G F : X → X)
    (P : ℕ → Finset (Fin (p + 1))) (τ : ℕ → Fin (p + 1) → Fin 2 → Fin (p + 1) → ℕ)
    (u₀ : X) : ℕ → Fin (p + 1) → X :=
  asyncIter (asyncPararealMap G F u₀) P τ (pararealInit p G u₀)

@[simp, grind =]
lemma asyncParareal_zero {X : Type*} [AddCommGroup X] (p : ℕ) (G F : X → X)
    (P : ℕ → Finset (Fin (p + 1))) (τ : ℕ → Fin (p + 1) → Fin 2 → Fin (p + 1) → ℕ)
    (u₀ : X) :
    asyncParareal p G F P τ u₀ 0 = pararealInit p G u₀ := by simp [asyncParareal]

/-- Coordinate subsets $S^{(l)}_i$ (`\label{eq:apr_ns3}`, line 757) for Proposition 3:
$S^{(l)}_i = \{\lambda^*_i\}$ for $i \le \min(l, p)$ and $\mathrm{Set.univ}$ otherwise. -/
def pararealNestedSet {X : Type*} (p : ℕ) (F : X → X) (u₀ : X) (l : ℕ) (i : Fin (p + 1)) :
    Set X :=
  if i.val ≤ min l p then {pararealRef p F u₀ i} else Set.univ

/-- Proposition 3: the nested Cartesian-product sets
$S^{(l)} = S^{(l)}_0 \times \cdots \times S^{(l)}_p$ contain $\lambda^0$, are mapped from
$(S^{(l)})^2$ into $S^{(l+1)}$ by $\widetilde{f}$, and collapse to $\{\lambda^*\}$ for all
$l \ge p$. -/
theorem asyncParareal_nested_sets {X : Type*} [AddCommGroup X] (p : ℕ)
    (G F : X → X) (u₀ : X) :
    pararealInit p G u₀ ∈ coordProdSet (pararealNestedSet p F u₀ 0) ∧
      (∀ l, coordProdSet (pararealNestedSet p F u₀ (l + 1)) ⊆
        coordProdSet (pararealNestedSet p F u₀ l)) ∧
      (∀ l (lamPair : Fin 2 → Fin (p + 1) → X),
        (∀ r, lamPair r ∈ coordProdSet (pararealNestedSet p F u₀ l)) →
        asyncPararealMap G F u₀ lamPair ∈ coordProdSet (pararealNestedSet p F u₀ (l + 1))) ∧
      (∀ l ≥ p, coordProdSet (pararealNestedSet p F u₀ l) = {pararealRef p F u₀}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simp only [pararealNestedSet, Nat.zero_min, Nat.le_zero]
    split_ifs with hi
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      simp
    · exact Set.mem_univ _
  · intro l lam hlam i
    have hi := hlam i
    simp only [pararealNestedSet] at hi ⊢
    split_ifs with h1
    · split_ifs at hi with h2
      · exact hi
      · omega
    · exact Set.mem_univ _
  · intro l lamPair hpair j
    simp only [pararealNestedSet]
    split_ifs with hj
    · induction j using Fin.cases with
      | zero => simp
      | succ i =>
        have hi_le : i.val ≤ min l p := by
          simp only [Fin.val_succ] at hj
          omega
        have h0 : lamPair 0 i.castSucc = pararealRef p F u₀ i.castSucc := by
          have := hpair 0 i.castSucc
          simpa [pararealNestedSet, hi_le] using this
        have h1 : lamPair 1 i.castSucc = pararealRef p F u₀ i.castSucc := by
          have := hpair 1 i.castSucc
          simpa [pararealNestedSet, hi_le] using this
        simp [h0, h1]
    · exact Set.mem_univ _
  · intro l hl
    ext lam
    simp only [mem_coordProdSet, pararealNestedSet, Nat.min_eq_right hl, Set.mem_singleton_iff]
    constructor
    · intro h
      ext i
      have hi := h i
      have hle : i.val ≤ p := Nat.le_of_lt_succ i.isLt
      simpa [hle] using hi
    · rintro rfl i
      have hle : i.val ≤ p := Nat.le_of_lt_succ i.isLt
      simp [hle]

/-- Finite-time termination of asynchronous Parareal (consequence of Proposition 3): without any
linearity or contraction assumption, there exists a finite step $K \in \mathbb{N}$ after which
$\lambda^k = \lambda^*$ identically. -/
theorem asyncParareal_finite_termination {X : Type*} [AddCommGroup X] (p : ℕ)
    (G F : X → X)
    (P : ℕ → Finset (Fin (p + 1))) (τ : ℕ → Fin (p + 1) → Fin 2 → Fin (p + 1) → ℕ)
    (u₀ : X)
    (hP : InfiniteUpdates P) (hτ : UnboundedDelays τ) (hcausal : CausalDelays τ) :
    ∃ K : ℕ, ∀ k ≥ K, asyncParareal p G F P τ u₀ k = pararealRef p F u₀ := by
  obtain ⟨hx₀, hanti, hstep, hcollapse⟩ := asyncParareal_nested_sets p G F u₀
  obtain ⟨K, hK⟩ := eventually_mem_nestedSet
    (asyncPararealMap G F u₀) P τ (pararealInit p G u₀) (pararealNestedSet p F u₀)
    hx₀ hanti hstep hP hτ hcausal p
  refine ⟨K, fun k hk => ?_⟩
  have hmem := hK k hk
  rw [hcollapse p le_rfl] at hmem
  exact hmem

/-- Exact finite-time termination of synchronous Parareal at $k = p$ (line 540):
$\lambda^k = \lambda^*$ for all $k \ge p$. -/
theorem syncParareal_finite_termination {X : Type*} [AddCommGroup X] (p : ℕ)
    (G F : X → X) (u₀ : X) :
    ∀ k ≥ p, syncParareal p G F u₀ k = pararealRef p F u₀ := by
  have hprefix : ∀ k : ℕ, ∀ j : Fin (p + 1), j.val ≤ k →
      syncParareal p G F u₀ k j = pararealRef p F u₀ j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hj0 : j = 0 := Fin.ext (Nat.le_zero.mp hj)
      subst hj0
      simp
    | succ k ih =>
      intro j hj
      induction j using Fin.induction with
      | zero => simp
      | succ i ihj =>
        rw [syncParareal_succ_apply_succ, pararealRef_succ]
        have hi_le : i.val ≤ k := Nat.succ_le_succ_iff.mp hj
        rw [ih i.castSucc hi_le, ihj (Nat.le_succ_of_le hi_le)]
        abel
  intro k hk
  ext j
  exact hprefix k j (le_trans (Nat.le_of_lt_succ j.isLt) hk)

end AsyncParareal

end Papers.arxiv_2110_10762
