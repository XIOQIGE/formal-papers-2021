module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Lihong Yang, Yunwei
   Huang, Xue Zhu, "Quasi-Stirling Permutations on Multisets", arXiv:2106.04348,
   https://arxiv.org/abs/2106.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2106_04348.Defs
public import Papers.arxiv_2106_04348.PathCycleBijections
public import Papers.arxiv_2106_04348.TreePhi
public import Papers.arxiv_2106_04348.TreePsi

import Mathlib.Data.Fintype.Card
import Papers.arxiv_2106_04348.PermPartition

/-!
# Main Theorems and Corollaries for Quasi-Stirling Permutations on Multisets

This module combines the Yan-Zhu tree bijections $\phi$ (`TreePhi.lean`) and $\Psi$
(`TreePsi.lean`), the path-cycle bijection $\delta$ (`PathCycleBijections.lean`), the extremal
descent characterization (`Defs.lean`), and the permutation-partition generating function identity
(`PermPartition.lean`) to prove all headline theorems and corollaries of the paper under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2106_04348.bigPhiEquiv`, `Papers.arxiv_2106_04348.bigPhiEquiv_stats`,
  `Papers.arxiv_2106_04348.quasiStirlingPoly_multisetOfCounts_eq`,
  `Papers.arxiv_2106_04348.quasiStirlingMvPoly_multisetOfCounts_eq`: the
  $(\mathrm{asc}, \mathrm{des}, \mathrm{plat})$-preserving bijection
  $\Phi = \phi \circ \Psi \circ \phi^{-1}$ between $\overline{\mathcal{Q}}_{\mathcal{M}}$ and
  $\overline{\mathcal{Q}}_{\mathcal{M}'}$ and the resulting trivariate polynomial equality.
* `Papers.arxiv_2106_04348.compBijection`, `Papers.arxiv_2106_04348.compBijection_stats`,
  `Papers.arxiv_2106_04348.quasiStirlingPoly_multisetOfComp_eq`,
  `Papers.arxiv_2106_04348.quasiStirlingMvPoly_multisetOfComp_eq`: the
  $(\mathrm{asc}, \mathrm{des}, \mathrm{plat})$-preserving bijection and polynomial invariance
  across any two $n$-compositions $\sigma, \tau$ of $K$.
* `Papers.arxiv_2106_04348.desExcEquiv`,
  `Papers.arxiv_2106_04348.des_eq_exc_desExcEquiv_add_one`,
  `Papers.arxiv_2106_04348.desExcFilterEquiv`,
  `Papers.arxiv_2106_04348.card_filter_des_eq_card_filter_exc`: the bijection
  $\delta \circ \Phi$ between $\pi \in \overline{\mathcal{Q}}_{\mathcal{M}}$ with
  $\mathrm{des}(\pi) = d + 1$ and $\sigma \in \mathcal{J}_{K, K - n + 1}$ with
  $\mathrm{exc}(\sigma) = d$.
* `Papers.arxiv_2106_04348.card_filter_des_eq_n`,
  `Papers.arxiv_2106_04348.card_filter_des_eq_n_uniform`: exact count $(K - n + 1)^{n - 1}$ of
  quasi-Stirling permutations on $\mathcal{M}$ having $n$ descents, and its uniform specialization
  $((c - 1)n + 1)^{n - 1}$.
* `Papers.arxiv_2106_04348.quasiStirlingPoly_eq_factorial_div_mul_coeff`,
  `Papers.arxiv_2106_04348.quasiStirlingMvPoly_eq_factorial_div_mul_coeff`,
  `Papers.arxiv_2106_04348.quasiStirlingPoly_uniform_eq`: exponential generating function formula
  $\overline{Q}_{\mathcal{M}}(t, u, v) = \frac{n!}{K - n + 1} [z^n]
  (\widetilde{A}(t, u; z) - 1 + v)^{K - n + 1}$ and its uniform specialization.
* `Papers.arxiv_2106_04348.psiFull_gt_two_counterexample`: concrete witness for the iterative
  threshold discrepancy in the proof prose of Theorem 2.4.
* `Papers.arxiv_2106_04348.mainResults_nonvacuity_two_four`,
  `Papers.arxiv_2106_04348.mainResults_nonvacuity_three_five`: intended-domain joint
  satisfiability and benchmark evaluations on non-degenerate multisets.

## Source correspondence

* `stirling-bi-arxiv.tex` (`arXiv:2106.04348`): Section 1
  Theorems `` (lines 129–134), `` (lines 137–141), ``
  (lines 160–163), Corollaries `` (lines 171–173), `` (lines 189–194),
  Equation `` (lines 184–186), and proofs on lines 402, 415–416, 455, and 502–511.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2106_04348/README.md`.
-/

public section

namespace Papers.arxiv_2106_04348

private theorem n_le_sum_counts {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    n ≤ ∑ i : Fin n, k i := by
  calc n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, k i := Finset.sum_le_sum fun i _ ↦ hk i

private theorem one_le_sum_sub_add_one {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    1 ≤ (∑ i : Fin n, k i) - n + 1 := by
  have := n_le_sum_counts hk; omega

private theorem sum_blocksFun_eq {K : ℕ} (σ : Composition K) :
    ∑ i : Fin σ.length, σ.blocksFun i = K := by
  have h : (List.ofFn σ.blocksFun).sum = K := by
    have hof : List.ofFn σ.blocksFun = σ.blocks :=
      List.ext_getElem (by simp [Composition.length]) fun i h1 _ ↦ by
        simp [Composition.blocksFun]
    rw [hof]
    exact σ.blocks_sum
  rw [← List.sum_ofFn]
  exact h

private def quasiStirlingEquivOfEq {M₁ M₂ : Multiset ℕ} (h : M₁ = M₂) :
    { π // π ∈ quasiStirlingPerms M₁ } ≃ { π // π ∈ quasiStirlingPerms M₂ } where
  toFun π := ⟨π.1, h ▸ π.2⟩
  invFun π := ⟨π.1, h.symm ▸ π.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def partialPermsEquivOfEq {N₁ N₂ r : ℕ} (h : N₁ = N₂) :
    { σ // σ ∈ partialPerms N₁ r } ≃ { σ // σ ∈ partialPerms N₂ r } where
  toFun σ := ⟨σ.1, h ▸ σ.2⟩
  invFun σ := ⟨σ.1, h.symm ▸ σ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Reduction Bijection $\Phi$ on Arbitrary Positive Multisets -/

/-- Explicit bijection $\Phi = \phi \circ \Psi \circ \phi^{-1}$ between quasi-Stirling
permutations on $\mathcal{M} = \{1^{k_1}, \dots, n^{k_n}\}$ and on the canonical multiset
$\mathcal{M}' = \{1^{K - n + 1}, 2, \dots, n\}$ where $K = \sum_{i=1}^n k_i$ and $k_i \ge 1$. -/
def bigPhiEquiv {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    { π // π ∈ quasiStirlingPerms (multisetOfCounts n k) } ≃
      { π // π ∈ quasiStirlingPerms (lowerMultiset n ((∑ i, k i) - n + 1)) } :=
  ((phiEquiv (fun _ ↦ pos_of_mem_multisetOfCounts)).symm.trans (psiFullEquiv hn hk)).trans
    (phiEquiv (fun _ ↦ pos_of_mem_lowerMultiset))

/-- Definitional unfolding of `bigPhiEquiv` as $\phi \circ \Psi \circ \phi^{-1}$. -/
theorem bigPhiEquiv_def {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    bigPhiEquiv hn hk =
      ((phiEquiv (fun _ ↦ pos_of_mem_multisetOfCounts)).symm.trans (psiFullEquiv hn hk)).trans
        (phiEquiv (fun _ ↦ pos_of_mem_lowerMultiset)) := by rfl

/-- Joint preservation of `(asc, des, plat)` under `bigPhiEquiv`. -/
theorem bigPhiEquiv_stats {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (π : { π // π ∈ quasiStirlingPerms (multisetOfCounts n k) }) :
    (asc π.1, des π.1, plat π.1) =
      (asc (bigPhiEquiv hn hk π).1, des (bigPhiEquiv hn hk π).1, plat (bigPhiEquiv hn hk π).1) := by
  have hM_ne : multisetOfCounts n k ≠ 0 := multisetOfCounts_ne_zero hn hk
  have hM'_ne : lowerMultiset n ((∑ i, k i) - n + 1) ≠ 0 :=
    lowerMultiset_ne_zero (one_le_sum_sub_add_one hk)
  let T := (phiEquiv (fun _ ↦ pos_of_mem_multisetOfCounts)).symm π
  have hT_phi : phiEquiv (fun _ ↦ pos_of_mem_multisetOfCounts) T = π :=
    Equiv.apply_symm_apply _ π
  have h1 := phiEquiv_stats (fun _ ↦ pos_of_mem_multisetOfCounts) hM_ne T
  have h2 := psiFullEquiv_stats hn hk T
  have h3 := phiEquiv_stats (fun _ ↦ pos_of_mem_lowerMultiset) hM'_ne (psiFullEquiv hn hk T)
  rw [hT_phi] at h1
  have hcdes : des π.1 = des (bigPhiEquiv hn hk π).1 := by
    have ha := (Prod.mk.inj h1).1
    have hb := (Prod.mk.inj h2).1
    have hc := (Prod.mk.inj h3).1
    exact ha.symm.trans (hb.trans hc)
  have hcasc : asc π.1 = asc (bigPhiEquiv hn hk π).1 := by
    have ha := (Prod.mk.inj (Prod.mk.inj h1).2).1
    have hb := (Prod.mk.inj (Prod.mk.inj h2).2).1
    have hc := (Prod.mk.inj (Prod.mk.inj h3).2).1
    exact ha.symm.trans (hb.trans hc)
  have heleaf : plat π.1 = plat (bigPhiEquiv hn hk π).1 := by
    have ha := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h1).2).2).1
    have hb := (Prod.mk.inj (Prod.mk.inj h2).2).2
    have hc := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h3).2).2).1
    exact ha.symm.trans (hb.trans hc)
  exact Prod.ext hcasc (Prod.ext hcdes heleaf)

/-- `bigPhiEquiv` preserves `asc`. -/
theorem asc_bigPhiEquiv {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (π : { π // π ∈ quasiStirlingPerms (multisetOfCounts n k) }) :
    asc (bigPhiEquiv hn hk π).1 = asc π.1 :=
  (Prod.mk.inj (bigPhiEquiv_stats hn hk π)).1.symm

/-- `bigPhiEquiv` preserves `des`. -/
theorem des_bigPhiEquiv {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (π : { π // π ∈ quasiStirlingPerms (multisetOfCounts n k) }) :
    des (bigPhiEquiv hn hk π).1 = des π.1 :=
  (Prod.mk.inj (Prod.mk.inj (bigPhiEquiv_stats hn hk π)).2).1.symm

/-- `bigPhiEquiv` preserves `plat`. -/
theorem plat_bigPhiEquiv {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (π : { π // π ∈ quasiStirlingPerms (multisetOfCounts n k) }) :
    plat (bigPhiEquiv hn hk π).1 = plat π.1 :=
  (Prod.mk.inj (Prod.mk.inj (bigPhiEquiv_stats hn hk π)).2).2.symm

/-- Equality of trivariate quasi-Stirling polynomials
$\overline{Q}_{\mathcal{M}}(t, u, v) = \overline{Q}_{\mathcal{M}'}(t, u, v)$ over any commutative
semiring, where $\mathcal{M} = \{1^{k_1}, \dots, n^{k_n}\}$ and
$\mathcal{M}' = \{1^{K - n + 1}, 2, \dots, n\}$. -/
theorem quasiStirlingPoly_multisetOfCounts_eq {R : Type*} [CommSemiring R]
    {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) (t u v : R) :
    quasiStirlingPoly (multisetOfCounts n k) t u v =
      quasiStirlingPoly (lowerMultiset n ((∑ i, k i) - n + 1)) t u v :=
  quasiStirlingPoly_eq_of_equiv (bigPhiEquiv hn hk)
    (fun π ↦ ⟨asc_bigPhiEquiv hn hk π, des_bigPhiEquiv hn hk π, plat_bigPhiEquiv hn hk π⟩) t u v

/-- Formal multivariate polynomial equality
$\overline{Q}_{\mathcal{M}}(X_0, X_1, X_2) = \overline{Q}_{\mathcal{M}'}(X_0, X_1, X_2)$. -/
theorem quasiStirlingMvPoly_multisetOfCounts_eq {R : Type*} [CommSemiring R]
    {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    quasiStirlingMvPoly (R := R) (multisetOfCounts n k) =
      quasiStirlingMvPoly (R := R) (lowerMultiset n ((∑ i, k i) - n + 1)) := by
  rw [quasiStirlingMvPoly_def, quasiStirlingMvPoly_def]
  exact quasiStirlingPoly_multisetOfCounts_eq hn hk _ _ _

/-! ### Composition Invariance Bijection -/

/-- Explicit `(asc, des, plat)`-preserving bijection between quasi-Stirling permutations on
$\mathcal{M}^\sigma$ and $\mathcal{M}^\tau$ for any two $n$-compositions $\sigma, \tau$ of $K$
($n \ge 1$). -/
def compBijection {K n : ℕ} (hn : 1 ≤ n) {σ τ : Composition K}
    (hσ : σ.length = n) (hτ : τ.length = n) :
    { π // π ∈ quasiStirlingPerms (multisetOfComp σ) } ≃
      { π // π ∈ quasiStirlingPerms (multisetOfComp τ) } :=
  have hσ_pos : 1 ≤ σ.length := hσ ▸ hn
  have hτ_pos : 1 ≤ τ.length := hτ ▸ hn
  have hlow : lowerMultiset σ.length ((∑ i, σ.blocksFun i) - σ.length + 1) =
      lowerMultiset τ.length ((∑ i, τ.blocksFun i) - τ.length + 1) := by
    rw [sum_blocksFun_eq σ, sum_blocksFun_eq τ, hσ, hτ]
  ((((quasiStirlingEquivOfEq (multisetOfComp_def σ)).trans
    (bigPhiEquiv hσ_pos (one_le_blocksFun σ))).trans (quasiStirlingEquivOfEq hlow)).trans
    (bigPhiEquiv hτ_pos (one_le_blocksFun τ)).symm).trans
    (quasiStirlingEquivOfEq (multisetOfComp_def τ)).symm

/-- `compBijection` preserves `(asc, des, plat)` for any two $n$-compositions of $K$ ($n \ge 1$). -/
theorem compBijection_stats {K n : ℕ} (hn : 1 ≤ n) {σ τ : Composition K}
    (hσ : σ.length = n) (hτ : τ.length = n)
    (π : { π // π ∈ quasiStirlingPerms (multisetOfComp σ) }) :
    (asc π.1, des π.1, plat π.1) =
      (asc (compBijection hn hσ hτ π).1, des (compBijection hn hσ hτ π).1,
        plat (compBijection hn hσ hτ π).1) := by
  have hσ_pos : 1 ≤ σ.length := hσ ▸ hn
  have hτ_pos : 1 ≤ τ.length := hτ ▸ hn
  have hlow : lowerMultiset σ.length ((∑ i, σ.blocksFun i) - σ.length + 1) =
      lowerMultiset τ.length ((∑ i, τ.blocksFun i) - τ.length + 1) := by
    rw [sum_blocksFun_eq σ, sum_blocksFun_eq τ, hσ, hτ]
  let π₁ := quasiStirlingEquivOfEq (multisetOfComp_def σ) π
  let mid := quasiStirlingEquivOfEq hlow (bigPhiEquiv hσ_pos (one_le_blocksFun σ) π₁)
  let y₁ := (bigPhiEquiv hτ_pos (one_le_blocksFun τ)).symm mid
  have h1 := bigPhiEquiv_stats hσ_pos (one_le_blocksFun σ) π₁
  have h2 := bigPhiEquiv_stats hτ_pos (one_le_blocksFun τ) y₁
  have hy_img : (bigPhiEquiv hτ_pos (one_le_blocksFun τ) y₁).1 =
      (bigPhiEquiv hσ_pos (one_le_blocksFun σ) π₁).1 := by
    have hEq : bigPhiEquiv hτ_pos (one_le_blocksFun τ) y₁ = mid := Equiv.apply_symm_apply _ mid
    rw [hEq]; rfl
  have hπ₁_val : π₁.1 = π.1 := rfl
  have hy₁_val : y₁.1 = (compBijection hn hσ hτ π).1 := rfl
  rw [hy_img] at h2
  rw [← hπ₁_val, ← hy₁_val]
  exact h1.trans h2.symm

/-- Equality of trivariate quasi-Stirling polynomials
$\overline{Q}_{\mathcal{M}^\sigma}(t, u, v) = \overline{Q}_{\mathcal{M}^\tau}(t, u, v)$ for any
two $n$-compositions $\sigma, \tau$ of $K$ ($n \ge 1$). -/
theorem quasiStirlingPoly_multisetOfComp_eq {R : Type*} [CommSemiring R]
    {K n : ℕ} (hn : 1 ≤ n) {σ τ : Composition K}
    (hσ : σ.length = n) (hτ : τ.length = n) (t u v : R) :
    quasiStirlingPoly (multisetOfComp σ) t u v = quasiStirlingPoly (multisetOfComp τ) t u v :=
  quasiStirlingPoly_eq_of_equiv (compBijection hn hσ hτ) (fun π ↦ by
    have hs := compBijection_stats hn hσ hτ π
    exact ⟨(Prod.mk.inj hs).1.symm, (Prod.mk.inj (Prod.mk.inj hs).2).1.symm,
      (Prod.mk.inj (Prod.mk.inj hs).2).2.symm⟩) t u v

/-- Formal multivariate polynomial equality
$\overline{Q}_{\mathcal{M}^\sigma}(X_0, X_1, X_2) =
\overline{Q}_{\mathcal{M}^\tau}(X_0, X_1, X_2)$ for any two $n$-compositions $\sigma, \tau$ of $K$
($n \ge 1$). -/
theorem quasiStirlingMvPoly_multisetOfComp_eq {R : Type*} [CommSemiring R]
    {K n : ℕ} (hn : 1 ≤ n) {σ τ : Composition K}
    (hσ : σ.length = n) (hτ : τ.length = n) :
    quasiStirlingMvPoly (R := R) (multisetOfComp σ) =
      quasiStirlingMvPoly (R := R) (multisetOfComp τ) := by
  rw [quasiStirlingMvPoly_def, quasiStirlingMvPoly_def]
  exact quasiStirlingPoly_multisetOfComp_eq hn hσ hτ _ _ _

/-! ### Descent-Excedance Bijection onto Partial Permutations -/

/-- Full bijection $\delta \circ \Phi$ from $\overline{\mathcal{Q}}_{\mathcal{M}}$ onto
$\mathcal{J}_{K, K - n + 1}$, where $\mathcal{M} = \{1^{k_1}, \dots, n^{k_n}\}$,
$K = \sum_{i=1}^n k_i$, $n \ge 1$, and $k_i \ge 1$. -/
noncomputable def desExcEquiv {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    { π // π ∈ quasiStirlingPerms (multisetOfCounts n k) } ≃
      { σ // σ ∈ partialPerms (∑ i, k i) ((∑ i, k i) - n + 1) } :=
  have hK_eq : n + ((∑ i, k i) - n + 1) - 1 = ∑ i, k i := by
    have := n_le_sum_counts hk; omega
  ((bigPhiEquiv hn hk).trans (deltaEquiv hn)).trans (partialPermsEquivOfEq hK_eq)

/-- Descent-excedance relation for $\delta \circ \Phi$: every
$\pi \in \overline{\mathcal{Q}}_{\mathcal{M}}$ satisfies
$\mathrm{des}(\pi) = \mathrm{exc}((\delta \circ \Phi)(\pi)) + 1$. -/
theorem des_eq_exc_desExcEquiv_add_one {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (π : { π // π ∈ quasiStirlingPerms (multisetOfCounts n k) }) :
    des π.1 = exc (desExcEquiv hn hk π).1 + 1 := by
  have hm : 1 ≤ (∑ i, k i) - n + 1 := one_le_sum_sub_add_one hk
  have hval : (desExcEquiv hn hk π).1 = (deltaEquiv hn (bigPhiEquiv hn hk π)).1 := rfl
  rw [hval, ← des_bigPhiEquiv hn hk π]
  exact des_eq_exc_deltaEquiv_add_one hn hm (bigPhiEquiv hn hk π)

/-- Explicit bijection between quasi-Stirling permutations
$\pi \in \overline{\mathcal{Q}}_{\mathcal{M}}$ with $\mathrm{des}(\pi) = d + 1$ and partial
permutations $\sigma \in \mathcal{J}_{K, K - n + 1}$ with $\mathrm{exc}(\sigma) = d$, where
$\mathcal{M} = \{1^{k_1}, \dots, n^{k_n}\}$, $K = \sum_{i=1}^n k_i$, $n \ge 1$, and $k_i \ge 1$. -/
noncomputable def desExcFilterEquiv {n d : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    { π // π ∈ quasiStirlingPerms (multisetOfCounts n k) ∧ des π = d + 1 } ≃
      { σ // σ ∈ partialPerms (∑ i, k i) ((∑ i, k i) - n + 1) ∧ exc σ = d } where
  toFun π :=
    ⟨(desExcEquiv hn hk ⟨π.1, π.2.1⟩).1, (desExcEquiv hn hk ⟨π.1, π.2.1⟩).2, by
      have h := des_eq_exc_desExcEquiv_add_one hn hk ⟨π.1, π.2.1⟩
      dsimp only at h
      have hdes : des π.1 = d + 1 := π.2.2
      omega⟩
  invFun σ :=
    ⟨((desExcEquiv hn hk).symm ⟨σ.1, σ.2.1⟩).1, ((desExcEquiv hn hk).symm ⟨σ.1, σ.2.1⟩).2, by
      have h := des_eq_exc_desExcEquiv_add_one hn hk ((desExcEquiv hn hk).symm ⟨σ.1, σ.2.1⟩)
      simp only [Equiv.apply_symm_apply] at h
      have hexc : exc σ.1 = d := σ.2.2
      omega⟩
  left_inv π := Subtype.ext (by simp only [Subtype.coe_eta, Equiv.symm_apply_apply])
  right_inv σ := Subtype.ext (by simp only [Subtype.coe_eta, Equiv.apply_symm_apply])

/-- Equinumerosity of quasi-Stirling permutations on $\mathcal{M}$ with $d + 1$ descents and
partial permutations in $\mathcal{J}_{K, K - n + 1}$ with $d$ excedances. -/
theorem card_filter_des_eq_card_filter_exc {n d : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i, 1 ≤ k i) :
    ((quasiStirlingPerms (multisetOfCounts n k)).filter fun π ↦ des π = d + 1).card =
      ((partialPerms (∑ i, k i) ((∑ i, k i) - n + 1)).filter fun σ ↦ exc σ = d).card := by
  refine Finset.card_bij
    (fun π hπ ↦ (desExcFilterEquiv (d := d) hn hk ⟨π, Finset.mem_filter.mp hπ⟩).1)
    (fun π hπ ↦ Finset.mem_filter.mpr
      (desExcFilterEquiv (d := d) hn hk ⟨π, Finset.mem_filter.mp hπ⟩).2)
    (fun π₁ hπ₁ π₂ hπ₂ heq ↦ congrArg Subtype.val
      ((desExcFilterEquiv (d := d) hn hk).injective (Subtype.ext heq)))
    (fun σ hσ ↦ ?_)
  let π := (desExcFilterEquiv (d := d) hn hk).symm ⟨σ, Finset.mem_filter.mp hσ⟩
  exact ⟨π.1, Finset.mem_filter.mpr π.2,
    congrArg Subtype.val (Equiv.apply_symm_apply (desExcFilterEquiv (d := d) hn hk) _)⟩

/-! ### Enumeration of Quasi-Stirling Permutations with $n$ Descents -/

/-- Exact enumeration of quasi-Stirling permutations on $\mathcal{M} = \{1^{k_1}, \dots, n^{k_n}\}$
($n \ge 1$, $k_i \ge 1$) having $n$ descents: there are $(K - n + 1)^{n - 1}$ such permutations,
where $K = \sum_{i=1}^n k_i$. -/
theorem card_filter_des_eq_n {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    ((quasiStirlingPerms (multisetOfCounts n k)).filter fun π ↦ des π = n).card =
      ((∑ i, k i) - n + 1) ^ (n - 1) := by
  have hcard_eq :
      ((quasiStirlingPerms (multisetOfCounts n k)).filter fun π ↦ des π = n).card =
        ((quasiStirlingPerms (lowerMultiset n ((∑ i, k i) - n + 1))).filter
          fun π ↦ des π = n).card := by
    refine Finset.card_bij
      (fun π hπ ↦ (bigPhiEquiv hn hk ⟨π, (Finset.mem_filter.mp hπ).1⟩).1)
      (fun π hπ ↦ Finset.mem_filter.mpr
        ⟨(bigPhiEquiv hn hk ⟨π, (Finset.mem_filter.mp hπ).1⟩).2,
          (des_bigPhiEquiv hn hk ⟨π, (Finset.mem_filter.mp hπ).1⟩).trans
            (Finset.mem_filter.mp hπ).2⟩)
      (fun π₁ hπ₁ π₂ hπ₂ heq ↦ congrArg Subtype.val
        ((bigPhiEquiv hn hk).injective (Subtype.ext heq)))
      (fun τ hτ ↦ ?_)
    let σ := (bigPhiEquiv hn hk).symm ⟨τ, (Finset.mem_filter.mp hτ).1⟩
    have hσ_app : bigPhiEquiv hn hk σ = ⟨τ, (Finset.mem_filter.mp hτ).1⟩ :=
      Equiv.apply_symm_apply _ _
    have hσ_des : des σ.1 = n := by
      rw [← des_bigPhiEquiv hn hk σ, hσ_app]
      exact (Finset.mem_filter.mp hτ).2
    exact ⟨σ.1, Finset.mem_filter.mpr ⟨σ.2, hσ_des⟩, congrArg Subtype.val hσ_app⟩
  rw [hcard_eq]
  exact card_filter_des_eq_lowerMultiset (one_le_sum_sub_add_one hk) hn

/-- Uniform multiplicity specialization: on $\mathcal{M} = \{1^c, 2^c, \dots, n^c\}$
($n \ge 1$, $c \ge 1$), the number of quasi-Stirling permutations with $n$ descents is
$((c - 1)n + 1)^{n - 1}$. -/
theorem card_filter_des_eq_n_uniform {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    ((quasiStirlingPerms (multisetOfCounts n fun _ ↦ c)).filter fun π ↦ des π = n).card =
      ((c - 1) * n + 1) ^ (n - 1) := by
  rw [card_filter_des_eq_n hn (fun _ ↦ hc)]
  have hsum : (∑ _i : Fin n, c) - n + 1 = (c - 1) * n + 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
  rw [hsum]

/-! ### Exponential Generating Function Formula for $\overline{Q}_{\mathcal{M}}(t, u, v)$ -/

/-- Exponential generating function identity for the trivariate quasi-Stirling polynomial on
$\mathcal{M} = \{1^{k_1}, \dots, n^{k_n}\}$ ($n \ge 1$, $k_i \ge 1$, $K = \sum_{i=1}^n k_i$):
$\overline{Q}_{\mathcal{M}}(t, u, v) =
\frac{n!}{K - n + 1} [z^n] (\widetilde{A}(t, u; z) - 1 + v)^{K - n + 1}$. -/
theorem quasiStirlingPoly_eq_factorial_div_mul_coeff {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) (t u v : R) :
    quasiStirlingPoly (multisetOfCounts n k) t u v =
      algebraMap ℚ R ((n.factorial : ℚ) / (((∑ i, k i) - n + 1 : ℕ) : ℚ)) *
        PowerSeries.coeff n ((tildeA t u - 1 + PowerSeries.C v) ^ ((∑ i, k i) - n + 1)) := by
  rw [quasiStirlingPoly_multisetOfCounts_eq hn hk t u v]
  exact quasiStirlingPoly_lowerMultiset_eq (one_le_sum_sub_add_one hk) hn t u v

/-- Formal multivariate polynomial generating function identity in `MvPolynomial (Fin 3) R`:
$\overline{Q}_{\mathcal{M}}(X_0, X_1, X_2) =
\frac{n!}{K - n + 1} [z^n] (\widetilde{A}(X_0, X_1; z) - 1 + X_2)^{K - n + 1}$. -/
theorem quasiStirlingMvPoly_eq_factorial_div_mul_coeff {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    quasiStirlingMvPoly (R := R) (multisetOfCounts n k) =
      algebraMap ℚ (MvPolynomial (Fin 3) R)
          ((n.factorial : ℚ) / (((∑ i, k i) - n + 1 : ℕ) : ℚ)) *
        PowerSeries.coeff n
          ((tildeA (MvPolynomial.X (R := R) 0) (MvPolynomial.X 1) - 1 +
            PowerSeries.C (MvPolynomial.X 2)) ^ ((∑ i, k i) - n + 1)) := by
  rw [quasiStirlingMvPoly_def]
  exact quasiStirlingPoly_eq_factorial_div_mul_coeff hn hk _ _ _

/-- Uniform multiplicity specialization on $\mathcal{M} = \{1^c, 2^c, \dots, n^c\}$
($n \ge 1$, $c \ge 1$):
$\overline{Q}_{\mathcal{M}}(t, u, v) =
\frac{n!}{(c - 1)n + 1} [z^n] (\widetilde{A}(t, u; z) - 1 + v)^{(c - 1)n + 1}$. -/
theorem quasiStirlingPoly_uniform_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (t u v : R) :
    quasiStirlingPoly (multisetOfCounts n fun _ ↦ c) t u v =
      algebraMap ℚ R ((n.factorial : ℚ) / ((((c - 1) * n + 1 : ℕ) : ℚ))) *
        PowerSeries.coeff n ((tildeA t u - 1 + PowerSeries.C v) ^ ((c - 1) * n + 1)) := by
  rw [quasiStirlingPoly_eq_factorial_div_mul_coeff hn (fun _ ↦ hc) t u v]
  have hsum : (∑ _i : Fin n, c) - n + 1 = (c - 1) * n + 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
  rw [hsum]

/-! ### Source-Discrepancy Witness & Intended-Domain Joint Non-Vacuity -/

/-- Counterexample showing that for $\mathcal{M} = \{1, 2^2\}$ ($n = 2$, $k = (1, 2)$), all
multiplicities are positive and the halting condition $\forall i \ge 2,\, k_i = 1$ fails, yet no
index $j \ge 2$ satisfies the strict inequality $k_j > 2$. -/
theorem psiFull_gt_two_counterexample :
    let k : Fin 2 → ℕ := ![1, 2]
    (∀ i, 1 ≤ k i) ∧ ¬ (∀ i : Fin 2, 1 ≤ i.val → k i = 1) ∧
      ¬ (∃ j : Fin 2, 1 ≤ j.val ∧ 2 < k j) := by
  decide

/-- Intended-domain joint non-vacuity and explicit benchmark at $n = 2, K = 4$: the two distinct
$2$-compositions $\sigma = (2, 2)$ and $\tau = (3, 1)$ of $4$ satisfy all hypotheses of the
composition invariance, descent-excedance, extremal descent, and generating function theorems, with
$\overline{Q}_{\{1^2, 2^2\}}(t, u, v) = \overline{Q}_{\{1^3, 2\}}(t, u, v) =
2 t^2 u^2 v + t u^2 v^2 + t^2 u v^2$ and $3 = (4 - 2 + 1)^{2 - 1}$ words of descent count $2$. -/
theorem mainResults_nonvacuity_two_four.{u} :
    ∃ (σ τ : Composition 4),
      σ.length = 2 ∧ τ.length = 2 ∧ σ ≠ τ ∧
      (∀ (R : Type u) [CommSemiring R] (t u v : R),
        quasiStirlingPoly (multisetOfComp σ) t u v = quasiStirlingPoly (multisetOfComp τ) t u v ∧
        quasiStirlingPoly (multisetOfComp σ) t u v =
          2 * t ^ 2 * u ^ 2 * v + t * u ^ 2 * v ^ 2 + t ^ 2 * u * v ^ 2) ∧
      ((quasiStirlingPerms (multisetOfComp σ)).filter fun π ↦ des π = 2).card = 3 ∧
      ((partialPerms 4 3).filter fun π ↦ exc π = 1).card = 3 := by
  let σ : Composition 4 := ⟨[2, 2], by decide, by decide⟩
  let τ : Composition 4 := ⟨[3, 1], by decide, by decide⟩
  have hσ_len : σ.length = 2 := rfl
  have hτ_len : τ.length = 2 := rfl
  have hne : σ ≠ τ := by intro h; have := congrArg Composition.blocks h; simp [σ, τ] at this
  have hMσ : multisetOfComp σ = ({1, 1, 2, 2} : Multiset ℕ) := by
    rw [multisetOfComp_def, multisetOfCounts_def]
    change ∑ i : Fin 2, Multiset.replicate ([2, 2].get i) (i.val + 1) = _
    rw [Fin.sum_univ_two]; rfl
  have hpoly : ∀ (R : Type u) [CommSemiring R] (t u v : R),
      quasiStirlingPoly (multisetOfComp σ) t u v =
        2 * t ^ 2 * u ^ 2 * v + t * u ^ 2 * v ^ 2 + t ^ 2 * u * v ^ 2 := by
    intro R _ t u v
    rw [quasiStirlingPoly_def, hMσ, quasiStirlingPerms_pair_two]
    have h1221 : des [1, 2, 2, 1] = 2 ∧ asc [1, 2, 2, 1] = 2 ∧ plat [1, 2, 2, 1] = 1 := by
      simp only [des_def, asc_def, plat_def, padded_def]; decide
    have h2112 : des [2, 1, 1, 2] = 2 ∧ asc [2, 1, 1, 2] = 2 ∧ plat [2, 1, 1, 2] = 1 := by
      simp only [des_def, asc_def, plat_def, padded_def]; decide
    have h1122 : des [1, 1, 2, 2] = 1 ∧ asc [1, 1, 2, 2] = 2 ∧ plat [1, 1, 2, 2] = 2 := by
      simp only [des_def, asc_def, plat_def, padded_def]; decide
    have h2211 : des [2, 2, 1, 1] = 2 ∧ asc [2, 2, 1, 1] = 1 ∧ plat [2, 2, 1, 1] = 2 := by
      simp only [des_def, asc_def, plat_def, padded_def]; decide
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      h1221.1, h1221.2.1, h1221.2.2, h2112.1, h2112.2.1, h2112.2.2,
      h1122.1, h1122.2.1, h1122.2.2, h2211.1, h2211.2.1, h2211.2.2]
    simp only [pow_one, two_mul, add_mul, add_assoc]
  have hcard_des : ((quasiStirlingPerms (multisetOfComp σ)).filter fun π ↦ des π = 2).card = 3 := by
    have h := card_filter_des_eq_n (n := σ.length) (by decide) (one_le_blocksFun σ)
    rw [sum_blocksFun_eq σ] at h
    simpa [multisetOfComp_def, hσ_len] using h
  have hcard_exc : ((partialPerms 4 3).filter fun π ↦ exc π = 1).card = 3 := by
    have h := card_filter_des_eq_card_filter_exc (n := σ.length) (d := 1) (by decide)
      (one_le_blocksFun σ)
    rw [sum_blocksFun_eq σ, ← multisetOfComp_def σ] at h
    simpa [hσ_len, hcard_des] using h.symm
  exact ⟨σ, τ, hσ_len, hτ_len, hne,
    fun R _ t u v ↦ ⟨quasiStirlingPoly_multisetOfComp_eq (by decide) hσ_len hτ_len t u v,
      hpoly R t u v⟩, hcard_des, hcard_exc⟩

/-- Intended-domain joint non-vacuity on asymmetric $3$-compositions of $5$:
$\sigma = (1, 2, 2)$ ($\mathcal{M}^\sigma = \{1, 2^2, 3^2\}$) and $\tau = (2, 1, 2)$
($\mathcal{M}^\tau = \{1^2, 2, 3^2\}$) jointly inhabit all main theorems with
$(5 - 3 + 1)^{3 - 1} = 9$ words of descent count $3$. -/
theorem mainResults_nonvacuity_three_five :
    ∃ (σ τ : Composition 5),
      σ.length = 3 ∧ τ.length = 3 ∧ σ ≠ τ ∧
      Nonempty ({ π // π ∈ quasiStirlingPerms (multisetOfComp σ) } ≃
        { π // π ∈ quasiStirlingPerms (multisetOfComp τ) }) ∧
      ((quasiStirlingPerms (multisetOfComp σ)).filter fun π ↦ des π = 3).card = 9 ∧
      ((partialPerms 5 3).filter fun π ↦ exc π = 2).card = 9 := by
  let σ : Composition 5 := ⟨[1, 2, 2], by decide, by decide⟩
  let τ : Composition 5 := ⟨[2, 1, 2], by decide, by decide⟩
  have hσ_len : σ.length = 3 := rfl
  have hτ_len : τ.length = 3 := rfl
  have hne : σ ≠ τ := by intro h; have := congrArg Composition.blocks h; simp [σ, τ] at this
  have hcard_des : ((quasiStirlingPerms (multisetOfComp σ)).filter fun π ↦ des π = 3).card = 9 := by
    have h := card_filter_des_eq_n (n := σ.length) (by decide) (one_le_blocksFun σ)
    rw [sum_blocksFun_eq σ] at h
    simpa [multisetOfComp_def, hσ_len] using h
  have hcard_exc : ((partialPerms 5 3).filter fun π ↦ exc π = 2).card = 9 := by
    have h := card_filter_des_eq_card_filter_exc (n := σ.length) (d := 2) (by decide)
      (one_le_blocksFun σ)
    rw [sum_blocksFun_eq σ, ← multisetOfComp_def σ] at h
    simpa [hσ_len, hcard_des] using h.symm
  exact ⟨σ, τ, hσ_len, hτ_len, hne, ⟨compBijection (by decide) hσ_len hτ_len⟩, hcard_des, hcard_exc⟩

end Papers.arxiv_2106_04348
