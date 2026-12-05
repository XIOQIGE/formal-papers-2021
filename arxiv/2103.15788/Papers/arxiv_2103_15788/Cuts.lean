module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kübra Tanınmış, Markus Sinnl, "A branch-and-cut algorithm for submodular interdiction games",
arXiv:2103.15788, https://arxiv.org/abs/2103.15788 (DOI: 10.1287/ijoc.2022.1196). Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2103_15788.Preliminaries

import Mathlib.Tactic.Linarith

/-!
# Submodular Interdiction Cuts: Basic, Improved, Lifted, and Alternative Cuts

This module formalizes the family of submodular interdiction cuts (SICs), their validity,
single-level reformulation equivalences, dominance relations, and lifting/alternative extensions
for monotone submodular interdiction games on a finite ground set `N`:

* **Cut right-hand sides**: `basicSICRhs`, `improvedSICRhs`, `liftedSICRhs`, `specialLiftedSICRhs`,
  `liftedBasicSICRhs`, `alternativeSICRhs`, and `alternativeBasicSICRhs`, together with the
  item-exchange monotonicity hypothesis `LiftingExchangeCond`.
* **Basic SIC and single-level reformulation**: validity of the basic SIC
  (`basicSIC_le_followerValue`, `basicSIC_valid`), exact single-level feasibility equivalence
  (`isSingleLevelFeasible_iff_forall_basicSIC`), and optimal-value equivalence
  (`isLeast_basicSIC_iff`), with explicit nonemptiness of follower feasible sets for every
  leader-feasible strategy (satisfied e.g. when `∀ l, 0 ≤ Q l`).
* **Improved SIC**: validity of the ordering-based improved SIC (`improvedSIC_le_followerValue`,
  `improvedSIC_valid`, holding without requiring injectivity of `σ`) and its dominance over the
  basic SIC (`improvedSIC_dominates_basicSIC`, for injective `σ`).
* **Lifted SIC and special cases**: validity of the lifted SIC (`liftedSIC_le_followerValue`,
  `liftedSIC_valid`) under explicit injectivity of `σ`, `a`, and `b`, pairwise weight-dominance,
  and the prefix-exchange hypothesis `LiftingExchangeCond`; dominance under nonnegative lifting
  coefficients (`liftedSIC_dominates_improvedSIC_of_nonneg`); sufficiency of
  `marginalReturn z (a k) {b k} = 0` for the exchange condition and simplified lifted cut
  (`liftingExchangeCond_of_marginalReturn_singleton_eq_zero`, `specialLiftedSIC_valid`,
  `specialLiftedSIC_dominates_improvedSIC`); and the lifted basic SIC (`liftedBasicSIC_valid`,
  `liftedSIC_dominates_liftedBasicSIC`).
* **Alternative SIC**: validity of the availability-based alternative SIC
  (`alternativeSIC_le_followerValue`, `alternativeSIC_valid`, holding without requiring injectivity
  of `σ` or `b`) and its basic-cut variant (`alternativeBasicSIC_valid`,
  `alternativeSIC_dominates_alternativeBasicSIC`).

## Main declarations

* `Papers.arxiv_2103_15788.basicSICRhs`,
  `Papers.arxiv_2103_15788.improvedSICRhs`,
  `Papers.arxiv_2103_15788.LiftingExchangeCond`,
  `Papers.arxiv_2103_15788.liftedSICRhs`,
  `Papers.arxiv_2103_15788.specialLiftedSICRhs`,
  `Papers.arxiv_2103_15788.liftedBasicSICRhs`,
  `Papers.arxiv_2103_15788.alternativeSICRhs`,
  `Papers.arxiv_2103_15788.alternativeBasicSICRhs`: cut right-hand side definitions and
  the lifting exchange condition.
* `Papers.arxiv_2103_15788.basicSIC_le_followerValue`,
  `Papers.arxiv_2103_15788.basicSIC_valid`,
  `Papers.arxiv_2103_15788.isSingleLevelFeasible_iff_forall_basicSIC`,
  `Papers.arxiv_2103_15788.isLeast_basicSIC_iff`: basic SIC validity and single-level
  reformulation equivalence.
* `Papers.arxiv_2103_15788.improvedSIC_le_followerValue`,
  `Papers.arxiv_2103_15788.improvedSIC_valid`,
  `Papers.arxiv_2103_15788.improvedSIC_dominates_basicSIC`: improved SIC validity and
  dominance over the basic SIC.
* `Papers.arxiv_2103_15788.liftedSIC_le_followerValue`,
  `Papers.arxiv_2103_15788.liftedSIC_valid`,
  `Papers.arxiv_2103_15788.liftedSIC_dominates_improvedSIC_of_nonneg`,
  `Papers.arxiv_2103_15788.liftingExchangeCond_of_marginalReturn_singleton_eq_zero`,
  `Papers.arxiv_2103_15788.specialLiftedSIC_valid`,
  `Papers.arxiv_2103_15788.specialLiftedSIC_dominates_improvedSIC`,
  `Papers.arxiv_2103_15788.liftedBasicSIC_valid`,
  `Papers.arxiv_2103_15788.liftedSIC_dominates_liftedBasicSIC`: lifted SIC validity,
  special case, lifted basic SIC, and dominance results.
* `Papers.arxiv_2103_15788.alternativeSIC_le_followerValue`,
  `Papers.arxiv_2103_15788.alternativeSIC_valid`,
  `Papers.arxiv_2103_15788.alternativeBasicSIC_valid`,
  `Papers.arxiv_2103_15788.alternativeSIC_dominates_alternativeBasicSIC`: alternative
  SIC validity and dominance over the alternative basic SIC.

## Source correspondence

Formalizes Section 2.2 (``) and Section 3 (``) of
Tanınmış and Sinnl (arXiv:2103.15788):

* ``, ``: `basicSICRhs`, `basicSIC_le_followerValue`,
  `basicSIC_valid`, `isSingleLevelFeasible_iff_forall_basicSIC`, `isLeast_basicSIC_iff`.
* ``, ``: `improvedSICRhs`,
  `improvedSIC_le_followerValue`, `improvedSIC_valid`, `improvedSIC_dominates_basicSIC`.
* ``, ``: `LiftingExchangeCond`, `liftedSICRhs`,
  `liftedSIC_le_followerValue`, `liftedSIC_valid`.
* ``: `liftedSIC_dominates_improvedSIC_of_nonneg`.
* ``, ``: `specialLiftedSICRhs`,
  `liftingExchangeCond_of_marginalReturn_singleton_eq_zero`, `specialLiftedSIC_valid`,
  `specialLiftedSIC_dominates_improvedSIC`.
* Section 3 (lifted basic SIC remark): `liftedBasicSICRhs`, `liftedBasicSIC_valid`,
  `liftedSIC_dominates_liftedBasicSIC`.
* ``, `` and basic-cut discussion: `alternativeSICRhs`,
  `alternativeBasicSICRhs`, `alternativeSIC_le_followerValue`, `alternativeSIC_valid`,
  `alternativeBasicSIC_valid`, `alternativeSIC_dominates_alternativeBasicSIC`.

## Formalization Notes

* **Statement discrepancy in condition `(ii)` of ``**: In the preprint,
  condition `(ii)` quantifies over subsets `U` satisfying `(S \ A) ∪ {a_k} ⊆ U ⊆ (S ∪ B) \ {b_k}`
  and `i ∈ S \ (U ∪ {b_k})`. However, the final step of the proof (``)
  applies condition `(ii)` to strict prefixes `S''_{(t)}` of the ordered set `S''`, which need
  not contain `S \ A` (this also matches the first illustrative example in Section 3, where
  `S = {1, 2}`, `A = {1}`, `B = {3}`, and the authors check `U = {1}` and `i = 2 ∈ S \ A`, even
  though `2 ∉ {1}`). Dropping the lower bound `S \ A ⊆ U` and requiring only `a_k ∈ U`,
  `b_k ∉ U`, `U ⊆ S ∪ B`, and `i ∈ S \ U` (recorded in `LiftingExchangeCond`) makes both the
  prefix-exchange argument and the proof of `` valid, and remains implied by
  the special-case condition `marginalReturn z (a k) {b k} = 0` of ``.
* **Index typo in ``**: In the proof of ``,
  equation `` and the following display write `(1 - x_k)` instead
  of `(1 - x_{b_k})`; the formalization uses `1 - x (b k)` as stated in ``.
-/

public section

namespace Papers.arxiv_2103_15788

/-! ### Cut right-hand side definitions and exchange condition -/

section CutDefinitions

variable {N : Type*} [DecidableEq N]

/-- Right-hand side of the basic submodular interdiction cut (SIC) for follower solution `S`
evaluated at interdiction vector `x`: `z S - ∑ i ∈ S, marginalReturn z i ∅ * x i`. -/
def basicSICRhs (z : Finset N → ℝ) (S : Finset N) (x : N → ℝ) : ℝ :=
  z S - ∑ i ∈ S, marginalReturn z i ∅ * x i

/-- Definitional formula for `basicSICRhs`. -/
theorem basicSICRhs_def (z : Finset N → ℝ) (S : Finset N) (x : N → ℝ) :
    basicSICRhs z S x = z S - ∑ i ∈ S, marginalReturn z i ∅ * x i := by rfl

@[simp] theorem basicSICRhs_empty (z : Finset N → ℝ) (x : N → ℝ) :
    basicSICRhs z ∅ x = z ∅ := by
  simp [basicSICRhs_def]

@[simp] theorem basicSICRhs_zero (z : Finset N → ℝ) (S : Finset N) :
    basicSICRhs z S 0 = z S := by
  simp [basicSICRhs_def]

/-- Right-hand side of the improved submodular interdiction cut (SIC) for an ordered follower
solution `σ : Fin T → N` evaluated at `x`:
`z (Finset.univ.image σ) - ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t)`. -/
def improvedSICRhs {T : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) (x : N → ℝ) : ℝ :=
  z (Finset.univ.image σ) - ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t)

/-- Definitional formula for `improvedSICRhs`. -/
theorem improvedSICRhs_def {T : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) (x : N → ℝ) :
    improvedSICRhs z σ x =
      z (Finset.univ.image σ) -
        ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t) := by rfl

@[simp] theorem improvedSICRhs_zero {T : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) :
    improvedSICRhs z σ 0 = z (Finset.univ.image σ) := by
  simp [improvedSICRhs_def]

/-- Pairwise item-exchange monotonicity condition for lifting an SIC using replacement pairs
`(a k, b k)`: for every `k : Fin K`, every subset `U ⊆ S ∪ Finset.univ.image b` containing `a k`
and excluding `b k`, and every item `i ∈ S \ U`, replacing `a k` by `b k` in `U` does not increase
the marginal return of `i`. -/
def LiftingExchangeCond {K : ℕ} (z : Finset N → ℝ) (S : Finset N) (a b : Fin K → N) : Prop :=
  ∀ k : Fin K, ∀ U : Finset N, a k ∈ U → b k ∉ U → U ⊆ S ∪ Finset.univ.image b →
    ∀ i ∈ S \ U, marginalReturn z i (insert (b k) (U.erase (a k))) ≤ marginalReturn z i U

/-- Definitional equality for `LiftingExchangeCond`. -/
theorem liftingExchangeCond_def {K : ℕ} (z : Finset N → ℝ) (S : Finset N) (a b : Fin K → N) :
    LiftingExchangeCond z S a b =
      (∀ k : Fin K, ∀ U : Finset N, a k ∈ U → b k ∉ U → U ⊆ S ∪ Finset.univ.image b →
        ∀ i ∈ S \ U, marginalReturn z i (insert (b k) (U.erase (a k))) ≤ marginalReturn z i U) := by
  rfl

@[simp] theorem liftingExchangeCond_iff {K : ℕ} {z : Finset N → ℝ} {S : Finset N}
    {a b : Fin K → N} :
    LiftingExchangeCond z S a b ↔
      ∀ k : Fin K, ∀ U : Finset N, a k ∈ U → b k ∉ U → U ⊆ S ∪ Finset.univ.image b →
        ∀ i ∈ S \ U, marginalReturn z i (insert (b k) (U.erase (a k))) ≤ marginalReturn z i U :=
  Iff.rfl

/-- Right-hand side of the lifted improved submodular interdiction cut for ordering `σ : Fin T → N`
and replacement sequences `a, b : Fin K → N` evaluated at `x`. -/
def liftedSICRhs {T K : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) (a b : Fin K → N) (x : N → ℝ) : ℝ :=
  improvedSICRhs z σ x +
    ∑ k : Fin K,
      (marginalReturn z (b k) (Finset.univ.image σ ∪ orderedPrefix b k) -
        marginalReturn z (a k) (insert (b k) ((Finset.univ.image σ).erase (a k)))) * (1 - x (b k))

/-- Definitional formula for `liftedSICRhs`. -/
theorem liftedSICRhs_def {T K : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) (a b : Fin K → N)
    (x : N → ℝ) :
    liftedSICRhs z σ a b x =
      improvedSICRhs z σ x +
        ∑ k : Fin K,
          (marginalReturn z (b k) (Finset.univ.image σ ∪ orderedPrefix b k) -
            marginalReturn z (a k) (insert (b k) ((Finset.univ.image σ).erase (a k)))) *
            (1 - x (b k)) := by rfl

@[simp] theorem liftedSICRhs_eq_improvedSICRhs_of_forall_eq_one {T K : ℕ} (z : Finset N → ℝ)
    (σ : Fin T → N) (a b : Fin K → N) {x : N → ℝ} (hb : ∀ k : Fin K, x (b k) = 1) :
    liftedSICRhs z σ a b x = improvedSICRhs z σ x := by
  simp [liftedSICRhs_def, hb]

/-- Right-hand side of the special-case lifted improved SIC (when each replaced item has zero
marginal return given its replacement, `marginalReturn z (a k) {b k} = 0`). -/
def specialLiftedSICRhs {T K : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) (b : Fin K → N)
    (x : N → ℝ) : ℝ :=
  improvedSICRhs z σ x +
    ∑ k : Fin K, marginalReturn z (b k) (Finset.univ.image σ ∪ orderedPrefix b k) * (1 - x (b k))

/-- Definitional formula for `specialLiftedSICRhs`. -/
theorem specialLiftedSICRhs_def {T K : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) (b : Fin K → N)
    (x : N → ℝ) :
    specialLiftedSICRhs z σ b x =
      improvedSICRhs z σ x +
        ∑ k : Fin K,
          marginalReturn z (b k) (Finset.univ.image σ ∪ orderedPrefix b k) * (1 - x (b k)) := by
  rfl

@[simp] theorem specialLiftedSICRhs_eq_improvedSICRhs_of_forall_eq_one {T K : ℕ}
    (z : Finset N → ℝ) (σ : Fin T → N) (b : Fin K → N) {x : N → ℝ}
    (hb : ∀ k : Fin K, x (b k) = 1) :
    specialLiftedSICRhs z σ b x = improvedSICRhs z σ x := by
  simp [specialLiftedSICRhs_def, hb]

/-- Right-hand side of the lifted basic submodular interdiction cut for follower solution `S`
and replacement sequences `a, b : Fin K → N` evaluated at `x`. -/
def liftedBasicSICRhs {K : ℕ} (z : Finset N → ℝ) (S : Finset N) (a b : Fin K → N) (x : N → ℝ) :
    ℝ :=
  basicSICRhs z S x +
    ∑ k : Fin K,
      (marginalReturn z (b k) (S ∪ orderedPrefix b k) -
        marginalReturn z (a k) (insert (b k) (S.erase (a k)))) * (1 - x (b k))

/-- Definitional formula for `liftedBasicSICRhs`. -/
theorem liftedBasicSICRhs_def {K : ℕ} (z : Finset N → ℝ) (S : Finset N) (a b : Fin K → N)
    (x : N → ℝ) :
    liftedBasicSICRhs z S a b x =
      basicSICRhs z S x +
        ∑ k : Fin K,
          (marginalReturn z (b k) (S ∪ orderedPrefix b k) -
            marginalReturn z (a k) (insert (b k) (S.erase (a k)))) * (1 - x (b k)) := by rfl

@[simp] theorem liftedBasicSICRhs_eq_basicSICRhs_of_forall_eq_one {K : ℕ} (z : Finset N → ℝ)
    (S : Finset N) (a b : Fin K → N) {x : N → ℝ} (hb : ∀ k : Fin K, x (b k) = 1) :
    liftedBasicSICRhs z S a b x = basicSICRhs z S x := by
  simp [liftedBasicSICRhs_def, hb]

/-- Right-hand side of the availability-based alternative improved submodular interdiction cut for
ordering `σ : Fin T → N` and replacement sequences `a, b : Fin K → N` evaluated at `x`. -/
def alternativeSICRhs {T K : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) (a b : Fin K → N)
    (x : N → ℝ) : ℝ :=
  improvedSICRhs z σ x +
    ∑ k : Fin K,
      marginalReturn z (b k) ((Finset.univ.image σ ∪ orderedPrefix b k).erase (a k)) *
        (x (a k) - x (b k))

/-- Definitional formula for `alternativeSICRhs`. -/
theorem alternativeSICRhs_def {T K : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) (a b : Fin K → N)
    (x : N → ℝ) :
    alternativeSICRhs z σ a b x =
      improvedSICRhs z σ x +
        ∑ k : Fin K,
          marginalReturn z (b k) ((Finset.univ.image σ ∪ orderedPrefix b k).erase (a k)) *
            (x (a k) - x (b k)) := by rfl

@[simp] theorem alternativeSICRhs_zero {T K : ℕ} (z : Finset N → ℝ) (σ : Fin T → N)
    (a b : Fin K → N) :
    alternativeSICRhs z σ a b 0 = z (Finset.univ.image σ) := by
  simp [alternativeSICRhs_def]

/-- Right-hand side of the availability-based alternative basic submodular interdiction cut for
follower solution `S` and replacement sequences `a, b : Fin K → N` evaluated at `x`. -/
def alternativeBasicSICRhs {K : ℕ} (z : Finset N → ℝ) (S : Finset N) (a b : Fin K → N)
    (x : N → ℝ) : ℝ :=
  basicSICRhs z S x +
    ∑ k : Fin K,
      marginalReturn z (b k) ((S ∪ orderedPrefix b k).erase (a k)) * (x (a k) - x (b k))

/-- Definitional formula for `alternativeBasicSICRhs`. -/
theorem alternativeBasicSICRhs_def {K : ℕ} (z : Finset N → ℝ) (S : Finset N) (a b : Fin K → N)
    (x : N → ℝ) :
    alternativeBasicSICRhs z S a b x =
      basicSICRhs z S x +
        ∑ k : Fin K,
          marginalReturn z (b k) ((S ∪ orderedPrefix b k).erase (a k)) * (x (a k) - x (b k)) := by
  rfl

@[simp] theorem alternativeBasicSICRhs_zero {K : ℕ} (z : Finset N → ℝ) (S : Finset N)
    (a b : Fin K → N) :
    alternativeBasicSICRhs z S a b 0 = z S := by
  simp [alternativeBasicSICRhs_def]

end CutDefinitions

/-! ### Basic submodular interdiction cut and single-level reformulation -/

section BasicSIC

variable {ι M N : Type*} [Fintype N] [DecidableEq N]

/-- For a monotone submodular function `z`, nonnegative knapsack weights `c`, a knapsack-feasible
set `S`, and any binary interdiction vector `x`, the basic SIC right-hand side lower-bounds
`followerValue z c Q x`. -/
theorem basicSIC_le_followerValue {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} (hc : ∀ l i, 0 ≤ c l i)
    {S : Finset N} (hS : IsKnapsackFeasible c Q S) {x : N → ℝ} (hx : IsBinaryVec x) :
    basicSICRhs z S x ≤ followerValue z c Q x := by
  let S' : Finset N := S \ interdictedSet x
  have hS'feas : IsFollowerFeasible c Q x S' := isFollowerFeasible_sdiff_interdictedSet hS hc x
  have hphi : z S' ≤ followerValue z c Q x := le_followerValue hS'feas
  have hnem : z S ≤ z S' + ∑ i ∈ S \ S', marginalReturn z i S' :=
    submodular_le_add_sum_marginalReturn hmono hsub S' S
  have hsdiff : S \ S' = S ∩ interdictedSet x := by
    ext i
    simp [S']
  have hsum_le :
      ∑ i ∈ S \ S', marginalReturn z i S' ≤ ∑ i ∈ S, marginalReturn z i ∅ * x i := by
    rw [hsdiff, IsBinaryVec.sum_mul_eq_sum_inter_interdictedSet hx]
    exact Finset.sum_le_sum fun i _ ↦
      marginalReturn_le_of_subset_of_monotone hmono hsub (Finset.empty_subset S') i
  rw [basicSICRhs_def]
  linarith

/-- Validity of the basic submodular interdiction cut: every single-level feasible solution `(w, x)`
satisfies `basicSICRhs z S x ≤ w` for every knapsack-feasible follower solution `S`. -/
theorem basicSIC_valid {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) {S : Finset N} (hS : IsKnapsackFeasible c Q S) {w : ℝ} {x : N → ℝ}
    (hfeas : IsSingleLevelFeasible z c Q A b w x) :
    basicSICRhs z S x ≤ w :=
  (basicSIC_le_followerValue hmono hsub hc hS hfeas.isLeaderFeasible.isBinaryVec).trans
    hfeas.followerValue_le

/-- Exact single-level reformulation via basic SICs: assuming nonempty follower feasible sets for
every leader-feasible strategy, `(w, x)` is single-level feasible if and only if `x` is
leader-feasible and satisfies the basic SIC for every knapsack-feasible follower solution `S`. -/
theorem isSingleLevelFeasible_iff_forall_basicSIC {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i)
    (hne : ∀ x, IsLeaderFeasible A b x → (followerFeasibleFinset c Q x).Nonempty)
    {w : ℝ} {x : N → ℝ} :
    IsSingleLevelFeasible z c Q A b w x ↔
      IsLeaderFeasible A b x ∧ ∀ S, IsKnapsackFeasible c Q S → basicSICRhs z S x ≤ w := by
  have hM : ∀ x, IsLeaderFeasible A b x → ∀ S, IsKnapsackFeasible c Q S →
      z S - ∑ i ∈ S, marginalReturn z i ∅ * x i ≤ followerValue z c Q x := by
    intro x hx S hS
    simpa only [basicSICRhs_def] using basicSIC_le_followerValue hmono hsub hc hS hx.isBinaryVec
  simpa only [basicSICRhs_def] using isSingleLevelFeasible_iff_forall_bigM hne hM

/-- Optimal-value equivalence between the basic-SIC single-level formulation and the bilevel
min-max submodular interdiction game. -/
theorem isLeast_basicSIC_iff {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i)
    (hne : ∀ x, IsLeaderFeasible A b x → (followerFeasibleFinset c Q x).Nonempty)
    {v : ℝ} :
    IsLeast {w | ∃ x, IsLeaderFeasible A b x ∧
        ∀ S, IsKnapsackFeasible c Q S → basicSICRhs z S x ≤ w} v ↔
      IsLeast (followerValue z c Q '' {x | IsLeaderFeasible A b x}) v := by
  have hM : ∀ x, IsLeaderFeasible A b x → ∀ S, IsKnapsackFeasible c Q S →
      z S - ∑ i ∈ S, marginalReturn z i ∅ * x i ≤ followerValue z c Q x := by
    intro x hx S hS
    simpa only [basicSICRhs_def] using basicSIC_le_followerValue hmono hsub hc hS hx.isBinaryVec
  simpa only [basicSICRhs_def] using isLeast_bigM_iff hne hM

end BasicSIC

/-! ### Improved submodular interdiction cut -/

section ImprovedSIC

variable {ι M N : Type*} [Fintype N] [DecidableEq N]

/-- For a monotone submodular function `z`, nonnegative knapsack weights `c`, an ordering
`σ : Fin T → N` whose image is knapsack-feasible, and any binary interdiction vector `x`, the
improved SIC right-hand side lower-bounds `followerValue z c Q x`. -/
theorem improvedSIC_le_followerValue {T : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} (hc : ∀ l i, 0 ≤ c l i)
    {σ : Fin T → N} (hS : IsKnapsackFeasible c Q (Finset.univ.image σ))
    {x : N → ℝ} (hx : IsBinaryVec x) :
    improvedSICRhs z σ x ≤ followerValue z c Q x := by
  have hfeas : IsFollowerFeasible c Q x (Finset.univ.image σ \ interdictedSet x) :=
    isFollowerFeasible_sdiff_interdictedSet hS hc x
  rw [improvedSICRhs_def]
  exact (submodular_sdiff_ge_orderedPrefix hmono hsub σ hx).trans (le_followerValue hfeas)

/-- Validity of the improved submodular interdiction cut: every single-level feasible solution
`(w, x)` satisfies `improvedSICRhs z σ x ≤ w` whenever `Finset.univ.image σ` is
knapsack-feasible. -/
theorem improvedSIC_valid {T : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) {σ : Fin T → N} (hS : IsKnapsackFeasible c Q (Finset.univ.image σ))
    {w : ℝ} {x : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A b w x) :
    improvedSICRhs z σ x ≤ w :=
  (improvedSIC_le_followerValue hmono hsub hc hS hfeas.isLeaderFeasible.isBinaryVec).trans
    hfeas.followerValue_le

end ImprovedSIC

section ImprovedSICDominance

variable {N : Type*} [DecidableEq N]

/-- Dominance of the improved SIC over the basic SIC: for any injective ordering `σ : Fin T → N`,
monotone submodular `z`, and nonnegative vector `x`,
`basicSICRhs z (Finset.univ.image σ) x ≤ improvedSICRhs z σ x`. -/
theorem improvedSIC_dominates_basicSIC {T : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {σ : Fin T → N} (hσ : Function.Injective σ)
    {x : N → ℝ} (hx : ∀ i, 0 ≤ x i) :
    basicSICRhs z (Finset.univ.image σ) x ≤ improvedSICRhs z σ x := by
  rw [basicSICRhs_def, improvedSICRhs_def, Finset.sum_image (fun _ _ _ _ h ↦ hσ h)]
  have hsum :
      ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t) ≤
        ∑ t : Fin T, marginalReturn z (σ t) ∅ * x (σ t) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (marginalReturn_le_of_subset_of_monotone hmono hsub (Finset.empty_subset _) (σ t))
      (hx (σ t))
  linarith

end ImprovedSICDominance

/-! ### Lifted submodular interdiction cut and special cases -/

section LiftedSICHelpers

variable {ι N : Type*} [DecidableEq N]

/-- Replacing an indexed family of distinct elements `a k ∈ S` by distinct elements `b k ∉ S`
with componentwise smaller weights preserves knapsack feasibility. -/
private lemma isKnapsackFeasible_exchange_subset {K : ℕ} {c : ι → N → ℝ} {Q : ι → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) {S : Finset N} (hS : IsKnapsackFeasible c Q S)
    {a b : Fin K → N} (ha_inj : Function.Injective a)
    (haS : ∀ k, a k ∈ S) (hbS : ∀ k, b k ∉ S) (hcost : ∀ k l, c l (b k) ≤ c l (a k))
    (J : Finset (Fin K)) :
    IsKnapsackFeasible c Q ((S \ J.image a) ∪ J.image b) := by
  induction J using Finset.induction_on with
  | empty => simpa using hS
  | @insert k J' hk ih =>
    have hak_mem : a k ∈ (S \ J'.image a) ∪ J'.image b := by
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haS k, ?_⟩)
      simp only [Finset.mem_image, not_exists, not_and]
      intro j hj hEq
      exact hk (ha_inj hEq ▸ hj)
    have hstep :
        insert (b k) (((S \ J'.image a) ∪ J'.image b).erase (a k)) =
          (S \ (insert k J').image a) ∪ (insert k J').image b := by
      ext y
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_image]
      constructor
      · rintro (rfl | ⟨hne, (⟨hyS, hyA⟩ | ⟨j, hj, rfl⟩)⟩)
        · exact Or.inr ⟨k, Or.inl rfl, rfl⟩
        · refine Or.inl ⟨hyS, ?_⟩
          rintro ⟨j, rfl | hj, rfl⟩
          · exact hne rfl
          · exact hyA ⟨j, hj, rfl⟩
        · exact Or.inr ⟨j, Or.inr hj, rfl⟩
      · rintro (⟨hyS, hyA⟩ | ⟨j, rfl | hj, rfl⟩)
        · refine Or.inr ⟨?_, Or.inl ⟨hyS, ?_⟩⟩
          · intro hEq
            exact hyA ⟨k, Or.inl rfl, hEq.symm⟩
          · rintro ⟨j, hj, rfl⟩
            exact hyA ⟨j, Or.inr hj, rfl⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, Or.inr ⟨j, hj, rfl⟩⟩
          intro hEq
          exact hbS j (hEq.symm ▸ haS k)
    rw [← hstep]
    exact ih.insert_erase_of_le hc hak_mem (hcost k)

/-- Applying `LiftingExchangeCond` successively over any finite set of replacement pairs `J`
whose `a`-images lie in `V` and whose `b`-images are disjoint from `V` cannot increase the
marginal return of an element `i ∈ S \ V`. -/
private lemma marginalReturn_exchange_subset_le {K : ℕ} {z : Finset N → ℝ} {S : Finset N}
    {a b : Fin K → N} (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (haS : ∀ k, a k ∈ S) (hbS : ∀ k, b k ∉ S) (hexch : LiftingExchangeCond z S a b)
    {V : Finset N} (hVS : V ⊆ S) (J : Finset (Fin K)) (hJV : ∀ k ∈ J, a k ∈ V)
    {i : N} (hiS : i ∈ S) (hiV : i ∉ V) :
    marginalReturn z i ((V \ J.image a) ∪ J.image b) ≤ marginalReturn z i V := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert k J' hk ih =>
    let U : Finset N := (V \ J'.image a) ∪ J'.image b
    have hJ'V : ∀ j ∈ J', a j ∈ V := fun j hj ↦ hJV j (Finset.mem_insert_of_mem hj)
    have hakU : a k ∈ U := by
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hJV k (Finset.mem_insert_self _ _), ?_⟩)
      simp only [Finset.mem_image, not_exists, not_and]
      intro j hj hEq
      exact hk (ha_inj hEq ▸ hj)
    have hbkU : b k ∉ U := by
      simp only [U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, not_or, not_and,
        not_exists]
      refine ⟨fun hmem _ ↦ hbS k (hVS hmem), fun j hj hEq ↦ hk (hb_inj hEq ▸ hj)⟩
    have hUsub : U ⊆ S ∪ Finset.univ.image b := by
      intro y hy
      simp only [U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at hy
      rcases hy with ⟨hyV, _⟩ | ⟨j, _, rfl⟩
      · exact Finset.mem_union_left _ (hVS hyV)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have hiU : i ∈ S \ U := by
      refine Finset.mem_sdiff.mpr ⟨hiS, ?_⟩
      simp only [U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, not_or, not_and,
        not_exists]
      exact ⟨fun hmem _ ↦ hiV hmem, fun j _ hEq ↦ hbS j (hEq ▸ hiS)⟩
    have hstepEq :
        insert (b k) (U.erase (a k)) = (V \ (insert k J').image a) ∪ (insert k J').image b := by
      ext y
      simp only [U, Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_image]
      constructor
      · rintro (rfl | ⟨hne, (⟨hyV, hyA⟩ | ⟨j, hj, rfl⟩)⟩)
        · exact Or.inr ⟨k, Or.inl rfl, rfl⟩
        · refine Or.inl ⟨hyV, ?_⟩
          rintro ⟨j, rfl | hj, rfl⟩
          · exact hne rfl
          · exact hyA ⟨j, hj, rfl⟩
        · exact Or.inr ⟨j, Or.inr hj, rfl⟩
      · rintro (⟨hyV, hyA⟩ | ⟨j, rfl | hj, rfl⟩)
        · refine Or.inr ⟨?_, Or.inl ⟨hyV, ?_⟩⟩
          · intro hEq
            exact hyA ⟨k, Or.inl rfl, hEq.symm⟩
          · rintro ⟨j, hj, rfl⟩
            exact hyA ⟨j, Or.inr hj, rfl⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, Or.inr ⟨j, hj, rfl⟩⟩
          intro hEq
          exact hbS j (hEq.symm ▸ haS k)
    have hstep := hexch k U hakU hbkU hUsub i hiU
    rw [hstepEq] at hstep
    exact hstep.trans (ih hJ'V)

private lemma filter_lt_succ_of_mem {K m : ℕ} (J : Finset (Fin K)) (hm : m < K)
    (hmem : (⟨m, hm⟩ : Fin K) ∈ J) :
    J.filter (fun k : Fin K ↦ k.val < m + 1) =
      insert ⟨m, hm⟩ (J.filter (fun k : Fin K ↦ k.val < m)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
  constructor
  · rintro ⟨hkJ, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | hEq
    · exact Or.inr ⟨hkJ, hlt'⟩
    · exact Or.inl hEq
  · rintro (hEq | ⟨hkJ, hlt⟩)
    · refine ⟨?_, by omega⟩
      have hkEq : k = ⟨m, hm⟩ := Fin.ext hEq
      rwa [hkEq]
    · exact ⟨hkJ, Nat.lt_succ_of_lt hlt⟩

private lemma filter_lt_succ_of_notMem {K m : ℕ} (J : Finset (Fin K)) (hm : m < K)
    (hmem : (⟨m, hm⟩ : Fin K) ∉ J) :
    J.filter (fun k : Fin K ↦ k.val < m + 1) = J.filter (fun k : Fin K ↦ k.val < m) := by
  ext k
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hkJ, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | hEq
    · exact ⟨hkJ, hlt'⟩
    · exfalso
      have hkEq : k = ⟨m, hm⟩ := Fin.ext hEq
      exact hmem (hkEq ▸ hkJ)
  · rintro ⟨hkJ, hlt⟩
    exact ⟨hkJ, Nat.lt_succ_of_lt hlt⟩

private lemma lifted_intermediate_telescope {K : ℕ} (z : Finset N → ℝ) {S : Finset N}
    {a : Fin K → N} (b : Fin K → N) (ha_inj : Function.Injective a) (haS : ∀ k, a k ∈ S)
    (J : Finset (Fin K)) :
    let Jlt : ℕ → Finset (Fin K) := fun m ↦ J.filter (fun k : Fin K ↦ k.val < m)
    let U : ℕ → Finset N := fun m ↦ (S \ (Jlt m).image a) ∪ (Jlt m).image b
    ∀ m : ℕ, m ≤ K →
      z (U m) - z S =
        ∑ k ∈ Jlt m,
          (marginalReturn z (b k) (U k.val) - marginalReturn z (a k) (U (k.val + 1))) := by
  intro Jlt U m hm
  induction m with
  | zero =>
    have h0 : Jlt 0 = ∅ := by ext k; simp [Jlt]
    simp [U, h0]
  | succ m ih =>
    have hmK : m < K := hm
    let km : Fin K := ⟨m, hmK⟩
    have hih := ih (Nat.le_of_lt hmK)
    by_cases hkm : km ∈ J
    · have hJlt_succ : Jlt (m + 1) = insert km (Jlt m) :=
        filter_lt_succ_of_mem J hmK hkm
      have hkm_notMem : km ∉ Jlt m := by simp [Jlt, km]
      have hkm_val : km.val = m := rfl
      have hU_eq : insert (a km) (U (m + 1)) = insert (b km) (U m) := by
        ext y
        simp only [U, hJlt_succ, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_image]
        constructor
        · rintro (rfl | (⟨hyS, hyA⟩ | ⟨j, rfl | hj, rfl⟩))
          · refine Or.inr (Or.inl ⟨haS km, ?_⟩)
            rintro ⟨j, hj, hEq⟩
            exact hkm_notMem (ha_inj hEq ▸ hj)
          · refine Or.inr (Or.inl ⟨hyS, ?_⟩)
            rintro ⟨j, hj, rfl⟩
            exact hyA ⟨j, Or.inr hj, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
        · rintro (rfl | (⟨hyS, hyA⟩ | ⟨j, hj, rfl⟩))
          · exact Or.inr (Or.inr ⟨km, Or.inl rfl, rfl⟩)
          · by_cases hya : y = a km
            · exact Or.inl hya
            · refine Or.inr (Or.inl ⟨hyS, ?_⟩)
              rintro ⟨j, rfl | hj, rfl⟩
              · exact hya rfl
              · exact hyA ⟨j, hj, rfl⟩
          · exact Or.inr (Or.inr ⟨j, Or.inr hj, rfl⟩)
      have hstep :
          z (U (m + 1)) - z (U m) =
            marginalReturn z (b km) (U m) - marginalReturn z (a km) (U (m + 1)) := by
        rw [marginalReturn_def, marginalReturn_def, hU_eq]
        linarith
      rw [hJlt_succ, Finset.sum_insert hkm_notMem, hkm_val]
      linarith
    · have hJlt_eq : Jlt (m + 1) = Jlt m := filter_lt_succ_of_notMem J hmK hkm
      have hU_eq : U (m + 1) = U m := by simp only [U, hJlt_eq]
      rw [hJlt_eq, hU_eq]
      exact hih

private lemma marginalReturn_erase_exchange_subset_le {K : ℕ} {z : Finset N → ℝ} {S : Finset N}
    {a b : Fin K → N} (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (haS : ∀ k, a k ∈ S) (hbS : ∀ k, b k ∉ S) (hexch : LiftingExchangeCond z S a b)
    (k : Fin K) (L : Finset (Fin K)) (hkL : k ∉ L) :
    marginalReturn z (a k) (insert (b k) ((S.erase (a k) \ L.image a) ∪ L.image b)) ≤
      marginalReturn z (a k) (insert (b k) (S.erase (a k))) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert j L' hj ihL =>
    have hk_ne_j : k ≠ j := fun hEq ↦ hkL (hEq ▸ Finset.mem_insert_self j L')
    have hkL' : k ∉ L' := fun hmem ↦ hkL (Finset.mem_insert_of_mem hmem)
    let W : Finset N := insert (b k) ((S.erase (a k) \ L'.image a) ∪ L'.image b)
    have hajW : a j ∈ W := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ?_))
      refine ⟨Finset.mem_erase.mpr ⟨fun hEq ↦ hk_ne_j (ha_inj hEq.symm), haS j⟩, ?_⟩
      simp only [Finset.mem_image, not_exists, not_and]
      intro r hr hEq
      exact hj (ha_inj hEq ▸ hr)
    have hbkjW : b j ∉ W := by
      simp only [W, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_image, not_or, not_and, not_exists]
      refine ⟨fun hEq ↦ hk_ne_j (hb_inj hEq.symm),
        fun hmem _ ↦ hbS j hmem.2, fun r hr hEq ↦ hj (hb_inj hEq ▸ hr)⟩
    have hWsub : W ⊆ S ∪ Finset.univ.image b := by
      intro y hy
      simp only [W, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_image] at hy
      rcases hy with rfl | ⟨⟨_, hyS⟩, _⟩ | ⟨r, _, rfl⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
      · exact Finset.mem_union_left _ hyS
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    have hakSW : a k ∈ S \ W := by
      refine Finset.mem_sdiff.mpr ⟨haS k, ?_⟩
      simp only [W, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_image, not_or, not_and, not_exists]
      exact ⟨fun hEq ↦ hbS k (hEq.symm ▸ haS k), fun hmem _ ↦ hmem.1 rfl,
        fun r _ hEq ↦ hbS r (hEq ▸ haS k)⟩
    have hW_eq :
        insert (b j) (W.erase (a j)) =
          insert (b k) ((S.erase (a k) \ (insert j L').image a) ∪ (insert j L').image b) := by
      ext y
      simp only [W, Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_image]
      constructor
      · rintro (rfl | ⟨hne, rfl | (⟨⟨hyk, hyS⟩, hyA⟩ | ⟨r, hr, rfl⟩)⟩)
        · exact Or.inr (Or.inr ⟨j, Or.inl rfl, rfl⟩)
        · exact Or.inl rfl
        · refine Or.inr (Or.inl ⟨⟨hyk, hyS⟩, ?_⟩)
          rintro ⟨r, rfl | hr, rfl⟩
          · exact hne rfl
          · exact hyA ⟨r, hr, rfl⟩
        · exact Or.inr (Or.inr ⟨r, Or.inr hr, rfl⟩)
      · rintro (rfl | (⟨⟨hyk, hyS⟩, hyA⟩ | ⟨r, rfl | hr, rfl⟩))
        · exact Or.inr ⟨fun hEq ↦ hbS k (hEq ▸ haS j), Or.inl rfl⟩
        · refine Or.inr ⟨?_, Or.inr (Or.inl ⟨⟨hyk, hyS⟩, ?_⟩)⟩
          · intro hEq
            exact hyA ⟨j, Or.inl rfl, hEq.symm⟩
          · rintro ⟨r, hr, rfl⟩
            exact hyA ⟨r, Or.inr hr, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun hEq ↦ hbS r (hEq ▸ haS j), Or.inr (Or.inr ⟨r, hr, rfl⟩)⟩
    have hex := hexch j W hajW hbkjW hWsub (a k) hakSW
    rw [hW_eq] at hex
    exact hex.trans (ihL hkL')

/-- Step 1 of the lifted SIC proof: lower bound on `z ((S \ J.image a) ∪ J.image b)` obtained by
inserting `b k` and removing `a k` sequentially along `k ∈ J` in increasing order. -/
private lemma lifted_intermediate_bound {K : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {S : Finset N} {a b : Fin K → N}
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (haS : ∀ k, a k ∈ S) (hbS : ∀ k, b k ∉ S) (hexch : LiftingExchangeCond z S a b)
    (J : Finset (Fin K)) :
    z S + ∑ k ∈ J,
        (marginalReturn z (b k) (S ∪ orderedPrefix b k) -
          marginalReturn z (a k) (insert (b k) (S.erase (a k)))) ≤
      z ((S \ J.image a) ∪ J.image b) := by
  let Jlt : ℕ → Finset (Fin K) := fun m ↦ J.filter (fun k : Fin K ↦ k.val < m)
  let U : ℕ → Finset N := fun m ↦ (S \ (Jlt m).image a) ∪ (Jlt m).image b
  have hJltK : Jlt K = J := by
    ext k
    simp [Jlt]
  have htelK :
      z (U K) - z S =
        ∑ k ∈ Jlt K,
          (marginalReturn z (b k) (U k.val) - marginalReturn z (a k) (U (k.val + 1))) :=
    lifted_intermediate_telescope z b ha_inj haS J K le_rfl
  have hUK : U K = (S \ J.image a) ∪ J.image b := by simp only [U, hJltK]
  rw [hUK, hJltK] at htelK
  have hterm_le :
      ∑ k ∈ J,
          (marginalReturn z (b k) (S ∪ orderedPrefix b k) -
            marginalReturn z (a k) (insert (b k) (S.erase (a k)))) ≤
        ∑ k ∈ J, (marginalReturn z (b k) (U k.val) - marginalReturn z (a k) (U (k.val + 1))) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hb_sub : U k.val ⊆ S ∪ orderedPrefix b k := by
      intro y hy
      simp only [U, Jlt, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
        Finset.mem_filter] at hy
      rcases hy with ⟨hyS, _⟩ | ⟨j, ⟨_, hjlt⟩, rfl⟩
      · exact Finset.mem_union_left _ hyS
      · exact Finset.mem_union_right _ (mem_orderedPrefix_iff b k (b j) |>.mpr ⟨j, hjlt, rfl⟩)
    have hb_le :
        marginalReturn z (b k) (S ∪ orderedPrefix b k) ≤ marginalReturn z (b k) (U k.val) :=
      marginalReturn_le_of_subset_of_monotone hmono hsub hb_sub (b k)
    have ha_le :
        marginalReturn z (a k) (U (k.val + 1)) ≤
          marginalReturn z (a k) (insert (b k) (S.erase (a k))) := by
      have hU_exch :
          U (k.val + 1) =
            insert (b k) ((S.erase (a k) \ (Jlt k.val).image a) ∪ (Jlt k.val).image b) := by
        ext y
        simp only [U, Jlt, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase,
          Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (⟨hyS, hyA⟩ | ⟨j, ⟨hjJ, hjlt⟩, rfl⟩)
          · refine Or.inr (Or.inl ⟨⟨?_, hyS⟩, ?_⟩)
            · intro hEq
              exact hyA ⟨k, ⟨hk, Nat.lt_succ_self _⟩, hEq.symm⟩
            · rintro ⟨j, ⟨hjJ, hjlt⟩, rfl⟩
              exact hyA ⟨j, ⟨hjJ, Nat.lt_succ_of_lt hjlt⟩, rfl⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hjlt' | hEq
            · exact Or.inr (Or.inr ⟨j, ⟨hjJ, hjlt'⟩, rfl⟩)
            · have : j = k := Fin.ext hEq
              exact Or.inl (by rw [this])
        · rintro (rfl | (⟨⟨hyne, hyS⟩, hyA⟩ | ⟨j, ⟨hjJ, hjlt⟩, rfl⟩))
          · exact Or.inr ⟨k, ⟨hk, Nat.lt_succ_self _⟩, rfl⟩
          · refine Or.inl ⟨hyS, ?_⟩
            rintro ⟨j, ⟨hjJ, hjlt⟩, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hjlt' | hEq
            · exact hyA ⟨j, ⟨hjJ, hjlt'⟩, rfl⟩
            · have : j = k := Fin.ext hEq
              exact hyne (by rw [this])
          · exact Or.inr ⟨j, ⟨hjJ, Nat.lt_succ_of_lt hjlt⟩, rfl⟩
      rw [hU_exch]
      exact marginalReturn_erase_exchange_subset_le ha_inj hb_inj haS hbS hexch k
        (Jlt k.val) (by simp [Jlt])
    linarith
  linarith

end LiftedSICHelpers

section LiftedSIC

variable {ι M N : Type*} [Fintype N] [DecidableEq N]

/-- For a monotone submodular function `z`, nonnegative knapsack weights `c`, an injective ordering
`σ : Fin T → N` of a knapsack-feasible set `S := Finset.univ.image σ`, injective replacement
sequences `a, b : Fin K → N` with `a k ∈ S`, `b k ∉ S`, `c l (b k) ≤ c l (a k)`, and the
prefix-exchange condition `LiftingExchangeCond z S a b`, the lifted SIC right-hand side
lower-bounds `followerValue z c Q x` for every binary interdiction vector `x`. -/
theorem liftedSIC_le_followerValue {T K : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} (hc : ∀ l i, 0 ≤ c l i)
    {σ : Fin T → N} (hσ : Function.Injective σ)
    (hS : IsKnapsackFeasible c Q (Finset.univ.image σ))
    {a b : Fin K → N} (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (haS : ∀ k, a k ∈ Finset.univ.image σ) (hbS : ∀ k, b k ∉ Finset.univ.image σ)
    (hcost : ∀ k l, c l (b k) ≤ c l (a k))
    (hexch : LiftingExchangeCond z (Finset.univ.image σ) a b)
    {x : N → ℝ} (hx : IsBinaryVec x) :
    liftedSICRhs z σ a b x ≤ followerValue z c Q x := by
  classical
  let S : Finset N := Finset.univ.image σ
  let Kbar : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ x (b k) = 0)
  let S'' : Finset N := (S \ Kbar.image a) ∪ Kbar.image b
  let S' : Finset N := S'' \ interdictedSet x
  have hS''_feas : IsKnapsackFeasible c Q S'' :=
    isKnapsackFeasible_exchange_subset hc hS ha_inj haS hbS hcost Kbar
  have hS'_feas : IsFollowerFeasible c Q x S' :=
    isFollowerFeasible_sdiff_interdictedSet hS''_feas hc x
  have hphi : z S' ≤ followerValue z c Q x := le_followerValue hS'_feas
  have hstep1 := lifted_intermediate_bound hmono hsub ha_inj hb_inj haS hbS hexch Kbar
  have hsum_Kbar :
      ∑ k ∈ Kbar,
          (marginalReturn z (b k) (S ∪ orderedPrefix b k) -
            marginalReturn z (a k) (insert (b k) (S.erase (a k)))) =
        ∑ k : Fin K,
          (marginalReturn z (b k) (S ∪ orderedPrefix b k) -
            marginalReturn z (a k) (insert (b k) (S.erase (a k)))) * (1 - x (b k)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk0 : x (b k) = 0
    · simp [hk0]
    · have hk1 : x (b k) = 1 := IsBinaryVec.eq_one_of_ne_zero hx hk0
      simp [hk1]
  let τ : Fin T → N := fun t ↦ if h : ∃ k ∈ Kbar, a k = σ t then b h.choose else σ t
  have hτ_image : Finset.univ.image τ = S'' := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S'', Finset.mem_union,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨t, rfl⟩
      dsimp only [τ]
      split_ifs with h
      · exact Or.inr ⟨h.choose, h.choose_spec.1, rfl⟩
      · refine Or.inl ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩, ?_⟩
        rintro ⟨k, hk, hEq⟩
        exact h ⟨k, hk, hEq⟩
    · rintro (⟨hyS, hyA⟩ | ⟨k, hk, rfl⟩)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyS
        refine ⟨t, ?_⟩
        have hnot : ¬ ∃ k ∈ Kbar, a k = σ t := by
          rintro ⟨k, hk, hEq⟩
          exact hyA ⟨k, hk, hEq⟩
        simp [τ, hnot]
      · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (haS k)
        refine ⟨t, ?_⟩
        have hex : ∃ j ∈ Kbar, a j = σ t := ⟨k, hk, ht.symm⟩
        have hch : hex.choose = k := ha_inj (hex.choose_spec.2.trans ht)
        simp [τ, hex, hch]
  have hstep2_raw := submodular_sdiff_ge_orderedPrefix hmono hsub τ hx
  rw [hτ_image] at hstep2_raw
  have hprefix_sum_le :
      ∑ t : Fin T, marginalReturn z (τ t) (orderedPrefix τ t) * x (τ t) ≤
        ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases h : ∃ k ∈ Kbar, a k = σ t
    · have hτt : τ t = b h.choose := by simp [τ, h]
      have hx0 : x (τ t) = 0 := by
        rw [hτt]
        exact (Finset.mem_filter.mp h.choose_spec.1).2
      rw [hx0, mul_zero]
      exact mul_nonneg (hmono.marginalReturn_nonneg _ _) (IsBinaryVec.nonneg hx _)
    · have hτt : τ t = σ t := by simp [τ, h]
      rw [hτt]
      refine mul_le_mul_of_nonneg_right ?_ (IsBinaryVec.nonneg hx _)
      let Jt : Finset (Fin K) := Kbar.filter (fun k ↦ a k ∈ orderedPrefix σ t)
      have hpref_eq :
          orderedPrefix τ t = (orderedPrefix σ t \ Jt.image a) ∪ Jt.image b := by
        ext y
        simp only [mem_orderedPrefix_iff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
          Jt, Finset.mem_filter]
        constructor
        · rintro ⟨s, hst, rfl⟩
          dsimp only [τ]
          split_ifs with hs
          · exact Or.inr ⟨hs.choose, ⟨hs.choose_spec.1, ⟨s, hst, hs.choose_spec.2.symm⟩⟩, rfl⟩
          · refine Or.inl ⟨⟨s, hst, rfl⟩, ?_⟩
            rintro ⟨k, ⟨hk, _⟩, hEq⟩
            exact hs ⟨k, hk, hEq⟩
        · rintro (⟨⟨s, hst, rfl⟩, hyA⟩ | ⟨k, ⟨hk, ⟨s, hst, hs⟩⟩, rfl⟩)
          · refine ⟨s, hst, ?_⟩
            have hnot : ¬ ∃ k ∈ Kbar, a k = σ s := by
              rintro ⟨k, hk, hEq⟩
              exact hyA ⟨k, ⟨hk, ⟨s, hst, hEq.symm⟩⟩, hEq⟩
            simp [τ, hnot]
          · refine ⟨s, hst, ?_⟩
            have hex : ∃ j ∈ Kbar, a j = σ s := ⟨k, hk, hs.symm⟩
            have hch : hex.choose = k := ha_inj (hex.choose_spec.2.trans hs)
            simp [τ, hex, hch]
      rw [hpref_eq]
      exact marginalReturn_exchange_subset_le ha_inj hb_inj haS hbS hexch
        (orderedPrefix_subset σ t) Jt (fun k hk ↦ (Finset.mem_filter.mp hk).2)
        (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
        (notMem_orderedPrefix_of_injective hσ t)
  rw [liftedSICRhs_def, improvedSICRhs_def]
  change z S - ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t) +
      ∑ k : Fin K,
        (marginalReturn z (b k) (S ∪ orderedPrefix b k) -
          marginalReturn z (a k) (insert (b k) (S.erase (a k)))) * (1 - x (b k)) ≤
    followerValue z c Q x
  linarith

/-- Validity of the lifted improved submodular interdiction cut for every single-level feasible
solution `(w, x)`. -/
theorem liftedSIC_valid {T K : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {bL : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) {σ : Fin T → N} (hσ : Function.Injective σ)
    (hS : IsKnapsackFeasible c Q (Finset.univ.image σ))
    {a b : Fin K → N} (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (haS : ∀ k, a k ∈ Finset.univ.image σ) (hbS : ∀ k, b k ∉ Finset.univ.image σ)
    (hcost : ∀ k l, c l (b k) ≤ c l (a k))
    (hexch : LiftingExchangeCond z (Finset.univ.image σ) a b)
    {w : ℝ} {x : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A bL w x) :
    liftedSICRhs z σ a b x ≤ w :=
  (liftedSIC_le_followerValue hmono hsub hc hσ hS ha_inj hb_inj haS hbS hcost hexch
    hfeas.isLeaderFeasible.isBinaryVec).trans hfeas.followerValue_le

end LiftedSIC

section LiftedSICRemarks

variable {ι M N : Type*} [DecidableEq N]

/-- Dominance of the lifted SIC over the improved SIC when `x i ≤ 1` for all `i` and every lifting
coefficient is nonnegative. -/
theorem liftedSIC_dominates_improvedSIC_of_nonneg {T K : ℕ} {z : Finset N → ℝ}
    {σ : Fin T → N} {a b : Fin K → N} {x : N → ℝ} (hx : ∀ i, x i ≤ 1)
    (hcoeff : ∀ k : Fin K,
      0 ≤ marginalReturn z (b k) (Finset.univ.image σ ∪ orderedPrefix b k) -
        marginalReturn z (a k) (insert (b k) ((Finset.univ.image σ).erase (a k)))) :
    improvedSICRhs z σ x ≤ liftedSICRhs z σ a b x := by
  rw [liftedSICRhs_def]
  have hsum :
      0 ≤ ∑ k : Fin K,
        (marginalReturn z (b k) (Finset.univ.image σ ∪ orderedPrefix b k) -
          marginalReturn z (a k) (insert (b k) ((Finset.univ.image σ).erase (a k)))) *
          (1 - x (b k)) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hcoeff k) (sub_nonneg.mpr (hx (b k)))
  linarith

/-- If `z` is monotone and submodular and `marginalReturn z (a k) {b k} = 0` for every `k`, then
the item-exchange condition `LiftingExchangeCond z S a b` holds and every removal-loss term
`marginalReturn z (a k) (insert (b k) (S.erase (a k)))` vanishes. -/
theorem liftingExchangeCond_of_marginalReturn_singleton_eq_zero {K : ℕ} {z : Finset N → ℝ}
    (hmono : Monotone z) (hsub : TauCeti.IsSubmodular z) (S : Finset N) {a b : Fin K → N}
    (hzero : ∀ k : Fin K, marginalReturn z (a k) {b k} = 0) :
    LiftingExchangeCond z S a b ∧
      ∀ k : Fin K, marginalReturn z (a k) (insert (b k) (S.erase (a k))) = 0 := by
  have hvanish : ∀ (k : Fin K) (W : Finset N), b k ∈ W → marginalReturn z (a k) W = 0 := by
    intro k W hbkW
    have hle := marginalReturn_le_of_subset_of_monotone hmono hsub
      (Finset.singleton_subset_iff.mpr hbkW) (a k)
    have hge := hmono.marginalReturn_nonneg (a k) W
    linarith [hzero k]
  refine ⟨?_, fun k ↦ hvanish k _ (Finset.mem_insert_self _ _)⟩
  rw [liftingExchangeCond_iff]
  intro k U hakU _ _ i _
  let V : Finset N := insert (b k) (U.erase (a k))
  have hVU : insert (a k) V = insert (b k) U := by
    ext y
    simp only [V, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨_, hyU⟩)
      · exact Or.inr hakU
      · exact Or.inl rfl
      · exact Or.inr hyU
    · rintro (rfl | hyU)
      · exact Or.inr (Or.inl rfl)
      · by_cases hya : y = a k
        · exact Or.inl hya
        · exact Or.inr (Or.inr ⟨hya, hyU⟩)
  have hmr1 : marginalReturn z (a k) V = 0 := hvanish k V (Finset.mem_insert_self _ _)
  have hmr2 : marginalReturn z (a k) (insert i V) = 0 :=
    hvanish k (insert i V) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hzV : z (insert (b k) U) = z V := by
    rw [← hVU]
    rw [marginalReturn_def] at hmr1
    linarith
  have hziV : z (insert i (insert (b k) U)) = z (insert i V) := by
    have hcomm : insert i (insert (b k) U) = insert (a k) (insert i V) := by
      rw [← hVU, Finset.insert_comm]
    rw [hcomm]
    rw [marginalReturn_def] at hmr2
    linarith
  have heq : marginalReturn z i V = marginalReturn z i (insert (b k) U) := by
    rw [marginalReturn_def, marginalReturn_def, hzV, hziV]
  rw [heq]
  exact marginalReturn_le_of_subset_of_monotone hmono hsub (Finset.subset_insert (b k) U) i

/-- Validity of the special-case lifted SIC when `marginalReturn z (a k) {b k} = 0` for all `k`. -/
theorem specialLiftedSIC_valid [Fintype N] {T K : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {bL : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) {σ : Fin T → N} (hσ : Function.Injective σ)
    (hS : IsKnapsackFeasible c Q (Finset.univ.image σ))
    {a b : Fin K → N} (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (haS : ∀ k, a k ∈ Finset.univ.image σ) (hbS : ∀ k, b k ∉ Finset.univ.image σ)
    (hcost : ∀ k l, c l (b k) ≤ c l (a k))
    (hzero : ∀ k : Fin K, marginalReturn z (a k) {b k} = 0)
    {w : ℝ} {x : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A bL w x) :
    specialLiftedSICRhs z σ b x ≤ w := by
  obtain ⟨hexch, hrem⟩ :=
    liftingExchangeCond_of_marginalReturn_singleton_eq_zero hmono hsub (Finset.univ.image σ) hzero
  have hEq : specialLiftedSICRhs z σ b x = liftedSICRhs z σ a b x := by
    rw [specialLiftedSICRhs_def, liftedSICRhs_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hrem k, sub_zero]
  rw [hEq]
  exact liftedSIC_valid hmono hsub hc hσ hS ha_inj hb_inj haS hbS hcost hexch hfeas

/-- For monotone `z` and `x i ≤ 1`, the special-case lifted SIC always dominates the improved
SIC. -/
theorem specialLiftedSIC_dominates_improvedSIC {T K : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (σ : Fin T → N) (b : Fin K → N) {x : N → ℝ} (hx : ∀ i, x i ≤ 1) :
    improvedSICRhs z σ x ≤ specialLiftedSICRhs z σ b x := by
  rw [specialLiftedSICRhs_def]
  have hsum :
      0 ≤ ∑ k : Fin K,
        marginalReturn z (b k) (Finset.univ.image σ ∪ orderedPrefix b k) * (1 - x (b k)) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hmono.marginalReturn_nonneg _ _) (sub_nonneg.mpr (hx (b k)))
  linarith

/-- Dominance of the lifted improved SIC over the lifted basic SIC for any injective ordering `σ`
and nonnegative vector `x`. -/
theorem liftedSIC_dominates_liftedBasicSIC {T K : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {σ : Fin T → N} (hσ : Function.Injective σ)
    (a b : Fin K → N) {x : N → ℝ} (hx : ∀ i, 0 ≤ x i) :
    liftedBasicSICRhs z (Finset.univ.image σ) a b x ≤ liftedSICRhs z σ a b x := by
  rw [liftedBasicSICRhs_def, liftedSICRhs_def]
  linarith [improvedSIC_dominates_basicSIC hmono hsub hσ hx]

/-- Validity of the lifted basic submodular interdiction cut for every single-level feasible
solution `(w, x)`. -/
theorem liftedBasicSIC_valid [Fintype N] {K : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {bL : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) {S : Finset N} (hS : IsKnapsackFeasible c Q S)
    {a b : Fin K → N} (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (haS : ∀ k, a k ∈ S) (hbS : ∀ k, b k ∉ S) (hcost : ∀ k l, c l (b k) ≤ c l (a k))
    (hexch : LiftingExchangeCond z S a b)
    {w : ℝ} {x : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A bL w x) :
    liftedBasicSICRhs z S a b x ≤ w := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let σ : Fin S.card → N := fun t ↦ (e t).val
  have hσ_inj : Function.Injective σ :=
    Subtype.val_injective.comp e.injective
  have hσ_img : Finset.univ.image σ = S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, σ]
    constructor
    · rintro ⟨t, rfl⟩
      exact (e t).2
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, by simp⟩
  have hdom : liftedBasicSICRhs z S a b x ≤ liftedSICRhs z σ a b x := by
    have h := liftedSIC_dominates_liftedBasicSIC hmono hsub hσ_inj a b
      (IsBinaryVec.nonneg hfeas.isLeaderFeasible.isBinaryVec)
    rwa [hσ_img] at h
  have hval : liftedSICRhs z σ a b x ≤ w :=
    liftedSIC_valid hmono hsub hc hσ_inj (hσ_img.symm ▸ hS) ha_inj hb_inj
      (fun k ↦ hσ_img.symm ▸ haS k) (fun k ↦ hσ_img.symm ▸ hbS k) hcost
      (hσ_img.symm ▸ hexch) hfeas
  exact hdom.trans hval

end LiftedSICRemarks

/-! ### Alternative submodular interdiction cut -/

section AlternativeSIC

variable {ι M N : Type*} [Fintype N] [DecidableEq N]

/-- For a monotone submodular function `z`, nonnegative knapsack weights `c`, an ordering
`σ : Fin T → N` whose image `S := Finset.univ.image σ` is knapsack-feasible, an injective sequence
`a : Fin K → N` in `S` and a sequence `b : Fin K → N` outside `S` with `c l (b k) ≤ c l (a k)`,
the alternative SIC right-hand side lower-bounds `followerValue z c Q x` for every binary
interdiction vector `x`. -/
theorem alternativeSIC_le_followerValue {T K : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} (hc : ∀ l i, 0 ≤ c l i)
    {σ : Fin T → N} (hS : IsKnapsackFeasible c Q (Finset.univ.image σ))
    {a b : Fin K → N} (ha_inj : Function.Injective a)
    (haS : ∀ k, a k ∈ Finset.univ.image σ) (hbS : ∀ k, b k ∉ Finset.univ.image σ)
    (hcost : ∀ k l, c l (b k) ≤ c l (a k))
    {x : N → ℝ} (hx : IsBinaryVec x) :
    alternativeSICRhs z σ a b x ≤ followerValue z c Q x := by
  classical
  let S : Finset N := Finset.univ.image σ
  let Kbar : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ x (a k) = 1 ∧ x (b k) = 0)
  let S'' : Finset N := (S \ Kbar.image a) ∪ Kbar.image b
  let S' : Finset N := S'' \ interdictedSet x
  have hS''_feas : IsKnapsackFeasible c Q S'' :=
    isKnapsackFeasible_exchange_subset hc hS ha_inj haS hbS hcost Kbar
  have hS'_feas : IsFollowerFeasible c Q x S' :=
    isFollowerFeasible_sdiff_interdictedSet hS''_feas hc x
  have hphi : z S' ≤ followerValue z c Q x := le_followerValue hS'_feas
  have hS'_eq : S' = (S \ interdictedSet x) ∪ Kbar.image b := by
    ext y
    simp only [S', S'', Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Kbar,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hyS, _⟩ | ⟨k, ⟨hxa1, hxb0⟩, rfl⟩, hyNotInt⟩
      · exact Or.inl ⟨hyS, hyNotInt⟩
      · exact Or.inr ⟨k, ⟨hxa1, hxb0⟩, rfl⟩
    · rintro (⟨hyS, hyNotInt⟩ | ⟨k, ⟨hxa1, hxb0⟩, rfl⟩)
      · refine ⟨Or.inl ⟨hyS, ?_⟩, hyNotInt⟩
        rintro ⟨k, ⟨hxa1, _⟩, rfl⟩
        exact hyNotInt (mem_interdictedSet_iff.mpr hxa1)
      · refine ⟨Or.inr ⟨k, ⟨hxa1, hxb0⟩, rfl⟩, ?_⟩
        exact (IsBinaryVec.notMem_interdictedSet_iff hx).mpr hxb0
  let Bpref : ℕ → Finset N := fun m ↦ (Kbar.filter (fun k : Fin K ↦ k.val < m)).image b
  have htelescope : ∀ m : ℕ, m ≤ K →
      z ((S \ interdictedSet x) ∪ Bpref m) - z (S \ interdictedSet x) =
        ∑ k ∈ Kbar.filter (fun k : Fin K ↦ k.val < m),
          marginalReturn z (b k) ((S \ interdictedSet x) ∪ Bpref k.val) := by
    intro m hm
    induction m with
    | zero =>
      simp [Bpref]
    | succ m ih =>
      have hmK : m < K := hm
      let km : Fin K := ⟨m, hmK⟩
      have hih := ih (Nat.le_of_lt hmK)
      by_cases hkm : km ∈ Kbar
      · have hfilt : Kbar.filter (fun k : Fin K ↦ k.val < m + 1) =
            insert km (Kbar.filter (fun k : Fin K ↦ k.val < m)) :=
          filter_lt_succ_of_mem Kbar hmK hkm
        have hkm_not : km ∉ Kbar.filter (fun k : Fin K ↦ k.val < m) := by simp [km]
        have hBpref_succ : Bpref (m + 1) = insert (b km) (Bpref m) := by
          simp only [Bpref, hfilt, Finset.image_insert]
        have hstep :
            z ((S \ interdictedSet x) ∪ insert (b km) (Bpref m)) -
              z ((S \ interdictedSet x) ∪ Bpref m) =
              marginalReturn z (b km) ((S \ interdictedSet x) ∪ Bpref m) := by
          rw [Finset.union_insert, marginalReturn_def]
        rw [hfilt, Finset.sum_insert hkm_not, hBpref_succ]
        have hkm_val : km.val = m := rfl
        rw [hkm_val]
        linarith
      · have hfilt : Kbar.filter (fun k : Fin K ↦ k.val < m + 1) =
            Kbar.filter (fun k : Fin K ↦ k.val < m) :=
          filter_lt_succ_of_notMem Kbar hmK hkm
        have hBpref_eq : Bpref (m + 1) = Bpref m := by simp only [Bpref, hfilt]
        rw [hfilt, hBpref_eq]
        exact hih
  have hfiltK : Kbar.filter (fun k : Fin K ↦ k.val < K) = Kbar := by
    ext k; simp
  have htelK := htelescope K le_rfl
  rw [show Bpref K = Kbar.image b by simp only [Bpref, hfiltK], hfiltK, ← hS'_eq] at htelK
  have hsum_le1 :
      ∑ k ∈ Kbar, marginalReturn z (b k) ((S ∪ orderedPrefix b k).erase (a k)) ≤
        ∑ k ∈ Kbar, marginalReturn z (b k) ((S \ interdictedSet x) ∪ Bpref k.val) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hxa1 : x (a k) = 1 := (Finset.mem_filter.mp hk).2.1
    have hsub_set : (S \ interdictedSet x) ∪ Bpref k.val ⊆ (S ∪ orderedPrefix b k).erase (a k) := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_sdiff, Bpref, Finset.mem_image,
        Finset.mem_filter] at hy
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rcases hy with ⟨_, hyNot⟩ | ⟨j, ⟨_, _⟩, rfl⟩
        · intro hEq
          exact hyNot (mem_interdictedSet_iff.mpr (hEq ▸ hxa1))
        · intro hEq
          exact hbS j (hEq.symm ▸ haS k)
      · rcases hy with ⟨hyS, _⟩ | ⟨j, ⟨_, hjlt⟩, rfl⟩
        · exact Finset.mem_union_left _ hyS
        · exact Finset.mem_union_right _ ((mem_orderedPrefix_iff b k (b j)).mpr ⟨j, hjlt, rfl⟩)
    exact marginalReturn_le_of_subset_of_monotone hmono hsub hsub_set (b k)
  have hsum_le2 :
      ∑ k : Fin K, marginalReturn z (b k) ((S ∪ orderedPrefix b k).erase (a k)) *
          (x (a k) - x (b k)) ≤
        ∑ k ∈ Kbar, marginalReturn z (b k) ((S ∪ orderedPrefix b k).erase (a k)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmr_nonneg := hmono.marginalReturn_nonneg (b k) ((S ∪ orderedPrefix b k).erase (a k))
    rcases IsBinaryVec.apply hx (a k) with ha0 | ha1 <;>
      rcases IsBinaryVec.apply hx (b k) with hb0 | hb1
    · simp [ha0, hb0]
    · simp only [ha0, hb1, zero_ne_one, false_and, ↓reduceIte, zero_sub, mul_neg, mul_one]
      linarith
    · simp [ha1, hb0]
    · simp [ha1, hb1]
  have himp := submodular_sdiff_ge_orderedPrefix hmono hsub σ hx
  rw [alternativeSICRhs_def, improvedSICRhs_def]
  change z S - ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t) +
      ∑ k : Fin K,
        marginalReturn z (b k) ((S ∪ orderedPrefix b k).erase (a k)) * (x (a k) - x (b k)) ≤
    followerValue z c Q x
  linarith

/-- Validity of the alternative improved submodular interdiction cut for every single-level
feasible solution `(w, x)`. -/
theorem alternativeSIC_valid {T K : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {bL : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) {σ : Fin T → N} (hS : IsKnapsackFeasible c Q (Finset.univ.image σ))
    {a b : Fin K → N} (ha_inj : Function.Injective a)
    (haS : ∀ k, a k ∈ Finset.univ.image σ) (hbS : ∀ k, b k ∉ Finset.univ.image σ)
    (hcost : ∀ k l, c l (b k) ≤ c l (a k))
    {w : ℝ} {x : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A bL w x) :
    alternativeSICRhs z σ a b x ≤ w :=
  (alternativeSIC_le_followerValue hmono hsub hc hS ha_inj haS hbS hcost
    hfeas.isLeaderFeasible.isBinaryVec).trans hfeas.followerValue_le

end AlternativeSIC

section AlternativeSICBasic

variable {ι M N : Type*} [DecidableEq N]

/-- Dominance of the alternative improved SIC over the alternative basic SIC for any injective
ordering `σ` and nonnegative vector `x`. -/
theorem alternativeSIC_dominates_alternativeBasicSIC {T K : ℕ} {z : Finset N → ℝ}
    (hmono : Monotone z) (hsub : TauCeti.IsSubmodular z) {σ : Fin T → N}
    (hσ : Function.Injective σ) (a b : Fin K → N) {x : N → ℝ} (hx : ∀ i, 0 ≤ x i) :
    alternativeBasicSICRhs z (Finset.univ.image σ) a b x ≤ alternativeSICRhs z σ a b x := by
  rw [alternativeBasicSICRhs_def, alternativeSICRhs_def]
  linarith [improvedSIC_dominates_basicSIC hmono hsub hσ hx]

/-- Validity of the alternative basic submodular interdiction cut for every single-level feasible
solution `(w, x)`. -/
theorem alternativeBasicSIC_valid [Fintype N] {K : ℕ} {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {bL : M → ℝ}
    (hc : ∀ l i, 0 ≤ c l i) {S : Finset N} (hS : IsKnapsackFeasible c Q S)
    {a b : Fin K → N} (ha_inj : Function.Injective a)
    (haS : ∀ k, a k ∈ S) (hbS : ∀ k, b k ∉ S) (hcost : ∀ k l, c l (b k) ≤ c l (a k))
    {w : ℝ} {x : N → ℝ} (hfeas : IsSingleLevelFeasible z c Q A bL w x) :
    alternativeBasicSICRhs z S a b x ≤ w := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let σ : Fin S.card → N := fun t ↦ (e t).val
  have hσ_inj : Function.Injective σ :=
    Subtype.val_injective.comp e.injective
  have hσ_img : Finset.univ.image σ = S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, σ]
    constructor
    · rintro ⟨t, rfl⟩
      exact (e t).2
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, by simp⟩
  have hdom : alternativeBasicSICRhs z S a b x ≤ alternativeSICRhs z σ a b x := by
    have h := alternativeSIC_dominates_alternativeBasicSIC hmono hsub hσ_inj a b
      (IsBinaryVec.nonneg hfeas.isLeaderFeasible.isBinaryVec)
    rwa [hσ_img] at h
  have hval : alternativeSICRhs z σ a b x ≤ w :=
    alternativeSIC_valid hmono hsub hc (hσ_img.symm ▸ hS) ha_inj
      (fun k ↦ hσ_img.symm ▸ haS k) (fun k ↦ hσ_img.symm ▸ hbS k) hcost hfeas
  exact hdom.trans hval

end AlternativeSICBasic

end Papers.arxiv_2103_15788
