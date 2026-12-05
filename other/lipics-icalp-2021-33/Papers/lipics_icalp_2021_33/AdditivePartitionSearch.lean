module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov and Gautam Prakriya, "Direct
   Sum and Partitionability Testing over General Groups", lipics-icalp-2021-33, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2021.33. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_33.Basic
public import Papers.lipics_icalp_2021_33.DirectSum
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarsening Test (Claim 18) and Violating Pair Search (Claim 19, Algorithm 2, Lemma 20)

This module formalizes the first half of Section 4 of Bogdanov–Prakriya (ICALP 2021):

- **Claim 18** (`claim18`): Random coarsening direct-sum testing for a fixed `k`-partition `P`,
  deduced directly from Theorem 1 (`theorem1_direct_sum`).
- **Claim 19** (`claim19_general`, `claim19_univ`, `claim19_counterexample`):
  - Exact unconditional identity:
    `diffOp f S (T ∪ T') x y = diffOp f S T x y + diffOp f S T' (mix T y x) y`.
  - Full-cover specialization (`S ∪ T ∪ T' = univ`):
    `diffOp f S (T ∪ T') x y = diffOp f S T x y + diffOp f S T' y x`.
  - Explicit 4-variable counterexample (`claim19_counterexample`) showing the paper's unrestricted
    swapped-input form fails when `S ∪ T ∪ T' ≠ univ`.
- **Algorithm 2 & Lemma 20** (`violatingPairSearch`, `lemma20_correct`, `lemma20_queries`):
  Adaptive binary search finding a singleton violating pair `({s}, {t})` in at most
  `4 * (Nat.clog 2 S.card + Nat.clog 2 T.card)` queries.
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

section PartitionHelpers

variable {ι : Type*} [Fintype ι]

/-- The unique part index `j : Fin k` containing `i : ι` in a `k`-partition `P`. -/
noncomputable def partIdx {k : ℕ} (P : FinPartitionK ι k) (i : ι) : Fin k :=
  Classical.choose (P.cover i)

theorem mem_partIdx {k : ℕ} (P : FinPartitionK ι k) (i : ι) :
    i ∈ P.parts (partIdx P i) :=
  Classical.choose_spec (P.cover i)

theorem partIdx_eq_iff {k : ℕ} (P : FinPartitionK ι k) {i : ι} {j : Fin k} :
    partIdx P i = j ↔ i ∈ P.parts j := by
  constructor
  · rintro rfl
    exact mem_partIdx P i
  · intro hij
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint hne) (mem_partIdx P i) hij

theorem biUnion_parts_eq_univ [DecidableEq ι] {k : ℕ} (P : FinPartitionK ι k) :
    (univ : Finset (Fin k)).biUnion P.parts = univ := by
  ext i
  simp only [mem_biUnion, mem_univ, true_and, iff_true]
  exact P.cover i

/-- Equivalence splitting `(∀ i, D i)` along the parts of a `k`-partition `P`. -/
noncomputable def partitionEquiv {D : ι → Type*} {k : ℕ} (P : FinPartitionK ι k) :
    (∀ i, D i) ≃ (∀ j : Fin k, ∀ i : P.parts j, D i.1) where
  toFun x j i := x i.1
  invFun y i := y (partIdx P i) ⟨i, mem_partIdx P i⟩
  left_inv x := funext fun _ ↦ rfl
  right_inv y := by
    funext j ⟨i, hi⟩
    have hj : partIdx P i = j := (partIdx_eq_iff P).mpr hi
    cases hj
    rfl

theorem pi_partitionEquiv {D : ι → Type*} [∀ i, Finite (D i)] {k : ℕ}
    (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (x : ∀ i, D i) :
    Cslib.Probability.PMF.pi (fun j : Fin k ↦ Cslib.Probability.PMF.pi (fun i : P.parts j ↦ μ i.1))
        (partitionEquiv P x) =
      Cslib.Probability.PMF.pi μ x := by
  classical
  simp only [Cslib.Probability.PMF.pi_apply, partitionEquiv, Equiv.coe_fn_mk]
  have hpart : ∀ j : Fin k,
      (∏ i : P.parts j, μ i.1 (x i.1)) = ∏ i ∈ P.parts j, μ i (x i) := fun j ↦
    Finset.prod_coe_sort (P.parts j) (fun i ↦ μ i (x i))
  simp_rw [hpart]
  rw [← Finset.prod_biUnion (fun j₁ _ j₂ _ hne ↦ P.disjoint hne), biUnion_parts_eq_univ]

theorem pi_partitionEquiv_symm {D : ι → Type*} [∀ i, Finite (D i)] {k : ℕ}
    (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k)
    (y : ∀ j : Fin k, ∀ i : P.parts j, D i.1) :
    Cslib.Probability.PMF.pi (fun j : Fin k ↦ Cslib.Probability.PMF.pi (fun i : P.parts j ↦ μ i.1))
        y =
      Cslib.Probability.PMF.pi μ ((partitionEquiv P).symm y) := by
  have h := pi_partitionEquiv μ P ((partitionEquiv P).symm y)
  simpa using h

/-- The Boolean mask on `ι` induced by selecting parts of `P` according to `σ : Fin k → Bool`. -/
noncomputable def coarseningMask {k : ℕ} (P : FinPartitionK ι k) (σ : Fin k → Bool) : ι → Bool :=
  fun i ↦ σ (partIdx P i)

theorem coarseningMask_apply {k : ℕ} (P : FinPartitionK ι k) (σ : Fin k → Bool) (i : ι) :
    coarseningMask P σ i = σ (partIdx P i) := by
  unfold coarseningMask
  rfl

theorem partitionEquiv_mixBool_coarseningMask {D : ι → Type*} {k : ℕ}
    (P : FinPartitionK ι k) (σ : Fin k → Bool) (x y : ∀ i, D i) :
    partitionEquiv P (mixBool (coarseningMask P σ) x y) =
      mixBool σ (partitionEquiv P x) (partitionEquiv P y) := by
  funext j ⟨i, hi⟩
  have hj : partIdx P i = j := (partIdx_eq_iff P).mpr hi
  simp only [partitionEquiv, Equiv.coe_fn_mk, mixBool_apply, coarseningMask, hj]
  cases σ j <;> rfl

theorem diffOpBool_coarseningMask {D : ι → Type*} {G : Type*} [AddCommGroup G] {k : ℕ}
    (P : FinPartitionK ι k) (f : (∀ i, D i) → G) (σ : Fin k → Bool) (x y : ∀ i, D i) :
    diffOpBool f (coarseningMask P σ) x y =
      diffOpBool (f ∘ (partitionEquiv P).symm) σ (partitionEquiv P x) (partitionEquiv P y) := by
  simp only [diffOpBool_eq, Function.comp_apply, ← partitionEquiv_mixBool_coarseningMask,
    Equiv.symm_apply_apply]

variable [DecidableEq ι]

/-- Rejection probability of the 4-query random-coarsening test for a fixed `k`-partition `P`. -/
noncomputable def coarseningRejectProb {D : ι → Type*} [∀ i, Fintype (D i)]
    {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (f : (∀ i, D i) → G) : ℝ :=
  (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
    ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
      if diffOpBool f (coarseningMask P σ) x y ≠ 0 then
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
      else 0

theorem coarseningRejectProb_eq {D : ι → Type*} [∀ i, Fintype (D i)]
    {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (f : (∀ i, D i) → G) :
    coarseningRejectProb μ P f =
      (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
        ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          if diffOpBool f (coarseningMask P σ) x y ≠ 0 then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0 := by
  unfold coarseningRejectProb
  rfl

theorem coarseningRejectProb_eq_directSumRejectProb {D : ι → Type*} [∀ i, Fintype (D i)]
    {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (f : (∀ i, D i) → G) :
    coarseningRejectProb μ P f =
      directSumRejectProb
        (fun j : Fin k ↦ Cslib.Probability.PMF.pi (fun i : P.parts j ↦ μ i.1))
        (f ∘ (partitionEquiv P).symm) := by
  rw [coarseningRejectProb_eq, directSumRejectProb_eq]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Fintype.sum_equiv (partitionEquiv P) _ _ fun x ↦ ?_
  refine Fintype.sum_equiv (partitionEquiv P) _ _ fun y ↦ ?_
  have hpx := pi_partitionEquiv μ P x
  have hpy := pi_partitionEquiv μ P y
  rw [diffOpBool_coarseningMask, hpx, hpy]

theorem coarseningRejectProb_nonneg {D : ι → Type*} [∀ i, Fintype (D i)]
    {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (f : (∀ i, D i) → G) :
    0 ≤ coarseningRejectProb μ P f := by
  rw [coarseningRejectProb_eq_directSumRejectProb]
  exact directSumRejectProb_nonneg _ _

theorem coarseningRejectProb_le_one {D : ι → Type*} [∀ i, Fintype (D i)]
    {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (f : (∀ i, D i) → G) :
    coarseningRejectProb μ P f ≤ 1 := by
  rw [coarseningRejectProb_eq]
  have hle :
      (∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if diffOpBool f (coarseningMask P σ) x y ≠ 0 then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0) ≤
      ∑ _σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal := by
    refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs
    · exact le_rfl
    · positivity
  have h1 :
      (∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal) = 1 := by
    simp_rw [← Finset.mul_sum, sum_pi_toReal_dp μ, mul_one]
    exact sum_pi_toReal_dp μ
  have htot :
      (∑ _σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal) =
      (Fintype.card (Fin k → Bool) : ℝ) := by
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos, mul_one, ← htot]
  exact hle

omit [DecidableEq ι] in
theorem isAddPartitionableWith_iff_isDirectSum {D : ι → Type*} {G : Type*} [AddCommGroup G]
    {k : ℕ} (hk : 1 ≤ k) (P : FinPartitionK ι k) (g : (∀ i, D i) → G) :
    IsAddPartitionableWith P g ↔ IsDirectSum (g ∘ (partitionEquiv P).symm) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [isAddPartitionableWith_iff, isDirectSum_iff_sum]
  constructor
  · rintro ⟨h, hg⟩
    refine ⟨h, fun y ↦ ?_⟩
    have hfun : ∀ j : Fin k,
        (fun i : P.parts j ↦ ((partitionEquiv P).symm y) i.1) = y j := by
      intro j
      funext ⟨i, hi⟩
      have hj : partIdx P i = j := (partIdx_eq_iff P).mpr hi
      dsimp only [partitionEquiv, Equiv.coe_fn_symm_mk]
      cases hj
      rfl
    simpa [Function.comp_apply, hfun] using hg ((partitionEquiv P).symm y)
  · rintro ⟨h, hg⟩
    refine ⟨h, fun x ↦ ?_⟩
    have hx := hg (partitionEquiv P x)
    simpa [Function.comp_apply, partitionEquiv] using hx

theorem probDist_partitionEquiv {D : ι → Type*} [∀ i, Fintype (D i)] {β : Type*}
    {k : ℕ} (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (f g : (∀ i, D i) → β) :
    probDist μ f g =
      probDist (fun j : Fin k ↦ Cslib.Probability.PMF.pi (fun i : P.parts j ↦ μ i.1))
        (f ∘ (partitionEquiv P).symm) (g ∘ (partitionEquiv P).symm) := by
  classical
  rw [probDist_eq, probDist_eq]
  refine Fintype.sum_equiv (partitionEquiv P) _ _ fun x ↦ ?_
  have hpx := pi_partitionEquiv μ P x
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hpx]

theorem addPartitionDistWith_le_directSumDist {D : ι → Type*} [∀ i, Fintype (D i)]
    {G : Type*} [AddCommGroup G] {k : ℕ} (hk : 1 ≤ k)
    (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (f : (∀ i, D i) → G) :
    addPartitionDistWith μ P f ≤
      directSumDist (fun j : Fin k ↦ Cslib.Probability.PMF.pi (fun i : P.parts j ↦ μ i.1))
        (f ∘ (partitionEquiv P).symm) := by
  rcases exists_isDirectSum_probDist_eq
    (fun j : Fin k ↦ Cslib.Probability.PMF.pi (fun i : P.parts j ↦ μ i.1))
    (f ∘ (partitionEquiv P).symm) with ⟨g', hg', hdist⟩
  have hcomp : (g' ∘ partitionEquiv P) ∘ (partitionEquiv P).symm = g' := by
    ext y; simp
  have hg : IsAddPartitionableWith P (g' ∘ partitionEquiv P) := by
    rw [isAddPartitionableWith_iff_isDirectSum hk P, hcomp]
    exact hg'
  have hle := addPartitionDistWith_le_of_isAddPartitionableWith μ P f (g' ∘ partitionEquiv P) hg
  rw [probDist_partitionEquiv μ P f (g' ∘ partitionEquiv P), hcomp, hdist] at hle
  exact hle

/-- **Claim 18**: If `f` is `ε`-far from `⊕`-partitionable with respect to a fixed `k`-partition
`P` (`k ≥ 1`), then a uniformly random coarsening rejects with probability at least
`directSumSoundnessConst * addPartitionDistWith μ P f`. -/
theorem claim18 {D : ι → Type*} [∀ i, Fintype (D i)] {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (f : (∀ i, D i) → G) :
    directSumSoundnessConst * addPartitionDistWith μ P f ≤ coarseningRejectProb μ P f := by
  have h1 := addPartitionDistWith_le_directSumDist hk μ P f
  have h2 := theorem1_direct_sum
    (fun j : Fin k ↦ Cslib.Probability.PMF.pi (fun i : P.parts j ↦ μ i.1))
    (f ∘ (partitionEquiv P).symm)
  rw [coarseningRejectProb_eq_directSumRejectProb]
  exact (mul_le_mul_of_nonneg_left h1 (le_of_lt directSumSoundnessConst_pos)).trans h2

end PartitionHelpers

section Claim19AndAlg2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D : ι → Type*} {G : Type*} [AddCommGroup G]

omit [Fintype ι] in
private theorem mix_union_right (A B : Finset ι) (x y : ∀ i, D i) :
    mix A y (mix B y x) = mix (A ∪ B) y x := by
  ext i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]

omit [Fintype ι] in
/-- **Claim 19 (unconditional exact form)**: For any sets `S, T, T'` and any `x, y`,
`D_f(S, T ∪ T'; x, y) = D_f(S, T; x, y) + D_f(S, T'; y_T x, y)`. -/
theorem claim19_general (f : (∀ i, D i) → G) (S T T' : Finset ι) (x y : ∀ i, D i) :
    diffOp f S (T ∪ T') x y = diffOp f S T x y + diffOp f S T' (mix T y x) y := by
  simp only [diffOp_eq, mix_union_right]
  have h1 : T' ∪ T = T ∪ T' := Finset.union_comm T' T
  have h2 : (S ∪ T') ∪ T = S ∪ (T ∪ T') := by
    rw [Finset.union_assoc, Finset.union_comm T' T]
  rw [h1, h2]
  abel

/-- **Claim 19 (full-cover specialization)**: When `S, T, T'` are pairwise disjoint and cover
`univ`, `D_f(S, T ∪ T'; x, y) = D_f(S, T; x, y) + D_f(S, T'; y, x)`. -/
theorem claim19_univ (f : (∀ i, D i) → G) (S T T' : Finset ι)
    (hST : Disjoint S T) (hST' : Disjoint S T') (hTT' : Disjoint T T')
    (hcov : S ∪ T ∪ T' = univ) (x y : ∀ i, D i) :
    diffOp f S (T ∪ T') x y = diffOp f S T x y + diffOp f S T' y x := by
  have hmem : ∀ i : ι, i ∈ S ∨ i ∈ T ∨ i ∈ T' := by
    intro i
    have hi : i ∈ S ∪ T ∪ T' := hcov.symm ▸ mem_univ i
    simp only [mem_union] at hi
    tauto
  have hm1 : mix S x y = mix (T ∪ T') y x := by
    ext i
    by_cases hS : i ∈ S
    · have hT : i ∉ T := Finset.disjoint_left.mp hST hS
      have hT' : i ∉ T' := Finset.disjoint_left.mp hST' hS
      simp [hS, hT, hT']
    · have hTT : i ∈ T ∪ T' := by
        simp only [mem_union]; rcases hmem i with h | h | h <;> tauto
      simp [hS, hTT]
  have hm2 : mix T' x y = mix (S ∪ T) y x := by
    ext i
    by_cases hT' : i ∈ T'
    · have hS : i ∉ S := Finset.disjoint_right.mp hST' hT'
      have hT : i ∉ T := Finset.disjoint_right.mp hTT' hT'
      simp [hS, hT, hT']
    · have hSTm : i ∈ S ∪ T := by
        simp only [mem_union]; rcases hmem i with h | h | h <;> tauto
      simp [hT', hSTm]
  have hm3 : mix (S ∪ T') x y = mix T y x := by
    ext i
    by_cases hT : i ∈ T
    · have hS : i ∉ S := Finset.disjoint_right.mp hST hT
      have hT' : i ∉ T' := Finset.disjoint_left.mp hTT' hT
      simp [hS, hT, hT']
    · have hST'm : i ∈ S ∪ T' := by
        simp only [mem_union]; rcases hmem i with h | h | h <;> tauto
      simp [hT, hST'm]
  have hm4 : mix (S ∪ (T ∪ T')) y x = y := by
    have hun : S ∪ (T ∪ T') = univ := by rw [← Finset.union_assoc, hcov]
    rw [hun, mix_univ]
  simp only [diffOp_eq, hm1, hm2, hm3, hm4]
  abel

/-- Explicit 4-variable counterexample showing the swapped-input form of Claim 19 fails when
`S ∪ T ∪ T' ≠ univ` (variables outside `S ∪ T ∪ T'` are flipped when swapping `(x, y)`). -/
theorem claim19_counterexample :
    ∃ (f : (Fin 4 → Bool) → ℤ) (S T T' : Finset (Fin 4)) (x y : Fin 4 → Bool),
      Disjoint S T ∧ Disjoint S T' ∧ Disjoint T T' ∧
      diffOp f S (T ∪ T') x y ≠ diffOp f S T x y + diffOp f S T' y x := by
  let f : (Fin 4 → Bool) → ℤ := fun z ↦
    if z 0 = true ∧ z 2 = true ∧ z 3 = true then 1 else 0
  let S : Finset (Fin 4) := {0}
  let T : Finset (Fin 4) := {1}
  let T' : Finset (Fin 4) := {2}
  let x : Fin 4 → Bool := fun i ↦ i ≠ 1
  let y : Fin 4 → Bool := fun _ ↦ false
  refine ⟨f, S, T, T', x, y, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · have hL : diffOp f S (T ∪ T') x y = 1 := by
      simp only [diffOp_eq, f, S, T, T', x, y, mix_apply, mem_singleton, mem_union]
      decide
    have hR1 : diffOp f S T x y = 0 := by
      simp only [diffOp_eq, f, S, T, x, y, mix_apply, mem_singleton, mem_union]
      decide
    have hR2 : diffOp f S T' y x = 0 := by
      simp only [diffOp_eq, f, S, T', x, y, mix_apply, mem_singleton, mem_union]
      decide
    rw [hL, hR1, hR2]
    omega

omit [Fintype ι] in
theorem diffOp_empty_left (f : (∀ i, D i) → G) (T : Finset ι) (x y : ∀ i, D i) :
    diffOp f ∅ T x y = 0 := by
  simp only [diffOp_eq, mix_empty, empty_union]
  abel

omit [Fintype ι] in
theorem diffOp_empty_right (f : (∀ i, D i) → G) (S : Finset ι) (x y : ∀ i, D i) :
    diffOp f S ∅ x y = 0 := by
  rw [diffOp_symm]
  exact diffOp_empty_left f S x y

private theorem clog_half_add_one_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 ((m + 1) / 2) + 1 ≤ Nat.clog 2 m := by
  have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
  have hle : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  have hhalf : (m + 1) / 2 ≤ 2 ^ (Nat.clog 2 m - 1) := by omega
  have hclog : Nat.clog 2 ((m + 1) / 2) ≤ Nat.clog 2 m - 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr hhalf
  omega

/-- Output of Algorithm 2 (violating pair adaptive search): a singleton pair `(s, t)`, witness
assignments `(x', y')`, and the exact number of oracle queries made. -/
structure ViolatingPairResult (ι : Type*) (D : ι → Type*) where
  /-- First coordinate of the violating pair. -/
  s : ι
  /-- Second coordinate of the violating pair. -/
  t : ι
  /-- First witness assignment. -/
  x' : ∀ i, D i
  /-- Second witness assignment. -/
  y' : ∀ i, D i
  /-- Number of oracle queries made during the search. -/
  queries : ℕ

omit [Fintype ι] in
/-- Balanced split of a finset `A` with `2 ≤ A.card` into `(A₁, A₂)` with `A₁.card = A.card / 2`.
-/
private noncomputable def splitFinset (A : Finset ι) (hA : 2 ≤ A.card) :
    { p : Finset ι × Finset ι //
      p.1 ∪ p.2 = A ∧ Disjoint p.1 p.2 ∧
      p.1.Nonempty ∧ p.2.Nonempty ∧
      p.1.card = A.card / 2 ∧ p.2.card = A.card - A.card / 2 } := by
  have hex := Finset.exists_subset_card_eq (s := A) (n := A.card / 2) (by omega)
  let A₁ := Classical.choose hex
  have hA₁ : A₁ ⊆ A ∧ A₁.card = A.card / 2 := Classical.choose_spec hex
  let A₂ := A \ A₁
  have hun : A₁ ∪ A₂ = A := Finset.union_sdiff_of_subset hA₁.1
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_sdiff
  have hcard : A₁.card + A₂.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hcard₂ : A₂.card = A.card - A.card / 2 := by omega
  have hne₁ : A₁.Nonempty := Finset.card_pos.mp (by omega)
  have hne₂ : A₂.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨(A₁, A₂), hun, hdisj, hne₁, hne₂, hA₁.2, hcard₂⟩

omit [Fintype ι] in
/-- **Algorithm 2** (Violating pair adaptive search, using the unconditional Claim 19 update
`mix T₁ y x`): shrinks `T` and `S` by half via 4-query `diffOp` tests until both are singletons. -/
noncomputable def violatingPairSearch [DecidableEq G] (f : (∀ i, D i) → G)
    (S T : Finset ι) (hS : S.Nonempty) (hT : T.Nonempty) (x y : ∀ i, D i) :
    ViolatingPairResult ι D :=
  if hT2 : 2 ≤ T.card then
    let sp := splitFinset T hT2
    if diffOp f S sp.1.1 x y ≠ 0 then
      let res := violatingPairSearch f S sp.1.1 hS sp.2.2.2.1 x y
      ⟨res.s, res.t, res.x', res.y', res.queries + 4⟩
    else
      let res := violatingPairSearch f S sp.1.2 hS sp.2.2.2.2.1 (mix sp.1.1 y x) y
      ⟨res.s, res.t, res.x', res.y', res.queries + 4⟩
  else if hS2 : 2 ≤ S.card then
    let sp := splitFinset S hS2
    if diffOp f T sp.1.1 x y ≠ 0 then
      let res := violatingPairSearch f sp.1.1 T sp.2.2.2.1 hT x y
      ⟨res.s, res.t, res.x', res.y', res.queries + 4⟩
    else
      let res := violatingPairSearch f sp.1.2 T sp.2.2.2.2.1 hT (mix sp.1.1 y x) y
      ⟨res.s, res.t, res.x', res.y', res.queries + 4⟩
  else
    ⟨Classical.choose hS, Classical.choose hT, x, y, 0⟩
termination_by S.card + T.card
decreasing_by
  · have hc := (splitFinset T hT2).2.2.2.2.2.1; omega
  · have hc := (splitFinset T hT2).2.2.2.2.2.2; omega
  · have hc := (splitFinset S hS2).2.2.2.2.2.1; omega
  · have hc := (splitFinset S hS2).2.2.2.2.2.2; omega

omit [Fintype ι] in
/-- **Lemma 20 (correctness)**: If `S` and `T` are nonempty with `diffOp f S T x y ≠ 0`, then
`violatingPairSearch` returns `s ∈ S`, `t ∈ T`, and `(x', y')` with `diffOp f {s} {t} x' y' ≠ 0`.
-/
theorem lemma20_correct [DecidableEq G] (f : (∀ i, D i) → G)
    (S T : Finset ι) (hS : S.Nonempty) (hT : T.Nonempty) (x y : ∀ i, D i)
    (hdiff : diffOp f S T x y ≠ 0) :
    let res := violatingPairSearch f S T hS hT x y
    res.s ∈ S ∧ res.t ∈ T ∧ diffOp f {res.s} {res.t} res.x' res.y' ≠ 0 := by
  induction hn : S.card + T.card using Nat.strong_induction_on generalizing S T x y with
  | _ n ih =>
    dsimp only
    rw [violatingPairSearch]
    by_cases hT2 : 2 ≤ T.card
    · simp only [hT2, ↓reduceDIte]
      set sp := splitFinset T hT2
      by_cases h1 : diffOp f S sp.1.1 x y ≠ 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        have hlt : S.card + sp.1.1.card < n := by have := sp.2.2.2.2.2.1; omega
        have hrec := ih _ hlt S sp.1.1 hS sp.2.2.2.1 x y h1 rfl
        have hsub : sp.1.1 ⊆ T := fun a ha ↦ sp.2.1 ▸ Finset.mem_union_left _ ha
        exact ⟨hrec.1, hsub hrec.2.1, hrec.2.2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        have hlt : S.card + sp.1.2.card < n := by have := sp.2.2.2.2.2.2; omega
        have hzero : diffOp f S sp.1.1 x y = 0 := not_ne_iff.mp h1
        have hdiff2 : diffOp f S sp.1.2 (mix sp.1.1 y x) y ≠ 0 := by
          have hadd := claim19_general f S sp.1.1 sp.1.2 x y
          rw [sp.2.1, hzero, zero_add] at hadd
          rwa [← hadd]
        have hrec := ih _ hlt S sp.1.2 hS sp.2.2.2.2.1 (mix sp.1.1 y x) y hdiff2 rfl
        have hsub : sp.1.2 ⊆ T := fun a ha ↦ sp.2.1 ▸ Finset.mem_union_right _ ha
        exact ⟨hrec.1, hsub hrec.2.1, hrec.2.2⟩
    · simp only [hT2, ↓reduceDIte]
      by_cases hS2 : 2 ≤ S.card
      · simp only [hS2, ↓reduceDIte]
        set sp := splitFinset S hS2
        by_cases h2 : diffOp f T sp.1.1 x y ≠ 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
          have hlt : sp.1.1.card + T.card < n := by have := sp.2.2.2.2.2.1; omega
          have h2' : diffOp f sp.1.1 T x y ≠ 0 := by rwa [diffOp_symm]
          have hrec := ih _ hlt sp.1.1 T sp.2.2.2.1 hT x y h2' rfl
          have hsub : sp.1.1 ⊆ S := fun a ha ↦ sp.2.1 ▸ Finset.mem_union_left _ ha
          exact ⟨hsub hrec.1, hrec.2.1, hrec.2.2⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
          have hlt : sp.1.2.card + T.card < n := by have := sp.2.2.2.2.2.2; omega
          have hzero : diffOp f T sp.1.1 x y = 0 := not_ne_iff.mp h2
          have hdiff2 : diffOp f sp.1.2 T (mix sp.1.1 y x) y ≠ 0 := by
            rw [diffOp_symm]
            have hadd := claim19_general f T sp.1.1 sp.1.2 x y
            rw [sp.2.1, hzero, zero_add] at hadd
            rw [← hadd, diffOp_symm]
            exact hdiff
          have hrec := ih _ hlt sp.1.2 T sp.2.2.2.2.1 hT (mix sp.1.1 y x) y hdiff2 rfl
          have hsub : sp.1.2 ⊆ S := fun a ha ↦ sp.2.1 ▸ Finset.mem_union_right _ ha
          exact ⟨hsub hrec.1, hrec.2.1, hrec.2.2⟩
      · simp only [hS2, ↓reduceDIte]
        have hS1 : S.card = 1 := by have := Finset.card_pos.mpr hS; omega
        have hT1 : T.card = 1 := by have := Finset.card_pos.mpr hT; omega
        let s₀ : ι := Classical.choose hS
        let t₀ : ι := Classical.choose hT
        have hs : s₀ ∈ S := Classical.choose_spec hS
        have ht : t₀ ∈ T := Classical.choose_spec hT
        have hSeq : S = {s₀} := by
          rcases Finset.card_eq_one.mp hS1 with ⟨a, ha⟩
          have hsa : s₀ = a := by simpa [ha] using hs
          rw [ha, hsa]
        have hTeq : T = {t₀} := by
          rcases Finset.card_eq_one.mp hT1 with ⟨b, hb⟩
          have htb : t₀ = b := by simpa [hb] using ht
          rw [hb, htb]
        refine ⟨hs, ht, ?_⟩
        change diffOp f {s₀} {t₀} x y ≠ 0
        rwa [← hSeq, ← hTeq]

omit [Fintype ι] in
/-- **Lemma 20 (query bound)**: `violatingPairSearch` makes at most
`4 * (Nat.clog 2 S.card + Nat.clog 2 T.card)` oracle queries. -/
theorem lemma20_queries [DecidableEq G] (f : (∀ i, D i) → G)
    (S T : Finset ι) (hS : S.Nonempty) (hT : T.Nonempty) (x y : ∀ i, D i) :
    (violatingPairSearch f S T hS hT x y).queries ≤
      4 * (Nat.clog 2 S.card + Nat.clog 2 T.card) := by
  induction hn : S.card + T.card using Nat.strong_induction_on generalizing S T x y with
  | _ n ih =>
    rw [violatingPairSearch]
    by_cases hT2 : 2 ≤ T.card
    · simp only [hT2, ↓reduceDIte]
      set sp := splitFinset T hT2
      by_cases h1 : diffOp f S sp.1.1 x y ≠ 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        have hcard1 := sp.2.2.2.2.2.1
        have hlt : S.card + sp.1.1.card < n := by omega
        have hrec := ih _ hlt S sp.1.1 hS sp.2.2.2.1 x y rfl
        have hclog : Nat.clog 2 sp.1.1.card + 1 ≤ Nat.clog 2 T.card := by
          have hmono : Nat.clog 2 sp.1.1.card ≤ Nat.clog 2 ((T.card + 1) / 2) :=
            Nat.clog_mono_right 2 (by omega)
          have hstep := clog_half_add_one_le hT2
          omega
        dsimp only [sp] at hrec hclog ⊢
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        have hcard2 := sp.2.2.2.2.2.2
        have hlt : S.card + sp.1.2.card < n := by omega
        have hrec := ih _ hlt S sp.1.2 hS sp.2.2.2.2.1 (mix sp.1.1 y x) y rfl
        have hclog : Nat.clog 2 sp.1.2.card + 1 ≤ Nat.clog 2 T.card := by
          have hmono : Nat.clog 2 sp.1.2.card ≤ Nat.clog 2 ((T.card + 1) / 2) :=
            Nat.clog_mono_right 2 (by omega)
          have hstep := clog_half_add_one_le hT2
          omega
        dsimp only [sp] at hrec hclog ⊢
        omega
    · simp only [hT2, ↓reduceDIte]
      by_cases hS2 : 2 ≤ S.card
      · simp only [hS2, ↓reduceDIte]
        set sp := splitFinset S hS2
        by_cases h2 : diffOp f T sp.1.1 x y ≠ 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
          have hcard1 := sp.2.2.2.2.2.1
          have hlt : sp.1.1.card + T.card < n := by omega
          have hrec := ih _ hlt sp.1.1 T sp.2.2.2.1 hT x y rfl
          have hclog : Nat.clog 2 sp.1.1.card + 1 ≤ Nat.clog 2 S.card := by
            have hmono : Nat.clog 2 sp.1.1.card ≤ Nat.clog 2 ((S.card + 1) / 2) :=
              Nat.clog_mono_right 2 (by omega)
            have hstep := clog_half_add_one_le hS2
            omega
          dsimp only [sp] at hrec hclog ⊢
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
          have hcard2 := sp.2.2.2.2.2.2
          have hlt : sp.1.2.card + T.card < n := by omega
          have hrec := ih _ hlt sp.1.2 T sp.2.2.2.2.1 hT (mix sp.1.1 y x) y rfl
          have hclog : Nat.clog 2 sp.1.2.card + 1 ≤ Nat.clog 2 S.card := by
            have hmono : Nat.clog 2 sp.1.2.card ≤ Nat.clog 2 ((S.card + 1) / 2) :=
              Nat.clog_mono_right 2 (by omega)
            have hstep := clog_half_add_one_le hS2
            omega
          dsimp only [sp] at hrec hclog ⊢
          omega
      · simp only [hS2, ↓reduceDIte]
        omega

end Claim19AndAlg2

end Papers.lipics_icalp_2021_33
