module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Nonstandard proof of
   combined sum and product structure in IP$^{*}$ sets", arXiv:2110.09285 (v1),
   https://arxiv.org/abs/2110.09285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.UltrafilterTopology
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence

import Mathlib.Topology.Algebra.Semigroup

/-!
# Nonstandard Star Calculus, Compact $u$-Semigroups, and Ordered Sum Subsystems

This module formalizes Section 1 of Sayan Goswami, *"Nonstandard proof of combined sum and
product structure in $\mathrm{IP}^*$ sets"* (`arXiv:2110.09285v1`), under standard Lean axioms:

1. **Ordered sum subsystems (`IsOrderedSumSubsystem`, `IsOrderedSumSubsystemNat`)**:
   Strict block-ordered sum subsystems $\langle y_n \rangle$ of $\langle x_n \rangle$ with nonempty
   finite index blocks $H_n$ satisfying $\max H_n < \min H_{n+1}$ and $y_n = \sum_{t \in H_n} x_t$,
   reflexivity, transitivity, comparison with `Hindman.IsSumSubsystem`, preservation of finite sums
   `Hindman.FS`, and a strict separation counterexample showing block-disjointness alone does not
   imply strict block ordering.
2. **Nonstandard star-map calculus and transfer (`sigmaSet`, `starSubtypeEquiv`, `starMapSubset`,
   `transfer_boundedFormula`)**:
   Pointwise image ${}^\sigma A \subseteq {}^* A$ and strict inclusion
   ${}^\sigma A \subsetneq {}^* A \iff A\text{ infinite}$ in saturated ultrapowers, monotonicity,
   finite Cartesian powers ${}^*(A^k) = ({}^* A)^k \subseteq ({}^* A)^k$, function extensions
   ${}^* f : {}^* A \to {}^* B$ with standard evaluation, injective ground-semigroup embedding,
   first-order elementary transfer on `FirstOrder.Language.Ultrapower`, and internal-set
   downward/upward transfer identities.
3. **Generated ultrafilters, $u$-equivalence, and compact $u$-semigroups
   (`IsMulCompactUSemigroup`, `IsAddCompactUSemigroup`)**:
   Set-comprehension characterization of $\mathcal{U}_\alpha$, $u$-equivalence, shift preimage
   correspondence $x^{-1} A \in \mathcal{U}_\alpha \iff A \in \mathcal{U}_{x \cdot \alpha}$, the
   three-axiom compact $u$-semigroup property, derivation of ultrafilter surjectivity from
   $u$-compactness and Stone--Čech density, the homeomorphism and semigroup isomorphism
   ${}^* S / {\sim} \simeq \beta S$, existence of $u$-idempotents, and the $u$-idempotent
   characterization of $\mathrm{IP}^*$ sets.

## Main declarations

- **Ordered sum subsystems**: `Papers.arxiv_2110_09285.IsOrderedSumSubsystem`,
  `Papers.arxiv_2110_09285.IsOrderedSumSubsystem.toIsSumSubsystem`,
  `Papers.arxiv_2110_09285.IsOrderedSumSubsystem.fs_subset`,
  `Papers.arxiv_2110_09285.exists_isSumSubsystem_not_isOrderedSumSubsystem`,
  `Papers.arxiv_2110_09285.IsOrderedSumSubsystemNat`.
- **Nonstandard `*`-map & transfer**: `Papers.arxiv_2110_09285.sigmaSet`,
  `Papers.arxiv_2110_09285.sigmaSet_subset_starSet`,
  `Papers.arxiv_2110_09285.sigmaSet_ssubset_starSet_iff_infinite`,
  `Papers.arxiv_2110_09285.starTupleSet_pi_univ`,
  `Papers.arxiv_2110_09285.starTupleSet_pi_univ_subset`,
  `Papers.arxiv_2110_09285.starSubtypeEquiv`, `Papers.arxiv_2110_09285.starMapSubset`,
  `Papers.arxiv_2110_09285.constMulHom`, `Papers.arxiv_2110_09285.transfer_boundedFormula`,
  `Papers.arxiv_2110_09285.transfer_formula`,
  `Papers.arxiv_2110_09285.exists_mem_starSet_iff`,
  `Papers.arxiv_2110_09285.starLift_add_starDiag_mem_iff_mem_starSet`.
- **Compact $u$-semigroups & quotient $\beta S$**:
  `Papers.arxiv_2110_09285.generatedUltrafilter_sets_eq`,
  `Papers.arxiv_2110_09285.mem_generatedUltrafilter_leftPreimageSet_iff`,
  `Papers.arxiv_2110_09285.IsMulCompactUSemigroup`,
  `Papers.arxiv_2110_09285.IsAddCompactUSemigroup`,
  `Papers.arxiv_2110_09285.isAddCompactUSemigroup_of_isSaturatedUltrapower`,
  `Papers.arxiv_2110_09285.IsAddCompactUSemigroup.uQuotientHomeomorph`,
  `Papers.arxiv_2110_09285.IsAddCompactUSemigroup.uQuotientMap_add`,
  `Papers.arxiv_2110_09285.IsAddCompactUSemigroup.mk_add_mk_iff`,
  `Papers.arxiv_2110_09285.IsAddCompactUSemigroup.uQuotientAddEquiv`,
  `Papers.arxiv_2110_09285.IsAddCompactUSemigroup.exists_isAddUIdempotent`,
  `Papers.arxiv_2110_09285.IsAddCompactUSemigroup.isIPStar_iff_forall_isAddUIdempotent`.

## Source correspondence

`main.tex` (`arXiv:2110.09285v1`, Section 1):
- Lines 60–65 (sum subsystem definition): `IsOrderedSumSubsystem`, `IsOrderedSumSubsystemNat`.
- Lines 86–106 (Proposition on properties 1–8 of the `*` map and transfer principle): `sigmaSet`,
  `sigmaSet_subset_starSet`, `sigmaSet_ssubset_starSet_iff_infinite`, `starSet_mono_iff`,
  `starTupleSet_pi_univ`, `starTupleSet_pi_univ_subset`, `starSubtypeEquiv`, `starMapSubset`,
  `starMapSubset_const`, `starMapSubset_apply_ground`, `constMulHom`, `constMulHom_injective`,
  `transfer_boundedFormula`, `transfer_formula`, `transfer_sentence`.
- Lines 148–156 (Definition of $\mathcal{U}_\alpha$ and Proposition that $\sim$ is an equivalence
  relation on ${}^* S$): `generatedUltrafilter_sets_eq`, `equivalence_uEquiv`,
  `uEquiv_const_mul`, `uEquiv_const_add`.
- Lines 161–178 (Definition of compact $u$-semigroup, quotient homeomorphism ${}^* S / {\sim}
  \simeq \beta S$, $u$-idempotents, and $\mathrm{IP}^*$ membership): `IsMulCompactUSemigroup`,
  `IsAddCompactUSemigroup`, `isMulCompactUSemigroup_of_isSaturatedUltrapower`,
  `isAddCompactUSemigroup_of_isSaturatedUltrapower`,
  `IsAddCompactUSemigroup.uQuotientHomeomorph`, `IsAddCompactUSemigroup.uQuotientAddEquiv`,
  `IsAddCompactUSemigroup.exists_isAddUIdempotent`,
  `IsAddCompactUSemigroup.isIPStar_iff_forall_isAddUIdempotent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_09285

open Filter Set Topology
open scoped Finset PaperLib.UltrafilterSemigroup

/-! ### 1. Strictly Ordered Sum Subsystems -/

/-- A sequence $y : \mathbb{N} \to \mathbb{N}_+$ is an ordered sum subsystem of
$x : \mathbb{N} \to \mathbb{N}_+$ if there exist nonempty finite index blocks
$H : \mathbb{N} \to \mathrm{Finset}\,\mathbb{N}$ such that $\max H_n < \min H_{n+1}$ and
$y_n = \sum_{t \in H_n} x_t$ for every $n \in \mathbb{N}$. -/
def IsOrderedSumSubsystem (x y : Stream' ℕ+) : Prop :=
  ∃ (H : ℕ → Finset ℕ) (hne : ∀ n : ℕ, (H n).Nonempty),
    (∀ n : ℕ, (H n).max' (hne n) < (H (n + 1)).min' (hne (n + 1))) ∧
    ∀ n : ℕ, ∑ t ∈ H n, (x.get t : ℕ) = (y.get n : ℕ)

/-- Definitional characterization of `IsOrderedSumSubsystem`. -/
theorem isOrderedSumSubsystem_def (x y : Stream' ℕ+) :
    IsOrderedSumSubsystem x y =
      (∃ (H : ℕ → Finset ℕ) (hne : ∀ n : ℕ, (H n).Nonempty),
        (∀ n : ℕ, (H n).max' (hne n) < (H (n + 1)).min' (hne (n + 1))) ∧
        ∀ n : ℕ, ∑ t ∈ H n, (x.get t : ℕ) = (y.get n : ℕ)) :=
  (rfl)

/-- Unfolding equivalence for `IsOrderedSumSubsystem`. -/
@[simp, grind =]
theorem isOrderedSumSubsystem_iff {x y : Stream' ℕ+} :
    IsOrderedSumSubsystem x y ↔
      ∃ (H : ℕ → Finset ℕ) (hne : ∀ n : ℕ, (H n).Nonempty),
        (∀ n : ℕ, (H n).max' (hne n) < (H (n + 1)).min' (hne (n + 1))) ∧
        ∀ n : ℕ, ∑ t ∈ H n, (x.get t : ℕ) = (y.get n : ℕ) :=
  Iff.rfl

/-- Elementwise characterization of `IsOrderedSumSubsystem` via strict inequality between
consecutive index blocks. -/
theorem isOrderedSumSubsystem_iff_forall_lt {x y : Stream' ℕ+} :
    IsOrderedSumSubsystem x y ↔
      ∃ H : ℕ → Finset ℕ,
        (∀ n : ℕ, (H n).Nonempty) ∧
        (∀ n : ℕ, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧
        ∀ n : ℕ, ∑ t ∈ H n, (x.get t : ℕ) = (y.get n : ℕ) := by
  constructor
  · rintro ⟨H, hne, hlt, hsum⟩
    refine ⟨H, hne, fun n a ha b hb ↦ ?_, hsum⟩
    exact lt_of_le_of_lt (Finset.le_max' (H n) a ha)
      (lt_of_lt_of_le (hlt n) (Finset.min'_le (H (n + 1)) b hb))
  · rintro ⟨H, hne, hlt, hsum⟩
    refine ⟨H, hne, fun n ↦ ?_, hsum⟩
    exact hlt n _ (Finset.max'_mem (H n) (hne n)) _ (Finset.min'_mem (H (n + 1)) (hne (n + 1)))

private lemma block_lt_of_succ_lt {H : ℕ → Finset ℕ} (hne : ∀ n : ℕ, (H n).Nonempty)
    (hlt : ∀ n : ℕ, (H n).max' (hne n) < (H (n + 1)).min' (hne (n + 1)))
    {i j : ℕ} (hij : i < j) :
    (H i).max' (hne i) < (H j).min' (hne j) := by
  induction hij with
  | refl => exact hlt i
  | @step m _ ih =>
    have hmin_le_max : (H m).min' (hne m) ≤ (H m).max' (hne m) :=
      Finset.min'_le (H m) _ (Finset.max'_mem (H m) (hne m))
    exact lt_trans (lt_of_lt_of_le ih hmin_le_max) (hlt m)

/-- Every sequence $x : \mathbb{N} \to \mathbb{N}_+$ is an ordered sum subsystem of itself via
singleton blocks $H_n = \{n\}$. -/
@[refl]
theorem IsOrderedSumSubsystem.refl (x : Stream' ℕ+) : IsOrderedSumSubsystem x x :=
  ⟨fun n ↦ {n}, fun n ↦ Finset.singleton_nonempty n, fun n ↦ by simp, fun n ↦ by simp⟩

/-- Ordered sum subsystems compose transitively. -/
@[trans]
theorem IsOrderedSumSubsystem.trans {x y z : Stream' ℕ+}
    (hxy : IsOrderedSumSubsystem x y) (hyz : IsOrderedSumSubsystem y z) :
    IsOrderedSumSubsystem x z := by
  obtain ⟨H, hHne, hHlt, hHsum⟩ := hxy
  obtain ⟨K, hKne, hKlt, hKsum⟩ := hyz
  let L : ℕ → Finset ℕ := fun n ↦ (K n).biUnion H
  have hLne : ∀ n : ℕ, (L n).Nonempty := fun n ↦ by
    obtain ⟨k, hk⟩ := hKne n
    obtain ⟨t, ht⟩ := hHne k
    exact ⟨t, Finset.mem_biUnion.mpr ⟨k, hk, ht⟩⟩
  refine isOrderedSumSubsystem_iff_forall_lt.mpr ⟨L, hLne, fun n a ha b hb ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.mp hb
    have hij : i < j := lt_of_le_of_lt (Finset.le_max' (K n) i hi)
      (lt_of_lt_of_le (hKlt n) (Finset.min'_le (K (n + 1)) j hj))
    exact lt_of_le_of_lt (Finset.le_max' (H i) a hai)
      (lt_of_lt_of_le (block_lt_of_succ_lt hHne hHlt hij) (Finset.min'_le (H j) b hbj))
  · have hdisj : ((K n : Set ℕ)).PairwiseDisjoint H := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun t hti htj ↦ ?_
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Nat.lt_irrefl t <| lt_of_le_of_lt (Finset.le_max' (H i) t hti)
          (lt_of_lt_of_le (block_lt_of_succ_lt hHne hHlt hlt) (Finset.min'_le (H j) t htj))
      · exact hij rfl
      · exact Nat.lt_irrefl t <| lt_of_le_of_lt (Finset.le_max' (H j) t htj)
          (lt_of_lt_of_le (block_lt_of_succ_lt hHne hHlt hgt) (Finset.min'_le (H i) t hti))
    dsimp only [L]
    rw [Finset.sum_biUnion hdisj]
    have hcongr : ∀ k ∈ K n, ∑ t ∈ H k, (x.get t : ℕ) = (y.get k : ℕ) := fun k _ ↦ hHsum k
    rw [Finset.sum_congr rfl hcongr, hKsum n]

/-- Every ordered sum subsystem is a `Hindman.IsSumSubsystem` with pairwise disjoint finite index
blocks. -/
theorem IsOrderedSumSubsystem.toIsSumSubsystem {x y : Stream' ℕ+}
    (h : IsOrderedSumSubsystem x y) : Hindman.IsSumSubsystem x y := by
  obtain ⟨H, hne, hlt, hsum⟩ := h
  refine ⟨H, hne, fun i j hij ↦ Finset.disjoint_left.mpr fun t hti htj ↦ ?_, hsum⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact Nat.lt_irrefl t <| lt_of_le_of_lt (Finset.le_max' (H i) t hti)
      (lt_of_lt_of_le (block_lt_of_succ_lt hne hlt h) (Finset.min'_le (H j) t htj))
  · exact hij rfl
  · exact Nat.lt_irrefl t <| lt_of_le_of_lt (Finset.le_max' (H j) t htj)
      (lt_of_lt_of_le (block_lt_of_succ_lt hne hlt h) (Finset.min'_le (H i) t hti))

/-- Every finite sum of an ordered sum subsystem $y$ of $x$ belongs to $\mathrm{FS}(x)$. -/
theorem IsOrderedSumSubsystem.fs_subset {x y : Stream' ℕ+}
    (h : IsOrderedSumSubsystem x y) {s : ℕ+} (hs : Hindman.FS y s) : Hindman.FS x s :=
  h.toIsSumSubsystem.fs_subset hs

/-- Strictness witness: `IsOrderedSumSubsystem` is strictly stronger than
`Hindman.IsSumSubsystem`. -/
theorem exists_isSumSubsystem_not_isOrderedSumSubsystem :
    ∃ x y : Stream' ℕ+, Hindman.IsSumSubsystem x y ∧ ¬ IsOrderedSumSubsystem x y := by
  let x : Stream' ℕ+ := fun n ↦ ⟨2 ^ n, by positivity⟩
  let swap : ℕ → ℕ := fun n ↦ if n = 0 then 1 else if n = 1 then 0 else n
  let y : Stream' ℕ+ := fun n ↦ x.get (swap n)
  refine ⟨x, y, ?_, ?_⟩
  · refine ⟨fun n ↦ {swap n}, fun n ↦ Finset.singleton_nonempty _, fun i j hij ↦ ?_,
      fun n ↦ by simp [y, Stream'.get]⟩
    simp only [Finset.disjoint_singleton]
    intro heq
    apply hij
    dsimp [swap] at heq
    split_ifs at heq <;> omega
  · rintro ⟨H, hne, hlt, hsum⟩
    have h1 := hsum 1
    change ∑ t ∈ H 1, 2 ^ t = 1 at h1
    have ht1 : ∀ t ∈ H 1, t = 0 := by
      intro t ht
      have hle : 2 ^ t ≤ 1 := h1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ht
      by_contra hne0
      have hge : 2 ≤ 2 ^ t := le_self_pow₀ (by norm_num) hne0
      omega
    have hmin1 : (H 1).min' (hne 1) = 0 := ht1 _ (Finset.min'_mem (H 1) (hne 1))
    have hbad : (H 0).max' (hne 0) < (H 1).min' (hne 1) := hlt 0
    rw [hmin1] at hbad
    exact Nat.not_lt_zero _ hbad

/-- Natural-number (`0`-inclusive) analogue of `IsOrderedSumSubsystem` for streams in `ℕ`. -/
def IsOrderedSumSubsystemNat (x y : Stream' ℕ) : Prop :=
  ∃ (H : ℕ → Finset ℕ) (hne : ∀ n : ℕ, (H n).Nonempty),
    (∀ n : ℕ, (H n).max' (hne n) < (H (n + 1)).min' (hne (n + 1))) ∧
    ∀ n : ℕ, ∑ t ∈ H n, x.get t = y.get n

/-- Definitional characterization of `IsOrderedSumSubsystemNat`. -/
theorem isOrderedSumSubsystemNat_def (x y : Stream' ℕ) :
    IsOrderedSumSubsystemNat x y =
      (∃ (H : ℕ → Finset ℕ) (hne : ∀ n : ℕ, (H n).Nonempty),
        (∀ n : ℕ, (H n).max' (hne n) < (H (n + 1)).min' (hne (n + 1))) ∧
        ∀ n : ℕ, ∑ t ∈ H n, x.get t = y.get n) :=
  (rfl)

/-- Unfolding equivalence for `IsOrderedSumSubsystemNat`. -/
@[simp, grind =]
theorem isOrderedSumSubsystemNat_iff {x y : Stream' ℕ} :
    IsOrderedSumSubsystemNat x y ↔
      ∃ (H : ℕ → Finset ℕ) (hne : ∀ n : ℕ, (H n).Nonempty),
        (∀ n : ℕ, (H n).max' (hne n) < (H (n + 1)).min' (hne (n + 1))) ∧
        ∀ n : ℕ, ∑ t ∈ H n, x.get t = y.get n :=
  Iff.rfl

/-! ### 2. Nonstandard `*`-Map Properties and Transfer -/

section StarCalculus

universe u v w

variable {I : Type v} (U : Ultrafilter I) {S : Type u}

/-- The pointwise standard image ${}^\sigma A = \{{}^* x \mid x \in A\} \subseteq {}^* S$ of a
subset $A \subseteq S$. -/
def sigmaSet (A : Set S) : Set (Germ (U : Filter I) S) :=
  (fun x : S ↦ (x : Germ (U : Filter I) S)) '' A

/-- Definitional characterization of `sigmaSet`. -/
theorem sigmaSet_def (A : Set S) :
    sigmaSet U A = (fun x : S ↦ (x : Germ (U : Filter I) S)) '' A :=
  (rfl)

/-- Membership characterization for `sigmaSet`. -/
@[simp, grind =]
theorem mem_sigmaSet_iff {A : Set S} {α : Germ (U : Filter I) S} :
    α ∈ sigmaSet U A ↔ ∃ x ∈ A, (x : Germ (U : Filter I) S) = α :=
  Iff.rfl

/-- For every subset $A \subseteq S$, the standard image ${}^\sigma A$ is contained in the
internal extension ${}^* A$. -/
theorem sigmaSet_subset_starSet (A : Set S) :
    sigmaSet U A ⊆ U.starSet A :=
  U.image_const_subset_starSet A

/-- In a saturated ultrapower ${}^* S$, the inclusion ${}^\sigma A \subseteq {}^* A$ is strict if
and only if $A$ is infinite. -/
theorem sigmaSet_ssubset_starSet_iff_infinite {U : Ultrafilter I}
    (hU : U.IsSaturatedUltrapower S) (A : Set S) :
    sigmaSet U A ⊂ U.starSet A ↔ A.Infinite := by
  constructor
  · intro hss hfin
    exact hss.ne (U.starSet_eq_image_of_finite hfin).symm
  · exact fun hinf ↦ hU.image_ssubset_starSet_of_infinite hinf

/-- In a saturated ultrapower ${}^* S$, ${}^\sigma A = {}^* A$ if and only if $A$ is finite. -/
theorem sigmaSet_eq_starSet_iff_finite {U : Ultrafilter I}
    (hU : U.IsSaturatedUltrapower S) (A : Set S) :
    sigmaSet U A = U.starSet A ↔ A.Finite := by
  constructor
  · intro heq
    by_contra hinf
    exact ((sigmaSet_ssubset_starSet_iff_infinite hU A).mpr hinf).ne heq
  · exact fun hfin ↦ (U.starSet_eq_image_of_finite hfin).symm

/-- Monotonicity and reflection of subset inclusion under the internal star extension:
${}^* A \subseteq {}^* B$ holds if and only if $A \subseteq B$. -/
theorem starSet_mono_iff {A B : Set S} :
    U.starSet A ⊆ U.starSet B ↔ A ⊆ B :=
  U.starSet_subset_starSet_iff

/-- For every $A \subseteq S$ and $k \in \mathbb{N}$, the internal $k$-tuple extension
${}^*(A^k)$ coincides with $({}^* A)^k$. -/
theorem starTupleSet_pi_univ (A : Set S) (k : ℕ) :
    U.starTupleSet (Set.pi Set.univ fun _ : Fin k ↦ A) =
      Set.pi Set.univ fun _ : Fin k ↦ U.starSet A := by
  ext x
  obtain ⟨f, rfl⟩ := U.exists_tuple_rep x
  simp only [Ultrafilter.coe_mem_starTupleSet, Set.mem_pi, Set.mem_univ, forall_true_left,
    Filter.eventually_all, Ultrafilter.coe_mem_starSet]

/-- Inclusion ${}^*(A^k) \subseteq ({}^* A)^k$ for every subset $A \subseteq S$ and
$k \in \mathbb{N}$. -/
theorem starTupleSet_pi_univ_subset (A : Set S) (k : ℕ) :
    U.starTupleSet (Set.pi Set.univ fun _ : Fin k ↦ A) ⊆
      Set.pi Set.univ fun _ : Fin k ↦ U.starSet A :=
  (starTupleSet_pi_univ U A k).subset

/-- Canonical equivalence between the ultrapower `Germ (U : Filter I) A` of a subtype $A \subseteq
S$ and the internal subset `U.starSet A`. -/
noncomputable def starSubtypeEquiv (A : Set S) :
    Germ (U : Filter I) A ≃ U.starSet A := by
  classical
  refine Equiv.ofBijective
    (fun z ↦ ⟨z.map Subtype.val, ?_⟩) ⟨?_, ?_⟩
  · induction z using Germ.inductionOn with
    | h g => exact (U.coe_mem_starSet _).mpr (Filter.Eventually.of_forall fun i ↦ (g i).2)
  · intro z₁ z₂ h
    induction z₁ using Germ.inductionOn with
    | h g₁ =>
      induction z₂ using Germ.inductionOn with
      | h g₂ =>
        have hv : ((fun i ↦ (g₁ i).1) : Germ (U : Filter I) S) =
            ((fun i ↦ (g₂ i).1) : Germ (U : Filter I) S) := Subtype.ext_iff.mp h
        exact Germ.coe_eq.mpr ((Germ.coe_eq.mp hv).mono fun _ hi ↦ Subtype.ext hi)
  · rintro ⟨α, hα⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · simp at hα
    · induction α using Germ.inductionOn with
      | h f =>
        have hf : ∀ᶠ i in U, f i ∈ A := (U.coe_mem_starSet f).mp hα
        let g : I → A := fun i ↦ if hi : f i ∈ A then ⟨f i, hi⟩ else ⟨a₀, ha₀⟩
        refine ⟨(g : Germ (U : Filter I) A), Subtype.ext ?_⟩
        change ((fun i ↦ (g i).1) : Germ (U : Filter I) S) = (f : Germ (U : Filter I) S)
        refine Germ.coe_eq.mpr (hf.mono fun i hi ↦ ?_)
        dsimp only [g]
        split_ifs
        rfl

/-- Underlying germ of `starSubtypeEquiv U A z` is `z.map Subtype.val`. -/
@[simp, grind =]
theorem starSubtypeEquiv_coe_val {A : Set S} (z : Germ (U : Filter I) A) :
    ((starSubtypeEquiv U A z : U.starSet A) : Germ (U : Filter I) S) = z.map Subtype.val :=
  (rfl)

/-- Evaluating `starSubtypeEquiv` on a standard element `x : A` gives the standard germ
`(x.1 : Germ (U : Filter I) S)`. -/
@[simp, grind =]
theorem starSubtypeEquiv_const {A : Set S} (x : A) :
    starSubtypeEquiv U A (x : Germ (U : Filter I) A) =
      ⟨(x.1 : Germ (U : Filter I) S), (U.const_mem_starSet).mpr x.2⟩ :=
  (rfl)

/-- Every function $f : A \to B$ between subsets $A \subseteq S_1$ and $B \subseteq S_2$ extends
to a nonstandard function ${}^* f : {}^* A \to {}^* B$. -/
noncomputable def starMapSubset {S₁ : Type u} {S₂ : Type w} {A : Set S₁} {B : Set S₂}
    (f : A → B) : U.starSet A → U.starSet B :=
  fun α ↦ starSubtypeEquiv U B (((starSubtypeEquiv U A).symm α).map f)

/-- Definitional characterization of `starMapSubset`. -/
theorem starMapSubset_def {S₁ : Type u} {S₂ : Type w} {A : Set S₁} {B : Set S₂} (f : A → B) :
    starMapSubset U f =
      fun α ↦ starSubtypeEquiv U B (((starSubtypeEquiv U A).symm α).map f) :=
  (rfl)

/-- For any function $f : A \to B$ and any $x \in A$, one has ${}^* f({}^* x) = {}^*(f(x))$. -/
@[simp, grind =]
theorem starMapSubset_const {S₁ : Type u} {S₂ : Type w} {A : Set S₁} {B : Set S₂}
    (f : A → B) (x : A) :
    starMapSubset U f ⟨(x.1 : Germ (U : Filter I) S₁), (U.const_mem_starSet).mpr x.2⟩ =
      ⟨((f x).1 : Germ (U : Filter I) S₂), (U.const_mem_starSet).mpr (f x).2⟩ := by
  have hsymm : (starSubtypeEquiv U A).symm
      ⟨(x.1 : Germ (U : Filter I) S₁), (U.const_mem_starSet).mpr x.2⟩ =
      (x : Germ (U : Filter I) A) :=
    (starSubtypeEquiv U A).symm_apply_eq.mpr (starSubtypeEquiv_const U x).symm
  change starSubtypeEquiv U B
    (((starSubtypeEquiv U A).symm
      ⟨(x.1 : Germ (U : Filter I) S₁), (U.const_mem_starSet).mpr x.2⟩).map f) = _
  rw [hsymm, Germ.map_const, starSubtypeEquiv_const]

/-- The standard embedding $s \mapsto {}^* s$ of a semigroup $(S, \cdot)$ into $({}^* S, \cdot)$
is an injective multiplicative homomorphism identifying $S$ with its standard copy in ${}^* S$. -/
def constMulHom (S : Type u) [Mul S] : S →ₙ* Germ (U : Filter I) S where
  toFun s := (s : Germ (U : Filter I) S)
  map_mul' _ _ := rfl

/-- Evaluating `constMulHom` returns the constant germ `(s : Germ (U : Filter I) S)`. -/
@[simp, grind =]
theorem constMulHom_apply [Mul S] (s : S) :
    constMulHom U S s = (s : Germ (U : Filter I) S) :=
  (rfl)

/-- `constMulHom` is injective on every semigroup `(S, ·)`. -/
theorem constMulHom_injective [Mul S] :
    Function.Injective (constMulHom U S) :=
  Germ.const_injective

/-- Membership of `constMulHom U S x` in `U.starSet A` is equivalent to `x ∈ A`. -/
theorem constMulHom_mem_starSet_iff [Mul S] {A : Set S} {x : S} :
    constMulHom U S x ∈ U.starSet A ↔ x ∈ A := by
  rw [constMulHom_apply, Ultrafilter.const_mem_starSet]

/-- Under the ground-set embedding `constMulHom`, for subsets $A, B \subseteq S$ of a semigroup
$S$, $f : A \to B$, and $x \in A$, the underlying germ of ${}^* f(x)$ equals the embedded value
$f(x)$. -/
theorem starMapSubset_apply_ground [Mul S] {A B : Set S} (f : A → B) (x : A) :
    ((starMapSubset U f ⟨constMulHom U S x.1, (constMulHom_mem_starSet_iff U).mpr x.2⟩ :
        U.starSet B) :
      Germ (U : Filter I) S) = constMulHom U S (f x).1 := by
  have heq : (⟨constMulHom U S x.1, (constMulHom_mem_starSet_iff U).mpr x.2⟩ : U.starSet A) =
      ⟨(x.1 : Germ (U : Filter I) S), (U.const_mem_starSet).mpr x.2⟩ :=
    Subtype.ext (constMulHom_apply U x.1)
  rw [heq, starMapSubset_const, constMulHom_apply]

/-- First-order Transfer Principle for bounded elementary formulas: for any language
$\mathcal{L}$, structure $M$, parameter assignment $v$, tuple $x_1, \dots, x_n \in M$, and bounded
formula $\varphi$, $\varphi$ holds in $M$ if and only if $\varphi$ holds in the ultrapower
${}^* M$ at ${}^* v, {}^* x_1, \dots, {}^* x_n$. -/
theorem transfer_boundedFormula {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    φ.Realize v xs ↔
      φ.Realize (FirstOrder.Language.Ultrapower.const U ∘ v)
        (FirstOrder.Language.Ultrapower.const U ∘ xs) :=
  (FirstOrder.Language.Ultrapower.boundedFormula_realize_const (L := L) (M := M) U φ v xs).symm

/-- First-order Transfer Principle for arbitrary elementary formulas $\varphi$. -/
theorem transfer_formula {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {α : Type w} (φ : L.Formula α) (v : α → M) :
    φ.Realize v ↔ φ.Realize (FirstOrder.Language.Ultrapower.const U ∘ v) :=
  (FirstOrder.Language.Ultrapower.formula_realize_const (L := L) (M := M) U φ v).symm

/-- First-order Transfer Principle for elementary sentences $\sigma$. -/
theorem transfer_sentence {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    (σ : L.Sentence) :
    M ⊨ σ ↔ FirstOrder.Language.Ultrapower U M ⊨ σ :=
  (FirstOrder.Language.Ultrapower.sentence_realize_iff (L := L) (M := M) U σ).symm

/-- Existential downward/upward transfer on internal star sets: $\exists \alpha \in {}^* A$ holds
if and only if $\exists x \in A$. -/
theorem exists_mem_starSet_iff {A : Set S} :
    (∃ α : Germ (U : Filter I) S, α ∈ U.starSet A) ↔ ∃ x : S, x ∈ A :=
  U.starSet_nonempty_iff

/-- Iterated-ultrapower transfer identity: $\alpha \cdot {}^*\beta \in {}^{**} A$ in
${}^{**} S$ is equivalent to $\alpha \in {}^*\{x \in S \mid {}^* x \cdot \beta \in {}^* A\}$. -/
@[to_additive
  /-- Iterated-ultrapower additive transfer identity: $\alpha + {}^*\beta \in {}^{**} A$ in
  ${}^{**} S$ is equivalent to $\alpha \in {}^*\{x \in S \mid {}^* x + \beta \in {}^* A\}$. -/]
theorem starLift_mul_starDiag_mem_iff_mem_starSet [Mul S]
    {α β : Germ (U : Filter I) S} {A : Set S} :
    Ultrafilter.starLift U U α * Ultrafilter.starDiag U U β ∈ U.starSet (U.starSet A) ↔
      α ∈ U.starSet {x : S | (x : Germ (U : Filter I) S) * β ∈ U.starSet A} := by
  induction α using Germ.inductionOn with
  | h f =>
    rw [Ultrafilter.starLift_coe_mul_starDiag_mem_starSet_starSet_iff, Ultrafilter.coe_mem_starSet]
    rfl

/-- Upward transfer of a shifted nonstandard element into the second ultrapower: for $t \in S$
and $\alpha \in {}^* S$, $t \cdot {}^*\alpha \in {}^{**} A$ holds if and only if
$t \cdot \alpha \in {}^* A$. -/
@[to_additive
  /-- Upward transfer of an additively shifted nonstandard element into the second ultrapower: for
  $t \in S$ and $\alpha \in {}^* S$, $t + {}^*\alpha \in {}^{**} A$ holds if and only if
  $t + \alpha \in {}^* A$. -/]
theorem const_mul_starDiag_mem_starSet_starSet_iff [Mul S]
    (t : S) {α : Germ (U : Filter I) S} {A : Set S} :
    Ultrafilter.starLift U U (t : Germ (U : Filter I) S) * Ultrafilter.starDiag U U α ∈
        U.starSet (U.starSet A) ↔
      (t : Germ (U : Filter I) S) * α ∈ U.starSet A := by
  rw [Ultrafilter.starLift_const_eq_starDiag_const, ← Ultrafilter.starDiag_mul,
    Ultrafilter.starDiag_mem_starSet_starSet_iff]

end StarCalculus

/-! ### 3. Generated Ultrafilters, $u$-Equivalence, and Compact $u$-Semigroups -/

section CompactUSemigroup

universe u v

variable {I : Type v} (U : Ultrafilter I) {S : Type u}

/-- Set-comprehension formula for the generated ultrafilter:
$\mathcal{U}_\alpha = \{A \subseteq S \mid \alpha \in {}^* A\}$. -/
theorem generatedUltrafilter_sets_eq (α : Germ (U : Filter I) S) :
    (U.generatedUltrafilter α).sets = {A : Set S | α ∈ U.starSet A} := by
  ext A
  exact U.mem_generatedUltrafilter_iff

/-- $u$-equivalence $\alpha \sim \beta$ ($\mathcal{U}_\alpha = \mathcal{U}_\beta$) is an
equivalence relation on ${}^* S$. -/
theorem equivalence_uEquiv :
    Equivalence (U.UEquiv (S := S)) :=
  U.equivalence_uEquiv

/-- Left multiplication by any standard element $s \in S$ preserves $u$-equivalence on
${}^* S$. -/
@[to_additive
  /-- Left addition by any standard element $s \in S$ preserves $u$-equivalence on ${}^* S$. -/]
theorem uEquiv_const_mul [Mul S] (s : S) {α β : Germ (U : Filter I) S}
    (h : U.UEquiv α β) :
    U.UEquiv ((s : Germ (U : Filter I) S) * α) ((s : Germ (U : Filter I) S) * β) := by
  rw [Ultrafilter.uEquiv_iff, U.generatedUltrafilter_const_mul, U.generatedUltrafilter_const_mul,
    (U.uEquiv_iff).mp h]

/-- Nonstandard left-translation preimage identity: in any semigroup $S$, for $x \in S$,
$\alpha \in {}^* S$, and $A \subseteq S$, $x^{-1} A \in \mathcal{U}_\alpha$ holds if and only if
$A \in \mathcal{U}_{x \cdot \alpha}$. -/
@[to_additive mem_generatedUltrafilter_leftAddPreimageSet_iff
  /-- Nonstandard additive shift-preimage identity: in any additive semigroup $S$, for $x \in S$,
  $\alpha \in {}^* S$, and $A \subseteq S$, $-x + A \in \mathcal{U}_\alpha$ holds if and only if
  $A \in \mathcal{U}_{x + \alpha}$. -/]
theorem mem_generatedUltrafilter_leftPreimageSet_iff [Semigroup S]
    (x : S) (α : Germ (U : Filter I) S) (A : Set S) :
    Set.leftPreimageSet x A ∈ U.generatedUltrafilter α ↔
      A ∈ U.generatedUltrafilter ((x : Germ (U : Filter I) S) * α) := by
  rw [Ultrafilter.mem_generatedUltrafilter_iff, Ultrafilter.mem_generatedUltrafilter_iff,
    Set.leftPreimageSet_eq_preimage, Ultrafilter.starSet_preimage, Set.mem_preimage]
  have heq : Germ.map (fun s ↦ x * s) α = (x : Germ (U : Filter I) S) * α :=
    Germ.inductionOn α fun _ ↦ rfl
  rw [heq]

/-- Multiplicative compact $u$-semigroup property: ${}^* S$ equipped with the $u$-topology is a
compact $u$-semigroup if (1) ${}^* S$ is $u$-compact, (2) for all $\alpha, \beta \in {}^* S$ there
exists $\gamma \in {}^* S$ with $\gamma \sim \alpha \cdot {}^*\beta$, and (3) right translation
$\alpha \mapsto \alpha \cdot {}^*\beta$ is $u$-continuous for every $\beta \in {}^* S$. -/
@[to_additive
  /-- Additive compact $u$-semigroup property: ${}^* S$ equipped with the $u$-topology is an
  additive compact $u$-semigroup if (1) ${}^* S$ is $u$-compact, (2) for all
  $\alpha, \beta \in {}^* S$ there exists $\gamma \in {}^* S$ with
  $\gamma \sim \alpha + {}^*\beta$, and (3) right translation $\alpha \mapsto \alpha + {}^*\beta$
  is $u$-continuous for every $\beta \in {}^* S$. -/]
def IsMulCompactUSemigroup (S : Type u) [Semigroup S] : Prop :=
  @CompactSpace (Germ (U : Filter I) S) (U.uTopology S) ∧
  (∀ α β : Germ (U : Filter I) S, ∃ γ : Germ (U : Filter I) S,
    Ultrafilter.UEquiv₂ U U (Ultrafilter.starLift U U γ)
      (Ultrafilter.starLift U U α * Ultrafilter.starDiag U U β)) ∧
  (∀ β : Germ (U : Filter I) S,
    Continuous[U.uTopology S, Ultrafilter.uTopology₂ U U S]
      (fun α : Germ (U : Filter I) S ↦
        Ultrafilter.starLift U U α * Ultrafilter.starDiag U U β))

/-- Definitional characterization of `IsMulCompactUSemigroup`. -/
@[to_additive /-- Definitional characterization of `IsAddCompactUSemigroup`. -/]
theorem isMulCompactUSemigroup_def (S : Type u) [Semigroup S] :
    IsMulCompactUSemigroup U S =
      (@CompactSpace (Germ (U : Filter I) S) (U.uTopology S) ∧
      (∀ α β : Germ (U : Filter I) S, ∃ γ : Germ (U : Filter I) S,
        Ultrafilter.UEquiv₂ U U (Ultrafilter.starLift U U γ)
          (Ultrafilter.starLift U U α * Ultrafilter.starDiag U U β)) ∧
      (∀ β : Germ (U : Filter I) S,
        Continuous[U.uTopology S, Ultrafilter.uTopology₂ U U S]
          (fun α : Germ (U : Filter I) S ↦
            Ultrafilter.starLift U U α * Ultrafilter.starDiag U U β))) :=
  (rfl)

/-- Unfolding equivalence for `IsMulCompactUSemigroup`. -/
@[to_additive (attr := simp, grind =) /-- Unfolding equivalence for `IsAddCompactUSemigroup`. -/]
theorem isMulCompactUSemigroup_iff [Semigroup S] :
    IsMulCompactUSemigroup U S ↔
      @CompactSpace (Germ (U : Filter I) S) (U.uTopology S) ∧
      (∀ α β : Germ (U : Filter I) S, ∃ γ : Germ (U : Filter I) S,
        Ultrafilter.UEquiv₂ U U (Ultrafilter.starLift U U γ)
          (Ultrafilter.starLift U U α * Ultrafilter.starDiag U U β)) ∧
      (∀ β : Germ (U : Filter I) S,
        Continuous[U.uTopology S, Ultrafilter.uTopology₂ U U S]
          (fun α : Germ (U : Filter I) S ↦
            Ultrafilter.starLift U U α * Ultrafilter.starDiag U U β)) :=
  Iff.rfl

/-- Every saturated ultrapower of a semigroup $(S, \cdot)$ is a compact $u$-semigroup. -/
@[to_additive
  /-- Every saturated ultrapower of an additive semigroup $(S, +)$ is an additive compact
  $u$-semigroup. -/]
theorem isMulCompactUSemigroup_of_isSaturatedUltrapower [Semigroup S] {U : Ultrafilter I}
    (hU : U.IsSaturatedUltrapower S) : IsMulCompactUSemigroup U S := by
  refine ⟨hU.compactSpace_uTopology, fun α β ↦ ?_,
    fun β ↦ Ultrafilter.continuous_uTopology_starLift_mul_starDiag U U β⟩
  obtain ⟨γ, hγ⟩ := hU.exists_generatedUltrafilter_eq_mul α β
  refine ⟨γ, ?_⟩
  rw [Ultrafilter.uEquiv₂_iff, Ultrafilter.generatedUltrafilter₂_starLift,
    Ultrafilter.generatedUltrafilter₂_starLift_mul_starDiag, hγ]

/-- In any compact $u$-semigroup, `Ultrafilter.generatedUltrafilter` is surjective onto
`Ultrafilter S` because its image is compact in the Hausdorff space $\beta S$ and contains all
principal ultrafilters, which are dense in $\beta S$. -/
@[to_additive
  /-- In any additive compact $u$-semigroup, `Ultrafilter.generatedUltrafilter` is surjective onto
  `Ultrafilter S`. -/]
theorem IsMulCompactUSemigroup.generatedUltrafilter_surjective [Semigroup S] {U : Ultrafilter I}
    (h : IsMulCompactUSemigroup U S) :
    Function.Surjective (U.generatedUltrafilter (S := S)) := by
  let t : TopologicalSpace (Germ (U : Filter I) S) := U.uTopology S
  have hc : @CompactSpace (Germ (U : Filter I) S) t := h.1
  have hcont : @Continuous _ _ t _ (U.generatedUltrafilter (S := S)) :=
    U.continuous_uTopology_generatedUltrafilter S
  have hcomp : IsCompact (Set.range (U.generatedUltrafilter (S := S))) := by
    rw [← Set.image_univ]
    exact @IsCompact.image (Germ (U : Filter I) S) (Ultrafilter S) t _ Set.univ
      (U.generatedUltrafilter (S := S)) (@isCompact_univ _ t hc) hcont
  have hclosed : IsClosed (Set.range (U.generatedUltrafilter (S := S))) := hcomp.isClosed
  have hsub : Set.range (pure : S → Ultrafilter S) ⊆
      Set.range (U.generatedUltrafilter (S := S)) := by
    rintro _ ⟨s, rfl⟩
    exact ⟨(s : Germ (U : Filter I) S), U.generatedUltrafilter_const s⟩
  have huniv : Set.range (U.generatedUltrafilter (S := S)) = Set.univ :=
    Set.eq_univ_of_univ_subset <|
      denseRange_pure.closure_range ▸ closure_minimal hsub hclosed
  exact Set.range_eq_univ.mp huniv

/-- Bijectivity of `Ultrafilter.uQuotientMap` on ${}^* S / {\sim}$ for a compact $u$-semigroup. -/
@[to_additive
  /-- Bijectivity of `Ultrafilter.uQuotientMap` on ${}^* S / {\sim}$ for an additive compact
  $u$-semigroup. -/]
theorem IsMulCompactUSemigroup.uQuotientMap_bijective [Semigroup S] {U : Ultrafilter I}
    (h : IsMulCompactUSemigroup U S) :
    Function.Bijective (U.uQuotientMap S) :=
  ⟨U.uQuotientMap_injective S, fun p ↦ by
    obtain ⟨α, rfl⟩ := h.generatedUltrafilter_surjective p
    exact ⟨@Quotient.mk _ (U.uEquivSetoid S) α, U.uQuotientMap_mk α⟩⟩

/-- For any compact $u$-semigroup ${}^* S$, the quotient ${}^* S / {\sim}$ equipped with
`Ultrafilter.uQuotientTopology` is homeomorphic to $\beta S$ (`Ultrafilter S`). -/
@[to_additive
  /-- For any additive compact $u$-semigroup ${}^* S$, the quotient ${}^* S / {\sim}$ equipped
  with `Ultrafilter.uQuotientTopology` is homeomorphic to $\beta S$ (`Ultrafilter S`). -/]
noncomputable def IsMulCompactUSemigroup.uQuotientHomeomorph [Semigroup S] {U : Ultrafilter I}
    (h : IsMulCompactUSemigroup U S) :
    WithTopology (Quotient (U.uEquivSetoid S)) (U.uQuotientTopology S) ≃ₜ Ultrafilter S :=
  ((WithTopology.equiv (Quotient (U.uEquivSetoid S)) (U.uQuotientTopology S)).trans
    (Equiv.ofBijective (U.uQuotientMap S) h.uQuotientMap_bijective)).toHomeomorphOfIsInducing
      (U.isInducing_uQuotientMap_ofTopology S)

/-- Forward evaluation of `IsMulCompactUSemigroup.uQuotientHomeomorph`. -/
@[to_additive (attr := simp, grind =)
  /-- Forward evaluation of `IsAddCompactUSemigroup.uQuotientHomeomorph`. -/]
theorem IsMulCompactUSemigroup.uQuotientHomeomorph_apply [Semigroup S] {U : Ultrafilter I}
    (h : IsMulCompactUSemigroup U S)
    (q : WithTopology (Quotient (U.uEquivSetoid S)) (U.uQuotientTopology S)) :
    h.uQuotientHomeomorph q = U.uQuotientMap S q.ofTopology :=
  (rfl)

@[to_additive]
private noncomputable def quotientMul [Semigroup S] {U : Ultrafilter I}
    (h : IsMulCompactUSemigroup U S) :
    Quotient (U.uEquivSetoid S) → Quotient (U.uEquivSetoid S) → Quotient (U.uEquivSetoid S) :=
  Quotient.lift₂
    (fun α β ↦ @Quotient.mk _ (U.uEquivSetoid S)
      (Classical.choose (((isMulCompactUSemigroup_iff U).mp h).2.1 α β)))
    (fun α₁ β₁ α₂ β₂ hα hβ ↦ Quotient.sound <| (Ultrafilter.uEquivSetoid_rel U).mpr <|
      (Ultrafilter.uEquiv_iff U).mpr <| by
        have h₁ := (Ultrafilter.uEquiv₂_iff U U).mp
          (Classical.choose_spec (((isMulCompactUSemigroup_iff U).mp h).2.1 α₁ β₁))
        have h₂ := (Ultrafilter.uEquiv₂_iff U U).mp
          (Classical.choose_spec (((isMulCompactUSemigroup_iff U).mp h).2.1 α₂ β₂))
        rw [Ultrafilter.generatedUltrafilter₂_starLift,
          Ultrafilter.generatedUltrafilter₂_starLift_mul_starDiag] at h₁ h₂
        have hα' := (Ultrafilter.uEquiv_iff U).mp ((Ultrafilter.uEquivSetoid_rel U).mp hα)
        have hβ' := (Ultrafilter.uEquiv_iff U).mp ((Ultrafilter.uEquivSetoid_rel U).mp hβ)
        exact h₁.trans ((congrArg₂ (· * ·) hα' hβ').trans h₂.symm))

@[to_additive]
private lemma uQuotientMap_quotientMul [Semigroup S] {U : Ultrafilter I}
    (h : IsMulCompactUSemigroup U S) (q₁ q₂ : Quotient (U.uEquivSetoid S)) :
    U.uQuotientMap S (quotientMul h q₁ q₂) = U.uQuotientMap S q₁ * U.uQuotientMap S q₂ := by
  induction q₁ using Quotient.inductionOn with
  | h α =>
    induction q₂ using Quotient.inductionOn with
    | h β =>
      dsimp only [quotientMul]
      rw [Quotient.lift₂_mk, U.uQuotientMap_mk, U.uQuotientMap_mk, U.uQuotientMap_mk]
      have hγ := (Ultrafilter.uEquiv₂_iff U U).mp
        (Classical.choose_spec (((isMulCompactUSemigroup_iff U).mp h).2.1 α β))
      rwa [Ultrafilter.generatedUltrafilter₂_starLift,
        Ultrafilter.generatedUltrafilter₂_starLift_mul_starDiag] at hγ

/-- Induced semigroup structure on the quotient ${}^* S / {\sim}$ of a compact $u$-semigroup,
defined directly from the compact $u$-semigroup product axiom
$\gamma \sim \alpha \cdot {}^*\beta$. -/
@[to_additive (attr := instance_reducible)
  /-- Induced additive semigroup structure on the quotient ${}^* S / {\sim}$ of an additive
  compact $u$-semigroup, defined directly from the additive compact $u$-semigroup sum axiom
  $\gamma \sim \alpha + {}^*\beta$. -/]
noncomputable def IsMulCompactUSemigroup.quotientSemigroup [Semigroup S] {U : Ultrafilter I}
    (h : IsMulCompactUSemigroup U S) : Semigroup (Quotient (U.uEquivSetoid S)) where
  mul := quotientMul h
  mul_assoc q₁ q₂ q₃ := by
    apply U.uQuotientMap_injective S
    change U.uQuotientMap S (quotientMul h (quotientMul h q₁ q₂) q₃) =
      U.uQuotientMap S (quotientMul h q₁ (quotientMul h q₂ q₃))
    simp only [uQuotientMap_quotientMul, mul_assoc]

/-- Compatibility of `Ultrafilter.uQuotientMap` with the induced semigroup operation on
${}^* S / {\sim}$. -/
@[to_additive
  /-- Compatibility of `Ultrafilter.uQuotientMap` with the induced additive semigroup operation on
  ${}^* S / {\sim}$. -/]
theorem IsMulCompactUSemigroup.uQuotientMap_mul [Semigroup S] {U : Ultrafilter I}
    (h : IsMulCompactUSemigroup U S) (q₁ q₂ : Quotient (U.uEquivSetoid S)) :
    let _inst : Mul (Quotient (U.uEquivSetoid S)) := h.quotientSemigroup.toMul
    U.uQuotientMap S (q₁ * q₂) = U.uQuotientMap S q₁ * U.uQuotientMap S q₂ :=
  uQuotientMap_quotientMul h q₁ q₂

/-- Characterization of the quotient semigroup product on ${}^* S / {\sim}$ via the compact
$u$-semigroup relation $\gamma \sim \alpha \cdot {}^*\beta$. -/
@[to_additive
  /-- Characterization of the quotient additive semigroup sum on ${}^* S / {\sim}$ via the
  additive compact $u$-semigroup relation $\gamma \sim \alpha + {}^*\beta$. -/]
theorem IsMulCompactUSemigroup.mk_mul_mk_iff [Semigroup S] {U : Ultrafilter I}
    (h : IsMulCompactUSemigroup U S) (α β γ : Germ (U : Filter I) S) :
    let _inst : Mul (Quotient (U.uEquivSetoid S)) := h.quotientSemigroup.toMul
    @Quotient.mk _ (U.uEquivSetoid S) α * @Quotient.mk _ (U.uEquivSetoid S) β =
      @Quotient.mk _ (U.uEquivSetoid S) γ ↔
      Ultrafilter.UEquiv₂ U U (Ultrafilter.starLift U U γ)
        (Ultrafilter.starLift U U α * Ultrafilter.starDiag U U β) := by
  let _inst : Mul (Quotient (U.uEquivSetoid S)) := h.quotientSemigroup.toMul
  constructor
  · intro heq
    have hmap := congrArg (U.uQuotientMap S) heq
    rw [h.uQuotientMap_mul, U.uQuotientMap_mk, U.uQuotientMap_mk, U.uQuotientMap_mk] at hmap
    rw [Ultrafilter.uEquiv₂_iff, Ultrafilter.generatedUltrafilter₂_starLift,
      Ultrafilter.generatedUltrafilter₂_starLift_mul_starDiag, ← hmap]
  · intro heq
    apply U.uQuotientMap_injective S
    rw [h.uQuotientMap_mul, U.uQuotientMap_mk, U.uQuotientMap_mk, U.uQuotientMap_mk]
    have hmap := (Ultrafilter.uEquiv₂_iff U U).mp heq
    rwa [Ultrafilter.generatedUltrafilter₂_starLift,
      Ultrafilter.generatedUltrafilter₂_starLift_mul_starDiag, eq_comm] at hmap

/-- Algebraic isomorphism between the induced semigroup on ${}^* S / {\sim}$ and
$(\beta S, \cdot)$. -/
@[to_additive
  /-- Algebraic isomorphism between the induced additive semigroup on ${}^* S / {\sim}$ and
  $(\beta S, +)$. -/]
noncomputable def IsMulCompactUSemigroup.uQuotientMulEquiv [Semigroup S] {U : Ultrafilter I}
    (h : IsMulCompactUSemigroup U S) :
    @MulEquiv (Quotient (U.uEquivSetoid S)) (Ultrafilter S) h.quotientSemigroup.toMul _ :=
  let inst : Semigroup (Quotient (U.uEquivSetoid S)) := h.quotientSemigroup
  @MulEquiv.mk (Quotient (U.uEquivSetoid S)) (Ultrafilter S) inst.toMul _
    (Equiv.ofBijective (U.uQuotientMap S) h.uQuotientMap_bijective)
    (fun q₁ q₂ ↦ h.uQuotientMap_mul q₁ q₂)

/-- Existence of a $u$-idempotent in any nonempty compact $u$-semigroup. -/
@[to_additive
  /-- Existence of an additive $u$-idempotent in any nonempty additive compact $u$-semigroup. -/]
theorem IsMulCompactUSemigroup.exists_isMulUIdempotent [Semigroup S] [Nonempty S]
    {U : Ultrafilter I} (h : IsMulCompactUSemigroup U S) :
    ∃ α : Germ (U : Filter I) S, U.IsMulUIdempotent α := by
  obtain ⟨p, hp⟩ := exists_idempotent_of_compact_t2_of_continuous_mul_left
    (M := Ultrafilter S) Ultrafilter.continuous_mul_left
  obtain ⟨α, rfl⟩ := h.generatedUltrafilter_surjective p
  exact ⟨α, (U.isMulUIdempotent_iff_mul_self).mpr hp⟩

/-- Nonstandard characterization of $\mathrm{IP}^*$ sets in a compact $u$-semigroup:
$A \subseteq S$ is a multiplicative $\mathrm{IP}^*$ set if and only if $\alpha \in {}^* A$ for
every multiplicative $u$-idempotent $\alpha \in {}^* S$. -/
@[to_additive
  /-- Nonstandard characterization of additive $\mathrm{IP}^*$ sets in an additive compact
  $u$-semigroup: $A \subseteq S$ is an additive $\mathrm{IP}^*$ set if and only if
  $\alpha \in {}^* A$ for every additive $u$-idempotent $\alpha \in {}^* S$. -/]
theorem IsMulCompactUSemigroup.isMulIPStar_iff_forall_isMulUIdempotent [Semigroup S]
    {U : Ultrafilter I} (h : IsMulCompactUSemigroup U S) {A : Set S} :
    A.IsMulIPStar ↔ ∀ α : Germ (U : Filter I) S, U.IsMulUIdempotent α → α ∈ U.starSet A := by
  rw [Set.isMulIPStar_iff_forall_idempotent_ultrafilter]
  constructor
  · intro hA α hα
    exact (U.mem_generatedUltrafilter_iff).mp
      (hA (U.generatedUltrafilter α) ((U.isMulUIdempotent_iff_mul_self).mp hα))
  · intro hA p hp
    obtain ⟨α, rfl⟩ := h.generatedUltrafilter_surjective p
    exact (U.mem_generatedUltrafilter_iff).mpr (hA α ((U.isMulUIdempotent_iff_mul_self).mpr hp))

/-- Concrete non-vacuity witness: the canonical saturated ultrapower of $(\mathbb{N}_+, +)$ forms
an additive compact $u$-semigroup admitting nonstandard additive $u$-idempotents. -/
theorem isAddCompactUSemigroup_saturatedUltrafilter_pnat :
    IsAddCompactUSemigroup (Ultrafilter.saturatedUltrafilter ℕ+) ℕ+ ∧
      ∃ α : Germ (Ultrafilter.saturatedUltrafilter ℕ+ : Filter (Ultrafilter.SaturatedIndex ℕ+)) ℕ+,
        (Ultrafilter.saturatedUltrafilter ℕ+).IsAddUIdempotent α ∧
          α ∉ sigmaSet (Ultrafilter.saturatedUltrafilter ℕ+) Set.univ := by
  have hcomp : IsAddCompactUSemigroup (Ultrafilter.saturatedUltrafilter ℕ+) ℕ+ :=
    isAddCompactUSemigroup_of_isSaturatedUltrapower
      (Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter ℕ+)
  obtain ⟨α, hα, hns⟩ := Ultrafilter.exists_nontrivial_isAddUIdempotent_pnat
  refine ⟨hcomp, α, hα, fun hmem ↦ hns ?_⟩
  rcases hmem with ⟨n, -, rfl⟩
  exact ⟨n, rfl⟩

end CompactUSemigroup

end Papers.arxiv_2110_09285
