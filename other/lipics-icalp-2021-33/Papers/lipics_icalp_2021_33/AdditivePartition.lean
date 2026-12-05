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

public import Papers.lipics_icalp_2021_33.AdditivePartitionSearch
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Direct-Sum (`⊕`) Partitionability Tester (Algorithm 3 & Theorem 2)

This module formalizes the second half of Section 4 of Bogdanov–Prakriya (ICALP 2021):

- Partition coarsening (`coarsenToK`), merging (`mergeParts`), and refinement (`Refines`).
- **Algorithm 3** (`alg3RejectProb`, `alg3ExpQueries`, `alg3Budget`): adaptive variable-contraction
  tester with explicit worst-case query budget `B`.
- **One-sided completeness** (`alg3_complete`): every `k`-`⊕`-partitionable function is rejected
  with probability `0`.
- **Soundness and query complexity** (`alg3_markov`, `alg3ExpQueries_le`, `alg3_sound`,
  `alg3Budget_bound`, **Theorem 2** `theorem2_additive_partition`): if `addPartitionDist k μ f ≥ ε`,
  Algorithm 3 rejects with probability at least `2 / 3` using at most
  `O((n - k) * (log n + 1 / ε) + 1 / ε)` adaptive oracle queries.
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

section PartitionRefinement

/-- Discrete singleton partition of `ι` into `Fintype.card ι` blocks. -/
noncomputable def singletonPartition (ι : Type*) [Fintype ι] :
    FinPartitionK ι (Fintype.card ι) where
  parts j := {(Fintype.equivFin ι).symm j}
  nonempty _ := Finset.singleton_nonempty _
  disjoint j₁ j₂ hne := by
    dsimp only
    simp only [Finset.disjoint_singleton]
    exact fun h ↦ hne ((Fintype.equivFin ι).symm.injective h)
  cover i := ⟨Fintype.equivFin ι i, by simp⟩

/-- Maximum query count of Algorithm 2 on any pair of subsets of `ι`. -/
def alg2MaxQueries (ι : Type*) [Fintype ι] : ℕ :=
  8 * Nat.clog 2 (Fintype.card ι)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coarsen an `m`-partition `P` (`1 ≤ k ≤ m`) into a `k`-partition by keeping the first `k - 1`
parts and merging the remaining `m - k + 1` parts into part `k - 1`. -/
def coarsenToK {m k : ℕ} (P : FinPartitionK ι m) (hk : 1 ≤ k) (hkm : k ≤ m) :
    FinPartitionK ι k :=
  let proj : Fin m → Fin k := fun j ↦
    if h : j.val < k then ⟨j.val, h⟩ else ⟨k - 1, by omega⟩
  { parts := fun r ↦ (univ.filter fun j : Fin m ↦ proj j = r).biUnion P.parts
    nonempty := fun r ↦ by
      let j₀ : Fin m := ⟨r.val, by omega⟩
      have hj₀ : proj j₀ = r := by
        dsimp only [proj, j₀]
        simp only [r.isLt, ↓reduceDIte, Fin.eta]
      rcases P.nonempty j₀ with ⟨i, hi⟩
      exact ⟨i, Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_filter.mpr ⟨mem_univ _, hj₀⟩, hi⟩⟩
    disjoint := fun r₁ r₂ hne ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rcases Finset.mem_biUnion.mp hi₁ with ⟨j₁, hj₁, hij₁⟩
      rcases Finset.mem_biUnion.mp hi₂ with ⟨j₂, hj₂, hij₂⟩
      have hne_j : j₁ ≠ j₂ := by
        intro heq
        subst heq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        exact hne (h1.symm.trans h2)
      exact Finset.disjoint_left.mp (P.disjoint hne_j) hij₁ hij₂
    cover := fun i ↦ by
      rcases P.cover i with ⟨j, hij⟩
      exact ⟨proj j, Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩, hij⟩⟩ }

theorem partIdx_ne_of_coarsenToK_ne {m k : ℕ} (P : FinPartitionK ι m)
    (hk : 1 ≤ k) (hkm : k ≤ m) {s t : ι}
    (hne : partIdx (coarsenToK P hk hkm) s ≠ partIdx (coarsenToK P hk hkm) t) :
    partIdx P s ≠ partIdx P t := by
  intro heq
  have hs := mem_partIdx P s
  have ht := mem_partIdx P t
  rw [heq] at hs
  let proj : Fin m → Fin k := fun j ↦
    if h : j.val < k then ⟨j.val, h⟩ else ⟨k - 1, by omega⟩
  have hs' : s ∈ (coarsenToK P hk hkm).parts (proj (partIdx P t)) :=
    Finset.mem_biUnion.mpr ⟨partIdx P t, Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩, hs⟩
  have ht' : t ∈ (coarsenToK P hk hkm).parts (proj (partIdx P t)) :=
    Finset.mem_biUnion.mpr ⟨partIdx P t, Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩, ht⟩
  have hps : partIdx (coarsenToK P hk hkm) s = proj (partIdx P t) :=
    (partIdx_eq_iff _).mpr hs'
  have hpt : partIdx (coarsenToK P hk hkm) t = proj (partIdx P t) :=
    (partIdx_eq_iff _).mpr ht'
  exact hne (hps.trans hpt.symm)

/-- Merge two distinct parts `a ≠ b` of an `(m + 1)`-partition `P` to obtain an `m`-partition. -/
def mergeParts {m : ℕ} (P : FinPartitionK ι (m + 1)) (a b : Fin (m + 1)) (hab : a ≠ b) :
    FinPartitionK ι m where
  parts r := if b.succAbove r = a then P.parts a ∪ P.parts b else P.parts (b.succAbove r)
  nonempty r := by
    split_ifs
    · exact (P.nonempty a).mono Finset.subset_union_left
    · exact P.nonempty (b.succAbove r)
  disjoint r₁ r₂ hne := by
    dsimp only
    have hsne : b.succAbove r₁ ≠ b.succAbove r₂ := fun h ↦ hne (Fin.succAbove_right_injective h)
    have hnb1 : b.succAbove r₁ ≠ b := Fin.succAbove_ne b r₁
    have hnb2 : b.succAbove r₂ ≠ b := Fin.succAbove_ne b r₂
    by_cases h1 : b.succAbove r₁ = a
    · by_cases h2 : b.succAbove r₂ = a
      · exact absurd (h1.trans h2.symm) hsne
      · simp only [h1, h2, ↓reduceIte, Finset.disjoint_union_left]
        exact ⟨P.disjoint (h1 ▸ hsne), P.disjoint hnb2.symm⟩
    · by_cases h2 : b.succAbove r₂ = a
      · simp only [h1, h2, ↓reduceIte, Finset.disjoint_union_right]
        exact ⟨P.disjoint (h2 ▸ hsne), P.disjoint hnb1⟩
      · simp only [h1, h2, ↓reduceIte]
        exact P.disjoint hsne
  cover i := by
    rcases P.cover i with ⟨j, hij⟩
    by_cases hjb : j = b
    · subst hjb
      rcases Fin.exists_succAbove_eq hab with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      simp only [hr, ↓reduceIte, mem_union]
      exact Or.inr hij
    · rcases Fin.exists_succAbove_eq hjb with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      split_ifs with ha
      · exact Finset.mem_union_left _ (by rwa [← ha, hr])
      · rwa [hr]

omit [DecidableEq ι] in
/-- Partition `P` refines partition `R` if every part of `P` is contained in a part of `R`. -/
def Refines {m k : ℕ} (P : FinPartitionK ι m) (R : FinPartitionK ι k) : Prop :=
  ∀ i₁ i₂ : ι, partIdx P i₁ = partIdx P i₂ → partIdx R i₁ = partIdx R i₂

omit [DecidableEq ι] in
theorem singletonPartition_refines {k : ℕ} (R : FinPartitionK ι k) :
    Refines (singletonPartition ι) R := by
  intro i₁ i₂ h
  have h1 := mem_partIdx (singletonPartition ι) i₁
  have h2 := mem_partIdx (singletonPartition ι) i₂
  rw [h] at h1
  simp only [singletonPartition, mem_singleton] at h1 h2
  rw [h1, ← h2]

omit [DecidableEq ι] in
theorem refines_le_card {m k : ℕ} {P : FinPartitionK ι m} {R : FinPartitionK ι k}
    (hPR : Refines P R) : k ≤ m := by
  let φ : Fin m → Fin k := fun j ↦ partIdx R (Classical.choose (P.nonempty j))
  have hsurj : Function.Surjective φ := by
    intro r
    rcases R.nonempty r with ⟨i, hi⟩
    refine ⟨partIdx P i, ?_⟩
    have hmem : Classical.choose (P.nonempty (partIdx P i)) ∈ P.parts (partIdx P i) :=
      Classical.choose_spec (P.nonempty (partIdx P i))
    have hidx : partIdx P (Classical.choose (P.nonempty (partIdx P i))) = partIdx P i :=
      (partIdx_eq_iff P).mpr hmem
    rw [show φ (partIdx P i) = partIdx R (Classical.choose (P.nonempty (partIdx P i))) from rfl,
      hPR _ _ hidx]
    exact (partIdx_eq_iff R).mpr hi
  have hcard := Fintype.card_le_of_surjective φ hsurj
  simpa using hcard

theorem diffOp_singleton_eq_zero_of_partIdx_ne {D : ι → Type*} {G : Type*} [AddCommGroup G]
    {k : ℕ} {R : FinPartitionK ι k} {f : (∀ i, D i) → G} (hf : IsAddPartitionableWith R f)
    {s t : ι} (hne : partIdx R s ≠ partIdx R t) (x y : ∀ i, D i) :
    diffOp f {s} {t} x y = 0 := by
  rcases (isAddPartitionableWith_iff R f).mp hf with ⟨g, hg⟩
  have hsum : diffOp f {s} {t} x y =
      ∑ r : Fin k, diffOp (fun z : ∀ i, D i ↦ g r (fun i ↦ z i.1)) {s} {t} x y := by
    simp only [diffOp_eq, hg, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hs : s ∈ R.parts r
  · have ht : t ∉ R.parts r := by
      intro htr
      have hsr : partIdx R s = r := (partIdx_eq_iff R).mpr hs
      have htr' : partIdx R t = r := (partIdx_eq_iff R).mpr htr
      exact hne (hsr.trans htr'.symm)
    have h1 : (fun i : R.parts r ↦ (mix ({t} : Finset ι) y x) i.1) =
        (fun i : R.parts r ↦ x i.1) := by
      funext ⟨i, hi⟩
      have hit : i ≠ t := fun h ↦ ht (h ▸ hi)
      simp [hit]
    have h2 : (fun i : R.parts r ↦ (mix (({s} : Finset ι) ∪ {t}) y x) i.1) =
        (fun i : R.parts r ↦ (mix ({s} : Finset ι) y x) i.1) := by
      funext ⟨i, hi⟩
      have hit : i ≠ t := fun h ↦ ht (h ▸ hi)
      by_cases his : i = s <;> simp [his, hit]
    simp only [diffOp_eq, h1, h2]
    abel
  · have h1 : (fun i : R.parts r ↦ (mix ({s} : Finset ι) y x) i.1) =
        (fun i : R.parts r ↦ x i.1) := by
      funext ⟨i, hi⟩
      have his : i ≠ s := fun h ↦ hs (h ▸ hi)
      simp [his]
    have h2 : (fun i : R.parts r ↦ (mix (({s} : Finset ι) ∪ {t}) y x) i.1) =
        (fun i : R.parts r ↦ (mix ({t} : Finset ι) y x) i.1) := by
      funext ⟨i, hi⟩
      have his : i ≠ s := fun h ↦ hs (h ▸ hi)
      by_cases hit : i = t <;> simp [his, hit]
    simp only [diffOp_eq, h1, h2]
    abel

theorem mergeParts_refines {m k : ℕ} {P : FinPartitionK ι (m + 1)} {R : FinPartitionK ι k}
    (hPR : Refines P R) {s t : ι} (hst : partIdx P s ≠ partIdx P t)
    (hRst : partIdx R s = partIdx R t) :
    Refines (mergeParts P (partIdx P s) (partIdx P t) hst) R := by
  intro i₁ i₂ hEq
  let P' := mergeParts P (partIdx P s) (partIdx P t) hst
  have hmem : ∀ i : ι,
      partIdx P i = (partIdx P t).succAbove (partIdx P' i) ∨
      (partIdx P i = partIdx P t ∧ (partIdx P t).succAbove (partIdx P' i) = partIdx P s) := by
    intro i
    have hi : i ∈ (if (partIdx P t).succAbove (partIdx P' i) = partIdx P s
        then P.parts (partIdx P s) ∪ P.parts (partIdx P t)
        else P.parts ((partIdx P t).succAbove (partIdx P' i))) := mem_partIdx P' i
    split_ifs at hi with ha
    · rcases Finset.mem_union.mp hi with his | hit
      · left; rw [ha]; exact (partIdx_eq_iff P).mpr his
      · right; exact ⟨(partIdx_eq_iff P).mpr hit, ha⟩
    · left; exact (partIdx_eq_iff P).mpr hi
  have hsame : ∀ i : ι,
      partIdx R i =
        partIdx R (Classical.choose (P.nonempty ((partIdx P t).succAbove (partIdx P' i)))) := by
    intro i
    rcases hmem i with h1 | ⟨h1, h2⟩
    · apply hPR
      rw [h1]
      exact ((partIdx_eq_iff P).mpr (Classical.choose_spec (P.nonempty _))).symm
    · have ht1 : partIdx R i = partIdx R t := hPR _ _ h1
      have hs1 : partIdx R s = partIdx R (Classical.choose (P.nonempty (partIdx P s))) :=
        hPR _ _ ((partIdx_eq_iff P).mpr (Classical.choose_spec (P.nonempty _))).symm
      rw [ht1, ← hRst, h2, hs1]
  rw [hsame i₁, hsame i₂, hEq]

theorem diffOpBool_coarseningMask_eq_zero_of_refines_eq {D : ι → Type*} {G : Type*}
    [AddCommGroup G] {k : ℕ} (hk : 1 ≤ k) {P R : FinPartitionK ι k} (hPR : Refines P R)
    {f : (∀ i, D i) → G} (hf : IsAddPartitionableWith R f) (σ : Fin k → Bool)
    (x y : ∀ i, D i) :
    diffOpBool f (coarseningMask (coarsenToK P hk (le_refl k)) σ) x y = 0 := by
  have hPc : ∀ i : ι, partIdx (coarsenToK P hk (le_refl k)) i = partIdx P i := by
    intro i
    refine (partIdx_eq_iff _).mpr ?_
    refine Finset.mem_biUnion.mpr
      ⟨partIdx P i, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_partIdx P i⟩
    simp only [(partIdx P i).isLt, ↓reduceDIte, Fin.eta]
  let φ : Fin k → Fin k := fun j ↦ partIdx R (Classical.choose (P.nonempty j))
  have hφ_map : ∀ i : ι, φ (partIdx P i) = partIdx R i := fun i ↦
    hPR _ _ ((partIdx_eq_iff P).mpr (Classical.choose_spec (P.nonempty _)))
  have hsurj : Function.Surjective φ := by
    intro r
    rcases R.nonempty r with ⟨i, hi⟩
    refine ⟨partIdx P i, ?_⟩
    rw [hφ_map, (partIdx_eq_iff R).mpr hi]
  have hinj : Function.Injective φ := Finite.injective_iff_surjective.mpr hsurj
  have hPf : IsAddPartitionableWith P f := by
    rcases (isAddPartitionableWith_iff R f).mp hf with ⟨g, hg⟩
    rw [isAddPartitionableWith_iff]
    have hparts_eq : ∀ j : Fin k, P.parts j = R.parts (φ j) := by
      intro j
      ext i
      rw [← partIdx_eq_iff P, ← partIdx_eq_iff R, ← hφ_map]
      exact hinj.eq_iff.symm
    refine ⟨fun j z ↦ g (φ j) (fun ⟨i, hi⟩ ↦ z ⟨i, (hparts_eq j).symm ▸ hi⟩), fun z ↦ ?_⟩
    rw [hg z]
    exact (Fintype.sum_bijective φ ⟨hinj, hsurj⟩ _ _ fun _ ↦ rfl).symm
  have hmask : coarseningMask (coarsenToK P hk (le_refl k)) σ = coarseningMask P σ := by
    funext i; rw [coarseningMask_apply, coarseningMask_apply, hPc]
  rw [hmask, diffOpBool_coarseningMask]
  exact diffOpBool_eq_zero_of_isDirectSum ((isAddPartitionableWith_iff_isDirectSum hk P f).mp hPf)
    σ (partitionEquiv P x) (partitionEquiv P y)

theorem violatingPairSearch_queries_le_max {D : ι → Type*} {G : Type*} [AddCommGroup G]
    [DecidableEq G] (f : (∀ i, D i) → G) (S T : Finset ι) (hS : S.Nonempty) (hT : T.Nonempty)
    (x y : ∀ i, D i) :
    (violatingPairSearch f S T hS hT x y).queries ≤ alg2MaxQueries ι := by
  have hq := lemma20_queries f S T hS hT x y
  have hS_le : Nat.clog 2 S.card ≤ Nat.clog 2 (Fintype.card ι) :=
    Nat.clog_mono_right 2 (Finset.card_le_univ S)
  have hT_le : Nat.clog 2 T.card ≤ Nat.clog 2 (Fintype.card ι) :=
    Nat.clog_mono_right 2 (Finset.card_le_univ T)
  unfold alg2MaxQueries
  omega

private theorem nonempty_sets_of_diffOpBool_ne_zero {D : ι → Type*} {G : Type*} [AddCommGroup G]
    (f : (∀ i, D i) → G) (σ : ι → Bool) (x y : ∀ i, D i) (hne : diffOpBool f σ x y ≠ 0) :
    let S := univ.filter fun i ↦ σ i = true
    S.Nonempty ∧ Sᶜ.Nonempty ∧ diffOp f S Sᶜ x y ≠ 0 := by
  intro S
  have hd : diffOp f S Sᶜ x y ≠ 0 := by
    rwa [diffOp_compl_eq_diffOpBool]
  refine ⟨?_, ?_, hd⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro hE
    rw [hE, diffOp_empty_left] at hd
    exact hd rfl
  · rw [Finset.nonempty_iff_ne_empty]
    intro hE
    rw [hE, diffOp_empty_right] at hd
    exact hd rfl

/-- One contraction step of Algorithm 3 given a violating sample `(σ, x, y)`. -/
private noncomputable def alg3ContractStep {D : ι → Type*} {G : Type*} [AddCommGroup G]
    [DecidableEq G] {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (f : (∀ i, D i) → G) (P : FinPartitionK ι (m + 1)) (σ : Fin k → Bool) (x y : ∀ i, D i)
    (hne : diffOpBool f (coarseningMask (coarsenToK P hk hkm) σ) x y ≠ 0) :
    FinPartitionK ι m × ℕ :=
  let Pk := coarsenToK P hk hkm
  let S := univ.filter fun i ↦ coarseningMask Pk σ i = true
  have hneS := nonempty_sets_of_diffOpBool_ne_zero f (coarseningMask Pk σ) x y hne
  let res := violatingPairSearch f S Sᶜ hneS.1 hneS.2.1 x y
  have hcor := lemma20_correct f S Sᶜ hneS.1 hneS.2.1 x y hneS.2.2
  have hst_k : partIdx Pk res.s ≠ partIdx Pk res.t := by
    have hs : σ (partIdx Pk res.s) = true := by
      have h1 := (Finset.mem_filter.mp hcor.1).2
      rwa [coarseningMask_apply] at h1
    have ht : σ (partIdx Pk res.t) ≠ true := by
      have hnot : res.t ∉ S := Finset.mem_compl.mp hcor.2.1
      have h2 : ¬ coarseningMask Pk σ res.t = true := by simpa [S] using hnot
      rwa [coarseningMask_apply] at h2
    intro heq
    rw [heq] at hs
    exact ht hs
  have hst_P : partIdx P res.s ≠ partIdx P res.t :=
    partIdx_ne_of_coarsenToK_ne P hk hkm hst_k
  (mergeParts P (partIdx P res.s) (partIdx P res.t) hst_P, res.queries)

private theorem alg3ContractStep_queries_le {D : ι → Type*} {G : Type*} [AddCommGroup G]
    [DecidableEq G] {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (f : (∀ i, D i) → G) (P : FinPartitionK ι (m + 1)) (σ : Fin k → Bool) (x y : ∀ i, D i)
    (hne : diffOpBool f (coarseningMask (coarsenToK P hk hkm) σ) x y ≠ 0) :
    (alg3ContractStep hk hkm f P σ x y hne).2 ≤ alg2MaxQueries ι := by
  unfold alg3ContractStep
  exact violatingPairSearch_queries_le_max f _ _ _ _ x y

private theorem alg3ContractStep_refines {D : ι → Type*} {G : Type*} [AddCommGroup G]
    [DecidableEq G] {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    {f : (∀ i, D i) → G} {P : FinPartitionK ι (m + 1)} {R : FinPartitionK ι k}
    (hPR : Refines P R) (hf : IsAddPartitionableWith R f)
    (σ : Fin k → Bool) (x y : ∀ i, D i)
    (hne : diffOpBool f (coarseningMask (coarsenToK P hk hkm) σ) x y ≠ 0) :
    Refines (alg3ContractStep hk hkm f P σ x y hne).1 R := by
  unfold alg3ContractStep
  dsimp only
  apply mergeParts_refines hPR
  by_contra hRne
  have hneS := nonempty_sets_of_diffOpBool_ne_zero f
    (coarseningMask (coarsenToK P hk hkm) σ) x y hne
  have hcor := lemma20_correct f _ _ hneS.1 hneS.2.1 x y hneS.2.2
  exact hcor.2.2 (diffOp_singleton_eq_zero_of_partIdx_ne hf hRne _ _)

end PartitionRefinement

section Algorithm3AndTheorem2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D : ι → Type*} [∀ i, Fintype (D i)]
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Exact rejection probability of **Algorithm 3** starting from a partition `P : FinPartitionK ι m`
with worst-case oracle query budget `B`. -/
noncomputable def alg3RejectProb (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) : (B : ℕ) → ∀ {m : ℕ}, FinPartitionK ι m → ℝ
  | B, m, P =>
    if hlt : m < k then
      1
    else if hmeq : m = k then
      if _hB : B < 4 then
        0
      else
        let Pk := coarsenToK P hk (by omega)
        (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
          ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
              if diffOpBool f (coarseningMask Pk σ) x y = 0 then
                alg3RejectProb k hk μ f (B - 4) P
              else
                1
    else
      if _hB : B < 4 + alg2MaxQueries ι then
        0
      else
        match m, P, hlt, hmeq with
        | 0, _, hlt, _ => absurd (by omega) hlt
        | m' + 1, P', _, _ =>
          let Pk := coarsenToK P' hk (by omega)
          (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
            ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
                if hdiff : diffOpBool f (coarseningMask Pk σ) x y = 0 then
                  alg3RejectProb k hk μ f (B - 4) P'
                else
                  let step := alg3ContractStep hk (by omega) f P' σ x y hdiff
                  alg3RejectProb k hk μ f (B - 4 - step.2) step.1
termination_by B => B
decreasing_by
  · omega
  · omega
  · omega

/-- Exact expected number of oracle queries made by **Algorithm 3** starting from partition `P`
under worst-case query budget `B`. -/
noncomputable def alg3ExpQueries (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) : (B : ℕ) → ∀ {m : ℕ}, FinPartitionK ι m → ℝ
  | B, m, P =>
    if hlt : m < k then
      0
    else if hmeq : m = k then
      if _hB : B < 4 then
        0
      else
        let Pk := coarsenToK P hk (by omega)
        (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
          ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
              if diffOpBool f (coarseningMask Pk σ) x y = 0 then
                (4 : ℝ) + alg3ExpQueries k hk μ f (B - 4) P
              else
                (4 : ℝ)
    else
      if _hB : B < 4 + alg2MaxQueries ι then
        0
      else
        match m, P, hlt, hmeq with
        | 0, _, hlt, _ => absurd (by omega) hlt
        | m' + 1, P', _, _ =>
          let Pk := coarsenToK P' hk (by omega)
          (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
            ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
                if hdiff : diffOpBool f (coarseningMask Pk σ) x y = 0 then
                  (4 : ℝ) + alg3ExpQueries k hk μ f (B - 4) P'
                else
                  let step := alg3ContractStep hk (by omega) f P' σ x y hdiff
                  (4 : ℝ) + (step.2 : ℝ) + alg3ExpQueries k hk μ f (B - 4 - step.2) step.1
termination_by B => B
decreasing_by
  · omega
  · omega
  · omega

private theorem alg3RejectProb_lt (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) {m : ℕ} (P : FinPartitionK ι m) (hlt : m < k) :
    alg3RejectProb k hk μ f B P = 1 := by
  unfold alg3RejectProb
  simp only [hlt, ↓reduceDIte]

private theorem alg3RejectProb_eq_lt (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) (P : FinPartitionK ι k) (hB : B < 4) :
    alg3RejectProb k hk μ f B P = 0 := by
  unfold alg3RejectProb
  simp only [lt_irrefl, ↓reduceDIte, hB]

private theorem alg3RejectProb_eq_ge (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) (P : FinPartitionK ι k) (hB : ¬ B < 4) :
    alg3RejectProb k hk μ f B P =
      (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
        ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
            if diffOpBool f (coarseningMask (coarsenToK P hk (le_refl k)) σ) x y = 0 then
              alg3RejectProb k hk μ f (B - 4) P
            else 1 := by
  conv_lhs => unfold alg3RejectProb
  simp only [lt_irrefl, ↓reduceDIte, hB]

private theorem alg3RejectProb_gt_lt (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) {m : ℕ} (P : FinPartitionK ι m) (hgt : k < m)
    (hB : B < 4 + alg2MaxQueries ι) :
    alg3RejectProb k hk μ f B P = 0 := by
  unfold alg3RejectProb
  have h1 : ¬ m < k := by omega
  have h2 : ¬ m = k := by omega
  simp only [h1, ↓reduceDIte, h2, hB]

private theorem alg3RejectProb_gt_ge (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) {m' : ℕ} (P : FinPartitionK ι (m' + 1)) (hgt : k < m' + 1)
    (hB : ¬ B < 4 + alg2MaxQueries ι) :
    alg3RejectProb k hk μ f B P =
      (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
        ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
            if hdiff : diffOpBool f (coarseningMask (coarsenToK P hk (by omega)) σ) x y = 0 then
              alg3RejectProb k hk μ f (B - 4) P
            else
              let step := alg3ContractStep hk (by omega) f P σ x y hdiff
              alg3RejectProb k hk μ f (B - 4 - step.2) step.1 := by
  conv_lhs => unfold alg3RejectProb
  have h1 : ¬ m' + 1 < k := by omega
  have h2 : ¬ m' + 1 = k := by omega
  simp only [h1, ↓reduceDIte, h2, hB]

private theorem alg3ExpQueries_lt (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) {m : ℕ} (P : FinPartitionK ι m) (hlt : m < k) :
    alg3ExpQueries k hk μ f B P = 0 := by
  unfold alg3ExpQueries
  simp only [hlt, ↓reduceDIte]

private theorem alg3ExpQueries_eq_lt (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) (P : FinPartitionK ι k) (hB : B < 4) :
    alg3ExpQueries k hk μ f B P = 0 := by
  unfold alg3ExpQueries
  simp only [lt_irrefl, ↓reduceDIte, hB]

private theorem alg3ExpQueries_eq_ge (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) (P : FinPartitionK ι k) (hB : ¬ B < 4) :
    alg3ExpQueries k hk μ f B P =
      (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
        ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
            if diffOpBool f (coarseningMask (coarsenToK P hk (le_refl k)) σ) x y = 0 then
              (4 : ℝ) + alg3ExpQueries k hk μ f (B - 4) P
            else (4 : ℝ) := by
  conv_lhs => unfold alg3ExpQueries
  simp only [lt_irrefl, ↓reduceDIte, hB]

private theorem alg3ExpQueries_gt_lt (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) {m : ℕ} (P : FinPartitionK ι m) (hgt : k < m)
    (hB : B < 4 + alg2MaxQueries ι) :
    alg3ExpQueries k hk μ f B P = 0 := by
  unfold alg3ExpQueries
  have h1 : ¬ m < k := by omega
  have h2 : ¬ m = k := by omega
  simp only [h1, ↓reduceDIte, h2, hB]

private theorem alg3ExpQueries_gt_ge (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) {m' : ℕ} (P : FinPartitionK ι (m' + 1)) (hgt : k < m' + 1)
    (hB : ¬ B < 4 + alg2MaxQueries ι) :
    alg3ExpQueries k hk μ f B P =
      (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
        ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
            if hdiff : diffOpBool f (coarseningMask (coarsenToK P hk (by omega)) σ) x y = 0 then
              (4 : ℝ) + alg3ExpQueries k hk μ f (B - 4) P
            else
              let step := alg3ContractStep hk (by omega) f P σ x y hdiff
              (4 : ℝ) + (step.2 : ℝ) + alg3ExpQueries k hk μ f (B - 4 - step.2) step.1 := by
  conv_lhs => unfold alg3ExpQueries
  have h1 : ¬ m' + 1 < k := by omega
  have h2 : ¬ m' + 1 = k := by omega
  simp only [h1, ↓reduceDIte, h2, hB]

private theorem alg3ExpQueries_cast (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂) (P : FinPartitionK ι m₁) :
    alg3ExpQueries k hk μ f B (h ▸ P) = alg3ExpQueries k hk μ f B P := by
  subst h
  rfl

private theorem avg_coarsening_const {k : ℕ} (μ : ∀ i, PMF (D i)) (c : ℝ) :
    (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
      ∑ _σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal * c = c := by
  have hxy :
      (∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal * c) = c := by
    have h1 : ∀ x : ∀ i, D i,
        (∑ y : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal * c) =
        (Cslib.Probability.PMF.pi μ x).toReal * c := fun x ↦ by
      have hmul : ∀ y : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal * c =
          ((Cslib.Probability.PMF.pi μ x).toReal * c) * (Cslib.Probability.PMF.pi μ y).toReal :=
        fun _ ↦ by ring
      simp_rw [hmul, ← Finset.mul_sum, sum_pi_toReal_dp μ, mul_one]
    simp_rw [h1, ← Finset.sum_mul, sum_pi_toReal_dp μ, one_mul]
  simp_rw [hxy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card (Fin k → Bool) : ℝ) ≠ 0 := by positivity
  field_simp

private theorem avg_coarsening_split {k : ℕ} (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k)
    (f : (∀ i, D i) → G) (a b : ℝ) :
    (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
      ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
          (if diffOpBool f (coarseningMask P σ) x y = 0 then a else b) =
      (1 - coarseningRejectProb μ P f) * a + coarseningRejectProb μ P f * b := by
  have hpt : ∀ (σ : Fin k → Bool) (x y : ∀ i, D i),
      (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
        (if diffOpBool f (coarseningMask P σ) x y = 0 then a else b) =
      (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal * a +
        (if diffOpBool f (coarseningMask P σ) x y ≠ 0 then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0) * (b - a) := by
    intro σ x y
    by_cases h : diffOpBool f (coarseningMask P σ) x y = 0
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, zero_mul, add_zero]
    · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true]
      ring
  simp_rw [hpt, Finset.sum_add_distrib, mul_add]
  rw [avg_coarsening_const μ a]
  have h2 :
      (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
        ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          (if diffOpBool f (coarseningMask P σ) x y ≠ 0 then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0) * (b - a) =
      coarseningRejectProb μ P f * (b - a) := by
    simp_rw [← Finset.sum_mul, coarseningRejectProb_eq]
    ring
  rw [h2]
  ring

theorem alg3RejectProb_bounds (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) :
    ∀ {m : ℕ} (P : FinPartitionK ι m),
      0 ≤ alg3RejectProb k hk μ f B P ∧ alg3RejectProb k hk μ f B P ≤ 1 := by
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro m P
    by_cases hlt : m < k
    · rw [alg3RejectProb_lt k hk μ f B P hlt]
      exact ⟨by norm_num, le_rfl⟩
    · by_cases hmeq : m = k
      · subst m
        by_cases hB : B < 4
        · rw [alg3RejectProb_eq_lt k hk μ f B P hB]
          exact ⟨le_rfl, by norm_num⟩
        · rw [alg3RejectProb_eq_ge k hk μ f B P hB]
          have hrec := ih (B - 4) (by omega) P
          constructor
          · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦
              Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
                mul_nonneg (by positivity) ?_)
            split_ifs <;> linarith [hrec.1]
          · conv_rhs => rw [← avg_coarsening_const (k := k) μ 1]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
                mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            split_ifs <;> linarith [hrec.2]
      · have hgt : k < m := by omega
        by_cases hB : B < 4 + alg2MaxQueries ι
        · rw [alg3RejectProb_gt_lt k hk μ f B P hgt hB]
          exact ⟨le_rfl, by norm_num⟩
        · cases m with
          | zero => omega
          | succ m' =>
            rw [alg3RejectProb_gt_ge k hk μ f B P hgt hB]
            constructor
            · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦
                Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
                  mul_nonneg (by positivity) ?_)
              split_ifs with hdiff
              · exact (ih (B - 4) (by omega) P).1
              · set step := alg3ContractStep hk (by omega) f P σ x y hdiff
                exact (ih (B - 4 - step.2) (by omega) step.1).1
            · conv_rhs => rw [← avg_coarsening_const (k := k) μ 1]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
                Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
                  mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
              split_ifs with hdiff
              · exact (ih (B - 4) (by omega) P).2
              · set step := alg3ContractStep hk (by omega) f P σ x y hdiff
                exact (ih (B - 4 - step.2) (by omega) step.1).2

theorem alg3ExpQueries_nonneg (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) :
    ∀ {m : ℕ} (P : FinPartitionK ι m), 0 ≤ alg3ExpQueries k hk μ f B P := by
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro m P
    by_cases hlt : m < k
    · rw [alg3ExpQueries_lt k hk μ f B P hlt]
    · by_cases hmeq : m = k
      · subst m
        by_cases hB : B < 4
        · rw [alg3ExpQueries_eq_lt k hk μ f B P hB]
        · rw [alg3ExpQueries_eq_ge k hk μ f B P hB]
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦
            Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
              mul_nonneg (by positivity) ?_)
          split_ifs
          · linarith [ih (B - 4) (by omega) P]
          · norm_num
      · have hgt : k < m := by omega
        by_cases hB : B < 4 + alg2MaxQueries ι
        · rw [alg3ExpQueries_gt_lt k hk μ f B P hgt hB]
        · cases m with
          | zero => omega
          | succ m' =>
            rw [alg3ExpQueries_gt_ge k hk μ f B P hgt hB]
            refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦
              Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
                mul_nonneg (by positivity) ?_)
            split_ifs with hdiff
            · linarith [ih (B - 4) (by omega) P]
            · set step := alg3ContractStep hk (by omega) f P σ x y hdiff
              have hrec := ih (B - 4 - step.2) (by omega) step.1
              positivity

theorem alg3ExpQueries_mono (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) :
    ∀ {B₁ B₂ : ℕ}, B₁ ≤ B₂ → ∀ {m : ℕ} (P : FinPartitionK ι m),
      alg3ExpQueries k hk μ f B₁ P ≤ alg3ExpQueries k hk μ f B₂ P := by
  intro B₁
  induction B₁ using Nat.strong_induction_on with
  | _ B₁ ih =>
    intro B₂ hB m P
    by_cases hlt : m < k
    · rw [alg3ExpQueries_lt k hk μ f B₁ P hlt, alg3ExpQueries_lt k hk μ f B₂ P hlt]
    · by_cases hmeq : m = k
      · subst m
        by_cases hB1 : B₁ < 4
        · rw [alg3ExpQueries_eq_lt k hk μ f B₁ P hB1]
          exact alg3ExpQueries_nonneg k hk μ f B₂ P
        · have hB2 : ¬ B₂ < 4 := by omega
          rw [alg3ExpQueries_eq_ge k hk μ f B₁ P hB1, alg3ExpQueries_eq_ge k hk μ f B₂ P hB2]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          split_ifs
          · linarith [ih (B₁ - 4) (by omega) (by omega : B₁ - 4 ≤ B₂ - 4) P]
          · exact le_rfl
      · have hgt : k < m := by omega
        by_cases hB1 : B₁ < 4 + alg2MaxQueries ι
        · rw [alg3ExpQueries_gt_lt k hk μ f B₁ P hgt hB1]
          exact alg3ExpQueries_nonneg k hk μ f B₂ P
        · have hB2 : ¬ B₂ < 4 + alg2MaxQueries ι := by omega
          cases m with
          | zero => omega
          | succ m' =>
            rw [alg3ExpQueries_gt_ge k hk μ f B₁ P hgt hB1,
              alg3ExpQueries_gt_ge k hk μ f B₂ P hgt hB2]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
                mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            split_ifs with hdiff
            · linarith [ih (B₁ - 4) (by omega) (by omega : B₁ - 4 ≤ B₂ - 4) P]
            · set step := alg3ContractStep hk (by omega) f P σ x y hdiff
              have hrec := ih (B₁ - 4 - step.2) (by omega)
                (by omega : B₁ - 4 - step.2 ≤ B₂ - 4 - step.2) step.1
              linarith

/-- **One-sided completeness (invariant form)**: if `f` is `⊕`-partitionable with respect to `R`
and `P` refines `R`, then Algorithm 3 rejects with probability `0` under any query budget `B`. -/
theorem alg3_complete_of_refines (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    {f : (∀ i, D i) → G} {R : FinPartitionK ι k} (hf : IsAddPartitionableWith R f) (B : ℕ) :
    ∀ {m : ℕ} (P : FinPartitionK ι m), Refines P R → alg3RejectProb k hk μ f B P = 0 := by
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro m P hPR
    have hkm : k ≤ m := refines_le_card hPR
    by_cases hmeq : m = k
    · subst m
      by_cases hB : B < 4
      · exact alg3RejectProb_eq_lt k hk μ f B P hB
      · rw [alg3RejectProb_eq_ge k hk μ f B P hB]
        have hzero : ∀ σ x y,
            diffOpBool f (coarseningMask (coarsenToK P hk (le_refl k)) σ) x y = 0 :=
          fun σ x y ↦ diffOpBool_coarseningMask_eq_zero_of_refines_eq hk hPR hf σ x y
        have hrec := ih (B - 4) (by omega) P hPR
        simp [hzero, hrec]
    · have hgt : k < m := by omega
      by_cases hB : B < 4 + alg2MaxQueries ι
      · exact alg3RejectProb_gt_lt k hk μ f B P hgt hB
      · cases m with
        | zero => omega
        | succ m' =>
          rw [alg3RejectProb_gt_ge k hk μ f B P hgt hB]
          have hzero_term : ∀ σ x y,
              (if hdiff : diffOpBool f (coarseningMask (coarsenToK P hk (by omega)) σ) x y = 0
              then alg3RejectProb k hk μ f (B - 4) P
              else
                let step := alg3ContractStep hk (by omega) f P σ x y hdiff
                alg3RejectProb k hk μ f (B - 4 - step.2) step.1) = 0 := by
            intro σ x y
            split_ifs with hdiff
            · exact ih (B - 4) (by omega) P hPR
            · set step := alg3ContractStep hk (by omega) f P σ x y hdiff
              exact ih (B - 4 - step.2) (by omega) step.1
                (alg3ContractStep_refines hk (by omega) hPR hf σ x y hdiff)
          simp [hzero_term]

/-- **One-sided completeness of Algorithm 3**: every `k`-`⊕`-partitionable function is accepted
with probability `1` (rejection probability `0`) for every query budget `B`. -/
theorem alg3_complete (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    {f : (∀ i, D i) → G} (hf : IsAddPartitionable k f) (B : ℕ) :
    alg3RejectProb k hk μ f B (singletonPartition ι) = 0 := by
  rcases (isAddPartitionable_iff k f).mp hf with ⟨R, hR⟩
  exact alg3_complete_of_refines k hk μ hR B (singletonPartition ι) (singletonPartition_refines R)

/-- **Markov inequality for Algorithm 3**: every accepting path uses at least `B - step(m)`
queries, where `step(k) = 4` and `step(m) = 4 + alg2MaxQueries ι` for `m > k`. -/
theorem alg3_markov (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (B : ℕ) :
    ∀ {m : ℕ} (P : FinPartitionK ι m),
      ((B : ℝ) - (if m = k then (4 : ℝ) else (4 : ℝ) + (alg2MaxQueries ι : ℝ))) *
          (1 - alg3RejectProb k hk μ f B P) ≤
        alg3ExpQueries k hk μ f B P := by
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro m P
    by_cases hlt : m < k
    · rw [alg3RejectProb_lt k hk μ f B P hlt, alg3ExpQueries_lt k hk μ f B P hlt]
      simp
    · by_cases hmeq : m = k
      · subst m
        simp only [↓reduceIte]
        by_cases hB : B < 4
        · rw [alg3RejectProb_eq_lt k hk μ f B P hB, alg3ExpQueries_eq_lt k hk μ f B P hB]
          have : (B : ℝ) < 4 := by exact_mod_cast hB
          linarith
        · rw [alg3RejectProb_eq_ge k hk μ f B P hB, alg3ExpQueries_eq_ge k hk μ f B P hB]
          have hrec := ih (B - 4) (by omega) P
          simp only [↓reduceIte] at hrec
          have hBcast : ((B - 4 : ℕ) : ℝ) = (B : ℝ) - 4 := by
            rw [Nat.cast_sub (by omega : 4 ≤ B)]; norm_num
          have hbd := alg3RejectProb_bounds k hk μ f (B - 4) P
          have hLHS :
              ((B : ℝ) - 4) *
                (1 - (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
                  ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
                    (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
                      if diffOpBool f (coarseningMask (coarsenToK P hk (le_refl k)) σ) x y = 0 then
                        alg3RejectProb k hk μ f (B - 4) P
                      else 1) =
              (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
                ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
                  (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
                    if diffOpBool f (coarseningMask (coarsenToK P hk (le_refl k)) σ) x y = 0 then
                      ((B : ℝ) - 4) * (1 - alg3RejectProb k hk μ f (B - 4) P)
                    else 0 := by
            rw [avg_coarsening_split, avg_coarsening_split]
            ring
          rw [hLHS]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          split_ifs
          · rw [hBcast] at hrec
            nlinarith [hbd.1, hbd.2]
          · norm_num
      · have hgt : k < m := by omega
        simp only [hmeq, ↓reduceIte]
        by_cases hB : B < 4 + alg2MaxQueries ι
        · rw [alg3RejectProb_gt_lt k hk μ f B P hgt hB, alg3ExpQueries_gt_lt k hk μ f B P hgt hB]
          have : (B : ℝ) < 4 + (alg2MaxQueries ι : ℝ) := by exact_mod_cast hB
          linarith
        · cases m with
          | zero => omega
          | succ m' =>
            rw [alg3RejectProb_gt_ge k hk μ f B P hgt hB,
              alg3ExpQueries_gt_ge k hk μ f B P hgt hB]
            have hLHS :
                ((B : ℝ) - (4 + (alg2MaxQueries ι : ℝ))) *
                  (1 - (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
                    ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
                      (Cslib.Probability.PMF.pi μ x).toReal *
                        (Cslib.Probability.PMF.pi μ y).toReal *
                        if hdiff : diffOpBool f
                            (coarseningMask (coarsenToK P hk (by omega)) σ) x y = 0 then
                          alg3RejectProb k hk μ f (B - 4) P
                        else
                          let step := alg3ContractStep hk (by omega) f P σ x y hdiff
                          alg3RejectProb k hk μ f (B - 4 - step.2) step.1) =
                (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
                  ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
                    (Cslib.Probability.PMF.pi μ x).toReal *
                      (Cslib.Probability.PMF.pi μ y).toReal *
                      if hdiff : diffOpBool f
                          (coarseningMask (coarsenToK P hk (by omega)) σ) x y = 0 then
                        ((B : ℝ) - (4 + (alg2MaxQueries ι : ℝ))) *
                          (1 - alg3RejectProb k hk μ f (B - 4) P)
                      else
                        let step := alg3ContractStep hk (by omega) f P σ x y hdiff
                        ((B : ℝ) - (4 + (alg2MaxQueries ι : ℝ))) *
                          (1 - alg3RejectProb k hk μ f (B - 4 - step.2) step.1) := by
              conv_lhs => arg 2; arg 1; rw [← avg_coarsening_const (k := k) μ 1]
              rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm ((B : ℝ) - _),
                mul_assoc, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              split_ifs <;> ring
            rw [hLHS]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
                mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            split_ifs with hdiff
            · have hrec := ih (B - 4) (by omega) P
              simp only [hmeq, ↓reduceIte] at hrec
              have hBcast : ((B - 4 : ℕ) : ℝ) = (B : ℝ) - 4 := by
                rw [Nat.cast_sub (by omega : 4 ≤ B)]; norm_num
              rw [hBcast] at hrec
              have hbd := alg3RejectProb_bounds k hk μ f (B - 4) P
              nlinarith [hbd.1, hbd.2]
            · set step := alg3ContractStep hk (by omega) f P σ x y hdiff
              have hq_le : step.2 ≤ alg2MaxQueries ι :=
                alg3ContractStep_queries_le hk (by omega) f P σ x y hdiff
              have hrec := ih (B - 4 - step.2) (by omega) step.1
              have hBcast : ((B - 4 - step.2 : ℕ) : ℝ) = (B : ℝ) - 4 - (step.2 : ℝ) := by
                have hle : 4 + step.2 ≤ B := by omega
                rw [Nat.sub_sub, Nat.cast_sub hle, Nat.cast_add]
                ring
              rw [hBcast] at hrec
              have hbd := alg3RejectProb_bounds k hk μ f (B - 4 - step.2) step.1
              have hstep_le :
                  (if m' = k then (4 : ℝ) else (4 : ℝ) + (alg2MaxQueries ι : ℝ)) ≤
                  (4 : ℝ) + (alg2MaxQueries ι : ℝ) := by
                split_ifs
                · linarith [Nat.cast_nonneg (α := ℝ) (alg2MaxQueries ι)]
                · exact le_rfl
              nlinarith [hbd.1, hbd.2, hstep_le]

private theorem alg3ExpQueries_le_base (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) {p₀ : ℝ} (hp₀_pos : 0 < p₀)
    (hp₀_le : p₀ ≤ directSumSoundnessConst * addPartitionDist k μ f)
    (B : ℕ) (P : FinPartitionK ι k) :
    alg3ExpQueries k hk μ f B P ≤ 4 / p₀ := by
  by_cases hB : B < 4
  · rw [alg3ExpQueries_eq_lt k hk μ f B P hB]
    positivity
  · let Pk := coarsenToK P hk (le_refl k)
    have hp_ge : p₀ ≤ coarseningRejectProb μ Pk f := by
      have h1 := claim18 hk μ Pk f
      have h2 := addPartitionDist_le_addPartitionDistWith μ Pk f
      have hc := le_of_lt directSumSoundnessConst_pos
      nlinarith
    have hp_le1 : coarseningRejectProb μ Pk f ≤ 1 := coarseningRejectProb_le_one μ Pk f
    set E := alg3ExpQueries k hk μ f B P
    have hE_nn : 0 ≤ E := alg3ExpQueries_nonneg k hk μ f B P
    have hmono : alg3ExpQueries k hk μ f (B - 4) P ≤ E :=
      alg3ExpQueries_mono k hk μ f (Nat.sub_le B 4) P
    have hE_def : E = 4 + (1 - coarseningRejectProb μ Pk f) *
        alg3ExpQueries k hk μ f (B - 4) P := by
      dsimp only [E]
      rw [alg3ExpQueries_eq_ge k hk μ f B P hB, avg_coarsening_split]
      ring
    have hE_le : E ≤ 4 + (1 - coarseningRejectProb μ Pk f) * E := by
      have hnn : 0 ≤ 1 - coarseningRejectProb μ Pk f := by linarith
      nlinarith
    have hpE : coarseningRejectProb μ Pk f * E ≤ 4 := by linarith
    have hp₀E : p₀ * E ≤ 4 := by nlinarith
    exact (le_div_iff₀ hp₀_pos).mpr (by linarith)

/-- **Expected query complexity bound for Algorithm 3**: if `p₀ > 0` and
`p₀ ≤ directSumSoundnessConst * addPartitionDist k μ f`, then for every `r : ℕ`, every
`P : FinPartitionK ι (k + r)`, and every budget `B`,
`alg3ExpQueries k hk μ f B P ≤ r * (4 / p₀ + alg2MaxQueries ι) + 4 / p₀`. -/
theorem alg3ExpQueries_le (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) {p₀ : ℝ} (hp₀_pos : 0 < p₀)
    (hp₀_le : p₀ ≤ directSumSoundnessConst * addPartitionDist k μ f) :
    ∀ (r : ℕ) (B : ℕ) (P : FinPartitionK ι (k + r)),
      alg3ExpQueries k hk μ f B P ≤
        (r : ℝ) * (4 / p₀ + (alg2MaxQueries ι : ℝ)) + 4 / p₀ := by
  intro r
  induction r with
  | zero =>
    intro B P
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact alg3ExpQueries_le_base k hk μ f hp₀_pos hp₀_le B P
  | succ r' ih =>
    intro B P
    set E := alg3ExpQueries k hk μ f B P
    set M' : ℝ := (r' : ℝ) * (4 / p₀ + (alg2MaxQueries ι : ℝ)) + 4 / p₀
    have hM'_eq :
        ((r' + 1 : ℕ) : ℝ) * (4 / p₀ + (alg2MaxQueries ι : ℝ)) + 4 / p₀ =
        4 / p₀ + (alg2MaxQueries ι : ℝ) + M' := by
      dsimp only [M']; push_cast; ring
    rw [hM'_eq]
    have hgt : k < k + r' + 1 := Nat.lt_succ_of_le (Nat.le_add_right k r')
    by_cases hB : B < 4 + alg2MaxQueries ι
    · dsimp only [E]
      rw [alg3ExpQueries_gt_lt k hk μ f B P hgt hB]
      dsimp only [M']; positivity
    · let Pk := coarsenToK P hk (Nat.le_of_lt hgt)
      have hp_ge : p₀ ≤ coarseningRejectProb μ Pk f := by
        have h1 := claim18 hk μ Pk f
        have h2 := addPartitionDist_le_addPartitionDistWith μ Pk f
        have hc := le_of_lt directSumSoundnessConst_pos
        nlinarith
      have hmono : alg3ExpQueries k hk μ f (B - 4) P ≤ E :=
        alg3ExpQueries_mono k hk μ f (Nat.sub_le B 4) P
      have hE_le_avg :
          E ≤ (1 / (Fintype.card (Fin k → Bool) : ℝ)) *
            ∑ σ : Fin k → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
                if diffOpBool f (coarseningMask Pk σ) x y = 0 then
                  (4 : ℝ) + E
                else
                  (4 : ℝ) + (alg2MaxQueries ι : ℝ) + M' := by
        conv_lhs => dsimp only [E]; rw [alg3ExpQueries_gt_ge k hk μ f B P hgt hB]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        split_ifs with hdiff
        · linarith
        · set step := alg3ContractStep hk (Nat.le_of_lt hgt) f P σ x y hdiff
          have hq : (step.2 : ℝ) ≤ (alg2MaxQueries ι : ℝ) := by
            exact_mod_cast alg3ContractStep_queries_le hk (Nat.le_of_lt hgt) f P σ x y hdiff
          have hrec : alg3ExpQueries k hk μ f (B - 4 - step.2) step.1 ≤ M' :=
            ih (B - 4 - step.2) step.1
          linarith
      rw [avg_coarsening_split] at hE_le_avg
      have hpE : coarseningRejectProb μ Pk f * E ≤
          4 + coarseningRejectProb μ Pk f * ((alg2MaxQueries ι : ℝ) + M') := by
        linarith
      have hdiv : E ≤ 4 / coarseningRejectProb μ Pk f + (alg2MaxQueries ι : ℝ) + M' := by
        have hp_pos : 0 < coarseningRejectProb μ Pk f := lt_of_lt_of_le hp₀_pos hp_ge
        have h1 : E ≤ (4 + coarseningRejectProb μ Pk f * ((alg2MaxQueries ι : ℝ) + M')) /
            coarseningRejectProb μ Pk f := (le_div_iff₀ hp_pos).mpr (by linarith)
        have h2 : (4 + coarseningRejectProb μ Pk f * ((alg2MaxQueries ι : ℝ) + M')) /
            coarseningRejectProb μ Pk f =
            4 / coarseningRejectProb μ Pk f + (alg2MaxQueries ι : ℝ) + M' := by
          field_simp; ring
        linarith
      have h4le : 4 / coarseningRejectProb μ Pk f ≤ 4 / p₀ :=
        div_le_div_of_nonneg_left (by norm_num) hp₀_pos hp_ge
      change E ≤ _
      linarith

/-- Worst-case oracle query budget of Algorithm 3 for `n` variables, `k` parts, and distance `ε`.
When `n ≤ k`, Algorithm 2 is bypassed, eliminating the `log n` factor. -/
noncomputable def alg3Budget (n k : ℕ) (ε : ℝ) : ℕ :=
  if n ≤ k then
    3 * Nat.ceil (4 / (directSumSoundnessConst * ε)) + 4
  else
    3 * Nat.ceil (((n - k : ℕ) : ℝ) *
      (4 / (directSumSoundnessConst * ε) + (8 * Nat.clog 2 n : ℝ)) +
      4 / (directSumSoundnessConst * ε)) + 4 + 8 * Nat.clog 2 n

/-- **Query complexity bound for Theorem 2**: for `0 < ε ≤ 1`,
`alg3Budget n k ε ≤ C * ((n - k) * (Nat.clog 2 n + 1 / ε) + 1 / ε)` with universal constant
`C = 12 / directSumSoundnessConst + 40`. -/
theorem alg3Budget_bound (n k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (alg3Budget n k ε : ℝ) ≤
      (12 / directSumSoundnessConst + 40) *
        (((n - k : ℕ) : ℝ) * ((Nat.clog 2 n : ℝ) + 1 / ε) + 1 / ε) := by
  have hc_pos : 0 < directSumSoundnessConst := directSumSoundnessConst_pos
  have hinv_ge1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
  have hlog_nn : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
  unfold alg3Budget
  split_ifs with hnk
  · have hsub : n - k = 0 := Nat.sub_eq_zero_of_le hnk
    rw [hsub]
    push_cast
    have hceil : (Nat.ceil (4 / (directSumSoundnessConst * ε)) : ℝ) ≤
        4 / (directSumSoundnessConst * ε) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h1 : 3 * (4 / (directSumSoundnessConst * ε)) =
        (12 / directSumSoundnessConst) * (1 / ε) := by
      field_simp; ring
    nlinarith
  · have hnk_ge1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
      have : 1 ≤ n - k := by omega
      exact_mod_cast this
    set M : ℝ := ((n - k : ℕ) : ℝ) *
      (4 / (directSumSoundnessConst * ε) + (8 * Nat.clog 2 n : ℝ)) +
      4 / (directSumSoundnessConst * ε)
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have hceil : (Nat.ceil M : ℝ) ≤ M + 1 := le_of_lt (Nat.ceil_lt_add_one hM_nn)
    push_cast
    have hcast :
        (3 * (Nat.ceil M : ℝ) + 4 + 8 * (Nat.clog 2 n : ℝ)) ≤
        3 * M + 7 + 8 * (Nat.clog 2 n : ℝ) := by linarith
    have h3M :
        3 * M = (12 / directSumSoundnessConst) * (((n - k : ℕ) : ℝ) * (1 / ε) + 1 / ε) +
          24 * ((n - k : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) := by
      dsimp only [M]; field_simp; ring
    have h8log : 8 * (Nat.clog 2 n : ℝ) ≤ 8 * ((n - k : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) := by
      nlinarith
    have h7 : (7 : ℝ) ≤ 7 * (1 / ε) := by linarith
    have hnonneg_extra : 0 ≤ (12 / directSumSoundnessConst) *
        (((n - k : ℕ) : ℝ) * (Nat.clog 2 n : ℝ)) := by positivity
    nlinarith

/-- **Soundness of Algorithm 3**: if `addPartitionDist k μ f ≥ ε > 0`, then Algorithm 3 with
query budget `alg3Budget (Fintype.card ι) k ε` rejects with probability at least `2 / 3`. -/
theorem alg3_sound (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) {ε : ℝ} (hε : 0 < ε)
    (hfar : ε ≤ addPartitionDist k μ f) :
    (2 / 3 : ℝ) ≤
      alg3RejectProb k hk μ f (alg3Budget (Fintype.card ι) k ε) (singletonPartition ι) := by
  set n := Fintype.card ι
  set B := alg3Budget n k ε
  by_cases hlt : Fintype.card ι < k
  · rw [alg3RejectProb_lt k hk μ f B (singletonPartition ι) hlt]
    norm_num
  · have hkn : k ≤ n := by omega
    set p₀ : ℝ := directSumSoundnessConst * ε
    have hp₀_pos : 0 < p₀ := mul_pos directSumSoundnessConst_pos hε
    have hp₀_le : p₀ ≤ directSumSoundnessConst * addPartitionDist k μ f :=
      mul_le_mul_of_nonneg_left hfar (le_of_lt directSumSoundnessConst_pos)
    have hEq_n : Fintype.card ι = k + (n - k) := by omega
    have hE_le :
        alg3ExpQueries k hk μ f B (singletonPartition ι) ≤
          ((n - k : ℕ) : ℝ) * (4 / p₀ + (alg2MaxQueries ι : ℝ)) + 4 / p₀ := by
      have h := alg3ExpQueries_le k hk μ f hp₀_pos hp₀_le (n - k) B (hEq_n ▸ singletonPartition ι)
      rwa [alg3ExpQueries_cast k hk μ f B hEq_n (singletonPartition ι)] at h
    have hmarkov := alg3_markov k hk μ f B (singletonPartition ι)
    set M : ℝ := ((n - k : ℕ) : ℝ) * (4 / p₀ + (alg2MaxQueries ι : ℝ)) + 4 / p₀
    have hM_pos : 0 < M := by
      dsimp only [M]
      have h1 : 0 ≤ ((n - k : ℕ) : ℝ) * (4 / p₀ + (alg2MaxQueries ι : ℝ)) := by positivity
      have h2 : 0 < 4 / p₀ := by positivity
      linarith
    have hstep_ge :
        3 * M ≤ (B : ℝ) -
          (if Fintype.card ι = k then (4 : ℝ) else (4 : ℝ) + (alg2MaxQueries ι : ℝ)) := by
      by_cases hnk : Fintype.card ι = k
      · have hle : n ≤ k := by omega
        have hB_eq : B = 3 * Nat.ceil (4 / p₀) + 4 := by
          dsimp only [B, alg3Budget, p₀]
          simp only [hle, ↓reduceIte]
        have hM_eq : M = 4 / p₀ := by
          dsimp only [M]
          have : n - k = 0 := by omega
          simp [this]
        rw [hB_eq, hM_eq]
        simp only [hnk, ↓reduceIte]
        have hceil : 4 / p₀ ≤ (Nat.ceil (4 / p₀) : ℝ) := Nat.le_ceil _
        push_cast
        linarith
      · have hnotle : ¬ n ≤ k := by omega
        have hB_eq : B = 3 * Nat.ceil M + 4 + alg2MaxQueries ι := by
          dsimp only [B, alg3Budget, M, p₀, alg2MaxQueries]
          simp only [hnotle, ↓reduceIte]
          congr 2
          push_cast
          rfl
        rw [hB_eq]
        simp only [hnk, ↓reduceIte]
        have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil _
        push_cast
        linarith
    have hacc_nn : 0 ≤ 1 - alg3RejectProb k hk μ f B (singletonPartition ι) := by
      linarith [(alg3RejectProb_bounds k hk μ f B (singletonPartition ι)).2]
    have hprod : 3 * M * (1 - alg3RejectProb k hk μ f B (singletonPartition ι)) ≤ M := by
      nlinarith
    nlinarith

/-- **Theorem 2** (Adaptive one-sided tester for `k`-`⊕`-partitionability):
There exists a universal constant `C > 0` (`C = 12 / directSumSoundnessConst + 40`) such that for
every finite product space `(∀ i, D i, PMF.pi μ)`, abelian group `G`, `k ≥ 1`, and `ε ∈ (0, 1]`,
Algorithm 3 with query budget `B = alg3Budget (Fintype.card ι) k ε` satisfies:
1. Worst-case query budget `B ≤ C * ((n - k) * (Nat.clog 2 n + 1 / ε) + 1 / ε)`.
2. One-sided completeness: if `IsAddPartitionable k f`, it rejects with probability `0`.
3. Soundness: if `addPartitionDist k μ f ≥ ε`, it rejects with probability at least `2 / 3`. -/
theorem theorem2_additive_partition (k : ℕ) (hk : 1 ≤ k) (μ : ∀ i, PMF (D i))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (alg3Budget (Fintype.card ι) k ε : ℝ) ≤
        (12 / directSumSoundnessConst + 40) *
          (((Fintype.card ι - k : ℕ) : ℝ) *
            ((Nat.clog 2 (Fintype.card ι) : ℝ) + 1 / ε) + 1 / ε) ∧
    (∀ f : (∀ i, D i) → G, IsAddPartitionable k f →
      alg3RejectProb k hk μ f (alg3Budget (Fintype.card ι) k ε) (singletonPartition ι) = 0) ∧
    (∀ f : (∀ i, D i) → G, ε ≤ addPartitionDist k μ f →
      (2 / 3 : ℝ) ≤
        alg3RejectProb k hk μ f (alg3Budget (Fintype.card ι) k ε) (singletonPartition ι)) :=
  ⟨alg3Budget_bound (Fintype.card ι) k hε hε1,
   fun _ hf ↦ alg3_complete k hk μ hf _,
   fun f hfar ↦ alg3_sound k hk μ f hε hfar⟩

end Algorithm3AndTheorem2

end Papers.lipics_icalp_2021_33
