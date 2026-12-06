module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.StableMatching.ManyToOne
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Hospitals/Residents Problem with Lower Quotas (HRLQ) and Envy Measures

Core definitions and foundational properties for Section 2 ("Preliminaries") of Changyong Hu and
Vijay K. Garg, *"Minimal Envy Matchings in the Hospitals/Residents Problem with Lower Quotas"*
(`arXiv:2110.15559`, `main.tex:94-122`).

Built directly on top of `Cslib.Algorithms.Lean.StableMatching.ManyToOneInstance` and
`Cslib.Algorithms.Lean.StableMatching.ManyToOneMatching`.

## Main definitions

- `Papers.arxiv_2110_15559.HRLQInstance`: HRLQ instance extending `ManyToOneInstance` with lower
  quotas `l_h ≤ u_h`, strict preference lists (`Nodup`), and mutual acceptability.
- `Papers.arxiv_2110_15559.HRLQInstance.IsFeasibleMatching`: individually rational matching
  satisfying `l_h ≤ |M(h)| ≤ u_h` for every hospital `h`.
- `Papers.arxiv_2110_15559.HRLQInstance.IsEnvyPair`: Definition 1 (`main.tex:99-101`).
- `Papers.arxiv_2110_15559.HRLQInstance.HasJustifiedEnvy`: Definition 2 (`main.tex:103-105`).
- `Papers.arxiv_2110_15559.HRLQInstance.IsEnvyFree`: Definition 3 (`main.tex:107-109`).
- `Papers.arxiv_2110_15559.HRLQInstance.IsEnvyResident`: Definition 4 (`main.tex:115-117`).
- `Papers.arxiv_2110_15559.HRLQInstance.IsZeroOneQuota`: 0-1 quota restriction (`[0, 1]` or
  `[1, 1]`, `main.tex:113`).
- `Papers.arxiv_2110_15559.RawHRLQInstance`, `Papers.arxiv_2110_15559.HRLQDecisionInstance`,
  `Papers.arxiv_2110_15559.encRawHRLQInstance`,
  `Papers.arxiv_2110_15559.encHRLQDecisionInstance`: concrete binary-encoded decision instances
  and languages `MinEPHRLQ`, `MinEP01HRLQ`, `MinERHRLQ`, and `MinBP01HRLQ`.

## Main results

- `Papers.arxiv_2110_15559.HRLQInstance.isEnvyFree_iff_no_justifiedEnvy`: equivalence of
  envy-freeness via envy-pairs and via justified envy (`main.tex:108`).
- `Papers.arxiv_2110_15559.HRLQInstance.IsEnvyPair.isBlockingPair`: every envy-pair is a
  blocking pair (`main.tex:239`).
- `Papers.arxiv_2110_15559.HRLQInstance.two_le_edges_card_of_envyPair`: any instance admitting an
  envy-pair has at least two acceptable edges.
- `Papers.arxiv_2110_15559.HRLQInstance.exists_isMinEPMatching`,
  `Papers.arxiv_2110_15559.HRLQInstance.exists_isMinERMatching`: existence of minimum-envy
  feasible matchings whenever a feasible matching exists.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching
open Turing.MultiTapeTM

/-! ### 1. HRLQ Instances and Matching Status Predicates -/

/-- An instance `I = (G, ≻, l, u)` of the Hospitals/Residents Problem with Lower Quotas (HRLQ)
with `m` residents (`Fin m`) and `n` hospitals (`Fin n`), extending `ManyToOneInstance m n`
(`main.tex:95`). -/
@[ext]
structure HRLQInstance (m n : ℕ) extends ManyToOneInstance m n where
  /-- Lower quota `l_h` of each hospital `h`. -/
  lower : Fin n → ℕ
  /-- Every hospital satisfies `l_h ≤ u_h`. -/
  lower_le_upper : ∀ h, lower h ≤ quota h
  /-- Each resident's preference list is a strict order without duplicates. -/
  resPref_nodup : ∀ r, (resPref r).Nodup
  /-- Each hospital's preference list is a strict order without duplicates. -/
  hospPref_nodup : ∀ h, (hospPref h).Nodup
  /-- Mutual acceptability: `(r, h) ∈ E` iff `h ∈ resPref r` iff `r ∈ hospPref h`. -/
  mem_resPref_iff : ∀ r h, h ∈ resPref r ↔ r ∈ hospPref h

namespace HRLQInstance

variable {m n : ℕ} (I : HRLQInstance m n)

/-- Upper quota `u_h` of hospital `h` (alias for `I.quota h`). -/
abbrev upper (h : Fin n) : ℕ := I.quota h

/-- Acceptability predicate `(r, h) ∈ E` in the bipartite graph `G = (R ∪ H, E)`. -/
@[expose] def Acceptable (r : Fin m) (h : Fin n) : Prop :=
  h ∈ I.resPref r

instance (r : Fin m) (h : Fin n) : Decidable (I.Acceptable r h) :=
  inferInstanceAs (Decidable (h ∈ I.resPref r))

/-- Mutual acceptability characterization of `I.Acceptable r h`. -/
theorem acceptable_iff_mem_hospPref (r : Fin m) (h : Fin n) :
    I.Acceptable r h ↔ r ∈ I.hospPref h :=
  I.mem_resPref_iff r h

/-- The edge set `E ⊆ R × H` of mutually acceptable resident–hospital pairs. -/
@[expose] def edges : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦ I.Acceptable p.1 p.2

/-- Membership in `I.edges` characterizes mutual acceptability. -/
@[simp] theorem mem_edges {p : Fin m × Fin n} :
    p ∈ I.edges ↔ p.2 ∈ I.resPref p.1 := by
  unfold edges
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Acceptable]

/-- The number of acceptable edges equals the sum of lengths of resident preference lists. -/
theorem card_edges_eq_sum_resPref :
    I.edges.card = ∑ r : Fin m, (I.resPref r).length := by
  classical
  have hbij : I.edges =
      (Finset.univ : Finset (Fin m)).biUnion fun r ↦
        (I.resPref r).toFinset.map ⟨fun h ↦ (r, h), fun _ _ hEq ↦ (Prod.mk.inj hEq).2⟩ := by
    ext ⟨r, h⟩
    simp only [mem_edges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      List.mem_toFinset]
    exact ⟨fun hr ↦ ⟨r, h, hr, rfl⟩, by rintro ⟨_, _, hr, hEq⟩; cases hEq; exact hr⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_map, List.toFinset_card_of_nodup (I.resPref_nodup r)]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- The number of acceptable edges equals the sum of lengths of hospital preference lists. -/
theorem card_edges_eq_sum_hospPref :
    I.edges.card = ∑ h : Fin n, (I.hospPref h).length := by
  classical
  have hbij : I.edges =
      (Finset.univ : Finset (Fin n)).biUnion fun h ↦
        (I.hospPref h).toFinset.map ⟨fun r ↦ (r, h), fun _ _ hEq ↦ (Prod.mk.inj hEq).1⟩ := by
    ext ⟨r, h⟩
    simp only [mem_edges, I.mem_resPref_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, List.mem_toFinset]
    exact ⟨fun hh ↦ ⟨h, r, hh, rfl⟩, by rintro ⟨_, _, hh, hEq⟩; cases hEq; exact hh⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.card_map, List.toFinset_card_of_nodup (I.hospPref_nodup h)]
  · intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).2.symm

/-- Hospital `h` is under-subscribed in `M` if `|M(h)| < u_h` (`main.tex:97`). -/
@[expose] def IsUnderSubscribed (M : ManyToOneMatching m n) (h : Fin n) : Prop :=
  (M.residents h).card < I.quota h

/-- Hospital `h` is fully-subscribed in `M` if `|M(h)| = u_h` (`main.tex:97`). -/
@[expose] def IsFullySubscribed (M : ManyToOneMatching m n) (h : Fin n) : Prop :=
  (M.residents h).card = I.quota h

/-- Hospital `h` is over-subscribed in `M` if `|M(h)| > u_h` (`main.tex:97`). -/
@[expose] def IsOverSubscribed (M : ManyToOneMatching m n) (h : Fin n) : Prop :=
  I.quota h < (M.residents h).card

/-- Hospital `h` is deficient in `M` if `|M(h)| < l_h` (`main.tex:97`). -/
@[expose] def IsDeficient (M : ManyToOneMatching m n) (h : Fin n) : Prop :=
  (M.residents h).card < I.lower h

/-- `M` is a feasible matching in the HRLQ instance `I` if every matched pair is mutually
acceptable and no hospital is deficient or over-subscribed (`main.tex:97`). -/
@[expose] def IsFeasibleMatching (M : ManyToOneMatching m n) : Prop :=
  I.IsIndividuallyRational M ∧ (∀ h, ¬ I.IsDeficient M h) ∧ (∀ h, ¬ I.IsOverSubscribed M h)

instance (M : ManyToOneMatching m n) : Decidable (I.IsFeasibleMatching M) := by
  unfold IsFeasibleMatching ManyToOneInstance.IsIndividuallyRational IsDeficient IsOverSubscribed
  exact inferInstance

/-- Explicit quota characterization of feasible matchings in an HRLQ instance. -/
theorem isFeasibleMatching_iff {M : ManyToOneMatching m n} :
    I.IsFeasibleMatching M ↔
      I.IsIndividuallyRational M ∧
        ∀ h, I.lower h ≤ (M.residents h).card ∧ (M.residents h).card ≤ I.quota h := by
  simp only [IsFeasibleMatching, IsDeficient, IsOverSubscribed, not_lt, forall_and]

/-- Every feasible matching in `I` is feasible in the underlying upper-quota `ManyToOneInstance`. -/
theorem IsFeasibleMatching.toManyToOne_isFeasible {I : HRLQInstance m n} {M : ManyToOneMatching m n}
    (hM : I.IsFeasibleMatching M) : I.toManyToOneInstance.IsFeasible M :=
  fun h ↦ (I.isFeasibleMatching_iff.1 hM).2 h |>.2

/-- Every feasible matching satisfies the lower-quota bound at every hospital. -/
theorem IsFeasibleMatching.lower_le_card {I : HRLQInstance m n} {M : ManyToOneMatching m n}
    (hM : I.IsFeasibleMatching M) (h : Fin n) : I.lower h ≤ (M.residents h).card :=
  ((I.isFeasibleMatching_iff.1 hM).2 h).1

/-- Every feasible matching satisfies the upper-quota bound at every hospital. -/
theorem IsFeasibleMatching.card_le_upper {I : HRLQInstance m n} {M : ManyToOneMatching m n}
    (hM : I.IsFeasibleMatching M) (h : Fin n) : (M.residents h).card ≤ I.quota h :=
  ((I.isFeasibleMatching_iff.1 hM).2 h).2

/-- A matching is feasible in `I` only if the total lower quota does not exceed `|R|`
(`main.tex:121`). -/
theorem sum_lower_le_of_isFeasibleMatching {M : ManyToOneMatching m n}
    (hM : I.IsFeasibleMatching M) : (∑ h : Fin n, I.lower h) ≤ m := by
  calc ∑ h : Fin n, I.lower h
      ≤ ∑ h : Fin n, (M.residents h).card :=
        Finset.sum_le_sum fun h _ ↦ hM.lower_le_card h
    _ = ((Finset.univ : Finset (Fin n)).biUnion M.residents).card := by
        rw [Finset.card_biUnion]
        intro h₁ _ h₂ _ hne
        refine Finset.disjoint_left.2 fun r hr₁ hr₂ ↦ ?_
        rw [ManyToOneMatching.mem_residents] at hr₁ hr₂
        exact hne (Option.some.inj (hr₁.symm.trans hr₂))
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = m := by simp

/-- The 0-1 quota restriction: every hospital has quota `[0, 1]` or `[1, 1]` (`main.tex:113`). -/
@[expose] def IsZeroOneQuota : Prop :=
  ∀ h : Fin n, (I.lower h = 0 ∧ I.quota h = 1) ∨ (I.lower h = 1 ∧ I.quota h = 1)

instance : Decidable I.IsZeroOneQuota :=
  inferInstanceAs (Decidable (∀ _, _))

/-! ### 2. Envy-Pairs, Justified Envy, Envy-Freeness, and Envy-Residents -/

/-- **Definition 1** (`main.tex:99-101`): given a matching `M`, `(r, h)` is an **envy-pair** if
`h ≻_r M(r)` and `r ≻_h r'` for some `r' ∈ M(h)`. -/
@[expose] def IsEnvyPair (M : ManyToOneMatching m n) (r : Fin m) (h : Fin n) : Prop :=
  I.resRank r (some h) < I.resRank r (M.hospital r) ∧
    ∃ r' ∈ M.residents h, I.hospRank h r < I.hospRank h r'

instance (M : ManyToOneMatching m n) (r : Fin m) (h : Fin n) : Decidable (I.IsEnvyPair M r h) :=
  inferInstanceAs (Decidable (_ ∧ ∃ _, _))

/-- Every envy-pair `(r, h)` is mutually acceptable (`(r, h) ∈ E`). -/
theorem IsEnvyPair.acceptable {I : HRLQInstance m n} {M : ManyToOneMatching m n} {r : Fin m}
    {h : Fin n} (he : I.IsEnvyPair M r h) : I.Acceptable r h := by
  have hlt : I.resRank r (some h) < I.resRank r none :=
    lt_of_lt_of_le he.1 (I.resRank_le_resRank_none r (M.hospital r))
  exact (I.resRank_some_lt_none_iff r h).1 hlt

/-- Every envy-pair `(r, h)` is a blocking pair (`main.tex:239`). -/
theorem IsEnvyPair.isBlockingPair {I : HRLQInstance m n} {M : ManyToOneMatching m n} {r : Fin m}
    {h : Fin n} (he : I.IsEnvyPair M r h) : I.IsBlockingPair M r h :=
  ⟨he.1, (I.acceptable_iff_mem_hospPref r h).1 he.acceptable, Or.inr he.2⟩

/-- For a matching in which hospital `h` is not under-subscribed, blocking pairs involving `h`
coincide with envy-pairs (`main.tex:239`). -/
theorem isBlockingPair_iff_isEnvyPair_of_not_underSubscribed {M : ManyToOneMatching m n}
    {r : Fin m} {h : Fin n} (hfull : ¬ I.IsUnderSubscribed M h) :
    I.IsBlockingPair M r h ↔ I.IsEnvyPair M r h := by
  constructor
  · rintro ⟨hres, _, hunder | henvy⟩
    · exact absurd hunder hfull
    · exact ⟨hres, henvy⟩
  · exact IsEnvyPair.isBlockingPair

/-- A matched pair `(r, h)` cannot be an envy-pair. -/
theorem not_isEnvyPair_of_hospital_eq {M : ManyToOneMatching m n} {r : Fin m} {h : Fin n}
    (hMr : M.hospital r = some h) : ¬ I.IsEnvyPair M r h := by
  intro he
  have h1 := he.1
  rw [hMr] at h1
  exact lt_irrefl _ h1

/-- **Definition 2** (`main.tex:103-105`): resident `r` has **justified envy** toward `r'` in `M`
if `r'` is matched to some hospital `h` with `h ≻_r M(r)` and `r ≻_h r'`. -/
@[expose] def HasJustifiedEnvy (M : ManyToOneMatching m n) (r r' : Fin m) : Prop :=
  ∃ h : Fin n, M.hospital r' = some h ∧
    I.resRank r (some h) < I.resRank r (M.hospital r) ∧
    I.hospRank h r < I.hospRank h r'

instance (M : ManyToOneMatching m n) (r r' : Fin m) : Decidable (I.HasJustifiedEnvy M r r') :=
  inferInstanceAs (Decidable (∃ _, _))

/-- **Definition 3** (`main.tex:107-109`): `M` is **envy-free** if there is no envy-pair in `M`. -/
@[expose] def IsEnvyFree (M : ManyToOneMatching m n) : Prop :=
  ∀ r h, ¬ I.IsEnvyPair M r h

instance (M : ManyToOneMatching m n) : Decidable (I.IsEnvyFree M) :=
  inferInstanceAs (Decidable (∀ _ _, _))

/-- Equivalence in Definition 3 (`main.tex:108`): a matching is envy-free iff no resident has
justified envy toward another resident. -/
theorem isEnvyFree_iff_no_justifiedEnvy (M : ManyToOneMatching m n) :
    I.IsEnvyFree M ↔ ∀ r r', ¬ I.HasJustifiedEnvy M r r' := by
  constructor
  · intro hef r r' ⟨h, hMr', hres, hhosp⟩
    exact hef r h ⟨hres, r', ManyToOneMatching.mem_residents.2 hMr', hhosp⟩
  · intro hno r h ⟨hres, r', hr', hhosp⟩
    exact hno r r' ⟨h, ManyToOneMatching.mem_residents.1 hr', hres, hhosp⟩

/-- The finite set of envy-pairs of `M` in `I`. -/
@[expose] def envyPairs (M : ManyToOneMatching m n) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦ I.IsEnvyPair M p.1 p.2

/-- Membership in `I.envyPairs M`. -/
@[simp] theorem mem_envyPairs {M : ManyToOneMatching m n} {p : Fin m × Fin n} :
    p ∈ I.envyPairs M ↔ I.IsEnvyPair M p.1 p.2 := by
  simp [envyPairs]

/-- Every envy-pair of `M` belongs to the edge set `I.edges`. -/
theorem envyPairs_subset_edges (M : ManyToOneMatching m n) :
    I.envyPairs M ⊆ I.edges := by
  intro p hp
  rw [mem_envyPairs] at hp
  rw [mem_edges]
  exact hp.acceptable

/-- The number of envy-pairs of `M` in `I`. -/
@[expose] def envyPairCount (M : ManyToOneMatching m n) : ℕ :=
  (I.envyPairs M).card

/-- Cardinality characterization of `envyPairCount`. -/
theorem envyPairCount_eq_card (M : ManyToOneMatching m n) :
    I.envyPairCount M = (I.envyPairs M).card := rfl

/-- A matching is envy-free iff its envy-pair count is zero. -/
theorem isEnvyFree_iff_envyPairCount_eq_zero (M : ManyToOneMatching m n) :
    I.IsEnvyFree M ↔ I.envyPairCount M = 0 := by
  simp only [IsEnvyFree, envyPairCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    mem_envyPairs, Prod.forall]

/-- Any individually rational matching admitting an envy-pair lives in an instance with at least
two acceptable edges (both `(r, h)` and `(r', h)`). -/
theorem two_le_edges_card_of_envyPair {M : ManyToOneMatching m n}
    (hir : I.IsIndividuallyRational M) {r : Fin m} {h : Fin n} (he : I.IsEnvyPair M r h) :
    2 ≤ I.edges.card := by
  rcases he.2 with ⟨r', hr', _⟩
  have hMr' : M.hospital r' = some h := ManyToOneMatching.mem_residents.1 hr'
  have hne : r ≠ r' := by
    intro hrr'
    subst hrr'
    exact I.not_isEnvyPair_of_hospital_eq hMr' he
  have h1 : (r, h) ∈ I.edges := (I.mem_edges).2 he.acceptable
  have h2 : (r', h) ∈ I.edges := (I.mem_edges).2 (hir r' h hMr').1
  have hsub : ({(r, h), (r', h)} : Finset (Fin m × Fin n)) ⊆ I.edges := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hpair : ({(r, h), (r', h)} : Finset (Fin m × Fin n)).card = 2 := by
    rw [Finset.card_pair]
    intro heq
    exact hne (Prod.mk.inj heq).1
  exact hpair ▸ Finset.card_le_card hsub

/-- In an instance with at most one acceptable edge, every individually rational matching is
envy-free. -/
theorem envyPairCount_eq_zero_of_edges_card_le_one {M : ManyToOneMatching m n}
    (hir : I.IsIndividuallyRational M) (hE : I.edges.card ≤ 1) :
    I.envyPairCount M = 0 := by
  rw [← I.isEnvyFree_iff_envyPairCount_eq_zero]
  intro r h he
  have := I.two_le_edges_card_of_envyPair hir he
  omega

/-- The finite set of blocking pairs of `M` in `I`. -/
@[expose] def blockingPairs (M : ManyToOneMatching m n) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦ I.IsBlockingPair M p.1 p.2

/-- The number of blocking pairs of `M` in `I`. -/
@[expose] def blockingPairCount (M : ManyToOneMatching m n) : ℕ :=
  (I.blockingPairs M).card

/-- When no hospital is under-subscribed in `M`, the blocking-pair count equals the envy-pair
count (`main.tex:239`). -/
theorem blockingPairCount_eq_envyPairCount_of_fullySubscribed {M : ManyToOneMatching m n}
    (hfull : ∀ h, I.IsFullySubscribed M h) :
    I.blockingPairCount M = I.envyPairCount M := by
  unfold blockingPairCount envyPairCount blockingPairs envyPairs
  congr 1
  ext ⟨r, h⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact I.isBlockingPair_iff_isEnvyPair_of_not_underSubscribed (by
    unfold IsUnderSubscribed
    rw [hfull h]
    exact lt_irrefl _)

/-- **Definition 4** (`main.tex:115-117`): resident `r` is an **envy-resident** in `M` if there
exists a hospital `h` such that `(r, h)` is an envy-pair in `M`. -/
@[expose] def IsEnvyResident (M : ManyToOneMatching m n) (r : Fin m) : Prop :=
  ∃ h : Fin n, I.IsEnvyPair M r h

instance (M : ManyToOneMatching m n) (r : Fin m) : Decidable (I.IsEnvyResident M r) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- The finite set of envy-residents of `M` in `I`. -/
@[expose] def envyResidents (M : ManyToOneMatching m n) : Finset (Fin m) :=
  Finset.univ.filter fun r ↦ I.IsEnvyResident M r

/-- Membership in `I.envyResidents M`. -/
@[simp] theorem mem_envyResidents {M : ManyToOneMatching m n} {r : Fin m} :
    r ∈ I.envyResidents M ↔ I.IsEnvyResident M r := by
  simp [envyResidents]

/-- The number of envy-residents of `M` in `I`. -/
@[expose] def envyResidentCount (M : ManyToOneMatching m n) : ℕ :=
  (I.envyResidents M).card

/-! ### 3. Minimum-Envy Optimal Matchings -/

/-- `I` admits at least one feasible matching. -/
@[expose] def HasFeasibleMatching : Prop :=
  ∃ M : ManyToOneMatching m n, I.IsFeasibleMatching M

/-- `M` is an optimal solution for **Min-EP HRLQ** (`main.tex:113`): it is feasible and minimizes
the number of envy-pairs among all feasible matchings. -/
@[expose] def IsMinEPMatching (M : ManyToOneMatching m n) : Prop :=
  I.IsFeasibleMatching M ∧ ∀ M', I.IsFeasibleMatching M' → I.envyPairCount M ≤ I.envyPairCount M'

/-- `M` is an optimal solution for **Min-ER HRLQ** (`main.tex:119`): it is feasible and minimizes
the number of envy-residents among all feasible matchings. -/
@[expose] def IsMinERMatching (M : ManyToOneMatching m n) : Prop :=
  I.IsFeasibleMatching M ∧
    ∀ M', I.IsFeasibleMatching M' → I.envyResidentCount M ≤ I.envyResidentCount M'

private local instance instFintypeManyToOneMatching : Fintype (ManyToOneMatching m n) :=
  Fintype.ofEquiv (Fin m → Option (Fin n))
    { toFun := ManyToOneMatching.mk
      invFun := ManyToOneMatching.hospital
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

/-- Whenever `I` admits a feasible matching, there exists a Min-EP optimal matching. -/
theorem exists_isMinEPMatching (hfeas : I.HasFeasibleMatching) :
    ∃ M : ManyToOneMatching m n, I.IsMinEPMatching M := by
  let S : Finset (ManyToOneMatching m n) := Finset.univ.filter fun M ↦ I.IsFeasibleMatching M
  have hne : S.Nonempty := by
    rcases hfeas with ⟨M, hM⟩
    exact ⟨M, Finset.mem_filter.2 ⟨Finset.mem_univ M, hM⟩⟩
  obtain ⟨M, hMS, hmin⟩ := S.exists_min_image I.envyPairCount hne
  exact ⟨M, (Finset.mem_filter.1 hMS).2, fun M' hM' ↦
    hmin M' (Finset.mem_filter.2 ⟨Finset.mem_univ M', hM'⟩)⟩

/-- Whenever `I` admits a feasible matching, there exists a Min-ER optimal matching. -/
theorem exists_isMinERMatching (hfeas : I.HasFeasibleMatching) :
    ∃ M : ManyToOneMatching m n, I.IsMinERMatching M := by
  let S : Finset (ManyToOneMatching m n) := Finset.univ.filter fun M ↦ I.IsFeasibleMatching M
  have hne : S.Nonempty := by
    rcases hfeas with ⟨M, hM⟩
    exact ⟨M, Finset.mem_filter.2 ⟨Finset.mem_univ M, hM⟩⟩
  obtain ⟨M, hMS, hmin⟩ := S.exists_min_image I.envyResidentCount hne
  exact ⟨M, (Finset.mem_filter.1 hMS).2, fun M' hM' ↦
    hmin M' (Finset.mem_filter.2 ⟨Finset.mem_univ M', hM'⟩)⟩

/-- Minimum number of envy-pairs among feasible matchings of `I` (defined as `0` if infeasible). -/
noncomputable def minEnvyPairs : ℕ :=
  @dite _ I.HasFeasibleMatching (Classical.propDecidable _)
    (fun h ↦ I.envyPairCount (I.exists_isMinEPMatching h).choose) (fun _ ↦ 0)

/-- Every Min-EP optimal matching achieves `I.minEnvyPairs` envy-pairs. -/
theorem IsMinEPMatching.envyPairCount_eq {I : HRLQInstance m n} {M : ManyToOneMatching m n}
    (hM : I.IsMinEPMatching M) : I.envyPairCount M = I.minEnvyPairs := by
  have hfeas : I.HasFeasibleMatching := ⟨M, hM.1⟩
  simp only [minEnvyPairs, hfeas, ↓reduceDIte]
  have hch := (I.exists_isMinEPMatching hfeas).choose_spec
  exact le_antisymm (hM.2 _ hch.1) (hch.2 _ hM.1)

/-- `I.minEnvyPairs` lower-bounds the envy-pair count of every feasible matching. -/
theorem minEnvyPairs_le {M : ManyToOneMatching m n} (hM : I.IsFeasibleMatching M) :
    I.minEnvyPairs ≤ I.envyPairCount M := by
  have hfeas : I.HasFeasibleMatching := ⟨M, hM⟩
  simp only [minEnvyPairs, hfeas, ↓reduceDIte]
  exact (I.exists_isMinEPMatching hfeas).choose_spec.2 M hM

/-- Minimum number of envy-residents among feasible matchings of `I` (`0` if infeasible). -/
noncomputable def minEnvyResidents : ℕ :=
  @dite _ I.HasFeasibleMatching (Classical.propDecidable _)
    (fun h ↦ I.envyResidentCount (I.exists_isMinERMatching h).choose) (fun _ ↦ 0)

/-- Every Min-ER optimal matching achieves `I.minEnvyResidents` envy-residents. -/
theorem IsMinERMatching.envyResidentCount_eq {I : HRLQInstance m n} {M : ManyToOneMatching m n}
    (hM : I.IsMinERMatching M) : I.envyResidentCount M = I.minEnvyResidents := by
  have hfeas : I.HasFeasibleMatching := ⟨M, hM.1⟩
  simp only [minEnvyResidents, hfeas, ↓reduceDIte]
  have hch := (I.exists_isMinERMatching hfeas).choose_spec
  exact le_antisymm (hM.2 _ hch.1) (hch.2 _ hM.1)

/-- `I.minEnvyResidents` lower-bounds the envy-resident count of every feasible matching. -/
theorem minEnvyResidents_le {M : ManyToOneMatching m n} (hM : I.IsFeasibleMatching M) :
    I.minEnvyResidents ≤ I.envyResidentCount M := by
  have hfeas : I.HasFeasibleMatching := ⟨M, hM⟩
  simp only [minEnvyResidents, hfeas, ↓reduceDIte]
  exact (I.exists_isMinERMatching hfeas).choose_spec.2 M hM

end HRLQInstance

/-! ### 4. Raw Encodable HRLQ Instances and Decision Problems -/

/-- A concrete, finite, list-based HRLQ instance suitable for binary encoding in complexity
reductions. -/
@[ext]
structure RawHRLQInstance where
  /-- Number of residents `|R|`. -/
  numResidents : ℕ
  /-- Number of hospitals `|H|`. -/
  numHospitals : ℕ
  /-- Resident preference lists (one list of hospital indices per resident). -/
  resPrefs : List (List ℕ)
  /-- Hospital preference lists (one list of resident indices per hospital). -/
  hospPrefs : List (List ℕ)
  /-- Hospital lower quotas. -/
  lowers : List ℕ
  /-- Hospital upper quotas. -/
  uppers : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `RawHRLQInstance`: exact list lengths, in-bounds indices, strict
preference lists (`Nodup`), mutual acceptability, and `l_h ≤ u_h`. -/
structure RawHRLQInstance.IsValid (raw : RawHRLQInstance) : Prop where
  /-- `resPrefs` has length `numResidents`. -/
  len_resPrefs : raw.resPrefs.length = raw.numResidents
  /-- `hospPrefs` has length `numHospitals`. -/
  len_hospPrefs : raw.hospPrefs.length = raw.numHospitals
  /-- `lowers` has length `numHospitals`. -/
  len_lowers : raw.lowers.length = raw.numHospitals
  /-- `uppers` has length `numHospitals`. -/
  len_uppers : raw.uppers.length = raw.numHospitals
  /-- Every hospital in a resident's preference list is `< numHospitals`. -/
  resPrefs_lt : ∀ r (hr : r < raw.numResidents),
    ∀ h ∈ raw.resPrefs[r]'(len_resPrefs ▸ hr), h < raw.numHospitals
  /-- Every resident in a hospital's preference list is `< numResidents`. -/
  hospPrefs_lt : ∀ h (hh : h < raw.numHospitals),
    ∀ r ∈ raw.hospPrefs[h]'(len_hospPrefs ▸ hh), r < raw.numResidents
  /-- Each resident's preference list has no duplicates. -/
  resPrefs_nodup : ∀ r (hr : r < raw.numResidents),
    (raw.resPrefs[r]'(len_resPrefs ▸ hr)).Nodup
  /-- Each hospital's preference list has no duplicates. -/
  hospPrefs_nodup : ∀ h (hh : h < raw.numHospitals),
    (raw.hospPrefs[h]'(len_hospPrefs ▸ hh)).Nodup
  /-- Mutual acceptability between residents and hospitals. -/
  mutual_accept : ∀ r (hr : r < raw.numResidents) h (hh : h < raw.numHospitals),
    h ∈ raw.resPrefs[r]'(len_resPrefs ▸ hr) ↔ r ∈ raw.hospPrefs[h]'(len_hospPrefs ▸ hh)
  /-- Every hospital satisfies `l_h ≤ u_h`. -/
  lower_le_upper : ∀ h (hh : h < raw.numHospitals),
    raw.lowers[h]'(len_lowers ▸ hh) ≤ raw.uppers[h]'(len_uppers ▸ hh)

/-- Convert a valid `RawHRLQInstance` into an `HRLQInstance`. -/
@[expose] def RawHRLQInstance.toHRLQInstance (raw : RawHRLQInstance) (hv : raw.IsValid) :
    HRLQInstance raw.numResidents raw.numHospitals where
  resPref r :=
    (raw.resPrefs[r.1]'(by rw [hv.len_resPrefs]; exact r.2)).attach.map fun x ↦
      ⟨x.1, hv.resPrefs_lt r.1 r.2 x.1 x.2⟩
  hospPref h :=
    (raw.hospPrefs[h.1]'(by rw [hv.len_hospPrefs]; exact h.2)).attach.map fun x ↦
      ⟨x.1, hv.hospPrefs_lt h.1 h.2 x.1 x.2⟩
  quota h := raw.uppers[h.1]'(by rw [hv.len_uppers]; exact h.2)
  lower h := raw.lowers[h.1]'(by rw [hv.len_lowers]; exact h.2)
  lower_le_upper h := hv.lower_le_upper h.1 h.2
  resPref_nodup r := by
    refine (hv.resPrefs_nodup r.1 r.2).attach.map ?_
    intro ⟨a, _⟩ ⟨b, _⟩ hab
    exact Subtype.ext (congrArg Fin.val hab)
  hospPref_nodup h := by
    refine (hv.hospPrefs_nodup h.1 h.2).attach.map ?_
    intro ⟨a, _⟩ ⟨b, _⟩ hab
    exact Subtype.ext (congrArg Fin.val hab)
  mem_resPref_iff r h := by
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, heq⟩
      have ha' : a = h.1 := congrArg Fin.val heq
      subst ha'
      exact ⟨r.1, (hv.mutual_accept r.1 r.2 h.1 h.2).1 ha, rfl⟩
    · rintro ⟨a, ha, heq⟩
      have ha' : a = r.1 := congrArg Fin.val heq
      subst ha'
      exact ⟨h.1, (hv.mutual_accept r.1 r.2 h.1 h.2).2 ha, rfl⟩

/-- The lower quota of hospital `h` in `raw.toHRLQInstance hv`. -/
theorem RawHRLQInstance.toHRLQInstance_lower (raw : RawHRLQInstance) (hv : raw.IsValid)
    (h : Fin raw.numHospitals) :
    (raw.toHRLQInstance hv).lower h = raw.lowers[h.1]'(by rw [hv.len_lowers]; exact h.2) := rfl

/-- The upper quota of hospital `h` in `raw.toHRLQInstance hv`. -/
theorem RawHRLQInstance.toHRLQInstance_quota (raw : RawHRLQInstance) (hv : raw.IsValid)
    (h : Fin raw.numHospitals) :
    (raw.toHRLQInstance hv).quota h = raw.uppers[h.1]'(by rw [hv.len_uppers]; exact h.2) := rfl

/-- The resident preference list of `raw.toHRLQInstance hv` maps to `raw.resPrefs[r]` via `Fin.val`.
-/
theorem RawHRLQInstance.map_val_resPref (raw : RawHRLQInstance) (hv : raw.IsValid)
    (r : Fin raw.numResidents) :
    ((raw.toHRLQInstance hv).resPref r).map Fin.val =
      raw.resPrefs[r.1]'(by rw [hv.len_resPrefs]; exact r.2) := by
  simp [toHRLQInstance]

/-- The hospital preference list of `raw.toHRLQInstance hv` maps to `raw.hospPrefs[h]` via
`Fin.val`. -/
theorem RawHRLQInstance.map_val_hospPref (raw : RawHRLQInstance) (hv : raw.IsValid)
    (h : Fin raw.numHospitals) :
    ((raw.toHRLQInstance hv).hospPref h).map Fin.val =
      raw.hospPrefs[h.1]'(by rw [hv.len_hospPrefs]; exact h.2) := by
  simp [toHRLQInstance]

/-- A decision instance `(inst, bound)` for minimum-envy (or minimum-blocking-pair) HRLQ. -/
@[ext]
structure HRLQDecisionInstance where
  /-- The underlying raw HRLQ instance. -/
  inst : RawHRLQInstance
  /-- The target upper bound on the number of envy-pairs, envy-residents, or blocking pairs. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple encoding of `RawHRLQInstance` using standard binary naturals and framed lists. -/
@[expose] def encRawHRLQFields :
    (ℕ × ℕ × List (List ℕ) × List (List ℕ) × List ℕ × List ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat (encPair (encList (encList encNat))
    (encPair (encList (encList encNat)) (encPair (encList encNat) (encList encNat)))))

/-- Binary encoding of `RawHRLQInstance` as a bit string. -/
@[expose] def encRawHRLQInstance : RawHRLQInstance ↪ List Bool :=
  ⟨fun raw ↦ encRawHRLQFields
    (raw.numResidents, raw.numHospitals, raw.resPrefs, raw.hospPrefs, raw.lowers, raw.uppers),
   by
    intro a b hab
    have h := encRawHRLQFields.injective hab
    rcases a with ⟨r1, h1, rp1, hp1, l1, u1⟩
    rcases b with ⟨r2, h2, rp2, hp2, l2, u2⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl⟩

/-- Binary encoding of `HRLQDecisionInstance` as a framed pair `(inst, bound)`. -/
@[expose] def encHRLQDecisionInstance : HRLQDecisionInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encRawHRLQInstance encNat (x.inst, x.bound),
   by
    intro a b hab
    have h := (encPair encRawHRLQInstance encNat).injective hab
    rcases a with ⟨i1, b1⟩
    rcases b with ⟨i2, b2⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl⟩

/-- Constructing a `RawHRLQInstance` from polynomial-time fields is polynomial-time. -/
theorem computableInPolyTime_rawHRLQInstance_mk {α : Type} {encA : α ↪ List Bool}
    {fR fH : α → ℕ} {fRP fHP : α → List (List ℕ)} {fL fU : α → List ℕ}
    (hR : ComputableInPolyTime fR encA encNat)
    (hH : ComputableInPolyTime fH encA encNat)
    (hRP : ComputableInPolyTime fRP encA (encList (encList encNat)))
    (hHP : ComputableInPolyTime fHP encA (encList (encList encNat)))
    (hL : ComputableInPolyTime fL encA (encList encNat))
    (hU : ComputableInPolyTime fU encA (encList encNat)) :
    ComputableInPolyTime
      (fun a ↦ (⟨fR a, fH a, fRP a, fHP a, fL a, fU a⟩ : RawHRLQInstance))
      encA encRawHRLQInstance := by
  have htuple : ComputableInPolyTime
      (fun a ↦ (fR a, fH a, fRP a, fHP a, fL a, fU a)) encA encRawHRLQFields :=
    hR.prod (hH.prod (hRP.prod (hHP.prod (hL.prod hU))))
  exact htuple.of_enc_eq fun _ ↦ rfl

/-- Constructing an `HRLQDecisionInstance` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_hrlqDecisionInstance_mk {α : Type} {encA : α ↪ List Bool}
    {fI : α → RawHRLQInstance} {fB : α → ℕ}
    (hI : ComputableInPolyTime fI encA encRawHRLQInstance)
    (hB : ComputableInPolyTime fB encA encNat) :
    ComputableInPolyTime (fun a ↦ (⟨fI a, fB a⟩ : HRLQDecisionInstance))
      encA encHRLQDecisionInstance :=
  (hI.prod hB).of_enc_eq fun _ ↦ rfl

/-- Decision version of **Min-EP HRLQ** (`main.tex:113`): valid HRLQ instances admitting a
feasible matching with at most `bound` envy-pairs. -/
@[expose] def MinEPHRLQ : Set HRLQDecisionInstance :=
  {x | ∃ hv : x.inst.IsValid, ∃ M,
    (x.inst.toHRLQInstance hv).IsFeasibleMatching M ∧
    (x.inst.toHRLQInstance hv).envyPairCount M ≤ x.bound}

/-- Decision version of **0-1 Min-EP HRLQ** (`main.tex:113`): valid HRLQ instances whose hospitals
all have quota `[0, 1]` or `[1, 1]`, admitting a feasible matching with at most `bound`
envy-pairs. -/
@[expose] def MinEP01HRLQ : Set HRLQDecisionInstance :=
  {x | ∃ hv : x.inst.IsValid,
    (x.inst.toHRLQInstance hv).IsZeroOneQuota ∧
    ∃ M, (x.inst.toHRLQInstance hv).IsFeasibleMatching M ∧
      (x.inst.toHRLQInstance hv).envyPairCount M ≤ x.bound}

/-- Decision version of **Min-ER HRLQ** (`main.tex:119`): valid HRLQ instances admitting a
feasible matching with at most `bound` envy-residents. -/
@[expose] def MinERHRLQ : Set HRLQDecisionInstance :=
  {x | ∃ hv : x.inst.IsValid, ∃ M,
    (x.inst.toHRLQInstance hv).IsFeasibleMatching M ∧
    (x.inst.toHRLQInstance hv).envyResidentCount M ≤ x.bound}

/-- Decision version of **0-1 Min-BP HRLQ** (`main.tex:239`): valid 0-1 HRLQ instances admitting a
feasible matching with at most `bound` blocking pairs. -/
@[expose] def MinBP01HRLQ : Set HRLQDecisionInstance :=
  {x | ∃ hv : x.inst.IsValid,
    (x.inst.toHRLQInstance hv).IsZeroOneQuota ∧
    ∃ M, (x.inst.toHRLQInstance hv).IsFeasibleMatching M ∧
      (x.inst.toHRLQInstance hv).blockingPairCount M ≤ x.bound}

end Papers.arxiv_2110_15559
