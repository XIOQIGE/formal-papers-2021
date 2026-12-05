module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ulrickson, "Autonomous Domination",
   arXiv:2109.06779 (v1), https://arxiv.org/abs/2109.06779. Original paper copyright (c) 2021
   Peter Ulrickson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Eternal

/-!
# Autonomous Domination: Definitions and Elementary Bounds

Core definitions, reachability characterization, elementary bounds, complete/edgeless benchmarks,
and unit eternal domination characterization for autonomous domination $\gamma_{\mathrm{aut}}(G)$
from Section 2, Section 3.1, and Section 7 of Peter Ulrickson, "Autonomous Domination"
(`arXiv:2109.06779v1`).

## Main declarations

- **Autonomous dominating families and sets**:
  `Papers.arxiv_2109_06779.IsAutonomousDominatingFamily`,
  `Papers.arxiv_2109_06779.isAutonomousDominatingFamily_def`,
  `Papers.arxiv_2109_06779.isAutonomousDominatingFamily_iff`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingFamily.nonempty`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingFamily.isSetEternalDominatingFamily`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingFamily.closed`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingFamily.mem_of_reflTransGen`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingFamily.isSecureDominatingSet`,
  `Papers.arxiv_2109_06779.isAutonomousDominatingFamily_of_foolproof`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingSet`,
  `Papers.arxiv_2109_06779.isAutonomousDominatingSet_def`,
  `Papers.arxiv_2109_06779.isAutonomousDominatingSet_iff`,
  `Papers.arxiv_2109_06779.isAutonomousDominatingSet_iff_forall_reflTransGen_isSecure`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingSet.isAutonomousDominatingFamily_reflTransGen`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingSet.of_reflTransGen`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingSet.isSetEternalDominatingSet`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingSet.isEternalDominatingSet`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingSet.isSecureDominatingSet`,
  `Papers.arxiv_2109_06779.IsAutonomousDominatingSet.isDominatingSet`,
  `Papers.arxiv_2109_06779.isAutonomousDominatingSet_of_foolproof`,
  `Papers.arxiv_2109_06779.isAutonomousDominatingSet_univ`,
  `Papers.arxiv_2109_06779.isAutonomousDominatingSet_empty_iff`,
  `Papers.arxiv_2109_06779.iso_isAutonomousDominatingFamily_image_iff`,
  `Papers.arxiv_2109_06779.iso_isAutonomousDominatingSet_image_iff`,
  `Papers.arxiv_2109_06779.exists_finset_card_eq_of_reflTransGen_adjacentDominatingSets`.
- **Autonomous domination number and bounds**:
  `Papers.arxiv_2109_06779.autonomousDominationNumber`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_def`,
  `Papers.arxiv_2109_06779.exists_isAutonomousDominatingSet_card_eq`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_le_of_isAutonomousDominatingSet`,
  `Papers.arxiv_2109_06779.lt_autonomousDominationNumber_iff`,
  `Papers.arxiv_2109_06779.le_autonomousDominationNumber_iff`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_le_card`,
  `Papers.arxiv_2109_06779.one_le_autonomousDominationNumber_of_nonempty`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_of_isEmpty`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_eq_zero_iff`,
  `Papers.arxiv_2109_06779.iso_autonomousDominationNumber_eq`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_le_foolproof`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_le_card_sub_minDegree`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_le_autonomousDominationNumber`,
  `Papers.arxiv_2109_06779.guardSecureDominationNumber_le_autonomousDominationNumber`,
  `Papers.arxiv_2109_06779.dominationNumber_le_autonomousDominationNumber`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_top`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_bot`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_eq_one_iff`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_eq_one_of_eternal_eq_one`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_eq_one_iff`.

## Source correspondence

Formalizes Section 2, Section 3.1, and Section 7 (unit eternal domination proposition) of
`autonomousDomination.tex` (`arXiv:2109.06779v1`):
- Section 2 definitions (``): `IsAutonomousDominatingFamily`,
  `isAutonomousDominatingFamily_of_foolproof`, `IsAutonomousDominatingSet`,
  `autonomousDominationNumber`.
- ``: `autonomousDominationNumber_le_foolproof`,
  `autonomousDominationNumber_le_card_sub_minDegree`, `autonomousDominationNumber_top`.
- ``: `eternalDominationNumber_le_autonomousDominationNumber`.
- Section 7 unit eternal domination (`autonomousDomination.tex:704-709`):
  `eternalDominationNumber_eq_one_iff`, `autonomousDominationNumber_eq_one_of_eternal_eq_one`.

## Formalization Notes

None for the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2109_06779

open SimpleGraph

/-! ### 1. Autonomous Dominating Families, Sets, and Orbit Characterization -/

section Definitions

variable {V W : Type*}

/-- A nonempty collection `ℱ` of vertex subsets of `G` is an **autonomous dominating family** if
every member dominates `G`, every unguarded vertex `v ∉ S` can be defended by an adjacent
dominating set `S' ∈ ℱ` containing `v`, and `ℱ` is closed under adjacency of dominating sets. -/
def IsAutonomousDominatingFamily (G : SimpleGraph V) (ℱ : Set (Set V)) : Prop :=
  ℱ.Nonempty ∧ (∀ S ∈ ℱ, G.IsDominatingSet S) ∧
    (∀ S ∈ ℱ, ∀ v, v ∉ S → ∃ S' ∈ ℱ, G.AdjacentDominatingSets S S' ∧ v ∈ S') ∧
    (∀ S ∈ ℱ, ∀ S', G.AdjacentDominatingSets S S' → S' ∈ ℱ)

/-- Definitional expansion of `IsAutonomousDominatingFamily`. -/
theorem isAutonomousDominatingFamily_def (G : SimpleGraph V) (ℱ : Set (Set V)) :
    IsAutonomousDominatingFamily G ℱ =
      (ℱ.Nonempty ∧ (∀ S ∈ ℱ, G.IsDominatingSet S) ∧
        (∀ S ∈ ℱ, ∀ v, v ∉ S → ∃ S' ∈ ℱ, G.AdjacentDominatingSets S S' ∧ v ∈ S') ∧
        (∀ S ∈ ℱ, ∀ S', G.AdjacentDominatingSets S S' → S' ∈ ℱ)) := by
  rfl

@[grind =]
theorem isAutonomousDominatingFamily_iff (G : SimpleGraph V) (ℱ : Set (Set V)) :
    IsAutonomousDominatingFamily G ℱ ↔
      ℱ.Nonempty ∧ (∀ S ∈ ℱ, G.IsDominatingSet S) ∧
        (∀ S ∈ ℱ, ∀ v, v ∉ S → ∃ S' ∈ ℱ, G.AdjacentDominatingSets S S' ∧ v ∈ S') ∧
        (∀ S ∈ ℱ, ∀ S', G.AdjacentDominatingSets S S' → S' ∈ ℱ) := by
  rfl

/-- Every autonomous dominating family is nonempty. -/
theorem IsAutonomousDominatingFamily.nonempty {G : SimpleGraph V} {ℱ : Set (Set V)}
    (hℱ : IsAutonomousDominatingFamily G ℱ) : ℱ.Nonempty := hℱ.1

/-- Every member of an autonomous dominating family dominates `G`. -/
theorem IsAutonomousDominatingFamily.isDominatingSet {G : SimpleGraph V} {ℱ : Set (Set V)}
    (hℱ : IsAutonomousDominatingFamily G ℱ) {S : Set V} (hS : S ∈ ℱ) : G.IsDominatingSet S :=
  hℱ.2.1 S hS

/-- Every autonomous dominating family of `G` is an eternal dominating family of `G`. -/
theorem IsAutonomousDominatingFamily.isSetEternalDominatingFamily {G : SimpleGraph V}
    {ℱ : Set (Set V)} (hℱ : IsAutonomousDominatingFamily G ℱ) :
    G.IsSetEternalDominatingFamily ℱ :=
  (G.isSetEternalDominatingFamily_iff ℱ).mpr ⟨hℱ.1, hℱ.2.1, hℱ.2.2.1⟩

/-- An autonomous dominating family is closed under single-step dominating-set adjacency. -/
theorem IsAutonomousDominatingFamily.closed {G : SimpleGraph V} {ℱ : Set (Set V)}
    (hℱ : IsAutonomousDominatingFamily G ℱ) {S S' : Set V} (hS : S ∈ ℱ)
    (hadj : G.AdjacentDominatingSets S S') : S' ∈ ℱ :=
  hℱ.2.2.2 S hS S' hadj

/-- An autonomous dominating family is closed under multi-step sequences of legal guard moves. -/
theorem IsAutonomousDominatingFamily.mem_of_reflTransGen {G : SimpleGraph V} {ℱ : Set (Set V)}
    (hℱ : IsAutonomousDominatingFamily G ℱ) {S T : Set V} (hS : S ∈ ℱ)
    (hST : Relation.ReflTransGen G.AdjacentDominatingSets S T) : T ∈ ℱ := by
  induction hST with
  | refl => exact hS
  | tail _ hadj ih => exact hℱ.closed ih hadj

/-- Every member of an autonomous dominating family of `G` is a secure dominating set of `G`. -/
theorem IsAutonomousDominatingFamily.isSecureDominatingSet {G : SimpleGraph V}
    {ℱ : Set (Set V)} (hℱ : IsAutonomousDominatingFamily G ℱ) {S : Set V} (hS : S ∈ ℱ) :
    G.IsGuardSecureDominatingSet S :=
  (G.isGuardSecureDominatingSet_iff S).mpr
    ⟨hℱ.2.1 S hS, fun v hv ↦ let ⟨S', _, hadj, hv'⟩ := hℱ.2.2.1 S hS v hv; ⟨S', hadj, hv'⟩⟩

/-- Every foolproof eternal dominating family is an autonomous dominating family. -/
theorem isAutonomousDominatingFamily_of_foolproof {G : SimpleGraph V}
    {ℱ : Set (Set V)} (hℱ : G.IsFoolproofEternalDominatingFamily ℱ) :
    IsAutonomousDominatingFamily G ℱ := by
  obtain ⟨hne, hdom, hstep⟩ :=
    (G.isSetEternalDominatingFamily_iff ℱ).mp hℱ.isSetEternalDominatingFamily
  obtain ⟨_, _, hfp⟩ := (G.isFoolproofEternalDominatingFamily_iff ℱ).mp hℱ
  refine ⟨hne, hdom, hstep, fun S hS S' hadj ↦ ?_⟩
  obtain ⟨w, hw, v, hv, hadjwv, rfl⟩ := (G.adjacentSets_iff S S').mp hadj.adjacentSets
  exact hfp S hS v hv w hw hadjwv.symm

/-- A vertex subset `S` is an **autonomous dominating set** of `G` if it belongs to some
autonomous dominating family of `G`. -/
def IsAutonomousDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ ℱ, IsAutonomousDominatingFamily G ℱ ∧ S ∈ ℱ

/-- Definitional expansion of `IsAutonomousDominatingSet`. -/
theorem isAutonomousDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    IsAutonomousDominatingSet G S = (∃ ℱ, IsAutonomousDominatingFamily G ℱ ∧ S ∈ ℱ) := by
  rfl

@[grind =]
theorem isAutonomousDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    IsAutonomousDominatingSet G S ↔ ∃ ℱ, IsAutonomousDominatingFamily G ℱ ∧ S ∈ ℱ := by
  rfl

/-- **Reachability characterization of autonomous domination**: `S` is an autonomous dominating set
of `G` iff `S` dominates `G` and every dominating configuration `T` reachable from `S` via a finite
sequence of legal guard moves is secure dominating. -/
theorem isAutonomousDominatingSet_iff_forall_reflTransGen_isSecure
    {G : SimpleGraph V} {S : Set V} :
    IsAutonomousDominatingSet G S ↔
      G.IsDominatingSet S ∧
        ∀ T, Relation.ReflTransGen G.AdjacentDominatingSets S T →
          G.IsGuardSecureDominatingSet T := by
  constructor
  · rintro ⟨ℱ, hℱ, hS⟩
    exact ⟨hℱ.2.1 S hS, fun T hST ↦ hℱ.isSecureDominatingSet (hℱ.mem_of_reflTransGen hS hST)⟩
  · rintro ⟨_, hsec⟩
    refine ⟨{T | Relation.ReflTransGen G.AdjacentDominatingSets S T},
      ⟨⟨S, Relation.ReflTransGen.refl⟩, fun T hST ↦ (hsec T hST).isDominatingSet,
        fun T hST v hv ↦ ?_, fun T hST T' hadj ↦ hST.tail hadj⟩,
      Relation.ReflTransGen.refl⟩
    obtain ⟨_, hstep⟩ := (G.isGuardSecureDominatingSet_iff T).mp (hsec T hST)
    obtain ⟨T', hadj, hvT'⟩ := hstep v hv
    exact ⟨T', hST.tail hadj, hadj, hvT'⟩

/-- The orbit of an autonomous dominating set `S` under `AdjacentDominatingSets` is itself an
autonomous dominating family. -/
theorem IsAutonomousDominatingSet.isAutonomousDominatingFamily_reflTransGen
    {G : SimpleGraph V} {S : Set V} (hS : IsAutonomousDominatingSet G S) :
    IsAutonomousDominatingFamily G {T | Relation.ReflTransGen G.AdjacentDominatingSets S T} := by
  obtain ⟨_, hsec⟩ := isAutonomousDominatingSet_iff_forall_reflTransGen_isSecure.mp hS
  refine ⟨⟨S, Relation.ReflTransGen.refl⟩, fun T hST ↦ (hsec T hST).isDominatingSet,
    fun T hST v hv ↦ ?_, fun T hST T' hadj ↦ hST.tail hadj⟩
  obtain ⟨_, hstep⟩ := (G.isGuardSecureDominatingSet_iff T).mp (hsec T hST)
  obtain ⟨T', hadj, hvT'⟩ := hstep v hv
  exact ⟨T', hST.tail hadj, hadj, hvT'⟩

/-- Autonomous domination is preserved along sequences of legal guard moves. -/
theorem IsAutonomousDominatingSet.of_reflTransGen {G : SimpleGraph V} {S T : Set V}
    (hS : IsAutonomousDominatingSet G S)
    (hST : Relation.ReflTransGen G.AdjacentDominatingSets S T) :
    IsAutonomousDominatingSet G T :=
  ⟨{U | Relation.ReflTransGen G.AdjacentDominatingSets S U},
    hS.isAutonomousDominatingFamily_reflTransGen, hST⟩

/-- Every autonomous dominating set of `G` is an eternal dominating set of `G`. -/
theorem IsAutonomousDominatingSet.isSetEternalDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsAutonomousDominatingSet G S) : G.IsSetEternalDominatingSet S :=
  let ⟨ℱ, hℱ, hm⟩ := hS
  (G.isSetEternalDominatingSet_iff S).mpr ⟨ℱ, hℱ.isSetEternalDominatingFamily, hm⟩

/-- Every finite autonomous dominating set of `G` is a canonical eternal dominating finset. -/
theorem IsAutonomousDominatingSet.isEternalDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : IsAutonomousDominatingSet G (S : Set V)) :
    G.IsEternalDominatingSet S :=
  (G.isSetEternalDominatingSet_coe_iff_isEternalDominatingSet S).mp
    hS.isSetEternalDominatingSet

/-- Every autonomous dominating set of `G` is a secure dominating set of `G`. -/
theorem IsAutonomousDominatingSet.isSecureDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsAutonomousDominatingSet G S) : G.IsGuardSecureDominatingSet S :=
  hS.isSetEternalDominatingSet.isGuardSecureDominatingSet

/-- Every autonomous dominating set of `G` dominates `G`. -/
theorem IsAutonomousDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsAutonomousDominatingSet G S) : G.IsDominatingSet S :=
  hS.isSecureDominatingSet.isDominatingSet

/-- Every foolproof eternal dominating set of `G` is an autonomous dominating set of `G`. -/
theorem isAutonomousDominatingSet_of_foolproof {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFoolproofEternalDominatingSet S) : IsAutonomousDominatingSet G S := by
  obtain ⟨ℱ, hℱ, hm⟩ := (G.isFoolproofEternalDominatingSet_iff S).mp hS
  exact ⟨ℱ, isAutonomousDominatingFamily_of_foolproof hℱ, hm⟩

@[simp]
theorem isAutonomousDominatingSet_univ (G : SimpleGraph V) :
    IsAutonomousDominatingSet G Set.univ :=
  isAutonomousDominatingSet_of_foolproof G.isFoolproofEternalDominatingSet_univ

@[simp]
theorem isAutonomousDominatingSet_empty_iff (G : SimpleGraph V) :
    IsAutonomousDominatingSet G ∅ ↔ IsEmpty V := by
  refine ⟨fun h ↦ G.isDominatingSet_empty_iff.mp h.isDominatingSet, fun _ ↦ ?_⟩
  have heq : (∅ : Set V) = Set.univ := Set.eq_univ_of_forall isEmptyElim
  exact heq ▸ isAutonomousDominatingSet_univ G

private lemma image_symm_image_setFamily {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (ℱ : Set (Set V)) : (Set.image e.symm) '' ((Set.image e) '' ℱ) = ℱ := by
  ext S; simp only [Set.mem_image, exists_exists_and_eq_and]
  refine ⟨fun ⟨T, hT, hTS⟩ ↦ ?_, fun hS ↦ ⟨S, hS, by ext x; simp⟩⟩
  have heT : e.symm '' (e '' T) = T := by ext x; simp
  rwa [← hTS, heT]

private lemma isAutonomousDominatingFamily_image_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {ℱ : Set (Set V)} (hℱ : IsAutonomousDominatingFamily G ℱ) :
    IsAutonomousDominatingFamily H ((Set.image e) '' ℱ) := by
  have het : H.IsSetEternalDominatingFamily ((Set.image e) '' ℱ) :=
    (e.isSetEternalDominatingFamily_image_iff ℱ).mpr hℱ.isSetEternalDominatingFamily
  obtain ⟨hne, hdom, hstep⟩ := (H.isSetEternalDominatingFamily_iff _).mp het
  refine ⟨hne, hdom, hstep, ?_⟩
  rintro _ ⟨S, hS, rfl⟩ T' hadj
  have heS : e.symm '' (e '' S) = S := by ext x; simp
  have hadj' : G.AdjacentDominatingSets S (e.symm '' T') := by
    simpa [heS] using (e.symm.adjacentDominatingSets_image_iff (e '' S) T').mpr hadj
  refine ⟨e.symm '' T', hℱ.closed hS hadj', ?_⟩
  ext y; simp

/-- Graph isomorphisms preserve and reflect autonomous dominating families. -/
theorem iso_isAutonomousDominatingFamily_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ℱ : Set (Set V)) :
    IsAutonomousDominatingFamily H ((Set.image e) '' ℱ) ↔ IsAutonomousDominatingFamily G ℱ :=
  ⟨fun h ↦ by simpa [image_symm_image_setFamily e ℱ] using
    isAutonomousDominatingFamily_image_imp e.symm h, isAutonomousDominatingFamily_image_imp e⟩

/-- Graph isomorphisms preserve and reflect autonomous dominating sets. -/
theorem iso_isAutonomousDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    IsAutonomousDominatingSet H (e '' S) ↔ IsAutonomousDominatingSet G S := by
  refine ⟨fun ⟨𝒢, h𝒢, hmem⟩ ↦ ?_, fun ⟨ℱ, hℱ, hS⟩ ↦
    ⟨(Set.image e) '' ℱ, (iso_isAutonomousDominatingFamily_image_iff e ℱ).mpr hℱ, ⟨S, hS, rfl⟩⟩⟩
  have heS : e.symm '' (e '' S) = S := by ext x; simp
  exact heS ▸ ⟨(Set.image e.symm) '' 𝒢,
    (iso_isAutonomousDominatingFamily_image_iff e.symm 𝒢).mpr h𝒢, ⟨e '' S, hmem, rfl⟩⟩

/-- Any set `T` reachable from a finset `S` via a finite sequence of legal guard moves is itself
represented by a finset of the same cardinality as `S`. -/
theorem exists_finset_card_eq_of_reflTransGen_adjacentDominatingSets {G : SimpleGraph V}
    {S : Finset V} {T : Set V}
    (h : Relation.ReflTransGen G.AdjacentDominatingSets (S : Set V) T) :
    ∃ A : Finset V, (A : Set V) = T ∧ A.card = S.card := by
  classical
  induction h with
  | refl => exact ⟨S, rfl, rfl⟩
  | tail _ hadj ih =>
    obtain ⟨A, rfl, hcard⟩ := ih
    obtain ⟨u, hu, v, hv, hadjuv, rfl⟩ := (G.adjacentSets_iff (A : Set V) _).mp hadj.adjacentSets
    let A' : Finset V := insert v (A.erase u)
    have hcoe : (A' : Set V) = insert v ((A : Set V) \ {u}) := by
      simp [A', Finset.coe_insert, Finset.coe_erase]
    have hadjA : G.AdjacentSets (A : Set V) (A' : Set V) := by
      rw [hcoe]; exact (G.adjacentSets_iff _ _).mpr ⟨u, hu, v, hv, hadjuv, rfl⟩
    exact ⟨A', hcoe, hadjA.card_eq.symm.trans hcard⟩

/-- The **autonomous domination number** $\gamma_{\mathrm{aut}}(G)$ of a finite graph `G`: the
minimum cardinality of an autonomous dominating set in `G`. -/
noncomputable def autonomousDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, IsAutonomousDominatingSet G (S : Set V) ∧ S.card = k}

/-- Definitional expansion of `autonomousDominationNumber`. -/
theorem autonomousDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    autonomousDominationNumber G =
      sInf {k | ∃ S : Finset V, IsAutonomousDominatingSet G (S : Set V) ∧ S.card = k} := by
  rw [autonomousDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits an autonomous dominating finset achieving
`autonomousDominationNumber G`. -/
theorem exists_isAutonomousDominatingSet_card_eq [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V,
      IsAutonomousDominatingSet G (S : Set V) ∧ S.card = autonomousDominationNumber G := by
  rw [autonomousDominationNumber_def]
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, IsAutonomousDominatingSet G (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

/-- The autonomous domination number of `G` is at most the cardinality of any autonomous dominating
finset of `G`. -/
theorem autonomousDominationNumber_le_of_isAutonomousDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : IsAutonomousDominatingSet G (S : Set V)) :
    autonomousDominationNumber G ≤ S.card := by
  rw [autonomousDominationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- `k < autonomousDominationNumber G` iff no finset of cardinality at most `k` is an autonomous
dominating set of `G`. -/
theorem lt_autonomousDominationNumber_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k < autonomousDominationNumber G ↔
      ∀ S : Finset V, S.card ≤ k → ¬ IsAutonomousDominatingSet G (S : Set V) := by
  refine ⟨fun hlt S hSc hS ↦ ?_, fun hno ↦ ?_⟩
  · exact not_le_of_gt hlt
      ((autonomousDominationNumber_le_of_isAutonomousDominatingSet hS).trans hSc)
  · obtain ⟨S, hS, hcard⟩ := exists_isAutonomousDominatingSet_card_eq G
    exact lt_of_not_ge fun hle ↦ hno S (hcard.trans_le hle) hS

/-- `k ≤ autonomousDominationNumber G` iff no finset of cardinality strictly less than `k` is an
autonomous dominating set of `G`. -/
theorem le_autonomousDominationNumber_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ autonomousDominationNumber G ↔
      ∀ S : Finset V, S.card < k → ¬ IsAutonomousDominatingSet G (S : Set V) := by
  refine ⟨fun hle S hSc hS ↦ ?_, fun hno ↦ ?_⟩
  · exact not_le_of_gt hSc
      (hle.trans (autonomousDominationNumber_le_of_isAutonomousDominatingSet hS))
  · obtain ⟨S, hS, hcard⟩ := exists_isAutonomousDominatingSet_card_eq G
    exact le_of_not_gt fun hlt ↦ hno S (hcard.trans_lt hlt) hS

/-- The autonomous domination number never exceeds the order of the graph. -/
theorem autonomousDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    autonomousDominationNumber G ≤ Fintype.card V :=
  (autonomousDominationNumber_le_of_isAutonomousDominatingSet
    (S := Finset.univ) (by simp)).trans_eq Finset.card_univ

/-- Every nonempty finite graph has autonomous domination number at least `1`. -/
theorem one_le_autonomousDominationNumber_of_nonempty [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ autonomousDominationNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_isAutonomousDominatingSet_card_eq G
  rw [← hcard]
  exact Nat.pos_of_ne_zero fun hc ↦ by simp [Finset.card_eq_zero.mp hc] at hS

@[simp]
theorem autonomousDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    autonomousDominationNumber G = 0 :=
  Nat.eq_zero_of_le_zero ((autonomousDominationNumber_le_card G).trans_eq Fintype.card_eq_zero)

@[grind =]
theorem autonomousDominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    autonomousDominationNumber G = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := one_le_autonomousDominationNumber_of_nonempty G; omega,
    fun _ ↦ autonomousDominationNumber_of_isEmpty G⟩

/-- Graph isomorphism preserves the autonomous domination number. -/
theorem iso_autonomousDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    autonomousDominationNumber G = autonomousDominationNumber H := by
  rw [autonomousDominationNumber_def, autonomousDominationNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (iso_isAutonomousDominatingSet_image_iff e (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (iso_isAutonomousDominatingSet_image_iff e.symm (T : Set W)).mpr hT

end Definitions

/-! ### 2. Elementary Bounds, Complete Graphs, and Unit Eternal Domination -/

section ElementaryBounds

variable {V : Type*}

/-- The autonomous domination number never exceeds the foolproof eternal domination number:
$\gamma_{\mathrm{aut}}(G) \le \gamma_{\mathrm{fp}}(G)$. -/
theorem autonomousDominationNumber_le_foolproof [Fintype V] (G : SimpleGraph V) :
    autonomousDominationNumber G ≤ G.foolproofEternalDominationNumber := by
  obtain ⟨S, hS, hcard⟩ :=
    G.exists_isFoolproofEternalDominatingSet_card_eq_foolproofEternalDominationNumber
  exact (autonomousDominationNumber_le_of_isAutonomousDominatingSet
    (isAutonomousDominatingSet_of_foolproof hS)).trans_eq hcard

/-- For every finite graph `G`, $\gamma_{\mathrm{aut}}(G) \le |V| - \delta(G)$. -/
theorem autonomousDominationNumber_le_card_sub_minDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    autonomousDominationNumber G ≤ Fintype.card V - G.minDegree :=
  (autonomousDominationNumber_le_foolproof G).trans
    G.foolproofEternalDominationNumber_le_card_sub_minDegree

/-- The eternal domination number never exceeds the autonomous domination number:
$\gamma_\infty(G) \le \gamma_{\mathrm{aut}}(G)$. -/
theorem eternalDominationNumber_le_autonomousDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.eternalDominationNumber ≤ autonomousDominationNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_isAutonomousDominatingSet_card_eq G
  exact (G.eternalDominationNumber_le_of_isSetEternalDominatingSet
    hS.isSetEternalDominatingSet).trans_eq hcard

/-- The secure domination number never exceeds the autonomous domination number:
$\gamma_s(G) \le \gamma_{\mathrm{aut}}(G)$. -/
theorem secureDominationNumber_le_autonomousDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.guardSecureDominationNumber ≤ autonomousDominationNumber G :=
  G.guardSecureDominationNumber_le_eternalDominationNumber.trans
    (eternalDominationNumber_le_autonomousDominationNumber G)

/-- The domination number never exceeds the autonomous domination number:
$\gamma(G) \le \gamma_{\mathrm{aut}}(G)$. -/
theorem dominationNumber_le_autonomousDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ autonomousDominationNumber G :=
  G.dominationNumber_le_eternalDominationNumber.trans
    (eternalDominationNumber_le_autonomousDominationNumber G)

/-- Every nonempty complete graph $K_V$ has autonomous domination number `1`, attaining the
`|V| - δ(G)` upper bound. -/
theorem autonomousDominationNumber_top [Fintype V] [Nonempty V] :
    autonomousDominationNumber (⊤ : SimpleGraph V) = 1 :=
  le_antisymm
    ((autonomousDominationNumber_le_foolproof (⊤ : SimpleGraph V)).trans_eq
      foolproofEternalDominationNumber_top)
    (one_le_autonomousDominationNumber_of_nonempty (⊤ : SimpleGraph V))

/-- The edgeless graph $\overline{K_V}$ on a finite vertex type `V` has autonomous domination
number `|V|`. -/
theorem autonomousDominationNumber_bot [Fintype V] :
    autonomousDominationNumber (⊥ : SimpleGraph V) = Fintype.card V :=
  le_antisymm (autonomousDominationNumber_le_card (⊥ : SimpleGraph V))
    (eternalDominationNumber_bot.symm.trans_le
      (eternalDominationNumber_le_autonomousDominationNumber (⊥ : SimpleGraph V)))

/-- A finite graph `G` has eternal domination number `1` iff `V` is nonempty and `G` is complete. -/
theorem eternalDominationNumber_eq_one_iff [Fintype V] {G : SimpleGraph V} :
    G.eternalDominationNumber = 1 ↔ Nonempty V ∧ G = ⊤ := by
  refine ⟨fun h1 ↦ ?_, fun ⟨hne, htop⟩ ↦ htop ▸ @eternalDominationNumber_top V _ hne⟩
  have hne : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by simp at h1
  refine ⟨hne, ?_⟩
  ext u v
  refine ⟨fun hadj ↦ (top_adj u v).mpr (G.ne_of_adj hadj), fun htop ↦ ?_⟩
  classical
  have huv : u ≠ v := (top_adj u v).mp htop
  by_contra hnadj
  have hI : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hnadj
    · exact fun h ↦ hnadj h.symm
    · exact absurd rfl hxy
  have hle := hI.card_le_eternalDominationNumber
  rw [Finset.card_pair huv, h1] at hle
  omega

/-- If a finite graph `G` has eternal domination number `1`, then its autonomous domination number
is also `1`. -/
theorem autonomousDominationNumber_eq_one_of_eternal_eq_one [Fintype V]
    {G : SimpleGraph V} (h : G.eternalDominationNumber = 1) :
    autonomousDominationNumber G = 1 := by
  obtain ⟨hne, rfl⟩ := eternalDominationNumber_eq_one_iff.mp h
  exact @autonomousDominationNumber_top V _ hne

/-- A finite graph `G` has autonomous domination number `1` iff `V` is nonempty and `G` is
complete. -/
theorem autonomousDominationNumber_eq_one_iff [Fintype V] {G : SimpleGraph V} :
    autonomousDominationNumber G = 1 ↔ Nonempty V ∧ G = ⊤ := by
  refine ⟨fun h1 ↦ eternalDominationNumber_eq_one_iff.mp (le_antisymm ?_ ?_),
    fun ⟨hne, htop⟩ ↦ htop ▸ @autonomousDominationNumber_top V _ hne⟩
  · exact (eternalDominationNumber_le_autonomousDominationNumber G).trans_eq h1
  · have hne : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by simp at h1
    exact @one_le_eternalDominationNumber_of_nonempty V _ hne G

end ElementaryBounds

end Papers.arxiv_2109_06779
