module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe,
   "Constructing Families of Cospectral Regular Graphs", arXiv:2110.04985 (v1),
   https://arxiv.org/abs/2110.04985, DOI: https://doi.org/10.1017/s096354832000019x.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2110_04985.ConstructedCubic
public import Papers.arxiv_2110_04985.Examples

import Mathlib.Topology.Order.Basic

/-!
# Finite Isomorphism Classes (`C_N`, `NUS3C_N`, `C^*_N`) and Asymptotic Conjecture

Formalizes the isomorphism-class enumeration domains and Conjecture 1 (``) of Section 4
of Haythorpe & Newcombe (`arXiv:2110.04985v1`, L189–256), under standard Lean axioms:

* Finite isomorphism-class quotients `GraphIsoClass N` on `SimpleGraph (Fin N)` and `Finset`s
  `cubicClasses N`, `selfRepEdgeCubicClasses N`, `selfRepVertexCubicClasses N`, `nus3Classes N`
  (`C_N`), `nus3CClasses N`, and `constructedNus3Classes N` (`C^*_N`).
* Inclusion and cardinality chains `constructedNus3Classes N ⊆ nus3CClasses N ⊆ nus3Classes N ⊆
  cubicClasses N`, odd-order vanishing (`cubicClasses_eq_empty_of_odd`), and concrete non-vacuity
  witnesses at `N = 16` (`4 ≤ (nus3Classes 16).card`, `exG1_hasReplaceableVertexWithNUS3`) and
  `N = 30` (`4 ≤ (constructedNus3Classes 30).card`) from Figures 5–6 (`Examples.lean`).
* The open asymptotic conjecture `Nus3AsymptoticConjecture` (``, L254–256) over even
  orders `N = 2 * m`, together with conditional squeeze corollaries for `|NUS3C_{2m}| / |C_{2m}|`
  and `|C^*_{2m}| / |NUS3C_{2m}|`, and `not_tendsto_unrestricted_ratio_one`.

## Main declarations

* Isomorphism classes on `Fin N`: `graphIsoSetoid`, `GraphIsoClass`, `toGraphIsoClass`,
  `cubicClasses`, `selfRepEdgeCubicClasses`, `selfRepVertexCubicClasses`, `nus3Classes`,
  `nus3CClasses`, `constructedNus3Classes`, `constructedNus3Classes_subset_nus3CClasses`,
  `nus3CClasses_subset_nus3Classes`, `exG1_hasReplaceableVertexWithNUS3`,
  `four_le_card_nus3Classes_sixteen`, `four_le_card_constructedNus3Classes_thirty`.
* Open conjecture (``): `Nus3AsymptoticConjecture`, `nus3AsymptoticConjecture_def`,
  `nus3AsymptoticConjecture_iff`, `Nus3AsymptoticConjecture.eventually_nus3Classes_nonempty`,
  `Nus3AsymptoticConjecture.tendsto_nus3C_div_nus3_one`,
  `Nus3AsymptoticConjecture.tendsto_constructed_div_nus3C_one`,
  `not_tendsto_unrestricted_ratio_one`.

## Source correspondence

Corresponds to `CospecpaperCambridge_revised3.tex` (`v1`),
Section 4 (L189–256):
* ``, ``, ``: `cubicClasses`, `selfRepEdgeCubicClasses`,
  `selfRepVertexCubicClasses`, `nus3Classes`, `nus3CClasses`, `constructedNus3Classes`,
  `constructedNus3Classes_subset_nus3CClasses`, `nus3CClasses_subset_nus3Classes`.
* L254–256 (``): `Nus3AsymptoticConjecture` (indexed over even orders `N = 2 * m`,
  reflecting `cubicClasses_eq_empty_of_odd` and Tables 1–3).

## Formalization Notes

None in Section 4 (indexing `` over even orders `N = 2 * m` reflects the standard
parity convention for cubic graphs used throughout Tables 1–3).
-/

public section

namespace Papers.arxiv_2110_04985

open SimpleGraph

/-! ### 1. Finite Isomorphism Classes on `Fin N` and Concrete Witnesses -/

section IsoClasses

/-- Graph isomorphism setoid on `SimpleGraph (Fin N)`. -/
def graphIsoSetoid (N : ℕ) : Setoid (SimpleGraph (Fin N)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Definitional expansion of `graphIsoSetoid`. -/
theorem graphIsoSetoid_rel_iff {N : ℕ} {G H : SimpleGraph (Fin N)} :
    (graphIsoSetoid N).r G H ↔ Nonempty (G ≃g H) := Iff.rfl

/-- Isomorphism classes of simple graphs of order `N`. Wrapped in a one-field structure so Lean
does not unfold `Quotient (graphIsoSetoid N)` or trigger `Fintype (SimpleGraph (Fin N))` /
`DecidableRel` instance synthesis during `Finset` membership elaboration. -/
@[ext]
structure GraphIsoClass (N : ℕ) : Type where
  /-- Underlying quotient element modulo graph isomorphism. -/
  quot : Quotient (graphIsoSetoid N)

/-- Canonical quotient map `SimpleGraph (Fin N) → GraphIsoClass N`. -/
def toGraphIsoClass {N : ℕ} (G : SimpleGraph (Fin N)) : GraphIsoClass N :=
  ⟨Quotient.mk (graphIsoSetoid N) G⟩

/-- Definitional expansion of `toGraphIsoClass`. -/
theorem toGraphIsoClass_def {N : ℕ} (G : SimpleGraph (Fin N)) :
    toGraphIsoClass G = ⟨Quotient.mk (graphIsoSetoid N) G⟩ := by
  delta toGraphIsoClass; rfl

/-- Surjectivity of `toGraphIsoClass`. -/
theorem toGraphIsoClass_surjective (N : ℕ) :
    Function.Surjective (toGraphIsoClass (N := N)) := by
  rintro ⟨q⟩
  obtain ⟨G, rfl⟩ := Quotient.mk_surjective q
  exact ⟨G, rfl⟩

/-- Two graphs on `Fin N` define the same `GraphIsoClass N` if and only if they are isomorphic. -/
@[simp, grind =]
theorem toGraphIsoClass_eq_iff {N : ℕ} {G H : SimpleGraph (Fin N)} :
    toGraphIsoClass G = toGraphIsoClass H ↔ Nonempty (G ≃g H) := by
  delta toGraphIsoClass
  rw [GraphIsoClass.mk.injEq]
  exact Quotient.eq (r := graphIsoSetoid N)

/-- Finite-type instance on `GraphIsoClass N` induced via `Finite` from `SimpleGraph (Fin N)`. -/
noncomputable instance instFintypeGraphIsoClass (N : ℕ) : Fintype (GraphIsoClass N) :=
  have : Finite (GraphIsoClass N) := Finite.of_surjective _ (toGraphIsoClass_surjective N)
  Fintype.ofFinite (GraphIsoClass N)

private noncomputable def liftClassFinset (N : ℕ)
    (P : ∀ G : SimpleGraph (Fin N), DecidableRel G.Adj → Prop)
    (hinv : ∀ (G H : SimpleGraph (Fin N)) (dG : DecidableRel G.Adj) (dH : DecidableRel H.Adj),
      G ≃g H → (P G dG ↔ P H dH)) : Finset (GraphIsoClass N) :=
  let S : Set (GraphIsoClass N) := {c : GraphIsoClass N |
    @Quotient.lift _ _ (graphIsoSetoid N)
      (fun G : SimpleGraph (Fin N) ↦ P G (Classical.decRel G.Adj))
      (fun G H hGH ↦ propext (let ⟨e⟩ := hGH; hinv G H _ _ e)) c.quot}
  @Set.toFinset (GraphIsoClass N) S (Fintype.ofFinite S)

private lemma mem_liftClassFinset_iff {N : ℕ}
    {P : ∀ G : SimpleGraph (Fin N), DecidableRel G.Adj → Prop}
    {hinv : ∀ (G H : SimpleGraph (Fin N)) (dG : DecidableRel G.Adj) (dH : DecidableRel H.Adj),
      G ≃g H → (P G dG ↔ P H dH)}
    (G : SimpleGraph (Fin N)) [dG : DecidableRel G.Adj] :
    toGraphIsoClass G ∈ liftClassFinset N P hinv ↔ P G dG := by
  unfold liftClassFinset
  rw [@Set.mem_toFinset (GraphIsoClass N) _ (Fintype.ofFinite _)]
  have hq : (@Quotient.lift _ _ (graphIsoSetoid N)
      (fun H : SimpleGraph (Fin N) ↦ P H (Classical.decRel H.Adj))
      (fun G₁ G₂ h₁₂ ↦ propext (let ⟨e⟩ := h₁₂; hinv G₁ G₂ _ _ e))
      (toGraphIsoClass G).quot) = P G (Classical.decRel G.Adj) := by
    delta toGraphIsoClass; rfl
  change (@Quotient.lift _ _ (graphIsoSetoid N)
      (fun H : SimpleGraph (Fin N) ↦ P H (Classical.decRel H.Adj))
      (fun G₁ G₂ h₁₂ ↦ propext (let ⟨e⟩ := h₁₂; hinv G₁ G₂ _ _ e))
      (toGraphIsoClass G).quot) ↔ P G dG
  rw [hq]
  exact hinv G G _ dG Iso.refl

/-- Finite set of isomorphism classes of connected cubic graphs of order `N` (``). -/
noncomputable def cubicClasses (N : ℕ) : Finset (GraphIsoClass N) :=
  liftClassFinset N (fun G _ ↦ IsConnectedCubic G)
    fun _ _ _ _ e ↦ iso_isConnectedCubic_iff e

@[simp, grind =]
theorem toGraphIsoClass_mem_cubicClasses_iff {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    toGraphIsoClass G ∈ cubicClasses N ↔ IsConnectedCubic G :=
  mem_liftClassFinset_iff G

/-- Finite set of connected cubic isomorphism classes of order `N` containing self-replaceable
edges in distinct orbits (``, L191). -/
noncomputable def selfRepEdgeCubicClasses (N : ℕ) : Finset (GraphIsoClass N) :=
  liftClassFinset N (fun G _ ↦ IsConnectedCubic G ∧ HasNonOrbitSelfReplaceableEdge G)
    fun _ _ _ _ e ↦ and_congr (iso_isConnectedCubic_iff e)
      (iso_hasNonOrbitSelfReplaceableEdge_iff e)

@[simp, grind =]
theorem toGraphIsoClass_mem_selfRepEdgeCubicClasses_iff {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    toGraphIsoClass G ∈ selfRepEdgeCubicClasses N ↔
      IsConnectedCubic G ∧ HasNonOrbitSelfReplaceableEdge G :=
  mem_liftClassFinset_iff G

/-- Finite set of connected cubic isomorphism classes of order `N` containing self-replaceable
vertices in distinct orbits (``, L191). -/
noncomputable def selfRepVertexCubicClasses (N : ℕ) : Finset (GraphIsoClass N) :=
  liftClassFinset N (fun G _ ↦ IsConnectedCubic G ∧ HasNonOrbitSelfReplaceableVertex G)
    fun _ _ _ _ e ↦ and_congr (iso_isConnectedCubic_iff e)
      (iso_hasNonOrbitSelfReplaceableVertex_iff e)

@[simp, grind =]
theorem toGraphIsoClass_mem_selfRepVertexCubicClasses_iff {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    toGraphIsoClass G ∈ selfRepVertexCubicClasses N ↔
      IsConnectedCubic G ∧ HasNonOrbitSelfReplaceableVertex G :=
  mem_liftClassFinset_iff G

/-- Finite set `C_N` of isomorphism classes of `NUS3` cubic graphs of order `N` (``,
``, L252). -/
noncomputable def nus3Classes (N : ℕ) : Finset (GraphIsoClass N) :=
  liftClassFinset N (fun G _ ↦ IsNUS3 G) fun _ _ _ _ e ↦ iso_isNUS3_iff e

@[simp, grind =]
theorem toGraphIsoClass_mem_nus3Classes_iff {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    toGraphIsoClass G ∈ nus3Classes N ↔ IsNUS3 G :=
  mem_liftClassFinset_iff G

/-- Finite set of isomorphism classes of `NUS3C` cubic graphs (`λ_c ≤ 3`) of order `N`
(``, L231). -/
noncomputable def nus3CClasses (N : ℕ) : Finset (GraphIsoClass N) :=
  liftClassFinset N (fun G _ ↦ IsNUS3C G) fun _ _ _ _ e ↦ iso_isNUS3C_iff e

@[simp, grind =]
theorem toGraphIsoClass_mem_nus3CClasses_iff {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    toGraphIsoClass G ∈ nus3CClasses N ↔ IsNUS3C G :=
  mem_liftClassFinset_iff G

/-- Finite set `C^*_N` of isomorphism classes of constructed `NUS3` cubic graphs of order `N`
(``, L252). -/
noncomputable def constructedNus3Classes (N : ℕ) : Finset (GraphIsoClass N) :=
  liftClassFinset N (fun G _ ↦ IsConstructedNUS3 G) fun _ _ _ _ e ↦ iso_isConstructedNUS3_iff e

@[simp, grind =]
theorem toGraphIsoClass_mem_constructedNus3Classes_iff {N : ℕ} (G : SimpleGraph (Fin N)) :
    toGraphIsoClass G ∈ constructedNus3Classes N ↔ IsConstructedNUS3 G := by
  let _ := Classical.decRel G.Adj
  exact mem_liftClassFinset_iff G

/-- Inclusion `C^*_N ⊆ NUS3C_N` (``, L231): every constructed `NUS3` class has cyclic
edge connectivity at most `3`. -/
theorem constructedNus3Classes_subset_nus3CClasses (N : ℕ) :
    constructedNus3Classes N ⊆ nus3CClasses N := by
  intro c hc
  obtain ⟨G, rfl⟩ := toGraphIsoClass_surjective N c
  let _ := Classical.decRel G.Adj
  exact (toGraphIsoClass_mem_nus3CClasses_iff G).mpr
    (((toGraphIsoClass_mem_constructedNus3Classes_iff G).mp hc).isNUS3C)

/-- Inclusion `NUS3C_N ⊆ C_N` (``, L231). -/
theorem nus3CClasses_subset_nus3Classes (N : ℕ) :
    nus3CClasses N ⊆ nus3Classes N := by
  intro c hc
  obtain ⟨G, rfl⟩ := toGraphIsoClass_surjective N c
  let _ := Classical.decRel G.Adj
  exact (toGraphIsoClass_mem_nus3Classes_iff G).mpr
    (((toGraphIsoClass_mem_nus3CClasses_iff G).mp hc).isNUS3)

/-- Inclusion `C^*_N ⊆ C_N` (``, L252). -/
theorem constructedNus3Classes_subset_nus3Classes (N : ℕ) :
    constructedNus3Classes N ⊆ nus3Classes N :=
  (constructedNus3Classes_subset_nus3CClasses N).trans (nus3CClasses_subset_nus3Classes N)

/-- Inclusion `C_N ⊆ cubicClasses N`. -/
theorem nus3Classes_subset_cubicClasses (N : ℕ) :
    nus3Classes N ⊆ cubicClasses N := by
  intro c hc
  obtain ⟨G, rfl⟩ := toGraphIsoClass_surjective N c
  let _ := Classical.decRel G.Adj
  exact (toGraphIsoClass_mem_cubicClasses_iff G).mpr
    (((toGraphIsoClass_mem_nus3Classes_iff G).mp hc).isConnectedCubic)

/-- Cardinality chain `(constructedNus3Classes N).card ≤ (nus3CClasses N).card`. -/
theorem card_constructedNus3Classes_le_card_nus3CClasses (N : ℕ) :
    (constructedNus3Classes N).card ≤ (nus3CClasses N).card :=
  Finset.card_le_card (constructedNus3Classes_subset_nus3CClasses N)

/-- Cardinality chain `(nus3CClasses N).card ≤ (nus3Classes N).card`. -/
theorem card_nus3CClasses_le_card_nus3Classes (N : ℕ) :
    (nus3CClasses N).card ≤ (nus3Classes N).card :=
  Finset.card_le_card (nus3CClasses_subset_nus3Classes N)

/-- Cardinality chain `|C^*_N| ≤ |C_N|`. -/
theorem card_constructedNus3Classes_le_card_nus3Classes (N : ℕ) :
    (constructedNus3Classes N).card ≤ (nus3Classes N).card :=
  Finset.card_le_card (constructedNus3Classes_subset_nus3Classes N)

/-- For every odd `N`, no cubic graph of order `N` exists (`cubicClasses N = ∅`). -/
theorem cubicClasses_eq_empty_of_odd {N : ℕ} (hodd : Odd N) : cubicClasses N = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
  obtain ⟨G, rfl⟩ := toGraphIsoClass_surjective N c
  let _ := Classical.decRel G.Adj
  have hcG := (toGraphIsoClass_mem_cubicClasses_iff G).mp hc
  have heven : Even N := by
    simpa using even_card_of_isRegularOfDegree_three hcG.isRegularOfDegree
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- For every odd `N`, `nus3Classes N = ∅`. -/
theorem nus3Classes_eq_empty_of_odd {N : ℕ} (hodd : Odd N) : nus3Classes N = ∅ :=
  Finset.subset_empty.mp ((nus3Classes_subset_cubicClasses N).trans_eq
    (cubicClasses_eq_empty_of_odd hodd))

/-- For every odd `N`, `constructedNus3Classes N = ∅`. -/
theorem constructedNus3Classes_eq_empty_of_odd {N : ℕ} (hodd : Odd N) :
    constructedNus3Classes N = ∅ :=
  Finset.subset_empty.mp ((constructedNus3Classes_subset_nus3Classes N).trans_eq
    (nus3Classes_eq_empty_of_odd hodd))

private lemma hasTriangle_exG (G : SimpleGraph (Fin 16))
    (h1 : G.Adj 11 12) (h2 : G.Adj 12 13) (h3 : G.Adj 11 13) : ¬ G.CliqueFree 3 := by
  intro hcf
  exact hcf {11, 12, 13} ⟨fun a ha b hb hab ↦ by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | exact h1 | exact h1.symm | exact h2 | exact h2.symm
            | exact h3 | exact h3.symm, by decide⟩

private lemma cliqueFree_three_of_no_triangle {G : SimpleGraph (Fin 16)}
    (hb : ∀ i j k : Fin 16, ¬ (G.Adj i j ∧ G.Adj j k ∧ G.Adj i k)) : G.CliqueFree 3 := by
  rintro t ⟨hcl, hcard⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  exact hb a b c ⟨hcl (by simp) (by simp) hab, hcl (by simp) (by simp) hbc,
    hcl (by simp) (by simp) hac⟩

private lemma not_iso_of_not_cliqueFree {G H : SimpleGraph (Fin 16)}
    (hG : ¬ G.CliqueFree 3) (hH : H.CliqueFree 3) : IsEmpty (G ≃g H) :=
  ⟨fun e ↦ hG fun t ⟨hcl, hcard⟩ ↦ hH (t.map e.toEquiv.toEmbedding) ⟨fun x hx y hy hxy ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact e.map_adj_iff.mpr (hcl ha hb (e.injective.ne_iff.mp hxy)),
    by rw [Finset.card_map, hcard]⟩⟩

/-- Concrete witness at `N = 16` (``, ``): `exG1` is `NUS3` and shares
replaceable vertices with the non-isomorphic `NUS3` cubic graph `exG2`. -/
theorem exG1_hasReplaceableVertexWithNUS3 : HasReplaceableVertexWithNUS3 exG1 := by
  have hG1 : IsNUS3 exG1 :=
    IsConnectedCubic.isNUS3_of_areCospectral_of_isEmpty
      ((isConnectedCubic_iff _).mpr ⟨exG1_connected, exG1_isRegular⟩) exG_areCospectral exG_not_iso
  have hG2 : IsNUS3 exG2 :=
    IsConnectedCubic.isNUS3_of_areCospectral_of_isEmpty
      ((isConnectedCubic_iff _).mpr ⟨exG2_connected, exG2_isRegular⟩)
      exG_areCospectral.symm ⟨fun e ↦ exG_not_iso.false e.symm⟩
  exact (hasReplaceableVertexWithNUS3_iff _).mpr
    ⟨hG1, 16, exG2, inferInstance, 12, 12, hG2, exG_not_iso, exG_areReplaceableVertices⟩

private lemma four_le_card_of_four_mem {α : Type*} (T : Finset α) {c₀ c₁ c₂ c₃ : α}
    (h₀ : c₀ ∈ T) (h₁ : c₁ ∈ T) (h₂ : c₂ ∈ T) (h₃ : c₃ ∈ T)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) : 4 ≤ T.card := by
  let f : Fin 4 → {c : α // c ∈ T} := fun i ↦
    match i with
    | 0 => ⟨c₀, h₀⟩
    | 1 => ⟨c₁, h₁⟩
    | 2 => ⟨c₂, h₂⟩
    | 3 => ⟨c₃, h₃⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact (h01 hval).elim | exact (h01 hval.symm).elim
      | exact (h02 hval).elim | exact (h02 hval.symm).elim
      | exact (h03 hval).elim | exact (h03 hval.symm).elim
      | exact (h12 hval).elim | exact (h12 hval.symm).elim
      | exact (h13 hval).elim | exact (h13 hval.symm).elim
      | exact (h23 hval).elim | exact (h23 hval.symm).elim
  have hle : Fintype.card (Fin 4) ≤ Fintype.card {c : α // c ∈ T} :=
    Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_fin, Fintype.card_coe] using hle

/-- Concrete non-vacuity at `N = 16` (``, ``): the four Figure 5 graphs
`exG1, exG2, exH1, exH2` represent `4` distinct isomorphism classes in `nus3Classes 16`. -/
theorem four_le_card_nus3Classes_sixteen : 4 ≤ (nus3Classes 16).card := by
  have hG1_cf : ¬ exG1.CliqueFree 3 := hasTriangle_exG exG1 (by decide) (by decide) (by decide)
  have hG2_cf : ¬ exG2.CliqueFree 3 := hasTriangle_exG exG2 (by decide) (by decide) (by decide)
  have hH1_cf : exH1.CliqueFree 3 := cliqueFree_three_of_no_triangle (by decide)
  have hH2_cf : exH2.CliqueFree 3 := cliqueFree_three_of_no_triangle (by decide)
  have mem16 : ∀ G : SimpleGraph (Fin 16), [DecidableRel G.Adj] → IsNUS3 G →
      toGraphIsoClass G ∈ nus3Classes 16 :=
    fun G _ hG ↦ (toGraphIsoClass_mem_nus3Classes_iff G).mpr hG
  have ne16 : ∀ {A B : SimpleGraph (Fin 16)}, IsEmpty (A ≃g B) →
      toGraphIsoClass A ≠ toGraphIsoClass B :=
    fun hemp h ↦ (toGraphIsoClass_eq_iff.mp h).elim hemp.false
  exact four_le_card_of_four_mem (nus3Classes 16)
    (mem16 exG1 (IsConnectedCubic.isNUS3_of_areCospectral_of_isEmpty
      ((isConnectedCubic_iff _).mpr ⟨exG1_connected, exG1_isRegular⟩)
      exG_areCospectral exG_not_iso))
    (mem16 exG2 (IsConnectedCubic.isNUS3_of_areCospectral_of_isEmpty
      ((isConnectedCubic_iff _).mpr ⟨exG2_connected, exG2_isRegular⟩) exG_areCospectral.symm
      ⟨fun e ↦ exG_not_iso.false e.symm⟩))
    (mem16 exH1 (IsConnectedCubic.isNUS3_of_areCospectral_of_isEmpty
      ((isConnectedCubic_iff _).mpr ⟨exH1_connected, exH1_isRegular⟩)
      exH_areCospectral exH_not_iso))
    (mem16 exH2 (IsConnectedCubic.isNUS3_of_areCospectral_of_isEmpty
      ((isConnectedCubic_iff _).mpr ⟨exH2_connected, exH2_isRegular⟩) exH_areCospectral.symm
      ⟨fun e ↦ exH_not_iso.false e.symm⟩))
    (ne16 exG_not_iso)
    (ne16 (not_iso_of_not_cliqueFree hG1_cf hH1_cf))
    (ne16 (not_iso_of_not_cliqueFree hG1_cf hH2_cf))
    (ne16 (not_iso_of_not_cliqueFree hG2_cf hH1_cf))
    (ne16 (not_iso_of_not_cliqueFree hG2_cf hH2_cf))
    (ne16 exH_not_iso)

/-- Concrete non-vacuity at `N = 30` (``, ``): the four Figure 6 vertex
compositions `comp11, comp21, comp12, comp22` yield `4` distinct isomorphism classes in
`constructedNus3Classes 30` (and hence in `nus3CClasses 30` and `nus3Classes 30`). -/
theorem four_le_card_constructedNus3Classes_thirty :
    4 ≤ (constructedNus3Classes 30).card := by
  have cubG1 : IsConnectedCubic exG1 :=
    (isConnectedCubic_iff _).mpr ⟨exG1_connected, exG1_isRegular⟩
  have cubG2 : IsConnectedCubic exG2 :=
    (isConnectedCubic_iff _).mpr ⟨exG2_connected, exG2_isRegular⟩
  have cubH1 : IsConnectedCubic exH1 :=
    (isConnectedCubic_iff _).mpr ⟨exH1_connected, exH1_isRegular⟩
  have cubH2 : IsConnectedCubic exH2 :=
    (isConnectedCubic_iff _).mpr ⟨exH2_connected, exH2_isRegular⟩
  have hc11 : IsConstructedNUS3 comp11 := (isConstructedNUS3_iff _).mpr <| Or.inl <|
    (isVertexConstructedNUS3_iff _).mpr ⟨comp11_connected, 16, 16, exG1, exG2,
      inferInstance, inferInstance, exH1, inferInstance, 12, 12, exGEquiv, 0, exFEquiv,
      cubG1, cubG2, cubH1, exG_areReplaceableVerticesWith, ⟨Iso.refl⟩, comp11_not_iso_comp21⟩
  have hc21 : IsConstructedNUS3 comp21 := (isConstructedNUS3_iff _).mpr <| Or.inl <|
    (isVertexConstructedNUS3_iff _).mpr ⟨comp21_connected, 16, 16, exG2, exG1,
      inferInstance, inferInstance, exH1, inferInstance, 12, 12, exGEquiv.symm, 0,
      exGEquiv.symm.trans exFEquiv, cubG2, cubG1, cubH1, exG_areReplaceableVerticesWith.symm,
      ⟨Iso.refl⟩, ⟨fun e ↦ comp11_not_iso_comp21.false
        ((e.trans (vertexCompCongrIso exG1 exH1 12 0 (by ext; simp))).symm)⟩⟩
  have hc12 : IsConstructedNUS3 comp12 := (isConstructedNUS3_iff _).mpr <| Or.inl <|
    (isVertexConstructedNUS3_iff _).mpr ⟨comp12_connected, 16, 16, exG1, exG2,
      inferInstance, inferInstance, exH2, inferInstance, 12, 12, exGEquiv, 0,
      exFEquiv.trans exHEquiv, cubG1, cubG2, cubH2, exG_areReplaceableVerticesWith,
      ⟨Iso.refl⟩, ⟨fun e ↦ comp12_not_iso_comp22.false
        (e.trans (vertexCompCongrIso exG2 exH2 12 0 (by ext; rfl)))⟩⟩
  have hc22 : IsConstructedNUS3 comp22 := (isConstructedNUS3_iff _).mpr <| Or.inl <|
    (isVertexConstructedNUS3_iff _).mpr ⟨comp22_connected, 16, 16, exG2, exG1,
      inferInstance, inferInstance, exH2, inferInstance, 12, 12, exGEquiv.symm, 0,
      (exGEquiv.symm.trans exFEquiv).trans exHEquiv, cubG2, cubG1, cubH2,
      exG_areReplaceableVerticesWith.symm, ⟨Iso.refl⟩,
      ⟨fun e ↦ comp12_not_iso_comp22.false
        ((e.trans (vertexCompCongrIso exG1 exH2 12 0 (by ext; simp))).symm)⟩⟩
  let V30 := ({(12 : Fin 16)}ᶜ : Set (Fin 16)) ⊕ ({(0 : Fin 16)}ᶜ : Set (Fin 16))
  let e30 : V30 ≃ Fin 30 := Fintype.equivFinOfCardEq card_comp11
  let to30 (G : SimpleGraph V30) : SimpleGraph (Fin 30) := SimpleGraph.map e30.toEmbedding G
  let iso30 (G : SimpleGraph V30) : G ≃g to30 G := Iso.map e30 G
  have mem30 : ∀ {G : SimpleGraph V30}, IsConstructedNUS3 G →
      toGraphIsoClass (to30 G) ∈ constructedNus3Classes 30 :=
    fun hG ↦ (toGraphIsoClass_mem_constructedNus3Classes_iff _).mpr
      ((iso_isConstructedNUS3_iff (iso30 _)).mp hG)
  have ne30 : ∀ {A B : SimpleGraph V30}, IsEmpty (A ≃g B) →
      toGraphIsoClass (to30 A) ≠ toGraphIsoClass (to30 B) :=
    fun hemp h ↦ (toGraphIsoClass_eq_iff.mp h).elim fun e ↦
      hemp.false ((iso30 _).trans (e.trans (iso30 _).symm))
  exact four_le_card_of_four_mem (constructedNus3Classes 30)
    (mem30 hc11) (mem30 hc21) (mem30 hc12) (mem30 hc22)
    (ne30 comp11_not_iso_comp21) (ne30 comp11_not_iso_comp12)
    (ne30 comp11_not_iso_comp22) (ne30 comp21_not_iso_comp12)
    (ne30 comp21_not_iso_comp22) (ne30 comp12_not_iso_comp22)

end IsoClasses

/-! ### 2. Haythorpe–Newcombe Asymptotic Conjecture (``) -/

section Conjecture

/-- **Haythorpe–Newcombe `NUS3` Asymptotic Conjecture** (``, L254–256 of
`arXiv:2110.04985v1`): as the even order `N = 2 * m` tends to infinity, the proportion
`|C^*_{2m}| / |C_{2m}|` of `NUS3` connected cubic isomorphism classes produced by the
replaceable-vertex or replaceable-edge composition constructions converges to `1`. -/
def Nus3AsymptoticConjecture : Prop :=
  Filter.Tendsto
    (fun m : ℕ ↦
      ((constructedNus3Classes (2 * m)).card : ℝ) / ((nus3Classes (2 * m)).card : ℝ))
    Filter.atTop (nhds 1)

/-- Definitional expansion of `Nus3AsymptoticConjecture`. -/
theorem nus3AsymptoticConjecture_def :
    Nus3AsymptoticConjecture =
      Filter.Tendsto
        (fun m : ℕ ↦
          ((constructedNus3Classes (2 * m)).card : ℝ) / ((nus3Classes (2 * m)).card : ℝ))
        Filter.atTop (nhds 1) := by
  delta Nus3AsymptoticConjecture; rfl

/-- Characterization of `Nus3AsymptoticConjecture`. -/
@[simp, grind =]
theorem nus3AsymptoticConjecture_iff :
    Nus3AsymptoticConjecture ↔
      Filter.Tendsto
        (fun m : ℕ ↦
          ((constructedNus3Classes (2 * m)).card : ℝ) / ((nus3Classes (2 * m)).card : ℝ))
        Filter.atTop (nhds 1) := Iff.rfl

/-- Under `Nus3AsymptoticConjecture`, both `constructedNus3Classes (2 * m)` and
`nus3Classes (2 * m)` are eventually nonempty (preventing `0 / 0 = 0` degeneracy). -/
theorem Nus3AsymptoticConjecture.eventually_nus3Classes_nonempty
    (hconj : Nus3AsymptoticConjecture) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (constructedNus3Classes (2 * m)).Nonempty ∧ (nus3Classes (2 * m)).Nonempty := by
  have hpos : ∀ᶠ m : ℕ in Filter.atTop,
      (0 : ℝ) < ((constructedNus3Classes (2 * m)).card : ℝ) /
        ((nus3Classes (2 * m)).card : ℝ) :=
    hconj.eventually (Ioi_mem_nhds zero_lt_one)
  refine hpos.mono fun m hm ↦ ?_
  have hc : (constructedNus3Classes (2 * m)).card ≠ 0 := by
    intro h0; simp [h0] at hm
  have hn : (nus3Classes (2 * m)).card ≠ 0 := by
    intro h0; simp [h0] at hm
  exact ⟨Finset.card_pos.mp (Nat.pos_of_ne_zero hc),
    Finset.card_pos.mp (Nat.pos_of_ne_zero hn)⟩

/-- Conditional squeeze corollary (``, ``): `Nus3AsymptoticConjecture`
implies that the proportion `|NUS3C_{2m}| / |C_{2m}|` of `NUS3` cubic graphs having cyclic edge
connectivity at most `3` also converges to `1` as `m → ∞`. -/
theorem Nus3AsymptoticConjecture.tendsto_nus3C_div_nus3_one
    (hconj : Nus3AsymptoticConjecture) :
    Filter.Tendsto
      (fun m : ℕ ↦
        ((nus3CClasses (2 * m)).card : ℝ) / ((nus3Classes (2 * m)).card : ℝ))
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconj tendsto_const_nhds ?_ ?_
  · exact Filter.Eventually.of_forall fun m ↦
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_constructedNus3Classes_le_card_nus3CClasses (2 * m)))
        (Nat.cast_nonneg _)
  · refine (hconj.eventually_nus3Classes_nonempty).mono fun m ⟨_, hne⟩ ↦ ?_
    have hpos : (0 : ℝ) < ((nus3Classes (2 * m)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact (div_le_one hpos).mpr
      (Nat.cast_le.mpr (card_nus3CClasses_le_card_nus3Classes (2 * m)))

/-- Conditional squeeze corollary (``, ``): `Nus3AsymptoticConjecture`
implies that the proportion `|C^*_{2m}| / |NUS3C_{2m}|` among `NUS3C` cubic graphs also
converges to `1` as `m → ∞`. -/
theorem Nus3AsymptoticConjecture.tendsto_constructed_div_nus3C_one
    (hconj : Nus3AsymptoticConjecture) :
    Filter.Tendsto
      (fun m : ℕ ↦
        ((constructedNus3Classes (2 * m)).card : ℝ) / ((nus3CClasses (2 * m)).card : ℝ))
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconj tendsto_const_nhds ?_ ?_
  · refine (hconj.eventually_nus3Classes_nonempty).mono fun m ⟨hne_c, _⟩ ↦ ?_
    have hne_c3 : (nus3CClasses (2 * m)).Nonempty :=
      hne_c.mono (constructedNus3Classes_subset_nus3CClasses (2 * m))
    have hpos_c3 : (0 : ℝ) < ((nus3CClasses (2 * m)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne_c3)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos_c3
      (Nat.cast_le.mpr (card_nus3CClasses_le_card_nus3Classes (2 * m)))
  · refine (hconj.eventually_nus3Classes_nonempty).mono fun m ⟨hne_c, _⟩ ↦ ?_
    have hne_c3 : (nus3CClasses (2 * m)).Nonempty :=
      hne_c.mono (constructedNus3Classes_subset_nus3CClasses (2 * m))
    have hpos_c3 : (0 : ℝ) < ((nus3CClasses (2 * m)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne_c3)
    exact (div_le_one hpos_c3).mpr
      (Nat.cast_le.mpr (card_constructedNus3Classes_le_card_nus3CClasses (2 * m)))

/-- Parity justification for indexing `Nus3AsymptoticConjecture` over even orders `2 * m`:
over unrestricted `N : ℕ`, the subsequence `N = 2 * m + 1` vanishes identically (`0 / 0 = 0`),
preventing convergence to `1`. -/
theorem not_tendsto_unrestricted_ratio_one :
    ¬ Filter.Tendsto
      (fun N : ℕ ↦ ((constructedNus3Classes N).card : ℝ) / ((nus3Classes N).card : ℝ))
      Filter.atTop (nhds 1) := by
  intro h
  have hodd_tendsto : Filter.Tendsto (fun m : ℕ ↦ 2 * m + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m ↦ by dsimp; omega) Filter.tendsto_id
  have hsub : Filter.Tendsto
      (fun m : ℕ ↦
        ((constructedNus3Classes (2 * m + 1)).card : ℝ) /
          ((nus3Classes (2 * m + 1)).card : ℝ))
      Filter.atTop (nhds 1) := h.comp hodd_tendsto
  have hzero : (fun m : ℕ ↦ ((constructedNus3Classes (2 * m + 1)).card : ℝ) /
      ((nus3Classes (2 * m + 1)).card : ℝ)) = fun _ ↦ (0 : ℝ) := by
    ext m
    rw [constructedNus3Classes_eq_empty_of_odd ⟨m, rfl⟩,
      nus3Classes_eq_empty_of_odd ⟨m, rfl⟩]
    simp
  rw [hzero] at hsub
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hsub)

end Conjecture

end Papers.arxiv_2110_04985
