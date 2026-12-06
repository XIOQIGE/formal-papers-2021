module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.FiniteModelTheory.HighGirthStructure
public import Papers.arxiv_2107_13809.EmptyToCSP
public import Papers.arxiv_2107_13809.HadamardEquiv

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.TFAE
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Inclusion-Minimal and Homomorphism-Minimal Obstructions and Finite Duality

This module formalizes Section 6 (and Figure 2, `fig:obs_diagram`) of Barsukov and Kanté
(`arXiv:2107.13809`, `mpartition_arxiv.tex:831-1112`):

* Definitions 6.2 and 6.3 (`mpartition_arxiv.tex:852,860`): inclusion-minimal obstructions
  `Obs_*^⊂(H)` (`ObsIncl01`, `ObsInclStar`, `ObsInclEmpty`) and homomorphism-minimal obstructions
  `Obs_*^→(H)` (`ObsHom01`, `ObsHomStar`, `ObsHomEmpty`), with equivalence between set finiteness,
  finiteness up to isomorphism, and bounded vertex size (`obsSet_finite_iff_isoQuot_finite`,
  `obsSet_finite_iff_bounded_numVerts`);
* Observation 6.4 (`obs:hom-min-inc-min`, `mpartition_arxiv.tex:880`),
  Proposition 6.5 (`prop:homimpliesinclusion`, `mpartition_arxiv.tex:889`:
  `Obs_{01}^⊂(H) = Obs_{01}^→(H)`), and Proposition 6.6 (`prop:obs-star1`,
  `mpartition_arxiv.tex:906`: `Obs_⋆^⊂(H) ≠ Obs_⋆^→(H)` for nonempty `01`-structures with an arity
  `≥ 2` symbol, plus arity-`1` counterexample);
* Duality sets, finite duality, and Proposition 6.7 (`prop:finite-duality`,
  `mpartition_arxiv.tex:932`) for `01`, `⋆`, and `∅` (including automatic duality-set theorems for
  `Obs_{01}^→(H)` and `Obs_⋆^→(H)` and the exact `IsDualitySet` characterization for `Obs_∅^→(H)`);
* Section 6.1: Proposition 6.8 (`prop:hommin-star-01`, `mpartition_arxiv.tex:949`:
  `Obs_⋆^→(H) = Obs_{01}^→(H)`), Proposition 6.9 (`mpartition_arxiv.tex:970`:
  `Obs_⋆^⊂(H)` finite `↔ Obs_{01}^⊂(H)` finite), Theorem 6.1 (`thm:finite-O1-star`,
  `mpartition_arxiv.tex:839`, 4-way TFAE), and a nontrivial mixed-arity counterexample when `σ` has
  a unary relation;
* Section 6.2: Proposition 6.10 (`prop:emptycoversstar`, `mpartition_arxiv.tex:1006`),
  Corollary 6.11 (`mpartition_arxiv.tex:1029`), Proposition 6.12 (`mpartition_arxiv.tex:1039`),
  Proposition 6.13 (`mpartition_arxiv.tex:1061`), Proposition 6.14 (`mpartition_arxiv.tex:1077`),
  Lemma 6.16 (`lem:girth_general`, `mpartition_arxiv.tex:1091`, Feder--Vardi 1998),
  Proposition 6.15 (`prop:nocycle`, `mpartition_arxiv.tex:1085`), Proposition 6.17
  (`prop:emptyset_obstruction_infinite`, `mpartition_arxiv.tex:1104`: `Obs_{01}^⊂(K₂)` is finite
  while `Obs_∅^⊂(K₂)` is infinite), and counterexamples demonstrating the necessity of the
  `Obs_∅^→(H)` duality-set condition.
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib

/-! ### 1. Isomorphism Classes, Bounded Size, and Unified Obstruction Definitions -/

/-- Isomorphism equivalence relation on `FinRelStruct σ P`. -/
@[expose] def finRelStructSetoid (σ : FinSignature) (P : Type*) : Setoid (FinRelStruct σ P) where
  r G₁ G₂ := Nonempty (G₁.struct.Iso G₂.struct)
  iseqv :=
    ⟨fun G ↦ ⟨RelStruct.Iso.refl G.struct⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Quotient of finite `P`-valued `σ`-structures by isomorphism. -/
@[expose] def IsoClass (σ : FinSignature) (P : Type*) : Type _ :=
  Quotient (finRelStructSetoid σ P)

/-- Canonical isomorphism-class projection `FinRelStruct σ P → IsoClass σ P`. -/
@[expose] def toIsoClass {σ : FinSignature} {P : Type*} (G : FinRelStruct σ P) : IsoClass σ P :=
  Quotient.mk (finRelStructSetoid σ P) G

/-- For every fixed `n : ℕ` and finite `P`, `{G : FinRelStruct σ P | G.numVerts = n}` is finite. -/
theorem finite_finRelStruct_of_numVerts_eq (σ : FinSignature) (P : Type*) [Finite P] (n : ℕ) :
    { G : FinRelStruct σ P | G.numVerts = n }.Finite := by
  let f : (∀ i : Fin σ.numRels, (Fin (σ.arity i) → Fin n) → P) → FinRelStruct σ P :=
    fun interp ↦ ⟨n, ⟨interp⟩⟩
  refine (Set.finite_range f).subset ?_
  rintro ⟨m, s⟩ (rfl : m = n)
  exact ⟨s.interp, rfl⟩

/-- A set `S` of finite `P`-valued `σ`-structures (with `P` finite) is finite iff its elements have
bounded vertex count (`∃ B, ∀ G ∈ S, G.numVerts ≤ B`). -/
theorem obsSet_finite_iff_bounded_numVerts {σ : FinSignature} {P : Type*} [Finite P]
    (S : Set (FinRelStruct σ P)) :
    S.Finite ↔ ∃ B : ℕ, ∀ G ∈ S, G.numVerts ≤ B := by
  constructor
  · intro hfin
    refine ⟨hfin.toFinset.sup FinRelStruct.numVerts, fun G hG ↦ ?_⟩
    exact Finset.le_sup (f := FinRelStruct.numVerts) (hfin.mem_toFinset.mpr hG)
  · rintro ⟨B, hB⟩
    have hcover : (⋃ n ∈ Set.Iic B, { G : FinRelStruct σ P | G.numVerts = n }).Finite :=
      (Set.finite_le_nat B).biUnion fun n _ ↦ finite_finRelStruct_of_numVerts_eq σ P n
    exact hcover.subset fun G hG ↦ Set.mem_biUnion (hB G hG) rfl

/-- Because `FinRelStruct σ P` has canonical vertex set `Fin numVerts`, an isomorphism-closed (or
arbitrary) set `S` of finite `P`-valued `σ`-structures is finite iff its set of isomorphism classes
`toIsoClass '' S` is finite. -/
theorem obsSet_finite_iff_isoClass_finite {σ : FinSignature} {P : Type*} [Finite P]
    (S : Set (FinRelStruct σ P)) :
    S.Finite ↔ (toIsoClass '' S).Finite := by
  refine ⟨fun h ↦ h.image toIsoClass, fun hq ↦ ?_⟩
  let qVerts : IsoClass σ P → ℕ := Quotient.lift FinRelStruct.numVerts fun G₁ G₂ ⟨e⟩ ↦ by
    simpa using Fintype.card_congr e.toEquiv
  rw [obsSet_finite_iff_bounded_numVerts]
  refine ⟨hq.toFinset.sup qVerts, fun G hG ↦ ?_⟩
  have hmem : toIsoClass G ∈ hq.toFinset := hq.mem_toFinset.mpr ⟨G, hG, rfl⟩
  exact Finset.le_sup (f := qVerts) hmem

/-- Lift `Fin (n - 1) → Fin n` skipping vertex `v`. -/
def delLift {n : ℕ} (v : Fin n) (x : Fin (n - 1)) : Fin n :=
  if hx : x.1 < v.1 then ⟨x.1, hx.trans v.2⟩
  else ⟨x.1 + 1, by have hx2 := x.2; have hv2 := v.2; omega⟩

private theorem delLift_injective {n : ℕ} (v : Fin n) : Injective (delLift v) := by
  intro x₁ x₂ h
  have hv := congrArg Fin.val h
  dsimp only [delLift] at hv
  by_cases h1 : x₁.1 < v.1 <;> by_cases h2 : x₂.1 < v.1 <;>
    simp only [h1, h2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)

private theorem delLift_ne {n : ℕ} (v : Fin n) (x : Fin (n - 1)) : delLift v x ≠ v := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [delLift] at hv
  by_cases h1 : x.1 < v.1 <;> simp only [h1, ↓reduceDIte] at hv <;> omega

/-- Reindex a single-vertex deletion `G.struct.deleteVertex v` onto `Fin (G.numVerts - 1)`. -/
@[expose] def finDeleteVertex {σ : FinSignature} {P : Type*} (G : FinRelStruct σ P)
    (v : Fin G.numVerts) : FinRelStruct σ P where
  numVerts := G.numVerts - 1
  struct := { interp := fun i t ↦ G.struct.interp i (delLift v ∘ t) }

/-- Canonical induced embedding `finDeleteVertex G v ↪ G`. -/
def finDeleteVertexEmbed {σ : FinSignature} {P : Type*} [PartialOrder P] (G : FinRelStruct σ P)
    (v : Fin G.numVerts) : (finDeleteVertex G v).struct.Embed G.struct :=
  RelStruct.Embed.mk' (delLift v) (delLift_injective v) (fun _ _ ↦ rfl)

/-- Isomorphism between `finDeleteVertex G v` and `G.struct.deleteVertex v`. -/
def finDeleteVertexIso {σ : FinSignature} {P : Type*} (G : FinRelStruct σ P)
    (v : Fin G.numVerts) : (finDeleteVertex G v).struct.Iso (G.struct.deleteVertex v) where
  toEquiv :=
    { toFun := fun x ↦ ⟨delLift v x, delLift_ne v x⟩
      invFun := fun y ↦
        if h : y.1.1 < v.1 then ⟨y.1.1, Nat.lt_sub_of_add_lt (Nat.succ_le_of_lt h |>.trans_lt v.2)⟩
        else ⟨y.1.1 - 1, Nat.pred_lt_pred
          (fun hz ↦ y.2 (Fin.ext (by
            have hle := Nat.not_lt.mp h
            have hv0 : v.1 = 0 := Nat.eq_zero_of_le_zero (le_trans hle (le_of_eq hz))
            exact hz.trans hv0.symm))) y.1.2⟩
      left_inv := fun x ↦ by
        apply Fin.ext; dsimp only [delLift]
        by_cases h1 : x.1 < v.1
        · simp only [h1, ↓reduceDIte]
        · have h2 : ¬ x.1 + 1 < v.1 := by omega
          simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
      right_inv := fun y ↦ by
        apply Subtype.ext; apply Fin.ext; dsimp only [delLift]
        have hne : y.1.1 ≠ v.1 := fun e ↦ y.2 (Fin.ext e)
        by_cases h1 : y.1.1 < v.1
        · simp only [h1, ↓reduceDIte]
        · have h2 : ¬ y.1.1 - 1 < v.1 := by omega
          simp only [h1, h2, ↓reduceDIte]; omega }
  map_rel' _ _ := rfl

/-- Unified predicate for **Definition 6.2 (`mpartition_arxiv.tex:852`)**: `G` is an
inclusion-minimal obstruction in `Cat_P` for target `H` (via order embedding `e : P ↪o Q`) if
`G ↛ H` and `(G \ {v}) → H` for every vertex `v ∈ G`. -/
@[expose] def IsInclMinObs {σ : FinSignature} {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ↪o Q) (H : FinRelStruct σ Q) (G : FinRelStruct σ P) : Prop :=
  ¬ Nonempty ((G.mapVal e).struct.Hom H.struct) ∧
  ∀ v : Fin G.numVerts, Nonempty ((G.struct.deleteVertex v |>.mapVal e).Hom H.struct)

/-- Unified predicate for **Definition 6.3 (`mpartition_arxiv.tex:860`)**: `G` is a
homomorphism-minimal obstruction in `Cat_P` for target `H` (via `e : P ↪o Q`) if `G` is a core,
`G ↛ H`, and every `G' ∈ Cat_P` with `G' → G` and `G ↛ G'` satisfies `G' → H`. -/
@[expose] def IsHomMinObs {σ : FinSignature} {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ↪o Q) (H : FinRelStruct σ Q) (G : FinRelStruct σ P) : Prop :=
  G.struct.IsCore ∧
  ¬ Nonempty ((G.mapVal e).struct.Hom H.struct) ∧
  ∀ G' : FinRelStruct σ P,
    Nonempty (G'.struct.Hom G.struct) → ¬ Nonempty (G.struct.Hom G'.struct) →
      Nonempty ((G'.mapVal e).struct.Hom H.struct)

/-- **Definition 6.2 (`mpartition_arxiv.tex:852`)**: `Obs_{01}^⊂(H)`. -/
@[expose] def ObsIncl01 {σ : FinSignature} (H : FinRelStruct σ PosetStar) :
    Set (FinRelStruct σ Poset01) :=
  { G | IsInclMinObs poset01EmbedStar H G }

/-- **Definition 6.2 (`mpartition_arxiv.tex:852`)**: `Obs_⋆^⊂(H)`. -/
@[expose] def ObsInclStar {σ : FinSignature} (H : FinRelStruct σ PosetStar) :
    Set (FinRelStruct σ PosetStar) :=
  { G | IsInclMinObs ((RelEmbedding.refl ((· ≤ ·) : PosetStar → PosetStar → Prop))) H G }

/-- **Definition 6.2 (`mpartition_arxiv.tex:852`)**: `Obs_∅^⊂(H)`. -/
@[expose] def ObsInclEmpty {σ : FinSignature} (H : FinRelStruct σ PosetEmpty) :
    Set (FinRelStruct σ PosetEmpty) :=
  { G | IsInclMinObs ((RelEmbedding.refl ((· ≤ ·) : PosetEmpty → PosetEmpty → Prop))) H G }

/-- **Definition 6.3 (`mpartition_arxiv.tex:860`)**: `Obs_{01}^→(H)`. -/
@[expose] def ObsHom01 {σ : FinSignature} (H : FinRelStruct σ PosetStar) :
    Set (FinRelStruct σ Poset01) :=
  { G | IsHomMinObs poset01EmbedStar H G }

/-- **Definition 6.3 (`mpartition_arxiv.tex:860`)**: `Obs_⋆^→(H)`. -/
@[expose] def ObsHomStar {σ : FinSignature} (H : FinRelStruct σ PosetStar) :
    Set (FinRelStruct σ PosetStar) :=
  { G | IsHomMinObs ((RelEmbedding.refl ((· ≤ ·) : PosetStar → PosetStar → Prop))) H G }

/-- **Definition 6.3 (`mpartition_arxiv.tex:860`)**: `Obs_∅^→(H)`. -/
@[expose] def ObsHomEmpty {σ : FinSignature} (H : FinRelStruct σ PosetEmpty) :
    Set (FinRelStruct σ PosetEmpty) :=
  { G | IsHomMinObs ((RelEmbedding.refl ((· ≤ ·) : PosetEmpty → PosetEmpty → Prop))) H G }

/-- Every proper induced substructure `G[S]` (`S ≠ Set.univ`) of an inclusion-minimal obstruction
`G` maps to `H`. -/
theorem IsInclMinObs.hom_induce_of_ne_univ {σ : FinSignature} {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] {e : P ↪o Q} {H : FinRelStruct σ Q}
    {G : FinRelStruct σ P} (hG : IsInclMinObs e H G) {S : Set (Fin G.numVerts)}
    (hS : S ≠ Set.univ) :
    Nonempty (((G.struct.induce S).mapVal e).Hom H.struct) := by
  have hex : ∃ v : Fin G.numVerts, v ∉ S := by
    by_contra hall; push Not at hall
    exact hS (Set.eq_univ_of_forall hall)
  obtain ⟨v, hv⟩ := hex
  obtain ⟨f⟩ := hG.2 v
  have hsub : S ⊆ {x | x ≠ v} := fun x hx hxv ↦ hv (hxv ▸ hx)
  exact ⟨f.comp ((G.struct.embedInduceOfSubset hsub).toHom.mapVal e.toOrderHom)⟩

/-- Every non-`H`-colorable finite structure contains an induced inclusion-minimal obstruction. -/
theorem exists_inclMinObs_embed {σ : FinSignature} {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] (e : P ↪o Q) (H : FinRelStruct σ Q)
    (G : FinRelStruct σ P) (hGH : ¬ Nonempty ((G.mapVal e).struct.Hom H.struct)) :
    ∃ G' : FinRelStruct σ P, IsInclMinObs e H G' ∧ G'.numVerts ≤ G.numVerts ∧
      Nonempty (G'.struct.Embed G.struct) := by
  suffices h : ∀ n : ℕ, ∀ K : FinRelStruct σ P, K.numVerts = n →
      ¬ Nonempty ((K.mapVal e).struct.Hom H.struct) →
      ∃ G' : FinRelStruct σ P, IsInclMinObs e H G' ∧ G'.numVerts ≤ K.numVerts ∧
        Nonempty (G'.struct.Embed K.struct) from h G.numVerts G rfl hGH
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hKn hKH
    by_cases hall : ∀ v : Fin K.numVerts,
        Nonempty (((K.struct.deleteVertex v).mapVal e).Hom H.struct)
    · exact ⟨K, ⟨hKH, hall⟩, le_rfl, ⟨RelStruct.Embed.id K.struct⟩⟩
    · have hex : ∃ v : Fin K.numVerts,
          ¬ Nonempty (((K.struct.deleteVertex v).mapVal e).Hom H.struct) :=
        not_forall.mp hall
      obtain ⟨v, hv⟩ := hex
      let Kv := finDeleteVertex K v
      have hKv_lt : Kv.numVerts < n := by have hv2 := v.2; dsimp [Kv, finDeleteVertex]; omega
      have hKv_no : ¬ Nonempty ((Kv.mapVal e).struct.Hom H.struct) := by
        rintro ⟨f⟩
        have hiso := RelStruct.isoEquivMapValOfInjective e.injective
          Kv.struct (K.struct.deleteVertex v) (finDeleteVertexIso K v)
        exact hv ⟨f.comp hiso.symm.toHom⟩
      obtain ⟨G', hG', hle, ⟨emb⟩⟩ := ih Kv.numVerts hKv_lt Kv rfl hKv_no
      exact ⟨G', hG', hle.trans (by omega), ⟨(finDeleteVertexEmbed K v).comp emb⟩⟩

/-- Every inclusion-minimal obstruction is automatically a core. -/
theorem IsInclMinObs.isCore {σ : FinSignature} {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {e : P ↪o Q} {H : FinRelStruct σ Q} {G : FinRelStruct σ P} (hG : IsInclMinObs e H G) :
    G.struct.IsCore := by
  rw [RelStruct.isCore_iff_forall_surjective]
  intro f
  by_contra hns
  let S : Set (Fin G.numVerts) := Set.range f
  have hSne : S ≠ Set.univ := fun heq ↦ hns (Set.range_eq_univ.mp heq)
  obtain ⟨g⟩ := hG.hom_induce_of_ne_univ hSne
  let fS : G.struct.Hom (G.struct.induce S) :=
    { toFun := fun x ↦ ⟨f x, ⟨x, rfl⟩⟩
      map_rel' := fun r t ↦ f.map_rel r t }
  exact hG.1 ⟨g.comp (fS.mapVal e.toOrderHom)⟩

/-- **Observation 6.4 (`obs:hom-min-inc-min`, `mpartition_arxiv.tex:880`)**: for every label poset
(in particular `01`, `⋆`, and `∅`), every homomorphism-minimal obstruction is inclusion-minimal. -/
theorem obs_hom_min_inc_min {σ : FinSignature} {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {e : P ↪o Q} {H : FinRelStruct σ Q} {G : FinRelStruct σ P} (hG : IsHomMinObs e H G) :
    IsInclMinObs e H G := by
  refine ⟨hG.2.1, fun v ↦ ?_⟩
  let Gv := finDeleteVertex G v
  have hGvG : Nonempty (Gv.struct.Hom G.struct) := ⟨(finDeleteVertexEmbed G v).toHom⟩
  have hnotGGv : ¬ Nonempty (G.struct.Hom Gv.struct) := by
    rintro ⟨f⟩
    let endG := (finDeleteVertexEmbed G v).toHom.comp f
    have hbij : Bijective endG := hG.1 endG
    have hinj : Injective f := fun a b hab ↦
      hbij.injective (show (finDeleteVertexEmbed G v).toHom (f a) =
        (finDeleteVertexEmbed G v).toHom (f b) from congrArg _ hab)
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin, Gv, finDeleteVertex] at hcard
    have := v.2; omega
  obtain ⟨f⟩ := hG.2.2 Gv hGvG hnotGGv
  have hiso := RelStruct.isoEquivMapValOfInjective e.injective
    Gv.struct (G.struct.deleteVertex v) (finDeleteVertexIso G v)
  exact ⟨f.comp hiso.symm.toHom⟩

/-- Every homomorphism from `T` into an inclusion-minimal obstruction `G` where `T ↛ H` is
surjective (`mpartition_arxiv.tex:897-899,988-989,1067-1068`). -/
theorem IsInclMinObs.surjective_of_hom {σ : FinSignature} {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] {e : P ↪o Q} {H : FinRelStruct σ Q}
    {G T : FinRelStruct σ P} (hG : IsInclMinObs e H G)
    (hTH : ¬ Nonempty ((T.mapVal e).struct.Hom H.struct)) (f : T.struct.Hom G.struct) :
    Surjective f := by
  by_contra hns
  have hne : Set.range f ≠ Set.univ := fun heq ↦ hns (Set.range_eq_univ.mp heq)
  obtain ⟨g⟩ := hG.hom_induce_of_ne_univ hne
  let fS : T.struct.Hom (G.struct.induce (Set.range f)) :=
    { toFun := fun x ↦ ⟨f x, ⟨x, rfl⟩⟩
      map_rel' := fun r t ↦ f.map_rel r t }
  exact hTH ⟨g.comp (fS.mapVal e.toOrderHom)⟩

/-- **Proposition 6.5 (`prop:homimpliesinclusion`, `mpartition_arxiv.tex:889`)**: on `Cat_{01}`,
inclusion-minimal and homomorphism-minimal obstructions coincide identically:
`Obs_{01}^⊂(H) = Obs_{01}^→(H)`. -/
theorem prop_homimpliesinclusion {σ : FinSignature} (H : FinRelStruct σ PosetStar) :
    ObsIncl01 H = ObsHom01 H := by
  ext G
  refine ⟨fun hG ↦ ⟨hG.isCore, hG.1, fun G' ⟨f⟩ hnotGG' ↦ ?_⟩, obs_hom_min_inc_min⟩
  by_contra hG'H
  have hsurj : Surjective f := hG.surjective_of_hom hG'H f
  -- Since `f : G' → G` is a surjective full homomorphism (`Poset01` is discrete), any right inverse
  -- `s : G → G'` is a homomorphism `G → G'`, contradicting `¬ Nonempty (G.Hom G')`!
  choose s hs using hsurj
  refine hnotGG' ⟨⟨s, fun r t ↦ ?_⟩⟩
  rw [poset01_le_iff]
  have hrel : G'.struct.interp r (s ∘ t) = G.struct.interp r (f ∘ (s ∘ t)) := f.map_rel r (s ∘ t)
  have hcomp : f ∘ (s ∘ t) = t := funext fun i ↦ hs (t i)
  rw [hcomp] at hrel
  exact hrel.symm

/-- **Proposition 6.6 (`prop:obs-star1`, `mpartition_arxiv.tex:906`)**: for every nonempty finite
`01`-structure `H` over a signature `σ` containing at least one symbol of arity at least `2`,
`Obs_⋆^⊂(lift01ToStar H) ≠ Obs_⋆^→(lift01ToStar H)`. -/
theorem prop_obs_star1 {σ : FinSignature} (har : ∃ r : Fin σ.numRels, 2 ≤ σ.arity r)
    (H : FinRelStruct σ Poset01) (hne : 1 ≤ H.numVerts) :
    ObsInclStar (lift01ToStar H) ≠ ObsHomStar (lift01ToStar H) := by
  obtain ⟨r₀, hr₀⟩ := har
  let x₀ : Fin H.numVerts := ⟨0, hne⟩
  let diag (r : Fin σ.numRels) : PosetStar :=
    poset01EmbedStar (H.struct.interp r (fun _ ↦ x₀))
  -- 2-vertex `⋆`-structure `G` with `R_r(u,...,u) = R_r^H(x₀,...,x₀)` and all non-constant tuples
  -- equal to `⋆` (`mpartition_arxiv.tex:910-912`).
  let G : FinRelStruct σ PosetStar :=
    { numVerts := 2
      struct := { interp := fun r t ↦ if ∃ u : Fin 2, ∀ s, t s = u then diag r else .star } }
  -- `G'` obtained by changing `(1, 0, ..., 0)` of `r₀` from `⋆` to `0`
  -- (`mpartition_arxiv.tex:912`).
  let t₁₀ : Fin (σ.arity r₀) → Fin 2 := fun s ↦ if s.1 = 0 then 1 else 0
  let t₀₁ : Fin (σ.arity r₀) → Fin 2 := fun s ↦ if s.1 = 0 then 0 else 1
  have ht₁₀_nc : ¬ ∃ u : Fin 2, ∀ s, t₁₀ s = u := by
    rintro ⟨u, hu⟩
    have h0 : (1 : Fin 2) = u := by simpa [t₁₀] using hu ⟨0, by omega⟩
    have h1 : (0 : Fin 2) = u := by simpa [t₁₀] using hu ⟨1, by omega⟩
    exact absurd (h0.trans h1.symm) (by decide)
  have ht₀₁_nc : ¬ ∃ u : Fin 2, ∀ s, t₀₁ s = u := by
    rintro ⟨u, hu⟩
    have h0 : (0 : Fin 2) = u := by simpa [t₀₁] using hu ⟨0, by omega⟩
    have h1 : (1 : Fin 2) = u := by simpa [t₀₁] using hu ⟨1, by omega⟩
    exact absurd (h0.trans h1.symm) (by decide)
  have ht₀₁_ne : t₀₁ ≠ t₁₀ := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; simp [t₀₁, t₁₀] at this
  let G' : FinRelStruct σ PosetStar :=
    { numVerts := 2
      struct :=
        { interp := fun r t ↦
            if h : r = r₀ then
              if h ▸ t = t₁₀ then .zero else G.struct.interp r t
            else G.struct.interp r t } }
  have hG_no : ¬ Nonempty (G.struct.Hom (lift01ToStar H).struct) := by
    rintro ⟨f⟩
    have hrel := f.map_rel r₀ t₀₁
    simp only [G, ht₀₁_nc, ↓reduceIte, posetStar_star_le_iff,
      FinRelStruct.mapVal_struct] at hrel
    exact poset01EmbedStar_ne_star _ hrel
  have hG_incl : G ∈ ObsInclStar (lift01ToStar H) := by
    refine ⟨hG_no, fun v ↦ ⟨⟨fun _ ↦ x₀, fun r t ↦ ?_⟩⟩⟩
    change G.struct.interp r (Subtype.val ∘ t) ≤
      poset01EmbedStar (H.struct.interp r (fun _ ↦ x₀))
    have hconst : ∃ u : Fin 2, ∀ s, (Subtype.val ∘ t) s = u := by
      refine ⟨if v = 0 then 1 else 0, fun s ↦ ?_⟩
      have hne' : (t s).1 ≠ v := (t s).2
      have hv2 : v.1 < 2 := v.2
      have ht2 : (t s).1.1 < 2 := (t s).1.2
      by_cases hv0 : v = 0
      · simp only [hv0, ↓reduceIte, Function.comp_apply]
        have hne0 : (t s).1.1 ≠ 0 := fun e ↦ hne' ((Fin.ext e).trans hv0.symm)
        exact Fin.ext (show (t s).1.1 = 1 by omega)
      · simp only [hv0, ↓reduceIte, Function.comp_apply]
        have hvne0 : v.1 ≠ 0 := fun e ↦ hv0 (Fin.ext e)
        have hnev : (t s).1.1 ≠ v.1 := fun e ↦ hne' (Fin.ext e)
        exact Fin.ext (show (t s).1.1 = 0 by omega)
    dsimp only [G]
    rw [ite_eq_left hconst]
  have hG_not_hom : G ∉ ObsHomStar (lift01ToStar H) := by
    rintro ⟨_, _, hmin⟩
    have hG'G : Nonempty (G'.struct.Hom G.struct) := by
      refine ⟨⟨id, fun r t ↦ ?_⟩⟩
      change G'.struct.interp r t ≤ G.struct.interp r t
      dsimp [G']
      split_ifs with h1 h2
      · subst h1; simp [G, h2, ht₁₀_nc]
      · exact le_rfl
      · exact le_rfl
    have hnotGG' : ¬ Nonempty (G.struct.Hom G'.struct) := by
      rintro ⟨f⟩
      by_cases hfeq : f 0 = f 1
      · have hcomp : f ∘ t₀₁ = (fun _ ↦ f 0) := by
          ext s; dsimp [t₀₁]; split_ifs <;> simp [hfeq]
        have hrel := f.map_rel r₀ t₀₁
        have hGval : G.struct.interp r₀ t₀₁ = .star := by simp [G, ht₀₁_nc]
        have hG'val : G'.struct.interp r₀ (f ∘ t₀₁) = diag r₀ := by
          have hne' : (fun _ : Fin (σ.arity r₀) ↦ f 0) ≠ t₁₀ := fun h ↦
            ht₁₀_nc ⟨f 0, fun s ↦ (congrFun h s).symm⟩
          have hnc : ∃ u : Fin 2, ∀ s : Fin (σ.arity r₀), f 0 = u := ⟨f 0, fun _ ↦ rfl⟩
          rw [hcomp]; dsimp only [G', G]; simp [hne', hnc]
        rw [hGval, hG'val, posetStar_star_le_iff] at hrel
        exact poset01EmbedStar_ne_star _ hrel
      · -- Either `(f 0, f 1) = (1, 0)` (violates `t₀₁`) or `(0, 1)` (violates `t₁₀`).
        by_cases hf0 : f 0 = 1
        · have hf1 : f 1 = 0 := by
            have hlt : (f 1).1 < 2 := (f 1).2
            have hne1 : (f 1).1 ≠ 1 := fun e ↦ hfeq (hf0.trans (Fin.ext e).symm)
            exact Fin.ext (show (f 1).1 = 0 by omega)
          have hcomp : f ∘ t₀₁ = t₁₀ := by ext s; dsimp [t₀₁, t₁₀]; split_ifs <;> simp [hf0, hf1]
          have hrel := f.map_rel r₀ t₀₁
          rw [hcomp] at hrel
          simp [G, G', ht₀₁_nc] at hrel
        · have hf0' : f 0 = 0 := by
            have hlt : (f 0).1 < 2 := (f 0).2
            have hne1 : (f 0).1 ≠ 1 := fun e ↦ hf0 (Fin.ext e)
            exact Fin.ext (show (f 0).1 = 0 by omega)
          have hf1' : f 1 = 1 := by
            have hlt : (f 1).1 < 2 := (f 1).2
            have hne0 : (f 1).1 ≠ 0 := fun e ↦ hfeq (hf0'.trans (Fin.ext e).symm)
            exact Fin.ext (show (f 1).1 = 1 by omega)
          have hcomp : f ∘ t₁₀ = t₁₀ := by ext s; dsimp [t₁₀]; split_ifs <;> simp [hf0', hf1']
          have hrel := f.map_rel r₀ t₁₀
          rw [hcomp] at hrel
          simp [G, G', ht₁₀_nc] at hrel
    obtain ⟨f⟩ := hmin G' hG'G hnotGG'
    have hrel := f.map_rel r₀ t₀₁
    have hG'01 : G'.struct.interp r₀ t₀₁ = .star := by simp [G', ht₀₁_ne, G, ht₀₁_nc]
    change G'.struct.interp r₀ t₀₁ ≤ poset01EmbedStar (H.struct.interp r₀ (f ∘ t₀₁)) at hrel
    rw [hG'01, posetStar_star_le_iff] at hrel
    exact poset01EmbedStar_ne_star _ hrel
  intro heq
  exact hG_not_hom (heq ▸ hG_incl)

/-- **Source note counterexample for Proposition 6.6 on unary signatures
(`mpartition_arxiv.tex:906`)**:
on `σ = {U^(1)}`, the nontrivial `2`-vertex `01`-structure `H` with `U(0) = 0` and `U(1) = 1`
satisfies `Obs_⋆^⊂(H) = Obs_⋆^→(H) = {allStarOne σ PosetStar}`, showing sharpness of `∃ r, 2 ≤
arity r`.
-/
theorem prop_obs_star1_unary_counterexample :
    let σ := FinSignature.singleRelSig 1
    ∃ H : FinRelStruct σ Poset01,
      1 ≤ H.numVerts ∧
      IsNontrivialTarget (lift01ToStar H) ∧
      ObsInclStar (lift01ToStar H) = ObsHomStar (lift01ToStar H) := by
  intro σ
  let H : FinRelStruct σ Poset01 :=
    { numVerts := 2
      struct := { interp := fun _ t ↦ if t 0 = 0 then .zero else .one } }
  have hnt : IsNontrivialTarget (lift01ToStar H) := by
    rintro ⟨x, hx⟩; have h0 := hx 0; fin_cases x <;> simp [H] at h0
  have hhom_iff : ∀ G : FinRelStruct σ PosetStar,
      Nonempty (G.struct.Hom (lift01ToStar H).struct) ↔
        ∀ v : Fin G.numVerts, G.struct.interp 0 ![v] ≠ .star := by
    intro G
    constructor
    · rintro ⟨f⟩ v hst
      have hrel := f.map_rel 0 ![v]
      change G.struct.interp 0 ![v] ≤ poset01EmbedStar (H.struct.interp 0 (f ∘ ![v])) at hrel
      rw [hst, posetStar_star_le_iff] at hrel
      exact poset01EmbedStar_ne_star _ hrel
    · intro hall
      refine ⟨⟨fun v ↦ if G.struct.interp 0 ![v] = .zero then (0 : Fin 2) else (1 : Fin 2),
        fun r t ↦ ?_⟩⟩
      obtain rfl : r = 0 := Fin.eq_zero r
      have ht : t = ![t 0] := by ext s; fin_cases s; rfl
      rw [ht]
      have hns := hall (t 0)
      change G.struct.interp 0 ![t 0] ≤
        poset01EmbedStar (H.struct.interp 0 (fun s ↦
          if G.struct.interp 0 ![t (0 : Fin 1)] = .zero then (0 : Fin 2) else (1 : Fin 2)))
      cases hv : G.struct.interp 0 ![t 0]
      · simp [H]
      · simp [H]
      · exact absurd hv hns
  have heq_set : ObsInclStar (lift01ToStar H) = {allStarOne σ PosetStar} := by
    ext G
    simp only [ObsInclStar, IsInclMinObs, Set.mem_ofPred,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hno, hdel⟩
      change ¬ Nonempty (G.struct.Hom (lift01ToStar H).struct) at hno
      rw [hhom_iff] at hno; push Not at hno
      obtain ⟨v₀, hv₀⟩ := hno
      have hn1 : G.numVerts = 1 := by
        by_contra hne1
        have h2 : 2 ≤ G.numVerts := by have := v₀.2; omega
        let w : Fin G.numVerts := if v₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hwne : v₀ ≠ w := fun he ↦ by
          have hval := congrArg Fin.val he; dsimp only [w] at hval
          by_cases hz : v₀.1 = 0
          · simp only [hz, ↓reduceIte] at hval; omega
          · simp only [hz, ↓reduceIte] at hval
        obtain ⟨f⟩ := hdel w
        let u₀ : {x : Fin G.numVerts // x ≠ w} := ⟨v₀, hwne⟩
        have hrel := f.map_rel 0 ![u₀]
        have hcomp : (Subtype.val ∘ ![u₀]) = ![v₀] := funext fun s ↦ by fin_cases s; rfl
        change G.struct.interp 0 (Subtype.val ∘ ![u₀]) ≤
          poset01EmbedStar (H.struct.interp 0 (f ∘ ![u₀])) at hrel
        rw [hcomp, hv₀, posetStar_star_le_iff] at hrel
        exact poset01EmbedStar_ne_star _ hrel
      rcases G with ⟨n, s⟩
      dsimp at hn1; subst hn1
      refine FinRelStruct.ext rfl (heq_of_eq ?_)
      ext r (t : Fin 1 → Fin 1)
      obtain rfl : r = 0 := Fin.eq_zero r
      obtain rfl : v₀ = (0 : Fin 1) := Subsingleton.elim _ _
      have ht : t = ![(0 : Fin 1)] := funext fun _ ↦ Subsingleton.elim _ _
      rw [ht]; exact hv₀
    · rintro rfl
      refine ⟨by rw [hhom_iff]; push Not; exact ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩,
        fun v ↦ ⟨⟨fun x ↦ (x.2 (Fin.ext (by
            have hx1 : x.1.1 < 1 := x.1.2; have hv1 : v.1 < 1 := v.2; omega))).elim,
          fun _ t ↦ ((t 0).2 (Fin.ext (by
            have hx1 : (t 0).1.1 < 1 := (t 0).1.2; have hv1 : v.1 < 1 := v.2; omega))).elim⟩⟩⟩
  refine ⟨H, by decide, hnt, ?_⟩
  refine Set.Subset.antisymm ?_ (fun _ ↦ obs_hom_min_inc_min)
  rw [heq_set, Set.singleton_subset_iff]
  have hfin1 : ∀ a b : Fin (allStarOne σ PosetStar).numVerts, a = b := fun a b ↦
    Fin.ext (by have ha : a.1 < 1 := a.2; have hb : b.1 < 1 := b.2; omega)
  refine ⟨fun f ↦ Function.bijective_iff_has_inverse.mpr
      ⟨id, fun x ↦ hfin1 _ _, fun x ↦ hfin1 _ _⟩,
    by rw [hhom_iff]; push Not; exact ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩,
    fun G' _ hnot ↦ ?_⟩
  change Nonempty (G'.struct.Hom (lift01ToStar H).struct)
  rw [hhom_iff]
  intro v hst
  refine hnot ⟨⟨fun _ ↦ v, fun r t ↦ ?_⟩⟩
  obtain rfl : r = 0 := Fin.eq_zero r
  have hcomp : (fun _ : Fin (allStarOne σ PosetStar).numVerts ↦ v) ∘ t = ![v] := by
    ext s; fin_cases s; rfl
  rw [hcomp, hst]; exact le_top

/-! ### 2. Duality Sets and Finite Duality (Proposition 6.7, `mpartition_arxiv.tex:923-934`) -/

/-- A set `F` of finite `P`-valued `σ`-structures is a **duality set** for `H` (via `e : P ↪o Q`) if
for every `G`, `G ↛ H ↔ ∃ A ∈ F, A → G` (`mpartition_arxiv.tex:923-927`). -/
@[expose] def IsDualitySet {σ : FinSignature} {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ↪o Q) (H : FinRelStruct σ Q) (F : Set (FinRelStruct σ P)) : Prop :=
  ∀ G : FinRelStruct σ P,
    ¬ Nonempty ((G.mapVal e).struct.Hom H.struct) ↔
      ∃ A ∈ F, Nonempty (A.struct.Hom G.struct)

/-- A homomorphism problem has **finite duality** if it admits a finite duality set
(`mpartition_arxiv.tex:928`). -/
@[expose] def HasFiniteDuality {σ : FinSignature} {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ↪o Q) (H : FinRelStruct σ Q) : Prop :=
  ∃ F : Set (FinRelStruct σ P), F.Finite ∧ IsDualitySet e H F

/-- Finite duality for `MP^σ(H)` over `Poset01 ↪o PosetStar`. -/
abbrev HasFiniteDuality01 {σ : FinSignature} (H : FinRelStruct σ PosetStar) : Prop :=
  HasFiniteDuality poset01EmbedStar H

/-- Finite duality for `MP_⋆^σ(H)` over `PosetStar`. -/
abbrev HasFiniteDualityStar {σ : FinSignature} (H : FinRelStruct σ PosetStar) : Prop :=
  HasFiniteDuality ((RelEmbedding.refl ((· ≤ ·) : PosetStar → PosetStar → Prop))) H

/-- Finite duality for `MP_∅^σ(H)` over `PosetEmpty`. -/
abbrev HasFiniteDualityEmpty {σ : FinSignature} (H : FinRelStruct σ PosetEmpty) : Prop :=
  HasFiniteDuality ((RelEmbedding.refl ((· ≤ ·) : PosetEmpty → PosetEmpty → Prop))) H

/-- General characterization of finite duality: for any finite label poset `P`, `HasFiniteDuality`
holds if and only if `{G | IsHomMinObs e H G}` is both finite **and** a duality set. -/
theorem hasFiniteDuality_iff_obsHom_finite_and_isDualitySet {σ : FinSignature} {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] [Finite P] (e : P ↪o Q) (H : FinRelStruct σ Q) :
    HasFiniteDuality e H ↔
      { G : FinRelStruct σ P | IsHomMinObs e H G }.Finite ∧
      IsDualitySet e H { G : FinRelStruct σ P | IsHomMinObs e H G } := by
  classical
  constructor
  · rintro ⟨F, hFfin, hFdual⟩
    -- Replace each `A ∈ F` by its core, bounded in size by `max_{A ∈ F} A.numVerts`.
    have hF_no : ∀ A ∈ F, ¬ Nonempty ((A.mapVal e).struct.Hom H.struct) := fun A hA ↦
      (hFdual A).mpr ⟨A, hA, ⟨RelStruct.Hom.id A.struct⟩⟩
    -- Every `G ∈ ObsHom` admits `A ∈ F` with `A → G`; by hom-minimality `G → A`, so `G` is
    -- isomorphic to `core(A)`, bounding `G.numVerts ≤ A.numVerts`!
    have hfin : { G : FinRelStruct σ P | IsHomMinObs e H G }.Finite := by
      rw [obsSet_finite_iff_bounded_numVerts]
      refine ⟨hFfin.toFinset.sup FinRelStruct.numVerts, fun G hG ↦ ?_⟩
      obtain ⟨A, hA, ⟨fAG⟩⟩ := (hFdual G).mp hG.2.1
      have hGA : Nonempty (G.struct.Hom A.struct) := by
        by_contra hnot
        exact hF_no A hA (hG.2.2 A ⟨fAG⟩ hnot)
      obtain ⟨CA, hCA_core, hACA, _, hCA_le, _⟩ := A.exists_core
      obtain ⟨iso⟩ := hG.1.iso_of_homEquiv hCA_core
        ⟨let ⟨g⟩ := hGA; let ⟨c⟩ := hACA.1; ⟨c.comp g⟩,
         let ⟨c⟩ := hACA.2; ⟨fAG.comp c⟩⟩
      have hcard : G.numVerts = CA.numVerts := by simpa using Fintype.card_congr iso.toEquiv
      exact (hcard.symm ▸ hCA_le).trans
        (Finset.le_sup (f := FinRelStruct.numVerts) (hFfin.mem_toFinset.mpr hA))
    -- Moreover, starting from any `A ∈ F`, since `F` is finite, pick `A₀ ∈ F` minimal in the
    -- homomorphism preorder among `{A ∈ F | A → G}`: its core belongs to `ObsHom`!
    have hdual : IsDualitySet e H { G : FinRelStruct σ P | IsHomMinObs e H G } := by
      intro G
      refine ⟨fun hGH ↦ ?_, fun ⟨A, hA, ⟨f⟩⟩ ⟨g⟩ ↦ hA.2.1 ⟨g.comp (f.mapVal e.toOrderHom)⟩⟩
      let S : Finset (FinRelStruct σ P) :=
        hFfin.toFinset.filter fun A ↦ Nonempty (A.struct.Hom G.struct)
      obtain ⟨A₁, hA₁, hf₁⟩ := (hFdual G).mp hGH
      have hSne : S.Nonempty := ⟨A₁, Finset.mem_filter.mpr ⟨hFfin.mem_toFinset.mpr hA₁, hf₁⟩⟩
      -- Choose `M ∈ S` minimizing `|{B ∈ S | B → M}|`.
      let deg (A : FinRelStruct σ P) : ℕ :=
        (S.filter fun B ↦ Nonempty (B.struct.Hom A.struct)).card
      obtain ⟨M, hMS, hMmin⟩ := S.exists_min_image deg hSne
      obtain ⟨hMF, ⟨fMG⟩⟩ := Finset.mem_filter.mp hMS
      have hMF' : M ∈ F := hFfin.mem_toFinset.mp hMF
      obtain ⟨CM, hCM_core, hMCM, _, _, _⟩ := M.exists_core
      refine ⟨CM, ⟨hCM_core, ?_, ?_⟩, let ⟨c⟩ := hMCM.2; ⟨fMG.comp c⟩⟩
      · rintro ⟨g⟩
        obtain ⟨c⟩ := hMCM.1
        exact hF_no M hMF' ⟨g.comp (c.mapVal e.toOrderHom)⟩
      · intro G' ⟨fG'C⟩ hnotCG'
        by_contra hG'H
        obtain ⟨B, hBF, ⟨fBG'⟩⟩ := (hFdual G').mp hG'H
        obtain ⟨cCM⟩ := hMCM.2
        have hBM : Nonempty (B.struct.Hom M.struct) := ⟨(cCM.comp fG'C).comp fBG'⟩
        have hBS : B ∈ S := Finset.mem_filter.mpr
          ⟨hFfin.mem_toFinset.mpr hBF, let ⟨h⟩ := hBM; ⟨fMG.comp h⟩⟩
        have hsub : S.filter (fun X ↦ Nonempty (X.struct.Hom B.struct)) ⊆
            S.filter (fun X ↦ Nonempty (X.struct.Hom M.struct)) := fun X hX ↦ by
          obtain ⟨hXS, ⟨fXB⟩⟩ := Finset.mem_filter.mp hX
          obtain ⟨fBM⟩ := hBM
          exact Finset.mem_filter.mpr ⟨hXS, ⟨fBM.comp fXB⟩⟩
        have hM_not_in : M ∉ S.filter (fun X ↦ Nonempty (X.struct.Hom B.struct)) := by
          intro hmem
          obtain ⟨_, ⟨fMB⟩⟩ := Finset.mem_filter.mp hmem
          exact hnotCG' ⟨fBG'.comp (fMB.comp cCM)⟩
        have hM_in : M ∈ S.filter (fun X ↦ Nonempty (X.struct.Hom M.struct)) :=
          Finset.mem_filter.mpr ⟨hMS, ⟨RelStruct.Hom.id M.struct⟩⟩
        have hlt : deg B < deg M :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun heq ↦ hM_not_in (heq.symm ▸ hM_in)⟩)
        exact lt_irrefl _ (hlt.trans_le (hMmin B hBS))
    exact ⟨hfin, hdual⟩
  · exact fun ⟨hfin, hdual⟩ ↦ ⟨_, hfin, hdual⟩

/-- `Obs_{01}^→(H)` is unconditionally a duality set for `MP^σ(H)` (`mpartition_arxiv.tex:930`). -/
theorem isDualitySet_obsHom01 {σ : FinSignature} (H : FinRelStruct σ PosetStar) :
    IsDualitySet poset01EmbedStar H (ObsHom01 H) := by
  rw [← prop_homimpliesinclusion H]
  intro G
  refine ⟨fun hGH ↦ ?_, fun ⟨A, hA, ⟨f⟩⟩ ⟨g⟩ ↦
    hA.1 ⟨g.comp (f.mapVal poset01EmbedStar.toOrderHom)⟩⟩
  obtain ⟨A, hA, _, ⟨emb⟩⟩ := exists_inclMinObs_embed poset01EmbedStar H G hGH
  exact ⟨A, hA, ⟨emb.toHom⟩⟩

/-! ### 3. Section 6.1: Equivalence of `01` and `⋆` Obstruction Finiteness (`thm:finite-O1-star`) -/

/-- **Proposition 6.8 (`prop:hommin-star-01`, `mpartition_arxiv.tex:949`)**: for every finite
signature `σ` whose symbols all have arity at least `2` and every finite `(⋆, σ)`-structure `H`,
`Obs_⋆^→(H) = lift01ToStar '' Obs_{01}^→(H)`. -/
theorem prop_hommin_star_01 {σ : FinSignature} (har : ∀ r : Fin σ.numRels, 2 ≤ σ.arity r)
    (H : FinRelStruct σ PosetStar) :
    ObsHomStar H = lift01ToStar '' ObsHom01 H := by
  ext G
  constructor
  · intro hG
    -- First show `G` has no `.star` tuple via the Hadamard blowup `G_{01} = starTo01 G`.
    have hno_star : ∀ (r : Fin σ.numRels) (t : Fin (σ.arity r) → Fin G.numVerts),
        G.struct.interp r t ≠ .star := by
      intro r t hst
      let k := hadamardExp H.numVerts
      let G01 := lift01ToStar (starTo01 σ k G)
      have hG01_to_G : Nonempty (G01.struct.Hom G.struct) := ⟨starTo01ProjHom σ k G⟩
      have hG_not_G01 : ¬ Nonempty (G.struct.Hom G01.struct) := by
        rintro ⟨f⟩
        have hrel := f.map_rel r t
        change G.struct.interp r t ≤ poset01EmbedStar _ at hrel
        rw [hst, posetStar_star_le_iff] at hrel
        exact poset01EmbedStar_ne_star _ hrel
      have hG01_H : starTo01 σ k G ∈ MP σ H := hG.2.2 G01 hG01_to_G hG_not_G01
      exact hG.2.1 ((starTo01_mem_mp_iff har H G).mp hG01_H)
    let to01 : PosetStar → Poset01
      | .zero => .zero
      | .one => .one
      | .star => .zero
    let G₀ : FinRelStruct σ Poset01 := ⟨G.numVerts, ⟨fun r t ↦ to01 (G.struct.interp r t)⟩⟩
    have hlift : lift01ToStar G₀ = G := by
      rcases G with ⟨n, s⟩
      refine FinRelStruct.ext rfl (heq_of_eq ?_)
      ext r t
      have hns := hno_star r t
      change poset01EmbedStar (to01 (s.interp r t)) = s.interp r t
      cases hv : s.interp r t
      · rfl
      · rfl
      · exact absurd hv hns
    refine ⟨G₀, ?_, hlift⟩
    rw [← hlift] at hG
    refine ⟨(RelStruct.isCore_mapVal_iff poset01EmbedStar).mp hG.1, hG.2.1,
      fun G' h1 h2 ↦ hG.2.2 (lift01ToStar G')
        ((RelStruct.hom_mapVal_iff poset01EmbedStar).mpr h1)
        (fun hc ↦ h2 ((RelStruct.hom_mapVal_iff poset01EmbedStar).mp hc))⟩
  · rintro ⟨G₀, hG₀, rfl⟩
    refine ⟨(RelStruct.isCore_mapVal_iff poset01EmbedStar).mpr hG₀.1, hG₀.2.1,
      fun G' ⟨f⟩ hnot ↦ ?_⟩
    -- Since `G' → lift01ToStar G₀`, `G'` cannot contain any `.star` tuple either!
    have hno_star : ∀ r t, G'.struct.interp r t ≠ .star := by
      intro r t hst
      have hrel := f.map_rel r t
      change G'.struct.interp r t ≤ poset01EmbedStar _ at hrel
      rw [hst, posetStar_star_le_iff] at hrel
      exact poset01EmbedStar_ne_star _ hrel
    let to01 : PosetStar → Poset01
      | .zero => .zero
      | .one => .one
      | .star => .zero
    let G'₀ : FinRelStruct σ Poset01 := ⟨G'.numVerts, ⟨fun r t ↦ to01 (G'.struct.interp r t)⟩⟩
    have hlift : lift01ToStar G'₀ = G' := by
      rcases G' with ⟨n, s⟩
      refine FinRelStruct.ext rfl (heq_of_eq ?_)
      ext r t
      have hns := hno_star r t
      change poset01EmbedStar (to01 (s.interp r t)) = s.interp r t
      cases hv : s.interp r t
      · rfl
      · rfl
      · exact absurd hv hns
    rw [← hlift] at f hnot ⊢
    exact hG₀.2.2 G'₀ ((RelStruct.hom_mapVal_iff poset01EmbedStar).mp ⟨f⟩)
      (fun hc ↦ hnot ((RelStruct.hom_mapVal_iff poset01EmbedStar).mpr hc))

/-- `Obs_⋆^→(H)` is unconditionally a duality set for `MP_⋆^σ(H)` whenever `∀ r, 2 ≤ σ.arity r`. -/
theorem isDualitySet_obsHomStar {σ : FinSignature} (har : ∀ r : Fin σ.numRels, 2 ≤ σ.arity r)
    (H : FinRelStruct σ PosetStar) :
    IsDualitySet ((RelEmbedding.refl ((· ≤ ·) : PosetStar → PosetStar →
      Prop))) H (ObsHomStar H) := by
  rw [prop_hommin_star_01 har H]
  intro G
  refine ⟨fun hGH ↦ ?_, fun ⟨_, ⟨A, hA, rfl⟩, ⟨f⟩⟩ ⟨g⟩ ↦ hA.2.1 ⟨g.comp f⟩⟩
  have h01_no : starTo01 σ (hadamardExp H.numVerts) G ∉ MP σ H :=
    (starTo01_mem_mp_iff har H G).not.mpr hGH
  obtain ⟨A, hA, ⟨f⟩⟩ := (isDualitySet_obsHom01 H _).mp h01_no
  exact ⟨lift01ToStar A, ⟨A, hA, rfl⟩,
    ⟨(starTo01ProjHom σ (hadamardExp H.numVerts) G).comp (f.mapVal poset01EmbedStar.toOrderHom)⟩⟩

/-- **Proposition 6.7 (`prop:finite-duality`, `mpartition_arxiv.tex:932`)** for `MP^σ(H)`:
`MP^σ(H)` has finite duality if and only if `Obs_{01}^→(H)` is finite. -/
theorem prop_finite_duality_01 {σ : FinSignature} (H : FinRelStruct σ PosetStar) :
    HasFiniteDuality01 H ↔ (ObsHom01 H).Finite :=
  (hasFiniteDuality_iff_obsHom_finite_and_isDualitySet poset01EmbedStar H).trans
    (and_iff_left (isDualitySet_obsHom01 H))

/-- **Proposition 6.7 (`prop:finite-duality`, `mpartition_arxiv.tex:932`)** for `MP_⋆^σ(H)` (with
`∀ r, 2 ≤ σ.arity r`): `MP_⋆^σ(H)` has finite duality if and only if `Obs_⋆^→(H)` is finite. -/
theorem prop_finite_duality_star {σ : FinSignature} (har : ∀ r : Fin σ.numRels, 2 ≤ σ.arity r)
    (H : FinRelStruct σ PosetStar) :
    HasFiniteDualityStar H ↔ (ObsHomStar H).Finite :=
  (hasFiniteDuality_iff_obsHom_finite_and_isDualitySet
    (RelEmbedding.refl ((· ≤ ·) : PosetStar → PosetStar → Prop)) H).trans
    (and_iff_left (isDualitySet_obsHomStar har H))

/-- **Proposition 6.7 (`prop:finite-duality`, `mpartition_arxiv.tex:932`)** for `MP_∅^σ(H)`: when
`Obs_∅^→(H)` is a duality set for `MP_∅^σ(H)`, `MP_∅^σ(H)` has finite duality iff `Obs_∅^→(H)` is
finite (and in general `HasFiniteDualityEmpty H ↔ (ObsHomEmpty H).Finite ∧ IsDualitySet ...`). -/
theorem prop_finite_duality_empty {σ : FinSignature} (H : FinRelStruct σ PosetEmpty)
    (hdual : IsDualitySet ((RelEmbedding.refl ((· ≤ ·) : PosetEmpty → PosetEmpty →
      Prop))) H (ObsHomEmpty H)) :
    HasFiniteDualityEmpty H ↔ (ObsHomEmpty H).Finite :=
  (hasFiniteDuality_iff_obsHom_finite_and_isDualitySet
    (RelEmbedding.refl ((· ≤ ·) : PosetEmpty → PosetEmpty → Prop)) H).trans
    (and_iff_left hdual)

/-- Inclusion `lift01ToStar '' Obs_{01}^⊂(H) ⊆ Obs_⋆^⊂(H)` (`mpartition_arxiv.tex:974`). -/
theorem image_obsIncl01_subset_obsInclStar {σ : FinSignature} (H : FinRelStruct σ PosetStar) :
    lift01ToStar '' ObsIncl01 H ⊆ ObsInclStar H := by
  rintro _ ⟨G, hG, rfl⟩
  exact ⟨hG.1, hG.2⟩

/-- **Proposition 6.9 (`mpartition_arxiv.tex:970`)**: for every signature `σ` with
`∀ r, 2 ≤ σ.arity r` and every `(⋆, σ)`-structure `H`, `Obs_⋆^⊂(H)` is finite iff `Obs_{01}^⊂(H)`
is finite. -/
theorem prop_obsInclStar_finite_iff_obsIncl01_finite {σ : FinSignature}
    (har : ∀ r : Fin σ.numRels, 2 ≤ σ.arity r) (H : FinRelStruct σ PosetStar) :
    (ObsInclStar H).Finite ↔ (ObsIncl01 H).Finite := by
  constructor
  · intro hfin
    exact Set.Finite.of_finite_image (hfin.subset (image_obsIncl01_subset_obsInclStar H))
      (subposetLift poset01EmbedStar).injective.injOn
  · intro hfin
    obtain ⟨B, hB⟩ := (obsSet_finite_iff_bounded_numVerts (ObsIncl01 H)).mp hfin
    rw [obsSet_finite_iff_bounded_numVerts]
    refine ⟨B, fun G hG ↦ ?_⟩
    let k := hadamardExp H.numVerts
    have h01_no : starTo01 σ k G ∉ MP σ H := (starTo01_mem_mp_iff har H G).not.mpr hG.1
    obtain ⟨G', hG', _, ⟨emb⟩⟩ := exists_inclMinObs_embed poset01EmbedStar H _ h01_no
    let f : (lift01ToStar G').struct.Hom G.struct :=
      (starTo01ProjHom σ k G).comp (emb.toHom.mapVal poset01EmbedStar.toOrderHom)
    have hG'no : ¬ Nonempty (((lift01ToStar G').mapVal
        (RelEmbedding.refl ((· ≤ ·) : PosetStar → PosetStar → Prop))).struct.Hom H.struct) :=
      hG'.1
    have hsurj : Surjective f := hG.surjective_of_hom hG'no f
    have hle : G.numVerts ≤ G'.numVerts := by
      have hc : Fintype.card (Fin G.numVerts) ≤ Fintype.card (Fin G'.numVerts) :=
        Fintype.card_le_of_surjective (f : Fin G'.numVerts → Fin G.numVerts) hsurj
      simpa only [Fintype.card_fin] using hc
    exact hle.trans (hB G' hG')

/-- **Theorem 6.1 (`thm:finite-O1-star`, `mpartition_arxiv.tex:839-846`)**: for every finite
signature `σ` whose symbols all have arity at least `2` and every finite `(⋆, σ)`-structure `H`, the
following four statements are equivalent:
(1) `Obs_{01}^→(H)` is finite; (2) `Obs_{01}^⊂(H)` is finite;
(3) `Obs_⋆^→(H)` is finite; (4) `Obs_⋆^⊂(H)` is finite. -/
theorem thm_finite_01_star {σ : FinSignature} (har : ∀ r : Fin σ.numRels, 2 ≤ σ.arity r)
    (H : FinRelStruct σ PosetStar) :
    [(ObsHom01 H).Finite,
     (ObsIncl01 H).Finite,
     (ObsHomStar H).Finite,
     (ObsInclStar H).Finite].TFAE := by
  have h12 : (ObsHom01 H).Finite ↔ (ObsIncl01 H).Finite := by rw [prop_homimpliesinclusion H]
  have h13 : (ObsHom01 H).Finite ↔ (ObsHomStar H).Finite := by
    rw [prop_hommin_star_01 har H]
    exact ⟨fun h ↦ h.image lift01ToStar, fun h ↦
      Set.Finite.of_finite_image h (subposetLift poset01EmbedStar).injective.injOn⟩
  have h24 : (ObsIncl01 H).Finite ↔ (ObsInclStar H).Finite :=
    (prop_obsInclStar_finite_iff_obsIncl01_finite har H).symm
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- **Source note counterexample for Theorem 6.1, Proposition 6.8, and Proposition 6.9 when `σ`
contains a unary symbol (`mpartition_arxiv.tex:839,949,970`)**: over `σ = {E^(2), U^(1)}`, there is
a nontrivial `4`-vertex `(⋆, σ)`-structure `H` satisfying Observation 2.8 such that
`Obs_{01}^→(H) = Obs_{01}^⊂(H) = ∅` (finite), yet both `Obs_⋆^⊂(H)` and `Obs_⋆^→(H)` are infinite
(containing all odd `01`-cycles equipped with `U ≡ ⋆`). -/
theorem thm_finite_01_star_mixed_arity_counterexample :
    let σ := FinSignature.ofList [2, 1]
    ∃ H : FinRelStruct σ PosetStar,
      IsNontrivialTarget H ∧
      ObsHom01 H = ∅ ∧ ObsIncl01 H = ∅ ∧
      (ObsHom01 H).Finite ∧ (ObsIncl01 H).Finite ∧
      (ObsHomStar H).Infinite ∧ (ObsInclStar H).Infinite := by
  intro σ
  let r0 : Fin σ.numRels := ⟨0, by decide⟩
  let r1 : Fin σ.numRels := ⟨1, by decide⟩
  let i0 : Fin (σ.arity r0) := ⟨0, by decide⟩
  let i1 : Fin (σ.arity r0) := ⟨1, by decide⟩
  let j0 : Fin (σ.arity r1) := ⟨0, by decide⟩
  have hr_cases : ∀ r : Fin σ.numRels, r = r0 ∨ r = r1 := fun r ↦ by
    have hr2 : r.1 < 2 := r.2
    by_cases h0 : r.1 = 0
    · exact .inl (Fin.ext h0)
    · exact .inr (Fin.ext (show r.1 = 1 by omega))
  have hi_cases : ∀ s : Fin (σ.arity r0), s = i0 ∨ s = i1 := fun s ↦ by
    have hs2 : s.1 < 2 := s.2
    by_cases h0 : s.1 = 0
    · exact .inl (Fin.ext h0)
    · exact .inr (Fin.ext (show s.1 = 1 by omega))
  have hj_eq : ∀ s : Fin (σ.arity r1), s = j0 := fun s ↦ by
    have hs1 : s.1 < 1 := s.2
    exact Fin.ext (show s.1 = 0 by omega)
  let pair0 {α : Type} (a b : α) (s : Fin (σ.arity r0)) : α := if s = i0 then a else b
  let sing1 {α : Type} (a : α) (_ : Fin (σ.arity r1)) : α := a
  have har0 : ∀ {r : Fin σ.numRels}, r = r0 → σ.arity r = 2 := fun hr ↦ by subst hr; rfl
  have har1 : ∀ {r : Fin σ.numRels}, r ≠ r0 → σ.arity r = 1 := fun {r} hr ↦ by
    rcases hr_cases r with rfl | rfl
    · exact absurd rfl hr
    · rfl
  let H : FinRelStruct σ PosetStar :=
    { numVerts := 4
      struct :=
        { interp := fun r t ↦
            if hr : r = r0 then
              let u := t ⟨0, by have := har0 hr; omega⟩
              let v := t ⟨1, by have := har0 hr; omega⟩
              if (u.1 < 2 ∧ v.1 < 2) ∧ u = v then .zero else .star
            else
              let u := t ⟨0, by have := har1 hr; omega⟩
              if u = 2 then .zero else if u = 3 then .one else .star } }
  have hHr0 : ∀ t : Fin (σ.arity r0) → Fin 4, H.struct.interp r0 t =
      if ((t i0).1 < 2 ∧ (t i1).1 < 2) ∧ t i0 = t i1 then .zero else .star := fun _ ↦ rfl
  have hHr1 : ∀ t : Fin (σ.arity r1) → Fin 4, H.struct.interp r1 t =
      if t j0 = 2 then .zero else if t j0 = 3 then .one else .star := fun _ ↦ rfl
  have hnt : IsNontrivialTarget H := by
    rintro ⟨(x : Fin 4), hx⟩
    have h0 := hx r0; rw [hHr0] at h0
    have h1 := hx r1; rw [hHr1] at h1
    by_cases hlt2 : x.1 < 2
    · rw [ite_eq_left ⟨⟨hlt2, hlt2⟩, rfl⟩] at h0; cases h0
    · by_cases hx2 : x = 2
      · rw [ite_eq_left hx2] at h1; cases h1
      · have hx3 : x = 3 := Fin.ext (by
          have hx4 : x.1 < 4 := x.2
          have hge2 : 2 ≤ x.1 := Nat.not_lt.mp hlt2
          have hne2 : x.1 ≠ 2 := fun e ↦ hx2 (Fin.ext e)
          omega)
        rw [ite_eq_right hx2, ite_eq_left hx3] at h1; cases h1
  have h01_all : ∀ G : FinRelStruct σ Poset01, G ∈ MP σ H := fun G ↦ by
    let g (v : Fin G.numVerts) : Fin 4 :=
      if G.struct.interp r1 (sing1 v) = .zero then 2 else 3
    have hg_ge2 : ∀ v, ¬ (g v).1 < 2 := fun v ↦ by dsimp only [g]; split_ifs <;> decide
    refine ⟨⟨g, fun r (t : Fin (σ.arity r) → Fin G.numVerts) ↦ ?_⟩⟩
    rcases hr_cases r with rfl | rfl
    · change poset01EmbedStar (G.struct.interp r0 t) ≤ H.struct.interp r0 (g ∘ t)
      rw [hHr0, ite_eq_right (fun hc ↦ hg_ge2 (t i0) hc.1.1)]
      exact le_top
    · change poset01EmbedStar (G.struct.interp r1 t) ≤ H.struct.interp r1 (g ∘ t)
      have ht : t = sing1 (t j0) := funext fun s ↦ by rw [hj_eq s]
      rw [hHr1, ht]
      have hg0 : (g ∘ sing1 (t j0)) j0 =
          if G.struct.interp r1 (sing1 (t j0)) = .zero then 2 else 3 := rfl
      rw [hg0]
      cases hv : G.struct.interp r1 (sing1 (t j0)) <;> decide
  have hobs01_incl : ObsIncl01 H = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun G hG ↦ hG.1 (h01_all G)
  have hobs01_hom : ObsHom01 H = ∅ := prop_homimpliesinclusion H ▸ hobs01_incl
  let adjOdd (n : ℕ) (u v : Fin n) : Bool :=
    decide ((u.1 + 1) % n = v.1 ∨ (v.1 + 1) % n = u.1)
  let oddCyc (k : ℕ) : FinRelStruct σ PosetStar :=
    { numVerts := 2 * k + 3
      struct :=
        { interp := fun r t ↦
            if hr : r = r0 then
              if adjOdd (2 * k + 3) (t ⟨0, by have := har0 hr; omega⟩)
                (t ⟨1, by have := har0 hr; omega⟩) then .one
              else .zero
            else .star } }
  have hOdd0 : ∀ (k : ℕ) (t : Fin (σ.arity r0) → Fin (2 * k + 3)),
      (oddCyc k).struct.interp r0 t =
        if adjOdd (2 * k + 3) (t i0) (t i1) then .one else .zero := fun _ _ ↦ rfl
  have hOdd1 : ∀ (k : ℕ) (t : Fin (σ.arity r1) → Fin (2 * k + 3)),
      (oddCyc k).struct.interp r1 t = .star := fun _ _ ↦ rfl
  have hhom_2col : ∀ (G : FinRelStruct σ PosetStar),
      (∀ v, G.struct.interp r1 (sing1 v) = .star) →
      (Nonempty (G.struct.Hom H.struct) ↔
        ∃ c : Fin G.numVerts → Bool, ∀ u v : Fin G.numVerts,
          (.one : PosetStar) ≤ G.struct.interp r0 (pair0 u v) → c u ≠ c v) := by
    intro G hU
    constructor
    · rintro ⟨f⟩
      have hlt2 : ∀ v, (f v).1 < 2 := by
        intro v
        have hrel := f.map_rel r1 (sing1 v)
        change G.struct.interp r1 (sing1 v) ≤ H.struct.interp r1 (f ∘ sing1 v) at hrel
        rw [hU v, hHr1] at hrel
        dsimp only [Function.comp_apply, sing1] at hrel
        have hf4 : (f v).1 < 4 := (f v).2
        have hne2 : f v ≠ 2 := fun e ↦ by rw [ite_eq_left e] at hrel; cases hrel
        have hne3 : f v ≠ 3 := fun e ↦ by rw [ite_eq_right hne2, ite_eq_left e] at hrel; cases hrel
        have hne2' : (f v).1 ≠ 2 := fun e ↦ hne2 (Fin.ext e)
        have hne3' : (f v).1 ≠ 3 := fun e ↦ hne3 (Fin.ext e)
        omega
      refine ⟨fun v ↦ decide ((f v).1 = 1), fun u v huv heq ↦ ?_⟩
      have hfuv : f u = f v := by
        have hu := hlt2 u; have hv := hlt2 v
        simp only [decide_eq_decide] at heq
        exact Fin.ext (by omega)
      have hrel := f.map_rel r0 (pair0 u v)
      have hle := huv.trans hrel
      have hHz : H.struct.interp r0 (f ∘ pair0 u v) = .zero := by
        rw [hHr0]
        have hp0 : (f ∘ pair0 u v) i0 = f u := rfl
        have hp1 : (f ∘ pair0 u v) i1 = f v := rfl
        rw [hp0, hp1]
        exact ite_eq_left ⟨⟨hlt2 u, hlt2 v⟩, hfuv⟩
      rw [hHz] at hle; cases hle
    · rintro ⟨c, hc⟩
      let g (v : Fin G.numVerts) : Fin 4 := if c v then 1 else 0
      have hg_ne2 : ∀ v, g v ≠ 2 := fun v ↦ by dsimp only [g]; cases c v <;> decide
      have hg_ne3 : ∀ v, g v ≠ 3 := fun v ↦ by dsimp only [g]; cases c v <;> decide
      refine ⟨⟨g, fun r t ↦ ?_⟩⟩
      rcases hr_cases r with rfl | rfl
      · rw [hHr0]; dsimp only [Function.comp_apply]
        split_ifs with hcond
        · rcases hcond with ⟨_, heq⟩
          have hceq : c (t i0) = c (t i1) := by
            dsimp only [g] at heq
            cases hc0 : c (t i0) <;> cases hc1 : c (t i1) <;> simp_all
          have hnot1 : ¬ (.one : PosetStar) ≤ G.struct.interp r0 (pair0 (t i0) (t i1)) :=
            fun h1 ↦ hc (t i0) (t i1) h1 hceq
          have ht : t = pair0 (t i0) (t i1) := funext fun s ↦ by
            rcases hi_cases s with rfl | rfl <;> rfl
          rw [ht]
          cases hv : G.struct.interp r0 (pair0 (t i0) (t i1))
          · exact le_rfl
          · exact absurd (hv ▸ le_rfl) hnot1
          · exact absurd (hv ▸ le_top) hnot1
        · exact le_top
      · rw [hHr1]; dsimp only [Function.comp_apply]
        rw [ite_eq_right (hg_ne2 _), ite_eq_right (hg_ne3 _)]; exact le_top
  have hodd_not_hom : ∀ k : ℕ, ¬ Nonempty ((oddCyc k).struct.Hom H.struct) := by
    intro k h
    obtain ⟨c0, hc0⟩ := (hhom_2col (oddCyc k) fun _ ↦ rfl).mp h
    let c : Fin (2 * k + 3) → Bool := c0
    have hc : ∀ u v : Fin (2 * k + 3),
        (.one : PosetStar) ≤ (oddCyc k).struct.interp r0 (pair0 u v) → c u ≠ c v := hc0
    have hstep : ∀ i : ℕ, (hi : i + 1 < 2 * k + 3) → c ⟨i + 1, hi⟩ = !c ⟨i, by omega⟩ := by
      intro i hi
      have hadj : adjOdd (2 * k + 3) ⟨i, by omega⟩ ⟨i + 1, hi⟩ = true := by
        simp [adjOdd, Nat.mod_eq_of_lt hi]
      have h1le : (.one : PosetStar) ≤
          (oddCyc k).struct.interp r0
            (pair0 (⟨i, by omega⟩ : Fin (2 * k + 3)) ⟨i + 1, hi⟩) := by
        rw [hOdd0]
        have hp : adjOdd (2 * k + 3)
            ((pair0 (⟨i, by omega⟩ : Fin (2 * k + 3)) ⟨i + 1, hi⟩) i0)
            ((pair0 (⟨i, by omega⟩ : Fin (2 * k + 3)) ⟨i + 1, hi⟩) i1) = true := hadj
        rw [hp]; simp
      have hne := hc ⟨i, by omega⟩ ⟨i + 1, hi⟩ h1le
      generalize hb1 : c ⟨i, by omega⟩ = b1
      generalize hb2 : c ⟨i + 1, hi⟩ = b2
      rw [hb1, hb2] at hne
      cases b1 <;> cases b2 <;> simp_all
    have hpar : ∀ i : ℕ, (hi : i < 2 * k + 3) → c ⟨i, hi⟩ =
        if i % 2 = 0 then c ⟨0, by omega⟩ else !c ⟨0, by omega⟩ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        rw [hstep i hi, ih (by omega)]
        by_cases hm : i % 2 = 0
        · have hne0 : (i + 1) % 2 ≠ 0 := by omega
          simp [hm, hne0]
        · have heq0 : (i + 1) % 2 = 0 := by omega
          simp [hm, heq0]
    have hlast : c ⟨2 * k + 2, by omega⟩ = c ⟨0, by omega⟩ := by
      rw [hpar (2 * k + 2) (by omega), ite_eq_left (by omega)]
    have hadj_wrap : adjOdd (2 * k + 3) ⟨2 * k + 2, by omega⟩ ⟨0, by omega⟩ = true := by
      simp [adjOdd]
    have h1wrap : (.one : PosetStar) ≤
        (oddCyc k).struct.interp r0
          (pair0 (⟨2 * k + 2, by omega⟩ : Fin (2 * k + 3)) ⟨0, Nat.succ_pos _⟩) := by
      rw [hOdd0]
      have hp : adjOdd (2 * k + 3)
          ((pair0 (⟨2 * k + 2, by omega⟩ : Fin (2 * k + 3)) ⟨0, Nat.succ_pos _⟩) i0)
          ((pair0 (⟨2 * k + 2, by omega⟩ : Fin (2 * k + 3)) ⟨0, Nat.succ_pos _⟩) i1) = true :=
        hadj_wrap
      rw [hp]; simp
    exact hc ⟨2 * k + 2, by omega⟩ ⟨0, Nat.succ_pos _⟩ h1wrap hlast
  have hodd_del : ∀ (k : ℕ) (v : Fin (2 * k + 3)),
      Nonempty (((oddCyc k).struct.deleteVertex v).Hom H.struct) := by
    intro k v
    let dist (x : Fin (2 * k + 3)) : ℕ := (x.1 + (2 * k + 3) - v.1) % (2 * k + 3)
    let c (x : {x : Fin (2 * k + 3) // x ≠ v}) : Bool := decide (dist x.1 % 2 = 1)
    let g (x : {x : Fin (2 * k + 3) // x ≠ v}) : Fin 4 := if c x then 1 else 0
    have hg_ne2 : ∀ x, g x ≠ 2 := fun x ↦ by dsimp only [g]; cases c x <;> decide
    have hg_ne3 : ∀ x, g x ≠ 3 := fun x ↦ by dsimp only [g]; cases c x <;> decide
    refine ⟨⟨g, fun r t ↦ ?_⟩⟩
    rcases hr_cases r with rfl | rfl
    · change (oddCyc k).struct.interp r0 (Subtype.val ∘ t) ≤ H.struct.interp r0 (g ∘ t)
      rw [hOdd0, hHr0]; dsimp only [Function.comp_apply]
      by_cases hcond : ((g (t i0)).1 < 2 ∧ (g (t i1)).1 < 2) ∧ g (t i0) = g (t i1)
      · rw [ite_eq_left hcond]
        rcases hcond with ⟨_, heq⟩
        have hceq : c (t i0) = c (t i1) := by
          dsimp only [g] at heq
          by_cases hb0 : c (t i0) = true <;> by_cases hb1 : c (t i1) = true <;> simp_all
        have hnad : adjOdd (2 * k + 3) (t i0).1 (t i1).1 = false := by
          apply Bool.eq_false_iff.mpr
          change ¬ decide _ = true
          rw [decide_eq_true_iff]
          have hdist_ne0 : ∀ w : {x : Fin (2 * k + 3) // x ≠ v}, dist w.1 ≠ 0 := fun w hm ↦ by
            dsimp only [dist] at hm
            have hw2 : w.1.1 < 2 * k + 3 := w.1.2
            have hv2 : v.1 < 2 * k + 3 := v.2
            have hne : w.1.1 ≠ v.1 := fun e ↦ w.2 (Fin.ext e)
            by_cases hlt : w.1.1 < v.1
            · rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
            · have heq' : w.1.1 + (2 * k + 3) - v.1 = (2 * k + 3) + (w.1.1 - v.1) := by omega
              rw [heq', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hm; omega
          have h0ne := hdist_ne0 (t i0)
          have h1ne := hdist_ne0 (t i1)
          have hsucc : ∀ a b : Fin (2 * k + 3), dist a ≠ 0 → dist b ≠ 0 →
              (a.1 + 1) % (2 * k + 3) = b.1 → dist b = dist a + 1 := by
            intro a b _ hb hab
            have hv2 : v.1 < 2 * k + 3 := v.2
            have ha2 : a.1 < 2 * k + 3 := a.2
            have hmod : (dist a + 1) % (2 * k + 3) = dist b := by
              dsimp only [dist]
              have h1 : ((a.1 + (2 * k + 3) - v.1) % (2 * k + 3) + 1) % (2 * k + 3) =
                  (a.1 + 1 + (2 * k + 3) - v.1) % (2 * k + 3) := by
                rw [Nat.mod_add_mod]; congr 1; omega
              rw [h1]
              by_cases hlast : a.1 + 1 < 2 * k + 3
              · rw [Nat.mod_eq_of_lt hlast] at hab; rw [hab]
              · have han : a.1 + 1 = 2 * k + 3 := by omega
                have hb0 : b.1 = 0 := by rw [han, Nat.mod_self] at hab; exact hab.symm
                rw [han, hb0]
                have heq' : (2 * k + 3) + (2 * k + 3) - v.1 =
                    (2 * k + 3) + (0 + (2 * k + 3) - v.1) := by omega
                rw [heq', Nat.add_mod_left]
            have hlt : dist a + 1 < 2 * k + 3 := by
              have hda : dist a < 2 * k + 3 := Nat.mod_lt _ (by omega)
              by_contra hge
              have heqn : dist a + 1 = 2 * k + 3 := by omega
              rw [heqn, Nat.mod_self] at hmod
              exact hb hmod.symm
            rw [Nat.mod_eq_of_lt hlt] at hmod
            exact hmod.symm
          rintro (h1 | h2)
          · have hd := hsucc (t i0).1 (t i1).1 h0ne h1ne h1
            simp only [c, hd, decide_eq_decide] at hceq; omega
          · have hd := hsucc (t i1).1 (t i0).1 h1ne h0ne h2
            simp only [c, hd, decide_eq_decide] at hceq; omega
        change (if adjOdd (2 * k + 3) (t i0).1 (t i1).1 = true then PosetStar.one else .zero) ≤
          .zero
        rw [hnad]; simp
      · rw [ite_eq_right hcond]; exact le_top
    · change _ ≤ H.struct.interp r1 (g ∘ t)
      rw [hHr1]; dsimp only [Function.comp_apply]
      rw [ite_eq_right (hg_ne2 _), ite_eq_right (hg_ne3 _)]; exact le_top
  have hodd_hom : ∀ k : ℕ, oddCyc k ∈ ObsHomStar H := by
    intro k
    have hincl : oddCyc k ∈ ObsInclStar H := ⟨hodd_not_hom k, hodd_del k⟩
    refine ⟨hincl.isCore, hodd_not_hom k, fun G' ⟨f⟩ hnotGG' ↦ ?_⟩
    by_contra hG'H
    by_cases hall_star : ∀ x : Fin (2 * k + 3), ∃ u : Fin G'.numVerts,
        f u = x ∧ G'.struct.interp r1 (sing1 u) = .star
    · choose s hs using hall_star
      refine hnotGG' ⟨⟨s, fun r t ↦ ?_⟩⟩
      rcases hr_cases r with rfl | rfl
      · have hrel : (G'.struct.interp r0 (s ∘ t)) ≤ (oddCyc k).struct.interp r0 (f ∘ (s ∘ t)) :=
          f.map_rel r0 (s ∘ t)
        have hcomp : f ∘ (s ∘ t) = t := funext fun i ↦ (hs (t i)).1
        rw [hcomp] at hrel
        change (oddCyc k).struct.interp r0 t ≤ G'.struct.interp r0 (s ∘ t)
        have h01 : (oddCyc k).struct.interp r0 t = .zero ∨
            (oddCyc k).struct.interp r0 t = .one := by
          rw [hOdd0]; cases adjOdd (2 * k + 3) (t i0) (t i1) <;> simp
        rcases h01 with hz | ho
        · rw [hz] at hrel ⊢
          cases hv : G'.struct.interp r0 (s ∘ t)
          · exact le_rfl
          · rw [hv] at hrel; cases hrel
          · rw [hv] at hrel; cases hrel
        · rw [ho] at hrel ⊢
          cases hv : G'.struct.interp r0 (s ∘ t)
          · rw [hv] at hrel; cases hrel
          · exact le_rfl
          · rw [hv] at hrel; cases hrel
      · have hcomp : s ∘ t = sing1 (s (t j0)) := funext fun i ↦ by rw [hj_eq i]; rfl
        change _ ≤ G'.struct.interp r1 (s ∘ t)
        rw [hcomp, (hs (t j0)).2]; exact le_top
    · push Not at hall_star
      obtain ⟨x₀, hx₀⟩ := hall_star
      obtain ⟨gdel⟩ := hodd_del k x₀
      let g (u : Fin G'.numVerts) : Fin 4 :=
        if hfu : f u = x₀ then
          if G'.struct.interp r1 (sing1 u) = .zero then 2 else 3
        else gdel ⟨f u, hfu⟩
      have hg_ge2 : ∀ u, f u = x₀ → ¬ (g u).1 < 2 := fun u hfu ↦ by
        dsimp only [g]; rw [dite_eq_left hfu]
        cases G'.struct.interp r1 (sing1 u) <;> decide
      refine hG'H ⟨⟨g, fun r (t : Fin (σ.arity r) → Fin G'.numVerts) ↦ ?_⟩⟩
      rcases hr_cases r with rfl | rfl
      · change G'.struct.interp r0 t ≤ H.struct.interp r0 (g ∘ t)
        by_cases h0 : f (t i0) = x₀
        · rw [hHr0, ite_eq_right (fun hc ↦ hg_ge2 (t i0) h0 hc.1.1)]; exact le_top
        · by_cases h1 : f (t i1) = x₀
          · rw [hHr0, ite_eq_right (fun hc ↦ hg_ge2 (t i1) h1 hc.1.2)]; exact le_top
          · have hrel1 := f.map_rel r0 t
            let td : Fin (σ.arity r0) → {x : Fin (2 * k + 3) // x ≠ x₀} :=
              pair0 ⟨f (t i0), h0⟩ ⟨f (t i1), h1⟩
            have hsub : Subtype.val ∘ td = f ∘ t := funext fun i ↦ by
              rcases hi_cases i with rfl | rfl <;> rfl
            have hrel2 : (oddCyc k).struct.interp r0 (Subtype.val ∘ td) ≤
                H.struct.interp r0 (gdel ∘ td) := gdel.map_rel r0 td
            rw [hsub] at hrel2
            have hgtd : g ∘ t = gdel ∘ td := funext fun i ↦ by
              rcases hi_cases i with rfl | rfl
              · exact dite_eq_right h0
              · exact dite_eq_right h1
            rw [hgtd]; exact hrel1.trans hrel2
      · let t0 : Fin G'.numVerts := t j0
        have ht : t = sing1 t0 := funext fun i ↦ by rw [hj_eq i]
        change G'.struct.interp r1 t ≤ H.struct.interp r1 (g ∘ t)
        by_cases h0 : f t0 = x₀
        · have hns := hx₀ t0 h0
          rw [ht, hHr1]
          have hg0 : (g ∘ sing1 t0) j0 =
              if G'.struct.interp r1 (sing1 t0) = .zero then 2 else 3 := by
            dsimp only [Function.comp_apply, sing1, g]; exact dite_eq_left h0
          rw [hg0]
          cases hv : G'.struct.interp r1 (sing1 t0)
          · decide
          · decide
          · exact absurd hv hns
        · let ud : Fin (σ.arity r1) → {x : Fin (2 * k + 3) // x ≠ x₀} := sing1 ⟨f t0, h0⟩
          have hrel2 : (oddCyc k).struct.interp r1 (Subtype.val ∘ ud) ≤
              H.struct.interp r1 (gdel ∘ ud) := gdel.map_rel r1 ud
          rw [hOdd1, posetStar_star_le_iff] at hrel2
          have harg : g ∘ t = gdel ∘ ud := funext fun i ↦ by
            rw [hj_eq i]; exact dite_eq_right h0
          rw [harg, hrel2]; exact le_top
  have hodd_inj : Injective oddCyc := fun k₁ k₂ h ↦ by
    have := congrArg FinRelStruct.numVerts h; dsimp [oddCyc] at this; omega
  have hinf_hom : (ObsHomStar H).Infinite :=
    (Set.infinite_range_of_injective hodd_inj).mono (Set.range_subset_iff.mpr hodd_hom)
  refine ⟨H, hnt, hobs01_hom, hobs01_incl, by simp [hobs01_hom], by simp [hobs01_incl],
    hinf_hom, hinf_hom.mono fun _ ↦ obs_hom_min_inc_min⟩

end Papers.arxiv_2107_13809
