module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich, Martin
   Schirneck, "The Complexity of Dependency Detection and Discovery in Relational Databases",
   arXiv:2103.13331v1, https://arxiv.org/abs/2103.13331v1, DOI:
   https://doi.org/10.1016/j.tcs.2021.11.020. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13331.INDDetection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

/-!
# Discovery of Maximal Inclusion Dependencies (§4.4, Lemma 14, Theorem 4)

This module formalizes Section 4.4, **Lemma 14** (`lem:enum_ind_transversal_hard`), and
**Theorem 4** (`thm:enum_ind`) of Bläsius, Friedrich, and Schirneck (`arXiv:2103.13331`):

- `EnumWANS ≤_pars EnumINDIdentity` (`enumWANS_parsimonious_enumINDIdentity`),
  `EnumINDIdentity ≤_pars EnumIND` (`enumINDIdentity_parsimonious_enumIND`), and
  `EnumIND ≤_pars EnumWANS` (`enumIND_parsimonious_enumWANS`), establishing full unconditional
  parsimonious equivalences `EnumIND ≡_pars EnumWANS`, `EnumINDIdentity ≡_pars EnumWANS`, and
  `EnumINDIdentity ≡_pars EnumIND`.
- **Lemma 14 (`lem_enum_ind_transversal_hard`)**: `EnumAntimonotoneCNF ≡_pars TransHyp` via
  variable-set complementation `A ↦ V \ A`, and `TransHyp ≤_pars EnumWANS`.
- **Theorem 4 (`thm_enum_ind`)**: unconditional parsimonious equivalences among `EnumIND`,
  `EnumINDIdentity`, and `EnumWANS`, together with `TransHyp`-hardness of all three problems.
-/

public section

open PaperLib PaperLib.Complexity PaperLib.ParameterizedComplexity
open Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2103_13331

/-! ### Cycle of parsimonious reductions: `EnumWANS → EnumINDIdentity → EnumIND → EnumWANS` -/

/-- `EnumINDIdentity (wa3nsToSameSchemaDBPair F)` equals `EnumWANS F` for every `F`. -/
theorem enumINDIdentity_wa3nsToSameSchemaDBPair (F : WA3NSFormula) :
    EnumINDIdentity (wa3nsToSameSchemaDBPair F) = EnumWANS F := by
  have hind := (indicator_wa3nsToSameSchemaDBPair F).2
  ext A
  rw [mem_EnumINDIdentity_iff, mem_EnumWANS_iff]
  simp only [SameSchemaDBPair.isMaximalINDIdentity_iff, WA3NSFormula.isMaximalSatisfying_iff,
    Maximal, ← SameSchemaDBPair.indicator_eq_true_iff, ← WA3NSFormula.indicator_eq_true_iff, hind]

/-- **`EnumWANS ≤_pars EnumINDIdentity`** (Lemmas 12–13 lifted to enumeration). -/
theorem enumWANS_parsimonious_enumINDIdentity :
    EnumParsimoniousReducible encWA3NSFormula encFinsetNat
      encSameSchemaDBPair encFinsetNat EnumWANS EnumINDIdentity := by
  refine ⟨wa3nsToSameSchemaDBPair, Prod.snd, computableInPolyTime_wa3nsToSameSchemaDBPair,
    ComputableInPolyTime.snd _ _, fun F => ?_⟩
  rw [enumINDIdentity_wa3nsToSameSchemaDBPair F]
  exact Set.bijOn_id _

/-- **`EnumINDIdentity ≤_pars EnumIND`** (Lemma 10 lifted to enumeration). -/
theorem enumINDIdentity_parsimonious_enumIND :
    EnumParsimoniousReducible encSameSchemaDBPair encFinsetNat
      encGeneralDBPair encFinsetPairNat EnumINDIdentity EnumIND := by
  let g : SameSchemaDBPair × Finset (ℕ × ℕ) → Finset ℕ := fun p =>
    ((p.2.sort lexNatPair).map Prod.fst).toFinset
  have hg_eq : ∀ P G, g (P, G) = G.image Prod.fst := by
    intro P G
    ext a
    simp [g, Finset.mem_sort]
  have hg : ComputableInPolyTime g
      (encPair encSameSchemaDBPair encFinsetPairNat) encFinsetNat := by
    refine computableInPolyTime_toFinsetNat ?_
    have hsort := computableInPolyTime_finsetPairNat_sort.comp
      (ComputableInPolyTime.snd encSameSchemaDBPair encFinsetPairNat)
    exact hsort.mapWithInput (by fun_prop)
  refine ⟨indIdentityToGeneralPair, g, computableInPolyTime_indIdentityToGeneralPair, hg,
    fun P => ?_⟩
  have hmax_iff : ∀ G : Finset (ℕ × ℕ),
      G ∈ EnumIND (indIdentityToGeneralPair P) ↔
        ∃ X ∈ EnumINDIdentity P, G = X.image (fun a => (a, a)) := by
    intro G
    rw [mem_EnumIND_iff]
    simp only [GeneralDBPair.isMaximalINDGraph_iff, Maximal,
      isINDGraph_indIdentityToGeneralPair_iff]
    constructor
    · rintro ⟨⟨X, hX, rfl⟩, hmax⟩
      refine ⟨X, (mem_EnumINDIdentity_iff P X).2 ⟨hX, fun Y hY hXY => ?_⟩, rfl⟩
      have hsub_img : (X.image fun a => (a, a)) ⊆ (Y.image fun a => (a, a)) :=
        Finset.image_subset_image hXY
      have hsup := hmax ⟨Y, hY, rfl⟩ hsub_img
      intro a haY
      obtain ⟨b, hbX, heq⟩ := Finset.mem_image.1 (hsup (Finset.mem_image_of_mem _ haY))
      exact (Prod.mk.inj heq).1 ▸ hbX
    · rintro ⟨X, hXmem, rfl⟩
      obtain ⟨hX, hXmax⟩ := (mem_EnumINDIdentity_iff P X).1 hXmem
      refine ⟨⟨X, hX, rfl⟩, ?_⟩
      rintro _ ⟨Y, hY, rfl⟩ hsub_img
      refine Finset.image_subset_image (hXmax hY fun a haX => ?_)
      obtain ⟨b, hbY, heq⟩ := Finset.mem_image.1 (hsub_img (Finset.mem_image_of_mem _ haX))
      exact (Prod.mk.inj heq).1 ▸ hbY
  have hfst_diag : ∀ X : Finset ℕ, (X.image fun a => (a, a)).image Prod.fst = X := by
    intro X; ext a; simp
  refine ⟨?_, ?_, ?_⟩
  · intro G hG
    obtain ⟨X, hX, rfl⟩ := (hmax_iff G).1 (Finset.mem_coe.1 hG)
    rw [Finset.mem_coe]
    simp only [hg_eq, hfst_diag]
    exact hX
  · intro G₁ hG₁ G₂ hG₂ heq
    obtain ⟨X₁, -, rfl⟩ := (hmax_iff G₁).1 (Finset.mem_coe.1 hG₁)
    obtain ⟨X₂, -, rfl⟩ := (hmax_iff G₂).1 (Finset.mem_coe.1 hG₂)
    simp only [hg_eq, hfst_diag] at heq
    subst heq; rfl
  · intro X hX
    refine ⟨X.image fun a => (a, a), Finset.mem_coe.2 ((hmax_iff _).2 ⟨X, Finset.mem_coe.1 hX,
      rfl⟩),
      ?_⟩
    simp only [hg_eq, hfst_diag]

/-- **`EnumIND ≤_pars EnumWANS`** (Lemma 11 lifted to enumeration). -/
theorem enumIND_parsimonious_enumWANS :
    EnumParsimoniousReducible encGeneralDBPair encFinsetPairNat
      encWA3NSFormula encFinsetNat EnumIND EnumWANS := by
  let g : GeneralDBPair × Finset ℕ → Finset (ℕ × ℕ) := fun p =>
    let R := p.1.leftDB.distinctAttrs
    let S := p.1.rightDB.distinctAttrs
    let nR := R.length
    let nS := S.length
    let Asort := p.2.sort (· ≤ ·)
    ((List.range nR).flatMap fun i =>
      ((List.range nS).filter fun j =>
        decide (i * nS + j ∈ Asort)).map fun j =>
          (R.getD i 0, S.getD j 0)).toFinset
  have hg_eq : ∀ P A, A ⊆ (indToWA3NSFormula P).varSet → g (P, A) = decodeINDVars P A := by
    intro P A hA
    set R := P.leftDB.distinctAttrs
    set S := P.rightDB.distinctAttrs
    set nR := R.length
    set nS := S.length
    have hnS_pos : 0 < nS := by
      obtain ⟨b, hb⟩ := P.rightDB.schema_nonempty
      exact List.length_pos_of_mem (RelDatabase.mem_schema.1 hb)
    ext pair
    simp only [g, mem_decodeINDVars_iff, List.mem_toFinset, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_sort]
    constructor
    · rintro ⟨i, hi, j, ⟨hj, hvA⟩, hpair⟩
      refine ⟨i * nS + j, hvA, ?_⟩
      have hdiv : (i * nS + j) / nS = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnS_pos, Nat.div_eq_of_lt hj, zero_add]
      have hmod : (i * nS + j) % nS = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      rwa [hdiv, hmod]
    · rintro ⟨v, hvA, hpair⟩
      have hv_lt : v < nR * nS := (mem_indToWA3NSFormula_varSet_iff P v).1 (hA hvA)
      have hi : v / nS < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hj : v % nS < nS := Nat.mod_lt _ hnS_pos
      have hmul : (v / nS) * nS + v % nS = v := by rw [mul_comm, Nat.div_add_mod]
      exact ⟨v / nS, hi, v % nS, ⟨hj, hmul.symm ▸ hvA⟩, hpair⟩
  have hg : ComputableInPolyTime g
      (encPair encGeneralDBPair encFinsetNat) encFinsetPairNat := by
    let encP := encPair encGeneralDBPair encFinsetNat
    let encQ := encPair encP encUnary
    let encZ := encPair encQ encUnary
    refine computableInPolyTime_toFinsetPairNat ?_
    have hL : ComputableInPolyTime (fun p : GeneralDBPair × Finset ℕ => p.1.leftDB)
        encP encRelDatabase :=
      (by fun_prop : ComputableInPolyTime GeneralDBPair.leftDB encGeneralDBPair encRelDatabase).comp
        (ComputableInPolyTime.fst encGeneralDBPair encFinsetNat)
    have hR_db : ComputableInPolyTime (fun p : GeneralDBPair × Finset ℕ => p.1.rightDB)
        encP encRelDatabase :=
      (by fun_prop :
        ComputableInPolyTime GeneralDBPair.rightDB encGeneralDBPair encRelDatabase).comp
          (ComputableInPolyTime.fst encGeneralDBPair encFinsetNat)
    have hR := RelDatabase.computableInPolyTime_distinctAttrs.comp hL
    have hS := RelDatabase.computableInPolyTime_distinctAttrs.comp hR_db
    have hnR : ComputableInPolyTime
        (fun p : GeneralDBPair × Finset ℕ => p.1.leftDB.distinctAttrs.length) encP encUnary :=
      (by fun_prop : ComputableInPolyTime List.length (encList encNat) encUnary).comp hR
    have hnS : ComputableInPolyTime
        (fun p : GeneralDBPair × Finset ℕ => p.1.rightDB.distinctAttrs.length) encP encUnary :=
      (by fun_prop : ComputableInPolyTime List.length (encList encNat) encUnary).comp hS
    have hsort := computableInPolyTime_finsetNat_sort.comp
      (ComputableInPolyTime.snd encGeneralDBPair encFinsetNat)
    refine (ComputableInPolyTime.range.comp hnR).flatMapWithInput ?_
    have hq_p : ComputableInPolyTime (fun q : (GeneralDBPair × Finset ℕ) × ℕ => q.1)
        encQ encP :=
      ComputableInPolyTime.fst encP encUnary
    have hz_p : ComputableInPolyTime (fun z : ((GeneralDBPair × Finset ℕ) × ℕ) × ℕ => z.1.1)
        encZ encP :=
      hq_p.comp (ComputableInPolyTime.fst encQ encUnary)
    have hz_i : ComputableInPolyTime (fun z : ((GeneralDBPair × Finset ℕ) × ℕ) × ℕ => z.1.2)
        encZ encUnary :=
      (ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst encQ encUnary)
    have hz_j : ComputableInPolyTime (fun z : ((GeneralDBPair × Finset ℕ) × ℕ) × ℕ => z.2)
        encZ encUnary :=
      ComputableInPolyTime.snd encQ encUnary
    refine (ComputableInPolyTime.filterWithInput
      ((ComputableInPolyTime.range.comp hnS).comp hq_p) ?_).mapWithInput ?_
    · have hidx_u : ComputableInPolyTime
          (fun z : ((GeneralDBPair × Finset ℕ) × ℕ) × ℕ =>
            z.1.2 * z.1.1.1.rightDB.distinctAttrs.length + z.2)
          encZ encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' hz_i (hnS.comp hz_p)) hz_j
      exact ComputableInPolyTime.decide_mem (hsort.comp hz_p)
        (ComputableInPolyTime.unary_to_binary.comp hidx_u)
    · exact (ComputableInPolyTime.listGetDWithInput (hR.comp hz_p) hz_i 0).prod
        (ComputableInPolyTime.listGetDWithInput (hS.comp hz_p) hz_j 0)
  refine ⟨indToWA3NSFormula, g, computableInPolyTime_indToWA3NSFormula, hg, fun P => ?_⟩
  obtain ⟨hp1, hp2, henc_dec⟩ := satisfies_indToWA3NSFormula_iff P
  have hdec_mono : ∀ {A₁ A₂ : Finset ℕ}, A₁ ⊆ A₂ → decodeINDVars P A₁ ⊆ decodeINDVars P A₂ :=
    fun h => Finset.image_subset_image h
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_coe, mem_EnumWANS_iff] at hA
    obtain ⟨hsatA, hmaxA⟩ := hA
    obtain ⟨hAV, hG, -⟩ := (hp1 A).1 hsatA
    rw [Finset.mem_coe]
    simp only [hg_eq P A hAV, mem_EnumIND_iff]
    refine ⟨hG, fun G' hG' hsub => ?_⟩
    obtain ⟨hsat', hdec', -⟩ := hp2 G' hG'
    have hAB : A ⊆ encodeINDGraph P G' := by
      rw [← henc_dec A hAV]
      exact encodeINDGraph_mono P hsub
    have hBA := hmaxA hsat' hAB
    rw [← hdec']
    exact hdec_mono hBA
  · intro A₁ hA₁ A₂ hA₂ heq
    rw [Finset.mem_coe, mem_EnumWANS_iff] at hA₁ hA₂
    have hAV₁ := ((hp1 A₁).1 hA₁.prop).1
    have hAV₂ := ((hp1 A₂).1 hA₂.prop).1
    simp only [hg_eq P A₁ hAV₁, hg_eq P A₂ hAV₂] at heq
    rw [← henc_dec A₁ hAV₁, ← henc_dec A₂ hAV₂, heq]
  · intro G hG
    rw [Finset.mem_coe, mem_EnumIND_iff] at hG
    obtain ⟨hG_ind, hmaxG⟩ := hG
    obtain ⟨hsat_enc, hdec_enc, -⟩ := hp2 G hG_ind
    have hencV := ((hp1 (encodeINDGraph P G)).1 hsat_enc).1
    refine ⟨encodeINDGraph P G, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_EnumWANS_iff]
      refine ⟨hsat_enc, fun A' hA' hsub => ?_⟩
      obtain ⟨hA'V, hG', -⟩ := (hp1 A').1 hA'
      have hGG' : G ⊆ decodeINDVars P A' := by
        rw [← hdec_enc]
        exact hdec_mono hsub
      have hG'G := hmaxG hG' hGG'
      rw [← henc_dec A' hA'V]
      exact encodeINDGraph_mono P hG'G
    · simp only [hg_eq P (encodeINDGraph P G) hencV, hdec_enc]

/-- **`EnumIND ≡_pars EnumWANS`** unconditionally. -/
theorem enumIND_equiv_enumWANS :
    EnumParsimoniousEquiv encGeneralDBPair encFinsetPairNat
      encWA3NSFormula encFinsetNat EnumIND EnumWANS :=
  ⟨enumIND_parsimonious_enumWANS,
    enumWANS_parsimonious_enumINDIdentity.trans enumINDIdentity_parsimonious_enumIND⟩

/-- **`EnumINDIdentity ≡_pars EnumWANS`** unconditionally. -/
theorem enumINDIdentity_equiv_enumWANS :
    EnumParsimoniousEquiv encSameSchemaDBPair encFinsetNat
      encWA3NSFormula encFinsetNat EnumINDIdentity EnumWANS :=
  ⟨enumINDIdentity_parsimonious_enumIND.trans enumIND_parsimonious_enumWANS,
    enumWANS_parsimonious_enumINDIdentity⟩

/-- **`EnumINDIdentity ≡_pars EnumIND`** unconditionally. -/
theorem enumINDIdentity_equiv_enumIND :
    EnumParsimoniousEquiv encSameSchemaDBPair encFinsetNat
      encGeneralDBPair encFinsetPairNat EnumINDIdentity EnumIND :=
  enumINDIdentity_equiv_enumWANS.trans enumIND_equiv_enumWANS.symm

/-! ### Lemma 14 (`lem:enum_ind_transversal_hard`) and Theorem 4 (`thm:enum_ind`) -/

/-- Map an antimonotone CNF formula `F` to the hypergraph `(var(F), cleanClauses(F))` of Lemma 14.
-/
def antimonotoneCNFToHypergraph (F : AntimonotoneCNFFormula) : FinHypergraph where
  headVertex := F.headVar
  tailVertices := F.tailVars
  rawEdges := F.cleanClauses

/-- Map a hypergraph `H` to the antimonotone CNF formula `⋀_{E ∈ E(H)} ⋁_{v ∈ E} ¬x_v` of
Lemma 14. -/
def hypergraphToAntimonotoneCNF (H : FinHypergraph) : AntimonotoneCNFFormula where
  headVar := H.headVertex
  tailVars := H.tailVertices
  clauses := H.edgeList

private theorem satisfies_antimonotoneCNF_iff_compl_isHittingSet
    (F : AntimonotoneCNFFormula) {A : Finset ℕ} (hAV : A ⊆ F.varSet) :
    F.Satisfies A ↔ (antimonotoneCNFToHypergraph F).IsHittingSet (F.varSet \ A) := by
  have hd : (antimonotoneCNFToHypergraph F).distinctVertices = F.distinctVars := rfl
  have hv : (antimonotoneCNFToHypergraph F).vertexSet = F.varSet := rfl
  have hmem_v : ∀ {C v}, C ∈ F.cleanClauses → v ∈ C → v ∈ F.distinctVars := fun hC hvC => by
    obtain ⟨_, -, rfl⟩ := AntimonotoneCNFFormula.mem_cleanClauses_iff.1 hC
    exact of_decide_eq_true (List.mem_filter.1 hvC).2
  have hedge_list : (antimonotoneCNFToHypergraph F).edgeList = F.cleanClauses :=
    FinHypergraph.edgeList_eq_rawEdges fun C hC v hvC => hd ▸ hmem_v hC hvC
  simp only [AntimonotoneCNFFormula.satisfies_iff, FinHypergraph.isHittingSet_iff, hAV, hv,
    Finset.sdiff_subset, true_and, FinHypergraph.mem_edgeFinsets_iff, hedge_list]
  constructor
  · rintro h E ⟨C, hC, rfl⟩
    obtain ⟨v, hvC, hvnotA⟩ := h C hC
    exact ⟨v, Finset.mem_inter.2 ⟨Finset.mem_sdiff.2
      ⟨AntimonotoneCNFFormula.mem_varSet.2 (hmem_v hC hvC), hvnotA⟩, List.mem_toFinset.2 hvC⟩⟩
  · intro h C hC
    obtain ⟨v, hv⟩ := h C.toFinset ⟨C, hC, rfl⟩
    rw [Finset.mem_inter, Finset.mem_sdiff, List.mem_toFinset] at hv
    exact ⟨v, hv.2, hv.1.2⟩

private theorem satisfies_hypergraphToAntimonotoneCNF_iff
    (H : FinHypergraph) {A : Finset ℕ} (hAV : A ⊆ H.vertexSet) :
    (hypergraphToAntimonotoneCNF H).Satisfies A ↔ H.IsHittingSet (H.vertexSet \ A) := by
  have hd : (hypergraphToAntimonotoneCNF H).distinctVars = H.distinctVertices := rfl
  have hv : (hypergraphToAntimonotoneCNF H).varSet = H.vertexSet := rfl
  have hmem_v : ∀ {e v}, e ∈ H.edgeList → v ∈ e → v ∈ H.distinctVertices := fun he hve => by
    obtain ⟨_, -, rfl⟩ := FinHypergraph.mem_edgeList_iff.1 he
    exact of_decide_eq_true (List.mem_filter.1 hve).2
  have hclean : (hypergraphToAntimonotoneCNF H).cleanClauses = H.edgeList :=
    AntimonotoneCNFFormula.cleanClauses_eq_clauses fun e he v hve => hd ▸ hmem_v he hve
  simp only [AntimonotoneCNFFormula.satisfies_iff, FinHypergraph.isHittingSet_iff, hv, hclean, hAV,
    Finset.sdiff_subset, true_and, FinHypergraph.mem_edgeFinsets_iff]
  constructor
  · rintro h E ⟨e, he, rfl⟩
    obtain ⟨v, hve, hvnotA⟩ := h e he
    exact ⟨v, Finset.mem_inter.2 ⟨Finset.mem_sdiff.2
      ⟨FinHypergraph.mem_vertexSet.2 (hmem_v he hve), hvnotA⟩, List.mem_toFinset.2 hve⟩⟩
  · intro h e he
    obtain ⟨v, hv_inter⟩ := h e.toFinset ⟨e, he, rfl⟩
    rw [Finset.mem_inter, Finset.mem_sdiff, List.mem_toFinset] at hv_inter
    exact ⟨v, hv_inter.2, hv_inter.1.2⟩

/-- **`EnumAntimonotoneCNF ≡_pars TransHyp`** unconditionally (first part of Lemma 14). -/
theorem enumAntimonotoneCNF_equiv_transHyp :
    EnumParsimoniousEquiv encAntimonotoneCNFFormula encFinsetNat
      encFinHypergraph encFinsetNat EnumAntimonotoneCNF TransHyp := by
  constructor
  · -- `EnumAntimonotoneCNF ≤_pars TransHyp`
    have hf : ComputableInPolyTime antimonotoneCNFToHypergraph
        encAntimonotoneCNFFormula encFinHypergraph := by
      open scoped AntimonotoneCNFFormula FinHypergraph in
      have hc := AntimonotoneCNFFormula.computableInPolyTime_cleanClauses
      unfold antimonotoneCNFToHypergraph
      exact encFinHypergraph_mk_polyTime (by fun_prop) (by fun_prop) hc
    let g : AntimonotoneCNFFormula × Finset ℕ → Finset ℕ := fun p =>
      (p.1.distinctVars.filter fun v => !decide (v ∈ p.2.sort (· ≤ ·))).toFinset
    have hg_eq : ∀ F T, g (F, T) = F.varSet \ T := by
      intro F T
      ext v
      simp [g, AntimonotoneCNFFormula.mem_varSet, Finset.mem_sdiff, Finset.mem_sort]
    have hg : ComputableInPolyTime g
        (encPair encAntimonotoneCNFFormula encFinsetNat) encFinsetNat := by
      let encP := encPair encAntimonotoneCNFFormula encFinsetNat
      refine computableInPolyTime_toFinsetNat ?_
      have hV := AntimonotoneCNFFormula.computableInPolyTime_distinctVars.comp
        (ComputableInPolyTime.fst encAntimonotoneCNFFormula encFinsetNat)
      have hsort := computableInPolyTime_finsetNat_sort.comp
        (ComputableInPolyTime.snd encAntimonotoneCNFFormula encFinsetNat)
      refine hV.filterWithInput ?_
      have hmem := ComputableInPolyTime.decide_mem
        (hsort.comp (ComputableInPolyTime.fst encP encNat))
        (ComputableInPolyTime.snd encP encNat)
      exact (by fun_prop : ComputableInPolyTime Bool.not encBool encBool).comp hmem
    refine ⟨antimonotoneCNFToHypergraph, g, hf, hg, fun F => ⟨?_, ?_, ?_⟩⟩
    · intro T hT
      rw [Finset.mem_coe, mem_TransHyp_iff] at hT
      have hTV : T ⊆ F.varSet := hT.prop.1
      have hcompl_T : F.varSet \ (F.varSet \ T) = T := Finset.sdiff_sdiff_eq_self hTV
      rw [Finset.mem_coe]
      simp only [hg_eq, mem_EnumAntimonotoneCNF_iff]
      refine ⟨(satisfies_antimonotoneCNF_iff_compl_isHittingSet F Finset.sdiff_subset).2
        (by rw [hcompl_T]; exact hT.prop), fun B hB hsub => ?_⟩
      have hBV : B ⊆ F.varSet := hB.1
      have hhitB := (satisfies_antimonotoneCNF_iff_compl_isHittingSet F hBV).1 hB
      have hsdiff_sub : F.varSet \ B ⊆ T := by
        rw [← hcompl_T]
        exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub
      have hT_sub : T ⊆ F.varSet \ B := hT.2 hhitB hsdiff_sub
      have hTB_eq : F.varSet \ B = T := Finset.Subset.antisymm hsdiff_sub hT_sub
      rw [← hTB_eq, Finset.sdiff_sdiff_eq_self hBV]
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_coe, mem_TransHyp_iff] at hT₁ hT₂
      have h1 : T₁ ⊆ F.varSet := hT₁.prop.1
      have h2 : T₂ ⊆ F.varSet := hT₂.prop.1
      simp only [hg_eq] at heq
      have := congrArg (F.varSet \ ·) heq
      rwa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] at this
    · intro A hA
      rw [Finset.mem_coe, mem_EnumAntimonotoneCNF_iff] at hA
      have hAV : A ⊆ F.varSet := hA.prop.1
      refine ⟨F.varSet \ A, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_TransHyp_iff]
        refine ⟨(satisfies_antimonotoneCNF_iff_compl_isHittingSet F hAV).1 hA.prop,
          fun S hS hsub => ?_⟩
        have hSV : S ⊆ F.varSet := hS.1
        have hcompl_S : F.varSet \ (F.varSet \ S) = S := Finset.sdiff_sdiff_eq_self hSV
        have hsatS := (satisfies_antimonotoneCNF_iff_compl_isHittingSet F
          Finset.sdiff_subset).2 (by rw [hcompl_S]; exact hS)
        have hA_sub : A ⊆ F.varSet \ S := by
          rw [← Finset.sdiff_sdiff_eq_self hAV]
          exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub
        have hmax := hA.2 hsatS hA_sub
        rw [← hcompl_S]
        exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hmax
      · simp only [hg_eq, Finset.sdiff_sdiff_eq_self hAV]
  · -- `TransHyp ≤_pars EnumAntimonotoneCNF`
    have hf : ComputableInPolyTime hypergraphToAntimonotoneCNF
        encFinHypergraph encAntimonotoneCNFFormula := by
      open scoped FinHypergraph AntimonotoneCNFFormula in
      have hE := FinHypergraph.computableInPolyTime_edgeList
      unfold hypergraphToAntimonotoneCNF
      exact encAntimonotoneCNFFormula_mk_polyTime (by fun_prop) (by fun_prop) hE
    let g : FinHypergraph × Finset ℕ → Finset ℕ := fun p =>
      (p.1.distinctVertices.filter fun v => !decide (v ∈ p.2.sort (· ≤ ·))).toFinset
    have hg_eq : ∀ H A, g (H, A) = H.vertexSet \ A := by
      intro H A
      ext v
      simp [g, FinHypergraph.mem_vertexSet, Finset.mem_sdiff, Finset.mem_sort]
    have hg : ComputableInPolyTime g
        (encPair encFinHypergraph encFinsetNat) encFinsetNat := by
      let encP := encPair encFinHypergraph encFinsetNat
      refine computableInPolyTime_toFinsetNat ?_
      have hV := FinHypergraph.computableInPolyTime_distinctVertices.comp
        (ComputableInPolyTime.fst encFinHypergraph encFinsetNat)
      have hsort := computableInPolyTime_finsetNat_sort.comp
        (ComputableInPolyTime.snd encFinHypergraph encFinsetNat)
      refine hV.filterWithInput ?_
      have hmem := ComputableInPolyTime.decide_mem
        (hsort.comp (ComputableInPolyTime.fst encP encNat))
        (ComputableInPolyTime.snd encP encNat)
      exact (by fun_prop : ComputableInPolyTime Bool.not encBool encBool).comp hmem
    refine ⟨hypergraphToAntimonotoneCNF, g, hf, hg, fun H => ⟨?_, ?_, ?_⟩⟩
    · intro A hA
      rw [Finset.mem_coe, mem_EnumAntimonotoneCNF_iff] at hA
      have hAV : A ⊆ H.vertexSet := hA.prop.1
      rw [Finset.mem_coe]
      simp only [hg_eq, mem_TransHyp_iff]
      refine ⟨(satisfies_hypergraphToAntimonotoneCNF_iff H hAV).1 hA.prop, fun S hS hsub => ?_⟩
      have hSV : S ⊆ H.vertexSet := hS.1
      have hcompl_S : H.vertexSet \ (H.vertexSet \ S) = S := Finset.sdiff_sdiff_eq_self hSV
      have hsatS := (satisfies_hypergraphToAntimonotoneCNF_iff H Finset.sdiff_subset).2
        (by rw [hcompl_S]; exact hS)
      have hA_sub : A ⊆ H.vertexSet \ S := by
        rw [← Finset.sdiff_sdiff_eq_self hAV]
        exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub
      have hmax := hA.2 hsatS hA_sub
      rw [← hcompl_S]
      exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hmax
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_coe, mem_EnumAntimonotoneCNF_iff] at hA₁ hA₂
      have h1 : A₁ ⊆ H.vertexSet := hA₁.prop.1
      have h2 : A₂ ⊆ H.vertexSet := hA₂.prop.1
      simp only [hg_eq] at heq
      have := congrArg (H.vertexSet \ ·) heq
      rwa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] at this
    · intro T hT
      rw [Finset.mem_coe, mem_TransHyp_iff] at hT
      have hTV : T ⊆ H.vertexSet := hT.prop.1
      have hcompl_T : H.vertexSet \ (H.vertexSet \ T) = T := Finset.sdiff_sdiff_eq_self hTV
      refine ⟨H.vertexSet \ T, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_EnumAntimonotoneCNF_iff]
        refine ⟨(satisfies_hypergraphToAntimonotoneCNF_iff H Finset.sdiff_subset).2
          (by rw [hcompl_T]; exact hT.prop), fun B hB hsub => ?_⟩
        have hBV : B ⊆ H.vertexSet := hB.1
        have hhitB := (satisfies_hypergraphToAntimonotoneCNF_iff H hBV).1 hB
        have hsdiff_sub : H.vertexSet \ B ⊆ T := by
          rw [← hcompl_T]
          exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub
        have hT_sub : T ⊆ H.vertexSet \ B := hT.2 hhitB hsdiff_sub
        have hTB_eq : H.vertexSet \ B = T := Finset.Subset.antisymm hsdiff_sub hT_sub
        rw [← hTB_eq, Finset.sdiff_sdiff_eq_self hBV]
      · simp only [hg_eq, hcompl_T]

/-- `EnumAntimonotoneCNF ≤_pars EnumWANS` via `AntimonotoneCNFFormula.toWA3NSFormula`. -/
theorem enumAntimonotoneCNF_parsimonious_enumWANS :
    EnumParsimoniousReducible encAntimonotoneCNFFormula encFinsetNat
      encWA3NSFormula encFinsetNat EnumAntimonotoneCNF EnumWANS := by
  refine ⟨AntimonotoneCNFFormula.toWA3NSFormula, Prod.snd,
    AntimonotoneCNFFormula.computableInPolyTime_toWA3NSFormula,
    ComputableInPolyTime.snd _ _, fun F => ?_⟩
  have heq : EnumWANS F.toWA3NSFormula = EnumAntimonotoneCNF F := by
    ext A
    rw [mem_EnumWANS_iff, mem_EnumAntimonotoneCNF_iff,
      AntimonotoneCNFFormula.isMaximalSatisfying_toWA3NSFormula_iff]
  rw [heq]
  exact Set.bijOn_id _

/-- **`TransHyp ≤_pars EnumWANS`** unconditionally (second part of Lemma 14). -/
theorem transHyp_parsimonious_enumWANS :
    EnumParsimoniousReducible encFinHypergraph encFinsetNat
      encWA3NSFormula encFinsetNat TransHyp EnumWANS :=
  enumAntimonotoneCNF_equiv_transHyp.2.trans enumAntimonotoneCNF_parsimonious_enumWANS

/-- **Lemma 14 (`lem:enum_ind_transversal_hard`)**: Enumerating maximal satisfying assignments of
antimonotone CNF formulas is parsimoniously equivalent to `TransHyp`, and `EnumWANS` is at least as
hard as `TransHyp`. -/
theorem lem_enum_ind_transversal_hard :
    EnumParsimoniousEquiv encAntimonotoneCNFFormula encFinsetNat
      encFinHypergraph encFinsetNat EnumAntimonotoneCNF TransHyp ∧
    EnumParsimoniousReducible encFinHypergraph encFinsetNat
      encWA3NSFormula encFinsetNat TransHyp EnumWANS :=
  ⟨enumAntimonotoneCNF_equiv_transHyp, transHyp_parsimonious_enumWANS⟩

/-- `TransHyp ≤_pars EnumINDIdentity` unconditionally. -/
theorem transHyp_parsimonious_enumINDIdentity :
    EnumParsimoniousReducible encFinHypergraph encFinsetNat
      encSameSchemaDBPair encFinsetNat TransHyp EnumINDIdentity :=
  transHyp_parsimonious_enumWANS.trans enumWANS_parsimonious_enumINDIdentity

/-- `TransHyp ≤_pars EnumIND` unconditionally. -/
theorem transHyp_parsimonious_enumIND :
    EnumParsimoniousReducible encFinHypergraph encFinsetNat
      encGeneralDBPair encFinsetPairNat TransHyp EnumIND :=
  transHyp_parsimonious_enumINDIdentity.trans enumINDIdentity_parsimonious_enumIND

/-- **Theorem 4 (`thm:enum_ind`)**:
1. `EnumIND ≡_pars EnumWANS` unconditionally.
2. `EnumINDIdentity ≡_pars EnumWANS` and `EnumINDIdentity ≡_pars EnumIND` unconditionally.
3. All three enumeration problems (`EnumWANS`, `EnumINDIdentity`, `EnumIND`) are at least as hard
   as `TransHyp` under parsimonious reductions. -/
theorem thm_enum_ind :
    EnumParsimoniousEquiv encGeneralDBPair encFinsetPairNat
      encWA3NSFormula encFinsetNat EnumIND EnumWANS ∧
    EnumParsimoniousEquiv encSameSchemaDBPair encFinsetNat
      encWA3NSFormula encFinsetNat EnumINDIdentity EnumWANS ∧
    EnumParsimoniousEquiv encSameSchemaDBPair encFinsetNat
      encGeneralDBPair encFinsetPairNat EnumINDIdentity EnumIND ∧
    EnumParsimoniousReducible encFinHypergraph encFinsetNat
      encWA3NSFormula encFinsetNat TransHyp EnumWANS ∧
    EnumParsimoniousReducible encFinHypergraph encFinsetNat
      encSameSchemaDBPair encFinsetNat TransHyp EnumINDIdentity ∧
    EnumParsimoniousReducible encFinHypergraph encFinsetNat
      encGeneralDBPair encFinsetPairNat TransHyp EnumIND :=
  ⟨enumIND_equiv_enumWANS,
   enumINDIdentity_equiv_enumWANS,
   enumINDIdentity_equiv_enumIND,
   transHyp_parsimonious_enumWANS,
   transHyp_parsimonious_enumINDIdentity,
   transHyp_parsimonious_enumIND⟩

end Papers.arxiv_2103_13331
