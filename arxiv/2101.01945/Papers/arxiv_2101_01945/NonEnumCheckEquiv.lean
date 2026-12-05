module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.CSRHelpers
public import Papers.arxiv_2101_01945.RAMCompose
public import Papers.arxiv_2101_01945.NonEnumCheckUpper

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (Equivalences & Complete Upper Bounds): Lemmas 5.1–5.2, Theorems 5.3–5.4

Formalizes:
- **Lemma 5.1 (`booleToCheckReduction`)**: `O(|D| + |q|)` Word-RAM reduction `RPQ-Boole → RPQ-Test`.
- **Lemma 5.2 (`checkToBooleReduction`)**: `O(|D| + |q|)` Word-RAM reduction `RPQ-Test → RPQ-Boole`.
- **Theorem 5.3 (`checkAndBooleEquivalentTheorem`)**: equivalence of `RPQ-Test` and `RPQ-Boole`
  under any polynomial-growth bound `f(|D|, |q|) = Ω(|D| + |q|)`, and reduction from both to
  `RPQ-Witness`.
- **Theorem 5.4 (`ccCheckUpperBoundsTheorem`)**: `O(|D| |q|)` Word-RAM upper bounds for all three
  problems `RPQ-Test`, `RPQ-Boole`, and `RPQ-Witness`.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Unified Hash-Wrapped Database Construction (`wrapHashDB`) -/

/-- Unified graph-database wrapper over `Option Sym` for Lemmas 5.1 and 5.2: keeps all original
edges of `D` under `extSymEmbed Sym`, adds two fresh vertices `N` (source) and `N + 1` (sink),
adds `#`-edges `(N, #, x)` for `x ∈ srcTargets` and `(x, #, N + 1)` for `dstPred x = true`. -/
@[expose] noncomputable def wrapHashDB {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (srcTargets : List (Fin D.numVerts)) (hs : srcTargets.Nodup)
    (dstPred : Fin D.numVerts → Bool) : AdjGraphDB (Option Sym) where
  numVerts := D.numVerts + 2
  adj u x :=
    match x with
    | none => []
    | some s =>
      if hsh : s = extSymHash Sym then
        if hu : u.val < D.numVerts then
          if dstPred ⟨u.val, hu⟩ then [⟨D.numVerts + 1, by omega⟩] else []
        else if u.val = D.numVerts then
          srcTargets.map fun v ↦ ⟨v.val, by omega⟩
        else []
      else
        if hu : u.val < D.numVerts then
          let a := (Fintype.equivFin Sym).symm
            ⟨(Fintype.equivFin (Option Sym) s).val, by
              have hlt : (Fintype.equivFin (Option Sym) s).val < Fintype.card Sym + 1 := by
                simpa [Fintype.card_option] using (Fintype.equivFin (Option Sym) s).isLt
              have hne : (Fintype.equivFin (Option Sym) s).val ≠ Fintype.card Sym := by
                intro heq
                apply hsh
                apply (Fintype.equivFin (Option Sym)).injective
                apply Fin.ext
                simp [heq]
              omega⟩
          (D.adj ⟨u.val, hu⟩ (some a)).map fun v ↦ ⟨v.val, by omega⟩
        else []
  adj_nodup u x := by
    cases x with
    | none => simp
    | some s =>
      dsimp only
      split_ifs with h1 h2 h3 h4
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · exact hs.map fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)
      · exact List.nodup_nil
      · exact (D.adj_nodup _ _).map fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)
      · exact List.nodup_nil
  adj_none_empty _ := rfl

theorem wrapHashDB_numVerts {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (srcTargets : List (Fin D.numVerts)) (hs : srcTargets.Nodup)
    (dstPred : Fin D.numVerts → Bool) :
    (wrapHashDB D srcTargets hs dstPred).numVerts = D.numVerts + 2 := rfl

theorem wrapHashDB_adj_embed {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (srcTargets : List (Fin D.numVerts)) (hs : srcTargets.Nodup)
    (dstPred : Fin D.numVerts → Bool) (u : Fin (D.numVerts + 2)) (a : Sym) :
    (wrapHashDB D srcTargets hs dstPred).adj u (some (extSymEmbed Sym a)) =
      if hu : u.val < D.numVerts then
        (D.adj ⟨u.val, hu⟩ (some a)).map fun v ↦ (⟨v.val, by omega⟩ : Fin (D.numVerts + 2))
      else [] := by
  have hne : extSymEmbed Sym a ≠ extSymHash Sym := extSymEmbed_ne_hash a
  simp only [wrapHashDB, hne, ↓reduceDIte]
  split_ifs with hu
  · simp
  · rfl

theorem wrapHashDB_adj_hash {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (srcTargets : List (Fin D.numVerts)) (hs : srcTargets.Nodup)
    (dstPred : Fin D.numVerts → Bool) (u : Fin (D.numVerts + 2)) :
    (wrapHashDB D srcTargets hs dstPred).adj u (some (extSymHash Sym)) =
      if hu : u.val < D.numVerts then
        if dstPred ⟨u.val, hu⟩ then
          ([⟨D.numVerts + 1, by omega⟩] : List (Fin (D.numVerts + 2)))
        else []
      else if u.val = D.numVerts then
        srcTargets.map fun v ↦ (⟨v.val, by omega⟩ : Fin (D.numVerts + 2))
      else [] := by
  simp [wrapHashDB]

theorem wrapHashDB_edges_embed {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (srcTargets : List (Fin D.numVerts)) (hs : srcTargets.Nodup)
    (dstPred : Fin D.numVerts → Bool) (u v : Fin (D.numVerts + 2)) (a : Sym) :
    (u, some (extSymEmbed Sym a), v) ∈ (wrapHashDB D srcTargets hs dstPred).toGraphDB.edges ↔
      ∃ (hu : u.val < D.numVerts) (hv : v.val < D.numVerts),
        (⟨u.val, hu⟩, some a, ⟨v.val, hv⟩) ∈ D.toGraphDB.edges := by
  rw [show ((u, some (extSymEmbed Sym a), v) ∈
      (wrapHashDB D srcTargets hs dstPred).toGraphDB.edges) ↔
      v ∈ (if hu : u.val < D.numVerts then
        (D.adj ⟨u.val, hu⟩ (some a)).map fun w : Fin D.numVerts ↦
          (⟨w.val, by omega⟩ : Fin (D.numVerts + 2))
      else []) from by
    have h1 := AdjSigmaGraph.mem_toSigmaGraph_edges
      (wrapHashDB D srcTargets hs dstPred).toAdjSigmaGraph u (some (extSymEmbed Sym a)) v
    have h2 := wrapHashDB_adj_embed D srcTargets hs dstPred u a
    exact h1.trans (Iff.of_eq (congrArg (v ∈ ·) h2))]
  split_ifs with hu
  · simp only [List.mem_map, Fin.ext_iff, GraphDB.edges_eq, AdjGraphDB.toGraphDB_eq,
      AdjSigmaGraph.mem_toSigmaGraph_edges]
    constructor
    · rintro ⟨w, hw, hvw⟩
      refine ⟨hu, by omega, ?_⟩
      have : (⟨v.val, by omega⟩ : Fin D.numVerts) = w := Fin.ext hvw.symm
      rwa [this]
    · rintro ⟨_, hv, hmem⟩
      exact ⟨⟨v.val, hv⟩, hmem, rfl⟩
  · constructor
    · intro h; simp at h
    · rintro ⟨hu', _, _⟩; exact False.elim (hu hu')

theorem wrapHashDB_edges_hash {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (srcTargets : List (Fin D.numVerts)) (hs : srcTargets.Nodup)
    (dstPred : Fin D.numVerts → Bool) (u v : Fin (D.numVerts + 2)) :
    (u, some (extSymHash Sym), v) ∈ (wrapHashDB D srcTargets hs dstPred).toGraphDB.edges ↔
      (∃ (hu : u.val < D.numVerts), dstPred ⟨u.val, hu⟩ = true ∧ v.val = D.numVerts + 1) ∨
      (u.val = D.numVerts ∧ ∃ (hv : v.val < D.numVerts), ⟨v.val, hv⟩ ∈ srcTargets) := by
  rw [show ((u, some (extSymHash Sym), v) ∈
      (wrapHashDB D srcTargets hs dstPred).toGraphDB.edges) ↔
      v ∈ (if hu : u.val < D.numVerts then
        if dstPred ⟨u.val, hu⟩ = true then [(⟨D.numVerts + 1, by omega⟩ : Fin (D.numVerts + 2))]
        else []
      else if u.val = D.numVerts then
        srcTargets.map fun w : Fin D.numVerts ↦ (⟨w.val, by omega⟩ : Fin (D.numVerts + 2))
      else []) from by
    have h1 := AdjSigmaGraph.mem_toSigmaGraph_edges
      (wrapHashDB D srcTargets hs dstPred).toAdjSigmaGraph u (some (extSymHash Sym)) v
    have h2 := wrapHashDB_adj_hash D srcTargets hs dstPred u
    exact h1.trans (Iff.of_eq (congrArg (v ∈ ·) h2))]
  split_ifs with hu hpred huN
  · simp only [List.mem_singleton, Fin.ext_iff]
    constructor
    · intro hv; exact Or.inl ⟨hu, hpred, hv⟩
    · rintro (⟨_, _, hv⟩ | ⟨hN, _, _⟩)
      · exact hv
      · omega
  · simp only [List.not_mem_nil, false_iff, not_or]
    exact ⟨fun ⟨_, hp, _⟩ ↦ hpred hp, fun ⟨hN, _, _⟩ ↦ by omega⟩
  · simp only [List.mem_map, Fin.ext_iff]
    constructor
    · rintro ⟨w, hw, hvw⟩
      refine Or.inr ⟨huN, by omega, ?_⟩
      have : (⟨v.val, by omega⟩ : Fin D.numVerts) = w := Fin.ext hvw.symm
      rwa [this]
    · rintro (⟨hu', _, _⟩ | ⟨_, hv, hmem⟩)
      · exact False.elim (hu hu')
      · exact ⟨⟨v.val, hv⟩, hmem, rfl⟩
  · simp only [List.not_mem_nil, false_iff, not_or]
    exact ⟨fun ⟨hu', _, _⟩ ↦ hu hu', fun ⟨hN, _, _⟩ ↦ huN hN⟩

theorem wrapHashDB_sink_no_out {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (srcTargets : List (Fin D.numVerts)) (hs : srcTargets.Nodup)
    (dstPred : Fin D.numVerts → Bool) (x : Option (Option Sym)) (v : Fin (D.numVerts + 2)) :
    ((⟨D.numVerts + 1, by omega⟩ : Fin (D.numVerts + 2)), x, v) ∉
      (wrapHashDB D srcTargets hs dstPred).toGraphDB.edges := by
  cases x with
  | none => exact (wrapHashDB D srcTargets hs dstPred).toGraphDB.no_eps _ _
  | some s =>
    rcases option_eq_hash_or_embed s with rfl | ⟨a, rfl⟩
    · rw [wrapHashDB_edges_hash]
      rintro (⟨hu, _, _⟩ | ⟨hN, _, _⟩)
      · exact absurd hu (by simp)
      · exact absurd hN (by simp)
    · rw [wrapHashDB_edges_embed]
      rintro ⟨hu, _, _⟩; exact absurd hu (by simp)

/-- Exact semantic evaluation of `wrapHashRE q` on `wrapHashDB`: only `(N, N + 1)` can ever be
returned, and `(N, N + 1) ∈ (wrapHashRE q)(D')` iff some `u ∈ srcTargets` and `v` with
`dstPred v = true` satisfy `(u, v) ∈ q(D)`. -/
theorem mem_rpqEval_wrapHashDB_iff {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (srcTargets : List (Fin D.numVerts)) (hs : srcTargets.Nodup)
    (dstPred : Fin D.numVerts → Bool) (q : RE Sym) (x y : Fin (D.numVerts + 2)) :
    (x, y) ∈ rpqEval (wrapHashDB D srcTargets hs dstPred).toGraphDB (wrapHashRE q) ↔
      x.val = D.numVerts ∧ y.val = D.numVerts + 1 ∧
      ∃ u ∈ srcTargets, ∃ v : Fin D.numVerts, dstPred v = true ∧
        (u, v) ∈ rpqEval D.toGraphDB q := by
  let D' := wrapHashDB D srcTargets hs dstPred
  constructor
  · rintro ⟨_, _, P, hP⟩
    obtain ⟨w, hw_lang, hPw⟩ := (mem_wrapHashRE_lang_iff q P.word).mp hP
    -- First edge must be (N, #, u) with u ∈ srcTargets
    cases P with
    | nil _ => change [] = _ at hPw; exact False.elim (List.cons_ne_nil _ _ hPw.symm)
    | @cons _ z₁ _ c₁ he₁ P₁ =>
      cases c₁ with
      | none => exact False.elim (D'.toGraphDB.no_eps _ _ he₁)
      | some s₁ =>
        change s₁ :: P₁.word = _ at hPw
        rcases List.cons.inj hPw with ⟨rfl, hP₁w⟩
        rcases (wrapHashDB_edges_hash D srcTargets hs dstPred x z₁).mp he₁ with
          ⟨_, _, hz_sink⟩ | ⟨hxN, hz_lt, hz_mem⟩
        · -- z₁ = N + 1 has no outgoing edges, contradicting P₁.word = w.map ι ++ [#] ≠ []
          have hz_eq : z₁ = (⟨D.numVerts + 1, by omega⟩ : Fin (D.numVerts + 2)) := Fin.ext hz_sink
          cases P₁ with
          | nil _ =>
            change [] = _ at hP₁w
            exact False.elim
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hP₁w.symm)
          | cons he₂ _ =>
            rw [hz_eq] at he₂
            exact False.elim (wrapHashDB_sink_no_out D srcTargets hs dstPred _ _ he₂)
        · -- Induct on w to project P₁ back to D
          have hproj : ∀ (u_word : List Sym) (cur : Fin (D.numVerts + 2))
              (hcur : cur.val < D.numVerts) (Pcur : D'.toGraphDB.graph.Path cur y),
              Pcur.word = u_word.map (extSymEmbed Sym) ++ [extSymHash Sym] →
              y.val = D.numVerts + 1 ∧ ∃ v : Fin D.numVerts, dstPred v = true ∧
                ∃ pD : D.toGraphDB.graph.Path ⟨cur.val, hcur⟩ v, pD.word = u_word := by
            intro u_word
            induction u_word with
            | nil =>
              intro cur hcur Pcur hPw'
              simp only [List.map_nil, List.nil_append] at hPw'
              cases Pcur with
              | nil _ =>
                change [] = _ at hPw'
                exact False.elim (List.cons_ne_nil _ _ hPw'.symm)
              | @cons _ z _ c he Ptail =>
                cases c with
                | none => exact False.elim (D'.toGraphDB.no_eps _ _ he)
                | some s =>
                  change s :: Ptail.word = _ at hPw'
                  rcases List.cons.inj hPw' with ⟨rfl, htail⟩
                  rcases (wrapHashDB_edges_hash D srcTargets hs dstPred cur z).mp he with
                    ⟨_, hpred, hz_sink⟩ | ⟨hN, _, _⟩
                  · have hz_eq : z = (⟨D.numVerts + 1, by omega⟩ : Fin (D.numVerts + 2)) :=
                      Fin.ext hz_sink
                    cases Ptail with
                    | nil _ =>
                      exact ⟨hz_sink, ⟨cur.val, hcur⟩, hpred, .nil (Finset.mem_univ _), rfl⟩
                    | cons he' _ =>
                      rw [hz_eq] at he'
                      exact False.elim (wrapHashDB_sink_no_out D srcTargets hs dstPred _ _ he')
                  · omega
            | cons a rest ih =>
              intro cur hcur Pcur hPw'
              simp only [List.map_cons, List.cons_append] at hPw'
              cases Pcur with
              | nil _ =>
                change [] = _ at hPw'
                exact False.elim (List.cons_ne_nil _ _ hPw'.symm)
              | @cons _ z _ c he Ptail =>
                cases c with
                | none => exact False.elim (D'.toGraphDB.no_eps _ _ he)
                | some s =>
                  change s :: Ptail.word = _ at hPw'
                  rcases List.cons.inj hPw' with ⟨rfl, htail⟩
                  obtain ⟨_, hz, heD⟩ :=
                    (wrapHashDB_edges_embed D srcTargets hs dstPred cur z a).mp he
                  obtain ⟨hy_sink, v, hv_pred, pD, hpDw⟩ := ih z hz Ptail htail
                  exact ⟨hy_sink, v, hv_pred, .cons heD pD, congrArg (a :: ·) hpDw⟩
          obtain ⟨hy_sink, v, hv_pred, pD, hpDw⟩ := hproj w z₁ hz_lt P₁ hP₁w
          exact ⟨hxN, hy_sink, ⟨z₁.val, hz_lt⟩, hz_mem, v, hv_pred,
            Finset.mem_univ _, Finset.mem_univ _, pD, hpDw.symm ▸ hw_lang⟩
  · rintro ⟨hxN, hyN1, u, hu_mem, v, hv_pred, _, _, pD, hpDw⟩
    have hx_eq : x = (⟨D.numVerts, by omega⟩ : Fin (D.numVerts + 2)) := Fin.ext hxN
    have hy_eq : y = (⟨D.numVerts + 1, by omega⟩ : Fin (D.numVerts + 2)) := Fin.ext hyN1
    rw [hx_eq, hy_eq]
    -- Lift pD from D to D'
    have hlift : ∀ {u₁ v₁ : Fin D.numVerts} (p : D.toGraphDB.graph.Path u₁ v₁),
        ∃ p' : D'.toGraphDB.graph.Path
            (⟨u₁.val, by omega⟩ : Fin (D.numVerts + 2))
            (⟨v₁.val, by omega⟩ : Fin (D.numVerts + 2)),
          p'.word = p.word.map (extSymEmbed Sym) := by
      intro u₁ v₁ p
      induction p with
      | nil _ => exact ⟨.nil (Finset.mem_univ _), rfl⟩
      | @cons u₀ w₁ _ a₁ he _ ih =>
        cases a₁ with
        | none => exact False.elim (D.toGraphDB.no_eps _ _ he)
        | some a =>
          obtain ⟨p', hp'⟩ := ih
          have he' : ((⟨u₀.val, by omega⟩ : Fin (D.numVerts + 2)), some (extSymEmbed Sym a),
              (⟨w₁.val, by omega⟩ : Fin (D.numVerts + 2))) ∈ D'.toGraphDB.edges :=
            (wrapHashDB_edges_embed D srcTargets hs dstPred _ _ a).mpr ⟨u₀.isLt, w₁.isLt, he⟩
          exact ⟨.cons he' p', congrArg (extSymEmbed Sym a :: ·) hp'⟩
    obtain ⟨pMid, hpMid⟩ := hlift pD
    have heStart : ((⟨D.numVerts, by omega⟩ : Fin (D.numVerts + 2)), some (extSymHash Sym),
        (⟨u.val, by omega⟩ : Fin (D.numVerts + 2))) ∈ D'.toGraphDB.edges :=
      (wrapHashDB_edges_hash D srcTargets hs dstPred _ _).mpr (Or.inr ⟨rfl, u.isLt, hu_mem⟩)
    have heEnd : ((⟨v.val, by omega⟩ : Fin (D.numVerts + 2)), some (extSymHash Sym),
        (⟨D.numVerts + 1, by omega⟩ : Fin (D.numVerts + 2))) ∈ D'.toGraphDB.edges :=
      (wrapHashDB_edges_hash D srcTargets hs dstPred _ _).mpr (Or.inl ⟨v.isLt, hv_pred, rfl⟩)
    refine ⟨Finset.mem_univ _, Finset.mem_univ _,
      .cons heStart (pMid.append (.single heEnd)), ?_⟩
    rw [mem_wrapHashRE_lang_iff]
    refine ⟨pD.word, hpDw, ?_⟩
    have happ : (pMid.append (SigmaGraph.Path.single heEnd)).word =
        pMid.word ++ (SigmaGraph.Path.single heEnd).word :=
      SigmaGraph.Path.word_append pMid (SigmaGraph.Path.single heEnd)
    have hsing : (SigmaGraph.Path.single heEnd).word = [extSymHash Sym] :=
      SigmaGraph.Path.word_single heEnd
    change [extSymHash Sym] ++ (pMid.append (SigmaGraph.Path.single heEnd)).word = _
    rw [happ, hsing, hpMid]
    rfl

theorem wrapHashDB_card_edges {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (srcTargets : List (Fin D.numVerts)) (hs : srcTargets.Nodup)
    (dstPred : Fin D.numVerts → Bool) :
    (wrapHashDB D srcTargets hs dstPred).toGraphDB.edges.card =
      D.toGraphDB.edges.card + srcTargets.length +
        (Finset.univ.filter fun u : Fin D.numVerts ↦ dstPred u = true).card := by
  set D' := wrapHashDB D srcTargets hs dstPred
  have hcard : D'.toGraphDB.edges.card =
      ∑ u : Fin (D.numVerts + 2), ∑ x : Option (Option Sym), (D'.adj u x).length :=
    AdjSigmaGraph.card_toSigmaGraph_edges D'.toAdjSigmaGraph
  have hDcard : D.toGraphDB.edges.card =
      ∑ u : Fin D.numVerts, ∑ x : Option Sym, (D.adj u x).length :=
    AdjSigmaGraph.card_toSigmaGraph_edges D.toAdjSigmaGraph
  rw [hcard, hDcard]
  have hinner : ∀ u : Fin (D.numVerts + 2),
      ∑ x : Option (Option Sym), (D'.adj u x).length =
        (D'.adj u (some (extSymHash Sym))).length +
          ∑ a : Sym, (D'.adj u (some (extSymEmbed Sym a))).length := by
    intro u
    rw [Fintype.sum_option, D'.adj_none_empty u, List.length_nil, zero_add]
    have hbij : ∑ s : Option Sym, (D'.adj u (some s)).length =
        (D'.adj u (some (extSymHash Sym))).length +
          ∑ a : Sym, (D'.adj u (some (extSymEmbed Sym a))).length := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun s : Option Sym ↦ (D'.adj u (some s)).length) (Finset.mem_univ (extSymHash Sym))
      rw [← h1]
      congr 1
      symm
      refine Finset.sum_nbij (extSymEmbed Sym) (fun a _ ↦ by
        simp [extSymEmbed_ne_hash a]) (fun a₁ _ a₂ _ h ↦ (extSymEmbed Sym).injective h)
        (fun s hs' ↦ ?_) (fun _ _ ↦ rfl)
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hs'
      rcases option_eq_hash_or_embed s with rfl | ⟨a, rfl⟩
      · exact False.elim (hs' rfl)
      · exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
    exact hbij
  simp_rw [hinner, Finset.sum_add_distrib]
  -- Evaluate the hash sum over Fin (N + 2)
  have hsum_hash : ∑ u : Fin (D.numVerts + 2), (D'.adj u (some (extSymHash Sym))).length =
      (Finset.univ.filter fun u : Fin D.numVerts ↦ dstPred u = true).card + srcTargets.length := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast1 : (D'.adj (Fin.last (D.numVerts + 1)) (some (extSymHash Sym))).length = 0 := by
      have h := wrapHashDB_adj_hash D srcTargets hs dstPred (Fin.last (D.numVerts + 1))
      dsimp only [D']; rw [h]
      simp only [Fin.val_last, show ¬ (D.numVerts + 1 < D.numVerts) by omega, ↓reduceDIte,
        show D.numVerts + 1 ≠ D.numVerts by omega, ↓reduceIte]
      rfl
    have hlast2 : (D'.adj (Fin.last D.numVerts).castSucc (some (extSymHash Sym))).length =
        srcTargets.length := by
      have h := wrapHashDB_adj_hash D srcTargets hs dstPred (Fin.last D.numVerts).castSucc
      dsimp only [D']; rw [h]
      simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      exact List.length_map _
    rw [hlast1, hlast2, add_zero]
    congr 1
    have hlt : ∀ u : Fin D.numVerts,
        (D'.adj u.castSucc.castSucc (some (extSymHash Sym))).length =
          if dstPred u = true then 1 else 0 := by
      intro u
      have h := wrapHashDB_adj_hash D srcTargets hs dstPred u.castSucc.castSucc
      dsimp only [D']; rw [h]
      simp only [Fin.val_castSucc, u.isLt, ↓reduceDIte]
      split_ifs <;> rfl
    simp_rw [hlt]
    rw [Finset.sum_boole, Nat.cast_id]
  -- Evaluate the embed sum over Fin (N + 2)
  have hsum_emb : ∑ u : Fin (D.numVerts + 2), ∑ a : Sym,
        (D'.adj u (some (extSymEmbed Sym a))).length =
      ∑ u : Fin D.numVerts, ∑ x : Option Sym, (D.adj u x).length := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h1 : ∀ a : Sym, (D'.adj (Fin.last (D.numVerts + 1)) (some (extSymEmbed Sym a))).length =
      0 := fun a ↦ by
      have h := wrapHashDB_adj_embed D srcTargets hs dstPred (Fin.last (D.numVerts + 1)) a
      dsimp only [D']; rw [h]
      simp only [Fin.val_last, show ¬ (D.numVerts + 1 < D.numVerts) by omega, ↓reduceDIte]
      rfl
    have h2 : ∀ a : Sym,
        (D'.adj (Fin.last D.numVerts).castSucc (some (extSymEmbed Sym a))).length = 0 :=
      fun a ↦ by
      have h := wrapHashDB_adj_embed D srcTargets hs dstPred (Fin.last D.numVerts).castSucc a
      dsimp only [D']; rw [h]
      simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte]
      rfl
    simp only [h1, h2, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_option, D.adj_none_empty u, List.length_nil, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h := wrapHashDB_adj_embed D srcTargets hs dstPred u.castSucc.castSucc a
    dsimp only [D']; rw [h]
    simp only [Fin.val_castSucc, u.isLt, ↓reduceDIte]
    exact List.length_map _
  rw [hsum_hash, hsum_emb]; omega

/-! ### 2. Concrete Instances for Lemma 5.1 (`Boole → Test`) and Lemma 5.2 (`Test → Boole`) -/

/-- Lemma 5.1 target database `D'`: adds source `N` linked by `#` to all `x < N` and sink `N + 1`
linked by `#` from all `x < N`. -/
@[expose] noncomputable def booleToCheckDB {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) : AdjGraphDB (Option Sym) :=
  wrapHashDB D (List.finRange D.numVerts) (List.nodup_finRange _) (fun _ ↦ true)

theorem booleToCheckDB_eq {Sym : Type*} [Fintype Sym] [DecidableEq Sym] (D : AdjGraphDB Sym) :
    booleToCheckDB D =
      wrapHashDB D (List.finRange D.numVerts) (List.nodup_finRange _) (fun _ ↦ true) := rfl

/-- Lemma 5.2 target database `D'`: when `u < N ∧ v < N`, adds `(N, #, u)` and `(v, #, N + 1)`;
otherwise adds no `#`-edges (so `q'(D') = ∅`, matching `(u, v) ∉ q(D)`). -/
@[expose] noncomputable def checkToBooleDB {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (u v : ℕ) : AdjGraphDB (Option Sym) :=
  if h : u < D.numVerts ∧ v < D.numVerts then
    wrapHashDB D [⟨u, h.1⟩] (List.nodup_singleton _) (fun x ↦ decide (x.val = v))
  else
    wrapHashDB D [] List.nodup_nil (fun _ ↦ false)

theorem checkToBooleDB_eq {Sym : Type*} [Fintype Sym] [DecidableEq Sym] (D : AdjGraphDB Sym)
    (u v : ℕ) :
    checkToBooleDB D u v =
      if h : u < D.numVerts ∧ v < D.numVerts then
          wrapHashDB D [⟨u, h.1⟩] (List.nodup_singleton _) (fun x ↦ decide (x.val = v))
        else
          wrapHashDB D [] List.nodup_nil (fun _ ↦ false) := rfl

theorem booleToCheck_semantic {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    rpqTestPred (booleToCheckDB D, wrapHashRE q, D.numVerts, D.numVerts + 1) ↔
      rpqBoolePred (D, q) := by
  rw [rpqTestPred_iff, AdjGraphDB.mem_rpqEvalNat_iff]
  have hN : (booleToCheckDB D).numVerts = D.numVerts + 2 := rfl
  simp only [hN, show D.numVerts < D.numVerts + 2 by omega,
    show D.numVerts + 1 < D.numVerts + 2 by omega, exists_true_left]
  change ((⟨D.numVerts, by omega⟩ : Fin (D.numVerts + 2)),
      (⟨D.numVerts + 1, by omega⟩ : Fin (D.numVerts + 2))) ∈
    rpqEval (wrapHashDB D (List.finRange D.numVerts) (List.nodup_finRange _)
      (fun _ ↦ true)).toGraphDB (wrapHashRE q) ↔ _
  rw [mem_rpqEval_wrapHashDB_iff]
  simp only [List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, v, huv⟩; exact ⟨(u, v), huv⟩
  · rintro ⟨⟨u, v⟩, huv⟩; exact ⟨u, v, huv⟩

theorem checkToBoole_semantic {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (u v : ℕ) :
    rpqBoolePred (checkToBooleDB D u v, wrapHashRE q) ↔ rpqTestPred (D, q, u, v) := by
  rw [rpqBoolePred_iff, rpqBoole_iff, Set.Nonempty, rpqTestPred_iff, AdjGraphDB.mem_rpqEvalNat_iff]
  by_cases h : u < D.numVerts ∧ v < D.numVerts
  · rw [checkToBooleDB, dite_eq_left h]
    constructor
    · rintro ⟨⟨x, y⟩, hxy⟩
      obtain ⟨_, _, u', hu', v', hv', huv'⟩ := (mem_rpqEval_wrapHashDB_iff ..).mp hxy
      simp only [List.mem_singleton] at hu'
      simp only [decide_eq_true_eq] at hv'
      subst hu'
      have hv_eq : v' = ⟨v, h.2⟩ := Fin.ext hv'
      rw [hv_eq] at huv'
      exact ⟨h.1, h.2, huv'⟩
    · rintro ⟨hu, hv, huv⟩
      refine ⟨((⟨D.numVerts, by omega⟩ : Fin (D.numVerts + 2)),
        (⟨D.numVerts + 1, by omega⟩ : Fin (D.numVerts + 2))), ?_⟩
      change ((⟨D.numVerts, by omega⟩ : Fin (D.numVerts + 2)),
          (⟨D.numVerts + 1, by omega⟩ : Fin (D.numVerts + 2))) ∈
        rpqEval (wrapHashDB D [⟨u, h.1⟩] (List.nodup_singleton _)
          (fun x ↦ decide (x.val = v))).toGraphDB (wrapHashRE q)
      rw [mem_rpqEval_wrapHashDB_iff]
      exact ⟨rfl, rfl, ⟨u, hu⟩, by simp, ⟨v, hv⟩, by simp, huv⟩
  · rw [checkToBooleDB, dite_eq_right h]
    constructor
    · rintro ⟨⟨x, y⟩, hxy⟩
      obtain ⟨_, _, _, hu', _⟩ := (mem_rpqEval_wrapHashDB_iff ..).mp hxy
      simp at hu'
    · rintro ⟨hu, hv, _⟩
      exact False.elim (h ⟨hu, hv⟩)

theorem booleToCheckDB_size {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) :
    (booleToCheckDB D).toGraphDB.edges.card = D.toGraphDB.edges.card + 2 * D.numVerts ∧
    (booleToCheckDB D).toGraphDB.graph.size ≤ 3 * D.toGraphDB.graph.size + 2 := by
  have he := wrapHashDB_card_edges D (List.finRange D.numVerts) (List.nodup_finRange _)
    (fun _ ↦ true)
  simp only [List.length_finRange, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at he
  have h1 : (booleToCheckDB D).toGraphDB.edges.card = D.toGraphDB.edges.card + 2 * D.numVerts := by
    dsimp only [booleToCheckDB]; omega
  refine ⟨h1, ?_⟩
  have hv : D.numVerts ≤ D.toGraphDB.graph.size := by
    simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
      D.toGraphDB.graph.card_verts_le_size
  have hedge : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size :=
    D.toGraphDB.graph.card_edges_le_size
  have hnv : (booleToCheckDB D).toGraphDB.graph.verts.card = D.numVerts + 2 := by
    change (Finset.univ : Finset (Fin (D.numVerts + 2))).card = D.numVerts + 2
    rw [Finset.card_univ, Fintype.card_fin]
  rw [SigmaGraph.size_eq, hnv]
  exact max_le (by omega) (by change (booleToCheckDB D).toGraphDB.edges.card ≤ _; omega)

theorem checkToBooleDB_size {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (u v : ℕ) :
    (checkToBooleDB D u v).toGraphDB.edges.card =
      D.toGraphDB.edges.card + (if u < D.numVerts ∧ v < D.numVerts then 2 else 0) ∧
    (checkToBooleDB D u v).toGraphDB.graph.size ≤ D.toGraphDB.graph.size + 2 := by
  have hv : D.numVerts ≤ D.toGraphDB.graph.size := by
    simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
      D.toGraphDB.graph.card_verts_le_size
  have hedge : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size :=
    D.toGraphDB.graph.card_edges_le_size
  by_cases h : u < D.numVerts ∧ v < D.numVerts
  · rw [checkToBooleDB, dite_eq_left h, ite_eq_left h]
    have he := wrapHashDB_card_edges D [⟨u, h.1⟩] (List.nodup_singleton _)
      (fun x ↦ decide (x.val = v))
    have hfilt : (Finset.univ.filter fun x : Fin D.numVerts ↦ decide (x.val = v) = true).card =
      1 := by
      have hset : (Finset.univ.filter fun x : Fin D.numVerts ↦ decide (x.val = v) = true) =
          {⟨v, h.2⟩} := by
        ext x; simp [Fin.ext_iff]
      rw [hset, Finset.card_singleton]
    rw [List.length_singleton, hfilt] at he
    refine ⟨by omega, ?_⟩
    have hnv : (wrapHashDB D [⟨u, h.1⟩] (List.nodup_singleton _)
        (fun x ↦ decide (x.val = v))).toGraphDB.graph.verts.card = D.numVerts + 2 := by
      change (Finset.univ : Finset (Fin (D.numVerts + 2))).card = D.numVerts + 2
      rw [Finset.card_univ, Fintype.card_fin]
    rw [SigmaGraph.size_eq, hnv]
    exact max_le (by omega) (by change (wrapHashDB ..).toGraphDB.edges.card ≤ _; omega)
  · rw [checkToBooleDB, dite_eq_right h, ite_eq_right h]
    have he := wrapHashDB_card_edges D [] List.nodup_nil (fun _ ↦ false)
    simp only [List.length_nil, Bool.false_eq_true, Finset.filter_false, Finset.card_empty,
      add_zero] at he
    refine ⟨by omega, ?_⟩
    have hnv : (wrapHashDB D [] List.nodup_nil (fun _ ↦ false)).toGraphDB.graph.verts.card =
        D.numVerts + 2 := by
      change (Finset.univ : Finset (Fin (D.numVerts + 2))).card = D.numVerts + 2
      rw [Finset.card_univ, Fintype.card_fin]
    rw [SigmaGraph.size_eq, hnv]
    exact max_le (by omega) (by change (wrapHashDB ..).toGraphDB.edges.card ≤ _; omega)

/-! ### 3. Linear-Time Word-RAM Reduction Programs (`wrapHashPrep`) -/

/-- Unified `O(|D| + |q|)` Word-RAM preparation program for Lemmas 5.1 (`isBooleToCheck = true`)
and 5.2 (`isBooleToCheck = false`). Writes the reduced instance into banks `10..14` with lengths in
registers `10..15` and bank indices in registers `16..21`, keeping registers `≥ 40` and banks
`≥ 400` zeroed for `WordRAM.composeReduce`. -/
@[expose] def wrapHashPrep (isBooleToCheck : Bool) : RAMProg :=
  RAMProg.seqList
    [ .readIn 0 0 (.lit 0) -- N
    , .readIn 1 0 (.lit 1) -- K
    , .readIn 2 0 (.lit 2) -- E
    , .assign 3 (.inLen 3) -- L
    , .assign 4 (.binOp .add (.reg 1) (.lit 1)) -- K' = K + 1
    , .assign 5 (.lit 0) -- cur = 0
    , if isBooleToCheck then .assign 6 (.lit 0) else .readIn 6 4 (.lit 0) -- u₀
    , if isBooleToCheck then .assign 7 (.lit 0) else .readIn 7 4 (.lit 1) -- v₀
    , if isBooleToCheck then .assign 8 (.lit 1)
      else .assign 8 (.binOp .mul (.binOp .lt (.reg 6) (.reg 0)) (.binOp .lt (.reg 7) (.reg 0)))
    -- Main loop u = 0 .. N - 1: copy original adjacency lists, then emit `#`-slot at c = K
    , .forRange 22 (.reg 0)
        (RAMProg.seqList
          [ .forRange 23 (.reg 1)
              (RAMProg.seqList
                [ .assign 24 (.binOp .add (.binOp .mul (.reg 22) (.reg 4)) (.reg 23))
                , .store (.lit 11) (.reg 24) (.reg 5)
                , .assign 25 (.binOp .add (.binOp .mul (.reg 22) (.reg 1)) (.reg 23))
                , .readIn 26 1 (.reg 25)
                , .readIn 27 1 (.binOp .add (.reg 25) (.lit 1))
                , .forRange 28 (.binOp .sub (.reg 27) (.reg 26))
                    (RAMProg.seqList
                      [ .readIn 29 2 (.binOp .add (.reg 26) (.reg 28))
                      , .store (.lit 12) (.reg 5) (.reg 29)
                      , .assign 5 (.binOp .add (.reg 5) (.lit 1))
                      ])
                ])
          , .assign 24 (.binOp .add (.binOp .mul (.reg 22) (.reg 4)) (.reg 1))
          , .store (.lit 11) (.reg 24) (.reg 5)
          , if isBooleToCheck then
              RAMProg.seqList
                [ .store (.lit 12) (.reg 5) (.binOp .add (.reg 0) (.lit 1))
                , .assign 5 (.binOp .add (.reg 5) (.lit 1))
                ]
            else
              .ite (.binOp .mul (.reg 8) (.binOp .eq (.reg 22) (.reg 7)))
                (RAMProg.seqList
                  [ .store (.lit 12) (.reg 5) (.binOp .add (.reg 0) (.lit 1))
                  , .assign 5 (.binOp .add (.reg 5) (.lit 1))
                  ])
                .skip
          ])
    -- Vertex N (new source): empty slots c = 0 .. K - 1, then `#`-slot at c = K
    , .forRange 23 (.reg 1)
        (.store (.lit 11) (.binOp .add (.binOp .mul (.reg 0) (.reg 4)) (.reg 23)) (.reg 5))
    , .store (.lit 11) (.binOp .add (.binOp .mul (.reg 0) (.reg 4)) (.reg 1)) (.reg 5)
    , if isBooleToCheck then
        .forRange 28 (.reg 0)
          (RAMProg.seqList
            [ .store (.lit 12) (.reg 5) (.reg 28)
            , .assign 5 (.binOp .add (.reg 5) (.lit 1))
            ])
      else
        .ite (.reg 8)
          (RAMProg.seqList
            [ .store (.lit 12) (.reg 5) (.reg 6)
            , .assign 5 (.binOp .add (.reg 5) (.lit 1))
            ])
          .skip
    -- Vertex N + 1 (new sink): all K + 1 slots empty
    , .forRange 23 (.reg 4)
        (.store (.lit 11)
          (.binOp .add (.binOp .mul (.binOp .add (.reg 0) (.lit 1)) (.reg 4)) (.reg 23))
          (.reg 5))
    -- Final CSR offset: off'[(N + 2) * (K + 1)] := cur
    , .store (.lit 11) (.binOp .mul (.binOp .add (.reg 0) (.lit 2)) (.reg 4)) (.reg 5)
    -- Metadata bank 10: [N + 2, K + 1, cur]
    , .store (.lit 10) (.lit 0) (.binOp .add (.reg 0) (.lit 2))
    , .store (.lit 10) (.lit 1) (.reg 4)
    , .store (.lit 10) (.lit 2) (.reg 5)
    -- Query tokens bank 13: [K + 2, K, K + 2] ++ shifted(toks) ++ [K]
    , .store (.lit 13) (.lit 0) (.binOp .add (.reg 1) (.lit 2))
    , .store (.lit 13) (.lit 1) (.reg 1)
    , .store (.lit 13) (.lit 2) (.binOp .add (.reg 1) (.lit 2))
    , .forRange 22 (.reg 3)
        (RAMProg.seqList
          [ .readIn 29 3 (.reg 22)
          , .ite (.binOp .le (.reg 1) (.reg 29))
              (.assign 29 (.binOp .add (.reg 29) (.lit 1)))
              .skip
          , .store (.lit 13) (.binOp .add (.reg 22) (.lit 3)) (.reg 29)
          ])
    , .store (.lit 13) (.binOp .add (.reg 3) (.lit 3)) (.reg 1)
    -- Optional test-pair bank 14: [N, N + 1]
    , if isBooleToCheck then
        RAMProg.seqList
          [ .store (.lit 14) (.lit 0) (.reg 0)
          , .store (.lit 14) (.lit 1) (.binOp .add (.reg 0) (.lit 1))
          ]
      else .skip
    -- Length registers 10..15 and bank index registers 16..21
    , .assign 10 (.lit 3)
    , .assign 11 (.binOp .add (.binOp .mul (.binOp .add (.reg 0) (.lit 2)) (.reg 4)) (.lit 1))
    , .assign 12 (.reg 5)
    , .assign 13 (.binOp .add (.reg 3) (.lit 4))
    , .assign 14 (.lit (if isBooleToCheck then 2 else 0))
    , .assign 15 (.lit 0)
    , .assign 16 (.lit 10)
    , .assign 17 (.lit 11)
    , .assign 18 (.lit 12)
    , .assign 19 (.lit 13)
    , .assign 20 (.lit 14)
    , .assign 21 (.lit 15)
    ]

/-- Length-register mapping for `wrapHashPrep`. -/
@[expose] def wrapHashLenReg (isBooleToCheck : Bool) (b : ℕ) : ℕ :=
  if b = 0 then 10
  else if b = 1 then 11
  else if b = 2 then 12
  else if b = 3 then 13
  else if isBooleToCheck ∧ b = 4 then 14
  else 15

theorem wrapHashLenReg_eq (isBooleToCheck : Bool) (b : ℕ) :
    wrapHashLenReg isBooleToCheck b =
      if b = 0 then 10
        else if b = 1 then 11
        else if b = 2 then 12
        else if b = 3 then 13
        else if isBooleToCheck ∧ b = 4 then 14
        else 15 := rfl

/-- Bank-register mapping for `wrapHashPrep`. -/
@[expose] def wrapHashBankReg (isBooleToCheck : Bool) (b : ℕ) : ℕ :=
  if b = 0 then 16
  else if b = 1 then 17
  else if b = 2 then 18
  else if b = 3 then 19
  else if isBooleToCheck ∧ b = 4 then 20
  else 21

theorem wrapHashBankReg_eq (isBooleToCheck : Bool) (b : ℕ) :
    wrapHashBankReg isBooleToCheck b =
      if b = 0 then 16
        else if b = 1 then 17
        else if b = 2 then 18
        else if b = 3 then 19
        else if isBooleToCheck ∧ b = 4 then 20
        else 21 := rfl

/-- Lemma 5.1 reduction wrapper: turns any `RPQ-Test` machine `M` over `Option Sym` into an
`RPQ-Boole` machine over `Sym`. -/
@[expose] def booleToCheckWrap (M : WordRAM) : WordRAM :=
  WordRAM.composeReduce (wrapHashPrep true) 40 39 (wrapHashLenReg true) (wrapHashBankReg true) 3 M

theorem booleToCheckWrap_eq (M : WordRAM) :
    booleToCheckWrap M =
      WordRAM.composeReduce (wrapHashPrep true) 40 39 (wrapHashLenReg true)
        (wrapHashBankReg true) 3 M := rfl

/-- Lemma 5.2 reduction wrapper: turns any `RPQ-Boole` machine `M` over `Option Sym` into an
`RPQ-Test` machine over `Sym`. -/
@[expose] def checkToBooleWrap (M : WordRAM) : WordRAM :=
  WordRAM.composeReduce (wrapHashPrep false) 40 39
    (wrapHashLenReg false) (wrapHashBankReg false) 3 M

theorem checkToBooleWrap_eq (M : WordRAM) :
    checkToBooleWrap M =
      WordRAM.composeReduce (wrapHashPrep false) 40 39
        (wrapHashLenReg false) (wrapHashBankReg false) 3 M := rfl

/-- Wrapper turning any `RPQ-Witness` machine `M` into an `RPQ-Boole` machine (reads cell `0` of
`M`'s output bank `0` with length `1`). -/
@[expose] def booleOfWitnessWrap (M : WordRAM) : WordRAM where
  wExp := M.wExp
  hwExp := M.hwExp
  outBanks := 1
  outLenReg := fun _ ↦ M.prog.regBound
  outBank := fun _ ↦ M.outBank 0
  prog := RAMProg.seq M.prog (.assign M.prog.regBound (.lit 1))

theorem booleOfWitnessWrap_wExp (M : WordRAM) :
    (booleOfWitnessWrap M).wExp = M.wExp := rfl
theorem booleOfWitnessWrap_outBanks (M : WordRAM) :
    (booleOfWitnessWrap M).outBanks = 1 := rfl
theorem booleOfWitnessWrap_outLenReg (M : WordRAM) :
    (booleOfWitnessWrap M).outLenReg = fun _ ↦ M.prog.regBound := rfl
theorem booleOfWitnessWrap_outBank (M : WordRAM) :
    (booleOfWitnessWrap M).outBank = fun _ ↦ M.outBank 0 := rfl
theorem booleOfWitnessWrap_prog (M : WordRAM) :
    (booleOfWitnessWrap M).prog = RAMProg.seq M.prog (.assign M.prog.regBound (.lit 1)) := rfl

theorem booleOfWitnessWrap_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym] (M : WordRAM)
    (hM : M.Computes (encodeDBQuery (Sym := Sym)) IsRPQWitnessOutput) :
    (booleOfWitnessWrap M).Decides (encodeDBQuery (Sym := Sym)) rpqBoolePred ∧
    ∀ p : AdjGraphDB Sym × RE Sym,
      (booleOfWitnessWrap M).time (encodeDBQuery p) ≤ M.time (encodeDBQuery p) + 1 := by
  have hmain : ∀ p : AdjGraphDB Sym × RE Sym,
      (booleOfWitnessWrap M).WordBounded (encodeDBQuery p) ∧
      ((booleOfWitnessWrap M).evalRaw (encodeDBQuery p)).bankLen 0 = 1 ∧
      (((booleOfWitnessWrap M).evalRaw (encodeDBQuery p)).read 0 0 = 1 ↔ rpqBoolePred p) ∧
      (booleOfWitnessWrap M).time (encodeDBQuery p) ≤ M.time (encodeDBQuery p) + 1 := by
    intro p
    set inp := encodeDBQuery p
    obtain ⟨hwb, hlen, hiff, _⟩ := hM p
    rcases hpM : M.prog.exec inp .init with ⟨stM, sM, mM⟩
    have hrun : (booleOfWitnessWrap M).runInit inp =
        (stM.setReg M.prog.regBound 1, sM + 1, max mM 1) := by
      simp [WordRAM.runInit_eq, booleOfWitnessWrap, hpM]
    have ht : (booleOfWitnessWrap M).time inp = M.time inp + 1 := by
      rw [WordRAM.time_eq, hrun, WordRAM.time_eq, WordRAM.runInit_eq, hpM]; dsimp only; omega
    have hwb' : (booleOfWitnessWrap M).WordBounded inp := by
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun, ht]
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.runInit_eq, hpM] at hwb
      dsimp only at hwb ⊢
      have hmono : (inp.baseBound + M.time inp + 2) ^ M.wExp ≤
          (inp.baseBound + (M.time inp + 1) + 2) ^ M.wExp :=
        Nat.pow_le_pow_left (by omega) M.wExp
      have h1 : 1 ≤ (inp.baseBound + (M.time inp + 1) + 2) ^ M.wExp :=
        Nat.one_le_pow _ _ (by omega)
      exact max_le (hwb.trans hmono) h1
    have hread_eq : ((booleOfWitnessWrap M).evalRaw inp).read 0 0 =
        (M.evalRaw inp).read 0 0 := by
      change (M.evalRaw inp).bankLen 0 = 3 at hlen
      have h0 : 0 < M.outBanks := by
        by_contra hc
        simp [WordRAM.evalRaw_eq, WordRAM.runInit_eq, RAMInput.bankLen_eq, hc] at hlen
      rw [WordRAM.evalRaw_eq, WordRAM.evalRaw_eq, hrun, WordRAM.runInit_eq, hpM]
      have hlenM : stM.regs (M.outLenReg 0) = 3 := by
        simpa [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM, RAMInput.bankLen_eq, h0] using hlen
      simp [booleOfWitnessWrap, h0, hlenM]
    refine ⟨hwb', ?_, ?_, by omega⟩
    · rw [WordRAM.evalRaw_eq, hrun]; simp [booleOfWitnessWrap]
    · rw [hread_eq]; exact hiff
  exact ⟨fun p ↦ ⟨(hmain p).1, (hmain p).2.1, (hmain p).2.2.1⟩, fun p ↦ (hmain p).2.2.2⟩

end

end Papers.arxiv_2101_01945
