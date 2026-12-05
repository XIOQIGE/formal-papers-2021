/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javiera Barrera, Eduardo Moreno, Gonzalo
   Muñoz, Pablo Romero, "Exact reliability optimization for series-parallel graphs using convex
   envelopes", Networks 80:235-248, 2022, DOI: https://doi.org/10.1002/net.22089,
   https://arxiv.org/abs/2107.13333 (version arXiv:2107.13333). Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13333.EdgeSubstitution

/-!
# Exact All-Terminal Reliability Theorem for Series-Parallel Multigraphs

Formalization of the Satyanarayana–Wood inductive reliability theorem for Algorithm 1
(``, Section 2, lines 129–184) of Barrera, Moreno, Muñoz,
and Romero (2022), *Exact reliability optimization for series-parallel graphs using convex
envelopes* (*Networks* 80:235–248, 2022, `arXiv:2107.13333`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped Graph unitInterval

namespace Papers.arxiv_2107_13333

/-! ### 4. Exact Reliability Theorem for Series-Parallel Graphs -/

section ExactReliability

private theorem substituteEdge_two_step_rel {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    {α γ β : Type*} [DecidableEq β] (H₀ : Graph α β) {e₀ : β}
    (p₀ : E(H₀) → ℝ) (H : Graph γ (Option β)) [Fintype E(H)]
    (hE_H : E(H) = insert none (some '' E(H₀))) {s₁' t₁' : γ}
    (hlink₁ : H.IsLink (some e₀) s₁' t₁') (lIdx rIdx : ℕ)
    {s₂ t₂ : Quotient (subSetoid s₁' t₁' (seq.block lIdx).tt)}
    (hlink_G₁ : (substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt).IsLink (Sum.inl none)
      s₂ t₂)
    [instFG₁ : Fintype E(substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt)]
    [instFG₂ : Fintype E(substituteEdge
      (substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt)
      (Sum.inl none) s₂ t₂ (seq.block rIdx).tt)]
    (ihL : ∀ {f₀ : Option β}, f₀ ∈ E(H) → ∀ {u v : γ}, H.IsLink f₀ u v →
      ∀ (q₀ : E(H) → ℝ) [Fintype E(substituteEdge H f₀ u v (seq.block lIdx).tt)],
        (substituteEdge H f₀ u v (seq.block lIdx).tt).allTerminalReliability
          (substituteProb H f₀ u v (seq.block lIdx).tt q₀ (seq.blockEdgeProb p lIdx)) =
        seq.treeOmegaProd p lIdx *
          H.allTerminalReliability (fun f ↦ if f.1 = f₀ then spRelY seq p lIdx else q₀ f))
    (ihR : ∀ [DecidableEq (Option β ⊕ (seq.block lIdx).E)]
      {f₀ : Option β ⊕ (seq.block lIdx).E},
      f₀ ∈ E(substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt) →
      ∀ {u v : Quotient (subSetoid s₁' t₁' (seq.block lIdx).tt)},
      (substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt).IsLink f₀ u v →
      ∀ (q₀ : E(substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt) → ℝ)
        [Fintype E(substituteEdge
          (substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt) f₀ u v (seq.block rIdx).tt)],
        (substituteEdge
            (substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt)
            f₀ u v (seq.block rIdx).tt).allTerminalReliability
          (substituteProb _ f₀ u v (seq.block rIdx).tt q₀ (seq.blockEdgeProb p rIdx)) =
        seq.treeOmegaProd p rIdx *
          (substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt).allTerminalReliability
            (fun f ↦ if f.1 = f₀ then spRelY seq p rIdx else q₀ f)) :
    let G₁ := substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt
    let p_init0 : E(H) → ℝ := fun e ↦ match e.1, e.2 with
      | none, _ => spRelY seq p rIdx
      | some f, hf => p₀ ⟨f, mem_edgeSet_of_some_mem_insert (hE_H ▸ hf)⟩
    let pG₁ := substituteProb H (some e₀) s₁' t₁' (seq.block lIdx).tt p_init0
      (seq.blockEdgeProb p lIdx)
    (substituteEdge G₁ (Sum.inl none) s₂ t₂ (seq.block rIdx).tt).allTerminalReliability
      (substituteProb G₁ (Sum.inl none) s₂ t₂ (seq.block rIdx).tt pG₁
        (seq.blockEdgeProb p rIdx)) =
    (seq.treeOmegaProd p lIdx * seq.treeOmegaProd p rIdx) *
      H.allTerminalReliability (fun e ↦ match e.1, e.2 with
        | none, _ => spRelY seq p rIdx
        | some f, hf => if f = e₀ then spRelY seq p lIdx
            else p₀ ⟨f, mem_edgeSet_of_some_mem_insert (hE_H ▸ hf)⟩) := by
  classical
  intro G₁ p_init0 pG₁
  let p_upd : E(H) → ℝ := fun e ↦ match e.1, e.2 with
    | none, _ => spRelY seq p rIdx
    | some f, hf => if f = e₀ then spRelY seq p lIdx
        else p₀ ⟨f, mem_edgeSet_of_some_mem_insert (hE_H ▸ hf)⟩
  have hnone_H : (none : Option β) ∈ E(H) := by rw [hE_H]; exact Set.mem_insert none _
  have hsome_H : (some e₀ : Option β) ∈ E(H) := hlink₁.edge_mem
  have hihL := ihL hsome_H hlink₁ p_upd
  have hihR := @ihR (Classical.decEq _) (Sum.inl none) ⟨hnone_H, by simp⟩ _ _ hlink_G₁ pG₁ instFG₂
  dsimp only [G₁]
  have hupd_fn : ∀ {instDec : ∀ f : E(substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt),
      Decidable (f.1 = Sum.inl none)},
      (fun f : E(substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt) ↦
        @ite _ (f.1 = Sum.inl none) (instDec f) (spRelY seq p rIdx) (pG₁ f)) =
      substituteProb H (some e₀) s₁' t₁' (seq.block lIdx).tt p_upd (seq.blockEdgeProb p lIdx) := by
    intro instDec
    ext ⟨e, he⟩
    dsimp only
    cases e with
    | inl o =>
      cases o with
      | none => simp; rfl
      | some f =>
        have hfe : f ≠ e₀ := fun h' ↦ he.2 (congrArg some h')
        simp [pG₁, p_init0, p_upd, hfe]
    | inr g₁ => simp [pG₁]
  rw [hihR]
  have hrel_upd :
      (substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt).allTerminalReliability
        (fun f ↦ @ite _ (f.1 = Sum.inl none) (@Classical.decEq _ f.1 (Sum.inl none))
          (spRelY seq p rIdx) (pG₁ f)) =
      (substituteEdge H (some e₀) s₁' t₁' (seq.block lIdx).tt).allTerminalReliability
        (substituteProb H (some e₀) s₁' t₁' (seq.block lIdx).tt p_upd
          (seq.blockEdgeProb p lIdx)) :=
    congrArg _ (@hupd_fn (fun f ↦ @Classical.decEq _ f.1 (Sum.inl none)))
  rw [hrel_upd, hihL]
  have hp_fn : (fun f : E(H) ↦ if f.1 = some e₀ then spRelY seq p lIdx else p_upd f) = p_upd := by
    ext ⟨e, _⟩
    cases e with
    | none => simp [p_upd]
    | some f =>
      simp only [Option.some.injEq, p_upd]
      split_ifs <;> rfl
  rw [hp_fn]; ring

private lemma mem_edgeSet_block_cast (B₁ B₂ : TwoTerminalBlock)
    (hB : B₁ = B₂) (e : E(B₂.tt.graph)) :
    cast (congrArg TwoTerminalBlock.E hB.symm) e.1 ∈ E(B₁.tt.graph) := by
  subst hB; exact e.2

/-- Inductive edge-replacement theorem: substituting block `r` (`r < 2 * m - 1`) for a non-loop
edge `e₀` in `H₀` scales all-terminal reliability by `seq.treeOmegaProd p r` and sets the
reliability of `e₀` to `spRelY seq p r`. -/
private theorem allTerminalReliability_substituteEdge_block {m : ℕ} (seq : SeriesParallelSeq m)
    {p : Fin m → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) (hr_bound : r < 2 * m - 1)
    {α β : Type*} [DecidableEq β] (H₀ : Graph α β) [Fintype E(H₀)] {e₀ : β} (he₀ : e₀ ∈ E(H₀))
    {s₀ t₀ : α} (hlink₀ : H₀.IsLink e₀ s₀ t₀) (p₀ : E(H₀) → ℝ)
    [instSub : Fintype E(substituteEdge H₀ e₀ s₀ t₀ (seq.block r).tt)] :
    (substituteEdge H₀ e₀ s₀ t₀ (seq.block r).tt).allTerminalReliability
        (substituteProb H₀ e₀ s₀ t₀ (seq.block r).tt p₀ (seq.blockEdgeProb p r)) =
      seq.treeOmegaProd p r *
        H₀.allTerminalReliability (fun f ↦ if f.1 = e₀ then spRelY seq p r else p₀ f) := by
  revert instSub
  induction r using Nat.strong_induction_on generalizing α β H₀ e₀ s₀ t₀ with
  | ind r ih =>
    classical
    intro instSub
    have hcast : ∀ (B : TwoTerminalBlock) (hB : seq.block r = B)
        (instB : Fintype E(substituteEdge H₀ e₀ s₀ t₀ B.tt)),
        (@Graph.allTerminalReliability _ _ (substituteEdge H₀ e₀ s₀ t₀ B.tt) instB
            (substituteProb H₀ e₀ s₀ t₀ B.tt p₀
              (fun e ↦ seq.blockEdgeProb p r
                ⟨cast (congrArg TwoTerminalBlock.E hB.symm) e.1, by cases hB; exact e.2⟩)) =
          seq.treeOmegaProd p r *
            H₀.allTerminalReliability (fun f ↦ if f.1 = e₀ then spRelY seq p r else p₀ f)) →
        (substituteEdge H₀ e₀ s₀ t₀ (seq.block r).tt).allTerminalReliability
            (substituteProb H₀ e₀ s₀ t₀ (seq.block r).tt p₀ (seq.blockEdgeProb p r)) =
          seq.treeOmegaProd p r *
            H₀.allTerminalReliability (fun f ↦ if f.1 = e₀ then spRelY seq p r else p₀ f) := by
      rintro B rfl instB h
      obtain rfl : instSub = instB := Subsingleton.elim _ _
      exact h
    by_cases hr : r < m
    · let B_single : TwoTerminalBlock :=
        { V := Fin 2, E := Unit, tt := Graph.TwoTerminal.singleEdge (0 : Fin 2) 1 (),
          finEdges := singleEdgeBlock.finEdges }
      have hB_single : seq.block r = B_single := (seq.block_of_lt hr).trans rfl
      let instSingle : Fintype E(substituteEdge H₀ e₀ s₀ t₀ B_single.tt) :=
        @Fintype.ofEquiv _ _
          (@instFintypeSum _ _ (@Subtype.fintype _ _ (Classical.decPred _) _)
            B_single.finEdges)
          (subEdgeEquiv H₀ e₀ s₀ t₀ B_single.tt)
      refine hcast B_single hB_single instSingle ?_
      rw [seq.treeOmegaProd_of_lt p hr, one_mul]
      let φ : H₀.Iso (substituteEdge H₀ e₀ s₀ t₀ B_single.tt) :=
        isoSubstituteSingleEdge H₀ he₀ hlink₀
      let p_single : E(B_single.tt.graph) → ℝ := fun e ↦ seq.blockEdgeProb p r
        ⟨cast (congrArg TwoTerminalBlock.E hB_single.symm) e.1,
          mem_edgeSet_block_cast (seq.block r) B_single hB_single e⟩
      have hp_eq : (fun f : E(H₀) ↦
          substituteProb H₀ e₀ s₀ t₀ B_single.tt p₀ p_single (φ.edgeEquiv f)) =
          (fun f : E(H₀) ↦ if f.1 = e₀ then spRelY seq p r else p₀ f) := by
        ext ⟨f, hf⟩; by_cases hfe : f = e₀
        · subst hfe
          have heq_e := isoSubstituteSingleEdge_edgeEquiv_apply_eq H₀ he₀ hlink₀
          rw [heq_e, substituteProb_inr, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          simp only [p_single, SeriesParallelSeq.blockEdgeProb_eq_comp_blockLeafIdx,
            SeriesParallelSeq.blockLeafIdx_of_lt seq hr, spRelY_base seq p hr]
        · have hne_e : φ.edgeEquiv ⟨f, hf⟩ = ⟨Sum.inl f, ⟨hf, hfe⟩⟩ :=
            isoSubstituteSingleEdge_edgeEquiv_apply_ne H₀ he₀ hlink₀ hf hfe
          rw [hne_e]
          change p₀ ⟨f, hf⟩ = if f = e₀ then spRelY seq p r else p₀ ⟨f, hf⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfe)]
      have hiso_rel := @Graph.Iso.allTerminalReliability_eq _ _ _ _ H₀
        (substituteEdge H₀ e₀ s₀ t₀ B_single.tt) inferInstance instSingle φ
        (substituteProb H₀ e₀ s₀ t₀ B_single.tt p₀ p_single)
      rw [← hp_eq, hiso_rel]
    · have hi : r - m < m - 1 := by omega
      have heq : r = m + (r - m) := by omega
      have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
      have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
      set s := seq.steps (r - m)
      have hb : seq.block r = match s.op with
        | .parallel => parallelBlock (seq.block s.leftIdx) (seq.block s.rightIdx)
        | .series => seriesBlock (seq.block s.leftIdx) (seq.block s.rightIdx) := by
        rw [heq, seq.block_of_step hi]; rfl
      cases hop : s.op
      · have hop' : (seq.steps (r - m)).op = .parallel := hop
        have hb_par : seq.block r = parallelBlock (seq.block s.leftIdx) (seq.block s.rightIdx) :=
          by rw [hb, hop']
        let instParSub : Fintype E(substituteEdge H₀ e₀ s₀ t₀
            (parallelBlock (seq.block s.leftIdx) (seq.block s.rightIdx)).tt) :=
          Fintype.ofEquiv _ (subEdgeEquiv H₀ e₀ s₀ t₀
            (parallelBlock (seq.block s.leftIdx) (seq.block s.rightIdx)).tt)
        refine hcast (parallelBlock (seq.block s.leftIdx) (seq.block s.rightIdx)) hb_par
          instParSub ?_
        have hY : spRelY seq p r =
            Graph.parallelReductionProb (spRelY seq p s.leftIdx) (spRelY seq p s.rightIdx) := by
          conv_lhs => rw [heq]; exact spRelY_step_parallel seq p hi hop'
        have hOm : seq.treeOmegaProd p r =
            seq.treeOmegaProd p s.leftIdx * seq.treeOmegaProd p s.rightIdx := by
          conv_lhs => rw [heq]
          rw [seq.treeOmegaProd_of_step p hi, spRelOmega_step_parallel seq p hi hop', one_mul]
        rw [hY, hOm]
        let Hpar := parDupGraph H₀ hlink₀.left_mem hlink₀.right_mem
        let instHpar : Fintype E(Hpar) :=
          Fintype.ofEquiv _ (parDupEdgeEquiv H₀ hlink₀.left_mem hlink₀.right_mem)
        let φ : (substituteEdge H₀ e₀ s₀ t₀
              (parallelBlock (seq.block s.leftIdx) (seq.block s.rightIdx)).tt).Iso
            (substituteEdge (substituteEdge Hpar (some e₀) s₀ t₀ (seq.block s.leftIdx).tt)
              (Sum.inl none) (Quotient.mk _ (Sum.inl s₀)) (Quotient.mk _ (Sum.inl t₀))
              (seq.block s.rightIdx).tt) :=
          isoSubstituteParallel H₀ e₀ hlink₀.left_mem hlink₀.right_mem
            (seq.block s.leftIdx).tt (seq.block s.rightIdx).tt
        let instParMid : Fintype E(substituteEdge Hpar (some e₀) s₀ t₀ (seq.block s.leftIdx).tt) :=
          @Fintype.ofEquiv _ _
            (@instFintypeSum _ _ (@Subtype.fintype _ _ (Classical.decPred _) instHpar)
              (seq.block s.leftIdx).finEdges)
            (subEdgeEquiv Hpar (some e₀) s₀ t₀ (seq.block s.leftIdx).tt)
        let instParTgt : Fintype E(substituteEdge
            (substituteEdge Hpar (some e₀) s₀ t₀ (seq.block s.leftIdx).tt)
            (Sum.inl none) (Quotient.mk _ (Sum.inl s₀)) (Quotient.mk _ (Sum.inl t₀))
            (seq.block s.rightIdx).tt) :=
          @Fintype.ofEquiv _ _
            (@instFintypeSum _ _ (@Subtype.fintype _ _ (Classical.decPred _) instParMid)
              (seq.block s.rightIdx).finEdges)
            (subEdgeEquiv _ (Sum.inl none) _ _ (seq.block s.rightIdx).tt)
        have hp_pull :
            (fun e : E(substituteEdge H₀ e₀ s₀ t₀
                (parallelBlock (seq.block s.leftIdx) (seq.block s.rightIdx)).tt) ↦
              substituteProb (substituteEdge Hpar (some e₀) s₀ t₀ (seq.block s.leftIdx).tt)
                (Sum.inl none) (Quotient.mk _ (Sum.inl s₀)) (Quotient.mk _ (Sum.inl t₀))
                (seq.block s.rightIdx).tt
                (substituteProb Hpar (some e₀) s₀ t₀ (seq.block s.leftIdx).tt
                  (fun e ↦ match e.1, e.2 with
                    | none, _ => spRelY seq p s.rightIdx
                    | some f, hf => p₀ ⟨f, mem_edgeSet_of_some_mem_insert hf⟩)
                  (seq.blockEdgeProb p s.leftIdx))
                (seq.blockEdgeProb p s.rightIdx) (φ.edgeEquiv e)) =
            substituteProb H₀ e₀ s₀ t₀
                (parallelBlock (seq.block s.leftIdx) (seq.block s.rightIdx)).tt p₀
              (fun e ↦ seq.blockEdgeProb p r
                ⟨cast (congrArg TwoTerminalBlock.E hb_par.symm) e.1,
                  mem_edgeSet_block_cast (seq.block r)
                    (parallelBlock (seq.block s.leftIdx) (seq.block s.rightIdx)) hb_par e⟩) := by
          ext ⟨e₁, he₁⟩; rcases e₁ with f | (g₁ | g₂)
          · rfl
          · exact (SeriesParallelSeq.blockEdgeProb_step_inl seq p hr hi
              (parallelBlock (seq.block s.leftIdx) (seq.block s.rightIdx)) hb_par rfl
              g₁ he₁ _).symm
          · exact (SeriesParallelSeq.blockEdgeProb_step_inr seq p hr hi
              (parallelBlock (seq.block s.leftIdx) (seq.block s.rightIdx)) hb_par rfl
              g₂ he₁ _).symm
        have h2step := @substituteEdge_two_step_rel m seq p _ _ _ _ H₀ e₀ p₀ Hpar instHpar rfl
          _ _ ((parDupGraph_isLink_some H₀ hlink₀.left_mem hlink₀.right_mem e₀ s₀ t₀).mpr hlink₀)
          s.leftIdx s.rightIdx _ _
          ⟨by simp, s₀, t₀, rfl, rfl⟩ instParMid instParTgt
          (fun {f₀} hf₀ {u v} hlG q₀ _ ↦
            @ih s.leftIdx hl (by omega) _ _ _ Hpar instHpar _ hf₀ _ _ hlG q₀ _)
          (fun [instDec : DecidableEq (Option β ⊕ (seq.block s.leftIdx).E)]
              {f₀} hf₀ {u v} hlG q₀ _ ↦
            @ih s.rightIdx hr' (by omega) _ _ instDec
              (substituteEdge Hpar (some e₀) s₀ t₀ (seq.block s.leftIdx).tt) instParMid
              _ hf₀ _ _ hlG q₀ _)
        dsimp only at h2step
        have hpar_eq := @allTerminalReliability_parDupGraph _ _ _ H₀ _ _ he₀ _ _ hlink₀ p₀ instHpar
          (spRelY seq p s.leftIdx) (spRelY seq p s.rightIdx)
        rw [← hp_pull,
          @Graph.Iso.allTerminalReliability_eq _ _ _ _ _ _ instParSub instParTgt φ,
          h2step]
        congr 1
        dsimp only [Hpar] at hpar_eq ⊢
        convert hpar_eq using 2
        ext ⟨e, he⟩; cases e <;> rfl
      · have hop' : (seq.steps (r - m)).op = .series := hop
        have hb_ser : seq.block r = seriesBlock (seq.block s.leftIdx) (seq.block s.rightIdx) :=
          by rw [hb, hop']
        let instSerSub : Fintype E(substituteEdge H₀ e₀ s₀ t₀
            (seriesBlock (seq.block s.leftIdx) (seq.block s.rightIdx)).tt) :=
          Fintype.ofEquiv _ (subEdgeEquiv H₀ e₀ s₀ t₀
            (seriesBlock (seq.block s.leftIdx) (seq.block s.rightIdx)).tt)
        refine hcast (seriesBlock (seq.block s.leftIdx) (seq.block s.rightIdx)) hb_ser
          instSerSub ?_
        have hY : spRelY seq p r =
            Graph.seriesReductionProb (spRelY seq p s.leftIdx) (spRelY seq p s.rightIdx) := by
          conv_lhs => rw [heq]; exact spRelY_step_series seq p hi hop'
        have hOm : seq.treeOmegaProd p r =
            Graph.parallelReductionProb (spRelY seq p s.leftIdx) (spRelY seq p s.rightIdx) *
              (seq.treeOmegaProd p s.leftIdx * seq.treeOmegaProd p s.rightIdx) := by
          conv_lhs => rw [heq]
          rw [seq.treeOmegaProd_of_step p hi, spRelOmega_step_series seq p hi hop']
        rw [hY, hOm]
        let Hser := serSubGraph H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem
        let instHser : Fintype E(Hser) :=
          Fintype.ofEquiv _ (serSubEdgeEquiv H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem)
        let φ : (substituteEdge H₀ e₀ s₀ t₀
              (seriesBlock (seq.block s.leftIdx) (seq.block s.rightIdx)).tt).Iso
            (substituteEdge (substituteEdge Hser (some e₀) (some s₀) none (seq.block s.leftIdx).tt)
              (Sum.inl none) (Quotient.mk _ (Sum.inl none)) (Quotient.mk _ (Sum.inl (some t₀)))
              (seq.block s.rightIdx).tt) :=
          isoSubstituteSeries H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem
            (seq.block s.leftIdx).tt (seq.block s.rightIdx).tt
        let instSerMid : Fintype E(substituteEdge Hser (some e₀) (some s₀) none
            (seq.block s.leftIdx).tt) :=
          @Fintype.ofEquiv _ _
            (@instFintypeSum _ _ (@Subtype.fintype _ _ (Classical.decPred _) instHser)
              (seq.block s.leftIdx).finEdges)
            (subEdgeEquiv Hser (some e₀) (some s₀) none (seq.block s.leftIdx).tt)
        let instSerTgt : Fintype E(substituteEdge
            (substituteEdge Hser (some e₀) (some s₀) none (seq.block s.leftIdx).tt)
            (Sum.inl none) (Quotient.mk _ (Sum.inl none)) (Quotient.mk _ (Sum.inl (some t₀)))
            (seq.block s.rightIdx).tt) :=
          @Fintype.ofEquiv _ _
            (@instFintypeSum _ _ (@Subtype.fintype _ _ (Classical.decPred _) instSerMid)
              (seq.block s.rightIdx).finEdges)
            (subEdgeEquiv _ (Sum.inl none) _ _ (seq.block s.rightIdx).tt)
        have hp_pull :
            (fun e : E(substituteEdge H₀ e₀ s₀ t₀
                (seriesBlock (seq.block s.leftIdx) (seq.block s.rightIdx)).tt) ↦
              substituteProb (substituteEdge Hser (some e₀) (some s₀) none (seq.block s.leftIdx).tt)
                (Sum.inl none) (Quotient.mk _ (Sum.inl none)) (Quotient.mk _ (Sum.inl (some t₀)))
                (seq.block s.rightIdx).tt
                (substituteProb Hser (some e₀) (some s₀) none (seq.block s.leftIdx).tt
                  (fun e ↦ match e.1, e.2 with
                    | none, _ => spRelY seq p s.rightIdx
                    | some f, hf => p₀ ⟨f, mem_edgeSet_of_some_mem_insert hf⟩)
                  (seq.blockEdgeProb p s.leftIdx))
                (seq.blockEdgeProb p s.rightIdx) (φ.edgeEquiv e)) =
            substituteProb H₀ e₀ s₀ t₀
                (seriesBlock (seq.block s.leftIdx) (seq.block s.rightIdx)).tt p₀
              (fun e ↦ seq.blockEdgeProb p r
                ⟨cast (congrArg TwoTerminalBlock.E hb_ser.symm) e.1,
                  mem_edgeSet_block_cast (seq.block r)
                    (seriesBlock (seq.block s.leftIdx) (seq.block s.rightIdx)) hb_ser e⟩) := by
          ext ⟨e₁, he₁⟩; rcases e₁ with f | (g₁ | g₂)
          · rfl
          · exact (SeriesParallelSeq.blockEdgeProb_step_inl seq p hr hi
              (seriesBlock (seq.block s.leftIdx) (seq.block s.rightIdx)) hb_ser rfl
              g₁ he₁ _).symm
          · exact (SeriesParallelSeq.blockEdgeProb_step_inr seq p hr hi
              (seriesBlock (seq.block s.leftIdx) (seq.block s.rightIdx)) hb_ser rfl
              g₂ he₁ _).symm
        have h2step := @substituteEdge_two_step_rel m seq p _ _ _ _ H₀ e₀ p₀ Hser instHser rfl
          _ _ (serSubGraph_isLink_some_self H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem)
          s.leftIdx s.rightIdx _ _
          ⟨by simp, none, some t₀, rfl, rfl⟩ instSerMid instSerTgt
          (fun {f₀} hf₀ {u v} hlG q₀ _ ↦
            @ih s.leftIdx hl (by omega) _ _ _ Hser instHser _ hf₀ _ _ hlG q₀ _)
          (fun [instDec : DecidableEq (Option β ⊕ (seq.block s.leftIdx).E)]
              {f₀} hf₀ {u v} hlG q₀ _ ↦
            @ih s.rightIdx hr' (by omega) _ _ instDec
              (substituteEdge Hser (some e₀) (some s₀) none (seq.block s.leftIdx).tt) instSerMid
              _ hf₀ _ _ hlG q₀ _)
        dsimp only at h2step
        have hser := @allTerminalReliability_serSubGraph _ _ _ H₀ _ _ he₀ _ _ hlink₀ p₀ instHser
          (spRelY seq p s.leftIdx) (spRelY seq p s.rightIdx)
          (spRelY_mem_Icc seq hp s.leftIdx) (spRelY_mem_Icc seq hp s.rightIdx)
        rw [← hp_pull,
          @Graph.Iso.allTerminalReliability_eq _ _ _ _ _ _ instSerSub instSerTgt φ]
        convert h2step.trans _ using 2
        · ext ⟨e, he⟩; rcases e with ((_ | f) | g₁) | g₂ <;> rfl
        · dsimp only [Hser] at hser ⊢
          rw [show (serSubGraph H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem).allTerminalReliability
                _ =
              Graph.parallelReductionProb (spRelY seq p s.leftIdx) (spRelY seq p s.rightIdx) *
                H₀.allTerminalReliability _ from by
            convert hser using 2
            ext ⟨e, he⟩; cases e <;> rfl]
          ring

namespace SeriesParallelSeq

/-- **Exact Reliability Theorem on the constructed root block**: for any series-parallel
construction sequence `seq` and elementary reliabilities `p ∈ [0, 1]^m`, the all-terminal
reliability of `seq.rootBlock.tt.graph` equals `algComputeReliability seq p`. -/
theorem allTerminalReliability_rootBlock {m : ℕ} (seq : SeriesParallelSeq m) {p : Fin m → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) :
    seq.rootBlock.tt.graph.allTerminalReliability (seq.rootEdgeProb p) =
      algComputeReliability seq p := by
  classical
  have hcast : ∀ (B₀ : TwoTerminalBlock) (hB₀ : seq.rootBlock = B₀),
      B₀.tt.graph.allTerminalReliability
        (fun e ↦ seq.blockEdgeProb p (2 * m - 2)
          ⟨cast (congrArg TwoTerminalBlock.E hB₀.symm) e.1, by cases hB₀; exact e.2⟩) =
        algComputeReliability seq p →
      seq.rootBlock.tt.graph.allTerminalReliability (seq.rootEdgeProb p) =
        algComputeReliability seq p := by
    rintro B₀ rfl h; exact h
  refine hcast (seq.block (2 * m - 2)) rfl ?_
  simp only [cast_eq]
  let B := (seq.block (2 * m - 2)).tt
  let H₀ := Graph.banana B.src B.snk ({()} : Set Unit)
  have hB : B.src ≠ B.snk := seq.block_src_ne_snk (2 * m - 2)
  let φ : B.graph.Iso (substituteEdge H₀ () B.src B.snk B) := isoSubstituteBanana hB
  let : Fintype E(substituteEdge H₀ () B.src B.snk B) :=
    Fintype.ofEquiv _ (subEdgeEquiv H₀ () B.src B.snk B)
  have hbound : 2 * m - 2 < 2 * m - 1 := by have := seq.one_le; omega
  have hsub := allTerminalReliability_substituteEdge_block seq hp (2 * m - 2) hbound H₀
    (e₀ := ()) (s₀ := B.src) (t₀ := B.snk) (by simp [H₀]) (by simp [H₀]) (fun _ ↦ 0)
  have hban := Graph.allTerminalReliability_banana_singleton hB ()
    (fun _ : E(H₀) ↦ spRelY seq p (2 * m - 2))
  have hfn : (fun f : E(H₀) ↦ if f.1 = () then spRelY seq p (2 * m - 2) else 0) =
      (fun _ : E(H₀) ↦ spRelY seq p (2 * m - 2)) := by ext ⟨f, _⟩; cases f; rfl
  have hp_eq : (fun e : E(B.graph) ↦ substituteProb H₀ () B.src B.snk B (fun _ ↦ 0)
      (seq.blockEdgeProb p (2 * m - 2)) (φ.edgeEquiv e)) = seq.blockEdgeProb p (2 * m - 2) := by
    ext e; rfl
  have hrel_eq : B.graph.allTerminalReliability (seq.blockEdgeProb p (2 * m - 2)) =
      (substituteEdge H₀ () B.src B.snk B).allTerminalReliability
        (substituteProb H₀ () B.src B.snk B (fun _ ↦ 0) (seq.blockEdgeProb p (2 * m - 2))) := by
    rw [← hp_eq]; exact Graph.Iso.allTerminalReliability_eq φ _
  change B.graph.allTerminalReliability (seq.blockEdgeProb p (2 * m - 2)) = _
  rw [hrel_eq, hsub, hfn, hban, algComputeReliability_def, prod_spRelOmega_eq_treeOmegaProd seq p]
  ring

end SeriesParallelSeq

/-- **Exact Reliability Theorem for Series-Parallel Graphs** (Section 2, Algorithm 1):
if `G` is constructed by `seq : SeriesParallelSeq m` (`φ : G.Iso seq.rootBlock.tt.graph`) and
`p : Fin m → [0, 1]` are the elementary link reliabilities, then
$\mathcal{R}_G(p) = Y_{2|E|-1} \cdot \prod_{i=1}^{2|E|-1} \Omega_i$. -/
theorem IsSeriesParallelWith.allTerminalReliability_eq {α β : Type*} {m : ℕ}
    {seq : SeriesParallelSeq m} {G : Graph α β} [Fintype E(G)]
    (φ : G.Iso seq.rootBlock.tt.graph) {p : Fin m → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) :
    G.allTerminalReliability (fun e ↦ seq.rootEdgeProb p (φ.edgeEquiv e)) =
      algComputeReliability seq p := by
  rw [Graph.Iso.allTerminalReliability_eq φ (seq.rootEdgeProb p)]
  exact seq.allTerminalReliability_rootBlock hp

/-! ### 5. Concrete 3-Edge Series-Parallel Multigraph Witness -/

/-- Step function for a 3-edge series-parallel construction: first merge edges `0` and `1` in
parallel to form block `3`, then merge block `3` and edge `2` in series to form block `4`. -/
def threeEdgeSPSteps : ℕ → SeriesParallelStep
  | 0 => ⟨0, 1, .parallel⟩ | _ => ⟨3, 2, .series⟩

@[simp] theorem threeEdgeSPSteps_zero : threeEdgeSPSteps 0 = ⟨0, 1, .parallel⟩ := rfl

@[simp] theorem threeEdgeSPSteps_one : threeEdgeSPSteps 1 = ⟨3, 2, .series⟩ := rfl

/-- Valid series-parallel construction sequence on `m = 3` edges (`(0 +_P 1) +_S 2`). -/
def threeEdgeSPSeq : SeriesParallelSeq 3 where
  one_le := by decide
  steps := threeEdgeSPSteps
  left_mem i hi := by interval_cases i <;> decide
  right_mem i hi := by interval_cases i <;> decide
  ne_idx i hi := by interval_cases i <;> decide

@[simp] theorem threeEdgeSPSeq_steps : threeEdgeSPSeq.steps = threeEdgeSPSteps := rfl

/-- Concrete 3-edge series-parallel multigraph on `Fin 3` with parallel edges `0, 1` between
vertices `0` and `1` and series edge `2` between vertices `1` and `2`. -/
def threeEdgeSPGraph : Graph (Fin 3) (Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    if e = 0 then s(x, y) = s(0, 1) else if e = 1 then s(x, y) = s(0, 1) else s(x, y) = s(1, 2)
  isLink_symm e _ :=
    { symm _ _ := fun hs ↦ by
        fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          ↓reduceIte] at hs ⊢ <;> exact Sym2.eq_swap.trans hs }
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h h' := by
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte] at h h' <;> exact sym2_eq_or_eq_of_eq (h.trans h'.symm)
  edge_mem_iff_exists_isLink e := by
    fin_cases e <;>
      first | exact ⟨fun _ ↦ ⟨0, 1, by decide⟩, fun _ ↦ Set.mem_univ _⟩
            | exact ⟨fun _ ↦ ⟨1, 2, by decide⟩, fun _ ↦ Set.mem_univ _⟩

/-- `threeEdgeSPGraph` is isomorphic to `threeEdgeSPSeq.rootBlock.tt.graph`. -/
noncomputable def threeEdgeSPGraph_iso_rootBlock :
    threeEdgeSPGraph.Iso threeEdgeSPSeq.rootBlock.tt.graph := by
  classical
  have hb3 : threeEdgeSPSeq.block 3 = parallelBlock singleEdgeBlock singleEdgeBlock := by
    simpa [threeEdgeSPSeq, threeEdgeSPSteps, SeriesParallelSeq.block_of_lt] using
      threeEdgeSPSeq.block_of_step (i := 0) (by decide)
  have hb4 : threeEdgeSPSeq.rootBlock =
      seriesBlock (threeEdgeSPSeq.block 3) singleEdgeBlock := by
    rw [SeriesParallelSeq.rootBlock_def]
    simpa [threeEdgeSPSeq, threeEdgeSPSteps, SeriesParallelSeq.block_of_lt] using
      threeEdgeSPSeq.block_of_step (i := 1) (by decide)
  let E0 := Graph.TwoTerminal.singleEdge (0 : Fin 2) 1 ()
  let B3 := Graph.TwoTerminal.parallelComp E0 E0
  let B4 := Graph.TwoTerminal.seriesComp B3 E0
  let mk3 := Quotient.mk (Graph.TwoTerminal.parallelSetoid E0 E0)
  let mk4 := Quotient.mk (Graph.TwoTerminal.seriesSetoid B3 E0)
  let v0 : V(B4.graph) := ⟨mk4 (Sum.inl (mk3 (Sum.inl (0 : Fin 2)))),
    ⟨Sum.inl (mk3 (Sum.inl (0 : Fin 2))), rfl, ⟨Sum.inl (0 : Fin 2), rfl, by simp [E0]⟩⟩⟩
  let v1 : V(B4.graph) := ⟨mk4 (Sum.inl (mk3 (Sum.inl (1 : Fin 2)))),
    ⟨Sum.inl (mk3 (Sum.inl (1 : Fin 2))), rfl, ⟨Sum.inl (1 : Fin 2), rfl, by simp [E0]⟩⟩⟩
  let v2 : V(B4.graph) := ⟨mk4 (Sum.inr (1 : Fin 2)), ⟨Sum.inr (1 : Fin 2), rfl, by simp [E0]⟩⟩
  have h_mid : mk4 (Sum.inl (mk3 (Sum.inl (1 : Fin 2)))) = mk4 (Sum.inr (0 : Fin 2)) :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
  have h_par0 : mk3 (Sum.inl (0 : Fin 2)) = mk3 (Sum.inr (0 : Fin 2)) :=
    Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩))
  have h_par1 : mk3 (Sum.inl (1 : Fin 2)) = mk3 (Sum.inr (1 : Fin 2)) :=
    Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
  let toB4_3 : Fin 2 ⊕ Fin 2 → Fin 3
    | Sum.inl x => if x = 0 then 0 else 1 | Sum.inr x => if x = 0 then 0 else 1
  have htoB4_3 : ∀ a b, (Graph.TwoTerminal.parallelSetoid E0 E0) a b → toB4_3 a = toB4_3 b := by
    intro a b hab; change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  let toFin3 : Quotient (Graph.TwoTerminal.parallelSetoid E0 E0) ⊕ Fin 2 → Fin 3
    | Sum.inl q => Quotient.lift toB4_3 htoB4_3 q | Sum.inr y => if y = 0 then 1 else 2
  have htoFin3 : ∀ a b, (Graph.TwoTerminal.seriesSetoid B3 E0) a b → toFin3 a = toFin3 b := by
    intro a b hab; change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩; simp [B3, E0, toFin3, toB4_3]
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  have hB4_iff : ∀ (e : (Unit ⊕ Unit) ⊕ Unit) (p q : V(B4.graph)),
      B4.graph.IsLink e p q ↔
        match e with
        | Sum.inl (Sum.inl ()) => s(p, q) = s(v0, v1)
        | Sum.inl (Sum.inr ()) => s(p, q) = s(v0, v1)
        | Sum.inr () => s(p, q) = s(v1, v2) := by
    rintro ((_ | _) | _) p q
    · refine ⟨?_, fun hs ↦ ⟨mk3 (Sum.inl 0), mk3 (Sum.inl 1), ⟨0, 1, by simp [E0], rfl⟩,
        by simp [Subtype.ext_iff, v0, v1] at hs ⊢; tauto⟩⟩
      rintro ⟨a, b, ⟨u, v, ⟨-, huv⟩, hab⟩, hs⟩
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp [Subtype.ext_iff, v0, v1] at hs ⊢; tauto)
    · refine ⟨?_, fun hs ↦ ⟨mk3 (Sum.inr 0), mk3 (Sum.inr 1), ⟨0, 1, by simp [E0], rfl⟩,
        by simp [Subtype.ext_iff, v0, v1, h_par0, h_par1] at hs ⊢; tauto⟩⟩
      rintro ⟨a, b, ⟨u, v, ⟨-, huv⟩, hab⟩, hs⟩
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp [Subtype.ext_iff, v0, v1, h_par0, h_par1] at hs ⊢; tauto)
    · refine ⟨?_, fun hs ↦ ⟨0, 1, by simp [E0],
        by simp [Subtype.ext_iff, v1, v2, h_mid] at hs ⊢; tauto⟩⟩
      rintro ⟨u, v, ⟨-, huv⟩, hs⟩
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp [Subtype.ext_iff, v1, v2, h_mid] at hs ⊢; tauto)
  let vFin : Fin 3 → V(B4.graph) | 0 => v0 | 1 => v1 | 2 => v2
  let eB4 : Fin 3 → E(B4.graph)
    | 0 => ⟨Sum.inl (Sum.inl ()), by simp [B4, B3, E0]⟩
    | 1 => ⟨Sum.inl (Sum.inr ()), by simp [B4, B3, E0]⟩
    | 2 => ⟨Sum.inr (), by simp [B4, E0]⟩
  have hv_ne {u v : ↑V(B4.graph)} (h : u = v) :
      Quotient.lift toFin3 htoFin3 u.1 = Quotient.lift toFin3 htoFin3 v.1 :=
    congrArg (Quotient.lift toFin3 htoFin3) (congrArg Subtype.val h)
  have hv0 : Quotient.lift toFin3 htoFin3 v0.1 = 0 := by simp [v0, mk4, mk3, toFin3, toB4_3]
  have hv1 : Quotient.lift toFin3 htoFin3 v1.1 = 1 := by simp [v1, mk4, mk3, toFin3, toB4_3]
  have hv2 : Quotient.lift toFin3 htoFin3 v2.1 = 2 := by simp [v2, mk4, toFin3]
  let φB4 : threeEdgeSPGraph.Iso B4.graph :=
    { vertexEquiv :=
        { toFun := fun ⟨x, _⟩ ↦ vFin x
          invFun := fun ⟨q, _⟩ ↦ ⟨Quotient.lift toFin3 htoFin3 q, Set.mem_univ _⟩
          left_inv := fun ⟨x, _⟩ ↦ by fin_cases x <;> rfl
          right_inv := fun ⟨q, _⟩ ↦ by
            ext; induction q using Quotient.ind with
            | _ z => rcases z with q3 | y
                     · induction q3 using Quotient.ind with
                       | _ w => rcases w with x | x <;> dsimp [vFin, toFin3, toB4_3] <;>
                           fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
                             ↓reduceIte] <;>
                           first | rfl | exact congrArg (fun u ↦ mk4 (Sum.inl u)) h_par0
                                 | exact congrArg (fun u ↦ mk4 (Sum.inl u)) h_par1
                     · dsimp [vFin, toFin3]; fin_cases y
                       · exact h_mid
                       · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte]; rfl }
      edgeEquiv :=
        { toFun := fun ⟨e, _⟩ ↦ eB4 e
          invFun := fun ⟨e, _⟩ ↦ match e with
            | Sum.inl (Sum.inl ()) => ⟨0, Set.mem_univ _⟩
            | Sum.inl (Sum.inr ()) => ⟨1, Set.mem_univ _⟩
            | Sum.inr () => ⟨2, Set.mem_univ _⟩
          left_inv := fun ⟨e, _⟩ ↦ by fin_cases e <;> rfl
          right_inv := fun ⟨e, _⟩ ↦ by rcases e with (⟨⟩ | ⟨⟩) | ⟨⟩ <;> rfl }
      map_isLink_iff := fun ⟨e, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
        change B4.graph.IsLink (eB4 e).1 (vFin x).1 (vFin y).1 ↔ threeEdgeSPGraph.IsLink e x y
        rw [hB4_iff]
        fin_cases e <;> fin_cases x <;> fin_cases y <;>
          simp only [eB4, vFin, threeEdgeSPGraph, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
          first
          | exact ⟨fun _ ↦ Sym2.eq_swap, fun _ ↦ Sym2.eq_swap⟩
          | (refine ⟨fun h ↦ False.elim ?_, fun h ↦ by simp at h⟩
             rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
             first
             | (have := hv_ne h1; simp only [hv0, hv1, hv2] at this; exact absurd this (by decide))
             | (have := hv_ne h2; simp only [hv0, hv1, hv2] at this; exact absurd this (by decide)))
    }
  have hcast : ∀ (B : TwoTerminalBlock),
      seriesBlock (parallelBlock singleEdgeBlock singleEdgeBlock) singleEdgeBlock = B →
        threeEdgeSPGraph.Iso B.tt.graph := by rintro B rfl; exact φB4
  exact hcast threeEdgeSPSeq.rootBlock (hb4.trans (by rw [hb3])).symm

/-- **Concrete 3-edge series-parallel multigraph witness**: `threeEdgeSPGraph` is series-parallel
with component-forest count `(activeForest 3 threeEdgeSPSteps 2).card = 1` (`3 - 2 = 1`), and for
initial edge reliabilities `p_init = (1/2, 1/3, 3/4)` its all-terminal reliability equals both
`algComputeReliability threeEdgeSPSeq p_init` and `(1 - (1 - 1/2)(1 - 1/3)) * (3/4) = 1/2`. -/
theorem exists_threeEdge_seriesParallel_witness :
    (activeForest 3 threeEdgeSPSteps 2).card = 1 ∧
    IsSeriesParallel threeEdgeSPGraph ∧
    ∃ (inst : Fintype E(threeEdgeSPGraph)) (p_init : Fin 3 → ℝ) (p : E(threeEdgeSPGraph) → ℝ),
      (∀ i, p_init i ∈ Set.Icc (0 : ℝ) 1) ∧
      @Graph.allTerminalReliability _ _ threeEdgeSPGraph inst p =
        algComputeReliability threeEdgeSPSeq p_init ∧
      @Graph.allTerminalReliability _ _ threeEdgeSPGraph inst p = 1 / 2 := by
  let inst : Fintype E(threeEdgeSPGraph) :=
    Fintype.ofEquiv (Fin 3) (Equiv.Set.univ (Fin 3)).symm
  let p_init : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 / 2 | 1 => 1 / 3 | 2 => 3 / 4
  have hp_init : ∀ i, p_init i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> simp [p_init] <;> norm_num
  let p : E(threeEdgeSPGraph) → ℝ := fun e ↦
    threeEdgeSPSeq.rootEdgeProb p_init (threeEdgeSPGraph_iso_rootBlock.edgeEquiv e)
  have hrel := IsSeriesParallelWith.allTerminalReliability_eq threeEdgeSPGraph_iso_rootBlock hp_init
  have hstep0 : threeEdgeSPSeq.steps 0 = ⟨0, 1, .parallel⟩ := rfl
  have hstep1 : threeEdgeSPSeq.steps 1 = ⟨3, 2, .series⟩ := rfl
  have hy0 : spRelY threeEdgeSPSeq p_init 0 = 1 / 2 := spRelY_base _ _ (by decide)
  have hy1 : spRelY threeEdgeSPSeq p_init 1 = 1 / 3 := spRelY_base _ _ (by decide)
  have hy2 : spRelY threeEdgeSPSeq p_init 2 = 3 / 4 := spRelY_base _ _ (by decide)
  have hy3 : spRelY threeEdgeSPSeq p_init 3 = 2 / 3 := by
    have := spRelY_step_parallel threeEdgeSPSeq p_init (i := 0) (by decide) (by rw [hstep0])
    simp only [hstep0, hy0, hy1, Graph.parallelReductionProb_def] at this; linarith
  have hy4 : spRelY threeEdgeSPSeq p_init 4 = 6 / 11 := by
    have := spRelY_step_series threeEdgeSPSeq p_init (i := 1) (by decide) (by rw [hstep1])
    simp only [hstep1, hy3, hy2, Graph.seriesReductionProb_def] at this
    norm_num at this; exact this
  have ho0 : spRelOmega threeEdgeSPSeq p_init 0 = 1 := spRelOmega_base _ _ (by decide)
  have ho1 : spRelOmega threeEdgeSPSeq p_init 1 = 1 := spRelOmega_base _ _ (by decide)
  have ho2 : spRelOmega threeEdgeSPSeq p_init 2 = 1 := spRelOmega_base _ _ (by decide)
  have ho3 : spRelOmega threeEdgeSPSeq p_init 3 = 1 :=
    spRelOmega_step_parallel threeEdgeSPSeq p_init (i := 0) (by decide) (by rw [hstep0])
  have ho4 : spRelOmega threeEdgeSPSeq p_init 4 = 11 / 12 := by
    have := spRelOmega_step_series threeEdgeSPSeq p_init (i := 1) (by decide) (by rw [hstep1])
    simp only [hstep1, hy3, hy2, Graph.parallelReductionProb_def] at this; linarith
  have hval : algComputeReliability threeEdgeSPSeq p_init = 1 / 2 := by
    rw [algComputeReliability_def, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [hy4, ho0, ho1, ho2, ho3, ho4]; norm_num
  exact ⟨card_activeForest threeEdgeSPSeq 2 le_rfl,
    ⟨3, threeEdgeSPSeq, ⟨threeEdgeSPGraph_iso_rootBlock⟩⟩,
    inst, p_init, p, hp_init, hrel, hrel.trans hval⟩

end ExactReliability

end Papers.arxiv_2107_13333
