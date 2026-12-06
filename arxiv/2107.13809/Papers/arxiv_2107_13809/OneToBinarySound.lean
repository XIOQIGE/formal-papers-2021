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

public import Papers.arxiv_2107_13809.OneToBinaryPTime

import Mathlib.Tactic.FinCases

/-!
# Structural and Connectivity Properties of Split Internal Components (Section 5.3)

This module proves `BulinGadgetScheme.rawSplitComp_props`, establishing that every split internal
connected component `B_i` extracted by `BulinGadgetScheme.rawSplitComp` in the proof of
Proposition 5.9 (`prop:twotoincomplete`, `mpartition_arxiv.tex:787-804`) of Barsukov and Kanté
(`arXiv:2107.13809`) maps its base leaves to gadget ports and satisfies internal connectedness and
single-internal-component hypotheses for Condition 5.
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib Cslib.Complexity Turing.MultiTapeTM

namespace BulinGadgetScheme

/-- Helper lemma `foldl (· ⊔ f ·) init l ≤ b ↔ init ≤ b ∧ ∀ x ∈ l, f x ≤ b` on `PosetEmpty`. -/
theorem foldl_sup_posetEmpty_le {α : Type*} (l : List α) (f : α → PosetEmpty)
    (init b : PosetEmpty) :
    l.foldl (fun acc x ↦ acc ⊔ f x) init ≤ b ↔ init ≤ b ∧ ∀ x ∈ l, f x ≤ b := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, sup_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Every split internal component `S.rawSplitComp (toRaw A) mb rep` of a base-valid input graph
`A` isolates base leaves on indices `< lv.length`, internal vertices on indices `≥ lv.length`, and
is internally connected under any gadget homomorphism `B → S.gadgetGraph v`. -/
theorem rawSplitComp_props (S : BulinGadgetScheme)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar) (mb : List Bool) :
    let raw := toRaw A
    let n := A.numVerts
    let isB (u : ℕ) : Bool := mb.getD u false
    let ev (u v : ℕ) : PosetStar := rawLookup .zero 0 2 raw [u, v]
    let intSt (u v : ℕ) : Bool := !isB u && !isB v && ((ev u v != .zero) || (ev v u != .zero))
    let intRep (a : ℕ) : ℕ := (reachClass n intSt a).headD a
    let intReps : List ℕ := (List.range n).filter fun a ↦ !isB a && (intRep a == a)
    let baseOk : Bool := (List.range n).all fun u ↦
      if isB u then
        (List.range n).all fun v ↦ if isB v then decide (ev u v ≤ S.baseEdge) else true
      else ev u u == .zero
    baseOk = true → ∀ rep ∈ intReps,
      let sc := S.rawSplitComp raw mb rep
      let lv := sc.1; let cl := sc.2.1; let B := sc.2.2
      (∀ c ∈ cl, c < n ∧ isB c = false ∧ ev c c = .zero) ∧
      (∀ i : ℕ, i < lv.length →
        let lc := lv.getD i (0, 0)
        lc.1 < n ∧ lc.2 ∈ cl ∧ isB lc.1 = true ∧ (ev lc.1 lc.2 ≠ .zero ∨ ev lc.2 lc.1 ≠ .zero)) ∧
      (∀ x : Fin B.numVerts, x.1 < lv.length → B.struct.interp 0 ![x, x] = S.baseEdge) ∧
      (∀ x : Fin B.numVerts, ¬ x.1 < lv.length → B.struct.interp 0 ![x, x] = .zero) ∧
      (∀ (v : PosetStar) (h : B.struct.Hom (S.gadgetGraph v).struct),
        (∀ x : Fin B.numVerts, S.isGadgetPort (h x) ↔ x.1 < lv.length) ∧
        S.IsInternallyConnected B h ∧
        S.HasSingleInternalComponent B h) := by
  intro raw n isB ev intSt intRep intReps baseOk
  have hintSt_sym : ∀ u v, intSt u v = intSt v u := fun u v ↦ by
    dsimp [intSt]; rw [Bool.and_comm (!isB u) (!isB v), Bool.or_comm]
  intro hbok rep hrep
  have hrep_m := List.mem_filter.mp hrep
  have hrep_n : rep < n := List.mem_range.mp hrep_m.1
  have hrep_nb : isB rep = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrep_m; exact hrep_m.2.1
  dsimp only
  have hcl : ∀ c ∈ (S.rawSplitComp raw mb rep).2.1, c < n ∧ isB c = false ∧ ev c c = .zero := by
    intro c hc
    change c ∈ reachClass n intSt rep at hc
    obtain ⟨_, hcn, hrt⟩ := mem_reachClass_iff.mp hc
    have hcb : isB c = false := by
      cases hrt with
      | refl => exact hrep_nb
      | @tail u v _ huv =>
        have hst := huv.2.2
        simp only [intSt, Bool.and_eq_true, Bool.not_eq_true'] at hst
        exact hst.1.2
    have hbo := (List.all_eq_true.mp hbok) c (List.mem_range.mpr hcn)
    simp only [hcb, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hbo
    exact ⟨hcn, hcb, hbo⟩
  have hlv : ∀ i : ℕ, i < (S.rawSplitComp raw mb rep).1.length →
      let lc := (S.rawSplitComp raw mb rep).1.getD i (0, 0)
      lc.1 < n ∧ lc.2 ∈ (S.rawSplitComp raw mb rep).2.1 ∧ isB lc.1 = true ∧
        (ev lc.1 lc.2 ≠ .zero ∨ ev lc.2 lc.1 ≠ .zero) := by
    intro i hi
    have hmem : (S.rawSplitComp raw mb rep).1.getD i (0, 0) ∈ (S.rawSplitComp raw mb rep).1 := by
      simp [List.getD_eq_getElem?_getD, hi]
    change _ ∈ (reachClass n intSt rep).flatMap _ at hmem
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, bne_iff_ne] at hmem
    rcases hmem with ⟨c, hc, b, ⟨hbn, hbb, hnz⟩, heq⟩
    rw [← heq]
    exact ⟨hbn, hc, hbb, hnz⟩
  have hBbase : ∀ x : Fin (S.rawSplitComp raw mb rep).2.2.numVerts,
      x.1 < (S.rawSplitComp raw mb rep).1.length →
      (S.rawSplitComp raw mb rep).2.2.struct.interp 0 ![x, x] = S.baseEdge := by
    intro x hx; rw [rawSplitComp_interp]; simp [hx]
  have hBint : ∀ x : Fin (S.rawSplitComp raw mb rep).2.2.numVerts,
      ¬ x.1 < (S.rawSplitComp raw mb rep).1.length →
      (S.rawSplitComp raw mb rep).2.2.struct.interp 0 ![x, x] = .zero := by
    intro x hx
    have hj : x.1 - (S.rawSplitComp raw mb rep).1.length <
        (S.rawSplitComp raw mb rep).2.1.length := by
      have : x.1 < (S.rawSplitComp raw mb rep).1.length +
          (S.rawSplitComp raw mb rep).2.1.length := S.rawSplitComp_numVerts raw mb rep ▸ x.2
      omega
    have hcm : (S.rawSplitComp raw mb rep).2.1.getD
        (x.1 - (S.rawSplitComp raw mb rep).1.length) 0 ∈ (S.rawSplitComp raw mb rep).2.1 := by
      simp [List.getD_eq_getElem?_getD, hj]
    have hz := (hcl _ hcm).2.2
    dsimp only [ev] at hz
    rw [rawSplitComp_interp]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hx, ↓reduceIte] using hz
  refine ⟨hcl, hlv, hBbase, hBint, fun v h ↦ ?_⟩
  have hpiff : ∀ x : Fin (S.rawSplitComp raw mb rep).2.2.numVerts,
      S.isGadgetPort (h x) ↔ x.1 < (S.rawSplitComp raw mb rep).1.length := by
    intro x
    have hrel := h.map_rel 0 ![x, x]
    have hco : h ∘ ![x, x] = ![h x, h x] := by ext s; fin_cases s <;> rfl
    rw [hco] at hrel
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hge
      rw [hBint x hge] at hrel
      rw [BulinData.isGadgetPort_iff] at hlt
      rw [S.gadgetGraph_interp_port_port v 0 hlt hlt] at hrel
      exact S.baseEdge_incomp_zero.2 hrel
    · by_contra hge
      rw [hBbase x hlt] at hrel
      rw [BulinData.isGadgetPort_iff] at hge
      rw [S.gadgetGraph_interp_int_int v 0 hge hge, S.intEdge_self] at hrel
      exact S.baseEdge_incomp_zero.1 hrel
  have hic : S.IsInternallyConnected (S.rawSplitComp raw mb rep).2.2 h := fun a b ha hb ↦ by
    have hal : a.1 < (S.rawSplitComp raw mb rep).1.length := (hpiff a).mp ha
    have hbl : b.1 < (S.rawSplitComp raw mb rep).1.length := (hpiff b).mp hb
    obtain ⟨_, hca, _, hnza⟩ := hlv a.1 hal
    obtain ⟨_, hcb, _, hnzb⟩ := hlv b.1 hbl
    let cl := (S.rawSplitComp raw mb rep).2.1
    let mL := (S.rawSplitComp raw mb rep).1.length
    have hca_rt := (mem_reachClass_iff.mp hca).2.2
    have hcb_rt := (mem_reachClass_iff.mp hcb).2.2
    have hrtg_sym : ∀ {w : ℕ},
        Relation.ReflTransGen (fun u₁ u₂ ↦ u₁ < n ∧ u₂ < n ∧ intSt u₁ u₂ = true) rep w →
        Relation.ReflTransGen (fun u₁ u₂ ↦ u₁ < n ∧ u₂ < n ∧ intSt u₁ u₂ = true) w rep := by
      intro w hw; induction hw with
      | refl => exact .refl
      | @tail u₁ u₂ _ h12 ih =>
        exact Relation.ReflTransGen.trans
          (.single ⟨h12.2.1, h12.1, by rw [hintSt_sym]; exact h12.2.2⟩) ih
    have hab_rt := (hrtg_sym hca_rt).trans hcb_rt
    obtain ⟨pList, _, hpch, hplast⟩ := nodup_chain_of_rtg hab_rt
    let ca := ((S.rawSplitComp raw mb rep).1.getD a.1 (0, 0)).2
    have hall_in_cl : ∀ c ∈ ca :: pList, c ∈ cl := by
      have hhead : ca ∈ cl := hca
      suffices ∀ (d : ℕ) (ds : List ℕ),
          List.IsChain (fun u₁ u₂ ↦ u₁ < n ∧ u₂ < n ∧ intSt u₁ u₂ = true) (d :: ds) →
          d ∈ cl → ∀ c ∈ d :: ds, c ∈ cl from this ca pList hpch hhead
      intro d ds hcd hd
      induction ds generalizing d with
      | nil => intro c hc; rwa [List.mem_singleton.mp hc]
      | cons e es ih =>
        have he : e ∈ cl := by
          obtain ⟨hrn, _, hrd⟩ := mem_reachClass_iff.mp hd
          have hde := List.IsChain.rel hcd
          exact mem_reachClass_iff.mpr ⟨hrn, hde.2.1, hrd.tail hde⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hcs
        · exact hd
        · exact ih e (List.IsChain.tail hcd) he c hcs
    let idxInCl (c : ℕ) (hc : c ∈ cl) : Fin (S.rawSplitComp raw mb rep).2.2.numVerts :=
      let k := (List.mem_iff_getElem.mp hc).choose
      have hk : k < cl.length := (List.mem_iff_getElem.mp hc).choose_spec.1
      ⟨mL + k, (S.rawSplitComp_numVerts raw mb rep).symm ▸ Nat.add_lt_add_left hk mL⟩
    have hidx_val : ∀ (c : ℕ) (hc : c ∈ cl),
        cl.getD ((idxInCl c hc).1 - mL) 0 = c := fun c hc ↦ by
      have hsp := (List.mem_iff_getElem.mp hc).choose_spec
      simp [idxInCl, List.getD_eq_getElem?_getD, hsp.1, hsp.2]
    let wVerts : List (Fin (S.rawSplitComp raw mb rep).2.2.numVerts) :=
      (ca :: pList).attach.map fun ⟨c, hc⟩ ↦ idxInCl c (hall_in_cl c hc)
    refine ⟨wVerts, by simp [wVerts], fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hx with ⟨⟨c, hc⟩, _, rfl⟩
      rw [hpiff]; dsimp [idxInCl, mL]; omega
    · have hstA : (S.rawSplitComp raw mb rep).2.2.struct.interp 0
          ![a, idxInCl ca (hall_in_cl ca List.mem_cons_self)] ≠ .zero ∨
        (S.rawSplitComp raw mb rep).2.2.struct.interp 0
          ![idxInCl ca (hall_in_cl ca List.mem_cons_self), a] ≠ .zero := by
        have hge : ¬ (idxInCl ca (hall_in_cl ca List.mem_cons_self)).1 < mL := by
          dsimp [idxInCl]; omega
        have hv := hidx_val ca (hall_in_cl ca List.mem_cons_self)
        rw [rawSplitComp_interp, rawSplitComp_interp]
        dsimp only [mL, cl, ca, Matrix.cons_val_zero, Matrix.cons_val_one] at hal hge hv ⊢
        simp only [hal, hge, ↓reduceIte, hv, beq_self_eq_true]
        exact hnza
      have hmid : List.IsChain (fun u₁ u₂ ↦
          (S.rawSplitComp raw mb rep).2.2.struct.interp 0 ![u₁, u₂] ≠ .zero ∨
            (S.rawSplitComp raw mb rep).2.2.struct.interp 0 ![u₂, u₁] ≠ .zero) wVerts := by
        dsimp only [wVerts]
        rw [List.isChain_map]
        have hpch' : List.IsChain (fun u₁ u₂ ↦ u₁ < n ∧ u₂ < n ∧ intSt u₁ u₂ = true)
            (ca :: pList) := hpch
        have hat : (ca :: pList).attach.IsChain
            (fun p₁ p₂ ↦ p₁.1 < n ∧ p₂.1 < n ∧ intSt p₁.1 p₂.1 = true) :=
          (List.isChain_map (R := fun u₁ u₂ ↦ u₁ < n ∧ u₂ < n ∧ intSt u₁ u₂ = true)
            (f := Subtype.val)).mp (by rwa [List.attach_map_subtype_val])
        refine hat.imp fun p₁ p₂ h12 ↦ ?_
        rcases p₁ with ⟨c₁, hc₁⟩; rcases p₂ with ⟨c₂, hc₂⟩
        have hg1 : ¬ (idxInCl c₁ (hall_in_cl c₁ hc₁)).1 < mL := by dsimp [idxInCl]; omega
        have hg2 : ¬ (idxInCl c₂ (hall_in_cl c₂ hc₂)).1 < mL := by dsimp [idxInCl]; omega
        have hv1 := hidx_val c₁ (hall_in_cl c₁ hc₁)
        have hv2 := hidx_val c₂ (hall_in_cl c₂ hc₂)
        have hst := h12.2.2
        simp only [intSt, ev, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hst
        rw [rawSplitComp_interp, rawSplitComp_interp]
        simpa only [mL, cl, Matrix.cons_val_zero, Matrix.cons_val_one, hg1, hg2, ↓reduceIte,
          hv1, hv2] using hst.2
      have htail : List.IsChain (fun u₁ u₂ ↦
          (S.rawSplitComp raw mb rep).2.2.struct.interp 0 ![u₁, u₂] ≠ .zero ∨
            (S.rawSplitComp raw mb rep).2.2.struct.interp 0 ![u₂, u₁] ≠ .zero)
          (wVerts ++ [b]) := by
        rw [List.isChain_append]
        refine ⟨hmid, List.isChain_singleton b, fun x hx y hy ↦ ?_⟩
        have hy' : b = y := by simpa using hy
        rw [← hy']
        have hwne : wVerts ≠ [] := by simp [wVerts]
        rw [List.getLast?_eq_some_getLast hwne, Option.mem_def, Option.some.injEq] at hx
        rw [← hx]
        have hlast_w : wVerts.getLast hwne = idxInCl
            ((ca :: pList).getLast (List.cons_ne_nil ca pList))
            (hall_in_cl _ (List.getLast_mem (List.cons_ne_nil ca pList))) := by
          dsimp only [wVerts]; rw [List.getLast_map, List.getLast_attach]
        rw [hlast_w]
        have hge : ¬ (idxInCl ((ca :: pList).getLast (List.cons_ne_nil ca pList))
            (hall_in_cl _ (List.getLast_mem (List.cons_ne_nil ca pList)))).1 < mL := by
          dsimp [idxInCl]; omega
        have hv : cl.getD ((idxInCl ((ca :: pList).getLast (List.cons_ne_nil ca pList))
            (hall_in_cl _ (List.getLast_mem (List.cons_ne_nil ca pList)))).1 - mL) 0 =
            ((S.rawSplitComp raw mb rep).1.getD b.1 (0, 0)).2 :=
          (hidx_val ((ca :: pList).getLast (List.cons_ne_nil ca pList))
            (hall_in_cl _ (List.getLast_mem (List.cons_ne_nil ca pList)))).trans hplast
        rw [rawSplitComp_interp, rawSplitComp_interp]
        dsimp only [mL, cl, Matrix.cons_val_zero, Matrix.cons_val_one] at hbl hge hv ⊢
        simp only [hbl, hge, ↓reduceIte, hv, beq_self_eq_true]
        exact hnzb.symm
      have hw_cons : wVerts = idxInCl ca (hall_in_cl ca List.mem_cons_self) ::
          (pList.attach.map fun ⟨c, hc⟩ ↦
            idxInCl c (hall_in_cl c (List.mem_cons_of_mem _ hc))) := by
        simp [wVerts]
      rw [hw_cons] at htail ⊢
      exact List.IsChain.cons_cons hstA htail
  refine ⟨hpiff, hic, hic, fun a b ha hb _ ↦ ?_⟩
  have hage : ¬ a.1 < (S.rawSplitComp raw mb rep).1.length := fun hl ↦ ha ((hpiff a).mpr hl)
  have hbl : b.1 < (S.rawSplitComp raw mb rep).1.length := (hpiff b).mp hb
  let cl := (S.rawSplitComp raw mb rep).2.1
  let mL := (S.rawSplitComp raw mb rep).1.length
  have hka : a.1 - mL < cl.length := by
    have : a.1 < mL + cl.length := S.rawSplitComp_numVerts raw mb rep ▸ a.2; omega
  have hca : cl.getD (a.1 - mL) 0 ∈ cl := by simp [List.getD_eq_getElem?_getD, hka]
  obtain ⟨_, hcb, _, hnzb⟩ := hlv b.1 hbl
  have hca_rt := (mem_reachClass_iff.mp hca).2.2
  have hcb_rt := (mem_reachClass_iff.mp hcb).2.2
  have hrtg_sym : ∀ {w : ℕ},
      Relation.ReflTransGen (fun u₁ u₂ ↦ u₁ < n ∧ u₂ < n ∧ intSt u₁ u₂ = true) rep w →
      Relation.ReflTransGen (fun u₁ u₂ ↦ u₁ < n ∧ u₂ < n ∧ intSt u₁ u₂ = true) w rep := by
    intro w hw; induction hw with
    | refl => exact .refl
    | @tail u₁ u₂ _ h12 ih =>
      exact Relation.ReflTransGen.trans
        (.single ⟨h12.2.1, h12.1, by rw [hintSt_sym]; exact h12.2.2⟩) ih
  obtain ⟨pList, _, hpch, hplast⟩ := nodup_chain_of_rtg ((hrtg_sym hca_rt).trans hcb_rt)
  let ca := cl.getD (a.1 - mL) 0
  have hall_in_cl : ∀ c ∈ ca :: pList, c ∈ cl := by
    suffices ∀ (d : ℕ) (ds : List ℕ),
        List.IsChain (fun u₁ u₂ ↦ u₁ < n ∧ u₂ < n ∧ intSt u₁ u₂ = true) (d :: ds) →
        d ∈ cl → ∀ c ∈ d :: ds, c ∈ cl from this ca pList hpch hca
    intro d ds hcd hd
    induction ds generalizing d with
    | nil => intro c hc; rwa [List.mem_singleton.mp hc]
    | cons e es ih =>
      have he : e ∈ cl := by
        obtain ⟨hrn, _, hrd⟩ := mem_reachClass_iff.mp hd
        have hde := List.IsChain.rel hcd
        exact mem_reachClass_iff.mpr ⟨hrn, hde.2.1, hrd.tail hde⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcs
      · exact hd
      · exact ih e (List.IsChain.tail hcd) he c hcs
  let idxInCl (c : ℕ) (hc : c ∈ cl) : Fin (S.rawSplitComp raw mb rep).2.2.numVerts :=
    ⟨mL + (List.mem_iff_getElem.mp hc).choose,
      (S.rawSplitComp_numVerts raw mb rep).symm ▸
        Nat.add_lt_add_left (List.mem_iff_getElem.mp hc).choose_spec.1 mL⟩
  have hidx_val : ∀ (c : ℕ) (hc : c ∈ cl), cl.getD ((idxInCl c hc).1 - mL) 0 = c := fun c hc ↦ by
    have hsp := (List.mem_iff_getElem.mp hc).choose_spec
    simp [idxInCl, List.getD_eq_getElem?_getD, hsp.1, hsp.2]
  have ha_eq : idxInCl ca (hall_in_cl ca List.mem_cons_self) = a := by
    have hnd : cl.Nodup := by
      have hrc : cl = reachIter n intSt rep n := S.rawSplitComp_snd_fst raw mb rep
      rw [hrc]
      cases n with
      | zero => rw [reachIter_zero]; exact List.nodup_range.filter _
      | succ m => rw [reachIter_succ, reachStep_eq]; exact List.nodup_range.filter _
    have hsp := (List.mem_iff_getElem.mp (hall_in_cl ca List.mem_cons_self)).choose_spec
    have h2 : cl[a.1 - mL]'hka = ca := by simp [ca, List.getD_eq_getElem?_getD, hka]
    have hk_eq := (List.Nodup.getElem_inj_iff hnd).mp (hsp.2.trans h2.symm)
    ext; dsimp [idxInCl, mL] at *; omega
  let tailV : List (Fin (S.rawSplitComp raw mb rep).2.2.numVerts) :=
    pList.attach.map fun ⟨c, hc⟩ ↦ idxInCl c (hall_in_cl c (List.mem_cons_of_mem ca hc))
  refine ⟨tailV, fun x hx ↦ ?_, ?_⟩
  · rcases List.mem_map.mp hx with ⟨⟨c, hc⟩, _, rfl⟩
    rw [hpiff]; dsimp [idxInCl, mL]; omega
  · have hfull : a :: tailV =
        (ca :: pList).attach.map fun ⟨c, hc⟩ ↦ idxInCl c (hall_in_cl c hc) := by
      simp [tailV, ha_eq]
    have hmid : List.IsChain (fun u₁ u₂ ↦
        (S.rawSplitComp raw mb rep).2.2.struct.interp 0 ![u₁, u₂] ≠ .zero ∨
          (S.rawSplitComp raw mb rep).2.2.struct.interp 0 ![u₂, u₁] ≠ .zero) (a :: tailV) := by
      rw [hfull, List.isChain_map]
      have hat : (ca :: pList).attach.IsChain
          (fun p₁ p₂ ↦ p₁.1 < n ∧ p₂.1 < n ∧ intSt p₁.1 p₂.1 = true) :=
        (List.isChain_map (R := fun u₁ u₂ ↦ u₁ < n ∧ u₂ < n ∧ intSt u₁ u₂ = true)
          (f := Subtype.val)).mp (by rwa [List.attach_map_subtype_val])
      refine hat.imp fun p₁ p₂ h12 ↦ ?_
      rcases p₁ with ⟨c₁, hc₁⟩; rcases p₂ with ⟨c₂, hc₂⟩
      have hg1 : ¬ (idxInCl c₁ (hall_in_cl c₁ hc₁)).1 < mL := by dsimp [idxInCl]; omega
      have hg2 : ¬ (idxInCl c₂ (hall_in_cl c₂ hc₂)).1 < mL := by dsimp [idxInCl]; omega
      have hv1 := hidx_val c₁ (hall_in_cl c₁ hc₁)
      have hv2 := hidx_val c₂ (hall_in_cl c₂ hc₂)
      have hst := h12.2.2
      simp only [intSt, ev, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hst
      rw [rawSplitComp_interp, rawSplitComp_interp]
      simpa only [mL, cl, Matrix.cons_val_zero, Matrix.cons_val_one, hg1, hg2, ↓reduceIte,
        hv1, hv2] using hst.2
    rw [show a :: (tailV ++ [b]) = (a :: tailV) ++ [b] by rfl, List.isChain_append]
    refine ⟨hmid, List.isChain_singleton b, fun x hx y hy ↦ ?_⟩
    have hy' : b = y := by simpa using hy
    rw [← hy']
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a tailV), Option.mem_def,
      Option.some.injEq] at hx
    rw [← hx]
    have hlast_eq : (a :: tailV).getLast (List.cons_ne_nil a tailV) = idxInCl
        ((ca :: pList).getLast (List.cons_ne_nil ca pList))
        (hall_in_cl _ (List.getLast_mem (List.cons_ne_nil ca pList))) := by
      have : (a :: tailV).getLast (List.cons_ne_nil a tailV) =
          ((ca :: pList).attach.map fun ⟨c, hc⟩ ↦ idxInCl c (hall_in_cl c hc)).getLast
            (by rw [← hfull]; exact List.cons_ne_nil a tailV) := by simp [hfull]
      rw [this, List.getLast_map, List.getLast_attach]
    rw [hlast_eq]
    have hge : ¬ (idxInCl ((ca :: pList).getLast (List.cons_ne_nil ca pList))
        (hall_in_cl _ (List.getLast_mem (List.cons_ne_nil ca pList)))).1 < mL := by
      dsimp [idxInCl]; omega
    have hv : cl.getD ((idxInCl ((ca :: pList).getLast (List.cons_ne_nil ca pList))
        (hall_in_cl _ (List.getLast_mem (List.cons_ne_nil ca pList)))).1 - mL) 0 =
        ((S.rawSplitComp raw mb rep).1.getD b.1 (0, 0)).2 :=
      (hidx_val ((ca :: pList).getLast (List.cons_ne_nil ca pList))
        (hall_in_cl _ (List.getLast_mem (List.cons_ne_nil ca pList)))).trans hplast
    rw [rawSplitComp_interp, rawSplitComp_interp]
    dsimp only [mL, cl, Matrix.cons_val_zero, Matrix.cons_val_one] at hbl hge hv ⊢
    simp only [hbl, hge, ↓reduceIte, hv, beq_self_eq_true]
    exact hnzb.symm

/-- Canonical base-class index lookup stays in bounds and recovers `mapRep b`. -/
theorem baseClassIdx_spec {n : ℕ} {isB : ℕ → Bool} {mapSt : ℕ → ℕ → Bool}
    (hsym : ∀ b₁ b₂, mapSt b₁ b₂ = mapSt b₂ b₁)
    (hisB : ∀ u v, mapSt u v = true → isB v = true) {b : ℕ} (hbn : b < n) (hbb : isB b = true) :
    let mapRep (x : ℕ) := (reachClass n mapSt x).headD x
    let baseReps := (List.range n).filter fun x ↦ isB x && (mapRep x == x)
    let idx := ((List.range baseReps.length).filter fun k ↦ baseReps.getD k 0 == mapRep b).headD 0
    idx < baseReps.length ∧ baseReps.getD idx 0 = mapRep b := by
  have hm := headD_reachClass_mem (step := mapSt) hbn
  obtain ⟨_, hrn, hrt⟩ := mem_reachClass_iff.mp hm
  have hrb : isB ((reachClass n mapSt b).headD b) = true := by
    have aux : ∀ w, Relation.ReflTransGen (fun u v ↦ u < n ∧ v < n ∧ mapSt u v = true) b w →
        isB w = true := fun w hw ↦ by
      cases hw with | refl => exact hbb | @tail u w _ huw => exact hisB u w huw.2.2
    exact aux _ hrt
  have hidem := (headD_reachClass_idem hsym hbn).2
  let baseReps := (List.range n).filter fun x ↦ isB x && ((reachClass n mapSt x).headD x == x)
  have hmem : (reachClass n mapSt b).headD b ∈ baseReps :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hrn,
      Bool.and_eq_true_iff.mpr ⟨hrb, beq_iff_eq.mpr hidem⟩⟩
  obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hmem
  have hkin : k ∈ (List.range baseReps.length).filter
      (fun k' ↦ baseReps.getD k' 0 == (reachClass n mapSt b).headD b) := by
    simp [hk, List.getD_eq_getElem?_getD, hgk]
  cases hf : (List.range baseReps.length).filter
      (fun k' ↦ baseReps.getD k' 0 == (reachClass n mapSt b).headD b) with
  | nil => rw [hf] at hkin; cases hkin
  | cons a as =>
    have ha := List.mem_filter.mp (hf ▸ List.mem_cons_self)
    simp only [List.mem_range, beq_iff_eq] at ha
    dsimp only; change (List.filter _ (List.range baseReps.length)).headD 0 < _ ∧ _
    rw [hf]; exact ha

/-- Simultaneous port-witness lemma for each split internal component `rep` with positive label
code under a valid base marking (`mpartition_arxiv.tex:787-810`). -/
theorem sim_witness_of_code_pos (S : BulinGadgetScheme)
    (dec : PosetStar → FinRelStruct FinSignature.dirGraphSig PosetStar → Bool)
    (hdec : ∀ v B, dec v B = true ↔ B ∈ MPStarGraph (S.gadgetGraph v))
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar) (mb : List Bool)
    (hbok : ((List.range A.numVerts).all fun u ↦
      if mb.getD u false then
        (List.range A.numVerts).all fun v ↦
          if mb.getD v false then decide (rawLookup .zero 0 2 (toRaw A) [u, v] ≤ S.baseEdge)
          else true
      else rawLookup .zero 0 2 (toRaw A) [u, u] == .zero) = true)
    (rep : ℕ)
    (hrep : rep ∈ (List.range A.numVerts).filter fun a ↦
      !mb.getD a false &&
        ((reachClass A.numVerts
          (fun u v ↦ !mb.getD u false && !mb.getD v false &&
            ((rawLookup .zero 0 2 (toRaw A) [u, v] != .zero) ||
             (rawLookup .zero 0 2 (toRaw A) [v, u] != .zero))) a).headD a == a))
    (hcpos : 0 < labelCode (dec .zero (S.rawSplitComp (toRaw A) mb rep).2.2)
      (dec .one (S.rawSplitComp (toRaw A) mb rep).2.2)
      (dec .star (S.rawSplitComp (toRaw A) mb rep).2.2)) :
    let sc := S.rawSplitComp (toRaw A) mb rep
    let c := labelCode (dec .zero sc.2.2) (dec .one sc.2.2) (dec .star sc.2.2)
    let v := codeToTag c
    let lp (i : ℕ) : Fin 3 :=
      (([0, 1, 2] : List (Fin 3)).filter fun p ↦
        dec v (pinPort S v sc.2.2 sc.1.length i p)).headD 0
    ∃ h₀ : sc.2.2.struct.Hom (S.gadgetGraph v).struct,
      ∀ (i : ℕ) (hi : i < sc.1.length),
        h₀ ⟨i, (S.rawSplitComp_numVerts (toRaw A) mb rep).symm ▸
          Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩ =
          ⟨(lp i).1, (S.gadgetGraph_numVerts v).symm ▸
            Nat.lt_of_lt_of_le (lp i).2 (Nat.le_add_right _ _)⟩ := by
  obtain ⟨_, _, hBb, hBi, hconn⟩ := S.rawSplitComp_props A mb hbok rep hrep
  let sc := S.rawSplitComp (toRaw A) mb rep
  let v := codeToTag (labelCode (dec .zero sc.2.2) (dec .one sc.2.2) (dec .star sc.2.2))
  let lp (i : ℕ) : Fin 3 :=
    (([0, 1, 2] : List (Fin 3)).filter fun p ↦
      dec v (pinPort S v sc.2.2 sc.1.length i p)).headD 0
  have hcan : dec v sc.2.2 = true := by
    dsimp only [v, sc] at hcpos ⊢
    rw [labelCode_eq] at hcpos ⊢
    cases b0 : dec .zero (S.rawSplitComp (toRaw A) mb rep).2.2 <;>
      cases b1 : dec .one (S.rawSplitComp (toRaw A) mb rep).2.2 <;>
      cases bS : dec .star (S.rawSplitComp (toRaw A) mb rep).2.2 <;>
      simp only [b0, b1, bS, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, codeToTag_one, codeToTag_two,
        codeToTag_three, codeToTag_four] at hcpos ⊢ <;>
      first | assumption | exact absurd hcpos (Nat.lt_irrefl 0)
  obtain ⟨hany⟩ := (hdec v sc.2.2).mp hcan
  by_cases hlv0 : sc.1.length = 0
  · refine ⟨hany, fun i hi ↦ absurd hi ?_⟩
    have hz : (S.rawSplitComp (toRaw A) mb rep).1.length = 0 := hlv0
    rw [hz]; exact Nat.not_lt_zero i
  · have hi0 : 0 < sc.1.length := Nat.pos_of_ne_zero hlv0
    let u0 : Fin sc.2.2.numVerts :=
      ⟨0, (S.rawSplitComp_numVerts (toRaw A) mb rep).symm ▸
        Nat.lt_of_lt_of_le hi0 (Nat.le_add_right _ _)⟩
    have hu0_port : (hany u0).1 < 3 := ((hconn v hany).1 u0).mpr hi0
    let p_any : Fin 3 := ⟨(hany u0).1, hu0_port⟩
    have hp_mem : p_any ∈ ([0, 1, 2] : List (Fin 3)).filter
        (fun p ↦ dec v (pinPort S v sc.2.2 sc.1.length 0 p)) := by
      have hmem_all : ∀ q : Fin 3, q ∈ ([0, 1, 2] : List (Fin 3)) := by decide
      exact List.mem_filter.mpr ⟨hmem_all p_any,
        (hdec v _).mpr ((pinPort_mem_iff S v sc.2.2 sc.1.length hBb hBi (u := u0) hi0 p_any).mpr
          ⟨hany, rfl⟩)⟩
    let p0 := lp 0
    have hp0_ok : dec v (pinPort S v sc.2.2 sc.1.length 0 p0) = true := by
      dsimp only [p0, lp]
      cases hf : ([0, 1, 2] : List (Fin 3)).filter
          (fun p ↦ dec v (pinPort S v sc.2.2 sc.1.length 0 p)) with
      | nil => rw [hf] at hp_mem; cases hp_mem
      | cons a as =>
        have hm : a ∈ ([0, 1, 2] : List (Fin 3)).filter
            (fun p ↦ dec v (pinPort S v sc.2.2 sc.1.length 0 p)) := hf ▸ List.mem_cons_self
        exact (List.mem_filter.mp hm).2
    obtain ⟨h₀, hh₀0⟩ :=
      (pinPort_mem_iff S v sc.2.2 sc.1.length hBb hBi (u := u0) hi0 p0).mp ((hdec v _).mp hp0_ok)
    refine ⟨h₀, fun i hi ↦ ?_⟩
    let ui : Fin sc.2.2.numVerts :=
      ⟨i, (S.rawSplitComp_numVerts (toRaw A) mb rep).symm ▸
        Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
    by_cases hall_eq : ∀ a b : Fin sc.2.2.numVerts,
        S.isGadgetPort (h₀ a) → S.isGadgetPort (h₀ b) → h₀ a = h₀ b
    · have hsame_filt : ∀ p : Fin 3,
          dec v (pinPort S v sc.2.2 sc.1.length i p) =
            dec v (pinPort S v sc.2.2 sc.1.length 0 p) := by
        intro p
        apply Bool.eq_iff_iff.mpr
        rw [hdec, hdec, pinPort_mem_iff S v sc.2.2 sc.1.length hBb hBi (u := ui) hi p,
          pinPort_mem_iff S v sc.2.2 sc.1.length hBb hBi (u := u0) hi0 p]
        have hpair : ∀ h' : sc.2.2.struct.Hom (S.gadgetGraph v).struct, h' ui = h' u0 := by
          intro h'
          rcases S.cond5_port_compat sc.2.2 v v h₀ h' (hconn v h₀).2.1 with hc' | hf'
          · exact (hc' ui u0 (((hconn v h₀).1 ui).mpr hi) (((hconn v h₀).1 u0).mpr hi0)).2
          · have h1 := hf' ui (((hconn v h₀).1 ui).mpr hi)
            have h2 := hf' u0 (((hconn v h₀).1 u0).mpr hi0)
            have h3 := hall_eq ui u0 (((hconn v h₀).1 ui).mpr hi) (((hconn v h₀).1 u0).mpr hi0)
            exact Fin.ext (h1.symm.trans ((congrArg Fin.val h3).trans h2))
        exact ⟨fun ⟨h', hh'⟩ ↦ ⟨h', (hpair h').symm.trans hh'⟩,
          fun ⟨h', hh'⟩ ↦ ⟨h', (hpair h').trans hh'⟩⟩
      have hlp_eq : lp i = p0 := by
        dsimp only [p0, lp]; congr 1; exact List.filter_congr fun p _ ↦ hsame_filt p
      exact Fin.ext (by
        change (h₀ ui).1 = (lp i).1
        rw [hlp_eq, hall_eq ui u0 (((hconn v h₀).1 ui).mpr hi) (((hconn v h₀).1 u0).mpr hi0), hh₀0])
    · have huniq : ∀ p : Fin 3,
          dec v (pinPort S v sc.2.2 sc.1.length i p) = true ↔ p.1 = (h₀ ui).1 := by
        intro p
        rw [hdec, pinPort_mem_iff S v sc.2.2 sc.1.length hBb hBi (u := ui) hi p]
        refine ⟨fun ⟨h', hh'⟩ ↦ ?_, fun heq ↦ ⟨h₀, Fin.ext heq.symm⟩⟩
        rcases S.cond5_port_compat sc.2.2 v v h₀ h' (hconn v h₀).2.1 with hc' | hf'
        · exact absurd (fun a b ha hb ↦ (hc' a b ha hb).1) hall_eq
        · rw [hf' ui (((hconn v h₀).1 ui).mpr hi), hh']
      let pi : Fin 3 := ⟨(h₀ ui).1, ((hconn v h₀).1 ui).mpr hi⟩
      have hfl : (([0, 1, 2] : List (Fin 3)).filter
          fun p ↦ dec v (pinPort S v sc.2.2 sc.1.length i p)) = [pi] := by
        have aux : ∀ (q : Fin 3) (f : Fin 3 → Bool),
            (∀ p : Fin 3, f p = true ↔ p = q) → ([0, 1, 2] : List (Fin 3)).filter f = [q] := by
          intro q f hf; clear * - hf
          have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
          fin_cases q <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> simp_all
        have hpi : (h₀ ui).1 = pi.1 := rfl
        exact aux pi _ fun p ↦ (huniq p).trans (by rw [hpi, ← Fin.ext_iff])
      have hlp_eq : lp i = pi := by dsimp only [lp]; rw [hfl]; rfl
      exact Fin.ext (by change (h₀ ui).1 = (lp i).1; rw [hlp_eq])

end BulinGadgetScheme

end Papers.arxiv_2107_13809
