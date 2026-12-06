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

public import Papers.arxiv_2107_13809.OneToBinarySound

import Mathlib.Tactic.FinCases

/-!
# Soundness of the Section 5.3 Reduction and Proposition 5.9 (`prop:twotoincomplete`)

This module proves the soundness and completeness of `BulinGadgetScheme.reduceRaw` and deduces
Proposition 5.9 (`prop:twotoincomplete`, `mpartition_arxiv.tex:779-826`) of Barsukov and Kanté
(`arXiv:2107.13809`): for every Bulín-style gadget scheme `S : BulinGadgetScheme` and every
nontrivial ternary `⋆`-structure `H_3`, `MP_⋆^{\tilde{σ}}(H_3) ≤_P MP_⋆(S.toGraph H_3)` and
`MP_⋆(S.toGraph H_3) ≤_P MP_∅^{\tilde{σ}}(H_3)`.
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib Cslib.Complexity Turing.MultiTapeTM

namespace BulinGadgetScheme

private theorem posetStar_eq_zero_of_le_zero {x : PosetStar} (h : x ≤ .zero) : x = .zero := by
  cases x <;> first | rfl | exact absurd h (by decide)

/-- Forward direction of `reduce_mem_mpEmpty_iff`: `A ∈ MP_⋆(S.toGraph H_3)` implies
`S.reduceRaw dec (toRaw A) (S.markBase A) ∈ MP_∅^{\tilde{σ}}(liftStarToEmpty H_3)`. -/
private theorem reduce_mem_mpEmpty_of_mpStar (S : BulinGadgetScheme)
    (dec : PosetStar → FinRelStruct FinSignature.dirGraphSig PosetStar → Bool)
    (hdec : ∀ v B, dec v B = true ↔ B ∈ MPStarGraph (S.gadgetGraph v))
    (H₃ : FinRelStruct ternarySig PosetStar)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar)
    (hA : A ∈ MPStarGraph (S.toGraph H₃)) :
    S.reduceRaw dec (toRaw A) (S.markBase A) ∈ MPEmpty ternarySig (liftStarToEmpty H₃) := by
  let raw := toRaw A
  let mb := S.markBase A
  let n := A.numVerts
  let isB (u : ℕ) : Bool := mb.getD u false
  let ev (u v : ℕ) : PosetStar := rawLookup .zero 0 2 raw [u, v]
  have hev (u v : Fin n) : ev u.1 v.1 = A.struct.interp 0 ![u, v] :=
    rawLookup_toRaw .zero A 0 ![u, v]
  let intSt (u v : ℕ) : Bool := !isB u && !isB v && ((ev u v != .zero) || (ev v u != .zero))
  let intReps : List ℕ :=
    (List.range n).filter fun a ↦ !isB a && ((reachClass n intSt a).headD a == a)
  let baseOk : Bool := (List.range n).all fun u ↦ if isB u then
      (List.range n).all fun v ↦ if isB v then decide (ev u v ≤ S.baseEdge) else true
    else ev u u == .zero
  let codeOf (rep : ℕ) : ℕ := let B := (S.rawSplitComp raw mb rep).2.2
    labelCode (dec .zero B) (dec .one B) (dec .star B)
  let allOk : Bool := baseOk && intReps.all fun rep ↦ decide (0 < codeOf rep)
  let leafPort (rep i : ℕ) : Fin 3 := let sc := S.rawSplitComp raw mb rep
    let v := codeToTag (codeOf rep)
    (([0, 1, 2] : List (Fin 3)).filter fun p ↦ dec v (pinPort S v sc.2.2 sc.1.length i p)).headD 0
  let mapSt (b₁ b₂ : ℕ) : Bool := isB b₁ && isB b₂ && intReps.any fun rep ↦
    let lv := (S.rawSplitComp raw mb rep).1
    (List.range lv.length).any fun i₁ ↦ (List.range lv.length).any fun i₂ ↦
      ((lv.getD i₁ (0, 0)).1 == b₁) && ((lv.getD i₂ (0, 0)).1 == b₂) &&
        (leafPort rep i₁ == leafPort rep i₂)
  have hmapSt_sym (b₁ b₂) : mapSt b₁ b₂ = mapSt b₂ b₁ := Bool.eq_iff_iff.mpr <| by
    suffices ∀ x y, mapSt x y = true → mapSt y x = true from ⟨this b₁ b₂, this b₂ b₁⟩
    intro x y hx; simp only [mapSt, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      beq_iff_eq] at hx ⊢
    rcases hx with ⟨⟨hx1, hy1⟩, rep, hrep, i₁, hi₁, i₂, hi₂, ⟨hb1, hb2⟩, hlp⟩
    exact ⟨⟨hy1, hx1⟩, rep, hrep, i₂, hi₂, i₁, hi₁, ⟨hb2, hb1⟩, hlp.symm⟩
  let mapRep (b : ℕ) : ℕ := (reachClass n mapSt b).headD b
  let baseReps : List ℕ := (List.range n).filter fun b ↦ isB b && (mapRep b == b)
  let mB := baseReps.length
  let classIdx (b : ℕ) := ((List.range mB).filter fun k ↦ baseReps.getD k 0 == mapRep b).headD 0
  let portVert (r : ℕ) (p : Fin 3) : ℕ :=
    let rep := intReps.getD r 0
    let lv := (S.rawSplitComp raw mb rep).1
    match (List.range lv.length).filter (fun i ↦ leafPort rep i == p) with
    | i :: _ => classIdx (lv.getD i (0, 0)).1
    | [] => mB + 3 * r + p.1
  have hclassIdx_spec : ∀ b : ℕ, b < n → isB b = true →
      classIdx b < mB ∧ baseReps.getD (classIdx b) 0 = mapRep b := fun b hbn hbb ↦
    baseClassIdx_spec hmapSt_sym
      (fun _ _ h ↦ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2) hbn hbb
  have hsplit_props := S.rawSplitComp_props A mb
  have hsim_witness := S.sim_witness_of_code_pos dec hdec A mb
  · obtain ⟨h⟩ := hA
    have hbok : baseOk = true := by
      rw [List.all_eq_true]
      intro u hu
      have hun : u < n := List.mem_range.mp hu
      let uf : Fin n := ⟨u, hun⟩
      by_cases hub : isB u = true
      · simp only [hub, ↓reduceIte, List.all_eq_true]
        intro v hv
        have hvn : v < n := List.mem_range.mp hv
        let vf : Fin n := ⟨v, hvn⟩
        by_cases hvb : isB v = true
        · simp only [hvb, ↓reduceIte, decide_eq_true_eq]
          rw [show ev u v = A.struct.interp 0 ![uf, vf] from hev uf vf]
          have hbu : (h uf).1 < H₃.numVerts := (S.cond3_spec H₃ A h uf).mpr hub
          have hbv : (h vf).1 < H₃.numVerts := (S.cond3_spec H₃ A h vf).mpr hvb
          have hle := h.map_rel 0 ![uf, vf]
          have hco : h ∘ ![uf, vf] = ![h uf, h vf] := by ext s; fin_cases s <;> rfl
          rw [hco, S.toGraph_interp] at hle
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hbu, hbv, ↓reduceDIte] using hle
        · simp [hvb]
      · have huf : isB u = false := Bool.eq_false_iff.mpr hub
        simp only [huf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
        rw [show ev u u = A.struct.interp 0 ![uf, uf] from hev uf uf]
        have hnbu : ¬ (h uf).1 < H₃.numVerts := fun hl ↦
          hub ((S.cond3_spec H₃ A h uf).mp hl)
        have hle := h.map_rel 0 ![uf, uf]
        have hco : h ∘ ![uf, uf] = ![h uf, h uf] := by ext s; fin_cases s <;> rfl
        rw [hco, S.toGraph_interp] at hle
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hnbu, ↓reduceDIte, ↓reduceIte,
          S.intEdge_self] at hle
        exact posetStar_eq_zero_of_le_zero hle
    -- Lift `h` on each `rep ∈ intReps` to `ĥ : splitComp rep → T^{R^{H_3}(t_rep)}` via `cl_a_atot`.
    have hlift : ∀ (rep : ℕ) (hrep : rep ∈ intReps),
        let sc := S.rawSplitComp raw mb rep
        ∃ t : Fin 3 → Fin H₃.numVerts,
          ∃ hhat : sc.2.2.struct.Hom (S.gadgetGraph (H₃.struct.interp 0 t)).struct,
            ∀ (i : ℕ) (hi : i < sc.1.length),
              ∃ hp : (hhat ⟨i, (S.rawSplitComp_numVerts raw mb rep).symm ▸
                  Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩).1 < 3,
                ∃ hb : (h ⟨(sc.1.getD i (0, 0)).1,
                    ((hsplit_props hbok rep hrep).2.1 i hi).1⟩).1 < H₃.numVerts,
                  t ⟨(hhat ⟨i, (S.rawSplitComp_numVerts raw mb rep).symm ▸
                      Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩).1, hp⟩ =
                    ⟨(h ⟨(sc.1.getD i (0, 0)).1,
                      ((hsplit_props hbok rep hrep).2.1 i hi).1⟩).1, hb⟩ := by
      intro rep hrep
      obtain ⟨hcl, hlv, _, _, _⟩ := hsplit_props hbok rep hrep
      have hrep_m := List.mem_filter.mp hrep
      have hrep_n : rep < n := List.mem_range.mp hrep_m.1
      have hrep_nb : isB rep = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrep_m; exact hrep_m.2.1
      obtain ⟨t, ht_cl⟩ := S.cl_a_atot H₃ A h ⟨rep, hrep_n⟩ hrep_nb
      let sc := S.rawSplitComp raw mb rep
      have hcl_eq : ∀ c ∈ sc.2.1, ∃ hcn : c < n, S.eqRel A ⟨rep, hrep_n⟩ ⟨c, hcn⟩ := by
        intro c hc
        obtain ⟨hcn, hcb, _⟩ := hcl c hc
        refine ⟨hcn, hrep_nb, hcb, ?_⟩
        obtain ⟨_, _, hrt⟩ := mem_reachClass_iff.mp hc
        clear hc hcb
        suffices ∀ u, u < n →
            Relation.ReflTransGen (fun a b ↦ a < n ∧ b < n ∧ intSt a b = true) rep u →
            ∀ hun : u < n, Relation.ReflTransGen (S.internalAdj A) ⟨rep, hrep_n⟩ ⟨u, hun⟩ from
          this c hcn hrt hcn
        intro u _ hru
        induction hru with
        | refl => intro _; exact .refl
        | @tail a b _ hab ih =>
          intro hbn
          have hst := hab.2.2
          simp only [intSt, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
            bne_iff_ne] at hst
          rw [hev ⟨a, hab.1⟩ ⟨b, hbn⟩, hev ⟨b, hbn⟩ ⟨a, hab.1⟩] at hst
          exact (ih hab.1 hab.1).tail ⟨hst.1.1, hst.1.2, hst.2⟩
      have hcl_int : ∀ c ∈ sc.2.1, ∀ hcn : c < n,
          ∃ hnb : ¬ S.isBase H₃ (h ⟨c, hcn⟩), S.intTriple H₃ (h ⟨c, hcn⟩) hnb = t := by
        intro c hc hcn
        obtain ⟨_, heqr⟩ := hcl_eq c hc
        have hmem := ht_cl ⟨c, hcn⟩ (Or.inl heqr)
        have hnb : ¬ S.isBase H₃ (h ⟨c, hcn⟩) := fun hb ↦ by
          have := (S.cond3_spec H₃ A h ⟨c, hcn⟩).mp hb
          have hcf := (hcl c hc).2.1
          dsimp [isB, mb] at hcf; rw [this] at hcf; cases hcf
        simp only [BulinData.memTupleGadget_iff, hnb, ↓reduceDIte] at hmem
        exact ⟨hnb, hmem⟩
      -- For each leaf `i < sc.1.length`, identify its unique port `p : Fin 3`.
      have hleaf_p : ∀ i : ℕ, ∀ hi : i < sc.1.length,
          let lc := sc.1.getD i (0, 0)
          let hbn : lc.1 < n := (hlv i hi).1
          let hcn : lc.2 < n := (hcl lc.2 (hlv i hi).2.1).1
          ∃ (p : Fin 3) (hb : (h ⟨lc.1, hbn⟩).1 < H₃.numVerts),
            S.portOf (S.intOffset H₃ (h ⟨lc.2, hcn⟩)) = some p ∧
            t p = ⟨(h ⟨lc.1, hbn⟩).1, hb⟩ := by
        intro i hi
        obtain ⟨hbn, hcm, hbb, hnz⟩ := hlv i hi
        have hcn : (sc.1.getD i (0, 0)).2 < n := (hcl _ hcm).1
        obtain ⟨hnb_c, htr_c⟩ := hcl_int _ hcm hcn
        have hb : (h ⟨(sc.1.getD i (0, 0)).1, hbn⟩).1 < H₃.numVerts :=
          (S.cond3_spec H₃ A h _).mpr hbb
        change ev (sc.1.getD i (0, 0)).1 (sc.1.getD i (0, 0)).2 ≠ .zero ∨
          ev (sc.1.getD i (0, 0)).2 (sc.1.getD i (0, 0)).1 ≠ .zero at hnz
        rw [show ev _ _ = A.struct.interp 0 ![⟨_, hbn⟩, ⟨_, hcn⟩] from hev ⟨_, hbn⟩ ⟨_, hcn⟩,
          show ev _ _ = A.struct.interp 0 ![⟨_, hcn⟩, ⟨_, hbn⟩] from hev ⟨_, hcn⟩ ⟨_, hbn⟩] at hnz
        rcases hnz with h1 | h2
        · let xb : Fin A.numVerts := ⟨(sc.1.getD i (0, 0)).1, hbn⟩
          let xc : Fin A.numVerts := ⟨(sc.1.getD i (0, 0)).2, hcn⟩
          have hle := h.map_rel 0 ![xb, xc]
          have hco : h ∘ ![xb, xc] = ![h xb, h xc] := by ext s; fin_cases s <;> rfl
          rw [hco] at hle
          have hnz' : (S.toGraph H₃).struct.interp 0 ![h xb, h xc] ≠ .zero :=
            fun hz ↦ h1 (posetStar_eq_zero_of_le_zero (hz ▸ hle))
          rw [S.toGraph_interp] at hnz'
          rw [S.isBase_iff] at hnb_c; rw [S.intTriple_eq] at htr_c
          have htr_c' : decodeTriple3 ⟨((h xc).1 - H₃.numVerts) / S.numInt, _⟩ = t := htr_c
          have hof_eq : ⟨((h xc).1 - H₃.numVerts) % S.numInt, Nat.mod_lt _ S.numInt_pos⟩ =
              S.intOffset H₃ (h xc) := Fin.ext (S.intOffset_val H₃ _).symm
          have hbx : (h xb).1 < H₃.numVerts := hb
          have hncx : ¬ (h xc).1 < H₃.numVerts := hnb_c
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hbx, hncx, ↓reduceDIte] at hnz'
          cases hp : S.portOf (S.intOffset H₃ (h xc)) with
          | none =>
            have hp0 : S.portOf ⟨((h xc).1 - H₃.numVerts) % S.numInt,
                Nat.mod_lt _ S.numInt_pos⟩ = none := hof_eq.symm ▸ hp
            simp only [hp0] at hnz'; exact absurd rfl hnz'
          | some p =>
            have hp0 : S.portOf ⟨((h xc).1 - H₃.numVerts) % S.numInt,
                Nat.mod_lt _ S.numInt_pos⟩ = some p := hof_eq.symm ▸ hp
            simp only [hp0, htr_c'] at hnz'
            by_cases htp : t p = ⟨(h xb).1, hb⟩
            · exact ⟨p, hb, hp, htp⟩
            · simp only [htp, ↓reduceIte] at hnz'; exact absurd rfl hnz'
        · let xb : Fin A.numVerts := ⟨(sc.1.getD i (0, 0)).1, hbn⟩
          let xc : Fin A.numVerts := ⟨(sc.1.getD i (0, 0)).2, hcn⟩
          have hle := h.map_rel 0 ![xc, xb]
          have hco : h ∘ ![xc, xb] = ![h xc, h xb] := by ext s; fin_cases s <;> rfl
          rw [hco] at hle
          have hnz' : (S.toGraph H₃).struct.interp 0 ![h xc, h xb] ≠ .zero :=
            fun hz ↦ h2 (posetStar_eq_zero_of_le_zero (hz ▸ hle))
          rw [S.toGraph_interp] at hnz'
          rw [S.isBase_iff] at hnb_c; rw [S.intTriple_eq] at htr_c
          have htr_c' : decodeTriple3 ⟨((h xc).1 - H₃.numVerts) / S.numInt, _⟩ = t := htr_c
          have hof_eq : ⟨((h xc).1 - H₃.numVerts) % S.numInt, Nat.mod_lt _ S.numInt_pos⟩ =
              S.intOffset H₃ (h xc) := Fin.ext (S.intOffset_val H₃ _).symm
          have hbx : (h xb).1 < H₃.numVerts := hb
          have hncx : ¬ (h xc).1 < H₃.numVerts := hnb_c
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hbx, hncx, ↓reduceDIte] at hnz'
          cases hp : S.portOf (S.intOffset H₃ (h xc)) with
          | none =>
            have hp0 : S.portOf ⟨((h xc).1 - H₃.numVerts) % S.numInt,
                Nat.mod_lt _ S.numInt_pos⟩ = none := hof_eq.symm ▸ hp
            simp only [hp0] at hnz'; exact absurd rfl hnz'
          | some p =>
            have hp0 : S.portOf ⟨((h xc).1 - H₃.numVerts) % S.numInt,
                Nat.mod_lt _ S.numInt_pos⟩ = some p := hof_eq.symm ▸ hp
            simp only [hp0, htr_c'] at hnz'
            by_cases htp : t p = ⟨(h xb).1, hb⟩
            · exact ⟨p, hb, hp, htp⟩
            · simp only [htp, ↓reduceIte] at hnz'; exact absurd rfl hnz'
      let hhatFun (u : Fin sc.2.2.numVerts) :
          Fin (S.gadgetGraph (H₃.struct.interp 0 t)).numVerts :=
        if hu : u.1 < sc.1.length then
          ⟨(hleaf_p u.1 hu).choose.1,
            (S.gadgetGraph_numVerts _).symm ▸
              Nat.lt_of_lt_of_le (hleaf_p u.1 hu).choose.2 (Nat.le_add_right _ _)⟩
        else
          let hc_lt : u.1 - sc.1.length < sc.2.1.length := by
            have hu2 : u.1 < sc.1.length + sc.2.1.length :=
              (S.rawSplitComp_numVerts raw mb rep) ▸ u.2
            omega
          have hcm : sc.2.1.getD (u.1 - sc.1.length) 0 ∈ sc.2.1 := by
            simp [List.getD_eq_getElem?_getD, hc_lt]
          let cf : Fin n := ⟨sc.2.1.getD (u.1 - sc.1.length) 0, (hcl _ hcm).1⟩
          ⟨3 + (S.intOffset H₃ (h cf)).1,
            (S.gadgetGraph_numVerts _).symm ▸ Nat.add_lt_add_left (S.intOffset H₃ (h cf)).2 3⟩
      let hhat : sc.2.2.struct.Hom (S.gadgetGraph (H₃.struct.interp 0 t)).struct :=
        { toFun := hhatFun
          map_rel' := fun r u ↦ by
            obtain rfl : r = 0 := Fin.eq_zero r
            change (S.rawSplitComp raw mb rep).2.2.struct.interp 0 u ≤ _
            rw [S.rawSplitComp_interp]
            change (if (u 0).1 < sc.1.length then
                if (u 1).1 < sc.1.length then S.baseEdge
                else if (sc.1.getD (u 0).1 (0, 0)).2 == sc.2.1.getD ((u 1).1 - sc.1.length) 0 then
                  ev (sc.1.getD (u 0).1 (0, 0)).1 (sc.2.1.getD ((u 1).1 - sc.1.length) 0)
                else .zero
              else if (u 1).1 < sc.1.length then
                if (sc.1.getD (u 1).1 (0, 0)).2 == sc.2.1.getD ((u 0).1 - sc.1.length) 0 then
                  ev (sc.2.1.getD ((u 0).1 - sc.1.length) 0) (sc.1.getD (u 1).1 (0, 0)).1
                else .zero
              else ev (sc.2.1.getD ((u 0).1 - sc.1.length) 0)
                (sc.2.1.getD ((u 1).1 - sc.1.length) 0)) ≤ _
            split_ifs with hx hy hcc hy' hcc'
            · have hco2 : hhatFun ∘ u = ![hhatFun (u 0), hhatFun (u 1)] := by
                ext s; fin_cases s <;> rfl
              have h0lt : (hhatFun (u 0)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_left hx]; exact (hleaf_p (u 0).1 hx).choose.2
              have h1lt : (hhatFun (u 1)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_left hy]; exact (hleaf_p (u 1).1 hy).choose.2
              rw [hco2, S.gadgetGraph_interp_port_port _ 0 h0lt h1lt]
            · simp only [beq_iff_eq] at hcc
              obtain ⟨hb, hp, htp⟩ := (hleaf_p (u 0).1 hx).choose_spec
              let p := (hleaf_p (u 0).1 hx).choose
              have hbn : (sc.1.getD (u 0).1 (0, 0)).1 < n := (hlv (u 0).1 hx).1
              have hc1_lt : (u 1).1 - sc.1.length < sc.2.1.length := by
                have hu1 : (u 1).1 < sc.1.length + sc.2.1.length :=
                  (S.rawSplitComp_numVerts raw mb rep) ▸ (u 1).2
                omega
              have hcm : sc.2.1.getD ((u 1).1 - sc.1.length) 0 ∈ sc.2.1 := by
                simp [List.getD_eq_getElem?_getD, hc1_lt]
              have hcn : sc.2.1.getD ((u 1).1 - sc.1.length) 0 < n := (hcl _ hcm).1
              obtain ⟨hnb, htr⟩ := hcl_int _ hcm hcn
              have hcf_eq : (⟨(sc.1.getD (u 0).1 (0, 0)).2, (hcl _ (hlv (u 0).1 hx).2.1).1⟩ :
                  Fin n) = ⟨sc.2.1.getD ((u 1).1 - sc.1.length) 0, hcn⟩ := Fin.ext hcc
              have hp' : S.portOf (S.intOffset H₃ (h ⟨_, hcn⟩)) = some p := by
                rw [← hcf_eq]; exact hp
              let xb : Fin A.numVerts := ⟨(sc.1.getD (u 0).1 (0, 0)).1, hbn⟩
              let xc : Fin A.numVerts := ⟨sc.2.1.getD ((u 1).1 - sc.1.length) 0, hcn⟩
              have hle := h.map_rel 0 ![xb, xc]
              have hco : h ∘ ![xb, xc] = ![h xb, h xc] := by ext s; fin_cases s <;> rfl
              rw [hco, S.toGraph_interp] at hle
              rw [S.isBase_iff] at hnb; rw [S.intTriple_eq] at htr
              have htr' : decodeTriple3 ⟨((h xc).1 - H₃.numVerts) / S.numInt, _⟩ = t := htr
              have hof_eq : S.intOffset H₃ (h xc) =
                  ⟨((h xc).1 - H₃.numVerts) % S.numInt, Nat.mod_lt _ S.numInt_pos⟩ :=
                Fin.ext (S.intOffset_val H₃ _)
              have hp0 : S.portOf ⟨((h xc).1 - H₃.numVerts) % S.numInt,
                  Nat.mod_lt _ S.numInt_pos⟩ = some p := hof_eq ▸ hp'
              have hbx : (h xb).1 < H₃.numVerts := hb
              have hncx : ¬ (h xc).1 < H₃.numVerts := hnb
              have htp' : t p = ⟨(h xb).1, hb⟩ := htp
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hbx, hncx, ↓reduceDIte, hp0,
                htr', htp', ↓reduceIte] at hle
              change ev _ _ ≤ _; rw [hev xb xc]
              have h0lt : (hhatFun (u 0)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_left hx]; exact p.2
              have h1ge : ¬ (hhatFun (u 1)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_right hy]; dsimp only; omega
              have hco2 : hhatFun ∘ u = ![hhatFun (u 0), hhatFun (u 1)] := by
                ext s; fin_cases s <;> rfl
              rw [hco2, S.gadgetGraph_interp_port_int _ 0 h0lt h1ge]
              have hof1 : ⟨(hhatFun (u 1)).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h1ge)
                  (hhatFun (u 1)).2⟩ = S.intOffset H₃ (h xc) := by
                ext; dsimp only [hhatFun, xc, n]; rw [dite_eq_right hy]; dsimp only; omega
              have hp_u0 : (⟨(hhatFun (u 0)).1, h0lt⟩ : Fin 3) = p := by
                ext; dsimp only [hhatFun]; rw [dite_eq_left hx]
              rw [hof1, hp', hp_u0]; simp only [↓reduceIte]; exact hof_eq ▸ hle
            · have hco2 : hhatFun ∘ u = ![hhatFun (u 0), hhatFun (u 1)] := by
                ext s; fin_cases s <;> rfl
              have h0lt : (hhatFun (u 0)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_left hx]; exact (hleaf_p (u 0).1 hx).choose.2
              have h1ge : ¬ (hhatFun (u 1)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_right hy]; dsimp only; omega
              rw [hco2, S.gadgetGraph_interp_port_int _ 0 h0lt h1ge]
              split_ifs <;> [exact S.zero_le_portToInt _ _; exact le_rfl]
            · simp only [beq_iff_eq] at hcc'
              obtain ⟨hb, hp, htp⟩ := (hleaf_p (u 1).1 hy').choose_spec
              let p := (hleaf_p (u 1).1 hy').choose
              have hbn : (sc.1.getD (u 1).1 (0, 0)).1 < n := (hlv (u 1).1 hy').1
              have hc0_lt : (u 0).1 - sc.1.length < sc.2.1.length := by
                have hu0 : (u 0).1 < sc.1.length + sc.2.1.length :=
                  (S.rawSplitComp_numVerts raw mb rep) ▸ (u 0).2
                omega
              have hcm : sc.2.1.getD ((u 0).1 - sc.1.length) 0 ∈ sc.2.1 := by
                simp [List.getD_eq_getElem?_getD, hc0_lt]
              have hcn : sc.2.1.getD ((u 0).1 - sc.1.length) 0 < n := (hcl _ hcm).1
              obtain ⟨hnb, htr⟩ := hcl_int _ hcm hcn
              have hcf_eq : (⟨(sc.1.getD (u 1).1 (0, 0)).2, (hcl _ (hlv (u 1).1 hy').2.1).1⟩ :
                  Fin n) = ⟨sc.2.1.getD ((u 0).1 - sc.1.length) 0, hcn⟩ := Fin.ext hcc'
              have hp' : S.portOf (S.intOffset H₃ (h ⟨_, hcn⟩)) = some p := by
                rw [← hcf_eq]; exact hp
              let xb : Fin A.numVerts := ⟨(sc.1.getD (u 1).1 (0, 0)).1, hbn⟩
              let xc : Fin A.numVerts := ⟨sc.2.1.getD ((u 0).1 - sc.1.length) 0, hcn⟩
              have hle := h.map_rel 0 ![xc, xb]
              have hco : h ∘ ![xc, xb] = ![h xc, h xb] := by ext s; fin_cases s <;> rfl
              rw [hco, S.toGraph_interp] at hle
              rw [S.isBase_iff] at hnb; rw [S.intTriple_eq] at htr
              have htr' : decodeTriple3 ⟨((h xc).1 - H₃.numVerts) / S.numInt, _⟩ = t := htr
              have hof_eq : S.intOffset H₃ (h xc) =
                  ⟨((h xc).1 - H₃.numVerts) % S.numInt, Nat.mod_lt _ S.numInt_pos⟩ :=
                Fin.ext (S.intOffset_val H₃ _)
              have hp0 : S.portOf ⟨((h xc).1 - H₃.numVerts) % S.numInt,
                  Nat.mod_lt _ S.numInt_pos⟩ = some p := hof_eq ▸ hp'
              have hbx : (h xb).1 < H₃.numVerts := hb
              have hncx : ¬ (h xc).1 < H₃.numVerts := hnb
              have htp' : t p = ⟨(h xb).1, hb⟩ := htp
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hbx, hncx, ↓reduceDIte, hp0,
                htr', htp', ↓reduceIte] at hle
              change ev _ _ ≤ _; rw [hev xc xb]
              have h0ge : ¬ (hhatFun (u 0)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_right hx]; dsimp only; omega
              have h1lt : (hhatFun (u 1)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_left hy']; exact p.2
              have hco2 : hhatFun ∘ u = ![hhatFun (u 0), hhatFun (u 1)] := by
                ext s; fin_cases s <;> rfl
              rw [hco2, S.gadgetGraph_interp_int_port _ 0 h0ge h1lt]
              have hof0 : ⟨(hhatFun (u 0)).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h0ge)
                  (hhatFun (u 0)).2⟩ = S.intOffset H₃ (h xc) := by
                ext; dsimp only [hhatFun, xc, n]; rw [dite_eq_right hx]; dsimp only; omega
              have hp_u1 : (⟨(hhatFun (u 1)).1, h1lt⟩ : Fin 3) = p := by
                ext; dsimp only [hhatFun]; rw [dite_eq_left hy']
              rw [hof0, hp', hp_u1]; simp only [↓reduceIte]; exact hof_eq ▸ hle
            · have hco2 : hhatFun ∘ u = ![hhatFun (u 0), hhatFun (u 1)] := by
                ext s; fin_cases s <;> rfl
              have h0ge : ¬ (hhatFun (u 0)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_right hx]; dsimp only; omega
              have h1lt : (hhatFun (u 1)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_left hy']; exact (hleaf_p (u 1).1 hy').choose.2
              rw [hco2, S.gadgetGraph_interp_int_port _ 0 h0ge h1lt]
              split_ifs <;> [exact S.zero_le_intToPort _ _; exact le_rfl]
            · have hc0_lt : (u 0).1 - sc.1.length < sc.2.1.length := by
                have hu0 : (u 0).1 < sc.1.length + sc.2.1.length :=
                  (S.rawSplitComp_numVerts raw mb rep) ▸ (u 0).2
                omega
              have hc1_lt : (u 1).1 - sc.1.length < sc.2.1.length := by
                have hu1 : (u 1).1 < sc.1.length + sc.2.1.length :=
                  (S.rawSplitComp_numVerts raw mb rep) ▸ (u 1).2
                omega
              have hcm1 : sc.2.1.getD ((u 0).1 - sc.1.length) 0 ∈ sc.2.1 := by
                simp [List.getD_eq_getElem?_getD, hc0_lt]
              have hcm2 : sc.2.1.getD ((u 1).1 - sc.1.length) 0 ∈ sc.2.1 := by
                simp [List.getD_eq_getElem?_getD, hc1_lt]
              have hcn1 : sc.2.1.getD ((u 0).1 - sc.1.length) 0 < n := (hcl _ hcm1).1
              have hcn2 : sc.2.1.getD ((u 1).1 - sc.1.length) 0 < n := (hcl _ hcm2).1
              obtain ⟨hnb1, htr1⟩ := hcl_int _ hcm1 hcn1
              obtain ⟨hnb2, htr2⟩ := hcl_int _ hcm2 hcn2
              rw [S.intTriple_eq] at htr1 htr2
              have hidx_val : ((h ⟨_, hcn1⟩).1 - H₃.numVerts) / S.numInt =
                  ((h ⟨_, hcn2⟩).1 - H₃.numVerts) / S.numInt := by
                have hc := congrArg encodeTriple3 (htr1.trans htr2.symm)
                simp only [encodeTriple3_decodeTriple3] at hc
                exact congrArg Fin.val hc
              let xc1 : Fin A.numVerts := ⟨sc.2.1.getD ((u 0).1 - sc.1.length) 0, hcn1⟩
              let xc2 : Fin A.numVerts := ⟨sc.2.1.getD ((u 1).1 - sc.1.length) 0, hcn2⟩
              have hle := h.map_rel 0 ![xc1, xc2]
              have hco : h ∘ ![xc1, xc2] = ![h xc1, h xc2] := by ext s; fin_cases s <;> rfl
              rw [hco, S.toGraph_interp] at hle
              rw [S.isBase_iff] at hnb1 hnb2
              have hof1 : S.intOffset H₃ (h xc1) =
                  ⟨((h xc1).1 - H₃.numVerts) % S.numInt, Nat.mod_lt _ S.numInt_pos⟩ :=
                Fin.ext (S.intOffset_val H₃ _)
              have hof2 : S.intOffset H₃ (h xc2) =
                  ⟨((h xc2).1 - H₃.numVerts) % S.numInt, Nat.mod_lt _ S.numInt_pos⟩ :=
                Fin.ext (S.intOffset_val H₃ _)
              have hidx_fin : (⟨((h xc1).1 - H₃.numVerts) / S.numInt,
                  (Nat.div_lt_iff_lt_mul S.numInt_pos).mpr
                    (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hnb1)
                      ((h xc1).2.trans_eq (S.toGraph_numVerts H₃)))⟩ :
                  Fin (H₃.numVerts ^ 3)) =
                ⟨((h xc2).1 - H₃.numVerts) / S.numInt,
                  (Nat.div_lt_iff_lt_mul S.numInt_pos).mpr
                    (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hnb2)
                      ((h xc2).2.trans_eq (S.toGraph_numVerts H₃)))⟩ :=
                Fin.ext hidx_val
              have hn1 : ¬ (h xc1).1 < H₃.numVerts := hnb1
              have hn2 : ¬ (h xc2).1 < H₃.numVerts := hnb2
              have htr2' : decodeTriple3 ⟨((h xc2).1 - H₃.numVerts) / S.numInt, _⟩ = t := htr2
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hn1, hn2, ↓reduceDIte,
                hidx_fin, ↓reduceIte, htr2', ← hof1, ← hof2] at hle
              change ev _ _ ≤ _; rw [hev xc1 xc2]
              have h0ge : ¬ (hhatFun (u 0)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_right hx]; dsimp only; omega
              have h1ge : ¬ (hhatFun (u 1)).1 < 3 := by
                dsimp only [hhatFun]; rw [dite_eq_right hy']; dsimp only; omega
              have hco2 : hhatFun ∘ u = ![hhatFun (u 0), hhatFun (u 1)] := by
                ext s; fin_cases s <;> rfl
              rw [hco2, S.gadgetGraph_interp_int_int _ 0 h0ge h1ge]
              have hu0_of : ⟨(hhatFun (u 0)).1 - 3,
                  Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h0ge) (hhatFun (u 0)).2⟩ =
                  S.intOffset H₃ (h xc1) := by
                ext; dsimp only [hhatFun]; rw [dite_eq_right hx]
                exact Nat.add_sub_cancel_left 3 _
              have hu1_of : ⟨(hhatFun (u 1)).1 - 3,
                  Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h1ge) (hhatFun (u 1)).2⟩ =
                  S.intOffset H₃ (h xc2) := by
                ext; dsimp only [hhatFun]; rw [dite_eq_right hy']
                exact Nat.add_sub_cancel_left 3 _
              rw [hu0_of, hu1_of]; exact hle }
      have hh_eq : ∀ u, hhat u = hhatFun u := fun _ ↦ rfl
      refine ⟨t, hhat, fun i hi ↦ ?_⟩
      obtain ⟨hb, _, htp⟩ := (hleaf_p i hi).choose_spec
      have hhi : (hhat ⟨i, (S.rawSplitComp_numVerts raw mb rep).symm ▸
          Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩).1 = ((hleaf_p i hi).choose : ℕ) := by
        rw [hh_eq]; dsimp only [hhatFun]; rw [dite_eq_left hi]
      exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq hhi) (hleaf_p i hi).choose.2,
        hb, (congrArg t (Fin.ext hhi)).trans htp⟩
    have hall : allOk = true := by
      simp only [allOk, hbok, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
      intro rep hrep
      obtain ⟨t, hhat, _⟩ := hlift rep hrep
      have hS : dec .star (S.rawSplitComp raw mb rep).2.2 = true :=
        (hdec .star _).mpr ⟨(S.gadgetMonoHom le_top).comp hhat⟩
      dsimp only [codeOf]; rw [labelCode_eq, hS]; simp only [Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]; split_ifs <;> omega
    -- `h` respects `mapSt` on base vertices.
    have hmap_resp : ∀ b₁ b₂ : ℕ, (hb1 : b₁ < n) → (hb2 : b₂ < n) →
        mapSt b₁ b₂ = true → h ⟨b₁, hb1⟩ = h ⟨b₂, hb2⟩ := by
      intro b₁ b₂ hb1 hb2 hst
      simp only [mapSt, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hst
      rcases hst with ⟨_, rep, hrep, i₁, hi₁, i₂, hi₂, ⟨he1, he2⟩, hlp⟩
      have hcpos : 0 < codeOf rep := by
        have ha := (Bool.and_eq_true_iff.mp hall).2
        exact of_decide_eq_true ((List.all_eq_true.mp ha) rep hrep)
      obtain ⟨h₀, hh₀⟩ := hsim_witness hbok rep hrep hcpos
      obtain ⟨t, hhat, hhat_p⟩ := hlift rep hrep
      obtain ⟨_, _, _, _, hconn⟩ := hsplit_props hbok rep hrep
      let u1 : Fin (S.rawSplitComp raw mb rep).2.2.numVerts :=
        ⟨i₁, (S.rawSplitComp_numVerts raw mb rep).symm ▸
          Nat.lt_of_lt_of_le hi₁ (Nat.le_add_right _ _)⟩
      let u2 : Fin (S.rawSplitComp raw mb rep).2.2.numVerts :=
        ⟨i₂, (S.rawSplitComp_numVerts raw mb rep).symm ▸
          Nat.lt_of_lt_of_le hi₂ (Nat.le_add_right _ _)⟩
      have hh0_eq : (h₀ u1).1 = (h₀ u2).1 := by
        rw [hh₀ i₁ hi₁, hh₀ i₂ hi₂]
        change (leafPort rep i₁).1 = (leafPort rep i₂).1; exact congrArg Fin.val hlp
      have hhat_eq : (hhat u1).1 = (hhat u2).1 := by
        rcases S.cond5_port_compat _ _ _ h₀ hhat (hconn _ h₀).2.1 with hc | hf
        · exact congrArg Fin.val (hc u1 u2 (((hconn _ h₀).1 u1).mpr hi₁)
            (((hconn _ h₀).1 u2).mpr hi₂)).2
        · rw [← hf u1 (((hconn _ h₀).1 u1).mpr hi₁), ← hf u2 (((hconn _ h₀).1 u2).mpr hi₂), hh0_eq]
      obtain ⟨hp1, hbase1, htp1⟩ := hhat_p i₁ hi₁
      obtain ⟨hp2, hbase2, htp2⟩ := hhat_p i₂ hi₂
      have htp_eq : t ⟨(hhat u1).1, hp1⟩ = t ⟨(hhat u2).1, hp2⟩ :=
        congrArg t (Fin.ext hhat_eq)
      rw [htp1, htp2] at htp_eq
      have hv_eq := congrArg Fin.val htp_eq
      dsimp only at hv_eq
      exact Fin.ext (by simpa only [he1, he2] using hv_eq)
    have hmr_resp : ∀ b : ℕ, (hbn : b < n) → isB b = true →
        ∃ hrn : mapRep b < n, h ⟨mapRep b, hrn⟩ = h ⟨b, hbn⟩ ∧
          (h ⟨mapRep b, hrn⟩).1 < H₃.numVerts := by
      intro b hbn hbb
      have hm := headD_reachClass_mem (step := mapSt) hbn
      obtain ⟨_, hrn, hrt⟩ := mem_reachClass_iff.mp hm
      have heq : h ⟨b, hbn⟩ = h ⟨mapRep b, hrn⟩ := by
        clear hm
        suffices ∀ v, Relation.ReflTransGen (fun x y ↦ x < n ∧ y < n ∧ mapSt x y = true) b v →
            ∀ hvn : v < n, h ⟨b, hbn⟩ = h ⟨v, hvn⟩ from this (mapRep b) hrt hrn
        intro v hbv
        induction hbv with
        | refl => intro _; rfl
        | @tail x y _ hxy ih =>
          intro hyn; exact (ih hxy.1).trans (hmap_resp x y hxy.1 hyn hxy.2.2)
      refine ⟨hrn, heq.symm, ?_⟩
      rw [heq.symm]
      exact (S.cond3_spec H₃ A h ⟨b, hbn⟩).mpr hbb
    -- Construct `g : reduceRaw A → liftStarToEmpty H₃`.
    have hred_eq : S.reduceRaw dec raw mb =
        { numVerts := mB + 3 * intReps.length
          struct := { interp := fun _ t ↦
            (List.range intReps.length).foldl (fun acc r ↦
              match codeToOptStar (codeOf (intReps.getD r 0)) with
              | some v =>
                if (portVert r 0 == (t 0).1) && (portVert r 1 == (t 1).1) &&
                    (portVert r 2 == (t 2).1) then acc ⊔ posetStarEmbedEmpty v else acc
              | none => acc) .empty } } :=
      ite_eq_right (by change (!allOk) = true → False; rw [hall]; decide)
    change S.reduceRaw dec raw mb ∈ MPEmpty ternarySig (liftStarToEmpty H₃)
    rw [hred_eq]
    by_cases hn0 : n = 0
    · have hmB0 : baseReps.length = 0 := by
        have he : baseReps = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
          have := List.mem_range.mp (List.mem_of_mem_filter hx); omega
        simp [he]
      have hir0 : intReps.length = 0 := by
        have he : intReps = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
          have := List.mem_range.mp (List.mem_of_mem_filter hx); omega
        simp [he]
      have hN0 : mB + 3 * intReps.length = 0 := by dsimp only [mB]; omega
      exact ⟨⟨fun u ↦ by have hu : u.1 < mB + 3 * intReps.length := u.2; omega,
        fun _ t ↦ by have hu : (t 0).1 < mB + 3 * intReps.length := (t 0).2; omega⟩⟩
    · have hHpos : 0 < H₃.numVerts := by
        have hw : (h ⟨0, Nat.pos_of_ne_zero hn0⟩).1 <
            H₃.numVerts + H₃.numVerts ^ 3 * S.numInt :=
          S.toGraph_numVerts H₃ ▸ (h ⟨0, Nat.pos_of_ne_zero hn0⟩).2
        by_contra h0; have hz : H₃.numVerts = 0 := by omega
        rw [hz] at hw; simp only [zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] at hw; omega
      let y0 : Fin H₃.numVerts := ⟨0, hHpos⟩
      let gFun (u : ℕ) : Fin H₃.numVerts :=
        if hk : u < baseReps.length then
          let b := baseReps[u]
          if hb : b < n ∧ isB b = true then
            ⟨(h ⟨b, hb.1⟩).1, (S.cond3_spec H₃ A h ⟨b, hb.1⟩).mpr hb.2⟩
          else y0
        else
          let r := (u - baseReps.length) / 3
          let p : Fin 3 := ⟨(u - baseReps.length) % 3, Nat.mod_lt _ (by decide)⟩
          if hr : r < intReps.length then
            (hlift intReps[r] (List.getElem_mem hr)).choose p
          else y0
      refine ⟨⟨fun u ↦ gFun u.1, fun r_rel tup ↦ ?_⟩⟩
      obtain rfl : r_rel = 0 := Fin.eq_zero r_rel
      let stepF (r : ℕ) : PosetEmpty := match codeToOptStar (codeOf (intReps.getD r 0)) with
        | some v => if (portVert r 0 == (tup 0).1) && (portVert r 1 == (tup 1).1) &&
            (portVert r 2 == (tup 2).1) then posetStarEmbedEmpty v else .empty
        | none => .empty
      suffices (List.range intReps.length).foldl (fun acc r ↦ acc ⊔ stepF r) .empty ≤
          posetStarEmbedEmpty (H₃.struct.interp 0 fun s ↦ gFun (tup s).1) by
        have hfeq : (List.range intReps.length).foldl (fun acc r ↦
            match codeToOptStar (codeOf (intReps.getD r 0)) with
            | some v => if (portVert r 0 == (tup 0).1) && (portVert r 1 == (tup 1).1) &&
                (portVert r 2 == (tup 2).1) then acc ⊔ posetStarEmbedEmpty v else acc
            | none => acc) .empty =
            (List.range intReps.length).foldl (fun acc r ↦ acc ⊔ stepF r) .empty := by
          congr 1; funext acc r; dsimp only [stepF]
          cases codeToOptStar (codeOf (intReps.getD r 0)) with
          | none => exact (sup_bot_eq acc).symm
          | some v => split_ifs <;> [rfl; exact (sup_bot_eq acc).symm]
        change (List.range intReps.length).foldl _ .empty ≤ posetStarEmbedEmpty _
        rwa [hfeq]
      rw [foldl_sup_posetEmpty_le]
      refine ⟨bot_le, fun r hr_mem ↦ ?_⟩
      dsimp only [stepF]
      have hr : r < intReps.length := List.mem_range.mp hr_mem
      have hrep_get : intReps.getD r 0 = intReps[r] := by simp [List.getD_eq_getElem?_getD, hr]
      have hrep_mem : intReps[r] ∈ intReps := List.getElem_mem hr
      simp only [hrep_get]
      cases hopt : codeToOptStar (codeOf intReps[r]) with
      | none => exact bot_le
      | some v =>
        split_ifs with hmatch
        · refine posetStarEmbedEmpty.map_rel_iff.mpr ?_
          let t_r := (hlift intReps[r] hrep_mem).choose
          obtain ⟨hhat, hhat_p⟩ := (hlift intReps[r] hrep_mem).choose_spec
          have hcpos : 0 < codeOf intReps[r] := by
            by_contra h0
            have hz : codeOf intReps[r] = 0 := by omega
            rw [hz, codeToOptStar_zero] at hopt; cases hopt
          obtain ⟨h₀, hh₀⟩ := hsim_witness hbok intReps[r] hrep_mem hcpos
          -- Since `codeToOptStar (codeOf rep) = some v`, `v = codeToTag (codeOf rep)`,
          -- `v ≤ R^{H_3}(t_r)`, and there exists `v' ≠ v` with `splitComp ↛ T^{v'}`.
          let B := (S.rawSplitComp raw mb intReps[r]).2.2
          have hB_tr : dec (H₃.struct.interp 0 t_r) B = true := (hdec _ B).mpr ⟨hhat⟩
          have hv_props : codeToTag (codeOf intReps[r]) = v ∧ v ≤ H₃.struct.interp 0 t_r ∧
              ∃ v' : PosetStar, v' ≠ v ∧ ¬ Nonempty (B.struct.Hom (S.gadgetGraph v').struct) := by
            dsimp only [codeOf] at hopt; rw [labelCode_eq] at hopt; change _ = some v at hopt
            have hb_rw : (S.rawSplitComp raw mb intReps[r]).2.2 = B := rfl
            rw [hb_rw] at hopt
            cases b0 : dec .zero B <;> cases b1 : dec .one B <;> cases bS : dec .star B <;>
              simp only [b0, b1, bS, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, codeToOptStar_zero,
                codeToOptStar_one, codeToOptStar_two, codeToOptStar_three, codeToOptStar_four,
                Option.some.injEq, reduceCtorEq] at hopt
            · subst hopt
              refine ⟨by simp [codeOf, labelCode_eq, hb_rw, b0, b1, bS, codeToTag_four], ?_,
                .zero, by decide, fun h0 ↦ by rw [(hdec .zero B).mpr h0] at b0; cases b0⟩
              cases hw : H₃.struct.interp 0 t_r
              · rw [hw, b0] at hB_tr; cases hB_tr
              · rw [hw, b1] at hB_tr; cases hB_tr
              · exact le_rfl
            · subst hopt
              refine ⟨by simp [codeOf, labelCode_eq, hb_rw, b0, b1, bS, codeToTag_three], ?_,
                .zero, by decide, fun h0 ↦ by rw [(hdec .zero B).mpr h0] at b0; cases b0⟩
              cases hw : H₃.struct.interp 0 t_r
              · rw [hw, b0] at hB_tr; cases hB_tr
              · exact le_rfl
              · exact le_top
            · subst hopt
              refine ⟨by simp [codeOf, labelCode_eq, hb_rw, b0, b1, bS, codeToTag_two], ?_,
                .one, by decide, fun h1 ↦ by rw [(hdec .one B).mpr h1] at b1; cases b1⟩
              cases hw : H₃.struct.interp 0 t_r
              · exact le_rfl
              · rw [hw, b1] at hB_tr; cases hB_tr
              · exact le_top
          obtain ⟨htag_eq, hv_le, v', hv'ne, hno_v'⟩ := hv_props
          -- Also `gFun (tup p) = t_r p` for each `p ∈ {0, 1, 2}` by `cond5_port_rigid`!
          have hg_eq : (fun s : Fin 3 ↦ gFun (tup s).1) = t_r := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            ext p
            have htp_eq : (tup p).1 = (let lv := (S.rawSplitComp raw mb intReps[r]).1
                match (List.range lv.length).filter (fun i ↦ leafPort intReps[r] i == p) with
                | i :: _ => classIdx (lv.getD i (0, 0)).1
                | [] => baseReps.length + 3 * r + p.1) := by
              dsimp only [portVert, mB] at hmatch; simp only [hrep_get] at hmatch
              fin_cases p
              · exact hmatch.1.1.symm
              · exact hmatch.1.2.symm
              · exact hmatch.2.symm
            rw [htp_eq]; dsimp only
            cases hhits : (List.range (S.rawSplitComp raw mb intReps[r]).1.length).filter
                (fun i ↦ leafPort intReps[r] i == p) with
            | nil =>
              have hge : ¬ baseReps.length + 3 * r + p.1 < baseReps.length := by omega
              have hdiv : (baseReps.length + 3 * r + p.1 - baseReps.length) / 3 = r := by
                have hs : baseReps.length + 3 * r + p.1 - baseReps.length = 3 * r + p.1 := by omega
                rw [hs, Nat.mul_add_div (by decide), Nat.div_eq_of_lt p.2, add_zero]
              have hmod : (baseReps.length + 3 * r + p.1 - baseReps.length) % 3 = p.1 := by
                have hs : baseReps.length + 3 * r + p.1 - baseReps.length = 3 * r + p.1 := by omega
                rw [hs, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2]
              dsimp only [gFun]; rw [dite_eq_right hge]
              simp only [hdiv, hmod, hr, ↓reduceDIte, Fin.eta]
              have hch : ∀ (r' : ℕ) (hr' : r' < intReps.length), r' = r →
                  (hlift intReps[r'] (List.getElem_mem hr')).choose p = t_r p := by
                rintro _ _ rfl; rfl
              exact congrArg Fin.val (hch _ _ hdiv)
            | cons i is =>
              have him := List.mem_filter.mp (hhits ▸ List.mem_cons_self)
              have hi : i < (S.rawSplitComp raw mb intReps[r]).1.length := List.mem_range.mp him.1
              have hlpi : leafPort intReps[r] i = p := by simpa [beq_iff_eq] using him.2
              obtain ⟨_, hlv, _, _, hconn⟩ := hsplit_props hbok intReps[r] hrep_mem
              obtain ⟨hbn, _, hbb, _⟩ := hlv i hi
              obtain ⟨hck_lt, hck_val⟩ := hclassIdx_spec _ hbn hbb
              obtain ⟨hrn, hhr, hhr_lt⟩ := hmr_resp _ hbn hbb
              have hbr_eq : baseReps[classIdx ((S.rawSplitComp raw mb intReps[r]).1.getD i (0,
                0)).1]'hck_lt =
                  mapRep ((S.rawSplitComp raw mb intReps[r]).1.getD i (0, 0)).1 := by
                have hge_ck : baseReps.getD (classIdx ((S.rawSplitComp raw mb intReps[r]).1.getD
                    i (0, 0)).1) 0 =
                    baseReps[classIdx ((S.rawSplitComp raw mb intReps[r]).1.getD i (0,
                      0)).1]'hck_lt := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hck_lt, Option.getD_some]
                exact hge_ck.symm.trans hck_val
              have hrb : isB (mapRep ((S.rawSplitComp raw mb intReps[r]).1.getD i (0, 0)).1) =
                true := by
                have hbm : baseReps[classIdx _]'hck_lt ∈ baseReps := List.getElem_mem hck_lt
                rw [hbr_eq] at hbm
                exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp hbm).2).1
              have hgval : gFun (classIdx ((S.rawSplitComp raw mb intReps[r]).1.getD i (0, 0)).1) =
                  ⟨(h ⟨((S.rawSplitComp raw mb intReps[r]).1.getD i (0, 0)).1, hbn⟩).1,
                    hhr ▸ hhr_lt⟩ := by
                dsimp only [gFun]; rw [dite_eq_left hck_lt]
                have hbr' : baseReps[classIdx ((S.rawSplitComp raw mb intReps[r]).1.getD i (0,
                  0)).1]
                    < n ∧ isB baseReps[classIdx ((S.rawSplitComp raw mb intReps[r]).1.getD i (0,
                      0)).1]
                    = true := by rw [hbr_eq]; exact ⟨hrn, hrb⟩
                rw [dite_eq_left hbr']; ext; dsimp only
                have hfe : (⟨baseReps[classIdx _], hbr'.1⟩ : Fin n) = ⟨mapRep _, hrn⟩ :=
                  Fin.ext hbr_eq
                rw [hfe]; exact congrArg Fin.val hhr
              let w := H₃.struct.interp 0 t_r
              let h₀' : B.struct.Hom (S.gadgetGraph w).struct :=
                (S.gadgetMonoHom (htag_eq.symm ▸ hv_le)).comp h₀
              let ui : Fin B.numVerts :=
                ⟨i, (S.rawSplitComp_numVerts raw mb intReps[r]).symm ▸
                  Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
              have hh0'_ui : (h₀' ui).1 = p.1 := by
                have h0i := congrArg Fin.val (hh₀ i hi)
                dsimp only [h₀', B, raw, ui, leafPort] at h0i hlpi ⊢
                exact h0i.trans (congrArg Fin.val hlpi)
              have hhat_ui : (hhat ui).1 = p.1 := by
                by_cases hwn : ∃ w' : PosetStar, w' ≠ w ∧
                    ¬ Nonempty (B.struct.Hom (S.gadgetGraph w').struct)
                · obtain ⟨w', hw'ne, hnw'⟩ := hwn
                  have heq := S.cond5_port_rigid B w w' hw'ne.symm h₀' hnw' (hconn w h₀').2.2
                    hhat ui (((hconn w h₀').1 ui).mpr hi)
                  rw [← heq, hh0'_ui]
                · -- Since `B ↛ T^{v'}` (`v' ≠ v`), `w = v'` is impossible, so `w = .star`
                  -- and `v' ≠ .star` gives `w' := v' ≠ w` with `B ↛ T^{w'}`!
                  have hv'nw : v' ≠ w := fun e ↦ hno_v' (e ▸ ⟨hhat⟩)
                  exact absurd ⟨v', hv'nw, hno_v'⟩ hwn
              obtain ⟨hpi, _, htpi⟩ := hhat_p i hi
              have hp_fin : (⟨(hhat ui).1, hpi⟩ : Fin 3) = p := Fin.ext hhat_ui
              rw [hp_fin] at htpi
              rw [hgval, ← htpi]
          rwa [hg_eq]
        · exact bot_le

/-- Backward direction of `reduce_mem_mpEmpty_iff`: for nontrivial `H_3`,
`S.reduceRaw dec (toRaw A) (S.markBase A) ∈ MP_∅^{\tilde{σ}}(liftStarToEmpty H_3)` implies
`A ∈ MP_⋆(S.toGraph H_3)`. -/
private theorem mpStar_of_reduce_mem_mpEmpty (S : BulinGadgetScheme)
    (dec : PosetStar → FinRelStruct FinSignature.dirGraphSig PosetStar → Bool)
    (hdec : ∀ v B, dec v B = true ↔ B ∈ MPStarGraph (S.gadgetGraph v))
    {H₃ : FinRelStruct ternarySig PosetStar} (hH₃ : IsNontrivialTarget H₃)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar)
    (hred : S.reduceRaw dec (toRaw A) (S.markBase A) ∈ MPEmpty ternarySig (liftStarToEmpty H₃)) :
    A ∈ MPStarGraph (S.toGraph H₃) := by
  let raw := toRaw A; let mb := S.markBase A; let n := A.numVerts
  let isB (u : ℕ) : Bool := mb.getD u false
  let ev (u v : ℕ) : PosetStar := rawLookup .zero 0 2 raw [u, v]
  have hev (u v : Fin n) : ev u.1 v.1 = A.struct.interp 0 ![u, v] :=
    rawLookup_toRaw .zero A 0 ![u, v]
  let intSt (u v : ℕ) : Bool := !isB u && !isB v && ((ev u v != .zero) || (ev v u != .zero))
  have hintSt_sym (u v) : intSt u v = intSt v u := by
    dsimp [intSt]; rw [Bool.and_comm (!isB u) (!isB v), Bool.or_comm]
  let intRep (a : ℕ) := (reachClass n intSt a).headD a
  let intReps := (List.range n).filter fun a ↦ !isB a && (intRep a == a)
  let baseOk : Bool := (List.range n).all fun u ↦ if isB u then
      (List.range n).all fun v ↦ if isB v then decide (ev u v ≤ S.baseEdge) else true
    else ev u u == .zero
  let codeOf (rep : ℕ) : ℕ := let B := (S.rawSplitComp raw mb rep).2.2
    labelCode (dec .zero B) (dec .one B) (dec .star B)
  let allOk : Bool := baseOk && intReps.all fun rep ↦ decide (0 < codeOf rep)
  let leafPort (rep i : ℕ) : Fin 3 := let sc := S.rawSplitComp raw mb rep
    let v := codeToTag (codeOf rep)
    (([0, 1, 2] : List (Fin 3)).filter fun p ↦ dec v (pinPort S v sc.2.2 sc.1.length i p)).headD 0
  let mapSt (b₁ b₂ : ℕ) : Bool := isB b₁ && isB b₂ && intReps.any fun rep ↦
    let lv := (S.rawSplitComp raw mb rep).1
    (List.range lv.length).any fun i₁ ↦ (List.range lv.length).any fun i₂ ↦
      ((lv.getD i₁ (0, 0)).1 == b₁) && ((lv.getD i₂ (0, 0)).1 == b₂) &&
        (leafPort rep i₁ == leafPort rep i₂)
  have hmapSt_sym (b₁ b₂) : mapSt b₁ b₂ = mapSt b₂ b₁ := Bool.eq_iff_iff.mpr <| by
    suffices ∀ x y, mapSt x y = true → mapSt y x = true from ⟨this b₁ b₂, this b₂ b₁⟩
    intro x y hx; simp only [mapSt, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      beq_iff_eq] at hx ⊢
    rcases hx with ⟨⟨hx1, hy1⟩, rep, hrep, i₁, hi₁, i₂, hi₂, ⟨hb1, hb2⟩, hlp⟩
    exact ⟨⟨hy1, hx1⟩, rep, hrep, i₂, hi₂, i₁, hi₁, ⟨hb2, hb1⟩, hlp.symm⟩
  let mapRep (b : ℕ) : ℕ := (reachClass n mapSt b).headD b
  let baseReps : List ℕ := (List.range n).filter fun b ↦ isB b && (mapRep b == b)
  let mB := baseReps.length
  let classIdx (b : ℕ) := ((List.range mB).filter fun k ↦ baseReps.getD k 0 == mapRep b).headD 0
  have hclassIdx_spec : ∀ b : ℕ, b < n → isB b = true →
      classIdx b < mB ∧ baseReps.getD (classIdx b) 0 = mapRep b := fun b hbn hbb ↦
    baseClassIdx_spec hmapSt_sym
      (fun _ _ h ↦ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2) hbn hbb
  have hclassIdx_eq : ∀ b₁ b₂ : ℕ, b₁ < n → b₂ < n → mapSt b₁ b₂ = true →
      classIdx b₁ = classIdx b₂ := by
    intro b₁ b₂ h1 h2 hst
    have hmr : mapRep b₁ = mapRep b₂ :=
      (headD_reachClass_eq_iff hmapSt_sym h1 h2).mpr
        (mem_reachClass_iff.mpr ⟨h1, h2, .single ⟨h1, h2, hst⟩⟩)
    simp [classIdx, hmr]
  have hsplit_props := S.rawSplitComp_props A mb
  have hsim_witness := S.sim_witness_of_code_pos dec hdec A mb
  · obtain ⟨g⟩ := hred
    have hall : allOk = true := by
      by_contra hnot
      have hf : allOk = false := Bool.eq_false_iff.mpr hnot
      have hrej : S.reduceRaw dec (toRaw A) (S.markBase A) = allStarOne ternarySig PosetEmpty :=
        ite_eq_left (by change (!allOk) = true; rw [hf]; rfl)
      rw [hrej] at g
      have hnt : IsNontrivialTarget (liftStarToEmpty H₃) := fun ⟨x, hx⟩ ↦
        hH₃ ⟨x, fun i ↦ by
          have := hx i
          change posetStarEmbedEmpty (H₃.struct.interp i (fun _ ↦ x)) = .star at this
          cases hv : H₃.struct.interp i (fun _ ↦ x) <;> rw [hv] at this <;>
            first | rfl | cases this⟩
      exact ((obs_trivial_empty (liftStarToEmpty H₃)).2.mp hnt) ⟨g⟩
    obtain ⟨hbok, hcodes⟩ := Bool.and_eq_true_iff.mp hall
    have hcode_pos : ∀ rep ∈ intReps, 0 < codeOf rep := fun rep hr ↦
      of_decide_eq_true ((List.all_eq_true.mp hcodes) rep hr)
    by_cases hn0 : n = 0
    · exact ⟨⟨fun u ↦ absurd u.2 (by dsimp [n] at hn0; omega),
        fun _ t ↦ absurd (t 0).2 (by dsimp [n] at hn0; omega)⟩⟩
    · have hNpos : 0 < mB + 3 * intReps.length := by
        have h0 : 0 < n := Nat.pos_of_ne_zero hn0
        by_cases hb0 : isB 0 = true
        · exact Nat.lt_add_right _ (Nat.zero_lt_of_lt (hclassIdx_spec 0 h0 hb0).1)
        · have hf0 : isB 0 = false := Bool.eq_false_iff.mpr hb0
          have hm := headD_reachClass_mem (step := intSt) h0
          obtain ⟨_, hrn, hrt⟩ := mem_reachClass_iff.mp hm
          have hrf : isB (intRep 0) = false := by
            have aux : ∀ w, Relation.ReflTransGen
                (fun u v ↦ u < n ∧ v < n ∧ intSt u v = true) 0 w → isB w = false := fun w hw ↦ by
              cases hw with
              | refl => exact hf0
              | @tail u v _ huv =>
                have hst := huv.2.2
                simp only [intSt, Bool.and_eq_true, Bool.not_eq_true'] at hst
                exact hst.1.2
            exact aux _ hrt
          have hid := (headD_reachClass_idem hintSt_sym h0).2
          have hin : intRep 0 ∈ intReps :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hrn,
              Bool.and_eq_true_iff.mpr ⟨by rw [hrf]; rfl, beq_iff_eq.mpr hid⟩⟩
          have hpos : 0 < intReps.length := List.length_pos_of_mem hin
          omega
      have hred_n : (S.reduceRaw dec raw mb).numVerts = mB + 3 * intReps.length :=
        congrArg FinRelStruct.numVerts
          (ite_eq_right (by change (!allOk) = true → False; rw [hall]; decide))
      let gIdx (k : ℕ) (hk : k < mB + 3 * intReps.length) : Fin H₃.numVerts :=
        g ⟨k, hred_n ▸ hk⟩
      let y0 : Fin H₃.numVerts := gIdx 0 hNpos
      let portVert (r : ℕ) (p : Fin 3) : ℕ :=
        let rep := intReps.getD r 0
        let lv := (S.rawSplitComp raw mb rep).1
        match (List.range lv.length).filter (fun i ↦ leafPort rep i == p) with
        | i :: _ => classIdx (lv.getD i (0, 0)).1
        | [] => mB + 3 * r + p.1
      have hpv_lt : ∀ r : ℕ, r < intReps.length → ∀ p : Fin 3,
          portVert r p < mB + 3 * intReps.length := by
        intro r hr p
        have hrg : intReps.getD r 0 = intReps[r] := by simp [List.getD_eq_getElem?_getD, hr]
        dsimp only [portVert]; rw [hrg]
        cases hh : (List.range (S.rawSplitComp raw mb intReps[r]).1.length).filter
            (fun i ↦ leafPort intReps[r] i == p) with
        | nil =>
          change mB + 3 * r + p.1 < mB + 3 * intReps.length
          have hp2 := p.2; omega
        | cons i is =>
          have him := List.mem_filter.mp (hh ▸ List.mem_cons_self)
          have hi : i < (S.rawSplitComp raw mb intReps[r]).1.length := List.mem_range.mp him.1
          obtain ⟨_, hlv, _, _, _⟩ := hsplit_props hbok intReps[r] (List.getElem_mem hr)
          obtain ⟨hbn, _, hbb, _⟩ := hlv i hi
          exact Nat.lt_of_lt_of_le (hclassIdx_spec _ hbn hbb).1 (Nat.le_add_right _ _)
      have hpv_leaf : ∀ (r : ℕ) (hr : r < intReps.length) (i : ℕ)
          (hi : i < (S.rawSplitComp raw mb intReps[r]).1.length),
          portVert r (leafPort intReps[r] i) =
            classIdx ((S.rawSplitComp raw mb intReps[r]).1.getD i (0, 0)).1 := by
        intro r hr i hi
        have hrg : intReps.getD r 0 = intReps[r] := by simp [List.getD_eq_getElem?_getD, hr]
        have hin : i ∈ (List.range (S.rawSplitComp raw mb intReps[r]).1.length).filter
            (fun i' ↦ leafPort intReps[r] i' == leafPort intReps[r] i) := by simp [hi]
        dsimp [portVert]; rw [hrg]
        cases hh : (List.range (S.rawSplitComp raw mb intReps[r]).1.length).filter
            (fun i' ↦ leafPort intReps[r] i' == leafPort intReps[r] i) with
        | nil => rw [hh] at hin; cases hin
        | cons i₀ is =>
          have hi0m := List.mem_filter.mp (hh ▸ List.mem_cons_self)
          have hi0 : i₀ < (S.rawSplitComp raw mb intReps[r]).1.length := List.mem_range.mp hi0m.1
          have hlp0 : leafPort intReps[r] i₀ = leafPort intReps[r] i := by
            simpa [beq_iff_eq] using hi0m.2
          obtain ⟨_, hlv, _, _, _⟩ := hsplit_props hbok intReps[r] (List.getElem_mem hr)
          obtain ⟨hb0, _, hbb0, _⟩ := hlv i₀ hi0
          obtain ⟨hbi, _, hbbi, _⟩ := hlv i hi
          refine hclassIdx_eq _ _ hb0 hbi ?_
          simp only [mapSt, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
          exact ⟨⟨hbb0, hbbi⟩, intReps[r], List.getElem_mem hr, i₀, hi0, i, hi, ⟨rfl, rfl⟩, hlp0⟩
      -- For each `r < intReps.length`, produce `(t_r, h_r : splitComp → T^{R^{H_3}(t_r)})` matching
      -- `gIdx (classIdx b)` on every split leaf `(b, c)`.
      have hcomp_hom : ∀ (r : ℕ) (hr : r < intReps.length),
          let rep := intReps[r]
          let sc := S.rawSplitComp raw mb rep
          ∃ t : Fin 3 → Fin H₃.numVerts,
            ∃ hr_hom : sc.2.2.struct.Hom (S.gadgetGraph (H₃.struct.interp 0 t)).struct,
              (∀ x : Fin sc.2.2.numVerts, ¬ x.1 < sc.1.length → ¬ (hr_hom x).1 < 3) ∧
              (∀ i : ℕ, (hi : i < sc.1.length) →
                ∃ hp : (hr_hom ⟨i, (S.rawSplitComp_numVerts raw mb rep).symm ▸
                    Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩).1 < 3,
                  t ⟨(hr_hom ⟨i, (S.rawSplitComp_numVerts raw mb rep).symm ▸
                      Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩).1, hp⟩ =
                    gIdx (classIdx (sc.1.getD i (0, 0)).1) (by
                      obtain ⟨_, hlv, _, _, _⟩ := hsplit_props hbok rep (List.getElem_mem hr)
                      obtain ⟨hbn, _, hbb, _⟩ := hlv i hi
                      exact Nat.lt_of_lt_of_le (hclassIdx_spec _ hbn hbb).1
                        (Nat.le_add_right _ _))) := by
        intro r hr
        let rep := intReps[r]
        have hrm : rep ∈ intReps := List.getElem_mem hr
        let sc := S.rawSplitComp raw mb rep
        obtain ⟨_, hlv, _, _, hconn⟩ := hsplit_props hbok rep hrm
        obtain ⟨h₀, hh₀⟩ := hsim_witness hbok rep hrm (hcode_pos rep hrm)
        cases hopt : codeToOptStar (codeOf rep) with
        | some v =>
          let t : Fin 3 → Fin H₃.numVerts := fun p ↦ gIdx (portVert r p) (hpv_lt r hr p)
          -- From `g.map_rel` at `(portVert r 0, portVert r 1, portVert r 2)`, obtain `v ≤
          -- R^{H_3}(t)`.
          have hv_le : v ≤ H₃.struct.interp 0 t := by
            let tup : Fin 3 → Fin (S.reduceRaw dec raw mb).numVerts :=
              fun p ↦ ⟨portVert r p, hred_n ▸ hpv_lt r hr p⟩
            have hle := g.map_rel 0 tup
            change (S.reduceRaw dec raw mb).struct.interp 0 tup ≤
              posetStarEmbedEmpty (H₃.struct.interp 0 t) at hle
            have hred_ok : S.reduceRaw dec raw mb =
                { numVerts := mB + 3 * intReps.length
                  struct := { interp := fun _ u ↦
                    (List.range intReps.length).foldl (fun acc r' ↦
                      match codeToOptStar (codeOf (intReps.getD r' 0)) with
                      | some v' =>
                        if (portVert r' 0 == (u 0).1) && (portVert r' 1 == (u 1).1) &&
                            (portVert r' 2 == (u 2).1) then acc ⊔ posetStarEmbedEmpty v' else acc
                      | none => acc) .empty } } :=
              ite_eq_right (by change (!allOk) = true → False; rw [hall]; decide)
            have hval : (S.reduceRaw dec raw mb).struct.interp 0 tup =
                (List.range intReps.length).foldl (fun acc r' ↦
                  match codeToOptStar (codeOf (intReps.getD r' 0)) with
                  | some v' =>
                    if (portVert r' 0 == portVert r 0) && (portVert r' 1 == portVert r 1) &&
                        (portVert r' 2 == portVert r 2) then
                      acc ⊔ posetStarEmbedEmpty v'
                    else acc
                  | none => acc) .empty := by
              have hcon : ∀ (X Y : FinRelStruct ternarySig PosetEmpty) (h : X = Y)
                  (u : Fin 3 → Fin Y.numVerts),
                  X.struct.interp 0 (fun s ↦ ⟨(u s).1, h ▸ (u s).2⟩) = Y.struct.interp 0 u := by
                rintro X _ rfl _; rfl
              exact hcon _ _ hred_ok fun p ↦ ⟨portVert r p, hpv_lt r hr p⟩
            rw [hval] at hle
            have hall_le := (foldl_sup_posetEmpty_le (List.range intReps.length)
              (fun r' ↦ match codeToOptStar (codeOf (intReps.getD r' 0)) with
                | some v' =>
                  if (portVert r' 0 == portVert r 0) && (portVert r' 1 == portVert r 1) &&
                      (portVert r' 2 == portVert r 2) then posetStarEmbedEmpty v' else .empty
                | none => .empty) .empty _).mp (by
              convert hle using 1
              congr 1; funext acc r'
              cases codeToOptStar (codeOf (intReps.getD r' 0)) with
              | none => exact sup_bot_eq acc
              | some v' => split_ifs <;> [rfl; exact sup_bot_eq acc])
            have hr_le := hall_le.2 r (List.mem_range.mpr hr)
            have hrg : intReps.getD r 0 = rep := by simp [rep, List.getD_eq_getElem?_getD, hr]
            dsimp only at hr_le
            rw [hrg, hopt] at hr_le
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hr_le
            exact posetStarEmbedEmpty.map_rel_iff.mp hr_le
          have htag : codeToTag (codeOf rep) = v := by
            rcases hc : codeOf rep with _ | _ | _ | _ | _ | c
            · rw [hc, codeToOptStar_zero] at hopt; cases hopt
            · rw [hc, codeToOptStar_one] at hopt; cases hopt
            · rw [hc, codeToOptStar_two] at hopt; cases hopt; rfl
            · rw [hc, codeToOptStar_three] at hopt; cases hopt; rfl
            · rw [hc, codeToOptStar_four] at hopt; cases hopt; rfl
            · rw [hc, codeToOptStar_of_ge_five (by omega)] at hopt; cases hopt
          let hr_hom := (S.gadgetMonoHom (htag.symm ▸ hv_le)).comp h₀
          refine ⟨t, hr_hom,
            fun x hx hl ↦ hx (((hconn _ hr_hom).1 x).mp hl), fun i hi ↦ ?_⟩
          let ui : Fin sc.2.2.numVerts :=
            ⟨i, (S.rawSplitComp_numVerts raw mb rep).symm ▸
              Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
          have hpui : (hr_hom ui).1 < 3 := ((hconn _ hr_hom).1 ui).mpr hi
          refine ⟨hpui, ?_⟩
          have hp_eq : (⟨(hr_hom ui).1, hpui⟩ : Fin 3) = leafPort rep i :=
            Fin.ext (by change (h₀ ui).1 = (leafPort rep i).1; rw [hh₀ i hi])
          rw [hp_eq]; dsimp only [t, gIdx]
          congr 1; exact Fin.ext (hpv_leaf r hr i hi)
        | none =>
          -- `∅`-labelled: `codeOf rep = 1`, so BOTH `dec .zero B = true` and `dec .one B = true`!
          have hc1 : codeOf rep = 1 := by
            have hcp := hcode_pos rep hrm
            dsimp only [codeOf] at hopt hcp ⊢
            rw [labelCode_eq] at hopt hcp ⊢
            generalize dec .zero (S.rawSplitComp raw mb rep).2.2 = b0,
              dec .one (S.rawSplitComp raw mb rep).2.2 = b1,
              dec .star (S.rawSplitComp raw mb rep).2.2 = bS at hopt hcp ⊢
            cases b0 <;> cases b1 <;> cases bS <;>
              first | rfl | exact absurd hcp (by decide) | exact absurd hopt (by decide)
          have htag0 : codeToTag (codeOf rep) = .zero := by rw [hc1]; rfl
          have hd1 : dec .one sc.2.2 = true := by
            dsimp only [codeOf, sc] at hc1 ⊢; rw [labelCode_eq] at hc1
            generalize dec .zero (S.rawSplitComp raw mb rep).2.2 = b0,
              dec .one (S.rawSplitComp raw mb rep).2.2 = b1,
              dec .star (S.rawSplitComp raw mb rep).2.2 = bS at hc1 ⊢
            cases b0 <;> cases b1 <;> cases bS <;> first | rfl | exact absurd hc1 (by decide)
          obtain ⟨h₁⟩ := (hdec .one sc.2.2).mp hd1
          rcases S.cond5_port_compat sc.2.2 _ .one h₀ h₁ (hconn _ h₀).2.1 with hcoll | hfix
          · -- All split leaves of `sc` share one port under `h₀` (hence one `classIdx`!).
            let y : Fin H₃.numVerts :=
              if hi0 : 0 < sc.1.length then
                gIdx (classIdx (sc.1.getD 0 (0, 0)).1) (by
                  obtain ⟨hbn, _, hbb, _⟩ := hlv 0 hi0
                  exact Nat.lt_of_lt_of_le (hclassIdx_spec _ hbn hbb).1 (Nat.le_add_right _ _))
              else y0
            let t : Fin 3 → Fin H₃.numVerts := fun _ ↦ y
            have hy_eq : ∀ i : ℕ, (hi : i < sc.1.length) →
                y = gIdx (classIdx (sc.1.getD i (0, 0)).1) (by
                  obtain ⟨hbn, _, hbb, _⟩ := hlv i hi
                  exact Nat.lt_of_lt_of_le (hclassIdx_spec _ hbn hbb).1
                    (Nat.le_add_right _ _)) := by
              intro i hi
              have hi0 : 0 < sc.1.length := by omega
              have hlp_eq : leafPort rep 0 = leafPort rep i := by
                have hc := (hcoll ⟨0, (S.rawSplitComp_numVerts raw mb rep).symm ▸
                    Nat.lt_of_lt_of_le hi0 (Nat.le_add_right _ _)⟩
                  ⟨i, (S.rawSplitComp_numVerts raw mb rep).symm ▸
                    Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
                  (((hconn _ h₀).1 _).mpr hi0) (((hconn _ h₀).1 _).mpr hi)).1
                have hcv := congrArg Fin.val hc
                rw [hh₀ 0 hi0, hh₀ i hi] at hcv
                exact Fin.ext hcv
              have hc_eq : classIdx (sc.1.getD 0 (0, 0)).1 = classIdx (sc.1.getD i (0, 0)).1 := by
                have p1 := hpv_leaf r hr 0 hi0
                have p2 := hpv_leaf r hr i hi
                rw [hlp_eq] at p1; exact p1.symm.trans p2
              dsimp [y, gIdx]; simp only [hi0, ↓reduceDIte]; congr 1; ext; exact hc_eq
            by_cases h0w : (.zero : PosetStar) ≤ H₃.struct.interp 0 t
            · let hr_hom := (S.gadgetMonoHom (htag0.symm ▸ h0w)).comp h₀
              exact ⟨t, hr_hom, fun x hx hl ↦ hx (((hconn _ hr_hom).1 x).mp hl),
                fun i hi ↦ ⟨((hconn _ hr_hom).1 _).mpr hi, hy_eq i hi⟩⟩
            · have hw1 : H₃.struct.interp 0 t = .one := by
                cases hw : H₃.struct.interp 0 t <;> simp [hw] at h0w; rfl
              let hr_hom : sc.2.2.struct.Hom (S.gadgetGraph (H₃.struct.interp 0 t)).struct :=
                hw1 ▸ h₁
              exact ⟨t, hr_hom, fun x hx hl ↦ hx (((hconn _ hr_hom).1 x).mp hl),
                fun i hi ↦ ⟨((hconn _ hr_hom).1 _).mpr hi, hy_eq i hi⟩⟩
          · -- `h₁` agrees with `h₀` on EVERY split leaf!
            let t : Fin 3 → Fin H₃.numVerts := fun p ↦ gIdx (portVert r p) (hpv_lt r hr p)
            by_cases h0w : (.zero : PosetStar) ≤ H₃.struct.interp 0 t
            · let hr_hom := (S.gadgetMonoHom (htag0.symm ▸ h0w)).comp h₀
              refine ⟨t, hr_hom, fun x hx hl ↦ hx (((hconn _ hr_hom).1 x).mp hl),
                fun i hi ↦ ⟨((hconn _ hr_hom).1 _).mpr hi, ?_⟩⟩
              let ui : Fin sc.2.2.numVerts := ⟨i, (S.rawSplitComp_numVerts raw mb rep).symm ▸
                Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
              have hh0i : (hr_hom ui).1 = (leafPort rep i).1 := congrArg Fin.val (hh₀ i hi)
              have hp_eq : (⟨(hr_hom ui).1, ((hconn _ hr_hom).1 ui).mpr hi⟩ : Fin 3) =
                  leafPort rep i := Fin.ext hh0i
              dsimp only [t, gIdx]; rw [hp_eq]
              exact congrArg g (Fin.ext (hpv_leaf r hr i hi))
            · have hw1 : H₃.struct.interp 0 t = .one := by
                cases hw : H₃.struct.interp 0 t <;> simp [hw] at h0w; rfl
              let hr_hom : sc.2.2.struct.Hom (S.gadgetGraph (H₃.struct.interp 0 t)).struct :=
                (S.gadgetMonoHom hw1.symm.le).comp h₁
              refine ⟨t, hr_hom, fun x hx hl ↦ hx (((hconn _ hr_hom).1 x).mp hl),
                fun i hi ↦ ⟨((hconn _ hr_hom).1 _).mpr hi, ?_⟩⟩
              let ui : Fin sc.2.2.numVerts := ⟨i, (S.rawSplitComp_numVerts raw mb rep).symm ▸
                Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
              have hh1_val : (hr_hom ui).1 = (leafPort rep i).1 := by
                change (h₁ ui).1 = (leafPort rep i).1
                rw [← hfix ui (((hconn _ h₀).1 ui).mpr hi)]
                exact congrArg Fin.val (hh₀ i hi)
              have hp_eq : (⟨(hr_hom ui).1, ((hconn _ hr_hom).1 ui).mpr hi⟩ : Fin 3) =
                  leafPort rep i := Fin.ext hh1_val
              dsimp only [t, gIdx]; rw [hp_eq]
              exact congrArg g (Fin.ext (hpv_leaf r hr i hi))
      -- Map every `a : Fin n` to `S.toGraph H₃` and check edge monotonicity!
      have hint_idx : ∀ a : Fin n, isB a.1 = false →
          ∃ (r : ℕ) (hr : r < intReps.length) (k : ℕ)
            (hk : k < (S.rawSplitComp raw mb intReps[r]).2.1.length),
            intReps[r] = intRep a.1 ∧
            (S.rawSplitComp raw mb intReps[r]).2.1.getD k 0 = a.1 := by
        intro a haf
        have hm := headD_reachClass_mem (step := intSt) a.2
        obtain ⟨_, hrn, hrt⟩ := mem_reachClass_iff.mp hm
        have hrf : isB (intRep a.1) = false := by
          have aux : ∀ w, Relation.ReflTransGen
              (fun u v ↦ u < n ∧ v < n ∧ intSt u v = true) a.1 w → isB w = false := fun w hw ↦ by
            cases hw with
            | refl => exact haf
            | @tail u v _ huv =>
              have hst := huv.2.2
              simp only [intSt, Bool.and_eq_true, Bool.not_eq_true'] at hst
              exact hst.1.2
          exact aux _ hrt
        have hid := (headD_reachClass_idem hintSt_sym a.2).2
        have hrin : intRep a.1 ∈ intReps :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hrn,
            Bool.and_eq_true_iff.mpr ⟨by rw [hrf]; rfl, beq_iff_eq.mpr hid⟩⟩
        obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hrin
        have hacl : a.1 ∈ (S.rawSplitComp raw mb intReps[r]).2.1 := by
          change a.1 ∈ reachClass n intSt intReps[r]
          rw [hr_eq, ← reachClass_eq_of_symm hintSt_sym hm]
          exact mem_reachClass_iff.mpr ⟨a.2, a.2, .refl⟩
        obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hacl
        exact ⟨r, hr, k, hk, hr_eq, by simp [List.getD_eq_getElem?_getD, hk, hk_eq]⟩
      let mkInt (r' : ℕ) (hr' : r' < intReps.length) (k' : ℕ)
          (hk' : k' < (S.rawSplitComp raw mb intReps[r']).2.1.length) :
          Fin (S.toGraph H₃).numVerts :=
        let sc' := S.rawSplitComp raw mb intReps[r']
        let t' := (hcomp_hom r' hr').choose
        let hh' := (hcomp_hom r' hr').choose_spec.choose
        let hn3' := (hcomp_hom r' hr').choose_spec.choose_spec.1
        let ua' : Fin sc'.2.2.numVerts :=
          ⟨sc'.1.length + k',
            (S.rawSplitComp_numVerts raw mb intReps[r']).symm ▸ Nat.add_lt_add_left hk' _⟩
        have hge' : ¬ ua'.1 < sc'.1.length := by dsimp [ua']; omega
        S.intVert H₃ t' ⟨(hh' ua').1 - 3,
          Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp (hn3' ua' hge'))
            (S.gadgetGraph_numVerts _ ▸ (hh' ua').2)⟩
      let hFun (a : Fin n) : Fin (S.toGraph H₃).numVerts :=
        if hab : isB a.1 = true then
          S.baseVert H₃ (gIdx (classIdx a.1)
            (Nat.lt_of_lt_of_le (hclassIdx_spec a.1 a.2 hab).1 (Nat.le_add_right _ _)))
        else
          have haf : isB a.1 = false := Bool.eq_false_iff.mpr hab
          mkInt (hint_idx a haf).choose (hint_idx a haf).choose_spec.choose
            (hint_idx a haf).choose_spec.choose_spec.choose
            (hint_idx a haf).choose_spec.choose_spec.choose_spec.1
      refine ⟨⟨hFun, fun r_rel u ↦ ?_⟩⟩
      obtain rfl : r_rel = 0 := Fin.eq_zero r_rel
      have hu_eq : u = ![u 0, u 1] := by ext s; fin_cases s <;> rfl
      rw [hu_eq]
      let a := u 0; let b := u 1
      have hgIdx_eq {k₁ k₂ : ℕ} (h₁ : k₁ < mB + 3 * intReps.length)
          (h₂ : k₂ < mB + 3 * intReps.length) (heq : k₁ = k₂) :
          gIdx k₁ h₁ = gIdx k₂ h₂ := by
        subst heq; rfl
      have h0_ite {c : Prop} [Decidable c] {x : PosetStar} (hx : .zero ≤ x) :
          .zero ≤ (if c then x else .zero) := by
        split_ifs <;> [exact hx; exact le_rfl]
      change A.struct.interp 0 ![a, b] ≤ (S.toGraph H₃).struct.interp 0 ![hFun a, hFun b]
      rw [← hev a b]
      by_cases hab_a : isB a.1 = true
      · have hfa : hFun a = S.baseVert H₃ (gIdx (classIdx a.1)
            (Nat.lt_of_lt_of_le (hclassIdx_spec a.1 a.2 hab_a).1 (Nat.le_add_right _ _))) :=
          dite_eq_left hab_a
        by_cases hab_b : isB b.1 = true
        · have hfb : hFun b = S.baseVert H₃ (gIdx (classIdx b.1)
              (Nat.lt_of_lt_of_le (hclassIdx_spec b.1 b.2 hab_b).1 (Nat.le_add_right _ _))) :=
            dite_eq_left hab_b
          have hbo1 := (List.all_eq_true.mp hbok) a.1 (List.mem_range.mpr a.2)
          simp only [hab_a, ↓reduceIte, List.all_eq_true] at hbo1
          have hbo2 := hbo1 b.1 (List.mem_range.mpr b.2)
          simp only [hab_b, ↓reduceIte, decide_eq_true_eq] at hbo2
          rw [hfa, hfb, S.toGraph_interp]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, BulinData.baseVert_val,
            (gIdx (classIdx a.1) _).2, (gIdx (classIdx b.1) _).2, ↓reduceDIte]
          exact hbo2
        · have hbf : isB b.1 = false := Bool.eq_false_iff.mpr hab_b
          have hfb_int : ∃ t jb, hFun b = S.intVert H₃ t jb :=
            ⟨_, _, dite_eq_right hab_b⟩
          by_cases hzero : ev a.1 b.1 = .zero
          · obtain ⟨tb, jbb, hfb⟩ := hfb_int
            have hnt := S.not_isBase_intVert H₃ tb jbb; rw [S.isBase_iff] at hnt
            rw [hzero, hfa, hfb, S.toGraph_interp]
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            simp only [BulinData.baseVert_val, (gIdx (classIdx a.1) _).2, hnt, ↓reduceDIte]
            cases S.portOf _ with
            | none => exact le_rfl
            | some p => exact h0_ite (S.zero_le_portToInt _ _)
          · let r := (hint_idx b hbf).choose
            let hr := (hint_idx b hbf).choose_spec.choose
            let k := (hint_idx b hbf).choose_spec.choose_spec.choose
            obtain ⟨hk, _, hkb⟩ := (hint_idx b hbf).choose_spec.choose_spec.choose_spec
            let sc := S.rawSplitComp raw mb intReps[r]
            let t := (hcomp_hom r hr).choose
            let hh := (hcomp_hom r hr).choose_spec.choose
            obtain ⟨hn3, hlfp⟩ := (hcomp_hom r hr).choose_spec.choose_spec
            have hbm : b.1 ∈ sc.2.1 := by
              rw [← hkb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
              exact List.getElem_mem hk
            have hlmem : (a.1, b.1) ∈ sc.1 := by
              change (a.1, b.1) ∈ sc.2.1.flatMap _
              simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
              exact ⟨b.1, hbm, a.1, ⟨a.2, hab_a, Or.inl hzero⟩, rfl⟩
            obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hlmem
            have higd : sc.1.getD i (0, 0) = (a.1, b.1) := by
              simp [List.getD_eq_getElem?_getD, hi, hi_eq]
            let ui : Fin sc.2.2.numVerts :=
              ⟨i, (S.rawSplitComp_numVerts raw mb intReps[r]).symm ▸
                Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
            let ub : Fin sc.2.2.numVerts :=
              ⟨sc.1.length + k,
                (S.rawSplitComp_numVerts raw mb intReps[r]).symm ▸ Nat.add_lt_add_left hk _⟩
            have hge : ¬ ub.1 < sc.1.length := by dsimp [ub]; omega
            have hle := hh.map_rel 0 ![ui, ub]
            have hco : hh ∘ ![ui, ub] = ![hh ui, hh ub] := by ext s; fin_cases s <;> rfl
            have hlhs : sc.2.2.struct.interp 0 ![ui, ub] = ev a.1 b.1 := by
              have hsub : ub.1 - sc.1.length = k := by dsimp [ub]; omega
              change (S.rawSplitComp raw mb intReps[r]).2.2.struct.interp 0 ![ui, ub] = _
              rw [S.rawSplitComp_interp]
              have hi' : ui.1 < (S.rawSplitComp raw mb intReps[r]).1.length := hi
              have hge' : ¬ ub.1 < (S.rawSplitComp raw mb intReps[r]).1.length := hge
              have hsub' : ub.1 - (S.rawSplitComp raw mb intReps[r]).1.length = k := hsub
              have higd' : (S.rawSplitComp raw mb intReps[r]).1.getD ui.1 (0, 0) = (a.1, b.1) :=
                higd
              have hkb0 : (S.rawSplitComp raw mb intReps[r]).2.1.getD k 0 = b.1 := hkb
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hi', hge', ↓reduceIte, hsub',
                higd', hkb0, beq_self_eq_true]; rfl
            obtain ⟨hpi, htpi⟩ := hlfp i hi
            have hnb3 : ¬ (hh ub).1 < 3 := hn3 ub hge
            rw [hco, hlhs, S.gadgetGraph_interp_port_int _ 0 hpi hnb3] at hle
            let jb : Fin S.numInt := ⟨(hh ub).1 - 3,
              Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hnb3)
                (S.gadgetGraph_numVerts _ ▸ (hh ub).2)⟩
            split_ifs at hle with hpjb
            · have hfb : hFun b = S.intVert H₃ t jb := dite_eq_right hab_b
              rw [hfa, hfb, S.toGraph_interp]
              have hnt := S.not_isBase_intVert H₃ t jb; rw [S.isBase_iff] at hnt
              have htr := S.intTriple_intVert H₃ t jb; rw [S.intTriple_eq] at htr
              have hof : ⟨((S.intVert H₃ t jb).1 - H₃.numVerts) % S.numInt,
                  Nat.mod_lt _ S.numInt_pos⟩ = jb :=
                Fin.ext ((S.intOffset_val H₃ _).symm.trans
                  (congrArg Fin.val (S.intOffset_intVert H₃ t jb)))
              have hca_lt : classIdx a.1 < mB + 3 * intReps.length :=
                Nat.lt_of_lt_of_le (hclassIdx_spec a.1 a.2 hab_a).1 (Nat.le_add_right _ _)
              have hk_eq : classIdx ((S.rawSplitComp raw mb intReps[r]).1.getD i (0, 0)).1 =
                  classIdx a.1 := congrArg classIdx (congrArg Prod.fst higd)
              have htpi' : t ⟨(hh ui).1, hpi⟩ = gIdx (classIdx a.1) hca_lt :=
                htpi.trans (hgIdx_eq (hk_eq.symm ▸ hca_lt) hca_lt hk_eq)
              have hba : (S.baseVert H₃ (gIdx (classIdx a.1) hca_lt)).1 < H₃.numVerts :=
                (S.isBase_iff H₃ _).mp (S.isBase_baseVert H₃ _)
              have hbv : (⟨(S.baseVert H₃ (gIdx (classIdx a.1) hca_lt)).1, hba⟩ :
                  Fin H₃.numVerts) = gIdx (classIdx a.1) hca_lt := Fin.ext rfl
              have hpjb' : S.portOf jb = some ⟨(hh ui).1, hpi⟩ := hpjb
              dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
              simp only [hba, hnt, ↓reduceDIte, htr, hof, hbv]
              simp only [hpjb', htpi', ↓reduceIte]; exact hle
            · exact absurd (posetStar_eq_zero_of_le_zero hle) hzero
      · have haf : isB a.1 = false := Bool.eq_false_iff.mpr hab_a
        by_cases hab_b : isB b.1 = true
        · have hfb : hFun b = S.baseVert H₃ (gIdx (classIdx b.1)
              (Nat.lt_of_lt_of_le (hclassIdx_spec b.1 b.2 hab_b).1 (Nat.le_add_right _ _))) :=
            dite_eq_left hab_b
          by_cases hzero : ev a.1 b.1 = .zero
          · obtain ⟨ta, jaa, hfa⟩ : ∃ t ja, hFun a = S.intVert H₃ t ja :=
              ⟨_, _, dite_eq_right hab_a⟩
            have hnt := S.not_isBase_intVert H₃ ta jaa; rw [S.isBase_iff] at hnt
            rw [hzero, hfa, hfb, S.toGraph_interp]
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            simp only [hnt, BulinData.baseVert_val, (gIdx (classIdx b.1) _).2, ↓reduceDIte]
            cases S.portOf _ with
            | none => exact le_rfl
            | some p => exact h0_ite (S.zero_le_intToPort _ _)
          · let r := (hint_idx a haf).choose
            let hr := (hint_idx a haf).choose_spec.choose
            let k := (hint_idx a haf).choose_spec.choose_spec.choose
            obtain ⟨hk, _, hka⟩ := (hint_idx a haf).choose_spec.choose_spec.choose_spec
            let sc := S.rawSplitComp raw mb intReps[r]
            let t := (hcomp_hom r hr).choose
            let hh := (hcomp_hom r hr).choose_spec.choose
            obtain ⟨hn3, hlfp⟩ := (hcomp_hom r hr).choose_spec.choose_spec
            have ham : a.1 ∈ sc.2.1 := by
              rw [← hka, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
              exact List.getElem_mem hk
            have hlmem : (b.1, a.1) ∈ sc.1 := by
              change (b.1, a.1) ∈ sc.2.1.flatMap _
              simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
              exact ⟨a.1, ham, b.1, ⟨b.2, hab_b, Or.inr hzero⟩, rfl⟩
            obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hlmem
            have higd : sc.1.getD i (0, 0) = (b.1, a.1) := by
              simp [List.getD_eq_getElem?_getD, hi, hi_eq]
            let ua : Fin sc.2.2.numVerts :=
              ⟨sc.1.length + k,
                (S.rawSplitComp_numVerts raw mb intReps[r]).symm ▸ Nat.add_lt_add_left hk _⟩
            let ui : Fin sc.2.2.numVerts :=
              ⟨i, (S.rawSplitComp_numVerts raw mb intReps[r]).symm ▸
                Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
            have hge : ¬ ua.1 < sc.1.length := by dsimp [ua]; omega
            have hle := hh.map_rel 0 ![ua, ui]
            have hco : hh ∘ ![ua, ui] = ![hh ua, hh ui] := by ext s; fin_cases s <;> rfl
            have hlhs : sc.2.2.struct.interp 0 ![ua, ui] = ev a.1 b.1 := by
              have hsub : ua.1 - sc.1.length = k := by dsimp [ua]; omega
              change (S.rawSplitComp raw mb intReps[r]).2.2.struct.interp 0 ![ua, ui] = _
              rw [S.rawSplitComp_interp]
              have hge' : ¬ ua.1 < (S.rawSplitComp raw mb intReps[r]).1.length := hge
              have hi' : ui.1 < (S.rawSplitComp raw mb intReps[r]).1.length := hi
              have hsub' : ua.1 - (S.rawSplitComp raw mb intReps[r]).1.length = k := hsub
              have higd' : (S.rawSplitComp raw mb intReps[r]).1.getD ui.1 (0, 0) = (b.1, a.1) :=
                higd
              have hka0 : (S.rawSplitComp raw mb intReps[r]).2.1.getD k 0 = a.1 := hka
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hge', hi', ↓reduceIte, hsub',
                higd', hka0, beq_self_eq_true]; rfl
            obtain ⟨hpi, htpi⟩ := hlfp i hi
            have hna3 : ¬ (hh ua).1 < 3 := hn3 ua hge
            rw [hco, hlhs, S.gadgetGraph_interp_int_port _ 0 hna3 hpi] at hle
            let ja : Fin S.numInt := ⟨(hh ua).1 - 3,
              Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hna3)
                (S.gadgetGraph_numVerts _ ▸ (hh ua).2)⟩
            split_ifs at hle with hpja
            · have hfa : hFun a = S.intVert H₃ t ja := dite_eq_right hab_a
              rw [hfa, hfb, S.toGraph_interp]
              have hnt := S.not_isBase_intVert H₃ t ja; rw [S.isBase_iff] at hnt
              have htr := S.intTriple_intVert H₃ t ja; rw [S.intTriple_eq] at htr
              have hof : ⟨((S.intVert H₃ t ja).1 - H₃.numVerts) % S.numInt,
                  Nat.mod_lt _ S.numInt_pos⟩ = ja :=
                Fin.ext ((S.intOffset_val H₃ _).symm.trans
                  (congrArg Fin.val (S.intOffset_intVert H₃ t ja)))
              have hcb_lt : classIdx b.1 < mB + 3 * intReps.length :=
                Nat.lt_of_lt_of_le (hclassIdx_spec b.1 b.2 hab_b).1 (Nat.le_add_right _ _)
              have hk_eq : classIdx ((S.rawSplitComp raw mb intReps[r]).1.getD i (0, 0)).1 =
                  classIdx b.1 := congrArg classIdx (congrArg Prod.fst higd)
              have htpi' : t ⟨(hh ui).1, hpi⟩ = gIdx (classIdx b.1) hcb_lt :=
                htpi.trans (hgIdx_eq (hk_eq.symm ▸ hcb_lt) hcb_lt hk_eq)
              have hbb : (S.baseVert H₃ (gIdx (classIdx b.1) hcb_lt)).1 < H₃.numVerts :=
                (S.isBase_iff H₃ _).mp (S.isBase_baseVert H₃ _)
              have hbv : (⟨(S.baseVert H₃ (gIdx (classIdx b.1) hcb_lt)).1, hbb⟩ :
                  Fin H₃.numVerts) = gIdx (classIdx b.1) hcb_lt := Fin.ext rfl
              have hpja' : S.portOf ja = some ⟨(hh ui).1, hpi⟩ := hpja
              dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
              simp only [hnt, hbb, ↓reduceDIte, htr, hof, hbv]
              simp only [hpja', htpi', ↓reduceIte]; exact hle
            · exact absurd (posetStar_eq_zero_of_le_zero hle) hzero
        · have hbf : isB b.1 = false := Bool.eq_false_iff.mpr hab_b
          by_cases hzero : ev a.1 b.1 = .zero
          · obtain ⟨ta, jaa, hfa⟩ : ∃ t ja, hFun a = S.intVert H₃ t ja :=
              ⟨_, _, dite_eq_right hab_a⟩
            obtain ⟨tb, jbb, hfb⟩ : ∃ t jb, hFun b = S.intVert H₃ t jb :=
              ⟨_, _, dite_eq_right hab_b⟩
            have hnta := S.not_isBase_intVert H₃ ta jaa; rw [S.isBase_iff] at hnta
            have hntb := S.not_isBase_intVert H₃ tb jbb; rw [S.isBase_iff] at hntb
            rw [hzero, hfa, hfb, S.toGraph_interp]
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            simp only [hnta, hntb, ↓reduceDIte]
            exact h0_ite (S.zero_le_intEdge _ _ _)
          · -- `intSt a b = true`, so `intRep a = intRep b`, hence `ra = rb`!
            let ra := (hint_idx a haf).choose
            let hra := (hint_idx a haf).choose_spec.choose
            let ka := (hint_idx a haf).choose_spec.choose_spec.choose
            obtain ⟨hka, hira, hga⟩ := (hint_idx a haf).choose_spec.choose_spec.choose_spec
            let rb := (hint_idx b hbf).choose
            let hrb := (hint_idx b hbf).choose_spec.choose
            let kb := (hint_idx b hbf).choose_spec.choose_spec.choose
            obtain ⟨hkb, hirb, hgb⟩ := (hint_idx b hbf).choose_spec.choose_spec.choose_spec
            have hst_ab : intSt a.1 b.1 = true := by
              simp [intSt, haf, hbf, hzero]
            have hrep_ab : intRep a.1 = intRep b.1 :=
              (headD_reachClass_eq_iff hintSt_sym a.2 b.2).mpr
                (mem_reachClass_iff.mpr ⟨a.2, b.2, .single ⟨a.2, b.2, hst_ab⟩⟩)
            have hr_eq : ra = rb := by
              have hnd : intReps.Nodup := List.nodup_range.sublist List.filter_sublist
              exact (List.Nodup.getElem_inj_iff hnd).mp (hira.trans (hrep_ab.trans hirb.symm))
            have hkb' : kb < (S.rawSplitComp raw mb intReps[ra]).2.1.length := by
              simpa only [hr_eq] using hkb
            have hgb' : (S.rawSplitComp raw mb intReps[ra]).2.1.getD kb 0 = b.1 := by
              simpa only [hr_eq] using hgb
            let sc := S.rawSplitComp raw mb intReps[ra]
            let t := (hcomp_hom ra hra).choose
            let hh := (hcomp_hom ra hra).choose_spec.choose
            let hn3 := (hcomp_hom ra hra).choose_spec.choose_spec.1
            let ua : Fin sc.2.2.numVerts :=
              ⟨sc.1.length + ka,
                (S.rawSplitComp_numVerts raw mb intReps[ra]).symm ▸ Nat.add_lt_add_left hka _⟩
            let ub : Fin sc.2.2.numVerts :=
              ⟨sc.1.length + kb,
                (S.rawSplitComp_numVerts raw mb intReps[ra]).symm ▸ Nat.add_lt_add_left hkb' _⟩
            have hgea : ¬ ua.1 < sc.1.length := by dsimp [ua]; omega
            have hgeb : ¬ ub.1 < sc.1.length := by dsimp [ub]; omega
            have hle := hh.map_rel 0 ![ua, ub]
            have hco : hh ∘ ![ua, ub] = ![hh ua, hh ub] := by ext s; fin_cases s <;> rfl
            have hlhs : sc.2.2.struct.interp 0 ![ua, ub] = ev a.1 b.1 := by
              have hsuba : ua.1 - sc.1.length = ka := by dsimp [ua]; omega
              have hsubb : ub.1 - sc.1.length = kb := by dsimp [ub]; omega
              change (S.rawSplitComp raw mb intReps[ra]).2.2.struct.interp 0 ![ua, ub] = _
              rw [S.rawSplitComp_interp]
              have hgea' : ¬ ua.1 < (S.rawSplitComp raw mb intReps[ra]).1.length := hgea
              have hgeb' : ¬ ub.1 < (S.rawSplitComp raw mb intReps[ra]).1.length := hgeb
              have hsuba' : ua.1 - (S.rawSplitComp raw mb intReps[ra]).1.length = ka := hsuba
              have hsubb' : ub.1 - (S.rawSplitComp raw mb intReps[ra]).1.length = kb := hsubb
              have hga0 : (S.rawSplitComp raw mb intReps[ra]).2.1.getD ka 0 = a.1 := hga
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hgea', hgeb', ↓reduceIte,
                hsuba', hsubb', hga0, hgb']; rfl
            have hna3 : ¬ (hh ua).1 < 3 := hn3 ua hgea
            have hnb3 : ¬ (hh ub).1 < 3 := hn3 ub hgeb
            rw [hco, hlhs, S.gadgetGraph_interp_int_int _ 0 hna3 hnb3] at hle
            let ja : Fin S.numInt := ⟨(hh ua).1 - 3,
              Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hna3)
                (S.gadgetGraph_numVerts _ ▸ (hh ua).2)⟩
            let jb : Fin S.numInt := ⟨(hh ub).1 - 3,
              Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hnb3)
                (S.gadgetGraph_numVerts _ ▸ (hh ub).2)⟩
            have hfb : hFun b = S.intVert H₃ t jb := by
              have hmk : ∀ (r' : ℕ) (hr' : r' < intReps.length)
                  (hk' : kb < (S.rawSplitComp raw mb intReps[r']).2.1.length), r' = ra →
                  mkInt r' hr' kb hk' = mkInt ra hra kb hkb' := by rintro _ _ _ rfl; rfl
              exact (dite_eq_right hab_b).trans (hmk rb hrb hkb hr_eq.symm)
            have hfa : hFun a = S.intVert H₃ t ja := dite_eq_right hab_a
            rw [hfa, hfb, S.toGraph_interp]
            have hnta := S.not_isBase_intVert H₃ t ja; rw [S.isBase_iff] at hnta
            have hntb := S.not_isBase_intVert H₃ t jb; rw [S.isBase_iff] at hntb
            have hda : ((S.intVert H₃ t ja).1 - H₃.numVerts) / S.numInt =
                (encodeTriple3 t).1 := by
              have hs : (S.intVert H₃ t ja).1 - H₃.numVerts =
                  S.numInt * (encodeTriple3 t).1 + ja.1 := by
                rw [S.intVert_val, mul_comm S.numInt]; omega
              rw [hs, Nat.mul_add_div S.numInt_pos, Nat.div_eq_of_lt ja.2, add_zero]
            have hdb : ((S.intVert H₃ t jb).1 - H₃.numVerts) / S.numInt =
                (encodeTriple3 t).1 := by
              have hs : (S.intVert H₃ t jb).1 - H₃.numVerts =
                  S.numInt * (encodeTriple3 t).1 + jb.1 := by
                rw [S.intVert_val, mul_comm S.numInt]; omega
              rw [hs, Nat.mul_add_div S.numInt_pos, Nat.div_eq_of_lt jb.2, add_zero]
            have hofa : ⟨((S.intVert H₃ t ja).1 - H₃.numVerts) % S.numInt,
                Nat.mod_lt _ S.numInt_pos⟩ = ja :=
              Fin.ext ((S.intOffset_val H₃ _).symm.trans
                (congrArg Fin.val (S.intOffset_intVert H₃ t ja)))
            have hofb : ⟨((S.intVert H₃ t jb).1 - H₃.numVerts) % S.numInt,
                Nat.mod_lt _ S.numInt_pos⟩ = jb :=
              Fin.ext ((S.intOffset_val H₃ _).symm.trans
                (congrArg Fin.val (S.intOffset_intVert H₃ t jb)))
            have hidx_eq : (⟨((S.intVert H₃ t ja).1 - H₃.numVerts) / S.numInt,
                hda.symm ▸ (encodeTriple3 t).2⟩ :
                Fin (H₃.numVerts ^ 3)) = encodeTriple3 t := Fin.ext hda
            have hidx_b : (⟨((S.intVert H₃ t jb).1 - H₃.numVerts) / S.numInt,
                hdb.symm ▸ (encodeTriple3 t).2⟩ :
                Fin (H₃.numVerts ^ 3)) = encodeTriple3 t := Fin.ext hdb
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            simp only [hnta, hntb, ↓reduceDIte, hidx_eq, hidx_b, ↓reduceIte,
              decodeTriple3_encodeTriple3, hofa, hofb]
            exact hle

/-- Soundness and completeness of `reduceRaw`: for every nontrivial ternary `⋆`-structure `H_3` and
every finite `⋆`-graph `A`, `A ∈ MP_⋆(S.toGraph H_3) ↔ S.reduceRaw dec (toRaw A) (S.markBase A) ∈
MP_∅^{\tilde{σ}}(liftStarToEmpty H_3)` (`mpartition_arxiv.tex:787-825`). -/
private theorem reduce_mem_mpEmpty_iff (S : BulinGadgetScheme)
    (dec : PosetStar → FinRelStruct FinSignature.dirGraphSig PosetStar → Bool)
    (hdec : ∀ v B, dec v B = true ↔ B ∈ MPStarGraph (S.gadgetGraph v))
    {H₃ : FinRelStruct ternarySig PosetStar} (hH₃ : IsNontrivialTarget H₃)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar) :
    A ∈ MPStarGraph (S.toGraph H₃) ↔
      S.reduceRaw dec (toRaw A) (S.markBase A) ∈ MPEmpty ternarySig (liftStarToEmpty H₃) :=
  ⟨S.reduce_mem_mpEmpty_of_mpStar dec hdec H₃ A, S.mpStar_of_reduce_mem_mpEmpty dec hdec hH₃ A⟩

end BulinGadgetScheme

/-- **Proposition 5.9 (`prop:twotoincomplete`, `mpartition_arxiv.tex:779`)**: for every Bulín-style
tuple-substitution gadget scheme `S` satisfying Conditions 1--5 (`mpartition_arxiv.tex:758-773`) and
every nontrivial ternary `⋆`-structure `H_3` (`IsNontrivialTarget H_3`, Observation 2.8), with
`H_2 = S.toGraph H_3`:
1. `MP_⋆^{\tilde{σ}}(H_3)` reduces in polynomial time to `MP_⋆(H_2)`, and
2. `MP_⋆(H_2)` reduces in polynomial time to `MP_∅^{\tilde{σ}}(H_3)`. -/
theorem prop_twotoincomplete (S : BulinGadgetScheme)
    (H₃ : FinRelStruct ternarySig PosetStar) (hH₃ : IsNontrivialTarget H₃) :
    PolyTimeReducible (encStar ternarySig) (encStar FinSignature.dirGraphSig)
      (MPStar ternarySig H₃) (MPStarGraph (S.toGraph H₃)) ∧
    PolyTimeReducible (encStar FinSignature.dirGraphSig) (encEmpty ternarySig)
      (MPStarGraph (S.toGraph H₃)) (MPEmpty ternarySig (liftStarToEmpty H₃)) := by
  refine ⟨⟨S.toGraph, S.computableInPolyTime_toGraph, fun G₃ ↦ S.hom_toGraph_iff G₃ H₃⟩, ?_⟩
  obtain ⟨d0, hd0_pt, hd0_sp⟩ := S.cond1_ptime .zero
  obtain ⟨d1, hd1_pt, hd1_sp⟩ := S.cond1_ptime .one
  obtain ⟨dS, hdS_pt, hdS_sp⟩ := S.cond1_ptime .star
  let dec : PosetStar → FinRelStruct FinSignature.dirGraphSig PosetStar → Bool
    | .zero => d0
    | .one => d1
    | .star => dS
  have hdec_pt : ∀ v, ComputableInPolyTime (dec v) (encStar FinSignature.dirGraphSig) encBool := by
    rintro (_ | _ | _) <;> assumption
  have hdec_sp : ∀ v B, dec v B = true ↔ B ∈ MPStarGraph (S.gadgetGraph v) := by
    rintro (_ | _ | _) B
    · exact (hd0_sp B).symm
    · exact (hd1_sp B).symm
    · exact (hdS_sp B).symm
  exact ⟨fun A ↦ S.reduceRaw dec (toRaw A) (S.markBase A),
    S.computableInPolyTime_reduce dec hdec_pt,
    S.reduce_mem_mpEmpty_iff dec hdec_sp hH₃⟩

end Papers.arxiv_2107_13809
