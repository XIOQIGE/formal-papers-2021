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

public import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
public import PaperLib.Combinatorics.Digraph.SingleReversedPath
public import Papers.arxiv_2107_13809.ArityReduction

import Mathlib.Tactic.FinCases

/-!
# Remarks on Tractability: `NP`-Completeness of Matrix Partition on `01`-Trees

This module formalizes Section 7 of Barsukov and Kanté (`arXiv:2107.13809`,
`mpartition_arxiv.tex:1116-1258`):

* Definitions (`mpartition_arxiv.tex:1129-1135`): the problem `MPStarFamily` (`MP_⋆(𝒢, -)`), the
  class `Is01Tree` (`𝒯`) of finite `01`-trees (oriented trees viewed as `01`-graphs), and the
  uniform decision problem `MPTree` (`MP(𝒯, -)`);
* Variable paths `varPath n i` (`P_i`, length `n + 4`, single reversed arc at `i + 2`) and
  clause-negation paths `negPath d` (`N_{ijk}`, length `12`, single reversed arc at `d + 2`), and
  Lemma 7.2 (`lem:pathsincomp`, `mpartition_arxiv.tex:1178`, Bulín et al. 2015);
* The `3`-SAT gadget pair `(threeSATTree, threeSATTarget)` (`mpartition_arxiv.tex:1186-1225`),
  Lemma 7.3 (`lem:psize`, `mpartition_arxiv.tex:1227`: sizes `1 + m(3n + 25)` and
  `1 + m(21n + 103)`, hence `O(mn)`), Lemma 7.4 (`lem:root2root`, `mpartition_arxiv.tex:1235`:
  every homomorphism `T → H` maps `r_T` to `r_H`), and exact satisfiability equivalence;
* Theorem 7.1 (`thm:3sat`, `mpartition_arxiv.tex:1140`): `MPTree` is `NP`-complete under
  deterministic multi-tape polynomial-time many-one reductions (`Cslib.Complexity.NPComplete`),
  reducing from `Cslib.Complexity.EUThreeSAT`;
* Remark 7.5 (`mpartition_arxiv.tex:1255`): every gadget tree `threeSATTree n cls` has pathwidth at
  most `3` (`HasPathwidthAtMost 3`), so `MP(𝒯_k, -)` restricted to `01`-trees of pathwidth at most
  `k` remains `NP`-complete for every `k ≥ 3`.
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib PaperLib.Digraph Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### 1. `01`-Trees and the Decision Problems `MP_⋆(𝒢, -)` and `MP(𝒯, -)` -/

/-- **Definition (`mpartition_arxiv.tex:1129`)**: for a family `𝒢` of finite `⋆`-graphs,
`MP_⋆(𝒢, -)` is the set of pairs `(G, H)` with `G ∈ 𝒢` and `G ∈ MP_⋆(H)`. -/
@[expose] def MPStarFamily
    (𝒢 : Set (FinRelStruct FinSignature.dirGraphSig PosetStar)) :
    Set (FinRelStruct FinSignature.dirGraphSig PosetStar ×
      FinRelStruct FinSignature.dirGraphSig PosetStar) :=
  { p | p.1 ∈ 𝒢 ∧ p.1 ∈ MPStarGraph p.2 }

/-- A finite `01`-graph `G` is a **`01`-tree** (`G ∈ 𝒯`, `mpartition_arxiv.tex:1134`) if its
underlying `1`-arc digraph is an oriented forest (loopless, asymmetric, and admitting no
undirected simple cycle of length `≥ 3`) that is nonempty and connected (equivalently, an oriented
tree: loopless, asymmetric, connected, on `n ≥ 1` vertices with `n - 1` directed `1`-arcs). -/
@[expose] def Is01Tree (G : FinRelStruct FinSignature.dirGraphSig Poset01) : Prop :=
  1 ≤ G.numVerts ∧
  (∀ u : Fin G.numVerts, G.struct.interp 0 ![u, u] = .zero) ∧
  (∀ u v : Fin G.numVerts, G.struct.interp 0 ![u, v] = .one → G.struct.interp 0 ![v, u] = .zero) ∧
  ((allTuples 2 G.numVerts).filter fun t ↦ decide (G.struct.interp 0 t = .one)).length + 1 =
    G.numVerts ∧
  (compRoots (((allTuples 2 G.numVerts).filter fun t ↦ decide (G.struct.interp 0 t = .one)).map
    fun t ↦ (t 0, t 1))).length = 1

/-- Constructive decidability of `Is01Tree` on finite `01`-graphs. -/
instance instDecidablePredIs01Tree : DecidablePred Is01Tree :=
  fun G ↦ by unfold Is01Tree; infer_instance

/-- **Definition (`mpartition_arxiv.tex:1134,1140`)**: the uniform `01`-tree matrix partition
problem `MP(𝒯, -)`. -/
@[expose] def MPTree :
    Set (FinRelStruct FinSignature.dirGraphSig Poset01 ×
      FinRelStruct FinSignature.dirGraphSig PosetStar) :=
  { p | Is01Tree p.1 ∧ p.1 ∈ MPGraph p.2 }

/-- Canonical multi-tape binary word encoding of `(T, H)` pairs for `MPTree`. -/
abbrev encMPTree :
    (FinRelStruct FinSignature.dirGraphSig Poset01 ×
      FinRelStruct FinSignature.dirGraphSig PosetStar) ↪ List Bool :=
  encPair (enc01 FinSignature.dirGraphSig) (encStar FinSignature.dirGraphSig)

theorem mem_mpTree_iff {p : FinRelStruct FinSignature.dirGraphSig Poset01 ×
    FinRelStruct FinSignature.dirGraphSig PosetStar} :
    p ∈ MPTree ↔ Is01Tree p.1 ∧ p.1 ∈ MPGraph p.2 := Iff.rfl

theorem encMPTree_eq : encMPTree =
    encPair (enc01 FinSignature.dirGraphSig) (encStar FinSignature.dirGraphSig) := rfl

/-- Every rooted oriented tree — a `01`-graph on `Fin (M + 1)` where each nonzero vertex `u` has a
strictly smaller parent `par u < u` and `E(x, y) = 1` holds iff `(x = par y ∧ dir y = true)` or
`(y = par x ∧ dir x = false)` — is a `01`-tree (`Is01Tree`). -/
theorem is01Tree_of_rootedParent {M : ℕ} (G : FinRelStruct FinSignature.dirGraphSig Poset01)
    (hn : G.numVerts = M + 1)
    (par : ∀ u : Fin G.numVerts, u.1 ≠ 0 → Fin G.numVerts)
    (hpar_lt : ∀ u hu, (par u hu).1 < u.1)
    (dir : ∀ u : Fin G.numVerts, u.1 ≠ 0 → Bool)
    (hadj : ∀ x y : Fin G.numVerts, G.struct.interp 0 ![x, y] = .one ↔
      (∃ hy : y.1 ≠ 0, x = par y hy ∧ dir y hy = true) ∨
      (∃ hx : x.1 ≠ 0, y = par x hx ∧ dir x hx = false)) :
    Is01Tree G := by
  have h1 : 1 ≤ G.numVerts := by omega
  have hloop : ∀ u : Fin G.numVerts, G.struct.interp 0 ![u, u] = .zero := by
    intro u
    cases hv : G.struct.interp 0 ![u, u]
    · rfl
    · rcases (hadj u u).mp hv with ⟨hu, heq, _⟩ | ⟨hu, heq, _⟩
      · have := hpar_lt u hu; rw [← heq] at this; omega
      · have := hpar_lt u hu; rw [← heq] at this; omega
  have hasym : ∀ u v, G.struct.interp 0 ![u, v] = .one → G.struct.interp 0 ![v, u] = .zero := by
    intro u v huv
    cases hvu : G.struct.interp 0 ![v, u]
    · rfl
    · rcases (hadj u v).mp huv with ⟨hv, rfl, hd1⟩ | ⟨hu, rfl, hd1⟩ <;>
        rcases (hadj _ _).mp hvu with ⟨h', heq, hd2⟩ | ⟨h', heq, hd2⟩
      · have := hpar_lt v hv; have := hpar_lt (par v hv) h'; rw [← heq] at this; omega
      · rw [hd1] at hd2; cases hd2
      · rw [hd1] at hd2; cases hd2
      · have := hpar_lt u hu; have := hpar_lt (par u hu) h'; rw [← heq] at this; omega
  let edges := (allTuples 2 G.numVerts).filter fun t ↦ decide (G.struct.interp 0 t = .one)
  have hedges_nodup : edges.Nodup := by
    have hall_nd : ∀ (k m : ℕ), (allTuples k m).Nodup := by
      intro k
      induction k with
      | zero => intro m; simp
      | succ k ih =>
        intro m
        rw [allTuples_succ, List.nodup_flatMap]
        refine ⟨fun x _ ↦ (ih m).map fun t₁ t₂ h ↦ funext fun s ↦
          congrFun h s.succ, ?_⟩
        refine (List.nodup_finRange m).pairwise_of_forall_ne fun x _ y _ hxy ↦
          List.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
        rcases List.mem_map.mp ht1 with ⟨t₁, _, rfl⟩
        rcases List.mem_map.mp ht2 with ⟨t₂, _, heq⟩
        exact hxy (congrFun heq 0).symm
    exact (hall_nd 2 G.numVerts).filter _
  -- Bijection between `{u : Fin G.numVerts // u.1 ≠ 0}` (size `M`) and `edges`.
  let edgeOf (u : {u : Fin G.numVerts // u.1 ≠ 0}) : Fin 2 → Fin G.numVerts :=
    if dir u.1 u.2 then ![par u.1 u.2, u.1] else ![u.1, par u.1 u.2]
  have hedgeOf_mem : ∀ u, edgeOf u ∈ edges := fun u ↦ by
    refine List.mem_filter.mpr ⟨mem_allTuples _ _ _, decide_eq_true ?_⟩
    dsimp [edgeOf]
    cases hd : dir u.1 u.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hadj u.1 (par u.1 u.2)).mpr (Or.inr ⟨u.2, rfl, hd⟩)
    · simp only [↓reduceIte]
      exact (hadj (par u.1 u.2) u.1).mpr (Or.inl ⟨u.2, rfl, hd⟩)
  have hedgeOf_max : ∀ u, max ((edgeOf u 0).1) ((edgeOf u 1).1) = u.1.1 := fun u ↦ by
    have hlt := hpar_lt u.1 u.2
    dsimp [edgeOf]; split_ifs <;> simp <;> omega
  have hedgeOf_inj : Injective edgeOf := fun u₁ u₂ h ↦
    Subtype.ext (Fin.ext (by rw [← hedgeOf_max u₁, h, hedgeOf_max u₂]))
  have hedge_surj : ∀ t ∈ edges, ∃ u, edgeOf u = t := by
    intro t ht
    have hone : G.struct.interp 0 t = .one := of_decide_eq_true (List.mem_filter.mp ht).2
    have ht2 : t = ![t 0, t 1] := by ext s; fin_cases s <;> rfl
    rw [ht2] at hone
    rcases (hadj (t 0) (t 1)).mp hone with ⟨hy, hx, hd⟩ | ⟨hx, hy, hd⟩
    · exact ⟨⟨t 1, hy⟩, by dsimp [edgeOf]; rw [hd, ← hx, ← ht2]; rfl⟩
    · exact ⟨⟨t 0, hx⟩, by dsimp [edgeOf]; rw [hd, ← hy, ← ht2]; rfl⟩
  have hlen : edges.length + 1 = G.numVerts := by
    classical
    have hcard : edges.toFinset.card = Fintype.card {u : Fin G.numVerts // u.1 ≠ 0} := by
      have heq : edges.toFinset = Finset.univ.image edgeOf := by
        ext t; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨hedge_surj t, fun ⟨u, hu⟩ ↦ hu ▸ hedgeOf_mem u⟩
      rw [heq, Finset.card_image_of_injective _ hedgeOf_inj, Finset.card_univ]
    rw [List.toFinset_card_of_nodup hedges_nodup] at hcard
    have hsub_card : Fintype.card {u : Fin G.numVerts // u.1 ≠ 0} = M := by
      have : Fintype.card {u : Fin G.numVerts // u ≠ ⟨0, h1⟩} = G.numVerts - 1 := by
        simp [Fintype.card_subtype_compl]
      have heqv : {u : Fin G.numVerts // u.1 ≠ 0} ≃ {u : Fin G.numVerts // u ≠ ⟨0, h1⟩} :=
        Equiv.subtypeEquivRight fun u ↦ by simp [Fin.ext_iff]
      rw [Fintype.card_congr heqv, this, hn]; simp
    omega
  -- Connectedness: every vertex `u` is equivalent to `0` by strong induction on `u.1`!
  let pairs := edges.map fun t ↦ (t 0, t 1)
  have hrep0 : ∀ k : ℕ, ∀ u : Fin G.numVerts, u.1 = k → compRep pairs u = ⟨0, h1⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u huk
      by_cases hu0 : u.1 = 0
      · have hu : u = ⟨0, h1⟩ := Fin.ext hu0
        subst hu
        exact Fin.ext (Nat.eq_zero_of_le_zero (by
          have : (compRep pairs ⟨0, h1⟩).1 ≤ (⟨0, h1⟩ : Fin G.numVerts).1 := by
            have hstep : ∀ (m : ℕ) (x : Fin G.numVerts), ((compMinStep pairs)^[m] id x).1 ≤
              x.1 := by
              intro m
              induction m with
              | zero => intro x; exact le_rfl
              | succ m ihm =>
                intro x
                rw [Function.iterate_succ_apply', compMinStep_apply]
                suffices hfl : ∀ (ps : List (Fin G.numVerts × Fin G.numVerts)) (a : Fin G.numVerts),
                    (ps.foldl (fun acc p ↦
                      if p.1 = x then min acc ((compMinStep pairs)^[m] id p.2)
                      else if p.2 = x then min acc ((compMinStep pairs)^[m] id p.1) else acc)
                      a).1 ≤ a.1 from (hfl pairs ((compMinStep pairs)^[m] id x)).trans (ihm x)
                intro ps
                induction ps with
                | nil => intro a; exact le_rfl
                | cons p ps ihp =>
                  intro a
                  refine (ihp _).trans ?_
                  dsimp only
                  split_ifs <;>
                    exact Fin.le_def.mp (by simp only [min_le_iff, le_rfl, true_or])
            exact hstep G.numVerts ⟨0, h1⟩
          exact this))
      · have hlt := hpar_lt u hu0
        have hp0 : compRep pairs (par u hu0) = ⟨0, h1⟩ := ih _ (huk ▸ hlt) (par u hu0) rfl
        have hmem_e := hedgeOf_mem ⟨u, hu0⟩
        have heqv : compRep pairs u = compRep pairs (par u hu0) := by
          apply (compRep_eq_iff_eqvGen pairs _ _).mpr
          have hp_mem : (edgeOf ⟨u, hu0⟩ 0, edgeOf ⟨u, hu0⟩ 1) ∈ pairs :=
            List.mem_map_of_mem hmem_e
          cases hd : dir u hu0
          · have hp' : (u, par u hu0) ∈ pairs := by simpa [edgeOf, hd] using hp_mem
            exact .rel _ _ hp'
          · have hp' : (par u hu0, u) ∈ pairs := by simpa [edgeOf, hd] using hp_mem
            exact .symm _ _ (.rel _ _ hp')
        exact heqv.trans hp0
  have hroots : compRoots pairs = [⟨0, h1⟩] := by
    have hflt : (List.finRange G.numVerts).filter (fun u ↦ decide (compRep pairs u = u)) =
        (List.finRange G.numVerts).filter (fun u ↦ decide (u = ⟨0, h1⟩)) :=
      List.filter_congr fun u _ ↦ by
        rw [hrep0 u.1 u rfl]; simp [eq_comm]
    rw [compRoots_eq_filter, hflt]
    have hmem : (⟨0, h1⟩ : Fin G.numVerts) ∈
        (List.finRange G.numVerts).filter (fun u ↦ decide (u = ⟨0, h1⟩)) := by simp
    have hnd := (List.nodup_finRange G.numVerts).filter (fun u ↦ decide (u = ⟨0, h1⟩))
    cases hf : (List.finRange G.numVerts).filter (fun u ↦ decide (u = ⟨0, h1⟩)) with
    | nil => rw [hf] at hmem; cases hmem
    | cons a as =>
      have ha : a = ⟨0, h1⟩ := by
        have hm : a ∈ (List.finRange G.numVerts).filter (fun u ↦ decide (u = ⟨0, h1⟩)) :=
          hf ▸ List.mem_cons_self
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      cases as with
      | nil => rw [ha]
      | cons b bs =>
        have hb : b = ⟨0, h1⟩ := by
          have hm : b ∈ (List.finRange G.numVerts).filter (fun u ↦ decide (u = ⟨0, h1⟩)) :=
            hf ▸ List.mem_cons_of_mem a List.mem_cons_self
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        rw [hf, ha, hb] at hnd
        exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1
  exact ⟨h1, hloop, hasym, hlen, by rw [hroots]; rfl⟩

/-- `Is01Tree` is decidable in polynomial time by a deterministic multi-tape Turing machine. -/
theorem computableInPolyTime_is01Tree
    [DecidablePred Is01Tree] :
    ComputableInPolyTime (fun G : FinRelStruct FinSignature.dirGraphSig Poset01 ↦
      decide (Is01Tree G)) (enc01 FinSignature.dirGraphSig) encBool := by
  let InR := ℕ × List (List Poset01)
  let encInR : InR ↪ List Bool := encRaw encPoset01
  let isOne (raw : InR) (u v : ℕ) : Bool :=
    rawLookup .zero 0 2 raw [u, v] == .one
  let edgesRaw (raw : InR) : List (ℕ × ℕ) :=
    ((allTuplesNat 2 raw.1).filter fun xs ↦ rawLookup .zero 0 2 raw xs == .one).map fun xs ↦
      (xs.getD 0 0, xs.getD 1 0)
  let stepNat (pairs : List (ℕ × ℕ)) (labels : List ℕ) : List ℕ :=
    (List.range labels.length).map fun u ↦
      pairs.foldl
        (fun acc p ↦
          if p.1 == u then min acc (labels.getD p.2 acc)
          else if p.2 == u then min acc (labels.getD p.1 acc) else acc)
        (labels.getD u u)
  let repNat (N : ℕ) (pairs : List (ℕ × ℕ)) : List ℕ :=
    (List.range N).foldl (fun labels _ ↦ stepNat pairs labels) (List.range N)
  let checkRaw (raw : InR) : Bool :=
    let n := raw.1
    let es := edgesRaw raw
    let reps := repNat n es
    let roots := (List.range n).filter fun u ↦ reps.getD u 0 == u
    decide (1 ≤ n) &&
    ((List.range n).all fun u ↦ !(isOne raw u u)) &&
    ((allTuplesNat 2 n).all fun xs ↦
      if isOne raw (xs.getD 0 0) (xs.getD 1 0) then !(isOne raw (xs.getD 1 0) (xs.getD 0 0))
      else true) &&
    (es.length + 1 == n) &&
    (roots.length == 1)
  have hraw := ComputableInPolyTime.id' (encIn := encInR)
  have hbeq1 : ComputableInPolyTime (fun v : Poset01 ↦ v == .one) encPoset01 encBool :=
    ComputableInPolyTime.of_finite _
  have hisOne : ∀ {γ : Type} {encG : γ ↪ List Bool} {r : γ → InR} {u v : γ → ℕ},
      ComputableInPolyTime r encG encInR →
      ComputableInPolyTime u encG encUnary →
      ComputableInPolyTime v encG encUnary →
      ComputableInPolyTime (fun z ↦ isOne (r z) (u z) (v z)) encG encBool := by
    intro γ encG r u v hr hu hv
    have hls := ComputableInPolyTime.cons' hu
      (ComputableInPolyTime.cons' hv (ComputableInPolyTime.const []))
    exact hbeq1.comp (computableInPolyTime_rawLookup Poset01.zero 0 2 hr hls)
  have hedges : ComputableInPolyTime edgesRaw encInR
      (encList (encPair encUnary encUnary)) := by
    have hflt : ComputableInPolyTime
        (fun raw : InR ↦ (allTuplesNat 2 raw.1).filter fun xs ↦
          rawLookup .zero 0 2 raw xs == .one) encInR (encList (encList encUnary)) := by
      refine ComputableInPolyTime.filterWithInput
        (computableInPolyTime_allTuplesNat hraw.fst' 2) ?_
      have hp := ComputableInPolyTime.id' (encIn := encPair encInR (encList encUnary))
      exact hbeq1.comp (computableInPolyTime_rawLookup Poset01.zero 0 2 hp.fst' hp.snd')
    refine ComputableInPolyTime.mapWithInput hflt ?_
    have hp := ComputableInPolyTime.id' (encIn := encPair encInR (encList encUnary))
    exact (ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 0) 0).prod
      (ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 1) 0)
  have hstep_pt : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List ℕ ↦ stepNat p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) (encList encUnary) := by
    let InP := List (ℕ × ℕ) × List ℕ
    let encInP := encPair (encList (encPair encUnary encUnary)) (encList encUnary)
    have hp := ComputableInPolyTime.id' (encIn := encInP)
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list _).comp hp.snd')) ?_
    let InU := InP × ℕ
    let encInU := encPair encInP encUnary
    have hu := ComputableInPolyTime.id' (encIn := encInU)
    have hinit : ComputableInPolyTime (fun z : InU ↦ z.1.2.getD z.2 z.2) encInU encUnary :=
      (ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.getElem? hu.fst'.snd' hu.snd') hu.snd').of_enc_eq fun _ ↦ by
        simp [List.getD_eq_getElem?_getD]
    let st (par : List ℕ × ℕ) (acc : ℕ) (e : ℕ × ℕ) : ℕ :=
      if e.1 == par.2 then min acc (par.1.getD e.2 acc)
      else if e.2 == par.2 then min acc (par.1.getD e.1 acc) else acc
    have hst : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ st q.1.1 q.1.2 q.2)
        (encPair (encPair (encPair (encList encUnary) encUnary) encUnary)
          (encPair encUnary encUnary)) encUnary := by
      let Q := ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ)
      let encQ := encPair (encPair (encPair (encList encUnary) encUnary) encUnary)
        (encPair encUnary encUnary)
      have hq := ComputableInPolyTime.id' (encIn := encQ)
      have hg2 : ComputableInPolyTime (fun q : Q ↦ q.1.1.1.getD q.2.2 q.1.2) encQ encUnary :=
        (ComputableInPolyTime.optionGetDWithInput
          (ComputableInPolyTime.getElem? hq.fst'.fst'.fst' hq.snd'.snd')
          hq.fst'.snd').of_enc_eq fun _ ↦ by simp [List.getD_eq_getElem?_getD]
      have hg1 : ComputableInPolyTime (fun q : Q ↦ q.1.1.1.getD q.2.1 q.1.2) encQ encUnary :=
        (ComputableInPolyTime.optionGetDWithInput
          (ComputableInPolyTime.getElem? hq.fst'.fst'.fst' hq.snd'.fst')
          hq.fst'.snd').of_enc_eq fun _ ↦ by simp [List.getD_eq_getElem?_getD]
      exact ComputableInPolyTime.ite
        (ComputableInPolyTime.unary_beq hq.snd'.fst' hq.fst'.fst'.snd')
        (ComputableInPolyTime.unary_min.comp (hq.fst'.snd'.prod hg2))
        (ComputableInPolyTime.ite
          (ComputableInPolyTime.unary_beq hq.snd'.snd' hq.fst'.fst'.snd')
          (ComputableInPolyTime.unary_min.comp (hq.fst'.snd'.prod hg1)) hq.fst'.snd')
    refine ComputableInPolyTime.foldlWith (hu.fst'.snd'.prod hu.snd') hu.fst'.fst' hinit hst
      (B := fun z ↦ z.1.2.getD z.2 z.2) hinit.polyBounded fun z i _ ↦ ?_
    simp only [encUnary_apply, List.length_replicate]
    generalize (z.1.1.take i) = ps
    generalize (z.1.2.getD z.2 z.2) = a
    induction ps generalizing a with
    | nil => exact le_rfl
    | cons e ps ih =>
      refine (ih _).trans ?_
      dsimp only [st]
      split_ifs <;> omega
  have hreps : ComputableInPolyTime (fun raw : InR ↦ repNat raw.1 (edgesRaw raw)) encInR
      (encList encUnary) := by
    have hrg := ComputableInPolyTime.range.comp hraw.fst'
    have hbd_fn : ComputableInPolyTime (fun raw : InR ↦ 2 * (raw.1 + 1) ^ 2 +
      2) encInR encUnary := by
      have h1 := ComputableInPolyTime.unary_add.comp (hraw.fst'.prod (ComputableInPolyTime.const 1))
      have h2 := ComputableInPolyTime.unary_mul.comp (h1.prod h1)
      have h3 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod h2)
      exact (ComputableInPolyTime.unary_add.comp (h3.prod (ComputableInPolyTime.const 2))).of_enc_eq
        fun x ↦ by apply congrArg encUnary; dsimp; ring
    have hstep_w : ComputableInPolyTime
        (fun q : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ stepNat q.1.1 q.1.2)
        (encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encUnary)
        (encList encUnary) :=
      hstep_pt.comp (ComputableInPolyTime.id'
        (encIn := encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary))
          encUnary)).fst'
    refine ComputableInPolyTime.foldlWith (step := fun ps l _ ↦ stepNat ps l)
      hedges hrg hrg hstep_w
      (B := fun raw ↦ 2 * (raw.1 + 1) ^ 2 + 2) hbd_fn.polyBounded fun raw i _ ↦ ?_
    have hinv : ∀ (zs : List ℕ) (st : List ℕ), st.length = raw.1 → (∀ v ∈ st, v ≤ raw.1) →
        (zs.foldl (fun l _ ↦ stepNat (edgesRaw raw) l) st).length = raw.1 ∧
        ∀ v ∈ zs.foldl (fun l _ ↦ stepNat (edgesRaw raw) l) st, v ≤ raw.1 := by
      intro zs
      induction zs with
      | nil => intro st h1 h2; exact ⟨h1, h2⟩
        | cons _ zs ih =>
          intro st h1 h2
          refine ih _ (by simp [stepNat, h1]) fun x hx ↦ ?_
          simp only [stepNat, List.mem_map, List.mem_range] at hx
          obtain ⟨u, hu, rfl⟩ := hx
          have hinit : st.getD u u ≤ raw.1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
            exact h2 _ (List.getElem_mem hu)
          generalize edgesRaw raw = ps
          generalize st.getD u u = a at hinit
          induction ps generalizing a with
          | nil => exact hinit
          | cons e ps ihp =>
            refine ihp _ ?_
            dsimp only
            split_ifs <;> omega
    obtain ⟨hl, hb⟩ := hinv ((List.range raw.1).take i) (List.range raw.1) List.length_range
      fun v hv ↦ (List.mem_range.mp hv).le
    have haux : ∀ ys : List ℕ, (∀ x ∈ ys, x ≤ raw.1) →
        (encList encUnary ys).length ≤ ys.length * (2 * raw.1 + 2) + 2 := by
      intro ys
      induction ys with
      | nil => intro _; simp [encList_nil]
      | cons y ys ih =>
        intro hy
        have hyN := hy y List.mem_cons_self
        have hys := ih fun x hx ↦ hy x (List.mem_cons_of_mem y hx)
        have hc : (encList encUnary (y :: ys)).length ≤
            2 * y + 2 + (encList encUnary ys).length := by
          rw [encList_cons, List.length_append, length_frame, encUnary_apply,
            List.length_replicate]
          omega
        simp only [List.length_cons]; nlinarith
    have := haux _ hb; rw [hl] at this; nlinarith
  have hroots : ComputableInPolyTime
      (fun raw : InR ↦ (List.range raw.1).filter fun u ↦
        (repNat raw.1 (edgesRaw raw)).getD u 0 == u) encInR (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hraw.fst') ?_
    have hp := ComputableInPolyTime.id' (encIn := encPair encInR encUnary)
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.listGetDWithInput (hreps.comp hp.fst') hp.snd' 0) hp.snd'
  have hc1 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hraw.fst'
  have hc2 := ComputableInPolyTime.allWithInput (test := fun raw u ↦ !(isOne raw u u))
      (ComputableInPolyTime.range.comp hraw.fst') <| by
    have hp := ComputableInPolyTime.id' (encIn := encPair encInR encUnary)
    exact ptNot (hisOne hp.fst' hp.snd' hp.snd')
  have hc3 := ComputableInPolyTime.allWithInput
      (test := fun raw xs ↦ if isOne raw (xs.getD 0 0) (xs.getD 1 0)
        then !(isOne raw (xs.getD 1 0) (xs.getD 0 0)) else true)
      (computableInPolyTime_allTuplesNat hraw.fst' 2) <| by
    have hp := ComputableInPolyTime.id' (encIn := encPair encInR (encList encUnary))
    have hx0 := ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 0) 0
    have hx1 := ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 1) 0
    exact ComputableInPolyTime.ite (hisOne hp.fst' hx0 hx1)
      (ptNot (hisOne hp.fst' hx1 hx0))
      (ComputableInPolyTime.const (encOut := encBool) true)
  have hc4 := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.length_list _).comp hedges).prod (ComputableInPolyTime.const 1)))
    hraw.fst'
  have hc5 := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list _).comp hroots) (ComputableInPolyTime.const 1)
  have hcheck : ComputableInPolyTime checkRaw encInR encBool :=
    ptAnd (ptAnd (ptAnd (ptAnd hc1 hc2) hc3) hc4) hc5
  refine computableInPolyTime_fromStruct_of_raw hcheck fun G ↦ ?_
  have hrange : List.range G.numVerts = (List.finRange G.numVerts).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hisOne_eq : ∀ u v : Fin G.numVerts,
      isOne (toRaw G) u.1 v.1 = decide (G.struct.interp 0 ![u, v] = .one) := fun u v ↦ by
    have hls : [u.1, v.1] = tupleToList ![u, v] := rfl
    have hlk : rawLookup Poset01.zero 0 2 (toRaw G) (tupleToList ![u, v]) =
        G.struct.interp 0 ![u, v] := rawLookup_toRaw .zero G 0 ![u, v]
    dsimp [isOne]; rw [hls, hlk]; simp [beq_eq_decide]
  let esG := (allTuples 2 G.numVerts).filter fun t ↦ decide (G.struct.interp 0 t = .one)
  have hedges_eq : edgesRaw (toRaw G) =
    (esG.map fun t ↦ (t 0, t 1)).map fun p ↦ (p.1.1, p.2.1) := by
    simp only [edgesRaw, toRaw_fst]; dsimp [esG]
    rw [allTuplesNat_eq_map, List.filter_map]
    have hflt : (allTuples 2 G.numVerts).filter
        ((fun xs ↦ rawLookup .zero 0 2 (toRaw G) xs == .one) ∘ tupleToList) = esG :=
      List.filter_congr fun t _ ↦ by
        have hlk : rawLookup Poset01.zero 0 2 (toRaw G) (tupleToList t) = G.struct.interp 0 t :=
          rawLookup_toRaw .zero G 0 t
        dsimp; rw [hlk]; simp [beq_eq_decide]
    rw [hflt, List.map_map, List.map_map]
    refine List.map_congr_left fun t _ ↦ ?_
    have ht0 : (tupleToList t).getD 0 0 = (t 0).1 := getD_tupleToList t 0 0
    have ht1 : (tupleToList t).getD 1 0 = (t 1).1 := getD_tupleToList t 1 0
    dsimp; rw [ht0, ht1]
  have hstep_eq : ∀ (ps : List (Fin G.numVerts × Fin G.numVerts)) (f : Fin G.numVerts →
    Fin G.numVerts),
      stepNat (ps.map fun p ↦ (p.1.1, p.2.1)) (List.ofFn fun u ↦ (f u).1) =
        List.ofFn fun u ↦ (compMinStep ps f u).1 := by
    intro ps f
    refine List.ext_getElem (by simp [stepNat]) fun idx _ h2 ↦ ?_
    let u : Fin G.numVerts := ⟨idx, by simpa using h2⟩
    have hg : ∀ w : Fin G.numVerts, ∀ d, (List.ofFn fun x ↦ (f x).1).getD w.1 d = (f w).1 :=
      fun w d ↦ by simp [List.getD_eq_getElem?_getD]
    have hinit_eq : (List.ofFn fun x ↦ (f x).1).getD idx idx = (f u).1 := hg u idx
    simp only [stepNat, List.length_ofFn, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      compMinStep_apply, hinit_eq, List.foldl_map]
    suffices hfl : ∀ (qs : List (Fin G.numVerts × Fin G.numVerts)) (acc : Fin G.numVerts),
        qs.foldl (fun a (p : Fin G.numVerts × Fin G.numVerts) ↦
          if (p.1.1 == idx) = true then min a ((List.ofFn fun x ↦ (f x).1).getD p.2.1 a)
          else if (p.2.1 == idx) = true then min a ((List.ofFn fun x ↦ (f x).1).getD p.1.1 a)
          else a) acc.1 =
        (qs.foldl (fun a (p : Fin G.numVerts × Fin G.numVerts) ↦
          if p.1 = u then min a (f p.2) else if p.2 = u then min a (f p.1) else a) acc).1 from
      hfl ps (f u)
    intro qs
    induction qs with
    | nil => intro acc; rfl
    | cons p qs ih =>
      intro acc
      simp only [List.foldl_cons]
      have he1 : (p.1.1 == idx) = decide (p.1 = u) := by simp [u, Fin.ext_iff, beq_eq_decide]
      have he2 : (p.2.1 == idx) = decide (p.2 = u) := by simp [u, Fin.ext_iff, beq_eq_decide]
      let acc' : Fin G.numVerts :=
        if p.1 = u then min acc (f p.2) else if p.2 = u then min acc (f p.1) else acc
      have hstep1 : (if (p.1.1 == idx) = true then
          min acc.1 ((List.ofFn fun x ↦ (f x).1).getD p.2.1 acc.1)
          else if (p.2.1 == idx) = true then
            min acc.1 ((List.ofFn fun x ↦ (f x).1).getD p.1.1 acc.1)
          else acc.1) = acc'.1 := by
        dsimp only [acc']
        simp only [he1, he2, hg]
        by_cases h1 : p.1 = u <;> by_cases h2' : p.2 = u <;> simp [h1, h2', Fin.val_min]
      rw [hstep1]; exact ih acc'
  have hrep_eq : repNat G.numVerts (edgesRaw (toRaw G)) =
      List.ofFn fun u : Fin G.numVerts ↦ (compRep (esG.map fun t ↦ (t 0, t 1)) u).1 := by
    rw [hedges_eq]
    let ps0 := (esG.map fun t ↦ (t 0, t 1)).map fun p ↦ (p.1.1, p.2.1)
    have hfl : ∀ (xs : List ℕ) (init : List ℕ),
        xs.foldl (fun l _ ↦ stepNat ps0 l) init = (stepNat ps0)^[xs.length] init := by
      intro xs; induction xs with
      | nil => intro init; rfl
      | cons _ xs ih => intro init; simp [ih, Function.iterate_succ_apply]
    have hit : ∀ k, (stepNat ps0)^[k] (List.range G.numVerts) =
        List.ofFn fun u ↦ ((compMinStep (esG.map fun t ↦ (t 0, t 1)))^[k] id u).1 := by
      intro k; induction k with
      | zero => exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep_eq]
    dsimp only [repNat]
    rw [hfl, List.length_range, hit, compRep_eq_iterate]
  have hroots_len : ((List.range G.numVerts).filter fun u ↦
      (repNat G.numVerts (edgesRaw (toRaw G))).getD u 0 == u).length =
      (compRoots (esG.map fun t ↦ (t 0, t 1))).length := by
    rw [hrange, List.filter_map, hrep_eq, compRoots_eq_filter]
    have hfc : (List.finRange G.numVerts).filter
        ((fun u ↦ (List.ofFn fun x ↦ (compRep (esG.map fun t ↦ (t 0, t 1)) x).1).getD u 0 == u) ∘
          Fin.val) =
        (List.finRange G.numVerts).filter
          (fun u ↦ decide (compRep (esG.map fun t ↦ (t 0, t 1)) u = u)) :=
      List.filter_congr fun u _ ↦ by
        simp [List.getD_eq_getElem?_getD, Fin.ext_iff, beq_eq_decide]
    rw [hfc, List.length_map]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  dsimp only [checkRaw, Is01Tree]
  simp only [Bool.and_eq_true_iff, beq_iff_eq]
  rw [decide_eq_true_iff]
  simp only [toRaw_fst]
  have hloop_iff : (∀ u : Fin G.numVerts, G.struct.interp 0 ![u, u] = .zero) ↔
      ((List.range G.numVerts).all fun u ↦ !isOne (toRaw G) u u) = true := by
    rw [hrange, List.all_map, List.all_eq_true]
    refine ⟨fun h u _ ↦ by simp [hisOne_eq, h u], fun h u ↦ ?_⟩
    have := h u (List.mem_finRange u)
    simp only [Function.comp_apply, hisOne_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    cases hv : G.struct.interp 0 ![u, u] <;> simp_all
  have hasym_iff : (∀ u v : Fin G.numVerts, G.struct.interp 0 ![u, v] = .one →
        G.struct.interp 0 ![v, u] = .zero) ↔
      ((allTuplesNat 2 G.numVerts).all fun xs ↦
        if isOne (toRaw G) (xs.getD 0 0) (xs.getD 1 0) then
          !isOne (toRaw G) (xs.getD 1 0) (xs.getD 0 0) else true) = true := by
    rw [allTuplesNat_eq_map, List.all_map, List.all_eq_true]
    constructor
    · intro h t _
      have ht0 : (tupleToList t).getD 0 0 = (t 0).1 := getD_tupleToList t 0 0
      have ht1 : (tupleToList t).getD 1 0 = (t 1).1 := getD_tupleToList t 1 0
      dsimp only [Function.comp_apply]
      rw [ht0, ht1, hisOne_eq, hisOne_eq]
      split_ifs with h1
      · simp [h (t 0) (t 1) (of_decide_eq_true h1)]
      · rfl
    · intro h u v huv
      have ht := h ![u, v] (mem_allTuples 2 _ ![u, v])
      have ht0 : (tupleToList ![u, v]).getD 0 0 = u.1 := getD_tupleToList ![u, v] 0 0
      have ht1 : (tupleToList ![u, v]).getD 1 0 = v.1 := getD_tupleToList ![u, v] 1 0
      dsimp only [Function.comp_apply] at ht
      rw [ht0, ht1, hisOne_eq, hisOne_eq, decide_eq_true huv, ite_eq_left rfl,
        Bool.not_eq_true', decide_eq_false_iff_not] at ht
      cases hv : G.struct.interp 0 ![v, u] <;> simp_all
  have heslen : (edgesRaw (toRaw G)).length = esG.length := by simp [hedges_eq]
  rw [← hloop_iff, ← hasym_iff, heslen, hroots_len]
  simp only [esG, and_assoc]

/-- `MPTree` belongs to `Cslib.Complexity.NP`. -/
theorem mpTree_mem_NP : MPTree ∈ NP encMPTree := by
  let p : Polynomial ℕ := Polynomial.X * Polynomial.X
  let colorOf (h : ℕ) (w : List Bool) (u : ℕ) : ℕ :=
    ((List.range h).filter fun c ↦ w.getD (u * h + c) false).headD 0
  let compat : Poset01 → PosetStar → Bool
    | .zero, .zero => true
    | .zero, .star => true
    | .one, .one => true
    | .one, .star => true
    | _, _ => false
  have hcompat : ∀ a b, compat a b = true ↔ poset01EmbedStar a ≤ b := by
    intro a b; cases a <;> cases b <;> decide
  let homCheckRaw (rT : ℕ × List (List Poset01)) (rH : ℕ × List (List PosetStar))
      (w : List Bool) : Bool :=
    if rH.1 == 0 then rT.1 == 0
    else
      (allTuplesNat 2 rT.1).all fun xs ↦
        let u := xs.getD 0 0
        let v := xs.getD 1 0
        compat (rawLookup .zero 0 2 rT xs)
          (rawLookup .zero 0 2 rH [colorOf rH.1 w u, colorOf rH.1 w v])
  classical
  let V (x : (FinRelStruct FinSignature.dirGraphSig Poset01 ×
      FinRelStruct FinSignature.dirGraphSig PosetStar) × List Bool) : Bool :=
    decide (Is01Tree x.1.1) && homCheckRaw (toRaw x.1.1) (toRaw x.1.2) x.2
  have hV : ComputableInPolyTime V (encPair encMPTree encBits) encBool := by
    let InX := (FinRelStruct FinSignature.dirGraphSig Poset01 ×
      FinRelStruct FinSignature.dirGraphSig PosetStar) × List Bool
    have hx := ComputableInPolyTime.id' (encIn := encPair encMPTree encBits)
    have htree := computableInPolyTime_is01Tree.comp hx.fst'.fst'
    have hrT : ComputableInPolyTime (fun x : InX ↦ toRaw x.1.1)
        (encPair encMPTree encBits) (encRaw encPoset01) :=
      (ComputableInPolyTime.of_eq (encIn := enc01 FinSignature.dirGraphSig)
        (encOut := encRaw encPoset01) fun _ ↦ rfl).comp hx.fst'.fst'
    have hrH : ComputableInPolyTime (fun x : InX ↦ toRaw x.1.2)
        (encPair encMPTree encBits) (encRaw encPosetStar) :=
      (ComputableInPolyTime.of_eq (encIn := encStar FinSignature.dirGraphSig)
        (encOut := encRaw encPosetStar) fun _ ↦ rfl).comp hx.fst'.snd'
    have hcol : ∀ {γ : Type} {encG : γ ↪ List Bool} {h u : γ → ℕ} {w : γ → List Bool},
        ComputableInPolyTime h encG encUnary →
        ComputableInPolyTime w encG encBits →
        ComputableInPolyTime u encG encUnary →
        ComputableInPolyTime (fun z ↦ colorOf (h z) (w z) (u z)) encG encUnary := by
      intro γ encG h u w hh hw hu
      have hflt : ComputableInPolyTime
          (fun z ↦ (List.range (h z)).filter fun c ↦ (w z).getD (u z * h z + c) false)
          encG (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hh) ?_
        have hq := ComputableInPolyTime.id' (encIn := encPair encG encUnary)
        have hpos := ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp
            ((hu.comp hq.fst').prod (hh.comp hq.fst'))).prod hq.snd')
        exact ComputableInPolyTime.bitsGetDWithInput (hw.comp hq.fst') hpos false
      exact (ComputableInPolyTime.headD 0).comp hflt
    have hall : ComputableInPolyTime
        (fun x : InX ↦ (allTuplesNat 2 (toRaw x.1.1).1).all fun xs ↦
          compat (rawLookup .zero 0 2 (toRaw x.1.1) xs)
            (rawLookup .zero 0 2 (toRaw x.1.2)
              [colorOf (toRaw x.1.2).1 x.2 (xs.getD 0 0),
               colorOf (toRaw x.1.2).1 x.2 (xs.getD 1 0)]))
        (encPair encMPTree encBits) encBool := by
      refine ComputableInPolyTime.allWithInput
        (computableInPolyTime_allTuplesNat hrT.fst' 2) ?_
      have hp := ComputableInPolyTime.id'
        (encIn := encPair (encPair encMPTree encBits) (encList encUnary))
      have hu := ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 0) 0
      have hv := ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 1) 0
      have hcu := hcol (hrH.fst'.comp hp.fst') hp.fst'.snd' hu
      have hcv := hcol (hrH.fst'.comp hp.fst') hp.fst'.snd' hv
      have hlT := computableInPolyTime_rawLookup Poset01.zero 0 2 (hrT.comp hp.fst') hp.snd'
      have hlH := computableInPolyTime_rawLookup PosetStar.zero 0 2 (hrH.comp hp.fst')
        (ComputableInPolyTime.cons' hcu
          (ComputableInPolyTime.cons' hcv (ComputableInPolyTime.const [])))
      have hcp : ComputableInPolyTime (fun q : Poset01 × PosetStar ↦ compat q.1 q.2)
          (encPair encPoset01 encPosetStar) encBool := ComputableInPolyTime.of_finite _
      exact hcp.comp (hlT.prod hlH)
    have hhom := ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_beq hrH.fst' (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.unary_beq hrT.fst' (ComputableInPolyTime.const 0)) hall
    exact ptAnd htree hhom
  refine ⟨p, V, hV, IsVerifier.of_padding (fun ⟨T, H⟩ w _ hVw ↦ ?_) (fun ⟨T, H⟩ ⟨htree, ⟨f⟩⟩ ↦ ?_)⟩
  · simp only [V, Bool.and_eq_true_iff, decide_eq_true_eq] at hVw
    obtain ⟨htree, hhom⟩ := hVw
    refine ⟨htree, ?_⟩
    simp only [homCheckRaw, toRaw_fst] at hhom
    by_cases hh0 : H.numVerts = 0
    · simp only [hh0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hhom
      exact ⟨⟨fun v ↦ (Nat.not_lt_zero v.1 (hhom ▸ v.2)).elim,
        fun _ t ↦ (Nat.not_lt_zero (t 0).1 (hhom ▸ (t 0).2)).elim⟩⟩
    · have hhpos : 0 < H.numVerts := Nat.pos_of_ne_zero hh0
      have hne : (H.numVerts == 0) = false := beq_false_of_ne hh0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hhom
      have hclt : ∀ u, colorOf H.numVerts w u < H.numVerts := fun u ↦ by
        dsimp [colorOf]
        cases hf : (List.range H.numVerts).filter (fun c ↦ w.getD (u * H.numVerts + c) false) with
        | nil => simpa using hhpos
        | cons a as =>
          exact List.mem_range.mp (List.mem_filter.mp (hf ▸ List.mem_cons_self)).1
      refine ⟨⟨fun u ↦ ⟨colorOf H.numVerts w u.1, hclt u.1⟩, fun r t ↦ ?_⟩⟩
      obtain rfl : r = 0 := Fin.eq_zero r
      have hstep := hhom (tupleToList t)
        (allTuplesNat_eq_map 2 T.numVerts ▸ List.mem_map_of_mem (mem_allTuples 2 _ t))
      let ft : Fin 2 → Fin H.numVerts := fun s ↦ ⟨colorOf H.numVerts w (t s).1, hclt (t s).1⟩
      have hpair : [colorOf H.numVerts w (t 0).1, colorOf H.numVerts w (t 1).1] = tupleToList ft :=
        rfl
      have hrT_lk : rawLookup Poset01.zero 0 2 (toRaw T) (tupleToList t) = T.struct.interp 0 t :=
        rawLookup_toRaw .zero T 0 t
      have hrH_lk : rawLookup PosetStar.zero 0 2 (toRaw H) (tupleToList ft) =
          H.struct.interp 0 ft := rawLookup_toRaw .zero H 0 ft
      have ht0 : (tupleToList t).getD 0 0 = (t 0).1 := getD_tupleToList t 0 0
      have ht1 : (tupleToList t).getD 1 0 = (t 1).1 := getD_tupleToList t 1 0
      dsimp only at hstep
      rw [ht0, ht1, hpair, hrT_lk, hrH_lk, hcompat] at hstep
      exact hstep
  · have hhpos : 0 < H.numVerts := by
      have v := f ⟨0, htree.1⟩; exact Nat.pos_of_ne_zero (Fin.pos v).ne'
    let u : List Bool := (List.finRange T.numVerts).flatMap fun v ↦
      (List.range H.numVerts).map fun c ↦ decide (c = (f v).1)
    have hulen : u.length ≤ p.eval (encMPTree (T, H)).length := by
      have hueq : u.length = T.numVerts * H.numVerts := by
        simp [u]
      have h2 : (encMPTree (T, H)).length =
          2 * (enc01 FinSignature.dirGraphSig T).length + 1 +
            (encStar FinSignature.dirGraphSig H).length :=
        length_encPair (enc₁ := enc01 FinSignature.dirGraphSig)
          (enc₂ := encStar FinSignature.dirGraphSig) (T, H)
      have ht_le : T.numVerts ≤ (encMPTree (T, H)).length := by
        have h1 : T.numVerts ≤ (enc01 FinSignature.dirGraphSig T).length :=
          numVerts_le_length_encFinRelStruct FinSignature.dirGraphSig encPoset01 T
        rw [h2]; omega
      have hh_le : H.numVerts ≤ (encMPTree (T, H)).length := by
        have h1 : H.numVerts ≤ (encStar FinSignature.dirGraphSig H).length :=
          numVerts_le_length_encFinRelStruct FinSignature.dirGraphSig encPosetStar H
        rw [h2]; omega
      simp only [p, Polynomial.eval_mul, Polynomial.eval_X, hueq]
      exact Nat.mul_le_mul ht_le hh_le
    refine ⟨u, hulen, fun k ↦ ?_⟩
    have hcol_eq : ∀ v : Fin T.numVerts,
        colorOf H.numVerts (u ++ List.replicate k false) v.1 = (f v).1 := by
      intro v
      have hbit : ∀ c < H.numVerts,
          (u ++ List.replicate k false).getD (v.1 * H.numVerts + c) false =
            decide (c = (f v).1) := by
        intro c hc
        let row (x : Fin T.numVerts) : List Bool :=
          (List.range H.numVerts).map fun c' ↦ decide (c' = (f x).1)
        have hblk : ∀ (xs : List (Fin T.numVerts)) (a : ℕ) (ha : a < xs.length),
            ∃ hlt : a * H.numVerts + c < (xs.flatMap row).length,
            (xs.flatMap row)[a * H.numVerts + c]'hlt = decide (c = (f xs[a]).1) := by
          intro xs; induction xs with
          | nil => intro a ha; simp at ha
          | cons x xs ih =>
            intro a ha
            cases a with
            | zero =>
              have hrl : (row x).length = H.numVerts := by simp [row]
              refine ⟨by simp [List.flatMap_cons, hrl]; omega, ?_⟩
              simp only [zero_mul, zero_add, List.flatMap_cons, List.getElem_cons_zero]
              rw [List.getElem_append_left (by omega)]
              simp [row]
            | succ a =>
              obtain ⟨hr, heq⟩ := ih a (by simp at ha; omega)
              have har : (a + 1) * H.numVerts + c = H.numVerts + (a * H.numVerts + c) := by ring
              have hrl : (row x).length = H.numVerts := by simp [row]
              refine ⟨by rw [List.flatMap_cons, List.length_append, hrl, har]
                         exact Nat.add_lt_add_left hr _, ?_⟩
              have hle : (row x).length ≤ (a + 1) * H.numVerts + c := by
                rw [hrl, har]; exact Nat.le_add_right _ _
              simp only [List.flatMap_cons, List.getElem_cons_succ]
              rw [List.getElem_append_right hle]
              simpa [hrl, har] using heq
        obtain ⟨hlt, heq⟩ := hblk (List.finRange T.numVerts) v.1 (by simp [v.2])
        change ((List.finRange T.numVerts).flatMap row ++ List.replicate k false).getD
          (v.1 * H.numVerts + c) false = decide (c = (f v).1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
          List.getElem?_eq_getElem hlt]
        simpa using heq
      have hfc : ((List.range H.numVerts).filter fun c ↦
          (u ++ List.replicate k false).getD (v.1 * H.numVerts + c) false) =
          (List.range H.numVerts).filter (fun c ↦ decide (c = (f v).1)) :=
        List.filter_congr fun c hc ↦ hbit c (List.mem_range.mp hc)
      dsimp [colorOf]; rw [hfc]
      have hmem : (f v).1 ∈ (List.range H.numVerts).filter (fun c ↦ decide (c = (f v).1)) := by
        simp
      cases hfl : (List.range H.numVerts).filter (fun c ↦ decide (c = (f v).1)) with
      | nil => rw [hfl] at hmem; cases hmem
      | cons a as =>
        have hm : a ∈ (List.range H.numVerts).filter (fun c ↦ decide (c = (f v).1)) :=
          hfl ▸ List.mem_cons_self
        have ha : a = (f v).1 := of_decide_eq_true (List.mem_filter.mp hm).2
        simp [ha]
    have hne : (H.numVerts == 0) = false := beq_false_of_ne hhpos.ne'
    dsimp only [V]
    rw [Bool.and_eq_true_iff]
    refine ⟨decide_eq_true htree, ?_⟩
    dsimp only [homCheckRaw]
    rw [toRaw_fst, toRaw_fst, ite_eq_right (by rw [hne]; decide), allTuplesNat_eq_map,
      List.all_map, List.all_eq_true]
    intro t _
    dsimp only [Function.comp_apply]
    have ht0 : (tupleToList t).getD 0 0 = (t 0).1 := getD_tupleToList t 0 0
    have ht1 : (tupleToList t).getD 1 0 = (t 1).1 := getD_tupleToList t 1 0
    have hrT_lk : rawLookup Poset01.zero 0 2 (toRaw T) (tupleToList t) = T.struct.interp 0 t :=
      rawLookup_toRaw .zero T 0 t
    have hft : [(f (t 0)).1, (f (t 1)).1] = tupleToList (f ∘ t) := rfl
    have hrH_lk : rawLookup PosetStar.zero 0 2 (toRaw H) (tupleToList (f ∘ t)) =
        H.struct.interp 0 (f ∘ t) := rawLookup_toRaw .zero H 0 (f ∘ t)
    rw [ht0, ht1, hcol_eq, hcol_eq, hft, hrT_lk, hrH_lk, hcompat]
    exact f.map_rel 0 t

/-! ### 2. Single-Reversed Variable and Negation Paths (`lem:pathsincomp`) -/

/-- Variable gadget path `P_i` (`mpartition_arxiv.tex:1152`): oriented path of length `n + 4` on
`Fin (n + 5)` with all edges directed forward except the reversed arc `(i + 3) → (i + 2)`. -/
@[expose] def varPath (n : ℕ) (i : Fin n) : _root_.Digraph (Fin (n + 5)) :=
  singleReversedPath (n + 4) (i.1 + 2)

/-- Clause-negation gadget path `N_d` (`mpartition_arxiv.tex:1162-1163`): oriented path of length
`12` on `Fin 13` corresponding to `3`-bit negation index `d : Fin 8`, equal to `P_d` at `n = 8`. -/
@[expose] def negPath (d : Fin 8) : _root_.Digraph (Fin 13) :=
  singleReversedPath 12 (d.1 + 2)

theorem varPath_eq (n : ℕ) (i : Fin n) : varPath n i = singleReversedPath (n + 4) (i.1 + 2) := rfl
theorem negPath_eq (d : Fin 8) : negPath d = singleReversedPath 12 (d.1 + 2) := rfl

/-- **Lemma 7.2 (`lem:pathsincomp`, `mpartition_arxiv.tex:1178-1184`, Bulín et al. 2015)**: for any
`n : ℕ` and variable indices `i, j : Fin n`, `P_i → P_j ↔ i = j`; and for any negation patterns
`d₁, d₂ : Fin 8`, `N_{d₁} → N_{d₂} ↔ d₁ = d₂`. -/
theorem lem_pathsincomp :
    (∀ (n : ℕ) (i j : Fin n),
      Nonempty (PaperLib.Digraph.Hom (varPath n i) (varPath n j)) ↔ i = j) ∧
    (∀ d₁ d₂ : Fin 8,
      Nonempty (PaperLib.Digraph.Hom (negPath d₁) (negPath d₂)) ↔ d₁ = d₂) := by
  refine ⟨fun n i j ↦ ?_, fun d₁ d₂ ↦ ?_⟩
  · rw [varPath, varPath,
      nonempty_hom_singleReversedPath_iff (by omega) (by omega) (by omega)]
    simp [Fin.ext_iff]
  · rw [negPath, negPath,
      nonempty_hom_singleReversedPath_iff (by omega) (by omega) (by omega)]
    simp [Fin.ext_iff]

/-! ### 3. The `3`-SAT Tree and Target Gadget Construction, `lem:psize`, and `lem:root2root` -/

/-- A sorted exact-`3` distinct-variable clause `¬((x₀ = b₀) ∧ (x₁ = b₁) ∧ (x₂ = b₂))` over `Fin n`
with `x₀ < x₁ < x₂` (`mpartition_arxiv.tex:1146,1164`). -/
@[ext]
structure Clause3 (n : ℕ) where
  /-- Smallest variable in the clause. -/
  x0 : Fin n
  /-- Middle variable in the clause. -/
  x1 : Fin n
  /-- Largest variable in the clause. -/
  x2 : Fin n
  /-- Forbidden Boolean value for `x0`. -/
  b0 : Bool
  /-- Forbidden Boolean value for `x1`. -/
  b1 : Bool
  /-- Forbidden Boolean value for `x2`. -/
  b2 : Bool
  /-- Strict ordering `x0 < x1`. -/
  h01 : x0 < x1
  /-- Strict ordering `x1 < x2`. -/
  h12 : x1 < x2

namespace Clause3

/-- The `s`-th variable (`s : Fin 3`) of `c : Clause3 n`. -/
@[expose] def varAt {n : ℕ} (c : Clause3 n) : Fin 3 → Fin n
  | 0 => c.x0
  | 1 => c.x1
  | 2 => c.x2

theorem varAt_ne_zero_one {n : ℕ} (c : Clause3 n) : c.varAt 0 ≠ c.varAt 1 := c.h01.ne

/-- Binary negation pattern index `d ∈ {0, ..., 7}` (`mpartition_arxiv.tex:1162-1163`). -/
@[expose] def negCode {n : ℕ} (c : Clause3 n) : Fin 8 :=
  ⟨(if c.b0 then 4 else 0) + (if c.b1 then 2 else 0) + (if c.b2 then 1 else 0),
    by split_ifs <;> omega⟩

/-- Forbidden Boolean triple `(b0, b1, b2)` of `c`. -/
@[expose] def forbid {n : ℕ} (c : Clause3 n) : Bool × Bool × Bool :=
  (c.b0, c.b1, c.b2)

/-- Clause satisfaction under assignment `α : Fin n → Bool`. -/
@[expose] def eval {n : ℕ} (c : Clause3 n) (α : Fin n → Bool) : Bool :=
  decide ((α c.x0, α c.x1, α c.x2) ≠ c.forbid)

@[simp] theorem varAt_zero {n : ℕ} (c : Clause3 n) : c.varAt 0 = c.x0 := rfl
@[simp] theorem varAt_one {n : ℕ} (c : Clause3 n) : c.varAt 1 = c.x1 := rfl
@[simp] theorem varAt_two {n : ℕ} (c : Clause3 n) : c.varAt 2 = c.x2 := rfl
theorem negCode_val {n : ℕ} (c : Clause3 n) :
    (c.negCode).1 = (if c.b0 then 4 else 0) + (if c.b1 then 2 else 0) + (if c.b2 then 1 else 0) :=
  rfl
theorem forbid_eq {n : ℕ} (c : Clause3 n) : c.forbid = (c.b0, c.b1, c.b2) := rfl
theorem eval_eq {n : ℕ} (c : Clause3 n) (α : Fin n → Bool) :
    c.eval α = decide ((α c.x0, α c.x1, α c.x2) ≠ c.forbid) := rfl

end Clause3

/-- All `8` Boolean triples in lexicographic order. -/
@[expose] def allBoolTriples : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- The `7` satisfying Boolean triples distinct from `forbid` (`mpartition_arxiv.tex:1212`). -/
@[expose] def validTriples (forbid : Bool × Bool × Bool) : List (Bool × Bool × Bool) :=
  allBoolTriples.filter fun tr ↦ decide (tr ≠ forbid)

@[simp] theorem length_validTriples (fb : Bool × Bool × Bool) : (validTriples fb).length = 7 := by
  rcases fb with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

@[simp] theorem mem_validTriples_iff (fb tr : Bool × Bool × Bool) :
    tr ∈ validTriples fb ↔ tr ≠ fb := by
  rcases fb with ⟨_ | _, _ | _, _ | _⟩ <;> rcases tr with ⟨_ | _, _ | _, _ | _⟩ <;> decide

/-- Read component `s : Fin 3` of a Boolean triple. -/
@[expose] def boolTripleAt (tr : Bool × Bool × Bool) : Fin 3 → Bool
  | 0 => tr.1
  | 1 => tr.2.1
  | 2 => tr.2.2

/-- Directed single-reversed edge predicate on natural indices `0..L` with reversal at `r`:
`true` directs `(k - 1) → k` (`k - 1 ≠ r`), `false` directs `k → (k - 1)` (`k - 1 = r`). -/
@[expose] def srpAdjNat (r a b : ℕ) : Bool :=
  decide ((b = a + 1 ∧ a ≠ r) ∨ (a = r + 1 ∧ b = r))

theorem srpAdjNat_iff {L r : ℕ} (a b : Fin (L + 1)) :
    srpAdjNat r a.1 b.1 = true ↔ (singleReversedPath L r).Adj a b := by
  rw [singleReversedPath_adj]
  simp only [srpAdjNat, decide_eq_true_eq]

theorem srpAdjNat_eq (r a b : ℕ) :
    srpAdjNat r a b = decide ((b = a + 1 ∧ a ≠ r) ∨ (a = r + 1 ∧ b = r)) := rfl

/-- Number of non-root vertices per clause in `threeSATTree`: `12 + 1 + 3 * (n + 4) = 3 * n + 25`.
-/
@[expose] def treeBlockSize (n : ℕ) : ℕ := 13 + 3 * (n + 4)

theorem treeBlockSize_eq (n : ℕ) : treeBlockSize n = 13 + 3 * (n + 4) := rfl

/-- Parent vertex and forward/backward flag of every non-root vertex `u` (`1 ≤ u`) in
`threeSATTree n cls`. -/
@[expose] def treeParentDir (n : ℕ) (cls : List (Clause3 n)) (u : ℕ) : ℕ × Bool :=
  let blk := treeBlockSize n
  let c := (u - 1) / blk
  let loc := (u - 1) % blk
  let negR : ℕ := if hc : c < cls.length then cls[c].negCode.1 + 2 else 2
  if loc == 0 then (0, true)
  else if loc < 12 then (u - 1, decide (loc ≠ negR))
  else if loc == 12 then (u - 1, true)
  else
    let rem := loc - 13
    let s := rem / (n + 4)
    let p := rem % (n + 4)
    let varR : ℕ :=
      if h : c < cls.length ∧ s < 3 then ((cls[c]'h.1).varAt ⟨s, h.2⟩).1 + 2 else 2
    if p == 0 then (1 + c * blk + 12, true)
    else (u - 1, decide (p ≠ varR))

/-- Input `01`-tree `T = threeSATTree n cls` constructed from a `3`-SAT formula `cls`
(`mpartition_arxiv.tex:1188-1199`). -/
@[expose] def threeSATTree (n : ℕ) (cls : List (Clause3 n)) :
    FinRelStruct FinSignature.dirGraphSig Poset01 where
  numVerts := 1 + cls.length * treeBlockSize n
  struct :=
    { interp := fun _ t ↦
        let x := (t 0).1
        let y := (t 1).1
        let py := treeParentDir n cls y
        let px := treeParentDir n cls x
        if (0 < y ∧ x = py.1 ∧ py.2 = true) ∨ (0 < x ∧ y = px.1 ∧ px.2 = false) then .one
        else .zero }

/-- `threeSATTree n cls` is unconditionally a `01`-tree (`Is01Tree`). -/
theorem is01Tree_threeSATTree (n : ℕ) (cls : List (Clause3 n)) :
    Is01Tree (threeSATTree n cls) := by
  have hpar_lt : ∀ u : ℕ, 0 < u → (treeParentDir n cls u).1 < u := by
    intro u hu
    dsimp only [treeParentDir]
    have hblk : 0 < treeBlockSize n := by dsimp [treeBlockSize]; omega
    have hdiv := Nat.div_add_mod (u - 1) (treeBlockSize n)
    rw [mul_comm] at hdiv
    by_cases h0 : ((u - 1) % treeBlockSize n == 0) = true
    · rw [ite_eq_left h0]; exact hu
    · rw [ite_eq_right h0]
      by_cases h12 : (u - 1) % treeBlockSize n < 12
      · rw [ite_eq_left h12]; dsimp only; omega
      · rw [ite_eq_right h12]
        by_cases he12 : ((u - 1) % treeBlockSize n == 12) = true
        · rw [ite_eq_left he12]; dsimp only; omega
        · rw [ite_eq_right he12]
          have hgt : 12 < (u - 1) % treeBlockSize n := by
            simp only [beq_iff_eq] at he12; omega
          split_ifs <;> dsimp only <;> omega
  refine is01Tree_of_rootedParent (M := cls.length * treeBlockSize n) (threeSATTree n cls)
    (by dsimp [threeSATTree]; omega)
    (fun u hu ↦ ⟨(treeParentDir n cls u.1).1, (hpar_lt u.1 (by omega)).trans u.2⟩)
    (fun u hu ↦ hpar_lt u.1 (by omega))
    (fun u _ ↦ (treeParentDir n cls u.1).2)
    fun x y ↦ ?_
  change (if (0 < y.1 ∧ x.1 = (treeParentDir n cls y.1).1 ∧ (treeParentDir n cls y.1).2 = true) ∨
      (0 < x.1 ∧ y.1 = (treeParentDir n cls x.1).1 ∧ (treeParentDir n cls x.1).2 = false)
    then Poset01.one else .zero) = .one ↔ _
  by_cases h : (0 < y.1 ∧ x.1 = (treeParentDir n cls y.1).1 ∧ (treeParentDir n cls y.1).2 = true) ∨
      (0 < x.1 ∧ y.1 = (treeParentDir n cls x.1).1 ∧ (treeParentDir n cls x.1).2 = false)
  · rw [ite_eq_left h]
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases h with ⟨hy, hx, hd⟩ | ⟨hx, hy, hd⟩
    · exact Or.inl ⟨by omega, Fin.ext hx, hd⟩
    · exact Or.inr ⟨by omega, Fin.ext hy, hd⟩
  · rw [ite_eq_right h]
    refine ⟨fun h01 ↦ absurd h01 (by decide), ?_⟩
    rintro (⟨hy, hx, hd⟩ | ⟨hx, hy, hd⟩)
    · exact (h (Or.inl ⟨by omega, congrArg Fin.val hx, hd⟩)).elim
    · exact (h (Or.inr ⟨by omega, congrArg Fin.val hy, hd⟩)).elim

/-- Sub-block size `1 + 3 * (n + 4)` for each of the `7` valid assignments of a clause in `H`. -/
@[expose] def targetSubBlock (n : ℕ) : ℕ := 1 + 3 * (n + 4)

/-- Clause block size `12 + 7 * (1 + 3 * (n + 4)) = 21 * n + 103` in `threeSATTarget`. -/
@[expose] def targetBlockSize (n : ℕ) : ℕ := 12 + 7 * targetSubBlock n

/-- Parent vertex and direction flag of every non-root tree edge of `threeSATTarget n cls`. -/
@[expose] def targetParentDir (n : ℕ) (cls : List (Clause3 n)) (u : ℕ) : ℕ × Bool :=
  let blk := targetBlockSize n
  let sub := targetSubBlock n
  let c := (u - 1) / blk
  let loc := (u - 1) % blk
  let negR : ℕ := if hc : c < cls.length then cls[c].negCode.1 + 2 else 2
  if loc == 0 then (0, true)
  else if loc < 12 then (u - 1, decide (loc ≠ negR))
  else
    let a := (loc - 12) / sub
    let rem := (loc - 12) % sub
    if rem == 0 then (1 + c * blk + 11, true)
    else
      let s := (rem - 1) / (n + 4)
      let p := (rem - 1) % (n + 4)
      let varR : ℕ :=
        if h : c < cls.length ∧ s < 3 then ((cls[c]'h.1).varAt ⟨s, h.2⟩).1 + 2 else 2
      if p == 0 then (1 + c * blk + 12 + a * sub, true)
      else (u - 1, decide (p ≠ varR))

/-- If `u` is a leaf endpoint of some variable path `P_x` in `threeSATTarget n cls`, return
`some (x.1, label)`; otherwise return `none` (`mpartition_arxiv.tex:1213-1216`). -/
@[expose] def targetLeafInfo (n : ℕ) (cls : List (Clause3 n)) (u : ℕ) : Option (ℕ × Bool) :=
  if u = 0 then none
  else
    let blk := targetBlockSize n
    let sub := targetSubBlock n
    let c := (u - 1) / blk
    let loc := (u - 1) % blk
    if hc : c < cls.length then
      if loc < 12 then none
      else
        let a := (loc - 12) / sub
        let rem := (loc - 12) % sub
        if ha : a < 7 then
          if rem = 0 then none
          else
            let s := (rem - 1) / (n + 4)
            let p := (rem - 1) % (n + 4)
            if hs : s < 3 then
              if p = n + 3 then
                let cl := cls[c]
                let tr := (validTriples cl.forbid)[a]'(by simp [ha])
                some ((cl.varAt ⟨s, hs⟩).1, boolTripleAt tr ⟨s, hs⟩)
              else none
            else none
        else none
    else none

/-- Tree-arc predicate of `threeSATTarget n cls`. -/
@[expose] def targetTreeAdj (n : ℕ) (cls : List (Clause3 n)) (x y : ℕ) : Prop :=
  let py := targetParentDir n cls y
  let px := targetParentDir n cls x
  (0 < y ∧ x = py.1 ∧ py.2 = true) ∨ (0 < x ∧ y = px.1 ∧ px.2 = false)

/-- Consistency cross-arc predicate of `threeSATTarget n cls` (`mpartition_arxiv.tex:1216`): a
`1`-edge from a label-`true` endpoint of `P_i` to a label-`false` endpoint of `P_i`. -/
@[expose] def targetCrossAdj (n : ℕ) (cls : List (Clause3 n)) (x y : ℕ) : Prop :=
  match targetLeafInfo n cls x, targetLeafInfo n cls y with
  | some (vx, true), some (vy, false) => vx = vy
  | _, _ => False

/-- Target `⋆`-graph `H = threeSATTarget n cls` constructed from a `3`-SAT formula `cls`
(`mpartition_arxiv.tex:1208-1225`). -/
@[expose] def threeSATTarget (n : ℕ) (cls : List (Clause3 n)) :
    FinRelStruct FinSignature.dirGraphSig PosetStar where
  numVerts := 1 + cls.length * targetBlockSize n
  struct :=
    { interp := fun _ t ↦
        let x := (t 0).1
        let y := (t 1).1
        let py := targetParentDir n cls y
        let px := targetParentDir n cls x
        let isTree := decide ((0 < y ∧ x = py.1 ∧ py.2 = true) ∨
          (0 < x ∧ y = px.1 ∧ px.2 = false))
        let isCross :=
          match targetLeafInfo n cls x, targetLeafInfo n cls y with
          | some (vx, true), some (vy, false) => vx == vy
          | _, _ => false
        if isTree || isCross then .one else .zero }

theorem target_edge_iff {n : ℕ} {cls : List (Clause3 n)}
    (x y : Fin (threeSATTarget n cls).numVerts) :
    (threeSATTarget n cls).struct.interp 0 ![x, y] = .one ↔
      targetTreeAdj n cls x.1 y.1 ∨ targetCrossAdj n cls x.1 y.1 := by
  dsimp [threeSATTarget, targetTreeAdj, targetCrossAdj]
  have hcr : (match targetLeafInfo n cls x.1, targetLeafInfo n cls y.1 with
      | some (vx, true), some (vy, false) => vx == vy | _, _ => false) = true ↔
      (match targetLeafInfo n cls x.1, targetLeafInfo n cls y.1 with
      | some (vx, true), some (vy, false) => vx = vy | _, _ => False) := by
    cases targetLeafInfo n cls x.1 with
    | none => simp
    | some px =>
      rcases px with ⟨vx, _ | _⟩
      · simp
      · cases targetLeafInfo n cls y.1 with
        | none => simp
        | some py => rcases py with ⟨vy, _ | _⟩ <;> simp [beq_iff_eq]
  by_cases ht : (0 < y.1 ∧ x.1 = (targetParentDir n cls y.1).1 ∧
      (targetParentDir n cls y.1).2 = true) ∨
      (0 < x.1 ∧ y.1 = (targetParentDir n cls x.1).1 ∧ (targetParentDir n cls x.1).2 = false)
  · simp [ht]
  · simp only [ht, decide_false, Bool.false_or, false_or]
    have hite01 (b : Bool) : (if b = true then PosetStar.one else .zero) = .one ↔ b = true := by
      cases b <;> decide
    exact (hite01 _).trans hcr

/-- Full-homomorphism edge reflection: for any `h : lift01ToStar T → H`,
`E^T(x, y) = 1 ↔ E^H(h x, h y) = 1`. -/
theorem threeSAT_hom_adj_iff {n : ℕ} {cls : List (Clause3 n)}
    (h : (lift01ToStar (threeSATTree n cls)).struct.Hom (threeSATTarget n cls).struct)
    (x y : Fin (threeSATTree n cls).numVerts) :
    (threeSATTree n cls).struct.interp 0 ![x, y] = .one ↔
      (threeSATTarget n cls).struct.interp 0 ![h x, h y] = .one := by
  let h0 : Fin (threeSATTree n cls).numVerts → Fin (threeSATTarget n cls).numVerts := h
  change (threeSATTree n cls).struct.interp 0 ![x, y] = .one ↔
    (threeSATTarget n cls).struct.interp 0 ![h0 x, h0 y] = .one
  have hrel : poset01EmbedStar ((threeSATTree n cls).struct.interp 0 ![x, y]) ≤
      (threeSATTarget n cls).struct.interp 0 ![h0 x, h0 y] := by
    have hr := h.map_rel 0 ![x, y]
    have hco : h ∘ ![x, y] = ![h0 x, h0 y] := by funext s; fin_cases s <;> rfl
    rwa [hco] at hr
  have hH01 : (threeSATTarget n cls).struct.interp 0 ![h0 x, h0 y] = .zero ∨
      (threeSATTarget n cls).struct.interp 0 ![h0 x, h0 y] = .one := by
    have hite : ∀ b : Bool, (if b then PosetStar.one else .zero) = .zero ∨
        (if b then PosetStar.one else .zero) = .one := by decide
    exact hite _
  have haux : ∀ (vT : Poset01) (vH : PosetStar), vH = .zero ∨ vH = .one →
      poset01EmbedStar vT ≤ vH → (vT = .one ↔ vH = .one) := by decide
  exact haux _ _ hH01 hrel

/-- **Lemma 7.3 (`lem:psize`, `mpartition_arxiv.tex:1227`)**: the vertex counts of `T` and `H` are
`1 + m * (3 * n + 25)` and `1 + m * (21 * n + 103)` respectively, hence both are `O(m * n)` (bounded
by `29 * m * n` and `125 * m * n` for all `m, n ≥ 1`). -/
theorem lem_psize (n : ℕ) (cls : List (Clause3 n)) :
    (threeSATTree n cls).numVerts = 1 + cls.length * (3 * n + 25) ∧
    (threeSATTarget n cls).numVerts = 1 + cls.length * (21 * n + 103) ∧
    (1 ≤ n → 1 ≤ cls.length →
      (threeSATTree n cls).numVerts ≤ 29 * (cls.length * n) ∧
      (threeSATTarget n cls).numVerts ≤ 125 * (cls.length * n)) := by
  have h1 : treeBlockSize n = 3 * n + 25 := by dsimp [treeBlockSize]; ring
  have h2 : targetBlockSize n = 21 * n + 103 := by dsimp [targetBlockSize, targetSubBlock]; ring
  refine ⟨by simp [threeSATTree, h1], by simp [threeSATTarget, h2], fun hn hm ↦ ?_⟩
  simp only [threeSATTree, threeSATTarget, h1, h2]
  have hmn : 1 ≤ cls.length * n := Nat.mul_le_mul hm hn
  exact ⟨by nlinarith, by nlinarith⟩

/-- Embed clause `c`'s negation path `negPath cls[c].negCode` into `threeSATTree n cls`. -/
@[expose] def treeNegEmb {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) (k : Fin 13) :
    Fin (threeSATTree n cls).numVerts :=
  if k.1 = 0 then ⟨0, by dsimp [threeSATTree]; omega⟩
  else ⟨1 + c.1 * treeBlockSize n + (k.1 - 1), by
    have : c.1 * treeBlockSize n + treeBlockSize n ≤ cls.length * treeBlockSize n := by
      have : (c.1 + 1) * treeBlockSize n ≤ cls.length * treeBlockSize n :=
        Nat.mul_le_mul_right _ c.2
      linarith
    dsimp [threeSATTree, treeBlockSize] at *; omega⟩

/-- Junction vertex `w_c` of clause `c` in `threeSATTree n cls`. -/
@[expose] def treeJunc {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) :
    Fin (threeSATTree n cls).numVerts :=
  ⟨1 + c.1 * treeBlockSize n + 12, by
    have : (c.1 + 1) * treeBlockSize n ≤ cls.length * treeBlockSize n :=
      Nat.mul_le_mul_right _ c.2
    dsimp [threeSATTree, treeBlockSize] at *; nlinarith⟩

/-- Embed variable path `s : Fin 3` of clause `c` into `threeSATTree n cls`. -/
@[expose] def treeVarEmb {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) (s : Fin 3)
    (k : Fin (n + 5)) : Fin (threeSATTree n cls).numVerts :=
  if hk0 : k.1 = 0 then treeJunc cls c
  else ⟨1 + c.1 * treeBlockSize n + 13 + s.1 * (n + 4) + (k.1 - 1), by
    have hc : c.1 * treeBlockSize n + treeBlockSize n ≤ cls.length * treeBlockSize n := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (treeBlockSize n) c.2
    have hsb : s.1 * (n + 4) ≤ 2 * (n + 4) := Nat.mul_le_mul_right _ (by omega)
    have hkb : k.1 - 1 < n + 4 := by omega
    dsimp [threeSATTree, treeBlockSize] at *; omega⟩

/-- Embed clause `c`'s negation path into `threeSATTarget n cls`. -/
@[expose] def targetNegEmb {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) (k : Fin 13) :
    Fin (threeSATTarget n cls).numVerts :=
  if hk0 : k.1 = 0 then ⟨0, by dsimp [threeSATTarget]; omega⟩
  else ⟨1 + c.1 * targetBlockSize n + (k.1 - 1), by
    have hc : c.1 * targetBlockSize n + targetBlockSize n ≤ cls.length * targetBlockSize n := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (targetBlockSize n) c.2
    have hkb : k.1 - 1 < 12 := by omega
    dsimp [threeSATTarget, targetBlockSize, targetSubBlock] at *; omega⟩

/-- Junction vertex `w_{c, a}` of clause `c` and assignment `a : Fin 7` in `threeSATTarget`. -/
@[expose] def targetJunc {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) (a : Fin 7) :
    Fin (threeSATTarget n cls).numVerts :=
  ⟨1 + c.1 * targetBlockSize n + 12 + a.1 * targetSubBlock n, by
    have hc : c.1 * targetBlockSize n + targetBlockSize n ≤ cls.length * targetBlockSize n := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (targetBlockSize n) c.2
    have hab : a.1 * targetSubBlock n + targetSubBlock n ≤ 7 * targetSubBlock n := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (targetSubBlock n) a.2
    have hsp : 0 < targetSubBlock n := by dsimp [targetSubBlock]; omega
    dsimp [threeSATTarget, targetBlockSize] at *; omega⟩

/-- Embed variable path `s : Fin 3` of clause `c` and assignment `a : Fin 7` into `H`. -/
@[expose] def targetVarEmb {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) (a : Fin 7)
    (s : Fin 3) (k : Fin (n + 5)) : Fin (threeSATTarget n cls).numVerts :=
  if hk0 : k.1 = 0 then targetJunc cls c a
  else ⟨1 + c.1 * targetBlockSize n + 12 + a.1 * targetSubBlock n + 1 + s.1 * (n + 4) + (k.1 - 1),
    by
      have hc : c.1 * targetBlockSize n + targetBlockSize n ≤ cls.length * targetBlockSize n := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (targetBlockSize n) c.2
      have hab : a.1 * targetSubBlock n + targetSubBlock n ≤ 7 * targetSubBlock n := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (targetSubBlock n) a.2
      have hsb : 1 + s.1 * (n + 4) + (k.1 - 1) < targetSubBlock n := by
        have : s.1 * (n + 4) ≤ 2 * (n + 4) := Nat.mul_le_mul_right _ (by omega)
        dsimp [targetSubBlock]; omega
      dsimp [threeSATTarget, targetBlockSize] at *; omega⟩

theorem div_mod_block (blk c loc : ℕ) (hloc : loc < blk) :
    (c * blk + loc) / blk = c ∧ (c * blk + loc) % blk = loc := by
  have hpos : 0 < blk := by omega
  refine ⟨?_, ?_⟩
  · rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hloc, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hloc]

theorem treeNegEmb_hom {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length)
    {j k : Fin 13} (hadj : (negPath cls[c].negCode).Adj j k) :
    (threeSATTree n cls).struct.interp 0 ![treeNegEmb cls c j, treeNegEmb cls c k] = .one := by
  have hblk : 12 < treeBlockSize n := by dsimp [treeBlockSize]; omega
  rw [negPath, ← srpAdjNat_iff] at hadj
  simp only [srpAdjNat, decide_eq_true_eq] at hadj
  dsimp [threeSATTree]
  apply ite_eq_left
  rcases hadj with ⟨hjk, hjne⟩ | ⟨hjk, hkr⟩
  · refine Or.inl ?_
    have hk_pos : k.1 ≠ 0 := by omega
    have hkv : (treeNegEmb cls c k).1 = 1 + c.1 * treeBlockSize n + (k.1 - 1) := by
      simp [treeNegEmb, hk_pos]
    have hdm := div_mod_block (treeBlockSize n) c.1 (k.1 - 1) (by omega)
    have hsub : 1 + c.1 * treeBlockSize n + (k.1 - 1) - 1 = c.1 * treeBlockSize n + (k.1 - 1) := by
      omega
    have hpd : treeParentDir n cls (1 + c.1 * treeBlockSize n + (k.1 - 1)) =
        if k.1 - 1 = 0 then (0, true)
        else (1 + c.1 * treeBlockSize n + (k.1 - 1) - 1,
          decide (k.1 - 1 ≠ cls[c].negCode.1 + 2)) := by
      dsimp only [treeParentDir]
      simp only [hsub, hdm.1, hdm.2, c.2, ↓reduceDIte]
      by_cases hk1 : k.1 - 1 = 0
      · simp [hk1]
      · have hknz : (k.1 - 1 == 0) = false := beq_false_of_ne hk1
        have hklt : k.1 - 1 < 12 := by omega
        simp [hk1, hknz, hklt]
    rw [hkv, hpd]
    by_cases hj0 : j.1 = 0
    · have hk1 : k.1 - 1 = 0 := by omega
      simp [treeNegEmb, hj0, hk1]
    · have hk1 : k.1 - 1 ≠ 0 := by omega
      simp only [treeNegEmb, hj0, hk1, ↓reduceIte, ne_eq, decide_eq_true_eq]
      omega
  · refine Or.inr ?_
    have hj_pos : j.1 ≠ 0 := by omega
    have hk_pos : k.1 ≠ 0 := by omega
    have hjv : (treeNegEmb cls c j).1 = 1 + c.1 * treeBlockSize n + (j.1 - 1) := by
      simp [treeNegEmb, hj_pos]
    have hkv : (treeNegEmb cls c k).1 = 1 + c.1 * treeBlockSize n + (k.1 - 1) := by
      simp [treeNegEmb, hk_pos]
    have hdm := div_mod_block (treeBlockSize n) c.1 (j.1 - 1) (by omega)
    have hsub : 1 + c.1 * treeBlockSize n + (j.1 - 1) - 1 = c.1 * treeBlockSize n + (j.1 - 1) := by
      omega
    have hjnz : (j.1 - 1 == 0) = false := beq_false_of_ne (by omega)
    have hjlt : j.1 - 1 < 12 := by omega
    have hcf : cls[c.1]'c.2 = cls[c] := rfl
    have hpd : treeParentDir n cls (1 + c.1 * treeBlockSize n + (j.1 - 1)) =
        (1 + c.1 * treeBlockSize n + (j.1 - 1) - 1, false) := by
      dsimp only [treeParentDir]
      simp only [hsub, hdm.1, hdm.2, hjnz, Bool.false_eq_true, ↓reduceIte, hjlt, c.2, ↓reduceDIte,
        hcf, Prod.mk.injEq, true_and, ne_eq, decide_eq_false_iff_not, not_not]
      omega
    refine ⟨by rw [hjv]; omega, ?_, by rw [hjv, hpd]⟩
    rw [hkv, hjv, hpd]; dsimp only; omega

private theorem threeSATTree_adj_of {n : ℕ} {cls : List (Clause3 n)}
    {x y : Fin (threeSATTree n cls).numVerts}
    (h : (0 < y.1 ∧ x.1 = (treeParentDir n cls y.1).1 ∧ (treeParentDir n cls y.1).2 = true) ∨
      (0 < x.1 ∧ y.1 = (treeParentDir n cls x.1).1 ∧ (treeParentDir n cls x.1).2 = false)) :
    (threeSATTree n cls).struct.interp 0 ![x, y] = .one :=
  ite_eq_left h

theorem treeJunc_arc {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) :
    (threeSATTree n cls).struct.interp 0 ![treeNegEmb cls c 12, treeJunc cls c] = .one := by
  have hdm := div_mod_block (treeBlockSize n) c.1 12 (by dsimp [treeBlockSize]; omega)
  have hpd : treeParentDir n cls (1 + c.1 * treeBlockSize n + 12) =
      (1 + c.1 * treeBlockSize n + 11, true) := by
    have hsub : 1 + c.1 * treeBlockSize n + 12 - 1 = c.1 * treeBlockSize n + 12 := by omega
    dsimp only [treeParentDir]
    simp only [hsub, hdm.1, hdm.2]
    simp; omega
  refine threeSATTree_adj_of (Or.inl ?_)
  have hjv : (treeJunc cls c).1 = 1 + c.1 * treeBlockSize n + 12 := rfl
  have hnv : (treeNegEmb cls c 12).1 = 1 + c.1 * treeBlockSize n + 11 := rfl
  rw [hjv, hnv, hpd]; exact ⟨by omega, rfl, rfl⟩

theorem treeVarEmb_hom {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) (s : Fin 3)
    {j k : Fin (n + 5)} (hadj : (varPath n (cls[c].varAt s)).Adj j k) :
    (threeSATTree n cls).struct.interp 0 ![treeVarEmb cls c s j, treeVarEmb cls c s k] = .one := by
  have hpd_var : ∀ p : ℕ, p < n + 4 →
      treeParentDir n cls (1 + c.1 * treeBlockSize n + 13 + s.1 * (n + 4) + p) =
        if p = 0 then (1 + c.1 * treeBlockSize n + 12, true)
        else (1 + c.1 * treeBlockSize n + 13 + s.1 * (n + 4) + p - 1,
          decide (p ≠ (cls[c].varAt s).1 + 2)) := by
    intro p hp
    let loc := 13 + s.1 * (n + 4) + p
    have hloc_lt : loc < treeBlockSize n := by
      have : s.1 * (n + 4) ≤ 2 * (n + 4) := Nat.mul_le_mul_right _ (by omega)
      dsimp [loc, treeBlockSize]; omega
    have hdm := div_mod_block (treeBlockSize n) c.1 loc hloc_lt
    have hdms := div_mod_block (n + 4) s.1 p hp
    have hsub : 1 + c.1 * treeBlockSize n + 13 + s.1 * (n + 4) + p - 1 =
        c.1 * treeBlockSize n + loc := by dsimp [loc]; omega
    have hrem : loc - 13 = s.1 * (n + 4) + p := by dsimp [loc]; omega
    have hnz : (loc == 0) = false := beq_false_of_ne (by dsimp [loc]; omega)
    have hn12 : ¬ loc < 12 := by dsimp [loc]; omega
    have hne12 : (loc == 12) = false := beq_false_of_ne (by dsimp [loc]; omega)
    have hcs : c.1 < cls.length ∧ s.1 < 3 := ⟨c.2, s.2⟩
    have hcf : cls[c.1]'c.2 = cls[c] := rfl
    dsimp only [treeParentDir]
    simp only [hsub, hdm.1, hdm.2, hnz, Bool.false_eq_true, ↓reduceIte, hn12, hne12, hrem,
      hdms.1, hdms.2]
    rw [dite_eq_left hcs, hcf]
    simp only [Fin.eta]
    by_cases hp0 : p = 0 <;> simp [hp0, beq_eq_decide]
  rw [varPath, ← srpAdjNat_iff] at hadj
  simp only [srpAdjNat, decide_eq_true_eq] at hadj
  refine threeSATTree_adj_of ?_
  rcases hadj with ⟨hjk, hjne⟩ | ⟨hjk, hkr⟩
  · refine Or.inl ?_
    have hk_pos : k.1 ≠ 0 := by omega
    have hkv : (treeVarEmb cls c s k).1 =
        1 + c.1 * treeBlockSize n + 13 + s.1 * (n + 4) + (k.1 - 1) := by
      simp [treeVarEmb, hk_pos]
    rw [hkv, hpd_var (k.1 - 1) (by omega)]
    by_cases hj0 : j.1 = 0
    · have hk1 : k.1 - 1 = 0 := by omega
      simp [treeVarEmb, treeJunc, hj0, hk1]
    · have hk1 : k.1 - 1 ≠ 0 := by omega
      have hcf : cls[c.1]'c.2 = cls[c] := rfl
      simp only [treeVarEmb, hj0, ↓reduceDIte, hk1, ↓reduceIte, ne_eq, decide_eq_true_eq]
      rw [hcf] at *; omega
  · refine Or.inr ?_
    have hj_pos : j.1 ≠ 0 := by omega
    have hk_pos : k.1 ≠ 0 := by omega
    have hjv : (treeVarEmb cls c s j).1 =
        1 + c.1 * treeBlockSize n + 13 + s.1 * (n + 4) + (j.1 - 1) := by
      simp [treeVarEmb, hj_pos]
    have hkv : (treeVarEmb cls c s k).1 =
        1 + c.1 * treeBlockSize n + 13 + s.1 * (n + 4) + (k.1 - 1) := by
      simp [treeVarEmb, hk_pos]
    have hj1 : j.1 - 1 ≠ 0 := by omega
    have hcf : cls[c.1]'c.2 = cls[c] := rfl
    refine ⟨by rw [hjv]; omega, ?_, ?_⟩
    · rw [hkv, hjv, hpd_var (j.1 - 1) (by omega), ite_eq_right hj1]; dsimp only; omega
    · rw [hjv, hpd_var (j.1 - 1) (by omega), ite_eq_right hj1]
      dsimp only
      rw [decide_eq_false_iff_not, not_not]
      rw [hcf] at *; omega

/-- Global algebraic height `hLevel : V(H) → ℤ` in `threeSATTarget n cls` (`r_H ↦ 0`, leaves `↦ n +
23`),
increasing by `+1` on every tree arc and by `0` on every consistency cross-arc
(`mpartition_arxiv.tex:1240-1241`). -/
@[expose] def targetLevel (n : ℕ) (cls : List (Clause3 n))
    (u : Fin (threeSATTarget n cls).numVerts) : ℤ :=
  if u.1 = 0 then 0
  else
    let blk := targetBlockSize n
    let sub := targetSubBlock n
    let c := (u.1 - 1) / blk
    let loc := (u.1 - 1) % blk
    if hc : c < cls.length then
      if h12 : loc < 12 then
        singleReversedLevel 12 (cls[c].negCode.1 + 2) ⟨loc + 1, by omega⟩
      else
        let rem := (loc - 12) % sub
        if rem = 0 then 11
        else
          let s := (rem - 1) / (n + 4)
          let p := (rem - 1) % (n + 4)
          if hs : s < 3 then
            11 + singleReversedLevel (n + 4) ((cls[c].varAt ⟨s, hs⟩).1 + 2)
              ⟨p + 1, by have : p < n + 4 := Nat.mod_lt _ (by omega); omega⟩
          else 11
    else 0

theorem treeParentDir_eq (n : ℕ) (cls : List (Clause3 n)) (u : ℕ) :
    treeParentDir n cls u =
      let blk := treeBlockSize n; let c := (u - 1) / blk; let loc := (u - 1) % blk
      let negR : ℕ := if hc : c < cls.length then cls[c].negCode.1 + 2 else 2
      if loc == 0 then (0, true) else if loc < 12 then (u - 1, decide (loc ≠ negR))
      else if loc == 12 then (u - 1, true)
      else let s := (loc - 13) / (n + 4); let p := (loc - 13) % (n + 4)
        let varR := if h : c < cls.length ∧ s < 3 then ((cls[c]'h.1).varAt ⟨s, h.2⟩).1 + 2 else 2
        if p == 0 then (1 + c * blk + 12, true) else (u - 1, decide (p ≠ varR)) := rfl
@[simp] theorem threeSATTree_numVerts (n : ℕ) (cls : List (Clause3 n)) :
    (threeSATTree n cls).numVerts = 1 + cls.length * treeBlockSize n := rfl
theorem threeSATTree_interp (n : ℕ) (cls : List (Clause3 n)) (r : Fin 1)
    (t : Fin 2 → Fin (threeSATTree n cls).numVerts) : (threeSATTree n cls).struct.interp r t =
      let py := treeParentDir n cls (t 1).1; let px := treeParentDir n cls (t 0).1
      if (0 < (t 1).1 ∧ (t 0).1 = py.1 ∧ py.2 = true) ∨
        (0 < (t 0).1 ∧ (t 1).1 = px.1 ∧ px.2 = false) then .one else .zero := rfl
theorem targetSubBlock_eq (n : ℕ) : targetSubBlock n = 1 + 3 * (n + 4) := rfl
theorem targetBlockSize_eq (n : ℕ) : targetBlockSize n = 12 + 7 * targetSubBlock n := rfl
theorem targetParentDir_eq (n : ℕ) (cls : List (Clause3 n)) (u : ℕ) :
    targetParentDir n cls u =
      let blk := targetBlockSize n; let sub := targetSubBlock n
      let c := (u - 1) / blk; let loc := (u - 1) % blk
      let negR : ℕ := if hc : c < cls.length then cls[c].negCode.1 + 2 else 2
      if loc == 0 then (0, true) else if loc < 12 then (u - 1, decide (loc ≠ negR))
      else let a := (loc - 12) / sub; let rem := (loc - 12) % sub
        if rem == 0 then (1 + c * blk + 11, true)
        else let s := (rem - 1) / (n + 4); let p := (rem - 1) % (n + 4)
          let varR := if h : c < cls.length ∧ s < 3 then ((cls[c]'h.1).varAt ⟨s, h.2⟩).1 + 2 else 2
          if p == 0 then (1 + c * blk + 12 + a * sub, true) else (u - 1, decide (p ≠ varR)) := rfl
theorem targetLeafInfo_eq (n : ℕ) (cls : List (Clause3 n)) (u : ℕ) : targetLeafInfo n cls u =
    if u = 0 then none else
      if hc : (u - 1) / targetBlockSize n < cls.length then
        if (u - 1) % targetBlockSize n < 12 then none else
          if ha : ((u - 1) % targetBlockSize n - 12) / targetSubBlock n < 7 then
            if ((u - 1) % targetBlockSize n - 12) % targetSubBlock n = 0 then none else
              if hs : (((u - 1) % targetBlockSize n - 12) % targetSubBlock n - 1) / (n + 4) < 3 then
                if (((u - 1) % targetBlockSize n - 12) % targetSubBlock n - 1) % (n + 4) = n + 3
                then some ((cls[(u - 1) / targetBlockSize n].varAt ⟨_, hs⟩).1,
                  boolTripleAt ((validTriples cls[(u - 1) / targetBlockSize n].forbid)[
                    ((u - 1) % targetBlockSize n - 12) / targetSubBlock n]'(
                    (length_validTriples _).symm ▸ ha)) ⟨_, hs⟩)
                else none
              else none
          else none
      else none := rfl
theorem targetTreeAdj_eq (n : ℕ) (cls : List (Clause3 n)) (x y : ℕ) : targetTreeAdj n cls x y ↔
    (0 < y ∧ x = (targetParentDir n cls y).1 ∧ (targetParentDir n cls y).2 = true) ∨
    (0 < x ∧ y = (targetParentDir n cls x).1 ∧ (targetParentDir n cls x).2 = false) := Iff.rfl
theorem targetCrossAdj_eq (n : ℕ) (cls : List (Clause3 n)) (x y : ℕ) : targetCrossAdj n cls x y ↔
    match targetLeafInfo n cls x, targetLeafInfo n cls y with
    | some (vx, true), some (vy, false) => vx = vy | _, _ => False := Iff.rfl
@[simp] theorem threeSATTarget_numVerts (n : ℕ) (cls : List (Clause3 n)) :
    (threeSATTarget n cls).numVerts = 1 + cls.length * targetBlockSize n := rfl
theorem threeSATTarget_interp (n : ℕ) (cls : List (Clause3 n)) (r : Fin 1)
    (t : Fin 2 → Fin (threeSATTarget n cls).numVerts) : (threeSATTarget n cls).struct.interp r t =
      let py := targetParentDir n cls (t 1).1; let px := targetParentDir n cls (t 0).1
      if decide ((0 < (t 1).1 ∧ (t 0).1 = py.1 ∧ py.2 = true) ∨
          (0 < (t 0).1 ∧ (t 1).1 = px.1 ∧ px.2 = false)) ||
        (match targetLeafInfo n cls (t 0).1, targetLeafInfo n cls (t 1).1 with
          | some (vx, true), some (vy, false) => vx == vy | _, _ => false) then .one else .zero :=
  rfl
@[simp] theorem treeJunc_val {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) :
    (treeJunc cls c).1 = 1 + c.1 * treeBlockSize n + 12 := rfl
theorem treeVarEmb_val {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) (s : Fin 3)
    (k : Fin (n + 5)) : (treeVarEmb cls c s k).1 =
      if k.1 = 0 then 1 + c.1 * treeBlockSize n + 12
      else 1 + c.1 * treeBlockSize n + 13 + s.1 * (n + 4) + (k.1 - 1) := by
  by_cases hk : k.1 = 0 <;> simp [treeVarEmb, hk]
theorem targetNegEmb_val {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) (k : Fin 13) :
    (targetNegEmb cls c k).1 = if k.1 = 0 then 0 else 1 + c.1 * targetBlockSize n + (k.1 - 1) := by
  by_cases hk : k.1 = 0 <;> simp [targetNegEmb, hk]
@[simp] theorem targetJunc_val {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) (a : Fin 7) :
    (targetJunc cls c a).1 = 1 + c.1 * targetBlockSize n + 12 + a.1 * targetSubBlock n := rfl
theorem targetVarEmb_val {n : ℕ} (cls : List (Clause3 n)) (c : Fin cls.length) (a : Fin 7)
    (s : Fin 3) (k : Fin (n + 5)) : (targetVarEmb cls c a s k).1 =
      if k.1 = 0 then 1 + c.1 * targetBlockSize n + 12 + a.1 * targetSubBlock n
      else 1 + c.1 * targetBlockSize n + 12 + a.1 * targetSubBlock n + 1 + s.1 * (n + 4) +
        (k.1 - 1) := by by_cases hk : k.1 = 0 <;> simp [targetVarEmb, hk]
theorem targetLevel_eq (n : ℕ) (cls : List (Clause3 n))
    (u : Fin (threeSATTarget n cls).numVerts) : targetLevel n cls u = if u.1 = 0 then 0 else
      if hc : (u.1 - 1) / targetBlockSize n < cls.length then
        if h12 : (u.1 - 1) % targetBlockSize n < 12 then
          singleReversedLevel 12 (cls[(u.1 - 1) / targetBlockSize n].negCode.1 + 2)
            ⟨(u.1 - 1) % targetBlockSize n + 1, Nat.succ_lt_succ h12⟩
        else if ((u.1 - 1) % targetBlockSize n - 12) % targetSubBlock n = 0 then 11
          else if hs : (((u.1 - 1) % targetBlockSize n - 12) % targetSubBlock n - 1) /
              (n + 4) < 3 then
            11 + singleReversedLevel (n + 4)
              ((cls[(u.1 - 1) / targetBlockSize n].varAt ⟨_, hs⟩).1 + 2)
              ⟨(((u.1 - 1) % targetBlockSize n - 12) % targetSubBlock n - 1) % (n + 4) + 1,
                Nat.succ_lt_succ (Nat.mod_lt _ (Nat.zero_lt_succ _))⟩
          else 11
      else 0 := rfl

end Papers.arxiv_2107_13809
