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

public import Papers.arxiv_2101_01945.GraphKernels

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CSR Block Correspondence & Canonical Alphabet Extension Helpers

Reusable proof infrastructure for Word-RAM graph-database reductions (Sections 5–7):
- `encodeAdjGraph_read_block` and `csrLists_eq_of_blocks`: exact pointwise correspondence between
  a CSR array `(off, dst)` and `encodeAdjGraph G`.
- `extSymEmbed` and `extSymHash`: canonical embedding `Sym ↪ Option Sym` and fresh delimiter `#`
  preserving every `Fintype.equivFin` symbol code and placing `#` at slot `|Σ|`.
- `RE.mapSym` and `RE.toPrefixTokens_wrapHash`: symbol renaming for regular expressions and exact
  prefix-token formula for `# q #`.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Exact Pointwise CSR Block Correspondence -/

private theorem scanl_length_add_getElem (l : List (List ℕ)) (init : ℕ) (i : ℕ)
    (hi : i < l.length) :
    (l.scanl (fun acc x ↦ acc + x.length) init)[i + 1]'(by simp; omega) =
      (l.scanl (fun acc x ↦ acc + x.length) init)[i]'(by simp; omega) + l[i].length := by
  induction l generalizing init i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.scanl_cons, List.getElem_cons_succ]
      exact ih (init + hd.length) i' (by simpa using hi)

private theorem scanl_length_ge (xs : List (List ℕ)) (a j : ℕ) (hj : j ≤ xs.length) :
    a ≤ (xs.scanl (fun acc x ↦ acc + x.length) a)[j]'(by simp; omega) := by
  induction xs generalizing a j with
  | nil => simp only [List.length_nil] at hj; simp [show j = 0 by omega]
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.scanl_cons, List.getElem_cons_succ]
      exact (Nat.le_add_right a x.length).trans (ih (a + x.length) j' (by simpa using hj))

private theorem flatten_getElem_of_scanl (l : List (List ℕ)) (init : ℕ) (i : ℕ)
    (hi : i < l.length) (k : ℕ) (hk : k < l[i].length) :
    let off := (l.scanl (fun acc x ↦ acc + x.length) init)[i]'(by simp; omega)
    init ≤ off ∧
    off - init + k < l.flatten.length ∧
    l.flatten.getD (off - init + k) 0 = l[i][k] := by
  induction l generalizing init i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.scanl_cons, List.getElem_cons_zero, Nat.sub_self, Nat.zero_add,
        List.flatten_cons, List.length_append] at hk ⊢
      have hlt : k < hd.length + tl.flatten.length := by omega
      refine ⟨le_rfl, hlt, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt)]
      simp [List.getElem_append_left hk]
    | succ i' =>
      have hi' : i' < tl.length := by simpa using hi
      have hrec := ih (init + hd.length) i' hi' (by simpa using hk)
      rcases hrec with ⟨hle, hlt, hget⟩
      simp only [List.scanl_cons, List.getElem_cons_succ, List.flatten_cons, List.length_append]
      have hsub : (tl.scanl (fun acc x ↦ acc + x.length) (init + hd.length))[i']'(by simp; omega) -
            init + k =
          hd.length +
            ((tl.scanl (fun acc x ↦ acc + x.length) (init + hd.length))[i']'(by simp; omega) -
              (init + hd.length) + k) := by omega
      have hlt_tot : (tl.scanl (fun acc x ↦ acc + x.length)
          (init + hd.length))[i']'(by simp; omega) - init + k <
          hd.length + tl.flatten.length := by omega
      refine ⟨by omega, hlt_tot, ?_⟩
      rw [hsub, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [List.length_append]; omega)]
      simp only [Option.getD_some, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hget
      simpa using hget

private theorem flatMap_finRange_getElem {N K : ℕ} (f : Fin N → Fin K → List ℕ)
    (u : Fin N) (c : Fin K) :
    let lists : List (List ℕ) :=
      (List.finRange N).flatMap fun u' ↦ (List.finRange K).map fun c' ↦ f u' c'
    lists.length = N * K ∧
    lists[u.val * K + c.val]'(by
      have hL : lists.length = N * K := by simp [lists, List.length_flatMap]
      rw [hL]
      calc u.val * K + c.val < u.val * K + K := by omega
        _ = (u.val + 1) * K := by ring
        _ ≤ N * K := Nat.mul_le_mul_right K u.isLt) = f u c := by
  intro lists
  have hL : lists.length = N * K := by simp [lists, List.length_flatMap]
  refine ⟨hL, ?_⟩
  have hflat : ∀ (us : List (Fin N)) (g : Fin N → List (List ℕ))
      (hglen : ∀ x, (g x).length = K) (i j : ℕ) (hi : i < us.length) (hj : j < K),
      (us.flatMap g)[i * K + j]'(by
        have h1 : (us.flatMap g).length = us.length * K := by simp [List.length_flatMap, hglen]
        rw [h1]
        calc i * K + j < i * K + K := by omega
          _ = (i + 1) * K := by ring
          _ ≤ us.length * K := Nat.mul_le_mul_right K hi) =
      (g us[i])[j]'(by rw [hglen]; exact hj) := by
    intro us g hglen
    induction us with
    | nil => intro _ _ hi; simp at hi
    | cons hd tl ih =>
      intro i j hi hj
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hglen]; exact hj)]
      | succ i' =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hge : (g hd).length ≤ (i' + 1) * K + j := by
          rw [hglen]
          calc K ≤ 1 * K := by omega
            _ ≤ (i' + 1) * K := Nat.mul_le_mul_right K (by omega)
            _ ≤ (i' + 1) * K + j := Nat.le_add_right _ _
        rw [List.getElem_append_right hge]
        have hsub : (i' + 1) * K + j - (g hd).length = i' * K + j := by
          rw [hglen]; ring_nf; omega
        simp only [hsub]
        exact ih i' j (by simpa using hi) hj
  have h1 := hflat (List.finRange N) (fun u' ↦ (List.finRange K).map fun c' ↦ f u' c')
    (fun _ ↦ by simp) u.val c.val (by simp) c.isLt
  simpa [lists] using h1

/-- Exact block-wise read specification of `encodeAdjGraph G`: relates every `(u, c)` CSR slice
pointwise to `(G.adj u (optionCode.symm c)).map Fin.val`. -/
theorem encodeAdjGraph_read_block {Sym : Type*} [Fintype Sym] (G : AdjSigmaGraph Sym)
    (u : Fin G.numVerts) (c : Fin (Fintype.card Sym + 1)) :
    let inp := encodeAdjGraph G
    let K := Fintype.card Sym + 1
    let lst := (G.adj u (optionCode.symm c)).map Fin.val
    inp.read 1 (u.val * K + c.val + 1) = inp.read 1 (u.val * K + c.val) + lst.length ∧
    ∀ k (hk : k < lst.length),
      inp.read 2 (inp.read 1 (u.val * K + c.val) + k) = lst[k] := by
  let K := Fintype.card Sym + 1
  set lists : List (List ℕ) :=
    (List.finRange G.numVerts).flatMap fun u' ↦
      (List.finRange K).map fun c' ↦
        (G.adj u' (optionCode.symm c')).map Fin.val
  have hfg := flatMap_finRange_getElem
    (fun (u' : Fin G.numVerts) (c' : Fin K) ↦ (G.adj u' (optionCode.symm c')).map Fin.val) u c
  have hlen : lists.length = G.numVerts * K := hfg.1
  have hidx_lt : u.val * K + c.val < lists.length := by
    rw [hlen]
    calc u.val * K + c.val < u.val * K + K := by omega
      _ = (u.val + 1) * K := by ring
      _ ≤ G.numVerts * K := Nat.mul_le_mul_right K u.isLt
  have hget : lists[u.val * K + c.val]'hidx_lt =
      (G.adj u (optionCode.symm c)).map Fin.val := hfg.2
  have hscan := scanl_length_add_getElem lists 0 (u.val * K + c.val) hidx_lt
  have hoffs_len : (lists.scanl (fun acc x ↦ acc + x.length) 0).length = lists.length + 1 := by
    simp
  have hread1 : ∀ j (hj : j < lists.length + 1),
      (encodeAdjGraph G).read 1 j =
        (lists.scanl (fun acc x ↦ acc + x.length) 0)[j]'(by rw [hoffs_len]; exact hj) := by
    intro j hj
    have hj' : j < (lists.scanl (fun acc x ↦ acc + x.length) 0).length := by
      rw [hoffs_len]; exact hj
    simp only [RAMInput.read_eq, encodeAdjGraph_eq, csrLists_eq, show (1 : ℕ) < 3 by omega,
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, true_and]
    have hcond : j < ((List.finRange G.numVerts |>.flatMap fun u ↦
        List.finRange (Fintype.card Sym + 1) |>.map fun c ↦
          (G.adj u (optionCode.symm c)).map Fin.val).scanl (fun acc l ↦ acc + l.length) 0).length :=
      hj'
    simp only [hcond, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hj']
    rfl
  constructor
  · rw [hread1 (u.val * K + c.val + 1) (by omega), hread1 (u.val * K + c.val) (by omega),
      hscan, hget]
  · intro k hk
    rw [hread1 (u.val * K + c.val) (by omega)]
    have hfl := flatten_getElem_of_scanl lists 0 (u.val * K + c.val) hidx_lt k (by rwa [hget])
    rcases hfl with ⟨_, hlt, heq⟩
    simp only [Nat.sub_zero] at hlt heq
    simp only [RAMInput.read_eq, encodeAdjGraph_eq, csrLists_eq, show (2 : ℕ) < 3 by omega,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, true_and]
    have hcond : (lists.scanl (fun acc x ↦ acc + x.length) 0)[u.val * K + c.val] + k <
        lists.flatten.length := hlt
    dsimp only [lists, K] at hcond ⊢
    simp only [hcond, ↓reduceIte]
    exact heq.trans (by simp [hget])

/-- Pointwise uniqueness of CSR arrays: if `(off, dst)` starts at `off 0 = 0` and advances by each
canonical `(u, c)` adjacency list of `G` in order, then `off` and `dst` agree pointwise with
`encodeAdjGraph G` on all in-bounds indices. -/
theorem csrLists_eq_of_blocks {Sym : Type*} [Fintype Sym] [DecidableEq Sym] (G : AdjSigmaGraph Sym)
    (off dst : ℕ → ℕ)
    (h0 : off 0 = 0)
    (hstep : ∀ (u : Fin G.numVerts) (c : Fin (Fintype.card Sym + 1)),
      let K := Fintype.card Sym + 1
      let lst := (G.adj u (optionCode.symm c)).map Fin.val
      off (u.val * K + c.val + 1) = off (u.val * K + c.val) + lst.length ∧
      ∀ k (hk : k < lst.length), dst (off (u.val * K + c.val) + k) = lst[k]) :
    let inp := encodeAdjGraph G
    let K := Fintype.card Sym + 1
    let M := G.toSigmaGraph.edges.card
    (∀ i ≤ G.numVerts * K, off i = inp.read 1 i) ∧
    (∀ p < M, dst p = inp.read 2 p) := by
  set inp := encodeAdjGraph G
  set K := Fintype.card Sym + 1
  set M := G.toSigmaGraph.edges.card
  have hK_pos : 0 < K := by omega
  have hspec := encodeAdjGraph_spec G
  have hoff_eq : ∀ i ≤ G.numVerts * K, off i = inp.read 1 i := by
    intro i hi
    induction i with
    | zero => exact h0.trans hspec.2.2.2.2.2.2.1.symm
    | succ i ih =>
      have hi_lt : i < G.numVerts * K := by omega
      let u : Fin G.numVerts := ⟨i / K, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)⟩
      let c : Fin K := ⟨i % K, Nat.mod_lt i hK_pos⟩
      have hi_eq : u.val * K + c.val = i := by
        dsimp only [u, c]; rw [Nat.mul_comm]; exact Nat.div_add_mod i K
      have hs1 := (hstep u c).1
      have hs2 := (encodeAdjGraph_read_block G u c).1
      rw [hi_eq] at hs1 hs2
      rw [hs1, hs2, ih (by omega)]
  refine ⟨hoff_eq, fun p hp ↦ ?_⟩
  have hfind : ∀ n ≤ G.numVerts * K, p < inp.read 1 n →
      ∃ idx < n, inp.read 1 idx ≤ p ∧ p < inp.read 1 (idx + 1) := by
    intro n
    induction n with
    | zero => intro _ hlt; rw [hspec.2.2.2.2.2.2.1] at hlt; omega
    | succ n ih =>
      intro hn hlt
      by_cases hle : inp.read 1 n ≤ p
      · exact ⟨n, by omega, hle, hlt⟩
      · obtain ⟨idx, hidx, h1, h2⟩ := ih (by omega) (by omega)
        exact ⟨idx, by omega, h1, h2⟩
  have hp' : p < inp.read 1 (G.numVerts * K) := by rw [hspec.2.2.2.2.2.2.2.1]; exact hp
  obtain ⟨idx, hidx_lt, hp1, hp2⟩ := hfind (G.numVerts * K) le_rfl hp'
  let u : Fin G.numVerts := ⟨idx / K, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx_lt)⟩
  let c : Fin K := ⟨idx % K, Nat.mod_lt idx hK_pos⟩
  have hidx_eq : u.val * K + c.val = idx := by
    dsimp only [u, c]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx K
  have hblk := encodeAdjGraph_read_block G u c
  have hst := hstep u c
  dsimp only at hblk hst
  rw [hidx_eq] at hblk hst
  have hblk1 : inp.read 1 (idx + 1) =
      inp.read 1 idx + ((G.adj u (optionCode.symm c)).map Fin.val).length := hblk.1
  set k := p - inp.read 1 idx
  have hk_lt : k < ((G.adj u (optionCode.symm c)).map Fin.val).length := by omega
  have hp_eq : inp.read 1 idx + k = p := by omega
  have hoff_idx : off idx = inp.read 1 idx := hoff_eq idx (by omega)
  have hdst1 := hst.2 k hk_lt
  have hdst2 := hblk.2 k hk_lt
  rw [hoff_idx, hp_eq] at hdst1
  rw [hp_eq] at hdst2
  exact hdst1.trans hdst2.symm

/-! ### 2. Canonical Alphabet Extension `Sym ↪ Option Sym` with Delimiter `#` -/

/-- Canonical embedding `Sym ↪ Option Sym` preserving every `Fintype.equivFin` symbol code. -/
@[expose] noncomputable def extSymEmbed (Sym : Type*) [Fintype Sym] : Sym ↪ Option Sym where
  toFun a := (Fintype.equivFin (Option Sym)).symm
    ⟨(Fintype.equivFin Sym a).val, by rw [Fintype.card_option]; omega⟩
  inj' a b h := by
    have h1 := congrArg (Fintype.equivFin (Option Sym)) h
    simp only [Equiv.apply_symm_apply, Fin.mk.injEq] at h1
    exact (Fintype.equivFin Sym).injective (Fin.ext h1)

/-- Fresh delimiter symbol `# ∈ Option Sym` placed at `Fintype.equivFin` slot `|Σ|`. -/
@[expose] noncomputable def extSymHash (Sym : Type*) [Fintype Sym] : Option Sym :=
  (Fintype.equivFin (Option Sym)).symm ⟨Fintype.card Sym, by rw [Fintype.card_option]; omega⟩

@[simp]
theorem equivFin_extSymEmbed {Sym : Type*} [Fintype Sym] (a : Sym) :
    (Fintype.equivFin (Option Sym) (extSymEmbed Sym a)).val = (Fintype.equivFin Sym a).val := by
  change ((Fintype.equivFin (Option Sym)) ((Fintype.equivFin (Option Sym)).symm
    ⟨(Fintype.equivFin Sym a).val, _⟩)).val = (Fintype.equivFin Sym a).val
  simp

@[simp]
theorem equivFin_extSymHash {Sym : Type*} [Fintype Sym] :
    (Fintype.equivFin (Option Sym) (extSymHash Sym)).val = Fintype.card Sym := by
  simp only [extSymHash, Equiv.apply_symm_apply]

theorem extSymEmbed_ne_hash {Sym : Type*} [Fintype Sym] (a : Sym) :
    extSymEmbed Sym a ≠ extSymHash Sym := by
  intro h
  have h1 := congrArg (fun x ↦ (Fintype.equivFin (Option Sym) x).val) h
  simp only [equivFin_extSymEmbed, equivFin_extSymHash] at h1
  exact absurd h1 (Nat.ne_of_lt (Fintype.equivFin Sym a).isLt)

theorem extSymHash_ne_embed {Sym : Type*} [Fintype Sym] (a : Sym) :
    extSymHash Sym ≠ extSymEmbed Sym a :=
  (extSymEmbed_ne_hash a).symm

/-- Every `x : Option Sym` is either `extSymHash Sym` or `extSymEmbed Sym a` for a unique `a`. -/
theorem option_eq_hash_or_embed {Sym : Type*} [Fintype Sym] (x : Option Sym) :
    x = extSymHash Sym ∨ ∃ a : Sym, x = extSymEmbed Sym a := by
  set idx := (Fintype.equivFin (Option Sym) x).val
  have hlt : idx < Fintype.card Sym + 1 := by
    have h1 := (Fintype.equivFin (Option Sym) x).isLt
    have h2 : Fintype.card (Option Sym) = Fintype.card Sym + 1 := Fintype.card_option
    omega
  by_cases heq : idx = Fintype.card Sym
  · left
    apply (Fintype.equivFin (Option Sym)).injective
    apply Fin.ext
    simp [idx, heq]
  · right
    refine ⟨(Fintype.equivFin Sym).symm ⟨idx, by omega⟩, ?_⟩
    apply (Fintype.equivFin (Option Sym)).injective
    apply Fin.ext
    simp [idx]

theorem optionCode_symm_ext_lt {Sym : Type*} [Fintype Sym]
    (c : Fin (Fintype.card (Option Sym) + 1)) (hc : c.val < Fintype.card Sym + 1) :
    (optionCode (Sym := Option Sym)).symm c =
      ((optionCode (Sym := Sym)).symm ⟨c.val, hc⟩).map (extSymEmbed Sym) := by
  apply (optionCode (Sym := Option Sym)).injective
  rw [Equiv.apply_symm_apply]
  cases h : (optionCode (Sym := Sym)).symm ⟨c.val, hc⟩ with
  | none =>
    have hc0 : c.val = 0 := by
      have := congrArg (fun x ↦ (optionCode (Sym := Sym) x).val) h
      simpa [optionCode_eq] using this
    apply Fin.ext; simp [hc0]
  | some a =>
    have hca : c.val = (Fintype.equivFin Sym a).val + 1 := by
      have := congrArg (fun x ↦ (optionCode (Sym := Sym) x).val) h
      simpa [optionCode_eq] using this
    apply Fin.ext; simp [hca]

theorem optionCode_symm_ext_hash {Sym : Type*} [Fintype Sym] :
    (optionCode (Sym := Option Sym)).symm
      ⟨Fintype.card Sym + 1, by rw [Fintype.card_option]; omega⟩ =
      some (extSymHash Sym) := by
  apply (optionCode (Sym := Option Sym)).injective
  apply Fin.ext
  simp

/-! ### 3. Symbol Renaming on Regular Expressions (`RE.mapSym`) -/

/-- Rename alphabet symbols in a regular expression `α : RE Sym` along `f : Sym → Sym'`. -/
@[expose] def RE.mapSym {Sym Sym' : Type*} (f : Sym → Sym') : RE Sym → RE Sym'
  | .atom x => .atom (x.map f)
  | .concat α β => .concat (α.mapSym f) (β.mapSym f)
  | .alt α β => .alt (α.mapSym f) (β.mapSym f)
  | .plus α => .plus (α.mapSym f)

@[simp]
theorem RE.size_mapSym {Sym Sym' : Type*} (f : Sym → Sym') (α : RE Sym) :
    (α.mapSym f).size = α.size := by
  induction α with
  | atom x => cases x <;> rfl
  | concat _ _ ih₁ ih₂ => simp [RE.mapSym, ih₁, ih₂]
  | alt _ _ ih₁ ih₂ => simp [RE.mapSym, ih₁, ih₂]
  | plus _ ih => simp [RE.mapSym, ih]

@[simp]
theorem RE.nodeCount_mapSym {Sym Sym' : Type*} (f : Sym → Sym') (α : RE Sym) :
    (α.mapSym f).nodeCount = α.nodeCount := by
  induction α with
  | atom x => cases x <;> rfl
  | concat _ _ ih₁ ih₂ => simp [RE.mapSym, ih₁, ih₂]
  | alt _ _ ih₁ ih₂ => simp [RE.mapSym, ih₁, ih₂]
  | plus _ ih => simp [RE.mapSym, ih]

theorem RE.mem_lang_mapSym_iff {Sym Sym' : Type*} (f : Sym → Sym') (α : RE Sym)
    (w : List Sym') :
    w ∈ (α.mapSym f).lang ↔ ∃ u ∈ α.lang, w = u.map f := by
  induction α generalizing w with
  | atom x =>
    cases x with
    | none =>
      simp only [RE.mapSym, Option.map_none, RE.lang_atom_none,
        Language.mem_one]
      constructor
      · rintro rfl; exact ⟨[], rfl, rfl⟩
      · rintro ⟨u, rfl, rfl⟩; rfl
    | some a =>
      simp only [RE.mapSym, Option.map_some, RE.lang_atom_some]
      constructor
      · intro h
        have hw : w = [f a] := h
        exact ⟨[a], rfl, hw⟩
      · rintro ⟨u, hu, rfl⟩
        have hu' : u = [a] := hu
        subst hu'
        rfl
  | concat α β ih₁ ih₂ =>
    simp only [RE.mapSym, RE.lang_concat,
      Language.mem_mul]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      obtain ⟨u₁, hu₁, rfl⟩ := (ih₁ w₁).mp hw₁
      obtain ⟨u₂, hu₂, rfl⟩ := (ih₂ w₂).mp hw₂
      exact ⟨u₁ ++ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, List.map_append.symm⟩
    · rintro ⟨u, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨u₁.map f, (ih₁ _).mpr ⟨u₁, hu₁, rfl⟩, u₂.map f, (ih₂ _).mpr ⟨u₂, hu₂, rfl⟩,
        List.map_append.symm⟩
  | alt α β ih₁ ih₂ =>
    simp only [RE.mapSym, RE.lang_alt,
      Language.mem_add]
    constructor
    · rintro (h | h)
      · obtain ⟨u, hu, rfl⟩ := (ih₁ w).mp h; exact ⟨u, Or.inl hu, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := (ih₂ w).mp h; exact ⟨u, Or.inr hu, rfl⟩
    · rintro ⟨u, hu | hu, rfl⟩
      · exact Or.inl ((ih₁ _).mpr ⟨u, hu, rfl⟩)
      · exact Or.inr ((ih₂ _).mpr ⟨u, hu, rfl⟩)
  | plus α ih =>
    have hstar : ∀ v : List Sym',
        v ∈ KStar.kstar (α.mapSym f).lang ↔ ∃ u ∈ KStar.kstar α.lang, v = u.map f := by
      intro v
      simp only [Language.mem_kstar]
      constructor
      · rintro ⟨L, rfl, hL⟩
        have hex : ∀ x ∈ L, ∃ u ∈ α.lang, x = u.map f := fun x hx ↦ (ih x).mp (hL x hx)
        choose g hg using fun x : {x // x ∈ L} ↦ hex x.1 x.2
        refine ⟨(L.attach.map g).flatten, ?_, ?_⟩
        · exact ⟨L.attach.map g, rfl, fun y hy ↦ by
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact (hg x).1⟩
        · rw [List.map_flatten, List.map_map]
          congr 1
          calc L = L.attach.map Subtype.val := by simp
            _ = L.attach.map (List.map f ∘ g) :=
              List.map_congr_left fun x _ ↦ (hg x).2
      · rintro ⟨u, ⟨L, rfl, hL⟩, rfl⟩
        refine ⟨L.map (List.map f), ?_, ?_⟩
        · rw [List.map_flatten]
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact (ih _).mpr ⟨y, hL y hy, rfl⟩
    simp only [RE.mapSym,
      RE.lang_plus, Language.mem_mul]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      obtain ⟨u₁, hu₁, rfl⟩ := (ih w₁).mp hw₁
      obtain ⟨u₂, hu₂, rfl⟩ := (hstar w₂).mp hw₂
      exact ⟨u₁ ++ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, List.map_append.symm⟩
    · rintro ⟨u, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨u₁.map f, (ih _).mpr ⟨u₁, hu₁, rfl⟩, u₂.map f, (hstar _).mpr ⟨u₂, hu₂, rfl⟩,
        List.map_append.symm⟩

/-- Exact prefix-token translation of `q.mapSym (extSymEmbed Sym)`: every letter code `< K` is
preserved verbatim while operator codes `≥ K` shift by `+ 1`. -/
theorem RE.toPrefixTokens_mapSym_ext {Sym : Type*} [Fintype Sym] (q : RE Sym) :
    (q.mapSym (extSymEmbed Sym)).toPrefixTokens =
      q.toPrefixTokens.map (fun t ↦ if Fintype.card Sym + 1 ≤ t then t + 1 else t) := by
  set K := Fintype.card Sym + 1
  induction q with
  | atom x =>
    cases x with
    | none => simp [RE.mapSym]
    | some a =>
      have hlt : 1 + (Fintype.equivFin Sym a).val < K := by
        have := (Fintype.equivFin Sym a).isLt; omega
      simp [RE.mapSym, show ¬ K ≤ 1 + (Fintype.equivFin Sym a).val by omega]
  | plus α ih =>
    simp [RE.mapSym, ih, Fintype.card_option, K]
  | concat α β ih₁ ih₂ =>
    simp [RE.mapSym, ih₁, ih₂, Fintype.card_option, show K ≤ Fintype.card Sym + 2 by omega]
  | alt α β ih₁ ih₂ =>
    simp [RE.mapSym, ih₁, ih₂, Fintype.card_option, show K ≤ Fintype.card Sym + 3 by omega]

/-- Wrapped query `# q #` over `Option Sym` using `extSymEmbed` and `extSymHash`. -/
@[expose] noncomputable def wrapHashRE {Sym : Type*} [Fintype Sym] (q : RE Sym) :
    RE (Option Sym) :=
  .concat (.atom (some (extSymHash Sym)))
    (.concat (q.mapSym (extSymEmbed Sym)) (.atom (some (extSymHash Sym))))

theorem wrapHashRE_size {Sym : Type*} [Fintype Sym] (q : RE Sym) :
    (wrapHashRE q).size = q.size + 8 := by
  simp [wrapHashRE]; omega

theorem wrapHashRE_nodeCount {Sym : Type*} [Fintype Sym] (q : RE Sym) :
    (wrapHashRE q).nodeCount = q.nodeCount + 4 := by
  simp [wrapHashRE]; omega

theorem mem_wrapHashRE_lang_iff {Sym : Type*} [Fintype Sym] (q : RE Sym)
    (w : List (Option Sym)) :
    w ∈ (wrapHashRE q).lang ↔
      ∃ u ∈ q.lang, w = extSymHash Sym :: (u.map (extSymEmbed Sym) ++ [extSymHash Sym]) := by
  simp only [wrapHashRE, RE.lang_atom_some, RE.lang_concat,
    Language.mem_mul]
  constructor
  · rintro ⟨w₁, hw₁, w₂, ⟨w₃, hw₃, w₄, hw₄, rfl⟩, rfl⟩
    have hw₁' : w₁ = [extSymHash Sym] := hw₁
    have hw₄' : w₄ = [extSymHash Sym] := hw₄
    subst hw₁' hw₄'
    obtain ⟨u, hu, rfl⟩ := (RE.mem_lang_mapSym_iff (extSymEmbed Sym) q w₃).mp hw₃
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨[extSymHash Sym], rfl, u.map (extSymEmbed Sym) ++ [extSymHash Sym],
      ⟨u.map (extSymEmbed Sym), (RE.mem_lang_mapSym_iff _ _ _).mpr ⟨u, hu, rfl⟩,
        [extSymHash Sym], rfl, rfl⟩, rfl⟩

theorem wrapHashRE_toPrefixTokens {Sym : Type*} [Fintype Sym] (q : RE Sym) :
    let K := Fintype.card Sym + 1
    (wrapHashRE q).toPrefixTokens =
      [K + 2, K, K + 2] ++
        q.toPrefixTokens.map (fun t ↦ if K ≤ t then t + 1 else t) ++ [K] := by
  simp only [wrapHashRE, RE.toPrefixTokens_atom_some,
    RE.toPrefixTokens_concat,
    RE.toPrefixTokens_mapSym_ext, Fintype.card_option, equivFin_extSymHash]
  have h1 : 1 + Fintype.card Sym = Fintype.card Sym + 1 := by omega
  have h2 : Fintype.card Sym + 1 + 2 = Fintype.card Sym + 1 + 2 := rfl
  simp [h1]

end

end Papers.arxiv_2101_01945
