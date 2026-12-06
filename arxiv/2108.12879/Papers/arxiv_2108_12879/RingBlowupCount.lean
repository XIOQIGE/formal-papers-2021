module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12879.RingBlowupGeom

import Mathlib.Data.Fintype.Card

/-!
# Crossing Parity, Disjointness, and Exact `#PerfMatch` Preservation (Lemma 9)

This module verifies that every crossing triple of the chimney grid layout induces two same-parity
twin pairs of pairwise disjoint edges in `rbSubdivGraph A`, yielding exact `#PerfMatch`
preservation (`perfMatchSignedTable_ringBlowupTable`).
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph

/-! ### 4. Crossing-Triple Parity & Disjointness Verification -/

section CrossingVerification

/-- Helper: locate a consecutive pair `(a, b)` inside a list `l` at known offset. -/
private theorem getElem_append_of_eq {α : Type*} {l₁ l₂ : List α} {i : ℕ} (hi : i < l₂.length) :
    (l₁ ++ l₂)[l₁.length + i]'(by simp; omega) = l₂[i]'hi := by
  rw [List.getElem_append_right (by omega)]
  simp

private theorem getElem_flatMap_of_mem {α β : Type*} {l : List α} {f : α → List β}
    {idx : ℕ} (hidx : idx < l.length) :
    ∃ (off : ℕ) (hbound : off + (f (l[idx]'hidx)).length ≤ (l.flatMap f).length),
      (∀ (j : ℕ) (hj : j < (f (l[idx]'hidx)).length),
        (l.flatMap f)[off + j]'(by omega) = (f (l[idx]'hidx))[j]'hj) ∧
      ((∀ a ∈ l, Even (f a).length) → Even off) := by
  have hsplit : l = l.take idx ++ [l[idx]'hidx] ++ l.drop (idx + 1) := by
    have h1 := List.take_append_drop idx l
    have h2 : l.drop idx = l[idx]'hidx :: l.drop (idx + 1) := List.drop_eq_getElem_cons hidx
    rw [h2] at h1
    exact h1.symm.trans (by simp)
  let off := ((l.take idx).flatMap f).length
  have hflat : l.flatMap f = (l.take idx).flatMap f ++ f (l[idx]'hidx) ++
      (l.drop (idx + 1)).flatMap f := by
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  have hbound : off + (f (l[idx]'hidx)).length ≤ (l.flatMap f).length := by
    rw [hflat]; simp only [List.length_append, off]; omega
  refine ⟨off, hbound, fun j hj ↦ ?_, fun hev ↦ ?_⟩
  · have h1 : (l.flatMap f)[off + j]'(by omega) =
        ((l.take idx).flatMap f ++ f (l[idx]'hidx) ++ (l.drop (idx + 1)).flatMap f)[off + j]'(by
          simp only [List.length_append, off]; omega) := by congr 1
    rw [h1, List.getElem_append_left (by simp only [List.length_append, off]; omega),
      List.getElem_append_right (by omega)]
    simp [off]
  · dsimp only [off]
    rw [List.length_flatMap]
    have hsum : ∀ (xs : List α), (∀ a ∈ xs, Even (f a).length) →
        Even (xs.map fun a ↦ (f a).length).sum := by
      intro xs hxs
      induction xs with
      | nil => exact ⟨0, rfl⟩
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (hxs a (List.mem_cons_self ..)).add (ih fun x hx ↦ hxs x (List.mem_cons_of_mem a hx))
    exact hsum _ fun a ha ↦ hev a (List.mem_of_mem_take ha)

private theorem length_flatMap_pair {α : Type*} (K : ℕ) (h : ℕ → α × α) :
    ((List.range K).flatMap fun i ↦ [(h i).1, (h i).2]).length = 2 * K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih]
    simp; omega

private theorem getElem_flatMap_pair {α : Type*} (K : ℕ) (h : ℕ → α × α) (t : ℕ) (ht : t < K) :
    (((List.range K).flatMap fun i ↦ [(h i).1, (h i).2])[2 * t]'(by
      rw [length_flatMap_pair]; omega) = (h t).1) ∧
    (((List.range K).flatMap fun i ↦ [(h i).1, (h i).2])[2 * t + 1]'(by
      rw [length_flatMap_pair]; omega) = (h t).2) := by
  have htake : (List.range K).take t = List.range t := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    simp [List.getElem_range]
  have hsplit : (List.range K).flatMap (fun i ↦ [(h i).1, (h i).2]) =
      ((List.range t).flatMap fun i ↦ [(h i).1, (h i).2]) ++ [(h t).1, (h t).2] ++
      (((List.range K).drop (t + 1)).flatMap fun i ↦ [(h i).1, (h i).2]) := by
    have hr : List.range K = List.range t ++ [t] ++ (List.range K).drop (t + 1) := by
      have h1 := List.take_append_drop t (List.range K)
      have h2 : (List.range K).drop t =
          (List.range K)[t]'(by simp [ht]) :: (List.range K).drop (t + 1) :=
        List.drop_eq_getElem_cons (by simp [ht])
      rw [h2, List.getElem_range, htake] at h1
      exact h1.symm.trans (by simp [List.append_assoc])
    conv_lhs => rw [hr]
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  have hlen : ((List.range t).flatMap fun i ↦ [(h i).1, (h i).2]).length = 2 * t :=
    length_flatMap_pair t h
  constructor
  · have h1 := List.getElem_of_eq hsplit (i := 2 * t) (by rw [length_flatMap_pair]; omega)
    rw [h1, List.getElem_append_left (by simp [hlen]),
      List.getElem_append_right (by omega)]
    simp [hlen]
  · have h1 := List.getElem_of_eq hsplit (i := 2 * t + 1) (by rw [length_flatMap_pair]; omega)
    rw [h1, List.getElem_append_left (by simp [hlen]),
      List.getElem_append_right (by omega)]
    simp [hlen]

/-- Locate the 4 horizontal crossing edges of `(c, f, g)` inside `rbEdgeInternals n E g`:
all four have **EVEN** internal-list start index (so **ODD** `pathEdge` index!). -/
theorem locate_barCross_edges (A : UnweightedGraph) {c f g : ℕ}
    (hc_lt : c < 2 * (edgeListRaw A).length * A.length)
    (hc_act : rbIsActiveLeg (edgeListRaw A) c = true)
    (hf_mem : f ∈ rbLegChimneys (edgeListRaw A) c (c % (edgeListRaw A).length))
    (_hg_lt : g < (edgeListRaw A).length)
    (hfg : f < g)
    (hcL : rbColL (edgeListRaw A) g < c)
    (hcR : c ≤ rbColR (edgeListRaw A) g) :
    let E := edgeListRaw A
    let m := E.length
    let xb := rbXBase m c f
    let dg := rbDBar m g
    ∃ (off : ℕ) (_ : Even off) (hlt : off + 7 < (rbEdgeInternals A.length E g).length),
      (rbEdgeInternals A.length E g)[off]'(by omega) = ((xb - 4, dg), false) ∧
      (rbEdgeInternals A.length E g)[off + 1]'(by omega) = ((xb + 4, dg), false) ∧
      (rbEdgeInternals A.length E g)[off + 2]'(by omega) = ((xb + 12, dg), false) ∧
      (rbEdgeInternals A.length E g)[off + 3]'(by omega) = ((xb + 20, dg), false) ∧
      (rbEdgeInternals A.length E g)[off + 4]'(by omega) = ((xb + 28, dg), false) ∧
      (rbEdgeInternals A.length E g)[off + 5]'(by omega) = ((xb + 36, dg), false) ∧
      (rbEdgeInternals A.length E g)[off + 6]'(by omega) = ((xb + 44, dg), false) ∧
      (rbEdgeInternals A.length E g)[off + 7]'hlt = ((xb + 52, dg), false) := by
  intro E m xb dg
  let cols := (List.range (2 * m * A.length)).filter fun c' ↦
    decide (rbColL E g < c') && decide (c' ≤ rbColR E g) && rbIsActiveLeg E c'
  have hc_cols : c ∈ cols := by
    simp only [cols, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc_lt, ⟨hcL, hcR⟩, hc_act⟩
  obtain ⟨ic, hic, hic_eq⟩ := List.getElem_of_mem hc_cols
  have hcol_ev : ∀ c' ∈ cols, Even
      (((rbLegChimneys E c' (c' % m)).filter fun f' ↦ decide (f' < g)).flatMap
          (fun f' ↦ rbBarCrossBlock m c' f' g) ++
        if decide (c' < rbColR E g) && decide (g < c' % m)
        then rbBarDetourBlock m c' g else []).length := by
    intro c' _
    rw [List.length_append]
    refine Even.add ?_ ?_
    · rw [List.length_flatMap]
      have : ∀ (l : List ℕ), Even (l.map fun f' ↦ (rbBarCrossBlock m c' f' g).length).sum := by
        intro l; induction l with
        | nil => exact ⟨0, rfl⟩
        | cons _ _ ih =>
          simp only [List.map_cons, List.sum_cons, rbBarCrossBlock_length]
          exact Even.add ⟨4, rfl⟩ ih
      exact this _
    · split_ifs
      · rw [rbBarDetourBlock_length]; exact ⟨2 + 2 * (m - 1 - g), by omega⟩
      · exact ⟨0, rfl⟩
  let colFn : ℕ → List RBTag := fun c' ↦
    ((rbLegChimneys E c' (c' % m)).filter fun f' ↦ decide (f' < g)).flatMap
      (fun f' ↦ rbBarCrossBlock m c' f' g) ++
    if decide (c' < rbColR E g) && decide (g < c' % m) then rbBarDetourBlock m c' g else []
  obtain ⟨off1, hb1, hget1, hev1⟩ := getElem_flatMap_of_mem (l := cols) (f := colFn) hic
  have hev1' : Even off1 := hev1 hcol_ev
  let fs := (rbLegChimneys E c (c % m)).filter fun f' ↦ decide (f' < g)
  have hf_fs : f ∈ fs := by
    simp only [fs, List.mem_filter, decide_eq_true_eq]; exact ⟨hf_mem, hfg⟩
  obtain ⟨if_, hif, hif_eq⟩ := List.getElem_of_mem hf_fs
  obtain ⟨off2, hb2, hget2, hev2⟩ := getElem_flatMap_of_mem (l := fs)
    (f := fun f' ↦ rbBarCrossBlock m c f' g) hif
  have hev2' : Even off2 := hev2 (fun _ _ ↦ ⟨4, rfl⟩)
  let Llen := (rbLegUpPts E (rbColL E g) g).length
  have hLev : Even Llen := rbLegUpPts_length_even E (rbColL E g) g
  have hcol_eq : colFn (cols[ic]'hic) =
      (fs.flatMap fun f' ↦ rbBarCrossBlock m c f' g) ++
      if decide (c < rbColR E g) && decide (g < c % m) then rbBarDetourBlock m c g else [] := by
    simp only [colFn, hic_eq, fs]
  have hmid_eq : rbBarMidPts A.length E g = cols.flatMap colFn := rfl
  have hmid_len : off1 + off2 + 8 ≤ (rbBarMidPts A.length E g).length := by
    rw [hmid_eq]
    have hcr_le : (fs.flatMap fun f' ↦ rbBarCrossBlock m c f' g).length ≤
        (colFn (cols[ic]'hic)).length := by
      rw [hcol_eq, List.length_append]; omega
    have h8 : (rbBarCrossBlock m c (fs[if_]'hif) g).length = 8 := rfl
    omega
  have hstep : ∀ k (hk : k < 8),
      (rbEdgeInternals A.length E g)[Llen + off1 + off2 + k]'(by
        simp only [rbEdgeInternals_eq]; simp only [List.length_append]; omega) =
      (rbBarCrossBlock m c f g)[k]'hk := by
    intro k hk
    simp only [rbEdgeInternals_eq]
    rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
    have hidx1 : Llen + off1 + off2 + k = Llen + (off1 + (off2 + k)) := by omega
    simp only [hidx1]
    rw [List.getElem_append_right (by omega)]
    simp only [Llen, Nat.add_sub_cancel_left]
    have hj1 : off2 + k < (fs.flatMap fun f' ↦ rbBarCrossBlock m c f' g).length := by
      have h8 : (rbBarCrossBlock m c (fs[if_]'hif) g).length = 8 := rfl; omega
    have hj_col : off2 + k < (colFn (cols[ic]'hic)).length := by
      rw [hcol_eq, List.length_append]; omega
    have h1 := hget1 (off2 + k) hj_col
    rw [List.getElem_of_eq hmid_eq, h1]
    have h2 : (colFn (cols[ic]'hic))[off2 + k]'hj_col =
        (fs.flatMap fun f' ↦ rbBarCrossBlock m c f' g)[off2 + k]'hj1 := by
      have heq := List.getElem_of_eq hcol_eq (i := off2 + k) hj_col
      rw [heq, List.getElem_append_left hj1]
    rw [h2, hget2 k (by rw [rbBarCrossBlock_length]; exact hk)]
    exact List.getElem_of_eq (congrArg (fun x ↦ rbBarCrossBlock m c x g) hif_eq) _
  refine ⟨Llen + off1 + off2, (hLev.add hev1').add hev2',
    by simp only [rbEdgeInternals_eq]; simp only [List.length_append]; omega,
    hstep 0 (by omega), hstep 1 (by omega), hstep 2 (by omega), hstep 3 (by omega),
    hstep 4 (by omega), hstep 5 (by omega), hstep 6 (by omega), hstep 7 (by omega)⟩

/-- Locate the wire-0 and wire-2 vertical crossing edges of `(c, f, g)` inside
`rbEdgeInternals n E f`: both have **ODD** internal-list start index (so **EVEN** `pathEdge`
index!). -/
theorem locate_barDetour_edges (A : UnweightedGraph) {c f g : ℕ}
    (hc_lt : c < 2 * (edgeListRaw A).length * A.length)
    (hc_act : rbIsActiveLeg (edgeListRaw A) c = true)
    (hf_mem : f ∈ rbLegChimneys (edgeListRaw A) c (c % (edgeListRaw A).length))
    (hg_lt : g < (edgeListRaw A).length)
    (hfg : f < g) :
    let E := edgeListRaw A
    let m := E.length
    let xb := rbXBase m c f
    let dg := rbDBar m g
    (∃ (k0 : ℕ) (_ : Odd k0) (hlt : k0 + 1 < (rbEdgeInternals A.length E f).length),
      (rbEdgeInternals A.length E f)[k0]'(by omega) = ((xb, dg + 4), false) ∧
      (rbEdgeInternals A.length E f)[k0 + 1]'hlt = ((xb, dg - 4), false)) ∧
    (∃ (k2 : ℕ) (_ : Odd k2) (hlt : k2 + 1 < (rbEdgeInternals A.length E f).length),
      (rbEdgeInternals A.length E f)[k2]'(by omega) = ((xb + 32, dg - 4), false) ∧
      (rbEdgeInternals A.length E f)[k2 + 1]'hlt = ((xb + 32, dg + 4), false)) := by
  intro E m xb dg
  have hg_lt' : g < m := hg_lt
  have hf_spec := (mem_rbLegChimneys_iff E c (c % m) f).mp hf_mem
  have hfr' : f < c % m := hf_spec.1
  have hcLf : rbColL E f < c := hf_spec.2.1
  have hcRf : c < rbColR E f := hf_spec.2.2
  let cols := (List.range (2 * m * A.length)).filter fun c' ↦
    decide (rbColL E f < c') && decide (c' ≤ rbColR E f) && rbIsActiveLeg E c'
  have hc_cols : c ∈ cols := by
    simp only [cols, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc_lt, ⟨hcLf, hcRf.le⟩, hc_act⟩
  obtain ⟨ic, hic, hic_eq⟩ := List.getElem_of_mem hc_cols
  let colFn : ℕ → List RBTag := fun c' ↦
    ((rbLegChimneys E c' (c' % m)).filter fun f' ↦ decide (f' < f)).flatMap
      (fun f' ↦ rbBarCrossBlock m c' f' f) ++
    if decide (c' < rbColR E f) && decide (f < c' % m) then rbBarDetourBlock m c' f else []
  have hcol_ev : ∀ c' ∈ cols, Even (colFn c').length := by
    intro c' _
    dsimp only [colFn]
    rw [List.length_append]
    refine Even.add ?_ ?_
    · rw [List.length_flatMap]
      have : ∀ (l : List ℕ), Even (l.map fun f' ↦ (rbBarCrossBlock m c' f' f).length).sum := by
        intro l; induction l with
        | nil => exact ⟨0, rfl⟩
        | cons _ _ ih =>
          simp only [List.map_cons, List.sum_cons, rbBarCrossBlock_length]
          exact Even.add ⟨4, rfl⟩ ih
      exact this _
    · split_ifs
      · rw [rbBarDetourBlock_length]; exact ⟨2 + 2 * (m - 1 - f), by omega⟩
      · exact ⟨0, rfl⟩
  obtain ⟨off1, hb1, hget1, hev1⟩ := getElem_flatMap_of_mem (l := cols) (f := colFn) hic
  have hev1' : Even off1 := hev1 hcol_ev
  let crList := ((rbLegChimneys E c (c % m)).filter fun f' ↦ decide (f' < f)).flatMap
    fun f' ↦ rbBarCrossBlock m c f' f
  let crLen := crList.length
  have hcrEv : Even crLen := by
    dsimp only [crLen, crList]; rw [List.length_flatMap]
    have : ∀ (l : List ℕ), Even (l.map fun f' ↦ (rbBarCrossBlock m c f' f).length).sum := by
      intro l; induction l with
      | nil => exact ⟨0, rfl⟩
      | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, rbBarCrossBlock_length]
        exact Even.add ⟨4, rfl⟩ ih
    exact this _
  let Llen := (rbLegUpPts E (rbColL E f) f).length
  have hLev : Even Llen := rbLegUpPts_length_even E (rbColL E f) f
  have hcond : (decide (c < rbColR E f) && decide (f < c % m)) = true := by
    simp [hcRf, hfr']
  have hcol_eq : colFn (cols[ic]'hic) = crList ++ rbBarDetourBlock m c f := by
    simp only [colFn, hic_eq, hcond, ↓reduceIte, crList]
  have hmid_eq : rbBarMidPts A.length E f = cols.flatMap colFn := rfl
  have hdet_get : ∀ j (hj : j < (rbBarDetourBlock m c f).length),
      ∃ hlt : Llen + off1 + crLen + j < (rbEdgeInternals A.length E f).length,
        (rbEdgeInternals A.length E f)[Llen + off1 + crLen + j]'hlt =
        (rbBarDetourBlock m c f)[j]'hj := by
    intro j hj
    have hmid_lt : off1 + (crLen + j) < (rbBarMidPts A.length E f).length := by
      rw [hmid_eq]
      have hlen_c : (colFn (cols[ic]'hic)).length = crLen + (rbBarDetourBlock m c f).length := by
        rw [hcol_eq, List.length_append]
      omega
    have hei : rbEdgeInternals A.length E f =
        rbLegUpPts E (rbColL E f) f ++ rbBarMidPts A.length E f ++
        (rbLegUpPts E (rbColR E f) f).reverse := rfl
    have hlt : Llen + off1 + crLen + j < (rbEdgeInternals A.length E f).length := by
      rw [hei]; simp only [List.length_append]; omega
    refine ⟨hlt, ?_⟩
    rw [List.getElem_of_eq hei,
      List.getElem_append_left (by simp only [List.length_append]; omega)]
    have hidx : Llen + off1 + crLen + j = Llen + (off1 + (crLen + j)) := by omega
    simp only [hidx]
    rw [List.getElem_append_right (by omega)]
    simp only [Llen, Nat.add_sub_cancel_left]
    have hj_col : crLen + j < (colFn (cols[ic]'hic)).length := by
      rw [hcol_eq, List.length_append]; omega
    have h1 := hget1 (crLen + j) hj_col
    rw [List.getElem_of_eq hmid_eq, h1]
    have h2 := List.getElem_of_eq hcol_eq (i := crLen + j) hj_col
    rw [h2, List.getElem_append_right (by omega)]
    simp [crLen]
  have hbase_ev : Even (Llen + off1 + crLen) := (hLev.add hev1').add hcrEv
  have hdet_len := rbBarDetourBlock_length m c f
  let h0fn : ℕ → RBTag × RBTag := fun t ↦
    (((xb, rbDBar m (f + 1 + t) + 4), false), ((xb, rbDBar m (f + 1 + t) - 4), false))
  let h2fn : ℕ → RBTag × RBTag := fun t ↦
    (((xb + 32, rbDBar m (m - 1 - t) - 4), false), ((xb + 32, rbDBar m (m - 1 - t) + 4), false))
  have hdet_eq : rbBarDetourBlock m c f =
      [((xb, rbDBar m f), false)] ++
      ((List.range (m - 1 - f)).flatMap fun t ↦ [(h0fn t).1, (h0fn t).2]) ++
      [((xb + 8, 0), false), ((xb + 40, 0), false)] ++
      ((List.range (m - 1 - f)).flatMap fun t ↦ [(h2fn t).1, (h2fn t).2]) ++
      [((xb + 32, rbDBar m f), false)] := rfl
  have hlen0 : ((List.range (m - 1 - f)).flatMap fun t ↦ [(h0fn t).1, (h0fn t).2]).length =
      2 * (m - 1 - f) := length_flatMap_pair _ h0fn
  have hlen2 : ((List.range (m - 1 - f)).flatMap fun t ↦ [(h2fn t).1, (h2fn t).2]).length =
      2 * (m - 1 - f) := length_flatMap_pair _ h2fn
  constructor
  · let t0 := g - f - 1
    have ht0 : t0 < m - 1 - f := by omega
    let j0 := 1 + 2 * t0
    have hj0_lt : j0 + 1 < (rbBarDetourBlock m c f).length := by omega
    obtain ⟨hlt0, hget0⟩ := hdet_get j0 (by omega)
    obtain ⟨hlt0', hget0'⟩ := hdet_get (j0 + 1) hj0_lt
    have hstep0 : ∀ k (hk : k < 2 * (m - 1 - f)),
        (rbBarDetourBlock m c f)[1 + k]'(by omega) =
        ((List.range (m - 1 - f)).flatMap fun t ↦ [(h0fn t).1, (h0fn t).2])[k]'(by omega) := by
      intro k hk
      have heq := List.getElem_of_eq hdet_eq (i := 1 + k) (by omega)
      rw [heq,
        List.getElem_append_left (by
          simp only [List.length_append, List.length_cons, List.length_nil, hlen0, hlen2]; omega),
        List.getElem_append_left (by
          simp only [List.length_append, List.length_cons, List.length_nil, hlen0]; omega),
        List.getElem_append_left (by
          simp only [List.length_append, List.length_cons, List.length_nil, hlen0]; omega),
        List.getElem_append_right (by simp)]
      simp
    refine ⟨Llen + off1 + crLen + j0, ?_, by omega, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := hbase_ev; exact ⟨q + t0, by omega⟩
    · rw [hget0]
      have hs := hstep0 (2 * t0) (by omega)
      rw [hs, (getElem_flatMap_pair (m - 1 - f) h0fn t0 ht0).1]
      simp [h0fn, show f + 1 + t0 = g by omega, dg]
    · have hidx : Llen + off1 + crLen + j0 + 1 = Llen + off1 + crLen + (j0 + 1) := by omega
      simp only [hidx]
      rw [hget0']
      have hidx2 : j0 + 1 = 1 + (2 * t0 + 1) := by omega
      simp only [hidx2]
      rw [hstep0 (2 * t0 + 1) (by omega), (getElem_flatMap_pair (m - 1 - f) h0fn t0 ht0).2]
      simp [h0fn, show f + 1 + t0 = g by omega, dg]
  · let t2 := m - 1 - g
    have ht2 : t2 < m - 1 - f := by omega
    let j2 := 3 + 2 * (m - 1 - f) + 2 * t2
    have hj2_lt : j2 + 1 < (rbBarDetourBlock m c f).length := by omega
    obtain ⟨hlt2, hget2⟩ := hdet_get j2 (by omega)
    obtain ⟨hlt2', hget2'⟩ := hdet_get (j2 + 1) hj2_lt
    have hstep2 : ∀ k (hk : k < 2 * (m - 1 - f)),
        (rbBarDetourBlock m c f)[3 + 2 * (m - 1 - f) + k]'(by omega) =
        ((List.range (m - 1 - f)).flatMap fun t ↦ [(h2fn t).1, (h2fn t).2])[k]'(by omega) := by
      intro k hk
      have heq := List.getElem_of_eq hdet_eq (i := 3 + 2 * (m - 1 - f) + k) (by omega)
      have hlenP : ([((xb, rbDBar m f), false)] ++
          ((List.range (m - 1 - f)).flatMap fun t ↦ [(h0fn t).1, (h0fn t).2]) ++
          [((xb + 8, 0), false), ((xb + 40, 0), false)]).length = 3 + 2 * (m - 1 - f) := by
        simp only [List.length_append, List.length_cons, List.length_nil, hlen0]; omega
      rw [heq,
        List.getElem_append_left (by simp only [List.length_append, hlenP, hlen2]; omega),
        List.getElem_append_right (by omega)]
      simp only [hlenP, Nat.add_sub_cancel_left]
    refine ⟨Llen + off1 + crLen + j2, ?_, by omega, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := hbase_ev; exact ⟨q + 1 + (m - 1 - f) + t2, by omega⟩
    · rw [hget2]
      rw [hstep2 (2 * t2) (by omega), (getElem_flatMap_pair (m - 1 - f) h2fn t2 ht2).1]
      simp [h2fn, show m - 1 - t2 = g by omega, dg]
    · have hidx : Llen + off1 + crLen + j2 + 1 = Llen + off1 + crLen + (j2 + 1) := by omega
      simp only [hidx]
      rw [hget2']
      have hidx2 : j2 + 1 = 3 + 2 * (m - 1 - f) + (2 * t2 + 1) := by omega
      simp only [hidx2]
      rw [hstep2 (2 * t2 + 1) (by omega), (getElem_flatMap_pair (m - 1 - f) h2fn t2 ht2).2]
      simp [h2fn, show m - 1 - t2 = g by omega, dg]

/-- Locate the wire-1 and wire-3 vertical crossing edges of `(c, f, g)` inside
`rbEdgeInternals n E (c % m)`: both have **ODD** internal-list start index (so **EVEN**
`pathEdge` index!), whether `c` is the left leg or the reversed right leg of edge `c % m`. -/
theorem locate_legChimney_edges (A : UnweightedGraph) {c f g : ℕ}
    (hc_act : rbIsActiveLeg (edgeListRaw A) c = true)
    (hf_mem : f ∈ rbLegChimneys (edgeListRaw A) c (c % (edgeListRaw A).length))
    (hg_lt : g < (edgeListRaw A).length)
    (hfg : f < g) :
    let E := edgeListRaw A
    let m := E.length
    let r' := c % m
    let xb := rbXBase m c f
    let dg := rbDBar m g
    (∃ (k1 : ℕ) (_ : Odd k1) (hlt : k1 + 1 < (rbEdgeInternals A.length E r').length),
      ({(rbEdgeInternals A.length E r')[k1]'(by omega),
        (rbEdgeInternals A.length E r')[k1 + 1]'hlt} : Set RBTag) =
      {((xb + 16, dg - 4), false), ((xb + 16, dg + 4), false)}) ∧
    (∃ (k3 : ℕ) (_ : Odd k3) (hlt : k3 + 1 < (rbEdgeInternals A.length E r').length),
      ({(rbEdgeInternals A.length E r')[k3]'(by omega),
        (rbEdgeInternals A.length E r')[k3 + 1]'hlt} : Set RBTag) =
      {((xb + 48, dg - 4), false), ((xb + 48, dg + 4), false)}) := by
  intro E m r' xb dg
  have hg_lt' : g < m := hg_lt
  let cs := rbLegChimneys E c r'
  obtain ⟨if_, hif, hif_eq⟩ := List.getElem_of_mem hf_mem
  let blockFn : ℕ → List RBTag := fun i ↦
    let f' := cs.getD i 0
    let xPrev := if i == 0 then rbXStart m c else rbXBase m c (cs.getD (i - 1) 0) + 64
    rbLegChimneyBlock m c xPrev f'
  have hif_rng : if_ < (List.range cs.length).length := by rw [List.length_range]; exact hif
  obtain ⟨offB, hbB, hgetB, hevB⟩ := getElem_flatMap_of_mem (l := List.range cs.length)
    (f := blockFn) (idx := if_) hif_rng
  have hevB' : Even offB := hevB (fun _ _ ↦ rbLegChimneyBlock_length_even ..)
  have hif_range : (List.range cs.length)[if_]'hif_rng = if_ := List.getElem_range hif_rng
  have hf_getD : cs.getD if_ 0 = f := by rw [List.getD_eq_getElem _ _ hif, hif_eq]
  let xPrev := if if_ == 0 then rbXStart m c else rbXBase m c (cs.getD (if_ - 1) 0) + 64
  have hbf : blockFn ((List.range cs.length)[if_]'hif_rng) = rbLegChimneyBlock m c xPrev f := by
    simp only [blockFn, hif_range, hf_getD, xPrev]
  have hleg_eq : rbLegUpPts E c r' =
      [((rbXStart m c, rbDTrack m), false)] ++
      ((List.range cs.length).flatMap blockFn) ++
      [((rbXEnd E c r', rbDBar m r'), false)] := rfl
  have hleg_get : ∀ j (hj : j < (rbLegChimneyBlock m c xPrev f).length),
      ∃ hlt : 1 + offB + j < (rbLegUpPts E c r').length,
        (rbLegUpPts E c r')[1 + offB + j]'hlt = (rbLegChimneyBlock m c xPrev f)[j]'hj := by
    intro j hj
    have hbB' : offB + (rbLegChimneyBlock m c xPrev f).length ≤
        ((List.range cs.length).flatMap blockFn).length := by
      rwa [hbf] at hbB
    have hlt : 1 + offB + j < (rbLegUpPts E c r').length := by
      rw [hleg_eq]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    refine ⟨hlt, ?_⟩
    have heq := List.getElem_of_eq hleg_eq (i := 1 + offB + j) hlt
    rw [heq,
      List.getElem_append_left (by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    have hidx : 1 + offB + j = 1 + (offB + j) := by omega
    simp only [hidx]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
    have h1 := hgetB j (by rw [hbf]; exact hj)
    rw [h1]
    exact List.getElem_of_eq hbf (i := j) _
  let h1fn : ℕ → RBTag × RBTag := fun t ↦
    (((xb + 16, rbDBar m (f + 1 + t) + 4), false), ((xb + 16, rbDBar m (f + 1 + t) - 4), false))
  let h3fn : ℕ → RBTag × RBTag := fun t ↦
    (((xb + 48, rbDBar m (m - 1 - t) - 4), false), ((xb + 48, rbDBar m (m - 1 - t) + 4), false))
  have hblk_eq : rbLegChimneyBlock m c xPrev f =
      [((xPrev, rbDBar m f + 20), false), ((xb + 16, rbDBar m f + 20), false)] ++
      ((List.range (m - 1 - f)).flatMap fun t ↦ [(h1fn t).1, (h1fn t).2]) ++
      [((xb + 8, 0), true), ((xb + 40, 0), true)] ++
      ((List.range (m - 1 - f)).flatMap fun t ↦ [(h3fn t).1, (h3fn t).2]) ++
      [((xb + 48, rbDBar m f - 20), false), ((xb + 64, rbDBar m f - 20), false)] := rfl
  have hlen1 : ((List.range (m - 1 - f)).flatMap fun t ↦ [(h1fn t).1, (h1fn t).2]).length =
      2 * (m - 1 - f) := length_flatMap_pair _ h1fn
  have hlen3 : ((List.range (m - 1 - f)).flatMap fun t ↦ [(h3fn t).1, (h3fn t).2]).length =
      2 * (m - 1 - f) := length_flatMap_pair _ h3fn
  have hin_leg :
      (∃ (j1 : ℕ) (_ : Odd j1) (hlt : j1 + 1 < (rbLegUpPts E c r').length),
        (rbLegUpPts E c r')[j1]'(by omega) = ((xb + 16, dg + 4), false) ∧
        (rbLegUpPts E c r')[j1 + 1]'hlt = ((xb + 16, dg - 4), false)) ∧
      (∃ (j3 : ℕ) (_ : Odd j3) (hlt : j3 + 1 < (rbLegUpPts E c r').length),
        (rbLegUpPts E c r')[j3]'(by omega) = ((xb + 48, dg - 4), false) ∧
        (rbLegUpPts E c r')[j3 + 1]'hlt = ((xb + 48, dg + 4), false)) := by
    have hblen := rbLegChimneyBlock_length m c xPrev f
    constructor
    · let t1 := g - f - 1
      have ht1 : t1 < m - 1 - f := by omega
      let q1 := 2 + 2 * t1
      obtain ⟨hlt1, hg1⟩ := hleg_get q1 (by omega)
      obtain ⟨hlt1', hg1'⟩ := hleg_get (q1 + 1) (by omega)
      have hstep1 : ∀ k (hk : k < 2 * (m - 1 - f)),
          (rbLegChimneyBlock m c xPrev f)[2 + k]'(by omega) =
          ((List.range (m - 1 - f)).flatMap fun t ↦ [(h1fn t).1, (h1fn t).2])[k]'(by omega) := by
        intro k hk
        have heq := List.getElem_of_eq hblk_eq (i := 2 + k) (by omega)
        rw [heq,
          List.getElem_append_left (by
            simp only [List.length_append, List.length_cons, List.length_nil, hlen1, hlen3]; omega),
          List.getElem_append_left (by
            simp only [List.length_append, List.length_cons, List.length_nil, hlen1]; omega),
          List.getElem_append_left (by
            simp only [List.length_append, List.length_cons, List.length_nil, hlen1]; omega),
          List.getElem_append_right (by simp)]
        simp
      refine ⟨1 + offB + q1, ?_, by omega, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := hevB'; exact ⟨a + 1 + t1, by omega⟩
      · rw [hg1, hstep1 (2 * t1) (by omega), (getElem_flatMap_pair (m - 1 - f) h1fn t1 ht1).1]
        simp [h1fn, show f + 1 + t1 = g by omega, dg]
      · have hidx : 1 + offB + q1 + 1 = 1 + offB + (q1 + 1) := by omega
        simp only [hidx]; rw [hg1']
        have hidx2 : q1 + 1 = 2 + (2 * t1 + 1) := by omega
        simp only [hidx2]
        rw [hstep1 (2 * t1 + 1) (by omega), (getElem_flatMap_pair (m - 1 - f) h1fn t1 ht1).2]
        simp [h1fn, show f + 1 + t1 = g by omega, dg]
    · let t3 := m - 1 - g
      have ht3 : t3 < m - 1 - f := by omega
      let q3 := 4 + 2 * (m - 1 - f) + 2 * t3
      obtain ⟨hlt3, hg3⟩ := hleg_get q3 (by omega)
      obtain ⟨hlt3', hg3'⟩ := hleg_get (q3 + 1) (by omega)
      have hstep3 : ∀ k (hk : k < 2 * (m - 1 - f)),
          (rbLegChimneyBlock m c xPrev f)[4 + 2 * (m - 1 - f) + k]'(by omega) =
          ((List.range (m - 1 - f)).flatMap fun t ↦ [(h3fn t).1, (h3fn t).2])[k]'(by omega) := by
        intro k hk
        have heq := List.getElem_of_eq hblk_eq (i := 4 + 2 * (m - 1 - f) + k) (by omega)
        have hlenP : ([((xPrev, rbDBar m f + 20), false), ((xb + 16, rbDBar m f + 20), false)] ++
            ((List.range (m - 1 - f)).flatMap fun t ↦ [(h1fn t).1, (h1fn t).2]) ++
            [((xb + 8, 0), true), ((xb + 40, 0), true)]).length = 4 + 2 * (m - 1 - f) := by
          simp only [List.length_append, List.length_cons, List.length_nil, hlen1]; omega
        rw [heq,
          List.getElem_append_left (by simp only [List.length_append, hlenP, hlen3]; omega),
          List.getElem_append_right (by omega)]
        simp only [hlenP, Nat.add_sub_cancel_left]
      refine ⟨1 + offB + q3, ?_, by omega, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := hevB'; exact ⟨a + 2 + (m - 1 - f) + t3, by omega⟩
      · rw [hg3, hstep3 (2 * t3) (by omega), (getElem_flatMap_pair (m - 1 - f) h3fn t3 ht3).1]
        simp [h3fn, show m - 1 - t3 = g by omega, dg]
      · have hidx : 1 + offB + q3 + 1 = 1 + offB + (q3 + 1) := by omega
        simp only [hidx]; rw [hg3']
        have hidx2 : q3 + 1 = 4 + 2 * (m - 1 - f) + (2 * t3 + 1) := by omega
        simp only [hidx2]
        rw [hstep3 (2 * t3 + 1) (by omega), (getElem_flatMap_pair (m - 1 - f) h3fn t3 ht3).2]
        simp [h3fn, show m - 1 - t3 = g by omega, dg]
  -- Lift from `rbLegUpPts E c r'` into `rbEdgeInternals A.length E r'` (left or reversed right).
  have hlift : ∀ (a b : RBTag) (j : ℕ), Odd j →
      (hj_lt : j + 1 < (rbLegUpPts E c r').length) →
      (rbLegUpPts E c r')[j]'(by omega) = a → (rbLegUpPts E c r')[j + 1]'hj_lt = b →
      ∃ (k : ℕ) (_ : Odd k) (hlt : k + 1 < (rbEdgeInternals A.length E r').length),
        ({(rbEdgeInternals A.length E r')[k]'(by omega),
          (rbEdgeInternals A.length E r')[k + 1]'hlt} : Set RBTag) = {a, b} := by
    intro a b j hj_odd hj_lt ha hb
    obtain ⟨r0, hr0, hLR⟩ := (rbIsActiveLeg_iff A c).mp hc_act
    have hr_eq : r' = r0 := by
      rcases hLR with rfl | rfl
      · exact rbColL_mod E hr0
      · exact rbColR_mod E hr0
    rcases hLR with hcEq | hcEq
    · have hcEq' : c = rbColL E r' := by rw [hr_eq]; exact hcEq
      have hj_lt' : j + 1 < (rbLegUpPts E (rbColL E r') r').length := by rwa [← hcEq']
      refine ⟨j, hj_odd,
        (by simp only [rbEdgeInternals_eq]; simp only [List.length_append]; omega), ?_⟩
      simp only [rbEdgeInternals_eq]
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left (by omega),
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left (by omega)]
      have ha' : (rbLegUpPts E (rbColL E r') r')[j]'(by omega) = a := by
        simpa [← hcEq'] using ha
      have hb' : (rbLegUpPts E (rbColL E r') r')[j + 1]'hj_lt' = b := by
        simpa [← hcEq'] using hb
      rw [ha', hb']
    · have hcEq' : c = rbColR E r' := by rw [hr_eq]; exact hcEq
      let S := (rbLegUpPts E (rbColL E r') r' ++ rbBarMidPts A.length E r').length
      have hSev : Even S := by
        dsimp only [S]; rw [List.length_append]
        exact (rbLegUpPts_length_even ..).add (rbBarMidPts_length_even ..)
      let N := (rbLegUpPts E c r').length
      have hNev : Even N := rbLegUpPts_length_even E c r'
      let k := S + (N - 2 - j)
      have hlen_rev : (rbLegUpPts E (rbColR E r') r').reverse.length = N := by
        rw [List.length_reverse, ← hcEq']
      refine ⟨k, ?_,
        (by
          simp only [rbEdgeInternals_eq]
          rw [List.length_append, hlen_rev]; dsimp only [S, k]; omega),
        ?_⟩
      · obtain ⟨s, hs⟩ := hSev; obtain ⟨n', hn'⟩ := hNev; obtain ⟨jj, hjj⟩ := hj_odd
        exact ⟨s + n' - 2 - jj, by omega⟩
      · simp only [rbEdgeInternals_eq]
        rw [List.getElem_append_right (by dsimp only [S, k]; omega),
          List.getElem_append_right (by dsimp only [S, k]; omega)]
        simp only [List.getElem_reverse]
        have h1 : (rbLegUpPts E (rbColR E r') r').length - 1 - (k - S) = j + 1 := by
          have : (rbLegUpPts E (rbColR E r') r').length = N := by rw [← hcEq']
          omega
        have h2 : (rbLegUpPts E (rbColR E r') r').length - 1 - (k + 1 - S) = j := by
          have : (rbLegUpPts E (rbColR E r') r').length = N := by rw [← hcEq']
          omega
        have hleg_r : rbLegUpPts E (rbColR E r') r' = rbLegUpPts E c r' := by rw [← hcEq']
        have he1 : (rbLegUpPts E (rbColR E r') r')[
            (rbLegUpPts E (rbColR E r') r').length - 1 - (k - S)]'(by omega) = b := by
          rw [List.getElem_of_eq hleg_r]; simpa [h1] using hb
        have he2 : (rbLegUpPts E (rbColR E r') r')[
            (rbLegUpPts E (rbColR E r') r').length - 1 - (k + 1 - S)]'(by omega) = a := by
          rw [List.getElem_of_eq hleg_r]; simpa [h2] using ha
        rw [he1, he2, Set.pair_comm]
  obtain ⟨⟨j1, ho1, hl1, ha1, hb1⟩, ⟨j3, ho3, hl3, ha3, hb3⟩⟩ := hin_leg
  refine ⟨?_, ?_⟩
  · obtain ⟨k1, hk1, hlt1, hset1⟩ := hlift _ _ j1 ho1 hl1 ha1 hb1
    exact ⟨k1, hk1, hlt1, by rw [hset1, Set.pair_comm]⟩
  · exact hlift _ _ j3 ho3 hl3 ha3 hb3

end CrossingVerification

/-! ### 5. Exact `#PerfMatch` Preservation for `ringBlowupTable` -/

section PerfMatchPreservation

/-- Convert a raw crossing `((a, b), (c, d))` to `Fin (rbVertCount A)` when `0 < rbVertCount A`. -/
@[expose]
def rbCrossingsFin (A : UnweightedGraph) :
    List ((Fin (rbVertCount A) × Fin (rbVertCount A)) ×
          (Fin (rbVertCount A) × Fin (rbVertCount A))) :=
  if hV : 0 < rbVertCount A then
    (rbCrossings A.length (edgeListRaw A) (rbAllInternals A.length (edgeListRaw A))).map fun c ↦
      ((⟨c.1.1 % rbVertCount A, Nat.mod_lt _ hV⟩,
        ⟨c.1.2 % rbVertCount A, Nat.mod_lt _ hV⟩),
       (⟨c.2.1 % rbVertCount A, Nat.mod_lt _ hV⟩,
        ⟨c.2.2 % rbVertCount A, Nat.mod_lt _ hV⟩))
  else []

theorem rbCrossingsFin_eq (A : UnweightedGraph) :
    rbCrossingsFin A =
      if hV : 0 < rbVertCount A then
        (rbCrossings A.length (edgeListRaw A) (rbAllInternals A.length (edgeListRaw A))).map fun c ↦
          ((⟨c.1.1 % rbVertCount A, Nat.mod_lt _ hV⟩,
            ⟨c.1.2 % rbVertCount A, Nat.mod_lt _ hV⟩),
           (⟨c.2.1 % rbVertCount A, Nat.mod_lt _ hV⟩,
            ⟨c.2.2 % rbVertCount A, Nat.mod_lt _ hV⟩))
      else [] := rfl

/-- Every vertex returned by `rbFindVert A.length (rbAllInternals A.length E) x d` is strictly
smaller than `rbVertCount A` when `E` is nonempty. -/
theorem rbFindVert_lt_rbVertCount (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (x d : ℕ) :
    rbFindVert A.length (rbAllInternals A.length (edgeListRaw A)) x d < rbVertCount A := by
  simp only [rbFindVert_eq, rbVertCount_eq]
  have hall_pos : 0 < (rbAllInternals A.length (edgeListRaw A)).length := by
    have hm : 0 < (edgeListRaw A).length := by
      cases h : edgeListRaw A with
      | nil => simp [h] at hne
      | cons _ _ => simp
    obtain ⟨hlt, _⟩ := rbAllInternals_getElem_of_edge A.length (edgeListRaw A) hm (j := 0) (by
      simp only [rbEdgeInternals_eq, rbLegUpPts_eq]; simp)
    omega
  set allInt := rbAllInternals A.length (edgeListRaw A)
  set filt := (List.range allInt.length).filter fun i ↦
    allInt.getD i ((0, 0), false) == ((x, d), false)
  cases hf : filt with
  | nil => simp [hall_pos]
  | cons a tl =>
    have ha : a ∈ filt := by rw [hf]; exact List.mem_cons_self ..
    simp only [filt, List.mem_filter, List.mem_range] at ha
    simp [ha.1]

theorem rbCrossingsFin_length (A : UnweightedGraph) :
    (rbCrossingsFin A).length =
      (rbCrossings A.length (edgeListRaw A) (rbAllInternals A.length (edgeListRaw A))).length := by
  by_cases hV : 0 < rbVertCount A
  · simp [rbCrossingsFin, hV]
  · have hA0 : A.length = 0 := by
      simp only [rbVertCount_eq] at hV; omega
    have hE0 : edgeListRaw A = [] := by
      simp only [edgeListRaw_eq]; simp [hA0]
    simp [rbCrossingsFin, hV, hA0, hE0, rbCrossings_eq, rbCrossingTriples_eq]

theorem rbCrossingsFin_coords (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (i : Fin (rbCrossingsFin A).length) :
    let ci := (rbCrossingsFin A)[i]
    let ri := (rbCrossings A.length (edgeListRaw A)
      (rbAllInternals A.length (edgeListRaw A)))[i.1]'(by simpa [rbCrossingsFin_length] using i.2)
    ci.1.1.1 = ri.1.1 ∧ ci.1.2.1 = ri.1.2 ∧ ci.2.1.1 = ri.2.1 ∧ ci.2.2.1 = ri.2.2 := by
  have hV : 0 < rbVertCount A := by
    have := rbFindVert_lt_rbVertCount A hne 0 0; omega
  have hlt : ∀ c ∈ rbCrossings A.length (edgeListRaw A)
      (rbAllInternals A.length (edgeListRaw A)),
      c.1.1 < rbVertCount A ∧ c.1.2 < rbVertCount A ∧
      c.2.1 < rbVertCount A ∧ c.2.2 < rbVertCount A := by
    intro c hc
    simp only [rbCrossings_eq, rbTripleCrossings_eq, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    obtain ⟨t, _, rfl | rfl | rfl | rfl⟩ := hc <;>
      exact ⟨rbFindVert_lt_rbVertCount A hne _ _, rbFindVert_lt_rbVertCount A hne _ _,
        rbFindVert_lt_rbVertCount A hne _ _, rbFindVert_lt_rbVertCount A hne _ _⟩
  have hmem := List.getElem_mem (l := rbCrossings A.length (edgeListRaw A)
    (rbAllInternals A.length (edgeListRaw A))) (by simpa [rbCrossingsFin_length] using i.2)
  obtain ⟨h1, h2, h3, h4⟩ := hlt _ hmem
  have hdef : rbCrossingsFin A =
      (rbCrossings A.length (edgeListRaw A) (rbAllInternals A.length (edgeListRaw A))).map fun c ↦
        ((⟨c.1.1 % rbVertCount A, Nat.mod_lt _ hV⟩,
          ⟨c.1.2 % rbVertCount A, Nat.mod_lt _ hV⟩),
         (⟨c.2.1 % rbVertCount A, Nat.mod_lt _ hV⟩,
          ⟨c.2.2 % rbVertCount A, Nat.mod_lt _ hV⟩)) := by
    simp only [rbCrossingsFin, hV, ↓reduceDIte]
  have hci : (rbCrossingsFin A)[i] =
      let ri := (rbCrossings A.length (edgeListRaw A)
        (rbAllInternals A.length (edgeListRaw A)))[i.1]'(by simpa [rbCrossingsFin_length] using i.2)
      ((⟨ri.1.1 % rbVertCount A, Nat.mod_lt _ hV⟩,
        ⟨ri.1.2 % rbVertCount A, Nat.mod_lt _ hV⟩),
       (⟨ri.2.1 % rbVertCount A, Nat.mod_lt _ hV⟩,
        ⟨ri.2.2 % rbVertCount A, Nat.mod_lt _ hV⟩)) := by
    change (rbCrossingsFin A)[i.1]'i.2 = _
    rw [List.getElem_of_eq hdef, List.getElem_map]
  dsimp only
  rw [hci]
  exact ⟨Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4⟩

/-- Helper: given an internal-list edge `(idx, idx + 1)` on edge `r`, its endpoints under
`rbVertEquiv` match `rbFindVert` of its two tags and form `pathEdge r (idx + 1)`. -/
theorem rbFindVert_pair_eq_pathEdge (A : UnweightedGraph) {r : Fin (edgeListFin A).length}
    {idx : ℕ} (hidx : idx + 1 < (rbEdgeInternals A.length (edgeListRaw A) r.1).length)
    {x₁ d₁ x₂ d₂ : ℕ}
    (h1 : (rbEdgeInternals A.length (edgeListRaw A) r.1)[idx]'(by omega) = ((x₁, d₁), false))
    (h2 : (rbEdgeInternals A.length (edgeListRaw A) r.1)[idx + 1]'hidx = ((x₂, d₂), false)) :
    let E := edgeListRaw A
    let allInt := rbAllInternals A.length E
    let k : Fin (2 * rbHalfLen A r + 1) :=
      ⟨idx + 1, by rw [two_mul_rbHalfLen A r]; omega⟩
    (rbFindVert A.length allInt x₁ d₁ =
      (rbVertEquiv A (pathVert (edgeListFin A) (rbHalfLen A) r k.castSucc)).1) ∧
    (rbFindVert A.length allInt x₂ d₂ =
      (rbVertEquiv A (pathVert (edgeListFin A) (rbHalfLen A) r k.succ)).1) := by
  intro E allInt k
  have hr : r.1 < E.length := by simpa using r.2
  have hidx' : idx + 1 < (rbEdgeInternals A.length E r.1).length := hidx
  obtain ⟨hlt1, hget1⟩ := rbAllInternals_getElem_of_edge A.length E hr (j := idx) (by omega)
  obtain ⟨hlt2, hget2⟩ := rbAllInternals_getElem_of_edge A.length E hr (j := idx + 1) hidx'
  have hf1 :=
    rbFindVert_eq_of_getElem (n := A.length) (rbAllInternals_nodup A) hlt1 (hget1.trans h1)
  have hf2 :=
    rbFindVert_eq_of_getElem (n := A.length) (rbAllInternals_nodup A) hlt2 (hget2.trans h2)
  have hp1 := rbVertEquiv_pathVert A r k.castSucc
  have hp2 := rbVertEquiv_pathVert A r k.succ
  have hlen := (two_mul_rbHalfLen A r).symm
  simp only [Fin.val_castSucc, Fin.val_succ, k, rbPathVertId_eq, hlen] at hp1 hp2
  have hn1 : idx + 1 ≠ 0 := by omega
  have hn2 : idx + 1 ≠ 2 * rbHalfLen A r + 1 := by omega
  have hn3 : idx + 1 + 1 ≠ 0 := by omega
  have hn4 : idx + 1 + 1 ≠ 2 * rbHalfLen A r + 1 := by omega
  simp only [beq_iff_eq, hn1, hn2, hn3, hn4, ↓reduceIte, Nat.add_sub_cancel] at hp1 hp2
  rw [hf1, hf2, hp1, hp2]
  dsimp only [E]
  simp only [rbEdgeOffset_eq]
  exact ⟨by omega, by omega⟩

private theorem nodup_flatMap_of_key {α β κ : Type*} {l : List α} {f : α → List β}
    (key : β → κ) {key_of : α → κ} (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hkey : ∀ a ∈ l, ∀ b ∈ f a, key b = key_of a)
    (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, key_of a₁ = key_of a₂ → a₁ = a₂) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, hl.imp_of_mem fun {a₁ a₂} h1 h2 hne ↦ ?_⟩
  change List.Disjoint (f a₁) (f a₂)
  rw [List.disjoint_left]
  intro b hb1 hb2
  exact hne (hinj a₁ h1 a₂ h2 ((hkey a₁ h1 b hb1).symm.trans (hkey a₂ h2 b hb2)))

/-- Transport `PerfectMatchingEdges` along a graph isomorphism `iso : G₁ ≃g G₂`. -/
private noncomputable def perfectMatchingEdgesEquivOfIso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (iso : G₁ ≃g G₂) :
    PerfectMatchingEdges G₁ ≃ PerfectMatchingEdges G₂ := by
  classical
  exact
  { toFun := fun M ↦
      ⟨M.1.image (Sym2.map iso),
        fun e he ↦ by
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
          induction e₀ using Sym2.ind with
          | _ x y =>
            simpa [SimpleGraph.mem_edgeSet] using iso.map_rel_iff.mpr (M.2.1 _ he₀),
        fun v ↦ by
          have hfilt : (M.1.image (Sym2.map iso)).filter (fun e ↦ v ∈ e) =
              (M.1.filter (fun e ↦ iso.symm v ∈ e)).image (Sym2.map iso) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨e₀, he₀, rfl⟩, hv⟩
              refine ⟨e₀, ⟨he₀, ?_⟩, rfl⟩
              obtain ⟨u, hu, hu_eq⟩ := Sym2.mem_map.mp hv
              have : u = iso.symm v := by rw [← hu_eq, iso.symm_apply_apply]
              rwa [← this]
            · rintro ⟨e₀, ⟨he₀, hv⟩, rfl⟩
              exact ⟨⟨e₀, he₀, rfl⟩, Sym2.mem_map.mpr ⟨iso.symm v, hv, iso.apply_symm_apply v⟩⟩
          rw [hfilt, Finset.card_image_of_injective _ (Sym2.map.injective iso.injective)]
          exact M.2.2 (iso.symm v)⟩
    invFun := fun M ↦
      ⟨M.1.image (Sym2.map iso.symm),
        fun e he ↦ by
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
          induction e₀ using Sym2.ind with
          | _ x y =>
            simpa [SimpleGraph.mem_edgeSet] using iso.symm.map_rel_iff.mpr (M.2.1 _ he₀),
        fun v ↦ by
          have hfilt : (M.1.image (Sym2.map iso.symm)).filter (fun e ↦ v ∈ e) =
              (M.1.filter (fun e ↦ iso v ∈ e)).image (Sym2.map iso.symm) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨e₀, he₀, rfl⟩, hv⟩
              refine ⟨e₀, ⟨he₀, ?_⟩, rfl⟩
              obtain ⟨u, hu, hu_eq⟩ := Sym2.mem_map.mp hv
              have : u = iso v := by rw [← hu_eq, iso.apply_symm_apply]
              rwa [← this]
            · rintro ⟨e₀, ⟨he₀, hv⟩, rfl⟩
              exact ⟨⟨e₀, he₀, rfl⟩, Sym2.mem_map.mpr ⟨iso v, hv, iso.symm_apply_apply v⟩⟩
          rw [hfilt, Finset.card_image_of_injective _ (Sym2.map.injective iso.symm.injective)]
          exact M.2.2 (iso v)⟩
    left_inv := fun M ↦ by
      apply Subtype.ext
      ext e
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨e₁, ⟨e₀, he₀, rfl⟩, rfl⟩
        have : Sym2.map iso.symm (Sym2.map iso e₀) = e₀ := by
          rw [Sym2.map_map]; simp
        rwa [this]
      · intro he
        refine ⟨Sym2.map iso e, ⟨e, he, rfl⟩, ?_⟩
        rw [Sym2.map_map]; simp
    right_inv := fun M ↦ by
      apply Subtype.ext
      ext e
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨e₁, ⟨e₀, he₀, rfl⟩, rfl⟩
        have : Sym2.map iso (Sym2.map iso.symm e₀) = e₀ := by
          rw [Sym2.map_map]; simp
        rwa [this]
      · intro he
        refine ⟨Sym2.map iso.symm e, ⟨e, he, rfl⟩, ?_⟩
        rw [Sym2.map_map]; simp }

private theorem mem_perfectMatchingEdgesEquivOfIso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (iso : G₁ ≃g G₂)
    (M : PerfectMatchingEdges G₁) (e : Sym2 V₁) :
    Sym2.map iso e ∈ (perfectMatchingEdgesEquivOfIso iso M).1 ↔ e ∈ M.1 := by
  classical
  dsimp only [perfectMatchingEdgesEquivOfIso, Equiv.coe_fn_mk]
  rw [Finset.mem_image]
  exact ⟨fun ⟨e₀, he₀, heq⟩ ↦ (Sym2.map.injective iso.injective heq) ▸ he₀,
    fun he ↦ ⟨e, he, rfl⟩⟩

/-- Twin-pair structure of `rbCrossingsFin A` on `rbSubdivGraph A`: every crossing triple produces
two twin pairs of pairwise disjoint edges in `rbSubdivGraph A`, with identical matching membership
in every perfect matching. -/
theorem rbCrossingsFin_twinPairs (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false) :
    ∃ pairs : List (((Fin (rbVertCount A) × Fin (rbVertCount A)) ×
                     (Fin (rbVertCount A) × Fin (rbVertCount A))) ×
                    ((Fin (rbVertCount A) × Fin (rbVertCount A)) ×
                     (Fin (rbVertCount A) × Fin (rbVertCount A)))),
      rbCrossingsFin A = pairs.flatMap (fun p ↦ [p.1, p.2]) ∧
      DisjointCrossingList (rbSubdivGraph A) (rbCrossingsFin A) ∧
      ∀ p ∈ pairs, ∀ M : PerfectMatchingEdges (rbSubdivGraph A),
        (s(p.1.1.1, p.1.1.2) ∈ M.1 ↔ s(p.2.1.1, p.2.1.2) ∈ M.1) ∧
        (s(p.1.2.1, p.1.2.2) ∈ M.1 ↔ s(p.2.2.1, p.2.2.2) ∈ M.1) := by
  let E := edgeListRaw A
  let m := E.length
  let allInt := rbAllInternals A.length E
  let V := rbVertCount A
  have hVpos : 0 < V := by
    have := rbFindVert_lt_rbVertCount A hne 0 0; omega
  let toFin (p : (ℕ × ℕ) × (ℕ × ℕ)) :
      (Fin V × Fin V) × (Fin V × Fin V) :=
    ((⟨p.1.1 % V, Nat.mod_lt _ hVpos⟩, ⟨p.1.2 % V, Nat.mod_lt _ hVpos⟩),
     (⟨p.2.1 % V, Nat.mod_lt _ hVpos⟩, ⟨p.2.2 % V, Nat.mod_lt _ hVpos⟩))
  let mkFinCr (xw dg : ℕ) : (Fin V × Fin V) × (Fin V × Fin V) :=
    toFin ((rbFindVert A.length allInt xw (dg - 4), rbFindVert A.length allInt xw (dg + 4)),
           (rbFindVert A.length allInt (xw + 4) dg, rbFindVert A.length allInt (xw - 4) dg))
  let pairs := (rbCrossingTriples A.length E).flatMap fun t ↦
    let x0 := rbXBase m t.1.1 t.1.2
    let dg := rbDBar m t.2
    [(mkFinCr x0 dg, mkFinCr (x0 + 32) dg), (mkFinCr (x0 + 16) dg, mkFinCr (x0 + 48) dg)]
  have hflat_eq : rbCrossingsFin A = pairs.flatMap (fun p ↦ [p.1, p.2]) := by
    have hV' : 0 < rbVertCount A := hVpos
    simp only [rbCrossingsFin, hV', ↓reduceDIte, rbCrossings_eq, rbTripleCrossings_eq, pairs,
      List.map_flatMap, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl
  -- Obtain exact `(r, k)` coordinates in `subdivGraph` for every crossing produced by a triple.
  have htriple_spec : ∀ t ∈ rbCrossingTriples A.length E,
      let c := t.1.1; let f := t.1.2; let g := t.2
      let x0 := rbXBase m c f; let dg := rbDBar m g
      ∃ (rf rg rr' : Fin (edgeListFin A).length)
        (kv0 kv2 : Fin (2 * rbHalfLen A rf + 1))
        (kv1 kv3 : Fin (2 * rbHalfLen A rr' + 1))
        (kh0 kh1 kh2 kh3 : Fin (2 * rbHalfLen A rg + 1)),
        rf.1 = f ∧ rg.1 = g ∧ rr'.1 = c % m ∧
        kv0.1 % 2 = 0 ∧ kv2.1 % 2 = 0 ∧ kv1.1 % 2 = 0 ∧ kv3.1 % 2 = 0 ∧
        kh0.1 % 2 = 1 ∧ kh1.1 % 2 = 1 ∧ kh2.1 % 2 = 1 ∧ kh3.1 % 2 = 1 ∧
        s((mkFinCr x0 dg).1.1, (mkFinCr x0 dg).1.2) =
          Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) rf kv0) ∧
        s((mkFinCr (x0 + 32) dg).1.1, (mkFinCr (x0 + 32) dg).1.2) =
          Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) rf kv2) ∧
        s((mkFinCr (x0 + 16) dg).1.1, (mkFinCr (x0 + 16) dg).1.2) =
          Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) rr' kv1) ∧
        s((mkFinCr (x0 + 48) dg).1.1, (mkFinCr (x0 + 48) dg).1.2) =
          Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) rr' kv3) ∧
        s((mkFinCr x0 dg).2.1, (mkFinCr x0 dg).2.2) =
          Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) rg kh0) ∧
        s((mkFinCr (x0 + 16) dg).2.1, (mkFinCr (x0 + 16) dg).2.2) =
          Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) rg kh1) ∧
        s((mkFinCr (x0 + 32) dg).2.1, (mkFinCr (x0 + 32) dg).2.2) =
          Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) rg kh2) ∧
        s((mkFinCr (x0 + 48) dg).2.1, (mkFinCr (x0 + 48) dg).2.2) =
          Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) rg kh3) := by
    intro t ht
    simp only [rbCrossingTriples_eq] at ht
    simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
      Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨c, ⟨hc_lt, hc_act⟩, f, hf_mem, g, ⟨hg_lt, ⟨hfg, hcLg⟩, hcRg⟩, rfl⟩ := ht
    dsimp only
    have hm_pos : 0 < m := by omega
    let rf : Fin (edgeListFin A).length := ⟨f, by simpa using (by omega : f < m)⟩
    let rg : Fin (edgeListFin A).length := ⟨g, by simpa using hg_lt⟩
    let rr' : Fin (edgeListFin A).length := ⟨c % m, by simpa using Nat.mod_lt c hm_pos⟩
    obtain ⟨off, hoff_ev, hoff_lt, he0, he1, he2, he3, he4, he5, he6, he7⟩ :=
      locate_barCross_edges A hc_lt hc_act hf_mem hg_lt hfg hcLg hcRg
    obtain ⟨⟨k0, hk0_odd, hk0_lt, hv0a, hv0b⟩, ⟨k2, hk2_odd, hk2_lt, hv2a, hv2b⟩⟩ :=
      locate_barDetour_edges A hc_lt hc_act hf_mem hg_lt hfg
    obtain ⟨⟨k1, hk1_odd, hk1_lt, hs1⟩, ⟨k3, hk3_odd, hk3_lt, hs3⟩⟩ :=
      locate_legChimney_edges A hc_act hf_mem hg_lt hfg
    have hmkPair : ∀ {r : Fin (edgeListFin A).length} {idx : ℕ}
        (hidx : idx + 1 < (rbEdgeInternals A.length (edgeListRaw A) r.1).length) {x₁ d₁ x₂ d₂ : ℕ},
        ({(rbEdgeInternals A.length (edgeListRaw A) r.1)[idx]'(by omega),
          (rbEdgeInternals A.length (edgeListRaw A) r.1)[idx + 1]'hidx} : Set RBTag) =
        {((x₁, d₁), false), ((x₂, d₂), false)} →
        s((⟨rbFindVert A.length allInt x₁ d₁ % V, Nat.mod_lt _ hVpos⟩ : Fin V),
          ⟨rbFindVert A.length allInt x₂ d₂ % V, Nat.mod_lt _ hVpos⟩) =
        Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) r
          ⟨idx + 1, by rw [two_mul_rbHalfLen A r]; omega⟩) := by
      intro r idx hidx x₁ d₁ x₂ d₂ hset
      have hmem1 : (rbEdgeInternals A.length (edgeListRaw A) r.1)[idx]'(by omega) ∈
          ({((x₁, d₁), false), ((x₂, d₂), false)} : Set RBTag) := by
        rw [← hset]; exact Set.mem_insert _ _
      have hmem2 : (rbEdgeInternals A.length (edgeListRaw A) r.1)[idx + 1]'hidx ∈
          ({((x₁, d₁), false), ((x₂, d₂), false)} : Set RBTag) := by
        rw [← hset]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have hne_el : (rbEdgeInternals A.length (edgeListRaw A) r.1)[idx]'(by omega) ≠
          (rbEdgeInternals A.length (edgeListRaw A) r.1)[idx + 1]'hidx := by
        intro heq
        have hnd := rbEdgeInternals_nodup (A := A) (r := r.1) (by simpa using r.2)
        have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem1 hmem2
      rcases hmem1 with ha | ha <;> rcases hmem2 with hb | hb
      · exact (hne_el (ha.trans hb.symm)).elim
      · have hp := rbFindVert_pair_eq_pathEdge A (r := r) hidx ha hb
        have h1 : (⟨rbFindVert A.length allInt x₁ d₁ % V, Nat.mod_lt _ hVpos⟩ : Fin V) =
            rbVertEquiv A (pathVert (edgeListFin A) (rbHalfLen A) r
              (⟨idx + 1, by rw [two_mul_rbHalfLen A r]; omega⟩ : Fin _).castSucc) :=
          Fin.ext (by
            dsimp only; rw [Nat.mod_eq_of_lt (rbFindVert_lt_rbVertCount A hne _ _)]; exact hp.1)
        have h2 : (⟨rbFindVert A.length allInt x₂ d₂ % V, Nat.mod_lt _ hVpos⟩ : Fin V) =
            rbVertEquiv A (pathVert (edgeListFin A) (rbHalfLen A) r
              (⟨idx + 1, by rw [two_mul_rbHalfLen A r]; omega⟩ : Fin _).succ) :=
          Fin.ext (by
            dsimp only; rw [Nat.mod_eq_of_lt (rbFindVert_lt_rbVertCount A hne _ _)]; exact hp.2)
        rw [h1, h2]; rfl
      · have hp := rbFindVert_pair_eq_pathEdge A (r := r) hidx ha hb
        have h1 : (⟨rbFindVert A.length allInt x₂ d₂ % V, Nat.mod_lt _ hVpos⟩ : Fin V) =
            rbVertEquiv A (pathVert (edgeListFin A) (rbHalfLen A) r
              (⟨idx + 1, by rw [two_mul_rbHalfLen A r]; omega⟩ : Fin _).castSucc) :=
          Fin.ext (by
            dsimp only; rw [Nat.mod_eq_of_lt (rbFindVert_lt_rbVertCount A hne _ _)]; exact hp.1)
        have h2 : (⟨rbFindVert A.length allInt x₁ d₁ % V, Nat.mod_lt _ hVpos⟩ : Fin V) =
            rbVertEquiv A (pathVert (edgeListFin A) (rbHalfLen A) r
              (⟨idx + 1, by rw [two_mul_rbHalfLen A r]; omega⟩ : Fin _).succ) :=
          Fin.ext (by
            dsimp only; rw [Nat.mod_eq_of_lt (rbFindVert_lt_rbVertCount A hne _ _)]; exact hp.2)
        rw [h1, h2, Sym2.eq_swap]; rfl
      · exact (hne_el (ha.trans hb.symm)).elim
    refine ⟨rf, rg, rr',
      ⟨k0 + 1, by rw [two_mul_rbHalfLen A rf]; dsimp only [rf]; omega⟩,
      ⟨k2 + 1, by rw [two_mul_rbHalfLen A rf]; dsimp only [rf]; omega⟩,
      ⟨k1 + 1, by rw [two_mul_rbHalfLen A rr']; dsimp only [rr', m, E]; omega⟩,
      ⟨k3 + 1, by rw [two_mul_rbHalfLen A rr']; dsimp only [rr', m, E]; omega⟩,
      ⟨off + 1, by rw [two_mul_rbHalfLen A rg]; dsimp only [rg]; omega⟩,
      ⟨off + 3, by rw [two_mul_rbHalfLen A rg]; dsimp only [rg]; omega⟩,
      ⟨off + 5, by rw [two_mul_rbHalfLen A rg]; dsimp only [rg]; omega⟩,
      ⟨off + 7, by rw [two_mul_rbHalfLen A rg]; dsimp only [rg]; omega⟩,
      rfl, rfl, rfl,
      by dsimp only; obtain ⟨a, ha⟩ := hk0_odd; omega,
      by dsimp only; obtain ⟨a, ha⟩ := hk2_odd; omega,
      by dsimp only; obtain ⟨a, ha⟩ := hk1_odd; omega,
      by dsimp only; obtain ⟨a, ha⟩ := hk3_odd; omega,
      by dsimp only; obtain ⟨a, ha⟩ := hoff_ev; omega,
      by dsimp only; obtain ⟨a, ha⟩ := hoff_ev; omega,
      by dsimp only; obtain ⟨a, ha⟩ := hoff_ev; omega,
      by dsimp only; obtain ⟨a, ha⟩ := hoff_ev; omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hmkPair (r := rf) hk0_lt (by rw [hv0a, hv0b, Set.pair_comm])
    · exact hmkPair (r := rf) hk2_lt (by rw [hv2a, hv2b])
    · exact hmkPair (r := rr') hk1_lt hs1
    · exact hmkPair (r := rr') hk3_lt hs3
    · exact hmkPair (r := rg) (by dsimp only [rg]; omega) (by rw [he0, he1, Set.pair_comm])
    · exact hmkPair (r := rg) (by dsimp only [rg]; omega) (by
        have h1 : off + 2 + 1 = off + 3 := by omega
        have he3' : (rbEdgeInternals A.length (edgeListRaw A) rg.1)[off + 2 + 1]'(by
            dsimp only [rg]; omega) = ((rbXBase m c f + 20, rbDBar m g), false) := by
          simpa [h1] using he3
        have h2 : rbXBase m c f + 16 + 4 = rbXBase m c f + 20 := by omega
        have h3 : rbXBase m c f + 16 - 4 = rbXBase m c f + 12 := by omega
        rw [he2, he3', h2, h3, Set.pair_comm])
    · exact hmkPair (r := rg) (by dsimp only [rg]; omega) (by
        have h1 : off + 4 + 1 = off + 5 := by omega
        have he5' : (rbEdgeInternals A.length (edgeListRaw A) rg.1)[off + 4 + 1]'(by
            dsimp only [rg]; omega) = ((rbXBase m c f + 36, rbDBar m g), false) := by
          simpa [h1] using he5
        have h2 : rbXBase m c f + 32 + 4 = rbXBase m c f + 36 := by omega
        have h3 : rbXBase m c f + 32 - 4 = rbXBase m c f + 28 := by omega
        rw [he4, he5', h2, h3, Set.pair_comm])
    · exact hmkPair (r := rg) (by dsimp only [rg]; omega) (by
        have h1 : off + 6 + 1 = off + 7 := by omega
        have he7' : (rbEdgeInternals A.length (edgeListRaw A) rg.1)[off + 6 + 1]'(by
            dsimp only [rg]; omega) = ((rbXBase m c f + 52, rbDBar m g), false) := by
          simpa [h1] using he7
        have h2 : rbXBase m c f + 48 + 4 = rbXBase m c f + 52 := by omega
        have h3 : rbXBase m c f + 48 - 4 = rbXBase m c f + 44 := by omega
        rw [he6, he7', h2, h3, Set.pair_comm])
  -- Helper: recover the unique center `(xw, dg)` from a crossing edge via `allInt`!
  have hcr_tag : ∀ {x d : ℕ} (hmem : ((x, d), false) ∈ allInt),
      allInt[(⟨rbFindVert A.length allInt x d % V, Nat.mod_lt _ hVpos⟩ : Fin V).1 - A.length]'(by
        have hlt : rbFindVert A.length allInt x d < V := rbFindVert_lt_rbVertCount A hne x d
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
        have hfv := rbFindVert_eq_of_getElem (n := A.length) (rbAllInternals_nodup A) hk hget
        dsimp only; rw [Nat.mod_eq_of_lt hlt, hfv]; omega) = ((x, d), false) := by
    intro x d hmem
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    have hfv := rbFindVert_eq_of_getElem (n := A.length) (rbAllInternals_nodup A) hk hget
    have hlt : rbFindVert A.length allInt x d < V := rbFindVert_lt_rbVertCount A hne x d
    have hidx : (⟨rbFindVert A.length allInt x d % V, Nat.mod_lt _ hVpos⟩ : Fin V).1 - A.length =
        k := by
      dsimp only; rw [Nat.mod_eq_of_lt hlt, hfv]; omega
    simpa [hidx] using hget
  have htriples_nodup : (rbCrossingTriples A.length E).Nodup := by
    simp only [rbCrossingTriples_eq]
    refine nodup_flatMap_of_key (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1)
      (List.nodup_range.filter _) (fun c _ ↦ ?_) (fun c _ t ht ↦ ?_) (fun _ _ _ _ h ↦ h)
    · refine nodup_flatMap_of_key (fun t : (ℕ × ℕ) × ℕ ↦ t.1.2)
        (rbLegChimneys_nodup E c (c % m))
        (fun f _ ↦ (List.nodup_range.filter _).map fun _ _ h ↦ congrArg Prod.snd h)
        (fun f _ t ht ↦ by simp only [List.mem_map] at ht; obtain ⟨_, _, rfl⟩ := ht; rfl)
        (fun _ _ _ _ h ↦ h)
    · simp only [List.mem_flatMap, List.mem_map] at ht
      obtain ⟨_, _, _, _, rfl⟩ := ht; rfl
  -- Every crossing edge in `rbCrossingsFin A` is in `rbSubdivGraph A`, and all 4 endpoints of
  -- every crossing have distinct `(x, d)` coordinates; distinct crossings have distinct `(xw, dg)`.
  refine ⟨pairs, hflat_eq, ?_, ?_⟩
  · -- Prove `DisjointCrossingList (rbSubdivGraph A) (rbCrossingsFin A)`.
    have hmem_allInt_of_fin : ∀ {u v : Fin V} {r : Fin (edgeListFin A).length}
        {k : Fin (2 * rbHalfLen A r + 1)},
        s(u, v) = Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) r k) →
        (rbSubdivGraph A).Adj u v := by
      intro u v r k h
      have h1 : (rbSubdivGraph A).Adj
          (rbVertEquiv A (pathVert (edgeListFin A) (rbHalfLen A) r k.castSucc))
          (rbVertEquiv A (pathVert (edgeListFin A) (rbHalfLen A) r k.succ)) := by
        rw [← rbSubdivGraph_iso_apply A, ← rbSubdivGraph_iso_apply A]
        exact (rbSubdivGraph_iso A).map_rel_iff.mpr ⟨r, k, rfl⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h1.symm
    have hvalid : ∀ c ∈ rbCrossingsFin A,
        (rbSubdivGraph A).Adj c.1.1 c.1.2 ∧ (rbSubdivGraph A).Adj c.2.1 c.2.2 ∧
        s(c.1.1, c.1.2) ≠ s(c.2.1, c.2.2) := by
      intro cr hcr
      rw [hflat_eq] at hcr
      simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hcr
      obtain ⟨p, ⟨t, ht, rfl | rfl⟩, hp⟩ := hcr
      all_goals
        obtain ⟨rf, rg, rr', kv0, kv2, kv1, kv3, kh0, kh1, kh2, kh3,
          _, _, _, hkv0, hkv2, hkv1, hkv3, hkh0, hkh1, hkh2, hkh3,
          he0, he2, he1, he3, hh0, hh1, hh2, hh3⟩ := htriple_spec t ht
        have hne_par : ∀ {r₁ r₂ : Fin (edgeListFin A).length}
            {k₁ : Fin (2 * rbHalfLen A r₁ + 1)} {k₂ : Fin (2 * rbHalfLen A r₂ + 1)},
            k₁.1 % 2 = 0 → k₂.1 % 2 = 1 →
            Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) r₁ k₁) ≠
            Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) r₂ k₂) := by
          intro r₁ r₂ k₁ k₂ h1 h2 heq
          have hpe := Sym2.map.injective (rbVertEquiv A).injective heq
          have hsig := pathEdge_inj (edgeListFin_ne A) (edgeListFin_uniq A) (rbHalfLen A) hpe
          rcases Sigma.mk.inj_iff.mp hsig with ⟨rfl, hkk⟩
          have hk_eq := eq_of_heq hkk
          subst hk_eq; omega
      · rcases hp with rfl | rfl
        · exact ⟨hmem_allInt_of_fin he0, hmem_allInt_of_fin hh0,
            by rw [he0, hh0]; exact hne_par hkv0 hkh0⟩
        · exact ⟨hmem_allInt_of_fin he2, hmem_allInt_of_fin hh2,
            by rw [he2, hh2]; exact hne_par hkv2 hkh2⟩
      · rcases hp with rfl | rfl
        · exact ⟨hmem_allInt_of_fin he1, hmem_allInt_of_fin hh1,
            by rw [he1, hh1]; exact hne_par hkv1 hkh1⟩
        · exact ⟨hmem_allInt_of_fin he3, hmem_allInt_of_fin hh3,
            by rw [he3, hh3]; exact hne_par hkv3 hkh3⟩
    -- Prove pairwise distinctness of all crossed edges using their unique `(xw, dg, isHoriz)` tags!
    let crMeta : List (((ℕ × ℕ) × ℕ) × ℕ) :=
      (rbCrossingTriples A.length E).flatMap fun t ↦
        [(t, 0), (t, 32), (t, 16), (t, 48)]
    have hmeta_len : crMeta.length = (rbCrossingsFin A).length := by
      rw [hflat_eq]
      simp only [crMeta, pairs, List.length_flatMap, List.flatMap_assoc, List.flatMap_cons,
        List.flatMap_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    have hmeta_nodup : crMeta.Nodup := by
      unfold crMeta
      refine nodup_flatMap_of_key (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ x.1) htriples_nodup
        (fun _ _ ↦ by simp)
        (fun _ _ _ hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> rfl)
        (fun _ _ _ _ h ↦ h)
    have hmeta_map : rbCrossingsFin A = crMeta.map fun q ↦
        mkFinCr (rbXBase m q.1.1.1 q.1.1.2 + q.2) (rbDBar m q.1.2) := by
      rw [hflat_eq]
      simp only [crMeta, pairs, List.map_flatMap, List.flatMap_assoc, List.flatMap_cons,
        List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, add_zero]
    have hmeta_mem : ∀ q ∈ crMeta,
        let xw := rbXBase m q.1.1.1 q.1.1.2 + q.2
        let dg := rbDBar m q.1.2
        q.1 ∈ rbCrossingTriples A.length E ∧
        q.2 ∈ ({0, 16, 32, 48} : Set ℕ) ∧
        ((xw, dg - 4), false) ∈ allInt ∧ ((xw, dg + 4), false) ∈ allInt ∧
        ((xw + 4, dg), false) ∈ allInt ∧ ((xw - 4, dg), false) ∈ allInt := by
      intro q hq
      unfold crMeta at hq
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
      obtain ⟨t, ht, rfl | rfl | rfl | rfl⟩ := hq
      all_goals
        have ht' := ht
        simp only [rbCrossingTriples_eq] at ht'
        simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
          Bool.and_eq_true, decide_eq_true_eq] at ht'
        obtain ⟨c, ⟨hc_lt, hc_act⟩, f, hf_mem, g, ⟨hg_lt, ⟨hfg, hcLg⟩, hcRg⟩, rfl⟩ := ht'
        have hg_lt' : g < (edgeListRaw A).length := hg_lt
        obtain ⟨off, _, hoff_lt, he0, he1, he2, he3, he4, he5, he6, he7⟩ :=
          locate_barCross_edges A hc_lt hc_act hf_mem hg_lt hfg hcLg hcRg
        obtain ⟨⟨k0, _, hk0_lt, hv0a, hv0b⟩, ⟨k2, _, hk2_lt, hv2a, hv2b⟩⟩ :=
          locate_barDetour_edges A hc_lt hc_act hf_mem hg_lt hfg
        obtain ⟨⟨k1, _, hk1_lt, hs1⟩, ⟨k3, _, hk3_lt, hs3⟩⟩ :=
          locate_legChimney_edges A hc_act hf_mem hg_lt hfg
        have hmem_all : ∀ {r' j : ℕ} (hr' : r' < (edgeListRaw A).length)
            (hj : j < (rbEdgeInternals A.length (edgeListRaw A) r').length),
            (rbEdgeInternals A.length (edgeListRaw A) r')[j]'hj ∈ allInt := fun hr' hj ↦ by
          obtain ⟨hlt, hget⟩ := rbAllInternals_getElem_of_edge A.length (edgeListRaw A) hr' hj
          rw [← hget]; exact List.getElem_mem hlt
        refine ⟨ht, by simp, ?_, ?_, ?_, ?_⟩
      · simpa [hv0b] using hmem_all (r' := f) (by omega) hk0_lt
      · simpa [hv0a] using hmem_all (r' := f) (by omega) (by omega : k0 < _)
      · simpa [he1] using hmem_all hg_lt' (by omega : off + 1 < _)
      · simpa [he0] using hmem_all hg_lt' (by omega : off < _)
      · simpa [hv2a] using hmem_all (r' := f) (by omega) (by omega : k2 < _)
      · simpa [hv2b] using hmem_all (r' := f) (by omega) hk2_lt
      · simpa [show rbXBase m c f + 32 + 4 = rbXBase m c f + 36 by omega, he5] using
          hmem_all hg_lt' (by omega : off + 5 < _)
      · simpa [show rbXBase m c f + 32 - 4 = rbXBase m c f + 28 by omega, he4] using
          hmem_all hg_lt' (by omega : off + 4 < _)
      · have h1 : ((rbXBase m c f + 16, rbDBar m g - 4), false) ∈
            ({(rbEdgeInternals A.length (edgeListRaw A) (c % (edgeListRaw A).length))[k1]'(by
                omega),
              (rbEdgeInternals A.length (edgeListRaw A) (c % (edgeListRaw A).length))[k1 + 1]'
                hk1_lt} : Set RBTag) := by
          rw [hs1]; exact Set.mem_insert _ _
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        rcases h1 with h1 | h1
        · rw [h1]; exact hmem_all (Nat.mod_lt c (by omega)) (by omega)
        · rw [h1]; exact hmem_all (Nat.mod_lt c (by omega)) hk1_lt
      · have h1 : ((rbXBase m c f + 16, rbDBar m g + 4), false) ∈
            ({(rbEdgeInternals A.length (edgeListRaw A) (c % (edgeListRaw A).length))[k1]'(by
                omega),
              (rbEdgeInternals A.length (edgeListRaw A) (c % (edgeListRaw A).length))[k1 + 1]'
                hk1_lt} : Set RBTag) := by
          rw [hs1]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        rcases h1 with h1 | h1
        · rw [h1]; exact hmem_all (Nat.mod_lt c (by omega)) (by omega)
        · rw [h1]; exact hmem_all (Nat.mod_lt c (by omega)) hk1_lt
      · simpa [show rbXBase m c f + 16 + 4 = rbXBase m c f + 20 by omega, he3] using
          hmem_all hg_lt' (by omega : off + 3 < _)
      · simpa [show rbXBase m c f + 16 - 4 = rbXBase m c f + 12 by omega, he2] using
          hmem_all hg_lt' (by omega : off + 2 < _)
      · have h1 : ((rbXBase m c f + 48, rbDBar m g - 4), false) ∈
            ({(rbEdgeInternals A.length (edgeListRaw A) (c % (edgeListRaw A).length))[k3]'(by
                omega),
              (rbEdgeInternals A.length (edgeListRaw A) (c % (edgeListRaw A).length))[k3 + 1]'
                hk3_lt} : Set RBTag) := by
          rw [hs3]; exact Set.mem_insert _ _
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        rcases h1 with h1 | h1
        · rw [h1]; exact hmem_all (Nat.mod_lt c (by omega)) (by omega)
        · rw [h1]; exact hmem_all (Nat.mod_lt c (by omega)) hk3_lt
      · have h1 : ((rbXBase m c f + 48, rbDBar m g + 4), false) ∈
            ({(rbEdgeInternals A.length (edgeListRaw A) (c % (edgeListRaw A).length))[k3]'(by
                omega),
              (rbEdgeInternals A.length (edgeListRaw A) (c % (edgeListRaw A).length))[k3 + 1]'
                hk3_lt} : Set RBTag) := by
          rw [hs3]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        rcases h1 with h1 | h1
        · rw [h1]; exact hmem_all (Nat.mod_lt c (by omega)) (by omega)
        · rw [h1]; exact hmem_all (Nat.mod_lt c (by omega)) hk3_lt
      · simpa [show rbXBase m c f + 48 + 4 = rbXBase m c f + 52 by omega, he7] using
          hmem_all hg_lt' (by omega : off + 7 < _)
      · simpa [show rbXBase m c f + 48 - 4 = rbXBase m c f + 44 by omega, he6] using
          hmem_all hg_lt' (by omega : off + 6 < _)
    refine ⟨hvalid, fun i j hij ↦ ?_⟩
    have hi_meta : i.1 < crMeta.length := by omega
    have hj_meta : j.1 < crMeta.length := by omega
    let qi := crMeta[i.1]'hi_meta
    let qj := crMeta[j.1]'hj_meta
    have hq_ne : qi ≠ qj := fun h ↦
      hij (Fin.ext ((List.Nodup.getElem_inj_iff hmeta_nodup).mp h))
    have hci : (rbCrossingsFin A)[i] =
        mkFinCr (rbXBase m qi.1.1.1 qi.1.1.2 + qi.2) (rbDBar m qi.1.2) := by
      simp only [Fin.getElem_fin, hmeta_map, List.getElem_map, qi]
    have hcj : (rbCrossingsFin A)[j] =
        mkFinCr (rbXBase m qj.1.1.1 qj.1.1.2 + qj.2) (rbDBar m qj.1.2) := by
      simp only [Fin.getElem_fin, hmeta_map, List.getElem_map, qj]
    have hmi := hmeta_mem qi (List.getElem_mem hi_meta)
    have hmj := hmeta_mem qj (List.getElem_mem hj_meta)
    have hq_bounds : ∀ q ∈ crMeta, q.1.1.2 < m ∧ q.1.2 < m := by
      intro q hq
      have ht := (hmeta_mem q hq).1
      simp only [rbCrossingTriples_eq] at ht
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨c, _, f, _, g, ⟨hg_lt, ⟨hfg, _⟩, _⟩, heq⟩ := ht
      rw [← heq]; dsimp only; exact ⟨by omega, hg_lt⟩
    obtain ⟨hfi, hgi⟩ := hq_bounds qi (List.getElem_mem hi_meta)
    obtain ⟨hfj, hgj⟩ := hq_bounds qj (List.getElem_mem hj_meta)
    -- Decode `(c, f, g, off)` from the center `(xw, dg)`!
    have hq_eq_of_center :
        rbXBase m qi.1.1.1 qi.1.1.2 + qi.2 = rbXBase m qj.1.1.1 qj.1.1.2 + qj.2 →
        rbDBar m qi.1.2 = rbDBar m qj.1.2 → qi = qj := by
      set ci := qi.1.1.1; set fi := qi.1.1.2; set gi := qi.1.2; set oi := qi.2
      set cj := qj.1.1.1; set fj := qj.1.1.2; set gj := qj.1.2; set oj := qj.2
      intro hx hd
      have hgi_eq : gi = gj := by simp only [rbDBar_eq] at hd; omega
      have hoi_mem : oi ∈ ({0, 16, 32, 48} : Set ℕ) := hmi.2.1
      have hoj_mem : oj ∈ ({0, 16, 32, 48} : Set ℕ) := hmj.2.1
      have hi_le : oi ≤ 48 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hoi_mem
        rcases hoi_mem with h | h | h | h <;> omega
      have hj_le : oj ≤ 48 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hoj_mem
        rcases hoj_mem with h | h | h | h <;> omega
      have hoff_i : 100 * (fi + 1) + oi < rbWidth m := by simp only [rbWidth_eq]; omega
      have hoff_j : 100 * (fj + 1) + oj < rbWidth m := by simp only [rbWidth_eq]; omega
      have hci_eq : ci = cj := by
        have h1 := rbStrip_div (m := m) (c := ci) hoff_i
        have h2 := rbStrip_div (m := m) (c := cj) hoff_j
        simp only [rbXBase_eq] at hx
        rw [← h1, ← h2]
        have hsum : ci * rbWidth m + (100 * (fi + 1) + oi) =
            cj * rbWidth m + (100 * (fj + 1) + oj) := by omega
        rw [hsum]
      have hmod_eq : 100 * (fi + 1) + oi = 100 * (fj + 1) + oj := by
        simp only [rbXBase_eq] at hx; rw [hci_eq] at hx; omega
      have hfi_eq : fi = fj := by omega
      have hoff_eq : oi = oj := by omega
      exact Prod.ext (Prod.ext (Prod.ext hci_eq hfi_eq) hgi_eq) hoff_eq
    have htag_eq : ∀ {x₁ d₁ x₂ d₂ : ℕ},
        ((x₁, d₁), false) ∈ allInt → ((x₂, d₂), false) ∈ allInt →
        (⟨rbFindVert A.length allInt x₁ d₁ % V, Nat.mod_lt _ hVpos⟩ : Fin V) =
        ⟨rbFindVert A.length allInt x₂ d₂ % V, Nat.mod_lt _ hVpos⟩ →
        x₁ = x₂ ∧ d₁ = d₂ := by
      intro x₁ d₁ x₂ d₂ hm1 hm2 heq
      have ht1 := hcr_tag hm1
      have ht2 := hcr_tag hm2
      have hval : (⟨rbFindVert A.length allInt x₁ d₁ % V, Nat.mod_lt _ hVpos⟩ : Fin V).1 -
            A.length =
          (⟨rbFindVert A.length allInt x₂ d₂ % V, Nat.mod_lt _ hVpos⟩ : Fin V).1 - A.length :=
        congrArg (fun u : Fin V ↦ u.1 - A.length) heq
      have htag : (((x₁, d₁), false) : RBTag) = ((x₂, d₂), false) := by
        rw [← ht1, ← ht2]; congr 1
      simpa using htag
    rw [hci, hcj]
    set xi := rbXBase m qi.1.1.1 qi.1.1.2 + qi.2
    set di := rbDBar m qi.1.2
    set xj := rbXBase m qj.1.1.1 qj.1.1.2 + qj.2
    set dj := rbDBar m qj.1.2
    have hdi_ge : 100 ≤ di := by simp only [di, rbDBar_eq]; omega
    have hdj_ge : 100 ≤ dj := by simp only [dj, rbDBar_eq]; omega
    have hxi_ge : 100 ≤ xi := by simp only [xi, rbXBase_eq]; omega
    have hxj_ge : 100 ≤ xj := by simp only [xj, rbXBase_eq]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have p1 := htag_eq hmi.2.2.1 hmj.2.2.1 h1
        exact hq_ne (hq_eq_of_center p1.1 (by omega))
      · have p1 := htag_eq hmi.2.2.1 hmj.2.2.2.1 h1
        have p2 := htag_eq hmi.2.2.2.1 hmj.2.2.1 h2
        omega
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have p1 := htag_eq hmi.2.2.1 hmj.2.2.2.2.1 h1
        have p2 := htag_eq hmi.2.2.2.1 hmj.2.2.2.2.2 h2
        omega
      · have p1 := htag_eq hmi.2.2.1 hmj.2.2.2.2.2 h1
        have p2 := htag_eq hmi.2.2.2.1 hmj.2.2.2.2.1 h2
        omega
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have p1 := htag_eq hmi.2.2.2.2.1 hmj.2.2.1 h1
        have p2 := htag_eq hmi.2.2.2.2.2 hmj.2.2.2.1 h2
        omega
      · have p1 := htag_eq hmi.2.2.2.2.1 hmj.2.2.2.1 h1
        have p2 := htag_eq hmi.2.2.2.2.2 hmj.2.2.1 h2
        omega
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have p1 := htag_eq hmi.2.2.2.2.1 hmj.2.2.2.2.1 h1
        exact hq_ne (hq_eq_of_center (by omega) p1.2)
      · have p1 := htag_eq hmi.2.2.2.2.1 hmj.2.2.2.2.2 h1
        have p2 := htag_eq hmi.2.2.2.2.2 hmj.2.2.2.2.1 h2
        omega
  · -- Prove identical matching membership for every twin pair in `pairs`.
    obtain ⟨eSub, heSub⟩ := exists_subdivMatchingEquiv (toSimpleGraph A) (edgeListFin A)
      (edgeListFin_ne A) (edgeListFin_uniq A) (edgeListFin_cov A) (rbHalfLen A)
    let iso := rbSubdivGraph_iso A
    intro p hp M
    simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨t, ht, rfl | rfl⟩ := hp
    all_goals
      obtain ⟨rf, rg, rr', kv0, kv2, kv1, kv3, kh0, kh1, kh2, kh3,
        _, _, _, hkv0, hkv2, hkv1, hkv3, hkh0, hkh1, hkh2, hkh3,
        he0, he2, he1, he3, hh0, hh1, hh2, hh3⟩ := htriple_spec t ht
      -- Pull `M` back along `iso` and `eSub` to a perfect matching `M0` of `toSimpleGraph A`.
      let eIso :
          PerfectMatchingEdges (subdivGraph (edgeListFin A) (edgeListFin_ne A) (rbHalfLen A)) ≃
          PerfectMatchingEdges (rbSubdivGraph A) :=
        perfectMatchingEdgesEquivOfIso iso
      let M0 : PerfectMatchingEdges (toSimpleGraph A) := eSub.symm (eIso.symm M)
      have hM_mem : ∀ (r : Fin (edgeListFin A).length) (k : Fin (2 * rbHalfLen A r + 1)),
          Sym2.map (rbVertEquiv A) (pathEdge (edgeListFin A) (rbHalfLen A) r k) ∈ M.1 ↔
            (if k.1 % 2 = 0 then s((edgeListFin A)[r].1, (edgeListFin A)[r].2) ∈ M0.1
             else s((edgeListFin A)[r].1, (edgeListFin A)[r].2) ∉ M0.1) := by
        intro r k
        have hback : M = eIso (eSub M0) := by simp [M0]
        rw [hback]
        have hiso_mem :
            ∀ e, Sym2.map (rbVertEquiv A) e ∈ (eIso (eSub M0)).1 ↔ e ∈ (eSub M0).1 := by
          intro e
          have hfun : (iso : _ → _) = rbVertEquiv A := funext (rbSubdivGraph_iso_apply A)
          rw [← hfun]
          exact mem_perfectMatchingEdgesEquivOfIso iso (eSub M0) e
        rw [hiso_mem, heSub M0 r k]
    · rw [he0, he2, hh0, hh2, hM_mem rf kv0, hM_mem rf kv2, hM_mem rg kh0, hM_mem rg kh2,
        hkv0, hkv2, hkh0, hkh2]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [he1, he3, hh1, hh3, hM_mem rr' kv1, hM_mem rr' kv3, hM_mem rg kh1, hM_mem rg kh3,
        hkv1, hkv3, hkh1, hkh3]
      exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Exact `#PerfMatch` Preservation (Lemma 9, Counting Half)**: for every unweighted graph `A`,
`perfMatchSignedTable (ringBlowupTable A) = (perfMatchTable A : ℤ)`. -/
theorem perfMatchSignedTable_ringBlowupTable (A : UnweightedGraph) :
    perfMatchSignedTable (ringBlowupTable A) = (perfMatchTable A : ℤ) := by
  classical
  simp only [ringBlowupTable_eq]
  by_cases hem : (edgeListRaw A).isEmpty = true
  · simp only [hem, ↓reduceIte]
    have hnil : edgeListRaw A = [] := List.isEmpty_iff.mp hem
    let Z : SignedGraph :=
      (List.range A.length).map fun _ ↦ (List.range A.length).map fun _ ↦ (0 : ℤ)
    have hZlen : Z.length = A.length := by simp [Z]
    have hZentry : ∀ i j : Fin Z.length, signedEntry Z i j = 0 := by
      intro i j
      simp only [signedEntry_eq]
      have hi : i.1 < A.length := by omega
      have hj : j.1 < A.length := by omega
      simp [Z, hi, hj]
    have hZbot : signedToSimpleGraph Z = ⊥ := by
      ext i j; simp [signedToSimpleGraph_adj, hZentry i j]
    have hAbot : toSimpleGraph A = ⊥ := by
      ext i j; simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hmem : s(i, j) ∈ (toSimpleGraph A).edgeSet := hadj
      obtain ⟨r, _⟩ := (edgeListFin_cov A s(i, j)).mp hmem
      have hr := r.2; simp [hnil] at hr
    let iso : toSimpleGraph A ≃g signedToSimpleGraph Z :=
      { toEquiv := finCongr hZlen.symm
        map_rel_iff' := by intro a b; rw [hAbot, hZbot]; simp }
    have hwt : perfMatchSignedTable Z = perfMatchWeightedInt (toSimpleGraph A) (fun _ ↦ 1) := by
      simp only [perfMatchSignedTable_eq]
      exact (perfMatchWeighted_iso iso fun a b hab ↦ by rw [hAbot] at hab; exact hab.elim).symm
    rw [hwt]
    exact perfMatchWeighted_one_eq_count (toSimpleGraph A)
  · have hne : (edgeListRaw A).isEmpty = false := Bool.eq_false_iff.mpr hem
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    change perfMatchSignedTable (buildSignedTable (rbVertCount A)
      (rbSubEdges A.length (edgeListRaw A))
      (rbCrossings A.length (edgeListRaw A) (rbAllInternals A.length (edgeListRaw A)))) = _
    rw [perfMatchSignedTable_buildSignedTable (H := rbSubdivGraph A) (C := rbCrossingsFin A)
      (rbSubdivGraph_adj_iff A) (rbCrossingsFin_length A) (rbCrossingsFin_coords A hne)]
    obtain ⟨pairs, hflat, hdisj, htwin⟩ := rbCrossingsFin_twinPairs A hne
    rw [hflat] at hdisj ⊢
    rw [perfMatchWeightedInt_replaceCrossingsGraph_of_twinPairs (rbSubdivGraph A) pairs hdisj htwin]
    congr 1
    obtain ⟨eSub, _⟩ := exists_subdivMatchingEquiv (toSimpleGraph A) (edgeListFin A)
      (edgeListFin_ne A) (edgeListFin_uniq A) (edgeListFin_cov A) (rbHalfLen A)
    simp only [perfMatchTable, perfMatchCount_eq]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_congr (perfectMatchingEquivEdges (rbSubdivGraph A)),
      Fintype.card_congr (perfectMatchingEquivEdges (toSimpleGraph A))]
    exact Fintype.card_congr
      ((perfectMatchingEdgesEquivOfIso (rbSubdivGraph_iso A)).symm.trans eSub.symm)

end PerfMatchPreservation

end Papers.arxiv_2108_12879
