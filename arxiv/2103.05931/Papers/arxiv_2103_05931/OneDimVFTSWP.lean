module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional 1D `(k, 4 + ε, w)`-VFTSWP of Linear Size `O(k n / ε)`

This module provides a self-contained, unconditional construction under standard Lean axioms of a
`(k, 4 + ε, w)`-vertex fault-tolerant spanner with `O(k n / ε)` edges (and hence `O(k n / ε²)`
edges for `0 < ε ≤ 1`) for any finite set of `n` weighted points on `ℝ`. This discharges the 1D
weighted fault-tolerant spanner subroutine cited from Bhattacharjee–Inkulu (CALDAM 2019,
Theorem 1) in `main.tex` §4 (line 824) for **Theorem 5**.

## Construction

Order the points by nondecreasing vertex weight `w(e 0) ≤ ⋯ ≤ w(e (n - 1))`. With radius factor
`δ = min (ε / 10) (1 / 2)`:
1. Greedily mark a point `p` as *absorbed* if at least `k + 1` previously marked *free* points lie
   within distance `δ · w(p)` of `x(p)`, connecting `p` to `k + 1` such free leaders; otherwise
   mark `p` as *free* (`F`).
2. Connect each free point `p ∈ F` on each side (left/right) to the `k + 1` nearest lower-rank
   free points with weight `≤ w(p) / 3`, and to the `K = (⌈3 / δ⌉₊ + 1)(k + 1)` nearest
   lower-rank free points with weight in `(w(p) / 3, w(p)]`.
3. By a pigeonhole packing bound on intervals of length `(δ / 3) w(p)`, at most `⌈3 / δ⌉₊ (k + 1)`
   free points in the band `(w(p) / 3, w(p)]` lie within distance `w(p)` of `p`, yielding a
   potential bound `d_{G \ S'}(u, v) ≤ 2 w(u) + 2 w(v) + 4 |x(u) - x(v)|` on `F \ S'` and overall
   stretch `≤ 4 + ε` with `O(k n / ε)` edges.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

section OneDimConstruction

variable {ι : Type*} [Fintype ι]

/-- Existence of a bijection `Fin (Fintype.card ι) ≃ ι` ordering elements by nondecreasing weight
`w : ι → ℝ`. -/
private lemma exists_weightOrder (w : ι → ℝ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ i j : Fin (Fintype.card ι), i ≤ j → w (e i) ≤ w (e j) := by
  classical
  let L : List ι := Finset.univ.toList.mergeSort (fun a b ↦ decide (w a ≤ w b))
  have hperm : L.Perm Finset.univ.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr Finset.univ.nodup_toList
  have hlen : L.length = Fintype.card ι := hperm.length_eq.trans (Finset.length_toList Finset.univ)
  have hpw : L.Pairwise (fun a b ↦ w a ≤ w b) :=
    (List.pairwise_mergeSort (l := Finset.univ.toList)
      (le := fun a b ↦ decide (w a ≤ w b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)).imp
      (by intro a b h; simpa using h)
  let f : Fin (Fintype.card ι) → ι := fun i ↦ L.get (i.cast hlen.symm)
  have hinj : Function.Injective f := by
    intro i j hij
    have hidx : i.cast hlen.symm = j.cast hlen.symm :=
      (List.nodup_iff_injective_get.mp hnodup) hij
    exact Fin.ext (by simpa using congrArg Fin.val hidx)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simp⟩
  refine ⟨Equiv.ofBijective f hbij, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_get.mp hpw (i.cast hlen.symm) (j.cast hlen.symm) hlt

section Helpers

variable [DecidableEq ι]

/-- Greedy free-point set construction up to step `m ≤ n`: at step `i`, `e i` enters the free set
iff at most `k` previously added free points lie within distance `δ * w (e i)` of `x (e i)`. -/
private noncomputable def freePrefix (x w : ι → ℝ) (k : ℕ) (δ : ℝ)
    (e : Fin (Fintype.card ι) ≃ ι) : ℕ → Finset ι
  | 0 => ∅
  | m + 1 =>
    if hm : m < Fintype.card ι then
      let prev := freePrefix x w k δ e m
      let p := e ⟨m, hm⟩
      let near := prev.filter (fun z ↦ |x z - x p| ≤ δ * w p)
      if k + 1 ≤ near.card then prev else insert p prev
    else
      freePrefix x w k δ e m

private lemma freePrefix_mono (x w : ι → ℝ) (k : ℕ) (δ : ℝ) (e : Fin (Fintype.card ι) ≃ ι) :
    ∀ m₁ m₂, m₁ ≤ m₂ → freePrefix x w k δ e m₁ ⊆ freePrefix x w k δ e m₂ := by
  intro m₁ m₂ hle
  induction hle with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    refine ih.trans ?_
    simp only [freePrefix]
    split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _

private lemma freePrefix_subset_lt (x w : ι → ℝ) (k : ℕ) (δ : ℝ)
    (e : Fin (Fintype.card ι) ≃ ι) :
    ∀ m z, z ∈ freePrefix x w k δ e m → (e.symm z).val < m := by
  intro m
  induction m with
  | zero => intro z hz; simp [freePrefix] at hz
  | succ m ih =>
    intro z hz
    simp only [freePrefix] at hz
    split_ifs at hz with hm hcard
    · exact Nat.lt_succ_of_lt (ih z hz)
    · rcases Finset.mem_insert.mp hz with rfl | hprev
      · simp
      · exact Nat.lt_succ_of_lt (ih z hprev)
    · exact Nat.lt_succ_of_lt (ih z hz)

private lemma mem_freePrefix_iff_of_lt (x w : ι → ℝ) (k : ℕ) (δ : ℝ)
    (e : Fin (Fintype.card ι) ≃ ι) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {z : ι}
    (hzlt : (e.symm z).val < m₁) :
    z ∈ freePrefix x w k δ e m₂ ↔ z ∈ freePrefix x w k δ e m₁ := by
  constructor
  · intro hz
    induction hle with
    | refl => exact hz
    | @step m hml ih =>
      apply ih
      simp only [freePrefix] at hz
      split_ifs at hz with hm hcard
      · exact hz
      · rcases Finset.mem_insert.mp hz with rfl | hprev
        · exfalso
          have hval : (e.symm (e ⟨m, hm⟩)).val = m := by simp
          have hlt_m : m < m₁ := by simpa [hval] using hzlt
          exact Nat.not_lt.mpr hml hlt_m
        · exact hprev
      · exact hz
  · exact fun hz ↦ freePrefix_mono x w k δ e m₁ m₂ hle hz

private lemma freeSet_sparsity (x w : ι → ℝ) (k : ℕ) (δ : ℝ)
    (e : Fin (Fintype.card ι) ≃ ι) :
    let F := freePrefix x w k δ e (Fintype.card ι)
    ∀ p ∈ F, (F.filter (fun z ↦ (e.symm z).val < (e.symm p).val ∧
      |x z - x p| ≤ δ * w p)).card ≤ k := by
  intro F p hpF
  set m := (e.symm p).val
  have hm : m < Fintype.card ι := (e.symm p).isLt
  have hp_eq : e ⟨m, hm⟩ = p := e.apply_symm_apply p
  have hp_in_succ : p ∈ freePrefix x w k δ e (m + 1) :=
    (mem_freePrefix_iff_of_lt x w k δ e (Nat.succ_le_of_lt hm) (Nat.lt_succ_self m)).mp hpF
  have hp_not_in_m : p ∉ freePrefix x w k δ e m := fun h ↦
    lt_irrefl m (freePrefix_subset_lt x w k δ e m p h)
  have hlt_card :
      ((freePrefix x w k δ e m).filter (fun z ↦ |x z - x p| ≤ δ * w p)).card < k + 1 := by
    by_contra hge
    push Not at hge
    have hstep : freePrefix x w k δ e (m + 1) = freePrefix x w k δ e m := by
      simp only [freePrefix, hm, ↓reduceDIte, hp_eq, hge, ↓reduceIte]
    exact hp_not_in_m (hstep ▸ hp_in_succ)
  have hfilter_eq :
      F.filter (fun z ↦ (e.symm z).val < m ∧ |x z - x p| ≤ δ * w p) =
      (freePrefix x w k δ e m).filter (fun z ↦ |x z - x p| ≤ δ * w p) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hzF, hzlt, hdist⟩
      exact ⟨(mem_freePrefix_iff_of_lt x w k δ e hm.le hzlt).mp hzF, hdist⟩
    · rintro ⟨hzm, hdist⟩
      exact ⟨freePrefix_mono x w k δ e m (Fintype.card ι) hm.le hzm,
        freePrefix_subset_lt x w k δ e m z hzm, hdist⟩
  rw [hfilter_eq]
  omega

private lemma absorbed_leaders (x w : ι → ℝ) (k : ℕ) (δ : ℝ)
    (e : Fin (Fintype.card ι) ≃ ι) :
    let F := freePrefix x w k δ e (Fintype.card ι)
    ∀ p ∉ F, k + 1 ≤ (F.filter (fun z ↦ (e.symm z).val < (e.symm p).val ∧
      |x z - x p| ≤ δ * w p)).card := by
  intro F p hpnotF
  set m := (e.symm p).val
  have hm : m < Fintype.card ι := (e.symm p).isLt
  have hp_eq : e ⟨m, hm⟩ = p := e.apply_symm_apply p
  have hp_not_succ : p ∉ freePrefix x w k δ e (m + 1) := fun h ↦
    hpnotF (freePrefix_mono x w k δ e (m + 1) (Fintype.card ι) (Nat.succ_le_of_lt hm) h)
  have hge : k + 1 ≤
      ((freePrefix x w k δ e m).filter (fun z ↦ |x z - x p| ≤ δ * w p)).card := by
    by_contra hlt
    push Not at hlt
    have hnot : ¬ k + 1 ≤
        ((freePrefix x w k δ e m).filter (fun z ↦ |x z - x p| ≤ δ * w p)).card :=
      not_le.mpr hlt
    have hstep : freePrefix x w k δ e (m + 1) = insert p (freePrefix x w k δ e m) := by
      simp only [freePrefix, hm, ↓reduceDIte, hp_eq, hnot, ↓reduceIte]
    exact hp_not_succ (hstep ▸ Finset.mem_insert_self p _)
  have hfilter_eq :
      F.filter (fun z ↦ (e.symm z).val < m ∧ |x z - x p| ≤ δ * w p) =
      (freePrefix x w k δ e m).filter (fun z ↦ |x z - x p| ≤ δ * w p) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hzF, hzlt, hdist⟩
      exact ⟨(mem_freePrefix_iff_of_lt x w k δ e hm.le hzlt).mp hzF, hdist⟩
    · rintro ⟨hzm, hdist⟩
      exact ⟨freePrefix_mono x w k δ e m (Fintype.card ι) hm.le hzm,
        freePrefix_subset_lt x w k δ e m z hzm, hdist⟩
  rw [hfilter_eq]
  exact hge

/-- Packing bound on free points in the right band `[x p, x p + w p]` with weight
`w r > w p / 3`: at most `⌈3 / δ⌉₊ * (k + 1)` such lower-rank free points exist. -/
private lemma freeBand_right_card_le {x w : ι → ℝ} {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (e : Fin (Fintype.card ι) ≃ ι)
    (p : ι) (hwp : 0 < w p) :
    let F := freePrefix x w k δ e (Fintype.card ι)
    (F.filter (fun r ↦ (e.symm r).val < (e.symm p).val ∧
      (1 / 3 : ℝ) * w p < w r ∧ x p ≤ x r ∧ x r ≤ x p + w p)).card ≤
      Nat.ceil (3 / δ) * (k + 1) := by
  intro F
  set B := F.filter (fun r ↦ (e.symm r).val < (e.symm p).val ∧
    (1 / 3 : ℝ) * w p < w r ∧ x p ≤ x r ∧ x r ≤ x p + w p)
  set N := Nat.ceil (3 / δ)
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  set step : ℝ := (δ / 3) * w p
  have hstep_pos : 0 < step := by positivity
  let cell (t : Fin N) : Finset ι :=
    B.filter (fun r ↦ x p + (t.val : ℝ) * step ≤ x r ∧ x r ≤ x p + ((t.val : ℝ) + 1) * step)
  have hcover : B ⊆ Finset.univ.biUnion cell := by
    intro r hr
    rw [Finset.mem_biUnion]
    have hrB := (Finset.mem_filter.mp hr).2
    have hxr_lo : x p ≤ x r := hrB.2.2.1
    have hxr_hi : x r ≤ x p + w p := hrB.2.2.2
    have hq_nn : 0 ≤ (x r - x p) / step := div_nonneg (sub_nonneg.mpr hxr_lo) hstep_pos.le
    set q := Nat.floor ((x r - x p) / step)
    by_cases hqN : q < N
    · refine ⟨⟨q, hqN⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hr, ?_, ?_⟩⟩
      · have h1 : (q : ℝ) ≤ (x r - x p) / step := Nat.floor_le hq_nn
        have h2 := (le_div_iff₀ hstep_pos).mp h1
        linarith
      · have h1 : (x r - x p) / step < (q : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 := (div_lt_iff₀ hstep_pos).mp h1
        linarith
    · refine ⟨⟨N - 1, Nat.sub_lt hN_pos one_pos⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hr, ?_, ?_⟩⟩
      · have hNq : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast not_lt.mp hqN
        have h1 : (N : ℝ) - 1 ≤ (q : ℝ) := by linarith
        have h2 : (q : ℝ) ≤ (x r - x p) / step := Nat.floor_le hq_nn
        have h3 := (le_div_iff₀ hstep_pos).mp (h1.trans h2)
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt hN_pos)
        rw [hcast]
        linarith
      · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt hN_pos)
          linarith
        rw [hcast]
        have hN_ge : 3 / δ ≤ (N : ℝ) := Nat.le_ceil _
        have hmul : w p ≤ (N : ℝ) * step := by
          have : (3 / δ) * step = w p := by
            dsimp only [step]
            field_simp [ne_of_gt hδ]
          nlinarith
        linarith
  have hcell_le : ∀ t : Fin N, (cell t).card ≤ k + 1 := by
    intro t
    by_cases hne : (cell t).Nonempty
    · obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (cell t) (fun z ↦ (e.symm z).val) hne
      have huB := (Finset.mem_filter.mp hu).1
      have huF : u ∈ F := (Finset.mem_filter.mp huB).1
      have huw : (1 / 3 : ℝ) * w p < w u := (Finset.mem_filter.mp huB).2.2.1
      have hu_rng := (Finset.mem_filter.mp hu).2
      have hsub : (cell t).erase u ⊆
          F.filter (fun z ↦ (e.symm z).val < (e.symm u).val ∧ |x z - x u| ≤ δ * w u) := by
        intro z hz
        obtain ⟨hzu, hzt⟩ := Finset.mem_erase.mp hz
        have hzB := (Finset.mem_filter.mp hzt).1
        have hzF : z ∈ F := (Finset.mem_filter.mp hzB).1
        have hz_rng := (Finset.mem_filter.mp hzt).2
        refine Finset.mem_filter.mpr ⟨hzF, ?_, ?_⟩
        · have hle : (e.symm z).val ≤ (e.symm u).val := hmax z hzt
          have hne_val : (e.symm z).val ≠ (e.symm u).val := fun h ↦
            hzu (e.symm.injective (Fin.ext h))
          omega
        · have hdiff : |x z - x u| ≤ step := by
            rw [abs_le]
            constructor <;> linarith [hz_rng.1, hz_rng.2, hu_rng.1, hu_rng.2]
          have hstep_le : step ≤ δ * w u := by
            dsimp only [step]
            nlinarith
          exact hdiff.trans hstep_le
      have hcard_er : ((cell t).erase u).card ≤ k :=
        (Finset.card_le_card hsub).trans (freeSet_sparsity x w k δ e u huF)
      have hcard_eq : ((cell t).erase u).card + 1 = (cell t).card :=
        Finset.card_erase_add_one hu
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  calc B.card ≤ (Finset.univ.biUnion cell).card := Finset.card_le_card hcover
    _ ≤ ∑ t : Fin N, (cell t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin N, (k + 1) := Finset.sum_le_sum fun t _ ↦ hcell_le t
    _ = N * (k + 1) := by simp

/-- Symmetric packing bound on the left band `[x p - w p, x p]`. -/
private lemma freeBand_left_card_le {x w : ι → ℝ} {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (e : Fin (Fintype.card ι) ≃ ι)
    (p : ι) (hwp : 0 < w p) :
    let F := freePrefix x w k δ e (Fintype.card ι)
    (F.filter (fun r ↦ (e.symm r).val < (e.symm p).val ∧
      (1 / 3 : ℝ) * w p < w r ∧ x p - w p ≤ x r ∧ x r ≤ x p)).card ≤
      Nat.ceil (3 / δ) * (k + 1) := by
  have hfree_neg : ∀ m, freePrefix (fun z ↦ -x z) w k δ e m = freePrefix x w k δ e m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [freePrefix, ih]
      by_cases hm : m < Fintype.card ι
      · simp only [hm, ↓reduceDIte]
        set p' := e ⟨m, hm⟩
        have heq_f :
            (freePrefix x w k δ e m).filter (fun z ↦ |-x z - -x p'| ≤ δ * w p') =
            (freePrefix x w k δ e m).filter (fun z ↦ |x z - x p'| ≤ δ * w p') := by
          ext z
          simp only [Finset.mem_filter, neg_sub_neg, abs_sub_comm]
        simp only [heq_f]
      · simp only [hm, ↓reduceDIte]
  have h := freeBand_right_card_le (x := fun z ↦ -x z) (w := w) (k := k) hδ e p hwp
  dsimp only at h ⊢
  rw [hfree_neg] at h
  convert h using 2
  ext r
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h1, h2, h3, by linarith, by linarith⟩

/-- Outgoing neighbor finset of a vertex `p` in our 1D `(k, 4 + ε, w)`-VFTSWP construction. -/
private noncomputable def oneDimOutNeighbors (x w : ι → ℝ) (k : ℕ) (δ : ℝ)
    (e : Fin (Fintype.card ι) ≃ ι) (p : ι) : Finset ι :=
  let F := freePrefix x w k δ e (Fintype.card ι)
  let K := Nat.ceil (3 / δ) * (k + 1) + k + 1
  if p ∈ F then
    let R1 := F.filter (fun r ↦ (e.symm r).val < (e.symm p).val ∧
      w r ≤ (1 / 3 : ℝ) * w p ∧ x p ≤ x r)
    let L1 := F.filter (fun r ↦ (e.symm r).val < (e.symm p).val ∧
      w r ≤ (1 / 3 : ℝ) * w p ∧ x r ≤ x p)
    let R2 := F.filter (fun r ↦ (e.symm r).val < (e.symm p).val ∧
      (1 / 3 : ℝ) * w p < w r ∧ x p ≤ x r)
    let L2 := F.filter (fun r ↦ (e.symm r).val < (e.symm p).val ∧
      (1 / 3 : ℝ) * w p < w r ∧ x r ≤ x p)
    selectMinWeighted x R1 (k + 1) ∪
    selectMinWeighted (fun r ↦ -x r) L1 (k + 1) ∪
    selectMinWeighted x R2 K ∪
    selectMinWeighted (fun r ↦ -x r) L2 K
  else
    let near := F.filter (fun z ↦ (e.symm z).val < (e.symm p).val ∧ |x z - x p| ≤ δ * w p)
    selectMinWeighted w near (k + 1)

private lemma card_oneDimOutNeighbors_le (x w : ι → ℝ) (k : ℕ) (δ : ℝ)
    (e : Fin (Fintype.card ι) ≃ ι) (p : ι) :
    (oneDimOutNeighbors x w k δ e p).card ≤ (2 * Nat.ceil (3 / δ) + 4) * (k + 1) := by
  have hsel : ∀ (f : ι → ℝ) (A : Finset ι) (m : ℕ), (selectMinWeighted f A m).card ≤ m :=
    fun f A m ↦ (card_selectMinWeighted f A m).le.trans (min_le_right _ _)
  dsimp only [oneDimOutNeighbors]
  split_ifs with hp
  · refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add (Finset.card_union_le _ _) le_rfl).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (Finset.card_union_le _ _) le_rfl) le_rfl).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hsel _ _ _) (hsel _ _ _))
      (hsel _ _ _)) (hsel _ _ _)).trans ?_
    linarith
  · exact (hsel _ _ _).trans (Nat.le_mul_of_pos_left _ (by omega))

end Helpers

/-- Edge-count bound for `SimpleGraph.fromRel` built from outgoing neighbor finsets `N`:
`|(fromRel (fun u v ↦ v ∈ N u)).edgeFinset| ≤ ∑ u, (N u).card`. -/
theorem card_edgeFinset_fromRel_finset_le (N : ι → Finset ι)
    [Fintype (SimpleGraph.fromRel (fun u v ↦ v ∈ N u)).edgeSet] :
    (SimpleGraph.fromRel (fun u v ↦ v ∈ N u)).edgeFinset.card ≤ ∑ u : ι, (N u).card := by
  classical
  let G := SimpleGraph.fromRel (fun u v ↦ v ∈ N u)
  let pairs : Finset (ι × ι) := Finset.univ.sigma N |>.map
    ⟨fun s ↦ (s.1, s.2), fun a b h ↦ by
      cases a; cases b; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl⟩
  have hsub : G.edgeFinset ⊆ pairs.image (fun p : ι × ι ↦ s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      simp only [G, SimpleGraph.fromRel_adj] at he
      rw [Finset.mem_image]
      rcases he.2 with hv | hu
      · refine ⟨(u, v), ?_, rfl⟩
        simp only [pairs, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and]
        exact ⟨⟨u, v⟩, hv, rfl⟩
      · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
        simp only [pairs, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and]
        exact ⟨⟨v, u⟩, hu, rfl⟩
  calc G.edgeFinset.card
      ≤ (pairs.image (fun p : ι × ι ↦ s(p.1, p.2))).card := Finset.card_le_card hsub
    _ ≤ pairs.card := Finset.card_image_le
    _ = ∑ u : ι, (N u).card := by simp [pairs, Finset.card_sigma]

/-- **Unconditional 1D `(k, 4 + ε, w)`-VFTSWP existence with `O(k n / ε)` edges**:
for any finite weighted point set `(x, w)` on `ℝ` (`w ≥ 0`), any `k : ℕ`, and any `0 < ε`, there
exists a simple graph `G` on `ι` that is a `(k, 4 + ε, w)`-VFTSWP with at most
`(2 * ⌈3 / min (ε / 10) (1 / 2)⌉₊ + 4) * (k + 1) * Fintype.card ι` edges. -/
theorem exists_oneDim_vftswp (x w : ι → ℝ) (hw : ∀ p, 0 ≤ w p) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : SimpleGraph ι,
      IsVFTSWP G (fun p q ↦ |x p - x q|) w k (4 + ε) ∧
      ∀ [Fintype G.edgeSet],
        G.edgeFinset.card ≤
          (2 * Nat.ceil (3 / min (ε / 10) (1 / 2)) + 4) * (k + 1) * Fintype.card ι := by
  classical
  obtain ⟨e, he_mono⟩ := exists_weightOrder w
  set δ : ℝ := min (ε / 10) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 10 := min_le_left _ _
  set F := freePrefix x w k δ e (Fintype.card ι)
  set N := oneDimOutNeighbors x w k δ e
  set G : SimpleGraph ι := SimpleGraph.fromRel (fun u v ↦ v ∈ N u)
  have hd0 : ∀ a : ι, |x a - x a| = 0 := fun a ↦ by simp
  have hd_nn : ∀ a b : ι, 0 ≤ |x a - x b| := fun _ _ ↦ abs_nonneg _
  have hd_sym : ∀ a b : ι, |x a - x b| = |x b - x a| := fun a b ↦ abs_sub_comm _ _
  have hd_tri : ∀ a b c : ι, |x a - x c| ≤ |x a - x b| + |x b - x c| :=
    fun a b c ↦ abs_sub_le (x a) (x b) (x c)
  have hrank_le : ∀ a b : ι, (e.symm a).val ≤ (e.symm b).val → w a ≤ w b := by
    intro a b h
    simpa only [Equiv.apply_symm_apply] using he_mono (e.symm a) (e.symm b) h
  refine ⟨G, ?_, ?_⟩
  · rw [isVFTSWP_iff]
    intro S' hS'
    let ew := weightedPointDist (fun a b : ↥(S' : Set ι)ᶜ ↦ |x a.1 - x b.1|) (fun a ↦ w a.1)
    have hew_nn : ∀ ⦃a b : ↥(S' : Set ι)ᶜ⦄, (G.induce (S' : Set ι)ᶜ).Adj a b → 0 ≤ ew a b :=
      fun a b _ ↦ weightedPointDist_nonneg (fun p q ↦ hd_nn p.1 q.1) (fun p ↦ hw p.1) a b
    have hew_sym : ∀ a b : ↥(S' : Set ι)ᶜ, ew a b = ew b a :=
      fun a b ↦ weightedPointDist_symm (fun p q ↦ hd_sym p.1 q.1) (fun p ↦ w p.1) a b
    apply isWeightedTSpanner_of_upper (G := G.induce (S' : Set ι)ᶜ)
      (d := fun a b : ↥(S' : Set ι)ᶜ ↦ |x a.1 - x b.1|) (w := fun a : ↥(S' : Set ι)ᶜ ↦ w a.1)
      (t := 4 + ε) (fun a ↦ hd0 a.1) (fun a b ↦ hd_nn a.1 b.1)
      (fun a b c ↦ hd_tri a.1 b.1 c.1) (fun a ↦ hw a.1)
    -- Step 1: Potential bound on free surviving points `u, v ∈ F \ S'`.
    have hfree_bound : ∀ s : ℕ, ∀ u v : ↥(S' : Set ι)ᶜ,
        u.1 ∈ F → v.1 ∈ F → (e.symm u.1).val + (e.symm v.1).val ≤ s →
        (G.induce (S' : Set ι)ᶜ).Reachable u v ∧
          graphWeightedDist (G.induce (S' : Set ι)ᶜ) ew u v ≤
          2 * w u.1 + 2 * w v.1 + 4 * |x u.1 - x v.1| := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro u v huF hvF hsum
        by_cases huv : u = v
        · subst huv
          refine ⟨SimpleGraph.Reachable.refl u, ?_⟩
          have hle := graphWeightedDist_le_walkWeight hew_nn
            (SimpleGraph.Walk.nil (G := G.induce (S' : Set ι)ᶜ) (u := u))
          simp only [walkWeight_nil, sub_self, abs_zero, mul_zero, add_zero] at hle ⊢
          linarith [hw u.1]
        -- Helper for the oriented case `rank v < rank u` (both `x u ≤ x v` and `x v ≤ x u`).
        have horiented : ∀ a b : ↥(S' : Set ι)ᶜ,
            a.1 ∈ F → b.1 ∈ F → a ≠ b →
            (e.symm b.1).val < (e.symm a.1).val →
            (e.symm a.1).val + (e.symm b.1).val ≤ s →
            (G.induce (S' : Set ι)ᶜ).Reachable a b ∧
              graphWeightedDist (G.induce (S' : Set ι)ᶜ) ew a b ≤
              2 * w a.1 + 2 * w b.1 + 4 * |x a.1 - x b.1| := by
          intro a b haF hbF hab hlt hsum_ab
          have hwa_ge : w b.1 ≤ w a.1 := hrank_le b.1 a.1 hlt.le
          have hStep : ∀ (r : ι), r ∈ F → r ∉ S' → G.Adj a.1 r →
              (e.symm r).val < (e.symm a.1).val →
              |x a.1 - x r| + |x r - x b.1| = |x a.1 - x b.1| →
              (3 * w r ≤ w a.1 ∨ 2 * w a.1 ≤ 3 * |x a.1 - x r|) →
              (G.induce (S' : Set ι)ᶜ).Reachable a b ∧
                graphWeightedDist (G.induce (S' : Set ι)ᶜ) ew a b ≤
                2 * w a.1 + 2 * w b.1 + 4 * |x a.1 - x b.1| := by
            intro r hrF hrS' har hrlt hcol hcond
            let r' : ↥(S' : Set ι)ᶜ := ⟨r, hrS'⟩
            have h1hop := weightedDist_induce_le_one_hop (d := fun p q ↦ |x p - x q|)
              (w := w) hd_nn hw (F := S') (p := a) (q := r') har
            have hih := ih ((e.symm r).val + (e.symm b.1).val) (by omega) r' b hrF hbF le_rfl
            refine ⟨h1hop.1.trans hih.1, ?_⟩
            have htri := graphWeightedDist_triangle hew_nn h1hop.1 hih.1
            have har_ne : a.1 ≠ r := G.ne_of_adj har
            have hdw : weightedPointDist (fun p q ↦ |x p - x q|) w a.1 r =
                w a.1 + |x a.1 - x r| + w r := weightedPointDist_of_ne har_ne
            have hwr_le : w r ≤ w a.1 := hrank_le r a.1 hrlt.le
            rcases hcond with hlight | hfar
            · linarith [h1hop.2, hih.2, htri, hdw, hcol, hlight, abs_nonneg (x a.1 - x r)]
            · linarith [h1hop.2, hih.2, htri, hdw, hcol, hfar, hwr_le, abs_nonneg (x a.1 - x r)]
          rcases le_total (x a.1) (x b.1) with hle_x | hge_x
          · -- Right direction: `x a ≤ x b`.
            by_cases hband : w b.1 ≤ (1 / 3 : ℝ) * w a.1
            · set R1 := F.filter (fun r ↦ (e.symm r).val < (e.symm a.1).val ∧
                w r ≤ (1 / 3 : ℝ) * w a.1 ∧ x a.1 ≤ x r)
              set A1 := selectMinWeighted x R1 (k + 1)
              have hbR1 : b.1 ∈ R1 := Finset.mem_filter.mpr ⟨hbF, hlt, hband, hle_x⟩
              have hA1_sub_N : A1 ⊆ N a.1 := by
                intro r hr
                dsimp only [N, oneDimOutNeighbors]
                split_ifs with h
                · simp only [Finset.mem_union]
                  exact Or.inl (Or.inl (Or.inl hr))
                · exact absurd haF h
              by_cases hbA1 : b.1 ∈ A1
              · have hadj : G.Adj a.1 b.1 :=
                  ⟨fun h ↦ hab (Subtype.ext h), Or.inl (hA1_sub_N hbA1)⟩
                have h1 := weightedDist_induce_le_one_hop (d := fun p q ↦ |x p - x q|)
                  (w := w) hd_nn hw (F := S') (p := a) (q := b) hadj
                refine ⟨h1.1, h1.2.trans ?_⟩
                rw [weightedPointDist_of_ne (fun h ↦ hab (Subtype.ext h))]
                linarith [hw a.1, hw b.1, abs_nonneg (x a.1 - x b.1)]
              · have hcardA1 : A1.card = k + 1 := by
                  rw [card_selectMinWeighted]
                  have hgt : k + 1 ≤ R1.card := by
                    by_contra hlt_c
                    have hsel : A1 = R1 := selectMinWeighted_of_card_le (le_of_not_ge hlt_c)
                    exact hbA1 (hsel ▸ hbR1)
                  exact min_eq_right hgt
                have hne_diff : (A1 \ S').Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]
                  intro hemp
                  have hsub : A1 ⊆ S' := Finset.sdiff_eq_empty_iff_subset.mp hemp
                  have := Finset.card_le_card hsub
                  omega
                obtain ⟨r, hr⟩ := hne_diff
                obtain ⟨hrA1, hrS'⟩ := Finset.mem_sdiff.mp hr
                have hrR1 : r ∈ R1 := selectMinWeighted_subset x R1 (k + 1) hrA1
                obtain ⟨hrF, hrlt, hrw, hrx_lo⟩ := Finset.mem_filter.mp hrR1
                have hrx_hi : x r ≤ x b.1 := selectMinWeighted_le hrA1 hbR1 hbA1
                have har_ne : a.1 ≠ r := fun h ↦ lt_irrefl _ (h ▸ hrlt)
                have hadj : G.Adj a.1 r := ⟨har_ne, Or.inl (hA1_sub_N hrA1)⟩
                refine hStep r hrF hrS' hadj hrlt ?_ (Or.inl (by linarith))
                rw [abs_sub_comm (x a.1) (x r), abs_sub_comm (x r) (x b.1),
                  abs_sub_comm (x a.1) (x b.1),
                  abs_of_nonneg (sub_nonneg.mpr hrx_lo),
                  abs_of_nonneg (sub_nonneg.mpr hrx_hi),
                  abs_of_nonneg (sub_nonneg.mpr hle_x)]
                ring
            · push Not at hband
              have hwa_pos : 0 < w a.1 := by linarith [hw b.1]
              set K := Nat.ceil (3 / δ) * (k + 1) + k + 1
              set R2 := F.filter (fun r ↦ (e.symm r).val < (e.symm a.1).val ∧
                (1 / 3 : ℝ) * w a.1 < w r ∧ x a.1 ≤ x r)
              set A2 := selectMinWeighted x R2 K
              have hbR2 : b.1 ∈ R2 := Finset.mem_filter.mpr ⟨hbF, hlt, hband, hle_x⟩
              have hA2_sub_N : A2 ⊆ N a.1 := by
                intro r hr
                dsimp only [N, oneDimOutNeighbors]
                split_ifs with h
                · simp only [Finset.mem_union]
                  exact Or.inl (Or.inr hr)
                · exact absurd haF h
              by_cases hbA2 : b.1 ∈ A2
              · have hadj : G.Adj a.1 b.1 :=
                  ⟨fun h ↦ hab (Subtype.ext h), Or.inl (hA2_sub_N hbA2)⟩
                have h1 := weightedDist_induce_le_one_hop (d := fun p q ↦ |x p - x q|)
                  (w := w) hd_nn hw (F := S') (p := a) (q := b) hadj
                refine ⟨h1.1, h1.2.trans ?_⟩
                rw [weightedPointDist_of_ne (fun h ↦ hab (Subtype.ext h))]
                linarith [hw a.1, hw b.1, abs_nonneg (x a.1 - x b.1)]
              · have hcardA2 : A2.card = K := by
                  rw [card_selectMinWeighted]
                  have hgt : K ≤ R2.card := by
                    by_contra hlt_c
                    have hsel : A2 = R2 := selectMinWeighted_of_card_le (le_of_not_ge hlt_c)
                    exact hbA2 (hsel ▸ hbR2)
                  exact min_eq_right hgt
                set Band := F.filter (fun r ↦ (e.symm r).val < (e.symm a.1).val ∧
                  (1 / 3 : ℝ) * w a.1 < w r ∧ x a.1 ≤ x r ∧ x r ≤ x a.1 + w a.1)
                have hBand_card : Band.card ≤ Nat.ceil (3 / δ) * (k + 1) :=
                  freeBand_right_card_le hδ_pos e a.1 hwa_pos
                have hne_diff : (A2 \ (Band ∪ S')).Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]
                  intro hemp
                  have hsub : A2 ⊆ Band ∪ S' := Finset.sdiff_eq_empty_iff_subset.mp hemp
                  have hle1 := (Finset.card_le_card hsub).trans (Finset.card_union_le Band S')
                  omega
                obtain ⟨r, hr⟩ := hne_diff
                obtain ⟨hrA2, hrnot⟩ := Finset.mem_sdiff.mp hr
                have hrnotBand : r ∉ Band := fun h ↦ hrnot (Finset.mem_union_left _ h)
                have hrS' : r ∉ S' := fun h ↦ hrnot (Finset.mem_union_right _ h)
                have hrR2 : r ∈ R2 := selectMinWeighted_subset x R2 K hrA2
                obtain ⟨hrF, hrlt, hrw, hrx_lo⟩ := Finset.mem_filter.mp hrR2
                have hrx_hi : x r ≤ x b.1 := selectMinWeighted_le hrA2 hbR2 hbA2
                have hfar : x a.1 + w a.1 < x r := by
                  by_contra hle_f
                  push Not at hle_f
                  exact hrnotBand (Finset.mem_filter.mpr ⟨hrF, hrlt, hrw, hrx_lo, hle_f⟩)
                have har_ne : a.1 ≠ r := fun h ↦ lt_irrefl _ (h ▸ hrlt)
                have hadj : G.Adj a.1 r := ⟨har_ne, Or.inl (hA2_sub_N hrA2)⟩
                have habs_ar : |x a.1 - x r| = x r - x a.1 := by
                  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrx_lo)]
                refine hStep r hrF hrS' hadj hrlt ?_ (Or.inr (by linarith [habs_ar, hfar, hwa_pos]))
                rw [abs_sub_comm (x a.1) (x r), abs_sub_comm (x r) (x b.1),
                  abs_sub_comm (x a.1) (x b.1),
                  abs_of_nonneg (sub_nonneg.mpr hrx_lo),
                  abs_of_nonneg (sub_nonneg.mpr hrx_hi),
                  abs_of_nonneg (sub_nonneg.mpr hle_x)]
                ring
          · -- Left direction: `x b ≤ x a`.
            by_cases hband : w b.1 ≤ (1 / 3 : ℝ) * w a.1
            · set L1 := F.filter (fun r ↦ (e.symm r).val < (e.symm a.1).val ∧
                w r ≤ (1 / 3 : ℝ) * w a.1 ∧ x r ≤ x a.1)
              set A1 := selectMinWeighted (fun r ↦ -x r) L1 (k + 1)
              have hbL1 : b.1 ∈ L1 := Finset.mem_filter.mpr ⟨hbF, hlt, hband, hge_x⟩
              have hA1_sub_N : A1 ⊆ N a.1 := by
                intro r hr
                dsimp only [N, oneDimOutNeighbors]
                split_ifs with h
                · simp only [Finset.mem_union]
                  exact Or.inl (Or.inl (Or.inr hr))
                · exact absurd haF h
              by_cases hbA1 : b.1 ∈ A1
              · have hadj : G.Adj a.1 b.1 :=
                  ⟨fun h ↦ hab (Subtype.ext h), Or.inl (hA1_sub_N hbA1)⟩
                have h1 := weightedDist_induce_le_one_hop (d := fun p q ↦ |x p - x q|)
                  (w := w) hd_nn hw (F := S') (p := a) (q := b) hadj
                refine ⟨h1.1, h1.2.trans ?_⟩
                rw [weightedPointDist_of_ne (fun h ↦ hab (Subtype.ext h))]
                linarith [hw a.1, hw b.1, abs_nonneg (x a.1 - x b.1)]
              · have hcardA1 : A1.card = k + 1 := by
                  rw [card_selectMinWeighted]
                  have hgt : k + 1 ≤ L1.card := by
                    by_contra hlt_c
                    have hsel : A1 = L1 := selectMinWeighted_of_card_le (le_of_not_ge hlt_c)
                    exact hbA1 (hsel ▸ hbL1)
                  exact min_eq_right hgt
                have hne_diff : (A1 \ S').Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]
                  intro hemp
                  have hsub : A1 ⊆ S' := Finset.sdiff_eq_empty_iff_subset.mp hemp
                  have := Finset.card_le_card hsub
                  omega
                obtain ⟨r, hr⟩ := hne_diff
                obtain ⟨hrA1, hrS'⟩ := Finset.mem_sdiff.mp hr
                have hrL1 : r ∈ L1 := selectMinWeighted_subset (fun z ↦ -x z) L1 (k + 1) hrA1
                obtain ⟨hrF, hrlt, hrw, hrx_hi⟩ := Finset.mem_filter.mp hrL1
                have hrx_lo : x b.1 ≤ x r := by
                  have := selectMinWeighted_le (w' := fun z ↦ -x z) hrA1 hbL1 hbA1
                  linarith
                have har_ne : a.1 ≠ r := fun h ↦ lt_irrefl _ (h ▸ hrlt)
                have hadj : G.Adj a.1 r := ⟨har_ne, Or.inl (hA1_sub_N hrA1)⟩
                refine hStep r hrF hrS' hadj hrlt ?_ (Or.inl (by linarith))
                rw [abs_of_nonneg (sub_nonneg.mpr hrx_hi),
                  abs_of_nonneg (sub_nonneg.mpr hrx_lo),
                  abs_of_nonneg (sub_nonneg.mpr hge_x)]
                ring
            · push Not at hband
              have hwa_pos : 0 < w a.1 := by linarith [hw b.1]
              set K := Nat.ceil (3 / δ) * (k + 1) + k + 1
              set L2 := F.filter (fun r ↦ (e.symm r).val < (e.symm a.1).val ∧
                (1 / 3 : ℝ) * w a.1 < w r ∧ x r ≤ x a.1)
              set A2 := selectMinWeighted (fun r ↦ -x r) L2 K
              have hbL2 : b.1 ∈ L2 := Finset.mem_filter.mpr ⟨hbF, hlt, hband, hge_x⟩
              have hA2_sub_N : A2 ⊆ N a.1 := by
                intro r hr
                dsimp only [N, oneDimOutNeighbors]
                split_ifs with h
                · simp only [Finset.mem_union]
                  exact Or.inr hr
                · exact absurd haF h
              by_cases hbA2 : b.1 ∈ A2
              · have hadj : G.Adj a.1 b.1 :=
                  ⟨fun h ↦ hab (Subtype.ext h), Or.inl (hA2_sub_N hbA2)⟩
                have h1 := weightedDist_induce_le_one_hop (d := fun p q ↦ |x p - x q|)
                  (w := w) hd_nn hw (F := S') (p := a) (q := b) hadj
                refine ⟨h1.1, h1.2.trans ?_⟩
                rw [weightedPointDist_of_ne (fun h ↦ hab (Subtype.ext h))]
                linarith [hw a.1, hw b.1, abs_nonneg (x a.1 - x b.1)]
              · have hcardA2 : A2.card = K := by
                  rw [card_selectMinWeighted]
                  have hgt : K ≤ L2.card := by
                    by_contra hlt_c
                    have hsel : A2 = L2 := selectMinWeighted_of_card_le (le_of_not_ge hlt_c)
                    exact hbA2 (hsel ▸ hbL2)
                  exact min_eq_right hgt
                set Band := F.filter (fun r ↦ (e.symm r).val < (e.symm a.1).val ∧
                  (1 / 3 : ℝ) * w a.1 < w r ∧ x a.1 - w a.1 ≤ x r ∧ x r ≤ x a.1)
                have hBand_card : Band.card ≤ Nat.ceil (3 / δ) * (k + 1) :=
                  freeBand_left_card_le hδ_pos e a.1 hwa_pos
                have hne_diff : (A2 \ (Band ∪ S')).Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]
                  intro hemp
                  have hsub : A2 ⊆ Band ∪ S' := Finset.sdiff_eq_empty_iff_subset.mp hemp
                  have hle1 := (Finset.card_le_card hsub).trans (Finset.card_union_le Band S')
                  omega
                obtain ⟨r, hr⟩ := hne_diff
                obtain ⟨hrA2, hrnot⟩ := Finset.mem_sdiff.mp hr
                have hrnotBand : r ∉ Band := fun h ↦ hrnot (Finset.mem_union_left _ h)
                have hrS' : r ∉ S' := fun h ↦ hrnot (Finset.mem_union_right _ h)
                have hrL2 : r ∈ L2 := selectMinWeighted_subset (fun z ↦ -x z) L2 K hrA2
                obtain ⟨hrF, hrlt, hrw, hrx_hi⟩ := Finset.mem_filter.mp hrL2
                have hrx_lo : x b.1 ≤ x r := by
                  have := selectMinWeighted_le (w' := fun z ↦ -x z) hrA2 hbL2 hbA2
                  linarith
                have hfar : x r < x a.1 - w a.1 := by
                  by_contra hge_f
                  push Not at hge_f
                  exact hrnotBand (Finset.mem_filter.mpr ⟨hrF, hrlt, hrw, hge_f, hrx_hi⟩)
                have har_ne : a.1 ≠ r := fun h ↦ lt_irrefl _ (h ▸ hrlt)
                have hadj : G.Adj a.1 r := ⟨har_ne, Or.inl (hA2_sub_N hrA2)⟩
                have habs_ar : |x a.1 - x r| = x a.1 - x r :=
                  abs_of_nonneg (sub_nonneg.mpr hrx_hi)
                refine hStep r hrF hrS' hadj hrlt ?_ (Or.inr (by linarith [habs_ar, hfar, hwa_pos]))
                rw [abs_of_nonneg (sub_nonneg.mpr hrx_hi),
                  abs_of_nonneg (sub_nonneg.mpr hrx_lo),
                  abs_of_nonneg (sub_nonneg.mpr hge_x)]
                ring
        have hne_val : (e.symm u.1).val ≠ (e.symm v.1).val :=
          fun h ↦ huv (Subtype.ext (e.symm.injective (Fin.ext h)))
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · obtain ⟨hr, hdist⟩ := horiented v u hvF huF (Ne.symm huv) hlt (by omega)
          refine ⟨hr.symm, ?_⟩
          rw [graphWeightedDist_comm hew_sym, abs_sub_comm]
          linarith
        · exact horiented u v huF hvF huv hgt hsum
    -- Step 2: Every surviving vertex `p ∉ S'` has a surviving free proxy `z ∈ F \ S'`.
    have hproxy : ∀ p : ↥(S' : Set ι)ᶜ, ∃ z : ↥(S' : Set ι)ᶜ,
        z.1 ∈ F ∧ w z.1 ≤ w p.1 ∧ |x p.1 - x z.1| ≤ δ * w p.1 ∧
        (G.induce (S' : Set ι)ᶜ).Reachable p z ∧
        graphWeightedDist (G.induce (S' : Set ι)ᶜ) ew p z ≤
          (2 + δ) * w p.1 := by
      intro p
      by_cases hpF : p.1 ∈ F
      · refine ⟨p, hpF, le_rfl, ?_, SimpleGraph.Reachable.refl p, ?_⟩
        · simp [mul_nonneg hδ_pos.le (hw p.1)]
        · have hle := graphWeightedDist_le_walkWeight hew_nn
            (SimpleGraph.Walk.nil (G := G.induce (S' : Set ι)ᶜ) (u := p))
          simp only [walkWeight_nil] at hle
          have hnn : 0 ≤ (2 + δ) * w p.1 := mul_nonneg (by linarith) (hw p.1)
          exact hle.trans hnn
      · set near := F.filter (fun z ↦ (e.symm z).val < (e.symm p.1).val ∧
          |x z - x p.1| ≤ δ * w p.1)
        set L := selectMinWeighted w near (k + 1)
        have hnear_card : k + 1 ≤ near.card := absorbed_leaders x w k δ e p.1 hpF
        have hL_card : L.card = k + 1 := by
          rw [card_selectMinWeighted, min_eq_right hnear_card]
        have hne_diff : (L \ S').Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          omega
        obtain ⟨z, hz⟩ := hne_diff
        obtain ⟨hzL, hzS'⟩ := Finset.mem_sdiff.mp hz
        have hznear : z ∈ near := selectMinWeighted_subset w near (k + 1) hzL
        obtain ⟨hzF, hzlt, hzdist⟩ := Finset.mem_filter.mp hznear
        have hpz_ne : p.1 ≠ z := fun h ↦ lt_irrefl _ (h ▸ hzlt)
        have hzN : z ∈ N p.1 := by
          dsimp only [N, oneDimOutNeighbors]
          split_ifs with h
          · exact absurd h hpF
          · exact hzL
        have hadj : G.Adj p.1 z := ⟨hpz_ne, Or.inl hzN⟩
        have h1 := weightedDist_induce_le_one_hop (d := fun a b ↦ |x a - x b|)
          (w := w) hd_nn hw (F := S') (p := p) (q := ⟨z, hzS'⟩) hadj
        have hwz : w z ≤ w p.1 := hrank_le z p.1 hzlt.le
        have hdist' : |x p.1 - x z| ≤ δ * w p.1 := by rwa [abs_sub_comm]
        refine ⟨⟨z, hzS'⟩, hzF, hwz, hdist', h1.1, h1.2.trans ?_⟩
        rw [weightedPointDist_of_ne hpz_ne]
        linarith
    -- Step 3: Combine `p → z_p ⇝ z_q → q`.
    intro p q hpq
    obtain ⟨zp, hzpF, hzp_w, hzp_d, hr_p, hd_p⟩ := hproxy p
    obtain ⟨zq, hzqF, hzq_w, hzq_d, hr_q, hd_q⟩ := hproxy q
    obtain ⟨hr_mid, hd_mid⟩ := hfree_bound ((e.symm zp.1).val + (e.symm zq.1).val)
      zp zq hzpF hzqF le_rfl
    refine ⟨hr_p.trans (hr_mid.trans hr_q.symm), ?_⟩
    have htri1 := graphWeightedDist_triangle hew_nn hr_p (hr_mid.trans hr_q.symm)
    have htri2 := graphWeightedDist_triangle hew_nn hr_mid hr_q.symm
    have hd_q' : graphWeightedDist (G.induce (S' : Set ι)ᶜ) ew zq q ≤
        (2 + δ) * w q.1 := by
      rw [graphWeightedDist_comm hew_sym]
      exact hd_q
    have hxdiff : |x zp.1 - x zq.1| ≤ δ * w p.1 + |x p.1 - x q.1| + δ * w q.1 := by
      have h1 : |x zp.1 - x zq.1| ≤ |x zp.1 - x p.1| + |x p.1 - x zq.1| := abs_sub_le _ _ _
      have h2 : |x p.1 - x zq.1| ≤ |x p.1 - x q.1| + |x q.1 - x zq.1| := abs_sub_le _ _ _
      rw [abs_sub_comm (x zp.1) (x p.1)] at h1
      linarith
    have hdw_pq : weightedPointDist (fun a b : ↥(S' : Set ι)ᶜ ↦ |x a.1 - x b.1|)
        (fun a ↦ w a.1) p q = w p.1 + |x p.1 - x q.1| + w q.1 :=
      weightedPointDist_of_ne hpq
    rw [hdw_pq]
    have htot : graphWeightedDist (G.induce (S' : Set ι)ᶜ) ew p q ≤
        (4 + 5 * δ) * w p.1 + 4 * |x p.1 - x q.1| + (4 + 5 * δ) * w q.1 := by
      linarith [htri1, htri2, hd_p, hd_mid, hd_q', hzp_w, hzq_w, hxdiff]
    have h5δ : 5 * δ ≤ ε := by linarith [hδ_le_eps]
    nlinarith [hw p.1, hw q.1, abs_nonneg (x p.1 - x q.1), htot, h5δ, hε]
  · intro _
    have h1 := card_edgeFinset_fromRel_finset_le N
    have h2 : ∑ u : ι, (N u).card ≤
        ∑ _u : ι, (2 * Nat.ceil (3 / δ) + 4) * (k + 1) :=
      Finset.sum_le_sum fun u _ ↦ card_oneDimOutNeighbors_le x w k δ e u
    have h3 : G.edgeFinset.card ≤
        (2 * Nat.ceil (3 / δ) + 4) * (k + 1) * Fintype.card ι := by
      have h12 := h1.trans h2
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h12
      simpa [mul_comm, mul_left_comm, mul_assoc] using h12
    convert h3

end OneDimConstruction

end Papers.arxiv_2103_05931
