module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pinaki Mandal and Souvik Roy,
"On percolation in a generalized backbend process", arXiv:2108.10025 (v1),
https://arxiv.org/abs/2108.10025. Original paper copyright (c) 2021 Pinaki Mandal
and Souvik Roy, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10025.SlabRenormalizationBase
public import PaperLib.Probability.ContactProcessPhaseTransition.OrientedContour

/-!
# Macro-Block Grid, Anchor Selection, and Block-Step Infrastructure

This module constructs the oriented-percolation macro-grid $\mathbb{N}^2 \to \mathbb{Q}_{2l^*}^2$
used in the Peierls-contour block renormalization proof of **Proposition 3.1**:
- Macro-shift vectors `macroShift`, anchor boxes `anchorFin` and top defaults `topAnchor`.
- Future wedge boxes `futWedge`, predecessor penultimate envelopes `futBoxAround`, past causal
  ambient regions `pastAmbient`, and low-level ambient regions `lowRegion`.
- Recursive strict-top seed reachability `HasSeedRec` / `HasSeed`, deterministic height-sorted
  minimal seed selector `seedSite`, single-step coupling events `origStep`, and boolean block site
  indicators `goodSite`.
- Measurability, exact edge-set dependence (`DependsOnEdges`), complement probability bounds via
  `prob_bccGPlusStrictAbove_gt_of_coupling` and `prob_bccGMinusStrictAbove_gt_of_coupling`, and
  pathwise extraction from an infinite oriented cluster in `goodSite ω` to an infinite
  $\beta$-backbend cluster in $\mathbb{Q}_{2l^*}^2$.

## Main declarations

- `macroShift`, `topAnchor`, `anchorBox`, `anchorFin`: macro-grid anchor boxes and top defaults.
- `futWedge`, `futBoxAround`, `pastAmbient`, `lowRegion`: edge-disjointness bounding regions.
- `HasSeedRec`, `HasSeed`, `seedSite`, `origStep`, `goodSite`: block-renormalization state,
  selector, and site variables.
- `hasSeed_strictTop`, `step_of_goodSite_and_hasSeed`, `infinite_backbendCluster_of_orientedInf`:
  deterministic extraction of an infinite half-slab cluster from an infinite oriented wet cluster.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- Section A.1 / Proposition 3.1 (`\label{appendix proof of prop percolation at smaller probability}`
  and `\label{prop percolation at smaller probability}`): macro-block renormalization setup and
  causal decoupling primitives.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. Finite-List First-Satisfying Selection Helpers -/

section FirstSatHelpers

private noncomputable def firstSat {α : Type*} (dflt : α) : List α → (α → Prop) → α
  | [], _ => dflt
  | a :: l, P => by classical exact if P a then a else firstSat dflt l P

private lemma firstSat_mem {α : Type*} {dflt : α} {l : List α} {s : Finset α} {P : α → Prop}
    (hd : dflt ∈ s) (hl : ∀ a ∈ l, a ∈ s) : firstSat dflt l P ∈ s := by
  induction l with
  | nil => exact hd
  | cons a rest ih =>
    dsimp only [firstSat]
    split_ifs
    · exact hl a List.mem_cons_self
    · exact ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)

private lemma firstSat_spec {α : Type*} {dflt : α} {l : List α} {P : α → Prop}
    (hex : ∃ a ∈ l, P a) : P (firstSat dflt l P) := by
  induction l with
  | nil => obtain ⟨_, h, _⟩ := hex; simp at h
  | cons a rest ih =>
    dsimp only [firstSat]
    split_ifs with ha
    · exact ha
    · obtain ⟨b, hb, hPb⟩ := hex
      rcases List.mem_cons.mp hb with rfl | hrest
      · exact absurd hPb ha
      · exact ih ⟨b, hrest, hPb⟩

private lemma firstSat_congr {α : Type*} (dflt : α) (l : List α) {P Q : α → Prop}
    (h : ∀ a ∈ l, P a ↔ Q a) : firstSat dflt l P = firstSat dflt l Q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha := h a List.mem_cons_self
    have hrest := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    dsimp only [firstSat]
    by_cases hP : P a
    · simp only [hP, ha.mp hP, ↓reduceIte]
    · simp only [hP, mt ha.mpr hP, ↓reduceIte, hrest]

private lemma measurableSet_firstSat_eq {Ω : Type*} [MeasurableSpace Ω] {α : Type*}
    (dflt : α) (l : List α) (P : α → Ω → Prop) (hP : ∀ a ∈ l, MeasurableSet {ω | P a ω})
    (y : α) : MeasurableSet {ω | firstSat dflt l (fun a ↦ P a ω) = y} := by
  induction l with
  | nil =>
    by_cases h : dflt = y <;> simp [firstSat, h]
  | cons a rest ih =>
    have heq : {ω | firstSat dflt (a :: rest) (fun b ↦ P b ω) = y} =
        ({ω | P a ω} ∩ {ω | a = y}) ∪
          ({ω | P a ω}ᶜ ∩ {ω | firstSat dflt rest (fun b ↦ P b ω) = y}) := by
      ext ω
      dsimp only [firstSat, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases hPa : P a ω <;> simp [hPa]
    rw [heq]
    have hPa_m : MeasurableSet {ω | P a ω} := hP a List.mem_cons_self
    have hconst : MeasurableSet {ω : Ω | a = y} := by
      by_cases h : a = y <;> simp [h]
    exact (hPa_m.inter hconst).union
      (hPa_m.compl.inter (ih fun b hb ↦ hP b (List.mem_cons_of_mem a hb)))

private lemma firstSat_ne_of_forall_lt {α : Type*} (dflt : α) (l : List α) (h : α → ℤ)
    {P : α → Prop} {y : α} (hd : h y < h dflt) (hl : ∀ a ∈ l, h y < h a) :
    firstSat dflt l P ≠ y := by
  induction l with
  | nil =>
    intro heq
    dsimp only [firstSat] at heq
    rw [heq] at hd
    exact lt_irrefl _ hd
  | cons a rest ih =>
    dsimp only [firstSat]
    split_ifs with hPa
    · intro heq
      have hlt := hl a List.mem_cons_self
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    · exact ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)

private lemma firstSat_eq_iff_of_le_mem {α : Type*} (dflt : α) (L : List α) (h : α → ℤ)
    (hL : L.Pairwise (fun a b ↦ h a ≤ h b)) (hdflt : ∀ a ∈ L, h a ≤ h dflt)
    {P Q : α → Prop} {y : α} (heq : ∀ a ∈ L, h a ≤ h y → (P a ↔ Q a)) :
    firstSat dflt L P = y ↔ firstSat dflt L Q = y := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    have ha_rest : ∀ b ∈ rest, h a ≤ h b := (List.pairwise_cons.mp hL).1
    have hrest_pw : rest.Pairwise (fun b c ↦ h b ≤ h c) := (List.pairwise_cons.mp hL).2
    have hrest_dflt : ∀ b ∈ rest, h b ≤ h dflt := fun b hb ↦
      hdflt b (List.mem_cons_of_mem a hb)
    have hrest_eq : ∀ b ∈ rest, h b ≤ h y → (P b ↔ Q b) := fun b hb hby ↦
      heq b (List.mem_cons_of_mem a hb) hby
    by_cases hay : h a ≤ h y
    · have haPQ : P a ↔ Q a := heq a List.mem_cons_self hay
      dsimp only [firstSat]
      by_cases hPa : P a
      · have hQa : Q a := haPQ.mp hPa
        simp [hPa, hQa]
      · have hQa : ¬Q a := fun hQ ↦ hPa (haPQ.mpr hQ)
        simp [hPa, hQa, ih hrest_pw hrest_dflt hrest_eq]
    · have hya : h y < h a := lt_of_not_ge hay
      have hydflt : h y < h dflt := lt_of_lt_of_le hya (hdflt a List.mem_cons_self)
      have hall : ∀ b ∈ a :: rest, h y < h b := fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hb_rest
        · exact hya
        · exact lt_of_lt_of_le hya (ha_rest b hb_rest)
      exact iff_of_false (firstSat_ne_of_forall_lt dflt (a :: rest) h hydflt hall)
        (firstSat_ne_of_forall_lt dflt (a :: rest) h hydflt hall)

end FirstSatHelpers

/-! ### 2. Macro-Lattice Shifts, Anchor Boxes, and Bounding Regions -/

section MacroGrid

/-- Macro-lattice base shift $v(u) \in \mathbb{V}$ corresponding to oriented macro site
$u = (u_1, u_2) \in \mathbb{N}^2$, with penultimate coordinate $(u_1 - u_2) i^* l^*$ and vertical
coordinate $2 (u_1 + u_2) i^* s^*$. -/
def macroShift (d lStar sStar iStar : ℕ) (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    (u : ℕ × ℕ) : BCCVertex d :=
  ⟨fun i ↦
    if i.1 < d - 2 then 0
    else if i.1 < d - 1 then ((u.1 : ℤ) - u.2) * iStar * lStar
    else 2 * (u.1 + u.2 : ℤ) * iStar * sStar,
    mem_bccSubgroup.mpr fun a b ↦ by
      have hev (c : Fin d) :
          (2 : ℤ) ∣ if c.1 < d - 2 then 0
            else if c.1 < d - 1 then ((u.1 : ℤ) - u.2) * iStar * lStar
            else 2 * (u.1 + u.2 : ℤ) * iStar * sStar := by
        split_ifs
        · exact dvd_zero 2
        · exact dvd_mul_of_dvd_right hl2 _
        · exact ⟨(u.1 + u.2 : ℤ) * iStar * sStar, by ring⟩
      have h1 := hev a; have h2 := hev b; omega⟩

theorem macroShift_val_lt {d lStar sStar iStar : ℕ} (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    (u : ℕ × ℕ) {i : Fin d} (hi : i.1 < d - 2) :
    (macroShift d lStar sStar iStar hl2 u).1 i = 0 := by
  simp [macroShift, hi]

theorem macroShift_val_penult {d lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (u : ℕ × ℕ) :
    (macroShift d lStar sStar iStar hl2 u).1 ⟨d - 2, by omega⟩ =
      ((u.1 : ℤ) - u.2) * iStar * lStar := by
  simp [macroShift, show d - 2 < d - 1 by omega]

theorem macroShift_lastCoord {d lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (u : ℕ × ℕ) :
    bccLastCoord d (macroShift d lStar sStar iStar hl2 u) =
      2 * (u.1 + u.2 : ℤ) * iStar * sStar := by
  rw [bccLastCoord_of_pos (by omega)]
  simp [macroShift, show ¬(d - 1 < d - 2) by omega]

@[simp]
theorem macroShift_zero {d lStar sStar iStar : ℕ} (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) :
    macroShift d lStar sStar iStar hl2 (0, 0) = 0 := by
  ext i; simp [macroShift]

/-- Default anchor vertex at the top height of `anchorBox` for site $u \in \mathbb{N}^2$. -/
def topAnchor (d lStar sStar iStar : ℕ) (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    (u : ℕ × ℕ) : BCCVertex d :=
  macroShift d lStar sStar iStar hl2 u + bccVertTarget d sStar

/-- Anchor box $B_0^+ + v(u)$ for macro site $u \in \mathbb{N}^2$. -/
def anchorBox (d lStar sStar iStar : ℕ) (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    (u : ℕ × ℕ) : Set (BCCVertex d) :=
  bccTranslateSet (bccBPlus d lStar sStar 0) (macroShift d lStar sStar iStar hl2 u)

/-- Finite `Finset` of valid anchor vertices in `anchorBox` whose vertical height is divisible by
$2 \hat{k}$. -/
def anchorFin (d kHat lStar sStar iStar : ℕ) (u : ℕ × ℕ) : Finset (BCCVertex d) :=
  (bccAxisFinBox d lStar
      (-2 * (lStar : ℤ) + ((u.1 : ℤ) - u.2) * iStar * lStar)
      (2 * (lStar : ℤ) + ((u.1 : ℤ) - u.2) * iStar * lStar)
      (2 * (u.1 + u.2 : ℤ) * iStar * sStar)
      (2 * (u.1 + u.2 : ℤ) * iStar * sStar + 2 * sStar)).filter
    fun x ↦ (2 * kHat : ℤ) ∣ bccLastCoord d x

theorem mem_anchorFin_iff {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) {u : ℕ × ℕ} {x : BCCVertex d} :
    x ∈ anchorFin d kHat lStar sStar iStar u ↔
      x ∈ anchorBox d lStar sStar iStar hl2 u ∧ (2 * kHat : ℤ) ∣ bccLastCoord d x := by
  rw [anchorFin, Finset.mem_filter, ← Finset.mem_coe, coe_bccAxisFinBox hd, anchorBox,
    bccBPlus_def,
    bccTranslateSet_bccAxisBox_eq hd _ _ _ _ _ _ (fun i hi ↦ macroShift_val_lt hl2 u hi),
    macroShift_val_penult hd hl2 u, macroShift_lastCoord hd hl2 u]
  simp only [CharP.cast_eq_zero, zero_sub, zero_add]
  refine and_congr ?_ Iff.rfl
  simp only [mem_bccAxisBox_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem sub_macroShift_mem_bccBPlus {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs_dvd : (2 * kHat) ∣ sStar) {u : ℕ × ℕ} {x : BCCVertex d}
    (hx : x ∈ anchorFin d kHat lStar sStar iStar u) :
    x - macroShift d lStar sStar iStar hl2 u ∈ bccBPlus d lStar sStar 0 ∧
      (2 * kHat : ℤ) ∣ bccLastCoord d (x - macroShift d lStar sStar iStar hl2 u) := by
  obtain ⟨hx_box, hx_dvd⟩ := (mem_anchorFin_iff hd hl2).mp hx
  rw [anchorBox, mem_bccTranslateSet_iff] at hx_box
  refine ⟨hx_box, ?_⟩
  rw [map_sub, macroShift_lastCoord hd hl2 u]
  have hs_int : (2 * kHat : ℤ) ∣ (sStar : ℤ) := by exact_mod_cast hs_dvd
  exact dvd_sub hx_dvd (dvd_mul_of_dvd_right hs_int _)

theorem topAnchor_mem_anchorFin {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs_dvd : (2 * kHat) ∣ sStar) (u : ℕ × ℕ) :
    topAnchor d lStar sStar iStar hl2 u ∈ anchorFin d kHat lStar sStar iStar u := by
  refine (mem_anchorFin_iff hd hl2).mpr ⟨?_, ?_⟩
  · rw [anchorBox, topAnchor, mem_bccTranslateSet_iff, add_sub_cancel_left,
      mem_bccBPlus_iff, mem_bccAxisBox_iff]
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
    · simp only [bccVertTarget_val_apply]
      split_ifs with heq
      · exfalso; omega
      · simp
    · simp only [bccVertTarget_val_apply]
      split_ifs with heq
      · exfalso; omega
      · simp only [CharP.cast_eq_zero]
        exact ⟨by linarith [Nat.cast_nonneg (α := ℤ) lStar],
          by linarith [Nat.cast_nonneg (α := ℤ) lStar]⟩
    · rw [bccLastCoord_bccVertTarget (by omega)]; simp
    · rw [bccLastCoord_bccVertTarget (by omega)]; simp
  · rw [topAnchor, map_add, macroShift_lastCoord hd hl2 u, bccLastCoord_bccVertTarget (by omega)]
    have hs_int : (2 * kHat : ℤ) ∣ (sStar : ℤ) := by exact_mod_cast hs_dvd
    exact dvd_add (dvd_mul_of_dvd_right hs_int _) (dvd_mul_of_dvd_right hs_int _)

theorem bccLastCoord_le_topAnchor {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) {u : ℕ × ℕ} {x : BCCVertex d}
    (hx : x ∈ anchorFin d kHat lStar sStar iStar u) :
    bccLastCoord d x ≤ bccLastCoord d (topAnchor d lStar sStar iStar hl2 u) := by
  obtain ⟨hx_box, _⟩ := (mem_anchorFin_iff hd hl2).mp hx
  rw [anchorBox, mem_bccTranslateSet_iff, mem_bccBPlus_iff, mem_bccAxisBox_iff, map_sub,
    macroShift_lastCoord hd hl2 u] at hx_box
  simp only [CharP.cast_eq_zero, zero_add] at hx_box
  rw [topAnchor, map_add, macroShift_lastCoord hd hl2 u, bccLastCoord_bccVertTarget (by omega)]
  linarith [hx_box.2.2.2]

theorem bccLastCoord_anchorFin_bounds {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) {u : ℕ × ℕ} {x : BCCVertex d}
    (hx : x ∈ anchorFin d kHat lStar sStar iStar u) :
    2 * (u.1 + u.2 : ℤ) * iStar * sStar ≤ bccLastCoord d x ∧
      bccLastCoord d x ≤ 2 * (u.1 + u.2 : ℤ) * iStar * sStar + 2 * sStar := by
  obtain ⟨hx_box, _⟩ := (mem_anchorFin_iff hd hl2).mp hx
  rw [anchorBox, mem_bccTranslateSet_iff, mem_bccBPlus_iff, mem_bccAxisBox_iff, map_sub,
    macroShift_lastCoord hd hl2 u] at hx_box
  simp only [CharP.cast_eq_zero, mul_zero, zero_add] at hx_box
  exact ⟨by linarith [hx_box.2.2.1], by linarith [hx_box.2.2.2]⟩

theorem bccLastCoord_pred_lt_anchorFin {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs : 0 < sStar) (hi : 2 ≤ iStar)
    {u' u : ℕ × ℕ} (hstep : u'.1 + u'.2 + 1 = u.1 + u.2)
    {x' x : BCCVertex d} (hx' : x' ∈ anchorFin d kHat lStar sStar iStar u')
    (hx : x ∈ anchorFin d kHat lStar sStar iStar u) :
    bccLastCoord d x' < bccLastCoord d x := by
  have h1 := (bccLastCoord_anchorFin_bounds hd hl2 hx').2
  have h2 := (bccLastCoord_anchorFin_bounds hd hl2 hx).1
  have hstep' : (u.1 + u.2 : ℤ) = (u'.1 + u'.2 : ℤ) + 1 := by exact_mod_cast hstep.symm
  rw [hstep'] at h2
  nlinarith

theorem add_macroShift_mem_anchorFin_right {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs_dvd : (2 * kHat) ∣ sStar) (u : ℕ × ℕ) {z0 : BCCVertex d}
    (hz0 : z0 ∈ bccBPlus d lStar sStar iStar) (hz0_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d z0) :
    z0 + macroShift d lStar sStar iStar hl2 u ∈
      anchorFin d kHat lStar sStar iStar (u.1 + 1, u.2) := by
  refine (mem_anchorFin_iff hd hl2).mpr ⟨?_, ?_⟩
  · have hz0_ax := mem_bccAxisBox_iff.mp (mem_bccBPlus_iff.mp hz0)
    rw [anchorBox, mem_bccTranslateSet_iff, mem_bccBPlus_iff, mem_bccAxisBox_iff]
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
    · simpa [macroShift_val_lt hl2 _ hi] using hz0_ax.1 i hi
    · rw [BCCVertex.sub_val_apply, BCCVertex.add_val_apply, macroShift_val_penult hd hl2,
        macroShift_val_penult hd hl2]
      have hpen := hz0_ax.2.1 hd
      push_cast
      constructor <;> linarith
    · rw [map_sub, map_add, macroShift_lastCoord hd hl2, macroShift_lastCoord hd hl2]
      push_cast; linarith [hz0_ax.2.2.1]
    · rw [map_sub, map_add, macroShift_lastCoord hd hl2, macroShift_lastCoord hd hl2]
      push_cast; linarith [hz0_ax.2.2.2]
  · rw [map_add, macroShift_lastCoord hd hl2 u]
    have hs_int : (2 * kHat : ℤ) ∣ (sStar : ℤ) := by exact_mod_cast hs_dvd
    exact dvd_add hz0_dvd (dvd_mul_of_dvd_right hs_int _)

theorem add_macroShift_mem_anchorFin_up {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs_dvd : (2 * kHat) ∣ sStar) (u : ℕ × ℕ) {z0 : BCCVertex d}
    (hz0 : z0 ∈ bccBMinus d lStar sStar iStar) (hz0_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d z0) :
    z0 + macroShift d lStar sStar iStar hl2 u ∈
      anchorFin d kHat lStar sStar iStar (u.1, u.2 + 1) := by
  refine (mem_anchorFin_iff hd hl2).mpr ⟨?_, ?_⟩
  · have hz0_ax := mem_bccAxisBox_iff.mp (mem_bccBMinus_iff.mp hz0)
    rw [anchorBox, mem_bccTranslateSet_iff, mem_bccBPlus_iff, mem_bccAxisBox_iff]
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
    · simpa [macroShift_val_lt hl2 _ hi] using hz0_ax.1 i hi
    · rw [BCCVertex.sub_val_apply, BCCVertex.add_val_apply, macroShift_val_penult hd hl2,
        macroShift_val_penult hd hl2]
      have hpen := hz0_ax.2.1 hd
      push_cast
      constructor <;> linarith
    · rw [map_sub, map_add, macroShift_lastCoord hd hl2, macroShift_lastCoord hd hl2]
      push_cast; linarith [hz0_ax.2.2.1]
    · rw [map_sub, map_add, macroShift_lastCoord hd hl2, macroShift_lastCoord hd hl2]
      push_cast; linarith [hz0_ax.2.2.2]
  · rw [map_add, macroShift_lastCoord hd hl2 u]
    have hs_int : (2 * kHat : ℤ) ∣ (sStar : ℤ) := by exact_mod_cast hs_dvd
    exact dvd_add hz0_dvd (dvd_mul_of_dvd_right hs_int _)

theorem zero_mem_anchorFin_zero {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) :
    (0 : BCCVertex d) ∈ anchorFin d kHat lStar sStar iStar (0, 0) := by
  refine (mem_anchorFin_iff hd hl2).mpr ⟨?_, by simp⟩
  rw [anchorBox, macroShift_zero, bccTranslateSet_zero, mem_bccBPlus_iff, mem_bccAxisBox_iff]
  refine ⟨fun i hi ↦ by simp [Nat.cast_nonneg], fun _ ↦ by simp, by simp, by simp⟩

/-- Translated forward wedge bounding box $\mathcal{W}(u, x)$ above height $x_d$ for a macro site
$u \in \mathbb{N}^2$ and base anchor $x$. -/
def futWedge (d lStar sStar iStar : ℕ) (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    (u : ℕ × ℕ) (x : BCCVertex d) : Set (BCCVertex d) :=
  bccTranslateSet
    (bccWedgeBoundBox d lStar sStar iStar
      (bccLastCoord d (x - macroShift d lStar sStar iStar hl2 u)))
    (macroShift d lStar sStar iStar hl2 u)

theorem futWedge_eq_bccAxisBox {d lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (u : ℕ × ℕ) (x : BCCVertex d) :
    futWedge d lStar sStar iStar hl2 u x =
      bccAxisBox d (2 * lStar)
        (((u.1 : ℤ) - u.2) * iStar * lStar - ((6 + iStar : ℕ) : ℤ) * lStar)
        (((u.1 : ℤ) - u.2) * iStar * lStar + ((6 + iStar : ℕ) : ℤ) * lStar)
        (bccLastCoord d x)
        (2 * (u.1 + u.2 : ℤ) * iStar * sStar + 2 * ((iStar + 1 : ℕ) : ℤ) * sStar) := by
  rw [futWedge, bccWedgeBoundBox_def,
    bccTranslateSet_bccAxisBox_eq hd _ _ _ _ _ _ (fun i hi ↦ macroShift_val_lt hl2 u hi),
    macroShift_val_penult hd hl2 u, macroShift_lastCoord hd hl2 u]
  congr 1
  · ring
  · ring
  · rw [map_sub, macroShift_lastCoord hd hl2 u]; ring
  · ring

theorem futWedge_subset_bccHalfSlab {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) {u : ℕ × ℕ} {x : BCCVertex d}
    (hx : x ∈ anchorFin d kHat lStar sStar iStar u) :
    futWedge d lStar sStar iStar hl2 u x ⊆ bccHalfSlab d 2 (2 * lStar) := by
  rw [futWedge_eq_bccAxisBox hd hl2 u x]
  intro y hy
  have hy_ax := mem_bccAxisBox_iff.mp hy
  have hx_lo : 0 ≤ bccLastCoord d x := by
    have hlo := (bccLastCoord_anchorFin_bounds hd hl2 hx).1
    have h0 : (0 : ℤ) ≤ 2 * (u.1 + u.2 : ℤ) * iStar * sStar := by positivity
    linarith
  exact mem_bccHalfSlab_iff.mpr
    ⟨fun i hi ↦ by push_cast; exact hy_ax.1 i hi, hx_lo.trans hy_ax.2.2.1⟩

/-- Penultimate-coordinate spatial tube around macro site $u \in \mathbb{N}^2$, wide enough to
enclose predecessor transition wedges $u' \to u$. -/
def futBoxAround (d lStar iStar : ℕ) (u : ℕ × ℕ) : Set (BCCVertex d) :=
  {v | ∀ hd : 2 ≤ d,
    |v.1 ⟨d - 2, by omega⟩ - ((u.1 : ℤ) - u.2) * iStar * lStar| ≤
      ((6 + 2 * iStar : ℕ) : ℤ) * lStar}

theorem futWedge_subset_futBoxAround {d lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (u : ℕ × ℕ) (x : BCCVertex d) :
    futWedge d lStar sStar iStar hl2 u x ⊆ futBoxAround d lStar iStar u := by
  rw [futWedge_eq_bccAxisBox hd hl2 u x]
  intro v hv _
  have hpen := (mem_bccAxisBox_iff.mp hv).2.1 hd
  rw [abs_le]
  have hi_le : ((6 + iStar : ℕ) : ℤ) ≤ ((6 + 2 * iStar : ℕ) : ℤ) := by omega
  have hmul : ((6 + iStar : ℕ) : ℤ) * lStar ≤ ((6 + 2 * iStar : ℕ) : ℤ) * lStar :=
    mul_le_mul_of_nonneg_right hi_le (Nat.cast_nonneg _)
  constructor <;> linarith

theorem futWedge_pred_subset_futBoxAround {d lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) {u' u : ℕ × ℕ} (hstep : ProbabilityTheory.OrientedQuadStep u' u)
    (x' : BCCVertex d) :
    futWedge d lStar sStar iStar hl2 u' x' ⊆ futBoxAround d lStar iStar u := by
  rw [futWedge_eq_bccAxisBox hd hl2 u' x']
  intro v hv _
  have hpen := (mem_bccAxisBox_iff.mp hv).2.1 hd
  push_cast at hpen ⊢
  rw [abs_le]
  have hl0 : (0 : ℤ) ≤ iStar * lStar := by positivity
  rcases hstep with rfl | rfl
  · dsimp
    have hexp : ((u'.1 : ℤ) + 1 - u'.2) * iStar * lStar =
        ((u'.1 : ℤ) - u'.2) * iStar * lStar + iStar * lStar := by ring
    rw [hexp]; constructor <;> linarith
  · dsimp
    have hexp : ((u'.1 : ℤ) - (u'.2 + 1)) * iStar * lStar =
        ((u'.1 : ℤ) - u'.2) * iStar * lStar - iStar * lStar := by ring
    rw [hexp]; constructor <;> linarith

theorem disjoint_futBoxAround_futWedge_of_color16 {d lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl_pos : 0 < lStar) (hi : 1 ≤ iStar) (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    {w u : ℕ × ℕ} (hwu : w ≠ u) (hsum : w.1 + w.2 = u.1 + u.2) (hmod : w.1 % 8 = u.1 % 8)
    (x : BCCVertex d) :
    Disjoint (futBoxAround d lStar iStar w) (futWedge d lStar sStar iStar hl2 u x) := by
  rw [Set.disjoint_left]
  intro v hvw hvu
  have h1 := hvw hd
  have h2 := (futWedge_eq_bccAxisBox hd hl2 u x ▸ hvu)
  have h2pen : |v.1 ⟨d - 2, by omega⟩ - ((u.1 : ℤ) - u.2) * iStar * lStar| ≤
      ((6 + iStar : ℕ) : ℤ) * lStar := by
    have hp := (mem_bccAxisBox_iff.mp h2).2.1 hd
    exact abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hdiff_ge : 16 ≤ |((u.1 : ℤ) - u.2) - ((w.1 : ℤ) - w.2)| := by
    have hfst : w.1 ≠ u.1 := fun h ↦ hwu (Prod.ext h (by omega))
    have hrew : ((u.1 : ℤ) - u.2) - ((w.1 : ℤ) - w.2) = 2 * ((u.1 : ℤ) - w.1) := by omega
    rw [hrew]
    have h8z : (8 : ℤ) ≤ |(u.1 : ℤ) - w.1| := by
      cases le_or_gt (w.1 : ℤ) u.1 with
      | inl hle => rw [abs_of_nonneg (by omega)]; omega
      | inr hgt => rw [abs_of_neg (by omega)]; omega
    rw [abs_mul, show |(2 : ℤ)| = 2 by decide]
    linarith
  have htri := abs_sub_le (v.1 ⟨d - 2, by omega⟩ - ((w.1 : ℤ) - w.2) * iStar * lStar)
    (v.1 ⟨d - 2, by omega⟩ - ((u.1 : ℤ) - u.2) * iStar * lStar) 0
  have hmul : (((u.1 : ℤ) - u.2) - ((w.1 : ℤ) - w.2)) * (iStar : ℤ) * lStar =
      (v.1 ⟨d - 2, by omega⟩ - ((w.1 : ℤ) - w.2) * iStar * lStar) -
        (v.1 ⟨d - 2, by omega⟩ - ((u.1 : ℤ) - u.2) * iStar * lStar) := by ring
  have hle : |((u.1 : ℤ) - u.2) - ((w.1 : ℤ) - w.2)| * ((iStar : ℤ) * lStar) ≤
      ((12 + 3 * iStar : ℕ) : ℤ) * lStar := by
    have hpos_il : (0 : ℤ) ≤ (iStar : ℤ) * lStar := by positivity
    calc |((u.1 : ℤ) - u.2) - ((w.1 : ℤ) - w.2)| * ((iStar : ℤ) * lStar)
        = |(((u.1 : ℤ) - u.2) - ((w.1 : ℤ) - w.2)) * ((iStar : ℤ) * lStar)| := by
          rw [abs_mul, abs_of_nonneg hpos_il]
      _ = |(v.1 ⟨d - 2, by omega⟩ - ((w.1 : ℤ) - w.2) * iStar * lStar) -
            (v.1 ⟨d - 2, by omega⟩ - ((u.1 : ℤ) - u.2) * iStar * lStar)| := by
          rw [← mul_assoc, hmul]
      _ ≤ |v.1 ⟨d - 2, by omega⟩ - ((w.1 : ℤ) - w.2) * iStar * lStar| +
            |v.1 ⟨d - 2, by omega⟩ - ((u.1 : ℤ) - u.2) * iStar * lStar| := abs_sub _ _
      _ ≤ ((6 + 2 * iStar : ℕ) : ℤ) * lStar + ((6 + iStar : ℕ) : ℤ) * lStar :=
          add_le_add h1 h2pen
      _ = ((12 + 3 * iStar : ℕ) : ℤ) * lStar := by push_cast; ring
  have h16 : (16 : ℤ) * ((iStar : ℤ) * lStar) ≤ ((12 + 3 * iStar : ℕ) : ℤ) * lStar :=
    (mul_le_mul_of_nonneg_right hdiff_ge (by positivity)).trans hle
  have hlz : (0 : ℤ) < lStar := by exact_mod_cast hl_pos
  have h16' : (16 * (iStar : ℤ)) * lStar ≤ ((12 + 3 * iStar : ℕ) : ℤ) * lStar := by
    linarith [h16]
  push_cast at h16'
  have hle_coeff := le_of_mul_le_mul_right h16' hlz
  omega

/-- Causal ambient edge-supporting vertex set for `HasSeed u x` and `seedSite u = x`. -/
def pastAmbient (d lStar sStar iStar : ℕ) (u : ℕ × ℕ) (x : BCCVertex d) : Set (BCCVertex d) :=
  {v | bccLastCoord d v ≤ 2 * (u.1 + u.2 : ℤ) * iStar * sStar} ∪
    (futBoxAround d lStar iStar u ∩ {v | bccLastCoord d v ≤ bccLastCoord d x})

@[simp]
theorem mem_pastAmbient_iff {d lStar sStar iStar : ℕ} {u : ℕ × ℕ} {x v : BCCVertex d} :
    v ∈ pastAmbient d lStar sStar iStar u x ↔
      bccLastCoord d v ≤ 2 * (u.1 + u.2 : ℤ) * iStar * sStar ∨
        (v ∈ futBoxAround d lStar iStar u ∧ bccLastCoord d v ≤ bccLastCoord d x) :=
  Iff.rfl

/-- Ambient vertex slab enclosing all edges inspected by `goodSite ω u`. -/
def lowRegion (d sStar iStar : ℕ) (u : ℕ × ℕ) : Set (BCCVertex d) :=
  {v | bccLastCoord d v ≤
    2 * (u.1 + u.2 : ℤ) * iStar * sStar + 2 * ((iStar + 1 : ℕ) : ℤ) * sStar}

theorem pastAmbient_mono_height {d lStar sStar iStar : ℕ} {u : ℕ × ℕ} {x y : BCCVertex d}
    (hxy : bccLastCoord d x ≤ bccLastCoord d y) :
    pastAmbient d lStar sStar iStar u x ⊆ pastAmbient d lStar sStar iStar u y :=
  Set.union_subset Set.subset_union_left
    ((Set.inter_subset_inter Set.Subset.rfl fun _ hv ↦ le_trans hv hxy).trans
      Set.subset_union_right)

theorem pastAmbient_pred_subset {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hi : 1 ≤ iStar) {u' u : ℕ × ℕ}
    (hstep : u'.1 + u'.2 + 1 = u.1 + u.2) {x' : BCCVertex d}
    (hx' : x' ∈ anchorFin d kHat lStar sStar iStar u') (x : BCCVertex d) :
    pastAmbient d lStar sStar iStar u' x' ⊆ pastAmbient d lStar sStar iStar u x := by
  refine fun v hv ↦ Or.inl ?_
  have hx'_le := (bccLastCoord_anchorFin_bounds hd hl2 hx').2
  have hstep' : (u.1 + u.2 : ℤ) = (u'.1 + u'.2 : ℤ) + 1 := by exact_mod_cast hstep.symm
  rcases hv with hlow | ⟨_, hvx'⟩
  · have hle : 2 * (u'.1 + u'.2 : ℤ) * iStar * sStar ≤ 2 * (u.1 + u.2 : ℤ) * iStar * sStar := by
      rw [hstep']; nlinarith
    exact hlow.trans hle
  · have hle : bccLastCoord d x' ≤ 2 * (u.1 + u.2 : ℤ) * iStar * sStar := by
      rw [hstep']; nlinarith
    exact hvx'.trans hle

theorem pastAmbient_subset_lowRegion {d kHat lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) {u : ℕ × ℕ} {x : BCCVertex d}
    (hx : x ∈ anchorFin d kHat lStar sStar iStar u) :
    pastAmbient d lStar sStar iStar u x ⊆ lowRegion d sStar iStar u := by
  have hx_le := (bccLastCoord_anchorFin_bounds hd hl2 hx).2
  intro v hv
  rcases hv with hlow | ⟨_, hvx⟩
  · change bccLastCoord d v ≤ 2 * (u.1 + u.2 : ℤ) * iStar * sStar at hlow
    exact le_add_of_le_of_nonneg hlow (by positivity)
  · have h1 : bccLastCoord d x ≤
        2 * (u.1 + u.2 : ℤ) * iStar * sStar + 2 * ((iStar + 1 : ℕ) : ℤ) * sStar := by
      push_cast; nlinarith
    exact hvx.trans h1

theorem futWedge_subset_lowRegion {d lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (u : ℕ × ℕ) (x : BCCVertex d) :
    futWedge d lStar sStar iStar hl2 u x ⊆ lowRegion d sStar iStar u := by
  rw [futWedge_eq_bccAxisBox hd hl2 u x]
  intro v hv
  exact (mem_bccAxisBox_iff.mp hv).2.2.2

theorem lowRegion_subset_level_le {d sStar iStar : ℕ} (hi : 1 ≤ iStar) {u : ℕ × ℕ} {mMax : ℕ}
    (hle : u.1 + u.2 + 2 ≤ mMax) :
    lowRegion d sStar iStar u ⊆ {v | bccLastCoord d v ≤ 2 * (mMax : ℤ) * iStar * sStar} := by
  intro v hv
  change bccLastCoord d v ≤ _ at hv
  have h1 : (u.1 + u.2 : ℤ) + 2 ≤ mMax := by exact_mod_cast hle
  have hi_le : ((iStar + 1 : ℕ) : ℤ) ≤ 2 * iStar := by omega
  have hmul1 : 2 * ((iStar + 1 : ℕ) : ℤ) * sStar ≤ 4 * (iStar : ℤ) * sStar := by nlinarith
  have hs0 : (0 : ℤ) ≤ (iStar : ℤ) * sStar := by positivity
  have hmul2 : 2 * ((u.1 + u.2 : ℤ) + 2) * iStar * sStar ≤ 2 * (mMax : ℤ) * iStar * sStar := by
    nlinarith
  have hexp : 2 * (u.1 + u.2 : ℤ) * iStar * sStar + 4 * iStar * sStar =
      2 * ((u.1 + u.2 : ℤ) + 2) * iStar * sStar := by ring
  exact hv.trans (by linarith)

end MacroGrid

/-! ### 3. Recursive Seed Predicate, Deterministic Selector, and Step Events -/

section SeedAndStepEvents

/-- Structural recursion on `m = u.1 + u.2` defining strict-top seed reachability from $D^*$ to
anchor $D^* + x$ along an oriented macro chain ending at $u$. -/
def HasSeedRec (d kHat rStar lStar sStar iStar : ℕ) (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    (β : BackbendSeq) : ℕ → (ℕ × ℕ) → BCCVertex d → BCCBondConfig d → Prop
  | 0, u, x, _ => u = (0, 0) ∧ x = 0
  | m + 1, u, x, ω => x ∈ anchorFin d kHat lStar sStar iStar u ∧
      ∃ u' : ℕ × ℕ, u'.1 + u'.2 = m ∧ ProbabilityTheory.OrientedQuadStep u' u ∧
        ∃ x' ∈ anchorFin d kHat lStar sStar iStar u',
          HasSeedRec d kHat rStar lStar sStar iStar hl2 β m u' x' ω ∧
            bccTranslateSet (bccSeedBox d rStar) x ⊆
              bccStrictTopCluster ω β
                (futWedge d lStar sStar iStar hl2 u' x' ∩
                  {v | bccLastCoord d v ≤ bccLastCoord d x})
                (bccTranslateSet (bccSeedBox d rStar) x')

/-- Macro-site strict-top seed reachability predicate at site `u` and anchor `x`. -/
def HasSeed (d kHat rStar lStar sStar iStar : ℕ) (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    (β : BackbendSeq) (u : ℕ × ℕ) (x : BCCVertex d) (ω : BCCBondConfig d) : Prop :=
  HasSeedRec d kHat rStar lStar sStar iStar hl2 β (u.1 + u.2) u x ω

theorem measurableSet_hasSeedRec (d kHat rStar lStar sStar iStar : ℕ)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (β : BackbendSeq) :
    ∀ (m : ℕ) (u : ℕ × ℕ) (x : BCCVertex d),
      MeasurableSet {ω | HasSeedRec d kHat rStar lStar sStar iStar hl2 β m u x ω}
  | 0, u, x => by
    by_cases h : u = (0, 0) ∧ x = 0 <;> simp [HasSeedRec, h]
  | m + 1, u, x => by
    by_cases hx : x ∈ anchorFin d kHat lStar sStar iStar u
    · have heq : {ω | HasSeedRec d kHat rStar lStar sStar iStar hl2 β (m + 1) u x ω} =
          ⋃ (u' : {p : ℕ × ℕ // p.1 + p.2 = m ∧ ProbabilityTheory.OrientedQuadStep p u})
            (x' : {y : BCCVertex d // y ∈ anchorFin d kHat lStar sStar iStar u'.1}),
            ({ω | HasSeedRec d kHat rStar lStar sStar iStar hl2 β m u'.1 x'.1 ω} ∩
              {ω | bccTranslateSet (bccSeedBox d rStar) x ⊆
                bccStrictTopCluster ω β
                  (futWedge d lStar sStar iStar hl2 u'.1 x'.1 ∩
                    {v | bccLastCoord d v ≤ bccLastCoord d x})
                  (bccTranslateSet (bccSeedBox d rStar) x'.1)}) := by
        ext ω
        simp only [HasSeedRec, hx, true_and, Set.mem_ofPred_eq, Set.mem_iUnion,
          Set.mem_inter_iff, Subtype.exists, exists_prop]
        exact ⟨fun ⟨u', hm, hst, x', hx', hrec, hsub⟩ ↦ ⟨u', ⟨hm, hst⟩, x', hx', hrec, hsub⟩,
          fun ⟨u', ⟨hm, hst⟩, x', hx', hrec, hsub⟩ ↦ ⟨u', hm, hst, x', hx', hrec, hsub⟩⟩
      rw [heq]
      refine MeasurableSet.iUnion fun u' ↦ MeasurableSet.iUnion fun x' ↦ ?_
      exact (measurableSet_hasSeedRec d kHat rStar lStar sStar iStar hl2 β m u'.1 x'.1).inter
        (measurableSet_seed_subset_strictTop β _ _ x)
    · have heq : {ω | HasSeedRec d kHat rStar lStar sStar iStar hl2 β (m + 1) u x ω} = ∅ := by
        ext ω; simp [HasSeedRec, hx]
      rw [heq]; exact MeasurableSet.empty

theorem measurableSet_hasSeed (d kHat rStar lStar sStar iStar : ℕ)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (β : BackbendSeq) (u : ℕ × ℕ) (x : BCCVertex d) :
    MeasurableSet {ω | HasSeed d kHat rStar lStar sStar iStar hl2 β u x ω} :=
  measurableSet_hasSeedRec d kHat rStar lStar sStar iStar hl2 β (u.1 + u.2) u x

theorem dependsOnEdges_hasSeedRec {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hi : 1 ≤ iStar) (β : BackbendSeq) :
    ∀ (m : ℕ) (u : ℕ × ℕ) (_hu : u.1 + u.2 = m) (x : BCCVertex d),
      DependsOnEdges (bccVertexEdges (pastAmbient d lStar sStar iStar u x))
        {ω | HasSeedRec d kHat rStar lStar sStar iStar hl2 β m u x ω}
  | 0, u, _hu, x => by
    rw [dependsOnEdges_def]
    intro ω₁ ω₂ _
    simp [HasSeedRec]
  | m + 1, u, hu, x => by
    rw [dependsOnEdges_def]
    intro ω₁ ω₂ heq
    simp only [Set.mem_ofPred_eq, HasSeedRec]
    refine and_congr_right fun _ ↦ exists_congr fun u' ↦ and_congr_right fun hm ↦
      and_congr_right fun hstep ↦ exists_congr fun x' ↦ and_congr_right fun hx' ↦ ?_
    have hpa : pastAmbient d lStar sStar iStar u' x' ⊆ pastAmbient d lStar sStar iStar u x :=
      pastAmbient_pred_subset hd hl2 hi (by omega) hx' x
    have hfw : futWedge d lStar sStar iStar hl2 u' x' ∩
        {v | bccLastCoord d v ≤ bccLastCoord d x} ⊆ pastAmbient d lStar sStar iStar u x :=
      (Set.inter_subset_inter_left _ (futWedge_pred_subset_futBoxAround hd hl2 hstep x')).trans
        Set.subset_union_right
    have ih_dep := dependsOnEdges_hasSeedRec (kHat := kHat) (rStar := rStar) (sStar := sStar)
      hd hl2 hi β m u' hm x'
    rw [dependsOnEdges_def] at ih_dep
    have ih := ih_dep ω₁ ω₂ (fun e he ↦ heq e (bccVertexEdges_mono hpa he))
    have hsub_dep := dependsOnEdges_seed_subset_strictTop (d := d) (r := rStar) β
      (futWedge d lStar sStar iStar hl2 u' x' ∩ {v | bccLastCoord d v ≤ bccLastCoord d x})
      (bccTranslateSet (bccSeedBox d rStar) x') x
    rw [dependsOnEdges_def] at hsub_dep
    have hsub := hsub_dep ω₁ ω₂ (fun e he ↦ heq e (bccVertexEdges_mono hfw he))
    exact and_congr ih hsub

theorem dependsOnEdges_hasSeed {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hi : 1 ≤ iStar) (β : BackbendSeq)
    (u : ℕ × ℕ) (x : BCCVertex d) :
    DependsOnEdges (bccVertexEdges (pastAmbient d lStar sStar iStar u x))
      {ω | HasSeed d kHat rStar lStar sStar iStar hl2 β u x ω} :=
  dependsOnEdges_hasSeedRec hd hl2 hi β (u.1 + u.2) u rfl x

theorem hasSeedRec_strictTop {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs : 0 < sStar) (hi : 2 ≤ iStar) (hrl : rStar ≤ 2 * lStar)
    (β : BackbendSeq) :
    ∀ (m : ℕ) (u : ℕ × ℕ) (_hu : u.1 + u.2 = m) (x : BCCVertex d) (ω : BCCBondConfig d),
      HasSeedRec d kHat rStar lStar sStar iStar hl2 β m u x ω →
      x ∈ anchorFin d kHat lStar sStar iStar u ∧
        bccTranslateSet (bccSeedBox d rStar) x ⊆
          bccStrictTopCluster ω β
            (bccHalfSlab d 2 (2 * lStar) ∩ {v | bccLastCoord d v ≤ bccLastCoord d x})
            (bccSeedBox d rStar)
  | 0, u, _hu, x, ω, h => by
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨zero_mem_anchorFin_zero hd hl2, fun w hw ↦ ?_⟩
    rw [bccTranslateSet_zero] at hw
    have hw' := mem_bccSeedBox_iff.mp hw
    exact mem_bccStrictTopCluster_iff.mpr ⟨w, hw, [w], isStrictTopOpenBackbendPath_iff.mpr
      ⟨isOpenBackbendPathFromTo_iff.mpr
        ⟨by
          simp only [map_zero, isBackbendPathFromTo_iff, hw'.2, Std.le_refl, isBCCPath_iff, ne_eq,
            List.cons_ne_self, not_false_eq_true, List.nodup_cons, List.not_mem_nil, List.nodup_nil,
            and_self, List.mem_cons, or_false, Set.mem_inter_iff, mem_bccHalfSlab_iff, Nat.cast_mul,
            Nat.cast_ofNat, Set.mem_ofPred_eq, forall_eq, and_true, List.IsChain.singleton,
            true_and, List.head?_cons, List.getLast?_singleton, List.length_cons, List.length_nil,
            zero_add, Order.lt_one_iff, List.getElem_singleton, sub_zero, bccRecordLevel_zero,
            List.getElem_cons_zero, Int.toNat_zero, CharP.cast_eq_zero, zero_le]
          exact fun i hi_lt ↦ (hw'.1 i (by omega)).trans (by exact_mod_cast hrl),
         by
          simp only [map_zero, isOpenBCCPath_iff, isBCCPath_iff, ne_eq, List.cons_ne_self,
            not_false_eq_true, List.nodup_cons, List.not_mem_nil, List.nodup_nil, and_self,
            List.mem_cons, or_false, Set.mem_inter_iff, mem_bccHalfSlab_iff, Nat.cast_mul,
            Nat.cast_ofNat, Set.mem_ofPred_eq, forall_eq, hw'.2, Std.le_refl, and_true,
            List.IsChain.singleton, true_and]
          exact fun i hi_lt ↦ (hw'.1 i (by omega)).trans (by exact_mod_cast hrl)⟩,
        fun i hi_lt ↦ by simp at hi_lt⟩⟩
  | m + 1, u, hu, x, ω, h => by
    obtain ⟨hx, u', hm, _, x', hx', hrec, hstep_sub⟩ := h
    have ih := hasSeedRec_strictTop hd hl2 hs hi hrl β m u' hm x' ω hrec
    have hD₁ : ∀ y ∈ bccTranslateSet (bccSeedBox d rStar) x',
        bccLastCoord d y = bccLastCoord d x' := fun y hy ↦ by
      rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff, map_sub] at hy; omega
    have hV₂ : ∀ v ∈ futWedge d lStar sStar iStar hl2 u' x' ∩
        {v | bccLastCoord d v ≤ bccLastCoord d x},
        bccLastCoord d x' ≤ bccLastCoord d v := fun v hv ↦ by
      rw [futWedge_eq_bccAxisBox hd hl2 u' x'] at hv
      exact (mem_bccAxisBox_iff.mp hv.1).2.2.1
    have hlt : bccLastCoord d x' < bccLastCoord d x :=
      bccLastCoord_pred_lt_anchorFin hd hl2 hs hi (by omega) hx' hx
    have hD₂ : ∀ w ∈ bccTranslateSet (bccSeedBox d rStar) x,
        bccLastCoord d x' < bccLastCoord d w := fun w hw ↦ by
      rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff, map_sub] at hw; omega
    have htrans := bccStrictTopCluster_trans ih.2 hD₁ hstep_sub hV₂ hD₂
    have hV_sub : (bccHalfSlab d 2 (2 * lStar) ∩ {v | bccLastCoord d v ≤ bccLastCoord d x'}) ∪
        (futWedge d lStar sStar iStar hl2 u' x' ∩ {v | bccLastCoord d v ≤ bccLastCoord d x}) ⊆
        bccHalfSlab d 2 (2 * lStar) ∩ {v | bccLastCoord d v ≤ bccLastCoord d x} :=
      Set.union_subset (Set.inter_subset_inter_right _ fun _ hv ↦ hv.trans hlt.le)
        (Set.inter_subset_inter_left _ (futWedge_subset_bccHalfSlab hd hl2 hx'))
    exact ⟨hx, htrans.trans (bccStrictTopCluster_mono le_rfl le_rfl hV_sub Set.Subset.rfl)⟩

theorem hasSeed_strictTop {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs : 0 < sStar) (hi : 2 ≤ iStar) (hrl : rStar ≤ 2 * lStar)
    (β : BackbendSeq) {u : ℕ × ℕ} {x : BCCVertex d} {ω : BCCBondConfig d}
    (h : HasSeed d kHat rStar lStar sStar iStar hl2 β u x ω) :
    x ∈ anchorFin d kHat lStar sStar iStar u ∧
      bccTranslateSet (bccSeedBox d rStar) x ⊆
        bccStrictTopCluster ω β
          (bccHalfSlab d 2 (2 * lStar) ∩ {v | bccLastCoord d v ≤ bccLastCoord d x})
          (bccSeedBox d rStar) :=
  hasSeedRec_strictTop hd hl2 hs hi hrl β (u.1 + u.2) u rfl x ω h

/-- Height-minimal deterministic anchor selector `seedSite u ω ∈ anchorFin u`. -/
noncomputable def seedSite (d kHat rStar lStar sStar iStar : ℕ) (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    (β : BackbendSeq) (u : ℕ × ℕ) (ω : BCCBondConfig d) : BCCVertex d :=
  firstSat (topAnchor d lStar sStar iStar hl2 u)
    (heightSortedList (anchorFin d kHat lStar sStar iStar u))
    (fun x ↦ HasSeed d kHat rStar lStar sStar iStar hl2 β u x ω)

theorem seedSite_mem {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs_dvd : (2 * kHat) ∣ sStar) (β : BackbendSeq)
    (u : ℕ × ℕ) (ω : BCCBondConfig d) :
    seedSite d kHat rStar lStar sStar iStar hl2 β u ω ∈ anchorFin d kHat lStar sStar iStar u :=
  firstSat_mem (topAnchor_mem_anchorFin hd hl2 hs_dvd u) fun _ hx ↦ mem_heightSortedList_iff.mp hx

theorem hasSeed_seedSite {d kHat rStar lStar sStar iStar : ℕ} (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    (β : BackbendSeq) {u : ℕ × ℕ} {ω : BCCBondConfig d}
    (hex : ∃ x ∈ anchorFin d kHat lStar sStar iStar u,
      HasSeed d kHat rStar lStar sStar iStar hl2 β u x ω) :
    HasSeed d kHat rStar lStar sStar iStar hl2 β u
      (seedSite d kHat rStar lStar sStar iStar hl2 β u ω) ω :=
  firstSat_spec (let ⟨x, hx, hP⟩ := hex; ⟨x, mem_heightSortedList_iff.mpr hx, hP⟩)

theorem measurableSet_seedSite_eq (d kHat rStar lStar sStar iStar : ℕ)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (β : BackbendSeq) (u : ℕ × ℕ) (y : BCCVertex d) :
    MeasurableSet {ω | seedSite d kHat rStar lStar sStar iStar hl2 β u ω = y} :=
  measurableSet_firstSat_eq _ _ (fun x ω ↦ HasSeed d kHat rStar lStar sStar iStar hl2 β u x ω)
    (fun x _ ↦ measurableSet_hasSeed d kHat rStar lStar sStar iStar hl2 β u x) y

theorem dependsOnEdges_seedSite_eq {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hi : 1 ≤ iStar) (β : BackbendSeq)
    (u : ℕ × ℕ) (y : BCCVertex d) :
    DependsOnEdges (bccVertexEdges (pastAmbient d lStar sStar iStar u y))
      {ω | seedSite d kHat rStar lStar sStar iStar hl2 β u ω = y} := by
  rw [dependsOnEdges_def]
  intro ω₁ ω₂ heq
  refine firstSat_eq_iff_of_le_mem (topAnchor d lStar sStar iStar hl2 u)
    (heightSortedList (anchorFin d kHat lStar sStar iStar u)) (bccLastCoord d)
    (pairwise_bccLastCoord_heightSortedList _)
    (fun a ha ↦ bccLastCoord_le_topAnchor hd hl2 (mem_heightSortedList_iff.mp ha))
    fun a _ hay ↦ ?_
  have hsub : pastAmbient d lStar sStar iStar u a ⊆ pastAmbient d lStar sStar iStar u y :=
    pastAmbient_mono_height hay
  exact (dependsOnEdges_def _ _).mp (dependsOnEdges_hasSeed hd hl2 hi β u a) ω₁ ω₂
    (fun e he ↦ heq e (bccVertexEdges_mono hsub he))

/-- Two-branch macro-step event at `(u, x)`: both forward wedge events $G_{i^*}^+(x - v(u))$ and
$G_{i^*}^-(x - v(u))$ occur in the shifted bond configuration. -/
def origStep (d kHat rStar lStar sStar iStar : ℕ) (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    (β : BackbendSeq) (u : ℕ × ℕ) (x : BCCVertex d) : Set (BCCBondConfig d) :=
  bccBondShift (macroShift d lStar sStar iStar hl2 u) ⁻¹'
    (bccGPlusStrictAbove d kHat rStar lStar sStar β iStar
        (x - macroShift d lStar sStar iStar hl2 u) ∩
      bccGMinusStrictAbove d kHat rStar lStar sStar β iStar
        (x - macroShift d lStar sStar iStar hl2 u))

theorem measurableSet_origStep {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (β : BackbendSeq) (u : ℕ × ℕ) (x : BCCVertex d) :
    MeasurableSet (origStep d kHat rStar lStar sStar iStar hl2 β u x) :=
  ((measurableSet_bccGPlusStrictAbove hd β iStar _).inter
    (measurableSet_bccGMinusStrictAbove hd β iStar _)).preimage (measurable_bccBondShift _)

private lemma dependsOnEdges_preimage_bccBondShift {d : ℕ} (v : BCCVertex d)
    {V : Set (BCCVertex d)} {A : Set (BCCBondConfig d)}
    (hA : DependsOnEdges (bccVertexEdges V) A) :
    DependsOnEdges (bccVertexEdges (bccTranslateSet V v)) (bccBondShift v ⁻¹' A) := by
  rw [dependsOnEdges_def] at hA ⊢
  intro ω₁ ω₂ heq
  simp only [Set.mem_preimage]
  refine hA (bccBondShift v ω₁) (bccBondShift v ω₂) fun ⟨e, he⟩ heV ↦ ?_
  rw [bccBondShift_apply, bccBondShift_apply]
  refine heq ((bccTranslateIso v).toHom.mapEdgeSet ⟨e, he⟩) ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : (bccGraph d).Adj a b := (bccGraph d).mem_edgeSet.mp he
    have hab := (mem_bccVertexEdges_iff hadj).mp heV
    have hadj' : (bccGraph d).Adj (a + v) (b + v) := by
      simpa [bccTranslateIso_apply] using (bccTranslateIso v).map_adj_iff.mpr hadj
    change (⟨Sym2.map (bccTranslateIso v) s(a, b), _⟩ : (bccGraph d).edgeSet) ∈
      bccVertexEdges (bccTranslateSet V v)
    simp only [Sym2.map_mk, bccTranslateIso_apply]
    rw [mem_bccVertexEdges_iff hadj']
    exact ⟨add_mem_bccTranslateSet_iff.mpr hab.1, add_mem_bccTranslateSet_iff.mpr hab.2⟩

theorem dependsOnEdges_origStep {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs : 0 < sStar) (β : BackbendSeq)
    (u : ℕ × ℕ) (x : BCCVertex d) :
    DependsOnEdges (bccVertexEdges (futWedge d lStar sStar iStar hl2 u x))
      (origStep d kHat rStar lStar sStar iStar hl2 β u x) := by
  refine dependsOnEdges_preimage_bccBondShift _ ?_
  exact (dependsOnEdges_bccGPlusStrictAbove hd hs β iStar _).inter
    (dependsOnEdges_bccGMinusStrictAbove hd hs β iStar _)

theorem prob_origStep_compl_lt {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hk : 0 < kHat) (hs : 0 < sStar) {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_dvd : (2 * kHat) ∣ sStar)
    (hi : 1 ≤ iStar) {q : unitInterval} {epsStar etaStar : ℝ}
    (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    (heta : 1 - etaStar ≤ (1 - epsStar) ^ (2 * iStar))
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) {u : ℕ × ℕ} {x : BCCVertex d}
    (hx : x ∈ anchorFin d kHat lStar sStar iStar u) :
    ((bccGraph d).bondMeasure q).real (origStep d kHat rStar lStar sStar iStar hl2 β u x)ᶜ <
      2 * etaStar := by
  let μ := (bccGraph d).bondMeasure q
  obtain ⟨hx0_mem, hx0_dvd⟩ := sub_macroShift_mem_bccBPlus hd hl2 hs_dvd hx
  have hplus := (heta.trans_lt (prob_bccGPlusStrictAbove_gt_of_coupling hd hk hs hcyc hl_dvd
    hs_dvd heps0 heps1 hcoupling iStar hi hx0_mem hx0_dvd))
  have hminus := (heta.trans_lt (prob_bccGMinusStrictAbove_gt_of_coupling hd hk hs hcyc hl_dvd
    hs_dvd heps0 heps1 hcoupling iStar hi hx0_mem hx0_dvd))
  let v := macroShift d lStar sStar iStar hl2 u
  let x0 := x - v
  let A := bccGPlusStrictAbove d kHat rStar lStar sStar β iStar x0
  let B := bccGMinusStrictAbove d kHat rStar lStar sStar β iStar x0
  have hAm := measurableSet_bccGPlusStrictAbove (d := d) (kHat := kHat) (rStar := rStar)
    (lStar := lStar) (sStar := sStar) hd β iStar x0
  have hBm := measurableSet_bccGMinusStrictAbove (d := d) (kHat := kHat) (rStar := rStar)
    (lStar := lStar) (sStar := sStar) hd β iStar x0
  have hAc : μ.real Aᶜ < etaStar := by
    rw [probReal_compl_eq_one_sub hAm]; linarith
  have hBc : μ.real Bᶜ < etaStar := by
    rw [probReal_compl_eq_one_sub hBm]; linarith
  have hshift_eq : μ.real (origStep d kHat rStar lStar sStar iStar hl2 β u x)ᶜ =
      μ.real (Aᶜ ∪ Bᶜ) := by
    have hpre : (origStep d kHat rStar lStar sStar iStar hl2 β u x)ᶜ =
        bccBondShift v ⁻¹' (Aᶜ ∪ Bᶜ) := by
      ext ω; simp [origStep, v, x0, A, B]
    rw [hpre, ← map_measureReal_apply (measurable_bccBondShift v) (hAm.compl.union hBm.compl),
      map_bccBondShift_bondMeasure]
  rw [hshift_eq]
  exact (measureReal_union_le Aᶜ Bᶜ).trans_lt (by linarith [hAc, hBc])

/-- Boolean macro-site indicator `goodSite ω u`: true iff `origStep u (seedSite u ω)` occurs at `ω`.
Defined unconditionally without conjoining `HasSeed` so that future failure probabilities factorize
unconditionally as `(2 * etaStar) ^ S_top.card`. -/
noncomputable def goodSite (d kHat rStar lStar sStar iStar : ℕ) (hl2 : (2 : ℤ) ∣ (lStar : ℤ))
    (β : BackbendSeq) (ω : BCCBondConfig d) (u : ℕ × ℕ) : Bool :=
  @decide (ω ∈ origStep d kHat rStar lStar sStar iStar hl2 β u
    (seedSite d kHat rStar lStar sStar iStar hl2 β u ω)) (Classical.propDecidable _)

@[simp]
theorem goodSite_eq_false_iff {d kHat rStar lStar sStar iStar : ℕ} {hl2 : (2 : ℤ) ∣ (lStar : ℤ)}
    {β : BackbendSeq} {ω : BCCBondConfig d} {u : ℕ × ℕ} :
    goodSite d kHat rStar lStar sStar iStar hl2 β ω u = false ↔
      ω ∉ origStep d kHat rStar lStar sStar iStar hl2 β u
        (seedSite d kHat rStar lStar sStar iStar hl2 β u ω) := by
  simp only [goodSite, decide_eq_false_iff_not]

theorem dependsOnEdges_goodSite_eq_false {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs : 0 < sStar) (hi : 1 ≤ iStar) (β : BackbendSeq)
    (u : ℕ × ℕ) :
    DependsOnEdges (bccVertexEdges (lowRegion d sStar iStar u))
      {ω | goodSite d kHat rStar lStar sStar iStar hl2 β ω u = false} := by
  rw [dependsOnEdges_def]
  intro ω₁ ω₂ heq
  have hseed : seedSite d kHat rStar lStar sStar iStar hl2 β u ω₁ =
      seedSite d kHat rStar lStar sStar iStar hl2 β u ω₂ := by
    refine firstSat_congr _ _ fun x hx ↦ ?_
    have hx' : x ∈ anchorFin d kHat lStar sStar iStar u := mem_heightSortedList_iff.mp hx
    have hsub := pastAmbient_subset_lowRegion hd hl2 hx'
    exact (dependsOnEdges_def _ _).mp (dependsOnEdges_hasSeed hd hl2 hi β u x) ω₁ ω₂
      (fun e he ↦ heq e (bccVertexEdges_mono hsub he))
  have horig : ω₁ ∈ origStep d kHat rStar lStar sStar iStar hl2 β u
        (seedSite d kHat rStar lStar sStar iStar hl2 β u ω₁) ↔
      ω₂ ∈ origStep d kHat rStar lStar sStar iStar hl2 β u
        (seedSite d kHat rStar lStar sStar iStar hl2 β u ω₁) :=
    (dependsOnEdges_def _ _).mp (dependsOnEdges_origStep hd hl2 hs β u _) ω₁ ω₂
      (fun e he ↦ heq e (bccVertexEdges_mono (futWedge_subset_lowRegion hd hl2 u _) he))
  simp only [Set.mem_ofPred_eq, goodSite, decide_eq_false_iff_not]
  rw [← hseed]
  exact not_congr horig

theorem measurableSet_goodSite_eq_false {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs_dvd : (2 * kHat) ∣ sStar) (β : BackbendSeq) (u : ℕ × ℕ) :
    MeasurableSet {ω | goodSite d kHat rStar lStar sStar iStar hl2 β ω u = false} := by
  have heq : {ω | goodSite d kHat rStar lStar sStar iStar hl2 β ω u = false} =
      ⋃ x ∈ anchorFin d kHat lStar sStar iStar u,
        ({ω | seedSite d kHat rStar lStar sStar iStar hl2 β u ω = x} ∩
          (origStep d kHat rStar lStar sStar iStar hl2 β u x)ᶜ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, goodSite, decide_eq_false_iff_not, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_compl_iff, exists_prop]
    exact ⟨fun h ↦ ⟨_, seedSite_mem hd hl2 hs_dvd β u ω, rfl, h⟩, fun ⟨_, _, heq, h⟩ ↦ heq ▸ h⟩
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun x _ ↦
    (measurableSet_seedSite_eq d kHat rStar lStar sStar iStar hl2 β u x).inter
      (measurableSet_origStep hd hl2 β u x).compl

theorem measurable_goodSite {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs_dvd : (2 * kHat) ∣ sStar) (β : BackbendSeq) :
    Measurable (fun ω ↦ goodSite d kHat rStar lStar sStar iStar hl2 β ω) := by
  refine Measurable.of_eval fun u ↦ measurable_to_countable fun b ↦ ?_
  rcases Bool.dichotomy (goodSite d kHat rStar lStar sStar iStar hl2 β b u) with hb | hb <;>
    rw [hb]
  · exact measurableSet_goodSite_eq_false hd hl2 hs_dvd β u
  · have heq : (fun ω ↦ goodSite d kHat rStar lStar sStar iStar hl2 β ω u) ⁻¹' {true} =
        {ω | goodSite d kHat rStar lStar sStar iStar hl2 β ω u = false}ᶜ := by
      ext ω
      exact iff_iff_eq.mpr (Bool.not_eq_false _).symm
    rw [heq]
    exact (measurableSet_goodSite_eq_false hd hl2 hs_dvd β u).compl

theorem step_of_goodSite_and_hasSeed {d kHat rStar lStar sStar iStar : ℕ} (hd : 2 ≤ d)
    (hs : 0 < sStar) (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs_dvd : (2 * kHat) ∣ sStar)
    {β : BackbendSeq} (hcyc : IsKCyclic kHat β) {ω : BCCBondConfig d} {u v : ℕ × ℕ}
    (hgood : goodSite d kHat rStar lStar sStar iStar hl2 β ω u = true)
    (hstep : ProbabilityTheory.OrientedQuadStep u v)
    (hex : ∃ x ∈ anchorFin d kHat lStar sStar iStar u,
      HasSeed d kHat rStar lStar sStar iStar hl2 β u x ω) :
    ∃ y ∈ anchorFin d kHat lStar sStar iStar v,
      HasSeed d kHat rStar lStar sStar iStar hl2 β v y ω := by
  let x := seedSite d kHat rStar lStar sStar iStar hl2 β u ω
  have hx_mem : x ∈ anchorFin d kHat lStar sStar iStar u := seedSite_mem hd hl2 hs_dvd β u ω
  have hx_seed : HasSeed d kHat rStar lStar sStar iStar hl2 β u x ω := hasSeed_seedSite hl2 β hex
  have horig : ω ∈ origStep d kHat rStar lStar sStar iStar hl2 β u x := by
    simpa only [goodSite, decide_eq_true_eq] using hgood
  rw [origStep, Set.mem_preimage, Set.mem_inter_iff, mem_bccGPlusStrictAbove_iff,
    mem_bccGMinusStrictAbove_iff] at horig
  have hD0 : ∀ w ∈ bccTranslateSet (bccSeedBox d rStar)
      (x - macroShift d lStar sStar iStar hl2 u), 0 ≤ bccLastCoord d w := fun w hw ↦ by
    have hx0 := ((mem_anchorFin_iff hd hl2).mp hx_mem).1
    rw [anchorBox, mem_bccTranslateSet_iff, mem_bccBPlus_iff, mem_bccAxisBox_iff] at hx0
    rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff, map_sub] at hw
    omega
  have hv0 : 0 ≤ bccLastCoord d (macroShift d lStar sStar iStar hl2 u) := by
    rw [macroShift_lastCoord hd hl2 u]; positivity
  have hvdvd : (kHat : ℤ) ∣ bccLastCoord d (macroShift d lStar sStar iStar hl2 u) := by
    rw [macroShift_lastCoord hd hl2 u]
    have hs_int : (2 * kHat : ℤ) ∣ (sStar : ℤ) := by exact_mod_cast hs_dvd
    exact dvd_trans ⟨2, by ring⟩ (dvd_mul_of_dvd_right hs_int _)
  have him_seed :
      bccTranslateSet (bccTranslateSet (bccSeedBox d rStar)
          (x - macroShift d lStar sStar iStar hl2 u))
        (macroShift d lStar sStar iStar hl2 u) =
      bccTranslateSet (bccSeedBox d rStar) x := by
    rw [bccTranslateSet_add, sub_add_cancel]
  rcases hstep with rfl | rfl
  · obtain ⟨z0, hz0_mem, hz0_dvd, hz0_sub⟩ := horig.1
    let y := z0 + macroShift d lStar sStar iStar hl2 u
    have hy_mem := add_macroShift_mem_anchorFin_right hd hl2 hs_dvd u hz0_mem hz0_dvd
    refine ⟨y, hy_mem, ?_⟩
    rw [HasSeed, show u.1 + 1 + u.2 = (u.1 + u.2) + 1 by omega, HasSeedRec]
    refine ⟨hy_mem, u, rfl, .inl rfl, x, hx_mem, hx_seed, fun w hw ↦ ?_⟩
    have hw0 : w - macroShift d lStar sStar iStar hl2 u ∈
        bccTranslateSet (bccSeedBox d rStar) z0 := by
      rw [mem_bccTranslateSet_iff] at hw ⊢
      rwa [show w - macroShift d lStar sStar iStar hl2 u - z0 = w - y by
        dsimp only [y]; abel]
    have hmem := hz0_sub hw0
    rw [bccStrictTopCluster_bccBondShift_of_isKCyclic hcyc ω _ _ hD0 hv0 hvdvd,
      Set.mem_image] at hmem
    obtain ⟨w', hw', hw'_eq⟩ := hmem
    have hV_sub : bccTranslateSet (bccRPlus d lStar sStar z0 ∩
        {t | bccLastCoord d (x - macroShift d lStar sStar iStar hl2 u) ≤ bccLastCoord d t})
        (macroShift d lStar sStar iStar hl2 u) ⊆
        futWedge d lStar sStar iStar hl2 u x ∩ {t | bccLastCoord d t ≤ bccLastCoord d y} := by
      intro t ht
      rw [mem_bccTranslateSet_iff] at ht
      have ht_wedge : t - macroShift d lStar sStar iStar hl2 u ∈
          bccWedgeBoundBox d lStar sStar iStar
            (bccLastCoord d (x - macroShift d lStar sStar iStar hl2 u)) :=
        bccRPlus_inter_ge_subset_bccWedgeBoundBox hd hs hz0_mem _ ht
      have htR := mem_bccRPlus_iff.mp ht.1
      have ht_le : bccLastCoord d t ≤ bccLastCoord d y := by
        rw [map_sub] at htR
        rw [show y = z0 + macroShift d lStar sStar iStar hl2 u by rfl, map_add]
        linarith [htR.2.2.2]
      exact ⟨mem_bccTranslateSet_iff.mpr ht_wedge, ht_le⟩
    rw [sub_left_injective hw'_eq, him_seed] at hw'
    exact bccStrictTopCluster_mono le_rfl le_rfl hV_sub Set.Subset.rfl hw'
  · obtain ⟨z0, hz0_mem, hz0_dvd, hz0_sub⟩ := horig.2
    let y := z0 + macroShift d lStar sStar iStar hl2 u
    have hy_mem := add_macroShift_mem_anchorFin_up hd hl2 hs_dvd u hz0_mem hz0_dvd
    refine ⟨y, hy_mem, ?_⟩
    rw [HasSeed, show u.1 + (u.2 + 1) = (u.1 + u.2) + 1 by omega, HasSeedRec]
    refine ⟨hy_mem, u, rfl, .inr rfl, x, hx_mem, hx_seed, fun w hw ↦ ?_⟩
    have hw0 : w - macroShift d lStar sStar iStar hl2 u ∈
        bccTranslateSet (bccSeedBox d rStar) z0 := by
      rw [mem_bccTranslateSet_iff] at hw ⊢
      rwa [show w - macroShift d lStar sStar iStar hl2 u - z0 = w - y by
        dsimp only [y]; abel]
    have hmem := hz0_sub hw0
    rw [bccStrictTopCluster_bccBondShift_of_isKCyclic hcyc ω _ _ hD0 hv0 hvdvd,
      Set.mem_image] at hmem
    obtain ⟨w', hw', hw'_eq⟩ := hmem
    have hV_sub : bccTranslateSet (bccRMinus d lStar sStar z0 ∩
        {t | bccLastCoord d (x - macroShift d lStar sStar iStar hl2 u) ≤ bccLastCoord d t})
        (macroShift d lStar sStar iStar hl2 u) ⊆
        futWedge d lStar sStar iStar hl2 u x ∩ {t | bccLastCoord d t ≤ bccLastCoord d y} := by
      intro t ht
      rw [mem_bccTranslateSet_iff] at ht
      have ht_wedge : t - macroShift d lStar sStar iStar hl2 u ∈
          bccWedgeBoundBox d lStar sStar iStar
            (bccLastCoord d (x - macroShift d lStar sStar iStar hl2 u)) :=
        bccRMinus_inter_ge_subset_bccWedgeBoundBox hd hs hz0_mem _ ht
      have htR := mem_bccRMinus_iff.mp ht.1
      have ht_le : bccLastCoord d t ≤ bccLastCoord d y := by
        rw [map_sub] at htR
        rw [show y = z0 + macroShift d lStar sStar iStar hl2 u by rfl, map_add]
        linarith [htR.2.2.2]
      exact ⟨mem_bccTranslateSet_iff.mpr ht_wedge, ht_le⟩
    rw [sub_left_injective hw'_eq, him_seed] at hw'
    exact bccStrictTopCluster_mono le_rfl le_rfl hV_sub Set.Subset.rfl hw'

theorem infinite_backbendCluster_of_orientedInf {d kHat rStar lStar sStar iStar : ℕ}
    (hd : 2 ≤ d) (hs : 0 < sStar) (hi : 2 ≤ iStar) (hrl : rStar ≤ 2 * lStar)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hs_dvd : (2 * kHat) ∣ sStar)
    {β : BackbendSeq} (hcyc : IsKCyclic kHat β) {ω : BCCBondConfig d}
    (hinf : goodSite d kHat rStar lStar sStar iStar hl2 β ω ∈ orientedInfEvent) :
    (bccBackbendCluster ω β (bccHalfSlab d 2 (2 * lStar)) (bccSeedBox d rStar)).Infinite := by
  have hpath_seed : ∀ {u v : ℕ × ℕ},
      ProbabilityTheory.HasOpenOrientedPath
        (goodSite d kHat rStar lStar sStar iStar hl2 β ω) u v →
      (∃ x ∈ anchorFin d kHat lStar sStar iStar u,
        HasSeed d kHat rStar lStar sStar iStar hl2 β u x ω) →
      ∃ y ∈ anchorFin d kHat lStar sStar iStar v,
        HasSeed d kHat rStar lStar sStar iStar hl2 β v y ω := by
    intro u v hp
    induction hp with
    | refl _ => exact id
    | step hu hstep _ ih =>
      intro hex
      exact ih (step_of_goodSite_and_hasSeed hd hs hl2 hs_dvd hcyc hu hstep hex)
  have h0 : ∃ x ∈ anchorFin d kHat lStar sStar iStar (0, 0),
      HasSeed d kHat rStar lStar sStar iStar hl2 β (0, 0) x ω :=
    ⟨0, zero_mem_anchorFin_zero hd hl2, by simp [HasSeed, HasSeedRec]⟩
  have hreach_all : ∀ N : ℕ, ∃ y ∈ bccBackbendCluster ω β (bccHalfSlab d 2 (2 * lStar))
      (bccSeedBox d rStar), 2 * (N : ℤ) * iStar * sStar ≤ bccLastCoord d y := by
    intro N
    let L : Set (ℕ × ℕ) := {u | u.1 + u.2 < N}
    have hL : L.Finite := by
      refine ((Finset.range N ×ˢ Finset.range N).finite_toSet).subset fun u hu ↦ ?_
      change u.1 + u.2 < N at hu
      simp only [Finset.coe_product, Finset.mem_coe, Finset.mem_range, Set.mem_prod]
      exact ⟨by omega, by omega⟩
    obtain ⟨u, huW, hu_not⟩ :=
      (mem_orientedInfEvent_iff.mp hinf).sdiff hL |>.nonempty
    have huN : N ≤ u.1 + u.2 := by
      by_contra hlt; exact hu_not (by simpa [L] using hlt)
    obtain ⟨y, hy_fin, hy_seed⟩ := hpath_seed (mem_orientedWetCluster_iff.mp huW) h0
    have hst := (hasSeed_strictTop hd hl2 hs hi hrl β hy_seed).2
    have hy_in_D : y ∈ bccTranslateSet (bccSeedBox d rStar) y := by
      rw [mem_bccTranslateSet_iff, sub_self, mem_bccSeedBox_iff]
      exact ⟨fun _ _ ↦ by simp, by simp⟩
    have hy_clust : y ∈ bccBackbendCluster ω β (bccHalfSlab d 2 (2 * lStar)) (bccSeedBox d rStar) :=
      bccStrictTopCluster_mono le_rfl le_rfl Set.inter_subset_left Set.Subset.rfl
        (hst hy_in_D) |> fun h ↦ bccStrictTopCluster_subset_bccBackbendCluster _ _ _ _ h
    have hy_ht : 2 * (N : ℤ) * iStar * sStar ≤ bccLastCoord d y := by
      have h1 := (bccLastCoord_anchorFin_bounds hd hl2 hy_fin).1
      have h2 : (N : ℤ) ≤ u.1 + u.2 := by exact_mod_cast huN
      have his : (0 : ℤ) ≤ 2 * (iStar : ℤ) * sStar := by positivity
      have h3 : (N : ℤ) * (2 * (iStar : ℤ) * sStar) ≤
          (u.1 + u.2 : ℤ) * (2 * (iStar : ℤ) * sStar) := mul_le_mul_of_nonneg_right h2 his
      linarith
    exact ⟨y, hy_clust, hy_ht⟩
  intro hfin
  obtain ⟨M, hM⟩ := (hfin.image (bccLastCoord d)).bddAbove
  obtain ⟨y, hy, hyM⟩ := hreach_all (M.toNat + 1)
  have hmem : bccLastCoord d y ∈ bccLastCoord d ''
      bccBackbendCluster ω β (bccHalfSlab d 2 (2 * lStar)) (bccSeedBox d rStar) := ⟨y, hy, rfl⟩
  have hle := hM hmem
  have h1 : (2 : ℤ) ≤ 2 * (iStar : ℤ) * sStar := by nlinarith
  have h2 : (M.toNat + 1 : ℤ) * 2 ≤ (M.toNat + 1 : ℤ) * (2 * (iStar : ℤ) * sStar) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hyM' : (M.toNat + 1 : ℤ) * (2 * (iStar : ℤ) * sStar) ≤ bccLastCoord d y := by
    push_cast at hyM; linarith
  have hle2 : (M.toNat + 1 : ℤ) * 2 ≤ M := (h2.trans hyM').trans hle
  omega

end SeedAndStepEvents

end Papers.arxiv_2108_10025
