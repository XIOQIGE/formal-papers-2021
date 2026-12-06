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

public import Papers.arxiv_2108_12879.Defs
public import PaperLib.Topology.Path.Arc

import Mathlib.Tactic.Linarith
import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

/-!
# Half-Plane Straight-Line Drawings Imply Outer-Face Planarity

This module proves `isOuterPlaneGraph_of_halfPlane_drawing`: any straight-line planar drawing of
a graph `G` in the closed lower half-plane `{z : ℂ | z.im ≤ 0}` with boundary vertices `B` placed
in strictly increasing order on `{z : ℂ | z.im = 0}` yields `IsOuterPlaneGraph G B`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph

/-! ### 4. Half-Plane Straight-Line Drawings Imply `IsOuterPlaneGraph` -/

section HalfPlaneDrawing

variable {V : Type*}

open Complex Set

private def hpXMin (B : List V) (ν : V → ℂ) : ℝ :=
  if h : 0 < B.length then (ν B[0]).re else 0

private def hpXMax (B : List V) (ν : V → ℂ) : ℝ :=
  if h : 0 < B.length then (ν B[B.length - 1]).re else 1

private noncomputable def hpC (B : List V) (ν : V → ℂ) : ℝ :=
  (hpXMin B ν + hpXMax B ν) / 2

private noncomputable def hpApex (B : List V) (ν : V → ℂ) : ℂ := ⟨hpC B ν, 1⟩

private noncomputable def hpWrapTop (B : List V) (ν : V → ℂ) : ℂ := ⟨hpC B ν, 2⟩

private def hpIsWrap (B : List V) (u v : V) : Prop :=
  ∃ h3 : 3 ≤ B.length,
    (u = B[0] ∧ v = B[B.length - 1]) ∨ (u = B[B.length - 1] ∧ v = B[0])

private theorem hpSeg_im (z₁ z₂ : ℂ) (t : unitInterval) :
    (_root_.Path.segment z₁ z₂ t).im = (1 - (t : ℝ)) * z₁.im + (t : ℝ) * z₂.im := by
  simp [_root_.Path.segment, AffineMap.lineMap_apply_module]

private theorem hpSeg_re (z₁ z₂ : ℂ) (t : unitInterval) :
    (_root_.Path.segment z₁ z₂ t).re = (1 - (t : ℝ)) * z₁.re + (t : ℝ) * z₂.re := by
  simp [_root_.Path.segment, AffineMap.lineMap_apply_module]

private theorem hpSeg_inj {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    Function.Injective (_root_.Path.segment z₁ z₂) := by
  intro t₁ t₂ h
  have hsub : ((t₁ : ℝ) - (t₂ : ℝ)) • (z₂ - z₁) = 0 := by
    have h1 : (1 - (t₁ : ℝ)) • z₁ + (t₁ : ℝ) • z₂ = (1 - (t₂ : ℝ)) • z₁ + (t₂ : ℝ) • z₂ := by
      simpa [_root_.Path.segment, AffineMap.lineMap_apply_module] using h
    apply Complex.ext
    · have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.zero_re] at hre ⊢
      linarith
    · have him := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im, Complex.zero_im] at him ⊢
      linarith
  rcases smul_eq_zero.mp hsub with ht | hz
  · exact Subtype.ext (sub_eq_zero.mp ht)
  · exact (hne (sub_eq_zero.mp hz).symm).elim

private theorem hpSeg_range_symm (a b : ℂ) :
    range (_root_.Path.segment a b) = range (_root_.Path.segment b a) := by
  ext z; simp only [mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩, ?_⟩
    simp [_root_.Path.segment, AffineMap.lineMap_apply_module]; abel
  · rintro ⟨t, rfl⟩
    refine ⟨⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩, ?_⟩
    simp [_root_.Path.segment, AffineMap.lineMap_apply_module]; abel

private theorem hpSeg_Ioo_symm (a b : ℂ) :
    (_root_.Path.segment a b) '' Ioo (0 : unitInterval) 1 =
      (_root_.Path.segment b a) '' Ioo (0 : unitInterval) 1 := by
  ext z; simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    have h0' : (0 : ℝ) < t := h0; have h1' : (t : ℝ) < 1 := h1
    refine ⟨⟨1 - t, by linarith, by linarith⟩,
      ⟨Subtype.mk_lt_mk.mpr (by linarith), Subtype.mk_lt_mk.mpr (by linarith)⟩, ?_⟩
    simp [_root_.Path.segment, AffineMap.lineMap_apply_module]; abel
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    have h0' : (0 : ℝ) < t := h0; have h1' : (t : ℝ) < 1 := h1
    refine ⟨⟨1 - t, by linarith, by linarith⟩,
      ⟨Subtype.mk_lt_mk.mpr (by linarith), Subtype.mk_lt_mk.mpr (by linarith)⟩, ?_⟩
    simp [_root_.Path.segment, AffineMap.lineMap_apply_module]; abel

private theorem hpWrap_props {B : List V} {ν : V → ℂ}
    (hB_im : ∀ v ∈ B, (ν v).im = 0)
    (hB_mono : ∀ (i j : Fin B.length), i < j → (ν B[i]).re < (ν B[j]).re)
    (u v : V) (h3 : 3 ≤ B.length) (hu : u = B[0] ∨ u = B[B.length - 1])
    (hv : v = B[0] ∨ v = B[B.length - 1]) (huv : u ≠ v) :
    let wt := hpWrapTop B ν
    let p := (_root_.Path.segment (ν u) wt).trans (_root_.Path.segment wt (ν v))
    Function.Injective p ∧
    (∀ t ∈ Ioo (0 : unitInterval) 1, 0 < (p t).im) ∧
    range ((_root_.Path.segment (ν v) wt).trans (_root_.Path.segment wt (ν u))) = range p := by
  intro wt p
  have huB : u ∈ B := by rcases hu with rfl | rfl <;> exact List.getElem_mem _
  have hvB : v ∈ B := by rcases hv with rfl | rfl <;> exact List.getElem_mem _
  have hu_im : (ν u).im = 0 := hB_im u huB
  have hv_im : (ν v).im = 0 := hB_im v hvB
  have hlt_min_max : hpXMin B ν < hpXMax B ν := by
    simp only [hpXMin, hpXMax, show 0 < B.length by omega, ↓reduceDIte]
    exact hB_mono ⟨0, by omega⟩ ⟨B.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  have hside_opp : ((ν u).re < hpC B ν ∧ hpC B ν < (ν v).re) ∨
      ((ν v).re < hpC B ν ∧ hpC B ν < (ν u).re) := by
    dsimp only [hpC]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · left
      have h1 : (ν B[0]).re = hpXMin B ν := by simp [hpXMin, show 0 < B.length by omega]
      have h2 : (ν B[B.length - 1]).re = hpXMax B ν := by simp [hpXMax, show 0 < B.length by omega]
      constructor <;> linarith
    · right
      have h1 : (ν B[0]).re = hpXMin B ν := by simp [hpXMin, show 0 < B.length by omega]
      have h2 : (ν B[B.length - 1]).re = hpXMax B ν := by simp [hpXMax, show 0 < B.length by omega]
      constructor <;> linarith
    · exact (huv rfl).elim
  refine ⟨?_, ?_, ?_⟩
  · intro t₁ t₂ h
    simp only [p, _root_.Path.trans_apply] at h
    split_ifs at h with h1 h2 h2
    · have hne : ν u ≠ wt := fun heq ↦ by
        have := congrArg Complex.im heq; simp [wt, hpWrapTop, hu_im] at this
      have hval := congrArg Subtype.val (hpSeg_inj hne h)
      simp at hval; exact Subtype.ext (by linarith)
    · have hre := congrArg Complex.re h
      rw [hpSeg_re, hpSeg_re] at hre
      simp only [wt, hpWrapTop] at hre
      have h1_le : (t₁ : ℝ) ≤ 2⁻¹ := by linarith
      have h2_gt : 2⁻¹ < (t₂ : ℝ) := by linarith
      have ht1_nn : 0 ≤ (t₁ : ℝ) := t₁.2.1
      have ht2_le : (t₂ : ℝ) ≤ 1 := t₂.2.2
      rcases hside_opp with ⟨hu_lt, hv_gt⟩ | ⟨hv_lt, hu_gt⟩
      · have hL : (1 - 2 * (t₁ : ℝ)) * (ν u).re + (2 * (t₁ : ℝ)) * hpC B ν ≤ hpC B ν := by
          nlinarith
        have hR : hpC B ν < (1 - (2 * (t₂ : ℝ) - 1)) * hpC B ν +
            (2 * (t₂ : ℝ) - 1) * (ν v).re := by nlinarith
        linarith
      · have hL : hpC B ν ≤ (1 - 2 * (t₁ : ℝ)) * (ν u).re + (2 * (t₁ : ℝ)) * hpC B ν := by
          nlinarith
        have hR : (1 - (2 * (t₂ : ℝ) - 1)) * hpC B ν +
            (2 * (t₂ : ℝ) - 1) * (ν v).re < hpC B ν := by nlinarith
        linarith
    · have hre := congrArg Complex.re h
      rw [hpSeg_re, hpSeg_re] at hre
      simp only [wt, hpWrapTop] at hre
      have h1_gt : 2⁻¹ < (t₁ : ℝ) := by linarith
      have h2_le : (t₂ : ℝ) ≤ 2⁻¹ := by linarith
      have ht2_nn : 0 ≤ (t₂ : ℝ) := t₂.2.1
      have ht1_le : (t₁ : ℝ) ≤ 1 := t₁.2.2
      rcases hside_opp with ⟨hu_lt, hv_gt⟩ | ⟨hv_lt, hu_gt⟩
      · have hR : (1 - 2 * (t₂ : ℝ)) * (ν u).re + (2 * (t₂ : ℝ)) * hpC B ν ≤ hpC B ν := by
          nlinarith
        have hL : hpC B ν < (1 - (2 * (t₁ : ℝ) - 1)) * hpC B ν +
            (2 * (t₁ : ℝ) - 1) * (ν v).re := by nlinarith
        linarith
      · have hR : hpC B ν ≤ (1 - 2 * (t₂ : ℝ)) * (ν u).re + (2 * (t₂ : ℝ)) * hpC B ν := by
          nlinarith
        have hL : (1 - (2 * (t₁ : ℝ) - 1)) * hpC B ν +
            (2 * (t₁ : ℝ) - 1) * (ν v).re < hpC B ν := by nlinarith
        linarith
    · have hne : wt ≠ ν v := fun heq ↦ by
        have := congrArg Complex.im heq; simp [wt, hpWrapTop, hv_im] at this
      have hval := congrArg Subtype.val (hpSeg_inj hne h)
      simp at hval; exact Subtype.ext (by linarith)
  · intro t ht
    simp only [p, _root_.Path.trans_apply]
    split_ifs with h1
    · rw [hpSeg_im]; simp only [wt, hpWrapTop, hu_im, mul_zero, zero_add]
      have hgt0 : (0 : ℝ) < t := ht.1; linarith
    · rw [hpSeg_im]; simp only [wt, hpWrapTop, hv_im, mul_zero, add_zero]
      have hlt1 : (t : ℝ) < 1 := ht.2; linarith
  · rw [_root_.Path.trans_range, _root_.Path.trans_range, Set.union_comm,
      hpSeg_range_symm (ν v) wt, hpSeg_range_symm wt (ν u)]

private theorem hpNoVertexOnConsec {B : List V} {ν : V → ℂ}
    (hB_im : ∀ v ∈ B, (ν v).im = 0)
    (hB_mono : ∀ (i j : Fin B.length), i < j → (ν B[i]).re < (ν B[j]).re)
    (hInt_im : ∀ v, v ∉ B → (ν v).im < 0)
    {u v w : V} (huv : u ≠ v) (hw : ¬ hpIsWrap B u v)
    (hcyc : CyclicAdjacent B u v) {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1)
    (htw : _root_.Path.segment (ν u) (ν v) t = ν w) : False := by
  have hord : ∀ {a b : V} {t' : unitInterval}, a ≠ b → ¬ hpIsWrap B a b →
      (∃ i : Fin B.length, B[i] = a ∧ B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (Fin.pos i)) = b) →
      t' ∈ Ioo (0 : unitInterval) 1 → _root_.Path.segment (ν a) (ν b) t' = ν w → False := by
    intro a b t' hab hnw ⟨i, h1a, h1b⟩ ht' hseg
    have hnext : i.1 + 1 < B.length := by
      by_contra hge
      have hi_last : i.1 = B.length - 1 := by omega
      have hmod : (i.1 + 1) % B.length = 0 := by
        rw [show i.1 + 1 = B.length by omega, Nat.mod_self]
      by_cases h3 : 3 ≤ B.length
      · apply hnw; refine ⟨h3, Or.inr ⟨?_, ?_⟩⟩
        · rw [← h1a]; simp only [Fin.getElem_fin, hi_last]
        · rw [← h1b]; simp only [hmod]
      · have hlen2 : B.length = 2 := by
          have hpos : 0 < B.length := Fin.pos i
          by_cases h1len : B.length = 1
          · exfalso; apply hab; rw [← h1a, ← h1b]
            have hi0 : i.1 = 0 := by omega
            simp only [Fin.getElem_fin, hi0, h1len, Nat.mod_self]
          · omega
        have him := congrArg Complex.im hseg
        rw [hpSeg_im, hB_im a (h1a ▸ List.getElem_mem _),
          hB_im b (h1b ▸ List.getElem_mem _)] at him
        have hwB : w ∈ B := by by_contra hwNB; linarith [hInt_im w hwNB]
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hwB
        have hre := congrArg Complex.re hseg
        rw [hpSeg_re, ← h1a, ← h1b] at hre
        have hi1 : i.1 = 1 := by omega
        simp only [Fin.getElem_fin, hi1, hlen2, Nat.mod_self] at hre
        have hlt01 : (ν B[0]).re < (ν B[1]).re := by
          simpa only [Fin.getElem_fin] using
            hB_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        have hk01 : k = 0 ∨ k = 1 := by omega
        have ht0 : (0 : ℝ) < t' := ht'.1; have ht1 : (t' : ℝ) < 1 := ht'.2
        rcases hk01 with rfl | rfl <;> nlinarith
    have him := congrArg Complex.im hseg
    rw [hpSeg_im, hB_im a (h1a ▸ List.getElem_mem _),
      hB_im b (h1b ▸ List.getElem_mem _)] at him
    have hwB : w ∈ B := by by_contra hwNB; linarith [hInt_im w hwNB]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hwB
    have hre := congrArg Complex.re hseg
    rw [hpSeg_re, ← h1a, ← h1b] at hre
    have hmod : (i.1 + 1) % B.length = i.1 + 1 := Nat.mod_eq_of_lt hnext
    simp only [Fin.getElem_fin, hmod] at hre
    have hlt_ab : (ν B[i.1]).re < (ν B[i.1 + 1]).re := by
      simpa only [Fin.getElem_fin] using
        hB_mono i ⟨i.1 + 1, hnext⟩ (Fin.mk_lt_mk.mpr (by omega))
    have ht0 : (0 : ℝ) < t' := ht'.1; have ht1 : (t' : ℝ) < 1 := ht'.2
    have hbetween : (ν B[i.1]).re < (ν B[k]).re ∧ (ν B[k]).re < (ν B[i.1 + 1]).re := by
      constructor <;> nlinarith
    by_cases hki : k ≤ i.1
    · rcases eq_or_lt_of_le hki with rfl | hlt
      · linarith
      · have hlt' : (ν B[k]).re < (ν B[i.1]).re := by
          simpa only [Fin.getElem_fin] using hB_mono ⟨k, hk⟩ i hlt
        linarith
    · have hge : i.1 + 1 ≤ k := by omega
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith
      · have hlt' : (ν B[i.1 + 1]).re < (ν B[k]).re := by
          simpa only [Fin.getElem_fin] using hB_mono ⟨i.1 + 1, hnext⟩ ⟨k, hk⟩ hlt
        linarith
  obtain ⟨i, h1 | h2⟩ := hcyc
  · exact hord huv hw ⟨i, h1⟩ ht htw
  · have hmem : ν w ∈ (_root_.Path.segment (ν v) (ν u)) '' Ioo (0 : unitInterval) 1 := by
      rw [hpSeg_Ioo_symm]; exact ⟨t, ht, htw⟩
    obtain ⟨t', ht', hseg'⟩ := hmem
    have hnw' : ¬ hpIsWrap B v u := fun ⟨h3, h12⟩ ↦ hw ⟨h3, h12.elim
      (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
    exact hord huv.symm hnw' ⟨i, h2⟩ ht' hseg'

private theorem hpSpoke_vs_wrap {B : List V} {ν : V → ℂ}
    (hB_im : ∀ v ∈ B, (ν v).im = 0)
    (hB_mono : ∀ (i j : Fin B.length), i < j → (ν B[i]).re < (ν B[j]).re)
    (b u v : V) (hb : b ∈ B) (hw : hpIsWrap B u v)
    (t₁ : unitInterval) (ht₁ : t₁ ∈ Ioo (0 : unitInterval) 1)
    (t₂ : unitInterval) (_ht₂ : t₂ ∈ Ioo (0 : unitInterval) 1) :
    _root_.Path.segment (hpApex B ν) (ν b) t₁ ≠
      ((_root_.Path.segment (ν u) (hpWrapTop B ν)).trans
        (_root_.Path.segment (hpWrapTop B ν) (ν v))) t₂ := by
  intro heq
  obtain ⟨h3, hpair⟩ := hw
  have hpos : 0 < B.length := by omega
  have hx0 : (ν B[0]).re = hpXMin B ν := by simp [hpXMin, hpos]
  have hxL : (ν B[B.length - 1]).re = hpXMax B ν := by simp [hpXMax, hpos]
  have ha_pos : 0 < hpXMax B ν - hpXMin B ν := by
    rw [← hx0, ← hxL]
    have hlt : (ν B[0]).re < (ν B[B.length - 1]).re := by
      simpa only [Fin.getElem_fin] using
        hB_mono ⟨0, hpos⟩ ⟨B.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    linarith
  obtain ⟨kb, hkb, rfl⟩ := List.mem_iff_getElem.mp hb
  have hxb_lo : hpXMin B ν ≤ (ν B[kb]).re := by
    rw [← hx0]
    rcases eq_or_lt_of_le (Nat.zero_le kb) with h0 | h0
    · subst h0; exact le_refl _
    · exact (hB_mono ⟨0, hpos⟩ ⟨kb, hkb⟩ h0).le
  have hxb_hi : (ν B[kb]).re ≤ hpXMax B ν := by
    rw [← hxL]
    have hle : kb ≤ B.length - 1 := by omega
    rcases eq_or_lt_of_le hle with hlast | hlast
    · subst hlast; exact le_refl _
    · exact (hB_mono ⟨kb, hkb⟩ ⟨B.length - 1, by omega⟩ hlast).le
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  rw [hpSeg_re] at hre; rw [hpSeg_im] at him
  simp only [hpApex, hB_im B[kb] hb, _root_.Path.trans_apply] at hre him
  have hu_im : (ν u).im = 0 := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hB_im _ (List.getElem_mem _)
  have hv_im : (ν v).im = 0 := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hB_im _ (List.getElem_mem _)
  have ht1_0 : (0 : ℝ) < t₁ := ht₁.1
  have ht1_1 : (t₁ : ℝ) < 1 := ht₁.2
  have hre_bound : |((1 - (t₁ : ℝ)) * hpC B ν + (t₁ : ℝ) * (ν B[kb]).re) - hpC B ν| ≤
      (t₁ : ℝ) * ((hpXMax B ν - hpXMin B ν) / 2) := by
    have hdiff : ((1 - (t₁ : ℝ)) * hpC B ν + (t₁ : ℝ) * (ν B[kb]).re) - hpC B ν =
        (t₁ : ℝ) * ((ν B[kb]).re - hpC B ν) := by ring
    rw [hdiff, abs_mul, abs_of_pos ht1_0]
    refine mul_le_mul_of_nonneg_left ?_ ht1_0.le
    rw [abs_le]; dsimp only [hpC]; constructor <;> linarith
  split_ifs at hre him with hhalf
  · rw [hpSeg_re] at hre; rw [hpSeg_im] at him
    simp only [hpWrapTop, hu_im] at hre him
    have hure : (ν u).re = hpXMin B ν ∨ (ν u).re = hpXMax B ν := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hx0
      · exact Or.inr hxL
    have h1m : 1 - 2 * (t₂ : ℝ) = (1 + (t₁ : ℝ)) / 2 := by linarith
    have hdiff2 : |(1 - 2 * (t₂ : ℝ)) * (ν u).re + 2 * (t₂ : ℝ) * hpC B ν - hpC B ν| =
        ((1 + (t₁ : ℝ)) / 2) * ((hpXMax B ν - hpXMin B ν) / 2) := by
      rw [show (1 - 2 * (t₂ : ℝ)) * (ν u).re + 2 * (t₂ : ℝ) * hpC B ν - hpC B ν =
          (1 - 2 * (t₂ : ℝ)) * ((ν u).re - hpC B ν) by ring, abs_mul, h1m,
        abs_of_pos (by linarith)]
      congr 1
      rcases hure with h | h <;> rw [h]
      · rw [show hpXMin B ν - hpC B ν = -((hpXMax B ν - hpXMin B ν) / 2) by simp [hpC]; ring,
          abs_neg, abs_of_pos (by linarith)]
      · rw [show hpXMax B ν - hpC B ν = (hpXMax B ν - hpXMin B ν) / 2 by simp [hpC]; ring,
          abs_of_pos (by linarith)]
    rw [hre, hdiff2] at hre_bound
    nlinarith
  · rw [hpSeg_re] at hre; rw [hpSeg_im] at him
    simp only [hpWrapTop, hv_im] at hre him
    have hvre : (ν v).re = hpXMin B ν ∨ (ν v).re = hpXMax B ν := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr hxL
      · exact Or.inl hx0
    have h2t2 : 2 * (t₂ : ℝ) - 1 = (1 + (t₁ : ℝ)) / 2 := by linarith
    have hdiff2 : |(1 - (2 * (t₂ : ℝ) - 1)) * hpC B ν + (2 * (t₂ : ℝ) - 1) * (ν v).re - hpC B ν| =
        ((1 + (t₁ : ℝ)) / 2) * ((hpXMax B ν - hpXMin B ν) / 2) := by
      rw [show (1 - (2 * (t₂ : ℝ) - 1)) * hpC B ν + (2 * (t₂ : ℝ) - 1) * (ν v).re - hpC B ν =
          (2 * (t₂ : ℝ) - 1) * ((ν v).re - hpC B ν) by ring, abs_mul, h2t2,
        abs_of_pos (by linarith)]
      congr 1
      rcases hvre with h | h <;> rw [h]
      · rw [show hpXMin B ν - hpC B ν = -((hpXMax B ν - hpXMin B ν) / 2) by simp [hpC]; ring,
          abs_neg, abs_of_pos (by linarith)]
      · rw [show hpXMax B ν - hpC B ν = (hpXMax B ν - hpXMin B ν) / 2 by simp [hpC]; ring,
          abs_of_pos (by linarith)]
    rw [hre, hdiff2] at hre_bound
    nlinarith

private theorem hpCyc_disj {G : SimpleGraph V} {B : List V} {ν : V → ℂ}
    (hB_mono : ∀ (i j : Fin B.length), i < j → (ν B[i]).re < (ν B[j]).re)
    (hEdge_im : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ B → v ∈ B → CyclicAdjacent B u v)
    {u v u' v' : V} (h : (wheelExtend G B).Adj (some u) (some v))
    (h' : (wheelExtend G B).Adj (some u') (some v'))
    (hu : u ∈ B) (hv : v ∈ B) (hu' : u' ∈ B) (hv' : v' ∈ B)
    (hnw : ¬ hpIsWrap B u v) (hnw' : ¬ hpIsWrap B u' v')
    (hne : s(u, v) ≠ s(u', v')) :
    Disjoint ((_root_.Path.segment (ν u) (ν v)) '' Ioo (0 : unitInterval) 1)
      ((_root_.Path.segment (ν u') (ν v')) '' Ioo (0 : unitInterval) 1) := by
  have hc1 : CyclicAdjacent B u v := h.2.elim (fun hg ↦ hEdge_im hg hu hv) id
  have hc2 : CyclicAdjacent B u' v' := h'.2.elim (fun hg ↦ hEdge_im hg hu' hv') id
  have hidx : ∀ {a b : V}, a ≠ b → CyclicAdjacent B a b → ¬ hpIsWrap B a b →
      ∃ i : ℕ, ∃ hi : i + 1 < B.length, s(a, b) = s(B[i], B[i + 1]) := by
    intro a b hab hc hnwab
    obtain ⟨i, h1 | h2⟩ := hc
    · by_cases hlt : i.1 + 1 < B.length
      · refine ⟨i.1, hlt, ?_⟩
        have hm : (i.1 + 1) % B.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
        rw [← h1.1, ← h1.2]; simp only [Fin.getElem_fin, hm]
      · have hi_last : i.1 = B.length - 1 := by omega
        have hm : (i.1 + 1) % B.length = 0 := by
          rw [show i.1 + 1 = B.length by omega, Nat.mod_self]
        by_cases h3 : 3 ≤ B.length
        · exfalso; apply hnwab; refine ⟨h3, Or.inr ⟨?_, ?_⟩⟩
          · rw [← h1.1]; simp only [Fin.getElem_fin, hi_last]
          · rw [← h1.2]; simp only [Fin.getElem_fin, hm]
        · have hlen2 : B.length = 2 := by
            have hpos := Fin.pos i
            by_cases h1l : B.length = 1
            · exfalso; apply hab; rw [← h1.1, ← h1.2]
              have hi0 : i.1 = 0 := by omega
              simp only [Fin.getElem_fin, hi0, h1l, Nat.mod_self]
            · omega
          refine ⟨0, by omega, ?_⟩
          rw [← h1.1, ← h1.2, Sym2.eq_swap]
          have hia : i.1 = 1 := by omega
          simp only [Fin.getElem_fin, hia, hlen2, Nat.mod_self]
    · by_cases hlt : i.1 + 1 < B.length
      · refine ⟨i.1, hlt, ?_⟩
        have hm : (i.1 + 1) % B.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
        rw [← h2.1, ← h2.2, Sym2.eq_swap]; simp only [Fin.getElem_fin, hm]
      · have hi_last : i.1 = B.length - 1 := by omega
        have hm : (i.1 + 1) % B.length = 0 := by
          rw [show i.1 + 1 = B.length by omega, Nat.mod_self]
        by_cases h3 : 3 ≤ B.length
        · exfalso; apply hnwab; refine ⟨h3, Or.inl ⟨?_, ?_⟩⟩
          · rw [← h2.2]; simp only [Fin.getElem_fin, hm]
          · rw [← h2.1]; simp only [Fin.getElem_fin, hi_last]
        · have hlen2 : B.length = 2 := by
            have hpos := Fin.pos i
            by_cases h1l : B.length = 1
            · exfalso; apply hab; rw [← h2.1, ← h2.2]
              have hi0 : i.1 = 0 := by omega
              simp only [Fin.getElem_fin, hi0, h1l, Nat.mod_self]
            · omega
          refine ⟨0, by omega, ?_⟩
          rw [← h2.1, ← h2.2]
          have hia : i.1 = 1 := by omega
          simp only [Fin.getElem_fin, hia, hlen2, Nat.mod_self]
  obtain ⟨i, hi, hs1⟩ := hidx h.1 hc1 hnw
  obtain ⟨j, hj, hs2⟩ := hidx h'.1 hc2 hnw'
  have hij : i ≠ j := fun heq ↦ hne (hs1.trans (heq ▸ hs2.symm))
  rw [Set.disjoint_left]
  rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
  have hre := congrArg Complex.re heq
  rw [hpSeg_re, hpSeg_re] at hre
  have hrange : ∀ {a b : V} (k : ℕ) (hk : k + 1 < B.length),
      s(a, b) = s(B[k], B[k + 1]) →
      ∀ t ∈ Ioo (0 : unitInterval) 1,
        (ν B[k]).re < (1 - (t : ℝ)) * (ν a).re + (t : ℝ) * (ν b).re ∧
        (1 - (t : ℝ)) * (ν a).re + (t : ℝ) * (ν b).re < (ν B[k + 1]).re := by
    intro a b k hk hs t ht
    have hlt : (ν B[k]).re < (ν B[k + 1]).re := by
      simpa only [Fin.getElem_fin] using
        hB_mono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.mk_lt_mk.mpr (by omega))
    have ht0 : (0 : ℝ) < t := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  have hr1 := hrange i hi hs1 t₁ ht₁
  have hr2 := hrange j hj hs2 t₂ ht₂
  rw [← hre] at hr1
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i + 1 ≤ j := hlt
    have hm : (ν B[i + 1]).re ≤ (ν B[j]).re := by
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact le_refl _
      · simpa only [Fin.getElem_fin] using (hB_mono ⟨i + 1, hi⟩ ⟨j, by omega⟩ hlt').le
    linarith
  · have hle : j + 1 ≤ i := hgt
    have hm : (ν B[j + 1]).re ≤ (ν B[i]).re := by
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact le_refl _
      · simpa only [Fin.getElem_fin] using (hB_mono ⟨j + 1, hj⟩ ⟨i, by omega⟩ hlt').le
    linarith

/-- A straight-line planar drawing `(ν, seg)` of `G` in the closed lower half-plane `{z | z.im ≤ 0}`
whose boundary vertices `B : List V` are placed on the real axis `{z : ℂ | z.im = 0}` with
strictly increasing real parts, and whose remaining vertices lie strictly in `{z : ℂ | z.im < 0}`,
yields `IsOuterPlaneGraph G B`. -/
theorem isOuterPlaneGraph_of_halfPlane_drawing {G : SimpleGraph V} {B : List V}
    (ν : V → ℂ)
    (hD : G.IsPlanarDrawing ν (fun _ _ _ ↦ _root_.Path.segment (ν _) (ν _)))
    (hB_im : ∀ v ∈ B, (ν v).im = 0)
    (hB_mono : ∀ (i j : Fin B.length), i < j → (ν B[i]).re < (ν B[j]).re)
    (hInt_im : ∀ v, v ∉ B → (ν v).im < 0)
    (hEdge_im : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ B → v ∈ B → CyclicAdjacent B u v) :
    IsOuterPlaneGraph G B := by
  classical
  have hnd : B.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (hB_mono i j hlt)) (congrArg Complex.re (congrArg ν hij))
    · exact (ne_of_gt (hB_mono j i hgt)) (congrArg Complex.re (congrArg ν hij))
  refine ⟨hnd, ?_⟩
  let ν' : Option V → ℂ
    | none => hpApex B ν
    | some v => ν v
  have hv_im_le : ∀ w : V, (ν w).im ≤ 0 := fun w ↦ by
    by_cases hw : w ∈ B
    · rw [hB_im w hw]
    · exact (hInt_im w hw).le
  have hinj' : Function.Injective ν' := by
    rintro (_ | u) (_ | v) h
    · rfl
    · exfalso
      have him := hv_im_le v
      have h1 : (1 : ℝ) = (ν v).im := congrArg Complex.im h
      linarith
    · exfalso
      have him := hv_im_le u
      have h1 : (ν u).im = (1 : ℝ) := congrArg Complex.im h
      linarith
    · exact congrArg some (hD.injective_vertex h)
  let γ' : ∀ ⦃x y : Option V⦄, (wheelExtend G B).Adj x y → _root_.Path (ν' x) (ν' y) :=
    fun {x y} _ ↦
      match x, y with
      | none, some v => _root_.Path.segment (hpApex B ν) (ν v)
      | some u, none => _root_.Path.segment (ν u) (hpApex B ν)
      | some u, some v =>
        if hpIsWrap B u v then
          (_root_.Path.segment (ν u) (hpWrapTop B ν)).trans
            (_root_.Path.segment (hpWrapTop B ν) (ν v))
        else
          _root_.Path.segment (ν u) (ν v)
  refine isTopologicallyPlanar_iff.mpr ⟨ν', γ', isPlanarDrawing_iff.mpr ⟨hinj', ?_, ?_, ?_, ?_⟩⟩
  · -- Injectivity of each edge arc `γ' h`
    rintro (_ | u) (_ | v) h
    · exact h.elim
    · exact hpSeg_inj (fun heq ↦ by have : (none : Option V) = some v := hinj' heq; cases this)
    · exact hpSeg_inj (fun heq ↦ by have : (some u : Option V) = none := hinj' heq; cases this)
    · dsimp only [γ']
      split_ifs with hw
      · obtain ⟨h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hw
        · exact (hpWrap_props hB_im hB_mono _ _ h3 (Or.inl rfl) (Or.inr rfl) h.1).1
        · exact (hpWrap_props hB_im hB_mono _ _ h3 (Or.inr rfl) (Or.inl rfl) h.1).1
      · exact hpSeg_inj (fun heq ↦ h.1 (hD.injective_vertex heq))
  · -- Symmetry of range for `γ' h.symm` vs `γ' h`
    rintro (_ | u) (_ | v) h
    · exact h.elim
    · exact hpSeg_range_symm (ν v) (hpApex B ν)
    · exact hpSeg_range_symm (hpApex B ν) (ν u)
    · dsimp only [γ']
      have hw_iff : hpIsWrap B v u ↔ hpIsWrap B u v := by
        unfold hpIsWrap
        constructor <;> rintro ⟨h3, h1 | h2⟩
        · exact ⟨h3, Or.inr ⟨h1.2, h1.1⟩⟩
        · exact ⟨h3, Or.inl ⟨h2.2, h2.1⟩⟩
        · exact ⟨h3, Or.inr ⟨h1.2, h1.1⟩⟩
        · exact ⟨h3, Or.inl ⟨h2.2, h2.1⟩⟩
      by_cases hw : hpIsWrap B u v
      · have hw' : hpIsWrap B v u := hw_iff.mpr hw
        simp only [hw, hw', ↓reduceIte]
        obtain ⟨h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hw
        · exact (hpWrap_props hB_im hB_mono _ _ h3 (Or.inl rfl) (Or.inr rfl) h.1).2.2
        · exact (hpWrap_props hB_im hB_mono _ _ h3 (Or.inr rfl) (Or.inl rfl) h.1).2.2
      · have hw' : ¬ hpIsWrap B v u := fun h' ↦ hw (hw_iff.mp h')
        simp only [hw, hw', ↓reduceIte]
        exact hpSeg_range_symm (ν v) (ν u)
  · -- No placed vertex lies in the open interior of any edge arc
    rintro (_ | u) (_ | v) h
    · exact h.elim
    · rintro (_ | w) ⟨t, ht, htw⟩
      · have him := congrArg Complex.im htw
        rw [hpSeg_im] at him
        simp only [ν', hpApex, hB_im v h] at him
        have : (0 : ℝ) < t := ht.1; linarith
      · have him := congrArg Complex.im htw
        rw [hpSeg_im] at him
        simp only [ν', hpApex, hB_im v h] at him
        have hw0 := hv_im_le w; have : (t : ℝ) < 1 := ht.2; linarith
    · rintro (_ | w) ⟨t, ht, htw⟩
      · have him := congrArg Complex.im htw
        rw [hpSeg_im] at him
        simp only [ν', hpApex, hB_im u h] at him
        have : (t : ℝ) < 1 := ht.2; linarith
      · have him := congrArg Complex.im htw
        rw [hpSeg_im] at him
        simp only [ν', hpApex, hB_im u h] at him
        have hw0 := hv_im_le w; have : (0 : ℝ) < t := ht.1; linarith
    · rintro (_ | w) ⟨t, ht, htw⟩
      · dsimp only [γ', ν'] at htw
        split_ifs at htw with hw
        · obtain ⟨h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hw <;>
          · have hlt : hpXMin B ν < hpXMax B ν := by
              simp only [hpXMin, hpXMax, show 0 < B.length by omega, ↓reduceDIte]
              exact hB_mono ⟨0, by omega⟩ ⟨B.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
            have hre := congrArg Complex.re htw
            have him := congrArg Complex.im htw
            simp only [_root_.Path.trans_apply] at hre him
            split_ifs at hre him with hhalf <;>
            · rw [hpSeg_re] at hre; rw [hpSeg_im] at him
              have h0 : (ν B[0]).im = 0 := hB_im _ (List.getElem_mem _)
              have hL : (ν B[B.length - 1]).im = 0 := hB_im _ (List.getElem_mem _)
              have hx0 : (ν B[0]).re = hpXMin B ν := by simp [hpXMin, show 0 < B.length by omega]
              have hxL : (ν B[B.length - 1]).re = hpXMax B ν := by
                simp [hpXMax, show 0 < B.length by omega]
              simp only [hpApex, hpWrapTop, h0, hL, hx0, hxL] at hre him
              dsimp only [hpC] at hre; nlinarith
        · have him := congrArg Complex.im htw
          rw [hpSeg_im] at him
          have hu0 := hv_im_le u; have hv0 := hv_im_le v
          have h1 : (0 : ℝ) ≤ 1 - t := sub_nonneg.mpr t.2.2
          have h2 : (0 : ℝ) ≤ t := t.2.1
          simp only [hpApex] at him; nlinarith
      · dsimp only [γ', ν'] at htw
        split_ifs at htw with hw
        · obtain ⟨h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hw
          · have hpos := (hpWrap_props hB_im hB_mono _ _ h3 (Or.inl rfl) (Or.inr rfl) h.1).2.1 t ht
            rw [htw] at hpos; linarith [hv_im_le w]
          · have hpos := (hpWrap_props hB_im hB_mono _ _ h3 (Or.inr rfl) (Or.inl rfl) h.1).2.1 t ht
            rw [htw] at hpos; linarith [hv_im_le w]
        · rcases h.2 with hGadj | hcyc
          · exact hD.vertex_notMem_image_Ioo hGadj w ⟨t, ht, htw⟩
          · exact hpNoVertexOnConsec hB_im hB_mono hInt_im h.1 hw hcyc ht htw
  · -- Disjoint open interiors for distinct unoriented edges
    have hnonwrap_im : ∀ {u v : V} (h : (wheelExtend G B).Adj (some u) (some v)),
        ¬ hpIsWrap B u v → ∀ t ∈ Ioo (0 : unitInterval) 1,
          (γ' h t).im ≤ 0 ∧ ((u ∉ B ∨ v ∉ B) → (γ' h t).im < 0) := by
      intro u v h hnw t ht
      simp only [γ', hnw, ↓reduceIte, hpSeg_im]
      have hu := hv_im_le u; have hv := hv_im_le v
      have h0 : (0 : ℝ) < t := ht.1; have h1 : (t : ℝ) < 1 := ht.2
      refine ⟨by nlinarith, fun hor ↦ ?_⟩
      rcases hor with huN | hvN
      · have := hInt_im u huN; nlinarith
      · have := hInt_im v hvN; nlinarith
    have hspoke_disj : ∀ {b₁ b₂ : V}, b₁ ∈ B → b₂ ∈ B → b₁ ≠ b₂ →
        Disjoint ((_root_.Path.segment (hpApex B ν) (ν b₁)) '' Ioo (0 : unitInterval) 1)
          ((_root_.Path.segment (hpApex B ν) (ν b₂)) '' Ioo (0 : unitInterval) 1) := by
      intro b₁ b₂ hb₁ hb₂ hne
      rw [Set.disjoint_left]
      rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      have him := congrArg Complex.im heq
      have hre := congrArg Complex.re heq
      rw [hpSeg_im, hpSeg_im, hB_im b₁ hb₁, hB_im b₂ hb₂] at him
      rw [hpSeg_re, hpSeg_re] at hre
      simp only [hpApex] at him hre
      have ht_eq : (t₁ : ℝ) = (t₂ : ℝ) := by linarith
      rw [← ht_eq] at hre
      have ht1_pos : (0 : ℝ) < t₁ := ht₁.1
      have hre_eq : (ν b₁).re = (ν b₂).re := by nlinarith
      exact hne (hD.injective_vertex (Complex.ext hre_eq (by rw [hB_im b₁ hb₁, hB_im b₂ hb₂])))
    rintro (_ | u) (_ | v) (_ | u') (_ | v') h h' hne
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h'.elim
    · exact hspoke_disj h h' (fun heq ↦ hne (by rw [heq]))
    · rw [hpSeg_Ioo_symm (ν u') (hpApex B ν)]
      exact hspoke_disj h h' (fun heq ↦ hne (by rw [heq, Sym2.eq_swap]))
    · rw [Set.disjoint_left]
      rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      dsimp only [γ'] at heq
      split_ifs at heq with hw'
      · exact hpSpoke_vs_wrap hB_im hB_mono v u' v' h hw' t₁ ht₁ t₂ ht₂ heq.symm
      · have him1 : 0 < (_root_.Path.segment (hpApex B ν) (ν v) t₁).im := by
          have hlt : (t₁ : ℝ) < 1 := ht₁.2
          rw [hpSeg_im, hB_im v h]; simp only [hpApex]; linarith
        have him2 : (_root_.Path.segment (ν u') (ν v') t₂).im ≤ 0 := by
          simpa [γ', hw'] using (hnonwrap_im h' hw' t₂ ht₂).1
        rw [heq] at him2; linarith
    · exact h'.elim
    · rw [hpSeg_Ioo_symm (ν u) (hpApex B ν)]
      exact hspoke_disj h h' (fun heq ↦ hne (by rw [heq, Sym2.eq_swap]))
    · rw [hpSeg_Ioo_symm (ν u) (hpApex B ν), hpSeg_Ioo_symm (ν u') (hpApex B ν)]
      exact hspoke_disj h h' (fun heq ↦ hne (by rw [heq]))
    · rw [hpSeg_Ioo_symm (ν u) (hpApex B ν), Set.disjoint_left]
      rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      dsimp only [γ'] at heq
      split_ifs at heq with hw'
      · exact hpSpoke_vs_wrap hB_im hB_mono u u' v' h hw' t₁ ht₁ t₂ ht₂ heq.symm
      · have him1 : 0 < (_root_.Path.segment (hpApex B ν) (ν u) t₁).im := by
          have hlt : (t₁ : ℝ) < 1 := ht₁.2
          rw [hpSeg_im, hB_im u h]; simp only [hpApex]; linarith
        have him2 : (_root_.Path.segment (ν u') (ν v') t₂).im ≤ 0 := by
          simpa [γ', hw'] using (hnonwrap_im h' hw' t₂ ht₂).1
        rw [heq] at him2; linarith
    · exact h'.elim
    · rw [Set.disjoint_left]
      rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      dsimp only [γ'] at heq ⊢
      split_ifs at heq with hw
      · exact hpSpoke_vs_wrap hB_im hB_mono v' u v h' hw t₂ ht₂ t₁ ht₁ heq
      · have him1 : 0 < (_root_.Path.segment (hpApex B ν) (ν v') t₂).im := by
          have hlt : (t₂ : ℝ) < 1 := ht₂.2
          rw [hpSeg_im, hB_im v' h']; simp only [hpApex]; linarith
        have him2 : (_root_.Path.segment (ν u) (ν v) t₁).im ≤ 0 := by
          simpa [γ', hw] using (hnonwrap_im h hw t₁ ht₁).1
        rw [heq] at him1; linarith
    · rw [hpSeg_Ioo_symm (ν u') (hpApex B ν), Set.disjoint_left]
      rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      dsimp only [γ'] at heq ⊢
      split_ifs at heq with hw
      · exact hpSpoke_vs_wrap hB_im hB_mono u' u v h' hw t₂ ht₂ t₁ ht₁ heq
      · have him1 : 0 < (_root_.Path.segment (hpApex B ν) (ν u') t₂).im := by
          have hlt : (t₂ : ℝ) < 1 := ht₂.2
          rw [hpSeg_im, hB_im u' h']; simp only [hpApex]; linarith
        have him2 : (_root_.Path.segment (ν u) (ν v) t₁).im ≤ 0 := by
          simpa [γ', hw] using (hnonwrap_im h hw t₁ ht₁).1
        rw [heq] at him1; linarith
    · have hne_uv : s(u, v) ≠ s(u', v') := fun heq ↦ hne (by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap)
      by_cases hw : hpIsWrap B u v <;> by_cases hw' : hpIsWrap B u' v'
      · exfalso
        obtain ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hw <;>
          obtain ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hw' <;>
          subst h1 <;> subst h2
        · exact hne_uv rfl
        · exact hne_uv Sym2.eq_swap
        · exact hne_uv Sym2.eq_swap
        · exact hne_uv rfl
      · rw [Set.disjoint_left]
        rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        dsimp only [γ'] at heq ⊢
        simp only [hw, hw', ↓reduceIte] at heq ⊢
        obtain ⟨h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hw
        · have hp := (hpWrap_props hB_im hB_mono _ _ h3 (Or.inl rfl) (Or.inr rfl) h.1).2.1 t₁ ht₁
          have hle := (hnonwrap_im h' hw' t₂ ht₂).1
          simp only [γ', hw', ↓reduceIte] at hle; rw [heq] at hle; linarith
        · have hp := (hpWrap_props hB_im hB_mono _ _ h3 (Or.inr rfl) (Or.inl rfl) h.1).2.1 t₁ ht₁
          have hle := (hnonwrap_im h' hw' t₂ ht₂).1
          simp only [γ', hw', ↓reduceIte] at hle; rw [heq] at hle; linarith
      · rw [Set.disjoint_left]
        rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        dsimp only [γ'] at heq ⊢
        simp only [hw, hw', ↓reduceIte] at heq ⊢
        obtain ⟨h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hw'
        · have hp := (hpWrap_props hB_im hB_mono _ _ h3 (Or.inl rfl) (Or.inr rfl) h'.1).2.1 t₂ ht₂
          have hle := (hnonwrap_im h hw t₁ ht₁).1
          simp only [γ', hw, ↓reduceIte] at hle; rw [← heq] at hle; linarith
        · have hp := (hpWrap_props hB_im hB_mono _ _ h3 (Or.inr rfl) (Or.inl rfl) h'.1).2.1 t₂ ht₂
          have hle := (hnonwrap_im h hw t₁ ht₁).1
          simp only [γ', hw, ↓reduceIte] at hle; rw [← heq] at hle; linarith
      · dsimp only [γ']
        simp only [hw, hw', ↓reduceIte]
        by_cases h1B : u ∈ B ∧ v ∈ B <;> by_cases h2B : u' ∈ B ∧ v' ∈ B
        · exact hpCyc_disj hB_mono hEdge_im h h' h1B.1 h1B.2 h2B.1 h2B.2 hw hw' hne_uv
        · rw [Set.disjoint_left]
          rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
          have him1 : (_root_.Path.segment (ν u) (ν v) t₁).im = 0 := by
            rw [hpSeg_im, hB_im u h1B.1, hB_im v h1B.2]; ring
          have him2 : (_root_.Path.segment (ν u') (ν v') t₂).im < 0 := by
            simpa [γ', hw'] using (hnonwrap_im h' hw' t₂ ht₂).2 (not_and_or.mp h2B)
          dsimp only at heq; rw [heq] at him2; linarith
        · rw [Set.disjoint_left]
          rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
          have him1 : (_root_.Path.segment (ν u) (ν v) t₁).im < 0 := by
            simpa [γ', hw] using (hnonwrap_im h hw t₁ ht₁).2 (not_and_or.mp h1B)
          have him2 : (_root_.Path.segment (ν u') (ν v') t₂).im = 0 := by
            rw [hpSeg_im, hB_im u' h2B.1, hB_im v' h2B.2]; ring
          dsimp only at heq; rw [heq] at him2; linarith
        · have hG1 : G.Adj u v := h.2.resolve_right fun ⟨i, hab⟩ ↦ by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1B ⟨List.getElem_mem _, List.getElem_mem _⟩
            · exact h1B ⟨List.getElem_mem _, List.getElem_mem _⟩
          have hG2 : G.Adj u' v' := h'.2.resolve_right fun ⟨i, hab⟩ ↦ by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h2B ⟨List.getElem_mem _, List.getElem_mem _⟩
            · exact h2B ⟨List.getElem_mem _, List.getElem_mem _⟩
          exact hD.disjoint_image_Ioo hG1 hG2 hne_uv

end HalfPlaneDrawing

end Papers.arxiv_2108_12879
