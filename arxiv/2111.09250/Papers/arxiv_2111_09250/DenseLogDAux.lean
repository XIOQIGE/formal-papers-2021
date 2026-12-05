module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.MainProofsAux

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditioned Dense-Regime Shape Counting, Middle, and Left Bounds (`thm:informal-logd`)

Unconditioned shape-counting weights `cDense` and `cDenseWithTriv` together with high-probability
operator-norm bounds for the unconditioned middle matrix `augDecompF0Nontrivial` and Loewner
well-conditioning of `augLeftSumMatrix` in the dense/almost-dense regime `d_deg ∈ (n^{1/2}, n/2]`
of Theorem 1.2 (`thm:informal-logd`, `introduction.tex:196-207`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Unconditioned Dense Shape Counting (`cDense`, `cDenseWithTriv`) -/

/-- Unconditioned dense-regime shape counting denominator for nontrivial permissible shapes on at
most `D_V` vertices. -/
@[expose] noncomputable def cDense (D_V : ℕ) (α : AugShape) : ℝ :=
  2 * ((D_V + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((D_V + 3) * α.nonABVerts.card)

/-- Formula for `cDense`. -/
theorem cDense_eq (D_V : ℕ) (α : AugShape) :
    cDense D_V α = 2 * ((D_V + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((D_V + 3) * α.nonABVerts.card) := rfl

/-- Trivial-inclusive unconditioned shape counting denominator for permissible shapes on at most
`D_V` vertices. -/
@[expose] noncomputable def cDenseWithTriv (D_V : ℕ) (α : AugShape) : ℝ :=
  if α.nonABVerts.card = 0 then 2 * ((D_V + 1 : ℕ) : ℝ) else 2 * cDense D_V α

/-- Formula for `cDenseWithTriv`. -/
theorem cDenseWithTriv_eq (D_V : ℕ) (α : AugShape) :
    cDenseWithTriv D_V α =
      if α.nonABVerts.card = 0 then 2 * ((D_V + 1 : ℕ) : ℝ) else 2 * cDense D_V α := rfl

/-- `cDense D_V α > 0`. -/
theorem cDense_pos (D_V : ℕ) (α : AugShape) : 0 < cDense D_V α := by
  unfold cDense; positivity

/-- `1 ≤ cDense D_V α`. -/
theorem cDense_ge_one (D_V : ℕ) (α : AugShape) : 1 ≤ cDense D_V α := by
  unfold cDense
  have h1 : (1 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_V
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((D_V + 3) * α.nonABVerts.card) := one_le_pow₀ (by norm_num)
  nlinarith

/-- `cDenseWithTriv D_V α > 0`. -/
theorem cDenseWithTriv_pos (D_V : ℕ) (α : AugShape) : 0 < cDenseWithTriv D_V α := by
  unfold cDenseWithTriv
  split_ifs
  · positivity
  · exact mul_pos (by norm_num) (cDense_pos D_V α)

/-- `1 ≤ cDenseWithTriv D_V α`. -/
theorem cDenseWithTriv_ge_one (D_V : ℕ) (α : AugShape) : 1 ≤ cDenseWithTriv D_V α := by
  unfold cDenseWithTriv
  split_ifs
  · have h1 : (1 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_V
    linarith
  · linarith [cDense_ge_one D_V α]

/-- Upper bound `cDense D_V α ≤ 2 * (D_V + 1) * (2 ^ (2 * D_V + 6)) ^ α.vertexExcess`. -/
theorem cDense_le_rpow (D_V : ℕ) (α : AugShape) :
    cDense D_V α ≤ 2 * ((D_V + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ α.vertexExcess := by
  unfold cDense
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_natCast (2 : ℝ) ((D_V + 3) * α.nonABVerts.card),
    ← Real.rpow_natCast (2 : ℝ) (2 * D_V + 6), ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hr : (α.nonABVerts.card : ℝ) ≤ 2 * α.vertexExcess := by linarith [α.vertexExcess_ge.2]
  push_cast
  have h1 : ((D_V : ℝ) + 3) * (α.nonABVerts.card : ℝ) ≤ ((D_V : ℝ) + 3) * (2 * α.vertexExcess) :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  linarith

/-- Upper bound `cDenseWithTriv D_V α ≤ 4 * (D_V + 1) * (2 ^ (2 * D_V + 6)) ^ α.vertexExcess`. -/
theorem cDenseWithTriv_le_rpow (D_V : ℕ) (α : AugShape) :
    cDenseWithTriv D_V α ≤
      4 * ((D_V + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ α.vertexExcess := by
  unfold cDenseWithTriv
  split_ifs
  · have hw : 0 ≤ α.vertexExcess := le_trans (by positivity) α.vertexExcess_ge.2
    have hge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (2 * D_V + 6)) ^ α.vertexExcess :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num)) hw
    have hD : (0 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · calc 2 * cDense D_V α
        ≤ 2 * (2 * ((D_V + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ α.vertexExcess) :=
          mul_le_mul_of_nonneg_left (cDense_le_rpow D_V α) (by norm_num)
      _ = 4 * ((D_V + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ α.vertexExcess := by ring

/-- Counting bound: any set `𝒮` of pairwise non-isomorphic permissible shapes with `α.v ≤ D_V` and
`α.nonABVerts.card = r` has cardinality at most `(D_V + 1) * 2 ^ ((D_V + 2) * r)`. -/
theorem dense_shape_count_le {d D_V r : ℕ} (𝒮 : Finset AugShape)
    (hperm : ∀ α ∈ 𝒮, α.IsPermissibleShape d)
    (hv : ∀ α ∈ 𝒮, α.v ≤ D_V)
    (hr : ∀ α ∈ 𝒮, α.nonABVerts.card = r)
    (hnoniso : ∀ α ∈ 𝒮, ∀ β ∈ 𝒮, α.IsIso β → α = β) :
    𝒮.card ≤ (D_V + 1) * 2 ^ ((D_V + 2) * r) := by
  classical
  let Code := Fin (D_V + 1) × (Fin r → Fin 4) × (Fin r → Fin D_V → Bool)
  have hcard_code : Fintype.card Code = (D_V + 1) * 2 ^ ((D_V + 2) * r) := by
    simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring_nf
  have henc : ∀ α ∈ 𝒮, ∃ (c : Code) (e : Fin α.v ≃ Fin (c.1.1 + r)),
      (∀ x : Fin α.v, (e x).1 < c.1.1 ↔ x ∈ α.U ∩ α.V) ∧
      (∀ i : Fin r,
        (c.2.1 i = 0 ↔ False) ∧
        ((c.2.1 i = 1 ↔ e.symm ⟨c.1.1 + i.1, by omega⟩ ∈ α.U) ∧
         (c.2.1 i = 2 ↔ e.symm ⟨c.1.1 + i.1, by omega⟩ ∈ α.V))) ∧
      (∀ (i : Fin r) (j : Fin D_V) (hj : j.1 < c.1.1 + r) (hne : c.1.1 + i.1 ≠ j.1),
        c.2.2 i j = true ↔
          (⟨s(e.symm ⟨c.1.1 + i.1, by omega⟩, e.symm ⟨j.1, hj⟩),
            Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hne (congrArg Fin.val (e.symm.injective h)))⟩ :
              NonDiagEdge α.v) ∈ α.E) := by
    intro α hα
    have hαp := hperm α hα
    have hαv := hv α hα
    have hαr := hr α hα
    set a : ℕ := (α.U ∩ α.V).card
    have hsum_ar : a + r = α.v := by
      have h1 : (Finset.univ \ (α.U ∩ α.V)).card + (α.U ∩ α.V).card =
          (Finset.univ : Finset (Fin α.v)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
      have h2 : (Finset.univ \ (α.U ∩ α.V)).card = r := hαr
      have h3 : (Finset.univ : Finset (Fin α.v)).card = α.v := by simp
      dsimp only [a]; omega
    have ha_lt : a < D_V + 1 := by omega
    let eAB : ↥(α.U ∩ α.V) ≃ Fin a := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]))
    let eNab : ↥α.nonABVerts ≃ Fin r := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hαr]))
    let e_fun : Fin α.v → Fin (a + r) := fun x ↦
      if hx : x ∈ α.U ∩ α.V then ⟨(eAB ⟨x, hx⟩).1, by omega⟩
      else ⟨a + (eNab ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1, by omega⟩
    have he_inj : Function.Injective e_fun := by
      intro x y hxy
      dsimp only [e_fun] at hxy
      split_ifs at hxy with hx hy hy
      · have hval : (eAB ⟨x, hx⟩).1 = (eAB ⟨y, hy⟩).1 :=
          congrArg (Fin.val : Fin (a + r) → ℕ) hxy
        exact congrArg Subtype.val (eAB.injective (Fin.ext hval))
      · have hlt := (eAB ⟨x, hx⟩).2
        have hval := congrArg (Fin.val : Fin (a + r) → ℕ) hxy; dsimp only at hval; omega
      · have hlt := (eAB ⟨y, hy⟩).2
        have hval := congrArg (Fin.val : Fin (a + r) → ℕ) hxy; dsimp only at hval; omega
      · have hval := congrArg (Fin.val : Fin (a + r) → ℕ) hxy; dsimp only at hval
        have h1 : eNab ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ =
            eNab ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (eNab.injective h1)
    let e : Fin α.v ≃ Fin (a + r) := Equiv.ofBijective e_fun
      ((Fintype.bijective_iff_injective_and_card e_fun).mpr ⟨he_inj, by simp [hsum_ar]⟩)
    have he_lt_iff : ∀ x : Fin α.v, (e x).1 < a ↔ x ∈ α.U ∩ α.V := fun x ↦ by
      change (e_fun x).1 < a ↔ x ∈ α.U ∩ α.V
      dsimp only [e_fun]; split_ifs with hx
      · exact ⟨fun _ ↦ hx, fun _ ↦ (eAB ⟨x, hx⟩).2⟩
      · exact ⟨fun h ↦ by dsimp only at h; omega, fun h ↦ (hx h).elim⟩
    have he_symm_not_inter : ∀ i : Fin r,
        e.symm ⟨a + i.1, by omega⟩ ∉ α.U ∩ α.V := fun i hmem ↦ by
      have h1 := (he_lt_iff (e.symm ⟨a + i.1, by omega⟩)).mpr hmem
      simp only [Equiv.apply_symm_apply] at h1; omega
    let uvCode : Fin r → Fin 4 := fun i ↦
      let x := e.symm ⟨a + i.1, by omega⟩
      if x ∈ α.U then 1 else if x ∈ α.V then 2 else 3
    let edgeCode : Fin r → Fin D_V → Bool := fun i j ↦
      if hj : j.1 < a + r then
        if hne : a + i.1 ≠ j.1 then
          @decide ((⟨s(e.symm ⟨a + i.1, by omega⟩, e.symm ⟨j.1, hj⟩),
            Sym2.mk_isDiag_iff.not.mpr
              (fun h ↦ hne (congrArg Fin.val (e.symm.injective h)))⟩ : NonDiagEdge α.v) ∈ α.E)
            (Classical.propDecidable _)
        else false
      else false
    refine ⟨(⟨a, ha_lt⟩, uvCode, edgeCode), e, he_lt_iff, fun i ↦ ?_, fun i j hj hne ↦ ?_⟩
    · have hnot : e.symm ⟨a + i.1, by omega⟩ ∉ α.U ∩ α.V := he_symm_not_inter i
      dsimp only [uvCode]
      by_cases hU : e.symm ⟨a + i.1, by omega⟩ ∈ α.U
      · have hnotV : e.symm ⟨a + i.1, by omega⟩ ∉ α.V := fun hV ↦
          hnot (Finset.mem_inter.mpr ⟨hU, hV⟩)
        simp [hU, hnotV]
      · by_cases hV : e.symm ⟨a + i.1, by omega⟩ ∈ α.V <;> simp [hU, hV]
    · dsimp only [edgeCode]
      rw [dite_eq_left hj, dite_eq_left hne]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
  let enc : {α // α ∈ 𝒮} → Code := fun ⟨α, hα⟩ ↦ Classical.choose (henc α hα)
  have henc_inj : Function.Injective enc := fun ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ hEq ↦ by
    apply Subtype.ext
    apply hnoniso α₁ h₁ α₂ h₂
    have hsp₁ := Classical.choose_spec (henc α₁ h₁)
    have hsp₂ := Classical.choose_spec (henc α₂ h₂)
    set c₁ := Classical.choose (henc α₁ h₁)
    set c₂ := Classical.choose (henc α₂ h₂)
    have hcEq : c₁ = c₂ := hEq
    obtain ⟨e₁, hlt₁, huv₁, hedge₁⟩ := hsp₁
    obtain ⟨e₂, hlt₂, huv₂, hedge₂⟩ := hsp₂
    have haEq : c₁.1.1 = c₂.1.1 := congrArg (fun c : Code ↦ c.1.1) hcEq
    let hfin : Fin (c₁.1.1 + r) ≃ Fin (c₂.1.1 + r) := finCongr (by rw [haEq])
    let g : Fin α₁.v ≃ Fin α₂.v := e₁.trans (hfin.trans e₂.symm)
    have hg_apply : ∀ x : Fin α₁.v, (e₂ (g x)).1 = (e₁ x).1 := fun x ↦ by
      simp [g, hfin]
    have hgU_mem : ∀ x : Fin α₁.v, g x ∈ α₂.U ↔ x ∈ α₁.U := fun x ↦ by
      by_cases hlt : (e₁ x).1 < c₁.1.1
      · have hx1 : x ∈ α₁.U ∩ α₁.V := (hlt₁ x).mp hlt
        have hx2 : g x ∈ α₂.U ∩ α₂.V := (hlt₂ (g x)).mp (by rw [hg_apply, ← haEq]; exact hlt)
        exact ⟨fun _ ↦ (Finset.mem_inter.mp hx1).1, fun _ ↦ (Finset.mem_inter.mp hx2).1⟩
      · have hi_lt : (e₁ x).1 - c₁.1.1 < r := by have := (e₁ x).2; omega
        let i : Fin r := ⟨(e₁ x).1 - c₁.1.1, hi_lt⟩
        have hx1_eq : x = e₁.symm ⟨c₁.1.1 + i.1, by omega⟩ := by
          apply e₁.injective; apply Fin.ext; simp [i]; omega
        have hx2_eq : g x = e₂.symm ⟨c₂.1.1 + i.1, by omega⟩ := by
          apply e₂.injective; apply Fin.ext; rw [hg_apply]; simp [i]; omega
        have hcuv : c₁.2.1 i = c₂.2.1 i := congrFun (congrArg (fun c : Code ↦ c.2.1) hcEq) i
        have hL : g x ∈ α₂.U ↔ c₂.2.1 i = 1 := by rw [hx2_eq]; exact (huv₂ i).2.1.symm
        have hR : x ∈ α₁.U ↔ c₁.2.1 i = 1 := by
          calc x ∈ α₁.U ↔ e₁.symm ⟨c₁.1.1 + i.1, by omega⟩ ∈ α₁.U := by rw [← hx1_eq]
            _ ↔ c₁.2.1 i = 1 := (huv₁ i).2.1.symm
        rw [hL, hR, hcuv]
    have hgV_mem : ∀ x : Fin α₁.v, g x ∈ α₂.V ↔ x ∈ α₁.V := fun x ↦ by
      by_cases hlt : (e₁ x).1 < c₁.1.1
      · have hx1 : x ∈ α₁.U ∩ α₁.V := (hlt₁ x).mp hlt
        have hx2 : g x ∈ α₂.U ∩ α₂.V := (hlt₂ (g x)).mp (by rw [hg_apply, ← haEq]; exact hlt)
        exact ⟨fun _ ↦ (Finset.mem_inter.mp hx1).2, fun _ ↦ (Finset.mem_inter.mp hx2).2⟩
      · have hi_lt : (e₁ x).1 - c₁.1.1 < r := by have := (e₁ x).2; omega
        let i : Fin r := ⟨(e₁ x).1 - c₁.1.1, hi_lt⟩
        have hx1_eq : x = e₁.symm ⟨c₁.1.1 + i.1, by omega⟩ := by
          apply e₁.injective; apply Fin.ext; simp [i]; omega
        have hx2_eq : g x = e₂.symm ⟨c₂.1.1 + i.1, by omega⟩ := by
          apply e₂.injective; apply Fin.ext; rw [hg_apply]; simp [i]; omega
        have hcuv : c₁.2.1 i = c₂.2.1 i := congrFun (congrArg (fun c : Code ↦ c.2.1) hcEq) i
        have hL : g x ∈ α₂.V ↔ c₂.2.1 i = 2 := by rw [hx2_eq]; exact (huv₂ i).2.2.symm
        have hR : x ∈ α₁.V ↔ c₁.2.1 i = 2 := by
          calc x ∈ α₁.V ↔ e₁.symm ⟨c₁.1.1 + i.1, by omega⟩ ∈ α₁.V := by rw [← hx1_eq]
            _ ↔ c₁.2.1 i = 2 := (huv₁ i).2.2.symm
        rw [hL, hR, hcuv]
    have hgU : α₁.U.map g.toEmbedding = α₂.U := by
      ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hgU_mem x).mpr hx
      · intro hy; exact ⟨g.symm y, (hgU_mem (g.symm y)).mp (by simpa using hy), by simp⟩
    have hgV : α₁.V.map g.toEmbedding = α₂.V := by
      ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hgV_mem x).mpr hx
      · intro hy; exact ⟨g.symm y, (hgV_mem (g.symm y)).mp (by simpa using hy), by simp⟩
    have hv1_eq : α₁.v = c₁.1.1 + r := by
      simpa [Fintype.card_fin] using Fintype.card_congr e₁
    have hnot_both_inter : ∀ {α : AugShape}, α.IsPermissibleShape d →
        ∀ ed ∈ α.E, ∃ x ∈ ed.1, x ∉ α.U ∩ α.V := fun {α} hαp ed hed ↦ by
      have hsupp : ed ∈ α.edgeSupport := Multiset.mem_toFinset.mpr hed
      by_cases hnab : ed ∈ α.nonABEdges
      · have hei := (Finset.mem_inter.mp hnab).2
        obtain ⟨u, v, huv⟩ : ∃ u v, ed.1 = s(u, v) := Quot.inductionOn ed.1 fun ⟨a, b⟩ ↦ ⟨a, b, rfl⟩
        exact ⟨u, huv ▸ Sym2.mem_mk_left u v,
          (Finset.mem_sdiff.mp (mem_edgesInside.mp hei u (huv ▸ Sym2.mem_mk_left u v))).2⟩
      · obtain ⟨K, hK, hcr⟩ := hαp.2.2.2.1 ed (Finset.mem_sdiff.mpr ⟨hsupp, hnab⟩)
        obtain ⟨_, ⟨v, hvK, hve⟩⟩ := mem_crossEdges.mp hcr
        exact ⟨v, hve, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
          ((α.disconnComps_props.1 K hK).2.1 hvK)).1).2⟩
    have hE_iff : ∀ ed : NonDiagEdge α₁.v,
        mapNonDiagEdge g.toEmbedding ed ∈ α₂.E ↔ ed ∈ α₁.E := fun ⟨s, hs⟩ ↦ by
      induction s using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp hs
        have hcheck : ∀ (u w : Fin α₁.v) (huw : u ≠ w) (hnot : c₁.1.1 ≤ (e₁ u).1),
            (⟨s(g u, g w), Sym2.mk_isDiag_iff.not.mpr (fun h ↦ huw (g.injective h))⟩ :
              NonDiagEdge α₂.v) ∈ α₂.E ↔
            (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr huw⟩ : NonDiagEdge α₁.v) ∈ α₁.E := by
          intro u w huw hnot
          have hi_lt : (e₁ u).1 - c₁.1.1 < r := by have := (e₁ u).2; omega
          let i : Fin r := ⟨(e₁ u).1 - c₁.1.1, hi_lt⟩
          have hj_lt_ar : (e₁ w).1 < c₁.1.1 + r := (e₁ w).2
          have hj_lt_DV : (e₁ w).1 < D_V := by have := hv α₁ h₁; omega
          let j : Fin D_V := ⟨(e₁ w).1, hj_lt_DV⟩
          have hne : c₁.1.1 + i.1 ≠ j.1 := fun heq ↦ huw (e₁.injective (Fin.ext (by
            dsimp only [i, j] at heq; omega)))
          have hu1 : u = e₁.symm ⟨c₁.1.1 + i.1, by omega⟩ := by
            apply e₁.injective; apply Fin.ext; simp [i]; omega
          have hw1 : w = e₁.symm ⟨j.1, hj_lt_ar⟩ := by
            apply e₁.injective; apply Fin.ext; simp [j]
          have hu2 : g u = e₂.symm ⟨c₂.1.1 + i.1, by omega⟩ := by
            apply e₂.injective; apply Fin.ext; rw [hg_apply]; simp [i]; omega
          have hw2 : g w = e₂.symm ⟨j.1, haEq ▸ hj_lt_ar⟩ := by
            apply e₂.injective; apply Fin.ext; rw [hg_apply]; simp [j]
          have hce : c₁.2.2 i j = c₂.2.2 i j :=
            congrFun (congrFun (congrArg (fun c : Code ↦ c.2.2) hcEq) i) j
          have h1e := hedge₁ i j hj_lt_ar hne
          have h2e := hedge₂ i j (haEq ▸ hj_lt_ar) (haEq ▸ hne)
          have heq1 : (⟨s(e₁.symm ⟨c₁.1.1 + i.1, by omega⟩, e₁.symm ⟨j.1, hj_lt_ar⟩),
              Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hne (congrArg Fin.val (e₁.symm.injective h)))⟩ :
              NonDiagEdge α₁.v) = ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr huw⟩ := by
            apply Subtype.ext; simp [hu1, hw1]
          have heq2 : (⟨s(e₂.symm ⟨c₂.1.1 + i.1, by omega⟩, e₂.symm ⟨j.1, haEq ▸ hj_lt_ar⟩),
              Sym2.mk_isDiag_iff.not.mpr
                (fun h ↦ (haEq ▸ hne) (congrArg Fin.val (e₂.symm.injective h)))⟩ :
              NonDiagEdge α₂.v) =
              ⟨s(g u, g w), Sym2.mk_isDiag_iff.not.mpr (fun h ↦ huw (g.injective h))⟩ := by
            apply Subtype.ext; simp [hu2, hw2]
          rw [heq1] at h1e; rw [heq2] at h2e
          rw [← h2e, ← hce, h1e]
        have hmap_eq : mapNonDiagEdge g.toEmbedding ⟨s(x, y), hs⟩ =
            ⟨s(g x, g y), Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hxy (g.injective h))⟩ :=
          mapNonDiagEdge_mk g.toEmbedding hxy
        rw [hmap_eq]
        by_cases hx : c₁.1.1 ≤ (e₁ x).1
        · exact hcheck x y hxy hx
        · by_cases hy : c₁.1.1 ≤ (e₁ y).1
          · have hswap1 : (⟨s(x, y), hs⟩ : NonDiagEdge α₁.v) =
                ⟨s(y, x), Sym2.mk_isDiag_iff.not.mpr hxy.symm⟩ := by
              apply Subtype.ext; exact Sym2.eq_swap
            have hswap2 : (⟨s(g x, g y),
                Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hxy (g.injective h))⟩ : NonDiagEdge α₂.v) =
                ⟨s(g y, g x), Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hxy.symm (g.injective h))⟩ := by
              apply Subtype.ext; exact Sym2.eq_swap
            rw [hswap1, hswap2]
            exact hcheck y x hxy.symm hy
          · have hx_in : x ∈ α₁.U ∩ α₁.V := (hlt₁ x).mp (by omega)
            have hy_in : y ∈ α₁.U ∩ α₁.V := (hlt₁ y).mp (by omega)
            have hgx_in : g x ∈ α₂.U ∩ α₂.V := (hlt₂ (g x)).mp (by rw [hg_apply, ← haEq]; omega)
            have hgy_in : g y ∈ α₂.U ∩ α₂.V := (hlt₂ (g y)).mp (by rw [hg_apply, ← haEq]; omega)
            constructor
            · intro hmem
              obtain ⟨z, hz, hznot⟩ := hnot_both_inter (hperm α₂ h₂) _ hmem
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact (hznot hgx_in).elim
              · exact (hznot hgy_in).elim
            · intro hmem
              obtain ⟨z, hz, hznot⟩ := hnot_both_inter (hperm α₁ h₁) _ hmem
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact (hznot hx_in).elim
              · exact (hznot hy_in).elim
    have hgE : α₁.E.map (mapNonDiagEdge g.toEmbedding) = α₂.E := by
      have hnd1 : (α₁.E.map (mapNonDiagEdge g.toEmbedding)).Nodup :=
        (Multiset.nodup_map_iff_of_injective (mapNonDiagEdge_injective g.toEmbedding)).mpr
          (hperm α₁ h₁).1
      have hnd2 : α₂.E.Nodup := (hperm α₂ h₂).1
      refine (Multiset.Nodup.ext hnd1 hnd2).mpr fun ed₂ ↦ ?_
      simp only [Multiset.mem_map]
      constructor
      · rintro ⟨ed₁, hed₁, rfl⟩; exact (hE_iff ed₁).mpr hed₁
      · intro hed₂
        let ed₁ := mapNonDiagEdge g.symm.toEmbedding ed₂
        have hmap : mapNonDiagEdge g.toEmbedding ed₁ = ed₂ := by
          simp only [ed₁, ← mapNonDiagEdge_trans]
          have : g.symm.toEmbedding.trans g.toEmbedding = Function.Embedding.refl _ := by
            ext x; simp
          rw [this, mapNonDiagEdge_refl]
        exact ⟨ed₁, (hE_iff ed₁).mp (hmap ▸ hed₂), hmap⟩
    exact ⟨(hperm α₁ h₁).isoOfCoreEquiv (hperm α₂ h₂) g hgU hgV hgE⟩
  calc 𝒮.card
      ≤ Fintype.card Code := by
        have := Fintype.card_le_of_injective enc henc_inj
        simpa [Fintype.card_coe] using this
    _ = (D_V + 1) * 2 ^ ((D_V + 2) * r) := hcard_code

/-- Inverse-sum budget bound for `cDense`: `∑ α ∈ 𝒮, (cDense D_V α)⁻¹ ≤ 1 / 2` over any set `𝒮`
of pairwise non-isomorphic nontrivial permissible shapes with `α.v ≤ D_V`. -/
theorem sum_inv_cDense_le_half {d D_V : ℕ} (𝒮 : Finset AugShape)
    (hperm : ∀ α ∈ 𝒮, α.IsPermissibleShape d)
    (hv : ∀ α ∈ 𝒮, α.v ≤ D_V)
    (hnt : ∀ α ∈ 𝒮, 1 ≤ α.nonABVerts.card)
    (hnoniso : ∀ α ∈ 𝒮, ∀ β ∈ 𝒮, α.IsIso β → α = β) :
    ∑ α ∈ 𝒮, (cDense D_V α)⁻¹ ≤ 1 / 2 := by
  classical
  have hmaps : ∀ α ∈ 𝒮, α.nonABVerts.card ∈ Finset.Icc 1 D_V := fun α hα ↦ by
    refine Finset.mem_Icc.mpr ⟨hnt α hα, ?_⟩
    have hle : α.nonABVerts.card ≤ α.v := by
      simpa [Fintype.card_fin] using Finset.card_le_univ α.nonABVerts
    exact hle.trans (hv α hα)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ r ∈ Finset.Icc 1 D_V,
      ∑ α ∈ 𝒮.filter (fun α ↦ α.nonABVerts.card = r), (cDense D_V α)⁻¹ ≤
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
    intro r hr
    let 𝒮_r := 𝒮.filter fun α ↦ α.nonABVerts.card = r
    have hcard := dense_shape_count_le (d := d) (D_V := D_V) (r := r) 𝒮_r
      (fun α hα ↦ hperm α (Finset.mem_filter.mp hα).1)
      (fun α hα ↦ hv α (Finset.mem_filter.mp hα).1)
      (fun α hα ↦ (Finset.mem_filter.mp hα).2)
      (fun α hα β hβ ↦ hnoniso α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1)
    have hconst : ∑ α ∈ 𝒮_r, (cDense D_V α)⁻¹ =
        (𝒮_r.card : ℝ) * (2 * ((D_V + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((D_V + 3) * r))⁻¹ := by
      have hcongr : ∑ α ∈ 𝒮_r, (cDense D_V α)⁻¹ =
          ∑ _α ∈ 𝒮_r, (2 * ((D_V + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((D_V + 3) * r))⁻¹ :=
        Finset.sum_congr rfl fun α hα ↦ by unfold cDense; rw [(Finset.mem_filter.mp hα).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcardR : (𝒮_r.card : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((D_V + 2) * r) := by
      exact_mod_cast hcard
    have hD_pos : (0 : ℝ) < ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_V
    have hpow_split : (2 : ℝ) ^ ((D_V + 3) * r) = (2 : ℝ) ^ ((D_V + 2) * r) * (2 : ℝ) ^ r := by
      rw [← pow_add]; congr 1; ring
    calc (𝒮_r.card : ℝ) * (2 * ((D_V + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((D_V + 3) * r))⁻¹
        ≤ (((D_V + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((D_V + 2) * r)) *
            (2 * ((D_V + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((D_V + 3) * r))⁻¹ :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
          rw [hpow_split, _root_.one_div_pow]
          have h2p : (2 : ℝ) ^ ((D_V + 2) * r) ≠ 0 := by positivity
          have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
          field_simp [hD_pos.ne', h2p, h2r]
  calc ∑ r ∈ Finset.Icc 1 D_V, ∑ α ∈ 𝒮.filter (fun α ↦ α.nonABVerts.card = r),
          (cDense D_V α)⁻¹
      ≤ ∑ r ∈ Finset.Icc 1 D_V, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := Finset.sum_le_sum hterm
    _ = (1 / 2 : ℝ) * ∑ r ∈ Finset.Icc 1 D_V, (1 / 2 : ℝ) ^ r := (Finset.mul_sum ..).symm
    _ ≤ (1 / 2 : ℝ) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hsub : Finset.Icc 1 D_V ⊆ (Finset.range (D_V + 1)).erase 0 := fun r hr ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        have hsum_le : ∑ r ∈ Finset.Icc 1 D_V, (1 / 2 : ℝ) ^ r ≤
            ∑ r ∈ (Finset.range (D_V + 1)).erase 0, (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        have h0 : (0 : ℕ) ∈ Finset.range (D_V + 1) := Finset.mem_range.mpr (Nat.succ_pos D_V)
        have hgeom : ∑ r ∈ Finset.range (D_V + 1), (1 / 2 : ℝ) ^ r =
            2 - 2 * (1 / 2 : ℝ) ^ (D_V + 1) := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
        have herase : (1 / 2 : ℝ) ^ 0 +
            ∑ r ∈ (Finset.range (D_V + 1)).erase 0, (1 / 2 : ℝ) ^ r =
            ∑ r ∈ Finset.range (D_V + 1), (1 / 2 : ℝ) ^ r :=
          Finset.add_sum_erase _ _ h0
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (D_V + 1) := by positivity
        linarith only [hsum_le, hgeom, herase, hnn, show (1 / 2 : ℝ) ^ 0 = 1 by norm_num]
    _ = 1 / 2 := mul_one _

/-- Trivial-inclusive inverse-sum budget bound: `∑ α ∈ 𝒮, (cDenseWithTriv D_V α)⁻¹ ≤ 1`. -/
theorem sum_inv_cDenseWithTriv_le_one {d D_V : ℕ} (𝒮 : Finset AugShape)
    (hperm : ∀ α ∈ 𝒮, α.IsPermissibleShape d)
    (hv : ∀ α ∈ 𝒮, α.v ≤ D_V)
    (hnoniso : ∀ α ∈ 𝒮, ∀ β ∈ 𝒮, α.IsIso β → α = β) :
    ∑ α ∈ 𝒮, (cDenseWithTriv D_V α)⁻¹ ≤ 1 := by
  classical
  let 𝒮₀ := 𝒮.filter fun α ↦ α.nonABVerts.card = 0
  let 𝒮₁ := 𝒮.filter fun α ↦ α.nonABVerts.card ≠ 0
  have hsplit : ∑ α ∈ 𝒮, (cDenseWithTriv D_V α)⁻¹ =
      ∑ α ∈ 𝒮₀, (cDenseWithTriv D_V α)⁻¹ + ∑ α ∈ 𝒮₁, (cDenseWithTriv D_V α)⁻¹ := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext α; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [hsplit]
  have h0 : ∑ α ∈ 𝒮₀, (cDenseWithTriv D_V α)⁻¹ ≤ 1 / 2 := by
    have hcard := dense_shape_count_le (d := d) (D_V := D_V) (r := 0) 𝒮₀
      (fun α hα ↦ hperm α (Finset.mem_filter.mp hα).1)
      (fun α hα ↦ hv α (Finset.mem_filter.mp hα).1)
      (fun α hα ↦ (Finset.mem_filter.mp hα).2)
      (fun α hα β hβ ↦ hnoniso α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1)
    simp only [mul_zero, pow_zero, mul_one] at hcard
    have hsum : ∑ α ∈ 𝒮₀, (cDenseWithTriv D_V α)⁻¹ =
        (𝒮₀.card : ℝ) * (2 * ((D_V + 1 : ℕ) : ℝ))⁻¹ := by
      have hcongr : ∑ α ∈ 𝒮₀, (cDenseWithTriv D_V α)⁻¹ =
          ∑ _α ∈ 𝒮₀, (2 * ((D_V + 1 : ℕ) : ℝ))⁻¹ :=
        Finset.sum_congr rfl fun α hα ↦ by
          unfold cDenseWithTriv; rw [ite_eq_left (Finset.mem_filter.mp hα).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hD_pos : (0 : ℝ) < ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_V
    calc (𝒮₀.card : ℝ) * (2 * ((D_V + 1 : ℕ) : ℝ))⁻¹
        ≤ ((D_V + 1 : ℕ) : ℝ) * (2 * ((D_V + 1 : ℕ) : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 1 / 2 := by field_simp [hD_pos.ne']
  have h1 : ∑ α ∈ 𝒮₁, (cDenseWithTriv D_V α)⁻¹ ≤ 1 / 2 := by
    have hcongr : ∑ α ∈ 𝒮₁, (cDenseWithTriv D_V α)⁻¹ =
        (1 / 2 : ℝ) * ∑ α ∈ 𝒮₁, (cDense D_V α)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      unfold cDenseWithTriv
      rw [ite_eq_right (Finset.mem_filter.mp hα).2, mul_inv, one_div]
    rw [hcongr]
    have hhalf := sum_inv_cDense_le_half (d := d) (D_V := D_V) 𝒮₁
      (fun α hα ↦ hperm α (Finset.mem_filter.mp hα).1)
      (fun α hα ↦ hv α (Finset.mem_filter.mp hα).1)
      (fun α hα ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hα).2)
      (fun α hα β hβ ↦ hnoniso α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1)
    linarith
  linarith

/-! ### Unconditioned Middle Matrix Projection Invariance and Spectral-Norm Bound -/

/-- Two-sided `indepProjMatrix` invariance of `augDecompF0Nontrivial`. -/
theorem augDecompF0Nontrivial_mul_pi (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    indepProjMatrix n d ω * augDecompF0Nontrivial n d D_V C k p ω =
        augDecompF0Nontrivial n d D_V C k p ω ∧
      augDecompF0Nontrivial n d D_V C k p ω * indepProjMatrix n d ω =
        augDecompF0Nontrivial n d D_V C k p ω := by
  classical
  simp only [augDecompF0Nontrivial_eq_sum]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₀ hT₀ ↦ ?_
    have hsk :=
      (Finset.mem_filter.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ T₀).mp hT₀).1).2.2
    exact (augChainMat_mul_pi k p ω [] T₀ hsk (fun _ h ↦ (List.not_mem_nil h).elim)).1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T₀ hT₀ ↦ ?_
    have hsk :=
      (Finset.mem_filter.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ T₀).mp hT₀).1).2.2
    exact (augChainMat_mul_pi k p ω [] T₀ hsk (fun _ h ↦ (List.not_mem_nil h).elim)).2

/-- Helper: separator supremum bound for any proper middle ribbon `R` at trace power `q`. -/
private lemma dense_middle_sup_bound {n q : ℕ} {k p : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k)
    (hsep_cancel : 5 * (q : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    {R : AugRibbon n} (hRp : R.toRibbon.IsProper) (hRmid : R.toRibbon.IsMiddle)
    (hRconn : ∀ v ∈ R.V, ∃ u ∈ R.A ∪ R.B, R.toRibbon.simpleGraph.Reachable v u)
    (hα_nodup : (AugShape.ofRibbon R).E.Nodup)
    (hα_iso : (AugShape.ofRibbon R).isolatedVerts = ∅) :
    let α := AugShape.ofRibbon R
    (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
      (Finset.sup' α.separators α.separators_nonempty fun T ↦
        (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) ≤
    ((4 : ℝ) * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ α.vertexExcess := by
  classical
  intro α
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_mem_eq_sup' α.separators_nonempty fun T ↦
    (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
      (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card
  rw [hTmax, hα_iso, Finset.card_empty, add_zero]
  have hTsep : IsVertexSep α.toShape.simpleGraph α.U α.V T := (Finset.mem_filter.mp hT).2
  have hcomb := sepCombExp_eq_vertexExcess_add α hTsep
  obtain ⟨hT_ge_U, hT_ge_V⟩ := ofRibbon_middle_sep_ge hRmid hTsep
  change α.U.card ≤ T.card at hT_ge_U
  change α.V.card ≤ T.card at hT_ge_V
  have hT_excess_nn : (0 : ℝ) ≤ (T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2 := by
    have : ((α.U.card + α.V.card : ℕ) : ℝ) ≤ 2 * (T.card : ℝ) := by
      exact_mod_cast (show α.U.card + α.V.card ≤ 2 * T.card by omega)
    linarith
  have hedge_lb : α.v - T.card ≤ α.E.card - (α.sepEdges T).card :=
    ofRibbon_middle_edge_lb hRp hRmid hRconn hTsep
  have hsepE_le : (α.sepEdges T).card ≤ α.E.card := by
    have h1 : α.E.card = α.edgeSupport.card := (Multiset.toFinset_card_of_nodup hα_nodup).symm
    rw [h1]; exact Finset.card_filter_le _ _
  have hsqrt_inv : Real.sqrt (p / (1 - p)) * Real.sqrt ((1 - p) / p) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hp0.le h1p.le),
      div_mul_div_cancel₀ h1p.ne', div_self hp0.ne', Real.sqrt_one]
  have hsqrt_le_1 : Real.sqrt (p / (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one h1p]; linarith
  have hsqrt_le_2p : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ h1p]
    calc p = 2 * p * (1 / 2) := by ring
      _ ≤ 2 * p * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hE_cancel : (Real.sqrt (p / (1 - p))) ^ α.E.card *
        (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card ≤
      (Real.sqrt (2 * p)) ^ (α.v - T.card) := by
    have h1 : (Real.sqrt (p / (1 - p))) ^ α.E.card *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card =
        (Real.sqrt (p / (1 - p))) ^ (α.E.card - (α.sepEdges T).card) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsepE_le, pow_add, mul_assoc, ← mul_pow,
        hsqrt_inv, one_pow, mul_one]
    rw [h1]
    exact (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsqrt_le_1 hedge_lb).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_2p _)
  have hT_le_v : T.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ T
  have h2np_pos : 0 < Real.sqrt (2 * (n : ℝ) * p) := Real.sqrt_pos.mpr (by positivity)
  have hn_comb : (n : ℝ) ^ (((α.v - T.card : ℕ) : ℝ) / 2) *
        (Real.sqrt (2 * p)) ^ (α.v - T.card) =
      (Real.sqrt (2 * (n : ℝ) * p)) ^ α.vertexExcess *
        (Real.sqrt (2 * (n : ℝ) * p)) ^ (-((T.card : ℝ) - ((α.U.card +
          α.V.card : ℕ) : ℝ) / 2)) := by
    have hn_rpow : (n : ℝ) ^ (((α.v - T.card : ℕ) : ℝ) / 2) =
        (Real.sqrt (n : ℝ)) ^ (α.v - T.card) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [hn_rpow, ← mul_pow, ← Real.sqrt_mul hn_pos.le,
      show (n : ℝ) * (2 * p) = 2 * (n : ℝ) * p by ring,
      ← Real.rpow_natCast, ← Real.rpow_add h2np_pos]
    congr 1; rw [Nat.cast_sub hT_le_v]; simp only [AugShape.vertexExcess_eq]; ring
  have h5q_split : (5 * (q : ℝ)) ^ (α.sepCombExp T) =
      (5 * (q : ℝ)) ^ α.vertexExcess *
        (5 * (q : ℝ)) ^ ((T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast, hcomb, Real.rpow_add (by positivity)]
  have hcancel_sep : (5 * (q : ℝ)) ^ ((T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
        (Real.sqrt (2 * (n : ℝ) * p)) ^ (-((T.card : ℝ) - ((α.U.card +
          α.V.card : ℕ) : ℝ) / 2)) ≤ 1 := by
    rw [Real.rpow_neg h2np_pos.le, ← Real.inv_rpow h2np_pos.le,
      ← Real.mul_rpow (by positivity) (by positivity), ← div_eq_mul_inv]
    exact Real.rpow_le_one (by positivity) ((div_le_one h2np_pos).mpr hsep_cancel) hT_excess_nn
  calc _ = (k / (n : ℝ)) ^ α.vertexExcess * (4 : ℝ) ^ α.vertexExcess *
          (5 * (q : ℝ)) ^ (α.sepCombExp T) * (n : ℝ) ^ (((α.v - T.card : ℕ) : ℝ) / 2) *
          ((Real.sqrt (p / (1 - p))) ^ α.E.card *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) := by ring
    _ ≤ (k / (n : ℝ)) ^ α.vertexExcess * (4 : ℝ) ^ α.vertexExcess *
          (5 * (q : ℝ)) ^ (α.sepCombExp T) * (n : ℝ) ^ (((α.v - T.card : ℕ) : ℝ) / 2) *
          (Real.sqrt (2 * p)) ^ (α.v - T.card) := by gcongr
    _ = ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (2 * (n : ℝ) * p)) ^ α.vertexExcess *
          (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ α.vertexExcess) *
          ((5 * (q : ℝ)) ^ ((T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
            (Real.sqrt (2 * (n : ℝ) * p)) ^
              (-((T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2))) := by
        rw [mul_assoc _ ((n : ℝ) ^ _), hn_comb, h5q_split]; ring
    _ ≤ ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (2 * (n : ℝ) * p)) ^ α.vertexExcess *
          (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ α.vertexExcess) * 1 :=
        mul_le_mul_of_nonneg_left hcancel_sep (by positivity)
    _ = ((4 : ℝ) * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^
          α.vertexExcess := by
        rw [mul_one, ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring

/-- Helper: pure scalar deterministic bound for `dense_nontrivial_middle_bound`. -/
private lemma dense_middle_det_scalar {c_val m_val aut_val sup_val root_val
    D1_r P w M_m d_r base_r : ℝ}
    (hm_nn : 0 ≤ m_val) (haut_nn : 0 ≤ aut_val) (hsup_nn : 0 ≤ sup_val)
    (hD1 : 1 ≤ D1_r) (hP_ge1 : 1 ≤ P) (hw_ge_half : 1 / 2 ≤ w)
    (hM_nn : 0 ≤ M_m) (hd_nn : 0 ≤ d_r) (hbase_nn : 0 ≤ base_r) (hroot_ge1 : 1 ≤ root_val)
    (hc_le : c_val ≤ 2 * D1_r * P ^ w)
    (hm_le : m_val ≤ M_m ^ (2 * w)) (haut_le : aut_val ≤ d_r ^ (2 * w))
    (hsup_le : sup_val ≤ base_r ^ w)
    (hdecay : (16 * D1_r * root_val) ^ 2 * (M_m ^ 2 * d_r ^ 2 * base_r * P ^ 2) ≤ 1) :
    2 * (2 * (root_val * P ^ (1 / 2 : ℝ)) * m_val * aut_val * sup_val * c_val) ≤ 1 := by
  have hP_half : P ^ (1 / 2 : ℝ) ≤ P ^ w :=
    Real.rpow_le_rpow_of_exponent_le hP_ge1 hw_ge_half
  have hC_ge1 : (1 : ℝ) ≤ 16 * D1_r * root_val := by nlinarith only [hD1, hroot_ge1]
  have hC_pow : 8 * D1_r * root_val ≤ ((16 * D1_r * root_val) ^ 2) ^ w := by
    have h1 : 8 * D1_r * root_val ≤ 16 * D1_r * root_val := by nlinarith only [hD1, hroot_ge1]
    refine h1.trans ?_
    calc 16 * D1_r * root_val = ((16 * D1_r * root_val) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hC_ge1) hw_ge_half
  have hMm2 : M_m ^ (2 * w) = (M_m ^ 2) ^ w := by
    rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul hM_nn]; simp
  have hd2 : d_r ^ (2 * w) = (d_r ^ 2) ^ w := by
    rw [← Real.rpow_natCast d_r 2, ← Real.rpow_mul hd_nn]; simp
  have hPP : P ^ w * P ^ w = (P ^ 2) ^ w := by
    rw [← Real.mul_rpow (by positivity) (by positivity), sq]
  have hpow1 : ((16 * D1_r * root_val) ^ 2) ^ w * (M_m ^ 2) ^ w * (d_r ^ 2) ^ w *
      base_r ^ w * (P ^ 2) ^ w ≤ 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_one (by positivity) ?_ (by linarith only [hw_ge_half])
    calc (16 * D1_r * root_val) ^ 2 * M_m ^ 2 * d_r ^ 2 * base_r * P ^ 2
        = (16 * D1_r * root_val) ^ 2 * (M_m ^ 2 * d_r ^ 2 * base_r * P ^ 2) := by ring
      _ ≤ 1 := hdecay
  have h4c : 4 * (root_val * P ^ (1 / 2 : ℝ)) * c_val ≤ (8 * D1_r * root_val) * (P ^ 2) ^ w := by
    calc 4 * (root_val * P ^ (1 / 2 : ℝ)) * c_val
        ≤ 4 * (root_val * P ^ (1 / 2 : ℝ)) * (2 * D1_r * P ^ w) :=
          mul_le_mul_of_nonneg_left hc_le (by positivity)
      _ = (8 * D1_r * root_val) * (P ^ (1 / 2 : ℝ) * P ^ w) := by ring
      _ ≤ (8 * D1_r * root_val) * (P ^ w * P ^ w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_half (by positivity))
            (by positivity)
      _ = (8 * D1_r * root_val) * (P ^ 2) ^ w := by rw [hPP]
  have h1 : 4 * (root_val * P ^ (1 / 2 : ℝ)) * c_val * m_val ≤
      ((8 * D1_r * root_val) * (P ^ 2) ^ w) * (M_m ^ 2) ^ w := by
    rw [← hMm2]; exact mul_le_mul h4c hm_le hm_nn (by positivity)
  have h2 : 4 * (root_val * P ^ (1 / 2 : ℝ)) * c_val * m_val * aut_val ≤
      ((8 * D1_r * root_val) * (P ^ 2) ^ w) * (M_m ^ 2) ^ w * (d_r ^ 2) ^ w := by
    rw [← hd2]; exact mul_le_mul h1 haut_le haut_nn (by positivity)
  have h3 : 4 * (root_val * P ^ (1 / 2 : ℝ)) * c_val * m_val * aut_val * sup_val ≤
      ((8 * D1_r * root_val) * (P ^ 2) ^ w) * (M_m ^ 2) ^ w * (d_r ^ 2) ^ w * base_r ^ w :=
    mul_le_mul h2 hsup_le hsup_nn (by positivity)
  calc 2 * (2 * (root_val * P ^ (1 / 2 : ℝ)) * m_val * aut_val * sup_val * c_val)
      = 4 * (root_val * P ^ (1 / 2 : ℝ)) * c_val * m_val * aut_val * sup_val := by ring
    _ ≤ ((8 * D1_r * root_val) * (P ^ 2) ^ w) * (M_m ^ 2) ^ w * (d_r ^ 2) ^ w * base_r ^ w := h3
    _ = (8 * D1_r * root_val) * ((M_m ^ 2) ^ w * (d_r ^ 2) ^ w * base_r ^ w * (P ^ 2) ^ w) := by
        ring
    _ ≤ ((16 * D1_r * root_val) ^ 2) ^ w *
          ((M_m ^ 2) ^ w * (d_r ^ 2) ^ w * base_r ^ w * (P ^ 2) ^ w) :=
        mul_le_mul_of_nonneg_right hC_pow (by positivity)
    _ = ((16 * D1_r * root_val) ^ 2) ^ w * (M_m ^ 2) ^ w * (d_r ^ 2) ^ w *
          base_r ^ w * (P ^ 2) ^ w := by ring
    _ ≤ 1 := hpow1

/-- **Unconditioned nontrivial middle-shapes bound**:
with failure probability strictly less than `ε`,
`matOpNorm (augDecompF0Nontrivial n d D_V C k p ω) ≤ 1 / 4`. -/
theorem dense_nontrivial_middle_bound {n d D_V C q : ℕ} {k p ε M_m : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hq : 1 ≤ q) (hDV_le_q : D_V ≤ q)
    (hq_log : (d : ℝ) * Real.log (n : ℝ) ≤ (q : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hsep_cancel : 5 * (q : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (hdecay : (16 * ((D_V + 1 : ℕ) : ℝ) * (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ)))) ^ 2 *
      (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (q : ℝ)) * (2 : ℝ) ^ (4 * D_V + 12) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      if (1 / 4 : ℝ) < matOpNorm (augDecompF0Nontrivial n d D_V C k p ω)
      then (1 : ℝ) else 0) < ε := by
  classical
  have hp1 : p < 1 := by linarith
  have hD_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hDV_pos : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Express `augDecompF0Nontrivial` as a sum over `S_nt`:
  let S_nt : Finset (AugRibbon n) :=
    (augMiddleSet n d D_V C).filter fun R ↦ ¬ R.toRibbon.IsTrivial
  have hM_eq : ∀ ω : NonDiagEdge n → Bool,
      augDecompF0Nontrivial n d D_V C k p ω =
        ∑ R ∈ S_nt, stdWeight k p R • R.subMatrix d p ω := fun ω ↦ by
    let sT := (validMiddleMidSkeletons n d D_V).filter
      fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d ∧ ¬ T₀.IsTrivial
    have hdisj : Set.PairwiseDisjoint (sT : Set (Ribbon n)) permMiddleOfMidSet := by
      intro T₁ hT₁ T₂ hT₂ hne
      refine Finset.disjoint_left.mpr fun U h1 h2 ↦ hne ?_
      have hsk₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).2.2
      have hsk₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).2.2
      exact (mem_permMiddleOfMidSet_props hsk₁ h1).2.1.symm.trans
        (mem_permMiddleOfMidSet_props hsk₂ h2).2.1
    have htriv_iff : ∀ {T₀ : Ribbon n}, T₀.IsMidSkeleton → ∀ {U : AugRibbon n},
        U ∈ permMiddleOfMidSet T₀ → (U.toRibbon.IsTrivial ↔ T₀.IsTrivial) := by
      intro T₀ hsk U hU
      have hpr := mem_permMiddleOfMidSet_props hsk hU
      have hpm := mem_permMiddleOfMidSet_isPermissible hsk hU
      have hV : U.V = T₀.V := congrArg Ribbon.V hpr.2.1
      have hA : U.A = T₀.A := congrArg Ribbon.A hpr.2.1
      have hB : U.B = T₀.B := congrArg Ribbon.B hpr.2.1
      constructor
      · rintro ⟨hVA, hVB, hE0⟩
        refine ⟨hV.symm.trans (hVA.trans hA), hV.symm.trans (hVB.trans hB), ?_⟩
        rw [← hpr.2.1]
        have hE0' : U.E = 0 := hE0
        simp [Ribbon.midEdges_eq, Ribbon.edgeSupport_eq,
          hE0']
      · rintro ⟨hVA, hVB, _⟩
        have hUVA : U.V = U.A := hV.trans (hVA.trans hA.symm)
        have hUVB : U.V = U.B := hV.trans (hVB.trans hB.symm)
        refine ⟨hUVA, hUVB, Multiset.eq_zero_of_forall_notMem fun e he ↦ ?_⟩
        exact hpm.2.2.2.1 e (hpm.2.1 (mem_edgesInside.mpr fun v hv ↦ hUVA ▸ U.hE e he v hv)) he
    have hset : sT.biUnion permMiddleOfMidSet = S_nt := by
      ext R; simp only [sT, S_nt, augMiddleSet_eq, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨T₀, ⟨hT₀v, hE, hnt⟩, hR⟩
        exact ⟨⟨T₀, ⟨hT₀v, hE⟩, hR⟩, mt (htriv_iff (Finset.mem_filter.mp hT₀v).2.2 hR).mp hnt⟩
      · rintro ⟨⟨T₀, ⟨hT₀v, hE⟩, hR⟩, hnt⟩
        exact ⟨T₀, ⟨hT₀v, hE, mt (htriv_iff (Finset.mem_filter.mp hT₀v).2.2 hR).mpr hnt⟩, hR⟩
    simp only [augDecompF0Nontrivial_eq_sum, augChainMat_nil]
    refine (Finset.sum_congr (s₂ := sT) (by ext T₀; simp [sT]) fun _ _ ↦ rfl).trans ?_
    rw [← Finset.sum_biUnion hdisj, hset]
    rfl
  -- Collapse `S_nt` into permutation orbits:
  let orbits : Finset (Finset (AugRibbon n)) := S_nt.image fun R ↦ (AugShape.ofRibbon R).ribbons n
  have horb_ne : ∀ O ∈ orbits, O.Nonempty := fun O hO ↦ by
    obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hO; exact ⟨R, AugShape.mem_ofRibbon_ribbons R⟩
  let rep : {O // O ∈ orbits} → AugRibbon n := fun O ↦ AugShape.orbitRep O.1 (horb_ne O.1 O.2)
  let shp : {O // O ∈ orbits} → AugShape := fun O ↦ AugShape.ofRibbon (rep O)
  have hS_perm : ∀ (σ : Equiv.Perm (Fin n)) (R : AugRibbon n), R ∈ S_nt → R.mapPerm σ ∈ S_nt := by
    intro σ R hR
    obtain ⟨hRm, hRnt⟩ := Finset.mem_filter.mp hR
    refine Finset.mem_filter.mpr ⟨(mem_augMiddleSet_mapPerm σ R).mpr hRm, fun htriv ↦ hRnt ?_⟩
    have h1 := congrArg (fun S : Finset (Fin n) ↦ S.map σ⁻¹.toEmbedding) htriv.1
    have h2 := congrArg (fun S : Finset (Fin n) ↦ S.map σ⁻¹.toEmbedding) htriv.2.1
    have hcomp : σ.toEmbedding.trans σ⁻¹.toEmbedding = Function.Embedding.refl _ := by ext x; simp
    have hVA : R.V = R.A := by
      simpa [Finset.map_map, hcomp] using h1
    have hVB : R.V = R.B := by
      simpa [Finset.map_map, hcomp] using h2
    have hE0 : R.E = 0 := by
      have h3 : (R.E.map (permEdgeEmb σ)).card = 0 := by
        have he : R.E.map (permEdgeEmb σ) = 0 := htriv.2.2
        rw [he]; simp
      rw [Multiset.card_map] at h3; exact Multiset.card_eq_zero.mp h3
    exact ⟨hVA, hVB, hE0⟩
  have horb_sub : ∀ O ∈ orbits, O ⊆ S_nt := fun O hO R hR ↦ by
    obtain ⟨R₀, hR₀, rfl⟩ := Finset.mem_image.mp hO
    rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₀) (AugShape.canonEmbed R₀),
      AugShape.ofRibbon_embed] at hR
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
    exact hS_perm σ R₀ hR₀
  have hrep_mem : ∀ O : {O // O ∈ orbits}, rep O ∈ S_nt := fun O ↦
    horb_sub O.1 O.2 (AugShape.orbitRep_mem (horb_ne O.1 O.2))
  have hshp_ribbons : ∀ O : {O // O ∈ orbits}, (shp O).ribbons n = O.1 := fun O ↦ by
    obtain ⟨R₀, _, hEq⟩ := Finset.mem_image.mp O.2
    have hm : rep O ∈ (AugShape.ofRibbon R₀).ribbons n := hEq ▸ AugShape.orbitRep_mem _
    rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₀) (AugShape.canonEmbed R₀),
      AugShape.ofRibbon_embed] at hm
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
    exact ((AugShape.ofRibbon_ribbons_eq_iff R₀ _).mpr ⟨σ, hσ⟩).symm.trans hEq
  have hM_orb : ∀ ω : NonDiagEdge n → Bool,
      augDecompF0Nontrivial n d D_V C k p ω =
        ∑ O ∈ orbits.attach,
          (stdWeight k p (rep O) / (Fintype.card (shp O).autGroup : ℝ)) •
            (shp O).subGraphMatrix n d p ω := fun ω ↦ by
    rw [hM_eq ω]
    have hdisj : Set.PairwiseDisjoint (orbits : Set (Finset (AugRibbon n))) id := by
      intro O₁ hO₁ O₂ hO₂ hne
      obtain ⟨R₁, _, rfl⟩ := Finset.mem_image.mp hO₁
      obtain ⟨R₂, _, rfl⟩ := Finset.mem_image.mp hO₂
      refine Finset.disjoint_left.mpr fun R h1 h2 ↦ hne ?_
      rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁),
        AugShape.ofRibbon_embed] at h1
      rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₂) (AugShape.canonEmbed R₂),
        AugShape.ofRibbon_embed] at h2
      obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨σ₂, _, hEq⟩ := Finset.mem_image.mp h2
      refine (AugShape.ofRibbon_ribbons_eq_iff R₁ R₂).mpr ⟨σ₂⁻¹ * σ₁, ?_⟩
      rw [AugRibbon.mapPerm_mul, ← hEq, ← AugRibbon.mapPerm_mul, inv_mul_cancel,
        AugRibbon.mapPerm_one]
    have hunion : orbits.biUnion id = S_nt := by
      ext R; simp only [Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨O, hO, hR⟩ ↦ horb_sub O hO hR,
        fun hR ↦ ⟨_, Finset.mem_image_of_mem _ hR, AugShape.mem_ofRibbon_ribbons R⟩⟩
    rw [← hunion, Finset.sum_biUnion hdisj, ← Finset.sum_attach orbits]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    have hwt_const : ∀ R ∈ O.1, stdWeight k p R = stdWeight k p (rep O) := fun R hR ↦ by
      rw [← hshp_ribbons O, AugShape.ribbons_eq_perm_orbit (shp O) (AugShape.canonEmbed (rep O)),
        AugShape.ofRibbon_embed] at hR
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
      exact stdWeight_mapPerm σ k p (rep O)
    have hsumR : ∑ R ∈ O.1, stdWeight k p R • R.subMatrix d p ω =
        stdWeight k p (rep O) • ∑ R ∈ (shp O).ribbons n, R.subMatrix d p ω := by
      rw [hshp_ribbons O, Finset.smul_sum]
      exact Finset.sum_congr rfl fun R hR ↦ by rw [hwt_const R hR]
    change ∑ R ∈ O.1, stdWeight k p R • R.subMatrix d p ω = _
    rw [hsumR, (shp O).subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul]
    have haut : (0 : ℝ) < (Fintype.card (shp O).autGroup : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : (shp O).autGroup)⟩
    congr 1; exact (div_mul_cancel₀ _ haut.ne').symm
  -- Shape properties and `∑ (cDense)⁻¹ ≤ 1 / 2`:
  have hshp_props : ∀ O : {O // O ∈ orbits},
      (shp O).IsPermissibleShape d ∧ (shp O).v ≤ D_V ∧ 1 ≤ (shp O).nonABVerts.card := fun O ↦ by
    obtain ⟨hRm, hRnt⟩ := Finset.mem_filter.mp (hrep_mem O)
    obtain ⟨T₀, hT₀f, hU⟩ := Finset.mem_biUnion.mp hRm
    have hT₀v := (Finset.mem_filter.mp hT₀f).1
    have hT₀sk := (Finset.mem_filter.mp hT₀v).2.2
    have hRperm := mem_permMiddleOfMidSet_isPermissible hT₀sk hU
    have hVle : (rep O).V.card ≤ D_V := by
      have hpr := mem_permMiddleOfMidSet_props hT₀sk hU
      have hVeq : (rep O).V = T₀.V := congrArg Ribbon.V hpr.2.1
      rw [hVeq]; exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀v).1).2.2.2
    refine ⟨ofRibbon_isPermissibleShape_of_middle hT₀v hU,
      (ofRibbon_map_fields (rep O)).1.symm ▸ hVle, ?_⟩
    rw [ofRibbon_nonABVerts_card]
    by_contra hlt
    have h0 : (rep O).nonABVerts = ∅ := Finset.card_eq_zero.mp (by omega)
    have hVA : (rep O).V = (rep O).A := Finset.Subset.antisymm (fun x hx ↦ by
      by_contra hxA
      have hxnab : x ∈ (rep O).nonABVerts :=
        Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxA (Finset.mem_inter.mp h).1⟩
      rw [h0] at hxnab; exact Finset.notMem_empty _ hxnab) (rep O).hA
    have hVB : (rep O).V = (rep O).B := Finset.Subset.antisymm (fun x hx ↦ by
      by_contra hxB
      have hxnab : x ∈ (rep O).nonABVerts :=
        Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxB (Finset.mem_inter.mp h).2⟩
      rw [h0] at hxnab; exact Finset.notMem_empty _ hxnab) (rep O).hB
    have hE0 : (rep O).E = 0 := Multiset.eq_zero_of_forall_notMem fun e he ↦
      hRperm.2.2.2.1 e (hRperm.2.1 (mem_edgesInside.mpr fun v hv ↦ hVA ▸ (rep O).hE e he v hv)) he
    exact hRnt ⟨hVA, hVB, hE0⟩
  have hshp_inj : Function.Injective shp := fun O₁ O₂ hEq ↦ Subtype.ext <| by
    rw [← hshp_ribbons O₁, ← hshp_ribbons O₂, hEq]
  have hsum_inv : ∑ O ∈ orbits.attach, (cDense D_V (shp O))⁻¹ ≤ 1 / 2 := by
    rw [← Finset.sum_image (f := fun α ↦ (cDense D_V α)⁻¹) (g := shp)
      (fun a _ b _ h ↦ hshp_inj h)]
    refine sum_inv_cDense_le_half (d := d) (D_V := D_V) (orbits.attach.image shp)
      (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact (hshp_props O).1)
      (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact (hshp_props O).2.1)
      (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact (hshp_props O).2.2)
      (fun α hα β hβ hiso ↦ by
        obtain ⟨O₁, _, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨O₂, _, rfl⟩ := Finset.mem_image.mp hβ
        by_contra hne
        have horb_ne : (shp O₁).ribbons n ≠ (shp O₂).ribbons n := fun h ↦
          hne (congrArg shp (Subtype.ext (by rw [← hshp_ribbons O₁, ← hshp_ribbons O₂, h])))
        exact ofRibbon_noniso_of_orbit_ne horb_ne hiso)
  -- Union bound over `O ∈ orbits.attach`:
  by_cases hne : orbits.attach.Nonempty
  · let bad : {O // O ∈ orbits} → (NonDiagEdge n → Bool) → Prop := fun O ω ↦
      (1 / 2 : ℝ) * (cDense D_V (shp O))⁻¹ <
        |stdWeight k p (rep O)| * matOpNorm ((shp O).subGraphMatrix n d p ω) /
          (Fintype.card (shp O).autGroup : ℝ)
    have hbad_lt : ∀ O ∈ orbits.attach,
        Cslib.BitString.bernoulliAverage p (fun ω ↦ if bad O ω then (1 : ℝ) else 0) <
          ε * (cDense D_V (shp O))⁻¹ := fun O _ ↦ by
      set R := rep O
      set α := shp O
      obtain ⟨hRm, _⟩ := Finset.mem_filter.mp (hrep_mem O)
      obtain ⟨T₀, hT₀f, hU⟩ := Finset.mem_biUnion.mp hRm
      have hT₀v := (Finset.mem_filter.mp hT₀f).1
      obtain ⟨hT₀p, hT₀mid, hT₀sk⟩ := Finset.mem_filter.mp hT₀v
      obtain ⟨_, hAd, hBd, _⟩ := mem_properRibbonsLe.mp hT₀p
      obtain ⟨hRp, hsk_eq, _⟩ := mem_permMiddleOfMidSet_props hT₀sk hU
      have hRperm := mem_permMiddleOfMidSet_isPermissible hT₀sk hU
      have hRmid : R.toRibbon.IsMiddle := (Ribbon.isMiddle_iff_midSkeleton _).mpr (hsk_eq ▸ hT₀mid)
      obtain ⟨hα_perm, hα_v_le, hv1⟩ := hshp_props O
      have hα_disj := ofRibbon_disj_F_Q hRperm
      have hα_iso : α.isolatedVerts = ∅ := ofRibbon_isolatedVerts_empty hRperm
      have hw_ge_half : (1 / 2 : ℝ) ≤ α.vertexExcess := by
        have : (1 : ℝ) ≤ (α.nonABVerts.card : ℝ) := by exact_mod_cast hv1
        linarith [α.vertexExcess_ge.2]
      have hw_le_q : α.vertexExcess ≤ (q : ℝ) := by
        simp only [AugShape.vertexExcess_eq]
        have h1 : (α.v : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hα_v_le.trans hDV_le_q)
        linarith [show (0 : ℝ) ≤ ((α.U.card + α.V.card : ℕ) : ℝ) / 2 by positivity]
      have hc_pos : 0 < cDense D_V α := cDense_pos D_V α
      have hε'_pos : 0 < ε * (cDense D_V α)⁻¹ := mul_pos hε (inv_pos.mpr hc_pos)
      have hprob := proper_epsilon_norm_bound (n := n) (d := d) (D_SoS := d) (D_V := q)
        hn hd hq hq_log hp0 hp12 hε'_pos α hα_perm.1 hα_disj.1 hα_disj.2 hα_perm.2.1
        hα_perm.2.2.1 ((hα_v_le.trans hDV_le_q).trans (by omega))
      dsimp only at hprob
      set B : ℝ := 2 * (1 / (ε * (cDense D_V α)⁻¹)) ^ (1 / (2 * (q : ℝ))) *
        Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) *
        Finset.sup' α.separators α.separators_nonempty fun T ↦
          (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card
      have haut_pos : (0 : ℝ) < (Fintype.card α.autGroup : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : α.autGroup)⟩
      have hdet : |stdWeight k p R| * B / (Fintype.card α.autGroup : ℝ) ≤
          (1 / 2 : ℝ) * (cDense D_V α)⁻¹ := by
        have hstd_nn : 0 ≤ stdWeight k p R := stdWeight_nonneg hp0 hp1 hk R
        rw [abs_of_nonneg hstd_nn]
        have hm_le : AugRibbon.mFactor p R.toRibbon ≤ M_m ^ (2 * α.vertexExcess) := by
          have hRA : R.A = T₀.A := congrArg Ribbon.A hsk_eq
          have hRB : R.B = T₀.B := congrArg Ribbon.B hsk_eq
          have h1 := AugRibbon.mFactor_le (D_SoS := d) hp0.le hp1 R.toRibbon
            (by change R.A.card ≤ d; rw [hRA]; exact hAd)
            (by change R.B.card ≤ d; rw [hRB]; exact hBd)
          have hnab : ((R.toRibbon.V \ (R.toRibbon.A ∩ R.toRibbon.B)).card : ℝ) ≤
              2 * α.vertexExcess := by
            have h2 : (R.toRibbon.V \ (R.toRibbon.A ∩ R.toRibbon.B)).card = α.nonABVerts.card := by
              rw [ofRibbon_nonABVerts_card]; rfl
            rw [h2]; linarith only [α.vertexExcess_ge.2]
          exact h1.trans ((Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)).trans
            (Real.rpow_le_rpow_of_exponent_le hMm_ge1 hnab))
        have haut_le : Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) /
              (Fintype.card α.autGroup : ℝ) ≤ (d : ℝ) ^ (2 * α.vertexExcess) := by
          have h1 := AugShape.midshape_aut_bound hd hα_perm.hasPermissibleIndicators
            hα_perm.2.1 hα_perm.2.2.1
          have hexp : ((α.nonABVerts.card : ℝ) / 2) + ((Finset.univ \ (α.U ∪ α.V)).card : ℝ) ≤
              2 * α.vertexExcess := by
            linarith only [α.vertexExcess_ge.2, card_interior_le_vertexExcess α]
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 hexp)
        have hroot_le : (1 / (ε * (cDense D_V α)⁻¹)) ^ (1 / (2 * (q : ℝ))) ≤
            (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) *
              ((2 : ℝ) ^ (2 * D_V + 6)) ^ (1 / 2 : ℝ) := by
          have heq : 1 / (ε * (cDense D_V α)⁻¹) = cDense D_V α / ε := by
            field_simp [hε.ne', hc_pos.ne']
          rw [heq]
          have hle1 : cDense D_V α / ε ≤ (2 * ((D_V + 1 : ℕ) : ℝ) / ε) *
              ((2 : ℝ) ^ (2 * D_V + 6)) ^ α.vertexExcess := by
            calc cDense D_V α / ε
                ≤ (2 * ((D_V + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ α.vertexExcess) / ε :=
                  div_le_div_of_nonneg_right (cDense_le_rpow D_V α) hε.le
              _ = _ := by ring
          calc (cDense D_V α / ε) ^ (1 / (2 * (q : ℝ)))
              ≤ ((2 * ((D_V + 1 : ℕ) : ℝ) / ε) *
                  ((2 : ℝ) ^ (2 * D_V + 6)) ^ α.vertexExcess) ^ (1 / (2 * (q : ℝ))) :=
                Real.rpow_le_rpow (by positivity) hle1 (by positivity)
            _ = (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) *
                  ((2 : ℝ) ^ (2 * D_V + 6)) ^ (α.vertexExcess / (2 * (q : ℝ))) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul (by positivity), mul_one_div]
            _ ≤ (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) *
                  ((2 : ℝ) ^ (2 * D_V + 6)) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
                  (one_le_pow₀ (by norm_num)) (by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
                    linarith only [hw_le_q])) (by positivity)
        have hsup_le := dense_middle_sup_bound hn hq hp0 hp12 hk hsep_cancel hRp hRmid hRperm.1
          hα_perm.1 hα_iso
        have hcoeff_eq : ribbonCoeff k p R.toRibbon =
            (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card := by
          simp only [ribbonCoeff_eq]; rw [ofRibbon_vertexExcess, ofRibbon_E_card]; rfl
        rw [le_mul_inv_iff₀ hc_pos]
        set w := α.vertexExcess
        set P := (2 : ℝ) ^ (2 * D_V + 6)
        have hP_ge1 : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
        have hP_sq : P ^ 2 = (2 : ℝ) ^ (4 * D_V + 12) := by
          dsimp only [P]; rw [← pow_mul]; congr 1; ring
        have hm_nn : 0 ≤ AugRibbon.mFactor p R.toRibbon := by
          simp only [AugRibbon.mFactor_eq]; positivity
        have hsup_nn : 0 ≤ (k / (n : ℝ)) ^ α.vertexExcess *
            (Real.sqrt (p / (1 - p))) ^ α.E.card *
            Finset.sup' α.separators α.separators_nonempty fun T ↦
              (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
                (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card := by
          refine mul_nonneg (by positivity) ?_
          obtain ⟨T₀, hT₀⟩ := α.separators_nonempty
          exact le_trans (by positivity) (Finset.le_sup' (f := fun T ↦
            (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) hT₀)
        have hstep_le : 2 * (stdWeight k p R * B /
            (Fintype.card α.autGroup : ℝ) * cDense D_V α) ≤ 1 := by
          have hB_eq : 2 * (stdWeight k p R * B / (Fintype.card α.autGroup : ℝ) * cDense D_V α) =
              2 * (2 * (1 / (ε * (cDense D_V α)⁻¹)) ^ (1 / (2 * (q : ℝ))) *
                AugRibbon.mFactor p R.toRibbon *
                (Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) /
                  (Fintype.card α.autGroup : ℝ)) *
                ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
                  Finset.sup' α.separators α.separators_nonempty fun T ↦
                    (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                      (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
                      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) * cDense D_V α) := by
            simp only [stdWeight_eq]; rw [hcoeff_eq]; dsimp only [B]; ring
          rw [hB_eq]
          have h1 : 2 * (2 * (1 / (ε * (cDense D_V α)⁻¹)) ^ (1 / (2 * (q : ℝ))) *
                AugRibbon.mFactor p R.toRibbon *
                (Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) /
                  (Fintype.card α.autGroup : ℝ)) *
                ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
                  Finset.sup' α.separators α.separators_nonempty fun T ↦
                    (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                      (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
                      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) * cDense D_V α) ≤
              2 * (2 * ((2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) * P ^ (1 / 2 : ℝ)) *
                AugRibbon.mFactor p R.toRibbon *
                (Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) /
                  (Fintype.card α.autGroup : ℝ)) *
                ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
                  Finset.sup' α.separators α.separators_nonempty fun T ↦
                    (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                      (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
                      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) * cDense D_V α) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hroot_le (by norm_num)) hm_nn) (by positivity))
                hsup_nn) hc_pos.le) (by norm_num)
          have hD1 : (1 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_V
          have hroot_ge1 : (1 : ℝ) ≤ (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) :=
            Real.one_le_rpow (by rw [one_le_div hε]; linarith only [hD1, hε1]) (by positivity)
          have hdec' : (16 * ((D_V + 1 : ℕ) : ℝ) *
                (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ)))) ^ 2 *
              (M_m ^ 2 * (d : ℝ) ^ 2 *
                ((4 : ℝ) * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) *
                P ^ 2) ≤ 1 := by
            rw [hP_sq]
            have hrew : (16 * ((D_V + 1 : ℕ) : ℝ) *
                  (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ)))) ^ 2 *
                (M_m ^ 2 * (d : ℝ) ^ 2 *
                  ((4 : ℝ) * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) *
                  (2 : ℝ) ^ (4 * D_V + 12)) =
              (16 * ((D_V + 1 : ℕ) : ℝ) *
                  (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ)))) ^ 2 *
                (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (q : ℝ)) * (2 : ℝ) ^ (4 * D_V + 12) *
                  (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := by ring
            rw [hrew]; exact hdecay
          exact h1.trans (dense_middle_det_scalar hm_nn (by positivity) hsup_nn
            hD1 hP_ge1 hw_ge_half (by positivity) (by positivity) (by positivity)
            hroot_ge1 (cDense_le_rpow D_V α) hm_le haut_le hsup_le hdec')
        linarith only [hstep_le]
      refine lt_of_le_of_lt ?_ hprob
      refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
      by_cases hbad : bad O ω
      · have hB_lt : B < matOpNorm (α.subGraphMatrix n d p ω) := by
          by_contra hle; push Not at hle
          have h1 : |stdWeight k p R| * matOpNorm (α.subGraphMatrix n d p ω) /
              (Fintype.card α.autGroup : ℝ) ≤ |stdWeight k p R| * B /
              (Fintype.card α.autGroup : ℝ) := by gcongr
          have hbad' : (1 / 2 : ℝ) * (cDense D_V α)⁻¹ <
              |stdWeight k p R| * matOpNorm (α.subGraphMatrix n d p ω) /
                (Fintype.card α.autGroup : ℝ) := hbad
          linarith only [h1, hdet, hbad']
        rw [ite_eq_left hbad, ite_eq_left hB_lt]
      · rw [ite_eq_right hbad]; split_ifs <;> norm_num
    have himp : ∀ ω : NonDiagEdge n → Bool,
        (1 / 4 : ℝ) < matOpNorm (augDecompF0Nontrivial n d D_V C k p ω) →
          ∃ O ∈ orbits.attach, bad O ω := fun ω hgt ↦ by
      by_contra hnone; push Not at hnone
      have hle : matOpNorm (augDecompF0Nontrivial n d D_V C k p ω) ≤ 1 / 4 := by
        rw [hM_orb ω]
        calc matOpNorm (∑ O ∈ orbits.attach,
                (stdWeight k p (rep O) / (Fintype.card (shp O).autGroup : ℝ)) •
                  (shp O).subGraphMatrix n d p ω)
            ≤ ∑ O ∈ orbits.attach, matOpNorm ((stdWeight k p (rep O) /
                (Fintype.card (shp O).autGroup : ℝ)) • (shp O).subGraphMatrix n d p ω) :=
              matOpNorm_sum_le orbits.attach _
          _ = ∑ O ∈ orbits.attach, |stdWeight k p (rep O)| *
                matOpNorm ((shp O).subGraphMatrix n d p ω) /
                  (Fintype.card (shp O).autGroup : ℝ) := by
              refine Finset.sum_congr rfl fun O _ ↦ ?_
              rw [matOpNorm_smul, abs_div,
                abs_of_nonneg (a := (Fintype.card (shp O).autGroup : ℝ)) (Nat.cast_nonneg _),
                div_mul_eq_mul_div]
          _ ≤ ∑ O ∈ orbits.attach, (1 / 2 : ℝ) * (cDense D_V (shp O))⁻¹ :=
              Finset.sum_le_sum fun O hO ↦ not_lt.mp (hnone O hO)
          _ = (1 / 2 : ℝ) * ∑ O ∈ orbits.attach, (cDense D_V (shp O))⁻¹ := (Finset.mul_sum ..).symm
          _ ≤ (1 / 2 : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hsum_inv (by norm_num)
          _ = 1 / 4 := by norm_num
      linarith
    have h1 : Cslib.BitString.bernoulliAverage p
          (fun ω ↦ if (1 / 4 : ℝ) < matOpNorm (augDecompF0Nontrivial n d D_V C k p ω)
            then (1 : ℝ) else 0) ≤
        ∑ O ∈ orbits.attach,
          Cslib.BitString.bernoulliAverage p (fun ω ↦ if bad O ω then (1 : ℝ) else 0) :=
      (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
        by_cases h : (1 / 4 : ℝ) < matOpNorm (augDecompF0Nontrivial n d D_V C k p ω)
        · rw [ite_eq_left h, ite_eq_left (himp ω h)]
        · rw [ite_eq_right h]; split_ifs <;> norm_num).trans
        (bernoulliAverage_exists_le_sum hp0.le hp1.le orbits.attach bad)
    have h2 : ∑ O ∈ orbits.attach,
          Cslib.BitString.bernoulliAverage p (fun ω ↦ if bad O ω then (1 : ℝ) else 0) <
        ∑ O ∈ orbits.attach, ε * (cDense D_V (shp O))⁻¹ :=
      Finset.sum_lt_sum_of_nonempty hne hbad_lt
    have h3 : ∑ O ∈ orbits.attach, ε * (cDense D_V (shp O))⁻¹ ≤ ε := by
      rw [← Finset.mul_sum]
      calc ε * ∑ O ∈ orbits.attach, (cDense D_V (shp O))⁻¹ ≤ ε * (1 / 2) :=
            mul_le_mul_of_nonneg_left hsum_inv hε.le
        _ ≤ ε := by linarith
    linarith
  · have hzero : ∀ ω, augDecompF0Nontrivial n d D_V C k p ω = 0 := fun ω ↦ by
      rw [hM_orb ω, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hfn : (fun ω ↦ if (1 / 4 : ℝ) < matOpNorm (augDecompF0Nontrivial n d D_V C k p ω)
        then (1 : ℝ) else 0) = fun _ ↦ (0 : ℝ) := by
      funext ω; rw [hzero ω, matOpNorm_zero]; exact ite_eq_right (by norm_num)
    rw [hfn, Cslib.BitString.bernoulliAverage_const]; exact hε

end Papers.arxiv_2111_09250
