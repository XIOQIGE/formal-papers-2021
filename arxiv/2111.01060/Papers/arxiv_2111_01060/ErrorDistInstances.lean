module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2111_01060.Defs
public import Papers.arxiv_2111_01060.DeletionMap
public import Papers.arxiv_2111_01060.GeneralErrorDist
public import Papers.arxiv_2111_01060.ProbBounds

import all Papers.arxiv_2111_01060.DeletionMap
import all Papers.arxiv_2111_01060.GeneralErrorDist
import all Papers.arxiv_2111_01060.ProbBounds

/-!
# General Deletion Anti-Concentration and Error Distribution Instances (Section 4)

This module completes Section 4 of Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu, *Exponential Lower
Bounds for Locally Decodable and Correctable Codes for Insertions and Deletions*
(`arXiv:2111.01060`), under standard Lean axioms:

1. **Step 3 Prefix Reduction and Claims 6–7**: Reduces `genDelPMF` tuple-mapping events to
   interval-deletion counts under `genDelStep12PMF`, proving Claim 6 and Claim 7.
2. **Lemma 4, Item 2**: Anti-concentration of `(k', d'_1, ..., d'_{q-1})` under `genDelPMF`.
3. **Corollaries 1–2**: Instantiations `oblDelPMF` (oblivious) and `advDelPMF` (decoder-dependent).
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Private arithmetic, exponential, and probability helpers -/

private theorem exp_neg_div_eight_le {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-(k : ℝ) / 8) ≤ 4 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) / 8 by positivity) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat] at hsum
  have h2t : 2 * ((k : ℝ) / 8) ≤ Real.exp ((k : ℝ) / 8) := by
    nlinarith [sq_nonneg (1 - (k : ℝ) / 8)]
  rw [show -(k : ℝ) / 8 = -((k : ℝ) / 8) by ring, Real.exp_neg]
  exact ((inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h2t).trans_eq
    (by field_simp [hk_pos.ne']; ring)

private theorem pmf_sum_toReal_eq_one_inst {α : Type*} [Fintype α] (μ : PMF α) :
    (∑ a : α, (μ a).toReal) = 1 := by
  have hts := μ.tsum_coe; rw [tsum_fintype] at hts
  rw [← ENNReal.toReal_sum (fun a _ ↦ μ.apply_ne_top a), hts, ENNReal.toReal_one]

private theorem sum_ite_eq_sum_mul {α : Type*} [Fintype α] (w : α → ℝ) (P : α → Prop)
    [DecidablePred P] :
    (∑ a : α, if P a then w a else 0) = ∑ a : α, w a * if P a then 1 else 0 :=
  Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring

private theorem sum_mul_ite_le_one {α : Type*} [Fintype α] (μ : PMF α) (P : α → Prop)
    [DecidablePred P] :
    (∑ a : α, (μ a).toReal * if P a then 1 else 0) ≤ 1 :=
  (Finset.sum_le_sum (g := fun a ↦ (μ a).toReal * 1) fun a _ ↦
    mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg).trans_eq
    (by simp_rw [mul_one]; exact pmf_sum_toReal_eq_one_inst μ)

private theorem sum_geom_half_le_two (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ r) ≤ 2 := by
  have hgeom := geom_sum_mul (1 / 2 : ℝ) (n + 1)
  linarith [show 0 ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity]

private theorem indepDelPMF_subset_prob_le {N : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (S : Finset (Fin N)) {q : ℝ}
    (_hq : 0 ≤ q) (hpq : ∀ j ∈ S, p j ≤ q) :
    (∑ D : Finset (Fin N), if S ⊆ D then (indepDelPMF p hp0 hp1 D).toReal else 0) ≤
      q ^ S.card := by
  classical
  let w (j : Fin N) (b : Bool) : ℝ := if j ∈ S then (if b then 1 else 0) else 1
  have hw : ∀ D : Finset (Fin N),
      (if S ⊆ D then (1 : ℝ) else 0) = ∏ j : Fin N, w j (decide (j ∈ D)) := fun D ↦ by
    by_cases hS : S ⊆ D
    · simp only [hS, ↓reduceIte]; symm
      exact Finset.prod_eq_one fun j _ ↦ by by_cases hj : j ∈ S <;> simp [w, hj, fun h ↦ hS h]
    · simp only [hS, ↓reduceIte]; rcases Finset.not_subset.mp hS with ⟨j₀, hj₀S, hj₀D⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [w, hj₀S, hj₀D])).symm
  have hsum : (∑ D : Finset (Fin N), if S ⊆ D then (indepDelPMF p hp0 hp1 D).toReal else 0) =
      ∑ D : Finset (Fin N), indepDelWeight p D * ∏ j : Fin N, w j (decide (j ∈ D)) :=
    Finset.sum_congr rfl fun D _ ↦ by rw [indepDelPMF_toReal, ← hw D]; split_ifs <;> ring
  have hprodS : (∏ j ∈ S, ((1 - p j) * w j false + p j * w j true)) = ∏ j ∈ S, p j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [w, hj]
  have hprodSc : (∏ j ∈ Sᶜ, ((1 - p j) * w j false + p j * w j true)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp [w, Finset.mem_compl.mp hj]
  rw [hsum, sum_indepDelWeight_mul_prod, ← Finset.union_compl S,
    Finset.prod_union disjoint_compl_right, hprodS, hprodSc, mul_one]
  exact (Finset.prod_le_prod₀ (fun j _ ↦ hp0 j) fun j hj ↦ hpq j hj).trans_eq
    (Finset.prod_const q)

private def icoFin {N : ℕ} (a b : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ a ≤ j.1 ∧ j.1 < b

private theorem mem_icoFin_iff {N a b : ℕ} (j : Fin N) :
    j ∈ (icoFin a b : Finset (Fin N)) ↔ a ≤ j.1 ∧ j.1 < b := by simp [icoFin]

private theorem card_icoFin {N a b : ℕ} (hb : b ≤ N) :
    (icoFin a b : Finset (Fin N)).card = b - a :=
  (Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_Ico.mpr ((mem_icoFin_iff j).mp hj))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun y hy ↦ by
      rw [Finset.mem_Ico] at hy
      exact ⟨⟨y, lt_of_lt_of_le hy.2 hb⟩, (mem_icoFin_iff _).mpr hy, rfl⟩)).trans
    (Nat.card_Ico a b)

private theorem filter_ge_one_card (q : ℕ) :
    (Finset.univ.filter fun j : Fin (q - 1) ↦ 1 ≤ j.1).card = q - 2 := by
  rw [show (Finset.univ.filter fun j : Fin (q - 1) ↦ 1 ≤ j.1) = icoFin 1 (q - 1) from by
    ext j; simp [mem_icoFin_iff, j.2], card_icoFin le_rfl]; omega

private theorem assemble_prod_ge_one_le {m d₀ q : ℕ} (hm : 1 ≤ m) (hd₀ : 1 ≤ d₀) (hq : 2 ≤ q)
    {δ : ℝ} (hδ0 : 0 < δ) (f : Fin (q - 1) → ℝ) (hf : ∀ j : Fin (q - 1), 1 ≤ j.1 → 0 ≤ f j) :
    (128 / (δ ^ 2 * (m : ℝ) * (d₀ : ℝ))) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (q - 1) ↦ 1 ≤ j.1), ((32 / δ) * f j) ≤
      ((32 / δ) ^ q / ((m : ℝ) * (d₀ : ℝ))) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (q - 1) ↦ 1 ≤ j.1), f j := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀
  have h128 : 128 / (δ ^ 2 * (m : ℝ) * (d₀ : ℝ)) ≤ (32 / δ) ^ 2 / ((m : ℝ) * (d₀ : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hring : (32 / δ) ^ 2 * (δ ^ 2 * (m : ℝ) * (d₀ : ℝ)) = 1024 * (m : ℝ) * (d₀ : ℝ) := by
      field_simp [hδ0.ne']; ring
    nlinarith [show (0 : ℝ) < (m : ℝ) * (d₀ : ℝ) by positivity]
  have hpref : (128 / (δ ^ 2 * (m : ℝ) * (d₀ : ℝ))) * (32 / δ) ^ (q - 2) ≤
      (32 / δ) ^ q / ((m : ℝ) * (d₀ : ℝ)) :=
    (mul_le_mul_of_nonneg_right h128 (by positivity)).trans_eq (by
      rw [div_mul_eq_mul_div, ← pow_add, show 2 + (q - 2) = q by omega])
  rw [Finset.prod_mul_distrib, Finset.prod_const, filter_ge_one_card]
  exact (mul_le_mul_of_nonneg_right hpref (Finset.prod_nonneg fun j hj ↦
    hf j (Finset.mem_filter.mp hj).2)).trans_eq' (by ring)

private theorem uniformRate_union_inter_eq_le {M : ℕ}
    (B_supp B_sub I A_rest : Finset (Fin M)) (hsubI : B_sub ⊆ I) (hsubS : B_sub ⊆ B_supp)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ)
    (hsupp : ∀ D_blk : Finset (Fin M), D_blk ⊆ B_supp → D_blk ∩ I ⊆ B_sub) :
    (∑ D_blk : Finset (Fin M),
      (uniformRateDelPMF B_supp (a := 0) (b := r) le_rfl hr0.le hr1 D_blk).toReal *
        if ((A_rest ∪ D_blk) ∩ I).card = k then 1 else 0) ≤
      1 / (r * (((B_sub \ A_rest).card : ℝ) + 1)) := by
  classical
  let μ := uniformRateDelPMF B_supp (a := 0) (b := r) le_rfl hr0.le hr1
  let S := B_sub \ A_rest
  have hcard : ∀ D_blk : Finset (Fin M), D_blk ⊆ B_supp →
      ((A_rest ∪ D_blk) ∩ I).card = (A_rest ∩ I).card + (D_blk ∩ S).card := fun D_blk hDB ↦ by
    have hun : (A_rest ∪ D_blk) ∩ I = (A_rest ∩ I) ∪ (D_blk ∩ S) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, S]
      exact ⟨fun ⟨hx, hI⟩ ↦ hx.elim (fun ha ↦ Or.inl ⟨ha, hI⟩) fun hd ↦
        if ha : x ∈ A_rest then Or.inl ⟨ha, hI⟩
        else Or.inr ⟨hd, hsupp D_blk hDB (Finset.mem_inter.mpr ⟨hd, hI⟩), ha⟩,
        fun h ↦ h.elim (fun ⟨ha, hI⟩ ↦ ⟨Or.inl ha, hI⟩)
          fun ⟨hd, hxB, _⟩ ↦ ⟨Or.inr hd, hsubI hxB⟩⟩
    rw [hun]
    exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).1)
  have hz : ∀ _ : k < (A_rest ∩ I).card ∨ S.card < k - (A_rest ∩ I).card,
      (∑ D_blk, (μ D_blk).toReal * if ((A_rest ∪ D_blk) ∩ I).card = k then 1 else 0) ≤
        1 / (r * ((S.card : ℝ) + 1)) := fun _ ↦ by
    rw [Finset.sum_eq_zero fun D_blk _ ↦ ?_]; · positivity
    · if h0 : (μ D_blk).toReal = 0 then simp [h0] else
        have hDB := uniformRateDelPMF_subset B_supp le_rfl hr0.le hr1 h0
        have hleS : (D_blk ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
        rw [hcard D_blk hDB, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  by_cases hk1 : k < (A_rest ∩ I).card
  · exact hz (Or.inl hk1)
  · let k' := k - (A_rest ∩ I).card
    by_cases hk2 : S.card < k'
    · exact hz (Or.inr hk2)
    · rw [show (∑ D_blk, (μ D_blk).toReal * if ((A_rest ∪ D_blk) ∩ I).card = k then 1 else 0) =
          ∑ D_blk, if (D_blk ∩ S).card = k' then (μ D_blk).toReal else 0 from
        Finset.sum_congr rfl fun D_blk _ ↦
          if h0 : (μ D_blk).toReal = 0 then by simp [h0] else by
            rw [hcard D_blk (uniformRateDelPMF_subset B_supp le_rfl hr0.le hr1 h0)]
            simp only [show (A_rest ∩ I).card + (D_blk ∩ S).card = k ↔
              (D_blk ∩ S).card = k' by dsimp only [k']; omega]
            split_ifs <;> ring]
      simpa only [sub_zero] using uniformRateDelPMF_card_inter_eq_le B_supp le_rfl hr0 hr1
        (Finset.sdiff_subset.trans hsubS) (not_lt.mp hk2)

private theorem uniformRate_union_inter_eq_le_of_thresh {M : ℕ}
    (B_supp B_sub I A_rest : Finset (Fin M)) (hsubI : B_sub ⊆ I) (hsubS : B_sub ⊆ B_supp)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ)
    (hsupp : ∀ D_blk : Finset (Fin M), D_blk ⊆ B_supp → D_blk ∩ I ⊆ B_sub)
    (thresh bound : ℝ) (_ : 0 ≤ bound)
    (hbound : ¬ thresh ≤ ((A_rest ∩ B_sub).card : ℝ) →
      1 / (r * (((B_sub \ A_rest).card : ℝ) + 1)) ≤ bound) :
    (∑ D_blk : Finset (Fin M),
      (uniformRateDelPMF B_supp (a := 0) (b := r) le_rfl hr0.le hr1 D_blk).toReal *
        if ((A_rest ∪ D_blk) ∩ I).card = k then 1 else 0) ≤
      bound + if thresh ≤ ((A_rest ∩ B_sub).card : ℝ) then 1 else 0 := by
  by_cases hbig : thresh ≤ ((A_rest ∩ B_sub).card : ℝ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbig h)]
    linarith [sum_mul_ite_le_one (uniformRateDelPMF B_supp (a := 0) (b := r) le_rfl hr0.le hr1)
      (fun D_blk ↦ ((A_rest ∪ D_blk) ∩ I).card = k)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbig), add_zero]
    exact (uniformRate_union_inter_eq_le B_supp B_sub I A_rest hsubI hsubS hr0 hr1 k hsupp).trans
      (hbound hbig)

/-! ### Step 3 reduction, Claims 6–7, and Lemma 4 Item 2 -/

/-- The `j`-th open inter-query coordinate interval
`I_j = (T'.coord j, T'.coord (j + 1)) ⊆ Fin (2 * m)` for `j : Fin (q - 1)`. -/
def gapInterval {m q : ℕ} (T' : GapTuple (2 * m) q) (j : Fin (q - 1)) :
    Finset (Fin (2 * m)) :=
  Finset.Ioo (T'.coord ⟨j.1, by omega⟩) (T'.coord ⟨j.1 + 1, by omega⟩)

theorem gapInterval_pairwiseDisjoint {m q : ℕ} (T' : GapTuple (2 * m) q) :
    (Set.univ : Set (Fin (q - 1))).PairwiseDisjoint (gapInterval T') := by
  intro j₁ _ j₂ _ hne; refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  simp only [gapInterval, Finset.mem_Ioo] at hx₁ hx₂
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
  · exact (lt_of_lt_of_le hx₁.2
      (T'.coord_strictMono.monotone (Fin.mk_le_mk.mpr hlt))).not_gt hx₂.1
  · exact (lt_of_lt_of_le hx₂.2
      (T'.coord_strictMono.monotone (Fin.mk_le_mk.mpr hlt))).not_gt hx₁.1

theorem card_gapInterval {m q : ℕ} (T' : GapTuple (2 * m) q) (j : Fin (q - 1)) :
    (gapInterval T' j).card = T'.gaps j - 1 := by
  have hsub := T'.coord_succ_sub_coord j
  rw [show gapInterval T' j = icoFin
      ((T'.coord ⟨j.1, by omega⟩).1 + 1) (T'.coord ⟨j.1 + 1, by omega⟩).1 by
    ext w; simp only [gapInterval, Finset.mem_Ioo, mem_icoFin_iff, Fin.lt_def]; omega,
    card_icoFin (T'.coord ⟨j.1 + 1, by omega⟩).2.le]; omega

/-- Event that interval `gapInterval T' j` sustains `T'.gaps j - T.gaps j` deletions under `D₂`
(with `T.gaps j ≤ T'.gaps j`). -/
def genIntervalEvent {m q : ℕ} (T : GapTuple m q) (T' : GapTuple (2 * m) q)
    (j : Fin (q - 1)) (D₂ : Finset (Fin (2 * m))) : Prop :=
  T.gaps j ≤ T'.gaps j ∧ (D₂ ∩ gapInterval T' j).card = T'.gaps j - T.gaps j

theorem genIntervalEvent_iff {m q : ℕ} (T : GapTuple m q) (T' : GapTuple (2 * m) q)
    (j : Fin (q - 1)) (D₂ : Finset (Fin (2 * m))) :
    genIntervalEvent T T' j D₂ ↔
      T.gaps j ≤ T'.gaps j ∧ (D₂ ∩ gapInterval T' j).card = T'.gaps j - T.gaps j := by rfl

instance instDecidableGenIntervalEvent {m q : ℕ} (T : GapTuple m q) (T' : GapTuple (2 * m) q)
    (j : Fin (q - 1)) (D₂ : Finset (Fin (2 * m))) :
    Decidable (genIntervalEvent T T' j D₂) :=
  decidable_of_iff
    (T.gaps j ≤ T'.gaps j ∧ (D₂ ∩ gapInterval T' j).card = T'.gaps j - T.gaps j)
    (genIntervalEvent_iff T T' j D₂).symm

/-- Decidability of `MapsToGapTuple D T T'`. -/
scoped instance instDecidableMapsToGapTuple {m q : ℕ} (D : Finset (Fin (2 * m)))
    (T : GapTuple m q) (T' : GapTuple (2 * m) q) :
    Decidable (MapsToGapTuple D T T') :=
  decidable_of_iff
    (if hD : D.card ≤ m then liftQuerySet D hD T.toFinset = T'.toFinset else False)
    (by rw [mapsToGapTuple_iff_liftQuerySet]; by_cases hD : D.card ≤ m <;> simp [hD])

private theorem prefix_stop_sum_le_two {N : ℕ} (p₁ : Fin N) (k₁ : ℕ) (p : Fin N → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp_half : ∀ j, p j ≤ 1 / 2) :
    (∑ e₂ : Fin (p₁.1 + 1), ∑ D₂ : Finset (Fin N),
      (indepDelPMF p hp0 (fun j ↦ (hp_half j).trans (by norm_num)) D₂).toReal *
        if (D₂ᶜ ∩ icoFin e₂.1 p₁.1).card = k₁ then 1 else 0) ≤ 2 := by
  classical
  have hp1 : ∀ j, p j ≤ 1 := fun j ↦ (hp_half j).trans (by norm_num)
  let P (D₂ : Finset (Fin N)) : ℝ := (indepDelPMF p hp0 hp1 D₂).toReal
  let E (e : ℕ) (D₂ : Finset (Fin N)) : Prop := (D₂ᶜ ∩ icoFin e p₁.1).card = k₁
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · have hterm : ∀ e₂ : Fin (p₁.1 + 1),
        (∑ D₂, P D₂ * if E e₂.1 D₂ then 1 else 0) ≤ (1 / 2 : ℝ) ^ (p₁.1 - e₂.1) := fun e₂ ↦ by
      have hiff : ∀ D₂, E e₂.1 D₂ ↔ icoFin e₂.1 p₁.1 ⊆ D₂ := fun D₂ ↦ by
        simp only [E, Finset.card_eq_zero, Finset.ext_iff, Finset.mem_inter, Finset.mem_compl,
          Finset.notMem_empty, iff_false, not_and, Finset.subset_iff]
        exact ⟨fun h x hx ↦ by_contra fun hn ↦ h x hn hx, fun h x hn hx ↦ hn (h hx)⟩
      rw [← sum_ite_eq_sum_mul P (E e₂.1), show (∑ D₂, if E e₂.1 D₂ then P D₂ else 0) =
          ∑ D₂, if icoFin e₂.1 p₁.1 ⊆ D₂ then (indepDelPMF p hp0 hp1 D₂).toReal else 0 from
        Finset.sum_congr rfl fun D₂ _ ↦ by simp only [P, hiff D₂]]
      simpa [card_icoFin p₁.2.le] using indepDelPMF_subset_prob_le p hp0 hp1
        (icoFin e₂.1 p₁.1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun j _ ↦ hp_half j)
    refine (Finset.sum_le_sum fun e₂ _ ↦ hterm e₂).trans ((le_of_eq ?_).trans
      (sum_geom_half_le_two p₁.1))
    rw [Fin.sum_univ_eq_sum_range (fun e₂ ↦ (1 / 2 : ℝ) ^ (p₁.1 - e₂)),
      ← Finset.sum_range_reflect (fun r ↦ (1 / 2 : ℝ) ^ r) (p₁.1 + 1)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel]
  · let pt (b : Fin p₁.1) : Fin N := ⟨b.1, lt_trans b.2 p₁.2⟩
    let H (b : Fin p₁.1) (D₂ : Finset (Fin N)) : Prop := pt b ∉ D₂ ∧ E b.1 D₂
    have hbound : ∀ (e₂ : Fin (p₁.1 + 1)) (D₂ : Finset (Fin N)),
        (if E e₂.1 D₂ then (1 : ℝ) else 0) ≤ ∑ b : Fin p₁.1, if e₂.1 ≤ b.1 then
          if icoFin e₂.1 b.1 ⊆ D₂ ∧ H b D₂ then 1 else 0 else 0 := fun e₂ D₂ ↦ by
      by_cases hEq : E e₂.1 D₂
      · simp only [hEq, ↓reduceIte]
        have hne : (D₂ᶜ ∩ icoFin e₂.1 p₁.1).Nonempty := Finset.card_pos.mp (hEq.symm ▸ hk₁)
        let b₀ := (D₂ᶜ ∩ icoFin e₂.1 p₁.1).min' hne
        have hb₀_int := Finset.mem_inter.mp (Finset.min'_mem _ hne)
        have hb₀_Ico := (mem_icoFin_iff b₀).mp hb₀_int.2
        let b_fin : Fin p₁.1 := ⟨b₀.1, hb₀_Ico.2⟩
        have hsub_D₂ : icoFin e₂.1 b_fin.1 ⊆ D₂ := fun j hj ↦ by
          have hj_Ico := (mem_icoFin_iff j).mp hj; by_contra hjD
          exact (Nat.not_le.mpr hj_Ico.2) (Finset.min'_le _ _ (Finset.mem_inter.mpr
            ⟨Finset.mem_compl.mpr hjD,
              (mem_icoFin_iff j).mpr ⟨hj_Ico.1, lt_trans hj_Ico.2 hb₀_Ico.2⟩⟩))
        have hIco_eq : D₂ᶜ ∩ icoFin b_fin.1 p₁.1 = D₂ᶜ ∩ icoFin e₂.1 p₁.1 := by
          ext j; simp only [Finset.mem_inter, Finset.mem_compl, mem_icoFin_iff]
          exact ⟨fun ⟨hD, h1, h2⟩ ↦ ⟨hD, le_trans hb₀_Ico.1 h1, h2⟩, fun ⟨hD, h1, h2⟩ ↦
            ⟨hD, Finset.min'_le _ _ (Finset.mem_inter.mpr
              ⟨Finset.mem_compl.mpr hD, (mem_icoFin_iff j).mpr ⟨h1, h2⟩⟩), h2⟩⟩
        have hH : H b_fin D₂ := ⟨(Fin.ext rfl : pt b_fin = b₀) ▸ Finset.mem_compl.mp hb₀_int.1,
          by dsimp only [E]; rw [hIco_eq]; exact hEq⟩
        have hle := Finset.single_le_sum (f := fun b : Fin p₁.1 ↦
          if e₂.1 ≤ b.1 then if icoFin e₂.1 b.1 ⊆ D₂ ∧ H b D₂ then (1 : ℝ) else 0 else 0)
          (fun b _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ b_fin)
        rwa [ite_eq_left_iff.mpr (fun h ↦ absurd (hb₀_Ico.1 : e₂.1 ≤ b_fin.1) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hsub_D₂, hH⟩ h)] at hle
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hEq)]
        exact Finset.sum_nonneg fun b _ ↦ by split_ifs <;> norm_num
    have hsplit_term : ∀ (e₂ : Fin (p₁.1 + 1)) (b : Fin p₁.1), e₂.1 ≤ b.1 →
        (∑ D₂, P D₂ * if icoFin e₂.1 b.1 ⊆ D₂ ∧ H b D₂ then 1 else 0) ≤
          (1 / 2 : ℝ) ^ (b.1 - e₂.1) * ∑ D₂, P D₂ * if H b D₂ then 1 else 0 := fun e₂ b _ ↦ by
      let S_b : Finset (Fin N) := Finset.Iio (pt b)
      let g₁ (A : Finset (Fin N)) : ℝ := if icoFin e₂.1 b.1 ⊆ A then 1 else 0
      let g₂ (B : Finset (Fin N)) : ℝ :=
        if pt b ∉ B ∧ (icoFin b.1 p₁.1 \ B).card = k₁ then 1 else 0
      have hg₁ : ∀ D₂, g₁ (D₂ ∩ S_b) = if icoFin e₂.1 b.1 ⊆ D₂ then 1 else 0 := fun D₂ ↦ by
        have hsub : icoFin e₂.1 b.1 ⊆ S_b := fun j hj ↦
          Finset.mem_Iio.mpr (Fin.lt_def.mpr ((mem_icoFin_iff j).mp hj).2)
        simp only [g₁, show icoFin e₂.1 b.1 ⊆ D₂ ∩ S_b ↔ icoFin e₂.1 b.1 ⊆ D₂ from
          ⟨fun h j hj ↦ (Finset.mem_inter.mp (h hj)).1,
            fun h j hj ↦ Finset.mem_inter.mpr ⟨h hj, hsub hj⟩⟩]
      have hg₂ : ∀ D₂, g₂ (D₂ ∩ S_bᶜ) = if H b D₂ then 1 else 0 := fun D₂ ↦ by
        have hset : icoFin b.1 p₁.1 \ (D₂ ∩ S_bᶜ) = D₂ᶜ ∩ icoFin b.1 p₁.1 := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl, S_b,
            Finset.mem_Iio, Fin.lt_def, mem_icoFin_iff]
          exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨fun hd ↦ hn ⟨hd, Nat.not_lt.mpr h1⟩, h1, h2⟩,
            fun ⟨hn, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, fun h ↦ hn h.1⟩⟩
        dsimp only [g₂, H, E]; rw [hset]; simp only [Finset.mem_inter,
          show pt b ∈ S_bᶜ by simp [S_b], and_true]
      have hprod_eq : (∑ D₂, P D₂ * if icoFin e₂.1 b.1 ⊆ D₂ ∧ H b D₂ then 1 else 0) =
          (∑ D₂, P D₂ * g₁ (D₂ ∩ S_b)) * (∑ D₂, P D₂ * g₂ (D₂ ∩ S_bᶜ)) := by
        rw [← expect_indepDelPMF_inter_compl_mul p hp0 hp1 S_b g₁ g₂]
        exact Finset.sum_congr rfl fun D₂ _ ↦ by
          rw [hg₁ D₂, hg₂ D₂]; dsimp only [P]; split_ifs <;> simp_all
      rw [hprod_eq, show (∑ D₂, P D₂ * g₂ (D₂ ∩ S_bᶜ)) = ∑ D₂, P D₂ * if H b D₂ then 1 else 0
        from Finset.sum_congr rfl fun D₂ _ ↦ by rw [hg₂]]
      have hfst : (∑ D₂, P D₂ * g₁ (D₂ ∩ S_b)) ≤ (1 / 2 : ℝ) ^ (b.1 - e₂.1) := by
        rw [show (∑ D₂, P D₂ * g₁ (D₂ ∩ S_b)) =
            ∑ D₂, if icoFin e₂.1 b.1 ⊆ D₂ then (indepDelPMF p hp0 hp1 D₂).toReal else 0 from
          Finset.sum_congr rfl fun D₂ _ ↦ by rw [hg₁]; dsimp only [P]; split_ifs <;> ring]
        simpa [card_icoFin (lt_trans b.2 p₁.2).le] using indepDelPMF_subset_prob_le p hp0 hp1
          (icoFin e₂.1 b.1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun j _ ↦ hp_half j)
      exact mul_le_mul_of_nonneg_right hfst (Finset.sum_nonneg fun D₂ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
    have huniq_b : ∀ D₂ : Finset (Fin N), (∑ b : Fin p₁.1, if H b D₂ then (1 : ℝ) else 0) ≤ 1 :=
      fun D₂ ↦ by
        have hle1 : (Finset.univ.filter fun b : Fin p₁.1 ↦ H b D₂).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ ?_
          have h1 := (Finset.mem_filter.mp hb₁).2; have h2 := (Finset.mem_filter.mp hb₂).2
          by_contra hne
          wlog hlt : b₁.1 < b₂.1 generalizing b₁ b₂
          · exact this b₂ hb₂ b₁ hb₁ h2 h1 (Ne.symm hne)
              (Nat.lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))
          have hss : D₂ᶜ ∩ icoFin b₂.1 p₁.1 ⊂ D₂ᶜ ∩ icoFin b₁.1 p₁.1 :=
            (Finset.ssubset_iff_of_subset fun x hx ↦ by
              rw [Finset.mem_inter, mem_icoFin_iff] at hx ⊢
              exact ⟨hx.1, le_trans hlt.le hx.2.1, hx.2.2⟩).mpr
              ⟨pt b₁, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr h1.1,
                (mem_icoFin_iff _).mpr ⟨le_rfl, b₁.2⟩⟩,
                fun hx2 ↦ ((mem_icoFin_iff _).mp (Finset.mem_inter.mp hx2).2).1.not_gt hlt⟩
          have := Finset.card_lt_card hss; rw [h1.2, h2.2] at this; exact lt_irrefl k₁ this
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hle1
    calc
      (∑ e₂ : Fin (p₁.1 + 1), ∑ D₂, P D₂ * if E e₂.1 D₂ then 1 else 0)
        ≤ ∑ e₂ : Fin (p₁.1 + 1), ∑ b : Fin p₁.1, if e₂.1 ≤ b.1 then
            ∑ D₂, P D₂ * if icoFin e₂.1 b.1 ⊆ D₂ ∧ H b D₂ then 1 else 0 else 0 := by
          refine Finset.sum_le_sum fun e₂ _ ↦ (Finset.sum_le_sum fun D₂ _ ↦
            mul_le_mul_of_nonneg_left (hbound e₂ D₂) ENNReal.toReal_nonneg).trans_eq ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ by
            split_ifs <;> [rfl; simp only [mul_zero, Finset.sum_const_zero]]
      _ ≤ ∑ b : Fin p₁.1,
            (∑ e₂ : Fin (p₁.1 + 1), if e₂.1 ≤ b.1 then (1 / 2 : ℝ) ^ (b.1 - e₂.1) else 0) *
              ∑ D₂, P D₂ * if H b D₂ then 1 else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun e₂ _ ↦ ?_
          split_ifs with heb; exacts [hsplit_term e₂ b heb, (zero_mul _).ge]
      _ ≤ ∑ b : Fin p₁.1, 2 * ∑ D₂, P D₂ * if H b D₂ then 1 else 0 := by
          refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun D₂ _ ↦ by split_ifs <;> positivity)
          rw [← Finset.sum_filter]
          refine (Finset.sum_bij (fun e₂ _ ↦ b.1 - e₂.1)
            (fun e₂ he ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp he).2; omega))
            (fun e₁ h1 e₂ h2 heq ↦ Fin.ext (by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
            (fun r hr ↦ ⟨⟨b.1 - r, by have := Finset.mem_range.mp hr; have := b.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := Finset.mem_range.mp hr; dsimp only; omega⟩,
              by have := Finset.mem_range.mp hr; dsimp only; omega⟩)
            (fun _ _ ↦ rfl)).le.trans (sum_geom_half_le_two b.1)
      _ = 2 * ∑ D₂, P D₂ * ∑ b : Fin p₁.1, if H b D₂ then 1 else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          exact congrArg (2 * ·) (Finset.sum_congr rfl fun D₂ _ ↦ (Finset.mul_sum _ _ _).symm)
      _ ≤ 2 := by
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D₂ _ ↦
            mul_le_mul_of_nonneg_left (huniq_b D₂) ENNReal.toReal_nonneg) (by norm_num)).trans_eq ?_
          simp_rw [mul_one]; rw [pmf_sum_toReal_eq_one_inst, mul_one]

/-- **Step 3 reduction**: For any `(T, T')` (`1 ≤ q`, `0 < δ ≤ 1`, `1 ≤ m`), the `genDelPMF`
probability of `MapsToGapTuple D T T'` is at most `8 / (δ * m)` times the `genDelStep12PMF`
probability of the simultaneous interval event `∀ j, genIntervalEvent T T' j D₂`. -/
theorem genDelPMF_mapsToGapTuple_le_genDelStep12PMF {m L q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (s : Fin L → ℕ) (h : Fin L → ℝ) (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (T : GapTuple m q) (T' : GapTuple (2 * m) q) :
    (∑ D : Finset (Fin (2 * m)),
      if MapsToGapTuple D T T' then (genDelPMF m L s h hh0 hsum δ hδ0.le hδ1 D).toReal else 0) ≤
      (8 / (δ * (m : ℝ))) *
        ∑ D₂ : Finset (Fin (2 * m)),
          if ∀ j : Fin (q - 1), genIntervalEvent T T' j D₂ then
            (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0 := by
  classical
  let K₃ : ℕ := Nat.floor (δ * (m : ℝ) / 4)
  let p₁ : Fin (2 * m) := T'.coord ⟨0, hq⟩
  let k₁ : ℕ := T.start
  let μ₁₂ := genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1
  let Ev_tail (D₂ : Finset (Fin (2 * m))) : Prop := ∀ j : Fin (q - 1), genIntervalEvent T T' j D₂
  let Q (e₂ : Fin (K₃ + 1)) (D₂ : Finset (Fin (2 * m))) : Prop :=
    e₂.1 ≤ p₁.1 ∧ (D₂ᶜ ∩ icoFin e₂.1 p₁.1).card = k₁ ∧ Ev_tail D₂
  have hstep_impl : ∀ (e₂ : Fin (K₃ + 1)) (D₂ : Finset (Fin (2 * m))),
      MapsToGapTuple (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1) T T' → Q e₂ D₂ := by
    rintro e₂ D₂ ⟨hD, hcoord⟩
    let P₃ : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1
    let D := D₂ ∪ P₃; have hD' : D.card ≤ m := hD
    have hp₁ := (delPreimage_eq_iff D ⟨(T.coord ⟨0, hq⟩).1,
      lt_of_lt_of_le (T.coord ⟨0, hq⟩).2 (by omega)⟩ p₁).mp (hcoord ⟨0, hq⟩)
    have he₂_le : e₂.1 ≤ p₁.1 := by_contra fun hnot ↦ hp₁.1
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
    have hIio_eq : D ∩ Finset.Iio p₁ = P₃ ∪ (D₂ ∩ icoFin e₂.1 p₁.1) := by
      ext x; simp only [D, P₃, mem_icoFin_iff, Finset.mem_inter, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact ⟨fun ⟨hx, hxp⟩ ↦ hx.elim (fun hx2 ↦ if hxe : x.1 < e₂.1 then Or.inl hxe
          else Or.inr ⟨hx2, by omega, hxp⟩) Or.inl,
        fun h ↦ h.elim (fun hxe ↦ ⟨Or.inr hxe, lt_of_lt_of_le hxe he₂_le⟩)
          fun ⟨hx2, _, hxp⟩ ↦ ⟨Or.inl hx2, hxp⟩⟩
    have hdisj : Disjoint P₃ (D₂ ∩ icoFin e₂.1 p₁.1) := Finset.disjoint_left.mpr fun x hx3 hx2 ↦ by
      have := (Finset.mem_filter.mp hx3).2
      have := ((mem_icoFin_iff x).mp (Finset.mem_inter.mp hx2).2).1; omega
    have hP₃_card : P₃.card = e₂.1 := by
      rw [show P₃ = icoFin 0 e₂.1 from by ext j; simp [P₃, mem_icoFin_iff],
        card_icoFin (le_trans he₂_le p₁.2.le), Nat.sub_zero]
    have hc_eq : (D₂ᶜ ∩ icoFin e₂.1 p₁.1).card = k₁ := by
      have hDc : (D ∩ Finset.Iio p₁).card = e₂.1 + (D₂ ∩ icoFin e₂.1 p₁.1).card := by
        rw [hIio_eq, Finset.card_union_of_disjoint hdisj, hP₃_card]
      have hp12 := hp₁.2; change (T.coord ⟨0, hq⟩).1 + (D ∩ Finset.Iio p₁).card = p₁.1 at hp12
      rw [T.coord_zero hq] at hp12
      have hsdiff : D₂ᶜ ∩ icoFin e₂.1 p₁.1 = icoFin e₂.1 p₁.1 \ D₂ := by
        ext x; simp [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff, and_comm]
      have hpart := Finset.card_inter_add_card_sdiff (icoFin e₂.1 p₁.1) D₂
      rw [Finset.inter_comm (icoFin e₂.1 p₁.1), ← hsdiff, card_icoFin p₁.2.le] at hpart
      omega
    refine ⟨he₂_le, hc_eq, fun j ↦ ?_⟩
    have hsub := delPreimage_sub_eq_add_card_inter_Ioo D (Fin.lt_def.mpr (Fin.lt_def.mp
      (T.coord_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1)))) :
        (⟨(T.coord ⟨j.1, by omega⟩).1, lt_of_lt_of_le (T.coord ⟨j.1, by omega⟩).2 (by omega)⟩ :
          Fin (2 * m - D.card)) <
        ⟨(T.coord ⟨j.1 + 1, by omega⟩).1,
          lt_of_lt_of_le (T.coord ⟨j.1 + 1, by omega⟩).2 (by omega)⟩)
    rw [hcoord ⟨j.1, by omega⟩, hcoord ⟨j.1 + 1, by omega⟩] at hsub
    have hgapT := T.coord_succ_sub_coord j; have hgapT' := T'.coord_succ_sub_coord j
    have hp₁_le : p₁ ≤ T'.coord ⟨j.1, by omega⟩ :=
      T'.coord_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
    have hIoo_eq : D ∩ gapInterval T' j = D₂ ∩ gapInterval T' j := by
      ext x; simp only [D, P₃, gapInterval, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_Ioo]
      exact ⟨fun ⟨hx, hx1, hx2'⟩ ↦ ⟨hx.elim id (fun hx3 ↦ by
        have : p₁.1 ≤ (T'.coord ⟨j.1, by omega⟩).1 := hp₁_le; omega), hx1, hx2'⟩,
        fun ⟨hx2, hx1, hx2'⟩ ↦ ⟨Or.inl hx2, hx1, hx2'⟩⟩
    change (T'.coord ⟨j.1 + 1, by omega⟩).1 - (T'.coord ⟨j.1, by omega⟩).1 =
        (T.coord ⟨j.1 + 1, by omega⟩).1 - (T.coord ⟨j.1, by omega⟩).1 +
          (D ∩ gapInterval T' j).card at hsub
    rw [hIoo_eq] at hsub; exact ⟨by omega, by omega⟩
  have hhull_bound : (∑ e₂ : Fin (K₃ + 1), ∑ D₂, if Q e₂ D₂ then (μ₁₂ D₂).toReal else 0) ≤
      2 * ∑ D₂, if Ev_tail D₂ then (μ₁₂ D₂).toReal else 0 := by
    let f (D₂ : Finset (Fin (2 * m))) : ℝ := ∑ e₂ : Fin (K₃ + 1), if Q e₂ D₂ then 1 else 0
    let g (D₂ : Finset (Fin (2 * m))) : ℝ := 2 * if Ev_tail D₂ then (1 : ℝ) else 0
    have hineq := (inIndepDelHull_genDelStep12PMF_half m L s h hh0 hsum δ hδ0.le hδ1)
      f g (fun D₂ ↦ Finset.sum_nonneg fun e₂ _ ↦ by split_ifs <;> norm_num)
      (fun D₂ ↦ by dsimp only [g]; split_ifs <;> norm_num) fun p hp0 hp1 hpu ↦ by
      have hp_half : ∀ j, p j ≤ 1 / 2 := fun j ↦ (hpu j).trans (by linarith)
      let S_cut : Finset (Fin (2 * m)) := Finset.Iio p₁
      have hEv_dep : ∀ D₂, Ev_tail D₂ ↔ Ev_tail (D₂ ∩ S_cutᶜ) := fun D₂ ↦
        forall_congr' fun j ↦ by
          have hsub : gapInterval T' j ⊆ S_cutᶜ := fun x hx ↦ by
            have hp₁_le : p₁ ≤ T'.coord ⟨j.1, by omega⟩ :=
              T'.coord_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
            simp only [S_cut, Finset.mem_compl, Finset.mem_Iio, not_lt]
            exact le_of_lt (lt_of_le_of_lt hp₁_le (Finset.mem_Ioo.mp hx).1)
          simp only [genIntervalEvent, Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
      have hLHS_eq : (∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal * f D₂) =
          (∑ e₂ : Fin (K₃ + 1), if e₂.1 ≤ p₁.1 then
            ∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
              if (D₂ᶜ ∩ icoFin e₂.1 p₁.1).card = k₁ then 1 else 0 else 0) *
          (∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal * if Ev_tail D₂ then 1 else 0) := by
        rw [show (∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal * f D₂) =
            ∑ e₂ : Fin (K₃ + 1), ∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
              if Q e₂ D₂ then 1 else 0 by
            dsimp only [f]; simp_rw [Finset.mul_sum]; exact Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
        by_cases he₂ : e₂.1 ≤ p₁.1
        · simp only [he₂, ↓reduceIte]
          let g₁ (A : Finset (Fin (2 * m))) : ℝ := if (icoFin e₂.1 p₁.1 \ A).card = k₁ then 1 else 0
          let g₂ (B : Finset (Fin (2 * m))) : ℝ := if Ev_tail B then 1 else 0
          have hg₁ : ∀ D₂, g₁ (D₂ ∩ S_cut) =
              if (D₂ᶜ ∩ icoFin e₂.1 p₁.1).card = k₁ then 1 else 0 := fun D₂ ↦ by
            have hset : icoFin e₂.1 p₁.1 \ (D₂ ∩ S_cut) = D₂ᶜ ∩ icoFin e₂.1 p₁.1 := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl, S_cut,
                Finset.mem_Iio, Fin.lt_def, mem_icoFin_iff]
              exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨fun hd ↦ hn ⟨hd, h2⟩, h1, h2⟩,
                fun ⟨hn, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, fun h ↦ hn h.1⟩⟩
            dsimp only [g₁]; rw [hset]
          have hg₂ : ∀ D₂, g₂ (D₂ ∩ S_cutᶜ) = if Ev_tail D₂ then 1 else 0 := fun D₂ ↦ by
            dsimp only [g₂]; simp only [← hEv_dep D₂]
          have hexp := expect_indepDelPMF_inter_compl_mul p hp0 hp1 S_cut g₁ g₂
          simp_rw [hg₁, hg₂] at hexp; rw [← hexp]
          refine Finset.sum_congr rfl fun D₂ _ ↦ ?_; dsimp only [Q]
          by_cases h1 : (D₂ᶜ ∩ icoFin e₂.1 p₁.1).card = k₁ <;>
            by_cases h2 : Ev_tail D₂ <;> simp only [he₂, h1, h2, ↓reduceIte, and_true, and_false,
              mul_one, mul_zero]
        · simp only [Q, he₂, ↓reduceIte, false_and, mul_zero, Finset.sum_const_zero, zero_mul]
      rw [hLHS_eq, show (∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal * g D₂) =
        2 * ∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal * if Ev_tail D₂ then 1 else 0 by
          dsimp only [g]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D₂ _ ↦ by ring]
      have hsum_le2 : (∑ e₂ : Fin (K₃ + 1), if e₂.1 ≤ p₁.1 then
          ∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
            if (D₂ᶜ ∩ icoFin e₂.1 p₁.1).card = k₁ then 1 else 0 else 0) ≤ 2 := by
        let term (e₂ : ℕ) : ℝ := ∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
          if (D₂ᶜ ∩ icoFin e₂ p₁.1).card = k₁ then 1 else 0
        rw [Fin.sum_univ_eq_sum_range (fun e₂ ↦ if e₂ ≤ p₁.1 then term e₂ else 0),
          ← Finset.sum_filter]
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (fun e he ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp he).2))
          (fun e _ _ ↦ Finset.sum_nonneg fun D₂ _ ↦ by split_ifs <;> positivity)).trans ?_
        rw [← Fin.sum_univ_eq_sum_range term (p₁.1 + 1)]
        exact prefix_stop_sum_le_two p₁ k₁ p hp0 hp_half
      exact mul_le_mul_of_nonneg_right hsum_le2 (Finset.sum_nonneg fun D₂ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
    rw [show (∑ D₂, (μ₁₂ D₂).toReal * f D₂) =
        ∑ e₂ : Fin (K₃ + 1), ∑ D₂, if Q e₂ D₂ then (μ₁₂ D₂).toReal else 0 by
      dsimp only [f]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e₂ _ ↦ (sum_ite_eq_sum_mul _ _).symm,
      show (∑ D₂, (μ₁₂ D₂).toReal * g D₂) = 2 * ∑ D₂, if Ev_tail D₂ then (μ₁₂ D₂).toReal else 0 by
        dsimp only [g]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun D₂ _ ↦ by split_ifs <;> ring] at hineq
    exact hineq
  have hK₃_gt : δ * (m : ℝ) / 4 < ((K₃ + 1 : ℕ) : ℝ) := by
    dsimp only [K₃]; exact_mod_cast Nat.lt_floor_add_one (δ * (m : ℝ) / 4)
  have hinv_le : (((K₃ + 1 : ℕ) : ℝ))⁻¹ * 2 ≤ 8 / (δ * (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hsum_le : (∑ e₂ : Fin (K₃ + 1), ∑ D₂,
      if MapsToGapTuple (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1) T T' then
        (μ₁₂ D₂).toReal else 0) ≤ 2 * ∑ D₂, if Ev_tail D₂ then (μ₁₂ D₂).toReal else 0 :=
    (Finset.sum_le_sum fun e₂ _ ↦ Finset.sum_le_sum fun D₂ _ ↦ by
      split_ifs with hM hQ; exacts [le_rfl, False.elim (hQ (hstep_impl e₂ D₂ hM)),
        ENNReal.toReal_nonneg, le_rfl]).trans hhull_bound
  rw [prob_genDelPMF_eq_avg s h hh0 hsum δ hδ0.le hδ1 (fun D ↦ MapsToGapTuple D T T')]
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hinv_le (Finset.sum_nonneg fun D₂ _ ↦
    by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])

/-- **Claim 6**: Under `genDelStep12PMF`, the probability that the first inter-query interval
`gapInterval T' 0` sustains `T'.gaps 0 - T.gaps 0` deletions is at most `16 / (δ * T'.gaps 0)`. -/
theorem genDelStep12PMF_interval_first_eq_le {m L q : ℕ} (hq : 2 ≤ q)
    (s : Fin L → ℕ) (h : Fin L → ℝ) (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (T : GapTuple m q) (T' : GapTuple (2 * m) q) :
    (∑ D₂ : Finset (Fin (2 * m)),
      if genIntervalEvent T T' ⟨0, by omega⟩ D₂ then
        (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal
      else 0) ≤ 16 / (δ * (T'.gaps ⟨0, by omega⟩ : ℝ)) := by
  classical
  let j₀ : Fin (q - 1) := ⟨0, by omega⟩; let d₁' : ℕ := T'.gaps j₀
  have hd₁'_pos : 1 ≤ d₁' := T'.gaps_pos j₀
  have hd₁'_rpos : (0 : ℝ) < (d₁' : ℝ) := by exact_mod_cast hd₁'_pos
  by_cases h1 : d₁' = 1
  · calc
      _ ≤ ∑ D₂ : Finset (Fin (2 * m)), (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal :=
        Finset.sum_le_sum fun D₂ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      _ = 1 := pmf_sum_toReal_eq_one_inst _
      _ ≤ 16 / (δ * (d₁' : ℝ)) := by rw [h1, Nat.cast_one, mul_one, le_div_iff₀ hδ0]; linarith
  · by_cases hTT' : T.gaps j₀ ≤ d₁'
    · let I₁ := gapInterval T' j₀; let k : ℕ := d₁' - T.gaps j₀
      have hI₁_card : I₁.card = d₁' - 1 := card_gapInterval T' j₀
      have hI₁_ne : I₁.Nonempty := Finset.card_pos.mp (by omega)
      let step1PMF := genDelStep1PMF m L s h hh0 hsum δ hδ0.le hδ1
      let step2PMF := uniformRateDelPMF (Finset.univ : Finset (Fin (2 * m)))
        (a := 0) (b := δ / 4) le_rfl (by linarith) (by linarith)
      have hrew : (∑ D₂ : Finset (Fin (2 * m)), if genIntervalEvent T T' j₀ D₂ then
            (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0) =
          ∑ A₁, (step1PMF A₁).toReal * ∑ A₂, (step2PMF A₂).toReal *
            if ((A₁ ∪ A₂) ∩ I₁).card = k then 1 else 0 := by
        rw [show (∑ D₂ : Finset (Fin (2 * m)), if genIntervalEvent T T' j₀ D₂ then
            (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0) =
            ∑ D₂, (pmfUnion step1PMF step2PMF D₂).toReal * if (D₂ ∩ I₁).card = k then 1 else 0
          from Finset.sum_congr rfl fun D₂ _ ↦ by
            have hiff : genIntervalEvent T T' j₀ D₂ ↔ (D₂ ∩ I₁).card = k := by
              simp only [genIntervalEvent_iff]; exact and_iff_right hTT'
            by_cases hE : genIntervalEvent T T' j₀ D₂ <;> [simp [hE, hiff.mp hE];
              simp [hE, mt hiff.mpr hE]]; rfl, expect_pmfUnion]
      have hinner : ∀ A₁ : Finset (Fin (2 * m)),
          (∑ A₂, (step2PMF A₂).toReal * if ((A₁ ∪ A₂) ∩ I₁).card = k then 1 else 0) ≤
          8 / (δ * (d₁' : ℝ)) + if (d₁' : ℝ) / 2 ≤ ((A₁ ∩ I₁).card : ℝ) then 1 else 0 := fun A₁ ↦
        uniformRate_union_inter_eq_le_of_thresh Finset.univ I₁ I₁ A₁ Subset.rfl
          (Finset.subset_univ I₁) (by linarith : (0 : ℝ) < δ / 4) (by linarith : δ / 4 ≤ 1)
          k (fun _ _ ↦ Finset.inter_subset_right) ((d₁' : ℝ) / 2) (8 / (δ * (d₁' : ℝ)))
          (by positivity) fun hnot ↦ by
            have hS_part : (A₁ ∩ I₁).card + (I₁ \ A₁).card = I₁.card := by
              rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff I₁ A₁
            have hr : ((A₁ ∩ I₁).card : ℝ) + ((I₁ \ A₁).card : ℝ) + 1 = (d₁' : ℝ) := by
              exact_mod_cast (by omega : (A₁ ∩ I₁).card + (I₁ \ A₁).card + 1 = d₁')
            have hden : δ * (d₁' : ℝ) / 8 ≤ (δ / 4) * (((I₁ \ A₁).card : ℝ) + 1) := by
              nlinarith [show (0 : ℝ) < δ / 4 by positivity, not_le.mp hnot]
            exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hden).trans_eq (by ring)
      have hbad_le : (∑ A₁, (step1PMF A₁).toReal *
          if (d₁' : ℝ) / 2 ≤ ((A₁ ∩ I₁).card : ℝ) then 1 else 0) ≤ 4 / (d₁' : ℝ) := by
        have hhoeff := (inIndepDelHull_genDelStep1PMF_quarter m L s h hh0 hsum δ hδ0.le hδ1
          ).card_inter_ge_le_exp hI₁_ne (q := 1 / 4) (t := (d₁' : ℝ) / 4)
          (fun _ _ ↦ by linarith) (by positivity)
        have hrew2 : (∑ A₁, (step1PMF A₁).toReal *
            if (d₁' : ℝ) / 2 ≤ ((A₁ ∩ I₁).card : ℝ) then 1 else 0) ≤
            ∑ A₁, if (1 / 4 : ℝ) * (I₁.card : ℝ) + (d₁' : ℝ) / 4 ≤ ((A₁ ∩ I₁).card : ℝ) then
              (step1PMF A₁).toReal else 0 := Finset.sum_le_sum fun A₁ _ ↦ by
          have hI_r : (I₁.card : ℝ) = (d₁' : ℝ) - 1 := by
            rw [hI₁_card, Nat.cast_sub hd₁'_pos, Nat.cast_one]
          split_ifs with h1 h2 <;> [rw [mul_one]; (exfalso; apply h2; linarith);
            (rw [mul_zero]; exact ENNReal.toReal_nonneg); rw [mul_zero]]
        have hexp_le : -2 * ((d₁' : ℝ) / 4) ^ 2 / (I₁.card : ℝ) ≤ -(d₁' : ℝ) / 8 := by
          have hI_rpos : (0 : ℝ) < (I₁.card : ℝ) := Nat.cast_pos.mpr (by omega)
          have hI_le : (I₁.card : ℝ) ≤ (d₁' : ℝ) := by exact_mod_cast (by omega : I₁.card ≤ d₁')
          rw [neg_mul, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hI_rpos]
          nlinarith
        exact hrew2.trans (hhoeff.trans ((Real.exp_le_exp.mpr hexp_le).trans
          (exp_neg_div_eight_le hd₁'_pos)))
      rw [hrew]
      refine (Finset.sum_le_sum fun A₁ _ ↦
        mul_le_mul_of_nonneg_left (hinner A₁) ENNReal.toReal_nonneg).trans ?_
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one_inst,
        one_mul]
      have h4 : 4 / (d₁' : ℝ) ≤ 8 / (δ * (d₁' : ℝ)) := by
        rw [div_le_div_iff₀ hd₁'_rpos (by positivity)]; nlinarith
      linarith [hbad_le, show 8 / (δ * (d₁' : ℝ)) + 8 / (δ * (d₁' : ℝ)) = 16 / (δ * (d₁' : ℝ)) by
        ring]
    · rw [Finset.sum_eq_zero fun D₂ _ ↦ ite_eq_right_iff.mpr (fun hE ↦ absurd hE.1 hTT')]
      positivity

private theorem hℓ_mul_δ_le_one {L : ℕ} (h : Fin L → ℝ) (hh0 : ∀ ℓ, 0 ≤ h ℓ)
    (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ℓ₀ : Fin L) :
    h ℓ₀ * δ ≤ 1 :=
  by nlinarith [(Finset.single_le_sum (fun x _ ↦ hh0 x) (Finset.mem_univ ℓ₀)).trans hsum]

private noncomputable def genLayerPMF (m : ℕ) {L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ℓ : Fin L) : PMF (Finset (Fin (2 * m))) :=
  genDelStep1LayerPMF m (s ℓ) (h ℓ) δ (hh0 ℓ) hδ0 (hℓ_mul_δ_le_one h hh0 hsum hδ0 hδ1 ℓ)

private noncomputable def genBlkPMF (m sℓ₀ : ℕ) (hℓ₀ δ : ℝ) (hh0 : 0 ≤ hℓ₀) (hδ0 : 0 ≤ δ)
    (hhδ : hℓ₀ * δ ≤ 1) (b : Fin (genNumBlocks m sℓ₀)) : PMF (Finset (Fin (2 * m))) :=
  uniformRateDelPMF (genBlock m sℓ₀ b.1) (a := 0) (b := hℓ₀ * δ) le_rfl (mul_nonneg hh0 hδ0) hhδ

private noncomputable def genDelStep12RestPMF {m L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ℓ₀ : Fin L) (b₀ : Fin (genNumBlocks m (s ℓ₀))) : PMF (Finset (Fin (2 * m))) :=
  pmfUnion (pmfUnion (pmfUnionFinExcept (genLayerPMF m s h hh0 hsum hδ0 hδ1) ℓ₀)
    (pmfUnionFinExcept (genBlkPMF m (s ℓ₀) (h ℓ₀) δ (hh0 ℓ₀) hδ0
      (hℓ_mul_δ_le_one h hh0 hsum hδ0 hδ1 ℓ₀)) b₀))
    (uniformRateDelPMF Finset.univ (a := 0) (b := δ / 4) le_rfl (by linarith) (by linarith))

private theorem genDelStep12PMF_eq_union_block {m L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ℓ₀ : Fin L) (b₀ : Fin (genNumBlocks m (s ℓ₀))) :
    genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1 =
      pmfUnion (genDelStep12RestPMF s h hh0 hsum hδ0 hδ1 ℓ₀ b₀)
        (genBlkPMF m (s ℓ₀) (h ℓ₀) δ (hh0 ℓ₀) hδ0 (hℓ_mul_δ_le_one h hh0 hsum hδ0 hδ1 ℓ₀) b₀) := by
  let layerPMF := genLayerPMF m s h hh0 hsum hδ0 hδ1
  let blkPMF := genBlkPMF m (s ℓ₀) (h ℓ₀) δ (hh0 ℓ₀) hδ0 (hℓ_mul_δ_le_one h hh0 hsum hδ0 hδ1 ℓ₀)
  let step2PMF := uniformRateDelPMF (Finset.univ : Finset (Fin (2 * m))) (a := 0) (b := δ / 4)
    le_rfl (by linarith) (by linarith)
  have hstep1 : genDelStep1PMF m L s h hh0 hsum δ hδ0 hδ1 =
      pmfUnion (pmfUnionFinExcept layerPMF ℓ₀)
        (pmfUnion (pmfUnionFinExcept blkPMF b₀) (blkPMF b₀)) := by
    change pmfUnionFin layerPMF = _
    rw [pmfUnionFin_eq_pmfUnion_except layerPMF ℓ₀]; congr 1
    exact pmfUnionFin_eq_pmfUnion_except blkPMF b₀
  change pmfUnion (genDelStep1PMF m L s h hh0 hsum δ hδ0 hδ1) step2PMF =
    pmfUnion (pmfUnion (pmfUnion (pmfUnionFinExcept layerPMF ℓ₀)
      (pmfUnionFinExcept blkPMF b₀)) step2PMF) (blkPMF b₀)
  rw [hstep1, ← pmfUnion_assoc (pmfUnionFinExcept layerPMF ℓ₀) _ (blkPMF b₀),
    pmfUnion_assoc _ (blkPMF b₀) step2PMF, pmfUnion_comm (blkPMF b₀) step2PMF,
    ← pmfUnion_assoc _ step2PMF (blkPMF b₀)]

private theorem inIndepDelHull_genDelStep12RestPMF {m L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ℓ₀ : Fin L) (b₀ : Fin (genNumBlocks m (s ℓ₀))) :
    InIndepDelHull (fun _ ↦ δ / 2) (genDelStep12RestPMF s h hh0 hsum hδ0 hδ1 ℓ₀ b₀) := by
  have hr₁ := InIndepDelHull.pmfUnionFinExcept ℓ₀ fun ℓ ↦ inIndepDelHull_genDelStep1LayerPMF m
    (s ℓ) (h ℓ) δ (hh0 ℓ) hδ0 (hℓ_mul_δ_le_one h hh0 hsum hδ0 hδ1 ℓ)
  have hr₂ : InIndepDelHull (fun _ ↦ h ℓ₀ * δ)
      (pmfUnionFinExcept (genBlkPMF m (s ℓ₀) (h ℓ₀) δ (hh0 ℓ₀) hδ0
        (hℓ_mul_δ_le_one h hh0 hsum hδ0 hδ1 ℓ₀)) b₀) := by
    refine (InIndepDelHull.pmfUnionFinExcept b₀ fun b ↦
      InIndepDelHull.uniformRate (genBlock m (s ℓ₀) b.1) (a := 0) (b := h ℓ₀ * δ) le_rfl
        (mul_nonneg (hh0 ℓ₀) hδ0) (hℓ_mul_δ_le_one h hh0 hsum hδ0 hδ1 ℓ₀)).mono fun x ↦ ?_
    by_cases hex : ∃ b ∈ Finset.univ.erase b₀, x ∈ genBlock m (s ℓ₀) b.1
    · rcases hex with ⟨b₁, hb₁, hxb₁⟩
      rw [Finset.sum_eq_single b₁ (fun b _ hne ↦ ite_eq_right_iff.mpr fun hx ↦ absurd hx
        (Finset.disjoint_right.mp (genBlock_pairwiseDisjoint m (s ℓ₀) (Set.mem_univ b)
          (Set.mem_univ b₁) hne) hxb₁))
        (fun hnot ↦ False.elim (hnot hb₁)), ite_eq_left_iff.mpr (fun hx ↦ absurd hxb₁ hx)]
    · push Not at hex
      rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr (fun hx ↦ absurd hx (hex b hb))]
      exact mul_nonneg (hh0 ℓ₀) hδ0
  have hstep2 : InIndepDelHull (fun _ ↦ δ / 4)
      (uniformRateDelPMF (Finset.univ : Finset (Fin (2 * m))) (a := 0) (b := δ / 4)
        le_rfl (by linarith) (by linarith)) :=
    (InIndepDelHull.uniformRate Finset.univ (a := 0) (b := δ / 4) le_rfl
      (by linarith) (by linarith)).mono fun _ ↦ by simp
  refine ((hr₁.union hr₂).union hstep2).mono fun _ ↦ ?_
  have hsum_er : (∑ ℓ ∈ Finset.univ.erase ℓ₀, h ℓ * δ) + h ℓ₀ * δ = (∑ ℓ : Fin L, h ℓ) * δ := by
    rw [add_comm, Finset.add_sum_erase _ (fun ℓ ↦ h ℓ * δ) (Finset.mem_univ ℓ₀), ← Finset.sum_mul]
  nlinarith

private theorem hull_half_hoeffding_34_le {N : ℕ} {δ : ℝ} (hδ1 : δ ≤ 1)
    {restPMF : PMF (Finset (Fin N))} (hrest : InIndepDelHull (fun _ ↦ δ / 2) restPMF)
    {B : Finset (Fin N)} (hB_ne : B.Nonempty) (P_prev B_bad : Finset (Fin N) → Prop)
    [DecidablePred P_prev] [DecidablePred B_bad]
    (hP_compl : ∀ D, P_prev D ↔ P_prev (D ∩ Bᶜ))
    (hB_iff : ∀ D, B_bad D ↔ (3 / 4 : ℝ) * (B.card : ℝ) ≤ ((D ∩ B).card : ℝ)) :
    (∑ D_rest : Finset (Fin N), (restPMF D_rest).toReal *
      ((if P_prev D_rest then (1 : ℝ) else 0) * (if B_bad D_rest then 1 else 0))) ≤
      (4 / (B.card : ℝ)) * ∑ D_rest : Finset (Fin N),
        (restPMF D_rest).toReal * (if P_prev D_rest then 1 else 0) := by
  classical
  have hB_rpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  rw [show (∑ D_rest, (restPMF D_rest).toReal *
        ((if P_prev D_rest then (1 : ℝ) else 0) * if B_bad D_rest then 1 else 0)) =
      ∑ D, if P_prev D ∧ B_bad D then (restPMF D).toReal else 0 from Finset.sum_congr rfl fun D _ ↦
        by by_cases h1 : P_prev D <;> by_cases h2 : B_bad D <;> simp [h1, h2],
    ← sum_ite_eq_sum_mul (fun D ↦ (restPMF D).toReal) P_prev]
  refine hrest.prob_le_mul_prob (fun D ↦ P_prev D ∧ B_bad D) P_prev
    (div_nonneg (by norm_num) hB_rpos.le) fun p hp0 hp1 hpu ↦ ?_
  have hsplit := expect_indepDelPMF_inter_compl_mul p hp0 hp1 B
    (fun A ↦ if (3 / 4 : ℝ) * (B.card : ℝ) ≤ (A.card : ℝ) then 1 else 0)
    (fun C ↦ if P_prev C then 1 else 0)
  have hLHS : (∑ D, if P_prev D ∧ B_bad D then (indepDelPMF p hp0 hp1 D).toReal else 0) =
      ∑ D, (indepDelPMF p hp0 hp1 D).toReal *
        ((if (3 / 4 : ℝ) * (B.card : ℝ) ≤ ((D ∩ B).card : ℝ) then 1 else 0) *
          if P_prev (D ∩ Bᶜ) then 1 else 0) := Finset.sum_congr rfl fun D _ ↦ by
    simp only [← hP_compl D, ← hB_iff D]
    by_cases h1 : P_prev D <;> by_cases h2 : B_bad D <;> simp [h1, h2]
  have hR1 : (∑ D, (indepDelPMF p hp0 hp1 D).toReal *
      if (3 / 4 : ℝ) * (B.card : ℝ) ≤ ((D ∩ B).card : ℝ) then 1 else 0) ≤ 4 / (B.card : ℝ) := by
    have hhoeff := indepDelPMF_card_inter_ge_le_exp p hp0 hp1 hB_ne
      (q := 1 / 2) (t := (B.card : ℝ) / 4) (fun x _ ↦ (hpu x).trans (by linarith))
      (div_nonneg hB_rpos.le (by norm_num))
    rw [← sum_ite_eq_sum_mul _ (fun D ↦ (3 / 4 : ℝ) * (B.card : ℝ) ≤ ((D ∩ B).card : ℝ)),
      show (3 / 4 : ℝ) * (B.card : ℝ) = (1 / 2 : ℝ) * (B.card : ℝ) + (B.card : ℝ) / 4 by ring]
    have hexp_eq : -2 * ((B.card : ℝ) / 4) ^ 2 / (B.card : ℝ) = -(B.card : ℝ) / 8 := by
      rw [div_eq_div_iff hB_rpos.ne' (by norm_num)]; ring
    rw [hexp_eq] at hhoeff
    exact hhoeff.trans (exp_neg_div_eight_le hB_ne.card_pos)
  have hR2 : (∑ D, (indepDelPMF p hp0 hp1 D).toReal * if P_prev (D ∩ Bᶜ) then 1 else 0) =
      ∑ D, if P_prev D then (indepDelPMF p hp0 hp1 D).toReal else 0 :=
    Finset.sum_congr rfl fun D _ ↦ by simp only [← hP_compl D]; split_ifs <;> ring
  rw [hLHS, hsplit, hR2]
  exact mul_le_mul_of_nonneg_right hR1 (Finset.sum_nonneg fun D _ ↦ by split_ifs <;> positivity)

/-- **Claim 7**: For any `j : Fin (q - 1)` with `4 ≤ T.gaps j` and
`ℓ₀ ∈ layerMatchSet s h (T.gaps j)`, conditioning `genIntervalEvent T T' j D₂` on
`{∀ r < j, genIntervalEvent T T' r D₂}` multiplies probability by ≤ `32 / (δ * h ℓ₀ * T.gaps j)`. -/
theorem genDelStep12PMF_interval_step_le {m L q : ℕ} (hq : 2 ≤ q)
    (s : Fin L → ℕ) (h : Fin L → ℝ) (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (T : GapTuple m q) (T' : GapTuple (2 * m) q)
    (j : Fin (q - 1)) (ℓ₀ : Fin L) (hℓ : ℓ₀ ∈ layerMatchSet s h (T.gaps j))
    (hdj : 4 ≤ T.gaps j) :
    (∑ D₂ : Finset (Fin (2 * m)),
      if ∀ r : Fin (q - 1), r.1 ≤ j.1 → genIntervalEvent T T' r D₂ then
        (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0) ≤
    (32 / (δ * h ℓ₀ * (T.gaps j : ℝ))) *
      ∑ D₂ : Finset (Fin (2 * m)),
        if ∀ r : Fin (q - 1), r.1 < j.1 → genIntervalEvent T T' r D₂ then
          (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0 := by
  classical
  rw [mem_layerMatchSet_iff] at hℓ; rcases hℓ with ⟨hh_ne, hs_lo, hs_hi⟩
  have hh_pos : 0 < h ℓ₀ := lt_of_le_of_ne (hh0 ℓ₀) hh_ne.symm
  have hhδ_le : h ℓ₀ * δ ≤ 1 := hℓ_mul_δ_le_one h hh0 hsum hδ0.le hδ1 ℓ₀
  have hs_pos : 1 ≤ s ℓ₀ := by
    have : (4 : ℝ) ≤ (T.gaps j : ℝ) := by exact_mod_cast hdj
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (s ℓ₀ : ℝ))
  let μ₁₂ := genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1
  let P_cur (D₂ : Finset (Fin (2 * m))) : Prop :=
    ∀ r : Fin (q - 1), r.1 ≤ j.1 → genIntervalEvent T T' r D₂
  let P_prev (D₂ : Finset (Fin (2 * m))) : Prop :=
    ∀ r : Fin (q - 1), r.1 < j.1 → genIntervalEvent T T' r D₂
  by_cases hTT' : T.gaps j ≤ T'.gaps j
  · have h2s : 2 * s ℓ₀ ≤ T.gaps j := by exact_mod_cast (by linarith : (2 * s ℓ₀ : ℝ) ≤ T.gaps j)
    have hlen : 2 * s ℓ₀ ≤ (T'.coord ⟨j.1 + 1, by omega⟩).1 - (T'.coord ⟨j.1, by omega⟩).1 := by
      rw [T'.coord_succ_sub_coord j]; exact h2s.trans hTT'
    obtain ⟨b₀, hb₀_sub, hb₀_card⟩ := exists_genBlock_subset_Ioo (m := m) hs_pos hlen
    let B : Finset (Fin (2 * m)) := genBlock m (s ℓ₀) b₀.1
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hb₀_card]; exact hs_pos)
    have hB_rpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
    have hhδ_pos : 0 < h ℓ₀ * δ := mul_pos hh_pos hδ0
    have hden_pos : 0 < h ℓ₀ * δ * (B.card : ℝ) := mul_pos hhδ_pos hB_rpos
    let restPMF := genDelStep12RestPMF s h hh0 hsum hδ0.le hδ1 ℓ₀ b₀
    let blockPMF := genBlkPMF m (s ℓ₀) (h ℓ₀) δ (hh0 ℓ₀) hδ0.le hhδ_le b₀
    have hsupp : ∀ D_blk, (blockPMF D_blk).toReal ≠ 0 → D_blk ⊆ B := fun D_blk h0 ↦
      uniformRateDelPMF_subset B le_rfl hhδ_pos.le hhδ_le h0
    have hpmf_eq : μ₁₂ = pmfUnion restPMF blockPMF :=
      genDelStep12PMF_eq_union_block s h hh0 hsum hδ0.le hδ1 ℓ₀ b₀
    have hdisj_B : ∀ r : Fin (q - 1), r.1 < j.1 → Disjoint B (gapInterval T' r) := fun r hr ↦
      (gapInterval_pairwiseDisjoint T' (Set.mem_univ r) (Set.mem_univ j)
        (fun h ↦ by rw [h] at hr; exact lt_irrefl _ hr)).symm.mono_left hb₀_sub
    have hP_prev_union : ∀ D_rest D_blk : Finset (Fin (2 * m)), D_blk ⊆ B →
        (P_prev (D_rest ∪ D_blk) ↔ P_prev D_rest) := fun D_rest D_blk hDB ↦
      forall₂_congr fun r hr ↦ by
        have hd := Finset.disjoint_iff_inter_eq_empty.mp ((hdisj_B r hr).mono_left hDB)
        simp only [genIntervalEvent, Finset.union_inter_distrib_right, hd, Finset.union_empty]
    have hP_prev_compl : ∀ D, P_prev D ↔ P_prev (D ∩ Bᶜ) := fun D ↦
      forall₂_congr fun r hr ↦ by
        have hsub : gapInterval T' r ⊆ Bᶜ := fun x hx ↦
          Finset.mem_compl.mpr (Finset.disjoint_right.mp (hdisj_B r hr) hx)
        simp only [genIntervalEvent, Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
    have hP_prev_rest : (∑ D₂, if P_prev D₂ then (μ₁₂ D₂).toReal else 0) =
        ∑ D_rest, (restPMF D_rest).toReal * if P_prev D_rest then 1 else 0 := by
      rw [sum_ite_eq_sum_mul, hpmf_eq, expect_pmfUnion]
      refine Finset.sum_congr rfl fun D_rest _ ↦ congrArg _ ?_
      rw [show (∑ D_blk, (blockPMF D_blk).toReal * if P_prev (D_rest ∪ D_blk) then 1 else 0) =
          ∑ D_blk, (blockPMF D_blk).toReal * if P_prev D_rest then 1 else 0 from
        Finset.sum_congr rfl fun D_blk _ ↦ if h0 : (blockPMF D_blk).toReal = 0 then by simp [h0]
          else by simp only [hP_prev_union D_rest D_blk (hsupp D_blk h0)],
        ← Finset.sum_mul, pmf_sum_toReal_eq_one_inst, one_mul]
    let k_j : ℕ := T'.gaps j - T.gaps j
    have hLHS_rew : (∑ D₂, if P_cur D₂ then (μ₁₂ D₂).toReal else 0) =
        ∑ D_rest, (restPMF D_rest).toReal * if P_prev D_rest then
          ∑ D_blk, (blockPMF D_blk).toReal *
            if ((D_rest ∪ D_blk) ∩ gapInterval T' j).card = k_j then 1 else 0 else 0 := by
      rw [sum_ite_eq_sum_mul, hpmf_eq, expect_pmfUnion]
      refine Finset.sum_congr rfl fun D_rest _ ↦ congrArg _ ?_
      by_cases hpr : P_prev D_rest
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpr h)]
        refine Finset.sum_congr rfl fun D_blk _ ↦ if h0 : (blockPMF D_blk).toReal = 0 then
          by simp [h0] else by
          have hpr' := (hP_prev_union D_rest D_blk (hsupp D_blk h0)).mpr hpr
          simp only [show P_cur (D_rest ∪ D_blk) ↔
              ((D_rest ∪ D_blk) ∩ gapInterval T' j).card = k_j from
            ⟨fun hc ↦ (hc j le_rfl).2, fun hcard r hr ↦ (lt_or_eq_of_le hr).elim (hpr' r)
              (fun heq ↦ by have hrj : r = j := Fin.ext heq; subst hrj; exact ⟨hTT', hcard⟩)⟩]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpr)]
        refine Finset.sum_eq_zero fun D_blk _ ↦ if h0 : (blockPMF D_blk).toReal = 0 then
          by simp [h0] else by
          have hnpr : ¬ P_cur (D_rest ∪ D_blk) := fun hc ↦
            hpr ((hP_prev_union D_rest D_blk (hsupp D_blk h0)).mp fun r hr ↦ hc r hr.le)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnpr), mul_zero]
    have hinner : ∀ D_rest : Finset (Fin (2 * m)),
        (∑ D_blk, (blockPMF D_blk).toReal *
          if ((D_rest ∪ D_blk) ∩ gapInterval T' j).card = k_j then 1 else 0) ≤
        4 / (h ℓ₀ * δ * (B.card : ℝ)) +
          if (3 / 4 : ℝ) * (B.card : ℝ) ≤ ((D_rest ∩ B).card : ℝ) then 1 else 0 := fun D_rest ↦ by
      dsimp only [blockPMF, genBlkPMF]
      refine uniformRate_union_inter_eq_le_of_thresh B B (gapInterval T' j) D_rest hb₀_sub
        Subset.rfl hhδ_pos hhδ_le k_j (fun _ hDB ↦ Finset.inter_subset_left.trans hDB)
        ((3 / 4 : ℝ) * (B.card : ℝ)) (4 / (h ℓ₀ * δ * (B.card : ℝ)))
        (div_nonneg (by norm_num) hden_pos.le) fun hnot ↦ ?_
      have hS_part : ((D_rest ∩ B).card : ℝ) + ((B \ D_rest).card : ℝ) = (B.card : ℝ) := by
        exact_mod_cast (by rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff B D_rest)
      have hden : h ℓ₀ * δ * (B.card : ℝ) / 4 ≤ (h ℓ₀ * δ) * (((B \ D_rest).card : ℝ) + 1) := by
        nlinarith [hhδ_pos, not_le.mp hnot]
      exact (div_le_div_of_nonneg_left zero_le_one (div_pos hden_pos (by norm_num)) hden).trans_eq
        (by ring)
    let B_bad (D_rest : Finset (Fin (2 * m))) : Prop :=
      (3 / 4 : ℝ) * (B.card : ℝ) ≤ ((D_rest ∩ B).card : ℝ)
    have hbad_rel := hull_half_hoeffding_34_le hδ1
      (inIndepDelHull_genDelStep12RestPMF s h hh0 hsum hδ0.le hδ1 ℓ₀ b₀)
      hB_ne P_prev B_bad hP_prev_compl fun _ ↦ Iff.rfl
    have hcoeff_le : 4 / (h ℓ₀ * δ * (B.card : ℝ)) + 4 / (B.card : ℝ) ≤
        32 / (δ * h ℓ₀ * (T.gaps j : ℝ)) := by
      have hd_rpos : (0 : ℝ) < (T.gaps j : ℝ) := Nat.cast_pos.mpr (T.gaps_pos j)
      have h4_le : 4 / (B.card : ℝ) ≤ 4 / (h ℓ₀ * δ * (B.card : ℝ)) :=
        (div_le_div_iff₀ hB_rpos hden_pos).mpr (by nlinarith)
      have h8_le : 8 / (h ℓ₀ * δ * (B.card : ℝ)) ≤ 32 / (δ * h ℓ₀ * (T.gaps j : ℝ)) :=
        (div_le_div_iff₀ hden_pos (mul_pos (mul_pos hδ0 hh_pos) hd_rpos)).mpr
          (by nlinarith [show (T.gaps j : ℝ) / 4 ≤ (B.card : ℝ) from by rw [hb₀_card]; exact hs_lo])
      linarith [show 4 / (h ℓ₀ * δ * (B.card : ℝ)) + 4 / (h ℓ₀ * δ * (B.card : ℝ)) =
        8 / (h ℓ₀ * δ * (B.card : ℝ)) by ring]
    have hstep_sum : (∑ D₂, if P_cur D₂ then (μ₁₂ D₂).toReal else 0) ≤
        ∑ D_rest, (restPMF D_rest).toReal * if P_prev D_rest then
          4 / (h ℓ₀ * δ * (B.card : ℝ)) + if B_bad D_rest then 1 else 0 else 0 := by
      rw [hLHS_rew]; refine Finset.sum_le_sum fun D_rest _ ↦ mul_le_mul_of_nonneg_left ?_
        ENNReal.toReal_nonneg
      by_cases hpr : P_prev D_rest <;> simp only [hpr, ↓reduceIte]
      exacts [hinner D_rest, le_rfl]
    have hsplit_sum : (∑ D_rest, (restPMF D_rest).toReal * if P_prev D_rest then
          4 / (h ℓ₀ * δ * (B.card : ℝ)) + if B_bad D_rest then 1 else 0 else 0) =
        (4 / (h ℓ₀ * δ * (B.card : ℝ))) *
          (∑ D_rest, (restPMF D_rest).toReal * if P_prev D_rest then 1 else 0) +
        ∑ D_rest, (restPMF D_rest).toReal *
          ((if P_prev D_rest then (1 : ℝ) else 0) * (if B_bad D_rest then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun D_rest _ ↦ by
        by_cases h1 : P_prev D_rest <;> by_cases h2 : B_bad D_rest <;> simp [h1, h2] <;> ring
    have hsum_nn : 0 ≤ ∑ D_rest, (restPMF D_rest).toReal * if P_prev D_rest then 1 else 0 :=
      Finset.sum_nonneg fun D_rest _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    rw [hP_prev_rest]; nlinarith [hstep_sum, hsplit_sum, hbad_rel]
  · rw [Finset.sum_eq_zero fun D₂ _ ↦ ite_eq_right_iff.mpr (fun hc ↦ absurd (hc j le_rfl).1 hTT')]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun D₂ _ ↦
      by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])

private theorem genDelStep12PMF_interval_chain_le {m L q : ℕ} (hq : 2 ≤ q)
    (s : Fin L → ℕ) (h : Fin L → ℝ) (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (T : GapTuple m q) (T' : GapTuple (2 * m) q)
    (stepB : Fin (q - 1) → ℝ)
    (hstep : ∀ j : Fin (q - 1), 1 ≤ j.1 → 0 ≤ stepB j ∧
      (∑ D₂ : Finset (Fin (2 * m)), if ∀ r : Fin (q - 1), r.1 ≤ j.1 → genIntervalEvent T T' r D₂
        then (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0) ≤
      stepB j * ∑ D₂ : Finset (Fin (2 * m)),
        if ∀ r : Fin (q - 1), r.1 < j.1 → genIntervalEvent T T' r D₂ then
          (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ q - 1 →
      (∑ D₂ : Finset (Fin (2 * m)),
        if ∀ r : Fin (q - 1), r.1 < k → genIntervalEvent T T' r D₂ then
          (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0) ≤
      (16 / (δ * (T.gaps ⟨0, by omega⟩ : ℝ))) *
        ∏ j : Fin (q - 1), if 1 ≤ j.1 ∧ j.1 < k then stepB j else 1 := by
  intro k hk1 hkq; induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [Finset.prod_eq_one (fun j _ ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)), mul_one,
        show (∑ D₂ : Finset (Fin (2 * m)), if ∀ r : Fin (q - 1), r.1 < 1 →
            genIntervalEvent T T' r D₂ then
            (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0) =
          ∑ D₂ : Finset (Fin (2 * m)), if genIntervalEvent T T' ⟨0, by omega⟩ D₂ then
            (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0 from
          Finset.sum_congr rfl fun D₂ _ ↦ by
            simp only [show (∀ r : Fin (q - 1), r.1 < 1 → genIntervalEvent T T' r D₂) ↔
              genIntervalEvent T T' ⟨0, by omega⟩ D₂ from ⟨fun h0 ↦ h0 ⟨0, by omega⟩ (by norm_num),
                fun h0 r hr ↦ by rwa [show r = ⟨0, by omega⟩ from Fin.ext (Nat.lt_one_iff.mp hr)]⟩]]
      by_cases hTT' : T.gaps ⟨0, by omega⟩ ≤ T'.gaps ⟨0, by omega⟩
      · have hd0 : (0 : ℝ) < (T.gaps ⟨0, by omega⟩ : ℝ) :=
          Nat.cast_pos.mpr (T.gaps_pos ⟨0, by omega⟩)
        exact (genDelStep12PMF_interval_first_eq_le hq s h hh0 hsum hδ0 hδ1 T T').trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hTT') hδ0.le))
      · rw [Finset.sum_eq_zero fun D₂ _ ↦ ite_eq_right_iff.mpr (fun hE ↦ absurd hE.1 hTT')]
        positivity
    | succ k' =>
      have hjk_lt : k' + 1 < q - 1 := by omega
      let jk : Fin (q - 1) := ⟨k' + 1, hjk_lt⟩
      obtain ⟨hsB_nn, hst⟩ := hstep jk (Nat.succ_pos k')
      have hrew_le : (∑ D₂ : Finset (Fin (2 * m)),
          if ∀ r : Fin (q - 1), r.1 < k' + 2 → genIntervalEvent T T' r D₂ then
            (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0) =
          ∑ D₂ : Finset (Fin (2 * m)),
            if ∀ r : Fin (q - 1), r.1 ≤ jk.1 → genIntervalEvent T T' r D₂ then
              (genDelStep12PMF m L s h hh0 hsum δ hδ0.le hδ1 D₂).toReal else 0 :=
        Finset.sum_congr rfl fun D₂ _ ↦ by
          simp only [show (∀ r : Fin (q - 1), r.1 < k' + 2 → genIntervalEvent T T' r D₂) ↔
            ∀ r : Fin (q - 1), r.1 ≤ jk.1 → genIntervalEvent T T' r D₂ from
            forall_congr' fun r ↦ by simp only [jk, Nat.lt_succ_iff]]
      have hprod_eq : (∏ j : Fin (q - 1), if 1 ≤ j.1 ∧ j.1 < k' + 2 then stepB j else 1) =
          stepB jk * ∏ j : Fin (q - 1), if 1 ≤ j.1 ∧ j.1 < k' + 1 then stepB j else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jk), ite_eq_left_iff.mpr
          (fun h ↦ absurd (show 1 ≤ jk.1 ∧ jk.1 < k' + 2 by dsimp only [jk]; omega) h)]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j : Fin (q - 1) ↦ if 1 ≤ j.1 ∧ j.1 < k' + 1 then stepB j else 1)
          (Finset.mem_univ jk),
          ite_eq_right_iff.mpr (fun h ↦ by dsimp only [jk] at h; omega), one_mul]
        exact Finset.prod_congr rfl fun j hj ↦ by
          have hne : j.1 ≠ k' + 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp only [show (1 ≤ j.1 ∧ j.1 < k' + 2) ↔ (1 ≤ j.1 ∧ j.1 < k' + 1) by omega]
      rw [hrew_le, hprod_eq]
      exact (hst.trans (mul_le_mul_of_nonneg_left
        (ih (Nat.succ_pos k') (Nat.le_of_succ_le hkq)) hsB_nn)).trans_eq (by ring)

/-- General `genDelPMF` tuple-mapping upper bound parameterized by per-gap step bounds `stepB`. -/
theorem genDelPMF_mapsToGapTuple_le_of_step {m L q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (s : Fin L → ℕ) (h : Fin L → ℝ) (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (T : GapTuple m q) (T' : GapTuple (2 * m) q)
    (stepB : Fin (q - 1) → ℝ)
    (hstep : ∀ j : Fin (q - 1), 1 ≤ j.1 →
      0 ≤ stepB j ∧
      (4 ≤ T.gaps j → ∃ ℓ₀ : Fin L, ℓ₀ ∈ layerMatchSet s h (T.gaps j) ∧
        32 / (δ * h ℓ₀ * (T.gaps j : ℝ)) ≤ stepB j) ∧
      (T.gaps j < 4 → 1 ≤ stepB j)) :
    (∑ D : Finset (Fin (2 * m)),
      if MapsToGapTuple D T T' then (genDelPMF m L s h hh0 hsum δ hδ0.le hδ1 D).toReal else 0) ≤
      (128 / (δ ^ 2 * (m : ℝ) * (T.gaps ⟨0, by omega⟩ : ℝ))) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (q - 1) ↦ 1 ≤ j.1), stepB j := by
  have hchain := genDelStep12PMF_interval_chain_le hq s h hh0 hsum hδ0 hδ1 T T' stepB
    (fun j hj ↦ by
      obtain ⟨hnn, hbig, hsm⟩ := hstep j hj; refine ⟨hnn, ?_⟩
      by_cases h4 : 4 ≤ T.gaps j
      · rcases hbig h4 with ⟨ℓ₀, hℓ₀, hle⟩
        exact (genDelStep12PMF_interval_step_le hq s h hh0 hsum hδ0 hδ1 T T' j ℓ₀ hℓ₀ h4).trans
          (mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun D₂ _ ↦
            by split_ifs <;> positivity))
      · exact (Finset.sum_le_sum fun D₂ _ ↦ by
          split_ifs with h1 h2; exacts [le_rfl, False.elim (h2 fun r hr ↦ h1 r hr.le),
            ENNReal.toReal_nonneg, le_rfl]).trans
          (le_mul_of_one_le_left (Finset.sum_nonneg fun D₂ _ ↦ by split_ifs <;> positivity)
            (hsm (Nat.lt_of_not_ge h4)))) (q - 1) (by omega) le_rfl
  rw [show (∏ j : Fin (q - 1), if 1 ≤ j.1 ∧ j.1 < q - 1 then stepB j else 1) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (q - 1) ↦ 1 ≤ j.1), stepB j by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (q - 1) ↦ 1 ≤ j.1),
      Finset.prod_congr rfl (fun j hj ↦
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨(Finset.mem_filter.mp hj).2, j.2⟩ h)),
      Finset.prod_eq_one (fun j hj ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (Finset.mem_filter.mp hj).2)), mul_one]] at hchain
  have hstep3 := genDelPMF_mapsToGapTuple_le_genDelStep12PMF hm (by omega) s h hh0 hsum hδ0 hδ1 T T'
  have hEv_iff : ∀ D₂, (∀ r : Fin (q - 1), genIntervalEvent T T' r D₂) ↔
      ∀ r : Fin (q - 1), r.1 < q - 1 → genIntervalEvent T T' r D₂ := fun D₂ ↦
    ⟨fun h0 r _ ↦ h0 r, fun h0 r ↦ h0 r r.2⟩
  simp_rw [hEv_iff] at hstep3
  exact hstep3.trans ((mul_le_mul_of_nonneg_left hchain (by positivity)).trans_eq (by ring))

/-- **Lemma 4 (Item 2)**: For any `2 ≤ q` (`1 ≤ m`) and matching layers
`ℓ j ∈ layerMatchSet s h (T.gaps j)` for all `1 ≤ j.1`, the `genDelPMF` probability of
`MapsToGapTuple D T T'` is at most
`((32 / δ)^q / (m * T.gaps 0)) * ∏_{j ≥ 1} (1 / (h (ℓ j) * T.gaps j))`. -/
theorem genDelPMF_mapsToGapTuple_le {m L q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (s : Fin L → ℕ) (h : Fin L → ℝ) (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (T : GapTuple m q) (T' : GapTuple (2 * m) q)
    (ℓ : Fin (q - 1) → Fin L)
    (hℓ : ∀ j : Fin (q - 1), 1 ≤ j.1 → ℓ j ∈ layerMatchSet s h (T.gaps j)) :
    (∑ D : Finset (Fin (2 * m)),
      if MapsToGapTuple D T T' then (genDelPMF m L s h hh0 hsum δ hδ0.le hδ1 D).toReal else 0) ≤
      ((32 / δ) ^ q / ((m : ℝ) * (T.gaps ⟨0, by omega⟩ : ℝ))) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (q - 1) ↦ 1 ≤ j.1),
          (1 / (h (ℓ j) * (T.gaps j : ℝ))) := by
  let f (j : Fin (q - 1)) : ℝ := 1 / (h (ℓ j) * (T.gaps j : ℝ))
  have hgen := genDelPMF_mapsToGapTuple_le_of_step hm hq s h hh0 hsum hδ0 hδ1 T T'
    (fun j ↦ (32 / δ) * f j) fun j hj ↦ by
      have hm_j := hℓ j hj
      have hh_pos : 0 < h (ℓ j) := lt_of_le_of_ne (hh0 (ℓ j))
        ((mem_layerMatchSet_iff s h (T.gaps j) (ℓ j)).mp hm_j).1.symm
      have hh_le : h (ℓ j) ≤ 1 / 4 :=
        (Finset.single_le_sum (fun x _ ↦ hh0 x) (Finset.mem_univ (ℓ j))).trans hsum
      have hd_pos : (0 : ℝ) < (T.gaps j : ℝ) := Nat.cast_pos.mpr (T.gaps_pos j)
      have hstep_eq : (32 / δ) * f j = 32 / (δ * h (ℓ j) * (T.gaps j : ℝ)) := by
        dsimp only [f]; ring
      refine ⟨by dsimp only [f]; positivity, fun _ ↦ ⟨ℓ j, hm_j, hstep_eq.symm.le⟩, fun h4 ↦ ?_⟩
      have : (T.gaps j : ℝ) ≤ 3 := by exact_mod_cast (by omega : T.gaps j ≤ 3)
      have hδh : δ * h (ℓ j) ≤ 1 / 4 := by nlinarith
      rw [hstep_eq, one_le_div (by positivity)]; nlinarith
  exact hgen.trans (assemble_prod_ge_one_le hm (T.gaps_pos _) hq hδ0 f fun j _ ↦ by
    have := hh0 (ℓ j); dsimp only [f]; positivity)

/-! ### Corollary 1: Oblivious error distribution $\mathcal{D}_{obl}$ -/

/-- Number of dyadic layers `L₀ = ⌈log₂(2 * m)⌉` for `oblDelPMF`. -/
def oblNumLayers (m : ℕ) : ℕ := Nat.clog 2 (2 * m)

/-- Layer block sizes `s_ℓ = 2^{ℓ + 1}` (`0 ≤ ℓ < L₀`) for `oblDelPMF`. -/
def oblBlockSizes (m : ℕ) : Fin (oblNumLayers m) → ℕ := fun ℓ ↦ 2 ^ (ℓ.1 + 1)

/-- Layer height weights `h_ℓ = 1 / (4 * L₀)` for `oblDelPMF`. -/
noncomputable def oblHeights (m : ℕ) : Fin (oblNumLayers m) → ℝ :=
  fun _ ↦ 1 / (4 * (oblNumLayers m : ℝ))

theorem oblHeights_nonneg (m : ℕ) (ℓ : Fin (oblNumLayers m)) : 0 ≤ oblHeights m ℓ := by
  dsimp only [oblHeights]; positivity

theorem sum_oblHeights_le (m : ℕ) : (∑ ℓ : Fin (oblNumLayers m), oblHeights m ℓ) ≤ 1 / 4 := by
  dsimp only [oblHeights]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (oblNumLayers m) with h0 | hpos
  · simp [h0]
  · field_simp [Nat.cast_ne_zero.mpr hpos.ne']; rfl

theorem oblNumLayers_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ oblNumLayers m :=
  Nat.clog_pos (by decide : 1 < 2) (by omega)

theorem oblNumLayers_lt_logb_add_two {m : ℕ} (hm : 1 ≤ m) :
    (oblNumLayers m : ℝ) < Real.logb 2 (m : ℝ) + 2 := by
  have hpos := oblNumLayers_pos hm
  have hpow := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
    (by omega : oblNumLayers m - 1 < oblNumLayers m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt := Real.log_lt_log (by positivity)
    (by exact_mod_cast hpow : ((2 : ℝ) ^ (oblNumLayers m - 1)) < 2 * (m : ℝ))
  rw [Real.log_pow, Real.log_mul (by norm_num) hm_pos.ne'] at hlog_lt
  have hdiv : ((oblNumLayers m - 1 : ℕ) : ℝ) < 1 + Real.logb 2 (m : ℝ) := by
    rw [Real.logb, ← div_self hlog2_pos.ne', ← add_div, lt_div_iff₀ hlog2_pos]; linarith
  linarith [show ((oblNumLayers m - 1 : ℕ) : ℝ) = (oblNumLayers m : ℝ) - 1 by
    rw [Nat.cast_sub hpos, Nat.cast_one]]

private theorem exists_dyadic_layerMatch {m d : ℕ} (hm : 1 ≤ m) (hd4 : 4 ≤ d) (hdm : d ≤ m) :
    ∃ ℓ : Fin (oblNumLayers m),
      (d : ℝ) / 4 ≤ ((2 ^ (ℓ.1 + 1) : ℕ) : ℝ) ∧ ((2 ^ (ℓ.1 + 1) : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
  let k : ℕ := Nat.log 2 d
  have hk2 : 2 ≤ k := by
    simpa [k, show Nat.log 2 4 = 2 by decide] using Nat.log_mono_right (b := 2) hd4
  have hk_pow_le : 2 ^ k ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hk_lt_pow : d < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  have hk_lt_L₀ : k < oblNumLayers m := by
    rw [oblNumLayers, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]; omega
  refine ⟨⟨k - 2, by omega⟩, ?_, ?_⟩
  · have : 4 * 2 ^ (k - 2 + 1) = 2 ^ (k + 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (k - 2 + 1) = k + 1 by omega]
    linarith [show (d : ℝ) < 4 * ((2 ^ (k - 2 + 1) : ℕ) : ℝ) by
      exact_mod_cast (by omega : d < 4 * 2 ^ (k - 2 + 1))]
  · have : 2 * 2 ^ (k - 2 + 1) = 2 ^ k := by rw [← pow_succ']; congr 1; omega
    linarith [show 2 * ((2 ^ (k - 2 + 1) : ℕ) : ℝ) ≤ (d : ℝ) by
      exact_mod_cast (by omega : 2 * 2 ^ (k - 2 + 1) ≤ d)]

private theorem dyadic_stepB_le {m q : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (T : GapTuple m q) (j : Fin (q - 1)) {K : ℝ} (hK4 : 4 ≤ K) {L : ℕ}
    (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hmatch : ∀ d : ℕ, 4 ≤ d → d ≤ m → ∃ ℓ : Fin L, h ℓ = 1 / (K * (oblNumLayers m : ℝ)) ∧
      (d : ℝ) / 4 ≤ (s ℓ : ℝ) ∧ (s ℓ : ℝ) ≤ (d : ℝ) / 2) :
    let stepVal := (32 / δ) * (K * (Real.logb 2 (m : ℝ) + 2) / (T.gaps j : ℝ))
    0 ≤ stepVal ∧
      (4 ≤ T.gaps j → ∃ ℓ₀ : Fin L, ℓ₀ ∈ layerMatchSet s h (T.gaps j) ∧
        32 / (δ * h ℓ₀ * (T.gaps j : ℝ)) ≤ stepVal) ∧
      (T.gaps j < 4 → 1 ≤ stepVal) := by
  have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos (by norm_num)).le
  have hL₀_pos := oblNumLayers_pos hm
  have hL₀_lt := oblNumLayers_lt_logb_add_two hm
  have hd_pos : (0 : ℝ) < (T.gaps j : ℝ) := Nat.cast_pos.mpr (T.gaps_pos j)
  refine ⟨by positivity, fun hd4 ↦ ?_, fun hd_lt4 ↦ ?_⟩
  · have hdm : T.gaps j ≤ m := (lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)).trans (Nat.le_add_left _ T.start)) T.last_lt).le
    obtain ⟨ℓ₀, hh_eq, hlo, hhi⟩ := hmatch (T.gaps j) hd4 hdm
    have hL0r : (oblNumLayers m : ℝ) ≠ 0 := by positivity
    refine ⟨ℓ₀, (mem_layerMatchSet_iff _ _ _ _).mpr ⟨by rw [hh_eq]; positivity, hlo, hhi⟩, ?_⟩
    rw [hh_eq, show 32 / (δ * (1 / (K * (oblNumLayers m : ℝ))) * (T.gaps j : ℝ)) =
      (32 / δ) * (K * (oblNumLayers m : ℝ) / (T.gaps j : ℝ)) by
        field_simp [hδ0.ne', hd_pos.ne', hL0r]]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL₀_lt.le (by linarith)) hd_pos.le) (by positivity)
  · have : (T.gaps j : ℝ) ≤ 3 := by exact_mod_cast (by omega : T.gaps j ≤ 3)
    have : δ * (T.gaps j : ℝ) ≤ 3 := by nlinarith
    rw [show (32 / δ) * (K * (Real.logb 2 (m : ℝ) + 2) / (T.gaps j : ℝ)) =
      (32 * K * (Real.logb 2 (m : ℝ) + 2)) / (δ * (T.gaps j : ℝ)) by ring,
      one_le_div (by positivity)]; nlinarith

/-- Oblivious multi-layer error distribution $\mathcal{D}_{obl}$ (`general-error.tex:143-147`). -/
noncomputable def oblDelPMF (m : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    PMF (Finset (Fin (2 * m))) :=
  genDelPMF m (oblNumLayers m) (oblBlockSizes m) (oblHeights m)
    (oblHeights_nonneg m) (sum_oblHeights_le m) δ hδ0 hδ1

theorem badDelProb_oblDelPMF_le {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ45 : δ ≤ 4 / 5) :
    badDelProb m δ (oblDelPMF m δ hδ0 (by linarith)) ≤
      Real.exp (-δ ^ 2 * (m : ℝ) / 8) + Real.exp (-(1 - 5 * δ / 4) ^ 2 * (m : ℝ)) :=
  badDelProb_genDelPMF_le (oblBlockSizes m) (oblHeights m)
    (oblHeights_nonneg m) (sum_oblHeights_le m) hδ0 hδ45

/-- **Corollary 1 (`cor:distribution-obl`)**: Under $\mathcal{D}_{obl}$ (`1 ≤ m`, `2 ≤ q`,
`0 < δ ≤ 1`), for ALL `T : GapTuple m q` (`T.gaps j ≥ 1`) and `T' : GapTuple (2 * m) q`,
`Pr[MapsToGapTuple D T T']` is at most
`((32 / δ)^q / (m * d₁)) * ∏_{j ≥ 1} (4 * (log₂ m + 2) / d_j)`. -/
theorem oblDelPMF_mapsToGapTuple_le {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (T : GapTuple m q) (T' : GapTuple (2 * m) q) :
    (∑ D : Finset (Fin (2 * m)),
      if MapsToGapTuple D T T' then (oblDelPMF m δ hδ0.le hδ1 D).toReal else 0) ≤
      ((32 / δ) ^ q / ((m : ℝ) * (T.gaps ⟨0, by omega⟩ : ℝ))) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (q - 1) ↦ 1 ≤ j.1),
          (4 * (Real.logb 2 (m : ℝ) + 2) / (T.gaps j : ℝ)) := by
  let f (j : Fin (q - 1)) : ℝ := 4 * (Real.logb 2 (m : ℝ) + 2) / (T.gaps j : ℝ)
  have hgen := genDelPMF_mapsToGapTuple_le_of_step hm hq (oblBlockSizes m) (oblHeights m)
    (oblHeights_nonneg m) (sum_oblHeights_le m) hδ0 hδ1 T T' (fun j ↦ (32 / δ) * f j)
    fun j _ ↦ dyadic_stepB_le hm hδ0 hδ1 T j (by norm_num) (oblBlockSizes m) (oblHeights m)
      fun d hd4 hdm ↦ let ⟨ℓ, hlo, hhi⟩ := exists_dyadic_layerMatch hm hd4 hdm; ⟨ℓ, rfl, hlo, hhi⟩
  exact hgen.trans (assemble_prod_ge_one_le hm (T.gaps_pos _) hq hδ0 f fun j _ ↦ by
    have : 0 ≤ Real.logb 2 (m : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos (by norm_num)).le
    dsimp only [f]; positivity)

/-- Rule-lifting form of Corollary 1 for `PrivateKeyBounds.lean`. -/
theorem oblDelPMF_prob_liftRuleQueries_eq_le {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) (hqm : q ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (r : NonAdaptiveRule Bool Bool m q)
    (Q' : {Q : Finset (Fin (2 * m)) // Q.card = q}) :
    let T := (gapTupleEquivFinset (by omega : 1 ≤ q)).symm
      ⟨(r.toExactQueryRule hqm).queries, (r.toExactQueryRule hqm).card_eq⟩
    (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if liftRuleQueries hqm D hD r = Q' then (oblDelPMF m δ hδ0.le hδ1 D).toReal else 0
      else 0) ≤
      ((32 / δ) ^ q / ((m : ℝ) * (T.gaps ⟨0, by omega⟩ : ℝ))) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (q - 1) ↦ 1 ≤ j.1),
          (4 * (Real.logb 2 (m : ℝ) + 2) / (T.gaps j : ℝ)) := by
  intro T
  let T' := (gapTupleEquivFinset (by omega : 1 ≤ q)).symm Q'
  rw [show (∑ D : Finset (Fin (2 * m)), if hD : D.card ≤ m then
        if liftRuleQueries hqm D hD r = Q' then (oblDelPMF m δ hδ0.le hδ1 D).toReal else 0 else 0) =
      ∑ D : Finset (Fin (2 * m)),
        if MapsToGapTuple D T T' then (oblDelPMF m δ hδ0.le hδ1 D).toReal else 0 from
    Finset.sum_congr rfl fun D _ ↦ by
      by_cases hD : D.card ≤ m
      · have hQ'_eq : Q'.1 = T'.toFinset := by
          have hEq := congrArg Subtype.val
            ((gapTupleEquivFinset (by omega : 1 ≤ q)).apply_symm_apply Q')
          rw [gapTupleEquivFinset_apply] at hEq; exact hEq.symm
        dsimp only [T]
        simp only [hD, ↓reduceDIte, Subtype.ext_iff, hQ'_eq,
          liftRuleQueries_eq_iff_mapsToGapTuple (by omega : 1 ≤ q) hqm D hD r T']
      · simp [hD, show ¬ MapsToGapTuple D T T' from fun ⟨hmD, _⟩ ↦ hD hmD]]
  exact oblDelPMF_mapsToGapTuple_le hm hq hδ0 hδ1 T T'

/-! ### Corollary 2: Decoder-dependent adversarial error distribution $\mathcal{D}_{adv, i}$ -/

/-- Second gap `d₂` of a non-adaptive `q`-query rule (`3 ≤ q`). -/
noncomputable def ruleGap2 {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (r : NonAdaptiveRule Bool Bool m q) : ℕ :=
  ((gapTupleEquivFinset (by omega : 1 ≤ q)).symm
    ⟨(r.toExactQueryRule hqm).queries, (r.toExactQueryRule hqm).card_eq⟩).gaps ⟨1, by omega⟩

theorem ruleGap2_pos {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (r : NonAdaptiveRule Bool Bool m q) : 1 ≤ ruleGap2 hq hqm r :=
  GapTuple.gaps_pos _ ⟨1, by omega⟩

theorem ruleGap2_lt_two_pow {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (r : NonAdaptiveRule Bool Bool m q) :
    ruleGap2 hq hqm r < 2 ^ oblNumLayers m := by
  let T := (gapTupleEquivFinset (by omega : 1 ≤ q)).symm
    ⟨(r.toExactQueryRule hqm).queries, (r.toExactQueryRule hqm).card_eq⟩
  have hltm : ruleGap2 hq hqm r < m := lt_of_le_of_lt ((Finset.single_le_sum
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨1, by omega⟩ : Fin (q - 1)))).trans
    (Nat.le_add_left _ T.start)) T.last_lt
  have := Nat.le_pow_clog (by decide : 1 < 2) (2 * m)
  rw [oblNumLayers]; omega

theorem ruleGap2_log_lt {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (r : NonAdaptiveRule Bool Bool m q) : Nat.log 2 (ruleGap2 hq hqm r) < oblNumLayers m := by
  have hd₂_pos := ruleGap2_pos hq hqm r; have hd₂_lt := ruleGap2_lt_two_pow hq hqm r
  by_contra hge
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hge)
  have := Nat.pow_log_le_self 2 (by omega : ruleGap2 hq hqm r ≠ 0); omega

/-- Dyadic bucket probability `p_{τ, i} = Pr_{r ~ μDec}[2^τ ≤ d₂(r) < 2^{τ + 1}]`. -/
noncomputable def advBucketProb {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) (τ : Fin (oblNumLayers m)) : ℝ :=
  ((μDec.map fun r ↦ decide (2 ^ τ.1 ≤ ruleGap2 hq hqm r ∧
    ruleGap2 hq hqm r < 2 ^ (τ.1 + 1))) true).toReal

theorem advBucketProb_nonneg {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) (τ : Fin (oblNumLayers m)) :
    0 ≤ advBucketProb hq hqm μDec τ := ENNReal.toReal_nonneg

theorem advBucketProb_le_one {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) (τ : Fin (oblNumLayers m)) :
    advBucketProb hq hqm μDec τ ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)

private theorem advBucketProb_eq_sum {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    [Fintype (NonAdaptiveRule Bool Bool m q)]
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) (τ : Fin (oblNumLayers m)) :
    advBucketProb hq hqm μDec τ = ∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal *
      if 2 ^ τ.1 ≤ ruleGap2 hq hqm r ∧ ruleGap2 hq hqm r < 2 ^ (τ.1 + 1) then 1 else 0 := by
  classical
  dsimp only [advBucketProb]
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun r _ ↦ by split_ifs <;> simp [μDec.apply_ne_top r])]
  exact Finset.sum_congr rfl fun r _ ↦ by
    by_cases hr : 2 ^ τ.1 ≤ ruleGap2 hq hqm r ∧ ruleGap2 hq hqm r < 2 ^ (τ.1 + 1) <;> simp [hr]

theorem sum_advBucketProb {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) :
    (∑ τ : Fin (oblNumLayers m), advBucketProb hq hqm μDec τ) = 1 := by
  classical
  let inst : Fintype (NonAdaptiveRule Bool Bool m q) := @Fintype.ofFinite _ nonAdaptiveRule_finite
  simp_rw [advBucketProb_eq_sum hq hqm μDec]; rw [Finset.sum_comm]
  have huniq : ∀ r : NonAdaptiveRule Bool Bool m q, (∑ τ : Fin (oblNumLayers m),
      if 2 ^ τ.1 ≤ ruleGap2 hq hqm r ∧ ruleGap2 hq hqm r < 2 ^ (τ.1 + 1) then (1 : ℝ) else 0) =
      1 := fun r ↦ by
    let d₂ := ruleGap2 hq hqm r
    have hd₂_pos : d₂ ≠ 0 := by have := ruleGap2_pos hq hqm r; omega
    let τ₀ : Fin (oblNumLayers m) := ⟨Nat.log 2 d₂, ruleGap2_log_lt hq hqm r⟩
    have hlo : 2 ^ τ₀.1 ≤ d₂ := Nat.pow_log_le_self 2 hd₂_pos
    have hhi : d₂ < 2 ^ (τ₀.1 + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d₂
    rw [Finset.sum_eq_single τ₀ (fun τ _ hne ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
      False.elim ((lt_or_gt_of_ne (fun heq ↦ hne (Fin.ext heq))).elim
        (fun hlt ↦ (Nat.pow_le_pow_right (by decide) hlt).not_gt (lt_of_le_of_lt hlo h2))
        (fun hlt ↦ (Nat.pow_le_pow_right (by decide) hlt).not_gt (lt_of_le_of_lt h1 hhi))))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ τ₀)))]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hlo, hhi⟩ h)
  rw [Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum, huniq r, mul_one]]
  exact pmf_sum_toReal_eq_one_inst μDec

theorem advBucketProb_pos_of_ne_zero {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) {r : NonAdaptiveRule Bool Bool m q}
    (hr : μDec r ≠ 0) :
    0 < advBucketProb hq hqm μDec ⟨Nat.log 2 (ruleGap2 hq hqm r), ruleGap2_log_lt hq hqm r⟩ := by
  classical
  let inst : Fintype (NonAdaptiveRule Bool Bool m q) := @Fintype.ofFinite _ nonAdaptiveRule_finite
  let d₂ := ruleGap2 hq hqm r
  have hd₂_pos : d₂ ≠ 0 := by have := ruleGap2_pos hq hqm r; omega
  let τ₀ : Fin (oblNumLayers m) := ⟨Nat.log 2 d₂, ruleGap2_log_lt hq hqm r⟩
  have hmem : 2 ^ τ₀.1 ≤ d₂ ∧ d₂ < 2 ^ (τ₀.1 + 1) :=
    ⟨Nat.pow_log_le_self 2 hd₂_pos, Nat.lt_pow_succ_log_self (by decide : 1 < 2) d₂⟩
  have hs := Finset.single_le_sum (f := fun r' : NonAdaptiveRule Bool Bool m q ↦ (μDec r').toReal *
    if 2 ^ τ₀.1 ≤ ruleGap2 hq hqm r' ∧ ruleGap2 hq hqm r' < 2 ^ (τ₀.1 + 1) then 1 else 0)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) (Finset.mem_univ r)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), mul_one,
    ← advBucketProb_eq_sum hq hqm μDec τ₀] at hs
  exact lt_of_lt_of_le (ENNReal.toReal_pos hr (μDec.apply_ne_top r)) hs

/-- Layer block sizes for `advDelPMF`: `2^{ℓ + 1}` for `ℓ < L₀`, `2^{τ - 1}` for `L₀ + τ`. -/
def advBlockSizes (m : ℕ) : Fin (2 * oblNumLayers m) → ℕ :=
  fun ℓ ↦ if ℓ.1 < oblNumLayers m then 2 ^ (ℓ.1 + 1) else 2 ^ ((ℓ.1 - oblNumLayers m) - 1)

/-- Layer height weights for `advDelPMF`: `1 / (8 * L₀)` and `p_{τ, i} / 8`. -/
noncomputable def advHeights {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) : Fin (2 * oblNumLayers m) → ℝ :=
  fun ℓ ↦
    if h : ℓ.1 < oblNumLayers m then 1 / (8 * (oblNumLayers m : ℝ))
    else advBucketProb hq hqm μDec ⟨ℓ.1 - oblNumLayers m, by omega⟩ / 8

theorem advHeights_nonneg {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) (ℓ : Fin (2 * oblNumLayers m)) :
    0 ≤ advHeights hq hqm μDec ℓ := by
  dsimp only [advHeights]; split_ifs
  · positivity
  · exact div_nonneg (advBucketProb_nonneg hq hqm μDec _) (by norm_num)

theorem sum_advHeights_le {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) :
    (∑ ℓ : Fin (2 * oblNumLayers m), advHeights hq hqm μDec ℓ) ≤ 1 / 4 := by
  let L₀ := oblNumLayers m
  have hL₀_pos := oblNumLayers_pos (by omega : 1 ≤ m)
  let e : Fin (L₀ + L₀) ≃ Fin (2 * L₀) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have hleft_pt : ∀ ℓ : Fin L₀,
      advHeights hq hqm μDec (e (Fin.castAdd L₀ ℓ)) = 1 / (8 * (L₀ : ℝ)) := fun ℓ ↦ by
    have hlt : (e (Fin.castAdd L₀ ℓ)).1 < oblNumLayers m := by
      change ℓ.1 < L₀; exact ℓ.2
    simp only [advHeights, hlt, ↓reduceDIte, L₀]
  have hright_pt : ∀ τ : Fin L₀,
      advHeights hq hqm μDec (e (Fin.natAdd L₀ τ)) = advBucketProb hq hqm μDec τ / 8 := fun τ ↦ by
    have hnlt : ¬ (e (Fin.natAdd L₀ τ)).1 < oblNumLayers m := by
      change ¬ L₀ + τ.1 < L₀; omega
    simp only [advHeights, hnlt, ↓reduceDIte]
    congr 2; exact Fin.ext (by change (L₀ + τ.1) - L₀ = τ.1; omega)
  have hleft : (∑ ℓ : Fin L₀, advHeights hq hqm μDec (e (Fin.castAdd L₀ ℓ))) = 1 / 8 := by
    simp_rw [hleft_pt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (by omega : L₀ ≠ 0)]
  have hright : (∑ τ : Fin L₀, advHeights hq hqm μDec (e (Fin.natAdd L₀ τ))) = 1 / 8 := by
    simp_rw [hright_pt, ← Finset.sum_div]
    dsimp only [L₀]
    rw [sum_advBucketProb hq hqm μDec]
  linarith

/-- Decoder-dependent multi-layer error distribution $\mathcal{D}_{adv, i}$
(`general-error.tex:169-178`). -/
noncomputable def advDelPMF {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    PMF (Finset (Fin (2 * m))) :=
  genDelPMF m (2 * oblNumLayers m) (advBlockSizes m) (advHeights hq hqm μDec)
    (advHeights_nonneg hq hqm μDec) (sum_advHeights_le hq hqm μDec) δ hδ0 hδ1

theorem badDelProb_advDelPMF_le {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ45 : δ ≤ 4 / 5) :
    badDelProb m δ (advDelPMF hq hqm μDec δ hδ0 (by linarith)) ≤
      Real.exp (-δ ^ 2 * (m : ℝ) / 8) + Real.exp (-(1 - 5 * δ / 4) ^ 2 * (m : ℝ)) :=
  badDelProb_genDelPMF_le (advBlockSizes m) (advHeights hq hqm μDec)
    (advHeights_nonneg hq hqm μDec) (sum_advHeights_le hq hqm μDec) hδ0 hδ45

/-- **Corollary 2 (`cor:distribution-adv`)**: Under $\mathcal{D}_{adv, i}$ (`3 ≤ q ≤ m`,
`0 < δ ≤ 1`), for any rule `r` in the support of `μDec` (`0 < advBucketProb ... τ₀`),
letting `T` be its gap tuple, for ALL `T' : GapTuple (2 * m) q` (including any `T.gaps j < 4`),
`Pr[MapsToGapTuple D T T']` is at most
`((32 / δ)^q / m) * (8^{q-2} * (log₂ m + 2)^{q-3} / p_{τ₀, i}) * ∏ 1 / d_j`. -/
theorem advDelPMF_mapsToGapTuple_le {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (r : NonAdaptiveRule Bool Bool m q) (hr : μDec r ≠ 0) (T' : GapTuple (2 * m) q) :
    let T := (gapTupleEquivFinset (by omega : 1 ≤ q)).symm
      ⟨(r.toExactQueryRule hqm).queries, (r.toExactQueryRule hqm).card_eq⟩
    let τ₀ : Fin (oblNumLayers m) := ⟨Nat.log 2 (ruleGap2 hq hqm r), ruleGap2_log_lt hq hqm r⟩
    (∑ D : Finset (Fin (2 * m)),
      if MapsToGapTuple D T T' then
        (advDelPMF hq hqm μDec δ hδ0.le hδ1 D).toReal else 0) ≤
      ((32 / δ) ^ q / (m : ℝ)) *
        ((8 : ℝ) ^ (q - 2) * (Real.logb 2 (m : ℝ) + 2) ^ (q - 3) /
          advBucketProb hq hqm μDec τ₀) *
        ∏ j : Fin (q - 1), (1 / (T.gaps j : ℝ)) := by
  intro T τ₀
  have hm : 1 ≤ m := by omega
  have hp_pos : 0 < advBucketProb hq hqm μDec τ₀ := advBucketProb_pos_of_ne_zero hq hqm μDec hr
  have hp_le1 : advBucketProb hq hqm μDec τ₀ ≤ 1 := advBucketProb_le_one hq hqm μDec τ₀
  have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos (by norm_num)).le
  let L₀ := oblNumLayers m
  let stepF (j : Fin (q - 1)) : ℝ :=
    if j.1 = 1 then 8 / (advBucketProb hq hqm μDec τ₀ * (T.gaps j : ℝ))
    else 8 * (Real.logb 2 (m : ℝ) + 2) / (T.gaps j : ℝ)
  have hgen := genDelPMF_mapsToGapTuple_le_of_step hm (by omega : 2 ≤ q)
    (advBlockSizes m) (advHeights hq hqm μDec) (advHeights_nonneg hq hqm μDec)
    (sum_advHeights_le hq hqm μDec) hδ0 hδ1 T T' (fun j ↦ (32 / δ) * stepF j) fun j _ ↦ by
      have hd_pos : (0 : ℝ) < (T.gaps j : ℝ) := Nat.cast_pos.mpr (T.gaps_pos j)
      by_cases hj1 : j.1 = 1
      · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
        have hd₂_eq : T.gaps j = ruleGap2 hq hqm r := by rw [hj_eq]; rfl
        refine ⟨by dsimp only [stepF]; simp only [hj1, ↓reduceIte]; positivity,
          fun hd4 ↦ ?_, fun hd_lt4 ↦ ?_⟩
        · let ℓ₁ : Fin (2 * L₀) := ⟨L₀ + τ₀.1, by omega⟩
          have hℓ₁_nlt : ¬ ℓ₁.1 < oblNumLayers m := by dsimp only [ℓ₁, L₀]; omega
          have hh_eq : advHeights hq hqm μDec ℓ₁ = advBucketProb hq hqm μDec τ₀ / 8 := by
            simp only [advHeights, hℓ₁_nlt, ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp only [ℓ₁, L₀]; omega)
          have hs_eq : advBlockSizes m ℓ₁ = 2 ^ (τ₀.1 - 1) := by
            dsimp only [advBlockSizes]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ₁_nlt)]
            dsimp only [ℓ₁, L₀]; congr 1; omega
          have hτ_ge2 : 2 ≤ τ₀.1 := by
            dsimp only [τ₀]; rw [← hd₂_eq]
            simpa [show Nat.log 2 4 = 2 by decide] using Nat.log_mono_right (b := 2) hd4
          have hpow_lo : 2 ^ τ₀.1 ≤ ruleGap2 hq hqm r :=
            Nat.pow_log_le_self 2 (by have := ruleGap2_pos hq hqm r; omega)
          have hpow_hi : ruleGap2 hq hqm r < 2 ^ (τ₀.1 + 1) :=
            Nat.lt_pow_succ_log_self (by decide : 1 < 2) (ruleGap2 hq hqm r)
          have h4 : 4 * 2 ^ (τ₀.1 - 1) = 2 ^ (τ₀.1 + 1) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add,
              show 2 + (τ₀.1 - 1) = τ₀.1 + 1 by omega]
          have h2 : 2 * 2 ^ (τ₀.1 - 1) = 2 ^ τ₀.1 := by rw [← pow_succ']; congr 1; omega
          have hlt_n : T.gaps j < 4 * 2 ^ (τ₀.1 - 1) := by omega
          have hle_n : 2 * 2 ^ (τ₀.1 - 1) ≤ T.gaps j := by omega
          have hlt_r : (T.gaps j : ℝ) < 4 * (2 : ℝ) ^ (τ₀.1 - 1) := by exact_mod_cast hlt_n
          have hle_r : 2 * (2 : ℝ) ^ (τ₀.1 - 1) ≤ (T.gaps j : ℝ) := by exact_mod_cast hle_n
          refine ⟨ℓ₁, (mem_layerMatchSet_iff _ _ _ _).mpr ⟨by rw [hh_eq]; positivity,
            by rw [hs_eq, Nat.cast_pow, Nat.cast_ofNat]; linarith,
            by rw [hs_eq, Nat.cast_pow, Nat.cast_ofNat]; linarith⟩, ?_⟩
          dsimp only [stepF]; simp only [hj1, ↓reduceIte]; rw [hh_eq]
          apply le_of_eq; field_simp [hδ0.ne', hp_pos.ne', hd_pos.ne']
        · have : (T.gaps j : ℝ) ≤ 3 := by exact_mod_cast (by omega : T.gaps j ≤ 3)
          have hδp : δ * advBucketProb hq hqm μDec τ₀ ≤ 1 := by nlinarith
          dsimp only [stepF]; simp only [hj1, ↓reduceIte]
          rw [show (32 / δ) * (8 / (advBucketProb hq hqm μDec τ₀ * (T.gaps j : ℝ))) =
            256 / (δ * advBucketProb hq hqm μDec τ₀ * (T.gaps j : ℝ)) by ring,
            one_le_div (by positivity)]; nlinarith
      · have hdy := dyadic_stepB_le hm hδ0 hδ1 T j (by norm_num : (4 : ℝ) ≤ 8)
          (advBlockSizes m) (advHeights hq hqm μDec) fun d hd4 hdm ↦ by
            obtain ⟨ℓ₀, hlo, hhi⟩ := exists_dyadic_layerMatch hm hd4 hdm
            refine ⟨⟨ℓ₀.1, by omega⟩, dite_eq_left_iff.mpr fun h ↦ absurd ℓ₀.2 h, ?_, ?_⟩ <;>
              (dsimp only [advBlockSizes]; rwa [ite_eq_left_iff.mpr fun h ↦ absurd ℓ₀.2 h])
        dsimp only [stepF]; simp only [hj1, ↓reduceIte]; exact hdy
  let F1 := Finset.univ.filter (fun j : Fin (q - 1) ↦ 1 ≤ j.1)
  let j₁ : Fin (q - 1) := ⟨1, by omega⟩
  have hj₁_mem : j₁ ∈ F1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hF2_card : (F1.erase j₁).card = q - 3 := by
    rw [Finset.card_erase_of_mem hj₁_mem, filter_ge_one_card]; omega
  have hprod_F1 : (∏ j ∈ F1, stepF j) =
      ((8 : ℝ) ^ (q - 2) * (Real.logb 2 (m : ℝ) + 2) ^ (q - 3) /
        advBucketProb hq hqm μDec τ₀) * ∏ j ∈ F1, (1 / (T.gaps j : ℝ)) := by
    rw [← Finset.mul_prod_erase F1 stepF hj₁_mem,
      ← Finset.mul_prod_erase F1 (fun j ↦ 1 / (T.gaps j : ℝ)) hj₁_mem]
    have hj₁_val : stepF j₁ = (8 / advBucketProb hq hqm μDec τ₀) * (1 / (T.gaps j₁ : ℝ)) := by
      dsimp only [stepF, j₁]; simp; ring
    have hF2_val : (∏ j ∈ F1.erase j₁, stepF j) =
        (8 * (Real.logb 2 (m : ℝ) + 2)) ^ (q - 3) * ∏ j ∈ F1.erase j₁, (1 / (T.gaps j : ℝ)) := by
      rw [← hF2_card, ← Finset.prod_const (s := F1.erase j₁), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      dsimp only [stepF]; simp only [hne, ↓reduceIte]; ring
    have hpow8 : (8 : ℝ) * (8 : ℝ) ^ (q - 3) = (8 : ℝ) ^ (q - 2) := by
      rw [show q - 2 = 1 + (q - 3) by omega, pow_add, pow_one]
    rw [hj₁_val, hF2_val, mul_pow, ← hpow8]; ring
  have hprod_all : (∏ j : Fin (q - 1), (1 / (T.gaps j : ℝ))) =
      (1 / (T.gaps ⟨0, by omega⟩ : ℝ)) * ∏ j ∈ F1, (1 / (T.gaps j : ℝ)) := by
    have h0 : (⟨0, by omega⟩ : Fin (q - 1)) ∉ F1 := by simp [F1]
    have hun : insert (⟨0, by omega⟩ : Fin (q - 1)) F1 = Finset.univ := by
      ext j; simp only [Finset.mem_insert, F1, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, iff_true]; omega
    rw [← hun, Finset.prod_insert h0]
  have hass := hgen.trans (assemble_prod_ge_one_le hm (T.gaps_pos _) (by omega : 2 ≤ q) hδ0 stepF
    fun j _ ↦ by dsimp only [stepF]; split_ifs <;> positivity)
  rw [hprod_F1] at hass; exact hass.trans_eq (by rw [hprod_all]; ring)

end Papers.arxiv_2111_01060
