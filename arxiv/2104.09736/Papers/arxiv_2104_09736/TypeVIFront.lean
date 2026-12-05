module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Shang, Hisao Ishibuchi, Weiyu Chen, Yang
   Nan, Weiduo Liao, "Hypervolume-Optimal $\mu$-Distributions on Line/Plane-based Pareto Fronts
   in Three Dimensions", arXiv:2104.09736 (v1), https://arxiv.org/abs/2104.09736, DOI:
   https://doi.org/10.1109/TEVC.2021.3093114. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09736.Basic

import Papers.arxiv_2104_09736.PlaneFronts
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type VI Three-Line Pareto Front: Non-Optimality of Uniform Distributions

Formalizes Section 3.4 of Shang et al. (`arXiv:2104.09736v1`): the uniform `3 * (m - 1)`-point
configuration `typeVIUniformSet` on `typeVIParetoFront`, non-optimality for `m ≥ 4` (`μ > 6`,
`theorem5-2`), and the `μ ≤ 6` Remark 3 properties (`μ = 3` and `μ = 6` coincide with
`invDasSet 1` and `invDasSet 2`, are locally optimal on `typeVIParetoFront`, and moving any
midpoint decreases hypervolume by `α ^ 2 / 8`).

## Main declarations

- `Papers.arxiv_2104_09736.typeVIUniformSet`, `typeVIUniformSet_def`,
  `mem_typeVIUniformSet_iff`, `typeVIUniformSet_subset_and_card`.
- `Papers.arxiv_2104_09736.typeVI_moved_hvcMax`,
  `Papers.arxiv_2104_09736.theorem_5_2_typeVI_uniform_not_optimal`,
  `Papers.arxiv_2104_09736.theorem_5_2_typeVI_not_optimal`.
- `Papers.arxiv_2104_09736.swap02`, `Papers.arxiv_2104_09736.hvMax_image_swap02`,
  `Papers.arxiv_2104_09736.remark_3_typeVI_small_mu`,
  `Papers.arxiv_2104_09736.remark_3_typeVI_small_mu_locally_optimal`.

## Source correspondence

- `journal_version.tex:468-487` (`theorem5-2`, Remark 3, supplementary Section II).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_09736

private lemma fin3_ext6 {a b : Fin 3 → ℝ} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h2 : a 2 = b 2) : a = b := funext fun i ↦ by fin_cases i <;> assumption

private lemma fin3_le6 {a b : Fin 3 → ℝ} (h0 : a 0 ≤ b 0) (h1 : a 1 ≤ b 1)
    (h2 : a 2 ≤ b 2) : a ≤ b := fun i ↦ by fin_cases i <;> assumption

private def box3' (lo hi : Fin 3 → ℝ) := Set.pi Set.univ fun j ↦ Set.Ioc (lo j) (hi j)

private lemma vol_box3' {lo hi : Fin 3 → ℝ} (hle : lo ≤ hi) :
    MeasureTheory.volume.real (box3' lo hi) = ∏ j : Fin 3, (hi j - lo j) := by
  rw [box3', MeasureTheory.measureReal_def, Real.volume_pi_Ioc_toReal hle]

private lemma box3'_ne_top (lo hi : Fin 3 → ℝ) : MeasureTheory.volume (box3' lo hi) ≠ ⊤ := by
  rw [box3', Real.volume_pi_Ioc]; exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne

section TypeVI

/-- Uniform `3 * (m - 1)`-point configuration `typeVIUniformSet m` on `typeVIParetoFront`. -/
@[expose] noncomputable def typeVIUniformSet (m : ℕ) : Finset (Fin 3 → ℝ) :=
  let := Classical.decEq (Fin 3 → ℝ)
  (Finset.univ.image fun i : Fin m ↦ ![(i : ℝ) / ((m : ℝ) - 1), 1 - (i : ℝ) / ((m : ℝ) - 1), 1]) ∪
  (Finset.univ.image fun i : Fin m ↦ ![(i : ℝ) / ((m : ℝ) - 1), 1, 1 - (i : ℝ) / ((m : ℝ) - 1)]) ∪
  (Finset.univ.image fun i : Fin m ↦ ![1, (i : ℝ) / ((m : ℝ) - 1), 1 - (i : ℝ) / ((m : ℝ) - 1)])

/-- Definitional equality for `typeVIUniformSet`. -/
theorem typeVIUniformSet_def (m : ℕ) :
    typeVIUniformSet m = (let := Classical.decEq (Fin 3 → ℝ);
      (Finset.univ.image fun i : Fin m ↦
        ![(i : ℝ) / ((m : ℝ) - 1), 1 - (i : ℝ) / ((m : ℝ) - 1), 1]) ∪
      (Finset.univ.image fun i : Fin m ↦
        ![(i : ℝ) / ((m : ℝ) - 1), 1, 1 - (i : ℝ) / ((m : ℝ) - 1)]) ∪
      (Finset.univ.image fun i : Fin m ↦
        ![1, (i : ℝ) / ((m : ℝ) - 1), 1 - (i : ℝ) / ((m : ℝ) - 1)])) := rfl

@[simp, grind =] theorem mem_typeVIUniformSet_iff {m : ℕ} {p : Fin 3 → ℝ} :
    p ∈ typeVIUniformSet m ↔
      (∃ i : Fin m, p = ![(i : ℝ) / ((m : ℝ) - 1), 1 - (i : ℝ) / ((m : ℝ) - 1), 1]) ∨
      (∃ i : Fin m, p = ![(i : ℝ) / ((m : ℝ) - 1), 1, 1 - (i : ℝ) / ((m : ℝ) - 1)]) ∨
      (∃ i : Fin m, p = ![1, (i : ℝ) / ((m : ℝ) - 1), 1 - (i : ℝ) / ((m : ℝ) - 1)]) := by
  classical
  simp only [typeVIUniformSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, eq_comm, or_assoc]

/-- For `2 ≤ m`, `typeVIUniformSet m ⊆ typeVIParetoFront` and
`(typeVIUniformSet m).card = 3 * (m - 1)`. -/
theorem typeVIUniformSet_subset_and_card {m : ℕ} (hm : 2 ≤ m) :
    (typeVIUniformSet m : Set (Fin 3 → ℝ)) ⊆ typeVIParetoFront ∧
      (typeVIUniformSet m).card = 3 * (m - 1) := by
  classical
  set d : ℝ := (m : ℝ) - 1
  have hd : 0 < d := by dsimp [d]; linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hdm : ((m - 1 : ℕ) : ℝ) = d := by simp [d, Nat.cast_sub (by omega : 1 ≤ m)]
  have hi_bd (i : Fin m) : 0 ≤ (i : ℝ) / d ∧ (i : ℝ) / d ≤ 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_one hd).mpr
      (hdm ▸ (Nat.cast_le (α := ℝ)).mpr (by omega : i.val ≤ m - 1))⟩
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rcases mem_typeVIUniformSet_iff.mp (Finset.mem_coe.mp hp) with
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact mem_typeVIParetoFront_iff.mpr (by
        have := hi_bd i
        first | exact Or.inl ⟨this.1, by dsimp; linarith, rfl, by dsimp; ring⟩
              | exact Or.inr (Or.inl ⟨this.1, by dsimp; linarith, rfl, by dsimp; ring⟩)
              | exact Or.inr (Or.inr ⟨this.1, by dsimp; linarith, rfl, by dsimp; ring⟩))
  · let S₁ := Finset.univ.image fun i : Fin m ↦ ![(i : ℝ) / d, 1 - (i : ℝ) / d, 1]
    let S₂ := Finset.univ.image fun i : Fin m ↦ ![(i : ℝ) / d, 1, 1 - (i : ℝ) / d]
    let S₃ := Finset.univ.image fun i : Fin m ↦ ![1, (i : ℝ) / d, 1 - (i : ℝ) / d]
    have hcard_f (g : ℝ → Fin 3 → ℝ) (hg : ∀ x y, g x = g y → x = y) :
        (Finset.univ.image fun i : Fin m ↦ g ((i : ℝ) / d)).card = m := by
      rw [Finset.card_image_of_injective _ (fun i j hij ↦ Fin.ext (by
        exact_mod_cast (div_left_inj₀ hd.ne').mp (hg _ _ hij))), Finset.card_univ, Fintype.card_fin]
    have h12 : S₁ ∩ S₂ = {![0, 1, 1]} := by
      ext p; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      refine ⟨?_, fun h ↦ h ▸ ⟨⟨⟨0, by omega⟩, by simp⟩, ⟨⟨0, by omega⟩, by simp⟩⟩⟩
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have h1 := congrFun (hi.trans hj.symm) 1; dsimp at h1
      rw [← hi]; ext k; fin_cases k <;> simp [show (i : ℝ) / d = 0 by linarith]
    have h123 : (S₁ ∪ S₂) ∩ S₃ = {![1, 0, 1], ![1, 1, 0]} := by
      ext p; simp only [S₁, S₂, S₃, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨i, hi⟩ | ⟨i, hi⟩, k, hk⟩
        · have h1 := congrFun (hi.trans hk.symm) 1; have h0 := congrFun (hi.trans hk.symm) 0
          dsimp at h0 h1; rw [← hk]; exact Or.inl (fin3_ext6 rfl
            (by dsimp; linarith [(hi_bd i).2]) (by dsimp; linarith [(hi_bd i).2]))
        · have h2 := congrFun (hi.trans hk.symm) 2; have h0 := congrFun (hi.trans hk.symm) 0
          dsimp at h0 h2; rw [← hk]; exact Or.inr (fin3_ext6 rfl
            (by dsimp; linarith [(hi_bd i).2]) (by dsimp; linarith [(hi_bd i).2]))
      · rintro (rfl | rfl)
        · exact ⟨Or.inl ⟨⟨m - 1, by omega⟩, by simp [hdm, div_self hd.ne']⟩,
            ⟨⟨0, by omega⟩, by simp⟩⟩
        · exact ⟨Or.inr ⟨⟨m - 1, by omega⟩, by simp [hdm, div_self hd.ne']⟩,
            ⟨⟨m - 1, by omega⟩, by simp [hdm, div_self hd.ne']⟩⟩
    have hc1 := hcard_f (fun x ↦ ![x, 1 - x, 1]) (fun _ _ h ↦ by simpa using congrFun h 0)
    have hc2 := hcard_f (fun x ↦ ![x, 1, 1 - x]) (fun _ _ h ↦ by simpa using congrFun h 0)
    have hc3 := hcard_f (fun x ↦ ![1, x, 1 - x]) (fun _ _ h ↦ by simpa using congrFun h 1)
    have hcu1 := Finset.card_union_add_card_inter S₁ S₂
    have hcu2 := Finset.card_union_add_card_inter (S₁ ∪ S₂) S₃
    rw [h12, Finset.card_singleton, hc1, hc2] at hcu1
    rw [h123, Finset.card_insert_of_notMem (fun h ↦ by
      have := congrFun (Finset.mem_singleton.mp h) 1; norm_num at this),
      Finset.card_singleton, hc3] at hcu2
    rw [show typeVIUniformSet m = (S₁ ∪ S₂) ∪ S₃ by
      ext p; simp only [mem_typeVIUniformSet_iff, S₁, S₂, S₃, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, eq_comm, or_assoc]; rfl]; omega

private lemma typeVI_moved_notMem {m : ℕ} (hm : 4 ≤ m) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let a₂ : Fin 3 → ℝ := ![1 / ((m : ℝ) - 1), 1, 1 - 1 / ((m : ℝ) - 1)]
    let a' : Fin 3 → ℝ := ![(1 + α) / ((m : ℝ) - 1), 1, 1 - (1 + α) / ((m : ℝ) - 1)]
    a' ∉ (typeVIUniformSet m).erase a₂ := by
  classical
  dsimp only; intro hmem; set d : ℝ := (m : ℝ) - 1
  have hd : 3 ≤ d := by dsimp [d]; linarith [show (4 : ℝ) ≤ m by exact_mod_cast hm]
  obtain ⟨hne, hmemU⟩ := Finset.mem_erase.mp hmem
  rcases mem_typeVIUniformSet_iff.mp hmemU with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · have h1 := congrFun hi 1; have h0 := congrFun hi 0; dsimp [d] at h0 h1
    linarith [(div_eq_zero_iff.mp (h0.trans (by linarith : (i : ℝ) / d = 0))).resolve_right
      (by linarith)]
  · by_cases hαz : α = 0
    · exact hne (by subst hαz; ext k; fin_cases k <;> simp)
    · have h0 := congrFun hi 0; dsimp [d] at h0
      have heq : 1 + α = (i : ℝ) := (div_left_inj₀ (by linarith : d ≠ 0)).mp h0
      have : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      have : 1 < i.val := by exact_mod_cast (by linarith : (1 : ℝ) < i)
      have : i.val < 2 := by exact_mod_cast (by linarith : (i : ℝ) < 2)
      omega
  · have h0 := congrFun hi 0; dsimp [d] at h0
    have : 1 + α = d := (div_eq_one_iff_eq (by linarith : d ≠ 0)).mp h0; linarith

/-- Exact exclusive hypervolume contribution of `a'` in `insert a' ((typeVIUniformSet m).erase a₂)`
(`4 ≤ m`, `r ≤ 0`, `0 ≤ α < 1`). -/
theorem typeVI_moved_hvcMax {m : ℕ} (hm : 4 ≤ m) {r α : ℝ} (hr : r ≤ 0) (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    let a₂ : Fin 3 → ℝ := ![1 / ((m : ℝ) - 1), 1, 1 - 1 / ((m : ℝ) - 1)]
    let a' : Fin 3 → ℝ := ![(1 + α) / ((m : ℝ) - 1), 1, 1 - (1 + α) / ((m : ℝ) - 1)]
    hvcMax a' (insert a' ((typeVIUniformSet m).erase a₂)) ![r, r, r] =
      ((1 - α) * (1 + α) + α * (1 - α)) / ((m : ℝ) - 1) ^ 3 := by
  classical
  dsimp only; set d : ℝ := (m : ℝ) - 1
  have hd : 3 ≤ d := by dsimp [d]; linarith [show (4 : ℝ) ≤ m by exact_mod_cast hm]
  have hd_pos : 0 < d := by linarith
  let U := typeVIUniformSet m; let a₂ : Fin 3 → ℝ := ![1 / d, 1, 1 - 1 / d]
  let a' : Fin 3 → ℝ := ![(1 + α) / d, 1, 1 - (1 + α) / d]
  have ha'_not : a' ∉ U.erase a₂ := typeVI_moved_notMem hm hα0 hα1
  let lo₁ : Fin 3 → ℝ := ![0, 1 - 1 / d, 1 - 2 / d]
  let hi₁ : Fin 3 → ℝ := ![(1 + α) / d, 1, 1 - (1 + α) / d]
  let lo₂ : Fin 3 → ℝ := ![1 / d, 1 - 2 / d, 1 - 2 / d]
  let hi₂ : Fin 3 → ℝ := ![(1 + α) / d, 1 - 1 / d, 1 - (1 + α) / d]
  let Box₁ := box3' lo₁ hi₁; let Box₂ := box3' lo₂ hi₂
  have hmem_E1 {k : ℕ} (hk : k < m) : ![(k : ℝ) / d, 1 - (k : ℝ) / d, 1] ∈ U.erase a₂ :=
    Finset.mem_erase.mpr ⟨fun h ↦ by
      have h2 := congrFun h 2; dsimp [a₂] at h2; linarith [div_pos one_pos hd_pos],
      mem_typeVIUniformSet_iff.mpr (Or.inl ⟨⟨k, hk⟩, rfl⟩)⟩
  have hmem_E2 {k : ℕ} (hk : k < m) (hne : k ≠ 1) :
      ![(k : ℝ) / d, 1, 1 - (k : ℝ) / d] ∈ U.erase a₂ :=
    Finset.mem_erase.mpr ⟨fun h ↦ hne (by
        exact_mod_cast (div_left_inj₀ hd_pos.ne').mp (congrFun h 0)),
      mem_typeVIUniformSet_iff.mpr (Or.inr (Or.inl ⟨⟨k, hk⟩, rfl⟩))⟩
  have hdeq : Set.Icc ![r, r, r] a' \ dominatedRegionMaxBox (U.erase a₂) ![r, r, r] =
      Box₁ ∪ Box₂ := by
    ext z; simp only [Set.mem_sdiff, Set.mem_Icc, mem_dominatedRegionMaxBox_iff, not_exists,
      not_and, Set.mem_union, Box₁, Box₂, box3', Set.mem_pi, Set.mem_univ, Set.mem_Ioc,
      forall_true_left]
    constructor
    · rintro ⟨⟨hrz, hza⟩, hnot⟩
      have hz0h : z 0 ≤ (1 + α) / d := hza 0; have hz1h : z 1 ≤ 1 := hza 1
      have hz2h : z 2 ≤ 1 - (1 + α) / d := hza 2
      have hz2_le1 : z 2 ≤ 1 := hz2h.trans (sub_le_self _ (div_nonneg (by positivity) hd_pos.le))
      have hz0_pos : 0 < z 0 := by_contra fun hle ↦ hnot _ (hmem_E2 (by omega : 0 < m) (by omega))
        hrz (fin3_le6 (by simpa using not_lt.mp hle) hz1h (by simpa using hz2_le1))
      have hz2_lo : 1 - 2 / d < z 2 := by_contra fun hle ↦
        hnot _ (hmem_E2 (by omega : 2 < m) (by omega)) hrz (fin3_le6
          (hz0h.trans (div_le_div_of_nonneg_right (by norm_num; linarith) hd_pos.le))
          hz1h (by push_cast; linarith [not_lt.mp hle]))
      have hz1_lo : 1 - 2 / d < z 1 := by_contra fun hle ↦
        hnot _ (hmem_E1 (by omega : 2 < m)) hrz (fin3_le6
          (hz0h.trans (div_le_div_of_nonneg_right (by norm_num; linarith) hd_pos.le))
          (by push_cast; linarith [not_lt.mp hle]) hz2_le1)
      by_cases hz1_mid : 1 - 1 / d < z 1
      · refine Or.inl fun j ↦ ?_
        fin_cases j <;> dsimp [lo₁, hi₁] <;> exact ⟨by assumption, by assumption⟩
      · refine Or.inr fun j ↦ ?_; fin_cases j <;> dsimp [lo₂, hi₂]
        · refine ⟨by_contra fun hle ↦ hnot _ (hmem_E1 (by omega : 1 < m)) hrz ?_, hz0h⟩
          exact fin3_le6 (by push_cast; linarith [not_lt.mp hle])
            (by push_cast; linarith [not_lt.mp hz1_mid]) hz2_le1
        · exact ⟨hz1_lo, not_lt.mp hz1_mid⟩
        · exact ⟨hz2_lo, hz2h⟩
    · intro hbox
      have hzb : 0 < z 0 ∧ z 0 ≤ (1 + α) / d ∧ 1 - 2 / d < z 1 ∧ z 1 ≤ 1 ∧ 1 - 2 / d < z 2 ∧
          z 2 ≤ 1 - (1 + α) / d ∧ (z 1 ≤ 1 - 1 / d → 1 / d < z 0) := by
        rcases hbox with h | h
        · have h0 := h 0; have h1 := h 1; have h2 := h 2; dsimp [lo₁, hi₁] at h0 h1 h2
          exact ⟨h0.1, h0.2, (sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num)
            hd_pos) 1).trans h1.1, h1.2, h2.1, h2.2, fun hle ↦ absurd hle (not_le_of_gt h1.1)⟩
        · have h0 := h 0; have h1 := h 1; have h2 := h 2; dsimp [lo₂, hi₂] at h0 h1 h2
          exact ⟨(div_pos zero_lt_one hd_pos).trans h0.1, h0.2, h1.1,
            h1.2.trans (sub_le_self _ (div_nonneg zero_le_one hd_pos.le)), h2.1, h2.2, fun _ ↦ h0.1⟩
      rcases hzb with ⟨hz0l, hz0h, hz1l, hz1h, hz2l, hz2h, hcut⟩
      have h2d : 0 ≤ 1 - 2 / d := sub_nonneg.mpr ((div_le_one hd_pos).mpr (by linarith))
      refine ⟨⟨fin3_le6 (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith),
          fin3_le6 hz0h hz1h hz2h⟩, fun q hq _ hzq ↦ ?_⟩
      obtain ⟨hq_ne, hqU⟩ := Finset.mem_erase.mp hq
      rcases mem_typeVIUniformSet_iff.mp hqU with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, rfl⟩
      · rcases lt_trichotomy i.val 1 with hi0 | hi1 | hi2
        · have h0 := hzq 0; dsimp at h0; rw [show (i : ℝ) = 0 by simp [show i.val = 0 by omega],
            zero_div] at h0; linarith
        · have h0 := hzq 0; have h1 := hzq 1; dsimp [d] at h0 h1 hz0l hz1l hz1h ⊢
          rw [show (i : ℝ) = 1 by exact_mod_cast hi1] at h0 h1
          dsimp [d] at hcut; linarith [hcut h1]
        · have h1 := hzq 1; dsimp [d] at h1 hz1l
          linarith [div_le_div_of_nonneg_right (by exact_mod_cast hi2 : (2 : ℝ) ≤ i) hd_pos.le]
      · rcases lt_trichotomy i.val 1 with hi0 | hi1 | hi2
        · have h0 := hzq 0; dsimp at h0; rw [show (i : ℝ) = 0 by simp [show i.val = 0 by omega],
            zero_div] at h0; linarith
        · exact hq_ne (by ext j; fin_cases j <;> simp [hi1, a₂, d])
        · have h2 := hzq 2; dsimp [d] at h2 hz2l
          linarith [div_le_div_of_nonneg_right (by exact_mod_cast hi2 : (2 : ℝ) ≤ i) hd_pos.le]
      · have h1 := hzq 1; have h2 := hzq 2; dsimp at h1 h2
        have hlt1 : (d - 2) / d < (l : ℝ) / d := by
          rw [show (d - 2) / d = 1 - 2 / d by field_simp [hd_pos.ne']]; dsimp [d]; linarith
        have hlt2 : (l : ℝ) / d < 2 / d := by dsimp [d]; linarith
        have hl1 : m - 3 < l.val := by
          have := (div_lt_div_iff_of_pos_right hd_pos).mp hlt1
          exact_mod_cast (by dsimp [d] at this; rw [Nat.cast_sub (by omega : 3 ≤ m)]; push_cast
                             linarith : ((m - 3 : ℕ) : ℝ) < l)
        have hl2 : l.val < 2 :=
          (Nat.cast_lt (α := ℝ)).mp ((div_lt_div_iff_of_pos_right hd_pos).mp hlt2)
        omega
  have hdisj : Disjoint Box₁ Box₂ := Set.disjoint_left.mpr fun z h1 h2 ↦ by
    have hz1 := (h1 1 (Set.mem_univ _)).1; have hz2 := (h2 1 (Set.mem_univ _)).2
    dsimp [lo₁, hi₂] at hz1 hz2; linarith
  have hle1 : lo₁ ≤ hi₁ := fun j ↦ by fin_cases j <;> dsimp [lo₁, hi₁] <;> first
    | exact div_nonneg (by positivity) hd_pos.le | linarith [div_nonneg zero_le_one hd_pos.le]
    | linarith [div_le_div_of_nonneg_right (by linarith : 1 + α ≤ 2) hd_pos.le]
  have hle2 : lo₂ ≤ hi₂ := fun j ↦ by fin_cases j <;> dsimp [lo₂, hi₂] <;> first
    | exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
    | linarith [div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hd_pos.le]
    | linarith [div_le_div_of_nonneg_right (by linarith : 1 + α ≤ 2) hd_pos.le]
  have hv1 : MeasureTheory.volume.real Box₁ = (1 - α) * (1 + α) / d ^ 3 := by
    rw [vol_box3' hle1, Fin.prod_univ_three]; dsimp [lo₁, hi₁]; field_simp [hd_pos.ne']; ring
  have hv2 : MeasureTheory.volume.real Box₂ = α * (1 - α) / d ^ 3 := by
    rw [vol_box3' hle2, Fin.prod_univ_three]; dsimp [lo₂, hi₂]; field_simp [hd_pos.ne']; ring
  rw [hvcMax_insert_of_notMem ha'_not, hvMax_insert_sub_eq_volume_sdiff, hdeq,
    MeasureTheory.measureReal_union hdisj (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
      (box3'_ne_top lo₁ hi₁) (box3'_ne_top lo₂ hi₂), hv1, hv2]; ring

/-- Type VI Theorem 5.2 (`journal_version.tex:473-476`): for `4 ≤ m` (`μ = 3 * (m - 1) > 6`),
`r ≤ 0`, and `0 < α < 1 / 2`, `typeVIUniformSet m` is not hypervolume-optimal. -/
theorem theorem_5_2_typeVI_uniform_not_optimal {m : ℕ} (hm : 4 ≤ m) {r α : ℝ} (hr : r ≤ 0)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    let U := typeVIUniformSet m
    let a₂ : Fin 3 → ℝ := ![1 / ((m : ℝ) - 1), 1, 1 - 1 / ((m : ℝ) - 1)]
    let a' : Fin 3 → ℝ := ![(1 + α) / ((m : ℝ) - 1), 1, 1 - (1 + α) / ((m : ℝ) - 1)]
    let U' := insert a' (U.erase a₂)
    (U' : Set (Fin 3 → ℝ)) ⊆ typeVIParetoFront ∧ U'.card = 3 * (m - 1) ∧
      hvcMax a₂ U ![r, r, r] = 1 / ((m : ℝ) - 1) ^ 3 ∧
      hvcMax a' U' ![r, r, r] = ((1 - α) * (1 + α) + α * (1 - α)) / ((m : ℝ) - 1) ^ 3 ∧
      hvMax U' ![r, r, r] - hvMax U ![r, r, r] = (-2 * α ^ 2 + α) / ((m : ℝ) - 1) ^ 3 ∧
      hvMax U ![r, r, r] < hvMax U' ![r, r, r] ∧
      ¬ IsHvOptimal typeVIParetoFront ![r, r, r] (3 * (m - 1)) U := by
  classical
  dsimp only; set d : ℝ := (m : ℝ) - 1
  have hd_pos : 0 < d := by dsimp [d]; linarith [show (4 : ℝ) ≤ m by exact_mod_cast hm]
  let U := typeVIUniformSet m; let a₂ : Fin 3 → ℝ := ![1 / d, 1, 1 - 1 / d]
  let a' : Fin 3 → ℝ := ![(1 + α) / d, 1, 1 - (1 + α) / d]; let U' := insert a' (U.erase a₂)
  have hU_sc := typeVIUniformSet_subset_and_card (by omega : 2 ≤ m)
  have ha₂_mem : a₂ ∈ U :=
    mem_typeVIUniformSet_iff.mpr (Or.inr (Or.inl ⟨⟨1, by omega⟩, by simp [a₂, d]⟩))
  have ha'_not : a' ∉ U.erase a₂ := typeVI_moved_notMem hm hα0.le (by linarith)
  have hU'_sub : (U' : Set (Fin 3 → ℝ)) ⊆ typeVIParetoFront := fun p hp ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hpB
    · have hd3 : 3 ≤ d := by dsimp [d]; linarith [show (4 : ℝ) ≤ m by exact_mod_cast hm]
      exact mem_typeVIParetoFront_iff.mpr (Or.inr (Or.inl ⟨div_nonneg (by positivity) hd_pos.le,
        sub_nonneg.mpr ((div_le_one hd_pos).mpr (by linarith)), rfl, by simp [a']⟩))
    · exact hU_sc.1 (Finset.erase_subset _ _ hpB)
  have hU'_card : U'.card = 3 * (m - 1) := by
    rw [Finset.card_insert_of_notMem ha'_not, Finset.card_erase_of_mem ha₂_mem, hU_sc.2]; omega
  have h0 := typeVI_moved_hvcMax hm hr le_rfl (by norm_num : (0 : ℝ) < 1)
  have ha₂_eq : ![(1 + (0 : ℝ)) / d, 1, 1 - (1 + (0 : ℝ)) / d] = a₂ := by
    ext j; fin_cases j <;> simp [a₂]
  dsimp only at h0; rw [ha₂_eq, Finset.insert_erase ha₂_mem] at h0
  have ho_eq : hvcMax a₂ U ![r, r, r] = 1 / d ^ 3 := by rw [h0]; ring
  have hm_eq := typeVI_moved_hvcMax hm hr hα0.le (by linarith : α < 1); dsimp only at hm_eq
  have hdiff : hvMax U' ![r, r, r] - hvMax U ![r, r, r] = (-2 * α ^ 2 + α) / d ^ 3 := by
    rw [show hvMax U' ![r, r, r] - hvMax U ![r, r, r] =
        (hvMax U' ![r, r, r] - hvMax (U.erase a₂) ![r, r, r]) -
          (hvMax U ![r, r, r] - hvMax (U.erase a₂) ![r, r, r]) by ring,
      ← hvcMax_insert_of_notMem ha'_not, ← hvcMax_eq_sub, hm_eq, ho_eq]; ring
  have hpos : 0 < (-2 * α ^ 2 + α) / d ^ 3 := by
    rw [show -2 * α ^ 2 + α = α * (1 - 2 * α) by ring]
    exact div_pos (mul_pos hα0 (by linarith)) (pow_pos hd_pos 3)
  exact ⟨hU'_sub, hU'_card, ho_eq, hm_eq, hdiff, by linarith,
    fun hopt ↦ by linarith [(isHvOptimal_iff.mp hopt).2.2 U' hU'_sub hU'_card]⟩

/-- Pure-statement form of Theorem 5.2 (`journal_version.tex:473-476`): for `4 ≤ m`
(`μ = 3 * (m - 1) > 6`) and `r ≤ 0`, `typeVIUniformSet m` is not hypervolume-optimal on
`typeVIParetoFront`. -/
theorem theorem_5_2_typeVI_not_optimal {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : r ≤ 0) :
    ¬ IsHvOptimal typeVIParetoFront ![r, r, r] (3 * (m - 1)) (typeVIUniformSet m) :=
  (theorem_5_2_typeVI_uniform_not_optimal hm hr (by norm_num)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)).2.2.2.2.2.2

/-- Coordinate swap `f₁ ↔ f₃` on `Fin 3 → ℝ`. -/
@[expose] def swap02 (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![p 2, p 1, p 0]

/-- Definitional equality for `swap02`. -/
theorem swap02_def (p : Fin 3 → ℝ) : swap02 p = ![p 2, p 1, p 0] := rfl

/-- `hvMax · ![r, r, r]` is invariant under `swap02`. -/
theorem hvMax_image_swap02 [DecidableEq (Fin 3 → ℝ)] (B : Finset (Fin 3 → ℝ)) (r : ℝ) :
    hvMax (B.image swap02) ![r, r, r] = hvMax B ![r, r, r] := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 0 2)
  have he : ∀ z : Fin 3 → ℝ, e z = swap02 z := fun z ↦ funext fun i ↦ by
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; fin_cases i <;> rfl
  have hpre : dominatedRegionMaxBox (B.image swap02) ![r, r, r] =
      e ⁻¹' dominatedRegionMaxBox B ![r, r, r] := by
    ext z; simp only [mem_dominatedRegionMaxBox_iff, Set.mem_preimage, Finset.mem_image, he]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hrz, hzq⟩ ↦ ⟨a, ha, fin3_le6 (hrz 2) (hrz 1) (hrz 0),
        fin3_le6 (hzq 2) (hzq 1) (hzq 0)⟩, fun ⟨a, ha, hrz, hza⟩ ↦ ⟨swap02 a, ⟨a, ha, rfl⟩,
        fin3_le6 (hrz 2) (hrz 1) (hrz 0), fin3_le6 (hza 2) (hza 1) (hza 0)⟩⟩
  rw [hvMax_eq_volume_box, hvMax_eq_volume_box, hpre, MeasureTheory.measureReal_def,
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ ℝ)
      (Equiv.swap 0 2)).measure_preimage
      (measurableSet_dominatedRegionMaxBox B ![r, r, r]).nullMeasurableSet,
    ← MeasureTheory.measureReal_def]

/-- Type VI Remark 3 (`journal_version.tex:485-487`): for `μ = 3` (`m = 2`) and `μ = 6` (`m = 3`),
`typeVIUniformSet` coincides with `invDasSet 1` and `invDasSet 2`, and moving any edge midpoint
on `typeVIUniformSet 3` strictly decreases `hvMax`. -/
theorem remark_3_typeVI_small_mu :
    typeVIUniformSet 2 = invDasSet 1 ∧ (typeVIUniformSet 2).card = 3 ∧
      typeVIUniformSet 3 = invDasSet 2 ∧ (typeVIUniformSet 3).card = 6 ∧
      ∀ {r α : ℝ}, r ≤ 0 → -1 < α → α < 1 → α ≠ 0 →
        let U := typeVIUniformSet 3; let a₂ : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]
        let a' : Fin 3 → ℝ := ![(1 + α) / 2, 1, (1 - α) / 2]; let U' := insert a' (U.erase a₂)
        (U' : Set (Fin 3 → ℝ)) ⊆ typeVIParetoFront ∧ U'.card = 6 ∧
          hvMax U' ![r, r, r] = hvMax U ![r, r, r] - α ^ 2 / 8 ∧
          hvMax U' ![r, r, r] < hvMax U ![r, r, r] := by
  classical
  have hU2 : typeVIUniformSet 2 = invDasSet 1 := by
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    ext p; simp only [mem_typeVIUniformSet_iff, mem_invDasSet_iff (by decide : 0 < 1)]
    refine ⟨?_, fun ⟨a, b, c, ha, hb, hc, habc, hp⟩ ↦ ?_⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;>
        [exact ⟨0, 1, 1, by decide, by simp [h21]⟩; exact ⟨1, 0, 1, by decide, by simp [h21]⟩;
         exact ⟨0, 1, 1, by decide, by simp [h21]⟩; exact ⟨1, 1, 0, by decide, by simp [h21]⟩;
         exact ⟨1, 0, 1, by decide, by simp [h21]⟩; exact ⟨1, 1, 0, by decide, by simp [h21]⟩]
    · rw [hp]; rcases (by omega : (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨
          (a = 1 ∧ b = 1 ∧ c = 0)) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        [exact Or.inl ⟨0, by simp [h21]⟩; exact Or.inl ⟨1, by simp [h21]⟩;
         exact Or.inr (Or.inl ⟨1, by simp [h21]⟩)]
  have hU3 : typeVIUniformSet 3 = invDasSet 2 := by
    have h32' : (3 : ℝ) - 1 = 2 := by norm_num
    ext p; simp only [mem_typeVIUniformSet_iff, mem_invDasSet_iff (by decide : 0 < 2)]
    refine ⟨?_, fun ⟨a, b, c, ha, hb, hc, habc, hp⟩ ↦ ?_⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨i.val, 2 - i.val, 2, by omega, by omega, by omega, by omega, ?_⟩
        ext j; fin_cases j <;> simp [h32', Nat.cast_sub (by omega : i.val ≤ 2)]; ring
      · refine ⟨i.val, 2, 2 - i.val, by omega, by omega, by omega, by omega, ?_⟩
        ext j; fin_cases j <;> simp [h32', Nat.cast_sub (by omega : i.val ≤ 2)]; ring
      · refine ⟨2, i.val, 2 - i.val, by omega, by omega, by omega, by omega, ?_⟩
        ext j; fin_cases j <;> simp [h32', Nat.cast_sub (by omega : i.val ≤ 2)]; ring
    · rw [hp]; rcases (by omega : c = 2 ∨ b = 2 ∨ a = 2) with rfl | rfl | rfl
      · have hab : (a : ℝ) + b = 2 := by exact_mod_cast (by omega : a + b = 2)
        exact Or.inl ⟨⟨a, by omega⟩, by ext j; fin_cases j <;> simp [h32']; linarith⟩
      · have hac : (a : ℝ) + c = 2 := by exact_mod_cast (by omega : a + c = 2)
        exact Or.inr (Or.inl ⟨⟨a, by omega⟩, by ext j; fin_cases j <;> simp [h32']; linarith⟩)
      · have hbc : (b : ℝ) + c = 2 := by exact_mod_cast (by omega : b + c = 2)
        exact Or.inr (Or.inr ⟨⟨b, by omega⟩, by ext j; fin_cases j <;> simp [h32']; linarith⟩)
  have hc2 := (typeVIUniformSet_subset_and_card (by omega : 2 ≤ 2)).2
  have hc3 := (typeVIUniformSet_subset_and_card (by omega : 2 ≤ 3)).2
  refine ⟨hU2, by simpa using hc2, hU3, by simpa using hc3, fun {r α} hr hαn hαp hαne ↦ ?_⟩
  dsimp only; set U := typeVIUniformSet 3; set a₂ : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]
  have ha₂_mem : a₂ ∈ U := mem_typeVIUniformSet_iff.mpr (Or.inr (Or.inl ⟨1, by norm_num [a₂]⟩))
  have hgain : ∀ {β : ℝ}, 0 ≤ β → β < 1 →
      let b' : Fin 3 → ℝ := ![(1 + β) / 2, 1, (1 - β) / 2]
      (β ≠ 0 → b' ∉ U.erase a₂) ∧ hvMax (insert b' (U.erase a₂)) ![r, r, r] -
        hvMax (U.erase a₂) ![r, r, r] = (1 - β ^ 2) / 8 := by
    intro β hβ0 hβ1; dsimp only; set b' : Fin 3 → ℝ := ![(1 + β) / 2, 1, (1 - β) / 2]
    let lo : Fin 3 → ℝ := ![0, 1 / 2, 0]; let hi : Fin 3 → ℝ := ![(1 + β) / 2, 1, (1 - β) / 2]
    have hmemU (a b c : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (habc : a + b + c = 4)
        {p : Fin 3 → ℝ} (hp : p = ![(a : ℝ) / 2, (b : ℝ) / 2, (c : ℝ) / 2]) (hne : p ≠ a₂) :
        p ∈ U.erase a₂ := Finset.mem_erase.mpr ⟨hne,
      hp ▸ hU3.symm ▸ (mem_invDasSet_iff (by decide : 0 < 2)).mpr ⟨a, b, c, ha, hb, hc, habc, rfl⟩⟩
    have hm1 : (![0, 1, 1] : Fin 3 → ℝ) ∈ U.erase a₂ := hmemU 0 2 2 (by omega) (by omega)
      (by omega) (by omega) (by ext k; fin_cases k <;> norm_num)
      (fun h ↦ by have := congrFun h 0; norm_num [a₂] at this)
    have hm2 : (![1, 1, 0] : Fin 3 → ℝ) ∈ U.erase a₂ := hmemU 2 2 0 (by omega) (by omega)
      (by omega) (by omega) (by ext k; fin_cases k <;> norm_num)
      (fun h ↦ by have := congrFun h 0; norm_num [a₂] at this)
    have hm3 : (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ U.erase a₂ := hmemU 2 1 1 (by omega) (by omega)
      (by omega) (by omega) (by ext k; fin_cases k <;> norm_num)
      (fun h ↦ by have := congrFun h 0; norm_num [a₂] at this)
    have hdeq : Set.Icc ![r, r, r] b' \ dominatedRegionMaxBox (U.erase a₂) ![r, r, r] =
        box3' lo hi := by
      ext z; simp only [Set.mem_sdiff, Set.mem_Icc, mem_dominatedRegionMaxBox_iff, not_exists,
        not_and, box3', Set.mem_pi, Set.mem_univ, Set.mem_Ioc, forall_true_left]
      refine ⟨fun ⟨⟨hrz, hzb⟩, hnot⟩ j ↦ ?_, fun hbox ↦ ?_⟩
      · have h0h := hzb 0; have h1h := hzb 1; have h2h := hzb 2; dsimp [b'] at h0h h1h h2h
        fin_cases j <;> dsimp [lo, hi]
        · exact ⟨by_contra fun hle ↦ hnot _ hm1 hrz (fin3_le6 (by dsimp; linarith [not_lt.mp hle])
            h1h (by dsimp; linarith)), h0h⟩
        · exact ⟨by_contra fun hle ↦ hnot _ hm3 hrz (fin3_le6 (by dsimp; linarith)
            (by dsimp; linarith [not_lt.mp hle]) (by dsimp; linarith)), h1h⟩
        · exact ⟨by_contra fun hle ↦ hnot _ hm2 hrz (fin3_le6 (by dsimp; linarith) h1h
            (by dsimp; linarith [not_lt.mp hle])), h2h⟩
      · obtain ⟨hz0l, hz0h⟩ := hbox 0; obtain ⟨hz1l, hz1h⟩ := hbox 1
        obtain ⟨hz2l, hz2h⟩ := hbox 2; dsimp [lo, hi] at hz0l hz0h hz1l hz1h hz2l hz2h
        refine ⟨⟨fin3_le6 (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith),
            fin3_le6 hz0h hz1h hz2h⟩, fun q hq _ hzq ↦ ?_⟩
        obtain ⟨hq_ne, hqU⟩ := Finset.mem_erase.mp hq; rw [hU3] at hqU
        obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := (mem_invDasSet_iff (by decide : 0 < 2)).mp hqU
        have hq0 := hzq 0; have hq1 := hzq 1; have hq2 := hzq 2; dsimp at hq0 hq1 hq2
        have ha1 : 1 ≤ a := Nat.succ_le_of_lt ((Nat.cast_pos (α := ℝ)).mp (by linarith))
        have hb2 : b = 2 := by have : 1 < b := by exact_mod_cast (by linarith : (1 : ℝ) < b)
                               omega
        have hc1 : 1 ≤ c := Nat.succ_le_of_lt ((Nat.cast_pos (α := ℝ)).mp (by linarith))
        have ha1' : a = 1 := by omega
        have hc1' : c = 1 := by omega
        exact hq_ne (by subst ha1' hb2 hc1'; ext k; fin_cases k <;> norm_num [a₂])
    have hle : lo ≤ hi := fun j ↦ by fin_cases j <;> dsimp [lo, hi] <;> linarith
    refine ⟨fun hβne hmem ↦ ?_, ?_⟩
    · obtain ⟨_, hmemU⟩ := Finset.mem_erase.mp hmem; rw [hU3] at hmemU
      obtain ⟨a, b, c, ha, hb, hc, habc, hb_eq⟩ := (mem_invDasSet_iff (by decide : 0 < 2)).mp hmemU
      have h0 := congrFun hb_eq 0; have h1 := congrFun hb_eq 1; dsimp [b'] at h0 h1
      have hb2 : b = 2 := by exact_mod_cast (by linarith : (b : ℝ) = 2)
      have ha1 : 1 ≤ a := by exact_mod_cast (by linarith : (1 : ℝ) ≤ a)
      have ha2 : a < 2 := by exact_mod_cast (by linarith : (a : ℝ) < 2)
      have ha_eq : (a : ℝ) = 1 := by exact_mod_cast (by omega : a = 1)
      exact hβne (by linarith)
    · rw [hvMax_insert_sub_eq_volume_sdiff, hdeq, vol_box3' hle, Fin.prod_univ_three]
      dsimp [lo, hi]; ring
  have hzero := (hgain le_rfl zero_lt_one).2
  rw [show ![(1 + (0 : ℝ)) / 2, 1, (1 - (0 : ℝ)) / 2] = a₂ by ext j; fin_cases j <;> norm_num [a₂],
    Finset.insert_erase ha₂_mem] at hzero
  set a' : Fin 3 → ℝ := ![(1 + α) / 2, 1, (1 - α) / 2]
  have hU'_sub : ((insert a' (U.erase a₂) : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ⊆
      typeVIParetoFront := fun p hp ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hpB
    · exact mem_typeVIParetoFront_iff.mpr (Or.inr (Or.inl ⟨by dsimp [a']; linarith,
        by dsimp [a']; linarith, rfl, by dsimp [a']; ring⟩))
    · exact (typeVIUniformSet_subset_and_card (by omega : 2 ≤ 3)).1 (Finset.erase_subset _ _ hpB)
  rcases le_or_gt 0 α with hα0 | hα0
  · obtain ⟨ha'_not, hpos⟩ := hgain hα0 hαp
    exact ⟨hU'_sub, by rw [Finset.card_insert_of_notMem (ha'_not hαne),
        Finset.card_erase_of_mem ha₂_mem]; omega, by linarith, by nlinarith [sq_pos_iff.mpr hαne]⟩
  · obtain ⟨hβ_not, hβ⟩ := hgain (by linarith : 0 ≤ -α) (by linarith : -α < 1)
    have hsw_inv : Function.Involutive swap02 := fun _ ↦ fin3_ext6 rfl rfl rfl
    have hsw_U : U.image swap02 = U := by
      rw [hU3]; ext p; simp only [Finset.mem_image, mem_invDasSet_iff (by decide : 0 < 2)]
      refine ⟨fun ⟨_, ⟨a, b, c, ha, hb, hc, habc, rfl⟩, hp⟩ ↦
          ⟨c, b, a, hc, hb, ha, by omega, by rw [← hp]; ext j; fin_cases j <;> rfl⟩,
        fun ⟨a, b, c, ha, hb, hc, habc, hp⟩ ↦ ⟨![c / 2, b / 2, a / 2],
          ⟨c, b, a, hc, hb, ha, by omega, by ext j; fin_cases j <;> simp⟩,
          by rw [hp]; ext j; fin_cases j <;> simp [swap02]⟩⟩
    have hsw_a2 : swap02 a₂ = a₂ := by ext j; fin_cases j <;> simp [swap02, a₂]
    have hsw_B : (U.erase a₂).image swap02 = U.erase a₂ := by
      rw [Finset.image_erase hsw_inv.injective, hsw_U, hsw_a2]
    have hsw_a' : swap02 a' = ![(1 + -α) / 2, 1, (1 - -α) / 2] := by
      ext j; fin_cases j <;> simp [swap02, a']; ring
    have ha'_not : a' ∉ U.erase a₂ := fun hmem ↦
      hβ_not (by linarith) (hsw_B ▸ hsw_a' ▸ Finset.mem_image_of_mem swap02 hmem)
    have hhv : hvMax (insert a' (U.erase a₂)) ![r, r, r] = hvMax U ![r, r, r] - α ^ 2 / 8 := by
      rw [← hvMax_image_swap02 (insert a' (U.erase a₂)) r, Finset.image_insert, hsw_a', hsw_B]
      linarith
    exact ⟨hU'_sub, by rw [Finset.card_insert_of_notMem ha'_not,
        Finset.card_erase_of_mem ha₂_mem]; omega, hhv, by nlinarith [sq_pos_iff.mpr hαne]⟩

/-- Remark 3 connection to Section 4: `typeVIUniformSet 2` (`μ = 3`) for `r ≤ -1` and
`typeVIUniformSet 3` (`μ = 6`) for `r ≤ -1 / 2` are locally hypervolume-optimal on
`typeVIParetoFront` under the `(μ + 1)` selection scheme (`journal_version.tex:485-487`). -/
theorem remark_3_typeVI_small_mu_locally_optimal :
    let := Classical.decEq (Fin 3 → ℝ)
    (∀ r : ℝ, r ≤ -1 → IsLocallyHvOptimal typeVIParetoFront ![r, r, r] (typeVIUniformSet 2)) ∧
      (∀ r : ℝ, r ≤ -1 / 2 →
        IsLocallyHvOptimal typeVIParetoFront ![r, r, r] (typeVIUniformSet 3)) := by
  classical
  have hsubVI : typeVIParetoFront ⊆ typeVIIIParetoFront := fun p hp ↦ by
    rcases mem_typeVIParetoFront_iff.mp hp with h | h | h
    · exact mem_typeVIIIParetoFront_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp <;>
        exact ⟨by linarith, by linarith⟩, by linarith⟩
    · exact mem_typeVIIIParetoFront_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp <;>
        exact ⟨by linarith, by linarith⟩, by linarith⟩
    · exact mem_typeVIIIParetoFront_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp <;>
        exact ⟨by linarith, by linarith⟩, by linarith⟩
  have hm := remark_3_typeVI_small_mu
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hopt := (remark_5_typeVIII_ref_le 1 (by decide) r (by simpa using hr)).1
    rw [← hm.1] at hopt
    exact ⟨(typeVIUniformSet_subset_and_card (by decide)).1,
      fun p hp q hq ↦ hopt.2 p (hsubVI hp) q hq⟩
  · have hopt := (remark_5_typeVIII_ref_le 2 (by decide) r (by norm_num at hr ⊢; linarith)).1
    rw [← hm.2.2.1] at hopt
    exact ⟨(typeVIUniformSet_subset_and_card (by decide)).1,
      fun p hp q hq ↦ hopt.2 p (hsubVI hp) q hq⟩

end TypeVI

end Papers.arxiv_2104_09736
