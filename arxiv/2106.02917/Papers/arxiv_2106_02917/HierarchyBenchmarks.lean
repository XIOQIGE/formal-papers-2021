module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Govindan, Wei Xie, "On the
   Stratification of Product Portfolios", arXiv:2106.02917, https://arxiv.org/abs/2106.02917.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02917.Hierarchy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Table 2 Multi-Category Benchmark Verification

Concrete 30-item, 3-category (`P`, `Q`, `R`) portfolio verification matching every entry of
Table 2 in Section "Segmentation Along Product Hierarchy Dimensions" of Vikram Govindan and
Wei Xie, *On the Stratification of Product Portfolios* (`arXiv:2106.02917v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2106_02917.Table2Category`, `Papers.arxiv_2106_02917.table2Revenue`,
  `Papers.arxiv_2106_02917.table2Category`: concrete Table 2 portfolio and category map.
* `Papers.arxiv_2106_02917.table2Revenue_pos`,
  `Papers.arxiv_2106_02917.table2Revenue_antitone`,
  `Papers.arxiv_2106_02917.totalRevenue_table2Revenue`,
  `Papers.arxiv_2106_02917.table2_top6_cumShares`,
  `Papers.arxiv_2106_02917.table2_sliceRevenues`: revenue positivity, monotonicity, total,
  top-6 cumulative shares, and category totals.
* `Papers.arxiv_2106_02917.table2_multiPass_verification`,
  `Papers.arxiv_2106_02917.table2_gated_multiPass_verification`: formal verification of the
  unconditional `multiPassASet` and gated `multiPassTierASet` multi-pass illustrations at
  $t_a = 0.25$.
-/

public section

namespace Papers.arxiv_2106_02917

/-! ### Concrete Verification of the Table 2 Multi-Category Benchmark -/

/-- Three product categories `P`, `Q`, and `R` used in Table 2. -/
inductive Table2Category : Type | catP | catQ | catR deriving DecidableEq, Repr

/-- Concrete 30-item sorted positive-revenue portfolio matching every entry of Table 2. -/
def table2Revenue : Fin 30 → ℝ := fun i ↦
  if i.1 = 0 then 1000 else if i.1 = 1 then 950 else if i.1 = 2 then 900
  else if i.1 = 3 then 850 else if i.1 = 4 then 800 else if i.1 = 5 then 750
  else if i.1 < 11 then 640 else if i.1 < 21 then 630 else if i.1 < 29 then 585 else 570

/-- Product category assignment for `table2Revenue` matching Table 2. -/
def table2Category : Fin 30 → Table2Category := fun i ↦
  if i.1 < 4 then .catP else if i.1 = 4 then .catQ else if i.1 = 5 then .catR
  else if i.1 < 11 then .catQ else if i.1 < 21 then .catP else .catR

/-- Definitional unfolding of `table2Revenue`. -/
theorem table2Revenue_def (i : Fin 30) :
    table2Revenue i =
      if i.1 = 0 then 1000 else if i.1 = 1 then 950 else if i.1 = 2 then 900
      else if i.1 = 3 then 850 else if i.1 = 4 then 800 else if i.1 = 5 then 750
      else if i.1 < 11 then 640 else if i.1 < 21 then 630 else if i.1 < 29 then 585 else 570 := by
  rfl

/-- Definitional unfolding of `table2Category`. -/
theorem table2Category_def (i : Fin 30) :
    table2Category i =
      if i.1 < 4 then .catP else if i.1 = 4 then .catQ else if i.1 = 5 then .catR
      else if i.1 < 11 then .catQ else if i.1 < 21 then .catP else .catR := by
  rfl

/-- Every item in `table2Revenue` has strictly positive revenue. -/
theorem table2Revenue_pos (i : Fin 30) : 0 < table2Revenue i := by
  rw [table2Revenue_def]; split_ifs <;> norm_num

/-- `table2Revenue` is sorted in non-increasing order (`Antitone`). -/
theorem table2Revenue_antitone : Antitone table2Revenue := by
  have hstep : ∀ k : Fin 29, table2Revenue k.succ ≤ table2Revenue k.castSucc := fun k ↦ by
    fin_cases k <;> norm_num [table2Revenue]
  have haux : ∀ b a : Fin 30, a ≤ b → table2Revenue b ≤ table2Revenue a := fun b ↦ by
    induction b using Fin.induction with
    | zero =>
      intro a ha
      obtain rfl : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero ha)
      exact le_rfl
    | succ k ih =>
      intro a ha
      exact (eq_or_lt_of_le ha).elim (fun h ↦ h ▸ le_rfl)
        fun hlt ↦ (hstep k).trans (ih a (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hlt)))
  exact fun _ _ hij ↦ haux _ _ hij

private lemma table2_cumRevenue_top6 :
    cumRevenue table2Revenue 1 = 1000 ∧ cumRevenue table2Revenue 2 = 1950 ∧
      cumRevenue table2Revenue 3 = 2850 ∧ cumRevenue table2Revenue 4 = 3700 ∧
      cumRevenue table2Revenue 5 = 4500 ∧ cumRevenue table2Revenue 6 = 5250 := by
  have h0 : cumRevenue table2Revenue 0 = 0 := cumRevenue_zero _
  have h1 : cumRevenue table2Revenue 1 = 1000 := by
    rw [cumRevenue_succ (by omega), h0, table2Revenue_def]; norm_num
  have h2 : cumRevenue table2Revenue 2 = 1950 := by
    rw [cumRevenue_succ (by omega), h1, table2Revenue_def]; norm_num
  have h3 : cumRevenue table2Revenue 3 = 2850 := by
    rw [cumRevenue_succ (by omega), h2, table2Revenue_def]; norm_num
  have h4 : cumRevenue table2Revenue 4 = 3700 := by
    rw [cumRevenue_succ (by omega), h3, table2Revenue_def]; norm_num
  have h5 : cumRevenue table2Revenue 5 = 4500 := by
    rw [cumRevenue_succ (by omega), h4, table2Revenue_def]; norm_num
  have h6 : cumRevenue table2Revenue 6 = 5250 := by
    rw [cumRevenue_succ (by omega), h5, table2Revenue_def]; norm_num
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma sum_Ico_const_fin30 {a b : ℕ} (hb : b ≤ 30) (c : ℝ)
    (hval : ∀ i : Fin 30, a ≤ i.1 → i.1 < b → table2Revenue i = c) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 30 ↦ a ≤ i.1 ∧ i.1 < b), table2Revenue i =
      ((b - a : ℕ) : ℝ) * c := by
  have hmap : Finset.univ.filter (fun i : Fin 30 ↦ a ≤ i.1 ∧ i.1 < b) =
      (Finset.Ico a b).attach.map ⟨fun x ↦ ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hb⟩,
        fun _ _ h ↦ Subtype.ext (Fin.mk.inj_iff.mp h)⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
    exact ⟨fun hm ↦ ⟨i.1, hm, rfl⟩, fun ⟨_, hm, h⟩ ↦ h ▸ hm⟩
  rw [Finset.sum_congr rfl fun i hi ↦ hval i (Finset.mem_filter.mp hi).2.1
      (Finset.mem_filter.mp hi).2.2,
    Finset.sum_const, hmap, Finset.card_map, Finset.card_attach, Nat.card_Ico, nsmul_eq_mul]

/-- Exact total portfolio revenue of `table2Revenue` equals `20000`. -/
theorem totalRevenue_table2Revenue : totalRevenue table2Revenue = 20000 := by
  have hQ5 : ∑ i ∈ Finset.univ.filter (fun i : Fin 30 ↦ 6 ≤ i.1 ∧ i.1 < 11),
      table2Revenue i = 3200 := by
    rw [sum_Ico_const_fin30 (by omega) 640 fun i _ _ ↦ by
      rw [table2Revenue_def]; split_ifs <;> first | omega | rfl]; norm_num
  have hP10 : ∑ i ∈ Finset.univ.filter (fun i : Fin 30 ↦ 11 ≤ i.1 ∧ i.1 < 21),
      table2Revenue i = 6300 := by
    rw [sum_Ico_const_fin30 (by omega) 630 fun i _ _ ↦ by
      rw [table2Revenue_def]; split_ifs <;> first | omega | rfl]; norm_num
  have hR8 : ∑ i ∈ Finset.univ.filter (fun i : Fin 30 ↦ 21 ≤ i.1 ∧ i.1 < 29),
      table2Revenue i = 4680 := by
    rw [sum_Ico_const_fin30 (by omega) 585 fun i _ _ ↦ by
      rw [table2Revenue_def]; split_ifs <;> first | omega | rfl]; norm_num
  have hR1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 30 ↦ 29 ≤ i.1 ∧ i.1 < 30),
      table2Revenue i = 570 := by
    rw [sum_Ico_const_fin30 (by omega) 570 fun i _ _ ↦ by
      rw [table2Revenue_def]; split_ifs <;> first | omega | rfl]; norm_num
  have huniv : (Finset.univ : Finset (Fin 30)) =
      Finset.univ.filter (fun i : Fin 30 ↦ i.1 < 6) ∪
        Finset.univ.filter (fun i : Fin 30 ↦ 6 ≤ i.1 ∧ i.1 < 11) ∪
        Finset.univ.filter (fun i : Fin 30 ↦ 11 ≤ i.1 ∧ i.1 < 21) ∪
        Finset.univ.filter (fun i : Fin 30 ↦ 21 ≤ i.1 ∧ i.1 < 29) ∪
        Finset.univ.filter (fun i : Fin 30 ↦ 29 ≤ i.1 ∧ i.1 < 30) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  rw [totalRevenue_def, huniv,
    Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega),
    ← cumRevenue_def, table2_cumRevenue_top6.2.2.2.2.2, hQ5, hP10, hR8, hR1]
  norm_num

/-- Exact cumulative shares for the top six items of `table2Revenue`. -/
theorem table2_top6_cumShares :
    cumRevenueShare table2Revenue 1 = 0.05 ∧ cumRevenueShare table2Revenue 2 = 0.0975 ∧
      cumRevenueShare table2Revenue 3 = 0.1425 ∧ cumRevenueShare table2Revenue 4 = 0.185 ∧
      cumRevenueShare table2Revenue 5 = 0.225 ∧ cumRevenueShare table2Revenue 6 = 0.2625 := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := table2_cumRevenue_top6
  simp only [cumRevenueShare_def, totalRevenue_table2Revenue, hc1, hc2, hc3, hc4, hc5, hc6]
  norm_num

/-- Category slice revenues in `table2Revenue`: `P` totals `10000`, `Q` totals `4000`, and `R`
totals `6000`. -/
theorem table2_sliceRevenues :
    sliceRevenue table2Revenue (hierarchySlice table2Category .catP) = 10000 ∧
      sliceRevenue table2Revenue (hierarchySlice table2Category .catQ) = 4000 ∧
      sliceRevenue table2Revenue (hierarchySlice table2Category .catR) = 6000 := by
  have hP_set : hierarchySlice table2Category .catP =
      Finset.univ.filter (fun i : Fin 30 ↦ i.1 < 4) ∪
        Finset.univ.filter (fun i : Fin 30 ↦ 11 ≤ i.1 ∧ i.1 < 21) := by
    ext i; simp only [mem_hierarchySlice, table2Category_def, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]; split_ifs <;> simp <;> omega
  have hQ_set : hierarchySlice table2Category .catQ =
      {⟨4, by omega⟩} ∪ Finset.univ.filter (fun i : Fin 30 ↦ 6 ≤ i.1 ∧ i.1 < 11) := by
    ext i; simp only [mem_hierarchySlice, table2Category_def, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    split_ifs <;> simp <;> omega
  have hR_set : hierarchySlice table2Category .catR = {⟨5, by omega⟩} ∪
      Finset.univ.filter (fun i : Fin 30 ↦ 21 ≤ i.1 ∧ i.1 < 29) ∪
      Finset.univ.filter (fun i : Fin 30 ↦ 29 ≤ i.1 ∧ i.1 < 30) := by
    ext i; simp only [mem_hierarchySlice, table2Category_def, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    split_ifs <;> simp <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [sliceRevenue_def, hP_set, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp at h1 h2; omega), ← cumRevenue_def, table2_cumRevenue_top6.2.2.2.1,
      sum_Ico_const_fin30 (by omega) 630 fun i _ _ ↦ by
        rw [table2Revenue_def]; split_ifs <;> first | omega | rfl]; norm_num
  · rw [sliceRevenue_def, hQ_set, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp [Fin.ext_iff] at h1 h2; omega), Finset.sum_singleton,
      sum_Ico_const_fin30 (by omega) 640 fun i _ _ ↦ by
        rw [table2Revenue_def]; split_ifs <;> first | omega | rfl, table2Revenue_def]; norm_num
  · rw [sliceRevenue_def, hR_set,
      Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp [Fin.ext_iff] at h1 h2; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp [Fin.ext_iff] at h1 h2; omega),
      Finset.sum_singleton, sum_Ico_const_fin30 (by omega) 585 fun i _ _ ↦ by
        rw [table2Revenue_def]; split_ifs <;> first | omega | rfl,
      sum_Ico_const_fin30 (by omega) 570 fun i _ _ ↦ by
        rw [table2Revenue_def]; split_ifs <;> first | omega | rfl, table2Revenue_def]; norm_num

private lemma table2_pass1_iff (i : Fin 30) :
    i ∈ sliceAClassSet table2Revenue Finset.univ 0.25 ↔ i.1 < 6 := by
  obtain ⟨_, _, _, _, hs5, hs6⟩ := table2_top6_cumShares
  rw [mem_sliceAClassSet_iff]; simp only [Finset.mem_univ, true_and, sliceCumShare_univ]
  exact ⟨fun hlt ↦ by
      by_contra hge
      have := cumRevenueShare_mono
        (fun k ↦ le_of_lt (table2Revenue_pos k)) (show 6 ≤ i.1 by omega)
      linarith,
    fun hi6 ↦ by
      have := cumRevenueShare_mono
        (fun k ↦ le_of_lt (table2Revenue_pos k)) (show i.1 ≤ 5 by omega)
      linarith⟩

private lemma table2_pass1_inters :
    (hierarchySlice table2Category .catP ∩ sliceAClassSet table2Revenue Finset.univ 0.25 =
        Finset.univ.filter fun i : Fin 30 ↦ i.1 < 4) ∧
      (hierarchySlice table2Category .catQ ∩ sliceAClassSet table2Revenue Finset.univ 0.25 =
        {⟨4, by omega⟩}) ∧
      (hierarchySlice table2Category .catR ∩ sliceAClassSet table2Revenue Finset.univ 0.25 =
        {⟨5, by omega⟩}) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;>
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ,
      true_and, table2_pass1_iff, mem_hierarchySlice, table2Category_def, Fin.ext_iff]
  · exact ⟨fun ⟨hc, hi6⟩ ↦ by interval_cases h : i.1 <;> simp_all,
      fun hi4 ↦ ⟨by simp [hi4], by omega⟩⟩
  · exact ⟨fun ⟨hc, hi6⟩ ↦ by interval_cases h : i.1 <;> simp_all,
      fun h4 ↦ by rw [h4]; norm_num⟩
  · exact ⟨fun ⟨hc, hi6⟩ ↦ by interval_cases h : i.1 <;> simp_all,
      fun h5 ↦ by rw [h5]; norm_num⟩

/-- Formal verification of the Table 2 multi-pass illustration at $t_a = 0.25$ via
`multiPassASet`. -/
theorem table2_multiPass_verification :
    let pass1 := sliceAClassSet table2Revenue Finset.univ 0.25
    let sliceP := hierarchySlice table2Category .catP
    let sliceQ := hierarchySlice table2Category .catQ
    let pass2 := multiPassASet table2Revenue [(Finset.univ, 0.25), (sliceQ, 0.25)]
    (∀ i : Fin 30, i ∈ pass1 ↔ i.1 < 6) ∧
      sliceAShare table2Revenue sliceQ pass1 = 0.2 ∧
      IsSliceUnderRepresented table2Revenue sliceQ pass1 0.25 ∧
      pass1 ⊂ pass2 ∧ ¬ IsSliceUnderRepresented table2Revenue sliceQ pass2 0.25 ∧
      sliceAShare table2Revenue sliceP pass1 = 0.37 ∧
      pass1 ∪ sliceAClassSet table2Revenue sliceP 0.25 = pass1 := by
  dsimp only
  set pass1 := sliceAClassSet table2Revenue Finset.univ 0.25
  set sliceP := hierarchySlice table2Category .catP
  set sliceQ := hierarchySlice table2Category .catQ
  set pass2 := multiPassASet table2Revenue [(Finset.univ, 0.25), (sliceQ, 0.25)]
  have hRQ_pos : 0 < sliceRevenue table2Revenue sliceQ := by
    rw [table2_sliceRevenues.2.1]; norm_num
  obtain ⟨hP_inter, hQ_inter, _⟩ := table2_pass1_inters
  have hQ_share : sliceAShare table2Revenue sliceQ pass1 = 0.2 := by
    rw [sliceAShare_def, hQ_inter, Finset.sum_singleton, table2_sliceRevenues.2.1,
      table2Revenue_def]; norm_num
  have hQ_under : IsSliceUnderRepresented table2Revenue sliceQ pass1 0.25 := by
    rw [isSliceUnderRepresented_iff_div hRQ_pos, hQ_share]; norm_num
  have hpass2_eq : pass2 = pass1 ∪ sliceAClassSet table2Revenue sliceQ 0.25 := by
    rw [show pass2 = multiPassASet table2Revenue [(Finset.univ, 0.25), (sliceQ, 0.25)] from rfl,
      multiPassASet_cons, multiPassASet_cons, multiPassASet_nil, Finset.union_empty]
  have hQ_ne : sliceQ.Nonempty := ⟨⟨4, by omega⟩, by simp [sliceQ, table2Category_def]⟩
  have hP_share : sliceAShare table2Revenue sliceP pass1 = 0.37 := by
    rw [sliceAShare_def, hP_inter, table2_sliceRevenues.1, ← cumRevenue_def,
      table2_cumRevenue_top6.2.2.2.1]; norm_num
  have hdownP : ∀ i ∈ sliceP, ∀ j ∈ sliceP, i ≤ j → j ∈ pass1 → i ∈ pass1 := fun i _ j _ hij hj ↦
    (table2_pass1_iff i).mpr (Nat.lt_of_le_of_lt hij ((table2_pass1_iff j).mp hj))
  exact ⟨table2_pass1_iff, hQ_share, hQ_under, hpass2_eq ▸ (underRepresented_slice_adds_classA hQ_ne
      (fun i _ ↦ table2Revenue_pos i) (by norm_num) hQ_under).2,
    not_isSliceUnderRepresented_multiPassASet (by simp)
      (fun i _ ↦ le_of_lt (table2Revenue_pos i)) (by norm_num), hP_share,
    (overRepresented_slice_no_additional_classA hdownP (fun i _ ↦ table2Revenue_pos i)
      (by rw [hP_share]; norm_num)).2⟩

/-- Verification of the under-representation-gated `multiPassTierASet` on Table 2 at
$t_a = 0.25$. -/
theorem table2_gated_multiPass_verification :
    let T₀ := sliceAClassSet table2Revenue Finset.univ 0.25
    let Pcat := Finpartition.ker table2Category
    let sliceP := hierarchySlice table2Category .catP
    let sliceQ := hierarchySlice table2Category .catQ
    let sliceR := hierarchySlice table2Category .catR
    let Tgated := multiPassTierASet table2Revenue 0.25 T₀ [Pcat]
    sliceP ∈ Pcat.parts ∧ sliceQ ∈ Pcat.parts ∧ sliceR ∈ Pcat.parts ∧
      ¬ IsSliceUnderRepresented table2Revenue sliceP T₀ 0.25 ∧
      IsSliceUnderRepresented table2Revenue sliceQ T₀ 0.25 ∧
      IsSliceUnderRepresented table2Revenue sliceR T₀ 0.25 ∧
      Tgated ∩ sliceP = T₀ ∩ sliceP ∧ T₀ ∩ sliceQ ⊂ Tgated ∩ sliceQ ∧
      T₀ ∩ sliceR ⊂ Tgated ∩ sliceR ∧ T₀ ⊂ Tgated ∧
      ∀ S ∈ Pcat.parts, ¬ IsSliceUnderRepresented table2Revenue S Tgated 0.25 := by
  dsimp only
  set T₀ := sliceAClassSet table2Revenue Finset.univ 0.25
  set Pcat := Finpartition.ker table2Category
  set sliceP := hierarchySlice table2Category .catP
  set sliceQ := hierarchySlice table2Category .catQ
  set sliceR := hierarchySlice table2Category .catR
  set Tgated := multiPassTierASet table2Revenue 0.25 T₀ [Pcat]
  have hP_part : sliceP ∈ Pcat.parts := (mem_parts_ker_iff_hierarchySlice table2Category _).mpr
    ⟨.catP, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [table2Category_def]⟩,
      rfl⟩
  have hQ_part : sliceQ ∈ Pcat.parts := (mem_parts_ker_iff_hierarchySlice table2Category _).mpr
    ⟨.catQ, Finset.mem_image.mpr ⟨⟨4, by omega⟩, Finset.mem_univ _, by simp [table2Category_def]⟩,
      rfl⟩
  have hR_part : sliceR ∈ Pcat.parts := (mem_parts_ker_iff_hierarchySlice table2Category _).mpr
    ⟨.catR, Finset.mem_image.mpr ⟨⟨5, by omega⟩, Finset.mem_univ _, by simp [table2Category_def]⟩,
      rfl⟩
  obtain ⟨hP_inter, hQ_inter, hR_inter⟩ := table2_pass1_inters
  obtain ⟨hrevP, hrevQ, hrevR⟩ := table2_sliceRevenues
  have hP_not : ¬ IsSliceUnderRepresented table2Revenue sliceP T₀ 0.25 := by
    rw [isSliceUnderRepresented_iff, hP_inter, hrevP, ← cumRevenue_def,
      table2_cumRevenue_top6.2.2.2.1]; norm_num
  have hQ_under : IsSliceUnderRepresented table2Revenue sliceQ T₀ 0.25 := by
    rw [isSliceUnderRepresented_iff, hQ_inter, Finset.sum_singleton, hrevQ,
      table2Revenue_def]; norm_num
  have hR_under : IsSliceUnderRepresented table2Revenue sliceR T₀ 0.25 := by
    rw [isSliceUnderRepresented_iff, hR_inter, Finset.sum_singleton, hrevR,
      table2Revenue_def]; norm_num
  have hr0 : ∀ i : Fin 30, 0 ≤ table2Revenue i := fun i ↦ le_of_lt (table2Revenue_pos i)
  have hQ_ssub : T₀ ∩ sliceQ ⊂ Tgated ∩ sliceQ := tierA_inter_slice_ssubset_of_underRepresented
    table2Revenue hr0 (by norm_num) T₀ (List.mem_singleton_self Pcat) hQ_part hQ_under
  exact ⟨hP_part, hQ_part, hR_part, hP_not, hQ_under, hR_under,
    by simpa [Tgated, multiPassTierASet_cons, multiPassTierASet_nil] using
      tierA_inter_slice_eq_of_not_underRepresented table2Revenue 0.25 T₀ hP_part hP_not,
    hQ_ssub, tierA_inter_slice_ssubset_of_underRepresented table2Revenue hr0 (by norm_num) T₀
      (List.mem_singleton_self Pcat) hR_part hR_under,
    Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_multiPassTierASet table2Revenue 0.25 T₀ [Pcat], fun heq ↦ hQ_ssub.ne (by rw [heq])⟩,
    fun S hS ↦ not_isSliceUnderRepresented_multiPassTierASet table2Revenue hr0 (by norm_num)
      T₀ (List.mem_singleton_self Pcat) hS⟩

end Papers.arxiv_2106_02917

end
