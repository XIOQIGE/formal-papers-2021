module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Order Statistics, Top-`k` Subsets, and Clamped Decision Operators

Descending order statistics, sorting permutations, extended `EReal` boundary conventions,
top-`k` index subsets, positive entry counts, threshold/gap equivalences, and clamped top-`k`
decision operators for finite real vectors `x : Fin M → ℝ`, formalizing the order-statistic
and decision machinery of Aristomenis Tsopelakos and Georgios Fellouris,
*Sequential anomaly detection under sampling constraints* (`arXiv:2111.09989`), under standard
Lean axioms.

## Main declarations

* **Descending sort permutation and finite order statistics**: `orderPerm`, `orderPerm_def`,
  `orderPerm_antitone`, `orderPerm_stable`, `orderPerm_eq_iff`, `measurableSet_orderPerm_eq`,
  `measurable_orderPerm`, `measurable_orderPerm_apply`, `measurable_orderPerm_symm_apply`,
  `orderStat`, `orderStat_def`, `orderStat_antitone`, `orderStat_orderPerm_symm`, `sum_orderStat`,
  `measurable_orderStat`.
* **Extended 1-indexed order statistics**: `orderStatEReal`, `orderStatEReal_def`,
  `orderStatEReal_zero`, `orderStatEReal_of_mem`, `orderStatEReal_of_gt`,
  `orderStatEReal_succ_self`, `orderStatEReal_coe_succ`, `orderStatEReal_antitone`,
  `measurable_orderStatEReal`, `measurable_orderStatEReal_sub_succ`.
* **Top-`k` subsets and positive counts**: `topK`, `topK_def`, `topK_zero`, `topK_of_ge`,
  `topK_mono`, `card_topK_eq_min`, `card_topK`, `nonempty_topK`, `mem_topK_iff`,
  `orderPerm_mem_topK_iff`, `orderPerm_pred_mem_topK`, `orderPerm_notMem_topK`,
  `le_of_mem_topK_of_notMem`, `topK_eq_of_strict_sep`, `topK_ne_of_exists_le`, `measurable_topK`,
  `posCount`, `posCount_def`, `posCount_le`, `measurable_posCount`,
  `topK_posCount_eq_filter_pos`, `pos_of_mem_topK_of_le_posCount`,
  `nonpos_of_notMem_topK_of_posCount_le`.
* **Threshold and gap characterizations**: `orderStat_le_of_mem_topK`, `orderStat_eq_inf'_topK`,
  `le_orderStat_of_notMem_topK`, `ge_orderStat_iff_forall_topK`,
  `orderStat_le_iff_forall_compl_topK`, `gap_ge_iff_forall`, `gap_ge_of_set_sep`,
  `posCount_le_of_orderStat_le_zero`, `le_posCount_of_pos_orderStat`,
  `ge_orderStatEReal_iff_forall_topK`, `orderStatEReal_succ_le_iff_forall_compl_topK`,
  `ereal_gap_ge_iff_forall`, `ereal_gap_ge_of_set_sep`,
  `posCount_le_of_orderStatEReal_succ_le_zero`, `le_posCount_of_pos_orderStatEReal`.
* **Clamped top-`k` decision operator**: `clampedTopK`, `clampedTopK_def`, `card_clampedTopK`,
  `clampedTopK_card_mem`, `clampedTopK_self`, `clampedTopK_eq_topK_of_eq`,
  `clampedTopK_eq_filter_pos_of_zero_M`, `clampedTopK_eq_filter_pos_of_mem`,
  `clampedTopK_eq_topK_of_posCount_le`, `clampedTopK_eq_topK_of_le_posCount`,
  `pos_of_mem_clampedTopK_of_lt_card`, `pos_of_mem_clampedTopK_of_card_eq_u`,
  `nonpos_of_notMem_clampedTopK_of_card_lt`, `nonpos_of_notMem_clampedTopK_of_card_eq_l`,
  `exists_nonpos_or_exists_pos_of_clampedTopK_ne`,
  `exists_nonpos_or_exists_diff_nonpos_of_clampedTopK_ne`,
  `exists_pos_or_exists_diff_nonpos_of_clampedTopK_ne`, `measurable_clampedTopK`.

## Source correspondence

* `arxiv.tex`:
  - Section 3.1 (lines 251–265): `orderPerm`, `orderStat`, `posCount`, `orderStatEReal`.
  - Section 3.2 (`\label{subsec:stop_deci}`, lines 270–300): `topK`, `clampedTopK`, threshold
    and gap
    equivalences.
  - Section 3.3 & Appendix B:
    `clampedTopK` failure characterizations.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2111_09989

/-! ### Descending sort permutation and finite order statistics -/

/-- Stable descending sort permutation of `x : Fin M → ℝ`, breaking ties by increasing index. -/
noncomputable def orderPerm {M : ℕ} (x : Fin M → ℝ) : Equiv.Perm (Fin M) := Tuple.sortDesc x

/-- Definitional unfolding of `orderPerm`. -/
theorem orderPerm_def {M : ℕ} (x : Fin M → ℝ) : orderPerm x = Tuple.sortDesc x := by rfl

/-- Composing `x` with `orderPerm x` produces a nonincreasing tuple. -/
theorem orderPerm_antitone {M : ℕ} (x : Fin M → ℝ) : Antitone (x ∘ orderPerm x) :=
  Tuple.antitone_sortDesc x

/-- `orderPerm x` breaks ties stably by increasing index. -/
theorem orderPerm_stable {M : ℕ} (x : Fin M → ℝ) {a b : Fin M} (hab : a ≤ b)
    (heq : x (orderPerm x a) = x (orderPerm x b)) : orderPerm x a ≤ orderPerm x b :=
  Tuple.isStable_sortDesc x hab heq

/-- Exact pairwise characterization of `orderPerm x = σ` via strict decrease or tie-breaking. -/
theorem orderPerm_eq_iff {M : ℕ} {x : Fin M → ℝ} {σ : Equiv.Perm (Fin M)} :
    orderPerm x = σ ↔
      ∀ a b : Fin M, a < b → x (σ b) < x (σ a) ∨ (x (σ b) = x (σ a) ∧ σ a < σ b) := by
  rw [eq_comm, orderPerm_def, Tuple.eq_sortDesc_iff]
  refine ⟨fun ⟨hanti, hstab⟩ a b hab ↦ ?_, fun h ↦ ⟨antitone_iff_forall_lt.mpr fun a b hab ↦ ?_,
    fun a b hab heq ↦ ?_⟩⟩
  · rcases (hanti hab.le).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, lt_of_le_of_ne (hstab hab.le heq.symm) (σ.injective.ne hab.ne)⟩
  · rcases h a b hab with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]
  · rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · rcases h a b hlt with hlt' | ⟨_, hσ⟩
      · exact absurd heq.symm hlt'.ne
      · exact hσ.le

/-- For measurable coordinate functions `X i`, the level set `{ω | orderPerm (X · ω) = σ}` is
measurable for every permutation `σ`. -/
theorem measurableSet_orderPerm_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {X : Fin M → Ω → ℝ} (hX : ∀ i, Measurable[mΩ] (X i)) (σ : Equiv.Perm (Fin M)) :
    MeasurableSet[mΩ] {ω | orderPerm (fun i ↦ X i ω) = σ} := by
  let _ : MeasurableSpace Ω := mΩ
  have heq : {ω | orderPerm (fun i ↦ X i ω) = σ} =
      ⋂ p : {p : Fin M × Fin M // p.1 < p.2},
        if σ p.1.1 < σ p.1.2 then {ω | X (σ p.1.2) ω ≤ X (σ p.1.1) ω}
        else {ω | X (σ p.1.2) ω < X (σ p.1.1) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, orderPerm_eq_iff, Set.mem_iInter, Subtype.forall, Prod.forall]
    refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
    · have hab' := h a b hab
      split_ifs with hσ
      · simp only [Set.mem_ofPred_eq]
        rcases hab' with hlt | ⟨heq', _⟩ <;> [exact hlt.le; exact heq'.le]
      · simp only [Set.mem_ofPred_eq]
        rcases hab' with hlt | ⟨_, hσ'⟩
        · exact hlt
        · exact absurd hσ' hσ
    · have hab' := h a b hab
      split_ifs at hab' with hσ
      · simp only [Set.mem_ofPred_eq] at hab'
        rcases hab'.lt_or_eq with hlt | heq' <;> [exact Or.inl hlt; exact Or.inr ⟨heq', hσ⟩]
      · simp only [Set.mem_ofPred_eq] at hab'
        exact Or.inl hab'
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ ?_
  split_ifs
  · exact measurableSet_le (hX (σ p.1.2)) (hX (σ p.1.1))
  · exact measurableSet_lt (hX (σ p.1.2)) (hX (σ p.1.1))

private lemma measurable_comp_orderPerm {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {M : ℕ} {X : Fin M → Ω → ℝ} (hX : ∀ i, Measurable[mΩ] (X i))
    (g : Equiv.Perm (Fin M) → α) :
    Measurable[mΩ] (fun ω ↦ g (orderPerm (fun i ↦ X i ω))) := by
  let _ : MeasurableSpace Ω := mΩ
  intro s _
  have hpre : (fun ω ↦ g (orderPerm (fun i ↦ X i ω))) ⁻¹' s =
      ⋃ (σ : Equiv.Perm (Fin M)) (_ : g σ ∈ s), {ω | orderPerm (fun i ↦ X i ω) = σ} := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun σ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_orderPerm_eq hX σ

/-- Measurability of the sorting permutation `ω ↦ orderPerm (fun i ↦ X i ω)` into any measurable
space structure on `Equiv.Perm (Fin M)`. -/
theorem measurable_orderPerm {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {mP : MeasurableSpace (Equiv.Perm (Fin M))} {X : Fin M → Ω → ℝ}
    (hX : ∀ i, Measurable[mΩ] (X i)) :
    @Measurable Ω (Equiv.Perm (Fin M)) mΩ mP (fun ω ↦ orderPerm (fun i ↦ X i ω)) := by
  let _ := mP
  exact measurable_comp_orderPerm hX id

/-- Measurability of the `r`-th sorted index `ω ↦ orderPerm (fun i ↦ X i ω) r`. -/
theorem measurable_orderPerm_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {X : Fin M → Ω → ℝ} (hX : ∀ i, Measurable[mΩ] (X i)) (r : Fin M) :
    Measurable[mΩ] (fun ω ↦ orderPerm (fun i ↦ X i ω) r) :=
  measurable_comp_orderPerm hX (fun σ ↦ σ r)

/-- Measurability of the rank `ω ↦ (orderPerm (fun i ↦ X i ω)).symm i` of coordinate `i`. -/
theorem measurable_orderPerm_symm_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {X : Fin M → Ω → ℝ} (hX : ∀ i, Measurable[mΩ] (X i)) (i : Fin M) :
    Measurable[mΩ] (fun ω ↦ (orderPerm (fun i ↦ X i ω)).symm i) :=
  measurable_comp_orderPerm hX (fun σ ↦ σ.symm i)

/-- Descending `0`-indexed order statistic `x (orderPerm x k)` for `k : Fin M`. -/
noncomputable def orderStat {M : ℕ} (x : Fin M → ℝ) (k : Fin M) : ℝ := x (orderPerm x k)

/-- Definitional unfolding of `orderStat`. -/
theorem orderStat_def {M : ℕ} (x : Fin M → ℝ) (k : Fin M) :
    orderStat x k = x (orderPerm x k) := by rfl

/-- `orderStat x` is nonincreasing in `k : Fin M`. -/
theorem orderStat_antitone {M : ℕ} (x : Fin M → ℝ) : Antitone (orderStat x) := orderPerm_antitone x

/-- Evaluating `orderStat x` at the rank `(orderPerm x).symm i` recovers `x i`. -/
@[simp]
theorem orderStat_orderPerm_symm {M : ℕ} (x : Fin M → ℝ) (i : Fin M) :
    orderStat x ((orderPerm x).symm i) = x i := by simp [orderStat_def]

/-- Summing all descending order statistics equals summing the original coordinates. -/
theorem sum_orderStat {M : ℕ} (x : Fin M → ℝ) :
    ∑ k : Fin M, orderStat x k = ∑ i : Fin M, x i := Equiv.sum_comp (orderPerm x) x

/-- Measurability of the `k`-th descending order statistic `ω ↦ orderStat (fun i ↦ X i ω) k`. -/
theorem measurable_orderStat {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {X : Fin M → Ω → ℝ} (hX : ∀ i, Measurable[mΩ] (X i)) (k : Fin M) :
    Measurable[mΩ] (fun ω ↦ orderStat (fun i ↦ X i ω) k) := by
  let _ : MeasurableSpace Ω := mΩ
  intro s hs
  have hpre : (fun ω ↦ orderStat (fun i ↦ X i ω) k) ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin M), {ω | orderPerm (fun i ↦ X i ω) = σ} ∩ (X (σ k) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, orderStat_def, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨orderPerm (fun i ↦ X i ω), rfl, h⟩, fun ⟨σ, hσ, h⟩ ↦ hσ.symm ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun σ ↦ (measurableSet_orderPerm_eq hX σ).inter (hX (σ k) hs)

/-! ### Extended 1-indexed order statistics in `EReal` -/

/-- Extended `1`-indexed descending order statistics: `⊤` at `k = 0`, `orderStat x ⟨k - 1, _⟩`
for `1 ≤ k ≤ M`, and `⊥` for `k > M`. -/
noncomputable def orderStatEReal {M : ℕ} (x : Fin M → ℝ) (k : ℕ) : EReal :=
  if hk0 : k = 0 then ⊤ else if hkM : k ≤ M then (orderStat x ⟨k - 1, by omega⟩ : EReal) else ⊥

/-- Definitional unfolding of `orderStatEReal`. -/
theorem orderStatEReal_def {M : ℕ} (x : Fin M → ℝ) (k : ℕ) :
    orderStatEReal x k =
      if hk0 : k = 0 then ⊤
      else if hkM : k ≤ M then (orderStat x ⟨k - 1, by omega⟩ : EReal) else ⊥ := by rfl

/-- Boundary value `orderStatEReal x 0 = ⊤`. -/
@[simp]
theorem orderStatEReal_zero {M : ℕ} (x : Fin M → ℝ) : orderStatEReal x 0 = ⊤ := by
  simp [orderStatEReal_def]

/-- For `1 ≤ k ≤ M`, `orderStatEReal x k` coerces `orderStat x ⟨k - 1, _⟩`. -/
theorem orderStatEReal_of_mem {M : ℕ} (x : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    orderStatEReal x k = (orderStat x ⟨k - 1, by omega⟩ : EReal) := by
  have hk0 : k ≠ 0 := by omega
  simp [orderStatEReal_def, hk0, hkM]

/-- For `M < k`, `orderStatEReal x k = ⊥`. -/
theorem orderStatEReal_of_gt {M : ℕ} (x : Fin M → ℝ) {k : ℕ} (hk : M < k) :
    orderStatEReal x k = ⊥ := by
  have hk0 : k ≠ 0 := by omega
  have hnot : ¬ k ≤ M := by omega
  simp [orderStatEReal_def, hk0, hnot]

/-- Boundary value `orderStatEReal x (M + 1) = ⊥`. -/
@[simp]
theorem orderStatEReal_succ_self {M : ℕ} (x : Fin M → ℝ) : orderStatEReal x (M + 1) = ⊥ :=
  orderStatEReal_of_gt x (Nat.lt_succ_self M)

/-- Evaluating `orderStatEReal` at `k.val + 1` coerces `orderStat x k`. -/
@[simp]
theorem orderStatEReal_coe_succ {M : ℕ} (x : Fin M → ℝ) (k : Fin M) :
    orderStatEReal x (k.val + 1) = (orderStat x k : EReal) := by
  rw [orderStatEReal_of_mem x (Nat.le_add_left 1 k.val) (Nat.succ_le_of_lt k.isLt)]; congr 2

/-- `orderStatEReal x` is nonincreasing across all `k : ℕ`. -/
theorem orderStatEReal_antitone {M : ℕ} (x : Fin M → ℝ) : Antitone (orderStatEReal x) := by
  intro a b hab
  by_cases ha0 : a = 0
  · subst ha0; simp
  · by_cases hbM : b ≤ M
    · rw [orderStatEReal_of_mem x (by omega) (hab.trans hbM),
        orderStatEReal_of_mem x (by omega) hbM, EReal.coe_le_coe_iff]
      exact orderStat_antitone x (Fin.mk_le_mk.mpr (by omega))
    · rw [orderStatEReal_of_gt x (lt_of_not_ge hbM)]; exact bot_le

/-- Measurability of `ω ↦ orderStatEReal (fun i ↦ X i ω) k` for every `k : ℕ`. -/
theorem measurable_orderStatEReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {X : Fin M → Ω → ℝ} (hX : ∀ i, Measurable[mΩ] (X i)) (k : ℕ) :
    Measurable[mΩ] (fun ω ↦ orderStatEReal (fun i ↦ X i ω) k) := by
  let _ : MeasurableSpace Ω := mΩ
  by_cases hk0 : k = 0
  · subst hk0; simp only [orderStatEReal_zero]; exact measurable_const
  · by_cases hkM : k ≤ M
    · simp only [orderStatEReal_of_mem _ (by omega : 1 ≤ k) hkM]
      exact (measurable_orderStat hX ⟨k - 1, by omega⟩).coe_real_ereal
    · simp only [orderStatEReal_of_gt _ (lt_of_not_ge hkM)]; exact measurable_const

/-- Measurability of the extended gap
`ω ↦ orderStatEReal (X · ω) k - orderStatEReal (X · ω) (k + 1)`. -/
theorem measurable_orderStatEReal_sub_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {X : Fin M → Ω → ℝ} (hX : ∀ i, Measurable[mΩ] (X i)) (k : ℕ) :
    Measurable[mΩ] (fun ω ↦
      orderStatEReal (fun i ↦ X i ω) k - orderStatEReal (fun i ↦ X i ω) (k + 1)) := by
  let _ : MeasurableSpace Ω := mΩ
  by_cases hk0 : k = 0
  · subst hk0
    have htop : ∀ x : Fin M → ℝ, orderStatEReal x 0 - orderStatEReal x 1 = ⊤ := fun x ↦ by
      by_cases hM : 1 ≤ M
      · rw [orderStatEReal_zero, orderStatEReal_of_mem x le_rfl hM, EReal.top_sub_coe]
      · rw [orderStatEReal_zero, orderStatEReal_of_gt x (by omega), EReal.top_sub_bot]
    simp_rw [htop]; exact measurable_const
  · by_cases hkM : k < M
    · have hsub : ∀ x : Fin M → ℝ, orderStatEReal x k - orderStatEReal x (k + 1) =
          ((orderStat x ⟨k - 1, by omega⟩ - orderStat x ⟨k, hkM⟩ : ℝ) : EReal) := fun x ↦ by
        rw [orderStatEReal_of_mem x (by omega) hkM.le,
          orderStatEReal_of_mem x (by omega) (Nat.succ_le_of_lt hkM), ← EReal.coe_sub]; rfl
      simp_rw [hsub]
      exact ((measurable_orderStat hX ⟨k - 1, by omega⟩).sub
        (measurable_orderStat hX ⟨k, hkM⟩)).coe_real_ereal
    · rcases (not_lt.mp hkM).eq_or_lt with rfl | hgt
      · have htop : ∀ x : Fin M → ℝ, orderStatEReal x M - orderStatEReal x (M + 1) = ⊤ :=
          fun x ↦ by
            rw [orderStatEReal_of_mem x (by omega) le_rfl, orderStatEReal_succ_self,
              EReal.coe_sub_bot]
        simp_rw [htop]; exact measurable_const
      · have hgt' : ∀ x : Fin M → ℝ, orderStatEReal x k - orderStatEReal x (k + 1) = ⊥ - ⊥ :=
          fun x ↦ by rw [orderStatEReal_of_gt x hgt, orderStatEReal_of_gt x (by omega)]
        simp_rw [hgt']; exact measurable_const

/-! ### Top-`k` subset `topK` and positive entry count `posCount` -/

/-- Set of the `k` top-ranked indices `{orderPerm x r | r < k}` of `x : Fin M → ℝ`. -/
noncomputable def topK {M : ℕ} (x : Fin M → ℝ) (k : ℕ) : Finset (Fin M) :=
  (Finset.univ.filter fun r : Fin M ↦ r.val < k).image (orderPerm x)

/-- Definitional unfolding of `topK`. -/
theorem topK_def {M : ℕ} (x : Fin M → ℝ) (k : ℕ) :
    topK x k = (Finset.univ.filter fun r : Fin M ↦ r.val < k).image (orderPerm x) := by rfl

/-- `topK x 0` is empty. -/
@[simp]
theorem topK_zero {M : ℕ} (x : Fin M → ℝ) : topK x 0 = ∅ := by simp [topK_def]

/-- When `M ≤ k`, `topK x k` is all of `Finset.univ`. -/
@[simp]
theorem topK_of_ge {M : ℕ} (x : Fin M → ℝ) {k : ℕ} (hk : M ≤ k) : topK x k = Finset.univ := by
  ext i
  simp only [topK_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨(orderPerm x).symm i, ((orderPerm x).symm i).isLt.trans_le hk, by simp⟩

/-- `topK x` is monotone with respect to `k`. -/
theorem topK_mono {M : ℕ} (x : Fin M → ℝ) : Monotone (topK x) := by
  intro k₁ k₂ hk i hi
  rw [topK_def, Finset.mem_image] at hi ⊢
  rcases hi with ⟨r, hr, rfl⟩
  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.trans_le hk⟩, rfl⟩

/-- Membership in `topK x k` holds iff the rank `(orderPerm x).symm i` is strictly below `k`. -/
theorem mem_topK_iff {M : ℕ} {x : Fin M → ℝ} {k : ℕ} {i : Fin M} :
    i ∈ topK x k ↔ ((orderPerm x).symm i).val < k := by
  rw [topK_def, Finset.mem_image]
  refine ⟨fun ⟨r, hr, hri⟩ ↦ ?_, fun h ↦ ⟨(orderPerm x).symm i, ?_, by simp⟩⟩
  · subst hri; simpa using (Finset.mem_filter.mp hr).2
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

/-- The `r`-th sorted index belongs to `topK x k` iff `r.val < k`. -/
@[simp]
theorem orderPerm_mem_topK_iff {M : ℕ} (x : Fin M → ℝ) {k : ℕ} {r : Fin M} :
    orderPerm x r ∈ topK x k ↔ r.val < k := by simp [mem_topK_iff]

/-- For `1 ≤ k ≤ M`, the `(k - 1)`-th sorted index belongs to `topK x k`. -/
theorem orderPerm_pred_mem_topK {M : ℕ} (x : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    orderPerm x ⟨k - 1, by omega⟩ ∈ topK x k := by rw [orderPerm_mem_topK_iff]; simp only; omega

/-- For `k < M`, the `k`-th sorted index does not belong to `topK x k`. -/
theorem orderPerm_notMem_topK {M : ℕ} (x : Fin M → ℝ) {k : ℕ} (hkM : k < M) :
    orderPerm x ⟨k, hkM⟩ ∉ topK x k := by rw [orderPerm_mem_topK_iff]; simp only; omega

/-- Cardinality of `topK x k` is `min k M`. -/
@[simp]
theorem card_topK_eq_min {M : ℕ} (x : Fin M → ℝ) (k : ℕ) : (topK x k).card = min k M := by
  rw [topK_def, Finset.card_image_of_injective _ (orderPerm x).injective]
  have hmap : Finset.univ.filter (fun r : Fin M ↦ r.val < k) =
      Finset.univ.map (Fin.castLEEmb (min_le_right k M)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    refine ⟨fun hr ↦ ⟨⟨r.val, lt_min hr r.isLt⟩, rfl⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    rw [← hj]; exact j.isLt.trans_le (min_le_left k M)
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- For `k ≤ M`, `topK x k` has cardinality `k`. -/
theorem card_topK {M : ℕ} (x : Fin M → ℝ) {k : ℕ} (hk : k ≤ M) : (topK x k).card = k := by
  rw [card_topK_eq_min, min_eq_left hk]

/-- `topK x k` is nonempty whenever `1 ≤ k` and `1 ≤ M`. -/
theorem nonempty_topK {M : ℕ} (x : Fin M → ℝ) {k : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) :
    (topK x k).Nonempty := Finset.card_pos.mp (by rw [card_topK_eq_min]; exact lt_min hk hM)

/-- Every coordinate inside `topK x k` dominates every coordinate outside `topK x k`. -/
theorem le_of_mem_topK_of_notMem {M : ℕ} {x : Fin M → ℝ} {k : ℕ} {i j : Fin M}
    (hi : i ∈ topK x k) (hj : j ∉ topK x k) : x j ≤ x i := by
  have hri : ((orderPerm x).symm i).val < k := mem_topK_iff.mp hi
  have hrj : k ≤ ((orderPerm x).symm j).val := not_lt.mp (mt mem_topK_iff.mpr hj)
  simpa using orderStat_antitone x (Fin.le_def.mpr (hri.le.trans hrj))

private lemma exists_mem_notMem_of_card_le {α : Type*} {S T : Finset α}
    (hcard : S.card ≤ T.card) {a : α} (haS : a ∈ S) (haT : a ∉ T) :
    ∃ b ∈ T, b ∉ S := by
  classical
  by_contra! hsub
  have hsub_erase : T ⊆ S.erase a := fun b hb ↦
    Finset.mem_erase.mpr ⟨fun hba ↦ haT (hba ▸ hb), hsub b hb⟩
  exact ((Finset.card_le_card hsub_erase).trans_lt (Finset.card_erase_lt_of_mem haS)).not_ge hcard

/-- If `A` has size `k` and every coordinate in `A` strictly exceeds every coordinate outside `A`,
then `topK x k = A`. -/
theorem topK_eq_of_strict_sep {M : ℕ} {x : Fin M → ℝ} {A : Finset (Fin M)} {k : ℕ}
    (hcard : A.card = k) (hsep : ∀ i ∈ A, ∀ j ∉ A, x j < x i) : topK x k = A := by
  have hkM : k ≤ M := hcard ▸ (A.card_le_univ.trans_eq (Fintype.card_fin M))
  have htop_card : (topK x k).card = A.card := (card_topK x hkM).trans hcard.symm
  refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) htop_card.ge
  by_contra hjA
  obtain ⟨i, hiA, hitop⟩ := exists_mem_notMem_of_card_le htop_card.le hj hjA
  exact (hsep i hiA j hjA).not_ge (le_of_mem_topK_of_notMem hj hitop)

/-- Contrapositive of `topK_eq_of_strict_sep`: if `A.card = k` and `topK x k ≠ A`, there exist
`i ∈ A` and `j ∉ A` with `x i ≤ x j`. -/
theorem topK_ne_of_exists_le {M : ℕ} {x : Fin M → ℝ} {A : Finset (Fin M)} {k : ℕ}
    (hcard : A.card = k) (hne : topK x k ≠ A) : ∃ i ∈ A, ∃ j ∉ A, x i ≤ x j := by
  by_contra! h; exact hne (topK_eq_of_strict_sep hcard h)

/-- Measurability of `ω ↦ topK (fun i ↦ X i ω) k`. -/
theorem measurable_topK {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {X : Fin M → Ω → ℝ} (hX : ∀ i, Measurable[mΩ] (X i)) (k : ℕ) :
    Measurable[mΩ] (fun ω ↦ topK (fun i ↦ X i ω) k) :=
  measurable_comp_orderPerm hX (fun σ ↦ (Finset.univ.filter fun r : Fin M ↦ r.val < k).image σ)

/-- Number of strictly positive entries of `x : Fin M → ℝ`. -/
noncomputable def posCount {M : ℕ} (x : Fin M → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin M ↦ 0 < x i).card

/-- Definitional unfolding of `posCount`. -/
theorem posCount_def {M : ℕ} (x : Fin M → ℝ) :
    posCount x = (Finset.univ.filter fun i : Fin M ↦ 0 < x i).card := by rfl

/-- `posCount x` never exceeds `M`. -/
theorem posCount_le {M : ℕ} (x : Fin M → ℝ) : posCount x ≤ M :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)

/-- Measurability of `ω ↦ posCount (fun i ↦ X i ω)`. -/
theorem measurable_posCount {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {X : Fin M → Ω → ℝ} (hX : ∀ i, Measurable[mΩ] (X i)) :
    Measurable[mΩ] (fun ω ↦ posCount (fun i ↦ X i ω)) := by
  let _ : MeasurableSpace Ω := mΩ
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : (fun ω ↦ posCount (fun i ↦ X i ω)) ⁻¹' {k} =
      ⋃ (S : Finset (Fin M)) (_ : S.card = k),
        (⋂ i ∈ S, {ω | 0 < X i ω}) ∩ (⋂ i ∈ Sᶜ, {ω | X i ω ≤ 0}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, posCount_def, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_compl]
    refine ⟨fun hk ↦ ⟨Finset.univ.filter fun i ↦ 0 < X i ω, hk,
      fun i hi ↦ (Finset.mem_filter.mp hi).2,
      fun i hi ↦ not_lt.mp fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)⟩,
      fun ⟨S, hScard, hpos, hnonpos⟩ ↦ ?_⟩
    have heq : (Finset.univ.filter fun i ↦ 0 < X i ω) = S := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by_contra fun hiS ↦ h.not_ge (hnonpos i hiS), fun hiS ↦ hpos i hiS⟩
    rw [heq, hScard]
  rw [hpre]
  refine MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦
    (MeasurableSet.biInter S.countable_toSet fun i _ ↦
      measurableSet_lt measurable_const (hX i)).inter
    (MeasurableSet.biInter Sᶜ.countable_toSet fun i _ ↦
      measurableSet_le (hX i) measurable_const)

/-- The `posCount x` top-ranked indices are precisely the strictly positive coordinates of `x`. -/
theorem topK_posCount_eq_filter_pos {M : ℕ} (x : Fin M → ℝ) :
    topK x (posCount x) = Finset.univ.filter fun i : Fin M ↦ 0 < x i := by
  refine topK_eq_of_strict_sep (posCount_def x).symm fun i hi j hj ↦ ?_
  have hxj : x j ≤ 0 := not_lt.mp fun hpos ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
  exact hxj.trans_lt (Finset.mem_filter.mp hi).2

/-- If `k ≤ posCount x`, every coordinate in `topK x k` is strictly positive. -/
theorem pos_of_mem_topK_of_le_posCount {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hk : k ≤ posCount x)
    {i : Fin M} (hi : i ∈ topK x k) : 0 < x i := by
  have hmem := topK_mono x hk hi
  rw [topK_posCount_eq_filter_pos, Finset.mem_filter] at hmem; exact hmem.2

/-- If `posCount x ≤ k`, every coordinate outside `topK x k` is nonpositive. -/
theorem nonpos_of_notMem_topK_of_posCount_le {M : ℕ} {x : Fin M → ℝ} {k : ℕ}
    (hk : posCount x ≤ k) {j : Fin M} (hj : j ∉ topK x k) : x j ≤ 0 := by
  refine not_lt.mp fun hpos ↦ hj (topK_mono x hk ?_)
  rw [topK_posCount_eq_filter_pos]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩

/-! ### Exact threshold and gap characterizations -/

/-- Every coordinate in `topK x k` is at least the `k`-th largest value `orderStat x ⟨k - 1, _⟩`. -/
theorem orderStat_le_of_mem_topK {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {i : Fin M} (hi : i ∈ topK x k) : orderStat x ⟨k - 1, by omega⟩ ≤ x i := by
  have hlt : ((orderPerm x).symm i).val < k := mem_topK_iff.mp hi
  have hle : (orderPerm x).symm i ≤ ⟨k - 1, by omega⟩ :=
    Fin.le_def.mpr (show ((orderPerm x).symm i).val ≤ k - 1 by omega)
  simpa using orderStat_antitone x hle

/-- The `k`-th largest coordinate `orderStat x ⟨k - 1, _⟩` equals the minimum of `x` over
`topK x k`. -/
theorem orderStat_eq_inf'_topK {M : ℕ} (x : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (hne : (topK x k).Nonempty := nonempty_topK x hk1 (hk1.trans hkM)) :
    orderStat x ⟨k - 1, by omega⟩ = (topK x k).inf' hne x := by
  refine le_antisymm (Finset.le_inf' hne x fun i hi ↦ orderStat_le_of_mem_topK hk1 hkM hi) ?_
  rw [orderStat_def]; exact Finset.inf'_le x (orderPerm_pred_mem_topK x hk1 hkM)

/-- Every coordinate outside `topK x k` is at most the `(k + 1)`-th largest value
`orderStat x ⟨k, _⟩`. -/
theorem le_orderStat_of_notMem_topK {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hkM : k < M)
    {j : Fin M} (hj : j ∉ topK x k) : x j ≤ orderStat x ⟨k, hkM⟩ := by
  have hge : k ≤ ((orderPerm x).symm j).val := not_lt.mp (mt mem_topK_iff.mpr hj)
  simpa using orderStat_antitone x (Fin.le_def.mpr hge : (⟨k, hkM⟩ : Fin M) ≤ (orderPerm x).symm j)

/-- Lower-threshold equivalence: `b ≤ orderStat x ⟨k - 1, _⟩` iff `b ≤ x i` for all
`i ∈ topK x k`. -/
theorem ge_orderStat_iff_forall_topK {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {b : ℝ} : b ≤ orderStat x ⟨k - 1, by omega⟩ ↔ ∀ i ∈ topK x k, b ≤ x i :=
  ⟨fun hb _ hi ↦ hb.trans (orderStat_le_of_mem_topK hk1 hkM hi),
   fun h ↦ by simpa [orderStat_def] using h _ (orderPerm_pred_mem_topK x hk1 hkM)⟩

/-- Upper-threshold equivalence: `orderStat x ⟨k, _⟩ ≤ a` iff `x j ≤ a` for all `j ∉ topK x k`. -/
theorem orderStat_le_iff_forall_compl_topK {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hkM : k < M)
    {a : ℝ} : orderStat x ⟨k, hkM⟩ ≤ a ↔ ∀ j ∉ topK x k, x j ≤ a :=
  ⟨fun ha _ hj ↦ (le_orderStat_of_notMem_topK hkM hj).trans ha,
   fun h ↦ by simpa [orderStat_def] using h _ (orderPerm_notMem_topK x hkM)⟩

/-- Order-statistic gap equivalence: `c ≤ orderStat x ⟨k - 1, _⟩ - orderStat x ⟨k, _⟩` iff
`c ≤ x i - x j` for every `i ∈ topK x k` and `j ∉ topK x k`. -/
theorem gap_ge_iff_forall {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkM : k < M) {c : ℝ} :
    c ≤ orderStat x ⟨k - 1, by omega⟩ - orderStat x ⟨k, hkM⟩ ↔
      ∀ i ∈ topK x k, ∀ j ∉ topK x k, c ≤ x i - x j := by
  refine ⟨fun hc i hi j hj ↦ ?_, fun h ↦ ?_⟩
  · linarith [orderStat_le_of_mem_topK hk1 hkM.le hi, le_orderStat_of_notMem_topK hkM hj]
  · simpa [orderStat_def] using
      h _ (orderPerm_pred_mem_topK x hk1 hkM.le) _ (orderPerm_notMem_topK x hkM)

/-- If `A` has size `k` (`1 ≤ k < M`) and separates from `Aᶜ` by `c > 0`, then `topK x k = A` and
the `k`-th gap is at least `c`. -/
theorem gap_ge_of_set_sep {M : ℕ} {x : Fin M → ℝ} {A : Finset (Fin M)} {k : ℕ} {c : ℝ}
    (hcard : A.card = k) (hk1 : 1 ≤ k) (hkM : k < M)
    (hsep : ∀ i ∈ A, ∀ j ∉ A, c ≤ x i - x j) (hc : 0 < c) :
    topK x k = A ∧ c ≤ orderStat x ⟨k - 1, by omega⟩ - orderStat x ⟨k, hkM⟩ := by
  have htop : topK x k = A :=
    topK_eq_of_strict_sep hcard fun i hi j hj ↦ by linarith [hsep i hi j hj]
  exact ⟨htop, (gap_ge_iff_forall hk1 hkM).mpr (htop ▸ hsep)⟩

/-- If `orderStat x ⟨k, _⟩ ≤ 0` (`k < M`), then at most `k` entries of `x` are strictly positive. -/
theorem posCount_le_of_orderStat_le_zero {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hkM : k < M)
    (h : orderStat x ⟨k, hkM⟩ ≤ 0) : posCount x ≤ k := by
  rw [posCount_def, ← card_topK x hkM.le]
  refine Finset.card_le_card fun i hi ↦ by_contra fun hnot ↦ ?_
  exact ((Finset.mem_filter.mp hi).2).not_ge ((le_orderStat_of_notMem_topK hkM hnot).trans h)

/-- If `0 < orderStat x ⟨k - 1, _⟩` (`1 ≤ k ≤ M`), then at least `k` entries of `x` are strictly
positive. -/
theorem le_posCount_of_pos_orderStat {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (h : 0 < orderStat x ⟨k - 1, by omega⟩) : k ≤ posCount x := by
  rw [posCount_def, ← card_topK x hkM]
  exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.trans_le (orderStat_le_of_mem_topK hk1 hkM hi)⟩

/-- Boundary-safe `EReal` lower-threshold equivalence for any `k ≤ M` (including `k = 0`). -/
theorem ge_orderStatEReal_iff_forall_topK {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hkM : k ≤ M) {b : ℝ} :
    (b : EReal) ≤ orderStatEReal x k ↔ ∀ i ∈ topK x k, b ≤ x i := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [orderStatEReal_of_mem x (by omega) hkM, EReal.coe_le_coe_iff]
    exact ge_orderStat_iff_forall_topK (by omega) hkM

/-- Boundary-safe `EReal` upper-threshold equivalence for any `k ≤ M` (including `k = M`). -/
theorem orderStatEReal_succ_le_iff_forall_compl_topK {M : ℕ} {x : Fin M → ℝ} {k : ℕ}
    (hkM : k ≤ M) {a : ℝ} :
    orderStatEReal x (k + 1) ≤ (a : EReal) ↔ ∀ j ∉ topK x k, x j ≤ a := by
  rcases hkM.lt_or_eq with hklt | rfl
  · rw [orderStatEReal_of_mem x (by omega) (Nat.succ_le_of_lt hklt), EReal.coe_le_coe_iff]
    simpa [Nat.add_sub_cancel] using orderStat_le_iff_forall_compl_topK (x := x) hklt (a := a)
  · simp

/-- Boundary-safe `EReal` gap equivalence for any `k ≤ M` (including `k = 0` and `k = M`). -/
theorem ereal_gap_ge_iff_forall {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hkM : k ≤ M) {c : ℝ} :
    (c : EReal) ≤ orderStatEReal x k - orderStatEReal x (k + 1) ↔
      ∀ i ∈ topK x k, ∀ j ∉ topK x k, c ≤ x i - x j := by
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hM : 1 ≤ M
    · rw [orderStatEReal_zero, orderStatEReal_of_mem x le_rfl hM, EReal.top_sub_coe]; simp
    · rw [orderStatEReal_zero, orderStatEReal_of_gt x (by omega), EReal.top_sub_bot]; simp
  · rcases hkM.lt_or_eq with hklt | rfl
    · rw [orderStatEReal_of_mem x (by omega) hklt.le,
        orderStatEReal_of_mem x (by omega) (Nat.succ_le_of_lt hklt), ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      simpa [Nat.add_sub_cancel] using gap_ge_iff_forall (x := x) (by omega) hklt (c := c)
    · rw [orderStatEReal_of_mem x (by omega) le_rfl, orderStatEReal_succ_self, EReal.coe_sub_bot]
      simp

/-- Boundary-safe `EReal` gap and `topK` identification from set separation for any `A`. -/
theorem ereal_gap_ge_of_set_sep {M : ℕ} {x : Fin M → ℝ} {A : Finset (Fin M)} {k : ℕ} {c : ℝ}
    (hcard : A.card = k) (hsep : ∀ i ∈ A, ∀ j ∉ A, c ≤ x i - x j) (hc : 0 < c) :
    topK x k = A ∧ (c : EReal) ≤ orderStatEReal x k - orderStatEReal x (k + 1) := by
  have hkM : k ≤ M := hcard ▸ (A.card_le_univ.trans_eq (Fintype.card_fin M))
  have htop : topK x k = A :=
    topK_eq_of_strict_sep hcard fun i hi j hj ↦ by linarith [hsep i hi j hj]
  exact ⟨htop, (ereal_gap_ge_iff_forall hkM).mpr (htop ▸ hsep)⟩

/-- Boundary-safe `EReal` upper bound on `posCount` from `orderStatEReal x (k + 1) ≤ 0`. -/
theorem posCount_le_of_orderStatEReal_succ_le_zero {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hkM : k ≤ M)
    (h : orderStatEReal x (k + 1) ≤ 0) : posCount x ≤ k := by
  rcases hkM.lt_or_eq with hklt | rfl
  · rw [orderStatEReal_of_mem x (by omega) (Nat.succ_le_of_lt hklt), ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at h
    exact posCount_le_of_orderStat_le_zero hklt (by simpa [Nat.add_sub_cancel] using h)
  · exact posCount_le x

/-- Boundary-safe `EReal` lower bound on `posCount` from `0 < orderStatEReal x k`. -/
theorem le_posCount_of_pos_orderStatEReal {M : ℕ} {x : Fin M → ℝ} {k : ℕ} (hkM : k ≤ M)
    (h : (0 : EReal) < orderStatEReal x k) : k ≤ posCount x := by
  by_cases hk0 : k = 0
  · omega
  · rw [orderStatEReal_of_mem x (by omega) hkM, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h
    exact le_posCount_of_pos_orderStat (by omega) hkM h

/-! ### Clamped top-`k` decision operator `clampedTopK` -/

/-- Clamped top-`k` decision subset `topK x (min (max (posCount x) l) u)`. -/
noncomputable def clampedTopK {M : ℕ} (x : Fin M → ℝ) (l u : ℕ) : Finset (Fin M) :=
  topK x (min (max (posCount x) l) u)

/-- Definitional unfolding of `clampedTopK`. -/
theorem clampedTopK_def {M : ℕ} (x : Fin M → ℝ) (l u : ℕ) :
    clampedTopK x l u = topK x (min (max (posCount x) l) u) := by rfl

/-- When `u ≤ M`, `(clampedTopK x l u).card = min (max (posCount x) l) u`. -/
theorem card_clampedTopK {M : ℕ} (x : Fin M → ℝ) {l u : ℕ} (huM : u ≤ M) :
    (clampedTopK x l u).card = min (max (posCount x) l) u := by
  rw [clampedTopK_def]; exact card_topK x ((min_le_right _ u).trans huM)

/-- When `l ≤ u ≤ M`, the cardinality of `clampedTopK x l u` lies in `[l, u]`. -/
theorem clampedTopK_card_mem {M : ℕ} (x : Fin M → ℝ) {l u : ℕ} (hlu : l ≤ u) (huM : u ≤ M) :
    l ≤ (clampedTopK x l u).card ∧ (clampedTopK x l u).card ≤ u := by
  rw [card_clampedTopK x huM]; exact ⟨le_min (le_max_right _ _) hlu, min_le_right _ _⟩

/-- When both bounds equal `l`, `clampedTopK x l l` equals `topK x l`. -/
@[simp]
theorem clampedTopK_self {M : ℕ} (x : Fin M → ℝ) (l : ℕ) : clampedTopK x l l = topK x l := by
  rw [clampedTopK_def, min_eq_right (le_max_right _ _)]

/-- When `l = u`, `clampedTopK x l u` reduces to `topK x l`. -/
theorem clampedTopK_eq_topK_of_eq {M : ℕ} (x : Fin M → ℝ) {l u : ℕ} (h : l = u) :
    clampedTopK x l u = topK x l := by subst h; exact clampedTopK_self x l

/-- With `l = 0` and `u = M`, `clampedTopK x 0 M` is the set of strictly positive coordinates. -/
@[simp]
theorem clampedTopK_eq_filter_pos_of_zero_M {M : ℕ} (x : Fin M → ℝ) :
    clampedTopK x 0 M = Finset.univ.filter (fun i ↦ 0 < x i) := by
  rw [clampedTopK_def, max_eq_left (Nat.zero_le _), min_eq_left (posCount_le x),
    topK_posCount_eq_filter_pos]

/-- When `l ≤ posCount x ≤ u`, `clampedTopK x l u` selects exactly the positive coordinates. -/
theorem clampedTopK_eq_filter_pos_of_mem {M : ℕ} (x : Fin M → ℝ) {l u : ℕ}
    (hl : l ≤ posCount x) (hu : posCount x ≤ u) :
    clampedTopK x l u = Finset.univ.filter (fun i ↦ 0 < x i) := by
  rw [clampedTopK_def, max_eq_left hl, min_eq_left hu, topK_posCount_eq_filter_pos]

/-- When `posCount x ≤ l ≤ u`, `clampedTopK x l u = topK x l`. -/
theorem clampedTopK_eq_topK_of_posCount_le {M : ℕ} (x : Fin M → ℝ) {l u : ℕ}
    (hp : posCount x ≤ l) (hlu : l ≤ u) : clampedTopK x l u = topK x l := by
  rw [clampedTopK_def, max_eq_right hp, min_eq_left hlu]

/-- When `l ≤ u ≤ posCount x`, `clampedTopK x l u = topK x u`. -/
theorem clampedTopK_eq_topK_of_le_posCount {M : ℕ} (x : Fin M → ℝ) {l u : ℕ}
    (hlu : l ≤ u) (hp : u ≤ posCount x) : clampedTopK x l u = topK x u := by
  rw [clampedTopK_def, max_eq_left (hlu.trans hp), min_eq_right hp]

/-- If `clampedTopK x l u = D` has cardinality strictly greater than `l`, then every `j ∈ D`
satisfies `0 < x j`. -/
theorem pos_of_mem_clampedTopK_of_lt_card {M : ℕ} {x : Fin M → ℝ} {l u : ℕ}
    {D : Finset (Fin M)} (hl : l < D.card) (hD : clampedTopK x l u = D) {j : Fin M}
    (hj : j ∈ D) : 0 < x j := by
  have hcard : min (min (max (posCount x) l) u) M = D.card := by
    rw [← card_topK_eq_min x, ← clampedTopK_def, hD]
  have hkpos : min (max (posCount x) l) u ≤ posCount x := by omega
  rw [← hD, clampedTopK_def] at hj
  exact pos_of_mem_topK_of_le_posCount hkpos hj

/-- If `l < u`, `clampedTopK x l u = D`, and `D.card = u`, then every `j ∈ D` has `0 < x j`. -/
theorem pos_of_mem_clampedTopK_of_card_eq_u {M : ℕ} {x : Fin M → ℝ} {l u : ℕ}
    {D : Finset (Fin M)} (hlu : l < u) (hD : clampedTopK x l u = D) (hcard : D.card = u)
    {j : Fin M} (hj : j ∈ D) : 0 < x j :=
  pos_of_mem_clampedTopK_of_lt_card (hcard ▸ hlu) hD hj

/-- If `clampedTopK x l u = D` has cardinality strictly less than `u`, then every `i ∉ D`
satisfies `x i ≤ 0`. -/
theorem nonpos_of_notMem_clampedTopK_of_card_lt {M : ℕ} {x : Fin M → ℝ} {l u : ℕ}
    {D : Finset (Fin M)} (hu : D.card < u) (hD : clampedTopK x l u = D) {i : Fin M}
    (hi : i ∉ D) : x i ≤ 0 := by
  have hltM : D.card < M := by
    have hsub : D ⊆ Finset.univ.erase i := fun a ha ↦
      Finset.mem_erase.mpr ⟨fun hai ↦ hi (hai ▸ ha), Finset.mem_univ a⟩
    exact (Finset.card_le_card hsub).trans_lt
      ((Finset.card_erase_lt_of_mem (Finset.mem_univ i)).trans_eq (Fintype.card_fin M))
  have hcard : min (min (max (posCount x) l) u) M = D.card := by
    rw [← card_topK_eq_min x, ← clampedTopK_def, hD]
  have hp : posCount x ≤ min (max (posCount x) l) u := by omega
  rw [← hD, clampedTopK_def] at hi
  exact nonpos_of_notMem_topK_of_posCount_le hp hi

/-- If `l < u`, `clampedTopK x l u = D`, and `D.card = l`, then every `i ∉ D` has `x i ≤ 0`. -/
theorem nonpos_of_notMem_clampedTopK_of_card_eq_l {M : ℕ} {x : Fin M → ℝ} {l u : ℕ}
    {D : Finset (Fin M)} (hlu : l < u) (hD : clampedTopK x l u = D) (hcard : D.card = l)
    {i : Fin M} (hi : i ∉ D) : x i ≤ 0 :=
  nonpos_of_notMem_clampedTopK_of_card_lt (hcard ▸ hlu) hD hi

/-- Failure characterization when `l ≤ A.card ≤ u`: if `clampedTopK x l u ≠ A`, then either some
`i ∈ A` has `x i ≤ 0` or some `j ∉ A` has `0 < x j`. -/
theorem exists_nonpos_or_exists_pos_of_clampedTopK_ne {M : ℕ} {x : Fin M → ℝ}
    {A : Finset (Fin M)} {l u : ℕ} (hl : l ≤ A.card) (hu : A.card ≤ u)
    (hne : clampedTopK x l u ≠ A) : (∃ i ∈ A, x i ≤ 0) ∨ (∃ j ∉ A, 0 < x j) := by
  by_contra! h; rcases h with ⟨hApos, hAnonpos⟩
  have hfilter : (Finset.univ.filter fun i : Fin M ↦ 0 < x i) = A := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ by_contra fun hiA ↦ hi.not_ge (hAnonpos i hiA), fun hiA ↦ hApos i hiA⟩
  have hp : posCount x = A.card := by rw [posCount_def, hfilter]
  exact hne (by rw [clampedTopK_eq_filter_pos_of_mem x (hp ▸ hl) (hp ▸ hu), hfilter])

/-- Upper-boundary failure characterization (`l ≤ u`, `A.card = u`): if `clampedTopK x l u ≠ A`,
then either some `i ∈ A` has `x i ≤ 0` or some `i ∈ A` and `j ∉ A` satisfy `x i - x j ≤ 0`. -/
theorem exists_nonpos_or_exists_diff_nonpos_of_clampedTopK_ne {M : ℕ} {x : Fin M → ℝ}
    {A : Finset (Fin M)} {l u : ℕ} (hlu : l ≤ u) (hu : A.card = u)
    (hne : clampedTopK x l u ≠ A) :
    (∃ i ∈ A, x i ≤ 0) ∨ (∃ i ∈ A, ∃ j ∉ A, x i - x j ≤ 0) := by
  by_contra! h; rcases h with ⟨hApos, hdiff⟩
  have hupos : u ≤ posCount x := by
    rw [← hu, posCount_def]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hApos i hi⟩
  exact hne (by
    rw [clampedTopK_eq_topK_of_le_posCount x hlu hupos]
    exact topK_eq_of_strict_sep hu fun i hi j hj ↦ sub_pos.mp (hdiff i hi j hj))

/-- Lower-boundary failure characterization (`l ≤ u`, `A.card = l`): if `clampedTopK x l u ≠ A`,
then either some `j ∉ A` has `0 < x j` or some `i ∈ A` and `j ∉ A` satisfy `x i - x j ≤ 0`. -/
theorem exists_pos_or_exists_diff_nonpos_of_clampedTopK_ne {M : ℕ} {x : Fin M → ℝ}
    {A : Finset (Fin M)} {l u : ℕ} (hlu : l ≤ u) (hl : A.card = l)
    (hne : clampedTopK x l u ≠ A) :
    (∃ j ∉ A, 0 < x j) ∨ (∃ i ∈ A, ∃ j ∉ A, x i - x j ≤ 0) := by
  by_contra! h; rcases h with ⟨hAnonpos, hdiff⟩
  have hple : posCount x ≤ l := by
    rw [← hl, posCount_def]
    refine Finset.card_le_card fun j hj ↦ by_contra fun hjA ↦ ?_
    exact ((Finset.mem_filter.mp hj).2).not_ge (hAnonpos j hjA)
  exact hne (by
    rw [clampedTopK_eq_topK_of_posCount_le x hple hlu]
    exact topK_eq_of_strict_sep hl fun i hi j hj ↦ sub_pos.mp (hdiff i hi j hj))

/-- Measurability of `ω ↦ clampedTopK (fun i ↦ X i ω) l u`. -/
theorem measurable_clampedTopK {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {X : Fin M → Ω → ℝ} (hX : ∀ i, Measurable[mΩ] (X i)) (l u : ℕ) :
    Measurable[mΩ] (fun ω ↦ clampedTopK (fun i ↦ X i ω) l u) := by
  let _ : MeasurableSpace Ω := mΩ
  intro s hs
  let kFun : Ω → ℕ := fun ω ↦ min (max (posCount (fun i ↦ X i ω)) l) u
  have hk_meas : Measurable[mΩ] kFun := by
    refine measurable_to_countable' fun k ↦ ?_
    have hp := measurable_posCount hX
    have hpre : kFun ⁻¹' {k} =
        ⋃ (p : ℕ) (_ : min (max p l) u = k), (fun ω ↦ posCount (fun i ↦ X i ω)) ⁻¹' {p} := by
      ext ω; simp [kFun]
    rw [hpre]
    exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦ hp trivial
  have hpre : (fun ω ↦ clampedTopK (fun i ↦ X i ω) l u) ⁻¹' s =
      ⋃ k : ℕ, (kFun ⁻¹' {k}) ∩ ((fun ω ↦ topK (fun i ↦ X i ω) k) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, clampedTopK_def, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨kFun ω, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ ?_⟩
    dsimp only [kFun] at hk; rwa [hk]
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ (hk_meas trivial).inter (measurable_topK hX k hs)

end Papers.arxiv_2111_09989
