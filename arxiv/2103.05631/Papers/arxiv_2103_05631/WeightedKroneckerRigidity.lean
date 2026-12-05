module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05631.VMatrixKroneckerRigidity

/-!
# Weighted Score-Concentration Rigidity Bound for Kronecker Products

This module formalizes factor-permutation invariance and Theorem 5.1 of Bohdan Kivva, *"Improved
upper bounds for the rigidity of Kronecker products"* (`arXiv:2103.05631`), under standard Lean
axioms.

## Main results

* `rowColumnRigidity_piKronecker_reindex_equiv`, `rigidity_piKronecker_reindex_equiv`: invariance
  of `rowColumnRigidity` and `rigidity` of `piKronecker M` under permutations of tensor factors.
* `rowColumnRigidity_piKronecker_weighted_le`,
  `rowColumnRigidity_piKronecker_weighted_le_of_two_le_div`,
  `rowColumnRigidity_piKronecker_weighted_real_le`: weighted score-concentration row–column
  rigidity upper bound for Kronecker products of non-decreasing sizes
  $2 \le d_0 \le \dots \le d_{k-1}$ (**Theorem 5.1**, `\label{thm:unequal}`).
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators Kronecker Matrix

/-! ### 1. Permutation invariance of iterated Kronecker product rigidity -/

section ReindexEquiv

private lemma fin_cast_eq_of_heq {n m : ℕ} (h : n = m) {a : Fin n} {b : Fin m}
    (hab : HEq a b) : Fin.cast h a = b := by
  cases h; exact eq_of_heq hab

/-- Permuting the tensor factors via `e : Fin k' ≃ Fin k` preserves `rowColumnRigidity` of
`piKronecker M`. -/
theorem rowColumnRigidity_piKronecker_reindex_equiv {F : Type*} [Field F] {k k' : ℕ}
    (e : Fin k' ≃ Fin k) (d : Fin k → ℕ)
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F) (r : ℕ) :
    rowColumnRigidity (piKronecker fun j : Fin k' ↦ M (e j)) r =
      rowColumnRigidity (piKronecker M) r := by
  let f : TupleIndex (d ∘ e) ≃ TupleIndex d :=
    { toFun := fun x i ↦ Fin.cast (congr_arg d (e.apply_symm_apply i)) (x (e.symm i))
      invFun := fun y j ↦ y (e j)
      left_inv := fun x ↦ funext fun j ↦
        fin_cast_eq_of_heq _ (by rw [e.symm_apply_apply j])
      right_inv := fun y ↦ funext fun i ↦
        fin_cast_eq_of_heq _ (by dsimp only; rw [e.apply_symm_apply i]) }
  have hmat : Matrix.reindex f f (piKronecker fun j : Fin k' ↦ M (e j)) = piKronecker M := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piKronecker_apply, f,
      Equiv.coe_fn_symm_mk]
    exact Equiv.prod_comp e fun i ↦ M i (x i) (y i)
  rw [← hmat, rowColumnRigidity_reindex]

/-- Permuting the tensor factors via `e : Fin k' ≃ Fin k` preserves `rigidity` of
`piKronecker M`. -/
theorem rigidity_piKronecker_reindex_equiv {F : Type*} [Field F] {k k' : ℕ}
    (e : Fin k' ≃ Fin k) (d : Fin k → ℕ)
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F) (r : ℕ) :
    rigidity (piKronecker fun j : Fin k' ↦ M (e j)) r = rigidity (piKronecker M) r := by
  let f : TupleIndex (d ∘ e) ≃ TupleIndex d :=
    { toFun := fun x i ↦ Fin.cast (congr_arg d (e.apply_symm_apply i)) (x (e.symm i))
      invFun := fun y j ↦ y (e j)
      left_inv := fun x ↦ funext fun j ↦
        fin_cast_eq_of_heq _ (by rw [e.symm_apply_apply j])
      right_inv := fun y ↦ funext fun i ↦
        fin_cast_eq_of_heq _ (by dsimp only; rw [e.apply_symm_apply i]) }
  have hmat : Matrix.reindex f f (piKronecker fun j : Fin k' ↦ M (e j)) = piKronecker M := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piKronecker_apply, f,
      Equiv.coe_fn_symm_mk]
    exact Equiv.prod_comp e fun i ↦ M i (x i) (y i)
  rw [← hmat, rigidity_reindex]

end ReindexEquiv

/-! ### 2. Weighted score-concentration rigidity bound (Theorem 5.1) -/

section WeightedTheorem

private def diffLastSet {k : ℕ} {d : Fin k → ℕ} (x y : TupleIndex d) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k ↦ (x i).val ≠ d i - 1 ∧ (y i).val = d i - 1

private lemma score_sub_eq_sum_diffLastSet {k : ℕ} {d : Fin k → ℕ}
    (w : ℕ → ℝ) {x y : TupleIndex d}
    (hxy : ∀ i : Fin k, (y i).val = (x i).val ∨ (y i).val = d i - 1) :
    tupleScore d w y - tupleScore d w x = ∑ i ∈ diffLastSet x y, w (d i) := by
  rw [tupleScore_eq_sum, tupleScore_eq_sum, ← Finset.sum_sub_distrib, diffLastSet,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : (x i).val = d i - 1
  · have hy : (y i).val = d i - 1 := by
      rcases hxy i with h | h <;> [exact h.trans hx; exact h]
    simp [hx, hy]
  · rcases hxy i with h | h
    · have hy : (y i).val ≠ d i - 1 := fun h' ↦ hx (h.symm.trans h')
      simp [hx, hy]
    · simp [hx, h]

private lemma eq_of_diffLastSet_eq {k : ℕ} {d : Fin k → ℕ}
    {x y₁ y₂ : TupleIndex d}
    (h₁ : ∀ i : Fin k, (y₁ i).val = (x i).val ∨ (y₁ i).val = d i - 1)
    (h₂ : ∀ i : Fin k, (y₂ i).val = (x i).val ∨ (y₂ i).val = d i - 1)
    (hset : diffLastSet x y₁ = diffLastSet x y₂) : y₁ = y₂ := by
  refine funext fun i ↦ ?_
  have hmem : i ∈ diffLastSet x y₁ ↔ i ∈ diffLastSet x y₂ := by rw [hset]
  simp only [diffLastSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  by_cases hx : (x i).val = d i - 1
  · have hy₁ : (y₁ i).val = d i - 1 := by rcases h₁ i with h | h <;> [exact h.trans hx; exact h]
    have hy₂ : (y₂ i).val = d i - 1 := by rcases h₂ i with h | h <;> [exact h.trans hx; exact h]
    exact Fin.ext (hy₁.trans hy₂.symm)
  · by_cases hy₁ : (y₁ i).val = d i - 1
    · have hy₂ : (y₂ i).val = d i - 1 := (hmem.mp ⟨hx, hy₁⟩).2
      exact Fin.ext (hy₁.trans hy₂.symm)
    · have hy₂ : (y₂ i).val ≠ d i - 1 := fun h ↦ hy₁ (hmem.mpr ⟨hx, h⟩).2
      have h1x : (y₁ i).val = (x i).val := (h₁ i).resolve_right hy₁
      have h2x : (y₂ i).val = (x i).val := (h₂ i).resolve_right hy₂
      exact Fin.ext (h1x.trans h2x.symm)

private lemma card_powerset_filter_le {α : Type*} (S : Finset α) (t : ℕ) :
    (S.powerset.filter fun D : Finset α ↦ D.card ≤ t).card =
      ∑ i ∈ Finset.range (t + 1), S.card.choose i := by
  classical
  have hbi : (S.powerset.filter fun D : Finset α ↦ D.card ≤ t) =
      (Finset.range (t + 1)).biUnion fun i ↦ S.powersetCard i := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun ⟨hsub, hle⟩ ↦ ⟨D.card, hle, hsub, rfl⟩,
      fun ⟨_, hle, hsub, hcard⟩ ↦ ⟨hsub, hcard ▸ hle⟩⟩
  rw [hbi, Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro D hDi hDj
    exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans
      (Finset.mem_powersetCard.mp hDj).2)

private lemma maxRowCandidates_le_choose_sum {k : ℕ} {d : Fin k → ℕ}
    {w : ℕ → ℝ} {w0 δ : ℝ} (hw0 : 0 < w0)
    (hw_ge : ∀ i : Fin k, w0 ≤ w (d i)) :
    maxRowCandidates d w δ ≤
      ∑ i ∈ Finset.range (min k ⌊2 * δ / w0⌋₊ + 1), k.choose i := by
  classical
  rw [maxRowCandidates_def]
  refine Finset.sup_le fun x hx ↦ ?_
  have hx_low : tupleMeanScore d w - δ < tupleScore d w x := by
    have hnot : x ∉ lowScoreSet d w δ := (Finset.mem_sdiff.mp hx).2
    rwa [mem_lowScoreSet_iff, not_le] at hnot
  set t : ℕ := min k ⌊2 * δ / w0⌋₊
  let subB : Finset (Finset (Fin k)) := Finset.univ.powerset.filter fun S ↦ S.card ≤ t
  have hcard_subB : subB.card = ∑ i ∈ Finset.range (t + 1), k.choose i := by
    simpa [subB] using card_powerset_filter_le (Finset.univ : Finset (Fin k)) t
  rw [← hcard_subB]
  refine Finset.card_le_card_of_injOn (fun y ↦ diffLastSet x y) (fun y hy ↦ ?_)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
  · obtain ⟨hy_high, hxy⟩ := mem_rowCandidates_iff.mp hy
    rw [mem_highScoreSet_iff, not_le] at hy_high
    have hsum_lt : ∑ i ∈ diffLastSet x y, w (d i) < 2 * δ := by
      rw [← score_sub_eq_sum_diffLastSet w hxy]
      linarith
    have hcard_le_floor : (diffLastSet x y).card ≤ ⌊2 * δ / w0⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hw0]
      have hsum_ge : ((diffLastSet x y).card : ℝ) * w0 ≤ ∑ i ∈ diffLastSet x y, w (d i) := by
        calc
          ((diffLastSet x y).card : ℝ) * w0 = ∑ _i ∈ diffLastSet x y, w0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ diffLastSet x y, w (d i) := Finset.sum_le_sum fun i _ ↦ hw_ge i
      linarith
    have hcard_le_k : (diffLastSet x y).card ≤ k :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), le_min hcard_le_k hcard_le_floor⟩
  · exact eq_of_diffLastSet_eq (mem_rowCandidates_iff.mp hy₁).2
      (mem_rowCandidates_iff.mp hy₂).2 heq

private lemma maxColCandidates_le_choose_sum_mul_pow {k : ℕ} {d : Fin k → ℕ}
    {dmax : ℕ} (hdmax : 1 ≤ dmax) (hdi : ∀ i, d i ≤ dmax)
    {w : ℕ → ℝ} {w0 δ : ℝ} (hw0 : 0 < w0) (hw_ge : ∀ i : Fin k, w0 ≤ w (d i))
    (hδ_le : δ ≤ tupleMeanScore d w) :
    let m : ℝ := tupleMeanScore d w
    let s := min k ⌊2 * m / w0⌋₊
    let t := min s ⌊2 * δ / w0⌋₊
    maxColCandidates d w δ ≤
      (∑ i ∈ Finset.range (t + 1), s.choose i) * dmax ^ t := by
  classical
  intro m s t
  rw [maxColCandidates_def]
  refine Finset.sup_le fun y hy ↦ ?_
  have hy_high : tupleScore d w y < m + δ := by
    have hnot : y ∉ highScoreSet d w δ := (Finset.mem_sdiff.mp hy).2
    rwa [mem_highScoreSet_iff, not_le] at hnot
  let Sy : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (y i).val = d i - 1
  have hSy_card : Sy.card ≤ s := by
    have hle_k : Sy.card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hle_fl : Sy.card ≤ ⌊2 * m / w0⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hw0]
      have hsc : (Sy.card : ℝ) * w0 ≤ tupleScore d w y := by
        rw [tupleScore_eq_sum, ← Finset.sum_filter]
        calc
          (Sy.card : ℝ) * w0 = ∑ _i ∈ Sy, w0 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Sy, w (d i) := Finset.sum_le_sum fun i _ ↦ hw_ge i
      linarith
    exact le_min hle_k hle_fl
  let zeroMax : Fin dmax := ⟨0, hdmax⟩
  let EncTy := Finset (Fin k) × (Fin k → Fin dmax)
  let enc : TupleIndex d → EncTy := fun x ↦
    (diffLastSet x y, fun i ↦ if i ∈ diffLastSet x y then
      ⟨(x i).val, lt_of_lt_of_le (x i).isLt (hdi i)⟩ else zeroMax)
  let fibSet : Finset (Fin k) → Finset EncTy := fun D ↦
    (Finset.univ.pi fun i : Fin k ↦
      if i ∈ D then (Finset.univ : Finset (Fin dmax)) else {zeroMax}).image
      fun f ↦ (D, fun i ↦ f i (Finset.mem_univ i))
  let dom : Finset EncTy := (Sy.powerset.filter fun D ↦ D.card ≤ t).biUnion fibSet
  have henc_mem : ∀ x ∈ colCandidates d w δ y, enc x ∈ dom := by
    intro x hx
    obtain ⟨hx_low, hxy⟩ := mem_colCandidates_iff.mp hx
    rw [mem_lowScoreSet_iff, not_le] at hx_low
    have hsub_Sy : diffLastSet x y ⊆ Sy := by
      intro i hi
      simp only [diffLastSet, Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    have hsum_lt : ∑ i ∈ diffLastSet x y, w (d i) < 2 * δ := by
      rw [← score_sub_eq_sum_diffLastSet w hxy]
      linarith
    have hD_floor : (diffLastSet x y).card ≤ ⌊2 * δ / w0⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hw0]
      have hsum_ge : ((diffLastSet x y).card : ℝ) * w0 ≤ ∑ i ∈ diffLastSet x y, w (d i) := by
        calc
          ((diffLastSet x y).card : ℝ) * w0 = ∑ _i ∈ diffLastSet x y, w0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ diffLastSet x y, w (d i) := Finset.sum_le_sum fun i _ ↦ hw_ge i
      linarith
    have hD_t : (diffLastSet x y).card ≤ t :=
      le_min ((Finset.card_le_card hsub_Sy).trans hSy_card) hD_floor
    refine Finset.mem_biUnion.mpr
      ⟨diffLastSet x y, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_Sy, hD_t⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨fun i _ ↦ if i ∈ diffLastSet x y then
      ⟨(x i).val, lt_of_lt_of_le (x i).isLt (hdi i)⟩ else zeroMax, ?_, rfl⟩
    refine Finset.mem_pi.mpr fun i _ ↦ ?_
    split_ifs <;> simp
  have henc_inj : Set.InjOn enc (colCandidates d w δ y) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hpair := Prod.ext_iff.mp heq
    have hset : diffLastSet x₁ y = diffLastSet x₂ y := hpair.1
    refine funext fun i ↦ ?_
    obtain ⟨_, h₁⟩ := mem_colCandidates_iff.mp hx₁
    obtain ⟨_, h₂⟩ := mem_colCandidates_iff.mp hx₂
    by_cases hi : i ∈ diffLastSet x₁ y
    · have hi₂ : i ∈ diffLastSet x₂ y := hset ▸ hi
      have hval := congr_fun hpair.2 i
      simp only [enc, hi, hi₂, ↓reduceIte, Fin.mk.injEq] at hval
      exact Fin.ext hval
    · have hi₂ : i ∉ diffLastSet x₂ y := fun h ↦ hi (hset.symm ▸ h)
      simp only [diffLastSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi hi₂
      by_cases hyi : (y i).val = d i - 1
      · have hx1' : (x₁ i).val = d i - 1 := by_contra fun h ↦ hi h hyi
        have hx2' : (x₂ i).val = d i - 1 := by_contra fun h ↦ hi₂ h hyi
        exact Fin.ext (hx1'.trans hx2'.symm)
      · exact Fin.ext ((h₁ i).resolve_right hyi |>.symm.trans ((h₂ i).resolve_right hyi))
  have hdom_card : dom.card ≤ (∑ i ∈ Finset.range (t + 1), s.choose i) * dmax ^ t := by
    dsimp only [dom]
    have hdisj : Set.PairwiseDisjoint
        (↑(Sy.powerset.filter fun D : Finset (Fin k) ↦ D.card ≤ t) : Set (Finset (Fin k)))
        fibSet := by
      intro D₁ _ D₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨f₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨f₂, _, h2⟩
      exact hne (Prod.ext_iff.mp h2).1.symm
    rw [Finset.card_biUnion hdisj]
    have hfib : ∀ D ∈ Sy.powerset.filter (fun D : Finset (Fin k) ↦ D.card ≤ t),
        (fibSet D).card ≤ dmax ^ t := by
      intro D hD
      have hDt : D.card ≤ t := (Finset.mem_filter.mp hD).2
      refine (Finset.card_image_le).trans ?_
      rw [Finset.card_pi]
      have hprod : (∏ i : Fin k,
          (if i ∈ D then (Finset.univ : Finset (Fin dmax)) else {zeroMax}).card) =
          dmax ^ D.card := by
        calc
          (∏ i : Fin k,
              (if i ∈ D then (Finset.univ : Finset (Fin dmax)) else {zeroMax}).card)
            = ∏ i : Fin k, if i ∈ D then dmax else 1 := by
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                split_ifs <;> simp
          _ = ∏ _i ∈ D, dmax := by simp
          _ = dmax ^ D.card := by simp
      rw [hprod]
      exact Nat.pow_le_pow_right hdmax hDt
    calc
      ∑ D ∈ Sy.powerset.filter (fun D ↦ D.card ≤ t), (fibSet D).card
        ≤ ∑ _D ∈ Sy.powerset.filter (fun D ↦ D.card ≤ t), dmax ^ t :=
            Finset.sum_le_sum hfib
      _ = (Sy.powerset.filter (fun D ↦ D.card ≤ t)).card * dmax ^ t := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (∑ i ∈ Finset.range (t + 1), Sy.card.choose i) * dmax ^ t := by
            rw [card_powerset_filter_le]
      _ ≤ (∑ i ∈ Finset.range (t + 1), s.choose i) * dmax ^ t := by
            refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun i _ ↦ ?_)
            exact Nat.choose_le_choose i hSy_card
  exact (Finset.card_le_card_of_injOn enc henc_mem henc_inj).trans hdom_card

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h13 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
    linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have h3 : (2 / 3 : ℝ) ^ 3 ≤ Real.exp (-1 / 3) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h13 3
  have hexp3 : Real.exp (-1 / 3) ^ 3 = Real.exp (-1) := by
    rw [pow_three, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexp_mul : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith [Real.exp_pos 1]

private lemma half_lt_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 / 2 < Real.log x := by
  have h4 : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [exp_one_lt_four]
  have h1 : (1 : ℝ) < 2 * Real.log 2 := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (Real.exp_pos 1) h4
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  linarith [Real.log_le_log (by norm_num) hx]

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

private lemma cand_rpow_bound {n dk K ε δ : ℝ} (hn : 2 ≤ n) (hdk : 2 ≤ dk)
    (hK : 1 ≤ K) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ_def : δ = ε / (256 * K * Real.log (Real.exp 1 * K / ε)))
    (t : ℕ) (_ht_pos : 1 ≤ t)
    (ht_le : (t : ℝ) ≤ 2 * δ * K * Real.log n / (dk * Real.log dk)) :
    (2 * Real.exp 1 * dk / δ) ^ t ≤ n ^ (ε / (2 * dk)) := by
  have hlog_dk_gt : 1 / 2 < Real.log dk := half_lt_log_of_two_le hdk
  have hlog_dk_pos : 0 < Real.log dk := by linarith
  have hlog_n_pos : 0 < Real.log n := Real.log_pos (by linarith)
  set u : ℝ := K / ε
  have hu : 1 < u := (one_lt_div hε0).mpr (by linarith)
  have hlu_pos : 0 < Real.log u := Real.log_pos hu
  have hL_eq : Real.log (Real.exp 1 * K / ε) = 1 + Real.log u := by
    have hrw : Real.exp 1 * K / ε = Real.exp 1 * u := by dsimp only [u]; ring
    rw [hrw, Real.log_mul (Real.exp_ne_zero 1) (by linarith), Real.log_exp]
  have hL_gt : 1 < Real.log (Real.exp 1 * K / ε) := by linarith
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hbase_pos : 0 < 2 * Real.exp 1 * dk / δ := by positivity
  have hbase_le : 2 * Real.exp 1 * dk / δ ≤ (dk * u) ^ 12 := by
    have hexpr : 2 * Real.exp 1 * dk / δ = 512 * Real.exp 1 * dk * u * (1 + Real.log u) := by
      rw [hδ_def, hL_eq]; dsimp only [u]
      field_simp [(by linarith : K ≠ 0), hε0.ne', (by linarith : 1 + Real.log u ≠ 0)]
      ring
    have h1lu : 1 + Real.log u ≤ u := by
      linarith [Real.add_one_le_exp (Real.log u), Real.exp_log (by linarith : 0 < u)]
    have h512 : 512 * Real.exp 1 ≤ dk ^ 11 := by
      have he := exp_one_lt_four
      have h211 : (2 : ℝ) ^ 11 ≤ dk ^ 11 := pow_le_pow_left₀ (by norm_num) hdk 11
      nlinarith
    rw [hexpr]
    calc
      512 * Real.exp 1 * dk * u * (1 + Real.log u)
        ≤ dk ^ 11 * dk * u * u := by
            have h1 : 512 * Real.exp 1 * dk * u * (1 + Real.log u) ≤
                512 * Real.exp 1 * dk * u * u :=
              mul_le_mul_of_nonneg_left h1lu (by positivity)
            have h2 : 512 * Real.exp 1 * dk * u * u ≤ dk ^ 11 * dk * u * u :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h512 (by positivity))
                  (by positivity)) (by positivity)
            exact h1.trans h2
      _ = dk ^ 12 * u ^ 2 := by ring
      _ ≤ dk ^ 12 * u ^ 12 := by
            have hu2 : u ^ 2 ≤ u ^ 12 := pow_le_pow_right₀ hu.le (by omega)
            exact mul_le_mul_of_nonneg_left hu2 (by positivity)
      _ = (dk * u) ^ 12 := (mul_pow dk u 12).symm
  have hlog_base : Real.log (2 * Real.exp 1 * dk / δ) ≤ 12 * (Real.log dk + Real.log u) := by
    calc
      Real.log (2 * Real.exp 1 * dk / δ)
        ≤ Real.log ((dk * u) ^ 12) := Real.log_le_log hbase_pos hbase_le
      _ = 12 * Real.log (dk * u) := by rw [Real.log_pow]; norm_num
      _ = 12 * (Real.log dk + Real.log u) := by
            rw [Real.log_mul (by linarith) (by linarith)]
  have hexp_bound : (t : ℝ) * Real.log (2 * Real.exp 1 * dk / δ) ≤
      (ε / (2 * dk)) * Real.log n := by
    have hδ_lt1 : δ < 1 := by
      rw [hδ_def, div_lt_one (by positivity)]
      nlinarith
    have h1 : (t : ℝ) * Real.log (2 * Real.exp 1 * dk / δ) ≤
        (2 * δ * K * Real.log n / (dk * Real.log dk)) * (12 * (Real.log dk + Real.log u)) :=
      mul_le_mul ht_le hlog_base (Real.log_nonneg (by
        rw [le_div_iff₀ hδ_pos]; nlinarith [two_lt_exp_one])) (by positivity)
    have h2 : (2 * δ * K * Real.log n / (dk * Real.log dk)) * (12 * (Real.log dk + Real.log u)) =
        (3 / 32) * ε * ((Real.log dk + Real.log u) / (1 + Real.log u)) *
          (Real.log n / (dk * Real.log dk)) := by
      rw [hδ_def, hL_eq]
      field_simp [(by linarith : K ≠ 0), (by linarith : 1 + Real.log u ≠ 0),
        (by linarith : dk ≠ 0), hlog_dk_pos.ne']
      ring
    have h3 : (Real.log dk + Real.log u) / (1 + Real.log u) ≤ 3 * Real.log dk := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h4 : (3 / 32) * ε * ((Real.log dk + Real.log u) / (1 + Real.log u)) *
        (Real.log n / (dk * Real.log dk)) ≤ (ε / (2 * dk)) * Real.log n := by
      have hstep : (3 / 32) * ε * ((Real.log dk + Real.log u) / (1 + Real.log u)) ≤
          (3 / 32) * ε * (3 * Real.log dk) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      calc
        (3 / 32) * ε * ((Real.log dk + Real.log u) / (1 + Real.log u)) *
            (Real.log n / (dk * Real.log dk))
          ≤ ((3 / 32) * ε * (3 * Real.log dk)) * (Real.log n / (dk * Real.log dk)) :=
              mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = (9 / 32) * ε * Real.log n / dk := by
              field_simp [hlog_dk_pos.ne', (by linarith : dk ≠ 0)]
              ring
        _ ≤ (ε / (2 * dk)) * Real.log n := by
              rw [div_le_iff₀ (by linarith)]
              have hle1 : (9 / 32 : ℝ) * ε * Real.log n ≤ (1 / 2) * ε * Real.log n := by
                nlinarith
              have heq2 : (ε / (2 * dk)) * Real.log n * dk = (1 / 2) * ε * Real.log n := by
                field_simp [(by linarith : dk ≠ 0)]
              linarith
    exact h1.trans (h2.le.trans h4)
  calc
    (2 * Real.exp 1 * dk / δ) ^ t = Real.exp ((t : ℝ) * Real.log (2 * Real.exp 1 * dk / δ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
    _ ≤ Real.exp ((ε / (2 * dk)) * Real.log n) := Real.exp_le_exp.mpr hexp_bound
    _ = n ^ (ε / (2 * dk)) := by rw [Real.rpow_def_of_pos (by linarith), mul_comm]

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
    rw [Finset.prod_insert hx]
    have h1 : 1 ≤ f x := hf x (Finset.mem_insert_self x s')
    have h2 : 1 ≤ ∏ i ∈ s', f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma single_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert x s' hx ih =>
    rw [Finset.prod_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · have hprod1 : 1 ≤ ∏ i ∈ s', f i :=
        one_le_prod_real s' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfa0 : 0 ≤ f a := by linarith [hf a ha]
      nlinarith
    · have h1 : f a ≤ ∏ i ∈ s', f i :=
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) ha'
      have hfx1 : 1 ≤ f x := hf x (Finset.mem_insert_self x s')
      have hfa0 : 0 ≤ f a := by linarith [hf a ha]
      nlinarith

/-- **Theorem 5.1 (`\label{thm:unequal}`)**:
For any $0 < \varepsilon < 1$, non-decreasing weight function $w(x) \ge 1$, and non-decreasing
dimensions $2 \le d_0 \le \dots \le d_{k-1}$ satisfying the upper and lower mean-score
comparability bounds with constants $K, L > 0$,
$$R_{\mathbb{F}}^{rc}(\bigotimes_{i=0}^{k-1} M_i, 2 d_{k-1} n^{1 - \gamma}) \le n^\varepsilon,
\qquad \gamma = \frac{c L \varepsilon^2}{d_{k-1} \log d_{k-1} \cdot K^2 \log^2(e K/\varepsilon)},$$
for an absolute constant $c > 0$. -/
theorem rowColumnRigidity_piKronecker_weighted_le {F : Type*} [Field F] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
        {w : ℕ → ℝ} (hw_mono : Monotone w) (hw_ge : ∀ x : ℕ, 2 ≤ x → 1 ≤ w x)
        {k : ℕ} (hk : 1 ≤ k) {d : Fin k → ℕ}
        (hd : ∀ i : Fin k, 2 ≤ d i) (hd_mono : Monotone d)
        {L K : ℝ} (hL : 0 < L) (hK : 0 < K)
        (h_upper : tupleMeanScore d w ≤
          K * (∑ i : Fin k, Real.log (d i) / Real.log (d ⟨k - 1, by omega⟩)) *
            (w (d ⟨0, by omega⟩) / (d ⟨k - 1, by omega⟩ : ℝ)))
        (h_lower : L * (∑ i : Fin k, Real.log (d i) / Real.log (d ⟨k - 1, by omega⟩)) *
            (w (d ⟨k - 1, by omega⟩) / (d ⟨k - 1, by omega⟩ : ℝ)) ≤
          tupleMeanScore d w)
        (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F),
        let dk : ℝ := (d ⟨k - 1, by omega⟩ : ℝ)
        let n : ℝ := ∏ i : Fin k, (d i : ℝ)
        let γ : ℝ :=
          c * L * ε ^ 2 / (dk * Real.log dk * K ^ 2 * Real.log (Real.exp 1 * K / ε) ^ 2)
        (rowColumnRigidity (piKronecker M) ⌊2 * dk * n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ ε := by
  refine ⟨1 / 393216, by norm_num, ?_⟩
  intro ε hε0 hε1 w hw_mono hw_ge k hk d hd hd_mono L K hL hK h_upper h_lower M dk n γ
  let i0 : Fin k := ⟨0, by omega⟩
  let ik : Fin k := ⟨k - 1, by omega⟩
  have hd_le_dk : ∀ i : Fin k, (d i : ℝ) ≤ dk := fun i ↦
    Nat.cast_le.mpr (hd_mono (Nat.le_pred_of_lt i.isLt))
  have hdk_ge2 : 2 ≤ dk := by dsimp only [dk]; exact_mod_cast hd ik
  have hlog_dk_gt : 1 / 2 < Real.log dk := half_lt_log_of_two_le hdk_ge2
  have hlog_dk_pos : 0 < Real.log dk := by linarith
  have hw0_ge1 : 1 ≤ w (d i0) := hw_ge (d i0) (hd i0)
  have hwk_ge1 : 1 ≤ w (d ik) := hw_ge (d ik) (hd ik)
  have hwi_ge_w0 : ∀ i : Fin k, w (d i0) ≤ w (d i) := fun i ↦
    hw_mono (hd_mono (Nat.zero_le _))
  have hwi_le_wk : ∀ i : Fin k, w (d i) ≤ w (d ik) := fun i ↦
    hw_mono (hd_mono (Nat.le_pred_of_lt i.isLt))
  have hn_ge2 : 2 ≤ n := by
    have h1 : (d i0 : ℝ) ≤ n := by
      dsimp only [n]
      exact single_le_prod_real Finset.univ (fun i : Fin k ↦ (d i : ℝ)) (fun i _ ↦ by
        have : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
        linarith) (Finset.mem_univ i0)
    have hd0 : (2 : ℝ) ≤ (d i0 : ℝ) := by exact_mod_cast hd i0
    linarith
  have hn_pos : 0 < n := by linarith
  have hlog_n_eq : Real.log n = ∑ i : Fin k, Real.log (d i) := by
    dsimp only [n]
    rw [Real.log_prod fun i _ ↦ by
      have : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
      linarith]
  have hlog_n_pos : 0 < Real.log n := Real.log_pos (by linarith)
  set Slog : ℝ := ∑ i : Fin k, Real.log (d i) / Real.log dk
  have hSlog_eq : Slog = Real.log n / Real.log dk := by
    dsimp only [Slog]
    rw [← Finset.sum_div, hlog_n_eq]
  have hSlog_le_k : Slog ≤ (k : ℝ) := by
    calc
      Slog ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [div_le_one hlog_dk_pos]
        exact Real.log_le_log (by
          have : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
          linarith) (hd_le_dk i)
      _ = (k : ℝ) := by simp
  set m : ℝ := tupleMeanScore d w
  have hm_ge : (k : ℝ) * (w (d i0) / dk) ≤ m := by
    dsimp only [m]
    rw [tupleMeanScore_eq_sum]
    calc
      (k : ℝ) * (w (d i0) / dk) = ∑ _i : Fin k, w (d i0) / dk := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, w (d i) / (d i : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hdi_pos : 0 < (d i : ℝ) := by
          have : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
          linarith
        exact div_le_div₀ (by linarith [hwi_ge_w0 i] : 0 ≤ w (d i))
          (hwi_ge_w0 i) hdi_pos (hd_le_dk i)
  have hm_pos : 0 < m := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have : 0 < (k : ℝ) * (w (d i0) / dk) := by positivity
    linarith
  have hK_ge1 : 1 ≤ K := by
    have h1 : m ≤ K * (k : ℝ) * (w (d i0) / dk) := by
      have h_up' : m ≤ K * Slog * (w (d i0) / dk) := h_upper
      have h2 : K * Slog * (w (d i0) / dk) ≤ K * (k : ℝ) * (w (d i0) / dk) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSlog_le_k hK.le) (by positivity)
      linarith
    have h2 : K * (k : ℝ) * (w (d i0) / dk) ≤ K * m := by
      have : K * ((k : ℝ) * (w (d i0) / dk)) ≤ K * m := mul_le_mul_of_nonneg_left hm_ge hK.le
      linarith
    exact (le_mul_iff_one_le_left hm_pos).mp (h1.trans h2)
  set δ : ℝ := ε / (256 * K * Real.log (Real.exp 1 * K / ε))
  have hL_log : Real.log (Real.exp 1 * K / ε) = 1 + Real.log (K / ε) := by
    have hrw : Real.exp 1 * K / ε = Real.exp 1 * (K / ε) := by ring
    rw [hrw, Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp]
  have hu_gt1 : 1 < K / ε := (one_lt_div hε0).mpr (by linarith)
  have hlog_u_pos : 0 < Real.log (K / ε) := Real.log_pos hu_gt1
  have hL_gt1 : 1 < Real.log (Real.exp 1 * K / ε) := by linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt1 : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by positivity)]
    have hKL : 1 ≤ K * Real.log (Real.exp 1 * K / ε) :=
      one_le_mul_of_one_le_of_one_le hK_ge1 hL_gt1.le
    linarith
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    positivity
  by_cases hγ_log : Real.log 2 ≤ γ * Real.log n
  · have htail_sum :
        ((highScoreSet d w (δ * m)).card : ℝ) + ((lowScoreSet d w (δ * m)).card : ℝ) ≤
          n ^ (1 - γ) := by
      have hh := card_highScoreSet_mul_mean_le d w hd (fun i ↦ by linarith [hwi_ge_w0 i])
        (by linarith : 0 < w (d ik)) hwi_le_wk hδ_pos hδ_lt1 hm_pos
      have hl := card_lowScoreSet_mul_mean_le d w hd (fun i ↦ by linarith [hwi_ge_w0 i])
        (by linarith : 0 < w (d ik)) hwi_le_wk hδ_pos hδ_lt1 hm_pos
      have hexp_le :
          Real.exp (-(δ ^ 2 * m) / (3 * w (d ik))) ≤ Real.exp (-2 * γ * Real.log n) := by
        refine Real.exp_le_exp.mpr ?_
        have hδ_sq : δ ^ 2 = ε ^ 2 / (256 ^ 2 * K ^ 2 * Real.log (Real.exp 1 * K / ε) ^ 2) := by
          dsimp only [δ]; ring
        have hm_low : L * (Real.log n / Real.log dk) * (w (d ik) / dk) ≤ m := by
          have h := h_lower
          rwa [← hSlog_eq]
        have hprod1 :
            δ ^ 2 * (L * (Real.log n / Real.log dk) * (w (d ik) / dk)) ≤ δ ^ 2 * m :=
          mul_le_mul_of_nonneg_left hm_low (sq_nonneg δ)
        have h_id : δ ^ 2 * (L * (Real.log n / Real.log dk) * (w (d ik) / dk)) / (3 * w (d ik)) =
            2 * γ * Real.log n := by
          rw [hδ_sq]
          dsimp only [γ]
          field_simp [(by linarith : w (d ik) ≠ 0), (by linarith : dk ≠ 0), hlog_dk_pos.ne',
            hK.ne', (by linarith : Real.log (Real.exp 1 * K / ε) ≠ 0)]
          ring
        have hdiv_le : 2 * γ * Real.log n ≤ δ ^ 2 * m / (3 * w (d ik)) := by
          rw [← h_id]
          exact div_le_div_of_nonneg_right hprod1 (by positivity)
        have hneg : -(δ ^ 2 * m) / (3 * w (d ik)) = -(δ ^ 2 * m / (3 * w (d ik))) := neg_div _ _
        linarith
      have h2exp : 2 * Real.exp (-2 * γ * Real.log n) ≤ Real.exp (-γ * Real.log n) := by
        calc
          2 * Real.exp (-2 * γ * Real.log n)
            = Real.exp (Real.log 2) * Real.exp (-2 * γ * Real.log n) := by
                rw [Real.exp_log (by norm_num)]
          _ = Real.exp (Real.log 2 + -2 * γ * Real.log n) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-γ * Real.log n) := Real.exp_le_exp.mpr (by linarith)
      calc
        ((highScoreSet d w (δ * m)).card : ℝ) + ((lowScoreSet d w (δ * m)).card : ℝ)
          ≤ n * Real.exp (-(δ ^ 2 * m) / (3 * w (d ik))) +
              n * Real.exp (-(δ ^ 2 * m) / (3 * w (d ik))) := add_le_add hh hl
        _ = n * (2 * Real.exp (-(δ ^ 2 * m) / (3 * w (d ik)))) := by ring
        _ ≤ n * (2 * Real.exp (-2 * γ * Real.log n)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hn_pos.le
        _ ≤ n * Real.exp (-γ * Real.log n) :=
              mul_le_mul_of_nonneg_left h2exp hn_pos.le
        _ = Real.exp (Real.log n) * Real.exp (-γ * Real.log n) := by rw [Real.exp_log hn_pos]
        _ = Real.exp (Real.log n * (1 - γ)) := by rw [← Real.exp_add]; congr 1; ring
        _ = n ^ (1 - γ) := (Real.rpow_def_of_pos hn_pos (1 - γ)).symm
    set r₀ : ℕ := (highScoreSet d w (δ * m)).card + (lowScoreSet d w (δ * m)).card
    have hr₀_le : (r₀ : ℝ) ≤ n ^ (1 - γ) := by simpa [r₀] using htail_sum
    have hrank_le : (2 * d ik - 2) * r₀ ≤ ⌊2 * dk * n ^ (1 - γ)⌋₊ := by
      refine Nat.le_floor ?_
      have hd2_le : ((2 * d ik - 2 : ℕ) : ℝ) ≤ 2 * dk := by
        have hcast : ((2 * d ik - 2 : ℕ) : ℝ) ≤ ((2 * d ik : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.sub_le _ _)
        simpa [dk] using hcast
      calc
        (((2 * d ik - 2) * r₀ : ℕ) : ℝ) = ((2 * d ik - 2 : ℕ) : ℝ) * (r₀ : ℝ) := Nat.cast_mul _ _
        _ ≤ (2 * dk) * n ^ (1 - γ) :=
            mul_le_mul hd2_le hr₀_le (Nat.cast_nonneg _) (by positivity)
    set B : ℕ := max (maxColCandidates d w (δ * m)) (maxRowCandidates d w (δ * m))
    have hB_le : (B : ℝ) ≤ n ^ (ε / (2 * dk)) := by
      have hw_all : ∀ i : Fin k, w (d i0) ≤ w (d i) := hwi_ge_w0
      have ht_tmax : ∀ t : ℕ, 1 ≤ t → t ≤ ⌊2 * (δ * m) / w (d i0)⌋₊ →
          (t : ℝ) ≤ 2 * δ * K * Real.log n / (dk * Real.log dk) := by
        intro t _ ht_fl
        have ht1 : (t : ℝ) ≤ 2 * (δ * m) / w (d i0) :=
          (Nat.le_floor_iff (by positivity)).mp ht_fl
        have hm_up : m ≤ K * (Real.log n / Real.log dk) * (w (d i0) / dk) := by
          have h := h_upper
          rwa [← hSlog_eq]
        calc
          (t : ℝ) ≤ 2 * (δ * m) / w (d i0) := ht1
          _ ≤ 2 * (δ * (K * (Real.log n / Real.log dk) * (w (d i0) / dk))) / w (d i0) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_up hδ_pos.le)
                  (by norm_num)) (by linarith)
          _ = 2 * δ * K * Real.log n / (dk * Real.log dk) := by
              field_simp [(by linarith : w (d i0) ≠ 0), (by linarith : dk ≠ 0), hlog_dk_pos.ne']
      have hrow_le : (maxRowCandidates d w (δ * m) : ℝ) ≤ n ^ (ε / (2 * dk)) := by
        have h1 : (maxRowCandidates d w (δ * m) : ℝ) ≤
            ∑ i ∈ Finset.range (min k ⌊2 * (δ * m) / w (d i0)⌋₊ + 1), (k.choose i : ℝ) := by
          exact_mod_cast maxRowCandidates_le_choose_sum (by linarith) hw_all
        set t := min k ⌊2 * (δ * m) / w (d i0)⌋₊
        rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
        · refine h1.trans ?_
          simp only [ht0, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
            Nat.cast_one]
          exact Real.one_le_rpow (by linarith) (by positivity)
        · have h2 := sum_choose_le_exp_div_pow (k := t) (n := k) (Nat.min_le_left _ _)
          have hbase_le : Real.exp 1 * (k : ℝ) / (t : ℝ) ≤ 2 * Real.exp 1 * dk / δ := by
            have ht_ge : δ * (k : ℝ) / dk ≤ (t : ℝ) := by
              by_cases hmin : k ≤ ⌊2 * (δ * m) / w (d i0)⌋₊
              · have htk : (t : ℝ) = (k : ℝ) := by simp [t, Nat.min_eq_left hmin]
                rw [htk, div_le_iff₀ (by linarith)]
                calc
                  δ * (k : ℝ) ≤ dk * (k : ℝ) :=
                    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
                  _ = (k : ℝ) * dk := mul_comm _ _
              · push Not at hmin
                have htf : t = ⌊2 * (δ * m) / w (d i0)⌋₊ := Nat.min_eq_right hmin.le
                have hlt : 2 * (δ * m) / w (d i0) < (t : ℝ) + 1 := by
                  rw [htf]; exact Nat.lt_floor_add_one _
                have ht2 : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by
                  have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
                  linarith
                have hm_k : 2 * δ * (k : ℝ) / dk ≤ 2 * (δ * m) / w (d i0) := by
                  rw [div_le_div_iff₀ (by linarith) (by linarith)]
                  have hmk := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hm_ge (by positivity : 0 ≤ 2 * δ))
                    (by linarith : 0 ≤ dk)
                  have hwk : 2 * δ * ((k : ℝ) * (w (d i0) / dk)) * dk =
                      2 * δ * (k : ℝ) * w (d i0) := by
                    field_simp [(by linarith : dk ≠ 0)]
                  linarith
                have h2eq : 2 * (δ * (k : ℝ) / dk) = 2 * δ * (k : ℝ) / dk := by ring
                linarith
            rw [div_le_div_iff₀ (by exact_mod_cast ht_pos) hδ_pos]
            calc
              Real.exp 1 * (k : ℝ) * δ = Real.exp 1 * dk * (δ * (k : ℝ) / dk) := by
                field_simp [(by linarith : dk ≠ 0)]
              _ ≤ Real.exp 1 * dk * (t : ℝ) :=
                mul_le_mul_of_nonneg_left ht_ge (by positivity)
              _ ≤ 2 * Real.exp 1 * dk * (t : ℝ) := by
                have hnonneg : 0 ≤ Real.exp 1 * dk * (t : ℝ) := by positivity
                linarith
          have hpow : (Real.exp 1 * (k : ℝ) / (t : ℝ)) ^ t ≤ (2 * Real.exp 1 * dk / δ) ^ t :=
            pow_le_pow_left₀ (by positivity) hbase_le t
          exact h1.trans (h2.trans (hpow.trans (cand_rpow_bound hn_ge2 hdk_ge2 hK_ge1 hε0 hε1 rfl t
            ht_pos (ht_tmax t ht_pos (Nat.min_le_right _ _)))))
      have hcol_le : (maxColCandidates d w (δ * m) : ℝ) ≤ n ^ (ε / (2 * dk)) := by
        have hδm_le : δ * m ≤ m := mul_le_of_le_one_left hm_pos.le hδ_lt1.le
        have hraw := maxColCandidates_le_choose_sum_mul_pow (Nat.one_le_of_lt (hd ik))
          (fun i ↦ hd_mono (Nat.le_pred_of_lt i.isLt)) (by linarith : 0 < w (d i0))
          hw_all hδm_le
        dsimp only at hraw
        set s := min k ⌊2 * m / w (d i0)⌋₊
        set t' := min s ⌊2 * (δ * m) / w (d i0)⌋₊
        have h1 : (maxColCandidates d w (δ * m) : ℝ) ≤
            (∑ i ∈ Finset.range (t' + 1), (s.choose i : ℝ)) * dk ^ t' := by
          have hcast : ((maxColCandidates d w (δ * m) : ℕ) : ℝ) ≤
              (((∑ i ∈ Finset.range (t' + 1), s.choose i) * d ik ^ t' : ℕ) : ℝ) :=
            Nat.cast_le.mpr hraw
          simpa [dk] using hcast
        rcases Nat.eq_zero_or_pos t' with ht0 | ht_pos
        · refine h1.trans ?_
          simp only [ht0, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
            Nat.cast_one, pow_zero, mul_one]
          exact Real.one_le_rpow (by linarith) (by positivity)
        · have h2 := sum_choose_le_exp_div_pow (k := t') (n := s) (Nat.min_le_left _ _)
          have hbase_le : Real.exp 1 * (s : ℝ) / (t' : ℝ) ≤ 2 * Real.exp 1 / δ := by
            have hs_le : (s : ℝ) ≤ 2 * m / w (d i0) :=
              (Nat.le_floor_iff (by positivity)).mp (Nat.min_le_right _ _)
            have hs_pos : 1 ≤ s := ht_pos.trans_le (Nat.min_le_left _ _)
            have hsm_ge : δ * m / w (d i0) ≤ (s : ℝ) := by
              by_cases hk_min : k ≤ ⌊2 * m / w (d i0)⌋₊
              · have hsk : (s : ℝ) = (k : ℝ) := by simp [s, Nat.min_eq_left hk_min]
                rw [hsk, div_le_iff₀ (by linarith)]
                have hm_up : m ≤ K * (k : ℝ) * (w (d i0) / dk) := by
                  have h_up' : m ≤ K * Slog * (w (d i0) / dk) := h_upper
                  have h2' : K * Slog * (w (d i0) / dk) ≤ K * (k : ℝ) * (w (d i0) / dk) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSlog_le_k hK.le)
                      (by positivity)
                  linarith
                have hδK : δ * K ≤ 1 := by
                  dsimp only [δ]
                  have hdiv : ε / (256 * K * Real.log (Real.exp 1 * K / ε)) * K =
                      ε / (256 * Real.log (Real.exp 1 * K / ε)) := by
                    field_simp [hK.ne']
                  rw [hdiv, div_le_one (by positivity)]
                  linarith
                have hwd : w (d i0) / dk ≤ w (d i0) :=
                  div_le_self (by linarith) (by linarith)
                calc
                  δ * m ≤ δ * (K * (k : ℝ) * (w (d i0) / dk)) :=
                    mul_le_mul_of_nonneg_left hm_up hδ_pos.le
                  _ = (δ * K) * ((k : ℝ) * (w (d i0) / dk)) := by ring
                  _ ≤ 1 * ((k : ℝ) * w (d i0)) :=
                    mul_le_mul hδK (mul_le_mul_of_nonneg_left hwd (Nat.cast_nonneg k))
                      (by positivity) zero_le_one
                  _ = (k : ℝ) * w (d i0) := one_mul _
              · push Not at hk_min
                have hsf : s = ⌊2 * m / w (d i0)⌋₊ := Nat.min_eq_right hk_min.le
                have hlt : 2 * m / w (d i0) < (s : ℝ) + 1 := by
                  rw [hsf]; exact Nat.lt_floor_add_one _
                have hs2 : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by
                  have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
                  linarith
                have hδm_div : δ * m / w (d i0) ≤ m / w (d i0) :=
                  div_le_div_of_nonneg_right hδm_le (by linarith)
                have h2m : 2 * m / w (d i0) = 2 * (m / w (d i0)) := by ring
                linarith
            have ht_ge : δ * m / w (d i0) ≤ (t' : ℝ) := by
              by_cases hmin : s ≤ ⌊2 * (δ * m) / w (d i0)⌋₊
              · have hts : (t' : ℝ) = (s : ℝ) := by simp [t', Nat.min_eq_left hmin]
                rwa [hts]
              · push Not at hmin
                have htf : t' = ⌊2 * (δ * m) / w (d i0)⌋₊ := Nat.min_eq_right hmin.le
                have hlt : 2 * (δ * m) / w (d i0) < (t' : ℝ) + 1 := by
                  rw [htf]; exact Nat.lt_floor_add_one _
                have ht2 : (t' : ℝ) + 1 ≤ 2 * (t' : ℝ) := by
                  have : (1 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht_pos
                  linarith
                have h2eq : 2 * (δ * m) / w (d i0) = 2 * (δ * m / w (d i0)) := by ring
                linarith
            rw [div_le_div_iff₀ (by exact_mod_cast ht_pos) hδ_pos]
            have hmul := mul_le_mul_of_nonneg_left ht_ge (by positivity : 0 ≤ 2 * Real.exp 1)
            have hid : 2 * Real.exp 1 * (δ * m / w (d i0)) =
                (Real.exp 1 * (2 * m / w (d i0))) * δ := by ring
            have hs_mul : Real.exp 1 * (s : ℝ) * δ ≤ Real.exp 1 * (2 * m / w (d i0)) * δ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (Real.exp_pos 1).le)
                hδ_pos.le
            linarith
          have hpow : (Real.exp 1 * (s : ℝ) / (t' : ℝ)) ^ t' * dk ^ t' ≤
              (2 * Real.exp 1 * dk / δ) ^ t' := by
            calc
              (Real.exp 1 * (s : ℝ) / (t' : ℝ)) ^ t' * dk ^ t'
                ≤ (2 * Real.exp 1 / δ) ^ t' * dk ^ t' :=
                    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase_le t')
                      (by positivity)
              _ = (2 * Real.exp 1 / δ * dk) ^ t' := (mul_pow _ _ t').symm
              _ = (2 * Real.exp 1 * dk / δ) ^ t' := by ring
          exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans
            (hpow.trans (cand_rpow_bound hn_ge2 hdk_ge2 hK_ge1 hε0 hε1 rfl t' ht_pos
              (ht_tmax t' ht_pos (Nat.min_le_right _ _)))))
      dsimp only [B]
      rw [Nat.cast_max]
      exact max_le hcol_le hrow_le
    have hrig :
        rowColumnRigidity (piKronecker M) ⌊2 * dk * n ^ (1 - γ)⌋₊ ≤ B ^ (2 * d ik - 2) :=
      (rowColumnRigidity_anti (piKronecker M) hrank_le).trans
        (rowColumnRigidity_piKronecker_le_vMatrix hd (hd ik)
          (fun i ↦ hd_mono (Nat.le_pred_of_lt i.isLt)) M r₀ B
          fun X ↦ rowColumnRigidity_vMatrixKronecker_le w (δ * m) X)
    calc
      (rowColumnRigidity (piKronecker M) ⌊2 * dk * n ^ (1 - γ)⌋₊ : ℝ)
        ≤ (B ^ (2 * d ik - 2) : ℕ) := Nat.cast_le.mpr hrig
      _ = (B : ℝ) ^ (2 * d ik - 2) := Nat.cast_pow B _
      _ ≤ (n ^ (ε / (2 * dk))) ^ (2 * d ik - 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le _
      _ = n ^ ((ε / (2 * dk)) * ((2 * d ik - 2 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      _ ≤ n ^ ε := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            have hd2_le : ((2 * d ik - 2 : ℕ) : ℝ) ≤ 2 * dk := by
              have hcast : ((2 * d ik - 2 : ℕ) : ℝ) ≤ ((2 * d ik : ℕ) : ℝ) :=
                Nat.cast_le.mpr (Nat.sub_le _ _)
              simpa [dk] using hcast
            calc
              (ε / (2 * dk)) * ((2 * d ik - 2 : ℕ) : ℝ)
                ≤ (ε / (2 * dk)) * (2 * dk) :=
                    mul_le_mul_of_nonneg_left hd2_le (by positivity)
              _ = ε := div_mul_cancel₀ ε (by linarith)
  · push Not at hγ_log
    have hn_rpow : 1 / 2 ≤ n ^ (-γ) := by
      rw [Real.rpow_def_of_pos hn_pos]
      have h2eq : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [h2eq]
      exact Real.exp_le_exp.mpr (by linarith)
    have hcard_le_fl : Fintype.card (TupleIndex d) ≤ ⌊2 * dk * n ^ (1 - γ)⌋₊ := by
      refine Nat.le_floor ?_
      have hcard_eq : (Fintype.card (TupleIndex d) : ℝ) = n := by
        rw [Fintype.card_pi, Nat.cast_prod]
        simp [n]
      rw [hcard_eq, Real.rpow_sub hn_pos, Real.rpow_one]
      have hmul : 2 * dk * (n / n ^ γ) = (2 * dk * n ^ (-γ)) * n := by
        rw [Real.rpow_neg hn_pos.le]
        ring
      have hcoef : 1 ≤ 2 * dk * n ^ (-γ) := by
        have h1 : 1 ≤ 2 * dk * (1 / 2 : ℝ) := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hn_rpow (by positivity))
      rw [hmul]
      exact le_mul_of_one_le_left hn_pos.le hcoef
    have hzero : rowColumnRigidity (piKronecker M) ⌊2 * dk * n ^ (1 - γ)⌋₊ = 0 :=
      rowColumnRigidity_eq_zero_of_rank_le ((piKronecker M).rank_le_card_height.trans hcard_le_fl)
    rw [hzero, Nat.cast_zero]
    exact Real.rpow_nonneg hn_pos.le ε

/-- **Theorem 5.1 (`\label{thm:unequal}`), `log(K/ε)` form for `2 ≤ K / ε` (in particular for
`0 < ε ≤ 1 / 2`)**: whenever `2 ≤ K / ε`, `log²(eK/ε) ≤ 9 log²(K/ε)`, yielding
$\gamma = c' L \varepsilon^2 / (d_{k-1} \log d_{k-1} \cdot K^2 \log^2(K/\varepsilon))$. -/
theorem rowColumnRigidity_piKronecker_weighted_le_of_two_le_div {F : Type*} [Field F] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
        {w : ℕ → ℝ} (hw_mono : Monotone w) (hw_ge : ∀ x : ℕ, 2 ≤ x → 1 ≤ w x)
        {k : ℕ} (hk : 1 ≤ k) {d : Fin k → ℕ}
        (hd : ∀ i : Fin k, 2 ≤ d i) (hd_mono : Monotone d)
        {L K : ℝ} (hL : 0 < L) (hK : 0 < K) (hKε : 2 ≤ K / ε)
        (h_upper : tupleMeanScore d w ≤
          K * (∑ i : Fin k, Real.log (d i) / Real.log (d ⟨k - 1, by omega⟩)) *
            (w (d ⟨0, by omega⟩) / (d ⟨k - 1, by omega⟩ : ℝ)))
        (h_lower : L * (∑ i : Fin k, Real.log (d i) / Real.log (d ⟨k - 1, by omega⟩)) *
            (w (d ⟨k - 1, by omega⟩) / (d ⟨k - 1, by omega⟩ : ℝ)) ≤
          tupleMeanScore d w)
        (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F),
        let dk : ℝ := (d ⟨k - 1, by omega⟩ : ℝ)
        let n : ℝ := ∏ i : Fin k, (d i : ℝ)
        let γ : ℝ := c * L * ε ^ 2 / (dk * Real.log dk * K ^ 2 * Real.log (K / ε) ^ 2)
        (rowColumnRigidity (piKronecker M) ⌊2 * dk * n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ ε := by
  obtain ⟨c_w, hc_w, hthm51⟩ := rowColumnRigidity_piKronecker_weighted_le (F := F)
  refine ⟨c_w / 9, by positivity, ?_⟩
  intro ε hε0 hε1 w hw_mono hw_ge k hk d hd hd_mono L K hL hK hKε h_upper h_lower M dk n γ
  have hlog2 : 1 / 2 < Real.log (K / ε) := half_lt_log_of_two_le hKε
  have hL_eq : Real.log (Real.exp 1 * K / ε) = 1 + Real.log (K / ε) := by
    have hrw : Real.exp 1 * K / ε = Real.exp 1 * (K / ε) := by ring
    rw [hrw, Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp]
  have hL_pos : 0 < Real.log (Real.exp 1 * K / ε) := by linarith
  have hsq : Real.log (Real.exp 1 * K / ε) ^ 2 ≤ 9 * Real.log (K / ε) ^ 2 := by
    rw [hL_eq]; nlinarith
  have hdk_ge2 : 2 ≤ dk := by dsimp only [dk]; exact_mod_cast hd ⟨k - 1, by omega⟩
  have hlog_dk_pos : 0 < Real.log dk := by linarith [half_lt_log_of_two_le hdk_ge2]
  have hn_ge2 : 2 ≤ n := by
    have h1 : (d ⟨0, by omega⟩ : ℝ) ≤ n := by
      dsimp only [n]
      exact single_le_prod_real Finset.univ (fun i : Fin k ↦ (d i : ℝ)) (fun i _ ↦ by
        have : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
        linarith) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
    have hd0 : (2 : ℝ) ≤ (d ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hd ⟨0, by omega⟩
    linarith
  set γ' : ℝ :=
    c_w * L * ε ^ 2 / (dk * Real.log dk * K ^ 2 * Real.log (Real.exp 1 * K / ε) ^ 2)
  have hγ_le : γ ≤ γ' := by
    have hden : dk * Real.log dk * K ^ 2 * Real.log (Real.exp 1 * K / ε) ^ 2 ≤
        9 * (dk * Real.log dk * K ^ 2 * Real.log (K / ε) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ dk * Real.log dk * K ^ 2)
      linarith
    have hγ_eq : γ = c_w * L * ε ^ 2 /
        (9 * (dk * Real.log dk * K ^ 2 * Real.log (K / ε) ^ 2)) := by
      dsimp only [γ]; ring
    rw [hγ_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hfl : ⌊2 * dk * n ^ (1 - γ')⌋₊ ≤ ⌊2 * dk * n ^ (1 - γ)⌋₊ := by
    refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  exact (Nat.cast_le.mpr (rowColumnRigidity_anti (piKronecker M) hfl)).trans
    (hthm51 hε0 hε1 hw_mono hw_ge hk hd hd_mono hL hK h_upper h_lower M)

/-- **Theorem 5.1 (`\label{thm:unequal}`), real-domain weight function `w : ℝ → ℝ`**: direct
formulation for any non-decreasing function `w : ℝ → ℝ` with `w ≥ 1` on `[2, ∞)`. -/
theorem rowColumnRigidity_piKronecker_weighted_real_le {F : Type*} [Field F] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ {w : ℝ → ℝ}, MonotoneOn w (Set.Ici 2) → (∀ x : ℝ, 2 ≤ x → 1 ≤ w x) →
          ∀ {k : ℕ} (hk : 1 ≤ k) {d : Fin k → ℕ},
            (∀ i : Fin k, 2 ≤ d i) → Monotone d →
            ∀ {L K : ℝ}, 0 < L → 0 < K →
              (∑ i : Fin k, w (d i) / (d i : ℝ)) ≤
                K * (∑ i : Fin k, Real.log (d i) / Real.log (d ⟨k - 1, by omega⟩)) *
                  (w (d ⟨0, by omega⟩) / (d ⟨k - 1, by omega⟩ : ℝ)) →
              L * (∑ i : Fin k, Real.log (d i) / Real.log (d ⟨k - 1, by omega⟩)) *
                  (w (d ⟨k - 1, by omega⟩) / (d ⟨k - 1, by omega⟩ : ℝ)) ≤
                (∑ i : Fin k, w (d i) / (d i : ℝ)) →
              ∀ (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F),
                let dk : ℝ := (d ⟨k - 1, by omega⟩ : ℝ)
                let n : ℝ := ∏ i : Fin k, (d i : ℝ)
                let γ : ℝ :=
                  c * L * ε ^ 2 / (dk * Real.log dk * K ^ 2 * Real.log (Real.exp 1 * K / ε) ^ 2)
                (rowColumnRigidity (piKronecker M) ⌊2 * dk * n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ ε := by
  obtain ⟨c, hc, hthm⟩ := rowColumnRigidity_piKronecker_weighted_le (F := F)
  refine ⟨c, hc, fun {ε} hε0 hε1 {w} hw_mono hw_ge {k} hk {d} hd hd_mono {L K} hL hK hup hlo M ↦ ?_⟩
  let wNat : ℕ → ℝ := fun m ↦ if 2 ≤ m then w m else w 2
  have hwNat_mono : Monotone wNat := fun a b hab ↦ by
    dsimp only [wNat]
    by_cases ha : 2 ≤ a
    · have hb : 2 ≤ b := ha.trans hab
      rw [ite_eq_left ha, ite_eq_left hb]
      exact hw_mono (Set.mem_Ici.mpr (by exact_mod_cast ha))
        (Set.mem_Ici.mpr (by exact_mod_cast hb)) (Nat.cast_le.mpr hab)
    · rw [ite_eq_right ha]
      split_ifs with hb
      · exact hw_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by exact_mod_cast hb))
          (by exact_mod_cast hb)
      · exact le_rfl
  have hwNat_ge : ∀ m : ℕ, 2 ≤ m → 1 ≤ wNat m := fun m hm ↦ by
    simp only [wNat, ite_eq_left hm]; exact hw_ge m (by exact_mod_cast hm)
  have hmean : tupleMeanScore d wNat = ∑ i : Fin k, w (d i) / (d i : ℝ) := by
    rw [tupleMeanScore_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [wNat, hd i]
  have hd0 : wNat (d ⟨0, by omega⟩) = w (d ⟨0, by omega⟩) := ite_eq_left (hd _)
  have hdk : wNat (d ⟨k - 1, by omega⟩) = w (d ⟨k - 1, by omega⟩) := ite_eq_left (hd _)
  exact hthm hε0 hε1 hwNat_mono hwNat_ge hk hd hd_mono hL hK
    (by rwa [hmean, hd0]) (by rwa [hmean, hdk]) M

end WeightedTheorem

end Papers.arxiv_2103_05631
