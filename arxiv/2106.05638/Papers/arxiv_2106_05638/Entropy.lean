module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05638.Defs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_05638.Geometry

/-!
# Structural Entropy Bounds for Bichromatic Rectangular Visibility

Formalizes the structural entropy inequalities of arXiv:2106.05638:

## Main results

- `card_participating_ne_one`: the number of participating points is never `1`.
- `h_log_n_le_n_structuralEntropy` (`main.tex:346-348`): `h * log₂ n ≤ n * \mathcal{H}(S)`,
  underlying Corollary `cor:simple_lower_bound`.
- `theorem_structuralEntropy_le_log_h` (`main.tex:630-665`):
  `n * (\mathcal{H}(S) + 1) ≤ 8 * n * log₂ h` for every bichromatic point set (`h > 0`),
  proving `n(\mathcal{H}(S) + 1) ∈ O(n log h)`.
- `theorem_structuralEntropy_le_log_h_add_two`: unconditional variant holding also at `h = 0`.
-/

public section

namespace Papers.arxiv_2106_05638

/-- The number of participating points is never `1` (visibility is symmetric between opposite
colors). -/
theorem card_participating_ne_one {S : Finset ColoredPoint} :
    (participatingPoints S).card ≠ 1 := by
  intro h1
  obtain ⟨p, hpEq⟩ := Finset.card_eq_one.mp h1
  have hpMem : p ∈ participatingPoints S := by rw [hpEq]; exact Finset.mem_singleton_self p
  rcases (mem_participatingPoints_iff S p).mp hpMem with ⟨hpS, q, hqS, hqcol, hvis⟩
  have hqMem : q ∈ participatingPoints S :=
    (mem_participatingPoints_iff S q).mpr ⟨hqS, p, hpS, hqcol.symm, hvis.symm⟩
  rw [hpEq, Finset.mem_singleton] at hqMem
  exact hvis.2.2.1 hqMem.symm

/-- **Entropy lower bound for Corollary `cor:simple_lower_bound`** (`main.tex:346-348`):
`h * log₂ n ≤ n * \mathcal{H}(S)` where `h = |participatingPoints S|` and `n = |S|`. -/
theorem h_log_n_le_n_structuralEntropy {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) :
    ((participatingPoints S).card : ℝ) * Real.logb 2 (S.card : ℝ) ≤
      (S.card : ℝ) * structuralEntropy S := by
  classical
  by_cases hS : S.card = 0
  · have hEmp : S = ∅ := Finset.card_eq_zero.mp hS
    subst hEmp
    rw [participatingPoints_empty]
    simp
  have hn_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  obtain ⟨P, hP, hEq⟩ := exists_isRespectfulPartition_eq_structuralEntropy S
  rw [hEq]
  have hpart_sing : ∀ p ∈ participatingPoints S, ({p} : Finset ColoredPoint) ∈ P := by
    intro p hp
    have hpPart := (mem_participatingPoints_iff S p).mp hp
    have hpS : p ∈ S := hpPart.1
    rw [← hP.1.2.2] at hpS
    rcases Finset.mem_biUnion.mp hpS with ⟨A, hAP, hpA⟩
    rcases hP.2 A hAP with hcard1 | ⟨B, _, hmem, hsafe⟩
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hpq : p = q := Finset.mem_singleton.mp hpA
      subst hpq
      exact hAP
    · exact (lemma_safe hgp hpPart.1 (hmem p hpA) hsafe hpPart).elim
  let Ppart : Finset (Finset ColoredPoint) := (participatingPoints S).image (fun p ↦ {p})
  have hPpart_sub : Ppart ⊆ P := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    exact hpart_sing p hp
  have hPpart_card : Ppart.card = (participatingPoints S).card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h)
  have hterm_nonneg : ∀ A ∈ P,
      0 ≤ ((A.card : ℝ) / (S.card : ℝ)) * Real.logb 2 ((S.card : ℝ) / (A.card : ℝ)) := by
    intro A hA
    have hsub : A ⊆ S := fun p hp ↦ by
      rw [← hP.1.2.2]
      exact Finset.mem_biUnion.mpr ⟨A, hA, hp⟩
    have hposA : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (hP.1.1 A hA).card_pos
    have hge1 : (1 : ℝ) ≤ (S.card : ℝ) / (A.card : ℝ) := by
      rw [one_le_div hposA]
      exact_mod_cast Finset.card_le_card hsub
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.logb_nonneg (by norm_num) hge1)
  have hsum_le :
      ∑ A ∈ Ppart, ((A.card : ℝ) / (S.card : ℝ)) * Real.logb 2 ((S.card : ℝ) / (A.card : ℝ)) ≤
        partitionEntropy S.card P :=
    Finset.sum_le_sum_of_subset_of_nonneg hPpart_sub (fun A hA _ ↦ hterm_nonneg A hA)
  have hsum_eq :
      ∑ A ∈ Ppart, ((A.card : ℝ) / (S.card : ℝ)) * Real.logb 2 ((S.card : ℝ) / (A.card : ℝ)) =
        ((participatingPoints S).card : ℝ) / (S.card : ℝ) * Real.logb 2 (S.card : ℝ) := by
    have hconst : ∀ A ∈ Ppart,
        ((A.card : ℝ) / (S.card : ℝ)) * Real.logb 2 ((S.card : ℝ) / (A.card : ℝ)) =
          (1 / (S.card : ℝ)) * Real.logb 2 (S.card : ℝ) := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
      simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hPpart_card]
    ring
  rw [hsum_eq] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le hn_pos.le
  have hsimp : (S.card : ℝ) * (((participatingPoints S).card : ℝ) / (S.card : ℝ) *
      Real.logb 2 (S.card : ℝ)) =
      ((participatingPoints S).card : ℝ) * Real.logb 2 (S.card : ℝ) := by
    field_simp [hn_pos.ne']
  linarith

/-- Elementary real bound: for all `t ∈ [0, 1]`, `t * log₂ (1 / t) ≤ 1`. -/
theorem mul_logb_inv_le_one {t : ℝ} (ht0 : 0 ≤ t) :
    t * Real.logb 2 (1 / t) ≤ 1 := by
  by_cases h0 : t = 0
  · subst h0; simp
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog_e := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hexp htpos))
  rw [Real.log_div one_ne_zero (mul_pos hexp htpos).ne', Real.log_one, zero_sub,
    Real.log_mul hexp.ne' htpos.ne', Real.log_exp] at hlog_e
  have hlog_inv : Real.log (1 / t) = -Real.log t := by
    rw [Real.log_div one_ne_zero htpos.ne', Real.log_one, zero_sub]
  have hbound : t * Real.log (1 / t) ≤ 1 / Real.exp 1 := by
    rw [hlog_inv]
    have hsub : -Real.log t ≤ 1 / (Real.exp 1 * t) := by linarith
    have hm := mul_le_mul_of_nonneg_left hsub ht0
    have heq : t * (1 / (Real.exp 1 * t)) = 1 / Real.exp 1 := by
      field_simp [htpos.ne', hexp.ne']
    linarith
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hneg : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    rw [Real.exp_neg] at hneg
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hp] at hneg
      linarith
    have hl := Real.log_le_log (Real.exp_pos _) hexp_half
    rwa [Real.log_exp] at hl
  have hinv_e : 1 / Real.exp 1 ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hexp_ge2
  rw [Real.logb, mul_div_assoc', div_le_iff₀ hlog2]
  linarith

/-- Concavity bound on partition entropy: for any `k` positive reals summing to `M`,
`∑ i, a_i * log₂ (n / a_i) ≤ M * log₂ (n * k / M)`. -/
private theorem sum_mul_logb_le_uniform {ι : Type*} (s : Finset ι) (a : ι → ℝ) {n : ℝ}
    (hn : 0 < n) (ha : ∀ i ∈ s, 0 < a i) (hs : s.Nonempty) :
    ∑ i ∈ s, a i * Real.logb 2 (n / a i) ≤
      (∑ i ∈ s, a i) * Real.logb 2 (n * (s.card : ℝ) / (∑ i ∈ s, a i)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hMpos : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hs
  have hkpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hJ : (∑ i ∈ s, (1 / (s.card : ℝ)) * Real.negMulLog (a i)) ≤
      Real.negMulLog (∑ i ∈ s, (1 / (s.card : ℝ)) * a i) := by
    have h := Real.concaveOn_negMulLog.le_map_sum
      (t := s) (w := fun _ ↦ (1 : ℝ) / (s.card : ℝ)) (p := a)
      (fun _ _ ↦ div_nonneg zero_le_one hkpos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, hkpos.ne'])
      (fun i hi ↦ (ha i hi).le)
    simpa [smul_eq_mul] using h
  have hJmul : ∑ i ∈ s, Real.negMulLog (a i) ≤
      (s.card : ℝ) * Real.negMulLog ((∑ i ∈ s, a i) / (s.card : ℝ)) := by
    have h1 : (∑ i ∈ s, (1 / (s.card : ℝ)) * Real.negMulLog (a i)) =
        (1 / (s.card : ℝ)) * (∑ i ∈ s, Real.negMulLog (a i)) := by
      rw [Finset.mul_sum]
    have h2 : (∑ i ∈ s, (1 / (s.card : ℝ)) * a i) = (∑ i ∈ s, a i) / (s.card : ℝ) := by
      rw [← Finset.mul_sum, one_div_mul_eq_div]
    rw [h1, h2] at hJ
    have hm := mul_le_mul_of_nonneg_left hJ hkpos.le
    have hcancel : (s.card : ℝ) * (1 / (s.card : ℝ) * ∑ i ∈ s, Real.negMulLog (a i)) =
        ∑ i ∈ s, Real.negMulLog (a i) := by field_simp [hkpos.ne']
    linarith
  have hLHS : ∑ i ∈ s, a i * Real.log (n / a i) =
      (∑ i ∈ s, a i) * Real.log n + ∑ i ∈ s, Real.negMulLog (a i) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.log_div hn.ne' (ha i hi).ne', Real.negMulLog]
    ring
  have hRHS : (∑ i ∈ s, a i) * Real.log (n * (s.card : ℝ) / (∑ i ∈ s, a i)) =
      (∑ i ∈ s, a i) * Real.log n +
        (s.card : ℝ) * Real.negMulLog ((∑ i ∈ s, a i) / (s.card : ℝ)) := by
    rw [Real.negMulLog, Real.log_div hMpos.ne' hkpos.ne',
      Real.log_div (mul_pos hn hkpos).ne' hMpos.ne', Real.log_mul hn.ne' hkpos.ne']
    field_simp [hkpos.ne']
    ring
  have hnat : ∑ i ∈ s, a i * Real.log (n / a i) ≤
      (∑ i ∈ s, a i) * Real.log (n * (s.card : ℝ) / (∑ i ∈ s, a i)) := by
    rw [hLHS, hRHS]; linarith
  have hdiv := div_le_div_of_nonneg_right hnat hlog2.le
  simp only [Real.logb, ← mul_div_assoc]
  have hsd : (∑ i ∈ s, a i * Real.log (n / a i)) / Real.log 2 =
      ∑ i ∈ s, a i * Real.log (n / a i) / Real.log 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  linarith

/-- **Theorem (`main.tex:630-665`)**: Let `S` be a finite bichromatic point set in general
position with `h = |participatingPoints S| > 0` participating points and `n = |S|`. Then
`n * (\mathcal{H}(S) + 1) ≤ 8 * n * log₂ h` (so `n(\mathcal{H}(S) + 1) ∈ O(n log h)`). -/
theorem theorem_structuralEntropy_le_log_h {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hh : 0 < (participatingPoints S).card) :
    (S.card : ℝ) * (structuralEntropy S + 1) ≤
      8 * (S.card : ℝ) * Real.logb 2 ((participatingPoints S).card : ℝ) := by
  classical
  let H := participatingPoints S
  let h := H.card
  let n := S.card
  have hh2 : 2 ≤ h := by
    have hne1 : (participatingPoints S).card ≠ 1 := card_participating_ne_one
    change 2 ≤ (participatingPoints S).card
    omega
  have hlogh1 : (1 : ℝ) ≤ Real.logb 2 (h : ℝ) := by
    have h2le : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (h : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
  have hhle : h ≤ n := Finset.card_le_card (participatingPoints_subset S)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  let xRank (p : ColoredPoint) : ℕ := (H.filter (fun q ↦ q.x < p.x)).card
  let yRank (p : ColoredPoint) : ℕ := (H.filter (fun q ↦ q.y < p.y)).card
  let cellKey (p : ColoredPoint) : ℕ × ℕ := (xRank p, yRank p)
  let nonPart : Finset ColoredPoint := S \ H
  let keys : Finset (ℕ × ℕ) := nonPart.image cellKey
  let cellOf (k : ℕ × ℕ) : Finset ColoredPoint := nonPart.filter (fun p ↦ cellKey p = k)
  have hcell_safe : ∀ k ∈ keys, IsSafeSubset S (cellOf k) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨z, hzNP, rfl⟩
    have hzS : z ∈ S := (Finset.mem_sdiff.mp hzNP).1
    let A := cellOf (cellKey z)
    have hA_ne : A.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hzNP, rfl⟩⟩
    obtain ⟨pxMin, hpxMinA, hpxMin⟩ := Finset.exists_min_image A ColoredPoint.x hA_ne
    obtain ⟨pxMax, hpxMaxA, hpxMax⟩ := Finset.exists_max_image A ColoredPoint.x hA_ne
    obtain ⟨pyMin, hpyMinA, hpyMin⟩ := Finset.exists_min_image A ColoredPoint.y hA_ne
    obtain ⟨pyMax, hpyMaxA, hpyMax⟩ := Finset.exists_max_image A ColoredPoint.y hA_ne
    let xs : Finset ℝ := S.image ColoredPoint.x
    let ys : Finset ℝ := S.image ColoredPoint.y
    obtain ⟨ε1, hε1, hg1⟩ := exists_pos_gap xs pxMin.x
    obtain ⟨ε2, hε2, hg2⟩ := exists_pos_gap xs pxMax.x
    obtain ⟨ε3, hε3, hg3⟩ := exists_pos_gap ys pyMin.y
    obtain ⟨ε4, hε4, hg4⟩ := exists_pos_gap ys pyMax.y
    let ε := min (min ε1 ε2) (min ε3 ε4) / 2
    have hε : 0 < ε := by
      have : 0 < min (min ε1 ε2) (min ε3 ε4) := lt_min (lt_min hε1 hε2) (lt_min hε3 hε4)
      dsimp only [ε]; linarith
    have hε_lt1 : ε < ε1 := by
      have : min (min ε1 ε2) (min ε3 ε4) ≤ ε1 := le_trans (min_le_left _ _) (min_le_left _ _)
      dsimp only [ε]; linarith
    have hε_lt2 : ε < ε2 := by
      have : min (min ε1 ε2) (min ε3 ε4) ≤ ε2 := le_trans (min_le_left _ _) (min_le_right _ _)
      dsimp only [ε]; linarith
    have hε_lt3 : ε < ε3 := by
      have : min (min ε1 ε2) (min ε3 ε4) ≤ ε3 := le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp only [ε]; linarith
    have hε_lt4 : ε < ε4 := by
      have : min (min ε1 ε2) (min ε3 ε4) ≤ ε4 := le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp only [ε]; linarith
    let B : Box := ⟨pxMin.x - ε, pxMax.x + ε, pyMin.y - ε, pyMax.y + ε,
      by linarith [hpxMin pxMax hpxMaxA], by linarith [hpyMin pyMax hpyMaxA]⟩
    have hBbd : B.NoBoundaryPoints S := by
      intro p hpS
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro heq; dsimp [B] at heq
        have := hg1 p.x (Finset.mem_image_of_mem _ hpS) (by linarith)
        rw [abs_of_neg (by linarith)] at this; linarith
      · intro heq; dsimp [B] at heq
        have := hg2 p.x (Finset.mem_image_of_mem _ hpS) (by linarith)
        rw [abs_of_pos (by linarith)] at this; linarith
      · intro heq; dsimp [B] at heq
        have := hg3 p.y (Finset.mem_image_of_mem _ hpS) (by linarith)
        rw [abs_of_neg (by linarith)] at this; linarith
      · intro heq; dsimp [B] at heq
        have := hg4 p.y (Finset.mem_image_of_mem _ hpS) (by linarith)
        rw [abs_of_pos (by linarith)] at this; linarith
    have hAmem : ∀ p ∈ A, B.mem p := fun p hp ↦
      ⟨by linarith [hpxMin p hp], by linarith [hpxMax p hp],
        by linarith [hpyMin p hp], by linarith [hpyMax p hp]⟩
    have hH_not_cross : ∀ q ∈ H, ¬B.cross q := by
      intro q hqH hqC
      have hqS : q ∈ S := participatingPoints_subset S hqH
      rcases hqC with ⟨hqx1, hqx2⟩ | ⟨hqy1, hqy2⟩
      · have h1 : pxMin.x ≤ q.x := by
          by_contra hlt
          have := hg1 q.x (Finset.mem_image_of_mem _ hqS) (ne_of_lt (not_le.mp hlt))
          rw [abs_of_neg (by linarith)] at this; dsimp [B] at hqx1; linarith
        have h2 : q.x ≤ pxMax.x := by
          by_contra hgt
          have := hg2 q.x (Finset.mem_image_of_mem _ hqS) (ne_of_gt (not_le.mp hgt))
          rw [abs_of_pos (by linarith)] at this; dsimp [B] at hqx2; linarith
        have h1' : pxMin.x < q.x := lt_of_le_of_ne h1
          (hgp pxMin (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpxMinA).1).1 q hqS
            (fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpxMinA).1).2 (h ▸ hqH))).1
        have h2' : q.x < pxMax.x := lt_of_le_of_ne h2
          (hgp q hqS pxMax (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpxMaxA).1).1
            (fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpxMaxA).1).2 (h ▸ hqH))).1
        have hsub : H.filter (fun u ↦ u.x < pxMin.x) ⊂ H.filter (fun u ↦ u.x < pxMax.x) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
              lt_trans (Finset.mem_filter.mp hu).2 (lt_trans h1' h2')⟩, fun heq ↦ ?_⟩
          have hqIn : q ∈ H.filter (fun u ↦ u.x < pxMax.x) := Finset.mem_filter.mpr ⟨hqH, h2'⟩
          rw [← heq] at hqIn; linarith [(Finset.mem_filter.mp hqIn).2]
        exact (ne_of_lt (Finset.card_lt_card hsub))
          (congrArg Prod.fst ((Finset.mem_filter.mp hpxMinA).2.trans
            (Finset.mem_filter.mp hpxMaxA).2.symm))
      · have h1 : pyMin.y ≤ q.y := by
          by_contra hlt
          have := hg3 q.y (Finset.mem_image_of_mem _ hqS) (ne_of_lt (not_le.mp hlt))
          rw [abs_of_neg (by linarith)] at this; dsimp [B] at hqy1; linarith
        have h2 : q.y ≤ pyMax.y := by
          by_contra hgt
          have := hg4 q.y (Finset.mem_image_of_mem _ hqS) (ne_of_gt (not_le.mp hgt))
          rw [abs_of_pos (by linarith)] at this; dsimp [B] at hqy2; linarith
        have h1' : pyMin.y < q.y := lt_of_le_of_ne h1
          (hgp pyMin (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpyMinA).1).1 q hqS
            (fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpyMinA).1).2 (h ▸ hqH))).2
        have h2' : q.y < pyMax.y := lt_of_le_of_ne h2
          (hgp q hqS pyMax (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpyMaxA).1).1
            (fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpyMaxA).1).2 (h ▸ hqH))).2
        have hsub : H.filter (fun u ↦ u.y < pyMin.y) ⊂ H.filter (fun u ↦ u.y < pyMax.y) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
              lt_trans (Finset.mem_filter.mp hu).2 (lt_trans h1' h2')⟩, fun heq ↦ ?_⟩
          have hqIn : q ∈ H.filter (fun u ↦ u.y < pyMax.y) := Finset.mem_filter.mpr ⟨hqH, h2'⟩
          rw [← heq] at hqIn; linarith [(Finset.mem_filter.mp hqIn).2]
        exact (ne_of_lt (Finset.card_lt_card hsub))
          (congrArg Prod.snd ((Finset.mem_filter.mp hpyMinA).2.trans
            (Finset.mem_filter.mp hpyMaxA).2.symm))
    have hBcross : IsColorCrossSafe S z.color B := by
      intro p hpS hpC
      by_contra hcol
      have hzB : B.mem z := hAmem z (Finset.mem_filter.mpr ⟨hzNP, rfl⟩)
      obtain ⟨a, haS, b, hbS, haCol, hbCol, hax1, hax2, hay1, hay2, _, _, _, _, hvis⟩ :=
        exists_visible_opposite_in_spanBox hgp hzS hpS (Ne.symm hcol)
      have haH : a ∈ H := (mem_participatingPoints_iff S a).mpr
        ⟨haS, b, hbS, by rw [hbCol, haCol]; exact hcol, hvis⟩
      refine hH_not_cross a haH ?_
      rcases hpC with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨le_trans (le_min hzB.1 h1) hax1, le_trans hax2 (max_le hzB.2.1 h2)⟩
      · exact Or.inr ⟨le_trans (le_min hzB.2.2.1 h1) hay1, le_trans hay2 (max_le hzB.2.2.2 h2)⟩
    have hBquad : ∀ qd : Quad, IsColorQuadSafe S z.color qd B := by
      intro qd b hbMin
      by_contra hcol
      have hbIn := (mem_quadMinimalSet_iff qd _ b).mp hbMin
      have hbS := (Finset.mem_filter.mp hbIn.1).1
      have hbQ := (Finset.mem_filter.mp hbIn.1).2
      have hzB : B.mem z := hAmem z (Finset.mem_filter.mpr ⟨hzNP, rfl⟩)
      obtain ⟨a, haS, b', hb'S, haCol, hb'Col, hax1, hax2, hay1, hay2, _, _, _, _, hvis⟩ :=
        exists_visible_opposite_in_spanBox hgp hzS hbS (Ne.symm hcol)
      have haH : a ∈ H := (mem_participatingPoints_iff S a).mpr
        ⟨haS, b', hb'S, by rw [hb'Col, haCol]; exact hcol, hvis⟩
      have haNotC := hH_not_cross a haH
      have haQ : B.quadrant qd a := by
        cases qd <;> simp only [Box.quadrant_ne_iff, Box.quadrant_nw_iff, Box.quadrant_se_iff,
          Box.quadrant_sw_iff] at hbQ ⊢
        · exact ⟨lt_of_not_ge fun hle ↦ haNotC (Or.inl
              ⟨le_trans (le_min hzB.1 (le_trans B.xMin_le_xMax hbQ.1.le)) hax1, hle⟩),
            lt_of_not_ge fun hle ↦ haNotC (Or.inr
              ⟨le_trans (le_min hzB.2.2.1 (le_trans B.yMin_le_yMax hbQ.2.le)) hay1, hle⟩)⟩
        · exact ⟨lt_of_not_ge fun hge ↦ haNotC (Or.inl
              ⟨hge, le_trans hax2 (max_le hzB.2.1 (le_trans hbQ.1.le B.xMin_le_xMax))⟩),
            lt_of_not_ge fun hle ↦ haNotC (Or.inr
              ⟨le_trans (le_min hzB.2.2.1 (le_trans B.yMin_le_yMax hbQ.2.le)) hay1, hle⟩)⟩
        · exact ⟨lt_of_not_ge fun hle ↦ haNotC (Or.inl
              ⟨le_trans (le_min hzB.1 (le_trans B.xMin_le_xMax hbQ.1.le)) hax1, hle⟩),
            lt_of_not_ge fun hge ↦ haNotC (Or.inr
              ⟨hge, le_trans hay2 (max_le hzB.2.2.2 (le_trans hbQ.2.le B.yMin_le_yMax))⟩)⟩
        · exact ⟨lt_of_not_ge fun hge ↦ haNotC (Or.inl
              ⟨hge, le_trans hax2 (max_le hzB.2.1 (le_trans hbQ.1.le B.xMin_le_xMax))⟩),
            lt_of_not_ge fun hge ↦ haNotC (Or.inr
              ⟨hge, le_trans hay2 (max_le hzB.2.2.2 (le_trans hbQ.2.le B.yMin_le_yMax))⟩)⟩
      have hab_ne : b ≠ a := fun h ↦ hcol ((congrArg ColoredPoint.color h).trans haCol)
      have haDom : qd.dominates b a := by
        refine ⟨hab_ne, ?_, ?_⟩
        · cases qd <;> simp only [Quad.xSign_ne, Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw,
          Box.quadrant_ne_iff, Box.quadrant_nw_iff, Box.quadrant_se_iff, Box.quadrant_sw_iff]
          at hbQ ⊢
          · rw [max_eq_right (le_trans hzB.2.1 hbQ.1.le)] at hax2; linarith
          · rw [min_eq_right (le_trans hbQ.1.le hzB.1)] at hax1; linarith
          · rw [max_eq_right (le_trans hzB.2.1 hbQ.1.le)] at hax2; linarith
          · rw [min_eq_right (le_trans hbQ.1.le hzB.1)] at hax1; linarith
        · cases qd <;> simp only [Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw,
          Box.quadrant_ne_iff, Box.quadrant_nw_iff, Box.quadrant_se_iff, Box.quadrant_sw_iff]
          at hbQ ⊢
          · rw [max_eq_right (le_trans hzB.2.2.2 hbQ.2.le)] at hay2; linarith
          · rw [max_eq_right (le_trans hzB.2.2.2 hbQ.2.le)] at hay2; linarith
          · rw [min_eq_right (le_trans hbQ.2.le hzB.2.2.1)] at hay1; linarith
          · rw [min_eq_right (le_trans hbQ.2.le hzB.2.2.1)] at hay1; linarith
      exact hbIn.2 a (Finset.mem_filter.mpr ⟨haS, haQ⟩) haDom
    refine ⟨B, hBbd, hAmem, ?_⟩
    cases hc : z.color
    · rw [hc] at hBcross hBquad; exact Or.inl ⟨hBcross, hBquad⟩
    · rw [hc] at hBcross hBquad; exact Or.inr ⟨hBcross, hBquad⟩
  let Pcells : Finset (Finset ColoredPoint) := keys.image cellOf
  let Ppart : Finset (Finset ColoredPoint) := H.image (fun p ↦ {p})
  let P : Finset (Finset ColoredPoint) := Pcells ∪ Ppart
  have hdisj_CP : Disjoint Pcells Ppart := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    rcases Finset.mem_image.mp hA1 with ⟨k, _, rfl⟩
    rcases Finset.mem_image.mp hA2 with ⟨p, hpH, heq⟩
    have hpMem : p ∈ cellOf k := by rw [← heq]; exact Finset.mem_singleton_self p
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpMem).1).2 hpH
  have hcell_inj : Set.InjOn cellOf keys := by
    intro k1 hk1 k2 _ heq
    rcases Finset.mem_image.mp hk1 with ⟨z, hz, rfl⟩
    have hz1 : z ∈ cellOf (cellKey z) := Finset.mem_filter.mpr ⟨hz, rfl⟩
    rw [heq] at hz1
    exact (Finset.mem_filter.mp hz1).2
  have hP_resp : IsRespectfulPartition S P := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro A hA
      rcases Finset.mem_union.mp hA with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨k, hk, rfl⟩
        rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
        exact ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
      · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
        exact Finset.singleton_nonempty p
    · intro A hA B hB hAB
      simp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_union.mp hA with hA1 | hA2 <;>
        rcases Finset.mem_union.mp hB with hB1 | hB2
      · rcases Finset.mem_image.mp hA1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hB1 with ⟨_, _, rfl⟩
        exact hAB (by rw [← (Finset.mem_filter.mp hxA).2, (Finset.mem_filter.mp hxB).2])
      · rcases Finset.mem_image.mp hA1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hB2 with ⟨p, hpH, rfl⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA).1).2
          (Finset.mem_singleton.mp hxB ▸ hpH)
      · rcases Finset.mem_image.mp hA2 with ⟨p, hpH, rfl⟩
        rcases Finset.mem_image.mp hB1 with ⟨_, _, rfl⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxB).1).2
          (Finset.mem_singleton.mp hxA ▸ hpH)
      · rcases Finset.mem_image.mp hA2 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hB2 with ⟨_, _, rfl⟩
        exact hAB (by rw [← Finset.mem_singleton.mp hxA, Finset.mem_singleton.mp hxB])
    · ext p
      simp only [P, Pcells, Ppart, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨A, (⟨k, _, rfl⟩ | ⟨q, hqH, rfl⟩), hpA⟩
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpA).1).1
        · rw [Finset.mem_singleton.mp hpA]
          exact participatingPoints_subset S hqH
      · intro hpS
        by_cases hpH : p ∈ H
        · exact ⟨{p}, Or.inr ⟨p, hpH, rfl⟩, Finset.mem_singleton_self p⟩
        · have hpNP : p ∈ nonPart := Finset.mem_sdiff.mpr ⟨hpS, hpH⟩
          exact ⟨cellOf (cellKey p), Or.inl ⟨cellKey p, Finset.mem_image_of_mem _ hpNP, rfl⟩,
            Finset.mem_filter.mpr ⟨hpNP, rfl⟩⟩
    · intro A hA
      rcases Finset.mem_union.mp hA with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨k, hk, rfl⟩
        exact Or.inr (hcell_safe k hk)
      · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
        exact Or.inl (Finset.card_singleton p)
  have hEnt_le : structuralEntropy S ≤ partitionEntropy n P := structuralEntropy_le hP_resp
  have hsum_split :
      (n : ℝ) * partitionEntropy n P =
        (∑ A ∈ Pcells, (A.card : ℝ) * Real.logb 2 ((n : ℝ) / (A.card : ℝ))) +
          (h : ℝ) * Real.logb 2 (n : ℝ) := by
    rw [partitionEntropy_eq_sum, Finset.sum_union hdisj_CP, mul_add]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      field_simp [hn_pos.ne']
    · have hconst : ∀ A ∈ Ppart,
          ((A.card : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (A.card : ℝ)) =
            (1 / (n : ℝ)) * Real.logb 2 (n : ℝ) := by
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
        simp
      have hPpart_card : Ppart.card = h :=
        Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hPpart_card]
      field_simp [hn_pos.ne']
  have hkeys_card : keys.card ≤ (h + 1) * (h + 1) := by
    have hsub : keys ⊆ (Finset.range (h + 1)) ×ˢ (Finset.range (h + 1)) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨p, _, rfl⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _)))⟩
    calc keys.card ≤ ((Finset.range (h + 1)) ×ˢ (Finset.range (h + 1))).card :=
          Finset.card_le_card hsub
      _ = (h + 1) * (h + 1) := by simp
  have hcells_bound :
      (∑ A ∈ Pcells, (A.card : ℝ) * Real.logb 2 ((n : ℝ) / (A.card : ℝ))) ≤
        5 * (n : ℝ) * Real.logb 2 (h : ℝ) := by
    by_cases hne : Pcells.Nonempty
    · have ha_pos : ∀ A ∈ Pcells, (0 : ℝ) < (A.card : ℝ) := fun A hA ↦
        Nat.cast_pos.mpr (hP_resp.1.1 A (Finset.mem_union_left _ hA)).card_pos
      have hconc := sum_mul_logb_le_uniform Pcells (fun A ↦ (A.card : ℝ)) hn_pos ha_pos hne
      let M : ℝ := ∑ A ∈ Pcells, (A.card : ℝ)
      have hM_le_n : M ≤ (n : ℝ) := by
        have hMnat : (∑ A ∈ Pcells, A.card) ≤ n := by
          have hcard := Finset.card_biUnion (s := Pcells) (t := id)
            (fun A hA B hB hAB ↦ hP_resp.1.2.1 (Finset.mem_union_left _ hA)
              (Finset.mem_union_left _ hB) hAB)
          simp only [id_eq] at hcard
          rw [← hcard]
          refine Finset.card_le_card fun p hp ↦ ?_
          rw [← hP_resp.1.2.2]
          rcases Finset.mem_biUnion.mp hp with ⟨A, hA, hpA⟩
          exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_union_left _ hA, hpA⟩
        dsimp only [M]
        rw [← Nat.cast_sum]
        exact_mod_cast hMnat
      have hM_pos : 0 < M := Finset.sum_pos ha_pos hne
      have hk_le : (Pcells.card : ℝ) ≤ ((h + 1 : ℕ) * (h + 1 : ℕ) : ℕ) := by
        rw [Finset.card_image_of_injOn hcell_inj]
        exact_mod_cast hkeys_card
      have hk_pos : (0 : ℝ) < (Pcells.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      have hlog_split : Real.logb 2 ((n : ℝ) * (Pcells.card : ℝ) / M) =
          Real.logb 2 (Pcells.card : ℝ) + Real.logb 2 ((n : ℝ) / M) := by
        rw [mul_div_right_comm, mul_comm ((n : ℝ) / M),
          Real.logb_mul hk_pos.ne' (div_pos hn_pos hM_pos).ne']
      have hlogk : Real.logb 2 (Pcells.card : ℝ) ≤ 4 * Real.logb 2 (h : ℝ) := by
        have hle_h4 : (Pcells.card : ℝ) ≤ (h : ℝ) ^ 4 := by
          have h1 : ((h + 1 : ℕ) : ℝ) ≤ (h : ℝ) ^ 2 := by
            have : h + 1 ≤ h * h := by nlinarith
            exact_mod_cast (by simpa [pow_two] using this : h + 1 ≤ h ^ 2)
          have hsq : ((h + 1 : ℕ) * (h + 1 : ℕ) : ℕ) ≤ (h : ℝ) ^ 4 := by
            push_cast at h1 ⊢; nlinarith
          linarith
        calc Real.logb 2 (Pcells.card : ℝ)
            ≤ Real.logb 2 ((h : ℝ) ^ 4) := Real.logb_le_logb_of_le (by norm_num) hk_pos hle_h4
          _ = 4 * Real.logb 2 (h : ℝ) := by rw [Real.logb_pow]; norm_num
      have hM_inv : M * Real.logb 2 ((n : ℝ) / M) ≤ (n : ℝ) := by
        have h1 := mul_logb_inv_le_one (div_nonneg hM_pos.le hn_pos.le)
        have hEq : (1 : ℝ) / (M / (n : ℝ)) = (n : ℝ) / M := by field_simp [hM_pos.ne', hn_pos.ne']
        rw [hEq] at h1
        have hm := mul_le_mul_of_nonneg_left h1 hn_pos.le
        have hcancel : (n : ℝ) * (M / (n : ℝ) * Real.logb 2 ((n : ℝ) / M)) =
            M * Real.logb 2 ((n : ℝ) / M) := by field_simp [hn_pos.ne']
        linarith
      have hMlogk : M * Real.logb 2 (Pcells.card : ℝ) ≤ (n : ℝ) * (4 * Real.logb 2 (h : ℝ)) := by
        have hstep1 := mul_le_mul_of_nonneg_left hlogk hM_pos.le
        have hstep2 :=
          mul_le_mul_of_nonneg_right hM_le_n (by linarith : 0 ≤ 4 * Real.logb 2 (h : ℝ))
        exact le_trans hstep1 hstep2
      calc ∑ A ∈ Pcells, (A.card : ℝ) * Real.logb 2 ((n : ℝ) / (A.card : ℝ))
          ≤ M * Real.logb 2 ((n : ℝ) * (Pcells.card : ℝ) / M) := hconc
        _ = M * Real.logb 2 (Pcells.card : ℝ) + M * Real.logb 2 ((n : ℝ) / M) := by
            rw [hlog_split, mul_add]
        _ ≤ (n : ℝ) * (4 * Real.logb 2 (h : ℝ)) + (n : ℝ) := add_le_add hMlogk hM_inv
        _ ≤ 5 * (n : ℝ) * Real.logb 2 (h : ℝ) := by nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      nlinarith
  have hpart_bound : (h : ℝ) * Real.logb 2 (n : ℝ) ≤ 2 * (n : ℝ) * Real.logb 2 (h : ℝ) := by
    have hlogn : Real.logb 2 (n : ℝ) = Real.logb 2 (h : ℝ) + Real.logb 2 ((n : ℝ) / (h : ℝ)) := by
      rw [Real.logb_div hn_pos.ne' hh_pos.ne']; ring
    have hdiv_bound : (h : ℝ) * Real.logb 2 ((n : ℝ) / (h : ℝ)) ≤ (n : ℝ) := by
      have h1 := mul_logb_inv_le_one (div_nonneg hh_pos.le hn_pos.le)
      have hEq : (1 : ℝ) / ((h : ℝ) / (n : ℝ)) = (n : ℝ) / (h : ℝ) := by
        field_simp [hh_pos.ne', hn_pos.ne']
      rw [hEq] at h1
      have hm := mul_le_mul_of_nonneg_left h1 hn_pos.le
      have hcancel : (n : ℝ) * ((h : ℝ) / (n : ℝ) * Real.logb 2 ((n : ℝ) / (h : ℝ))) =
          (h : ℝ) * Real.logb 2 ((n : ℝ) / (h : ℝ)) := by field_simp [hn_pos.ne']
      linarith
    rw [hlogn, mul_add]
    have hhleR : (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhle
    nlinarith
  calc (n : ℝ) * (structuralEntropy S + 1)
      ≤ (n : ℝ) * (partitionEntropy n P + 1) := by nlinarith
    _ = (n : ℝ) * partitionEntropy n P + (n : ℝ) := by ring
    _ = (∑ A ∈ Pcells, (A.card : ℝ) * Real.logb 2 ((n : ℝ) / (A.card : ℝ))) +
          (h : ℝ) * Real.logb 2 (n : ℝ) + (n : ℝ) := by rw [hsum_split]
    _ ≤ 5 * (n : ℝ) * Real.logb 2 (h : ℝ) + 2 * (n : ℝ) * Real.logb 2 (h : ℝ) + (n : ℝ) := by
          linarith
    _ ≤ 8 * (n : ℝ) * Real.logb 2 (h : ℝ) := by nlinarith

/-- Unconditional version of `theorem_structuralEntropy_le_log_h` handling `h = 0` as well:
`n * (\mathcal{H}(S) + 1) ≤ 8 * n * log₂ (h + 2)` for every general-position point set `S`. -/
theorem theorem_structuralEntropy_le_log_h_add_two {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) :
    (S.card : ℝ) * (structuralEntropy S + 1) ≤
      8 * (S.card : ℝ) * Real.logb 2 ((participatingPoints S).card + 2 : ℝ) := by
  classical
  by_cases hh : 0 < (participatingPoints S).card
  · have h1 := theorem_structuralEntropy_le_log_h hgp hh
    have hh_pos : (0 : ℝ) < ((participatingPoints S).card : ℝ) := Nat.cast_pos.mpr hh
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hh_pos
      (by linarith : ((participatingPoints S).card : ℝ) ≤ ((participatingPoints S).card : ℝ) + 2)
    have hn0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hh0 : (participatingPoints S).card = 0 := Nat.eq_zero_of_not_pos hh
    by_cases hS : S.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hS
      have hmono : ∀ p ∈ S, p.color = p₀.color := by
        intro p hp
        by_contra hcol
        obtain ⟨a, haS, b, hbS, haCol, hbCol, _, _, _, _, _, _, _, _, hvis⟩ :=
          exists_visible_opposite_in_spanBox hgp hp₀ hp (Ne.symm hcol)
        have haMem : a ∈ participatingPoints S :=
          (mem_participatingPoints_iff S a).mpr
            ⟨haS, b, hbS, by rw [hbCol, haCol]; exact hcol, hvis⟩
        have hpos := Finset.card_pos.mpr ⟨a, haMem⟩
        omega
      obtain ⟨pxMin, _, hpxMin⟩ := Finset.exists_min_image S ColoredPoint.x ⟨p₀, hp₀⟩
      obtain ⟨pxMax, hpxMaxS, hpxMax⟩ := Finset.exists_max_image S ColoredPoint.x ⟨p₀, hp₀⟩
      obtain ⟨pyMin, _, hpyMin⟩ := Finset.exists_min_image S ColoredPoint.y ⟨p₀, hp₀⟩
      obtain ⟨pyMax, hpyMaxS, hpyMax⟩ := Finset.exists_max_image S ColoredPoint.y ⟨p₀, hp₀⟩
      let B : Box := ⟨pxMin.x - 1, pxMax.x + 1, pyMin.y - 1, pyMax.y + 1,
        by linarith [hpxMin pxMax hpxMaxS], by linarith [hpyMin pyMax hpyMaxS]⟩
      have hBbd : B.NoBoundaryPoints S := fun p hp ↦
        ⟨by linarith [hpxMin p hp], by linarith [hpxMax p hp],
          by linarith [hpyMin p hp], by linarith [hpyMax p hp]⟩
      have hBmem : ∀ p ∈ S, B.mem p := fun p hp ↦
        ⟨by linarith [hpxMin p hp], by linarith [hpxMax p hp],
          by linarith [hpyMin p hp], by linarith [hpyMax p hp]⟩
      have hBcs : IsColorSafe S p₀.color B :=
        ⟨fun p hp _ ↦ hmono p hp, fun qd p hp ↦
          hmono p (Finset.mem_filter.mp ((mem_quadMinimalSet_iff qd _ p).mp hp).1).1⟩
      have hBsafe : IsSafe S B := by
        cases hc : p₀.color
        · rw [hc] at hBcs; exact Or.inl hBcs
        · rw [hc] at hBcs; exact Or.inr hBcs
      have hPart : IsRespectfulPartition S {S} := by
        refine ⟨⟨fun A hA ↦ by rw [Finset.mem_singleton.mp hA]; exact ⟨p₀, hp₀⟩,
          by simp, by simp⟩, fun A hA ↦ ?_⟩
        rw [Finset.mem_singleton.mp hA]
        exact Or.inr ⟨B, hBbd, hBmem, hBsafe⟩
      have hEnt0 : structuralEntropy S ≤ 0 := by
        have hle := structuralEntropy_le hPart
        have hn_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨p₀, hp₀⟩).ne'
        simpa [partitionEntropy_eq_sum, div_self hn_ne] using hle
      have hlog2 : Real.logb 2 ((0 : ℕ) + 2 : ℝ) = 1 := by norm_num
      rw [hh0, hlog2]
      have hn0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp

end Papers.arxiv_2106_05638
