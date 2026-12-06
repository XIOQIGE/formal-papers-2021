module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Muller, Elina Robeva, Konstantin
   Usevich, "Robust Eigenvectors of Symmetric Tensors", arXiv:2111.06880 (v3),
   https://arxiv.org/abs/2111.06880, DOI: https://doi.org/10.1137/21M1462052. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06880.SimplexFrame

/-!
# Regular 2-Simplex Tensors, Regions of Convergence, and Simplex Conjectures

Planar sector convergence for regular $2$-simplex tensors of even order $d \ge 6$, classifications
of robust eigenvectors, sector-boundary frontiers, and unit real eigenvectors, the complex
determinant system for Mercedes-Benz eigenvectors, and open conjectures from Section 4.4 and
Appendix A of Tommi Muller, Elina Robeva, and Konstantin Usevich, *Robust Eigenvectors of Symmetric
Tensors*, `arXiv:2111.06880v3`, formalized under standard Lean axioms.

## Source correspondence

* `main_revision1.tex`, Section 4.4 and Appendix A:
  - Theorem 4.7 (`main_revision1.tex:608–611`) and Appendix A (`main_revision1.tex:854–938`)
    -> `tendsto_iterate_tensorPowerMap_regularSimplexTensor_two`,
    `tendsto_iterate_tensorPowerMap_regularSimplexTensor_two_of_le_of_eq`,
    `isEuclidEigenpair_of_mem_simplexSectorBoundary`,
    `isRobustEigenvector_regularSimplexTensor_two_iff`,
    `mem_frontier_convergenceRegion_iff_mem_simplexSectorBoundary`,
    `isEuclidEigenvector_regularSimplexTensor_two_iff`.
  - Complex Mercedes-Benz system (`main_revision1.tex:738–757`) -> `mercedesBenzComplexTensor`,
    `isEigenvector_mercedesBenzComplexTensor_iff`,
    `isEigenvector_mercedesBenzComplexTensor_iff_det`.
  - Conjectures 4.8 and 4.9 (`main_revision1.tex:618–620, 758–760`) ->
    `RegularSimplexRobustConjecture`, `RegularSimplexRobustConjectureOdd`,
    `RegularSimplexRealEigenvectorConjecture`,
    `isRobustEigenvector_regularSimplexTensor_two_even_ite_iff`,
    `mem_signedSimplexSet_or_frontier_of_two_even`.

## Formalization notes

* `main_revision1.tex:758–760` (Conjecture 4.9, `arXiv:2111.06880v3`): omits the exception
  `(n, d) ≠ (2, 4)`, where every unit vector in `ℝ^2` is a real eigenvector with eigenvalue `9 / 8`
  (`errata_conj4_8_two_four_not_mem_signedSimplexSet`; see also `SimplexFrame` for the order-`4`
  non-unit fixed-point note on Theorem 4.7).
-/
public section
open scoped InnerProductSpace Matrix
namespace Papers.arxiv_2111_06880
open CubicTensor Matrix EuclideanSpace Filter
/-! ### Even-order (`d ≥ 6`) planar sectors of convergence and Appendix recurrence -/
private noncomputable def alphaUpdate (d : ℕ) (α : ℝ) : ℝ :=
  (α ^ (d - 1) - (1 / 2 : ℝ) * (1 - α) ^ (d - 1) + 1 / 2) /
    (1 + (1 / 2 : ℝ) * α ^ (d - 1) + (1 / 2 : ℝ) * (1 - α) ^ (d - 1))
private lemma alphaUpdate_denom_pos {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    0 < 1 + (1 / 2 : ℝ) * α ^ (d - 1) + (1 / 2 : ℝ) * (1 - α) ^ (d - 1) := by
  have h1 : 0 < α := hα.1; have h2 : 0 < 1 - α := sub_pos.mpr hα.2; positivity
private lemma alphaUpdate_mem_Ioo {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    alphaUpdate d α ∈ Set.Ioo 0 1 := by
  have hden := alphaUpdate_denom_pos (d := d) hα
  have h1 : α ^ (d - 1) ≤ 1 := pow_le_one₀ hα.1.le hα.2.le
  have h2 : (1 - α) ^ (d - 1) ≤ 1 := pow_le_one₀ (sub_pos.mpr hα.2).le (sub_lt_self 1 hα.1).le
  exact ⟨div_pos (by linarith [pow_pos hα.1 (d - 1)]) hden,
    (div_lt_one hden).mpr (by linarith [pow_pos (sub_pos.mpr hα.2) (d - 1)])⟩
private lemma iterate_alphaUpdate_mem_Ioo {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (k : ℕ) :
    (alphaUpdate d)^[k] α ∈ Set.Ioo 0 1 := by
  induction k with
  | zero => exact hα
  | succ k ih => rw [Function.iterate_succ_apply']; exact alphaUpdate_mem_Ioo ih
private lemma alphaUpdate_half (d : ℕ) : alphaUpdate d (1 / 2) = 1 / 2 := by
  have hden := (alphaUpdate_denom_pos (d := d) (α := 1 / 2) ⟨by norm_num, by norm_num⟩).ne'
  rw [alphaUpdate, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; field_simp; ring
private lemma alphaUpdate_one_sub {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    alphaUpdate d (1 - α) = 1 - alphaUpdate d α := by
  have hden := (alphaUpdate_denom_pos (d := d) hα).ne'
  rw [alphaUpdate, alphaUpdate, show 1 - (1 - α) = α by ring, eq_sub_iff_add_eq,
    show 1 + (1 / 2 : ℝ) * (1 - α) ^ (d - 1) + (1 / 2 : ℝ) * α ^ (d - 1) =
      1 + (1 / 2 : ℝ) * α ^ (d - 1) + (1 / 2 : ℝ) * (1 - α) ^ (d - 1) by ring, ← add_div]
  exact (div_eq_one_iff_eq hden).mpr (by ring)
private lemma alphaUpdate_lt_self_of_half_lt {d : ℕ} (hd : 6 ≤ d) {α : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α < 1) : alphaUpdate d α < α ∧ 1 / 2 < alphaUpdate d α := by
  have hden := alphaUpdate_denom_pos (d := d) ⟨by linarith, hα2⟩
  have hx : 0 < α := by linarith
  have hy : 0 < 1 - α := sub_pos.mpr hα2
  have h2α : 0 < 2 * α - 1 := by linarith
  have hpow_lt : (1 - α) ^ (d - 1) < α ^ (d - 1) := pow_lt_pow_left₀ (by linarith) hy.le (by omega)
  have hdiff_half : alphaUpdate d α - 1 / 2 =
      ((3 / 4 : ℝ) * (α ^ (d - 1) - (1 - α) ^ (d - 1))) /
        (1 + (1 / 2 : ℝ) * α ^ (d - 1) + (1 / 2 : ℝ) * (1 - α) ^ (d - 1)) := by
    rw [alphaUpdate]; field_simp; ring
  let f : ℕ → ℝ := fun m ↦ (2 * α - 1) - (2 - α) * α ^ m + (α + 1) * (1 - α) ^ m
  have hf_step : ∀ k : ℕ, 0 < f (k + 5) := fun k ↦ by
    induction k with
    | zero =>
      rw [show f 5 = (2 * α - 1) * α * (1 - α) * (2 + α * (1 - α)) by dsimp [f]; ring]; positivity
    | succ k ih =>
      have hstep : f (k + 6) - f (k + 5) = α * (1 - α) *
          (((2 - α) * α) * α ^ (k + 3) - ((α + 1) * (1 - α)) * (1 - α) ^ (k + 3)) := by
        dsimp [f]; ring
      have hpow : (1 - α) ^ (k + 3) ≤ α ^ (k + 3) := pow_le_pow_left₀ hy.le (by linarith) _
      have hprod : 0 < ((2 - α) * α) * α ^ (k + 3) -
          ((α + 1) * (1 - α)) * (1 - α) ^ (k + 3) := by
        nlinarith [pow_pos hy (k + 3), show (α + 1) * (1 - α) < (2 - α) * α by nlinarith,
          show (0 : ℝ) < (α + 1) * (1 - α) by positivity]
      linarith [show 0 < f (k + 6) - f (k + 5) by rw [hstep]; positivity]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ d - 1 by omega)
  have hdiff_self : α - alphaUpdate d α =
      f (d - 1) / (2 * (1 + (1 / 2 : ℝ) * α ^ (d - 1) + (1 / 2 : ℝ) * (1 - α) ^ (d - 1))) := by
    dsimp [f]; rw [alphaUpdate]; field_simp; ring
  exact ⟨by linarith [div_pos (hk ▸ hf_step k) (mul_pos two_pos hden)],
    by linarith [div_pos (by linarith : 0 < (3 / 4 : ℝ) * (α ^ (d - 1) - (1 - α) ^ (d - 1))) hden]⟩
private lemma tendsto_iterate_alphaUpdate {d : ℕ} (hd : 6 ≤ d) {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 1) :
    Tendsto (fun k : ℕ ↦ (alphaUpdate d)^[k] α₀) atTop (nhds (1 / 2 : ℝ)) := by
  have h_half_gt : ∀ α₁ ∈ Set.Ioo (1 / 2 : ℝ) 1,
      Tendsto (fun k : ℕ ↦ (alphaUpdate d)^[k] α₁) atTop (nhds (1 / 2 : ℝ)) := by
    intro α₁ ⟨h1, h2⟩; let a : ℕ → ℝ := fun k ↦ (alphaUpdate d)^[k] α₁
    have ha_mem : ∀ k : ℕ, a k ∈ Set.Ioo (1 / 2 : ℝ) 1 := fun k ↦ by
      induction k with
      | zero => exact ⟨h1, h2⟩
      | succ k ih =>
        rw [show a (k + 1) = alphaUpdate d (a k) from Function.iterate_succ_apply' _ _ _]
        obtain ⟨hlt, hgt⟩ := alphaUpdate_lt_self_of_half_lt hd ih.1 ih.2
        exact ⟨hgt, hlt.trans ih.2⟩
    have ha_anti : Antitone a := antitone_nat_of_succ_le fun k ↦ by
      rw [show a (k + 1) = alphaUpdate d (a k) from Function.iterate_succ_apply' _ _ _]
      exact (alphaUpdate_lt_self_of_half_lt hd (ha_mem k).1 (ha_mem k).2).1.le
    have ha_bdd : BddBelow (Set.range a) := ⟨1 / 2, by rintro _ ⟨k, rfl⟩; exact (ha_mem k).1.le⟩
    have htend : Tendsto a atTop (nhds (⨅ k, a k)) := tendsto_atTop_ciInf ha_anti ha_bdd
    set L : ℝ := ⨅ k, a k
    have hL_ge : 1 / 2 ≤ L := le_ciInf fun k ↦ (ha_mem k).1.le
    have hL_lt : L < 1 := (ciInf_le ha_bdd 0).trans_lt (by simpa [a] using h2)
    have hcont : ContinuousAt (alphaUpdate d) L := by
      unfold alphaUpdate; exact (((continuousAt_id.pow _).sub
          ((continuousAt_const.sub continuousAt_id).pow _ |>.const_mul _)).add
          continuousAt_const).div ((continuousAt_const.add
          ((continuousAt_id.pow _).const_mul _)).add
          ((continuousAt_const.sub continuousAt_id).pow _ |>.const_mul _))
        (alphaUpdate_denom_pos (d := d) ⟨by linarith, hL_lt⟩).ne'
    have htend_succ : Tendsto (fun k : ℕ ↦ alphaUpdate d (a k)) atTop (nhds L) := by
      simpa only [a, Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr htend
    have hfp : alphaUpdate d L = L := tendsto_nhds_unique (hcont.tendsto.comp htend) htend_succ
    have hL_eq : L = 1 / 2 := by
      by_contra hne
      linarith [(alphaUpdate_lt_self_of_half_lt hd (lt_of_le_of_ne hL_ge (Ne.symm hne)) hL_lt).1]
    rwa [hL_eq] at htend
  rcases lt_trichotomy α₀ (1 / 2) with hlt | heq | hgt
  · have hsymm : ∀ k : ℕ, (alphaUpdate d)^[k] (1 - α₀) = 1 - (alphaUpdate d)^[k] α₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply' (alphaUpdate d) k (1 - α₀), ih,
          alphaUpdate_one_sub (iterate_alphaUpdate_mem_Ioo hα₀ k),
          ← Function.iterate_succ_apply' (alphaUpdate d) k α₀]
    simpa [hsymm] using (show Tendsto (fun k ↦ 1 - (alphaUpdate d)^[k] (1 - α₀)) atTop
        (nhds (1 / 2 : ℝ)) by
      rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num]
      exact tendsto_const_nhds.sub (h_half_gt (1 - α₀) ⟨by linarith, by linarith [hα₀.1]⟩))
  · simp_rw [show ∀ k : ℕ, (alphaUpdate d)^[k] α₀ = 1 / 2 from fun k ↦
      heq ▸ Function.iterate_fixed (alphaUpdate_half d) k]; exact tendsto_const_nhds
  · exact h_half_gt α₀ ⟨hgt, hα₀.2⟩
private lemma fin3_perm_sum {M : Type*} [AddCommMonoid M] (j₀ : Fin 3) (f : Fin 3 → M) :
    ∑ j : Fin 3, f j = f j₀ + f (j₀ + 1) + f (j₀ + 2) := by
  fin_cases j₀ <;> simp [Fin.sum_univ_three] <;> abel
private lemma fin3_distinct (j₀ : Fin 3) :
    j₀ ≠ j₀ + 1 ∧ j₀ ≠ j₀ + 2 ∧ j₀ + 1 ≠ j₀ + 2 := by fin_cases j₀ <;> decide
private lemma signed_frameCol_sum_zero {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) (s : ℝ) (j₀ : Fin 3) :
    s • Φ.frameCol j₀ + s • Φ.frameCol (j₀ + 1) + s • Φ.frameCol (j₀ + 2) = 0 := by
  have hsum := hΦ.sum_frameCol_eq_zero
  rw [fin3_perm_sum j₀ Φ.frameCol] at hsum; rw [← smul_add, ← smul_add, hsum, smul_zero]
private lemma signed_frameCol_inner {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) (j₁ j₂ : Fin 3) :
    ⟪s₁ • Φ.frameCol j₁, s₂ • Φ.frameCol j₂⟫_ℝ =
      if j₁ = j₂ then s₁ * s₂ else -(1 / 2 : ℝ) * (s₁ * s₂) := by
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; by_cases hj : j₁ = j₂
  · subst hj; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), real_inner_self_eq_norm_sq,
      hΦ.norm_frameCol_eq_one, one_pow, mul_one, mul_comm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), hΦ.inner_frameCol_of_ne hj]
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
private lemma euclidVecContract_regularSimplexTensor_even_basis
    {d : ℕ} (heven : Even d) (hd : 1 ≤ d) (Φ : Matrix (Fin 2) (Fin 3) ℝ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (j₀ : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    let w₀ := s • Φ.frameCol j₀; let w₁ := s • Φ.frameCol (j₀ + 1)
    let w₂ := s • Φ.frameCol (j₀ + 2)
    euclidVecContract (regularSimplexTensor d Φ) x =
      ⟪w₀, x⟫_ℝ ^ (d - 1) • w₀ + ⟪w₁, x⟫_ℝ ^ (d - 1) • w₁ + ⟪w₂, x⟫_ℝ ^ (d - 1) • w₂ := by
  intro w₀ w₁ w₂
  have hterm (j : Fin 3) : ⟪Φ.frameCol j, x⟫_ℝ ^ (d - 1) • Φ.frameCol j =
      ⟪s • Φ.frameCol j, x⟫_ℝ ^ (d - 1) • (s • Φ.frameCol j) := by
    rw [inner_smul_left, RCLike.conj_to_real, mul_pow, smul_smul]; congr 1
    have hsd : s ^ d = 1 := hs.elim (fun h ↦ by simp [h]) (fun h ↦ h ▸ heven.neg_one_pow)
    rw [show s ^ (d - 1) * ⟪Φ.frameCol j, x⟫_ℝ ^ (d - 1) * s =
        (s ^ (d - 1) * s) * ⟪Φ.frameCol j, x⟫_ℝ ^ (d - 1) by ring,
      ← pow_succ, Nat.sub_add_cancel hd, hsd, one_mul]
  rw [euclidVecContract_regularSimplexTensor hd]; simp_rw [hterm]
  exact fin3_perm_sum j₀ fun j ↦ ⟪s • Φ.frameCol j, x⟫_ℝ ^ (d - 1) • (s • Φ.frameCol j)
private lemma two_simplex_signed_step
    {d : ℕ} (heven : Even d) (hd : 1 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {s : ℝ} (hs : s = 1 ∨ s = -1) (j₀ : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hc : 0 < ⟪s • Φ.frameCol j₀, x⟫_ℝ)
    (ha : ⟪s • Φ.frameCol (j₀ + 1), x⟫_ℝ = -α * ⟪s • Φ.frameCol j₀, x⟫_ℝ)
    (hb : ⟪s • Φ.frameCol (j₀ + 2), x⟫_ℝ = -(1 - α) * ⟪s • Φ.frameCol j₀, x⟫_ℝ) :
    let w₀ := s • Φ.frameCol j₀; let w₁ := s • Φ.frameCol (j₀ + 1)
    let w₂ := s • Φ.frameCol (j₀ + 2); let x' := tensorPowerMap (regularSimplexTensor d Φ) x
    ‖x'‖ = 1 ∧ 0 < ⟪w₀, x'⟫_ℝ ∧ ⟪w₁, x'⟫_ℝ = -(alphaUpdate d α) * ⟪w₀, x'⟫_ℝ ∧
      ⟪w₂, x'⟫_ℝ = -(1 - alphaUpdate d α) * ⟪w₀, x'⟫_ℝ := by
  intro w₀ w₁ w₂ x'; let y := euclidVecContract (regularSimplexTensor d Φ) x
  have hodd : Odd (d - 1) := by obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdist := fin3_distinct j₀; set c := ⟪w₀, x⟫_ℝ
  have hww (a b : Fin 3) : ⟪s • Φ.frameCol a, s • Φ.frameCol b⟫_ℝ =
      if a = b then 1 else -(1 / 2 : ℝ) := by
    rw [signed_frameCol_inner hΦ hs hs a b, hs2, mul_one]
  have hy_eq := euclidVecContract_regularSimplexTensor_even_basis heven hd Φ hs j₀ x
  have hneg1 : (-α * c) ^ (d - 1) = -(α ^ (d - 1) * c ^ (d - 1)) := by
    rw [neg_mul, hodd.neg_pow, mul_pow]
  have hneg2 : (-(1 - α) * c) ^ (d - 1) = -((1 - α) ^ (d - 1) * c ^ (d - 1)) := by
    rw [neg_mul, hodd.neg_pow, mul_pow]
  have hy0 : ⟪w₀, y⟫_ℝ =
      c ^ (d - 1) * (1 + (1 / 2 : ℝ) * α ^ (d - 1) + (1 / 2 : ℝ) * (1 - α) ^ (d - 1)) := by
    rw [show y = _ from hy_eq, inner_add_right, inner_add_right, inner_smul_right (y := w₀),
      inner_smul_right (y := w₁), inner_smul_right (y := w₂)]
    simp only [w₀, w₁, w₂, hww, hdist.1, hdist.2.1, ↓reduceIte, ha, hb, hneg1, hneg2, c]; ring
  have hy1 : ⟪w₁, y⟫_ℝ =
      -(c ^ (d - 1) * (α ^ (d - 1) - (1 / 2 : ℝ) * (1 - α) ^ (d - 1) + 1 / 2)) := by
    rw [show y = _ from hy_eq, inner_add_right, inner_add_right, inner_smul_right (y := w₀),
      inner_smul_right (y := w₁), inner_smul_right (y := w₂)]
    simp only [w₀, w₁, w₂, hww, hdist.1.symm, hdist.2.2, ↓reduceIte, ha, hb, hneg1, hneg2, c]; ring
  have hden := alphaUpdate_denom_pos (d := d) hα
  have hy0_pos : 0 < ⟪w₀, y⟫_ℝ := hy0 ▸ mul_pos (pow_pos hc _) hden
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hy0_pos; exact lt_irrefl 0 hy0_pos
  have hx'0_pos : 0 < ⟪w₀, x'⟫_ℝ := by
    change 0 < ⟪w₀, ‖y‖⁻¹ • y⟫_ℝ; rw [inner_smul_right]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hy_ne)) hy0_pos
  have hx'1 : ⟪w₁, x'⟫_ℝ = -(alphaUpdate d α) * ⟪w₀, x'⟫_ℝ := by
    have hden2 : 2 + α ^ (d - 1) + (1 - α) ^ (d - 1) ≠ 0 := by linarith
    change ⟪w₁, ‖y‖⁻¹ • y⟫_ℝ = -(alphaUpdate d α) * ⟪w₀, ‖y‖⁻¹ • y⟫_ℝ
    rw [inner_smul_right, inner_smul_right, hy0, hy1, alphaUpdate]
    field_simp [hden2, norm_ne_zero_iff.mpr hy_ne]
  have hx'2 : ⟪w₂, x'⟫_ℝ = -(1 - alphaUpdate d α) * ⟪w₀, x'⟫_ℝ := by
    have hsum' : ⟪w₀, x'⟫_ℝ + ⟪w₁, x'⟫_ℝ + ⟪w₂, x'⟫_ℝ = 0 := by
      rw [← inner_add_left, ← inner_add_left, signed_frameCol_sum_zero hΦ s j₀, inner_zero_left]
    linarith
  exact ⟨norm_tensorPowerMap _ hy_ne, hx'0_pos, hx'1, hx'2⟩
/-- **Even-order (`d ≥ 6`) sectors of convergence for regular `2`-simplex tensors**:
for any regular `2`-simplex frame `Φ`, any even `d ≥ 6`, any `w ∈ signedSimplexSet Φ`, and any
`x₀ ∈ ℝ^2` for which `w` strictly maximizes `u ↦ ⟪u, x₀⟫_ℝ` on `signedSimplexSet Φ`, the tensor
power method initialized at `x₀` converges to `w`. -/
theorem tendsto_iterate_tensorPowerMap_regularSimplexTensor_two
    {d : ℕ} (heven : Even d) (hd : 6 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {x₀ w : EuclideanSpace ℝ (Fin 2)}
    (hw_mem : w ∈ signedSimplexSet Φ)
    (hw_max : ∀ u ∈ signedSimplexSet Φ, u ≠ w → ⟪u, x₀⟫_ℝ < ⟪w, x₀⟫_ℝ) :
    Tendsto (fun k : ℕ ↦ (tensorPowerMap (regularSimplexTensor d Φ))^[k] x₀) atTop (nhds w) := by
  obtain ⟨j₀, s, hs, rfl⟩ := mem_signedSimplexSet_iff_exists_sign.mp hw_mem
  let w₀ := s • Φ.frameCol j₀; let w₁ := s • Φ.frameCol (j₀ + 1)
  let w₂ := s • Φ.frameCol (j₀ + 2)
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hww0_norm : ‖w₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hΦ.norm_frameCol_eq_one]; rcases hs with rfl | rfl <;> norm_num
  have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  have hlt_neg (k : Fin 3) : -⟪s • Φ.frameCol k, x₀⟫_ℝ < ⟪w₀, x₀⟫_ℝ := by
    have hne : -(s • Φ.frameCol k) ≠ w₀ := fun h ↦ by
      have h' := congrArg (⟪·, w₀⟫_ℝ) h
      rw [inner_neg_left, signed_frameCol_inner hΦ hs hs k j₀, real_inner_self_eq_norm_sq,
        hww0_norm, hs2] at h'
      by_cases hk : k = j₀ <;> simp [hk] at h'; norm_num at h'
    simpa [inner_neg_left] using hw_max _
      (mem_signedSimplexSet_iff_exists_sign.mpr ⟨k, -s, hns, by simp⟩) hne
  have hc₀ : 0 < ⟪w₀, x₀⟫_ℝ := by linarith [hlt_neg j₀]
  have hsum_ip : ⟪w₀, x₀⟫_ℝ + ⟪w₁, x₀⟫_ℝ + ⟪w₂, x₀⟫_ℝ = 0 := by
    rw [← inner_add_left, ← inner_add_left, signed_frameCol_sum_zero hΦ s j₀, inner_zero_left]
  set α₀ : ℝ := -⟪w₁, x₀⟫_ℝ / ⟪w₀, x₀⟫_ℝ
  have hα₀_mem : α₀ ∈ Set.Ioo 0 1 :=
    ⟨div_pos (by linarith [hlt_neg (j₀ + 2)]) hc₀, (div_lt_one hc₀).mpr (hlt_neg (j₀ + 1))⟩
  have ha₀_eq : ⟪w₁, x₀⟫_ℝ = -α₀ * ⟪w₀, x₀⟫_ℝ := by dsimp [α₀]; field_simp [hc₀.ne']
  have hb₀_eq : ⟪w₂, x₀⟫_ℝ = -(1 - α₀) * ⟪w₀, x₀⟫_ℝ := by linarith
  let x (k : ℕ) := (tensorPowerMap (regularSimplexTensor d Φ))^[k] x₀
  let α : ℕ → ℝ := fun k ↦ (alphaUpdate d)^[k] α₀
  have hinv : ∀ k : ℕ, α k ∈ Set.Ioo 0 1 ∧ 0 < ⟪w₀, x k⟫_ℝ ∧
      ⟪w₁, x k⟫_ℝ = -α k * ⟪w₀, x k⟫_ℝ ∧ ⟪w₂, x k⟫_ℝ = -(1 - α k) * ⟪w₀, x k⟫_ℝ ∧
      (1 ≤ k → ‖x k‖ = 1) := fun k ↦ by
    induction k with
    | zero => exact ⟨hα₀_mem, hc₀, ha₀_eq, hb₀_eq, fun h ↦ absurd h (by omega)⟩
    | succ k ih =>
      obtain ⟨hαk, hck, hak, hbk, _⟩ := ih
      obtain ⟨hnorm', hck', hak', hbk'⟩ :=
        two_simplex_signed_step heven (by omega) hΦ hs j₀ hαk hck hak hbk
      dsimp only [x, α]; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨alphaUpdate_mem_Ioo hαk, hck', hak', hbk', fun _ ↦ hnorm'⟩
  have hα_tend := tendsto_iterate_alphaUpdate hd hα₀_mem
  have hq_tend : Tendsto (fun k : ℕ ↦ ((2 / 3 : ℝ) * (1 + α k ^ 2 + (1 - α k) ^ 2))⁻¹)
      atTop (nhds 1) := by
    have hlim : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) * (1 + α k ^ 2 + (1 - α k) ^ 2))
        atTop (nhds ((2 / 3 : ℝ) * (1 + (1 / 2 : ℝ) ^ 2 + (1 - 1 / 2 : ℝ) ^ 2))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add (hα_tend.pow 2)).add
        ((tendsto_const_nhds.sub hα_tend).pow 2))
    rw [show (2 / 3 : ℝ) * (1 + (1 / 2 : ℝ) ^ 2 + (1 - 1 / 2 : ℝ) ^ 2) = 1 by norm_num] at hlim
    simpa using hlim.inv₀ one_ne_zero
  have hc_sq_tend : Tendsto (fun k : ℕ ↦ ⟪w₀, x k⟫_ℝ ^ 2) atTop (nhds 1) := by
    refine Tendsto.congr' (EventuallyEq.symm (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)) hq_tend
    obtain ⟨_, _, hak, hbk, hnk⟩ := hinv k
    have hsq := hΦ.sum_inner_sq_eq (x k); norm_num [hnk hk] at hsq
    have hp : ⟪w₀, x k⟫_ℝ ^ 2 + ⟪w₁, x k⟫_ℝ ^ 2 + ⟪w₂, x k⟫_ℝ ^ 2 = 3 / 2 := by
      rw [← fin3_perm_sum j₀ fun j ↦ ⟪s • Φ.frameCol j, x k⟫_ℝ ^ 2, ← hsq]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, mul_pow,
          show s ^ 2 = 1 by linarith [hs2, sq s], one_mul]
    rw [hak, hbk] at hp; exact eq_inv_of_mul_eq_one_left (by linarith)
  have hc_tend : Tendsto (fun k : ℕ ↦ ⟪w₀, x k⟫_ℝ) atTop (nhds 1) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt).tendsto.comp hc_sq_tend
    exact (Real.sqrt_one ▸ hsqrt).congr' (Eventually.of_forall fun k ↦ Real.sqrt_sq (hinv k).2.1.le)
  have hdist_sq_tend : Tendsto (fun k : ℕ ↦ ‖x k - w₀‖ ^ 2) atTop (nhds 0) := by
    have h2 : Tendsto (fun k : ℕ ↦ 2 - 2 * ⟪w₀, x k⟫_ℝ) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hc_tend)
    refine h2.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    dsimp only; rw [norm_sub_sq_real, (hinv k).2.2.2.2 hk, hww0_norm, real_inner_comm]; ring
  have hdist_tend : Tendsto (fun k : ℕ ↦ ‖x k - w₀‖) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt).tendsto.comp hdist_sq_tend
    exact (Real.sqrt_zero ▸ hsqrt).congr'
      (Eventually.of_forall fun k ↦ Real.sqrt_sq (norm_nonneg _))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hdist_tend
/-- Equivalent maximizer-uniqueness formulation of
`tendsto_iterate_tensorPowerMap_regularSimplexTensor_two` for even `d ≥ 6`. -/
theorem tendsto_iterate_tensorPowerMap_regularSimplexTensor_two_of_le_of_eq
    {d : ℕ} (heven : Even d) (hd : 6 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {x₀ w : EuclideanSpace ℝ (Fin 2)}
    (hw_mem : w ∈ signedSimplexSet Φ)
    (hw_le : ∀ u ∈ signedSimplexSet Φ, ⟪u, x₀⟫_ℝ ≤ ⟪w, x₀⟫_ℝ)
    (hw_uniq : ∀ u ∈ signedSimplexSet Φ, ⟪u, x₀⟫_ℝ = ⟪w, x₀⟫_ℝ → u = w) :
    Tendsto (fun k : ℕ ↦ (tensorPowerMap (regularSimplexTensor d Φ))^[k] x₀) atTop (nhds w) :=
  tendsto_iterate_tensorPowerMap_regularSimplexTensor_two heven hd hΦ hw_mem
    fun u hu hne ↦ lt_of_le_of_ne (hw_le u hu) fun heq ↦ hne (hw_uniq u hu heq)
/-! ### Sector-boundary rays, frontiers, and classifications for `n = 2`, even `d ≥ 6` -/
private lemma boundary_inner_relations {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {u : EuclideanSpace ℝ (Fin 2)} (hu_norm : ‖u‖ = 1)
    {j₀ : Fin 3} (hj₀ : ⟪Φ.frameCol j₀, u⟫_ℝ = 0) :
    ⟪Φ.frameCol (j₀ + 2), u⟫_ℝ = -⟪Φ.frameCol (j₀ + 1), u⟫_ℝ ∧
      ⟪Φ.frameCol (j₀ + 1), u⟫_ℝ ^ 2 = 3 / 4 := by
  have hsum_ip : ⟪Φ.frameCol j₀, u⟫_ℝ + ⟪Φ.frameCol (j₀ + 1), u⟫_ℝ +
      ⟪Φ.frameCol (j₀ + 2), u⟫_ℝ = 0 := by
    rw [← inner_add_left, ← inner_add_left, ← fin3_perm_sum j₀ Φ.frameCol,
      hΦ.sum_frameCol_eq_zero, inner_zero_left]
  have hj2 : ⟪Φ.frameCol (j₀ + 2), u⟫_ℝ = -⟪Φ.frameCol (j₀ + 1), u⟫_ℝ := by linarith
  have hs := hΦ.sum_inner_sq_eq u; norm_num [hu_norm] at hs
  rw [fin3_perm_sum j₀ fun j ↦ ⟪Φ.frameCol j, u⟫_ℝ ^ 2, hj₀, hj2] at hs
  exact ⟨hj2, by linarith⟩
private lemma exists_signed_col_abs_inner (Φ : Matrix (Fin 2) (Fin 3) ℝ)
    {u : EuclideanSpace ℝ (Fin 2)} (k : Fin 3) (hk : ⟪Φ.frameCol k, u⟫_ℝ ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s • Φ.frameCol k ∈ signedSimplexSet Φ ∧
      ⟪s • Φ.frameCol k, u⟫_ℝ = |⟪Φ.frameCol k, u⟫_ℝ| := by
  let s : ℝ := if 0 < ⟪Φ.frameCol k, u⟫_ℝ then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  refine ⟨s, hs, mem_signedSimplexSet_iff_exists_sign.mpr ⟨k, s, hs, rfl⟩, ?_⟩
  dsimp [s]; rw [inner_smul_left, RCLike.conj_to_real]; split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (le_of_not_gt h) hk)]
/-- For even `d ≥ 6` and any regular `2`-simplex frame `Φ`, every signed frame vector
`w ∈ signedSimplexSet Φ` is a robust eigenvector of `regularSimplexTensor d Φ`. -/
theorem isRobustEigenvector_of_mem_signedSimplexSet
    {d : ℕ} (heven : Even d) (hd : 6 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ signedSimplexSet Φ) :
    IsRobustEigenvector (regularSimplexTensor d Φ) w := by
  have heig : IsEuclidEigenpair (regularSimplexTensor d Φ) (1 + (1 / 2 : ℝ) ^ (d - 1)) w := by
    obtain ⟨j, rfl | rfl⟩ := mem_signedSimplexSet_iff.mp hw
    · simpa using isEuclidEigenpair_regularSimplexTensor_frameCol_even heven (by omega) hΦ j
    · simpa using (isEuclidEigenpair_regularSimplexTensor_frameCol_even heven (by omega) hΦ
        j).neg_vec_of_even heven
  refine ⟨⟨1 + (1 / 2 : ℝ) ^ (d - 1), by positivity, heig⟩, (1 / 2 : ℝ), by norm_num,
    fun x₀ hx₀ ↦ tendsto_iterate_tensorPowerMap_regularSimplexTensor_two heven hd hΦ hw
      fun u hu hne ↦ ?_⟩
  have hw_norm := norm_eq_one_of_mem_signedSimplexSet hΦ hw
  have hu_norm := norm_eq_one_of_mem_signedSimplexSet hΦ hu
  have huw_le : ⟪u, w⟫_ℝ ≤ 1 / 2 := by
    obtain ⟨jw, sw, hsw, rfl⟩ := mem_signedSimplexSet_iff_exists_sign.mp hw
    obtain ⟨ju, su, hsu, rfl⟩ := mem_signedSimplexSet_iff_exists_sign.mp hu
    rw [signed_frameCol_inner hΦ hsu hsw ju jw]; by_cases hjj : ju = jw
    · subst hjj; have hss : su ≠ sw := fun e ↦ hne (by rw [e])
      rcases hsw with rfl | rfl <;> rcases hsu with rfl | rfl <;> simp at hss ⊢ <;> norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjj)]
      rcases hsw with rfl | rfl <;> rcases hsu with rfl | rfl <;> norm_num
  have hwu_sq : ‖w - u‖ ^ 2 = 2 * (1 - ⟪u, w⟫_ℝ) := by
    rw [norm_sub_sq_real, hw_norm, hu_norm, real_inner_comm]; ring
  have hlt : |⟪w - u, x₀ - w⟫_ℝ| < 1 - ⟪u, w⟫_ℝ :=
    (abs_real_inner_le_norm _ _).trans_lt ((mul_lt_mul_of_pos_left (Metric.mem_ball.mp hx₀)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))).trans_le (by nlinarith [norm_nonneg (w - u)]))
  have hexp : ⟪w, x₀⟫_ℝ - ⟪u, x₀⟫_ℝ = (1 - ⟪u, w⟫_ℝ) + ⟪w - u, x₀ - w⟫_ℝ := by
    rw [show 1 - ⟪u, w⟫_ℝ = ⟪w - u, w⟫_ℝ by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hw_norm, one_pow],
      inner_sub_right, inner_sub_left, inner_sub_left]; ring
  linarith [(abs_lt.mp hlt).1]
/-- For even `d ≥ 6` and any regular `2`-simplex frame `Φ`, every frame vector `Φ.frameCol j` is
a robust eigenvector of `regularSimplexTensor d Φ`. -/
theorem isRobustEigenvector_regularSimplexTensor_two_of_even
    {d : ℕ} (heven : Even d) (hd : 6 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) (j : Fin 3) :
    IsRobustEigenvector (regularSimplexTensor d Φ) (Φ.frameCol j) :=
  isRobustEigenvector_of_mem_signedSimplexSet heven hd hΦ
    (mem_signedSimplexSet_iff.mpr ⟨j, Or.inl rfl⟩)
/-- For even `d ≥ 2`, every boundary unit vector `u ∈ simplexSectorBoundary Φ` is a Euclidean
eigenpair of `regularSimplexTensor d Φ` with eigenvalue `(3 / 2) * (√3 / 2) ^ (d - 2)`. -/
theorem isEuclidEigenpair_of_mem_simplexSectorBoundary
    {d : ℕ} (heven : Even d) (hd : 2 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ simplexSectorBoundary Φ) :
    IsEuclidEigenpair (regularSimplexTensor d Φ)
      ((3 / 2 : ℝ) * (Real.sqrt 3 / 2) ^ (d - 2)) u := by
  rcases hu with ⟨hu_norm, j₀, hj₀⟩
  refine ⟨norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero), hΦ.ext_inner fun m ↦ ?_⟩
  have hodd : Odd (d - 1) := by obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩
  have heven2 : Even (d - 2) := by obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩
  have hdist := fin3_distinct j₀
  obtain ⟨hj2, ha_sq⟩ := boundary_inner_relations hΦ hu_norm hj₀
  have ha_pow : ⟪Φ.frameCol (j₀ + 1), u⟫_ℝ ^ (d - 2) = (Real.sqrt 3 / 2) ^ (d - 2) := by
    obtain ⟨k, hk⟩ := heven2; rw [hk, ← two_mul, pow_mul, pow_mul, ha_sq]
    congr 1; ring_nf; norm_num
  have hpow_d1 : ⟪Φ.frameCol (j₀ + 1), u⟫_ℝ ^ (d - 1) =
      (Real.sqrt 3 / 2) ^ (d - 2) * ⟪Φ.frameCol (j₀ + 1), u⟫_ℝ := by
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ', ha_pow]; ring
  rw [euclidVecContract_regularSimplexTensor (by omega),
    fin3_perm_sum j₀ fun j ↦ (⟪Φ.frameCol j, u⟫_ℝ ^ (d - 1)) • Φ.frameCol j,
    hj₀, zero_pow (by omega : d - 1 ≠ 0), zero_smul, zero_add, hj2, hodd.neg_pow, neg_smul,
    ← sub_eq_add_neg, ← smul_sub, inner_smul_right, inner_smul_right, inner_sub_right]
  have hcases : m = j₀ ∨ m = j₀ + 1 ∨ m = j₀ + 2 := by fin_cases j₀ <;> fin_cases m <;> decide
  rcases hcases with rfl | rfl | rfl
  · simp [hΦ.inner_frameCol_of_ne hdist.1, hΦ.inner_frameCol_of_ne hdist.2.1, hj₀]
  · rw [real_inner_self_eq_norm_sq, hΦ.norm_frameCol_eq_one, one_pow,
      hΦ.inner_frameCol_of_ne hdist.2.2, hpow_d1]; ring
  · rw [real_inner_self_eq_norm_sq, hΦ.norm_frameCol_eq_one, one_pow,
      hΦ.inner_frameCol_of_ne hdist.2.2.symm, hj2, hpow_d1]; ring
/-- Every boundary point `u ∈ simplexSectorBoundary Φ` admits a signed frame vector
`w ∈ signedSimplexSet Φ` (`w ≠ u`) such that every neighborhood of `u` contains a point whose
tensor power iterates converge to `w`. -/
theorem exists_signedSimplex_ball_tendsto_of_mem_simplexSectorBoundary
    {d : ℕ} (heven : Even d) (hd : 6 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ simplexSectorBoundary Φ) :
    ∃ w ∈ signedSimplexSet Φ, w ≠ u ∧ ∀ ε > 0, ∃ x₀ ∈ Metric.ball u ε,
      Tendsto (fun k : ℕ ↦ (tensorPowerMap (regularSimplexTensor d Φ))^[k] x₀) atTop (nhds w) := by
  rcases hu with ⟨hu_norm, j₀, hj₀⟩; have hdist := fin3_distinct j₀
  obtain ⟨hj2, ha_sq⟩ := boundary_inner_relations hΦ hu_norm hj₀
  have ha_ne : ⟪Φ.frameCol (j₀ + 1), u⟫_ℝ ≠ 0 := fun h0 ↦ by rw [h0] at ha_sq; norm_num at ha_sq
  obtain ⟨s, hs, hw_mem, hwu_eq⟩ := exists_signed_col_abs_inner Φ (j₀ + 1) ha_ne
  let w : EuclideanSpace ℝ (Fin 2) := s • Φ.frameCol (j₀ + 1)
  have hw_norm : ‖w‖ = 1 := norm_eq_one_of_mem_signedSimplexSet hΦ hw_mem
  have hw_ne_u : w ≠ u := fun h ↦ by
    have h0 := congrArg (⟪Φ.frameCol j₀, ·⟫_ℝ) h
    rw [hj₀, show ⟪Φ.frameCol j₀, w⟫_ℝ = s * -(1 / 2 : ℝ) by
      dsimp [w]; rw [inner_smul_right, hΦ.inner_frameCol_of_ne hdist.1]; norm_num] at h0
    rcases hs with hs1 | hs1 <;> rw [hs1] at h0 <;> norm_num at h0
  refine ⟨w, hw_mem, hw_ne_u, fun ε hε ↦ ?_⟩
  let δ : ℝ := min (ε / 2) (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let x₀ : EuclideanSpace ℝ (Fin 2) := u + δ • w
  refine ⟨x₀, ?_, tendsto_iterate_tensorPowerMap_regularSimplexTensor_two heven hd hΦ hw_mem ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, show x₀ - u = δ • w by dsimp [x₀]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, hw_norm, mul_one]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  · intro v hv hv_ne; obtain ⟨jv, sv, hsv, rfl⟩ := mem_signedSimplexSet_iff_exists_sign.mp hv
    have hv_le_wu : ⟪sv • Φ.frameCol jv, u⟫_ℝ ≤ ⟪w, u⟫_ℝ := by
      have h1 : ⟪sv • Φ.frameCol jv, u⟫_ℝ ≤ |⟪Φ.frameCol jv, u⟫_ℝ| := by
        rw [inner_smul_left, RCLike.conj_to_real]
        rcases hsv with rfl | rfl <;> [simpa using le_abs_self _; simpa using neg_le_abs _]
      have hjv : jv = j₀ ∨ jv = j₀ + 1 ∨ jv = j₀ + 2 := by fin_cases j₀ <;> fin_cases jv <;> decide
      rw [show ⟪w, u⟫_ℝ = _ from hwu_eq]; rcases hjv with rfl | rfl | rfl
      · simpa [hj₀] using h1.trans (by simp [hj₀])
      · exact h1
      · rwa [hj2, abs_neg] at h1
    have hvw_lt : ⟪sv • Φ.frameCol jv, w⟫_ℝ < 1 := by
      dsimp [w]; rw [signed_frameCol_inner hΦ hsv hs jv (j₀ + 1)]
      by_cases hjvw : jv = j₀ + 1
      · subst hjvw; have hss : sv ≠ s := fun e ↦ hv_ne (by dsimp [w]; rw [e])
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        rcases hs with hs1 | hs1 <;> rcases hsv with rfl | rfl <;> simp [hs1] at hss ⊢
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjvw)]
        rcases hs with hs1 | hs1 <;> rcases hsv with rfl | rfl <;> simp [hs1] <;> norm_num
    have h1 : ⟪sv • Φ.frameCol jv, x₀⟫_ℝ =
        ⟪sv • Φ.frameCol jv, u⟫_ℝ + δ * ⟪sv • Φ.frameCol jv, w⟫_ℝ := by
      dsimp [x₀]; rw [inner_add_right, inner_smul_right]
    have h2 : ⟪w, x₀⟫_ℝ = ⟪w, u⟫_ℝ + δ * 1 := by
      dsimp [x₀]; rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw_norm,
        one_pow]
    nlinarith
/-- For even `d ≥ 6`, no boundary point `u ∈ simplexSectorBoundary Φ` is a robust eigenvector of
`regularSimplexTensor d Φ`. -/
theorem not_isRobustEigenvector_of_mem_simplexSectorBoundary
    {d : ℕ} (heven : Even d) (hd : 6 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ simplexSectorBoundary Φ) :
    ¬ IsRobustEigenvector (regularSimplexTensor d Φ) u := fun ⟨_, ε, hε, hconv⟩ ↦ by
  obtain ⟨w, _, hw_ne, hball⟩ :=
    exists_signedSimplex_ball_tendsto_of_mem_simplexSectorBoundary heven hd hΦ hu
  obtain ⟨x₀, hx₀_ball, ht_w⟩ := hball ε hε
  exact hw_ne (tendsto_nhds_unique ht_w (hconv x₀ hx₀_ball))
/-- Every boundary point `u ∈ simplexSectorBoundary Φ` belongs to the topological frontier of
`convergenceRegion (regularSimplexTensor d Φ) w` for some `w ∈ signedSimplexSet Φ` when
`d ≥ 6` is even. -/
theorem mem_frontier_convergenceRegion_of_mem_simplexSectorBoundary
    {d : ℕ} (heven : Even d) (hd : 6 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ simplexSectorBoundary Φ) :
    ∃ w ∈ signedSimplexSet Φ,
      u ∈ frontier (convergenceRegion (regularSimplexTensor d Φ) w) := by
  obtain ⟨w, hw_mem, hw_ne, hball⟩ :=
    exists_signedSimplex_ball_tendsto_of_mem_simplexSectorBoundary heven hd hΦ hu
  refine ⟨w, hw_mem, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hu_int ↦ ?_⟩
  · obtain ⟨x₀, hx₀_ball, ht_w⟩ := hball ε hε; exact ⟨x₀, ht_w, by simpa [dist_comm] using hx₀_ball⟩
  · have hfp := (isEuclidEigenpair_of_mem_simplexSectorBoundary heven (by omega) hΦ
      hu).tensorPowerMap_eq_self_of_pos hu.1 (by positivity)
    have ht_u : Tendsto (fun k : ℕ ↦ (tensorPowerMap (regularSimplexTensor d Φ))^[k] u)
        atTop (nhds u) := by simp_rw [Function.iterate_fixed hfp]; exact tendsto_const_nhds
    exact hw_ne (tendsto_nhds_unique ht_u (interior_subset hu_int)).symm
private lemma abs_ne_of_sum_zero {a b c : ℝ} (hsum : a + b + c = 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hca : |c| ≤ |a|) : |b| ≠ |a| := fun hba ↦ by
  rcases abs_eq_abs.mp hba with hab | hab
  · have h2 : |-(2 * a)| ≤ |a| := by rwa [show c = -(2 * a) by linarith] at hca
    rw [abs_neg, abs_mul, abs_of_pos two_pos] at h2; linarith [abs_pos.mpr ha]
  · exact hc (by linarith)
private lemma exists_unique_max_or_mem_simplexSectorBoundary
    {Φ : Matrix (Fin 2) (Fin 3) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    (∃ w ∈ signedSimplexSet Φ, ∀ v ∈ signedSimplexSet Φ, v ≠ w → ⟪v, u⟫_ℝ < ⟪w, u⟫_ℝ) ∨
      u ∈ simplexSectorBoundary Φ := by
  by_cases hzero : ∃ j : Fin 3, ⟪Φ.frameCol j, u⟫_ℝ = 0
  · exact Or.inr ⟨hu, hzero⟩
  push Not at hzero
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j ↦ |⟪Φ.frameCol j, u⟫_ℝ|) Finset.univ_nonempty
  obtain ⟨s, hs, hw_mem, hwu_eq⟩ := exists_signed_col_abs_inner Φ j₀ (hzero j₀)
  let w : EuclideanSpace ℝ (Fin 2) := s • Φ.frameCol j₀
  have hwu_pos : 0 < ⟪w, u⟫_ℝ := (show ⟪w, u⟫_ℝ = _ from hwu_eq) ▸ abs_pos.mpr (hzero j₀)
  have hsum : ⟪Φ.frameCol j₀, u⟫_ℝ + ⟪Φ.frameCol (j₀ + 1), u⟫_ℝ +
      ⟪Φ.frameCol (j₀ + 2), u⟫_ℝ = 0 := by
    rw [← inner_add_left, ← inner_add_left, ← fin3_perm_sum j₀ Φ.frameCol,
      hΦ.sum_frameCol_eq_zero, inner_zero_left]
  have hstrict (j : Fin 3) (hj : j ≠ j₀) : |⟪Φ.frameCol j, u⟫_ℝ| < ⟪w, u⟫_ℝ := by
    rw [show ⟪w, u⟫_ℝ = _ from hwu_eq]; refine lt_of_le_of_ne (hj₀_max j (Finset.mem_univ j)) ?_
    have hj_cases : j = j₀ + 1 ∨ j = j₀ + 2 := by fin_cases j₀ <;> fin_cases j <;> simp_all
    rcases hj_cases with rfl | rfl
    · exact abs_ne_of_sum_zero hsum (hzero j₀) (hzero (j₀ + 2)) (hj₀_max _ (Finset.mem_univ _))
    · exact abs_ne_of_sum_zero (by linarith) (hzero j₀) (hzero (j₀ + 1))
        (hj₀_max _ (Finset.mem_univ _))
  refine Or.inl ⟨w, hw_mem, fun v hv hv_ne ↦ ?_⟩
  obtain ⟨jv, sv, hsv, rfl⟩ := mem_signedSimplexSet_iff_exists_sign.mp hv
  by_cases hjv : jv = j₀
  · subst hjv; have hss : sv ≠ s := fun e ↦ hv_ne (by dsimp [w]; rw [e])
    have hmul : sv = -s := by
      rcases hs with hs1 | hs1 <;> rcases hsv with rfl | rfl <;> simp [hs1] at hss ⊢
    rw [hmul, neg_smul, inner_neg_left]; linarith
  · rw [inner_smul_left, RCLike.conj_to_real]; rcases hsv with rfl | rfl
    · rw [one_mul]; exact (le_abs_self _).trans_lt (hstrict jv hjv)
    · rw [neg_one_mul]; exact (neg_le_abs _).trans_lt (hstrict jv hjv)
/-- **Classification of robust eigenvectors for `n = 2` and all even `d ≥ 6`**: a vector `u ∈ ℝ^2`
is a robust eigenvector of `regularSimplexTensor d Φ` if and only if `u ∈ signedSimplexSet Φ`. -/
theorem isRobustEigenvector_regularSimplexTensor_two_iff
    {d : ℕ} (heven : Even d) (hd : 6 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) (u : EuclideanSpace ℝ (Fin 2)) :
    IsRobustEigenvector (regularSimplexTensor d Φ) u ↔ u ∈ signedSimplexSet Φ := by
  refine ⟨fun hrob ↦ ?_, isRobustEigenvector_of_mem_signedSimplexSet heven hd hΦ⟩
  rcases exists_unique_max_or_mem_simplexSectorBoundary hΦ hrob.norm_eq_one with
    ⟨w, hw_mem, hw_max⟩ | hbd
  · have ht_w := tendsto_iterate_tensorPowerMap_regularSimplexTensor_two heven hd hΦ hw_mem hw_max
    have ht_u : Tendsto (fun k : ℕ ↦ (tensorPowerMap (regularSimplexTensor d Φ))^[k] u)
        atTop (nhds u) := by
      simp_rw [Function.iterate_fixed hrob.tensorPowerMap_eq_self]; exact tendsto_const_nhds
    rwa [tendsto_nhds_unique ht_u ht_w]
  · exact absurd hrob (not_isRobustEigenvector_of_mem_simplexSectorBoundary heven hd hΦ hbd)
/-- On the unit circle `‖u‖ = 1`, for `n = 2` and even `d ≥ 6`, `u` belongs to the frontier of
some `convergenceRegion (regularSimplexTensor d Φ) w` (`w ∈ signedSimplexSet Φ`) if and only if
`u ∈ simplexSectorBoundary Φ`. -/
theorem mem_frontier_convergenceRegion_iff_mem_simplexSectorBoundary
    {d : ℕ} (heven : Even d) (hd : 6 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    (∃ w ∈ signedSimplexSet Φ, u ∈ frontier (convergenceRegion (regularSimplexTensor d Φ) w)) ↔
      u ∈ simplexSectorBoundary Φ := by
  refine ⟨?_, mem_frontier_convergenceRegion_of_mem_simplexSectorBoundary heven hd hΦ⟩
  rintro ⟨w, hw_mem, hu_fr⟩
  rcases exists_unique_max_or_mem_simplexSectorBoundary hΦ hu with ⟨w', hw'_mem, hw'_max⟩ | hbd
  · exfalso
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x₀ : EuclideanSpace ℝ (Fin 2) | ∀ v ∈ signedSimplexSet Φ, v ≠ w' → ⟪v, x₀⟫_ℝ < ⟪w', x₀⟫_ℝ}
    have hU_open : IsOpen U := by
      have hfin : (signedSimplexSet Φ).Finite := (Set.finite_range _).union (Set.finite_range _)
      have hU_eq : U = ⋂ v ∈ hfin.toFinset.erase w',
          {x₀ : EuclideanSpace ℝ (Fin 2) | ⟪v, x₀⟫_ℝ < ⟪w', x₀⟫_ℝ} := by
        ext x₀; simp only [U, Set.mem_iInter, Finset.mem_erase, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, and_imp]
        exact ⟨fun h v hne hv ↦ h v hv hne, fun h v hv hne ↦ h v hne hv⟩
      rw [hU_eq]; exact isOpen_biInter_finset fun v _ ↦
        isOpen_lt (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    have hU_sub : U ⊆ convergenceRegion (regularSimplexTensor d Φ) w' := fun x₀ hx₀ ↦
      tendsto_iterate_tensorPowerMap_regularSimplexTensor_two heven hd hΦ hw'_mem hx₀
    by_cases hww' : w = w'
    · subst hww'; exact hu_fr.2 (hU_open.subset_interior_iff.mpr hU_sub hw'_max)
    · obtain ⟨x₀, hx₀U, hx₀S⟩ := mem_closure_iff.mp hu_fr.1 U hU_open hw'_max
      exact hww' (tendsto_nhds_unique hx₀S (hU_sub hx₀U))
  · exact hbd
/-- **Classification of unit real eigenvectors for `n = 2` and all even `d ≥ 6`**: for `‖u‖ = 1`,
`u` is a real Euclidean eigenvector of `regularSimplexTensor d Φ` if and only if
`u ∈ signedSimplexSet Φ ∨ u ∈ simplexSectorBoundary Φ`. -/
theorem isEuclidEigenvector_regularSimplexTensor_two_iff
    {d : ℕ} (heven : Even d) (hd : 6 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    IsEuclidEigenvector (regularSimplexTensor d Φ) u ↔
      u ∈ signedSimplexSet Φ ∨ u ∈ simplexSectorBoundary Φ := by
  refine ⟨fun ⟨mu, hmu⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hmu_pos : 0 < mu := by
      rw [show mu = ⟪u, euclidVecContract (regularSimplexTensor d Φ) u⟫_ℝ by
          rw [hmu.euclidVecContract_eq, inner_smul_right, real_inner_self_eq_norm_sq, hu]; norm_num,
        euclidVecContract_regularSimplexTensor (by omega), inner_sum]
      simp_rw [show ∀ j : Fin 3, ⟪u, ⟪Φ.frameCol j, u⟫_ℝ ^ (d - 1) • Φ.frameCol j⟫_ℝ =
          ⟪Φ.frameCol j, u⟫_ℝ ^ d from fun j ↦ by
        rw [inner_smul_right, real_inner_comm u (Φ.frameCol j), mul_comm, ← pow_succ',
          Nat.sub_add_cancel (by omega)]]
      obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 3, ⟪Φ.frameCol j, u⟫_ℝ ≠ 0 := by
        by_contra! hall; have hs := hΦ.sum_inner_sq_eq u; simp [hall, hu] at hs; norm_num at hs
      exact Finset.sum_pos' (fun j _ ↦ heven.pow_nonneg _) ⟨j₀, by simp, heven.pow_pos hj₀⟩
    have hfp := hmu.tensorPowerMap_eq_self_of_pos hu hmu_pos
    rcases exists_unique_max_or_mem_simplexSectorBoundary hΦ hu with ⟨w, hw_mem, hw_max⟩ | hbd
    · have ht_w := tendsto_iterate_tensorPowerMap_regularSimplexTensor_two heven hd hΦ hw_mem hw_max
      have ht_u : Tendsto (fun k : ℕ ↦ (tensorPowerMap (regularSimplexTensor d Φ))^[k] u)
          atTop (nhds u) := by simp_rw [Function.iterate_fixed hfp]; exact tendsto_const_nhds
      exact Or.inl (by rwa [tendsto_nhds_unique ht_u ht_w])
    · exact Or.inr hbd
  · have he := isEuclidEigenpair_regularSimplexTensor_frameCol_even heven (by omega) hΦ
    rcases h with hmem | hbd
    · obtain ⟨j, rfl | rfl⟩ := mem_signedSimplexSet_iff.mp hmem
      · exact (he j).isEuclidEigenvector
      · exact ((he j).neg_vec_of_even heven).isEuclidEigenvector
    · exact (isEuclidEigenpair_of_mem_simplexSectorBoundary heven (by omega) hΦ
        hbd).isEuclidEigenvector
/-! ### Complex polynomial determinant system for Mercedes-Benz eigenvectors -/
/-- The complex order-`d` Mercedes-Benz symmetric tensor over `ℂ`. -/
@[expose] noncomputable def mercedesBenzComplexTensor (d : ℕ) : CubicTensor d 2 ℂ :=
  symmDecompTensor d (fun _ : Fin 3 ↦ (1 : ℂ))
    (fun j ↦ (mercedesBenzMatrix.map Complex.ofRealHom).frameCol j)
/-- Definitional unfolding of `mercedesBenzComplexTensor`. -/
theorem mercedesBenzComplexTensor_def (d : ℕ) :
    mercedesBenzComplexTensor d = symmDecompTensor d (fun _ : Fin 3 ↦ (1 : ℂ))
      (fun j ↦ (mercedesBenzMatrix.map Complex.ofRealHom).frameCol j) := rfl
/-- `mercedesBenzComplexTensor d` is symmetric for every `d`. -/
theorem isSymmetric_mercedesBenzComplexTensor (d : ℕ) : (mercedesBenzComplexTensor d).IsSymmetric :=
  isSymmetric_symmDecompTensor d _ _
/-- Exact complex vector contraction of `mercedesBenzComplexTensor d` (`1 ≤ d`) at `![u, v]`. -/
theorem vecContract_mercedesBenzComplexTensor {d : ℕ} (hd : 1 ≤ d) (u v : ℂ) :
    (mercedesBenzComplexTensor d).vecContract ![u, v] =
      ![(((√3 : ℝ) : ℂ) / 2 * ((((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1) -
          (((√3 : ℝ) : ℂ) / 2) * (-(((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1)),
        (v ^ (d - 1) -
          (1 / 2 : ℂ) * ((((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1) -
          (1 / 2 : ℂ) * (-(((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1))] := by
  let Φℂ : Matrix (Fin 2) (Fin 3) ℂ := mercedesBenzMatrix.map Complex.ofRealHom
  have h0 : (Φℂ.frameCol 0).ofLp ⬝ᵥ ![u, v] = v := by
    simp [Φℂ, dotProduct, Fin.sum_univ_two, mercedesBenzMatrix_apply]
  have h1 : (Φℂ.frameCol 1).ofLp ⬝ᵥ ![u, v] =
      (((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v := by
    simp [Φℂ, dotProduct, Fin.sum_univ_two, mercedesBenzMatrix_apply]; ring
  have h2 : (Φℂ.frameCol 2).ofLp ⬝ᵥ ![u, v] =
      -(((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v := by
    simp [Φℂ, dotProduct, Fin.sum_univ_two, mercedesBenzMatrix_apply]; ring
  rw [mercedesBenzComplexTensor_def, symmDecompTensor_def, Fin.sum_univ_three]
  simp only [one_smul, vecContract_add, vecContract_symmRankOne hd]
  change ((Φℂ.frameCol 0).ofLp ⬝ᵥ ![u, v]) ^ (d - 1) • (Φℂ.frameCol 0).ofLp +
    ((Φℂ.frameCol 1).ofLp ⬝ᵥ ![u, v]) ^ (d - 1) • (Φℂ.frameCol 1).ofLp +
    ((Φℂ.frameCol 2).ofLp ⬝ᵥ ![u, v]) ^ (d - 1) • (Φℂ.frameCol 2).ofLp = _
  rw [h0, h1, h2]; funext i; fin_cases i <;> simp [Φℂ, mercedesBenzMatrix_apply] <;> ring
/-- Complex polynomial characterization of unit-quadric (`u ^ 2 + v ^ 2 = 1`) eigenvectors of
`mercedesBenzComplexTensor d` (`1 ≤ d`): `![u, v]` is an eigenvector if and only if the `2 × 2`
determinant polynomial vanishes. -/
theorem isEigenvector_mercedesBenzComplexTensor_iff {d : ℕ} (hd : 1 ≤ d) {u v : ℂ}
    (huv : u ^ 2 + v ^ 2 = 1) :
    IsEigenvector (mercedesBenzComplexTensor d) ![u, v] ↔
      (((√3 : ℝ) : ℂ) / 2 * ((((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1) -
        (((√3 : ℝ) : ℂ) / 2) * (-(((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1)) * v -
      u * (v ^ (d - 1) - (1 / 2 : ℂ) * ((((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1) -
        (1 / 2 : ℂ) * (-(((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1)) = 0 := by
  let c := (mercedesBenzComplexTensor d).vecContract ![u, v]
  have hc := vecContract_mercedesBenzComplexTensor hd u v
  have hc0 : c 0 = _ := congrFun hc 0; simp only [Matrix.cons_val_zero] at hc0
  have hc1 : c 1 = _ := congrFun hc 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hc1; rw [← hc0, ← hc1]
  have hne : (![u, v] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by
    rw [show u = 0 by simpa using congrFun h0 0, show v = 0 by simpa using congrFun h0 1] at huv
    norm_num at huv
  refine ⟨fun ⟨μ, _, hμ⟩ ↦ ?_, fun hdet ↦ ⟨u * c 0 + v * c 1, hne, funext fun i ↦ ?_⟩⟩
  · rw [show c 0 = μ * u by simpa [c] using congrFun hμ 0,
      show c 1 = μ * v by simpa [c] using congrFun hμ 1]; ring
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    · linear_combination -c 0 * huv + v * hdet
    · linear_combination -c 1 * huv - u * hdet
/-- Matrix-determinant formulation of `isEigenvector_mercedesBenzComplexTensor_iff` matching the
`2 × 2` determinant system over `ℂ`. -/
theorem isEigenvector_mercedesBenzComplexTensor_iff_det {d : ℕ} (hd : 1 ≤ d) {u v : ℂ}
    (huv : u ^ 2 + v ^ 2 = 1) :
    IsEigenvector (mercedesBenzComplexTensor d) ![u, v] ↔
      (Matrix.of ![![(((√3 : ℝ) : ℂ) / 2 *
          ((((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1) -
          (((√3 : ℝ) : ℂ) / 2) * (-(((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1)), u],
        ![v ^ (d - 1) - (1 / 2 : ℂ) * ((((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1) -
          (1 / 2 : ℂ) * (-(((√3 : ℝ) : ℂ) / 2) * u - (1 / 2 : ℂ) * v) ^ (d - 1), v]]).det = 0 := by
  rw [Matrix.det_fin_two_of, isEigenvector_mercedesBenzComplexTensor_iff hd huv]
/-! ### Open conjectures for regular simplex tensors -/
/-- **Conjecture 4.8 (Muller–Robeva–Usevich, `arXiv:2111.06880v3`,
`main_revision1.tex:618–620`)**: in the Table 1 convergence regime `2 ≤ n`, `3 ≤ d`, `7 ≤ n + d`,
the robust eigenvectors of `regularSimplexTensor d Φ` are `signedSimplexSet Φ` (even `d`) or
`Set.range Φ.frameCol` (odd `d`). -/
@[expose] def RegularSimplexRobustConjecture : Prop :=
  ∀ {n d : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}, 2 ≤ n → 3 ≤ d → 7 ≤ n + d →
    IsUnitRegularSimplexFrame Φ → ∀ u : EuclideanSpace ℝ (Fin n),
      IsRobustEigenvector (regularSimplexTensor d Φ) u ↔
        (if Even d then u ∈ signedSimplexSet Φ else u ∈ Set.range Φ.frameCol)
theorem regularSimplexRobustConjecture_def : RegularSimplexRobustConjecture =
    (∀ {n d : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}, 2 ≤ n → 3 ≤ d → 7 ≤ n + d →
      IsUnitRegularSimplexFrame Φ → ∀ u : EuclideanSpace ℝ (Fin n),
        IsRobustEigenvector (regularSimplexTensor d Φ) u ↔
          (if Even d then u ∈ signedSimplexSet Φ else u ∈ Set.range Φ.frameCol)) := rfl
@[simp, grind =] theorem regularSimplexRobustConjecture_iff : RegularSimplexRobustConjecture ↔
    ∀ {n d : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}, 2 ≤ n → 3 ≤ d → 7 ≤ n + d →
      IsUnitRegularSimplexFrame Φ → ∀ u : EuclideanSpace ℝ (Fin n),
        IsRobustEigenvector (regularSimplexTensor d Φ) u ↔
          (if Even d then u ∈ signedSimplexSet Φ else u ∈ Set.range Φ.frameCol) := Iff.rfl
/-- Odd-order specialization of Conjecture 4.8 (`2 ≤ n`, `3 ≤ d`, `7 ≤ n + d`, `Odd d`). -/
@[expose] def RegularSimplexRobustConjectureOdd : Prop :=
  ∀ {n d : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}, 2 ≤ n → 3 ≤ d → 7 ≤ n + d → Odd d →
    IsUnitRegularSimplexFrame Φ → ∀ u : EuclideanSpace ℝ (Fin n),
      IsRobustEigenvector (regularSimplexTensor d Φ) u ↔ u ∈ Set.range Φ.frameCol
theorem regularSimplexRobustConjectureOdd_def : RegularSimplexRobustConjectureOdd =
    (∀ {n d : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}, 2 ≤ n → 3 ≤ d → 7 ≤ n + d → Odd d →
      IsUnitRegularSimplexFrame Φ → ∀ u : EuclideanSpace ℝ (Fin n),
        IsRobustEigenvector (regularSimplexTensor d Φ) u ↔ u ∈ Set.range Φ.frameCol) := rfl
@[simp, grind =] theorem regularSimplexRobustConjectureOdd_iff :
    RegularSimplexRobustConjectureOdd ↔ ∀ {n d : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ},
      2 ≤ n → 3 ≤ d → 7 ≤ n + d → Odd d → IsUnitRegularSimplexFrame Φ →
        ∀ u : EuclideanSpace ℝ (Fin n),
          IsRobustEigenvector (regularSimplexTensor d Φ) u ↔ u ∈ Set.range Φ.frameCol := Iff.rfl
theorem RegularSimplexRobustConjecture.odd (h : RegularSimplexRobustConjecture) :
    RegularSimplexRobustConjectureOdd := fun hn hd hsum hodd hΦ u ↦ by
  simpa [Nat.not_even_iff_odd.mpr hodd] using h hn hd hsum hΦ u
theorem RegularSimplexRobustConjecture.mem_signedSimplexSet (h : RegularSimplexRobustConjecture)
    {n d : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ} (hn : 2 ≤ n) (hd : 3 ≤ d)
    (hsum : 7 ≤ n + d) (hΦ : IsUnitRegularSimplexFrame Φ) {u : EuclideanSpace ℝ (Fin n)}
    (hu : IsRobustEigenvector (regularSimplexTensor d Φ) u) : u ∈ signedSimplexSet Φ := by
  have hiff := (h hn hd hsum hΦ u).mp hu; by_cases he : Even d
  · simpa [he] using hiff
  · exact Set.mem_union_left _ (by simpa [he] using hiff)
/-- **Conjecture 4.9 (Muller–Robeva–Usevich, `arXiv:2111.06880v3`,
`main_revision1.tex:758–760`)**: excluding `(n, d) = (2, 4)`, every unit real eigenvector of
`regularSimplexTensor d Φ` (`2 ≤ n`, `3 ≤ d`) lies in `signedSimplexSet Φ` or (for even `6 ≤ d`) on
the frontier of a convergence region. -/
@[expose] def RegularSimplexRealEigenvectorConjecture : Prop :=
  ∀ {n d : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}, 2 ≤ n → 3 ≤ d → (n ≠ 2 ∨ d ≠ 4) →
    IsUnitRegularSimplexFrame Φ → ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
      IsEuclidEigenvector (regularSimplexTensor d Φ) u → u ∈ signedSimplexSet Φ ∨
        (Even d ∧ 6 ≤ d ∧ ∃ w ∈ signedSimplexSet Φ,
          u ∈ frontier (convergenceRegion (regularSimplexTensor d Φ) w))
theorem regularSimplexRealEigenvectorConjecture_def : RegularSimplexRealEigenvectorConjecture =
    (∀ {n d : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}, 2 ≤ n → 3 ≤ d → (n ≠ 2 ∨ d ≠ 4) →
      IsUnitRegularSimplexFrame Φ → ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
        IsEuclidEigenvector (regularSimplexTensor d Φ) u → u ∈ signedSimplexSet Φ ∨
          (Even d ∧ 6 ≤ d ∧ ∃ w ∈ signedSimplexSet Φ,
            u ∈ frontier (convergenceRegion (regularSimplexTensor d Φ) w))) := rfl
@[simp, grind =] theorem regularSimplexRealEigenvectorConjecture_iff :
    RegularSimplexRealEigenvectorConjecture ↔ ∀ {n d : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ},
      2 ≤ n → 3 ≤ d → (n ≠ 2 ∨ d ≠ 4) → IsUnitRegularSimplexFrame Φ →
        ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
          IsEuclidEigenvector (regularSimplexTensor d Φ) u → u ∈ signedSimplexSet Φ ∨
            (Even d ∧ 6 ≤ d ∧ ∃ w ∈ signedSimplexSet Φ,
              u ∈ frontier (convergenceRegion (regularSimplexTensor d Φ) w)) := Iff.rfl
/-- Unconditional planar even-order (`n = 2`, `Even d`, `6 ≤ d`) robust-eigenvector classification
in the `if Even d` form of Conjecture 4.8. -/
theorem isRobustEigenvector_regularSimplexTensor_two_even_ite_iff {d : ℕ} (heven : Even d)
    (hd : 6 ≤ d) {Φ : Matrix (Fin 2) (Fin 3) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ)
    (u : EuclideanSpace ℝ (Fin 2)) : IsRobustEigenvector (regularSimplexTensor d Φ) u ↔
      (if Even d then u ∈ signedSimplexSet Φ else u ∈ Set.range Φ.frameCol) := by
  simpa [heven] using isRobustEigenvector_regularSimplexTensor_two_iff heven hd hΦ u
/-- Unconditional planar even-order (`n = 2`, `Even d`, `6 ≤ d`) real-eigenvector classification
into `signedSimplexSet Φ` or convergence-region frontiers. -/
theorem mem_signedSimplexSet_or_frontier_of_two_even {d : ℕ} (heven : Even d) (hd : 6 ≤ d)
    {Φ : Matrix (Fin 2) (Fin 3) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (heig : IsEuclidEigenvector (regularSimplexTensor d Φ) u) : u ∈ signedSimplexSet Φ ∨
      (Even d ∧ 6 ≤ d ∧ ∃ w ∈ signedSimplexSet Φ,
        u ∈ frontier (convergenceRegion (regularSimplexTensor d Φ) w)) :=
  ((isEuclidEigenvector_regularSimplexTensor_two_iff heven hd hΦ hu).mp heig).imp id
    fun h ↦ ⟨heven, hd, mem_frontier_convergenceRegion_of_mem_simplexSectorBoundary heven hd hΦ h⟩
end Papers.arxiv_2111_06880
