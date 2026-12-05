module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobir Adashev, Ivan Kaygorodov, Abror
   Khudoyberdiyev, Aloberdi Sattarov, "The algebraic and geometric classification of nilpotent
   left-symmetric algebras", arXiv:2106.00336, https://arxiv.org/abs/2106.00336, DOI:
   https://doi.org/10.1016/j.geomphys.2021.104287. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_00336.NovikovNormalForm

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Orbit-Closure Reduction for 4-Dimensional Nilpotent Complex Novikov Algebras

Direct proof under standard Lean axioms (`arXiv:2106.00336`, Section 2.3) that every
4-dimensional nilpotent complex Novikov algebra lies in the union of the Zariski orbit closures of
`N4_20` and `N4_22`:
`nilpotentNovikovVariety ℂ 4 ⊆ zariskiClosure ℂ (orbitUnion N4_20 Set.univ) ∪
  zariskiClosure ℂ (orbitUnion N4_22 Set.univ)`.

Combines Branches A1, `F_M100`, and A2 from `NovikovNormalForm` with Branch B1 (`2step_3×3`),
Branch B2 rank 2 (`2step_2×2`), and Branch B2 rank 1.

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety

public section

/-! ### 1. Branch B1 (`2step_3×3 ⊆ Cl(N4_22)`) -/

section BranchB1

private lemma tendsto_zero_nhdsWithin_red {g : ℂ → ℂ} {L : ℂ}
    (hg : ContinuousAt g 0) (h0 : g 0 = L) :
    Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds L) :=
  (h0 ▸ hg.tendsto).mono_left nhdsWithin_le_nhds

private lemma branchB1_norm_degen_N4_22 {s a q : ℂ}
    (hs : s ≠ 0) (hq : q ≠ 0) (hsa : s - a ≠ 0) :
    UpperTriNovikov 0 0 0 0 0 0 0 0 q (s + a) (s - a) 0 0 0 ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) := by
  let lam : ℂ := 1 - a / s
  obtain ⟨c1, hc1_sq⟩ := IsAlgClosed.exists_pow_nat_eq (q / (s - a)) (by omega : 0 < 2)
  have hc1 : c1 ≠ 0 := fun hz ↦
    div_ne_zero hq hsa (by rw [← hc1_sq, hz]; norm_num)
  have hc1_rel : c1 ^ 2 * (s - a) = q := by
    rw [hc1_sq]; exact div_mul_cancel₀ _ hsa
  let M : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t ↦
    Matrix.of ![![t, 0, 0, 0], ![0, c1 * t, 0, 0], ![0, 0, t, 0], ![0, 0, 0, t ^ 2 / s]]
  let d := UpperTriNovikov 0 0 0 0 0 0 0 0 q (s + a) (s - a) 0 0 0
  let c_curve : ℂ → AlgStruct ℂ 4 := fun t ijk ↦
    if ijk = (0, 0, 1) then t / c1
    else if ijk = (0, 1, 2) then c1 * t
    else if ijk = (1, 0, 2) then lam * c1 * t
    else d ijk
  have hdet_ev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, (M t).det ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have hdet : (M t).det = c1 * t ^ 5 / s := by
      rw [Matrix.det_fin_four]; simp [M]; ring
    rw [hdet]
    exact div_ne_zero (mul_ne_zero hc1 (pow_ne_zero 5 ht0)) hs
  have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  refine mem_zariskiClosure_orbitUnion_of_basisMul_tendsto M (fun _ ↦ lam) hdet_ev c_curve ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t _ i j
    have hmul_N (u w : Fin 4 → ℂ) :
        (N4_22 lam).toBilinMap u w =
          ![0, u 0 * w 0, u 0 * w 1 + lam * u 1 * w 0,
            (2 - lam) * u 0 * w 2 + lam * u 1 * w 1 + lam * u 2 * w 0] := by
      ext k
      rw [AlgStruct.toBilinMap_apply]
      simp only [Fin.sum_univ_four, N4_22_apply]
      (fin_cases k <;> simp)
      all_goals ring
    have hM0 : M t 0 = ![t, 0, 0, 0] := by ext k; fin_cases k <;> simp [M]
    have hM1 : M t 1 = ![0, c1 * t, 0, 0] := by ext k; fin_cases k <;> simp [M]
    have hM2 : M t 2 = ![0, 0, t, 0] := by ext k; fin_cases k <;> simp [M]
    have hM3 : M t 3 = ![0, 0, 0, t ^ 2 / s] := by ext k; fin_cases k <;> simp [M]
    have hc02 : (2 - lam) * s = s + a := by dsimp [lam]; field_simp [hs]; ring
    have hc20 : lam * s = s - a := by dsimp [lam]; field_simp [hs]
    have hc11 : lam * c1 ^ 2 * s = q := by
      rw [mul_right_comm, hc20]; linear_combination hc1_rel
    have hLHS :
        (N4_22 lam).toBilinMap (M t i) (M t j) =
          if i = 0 ∧ j = 0 then ![0, t ^ 2, 0, 0]
          else if i = 0 ∧ j = 1 then ![0, 0, c1 * t ^ 2, 0]
          else if i = 1 ∧ j = 0 then ![0, 0, lam * c1 * t ^ 2, 0]
          else if i = 0 ∧ j = 2 then ![0, 0, 0, (2 - lam) * t ^ 2]
          else if i = 1 ∧ j = 1 then ![0, 0, 0, lam * c1 ^ 2 * t ^ 2]
          else if i = 2 ∧ j = 0 then ![0, 0, 0, lam * t ^ 2]
          else 0 := by
      (rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        (rw [hmul_N]; simp only [hM0, hM1, hM2, hM3]; ext k; fin_cases k <;>
          simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff]))
      all_goals ring
    have hRHS :
        ∑ k, c_curve t (i, j, k) • M t k =
          if i = 0 ∧ j = 0 then ![0, (t / c1) * (c1 * t), 0, 0]
          else if i = 0 ∧ j = 1 then ![0, 0, c1 * t ^ 2, 0]
          else if i = 1 ∧ j = 0 then ![0, 0, lam * c1 * t ^ 2, 0]
          else if i = 0 ∧ j = 2 then ![0, 0, 0, (s + a) * (t ^ 2 / s)]
          else if i = 1 ∧ j = 1 then ![0, 0, 0, q * (t ^ 2 / s)]
          else if i = 2 ∧ j = 0 then ![0, 0, 0, (s - a) * (t ^ 2 / s)]
          else 0 := by
      (rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        (rw [Fin.sum_univ_four]; simp only [hM0, hM1, hM2, hM3, c_curve, d, UpperTriNovikov_apply];
          ext k; fin_cases k <;> simp))
      all_goals ring
    rw [hLHS, hRHS]
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte]
    · ext k; fin_cases k <;> simp; field_simp [hc1]
    · ext k; fin_cases k <;> simp; field_simp [hs]; linear_combination hc02 * t ^ 2
    · ext k; fin_cases k <;> simp; field_simp [hs]; linear_combination hc11 * t ^ 2
    · ext k; fin_cases k <;> simp; field_simp [hs]; linear_combination hc20 * t ^ 2
  · intro i j k
    have hc_const (h : (i, j, k) ≠ (0, 0, 1) ∧ (i, j, k) ≠ (0, 1, 2) ∧
        (i, j, k) ≠ (1, 0, 2)) :
        Filter.Tendsto (fun t ↦ c_curve t (i, j, k)) (nhdsWithin 0 {0}ᶜ) (nhds (d (i, j, k))) := by
      have heq : (fun t ↦ c_curve t (i, j, k)) = fun _ ↦ d (i, j, k) := by
        funext t
        rcases h with ⟨h1, h2, h3⟩
        simp only [c_curve, h1, h2, h3, ↓reduceIte]
      rw [heq]; exact tendsto_const_nhds
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
      rcases hfin k with rfl | rfl | rfl | rfl <;> try exact hc_const (by decide)
    · have hca : ContinuousAt (fun t : ℂ ↦ t / c1) 0 := continuousAt_id.div_const c1
      have heq : (fun t ↦ c_curve t (0, 0, 1)) = fun t ↦ t / c1 := by
        funext t; simp [c_curve]
      simpa [heq, d, UpperTriNovikov_apply] using tendsto_zero_nhdsWithin_red hca (by simp)
    · have hca : ContinuousAt (fun t : ℂ ↦ c1 * t) 0 := continuousAt_const.mul continuousAt_id
      have heq : (fun t ↦ c_curve t (0, 1, 2)) = fun t ↦ c1 * t := by
        funext t; simp [c_curve]
      simpa [heq, d, UpperTriNovikov_apply] using tendsto_zero_nhdsWithin_red hca (by simp)
    · have hca : ContinuousAt (fun t : ℂ ↦ lam * c1 * t) 0 :=
        continuousAt_const.mul continuousAt_id
      have heq : (fun t ↦ c_curve t (1, 0, 2)) = fun t ↦ lam * c1 * t := by
        funext t; simp [c_curve]
      simpa [heq, d, UpperTriNovikov_apply] using tendsto_zero_nhdsWithin_red hca (by simp)

private def mat3Eval (M : Matrix (Fin 3) (Fin 3) ℂ) (u w : Fin 3 → ℂ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u i * M i j * w j

private lemma mat3Eval_add_left (M : Matrix (Fin 3) (Fin 3) ℂ) (u1 u2 w : Fin 3 → ℂ) :
    mat3Eval M (fun i ↦ u1 i + u2 i) w = mat3Eval M u1 w + mat3Eval M u2 w := by
  simp [mat3Eval, Fin.sum_univ_three]; ring

private lemma mat3Eval_sub_left (M : Matrix (Fin 3) (Fin 3) ℂ) (u1 u2 w : Fin 3 → ℂ) :
    mat3Eval M (fun i ↦ u1 i - u2 i) w = mat3Eval M u1 w - mat3Eval M u2 w := by
  simp [mat3Eval, Fin.sum_univ_three]; ring

private lemma mat3Eval_smul_left (M : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) (u w : Fin 3 → ℂ) :
    mat3Eval M (fun i ↦ c * u i) w = c * mat3Eval M u w := by
  simp [mat3Eval, Fin.sum_univ_three]; ring

private lemma mat3Eval_add_right (M : Matrix (Fin 3) (Fin 3) ℂ) (u w1 w2 : Fin 3 → ℂ) :
    mat3Eval M u (fun i ↦ w1 i + w2 i) = mat3Eval M u w1 + mat3Eval M u w2 := by
  simp [mat3Eval, Fin.sum_univ_three]; ring

private lemma mat3Eval_sub_right (M : Matrix (Fin 3) (Fin 3) ℂ) (u w1 w2 : Fin 3 → ℂ) :
    mat3Eval M u (fun i ↦ w1 i - w2 i) = mat3Eval M u w1 - mat3Eval M u w2 := by
  simp [mat3Eval, Fin.sum_univ_three]; ring

private lemma mat3Eval_smul_right (M : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) (u w : Fin 3 → ℂ) :
    mat3Eval M u (fun i ↦ c * w i) = c * mat3Eval M u w := by
  simp [mat3Eval, Fin.sum_univ_three]; ring

private lemma branchB1_open_mem (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hdetM : M.det ≠ 0)
    (hsw2 : (M 2 0 * (M 1 2 - M 2 1) + M 2 1 * -(M 0 2 - M 2 0) +
      M 2 2 * (M 0 1 - M 1 0)) ≠ 0)
    (hq : mat3Eval M ![M 1 2 - M 2 1, -(M 0 2 - M 2 0), M 0 1 - M 1 0]
      ![M 1 2 - M 2 1, -(M 0 2 - M 2 0), M 0 1 - M 1 0] ≠ 0)
    (hg11 : 2 * mat3Eval M
      ![M 2 0 * (M 1 2 - M 2 1) + M 2 1 * -(M 0 2 - M 2 0) + M 2 2 * (M 0 1 - M 1 0), 0,
        -(M 0 0 * (M 1 2 - M 2 1) + M 0 1 * -(M 0 2 - M 2 0) + M 0 2 * (M 0 1 - M 1 0))]
      ![M 2 0 * (M 1 2 - M 2 1) + M 2 1 * -(M 0 2 - M 2 0) + M 2 2 * (M 0 1 - M 1 0), 0,
        -(M 0 0 * (M 1 2 - M 2 1) + M 0 1 * -(M 0 2 - M 2 0) + M 0 2 * (M 0 1 - M 1 0))] ≠ 0)
    (hdetG :
      let w2 : Fin 3 → ℂ := ![M 1 2 - M 2 1, -(M 0 2 - M 2 0), M 0 1 - M 1 0]
      let sw0 := M 0 0 * w2 0 + M 0 1 * w2 1 + M 0 2 * w2 2
      let sw1 := M 1 0 * w2 0 + M 1 1 * w2 1 + M 1 2 * w2 2
      let sw2 := M 2 0 * w2 0 + M 2 1 * w2 1 + M 2 2 * w2 2
      let v1 : Fin 3 → ℂ := ![sw2, 0, -sw0]
      let v2' : Fin 3 → ℂ := ![0, sw2, -sw1]
      let g11 := 2 * mat3Eval M v1 v1
      let g12 := mat3Eval M v1 v2' + mat3Eval M v2' v1
      let g22 := 2 * mat3Eval M v2' v2'
      g11 * g22 - g12 ^ 2 ≠ 0) :
    UpperTriNovikov 0 0 (M 0 0) 0 (M 0 1) 0 (M 1 0) 0 (M 1 1)
      (M 0 2) (M 2 0) (M 1 2) (M 2 1) (M 2 2) ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) := by
  let w2 : Fin 3 → ℂ := ![M 1 2 - M 2 1, -(M 0 2 - M 2 0), M 0 1 - M 1 0]
  let sw0 := M 0 0 * w2 0 + M 0 1 * w2 1 + M 0 2 * w2 2
  let sw1 := M 1 0 * w2 0 + M 1 1 * w2 1 + M 1 2 * w2 2
  let sw2 := M 2 0 * w2 0 + M 2 1 * w2 1 + M 2 2 * w2 2
  let q_val := mat3Eval M w2 w2
  let v1 : Fin 3 → ℂ := ![sw2, 0, -sw0]
  let v2' : Fin 3 → ℂ := ![0, sw2, -sw1]
  let g11 := 2 * mat3Eval M v1 v1
  let g12 := mat3Eval M v1 v2' + mat3Eval M v2' v1
  let g22 := 2 * mat3Eval M v2' v2'
  let detG := g11 * g22 - g12 ^ 2
  have hdetG' : detG ≠ 0 := hdetG
  obtain ⟨r_hyp, hr_sq⟩ := IsAlgClosed.exists_pow_nat_eq (-detG⁻¹) (by omega : 0 < 2)
  have hr_ne : r_hyp ≠ 0 := fun hz ↦ by
    rw [hz] at hr_sq
    have hneg : -detG⁻¹ = 0 := by linear_combination -hr_sq
    exact inv_ne_zero hdetG' (neg_eq_zero.mp hneg)
  let v2'' : Fin 3 → ℂ := fun i ↦ g11 * v2' i - g12 * v1 i
  let u1 : Fin 3 → ℂ := fun i ↦ v1 i + r_hyp * v2'' i
  let u3 : Fin 3 → ℂ := fun i ↦ v1 i - r_hyp * v2'' i
  let s : ℂ := g11
  let a : ℂ := (mat3Eval M u1 u3 - mat3Eval M u3 u1) / 2
  let P3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![u1, w2, u3]
  have hdetP3_eq : P3.det = 2 * r_hyp * g11 * sw2 * q_val := by
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![1 - r_hyp * g12, 0, r_hyp * g11], ![0, 1, 0],
        ![1 + r_hyp * g12, 0, -r_hyp * g11]]
    let Q3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![v1, w2, v2']
    have hP3_mul : P3 = B * Q3 := by
      ext i j
      rw [Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp [P3, B, Q3, u1, u3, v2'', Fin.sum_univ_three] <;> ring
    have hdetB : B.det = -2 * r_hyp * g11 := by
      rw [Matrix.det_fin_three]; simp [B]; ring
    have hdetQ3 : Q3.det = -sw2 * q_val := by
      rw [Matrix.det_fin_three]
      dsimp [Q3, v1, v2', sw0, sw1, sw2, q_val, mat3Eval, w2]
      simp [Fin.sum_univ_three]; ring
    rw [hP3_mul, Matrix.det_mul, hdetB, hdetQ3]
    ring
  have hdetP3 : P3.det ≠ 0 := by
    rw [hdetP3_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr_ne) hg11) hsw2) hq
  have hw2_v1_1 : mat3Eval M w2 v1 = 0 := by
    dsimp [mat3Eval, w2, v1, sw0, sw2]; simp [Fin.sum_univ_three]; ring
  have hw2_v1_2 : mat3Eval M v1 w2 = 0 := by
    dsimp [mat3Eval, w2, v1, sw0, sw2]; simp [Fin.sum_univ_three]; ring
  have hw2_v2'_1 : mat3Eval M w2 v2' = 0 := by
    dsimp [mat3Eval, w2, v2', sw1, sw2]; simp [Fin.sum_univ_three]; ring
  have hw2_v2'_2 : mat3Eval M v2' w2 = 0 := by
    dsimp [mat3Eval, w2, v2', sw1, sw2]; simp [Fin.sum_univ_three]; ring
  have hv2''_w2 : mat3Eval M v2'' w2 = 0 := by
    dsimp [v2'']; rw [mat3Eval_sub_left, mat3Eval_smul_left, mat3Eval_smul_left,
      hw2_v2'_2, hw2_v1_2]; ring
  have hw2_v2'' : mat3Eval M w2 v2'' = 0 := by
    dsimp [v2'']; rw [mat3Eval_sub_right, mat3Eval_smul_right, mat3Eval_smul_right,
      hw2_v2'_1, hw2_v1_1]; ring
  have hu1_w2 : mat3Eval M u1 w2 = 0 := by
    dsimp [u1]; rw [mat3Eval_add_left, mat3Eval_smul_left, hw2_v1_2, hv2''_w2]; ring
  have hw2_u1 : mat3Eval M w2 u1 = 0 := by
    dsimp [u1]; rw [mat3Eval_add_right, mat3Eval_smul_right, hw2_v1_1, hw2_v2'']; ring
  have hu3_w2 : mat3Eval M u3 w2 = 0 := by
    dsimp [u3]; rw [mat3Eval_sub_left, mat3Eval_smul_left, hw2_v1_2, hv2''_w2]; ring
  have hw2_u3 : mat3Eval M w2 u3 = 0 := by
    dsimp [u3]; rw [mat3Eval_sub_right, mat3Eval_smul_right, hw2_v1_1, hw2_v2'']; ring
  have h12_orth : mat3Eval M v1 v2'' + mat3Eval M v2'' v1 = 0 := by
    dsimp [v2'']
    simp only [mat3Eval_sub_left, mat3Eval_smul_left, mat3Eval_sub_right, mat3Eval_smul_right]
    dsimp [g11, g12]; ring
  have h22_val : 2 * mat3Eval M v2'' v2'' = g11 * detG := by
    dsimp [v2'']
    simp only [mat3Eval_sub_left, mat3Eval_smul_left, mat3Eval_sub_right, mat3Eval_smul_right]
    dsimp [detG, g11, g12, g22]; ring
  have hu1_u1 : mat3Eval M u1 u1 = 0 := by
    have hsum : 2 * mat3Eval M u1 u1 =
        2 * mat3Eval M v1 v1 + 2 * r_hyp * (mat3Eval M v1 v2'' + mat3Eval M v2'' v1) +
          r_hyp ^ 2 * (2 * mat3Eval M v2'' v2'') := by
      dsimp [u1]
      simp only [mat3Eval_add_left, mat3Eval_smul_left, mat3Eval_add_right, mat3Eval_smul_right]
      ring
    rw [h12_orth, h22_val, hr_sq] at hsum
    have hzero : 2 * mat3Eval M u1 u1 = 0 := by
      rw [hsum]; dsimp [g11]; field_simp [hdetG']; ring
    exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  have hu3_u3 : mat3Eval M u3 u3 = 0 := by
    have hsum : 2 * mat3Eval M u3 u3 =
        2 * mat3Eval M v1 v1 - 2 * r_hyp * (mat3Eval M v1 v2'' + mat3Eval M v2'' v1) +
          r_hyp ^ 2 * (2 * mat3Eval M v2'' v2'') := by
      dsimp [u3]
      simp only [mat3Eval_sub_left, mat3Eval_smul_left, mat3Eval_sub_right, mat3Eval_smul_right]
      ring
    rw [h12_orth, h22_val, hr_sq] at hsum
    have hzero : 2 * mat3Eval M u3 u3 = 0 := by
      rw [hsum]; dsimp [g11]; field_simp [hdetG']; ring
    exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  have hu1_u3_sum : mat3Eval M u1 u3 + mat3Eval M u3 u1 = 2 * s := by
    have hsum : mat3Eval M u1 u3 + mat3Eval M u3 u1 =
        2 * mat3Eval M v1 v1 - r_hyp ^ 2 * (2 * mat3Eval M v2'' v2'') := by
      dsimp [u1, u3]
      simp only [mat3Eval_add_left, mat3Eval_sub_left, mat3Eval_smul_left,
        mat3Eval_add_right, mat3Eval_sub_right, mat3Eval_smul_right]
      ring
    rw [h22_val, hr_sq] at hsum
    rw [hsum]; dsimp [s, g11]; field_simp [hdetG']; ring
  have hu1_u3 : mat3Eval M u1 u3 = s + a := by
    dsimp [a]; linear_combination hu1_u3_sum / 2
  have hu3_u1 : mat3Eval M u3 u1 = s - a := by
    dsimp [a]; linear_combination hu1_u3_sum / 2
  have hN3_det : -(q_val * (s + a) * (s - a)) ≠ 0 := by
    let N3 : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![0, 0, s + a], ![0, q_val, 0], ![s - a, 0, 0]]
    have hN3_eq : N3 = P3 * M * P3.transpose := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hid (x y : Fin 3 → ℂ) :
          ∑ k : Fin 3, (∑ l : Fin 3, x l * M l k) * y k = mat3Eval M x y := by
        simp [mat3Eval, Fin.sum_univ_three]; ring
      fin_cases i <;> fin_cases j <;> dsimp [N3, P3]
      all_goals rw [hid]
      · exact hu1_u1.symm
      · exact hu1_w2.symm
      · exact hu1_u3.symm
      · exact hw2_u1.symm
      · exact hw2_u3.symm
      · exact hu3_u1.symm
      · exact hu3_w2.symm
      · exact hu3_u3.symm
    have hdetN3 : N3.det = -(q_val * (s + a) * (s - a)) := by
      have h00 : N3 0 0 = 0 := rfl; have h01 : N3 0 1 = 0 := rfl
      have h02 : N3 0 2 = s + a := rfl; have h10 : N3 1 0 = 0 := rfl
      have h11 : N3 1 1 = q_val := rfl; have h12 : N3 1 2 = 0 := rfl
      have h20 : N3 2 0 = s - a := rfl; have h21 : N3 2 1 = 0 := rfl
      have h22 : N3 2 2 = 0 := rfl
      rw [Matrix.det_fin_three]
      simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22]
      ring
    rw [← hdetN3, hN3_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hdetP3 hdetM) hdetP3
  have hsa : s - a ≠ 0 := fun hz ↦ hN3_det (by rw [hz]; ring)
  let c := UpperTriNovikov 0 0 (M 0 0) 0 (M 0 1) 0 (M 1 0) 0 (M 1 1)
    (M 0 2) (M 2 0) (M 1 2) (M 2 1) (M 2 2)
  let target := UpperTriNovikov 0 0 0 0 0 0 0 0 q_val (s + a) (s - a) 0 0 0
  let P4 : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![u1 0, u1 1, u1 2, 0], ![w2 0, w2 1, w2 2, 0],
      ![u3 0, u3 1, u3 2, 0], ![0, 0, 0, 1]]
  have hdetP4 : P4.det ≠ 0 := by
    have heq : P4.det = P3.det := by
      rw [Matrix.det_fin_four, Matrix.det_fin_three]
      simp [P4, P3]; ring
    rw [heq]; exact hdetP3
  have hiso : Isomorphic c target := by
    refine isomorphic_of_rows_mul hdetP4 fun i j ↦ ?_
    have hmul_c (x y : Fin 4 → ℂ) :
        c.toBilinMap x y = ![0, 0, 0, mat3Eval M ![x 0, x 1, x 2] ![y 0, y 1, y 2]] := by
      ext k
      rw [AlgStruct.toBilinMap_apply]
      simp only [Fin.sum_univ_four, c, UpperTriNovikov_apply, mat3Eval, Fin.sum_univ_three]
      fin_cases k <;> simp; ring
    have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    have hrow0 : ![P4 0 0, P4 0 1, P4 0 2] = u1 := by ext k; fin_cases k <;> rfl
    have hrow1 : ![P4 1 0, P4 1 1, P4 1 2] = w2 := by ext k; fin_cases k <;> rfl
    have hrow2 : ![P4 2 0, P4 2 1, P4 2 2] = u3 := by ext k; fin_cases k <;> rfl
    have hrow3 : ![P4 3 0, P4 3 1, P4 3 2] = 0 := by ext k; fin_cases k <;> rfl
    have h0m (x : Fin 3 → ℂ) : mat3Eval M 0 x = 0 := by simp [mat3Eval]
    have hm0 (x : Fin 3 → ℂ) : mat3Eval M x 0 = 0 := by simp [mat3Eval]
    have hLHS :
        c.toBilinMap (P4 i) (P4 j) =
          if i = 0 ∧ j = 2 then ![0, 0, 0, s + a]
          else if i = 1 ∧ j = 1 then ![0, 0, 0, q_val]
          else if i = 2 ∧ j = 0 then ![0, 0, 0, s - a]
          else 0 := by
      rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        (rw [hmul_c]; simp only [hrow0, hrow1, hrow2, hrow3, h0m, hm0, hu1_u1, hu1_w2, hu1_u3,
          hw2_u1, hw2_u3, hu3_u1, hu3_w2, hu3_u3]; ext k; fin_cases k <;> rfl)
    have hRHS :
        ∑ k, target (i, j, k) • P4 k =
          if i = 0 ∧ j = 2 then ![0, 0, 0, s + a]
          else if i = 1 ∧ j = 1 then ![0, 0, 0, q_val]
          else if i = 2 ∧ j = 0 then ![0, 0, 0, s - a]
          else 0 := by
      rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        (rw [Fin.sum_univ_four]; ext k; fin_cases k <;>
          simp [P4, target, UpperTriNovikov_apply])
    rw [hLHS, hRHS]
  exact mem_zariskiClosure_orbitUnion_of_isomorphic hiso
    (branchB1_norm_degen_N4_22 hg11 hq hsa)

private noncomputable def familyB1Poly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial (Fin 9) ℂ :=
  mkAlgStruct (MvPolynomial (Fin 9) ℂ) 4
    [(0, 0, 3, MvPolynomial.X 0), (0, 1, 3, MvPolynomial.X 1), (0, 2, 3, MvPolynomial.X 2),
      (1, 0, 3, MvPolynomial.X 3), (1, 1, 3, MvPolynomial.X 4), (1, 2, 3, MvPolynomial.X 5),
      (2, 0, 3, MvPolynomial.X 6), (2, 1, 3, MvPolynomial.X 7), (2, 2, 3, MvPolynomial.X 8)]

private lemma polyFamily_familyB1Poly (x : Fin 9 → ℂ) :
    polyFamily familyB1Poly x =
      UpperTriNovikov 0 0 (x 0) 0 (x 1) 0 (x 3) 0 (x 4) (x 2) (x 6) (x 5) (x 7) (x 8) := by
  ext ⟨i, j, k⟩
  rw [polyFamily_apply, familyB1Poly, mkAlgStruct_apply, UpperTriNovikov_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- Every `2`-step `3 × 3` nilpotent Novikov algebra (`a1 = a2 = b2 = c2 = d2 = 0`) lies in
`zariskiClosure ℂ (orbitUnion N4_22 Set.univ)`. -/
theorem branchB1_mem_zariskiClosure_N4_22 (a3 b3 c3 d3 p1 p2 q1 q2 r : ℂ) :
    UpperTriNovikov 0 0 a3 0 b3 0 c3 0 d3 p1 p2 q1 q2 r ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) := by
  let x : Fin 9 → ℂ := ![a3, b3, p1, c3, d3, q1, p2, q2, r]
  have hx : UpperTriNovikov 0 0 a3 0 b3 0 c3 0 d3 p1 p2 q1 q2 r = polyFamily familyB1Poly x := by
    rw [polyFamily_familyB1Poly]; rfl
  let X0 : MvPolynomial (Fin 9) ℂ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 9) ℂ := MvPolynomial.X 1
  let X2 : MvPolynomial (Fin 9) ℂ := MvPolynomial.X 2
  let X3 : MvPolynomial (Fin 9) ℂ := MvPolynomial.X 3
  let X4 : MvPolynomial (Fin 9) ℂ := MvPolynomial.X 4
  let X5 : MvPolynomial (Fin 9) ℂ := MvPolynomial.X 5
  let X6 : MvPolynomial (Fin 9) ℂ := MvPolynomial.X 6
  let X7 : MvPolynomial (Fin 9) ℂ := MvPolynomial.X 7
  let X8 : MvPolynomial (Fin 9) ℂ := MvPolynomial.X 8
  let p_detM := X0 * (X4 * X8 - X5 * X7) - X1 * (X3 * X8 - X5 * X6) + X2 * (X3 * X7 - X4 * X6)
  let pw0 := X5 - X7
  let pw1 := -(X2 - X6)
  let pw2 := X1 - X3
  let psw0 := X0 * pw0 + X1 * pw1 + X2 * pw2
  let psw1 := X3 * pw0 + X4 * pw1 + X5 * pw2
  let psw2 := X6 * pw0 + X7 * pw1 + X8 * pw2
  let pq := pw0 * psw0 + pw1 * psw1 + pw2 * psw2
  let pm11 := psw2 * (X0 * psw2 - X2 * psw0) - psw0 * (X6 * psw2 - X8 * psw0)
  let pm12 := psw2 * (X1 * psw2 - X2 * psw1) - psw0 * (X7 * psw2 - X8 * psw1)
  let pm21 := psw2 * (X3 * psw2 - X5 * psw0) - psw1 * (X6 * psw2 - X8 * psw0)
  let pm22 := psw2 * (X4 * psw2 - X5 * psw1) - psw1 * (X7 * psw2 - X8 * psw1)
  let pg11 := 2 * pm11
  let pg12 := pm12 + pm21
  let pg22 := 2 * pm22
  let pdetG := pg11 * pg22 - pg12 ^ 2
  let δ := p_detM * psw2 * pq * pg11 * pdetG
  have hδ : δ ≠ 0 := by
    intro h0
    let y0 : Fin 9 → ℂ := ![1, 2, 0, 0, 1, 1, 0, 0, 1]
    have ha_det : MvPolynomial.eval y0 p_detM = 1 := by
      simp [p_detM, X0, X1, X2, X3, X4, X5, X6, X7, X8, y0]
    have ha_w0 : MvPolynomial.eval y0 pw0 = 1 := by simp [pw0, X5, X7, y0]
    have ha_w1 : MvPolynomial.eval y0 pw1 = 0 := by simp [pw1, X2, X6, y0]
    have ha_w2 : MvPolynomial.eval y0 pw2 = 2 := by simp [pw2, X1, X3, y0]
    have ha_sw0 : MvPolynomial.eval y0 psw0 = 1 := by
      simp [psw0, ha_w0, ha_w1, ha_w2, X0, X1, X2, y0]
    have ha_sw1 : MvPolynomial.eval y0 psw1 = 2 := by
      simp [psw1, ha_w0, ha_w1, ha_w2, X3, X4, X5, y0]
    have ha_sw2 : MvPolynomial.eval y0 psw2 = 2 := by
      simp [psw2, ha_w0, ha_w1, ha_w2, X6, X7, X8, y0]
    have ha_q : MvPolynomial.eval y0 pq = 5 := by
      simp [pq, ha_w0, ha_w1, ha_w2, ha_sw0, ha_sw1, ha_sw2]; norm_num
    have ha_m11 : MvPolynomial.eval y0 pm11 = 5 := by
      simp [pm11, ha_sw0, ha_sw2, X0, X2, X6, X8, y0]; norm_num
    have ha_m12 : MvPolynomial.eval y0 pm12 = 10 := by
      simp [pm12, ha_sw0, ha_sw1, ha_sw2, X1, X2, X7, X8, y0]; norm_num
    have ha_m21 : MvPolynomial.eval y0 pm21 = 0 := by
      simp [pm21, ha_sw0, ha_sw1, ha_sw2, X3, X5, X6, X8, y0]
    have ha_m22 : MvPolynomial.eval y0 pm22 = 4 := by
      simp [pm22, ha_sw1, ha_sw2, X4, X5, X7, X8, y0]; norm_num
    have ha_g11 : MvPolynomial.eval y0 pg11 = 10 := by simp [pg11, ha_m11]; norm_num
    have ha_detG : MvPolynomial.eval y0 pdetG = -20 := by
      simp [pdetG, pg11, pg12, pg22, ha_m11, ha_m12, ha_m21, ha_m22]; norm_num
    have hev := congrArg (MvPolynomial.eval y0) h0
    simp [δ, ha_det, ha_sw2, ha_q, ha_g11, ha_detG] at hev
  rw [hx]
  refine polyFamily_mem_zariskiClosure_of_aeval_ne_zero familyB1Poly hδ (fun y hy ↦ ?_) x
  rw [polyFamily_familyB1Poly]
  have hy_eval : MvPolynomial.eval y δ ≠ 0 := fun h ↦ hy (by simpa using h)
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![y 0, y 1, y 2], ![y 3, y 4, y 5], ![y 6, y 7, y 8]]
  let w2 : Fin 3 → ℂ := ![M 1 2 - M 2 1, -(M 0 2 - M 2 0), M 0 1 - M 1 0]
  let sw0 := M 0 0 * w2 0 + M 0 1 * w2 1 + M 0 2 * w2 2
  let sw1 := M 1 0 * w2 0 + M 1 1 * w2 1 + M 1 2 * w2 2
  let sw2 := M 2 0 * w2 0 + M 2 1 * w2 1 + M 2 2 * w2 2
  let v1 : Fin 3 → ℂ := ![sw2, 0, -sw0]
  let v2' : Fin 3 → ℂ := ![0, sw2, -sw1]
  have hev_detM : M.det = MvPolynomial.eval y p_detM := by
    rw [Matrix.det_fin_three]; simp [M, p_detM, X0, X1, X2, X3, X4, X5, X6, X7, X8]; ring
  have hev_w0 : w2 0 = MvPolynomial.eval y pw0 := by simp [w2, M, pw0, X5, X7]
  have hev_w1 : w2 1 = MvPolynomial.eval y pw1 := by simp [w2, M, pw1, X2, X6]
  have hev_w2 : w2 2 = MvPolynomial.eval y pw2 := by simp [w2, M, pw2, X1, X3]
  have hev_sw0 : sw0 = MvPolynomial.eval y psw0 := by
    simp [sw0, M, psw0, ← hev_w0, ← hev_w1, ← hev_w2, X0, X1, X2]
  have hev_sw1 : sw1 = MvPolynomial.eval y psw1 := by
    simp [sw1, M, psw1, ← hev_w0, ← hev_w1, ← hev_w2, X3, X4, X5]
  have hev_sw2 : sw2 = MvPolynomial.eval y psw2 := by
    simp [sw2, M, psw2, ← hev_w0, ← hev_w1, ← hev_w2, X6, X7, X8]
  have hev_q : mat3Eval M w2 w2 = MvPolynomial.eval y pq := by
    simp only [pq, map_add, map_mul, ← hev_w0, ← hev_w1, ← hev_w2, ← hev_sw0, ← hev_sw1, ← hev_sw2]
    dsimp [mat3Eval, sw0, sw1, sw2]; simp [Fin.sum_univ_three]; ring
  have hev_m11 : mat3Eval M v1 v1 = MvPolynomial.eval y pm11 := by
    simp only [pm11, map_sub, map_mul, MvPolynomial.eval_X, ← hev_sw0, ← hev_sw2, X0, X2, X6, X8]
    dsimp [mat3Eval, v1, M]; simp [Fin.sum_univ_three]; ring
  have hev_m12 : mat3Eval M v1 v2' = MvPolynomial.eval y pm12 := by
    simp only [pm12, map_sub, map_mul, MvPolynomial.eval_X, ← hev_sw0, ← hev_sw1, ← hev_sw2,
      X1, X2, X7, X8]
    dsimp [mat3Eval, v1, v2', M]; simp [Fin.sum_univ_three]; ring
  have hev_m21 : mat3Eval M v2' v1 = MvPolynomial.eval y pm21 := by
    simp only [pm21, map_sub, map_mul, MvPolynomial.eval_X, ← hev_sw0, ← hev_sw1, ← hev_sw2,
      X3, X5, X6, X8]
    dsimp [mat3Eval, v1, v2', M]; simp [Fin.sum_univ_three]; ring
  have hev_m22 : mat3Eval M v2' v2' = MvPolynomial.eval y pm22 := by
    simp only [pm22, map_sub, map_mul, MvPolynomial.eval_X, ← hev_sw1, ← hev_sw2, X4, X5, X7, X8]
    dsimp [mat3Eval, v2', M]; simp [Fin.sum_univ_three]; ring
  have hev_g11 : 2 * mat3Eval M v1 v1 = MvPolynomial.eval y pg11 := by
    simp [pg11, ← hev_m11]
  have hev_detG :
      (2 * mat3Eval M v1 v1) * (2 * mat3Eval M v2' v2') -
        (mat3Eval M v1 v2' + mat3Eval M v2' v1) ^ 2 = MvPolynomial.eval y pdetG := by
    simp [pdetG, pg11, pg12, pg22, ← hev_m11, ← hev_m12, ← hev_m21, ← hev_m22]
  simp only [δ, map_mul] at hy_eval
  have h1 : M.det ≠ 0 := by rw [hev_detM]; exact fun h ↦ hy_eval (by simp [h])
  have h2 : sw2 ≠ 0 := by rw [hev_sw2]; exact fun h ↦ hy_eval (by simp [h])
  have h3 : mat3Eval M w2 w2 ≠ 0 := by rw [hev_q]; exact fun h ↦ hy_eval (by simp [h])
  have h4 : 2 * mat3Eval M v1 v1 ≠ 0 := by rw [hev_g11]; exact fun h ↦ hy_eval (by simp [h])
  have h5 : (2 * mat3Eval M v1 v1) * (2 * mat3Eval M v2' v2') -
      (mat3Eval M v1 v2' + mat3Eval M v2' v1) ^ 2 ≠ 0 := by
    rw [hev_detG]; exact fun h ↦ hy_eval (by simp [h])
  exact branchB1_open_mem M h1 h2 h3 h4 h5

end BranchB1

/-! ### 2. Branch B2 Rank 2 (`2step_2×2 ⊆ Cl(N4_22)`) -/

section BranchB2Rank2

private lemma branchB2_rank2_norm_degen_N4_22 {d b : ℂ} (hdb : d ^ 2 - b ^ 2 ≠ 0) :
    UpperTriNovikov 0 d 1 b 0 (-b) 0 (-d) 1 0 0 0 0 0 ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) := by
  have hdpb : d + b ≠ 0 := fun h ↦ hdb (by linear_combination (d - b) * h)
  have hdmb : d - b ≠ 0 := fun h ↦ hdb (by linear_combination (d + b) * h)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, lam = (d + b) / (d - b) := ⟨_, rfl⟩
  obtain ⟨r_val, hr_sq⟩ :=
    IsAlgClosed.exists_pow_nat_eq ((d - b) / (2 * (d + b))) (by omega : 0 < 2)
  have hr_ne : r_val ≠ 0 := fun hz ↦ by
    have h0 : (d - b) / (2 * (d + b)) = 0 := by rw [← hr_sq, hz]; norm_num
    exact div_ne_zero hdmb (mul_ne_zero (by norm_num) hdpb) h0
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = -2 * r_val / (d - b) := ⟨_, rfl⟩
  have hu_ne : u ≠ 0 := by rw [hu]; exact div_ne_zero (mul_ne_zero (by norm_num) hr_ne) hdmb
  let M : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t ↦
    Matrix.of ![![t, -r_val * t, t / 4, 0], ![t, r_val * t, t / 4, 0],
      ![0, 0, u * t ^ 2, 0], ![0, 0, 0, t ^ 2]]
  let d_lim := UpperTriNovikov 0 d 1 b 0 (-b) 0 (-d) 1 0 0 0 0 0
  let c_curve : ℂ → AlgStruct ℂ 4 := fun t ijk ↦
    if (ijk.1 = 0 ∨ ijk.1 = 1) ∧ (ijk.2.1 = 0 ∨ ijk.2.1 = 1) ∧ ijk.2.2 = 0 then -t / (2 * r_val)
    else if (ijk.1 = 0 ∨ ijk.1 = 1) ∧ (ijk.2.1 = 0 ∨ ijk.2.1 = 1) ∧ ijk.2.2 = 1 then
      t / (2 * r_val)
    else if (ijk.1 = 0 ∨ ijk.1 = 1) ∧ ijk.2.1 = 2 ∧ ijk.2.2 = 3 then (2 - lam) * u * t
    else if ijk.1 = 2 ∧ (ijk.2.1 = 0 ∨ ijk.2.1 = 1) ∧ ijk.2.2 = 3 then lam * u * t
    else d_lim ijk
  have hdet_ev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, (M t).det ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have hdet : (M t).det = 2 * r_val * u * t ^ 6 := by
      rw [Matrix.det_fin_four]; simp [M]; ring
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr_ne) hu_ne) (pow_ne_zero 6 ht0)
  have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  refine mem_zariskiClosure_orbitUnion_of_basisMul_tendsto M (fun _ ↦ lam) hdet_ev c_curve ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t _ i j
    have hmul_N (x y : Fin 4 → ℂ) :
        (N4_22 lam).toBilinMap x y =
          ![0, x 0 * y 0, x 0 * y 1 + lam * x 1 * y 0,
            (2 - lam) * x 0 * y 2 + lam * x 1 * y 1 + lam * x 2 * y 0] := by
      ext k
      rw [AlgStruct.toBilinMap_apply]
      simp only [Fin.sum_univ_four, N4_22_apply]
      (fin_cases k <;> simp)
      all_goals ring
    have hM0 : M t 0 = ![t, -r_val * t, t / 4, 0] := by ext k; fin_cases k <;> simp [M]
    have hM1 : M t 1 = ![t, r_val * t, t / 4, 0] := by ext k; fin_cases k <;> simp [M]
    have hM2 : M t 2 = ![0, 0, u * t ^ 2, 0] := by ext k; fin_cases k <;> simp [M]
    have hM3 : M t 3 = ![0, 0, 0, t ^ 2] := by ext k; fin_cases k <;> simp [M]
    have hlam_r : lam * r_val ^ 2 = 1 / 2 := by
      rw [hlam, hr_sq]; field_simp [hdmb, hdpb]
    have hlam_p : (1 + lam) * r_val = -d * u := by
      rw [hlam, hu]; field_simp [hdmb]; ring
    have hlam_m : (1 - lam) * r_val = b * u := by
      rw [hlam, hu]; field_simp [hdmb]; ring
    have hLHS :
        (N4_22 lam).toBilinMap (M t i) (M t j) =
          if i = 0 ∧ j = 0 then ![0, t ^ 2, d * u * t ^ 2, t ^ 2]
          else if i = 0 ∧ j = 1 then ![0, t ^ 2, b * u * t ^ 2, 0]
          else if i = 1 ∧ j = 0 then ![0, t ^ 2, -b * u * t ^ 2, 0]
          else if i = 1 ∧ j = 1 then ![0, t ^ 2, -d * u * t ^ 2, t ^ 2]
          else if (i = 0 ∨ i = 1) ∧ j = 2 then ![0, 0, 0, (2 - lam) * u * t ^ 3]
          else if i = 2 ∧ (j = 0 ∨ j = 1) then ![0, 0, 0, lam * u * t ^ 3]
          else 0 := by
      (rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        (rw [hmul_N]; simp only [hM0, hM1, hM2, hM3]; ext k; fin_cases k <;>
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_zero, zero_mul, add_zero,
            zero_add, neg_zero, Matrix.cons_val, neg_neg, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Fin.reduceEq, one_ne_zero, zero_ne_one, and_self, and_true,
            and_false, or_self, or_true, or_false, Pi.zero_apply, ↓reduceIte]))
      all_goals first
        | ring1
        | linear_combination -t ^ 2 * hlam_p
        | linear_combination t ^ 2 * hlam_r
        | linear_combination t ^ 2 * hlam_m
        | linear_combination -t ^ 2 * hlam_r
        | linear_combination -t ^ 2 * hlam_m
        | linear_combination t ^ 2 * hlam_p
    have hRHS :
        ∑ k, c_curve t (i, j, k) • M t k =
          if i = 0 ∧ j = 0 then ![0, t ^ 2, d * u * t ^ 2, t ^ 2]
          else if i = 0 ∧ j = 1 then ![0, t ^ 2, b * u * t ^ 2, 0]
          else if i = 1 ∧ j = 0 then ![0, t ^ 2, -b * u * t ^ 2, 0]
          else if i = 1 ∧ j = 1 then ![0, t ^ 2, -d * u * t ^ 2, t ^ 2]
          else if (i = 0 ∨ i = 1) ∧ j = 2 then ![0, 0, 0, (2 - lam) * u * t ^ 3]
          else if i = 2 ∧ (j = 0 ∨ j = 1) then ![0, 0, 0, lam * u * t ^ 3]
          else 0 := by
      (rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        (rw [Fin.sum_univ_four]; simp only [hM0, hM1, hM2, hM3, c_curve, d_lim,
          UpperTriNovikov_apply]; ext k; fin_cases k <;>
          simp only [Fin.isValue, zero_ne_one, one_ne_zero, or_true, or_false, or_self,
            and_self, and_true, and_false, ↓reduceIte, Nat.succ_eq_add_one, Nat.reduceAdd,
            neg_mul, Matrix.smul_cons, smul_eq_mul, mul_neg, mul_zero, neg_zero,
            Matrix.smul_empty, Matrix.add_cons, Matrix.head_cons, Matrix.tail_cons, add_zero,
            zero_add, Matrix.empty_add_empty, Fin.reduceEq, one_smul, zero_smul, neg_smul,
            Matrix.neg_cons, Matrix.neg_empty, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Pi.add_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]))
      all_goals first
        | (field_simp [hr_ne]; ring1)
        | ring1
    rw [hLHS, hRHS]
  · intro i j k
    have hz_neg : Filter.Tendsto (fun t : ℂ ↦ -t / (2 * r_val)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_zero_nhdsWithin_red (continuousAt_id.neg.div_const _) (by simp)
    have hz_pos : Filter.Tendsto (fun t : ℂ ↦ t / (2 * r_val)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_zero_nhdsWithin_red (continuousAt_id.div_const _) (by simp)
    have hz_2l :
        Filter.Tendsto (fun t : ℂ ↦ (2 - lam) * u * t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_zero_nhdsWithin_red (continuousAt_const.mul continuousAt_id) (by simp)
    have hz_l : Filter.Tendsto (fun t : ℂ ↦ lam * u * t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_zero_nhdsWithin_red (continuousAt_const.mul continuousAt_id) (by simp)
    (rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
      rcases hfin k with rfl | rfl | rfl | rfl <;>
      simp only [c_curve, d_lim, UpperTriNovikov_apply, Fin.reduceEq, true_or, or_true,
        false_or, and_true, and_false, ↓reduceIte])
    all_goals first
      | exact tendsto_const_nhds
      | exact hz_neg
      | exact hz_pos
      | exact hz_2l
      | exact hz_l

private lemma branchB2_rank2_open_mem (M3 M4 : Matrix (Fin 2) (Fin 2) ℂ)
    (hbc : M3 0 1 - M3 1 0 ≠ 0)
    (hn00 : (M3 0 1 - M3 1 0) * M4 0 0 - (M4 0 1 - M4 1 0) * M3 0 0 ≠ 0)
    (hdetN4 :
      let N4 := (M3 0 1 - M3 1 0) • M4 - (M4 0 1 - M4 1 0) • M3
      N4.det ≠ 0)
    (hdetL :
      let N4 := (M3 0 1 - M3 1 0) • M4 - (M4 0 1 - M4 1 0) • M3
      let tden := M3 0 0 * N4 1 1 - (M3 0 1 + M3 1 0) * N4 0 1 + M3 1 1 * N4 0 0
      let Lmat := (2 * N4.det) • M3 - tden • N4
      Lmat.det ≠ 0)
    (hdetLS :
      let N4 := (M3 0 1 - M3 1 0) • M4 - (M4 0 1 - M4 1 0) • M3
      let tden := M3 0 0 * N4 1 1 - (M3 0 1 + M3 1 0) * N4 0 1 + M3 1 1 * N4 0 0
      let Lmat := (2 * N4.det) • M3 - tden • N4
      (Lmat + Lmat.transpose).det ≠ 0) :
    UpperTriNovikov 0 (M3 0 0) (M4 0 0) (M3 0 1) (M4 0 1) (M3 1 0) (M4 1 0)
      (M3 1 1) (M4 1 1) 0 0 0 0 0 ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) := by
  let bc := M3 0 1 - M3 1 0
  let bc4 := M4 0 1 - M4 1 0
  let α := bc4 / bc
  let M4' := M4 - α • M3
  let N4 := bc • M4 - bc4 • M3
  have hN4_eq : N4 = bc • M4' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N4, M4', α, bc, bc4] <;> field_simp [hbc]
  let x0 := M4' 0 0
  let x1 := M4' 0 1
  let x2 := M4' 1 1
  have hx10 : M4' 1 0 = x1 := by
    dsimp [M4', x1, α, bc, bc4]; field_simp [hbc]; ring
  have hx0 : x0 ≠ 0 := fun hz ↦ hn00 (by
    have h0 : N4 0 0 = bc * x0 := by rw [hN4_eq]; simp [x0]
    have h1 : N4 0 0 = (M3 0 1 - M3 1 0) * M4 0 0 - (M4 0 1 - M4 1 0) * M3 0 0 := by
      simp [N4, bc, bc4]
    rw [← h1, h0, hz, mul_zero])
  let detM4' := x0 * x2 - x1 ^ 2
  have hdetM4'_eq : M4'.det = detM4' := by
    rw [Matrix.det_fin_two, hx10]; dsimp [x0, x1, x2, detM4']; ring
  have hdetN4_eq : N4.det = bc ^ 2 * detM4' := by
    rw [hN4_eq, Matrix.det_fin_two]; simp only [Matrix.smul_apply, smul_eq_mul, hx10]
    dsimp [x0, x1, x2, detM4']; ring
  have hdetM4' : detM4' ≠ 0 := fun hz ↦ hdetN4 (by
    change N4.det = 0
    rw [hdetN4_eq, hz, mul_zero])
  obtain ⟨s0, hs0_sq⟩ := IsAlgClosed.exists_pow_nat_eq x0 (by omega : 0 < 2)
  obtain ⟨s1, hs1_sq⟩ := IsAlgClosed.exists_pow_nat_eq (detM4' / x0) (by omega : 0 < 2)
  have hs0 : s0 ≠ 0 := fun hz ↦ hx0 (by rw [← hs0_sq, hz]; norm_num)
  have hs1 : s1 ≠ 0 := fun hz ↦ div_ne_zero hdetM4' hx0 (by rw [← hs1_sq, hz]; norm_num)
  have hs1_inv : s1 ^ 2 * x0 = detM4' := by rw [hs1_sq]; exact div_mul_cancel₀ _ hx0
  let P1 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![s0⁻¹, 0], ![-(s1⁻¹ * x1 / x0), s1⁻¹]]
  have hdetP1_eq : P1.det = s0⁻¹ * s1⁻¹ := by rw [Matrix.det_fin_two]; simp [P1]
  have hdetP1 : P1.det ≠ 0 := by
    rw [hdetP1_eq]; exact mul_ne_zero (inv_ne_zero hs0) (inv_ne_zero hs1)
  have hP1M4' : P1 * M4' * P1.transpose = 1 := by
    have hfin2 (m : Fin 2) : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    ext i j
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, P1, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Matrix.one_apply,
        Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, hx10]
    · have h0 : s0 ^ 2 = M4' 0 0 := hs0_sq
      rw [← h0]; field_simp [hs0]
    · have h0 : M4' 0 0 ≠ 0 := hx0
      field_simp [h0, hs0, hs1]; ring
    · have h0 : M4' 0 0 ≠ 0 := hx0
      field_simp [h0, hs0, hs1]; ring
    · have h0 : M4' 0 0 ≠ 0 := hx0
      have h4 : s1 ^ 2 * M4' 0 0 = M4' 0 0 * M4' 1 1 - M4' 0 1 ^ 2 := hs1_inv
      dsimp [x1]; field_simp [h0, hs1]; linear_combination -M4' 0 0 * h4
  let K3 := P1 * M3 * P1.transpose
  let trK := K3 0 0 + K3 1 1
  let K3_tr := K3 - (trK / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let tden := M3 0 0 * N4 1 1 - (M3 0 1 + M3 1 0) * N4 0 1 + M3 1 1 * N4 0 0
  have htrK_eq : trK = (bc * tden) / N4.det := by
    have hK300 : x0 * K3 0 0 = M3 0 0 := by
      dsimp [K3]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, P1, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_mul, mul_zero, add_zero]
      have h0 : s0 ^ 2 = M4' 0 0 := hs0_sq
      dsimp [x0]; field_simp [hs0]; rw [← h0]
    have hK311 :
        x0 * detM4' * K3 1 1 =
          x1 ^ 2 * M3 0 0 - x0 * x1 * (M3 0 1 + M3 1 0) + x0 ^ 2 * M3 1 1 := by
      dsimp [K3]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, P1, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      have h0 : M4' 0 0 ≠ 0 := hx0
      have h4 : s1 ^ 2 * M4' 0 0 = detM4' := hs1_inv
      dsimp [x0, x1]; field_simp [h0, hs1]; rw [← h4]; ring
    have htr_prod :
        x0 * detM4' * trK = x0 * (x2 * M3 0 0 - x1 * (M3 0 1 + M3 1 0) + x0 * M3 1 1) := by
      dsimp [trK]
      linear_combination detM4' * hK300 + hK311
    have htr_det :
        detM4' * trK = x2 * M3 0 0 - x1 * (M3 0 1 + M3 1 0) + x0 * M3 1 1 :=
      mul_left_cancel₀ hx0 (by linear_combination htr_prod)
    have hn0 : N4 0 0 = bc * x0 := by rw [hN4_eq]; rfl
    have hn1 : N4 0 1 = bc * x1 := by rw [hN4_eq]; rfl
    have hn2 : N4 1 1 = bc * x2 := by rw [hN4_eq]; rfl
    have hN4_ne : N4.det ≠ 0 := hdetN4
    rw [eq_div_iff hN4_ne, hdetN4_eq]
    dsimp [tden]
    rw [hn0, hn1, hn2]
    linear_combination bc ^ 2 * htr_det
  let Lmat := (2 * N4.det) • M3 - tden • N4
  have hP1L : (2 * N4.det) • K3_tr = P1 * Lmat * P1.transpose := by
    have htr_mul : trK * N4.det = bc * tden := by
      rw [htrK_eq]; exact div_mul_cancel₀ _ hdetN4
    have hL_rew : Lmat = (2 * N4.det) • M3 - (bc * tden) • M4' := by
      dsimp [Lmat]; rw [hN4_eq, smul_smul, mul_comm tden bc]
    rw [hL_rew, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, hP1M4']
    dsimp [K3_tr, K3]
    rw [smul_sub, smul_smul,
      show (2 * N4.det) * (trK / 2) = bc * tden by linear_combination htr_mul]
  have hdet_smul2 (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : (c • A).det = c ^ 2 * A.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have h2N4 : 2 * N4.det ≠ 0 := mul_ne_zero (by norm_num) hdetN4
  have hdetK3_tr : K3_tr.det ≠ 0 := by
    intro hz
    have h0 : ((2 * N4.det) • K3_tr).det = 0 := by rw [hdet_smul2, hz, mul_zero]
    rw [hP1L, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h0
    exact mul_ne_zero (mul_ne_zero hdetP1 hdetL) hdetP1 h0
  have hP1LS : (2 * N4.det) • (K3_tr + K3_tr.transpose) =
      P1 * (Lmat + Lmat.transpose) * P1.transpose := by
    have htr_tp : ((2 * N4.det) • K3_tr).transpose = P1 * Lmat.transpose * P1.transpose := by
      rw [hP1L, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    rw [smul_add, hP1L, ← Matrix.transpose_smul, htr_tp, Matrix.mul_add, Matrix.add_mul]
  have hdetLS' : (K3_tr + K3_tr.transpose).det ≠ 0 := by
    intro hz
    have h0 : ((2 * N4.det) • (K3_tr + K3_tr.transpose)).det = 0 := by
      rw [hdet_smul2, hz, mul_zero]
    rw [hP1LS, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h0
    exact mul_ne_zero (mul_ne_zero hdetP1 hdetLS) hdetP1 h0
  let k00 := K3_tr 0 0
  let k01 := K3_tr 0 1
  let k10 := K3_tr 1 0
  have hk11 : K3_tr 1 1 = -k00 := by
    dsimp [k00, K3_tr, trK]
    simp only [Matrix.one_apply, Fin.isValue, ↓reduceIte]
    ring
  let s01 := (k01 + k10) / 2
  let b := (k01 - k10) / 2
  have hs_nz : k00 ^ 2 + s01 ^ 2 ≠ 0 := by
    have hdet_eq : (K3_tr + K3_tr.transpose).det = -4 * (k00 ^ 2 + s01 ^ 2) := by
      rw [Matrix.det_fin_two]; simp [k00, k01, k10, hk11, s01]; ring
    intro hz; apply hdetLS'; rw [hdet_eq, hz, mul_zero]
  have hdetK3_formula : K3_tr.det = -(k00 ^ 2 + s01 ^ 2) + b ^ 2 := by
    rw [Matrix.det_fin_two]
    have hk01 : K3_tr 0 1 = s01 + b := by dsimp [s01, b, k01, k10]; ring
    have hk10 : K3_tr 1 0 = s01 - b := by dsimp [s01, b, k01, k10]; ring
    rw [hk11, hk01, hk10]; dsimp [k00]; ring
  obtain ⟨d0, hd0_sq⟩ := IsAlgClosed.exists_pow_nat_eq (k00 ^ 2 + s01 ^ 2) (by omega : 0 < 2)
  let d : ℂ := if d0 + k00 = 0 then -d0 else d0
  have hd_sq : d ^ 2 = k00 ^ 2 + s01 ^ 2 := by
    by_cases h : d0 + k00 = 0 <;> simp [d, h, hd0_sq]
  have hd_ne : d ≠ 0 := fun hz ↦ hs_nz (by rw [← hd_sq, hz]; norm_num)
  have hd_add : d + k00 ≠ 0 := by
    by_cases h : d0 + k00 = 0
    · simp only [d, h, ↓reduceIte]
      intro hz
      have hk0 : k00 = 0 := by linear_combination (hz + h) / 2
      have hd0z : d0 = 0 := by linear_combination h - hk0
      exact hd_ne (by simp [d, hd0z])
    · simp [d, h]
  have hdb_ne : d ^ 2 - b ^ 2 ≠ 0 := by
    rw [hd_sq]; intro hz; apply hdetK3_tr; rw [hdetK3_formula]; linear_combination -hz
  obtain ⟨c_rot, hc_sq⟩ := IsAlgClosed.exists_pow_nat_eq ((d + k00) / (2 * d)) (by omega : 0 < 2)
  have hc_ne : c_rot ≠ 0 := fun hz ↦ by
    have h0 : (d + k00) / (2 * d) = 0 := by rw [← hc_sq, hz]; norm_num
    exact div_ne_zero hd_add (mul_ne_zero (by norm_num) hd_ne) h0
  let s_rot := s01 / (2 * d * c_rot)
  let O : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![c_rot, s_rot], ![-s_rot, c_rot]]
  have hcs_rel : 2 * d * c_rot * s_rot = s01 :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hd_ne) hc_ne)
  have hc2_rel : 2 * d * c_rot ^ 2 = d + k00 := by
    rw [hc_sq]; exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hd_ne)
  have hO_det : c_rot ^ 2 + s_rot ^ 2 = 1 := by
    have h2d_add : 2 * d * (d + k00) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hd_ne) hd_add
    apply mul_left_cancel₀ h2d_add
    have hs_sq : 4 * d ^ 2 * c_rot ^ 2 * s_rot ^ 2 = s01 ^ 2 := by
      linear_combination (2 * d * c_rot * s_rot + s01) * hcs_rel
    have hs01_sq : s01 ^ 2 = d ^ 2 - k00 ^ 2 := by linear_combination -hd_sq
    calc 2 * d * (d + k00) * (c_rot ^ 2 + s_rot ^ 2)
        = (d + k00) * (2 * d * c_rot ^ 2) + (2 * d * (d + k00)) * s_rot ^ 2 := by ring
      _ = (d + k00) ^ 2 + (2 * d * (2 * d * c_rot ^ 2)) * s_rot ^ 2 := by rw [hc2_rel]; ring
      _ = (d + k00) ^ 2 + 4 * d ^ 2 * c_rot ^ 2 * s_rot ^ 2 := by ring
      _ = (d + k00) ^ 2 + (d ^ 2 - k00 ^ 2) := by rw [hs_sq, hs01_sq]
      _ = 2 * d * (d + k00) * 1 := by ring
  have hO_orth : O * O.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [O, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hO_det
    · ring
    · ring
    · linear_combination hO_det
  have hOK3 : O * K3_tr * O.transpose = Matrix.of ![![d, b], ![-b, -d]] := by
    have hs01_sq : s01 ^ 2 = d ^ 2 - k00 ^ 2 := by linear_combination -hd_sq
    have hk01 : K3_tr 0 1 = s01 + b := by dsimp [s01, b, k01, k10]; ring
    have hk10 : K3_tr 1 0 = s01 - b := by dsimp [s01, b, k01, k10]; ring
    have hc2_s2 : d * (c_rot ^ 2 - s_rot ^ 2) = k00 := by
      have h1 : c_rot ^ 2 - s_rot ^ 2 = 2 * c_rot ^ 2 - (c_rot ^ 2 + s_rot ^ 2) := by ring
      rw [h1, hO_det]; linear_combination hc2_rel
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [O, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, hk11, hk01, hk10]
    · apply mul_left_cancel₀ hd_ne
      dsimp [k00] at hc2_s2 hs01_sq ⊢
      linear_combination k00 * hc2_s2 + s01 * hcs_rel + hs01_sq
    · apply mul_left_cancel₀ hd_ne
      dsimp [k00] at hc2_s2 ⊢
      linear_combination b * d * hO_det + s01 * hc2_s2 - k00 * hcs_rel
    · apply mul_left_cancel₀ hd_ne
      dsimp [k00] at hc2_s2 ⊢
      linear_combination -b * d * hO_det + s01 * hc2_s2 - k00 * hcs_rel
    · apply mul_left_cancel₀ hd_ne
      dsimp [k00] at hc2_s2 hs01_sq ⊢
      linear_combination -(k00 * hc2_s2 + s01 * hcs_rel + hs01_sq)
  let P := O * P1
  have hdetO : O.det = 1 := by
    rw [Matrix.det_fin_two]; simp [O]; linear_combination hO_det
  have hdetP : P.det ≠ 0 := by
    rw [Matrix.det_mul, hdetO, one_mul]; exact hdetP1
  have hPM4' : P * M4' * P.transpose = 1 := by
    calc (O * P1) * M4' * (O * P1).transpose
        = O * (P1 * M4' * P1.transpose) * O.transpose := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = O * 1 * O.transpose := by rw [hP1M4']
      _ = 1 := by rw [Matrix.mul_one, hO_orth]
  have hPM3 : P * M3 * P.transpose = Matrix.of ![![d, b], ![-b, -d]] + (trK / 2) • 1 := by
    have hK3_split : P1 * M3 * P1.transpose = K3_tr + (trK / 2) • 1 := by
      dsimp [K3_tr, K3]; rw [sub_add_cancel]
    calc (O * P1) * M3 * (O * P1).transpose
        = O * (P1 * M3 * P1.transpose) * O.transpose := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = O * (K3_tr + (trK / 2) • 1) * O.transpose := by rw [hK3_split]
      _ = O * K3_tr * O.transpose + (trK / 2) • (O * 1 * O.transpose) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = Matrix.of ![![d, b], ![-b, -d]] + (trK / 2) • 1 := by
            rw [hOK3, Matrix.mul_one, hO_orth]
  have hPM4 :
      P * M4 * P.transpose =
        1 + α • (Matrix.of ![![d, b], ![-b, -d]] + (trK / 2) • 1) := by
    have hM4_split : M4 = M4' + α • M3 := by dsimp [M4']; rw [sub_add_cancel]
    calc P * M4 * P.transpose
        = P * (M4' + α • M3) * P.transpose := by rw [hM4_split]
      _ = P * M4' * P.transpose + α • (P * M3 * P.transpose) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 + α • (Matrix.of ![![d, b], ![-b, -d]] + (trK / 2) • 1) := by rw [hPM4', hPM3]
  let c_src := UpperTriNovikov 0 (M3 0 0) (M4 0 0) (M3 0 1) (M4 0 1) (M3 1 0) (M4 1 0)
    (M3 1 1) (M4 1 1) 0 0 0 0 0
  let target := UpperTriNovikov 0 d 1 b 0 (-b) 0 (-d) 1 0 0 0 0 0
  let P4 : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![P 0 0, P 0 1, 0, 0], ![P 1 0, P 1 1, 0, 0],
      ![0, 0, 1, α], ![0, 0, trK / 2, 1 + α * (trK / 2)]]
  have hdetP4 : P4.det ≠ 0 := by
    have heq : P4.det = P.det := by
      rw [Matrix.det_fin_four, Matrix.det_fin_two]; simp [P4]
    rw [heq]; exact hdetP
  have hiso : Isomorphic c_src target := by
    refine isomorphic_of_rows_mul hdetP4 fun i j ↦ ?_
    have hmul_c (x y : Fin 4 → ℂ) :
        c_src.toBilinMap x y =
          ![0, 0,
            x 0 * M3 0 0 * y 0 + x 0 * M3 0 1 * y 1 + x 1 * M3 1 0 * y 0 + x 1 * M3 1 1 * y 1,
            x 0 * M4 0 0 * y 0 + x 0 * M4 0 1 * y 1 + x 1 * M4 1 0 * y 0 + x 1 * M4 1 1 * y 1] := by
      ext k
      rw [AlgStruct.toBilinMap_apply]
      simp only [Fin.sum_univ_four, c_src, UpperTriNovikov_apply]
      fin_cases k <;> simp <;> ring
    have hmat_eval (A : Matrix (Fin 2) (Fin 2) ℂ) (a0 b0 : Fin 2) :
        P a0 0 * A 0 0 * P b0 0 + P a0 0 * A 0 1 * P b0 1 +
          P a0 1 * A 1 0 * P b0 0 + P a0 1 * A 1 1 * P b0 1 = (P * A * P.transpose) a0 b0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hstep (a0 b0 : Fin 2) :
        c_src.toBilinMap (P4 a0.castSucc.castSucc) (P4 b0.castSucc.castSucc) =
          ∑ k, target (a0.castSucc.castSucc, b0.castSucc.castSucc, k) • P4 k := by
      have h2 := congrFun (congrFun hPM3 a0) b0
      have h3 := congrFun (congrFun hPM4 a0) b0
      have hP_row (m : Fin 2) :
          P4 m.castSucc.castSucc = ![P m 0, P m 1, 0, 0] := by
        ext k; fin_cases m <;> fin_cases k <;> rfl
      rw [hP_row a0, hP_row b0, hmul_c]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [hmat_eval M3 a0 b0, hmat_eval M4 a0 b0, h2, h3, Fin.sum_univ_four]
      fin_cases a0 <;> fin_cases b0 <;> ext k <;> fin_cases k <;>
        simp [P4, target, UpperTriNovikov_apply] <;> ring
    have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
    · exact hstep 0 0
    · exact hstep 0 1
    · rw [Fin.sum_univ_four, hmul_c]; ext k
      fin_cases k <;> simp [P4, target, UpperTriNovikov_apply]
    · rw [Fin.sum_univ_four, hmul_c]; ext k
      fin_cases k <;> simp [P4, target, UpperTriNovikov_apply]
    · exact hstep 1 0
    · exact hstep 1 1
    · rw [Fin.sum_univ_four, hmul_c]; ext k
      fin_cases k <;> simp [P4, target, UpperTriNovikov_apply]
    · rw [Fin.sum_univ_four, hmul_c]; ext k
      fin_cases k <;> simp [P4, target, UpperTriNovikov_apply]
    all_goals (rw [Fin.sum_univ_four, hmul_c]; ext k; fin_cases k <;>
      simp [P4, target, UpperTriNovikov_apply])
  exact mem_zariskiClosure_orbitUnion_of_isomorphic hiso
    (branchB2_rank2_norm_degen_N4_22 hdb_ne)

private noncomputable def familyB2R2Poly :
    (Fin 4 × Fin 4 × Fin 4) → MvPolynomial (Fin 8) ℂ :=
  mkAlgStruct (MvPolynomial (Fin 8) ℂ) 4
    [(0, 0, 2, MvPolynomial.X 0), (0, 1, 2, MvPolynomial.X 1),
      (1, 0, 2, MvPolynomial.X 2), (1, 1, 2, MvPolynomial.X 3),
      (0, 0, 3, MvPolynomial.X 4), (0, 1, 3, MvPolynomial.X 5),
      (1, 0, 3, MvPolynomial.X 6), (1, 1, 3, MvPolynomial.X 7)]

private lemma polyFamily_familyB2R2Poly (x : Fin 8 → ℂ) :
    polyFamily familyB2R2Poly x =
      UpperTriNovikov 0 (x 0) (x 4) (x 1) (x 5) (x 2) (x 6) (x 3) (x 7) 0 0 0 0 0 := by
  ext ⟨i, j, k⟩
  rw [polyFamily_apply, familyB2R2Poly, mkAlgStruct_apply, UpperTriNovikov_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- Every `2`-step `2 × 2` nilpotent Novikov algebra (`a1 = p1 = p2 = q1 = q2 = r = 0`) lies in
`zariskiClosure ℂ (orbitUnion N4_22 Set.univ)`. -/
theorem branchB2_rank2_mem_zariskiClosure_N4_22 (a2 a3 b2 b3 c2 c3 d2 d3 : ℂ) :
    UpperTriNovikov 0 a2 a3 b2 b3 c2 c3 d2 d3 0 0 0 0 0 ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) := by
  let x : Fin 8 → ℂ := ![a2, b2, c2, d2, a3, b3, c3, d3]
  have hx :
      UpperTriNovikov 0 a2 a3 b2 b3 c2 c3 d2 d3 0 0 0 0 0 = polyFamily familyB2R2Poly x := by
    rw [polyFamily_familyB2R2Poly]; rfl
  let X0 : MvPolynomial (Fin 8) ℂ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 8) ℂ := MvPolynomial.X 1
  let X2 : MvPolynomial (Fin 8) ℂ := MvPolynomial.X 2
  let X3 : MvPolynomial (Fin 8) ℂ := MvPolynomial.X 3
  let X4 : MvPolynomial (Fin 8) ℂ := MvPolynomial.X 4
  let X5 : MvPolynomial (Fin 8) ℂ := MvPolynomial.X 5
  let X6 : MvPolynomial (Fin 8) ℂ := MvPolynomial.X 6
  let X7 : MvPolynomial (Fin 8) ℂ := MvPolynomial.X 7
  let pbc := X1 - X2
  let pbc4 := X5 - X6
  let pn00 := pbc * X4 - pbc4 * X0
  let pn01 := pbc * X5 - pbc4 * X1
  let pn10 := pbc * X6 - pbc4 * X2
  let pn11 := pbc * X7 - pbc4 * X3
  let pdetN4 := pn00 * pn11 - pn01 * pn10
  let ptden := X0 * pn11 - (X1 + X2) * pn01 + X3 * pn00
  let pl00 := 2 * pdetN4 * X0 - ptden * pn00
  let pl01 := 2 * pdetN4 * X1 - ptden * pn01
  let pl10 := 2 * pdetN4 * X2 - ptden * pn10
  let pl11 := 2 * pdetN4 * X3 - ptden * pn11
  let pdetL := pl00 * pl11 - pl01 * pl10
  let pdetLS := (2 * pl00) * (2 * pl11) - (pl01 + pl10) ^ 2
  let δ := pbc * pn00 * pdetN4 * pdetL * pdetLS
  have hδ : δ ≠ 0 := by
    intro h0
    let y0 : Fin 8 → ℂ := ![1, 2, 0, 3, 2, 3, 1, 2]
    let ev := MvPolynomial.eval y0
    have ha_bc : ev pbc = 2 := by simp [ev, pbc, X1, X2, y0]
    have ha_bc4 : ev pbc4 = 2 := by simp [ev, pbc4, X5, X6, y0]; norm_num
    have ha_n00 : ev pn00 = 2 := by simp [ev, pn00, ha_bc, ha_bc4, X0, X4, y0]; norm_num
    have ha_n01 : ev pn01 = 2 := by simp [ev, pn01, ha_bc, ha_bc4, X1, X5, y0]; norm_num
    have ha_n10 : ev pn10 = 2 := by simp [ev, pn10, ha_bc, ha_bc4, X2, X6, y0]
    have ha_n11 : ev pn11 = -2 := by simp [ev, pn11, ha_bc, ha_bc4, X3, X7, y0]; norm_num
    have ha_detN4 : ev pdetN4 = -8 := by simp [ev, pdetN4, ha_n00, ha_n01, ha_n10, ha_n11]; norm_num
    have ha_tden : ev ptden = 0 := by
      simp [ev, ptden, ha_n00, ha_n01, ha_n11, X0, X1, X2, X3, y0]; norm_num
    have ha_l00 : ev pl00 = -16 := by simp [ev, pl00, ha_detN4, ha_tden, X0, y0]; norm_num
    have ha_l01 : ev pl01 = -32 := by simp [ev, pl01, ha_detN4, ha_tden, X1, y0]; norm_num
    have ha_l10 : ev pl10 = 0 := by simp [ev, pl10, ha_tden, X2, y0]
    have ha_l11 : ev pl11 = -48 := by simp [ev, pl11, ha_detN4, ha_tden, X3, y0]; norm_num
    have ha_detL : ev pdetL = 768 := by simp [ev, pdetL, ha_l00, ha_l01, ha_l10, ha_l11]; norm_num
    have ha_detLS : ev pdetLS = 2048 := by
      simp [ev, pdetLS, ha_l00, ha_l01, ha_l10, ha_l11]; norm_num
    have hev := congrArg ev h0
    simp [ev, δ, ha_bc, ha_n00, ha_detN4, ha_detL, ha_detLS] at hev
  rw [hx]
  refine polyFamily_mem_zariskiClosure_of_aeval_ne_zero familyB2R2Poly hδ (fun y hy ↦ ?_) x
  rw [polyFamily_familyB2R2Poly]
  have hy_eval : MvPolynomial.eval y δ ≠ 0 := fun h ↦ hy (by simpa using h)
  let M3 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![y 0, y 1], ![y 2, y 3]]
  let M4 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![y 4, y 5], ![y 6, y 7]]
  let N4 := (M3 0 1 - M3 1 0) • M4 - (M4 0 1 - M4 1 0) • M3
  let tden := M3 0 0 * N4 1 1 - (M3 0 1 + M3 1 0) * N4 0 1 + M3 1 1 * N4 0 0
  let Lmat := (2 * N4.det) • M3 - tden • N4
  have hev_bc : M3 0 1 - M3 1 0 = MvPolynomial.eval y pbc := by simp [M3, pbc, X1, X2]
  have hev_bc4 : M4 0 1 - M4 1 0 = MvPolynomial.eval y pbc4 := by simp [M4, pbc4, X5, X6]
  have hev_n00 : N4 0 0 = MvPolynomial.eval y pn00 := by
    simp [N4, M3, M4, pn00, pbc, pbc4, X0, X1, X2, X4, X5, X6]
  have hev_n01 : N4 0 1 = MvPolynomial.eval y pn01 := by
    simp [N4, M3, M4, pn01, pbc, pbc4, X1, X2, X5, X6]
  have hev_n10 : N4 1 0 = MvPolynomial.eval y pn10 := by
    simp [N4, M3, M4, pn10, pbc, pbc4, X1, X2, X5, X6]
  have hev_n11 : N4 1 1 = MvPolynomial.eval y pn11 := by
    simp [N4, M3, M4, pn11, pbc, pbc4, X1, X2, X3, X5, X6, X7]
  have hev_detN4 : N4.det = MvPolynomial.eval y pdetN4 := by
    rw [Matrix.det_fin_two]
    simp only [pdetN4, map_sub, map_mul, ← hev_n00, ← hev_n01, ← hev_n10, ← hev_n11]
  have hev_tden : tden = MvPolynomial.eval y ptden := by
    simp only [ptden, X0, X1, X2, X3, map_add, map_sub, map_mul, MvPolynomial.eval_X,
      ← hev_n00, ← hev_n01, ← hev_n11]
    dsimp [tden, M3]
  have hev_l00 : Lmat 0 0 = MvPolynomial.eval y pl00 := by
    simp [Lmat, M3, pl00, ← hev_detN4, ← hev_tden, ← hev_n00, X0]
  have hev_l01 : Lmat 0 1 = MvPolynomial.eval y pl01 := by
    simp [Lmat, M3, pl01, ← hev_detN4, ← hev_tden, ← hev_n01, X1]
  have hev_l10 : Lmat 1 0 = MvPolynomial.eval y pl10 := by
    simp [Lmat, M3, pl10, ← hev_detN4, ← hev_tden, ← hev_n10, X2]
  have hev_l11 : Lmat 1 1 = MvPolynomial.eval y pl11 := by
    simp [Lmat, M3, pl11, ← hev_detN4, ← hev_tden, ← hev_n11, X3]
  have hev_detL : Lmat.det = MvPolynomial.eval y pdetL := by
    rw [Matrix.det_fin_two]
    simp only [pdetL, map_sub, map_mul, ← hev_l00, ← hev_l01, ← hev_l10, ← hev_l11]
  have hev_detLS : (Lmat + Lmat.transpose).det = MvPolynomial.eval y pdetLS := by
    rw [Matrix.det_fin_two]
    simp only [pdetLS, map_sub, map_mul, map_add, map_pow, MvPolynomial.eval_ofNat,
      ← hev_l00, ← hev_l01, ← hev_l10, ← hev_l11]
    simp [two_mul]; ring
  simp only [δ, map_mul] at hy_eval
  have h1 : M3 0 1 - M3 1 0 ≠ 0 := by rw [hev_bc]; exact fun h ↦ hy_eval (by simp [h])
  have h2 : (M3 0 1 - M3 1 0) * M4 0 0 - (M4 0 1 - M4 1 0) * M3 0 0 ≠ 0 := by
    have heq : (M3 0 1 - M3 1 0) * M4 0 0 - (M4 0 1 - M4 1 0) * M3 0 0 = N4 0 0 := by
      simp [N4]
    rw [heq, hev_n00]; exact fun h ↦ hy_eval (by simp [h])
  have h3 : N4.det ≠ 0 := by rw [hev_detN4]; exact fun h ↦ hy_eval (by simp [h])
  have h4 : Lmat.det ≠ 0 := by rw [hev_detL]; exact fun h ↦ hy_eval (by simp [h])
  have h5 : (Lmat + Lmat.transpose).det ≠ 0 := by
    rw [hev_detLS]; exact fun h ↦ hy_eval (by simp [h])
  exact branchB2_rank2_open_mem M3 M4 h1 h2 h3 h4 h5

end BranchB2Rank2

/-! ### 3. Branch B2 Rank 1 and Full Classification -/

section BranchB2Rank1

private lemma branchB2_rank1_sym_mem_N4_22 {a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 : ℂ}
    (hbc : b2 = c2) (hrank : a2 * d2 = b2 ^ 2) (hne : a2 ≠ 0 ∨ d2 ≠ 0)
    (hrel : UpperTriNovikovRel 0 a2 b2 c2 d2 d3 p1 p2 q1 q2 0) :
    UpperTriNovikov 0 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 0 ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) := by
  rw [UpperTriNovikovRel_def] at hrel
  rcases hrel with ⟨_, _, _, _, _, _, heq7, heq8, heq9, heq10⟩
  simp only [zero_mul, zero_add] at heq8 heq10
  let c := UpperTriNovikov 0 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 0
  have hmul_c (u w : Fin 4 → ℂ) :
      c.toBilinMap u w =
        ![0, 0,
          a2 * u 0 * w 0 + b2 * u 0 * w 1 + c2 * u 1 * w 0 + d2 * u 1 * w 1,
          a3 * u 0 * w 0 + b3 * u 0 * w 1 + c3 * u 1 * w 0 + d3 * u 1 * w 1 +
            p1 * u 0 * w 2 + p2 * u 2 * w 0 + q1 * u 1 * w 2 + q2 * u 2 * w 1] := by
    ext k
    rw [AlgStruct.toBilinMap_apply]
    simp only [Fin.sum_univ_four, c, UpperTriNovikov_apply]
    fin_cases k <;> simp <;> ring
  have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  by_cases ha2 : a2 ≠ 0
  · let b3' := b3 - a3 * b2 / a2
    let c3' := c3 - a3 * b2 / a2
    let d3' := a3 * (b2 / a2) ^ 2 - (b3 + c3) * (b2 / a2) + d3
    let target := UpperTriNovikov 0 1 a3 0 b3' 0 c3' 0 d3' (p1 * a2) (p2 * a2) 0 0 0
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of ![![1, 0, 0, 0], ![-b2 / a2, 1, 0, 0], ![0, 0, a2, 0], ![0, 0, 0, 1]]
    have hdet : M.det ≠ 0 := by
      have hdet_val : M.det = a2 := by rw [Matrix.det_fin_four]; simp [M]
      rw [hdet_val]; exact ha2
    have hiso : Isomorphic c target := by
      refine isomorphic_of_rows_mul hdet fun i j ↦ ?_
      have h01_2 : a2 * (-b2 / a2) + b2 = 0 := by field_simp [ha2]; ring
      have h01_3 : a3 * (-b2 / a2) + b3 = b3' := by dsimp [b3']; field_simp [ha2]; ring
      have h10_2 : a2 * (-b2 / a2) + c2 = 0 := by rw [← hbc]; field_simp [ha2]; ring
      have h10_3 : a3 * (-b2 / a2) + c3 = c3' := by dsimp [c3']; field_simp [ha2]; ring
      have h11_2 :
          a2 * (-b2 / a2) * (-b2 / a2) + b2 * (-b2 / a2) + c2 * (-b2 / a2) + d2 = 0 := by
        rw [← hbc]; field_simp [ha2]; linear_combination hrank
      have h11_3 :
          a3 * (-b2 / a2) * (-b2 / a2) + b3 * (-b2 / a2) + c3 * (-b2 / a2) + d3 = d3' := by
        dsimp [d3']; ring
      have h12_3 : p1 * (-b2 / a2) * a2 + q1 * a2 = 0 := by
        rw [← hbc] at heq10; field_simp [ha2]; linear_combination heq10
      have h21_3 : p2 * a2 * (-b2 / a2) + q2 * a2 = 0 := by
        field_simp [ha2]; linear_combination heq8
      rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        (rw [Fin.sum_univ_four, hmul_c]; ext k; fin_cases k <;>
          try (simp [M, target, b3', c3', d3']; done))
      · simpa [M, target] using h01_2
      · simpa [M, target] using h01_3
      · simpa [M, target] using h10_2
      · simpa [M, target] using h10_3
      · simpa [M, target] using h11_2
      · simpa [M, target] using h11_3
      · simpa [M, target] using h12_3
      · simpa [M, target] using h21_3
    exact mem_zariskiClosure_orbitUnion_of_isomorphic hiso
      (branchFM100_mem_zariskiClosure_N4_22 1 a3 b3' c3' d3' (p1 * a2) (p2 * a2))
  · push Not at ha2
    have hd2 : d2 ≠ 0 := hne.resolve_left (not_not.mpr ha2)
    have hb2 : b2 = 0 := by
      have hb2_sq : b2 * b2 = 0 := by linear_combination -hrank + d2 * ha2
      exact mul_self_eq_zero.mp hb2_sq
    have hc2 : c2 = 0 := by rw [← hbc, hb2]
    have hp2 : p2 = 0 := by
      have h0 : d2 * p2 = 0 := by linear_combination -heq7 + q2 * hc2
      exact (mul_eq_zero.mp h0).resolve_left hd2
    have hp1 : p1 = 0 := by
      have h0 : d2 * p1 = 0 := by linear_combination -heq9 + q1 * hb2 + q2 * (hb2 - hc2)
      exact (mul_eq_zero.mp h0).resolve_left hd2
    let target := UpperTriNovikov 0 1 d3 0 c3 0 b3 0 a3 (q1 * d2) (q2 * d2) 0 0 0
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, d2, 0], ![0, 0, 0, 1]]
    have hdet : M.det ≠ 0 := by
      have hdet_val : M.det = -d2 := by rw [Matrix.det_fin_four]; simp [M]
      rw [hdet_val]; exact neg_ne_zero.mpr hd2
    have hiso : Isomorphic c target := by
      refine isomorphic_of_rows_mul hdet fun i j ↦ ?_
      rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        (rw [Fin.sum_univ_four, hmul_c]; ext k; fin_cases k <;>
          simp [M, target, ha2, hb2, hc2, hp1, hp2])
    exact mem_zariskiClosure_orbitUnion_of_isomorphic hiso
      (branchFM100_mem_zariskiClosure_N4_22 1 d3 c3 b3 a3 (q1 * d2) (q2 * d2))

private lemma branchB2_rank1_asym_open_mem_N4_20 {a3 b3 c3 d3 p1 q1 : ℂ}
    (hd3 : d3 ≠ 0) (hp1 : p1 ≠ 0) (hq1 : q1 ≠ 0) :
    UpperTriNovikov 0 0 a3 1 b3 0 c3 0 d3 p1 0 q1 (-q1) 0 ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_20 Set.univ) := by
  let x1 : ℂ := d3 / q1
  let x2 : ℂ := d3 * p1 / q1 ^ 2
  let y1 : ℂ := -c3 * x1 / q1
  let z : ℂ := b3 * x1 * x2 - q1 * y1 * x2
  let w : ℂ := d3 * x2 ^ 2
  let alpha : ℂ := (a3 * x1 ^ 2 + p1 * x1 * y1) / w
  have hx1 : x1 ≠ 0 := div_ne_zero hd3 hq1
  have hx2 : x2 ≠ 0 := div_ne_zero (mul_ne_zero hd3 hp1) (pow_ne_zero 2 hq1)
  have hw : w ≠ 0 := mul_ne_zero hd3 (pow_ne_zero 2 hx2)
  let c := UpperTriNovikov 0 0 a3 1 b3 0 c3 0 d3 p1 0 q1 (-q1) 0
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![x1, 0, y1, 0], ![0, x2, 0, 0], ![0, 0, x1 * x2, z], ![0, 0, 0, w]]
  have hdet : M.det ≠ 0 := by
    have hdet_val : M.det = x1 * x2 * (x1 * x2) * w := by
      rw [Matrix.det_fin_four]; simp [M]; ring
    rw [hdet_val]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx1 hx2) (mul_ne_zero hx1 hx2)) hw
  have hiso : Isomorphic c (N4_20 alpha) := by
    refine isomorphic_of_rows_mul hdet fun i j ↦ ?_
    have hmul_c (u v : Fin 4 → ℂ) :
        c.toBilinMap u v =
          ![0, 0, u 0 * v 1,
            a3 * u 0 * v 0 + b3 * u 0 * v 1 + c3 * u 1 * v 0 + d3 * u 1 * v 1 +
              p1 * u 0 * v 2 + q1 * u 1 * v 2 - q1 * u 2 * v 1] := by
      ext k
      rw [AlgStruct.toBilinMap_apply]
      simp only [Fin.sum_univ_four, c, UpperTriNovikov_apply]
      fin_cases k <;> simp; ring
    have h_a : a3 * x1 * x1 + p1 * x1 * y1 = alpha * w := by
      dsimp [alpha]; rw [div_mul_cancel₀ _ hw]; ring
    have h_z : b3 * x1 * x2 - q1 * y1 * x2 = z := rfl
    have h_p : p1 * x1 * (x1 * x2) = w := by dsimp [w, x1, x2]; field_simp [hq1]
    have h_y : c3 * x2 * x1 + q1 * x2 * y1 = 0 := by dsimp [y1]; field_simp [hq1]; ring
    have h_w : d3 * x2 * x2 = w := by dsimp [w]; ring
    have h_q : q1 * x2 * (x1 * x2) = w := by dsimp [w, x1]; field_simp [hq1]
    have h_qn : -(q1 * (x1 * x2) * x2) = -w := by linear_combination -h_q
    have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
      (rw [Fin.sum_univ_four, hmul_c]; ext k; fin_cases k <;>
        try (simp [M, N4_20_apply]; done))
    · simpa [M, N4_20_apply] using h_a
    · simpa [M, N4_20_apply] using h_z
    · simpa [M, N4_20_apply] using h_p
    · simpa [M, N4_20_apply] using h_y
    · simpa [M, N4_20_apply] using h_w
    · simpa [M, N4_20_apply] using h_q
    · simpa [M, N4_20_apply] using h_qn
  exact mem_zariskiClosure_orbitUnion_of_isomorphic_mem hiso
    (mem_orbitUnion_iff.mpr ⟨_, Set.mem_univ _, 1, conjAction_one _⟩)

private noncomputable def familyB2R1AsymPoly :
    (Fin 4 × Fin 4 × Fin 4) → MvPolynomial (Fin 6) ℂ :=
  mkAlgStruct (MvPolynomial (Fin 6) ℂ) 4
    [(0, 1, 2, 1), (0, 0, 3, MvPolynomial.X 0), (0, 1, 3, MvPolynomial.X 1),
      (1, 0, 3, MvPolynomial.X 2), (1, 1, 3, MvPolynomial.X 3),
      (0, 2, 3, MvPolynomial.X 4), (1, 2, 3, MvPolynomial.X 5),
      (2, 1, 3, -MvPolynomial.X 5)]

private lemma polyFamily_familyB2R1AsymPoly (x : Fin 6 → ℂ) :
    polyFamily familyB2R1AsymPoly x =
      UpperTriNovikov 0 0 (x 0) 1 (x 1) 0 (x 2) 0 (x 3) (x 4) 0 (x 5) (-x 5) 0 := by
  ext ⟨i, j, k⟩
  rw [polyFamily_apply, familyB2R1AsymPoly, mkAlgStruct_apply, UpperTriNovikov_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

private lemma branchB2_rank1_asym_mem_N4_20 (a3 b3 c3 d3 p1 q1 : ℂ) :
    UpperTriNovikov 0 0 a3 1 b3 0 c3 0 d3 p1 0 q1 (-q1) 0 ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_20 Set.univ) := by
  let δ : MvPolynomial (Fin 6) ℂ :=
    MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5
  have hδ : δ ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.aeval (fun _ : Fin 6 ↦ (1 : ℂ))) h0
    simp [δ] at hev
  let x : Fin 6 → ℂ := ![a3, b3, c3, d3, p1, q1]
  have hx :
      UpperTriNovikov 0 0 a3 1 b3 0 c3 0 d3 p1 0 q1 (-q1) 0 =
        polyFamily familyB2R1AsymPoly x := by
    rw [polyFamily_familyB2R1AsymPoly]; rfl
  rw [hx]
  refine polyFamily_mem_zariskiClosure_of_aeval_ne_zero familyB2R1AsymPoly hδ (fun y hy ↦ ?_) x
  rw [polyFamily_familyB2R1AsymPoly]
  have hy' : y 3 ≠ 0 ∧ y 4 ≠ 0 ∧ y 5 ≠ 0 := by
    simp only [δ, map_mul, MvPolynomial.aeval_X] at hy
    exact ⟨fun h ↦ hy (by simp [h]), fun h ↦ hy (by simp [h]), fun h ↦ hy (by simp [h])⟩
  exact branchB2_rank1_asym_open_mem_N4_20 hy'.1 hy'.2.1 hy'.2.2

private lemma branchB2_rank1_asym_reduce {a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 : ℂ}
    (hrank : a2 * d2 - b2 * c2 = 0) (hbc : b2 ≠ c2)
    (hc : UpperTriNovikov 0 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 0 ∈
      nilpotentNovikovVariety ℂ 4) :
    UpperTriNovikov 0 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 0 ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_20 Set.univ) := by
  obtain ⟨u, w, huw_mul, huw_det⟩ :
      ∃ u w : Fin 2 → ℂ, (∀ i j : Fin 2, !![a2, b2; c2, d2] i j = u i * w j) ∧
        u 0 * w 1 - u 1 * w 0 = b2 - c2 := by
    by_cases ha2 : a2 ≠ 0
    · have hmul_eq : a2 * d2 = b2 * c2 := sub_eq_zero.mp hrank
      have hfin2 (m : Fin 2) : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      refine ⟨![a2, c2], ![1, b2 / a2], fun i j ↦ ?_, ?_⟩
      · rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
        · change a2 = a2 * 1; ring
        · change b2 = a2 * (b2 / a2); exact (mul_div_cancel₀ _ ha2).symm
        · change c2 = c2 * 1; ring
        · change d2 = c2 * (b2 / a2); field_simp [ha2]; rw [mul_comm d2 a2, hmul_eq, mul_comm]
      · change a2 * (b2 / a2) - c2 * 1 = b2 - c2
        rw [mul_div_cancel₀ _ ha2, mul_one]
    · push Not at ha2
      by_cases hb2 : b2 ≠ 0
      · have hc2 : c2 = 0 := by
          rw [ha2, zero_mul, zero_sub, neg_eq_zero] at hrank
          exact (mul_eq_zero.mp hrank).resolve_left hb2
        refine ⟨![b2, d2], ![0, 1], fun i j ↦ ?_, by simp [hc2]⟩
        fin_cases i <;> fin_cases j <;> simp [ha2, hc2]
      · push Not at hb2
        refine ⟨![0, 1], ![c2, d2], fun i j ↦ ?_, by simp [hb2]⟩
        fin_cases i <;> fin_cases j <;> simp [ha2, hb2]
  have hu00 := huw_mul 0 0; have hu01 := huw_mul 0 1
  have hu10 := huw_mul 1 0; have hu11 := huw_mul 1 1
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    at hu00 hu01 hu10 hu11
  let Δ : ℂ := b2 - c2
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hbc
  let P : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![w 1 / Δ, -w 0 / Δ], ![-u 1 / Δ, u 0 / Δ]]
  have hdetP : P.det ≠ 0 := by
    have hdet_val : P.det = Δ⁻¹ := by
      rw [Matrix.det_fin_two]; simp [P]; field_simp [hΔ]; linear_combination huw_det
    rw [hdet_val]; exact inv_ne_zero hΔ
  let P4 : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![P 0 0, P 0 1, 0, 0], ![P 1 0, P 1 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  have hdetP4 : P4.det ≠ 0 := by
    have hdet_val : P4.det = P.det := by
      rw [Matrix.det_fin_four, Matrix.det_fin_two]; simp [P4]
    rw [hdet_val]; exact hdetP
  let a3' := P 0 0 * P 0 0 * a3 + P 0 0 * P 0 1 * b3 + P 0 1 * P 0 0 * c3 + P 0 1 * P 0 1 * d3
  let b3' := P 0 0 * P 1 0 * a3 + P 0 0 * P 1 1 * b3 + P 0 1 * P 1 0 * c3 + P 0 1 * P 1 1 * d3
  let c3' := P 1 0 * P 0 0 * a3 + P 1 0 * P 0 1 * b3 + P 1 1 * P 0 0 * c3 + P 1 1 * P 0 1 * d3
  let d3' := P 1 0 * P 1 0 * a3 + P 1 0 * P 1 1 * b3 + P 1 1 * P 1 0 * c3 + P 1 1 * P 1 1 * d3
  let p1' := P 0 0 * p1 + P 0 1 * q1
  let q1' := P 1 0 * p1 + P 1 1 * q1
  let p2' := p2 * P 0 0 + q2 * P 0 1
  let q2' := p2 * P 1 0 + q2 * P 1 1
  let c := UpperTriNovikov 0 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 0
  let d' := UpperTriNovikov 0 0 a3' 1 b3' 0 c3' 0 d3' p1' p2' q1' q2' 0
  have hiso : Isomorphic c d' := by
    refine isomorphic_of_rows_mul hdetP4 fun i j ↦ ?_
    have hmul_c (x y : Fin 4 → ℂ) :
        c.toBilinMap x y =
          ![0, 0,
            x 0 * a2 * y 0 + x 0 * b2 * y 1 + x 1 * c2 * y 0 + x 1 * d2 * y 1,
            x 0 * a3 * y 0 + x 0 * b3 * y 1 + x 1 * c3 * y 0 + x 1 * d3 * y 1 +
              x 0 * p1 * y 2 + x 2 * p2 * y 0 + x 1 * q1 * y 2 + x 2 * q2 * y 1] := by
      ext k
      rw [AlgStruct.toBilinMap_apply]
      simp only [Fin.sum_univ_four, c, UpperTriNovikov_apply]
      fin_cases k <;> simp <;> ring
    have hu_0 : P 0 0 * u 0 + P 0 1 * u 1 = 1 := by
      dsimp [P]; field_simp [hΔ]; linear_combination huw_det
    have hu_1 : P 1 0 * u 0 + P 1 1 * u 1 = 0 := by dsimp [P]; ring
    have hw_0 : P 0 0 * w 0 + P 0 1 * w 1 = 0 := by dsimp [P]; ring
    have hw_1 : P 1 0 * w 0 + P 1 1 * w 1 = 1 := by
      dsimp [P]; field_simp [hΔ]; linear_combination huw_det
    have hM3_eval (i0 j0 : Fin 2) :
        P i0 0 * a2 * P j0 0 + P i0 0 * b2 * P j0 1 +
          P i0 1 * c2 * P j0 0 + P i0 1 * d2 * P j0 1 =
          if i0 = 0 ∧ j0 = 1 then 1 else 0 := by
      have hfac :
          P i0 0 * a2 * P j0 0 + P i0 0 * b2 * P j0 1 +
            P i0 1 * c2 * P j0 0 + P i0 1 * d2 * P j0 1 =
            (P i0 0 * u 0 + P i0 1 * u 1) * (P j0 0 * w 0 + P j0 1 * w 1) := by
        rw [hu00, hu01, hu10, hu11]; ring
      rw [hfac]
      fin_cases i0 <;> fin_cases j0 <;> simp [hu_0, hu_1, hw_0, hw_1]
    have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
      (rw [Fin.sum_univ_four, hmul_c]; ext k; fin_cases k <;>
        try (simp [P4, d', p1', q1', p2', q2']; done))
    · simpa [P4, d'] using hM3_eval 0 0
    · simp [P4, d', a3']; ring
    · simpa [P4, d'] using hM3_eval 0 1
    · simp [P4, d', b3']; ring
    · simpa [P4, d'] using hM3_eval 1 0
    · simp [P4, d', c3']; ring
    · simpa [P4, d'] using hM3_eval 1 1
    · simp [P4, d', d3']; ring
  have hd'_mem : d' ∈ nilpotentNovikovVariety ℂ 4 := by
    rcases hiso with ⟨g, hg⟩; dsimp only at hg
    rw [← hg, isInvariant_nilpotentNovikovVariety]; exact hc
  obtain ⟨hd'_ls, hd'_rc, _⟩ := mem_nilpotentNovikovVariety_iff_lowerCentral.mp hd'_mem
  have hp2' : p2' = 0 := by
    have hm := congrFun (rightComm_alg_iff_basis.mp hd'_rc 0 0 1) 3
    simp only [AlgStruct.toBilinMap_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hm
    simp [Fin.sum_univ_four, d', UpperTriNovikov_apply] at hm
    exact hm.symm
  have hq2' : q2' = -q1' := by
    have hm := congrFun (isLeftSymmetric_toBilinMap_iff_basis.mp hd'_ls 0 1 1) 3
    simp only [LinearMap.mulAssociator_apply, Pi.sub_apply, AlgStruct.toBilinMap_apply,
      Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hm
    rw [Finset.sum_comm] at hm
    conv_rhs at hm => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hm
    simp [Fin.sum_univ_four, d', UpperTriNovikov_apply] at hm
    linear_combination hm
  have hd'_eq : d' = UpperTriNovikov 0 0 a3' 1 b3' 0 c3' 0 d3' p1' 0 q1' (-q1') 0 := by
    dsimp [d']; rw [hp2', hq2']
  rw [hd'_eq] at hiso
  exact mem_zariskiClosure_orbitUnion_of_isomorphic hiso
    (branchB2_rank1_asym_mem_N4_20 a3' b3' c3' d3' p1' q1')

end BranchB2Rank1

/-- Every 4-dimensional complex nilpotent Novikov algebra lies in the union of the Zariski orbit
closures of `N4_20` and `N4_22`. -/
theorem nilpotentNovikovVariety_subset_closure :
    nilpotentNovikovVariety ℂ 4 ⊆
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_20 Set.univ) ∪
        MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) := by
  intro c hc
  obtain ⟨a1, a2, a3, b2, b3, c2, c3, d2, d3, p1, p2, q1, q2, r, hc_orb, hrel⟩ :=
    exists_upperTriNovikov_of_mem_nilpotentNovikovVariety hc
  let d := UpperTriNovikov a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r
  have hiso : Isomorphic c d := (isomorphic_iff.mpr (mem_orbit_iff.mp hc_orb)).symm
  have hd_mem : d ∈ nilpotentNovikovVariety ℂ 4 := by
    rcases hiso with ⟨g, hg⟩; dsimp only at hg
    rw [← hg, isInvariant_nilpotentNovikovVariety]; exact hc
  suffices hmem :
      d ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion N4_20 Set.univ) ∨
        d ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) by
    rcases hmem with h20 | h22
    · exact Or.inl (mem_zariskiClosure_orbitUnion_of_isomorphic hiso h20)
    · exact Or.inr (mem_zariskiClosure_orbitUnion_of_isomorphic hiso h22)
  by_cases ha1 : a1 ≠ 0
  · by_cases hr : r = 0
    · subst hr; exact Or.inr (branchA1_mem_zariskiClosure_N4_22 ha1 hrel)
    · exact Or.inl (branchA2_mem_zariskiClosure_N4_20 ha1 hr hrel)
  · push Not at ha1; subst ha1
    by_cases hr : r = 0
    · subst hr
      by_cases hM3z : a2 = 0 ∧ b2 = 0 ∧ c2 = 0 ∧ d2 = 0
      · rcases hM3z with ⟨rfl, rfl, rfl, rfl⟩
        exact Or.inr (branchB1_mem_zariskiClosure_N4_22 a3 b3 c3 d3 p1 p2 q1 q2 0)
      · by_cases hdet : a2 * d2 - b2 * c2 ≠ 0
        · rw [UpperTriNovikovRel_def] at hrel
          rcases hrel with ⟨_, _, _, _, _, _, heq7, heq8, heq9, heq10⟩
          simp only [zero_mul, zero_add] at heq8 heq10
          have hq2 : q2 = 0 := by
            have h0 : (a2 * d2 - b2 * c2) * q2 = 0 := by
              linear_combination d2 * heq8 - b2 * heq7
            exact (mul_eq_zero.mp h0).resolve_left hdet
          have hp2 : p2 = 0 := by
            have h0 : (a2 * d2 - b2 * c2) * p2 = 0 := by
              linear_combination c2 * heq8 - a2 * heq7
            exact (mul_eq_zero.mp h0).resolve_left hdet
          subst hq2 hp2
          simp only [mul_zero, add_zero] at heq9 heq10
          have hq1 : q1 = 0 := by
            have h0 : (a2 * d2 - b2 * c2) * q1 = 0 := by
              linear_combination d2 * heq10 - c2 * heq9
            exact (mul_eq_zero.mp h0).resolve_left hdet
          have hp1 : p1 = 0 := by
            have h0 : (a2 * d2 - b2 * c2) * p1 = 0 := by
              linear_combination b2 * heq10 - a2 * heq9
            exact (mul_eq_zero.mp h0).resolve_left hdet
          subst hq1 hp1
          exact Or.inr (branchB2_rank2_mem_zariskiClosure_N4_22 a2 a3 b2 b3 c2 c3 d2 d3)
        · push Not at hdet
          by_cases hbc : b2 = c2
          · have hne : a2 ≠ 0 ∨ d2 ≠ 0 := by
              by_contra hcon; push Not at hcon
              have hb2z : b2 = 0 := by
                rw [hcon.1, hcon.2, zero_mul, zero_sub, neg_eq_zero, ← hbc] at hdet
                exact mul_self_eq_zero.mp hdet
              have hc2z : c2 = 0 := by rw [← hbc, hb2z]
              exact hM3z ⟨hcon.1, hb2z, hc2z, hcon.2⟩
            have hrank : a2 * d2 = b2 ^ 2 := by rw [← hbc] at hdet; linear_combination hdet
            exact Or.inr (branchB2_rank1_sym_mem_N4_22 hbc hrank hne hrel)
          · exact Or.inl (branchB2_rank1_asym_reduce hdet hbc hd_mem)
    · rw [UpperTriNovikovRel_def] at hrel
      rcases hrel with ⟨_, hb2m, hc2m, hd2m, hq1m, _, _, _, _, _⟩
      have hb2 : b2 = 0 := (mul_eq_zero.mp hb2m).resolve_right hr
      have hc2 : c2 = 0 := (mul_eq_zero.mp hc2m).resolve_right hr
      have hd2 : d2 = 0 := (mul_eq_zero.mp hd2m).resolve_right hr
      have ha2 : a2 = 0 := by
        simp only [zero_mul, zero_add] at hq1m; exact (mul_eq_zero.mp hq1m).resolve_right hr
      subst ha2 hb2 hc2 hd2
      exact Or.inr (branchB1_mem_zariskiClosure_N4_22 a3 b3 c3 d3 p1 p2 q1 q2 r)

end

end Papers.arxiv_2106_00336
