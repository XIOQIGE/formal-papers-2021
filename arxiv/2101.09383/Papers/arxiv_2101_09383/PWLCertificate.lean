module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James T. Campbell, Alexandra Deane, and Anthony Quas, "The Lightning Model", arXiv:2101.09383,
https://arxiv.org/abs/2101.09383. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_09383.PWLMajorant

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 20-Knot PWL Super-Eigenfunction Certificate and Renewal Decay (`arXiv:2101.09383`)

Formalization of the 20-knot piecewise-linear (PWL) rational super-eigenfunction certificate and
the U-turn renewal exponential decay bound at $\epsilon_0 = 1481 / 10000$ with decay factor
$\theta = 997 / 1000$ under standard Lean axioms.

## Main declarations

- **Decay parameters**: `thetaQ`, `thetaQ_def`, `etaQ`, `etaQ_def`.
- **Rational super-eigenfunction vectors & inequalities**: `gQ`, `aQ`, `bQ`, `hCertQ`,
  `hCertQ_def`, `gQ_ge_10000`, `monotone_gQ`, `aQ_ge_3190`, `monotone_aQ`, `bQ_ge_2146`,
  `monotone_bQ`, `hCertQ_nonneg`, `cert_g_ineq`, `cert_a_ineq`, `cert_b_ineq`.
- **Combinatorial renewal sequences & decay theorem**: `sSeq`, `qSeq`, `sSeq_zero`, `sSeq_succ`,
  `qSeq_zero`, `qSeq_succ`, `uCount`, `noUCount`, `uCount_def`, `noUCount_zero`, `noUCount_one`,
  `noUCount_add_two`, `renewal_exponential_decay_at_eps0`.

## Source correspondence

- `Lightning_Model_revise_jtp.tex` (``):
  explicit rational super-eigenfunction certificate and exponential decay bound for survival
  integrals at $\epsilon_0 = 0.1481$.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2101_09383

/-! ### 4. Decay Parameters and Exact Rational Certificates -/

/-- Exact rational exponential decay factor $\theta = 997 / 1000$. -/
def thetaQ : ℚ := 997 / 1000

/-- Definitional unfolding lemma for `thetaQ`. -/
theorem thetaQ_def : thetaQ = 997 / 1000 := rfl

/-- Exact rational splitting fraction $\eta = 98 / 100$ between renewal and direct terms. -/
def etaQ : ℚ := 98 / 100

/-- Definitional unfolding lemma for `etaQ`. -/
theorem etaQ_def : etaQ = 98 / 100 := rfl

/-- Exact rational super-eigenfunction vector `gQ` on the 20-knot mesh. -/
def gQ : Fin 20 → ℚ :=
  ![10000, 11620, 19561, 30118, 44518, 63893, 89603, 123214, 166484, 221325,
    289692, 373375, 473844, 591412, 724698, 871797, 1021034, 1164207, 1304418, 1304418]

/-- Exact rational renewal auxiliary vector `aQ` on the 20-knot mesh. -/
def aQ : Fin 20 → ℚ :=
  ![3190, 3707, 6240, 9607, 14201, 20381, 28583, 39305, 53108, 70603,
    92412, 119108, 151159, 188665, 231187, 278116, 325730, 371410, 416147, 416147]

/-- Exact rational renewal auxiliary vector `bQ` on the 20-knot mesh. -/
def bQ : Fin 20 → ℚ :=
  ![2146, 2490, 4186, 6476, 9614, 13849, 19482, 26863, 36384, 48479,
    63593, 82140, 104473, 130703, 160595, 193808, 227915, 261053, 293718, 293718]

/-- Precomputed rational U-turn certificate vector `hCertQ = hVecQ gQ`. -/
def hCertQ : Fin 20 → ℚ := hVecQ gQ

/-- Definitional unfolding lemma for `hCertQ`. -/
theorem hCertQ_def : hCertQ = hVecQ gQ := rfl

/-- Lower bound `10000 ≤ gQ i` for all knots `i : Fin 20`. -/
theorem gQ_ge_10000 : ∀ i : Fin 20, 10000 ≤ gQ i := by decide +kernel

/-- Monotonicity of the super-eigenfunction vector `gQ`. -/
theorem monotone_gQ : Monotone gQ := Fin.monotone_iff_le_succ.mpr (by decide +kernel)

/-- Lower bound `3190 ≤ aQ i` for all knots `i : Fin 20`. -/
theorem aQ_ge_3190 : ∀ i : Fin 20, 3190 ≤ aQ i := by decide +kernel

/-- Monotonicity of `aQ`. -/
theorem monotone_aQ : Monotone aQ := Fin.monotone_iff_le_succ.mpr (by decide +kernel)

/-- Lower bound `2146 ≤ bQ i` for all knots `i : Fin 20`. -/
theorem bQ_ge_2146 : ∀ i : Fin 20, 2146 ≤ bQ i := by decide +kernel

/-- Monotonicity of `bQ`. -/
theorem monotone_bQ : Monotone bQ := Fin.monotone_iff_le_succ.mpr (by decide +kernel)

/-- Nonnegativity of `hCertQ`. -/
theorem hCertQ_nonneg : ∀ i : Fin 20, 0 ≤ hCertQ i :=
  hVecQ_nonneg (fun i ↦ by linarith [gQ_ge_10000 i])

/-- Exact rational comparison `3 * aQ ≤ etaQ * thetaQ ^ 3 * gQ`. -/
theorem cert_g_ineq : ∀ i : Fin 20, 3 * aQ i ≤ etaQ * thetaQ ^ 3 * gQ i := by decide +kernel

private def knotZ (i : Fin 20) : ℤ :=
  if i.1 = 0 then 0 else if i.1 = 19 then 30000 else 25557 - ((18 - i.1 : ℕ) : ℤ) * 1481

private def scaleL : ℤ := 101300400000

private def segMultZ (k : Fin 19) : ℤ :=
  if k.1 = 0 then 4443 else if k.1 = 18 then 380 else 1140

private def integralDotZ (loZ hiZ : ℤ) (v : Fin 20 → ℤ) : ℤ :=
  Fin.foldl 19 (fun acc k ↦ acc +
    let aZ := knotZ k.castSucc
    let bZ := knotZ k.succ
    let uZ := max aZ loZ
    let vZ := min bZ hiZ
    if uZ < vZ then
      let c1 := segMultZ k * ((vZ - aZ) ^ 2 - (uZ - aZ) ^ 2)
      let c0 := 3376680 * (vZ - uZ) - c1
      c0 * v k.castSucc + c1 * v k.succ
    else 0) 0

private def stepZ (i : Fin 20) (v : Fin 20 → ℤ) : ℤ :=
  integralDotZ 0 (min (knotZ i + 4443) 30000) v

private def cutZ (threshZ : ℤ) (i : Fin 20) (v : Fin 20 → ℤ) : ℤ :=
  let tZ := min threshZ 30000
  integralDotZ tZ (max tZ (min (knotZ i + 4443) 30000)) v

private def hVecZ (g : Fin 20 → ℤ) (k : Fin 20) : ℤ :=
  if _ : k.1 < 19 then
    let iDom : Fin 20 := ⟨if k.1 = 0 then 0 else k.1 - 1, by split_ifs <;> omega⟩
    let w0 : Fin 20 → ℤ := fun i ↦ cutZ (knotZ iDom + 4443) i g
    let w1 : Fin 20 → ℤ := fun i ↦ stepZ i w0
    stepZ k w1
  else 0

private def gZ : Fin 20 → ℤ :=
  ![10000, 11620, 19561, 30118, 44518, 63893, 89603, 123214, 166484, 221325,
    289692, 373375, 473844, 591412, 724698, 871797, 1021034, 1164207, 1304418, 1304418]

private def aZ : Fin 20 → ℤ :=
  ![3190, 3707, 6240, 9607, 14201, 20381, 28583, 39305, 53108, 70603,
    92412, 119108, 151159, 188665, 231187, 278116, 325730, 371410, 416147, 416147]

private def bZ : Fin 20 → ℤ :=
  ![2146, 2490, 4186, 6476, 9614, 13849, 19482, 26863, 36384, 48479,
    63593, 82140, 104473, 130703, 160595, 193808, 227915, 261053, 293718, 293718]

private lemma knotQ_eq_knotZ : ∀ i : Fin 20, knotQ i = (knotZ i : ℚ) / 30000 := by
  decide +kernel

private lemma segMultZ_mul :
    ∀ k : Fin 19, segMultZ k * (2 * 30000 * (knotZ k.succ - knotZ k.castSucc)) = scaleL := by
  decide +kernel

private lemma segDiff_pos : ∀ k : Fin 19, 0 < knotZ k.succ - knotZ k.castSucc := by decide +kernel

private lemma fin_foldl_add_eq_sum : ∀ (n : ℕ) (f : Fin n → ℤ) (init : ℤ),
    Fin.foldl n (fun acc k ↦ acc + f k) init = init + ∑ k : Fin n, f k
  | 0, _, init => by simp [Fin.foldl]
  | n + 1, f, init => by
    rw [Fin.foldl, fin_foldl_add_eq_sum n (fun i ↦ f i.succ) (init + f 0),
      Fin.sum_univ_succ, add_assoc]

private lemma max_div_30000 (x y : ℤ) :
    max ((x : ℚ) / 30000) ((y : ℚ) / 30000) = ((max x y : ℤ) : ℚ) / 30000 := by
  rcases le_total x y with h | h
  · rw [max_eq_right (div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)), max_eq_right h]
  · rw [max_eq_left (div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)), max_eq_left h]

private lemma min_div_30000 (x y : ℤ) :
    min ((x : ℚ) / 30000) ((y : ℚ) / 30000) = ((min x y : ℤ) : ℚ) / 30000 := by
  rcases le_total x y with h | h
  · rw [min_eq_left (div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)), min_eq_left h]
  · rw [min_eq_right (div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)), min_eq_right h]

private lemma min_knotQ_add_eps0Q (i : Fin 20) :
    min (knotQ i + eps0Q) 1 = ((min (knotZ i + 4443) 30000 : ℤ) : ℚ) / 30000 := by
  have he : eps0Q = (4443 : ℚ) / 30000 := by rw [eps0Q_def]; norm_num
  have h1 : (1 : ℚ) = ((30000 : ℤ) : ℚ) / 30000 := by norm_num
  rw [knotQ_eq_knotZ, he, ← add_div, ← Int.cast_ofNat (n := 4443), ← Int.cast_add, h1,
    min_div_30000]

private lemma sum_integralRowQ_mul (loZ hiZ : ℤ) (v : Fin 20 → ℚ) (vZ : Fin 20 → ℤ)
    (d : ℚ) (hd : d ≠ 0) (hv : ∀ i, v i = (vZ i : ℚ) / d) :
    ∑ j : Fin 20, integralRowQ ((loZ : ℚ) / 30000) ((hiZ : ℚ) / 30000) j * v j =
      (integralDotZ loZ hiZ vZ : ℚ) / (scaleL * d) := by
  have hL : (scaleL : ℚ) ≠ 0 := by norm_num [scaleL]
  have hdiv30 : ((3376680 : ℤ) : ℚ) * 30000 = (scaleL : ℚ) := by norm_num [scaleL]
  simp only [integralRowQ_def, Finset.sum_mul]
  rw [Finset.sum_comm, integralDotZ, fin_foldl_add_eq_sum, zero_add, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set aZ := knotZ k.castSucc
  set bZ := knotZ k.succ
  set uZ := max aZ loZ
  set vZ' := min bZ hiZ
  have hlt_iff : ((uZ : ℚ) / 30000 < (vZ' : ℚ) / 30000) ↔ uZ < vZ' := by
    rw [div_lt_div_iff_of_pos_right (by norm_num), Int.cast_lt]
  simp_rw [segBasisIntegralQ_def, knotQ_eq_knotZ, max_div_30000, min_div_30000]
  change (∑ j : Fin 20, (if (uZ : ℚ) / 30000 < (vZ' : ℚ) / 30000 then _ else 0) * v j) = _
  by_cases hlt : uZ < vZ'
  · rw [ite_eq_left hlt]
    simp only [ite_eq_left (hlt_iff.mpr hlt), add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hba_pos : (0 : ℚ) < (bZ : ℚ) - (aZ : ℚ) := by exact_mod_cast segDiff_pos k
    have hseg : (segMultZ k : ℚ) * (2 * 30000 * ((bZ : ℚ) - (aZ : ℚ))) = (scaleL : ℚ) := by
      exact_mod_cast segMultZ_mul k
    have hden_ne : 2 * ((bZ : ℚ) / 30000 - (aZ : ℚ) / 30000) ≠ 0 := by linarith
    have hc1 : (((vZ' : ℚ) / 30000 - (aZ : ℚ) / 30000) ^ 2 -
        ((uZ : ℚ) / 30000 - (aZ : ℚ) / 30000) ^ 2) /
        (2 * ((bZ : ℚ) / 30000 - (aZ : ℚ) / 30000)) =
        ((segMultZ k : ℚ) * (((vZ' : ℚ) - (aZ : ℚ)) ^ 2 - ((uZ : ℚ) - (aZ : ℚ)) ^ 2)) /
          (scaleL : ℚ) := by
      rw [div_eq_div_iff hden_ne hL, ← hseg]; ring
    have hc0 : ((vZ' : ℚ) / 30000 - (uZ : ℚ) / 30000) -
        (((vZ' : ℚ) / 30000 - (aZ : ℚ) / 30000) ^ 2 -
          ((uZ : ℚ) / 30000 - (aZ : ℚ) / 30000) ^ 2) /
          (2 * ((bZ : ℚ) / 30000 - (aZ : ℚ) / 30000)) =
        (((3376680 : ℤ) : ℚ) * ((vZ' : ℚ) - (uZ : ℚ)) -
          (segMultZ k : ℚ) * (((vZ' : ℚ) - (aZ : ℚ)) ^ 2 - ((uZ : ℚ) - (aZ : ℚ)) ^ 2)) /
          (scaleL : ℚ) := by
      rw [hc1, eq_div_iff hL, sub_mul, div_mul_cancel₀ _ hL, ← hdiv30]; ring
    rw [hc0, hc1, hv k.castSucc, hv k.succ]
    dsimp only [uZ, vZ']; push_cast; field_simp
  · rw [ite_eq_right hlt]
    simp [ite_eq_right (mt hlt_iff.mp hlt)]

private lemma stepQ_eq_stepZ (v : Fin 20 → ℚ) (vZ : Fin 20 → ℤ) (d : ℚ) (hd : d ≠ 0)
    (hv : ∀ i, v i = (vZ i : ℚ) / d) (i : Fin 20) :
    (T1Q *ᵥ v) i = (stepZ i vZ : ℚ) / (scaleL * d) := by
  simp only [Matrix.mulVec, dotProduct, T1Q_apply, min_knotQ_add_eps0Q]
  rw [show (0 : ℚ) = ((0 : ℤ) : ℚ) / 30000 from by norm_num]
  exact sum_integralRowQ_mul 0 (min (knotZ i + 4443) 30000) v vZ d hd hv

private lemma cutQ_eq_cutZ (threshZ : ℤ) (v : Fin 20 → ℚ) (vZ : Fin 20 → ℤ) (d : ℚ) (hd : d ≠ 0)
    (hv : ∀ i, v i = (vZ i : ℚ) / d) (i : Fin 20) :
    (cutMatQ ((threshZ : ℚ) / 30000) *ᵥ v) i = (cutZ threshZ i vZ : ℚ) / (scaleL * d) := by
  simp only [Matrix.mulVec, dotProduct, cutMatQ_apply, min_knotQ_add_eps0Q]
  have h1 : (1 : ℚ) = ((30000 : ℤ) : ℚ) / 30000 := by norm_num
  rw [h1, min_div_30000, max_div_30000]
  exact sum_integralRowQ_mul (min threshZ 30000)
    (max (min threshZ 30000) (min (knotZ i + 4443) 30000)) v vZ d hd hv

private lemma hCertQ_eq_hVecZ (k : Fin 20) :
    hCertQ k = (hVecZ gZ k : ℚ) / scaleL ^ 3 := by
  have hL : (scaleL : ℚ) ≠ 0 := by norm_num [scaleL]
  have hg_eq : ∀ i, gQ i = (gZ i : ℚ) := by decide +kernel
  have hg : ∀ i, gQ i = (gZ i : ℚ) / 1 := fun i ↦ by rw [hg_eq i, div_one]
  rw [hCertQ_def]
  by_cases hk : k.1 < 19
  · rw [hVecQ_def, dite_eq_left hk, hVecZ, dite_eq_left hk]
    dsimp only
    let iDom : Fin 20 := ⟨if k.1 = 0 then 0 else k.1 - 1, by split_ifs <;> omega⟩
    have hth : knotQ iDom + eps0Q = ((knotZ iDom + 4443 : ℤ) : ℚ) / 30000 := by
      rw [knotQ_eq_knotZ, show eps0Q = (4443 : ℚ) / 30000 from by rw [eps0Q_def]; norm_num]
      push_cast; ring
    rw [hth]
    have hw0 := fun i ↦ cutQ_eq_cutZ (knotZ iDom + 4443) gQ gZ 1 one_ne_zero hg i
    simp only [mul_one] at hw0
    have hw1 := fun i ↦ stepQ_eq_stepZ _ _ (scaleL : ℚ) hL hw0 i
    have hw2 := stepQ_eq_stepZ _ _ ((scaleL : ℚ) * (scaleL : ℚ)) (mul_ne_zero hL hL) hw1 k
    exact hw2.trans (by rw [show (scaleL : ℚ) * ((scaleL : ℚ) * (scaleL : ℚ)) = (scaleL : ℚ) ^ 3
      from by ring])
  · rw [hVecQ_def, dite_eq_right hk, hVecZ, dite_eq_right hk]; simp

private lemma cert_z_a :
    ∀ i : Fin 20,
      2 * 997 * hVecZ gZ i + 1000 * scaleL ^ 2 * stepZ i aZ +
        2000 * scaleL ^ 2 * stepZ i bZ ≤ 997 * scaleL ^ 3 * aZ i := by
  decide +kernel

private lemma cert_z_b :
    ∀ i : Fin 20,
      997 * hVecZ gZ i + 1000 * scaleL ^ 2 * stepZ i aZ +
        1000 * scaleL ^ 2 * stepZ i bZ ≤ 997 * scaleL ^ 3 * bZ i := by
  decide +kernel

private lemma stepQ_aZ (i : Fin 20) : (T1Q *ᵥ aQ) i = (stepZ i aZ : ℚ) / scaleL := by
  have ha : ∀ j, aQ j = (aZ j : ℚ) / 1 := fun j ↦ by
    have h : ∀ k, aQ k = (aZ k : ℚ) := by decide +kernel
    rw [h j, div_one]
  simpa only [mul_one] using stepQ_eq_stepZ aQ aZ 1 one_ne_zero ha i

private lemma stepQ_bZ (i : Fin 20) : (T1Q *ᵥ bQ) i = (stepZ i bZ : ℚ) / scaleL := by
  have hb : ∀ j, bQ j = (bZ j : ℚ) / 1 := fun j ↦ by
    have h : ∀ k, bQ k = (bZ k : ℚ) := by decide +kernel
    rw [h j, div_one]
  simpa only [mul_one] using stepQ_eq_stepZ bQ bZ 1 one_ne_zero hb i

/-- Super-eigenfunction certificate inequality for `aQ` and `hCertQ`. -/
theorem cert_a_ineq :
    ∀ i : Fin 20,
      2 * thetaQ * hCertQ i + (T1Q *ᵥ aQ) i + 2 * (T1Q *ᵥ bQ) i ≤ thetaQ * aQ i := by
  intro i
  have ha_eq : ∀ j, aQ j = (aZ j : ℚ) := by decide +kernel
  have hL : (0 : ℚ) < (scaleL : ℚ) := by norm_num [scaleL]
  have hden : (0 : ℚ) < 1000 * (scaleL : ℚ) ^ 3 := by positivity
  have hz : 2 * 997 * (hVecZ gZ i : ℚ) + 1000 * (scaleL : ℚ) ^ 2 * (stepZ i aZ : ℚ) +
      2000 * (scaleL : ℚ) ^ 2 * (stepZ i bZ : ℚ) ≤
      997 * (scaleL : ℚ) ^ 3 * (aZ i : ℚ) := by exact_mod_cast cert_z_a i
  rw [hCertQ_eq_hVecZ i, stepQ_aZ i, stepQ_bZ i, ha_eq i, thetaQ_def]
  rw [show 2 * (997 / 1000 : ℚ) * ((hVecZ gZ i : ℚ) / (scaleL : ℚ) ^ 3) +
      (stepZ i aZ : ℚ) / (scaleL : ℚ) + 2 * ((stepZ i bZ : ℚ) / (scaleL : ℚ)) =
      (2 * 997 * (hVecZ gZ i : ℚ) + 1000 * (scaleL : ℚ) ^ 2 * (stepZ i aZ : ℚ) +
        2000 * (scaleL : ℚ) ^ 2 * (stepZ i bZ : ℚ)) / (1000 * (scaleL : ℚ) ^ 3) from by
      field_simp; ring,
    show (997 / 1000 : ℚ) * (aZ i : ℚ) =
      (997 * (scaleL : ℚ) ^ 3 * (aZ i : ℚ)) / (1000 * (scaleL : ℚ) ^ 3) from by
      field_simp]
  exact div_le_div_of_nonneg_right hz hden.le

/-- Super-eigenfunction certificate inequality for `bQ` and `hCertQ`. -/
theorem cert_b_ineq :
    ∀ i : Fin 20,
      thetaQ * hCertQ i + (T1Q *ᵥ aQ) i + (T1Q *ᵥ bQ) i ≤ thetaQ * bQ i := by
  intro i
  have hb_eq : ∀ j, bQ j = (bZ j : ℚ) := by decide +kernel
  have hL : (0 : ℚ) < (scaleL : ℚ) := by norm_num [scaleL]
  have hden : (0 : ℚ) < 1000 * (scaleL : ℚ) ^ 3 := by positivity
  have hz : 997 * (hVecZ gZ i : ℚ) + 1000 * (scaleL : ℚ) ^ 2 * (stepZ i aZ : ℚ) +
      1000 * (scaleL : ℚ) ^ 2 * (stepZ i bZ : ℚ) ≤
      997 * (scaleL : ℚ) ^ 3 * (bZ i : ℚ) := by exact_mod_cast cert_z_b i
  rw [hCertQ_eq_hVecZ i, stepQ_aZ i, stepQ_bZ i, hb_eq i, thetaQ_def]
  rw [show (997 / 1000 : ℚ) * ((hVecZ gZ i : ℚ) / (scaleL : ℚ) ^ 3) +
      (stepZ i aZ : ℚ) / (scaleL : ℚ) + (stepZ i bZ : ℚ) / (scaleL : ℚ) =
      (997 * (hVecZ gZ i : ℚ) + 1000 * (scaleL : ℚ) ^ 2 * (stepZ i aZ : ℚ) +
        1000 * (scaleL : ℚ) ^ 2 * (stepZ i bZ : ℚ)) / (1000 * (scaleL : ℚ) ^ 3) from by
      field_simp,
    show (997 / 1000 : ℚ) * (bZ i : ℚ) =
      (997 * (scaleL : ℚ) ^ 3 * (bZ i : ℚ)) / (1000 * (scaleL : ℚ) ^ 3) from by
      field_simp]
  exact div_le_div_of_nonneg_right hz hden.le

/-! ### 5. Combinatorial Sequences and Exponential Decay Theorem -/

mutual
/-- Combinatorial sequence `sSeq r` counting simple-path configurations without a U-turn step. -/
def sSeq : ℕ → ℕ
  | 0 => 3
  | r + 1 => sSeq r + qSeq r

/-- Combinatorial sequence `qSeq r` counting configurations adjacent to a U-turn transition. -/
def qSeq : ℕ → ℕ
  | 0 => 0
  | r + 1 => 2 * sSeq r + qSeq r
end

@[simp] theorem sSeq_zero : sSeq 0 = 3 := by simp [sSeq]
@[simp] theorem sSeq_succ (r : ℕ) : sSeq (r + 1) = sSeq r + qSeq r := by simp [sSeq]
@[simp] theorem qSeq_zero : qSeq 0 = 0 := by simp [qSeq]
@[simp] theorem qSeq_succ (r : ℕ) : qSeq (r + 1) = 2 * sSeq r + qSeq r := by simp [qSeq]

/-- U-turn renewal multiplicity `uCount r = 2 * sSeq r + qSeq r`. -/
def uCount (r : ℕ) : ℕ := 2 * sSeq r + qSeq r

/-- Direct path count `noUCount n` with no U-turns of length `n`. -/
def noUCount : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => sSeq (n + 1) + qSeq (n + 1)

@[simp] theorem uCount_def (r : ℕ) : uCount r = 2 * sSeq r + qSeq r := rfl
@[simp] theorem noUCount_zero : noUCount 0 = 1 := rfl
@[simp] theorem noUCount_one : noUCount 1 = 3 := rfl
@[simp] theorem noUCount_add_two (n : ℕ) : noUCount (n + 2) = sSeq (n + 1) + qSeq (n + 1) := rfl

/-- Renewal exponential decay at $\epsilon_0 = 1481 / 10000$: any integrable sequence satisfying
the base bounds and U-turn renewal inequality decays at rate $(997 / 1000)^n$. -/
theorem renewal_exponential_decay_at_eps0 (Z : ℕ → ℝ → ℝ)
    (hZ_int : ∀ n, IntervalIntegrable (Z n) volume 0 1)
    (hZ_base : ∀ x ∈ Set.Icc (0 : ℝ) 1, Z 0 x ≤ 1 ∧ Z 1 x ≤ 3 ∧ Z 2 x ≤ 9)
    (hZ_rec : ∀ n, 3 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Z n x ≤ (noUCount n : ℝ) * ((lightningOp eps0)^[n] (fun _ ↦ 1) x) +
        ∑ r ∈ Finset.range (n - 2),
          (uCount r : ℝ) * ((lightningOp eps0)^[r] (uturnOp eps0 (Z (n - r - 3))) x)) :
    ∃ C > 0, ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, Z n x ≤ C * (997 / 1000 : ℝ) ^ n := by
  let theta : ℝ := (thetaQ : ℝ)
  let eta : ℝ := (etaQ : ℝ)
  let gR : Fin 20 → ℝ := fun i ↦ (gQ i : ℝ)
  let aR : Fin 20 → ℝ := fun i ↦ (aQ i : ℝ)
  let bR : Fin 20 → ℝ := fun i ↦ (bQ i : ℝ)
  let hR : Fin 20 → ℝ := fun i ↦ (hCertQ i : ℝ)
  let G := pwlEval gR; let A := pwlEval aR; let B := pwlEval bR; let H := pwlEval hR
  have heps : 0 ≤ eps0 := eps0_nonneg
  have htheta_pos : 0 < theta := by dsimp [theta]; rw [thetaQ_def]; norm_num
  have hG_int : IntervalIntegrable G volume 0 1 := (pwlEval_continuous _).intervalIntegrable _ _
  have hA_int : IntervalIntegrable A volume 0 1 := (pwlEval_continuous _).intervalIntegrable _ _
  have hB_int : IntervalIntegrable B volume 0 1 := (pwlEval_continuous _).intervalIntegrable _ _
  have hH_int : IntervalIntegrable H volume 0 1 := (pwlEval_continuous _).intervalIntegrable _ _
  have haR_ge : ∀ i, (3190 : ℝ) ≤ aR i := fun i ↦ by dsimp [aR]; exact_mod_cast aQ_ge_3190 i
  have hbR_ge : ∀ i, (2146 : ℝ) ≤ bR i := fun i ↦ by dsimp [bR]; exact_mod_cast bQ_ge_2146 i
  have haR_nonneg : ∀ i, 0 ≤ aR i := fun i ↦ by linarith [haR_ge i]
  have hbR_nonneg : ∀ i, 0 ≤ bR i := fun i ↦ by linarith [hbR_ge i]
  have hA_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ A t := fun t _ ↦
    pwlEval_nonneg_of_vec_nonneg haR_nonneg t
  have hB_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ B t := fun t _ ↦
    pwlEval_nonneg_of_vec_nonneg hbR_nonneg t
  have hH_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ H t := fun t _ ↦
    pwlEval_nonneg_of_vec_nonneg (fun i ↦ Rat.cast_nonneg.mpr (hCertQ_nonneg i)) t
  have hlin_comb : ∀ c₁ c₂ : ℝ, ∀ u₁ u₂ : Fin 20 → ℝ, ∀ x : ℝ,
      pwlEval (fun i ↦ c₁ * hR i + u₁ i + c₂ * u₂ i) x =
        c₁ * H x + pwlEval u₁ x + c₂ * pwlEval u₂ x := fun c₁ c₂ u₁ u₂ x ↦ by
    rw [show (fun i ↦ c₁ * hR i + u₁ i + c₂ * u₂ i) = (c₁ • hR + u₁) + c₂ • u₂ from rfl,
      pwlEval_add, pwlEval_add, pwlEval_smul, pwlEval_smul]
  have hstep_a : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      2 * theta * H x + lightningOp eps0 A x + 2 * lightningOp eps0 B x ≤ theta * A x := by
    intro x hx
    have hTA := lightningOp_pwlEval_le (fun _ _ h ↦ (Rat.cast_le (K := ℝ)).mpr (monotone_aQ h)) hx
    have hTB := lightningOp_pwlEval_le (fun _ _ h ↦ (Rat.cast_le (K := ℝ)).mpr (monotone_bQ h)) hx
    have hpwl_a := pwlEval_le_pwlEval (fun i ↦ by
      have h := (Rat.cast_le (K := ℝ)).mpr (cert_a_ineq i)
      simpa [theta, hR, aR, bR, Matrix.mulVec, dotProduct] using h) x
    rw [hlin_comb (2 * theta) 2, show pwlEval (fun i ↦ theta * aR i) x = theta * A x from
      pwlEval_smul theta aR x] at hpwl_a
    linarith
  have hstep_b : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      theta * H x + lightningOp eps0 A x + lightningOp eps0 B x ≤ theta * B x := by
    intro x hx
    have hTA := lightningOp_pwlEval_le (fun _ _ h ↦ (Rat.cast_le (K := ℝ)).mpr (monotone_aQ h)) hx
    have hTB := lightningOp_pwlEval_le (fun _ _ h ↦ (Rat.cast_le (K := ℝ)).mpr (monotone_bQ h)) hx
    have hpwl_b : pwlEval (fun i ↦ theta * hR i + (∑ j : Fin 20, (T1Q i j : ℝ) * aR j) +
        1 * (∑ j : Fin 20, (T1Q i j : ℝ) * bR j)) x ≤ pwlEval (fun i ↦ theta * bR i) x :=
      pwlEval_le_pwlEval (fun i ↦ by
        have h := (Rat.cast_le (K := ℝ)).mpr (cert_b_ineq i)
        simpa [theta, hR, aR, bR, Matrix.mulVec, dotProduct] using h) x
    rw [hlin_comb theta 1, one_mul, show pwlEval (fun i ↦ theta * bR i) x = theta * B x from
      pwlEval_smul theta bR x] at hpwl_b
    linarith
  let Φ : ℕ → ℝ → ℝ := fun r x ↦ (theta⁻¹) ^ r *
    ((sSeq r : ℝ) * (lightningOp eps0)^[r] A x + (qSeq r : ℝ) * (lightningOp eps0)^[r] B x)
  have hΦ_nonneg : ∀ r x, x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ Φ r x := fun r x hx ↦
    mul_nonneg (pow_nonneg (inv_nonneg.mpr htheta_pos.le) r) (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (lightningOp_iterate_nonneg heps hA_nonneg r x hx))
      (mul_nonneg (Nat.cast_nonneg _) (lightningOp_iterate_nonneg heps hB_nonneg r x hx)))
  have hΦ_step : ∀ r : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (uCount r : ℝ) * (theta⁻¹) ^ r * (lightningOp eps0)^[r] H x + Φ (r + 1) x ≤ Φ r x := by
    intro r x hx
    have h_a_r := lightningOp_iterate_mono heps
      (((hH_int.const_mul (2 * theta)).add (intervalIntegrable_lightningOp heps hA_int)).add
        ((intervalIntegrable_lightningOp heps hB_int).const_mul 2))
      (hA_int.const_mul theta) hstep_a r x hx
    have h_b_r := lightningOp_iterate_mono heps
      (((hH_int.const_mul theta).add (intervalIntegrable_lightningOp heps hA_int)).add
        (intervalIntegrable_lightningOp heps hB_int))
      (hB_int.const_mul theta) hstep_b r x hx
    rw [lightningOp_iterate_add heps ((hH_int.const_mul (2 * theta)).add
        (intervalIntegrable_lightningOp heps hA_int))
        ((intervalIntegrable_lightningOp heps hB_int).const_mul 2) r x hx,
      lightningOp_iterate_add heps (hH_int.const_mul (2 * theta))
        (intervalIntegrable_lightningOp heps hA_int) r x hx,
      lightningOp_iterate_smul, lightningOp_iterate_smul, lightningOp_iterate_smul] at h_a_r
    rw [lightningOp_iterate_add heps ((hH_int.const_mul theta).add
        (intervalIntegrable_lightningOp heps hA_int))
        (intervalIntegrable_lightningOp heps hB_int) r x hx,
      lightningOp_iterate_add heps (hH_int.const_mul theta)
        (intervalIntegrable_lightningOp heps hA_int) r x hx,
      lightningOp_iterate_smul, lightningOp_iterate_smul] at h_b_r
    simp only [← Function.iterate_succ_apply] at h_a_r h_b_r
    have hmul := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left h_a_r (Nat.cast_nonneg (sSeq r)))
      (mul_le_mul_of_nonneg_left h_b_r (Nat.cast_nonneg (qSeq r))))
      (pow_nonneg (inv_nonneg.mpr htheta_pos.le) (r + 1))
    have hinv : (theta⁻¹) ^ (r + 1) * theta = (theta⁻¹) ^ r := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ htheta_pos.ne', mul_one]
    have hlhs : (theta⁻¹) ^ (r + 1) *
        ((sSeq r : ℝ) * (2 * theta * (lightningOp eps0)^[r] H x +
            (lightningOp eps0)^[r + 1] A x + 2 * (lightningOp eps0)^[r + 1] B x) +
          (qSeq r : ℝ) * (theta * (lightningOp eps0)^[r] H x +
            (lightningOp eps0)^[r + 1] A x + (lightningOp eps0)^[r + 1] B x)) =
        (uCount r : ℝ) * (theta⁻¹) ^ r * (lightningOp eps0)^[r] H x + Φ (r + 1) x := by
      simp only [Φ, uCount_def, sSeq_succ, qSeq_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination (2 * (sSeq r : ℝ) + (qSeq r : ℝ)) * (lightningOp eps0)^[r] H x * hinv
    have hrhs : (theta⁻¹) ^ (r + 1) * ((sSeq r : ℝ) * (theta * (lightningOp eps0)^[r] A x) +
        (qSeq r : ℝ) * (theta * (lightningOp eps0)^[r] B x)) = Φ r x := by
      simp only [Φ]
      linear_combination
        ((sSeq r : ℝ) * (lightningOp eps0)^[r] A x + (qSeq r : ℝ) * (lightningOp eps0)^[r] B x) *
          hinv
    rw [hlhs, hrhs] at hmul; exact hmul
  have hΦ_sum_le : ∀ R : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ r ∈ Finset.range R, (uCount r : ℝ) * (theta⁻¹) ^ r * (lightningOp eps0)^[r] H x + Φ R x ≤
        3 * A x := by
    intro R; induction R with
    | zero => intro x _; simp [Φ]
    | succ R ih =>
      intro x hx; rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add (le_refl _) (hΦ_step R x hx)).trans (ih x hx)
  have h3A_le : ∀ x : ℝ, 3 * A x ≤ eta * theta ^ 3 * G x := fun x ↦ by
    have h1 := pwlEval_le_pwlEval (fun i ↦ (Rat.cast_le (K := ℝ)).mpr (cert_g_ineq i)) x
    have ha : pwlEval (fun i ↦ 3 * aR i) x = 3 * A x := pwlEval_smul 3 aR x
    have hg : pwlEval (fun i ↦ eta * theta ^ 3 * gR i) x = eta * theta ^ 3 * G x :=
      pwlEval_smul (eta * theta ^ 3) gR x
    simpa [ha, hg, eta, theta, aR, gR] using h1
  have hZ_bound : ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, Z n x ≤ theta ^ n * G x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      have hG_ge : 10000 ≤ G x := by
        have h1 := pwlEval_le_pwlEval (fun i ↦
          show (10000 : ℝ) ≤ gR i from by dsimp [gR]; exact_mod_cast gQ_ge_10000 i) x
        simpa [G] using h1
      rcases le_or_gt n 2 with hn2 | hn3
      · interval_cases n
        · exact (hZ_base x hx).1.trans (by linarith)
        · have : (3 : ℝ) ≤ theta * 10000 := by dsimp [theta]; rw [thetaQ_def]; norm_num
          exact (hZ_base x hx).2.1.trans (by nlinarith)
        · have : (9 : ℝ) ≤ theta ^ 2 * 10000 := by dsimp [theta]; rw [thetaQ_def]; norm_num
          exact (hZ_base x hx).2.2.trans (by nlinarith)
      · have hrec := hZ_rec n hn3 x hx
        have hnoU : (noUCount n : ℝ) * (lightningOp eps0)^[n] (fun _ ↦ 1) x ≤
            (1 - eta) * theta ^ n * G x := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
          have h1_le_A : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤ (1 / 2146 : ℝ) * A t := fun t _ ↦ by
            have h1 := pwlEval_le_pwlEval (fun i ↦ show (2146 : ℝ) ≤ aR i by
              linarith [haR_ge i]) t
            simp only [pwlEval_const] at h1; linarith
          have h1_le_B : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤ (1 / 2146 : ℝ) * B t := fun t _ ↦ by
            have h1 := pwlEval_le_pwlEval (fun i ↦ hbR_ge i) t
            simp only [pwlEval_const] at h1; linarith
          have hT1_le_A : (lightningOp eps0)^[m + 2] (fun _ ↦ 1) x ≤
              (1 / 2146 : ℝ) * (lightningOp eps0)^[m + 2] A x := by
            simpa [lightningOp_iterate_smul] using lightningOp_iterate_mono heps
              intervalIntegrable_const (hA_int.const_mul (1 / 2146)) h1_le_A (m + 2) x hx
          have hT1_le_B : (lightningOp eps0)^[m + 2] (fun _ ↦ 1) x ≤
              (1 / 2146 : ℝ) * (lightningOp eps0)^[m + 2] B x := by
            simpa [lightningOp_iterate_smul] using lightningOp_iterate_mono heps
              intervalIntegrable_const (hB_int.const_mul (1 / 2146)) h1_le_B (m + 2) x hx
          have hsum_step : (noUCount (m + 3) : ℝ) * (lightningOp eps0)^[m + 3] (fun _ ↦ 1) x ≤
              (1 / 2146 : ℝ) * theta ^ (m + 2) * Φ (m + 2) x := by
            have h2 := add_le_add
              (mul_le_mul_of_nonneg_left hT1_le_A (Nat.cast_nonneg (sSeq (m + 2))))
              (mul_le_mul_of_nonneg_left hT1_le_B (Nat.cast_nonneg (qSeq (m + 2))))
            have heq_phi : theta ^ (m + 2) * Φ (m + 2) x =
                (sSeq (m + 2) : ℝ) * (lightningOp eps0)^[m + 2] A x +
                  (qSeq (m + 2) : ℝ) * (lightningOp eps0)^[m + 2] B x := by
              simp only [Φ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ htheta_pos.ne', one_pow,
                one_mul]
            calc (noUCount (m + 3) : ℝ) * (lightningOp eps0)^[m + 3] (fun _ ↦ 1) x
                = ((sSeq (m + 2) : ℝ) + (qSeq (m + 2) : ℝ)) *
                    (lightningOp eps0)^[m + 3] (fun _ ↦ 1) x := by
                  rw [noUCount_add_two, Nat.cast_add]
              _ ≤ ((sSeq (m + 2) : ℝ) + (qSeq (m + 2) : ℝ)) *
                    (lightningOp eps0)^[m + 2] (fun _ ↦ 1) x :=
                  mul_le_mul_of_nonneg_left (lightningOp_iterate_one_succ_le heps (m + 2) hx)
                    (by positivity)
              _ ≤ (1 / 2146 : ℝ) * ((sSeq (m + 2) : ℝ) * (lightningOp eps0)^[m + 2] A x +
                    (qSeq (m + 2) : ℝ) * (lightningOp eps0)^[m + 2] B x) := by
                  rw [add_mul]; linarith [h2]
              _ = (1 / 2146 : ℝ) * theta ^ (m + 2) * Φ (m + 2) x := by rw [← heq_phi]; ring
          have hΦ_le : Φ (m + 2) x ≤ 3 * A x := by
            have hsum0 : 0 ≤ ∑ r ∈ Finset.range (m + 2),
                (uCount r : ℝ) * (theta⁻¹) ^ r * (lightningOp eps0)^[r] H x :=
              Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (pow_nonneg (inv_nonneg.mpr htheta_pos.le) r))
                (lightningOp_iterate_nonneg heps hH_nonneg r x hx)
            linarith [hΦ_sum_le (m + 2) x hx]
          have hnum : (1 / 2146 : ℝ) * eta * theta ^ 2 ≤ 1 - eta := by
            dsimp [eta, theta]; rw [etaQ_def, thetaQ_def]; norm_num
          calc (noUCount (m + 3) : ℝ) * (lightningOp eps0)^[m + 3] (fun _ ↦ 1) x
              ≤ (1 / 2146 : ℝ) * theta ^ (m + 2) * (3 * A x) :=
                hsum_step.trans (mul_le_mul_of_nonneg_left hΦ_le (by positivity))
            _ ≤ (1 / 2146 : ℝ) * theta ^ (m + 2) * (eta * theta ^ 3 * G x) :=
                mul_le_mul_of_nonneg_left (h3A_le x) (by positivity)
            _ = ((1 / 2146 : ℝ) * eta * theta ^ 2) * theta ^ (m + 3) * G x := by ring
            _ ≤ (1 - eta) * theta ^ (m + 3) * G x :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum
                  (pow_nonneg htheta_pos.le _)) (by linarith)
        have hU_sum : ∑ r ∈ Finset.range (n - 2),
            (uCount r : ℝ) * ((lightningOp eps0)^[r] (uturnOp eps0 (Z (n - r - 3))) x) ≤
            eta * theta ^ n * G x := by
          have hterm : ∀ r ∈ Finset.range (n - 2),
              (uCount r : ℝ) * ((lightningOp eps0)^[r] (uturnOp eps0 (Z (n - r - 3))) x) ≤
                theta ^ (n - 3) *
                  ((uCount r : ℝ) * (theta⁻¹) ^ r * (lightningOp eps0)^[r] H x) := fun r hr ↦ by
            have hr_lt : r < n - 2 := Finset.mem_range.mp hr
            have hm_lt : n - r - 3 < n := by omega
            have hut_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
                uturnOp eps0 (Z (n - r - 3)) t ≤ theta ^ (n - r - 3) * H t := fun t ht ↦ by
              have hZ_t := uturnOp_mono heps (hZ_int (n - r - 3))
                (hG_int.const_mul (theta ^ (n - r - 3)))
                (fun s hs ↦ ih (n - r - 3) hm_lt s hs) ht
              rw [uturnOp_smul] at hZ_t
              exact hZ_t.trans (mul_le_mul_of_nonneg_left (uturnOp_pwlEval_le monotone_gQ
                (fun i ↦ by linarith [gQ_ge_10000 i]) ht) (pow_nonneg htheta_pos.le _))
            have hT_le := lightningOp_iterate_mono heps
              (intervalIntegrable_uturnOp heps (hZ_int (n - r - 3)))
              (hH_int.const_mul (theta ^ (n - r - 3))) hut_le r x hx
            rw [lightningOp_iterate_smul] at hT_le
            have hpow : theta ^ (n - 3) * (theta⁻¹) ^ r = theta ^ (n - r - 3) := by
              rw [show n - 3 = (n - r - 3) + r by omega, pow_add, mul_assoc, ← mul_pow,
                mul_inv_cancel₀ htheta_pos.ne', one_pow, mul_one]
            calc (uCount r : ℝ) * ((lightningOp eps0)^[r] (uturnOp eps0 (Z (n - r - 3))) x)
                ≤ (uCount r : ℝ) * (theta ^ (n - r - 3) * (lightningOp eps0)^[r] H x) :=
                  mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg _)
              _ = theta ^ (n - 3) *
                    ((uCount r : ℝ) * (theta⁻¹) ^ r * (lightningOp eps0)^[r] H x) := by
                  rw [← hpow]; ring
          have h1 := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
          have h2 : ∑ r ∈ Finset.range (n - 2),
              (uCount r : ℝ) * (theta⁻¹) ^ r * (lightningOp eps0)^[r] H x ≤ 3 * A x := by
            linarith [hΦ_sum_le (n - 2) x hx, hΦ_nonneg (n - 2) x hx]
          calc ∑ r ∈ Finset.range (n - 2),
                (uCount r : ℝ) * ((lightningOp eps0)^[r] (uturnOp eps0 (Z (n - r - 3))) x)
              ≤ theta ^ (n - 3) * (3 * A x) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg htheta_pos.le _))
            _ ≤ theta ^ (n - 3) * (eta * theta ^ 3 * G x) :=
                mul_le_mul_of_nonneg_left (h3A_le x) (pow_nonneg htheta_pos.le _)
            _ = eta * theta ^ n * G x := by
                rw [show eta * theta ^ n * G x = eta * (theta ^ (n - 3) * theta ^ 3) * G x from by
                  rw [← pow_add, show (n - 3) + 3 = n by omega]]
                ring
        linarith
  refine ⟨1304418, by norm_num, fun n x hx ↦ ?_⟩
  have hG_le : G x ≤ 1304418 := by
    have h1 := pwlEval_le_pwlEval (fun i ↦ show gR i ≤ 1304418 from by
      have hle : gQ i ≤ gQ 19 := monotone_gQ (Fin.le_last i)
      have h19 : gQ 19 = 1304418 := by decide +kernel
      dsimp [gR]; exact_mod_cast hle.trans_eq h19) x
    simpa [G] using h1
  have hZ := (hZ_bound n x hx).trans (mul_le_mul_of_nonneg_left hG_le (pow_nonneg htheta_pos.le n))
  have hth_eq : theta = (997 / 1000 : ℝ) := by dsimp [theta]; rw [thetaQ_def]; norm_num
  simpa [hth_eq, mul_comm] using hZ

end Papers.arxiv_2101_09383
