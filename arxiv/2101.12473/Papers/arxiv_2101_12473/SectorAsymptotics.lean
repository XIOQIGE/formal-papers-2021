module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janne Heittokangas, Katsuya Ishizaki,
   Kazuya Tohge, Zhi-Tao Wen, "Dual exponential polynomials and a problem of Ozawa",
   arXiv:2101.12473, https://arxiv.org/abs/2101.12473, DOI: https://doi.org/10.1017/prm.2021.29.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_12473.SingleTerm

import PaperLib.Analysis.Complex.ExpPoly.Classes
import PaperLib.Analysis.Complex.ExpPoly.RayAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sector Asymptotics (Remark 3.4(b)) and Strong-Duality Product Corollaries

This module formalizes Remark 3.4(b) and the Section 2 strong-duality power-expansion and
product-commensurability corollaries applied to Theorem 3.1 of `arXiv:2101.12473`, under standard
Lean axioms:

* **Remark 3.4(b)**: When `f`, `A` are transcendental exponential polynomials and `B` is entire
  with `T(r, B) = o(T(r, A))` solving `f'' + A f' + B f = 0`, and `expMultiplier q A 0` is a
  polynomial, `B` is a polynomial of order at most `q - 1`, and the plane divides into `2 * q`
  open sectors of angular opening `π / q` alternating between exponential blowup (outside a finite
  tie set `U`, empty when `q = 1`) and exponential decay of `A - expMultiplier q A 0` (and of `A`
  when `expMultiplier q A 0 = 0`).
* **Strong-duality power expansions and product commensurability (`\eqref{fg}`)**: Under Theorem 3.1
  with commensurable frequencies for `f` or `A`, `f` and `A` admit polynomial-in-exponential
  expansions in `Complex.exp (±w₀ * z ^ q)` with one-sided index dominance, and both
  `(f - F₀) * (A - A₀)` and iterated-derivative products `deriv^[k] f * deriv^[ℓ] A` (for
  constant `A₀` and `k, ℓ ≥ 1`) have commensurable frequencies sharing the same common factor `w₀`
  or `-w₀` whenever they do not drop to `Exp_{q - 1}`.

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:725-734` (Remark 3.4(b)): `remark_3_4_b_sector_dichotomy_and_poly`.
* `main.tex:381-393` (`\eqref{fg}` and product/derivative commensurability applied to Theorem 3.1):
  `strongDual_ode_sum_pow_and_product_commensurable`.
-/

public section

namespace Papers.arxiv_2101_12473

open Asymptotics Complex Filter Function Polynomial Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Private Trigonometric, Growth, and Frequency Helpers -/

private lemma eventually_finset_forall {ι α : Type*} {l : Filter α} {s : Finset ι}
    {p : ι → α → Prop} (hp : ∀ i ∈ s, ∀ᶠ x in l, p i x) :
    ∀ᶠ x in l, ∀ i ∈ s, p i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    filter_upwards [hp i (Finset.mem_insert_self _ _),
      ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)] with x hxi hxs j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hxi
    · exact hxs j hj'

private lemma norm_ofReal_mul_cexp_eq {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_cexp_ray_eq {ν : ℂ} {r_ν : ℝ} (θ_A : ℝ)
    (hν : ν = (r_ν : ℂ) * Complex.exp ((θ_A : ℂ) * Complex.I)) (q : ℕ) (φ : ℝ) (r : ℝ) :
    (ν * Complex.exp ((φ : ℂ) * Complex.I) ^ q).re = r_ν * Real.cos (θ_A + (q : ℝ) * φ) ∧
      ‖Complex.exp (ν * ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ q)‖ =
        Real.exp (r_ν * Real.cos (θ_A + (q : ℝ) * φ) * r ^ q) := by
  have hunit : ν * Complex.exp ((φ : ℂ) * Complex.I) ^ q =
      (r_ν : ℂ) * Complex.exp (((θ_A + (q : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
    rw [hν, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hre : (ν * Complex.exp ((φ : ℂ) * Complex.I) ^ q).re =
      r_ν * Real.cos (θ_A + (q : ℝ) * φ) := by
    rw [hunit, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  refine ⟨hre, ?_⟩
  rw [Complex.norm_exp, mul_pow, ← Complex.ofReal_pow]
  have hmul : ν * (((r ^ q : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ^ q) =
      ((r ^ q : ℝ) : ℂ) * (ν * Complex.exp ((φ : ℂ) * Complex.I) ^ q) := by ring
  rw [hmul, Complex.re_ofReal_mul, hre, mul_comm (r ^ q)]

private lemma sector_cos_pos_of_even {q : ℕ} (hq : 1 ≤ q) (θ_A : ℝ) (k : Fin (2 * q))
    (hk : Even (k : ℕ)) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo
      ((-θ_A + (((k : ℕ) : ℝ) - 1 / 2) * Real.pi) / (q : ℝ))
      ((-θ_A + (((k : ℕ) : ℝ) + 1 / 2) * Real.pi) / (q : ℝ))) :
    0 < Real.cos (θ_A + (q : ℝ) * φ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨m, hm⟩ := hk
  let t : ℝ := θ_A + (q : ℝ) * φ - ((k : ℕ) : ℝ) * Real.pi
  have ht1 : -(Real.pi / 2) < t := by
    have hlt := (div_lt_iff₀ hq_pos).mp hφ.1
    dsimp only [t]
    linarith
  have ht2 : t < Real.pi / 2 := by
    have hlt := (lt_div_iff₀ hq_pos).mp hφ.2
    dsimp only [t]
    linarith
  have harg : θ_A + (q : ℝ) * φ = t + ((m : ℤ) : ℝ) * (2 * Real.pi) := by
    have hkm : ((k : ℕ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : (k : ℕ) = 2 * m)
    dsimp only [t]
    rw [hkm]
    push_cast
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]
  exact Real.cos_pos_of_mem_Ioo ⟨ht1, ht2⟩

private lemma sector_cos_neg_of_odd {q : ℕ} (hq : 1 ≤ q) (θ_A : ℝ) (k : Fin (2 * q))
    (hk : Odd (k : ℕ)) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo
      ((-θ_A + (((k : ℕ) : ℝ) - 1 / 2) * Real.pi) / (q : ℝ))
      ((-θ_A + (((k : ℕ) : ℝ) + 1 / 2) * Real.pi) / (q : ℝ))) :
    Real.cos (θ_A + (q : ℝ) * φ) < 0 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨m, hm⟩ := hk
  let t : ℝ := θ_A + (q : ℝ) * φ - ((k : ℕ) : ℝ) * Real.pi
  have ht1 : -(Real.pi / 2) < t := by
    have hlt := (div_lt_iff₀ hq_pos).mp hφ.1
    dsimp only [t]
    linarith
  have ht2 : t < Real.pi / 2 := by
    have hlt := (lt_div_iff₀ hq_pos).mp hφ.2
    dsimp only [t]
    linarith
  have harg : θ_A + (q : ℝ) * φ = (t + Real.pi) + ((m : ℤ) : ℝ) * (2 * Real.pi) := by
    have hkm : ((k : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
      exact_mod_cast (by omega : (k : ℕ) = 2 * m + 1)
    dsimp only [t]
    rw [hkm]
    push_cast
    ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, neg_lt_zero]
  exact Real.cos_pos_of_mem_Ioo ⟨ht1, ht2⟩

private lemma poly_norm_bound_local (P : ℂ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ z : ℂ, ‖z‖ = r → ‖P.eval z‖ ≤ C * r ^ P.natDegree := by
  let C : ℝ := 1 + ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  refine ⟨C, hC_pos, fun r hr1 z hzr ↦ ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * r ^ i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_pow, hzr]
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * r ^ P.natDegree :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hr1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
    _ = (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) * r ^ P.natDegree :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ C * r ^ P.natDegree :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (pow_nonneg hr0 _)

private lemma order_one_even_sector_blowup {A : ℂ → ℂ} (hA : IsExpPoly A)
    (hA_ord : exactExpOrder A = 1) (θ_A : ℝ)
    (hray : ∀ ν ∈ expFreqSet 1 A,
      ∃ r : ℝ, 0 < r ∧ ν = (r : ℂ) * Complex.exp ((θ_A : ℂ) * Complex.I))
    {φ : ℝ} (hcos : 0 < Real.cos (θ_A + 1 * φ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      let z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
      A z ≠ 0 ∧ Real.exp (δ * r ^ 1) ≤ ‖A z‖ := by
  classical
  have hA_ep : IsExpPolyOfOrderLe 1 A := hA_ord ▸ isExpPolyOfOrderLe_exactExpOrder hA
  have hW_ne : (expFreqSet 1 A).Nonempty :=
    hA_ord ▸ expFreqSet_nonempty_of_exactExpOrder hA (by omega)
  obtain ⟨ν_max, hν_max_mem, hν_max_ge⟩ := Finset.exists_max_image (expFreqSet 1 A) norm hW_ne
  obtain ⟨r_max, hr_max_pos, hν_max_eq⟩ := hray ν_max hν_max_mem
  have hν_max_norm : ‖ν_max‖ = r_max := by
    rw [hν_max_eq, norm_ofReal_mul_cexp_eq hr_max_pos.le]
  obtain ⟨P₀, hP₀⟩ := isExpPolyOfOrderLe_zero_iff_exists_polynomial.mp
    (isExpPolyOfOrderLe_expMultiplier (by omega : 1 ≤ 1) hA_ep 0)
  obtain ⟨P_max, hP_max⟩ := isExpPolyOfOrderLe_zero_iff_exists_polynomial.mp
    (isExpPolyOfOrderLe_expMultiplier (by omega : 1 ≤ 1) hA_ep ν_max)
  have hP_max_ne : P_max ≠ 0 := by
    intro h0
    apply ((mem_expFreqSet_iff (by omega : 1 ≤ 1)).mp hν_max_mem).2
    rw [hP_max, h0]
    ext z
    simp
  obtain ⟨C_max, hC_max_pos, R_max, hR_max, hpoly_max⟩ :=
    Complex.exists_polynomial_eval_ray_asymptotic hP_max_ne φ
  let c : ℝ := Real.cos (θ_A + 1 * φ)
  have hc_pos : 0 < c := hcos
  let δ : ℝ := r_max * c / 2
  have hδ_pos : 0 < δ := by positivity
  let S_rem : Finset ℂ := (expFreqSet 1 A).erase ν_max
  let tgt : ℝ := Real.exp (-C_max) / (4 * ((S_rem.card : ℝ) + 1))
  have htgt_pos : 0 < tgt := by positivity
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := poly_norm_bound_local P₀
  have hP₀_ev : ∀ᶠ r : ℝ in atTop,
      ‖expMultiplier 1 A 0 ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ≤
        (Real.exp (-C_max) / 4) * Real.exp (r_max * c * r) := by
    have hlt := (isLittleO_pow_exp_pos_mul_atTop P₀.natDegree (by positivity : 0 < r_max * c)).bound
      (by positivity : 0 < Real.exp (-C_max) / (4 * C₀))
    filter_upwards [hlt, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    rw [Real.norm_of_nonneg (pow_nonneg hr0 _), Real.norm_of_nonneg (Real.exp_pos _).le] at hr
    have hz_norm : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r :=
      norm_ofReal_mul_cexp_eq hr0 φ
    calc ‖expMultiplier 1 A 0 ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖
        = ‖P₀.eval ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ := by rw [hP₀]
      _ ≤ C₀ * r ^ P₀.natDegree := hC₀ r hr1 _ hz_norm
      _ ≤ C₀ * ((Real.exp (-C_max) / (4 * C₀)) * Real.exp (r_max * c * r)) :=
          mul_le_mul_of_nonneg_left hr hC₀_pos.le
      _ = (Real.exp (-C_max) / 4) * Real.exp (r_max * c * r) := by field_simp [hC₀_pos.ne']
  have hrem_ev : ∀ ν ∈ S_rem, ∀ᶠ r : ℝ in atTop,
      ‖expMultiplier 1 A ν ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
          Complex.exp (ν * ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ 1)‖ ≤
        tgt * Real.exp (r_max * c * r) := by
    intro ν hν
    have hν_mem : ν ∈ expFreqSet 1 A := Finset.mem_of_mem_erase hν
    have hν_ne : ν ≠ ν_max := Finset.ne_of_mem_erase hν
    obtain ⟨r_ν, hr_ν_pos, hν_eq⟩ := hray ν hν_mem
    have hν_norm : ‖ν‖ = r_ν := by rw [hν_eq, norm_ofReal_mul_cexp_eq hr_ν_pos.le]
    have hr_lt : r_ν < r_max := by
      refine lt_of_le_of_ne (by simpa [hν_norm, hν_max_norm] using hν_max_ge ν hν_mem) ?_
      intro heq
      exact hν_ne (by rw [hν_eq, hν_max_eq, heq])
    obtain ⟨P_ν, hP_ν⟩ := isExpPolyOfOrderLe_zero_iff_exists_polynomial.mp
      (isExpPolyOfOrderLe_expMultiplier (by omega : 1 ≤ 1) hA_ep ν)
    obtain ⟨C_ν, hC_ν_pos, hC_ν⟩ := poly_norm_bound_local P_ν
    have hε_pos : 0 < (r_max - r_ν) * c := mul_pos (sub_pos.mpr hr_lt) hc_pos
    have hlt := (isLittleO_pow_exp_pos_mul_atTop P_ν.natDegree hε_pos).bound
      (div_pos htgt_pos hC_ν_pos)
    filter_upwards [hlt, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    rw [Real.norm_of_nonneg (pow_nonneg hr0 _), Real.norm_of_nonneg (Real.exp_pos _).le] at hr
    have hz_norm : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r :=
      norm_ofReal_mul_cexp_eq hr0 φ
    have hcexp_norm := (norm_cexp_ray_eq θ_A hν_eq 1 φ r).2
    simp only [Nat.cast_one, pow_one] at hcexp_norm
    rw [norm_mul, hP_ν, pow_one, hcexp_norm]
    calc ‖P_ν.eval ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ * Real.exp (r_ν * c * r)
        ≤ (C_ν * r ^ P_ν.natDegree) * Real.exp (r_ν * c * r) :=
          mul_le_mul_of_nonneg_right (hC_ν r hr1 _ hz_norm) (Real.exp_pos _).le
      _ ≤ (C_ν * ((tgt / C_ν) * Real.exp ((r_max - r_ν) * c * r))) * Real.exp (r_ν * c * r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr hC_ν_pos.le) (Real.exp_pos _).le
      _ = tgt * (Real.exp ((r_max - r_ν) * c * r) * Real.exp (r_ν * c * r)) := by
          field_simp [hC_ν_pos.ne']
      _ = tgt * Real.exp (r_max * c * r) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hS_ev : ∀ᶠ r : ℝ in atTop, ∀ ν ∈ S_rem,
      ‖expMultiplier 1 A ν ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
          Complex.exp (ν * ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ 1)‖ ≤
        tgt * Real.exp (r_max * c * r) :=
    eventually_finset_forall hrem_ev
  have hlog_ev : ∀ᶠ r : ℝ in atTop, Real.log 2 + C_max ≤ δ * r :=
    (tendsto_id.const_mul_atTop hδ_pos).eventually_ge_atTop (Real.log 2 + C_max)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hP₀_ev.and (hS_ev.and (hlog_ev.and (eventually_ge_atTop R_max))))
  refine ⟨δ, hδ_pos, max 1 R₀, le_max_left _ _, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left 1 R₀).trans hr
  obtain ⟨hP₀_bd, hS_bd, hlog_bd, hr_Rmax⟩ := hR₀ r ((le_max_right 1 R₀).trans hr)
  let z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hmax_poly := (hpoly_max r hr_Rmax).2.2.1
  have hcexp_max := (norm_cexp_ray_eq θ_A hν_max_eq 1 φ r).2
  simp only [Nat.cast_one, pow_one] at hcexp_max
  have hmain_lo : Real.exp (-C_max) * Real.exp (r_max * c * r) ≤
      ‖expMultiplier 1 A ν_max z * Complex.exp (ν_max * z ^ 1)‖ := by
    rw [norm_mul, hP_max, pow_one, hcexp_max]
    exact mul_le_mul_of_nonneg_right hmax_poly (Real.exp_pos _).le
  have hrem_hi : ‖expMultiplier 1 A 0 z + ∑ ν ∈ S_rem,
      expMultiplier 1 A ν z * Complex.exp (ν * z ^ 1)‖ ≤
      (1 / 2) * (Real.exp (-C_max) * Real.exp (r_max * c * r)) := by
    have hsum_bd : ‖∑ ν ∈ S_rem, expMultiplier 1 A ν z * Complex.exp (ν * z ^ 1)‖ ≤
        (Real.exp (-C_max) / 4) * Real.exp (r_max * c * r) := by
      calc ‖∑ ν ∈ S_rem, expMultiplier 1 A ν z * Complex.exp (ν * z ^ 1)‖
          ≤ ∑ ν ∈ S_rem, ‖expMultiplier 1 A ν z * Complex.exp (ν * z ^ 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ S_rem, tgt * Real.exp (r_max * c * r) :=
            Finset.sum_le_sum fun ν hν ↦ hS_bd ν hν
        _ = (S_rem.card : ℝ) * tgt * Real.exp (r_max * c * r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ (Real.exp (-C_max) / 4) * Real.exp (r_max * c * r) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            dsimp only [tgt]
            have hcard : (S_rem.card : ℝ) ≤ (S_rem.card : ℝ) + 1 :=
              le_add_of_nonneg_right zero_le_one
            have hpos : (0 : ℝ) < (S_rem.card : ℝ) + 1 := by positivity
            calc (S_rem.card : ℝ) * (Real.exp (-C_max) / (4 * ((S_rem.card : ℝ) + 1)))
                = ((S_rem.card : ℝ) / ((S_rem.card : ℝ) + 1)) * (Real.exp (-C_max) / 4) := by
                  field_simp
              _ ≤ 1 * (Real.exp (-C_max) / 4) :=
                  mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr hcard) (by positivity)
              _ = Real.exp (-C_max) / 4 := one_mul _
    calc ‖expMultiplier 1 A 0 z + ∑ ν ∈ S_rem, expMultiplier 1 A ν z * Complex.exp (ν * z ^ 1)‖
        ≤ ‖expMultiplier 1 A 0 z‖ +
            ‖∑ ν ∈ S_rem, expMultiplier 1 A ν z * Complex.exp (ν * z ^ 1)‖ := norm_add_le _ _
      _ ≤ (Real.exp (-C_max) / 4) * Real.exp (r_max * c * r) +
            (Real.exp (-C_max) / 4) * Real.exp (r_max * c * r) := add_le_add hP₀_bd hsum_bd
      _ = (1 / 2) * (Real.exp (-C_max) * Real.exp (r_max * c * r)) := by ring
  have hA_split : A z = expMultiplier 1 A ν_max z * Complex.exp (ν_max * z ^ 1) +
      (expMultiplier 1 A 0 z + ∑ ν ∈ S_rem, expMultiplier 1 A ν z * Complex.exp (ν * z ^ 1)) := by
    rw [← sum_expMultiplier_mul_cexp 1 hA z, ← Finset.add_sum_erase _ _ hν_max_mem]
    ring
  have hA_lo : (1 / 2) * (Real.exp (-C_max) * Real.exp (r_max * c * r)) ≤ ‖A z‖ := by
    have htri := norm_sub_norm_le (expMultiplier 1 A ν_max z * Complex.exp (ν_max * z ^ 1))
      (-(expMultiplier 1 A 0 z + ∑ ν ∈ S_rem, expMultiplier 1 A ν z * Complex.exp (ν * z ^ 1)))
    rw [sub_neg_eq_add, norm_neg, ← hA_split] at htri
    linarith
  have hexp_lo :
      Real.exp (δ * r ^ 1) ≤ (1 / 2) * (Real.exp (-C_max) * Real.exp (r_max * c * r)) := by
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [pow_one, hhalf, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    dsimp only [δ] at hlog_bd ⊢
    linarith
  have hfinal : Real.exp (δ * r ^ 1) ≤ ‖A z‖ := hexp_lo.trans hA_lo
  exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hfinal), hfinal⟩

private lemma odd_sector_decay {q : ℕ} (hq : 1 ≤ q) {A : ℂ → ℂ} (hA : IsExpPoly A)
    (hA_ord : exactExpOrder A = q) (θ_A : ℝ)
    (hray : ∀ ν ∈ expFreqSet q A,
      ∃ r : ℝ, 0 < r ∧ ν = (r : ℂ) * Complex.exp ((θ_A : ℂ) * Complex.I))
    {φ : ℝ} (hcos : Real.cos (θ_A + (q : ℝ) * φ) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      let z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
      ‖A z - expMultiplier q A 0 z‖ ≤ Real.exp (-δ * r ^ q) := by
  classical
  have hA_ep : IsExpPolyOfOrderLe q A := hA_ord ▸ isExpPolyOfOrderLe_exactExpOrder hA
  let S : Finset ℂ := expFreqSet q A
  have hS_ne : S.Nonempty := by
    dsimp only [S]
    rw [← hA_ord]
    exact expFreqSet_nonempty_of_exactExpOrder hA (by rw [hA_ord]; exact hq)
  obtain ⟨ν_min, hν_min_mem, hν_min_le⟩ := Finset.exists_min_image S norm hS_ne
  obtain ⟨r_min, hr_min_pos, hν_min_eq⟩ := hray ν_min hν_min_mem
  have hν_min_norm : ‖ν_min‖ = r_min := by
    rw [hν_min_eq, norm_ofReal_mul_cexp_eq hr_min_pos.le]
  let c : ℝ := -Real.cos (θ_A + (q : ℝ) * φ)
  have hc_pos : 0 < c := neg_pos.mpr hcos
  let δ : ℝ := r_min * c / 2
  have hδ_pos : 0 < δ := by positivity
  let σ : ℝ := ((q - 1 : ℕ) : ℝ) + 1 / 2
  have hσ_lt : σ < (q : ℝ) := by
    have hqm : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have : q - 1 + 1 = q := Nat.sub_add_cancel hq
      have hcast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast this
      linarith
    dsimp only [σ]
    linarith
  have hS_ev : ∀ ν ∈ S, ∀ᶠ r : ℝ in atTop,
      ‖expMultiplier q A ν ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
          Complex.exp (ν * ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ q)‖ ≤
        (1 / (S.card : ℝ)) * Real.exp (-δ * r ^ q) := by
    intro ν hν
    obtain ⟨r_ν, hr_ν_pos, hν_eq⟩ := hray ν hν
    have hν_norm : ‖ν‖ = r_ν := by rw [hν_eq, norm_ofReal_mul_cexp_eq hr_ν_pos.le]
    have hr_ge : r_min ≤ r_ν := by simpa [hν_min_norm, hν_norm] using hν_min_le ν hν
    have hO := (isExpPolyOfOrderLe_expMultiplier hq hA_ep ν).orderLE.isBigO
      (by dsimp only [σ]; linarith : ((q - 1 : ℕ) : ℝ) < σ)
    obtain ⟨C_ν, hC_ν⟩ := hO.bound
    rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at hC_ν
    obtain ⟨R₁, -, hR₁⟩ := hC_ν
    let M_ν : ℝ := max C_ν 1
    have hM_ν_pos : 0 < M_ν := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
    let L : ℝ := Real.log (M_ν * (S.card : ℝ))
    have htend : Tendsto (fun r : ℝ ↦ δ * r ^ q - r ^ σ - L) atTop atTop := by
      have hrpow_tend : Tendsto (fun r : ℝ ↦ r ^ (σ - (q : ℝ))) atTop (𝓝 0) := by
        simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hσ_lt)
      have hdiv_tend : Tendsto (fun r : ℝ ↦ L / r ^ q) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.ne_of_gt hq))
      have hlim : Tendsto (fun r : ℝ ↦ δ - r ^ (σ - (q : ℝ)) - L / r ^ q)
          atTop (𝓝 (δ - 0 - 0)) :=
        (tendsto_const_nhds.sub hrpow_tend).sub hdiv_tend
      rw [sub_zero, sub_zero] at hlim
      have hpow : Tendsto (fun r : ℝ ↦ r ^ q * (δ - r ^ (σ - (q : ℝ)) - L / r ^ q))
          atTop atTop :=
        (tendsto_pow_atTop (Nat.ne_of_gt hq)).atTop_mul_pos hδ_pos hlim
      refine hpow.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hrq_ne : r ^ q ≠ 0 := (pow_pos hr q).ne'
      have hrpow_sub : r ^ q * r ^ (σ - (q : ℝ)) = r ^ σ := by
        rw [← Real.rpow_natCast r q, ← Real.rpow_add hr]
        congr 1
        ring
      have hmul : r ^ q * (δ - r ^ (σ - (q : ℝ)) - L / r ^ q) =
          δ * r ^ q - r ^ q * r ^ (σ - (q : ℝ)) - r ^ q * (L / r ^ q) := by ring
      rw [hmul, hrpow_sub, mul_div_cancel₀ _ hrq_ne]
    filter_upwards [eventually_ge_atTop (max 1 (R₁ + 1)), htend.eventually_ge_atTop 0]
      with r hr1 hgt
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (R₁ + 1)).trans hr1)
    let z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    have hz_norm : ‖z‖ = r := norm_ofReal_mul_cexp_eq hr_pos.le φ
    have hz_out : z ∈ (Metric.closedBall (0 : ℂ) R₁)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, hz_norm]
      linarith [le_max_right (1 : ℝ) (R₁ + 1)]
    have hmul_bd := hR₁ hz_out
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, hz_norm] at hmul_bd
    have hM_bd : ‖expMultiplier q A ν z‖ ≤ M_ν * Real.exp (r ^ σ) :=
      hmul_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hcexp_bd := (norm_cexp_ray_eq θ_A hν_eq q φ r).2
    have hlog_eq : M_ν * (S.card : ℝ) = Real.exp L := (Real.exp_log (by positivity)).symm
    have hdec_le : M_ν * Real.exp (r ^ σ) * Real.exp (-r_ν * c * r ^ q) ≤
        (1 / (S.card : ℝ)) * Real.exp (-δ * r ^ q) := by
      rw [← mul_le_mul_iff_left₀ hcard_pos]
      calc (M_ν * Real.exp (r ^ σ) * Real.exp (-r_ν * c * r ^ q)) * (S.card : ℝ)
          = Real.exp L * Real.exp (r ^ σ) * Real.exp (-r_ν * c * r ^ q) := by
            rw [← hlog_eq]; ring
        _ = Real.exp (L + r ^ σ - r_ν * c * r ^ q) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-δ * r ^ q) := by
            apply Real.exp_le_exp.mpr
            have hrc : 2 * δ * r ^ q ≤ r_ν * c * r ^ q := by
              have h2δ : 2 * δ ≤ r_ν * c := by
                dsimp only [δ]
                nlinarith [hc_pos]
              exact mul_le_mul_of_nonneg_right h2δ (pow_nonneg hr_pos.le q)
            linarith
        _ = (1 / (S.card : ℝ)) * Real.exp (-δ * r ^ q) * (S.card : ℝ) := by
            field_simp [hcard_pos.ne']
    rw [norm_mul, hcexp_bd, show r_ν * Real.cos (θ_A + (q : ℝ) * φ) * r ^ q =
      -r_ν * c * r ^ q by dsimp only [c]; ring]
    exact (mul_le_mul_of_nonneg_right hM_bd (Real.exp_pos _).le).trans hdec_le
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((eventually_finset_forall hS_ev).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨δ, hδ_pos, R₀, (hR₀ R₀ le_rfl).2, fun r hr ↦ ?_⟩
  let z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hsum_eq : A z - expMultiplier q A 0 z =
      ∑ ν ∈ S, expMultiplier q A ν z * Complex.exp (ν * z ^ q) := by
    have hs := sum_expMultiplier_mul_cexp q hA z
    dsimp only [S]
    linear_combination -hs
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
  dsimp only
  rw [hsum_eq]
  calc ‖∑ ν ∈ S, expMultiplier q A ν z * Complex.exp (ν * z ^ q)‖
      ≤ ∑ ν ∈ S, ‖expMultiplier q A ν z * Complex.exp (ν * z ^ q)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ S, (1 / (S.card : ℝ)) * Real.exp (-δ * r ^ q) :=
        Finset.sum_le_sum fun ν hν ↦ (hR₀ r hr).1 ν hν
    _ = (S.card : ℝ) * ((1 / (S.card : ℝ)) * Real.exp (-δ * r ^ q)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = Real.exp (-δ * r ^ q) := by field_simp [hcard_ne]

private lemma sum_pow_freq_mem_Icc {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    {m : ℕ} {F : ℕ → ℂ → ℂ} (hF_ep : ∀ j ≤ m, IsExpPolyOfOrderLe (q - 1) (F j))
    (hf_sum : ∀ z : ℂ, f z = ∑ j ∈ Finset.range (m + 1), F j z * Complex.exp (w₀ * z ^ q) ^ j) :
    ∀ w ∈ expFreqSet q f, ∃ j ∈ Finset.Icc 1 m, F j ≠ 0 ∧ w = (j : ℂ) * w₀ := by
  classical
  let J : Finset ℕ := (Finset.Icc 1 m).filter fun j : ℕ ↦ F j ≠ 0
  have hJ_inj : Function.Injective fun j : ℕ ↦ (j : ℂ) * w₀ := fun a b h ↦
    Nat.cast_injective (mul_right_cancel₀ hw₀ h)
  let F' : ℂ → ℂ → ℂ := fun w z ↦ ∑ j ∈ J.filter (fun j : ℕ ↦ (j : ℂ) * w₀ = w), F j z
  have hf_repr : ∀ z : ℂ, f z = F 0 z +
      ∑ w ∈ J.image (fun j : ℕ ↦ (j : ℂ) * w₀), F' w z * Complex.exp (w * z ^ q) := fun z ↦ by
    rw [hf_sum z, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, add_comm]
    congr 1
    have hrng : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, hm⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, _, heq⟩ ↦ by omega⟩
    have hpow : ∑ j ∈ Finset.Icc 1 m, F j z * Complex.exp (((j : ℂ) * w₀) * z ^ q) =
        ∑ k ∈ Finset.range m, F (k + 1) z * Complex.exp (w₀ * z ^ q) ^ (k + 1) := by
      rw [hrng, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_nat_mul]
      congr 2
      ring
    rw [← hpow, Finset.sum_image (fun a _ b _ h ↦ hJ_inj h)]
    refine (Finset.sum_subset (Finset.filter_subset (fun j : ℕ ↦ F j ≠ 0) (Finset.Icc 1 m))
      fun j hj hnot ↦ ?_).symm.trans ?_
    · have h0 : F j = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
      simp [h0]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hfilt : J.filter (fun a : ℕ ↦ (a : ℂ) * w₀ = (j : ℂ) * w₀) = {j} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton, hJ_inj.eq_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun ha ↦ ⟨ha ▸ hj, ha⟩⟩
      dsimp only [F']
      rw [hfilt, Finset.sum_singleton]
  have h0_not : (0 : ℂ) ∉ J.image (fun j : ℕ ↦ (j : ℂ) * w₀) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j hj
    exact mul_ne_zero
      (Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1])) hw₀
  have hF'_ep : ∀ w ∈ J.image (fun j : ℕ ↦ (j : ℂ) * w₀), IsExpPolyOfOrderLe (q - 1) (F' w) :=
    fun _ _ ↦ IsExpPolyOfOrderLe.sum fun j hj ↦
      hF_ep j (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).2
  have hF'_ne : ∀ w ∈ J.image (fun j : ℕ ↦ (j : ℂ) * w₀), F' w ≠ 0 := fun w hw ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    have hfilt : J.filter (fun a : ℕ ↦ (a : ℂ) * w₀ = (j : ℂ) * w₀) = {j} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton, hJ_inj.eq_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun ha ↦ ⟨ha ▸ hj, ha⟩⟩
    have hF'_eq : F' ((j : ℂ) * w₀) = F j := by
      ext z
      dsimp only [F']
      rw [hfilt, Finset.sum_singleton]
    rw [hF'_eq]
    exact (Finset.mem_filter.mp hj).2
  have hfreq_eq := (eq_zero_and_expFreqSet_eq_of_sum_eq hq h0_not (hF_ep 0 (Nat.zero_le m))
    hF'_ep hF'_ne hf_repr).2.1
  intro w hw
  rw [hfreq_eq, Finset.mem_image] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  exact ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2, rfl⟩

private lemma sub_expMultiplier_zero_props {q : ℕ} (hq : 1 ≤ q) {u : ℂ → ℂ}
    (hu : IsExpPolyOfOrderLe q u) :
    expMultiplier q (fun z ↦ u z - expMultiplier q u 0 z) 0 = 0 ∧
      expFreqSet q (fun z ↦ u z - expMultiplier q u 0 z) = expFreqSet q u := by
  have hdecomp := eq_zero_and_expFreqSet_eq_of_sum_eq hq
    (f := fun z ↦ u z - expMultiplier q u 0 z) (zero_notMem_expFreqSet q u)
    (isExpPolyOfOrderLe_zero_fun (q - 1))
    (fun w _ ↦ isExpPolyOfOrderLe_expMultiplier hq hu w)
    (fun w hw ↦ ((mem_expFreqSet_iff hq).mp hw).2)
    (fun z ↦ by
      have hs := sum_expMultiplier_mul_cexp q hu.isExpPoly z
      simp only [Pi.zero_apply, zero_add]
      linear_combination -hs)
  exact ⟨hdecomp.2.2.1, hdecomp.2.1⟩

private lemma iterate_deriv_const_eq_zero (n : ℕ) (c : ℂ) (hn : 1 ≤ n) :
    deriv^[n] (fun _ : ℂ ↦ c) = 0 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have hd : deriv (fun _ : ℂ ↦ c) = 0 := by ext; simp
  rw [Function.iterate_add_apply, Function.iterate_one, hd]
  induction n' with
  | zero => rfl
  | succ n' ih => rw [Function.iterate_succ_apply', ih]; ext; simp

/-! ### 2. Remark 3.4(b): Sector Dichotomy and Polynomial Order Reduction -/

/-- **Remark 3.4(b)** (`main.tex:725-734`): under the hypotheses of Proposition 3.3 part 1,
`q := exactExpOrder f ≥ 1`, `exactExpOrder A = q`, `B` is a polynomial of order at most `q - 1`,
all nonzero frequencies of `A` lie on a single open ray `θ_A`, and `ℂ` decomposes into `2 * q`
adjacent open sectors `(a k, b k)` of opening `π / q` spanning `2 * π` that alternate between
exponential blowup on even non-tie rays (with empty tie set when `q = 1`) and exponential decay of
`A - expMultiplier q A 0` (and of `A` when `expMultiplier q A 0 = 0`) on all odd rays. -/
theorem remark_3_4_b_sector_dichotomy_and_poly {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f)
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop] ValueDistribution.characteristic A ⊤)
    (hA₀ : ∃ P₀ : ℂ[X], expMultiplier (exactExpOrder f) A 0 = P₀.eval) :
    let q := exactExpOrder f
    1 ≤ q ∧ exactExpOrder A = q ∧ IsExpPolyOfOrderLe (q - 1) B ∧
      ValueDistribution.nevanlinnaOrder B ≤ ((q - 1 : ℕ) : ℝ≥0∞) ∧
      (∃ P_B : ℂ[X], B = P_B.eval) ∧
      ∃ θ_A : ℝ, ∃ U : Finset ℂ,
        (∀ ν ∈ expFreqSet q A,
          ∃ r : ℝ, 0 < r ∧ ν = (r : ℂ) * Complex.exp ((θ_A : ℂ) * Complex.I)) ∧
        (q = 1 → U = ∅) ∧
        let a (k : Fin (2 * q)) : ℝ := (-θ_A + (((k : ℕ) : ℝ) - 1 / 2) * Real.pi) / (q : ℝ)
        let b (k : Fin (2 * q)) : ℝ := (-θ_A + (((k : ℕ) : ℝ) + 1 / 2) * Real.pi) / (q : ℝ)
        (∀ k : Fin (2 * q), b k - a k = Real.pi / (q : ℝ)) ∧
        (∀ j : ℕ, (hj : j + 1 < 2 * q) → b ⟨j, by omega⟩ = a ⟨j + 1, hj⟩) ∧
        (b ⟨2 * q - 1, by omega⟩ - a ⟨0, by omega⟩ = 2 * Real.pi) ∧
        ∀ k : Fin (2 * q),
          (Even (k : ℕ) → ∀ φ ∈ Set.Ioo (a k) (b k),
            Complex.exp ((φ : ℂ) * Complex.I) ∉ U →
            ∃ δ : ℝ, 0 < δ ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
              let z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
              A z ≠ 0 ∧ Real.exp (δ * r ^ q) ≤ ‖A z‖) ∧
          (Odd (k : ℕ) → ∀ φ ∈ Set.Ioo (a k) (b k),
            ∃ δ : ℝ, 0 < δ ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
              let z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
              ‖A z - expMultiplier q A 0 z‖ ≤ Real.exp (-δ * r ^ q) ∧
                (expMultiplier q A 0 = 0 → ‖A z‖ ≤ Real.exp (-δ * r ^ q))) := by
  classical
  let q := exactExpOrder f
  have hq : 1 ≤ q := hf_tr
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨hord_eq, hdual, -, hB_ep, hB_nev⟩ :=
    exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  have hA_ord : exactExpOrder A = q := hord_eq.symm
  obtain ⟨P_B, hB_poly⟩ :=
    (expMultiplier_zero_isPolynomial_iff_isPolynomial_of_secondOrderODE
      hf hf_tr hA hA_tr hB_diff hode hTB).mp hA₀
  obtain ⟨_, _, _, _, θ_A, hθ_ray, -⟩ := (areDualExpPoly_def A f).mp hdual.symm
  rw [hA_ord] at hθ_ray
  have hA_ep : IsExpPolyOfOrderLe q A := hA_ord ▸ isExpPolyOfOrderLe_exactExpOrder hA
  have hA_ne : A ≠ 0 := fun h0 ↦ by simp [h0] at hA_tr
  obtain ⟨U_pos, hU_pos⟩ := Complex.exists_finite_tieSet_ray_blowup_of_pos hq hA_ep hA_ne
  let U : Finset ℂ := if q = 1 then ∅ else U_pos
  refine ⟨hq, hA_ord, hB_ep, hB_nev, ⟨P_B, hB_poly⟩, θ_A, U, hθ_ray,
    fun hq1 ↦ by dsimp only [U, q] at hq1 ⊢; simp [hq1], ?_⟩
  let a (k : Fin (2 * q)) : ℝ := (-θ_A + (((k : ℕ) : ℝ) - 1 / 2) * Real.pi) / (q : ℝ)
  let b (k : Fin (2 * q)) : ℝ := (-θ_A + (((k : ℕ) : ℝ) + 1 / 2) * Real.pi) / (q : ℝ)
  have hwidth : ∀ k : Fin (2 * q), b k - a k = Real.pi / (q : ℝ) := fun k ↦ by
    dsimp only [a, b]
    field_simp [hq_pos.ne']
    ring
  have hadj : ∀ j : ℕ, (hj : j + 1 < 2 * q) → b ⟨j, by omega⟩ = a ⟨j + 1, hj⟩ := fun j hj ↦ by
    dsimp only [a, b]
    push_cast
    ring
  have hspan : b ⟨2 * q - 1, by omega⟩ - a ⟨0, by omega⟩ = 2 * Real.pi := by
    dsimp only [a, b]
    have h2q : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
      have : 2 * q - 1 + 1 = 2 * q := by omega
      have hcast : ((2 * q - 1 : ℕ) : ℝ) + 1 = 2 * (q : ℝ) := by exact_mod_cast this
      linarith
    rw [h2q, Nat.cast_zero]
    field_simp [hq_pos.ne']
    ring
  refine ⟨hwidth, hadj, hspan, fun k ↦ ⟨?_, ?_⟩⟩
  · intro hk_even φ hφ hφU
    have hcos_pos : 0 < Real.cos (θ_A + (q : ℝ) * φ) :=
      sector_cos_pos_of_even hq θ_A k hk_even hφ
    by_cases hq1 : q = 1
    · have hA_ord1 : exactExpOrder A = 1 := hA_ord.trans hq1
      have hθ_ray1 : ∀ ν ∈ expFreqSet 1 A,
          ∃ r : ℝ, 0 < r ∧ ν = (r : ℂ) * Complex.exp ((θ_A : ℂ) * Complex.I) := by
        simpa [hq1] using hθ_ray
      have hcos1 : 0 < Real.cos (θ_A + 1 * φ) := by simpa [hq1] using hcos_pos
      simpa [q, hq1] using order_one_even_sector_blowup hA hA_ord1 θ_A hθ_ray1 hcos1
    · have hφU' : Complex.exp ((φ : ℂ) * Complex.I) ∉ U_pos := by
        simpa [U, hq1] using hφU
      have hW_ne : (expFreqSet q A).Nonempty := by
        rw [← hA_ord]
        exact expFreqSet_nonempty_of_exactExpOrder hA (by rw [hA_ord]; exact hq)
      obtain ⟨ν, hν⟩ := hW_ne
      obtain ⟨r_ν, hr_ν_pos, hν_eq⟩ := hθ_ray ν hν
      let c₀ : ℝ := r_ν * Real.cos (θ_A + (q : ℝ) * φ)
      have hc₀_pos : 0 < c₀ := mul_pos hr_ν_pos hcos_pos
      have hre_ν : c₀ ≤ (ν * Complex.exp ((φ : ℂ) * Complex.I) ^ q).re := by
        rw [(norm_cexp_ray_eq θ_A hν_eq q φ 0).1]
      obtain ⟨C, -, R₀, hR₀, hbound⟩ := hU_pos φ hφU' hc₀_pos ⟨ν, hν, hre_ν⟩
      refine ⟨c₀ / 2, half_pos hc₀_pos, R₀, hR₀, fun r hr ↦ ?_⟩
      obtain ⟨hAz, hlo, -, -⟩ := hbound r hr
      exact ⟨hAz, hlo⟩
  · intro hk_odd φ hφ
    have hcos_neg : Real.cos (θ_A + (q : ℝ) * φ) < 0 :=
      sector_cos_neg_of_odd hq θ_A k hk_odd hφ
    obtain ⟨δ, hδ_pos, R₀, hR₀, hdec⟩ := odd_sector_decay hq hA hA_ord θ_A hθ_ray hcos_neg
    refine ⟨δ, hδ_pos, R₀, hR₀, fun r hr ↦ ?_⟩
    have hbd := hdec r hr
    refine ⟨hbd, fun h0 ↦ ?_⟩
    simpa [q, h0] using hbd

/-! ### 3. Section 2 Strong-Duality Expansions and Product Commensurability -/

/-- **Section 2 strong-duality power expansion and product commensurability** (`main.tex:381-393`,
`\eqref{fg}`) applied to Theorem 3.1: under the hypotheses of Theorem 3.1 together with
`HasCommensurableExpFreqs f ∨ HasCommensurableExpFreqs A`, `f` and `A` are strongly dual of exact
order `q := exactExpOrder f ≥ 1`, admit expansions in powers of `Complex.exp (±w₀ * z ^ q)` with
one-sided index dominance, and share a common factor `w₁ ∈ {w₀, -w₀}` for both
`(f - expMultiplier q f 0) * (A - expMultiplier q A 0)` and (when `expMultiplier q A 0` is
constant and `k, ℓ ≥ 1`) `deriv^[k] f * deriv^[ℓ] A` whenever the product does not drop into
`Exp_{q - 1}`. -/
theorem strongDual_ode_sum_pow_and_product_commensurable {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f)
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop] ValueDistribution.characteristic A ⊤)
    (hcomm : HasCommensurableExpFreqs f ∨ HasCommensurableExpFreqs A) :
    let q := exactExpOrder f
    exactExpOrder A = q ∧ AreStronglyDualExpPoly f A ∧
      (∃ c : ℂ, c ≠ 0 ∧ expMultiplier q f 0 = fun _ ↦ c) ∧
      IsExpPolyOfOrderLe (q - 1) B ∧
      ValueDistribution.nevanlinnaOrder B ≤ ((q - 1 : ℕ) : ℝ≥0∞) ∧
      ∃ w₀ : ℂ, w₀ ≠ 0 ∧
        (∃ m : ℕ, 1 ≤ m ∧ ∃ F G : ℕ → ℂ → ℂ,
          (∀ j ≤ m, IsExpPolyOfOrderLe (q - 1) (F j)) ∧
          (∀ i ≤ m, IsExpPolyOfOrderLe (q - 1) (G i)) ∧
          (∀ z : ℂ, f z = ∑ j ∈ Finset.range (m + 1), F j z * Complex.exp (w₀ * z ^ q) ^ j) ∧
          (∀ z : ℂ, A z = ∑ i ∈ Finset.range (m + 1), G i z * Complex.exp (-w₀ * z ^ q) ^ i) ∧
          (∃ j ∈ Finset.Icc 1 m, F j ≠ 0) ∧ (∃ i ∈ Finset.Icc 1 m, G i ≠ 0) ∧
          ((∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, F j ≠ 0 → G i ≠ 0 → i ≤ j) ∨
            (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, F j ≠ 0 → G i ≠ 0 → j ≤ i))) ∧
        (∀ w ∈ expFreqSet q f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) ∧
        (∀ ν ∈ expFreqSet q A, ∃ i : ℕ, 1 ≤ i ∧ ν = (i : ℂ) * (-w₀)) ∧
        ∃ w₁ : ℂ, (w₁ = w₀ ∨ w₁ = -w₀) ∧
          ((¬ IsExpPolyOfOrderLe (q - 1)
              (fun z ↦ (f z - expMultiplier q f 0 z) * (A z - expMultiplier q A 0 z))) →
            HasCommensurableExpFreqs
              (fun z ↦ (f z - expMultiplier q f 0 z) * (A z - expMultiplier q A 0 z)) ∧
            ∀ w ∈ expFreqSet q
                (fun z ↦ (f z - expMultiplier q f 0 z) * (A z - expMultiplier q A 0 z)),
              ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₁) ∧
          ∀ {a₀ : ℂ}, expMultiplier q A 0 = (fun _ ↦ a₀) → ∀ {k ℓ : ℕ}, 1 ≤ k → 1 ≤ ℓ →
            (¬ IsExpPolyOfOrderLe (q - 1) (fun z ↦ deriv^[k] f z * deriv^[ℓ] A z)) →
            HasCommensurableExpFreqs (fun z ↦ deriv^[k] f z * deriv^[ℓ] A z) ∧
            ∀ w ∈ expFreqSet q (fun z ↦ deriv^[k] f z * deriv^[ℓ] A z),
              ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₁ := by
  let q := exactExpOrder f
  have hq : 1 ≤ q := hf_tr
  obtain ⟨hdual, ⟨c, hc0, hc_eq⟩, hB_ep, hB_nev, -, hstrong_imp⟩ :=
    dual_and_stronglyDual_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  have hstrong : AreStronglyDualExpPoly f A := hstrong_imp hcomm
  have hA_ord : exactExpOrder A = q := ((areDualExpPoly_def f A).mp hdual).2.2.2.1.symm
  obtain ⟨w₀, hw₀, m, hm1, F, G, hF_ep, hG_ep, hf_sum, hg_sum, hF_ex, hG_ex, hord⟩ :=
    (areStronglyDualExpPoly_iff_exists_sum_pow hq hf hA rfl hA_ord).mp hstrong
  have hf_mem := sum_pow_freq_mem_Icc hq hw₀ hF_ep hf_sum
  have hA_mem := sum_pow_freq_mem_Icc hq (neg_ne_zero.mpr hw₀) hG_ep hg_sum
  have hf_ep : IsExpPolyOfOrderLe q f := isExpPolyOfOrderLe_exactExpOrder hf
  have hA_ep : IsExpPolyOfOrderLe q A := hA_ord ▸ isExpPolyOfOrderLe_exactExpOrder hA
  have hdiff_step : ∀ {a b : ℕ} {v w : ℂ}, a ≤ b → w ≠ 0 → w = (b : ℂ) * v + (a : ℂ) * (-v) →
      ∃ d : ℕ, 1 ≤ d ∧ w = (d : ℂ) * v := by
    intro a b v w hab hw0 heq
    have heq' : w = ((b - a : ℕ) : ℂ) * v := by rw [heq, Nat.cast_sub hab]; ring
    have hd : 1 ≤ b - a := by
      by_contra! hle
      have h0 : b - a = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul] at heq'
      exact hw0 heq'
    exact ⟨b - a, hd, heq'⟩
  refine ⟨hA_ord, hstrong, ⟨c, hc0, hc_eq⟩, hB_ep, hB_nev, w₀, hw₀,
    ⟨m, hm1, F, G, hF_ep, hG_ep, hf_sum, hg_sum, hF_ex, hG_ex, hord⟩,
    fun w hw ↦ let ⟨j, hj, _, hwj⟩ := hf_mem w hw; ⟨j, (Finset.mem_Icc.mp hj).1, hwj⟩,
    fun ν hν ↦ let ⟨i, hi, _, hνi⟩ := hA_mem ν hν; ⟨i, (Finset.mem_Icc.mp hi).1, hνi⟩, ?_⟩
  let f₁ : ℂ → ℂ := fun z ↦ f z - expMultiplier q f 0 z
  let A₁ : ℂ → ℂ := fun z ↦ A z - expMultiplier q A 0 z
  have hf₁_ep : IsExpPolyOfOrderLe q f₁ :=
    hf_ep.sub ((isExpPolyOfOrderLe_expMultiplier hq hf_ep 0).mono (Nat.sub_le q 1))
  have hA₁_ep : IsExpPolyOfOrderLe q A₁ :=
    hA_ep.sub ((isExpPolyOfOrderLe_expMultiplier hq hA_ep 0).mono (Nat.sub_le q 1))
  obtain ⟨hf₁_0, hf₁_freq⟩ := sub_expMultiplier_zero_props hq hf_ep
  obtain ⟨hA₁_0, hA₁_freq⟩ := sub_expMultiplier_zero_props hq hA_ep
  have hsub_mul_subset : ∀ w ∈ expFreqSet q (fun z ↦ f₁ z * A₁ z),
      ∃ u ∈ expFreqSet q f, ∃ v ∈ expFreqSet q A, w = u + v := by
    have hmul := expFreqSet_mul_subset_of_expMultiplier_zero_eq_zero hq hf₁_ep hA₁_ep hf₁_0 hA₁_0
    rwa [hf₁_freq, hA₁_freq] at hmul
  have hderiv_mul_subset : ∀ {a₀ : ℂ}, expMultiplier q A 0 = (fun _ ↦ a₀) →
      ∀ {k ℓ : ℕ}, 1 ≤ k → 1 ≤ ℓ →
      ∀ w ∈ expFreqSet q (fun z ↦ deriv^[k] f z * deriv^[ℓ] A z),
      ∃ u ∈ expFreqSet q f, ∃ v ∈ expFreqSet q A, w = u + v := by
    intro a₀ hA₀ k ℓ hk hℓ
    have hfk_ep : IsExpPolyOfOrderLe q (deriv^[k] f) := by
      rw [← iteratedDeriv_eq_iterate]; exact hf_ep.iteratedDeriv k
    have hAℓ_ep : IsExpPolyOfOrderLe q (deriv^[ℓ] A) := by
      rw [← iteratedDeriv_eq_iterate]; exact hA_ep.iteratedDeriv ℓ
    have hfk_0 : expMultiplier q (deriv^[k] f) 0 = 0 := by
      rw [expMultiplier_iterate_deriv_zero hq hf_ep k, hc_eq]
      exact iterate_deriv_const_eq_zero k c hk
    have hAℓ_0 : expMultiplier q (deriv^[ℓ] A) 0 = 0 := by
      rw [expMultiplier_iterate_deriv_zero hq hA_ep ℓ, hA₀]
      exact iterate_deriv_const_eq_zero ℓ a₀ hℓ
    have hmul := expFreqSet_mul_subset_of_expMultiplier_zero_eq_zero hq hfk_ep hAℓ_ep hfk_0 hAℓ_0
    rwa [expFreqSet_iterate_deriv hq hf_ep k, expFreqSet_iterate_deriv hq hA_ep ℓ] at hmul
  rcases hord with hle | hge
  · refine ⟨w₀, Or.inl rfl, fun hnot ↦ ?_, fun hA₀ k ℓ hk hℓ hnot ↦ ?_⟩
    · refine ⟨(hasCommensurableExpFreqs_sub_mul_sub_of_areStronglyDualExpPoly
        hq hf hA rfl hA_ord hstrong hnot).1, fun w hw ↦ ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := hsub_mul_subset w hw
      obtain ⟨j, hj, hFj, rfl⟩ := hf_mem u hu
      obtain ⟨i, hi, hGi, rfl⟩ := hA_mem v hv
      exact hdiff_step (hle i hi j hj hFj hGi) (Finset.ne_of_mem_erase hw) rfl
    · refine ⟨(hasCommensurableExpFreqs_iterate_deriv_mul_of_areStronglyDualExpPoly
        hq hf hA rfl hA_ord hstrong hc_eq hA₀ hk hℓ hnot).1, fun w hw ↦ ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := hderiv_mul_subset hA₀ hk hℓ w hw
      obtain ⟨j, hj, hFj, rfl⟩ := hf_mem u hu
      obtain ⟨i, hi, hGi, rfl⟩ := hA_mem v hv
      exact hdiff_step (hle i hi j hj hFj hGi) (Finset.ne_of_mem_erase hw) rfl
  · refine ⟨-w₀, Or.inr rfl, fun hnot ↦ ?_, fun hA₀ k ℓ hk hℓ hnot ↦ ?_⟩
    · refine ⟨(hasCommensurableExpFreqs_sub_mul_sub_of_areStronglyDualExpPoly
        hq hf hA rfl hA_ord hstrong hnot).1, fun w hw ↦ ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := hsub_mul_subset w hw
      obtain ⟨j, hj, hFj, rfl⟩ := hf_mem u hu
      obtain ⟨i, hi, hGi, rfl⟩ := hA_mem v hv
      exact hdiff_step (hge i hi j hj hFj hGi) (Finset.ne_of_mem_erase hw)
        (by rw [add_comm, neg_neg])
    · refine ⟨(hasCommensurableExpFreqs_iterate_deriv_mul_of_areStronglyDualExpPoly
        hq hf hA rfl hA_ord hstrong hc_eq hA₀ hk hℓ hnot).1, fun w hw ↦ ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := hderiv_mul_subset hA₀ hk hℓ w hw
      obtain ⟨j, hj, hFj, rfl⟩ := hf_mem u hu
      obtain ⟨i, hi, hGi, rfl⟩ := hA_mem v hv
      exact hdiff_step (hge i hi j hj hFj hGi) (Finset.ne_of_mem_erase hw)
        (by rw [add_comm, neg_neg])

end Papers.arxiv_2101_12473
