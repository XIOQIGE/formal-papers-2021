/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Farmer, "Strong multiplicity one
   for the Selberg class", arXiv:2101.02771, https://arxiv.org/abs/2101.02771, DOI:
   https://doi.org/10.1112/mtk.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02771.EulerProductBounds
public import Papers.arxiv_2101_02771.ZeroAgreement

import PaperLib.NumberTheory.Analytic.DirichletMoment
import Mathlib.Algebra.Order.Chebyshev

/-!
# Dirichlet-Side Explicit-Formula Difference Bounds

Pointwise decomposition, $L^2$ mean-value bound, and oscillatory integral isolation for
$D_F(t, L, \mu) - D_G(t, L, \mu)$ in Michael Farmer, *"Strong multiplicity one for the Selberg
class"* (`arXiv:2101.02771`, Section 3), proved under standard Lean axioms:

1. **Prime-square Dirichlet sums** (`primeSqDirichletPlus`, `primeSqDirichletMinus`,
   `primeSqDirichletMinus_eq_star`): conjugate prime-square sums isolating the leading
   contribution in $L(D_F(t, L, \mu) - D_G(t, L, \mu))$.
2. **Pointwise decomposition** (`norm_mul_dirichletTerm_sub_le`):
   $\|L(D_F(t, L, \mu) - D_G(t, L, \mu))\| \le C + 2\|S_+\| + 2\|S_-\|$ (Section 3).
3. **$L^2$ mean-value bound** (`intervalIntegral_norm_mul_dirichletTerm_sub_sq_le`):
   $\int_T^{2T} \|L(D_F(t, L, \mu) - D_G(t, L, \mu))\|^2\,dt \ll_{F,G,\varepsilon}
   T + A_\varepsilon(L)$ (eq. (11)).
4. **Oscillatory integral isolation** (`norm_intervalIntegral_mul_dirichletTerm_sub_le`):
   $\|\int_T^{2T} L m^{it} (D_F(t, L, \mu) - D_G(t, L, \mu))\,dt -
   T \frac{\Lambda_F(m) - \Lambda_G(m)}{m^{1/2}} g_\mu(\log m / L)\| \ll_{F,G,m,\varepsilon}
   A_\varepsilon(L)$ (eq. (16)).

## Main declarations

- `Papers.«arxiv-2101.02771».primeSqDirichletPlus`, `primeSqDirichletMinus`,
  `primeSqDirichletMinus_eq_star`
- `Papers.«arxiv-2101.02771».norm_mul_dirichletTerm_sub_le`
- `Papers.«arxiv-2101.02771».intervalIntegral_norm_mul_dirichletTerm_sub_sq_le`
- `Papers.«arxiv-2101.02771».norm_intervalIntegral_mul_dirichletTerm_sub_le`

## Source correspondence

- `main.tex` (`arXiv:2101.02771`):
  - Section 3 (eq. (11), eq. (16)): `primeSqDirichletPlus`,
    `primeSqDirichletMinus`, `norm_mul_dirichletTerm_sub_le`,
    `intervalIntegral_norm_mul_dirichletTerm_sub_sq_le`,
    `norm_intervalIntegral_mul_dirichletTerm_sub_le`.
-/

public section

namespace Papers.arxiv_2101_02771

open Complex Filter MeasureTheory Set Topology SelbergClass
open scoped BigOperators

noncomputable section

/-! ### Difference Bounds for $L(D_F(t, L, \mu) - D_G(t, L, \mu))$
(Section 3, eq. (11), eq. (16)) -/

/-- Plus-frequency prime-square sum
$\sum_{p \le e^{L/2}} \frac{a_F(p^2) - a_G(p^2)}{p^{1 + 2it}} g_\mu(2\log p / L) \log p$
(Section 3). -/
@[expose] def primeSqDirichletPlus (F G : SelbergLFunction) (t L μ : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Iic ⌊Real.exp (L / 2)⌋₊).filter Nat.Prime, ((F.coeff (p ^ 2) - G.coeff (p ^ 2)) /
        ((p : ℂ) ^ ((1 : ℂ) + 2 * Complex.I * (t : ℂ)))) *
      ((farmerKernel μ (2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ)

/-- Definitional expansion of `primeSqDirichletPlus F G t L μ`. -/
theorem primeSqDirichletPlus_def (F G : SelbergLFunction) (t L μ : ℝ) :
    primeSqDirichletPlus F G t L μ = ∑ p ∈ (Finset.Iic ⌊Real.exp (L / 2)⌋₊).filter Nat.Prime,
        ((F.coeff (p ^ 2) - G.coeff (p ^ 2)) / ((p : ℂ) ^ ((1 : ℂ) + 2 * Complex.I * (t : ℂ)))) *
          ((farmerKernel μ (2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ) := rfl

/-- Minus-frequency prime-square sum
$\sum_{p \le e^{L/2}} \frac{\overline{a_F(p^2)} - \overline{a_G(p^2)}}{p^{1 - 2it}}
g_\mu(-2\log p / L) \log p$ (Section 3). -/
@[expose] def primeSqDirichletMinus (F G : SelbergLFunction) (t L μ : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Iic ⌊Real.exp (L / 2)⌋₊).filter Nat.Prime,
    ((starRingEnd ℂ (F.coeff (p ^ 2)) - starRingEnd ℂ (G.coeff (p ^ 2))) /
        ((p : ℂ) ^ ((1 : ℂ) - 2 * Complex.I * (t : ℂ)))) *
      ((farmerKernel μ (-2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ)

/-- Definitional expansion of `primeSqDirichletMinus F G t L μ`. -/
theorem primeSqDirichletMinus_def (F G : SelbergLFunction) (t L μ : ℝ) :
    primeSqDirichletMinus F G t L μ = ∑ p ∈ (Finset.Iic ⌊Real.exp (L / 2)⌋₊).filter Nat.Prime,
        ((starRingEnd ℂ (F.coeff (p ^ 2)) - starRingEnd ℂ (G.coeff (p ^ 2))) /
            ((p : ℂ) ^ ((1 : ℂ) - 2 * Complex.I * (t : ℂ)))) *
          ((farmerKernel μ (-2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ) := rfl

private lemma star_nat_cpow {n : ℕ} (hn : 0 < n) (z : ℂ) :
    starRingEnd ℂ ((n : ℂ) ^ z) = (n : ℂ) ^ (starRingEnd ℂ z) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_conj,
    map_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
    Complex.conj_ofReal]

/-- Conjugate relation between `primeSqDirichletMinus` and `primeSqDirichletPlus`. -/
theorem primeSqDirichletMinus_eq_star (F G : SelbergLFunction) (t L μ : ℝ) :
    primeSqDirichletMinus F G t L μ = starRingEnd ℂ (primeSqDirichletPlus F G t L μ) := by
  rw [primeSqDirichletMinus_def, primeSqDirichletPlus_def, map_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
  have hker : farmerKernel μ (-2 * Real.log (p : ℝ) / L) =
      farmerKernel μ (2 * Real.log (p : ℝ) / L) := by
    rw [show -2 * Real.log (p : ℝ) / L = -(2 * Real.log (p : ℝ) / L) by ring, farmerKernel_neg]
  rw [map_mul, map_div₀, map_sub, star_nat_cpow hp_pos, hker, Complex.conj_ofReal]
  congr 3
  simp only [map_add, map_one, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring

private lemma nat_sq_cpow {p : ℕ} (hp : 0 < p) (z : ℂ) :
    ((p ^ 2 : ℕ) : ℂ) ^ z = (p : ℂ) ^ (2 * z) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hp20 : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 hp.ne')
  rw [Complex.cpow_def_of_ne_zero hp20, Complex.cpow_def_of_ne_zero hp0,
    ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg _), ← Complex.ofReal_log (Nat.cast_nonneg _),
    Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring_nf

private def dirichletDiffSummand (F G : SelbergLFunction) (t L μ : ℝ) (m : ℕ) : ℂ :=
  (vonMangoldtDiff F G m / ((m : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
      (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ) +
    (starRingEnd ℂ (vonMangoldtDiff F G m) / ((m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
      (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ)

private lemma mul_dirichletTerm_sub_eq_sum {F G : SelbergLFunction} (t : ℝ) {L μ : ℝ}
    (hL : 4 ≤ L) :
    (L : ℂ) * (dirichletTerm F t L μ - dirichletTerm G t L μ) =
      ∑ m ∈ Finset.Icc 2 ⌊Real.exp L⌋₊, dirichletDiffSummand F G t L μ m := by
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hvanish : ∀ (H : SelbergLFunction) (m : ℕ), m ∉ Finset.Icc 2 ⌊Real.exp L⌋₊ →
      (H.genVonMangoldt m / ((m : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
          (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ) +
        (starRingEnd ℂ (H.genVonMangoldt m) / ((m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
          (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ) = 0 := fun H m hm ↦ by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm2 | hm_hi
    · interval_cases m <;> simp [H.genVonMangoldt_zero, H.genVonMangoldt_one]
    · have hexp_lt : Real.exp L < (m : ℝ) := Nat.lt_of_floor_lt hm_hi
      have hm_pos : (0 : ℝ) < (m : ℝ) := (Real.exp_pos L).trans hexp_lt
      have hlog_gt : L < Real.log (m : ℝ) := (Real.lt_log_iff_exp_lt hm_pos).mpr hexp_lt
      have hdiv_gt : 1 < Real.log (m : ℝ) / L := (one_lt_div (by linarith)).mpr hlog_gt
      have hk1 : farmerKernel μ (Real.log (m : ℝ) / L) = 0 :=
        farmerKernel_eq_zero_of_one_lt_abs (hdiv_gt.trans_le (le_abs_self _))
      have hk2 : farmerKernel μ (-Real.log (m : ℝ) / L) = 0 := by
        rw [show -Real.log (m : ℝ) / L = -(Real.log (m : ℝ) / L) by ring, farmerKernel_neg]
        exact farmerKernel_eq_zero_of_one_lt_abs (hdiv_gt.trans_le (le_abs_self _))
      simp [hk1, hk2]
  rw [dirichletTerm_def, dirichletTerm_def, ← mul_sub, ← mul_assoc, mul_one_div_cancel hL0,
    one_mul, tsum_eq_sum (hvanish F), tsum_eq_sum (hvanish G), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [dirichletDiffSummand]; rw [vonMangoldtDiff_def, map_sub]; ring

private lemma exists_abs_farmerKernel_le :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ (μ x : ℝ), 3 ≤ μ → |farmerKernel μ x| ≤ C_g := by
  obtain ⟨_, C_g, _, hCg_pos, hCg⟩ := exists_bounds_farmerKernelNorm
  refine ⟨C_g, hCg_pos, fun μ x hμ ↦ ?_⟩; rw [abs_of_nonneg (farmerKernel_nonneg hμ x)]
  exact (farmerKernel_le_zero hμ x).trans (by rw [farmerKernel_zero]; exact (hCg μ hμ).2)

private lemma summable_thin_prime_coeff_sq_log_div {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p) :
    Summable fun p : ℕ ↦
      if p.Prime then ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ * Real.log (p : ℝ) / (p : ℝ) else 0 := by
  classical
  obtain ⟨CF, hCF⟩ := hF.ramanujan (1 / 8) (by norm_num)
  obtain ⟨CG, hCG⟩ := hG.ramanujan (1 / 8) (by norm_num)
  let C : ℝ := ((max CF 0) ^ 2 + (max CG 0) ^ 2) * 8
  refine ((summable_thin_prime_rpow hE (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith [hE.1])).mul_left C).of_nonneg_of_le (fun p ↦ by
      split_ifs with hp
      · have := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ p); positivity
      · exact le_rfl) fun p ↦ ?_
  by_cases hp : p.Prime
  · simp only [hp, ↓reduceIte]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    by_cases hpE : p ∈ E
    · rw [Set.indicator_of_mem (⟨hp, hpE⟩ : p ∈ {n : ℕ | n.Prime ∧ n ∈ E})]
      have hsq : ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ ≤
          ((max CF 0) ^ 2 + (max CG 0) ^ 2) * (p : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : ‖F.coeff p‖ ^ 2 ≤ (max CF 0) ^ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
          calc ‖F.coeff p‖ ^ 2 ≤ (max CF 0 * (p : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ((hCF p hp.one_lt.le).trans
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) 2
            _ = (max CF 0) ^ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
                rw [mul_pow, rpow_eighth_sq_eq hp_pos.le]
        have h2 : ‖G.coeff p‖ ^ 2 ≤ (max CG 0) ^ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
          calc ‖G.coeff p‖ ^ 2 ≤ (max CG 0 * (p : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ((hCG p hp.one_lt.le).trans
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) 2
            _ = (max CG 0) ^ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
                rw [mul_pow, rpow_eighth_sq_eq hp_pos.le]
        calc ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ ≤ ‖F.coeff p ^ 2‖ + ‖G.coeff p ^ 2‖ :=
              norm_sub_le (F.coeff p ^ 2) (G.coeff p ^ 2)
          _ = ‖F.coeff p‖ ^ 2 + ‖G.coeff p‖ ^ 2 := by rw [norm_pow, norm_pow]
          _ ≤ ((max CF 0) ^ 2 + (max CG 0) ^ 2) * (p : ℝ) ^ (1 / 4 : ℝ) := by linarith
      have hlog := log_le_eight_rpow_eighth hp_pos
      calc ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ * Real.log (p : ℝ) / (p : ℝ)
          ≤ (((max CF 0) ^ 2 + (max CG 0) ^ 2) * (p : ℝ) ^ (1 / 4 : ℝ)) *
              (8 * (p : ℝ) ^ (1 / 8 : ℝ)) / (p : ℝ) := by gcongr
        _ = C * ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) * (p : ℝ) ^ (-1 : ℝ)) := by
            dsimp only [C]; rw [div_eq_mul_inv, ← Real.rpow_neg_one (p : ℝ)]; ring
        _ = C * (p : ℝ) ^ (-(5 / 8 : ℝ)) := by
            rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 2; norm_num
        _ ≤ C * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by norm_num))
              (by positivity)
    · rw [Set.indicator_of_notMem (show p ∉ {n : ℕ | n.Prime ∧ n ∈ E} from fun h ↦ hpE h.2),
        hagree p hp hpE, sub_self, norm_zero, zero_mul, zero_div, mul_zero]
  · simp only [hp, ↓reduceIte]
    exact mul_nonneg (by dsimp only [C]; positivity)
      (Set.indicator_nonneg (fun _ _ ↦ by positivity) p)

private lemma primeSqSet_image_subset (L : ℝ) :
    ((Finset.Iic ⌊Real.exp (L / 2)⌋₊).filter Nat.Prime).image (fun p ↦ p ^ 2) ⊆
      Finset.Icc 2 ⌊Real.exp L⌋₊ := by
  intro m hm; rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  have hp' := Finset.mem_filter.mp hp
  refine Finset.mem_Icc.mpr ⟨(hp'.2.two_le).trans (Nat.le_self_pow (by omega) p), Nat.le_floor ?_⟩
  have hp_le : (p : ℝ) ≤ Real.exp (L / 2) :=
    (by exact_mod_cast Finset.mem_Iic.mp hp'.1 : (p : ℝ) ≤ ⌊Real.exp (L / 2)⌋₊).trans
      (Nat.floor_le (Real.exp_nonneg _))
  calc ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
    _ ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 2
    _ = Real.exp L := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma not_primeSq_of_mem_sdiff {L : ℝ} {m : ℕ}
    (hm : m ∈ Finset.Icc 2 ⌊Real.exp L⌋₊ \
      ((Finset.Iic ⌊Real.exp (L / 2)⌋₊).filter Nat.Prime).image (fun p ↦ p ^ 2)) :
    ∀ p : ℕ, p.Prime → m ≠ p ^ 2 := by
  have hm_mem := Finset.mem_sdiff.mp hm
  intro p hp heq
  refine hm_mem.2 (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_Iic.mpr (Nat.le_floor ?_), hp⟩, heq.symm⟩)
  have hm_r : (m : ℝ) ≤ Real.exp L :=
    (by exact_mod_cast (Finset.mem_Icc.mp hm_mem.1).2 : (m : ℝ) ≤ ⌊Real.exp L⌋₊).trans
      (Nat.floor_le (Real.exp_nonneg L))
  have hsq_le : (p : ℝ) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := by
    calc (p : ℝ) ^ 2 = ((p ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ = (m : ℝ) := by rw [← heq]
      _ ≤ Real.exp L := hm_r
      _ = (Real.exp (L / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos (L / 2)).le hsq_le

private lemma vonMangoldtDiff_prime_sq_eq {F G : SelbergLFunction} (hF : F.IsSelbergClass)
    (hG : G.IsSelbergClass) {p : ℕ} (hp : p.Prime) :
    vonMangoldtDiff F G (p ^ 2) =
      (2 * (F.coeff (p ^ 2) - G.coeff (p ^ 2)) - (F.coeff p ^ 2 - G.coeff p ^ 2)) *
        (Real.log (p : ℝ) : ℂ) := by
  rw [vonMangoldtDiff_def, F.genVonMangoldt_def, G.genVonMangoldt_def,
    logDerivCoeff_prime_sq_eq hF hp, logDerivCoeff_prime_sq_eq hG hp,
    Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private lemma sum_sdiff_primeSq_vonMangoldtDiff_le {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    (L : ℝ) :
    ∑ m ∈ Finset.Icc 2 ⌊Real.exp L⌋₊ \
        ((Finset.Iic ⌊Real.exp (L / 2)⌋₊).filter Nat.Prime).image (fun p ↦ p ^ 2),
        ‖vonMangoldtDiff F G m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (∑' n, ({k : ℕ | k.Prime}.indicator
        (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-(1 / 2 : ℝ)))) n) +
      (∑' n, ({k : ℕ | IsPrimePow k ∧ ¬ k.Prime ∧ ∀ p : ℕ, p.Prime → k ≠ p ^ 2}.indicator
        (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-(1 / 2 : ℝ)))) n) := by
  classical
  have hsum_p := summable_vonMangoldtDiff_prime hF hG hE hagree
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith [hE.1])
  have hsum_3 := summable_vonMangoldtDiff_prime_pow_ge_three hF hG (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)
  rw [← hsum_p.tsum_add hsum_3]
  refine (Finset.sum_le_sum fun m hm ↦ ?_).trans ((hsum_p.add hsum_3).sum_le_tsum _ fun _ _ ↦
    add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
      (Set.indicator_nonneg (fun _ _ ↦ by positivity) _))
  by_cases hpp : IsPrimePow m
  · by_cases hp : m.Prime
    · rw [Set.indicator_of_mem hp]
      exact le_add_of_nonneg_right (Set.indicator_nonneg
        (f := fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-(1 / 2 : ℝ)))
        (fun _ _ ↦ by positivity) m)
    · rw [Set.indicator_of_mem (show m ∈ {k : ℕ | IsPrimePow k ∧ ¬ k.Prime ∧
          ∀ p : ℕ, p.Prime → k ≠ p ^ 2} from ⟨hpp, hp, not_primeSq_of_mem_sdiff hm⟩)]
      exact le_add_of_nonneg_left (Set.indicator_nonneg
        (f := fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-(1 / 2 : ℝ)))
        (fun _ _ ↦ by positivity) m)
  · have hv0 : vonMangoldtDiff F G m = 0 := by
      simp [vonMangoldtDiff_def, hF.genVonMangoldt_eq_zero_of_not_isPrimePow hpp,
        hG.genVonMangoldt_eq_zero_of_not_isPrimePow hpp]
    rw [hv0, norm_zero, zero_mul]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) m)
      (Set.indicator_nonneg (fun _ _ ↦ by positivity) m)

/-- Pointwise decomposition of $L(D_F(t, L, \mu) - D_G(t, L, \mu))$ (Section 3). -/
theorem norm_mul_dirichletTerm_sub_le {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t L μ : ℝ), 4 ≤ L → 3 ≤ μ →
      ‖(L : ℂ) * (dirichletTerm F t L μ - dirichletTerm G t L μ)‖ ≤
        C + 2 * ‖primeSqDirichletPlus F G t L μ‖ + 2 * ‖primeSqDirichletMinus F G t L μ‖ := by
  classical
  obtain ⟨C_g, hCg_pos, hCg⟩ := exists_abs_farmerKernel_le
  have hsum_sqE := summable_thin_prime_coeff_sq_log_div hF hG hE hagree
  let T₁ : ℝ := ∑' n, ({k : ℕ | k.Prime}.indicator
    (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-(1 / 2 : ℝ)))) n
  let T₃ : ℝ := ∑' n, ({k : ℕ | IsPrimePow k ∧ ¬ k.Prime ∧ ∀ p : ℕ, p.Prime → k ≠ p ^ 2}.indicator
    (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-(1 / 2 : ℝ)))) n
  let T_E : ℝ := ∑' p, if p.Prime then
    ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ * Real.log (p : ℝ) / (p : ℝ) else 0
  let C : ℝ := 2 * C_g * (T₁ + T₃ + T_E) + 1
  have hC_pos : 0 < C := by
    have hT1 : 0 ≤ T₁ := tsum_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    have hT3 : 0 ≤ T₃ := tsum_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    have hTE : 0 ≤ T_E := tsum_nonneg fun p ↦ by
      split_ifs with hp
      · have := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ p); positivity
      · exact le_rfl
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun t L μ hL hμ ↦ ?_⟩; rw [mul_dirichletTerm_sub_eq_sum t hL]
  let S_sq := (Finset.Iic ⌊Real.exp (L / 2)⌋₊).filter Nat.Prime
  rw [← Finset.sum_sdiff (primeSqSet_image_subset L),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.pow_left_injective two_ne_zero h)]
  have hsq_split : ∑ p ∈ S_sq, dirichletDiffSummand F G t L μ (p ^ 2) =
      2 * primeSqDirichletPlus F G t L μ + 2 * primeSqDirichletMinus F G t L μ -
      (∑ p ∈ S_sq,
        (((F.coeff p ^ 2 - G.coeff p ^ 2) / ((p : ℂ) ^ ((1 : ℂ) + 2 * Complex.I * (t : ℂ)))) *
            ((farmerKernel μ (2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ) +
          ((starRingEnd ℂ (F.coeff p ^ 2 - G.coeff p ^ 2)) /
              ((p : ℂ) ^ ((1 : ℂ) - 2 * Complex.I * (t : ℂ)))) *
            ((farmerKernel μ (-2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ))) := by
    rw [primeSqDirichletPlus_def, primeSqDirichletMinus_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hlam := vonMangoldtDiff_prime_sq_eq hF hG hp_pr
    have hcp1 : ((p ^ 2 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) =
        (p : ℂ) ^ ((1 : ℂ) + 2 * Complex.I * (t : ℂ)) := by
      rw [nat_sq_cpow hp_pr.pos]; congr 1; ring
    have hcp2 : ((p ^ 2 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
        (p : ℂ) ^ ((1 : ℂ) - 2 * Complex.I * (t : ℂ)) := by
      rw [nat_sq_cpow hp_pr.pos]; congr 1; ring
    have hlog2 : Real.log ((p ^ 2 : ℕ) : ℝ) / L = 2 * Real.log (p : ℝ) / L := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, mul_div_assoc]
    have hlog2n : -Real.log ((p ^ 2 : ℕ) : ℝ) / L = -2 * Real.log (p : ℝ) / L := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]; ring
    dsimp only [dirichletDiffSummand]
    rw [hlam, hcp1, hcp2, hlog2, hlog2n]
    simp only [map_mul, map_sub, map_ofNat, Complex.conj_ofReal]; push_cast; ring
  have hsq_rem_le : ‖∑ p ∈ S_sq,
        (((F.coeff p ^ 2 - G.coeff p ^ 2) / ((p : ℂ) ^ ((1 : ℂ) + 2 * Complex.I * (t : ℂ)))) *
            ((farmerKernel μ (2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ) +
          ((starRingEnd ℂ (F.coeff p ^ 2 - G.coeff p ^ 2)) /
              ((p : ℂ) ^ ((1 : ℂ) - 2 * Complex.I * (t : ℂ)))) *
            ((farmerKernel μ (-2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ))‖ ≤
      2 * C_g * T_E := by
    dsimp only [T_E]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left (hsum_sqE.sum_le_tsum S_sq fun p _ ↦ by
        split_ifs with hp'
        · have := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le : (1 : ℝ) ≤ p); positivity
        · exact le_rfl) (by positivity)).trans_eq' (Finset.mul_sum _ _ _)))
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    simp only [hp_pr, ↓reduceIte]
    refine (norm_add_le _ _).trans ?_
    have hre1 : ((1 : ℂ) + 2 * Complex.I * (t : ℂ)).re = 1 := by simp
    have hre2 : ((1 : ℂ) - 2 * Complex.I * (t : ℂ)).re = 1 := by simp
    rw [norm_mul, norm_div, norm_cpow_nat_eq_rpow hp_pr.pos, hre1, Real.rpow_one,
      norm_mul, norm_div, norm_cpow_nat_eq_rpow hp_pr.pos, hre2, Real.rpow_one]
    simp only [Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hlog_nn]
    have hk1 := hCg μ (2 * Real.log (p : ℝ) / L) hμ
    have hk2 := hCg μ (-2 * Real.log (p : ℝ) / L) hμ
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
    calc ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ / (p : ℝ) *
            (|farmerKernel μ (2 * Real.log (p : ℝ) / L)| * Real.log (p : ℝ)) +
          ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ / (p : ℝ) *
            (|farmerKernel μ (-2 * Real.log (p : ℝ) / L)| * Real.log (p : ℝ))
        ≤ ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ / (p : ℝ) * (C_g * Real.log (p : ℝ)) +
            ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ / (p : ℝ) * (C_g * Real.log (p : ℝ)) := by gcongr
      _ = 2 * C_g * (‖F.coeff p ^ 2 - G.coeff p ^ 2‖ * Real.log (p : ℝ) / (p : ℝ)) := by ring
  have hrest_le : ‖∑ m ∈ Finset.Icc 2 ⌊Real.exp L⌋₊ \ S_sq.image (fun p ↦ p ^ 2),
        dirichletDiffSummand F G t L μ m‖ ≤ 2 * C_g * (T₁ + T₃) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m hm ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left (sum_sdiff_primeSq_vonMangoldtDiff_le hF hG hE hagree L)
        (by positivity)).trans_eq' (Finset.mul_sum _ _ _)))
    have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).1; omega
    dsimp only [dirichletDiffSummand]
    refine (norm_add_le _ _).trans ?_
    have hre1 : ((1 / 2 : ℂ) + Complex.I * (t : ℂ)).re = 1 / 2 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      norm_num
    have hre2 : ((1 / 2 : ℂ) - Complex.I * (t : ℂ)).re = 1 / 2 := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero]
      norm_num
    rw [norm_mul, norm_div, norm_cpow_nat_eq_rpow hm_pos, hre1,
      norm_mul, norm_div, norm_cpow_nat_eq_rpow hm_pos, hre2, div_eq_mul_inv,
      ← Real.rpow_neg (Nat.cast_nonneg (α := ℝ) m)]
    have hdiv2 : ‖starRingEnd ℂ (vonMangoldtDiff F G m)‖ / (m : ℝ) ^ (1 / 2 : ℝ) =
        ‖vonMangoldtDiff F G m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_conj, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg (α := ℝ) m)]
    rw [hdiv2]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hk1 := hCg μ (Real.log (m : ℝ) / L) hμ
    have hk2 := hCg μ (-Real.log (m : ℝ) / L) hμ
    calc ‖vonMangoldtDiff F G m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
            |farmerKernel μ (Real.log (m : ℝ) / L)| +
          ‖vonMangoldtDiff F G m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
            |farmerKernel μ (-Real.log (m : ℝ) / L)|
        ≤ ‖vonMangoldtDiff F G m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) * C_g +
            ‖vonMangoldtDiff F G m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) * C_g := by gcongr
      _ = 2 * C_g * (‖vonMangoldtDiff F G m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
  calc ‖∑ m ∈ Finset.Icc 2 ⌊Real.exp L⌋₊ \ S_sq.image (fun p ↦ p ^ 2),
          dirichletDiffSummand F G t L μ m +
        ∑ p ∈ S_sq, dirichletDiffSummand F G t L μ (p ^ 2)‖
      ≤ ‖∑ m ∈ Finset.Icc 2 ⌊Real.exp L⌋₊ \ S_sq.image (fun p ↦ p ^ 2),
            dirichletDiffSummand F G t L μ m‖ +
          ‖∑ p ∈ S_sq, dirichletDiffSummand F G t L μ (p ^ 2)‖ := norm_add_le _ _
    _ ≤ 2 * C_g * (T₁ + T₃) + (2 * ‖primeSqDirichletPlus F G t L μ‖ +
          2 * ‖primeSqDirichletMinus F G t L μ‖ + 2 * C_g * T_E) := by
        rw [hsq_split]
        let rem := ∑ p ∈ S_sq,
          (((F.coeff p ^ 2 - G.coeff p ^ 2) / ((p : ℂ) ^ ((1 : ℂ) + 2 * Complex.I * (t : ℂ)))) *
              ((farmerKernel μ (2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ) +
            ((starRingEnd ℂ (F.coeff p ^ 2 - G.coeff p ^ 2)) /
                ((p : ℂ) ^ ((1 : ℂ) - 2 * Complex.I * (t : ℂ)))) *
              ((farmerKernel μ (-2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ))
        change _ +
            ‖2 * primeSqDirichletPlus F G t L μ + 2 * primeSqDirichletMinus F G t L μ - rem‖ ≤ _
        have htri : ‖2 * primeSqDirichletPlus F G t L μ + 2 * primeSqDirichletMinus F G t L μ -
            rem‖ ≤
            2 * ‖primeSqDirichletPlus F G t L μ‖ + 2 * ‖primeSqDirichletMinus F G t L μ‖ +
              ‖rem‖ := by
          calc ‖2 * primeSqDirichletPlus F G t L μ + 2 * primeSqDirichletMinus F G t L μ - rem‖
              ≤ ‖2 * primeSqDirichletPlus F G t L μ +
                  2 * primeSqDirichletMinus F G t L μ‖ + ‖rem‖ := norm_sub_le _ _
            _ ≤ ‖2 * primeSqDirichletPlus F G t L μ‖ +
                  ‖2 * primeSqDirichletMinus F G t L μ‖ + ‖rem‖ := by
                gcongr; exact norm_add_le _ _
            _ = 2 * ‖primeSqDirichletPlus F G t L μ‖ +
                  2 * ‖primeSqDirichletMinus F G t L μ‖ + ‖rem‖ := by
                simp only [norm_mul, Complex.norm_ofNat]
        exact add_le_add hrest_le (htri.trans (by gcongr))
    _ ≤ C + 2 * ‖primeSqDirichletPlus F G t L μ‖ + 2 * ‖primeSqDirichletMinus F G t L μ‖ := by
        dsimp only [C]; linarith

private lemma exists_poly_sq_mul_auxGrowth_le (isCase1 : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 4 ≤ L →
      (L + 2) * (L / 2) * auxGrowth isCase1 (ε / 4) (L / 2) ≤ C * auxGrowth isCase1 ε L := by
  cases isCase1
  · let η : ℝ := 3 * ε / 32
    have hη : 0 < η := by dsimp only [η]; linarith
    refine ⟨η⁻¹ ^ 4 + 1, by positivity, fun L hL ↦ ?_⟩
    rw [auxGrowth_def, auxGrowth_def]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hL_pos : 0 < L := by linarith
    have hlog4 : 2 * Real.log 2 ≤ Real.log L := by
      calc 2 * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log L := Real.log_le_log (by norm_num) (by norm_num; linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_half : (1 / 2) * Real.log L ≤ Real.log (L / 2) := by
      rw [Real.log_div hL_pos.ne' two_ne_zero]; linarith
    have hlog_half_pos : 0 < Real.log (L / 2) := Real.log_pos (by linarith)
    have hexp1 : Real.exp ((ε / 4) * (L / 2) / Real.log (L / 2)) ≤
        Real.exp ((ε / 4) * L / Real.log L) := by
      refine Real.exp_le_exp.mpr ?_
      calc (ε / 4) * (L / 2) / Real.log (L / 2) ≤ (ε / 4) * (L / 2) / ((1 / 2) * Real.log L) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) (by linarith))
              hlog_half
        _ = (ε / 4) * L / Real.log L := by ring
    have hlog_sqrt : Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by
      simpa using log_le_inv_mul_rpow hL_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hpoly_exp : (L + 2) * (L / 2) ≤ η⁻¹ ^ 4 * Real.exp ((3 * ε / 4) * L / Real.log L) := by
      have h1 : (η * L ^ (1 / 2 : ℝ)) ^ 4 ≤ Real.exp ((3 * ε / 4) * L / Real.log L) := by
        calc (η * L ^ (1 / 2 : ℝ)) ^ 4 ≤ (Real.exp (η * L ^ (1 / 2 : ℝ))) ^ 4 :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (η * L ^ (1 / 2 : ℝ))]) 4
          _ = Real.exp (4 * η * L ^ (1 / 2 : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          _ ≤ Real.exp ((3 * ε / 4) * L / Real.log L) := by
              refine Real.exp_le_exp.mpr ?_
              rw [le_div_iff₀ (by linarith)]
              have hL_eq : L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hL_pos]; norm_num
              calc 4 * η * L ^ (1 / 2 : ℝ) * Real.log L
                  ≤ 4 * η * L ^ (1 / 2 : ℝ) * (2 * L ^ (1 / 2 : ℝ)) := by gcongr
                _ = (3 * ε / 4) * (L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) := by dsimp only [η]; ring
                _ = (3 * ε / 4) * L := by rw [← hL_eq]
      have hL2 : (L + 2) * (L / 2) ≤ (L ^ (1 / 2 : ℝ)) ^ 4 := by
        have hL_eq : L = (L ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast (L ^ (1 / 2 : ℝ)), ← Real.rpow_mul hL_pos.le]; norm_num
        nlinarith [sq_nonneg L]
      calc (L + 2) * (L / 2) ≤ η⁻¹ ^ 4 * (η * L ^ (1 / 2 : ℝ)) ^ 4 := by
            rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hη.ne', one_pow, one_mul]
            exact hL2
        _ ≤ η⁻¹ ^ 4 * Real.exp ((3 * ε / 4) * L / Real.log L) := by gcongr
    calc (L + 2) * (L / 2) * Real.exp ((ε / 4) * (L / 2) / Real.log (L / 2))
        ≤ (η⁻¹ ^ 4 * Real.exp ((3 * ε / 4) * L / Real.log L)) *
            Real.exp ((ε / 4) * L / Real.log L) := by gcongr
      _ = η⁻¹ ^ 4 * Real.exp (ε * L / Real.log L) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (η⁻¹ ^ 4 + 1) * Real.exp (ε * L / Real.log L) := by
          nlinarith [Real.exp_pos (ε * L / Real.log L)]
  · let η : ℝ := 7 * ε / 16
    have hη : 0 < η := by dsimp only [η]; linarith
    refine ⟨η⁻¹ ^ 2 + 1, by positivity, fun L hL ↦ ?_⟩
    rw [auxGrowth_def, auxGrowth_def]; simp only [↓reduceIte]
    have hpoly : (L + 2) * (L / 2) ≤ η⁻¹ ^ 2 * Real.exp ((7 * ε / 8) * L) := by
      have h1 : (η * L) ^ 2 ≤ Real.exp ((7 * ε / 8) * L) := by
        calc (η * L) ^ 2 ≤ (Real.exp (η * L)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (η * L)]) 2
          _ = Real.exp ((7 * ε / 8) * L) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; dsimp only [η]; ring
      calc (L + 2) * (L / 2) ≤ η⁻¹ ^ 2 * (η * L) ^ 2 := by
            rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hη.ne', one_pow, one_mul]
            nlinarith
        _ ≤ η⁻¹ ^ 2 * Real.exp ((7 * ε / 8) * L) := by gcongr
    calc (L + 2) * (L / 2) * Real.exp ((ε / 4) * (L / 2))
        ≤ (η⁻¹ ^ 2 * Real.exp ((7 * ε / 8) * L)) * Real.exp ((ε / 4) * (L / 2)) := by gcongr
      _ = η⁻¹ ^ 2 * Real.exp (ε * L) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (η⁻¹ ^ 2 + 1) * Real.exp (ε * L) := by nlinarith [Real.exp_pos (ε * L)]

private lemma intervalIntegral_norm_primeSq_subsum_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {M : ℕ} (hM : ∀ p ∈ s, p ≤ M) (hM_pos : 0 < M) (c₀ : ℕ → ℂ)
    (c : ℕ → ℝ → ℂ)
    (hc_eq : ∀ p ∈ s, ∀ t : ℝ, c p t = c₀ p * (p : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))))
    {T : ℝ} (hT_nn : 0 ≤ T) :
    ∫ t in T..(2 * T), ‖∑ p ∈ s, c p t‖ ^ 2 ≤
      (1 / 2) * (2 * T + 2 * Real.pi * (M : ℝ)) * ∑ p ∈ s, ‖c₀ p‖ ^ 2 := by
  have h2T_le : 2 * T ≤ 4 * T := by linarith
  have hsub2 : ∫ t in T..(2 * T), ‖∑ p ∈ s, c p t‖ ^ 2 =
      (1 / 2) * ∫ θ in (2 * T)..(4 * T),
        ‖∑ p ∈ s, c₀ p * (p : ℂ) ^ (-(Complex.I * (θ : ℂ)))‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ ‖∑ p ∈ s, c₀ p * (p : ℂ) ^ (-(Complex.I * (θ : ℂ)))‖ ^ 2)
      (a := T) (b := 2 * T) (by norm_num : (2 : ℝ) ≠ 0)
    have heq_f : ∀ t : ℝ, ‖∑ p ∈ s, c p t‖ ^ 2 =
        ‖∑ p ∈ s, c₀ p * (p : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ)))‖ ^ 2 := fun t ↦ by
      congr 2; exact Finset.sum_congr rfl fun p hp ↦ hc_eq p hp t
    simp_rw [heq_f]; rw [hcomp, show 2 * (2 * T) = 4 * T by ring]; norm_num
  have hmv := AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le
    (s := s) (q := 1) (M := M) hs hM hM_pos c₀ h2T_le
  simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one] at hmv
  rw [hsub2]
  exact (mul_le_mul_of_nonneg_left hmv (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

/-- $L^2$ mean-value bound for $L(D_F(t, L, \mu) - D_G(t, L, \mu))$ (eq. (11)). -/
theorem intervalIntegral_norm_mul_dirichletTerm_sub_sq_le {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    (isCase1 : Bool) (hReg : isCase1 = false → HasPrimeSquareMeanBound F G) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {ε : ℝ}, 0 < ε → ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (T L μ : ℝ), 4 ≤ T → 4 ≤ L → 3 ≤ μ →
        ∫ t in T..(2 * T), ‖(L : ℂ) * (dirichletTerm F t L μ - dirichletTerm G t L μ)‖ ^ 2 ≤
          C₁ * T + C₂ * auxGrowth isCase1 ε L := by
  obtain ⟨C₀, hC₀_pos, hpt⟩ := norm_mul_dirichletTerm_sub_le hF hG hE hagree
  obtain ⟨C_g, hCg_pos, hCg⟩ := exists_abs_farmerKernel_le
  obtain ⟨CF2, hCF2⟩ := hF.ramanujan (1 / 16) (by norm_num)
  obtain ⟨CG2, hCG2⟩ := hG.ramanujan (1 / 16) (by norm_num)
  let C_low : ℝ := (C_g ^ 2 * ((max CF2 0 + max CG2 0) ^ 2 * 64)) *
    ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hC_low_nn : 0 ≤ C_low := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  let C₁ : ℝ := 2 * C₀ ^ 2 + 32 * (2 + 2 * Real.pi) * C_low + 1
  refine ⟨C₁, by positivity, fun {ε} hε ↦ ?_⟩
  obtain ⟨C_gr, hCgr_pos, hgr⟩ := exists_primeSquareMeanSum_le_auxGrowth hF hG isCase1 hReg
    (by linarith : 0 < ε / 4)
  obtain ⟨C_ab, hCab_pos, hab⟩ := exists_poly_sq_mul_auxGrowth_le isCase1 hε
  let C₂ : ℝ := 32 * (4 + 4 * Real.pi) * C_g ^ 2 * C_gr * C_ab + 1
  refine ⟨C₂, by positivity, fun T L μ hT hL hμ ↦ ?_⟩
  have hT_le : T ≤ 2 * T := by linarith
  have hcont_c : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      Continuous fun t : ℝ ↦ ∑ p ∈ s,
        ((F.coeff (p ^ 2) - G.coeff (p ^ 2)) / ((p : ℂ) ^ ((1 : ℂ) + 2 * Complex.I * (t : ℂ)))) *
          ((farmerKernel μ (2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ) := fun s hs ↦
    continuous_finset_sum' s fun p hp ↦
      (continuous_const.div (continuous_const.cpow (by fun_prop)
        (fun _ ↦ Or.inl (by simp only [Complex.natCast_re]; exact Nat.cast_pos.mpr (hs p hp).pos)))
        (fun _ ↦ Complex.cpow_ne_zero_iff.mpr
          (Or.inl (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero (hs p hp)))))).mul continuous_const
  have hcont_D : Continuous fun t : ℝ ↦
      ‖(L : ℂ) * (dirichletTerm F t L μ - dirichletTerm G t L μ)‖ ^ 2 := by
    have : (fun t : ℝ ↦ ‖(L : ℂ) * (dirichletTerm F t L μ - dirichletTerm G t L μ)‖ ^ 2) =
        fun t : ℝ ↦ ‖∑ m ∈ Finset.Icc 2 ⌊Real.exp L⌋₊, dirichletDiffSummand F G t L μ m‖ ^ 2 :=
      funext fun t ↦ by rw [mul_dirichletTerm_sub_eq_sum t hL]
    rw [this]
    refine (continuous_finset_sum' _ fun m hm ↦ ?_).norm.pow 2
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
    have hm_re : 0 < (m : ℂ).re := by
      simp only [Complex.natCast_re, Nat.cast_pos]; have := (Finset.mem_Icc.mp hm).1; omega
    dsimp only [dirichletDiffSummand]
    exact Continuous.add
      ((continuous_const.div (continuous_const.cpow (by fun_prop) (fun _ ↦ Or.inl hm_re))
        (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hm0))).mul continuous_const)
      ((continuous_const.div (continuous_const.cpow (by fun_prop) (fun _ ↦ Or.inl hm_re))
        (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hm0))).mul continuous_const)
  let S_L := (Finset.Iic ⌊Real.exp (L / 2)⌋₊).filter Nat.Prime
  let c : ℕ → ℝ → ℂ := fun p t ↦ ((F.coeff (p ^ 2) - G.coeff (p ^ 2)) /
        ((p : ℂ) ^ ((1 : ℂ) + 2 * Complex.I * (t : ℂ)))) *
      ((farmerKernel μ (2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ)
  let c₀ : ℕ → ℂ := fun p ↦ ((F.coeff (p ^ 2) - G.coeff (p ^ 2)) / (p : ℂ)) *
      ((farmerKernel μ (2 * Real.log (p : ℝ) / L) * Real.log (p : ℝ) : ℝ) : ℂ)
  have hc_eq : ∀ p : ℕ, p.Prime → ∀ t : ℝ,
      c p t = c₀ p * (p : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))) := fun p hp t ↦ by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero hp); dsimp only [c, c₀]
    rw [show (1 : ℂ) + 2 * Complex.I * (t : ℂ) = (1 : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) by
          push_cast; ring,
        Complex.cpow_add _ _ hp0, Complex.cpow_one, Complex.cpow_neg]
    ring
  let S_low := S_L.filter (· ≤ ⌊T⌋₊)
  let S_high := S_L.filter (fun p ↦ ⌊T⌋₊ < p)
  have hS_split : ∀ t : ℝ, primeSqDirichletPlus F G t L μ =
      (∑ p ∈ S_low, c p t) + (∑ p ∈ S_high, c p t) := fun t ↦ by
    rw [primeSqDirichletPlus_def]
    have hnot : ∀ p : ℕ, ¬ p ≤ ⌊T⌋₊ ↔ ⌊T⌋₊ < p := fun _ ↦ not_le
    simpa only [c, S_L, S_low, S_high, Finset.filter_congr_decidable, hnot] using
      (Finset.sum_filter_add_sum_filter_not S_L (· ≤ ⌊T⌋₊) (fun p ↦ c p t)).symm
  have hpt_sq : ∀ t : ℝ, ‖(L : ℂ) * (dirichletTerm F t L μ - dirichletTerm G t L μ)‖ ^ 2 ≤
        2 * C₀ ^ 2 + 64 * ‖∑ p ∈ S_low, c p t‖ ^ 2 + 64 * ‖∑ p ∈ S_high, c p t‖ ^ 2 := fun t ↦ by
    have h1 := hpt t L μ hL hμ
    rw [primeSqDirichletMinus_eq_star, Complex.norm_conj] at h1
    have h2 : ‖primeSqDirichletPlus F G t L μ‖ ^ 2 ≤
        2 * ‖∑ p ∈ S_low, c p t‖ ^ 2 + 2 * ‖∑ p ∈ S_high, c p t‖ ^ 2 := by
      have htri : ‖primeSqDirichletPlus F G t L μ‖ ≤
          ‖∑ p ∈ S_low, c p t‖ + ‖∑ p ∈ S_high, c p t‖ := by
        rw [hS_split t]; exact norm_add_le _ _
      nlinarith [norm_nonneg (primeSqDirichletPlus F G t L μ), norm_nonneg (∑ p ∈ S_low, c p t),
        norm_nonneg (∑ p ∈ S_high, c p t),
        sq_nonneg (‖∑ p ∈ S_low, c p t‖ - ‖∑ p ∈ S_high, c p t‖)]
    nlinarith [norm_nonneg ((L : ℂ) * (dirichletTerm F t L μ - dirichletTerm G t L μ)),
      norm_nonneg (primeSqDirichletPlus F G t L μ),
      sq_nonneg (C₀ - 4 * ‖primeSqDirichletPlus F G t L μ‖)]
  have hlow_int : ∫ t in T..(2 * T), ‖∑ p ∈ S_low, c p t‖ ^ 2 ≤
      (1 / 2) * (2 + 2 * Real.pi) * C_low * T := by
    have hM_pos : 0 < ⌊T⌋₊ := Nat.floor_pos.mpr (by linarith)
    have hmv := intervalIntegral_norm_primeSq_subsum_le S_low
      (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2) hM_pos c₀ c
      (fun p hp t ↦ hc_eq p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 t)
      (T := T) (by linarith)
    have hsum_c₀ : ∑ p ∈ S_low, ‖c₀ p‖ ^ 2 ≤ C_low := by
      have hsum32 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (3 / 2 : ℝ))
      dsimp only [C_low]; rw [← tsum_mul_left]
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
        ((hsum32.mul_left (C_g ^ 2 * ((max CF2 0 + max CG2 0) ^ 2 * 64))).sum_le_tsum S_low
          fun _ _ ↦ by positivity)
      have hp_pr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have hdiff_sq : ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 ≤
          (max CF2 0 + max CG2 0) ^ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ≤
            (max CF2 0 + max CG2 0) * (p : ℝ) ^ (1 / 8 : ℝ) := by
          have hrp : ((p ^ 2 : ℕ) : ℝ) ^ (1 / 16 : ℝ) = (p : ℝ) ^ (1 / 8 : ℝ) := by
            rw [nat_rpow_eq_rpow_mul]; congr 1; push_cast; ring
          have ha : ‖F.coeff (p ^ 2)‖ ≤ max CF2 0 * (p : ℝ) ^ (1 / 8 : ℝ) :=
            ((hCF2 _ (Nat.one_le_pow 2 p hp_pr.pos)).trans_eq (by rw [hrp])).trans
              (mul_le_mul_of_nonneg_right (le_max_left CF2 0) (by positivity))
          have hb : ‖G.coeff (p ^ 2)‖ ≤ max CG2 0 * (p : ℝ) ^ (1 / 8 : ℝ) :=
            ((hCG2 _ (Nat.one_le_pow 2 p hp_pr.pos)).trans_eq (by rw [hrp])).trans
              (mul_le_mul_of_nonneg_right (le_max_left CG2 0) (by positivity))
          exact (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
        calc ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2
            ≤ ((max CF2 0 + max CG2 0) * (p : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = (max CF2 0 + max CG2 0) ^ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
              rw [mul_pow, rpow_eighth_sq_eq hp_pos.le]
      dsimp only [c₀]
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)),
        mul_pow, div_pow]
      calc (‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) ^ 2) *
              (|farmerKernel μ (2 * Real.log (p : ℝ) / L)| * Real.log (p : ℝ)) ^ 2
          ≤ (((max CF2 0 + max CG2 0) ^ 2 * (p : ℝ) ^ (1 / 4 : ℝ)) / (p : ℝ) ^ 2) *
              (C_g * (8 * (p : ℝ) ^ (1 / 8 : ℝ))) ^ 2 := by
            have hk := hCg μ (2 * Real.log (p : ℝ) / L) hμ
            have hlog1 := log_le_eight_rpow_eighth hp_pos
            gcongr
        _ = C_g ^ 2 * ((max CF2 0 + max CG2 0) ^ 2 * 64) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            have hp2 : (p : ℝ) ^ 2 = (p : ℝ) ^ (2 : ℝ) := by norm_cast
            rw [mul_pow, mul_pow, rpow_eighth_sq_eq hp_pos.le, hp2, div_eq_mul_inv,
              ← Real.rpow_neg hp_pos.le, ← Real.rpow_neg hp_pos.le]
            have hpow_comb : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) *
                (p : ℝ) ^ (1 / 4 : ℝ) = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; norm_num
            calc (max CF2 0 + max CG2 0) ^ 2 * (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) *
                  (C_g ^ 2 * (8 ^ 2 * (p : ℝ) ^ (1 / 4 : ℝ)))
                = C_g ^ 2 * ((max CF2 0 + max CG2 0) ^ 2 * 64) *
                    ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ)) := by
                  ring
              _ = C_g ^ 2 * ((max CF2 0 + max CG2 0) ^ 2 * 64) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
                  rw [hpow_comb]
    have hfl_le : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (by linarith)
    have hsum_nn : 0 ≤ ∑ p ∈ S_low, ‖c₀ p‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∫ t in T..(2 * T), ‖∑ p ∈ S_low, c p t‖ ^ 2
        ≤ (1 / 2) * (2 * T + 2 * Real.pi * (⌊T⌋₊ : ℝ)) * ∑ p ∈ S_low, ‖c₀ p‖ ^ 2 := hmv
      _ ≤ (1 / 2) * (2 * T + 2 * Real.pi * T) * C_low := by
          have : 0 ≤ 2 * T + 2 * Real.pi * (⌊T⌋₊ : ℝ) := by
            nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) ⌊T⌋₊]
          gcongr
      _ = (1 / 2) * (2 + 2 * Real.pi) * C_low * T := by ring
  let J_max : ℕ := Nat.log 2 ⌊Real.exp (L / 2)⌋₊ + 1
  let shellSet : ℕ → Finset ℕ := fun j ↦ S_high.filter (fun p ↦ Nat.log 2 p = j)
  have hJ_le : (J_max : ℝ) ≤ L + 2 := by
    have hN_pos : 0 < ⌊Real.exp (L / 2)⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp (by linarith))
    have h2pow : ((2 : ℝ) ^ (Nat.log 2 ⌊Real.exp (L / 2)⌋₊ : ℝ)) ≤ Real.exp (L / 2) := by
      rw [Real.rpow_natCast]
      have h1 : ((2 ^ Nat.log 2 ⌊Real.exp (L / 2)⌋₊ : ℕ) : ℝ) ≤ (⌊Real.exp (L / 2)⌋₊ : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hN_pos.ne'
      push_cast at h1; exact h1.trans (Nat.floor_le (Real.exp_nonneg _))
    have hlog_le : (Nat.log 2 ⌊Real.exp (L / 2)⌋₊ : ℝ) * Real.log 2 ≤ L / 2 := by
      have := Real.log_le_log (Real.rpow_pos_of_pos two_pos _) h2pow
      rwa [Real.log_rpow two_pos, Real.log_exp] at this
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have : (Nat.log 2 ⌊Real.exp (L / 2)⌋₊ : ℝ) ≤ L := by nlinarith
    dsimp only [J_max]; push_cast; linarith
  have hhigh_int : ∫ t in T..(2 * T), ‖∑ p ∈ S_high, c p t‖ ^ 2 ≤
      (1 / 2) * (4 + 4 * Real.pi) * C_g ^ 2 * C_gr * C_ab * auxGrowth isCase1 ε L := by
    have hpart : ∀ t : ℝ, ∑ p ∈ S_high, c p t =
        ∑ j ∈ Finset.range J_max, ∑ p ∈ shellSet j, c p t := fun t ↦ by
      rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        hij ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2))]
      congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, shellSet, Finset.mem_filter]
      refine ⟨fun hp ↦ ⟨Nat.log 2 p, Nat.lt_succ_of_le (Nat.log_mono_right
        (Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)), hp, rfl⟩,
        fun ⟨_, _, hp, _⟩ ↦ hp⟩
    have hshell_bound : ∀ j ∈ Finset.range J_max,
        ∫ t in T..(2 * T), ‖∑ p ∈ shellSet j, c p t‖ ^ 2 ≤
          (1 / 2) * (4 + 4 * Real.pi) * C_g ^ 2 * (L / 2) *
            ∑ p ∈ shellSet j, ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) *
              Real.log (p : ℝ) := fun j _ ↦ by
      by_cases hemp : (shellSet j).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hemp
        have hp₀_hi : ⌊T⌋₊ < p₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).2
        have hp₀_log : Nat.log 2 p₀ = j := (Finset.mem_filter.mp hp₀).2
        have hp₀_lt : p₀ < 2 ^ (j + 1) := hp₀_log ▸ Nat.lt_pow_succ_log_self one_lt_two p₀
        have hT_lt_2j : T < ((2 ^ (j + 1) : ℕ) : ℝ) := by
          have h1 : T < (p₀ : ℝ) := (Nat.lt_floor_add_one T).trans_le (by exact_mod_cast hp₀_hi)
          have h2 : (p₀ : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hp₀_lt
          linarith
        have hmv := intervalIntegral_norm_primeSq_subsum_le (shellSet j)
          (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hp).1).1).2)
          (fun p hp ↦ ((Finset.mem_filter.mp hp).2 ▸ Nat.lt_pow_succ_log_self one_lt_two p).le)
          (pow_pos zero_lt_two _) c₀ c
          (fun p hp t ↦ hc_eq p (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hp).1).1).2 t)
          (T := T) (by linarith)
        have hpref : 2 * T + 2 * Real.pi * ((2 ^ (j + 1) : ℕ) : ℝ) ≤
            (4 + 4 * Real.pi) * ((2 ^ j : ℕ) : ℝ) := by
          have h2j1 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
          nlinarith [Real.pi_pos]
        have hsum_term : ((2 ^ j : ℕ) : ℝ) * ∑ p ∈ shellSet j, ‖c₀ p‖ ^ 2 ≤
            C_g ^ 2 * (L / 2) * ∑ p ∈ shellSet j,
              ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) * Real.log (p : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_sh := Finset.mem_filter.mp hp
          have hp_SL := Finset.mem_filter.mp (Finset.mem_filter.mp hp_sh.1).1
          have hp_pr : p.Prime := hp_SL.2
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
          have hp_ge_2j : ((2 ^ j : ℕ) : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast hp_sh.2 ▸ Nat.pow_log_le_self 2 hp_pr.ne_zero
          have hlog_le_half : Real.log (p : ℝ) ≤ L / 2 := by
            have hp_exp : (p : ℝ) ≤ Real.exp (L / 2) :=
              (by exact_mod_cast Finset.mem_Iic.mp hp_SL.1 : (p : ℝ) ≤ ⌊Real.exp (L / 2)⌋₊).trans
                (Nat.floor_le (Real.exp_nonneg _))
            exact (Real.log_le_log hp_pos hp_exp).trans_eq (Real.log_exp _)
          dsimp only [c₀]
          rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)),
            mul_pow, div_pow]
          have hk := hCg μ (2 * Real.log (p : ℝ) / L) hμ
          calc ((2 ^ j : ℕ) : ℝ) * ((‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) ^ 2) *
                  (|farmerKernel μ (2 * Real.log (p : ℝ) / L)| * Real.log (p : ℝ)) ^ 2)
              ≤ (p : ℝ) * ((‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) ^ 2) *
                  (C_g * Real.log (p : ℝ)) ^ 2) := by gcongr
            _ = C_g ^ 2 * Real.log (p : ℝ) *
                  (‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) * Real.log (p : ℝ)) := by
                field_simp [hp_pos.ne']
            _ ≤ C_g ^ 2 * (L / 2) *
                  (‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) * Real.log (p : ℝ)) := by
                gcongr
        have hsum_nn : 0 ≤ ∑ p ∈ shellSet j, ‖c₀ p‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith [Real.pi_pos]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
    have hpt_shell : ∀ t : ℝ, ‖∑ p ∈ S_high, c p t‖ ^ 2 ≤
        (J_max : ℝ) * ∑ j ∈ Finset.range J_max, ‖∑ p ∈ shellSet j, c p t‖ ^ 2 := fun t ↦ by
      rw [hpart t]
      calc ‖∑ j ∈ Finset.range J_max, ∑ p ∈ shellSet j, c p t‖ ^ 2
          ≤ (∑ j ∈ Finset.range J_max, ‖∑ p ∈ shellSet j, c p t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ ((Finset.range J_max).card : ℝ) *
              ∑ j ∈ Finset.range J_max, ‖∑ p ∈ shellSet j, c p t‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ = (J_max : ℝ) * ∑ j ∈ Finset.range J_max, ‖∑ p ∈ shellSet j, c p t‖ ^ 2 := by simp
    have hsum_shells_le : ∑ j ∈ Finset.range J_max,
        ∑ p ∈ shellSet j, ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) * Real.log (p : ℝ) ≤
        primeSquareMeanSum F G (L / 2) := by
      rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        hij ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)),
        primeSquareMeanSum_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun q hq _ ↦ ?_
      · rcases Finset.mem_biUnion.mp hp with ⟨_, _, hp'⟩
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).1
      · have := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_lt.le :
          (1 : ℝ) ≤ q); positivity
    have hcont_high : Continuous fun t : ℝ ↦ ‖∑ p ∈ S_high, c p t‖ ^ 2 :=
      (hcont_c S_high fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2).norm.pow 2
    have hcont_sh : ∀ j ∈ Finset.range J_max,
        Continuous fun t : ℝ ↦ ‖∑ p ∈ shellSet j, c p t‖ ^ 2 :=
      fun j _ ↦ (hcont_c (shellSet j) fun p hp ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2).norm.pow 2
    have hint_mono := intervalIntegral.integral_mono_on hT_le
      (hcont_high.intervalIntegrable (μ := volume) _ _)
      ((Continuous.mul continuous_const
        (continuous_finset_sum_real _ hcont_sh)).intervalIntegrable (μ := volume) _ _)
      fun t _ ↦ hpt_shell t
    change ∫ u in T..(2 * T), ‖∑ p ∈ S_high, c p u‖ ^ 2 ≤
      ∫ u in T..(2 * T), (J_max : ℝ) * ∑ j ∈ Finset.range J_max, ‖∑ p ∈ shellSet j, c p u‖ ^ 2
      at hint_mono
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun j hj ↦ (hcont_sh j hj).intervalIntegrable _ _]
      at hint_mono
    calc ∫ t in T..(2 * T), ‖∑ p ∈ S_high, c p t‖ ^ 2 ≤ (J_max : ℝ) * ∑ j ∈ Finset.range J_max,
            ∫ t in T..(2 * T), ‖∑ p ∈ shellSet j, c p t‖ ^ 2 := hint_mono
      _ ≤ (L + 2) * ((1 / 2) * (4 + 4 * Real.pi) * C_g ^ 2 * (L / 2) *
            primeSquareMeanSum F G (L / 2)) := by
          refine mul_le_mul hJ_le ((Finset.sum_le_sum hshell_bound).trans ?_)
            (Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg hT_le fun _ _ ↦
              sq_nonneg _)
            (by linarith)
          rw [← Finset.mul_sum]; gcongr
      _ = (1 / 2) * (4 + 4 * Real.pi) * C_g ^ 2 *
            ((L + 2) * (L / 2) * primeSquareMeanSum F G (L / 2)) := by ring
      _ ≤ (1 / 2) * (4 + 4 * Real.pi) * C_g ^ 2 *
            ((L + 2) * (L / 2) * (C_gr * auxGrowth isCase1 (ε / 4) (L / 2))) := by
          gcongr; exact hgr (L / 2) (by linarith)
      _ = (1 / 2) * (4 + 4 * Real.pi) * C_g ^ 2 * C_gr *
            ((L + 2) * (L / 2) * auxGrowth isCase1 (ε / 4) (L / 2)) := by ring
      _ ≤ (1 / 2) * (4 + 4 * Real.pi) * C_g ^ 2 * C_gr * (C_ab * auxGrowth isCase1 ε L) :=
          mul_le_mul_of_nonneg_left (hab L hL) (by positivity)
      _ = (1 / 2) * (4 + 4 * Real.pi) * C_g ^ 2 * C_gr * C_ab * auxGrowth isCase1 ε L := by ring
  have hcont_low2 : Continuous fun t : ℝ ↦ ‖∑ p ∈ S_low, c p t‖ ^ 2 :=
    (hcont_c S_low fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2).norm.pow 2
  have hcont_high2 : Continuous fun t : ℝ ↦ ‖∑ p ∈ S_high, c p t‖ ^ 2 :=
    (hcont_c S_high fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2).norm.pow 2
  have hint_total := intervalIntegral.integral_mono_on hT_le
    (hcont_D.intervalIntegrable (μ := volume) _ _)
    ((Continuous.add (Continuous.add continuous_const (Continuous.mul continuous_const hcont_low2))
      (Continuous.mul continuous_const hcont_high2)).intervalIntegrable (μ := volume) _ _)
    fun t _ ↦ hpt_sq t
  change ∫ t in T..(2 * T), ‖(L : ℂ) * (dirichletTerm F t L μ - dirichletTerm G t L μ)‖ ^ 2 ≤
    ∫ t in T..(2 * T), 2 * C₀ ^ 2 + 64 * ‖∑ p ∈ S_low, c p t‖ ^ 2 + 64 * ‖∑ p ∈ S_high, c p t‖ ^ 2
    at hint_total
  have hint_rhs : ∫ t in T..(2 * T),
        2 * C₀ ^ 2 + 64 * ‖∑ p ∈ S_low, c p t‖ ^ 2 + 64 * ‖∑ p ∈ S_high, c p t‖ ^ 2 =
      (2 * T - T) * (2 * C₀ ^ 2) +
        64 * (∫ t in T..(2 * T), ‖∑ p ∈ S_low, c p t‖ ^ 2) +
        64 * (∫ t in T..(2 * T), ‖∑ p ∈ S_high, c p t‖ ^ 2) := by
    have h_iadd1 := intervalIntegral.integral_add
      (a := T) (b := 2 * T) (μ := volume)
      (f := fun t ↦ 2 * C₀ ^ 2 + 64 * ‖∑ p ∈ S_low, c p t‖ ^ 2)
      (g := fun t ↦ 64 * ‖∑ p ∈ S_high, c p t‖ ^ 2)
      ((Continuous.add continuous_const
        (Continuous.mul continuous_const hcont_low2)).intervalIntegrable _ _)
      ((Continuous.mul continuous_const hcont_high2).intervalIntegrable _ _)
    have h_iadd2 := intervalIntegral.integral_add
      (a := T) (b := 2 * T) (μ := volume)
      (f := fun _ : ℝ ↦ 2 * C₀ ^ 2)
      (g := fun t ↦ 64 * ‖∑ p ∈ S_low, c p t‖ ^ 2)
      intervalIntegrable_const
      ((Continuous.mul continuous_const hcont_low2).intervalIntegrable _ _)
    calc ∫ t in T..(2 * T),
            2 * C₀ ^ 2 + 64 * ‖∑ p ∈ S_low, c p t‖ ^ 2 + 64 * ‖∑ p ∈ S_high, c p t‖ ^ 2
        = (∫ t in T..(2 * T), 2 * C₀ ^ 2 + 64 * ‖∑ p ∈ S_low, c p t‖ ^ 2) +
            ∫ t in T..(2 * T), 64 * ‖∑ p ∈ S_high, c p t‖ ^ 2 := h_iadd1
      _ = ((∫ _ in T..(2 * T), (2 * C₀ ^ 2 : ℝ)) +
            ∫ t in T..(2 * T), 64 * ‖∑ p ∈ S_low, c p t‖ ^ 2) +
            ∫ t in T..(2 * T), 64 * ‖∑ p ∈ S_high, c p t‖ ^ 2 := by rw [h_iadd2]
      _ = (2 * T - T) * (2 * C₀ ^ 2) +
            64 * (∫ t in T..(2 * T), ‖∑ p ∈ S_low, c p t‖ ^ 2) +
            64 * (∫ t in T..(2 * T), ‖∑ p ∈ S_high, c p t‖ ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hint_rhs] at hint_total
  have haux_nn : 0 ≤ auxGrowth isCase1 ε L := by
    rw [auxGrowth_def]; split_ifs <;> exact Real.exp_nonneg _
  dsimp only [C₁, C₂]
  have h2TT : 2 * T - T = T := by ring
  rw [h2TT] at hint_total
  have hC0_nn : 0 ≤ C₀ := hC₀_pos.le
  have hCg_nn : 0 ≤ C_g := hCg_pos.le
  have hCgr_nn : 0 ≤ C_gr := hCgr_pos.le
  have hCab_nn : 0 ≤ C_ab := hCab_pos.le
  calc ∫ t in T..(2 * T), ‖(L : ℂ) * (dirichletTerm F t L μ - dirichletTerm G t L μ)‖ ^ 2
      ≤ T * (2 * C₀ ^ 2) + 64 * ((1 / 2) * (2 + 2 * Real.pi) * C_low * T) +
          64 * ((1 / 2) * (4 + 4 * Real.pi) * C_g ^ 2 * C_gr * C_ab * auxGrowth isCase1 ε L) := by
        nlinarith [Real.pi_pos, hlow_int, hhigh_int]
    _ = (2 * C₀ ^ 2 + 32 * (2 + 2 * Real.pi) * C_low) * T +
          32 * (4 + 4 * Real.pi) * C_g ^ 2 * C_gr * C_ab * auxGrowth isCase1 ε L := by ring
    _ ≤ (2 * C₀ ^ 2 + 32 * (2 + 2 * Real.pi) * C_low + 1) * T +
          (32 * (4 + 4 * Real.pi) * C_g ^ 2 * C_gr * C_ab + 1) * auxGrowth isCase1 ε L := by
        nlinarith [hT, haux_nn]

private lemma norm_intervalIntegral_exp_I_mul_le {a T : ℝ} (ha : a ≠ 0) :
    ‖∫ t in T..(2 * T), Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))‖ ≤ 2 / |a| := by
  have hia : Complex.I * (a : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
  have hderiv : ∀ t ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) / (Complex.I * (a : ℂ)))
        (Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (a : ℂ) * (x : ℂ)) (Complex.I * (a : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (a : ℂ))
    simpa [mul_div_cancel_right₀ _ hia] using
      ((Complex.hasDerivAt_exp _).comp t h1).div_const (Complex.I * (a : ℂ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← sub_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg a)
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre1 : (Complex.I * (a : ℂ) * ((2 * T : ℝ) : ℂ)).re = 0 := by simp
  have hre2 : (Complex.I * (a : ℂ) * (T : ℂ)).re = 0 := by simp
  rw [hre1, hre2, Real.exp_zero]; norm_num

private lemma inv_abs_log_sub_log_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hne : m ≠ n) :
    1 / |Real.log (m : ℝ) - Real.log (n : ℝ)| ≤ max (4 * (m : ℝ)) (2 / Real.log 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases lt_or_ge (2 * m) n with hgt | hle
  · have h2m_le : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt.le
    have hlog_ge : Real.log 2 ≤ |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
      have h1 : Real.log 2 + Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
        rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hm_pos.ne']
        exact Real.log_le_log (by positivity) h2m_le
      rw [abs_sub_comm]
      exact (by linarith : Real.log 2 ≤ Real.log (n : ℝ) - Real.log (m : ℝ)).trans (le_abs_self _)
    exact ((one_div_le_one_div_of_le hlog2_pos hlog_ge).trans
      (div_le_div_of_nonneg_right (by norm_num) hlog2_pos.le)).trans (le_max_right _ _)
  · let x : ℝ := min (m : ℝ) (n : ℝ)
    let y : ℝ := max (m : ℝ) (n : ℝ)
    have hx_ge2 : 2 ≤ x := le_min (by exact_mod_cast hm) (by exact_mod_cast hn)
    have hxy : x < y := min_lt_max.mpr (Nat.cast_injective.ne hne)
    have hy_le : y ≤ 2 * (m : ℝ) := max_le (by linarith) (by exact_mod_cast hle)
    have hyx_ge1 : 1 ≤ y - x := by
      rcases lt_or_gt_of_ne hne with hmn | hnm
      · have : x = (m : ℝ) ∧ y = (n : ℝ) :=
          ⟨min_eq_left (by exact_mod_cast hmn.le), max_eq_right (by exact_mod_cast hmn.le)⟩
        have h1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
        rw [this.1, this.2]; linarith
      · have : x = (n : ℝ) ∧ y = (m : ℝ) :=
          ⟨min_eq_right (by exact_mod_cast hnm.le), max_eq_left (by exact_mod_cast hnm.le)⟩
        have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ m)
        rw [this.1, this.2]; linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f := Real.log) (f' := Inv.inv) hxy
      (Real.continuousOn_log.mono fun z hz ↦ ne_of_gt (by linarith [hz.1]))
      fun z hz ↦ Real.hasDerivAt_log (ne_of_gt (by linarith [hz.1]))
    have hc_pos : 0 < c := by linarith [hc.1]
    have hm_rpos : 0 < (m : ℝ) := by positivity
    have hlog_ge : 1 / (2 * (m : ℝ)) ≤ |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
      have hlog_yx : 1 / (2 * (m : ℝ)) ≤ Real.log y - Real.log x := by
        have hsub_ne : y - x ≠ 0 := by linarith
        rw [eq_div_iff hsub_ne] at hslope
        have hcinv : 1 / (2 * (m : ℝ)) ≤ c⁻¹ :=
          (one_div_le_one_div_of_le hc_pos (hc.2.le.trans hy_le)).trans_eq (one_div c)
        have h1 : 1 / (2 * (m : ℝ)) * 1 ≤ c⁻¹ * (y - x) :=
          mul_le_mul hcinv hyx_ge1 zero_le_one (by positivity)
        linarith
      rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
      · have : x = (m : ℝ) ∧ y = (n : ℝ) := ⟨min_eq_left hmn, max_eq_right hmn⟩
        rw [this.1, this.2] at hlog_yx; rw [abs_sub_comm]; exact hlog_yx.trans (le_abs_self _)
      · have : x = (n : ℝ) ∧ y = (m : ℝ) := ⟨min_eq_right hnm, max_eq_left hnm⟩
        rw [this.1, this.2] at hlog_yx; exact hlog_yx.trans (le_abs_self _)
    exact ((one_div_le_one_div_of_le (by positivity) hlog_ge).trans_eq
      (one_div_one_div _)).trans ((by linarith : 2 * (m : ℝ) ≤ 4 * (m : ℝ)).trans (le_max_left _
        _))

private lemma sum_harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith
    linarith

private lemma cpow_I_mul_div_cpow_half_pm_I {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (σ : ℝ)
    (a : ℂ) (k : ℂ) (t : ℝ) :
    (m : ℂ) ^ (Complex.I * (t : ℂ)) *
        ((a / ((n : ℂ) ^ ((1 / 2 : ℂ) + (σ : ℂ) * Complex.I * (t : ℂ)))) * k) =
      ((a / ((n : ℂ) ^ (1 / 2 : ℂ))) * k) *
        Complex.exp (Complex.I * ((Real.log (m : ℝ) - σ * Real.log (n : ℝ) : ℝ) : ℂ) *
          (t : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Complex.cpow_add _ _ hn0, div_mul_eq_div_div,
    div_eq_mul_inv _ ((n : ℂ) ^ ((σ : ℂ) * Complex.I * (t : ℂ))),
    Complex.cpow_def_of_ne_zero hm0,
    show (n : ℂ) ^ ((σ : ℂ) * Complex.I * (t : ℂ)) =
        Complex.exp (Complex.log (n : ℂ) * ((σ : ℂ) * Complex.I * (t : ℂ))) from
      Complex.cpow_def_of_ne_zero hn0 _,
    ← Complex.exp_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg m), ← Complex.ofReal_log (Nat.cast_nonneg n)]
  have hexp :
      Complex.exp (Complex.I * ((Real.log (m : ℝ) - σ * Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) =
      Complex.exp ((Real.log (m : ℝ) : ℂ) * (Complex.I * (t : ℂ))) *
        Complex.exp (-((Real.log (n : ℝ) : ℂ) * ((σ : ℂ) * Complex.I * (t : ℂ)))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

private lemma sum_Icc_vonMangoldtDiff_le {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    (isCase1 : Bool) (hReg : isCase1 = false → HasPrimeSquareMeanBound F G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_fin C_sq : ℝ, 0 ≤ C_fin ∧ 0 < C_sq ∧ ∀ L : ℝ, 4 ≤ L →
      ∑ n ∈ Finset.Icc 2 ⌊Real.exp L⌋₊,
        ‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      C_fin + C_sq * auxGrowth isCase1 ε L := by
  classical
  obtain ⟨C_gr, hCgr_pos, hgr⟩ := exists_primeSquareMeanSum_le_auxGrowth hF hG isCase1 hReg
    (by linarith : 0 < ε / 4)
  obtain ⟨C_ab, hCab_pos, hab⟩ := exists_poly_sq_mul_auxGrowth_le isCase1 hε
  have hsum_sqE := summable_thin_prime_coeff_sq_log_div hF hG hE hagree
  let T_E : ℝ :=
    ∑' p : ℕ, if p.Prime then ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ * Real.log (p : ℝ) / (p : ℝ) else 0
  let C_fin : ℝ := (∑' n, ({k : ℕ | k.Prime}.indicator
        (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-(1 / 2 : ℝ)))) n) +
      (∑' n, ({k : ℕ | IsPrimePow k ∧ ¬ k.Prime ∧ ∀ p : ℕ, p.Prime → k ≠ p ^ 2}.indicator
        (fun k ↦ ‖vonMangoldtDiff F G k‖ * (k : ℝ) ^ (-(1 / 2 : ℝ)))) n) + T_E
  have hCfin_nn : 0 ≤ C_fin := add_nonneg (add_nonneg
    (tsum_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
    (tsum_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _))
    (tsum_nonneg fun p ↦ by
      split_ifs with hp
      · have := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ p); positivity
      · exact le_rfl)
  refine ⟨C_fin, 2 * (C_gr + 1) * (C_ab + 1), hCfin_nn, by positivity, fun L hL ↦ ?_⟩
  have haux_ge1 : 1 ≤ auxGrowth isCase1 ε L := by
    rw [auxGrowth_def]; split_ifs
    · exact Real.one_le_exp (by positivity)
    · exact Real.one_le_exp (div_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  let S_sq := (Finset.Iic ⌊Real.exp (L / 2)⌋₊).filter Nat.Prime
  rw [← Finset.sum_sdiff (primeSqSet_image_subset L),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.pow_left_injective two_ne_zero h)]
  have hrest_L1 := sum_sdiff_primeSq_vonMangoldtDiff_le hF hG hE hagree L
  have hsq_L1 : ∑ p ∈ S_sq, ‖vonMangoldtDiff F G (p ^ 2)‖ * ((p ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * (∑ p ∈ S_sq, ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ * (Real.log (p : ℝ) / (p : ℝ))) +
        T_E := by
    have hterm_sq : ∀ p ∈ S_sq,
        ‖vonMangoldtDiff F G (p ^ 2)‖ * ((p ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          2 * (‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ * (Real.log (p : ℝ) / (p : ℝ))) +
          (if p.Prime then ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ * Real.log (p : ℝ) / (p : ℝ) else
            0) := fun p hp ↦ by
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
      have hlam := vonMangoldtDiff_prime_sq_eq hF hG hp_pr
      have hrp : ((p ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (p : ℝ)⁻¹ := by
        rw [nat_rpow_eq_rpow_mul, ← Real.rpow_neg_one (p : ℝ)]; congr 1; push_cast; ring
      rw [hlam, hrp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
      simp only [hp_pr, ↓reduceIte]
      have htri : ‖2 * (F.coeff (p ^ 2) - G.coeff (p ^ 2)) - (F.coeff p ^ 2 - G.coeff p ^ 2)‖ ≤
          2 * ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ + ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ := by
        simpa [norm_mul] using norm_sub_le (2 * (F.coeff (p ^ 2) - G.coeff (p ^ 2)))
          (F.coeff p ^ 2 - G.coeff p ^ 2)
      calc ‖2 * (F.coeff (p ^ 2) - G.coeff (p ^ 2)) - (F.coeff p ^ 2 - G.coeff p ^ 2)‖ *
              Real.log (p : ℝ) * (p : ℝ)⁻¹
          ≤ (2 * ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ + ‖F.coeff p ^ 2 - G.coeff p ^ 2‖) *
              Real.log (p : ℝ) * (p : ℝ)⁻¹ := by gcongr
        _ = 2 * (‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ * (Real.log (p : ℝ) / (p : ℝ))) +
              ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ * Real.log (p : ℝ) / (p : ℝ) := by ring
    have hsum_le_TE : (∑ p ∈ S_sq, if p.Prime then
          ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ * Real.log (p : ℝ) / (p : ℝ) else 0) ≤ T_E := by
      dsimp only [T_E]
      convert hsum_sqE.sum_le_tsum S_sq fun p _ ↦ ?_
      split_ifs with hp'
      · have := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le : (1 : ℝ) ≤ p)
        positivity
      · exact le_rfl
    calc ∑ p ∈ S_sq, ‖vonMangoldtDiff F G (p ^ 2)‖ * ((p ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ ∑ p ∈ S_sq, (2 * (‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ * (Real.log (p : ℝ) / (p : ℝ))) +
            if p.Prime then ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ * Real.log (p : ℝ) / (p : ℝ) else
              0) := Finset.sum_le_sum hterm_sq
      _ = 2 * (∑ p ∈ S_sq, ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ * (Real.log (p : ℝ) / (p : ℝ))) +
            ∑ p ∈ S_sq, if p.Prime then
              ‖F.coeff p ^ 2 - G.coeff p ^ 2‖ * Real.log (p : ℝ) / (p : ℝ) else 0 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (∑ p ∈ S_sq, ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ * (Real.log (p : ℝ) / (p : ℝ))) +
            T_E := add_le_add le_rfl hsum_le_TE
  have hcs_sq : ∑ p ∈ S_sq, ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ * (Real.log (p : ℝ) / (p : ℝ)) ≤
      (C_gr + 1) * (C_ab + 1) * auxGrowth isCase1 ε L := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_sq
      (fun p ↦ ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ * Real.sqrt (Real.log (p : ℝ) / (p : ℝ)))
      (fun p ↦ Real.sqrt (Real.log (p : ℝ) / (p : ℝ)))
    have hlhs_eq : ∑ p ∈ S_sq,
        (‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))) *
          Real.sqrt (Real.log (p : ℝ) / (p : ℝ)) =
        ∑ p ∈ S_sq, ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ * (Real.log (p : ℝ) / (p : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      have hnn : 0 ≤ Real.log (p : ℝ) / (p : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)) (Nat.cast_nonneg _)
      rw [mul_assoc, Real.mul_self_sqrt hnn]
    have hrhs1 : ∑ p ∈ S_sq,
        (‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))) ^ 2 =
        primeSquareMeanSum F G (L / 2) := by
      rw [primeSquareMeanSum_def]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      have hnn : 0 ≤ Real.log (p : ℝ) / (p : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)) (Nat.cast_nonneg _)
      rw [mul_pow, Real.sq_sqrt hnn]; ring
    have hrhs2 : ∑ p ∈ S_sq, Real.sqrt (Real.log (p : ℝ) / (p : ℝ)) ^ 2 ≤
        (L + 2) * (L / 2) := by
      have hN_ge1 : 1 ≤ ⌊Real.exp (L / 2)⌋₊ :=
        Nat.le_floor (by exact_mod_cast Real.one_le_exp (by linarith))
      have hsub : S_sq ⊆ Finset.Icc 1 ⌊Real.exp (L / 2)⌋₊ := fun p hp ↦ by
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨hp'.2.pos, Finset.mem_Iic.mp hp'.1⟩
      calc ∑ p ∈ S_sq, Real.sqrt (Real.log (p : ℝ) / (p : ℝ)) ^ 2
          = ∑ p ∈ S_sq, Real.log (p : ℝ) / (p : ℝ) := Finset.sum_congr rfl fun p hp ↦ by
              have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
              exact Real.sq_sqrt (div_nonneg (Real.log_nonneg
                (by exact_mod_cast hp_pr.one_lt.le)) (Nat.cast_nonneg _))
        _ ≤ ∑ p ∈ S_sq, (L / 2) * ((1 : ℝ) / (p : ℝ)) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hp_SL := Finset.mem_filter.mp hp
              have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_SL.2.pos
              have hlog_le : Real.log (p : ℝ) ≤ L / 2 :=
                (Real.log_le_log hp_pos ((by exact_mod_cast Finset.mem_Iic.mp hp_SL.1 :
                  (p : ℝ) ≤ ⌊Real.exp (L / 2)⌋₊).trans (Nat.floor_le (Real.exp_nonneg _)))
                ).trans_eq (Real.log_exp _)
              rw [div_eq_mul_one_div]; gcongr
        _ ≤ (L / 2) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (L / 2)⌋₊, (1 : ℝ) / (n : ℝ) := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ (L / 2) * (1 + Real.log (⌊Real.exp (L / 2)⌋₊ : ℝ)) := by
              gcongr; exact sum_harmonic_le_one_add_log hN_ge1
        _ ≤ (L / 2) * (1 + L / 2) := by
              have hlog_N : Real.log (⌊Real.exp (L / 2)⌋₊ : ℝ) ≤ L / 2 :=
                (Real.log_le_log (Nat.cast_pos.mpr hN_ge1)
                  (Nat.floor_le (Real.exp_nonneg _))).trans_eq (Real.log_exp _)
              gcongr
        _ ≤ (L + 2) * (L / 2) := by nlinarith
    rw [hlhs_eq, hrhs1] at hcs
    let M : ℝ := (C_gr + 1) * (C_ab + 1) * auxGrowth isCase1 ε L
    have hM_ge1 : 1 ≤ M := by
      have h1 : 1 ≤ (C_gr + 1) * (C_ab + 1) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      exact one_le_mul_of_one_le_of_one_le h1 haux_ge1
    have hprod_le : primeSquareMeanSum F G (L / 2) * ((L + 2) * (L / 2)) ≤ M ^ 2 := by
      have h1 : primeSquareMeanSum F G (L / 2) * ((L + 2) * (L / 2)) ≤
          C_gr * C_ab * auxGrowth isCase1 ε L := by
        calc primeSquareMeanSum F G (L / 2) * ((L + 2) * (L / 2))
            = (L + 2) * (L / 2) * primeSquareMeanSum F G (L / 2) := by ring
          _ ≤ (L + 2) * (L / 2) * (C_gr * auxGrowth isCase1 (ε / 4) (L / 2)) := by
              gcongr; exact hgr (L / 2) (by linarith)
          _ = C_gr * ((L + 2) * (L / 2) * auxGrowth isCase1 (ε / 4) (L / 2)) := by ring
          _ ≤ C_gr * (C_ab * auxGrowth isCase1 ε L) :=
              mul_le_mul_of_nonneg_left (hab L hL) hCgr_pos.le
          _ = C_gr * C_ab * auxGrowth isCase1 ε L := by ring
      have h2 : C_gr * C_ab * auxGrowth isCase1 ε L ≤ M := by
        dsimp only [M]
        have haux_nn : 0 ≤ auxGrowth isCase1 ε L := by linarith
        have hmul : C_gr * C_ab ≤ (C_gr + 1) * (C_ab + 1) := by nlinarith
        exact mul_le_mul_of_nonneg_right hmul haux_nn
      have hM_sq : M ≤ M ^ 2 := by nlinarith
      exact h1.trans (h2.trans hM_sq)
    have hsq_bound : (∑ p ∈ S_sq, ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ *
          (Real.log (p : ℝ) / (p : ℝ))) ^ 2 ≤ M ^ 2 :=
      hcs.trans ((mul_le_mul_of_nonneg_left hrhs2 (primeSquareMeanSum_nonneg F G (L / 2))).trans
        hprod_le)
    have hsum_sq_nn : 0 ≤ ∑ p ∈ S_sq, ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ *
        (Real.log (p : ℝ) / (p : ℝ)) :=
      Finset.sum_nonneg fun p hp ↦
        mul_nonneg (norm_nonneg _) (div_nonneg (Real.log_nonneg
          (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le : (1 : ℝ) ≤ (p : ℝ)))
          (Nat.cast_nonneg _))
    have hM_nn : 0 ≤ M := by linarith
    nlinarith only [hsq_bound, hsum_sq_nn, hM_nn]
  have h2sq : ∑ p ∈ S_sq, ‖vonMangoldtDiff F G (p ^ 2)‖ * ((p ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * ((C_gr + 1) * (C_ab + 1) * auxGrowth isCase1 ε L) + T_E :=
    hsq_L1.trans (add_le_add (mul_le_mul_of_nonneg_left hcs_sq zero_le_two) le_rfl)
  dsimp only [C_fin]
  linarith only [hrest_L1, h2sq]

/-- Oscillatory integral isolation for `vonMangoldtDiff F G m` (eq. (16)). -/
theorem norm_intervalIntegral_mul_dirichletTerm_sub_le {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    (isCase1 : Bool) (hReg : isCase1 = false → HasPrimeSquareMeanBound F G)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T L μ : ℝ), 4 ≤ T → 4 ≤ L → 3 ≤ μ → (m : ℝ) ≤ Real.exp L →
      ‖(∫ t in T..(2 * T), (L : ℂ) * (m : ℂ) ^ (Complex.I * (t : ℂ)) *
          (dirichletTerm F t L μ - dirichletTerm G t L μ)) -
        (T : ℂ) * (vonMangoldtDiff F G m / ((m : ℂ) ^ ((1 / 2 : ℂ)))) *
          (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ)‖ ≤
        C * auxGrowth isCase1 ε L := by
  classical
  obtain ⟨C_g, hCg_pos, hCg⟩ := exists_abs_farmerKernel_le
  obtain ⟨C_fin, C_sq, hCfin_nn, hCsq_pos, hsum_L1⟩ :=
    sum_Icc_vonMangoldtDiff_le hF hG hE hagree isCase1 hReg hε
  let K_m : ℝ := C_g * (2 * max (4 * (m : ℝ)) (2 / Real.log 2) + 1 / Real.log 2)
  let C : ℝ := K_m * (C_fin + C_sq) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmax_nn : 0 ≤ max (4 * (m : ℝ)) (2 / Real.log 2) :=
    (by positivity : 0 ≤ 4 * (m : ℝ)).trans (le_max_left _ _)
  have hKm_pos : 0 < K_m := mul_pos hCg_pos (by positivity)
  refine ⟨C, by dsimp only [C]; positivity, fun T L μ hT hL hμ hmL ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_mem : m ∈ Finset.Icc 2 ⌊Real.exp L⌋₊ := Finset.mem_Icc.mpr ⟨hm, Nat.le_floor hmL⟩
  have hcont_term : ∀ n ∈ Finset.Icc 2 ⌊Real.exp L⌋₊,
      Continuous fun t : ℝ ↦ (m : ℂ) ^ (Complex.I * (t : ℂ)) *
        dirichletDiffSummand F G t L μ n := fun n hn ↦ by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    dsimp only [dirichletDiffSummand]
    exact Continuous.mul (by fun_prop) (Continuous.add
      (Continuous.mul (Continuous.div₀ (by fun_prop) (by fun_prop)
        fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)) (by fun_prop))
      (Continuous.mul (Continuous.div₀ (by fun_prop) (by fun_prop)
        fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)) (by fun_prop)))
  have hrewrite_int : (∫ t in T..(2 * T), (L : ℂ) * (m : ℂ) ^ (Complex.I * (t : ℂ)) *
          (dirichletTerm F t L μ - dirichletTerm G t L μ)) =
        ∑ n ∈ Finset.Icc 2 ⌊Real.exp L⌋₊,
          ∫ t in T..(2 * T), (m : ℂ) ^ (Complex.I * (t : ℂ)) * dirichletDiffSummand F G t L μ n
            := by
    have heq : (fun t : ℝ ↦ (L : ℂ) * (m : ℂ) ^ (Complex.I * (t : ℂ)) *
          (dirichletTerm F t L μ - dirichletTerm G t L μ)) =
        fun t : ℝ ↦ ∑ n ∈ Finset.Icc 2 ⌊Real.exp L⌋₊,
          (m : ℂ) ^ (Complex.I * (t : ℂ)) * dirichletDiffSummand F G t L μ n := funext fun t ↦ by
      rw [mul_comm (L : ℂ), mul_assoc, mul_dirichletTerm_sub_eq_sum t hL, Finset.mul_sum]
    rw [heq]
    exact intervalIntegral.integral_finsetSum fun n hn ↦ (hcont_term n hn).intervalIntegrable _ _
  rw [hrewrite_int, ← Finset.add_sum_erase _ _ hm_mem]
  have hdiag : (∫ t in T..(2 * T), (m : ℂ) ^ (Complex.I * (t : ℂ)) *
        dirichletDiffSummand F G t L μ m) -
      (T : ℂ) * (vonMangoldtDiff F G m / ((m : ℂ) ^ ((1 / 2 : ℂ)))) *
        (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ) =
      ∫ t in T..(2 * T), (m : ℂ) ^ (Complex.I * (t : ℂ)) *
        ((starRingEnd ℂ (vonMangoldtDiff F G m) /
            ((m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
          (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ)) := by
    have hsplit_m : (fun t : ℝ ↦ (m : ℂ) ^ (Complex.I * (t : ℂ)) *
          dirichletDiffSummand F G t L μ m) =
        fun t : ℝ ↦
          (vonMangoldtDiff F G m / ((m : ℂ) ^ ((1 / 2 : ℂ)))) *
            (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ) +
          (m : ℂ) ^ (Complex.I * (t : ℂ)) *
            ((starRingEnd ℂ (vonMangoldtDiff F G m) /
                ((m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
              (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ)) := funext fun t ↦ by
      dsimp only [dirichletDiffSummand]; rw [mul_add]; congr 1
      rw [Complex.cpow_add _ _ hm0, div_mul_eq_div_div,
        show (m : ℂ) ^ (Complex.I * (t : ℂ)) *
            ((vonMangoldtDiff F G m / (m : ℂ) ^ (1 / 2 : ℂ) / (m : ℂ) ^ (Complex.I * (t : ℂ))) *
              (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ)) =
          ((m : ℂ) ^ (Complex.I * (t : ℂ)) / (m : ℂ) ^ (Complex.I * (t : ℂ))) *
            ((vonMangoldtDiff F G m / (m : ℂ) ^ (1 / 2 : ℂ)) *
              (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ)) by ring,
        div_self (Complex.cpow_ne_zero_iff.mpr (Or.inl hm0)), one_mul]
    have hcont_m2 : Continuous fun t : ℝ ↦ (m : ℂ) ^ (Complex.I * (t : ℂ)) *
        ((starRingEnd ℂ (vonMangoldtDiff F G m) /
            ((m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
          (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ)) :=
      (continuous_const.cpow (continuous_const.mul Complex.continuous_ofReal)
        (fun _ ↦ Or.inl (by simp only [Complex.natCast_re, Nat.cast_pos]; omega))).mul
        ((continuous_const.div (continuous_const.cpow
          (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
          (fun _ ↦ Or.inl (by simp only [Complex.natCast_re, Nat.cast_pos]; omega)))
          (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hm0))).mul continuous_const)
    rw [hsplit_m, intervalIntegral.integral_add
      intervalIntegrable_const (hcont_m2.intervalIntegrable _ _),
      intervalIntegral.integral_const, Complex.real_smul, add_sub_right_comm]
    have h2T : (((2 * T - T : ℝ)) : ℂ) = (T : ℂ) := by push_cast; ring
    rw [h2T, mul_assoc, sub_self, zero_add]
  rw [add_sub_right_comm, hdiag]
  have hosc_plus : ∀ n ∈ (Finset.Icc 2 ⌊Real.exp L⌋₊).erase m,
      ‖∫ t in T..(2 * T), (m : ℂ) ^ (Complex.I * (t : ℂ)) *
        ((vonMangoldtDiff F G n / ((n : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
          (farmerKernel μ (Real.log (n : ℝ) / L) : ℂ))‖ ≤
      C_g * (2 * max (4 * (m : ℝ)) (2 / Real.log 2)) *
        (‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ))) := fun n hn ↦ by
    have hne : n ≠ m := (Finset.mem_erase.mp hn).1
    have hn_ge2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_erase.mp hn).2).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfact : ∀ t : ℝ, (m : ℂ) ^ (Complex.I * (t : ℂ)) *
        ((vonMangoldtDiff F G n / ((n : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
          (farmerKernel μ (Real.log (n : ℝ) / L) : ℂ)) =
        ((vonMangoldtDiff F G n / ((n : ℂ) ^ ((1 / 2 : ℂ)))) *
            (farmerKernel μ (Real.log (n : ℝ) / L) : ℂ)) *
          Complex.exp (Complex.I * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) :=
      fun t ↦ by
        simpa using cpow_I_mul_div_cpow_half_pm_I (by omega) (by omega) 1
          (vonMangoldtDiff F G n) (farmerKernel μ (Real.log (n : ℝ) / L) : ℂ) t
    simp_rw [hfact, intervalIntegral.integral_const_mul]
    have hsub_ne : Real.log (m : ℝ) - Real.log (n : ℝ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hne (Nat.cast_injective (Real.log_injOn_pos hm_pos hn_pos h)).symm
    have hre_half : (1 / 2 : ℂ).re = 1 / 2 := by simp
    rw [norm_mul, norm_mul, norm_div, norm_cpow_nat_eq_rpow (by omega : 0 < n), hre_half,
      Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv ‖vonMangoldtDiff F G n‖,
      ← Real.rpow_neg hn_pos.le]
    have hk := hCg μ (Real.log (n : ℝ) / L) hμ
    have hint_b := norm_intervalIntegral_exp_I_mul_le (T := T) hsub_ne
    have h2div : 2 / |Real.log (m : ℝ) - Real.log (n : ℝ)| ≤
        2 * max (4 * (m : ℝ)) (2 / Real.log 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (inv_abs_log_sub_log_le hm hn_ge2 hne.symm) zero_le_two
    calc ‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            |farmerKernel μ (Real.log (n : ℝ) / L)| *
          ‖∫ t in T..(2 * T),
              Complex.exp (Complex.I * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ))‖
        ≤ ‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * C_g *
            (2 * max (4 * (m : ℝ)) (2 / Real.log 2)) := by
          gcongr; exact hint_b.trans h2div
      _ = C_g * (2 * max (4 * (m : ℝ)) (2 / Real.log 2)) *
            (‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
  have hosc_minus : ∀ n ∈ Finset.Icc 2 ⌊Real.exp L⌋₊,
      ‖∫ t in T..(2 * T), (m : ℂ) ^ (Complex.I * (t : ℂ)) *
        ((starRingEnd ℂ (vonMangoldtDiff F G n) /
            ((n : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
          (farmerKernel μ (-Real.log (n : ℝ) / L) : ℂ))‖ ≤
      C_g * (1 / Real.log 2) * (‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ))) := fun n hn ↦ by
    have hn_ge2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfact : ∀ t : ℝ, (m : ℂ) ^ (Complex.I * (t : ℂ)) *
        ((starRingEnd ℂ (vonMangoldtDiff F G n) /
            ((n : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
          (farmerKernel μ (-Real.log (n : ℝ) / L) : ℂ)) =
        ((starRingEnd ℂ (vonMangoldtDiff F G n) / ((n : ℂ) ^ ((1 / 2 : ℂ)))) *
            (farmerKernel μ (-Real.log (n : ℝ) / L) : ℂ)) *
          Complex.exp (Complex.I * ((Real.log (m : ℝ) + Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) :=
      fun t ↦ by
        have h := cpow_I_mul_div_cpow_half_pm_I (by omega : 0 < m) (by omega : 0 < n) (-1)
          (starRingEnd ℂ (vonMangoldtDiff F G n)) (farmerKernel μ (-Real.log (n : ℝ) / L) : ℂ) t
        simpa [sub_eq_add_neg] using h
    simp_rw [hfact, intervalIntegral.integral_const_mul]
    have hsum_ge : 2 * Real.log 2 ≤ Real.log (m : ℝ) + Real.log (n : ℝ) := by
      have hm_l := Real.log_le_log zero_lt_two (by exact_mod_cast hm : (2 : ℝ) ≤ m)
      have hn_l := Real.log_le_log zero_lt_two (by exact_mod_cast hn_ge2 : (2 : ℝ) ≤ n)
      linarith
    have hre_half : (1 / 2 : ℂ).re = 1 / 2 := by simp
    rw [norm_mul, norm_mul, norm_div, norm_cpow_nat_eq_rpow (by omega : 0 < n),
      hre_half, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs,
      div_eq_mul_inv ‖vonMangoldtDiff F G n‖, ← Real.rpow_neg hn_pos.le]
    have hk := hCg μ (-Real.log (n : ℝ) / L) hμ
    have hint_b := norm_intervalIntegral_exp_I_mul_le (T := T)
      (by linarith : Real.log (m : ℝ) + Real.log (n : ℝ) ≠ 0)
    have h2div : 2 / |Real.log (m : ℝ) + Real.log (n : ℝ)| ≤ 1 / Real.log 2 := by
      rw [abs_of_pos (by linarith)]
      exact (div_le_div_of_nonneg_left zero_le_two (by linarith) hsum_ge).trans_eq (by ring)
    calc ‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            |farmerKernel μ (-Real.log (n : ℝ) / L)| *
          ‖∫ t in T..(2 * T),
              Complex.exp (Complex.I * ((Real.log (m : ℝ) + Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ))‖
        ≤ ‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * C_g * (1 / Real.log 2) := by
          gcongr; exact hint_b.trans h2div
      _ = C_g * (1 / Real.log 2) * (‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
  have haux_ge1 : 1 ≤ auxGrowth isCase1 ε L := by
    rw [auxGrowth_def]; split_ifs
    · exact Real.one_le_exp (by positivity)
    · exact Real.one_le_exp (div_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  calc ‖(∫ t in T..(2 * T), (m : ℂ) ^ (Complex.I * (t : ℂ)) *
            ((starRingEnd ℂ (vonMangoldtDiff F G m) /
                ((m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
              (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ))) +
          ∑ n ∈ (Finset.Icc 2 ⌊Real.exp L⌋₊).erase m,
            ∫ t in T..(2 * T), (m : ℂ) ^ (Complex.I * (t : ℂ)) *
              dirichletDiffSummand F G t L μ n‖
      ≤ ‖∫ t in T..(2 * T), (m : ℂ) ^ (Complex.I * (t : ℂ)) *
            ((starRingEnd ℂ (vonMangoldtDiff F G m) /
                ((m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
              (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ))‖ +
          ∑ n ∈ (Finset.Icc 2 ⌊Real.exp L⌋₊).erase m,
            ‖∫ t in T..(2 * T), (m : ℂ) ^ (Complex.I * (t : ℂ)) *
              dirichletDiffSummand F G t L μ n‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ K_m * ∑ n ∈ Finset.Icc 2 ⌊Real.exp L⌋₊,
          ‖vonMangoldtDiff F G n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ hm_mem, mul_add]
        refine add_le_add ?_ ?_
        · refine (hosc_minus m hm_mem).trans ?_
          have hnn_m : 0 ≤ ‖vonMangoldtDiff F G m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          dsimp only [K_m]
          nlinarith [mul_nonneg hCg_pos.le hmax_nn, mul_nonneg hCg_pos.le hnn_m]
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn0 : (n : ℂ) ≠ 0 := by
            have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hn)).1
            exact Nat.cast_ne_zero.mpr (by omega)
          have hn_re : 0 < (n : ℂ).re := by
            simp only [Complex.natCast_re, Nat.cast_pos]
            have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hn)).1; omega
          have hcm : Continuous fun t : ℝ ↦ (m : ℂ) ^ (Complex.I * (t : ℂ)) :=
            continuous_const.cpow (continuous_const.mul Complex.continuous_ofReal)
              (fun _ ↦ Or.inl (by simp only [Complex.natCast_re, Nat.cast_pos]; omega))
          have hcn1 : Continuous fun t : ℝ ↦ (m : ℂ) ^ (Complex.I * (t : ℂ)) *
              ((vonMangoldtDiff F G n / ((n : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
                (farmerKernel μ (Real.log (n : ℝ) / L) : ℂ)) :=
            hcm.mul ((continuous_const.div (continuous_const.cpow
              (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
              (fun _ ↦ Or.inl hn_re)) (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))).mul
              continuous_const)
          have hcn2 : Continuous fun t : ℝ ↦ (m : ℂ) ^ (Complex.I * (t : ℂ)) *
              ((starRingEnd ℂ (vonMangoldtDiff F G n) /
                  ((n : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
                (farmerKernel μ (-Real.log (n : ℝ) / L) : ℂ)) :=
            hcm.mul ((continuous_const.div (continuous_const.cpow
              (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
              (fun _ ↦ Or.inl hn_re)) (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))).mul
              continuous_const)
          dsimp only [dirichletDiffSummand]; simp_rw [mul_add]
          rw [intervalIntegral.integral_add (hcn1.intervalIntegrable _ _)
            (hcn2.intervalIntegrable _ _)]
          have h1 := hosc_plus n hn
          have h2 := hosc_minus n (Finset.mem_of_mem_erase hn)
          refine (norm_add_le _ _).trans ?_
          dsimp only [K_m]; nlinarith [mul_nonneg (norm_nonneg (vonMangoldtDiff F G n))
            (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-(1 / 2 : ℝ)))]
    _ ≤ K_m * (C_fin + C_sq * auxGrowth isCase1 ε L) :=
        mul_le_mul_of_nonneg_left (hsum_L1 L hL) hKm_pos.le
    _ ≤ C * auxGrowth isCase1 ε L := by
        dsimp only [C]
        calc K_m * (C_fin + C_sq * auxGrowth isCase1 ε L)
            = (K_m * C_fin) * 1 + K_m * C_sq * auxGrowth isCase1 ε L := by ring
          _ ≤ (K_m * C_fin) * auxGrowth isCase1 ε L + K_m * C_sq * auxGrowth isCase1 ε L := by
              gcongr
          _ ≤ (K_m * (C_fin + C_sq) + 1) * auxGrowth isCase1 ε L := by
              nlinarith

end

end Papers.arxiv_2101_02771
