module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marc Deshouillers, Mehdi Hassani,
   Mohammad Nasiri-Zare, "On a question of Luca and Schinzel over Segal-Piatetski-Shapiro
   sequences", arXiv:2104.11701, https://arxiv.org/abs/2104.11701, DOI:
   https://doi.org/10.1007/s11139-022-00684-z. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2104_11701.TaylorFloor
public import Papers.arxiv_2104_11701.TrigSum

import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import PaperLib.NumberTheory.Discrepancy.ErdosTuranKoksma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Local Linear Approximation of $\lfloor (m + h)^c \rfloor$ Modulo $R$

This module formalizes Section 3 and Theorem 3 of
Deshouillers, Hassani, and Nasiri-Zare (`main.tex`), establishing
that for every non-integer real $c > 1$, every integer $H \ge 1$, and every sufficiently large
modulus $R$, the sequence $(\lfloor n^c \rfloor \bmod R)_{n \ge 1}$ contains blocks of $H$
consecutive elements forming an arithmetic progression of step $1$:
* the exponent `Papers.arxiv_2104_11701.linApproxExp` ($\beta(c) = 2^{c+2}(c+2)^2 / \|c\|$) and
  its relation to `Papers.arxiv_2104_11701.trigSavingExp`;
* the fractional-part congruence criterion
  `Papers.arxiv_2104_11701.floor_add_natCast_rpow_modEq_of_fract_bounds` (Lemma 6);
* the scaled Taylor-derivative tuple `Papers.arxiv_2104_11701.linApproxTuple` $x_n$ and its
  normalized box discrepancy decay `Papers.arxiv_2104_11701.boxDiscrepancy_linApproxTuple_le`
  and `Papers.arxiv_2104_11701.isLittleO_boxDiscrepancy_linApproxTuple` (Lemma 7);
* the local linear approximation theorem
  `Papers.arxiv_2104_11701.exists_le_rpow_forall_Icc_floor_add_rpow_modEq` (Theorem 3)
  and its specialization
  `Papers.arxiv_2104_11701.exists_le_rpow_forall_Icc_floor_add_rpow_modEq_self` producing the
  residue block $(1, 2, \dots, H)$.

## Main declarations

- `Papers.arxiv_2104_11701.linApproxExp`,
  `Papers.arxiv_2104_11701.linApproxExp_def`,
  `Papers.arxiv_2104_11701.linApproxExp_eq_div_trigSavingExp`,
  `Papers.arxiv_2104_11701.linApproxExp_pos`,
  `Papers.arxiv_2104_11701.one_lt_linApproxExp`: linear-approximation search exponent $\beta(c)$
  and its basic bounds.
- `Papers.arxiv_2104_11701.floor_add_natCast_rpow_modEq_of_fract_bounds`: fractional-part
  criterion yielding $\lfloor (m + h)^c \rfloor \equiv r + h \pmod{R}$ for $1 \le h \le H$.
- `Papers.arxiv_2104_11701.linApproxTuple`,
  `Papers.arxiv_2104_11701.linApproxTuple_def`,
  `Papers.arxiv_2104_11701.boxDiscrepancy_linApproxTuple_le`,
  `Papers.arxiv_2104_11701.isLittleO_boxDiscrepancy_linApproxTuple`: normalized box discrepancy
  bound $D_N(X) \ll_c R^{-(c+2)}$ and asymptotic decay $D_N(X) = o_c(R^{-(c+1)})$.
- `Papers.arxiv_2104_11701.exists_le_rpow_forall_Icc_floor_add_rpow_modEq`,
  `Papers.arxiv_2104_11701.exists_le_rpow_forall_Icc_floor_add_rpow_modEq_self`: Theorem 3 and
  the consecutive residue block $(1, 2, \dots, H)$ corollary.

## Source correspondence

`main.tex`:
- Section 1, Theorem 3, Equation (1), and consecutive block
  remark: `Papers.arxiv_2104_11701.linApproxExp`,
  `Papers.arxiv_2104_11701.exists_le_rpow_forall_Icc_floor_add_rpow_modEq`,
  `Papers.arxiv_2104_11701.exists_le_rpow_forall_Icc_floor_add_rpow_modEq_self`.
- Subsection 3.1, Lemma 6:
  `Papers.arxiv_2104_11701.floor_add_natCast_rpow_modEq_of_fract_bounds`.
- Subsection 3.2, Lemma 7, Equation (12):
  `Papers.arxiv_2104_11701.linApproxTuple`,
  `Papers.arxiv_2104_11701.boxDiscrepancy_linApproxTuple_le`,
  `Papers.arxiv_2104_11701.isLittleO_boxDiscrepancy_linApproxTuple`.
- Subsection 3.3, End of the proof of Theorem 3:
  `Papers.arxiv_2104_11701.exists_le_rpow_forall_Icc_floor_add_rpow_modEq`.

## Implementation notes

* In Lemma 7 (Equation (12)), the source writes $o_{c,H}(R^{c+1})$ with a missing minus sign in
  the exponent; the actual bound proved in Subsection 3.2 is $D_N(X) \ll_c N^{-\theta/(c+2)}
  \ll_c R^{-(c+2)}$, which implies both $D_N(X) = o_c(R^{-(c+1)})$ and $D_N(X) = o_c(R^{c+1})$
  and provides the comparison $D_N(X) < \lambda(I) \gg_{c,H} R^{-(\lfloor c \rfloor + 1)}$ needed in
  Subsection 3.3.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2104_11701

/-! ### Linear Approximation Exponent $\beta(c)$ -/

section Exponent

/-- Search exponent $\beta(c) = 2^{c+2} (c + 2)^2 / \|c\|$ in the local linear approximation of
$\lfloor (m + h)^c \rfloor$ modulo $R$. -/
noncomputable def linApproxExp (c : ℝ) : ℝ :=
  (2 : ℝ) ^ (c + 2) * (c + 2) ^ 2 / Real.distInt c

/-- Defining equation for `Papers.arxiv_2104_11701.linApproxExp`. -/
theorem linApproxExp_def (c : ℝ) :
    linApproxExp c = (2 : ℝ) ^ (c + 2) * (c + 2) ^ 2 / Real.distInt c := rfl

/-- Relation $\beta(c) = (c + 2)^2 / \theta(c)$ with the trigonometric saving exponent
`trigSavingExp c`. -/
theorem linApproxExp_eq_div_trigSavingExp (c : ℝ) :
    linApproxExp c = (c + 2) ^ 2 / trigSavingExp c := by
  rw [linApproxExp_def, trigSavingExp_def, Real.rpow_neg two_pos.le]
  field_simp

/-- Positivity of `linApproxExp c` for non-integer $c > 1$. -/
theorem linApproxExp_pos {c : ℝ} (hc : 1 < c) (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) :
    0 < linApproxExp c := by
  rw [linApproxExp_eq_div_trigSavingExp]
  exact div_pos (sq_pos_of_pos (by linarith)) (trigSavingExp_pos_of_one_lt hc hc_nat)

/-- For every non-integer real $c > 1$, the search exponent satisfies $1 < \beta(c)$. -/
theorem one_lt_linApproxExp {c : ℝ} (hc : 1 < c) (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) :
    1 < linApproxExp c := by
  rw [linApproxExp_eq_div_trigSavingExp, one_lt_div (trigSavingExp_pos_of_one_lt hc hc_nat)]
  have hθ_lt1 : trigSavingExp c < 1 := trigSavingExp_lt_one hc
  have hsq : (1 : ℝ) < (c + 2) ^ 2 := by nlinarith
  linarith

end Exponent

/-! ### Subsection 3.1: Lemma 6 on Fractional Parts -/

section FracGame

/-- **Lemma 6**: let $c > 1$, $H \ge 1$, $R \ge 1$, $0 \le r < R$, and
$m \ge 1$ satisfy
1. $m^{1 - \{c\}} > 4 (c H)^{c + 1}$,
2. $\{m^c / R\} \in [r / R, r / R + 1 / (4 R))$,
3. $\{c m^{c - 1} / R\} \in [1 / R, 1 / R + 1 / (4 R H))$,
4. $\forall \ell \in [2, \lfloor c \rfloor]$, $\{\gamma_c(\ell) m^{c - \ell} / R\} \in
   [0, 1 / (4 c R H^\ell))$.

Then $\lfloor (m + h)^c \rfloor \equiv r + h \pmod{R}$ for every integer $h \in [1, H]$. -/
theorem floor_add_natCast_rpow_modEq_of_fract_bounds {c : ℝ} (hc : 1 < c)
    {H R r m : ℕ} (hH : 1 ≤ H) (hR : 1 ≤ R) (hrR : r < R) (hm : 1 ≤ m)
    (hi : 4 * (c * (H : ℝ)) ^ (c + 1) < (m : ℝ) ^ (1 - Int.fract c))
    (hii : Int.fract ((m : ℝ) ^ c / (R : ℝ)) ∈
      Set.Ico ((r : ℝ) / (R : ℝ)) ((r : ℝ) / (R : ℝ) + 1 / (4 * (R : ℝ))))
    (hiii : Int.fract (c * (m : ℝ) ^ (c - 1) / (R : ℝ)) ∈
      Set.Ico (1 / (R : ℝ)) (1 / (R : ℝ) + 1 / (4 * (R : ℝ) * (H : ℝ))))
    (hiv : ∀ ℓ ∈ Finset.Icc 2 ⌊c⌋₊,
      Int.fract (gammaCoeff c ℓ * (m : ℝ) ^ (c - (ℓ : ℝ)) / (R : ℝ)) ∈
        Set.Ico 0 (1 / (4 * c * (R : ℝ) * (H : ℝ) ^ ℓ))) :
    ∀ h ∈ Finset.Icc 1 H, ⌊((m + h : ℕ) : ℝ) ^ c⌋ ≡ (r + h : ℤ) [ZMOD (R : ℤ)] := by
  intro h hh
  rcases eq_or_lt_of_le hR with rfl | hR2
  · simp [Int.modEq_one]
  · rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
    have hc_pos : 0 < c := zero_lt_one.trans hc
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
    have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
    have hR2_real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
    have hh_le_H : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hhH
    have hfl_ge1 : 1 ≤ ⌊c⌋₊ := Nat.floor_pos.mpr hc.le
    -- Step 1: Bound the Taylor remainder $r_c(m, h) \in [0, 1/4)$.
    have hrem_nn : 0 ≤ taylorRem c (m : ℝ) (h : ℝ) :=
      taylorRem_nonneg hc_pos hm_pos hh_pos.le
    have hrem_lt_quarter : taylorRem c (m : ℝ) (h : ℝ) < 1 / 4 := by
      have hrem_ub := taylorRem_le hc_pos hm_pos hh_pos.le
      have hexp_le : ((⌊c⌋₊ + 1 : ℕ) : ℝ) ≤ c + 1 := by
        push_cast; linarith [Nat.floor_le hc_pos.le]
      have hh_pow_le : (h : ℝ) ^ (⌊c⌋₊ + 1) ≤ (c * (H : ℝ)) ^ (c + 1) := by
        calc (h : ℝ) ^ (⌊c⌋₊ + 1)
            ≤ (H : ℝ) ^ (⌊c⌋₊ + 1) := pow_le_pow_left₀ hh_pos.le hh_le_H _
          _ = (H : ℝ) ^ (((⌊c⌋₊ + 1 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
          _ ≤ (H : ℝ) ^ (c + 1) := Real.rpow_le_rpow_of_exponent_le hH_ge1 hexp_le
          _ ≤ (c * (H : ℝ)) ^ (c + 1) :=
              Real.rpow_le_rpow hH_pos.le (le_mul_of_one_le_left hH_pos.le hc.le) (by linarith)
      have hm_rpow_pos : 0 < (m : ℝ) ^ (1 - Int.fract c) := Real.rpow_pos_of_pos hm_pos _
      have hm_inv_eq : (m : ℝ) ^ (Int.fract c - 1) = ((m : ℝ) ^ (1 - Int.fract c))⁻¹ := by
        rw [← Real.rpow_neg hm_pos.le]; congr 1; ring
      have hprod_lt : (h : ℝ) ^ (⌊c⌋₊ + 1) * (m : ℝ) ^ (Int.fract c - 1) < 1 / 4 := by
        rw [hm_inv_eq, ← div_eq_mul_inv, div_lt_iff₀ hm_rpow_pos]
        linarith
      exact hrem_ub.trans_lt hprod_lt
    have hrem_fl : ⌊taylorRem c (m : ℝ) (h : ℝ)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨hrem_nn, hrem_lt_quarter.trans (by norm_num)⟩
    have hrem_fr : Int.fract (taylorRem c (m : ℝ) (h : ℝ)) < 1 / 4 := by
      rwa [Int.fract, hrem_fl, Int.cast_zero, sub_zero]
    -- Step 2: Apply Lemma 5 to the $\ell = 0$ term $m^c$.
    have h0_mem : Int.fract ((m : ℝ) ^ c / (R : ℝ)) ∈
        Set.Ico (((r : ℤ) : ℝ) / (R : ℝ)) ((((r : ℤ) : ℝ) + 1 / 4) / (R : ℝ)) := by
      refine ⟨hii.1, hii.2.trans_eq ?_⟩
      push_cast; ring
    obtain ⟨h0_mod, h0_fr⟩ := floor_modEq_and_fract_lt_of_fract_div_mem_Ico
      (by exact_mod_cast Nat.zero_le r) (by exact_mod_cast hrR)
      ⟨by norm_num, by norm_num⟩ h0_mem
    -- Step 3: Apply Lemma 5 and Equation (11) to the $\ell = 1$ term $h c m^{c-1}$.
    have h1_mem : Int.fract (c * (m : ℝ) ^ (c - 1) / (R : ℝ)) ∈
        Set.Ico (((1 : ℤ) : ℝ) / (R : ℝ))
          ((((1 : ℤ) : ℝ) + 1 / (4 * (H : ℝ))) / (R : ℝ)) := by
      refine ⟨by simpa using hiii.1, hiii.2.trans_eq ?_⟩
      push_cast; field_simp
    obtain ⟨h1_mod_base, h1_fr_base⟩ := floor_modEq_and_fract_lt_of_fract_div_mem_Ico
      (by norm_num) (by exact_mod_cast hR2)
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩ h1_mem
    have hh_mul_fr1 : (h : ℝ) * Int.fract (c * (m : ℝ) ^ (c - 1)) < 1 / 4 := by
      calc (h : ℝ) * Int.fract (c * (m : ℝ) ^ (c - 1))
          ≤ (H : ℝ) * Int.fract (c * (m : ℝ) ^ (c - 1)) :=
            mul_le_mul_of_nonneg_right hh_le_H (Int.fract_nonneg _)
        _ < (H : ℝ) * (1 / (4 * (H : ℝ))) := mul_lt_mul_of_pos_left h1_fr_base hH_pos
        _ = 1 / 4 := by field_simp
    have h1_fr : Int.fract ((h : ℝ) * (c * (m : ℝ) ^ (c - 1))) < 1 / 4 :=
      (fract_natCast_mul_le h _).trans_lt hh_mul_fr1
    have h1_fl : ⌊(h : ℝ) * (c * (m : ℝ) ^ (c - 1))⌋ =
        (h : ℤ) * ⌊c * (m : ℝ) ^ (c - 1)⌋ :=
      floor_natCast_mul_eq_of_mul_fract_lt_one (hh_mul_fr1.trans (by norm_num))
    have h1_mod : ⌊(h : ℝ) * (c * (m : ℝ) ^ (c - 1))⌋ ≡ (h : ℤ) [ZMOD (R : ℤ)] := by
      rw [h1_fl]
      simpa using h1_mod_base.mul_left (h : ℤ)
    -- Step 4: Apply Lemma 5 and Equation (11) to $2 \le \ell \le \lfloor c \rfloor$.
    have hhi_bounds : ∀ ℓ ∈ Finset.Icc 2 ⌊c⌋₊,
        ⌊((h ^ ℓ : ℕ) : ℝ) * (gammaCoeff c ℓ * (m : ℝ) ^ (c - (ℓ : ℝ)))⌋ ≡ 0 [ZMOD (R : ℤ)] ∧
          Int.fract (((h ^ ℓ : ℕ) : ℝ) * (gammaCoeff c ℓ * (m : ℝ) ^ (c - (ℓ : ℝ)))) <
            1 / (4 * c) := by
      intro ℓ hℓ
      have hℓ_mem : Int.fract (gammaCoeff c ℓ * (m : ℝ) ^ (c - (ℓ : ℝ)) / (R : ℝ)) ∈
          Set.Ico (((0 : ℤ) : ℝ) / (R : ℝ))
            ((((0 : ℤ) : ℝ) + 1 / (4 * c * (H : ℝ) ^ ℓ)) / (R : ℝ)) := by
        refine ⟨by simp, (hiv ℓ hℓ).2.trans_eq ?_⟩
        push_cast; field_simp; ring
      obtain ⟨hℓ_mod_base, hℓ_fr_base⟩ := floor_modEq_and_fract_lt_of_fract_div_mem_Ico
        le_rfl (by exact_mod_cast hR)
        ⟨by positivity, div_le_one_of_le₀ (by
          have : (1 : ℝ) ≤ (H : ℝ) ^ ℓ := one_le_pow₀ hH_ge1
          nlinarith) (by positivity)⟩ hℓ_mem
      have hhℓ_pos : (0 : ℝ) < (H : ℝ) ^ ℓ := pow_pos hH_pos ℓ
      have hhℓ_mul_fr : ((h ^ ℓ : ℕ) : ℝ) *
          Int.fract (gammaCoeff c ℓ * (m : ℝ) ^ (c - (ℓ : ℝ))) < 1 / (4 * c) := by
        calc ((h ^ ℓ : ℕ) : ℝ) * Int.fract (gammaCoeff c ℓ * (m : ℝ) ^ (c - (ℓ : ℝ)))
            ≤ (H : ℝ) ^ ℓ * Int.fract (gammaCoeff c ℓ * (m : ℝ) ^ (c - (ℓ : ℝ))) := by
              push_cast
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh_pos.le hh_le_H ℓ)
                (Int.fract_nonneg _)
          _ < (H : ℝ) ^ ℓ * (1 / (4 * c * (H : ℝ) ^ ℓ)) :=
              mul_lt_mul_of_pos_left hℓ_fr_base hhℓ_pos
          _ = 1 / (4 * c) := by field_simp
      refine ⟨?_, (fract_natCast_mul_le (h ^ ℓ) _).trans_lt hhℓ_mul_fr⟩
      rw [floor_natCast_mul_eq_of_mul_fract_lt_one (hhℓ_mul_fr.trans (by
        rw [div_lt_one (by positivity)]; linarith))]
      simpa using hℓ_mod_base.mul_left ((h ^ ℓ : ℕ) : ℤ)
    -- Step 5: Assemble the Taylor sum and apply Equation (10).
    let g : ℕ → ℝ := fun ℓ ↦
      if ℓ = 0 then (m : ℝ) ^ c
      else if ℓ = 1 then (h : ℝ) * (c * (m : ℝ) ^ (c - 1))
      else if ℓ ≤ ⌊c⌋₊ then ((h ^ ℓ : ℕ) : ℝ) * (gammaCoeff c ℓ * (m : ℝ) ^ (c - (ℓ : ℝ)))
      else taylorRem c (m : ℝ) (h : ℝ)
    have hg_rem_eq : g (⌊c⌋₊ + 1) = taylorRem c (m : ℝ) (h : ℝ) := by
      dsimp only [g]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hg_mid_eq : ∀ j : ℕ, j + 2 ≤ ⌊c⌋₊ →
        g (j + 2) = ((h ^ (j + 2) : ℕ) : ℝ) *
          (gammaCoeff c (j + 2) * (m : ℝ) ^ (c - ((j + 2 : ℕ) : ℝ))) := by
      intro j hj
      dsimp only [g]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj]
    have htaylor_eq : ((m + h : ℕ) : ℝ) ^ c = ∑ ℓ ∈ Finset.range (⌊c⌋₊ + 2), g ℓ := by
      push_cast
      rw [add_rpow_eq_sum_gammaCoeff_add_taylorRem c (m : ℝ) (h : ℝ),
        Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ']
      have h0_term : gammaCoeff c 0 * (h : ℝ) ^ 0 * (m : ℝ) ^ (c - ((0 : ℕ) : ℝ)) = g 0 := by
        simp [g]
      have htail_eq : ∑ k ∈ Finset.range ⌊c⌋₊,
          gammaCoeff c (k + 1) * (h : ℝ) ^ (k + 1) * (m : ℝ) ^ (c - ((k + 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range ⌊c⌋₊, g (k + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1_le : k + 1 ≤ ⌊c⌋₊ := Finset.mem_range.mp hk
        rcases eq_or_lt_of_le (Nat.succ_le_succ (Nat.zero_le k)) with hk1 | hk2
        · have hk0 : k = 0 := by omega
          subst hk0
          simp only [Nat.reduceAdd, gammaCoeff_one, pow_one, Nat.cast_one, g, one_ne_zero,
            ↓reduceIte]
          ring
        · have hk1_ne1 : k + 1 ≠ 1 := by omega
          have hk1_ne0 : k + 1 ≠ 0 := by omega
          simp only [g, hk1_ne0, hk1_ne1, hk1_le, ↓reduceIte, Nat.cast_pow]
          ring
      rw [h0_term, htail_eq, ← hg_rem_eq]
    have hsum_fract_lt : ∑ ℓ ∈ Finset.range (⌊c⌋₊ + 2), Int.fract (g ℓ) < 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hg0 : Int.fract (g 0) = Int.fract ((m : ℝ) ^ c) := by simp [g]
      have hg_rem : Int.fract (g (⌊c⌋₊ + 1)) = Int.fract (taylorRem c (m : ℝ) (h : ℝ)) := by
        rw [hg_rem_eq]
      have htail_fr : ∑ k ∈ Finset.range ⌊c⌋₊, Int.fract (g (k + 1)) ≤
          1 / 4 + ((⌊c⌋₊ - 1 : ℕ) : ℝ) * (1 / (4 * c)) := by
        obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊c⌋₊ ≠ 0)
        rw [hk₀, Finset.sum_range_succ']
        have hg1 : Int.fract (g 1) = Int.fract ((h : ℝ) * (c * (m : ℝ) ^ (c - 1))) := by
          simp [g]
        have hrest : ∑ j ∈ Finset.range k₀, Int.fract (g (j + 2)) ≤
            (k₀ : ℝ) * (1 / (4 * c)) := by
          calc ∑ j ∈ Finset.range k₀, Int.fract (g (j + 2))
              ≤ ∑ _j ∈ Finset.range k₀, (1 / (4 * c)) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj_le : j + 2 ≤ ⌊c⌋₊ := by
                  have := Finset.mem_range.mp hj; rw [hk₀]; omega
                rw [hg_mid_eq j hj_le]
                exact (hhi_bounds (j + 2) (Finset.mem_Icc.mpr ⟨by omega, hj_le⟩)).2.le
            _ = (k₀ : ℝ) * (1 / (4 * c)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp only [Nat.succ_sub_one]
        rw [hg1, add_comm]
        linarith [h1_fr]
      have hfl_le_c : ((⌊c⌋₊ - 1 : ℕ) : ℝ) ≤ c := by
        have h1 : ((⌊c⌋₊ - 1 : ℕ) : ℝ) ≤ (⌊c⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ 1)
        exact h1.trans (Nat.floor_le hc_pos.le)
      have hquot_le : ((⌊c⌋₊ - 1 : ℕ) : ℝ) * (1 / (4 * c)) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      rw [hg0, hg_rem]
      linarith
    have hfl_eq : ⌊((m + h : ℕ) : ℝ) ^ c⌋ = ∑ ℓ ∈ Finset.range (⌊c⌋₊ + 2), ⌊g ℓ⌋ := by
      rw [htaylor_eq]
      exact floor_sum_eq_sum_floor_of_sum_fract_lt_one _ _ hsum_fract_lt
    rw [hfl_eq, Finset.sum_range_succ, Finset.sum_range_succ']
    have hmod0 : ⌊g 0⌋ ≡ (r : ℤ) [ZMOD (R : ℤ)] := by simpa [g] using h0_mod
    have hmod_rem : ⌊g (⌊c⌋₊ + 1)⌋ ≡ 0 [ZMOD (R : ℤ)] := by
      rw [hg_rem_eq, hrem_fl]
    have hmod_mid : ∑ k ∈ Finset.range ⌊c⌋₊, ⌊g (k + 1)⌋ ≡ (h : ℤ) [ZMOD (R : ℤ)] := by
      obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊c⌋₊ ≠ 0)
      rw [hk₀, Finset.sum_range_succ']
      have hmod1 : ⌊g 1⌋ ≡ (h : ℤ) [ZMOD (R : ℤ)] := by simpa [g] using h1_mod
      have hmod_rest : ∀ m_idx : ℕ, m_idx ≤ k₀ →
          ∑ j ∈ Finset.range m_idx, ⌊g (j + 2)⌋ ≡ 0 [ZMOD (R : ℤ)] := by
        intro m_idx
        induction m_idx with
        | zero => intro _; simp
        | succ m_idx ih =>
          intro hm_le
          rw [Finset.sum_range_succ]
          have hj_le : m_idx + 2 ≤ ⌊c⌋₊ := by rw [hk₀]; omega
          have hterm_mod : ⌊g (m_idx + 2)⌋ ≡ 0 [ZMOD (R : ℤ)] := by
            rw [hg_mid_eq m_idx hj_le]
            exact (hhi_bounds (m_idx + 2) (Finset.mem_Icc.mpr ⟨by omega, hj_le⟩)).1
          simpa only [add_zero] using (ih (by omega)).add hterm_mod
      simpa only [zero_add] using (hmod_rest k₀ le_rfl).add hmod1
    exact ((hmod_mid.add hmod0).add hmod_rem).trans
      (by rw [add_comm (h : ℤ) (r : ℤ), add_zero])

end FracGame

/-! ### Subsection 3.2: Discrepancy Bound for Scaled Taylor Derivatives -/

section DiscrepancyBound

/-- The $N$-tuple of $(\lfloor c \rfloor + 1)$-dimensional Taylor-derivative vectors
$$x_n = \left(\frac{\gamma_c(\ell) (N + n)^{c - \ell}}{R}\right)_{0 \le \ell \le \lfloor c \rfloor}
\qquad (1 \le n \le N)$$
indexed by $n \in \mathrm{Fin}\,N$ (corresponding to $N + n.\mathrm{val} + 1 \in (N, 2N]$). -/
noncomputable def linApproxTuple (c : ℝ) (R N : ℕ) : Fin N → Fin (⌊c⌋₊ + 1) → ℝ :=
  fun n ℓ ↦ gammaCoeff c ℓ.val * ((N + n.val + 1 : ℕ) : ℝ) ^ (c - (ℓ.val : ℝ)) / (R : ℝ)

/-- Defining equation for `Papers.arxiv_2104_11701.linApproxTuple`. -/
theorem linApproxTuple_def (c : ℝ) (R N : ℕ) (n : Fin N) (ℓ : Fin (⌊c⌋₊ + 1)) :
    linApproxTuple c R N n ℓ =
      gammaCoeff c ℓ.val * ((N + n.val + 1 : ℕ) : ℝ) ^ (c - (ℓ.val : ℝ)) / (R : ℝ) := rfl

private lemma reindex_sum_Ioc_eq_sum_fin (N : ℕ) {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    (∑ m ∈ Finset.Ioc N (2 * N), f m) = ∑ n : Fin N, f (N + n.val + 1) := by
  refine Finset.sum_bij (fun m hm ↦ ⟨m - (N + 1), by
      have hm' := Finset.mem_Ioc.mp hm; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      have h1 := Finset.mem_Ioc.mp hm₁
      have h2 := Finset.mem_Ioc.mp hm₂
      have hv : m₁ - (N + 1) = m₂ - (N + 1) := congrArg Fin.val h
      omega)
    (fun n _ ↦ ⟨N + n.val + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
      Fin.ext (by dsimp; omega)⟩)
    (fun m hm ↦ by
      have hm' := Finset.mem_Ioc.mp hm
      dsimp only
      congr 1; omega)

private lemma rpow_ge_of_ceil_le {B e : ℝ} (hB : 0 < B) (he : 0 < e) {R : ℕ}
    (hR : ⌈B ^ (1 / e)⌉₊ + 2 ≤ R) :
    B ≤ (R : ℝ) ^ e := by
  have hceil : B ^ (1 / e) ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈B ^ (1 / e)⌉₊ ≤ R))
  have hr := Real.rpow_le_rpow (by positivity) hceil he.le
  rwa [← Real.rpow_mul hB.le, one_div_mul_cancel he.ne', Real.rpow_one] at hr

/-- **Quantitative discrepancy bound for Lemma 7**: for every non-integer real
$c > 1$, there exist constants $R_0 \in \mathbb{N}$ and $C > 0$ depending only on $c$ such that for
all $R \ge R_0$, setting $N = \lfloor R^{\beta(c)} / 2 \rfloor_+$, the normalized box discrepancy of
`linApproxTuple c R N` satisfies
$$D_N(X) \le C R^{-(c + 2)}.$$ -/
theorem boxDiscrepancy_linApproxTuple_le {c : ℝ} (hc : 1 < c) (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) :
    ∃ (R₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ R : ℕ, R₀ ≤ R →
      boxDiscrepancy (linApproxTuple c R ⌊(R : ℝ) ^ linApproxExp c / 2⌋₊) ≤
        C * (R : ℝ) ^ (-(c + 2)) := by
  obtain ⟨A, B, hB_pos, htrig⟩ := exists_trigSum_rpow_tuple_le hc hc_nat
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hθ_pos : 0 < trigSavingExp c := trigSavingExp_pos_of_one_lt hc hc_nat
  have hθ_lt1 : trigSavingExp c < 1 := trigSavingExp_lt_one hc
  have hβ_pos : 0 < linApproxExp c := linApproxExp_pos hc hc_nat
  have hδ_pos : 0 < Real.distInt c := by
    refine lt_of_le_of_ne (Real.distInt_nonneg c) (Ne.symm fun h0 ↦ ?_)
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
    have hm_pos : (0 : ℤ) < m := by
      exact_mod_cast (hm ▸ hc_pos : (0 : ℝ) < (m : ℝ))
    lift m to ℕ using hm_pos.le
    exact hc_nat m hm
  set m₀ : ℕ := ⌊c⌋₊
  set s : ℕ := m₀ + 1
  set β : ℝ := linApproxExp c
  set θ : ℝ := trigSavingExp c
  set δ : ℝ := Real.distInt c
  let Γ_max : ℝ := (Finset.range s).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m₀)⟩
    (gammaCoeff c)
  have hΓ_ge1 : 1 ≤ Γ_max :=
    (gammaCoeff_zero c).symm.trans_le
      (Finset.le_sup' (gammaCoeff c) (Finset.mem_range.mpr (Nat.succ_pos m₀)))
  have hΓ_pos : 0 < Γ_max := zero_lt_one.trans_le hΓ_ge1
  have hβ_mul_θ : β * θ / (c + 2) = c + 2 := by
    dsimp only [β, θ]
    rw [linApproxExp_eq_div_trigSavingExp]
    field_simp [hθ_pos.ne']
    rw [div_self hθ_pos.ne']
  have hβ_mul_δ : β * (δ / 2) = (2 : ℝ) ^ (c + 1) * (c + 2) ^ 2 := by
    dsimp only [β, δ]
    rw [linApproxExp_def, show c + 2 = (c + 1) + 1 by ring, Real.rpow_add two_pos,
      Real.rpow_one]
    field_simp [hδ_pos.ne']
    rw [div_self hδ_pos.ne']
  have h_big_exp : c + 1 < β * (δ / 2) := by
    rw [hβ_mul_δ]
    have h2_gt2 : (2 : ℝ) < (2 : ℝ) ^ (c + 1) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : (1 : ℝ) < c + 1)
    have hsq_gt9 : (9 : ℝ) < (c + 2) ^ 2 := by nlinarith
    nlinarith
  set M_N : ℝ := max 4 (A + 1)
  set B_big : ℝ := 4 * Γ_max * (2 : ℝ) ^ (c + 2)
  set e_big : ℝ := β * (δ / 2) - (c + 1)
  have he_big_pos : 0 < e_big := sub_pos.mpr h_big_exp
  set R₁ : ℕ := ⌈(2 * M_N) ^ (1 / β)⌉₊ + 2
  set R₂ : ℕ := ⌈(4 * B_big) ^ (1 / e_big)⌉₊ + 2
  set R₀ : ℕ := max R₁ R₂
  set C_final : ℝ := (3 / 2 : ℝ) ^ s * (2 + 5 ^ s * B) * (4 : ℝ) ^ (θ / (c + 2))
  have hC_final_pos : 0 < C_final := by positivity
  refine ⟨R₀, C_final, hC_final_pos, fun R hR ↦ ?_⟩
  have hR_ge2 : 2 ≤ R := by
    have : 2 ≤ R₁ := by omega
    omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  set N : ℕ := ⌊(R : ℝ) ^ β / 2⌋₊
  have hR_rpow_ge_2MN : 2 * M_N ≤ (R : ℝ) ^ β :=
    rpow_ge_of_ceil_le (by positivity) hβ_pos ((le_max_left R₁ R₂).trans hR)
  have hN_gt_A : A < (N : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((R : ℝ) ^ β / 2)
    have hMN : A + 1 ≤ M_N := le_max_right 4 (A + 1)
    linarith
  have hN_ge1 : 1 ≤ N := by
    have hfl := Nat.lt_floor_add_one ((R : ℝ) ^ β / 2)
    have hMN : 4 ≤ M_N := le_max_left 4 (A + 1)
    have hN_gt3 : (3 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  have hN_ge1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hN_le_half : (N : ℝ) ≤ (R : ℝ) ^ β / 2 := Nat.floor_le (by positivity)
  have hN_ge_quarter : (R : ℝ) ^ β / 4 ≤ (N : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((R : ℝ) ^ β / 2)
    have hMN : 4 ≤ M_N := le_max_left 4 (A + 1)
    linarith
  -- Key comparison: $B_{\mathrm{big}} R^{c+1} \le N^{\delta / 2}$.
  have hN_delta_ge_big : B_big * (R : ℝ) ^ (c + 1) ≤ (N : ℝ) ^ (δ / 2) := by
    have hR_ebig : 4 * B_big ≤ (R : ℝ) ^ e_big :=
      rpow_ge_of_ceil_le (by positivity) he_big_pos ((le_max_right R₁ R₂).trans hR)
    have hR_big_prod : 4 * (B_big * (R : ℝ) ^ (c + 1)) ≤ (R : ℝ) ^ (β * (δ / 2)) := by
      have hsplit : (R : ℝ) ^ (β * (δ / 2)) = (R : ℝ) ^ e_big * (R : ℝ) ^ (c + 1) := by
        rw [← Real.rpow_add hR_pos]; congr 1; dsimp [e_big]; ring
      rw [hsplit]
      calc 4 * (B_big * (R : ℝ) ^ (c + 1))
          = (4 * B_big) * (R : ℝ) ^ (c + 1) := by ring
        _ ≤ (R : ℝ) ^ e_big * (R : ℝ) ^ (c + 1) :=
            mul_le_mul_of_nonneg_right hR_ebig (Real.rpow_nonneg hR_pos.le _)
    have hδ2_le1 : δ / 2 ≤ 1 := by linarith [Real.distInt_le_half c]
    have hq_pow : (R : ℝ) ^ (β * (δ / 2)) / 4 ≤ ((R : ℝ) ^ β / 4) ^ (δ / 2) := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_mul hR_pos.le,
        div_le_div_iff_of_pos_left (by positivity) (by norm_num) (by positivity)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hδ2_le1).trans
        (by norm_num)
    have hN_pow : ((R : ℝ) ^ β / 4) ^ (δ / 2) ≤ (N : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow (by positivity) hN_ge_quarter (by positivity)
    linarith
  have hR_le_N_delta : (R : ℝ) ≤ (N : ℝ) ^ (δ / 2) := by
    have hR_le_Rc1 : (R : ℝ) ≤ (R : ℝ) ^ (c + 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith : (1 : ℝ) ≤ c + 1)
    have h2c : (1 : ℝ) ≤ (2 : ℝ) ^ (c + 2) := Real.one_le_rpow one_le_two (by linarith)
    have h1_le_Bbig : (1 : ℝ) ≤ B_big := by dsimp [B_big]; nlinarith
    nlinarith
  -- Set frequency cutoff $K = \lceil N^{\theta / (c + 2)} \rceil_+$.
  set e_K : ℝ := θ / (c + 2)
  have he_K_pos : 0 < e_K := div_pos hθ_pos (by linarith)
  have he_K_le1 : e_K ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  set K : ℕ := ⌈(N : ℝ) ^ e_K⌉₊
  have hK_ge1 : 1 ≤ K := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_ge1
  have hN_eK_le_K : (N : ℝ) ^ e_K ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le_two_N_eK : (K : ℝ) ≤ 2 * (N : ℝ) ^ e_K := by
    have hceil_lt := Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le e_K)
    have h1_le_NeK : (1 : ℝ) ≤ (N : ℝ) ^ e_K := Real.one_le_rpow hN_ge1_real he_K_pos.le
    linarith
  have hK_le_R_c2 : (K : ℝ) ≤ 2 * (R : ℝ) ^ (c + 2) := by
    have hNeK_le : (N : ℝ) ^ e_K ≤ (R : ℝ) ^ (c + 2) := by
      calc (N : ℝ) ^ e_K
          ≤ ((R : ℝ) ^ β / 2) ^ e_K := Real.rpow_le_rpow hN_pos.le hN_le_half he_K_pos.le
        _ ≤ ((R : ℝ) ^ β) ^ e_K := Real.rpow_le_rpow (by positivity) (by linarith) he_K_pos.le
        _ = (R : ℝ) ^ (β * e_K) := (Real.rpow_mul hR_pos.le _ _).symm
        _ = (R : ℝ) ^ (c + 2) := by congr 1; dsimp [e_K]; rw [← mul_div_assoc, hβ_mul_θ]
    linarith
  -- Bound each exponential sum for $k \in \mathrm{freqBox}\,s\,K$ using Lemma 2.
  have hfreq_bound : ∀ k ∈ NumberTheory.Discrepancy.freqBox s K,
      ‖(1 / (N : ℂ)) * ∑ n : Fin N,
          CircleMethod.stdExp (∑ ℓ : Fin s, (k ℓ : ℝ) * linApproxTuple c R N n ℓ)‖ ≤
        B * (N : ℝ) ^ (-θ) := by
    intro k hk
    have hk_ne0 : k ≠ 0 := (NumberTheory.Discrepancy.mem_freqBox.mp hk).1
    let a : Fin s → ℝ := fun ℓ ↦ (R : ℝ)⁻¹ * (k ℓ : ℝ) * gammaCoeff c ℓ.val
    have ha_ne0 : a ≠ 0 := by
      intro ha0
      apply hk_ne0
      ext ℓ
      have hℓ0 : a ℓ = 0 := congrFun ha0 ℓ
      have hγ_pos := gammaCoeff_pos_of_le_floor hc_pos (Nat.lt_succ_iff.mp ℓ.isLt)
      have hkℓ0 : (k ℓ : ℝ) = 0 := by
        rcases mul_eq_zero.mp hℓ0 with h1 | h2
        · rcases mul_eq_zero.mp h1 with hR0 | hk0
          · exact absurd hR0 (inv_ne_zero hR_pos.ne')
          · exact hk0
        · exact absurd h2 hγ_pos.ne'
      exact Int.cast_eq_zero.mp hkℓ0
    have ha_bd : ∀ ℓ : Fin s, a ℓ = 0 ∨
        ((N : ℝ) ^ (-δ / 2) ≤ |a ℓ| ∧ |a ℓ| ≤ (N : ℝ) ^ (δ / 2)) := by
      intro ℓ
      by_cases hkℓ : k ℓ = 0
      · left; simp [a, hkℓ]
      · right
        have hγ_ge1 := one_le_gammaCoeff_of_le_floor hc_pos (Nat.lt_succ_iff.mp ℓ.isLt)
        have hγ_le_max : gammaCoeff c ℓ.val ≤ Γ_max :=
          Finset.le_sup' (gammaCoeff c) (Finset.mem_range.mpr ℓ.isLt)
        have hk_ge1 : (1 : ℝ) ≤ |(k ℓ : ℝ)| := by exact_mod_cast Int.one_le_abs hkℓ
        have hk_le_K : |(k ℓ : ℝ)| ≤ (K : ℝ) := by
          have hmem := (NumberTheory.Discrepancy.mem_freqBox.mp hk).2 ℓ
          exact_mod_cast hmem
        have ha_abs : |a ℓ| = (R : ℝ)⁻¹ * |(k ℓ : ℝ)| * gammaCoeff c ℓ.val := by
          dsimp [a]
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hR_pos),
            abs_of_pos (zero_lt_one.trans_le hγ_ge1)]
        refine ⟨?_, ?_⟩
        · have hN_inv_le : (N : ℝ) ^ (-δ / 2) ≤ (R : ℝ)⁻¹ := by
            rw [show -δ / 2 = -(δ / 2) by ring, Real.rpow_neg hN_pos.le]
            exact inv_anti₀ hR_pos hR_le_N_delta
          have hR_inv_le : (R : ℝ)⁻¹ ≤ |a ℓ| := by
            rw [ha_abs]
            calc (R : ℝ)⁻¹ = (R : ℝ)⁻¹ * 1 * 1 := by ring
              _ ≤ (R : ℝ)⁻¹ * |(k ℓ : ℝ)| * gammaCoeff c ℓ.val := by gcongr
          exact hN_inv_le.trans hR_inv_le
        · rw [ha_abs]
          have hprod_le : (R : ℝ)⁻¹ * |(k ℓ : ℝ)| * gammaCoeff c ℓ.val ≤
              B_big * (R : ℝ) ^ (c + 1) := by
            have hR_c2_eq : (R : ℝ)⁻¹ * (R : ℝ) ^ (c + 2) = (R : ℝ) ^ (c + 1) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hR_pos]
              congr 1; ring
            calc (R : ℝ)⁻¹ * |(k ℓ : ℝ)| * gammaCoeff c ℓ.val
                ≤ (R : ℝ)⁻¹ * (2 * (R : ℝ) ^ (c + 2)) * Γ_max := by
                  have hk_bd := hk_le_K.trans hK_le_R_c2
                  gcongr
              _ = 2 * Γ_max * ((R : ℝ)⁻¹ * (R : ℝ) ^ (c + 2)) := by ring
              _ = 2 * Γ_max * (R : ℝ) ^ (c + 1) := by rw [hR_c2_eq]
              _ ≤ B_big * (R : ℝ) ^ (c + 1) := by
                  have h2c : (1 : ℝ) ≤ (2 : ℝ) ^ (c + 2) :=
                    Real.one_le_rpow one_le_two (by linarith)
                  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR_pos.le _)
                  dsimp [B_big]; nlinarith
          exact hprod_le.trans hN_delta_ge_big
    have hsum_eq :
        (∑ n : Fin N, CircleMethod.stdExp (∑ ℓ : Fin s, (k ℓ : ℝ) * linApproxTuple c R N n ℓ)) =
          ∑ m ∈ Finset.Ioc N (2 * N),
            CircleMethod.stdExp (∑ ℓ : Fin s, a ℓ * (m : ℝ) ^ (c - (ℓ.val : ℝ))) := by
      rw [reindex_sum_Ioc_eq_sum_fin]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [linApproxTuple_def]
      dsimp only [a]
      ring
    have htrig_app := htrig N hN_gt_A a ha_ne0 ha_bd
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, hsum_eq]
    calc (1 / (N : ℝ)) *
          ‖∑ m ∈ Finset.Ioc N (2 * N),
            CircleMethod.stdExp (∑ ℓ : Fin s, a ℓ * (m : ℝ) ^ (c - (ℓ.val : ℝ)))‖
        ≤ (1 / (N : ℝ)) * (B * (N : ℝ) ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left htrig_app (by positivity)
      _ = B * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (1 - θ)) := by
          rw [Real.rpow_neg_one, one_div]; ring
      _ = B * (N : ℝ) ^ (-θ) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
  -- Apply `boxDiscrepancy_le_etks` (Lemma 1) and conclude
  -- $D_N(X) \le C_{\mathrm{final}} R^{-(c+2)}$.
  have hetks := boxDiscrepancy_le_etks hN_ge1 (linApproxTuple c R N) K
  have hfreq_sum_le :
      (∑ k ∈ NumberTheory.Discrepancy.freqBox s K,
        (1 / NumberTheory.Discrepancy.prodWeight k) *
          ‖(1 / (N : ℂ)) * ∑ n : Fin N,
            CircleMethod.stdExp (∑ ℓ : Fin s, (k ℓ : ℝ) * linApproxTuple c R N n ℓ)‖) ≤
        ((2 * (K : ℝ) + 1) ^ s) * (B * (N : ℝ) ^ (-θ)) := by
    calc (∑ k ∈ NumberTheory.Discrepancy.freqBox s K,
          (1 / NumberTheory.Discrepancy.prodWeight k) *
            ‖(1 / (N : ℂ)) * ∑ n : Fin N,
              CircleMethod.stdExp (∑ ℓ : Fin s, (k ℓ : ℝ) * linApproxTuple c R N n ℓ)‖)
        ≤ ∑ _k ∈ NumberTheory.Discrepancy.freqBox s K, (B * (N : ℝ) ^ (-θ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hw_le1 : 1 / NumberTheory.Discrepancy.prodWeight k ≤ 1 :=
            div_le_one_of_le₀ (NumberTheory.Discrepancy.one_le_prodWeight k)
              (NumberTheory.Discrepancy.prodWeight_pos k).le
          calc (1 / NumberTheory.Discrepancy.prodWeight k) *
                ‖(1 / (N : ℂ)) * ∑ n : Fin N,
                  CircleMethod.stdExp (∑ ℓ : Fin s, (k ℓ : ℝ) * linApproxTuple c R N n ℓ)‖
              ≤ 1 * (B * (N : ℝ) ^ (-θ)) :=
                mul_le_mul hw_le1 (hfreq_bound k hk) (norm_nonneg _) zero_le_one
            _ = B * (N : ℝ) ^ (-θ) := one_mul _
      _ = ((NumberTheory.Discrepancy.freqBox s K).card : ℝ) * (B * (N : ℝ) ^ (-θ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (K : ℝ) + 1) ^ s) * (B * (N : ℝ) ^ (-θ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (NumberTheory.Discrepancy.freqBox s K).card ≤ (2 * K + 1) ^ s := by
            rw [NumberTheory.Discrepancy.card_freqBox]
            exact Nat.sub_le _ 1
          exact_mod_cast hcard
  have hterm1_le : 2 / ((K : ℝ) + 1) ≤ 2 * (N : ℝ) ^ (-e_K) := by
    calc 2 / ((K : ℝ) + 1) ≤ 2 / (N : ℝ) ^ e_K :=
          div_le_div_of_nonneg_left zero_le_two (Real.rpow_pos_of_pos hN_pos _) (by linarith)
      _ = 2 * (N : ℝ) ^ (-e_K) := by rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
  have hterm2_le : ((2 * (K : ℝ) + 1) ^ s) * (B * (N : ℝ) ^ (-θ)) ≤
      5 ^ s * B * (N : ℝ) ^ (-e_K) := by
    have h2K1 : 2 * (K : ℝ) + 1 ≤ 5 * (N : ℝ) ^ e_K := by
      have h1_le_NeK : (1 : ℝ) ≤ (N : ℝ) ^ e_K := Real.one_le_rpow hN_ge1_real he_K_pos.le
      linarith
    have hs_le_c1 : (s : ℝ) ≤ c + 1 := by
      dsimp [s, m₀]; push_cast; linarith [Nat.floor_le hc_pos.le]
    have hexp_le : e_K * (s : ℝ) - θ ≤ -e_K := by
      dsimp only [e_K]
      have h1 : θ / (c + 2) * (s : ℝ) ≤ θ / (c + 2) * (c + 1) := by gcongr
      have h2 : θ / (c + 2) * (c + 1) - θ = -(θ / (c + 2)) := by field_simp; ring
      linarith
    calc ((2 * (K : ℝ) + 1) ^ s) * (B * (N : ℝ) ^ (-θ))
        ≤ ((5 * (N : ℝ) ^ e_K) ^ s) * (B * (N : ℝ) ^ (-θ)) := by gcongr
      _ = 5 ^ s * B * (((N : ℝ) ^ e_K) ^ (s : ℝ) * (N : ℝ) ^ (-θ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ e_K) s]; ring
      _ = 5 ^ s * B * (N : ℝ) ^ (e_K * (s : ℝ) - θ) := by
          rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]; congr 2
      _ ≤ 5 ^ s * B * (N : ℝ) ^ (-e_K) := by
          gcongr
  have hN_neg_eK_le : (N : ℝ) ^ (-e_K) ≤ (4 : ℝ) ^ e_K * (R : ℝ) ^ (-(c + 2)) := by
    have hinv : (N : ℝ) ^ (-e_K) ≤ ((R : ℝ) ^ β / 4) ^ (-e_K) := by
      rw [Real.rpow_neg hN_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hN_ge_quarter he_K_pos.le)
    have hpow_eq : ((R : ℝ) ^ β / 4) ^ (-e_K) = (4 : ℝ) ^ e_K * (R : ℝ) ^ (-(c + 2)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_mul hR_pos.le]
      have hexp_eq : β * (-e_K) = -(c + 2) := by
        dsimp only [e_K]; rw [mul_neg, ← mul_div_assoc, hβ_mul_θ]
      rw [hexp_eq, mul_comm]
    linarith
  calc boxDiscrepancy (linApproxTuple c R N)
      ≤ (3 / 2 : ℝ) ^ s * (2 / ((K : ℝ) + 1) +
          ∑ k ∈ NumberTheory.Discrepancy.freqBox s K,
            (1 / NumberTheory.Discrepancy.prodWeight k) *
              ‖(1 / (N : ℂ)) * ∑ n : Fin N,
                CircleMethod.stdExp (∑ ℓ : Fin s, (k ℓ : ℝ) * linApproxTuple c R N n ℓ)‖) := hetks
    _ ≤ (3 / 2 : ℝ) ^ s * (2 * (N : ℝ) ^ (-e_K) + 5 ^ s * B * (N : ℝ) ^ (-e_K)) := by
        gcongr; exact hfreq_sum_le.trans hterm2_le
    _ = (3 / 2 : ℝ) ^ s * (2 + 5 ^ s * B) * (N : ℝ) ^ (-e_K) := by ring
    _ ≤ (3 / 2 : ℝ) ^ s * (2 + 5 ^ s * B) * ((4 : ℝ) ^ e_K * (R : ℝ) ^ (-(c + 2))) := by
        gcongr
    _ = C_final * (R : ℝ) ^ (-(c + 2)) := by dsimp [C_final, e_K]; ring

/-- **Lemma 7**: for every non-integer real $c > 1$, as $R \to \infty$ the
normalized box discrepancy $D_N(X)$ satisfies $D_N(X) = o_c(R^{-(c+1)})$ (and hence also
$D_N(X) = o_c(R^{c+1})$). -/
theorem isLittleO_boxDiscrepancy_linApproxTuple {c : ℝ} (hc : 1 < c)
    (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) :
    (fun R : ℕ ↦ boxDiscrepancy (linApproxTuple c R ⌊(R : ℝ) ^ linApproxExp c / 2⌋₊))
      =o[atTop] (fun R : ℕ ↦ (R : ℝ) ^ (-(c + 1))) := by
  obtain ⟨R₀, C, hC_pos, hbd⟩ := boxDiscrepancy_linApproxTuple_le hc hc_nat
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hc_pos : 0 < c := zero_lt_one.trans hc
  set R₁ : ℕ := ⌈C / ε⌉₊ + 1
  rw [Filter.eventually_atTop]
  refine ⟨max R₀ (max R₁ 1), fun R hR ↦ ?_⟩
  have hR_ge_R₀ : R₀ ≤ R := (le_max_left _ _).trans hR
  have hR_ge_R₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR_ge1 : 1 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_ge1
  have hR_gt_C_div : C / ε < (R : ℝ) := by
    have h1 : C / ε ≤ (⌈C / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (R₁ : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR_ge_R₁
    have h3 : (⌈C / ε⌉₊ : ℝ) + 1 = (R₁ : ℝ) := by push_cast [R₁]; ring
    linarith
  have hC_le_epsR : C ≤ ε * (R : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hR_gt_C_div
    linarith
  have hsplit : (R : ℝ) ^ (-(c + 2)) = (R : ℝ) ^ (-1 : ℝ) * (R : ℝ) ^ (-(c + 1)) := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  rw [Real.norm_of_nonneg (boxDiscrepancy_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _)]
  calc boxDiscrepancy (linApproxTuple c R ⌊(R : ℝ) ^ linApproxExp c / 2⌋₊)
      ≤ C * (R : ℝ) ^ (-(c + 2)) := hbd R hR_ge_R₀
    _ = (C * (R : ℝ) ^ (-1 : ℝ)) * (R : ℝ) ^ (-(c + 1)) := by rw [hsplit]; ring
    _ ≤ ε * (R : ℝ) ^ (-(c + 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR_pos.le _)
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hR_pos]
        exact hC_le_epsR

end DiscrepancyBound

/-! ### Subsection 3.3: Proof of Theorem 3 -/

section MainApproxTheorem

/-- **Theorem 3**: let $c \in (1, \infty) \setminus \mathbb{N}$,
$\beta = 2^{c+2} (c + 2)^2 / \|c\|$, and $H \ge 1$. For every sufficiently large integer $R$ and
every residue $r \in \{0, \dots, R - 1\}$, there exists a positive integer $m \le R^\beta$ such
that
$$\forall h \in [1, H] \colon \quad \lfloor (m + h)^c \rfloor \equiv r + h \pmod{R}.$$ -/
theorem exists_le_rpow_forall_Icc_floor_add_rpow_modEq {c : ℝ} (hc : 1 < c)
    (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) {H : ℕ} (hH : 1 ≤ H) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ r : ℕ, r < R →
      ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ (R : ℝ) ^ linApproxExp c ∧
        ∀ h ∈ Finset.Icc 1 H, ⌊((m + h : ℕ) : ℝ) ^ c⌋ ≡ (r + h : ℤ) [ZMOD (R : ℤ)] := by
  obtain ⟨R_disc, C_disc, hC_disc_pos, hbd⟩ := boxDiscrepancy_linApproxTuple_le hc hc_nat
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hβ_pos : 0 < linApproxExp c := linApproxExp_pos hc hc_nat
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hfl_ge1 : 1 ≤ ⌊c⌋₊ := Nat.floor_pos.mpr hc.le
  have hfr_pos : 0 < Int.fract c := by
    refine lt_of_le_of_ne (Int.fract_nonneg c) (Ne.symm fun h0 ↦ ?_)
    have hfl_int : ⌊c⌋ = (⌊c⌋₊ : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast Nat.floor_le hc_pos.le,
        by exact_mod_cast Nat.lt_floor_add_one c⟩
    have heq : c = (⌊c⌋₊ : ℝ) := by
      have hfr : Int.fract c = c - (⌊c⌋₊ : ℝ) := by rw [Int.fract, hfl_int, Int.cast_natCast]
      linarith
    exact hc_nat ⌊c⌋₊ heq
  have hfr_lt1 : Int.fract c < 1 := Int.fract_lt_one c
  have h1_sub_fr_pos : 0 < 1 - Int.fract c := sub_pos.mpr hfr_lt1
  set m₀ : ℕ := ⌊c⌋₊
  set s : ℕ := m₀ + 1
  set β : ℝ := linApproxExp c
  let w : Fin s → ℝ := fun ℓ ↦
    if ℓ.val = 0 then 1 / 4
    else if ℓ.val = 1 then 1 / (4 * (H : ℝ))
    else 1 / (4 * c * (H : ℝ) ^ ℓ.val)
  have hw_pos : ∀ ℓ : Fin s, 0 < w ℓ := fun ℓ ↦ by
    dsimp only [w]
    split_ifs <;> positivity
  have hw_le1 : ∀ ℓ : Fin s, w ℓ ≤ 1 := fun ℓ ↦ by
    dsimp only [w]
    split_ifs with h0 h1
    · norm_num
    · exact div_le_one_of_le₀ (by linarith) (by positivity)
    · have hHℓ : (1 : ℝ) ≤ (H : ℝ) ^ ℓ.val := one_le_pow₀ hH_ge1
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  set c_box : ℝ := ∏ ℓ : Fin s, w ℓ
  have hc_box_pos : 0 < c_box := Finset.prod_pos fun ℓ _ ↦ hw_pos ℓ
  -- Choose $R_0$ large enough so that $R \ge 2$, $D_N(X) < c_{\mathrm{box}} R^{-s}$, and
  -- $(N + 1)^{1 - \{c\}} > 4 (c H)^{c + 1}$.
  have hs_le_c1 : (s : ℝ) ≤ c + 1 := by
    dsimp [s, m₀]; push_cast; linarith [Nat.floor_le hc_pos.le]
  set B_rem : ℝ := 4 * (c * (H : ℝ)) ^ (c + 1) + 1
  have hB_rem_pos : 0 < B_rem := by positivity
  set R_box : ℕ := ⌈C_disc / c_box⌉₊ + 2
  set R_rem : ℕ := ⌈(4 * B_rem ^ (1 / (1 - Int.fract c))) ^ (1 / β)⌉₊ + 2
  set R₀ : ℕ := max R_disc (max R_box R_rem)
  refine ⟨R₀, fun R hR r hrR ↦ ?_⟩
  have hR_ge_disc : R_disc ≤ R := (le_max_left _ _).trans hR
  have hR_ge_box : R_box ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR_ge_rem : R_rem ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR_ge2 : 2 ≤ R := by
    have : 2 ≤ R_box := by omega
    omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  set N : ℕ := ⌊(R : ℝ) ^ β / 2⌋₊
  have hR_pow_rem : 4 * B_rem ^ (1 / (1 - Int.fract c)) ≤ (R : ℝ) ^ β :=
    rpow_ge_of_ceil_le (by positivity) hβ_pos hR_ge_rem
  have hN_ge1 : 1 ≤ N := by
    have hfl := Nat.lt_floor_add_one ((R : ℝ) ^ β / 2)
    have hB_rem_ge1 : (1 : ℝ) ≤ B_rem := by
      change (1 : ℝ) ≤ 4 * (c * (H : ℝ)) ^ (c + 1) + 1
      linarith [show (0 : ℝ) ≤ 4 * (c * (H : ℝ)) ^ (c + 1) by positivity]
    have hB_ge1 : (1 : ℝ) ≤ B_rem ^ (1 / (1 - Int.fract c)) :=
      Real.one_le_rpow hB_rem_ge1 (by positivity)
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  -- Define target box $[a, b) \subseteq [0, 1)^s$.
  let a : Fin s → ℝ := fun ℓ ↦
    if ℓ.val = 0 then (r : ℝ) / (R : ℝ)
    else if ℓ.val = 1 then 1 / (R : ℝ)
    else 0
  let b : Fin s → ℝ := fun ℓ ↦ a ℓ + w ℓ / (R : ℝ)
  have ha_mem : a ∈ Set.Icc (0 : Fin s → ℝ) 1 := by
    refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · dsimp only [a]; split_ifs <;> positivity
    · dsimp only [a]
      split_ifs with h0 h1
      · exact div_le_one_of_le₀ (by exact_mod_cast hrR.le) hR_pos.le
      · exact div_le_one_of_le₀ hR_ge1 hR_pos.le
      · exact zero_le_one
  have hb_mem : b ∈ Set.Icc (0 : Fin s → ℝ) 1 := by
    refine ⟨fun ℓ ↦ add_nonneg (ha_mem.1 ℓ) (by positivity), fun ℓ ↦ ?_⟩
    simp only [Pi.one_apply]
    dsimp only [b, a, w]
    split_ifs with h0 h1
    · have hr_le : (r : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast hrR
      rw [← add_div, div_le_iff₀ hR_pos]
      linarith
    · have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
      have hH4 : (1 : ℝ) ≤ 4 * (H : ℝ) := by linarith
      have hw1 : 1 / (4 * (H : ℝ)) ≤ 1 := div_le_one_of_le₀ hH4 (by positivity)
      have hdiv : (1 + 1 / (4 * (H : ℝ))) / (R : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) hR_pos.le
      have heq : 1 / (R : ℝ) + (1 / (4 * (H : ℝ))) / (R : ℝ) =
          (1 + 1 / (4 * (H : ℝ))) / (R : ℝ) := (add_div _ _ _).symm
      linarith
    · have hw_le : 1 / (4 * c * (H : ℝ) ^ ℓ.val) ≤ 1 := by
        have hHℓ : (1 : ℝ) ≤ (H : ℝ) ^ ℓ.val := one_le_pow₀ hH_ge1
        exact div_le_one_of_le₀ (by nlinarith) (by positivity)
      have hdiv : (1 / (4 * c * (H : ℝ) ^ ℓ.val)) / (R : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (hw_le.trans hR_ge1) hR_pos.le
      linarith
  have hab : ∀ ℓ : Fin s, a ℓ ≤ b ℓ := fun ℓ ↦ le_add_of_nonneg_right (by positivity)
  have hvol_eq : (∏ ℓ : Fin s, (b ℓ - a ℓ)) = c_box * (R : ℝ) ^ (-(s : ℝ)) := by
    have hdiff : ∀ ℓ : Fin s, b ℓ - a ℓ = w ℓ * (R : ℝ)⁻¹ := fun ℓ ↦ by
      dsimp only [b]; ring
    simp_rw [hdiff, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast ((R : ℝ)⁻¹) s, Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le]
  have hdisc_lt_vol : boxDiscrepancy (linApproxTuple c R N) < ∏ ℓ : Fin s, (b ℓ - a ℓ) := by
    rw [hvol_eq]
    have hR_gt_C : C_disc / c_box < (R : ℝ) := by
      have h1 : C_disc / c_box ≤ (⌈C_disc / c_box⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (R_box : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR_ge_box
      have h3 : (⌈C_disc / c_box⌉₊ : ℝ) + 2 = (R_box : ℝ) := by push_cast [R_box]; ring
      linarith
    have hC_lt : C_disc < c_box * (R : ℝ) := by
      have h := (div_lt_iff₀ hc_box_pos).mp hR_gt_C
      linarith
    have hpow_le : (R : ℝ) ^ (-(c + 2)) ≤ (R : ℝ) ^ (-(s : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith)
    have hsplit : (R : ℝ) ^ (-(s : ℝ) - 1) = (R : ℝ) ^ (-(s : ℝ)) * (R : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR_pos]; congr 1
    calc boxDiscrepancy (linApproxTuple c R N)
        ≤ C_disc * (R : ℝ) ^ (-(c + 2)) := hbd R hR_ge_disc
      _ ≤ C_disc * ((R : ℝ) ^ (-(s : ℝ)) * (R : ℝ)⁻¹) := by
          rw [← hsplit]; exact mul_le_mul_of_nonneg_left hpow_le hC_disc_pos.le
      _ = (C_disc * (R : ℝ)⁻¹) * (R : ℝ) ^ (-(s : ℝ)) := by ring
      _ < c_box * (R : ℝ) ^ (-(s : ℝ)) := by
          refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hR_pos _)
          rw [← div_eq_mul_inv, div_lt_iff₀ hR_pos]
          linarith
  obtain ⟨n₀, hn₀⟩ :=
    exists_fract_mem_axisBox_of_boxDiscrepancy_lt hN_ge1 ha_mem hb_mem hab hdisc_lt_vol
  rw [NumberTheory.Discrepancy.mem_axisBox] at hn₀
  set m : ℕ := N + n₀.val + 1
  have hm1 : 1 ≤ m := by omega
  have hm_le_Rβ : (m : ℝ) ≤ (R : ℝ) ^ β := by
    have hm_le_2N : m ≤ 2 * N := by omega
    have hN_le : (N : ℝ) ≤ (R : ℝ) ^ β / 2 := Nat.floor_le (by positivity)
    have h2N_real : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm_le_2N
    linarith
  have hm_rem : 4 * (c * (H : ℝ)) ^ (c + 1) < (m : ℝ) ^ (1 - Int.fract c) := by
    have hfl := Nat.lt_floor_add_one ((R : ℝ) ^ β / 2)
    have hB_le_N1 : B_rem ^ (1 / (1 - Int.fract c)) ≤ (N : ℝ) + 1 := by linarith
    have hB_le_m : B_rem ^ (1 / (1 - Int.fract c)) ≤ (m : ℝ) :=
      hB_le_N1.trans (by exact_mod_cast (by omega : N + 1 ≤ m))
    have hr := Real.rpow_le_rpow (by positivity) hB_le_m h1_sub_fr_pos.le
    rw [← Real.rpow_mul hB_rem_pos.le, one_div_mul_cancel h1_sub_fr_pos.ne',
      Real.rpow_one] at hr
    dsimp only [B_rem] at hr
    linarith
  have hii : Int.fract ((m : ℝ) ^ c / (R : ℝ)) ∈
      Set.Ico ((r : ℝ) / (R : ℝ)) ((r : ℝ) / (R : ℝ) + 1 / (4 * (R : ℝ))) := by
    have h0 := hn₀ ⟨0, Nat.succ_pos m₀⟩
    simp only [linApproxTuple_def, gammaCoeff_zero, Nat.cast_zero, sub_zero, one_mul, a, b, w,
      ↓reduceIte] at h0
    refine ⟨h0.1, h0.2.trans_eq ?_⟩
    ring
  have hiii : Int.fract (c * (m : ℝ) ^ (c - 1) / (R : ℝ)) ∈
      Set.Ico (1 / (R : ℝ)) (1 / (R : ℝ) + 1 / (4 * (R : ℝ) * (H : ℝ))) := by
    have h1 := hn₀ ⟨1, Nat.succ_lt_succ hfl_ge1⟩
    simp only [linApproxTuple_def, gammaCoeff_one, Nat.cast_one, a, b, w, one_ne_zero,
      ↓reduceIte] at h1
    refine ⟨h1.1, h1.2.trans_eq ?_⟩
    ring
  have hiv : ∀ ℓ ∈ Finset.Icc 2 ⌊c⌋₊,
      Int.fract (gammaCoeff c ℓ * (m : ℝ) ^ (c - (ℓ : ℝ)) / (R : ℝ)) ∈
        Set.Ico 0 (1 / (4 * c * (R : ℝ) * (H : ℝ) ^ ℓ)) := by
    intro ℓ hℓ
    rcases Finset.mem_Icc.mp hℓ with ⟨hℓ2, hℓ_le⟩
    have hℓ_mem := hn₀ ⟨ℓ, Nat.lt_succ_of_le hℓ_le⟩
    have hne0 : ℓ ≠ 0 := by omega
    have hne1 : ℓ ≠ 1 := by omega
    simp only [linApproxTuple_def, a, b, w, hne0, hne1, ↓reduceIte] at hℓ_mem
    refine ⟨hℓ_mem.1, hℓ_mem.2.trans_eq ?_⟩
    ring
  exact ⟨m, hm1, hm_le_Rβ,
    floor_add_natCast_rpow_modEq_of_fract_bounds hc hH (by omega) hrR hm1 hm_rem hii hiii hiv⟩

/-- **Consecutive residue block corollary (Section 1)**: for every non-integer real $c > 1$ and
every positive integer $H \ge 1$, for all sufficiently large integers $R$ there exists a positive
integer $m \le R^\beta$ such that the consecutive values $\lfloor (m + 1)^c \rfloor, \dots,
\lfloor (m + H)^c \rfloor$ realize the residue block $(1, 2, \dots, H)$ modulo $R$. -/
theorem exists_le_rpow_forall_Icc_floor_add_rpow_modEq_self {c : ℝ} (hc : 1 < c)
    (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) {H : ℕ} (hH : 1 ≤ H) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ (R : ℝ) ^ linApproxExp c ∧
        ∀ h ∈ Finset.Icc 1 H, ⌊((m + h : ℕ) : ℝ) ^ c⌋ ≡ (h : ℤ) [ZMOD (R : ℤ)] := by
  obtain ⟨R₀, hR₀⟩ := exists_le_rpow_forall_Icc_floor_add_rpow_modEq hc hc_nat hH
  refine ⟨max R₀ 1, fun R hR ↦ ?_⟩
  obtain ⟨m, hm1, hm_le, hmod⟩ := hR₀ R ((le_max_left _ _).trans hR) 0
    (Nat.pos_of_ne_zero (by have := (le_max_right R₀ 1).trans hR; omega))
  exact ⟨m, hm1, hm_le, fun h hh ↦ by simpa using hmod h hh⟩

end MainApproxTheorem

end Papers.arxiv_2104_11701
