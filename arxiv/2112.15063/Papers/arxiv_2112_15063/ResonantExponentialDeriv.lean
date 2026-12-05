module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2112_15063.ResonantExponentialCore

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Suffix Sums, Operator Expansion `WOp_eq_sum_phiHatMu`, and General Residue Identity for `Φ_k`

Formalization of Corollary 2.1 (`W_no3`), the general residue theorem
`phiIterAux_eq_sum_iteratedDeriv`, and Proposition 2.1 `(2.5)` (`PhiFunc_eq_sum_div`) from
§2.3 of D. Treschev, *Isochronicity in 1 DOF* (`arXiv:2112.15063v1`), proved under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2112_15063

open Finset intervalIntegral

/-! ### 1. Suffix Sums `S_r`, Operator Expansion `(2.7)`, and General Residue Identity -/

/-- Suffix sums `S_r = ∑_{j ≥ r} ξ_j` (`r : Fin (k + 1)`), with `S (Fin.last k) = 0`. -/
def suffixSum {k : ℕ} (ξ : Fin k → ℂ) (r : Fin (k + 1)) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r.1 ≤ j.1), ξ j

/-- Definitional equation for `suffixSum`. -/
theorem suffixSum_def {k : ℕ} (ξ : Fin k → ℂ) (r : Fin (k + 1)) :
    suffixSum ξ r = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r.1 ≤ j.1), ξ j := by rfl

@[simp]
theorem suffixSum_last {k : ℕ} (ξ : Fin k → ℂ) : suffixSum ξ (Fin.last k) = 0 := by
  rw [suffixSum_def]
  have hemp : Finset.univ.filter (fun j : Fin k ↦ (Fin.last k).1 ≤ j.1) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, Finset.notMem_empty,
      iff_false]
    have := j.2
    lia
  rw [hemp, Finset.sum_empty]

theorem suffixSum_castSucc {k : ℕ} (ξ : Fin (k + 1) → ℂ) (r : Fin (k + 1)) :
    suffixSum ξ r.castSucc = ξ (Fin.last k) + suffixSum (Fin.init ξ) r := by
  rw [suffixSum_def, suffixSum_def]
  have hpart :
      Finset.univ.filter (fun j : Fin (k + 1) ↦ r.castSucc.1 ≤ j.1) =
        insert (Fin.last k)
          ((Finset.univ.filter (fun j : Fin k ↦ r.1 ≤ j.1)).image Fin.castSucc) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Finset.mem_insert,
      Finset.mem_image]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.val_last]
      have hlast : r.1 ≤ k := Nat.le_of_lt_succ r.2
      simp only [hlast, true_or]
    · constructor
      · intro hri
        right
        exact ⟨i, hri, rfl⟩
      · rintro (h | ⟨i', hi', hii'⟩)
        · exact absurd h (Fin.castSucc_lt_last i).ne
        · have : i = i' := Fin.castSucc_injective k hii'.symm
          rwa [this]
  have hnot : Fin.last k ∉ (Finset.univ.filter (fun j : Fin k ↦ r.1 ≤ j.1)).image Fin.castSucc := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro i _ h
    exact (Fin.castSucc_lt_last i).ne h
  rw [hpart, Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective k h)]
  rfl

theorem suffixSum_last_eq {k : ℕ} (ξ : Fin (k + 1) → ℂ) :
    suffixSum ξ (Fin.castSucc (Fin.last k)) = ξ (Fin.last k) := by
  rw [suffixSum_castSucc, suffixSum_last, add_zero]

private lemma pderiv_zero_mu_local (α : ℕ × ℕ) :
    MvPowerSeries.pderiv (0 : Fin 2) (mu α) = (α.1 : ℂ) • mu (α.1 - 1, α.2) := by
  ext d
  have hsum : d + Finsupp.single (0 : Fin 2) 1 = toFinsupp (d 0 + 1, d 1) := by
    ext i; fin_cases i <;> simp [toFinsupp_def]
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_smul, hsum, coeff_mu,
    ← toFinsupp_of_apply d, coeff_mu]
  simp only [toFinsupp_apply_zero, toFinsupp_apply_one]
  rcases α with ⟨a1, a2⟩
  cases a1 with
  | zero => simp
  | succ n =>
    by_cases h : (d 0, d 1) = (n, a2)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : (d 0 + 1, d 1) ≠ (n + 1, a2) := fun hc ↦ h (Prod.ext (by lia) (Prod.mk.inj hc).2)
      simp [h, h']

private lemma pderiv_one_mu_local (α : ℕ × ℕ) :
    MvPowerSeries.pderiv (1 : Fin 2) (mu α) = (α.2 : ℂ) • mu (α.1, α.2 - 1) := by
  ext d
  have hsum : d + Finsupp.single (1 : Fin 2) 1 = toFinsupp (d 0, d 1 + 1) := by
    ext i; fin_cases i <;> simp [toFinsupp_def]
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_smul, hsum, coeff_mu,
    ← toFinsupp_of_apply d, coeff_mu]
  simp only [toFinsupp_apply_zero, toFinsupp_apply_one]
  rcases α with ⟨a1, a2⟩
  cases a2 with
  | zero => simp
  | succ n =>
    by_cases h : (d 0, d 1) = (a1, n)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : (d 0, d 1 + 1) ≠ (a1, n + 1) := fun hc ↦ h (Prod.ext (Prod.mk.inj hc).1 (by lia))
      simp [h, h']

private lemma coeff_pderiv_zero_mu_mul (β : ℕ × ℕ) (ψ : MvPowerSeries (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.pderiv (0 : Fin 2) (mu β) * ψ) =
      if β.1 ≤ d 0 + 1 ∧ β.2 ≤ d 1 ∧ 1 ≤ β.1 then
        (β.1 : ℂ) * MvPowerSeries.coeff (toFinsupp (d 0 + 1 - β.1, d 1 - β.2)) ψ
      else 0 := by
  rw [pderiv_zero_mu_local, Algebra.smul_mul_assoc, map_smul, smul_eq_mul, mu_def,
    MvPowerSeries.coeff_monomial_mul]
  by_cases hb1 : 1 ≤ β.1
  · split_ifs with hle hcond hcond
    · rw [one_mul]
      have hsub : d - toFinsupp (β.1 - 1, β.2) = toFinsupp (d 0 + 1 - β.1, d 1 - β.2) := by
        ext i; fin_cases i
        · simp [Finsupp.tsub_apply, toFinsupp_apply_zero]; lia
        · simp [Finsupp.tsub_apply, toFinsupp_apply_one]
      rw [hsub]
    · exfalso; apply hcond
      have h0 := hle 0; have h1 := hle 1
      simp only [toFinsupp_apply_zero, toFinsupp_apply_one] at h0 h1
      exact ⟨by lia, h1, hb1⟩
    · exfalso; apply hle; intro i; fin_cases i
      · change toFinsupp (β.1 - 1, β.2) 0 ≤ d 0; rw [toFinsupp_apply_zero]; lia
      · change toFinsupp (β.1 - 1, β.2) 1 ≤ d 1; rw [toFinsupp_apply_one]; exact hcond.2.1
    · rw [mul_zero]
  · have hb0 : β.1 = 0 := by lia
    rw [hb0]; simp only [Nat.cast_zero, zero_mul]; split_ifs <;> rfl

private lemma coeff_pderiv_one_mu_mul (β : ℕ × ℕ) (ψ : MvPowerSeries (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.pderiv (1 : Fin 2) (mu β) * ψ) =
      if β.1 ≤ d 0 ∧ β.2 ≤ d 1 + 1 ∧ 1 ≤ β.2 then
        (β.2 : ℂ) * MvPowerSeries.coeff (toFinsupp (d 0 - β.1, d 1 + 1 - β.2)) ψ
      else 0 := by
  rw [pderiv_one_mu_local, Algebra.smul_mul_assoc, map_smul, smul_eq_mul, mu_def,
    MvPowerSeries.coeff_monomial_mul]
  by_cases hb2 : 1 ≤ β.2
  · split_ifs with hle hcond hcond
    · rw [one_mul]
      have hsub : d - toFinsupp (β.1, β.2 - 1) = toFinsupp (d 0 - β.1, d 1 + 1 - β.2) := by
        ext i; fin_cases i
        · simp [Finsupp.tsub_apply, toFinsupp_apply_zero]
        · simp [Finsupp.tsub_apply, toFinsupp_apply_one]; lia
      rw [hsub]
    · exfalso; apply hcond
      have h0 := hle 0; have h1 := hle 1
      simp only [toFinsupp_apply_zero, toFinsupp_apply_one] at h0 h1
      exact ⟨h0, by lia, hb2⟩
    · exfalso; apply hle; intro i; fin_cases i
      · change toFinsupp (β.1, β.2 - 1) 0 ≤ d 0; rw [toFinsupp_apply_zero]; exact hcond.1
      · change toFinsupp (β.1, β.2 - 1) 1 ≤ d 1; rw [toFinsupp_apply_one]; lia
    · rw [mul_zero]
  · have hb0 : β.2 = 0 := by lia
    rw [hb0]; simp only [Nat.cast_zero, zero_mul]; split_ifs <;> rfl

private lemma coeff_adHam_mu_shift {β : ℕ × ℕ} {ψ : MvPowerSeries (Fin 2) ℂ} {d : Fin 2 →₀ ℕ}
    (hc : MvPowerSeries.coeff d (adHam (mu β) ψ) ≠ 0) :
    ∃ e : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff e ψ ≠ 0 ∧
      ((β.1 : ℤ) - 1 + (e 0 : ℤ) = (d 0 : ℤ) ∧
       (β.2 : ℤ) - 1 + (e 1 : ℤ) = (d 1 : ℤ)) := by
  rw [adHam_apply, poissonBracket_def, MvPowerSeries.coeff_smul, map_sub,
    coeff_pderiv_one_mu_mul, coeff_pderiv_zero_mu_mul] at hc
  have h12 :
      (if β.1 ≤ d 0 ∧ β.2 ≤ d 1 + 1 ∧ 1 ≤ β.2 then
        (β.2 : ℂ) * MvPowerSeries.coeff (toFinsupp (d 0 - β.1, d 1 + 1 - β.2))
          (MvPowerSeries.pderiv (0 : Fin 2) ψ)
      else 0) ≠ 0 ∨
      (if β.1 ≤ d 0 + 1 ∧ β.2 ≤ d 1 ∧ 1 ≤ β.1 then
        (β.1 : ℂ) * MvPowerSeries.coeff (toFinsupp (d 0 + 1 - β.1, d 1 - β.2))
          (MvPowerSeries.pderiv (1 : Fin 2) ψ)
      else 0) ≠ 0 := by
    by_contra! hab; apply hc; rw [hab.1, hab.2, sub_zero, mul_zero]
  rcases h12 with h1 | h2
  · split_ifs at h1 with hcond
    · refine ⟨toFinsupp (d 0 - β.1, d 1 + 1 - β.2) + Finsupp.single 0 1, ?_, ?_, ?_⟩
      · intro h0; apply h1; rw [MvPowerSeries.coeff_pderiv, h0, zero_mul, mul_zero]
      · simp [toFinsupp_apply_zero]; lia
      · simp [toFinsupp_apply_one]; lia
    · exact absurd rfl h1
  · split_ifs at h2 with hcond
    · refine ⟨toFinsupp (d 0 + 1 - β.1, d 1 - β.2) + Finsupp.single 1 1, ?_, ?_, ?_⟩
      · intro h0; apply h2; rw [MvPowerSeries.coeff_pderiv, h0, zero_mul, mul_zero]
      · simp [toFinsupp_apply_zero]; lia
      · simp [toFinsupp_apply_one]; lia
    · exact absurd rfl h2

private lemma coeff_adHamMuProd_support {k : ℕ} (b : Fin k → ℕ × ℕ) (φ : MvPowerSeries (Fin 2) ℂ)
    (d : Fin 2 →₀ ℕ) (hc : MvPowerSeries.coeff d (adHamMuProd b φ) ≠ 0) :
    (shiftedTotal b).1 ≤ (d 0 : ℤ) ∧ (shiftedTotal b).2 ≤ (d 1 : ℤ) := by
  induction k generalizing d with
  | zero => simp [shiftedTotal_apply]
  | succ k ih =>
    rw [adHamMuProd_succ, mul_apply_eq_comp] at hc
    obtain ⟨e, he, h1, h2⟩ := coeff_adHam_mu_shift hc
    have ihe := ih (fun j ↦ b j.succ) e he
    rw [shiftedTotal_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [shiftedTotal_apply] at ihe
    have ihe1 : (∑ j : Fin k, (((b j.succ).1 : ℤ) - 1)) ≤ (e 0 : ℤ) := ihe.1
    have ihe2 : (∑ j : Fin k, (((b j.succ).2 : ℤ) - 1)) ≤ (e 1 : ℤ) := ihe.2
    constructor
    · exact show ((b 0).1 : ℤ) - 1 + ∑ j : Fin k, (((b j.succ).1 : ℤ) - 1) ≤ (d 0 : ℤ) by omega
    · exact show ((b 0).2 : ℤ) - 1 + ∑ j : Fin k, (((b j.succ).2 : ℤ) - 1) ≤ (d 1 : ℤ) by omega

/-- **Corollary (`W_no3`)**: the formal period-1 operator `W` expands coefficientwise as the
finite-for-each-exponent sum over `1 ≤ k ≤ d 0 + d 1` and `b ∈ (ℤ_+^2)^k_*` (with coordinates
bounded by `2 * (d 0 + d 1) + 2` and `shiftedTotal b ∈ activeShiftBox d`) of
`H^b • Φ̂_k(μ_b) φ`. -/
theorem WOp_eq_sum_phiHatMu (H : ℕ × ℕ → ℂ) (φ : MvPowerSeries (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (WOp H φ) =
      ∑ k ∈ Finset.Icc 1 (d 0 + d 1),
        ∑ b ∈ (Fintype.piFinset fun _ : Fin k ↦
            Finset.Iic (2 * (d 0 + d 1) + 2) ×ˢ Finset.Iic (2 * (d 0 + d 1) + 2)).filter
            (fun b ↦ (∀ j : Fin k, 3 ≤ (b j).1 + (b j).2) ∧
              shiftedTotal b ∈ activeShiftBox d),
          hProd H b * MvPowerSeries.coeff d (phiHatMu b φ) := by
  rw [coeff_WOp]
  let N : ℕ := 2 * (d 0 + d 1) + 2
  let B := fun k : ℕ ↦ (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic N ×ˢ Finset.Iic N).filter
    fun b ↦ ∀ j : Fin k, 3 ≤ (b j).1 + (b j).2
  have h1 :
      ∑ u ∈ activeShiftBox d, MvPowerSeries.coeff d (WComponent H u φ) =
        ∑ u ∈ activeShiftBox d,
          ∑ k ∈ Finset.Icc 1 (d 0 + d 1),
            ∑ b ∈ (B k).filter (fun b ↦ shiftedTotal b = u),
              hProd H b * MvPowerSeries.coeff d (phiHatMu b φ) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    obtain ⟨hu1l, hu1r, hu2l, hu2r⟩ := mem_activeShiftBox_iff.mp hu
    by_cases hupos : 0 < u.1 + u.2
    · rw [WComponent_of_pos H hupos, LinearMap.sum_apply, map_sum]
      have hk_le : (u.1 + u.2).toNat ≤ 2 * (d 0 + d 1) := by lia
      have hsplit_k :
          ∑ k ∈ Finset.Icc 1 (u.1 + u.2).toNat,
            MvPowerSeries.coeff d ((∑ b ∈ shiftedTupleSet u k, hProd H b • phiHatMu b) φ) =
          ∑ k ∈ Finset.Icc 1 (d 0 + d 1),
            ∑ b ∈ shiftedTupleSet u k, hProd H b * MvPowerSeries.coeff d (phiHatMu b φ) := by
        have hzero_big : ∀ k, d 0 + d 1 < k →
            ∀ b ∈ shiftedTupleSet u k, hProd H b * MvPowerSeries.coeff d (phiHatMu b φ) = 0 := by
          intro k hk b hb
          rw [mem_shiftedTupleSet_iff] at hb
          by_cases hcoeff : MvPowerSeries.coeff d (phiHatMu b φ) = 0
          · rw [hcoeff, mul_zero]
          · exfalso
            rw [phiHatMu_apply, MvPowerSeries.coeff_smul] at hcoeff
            have had : MvPowerSeries.coeff d (adHamMuProd b φ) ≠ 0 := fun h ↦ by
              apply hcoeff; rw [h, mul_zero]
            have hsup := coeff_adHamMuProd_support b φ d had
            have hsum3 : (k : ℤ) ≤ (shiftedTotal b).1 + (shiftedTotal b).2 := by
              rw [shiftedTotal_apply, ← Finset.sum_add_distrib]
              have h3 := isHigherOrderTuple_iff.mp hb.1
              calc
                (k : ℤ) = ∑ _j : Fin k, (1 : ℤ) := by simp
                _ ≤ ∑ j : Fin k, ((((b j).1 : ℤ) - 1) + (((b j).2 : ℤ) - 1)) :=
                  Finset.sum_le_sum fun j _ ↦ by have := h3 j; lia
            lia
        have h1eq :
            (∑ k ∈ Finset.Icc 1 (u.1 + u.2).toNat,
              MvPowerSeries.coeff d ((∑ b ∈ shiftedTupleSet u k, hProd H b • phiHatMu b) φ)) =
            ∑ k ∈ Finset.Icc 1 (2 * (d 0 + d 1)),
              ∑ b ∈ shiftedTupleSet u k, hProd H b * MvPowerSeries.coeff d (phiHatMu b φ) := by
          rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hk_le) ?_]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, MvPowerSeries.coeff_smul]
          · intro k hk1 hk2
            have hbig : (u.1 + u.2).toNat < k := by
              simp only [Finset.mem_Icc] at hk1 hk2; lia
            refine Finset.sum_eq_zero fun b hb ↦ ?_
            rw [mem_shiftedTupleSet_iff] at hb
            have h3 := isHigherOrderTuple_iff.mp hb.1
            have hsum3 : (k : ℤ) ≤ (shiftedTotal b).1 + (shiftedTotal b).2 := by
              rw [shiftedTotal_apply, ← Finset.sum_add_distrib]
              calc
                (k : ℤ) = ∑ _j : Fin k, (1 : ℤ) := by simp
                _ ≤ ∑ j : Fin k, ((((b j).1 : ℤ) - 1) + (((b j).2 : ℤ) - 1)) :=
                  Finset.sum_le_sum fun j _ ↦ by have := h3 j; lia
            rw [hb.2] at hsum3; lia
        rw [h1eq]; symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by lia)) fun k hk1 hk2 ↦ ?_
        have hbig : d 0 + d 1 < k := by simp only [Finset.mem_Icc] at hk1 hk2; lia
        exact Finset.sum_eq_zero fun b hb ↦ hzero_big k hbig b hb
      have hcongr_k : ∀ k ∈ Finset.Icc 1 (d 0 + d 1),
          (∑ b ∈ shiftedTupleSet u k, hProd H b * MvPowerSeries.coeff d (phiHatMu b φ)) =
          ∑ b ∈ (B k).filter (fun b ↦ shiftedTotal b = u),
            hProd H b * MvPowerSeries.coeff d (phiHatMu b φ) := by
        intro k _
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext b
        rw [mem_shiftedTupleSet_iff, isHigherOrderTuple_iff, Finset.mem_filter,
          Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_product, Finset.mem_Iic]
        constructor
        · rintro ⟨hb3, hbu⟩
          refine ⟨⟨fun j ↦ ?_, hb3⟩, hbu⟩
          have h1 : (∑ i : Fin k, (((b i).1 : ℤ) - 1)) = u.1 := by
            simpa [shiftedTotal_apply] using congrArg Prod.fst hbu
          have h2 : (∑ i : Fin k, (((b i).2 : ℤ) - 1)) = u.2 := by
            simpa [shiftedTotal_apply] using congrArg Prod.snd hbu
          have hj_le : (((b j).1 : ℤ) - 1) + (((b j).2 : ℤ) - 1) ≤ u.1 + u.2 := by
            rw [← h1, ← h2, ← Finset.sum_add_distrib]
            exact Finset.single_le_sum (f := fun i ↦ (((b i).1 : ℤ) - 1) + (((b i).2 : ℤ) - 1))
              (fun i _ ↦ by have := hb3 i; lia) (Finset.mem_univ j)
          constructor <;> lia
        · rintro ⟨⟨_, hb3⟩, hbu⟩; exact ⟨hb3, hbu⟩
      rw [hsplit_k]; exact Finset.sum_congr rfl hcongr_k
    · have hunonpos : u.1 + u.2 ≤ 0 := by lia
      rw [WComponent_of_nonpos H hunonpos, LinearMap.zero_apply, map_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      obtain ⟨hb_mem, hbu⟩ := Finset.mem_filter.mp hb
      have hb3 := (Finset.mem_filter.mp hb_mem).2
      have hsum3 : (k : ℤ) ≤ (shiftedTotal b).1 + (shiftedTotal b).2 := by
        rw [shiftedTotal_apply, ← Finset.sum_add_distrib]
        calc
          (k : ℤ) = ∑ _j : Fin k, (1 : ℤ) := by simp
          _ ≤ ∑ j : Fin k, ((((b j).1 : ℤ) - 1) + (((b j).2 : ℤ) - 1)) :=
            Finset.sum_le_sum fun j _ ↦ by have := hb3 j; lia
      rw [hbu] at hsum3; lia
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpart : (∑ u ∈ activeShiftBox d,
      ∑ b ∈ (B k).filter (fun b ↦ shiftedTotal b = u),
        hProd H b * MvPowerSeries.coeff d (phiHatMu b φ)) =
      ∑ b ∈ (B k).filter (fun b ↦ shiftedTotal b ∈ activeShiftBox d),
        hProd H b * MvPowerSeries.coeff d (phiHatMu b φ) := by
    calc
      (∑ u ∈ activeShiftBox d, ∑ b ∈ (B k).filter (fun b ↦ shiftedTotal b = u),
          hProd H b * MvPowerSeries.coeff d (phiHatMu b φ))
        = ∑ u ∈ activeShiftBox d, ∑ b ∈ B k,
            if u = shiftedTotal b then hProd H b * MvPowerSeries.coeff d (phiHatMu b φ) else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext b; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h, hu⟩ ↦ ⟨h, hu.symm⟩, fun ⟨h, hu⟩ ↦ ⟨h, hu.symm⟩⟩
      _ = ∑ b ∈ B k, ∑ u ∈ activeShiftBox d,
            if u = shiftedTotal b then hProd H b * MvPowerSeries.coeff d (phiHatMu b φ) else 0 :=
          Finset.sum_comm
      _ = ∑ b ∈ B k, if shiftedTotal b ∈ activeShiftBox d then
            hProd H b * MvPowerSeries.coeff d (phiHatMu b φ) else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hmem : shiftedTotal b ∈ activeShiftBox d
          · rw [Finset.sum_ite_eq' (activeShiftBox d) (shiftedTotal b),
              ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
          · rw [Finset.sum_ite_eq' (activeShiftBox d) (shiftedTotal b),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
      _ = _ := (Finset.sum_filter _ _).symm
  rw [hpart]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext b; simp only [B, N, Finset.mem_filter]; tauto

private lemma residue_term_hasDerivAt {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) :
    ∀ u : ℂ, HasDerivAt
      (fun w : ℂ ↦
        (((((Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r = v)).card - 1).factorial :
            ℂ))⁻¹) *
          iteratedDeriv
            ((Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r = v)).card - 1)
            (fun x : ℂ ↦
              Complex.exp (w * (v + x)) /
                ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r ≠ v),
                  (v - suffixSum ξ r + x))
            0)
      ((((((Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r = v)).card - 1).factorial :
          ℂ))⁻¹) *
        iteratedDeriv
          ((Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r = v)).card - 1)
          (fun x : ℂ ↦
            (v + x) *
              (Complex.exp (u * (v + x)) /
                ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r ≠ v),
                  (v - suffixSum ξ r + x)))
          0) u := by
  intro u
  let S := suffixSum ξ
  let m : ℕ := (Finset.univ.filter (fun r : Fin (k + 1) ↦ S r = v)).card - 1
  change HasDerivAt
    (fun w : ℂ ↦
      ((m.factorial : ℂ)⁻¹) *
        iteratedDeriv m
          (fun x : ℂ ↦
            Complex.exp (w * (v + x)) /
              ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v), (v - S r + x))
          0)
    (((m.factorial : ℂ)⁻¹) *
      iteratedDeriv m
        (fun x : ℂ ↦
          (v + x) *
            (Complex.exp (u * (v + x)) /
              ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v), (v - S r + x)))
        0) u
  let Q : Polynomial ℂ :=
    ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v),
      (Polynomial.C (v - S r) + Polynomial.X)
  have hQ0 : Q.eval (0 : ℂ) ≠ 0 := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      add_zero]
    rw [Finset.prod_ne_zero_iff]
    intro r hr; exact sub_ne_zero.mpr ((Finset.mem_filter.mp hr).2).symm
  let qInv : ℂ → ℂ := fun x ↦ (Q.eval x)⁻¹
  have hqInv_an : AnalyticAt ℂ qInv 0 := by
    have hQan : AnalyticAt ℂ (fun x : ℂ ↦ Q.eval x) 0 := by
      have hQfn : (fun x : ℂ ↦ Q.eval x) =
          fun x ↦ ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v), (v - S r + x) := by
        funext x
        simp only [Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X]
      rw [hQfn]; fun_prop
    exact hQan.inv hQ0
  have hqInv_cd : ∀ n : ℕ, ContDiffAt ℂ n qInv 0 := fun n ↦ hqInv_an.contDiffAt
  let P : ℂ → ℂ → ℂ := fun w x ↦ Complex.exp (w * (v + x)) * qInv x
  have hP_eq : ∀ w : ℂ,
      (fun x : ℂ ↦
        Complex.exp (w * (v + x)) /
          ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v), (v - S r + x)) =
      P w := fun w ↦ by
    funext x
    simp only [P, qInv, Q, div_eq_mul_inv, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
  have hleib : ∀ w : ℂ,
      iteratedDeriv m (P w) 0 =
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) * (w ^ j * Complex.exp (w * v)) * iteratedDeriv (m - j) qInv 0 := by
    intro w
    have hexp_cd : ContDiffAt ℂ m (fun x : ℂ ↦ Complex.exp (w * (v + x))) 0 := by fun_prop
    rw [show P w = (fun x ↦ Complex.exp (w * (v + x))) * qInv from rfl,
      iteratedDeriv_mul hexp_cd (hqInv_cd m)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hexp_deriv :
        iteratedDeriv j (fun x : ℂ ↦ Complex.exp (w * (v + x))) 0 =
          w ^ j * Complex.exp (w * v) := by
      have hcomp := iteratedDeriv_comp_const_add j (fun t : ℂ ↦ Complex.exp (w * t)) v
      have hcomp0 := congrArg (fun f : ℂ → ℂ ↦ f 0) hcomp
      change iteratedDeriv j (fun x : ℂ ↦ Complex.exp (w * (v + x))) 0 =
        iteratedDeriv j (fun t : ℂ ↦ Complex.exp (w * t)) (v + 0) at hcomp0
      rw [hcomp0, iteratedDeriv_cexp_const_mul j w, add_zero]
    rw [hexp_deriv]
  have hleib_deriv : ∀ w : ℂ,
      iteratedDeriv m
        (fun x : ℂ ↦
          (v + x) *
            (Complex.exp (w * (v + x)) /
              ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v),
                (v - S r + x)))
        0 =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) *
          (j * w ^ (j - 1) * Complex.exp (w * v) + v * w ^ j * Complex.exp (w * v)) *
          iteratedDeriv (m - j) qInv 0 := by
    intro w
    have hfn :
        (fun x : ℂ ↦
          (v + x) *
            (Complex.exp (w * (v + x)) /
              ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v),
                (v - S r + x))) =
        (fun x : ℂ ↦ (v + x) * Complex.exp (w * (v + x))) * qInv := by
      funext x
      simp only [Pi.mul_apply, qInv, Q, div_eq_mul_inv, Polynomial.eval_prod, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, mul_assoc]
    have hlin_cd : ContDiffAt ℂ m (fun x : ℂ ↦ (v + x) * Complex.exp (w * (v + x))) 0 := by
      fun_prop
    rw [hfn, iteratedDeriv_mul hlin_cd (hqInv_cd m)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul_deriv :
        iteratedDeriv j (fun x : ℂ ↦ (v + x) * Complex.exp (w * (v + x))) 0 =
          j * w ^ (j - 1) * Complex.exp (w * v) + v * w ^ j * Complex.exp (w * v) := by
      have h1 : ContDiffAt ℂ j (fun x : ℂ ↦ v + x) 0 := by fun_prop
      have h2 : ContDiffAt ℂ j (fun x : ℂ ↦ Complex.exp (w * (v + x))) 0 := by fun_prop
      rw [show (fun x : ℂ ↦ (v + x) * Complex.exp (w * (v + x))) =
          (fun x : ℂ ↦ v + x) * (fun x : ℂ ↦ Complex.exp (w * (v + x))) from rfl,
        iteratedDeriv_mul h1 h2]
      have hid0 : ∀ i : ℕ, iteratedDeriv i (fun x : ℂ ↦ v + x) 0 =
          if i = 0 then v else if i = 1 then 1 else 0 := fun i ↦ by
        have hcomp := iteratedDeriv_comp_const_add i (id : ℂ → ℂ) v
        have hcomp0 := congrArg (fun f : ℂ → ℂ ↦ f 0) hcomp
        change iteratedDeriv i (fun x : ℂ ↦ v + x) 0 = iteratedDeriv i (id : ℂ → ℂ) (v + 0)
          at hcomp0
        rw [hcomp0, iteratedDeriv_id, add_zero]
      have hexp0 : ∀ i : ℕ, iteratedDeriv i (fun x : ℂ ↦ Complex.exp (w * (v + x))) 0 =
          w ^ i * Complex.exp (w * v) := fun i ↦ by
        have hcomp := iteratedDeriv_comp_const_add i (fun t : ℂ ↦ Complex.exp (w * t)) v
        have hcomp0 := congrArg (fun f : ℂ → ℂ ↦ f 0) hcomp
        change iteratedDeriv i (fun x : ℂ ↦ Complex.exp (w * (v + x))) 0 =
          iteratedDeriv i (fun t : ℂ ↦ Complex.exp (w * t)) (v + 0) at hcomp0
        rw [hcomp0, iteratedDeriv_cexp_const_mul i w, add_zero]
      by_cases hj0 : j = 0
      · subst hj0; simp [hid0, hexp0]
      · have hj1 : 1 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by lia)
        have hj0' : 0 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by lia)
        have hsplit :
            (∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℂ) * iteratedDeriv i (fun x : ℂ ↦ v + x) 0 *
                iteratedDeriv (j - i) (fun x : ℂ ↦ Complex.exp (w * (v + x))) 0) =
            (j.choose 0 : ℂ) * v * (w ^ j * Complex.exp (w * v)) +
              (j.choose 1 : ℂ) * 1 * (w ^ (j - 1) * Complex.exp (w * v)) := by
          rw [← Finset.add_sum_erase _ _ hj0']
          have h1er : 1 ∈ (Finset.range (j + 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨by lia, hj1⟩
          rw [← Finset.add_sum_erase _ _ h1er]
          have hrest :
              ∑ i ∈ ((Finset.range (j + 1)).erase 0).erase 1,
                (j.choose i : ℂ) * iteratedDeriv i (fun x : ℂ ↦ v + x) 0 *
                  iteratedDeriv (j - i) (fun x : ℂ ↦ Complex.exp (w * (v + x))) 0 = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
            have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            rw [hid0 i, ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hi1), mul_zero, zero_mul]
          rw [hrest, add_zero, hid0 0, hid0 1, Nat.sub_zero, hexp0 j, hexp0 (j - 1)]
          simp only [ite_true, one_ne_zero, ite_false]
        rw [hsplit]
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, one_mul, mul_one]
        ring
    rw [hmul_deriv]
  simp_rw [hP_eq, hleib]
  rw [hleib_deriv u]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      HasDerivAt (fun w : ℂ ↦ (m.choose j : ℂ) * (w ^ j * Complex.exp (w * v)) *
          iteratedDeriv (m - j) qInv 0)
        ((m.choose j : ℂ) *
          (j * u ^ (j - 1) * Complex.exp (u * v) + v * u ^ j * Complex.exp (u * v)) *
          iteratedDeriv (m - j) qInv 0) u := fun j _ ↦ by
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ j) (j * u ^ (j - 1)) u := by
      have hp := (hasDerivAt_id u).pow j; rw [id_eq, mul_one] at hp; exact hp
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * v)) (Complex.exp (u * v) * v) u := by
      have he := (Complex.hasDerivAt_exp (u * v)).comp u ((hasDerivAt_id u).mul_const v)
      change HasDerivAt (fun w : ℂ ↦ Complex.exp (id w * v)) (Complex.exp (u * v) * (1 * v)) u at he
      simpa only [id_eq, one_mul] using he
    have hmul : HasDerivAt (fun w : ℂ ↦ w ^ j * Complex.exp (w * v))
        (j * u ^ (j - 1) * Complex.exp (u * v) + v * u ^ j * Complex.exp (u * v)) u := by
      refine (hpow.mul hexp).congr_deriv ?_; ring
    exact ((hmul.const_mul (m.choose j : ℂ)).mul_const (iteratedDeriv (m - j) qInv 0)).congr_deriv
      (by ring)
  exact (HasDerivAt.fun_sum hterm).const_mul (((m.factorial : ℂ))⁻¹)

private lemma hasDerivAt_phiIterAux {k : ℕ} (ξ : Fin (k + 1) → ℂ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ phiIterAux (k + 1) ξ t)
      (Complex.exp ((u : ℂ) * ξ (Fin.last k)) * phiIterAux k (Fin.init ξ) u) u := by
  have hcont : Continuous fun t : ℝ ↦
      Complex.exp ((t : ℂ) * ξ (Fin.last k)) * phiIterAux k (Fin.init ξ) t := by
    have hphi_cont : ∀ m (η : Fin m → ℂ), Continuous fun t : ℝ ↦ phiIterAux m η t := by
      intro m
      induction m with
      | zero =>
        intro η
        have h1 : (fun t : ℝ ↦ phiIterAux 0 η t) = fun _ ↦ 1 := by
          funext t; exact phiIterAux_zero η t
        rw [h1]; exact continuous_const
      | succ m ih =>
        intro η
        have h_int : Continuous fun t : ℝ ↦
            Complex.exp ((t : ℂ) * η (Fin.last m)) * phiIterAux m (Fin.init η) t :=
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
            (ih (Fin.init η))
        have hint_c : Continuous fun x : ℝ ↦
            ∫ t in (0 : ℝ)..x,
              Complex.exp ((t : ℂ) * η (Fin.last m)) * phiIterAux m (Fin.init η) t :=
          intervalIntegral.continuous_primitive (fun a b ↦ h_int.intervalIntegrable a b) 0
        have h2 : (fun x : ℝ ↦ phiIterAux (m + 1) η x) = fun x : ℝ ↦
            ∫ t in (0 : ℝ)..x,
              Complex.exp ((t : ℂ) * η (Fin.last m)) * phiIterAux m (Fin.init η) t := by
          funext x; exact phiIterAux_succ η x
        rw [h2]; exact hint_c
    exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      (hphi_cont k (Fin.init ξ))
  have hmeas : StronglyMeasurableAtFilter
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) * ξ (Fin.last k)) * phiIterAux k (Fin.init ξ) t)
      (nhds u) MeasureTheory.volume :=
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter
  have hint_at : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) * ξ (Fin.last k)) * phiIterAux k (Fin.init ξ) t)
      MeasureTheory.volume 0 u :=
    hcont.intervalIntegrable 0 u
  have hd := intervalIntegral.integral_hasDerivAt_right hint_at hmeas hcont.continuousAt
  simpa [phiIterAux_succ] using hd

/-- Partial-fraction constant residue identity: the sum of residues of `1 / ∏_r (z - S r)` is `1`
for `k = 0` and `0` for `k ≥ 1`. -/
theorem sum_residue_const_zero {k : ℕ} (S : Fin (k + 1) → ℂ) :
    ∑ v ∈ (Finset.univ : Finset (Fin (k + 1))).image S,
      (((((Finset.univ.filter (fun r : Fin (k + 1) ↦ S r = v)).card - 1).factorial : ℂ))⁻¹) *
        iteratedDeriv ((Finset.univ.filter (fun r : Fin (k + 1) ↦ S r = v)).card - 1)
          (fun x : ℂ ↦
            1 / ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v), (v - S r + x))
          0 =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    have himg : (Finset.univ : Finset (Fin 1)).image S = {S 0} := by
      ext v; simp [Fin.eq_zero]
    rw [himg, Finset.sum_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hcard : (Finset.univ.filter (fun r : Fin 1 ↦ S r = S 0)).card = 1 := by
      have hf : Finset.univ.filter (fun r : Fin 1 ↦ S r = S 0) = {0} := by
        ext r; simp [Fin.eq_zero]
      rw [hf, Finset.card_singleton]
    have hne : Finset.univ.filter (fun r : Fin 1 ↦ S r ≠ S 0) = ∅ := by
      ext r; simp [Fin.eq_zero]
    rw [hcard, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_zero, hne, Finset.prod_empty, div_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    let V := (Finset.univ : Finset (Fin (k + 1))).image S
    let μ := fun v : ℂ ↦ (Finset.univ.filter (fun r : Fin (k + 1) ↦ S r = v)).card
    let Q := fun v : ℂ ↦
      ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v), (Polynomial.X - Polynomial.C (S r))
    let T := fun v : ℂ ↦
      ∑ j ∈ Finset.range (μ v),
        Polynomial.C
          (iteratedDeriv j (fun x : ℂ ↦ (1 : ℂ) / (Q v).eval x) v / (j.factorial : ℂ)) *
          (Polynomial.X - Polynomial.C v) ^ j
    let P : Polynomial ℂ := Polynomial.C (1 : ℂ) - ∑ v ∈ V, T v * Q v
    have hdiv : (∏ r : Fin (k + 1), (Polynomial.X - Polynomial.C (S r))) ∣ P := by
      have hcomp :
          (∏ r : Fin (k + 1), (Polynomial.X - Polynomial.C (S r))) =
            ∏ v ∈ V, (Polynomial.X - Polynomial.C v) ^ μ v := by
        dsimp only [V, μ]
        rw [Finset.prod_comp (s := (Finset.univ : Finset (Fin (k + 1))))
          (fun v ↦ Polynomial.X - Polynomial.C v) S]
      rw [hcomp]
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro v₁ _ v₂ _ hne
        exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
      · intro v hv
        have hP_rw : P = (Polynomial.C (1 : ℂ) - T v * Q v) - ∑ v' ∈ V.erase v, T v' * Q v' := by
          dsimp only [P]; rw [← Finset.sum_erase_add _ _ hv]; ring
        rw [hP_rw]
        refine dvd_sub ?_ (Finset.dvd_sum fun v' hv' ↦ dvd_mul_of_dvd_right ?_ _)
        · have hQv : (Q v).eval v ≠ 0 := by
            simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C]
            rw [Finset.prod_ne_zero_iff]
            intro r hr; exact sub_ne_zero.mpr (Finset.mem_filter.mp hr).2.symm
          simpa [T] using Polynomial.X_sub_C_pow_dvd_sub_sum_iteratedDeriv_mul
            (P := Polynomial.C (1 : ℂ)) hQv (μ v)
        · have hv'ne : v' ≠ v := Finset.ne_of_mem_erase hv'
          have hpow :
              (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r = v),
                (Polynomial.X - Polynomial.C (S r))) =
                (Polynomial.X - Polynomial.C v) ^ μ v := by
            have hcongr :
                (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r = v),
                  (Polynomial.X - Polynomial.C (S r))) =
                  ∏ _r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r = v),
                    (Polynomial.X - Polynomial.C v) :=
              Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
            rw [hcongr, Finset.prod_const]
          rw [← hpow]
          refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          rw [hr]; exact hv'ne.symm
    have hdeg_P : P.natDegree ≤ k := by
      have hT_deg : ∀ v ∈ V, (T v * Q v).natDegree ≤ k := fun v hv ↦ by
        obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hv
        have hμ_pos : 0 < μ (S r0) :=
          Finset.card_pos.mpr ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hT_le : (T (S r0)).natDegree ≤ μ (S r0) - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
          refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
          simp only [Polynomial.natDegree_X_sub_C, mul_one]
          have := Finset.mem_range.mp hj; lia
        have hQ_le : (Q (S r0)).natDegree ≤
            (Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ S r0)).card := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_; simp
        have hcard_sum :
            μ (S r0) + (Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ S r0)).card = k + 1 := by
          simpa [μ] using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (k + 1)))) (p := fun r ↦ S r = S r0)
        exact Polynomial.natDegree_mul_le.trans (by lia)
      have h1 : (Polynomial.C (1 : ℂ)).natDegree ≤ k := by simp
      have h2 : (∑ v ∈ V, T v * Q v).natDegree ≤ k :=
        Polynomial.natDegree_sum_le_of_forall_le V (fun v ↦ T v * Q v) hT_deg
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
    have hdeg_prod :
        (∏ r : Fin (k + 1), (Polynomial.X - Polynomial.C (S r))).natDegree = k + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
    have hP0 : P = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdiv (by lia)
    have hcoeff_k : (∑ v ∈ V, T v * Q v).coeff k = 0 := by
      have hsub := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hP0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_sub, neg_eq_zero,
        Polynomial.coeff_zero] at hsub
      exact hsub
    have hcoeff_sum :
        (∑ v ∈ V, T v * Q v).coeff k =
          ∑ v ∈ V,
            ((μ v - 1).factorial : ℂ)⁻¹ *
              iteratedDeriv (μ v - 1)
                (fun x : ℂ ↦
                  1 / ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v), (v - S r + x))
                0 := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hv
      set v := S r0
      have hμ_pos : 0 < μ v :=
        Finset.card_pos.mpr ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hcard_sum :
          μ v + (Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v)).card = k + 1 := by
        simpa [μ] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (k + 1)))) (p := fun r ↦ S r = v)
      have hQ_monic : (Q v).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hQ_deg : (Q v).natDegree = k + 1 - μ v := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]; lia
      have hsplit_T :
          T v =
            Polynomial.C
                (iteratedDeriv (μ v - 1) (fun x : ℂ ↦ (1 : ℂ) / (Q v).eval x) v /
                  ((μ v - 1).factorial : ℂ)) *
                (Polynomial.X - Polynomial.C v) ^ (μ v - 1) +
              ∑ j ∈ Finset.range (μ v - 1),
                Polynomial.C
                  (iteratedDeriv j (fun x : ℂ ↦ (1 : ℂ) / (Q v).eval x) v / (j.factorial : ℂ)) *
                  (Polynomial.X - Polynomial.C v) ^ j := by
        dsimp only [T]; have hμ_eq : μ v = (μ v - 1) + 1 := by lia
        rw [hμ_eq, Finset.sum_range_succ, Nat.add_sub_cancel, add_comm]
      have hlow_deg :
          ((∑ j ∈ Finset.range (μ v - 1),
              Polynomial.C
                (iteratedDeriv j (fun x : ℂ ↦ (1 : ℂ) / (Q v).eval x) v / (j.factorial : ℂ)) *
                (Polynomial.X - Polynomial.C v) ^ j) * Q v).natDegree < k := by
        by_cases hμ1 : μ v = 1
        · rw [hμ1, Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_mul,
            Polynomial.natDegree_zero]; lia
        · have h1 : (∑ j ∈ Finset.range (μ v - 1),
              Polynomial.C
                (iteratedDeriv j (fun x : ℂ ↦ (1 : ℂ) / (Q v).eval x) v / (j.factorial : ℂ)) *
                (Polynomial.X - Polynomial.C v) ^ j).natDegree ≤ μ v - 2 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
            refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
            simp only [Polynomial.natDegree_X_sub_C, mul_one]
            have := Finset.mem_range.mp hj; lia
          have hmul_le := Polynomial.natDegree_mul_le (p := ∑ j ∈ Finset.range (μ v - 1),
            Polynomial.C (iteratedDeriv j (fun x : ℂ ↦ (1 : ℂ) / (Q v).eval x) v /
              (j.factorial : ℂ)) * (Polynomial.X - Polynomial.C v) ^ j) (q := Q v)
          have hsum_lt : (μ v - 2) + (k + 1 - μ v) < k := by lia
          exact hmul_le.trans_lt (lt_of_le_of_lt (add_le_add h1 hQ_deg.le) hsum_lt)
      rw [hsplit_T, add_mul, Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlow_deg, add_zero]
      have hmon_lead : ((Polynomial.X - Polynomial.C v) ^ (μ v - 1) * Q v).Monic :=
        ((Polynomial.monic_X_sub_C v).pow _).mul hQ_monic
      have hmon_deg : ((Polynomial.X - Polynomial.C v) ^ (μ v - 1) * Q v).natDegree = k := by
        rw [Polynomial.natDegree_mul' (by
          intro hm
          have h1 : (Polynomial.X - Polynomial.C v) ^ (μ v - 1) ≠ 0 :=
            ((Polynomial.monic_X_sub_C v).pow _).ne_zero
          have h2 : Q v ≠ 0 := hQ_monic.ne_zero
          simp_all), Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, hQ_deg]; lia
      have hcoeff_k_mon : ((Polynomial.X - Polynomial.C v) ^ (μ v - 1) * Q v).coeff k = 1 := by
        rw [← hmon_deg]; exact hmon_lead.coeff_natDegree
      rw [mul_assoc, Polynomial.coeff_C_mul, hcoeff_k_mon, mul_one]
      have hshift :
          iteratedDeriv (μ v - 1) (fun x : ℂ ↦ (1 : ℂ) / (Q v).eval x) v =
            iteratedDeriv (μ v - 1)
              (fun x : ℂ ↦
                1 / ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v), (v - S r + x))
              0 := by
        have hfn :
            (fun x : ℂ ↦
              1 / ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v), (v - S r + x)) =
            fun x : ℂ ↦ (fun t : ℂ ↦ (1 : ℂ) / (Q v).eval t) (v + x) := by
          funext x
          simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          have hprod :
              (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v), (v - S r + x)) =
                ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S r ≠ v), (v + x - S r) :=
            Finset.prod_congr rfl fun r _ ↦ by ring
          rw [hprod]
        have hcomp := iteratedDeriv_comp_const_add (μ v - 1)
          (fun t : ℂ ↦ (1 : ℂ) / (Q v).eval t) v
        have hcomp0 := congrArg (fun f : ℂ → ℂ ↦ f 0) hcomp
        change iteratedDeriv (μ v - 1) (fun x : ℂ ↦ (fun t : ℂ ↦ (1 : ℂ) / (Q v).eval t) (v + x))
          0 = iteratedDeriv (μ v - 1) (fun t : ℂ ↦ (1 : ℂ) / (Q v).eval t) (v + 0) at hcomp0
        rw [add_zero] at hcomp0
        rw [hfn, hcomp0]
      rw [hshift, div_eq_inv_mul]
    rw [← hcoeff_sum, hcoeff_k]

/-- **General Residue Identity** for `phiIterAux k ξ u`: for any `k : ℕ`, `ξ : Fin k → ℂ`, and
`u : ℝ`, let `S := suffixSum ξ`. Grouping the `k + 1` nodes `S r` (`r : Fin (k + 1)`) by their
distinct values `v` with multiplicity `μ_v ≥ 1`, `phiIterAux k ξ u` equals the sum over distinct
`v` of `(1 / (μ_v - 1)!) ∂_x^{μ_v - 1}|_{x=0} (exp(u (v + x)) / ∏_{S r ≠ v} (v - S r + x))`. -/
theorem phiIterAux_eq_sum_iteratedDeriv :
    ∀ (k : ℕ) (ξ : Fin k → ℂ) (u : ℝ),
      phiIterAux k ξ u =
        ∑ v ∈ (Finset.univ : Finset (Fin (k + 1))).image (suffixSum ξ),
          (((((Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r = v)).card - 1).factorial :
              ℂ))⁻¹) *
            iteratedDeriv
              ((Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r = v)).card - 1)
              (fun x : ℂ ↦
                Complex.exp ((u : ℂ) * (v + x)) /
                  ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r ≠ v),
                    (v - suffixSum ξ r + x))
              0 := by
  intro k
  induction k with
  | zero =>
    intro ξ u
    have himg : (Finset.univ : Finset (Fin 1)).image (suffixSum ξ) = {0} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨r, rfl⟩
        have hr : r = Fin.last 0 := Fin.eq_zero r
        rw [hr, suffixSum_last]
      · rintro rfl
        exact ⟨Fin.last 0, suffixSum_last ξ⟩
    have hcard : (Finset.univ.filter (fun r : Fin 1 ↦ suffixSum ξ r = 0)).card = 1 := by
      have hf : Finset.univ.filter (fun r : Fin 1 ↦ suffixSum ξ r = 0) = {Fin.last 0} := by
        ext r
        have hr : r = Fin.last 0 := Fin.eq_zero r
        rw [hr, Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and, suffixSum_last, iff_self]
      rw [hf, Finset.card_singleton]
    have hne : Finset.univ.filter (fun r : Fin 1 ↦ suffixSum ξ r ≠ 0) = ∅ := by
      ext r
      have hr : r = Fin.last 0 := Fin.eq_zero r
      rw [hr, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, suffixSum_last, ne_eq, not_true_eq_false,
        Finset.notMem_empty]
    rw [phiIterAux_zero, himg, Finset.sum_singleton, hcard, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, hne, Finset.prod_empty, div_one,
      zero_add, mul_zero, Complex.exp_zero]
  | succ k ih =>
    intro ξ u
    let S := suffixSum ξ
    let S' := suffixSum (Fin.init ξ)
    let c : ℂ := ξ (Fin.last k)
    let V := (Finset.univ : Finset (Fin (k + 2))).image S
    let V' := (Finset.univ : Finset (Fin (k + 1))).image S'
    let rhs : ℂ → ℂ := fun w ↦
      ∑ v ∈ V,
        (((((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1).factorial : ℂ))⁻¹) *
          iteratedDeriv ((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1)
            (fun x : ℂ ↦
              Complex.exp (w * (v + x)) /
                ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v), (v - S r + x))
            0
    have hrhs_zero : rhs 0 = 0 := by
      simp only [rhs, zero_mul, Complex.exp_zero]
      simpa [S, V] using sum_residue_const_zero S
    have hrel_S : ∀ r : Fin (k + 1), S r.castSucc = c + S' r := fun r ↦
      suffixSum_castSucc ξ r
    have hlast_S : S (Fin.last (k + 1)) = 0 := suffixSum_last ξ
    have hrhs_deriv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ ↦ rhs (x : ℂ))
          (Complex.exp ((t : ℂ) * c) * phiIterAux k (Fin.init ξ) t) t := by
      intro t
      have hsum_d : HasDerivAt (fun x : ℂ ↦ rhs x)
          (∑ v ∈ V,
            (((((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1).factorial :
                ℂ))⁻¹) *
              iteratedDeriv ((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1)
                (fun x : ℂ ↦
                  (v + x) *
                    (Complex.exp ((t : ℂ) * (v + x)) /
                      ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v), (v - S r + x)))
                0) (t : ℂ) :=
        HasDerivAt.fun_sum fun v _ ↦ residue_term_hasDerivAt ξ v (t : ℂ)
      have hrhs_eq :
          (∑ v ∈ V,
            (((((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1).factorial :
                ℂ))⁻¹) *
              iteratedDeriv ((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1)
                (fun x : ℂ ↦
                  (v + x) *
                    (Complex.exp ((t : ℂ) * (v + x)) /
                      ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v), (v - S r + x)))
                0) =
          Complex.exp ((t : ℂ) * c) * phiIterAux k (Fin.init ξ) t := by
        rw [ih (Fin.init ξ) t, Finset.mul_sum]
        have hS_term_v0 : ∀ v ∈ V, v ∉ V'.image (c + ·) →
            (((((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1).factorial : ℂ))⁻¹) *
              iteratedDeriv ((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1)
                (fun x : ℂ ↦
                  (v + x) *
                    (Complex.exp ((t : ℂ) * (v + x)) /
                      ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v), (v - S r + x)))
                0 = 0 := by
          intro v hv hnot
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
          have hr_last : r = Fin.last (k + 1) := by
            by_contra hne
            let r' : Fin (k + 1) := ⟨r.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.2)
              (fun h ↦ hne (Fin.ext h))⟩
            have hr_eq : r = r'.castSucc := Fin.ext rfl
            apply hnot
            refine Finset.mem_image.mpr ⟨S' r', Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
            rw [← hrel_S r', ← hr_eq]
          rw [hr_last, hlast_S] at hnot ⊢
          have hfilt : Finset.univ.filter (fun q : Fin (k + 2) ↦ S q = 0) = {Fin.last (k + 1)} := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            refine Fin.lastCases (by simp [hlast_S]) (fun q' ↦ ?_) q
            constructor
            · intro hq; exfalso; apply hnot
              refine Finset.mem_image.mpr ⟨S' q', Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
              rw [← hrel_S, hq]
            · intro hq; exact absurd hq (Fin.castSucc_lt_last q').ne
          rw [hfilt, Finset.card_singleton, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
            inv_one, one_mul, iteratedDeriv_zero]
          simp
        have hV_sub : V'.image (c + ·) ⊆ V := by
          intro v hv
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_univ _, hrel_S r⟩
        have hsum_V :
            (∑ v ∈ V,
              (((((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1).factorial :
                  ℂ))⁻¹) *
                iteratedDeriv ((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1)
                  (fun x : ℂ ↦
                    (v + x) *
                      (Complex.exp ((t : ℂ) * (v + x)) /
                        ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v), (v - S r + x)))
                  0) =
            ∑ v ∈ V'.image (c + ·),
              (((((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1).factorial :
                  ℂ))⁻¹) *
                iteratedDeriv ((Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1)
                  (fun x : ℂ ↦
                    (v + x) *
                      (Complex.exp ((t : ℂ) * (v + x)) /
                        ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v), (v - S r + x)))
                  0 := by
          symm; exact Finset.sum_subset hV_sub fun v hv hnot ↦ hS_term_v0 v hv hnot
        rw [hsum_V, Finset.sum_image (fun w₁ _ w₂ _ h ↦ add_left_cancel h)]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        let v := c + w
        by_cases hv0 : v = 0
        · have hcard_eq :
              (Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card =
                (Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r = w)).card + 1 := by
            have hpart :
                Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v) =
                  insert (Fin.last (k + 1))
                    ((Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r = w)).image Fin.castSucc) := by
              ext r
              refine Fin.lastCases ?_ (fun r' ↦ ?_) r
              · simp [hlast_S, hv0]
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_image]
                constructor
                · intro h
                  right; refine ⟨r', ?_, rfl⟩
                  exact add_left_cancel ((hrel_S r').symm.trans h)
                · rintro (h | ⟨q, hq, hqr⟩)
                  · exact absurd h (Fin.castSucc_lt_last r').ne
                  · rw [← hqr, hrel_S, hq]
            have hnot :
                Fin.last (k + 1) ∉
                  (Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r = w)).image Fin.castSucc := by
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
                not_and]
              intro q _ h; exact (Fin.castSucc_lt_last q).ne h
            rw [hpart, Finset.card_insert_of_notMem hnot,
              Finset.card_image_of_injective _ (Fin.castSucc_injective (k + 1))]
          have hprod_eq : ∀ x : ℂ,
              (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v), (v - S r + x)) =
                ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r ≠ w), (w - S' r + x) := by
            intro x
            have hpart :
                Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v) =
                  (Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r ≠ w)).image Fin.castSucc := by
              ext r
              refine Fin.lastCases ?_ (fun r' ↦ ?_) r
              · simp [hlast_S, hv0]
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro h; refine ⟨r', ?_, rfl⟩
                  intro heq; apply h; rw [hrel_S, heq]
                · rintro ⟨q, hq, hqr⟩; rw [← hqr, hrel_S]; intro h; exact hq (add_left_cancel h)
            rw [hpart, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective (k + 1) h)]
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            rw [hrel_S]; change c + w - (c + S' r) + x = w - S' r + x; ring
          obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hw
          have hμ'_pos : 0 < (Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r = S' r0)).card :=
            Finset.card_pos.mpr ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          set m := (Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r = S' r0)).card - 1
          have hcard_m1 :
              (Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = c + S' r0)).card - 1 = m + 1 := by
            change (Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card - 1 = m + 1
            rw [hcard_eq]; lia
          rw [hcard_m1]
          let g : ℂ → ℂ := fun x ↦
            Complex.exp ((t : ℂ) * (S' r0 + x)) /
              ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r ≠ S' r0), (S' r0 - S' r + x)
          have hg_eq :
              (fun x : ℂ ↦
                (c + S' r0 + x) *
                  (Complex.exp ((t : ℂ) * (c + S' r0 + x)) /
                    ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ c + S' r0),
                      (c + S' r0 - S r + x))) =
                fun x : ℂ ↦ x * (Complex.exp ((t : ℂ) * c) * g x) := by
            funext x
            have hv0' : c + S' r0 = 0 := hv0
            have hprodx := hprod_eq x
            change (v + x) * (Complex.exp ((t : ℂ) * (v + x)) /
              ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v), (v - S r + x)) =
              x * (Complex.exp ((t : ℂ) * c) * g x)
            rw [hprodx, show v = 0 from hv0', zero_add]
            dsimp only [g]
            have hexp_mul :
                Complex.exp ((t : ℂ) * x) =
                  Complex.exp ((t : ℂ) * c) * Complex.exp ((t : ℂ) * (S' r0 + x)) := by
              rw [← Complex.exp_add]; congr 1
              calc
                (t : ℂ) * x = (t : ℂ) * ((c + S' r0) + x) := by rw [hv0', zero_add]
                _ = (t : ℂ) * c + (t : ℂ) * (S' r0 + x) := by ring
            rw [hexp_mul]; ring
          have hg_cd : ContDiffAt ℂ (m + 1) (fun x : ℂ ↦ Complex.exp ((t : ℂ) * c) * g x) 0 := by
            have hden0 :
                (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r ≠ S' r0),
                  (S' r0 - S' r + 0)) ≠ 0 := by
              rw [Finset.prod_ne_zero_iff]
              intro r hr; simp only [add_zero, sub_ne_zero]; exact (Finset.mem_filter.mp hr).2.symm
            have hden_an : AnalyticAt ℂ
                (fun x : ℂ ↦ ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r ≠ S' r0),
                  (S' r0 - S' r + x)) 0 := by fun_prop
            have hnum_an : AnalyticAt ℂ (fun x : ℂ ↦ Complex.exp ((t : ℂ) * (S' r0 + x))) 0 := by
              fun_prop
            exact (analyticAt_const.mul (hnum_an.div hden_an hden0)).contDiffAt
          have hid_cd : ContDiffAt ℂ (m + 1) (fun x : ℂ ↦ x) 0 := by fun_prop
          rw [hg_eq, show (fun x : ℂ ↦ x * (Complex.exp ((t : ℂ) * c) * g x)) =
              (fun x : ℂ ↦ x) * (fun x : ℂ ↦ Complex.exp ((t : ℂ) * c) * g x) from rfl,
            iteratedDeriv_mul hid_cd hg_cd]
          have h1mem : 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by lia)
          have hsum_id :
              (∑ i ∈ Finset.range (m + 2),
                ((m + 1).choose i : ℂ) * iteratedDeriv i (fun x : ℂ ↦ x) 0 *
                  iteratedDeriv (m + 1 - i) (fun x : ℂ ↦ Complex.exp ((t : ℂ) * c) * g x) 0) =
                ((m + 1 : ℕ) : ℂ) *
                  iteratedDeriv m (fun x : ℂ ↦ Complex.exp ((t : ℂ) * c) * g x) 0 := by
            rw [← Finset.add_sum_erase _ _ h1mem]
            have hrest :
                ∑ i ∈ (Finset.range (m + 2)).erase 1,
                  ((m + 1).choose i : ℂ) * iteratedDeriv i (fun x : ℂ ↦ x) 0 *
                    iteratedDeriv (m + 1 - i) (fun x : ℂ ↦ Complex.exp ((t : ℂ) * c) * g x) 0 =
                  0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
              have hid : iteratedDeriv i (fun x : ℂ ↦ x) 0 = 0 := by
                have hid' : (fun x : ℂ ↦ x) = id := rfl
                rw [hid', iteratedDeriv_id]; simp [hi1]
              rw [hid, mul_zero, zero_mul]
            rw [hrest, add_zero]
            have hid1 : iteratedDeriv 1 (fun x : ℂ ↦ x) 0 = 1 := by
              have hid' : (fun x : ℂ ↦ x) = id := rfl
              rw [hid', iteratedDeriv_id]; simp
            rw [hid1, Nat.choose_one_right, Nat.add_sub_cancel, mul_one]
          rw [hsum_id, iteratedDeriv_const_mul_field]
          have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hfac : ((m + 1).factorial : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) = (m.factorial : ℂ)⁻¹ := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm (((m + 1 : ℕ) : ℂ)⁻¹),
              mul_assoc, inv_mul_cancel₀ hm1_ne, mul_one]
          dsimp only [g]
          calc
            ((m + 1).factorial : ℂ)⁻¹ *
                (((m + 1 : ℕ) : ℂ) *
                  (Complex.exp ((t : ℂ) * c) *
                    iteratedDeriv m
                      (fun x : ℂ ↦ Complex.exp ((t : ℂ) * (S' r0 + x)) /
                        ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r ≠ S' r0),
                          (S' r0 - S' r + x)) 0))
              = Complex.exp ((t : ℂ) * c) *
                  ((((m + 1).factorial : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ)) *
                    iteratedDeriv m
                      (fun x : ℂ ↦ Complex.exp ((t : ℂ) * (S' r0 + x)) /
                        ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r ≠ S' r0),
                          (S' r0 - S' r + x)) 0) := by ring
            _ = _ := by rw [hfac]
        · have hcard_eq :
              (Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v)).card =
                (Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r = w)).card := by
            have hpart :
                Finset.univ.filter (fun r : Fin (k + 2) ↦ S r = v) =
                  (Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r = w)).image Fin.castSucc := by
              ext r
              refine Fin.lastCases ?_ (fun r' ↦ ?_) r
              · simp [hlast_S, Ne.symm hv0]
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro h; exact ⟨r', add_left_cancel ((hrel_S r').symm.trans h), rfl⟩
                · rintro ⟨q, hq, hqr⟩; rw [← hqr, hrel_S, hq]
            rw [hpart, Finset.card_image_of_injective _ (Fin.castSucc_injective (k + 1))]
          have hprod_eq : ∀ x : ℂ,
              (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v), (v - S r + x)) =
                (v + x) *
                  ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r ≠ w), (w - S' r + x) := by
            intro x
            have hpart :
                Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v) =
                  insert (Fin.last (k + 1))
                    ((Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r ≠ w)).image Fin.castSucc) := by
              ext r
              refine Fin.lastCases ?_ (fun r' ↦ ?_) r
              · simp [hlast_S, Ne.symm hv0]
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_image]
                constructor
                · intro h; right; refine ⟨r', ?_, rfl⟩
                  intro heq; apply h; rw [hrel_S, heq]
                · rintro (h | ⟨q, hq, hqr⟩)
                  · exact absurd h (Fin.castSucc_lt_last r').ne
                  · rw [← hqr, hrel_S]; intro h; exact hq (add_left_cancel h)
            have hnot :
                Fin.last (k + 1) ∉
                  (Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r ≠ w)).image Fin.castSucc := by
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
                not_and]
              intro q _ h; exact (Fin.castSucc_lt_last q).ne h
            rw [hpart, Finset.prod_insert hnot, hlast_S, sub_zero,
              Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective (k + 1) h)]
            congr 1
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            rw [hrel_S]; change c + w - (c + S' r) + x = w - S' r + x; ring
          have hev :
              (fun x : ℂ ↦
                (v + x) *
                  (Complex.exp ((t : ℂ) * (v + x)) /
                    ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ S r ≠ v), (v - S r + x)))
                =ᶠ[nhds (0 : ℂ)]
              fun x : ℂ ↦
                Complex.exp ((t : ℂ) * c) *
                  (Complex.exp ((t : ℂ) * (w + x)) /
                    ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ S' r ≠ w),
                      (w - S' r + x)) := by
            have hnhd : Metric.ball (0 : ℂ) (‖v‖) ∈ nhds (0 : ℂ) :=
              Metric.ball_mem_nhds 0 (norm_pos_iff.mpr hv0)
            filter_upwards [hnhd] with x hx
            have hvx : v + x ≠ 0 := by
              intro hz; have hx' : x = -v := eq_neg_of_add_eq_zero_right hz
              rw [hx', Metric.mem_ball, dist_zero_right, norm_neg] at hx; exact lt_irrefl _ hx
            rw [hprod_eq x]
            have hexp_mul :
                Complex.exp ((t : ℂ) * (v + x)) =
                  Complex.exp ((t : ℂ) * c) * Complex.exp ((t : ℂ) * (w + x)) := by
              rw [← Complex.exp_add]; congr 1
              change (t : ℂ) * (c + w + x) = (t : ℂ) * c + (t : ℂ) * (w + x); ring
            rw [hexp_mul]; field_simp [hvx]
          rw [hcard_eq, hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]; ring
      rw [hrhs_eq] at hsum_d
      exact hsum_d.comp_ofReal
    have hdiff_const : ∀ t : ℝ, rhs (t : ℂ) - phiIterAux (k + 1) ξ t = 0 := by
      have hsub_deriv : ∀ t : ℝ,
          HasDerivAt (fun x : ℝ ↦ rhs (x : ℂ) - phiIterAux (k + 1) ξ x) 0 t := fun t ↦ by
        have hd := (hrhs_deriv t).sub (hasDerivAt_phiIterAux ξ t)
        rw [sub_self] at hd; exact hd
      have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hsub_deriv t).differentiableAt)
        (fun t ↦ (hsub_deriv t).deriv)
      intro t
      rw [hconst t 0, Complex.ofReal_zero, hrhs_zero, phiIterAux_succ,
        intervalIntegral.integral_same, sub_zero]
    exact (eq_of_sub_eq_zero (hdiff_const u)).symm

/-- **Proposition (`Phi=sum`)**: when all `ρ^-_{1, l-1, 0} ρ^+_{l, k, 0}` (`1 ≤ l ≤ k`) are
nonzero, `Φ_k(ξ)` equals the sum over `l ∈ 1..k` of `(exp(∑_{j ≥ l-1} ξ_j) - 1) /
(ρ^-_{1, l-1, 0} ρ^+_{l, k, 0})`. -/
theorem PhiFunc_eq_sum_div {k : ℕ} (hk : 1 ≤ k) (ξ : Fin k → ℂ)
    (hden : ∀ l ∈ Finset.Icc 1 k, rhoMinus ξ 1 (l - 1) 0 * rhoPlus ξ l k 0 ≠ 0) :
    PhiFunc ξ =
      ∑ l ∈ Finset.Icc 1 k,
        (Complex.exp (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ l ≤ j.1 + 1), ξ j) - 1) /
          (rhoMinus ξ 1 (l - 1) 0 * rhoPlus ξ l k 0) := by
  let S := suffixSum ξ
  have hS_inj : Function.Injective S := by
    have hdiff : ∀ (a b : Fin (k + 1)), a < b → S a ≠ S b := by
      intro a b hab heq
      have ha_lt_k : a.1 < k := lt_of_lt_of_le hab (Nat.le_of_lt_succ b.2)
      by_cases hbk : b.1 = k
      · have hb_last : b = Fin.last k := Fin.ext hbk
        have heq0 : S a = 0 := by rw [heq, hb_last]; exact suffixSum_last ξ
        have hl_mem : a.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by lia, by lia⟩
        have hnz := (mul_ne_zero_iff.mp (hden (a.1 + 1) hl_mem)).2
        rw [rhoPlus_def] at hnz
        have hk_mem : k ∈ Finset.Icc (a.1 + 1) k := Finset.mem_Icc.mpr ⟨by lia, le_rfl⟩
        have hzero :
            (0 : ℂ) + ∑ j ∈ Finset.univ.filter
              (fun j : Fin k ↦ a.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ k), ξ j = 0 := by
          rw [zero_add, ← heq0]
          dsimp only [S]
          rw [suffixSum_def]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hj := j.2; lia
        exact hnz (Finset.prod_eq_zero hk_mem hzero)
      · have hbk_lt : b.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ b.2) hbk
        have hl_mem : b.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by lia, by lia⟩
        have hnz := hden (b.1 + 1) hl_mem
        rw [Nat.add_sub_cancel] at hnz
        have hmnz := (mul_ne_zero_iff.mp hnz).1
        rw [rhoMinus_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by lia))] at hmnz
        have hprod_nz := (mul_ne_zero_iff.mp hmnz).2
        have hr_mem : a.1 + 1 ∈ Finset.Icc 1 b.1 := Finset.mem_Icc.mpr ⟨by lia, by lia⟩
        have hzero :
            (0 : ℂ) + ∑ j ∈ Finset.univ.filter
              (fun j : Fin k ↦ a.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ b.1), ξ j = 0 := by
          rw [zero_add]
          have hpart :
              Finset.univ.filter (fun j : Fin k ↦ a.1 ≤ j.1) =
                (Finset.univ.filter (fun j : Fin k ↦ a.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ b.1)) ∪
                  (Finset.univ.filter (fun j : Fin k ↦ b.1 ≤ j.1)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; lia
          have hdisj : Disjoint
              (Finset.univ.filter (fun j : Fin k ↦ a.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ b.1))
              (Finset.univ.filter (fun j : Fin k ↦ b.1 ≤ j.1)) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; lia
          have hS_split : S a =
              (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ a.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ b.1), ξ j) +
                S b := by
            simp only [S, suffixSum_def, hpart]; exact Finset.sum_union hdisj
          rw [heq] at hS_split
          exact (eq_sub_of_add_eq hS_split.symm).trans (sub_self _)
        exact hprod_nz (Finset.prod_eq_zero hr_mem hzero)
    intro a b heq
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd heq (hdiff a b h)
    · rfl
    · exact absurd heq.symm (hdiff b a h)
  have hphi := phiIterAux_eq_sum_iteratedDeriv k ξ 1
  have hconst := sum_residue_const_zero S
  have hk0 : k ≠ 0 := by lia
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hconst
  rw [PhiFunc_def, hphi]
  change (∑ v ∈ (Finset.univ : Finset (Fin (k + 1))).image S,
      (((((Finset.univ.filter (fun q : Fin (k + 1) ↦ S q = v)).card - 1).factorial : ℂ))⁻¹) *
        iteratedDeriv ((Finset.univ.filter (fun q : Fin (k + 1) ↦ S q = v)).card - 1)
          (fun x : ℂ ↦
            Complex.exp (((1 : ℝ) : ℂ) * (v + x)) /
              ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ S q ≠ v), (v - S q + x))
          0) = _
  rw [← sub_zero (∑ v ∈ (Finset.univ : Finset (Fin (k + 1))).image S, _)]
  nth_rw 2 [← hconst]
  rw [← Finset.sum_sub_distrib, Finset.sum_image (fun a _ b _ h ↦ hS_inj h)]
  have hcard1 : ∀ r : Fin (k + 1),
      (Finset.univ.filter (fun q : Fin (k + 1) ↦ S q = S r)).card = 1 := fun r ↦ by
    have hf : Finset.univ.filter (fun q : Fin (k + 1) ↦ S q = S r) = {r} := by
      ext q; simp [hS_inj.eq_iff]
    rw [hf, Finset.card_singleton]
  have hne_erase : ∀ r : Fin (k + 1),
      Finset.univ.filter (fun q : Fin (k + 1) ↦ S q ≠ S r) = Finset.univ.erase r := fun r ↦ by
    ext q; simp [hS_inj.ne_iff]
  have hterm : ∀ r : Fin (k + 1),
      (((((Finset.univ.filter (fun q : Fin (k + 1) ↦ S q = S r)).card - 1).factorial : ℂ))⁻¹) *
        iteratedDeriv ((Finset.univ.filter (fun q : Fin (k + 1) ↦ S q = S r)).card - 1)
          (fun x : ℂ ↦
            Complex.exp (((1 : ℝ) : ℂ) * (S r + x)) /
              ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ S q ≠ S r), (S r - S q + x))
          0 -
      (((((Finset.univ.filter (fun q : Fin (k + 1) ↦ S q = S r)).card - 1).factorial : ℂ))⁻¹) *
        iteratedDeriv ((Finset.univ.filter (fun q : Fin (k + 1) ↦ S q = S r)).card - 1)
          (fun x : ℂ ↦
            1 / ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ S q ≠ S r), (S r - S q + x))
          0 =
      (Complex.exp (S r) - 1) / ∏ q ∈ Finset.univ.erase r, (S r - S q) := fun r ↦ by
    rw [hcard1 r, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, one_mul,
      iteratedDeriv_zero, iteratedDeriv_zero, hne_erase r]
    have hprod0 : (∏ q ∈ Finset.univ.erase r, (S r - S q + 0)) =
        ∏ q ∈ Finset.univ.erase r, (S r - S q) :=
      Finset.prod_congr rfl fun _ _ ↦ add_zero _
    change (Complex.exp (((1 : ℝ) : ℂ) * (S r + 0)) / ∏ q ∈ Finset.univ.erase r, (S r - S q + 0)) -
        ((1 : ℂ) / ∏ q ∈ Finset.univ.erase r, (S r - S q + 0)) =
      (Complex.exp (S r) - 1) / ∏ q ∈ Finset.univ.erase r, (S r - S q)
    rw [Complex.ofReal_one, one_mul, add_zero, hprod0, sub_div]
  rw [Finset.sum_congr rfl (fun r _ ↦ hterm r)]
  rw [Fin.sum_univ_castSucc, show S (Fin.last k) = 0 from suffixSum_last ξ, Complex.exp_zero,
    sub_self, zero_div, add_zero]
  refine Finset.sum_bij (fun r : Fin k ↦ fun _ ↦ r.1 + 1)
    (fun r _ ↦ Finset.mem_Icc.mpr ⟨by lia, by lia⟩) (fun _ _ _ _ h ↦ by ext; lia)
    (fun l hl ↦ ⟨⟨l - 1, by have := Finset.mem_Icc.mp hl; lia⟩, Finset.mem_univ _,
      by have := Finset.mem_Icc.mp hl; lia⟩)
    fun r _ ↦ ?_
  have hS_num :
      S r.castSucc = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r.1 + 1 ≤ j.1 + 1), ξ j := by
    change suffixSum ξ r.castSucc = _
    rw [suffixSum_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]; lia
  have hden_eq :
      (∏ q ∈ Finset.univ.erase r.castSucc, (S r.castSucc - S q)) =
        rhoMinus ξ 1 r.1 0 * rhoPlus ξ (r.1 + 1) k 0 := by
    have hpart : (Finset.univ.erase r.castSucc : Finset (Fin (k + 1))) =
        (Finset.univ.filter (fun q : Fin (k + 1) ↦ q.1 < r.1)) ∪
          (Finset.univ.filter (fun q : Fin (k + 1) ↦ r.1 < q.1)) := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        ne_eq]
      constructor
      · intro h
        have hval : q.1 ≠ r.1 := fun hv ↦ h (Fin.ext (by simpa [Fin.val_castSucc] using hv))
        lia
      · rintro (h | h) <;> intro heq <;> subst heq <;> simp at h
    have hdisj : Disjoint
        (Finset.univ.filter (fun q : Fin (k + 1) ↦ q.1 < r.1))
        (Finset.univ.filter (fun q : Fin (k + 1) ↦ r.1 < q.1)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2; simp only [Finset.mem_filter] at h1 h2; lia
    rw [hpart, Finset.prod_union hdisj]
    have hleft :
        (∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ q.1 < r.1), (S r.castSucc - S q)) =
          rhoMinus ξ 1 r.1 0 := by
      by_cases hr0 : r.1 = 0
      · have hemp : Finset.univ.filter (fun q : Fin (k + 1) ↦ q.1 < r.1) = ∅ := by
          ext q; simp [hr0]
        rw [hemp, Finset.prod_empty, hr0, rhoMinus_of_lt _ (by decide)]
      · rw [rhoMinus_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by lia))]
        have hneg :
            (∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ q.1 < r.1), (S r.castSucc - S q)) =
              (-1 : ℂ) ^ r.1 *
                ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ q.1 < r.1),
                  (S q - S r.castSucc) := by
          have hcard_lt : (Finset.univ.filter (fun q : Fin (k + 1) ↦ q.1 < r.1)).card = r.1 := by
            refine Finset.card_eq_of_bijective (fun a ha ↦ ⟨a, by lia⟩) ?_ ?_ ?_
            · intro q hq; exact ⟨q.1, (Finset.mem_filter.mp hq).2, rfl⟩
            · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
            · intro a₁ a₂ _ _ h; exact Fin.mk.inj h
          have hneg' :
              (∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ q.1 < r.1), (S r.castSucc - S q)) =
                ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ q.1 < r.1),
                  ((-1 : ℂ) * (S q - S r.castSucc)) :=
            Finset.prod_congr rfl fun q _ ↦ by ring
          rw [hneg', Finset.prod_mul_distrib, Finset.prod_const, hcard_lt]
        rw [hneg, show r.1 - 1 + 1 = r.1 by lia]
        congr 1
        refine Finset.prod_bij (fun q _ ↦ q.1 + 1)
          (fun q hq ↦ Finset.mem_Icc.mpr ⟨by lia, by have := (Finset.mem_filter.mp hq).2; lia⟩)
          (fun _ _ _ _ h ↦ by ext; lia)
          (fun s hs ↦ ⟨⟨s - 1, by have := Finset.mem_Icc.mp hs; lia⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_Icc.mp hs; lia⟩,
            by have := Finset.mem_Icc.mp hs; lia⟩)
          fun q hq ↦ ?_
        have hqr : q.1 < r.1 := (Finset.mem_filter.mp hq).2
        have hpartq : Finset.univ.filter (fun j : Fin k ↦ q.1 ≤ j.1) =
            (Finset.univ.filter (fun j : Fin k ↦ q.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1)) ∪
              (Finset.univ.filter (fun j : Fin k ↦ r.1 ≤ j.1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; lia
        have hdisjq : Disjoint
            (Finset.univ.filter (fun j : Fin k ↦ q.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1))
            (Finset.univ.filter (fun j : Fin k ↦ r.1 ≤ j.1)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; lia
        have hSq : S q =
            (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ q.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1), ξ j) +
              S r.castSucc := by
          simp only [S, suffixSum_def, hpartq, Fin.val_castSucc]; exact Finset.sum_union hdisjq
        rw [hSq]; ring
    have hright :
        (∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ r.1 < q.1), (S r.castSucc - S q)) =
          rhoPlus ξ (r.1 + 1) k 0 := by
      rw [rhoPlus_def]
      refine Finset.prod_bij (fun q _ ↦ q.1)
        (fun q hq ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hq).2; lia,
          Nat.le_of_lt_succ q.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun s hs ↦ ⟨⟨s, by have := Finset.mem_Icc.mp hs; lia⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_Icc.mp hs; lia⟩, rfl⟩)
        fun q hq ↦ ?_
      have hqr : r.1 < q.1 := (Finset.mem_filter.mp hq).2
      have hpartq : Finset.univ.filter (fun j : Fin k ↦ r.1 ≤ j.1) =
          (Finset.univ.filter (fun j : Fin k ↦ r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ q.1)) ∪
            (Finset.univ.filter (fun j : Fin k ↦ q.1 ≤ j.1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; lia
      have hdisjq : Disjoint
          (Finset.univ.filter (fun j : Fin k ↦ r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ q.1))
          (Finset.univ.filter (fun j : Fin k ↦ q.1 ≤ j.1)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; lia
      have hSr : S r.castSucc =
          (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ q.1), ξ j) +
            S q := by
        simp only [S, suffixSum_def, hpartq, Fin.val_castSucc]; exact Finset.sum_union hdisjq
      rw [hSr]; ring
    rw [hleft, hright]
  rw [hden_eq, hS_num, Nat.add_sub_cancel]

end Papers.arxiv_2112_15063
