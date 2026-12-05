module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, Fatma Ylmaz, "Inverse
   Problem For Dirichlet Boundary Value Problems", arXiv:2110.02546,
   https://arxiv.org/abs/2110.02546. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02546.Defs
public import Papers.arxiv_2110_02546.FourierCosine
public import Papers.arxiv_2110_02546.SpectralAsymptotics

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Sobolev.Wkp.Basic

/-!
# Repaired Yilmaz–Veliev Series Expansion and Literal `(e7)` Counterexample

Formalizes the elementary denominator sum bound (``), the repaired third-order
Yilmaz–Veliev eigenvalue series expansion (`Lemma \ref{L1}`, ``), the remainder and
first-order eigenvalue asymptotics (``, ``, ``), and a
concrete periodic `W^{2,1}(0, 1)` counterexample refuting the literally printed `(e7)` formula
(`makale.tex:226`) in `arXiv:2110.02546`.

## Main declarations

* `Papers.arxiv_2110_02546.sum_inv_mul_two_add_bound`: logarithmic harmonic bound
  `` on `∑_{m₁ ≠ 0, -2m} |m₁ (2m + m₁)|⁻¹`.
* `Papers.arxiv_2110_02546.lemma1_yilmaz_veliev_repaired`: repaired third-order Yilmaz–Veliev
  series expansion (`Lemma \ref{L1}`, ``).
* `Papers.arxiv_2110_02546.r3_asymptotic_bound`: cubic logarithmic remainder bound
  `R₃ = O((log m / m)³)` (``).
* `Papers.arxiv_2110_02546.eigval_first_order_asymptotic`: first-order eigenvalue asymptotic
  `λ_m = (m π)² + c₀ - c_{2m} + O(log m / m)` (``).
* `Papers.arxiv_2110_02546.tendsto_eigval_sub_pi_sq`: leading asymptotic `λ_m - (m π)² → 0`
  under `c₀ = 0` (``).
* `Papers.arxiv_2110_02546.lemma1_literal_e7_counterexample`: periodic `W^{2,1}(0, 1)`
  potential `1 + cos(2 π x)` showing `(e7)` differs from `a₂` by
  `~ (4 π² - 2) / (32 π⁴) m⁻²` and refuting the literal printed `(e7)` identity.

## Source correspondence

Corresponds to Section 2 (``, ``, ``, ``–``,
``) of `makale.tex` (`arXiv:2110.02546`). See
`Papers/arxiv_2110_02546/README.md` (`## Formalization Notes`) regarding the literal printed `(e7)`
denominator discrepancy (`makale.tex:226`).
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Real Topology

namespace Papers.arxiv_2110_02546

/-! ### 1. Elementary Harmonic and Denominator Sum Bound (``) -/

section HarmonicBound

private def invProd (m : ℕ) (m₁ : ℤ) : ℝ :=
  if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)|⁻¹

private lemma invProd_nonneg (m : ℕ) (m₁ : ℤ) : 0 ≤ invProd m m₁ := by
  dsimp [invProd]; split_ifs <;> positivity

private lemma sum_Icc_inv_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp [hk1_pos.ne']; ring
    rw [hdiff] at hlog; push_cast at ih hlog ⊢; linarith

private lemma invProd_pos_nat (m n : ℕ) :
    invProd m (n + 1 : ℤ) = (((n : ℝ) + 1) * (2 * (m : ℝ) + (n : ℝ) + 1))⁻¹ := by
  dsimp [invProd]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨by omega, by omega⟩)]
  have hpos : 0 < ((n + 1 : ℤ) : ℝ) * (2 * (m : ℝ) + ((n + 1 : ℤ) : ℝ)) := by
    push_cast; positivity
  rw [abs_of_pos hpos]; push_cast; ring_nf

private lemma invProd_neg_tail (m n : ℕ) :
    invProd m (-2 * (m : ℤ) - (n + 1 : ℤ)) = invProd m (n + 1 : ℤ) := by
  rw [invProd_pos_nat m n]; dsimp [invProd]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨by omega, by omega⟩)]
  have hmul : ((-2 * (m : ℤ) - (n + 1 : ℤ) : ℤ) : ℝ) *
      (2 * (m : ℝ) + ((-2 * (m : ℤ) - (n + 1 : ℤ) : ℤ) : ℝ)) =
      ((n : ℝ) + 1) * (2 * (m : ℝ) + (n : ℝ) + 1) := by push_cast; ring
  rw [hmul, abs_of_pos (by positivity)]

private lemma summable_invProd_pos_nat (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun n : ℕ ↦ invProd m (n + 1 : ℤ)) ∧
      (∑' n : ℕ, invProd m (n + 1 : ℤ)) ≤
        (2 * (m : ℝ))⁻¹ * (1 + Real.log (m : ℝ)) + (m : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let f : ℕ → ℝ := fun n ↦ invProd m (n + 1 : ℤ)
  have hle_sq : ∀ n : ℕ, f n ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := fun n ↦ by
    dsimp [f]; rw [invProd_pos_nat]
    exact inv_anti₀ (by positivity) (by nlinarith [hm_pos, show (0 : ℝ) ≤ n by positivity])
  have hsq_sum : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) :=
    ((summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two)).congr
      fun n ↦ by push_cast; simp [one_div]
  have hf_sum : Summable f := Summable.of_nonneg_of_le (fun _ ↦ invProd_nonneg _ _) hle_sq hsq_sum
  have hsplit := hf_sum.sum_add_tsum_nat_add m
  have hhead : ∑ n ∈ Finset.range m, f n ≤ (2 * (m : ℝ))⁻¹ * (1 + Real.log (m : ℝ)) := by
    have hterm : ∀ n ∈ Finset.range m, f n ≤ (2 * (m : ℝ))⁻¹ * ((n + 1 : ℕ) : ℝ)⁻¹ := fun n _ ↦ by
      dsimp [f]; rw [invProd_pos_nat]
      have hge : ((n : ℝ) + 1) * (2 * (m : ℝ)) ≤ ((n : ℝ) + 1) * (2 * (m : ℝ) + n + 1) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      exact (inv_anti₀ (by positivity) hge).trans_eq (by push_cast; field_simp [hm_pos.ne', hn1])
    have hbij : ∑ n ∈ Finset.range m, ((n + 1 : ℕ) : ℝ)⁻¹ = ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ :=
      Finset.sum_bij (fun n _ ↦ n + 1)
        (fun n hn ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hn; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)
    calc ∑ n ∈ Finset.range m, f n
        ≤ ∑ n ∈ Finset.range m, (2 * (m : ℝ))⁻¹ * ((n + 1 : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (2 * (m : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ := by rw [← Finset.mul_sum, hbij]
      _ ≤ (2 * (m : ℝ))⁻¹ * (1 + Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log m hm) (by positivity)
  have htail : (∑' k : ℕ, f (k + m)) ≤ (m : ℝ)⁻¹ := by
    have hsum_tail : Summable (fun k : ℕ ↦ f (k + m)) := (summable_nat_add_iff m).mpr hf_sum
    have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, f (k + m) ≤ (m : ℝ)⁻¹ := fun N ↦ by
      have hterm : ∀ k : ℕ, f (k + m) ≤ ((m : ℝ) + k)⁻¹ - ((m : ℝ) + k + 1)⁻¹ := fun k ↦ by
        have hp := invProd_pos_nat m (k + m); push_cast at hp
        rw [show f (k + m) = (((k : ℝ) + m + 1) * (2 * (m : ℝ) + ((k : ℝ) + m) + 1))⁻¹ by
          simpa [f] using hp]
        have h1 : ((m : ℝ) + k) * ((m : ℝ) + k + 1) ≤
            ((k : ℝ) + m + 1) * (2 * (m : ℝ) + ((k : ℝ) + m) + 1) := by
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        refine (inv_anti₀ (by positivity) h1).trans_eq ?_
        field_simp [show (m : ℝ) + k ≠ 0 by positivity, show (m : ℝ) + k + 1 ≠ 0 by positivity]
        ring
      have htel : ∑ k ∈ Finset.range N, (((m : ℝ) + k)⁻¹ - ((m : ℝ) + k + 1)⁻¹) =
          (m : ℝ)⁻¹ - ((m : ℝ) + N)⁻¹ := by
        simpa [add_assoc] using Finset.sum_range_sub' (fun k : ℕ ↦ ((m : ℝ) + k)⁻¹) N
      exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans (htel ▸ sub_le_self _ (by positivity))
    exact le_of_tendsto hsum_tail.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)
  exact ⟨hf_sum, by linarith⟩

private lemma sum_invProd_middle (m : ℕ) (hm : 2 ≤ m) :
    ∑ z ∈ Finset.Icc (-2 * (m : ℤ)) 0, invProd m z ≤
      (m : ℝ)⁻¹ * (1 + Real.log 2 + Real.log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hmid : ∑ z ∈ Finset.Icc (-2 * (m : ℤ)) 0, invProd m z =
      ∑ j ∈ Finset.Icc 1 (2 * m - 1), ((j : ℝ) * (2 * (m : ℝ) - j))⁻¹ := by
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_bij (fun z _ ↦ (-z).toNat) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_Icc, ne_eq] at hz
      have hz0 : z ≠ 0 := fun h0 ↦ hz.2 (by simp [invProd, h0])
      have hz2m : z ≠ -2 * (m : ℤ) := fun h0 ↦ hz.2 (by simp [invProd, h0])
      rw [Finset.mem_Icc]; omega
    · intro z₁ hz₁ z₂ hz₂ h; simp only [Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      refine ⟨-(j : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
        by omega⟩
      dsimp [invProd]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj.1
      have hjm_pos : (0 : ℝ) < 2 * (m : ℝ) - j := by
        have : (j : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : j < 2 * m)
        linarith
      rw [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg, neg_mul, abs_neg,
        abs_of_pos (mul_pos hj_pos hjm_pos)]
      exact inv_ne_zero (by positivity)
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_Icc] at hz
      have hz0 : z ≠ 0 := fun h0 ↦ hz.2 (by simp [invProd, h0])
      have hz2m : z ≠ -2 * (m : ℤ) := fun h0 ↦ hz.2 (by simp [invProd, h0])
      dsimp [invProd]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hz0, hz2m⟩)]
      rw [show (((-z).toNat : ℕ) : ℝ) = -(z : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (by omega)]
      have hneg_pos : 0 < -(z : ℝ) := by exact_mod_cast (by omega : 0 < -z)
      have h2m_pos : 0 < 2 * (m : ℝ) + z := by exact_mod_cast (by omega : 0 < 2 * (m : ℤ) + z)
      rw [show (z : ℝ) * (2 * (m : ℝ) + z) = -(-(z : ℝ) * (2 * (m : ℝ) - -(z : ℝ))) by ring,
        abs_neg, abs_of_pos (mul_pos hneg_pos (by linarith)),
        show 2 * (m : ℝ) - -(z : ℝ) = 2 * (m : ℝ) + z by ring]
  have hpf : ∀ j ∈ Finset.Icc 1 (2 * m - 1), ((j : ℝ) * (2 * (m : ℝ) - j))⁻¹ =
      (2 * (m : ℝ))⁻¹ * ((j : ℝ)⁻¹ + ((2 * m - j : ℕ) : ℝ)⁻¹) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have hjm_ne : (2 * (m : ℝ) - j) ≠ 0 := by
      have : (j : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : j < 2 * m)
      linarith
    rw [Nat.cast_sub (by omega : j ≤ 2 * m)]; push_cast
    field_simp [hm_pos.ne', hj_ne, hjm_ne]; ring
  have hsym : ∑ j ∈ Finset.Icc 1 (2 * m - 1), ((2 * m - j : ℕ) : ℝ)⁻¹ =
      ∑ j ∈ Finset.Icc 1 (2 * m - 1), (j : ℝ)⁻¹ :=
    Finset.sum_bij (fun j _ ↦ 2 * m - j)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact ⟨2 * m - k, Finset.mem_Icc.mpr ⟨by omega,
        by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  rw [hmid, Finset.sum_congr rfl hpf, ← Finset.mul_sum, Finset.sum_add_distrib, hsym, ← two_mul,
    mul_inv, show (2 : ℝ)⁻¹ * (m : ℝ)⁻¹ * (2 * ∑ j ∈ Finset.Icc 1 (2 * m - 1), (j : ℝ)⁻¹) =
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (2 * m - 1), (j : ℝ)⁻¹ by ring]
  have hlog : 1 + Real.log ((2 * m - 1 : ℕ) : ℝ) ≤ 1 + Real.log 2 + Real.log (m : ℝ) := by
    have hle : ((2 * m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hpos1 : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m - 1)
    linarith [Real.log_le_log hpos1 hle, Real.log_mul two_ne_zero hm_pos.ne']
  exact mul_le_mul_of_nonneg_left
    ((sum_Icc_inv_le_one_add_log (2 * m - 1) (by omega)).trans hlog) (by positivity)

/-- **Elementary harmonic/denominator sum bound (``)**:
`∑_{m₁ ≠ 0, -2m} |m₁ (2m + m₁)|⁻¹ = O(log m / m)` for `m ≥ 2`. -/
theorem sum_inv_mul_two_add_bound :
    ∃ C ≥ 0, ∀ m : ℕ, 2 ≤ m →
      Summable (fun m₁ : ℤ ↦ if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
        else |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)|⁻¹) ∧
      (∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
        else |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)|⁻¹) ≤ C * (Real.log (m : ℝ) / (m : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := (4 + Real.log 2) / Real.log 2 + 2
  refine ⟨C, by positivity, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let f : ℤ → ℝ := invProd m
  let mid : ℤ → ℝ := fun z ↦ if -2 * (m : ℤ) ≤ z ∧ z ≤ 0 then f z else 0
  let pos : ℤ → ℝ := fun z ↦ if 0 < z then f z else 0
  let neg : ℤ → ℝ := fun z ↦ if z < -2 * (m : ℤ) then f z else 0
  have hmid_supp : ∀ z ∉ Finset.Icc (-2 * (m : ℤ)) 0, mid z = 0 := fun z hz ↦ by
    rw [Finset.mem_Icc] at hz; dsimp [mid]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hz h)
  have hmid_sum : Summable mid := summable_of_ne_finset_zero hmid_supp
  have hmid_tsum : ∑' z : ℤ, mid z = ∑ z ∈ Finset.Icc (-2 * (m : ℤ)) 0, f z := by
    rw [tsum_eq_sum hmid_supp]
    exact Finset.sum_congr rfl fun z hz ↦ by
      dsimp [mid]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_Icc.mp hz))
  obtain ⟨hpos_nat, hpos_nat_le⟩ := summable_invProd_pos_nat m hm1
  let i₁ : ℕ → ℤ := fun n ↦ (n + 1 : ℤ)
  have hi₁ : Function.Injective i₁ := fun _ _ h ↦ by dsimp [i₁] at h; omega
  have hpos_has : HasSum pos (∑' n : ℕ, f (n + 1 : ℤ)) :=
    (hi₁.hasSum_iff fun z hz ↦ by
      dsimp [pos]; split_ifs
      · exact False.elim (hz ⟨(z - 1).toNat, by dsimp [i₁]; omega⟩)
      · rfl).mp ((show pos ∘ i₁ = fun n : ℕ ↦ f (n + 1 : ℤ) from funext fun n ↦ by
        dsimp [pos, i₁]; exact ite_eq_left_iff.mpr fun h ↦ by omega) ▸ hpos_nat.hasSum)
  let i₂ : ℕ → ℤ := fun n ↦ -2 * (m : ℤ) - (n + 1 : ℤ)
  have hi₂ : Function.Injective i₂ := fun _ _ h ↦ by dsimp [i₂] at h; omega
  have hneg_has : HasSum neg (∑' n : ℕ, f (n + 1 : ℤ)) :=
    (hi₂.hasSum_iff fun z hz ↦ by
      dsimp [neg]; split_ifs
      · exact False.elim (hz ⟨(-2 * (m : ℤ) - z - 1).toNat, by dsimp [i₂]; omega⟩)
      · rfl).mp ((show neg ∘ i₂ = fun n : ℕ ↦ f (n + 1 : ℤ) from funext fun n ↦ by
        dsimp [neg, i₂]; rw [ite_eq_left_iff.mpr fun h ↦ by omega]
        exact invProd_neg_tail m n) ▸ hpos_nat.hasSum)
  have hf_eq : f = fun z ↦ mid z + pos z + neg z := funext fun z ↦ by
    dsimp [mid, pos, neg]
    by_cases h1 : 0 < z
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]; ring
    · by_cases h2 : z < -2 * (m : ℤ)
      · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (by omega)]; ring
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨by omega, by omega⟩)),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
  have hf_sum : Summable f := hf_eq ▸ (hmid_sum.add hpos_has.summable).add hneg_has.summable
  have hf_tsum : ∑' z : ℤ, f z =
      (∑ z ∈ Finset.Icc (-2 * (m : ℤ)) 0, f z) + 2 * (∑' n : ℕ, f (n + 1 : ℤ)) := by
    conv_lhs => rw [hf_eq]
    rw [(hmid_sum.add hpos_has.summable).tsum_add hneg_has.summable,
      hmid_sum.tsum_add hpos_has.summable, hmid_tsum, hpos_has.tsum_eq, hneg_has.tsum_eq]; ring
  have hmid_le := sum_invProd_middle m hm
  have h1_le : 1 ≤ Real.log (m : ℝ) / Real.log 2 :=
    (one_le_div hlog2).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast hm))
  have htot : ∑' z : ℤ, f z ≤
      (4 + Real.log 2) * (m : ℝ)⁻¹ + 2 * (Real.log (m : ℝ) / (m : ℝ)) := by
    rw [hf_tsum]
    have hmul : 2 * ((2 * (m : ℝ))⁻¹ * (1 + Real.log (m : ℝ)) + (m : ℝ)⁻¹) =
        3 * (m : ℝ)⁻¹ + Real.log (m : ℝ) / (m : ℝ) := by field_simp [hm_pos.ne']; ring
    have hmid' : (m : ℝ)⁻¹ * (1 + Real.log 2 + Real.log (m : ℝ)) =
        (1 + Real.log 2) * (m : ℝ)⁻¹ + Real.log (m : ℝ) / (m : ℝ) := by field_simp [hm_pos.ne']
    linarith
  have h4_le : (4 + Real.log 2) * (m : ℝ)⁻¹ ≤
      ((4 + Real.log 2) / Real.log 2) * (Real.log (m : ℝ) / (m : ℝ)) :=
    (mul_le_mul_of_nonneg_left h1_le (by positivity)).trans_eq' (mul_one _) |>.trans_eq (by ring)
  exact ⟨hf_sum, htot.trans (by dsimp only [C]; linarith)⟩

end HarmonicBound

/-! ### 2. Repaired Yilmaz–Veliev Series Expansion (``, ``) -/

section SeriesExpansionProof

private def equivPairDiff : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.1 + p.2)
  invFun k := (k.1, k.2 - k.1)
  left_inv p := Prod.ext rfl (by dsimp; ring)
  right_inv k := Prod.ext rfl (by dsimp; ring)

private def equivTripleDiff : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ where
  toFun p := (p.1, p.1 + p.2.1, p.1 + p.2.1 + p.2.2)
  invFun k := (k.1, k.2.1 - k.1, k.2.2 - k.2.1)
  left_inv p := Prod.ext rfl (Prod.ext (by dsimp; ring) (by dsimp; ring))
  right_inv k := Prod.ext rfl (Prod.ext (by dsimp; ring) (by dsimp; ring))

private lemma abs_cosCoeff_le {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume)
    (r : ℤ) : |cosCoeff q r| ≤ ∫ x in Ioo (0 : ℝ) 1, |q x| := by
  rw [cosCoeff_def, ← Real.norm_eq_abs]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hq
  have hcos : Continuous (fun x : ℝ ↦ Real.cos ((r : ℝ) * Real.pi * x)) := by fun_prop
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hmono : ∫ x in (0 : ℝ)..1, ‖q x * Real.cos ((r : ℝ) * Real.pi * x)‖ ≤
      ∫ x in (0 : ℝ)..1, ‖q x‖ :=
    intervalIntegral.integral_mono_on zero_le_one (hi.mul_continuousOn hcos.continuousOn).norm
      hi.norm fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp only [Real.norm_eq_abs]

private lemma sin_int_neg (u : ℝ → ℝ) (r : ℤ) :
    (∫ x in (0 : ℝ)..1, u x * Real.sin ((-r : ℤ) * Real.pi * x)) =
      -∫ x in (0 : ℝ)..1, u x * Real.sin ((r : ℝ) * Real.pi * x) := by
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    simp only [Int.cast_neg, neg_mul, Real.sin_neg, mul_neg]

private lemma denom_inv_le_invProd {q : ℝ → ℝ} {m : ℕ} {lam : ℝ}
    (hlam : |lam - ((m : ℝ) * Real.pi) ^ 2| ≤
      3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1)
    (hm_sep : 2 * (3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1) ≤ (m : ℝ) * Real.pi ^ 2)
    {k : ℤ} (hk1 : k ≠ 0) (hk2 : k ≠ -2 * (m : ℤ)) :
    |lam - (((m : ℤ) + k : ℝ) * Real.pi) ^ 2|⁻¹ ≤ (2 / Real.pi ^ 2) * invProd m k ∧
      lam - (((m : ℤ) + k : ℝ) * Real.pi) ^ 2 ≠ 0 := by
  have hdl := dirichlet_denominator_lower_bound hlam hm_sep
    (k := (m : ℤ) + k) (by omega) (by omega)
  rw [show (((m : ℤ) + k : ℤ) : ℝ) = (m : ℝ) + k from by push_cast; rfl] at hdl
  rw [show ((m : ℝ) - ((m : ℝ) + k)) * ((m : ℝ) + ((m : ℝ) + k)) =
    -((k : ℝ) * (2 * (m : ℝ) + k)) by ring, abs_neg] at hdl
  have h2mk : (2 * (m : ℤ) + k : ℤ) ≠ 0 := by omega
  have hprod_pos : 0 < |(k : ℝ) * (2 * (m : ℝ) + k)| :=
    abs_pos.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hk1) (by exact_mod_cast h2mk))
  refine ⟨?_, abs_pos.mp (lt_of_lt_of_le (by positivity) hdl)⟩
  dsimp [invProd]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hk1, hk2⟩)]
  exact (inv_anti₀ (by positivity) hdl).trans_eq (by field_simp [Real.pi_ne_zero, hprod_pos.ne'])

private lemma summable_invProd_of_ge {m : ℕ} (hm : 2 ≤ m) : Summable (invProd m) := by
  obtain ⟨_, _, hsum⟩ := sum_inv_mul_two_add_bound; exact (hsum m hm).1

private lemma tsum_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    ∑' p : α × β, f p.1 * g p.2 = (∑' a : α, f a) * (∑' b : β, g b) :=
  (hf.tsum_mul_tsum hg (Summable.mul_of_nonneg hf hg hf0 hg0)).symm

private lemma abs_mul4_div_mul2_le {a b c w d d₁ d₂ M i₁ i₂ : ℝ}
    (hM : 0 ≤ M) (hd : 0 ≤ d) (hi₁ : 0 ≤ i₁)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hw : |w| ≤ d)
    (hd₁ : |d₁|⁻¹ ≤ (2 / Real.pi ^ 2) * i₁) (hd₂ : |d₂|⁻¹ ≤ (2 / Real.pi ^ 2) * i₂) :
    |(a * b * c * w) / (d₁ * d₂)| ≤ (M ^ 3 * d * (4 / Real.pi ^ 4)) * (i₁ * i₂) := by
  rw [div_eq_mul_inv, abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_mul, mul_inv]
  have hnum : |a| * |b| * |c| * |w| ≤ M * M * M * d :=
    mul_le_mul (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hM) hc (abs_nonneg _)
      (by positivity)) hw (abs_nonneg _) (by positivity)
  have hden : |d₁|⁻¹ * |d₂|⁻¹ ≤ (2 / Real.pi ^ 2 * i₁) * (2 / Real.pi ^ 2 * i₂) :=
    mul_le_mul hd₁ hd₂ (inv_nonneg.mpr (abs_nonneg _)) (mul_nonneg (by positivity) hi₁)
  exact (mul_le_mul hnum hden (by positivity) (by positivity)).trans_eq (by ring)

private lemma hasSum_graph2 {f : ℤ → ℝ} (hf : Summable f) (c : ℝ) (g : ℤ → ℤ) :
    HasSum (fun p : ℤ × ℤ ↦ if p.2 = g p.1 then f p.1 * c else 0) ((∑' x : ℤ, f x) * c) := by
  have hinj : Function.Injective (fun x : ℤ ↦ (x, g x)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  refine (hinj.hasSum_iff fun p hp ↦ ?_).mp ?_
  · split_ifs with h
    · exact False.elim (hp ⟨p.1, Prod.ext rfl h.symm⟩)
    · rfl
  · rw [← tsum_mul_right]
    simpa only [Function.comp_def, ↓reduceIte] using (hf.mul_right c).hasSum

private lemma hasSum_graph3 {f : ℤ × ℤ → ℝ} (hf : Summable f) (c : ℝ) (g : ℤ × ℤ → ℤ) :
    HasSum (fun p : ℤ × ℤ × ℤ ↦ if p.2.2 = g (p.1, p.2.1) then f (p.1, p.2.1) * c else 0)
      ((∑' p : ℤ × ℤ, f p) * c) := by
  have hinj : Function.Injective (fun p : ℤ × ℤ ↦ (p.1, p.2, g p)) :=
    fun _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
  refine (hinj.hasSum_iff fun p hp ↦ ?_).mp ?_
  · split_ifs with h
    · exact False.elim (hp ⟨(p.1, p.2.1), Prod.ext rfl (Prod.ext rfl h.symm)⟩)
    · rfl
  · rw [← tsum_mul_right]
    simpa only [Function.comp_def, ↓reduceIte, Prod.mk.eta] using (hf.mul_right c).hasSum

private lemma step1_series_split {q : ℝ → ℝ} {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}
    (hm1 : 1 ≤ m) (h : IsDirichletEigenpair q lam u u') :
    let s : ℤ → ℝ := fun r ↦ ∫ x in (0 : ℝ)..1, u x * Real.sin ((r : ℝ) * Real.pi * x)
    let T₁ : ℤ → ℝ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
      else cosCoeff q m₁ * s ((m : ℤ) + m₁)
    Summable T₁ ∧
      (lam - ((m : ℝ) * Real.pi) ^ 2) * s m =
        (cosCoeff q 0 - cosCoeff q (2 * m)) * s m + ∑' m₁ : ℤ, T₁ m₁ := by
  intro s T₁
  obtain ⟨hconv_sum, hconv_eq⟩ := dirichlet_eigenpair_convolution h (m : ℤ)
  let head : ℤ → ℝ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then
    cosCoeff q m₁ * s ((m : ℤ) + m₁) else 0
  have hhead_supp : ∀ m₁ ∉ ({0, -2 * (m : ℤ)} : Finset ℤ), head m₁ = 0 := fun m₁ hm₁ ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm₁
    dsimp [head]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hhead_sum : Summable head := summable_of_ne_finset_zero hhead_supp
  have hhead_tsum : ∑' m₁ : ℤ, head m₁ = (cosCoeff q 0 - cosCoeff q (2 * m)) * s m := by
    rw [tsum_eq_sum hhead_supp, Finset.sum_pair (by omega : (0 : ℤ) ≠ -2 * (m : ℤ))]
    simp only [head, true_or, ↓reduceIte, or_true, add_zero]
    have hs_neg : s (-((m : ℕ) : ℤ)) = -s m := by
      simpa only [s, Int.cast_natCast] using sin_int_neg u m
    rw [show (m : ℤ) + (-2 * (m : ℤ)) = -((m : ℕ) : ℤ) by omega, hs_neg,
      show (-2 * (m : ℤ)) = -((2 * m : ℕ) : ℤ) by omega, cosCoeff_neg]
    push_cast; ring
  have hT₁_eq : T₁ = fun m₁ ↦ cosCoeff q m₁ * s ((m : ℤ) + m₁) - head m₁ := funext fun m₁ ↦ by
    dsimp [T₁, head]; split_ifs <;> ring
  have hconv_eq' : (lam - ((m : ℝ) * Real.pi) ^ 2) * s m =
      ∑' m₁ : ℤ, cosCoeff q m₁ * s ((m : ℤ) + m₁) := by simpa [s] using hconv_eq
  refine ⟨hT₁_eq ▸ hconv_sum.sub hhead_sum, ?_⟩
  linarith [hconv_eq', hhead_tsum, show ∑' m₁ : ℤ, T₁ m₁ =
    (∑' m₁ : ℤ, cosCoeff q m₁ * s ((m : ℤ) + m₁)) - ∑' m₁ : ℤ, head m₁ from
    hT₁_eq ▸ hconv_sum.tsum_sub hhead_sum]

private lemma summable_a1_b1 {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume)
    {m : ℕ} (hm2 : 2 ≤ m) {lam : ℝ}
    (hlam : |lam - ((m : ℝ) * Real.pi) ^ 2| ≤
      3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1)
    (hm_sep : 2 * (3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1) ≤ (m : ℝ) * Real.pi ^ 2) :
    Summable (fun m₁ : ℤ ↦ a1Term q m lam m₁) ∧
      Summable (fun m₁ : ℤ ↦ b1Term q m lam m₁) := by
  set M := ∫ x in Ioo (0 : ℝ) 1, |q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hinv := summable_invProd_of_ge hm2
  refine ⟨Summable.of_norm_bounded (hinv.mul_left (M ^ 2 * (2 / Real.pi ^ 2))) fun m₁ ↦ ?_,
      Summable.of_norm_bounded (hinv.mul_left (M ^ 2 * (2 / Real.pi ^ 2))) fun m₁ ↦ ?_⟩
  · rw [Real.norm_eq_abs, a1Term_apply]; split_ifs with hb
    · rw [abs_zero]; exact mul_nonneg (by positivity) (invProd_nonneg _ _)
    · push Not at hb
      have hd := (denom_inv_le_invProd hlam hm_sep hb.1 hb.2).1
      have hc := abs_cosCoeff_le hq m₁
      rw [div_eq_mul_inv, abs_mul, abs_mul, abs_inv]
      exact (mul_le_mul (mul_le_mul hc hc (abs_nonneg _) hM_nn) hd
        (inv_nonneg.mpr (abs_nonneg _)) (by positivity)).trans_eq (by ring)
  · rw [Real.norm_eq_abs, b1Term_apply]; split_ifs with hb
    · rw [abs_zero]; exact mul_nonneg (by positivity) (invProd_nonneg _ _)
    · push Not at hb
      have hd := (denom_inv_le_invProd hlam hm_sep hb.1 hb.2).1
      have hc1 := abs_cosCoeff_le hq m₁; have hc2 := abs_cosCoeff_le hq (2 * (m : ℤ) + m₁)
      rw [div_eq_mul_inv, abs_mul, abs_mul, abs_inv]
      exact (mul_le_mul (mul_le_mul hc1 hc2 (abs_nonneg _) hM_nn) hd
        (inv_nonneg.mpr (abs_nonneg _)) (by positivity)).trans_eq (by ring)

private lemma summable_a2_b2 {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume)
    {m : ℕ} (hm2 : 2 ≤ m) {lam : ℝ}
    (hlam : |lam - ((m : ℝ) * Real.pi) ^ 2| ≤
      3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1)
    (hm_sep : 2 * (3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1) ≤ (m : ℝ) * Real.pi ^ 2) :
    Summable (fun p : ℤ × ℤ ↦ a2Term q m lam p) ∧
      Summable (fun p : ℤ × ℤ ↦ b2Term q m lam p) := by
  set M := ∫ x in Ioo (0 : ℝ) 1, |q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hinv := summable_invProd_of_ge hm2
  have hinv2 : Summable (fun k : ℤ × ℤ ↦ invProd m k.1 * invProd m k.2) :=
    Summable.mul_of_nonneg hinv hinv (invProd_nonneg m) (invProd_nonneg m)
  refine ⟨equivPairDiff.symm.summable_iff.mp <| Summable.of_norm_bounded
      (hinv2.mul_left (M ^ 3 * (4 / Real.pi ^ 4))) fun k ↦ ?_,
    equivPairDiff.symm.summable_iff.mp <| Summable.of_norm_bounded
      (hinv2.mul_left (M ^ 3 * (4 / Real.pi ^ 4))) fun k ↦ ?_⟩
  · rw [Real.norm_eq_abs, Function.comp_apply]; dsimp [equivPairDiff]
    rw [a2Term_apply]; dsimp only; rw [show k.1 + (k.2 - k.1) = k.2 by ring]
    split_ifs with hb
    · rw [abs_zero]; exact mul_nonneg (by positivity)
        (mul_nonneg (invProd_nonneg _ _) (invProd_nonneg _ _))
    · push Not at hb
      have hbd := abs_mul4_div_mul2_le hM_nn zero_le_one (invProd_nonneg m k.1)
        (abs_cosCoeff_le hq k.1) (abs_cosCoeff_le hq (k.2 - k.1)) (abs_cosCoeff_le hq k.2)
        (by norm_num : |(1 : ℝ)| ≤ 1) (denom_inv_le_invProd hlam hm_sep hb.1 hb.2.1).1
        (denom_inv_le_invProd hlam hm_sep hb.2.2.1 hb.2.2.2).1
      rw [mul_one, mul_one] at hbd
      rwa [show ((m : ℤ) : ℝ) + k.1 + ((k.2 - k.1 : ℤ) : ℝ) = ((m : ℤ) : ℝ) + k.2 by
        push_cast; ring]
  · rw [Real.norm_eq_abs, Function.comp_apply]; dsimp [equivPairDiff]
    rw [b2Term_apply]; dsimp only; rw [show k.1 + (k.2 - k.1) = k.2 by ring]
    split_ifs with hb
    · rw [abs_zero]; exact mul_nonneg (by positivity)
        (mul_nonneg (invProd_nonneg _ _) (invProd_nonneg _ _))
    · push Not at hb
      have hbd := abs_mul4_div_mul2_le hM_nn zero_le_one (invProd_nonneg m k.1)
        (abs_cosCoeff_le hq k.1) (abs_cosCoeff_le hq (k.2 - k.1))
        (abs_cosCoeff_le hq (2 * (m : ℤ) + k.2)) (by norm_num : |(1 : ℝ)| ≤ 1)
        (denom_inv_le_invProd hlam hm_sep hb.1 hb.2.1).1
        (denom_inv_le_invProd hlam hm_sep hb.2.2.1 hb.2.2.2).1
      rw [mul_one, mul_one] at hbd
      rwa [show 2 * (m : ℤ) + k.1 + (k.2 - k.1) = 2 * (m : ℤ) + k.2 by ring,
        show ((m : ℤ) : ℝ) + k.1 + ((k.2 - k.1 : ℤ) : ℝ) = ((m : ℤ) : ℝ) + k.2 by push_cast; ring]

private lemma r3Term_equiv_bound {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume)
    {m : ℕ} {lam : ℝ} {u : ℝ → ℝ}
    (hlam : |lam - ((m : ℝ) * Real.pi) ^ 2| ≤
      3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1)
    (hm_sep : 2 * (3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1) ≤ (m : ℝ) * Real.pi ^ 2)
    (hf5 : ∀ r : ℤ, |∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((r : ℝ) * Real.pi * x)| ≤
      4 * (∫ x in Ioo (0 : ℝ) 1, |q x|)) :
    let M := ∫ x in Ioo (0 : ℝ) 1, |q x|
    ∀ k : ℤ × ℤ × ℤ, |r3Term q u m lam (equivTripleDiff.symm k)| ≤
      (32 * M ^ 4 / Real.pi ^ 6) * (invProd m k.1 * invProd m k.2.1 * invProd m k.2.2) := by
  intro M ⟨k₁, k₂, k₃⟩
  dsimp [equivTripleDiff]; rw [r3Term_apply]; dsimp only
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  rw [show k₁ + (k₂ - k₁) = k₂ by ring, show k₂ + (k₃ - k₂) = k₃ by ring]
  by_cases hbad : k₁ = 0 ∨ k₁ = -2 * (m : ℤ) ∨ k₂ = 0 ∨ k₂ = -2 * (m : ℤ) ∨
      k₃ = 0 ∨ k₃ = -2 * (m : ℤ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbad h, abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (invProd_nonneg _ _)
      (invProd_nonneg _ _)) (invProd_nonneg _ _))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbad]
    push Not at hbad; obtain ⟨hk1a, hk1b, hk2a, hk2b, hk3a, hk3b⟩ := hbad
    have hd1 := (denom_inv_le_invProd hlam hm_sep hk1a hk1b).1
    have hd2 := (denom_inv_le_invProd hlam hm_sep hk2a hk2b).1
    have hd3 := (denom_inv_le_invProd hlam hm_sep hk3a hk3b).1
    have hs' : |∫ x in (0 : ℝ)..1, q x * u x * Real.sin (((m : ℤ) + k₃ : ℝ) * Real.pi * x)| ≤
        4 * M := by simpa [Int.cast_add, Int.cast_natCast] using hf5 ((m : ℤ) + k₃)
    rw [show ((m : ℤ) : ℝ) + k₁ + ((k₂ - k₁ : ℤ) : ℝ) = ((m : ℤ) : ℝ) + k₂ by push_cast; ring,
      show ((m : ℤ) : ℝ) + k₂ + ((k₃ - k₂ : ℤ) : ℝ) = ((m : ℤ) : ℝ) + k₃ by push_cast; ring]
    have h12 := abs_mul4_div_mul2_le hM_nn (mul_nonneg zero_le_four hM_nn) (invProd_nonneg m k₁)
      (abs_cosCoeff_le hq k₁) (abs_cosCoeff_le hq (k₂ - k₁)) (abs_cosCoeff_le hq (k₃ - k₂))
      hs' hd1 hd2
    rw [← div_div, abs_div]
    exact (mul_le_mul h12 hd3 (inv_nonneg.mpr (abs_nonneg _))
      (mul_nonneg (by positivity) (mul_nonneg (invProd_nonneg _ _) (invProd_nonneg _ _)))).trans_eq
      (by ring)

private lemma step2_expand {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume)
    {m : ℕ} (hm2 : 2 ≤ m) {lam : ℝ} {u u' : ℝ → ℝ}
    (hdir : IsDirichletEigenpair q lam u u')
    (hlam : |lam - ((m : ℝ) * Real.pi) ^ 2| ≤
      3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1)
    (hm_sep : 2 * (3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1) ≤ (m : ℝ) * Real.pi ^ 2)
    (ha1 : Summable (fun m₁ : ℤ ↦ a1Term q m lam m₁))
    (hb1 : Summable (fun m₁ : ℤ ↦ b1Term q m lam m₁)) :
    let s : ℤ → ℝ := fun r ↦ ∫ x in (0 : ℝ)..1, u x * Real.sin ((r : ℝ) * Real.pi * x)
    let T₁ : ℤ → ℝ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
      else cosCoeff q m₁ * s ((m : ℤ) + m₁)
    let T₂ : ℤ × ℤ → ℝ := fun p ↦
      if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
      else (cosCoeff q p.1 * cosCoeff q p.2 * s ((m : ℤ) + p.1 + p.2)) /
        (lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2)
    Summable T₂ ∧
      ∑' m₁ : ℤ, T₁ m₁ = a1Sum q m lam * s m - b1Sum q m lam * s m + ∑' p : ℤ × ℤ, T₂ p := by
  intro s T₁ T₂
  set M := ∫ x in Ioo (0 : ℝ) 1, |q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hinv := summable_invProd_of_ge hm2
  have hs_shift : Summable (fun k : ℤ ↦ |s ((m : ℤ) + k)|) :=
    (Equiv.summable_iff (Equiv.addLeft (m : ℤ))).mpr (summable_abs_dirichlet_eigenpair_sin hdir)
  let F₂ : ℤ × ℤ → ℝ := fun p ↦ if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) then 0
    else (cosCoeff q p.1 * cosCoeff q p.2 * s ((m : ℤ) + p.1 + p.2)) /
      (lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2)
  have hF₂_sum : Summable F₂ :=
    equivPairDiff.symm.summable_iff.mp <| Summable.of_norm_bounded
      ((Summable.mul_of_nonneg hinv hs_shift (invProd_nonneg m) fun _ ↦ abs_nonneg _).mul_left
        (M ^ 2 * (2 / Real.pi ^ 2))) fun k ↦ by
        rw [Real.norm_eq_abs, Function.comp_apply]; dsimp [F₂, equivPairDiff]
        split_ifs with hb
        · rw [abs_zero]; exact mul_nonneg (by positivity)
            (mul_nonneg (invProd_nonneg _ _) (abs_nonneg _))
        · push Not at hb
          have hd := (denom_inv_le_invProd hlam hm_sep hb.1 hb.2).1
          have hc1 := abs_cosCoeff_le hq k.1; have hc2 := abs_cosCoeff_le hq (k.2 - k.1)
          rw [div_eq_mul_inv, abs_mul, abs_mul, abs_mul, abs_inv,
            show (m : ℤ) + k.1 + (k.2 - k.1) = (m : ℤ) + k.2 by ring]
          exact (mul_le_mul (mul_le_mul (mul_le_mul hc1 hc2 (abs_nonneg _) hM_nn) le_rfl
            (abs_nonneg _) (by positivity)) hd (inv_nonneg.mpr (abs_nonneg _))
            (by positivity)).trans_eq (by ring)
  have hT₁_tsum : ∑' m₁ : ℤ, T₁ m₁ = ∑' p : ℤ × ℤ, F₂ p := by
    have hpt : ∀ m₁ : ℤ, T₁ m₁ = ∑' m₂ : ℤ, F₂ (m₁, m₂) := fun m₁ ↦ by
      dsimp [T₁, F₂]; split_ifs with hb
      · simp
      · push Not at hb
        have hD_ne := (denom_inv_le_invProd hlam hm_sep hb.1 hb.2).2
        have hce := (dirichlet_eigenpair_convolution hdir ((m : ℤ) + m₁)).2
        have hs_eq : s ((m : ℤ) + m₁) = (lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹ *
            ∑' m₂ : ℤ, cosCoeff q m₂ * s ((m : ℤ) + m₁ + m₂) :=
          (eq_inv_mul_iff_mul_eq₀ hD_ne).mpr (by
            simpa only [s, add_assoc, Int.cast_add, Int.cast_natCast] using hce)
        rw [hs_eq, ← mul_assoc, mul_comm (cosCoeff q m₁) _, mul_assoc, ← tsum_mul_left,
          ← tsum_mul_left]
        exact tsum_congr fun m₂ ↦ by simp only [div_eq_mul_inv]; ring
    rw [tsum_congr hpt, ← hF₂_sum.tsum_prod' hF₂_sum.prod_factor]
  let A₁ : ℤ × ℤ → ℝ := fun p ↦ if p.2 = -p.1 then a1Term q m lam p.1 * s m else 0
  let B₁ : ℤ × ℤ → ℝ := fun p ↦ if p.2 = -2 * (m : ℤ) - p.1 then b1Term q m lam p.1 * s m else 0
  have hF₂_split : F₂ = fun p ↦ A₁ p - B₁ p + T₂ p := funext fun ⟨p₁, p₂⟩ ↦ by
    dsimp [F₂, A₁, B₁, T₂]
    by_cases hp1 : p₁ = 0 ∨ p₁ = -2 * (m : ℤ)
    · have hp' : p₁ = 0 ∨ p₁ = -2 * (m : ℤ) ∨ p₁ + p₂ = 0 ∨ p₁ + p₂ = -2 * (m : ℤ) :=
        hp1.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp' h), a1Term_apply, b1Term_apply]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h)]
      simp only [zero_mul, ite_self, sub_zero, add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1]
      by_cases h0 : p₁ + p₂ = 0
      · have hp2 : p₂ = -p₁ := by omega
        have hp' : p₁ = 0 ∨ p₁ = -2 * (m : ℤ) ∨ p₁ + p₂ = 0 ∨ p₁ + p₂ = -2 * (m : ℤ) :=
          Or.inr (Or.inr (Or.inl h0))
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hp' h), a1Term_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hp1), sub_zero, add_zero,
          add_assoc (m : ℤ) p₁ p₂, h0, add_zero, hp2, cosCoeff_neg]
        simp only [Int.cast_natCast]; ring
      · by_cases h2m : p₁ + p₂ = -2 * (m : ℤ)
        · have hp2 : p₂ = -2 * (m : ℤ) - p₁ := by omega
          have hp' : p₁ = 0 ∨ p₁ = -2 * (m : ℤ) ∨ p₁ + p₂ = 0 ∨ p₁ + p₂ = -2 * (m : ℤ) :=
            Or.inr (Or.inr (Or.inr h2m))
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hp' h), b1Term_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hp1), zero_sub, add_zero,
            add_assoc (m : ℤ) p₁ p₂, h2m]
          have hs_neg : s ((m : ℤ) + (-2 * (m : ℤ))) = -s m := by
            rw [show (m : ℤ) + (-2 * (m : ℤ)) = -((m : ℕ) : ℤ) by omega]
            simpa only [s, Int.cast_natCast] using sin_int_neg u m
          rw [hs_neg, show p₂ = -(2 * (m : ℤ) + p₁) by omega, cosCoeff_neg]
          simp only [Int.cast_natCast]; ring
        · have hp' : ¬ (p₁ = 0 ∨ p₁ = -2 * (m : ℤ) ∨ p₁ + p₂ = 0 ∨ p₁ + p₂ = -2 * (m : ℤ)) :=
            fun h ↦ h.elim (fun h1 ↦ hp1 (Or.inl h1)) fun h ↦ h.elim (fun h2 ↦ hp1 (Or.inr h2))
              fun h ↦ h.elim h0 h2m
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hp')]; ring
  have hA₁_has : HasSum A₁ (a1Sum q m lam * s m) := by
    simpa only [a1Sum_def] using hasSum_graph2 ha1 (s m) (fun m₁ ↦ -m₁)
  have hB₁_has : HasSum B₁ (b1Sum q m lam * s m) := by
    simpa only [b1Sum_def] using hasSum_graph2 hb1 (s m) (fun m₁ ↦ -2 * (m : ℤ) - m₁)
  have hT₂_sum : Summable T₂ :=
    (show T₂ = fun p ↦ F₂ p - A₁ p + B₁ p from funext fun p ↦ by rw [hF₂_split]; ring) ▸
      (hF₂_sum.sub hA₁_has.summable).add hB₁_has.summable
  refine ⟨hT₂_sum, ?_⟩
  rw [hT₁_tsum, hF₂_split, (hA₁_has.summable.sub hB₁_has.summable).tsum_add hT₂_sum,
    hA₁_has.summable.tsum_sub hB₁_has.summable, hA₁_has.tsum_eq, hB₁_has.tsum_eq]

private lemma step3_expand {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume)
    {m : ℕ} (hm2 : 2 ≤ m) {lam : ℝ} {u u' : ℝ → ℝ}
    (hdir : IsDirichletEigenpair q lam u u')
    (hlam : |lam - ((m : ℝ) * Real.pi) ^ 2| ≤
      3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1)
    (hm_sep : 2 * (3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1) ≤ (m : ℝ) * Real.pi ^ 2)
    (ha2 : Summable (fun p : ℤ × ℤ ↦ a2Term q m lam p))
    (hb2 : Summable (fun p : ℤ × ℤ ↦ b2Term q m lam p))
    (hr3 : Summable (fun p : ℤ × ℤ × ℤ ↦ r3Term q u m lam p)) :
    let s : ℤ → ℝ := fun r ↦ ∫ x in (0 : ℝ)..1, u x * Real.sin ((r : ℝ) * Real.pi * x)
    let T₂ : ℤ × ℤ → ℝ := fun p ↦
      if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
      else (cosCoeff q p.1 * cosCoeff q p.2 * s ((m : ℤ) + p.1 + p.2)) /
        (lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2)
    ∑' p : ℤ × ℤ, T₂ p = a2Sum q m lam * s m - b2Sum q m lam * s m + r3Sum q u m lam := by
  intro s T₂
  set M := ∫ x in Ioo (0 : ℝ) 1, |q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hinv := summable_invProd_of_ge hm2
  have hs_shift : Summable (fun k : ℤ ↦ |s ((m : ℤ) + k)|) :=
    (Equiv.summable_iff (Equiv.addLeft (m : ℤ))).mpr (summable_abs_dirichlet_eigenpair_sin hdir)
  let D₁ : ℤ → ℝ := fun k ↦ lam - (((m : ℤ) + k : ℝ) * Real.pi) ^ 2
  let F₃ : ℤ × ℤ × ℤ → ℝ := fun p ↦
    if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2.1 = 0 ∨ p.1 + p.2.1 = -2 * (m : ℤ) then 0
    else (cosCoeff q p.1 * cosCoeff q p.2.1 * cosCoeff q p.2.2 *
      s ((m : ℤ) + p.1 + p.2.1 + p.2.2)) / (D₁ p.1 * D₁ (p.1 + p.2.1))
  have hF₃_sum : Summable F₃ :=
    equivTripleDiff.symm.summable_iff.mp <| Summable.of_norm_bounded
      (((Summable.mul_of_nonneg hinv (Summable.mul_of_nonneg hinv hs_shift (invProd_nonneg m)
        fun _ ↦ abs_nonneg _) (invProd_nonneg m) fun k ↦
        mul_nonneg (invProd_nonneg _ _) (abs_nonneg _)).congr fun k ↦
        (mul_assoc _ _ _).symm).mul_left (M ^ 3 * (4 / Real.pi ^ 4))) fun k ↦ by
        rw [Real.norm_eq_abs, Function.comp_apply]; dsimp [F₃, equivTripleDiff, D₁]
        rw [show k.1 + (k.2.1 - k.1) = k.2.1 by ring,
          show (m : ℤ) + k.1 + (k.2.1 - k.1) + (k.2.2 - k.2.1) = (m : ℤ) + k.2.2 by ring]
        split_ifs with hb
        · rw [abs_zero]; exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
            (invProd_nonneg _ _) (invProd_nonneg _ _)) (abs_nonneg _))
        · push Not at hb
          have hbd := abs_mul4_div_mul2_le hM_nn (abs_nonneg (s ((m : ℤ) + k.2.2)))
            (invProd_nonneg m k.1) (abs_cosCoeff_le hq k.1) (abs_cosCoeff_le hq (k.2.1 - k.1))
            (abs_cosCoeff_le hq (k.2.2 - k.2.1)) le_rfl
            (denom_inv_le_invProd hlam hm_sep hb.1 hb.2.1).1
            (by simpa [Int.cast_add, Int.cast_natCast] using
              (denom_inv_le_invProd hlam hm_sep hb.2.2.1 hb.2.2.2).1)
          exact hbd.trans_eq (by ring)
  have hT₂_tsum : ∑' p : ℤ × ℤ, T₂ p = ∑' p : ℤ × ℤ × ℤ, F₃ p := by
    have hpt : ∀ p : ℤ × ℤ, T₂ p = ∑' m₃ : ℤ, F₃ (p.1, p.2, m₃) := fun ⟨p₁, p₂⟩ ↦ by
      dsimp [T₂, F₃, D₁]; split_ifs with hb
      · simp
      · push Not at hb
        have hD_ne : lam - (((m : ℤ) + (p₁ + p₂ : ℤ) : ℝ) * Real.pi) ^ 2 ≠ 0 := by
          simpa only [Int.cast_add, Int.cast_natCast] using
            (denom_inv_le_invProd hlam hm_sep hb.2.2.1 hb.2.2.2).2
        have hce := (dirichlet_eigenpair_convolution hdir ((m : ℤ) + p₁ + p₂)).2
        have hs_eq : s ((m : ℤ) + p₁ + p₂) =
            (lam - (((m : ℤ) + (p₁ + p₂ : ℤ) : ℝ) * Real.pi) ^ 2)⁻¹ *
              ∑' m₃ : ℤ, cosCoeff q m₃ * s ((m : ℤ) + p₁ + p₂ + m₃) :=
          (eq_inv_mul_iff_mul_eq₀ hD_ne).mpr (by
            simpa only [s, add_assoc, Int.cast_add, Int.cast_natCast] using hce)
        rw [hs_eq, div_eq_mul_inv]
        have hre : cosCoeff q p₁ * cosCoeff q p₂ *
            ((lam - (((m : ℤ) + (p₁ + p₂ : ℤ) : ℝ) * Real.pi) ^ 2)⁻¹ *
              ∑' m₃ : ℤ, cosCoeff q m₃ * s ((m : ℤ) + p₁ + p₂ + m₃)) *
            (lam - (((m : ℤ) + p₁ : ℝ) * Real.pi) ^ 2)⁻¹ =
            (cosCoeff q p₁ * cosCoeff q p₂ *
              (lam - (((m : ℤ) + p₁ : ℝ) * Real.pi) ^ 2)⁻¹ *
              (lam - (((m : ℤ) + (p₁ + p₂ : ℤ) : ℝ) * Real.pi) ^ 2)⁻¹) *
              ∑' m₃ : ℤ, cosCoeff q m₃ * s ((m : ℤ) + p₁ + p₂ + m₃) := by ring
        rw [hre, ← tsum_mul_left]
        exact tsum_congr fun m₃ ↦ by simp only [div_eq_mul_inv, mul_inv, Int.cast_add]; ring
    have hF₃_assoc : Summable (fun t : (ℤ × ℤ) × ℤ ↦ F₃ (Equiv.prodAssoc ℤ ℤ ℤ t)) :=
      (Equiv.prodAssoc ℤ ℤ ℤ).summable_iff.mpr hF₃_sum
    calc ∑' p : ℤ × ℤ, T₂ p
        = ∑' p : ℤ × ℤ, ∑' m₃ : ℤ, F₃ (p.1, p.2, m₃) := tsum_congr hpt
      _ = ∑' t : (ℤ × ℤ) × ℤ, F₃ (Equiv.prodAssoc ℤ ℤ ℤ t) :=
          (hF₃_assoc.tsum_prod' hF₃_assoc.prod_factor).symm
      _ = ∑' p : ℤ × ℤ × ℤ, F₃ p := (Equiv.prodAssoc ℤ ℤ ℤ).tsum_eq F₃
  let A₂ : ℤ × ℤ × ℤ → ℝ := fun p ↦
    if p.2.2 = -(p.1 + p.2.1) then a2Term q m lam (p.1, p.2.1) * s m else 0
  let B₂ : ℤ × ℤ × ℤ → ℝ := fun p ↦
    if p.2.2 = -2 * (m : ℤ) - (p.1 + p.2.1) then b2Term q m lam (p.1, p.2.1) * s m else 0
  have hF₃_split : F₃ = fun p ↦ A₂ p - B₂ p + r3Term q u m lam p := funext fun ⟨p₁, p₂, p₃⟩ ↦ by
    dsimp [F₃, A₂, B₂, D₁]; rw [r3Term_apply]; dsimp only
    by_cases hp : p₁ = 0 ∨ p₁ = -2 * (m : ℤ) ∨ p₁ + p₂ = 0 ∨ p₁ + p₂ = -2 * (m : ℤ)
    · have hp' : p₁ = 0 ∨ p₁ = -2 * (m : ℤ) ∨ p₁ + p₂ = 0 ∨ p₁ + p₂ = -2 * (m : ℤ) ∨
          p₁ + p₂ + p₃ = 0 ∨ p₁ + p₂ + p₃ = -2 * (m : ℤ) := by
        rcases hp with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp' h), a2Term_apply, b2Term_apply]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      simp only [zero_mul, ite_self, sub_zero, add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      by_cases h0 : p₁ + p₂ + p₃ = 0
      · have hp3 : p₃ = -(p₁ + p₂) := by omega
        have hp' : p₁ = 0 ∨ p₁ = -2 * (m : ℤ) ∨ p₁ + p₂ = 0 ∨ p₁ + p₂ = -2 * (m : ℤ) ∨
            p₁ + p₂ + p₃ = 0 ∨ p₁ + p₂ + p₃ = -2 * (m : ℤ) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp3 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hp' h), a2Term_apply]; dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), sub_zero, add_zero,
          show (m : ℤ) + p₁ + p₂ + p₃ = (m : ℤ) by omega, hp3, cosCoeff_neg]
        simp only [Int.cast_add, Int.cast_natCast]; ring
      · by_cases h2m : p₁ + p₂ + p₃ = -2 * (m : ℤ)
        · have hp3 : p₃ = -2 * (m : ℤ) - (p₁ + p₂) := by omega
          have hp' : p₁ = 0 ∨ p₁ = -2 * (m : ℤ) ∨ p₁ + p₂ = 0 ∨ p₁ + p₂ = -2 * (m : ℤ) ∨
              p₁ + p₂ + p₃ = 0 ∨ p₁ + p₂ + p₃ = -2 * (m : ℤ) :=
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2m))))
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hp3 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hp' h), b2Term_apply]; dsimp only
          have hs_neg : s (-((m : ℕ) : ℤ)) = -s m := by
            simpa only [s, Int.cast_natCast] using sin_int_neg u m
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), zero_sub, add_zero,
            show (m : ℤ) + p₁ + p₂ + p₃ = -((m : ℕ) : ℤ) by omega, hs_neg,
            show p₃ = -(2 * (m : ℤ) + p₁ + p₂) by omega, cosCoeff_neg]
          simp only [Int.cast_add, Int.cast_natCast]; ring
        · have hnot : ¬ (p₁ = 0 ∨ p₁ = -2 * (m : ℤ) ∨ p₁ + p₂ = 0 ∨ p₁ + p₂ = -2 * (m : ℤ) ∨
              p₁ + p₂ + p₃ = 0 ∨ p₁ + p₂ + p₃ = -2 * (m : ℤ)) :=
            fun h ↦ h.elim (fun h1 ↦ hp (Or.inl h1)) fun h ↦ h.elim
              (fun h2 ↦ hp (Or.inr (Or.inl h2))) fun h ↦ h.elim
              (fun h3 ↦ hp (Or.inr (Or.inr (Or.inl h3)))) fun h ↦ h.elim
              (fun h4 ↦ hp (Or.inr (Or.inr (Or.inr h4)))) fun h ↦ h.elim h0 h2m
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), sub_zero, zero_add]
          have hD_ne : lam - (((m : ℤ) + p₁ + p₂ + p₃ : ℝ) * Real.pi) ^ 2 ≠ 0 := by
            simpa only [Int.cast_add, Int.cast_natCast, add_assoc] using
              (denom_inv_le_invProd hlam hm_sep h0 h2m).2
          have hs_eq := dirichlet_eigenpair_sin_eq hdir ((m : ℤ) + p₁ + p₂ + p₃)
          have hs_div : s ((m : ℤ) + p₁ + p₂ + p₃) =
              (∫ x in (0 : ℝ)..1, q x * u x * Real.sin (((m : ℤ) + p₁ + p₂ + p₃ : ℝ) *
                Real.pi * x)) / (lam - (((m : ℤ) + p₁ + p₂ + p₃ : ℝ) * Real.pi) ^ 2) := by
            dsimp [s]; simp only [Int.cast_add, Int.cast_natCast]
            exact (eq_div_iff hD_ne).mpr
              (by simpa only [Int.cast_add, Int.cast_natCast, mul_comm] using hs_eq)
          rw [hs_div]
          simp only [div_eq_mul_inv, mul_inv, Int.cast_add, Int.cast_natCast]; ring
  have hA₂_has : HasSum A₂ (a2Sum q m lam * s m) := by
    simpa only [a2Sum_def] using hasSum_graph3 ha2 (s m) (fun p ↦ -(p.1 + p.2))
  have hB₂_has : HasSum B₂ (b2Sum q m lam * s m) := by
    simpa only [b2Sum_def] using hasSum_graph3 hb2 (s m) (fun p ↦ -2 * (m : ℤ) - (p.1 + p.2))
  rw [hT₂_tsum, hF₃_split, (hA₂_has.summable.sub hB₂_has.summable).tsum_add hr3,
    hA₂_has.summable.tsum_sub hB₂_has.summable, hA₂_has.tsum_eq, hB₂_has.tsum_eq, ← r3Sum_def]

/-- **Repaired Yilmaz–Veliev third-order eigenvalue series expansion (`Lemma \ref{L1}`,
``)**: for `q ∈ L¹(0, 1)` and sufficiently large `m`, every `L²`-normalized `m`-th
Dirichlet eigenpair satisfies the absolutely convergent expansion with partial-sum denominators
`(λ_m - (m + m₁)² π²)`, `(λ_m - (m + m₁ + m₂)² π²)`, and `(λ_m - (m + m₁ + m₂ + m₃)² π²)`. -/
theorem lemma1_yilmaz_veliev_repaired {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair q lam u u' m →
      Summable (fun m₁ : ℤ ↦ a1Term q m lam m₁) ∧
      Summable (fun m₁ : ℤ ↦ b1Term q m lam m₁) ∧
      Summable (fun p : ℤ × ℤ ↦ a2Term q m lam p) ∧
      Summable (fun p : ℤ × ℤ ↦ b2Term q m lam p) ∧
      Summable (fun p : ℤ × ℤ × ℤ ↦ r3Term q u m lam p) ∧
      lam = ((m : ℝ) * Real.pi) ^ 2 + cosCoeff q 0 - cosCoeff q (2 * m) +
        a1Sum q m lam - b1Sum q m lam + a2Sum q m lam - b2Sum q m lam +
        r3Sum q u m lam / (∫ x in (0 : ℝ)..1, u x * Real.sin ((m : ℝ) * Real.pi * x)) := by
  obtain ⟨m₁_asymp, _, _, _, hm₁_sep, hasymp⟩ := dirichlet_eigenpair_asymptotics hq
  refine ⟨max 2 m₁_asymp, le_trans (by norm_num) (le_max_left _ _), fun {m lam u u'} hmm hn ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left 2 m₁_asymp).trans hmm
  have hm1 : 1 ≤ m := by omega
  have hm_asymp : m₁_asymp ≤ m := (le_max_right 2 m₁_asymp).trans hmm
  obtain ⟨hlam, _, hf5, _, _, hsm_ne, _, _, _⟩ := hasymp hm_asymp hn
  have hm_sep : 2 * (3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1) ≤ (m : ℝ) * Real.pi ^ 2 :=
    hm₁_sep.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_asymp) (sq_nonneg _))
  set M := ∫ x in Ioo (0 : ℝ) 1, |q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hdir : IsDirichletEigenpair q lam u u' :=
    ((isNormalizedDirichletEigenpair_iff _ _ _ _ _).mp hn).1
  obtain ⟨ha1_sum, hb1_sum⟩ := summable_a1_b1 hq hm2 hlam hm_sep
  obtain ⟨ha2_sum, hb2_sum⟩ := summable_a2_b2 hq hm2 hlam hm_sep
  have hinv := summable_invProd_of_ge hm2
  have hinv2 : Summable (fun k : ℤ × ℤ ↦ invProd m k.1 * invProd m k.2) :=
    Summable.mul_of_nonneg hinv hinv (invProd_nonneg m) (invProd_nonneg m)
  have hinv3 : Summable (fun k : ℤ × ℤ × ℤ ↦ invProd m k.1 * invProd m k.2.1 * invProd m k.2.2) :=
    (Summable.mul_of_nonneg hinv hinv2 (invProd_nonneg m) fun k ↦
      mul_nonneg (invProd_nonneg _ _) (invProd_nonneg _ _)).congr fun k ↦ (mul_assoc _ _ _).symm
  have hr3_sum : Summable (fun p : ℤ × ℤ × ℤ ↦ r3Term q u m lam p) :=
    equivTripleDiff.symm.summable_iff.mp <| Summable.of_norm_bounded
      (hinv3.mul_left (32 * M ^ 4 / Real.pi ^ 6)) fun k ↦ by
        rw [Real.norm_eq_abs, Function.comp_apply]; exact r3Term_equiv_bound hq hlam hm_sep hf5 k
  refine ⟨ha1_sum, hb1_sum, ha2_sum, hb2_sum, hr3_sum, ?_⟩
  obtain ⟨_, h1⟩ := step1_series_split hm1 hdir
  obtain ⟨_, h2⟩ := step2_expand hq hm2 hdir hlam hm_sep ha1_sum hb1_sum
  have h3 := step3_expand hq hm2 hdir hlam hm_sep ha2_sum hb2_sum hr3_sum
  set s : ℤ → ℝ := fun r ↦ ∫ x in (0 : ℝ)..1, u x * Real.sin ((r : ℝ) * Real.pi * x)
  have hcomb : (lam - ((m : ℝ) * Real.pi) ^ 2) * s m =
      (cosCoeff q 0 - cosCoeff q (2 * m) + a1Sum q m lam - b1Sum q m lam +
        a2Sum q m lam - b2Sum q m lam) * s m + r3Sum q u m lam := by
    change (lam - ((m : ℝ) * Real.pi) ^ 2) * s m = _ at h1; linarith [h1, h2, h3]
  have hsm_ne' : s m ≠ 0 := by simpa [s] using hsm_ne
  apply eq_of_sub_eq_zero; field_simp [hsm_ne']; linear_combination hcomb

end SeriesExpansionProof

/-! ### 3. Remainder and Eigenvalue Asymptotics (``, ``, ``) -/

section AsymptoticCorollaries

/-- **Cubic logarithmic remainder bound (``)**:
`|R₃| ≤ C (log m / m)³` for sufficiently large `m`. -/
theorem r3_asymptotic_bound {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) :
    ∃ m₀ : ℕ, ∃ C ≥ 0, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair q lam u u' m →
      |r3Sum q u m lam| ≤ C * (Real.log (m : ℝ) / (m : ℝ)) ^ 3 := by
  obtain ⟨m₁_asymp, _, _, _, hm₁_sep, hasymp⟩ := dirichlet_eigenpair_asymptotics hq
  obtain ⟨C_m10, hCm10_nn, hm10⟩ := sum_inv_mul_two_add_bound
  set M : ℝ := ∫ x in Ioo (0 : ℝ) 1, |q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  let C : ℝ := (32 * M ^ 4 / Real.pi ^ 6) * C_m10 ^ 3
  refine ⟨max 2 m₁_asymp, C, by positivity, le_max_left _ _, fun {m lam u u'} hmm hn ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left 2 m₁_asymp).trans hmm
  have hm_asymp : m₁_asymp ≤ m := (le_max_right 2 m₁_asymp).trans hmm
  obtain ⟨hlam, _, hf5, _, _, _, _, _, _⟩ := hasymp hm_asymp hn
  have hm_sep : 2 * (3 * Real.pi * M + 1) ≤ (m : ℝ) * Real.pi ^ 2 :=
    hm₁_sep.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_asymp) (sq_nonneg _))
  obtain ⟨hinv_sum_raw, hinv_le_raw⟩ := hm10 m hm2
  have hinv_sum : Summable (invProd m) := hinv_sum_raw
  have hinv_le : (∑' m₁ : ℤ, invProd m m₁) ≤ C_m10 * (Real.log (m : ℝ) / (m : ℝ)) := hinv_le_raw
  have hinv_tsum_nn : 0 ≤ ∑' m₁ : ℤ, invProd m m₁ := tsum_nonneg (invProd_nonneg m)
  have hinv_prod2 : Summable (fun k : ℤ × ℤ ↦ invProd m k.1 * invProd m k.2) :=
    Summable.mul_of_nonneg hinv_sum hinv_sum (invProd_nonneg m) (invProd_nonneg m)
  have hinv_prod3 : Summable (fun k : ℤ × ℤ × ℤ ↦
      invProd m k.1 * invProd m k.2.1 * invProd m k.2.2) :=
    (Summable.mul_of_nonneg hinv_sum hinv_prod2 (invProd_nonneg m) fun k ↦
      mul_nonneg (invProd_nonneg _ _) (invProd_nonneg _ _)).congr fun k ↦ (mul_assoc _ _ _).symm
  have hcomp_sum : Summable (fun k : ℤ × ℤ × ℤ ↦
      |r3Term q u m lam (equivTripleDiff.symm k)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (r3Term_equiv_bound hq hlam hm_sep hf5) (hinv_prod3.mul_left _)
  have hr3_abs_sum : Summable (fun p : ℤ × ℤ × ℤ ↦ ‖r3Term q u m lam p‖) :=
    equivTripleDiff.symm.summable_iff.mp (hcomp_sum.congr fun k ↦ by
      simp only [Function.comp_apply, Real.norm_eq_abs])
  have hprod3_eq : ∑' k : ℤ × ℤ × ℤ, invProd m k.1 * invProd m k.2.1 * invProd m k.2.2 =
      (∑' m₁ : ℤ, invProd m m₁) ^ 3 := by
    have h2 : ∑' k : ℤ × ℤ, invProd m k.1 * invProd m k.2 = (∑' m₁ : ℤ, invProd m m₁) ^ 2 := by
      rw [tsum_prod_mul hinv_sum hinv_sum (invProd_nonneg m) (invProd_nonneg m), sq]
    have h3 : ∑' k : ℤ × ℤ × ℤ, invProd m k.1 * (invProd m k.2.1 * invProd m k.2.2) =
        (∑' m₁ : ℤ, invProd m m₁) * (∑' k : ℤ × ℤ, invProd m k.1 * invProd m k.2) :=
      tsum_prod_mul hinv_sum hinv_prod2 (invProd_nonneg m) fun k ↦
        mul_nonneg (invProd_nonneg _ _) (invProd_nonneg _ _)
    rw [tsum_congr fun k : ℤ × ℤ × ℤ ↦
      mul_assoc (invProd m k.1) (invProd m k.2.1) (invProd m k.2.2), h3, h2]; ring
  calc |r3Sum q u m lam|
      = ‖∑' p : ℤ × ℤ × ℤ, r3Term q u m lam p‖ := by rw [r3Sum_def, Real.norm_eq_abs]
    _ ≤ ∑' p : ℤ × ℤ × ℤ, |r3Term q u m lam p| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hr3_abs_sum
    _ = ∑' k : ℤ × ℤ × ℤ, |r3Term q u m lam (equivTripleDiff.symm k)| :=
        (equivTripleDiff.symm.tsum_eq (fun p ↦ |r3Term q u m lam p|)).symm
    _ ≤ ∑' k : ℤ × ℤ × ℤ, (32 * M ^ 4 / Real.pi ^ 6) *
          (invProd m k.1 * invProd m k.2.1 * invProd m k.2.2) :=
        hcomp_sum.tsum_le_tsum (r3Term_equiv_bound hq hlam hm_sep hf5) (hinv_prod3.mul_left _)
    _ = (32 * M ^ 4 / Real.pi ^ 6) * (∑' m₁ : ℤ, invProd m m₁) ^ 3 := by
        rw [tsum_mul_left, hprod3_eq]
    _ ≤ (32 * M ^ 4 / Real.pi ^ 6) * (C_m10 * (Real.log (m : ℝ) / (m : ℝ))) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hinv_tsum_nn hinv_le 3) (by positivity)
    _ = C * (Real.log (m : ℝ) / (m : ℝ)) ^ 3 := by dsimp [C]; ring

/-- **First-order eigenvalue asymptotic (``)**:
`|λ_m - ((m π)² + c₀ - c_{2m})| ≤ C (log m / m)` for sufficiently large `m`. -/
theorem eigval_first_order_asymptotic {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) :
    ∃ m₀ : ℕ, ∃ C ≥ 0, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair q lam u u' m →
      |lam - (((m : ℝ) * Real.pi) ^ 2 + cosCoeff q 0 - cosCoeff q (2 * m))| ≤
        C * (Real.log (m : ℝ) / (m : ℝ)) := by
  obtain ⟨m₁_asymp, _, _, _, hm₁_sep, hasymp⟩ := dirichlet_eigenpair_asymptotics hq
  obtain ⟨C_m10, hCm10_nn, hm10⟩ := sum_inv_mul_two_add_bound
  set M : ℝ := ∫ x in Ioo (0 : ℝ) 1, |q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  let C : ℝ := (16 * M ^ 2 / Real.pi ^ 2) * C_m10
  refine ⟨max 2 m₁_asymp, C, by positivity, le_max_left _ _, fun {m lam u u'} hmm hn ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left 2 m₁_asymp).trans hmm
  have hm1 : 1 ≤ m := by omega
  have hm_asymp : m₁_asymp ≤ m := (le_max_right 2 m₁_asymp).trans hmm
  obtain ⟨hlam, _, hf5, _, _, _, hsm_half, _, _⟩ := hasymp hm_asymp hn
  have hm_sep : 2 * (3 * Real.pi * M + 1) ≤ (m : ℝ) * Real.pi ^ 2 :=
    hm₁_sep.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_asymp) (sq_nonneg _))
  obtain ⟨hinv_sum_raw, hinv_le_raw⟩ := hm10 m hm2
  have hinv_sum : Summable (invProd m) := hinv_sum_raw
  have hinv_le : (∑' m₁ : ℤ, invProd m m₁) ≤ C_m10 * (Real.log (m : ℝ) / (m : ℝ)) := hinv_le_raw
  have hdir : IsDirichletEigenpair q lam u u' :=
    ((isNormalizedDirichletEigenpair_iff _ _ _ _ _).mp hn).1
  obtain ⟨_, hstep1⟩ := step1_series_split hm1 hdir
  let s : ℤ → ℝ := fun r ↦ ∫ x in (0 : ℝ)..1, u x * Real.sin ((r : ℝ) * Real.pi * x)
  let T₁ : ℤ → ℝ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
    else cosCoeff q m₁ * s ((m : ℤ) + m₁)
  have hT₁_le : ∀ m₁ : ℤ, |T₁ m₁| ≤ (8 * M ^ 2 / Real.pi ^ 2) * invProd m m₁ := fun m₁ ↦ by
    dsimp [T₁]; split_ifs with hb
    · rw [abs_zero]; exact mul_nonneg (by positivity) (invProd_nonneg _ _)
    · push Not at hb
      have hd := denom_inv_le_invProd hlam hm_sep hb.1 hb.2
      have hsin_eq := dirichlet_eigenpair_sin_eq hdir ((m : ℤ) + m₁)
      have hs_val : s ((m : ℤ) + m₁) =
          (∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((((m : ℤ) + m₁ : ℤ) : ℝ) * Real.pi * x)) /
            (lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2) :=
        (eq_div_iff hd.2).mpr (by
          simpa only [s, Int.cast_add, Int.cast_natCast, mul_comm] using hsin_eq)
      rw [hs_val, mul_div_assoc', abs_div, abs_mul, div_eq_mul_inv]
      have hnum : |cosCoeff q m₁| *
          |∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((((m : ℤ) + m₁ : ℤ) : ℝ) * Real.pi * x)| ≤
          4 * M ^ 2 :=
        (mul_le_mul (abs_cosCoeff_le hq m₁) (hf5 ((m : ℤ) + m₁)) (abs_nonneg _)
          hM_nn).trans_eq (by ring)
      exact (mul_le_mul hnum hd.1 (inv_nonneg.mpr (abs_nonneg _)) (by positivity)).trans_eq
        (by ring)
  have hT₁_abs_sum : Summable (fun m₁ : ℤ ↦ ‖T₁ m₁‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m₁ ↦ by simpa [Real.norm_eq_abs] using hT₁_le m₁) (hinv_sum.mul_left _)
  have hmul_le : |(lam - (((m : ℝ) * Real.pi) ^ 2 + cosCoeff q 0 - cosCoeff q (2 * m))) * s m| ≤
      (8 * M ^ 2 / Real.pi ^ 2) * (C_m10 * (Real.log (m : ℝ) / (m : ℝ))) := by
    have heq : (lam - (((m : ℝ) * Real.pi) ^ 2 + cosCoeff q 0 - cosCoeff q (2 * m))) * s m =
        ∑' m₁ : ℤ, T₁ m₁ := by linarith [hstep1]
    rw [heq, ← Real.norm_eq_abs]
    calc ‖∑' m₁ : ℤ, T₁ m₁‖
        ≤ ∑' m₁ : ℤ, ‖T₁ m₁‖ := norm_tsum_le_tsum_norm hT₁_abs_sum
      _ ≤ ∑' m₁ : ℤ, (8 * M ^ 2 / Real.pi ^ 2) * invProd m m₁ :=
          hT₁_abs_sum.tsum_le_tsum (fun m₁ ↦ by simpa [Real.norm_eq_abs] using hT₁_le m₁)
            (hinv_sum.mul_left _)
      _ = (8 * M ^ 2 / Real.pi ^ 2) * ∑' m₁ : ℤ, invProd m m₁ := tsum_mul_left
      _ ≤ (8 * M ^ 2 / Real.pi ^ 2) * (C_m10 * (Real.log (m : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
  rw [abs_mul] at hmul_le
  have hhalf : (1 / 2 : ℝ) * |lam - (((m : ℝ) * Real.pi) ^ 2 + cosCoeff q 0 -
      cosCoeff q (2 * m))| ≤ |lam - (((m : ℝ) * Real.pi) ^ 2 + cosCoeff q 0 -
      cosCoeff q (2 * m))| * |s m| := by
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by simpa [s] using hsm_half) (abs_nonneg _)
  have hlin : (1 / 2 : ℝ) * |lam - (((m : ℝ) * Real.pi) ^ 2 + cosCoeff q 0 -
      cosCoeff q (2 * m))| ≤
      (1 / 2 : ℝ) * (C * (Real.log (m : ℝ) / (m : ℝ))) :=
    (hhalf.trans hmul_le).trans_eq (by dsimp [C]; ring)
  linarith

private lemma tendsto_log_div_nat_atTop :
    Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 / ε) ^ 2)
  refine ⟨max 1 N, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 N).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hlog_sq : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
    have hpow := Real.log_pow (Real.sqrt (m : ℝ)) 2
    rw [Real.sq_sqrt hm_pos.le] at hpow; simpa using hpow
  have hlog_ub : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hsq_pos, hlog_sq]
  have hdiv_ub : Real.log (m : ℝ) / (m : ℝ) ≤ 2 / Real.sqrt (m : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hsq_pos]
    calc Real.log (m : ℝ) * Real.sqrt (m : ℝ) ≤ (2 * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_ub hsq_pos.le
      _ = 2 * (m : ℝ) := by rw [mul_assoc, ← sq, Real.sq_sqrt hm_pos.le]
  have hsqrt_gt : 2 / ε < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / ε)]
    exact Real.sqrt_lt_sqrt (by positivity)
      (hN.trans_le (by exact_mod_cast (le_max_right 1 N).trans hm))
  have h2_lt : 2 / Real.sqrt (m : ℝ) < ε :=
    (div_lt_iff₀ hsq_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hsqrt_gt])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg
    (by exact_mod_cast hm1)) hm_pos.le)]
  exact hdiv_ub.trans_lt h2_lt

/-- **Leading eigenvalue asymptotic (``)**: when `c₀ = 0`, any sequence of
normalized `m`-th Dirichlet eigenvalues satisfies `λ_m - (m π)² → 0` as `m → ∞`. -/
theorem tendsto_eigval_sub_pi_sq {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hc0 : cosCoeff q 0 = 0) {lamSeq : ℕ → ℝ} {uSeq u'Seq : ℕ → ℝ → ℝ}
    (hseq : ∀ m : ℕ, 1 ≤ m →
      IsNormalizedDirichletEigenpair q (lamSeq m) (uSeq m) (u'Seq m) m) :
    Filter.Tendsto (fun m : ℕ ↦ lamSeq m - ((m : ℝ) * Real.pi) ^ 2) Filter.atTop (𝓝 0) := by
  obtain ⟨m₀, C, _, _, hasymp⟩ := eigval_first_order_asymptotic hq
  have hc2m : Tendsto (fun m : ℕ ↦ |cosCoeff q (2 * m)|) atTop (𝓝 0) := by
    have hrl := ((tendsto_integral_mul_cos_pi_atTop hq).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩ :
        Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop)).abs
    rw [abs_zero] at hrl
    refine hrl.congr fun m ↦ ?_
    simp only [Function.comp_def, cosCoeff_def]; push_cast; rfl
  have hlog : Tendsto (fun m : ℕ ↦ C * (Real.log (m : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_log_div_nat_atTop.const_mul C
  have hsum_lim : Tendsto (fun m : ℕ ↦ |cosCoeff q (2 * m)| +
      C * (Real.log (m : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero] using hc2m.add hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using hsum_lim.neg) hsum_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop m₀] with m hmm
    have hbd := hasymp hmm (hseq m (by omega))
    rw [hc0, add_zero] at hbd
    linarith [(abs_le.mp hbd).1, le_abs_self (cosCoeff q (2 * m))]
  · filter_upwards [eventually_ge_atTop m₀] with m hmm
    have hbd := hasymp hmm (hseq m (by omega))
    rw [hc0, add_zero] at hbd
    linarith [(abs_le.mp hbd).2, neg_abs_le (cosCoeff q (2 * m))]

end AsymptoticCorollaries

/-! ### 4. Counterexample to Literal Printed `(e7)` (`makale.tex:226`) -/

section Counterexample

private lemma isNormalizedDirichletEigenpair_congr_ae {q₁ q₂ : ℝ → ℝ}
    (hq : q₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] q₂)
    (hq₂ : IntegrableOn q₂ (Ioo (0 : ℝ) 1) volume) {lam : ℝ} {u u' : ℝ → ℝ} {m : ℕ}
    (h : IsNormalizedDirichletEigenpair q₁ lam u u' m) :
    IsNormalizedDirichletEigenpair q₂ lam u u' m := by
  rw [isNormalizedDirichletEigenpair_iff, isDirichletEigenpair_iff] at h ⊢
  obtain ⟨⟨hsol, hu0, hu1, hu'0⟩, hL2, hm1, hroots⟩ := h
  refine ⟨⟨⟨hsol.1, hsol.2.1, hq₂, hsol.2.2.2.1, fun t ht ↦ ?_⟩, hu0, hu1, hu'0⟩,
    hL2, hm1, hroots⟩
  rw [hsol.2.2.2.2 t ht]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : q₁ =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] q₂ := by rwa [← restrict_Ioo_eq_restrict_Ioc]
  rw [uIoc_of_le ht.1]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with s hs hst
  rw [hs ⟨hst.1, hst.2.trans ht.2⟩]

private lemma integral_cos_int_pi_unit (r : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos ((r : ℝ) * Real.pi * x) = if r = 0 then 1 else 0 := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    have hr_ne : (r : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hr) Real.pi_ne_zero
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.sin ((r : ℝ) * Real.pi * t) / ((r : ℝ) * Real.pi))
          (Real.cos ((r : ℝ) * Real.pi * x)) x := fun x _ ↦
      (((Real.hasDerivAt_sin ((r : ℝ) * Real.pi * x)).comp x
        ((hasDerivAt_id x).const_mul ((r : ℝ) * Real.pi))).div_const
        ((r : ℝ) * Real.pi)).congr_deriv (by field_simp [hr_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos ((r : ℝ) * Real.pi * x)).intervalIntegrable
        0 1)]
    simp [Real.sin_int_mul_pi]

private lemma exists_w21_one_add_cos_two_pi :
    ∃ q : W21Unit, HasPeriodicJetW21 q ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, funW21 q x = 1 + Real.cos (2 * Real.pi * x) := by
  let qf : ℝ → ℝ := fun x ↦ 1 + Real.cos (2 * Real.pi * x)
  let dq : ℝ → ℝ := fun x ↦ -2 * Real.pi * Real.sin (2 * Real.pi * x)
  let ddq : ℝ → ℝ := fun x ↦ -4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x)
  have hqf_cont : Continuous qf := by fun_prop
  have hdq_cont : Continuous dq := by fun_prop
  have hddq_cont : Continuous ddq := by fun_prop
  have hd1 : deriv qf = dq := funext fun x ↦
    ((((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * Real.pi))).const_add 1).congr_deriv
      (by dsimp [dq]; ring)).deriv
  have hd2 : iteratedDeriv 2 qf = ddq := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact ((((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * Real.pi))).const_mul (-2 * Real.pi)).congr_deriv
      (by dsimp [ddq]; ring)).deriv
  have hcd : ContDiffOn ℝ 2 qf (Ioo 0 1) :=
    (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).contDiffOn
  have h0 : MemLp qf 1 (volume.restrict (Ioo (0 : ℝ) 1)) := memLp_one_iff_integrable.mpr
    (hqf_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have h1 : MemLp (deriv qf) 1 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hd1]; exact memLp_one_iff_integrable.mpr
      (hdq_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have h2 : MemLp (iteratedDeriv 2 qf) 1 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hd2]; exact memLp_one_iff_integrable.mpr
      (hddq_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  obtain ⟨q, hq0, hq1, _⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hcd h0 h1 h2
  let qC : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ qf t.1, hqf_cont.comp continuous_subtype_val⟩
  let dqC : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ dq t.1, hdq_cont.comp continuous_subtype_val⟩
  have hrep : repW21 q = qC := by
    rw [repW21_def]
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ qC).2 ?_
    rw [TauCeti.Wkp.value_lowerOrder_one]
    filter_upwards [hq0, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht]; simp only [qC, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one
      (Ioo_subset_Icc_self htI)]
  have hdrep : derivRepW21 q = dqC := by
    rw [derivRepW21_def, TauCeti.Wkp.derivIntervalRepresentativeL_def]
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ dqC).2 ?_
    rw [TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hq1, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, hd1]; simp only [dqC, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one
      (Ioo_subset_Icc_self htI)]
  refine ⟨q, ?_, fun x hx ↦ ?_⟩
  · rw [hasPeriodicJetW21_iff, hrep, hdrep]
    simp [qC, dqC, qf, dq, Real.cos_two_pi, Real.sin_two_pi]
  · rw [funW21_apply, hrep, projIcc_of_mem zero_le_one hx]; rfl

private lemma cosCoeff_one_add_cos_two_pi {q : W21Unit}
    (hq : ∀ x ∈ Set.Icc (0 : ℝ) 1, funW21 q x = 1 + Real.cos (2 * Real.pi * x)) (k : ℤ) :
    cosCoeff (funW21 q) k = (if k = 0 then 1 else 0) +
      (1 / 2 : ℝ) * ((if k + 2 = 0 then 1 else 0) + (if k - 2 = 0 then 1 else 0)) := by
  rw [cosCoeff_def]
  have hcongr : (∫ x in (0 : ℝ)..1, funW21 q x * Real.cos ((k : ℝ) * Real.pi * x)) =
      ∫ x in (0 : ℝ)..1, (Real.cos ((k : ℝ) * Real.pi * x) + (1 / 2 : ℝ) *
        (Real.cos (((k + 2 : ℤ) : ℝ) * Real.pi * x) +
          Real.cos (((k - 2 : ℤ) : ℝ) * Real.pi * x))) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx; rw [hq x hx]
    have hcos_sum : 2 * Real.cos ((k : ℝ) * Real.pi * x) * Real.cos (2 * Real.pi * x) =
        Real.cos (((k + 2 : ℤ) : ℝ) * Real.pi * x) +
          Real.cos (((k - 2 : ℤ) : ℝ) * Real.pi * x) := by
      push_cast
      rw [show (k + 2 : ℝ) * Real.pi * x = (k : ℝ) * Real.pi * x + 2 * Real.pi * x by ring,
        show (k - 2 : ℝ) * Real.pi * x = (k : ℝ) * Real.pi * x - 2 * Real.pi * x by ring,
        Real.cos_add, Real.cos_sub]; ring
    linarith
  have hi0 : IntervalIntegrable (fun x ↦ Real.cos ((k : ℝ) * Real.pi * x)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi1 : IntervalIntegrable (fun x ↦ Real.cos (((k + 2 : ℤ) : ℝ) * Real.pi * x))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x ↦ Real.cos (((k - 2 : ℤ) : ℝ) * Real.pi * x))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [hcongr, intervalIntegral.integral_add hi0 ((hi1.add hi2).const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
    integral_cos_int_pi_unit k, integral_cos_int_pi_unit (k + 2),
    integral_cos_int_pi_unit (k - 2)]

private lemma cosCoeff_one_add_cos_two_pi_prod_zero {q : W21Unit}
    (hq : ∀ x ∈ Set.Icc (0 : ℝ) 1, funW21 q x = 1 + Real.cos (2 * Real.pi * x))
    {p : ℤ × ℤ} (hp : p ∉ ({(2, 0), (-2, 0)} : Finset (ℤ × ℤ)))
    (hp1 : p.1 ≠ 0) (hp12 : p.1 + p.2 ≠ 0) :
    cosCoeff (funW21 q) p.1 * cosCoeff (funW21 q) p.2 * cosCoeff (funW21 q) (p.1 + p.2) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  have h0 : ∀ k : ℤ, cosCoeff (funW21 q) k ≠ 0 → k = 0 ∨ k = 2 ∨ k = -2 := fun k hk ↦ by
    by_contra hnot; push Not at hnot; apply hk; rw [cosCoeff_one_add_cos_two_pi hq k]
    simp [hnot.1, show k + 2 ≠ 0 by omega, show k - 2 ≠ 0 by omega]
  by_contra hne
  have hc1 : cosCoeff (funW21 q) p.1 ≠ 0 := fun hz ↦ hne (by simp [hz])
  have hc2 : cosCoeff (funW21 q) p.2 ≠ 0 := fun hz ↦ hne (by simp [hz])
  have hc3 : cosCoeff (funW21 q) (p.1 + p.2) ≠ 0 := fun hz ↦ hne (by simp [hz])
  rcases p with ⟨a, b⟩; dsimp only at hp1 hp12 hc1 hc2 hc3
  have ha := h0 a hc1; have hb := h0 b hc2; have hab := h0 (a + b) hc3
  have hnot20 : ¬ (a = 2 ∧ b = 0) := fun ⟨h1, h2⟩ ↦ hp.1 (Prod.ext h1 h2)
  have hnotm20 : ¬ (a = -2 ∧ b = 0) := fun ⟨h1, h2⟩ ↦ hp.2 (Prod.ext h1 h2)
  omega

private lemma cosCoeff_one_add_cos_two_pi_vals {q : W21Unit}
    (hq : ∀ x ∈ Set.Icc (0 : ℝ) 1, funW21 q x = 1 + Real.cos (2 * Real.pi * x)) :
    cosCoeff (funW21 q) 0 = 1 ∧ cosCoeff (funW21 q) 2 = 1 / 2 ∧
      cosCoeff (funW21 q) (-2) = 1 / 2 :=
  ⟨by rw [cosCoeff_one_add_cos_two_pi hq 0]; norm_num,
   by rw [cosCoeff_one_add_cos_two_pi hq 2]; norm_num,
   by rw [cosCoeff_one_add_cos_two_pi hq (-2)]; norm_num⟩

private lemma a2Sum_one_add_cos_two_pi {q : W21Unit}
    (hq : ∀ x ∈ Set.Icc (0 : ℝ) 1, funW21 q x = 1 + Real.cos (2 * Real.pi * x))
    {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    a2Sum (funW21 q) m lam =
      (1 / 4 : ℝ) / (lam - (((m : ℝ) + 2) * Real.pi) ^ 2) ^ 2 +
        (1 / 4 : ℝ) / (lam - (((m : ℝ) - 2) * Real.pi) ^ 2) ^ 2 := by
  have hsupp : ∀ p : ℤ × ℤ, p ∉ ({(2, 0), (-2, 0)} : Finset (ℤ × ℤ)) →
      a2Term (funW21 q) m lam p = 0 := fun p hp ↦ by
    rw [a2Term_apply]; split_ifs with hg
    · rfl
    · push Not at hg; rw [cosCoeff_one_add_cos_two_pi_prod_zero hq hp hg.1 hg.2.2.1, zero_div]
  rw [a2Sum_def, tsum_eq_sum hsupp, Finset.sum_pair (by decide : ((2 : ℤ), (0 : ℤ)) ≠ (-2, 0)),
    a2Term_apply, ite_eq_right_iff.mpr (by omega), a2Term_apply, ite_eq_right_iff.mpr (by omega)]
  obtain ⟨hc0, hc2, hcm2⟩ := cosCoeff_one_add_cos_two_pi_vals hq
  simp only [add_zero, hc0, hc2, hcm2]; push_cast; ring

private lemma a2LiteralSum_one_add_cos_two_pi {q : W21Unit}
    (hq : ∀ x ∈ Set.Icc (0 : ℝ) 1, funW21 q x = 1 + Real.cos (2 * Real.pi * x))
    {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    a2LiteralSum (funW21 q) m lam =
      (1 / 4 : ℝ) / ((lam - (((m : ℝ) + 2) * Real.pi) ^ 2) *
          (lam - ((m : ℝ) * Real.pi) ^ 2)) +
        (1 / 4 : ℝ) / ((lam - (((m : ℝ) - 2) * Real.pi) ^ 2) *
          (lam - ((m : ℝ) * Real.pi) ^ 2)) := by
  have hsupp : ∀ p : ℤ × ℤ, p ∉ ({(2, 0), (-2, 0)} : Finset (ℤ × ℤ)) →
      a2LiteralTerm (funW21 q) m lam p = 0 := fun p hp ↦ by
    rw [a2LiteralTerm_apply]; split_ifs with hg
    · rfl
    · push Not at hg; rw [cosCoeff_one_add_cos_two_pi_prod_zero hq hp hg.1 hg.2.2.1, zero_div]
  rw [a2LiteralSum_def, tsum_eq_sum hsupp,
    Finset.sum_pair (by decide : ((2 : ℤ), (0 : ℤ)) ≠ (-2, 0)),
    a2LiteralTerm_apply, ite_eq_right_iff.mpr (by omega),
    a2LiteralTerm_apply, ite_eq_right_iff.mpr (by omega)]
  obtain ⟨hc0, hc2, hcm2⟩ := cosCoeff_one_add_cos_two_pi_vals hq
  simp only [add_zero, hc0, hc2, hcm2]; push_cast; ring

private lemma literal_diff_alg {mR lam δ A B : ℝ} (hm : mR ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hδ : δ ≠ 0) (hAp : lam - ((mR + 2) * Real.pi) ^ 2 = mR * A)
    (hBp : lam - ((mR - 2) * Real.pi) ^ 2 = mR * B)
    (hδp : lam - (mR * Real.pi) ^ 2 = δ) :
    mR ^ 2 * (((1 / 4 : ℝ) / ((lam - ((mR + 2) * Real.pi) ^ 2) *
          (lam - (mR * Real.pi) ^ 2)) +
        (1 / 4 : ℝ) / ((lam - ((mR - 2) * Real.pi) ^ 2) *
          (lam - (mR * Real.pi) ^ 2))) -
      ((1 / 4 : ℝ) / (lam - ((mR + 2) * Real.pi) ^ 2) ^ 2 +
        (1 / 4 : ℝ) / (lam - ((mR - 2) * Real.pi) ^ 2) ^ 2)) =
      (2 * δ - 8 * Real.pi ^ 2) / (4 * δ * A * B) -
        ((1 / 4 : ℝ) / A ^ 2 + (1 / 4 : ℝ) / B ^ 2) := by
  have hAB : mR * (A + B) = 2 * δ - 8 * Real.pi ^ 2 := by
    linarith [hAp, hBp, hδp, show (lam - ((mR + 2) * Real.pi) ^ 2) +
      (lam - ((mR - 2) * Real.pi) ^ 2) = 2 * (lam - (mR * Real.pi) ^ 2) - 8 * Real.pi ^ 2 by ring]
  rw [hAp, hBp, hδp, ← hAB]; field_simp [hm, hA, hB, hδ]; ring

/-- **Counterexample to literal printed `(e7)` (`makale.tex:226`)**:
for the periodic `W^{2,1}(0, 1)` potential `q(x) = 1 + cos(2 π x)`, the literal `(e7)` sum
differs from the repaired third-order sum `a₂(λ_m)` by `~ (4 π² - 2) / (32 π⁴) m⁻²`, and the
literal `(e7)` series expansion fails for infinitely many normalized Dirichlet eigenpairs. -/
theorem lemma1_literal_e7_counterexample :
    ∃ q : W21Unit, HasPeriodicJetW21 q ∧
      Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 *
        (a2LiteralSum (funW21 q) m
            (SturmLiouville.eigval zero_lt_one 0 0 (toIntervalL2W21 q) (m - 1)) -
          a2Sum (funW21 q) m
            (SturmLiouville.eigval zero_lt_one 0 0 (toIntervalL2W21 q) (m - 1))))
        Filter.atTop (𝓝 ((4 * Real.pi ^ 2 - 2) / (32 * Real.pi ^ 4))) ∧
      (∀ᶠ m : ℕ in Filter.atTop,
        a2LiteralSum (funW21 q) m
            (SturmLiouville.eigval zero_lt_one 0 0 (toIntervalL2W21 q) (m - 1)) ≠
          a2Sum (funW21 q) m
            (SturmLiouville.eigval zero_lt_one 0 0 (toIntervalL2W21 q) (m - 1))) ∧
      ¬ (∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (lam : ℝ) (u u' : ℝ → ℝ),
        IsNormalizedDirichletEigenpair (funW21 q) lam u u' m →
        lam = ((m : ℝ) * Real.pi) ^ 2 + cosCoeff (funW21 q) 0 - cosCoeff (funW21 q) (2 * m) +
          a1Sum (funW21 q) m lam - b1Sum (funW21 q) m lam +
          a2LiteralSum (funW21 q) m lam - b2Sum (funW21 q) m lam +
          r3Sum (funW21 q) u m lam /
            (∫ x in (0 : ℝ)..1, u x * Real.sin ((m : ℝ) * Real.pi * x))) := by
  obtain ⟨q, hper, hq_eq⟩ := exists_w21_one_add_cos_two_pi
  refine ⟨q, hper, ?_⟩
  let lamSeq : ℕ → ℝ := fun m ↦
    SturmLiouville.eigval zero_lt_one 0 0 (toIntervalL2W21 q) (m - 1)
  have heig_mem : ∀ m : ℕ, 1 ≤ m → ∃ u u' : ℝ → ℝ,
      IsNormalizedDirichletEigenpair (funW21 q) (lamSeq m) u u' m := fun m hm ↦ by
    have h0 := eigval_isNormalizedDirichletEigenpair (toIntervalL2W21 q) (m - 1)
    rw [Nat.sub_add_cancel hm] at h0
    exact ⟨_, _, isNormalizedDirichletEigenpair_congr_ae (toIntervalL2W21_ae q)
      (integrableOn_funW21 q) h0⟩
  let δ : ℕ → ℝ := fun m ↦ lamSeq m - ((m : ℝ) * Real.pi) ^ 2
  have hδ_lim : Tendsto δ atTop (𝓝 1) := by
    obtain ⟨m₀, C, _, _, hasymp⟩ := eigval_first_order_asymptotic (integrableOn_funW21 q)
    have hc0 := (cosCoeff_one_add_cos_two_pi_vals hq_eq).1
    have hlog : Tendsto (fun m : ℕ ↦ C * (Real.log (m : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_log_div_nat_atTop.const_mul C
    have hbd_ev : ∀ᶠ m : ℕ in atTop, |δ m - 1| ≤ C * (Real.log (m : ℝ) / (m : ℝ)) := by
      filter_upwards [eventually_ge_atTop (max 2 m₀)] with m hmm
      obtain ⟨u, u', hu⟩ := heig_mem m (by omega)
      have hbd := hasymp ((le_max_right 2 m₀).trans hmm) hu
      have hm2 : 2 ≤ m := (le_max_left 2 m₀).trans hmm
      have hc2m : cosCoeff (funW21 q) (2 * m) = 0 := by
        rw [cosCoeff_one_add_cos_two_pi hq_eq (2 * m)]
        simp [show (2 * m : ℤ) ≠ 0 by omega, show (2 * m : ℤ) + 2 ≠ 0 by omega,
          show (2 * m : ℤ) - 2 ≠ 0 by omega]
      rw [hc0, hc2m, sub_zero] at hbd
      simpa [δ, sub_sub] using hbd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hlog) (by simpa using tendsto_const_nhds.add hlog)
      (hbd_ev.mono fun m hm ↦ by linarith [(abs_le.mp hm).1])
      (hbd_ev.mono fun m hm ↦ by linarith [(abs_le.mp hm).2])
  let A : ℕ → ℝ := fun m ↦ (lamSeq m - (((m : ℝ) + 2) * Real.pi) ^ 2) / (m : ℝ)
  let B : ℕ → ℝ := fun m ↦ (lamSeq m - (((m : ℝ) - 2) * Real.pi) ^ 2) / (m : ℝ)
  have hinv_nat : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hA0 : Tendsto (fun m : ℕ ↦ -4 * Real.pi ^ 2 + (δ m - 4 * Real.pi ^ 2) * (m : ℝ)⁻¹)
      atTop (𝓝 (-4 * Real.pi ^ 2)) := by
    simpa using tendsto_const_nhds.add ((hδ_lim.sub tendsto_const_nhds).mul hinv_nat)
  have hA_lim : Tendsto A atTop (𝓝 (-4 * Real.pi ^ 2)) := hA0.congr' <|
    (eventually_ge_atTop 1).mono fun m hm ↦ by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [A, δ]; field_simp [hm_ne]; ring
  have hB0 : Tendsto (fun m : ℕ ↦ 4 * Real.pi ^ 2 + (δ m - 4 * Real.pi ^ 2) * (m : ℝ)⁻¹)
      atTop (𝓝 (4 * Real.pi ^ 2)) := by
    simpa using tendsto_const_nhds.add ((hδ_lim.sub tendsto_const_nhds).mul hinv_nat)
  have hB_lim : Tendsto B atTop (𝓝 (4 * Real.pi ^ 2)) := hB0.congr' <|
    (eventually_ge_atTop 1).mono fun m hm ↦ by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [B, δ]; field_simp [hm_ne]; ring
  have hpi2_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hdiff_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 *
      (a2LiteralSum (funW21 q) m (lamSeq m) - a2Sum (funW21 q) m (lamSeq m)))
      atTop (𝓝 ((4 * Real.pi ^ 2 - 2) / (32 * Real.pi ^ 4))) := by
    have hlit_lim : Tendsto (fun m : ℕ ↦ (2 * δ m - 8 * Real.pi ^ 2) / (4 * δ m * A m * B m))
        atTop (𝓝 ((2 * 1 - 8 * Real.pi ^ 2) /
          (4 * 1 * (-4 * Real.pi ^ 2) * (4 * Real.pi ^ 2)))) :=
      ((hδ_lim.const_mul 2).sub tendsto_const_nhds).div
        (((hδ_lim.const_mul 4).mul hA_lim).mul hB_lim) (by simp [hpi2_ne])
    have ha2_lim : Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) / (A m) ^ 2 + (1 / 4 : ℝ) / (B m) ^ 2)
        atTop (𝓝 ((1 / 4 : ℝ) / (-4 * Real.pi ^ 2) ^ 2 +
          (1 / 4 : ℝ) / (4 * Real.pi ^ 2) ^ 2)) :=
      (tendsto_const_nhds.div (hA_lim.pow 2) (by simp [hpi2_ne])).add
        (tendsto_const_nhds.div (hB_lim.pow 2) (by simp [hpi2_ne]))
    have hsub := hlit_lim.sub ha2_lim
    rw [show (2 * 1 - 8 * Real.pi ^ 2) / (4 * 1 * (-4 * Real.pi ^ 2) * (4 * Real.pi ^ 2)) -
        ((1 / 4 : ℝ) / (-4 * Real.pi ^ 2) ^ 2 + (1 / 4 : ℝ) / (4 * Real.pi ^ 2) ^ 2) =
        (4 * Real.pi ^ 2 - 2) / (32 * Real.pi ^ 4) by
      field_simp [Real.pi_ne_zero]; ring] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      hA_lim.eventually_ne (show -4 * Real.pi ^ 2 ≠ 0 by simp [Real.pi_ne_zero]),
      hB_lim.eventually_ne (show 4 * Real.pi ^ 2 ≠ 0 by simp [Real.pi_ne_zero]),
      hδ_lim.eventually_ne one_ne_zero] with m hm hAm hBm hδm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [a2Sum_one_add_cos_two_pi hq_eq hm, a2LiteralSum_one_add_cos_two_pi hq_eq hm]
    exact (literal_diff_alg hm_ne hAm hBm hδm
      (by dsimp [A]; field_simp [hm_ne]) (by dsimp [B]; field_simp [hm_ne]) rfl).symm
  have hlim_pos : 0 < (4 * Real.pi ^ 2 - 2) / (32 * Real.pi ^ 4) :=
    div_pos (by nlinarith [Real.two_le_pi]) (by positivity)
  have hev_ne : ∀ᶠ m : ℕ in atTop,
      a2LiteralSum (funW21 q) m (lamSeq m) ≠ a2Sum (funW21 q) m (lamSeq m) := by
    filter_upwards [hdiff_lim.eventually (lt_mem_nhds hlim_pos), eventually_ge_atTop 1] with
      m hm_pos hm1 heq
    rw [heq, sub_self, mul_zero] at hm_pos; exact lt_irrefl 0 hm_pos
  refine ⟨hdiff_lim, hev_ne, ?_⟩
  rintro ⟨m₀, hlit⟩
  obtain ⟨m₁, _, hrep⟩ := lemma1_yilmaz_veliev_repaired (integrableOn_funW21 q)
  rw [eventually_atTop] at hev_ne; obtain ⟨m₂, hm₂⟩ := hev_ne
  let m : ℕ := max (max m₀ m₁) (max m₂ 1)
  obtain ⟨u, u', hu⟩ := heig_mem m ((le_max_right _ _).trans (le_max_right _ _))
  have hL := hlit m ((le_max_left _ _).trans (le_max_left _ _)) (lamSeq m) u u' hu
  obtain ⟨_, _, _, _, _, hR⟩ := hrep ((le_max_right _ _).trans (le_max_left _ _)) hu
  exact hm₂ m ((le_max_left _ _).trans (le_max_right _ _)) (by linarith)

end Counterexample

end Papers.arxiv_2110_02546

end
