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

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2112_15063.JetLaurentResidue

import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.LaurentSeries.Substitution.Basic

/-!
# Radial Period Inverse and Commuting `G(H)` Matrix-Exponential Reduction

Residue evaluation of `negPowApprox` on `HStar H`, univariate compositional inverse residue
calculation proving `b_d = -pCoeff H d` for the radial normal form, and factorization of
`jetDysonSum N H 1` as `NormedSpace.exp (adJet N G_H)` where `G_H` is a polynomial in
`(H2 + HStar H) / (2π)`, proved under standard Lean axioms for §2.6 of D. Treschev,
*Isochronicity in 1 DOF* (`arXiv:2112.15063v1`).

## Main declarations

- `Papers.arxiv_2112_15063.negPowApprox_HStar_coeff_neg_one`
- `Papers.arxiv_2112_15063.diagNormalSeries`
- `Papers.arxiv_2112_15063.radial_inv_coeff_eq_neg_pCoeff`
- `Papers.arxiv_2112_15063.GPolySeries`
- `Papers.arxiv_2112_15063.jetDysonSum_one_eq_exp_G`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §2.6 (lines 576–645): period-function inversion `b_d = -pCoeff H d` and normal-form exponential
  factorization.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_15063

open Finset
open scoped PowerSeries LaurentSeries

/-! ### 1. Residue of `negPowApprox d K (toLaurent2 K (HStar H))` at `(-1, -1)` -/

private lemma single_neg_one_mul_toLaurent2_HStar_pow (K s : ℕ) (H : ℕ × ℕ → ℂ) :
    (AddMonoidAlgebra.single (-1, -1) (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
      toLaurent2 K (HStar H)) ^ s =
      ∑ β ∈ Fintype.piFinset (fun _ : Fin s ↦ (jetFinset K).filter (fun α ↦ 3 ≤ α.1 + α.2)),
        AddMonoidAlgebra.single
          ((∑ j : Fin s, ((β j).1 : ℤ)) - (s : ℤ),
           (∑ j : Fin s, ((β j).2 : ℤ)) - (s : ℤ))
          ((((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ s * ∏ j : Fin s, H (β j)) := by
  let S : Finset (ℕ × ℕ) := (jetFinset K).filter fun α ↦ 3 ≤ α.1 + α.2
  have h1 : AddMonoidAlgebra.single (-1, -1) (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
      toLaurent2 K (HStar H) =
      ∑ α ∈ S, AddMonoidAlgebra.single ((α.1 : ℤ) - 1, (α.2 : ℤ) - 1)
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * H α) := by
    rw [toLaurent2_def, Finset.mul_sum]
    have hsplit : jetFinset K =
        S ∪ (jetFinset K).filter (fun α ↦ ¬ 3 ≤ α.1 + α.2) := by
      ext α; simp only [S, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint S ((jetFinset K).filter (fun α ↦ ¬ 3 ≤ α.1 + α.2)) := by
      rw [Finset.disjoint_left]
      intro α h1 h2; simp only [S, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ α ∈ (jetFinset K).filter (fun α ↦ ¬ 3 ≤ α.1 + α.2),
        AddMonoidAlgebra.single (-1, -1) (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          AddMonoidAlgebra.single ((α.1 : ℤ), (α.2 : ℤ))
            (MvPowerSeries.coeff (toFinsupp α) (HStar H)) = 0 := by
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [Finset.mem_filter] at hα
      rw [coeff_HStar, ite_eq_right_iff.mpr fun h ↦ absurd h hα.2, AddMonoidAlgebra.single_zero,
        mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.mem_filter] at hα
    rw [coeff_HStar, ite_eq_left_iff.mpr fun h ↦ absurd hα.2 h, AddMonoidAlgebra.single_mul_single]
    congr 1
  rw [h1]
  induction s with
  | zero =>
    have hpi0 : Fintype.piFinset (fun _ : Fin 0 ↦ S) = {Fin.elim0} := by
      ext β; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun j ↦ j.elim0, fun _ j ↦ j.elim0⟩
    rw [hpi0, Finset.sum_singleton]
    simp only [pow_zero, Nat.cast_zero, sub_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
    rfl
  | succ s ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
    have hbij : (∑ α ∈ S, ∑ β ∈ Fintype.piFinset (fun _ : Fin s ↦ S),
        AddMonoidAlgebra.single
          (((α.1 : ℤ) - 1, (α.2 : ℤ) - 1) +
            ((∑ j : Fin s, ((β j).1 : ℤ)) - (s : ℤ), (∑ j : Fin s, ((β j).2 : ℤ)) - (s : ℤ)))
          ((((2 * Real.pi : ℝ) : ℂ)⁻¹ * H α) *
            ((((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ s * ∏ j : Fin s, H (β j)))) =
        ∑ γ ∈ Fintype.piFinset (fun _ : Fin (s + 1) ↦ S),
          AddMonoidAlgebra.single
            ((∑ j : Fin (s + 1), ((γ j).1 : ℤ)) - ((s + 1 : ℕ) : ℤ),
             (∑ j : Fin (s + 1), ((γ j).2 : ℤ)) - ((s + 1 : ℕ) : ℤ))
            ((((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ (s + 1) * ∏ j : Fin (s + 1), H (γ j)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ heq ↦ ?_) (fun γ hγ ↦ ?_) (fun p _ ↦ ?_)
      · rw [Finset.mem_product, Fintype.mem_piFinset] at hp
        rw [Fintype.mem_piFinset]
        exact Fin.cases hp.1 hp.2
      · have h0 : p₁.1 = p₂.1 := by simpa using congrFun heq 0
        have htail : p₁.2 = p₂.2 := by
          funext j; simpa using congrFun heq j.succ
        exact Prod.ext h0 htail
      · rw [Fintype.mem_piFinset] at hγ
        refine ⟨(γ 0, fun j ↦ γ j.succ), Finset.mem_product.mpr ⟨hγ 0, ?_⟩, ?_⟩
        · rw [Fintype.mem_piFinset]; exact fun j ↦ hγ j.succ
        · funext j; exact Fin.cases rfl (fun _ ↦ rfl) j
      · congr 1
        · ext <;> simp [Fin.sum_univ_succ] <;> ring
        · rw [pow_succ', Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring
    exact hbij

private lemma coeff_neg_one_single_neg_mul_toLaurent2_HStar_pow (d K s : ℕ) (hd : 1 ≤ d)
    (H : ℕ × ℕ → ℂ) (hK : 2 * (d + 1) ≤ K) :
    (AddMonoidAlgebra.single (-((d + 1 : ℕ) : ℤ), -((d + 1 : ℕ) : ℤ)) (1 : ℂ) *
      (AddMonoidAlgebra.single (-1, -1) (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        toLaurent2 K (HStar H)) ^ s).coeff (-1, -1) =
      if 1 ≤ s then sigmaSum H d s else 0 := by
  rw [single_neg_one_mul_toLaurent2_HStar_pow, Finset.mul_sum]
  simp_rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  let S : Finset (ℕ × ℕ) := (jetFinset K).filter fun α ↦ 3 ≤ α.1 + α.2
  by_cases hs : 1 ≤ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, sigmaSum_def]
    have hfilt : (∑ β ∈ Fintype.piFinset (fun _ : Fin s ↦ S),
        if (-((d + 1 : ℕ) : ℤ), -((d + 1 : ℕ) : ℤ)) +
            ((∑ j : Fin s, ((β j).1 : ℤ)) - (s : ℤ),
             (∑ j : Fin s, ((β j).2 : ℤ)) - (s : ℤ)) = (-1, -1) then
          (((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ s * ∏ j : Fin s, H (β j)
        else 0) =
        (((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ s *
          ∑ β ∈ (Fintype.piFinset (fun _ : Fin s ↦ S)).filter (fun β ↦
            (-((d + 1 : ℕ) : ℤ), -((d + 1 : ℕ) : ℤ)) +
              ((∑ j : Fin s, ((β j).1 : ℤ)) - (s : ℤ),
               (∑ j : Fin s, ((β j).2 : ℤ)) - (s : ℤ)) = (-1, -1)),
            ∏ j : Fin s, H (β j) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
    rw [hfilt]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext β
    rw [Finset.mem_filter, Fintype.mem_piFinset, mem_sigmaIndexSet_iff]
    constructor
    · rintro ⟨hmem, heq⟩
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only [Prod.fst_add, Prod.snd_add] at h1 h2
      refine ⟨fun j ↦ (Finset.mem_filter.mp (hmem j)).2, ?_, ?_⟩
      · exact_mod_cast (by lia : (∑ j : Fin s, ((β j).1 : ℤ)) = (d : ℤ) + (s : ℤ))
      · exact_mod_cast (by lia : (∑ j : Fin s, ((β j).2 : ℤ)) = (d : ℤ) + (s : ℤ))
    · rintro ⟨h3, h1, h2⟩
      refine ⟨fun j ↦ Finset.mem_filter.mpr ⟨mem_jetFinset_iff.mpr ?_, h3 j⟩, ?_⟩
      · have hle1 : (β j).1 ≤ ∑ i : Fin s, (β i).1 :=
          Finset.single_le_sum (f := fun i ↦ (β i).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have hle2 : (β j).2 ≤ ∑ i : Fin s, (β i).2 :=
          Finset.single_le_sum (f := fun i ↦ (β i).2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have hother : 3 * (s - 1) ≤
            ∑ i ∈ Finset.univ.erase j, ((β i).1 + (β i).2) := by
          calc
            3 * (s - 1) = ∑ _i ∈ Finset.univ.erase j, 3 := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ j), mul_comm]
            _ ≤ ∑ i ∈ Finset.univ.erase j, ((β i).1 + (β i).2) :=
              Finset.sum_le_sum fun i _ ↦ h3 i
        have htot : ((β j).1 + (β j).2) +
            ∑ i ∈ Finset.univ.erase j, ((β i).1 + (β i).2) = 2 * d + 2 * s := by
          rw [Finset.add_sum_erase Finset.univ (fun i ↦ (β i).1 + (β i).2) (Finset.mem_univ j),
            Finset.sum_add_distrib, h1, h2]
          ring
        omega
      · ext <;> dsimp
        · have h1' : (∑ j : Fin s, ((β j).1 : ℤ)) = (d : ℤ) + (s : ℤ) := by exact_mod_cast h1
          lia
        · have h2' : (∑ j : Fin s, ((β j).2 : ℤ)) = (d : ℤ) + (s : ℤ) := by exact_mod_cast h2
          lia
  · have hs0 : s = 0 := by lia
    subst hs0
    simp only [Nat.not_le_of_lt zero_lt_one, ↓reduceIte, Fin.sum_univ_zero, zero_sub,
      Nat.cast_zero]
    refine Finset.sum_eq_zero fun β _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    exfalso
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_add] at h1
    lia

/-- Exact evaluation of `(negPowApprox d K (toLaurent2 K (HStar H))).coeff (-1, -1)` as
`-(d + 1) * pCoeff H d` for `d ≥ 1` and `2 * (d + 1) ≤ K`. -/
theorem negPowApprox_HStar_coeff_neg_one (d K : ℕ) (hd : 1 ≤ d) (H : ℕ × ℕ → ℂ)
    (hK : 2 * (d + 1) ≤ K) :
    (negPowApprox d K (toLaurent2 K (HStar H))).coeff (-1, -1) =
      -((d + 1 : ℕ) : ℂ) * pCoeff H d := by
  rw [negPowApprox_def, Finset.mul_sum]
  simp_rw [mul_smul_comm]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    coeff_neg_one_single_neg_mul_toLaurent2_HStar_pow d K _ hd H hK]
  have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext s; simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_Icc]; lia
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.not_le_of_lt zero_lt_one, ↓reduceIte, mul_zero, zero_add]
  have hIcc : ∑ s ∈ Finset.Icc 1 K,
      ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) * (if 1 ≤ s then sigmaSum H d s else 0) =
      ∑ s ∈ Finset.Icc 1 (2 * d),
        ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) * sigmaSum H d s := by
    have h1 : ∀ s ∈ Finset.Icc 1 K,
        ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) * (if 1 ≤ s then sigmaSum H d s else 0) =
        ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) * sigmaSum H d s := fun s hs ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hs).1 h]
    rw [Finset.sum_congr rfl h1]
    have hsub : Finset.Icc 1 (2 * d) ⊆ Finset.Icc 1 K := by
      intro s hs; rw [Finset.mem_Icc] at hs ⊢; exact ⟨hs.1, by lia⟩
    symm
    refine Finset.sum_subset hsub fun s hs hnot ↦ ?_
    rw [Finset.mem_Icc] at hs hnot
    have hlt : 2 * d < s := by lia
    rw [sigmaSum_eq_zero_of_two_mul_lt H hlt, mul_zero]
  rw [hIcc, pCoeff_eq_sum_sigmaSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  rw [isochronicityCoeff_def]
  have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have hs_fac : ((Nat.factorial s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hd_fac : ((Nat.factorial (d + 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
  have hch : ((d + s).choose s : ℂ) =
      ((Nat.factorial (d + s) : ℕ) : ℂ) /
        (((Nat.factorial s : ℕ) : ℂ) * ((Nat.factorial d : ℕ) : ℂ)) := by
    have hdvd : s.factorial * d.factorial ∣ (d + s).factorial := by
      rw [mul_comm]; exact Nat.factorial_mul_factorial_dvd_factorial_add d s
    rw [Nat.add_comm d s, Nat.choose_eq_factorial_div_factorial (by lia),
      Nat.add_sub_cancel_left, Nat.add_comm s d,
      Nat.cast_div hdvd, Nat.cast_mul, mul_comm ((s.factorial : ℂ))]
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos d)).ne'
  have hpow : (-1 : ℂ) ^ s = -((-1 : ℂ) ^ (s - 1)) := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by lia⟩
    rw [Nat.add_sub_cancel, pow_succ', neg_one_mul]
  have hfac_d1 : ((Nat.factorial (d + 1) : ℕ) : ℂ) =
      ((d + 1 : ℕ) : ℂ) * ((Nat.factorial d : ℕ) : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hch, hpow]
  have hd_fac0 : ((Nat.factorial d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [Nat.cast_mul, hfac_d1]
  field_simp [hd1, hs_fac, hd_fac0]

/-! ### 2. Diagonal Normal-Form Univariate Series and Residue Matching -/

/-- Univariate radial normal-form series `F(w) = w + ∑_{m ≥ 2} (2π)⁻¹ S_{m,m} w^m`. -/
noncomputable def diagNormalSeries (S_diag : MvPowerSeries (Fin 2) ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m ↦
    if m = 0 then 0
    else if m = 1 then 1
    else ((2 * Real.pi : ℝ) : ℂ)⁻¹ * MvPowerSeries.coeff (toFinsupp (m, m)) S_diag

/-- Definitional equation for `diagNormalSeries`. -/
theorem diagNormalSeries_def (S_diag : MvPowerSeries (Fin 2) ℂ) :
    diagNormalSeries S_diag =
      PowerSeries.mk fun m ↦
        if m = 0 then 0
        else if m = 1 then 1
        else ((2 * Real.pi : ℝ) : ℂ)⁻¹ * MvPowerSeries.coeff (toFinsupp (m, m)) S_diag := by
  rfl

/-- General coefficient formula for `diagNormalSeries S_diag`. -/
theorem diagNormalSeries_coeff (S_diag : MvPowerSeries (Fin 2) ℂ) (m : ℕ) :
    PowerSeries.coeff m (diagNormalSeries S_diag) =
      if m = 0 then 0
      else if m = 1 then 1
      else ((2 * Real.pi : ℝ) : ℂ)⁻¹ * MvPowerSeries.coeff (toFinsupp (m, m)) S_diag := by
  rw [diagNormalSeries_def, PowerSeries.coeff_mk]

/-- Constant coefficient of `diagNormalSeries S_diag` is `0`. -/
@[simp]
theorem diagNormalSeries_constantCoeff (S_diag : MvPowerSeries (Fin 2) ℂ) :
    PowerSeries.constantCoeff (diagNormalSeries S_diag) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, diagNormalSeries_coeff]
  simp

/-- Linear coefficient of `diagNormalSeries S_diag` is `1`. -/
@[simp]
theorem diagNormalSeries_coeff_one (S_diag : MvPowerSeries (Fin 2) ℂ) :
    PowerSeries.coeff 1 (diagNormalSeries S_diag) = 1 := by
  rw [diagNormalSeries_coeff]
  simp

/-- The linear coefficient of `diagNormalSeries S_diag` is a unit (`1`). -/
theorem diagNormalSeries_coeff_one_isUnit (S_diag : MvPowerSeries (Fin 2) ℂ) :
    IsUnit (PowerSeries.coeff 1 (diagNormalSeries S_diag)) := by
  rw [diagNormalSeries_coeff_one]
  exact isUnit_one

private lemma coeff_neg_one_diagNormal_zpow (S_diag : MvPowerSeries (Fin 2) ℂ) (d : ℕ) :
    (((diagNormalSeries S_diag : PowerSeries ℂ) : LaurentSeries ℂ) ^
        (-((d + 1 : ℕ) : ℤ))).coeff (-1) =
      ((d + 1 : ℕ) : ℂ) *
        PowerSeries.coeff (d + 1)
          ((diagNormalSeries S_diag).substInvOfIsUnit
            (diagNormalSeries_coeff_one_isUnit S_diag)) := by
  let F := diagNormalSeries S_diag
  let hunit := diagNormalSeries_coeff_one_isUnit S_diag
  let U := F.substInvOfIsUnit hunit
  have hF0 : PowerSeries.constantCoeff F = 0 := diagNormalSeries_constantCoeff S_diag
  have hF1 : PowerSeries.coeff 1 F = 1 := diagNormalSeries_coeff_one S_diag
  have hF_ne : F ≠ 0 := fun h ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h
    rw [hF1, map_zero] at h1
    exact one_ne_zero h1
  have hF_ord : F.order = 1 := by
    refine PowerSeries.order_eq_nat.mpr ⟨by rw [hF1]; exact one_ne_zero, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by lia
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact hF0
  have hsubst : U.subst F = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_left F hF0 hunit
  let f : LaurentSeries ℂ :=
    HahnSeries.single (-((d + 1 : ℕ) : ℤ)) (1 : ℂ) *
      ((PowerSeries.derivative (R := ℂ) U : PowerSeries ℂ) : LaurentSeries ℂ)
  have hres :=
    TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative hF0 hF_ne hF_ord f
  have hL : TauCeti.LaurentSeries.substAlgHom hF0 hF_ne f *
      LaurentSeries.derivative ℂ (F : LaurentSeries ℂ) =
      (F : LaurentSeries ℂ) ^ (-((d + 1 : ℕ) : ℤ)) := by
    dsimp only [f]
    rw [TauCeti.LaurentSeries.substAlgHom_single_mul_coe, mul_assoc,
      ← PowerSeries.coe_derivative F, ← PowerSeries.coe_mul,
      ← PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF0),
      hsubst, PowerSeries.derivative_X, PowerSeries.coe_one, mul_one]
  have hR : f.coeff (-1) = ((d + 1 : ℕ) : ℂ) * PowerSeries.coeff (d + 1) U := by
    dsimp only [f]
    rw [HahnSeries.coeff_single_mul, one_mul]
    have hexp : (-1 : ℤ) - (-((d + 1 : ℕ) : ℤ)) = (d : ℤ) := by push_cast; ring
    rw [hexp, PowerSeries.coeff_coe]
    have hnot : ¬ (d : ℤ) < 0 := Int.natCast_nonneg d |>.not_gt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Int.natAbs_natCast,
      PowerSeries.coeff_derivative, mul_comm]
    push_cast
    rfl
  rw [hL, hR] at hres
  exact hres

private lemma coeff_neg_one_diagNormal_zpow_eq_negPowApprox
    (S_diag : MvPowerSeries (Fin 2) ℂ) (hS4 : HasOrder 4 S_diag)
    (hSdiag : ∀ α : ℕ × ℕ, α.1 ≠ α.2 → MvPowerSeries.coeff (toFinsupp α) S_diag = 0)
    (d K : ℕ) (hK : 2 * (d + 1) ≤ K) :
    (((diagNormalSeries S_diag : PowerSeries ℂ) : LaurentSeries ℂ) ^
        (-((d + 1 : ℕ) : ℤ))).coeff (-1) =
      (negPowApprox d K (toLaurent2 K S_diag)).coeff (-1, -1) := by
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹
  let G_tail : PowerSeries ℂ := PowerSeries.mk fun s ↦
    if s = 0 then 0 else c * MvPowerSeries.coeff (toFinsupp (s + 1, s + 1)) S_diag
  have hG0 : PowerSeries.constantCoeff G_tail = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    simp
  have hF_eq : diagNormalSeries S_diag = PowerSeries.X * (1 + G_tail) := by
    ext m
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, diagNormalSeries_constantCoeff,
        map_mul, PowerSeries.constantCoeff_X, zero_mul]
    | succ s =>
      rw [diagNormalSeries_coeff, PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_one,
        PowerSeries.coeff_mk]
      have hs0 : ¬ s + 1 = 0 := Nat.succ_ne_zero s
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
      cases s with
      | zero => simp
      | succ k => simp [c]
  let U_tail : PowerSeries ℂ := (PowerSeries.invOneSubPow ℂ (d + 1)).val.subst (-G_tail)
  have hsub : PowerSeries.HasSubst (-G_tail) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_neg, hG0, neg_zero])
  have hU_inv : (1 + G_tail) ^ (d + 1) * U_tail = 1 := by
    have h1 : (1 - PowerSeries.X : PowerSeries ℂ) ^ (d + 1) *
        (PowerSeries.invOneSubPow ℂ (d + 1)).val = 1 := by
      rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
      exact (PowerSeries.invOneSubPow ℂ (d + 1)).inv_val
    have h2 := congrArg (PowerSeries.subst (-G_tail)) h1
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub, PowerSeries.subst_sub hsub,
      PowerSeries.subst_one, PowerSeries.subst_X hsub, sub_neg_eq_add] at h2
    exact h2
  have hFzpow :
      (((diagNormalSeries S_diag : PowerSeries ℂ) : LaurentSeries ℂ) ^
          (-((d + 1 : ℕ) : ℤ))) =
        HahnSeries.single (-((d + 1 : ℕ) : ℤ)) 1 * (U_tail : LaurentSeries ℂ) := by
    rw [hF_eq, PowerSeries.coe_mul, PowerSeries.coe_X, mul_zpow,
      ← RatFunc.single_zpow (-((d + 1 : ℕ) : ℤ))]
    congr 1
    have hU_coe : ((1 + G_tail : PowerSeries ℂ) : LaurentSeries ℂ) ^ (d + 1) *
        (U_tail : LaurentSeries ℂ) = 1 := by
      rw [← PowerSeries.coe_pow, ← PowerSeries.coe_mul, hU_inv, PowerSeries.coe_one]
    rw [zpow_neg, zpow_natCast, inv_eq_of_mul_eq_one_right hU_coe]
  have hLHS :
      (((diagNormalSeries S_diag : PowerSeries ℂ) : LaurentSeries ℂ) ^
          (-((d + 1 : ℕ) : ℤ))).coeff (-1) =
        ∑ s ∈ Finset.range (K + 1),
          ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) * PowerSeries.coeff d (G_tail ^ s) := by
    rw [hFzpow, HahnSeries.coeff_single_mul, one_mul]
    have hexp : (-1 : ℤ) - (-((d + 1 : ℕ) : ℤ)) = (d : ℤ) := by push_cast; ring
    rw [hexp, PowerSeries.coeff_coe]
    have hnot : ¬ (d : ℤ) < 0 := Int.natCast_nonneg d |>.not_gt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Int.natAbs_natCast]
    dsimp only [U_tail]
    rw [PowerSeries.coeff_subst_eq_sum_range _ (by rw [map_neg, hG0, neg_zero])]
    have hsum_ext :
        ∑ s ∈ Finset.range (d + 1),
          PowerSeries.coeff s (PowerSeries.invOneSubPow ℂ (d + 1)).val •
            PowerSeries.coeff d ((-G_tail) ^ s) =
        ∑ s ∈ Finset.range (K + 1),
          PowerSeries.coeff s (PowerSeries.invOneSubPow ℂ (d + 1)).val •
            PowerSeries.coeff d ((-G_tail) ^ s) := by
      refine Finset.sum_subset (Finset.range_mono (by lia)) fun s _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      have hord : (s : ℕ∞) ≤ ((-G_tail) ^ s).order :=
        PowerSeries.le_order_pow_of_constantCoeff_eq_zero s (by rw [map_neg, hG0, neg_zero])
      have hlt : (d : ℕ∞) < ((-G_tail) ^ s).order :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (by lia)) hord
      rw [PowerSeries.coeff_of_lt_order d hlt, smul_zero]
    rw [hsum_ext]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.choose_symm_add, ← neg_one_smul ℂ G_tail, smul_pow, PowerSeries.coeff_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  let W_L : Laurent2 := AddMonoidAlgebra.single (-1, -1) c * toLaurent2 K S_diag
  have hWL_eq : W_L = ∑ α ∈ jetFinset K,
      AddMonoidAlgebra.single ((α.1 : ℤ) - 1, (α.2 : ℤ) - 1)
        (c * MvPowerSeries.coeff (toFinsupp α) S_diag) := by
    simp only [W_L, toLaurent2_def, Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
    exact Finset.sum_congr rfl fun α _ ↦ by congr 1
  have hWL_supp : ∀ u : ℤ × ℤ, W_L.coeff u ≠ 0 → 1 ≤ u.1 ∧ u.1 = u.2 := by
    intro u hu
    rw [hWL_eq, AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hu
    obtain ⟨α, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    split_ifs at hne with heq
    · have hS_ne : MvPowerSeries.coeff (toFinsupp α) S_diag ≠ 0 := right_ne_zero_of_mul hne
      have hdeg4 : 4 ≤ α.1 + α.2 := by
        by_contra hlt; exact hS_ne (hasOrder_iff.mp hS4 α (by lia))
      have hdiag : α.1 = α.2 := by by_contra hne_d; exact hS_ne (hSdiag α hne_d)
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; lia
    · exact absurd rfl hne
  have hWL_match : ∀ n : ℕ, n ≤ d → W_L.coeff ((n : ℤ), (n : ℤ)) = PowerSeries.coeff n G_tail := by
    intro n hn
    rw [PowerSeries.coeff_mk]
    by_cases hn0 : n = 0
    · subst hn0; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      by_contra hne; have := (hWL_supp (0, 0) hne).1; lia
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0, hWL_eq, AddMonoidAlgebra.coeff_sum,
        Finset.sum_apply']
      simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [Finset.sum_eq_single (n + 1, n + 1)]
      · have heq : (((n + 1 : ℕ) : ℤ) - 1, ((n + 1 : ℕ) : ℤ) - 1) = ((n : ℤ), (n : ℤ)) := by
          ext <;> dsimp <;> ring
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
      · intro α _ hne; exact ite_eq_right_iff.mpr fun heq ↦ absurd (Prod.ext
          (by have := congrArg Prod.fst heq; lia) (by have := congrArg Prod.snd heq; lia)) hne
      · intro hm; exact absurd (mem_jetFinset_iff.mpr (by lia)) hm
  have htoNat : ∀ {x : ℤ × ℤ}, 0 ≤ x.1 ∧ x.1 = x.2 →
      ((x.1.toNat : ℤ), (x.1.toNat : ℤ)) = x := fun hx ↦
    Prod.ext (Int.toNat_of_nonneg hx.1) ((Int.toNat_of_nonneg hx.1).trans hx.2)
  have hWL_pow : ∀ s : ℕ,
      (∀ u : ℤ × ℤ, (W_L ^ s).coeff u ≠ 0 → 0 ≤ u.1 ∧ u.1 = u.2) ∧
      (∀ n : ℕ, n ≤ d → (W_L ^ s).coeff ((n : ℤ), (n : ℤ)) = PowerSeries.coeff n (G_tail ^ s)) := by
    intro s; induction s with
    | zero =>
      refine ⟨fun u hu ↦ ?_, fun n _ ↦ ?_⟩
      · change (AddMonoidAlgebra.single (0, 0) (1 : ℂ)).coeff u ≠ 0 at hu
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hu
        split_ifs at hu with h
        · subst h; exact ⟨le_rfl, rfl⟩
        · exact absurd rfl hu
      · rw [pow_zero, pow_zero, PowerSeries.coeff_one]
        change (AddMonoidAlgebra.single (0, 0) (1 : ℂ)).coeff ((n : ℤ), (n : ℤ)) = _
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hn0 : n = 0
        · subst hn0; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (by have := congrArg Prod.fst h; lia) hn0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
    | succ s ih =>
      obtain ⟨ih_supp, ih_match⟩ := ih
      refine ⟨fun u hu ↦ ?_, fun n hn ↦ ?_⟩
      · rw [pow_succ, AddMonoidAlgebra.coeff_mul] at hu
        obtain ⟨a, _, hu'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
        obtain ⟨b, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu'
        dsimp only at hne; split_ifs at hne with heq
        · have ha_s := ih_supp a (left_ne_zero_of_mul hne)
          have hb_s := hWL_supp b (right_ne_zero_of_mul hne)
          have h1 : a.1 + b.1 = u.1 := congrArg Prod.fst heq
          have h2 : a.2 + b.2 = u.2 := congrArg Prod.snd heq
          lia
        · exact absurd rfl hne
      · rw [pow_succ, pow_succ, AddMonoidAlgebra.coeff_mul, PowerSeries.coeff_mul]
        simp only [Finsupp.sum, ← Finset.sum_product']
        let S_P := (Finset.HasAntidiagonal.antidiagonal n).filter
          (fun p ↦ (W_L ^ s).coeff ((p.1 : ℤ), (p.1 : ℤ)) ≠ 0 ∧
            W_L.coeff ((p.2 : ℤ), (p.2 : ℤ)) ≠ 0)
        have hP_filt : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              PowerSeries.coeff p.1 (G_tail ^ s) * PowerSeries.coeff p.2 G_tail) =
            ∑ p ∈ S_P, PowerSeries.coeff p.1 (G_tail ^ s) * PowerSeries.coeff p.2 G_tail := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
          have hp_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [Finset.mem_filter, not_and, not_and] at hnot
          by_cases h1 : (W_L ^ s).coeff ((p.1 : ℤ), (p.1 : ℤ)) = 0
          · rw [← ih_match p.1 (by lia), h1, zero_mul]
          · rw [← hWL_match p.2 (by lia), Classical.not_not.mp fun hc ↦ hnot hp h1 hc, mul_zero]
        rw [← Finset.sum_filter, hP_filt]
        refine Finset.sum_bij (fun p _ ↦ (p.1.1.toNat, p.2.1.toNat))
          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_product] at hp
          have ha := ih_supp p.1 (Finsupp.mem_support_iff.mp hp.1.1)
          have hb := hWL_supp p.2 (Finsupp.mem_support_iff.mp hp.1.2)
          have h1 : p.1.1 + p.2.1 = (n : ℤ) := congrArg Prod.fst hp.2
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨by lia, by rw [htoNat ha]; exact Finsupp.mem_support_iff.mp hp.1.1,
            by rw [htoNat ⟨by lia, hb.2⟩]; exact Finsupp.mem_support_iff.mp hp.1.2⟩
        · rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
          have ha1 := ih_supp p₁.1 (Finsupp.mem_support_iff.mp hp₁.1.1)
          have hb1 := hWL_supp p₁.2 (Finsupp.mem_support_iff.mp hp₁.1.2)
          have ha2 := ih_supp p₂.1 (Finsupp.mem_support_iff.mp hp₂.1.1)
          have hb2 := hWL_supp p₂.2 (Finsupp.mem_support_iff.mp hp₂.1.2)
          have hf1 := congrArg Prod.fst heq; have hf2 := congrArg Prod.snd heq
          exact Prod.ext (Prod.ext (by lia) (by lia)) (Prod.ext (by lia) (by lia))
        · rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
          refine ⟨(((p.1 : ℤ), (p.1 : ℤ)), ((p.2 : ℤ), (p.2 : ℤ))), ?_, by ext <;> simp⟩
          rw [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff,
            Finsupp.mem_support_iff]
          exact ⟨⟨hp.2.1, hp.2.2⟩, by ext <;> dsimp <;> lia⟩
        · rw [Finset.mem_filter, Finset.mem_product] at hp
          have ha := ih_supp p.1 (Finsupp.mem_support_iff.mp hp.1.1)
          have hb := hWL_supp p.2 (Finsupp.mem_support_iff.mp hp.1.2)
          have h1 : p.1.1 + p.2.1 = (n : ℤ) := congrArg Prod.fst hp.2
          rw [← ih_match p.1.1.toNat (by lia), ← hWL_match p.2.1.toNat (by lia),
            htoNat ha, htoNat ⟨by lia, hb.2⟩]
  have hRHS : (negPowApprox d K (toLaurent2 K S_diag)).coeff (-1, -1) =
      ∑ s ∈ Finset.range (K + 1),
        ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) * PowerSeries.coeff d (G_tail ^ s) := by
    rw [negPowApprox_def, Finset.mul_sum]; simp_rw [mul_smul_comm]
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; congr 1
    change (AddMonoidAlgebra.single (-((d + 1 : ℕ) : ℤ), -((d + 1 : ℕ) : ℤ)) (1 : ℂ) *
      W_L ^ s).coeff (-1, -1) = PowerSeries.coeff d (G_tail ^ s)
    rw [← (hWL_pow s).2 d le_rfl]
    induction (W_L ^ s) using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add u v ihu ihv =>
      rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, ihu, ihv]
    | single β b =>
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2
        have hx1 : -((d + 1 : ℕ) : ℤ) + β.1 = -1 := congrArg Prod.fst h1
        have hx2 : -((d + 1 : ℕ) : ℤ) + β.2 = -1 := congrArg Prod.snd h1
        push_cast at hx1 hx2; ext <;> dsimp <;> omega
      · exfalso; apply h1
        have hx1 : β.1 = (d : ℤ) := congrArg Prod.fst h2
        have hx2 : β.2 = (d : ℤ) := congrArg Prod.snd h2
        ext <;> dsimp <;> omega
      · rfl
  exact hLHS.trans hRHS.symm

private lemma hasOrder_expAdTrunc_H2_sub (M : ℕ) {F : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder 3 F) : HasOrder 3 (expAdTrunc M F H2 - H2) := by
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]; lia
  rw [expAdTrunc_def, hsplit, Finset.sum_insert (by simp), Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, Function.iterate_zero_apply, add_sub_cancel_left]
  refine hasOrder_sum _ _ fun j hj ↦ ?_
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by rw [Finset.mem_Ico] at hj; lia⟩
  rw [Function.iterate_succ_apply]
  have h1 : HasOrder 3 (adHam F H2) := by
    rw [adHam_apply]; exact hasOrder_poissonBracket hF hasOrder_H2
  exact hasOrder_smul _ (hasOrder_mono (by lia) (hasOrder_iterate_adHam hF (by lia) h1 j'))

private lemma hasOrder_foldr_sub_H2 (M : ℕ) (H : ℕ × ℕ → ℂ) :
    ∀ ls : List (MvPowerSeries (Fin 2) ℂ), (∀ F ∈ ls, HasOrder 3 F) →
      HasOrder 3 (ls.foldr (fun F acc ↦ expAdTrunc M F acc) (H2 + HStar H) - H2)
  | [], _ => by simp only [List.foldr_nil, add_sub_cancel_left]; exact hasOrder_HStar H
  | F :: ts, hls => by
    have hF : HasOrder 3 F := hls F List.mem_cons_self
    have ih := hasOrder_foldr_sub_H2 M H ts fun G hG ↦ hls G (List.mem_cons_of_mem F hG)
    let R := ts.foldr (fun G acc ↦ expAdTrunc M G acc) (H2 + HStar H)
    have hstep : expAdTrunc M F R - H2 = (expAdTrunc M F H2 - H2) + expAdTrunc M F (R - H2) := by
      conv_lhs => rw [(add_sub_cancel H2 R).symm, expAdTrunc_add]
      abel
    simp only [List.foldr_cons]; change HasOrder 3 (expAdTrunc M F R - H2); rw [hstep]
    exact hasOrder_add (hasOrder_expAdTrunc_H2_sub M hF) (hasOrder_expAdTrunc hF (by lia) ih)

private lemma single_zero_mul_eq_smul_laurent2 (c : ℂ) (f : Laurent2) :
    AddMonoidAlgebra.single (0, 0) c * f = c • f := by
  ext u; rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
  | single β b =>
    rw [AddMonoidAlgebra.single_mul_single, show (0, 0) + β = β from Prod.ext (zero_add _)
      (zero_add _), AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> ring

private lemma toLaurent2_add_smul_H2 (K : ℕ) (hK : 2 ≤ K) (R : MvPowerSeries (Fin 2) ℂ) :
    AddMonoidAlgebra.single (1, 1) 1 +
      AddMonoidAlgebra.single (0, 0) (((2 * Real.pi : ℝ) : ℂ)⁻¹) * toLaurent2 K (R - H2) =
      toLaurent2 K ((((2 * Real.pi : ℝ) : ℂ)⁻¹) • R) := by
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hcR : c • R = mu (1, 1) + c • (R - H2) := by
    rw [smul_sub, H2_def, smul_smul, inv_mul_cancel₀ hpi, one_smul, add_sub_cancel]
  have hmu : toLaurent2 K (mu (1, 1)) = AddMonoidAlgebra.single (1, 1) 1 := by
    rw [toLaurent2_def, Finset.sum_eq_single (1, 1)]
    · simp
    · intro α _ hne
      rw [coeff_mu, ite_eq_right_iff.mpr fun h ↦ absurd h hne, AddMonoidAlgebra.single_zero]
    · intro hm; exact absurd (mem_jetFinset_iff.mpr hK) hm
  have hsmul : ∀ A : MvPowerSeries (Fin 2) ℂ,
      toLaurent2 K (c • A) = c • toLaurent2 K A := fun A ↦ by
    simp only [toLaurent2_def, MvPowerSeries.coeff_smul, smul_eq_mul, Finset.smul_sum,
      AddMonoidAlgebra.smul_single]
  have hadd : ∀ A B : MvPowerSeries (Fin 2) ℂ,
      toLaurent2 K (A + B) = toLaurent2 K A + toLaurent2 K B := fun A B ↦ by
    simp only [toLaurent2_def, map_add, AddMonoidAlgebra.single_add, Finset.sum_add_distrib]
  rw [hcR, hadd, hmu, hsmul, single_zero_mul_eq_smul_laurent2]

private lemma toLaurent2_congr_of_hasOrder {K p : ℕ} (hp : K < p)
    {A B : MvPowerSeries (Fin 2) ℂ} (hAB : HasOrder p (A - B)) :
    toLaurent2 K A = toLaurent2 K B := by
  simp only [toLaurent2_def]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have h0 := hasOrder_iff.mp hAB α (lt_of_le_of_lt (mem_jetFinset_iff.mp hα) hp)
  rw [map_sub, sub_eq_zero] at h0; rw [h0]

private lemma toLaurent2_truncPoly (K K' : ℕ) (hKK : K ≤ K') (A : MvPowerSeries (Fin 2) ℂ) :
    let P := ∑ α ∈ jetFinset K, MvPowerSeries.coeff (toFinsupp α) A • mu α
    toLaurent2 K' P = toLaurent2 K A ∧ HasOrder (K + 1) (A - P) := by
  intro P
  have hcoeff : ∀ β : ℕ × ℕ, MvPowerSeries.coeff (toFinsupp β) P =
      if β ∈ jetFinset K then MvPowerSeries.coeff (toFinsupp β) A else 0 := by
    intro β; simp only [P, map_sum, MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single β (fun α _ hne ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm hne)
        fun hm ↦ absurd h hm]; simp
    · exact Finset.sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun heq ↦ by
        subst heq; exact absurd hα h
  refine ⟨?_, hasOrder_iff.mpr fun β hβ ↦ ?_⟩
  · simp only [toLaurent2_def]
    have hsub : jetFinset K ⊆ jetFinset K' := fun α hα ↦
      mem_jetFinset_iff.mpr (le_trans (mem_jetFinset_iff.mp hα) hKK)
    symm
    refine Finset.sum_subset_zero_on_sdiff hsub (fun α hα ↦ ?_) fun α hα ↦ ?_
    · rw [Finset.mem_sdiff] at hα
      rw [hcoeff α, ite_eq_right_iff.mpr fun h ↦ absurd h hα.2, AddMonoidAlgebra.single_zero]
    · rw [hcoeff α, ite_eq_left_iff.mpr fun h ↦ absurd hα h]
  · rw [map_sub, hcoeff β, ite_eq_left_iff.mpr fun h ↦ absurd (mem_jetFinset_iff.mpr (by lia)) h,
      sub_self]

private lemma negPowApprox_foldr_coeff_neg_one (M_birk d K : ℕ) (hd : 1 ≤ d)
    (hK : K = 4 * (d + 1)) (hdM : 4 * (d + 1) ≤ M_birk) (H : ℕ × ℕ → ℂ) :
    ∀ ls : List (MvPowerSeries (Fin 2) ℂ), (∀ F ∈ ls, HasOrder 3 F) →
      (negPowApprox d K (toLaurent2 K
        (ls.foldr (fun F acc ↦ expAdTrunc (M_birk + 2) F acc) (H2 + HStar H) - H2))).coeff
        (-1, -1) = (negPowApprox d K (toLaurent2 K (HStar H))).coeff (-1, -1)
  | [], _ => by simp
  | F :: ts, hls => by
    let M := M_birk + 2
    have hF : HasOrder 3 F := hls F List.mem_cons_self
    have hts : ∀ G ∈ ts, HasOrder 3 G := fun G hG ↦ hls G (List.mem_cons_of_mem F hG)
    rw [← negPowApprox_foldr_coeff_neg_one M_birk d K hd hK hdM H ts hts]
    let T_ts := ts.foldr (fun G acc ↦ expAdTrunc M G acc) (H2 + HStar H)
    let T_F := expAdTrunc M F T_ts
    have hT_ts : HasOrder 3 (T_ts - H2) := hasOrder_foldr_sub_H2 M H ts hts
    have hT_F : HasOrder 3 (T_F - H2) := hasOrder_foldr_sub_H2 M H (F :: ts) hls
    let c : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹
    let E₁ := AddMonoidAlgebra.single (1, 1) 1 +
      AddMonoidAlgebra.single (0, 0) c * toLaurent2 K (T_ts - H2)
    let E₂ := AddMonoidAlgebra.single (1, 1) 1 +
      AddMonoidAlgebra.single (0, 0) c * toLaurent2 K (T_F - H2)
    have hE₁ : E₁ = toLaurent2 K (c • T_ts) := toLaurent2_add_smul_H2 K (by lia) T_ts
    have hE₂ : E₂ = toLaurent2 K (c • T_F) := toLaurent2_add_smul_H2 K (by lia) T_F
    let G_fin := ∑ α ∈ jetFinset K, MvPowerSeries.coeff (toFinsupp α) (c • T_ts) • mu α
    obtain ⟨hG_L, hG_ord⟩ := toLaurent2_truncPoly K (K + 2 * M) (by lia) (c • T_ts)
    have hE₂_eq : E₂ = toLaurent2 ((K + 2 * M) - 2 * M) (expAdTrunc M F G_fin) := by
      rw [show (K + 2 * M) - 2 * M = K by lia, hE₂]
      dsimp only [T_F]; rw [← expAdTrunc_smul]
      exact toLaurent2_congr_of_hasOrder (Nat.lt_succ_self K)
        (by rw [← expAdTrunc_sub]; exact hasOrder_expAdTrunc hF (by lia) hG_ord)
    have hexp_eq := toLaurent2_expAdTrunc_eq (K + 2 * M) M hF (by lia) (G := G_fin)
    rw [← hE₂_eq, hG_L, ← hE₁] at hexp_eq
    have hw : HasLaurentWeight ((K : ℤ) + 1)
        (expLaurentTrunc M (toLaurent2 (K + 2 * M) F) E₁ - E₂) := by
      refine hasLaurentWeight_iff.mpr fun u hu ↦ ?_
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← sub_eq_zero]
      have h0 := hasLaurentWeight_iff.mp hexp_eq u (by lia)
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h0; linear_combination -h0
    have hconj : HasLaurentWeight (4 * ((d + 1 : ℕ) : ℤ) - 1)
        (expLaurentTrunc M (toLaurent2 (K + 2 * M) F) E₁ - E₂) :=
      hasLaurentWeight_mono (by lia) hw
    exact (coeff_neg_one_neg_one_expLaurentTrunc_negPowApprox M d K
      (hasLaurentWeight_toLaurent2 (K + 2 * M) hF) (hasLaurentWeight_toLaurent2 K hT_ts)
      (hasLaurentWeight_toLaurent2 K hT_F) rfl rfl hconj (by lia) (by lia)).symm

/-- Each Taylor coefficient `b_{d+1}` (`d ≥ 1`) of the inverse of the diagonal Birkhoff normal
form `diagNormalSeries S_diag` equals `-pCoeff H d`. -/
theorem radial_inv_coeff_eq_neg_pCoeff (M_birk : ℕ) (H : ℕ × ℕ → ℂ)
    {gens : List (MvPowerSeries (Fin 2) ℂ)} {S_diag rem : MvPowerSeries (Fin 2) ℂ}
    (hgens : ∀ F ∈ gens, HasOrder 3 F)
    (hS4 : HasOrder 4 S_diag)
    (hSdiag : ∀ α : ℕ × ℕ, α.1 ≠ α.2 → MvPowerSeries.coeff (toFinsupp α) S_diag = 0)
    (hrem : HasOrder (M_birk + 3) rem)
    (htower : HasOrder (M_birk + 3)
      (gens.foldr (fun F acc ↦ expAdTrunc (M_birk + 2) F acc) (H2 + HStar H) -
        (H2 + S_diag + rem)))
    {d : ℕ} (hd : 1 ≤ d) (hdM : 4 * (d + 1) ≤ M_birk) :
    PowerSeries.coeff (d + 1)
      ((diagNormalSeries S_diag).substInvOfIsUnit (diagNormalSeries_coeff_one_isUnit S_diag)) =
      -pCoeff H d := by
  let K : ℕ := 4 * (d + 1)
  have hK : 2 * (d + 1) ≤ K := by lia
  have hdiff_ord : HasOrder (M_birk + 3)
      ((gens.foldr (fun F acc ↦ expAdTrunc (M_birk + 2) F acc) (H2 + HStar H) - H2) - S_diag) := by
    have heq : (gens.foldr (fun F acc ↦ expAdTrunc (M_birk + 2) F acc) (H2 + HStar H) - H2) -
        S_diag =
        (gens.foldr (fun F acc ↦ expAdTrunc (M_birk + 2) F acc) (H2 + HStar H) -
          (H2 + S_diag + rem)) + rem := by
      abel
    rw [heq]
    exact hasOrder_add htower hrem
  have htoL : toLaurent2 K
      (gens.foldr (fun F acc ↦ expAdTrunc (M_birk + 2) F acc) (H2 + HStar H) - H2) =
      toLaurent2 K S_diag :=
    toLaurent2_congr_of_hasOrder (by lia) hdiff_ord
  have hmul : ((d + 1 : ℕ) : ℂ) * PowerSeries.coeff (d + 1)
      ((diagNormalSeries S_diag).substInvOfIsUnit (diagNormalSeries_coeff_one_isUnit S_diag)) =
      ((d + 1 : ℕ) : ℂ) * (-pCoeff H d) := by
    calc
      ((d + 1 : ℕ) : ℂ) * PowerSeries.coeff (d + 1)
          ((diagNormalSeries S_diag).substInvOfIsUnit
            (diagNormalSeries_coeff_one_isUnit S_diag))
        = (((diagNormalSeries S_diag : PowerSeries ℂ) : LaurentSeries ℂ) ^
            (-((d + 1 : ℕ) : ℤ))).coeff (-1) :=
          (coeff_neg_one_diagNormal_zpow S_diag d).symm
      _ = (negPowApprox d K (toLaurent2 K S_diag)).coeff (-1, -1) :=
          coeff_neg_one_diagNormal_zpow_eq_negPowApprox S_diag hS4 hSdiag d K hK
      _ = (negPowApprox d K (toLaurent2 K
            (gens.foldr (fun F acc ↦ expAdTrunc (M_birk + 2) F acc) (H2 + HStar H) - H2))).coeff
            (-1, -1) := by rw [htoL]
      _ = (negPowApprox d K (toLaurent2 K (HStar H))).coeff (-1, -1) :=
          negPowApprox_foldr_coeff_neg_one M_birk d K hd rfl hdM H gens hgens
      _ = -((d + 1 : ℕ) : ℂ) * pCoeff H d :=
          negPowApprox_HStar_coeff_neg_one d K hd H hK
      _ = ((d + 1 : ℕ) : ℂ) * (-pCoeff H d) := by ring
  have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  exact mul_left_cancel₀ hd1 hmul

/-! ### 3. Commuting Normal-Form Polynomial `G(H)` and Matrix-Exponential Factorization -/

/-- Polynomial in `(H_2 + H_*) / (2π)` generating the period-1 commuting normal form on
`JetIdx N`: `G_N(H) = ∑_{d=1}^N (2π p_d) ((H_2 + H_*) / (2π))^(d+1)`. -/
noncomputable def GPolySeries (N : ℕ) (H : ℕ × ℕ → ℂ) : MvPowerSeries (Fin 2) ℂ :=
  ∑ d ∈ Finset.Icc 1 N,
    (((2 * Real.pi : ℝ) : ℂ) * pCoeff H d) •
      ((((2 * Real.pi : ℝ) : ℂ)⁻¹ • (H2 + HStar H)) ^ (d + 1))

/-- Definitional equation for `GPolySeries`. -/
theorem GPolySeries_def (N : ℕ) (H : ℕ × ℕ → ℂ) :
    GPolySeries N H =
      ∑ d ∈ Finset.Icc 1 N,
        (((2 * Real.pi : ℝ) : ℂ) * pCoeff H d) •
          ((((2 * Real.pi : ℝ) : ℂ)⁻¹ • (H2 + HStar H)) ^ (d + 1)) := by
  rfl

private lemma hasOrder_zero_series (p : ℕ) : HasOrder p 0 :=
  hasOrder_iff.mpr fun _ _ ↦ by simp

private lemma adJet_expAdTrunc_step (N M : ℕ) (hNM : 2 * N ≤ M)
    {F A : MvPowerSeries (Fin 2) ℂ} (hF : HasOrder 3 F) (hA : HasOrder 2 A) :
    adJet N (expAdTrunc M F A) =
      NormedSpace.exp (adJet N F) * adJet N A * NormedSpace.exp (-adJet N F) := by
  have hF2 : HasOrderTwo F := (hasOrder_two_iff _).mp (hasOrder_mono (by lia) hF)
  have hdegF : IsDegreeShifting 1 (adJet N F) :=
    isDegreeShifting_adJet_of_order_three N fun α hα ↦ hasOrder_iff.mp hF α (by lia)
  have hpowF : (adJet N F) ^ (N + 1) = 0 := pow_succ_eq_zero_of_isDegreeShifting hdegF
  have had_iter : ∀ (j : ℕ) (G : MvPowerSeries (Fin 2) ℂ), HasOrder 2 G →
      adJet N ((adHam F)^[j] G) =
        ∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
          ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j - i)) := fun j ↦ by
    induction j with
    | zero => intro G _; simp
    | succ j ih =>
      intro G hG
      rw [Function.iterate_succ_apply']
      have hGj2 : HasOrderTwo ((adHam F)^[j] G) :=
        (hasOrder_two_iff _).mp (hasOrder_mono (by lia) (hasOrder_iterate_adHam hF (by lia) hG j))
      rw [adHam_apply, ← adJet_comm_eq N hF2 hGj2, ih G hG, Finset.mul_sum, Finset.sum_mul]
      simp_rw [mul_smul_comm, smul_mul_assoc]
      have hsplit : (∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
          (adJet N F * ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j - i)))) -
          (∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
            (((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j - i)) * adJet N F)) =
          (∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
            ((adJet N F) ^ (i + 1) * adJet N G * (adJet N F) ^ (j - i))) +
          (∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j + 1 - i) * (j.choose i : ℂ)) •
            ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j + 1 - i))) := by
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← mul_assoc, ← mul_assoc, ← pow_succ']
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [show j + 1 - i = (j - i) + 1 by lia, pow_succ', pow_succ,
            mul_assoc ((adJet N F) ^ i * adJet N G), ← neg_smul]
          congr 1; ring
      have hr1 : ∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
          ((adJet N F) ^ (i + 1) * adJet N G * (adJet N F) ^ (j - i)) =
          ∑ i ∈ Finset.range (j + 2),
            (if i = 0 then (0 : ℂ) else (-1 : ℂ) ^ (j + 1 - i) * (j.choose (i - 1) : ℂ)) •
              ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j + 1 - i)) := by
        rw [Finset.sum_range_succ' (n := j + 1)]
        simp only [↓reduceIte, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Nat.add_sub_cancel,
          Nat.succ_sub_succ]
      have hr2 : ∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j + 1 - i) * (j.choose i : ℂ)) •
          ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j + 1 - i)) =
          ∑ i ∈ Finset.range (j + 2), ((-1 : ℂ) ^ (j + 1 - i) * (j.choose i : ℂ)) •
            ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j + 1 - i)) := by
        rw [Finset.sum_range_succ (n := j + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j),
          Nat.cast_zero, mul_zero, zero_smul, add_zero]
      rw [hsplit, hr1, hr2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul]
      rcases i with _ | i
      · simp
      · simp [Nat.choose_succ_succ, Nat.cast_add]; ring_nf
  have htrunc : adJet N (expAdTrunc M F A) =
      ∑ j ∈ Finset.range (2 * N + 1), ((j.factorial : ℂ)⁻¹) • adJet N ((adHam F)^[j] A) := by
    have had_zero : ∀ j : ℕ, 2 * N + 1 ≤ j → adJet N ((adHam F)^[j] A) = 0 := fun j hj ↦ by
      rw [had_iter j A hA]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rcases le_or_gt (N + 1) i with hiN | hlt
      · obtain ⟨d, rfl⟩ : ∃ d, i = N + 1 + d := ⟨i - (N + 1), by lia⟩
        rw [pow_add, hpowF, zero_mul, zero_mul, zero_mul, smul_zero]
      · obtain ⟨d, hd⟩ : ∃ d, j - i = N + 1 + d := ⟨(j - i) - (N + 1), by lia⟩
        rw [hd, pow_add (adJet N F) (N + 1) d, hpowF, zero_mul, mul_zero, smul_zero]
    rw [expAdTrunc_def, adJet_sum]
    simp_rw [adJet_smul]
    have hsub : Finset.range (M + 1) =
        Finset.range (2 * N + 1) ∪ Finset.Ico (2 * N + 1) (M + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; lia
    have hdisj : Disjoint (Finset.range (2 * N + 1)) (Finset.Ico (2 * N + 1) (M + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp at hj1 hj2; lia
    rw [hsub, Finset.sum_union hdisj, add_eq_left]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Ico] at hj; rw [had_zero j (by lia), smul_zero]
  have hexp_trunc : ∀ X : Matrix (JetIdx N) (JetIdx N) ℂ, X ^ (N + 1) = 0 →
      NormedSpace.exp X = ∑ i ∈ Finset.range (N + 1), ((i.factorial : ℂ)⁻¹) • X ^ i := by
    intro X hX
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    refine tsum_eq_sum fun i hi ↦ ?_
    obtain ⟨d, rfl⟩ : ∃ d, i = N + 1 + d :=
      ⟨i - (N + 1), by rw [Finset.mem_range, not_lt] at hi; lia⟩
    rw [pow_add, hX, zero_mul, smul_zero]
  have hprod_smul :
      ((∑ x ∈ Finset.range (N + 1), ((x.factorial : ℂ)⁻¹) • (adJet N F) ^ x) * adJet N A) *
          ∑ j ∈ Finset.range (N + 1), ((j.factorial : ℂ)⁻¹) • (-adJet N F) ^ j =
      ∑ x ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        ((x.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) •
          ((adJet N F) ^ x * adJet N A * (-adJet N F) ^ j) := by
    rw [Finset.sum_mul (Finset.range (N + 1))
      (fun x ↦ ((x.factorial : ℂ)⁻¹) • (adJet N F) ^ x) (adJet N A), Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc, smul_mul_smul_comm]
  have h_reidx :
      (∑ j ∈ Finset.range (2 * N + 1), (j.factorial : ℂ)⁻¹ •
        ∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
          ((adJet N F) ^ i * adJet N A * (adJet N F) ^ (j - i))) =
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)),
        ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.2) •
          ((adJet N F) ^ p.1 * adJet N A * (adJet N F) ^ p.2) := by
    let term : ℕ × ℕ → Matrix (JetIdx N) (JetIdx N) ℂ := fun p ↦
      ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.2) •
        ((adJet N F) ^ p.1 * adJet N A * (adJet N F) ^ p.2)
    have hterm_zero : ∀ p : ℕ × ℕ, N < p.1 ∨ N < p.2 → term p = 0 := fun p hp ↦ by
      dsimp only [term]
      rcases hp with hp1 | hp2
      · obtain ⟨d, hd⟩ : ∃ d, p.1 = N + 1 + d := ⟨p.1 - (N + 1), by lia⟩
        rw [hd, pow_add, hpowF, zero_mul, zero_mul, zero_mul, smul_zero]
      · obtain ⟨d, hd⟩ : ∃ d, p.2 = N + 1 + d := ⟨p.2 - (N + 1), by lia⟩
        rw [hd, pow_add (adJet N F) (N + 1) d, hpowF, zero_mul, mul_zero, smul_zero]
    have hlhs : (∑ j ∈ Finset.range (2 * N + 1), (j.factorial : ℂ)⁻¹ •
        ∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
          ((adJet N F) ^ i * adJet N A * (adJet N F) ^ (j - i))) =
        ∑ j ∈ Finset.range (2 * N + 1), ∑ i ∈ Finset.range (j + 1), term (i, j - i) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [smul_smul]; congr 1
      have hcast : ((j.choose i : ℕ) : ℂ) =
          (j.factorial : ℂ) / ((i.factorial : ℂ) * ((j - i).factorial : ℂ)) := by
        rw [Nat.choose_eq_factorial_div_factorial hij,
          Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hij), Nat.cast_mul]
        exact_mod_cast (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (j - i))).ne'
      rw [hcast]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - i))]
    let sq := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
    let tri := (Finset.range (2 * N + 1)).sigma fun j ↦ Finset.range (j + 1)
    let f : ℕ × ℕ → Σ _ : ℕ, ℕ := fun p ↦ ⟨p.1 + p.2, p.1⟩
    have hsub : sq.image f ⊆ tri := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by lia), Finset.mem_range.mpr (by lia)⟩
    have him : ∑ q ∈ sq.image f, term (q.2, q.1 - q.2) = ∑ p ∈ sq, term p := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [f]
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.1 = p₂.1 := eq_of_heq (Sigma.ext_iff.mp heq).2
        have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := (Sigma.ext_iff.mp heq).1
        ext <;> lia
    have hext : ∑ q ∈ sq.image f, term (q.2, q.1 - q.2) = ∑ q ∈ tri, term (q.2, q.1 - q.2) := by
      refine Finset.sum_subset_zero_on_sdiff hsub (fun q hq ↦ ?_) fun _ _ ↦ rfl
      rcases q with ⟨j, i⟩
      rw [Finset.mem_sdiff, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
      refine hterm_zero _ ?_
      by_contra hle
      simp only [not_or, not_lt] at hle
      exact hq.2 (Finset.mem_image.mpr ⟨(i, j - i), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by lia), Finset.mem_range.mpr (by lia)⟩,
        Sigma.ext (by lia) HEq.rfl⟩)
    rw [hlhs, Finset.sum_sigma']
    exact hext.symm.trans him
  rw [htrunc]
  simp_rw [had_iter _ A hA]
  rw [hexp_trunc (adJet N F) hpowF, hexp_trunc (-adJet N F) (by rw [neg_pow, hpowF, mul_zero]),
    hprod_smul, h_reidx, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hneg : (-adJet N F) ^ p.2 = ((-1 : ℂ) ^ p.2) • (adJet N F) ^ p.2 := by
    rw [← neg_one_smul ℂ (adJet N F), smul_pow]
  rw [hneg, mul_smul_comm, smul_smul]

private noncomputable def conjMat (N : ℕ) :
    List (MvPowerSeries (Fin 2) ℂ) → Matrix (JetIdx N) (JetIdx N) ℂ
  | [] => 1
  | F :: ts => NormedSpace.exp (adJet N F) * conjMat N ts

private noncomputable def invConjMat (N : ℕ) :
    List (MvPowerSeries (Fin 2) ℂ) → Matrix (JetIdx N) (JetIdx N) ℂ
  | [] => 1
  | F :: ts => invConjMat N ts * NormedSpace.exp (-adJet N F)

private lemma conjMat_mul_invConjMat (N : ℕ) :
    ∀ ls : List (MvPowerSeries (Fin 2) ℂ), conjMat N ls * invConjMat N ls = 1
  | [] => by simp [conjMat, invConjMat]
  | F :: ts => by
    have ih := conjMat_mul_invConjMat N ts
    simp only [conjMat, invConjMat]
    rw [mul_assoc, ← mul_assoc (conjMat N ts), ih, one_mul]
    have hc : Commute (adJet N F) (-adJet N F) := (Commute.refl _).neg_right
    rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]

private lemma invConjMat_mul_conjMat (N : ℕ) :
    ∀ ls : List (MvPowerSeries (Fin 2) ℂ), invConjMat N ls * conjMat N ls = 1
  | [] => by simp [conjMat, invConjMat]
  | F :: ts => by
    have ih := invConjMat_mul_conjMat N ts
    simp only [conjMat, invConjMat]
    rw [mul_assoc, ← mul_assoc (NormedSpace.exp (-adJet N F))]
    have hc : Commute (-adJet N F) (adJet N F) := (Commute.refl _).neg_left
    rw [← Matrix.exp_add_of_commute _ _ hc, neg_add_cancel, NormedSpace.exp_zero, one_mul, ih]

private lemma adJet_foldr_expAdTrunc (N M : ℕ) (hNM : 2 * N ≤ M) :
    ∀ (ls : List (MvPowerSeries (Fin 2) ℂ)), (∀ F ∈ ls, HasOrder 3 F) →
      ∀ {A : MvPowerSeries (Fin 2) ℂ}, HasOrder 2 A →
        adJet N (ls.foldr (fun F acc ↦ expAdTrunc M F acc) A) =
          conjMat N ls * adJet N A * invConjMat N ls
  | [], _, A, _ => by simp [conjMat, invConjMat]
  | F :: ts, hls, A, hA => by
    have hF : HasOrder 3 F := hls F List.mem_cons_self
    have hts : ∀ G ∈ ts, HasOrder 3 G := fun G hG ↦ hls G (List.mem_cons_of_mem F hG)
    have ih := adJet_foldr_expAdTrunc N M hNM ts hts hA
    have hfold : ∀ (ls' : List (MvPowerSeries (Fin 2) ℂ)),
        (∀ G ∈ ls', HasOrder 3 G) →
        HasOrder 2 (ls'.foldr (fun G acc ↦ expAdTrunc M G acc) A) := fun ls' hls' ↦ by
      induction ls' with
      | nil => exact hA
      | cons G us ihu =>
        simp only [List.foldr_cons]
        exact hasOrder_expAdTrunc (hls' G List.mem_cons_self) (by lia)
          (ihu fun H hH ↦ hls' H (List.mem_cons_of_mem G hH))
    have h2 : HasOrder 2 (ts.foldr (fun G acc ↦ expAdTrunc M G acc) A) := hfold ts hts
    simp only [List.foldr_cons, conjMat, invConjMat]
    rw [adJet_expAdTrunc_step N M hNM hF h2, ih]
    simp only [mul_assoc]

private noncomputable def GPolyAt (N : ℕ) (H : ℕ × ℕ → ℂ)
    (A : MvPowerSeries (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ :=
  ∑ d ∈ Finset.Icc 1 N,
    (((2 * Real.pi : ℝ) : ℂ) * pCoeff H d) •
      ((((2 * Real.pi : ℝ) : ℂ)⁻¹ • A) ^ (d + 1))

private lemma expAdTrunc_zero (M : ℕ) (F : MvPowerSeries (Fin 2) ℂ) :
    expAdTrunc M F 0 = 0 := by
  have h := expAdTrunc_smul (m := M) 0 F 0
  simpa using h

private lemma expAdTrunc_sum {ι : Type*} (M : ℕ) (F : MvPowerSeries (Fin 2) ℂ)
    (s : Finset ι) (f : ι → MvPowerSeries (Fin 2) ℂ) :
    expAdTrunc M F (∑ i ∈ s, f i) = ∑ i ∈ s, expAdTrunc M F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expAdTrunc_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, expAdTrunc_add, ih]

private lemma foldr_GPolyAt_mod (M N : ℕ) (H : ℕ × ℕ → ℂ) :
    ∀ ls : List (MvPowerSeries (Fin 2) ℂ),
      (∀ F ∈ ls, HasOrder 3 F) →
      HasOrder 2 (ls.foldr (fun F acc ↦ expAdTrunc M F acc) (H2 + HStar H)) ∧
      HasOrder (M + 1)
        (ls.foldr (fun F acc ↦ expAdTrunc M F acc) (GPolySeries N H) -
          GPolyAt N H (ls.foldr (fun F acc ↦ expAdTrunc M F acc) (H2 + HStar H)))
  | [], _ => by
    refine ⟨hasOrder_add hasOrder_H2 (hasOrder_mono (by lia) (hasOrder_HStar H)), ?_⟩
    simp only [List.foldr_nil]
    have heq : GPolySeries N H = GPolyAt N H (H2 + HStar H) := rfl
    rw [heq, sub_self]
    exact hasOrder_zero_series (M + 1)
  | F :: ts, hls => by
    have hF : HasOrder 3 F := hls F List.mem_cons_self
    have hts : ∀ G ∈ ts, HasOrder 3 G := fun G hG ↦ hls G (List.mem_cons_of_mem F hG)
    obtain ⟨ih2, ihmod⟩ := foldr_GPolyAt_mod M N H ts hts
    let T_ts := ts.foldr (fun G acc ↦ expAdTrunc M G acc) (H2 + HStar H)
    let T_G := ts.foldr (fun G acc ↦ expAdTrunc M G acc) (GPolySeries N H)
    refine ⟨hasOrder_expAdTrunc hF (by lia) ih2, ?_⟩
    simp only [List.foldr_cons]
    have h1 : HasOrder (M + 1) (expAdTrunc M F T_G - expAdTrunc M F (GPolyAt N H T_ts)) :=
      expAdTrunc_congr_arg hF ihmod
    have h2 : HasOrder (M + 1)
        (expAdTrunc M F (GPolyAt N H T_ts) - GPolyAt N H (expAdTrunc M F T_ts)) := by
      dsimp only [GPolyAt]
      rw [expAdTrunc_sum, ← Finset.sum_sub_distrib]
      refine hasOrder_sum _ _ fun d _ ↦ ?_
      rw [expAdTrunc_smul, ← smul_sub]
      refine hasOrder_smul _ ?_
      have hpow := expAdTrunc_pow_mod (M := M) hF (q := 2) (by lia)
        (hasOrder_smul (((2 * Real.pi : ℝ) : ℂ)⁻¹) ih2) (d + 1)
      rwa [expAdTrunc_smul] at hpow
    have hdiff : expAdTrunc M F T_G - GPolyAt N H (expAdTrunc M F T_ts) =
        (expAdTrunc M F T_G - expAdTrunc M F (GPolyAt N H T_ts)) +
          (expAdTrunc M F (GPolyAt N H T_ts) - GPolyAt N H (expAdTrunc M F T_ts)) := by
      abel
    change HasOrder (M + 1) (expAdTrunc M F T_G - GPolyAt N H (expAdTrunc M F T_ts))
    rw [hdiff]
    exact hasOrder_add h1 h2

private lemma hasOrder_pow_sub_pow {N : ℕ} {A B : MvPowerSeries (Fin 2) ℂ}
    (hA : HasOrder 2 A) (hB : HasOrder 2 B) (hAB : HasOrder (N + 3) (A - B)) :
    ∀ m : ℕ, HasOrder (N + 3) (A ^ m - B ^ m)
  | 0 => by simp only [pow_zero, sub_self]; exact hasOrder_zero_series (N + 3)
  | m + 1 => by
    have ih := hasOrder_pow_sub_pow hA hB hAB m
    have hsplit : A ^ (m + 1) - B ^ (m + 1) = (A ^ m - B ^ m) * A + B ^ m * (A - B) := by ring
    rw [hsplit]
    exact hasOrder_add
      (hasOrder_mono (by lia) (hasOrder_mul ih hA))
      (hasOrder_mono (by lia) (hasOrder_mul (hasOrder_pow hB m) hAB))

private lemma hasOrder_GPolyAt_sub_GPolyAt {N : ℕ} (H : ℕ × ℕ → ℂ)
    {A B : MvPowerSeries (Fin 2) ℂ} (hA : HasOrder 2 A) (hB : HasOrder 2 B)
    (hAB : HasOrder (N + 3) (A - B)) :
    HasOrder (N + 3) (GPolyAt N H A - GPolyAt N H B) := by
  dsimp only [GPolyAt]
  rw [← Finset.sum_sub_distrib]
  refine hasOrder_sum _ _ fun d _ ↦ ?_
  rw [← smul_sub]
  refine hasOrder_smul _ ?_
  exact hasOrder_pow_sub_pow (hasOrder_smul _ hA) (hasOrder_smul _ hB)
    (by rw [← smul_sub]; exact hasOrder_smul _ hAB) (d + 1)

private noncomputable def evalDiag (N : ℕ) (P : PowerSeries ℂ) : MvPowerSeries (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (N + 2), PowerSeries.coeff m P • (mu (1, 1) ^ m)

private lemma mu_one_one_pow : ∀ m : ℕ, mu (1, 1) ^ m = mu (m, m)
  | 0 => by simp
  | m + 1 => by rw [pow_succ, mu_one_one_pow m, mu_mul_mu]

private lemma coeff_evalDiag_diag (N : ℕ) (P : PowerSeries ℂ) {m : ℕ} (hm : m < N + 2) :
    MvPowerSeries.coeff (toFinsupp (m, m)) (evalDiag N P) = PowerSeries.coeff m P := by
  dsimp only [evalDiag]
  simp_rw [mu_one_one_pow, map_sum, MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single m (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦ by
    exfalso; apply hne; exact (Prod.ext_iff.mp h).1.symm)
    fun hnot ↦ absurd (Finset.mem_range.mpr hm) hnot]
  simp

private lemma coeff_evalDiag_of_ne (N : ℕ) (P : PowerSeries ℂ) {α : ℕ × ℕ} (h : α.1 ≠ α.2) :
    MvPowerSeries.coeff (toFinsupp α) (evalDiag N P) = 0 := by
  dsimp only [evalDiag]
  simp_rw [mu_one_one_pow, map_sum, MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one, mul_zero]
  refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
  exfalso
  apply h
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  lia

private lemma hasOrder_evalDiag_of_constantCoeff_zero (N : ℕ) {P : PowerSeries ℂ}
    (hP : PowerSeries.constantCoeff P = 0) : HasOrder 2 (evalDiag N P) := by
  dsimp only [evalDiag]
  refine hasOrder_sum _ _ fun m _ ↦ ?_
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hP, zero_smul]
    exact hasOrder_zero_series 2
  | succ k =>
    rw [mu_one_one_pow]
    exact hasOrder_smul _ (hasOrder_mono (by lia) (hasOrder_mu (α := (k + 1, k + 1))))

private lemma evalDiag_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → PowerSeries ℂ) :
    evalDiag N (∑ i ∈ s, f i) = ∑ i ∈ s, evalDiag N (f i) := by
  classical
  dsimp only [evalDiag]
  simp_rw [map_sum, Finset.sum_smul]
  exact Finset.sum_comm

private lemma evalDiag_smul (N : ℕ) (c : ℂ) (P : PowerSeries ℂ) :
    evalDiag N (c • P) = c • evalDiag N P := by
  dsimp only [evalDiag]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, mul_smul]

private lemma evalDiag_sub (N : ℕ) (P Q : PowerSeries ℂ) :
    evalDiag N (P - Q) = evalDiag N P - evalDiag N Q := by
  dsimp only [evalDiag]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_sub, sub_smul]

private lemma evalDiag_X (N : ℕ) : evalDiag N PowerSeries.X = mu (1, 1) := by
  dsimp only [evalDiag]
  have hmem : 1 ∈ Finset.range (N + 2) := Finset.mem_range.mpr (by lia)
  rw [Finset.sum_eq_single 1]
  · simp
  · intro m _ hne
    rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_smul]
  · intro hm; exact absurd hmem hm

private lemma evalDiag_eq_zero_of_X_pow_dvd (N : ℕ) {R : PowerSeries ℂ}
    (hR : PowerSeries.X ^ (N + 2) ∣ R) : evalDiag N R = 0 := by
  dsimp only [evalDiag]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [PowerSeries.X_pow_dvd_iff.mp hR m (Finset.mem_range.mp hm), zero_smul]

private lemma hasOrder_evalDiag_mul (N : ℕ) (P Q : PowerSeries ℂ) :
    HasOrder (N + 3) (evalDiag N (P * Q) - evalDiag N P * evalDiag N Q) := by
  let S := Finset.range (N + 2) ×ˢ Finset.range (N + 2)
  have hmul : evalDiag N P * evalDiag N Q =
      ∑ p ∈ S,
        (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) • (mu (1, 1) ^ (p.1 + p.2)) := by
    dsimp only [evalDiag, S]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
    exact (Finset.sum_product' _ _ fun a b ↦
      (PowerSeries.coeff a P * PowerSeries.coeff b Q) • (mu (1, 1) ^ (a + b))).symm
  have hsplit : S = S.filter (fun p ↦ p.1 + p.2 < N + 2) ∪
      S.filter (fun p ↦ ¬ p.1 + p.2 < N + 2) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (S.filter (fun p ↦ p.1 + p.2 < N + 2))
      (S.filter (fun p ↦ ¬ p.1 + p.2 < N + 2)) := by
    rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2
      (Finset.mem_filter.mp h1).2
  have hlt : ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 < N + 2),
      (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) • (mu (1, 1) ^ (p.1 + p.2)) =
      evalDiag N (P * Q) := by
    dsimp only [evalDiag]
    simp_rw [PowerSeries.coeff_mul, Finset.sum_smul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p⟩) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ Sigma.ext_iff.mp heq |>.2 |> eq_of_heq) (fun p hp ↦ ?_)
      (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hp.2,
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by lia), Finset.mem_range.mpr (by lia)⟩, by lia⟩,
        Sigma.ext hp.2 HEq.rfl⟩
  rw [hmul, hsplit, Finset.sum_union hdisj, hlt, sub_add_cancel_left]
  refine hasOrder_neg (hasOrder_sum _ _ fun p hp ↦ ?_)
  rw [Finset.mem_filter, not_lt] at hp
  rw [mu_one_one_pow]
  exact hasOrder_smul _ (hasOrder_mono (by lia) (hasOrder_mu (α := (p.1 + p.2, p.1 + p.2))))

private lemma hasOrder_evalDiag_pow (N : ℕ) (P : PowerSeries ℂ) :
    ∀ k : ℕ, HasOrder (N + 3) (evalDiag N (P ^ k) - (evalDiag N P) ^ k)
  | 0 => by
    have heq : evalDiag N (1 : PowerSeries ℂ) = 1 := by
      dsimp only [evalDiag]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hne; rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          zero_smul]
      · intro hm; exact absurd (Finset.mem_range.mpr (by lia)) hm
    rw [pow_zero, pow_zero, heq, sub_self]
    exact hasOrder_zero_series (N + 3)
  | k + 1 => by
    have ih := hasOrder_evalDiag_pow N P k
    have hm := hasOrder_evalDiag_mul N (P ^ k) P
    have heq : evalDiag N (P ^ (k + 1)) - (evalDiag N P) ^ (k + 1) =
        (evalDiag N (P ^ k * P) - evalDiag N (P ^ k) * evalDiag N P) +
          (evalDiag N (P ^ k) - (evalDiag N P) ^ k) * evalDiag N P := by
      rw [pow_succ, pow_succ]; ring
    rw [heq]
    exact hasOrder_add hm (hasOrder_mono (by lia) (hasOrder_mul ih (hasOrder_zero _)))

private lemma commute_adJet_mu_diag_H2 (N m : ℕ) :
    Commute (adJet N (mu (m, m))) (adJet N H2) := by
  cases m with
  | zero =>
    rw [mu_zero]
    have hz : adJet N 1 = 0 := by
      ext γ δ
      simp only [adJet_apply, adHam_apply, poissonBracket_def, MvPowerSeries.pderiv_one, zero_mul,
        sub_self, smul_zero, map_zero, Matrix.zero_apply]
    rw [hz]
    exact Commute.zero_left _
  | succ k =>
    have h2 : HasOrderTwo (mu (k + 1, k + 1)) := hasOrderTwo_mu (by lia)
    have hcomm := adJet_comm_eq N h2 hasOrderTwo_H2
    have hpb : poissonBracket (mu (k + 1, k + 1)) H2 = 0 := by
      rw [poissonBracket_skew, ← adHam_apply, adHam_H2_apply_mu]
      have heig : eigenvalue (k + 1, k + 1) = 0 := by simp [eigenvalue_apply]
      rw [heig, zero_smul, neg_zero]
    rw [hpb, adJet_zero] at hcomm
    exact sub_eq_zero.mp hcomm

private lemma commute_adJet_evalDiag_H2 (N : ℕ) (P : PowerSeries ℂ) :
    Commute (adJet N (evalDiag N P)) (adJet N H2) := by
  dsimp only [evalDiag]
  rw [adJet_sum]
  refine Commute.sum_left _ _ _ fun m _ ↦ ?_
  rw [mu_one_one_pow, adJet_smul]
  exact (commute_adJet_mu_diag_H2 N m).smul_left _

/-- Factorization of the period-1 Dyson matrix exponential on `JetIdx N` as
`exp (adJet N (GPolySeries N H))`, where `GPolySeries N H` commutes with `H_2`. -/
theorem jetDysonSum_one_eq_exp_G (N : ℕ) (H : ℕ × ℕ → ℂ) :
    jetDysonSum N H 1 = NormedSpace.exp (adJet N (GPolySeries N H)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [jetDysonSum_def, GPolySeries_def, show Finset.Icc 1 0 = ∅ from by decide,
      Finset.sum_empty, add_zero, Finset.sum_empty, adJet_zero, NormedSpace.exp_zero]
  · let M_birk : ℕ := 4 * (N + 1)
    let M : ℕ := M_birk + 2
    obtain ⟨gens, S_diag, rem, hgens, hS4, hSdiag, _, hrem, htower⟩ :=
      exists_birkhoff_tower M_birk H M_birk le_rfl
    have hNM : 2 * N ≤ M := by lia
    let T_H := gens.foldr (fun F acc ↦ expAdTrunc M F acc) (H2 + HStar H)
    let T_G := gens.foldr (fun F acc ↦ expAdTrunc M F acc) (GPolySeries N H)
    let H_diag := H2 + S_diag
    let G_diag := GPolyAt N H H_diag
    have hT_H2 : HasOrder 2 T_H := (foldr_GPolyAt_mod M N H gens hgens).1
    have hT_G_mod : HasOrder (M + 1) (T_G - GPolyAt N H T_H) :=
      (foldr_GPolyAt_mod M N H gens hgens).2
    have hT_H_diff : HasOrder (M_birk + 3) (T_H - H_diag) := by
      rw [show T_H - H_diag = (T_H - (H2 + S_diag + rem)) + rem by dsimp [H_diag]; abel]
      exact hasOrder_add htower hrem
    have hH_diag2 : HasOrder 2 H_diag := hasOrder_add hasOrder_H2 (hasOrder_mono (by lia) hS4)
    have hT_G_diff : HasOrder (N + 3) (T_G - G_diag) := by
      have h1 : HasOrder (N + 3) (T_G - GPolyAt N H T_H) := hasOrder_mono (by lia) hT_G_mod
      have h2 : HasOrder (N + 3) (GPolyAt N H T_H - G_diag) :=
        hasOrder_GPolyAt_sub_GPolyAt H hT_H2 hH_diag2 (hasOrder_mono (by lia) hT_H_diff)
      rw [show T_G - G_diag = (T_G - GPolyAt N H T_H) + (GPolyAt N H T_H - G_diag) by abel]
      exact hasOrder_add h1 h2
    have had_T_H : adJet N T_H = adJet N H_diag := adJet_congr N fun α hα ↦ by
      have h0 := hasOrder_iff.mp hT_H_diff α (by lia); rwa [map_sub, sub_eq_zero] at h0
    have had_T_G : adJet N T_G = adJet N G_diag := adJet_congr N fun α hα ↦ by
      have h0 := hasOrder_iff.mp hT_G_diff α (by lia); rwa [map_sub, sub_eq_zero] at h0
    let F := diagNormalSeries S_diag
    let hunit := diagNormalSeries_coeff_one_isUnit S_diag
    let U := F.substInvOfIsUnit hunit
    let c : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹
    let cInv : ℂ := ((2 * Real.pi : ℝ) : ℂ)
    have hpi : cInv ≠ 0 := by dsimp only [cInv]; exact_mod_cast Real.two_pi_pos.ne'
    have hF0 : PowerSeries.constantCoeff F = 0 := diagNormalSeries_constantCoeff S_diag
    have hF1 : PowerSeries.coeff 1 F = 1 := diagNormalSeries_coeff_one S_diag
    have hcH_eval : HasOrder (N + 3) (c • H_diag - evalDiag N F) := by
      refine hasOrder_iff.mpr fun α hα ↦ ?_
      rw [map_sub, MvPowerSeries.coeff_smul]
      by_cases hne : α.1 = α.2
      · rcases α with ⟨m, k⟩; dsimp only at hne; subst hne
        rw [coeff_evalDiag_diag N F (by lia)]
        dsimp only [H_diag]; rw [map_add, H2_def, MvPowerSeries.coeff_smul, coeff_mu]
        rcases eq_or_ne m 0 with rfl | h1
        · have hS0 : MvPowerSeries.coeff (toFinsupp (0, 0)) S_diag = 0 :=
            hasOrder_iff.mp hS4 (0, 0) (by lia)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), mul_zero, zero_add, hS0,
            mul_zero, PowerSeries.coeff_zero_eq_constantCoeff, hF0, sub_zero]
        · rcases eq_or_ne m 1 with rfl | h2
          · have hS1 : MvPowerSeries.coeff (toFinsupp (1, 1)) S_diag = 0 :=
              hasOrder_iff.mp hS4 (1, 1) (by lia)
            rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, hS1, add_zero,
              show c * cInv = 1 by dsimp only [c, cInv]; exact inv_mul_cancel₀ hpi,
              hF1, sub_self]
          · have hmu0 : (if (m, m) = (1, 1) then (1 : ℂ) else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h) h2
            rw [hmu0, mul_zero, zero_add]; dsimp only [F]
            rw [diagNormalSeries_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]; dsimp only [c]; ring
      · rw [coeff_evalDiag_of_ne N F hne, sub_zero]; dsimp only [H_diag]
        rw [map_add, H2_def, MvPowerSeries.coeff_smul, coeff_mu,
          ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h |>.trans
            (congrArg Prod.snd h).symm) hne, mul_zero, zero_add, hSdiag α hne, mul_zero]
    let G_uni : PowerSeries ℂ :=
      ∑ d ∈ Finset.Icc 1 N, PowerSeries.C (pCoeff H d) * PowerSeries.X ^ (d + 1)
    have hsub : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero' hF0
    have hG_uni_subst : G_uni.subst F =
        ∑ d ∈ Finset.Icc 1 N, pCoeff H d • (F ^ (d + 1)) := by
      rw [← PowerSeries.coe_substAlgHom hsub]; dsimp only [G_uni]; rw [map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_mul, map_pow, PowerSeries.substAlgHom_X, ← PowerSeries.algebraMap_eq,
        AlgHom.commutes, PowerSeries.algebraMap_eq, ← PowerSeries.smul_eq_C_mul]
    have hcG_eval : HasOrder (N + 3) (c • G_diag - evalDiag N (G_uni.subst F)) := by
      rw [hG_uni_subst, evalDiag_sum]; dsimp only [G_diag, GPolyAt]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine hasOrder_sum _ _ fun d _ ↦ ?_
      rw [smul_smul, show c * (cInv * pCoeff H d) = pCoeff H d by
        dsimp only [c, cInv]; rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul], evalDiag_smul,
        ← smul_sub]
      refine hasOrder_smul _ ?_
      have h1 : HasOrder (N + 3) ((c • H_diag) ^ (d + 1) - (evalDiag N F) ^ (d + 1)) :=
        hasOrder_pow_sub_pow (hasOrder_smul _ hH_diag2)
          (hasOrder_evalDiag_of_constantCoeff_zero N hF0) hcH_eval (d + 1)
      have h2 : HasOrder (N + 3) ((evalDiag N F) ^ (d + 1) - evalDiag N (F ^ (d + 1))) := by
        have h2' := hasOrder_neg (hasOrder_evalDiag_pow N F (d + 1)); rwa [neg_sub] at h2'
      rw [show (c • H_diag) ^ (d + 1) - evalDiag N (F ^ (d + 1)) =
        ((c • H_diag) ^ (d + 1) - (evalDiag N F) ^ (d + 1)) +
          ((evalDiag N F) ^ (d + 1) - evalDiag N (F ^ (d + 1))) by abel]
      exact hasOrder_add h1 h2
    have hdiv : PowerSeries.X ^ (N + 2) ∣ G_uni - (PowerSeries.X - U) := by
      rw [PowerSeries.X_pow_dvd_iff]; intro m hm
      rw [map_sub, map_sub]; dsimp only [G_uni]; rw [map_sum]
      simp_rw [← PowerSeries.smul_eq_C_mul, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      rcases eq_or_ne m 0 with rfl | hm0
      · have hsum0 : ∑ d ∈ Finset.Icc 1 N, (if (0 : ℕ) = d + 1 then pCoeff H d else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by lia
        rw [hsum0, PowerSeries.coeff_zero_X, PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.constantCoeff_substInvOfIsUnit, sub_self, sub_zero]
      · rcases eq_or_ne m 1 with rfl | hm1
        · have hU1 : PowerSeries.coeff 1 U = 1 := by
            rw [PowerSeries.coeff_one_substInvOfIsUnit]
            have hu1 : hunit.unit = 1 := Units.ext (by rw [IsUnit.unit_spec, hF1, Units.val_one])
            rw [hu1, inv_one, Units.val_one]
          have hsum0 : ∑ d ∈ Finset.Icc 1 N, (if (1 : ℕ) = d + 1 then pCoeff H d else 0) = 0 :=
            Finset.sum_eq_zero fun d hd ↦ ite_eq_right_iff.mpr fun h ↦ by
              have := (Finset.mem_Icc.mp hd).1; lia
          rw [hsum0, PowerSeries.coeff_one_X, hU1, sub_self, sub_zero]
        · obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by lia⟩
          have hd1 : 1 ≤ d := by lia
          have hmem : d ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hd1, by lia⟩
          rw [Finset.sum_eq_single d (fun d' _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd
            (Nat.succ.inj h).symm hne) fun hnot ↦ absurd hmem hnot,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          have hX0 : PowerSeries.coeff (d + 1) (PowerSeries.X : PowerSeries ℂ) = 0 := by
            rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h (by lia)]
          have hUd := radial_inv_coeff_eq_neg_pCoeff M_birk H hgens hS4 hSdiag hrem htower
            hd1 (by lia)
          rw [hX0, zero_sub, hUd, neg_neg, sub_self]
    have hdiv_subst : PowerSeries.X ^ (N + 2) ∣ G_uni.subst F - (F - PowerSeries.X) := by
      have h1 := PowerSeries.X_pow_dvd_subst hF0 hdiv
      have hU_sub : U.subst F = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_left F hF0 hunit
      rwa [PowerSeries.subst_sub hsub, PowerSeries.subst_sub hsub, PowerSeries.subst_X hsub,
        hU_sub] at h1
    have heval_diff : evalDiag N (G_uni.subst F) = evalDiag N F - mu (1, 1) := by
      have h0 := evalDiag_eq_zero_of_X_pow_dvd N hdiv_subst
      rwa [evalDiag_sub, evalDiag_sub, evalDiag_X N, sub_eq_zero] at h0
    have hc_diff : HasOrder (N + 3) (c • H_diag - c • G_diag - mu (1, 1)) := by
      rw [show c • H_diag - c • G_diag - mu (1, 1) =
        (c • H_diag - evalDiag N F) - (c • G_diag - evalDiag N (G_uni.subst F)) by
        rw [heval_diff]; abel]
      exact hasOrder_sub hcH_eval hcG_eval
    have hHG_ord : HasOrder (N + 3) (H_diag - G_diag - H2) := by
      have hsm := hasOrder_smul cInv hc_diff
      rwa [smul_sub, smul_sub, smul_smul, smul_smul,
        show cInv * c = 1 by dsimp only [c, cInv]; exact mul_inv_cancel₀ hpi,
        one_smul, one_smul, ← H2_def] at hsm
    have had_H_diag : adJet N H_diag = adJet N G_diag + adJet N H2 := by
      have heq : adJet N H_diag = adJet N (G_diag + H2) := adJet_congr N fun α hα ↦ by
        have h0 := hasOrder_iff.mp hHG_ord α (by lia)
        rw [map_sub, map_sub, sub_eq_zero] at h0
        rw [map_add (MvPowerSeries.coeff (toFinsupp α)) G_diag H2]; linear_combination h0
      rw [heq, adJet_add]
    have had_H_diag_eval : adJet N H_diag = cInv • adJet N (evalDiag N F) := by
      have heq : adJet N H_diag = adJet N (cInv • evalDiag N F) := adJet_congr N fun α hα ↦ by
        have h0 := hasOrder_iff.mp (hasOrder_smul cInv hcH_eval) α (by lia)
        rwa [smul_sub, smul_smul,
          show cInv * c = 1 by dsimp only [c, cInv]; exact mul_inv_cancel₀ hpi,
          one_smul, map_sub, sub_eq_zero] at h0
      rw [heq, adJet_smul]
    have hcomm_G_H2 : Commute (adJet N G_diag) (adJet N H2) := by
      rw [show adJet N G_diag = adJet N H_diag - adJet N H2 by rw [had_H_diag]; abel,
        had_H_diag_eval]
      exact ((commute_adJet_evalDiag_H2 N F).smul_left cInv).sub_left (Commute.refl _)
    have hexp_diag : NormedSpace.exp (adJet N H_diag) = NormedSpace.exp (adJet N G_diag) := by
      rw [had_H_diag, Matrix.exp_add_of_commute _ _ hcomm_G_H2, exp_adJet_H2_eq_one N, mul_one]
    have hGPoly2 : HasOrder 2 (GPolySeries N H) := by
      dsimp only [GPolySeries]
      refine hasOrder_sum _ _ fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hH2S : HasOrder 2 (c • (H2 + HStar H)) :=
        hasOrder_smul _ (hasOrder_add hasOrder_H2 (hasOrder_mono (by lia) (hasOrder_HStar H)))
      exact hasOrder_smul _ (hasOrder_mono (by lia) (hasOrder_pow hH2S (d + 1)))
    have hHH2 : HasOrder 2 (H2 + HStar H) :=
      hasOrder_add hasOrder_H2 (hasOrder_mono (by lia) (hasOrder_HStar H))
    have hinv : (conjMat N gens)⁻¹ = invConjMat N gens :=
      Matrix.inv_eq_right_inv (conjMat_mul_invConjMat N gens)
    have hunit_mat : IsUnit (conjMat N gens) :=
      ⟨⟨conjMat N gens, invConjMat N gens, conjMat_mul_invConjMat N gens,
        invConjMat_mul_conjMat N gens⟩, rfl⟩
    have hconj1 : conjMat N gens * NormedSpace.exp (adJet N (H2 + HStar H)) * invConjMat N gens =
        conjMat N gens * NormedSpace.exp (adJet N (GPolySeries N H)) * invConjMat N gens := by
      rw [← hinv, ← Matrix.exp_conj (conjMat N gens) (adJet N (H2 + HStar H)) hunit_mat,
        ← Matrix.exp_conj (conjMat N gens) (adJet N (GPolySeries N H)) hunit_mat, hinv,
        ← adJet_foldr_expAdTrunc N M hNM gens hgens hHH2,
        ← adJet_foldr_expAdTrunc N M hNM gens hgens hGPoly2]
      change NormedSpace.exp (adJet N T_H) = NormedSpace.exp (adJet N T_G)
      rw [had_T_H, had_T_G, hexp_diag]
    have hconj2 : NormedSpace.exp (adJet N (H2 + HStar H)) =
        NormedSpace.exp (adJet N (GPolySeries N H)) := by
      have h1 := congrArg (fun X ↦ invConjMat N gens * X * conjMat N gens) hconj1
      simp only [← mul_assoc, invConjMat_mul_conjMat, one_mul] at h1
      simp only [mul_assoc, invConjMat_mul_conjMat, mul_one] at h1
      exact h1
    rw [jetDysonSum_one_eq_exp, ← adJet_add, hconj2]

end Papers.arxiv_2112_15063
