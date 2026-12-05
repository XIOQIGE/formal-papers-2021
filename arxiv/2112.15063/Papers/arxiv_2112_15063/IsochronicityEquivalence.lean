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

public import Papers.arxiv_2112_15063.JetDyson
public import Papers.arxiv_2112_15063.OperatorFactorization

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2112_15063.BirkhoffNormalForm
import Papers.arxiv_2112_15063.ResonantExponentialDeriv

/-!
# Step 8 Equivalence `W = 0 ↔ Isochronicity`, Matrix Exponential Bridge, and §2.7–§2.8 Errata

Formalization of Step 8 (§3, `Prop \ref{prop_p}`) and the §2.1 formal exponential bridge
`W = e^{\widehat H} - 1` of D. Treschev, *Isochronicity in 1 DOF* (`arXiv:2112.15063v1`), together
with genuine-carrier counterexamples for the §2.7–§2.8 errata, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_15063.forall_WComponent_eq_zero_iff_forall_pCoeff_eq_zero`
- `Papers.arxiv_2112_15063.WOp_eq_zero_iff_forall_WComponent_eq_zero`
- `Papers.arxiv_2112_15063.WOp_eq_zero_iff_isochronicityConditions`
- `Papers.arxiv_2112_15063.coeff_WOp_eq_exp_sub_one`
- `Papers.arxiv_2112_15063.WOp_eq_zero_iff_forall_exp_adJet_eq_one`
- `Papers.arxiv_2112_15063.WComponent_diag_two_two_ne_printed`,
  `Papers.arxiv_2112_15063.WComponent_diag_one_one_ne_half_bound`,
  `Papers.arxiv_2112_15063.WComponent_diag_one_one_ne_pos_sigma`,
  `Papers.arxiv_2112_15063.pCoeff_ne_printed_unsigned`,
  `Papers.arxiv_2112_15063.pCoeff_ne_printed_half_upper`,
  `Papers.arxiv_2112_15063.WComponent_neg_coord_ne_zero`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §2.1 (lines 313–326): `coeff_WOp_eq_exp_sub_one`, `WOp_eq_zero_iff_forall_exp_adJet_eq_one`.
- §3 (`Prop \ref{prop_p}`, lines 761–778): `forall_WComponent_eq_zero_iff_forall_pCoeff_eq_zero`,
  `WOp_eq_zero_iff_forall_WComponent_eq_zero`, `WOp_eq_zero_iff_isochronicityConditions`.

## Formalization Notes

See `README.md#formalization-notes` for counterexamples to the printed `1 / n!` omission in
`(Wbnkappa)` and `Prop \ref{lem:sumw}`, the `|b| / 2` bound in `(709)`, the `σ_j ≥ 1` omission
in `Prop \ref{lem:sumw}`, the omitted `(-1)^{s-1}` sign and `d` upper limit in `p_d`, and
the `b ∈ ℤ_+^2` vs `ℤ × ℤ` restriction (`WComponent_neg_coord_ne_zero`).
-/

public section

namespace Papers.arxiv_2112_15063

open Finset

/-! ### 1. Step 8 (`Prop \ref{prop_p}`): Diagonal Extraction and `W = 0` Equivalence -/

private lemma sigmaHat_zero_zero_eq_zero_of_pos (H : ℕ × ℕ → ℂ) {σ : ℕ} (hσ : 1 ≤ σ) :
    sigmaHat H (0, 0) σ = 0 := by
  rw [sigmaHat_of_ne_zero H (0, 0) (by lia)]
  suffices h : shiftedTupleSet (0, 0) σ = ∅ by simp [h]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro β hβ
  obtain ⟨h3, htot⟩ := mem_shiftedTupleSet_iff.mp hβ
  have hge : (σ : ℤ) ≤ ∑ j : Fin σ, ((((β j).1 : ℤ) - 1) + (((β j).2 : ℤ) - 1)) := by
    calc
      (σ : ℤ) = ∑ _j : Fin σ, (1 : ℤ) := by simp
      _ ≤ ∑ j : Fin σ, ((((β j).1 : ℤ) - 1) + (((β j).2 : ℤ) - 1)) :=
        Finset.sum_le_sum fun j _ ↦ by have := isHigherOrderTuple_iff.mp h3 j; lia
  have h1 := congrArg Prod.fst htot
  have h2 := congrArg Prod.snd htot
  simp only [shiftedTotal_apply] at h1 h2
  rw [Finset.sum_add_distrib] at hge
  lia

private lemma sigmaHat_ne_zero_total_ge {H : ℕ × ℕ → ℂ} {u : ℤ × ℤ} {σ : ℕ}
    (h : sigmaHat H u σ ≠ 0) : (σ : ℤ) ≤ u.1 + u.2 := by
  cases σ with
  | zero =>
    by_contra hlt
    have hu : u ≠ (0, 0) := fun heq ↦ by subst heq; simp at hlt
    exact h (sigmaHat_zero_of_ne H hu)
  | succ m =>
    rw [sigmaHat_of_ne_zero H u (Nat.succ_ne_zero m), mul_ne_zero_iff] at h
    have hne : shiftedTupleSet u (m + 1) ≠ ∅ := fun he ↦ h.2 (by rw [he, Finset.sum_empty])
    obtain ⟨β, hβ⟩ := Finset.nonempty_of_ne_empty hne
    obtain ⟨h3, htot⟩ := mem_shiftedTupleSet_iff.mp hβ
    have hsum : (m + 1 : ℤ) ≤ ∑ j : Fin (m + 1),
        ((((β j).1 : ℤ) - 1) + (((β j).2 : ℤ) - 1)) := by
      calc
        (m + 1 : ℤ) = ∑ _j : Fin (m + 1), (1 : ℤ) := by simp
        _ ≤ ∑ j : Fin (m + 1), ((((β j).1 : ℤ) - 1) + (((β j).2 : ℤ) - 1)) :=
          Finset.sum_le_sum fun j _ ↦ by have := isHigherOrderTuple_iff.mp h3 j; lia
    have h1 := congrArg Prod.fst htot
    have h2 := congrArg Prod.snd htot
    simp only [shiftedTotal_apply] at h1 h2
    rw [Finset.sum_add_distrib] at hsum
    lia

private lemma WComponent_diag_eq_of_prev_zero (H : ℕ × ℕ → ℂ) {d : ℕ} (hd : 1 ≤ d)
    (hprev : ∀ d' ∈ Finset.Ico 1 d, pCoeff H d' = 0) :
    WComponent H ((d : ℤ), (d : ℤ)) =
      (((2 * Real.pi : ℝ) : ℂ) * pCoeff H d) • adHam (mu (d + 1, d + 1)) := by
  rw [WComponent_eq_sum_pCoeff H ((d : ℤ), (d : ℤ))]
  have htoNat : ((d : ℤ) + (d : ℤ)).toNat = 2 * d := by lia
  rw [htoNat]
  have h1mem : 1 ∈ Finset.Icc 1 (2 * d) := Finset.mem_Icc.mpr ⟨le_rfl, by lia⟩
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hrest_n :
      ∑ n ∈ (Finset.Icc 1 (2 * d)).erase 1, ((Nat.factorial n : ℂ)⁻¹) •
        ∑ bVec ∈ blockShiftBox (2 * d) n ((d : ℤ), (d : ℤ)),
          (∏ s : Fin n, ∑ d' ∈ Finset.Icc 1 (((bVec s).1 + (bVec s).2).toNat / 2),
            ∑ σ ∈ Finset.Icc 0 (d' + 1),
              ((2 * Real.pi : ℝ) : ℂ) * ((d' + 1).choose σ : ℂ) *
                sigmaHat H (bVec s - ((d' : ℤ), (d' : ℤ))) σ * pCoeff H d') •
            (symmOp fun s : Fin n ↦ adHam (muShifted (bVec s))) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    obtain ⟨hne1, hnm⟩ := Finset.mem_erase.mp hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hnm).1; lia
    suffices hsum0 :
        ∑ bVec ∈ blockShiftBox (2 * d) n ((d : ℤ), (d : ℤ)),
          (∏ s : Fin n, ∑ d' ∈ Finset.Icc 1 (((bVec s).1 + (bVec s).2).toNat / 2),
            ∑ σ ∈ Finset.Icc 0 (d' + 1),
              ((2 * Real.pi : ℝ) : ℂ) * ((d' + 1).choose σ : ℂ) *
                sigmaHat H (bVec s - ((d' : ℤ), (d' : ℤ))) σ * pCoeff H d') •
            (symmOp fun s : Fin n ↦ adHam (muShifted (bVec s))) = 0 by
      rw [hsum0, smul_zero]
    refine Finset.sum_eq_zero fun bVec hbVec ↦ ?_
    have hbVec_sum := (mem_blockShiftBox_iff.mp hbVec).2
    by_cases hzero : ∃ s : Fin n,
        ∑ d' ∈ Finset.Icc 1 (((bVec s).1 + (bVec s).2).toNat / 2),
          ∑ σ ∈ Finset.Icc 0 (d' + 1),
            ((2 * Real.pi : ℝ) : ℂ) * ((d' + 1).choose σ : ℂ) *
              sigmaHat H (bVec s - ((d' : ℤ), (d' : ℤ))) σ * pCoeff H d' = 0
    · obtain ⟨s, hs⟩ := hzero
      rw [Finset.prod_eq_zero (Finset.mem_univ s) hs, zero_smul]
    · exfalso
      push Not at hzero
      have hge_s : ∀ s : Fin n, 2 * (d : ℤ) ≤ (bVec s).1 + (bVec s).2 := fun s ↦ by
        obtain ⟨d', hd', hsumd'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hzero s)
        obtain ⟨σ, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumd'
        have hd'1 : 1 ≤ d' := (Finset.mem_Icc.mp hd').1
        have hp_nz : pCoeff H d' ≠ 0 := right_ne_zero_of_mul hterm
        have hd_le : d ≤ d' := by
          by_contra hlt
          exact hp_nz (hprev d' (Finset.mem_Ico.mpr ⟨hd'1, by lia⟩))
        have hsig_nz : sigmaHat H (bVec s - ((d' : ℤ), (d' : ℤ))) σ ≠ 0 :=
          right_ne_zero_of_mul (left_ne_zero_of_mul hterm)
        have hge := sigmaHat_ne_zero_total_ge hsig_nz
        simp only [Prod.fst_sub, Prod.snd_sub] at hge
        lia
      have htot : (2 * (n : ℤ) * (d : ℤ)) ≤ (2 * (d : ℤ)) := by
        have h1 := congrArg Prod.fst hbVec_sum
        have h2 := congrArg Prod.snd hbVec_sum
        simp only [Prod.fst_sum, Prod.snd_sum] at h1 h2
        calc
          (2 * (n : ℤ) * (d : ℤ)) = ∑ _s : Fin n, (2 * (d : ℤ)) := by simp; ring
          _ ≤ ∑ s : Fin n, ((bVec s).1 + (bVec s).2) := Finset.sum_le_sum fun s _ ↦ hge_s s
          _ = 2 * (d : ℤ) := by rw [Finset.sum_add_distrib, h1, h2]; ring
      nlinarith [show (2 : ℤ) ≤ (n : ℤ) by exact_mod_cast hn2,
        show (1 : ℤ) ≤ (d : ℤ) by exact_mod_cast hd]
  rw [hrest_n, add_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  let constDiag : Fin 1 → ℤ × ℤ := fun _ ↦ ((d : ℤ), (d : ℤ))
  have hbox1 : blockShiftBox (2 * d) 1 ((d : ℤ), (d : ℤ)) = {constDiag} := by
    ext bVec
    rw [mem_blockShiftBox_iff, Finset.mem_singleton]
    constructor
    · intro ⟨_, hsum⟩
      funext s; fin_cases s; simpa [constDiag] using hsum
    · rintro rfl
      refine ⟨fun _ ↦ ?_, by simp [constDiag]⟩
      refine ⟨by lia, by lia, by lia, by lia⟩
  rw [hbox1, Finset.sum_singleton, Fintype.prod_unique]
  have hdiv : (((d : ℤ) + (d : ℤ)).toNat / 2) = d := by lia
  rw [hdiv]
  have hd_mem : d ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hd, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ hd_mem]
  have hprev_sum :
      ∑ d' ∈ (Finset.Icc 1 d).erase d, ∑ σ ∈ Finset.Icc 0 (d' + 1),
        ((2 * Real.pi : ℝ) : ℂ) * ((d' + 1).choose σ : ℂ) *
          sigmaHat H (constDiag 0 - ((d' : ℤ), (d' : ℤ))) σ * pCoeff H d' = 0 := by
    refine Finset.sum_eq_zero fun d' hd' ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd'
    have hd'1 := (Finset.mem_Icc.mp hm).1
    have hd'lt : d' < d := lt_of_le_of_ne (Finset.mem_Icc.mp hm).2 hne
    rw [hprev d' (Finset.mem_Ico.mpr ⟨hd'1, hd'lt⟩), mul_zero]
  rw [hprev_sum, add_zero]
  have h0mem : (0 : ℕ) ∈ Finset.Icc 0 (d + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by lia⟩
  rw [← Finset.add_sum_erase _ _ h0mem]
  have hsig_rest :
      ∑ σ ∈ (Finset.Icc 0 (d + 1)).erase 0,
        ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
          sigmaHat H (constDiag 0 - ((d : ℤ), (d : ℤ))) σ * pCoeff H d = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hσ1 : 1 ≤ σ := by have := (Finset.mem_erase.mp hσ).1; lia
    have hsub0 : constDiag 0 - ((d : ℤ), (d : ℤ)) = (0, 0) := sub_self _
    rw [hsub0, sigmaHat_zero_zero_eq_zero_of_pos H hσ1, mul_zero, zero_mul]
  rw [hsig_rest, add_zero]
  have hsub0 : constDiag 0 - ((d : ℤ), (d : ℤ)) = (0, 0) := sub_self _
  rw [hsub0, Nat.choose_zero_right, Nat.cast_one, sigmaHat_zero_zero, mul_one, mul_one, symmOp_one]
  congr 1
  simp [constDiag, muShifted_nat]

private lemma adHam_mu_diag_apply_mu_one_zero (d : ℕ) :
    adHam (mu (d + 1, d + 1)) (mu (1, 0)) =
      (Complex.I * ((d + 1 : ℕ) : ℂ)) • mu (d + 1, d) := by
  rw [adHam_apply, poissonBracket_mu]
  congr 1
  push_cast; ring

/-- **Step 8 (`Prop \ref{prop_p}`).** Vanishing of every homogeneous component `W^b` (`b : ℤ × ℤ`)
is equivalent to `p_d = 0` for every `d ≥ 1`. -/
theorem forall_WComponent_eq_zero_iff_forall_pCoeff_eq_zero (H : ℕ × ℕ → ℂ) :
    (∀ b : ℤ × ℤ, WComponent H b = 0) ↔ ∀ d ≥ 1, pCoeff H d = 0 := by
  constructor
  · intro hW d hd
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      have hprev : ∀ d' ∈ Finset.Ico 1 d, pCoeff H d' = 0 := fun d' hd' ↦
        ih d' (Finset.mem_Ico.mp hd').2 (Finset.mem_Ico.mp hd').1
      have hdiag := WComponent_diag_eq_of_prev_zero H hd hprev
      have h0 : WComponent H ((d : ℤ), (d : ℤ)) (mu (1, 0)) = 0 := by
        rw [hW ((d : ℤ), (d : ℤ)), LinearMap.zero_apply]
      rw [hdiag, LinearMap.smul_apply, adHam_mu_diag_apply_mu_one_zero, smul_smul] at h0
      have hc := congrArg (MvPowerSeries.coeff (toFinsupp (d + 1, d))) h0
      rw [MvPowerSeries.coeff_smul, coeff_mu, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
        map_zero] at hc
      have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right
        (mul_ne_zero Complex.I_ne_zero hd1))).resolve_left hpi
  · intro hp b
    by_cases hb : b.1 + b.2 ≤ 0
    · exact WComponent_of_nonpos H hb
    · rw [WComponent_eq_sum_pCoeff H b]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      suffices hsum0 :
          ∑ bVec ∈ blockShiftBox (b.1 + b.2).toNat n b,
            (∏ s : Fin n, ∑ d ∈ Finset.Icc 1 (((bVec s).1 + (bVec s).2).toNat / 2),
              ∑ σ ∈ Finset.Icc 0 (d + 1),
                ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
                  sigmaHat H (bVec s - ((d : ℤ), (d : ℤ))) σ * pCoeff H d) •
              (symmOp fun s : Fin n ↦ adHam (muShifted (bVec s))) = 0 by
        rw [hsum0, smul_zero]
      refine Finset.sum_eq_zero fun bVec _ ↦ ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, by lia⟩) (Finset.sum_eq_zero fun d hd ↦
        Finset.sum_eq_zero fun σ _ ↦ by rw [hp d (Finset.mem_Icc.mp hd).1, mul_zero]), zero_smul]

/-! ### 2. Full `WOp H = 0` Equivalence and `exp (adJet N (H2 + HStar H))` Bridge -/

private lemma coeff_adHam_mu_shift_local {β : ℕ × ℕ} {ψ : MvPowerSeries (Fin 2) ℂ}
    {γ : ℕ × ℕ} (hc : MvPowerSeries.coeff (toFinsupp γ) (adHam (mu β) ψ) ≠ 0) :
    ∃ e : ℕ × ℕ,
      MvPowerSeries.coeff (toFinsupp e) ψ ≠ 0 ∧
      ((β.1 : ℤ) - 1 + (e.1 : ℤ) = (γ.1 : ℤ) ∧
       (β.2 : ℤ) - 1 + (e.2 : ℤ) = (γ.2 : ℤ)) := by
  have hsub1 : ∀ a b : ℕ, 1 ≤ a → ((toFinsupp γ - toFinsupp (a - 1, b)) : Fin 2 →₀ ℕ) =
      toFinsupp (γ.1 + 1 - a, γ.2 - b) := fun a b ha ↦ by
    ext i; fin_cases i
    · simp [Finsupp.tsub_apply, toFinsupp_apply_zero]; lia
    · simp [Finsupp.tsub_apply, toFinsupp_apply_one]
  have hsub2 : ∀ a b : ℕ, 1 ≤ b → ((toFinsupp γ - toFinsupp (a, b - 1)) : Fin 2 →₀ ℕ) =
      toFinsupp (γ.1 - a, γ.2 + 1 - b) := fun a b hb ↦ by
    ext i; fin_cases i
    · simp [Finsupp.tsub_apply, toFinsupp_apply_zero]
    · simp [Finsupp.tsub_apply, toFinsupp_apply_one]; lia
  have hp0 : MvPowerSeries.pderiv (0 : Fin 2) (mu β) =
      (β.1 : ℂ) • MvPowerSeries.monomial (toFinsupp (β.1 - 1, β.2)) (1 : ℂ) := by
    ext d; rw [← toFinsupp_of_apply d, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_smul,
      MvPowerSeries.coeff_monomial]
    simp only [toFinsupp_injective.eq_iff]
    have hsum : toFinsupp (d 0, d 1) + Finsupp.single (0 : Fin 2) 1 =
        toFinsupp (d 0 + 1, d 1) := by ext i; fin_cases i <;> simp [toFinsupp_def]
    rw [hsum, coeff_mu]
    rcases β with ⟨b1, b2⟩
    cases b1 with
    | zero => simp
    | succ n =>
      rcases eq_or_ne (d 0, d 1) (n, b2) with heq | hne
      · rcases Prod.mk.inj heq with ⟨h1, h2⟩; simp [h1, h2]
      · have h' : (d 0 + 1, d 1) ≠ (n + 1, b2) :=
          fun hc' ↦ hne (Prod.ext (by lia) (Prod.mk.inj hc').2)
        have h'' : ¬(d 0 = n ∧ d 1 = b2) := fun hc' ↦ hne (Prod.ext hc'.1 hc'.2)
        simp [h', h'']
  have hp1 : MvPowerSeries.pderiv (1 : Fin 2) (mu β) =
      (β.2 : ℂ) • MvPowerSeries.monomial (toFinsupp (β.1, β.2 - 1)) (1 : ℂ) := by
    ext d; rw [← toFinsupp_of_apply d, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_smul,
      MvPowerSeries.coeff_monomial]
    simp only [toFinsupp_injective.eq_iff]
    have hsum : toFinsupp (d 0, d 1) + Finsupp.single (1 : Fin 2) 1 =
        toFinsupp (d 0, d 1 + 1) := by ext i; fin_cases i <;> simp [toFinsupp_def]
    rw [hsum, coeff_mu]
    rcases β with ⟨b1, b2⟩
    cases b2 with
    | zero => simp
    | succ n =>
      rcases eq_or_ne (d 0, d 1) (b1, n) with heq | hne
      · rcases Prod.mk.inj heq with ⟨h1, h2⟩; simp [h1, h2]
      · have h' : (d 0, d 1 + 1) ≠ (b1, n + 1) :=
          fun hc' ↦ hne (Prod.ext (Prod.mk.inj hc').1 (by lia))
        have h'' : ¬(d 0 = b1 ∧ d 1 = n) := fun hc' ↦ hne (Prod.ext hc'.1 hc'.2)
        simp [h', h'']
  rw [adHam_apply, poissonBracket_def, MvPowerSeries.coeff_smul, map_sub, hp0, hp1,
    Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, MvPowerSeries.coeff_smul,
    MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_monomial_mul] at hc
  have h12 :
      (1 ≤ β.2 ∧ (if toFinsupp (β.1, β.2 - 1) ≤ toFinsupp γ then
        (1 : ℂ) * MvPowerSeries.coeff (toFinsupp γ - toFinsupp (β.1, β.2 - 1))
          (MvPowerSeries.pderiv (0 : Fin 2) ψ) else 0) ≠ 0) ∨
      (1 ≤ β.1 ∧ (if toFinsupp (β.1 - 1, β.2) ≤ toFinsupp γ then
        (1 : ℂ) * MvPowerSeries.coeff (toFinsupp γ - toFinsupp (β.1 - 1, β.2))
          (MvPowerSeries.pderiv (1 : Fin 2) ψ) else 0) ≠ 0) := by
    by_contra! hab
    apply hc
    have ht1 : (β.2 : ℂ) * (if toFinsupp (β.1, β.2 - 1) ≤ toFinsupp γ then
        (1 : ℂ) * MvPowerSeries.coeff (toFinsupp γ - toFinsupp (β.1, β.2 - 1))
          (MvPowerSeries.pderiv (0 : Fin 2) ψ) else 0) = 0 := by
      by_cases h : 1 ≤ β.2
      · rw [hab.1 h, mul_zero]
      · simp [show β.2 = 0 by lia]
    have ht2 : (β.1 : ℂ) * (if toFinsupp (β.1 - 1, β.2) ≤ toFinsupp γ then
        (1 : ℂ) * MvPowerSeries.coeff (toFinsupp γ - toFinsupp (β.1 - 1, β.2))
          (MvPowerSeries.pderiv (1 : Fin 2) ψ) else 0) = 0 := by
      by_cases h : 1 ≤ β.1
      · rw [hab.2 h, mul_zero]
      · simp [show β.1 = 0 by lia]
    simp only [ht1, ht2, sub_self, mul_zero]
  rcases h12 with ⟨hpos, ht⟩ | ⟨hpos, ht⟩
  · split_ifs at ht with hle
    · rw [hsub2 β.1 β.2 hpos, one_mul] at ht
      have h0 := hle 0; have h1 := hle 1
      simp only [toFinsupp_apply_zero, toFinsupp_apply_one] at h0 h1
      refine ⟨(γ.1 - β.1 + 1, γ.2 + 1 - β.2), ?_, by lia, by lia⟩
      intro hc0; apply ht
      rw [MvPowerSeries.coeff_pderiv, show toFinsupp (γ.1 - β.1, γ.2 + 1 - β.2) +
          Finsupp.single (0 : Fin 2) 1 = toFinsupp (γ.1 - β.1 + 1, γ.2 + 1 - β.2) by
        ext i; fin_cases i <;> simp [toFinsupp_def], hc0, zero_mul]
    · exact absurd rfl ht
  · split_ifs at ht with hle
    · rw [hsub1 β.1 β.2 hpos, one_mul] at ht
      have h0 := hle 0; have h1 := hle 1
      simp only [toFinsupp_apply_zero, toFinsupp_apply_one] at h0 h1
      refine ⟨(γ.1 + 1 - β.1, γ.2 - β.2 + 1), ?_, by lia, by lia⟩
      intro hc0; apply ht
      rw [MvPowerSeries.coeff_pderiv, show toFinsupp (γ.1 + 1 - β.1, γ.2 - β.2) +
          Finsupp.single (1 : Fin 2) 1 = toFinsupp (γ.1 + 1 - β.1, γ.2 - β.2 + 1) by
        ext i; fin_cases i <;> simp [toFinsupp_def], hc0, zero_mul]
    · exact absurd rfl ht

private lemma coeff_adHamMuProd_mu_support {k : ℕ} (β : Fin k → ℕ × ℕ) (hβ : IsHigherOrderTuple β)
    (δ γ : ℕ × ℕ)
    (hc : MvPowerSeries.coeff (toFinsupp γ) (adHamMuProd β (mu δ)) ≠ 0) :
    (γ.1 : ℤ) = (δ.1 : ℤ) + (shiftedTotal β).1 ∧
    (γ.2 : ℤ) = (δ.2 : ℤ) + (shiftedTotal β).2 ∧
    k ≤ γ.1 + γ.2 ∧
    (∀ j : Fin k, (β j).1 + (β j).2 ≤ γ.1 + γ.2 + 2) ∧
    shiftedTotal β ∈ activeShiftBox (toFinsupp γ) := by
  have hcore : ∀ (m : ℕ) (β : Fin m → ℕ × ℕ), IsHigherOrderTuple β → ∀ γ : ℕ × ℕ,
      MvPowerSeries.coeff (toFinsupp γ) (adHamMuProd β (mu δ)) ≠ 0 →
      (γ.1 : ℤ) = (δ.1 : ℤ) + (shiftedTotal β).1 ∧
      (γ.2 : ℤ) = (δ.2 : ℤ) + (shiftedTotal β).2 ∧
      m ≤ γ.1 + γ.2 ∧
      (∀ j : Fin m, (β j).1 + (β j).2 ≤ γ.1 + γ.2 + 2) := by
    intro m
    induction m with
    | zero =>
      intro β _ γ hc
      rw [adHamMuProd_zero, one_apply_eq_self, coeff_mu] at hc
      have heq : γ = δ := by by_contra hne; simp [hne] at hc
      subst heq
      simp [shiftedTotal_apply]
    | succ m ih =>
      intro β hβ' γ hc
      rw [isHigherOrderTuple_iff] at hβ'
      rw [adHamMuProd_succ, mul_apply_eq_comp] at hc
      obtain ⟨e, he, h1, h2⟩ := coeff_adHam_mu_shift_local hc
      obtain ⟨ih1, ih2, ih_m, ih_all⟩ :=
        ih (fun j ↦ β j.succ) (isHigherOrderTuple_iff.mpr fun j ↦ hβ' j.succ) e he
      have h0_deg := hβ' 0
      simp only [shiftedTotal_apply] at ih1 ih2
      have htot_eq1 : (γ.1 : ℤ) = (δ.1 : ℤ) + (shiftedTotal β).1 := by
        rw [shiftedTotal_apply]; dsimp only; rw [Fin.sum_univ_succ]; lia
      have htot_eq2 : (γ.2 : ℤ) = (δ.2 : ℤ) + (shiftedTotal β).2 := by
        rw [shiftedTotal_apply]; dsimp only; rw [Fin.sum_univ_succ]; lia
      have he_lt : e.1 + e.2 + 1 ≤ γ.1 + γ.2 := by lia
      refine ⟨htot_eq1, htot_eq2, by lia, Fin.cases (by lia) fun j ↦ ?_⟩
      exact (ih_all j).trans (by lia)
  obtain ⟨h1, h2, hk, hall⟩ := hcore k β hβ γ hc
  refine ⟨h1, h2, hk, hall, mem_activeShiftBox_iff.mpr ?_⟩
  have hlow1 : -((k : ℕ) : ℤ) ≤ (shiftedTotal β).1 := by
    rw [shiftedTotal_apply]
    calc
      -((k : ℕ) : ℤ) = ∑ _j : Fin k, (-1 : ℤ) := by simp
      _ ≤ ∑ j : Fin k, (((β j).1 : ℤ) - 1) := Finset.sum_le_sum fun j _ ↦ by lia
  have hlow2 : -((k : ℕ) : ℤ) ≤ (shiftedTotal β).2 := by
    rw [shiftedTotal_apply]
    calc
      -((k : ℕ) : ℤ) = ∑ _j : Fin k, (-1 : ℤ) := by simp
      _ ≤ ∑ j : Fin k, (((β j).2 : ℤ) - 1) := Finset.sum_le_sum fun j _ ↦ by lia
  simp only [toFinsupp_apply_zero, toFinsupp_apply_one]
  exact ⟨by lia, by lia, by lia, by lia⟩

private lemma coeff_WComponent_mu_ne_zero (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (δ γ : ℕ × ℕ)
    (hc : MvPowerSeries.coeff (toFinsupp γ) (WComponent H b (mu δ)) ≠ 0) :
    b = ((γ.1 : ℤ) - (δ.1 : ℤ), (γ.2 : ℤ) - (δ.2 : ℤ)) ∧
    b ∈ activeShiftBox (toFinsupp γ) := by
  by_cases hb : b.1 + b.2 ≤ 0
  · rw [WComponent_of_nonpos H hb, LinearMap.zero_apply, map_zero] at hc
    exact absurd rfl hc
  · rw [WComponent_of_pos H (by lia), LinearMap.sum_apply, map_sum] at hc
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [LinearMap.sum_apply, map_sum] at hk
    obtain ⟨β, hβ, hβne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    obtain ⟨h3, htot⟩ := mem_shiftedTupleSet_iff.mp hβ
    rw [LinearMap.smul_apply, phiHatMu_apply, MvPowerSeries.coeff_smul,
      MvPowerSeries.coeff_smul] at hβne
    have had : MvPowerSeries.coeff (toFinsupp γ) (adHamMuProd β (mu δ)) ≠ 0 :=
      right_ne_zero_of_mul (right_ne_zero_of_mul hβne)
    obtain ⟨h1, h2, _, _, hbox⟩ := coeff_adHamMuProd_mu_support β h3 δ γ had
    rw [htot] at h1 h2 hbox
    exact ⟨Prod.ext (by lia) (by lia), hbox⟩

private lemma coeff_WComponent_congr_of_hasOrder (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (γ : ℕ × ℕ)
    {φ : MvPowerSeries (Fin 2) ℂ}
    (hφ : HasOrder (γ.1 + γ.2 + 2 * (b.1 + b.2).toNat + 1) φ) :
    MvPowerSeries.coeff (toFinsupp γ) (WComponent H b φ) = 0 := by
  by_cases hb : b.1 + b.2 ≤ 0
  · rw [WComponent_of_nonpos H hb, LinearMap.zero_apply, map_zero]
  · rw [WComponent_of_pos H (by lia), LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ (b.1 + b.2).toNat := (Finset.mem_Icc.mp hk).2
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [LinearMap.smul_apply, phiHatMu_apply, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul]
    suffices h0 : MvPowerSeries.coeff (toFinsupp γ) (adHamMuProd β φ) = 0 by
      rw [h0, mul_zero, mul_zero]
    have hcore : ∀ (m : ℕ) (c : Fin m → ℕ × ℕ) (e : ℕ × ℕ) (ψ : MvPowerSeries (Fin 2) ℂ),
        HasOrder (e.1 + e.2 + 2 * m + 1) ψ →
        MvPowerSeries.coeff (toFinsupp e) (adHamMuProd c ψ) = 0 := by
      intro m
      induction m with
      | zero =>
        intro c e ψ hψ
        rw [adHamMuProd_zero, one_apply_eq_self]
        exact hasOrder_iff.mp hψ e (by lia)
      | succ m ih =>
        intro c e ψ hψ
        by_contra hc
        rw [adHamMuProd_succ, mul_apply_eq_comp] at hc
        obtain ⟨e', he', h1, h2⟩ := coeff_adHam_mu_shift_local hc
        have he'_le : e'.1 + e'.2 ≤ e.1 + e.2 + 2 := by lia
        exact he' (ih (fun j ↦ c j.succ) e' ψ (hasOrder_mono (by lia) hψ))
    exact hcore k β γ φ (hasOrder_mono (by lia) hφ)

/-- **Step 8 operator equivalence.** `WOp H = 0` holds if and only if every homogeneous component
`WComponent H b` vanishes identically. -/
theorem WOp_eq_zero_iff_forall_WComponent_eq_zero (H : ℕ × ℕ → ℂ) :
    WOp H = 0 ↔ ∀ b : ℤ × ℤ, WComponent H b = 0 := by
  constructor
  · intro hW b
    have hmu : ∀ δ γ : ℕ × ℕ,
        MvPowerSeries.coeff (toFinsupp γ) (WComponent H b (mu δ)) = 0 := fun δ γ ↦ by
      by_cases hmatch : b = ((γ.1 : ℤ) - (δ.1 : ℤ), (γ.2 : ℤ) - (δ.2 : ℤ)) ∧
          b ∈ activeShiftBox (toFinsupp γ)
      · have hW0 : MvPowerSeries.coeff (toFinsupp γ) (WOp H (mu δ)) = 0 := by
          rw [hW, LinearMap.zero_apply, map_zero]
        rw [coeff_WOp] at hW0
        rw [← hW0, Finset.sum_eq_single b]
        · intro b' _ hne
          by_contra hc
          have h' := (coeff_WComponent_mu_ne_zero H b' δ γ hc).1
          exact hne (h'.trans hmatch.1.symm)
        · intro hm
          exact absurd hmatch.2 hm
      · by_contra hc
        exact hmatch (coeff_WComponent_mu_ne_zero H b δ γ hc)
    refine LinearMap.ext fun φ ↦ MvPowerSeries.ext fun d ↦ ?_
    rw [LinearMap.zero_apply]
    suffices h : MvPowerSeries.coeff (toFinsupp (d 0, d 1)) (WComponent H b φ) = 0 by
      simpa [toFinsupp_of_apply] using h
    let γ : ℕ × ℕ := (d 0, d 1)
    let M : ℕ := γ.1 + γ.2 + 2 * (b.1 + b.2).toNat
    let φt : MvPowerSeries (Fin 2) ℂ :=
      ∑ δ ∈ jetFinset M, MvPowerSeries.coeff (toFinsupp δ) φ • mu δ
    have hrem : HasOrder (M + 1) (φ - φt) := hasOrder_iff.mpr fun α hα ↦ by
      rw [map_sub, sub_eq_zero]
      simp only [φt, map_sum, MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single α
          (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
          (fun hm ↦ absurd (mem_jetFinset_iff.mpr (by lia)) hm),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsub : φ = φt + (φ - φt) := (add_sub_cancel _ _).symm
    rw [hsub, map_add, map_add, coeff_WComponent_congr_of_hasOrder H b γ hrem, add_zero]
    simp only [φt, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun δ _ ↦ by rw [hmu δ γ, mul_zero]
  · intro hW
    refine LinearMap.ext fun φ ↦ MvPowerSeries.ext fun d ↦ ?_
    simp only [coeff_WOp, hW, LinearMap.zero_apply, map_zero, Finset.sum_const_zero]

/-- **Step 8 synthesis.** `WOp H = 0` holds if and only if `IsochronicityConditions H` holds. -/
theorem WOp_eq_zero_iff_isochronicityConditions (H : ℕ × ℕ → ℂ) :
    WOp H = 0 ↔ IsochronicityConditions H :=
  (WOp_eq_zero_iff_forall_WComponent_eq_zero H).trans
    ((forall_WComponent_eq_zero_iff_forall_pCoeff_eq_zero H).trans
      (forall_pCoeff_eq_zero_iff H))

/-- **§2.1 Operator-Exponential Formula (`W = e^{\widehat H} - 1`).** On every finite-degree
polynomial jet `JetIdx N`, the matrix entry of `WOp H` equals
`exp (adJet N (H2 + HStar H)) - 1`. -/
theorem coeff_WOp_eq_exp_sub_one (N : ℕ) (H : ℕ × ℕ → ℂ) (γ δ : JetIdx N) :
    MvPowerSeries.coeff (toFinsupp γ.1) (WOp H (mu δ.1)) =
      (NormedSpace.exp (adJet N (H2 + HStar H)) - 1) γ δ := by
  have hγN : γ.1.1 + γ.1.2 ≤ N := mem_jetFinset_iff.mp γ.2
  rw [adJet_add, ← jetDysonSum_one_eq_exp, jetDysonSum_def]
  simp only [add_sub_cancel_left, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [WOp_eq_sum_phiHatMu]
  simp only [toFinsupp_apply_zero, toFinsupp_apply_one]
  let S₁ (k : ℕ) : Finset (Fin k → ℕ × ℕ) :=
    (Fintype.piFinset fun _ : Fin k ↦
      Finset.Iic (2 * (γ.1.1 + γ.1.2) + 2) ×ˢ Finset.Iic (2 * (γ.1.1 + γ.1.2) + 2)).filter
      fun β ↦ (∀ j : Fin k, 3 ≤ (β j).1 + (β j).2) ∧
        shiftedTotal β ∈ activeShiftBox (toFinsupp γ.1)
  have hmat (k : ℕ) (β : Fin k → ℕ × ℕ) (hβ : IsHigherOrderTuple β) :
      adJetMuProd N β γ δ = MvPowerSeries.coeff (toFinsupp γ.1) (adHamMuProd β (mu δ.1)) := by
    have h2 : ∀ j : Fin k, 2 ≤ (β j).1 + (β j).2 := fun j ↦
      le_trans (by decide : 2 ≤ 3) (isHigherOrderTuple_iff.mp hβ j)
    have hv := congrFun (adJetMuProd_mulVec_projJet N h2 (mu δ.1)) γ
    rw [projJet_apply] at hv
    rw [← hv, Matrix.mulVec, dotProduct]
    symm
    rw [Finset.sum_eq_single δ]
    · simp [projJet_apply, coeff_mu]
    · intro η _ hne
      have hne1 : η.1 ≠ δ.1 := fun h ↦ hne (Subtype.ext h)
      simp [projJet_apply, coeff_mu, hne1]
    · intro hm
      exact absurd (Finset.mem_univ δ) hm
  have hRHS_k : ∀ k ∈ Finset.Icc 1 N,
      (∑ β ∈ jetTupleFinset N k,
        hProd H β * phiIterAux k (fun j ↦ eigenvalue (β j)) 1 * adJetMuProd N β γ δ) =
      ∑ β ∈ jetTupleFinset N k, hProd H β * MvPowerSeries.coeff (toFinsupp γ.1)
        (phiHatMu β (mu δ.1)) := fun k _ ↦ Finset.sum_congr rfl fun β hβ ↦ by
    have h3 : IsHigherOrderTuple β := isHigherOrderTuple_iff.mpr fun j ↦
      (mem_jetPerturbFinset_iff.mp (mem_jetTupleFinset_iff.mp hβ j)).2
    rw [phiHatMu_apply, MvPowerSeries.coeff_smul, ← PhiFunc_def, hmat k β h3]
    ring
  rw [Finset.sum_congr rfl hRHS_k]
  have hinner_eq (k : ℕ) (hk_le : k ≤ γ.1.1 + γ.1.2) :
      ∑ β ∈ S₁ k, hProd H β * MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1)) =
        ∑ β ∈ jetTupleFinset N k,
          hProd H β * MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1)) := by
    let I := (S₁ k) ∩ (jetTupleFinset N k)
    have hI1 : ∑ β ∈ S₁ k, hProd H β * MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1)) =
        ∑ β ∈ I, hProd H β * MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1)) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun β hβ1 hβI ↦ ?_
      by_cases hc0 : MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1)) = 0
      · rw [hc0, mul_zero]
      · exfalso
        rw [phiHatMu_apply, MvPowerSeries.coeff_smul] at hc0
        have h3 : IsHigherOrderTuple β :=
          isHigherOrderTuple_iff.mpr (Finset.mem_filter.mp hβ1).2.1
        obtain ⟨_, _, _, hall, _⟩ :=
          coeff_adHamMuProd_mu_support β h3 δ.1 γ.1 (right_ne_zero_of_mul hc0)
        exact hβI (Finset.mem_inter.mpr ⟨hβ1, mem_jetTupleFinset_iff.mpr fun j ↦
          mem_jetPerturbFinset_iff.mpr ⟨(hall j).trans (by lia),
            isHigherOrderTuple_iff.mp h3 j⟩⟩)
    have hI2 : ∑ β ∈ jetTupleFinset N k,
          hProd H β * MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1)) =
        ∑ β ∈ I, hProd H β * MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1)) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right fun β hβ2 hβI ↦ ?_
      by_cases hc0 : MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1)) = 0
      · rw [hc0, mul_zero]
      · exfalso
        rw [phiHatMu_apply, MvPowerSeries.coeff_smul] at hc0
        have h3 : IsHigherOrderTuple β := isHigherOrderTuple_iff.mpr fun j ↦
          (mem_jetPerturbFinset_iff.mp (mem_jetTupleFinset_iff.mp hβ2 j)).2
        obtain ⟨_, _, _, hall, hbox⟩ :=
          coeff_adHamMuProd_mu_support β h3 δ.1 γ.1 (right_ne_zero_of_mul hc0)
        refine hβI (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_product.mpr
            ⟨Finset.mem_Iic.mpr (by have := hall j; lia),
             Finset.mem_Iic.mpr (by have := hall j; lia)⟩,
            isHigherOrderTuple_iff.mp h3, hbox⟩, hβ2⟩)
    exact hI1.trans hI2.symm
  calc
    ∑ k ∈ Finset.Icc 1 (γ.1.1 + γ.1.2), ∑ β ∈ S₁ k,
        hProd H β * MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1))
      = ∑ k ∈ Finset.Icc 1 (γ.1.1 + γ.1.2), ∑ β ∈ jetTupleFinset N k,
          hProd H β * MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1)) :=
        Finset.sum_congr rfl fun k hk ↦ hinner_eq k (Finset.mem_Icc.mp hk).2
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ β ∈ jetTupleFinset N k,
          hProd H β * MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1)) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hγN) fun k hk1 hk2 ↦ ?_
        refine Finset.sum_eq_zero fun β hβ ↦ ?_
        by_cases hc0 : MvPowerSeries.coeff (toFinsupp γ.1) (phiHatMu β (mu δ.1)) = 0
        · rw [hc0, mul_zero]
        · exfalso
          rw [phiHatMu_apply, MvPowerSeries.coeff_smul] at hc0
          have h3 : IsHigherOrderTuple β := isHigherOrderTuple_iff.mpr fun j ↦
            (mem_jetPerturbFinset_iff.mp (mem_jetTupleFinset_iff.mp hβ j)).2
          obtain ⟨_, _, hkle, _, _⟩ :=
            coeff_adHamMuProd_mu_support β h3 δ.1 γ.1 (right_ne_zero_of_mul hc0)
          exact hk2 (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk1).1, hkle⟩)

/-- **§2.1 Operator-Exponential Equivalence.** `WOp H = 0` holds if and only if the truncated
period-1 flow matrix `exp (adJet N (H2 + HStar H))` equals the identity `1` on `JetIdx N` for all
jet orders `N`. -/
theorem WOp_eq_zero_iff_forall_exp_adJet_eq_one (H : ℕ × ℕ → ℂ) :
    WOp H = 0 ↔ ∀ N : ℕ, NormedSpace.exp (adJet N (H2 + HStar H)) = 1 := by
  constructor
  · intro hW N
    ext γ δ
    rw [← sub_eq_zero]
    change (NormedSpace.exp (adJet N (H2 + HStar H)) - 1) γ δ = 0
    rw [← coeff_WOp_eq_exp_sub_one N H γ δ, hW, LinearMap.zero_apply, map_zero]
  · intro hexp
    have hmu : ∀ δ γ : ℕ × ℕ, MvPowerSeries.coeff (toFinsupp γ) (WOp H (mu δ)) = 0 := fun δ γ ↦ by
      let N : ℕ := γ.1 + γ.2 + δ.1 + δ.2
      let γIdx : JetIdx N := ⟨γ, mem_jetFinset_iff.mpr (by lia)⟩
      let δIdx : JetIdx N := ⟨δ, mem_jetFinset_iff.mpr (by lia)⟩
      rw [show γ = γIdx.1 from rfl, show δ = δIdx.1 from rfl,
        coeff_WOp_eq_exp_sub_one N H γIdx δIdx, hexp N, sub_self, Matrix.zero_apply]
    refine LinearMap.ext fun φ ↦ MvPowerSeries.ext fun d ↦ ?_
    suffices h : MvPowerSeries.coeff (toFinsupp (d 0, d 1)) (WOp H φ) = 0 by
      simpa [toFinsupp_of_apply] using h
    rw [coeff_WOp]
    let γ : ℕ × ℕ := (d 0, d 1)
    let M : ℕ := 5 * (γ.1 + γ.2)
    let φt : MvPowerSeries (Fin 2) ℂ :=
      ∑ δ ∈ jetFinset M, MvPowerSeries.coeff (toFinsupp δ) φ • mu δ
    have hrem : HasOrder (M + 1) (φ - φt) := hasOrder_iff.mpr fun α hα ↦ by
      rw [map_sub, sub_eq_zero]
      simp only [φt, map_sum, MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single α
          (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
          (fun hm ↦ absurd (mem_jetFinset_iff.mpr (by lia)) hm),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsub : φ = φt + (φ - φt) := (add_sub_cancel _ _).symm
    have hrem_zero : ∑ b ∈ activeShiftBox (toFinsupp γ),
        MvPowerSeries.coeff (toFinsupp γ) (WComponent H b (φ - φt)) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ coeff_WComponent_congr_of_hasOrder H b γ ?_
      have hbox := mem_activeShiftBox_iff.mp hb
      simp only [toFinsupp_apply_zero, toFinsupp_apply_one] at hbox
      exact hasOrder_mono (by dsimp only [M]; lia) hrem
    have htrunc_zero : ∑ b ∈ activeShiftBox (toFinsupp γ),
        MvPowerSeries.coeff (toFinsupp γ) (WComponent H b φt) = 0 := by
      simp only [φt, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun δ _ ↦ ?_
      rw [← Finset.mul_sum, ← coeff_WOp, hmu δ γ, mul_zero]
    rw [hsub]
    simp only [map_add, Finset.sum_add_distrib]
    rw [htrunc_zero, hrem_zero, add_zero]

/-! ### 3. §2.7–§2.8 Errata Counterexamples -/

/-- Taylor coefficient family of the pure diagonal quartic perturbation `H = 2π z z̄ + z^2 z̄^2`.
-/
noncomputable def quarticDiagCoeff : ℕ × ℕ → ℂ :=
  fun α ↦ if α = (2, 2) then 1 else 0

/-- Definitional equation for `quarticDiagCoeff`. -/
theorem quarticDiagCoeff_def :
    quarticDiagCoeff = fun α : ℕ × ℕ ↦ if α = (2, 2) then (1 : ℂ) else 0 := by rfl

/-- Evaluation formula for `quarticDiagCoeff`. -/
@[simp]
theorem quarticDiagCoeff_apply (α : ℕ × ℕ) :
    quarticDiagCoeff α = if α = (2, 2) then 1 else 0 := by rfl

/-- Taylor coefficient family of the anti-diagonal cubic perturbation
`H = 2π z z̄ + z^3 + z̄^3`. -/
noncomputable def cubicAntiDiagCoeff : ℕ × ℕ → ℂ :=
  fun α ↦ if α = (3, 0) ∨ α = (0, 3) then 1 else 0

/-- Definitional equation for `cubicAntiDiagCoeff`. -/
theorem cubicAntiDiagCoeff_def :
    cubicAntiDiagCoeff = fun α : ℕ × ℕ ↦ if α = (3, 0) ∨ α = (0, 3) then (1 : ℂ) else 0 := by rfl

/-- Evaluation formula for `cubicAntiDiagCoeff`. -/
@[simp]
theorem cubicAntiDiagCoeff_apply (α : ℕ × ℕ) :
    cubicAntiDiagCoeff α = if α = (3, 0) ∨ α = (0, 3) then 1 else 0 := by rfl

private lemma shiftedTupleSet_two_two_quarticDiag {k : ℕ} {β : Fin k → ℕ × ℕ}
    (hβ : β ∈ shiftedTupleSet (2, 2) k) (hprod : hProd quarticDiagCoeff β ≠ 0) :
    k = 2 ∧ β = fun _ ↦ (2, 2) := by
  have hall : ∀ j : Fin k, β j = (2, 2) := fun j ↦ by
    by_contra hne
    apply hprod
    rw [hProd_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [quarticDiagCoeff, hne])
  have htot := (mem_shiftedTupleSet_iff.mp hβ).2
  have h1 := congrArg Prod.fst htot
  simp only [shiftedTotal_apply, hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have hk : k = 2 := by lia
  exact ⟨hk, funext hall⟩

private lemma phiFunc_zero_two : PhiFunc (0 : Fin 2 → ℂ) = 1 / 2 := by
  rw [PhiFunc_def, phiIterAux_succ]
  have h1 : ∀ t : ℝ, Complex.exp ((t : ℂ) * (0 : Fin 2 → ℂ) (Fin.last 1)) *
      phiIterAux 1 (Fin.init (0 : Fin 2 → ℂ)) t = (t : ℂ) := fun t ↦ by
    rw [Pi.zero_apply, mul_zero, Complex.exp_zero, one_mul, phiIterAux_succ]
    simp [Fin.init, phiIterAux_zero]
  simp_rw [h1]
  have h2x : ∫ x in (0 : ℝ)..1, (2 : ℝ) * x = 1 ^ 2 - 0 ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hasDerivAt_pow 2 x).congr_deriv (by simp))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  have hint : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
    have hmul : (2 : ℝ) * ∫ x in (0 : ℝ)..1, x = 1 := by
      rw [← intervalIntegral.integral_const_mul, h2x]
      norm_num
    linarith
  rw [intervalIntegral.integral_ofReal, hint]
  norm_num

/-- **Step 6–7 (`1 / n!`) erratum counterexample.** For `H = z^2 z̄^2` (`b = (2, 2)`),
`WComponent H (2, 2) (μ^{(1,0)}) = (-2) • μ^{(3,2)}`, whereas omitting `(1 / n!)` from
`WSubComponent H (2, 2) 2 2` (or from `Prop \ref{lem:sumw}` at `n = 2`) yields
`(-4) • μ^{(3,2)} ≠ (-2) • μ^{(3,2)}`. -/
theorem WComponent_diag_two_two_ne_printed :
    WComponent quarticDiagCoeff (2, 2) (mu (1, 0)) = (-2 : ℂ) • mu (3, 2) ∧
    ((Nat.factorial 2 : ℂ) • WSubComponent quarticDiagCoeff (2, 2) 2 2) (mu (1, 0)) =
      (-4 : ℂ) • mu (3, 2) ∧
    ((Nat.factorial 2 : ℂ) • WSubComponent quarticDiagCoeff (2, 2) 2 2) (mu (1, 0)) ≠
      WComponent quarticDiagCoeff (2, 2) (mu (1, 0)) := by
  have hW : WComponent quarticDiagCoeff (2, 2) (mu (1, 0)) = (-2 : ℂ) • mu (3, 2) := by
    rw [WComponent_of_pos _ (by decide)]
    have htoNat : ((2 : ℤ) + (2 : ℤ)).toNat = 4 := by decide
    rw [htoNat]
    have h2mem : (2 : ℕ) ∈ Finset.Icc 1 4 := by decide
    rw [← Finset.add_sum_erase _ _ h2mem]
    have hrest : ∑ k ∈ (Finset.Icc 1 4).erase 2, ∑ β ∈ shiftedTupleSet (2, 2) k,
        hProd quarticDiagCoeff β • phiHatMu β = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun β hβ ↦ ?_
      have hne : k ≠ 2 := (Finset.mem_erase.mp hk).1
      by_cases hp0 : hProd quarticDiagCoeff β = 0
      · rw [hp0, zero_smul]
      · exact absurd (shiftedTupleSet_two_two_quarticDiag hβ hp0).1 hne
    rw [hrest, add_zero, LinearMap.sum_apply]
    let β₂ : Fin 2 → ℕ × ℕ := fun _ ↦ (2, 2)
    have hβ₂ : β₂ ∈ shiftedTupleSet (2, 2) 2 :=
      mem_shiftedTupleSet_iff.mpr ⟨isHigherOrderTuple_iff.mpr fun _ ↦ by decide, by
        simp [β₂, shiftedTotal_apply]⟩
    rw [Finset.sum_eq_single β₂]
    · have heig : (fun j : Fin 2 ↦ eigenvalue (β₂ j)) = 0 := funext fun _ ↦ by
        simp [β₂, eigenvalue_apply]
      have had : adHamMuProd β₂ (mu (1, 0)) = (-4 : ℂ) • mu (3, 2) := by
        rw [adHamMuProd_succ, mul_apply_eq_comp]
        have hstep1 : adHamMuProd (fun j : Fin 1 ↦ β₂ j.succ) (mu (1, 0)) =
            (2 * Complex.I) • mu (2, 1) := by
          rw [adHamMuProd_one, adHam_apply, poissonBracket_mu]
          congr 1; push_cast; ring
        rw [hstep1, map_smul, adHam_apply, poissonBracket_mu, smul_smul]
        congr 1
        · simp [β₂]; ring_nf; rw [Complex.I_sq]; ring
      rw [LinearMap.smul_apply, phiHatMu_apply, heig, phiFunc_zero_two, had, hProd_apply]
      simp only [β₂, quarticDiagCoeff, ↓reduceIte, Finset.prod_const_one, smul_smul]
      norm_num
    · intro β hβ hne
      by_cases hp0 : hProd quarticDiagCoeff β = 0
      · rw [LinearMap.smul_apply, hp0, zero_smul]
      · exact absurd (shiftedTupleSet_two_two_quarticDiag hβ hp0).2 hne
    · intro hm; exact absurd hβ₂ hm
  have hSub : WSubComponent quarticDiagCoeff (2, 2) 2 2 (mu (1, 0)) = (-2 : ℂ) • mu (3, 2) := by
    rw [WSubComponent_def, LinearMap.smul_apply]
    have htoNat : ((2 : ℤ) + (2 : ℤ)).toNat = 4 := by decide
    rw [htoNat]
    have hκBox : ((Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc 1 2).filter
        fun κVec ↦ ∑ s : Fin 2, κVec s = 2) = {fun _ ↦ 1} := by
      ext κVec
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton,
        Fin.sum_univ_two]
      constructor
      · rintro ⟨h, hsum⟩
        have h0 := h 0; have h1 := h 1
        funext s; fin_cases s <;> lia
      · rintro rfl; exact ⟨fun _ ↦ ⟨le_rfl, Nat.le_succ 1⟩, by decide⟩
    rw [hκBox, Finset.sum_singleton]
    have hw1 : ∀ u : ℤ × ℤ, wCoeff quarticDiagCoeff u 1 = if u = (1, 1) then 1 else 0 := by
      intro u
      rw [wCoeff_eq_sum_Icc, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
        one_mul, Nat.sub_self, wCoeffPair_eq_sum]
      split_ifs with hu
      · subst hu
        simp only [show ((1 : ℤ) + (1 : ℤ)).toNat / 2 = 1 by decide, Finset.Icc_self,
          Finset.sum_singleton, Nat.add_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
          Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_zero]
        have hsig1 : sigmaHat quarticDiagCoeff ((1 : ℤ), (1 : ℤ)) 1 =
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
          rw [sigmaHat_of_ne_zero _ _ one_ne_zero]
          have hset : shiftedTupleSet (1, 1) 1 = {fun _ ↦ (2, 2)} := by
            ext β; rw [mem_shiftedTupleSet_iff, Finset.mem_singleton]
            constructor
            · rintro ⟨_, htot⟩
              funext j; fin_cases j
              have h1 := congrArg Prod.fst htot; have h2 := congrArg Prod.snd htot
              simp only [shiftedTotal_apply, Fin.sum_univ_one] at h1 h2
              exact Prod.ext (by lia) (by lia)
            · rintro rfl; exact ⟨isHigherOrderTuple_iff.mpr fun _ ↦ by decide,
                by simp [shiftedTotal_apply]⟩
          rw [hset, Finset.sum_singleton, hProd_apply]
          simp [quarticDiagCoeff]
        have hsub0 : ((1 : ℤ), (1 : ℤ)) - ((1 : ℤ), (1 : ℤ)) = (0, 0) := sub_self _
        rw [hsig1, hsub0, sigmaHat_zero_zero, mul_one]
        have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        field_simp [hpi]
      · simp only [Nat.add_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        by_cases hd1 : d = 1
        · subst hd1
          have hsub : u - ((1 : ℤ), (1 : ℤ)) ≠ (0, 0) := fun heq ↦ hu (sub_eq_zero.mp heq)
          rw [Nat.cast_one, sigmaHat_zero_of_ne _ hsub, mul_zero]
        · have hsig0 : sigmaHat quarticDiagCoeff ((d : ℤ), (d : ℤ)) 1 = 0 := by
            rw [sigmaHat_of_ne_zero _ _ one_ne_zero, Finset.sum_eq_zero, mul_zero]
            intro β hβ
            have htot := (mem_shiftedTupleSet_iff.mp hβ).2
            have ha := congrArg Prod.fst htot
            simp only [shiftedTotal_apply, Fin.sum_univ_one] at ha
            have hne : β 0 ≠ (2, 2) := fun heq ↦ hd1 (by rw [heq] at ha; lia)
            simp [hProd_apply, quarticDiagCoeff, hne]
          rw [hsig0, mul_zero, zero_mul]
    let bVec₁ : Fin 2 → ℤ × ℤ := fun _ ↦ (1, 1)
    have hbVec₁ : bVec₁ ∈ blockShiftBox 4 2 (2, 2) :=
      mem_blockShiftBox_iff.mpr ⟨fun _ ↦ by dsimp [bVec₁]; omega, by simp [bVec₁]⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single bVec₁]
    · simp_rw [hw1]
      simp only [bVec₁, ↓reduceIte, Finset.prod_const_one, one_smul, symmOp_apply]
      have had : ∀ σ : Equiv.Perm (Fin 2),
          (List.ofFn fun _ : Fin 2 ↦ adHam (muShifted ((1 : ℤ), (1 : ℤ)))).prod (mu (1, 0)) =
            (-4 : ℂ) • mu (3, 2) := fun _ ↦ by
        have hmu11 : muShifted ((1 : ℤ), (1 : ℤ)) = mu (2, 2) := muShifted_nat 1 1
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
          List.prod_nil, mul_one, mul_apply_eq_comp, hmu11, adHam_apply _ (mu (1, 0)),
          poissonBracket_mu, map_smul, adHam_apply, poissonBracket_mu, smul_smul]
        congr 1
        simp only [Nat.reduceAdd, Nat.reduceSub]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      have hsum_eq :
          (∑ _σ : Equiv.Perm (Fin 2),
            (List.ofFn fun _ : Fin 2 ↦ adHam (muShifted ((1 : ℤ), (1 : ℤ)))).prod (mu (1, 0))) =
            ∑ _σ : Equiv.Perm (Fin 2), (-4 : ℂ) • mu (3, 2) :=
        Finset.sum_congr rfl fun σ _ ↦ had σ
      rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.factorial_two, ← Nat.cast_smul_eq_nsmul ℂ]
      simp only [smul_smul]
      norm_num
    · intro bVec _ hne
      by_cases hb1 : ∀ s : Fin 2, bVec s = (1, 1)
      · exact absurd (funext hb1) hne
      · push Not at hb1; obtain ⟨s, hs⟩ := hb1
        rw [LinearMap.smul_apply,
          Finset.prod_eq_zero (Finset.mem_univ s)
            (by rw [hw1]; exact ite_eq_right_iff.mpr (absurd · hs)),
          zero_smul]
    · intro hm; exact absurd hbVec₁ hm
  have hScaled : ((Nat.factorial 2 : ℂ) • WSubComponent quarticDiagCoeff (2, 2) 2 2) (mu (1, 0)) =
      (-4 : ℂ) • mu (3, 2) := by
    rw [LinearMap.smul_apply, hSub, smul_smul]
    norm_num
  refine ⟨hW, hScaled, fun heq ↦ ?_⟩
  rw [hScaled, hW] at heq
  have hc := congrArg (MvPowerSeries.coeff (toFinsupp (3, 2))) heq
  simp only [MvPowerSeries.coeff_smul, coeff_mu, ↓reduceIte, mul_one] at hc
  norm_num at hc

private lemma sigmaSum_cubicAntiDiag_one_one : sigmaSum cubicAntiDiagCoeff 1 1 = 0 := by
  rw [sigmaSum_def, Finset.sum_eq_zero, mul_zero]
  intro β hβ
  obtain ⟨_, h1, h2⟩ := mem_sigmaIndexSet_iff.mp hβ
  rw [Fin.sum_univ_one] at h1 h2
  have h22 : β 0 = (2, 2) := Prod.ext (by lia) (by lia)
  exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [cubicAntiDiagCoeff, h22])

private lemma pCoeff_cubicAntiDiag_one :
    pCoeff cubicAntiDiagCoeff 1 = -3 * ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 2 := by
  rw [pCoeff_eq_sum_sigmaSum, show Finset.Icc 1 (2 * 1) = {1, 2} from by decide,
    Finset.sum_pair (by decide)]
  have hs2 : sigmaSum cubicAntiDiagCoeff 1 2 = ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 2 * 2 := by
    rw [sigmaSum_def]; congr 1
    let α₁ : Fin 2 → ℕ × ℕ := ![(3, 0), (0, 3)]
    let α₂ : Fin 2 → ℕ × ℕ := ![(0, 3), (3, 0)]
    have hne : α₁ ≠ α₂ := fun h ↦ by have := congrFun h 0; simp [α₁, α₂] at this
    have hmem1 : α₁ ∈ sigmaIndexSet 1 2 := mem_sigmaIndexSet_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> decide, by simp [α₁], by simp [α₁]⟩
    have hmem2 : α₂ ∈ sigmaIndexSet 1 2 := mem_sigmaIndexSet_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> decide, by simp [α₂], by simp [α₂]⟩
    have hfilt : (sigmaIndexSet 1 2).filter (fun β ↦ ∏ j, cubicAntiDiagCoeff (β j) ≠ 0) =
        {α₁, α₂} := by
      ext β; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hβ, hp⟩
        obtain ⟨_, ha, hb⟩ := mem_sigmaIndexSet_iff.mp hβ
        have h0 : β 0 = (3, 0) ∨ β 0 = (0, 3) := by
          by_contra hbad
          exact hp (Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [cubicAntiDiagCoeff, hbad]))
        have h1 : β 1 = (3, 0) ∨ β 1 = (0, 3) := by
          by_contra hbad
          exact hp (Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [cubicAntiDiagCoeff, hbad]))
        rw [Fin.sum_univ_two] at ha hb
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · rw [h0, h1] at ha; simp at ha
        · left; funext j; fin_cases j <;> assumption
        · right; funext j; fin_cases j <;> assumption
        · rw [h0, h1] at ha; simp at ha
      · rintro (rfl | rfl)
        · exact ⟨hmem1, by simp [α₁, cubicAntiDiagCoeff]⟩
        · exact ⟨hmem2, by simp [α₂, cubicAntiDiagCoeff]⟩
    rw [← Finset.sum_filter_ne_zero, hfilt, Finset.sum_pair hne]
    simp [α₁, α₂, cubicAntiDiagCoeff]
    norm_num
  have hc2 : isochronicityCoeff 1 2 = -3 / 2 := by
    simp only [isochronicityCoeff_def, Nat.factorial]
    norm_num
  rw [sigmaSum_cubicAntiDiag_one_one, mul_zero, zero_add, hc2, hs2]
  ring

/-- **Step 6 (`|b| / 2`) erratum counterexample.** For `H = z^3 + z̄^3` and `b = (1, 1)`
(`|b| / 2 = 1`), the printed `(709)` sum `1 ≤ n ≤ κ ≤ |b| / 2` vanishes identically on `mu (1, 0)`,
whereas `WComponent H (1, 1) (mu (1, 0)) ≠ 0` (`κ = 2`). -/
theorem WComponent_diag_one_one_ne_half_bound :
    (∑ n ∈ Finset.Icc 1 (((1 : ℤ) + (1 : ℤ)).toNat / 2),
      ∑ κ ∈ Finset.Icc n (((1 : ℤ) + (1 : ℤ)).toNat / 2),
        WSubComponent cubicAntiDiagCoeff (1, 1) n κ) (mu (1, 0)) = 0 ∧
    WComponent cubicAntiDiagCoeff (1, 1) (mu (1, 0)) ≠ 0 := by
  have h1 : (∑ n ∈ Finset.Icc 1 (((1 : ℤ) + (1 : ℤ)).toNat / 2),
      ∑ κ ∈ Finset.Icc n (((1 : ℤ) + (1 : ℤ)).toNat / 2),
        WSubComponent cubicAntiDiagCoeff (1, 1) n κ) (mu (1, 0)) = 0 := by
    have hdiv : ((1 : ℤ) + (1 : ℤ)).toNat / 2 = 1 := by decide
    rw [hdiv, Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton,
      WSubComponent_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
    have hκBox : ((Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc 1 1).filter
        fun κVec ↦ ∑ s : Fin 1, κVec s = 1) = {fun _ ↦ 1} := by
      ext κVec; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
        Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · rintro ⟨h, hsum⟩; funext s; fin_cases s; exact hsum
      · rintro rfl; exact ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, rfl⟩
    rw [hκBox, Finset.sum_singleton]
    have hbox : blockShiftBox ((1 : ℤ) + 1).toNat 1 (1, 1) = {fun _ ↦ (1, 1)} := by
      ext bVec; rw [mem_blockShiftBox_iff, Finset.mem_singleton]
      constructor
      · intro ⟨_, hsum⟩; funext s; fin_cases s; simpa using hsum
      · rintro rfl; exact ⟨fun _ ↦ by dsimp; omega, by simp⟩
    rw [hbox, Finset.sum_singleton, Fintype.prod_unique]
    have hw0 : wCoeff cubicAntiDiagCoeff (1, 1) 1 = 0 := by
      rw [wCoeff_eq_sum_Icc, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
        one_mul, Nat.sub_self, wCoeffPair_eq_sum]
      have hsig0 : sigmaHat cubicAntiDiagCoeff ((1 : ℤ), (1 : ℤ)) 1 = 0 := by
        rw [sigmaHat_of_ne_zero _ _ one_ne_zero, Finset.sum_eq_zero, mul_zero]
        intro β hβ
        have htot := (mem_shiftedTupleSet_iff.mp hβ).2
        have h1' := congrArg Prod.fst htot; have h2' := congrArg Prod.snd htot
        simp only [shiftedTotal_apply, Fin.sum_univ_one] at h1' h2'
        have h22 : β 0 = (2, 2) := Prod.ext (by lia) (by lia)
        simp [hProd_apply, cubicAntiDiagCoeff, h22]
      have hdiv1 : ((1 : ℤ) + (1 : ℤ)).toNat / 2 = 1 := by decide
      rw [hdiv1, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, hsig0, mul_zero, zero_mul,
        mul_zero]
    simp [hw0]
  have h2 : WComponent cubicAntiDiagCoeff (1, 1) (mu (1, 0)) ≠ 0 := by
    have hprev : ∀ d' ∈ Finset.Ico 1 1, pCoeff cubicAntiDiagCoeff d' = 0 := fun _ h ↦ by simp at h
    have hdiag := WComponent_diag_eq_of_prev_zero cubicAntiDiagCoeff le_rfl hprev
    simp only [Nat.cast_one] at hdiag
    intro h0
    have h0' := congrArg (fun L : Module.End ℂ (MvPowerSeries (Fin 2) ℂ) ↦
      MvPowerSeries.coeff (toFinsupp (2, 1)) (L (mu (1, 0)))) hdiag.symm
    rw [h0, map_zero, LinearMap.smul_apply, adHam_mu_diag_apply_mu_one_zero, smul_smul,
      MvPowerSeries.coeff_smul, coeff_mu, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
      pCoeff_cubicAntiDiag_one] at h0'
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hnz : ((2 * Real.pi : ℝ) : ℂ) * (-3 * (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 2)) *
        (Complex.I * ((1 + 1 : ℕ) : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hpi (mul_ne_zero (by norm_num) (pow_ne_zero 2 (inv_ne_zero hpi))))
        (mul_ne_zero Complex.I_ne_zero (by norm_num))
    exact hnz h0'
  exact ⟨h1, h2⟩

/-- **Step 7 (`σ_j ≥ 1`) erratum counterexample.** For `H = z^2 z̄^2` and `b = (1, 1)`, `n = 1`,
omitting `σ_j = 0` in `Prop \ref{lem:sumw}` drops the nonzero leading term
`2π p_1 • adHam(μ^{(2,2)})`, giving `0` instead of
`WComponent H (1, 1) (μ^{(1,0)}) = (2i) • μ^{(2,1)}`. -/
theorem WComponent_diag_one_one_ne_pos_sigma :
    WComponent quarticDiagCoeff (1, 1) (mu (1, 0)) = (2 * Complex.I) • mu (2, 1) ∧
    (∑ d ∈ Finset.Icc 1 (((1 : ℤ) + (1 : ℤ)).toNat / 2),
      ∑ σ ∈ Finset.Icc 1 (d + 1),
        ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
          sigmaHat quarticDiagCoeff ((1, 1) - ((d : ℤ), (d : ℤ))) σ *
          pCoeff quarticDiagCoeff d) = 0 ∧
    WComponent quarticDiagCoeff (1, 1) (mu (1, 0)) ≠ 0 := by
  have h1 : WComponent quarticDiagCoeff (1, 1) (mu (1, 0)) = (2 * Complex.I) • mu (2, 1) := by
    rw [WComponent_of_pos _ (by decide)]
    have htoNat : ((1 : ℤ) + (1 : ℤ)).toNat = 2 := by decide
    rw [htoNat, show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
    have hk2 : ∑ β ∈ shiftedTupleSet (1, 1) 2, hProd quarticDiagCoeff β • phiHatMu β = 0 := by
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have h0 : ∃ j : Fin 2, β j ≠ (2, 2) := by
        by_contra! hall
        have htot := (mem_shiftedTupleSet_iff.mp hβ).2
        have ha := congrArg Prod.fst htot
        simp only [shiftedTotal_apply, hall, Fin.sum_univ_two] at ha
        omega
      obtain ⟨j, hj⟩ := h0
      rw [hProd_apply, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [quarticDiagCoeff, hj]),
        zero_smul]
    rw [hk2, add_zero, LinearMap.sum_apply]
    have hk1 : shiftedTupleSet (1, 1) 1 = {fun _ ↦ (2, 2)} := by
      ext β; rw [mem_shiftedTupleSet_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨_, htot⟩
        funext j; fin_cases j
        have ha := congrArg Prod.fst htot; have hb := congrArg Prod.snd htot
        simp only [shiftedTotal_apply, Fin.sum_univ_one] at ha hb
        exact Prod.ext (by lia) (by lia)
      · rintro rfl; exact ⟨isHigherOrderTuple_iff.mpr fun _ ↦ by decide,
          by simp [shiftedTotal_apply]⟩
    rw [hk1, Finset.sum_singleton, LinearMap.smul_apply, phiHatMu_apply]
    have hphi : PhiFunc (fun _ : Fin 1 ↦ eigenvalue (2, 2)) = 1 := by
      rw [PhiFunc_one]; simp [eigenvalue_apply]
    have had : adHamMuProd (fun _ : Fin 1 ↦ (2, 2)) (mu (1, 0)) =
        (2 * Complex.I) • mu (2, 1) := by
      rw [adHamMuProd_one, adHam_apply, poissonBracket_mu]; congr 1; push_cast; ring
    rw [hphi, had, hProd_apply]
    simp [quarticDiagCoeff]
  have hpos_sum : (∑ d ∈ Finset.Icc 1 (((1 : ℤ) + (1 : ℤ)).toNat / 2),
      ∑ σ ∈ Finset.Icc 1 (d + 1),
        ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
          sigmaHat quarticDiagCoeff ((1, 1) - ((d : ℤ), (d : ℤ))) σ *
          pCoeff quarticDiagCoeff d) = 0 := by
    rw [show ((1 : ℤ) + (1 : ℤ)).toNat / 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hsub : ((1 : ℤ), (1 : ℤ)) - ((1 : ℤ), (1 : ℤ)) = (0, 0) := sub_self _
    rw [Nat.cast_one, hsub, sigmaHat_zero_zero_eq_zero_of_pos _ (Finset.mem_Icc.mp hσ).1,
      mul_zero, zero_mul]
  refine ⟨h1, hpos_sum, fun h0 ↦ ?_⟩
  rw [h1] at h0
  have hc := congrArg (MvPowerSeries.coeff (toFinsupp (2, 1))) h0
  simp only [MvPowerSeries.coeff_smul, coeff_mu, ↓reduceIte, mul_one, map_zero] at hc
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero hc

/-- **Step 7 (`p_d` sign) erratum counterexample.** For `H = z^2 z̄^2` at `d = 2`, omitting
`(-1)^{s-1}` flips the `s = 2` contribution from `-2 / (2π)^2` to `+2 / (2π)^2`. -/
theorem pCoeff_ne_printed_unsigned :
    pCoeff quarticDiagCoeff 2 ≠
      ∑ s ∈ Finset.Icc 1 2,
        ((Nat.factorial (2 + s) : ℕ) : ℂ) / ((Nat.factorial s * Nat.factorial 3 : ℕ) : ℂ) *
          sigmaHat quarticDiagCoeff (2, 2) s := by
  have hsig_ne : ∀ s : ℕ, s ≠ 2 → s ≠ 0 → sigmaHat quarticDiagCoeff (2, 2) s = 0 := by
    intro s hs2 hs0
    rw [sigmaHat_of_ne_zero _ _ hs0, Finset.sum_eq_zero, mul_zero]
    intro β hβ
    by_contra hp
    exact hs2 (shiftedTupleSet_two_two_quarticDiag hβ hp).1
  have hsig2 : sigmaHat quarticDiagCoeff (2, 2) 2 = ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 2 := by
    rw [sigmaHat_of_ne_zero _ _ (by decide)]
    have hmem : (fun _ : Fin 2 ↦ (2, 2)) ∈ shiftedTupleSet (2, 2) 2 :=
      mem_shiftedTupleSet_iff.mpr
        ⟨isHigherOrderTuple_iff.mpr fun _ ↦ by decide, by simp [shiftedTotal_apply]⟩
    rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ (2, 2))]
    · simp [hProd_apply, quarticDiagCoeff]
    · intro β hβ hne
      by_contra hp
      exact hne (shiftedTupleSet_two_two_quarticDiag hβ hp).2
    · intro hm; exact absurd hmem hm
  have hLHS : pCoeff quarticDiagCoeff 2 = -2 * ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 2 := by
    rw [pCoeff_def, show Finset.Icc 1 (2 * 2) = {1, 2, 3, 4} from by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat,
      Finset.sum_singleton, OfNat.one_ne_ofNat, or_self, not_false_eq_true, Nat.reduceEqDiff]
    rw [hsig_ne 1 (by decide) (by decide), hsig_ne 3 (by decide) (by decide),
      hsig_ne 4 (by decide) (by decide), hsig2]
    have hc2 : isochronicityCoeff 2 2 = -2 := by
      simp only [isochronicityCoeff_def, Nat.factorial]; norm_num
    rw [hc2]
    ring
  have hRHS :
      (∑ s ∈ Finset.Icc 1 2,
        ((Nat.factorial (2 + s) : ℕ) : ℂ) / ((Nat.factorial s * Nat.factorial 3 : ℕ) : ℂ) *
          sigmaHat quarticDiagCoeff (2, 2) s) = 2 * ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 2 := by
    rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide),
      hsig_ne 1 (by decide) (by decide), hsig2]
    simp only [Nat.factorial]
    norm_num
  rw [hLHS, hRHS]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hsq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hpi)
  intro heq
  apply hsq
  linear_combination (-(1 / 4 : ℂ)) * heq

/-- **Step 7 (`p_d` upper bound) erratum counterexample.** For `H = z^3 + z̄^3` at `d = 1`,
truncating the `p_1` sum at `s ≤ d` (`s = 1`) yields `0`, whereas `pCoeff H 1 = -3(2π)^{-2} ≠ 0`.
-/
theorem pCoeff_ne_printed_half_upper :
    pCoeff cubicAntiDiagCoeff 1 ≠
      ∑ s ∈ Finset.Icc 1 1, isochronicityCoeff 1 s * sigmaSum cubicAntiDiagCoeff 1 s := by
  rw [pCoeff_cubicAntiDiag_one, Finset.Icc_self, Finset.sum_singleton,
    sigmaSum_cubicAntiDiag_one_one, mul_zero]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (inv_ne_zero hpi))

private lemma sigmaHat_cubicAntiDiag_ne_zero_deg {u : ℤ × ℤ} {σ : ℕ}
    (h : sigmaHat cubicAntiDiagCoeff u σ ≠ 0) : u.1 + u.2 = (σ : ℤ) := by
  cases σ with
  | zero =>
    by_contra hne
    have hu : u ≠ (0, 0) := fun heq ↦ by subst heq; simp at hne
    exact h (sigmaHat_zero_of_ne cubicAntiDiagCoeff hu)
  | succ m =>
    rw [sigmaHat_of_ne_zero _ _ (Nat.succ_ne_zero m), mul_ne_zero_iff] at h
    obtain ⟨β, hβ, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.2
    obtain ⟨_, htot⟩ := mem_shiftedTupleSet_iff.mp hβ
    have hall : ∀ j : Fin (m + 1), (((β j).1 : ℤ) - 1) + (((β j).2 : ℤ) - 1) = 1 := fun j ↦ by
      have hj : β j = (3, 0) ∨ β j = (0, 3) := by
        by_contra hbad
        apply hp
        rw [hProd_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [cubicAntiDiagCoeff, hbad])
      rcases hj with hj | hj <;> simp [hj]
    have h1 := congrArg Prod.fst htot
    have h2 := congrArg Prod.snd htot
    simp only [shiftedTotal_apply] at h1 h2
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    simp_rw [hall]
    simp

private lemma sigmaHat_cubicAntiDiag_neg2_4 :
    sigmaHat cubicAntiDiagCoeff (-2, 4) 2 = ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 2 := by
  rw [sigmaHat_of_ne_zero _ _ (by decide)]
  let β₀ : Fin 2 → ℕ × ℕ := fun _ ↦ (0, 3)
  have hmem : β₀ ∈ shiftedTupleSet (-2, 4) 2 :=
    mem_shiftedTupleSet_iff.mpr ⟨isHigherOrderTuple_iff.mpr fun _ ↦ by decide, by
      simp [β₀, shiftedTotal_apply]⟩
  rw [Finset.sum_eq_single β₀]
  · simp [β₀, hProd_apply, cubicAntiDiagCoeff]
  · intro β hβ hne
    by_contra hp
    have hall : ∀ j : Fin 2, β j = (0, 3) := by
      have h03 : ∀ j : Fin 2, β j = (3, 0) ∨ β j = (0, 3) := fun j ↦ by
        by_contra hbad
        apply hp
        rw [hProd_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [cubicAntiDiagCoeff, hbad])
      have h1 := congrArg Prod.fst (mem_shiftedTupleSet_iff.mp hβ).2
      simp only [shiftedTotal_apply, Fin.sum_univ_two] at h1
      rcases h03 0 with h0 | h0 <;> rcases h03 1 with h1' | h1'
      · simp [h0, h1'] at h1
      · simp [h0, h1'] at h1
      · simp [h0, h1'] at h1
      · intro j; fin_cases j <;> assumption
    exact hne (funext hall)
  · intro hm; exact absurd hmem hm

/-- **§2.7–§3 (`b ∈ ℤ_+^2` vs `ℤ × ℤ`) erratum counterexample.** For the real-analytic cubic
Hamiltonian `H = 2π z z̄ + z^3 + z̄^3` (`cubicAntiDiagCoeff`), the homogeneous component at the
negative-coordinate shift `b = (-1, 5) ∉ ℤ_+^2` is nonzero on `μ^{(1, 0)}`, carries the full
`(0, 5)`-coefficient of `W(μ^{(1, 0)})` while every `b ∈ ℤ_+^2` gives `0`, and
`Σ̂_1^{(-1, 2)}` is likewise nonzero outside `ℤ_+^2`. -/
theorem WComponent_neg_coord_ne_zero :
    WComponent cubicAntiDiagCoeff (-1, 5) (mu (1, 0)) =
      ((-18 * Complex.I) / ((2 * Real.pi : ℝ) : ℂ) ^ 3) • mu (0, 5) ∧
    WComponent cubicAntiDiagCoeff (-1, 5) (mu (1, 0)) ≠ 0 ∧
    MvPowerSeries.coeff (toFinsupp (0, 5)) (WOp cubicAntiDiagCoeff (mu (1, 0))) ≠ 0 ∧
    (∀ b : ℤ × ℤ, 0 ≤ b.1 → 0 ≤ b.2 →
      MvPowerSeries.coeff (toFinsupp (0, 5))
        (WComponent cubicAntiDiagCoeff b (mu (1, 0))) = 0) ∧
    sigmaHat cubicAntiDiagCoeff (-1, 2) 1 = ((2 * Real.pi : ℝ) : ℂ)⁻¹ ∧
    sigmaHat cubicAntiDiagCoeff (-1, 2) 1 ≠ 0 := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hW : WComponent cubicAntiDiagCoeff (-1, 5) (mu (1, 0)) =
      ((-18 * Complex.I) / ((2 * Real.pi : ℝ) : ℂ) ^ 3) • mu (0, 5) := by
    rw [WComponent_eq_sum_pCoeff cubicAntiDiagCoeff (-1, 5)]
    have htoNat : ((-1 : ℤ) + (5 : ℤ)).toNat = 4 := by decide
    rw [htoNat, LinearMap.sum_apply]
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 4 := by decide
    rw [← Finset.add_sum_erase _ _ h1mem]
    have hrest : ∑ n ∈ (Finset.Icc 1 4).erase 1, ((((Nat.factorial n : ℂ)⁻¹) •
        ∑ bVec ∈ blockShiftBox 4 n (-1, 5),
          (∏ s : Fin n, ∑ d ∈ Finset.Icc 1 (((bVec s).1 + (bVec s).2).toNat / 2),
            ∑ σ ∈ Finset.Icc 0 (d + 1),
              ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
                sigmaHat cubicAntiDiagCoeff (bVec s - ((d : ℤ), (d : ℤ))) σ *
                pCoeff cubicAntiDiagCoeff d) •
            symmOp fun s : Fin n ↦ adHam (muShifted (bVec s)))) (mu (1, 0)) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      obtain ⟨hne1, hnm⟩ := Finset.mem_erase.mp hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hnm).1; lia
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      suffices hbox0 : ∑ bVec ∈ blockShiftBox 4 n (-1, 5),
          ((∏ s : Fin n, ∑ d ∈ Finset.Icc 1 (((bVec s).1 + (bVec s).2).toNat / 2),
            ∑ σ ∈ Finset.Icc 0 (d + 1),
              ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
                sigmaHat cubicAntiDiagCoeff (bVec s - ((d : ℤ), (d : ℤ))) σ *
                pCoeff cubicAntiDiagCoeff d) •
            symmOp fun s : Fin n ↦ adHam (muShifted (bVec s))) (mu (1, 0)) = 0 by
        rw [hbox0, smul_zero]
      refine Finset.sum_eq_zero fun bVec hbVec ↦ ?_
      have hbVec_sum := (mem_blockShiftBox_iff.mp hbVec).2
      by_cases hzero : ∃ s : Fin n,
          ∑ d ∈ Finset.Icc 1 (((bVec s).1 + (bVec s).2).toNat / 2),
            ∑ σ ∈ Finset.Icc 0 (d + 1),
              ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
                sigmaHat cubicAntiDiagCoeff (bVec s - ((d : ℤ), (d : ℤ))) σ *
                pCoeff cubicAntiDiagCoeff d = 0
      · obtain ⟨s, hs⟩ := hzero
        rw [LinearMap.smul_apply, Finset.prod_eq_zero (Finset.mem_univ s) hs, zero_smul]
      · exfalso
        push Not at hzero
        have hdeg : ∀ s : Fin n,
            ∃ d σ : ℕ, 1 ≤ d ∧ (bVec s).1 + (bVec s).2 = 2 * (d : ℤ) + (σ : ℤ) ∧
              sigmaHat cubicAntiDiagCoeff (bVec s - ((d : ℤ), (d : ℤ))) σ ≠ 0 := fun s ↦ by
          obtain ⟨d, hd, hsumd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hzero s)
          obtain ⟨σ, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumd
          have hsig : sigmaHat cubicAntiDiagCoeff (bVec s - ((d : ℤ), (d : ℤ))) σ ≠ 0 :=
            right_ne_zero_of_mul (left_ne_zero_of_mul hterm)
          have hsum := sigmaHat_cubicAntiDiag_ne_zero_deg hsig
          simp only [Prod.fst_sub, Prod.snd_sub] at hsum
          exact ⟨d, σ, (Finset.mem_Icc.mp hd).1, by lia, hsig⟩
        have hge : ∀ s : Fin n, (2 : ℤ) ≤ (bVec s).1 + (bVec s).2 := fun s ↦ by
          obtain ⟨d, σ, hd, hsum, _⟩ := hdeg s; lia
        have hsum1 := congrArg Prod.fst hbVec_sum
        have hsum2 := congrArg Prod.snd hbVec_sum
        simp only [Prod.fst_sum, Prod.snd_sum] at hsum1 hsum2
        have htot_eq : ∑ s : Fin n, ((bVec s).1 + (bVec s).2) = (4 : ℤ) := by
          rw [Finset.sum_add_distrib, hsum1, hsum2]; norm_num
        have hle4 : (2 * (n : ℤ)) ≤ 4 := by
          calc
            (2 * (n : ℤ)) = ∑ _s : Fin n, (2 : ℤ) := by simp; ring
            _ ≤ ∑ s : Fin n, ((bVec s).1 + (bVec s).2) := Finset.sum_le_sum fun s _ ↦ hge s
            _ = 4 := htot_eq
        have hn2_eq : n = 2 := by lia
        subst hn2_eq
        rw [Fin.sum_univ_two] at htot_eq
        have h0_ge := hge 0
        have h1_ge := hge 1
        have h0_eq : (bVec 0).1 + (bVec 0).2 = 2 := by lia
        have h1_eq : (bVec 1).1 + (bVec 1).2 = 2 := by lia
        obtain ⟨d0, σ0, hd0, hsum0, hsig0⟩ := hdeg 0
        obtain ⟨d1, σ1, hd1, hsum1', hsig1⟩ := hdeg 1
        have hd0_eq : d0 = 1 := by lia
        have hσ0_eq : σ0 = 0 := by lia
        have hd1_eq : d1 = 1 := by lia
        have hσ1_eq : σ1 = 0 := by lia
        subst hd0_eq hσ0_eq hd1_eq hσ1_eq
        have hb0 : bVec 0 = (1, 1) := by
          by_contra hne
          exact hsig0 (sigmaHat_zero_of_ne _ (sub_ne_zero.mpr hne))
        have hb1 : bVec 1 = (1, 1) := by
          by_contra hne
          exact hsig1 (sigmaHat_zero_of_ne _ (sub_ne_zero.mpr hne))
        rw [Fin.sum_univ_two, hb0, hb1] at hbVec_sum
        have := congrArg Prod.fst hbVec_sum
        simp at this
    rw [hrest, add_zero, LinearMap.smul_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
    let constB : Fin 1 → ℤ × ℤ := fun _ ↦ (-1, 5)
    have hbox1 : blockShiftBox 4 1 (-1, 5) = {constB} := by
      ext bVec
      rw [mem_blockShiftBox_iff, Finset.mem_singleton]
      constructor
      · intro ⟨_, hsum⟩
        funext s; fin_cases s; simpa [constB] using hsum
      · rintro rfl
        exact ⟨fun _ ↦ by dsimp [constB]; omega, by simp [constB]⟩
    rw [LinearMap.sum_apply, hbox1, Finset.sum_singleton, LinearMap.smul_apply, Fin.prod_univ_one]
    have hdiv : ((constB 0).1 + (constB 0).2).toNat / 2 = 2 := by decide
    rw [hdiv, show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    have hd2 : ∑ σ ∈ Finset.Icc 0 (2 + 1),
        ((2 * Real.pi : ℝ) : ℂ) * ((2 + 1).choose σ : ℂ) *
          sigmaHat cubicAntiDiagCoeff (constB 0 - ((2 : ℤ), (2 : ℤ))) σ *
          pCoeff cubicAntiDiagCoeff 2 = 0 := by
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hsig0 : sigmaHat cubicAntiDiagCoeff (constB 0 - ((2 : ℤ), (2 : ℤ))) σ = 0 := by
        cases σ with
        | zero =>
          exact sigmaHat_zero_of_ne _ (by dsimp [constB]; decide)
        | succ m =>
          by_contra hnz
          have hsum := sigmaHat_cubicAntiDiag_ne_zero_deg hnz
          simp only [constB, Prod.fst_sub, Prod.snd_sub] at hsum
          lia
      rw [hsig0, mul_zero, zero_mul]
    rw [hd2, add_zero, show Finset.Icc 0 (1 + 1) = {0, 1, 2} from by decide]
    have hσ0 : sigmaHat cubicAntiDiagCoeff (constB 0 - ((1 : ℤ), (1 : ℤ))) 0 = 0 :=
      sigmaHat_zero_of_ne _ (by dsimp [constB]; decide)
    have hσ1 : sigmaHat cubicAntiDiagCoeff (constB 0 - ((1 : ℤ), (1 : ℤ))) 1 = 0 := by
      by_contra hnz
      have hsum := sigmaHat_cubicAntiDiag_ne_zero_deg hnz
      simp only [constB, Prod.fst_sub, Prod.snd_sub] at hsum
      lia
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, Nat.reduceEqDiff]
    rw [hσ0, hσ1, mul_zero, zero_mul, mul_zero, zero_mul, zero_add, zero_add]
    have hsub11 : constB 0 - ((1 : ℤ), (1 : ℤ)) = (-2, 4) := rfl
    rw [hsub11, sigmaHat_cubicAntiDiag_neg2_4, pCoeff_cubicAntiDiag_one, symmOp_one]
    have had : adHam (muShifted (constB 0)) (mu (1, 0)) = (6 * Complex.I) • mu (0, 5) := by
      have hmu : muShifted (constB 0) = mu (0, 6) := by
        dsimp [constB]
        rw [muShifted_of_nonneg (by decide) (by decide)]
        rfl
      rw [hmu, adHam_apply, poissonBracket_mu]
      congr 1; push_cast; ring
    rw [had, smul_smul]
    congr 1
    simp only [show Nat.choose (1 + 1) 2 = 1 by decide, Nat.cast_one, mul_one]
    field_simp [hpi]
    ring
  have hW_ne : WComponent cubicAntiDiagCoeff (-1, 5) (mu (1, 0)) ≠ 0 := by
    intro h0
    have hc := congrArg (MvPowerSeries.coeff (toFinsupp (0, 5))) h0
    rw [hW, MvPowerSeries.coeff_smul, coeff_mu,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, map_zero] at hc
    have hnum : (-18 * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact div_ne_zero hnum (pow_ne_zero 3 hpi) hc
  have hWOp_ne : MvPowerSeries.coeff (toFinsupp (0, 5))
      (WOp cubicAntiDiagCoeff (mu (1, 0))) ≠ 0 := by
    rw [coeff_WOp]
    have hmem : ((-1 : ℤ), (5 : ℤ)) ∈ activeShiftBox (toFinsupp (0, 5)) := by
      rw [mem_activeShiftBox_iff]
      simp [toFinsupp_apply_zero, toFinsupp_apply_one]
    rw [Finset.sum_eq_single ((-1 : ℤ), (5 : ℤ))]
    · rw [hW, MvPowerSeries.coeff_smul, coeff_mu,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 3 hpi)
    · intro b _ hne
      by_contra hc
      exact hne (coeff_WComponent_mu_ne_zero cubicAntiDiagCoeff b (1, 0) (0, 5) hc).1
    · intro hm; exact absurd hmem hm
  have hnonneg_zero : ∀ b : ℤ × ℤ, 0 ≤ b.1 → 0 ≤ b.2 →
      MvPowerSeries.coeff (toFinsupp (0, 5))
        (WComponent cubicAntiDiagCoeff b (mu (1, 0))) = 0 := fun b hb1 _ ↦ by
    by_contra hc
    have hb_eq := (coeff_WComponent_mu_ne_zero cubicAntiDiagCoeff b (1, 0) (0, 5) hc).1
    have := congrArg Prod.fst hb_eq
    lia
  have hsig_neg12 : sigmaHat cubicAntiDiagCoeff (-1, 2) 1 = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [sigmaHat_of_ne_zero _ _ one_ne_zero]
    let β₀ : Fin 1 → ℕ × ℕ := fun _ ↦ (0, 3)
    have hmem : β₀ ∈ shiftedTupleSet (-1, 2) 1 :=
      mem_shiftedTupleSet_iff.mpr ⟨isHigherOrderTuple_iff.mpr fun _ ↦ by decide, by
        simp [β₀, shiftedTotal_apply]⟩
    rw [Finset.sum_eq_single β₀]
    · simp [β₀, hProd_apply, cubicAntiDiagCoeff]
    · intro β hβ hne
      by_contra hp
      have h0 : β 0 = (3, 0) ∨ β 0 = (0, 3) := by
        by_contra hbad
        apply hp
        rw [hProd_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 1)) (by simp [cubicAntiDiagCoeff, hbad])
      have h1 := congrArg Prod.fst (mem_shiftedTupleSet_iff.mp hβ).2
      simp only [shiftedTotal_apply, Fin.sum_univ_one] at h1
      rcases h0 with h0 | h0
      · simp [h0] at h1
      · exact hne (funext fun j ↦ by fin_cases j; exact h0)
    · intro hm; exact absurd hmem hm
  exact ⟨hW, hW_ne, hWOp_ne, hnonneg_zero, hsig_neg12, hsig_neg12.symm ▸ inv_ne_zero hpi⟩

end Papers.arxiv_2112_15063
