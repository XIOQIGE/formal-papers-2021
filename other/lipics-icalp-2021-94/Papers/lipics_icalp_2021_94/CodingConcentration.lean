module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjian Lu and Igor C. Oliveira, "An
   Efficient Coding Theorem via Probabilistic Representations and Its Applications",
   lipics-icalp-2021-94, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.94. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2021_94.Defs
public import Papers.lipics_icalp_2021_94.StreamLoop
public import Papers.lipics_icalp_2021_94.StringIsolation
public import Papers.lipics_icalp_2021_94.TechnicalTools
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Concentration for the Efficient Coding Theorem (Claims 17 and 18)

This module proves Claims 17 and 18 of Lu and Oliveira (ICALP 2021) on `iidListPMF μ t` for any
finitely supported distribution `μ : PMF α`, establishes the combined `≥ 2 / 3` good-sample event,
and provides polynomial-time formulas for the isolation seed length on power-of-two list sizes
`32 * 2 ^ ℓ` without unary exponentiation.

## Main definitions

* `Papers.lipics_icalp_2021_94.codingSampleCount`: `64 * 2 ^ ℓ * ℓ`.
* `Papers.lipics_icalp_2021_94.codingFreqThresh`: `32 * ℓ`.
* `Papers.lipics_icalp_2021_94.isoSeedLenPow2`: explicit formula `isoStartBits n +
  6 * (isoWalkConst * (2 * (ℓ + 5) + 8) - 1)` equal to `isoSeedLen n (32 * 2 ^ ℓ)`.

## Main results

* `Papers.lipics_icalp_2021_94.claim_17_heavy_frequent`: Claim 17 (`≥ 5 / 6` probability that
  every string with weight `≥ 2^{-ℓ}` appears at least `32 * ℓ` times).
* `Papers.lipics_icalp_2021_94.claim_18_light_rare`: Claim 18 (`≤ 1 / 6` probability that any
  string with weight `< 2^{-ℓ} / 32` appears at least `32 * ℓ` times).
* `Papers.lipics_icalp_2021_94.good_sample_prob_ge`: combined `≥ 2 / 3` good-sample probability.
* `Papers.lipics_icalp_2021_94.computableInPolyTime_isoSeedLenPow2`: polynomial-time seed-length
  computation in unary `(n, ℓ)`.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Cslib.Probability Turing.MultiTapeTM Finset BigOperators
open scoped ENNReal

/-! ### Sampling Parameters and Restriction of a Finitely Supported `PMF` -/

/-- Number of i.i.d. draws `t = 64 · 2^ℓ · ℓ` used in Theorem 16. -/
@[expose] def codingSampleCount (ℓ : ℕ) : ℕ := 64 * 2 ^ ℓ * ℓ

/-- Formula for `codingSampleCount ℓ`. -/
theorem codingSampleCount_eq_mul (ℓ : ℕ) : codingSampleCount ℓ = 64 * 2 ^ ℓ * ℓ := rfl

/-- Frequency threshold `α = 32 · ℓ` used in Claims 17 and 18. -/
@[expose] def codingFreqThresh (ℓ : ℕ) : ℕ := 32 * ℓ

/-- Positivity of `codingFreqThresh ℓ` for `ℓ ≥ 1`. -/
theorem codingFreqThresh_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < codingFreqThresh ℓ := by
  unfold codingFreqThresh; omega

/-- Restrict a finitely supported `μ : PMF α` to its finite support subtype. -/
private noncomputable def restrictSupport {α : Type*} (μ : PMF α) (hfin : μ.support.Finite) :
    PMF { a : α // a ∈ hfin.toFinset } :=
  ⟨fun s => μ s.val, by
    have hts : ∑' a, μ a = ∑ a ∈ hfin.toFinset, μ a :=
      tsum_eq_sum fun a ha => by
        have hnot : a ∉ μ.support := by simpa using ha
        exact not_not.mp ((PMF.mem_support_iff μ a).not.mp hnot)
    have hsum : (∑ s : { a : α // a ∈ hfin.toFinset }, μ s.val) = 1 := by
      rw [Finset.sum_coe_sort hfin.toFinset (fun a => μ a), ← hts]
      exact μ.tsum_coe
    rw [← hsum]
    exact hasSum_fintype _⟩

private lemma restrictSupport_apply {α : Type*} (μ : PMF α) (hfin : μ.support.Finite)
    (s : { a : α // a ∈ hfin.toFinset }) :
    restrictSupport μ hfin s = μ s.val := rfl

private lemma pmf_toOuterMeasure_ne_top {α : Type*} (P : PMF α) (s : Set α) :
    P.toOuterMeasure s ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  rw [PMF.toOuterMeasure_apply]
  calc ∑' x, s.indicator (P ·) x
      ≤ ∑' x, P x := tsum_le_tsum fun x => Set.indicator_le_self _ _ x
    _ = 1 := P.tsum_coe

private lemma map_val_restrictSupport {α : Type*} (μ : PMF α) (hfin : μ.support.Finite) :
    (restrictSupport μ hfin).map Subtype.val = μ := by
  ext a
  rw [PMF.map_apply]
  by_cases ha : a ∈ hfin.toFinset
  · rw [tsum_eq_single (⟨a, ha⟩ : { x // x ∈ hfin.toFinset })]
    · simp [restrictSupport_apply]
    · intro s hs
      have hne : a ≠ s.val := fun h => hs (Subtype.ext h.symm)
      simp [hne]
  · have hnot : a ∉ μ.support := by simpa using ha
    have h0 : μ a = 0 := not_not.mp ((PMF.mem_support_iff μ a).not.mp hnot)
    rw [h0]
    refine tsum_eq_zero_iff.mpr fun s => ?_
    have hne : a ≠ s.val := fun h => ha (h ▸ s.2)
    simp [hne]

/-- `iidListPMF μ t` equals the pushforward of `PMF.pi` on `Fin t → { a // a ∈ hfin.toFinset }`. -/
private theorem iidListPMF_eq_map_pi {α : Type*} (μ : PMF α) (hfin : μ.support.Finite) (t : ℕ) :
    iidListPMF μ t =
      (Cslib.Probability.PMF.pi (fun _ : Fin t => restrictSupport μ hfin)).map
        (fun ω => List.ofFn fun i => (ω i).val) := by
  induction t with
  | zero =>
    ext l
    simp only [iidListPMF_zero, PMF.map_apply, PMF.pure_apply, List.ofFn_zero]
    rw [tsum_fintype]
    by_cases hl : l = []
    · subst hl
      simp only [ite_true]
      have hsum : (∑ ω : Fin 0 → { a : α // a ∈ hfin.toFinset },
          Cslib.Probability.PMF.pi (fun _ : Fin 0 => restrictSupport μ hfin) ω) = 1 := by
        have hts : ∑' ω : Fin 0 → { a : α // a ∈ hfin.toFinset },
            Cslib.Probability.PMF.pi (fun _ : Fin 0 => restrictSupport μ hfin) ω =
            ∑ ω : Fin 0 → { a : α // a ∈ hfin.toFinset },
              Cslib.Probability.PMF.pi (fun _ : Fin 0 => restrictSupport μ hfin) ω :=
          tsum_fintype _
        rw [← hts, PMF.tsum_coe]
      exact hsum.symm
    · simp [hl]
  | succ t ih =>
    simp only [iidListPMF_succ, ih]
    rw [Cslib.Probability.PMF.pi_fin_succ, PMF.map_bind]
    conv_lhs => arg 1; rw [← map_val_restrictSupport μ hfin]
    rw [PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    dsimp only [Function.comp_def]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext ω
    simp [List.ofFn_succ]

/-! ### Elementary Numerical Inequalities for Claims 17 and 18 -/

private lemma claim17_base_bound :
    (Real.exp (-(1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) ^ (1 - (1 / 2 : ℝ))) ^ (64 : ℝ) ≤
      (2 : ℝ) ^ (-(6 : ℤ)) := by
  have he : (8 / 3 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h12]
  have hsq : (Real.exp (-(1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
      2 / Real.exp 1 := by
    rw [Real.div_rpow (Real.exp_pos _).le (by positivity),
      ← Real.exp_mul, ← Real.rpow_mul (by positivity)]
    norm_num [Real.exp_neg, div_eq_mul_inv]
    ring
  have h64 : (Real.exp (-(1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ (64 : ℝ) =
      (2 / Real.exp 1) ^ (32 : ℕ) := by
    rw [show (64 : ℝ) = 2 * 32 by norm_num, Real.rpow_mul (by positivity), hsq]
    exact Real.rpow_natCast _ 32
  rw [h64]
  have hdiv : 2 / Real.exp 1 ≤ 3 / 4 := by
    rw [div_le_div_iff₀ he_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hpow : (2 / Real.exp 1) ^ (32 : ℕ) ≤ (3 / 4 : ℝ) ^ (32 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hdiv 32
  have hnum : (3 / 4 : ℝ) ^ (32 : ℕ) ≤ (2 : ℝ) ^ (-(6 : ℤ)) := by
    have h4 : (3 / 4 : ℝ) ^ (4 : ℕ) ≤ 1 / 2 := by norm_num
    have h8 : ((3 / 4 : ℝ) ^ (4 : ℕ)) ^ (8 : ℕ) ≤ (1 / 2 : ℝ) ^ (8 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h4 8
    rw [← pow_mul] at h8
    exact h8.trans (by norm_num)
  exact hpow.trans hnum

private lemma claim18_base_bound :
    (Real.exp (14 : ℝ) / (1 + (14 : ℝ)) ^ (1 + (14 : ℝ))) ^ (2 : ℝ) ≤
      (2 : ℝ) ^ (-(18 : ℤ)) := by
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h15 : (1 + (14 : ℝ)) = 15 := by norm_num
  rw [h15]
  have hexp14 : Real.exp 14 = (Real.exp 1) ^ (14 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow15 : (15 : ℝ) ^ (15 : ℝ) = (15 : ℝ) ^ (15 : ℕ) := Real.rpow_natCast 15 15
  rw [hexp14, hpow15, Real.rpow_two]
  have hle : (Real.exp 1) ^ (14 : ℕ) / (15 : ℝ) ^ (15 : ℕ) ≤ (1 / 2 : ℝ) ^ (14 : ℕ) := by
    have h1 : (Real.exp 1) ^ (14 : ℕ) / (15 : ℝ) ^ (15 : ℕ) ≤
        (3 : ℝ) ^ (14 : ℕ) / (15 : ℝ) ^ (15 : ℕ) := by gcongr
    have h2 : (3 : ℝ) ^ (14 : ℕ) / (15 : ℝ) ^ (15 : ℕ) = (1 / 15 : ℝ) * (1 / 5 : ℝ) ^ (14 : ℕ) := by
      have h15p : (15 : ℝ) ^ (15 : ℕ) = 15 * ((3 : ℝ) ^ (14 : ℕ) * (5 : ℝ) ^ (14 : ℕ)) := by
        rw [← mul_pow, show (3 : ℝ) * 5 = 15 by norm_num, ← pow_succ']
      rw [h15p]
      field_simp
    have h3 : (1 / 5 : ℝ) ^ (14 : ℕ) ≤ (1 / 2 : ℝ) ^ (14 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 14
    have h4 : (1 / 15 : ℝ) * (1 / 5 : ℝ) ^ (14 : ℕ) ≤ 1 * (1 / 2 : ℝ) ^ (14 : ℕ) :=
      mul_le_mul (by norm_num) h3 (by positivity) (by norm_num)
    linarith
  have hsq : ((Real.exp 1) ^ (14 : ℕ) / (15 : ℝ) ^ (15 : ℕ)) ^ (2 : ℕ) ≤
      ((1 / 2 : ℝ) ^ (14 : ℕ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hle 2
  refine hsq.trans ?_
  rw [← pow_mul, one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)

/-! ### Helper: `List.ofFn` Count Equals `Finset.sum` Indicator -/

private lemma count_ofFn_eq_sum_ite {α : Type*} [DecidableEq α] {t : ℕ}
    (f : Fin t → α) (y : α) :
    ((List.ofFn f).count y : ℝ) = ∑ i : Fin t, if f i = y then (1 : ℝ) else 0 := by
  have hnat : (List.ofFn f).count y = (Finset.univ.filter fun i : Fin t => f i = y).card := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.ofFn_succ, List.count_cons, ih]
      have hsplit : (Finset.univ.filter fun i : Fin (t + 1) => f i = y).card =
          (if f 0 = y then 1 else 0) +
            (Finset.univ.filter fun i : Fin t => f i.succ = y).card := by
        simp only [Finset.card_filter, Fin.sum_univ_succ]
      rw [hsplit]
      by_cases h0 : f 0 = y
      · simp [h0, Nat.add_comm]
      · simp [h0]
  rw [hnat, Finset.sum_boole]

/-! ### Claim 17: Heavy Strings Appear Frequently -/

/-- **Claim 17**: Let `μ : PMF α` have finite support and let `ℓ ≥ 1`. Draw `t = 64 · 2^ℓ · ℓ`
i.i.d. samples `S₀` from `μ`. With probability at least `5 / 6`, every `y` with
`(μ y).toReal ≥ 2^{-ℓ}` appears at least `32 · ℓ` times in `S₀`. -/
theorem claim_17_heavy_frequent {α : Type*} [DecidableEq α] (μ : PMF α) (hfin : μ.support.Finite)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (5 / 6 : ℝ) ≤
      ((iidListPMF μ (codingSampleCount ℓ)).toOuterMeasure
        { L | ∀ y : α, (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal →
          codingFreqThresh ℓ ≤ L.count y }).toReal := by
  let t := codingSampleCount ℓ
  let S := hfin.toFinset
  let μ' := restrictSupport μ hfin
  let P := Cslib.Probability.PMF.pi (fun _ : Fin t => μ')
  let V : Finset α := S.filter fun y => (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal
  have hV_mem : ∀ y : α, (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal ↔ y ∈ V := by
    intro y
    simp only [V, Finset.mem_filter]
    constructor
    · intro hy
      refine ⟨hfin.mem_toFinset.mpr ((PMF.mem_support_iff μ y).mpr fun h0 => ?_), hy⟩
      rw [h0, ENNReal.toReal_zero] at hy
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := by positivity
      linarith
    · exact And.right
  have hV_card : (V.card : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := by positivity
    have hc := card_heavy_pmf_le μ hpos V (fun y hy => (hV_mem y).mpr hy)
    have hinv : 1 / (2 : ℝ) ^ (-(ℓ : ℤ)) = (2 : ℝ) ^ ℓ := by
      rw [one_div, zpow_neg, inv_inv, zpow_natCast]
    linarith
  -- Bound failure probability for each fixed `y ∈ V` via Theorem 10(ii).
  have hfail_one : ∀ y ∈ V,
      (P.toOuterMeasure
        { ω | (List.ofFn fun i => (ω i).val).count y < codingFreqThresh ℓ }).toReal ≤
        (2 : ℝ) ^ (-(6 * (ℓ : ℤ))) := by
    intro y hy
    have hy_prob : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal := (hV_mem y).mpr hy
    let X : Fin t → { a : α // a ∈ S } → ℝ := fun _ s => if s.val = y then 1 else 0
    have hX : ∀ i s, s ∈ μ'.support → X i s ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ s _; dsimp only [X]; split_ifs <;> norm_num
    have hmean_i : ∀ i : Fin t, ∑ s : { a : α // a ∈ S }, (μ' s).toReal * X i s = (μ y).toReal := by
      intro _
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      rw [Finset.sum_eq_single (⟨y, hyS⟩ : { a : α // a ∈ S })]
      · simp [X, μ', restrictSupport_apply]
      · intro s _ hne
        have hval : s.val ≠ y := fun h => hne (Subtype.ext h)
        simp [X, hval]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmean : (64 * (ℓ : ℝ)) ≤ ∑ i : Fin t, ∑ s : { a : α // a ∈ S }, (μ' s).toReal * X i s := by
      simp only [hmean_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have ht_cast : (t : ℝ) = 64 * (2 : ℝ) ^ ℓ * (ℓ : ℝ) := by
        dsimp only [t, codingSampleCount]; push_cast; ring
      rw [ht_cast]
      calc (64 * (ℓ : ℝ))
          = 64 * (2 : ℝ) ^ ℓ * (ℓ : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
            rw [zpow_neg, zpow_natCast]
            have h2ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
            field_simp [h2ne]
        _ ≤ 64 * (2 : ℝ) ^ ℓ * (ℓ : ℝ) * (μ y).toReal := by
            gcongr
    have hsub : { ω : Fin t → { a : α // a ∈ S } |
          (List.ofFn fun i => (ω i).val).count y < codingFreqThresh ℓ } ⊆
        { ω | ∑ i : Fin t, X i (ω i) ≤ (1 - (1 / 2 : ℝ)) * (64 * (ℓ : ℝ)) } := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hcnt : ((List.ofFn fun i => (ω i).val).count y : ℝ) = ∑ i : Fin t, X i (ω i) :=
        count_ofFn_eq_sum_ite (fun i => (ω i).val) y
      rw [← hcnt]
      have hlt : ((List.ofFn fun i => (ω i).val).count y : ℝ) < (codingFreqThresh ℓ : ℝ) := by
        exact_mod_cast hω
      have hth : (codingFreqThresh ℓ : ℝ) = 32 * (ℓ : ℝ) := by
        dsimp only [codingFreqThresh]; push_cast; ring
      linarith
    have hmono := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top P _)
      (P.toOuterMeasure.mono hsub)
    have hch := theorem_10_lower (fun _ : Fin t => μ') X hX
      (μ := 64 * (ℓ : ℝ)) (γ := 1 / 2) (by norm_num) (by norm_num) hmean
    refine (hmono.trans hch).trans ?_
    have hpow : (Real.exp (-(1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) ^ (1 - (1 / 2 : ℝ))) ^ (64 * (ℓ : ℝ)) =
        ((Real.exp (-(1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) ^ (1 - (1 / 2 : ℝ))) ^ (64 : ℝ)) ^ ℓ := by
      rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hpow]
    calc ((Real.exp (-(1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) ^ (1 - (1 / 2 : ℝ))) ^ (64 : ℝ)) ^ ℓ
        ≤ ((2 : ℝ) ^ (-(6 : ℤ))) ^ ℓ := pow_le_pow_left₀ (by positivity) claim17_base_bound ℓ
      _ = (2 : ℝ) ^ (-(6 * (ℓ : ℤ))) := by
          rw [← zpow_natCast, ← zpow_mul, neg_mul]
  -- Union bound over `y ∈ V`.
  let Bad : Set (Fin t → { a : α // a ∈ S }) :=
    { ω | ∃ y ∈ V, (List.ofFn fun i => (ω i).val).count y < codingFreqThresh ℓ }
  have hBad_eq : Bad = ⋃ y ∈ V,
      { ω | (List.ofFn fun i => (ω i).val).count y < codingFreqThresh ℓ } := by
    ext ω; simp [Bad]
  have hBad_enn : P.toOuterMeasure Bad ≤
      ∑ y ∈ V, P.toOuterMeasure
        { ω | (List.ofFn fun i => (ω i).val).count y < codingFreqThresh ℓ } := by
    rw [hBad_eq]
    exact MeasureTheory.measure_biUnion_finset_le _ _
  have hBad_real : (P.toOuterMeasure Bad).toReal ≤ 1 / 6 := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun y _ => pmf_toOuterMeasure_ne_top P _) hBad_enn
    rw [ENNReal.toReal_sum fun y _ => pmf_toOuterMeasure_ne_top P _] at h1
    have h2 : ∑ y ∈ V,
        (P.toOuterMeasure
          { ω | (List.ofFn fun i => (ω i).val).count y < codingFreqThresh ℓ }).toReal ≤
        ∑ _y ∈ V, (2 : ℝ) ^ (-(6 * (ℓ : ℤ))) :=
      Finset.sum_le_sum fun y hy => hfail_one y hy
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (V.card : ℝ) * (2 : ℝ) ^ (-(6 * (ℓ : ℤ))) ≤ (2 : ℝ) ^ (-(5 * (ℓ : ℤ))) := by
      calc (V.card : ℝ) * (2 : ℝ) ^ (-(6 * (ℓ : ℤ)))
          ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(6 * (ℓ : ℤ))) := by gcongr
        _ = (2 : ℝ) ^ (ℓ : ℤ) * (2 : ℝ) ^ (-(6 * (ℓ : ℤ))) := by rw [zpow_natCast]
        _ = (2 : ℝ) ^ ((ℓ : ℤ) + -(6 * (ℓ : ℤ))) := by rw [← zpow_add₀ (by norm_num)]
        _ = (2 : ℝ) ^ (-(5 * (ℓ : ℤ))) := by congr 1; ring
    have h4 : (2 : ℝ) ^ (-(5 * (ℓ : ℤ))) ≤ 1 / 6 := by
      have h5 : (-(5 * (ℓ : ℤ))) ≤ -(5 : ℤ) := by omega
      calc (2 : ℝ) ^ (-(5 * (ℓ : ℤ)))
          ≤ (2 : ℝ) ^ (-(5 : ℤ)) := by
            exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h5
        _ ≤ 1 / 6 := by norm_num
    exact (h1.trans h2).trans (h3.trans h4)
  -- Convert `Badᶜ` probability under `P` to the good event under `iidListPMF μ t`.
  let GoodList : Set (List α) :=
    { L | ∀ y : α, (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal → codingFreqThresh ℓ ≤ L.count y }
  have hpre : (fun ω : Fin t → { a : α // a ∈ S } => List.ofFn fun i => (ω i).val) ⁻¹' GoodList =
      Badᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, GoodList, Bad, not_exists,
      not_and, not_lt]
    exact ⟨fun h y hy => h y ((hV_mem y).mpr hy), fun h y hy => h y ((hV_mem y).mp hy)⟩
  have hmap_outer : (iidListPMF μ t).toOuterMeasure GoodList = P.toOuterMeasure Badᶜ := by
    rw [iidListPMF_eq_map_pi μ hfin t, PMF.toOuterMeasure_map_apply, hpre]
  rw [hmap_outer]
  have hcompl : (P.toOuterMeasure Badᶜ).toReal = 1 - (P.toOuterMeasure Bad).toReal := by
    have hadd : P.toOuterMeasure Badᶜ + P.toOuterMeasure Bad = 1 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
      have h1 : ∀ ω, (Set.indicator Badᶜ (P ·) ω + Set.indicator Bad (P ·) ω) = P ω := by
        intro ω; by_cases h : ω ∈ Bad <;> simp [h]
      simp_rw [h1]
      exact P.tsum_coe
    have hne1 := pmf_toOuterMeasure_ne_top P Badᶜ
    have hne2 := pmf_toOuterMeasure_ne_top P Bad
    have hto := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_one] at hto
    linarith
  linarith

/-! ### Claim 18: Light Strings Rarely Appear Frequently -/

/-- **Claim 18**: Let `μ : PMF α` have finite support and let `ℓ ≥ 1`. Draw `t = 64 · 2^ℓ · ℓ`
i.i.d. samples `S₀` from `μ`. With probability at most `1 / 6`, there exists a string `z ∈ S₀` with
`(μ z).toReal < 2^{-ℓ} / 32` that appears at least `32 · ℓ` times in `S₀`. -/
theorem claim_18_light_rare {α : Type*} [DecidableEq α] (μ : PMF α) (hfin : μ.support.Finite)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((iidListPMF μ (codingSampleCount ℓ)).toOuterMeasure
      { L | ∃ z ∈ L, (μ z).toReal < (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ∧
        codingFreqThresh ℓ ≤ L.count z }).toReal ≤ 1 / 6 := by
  let t := codingSampleCount ℓ
  let S := hfin.toFinset
  let μ' := restrictSupport μ hfin
  let P := Cslib.Probability.PMF.pi (fun _ : Fin t => μ')
  let BadList : Set (List α) :=
    { L | ∃ z ∈ L, (μ z).toReal < (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ∧ codingFreqThresh ℓ ≤ L.count z }
  let BadI (i : Fin t) : Set (Fin t → { a : α // a ∈ S }) :=
    { ω | (μ (ω i).val).toReal < (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ∧
      codingFreqThresh ℓ ≤ (List.ofFn fun j => (ω j).val).count (ω i).val }
  have hpre_sub :
      (fun ω : Fin t → { a : α // a ∈ S } => List.ofFn fun j => (ω j).val) ⁻¹' BadList ⊆
        ⋃ i : Fin t, BadI i := by
    intro ω hω
    obtain ⟨z, hz_mem, hz_lt, hz_cnt⟩ := hω
    rw [List.mem_ofFn] at hz_mem
    obtain ⟨i, rfl⟩ := hz_mem
    exact Set.mem_iUnion.mpr ⟨i, hz_lt, hz_cnt⟩
  -- For fixed `i : Fin t`, condition on `ω i = s` via `PMF.pi_bind_update` and apply Thm 10(i).
  have hBadI_le :
      ∀ i : Fin t, (P.toOuterMeasure (BadI i)).toReal ≤ (2 : ℝ) ^ (-(18 * (ℓ : ℤ))) := by
    intro i
    let Q (s : { a : α // a ∈ S }) :=
      Cslib.Probability.PMF.pi (Function.update (fun _ : Fin t => μ') i (PMF.pure s))
    have hP_eq : P = μ'.bind Q :=
      (Cslib.Probability.PMF.pi_bind_update (fun _ : Fin t => μ') i).symm
    have hQ_le : ∀ s : { a : α // a ∈ S },
        (Q s).toOuterMeasure (BadI i) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(18 * (ℓ : ℤ)))) := by
      intro s
      by_cases hs : (μ s.val).toReal < (2 : ℝ) ^ (-(ℓ : ℤ)) / 32
      · -- Coordinate `i` is fixed to `s`; count occurrences of `s` at coordinates `j ≠ i`.
        let X : Fin t → { a : α // a ∈ S } → ℝ :=
          fun j a => if j = i then 0 else if a.val = s.val then 1 else 0
        have hX : ∀ j a, a ∈ (Function.update (fun _ : Fin t => μ') i (PMF.pure s) j).support →
            X j a ∈ Set.Icc (0 : ℝ) 1 := by
          intro j a _; dsimp only [X]; split_ifs <;> norm_num
        have hmean : ∑ j : Fin t, ∑ a : { a : α // a ∈ S },
            ((Function.update (fun _ : Fin t => μ') i (PMF.pure s) j) a).toReal * X j a ≤
            2 * (ℓ : ℝ) := by
          have hterm : ∀ j : Fin t, ∑ a : { a : α // a ∈ S },
              ((Function.update (fun _ : Fin t => μ') i (PMF.pure s) j) a).toReal * X j a ≤
              (μ s.val).toReal := by
            intro j
            by_cases hji : j = i
            · simp [X, hji, ENNReal.toReal_nonneg]
            · rw [Function.update_of_ne hji]
              rw [Finset.sum_eq_single s]
              · simp [X, hji, μ', restrictSupport_apply]
              · intro a _ hne
                simp [X, hji, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          calc ∑ j : Fin t, ∑ a : { a : α // a ∈ S },
                ((Function.update (fun _ : Fin t => μ') i (PMF.pure s) j) a).toReal * X j a
              ≤ ∑ _j : Fin t, (μ s.val).toReal := Finset.sum_le_sum fun j _ => hterm j
            _ = (t : ℝ) * (μ s.val).toReal := by simp
            _ ≤ (t : ℝ) * ((2 : ℝ) ^ (-(ℓ : ℤ)) / 32) := by gcongr
            _ = 2 * (ℓ : ℝ) := by
                have ht_cast : (t : ℝ) = 64 * (2 : ℝ) ^ ℓ * (ℓ : ℝ) := by
                  dsimp only [t, codingSampleCount]; push_cast; ring
                rw [ht_cast, zpow_neg, zpow_natCast]
                have h2ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
                field_simp [h2ne]
                ring
        have hsub : (Q s).toOuterMeasure (BadI i) ≤
            (Q s).toOuterMeasure
              { ω | (1 + (14 : ℝ)) * (2 * (ℓ : ℝ)) ≤ ∑ j : Fin t, X j (ω j) } := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          refine tsum_le_tsum fun ω => ?_
          by_cases hω : ω ∈ BadI i
          · by_cases hωi : ω i = s
            · have hmem :
                  ω ∈ { ω | (1 + (14 : ℝ)) * (2 * (ℓ : ℝ)) ≤ ∑ j : Fin t, X j (ω j) } := by
                simp only [Set.mem_ofPred_eq]
                have hcnt := count_ofFn_eq_sum_ite (fun j => (ω j).val) s.val
                have hsplit : ∑ j : Fin t, (if (ω j).val = s.val then (1 : ℝ) else 0) =
                    (if (ω i).val = s.val then (1 : ℝ) else 0) + ∑ j : Fin t, X j (ω j) := by
                  have h1 : ∀ j : Fin t,
                      (if (ω j).val = s.val then (1 : ℝ) else 0) =
                      (if j = i then (if (ω j).val = s.val then (1 : ℝ) else 0) else 0) +
                        X j (ω j) := by
                    intro j; dsimp only [X]; split_ifs <;> ring
                  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib,
                    Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
                rw [hωi] at hsplit
                simp only [ite_true] at hsplit
                have hge : (codingFreqThresh ℓ : ℝ) ≤
                    ((List.ofFn fun j => (ω j).val).count s.val : ℝ) := by
                  have := hω.2
                  rw [hωi] at this
                  exact_mod_cast this
                have hth : (codingFreqThresh ℓ : ℝ) = 32 * (ℓ : ℝ) := by
                  dsimp only [codingFreqThresh]; push_cast; ring
                have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
                linarith only [hcnt, hsplit, hge, hth, hℓ1]
              rw [Set.indicator_of_mem hω, Set.indicator_of_mem hmem]
            · have hq0 : Q s ω = 0 := by
                simp only [Q, Cslib.Probability.PMF.pi_apply]
                refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
                simp [Function.update_self, PMF.pure_apply, hωi]
              rw [Set.indicator_of_mem hω, hq0]
              exact bot_le
          · rw [Set.indicator_of_notMem hω]
            exact bot_le
        have hch := theorem_10_upper
          (Function.update (fun _ : Fin t => μ') i (PMF.pure s)) X hX
          (μ := 2 * (ℓ : ℝ)) (γ := 14) (by norm_num) hmean
        have hto : ((Q s).toOuterMeasure (BadI i)).toReal ≤ (2 : ℝ) ^ (-(18 * (ℓ : ℤ))) := by
          refine ((ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) hsub).trans hch).trans ?_
          have hpow : (Real.exp 14 / (1 + (14 : ℝ)) ^ (1 + (14 : ℝ))) ^ (2 * (ℓ : ℝ)) =
              ((Real.exp 14 / (1 + (14 : ℝ)) ^ (1 + (14 : ℝ))) ^ (2 : ℝ)) ^ ℓ := by
            rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
          rw [hpow]
          calc ((Real.exp 14 / (1 + (14 : ℝ)) ^ (1 + (14 : ℝ))) ^ (2 : ℝ)) ^ ℓ
              ≤ ((2 : ℝ) ^ (-(18 : ℤ))) ^ ℓ :=
                pow_le_pow_left₀ (by positivity) claim18_base_bound ℓ
            _ = (2 : ℝ) ^ (-(18 * (ℓ : ℤ))) := by
                rw [← zpow_natCast, ← zpow_mul, neg_mul]
        exact (ENNReal.ofReal_toReal (pmf_toOuterMeasure_ne_top _ _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal hto)
      · -- `s` is NOT light, so `Q s` puts 0 mass on `BadI i`!
        have hzero : (Q s).toOuterMeasure (BadI i) = 0 := by
          rw [PMF.toOuterMeasure_apply]
          refine tsum_eq_zero_iff.mpr fun ω => ?_
          by_cases hω : ω ∈ BadI i
          · have hne : ω i ≠ s := fun h => hs (h ▸ hω.1)
            have hq0 : Q s ω = 0 := by
              simp only [Q, Cslib.Probability.PMF.pi_apply]
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              simp [Function.update_self, PMF.pure_apply, hne]
            rw [Set.indicator_of_mem hω, hq0]
          · rw [Set.indicator_of_notMem hω]
        rw [hzero]
        exact bot_le
    have hP_enn : P.toOuterMeasure (BadI i) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(18 * (ℓ : ℤ)))) := by
      rw [hP_eq, PMF.toOuterMeasure_bind_apply]
      calc ∑' s, μ' s * (Q s).toOuterMeasure (BadI i)
          ≤ ∑' s, μ' s * ENNReal.ofReal ((2 : ℝ) ^ (-(18 * (ℓ : ℤ)))) :=
            tsum_le_tsum fun s => mul_le_mul_right (hQ_le s) (μ' s)
        _ = (∑' s, μ' s) * ENNReal.ofReal ((2 : ℝ) ^ (-(18 * (ℓ : ℤ)))) := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-(18 * (ℓ : ℤ)))) := by rw [μ'.tsum_coe, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hP_enn
  -- Union bound over `i : Fin t`.
  have hmap_le : (iidListPMF μ t).toOuterMeasure BadList ≤
      ∑ i : Fin t, P.toOuterMeasure (BadI i) := by
    rw [iidListPMF_eq_map_pi μ hfin t, PMF.toOuterMeasure_map_apply]
    calc P.toOuterMeasure
          ((fun ω : Fin t → { a : α // a ∈ S } => List.ofFn fun j => (ω j).val) ⁻¹' BadList)
        ≤ P.toOuterMeasure (⋃ i : Fin t, BadI i) := P.toOuterMeasure.mono hpre_sub
      _ ≤ ∑ i : Fin t, P.toOuterMeasure (BadI i) := by
          have hunion : (⋃ i : Fin t, BadI i) = ⋃ i ∈ (Finset.univ : Finset (Fin t)), BadI i := by
            simp
          rw [hunion]
          exact MeasureTheory.measure_biUnion_finset_le (Finset.univ : Finset (Fin t)) BadI
  have h1 := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun i _ => pmf_toOuterMeasure_ne_top P _) hmap_le
  rw [ENNReal.toReal_sum fun i _ => pmf_toOuterMeasure_ne_top P _] at h1
  have h2 : ∑ i : Fin t, (P.toOuterMeasure (BadI i)).toReal ≤
      (t : ℝ) * (2 : ℝ) ^ (-(18 * (ℓ : ℤ))) := by
    calc ∑ i : Fin t, (P.toOuterMeasure (BadI i)).toReal
        ≤ ∑ _i : Fin t, (2 : ℝ) ^ (-(18 * (ℓ : ℤ))) := Finset.sum_le_sum fun i _ => hBadI_le i
      _ = (t : ℝ) * (2 : ℝ) ^ (-(18 * (ℓ : ℤ))) := by simp
  refine (h1.trans h2).trans ?_
  have hℓ_le : (ℓ : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast (Nat.lt_two_pow_self (n := ℓ)).le
  have ht_le : (t : ℝ) ≤ 64 * (2 : ℝ) ^ (2 * ℓ) := by
    have ht_cast : (t : ℝ) = 64 * (2 : ℝ) ^ ℓ * (ℓ : ℝ) := by
      dsimp only [t, codingSampleCount]; push_cast; ring
    rw [ht_cast, pow_mul', sq]
    calc 64 * (2 : ℝ) ^ ℓ * (ℓ : ℝ)
        ≤ 64 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ := by gcongr
      _ = 64 * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ) := by ring
  have hprod : (t : ℝ) * (2 : ℝ) ^ (-(18 * (ℓ : ℤ))) ≤ 64 * (2 : ℝ) ^ (-(16 * (ℓ : ℤ))) := by
    calc (t : ℝ) * (2 : ℝ) ^ (-(18 * (ℓ : ℤ)))
        ≤ (64 * (2 : ℝ) ^ (2 * ℓ)) * (2 : ℝ) ^ (-(18 * (ℓ : ℤ))) := by gcongr
      _ = 64 * ((2 : ℝ) ^ ((2 * ℓ : ℕ) : ℤ) * (2 : ℝ) ^ (-(18 * (ℓ : ℤ)))) := by
          rw [zpow_natCast, mul_assoc]
      _ = 64 * (2 : ℝ) ^ (((2 * ℓ : ℕ) : ℤ) + -(18 * (ℓ : ℤ))) := by
          rw [← zpow_add₀ (by norm_num)]
      _ = 64 * (2 : ℝ) ^ (-(16 * (ℓ : ℤ))) := by congr 2; push_cast; ring
  have hnum : 64 * (2 : ℝ) ^ (-(16 * (ℓ : ℤ))) ≤ 1 / 6 := by
    have h16 : (-(16 * (ℓ : ℤ))) ≤ -(16 : ℤ) := by omega
    calc 64 * (2 : ℝ) ^ (-(16 * (ℓ : ℤ)))
        ≤ 64 * (2 : ℝ) ^ (-(16 : ℤ)) :=
          mul_le_mul_of_nonneg_left
            (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h16) (by norm_num)
      _ ≤ 1 / 6 := by norm_num
  exact hprod.trans hnum

/-- Combined consequence of Claims 17 and 18: with probability at least `2 / 3`, a draw of
`t = 64 · 2^ℓ · ℓ` i.i.d. samples contains every heavy string (`≥ 2^{-ℓ}`) at least `32 · ℓ` times
and contains no light string (`< 2^{-ℓ} / 32`) at least `32 · ℓ` times. -/
theorem good_sample_prob_ge {α : Type*} [DecidableEq α] (μ : PMF α) (hfin : μ.support.Finite)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (2 / 3 : ℝ) ≤
      ((iidListPMF μ (codingSampleCount ℓ)).toOuterMeasure
        { L | (∀ y : α, (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal →
                codingFreqThresh ℓ ≤ L.count y) ∧
              (∀ z ∈ L, codingFreqThresh ℓ ≤ L.count z →
                (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ≤ (μ z).toReal) }).toReal := by
  let Q := iidListPMF μ (codingSampleCount ℓ)
  let A : Set (List α) :=
    { L | ∀ y : α, (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal → codingFreqThresh ℓ ≤ L.count y }
  let B : Set (List α) :=
    { L | ∃ z ∈ L, (μ z).toReal < (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ∧ codingFreqThresh ℓ ≤ L.count z }
  have hA := claim_17_heavy_frequent μ hfin hℓ
  have hB := claim_18_light_rare μ hfin hℓ
  have hgood_eq :
      { L | (∀ y : α, (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal →
              codingFreqThresh ℓ ≤ L.count y) ∧
            (∀ z ∈ L, codingFreqThresh ℓ ≤ L.count z →
              (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ≤ (μ z).toReal) } = A \ B := by
    ext L
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, A, B, not_exists, not_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun z hz hlt hcnt => absurd (h2 z hz hcnt) (not_le.mpr hlt)⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun z hz hcnt => by
        by_contra hlt; push Not at hlt; exact h2 z hz hlt hcnt⟩⟩
  have hle : Q.toOuterMeasure A ≤ Q.toOuterMeasure (A \ B) + Q.toOuterMeasure B := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    refine tsum_le_tsum fun L => ?_
    by_cases hL : L ∈ A
    · by_cases hLB : L ∈ B
      · have hnot : L ∉ A \ B := fun h => h.2 hLB
        rw [Set.indicator_of_mem hL, Set.indicator_of_notMem hnot, Set.indicator_of_mem hLB,
          zero_add]
      · have hmem : L ∈ A \ B := ⟨hL, hLB⟩
        rw [Set.indicator_of_mem hL, Set.indicator_of_mem hmem, Set.indicator_of_notMem hLB,
          add_zero]
    · rw [Set.indicator_of_notMem hL]
      exact bot_le
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨pmf_toOuterMeasure_ne_top Q _, pmf_toOuterMeasure_ne_top Q _⟩) hle
  rw [ENNReal.toReal_add (pmf_toOuterMeasure_ne_top Q _)
    (pmf_toOuterMeasure_ne_top Q _)] at hreal
  rw [hgood_eq]
  change (2 / 3 : ℝ) ≤ (Q.toOuterMeasure (A \ B)).toReal
  have hA' : (5 / 6 : ℝ) ≤ (Q.toOuterMeasure A).toReal := hA
  have hB' : (Q.toOuterMeasure B).toReal ≤ 1 / 6 := hB
  linarith only [hA', hB', hreal]

/-! ### Polynomial-Time Isolation Seed Length on Power-of-Two List Sizes -/

/-- Closed-form isolation seed length for `W.card ≤ 32 · 2^ℓ` that avoids unary exponentiation. -/
def isoSeedLenPow2 (n ℓ : ℕ) : ℕ :=
  isoStartBits n + 6 * (isoWalkConst * (2 * (ℓ + 5) + 8) - 1)

theorem isoSeedLenPow2_eq (n ℓ : ℕ) :
    isoSeedLenPow2 n ℓ = isoSeedLen n (32 * 2 ^ ℓ) := by
  unfold isoSeedLenPow2
  rw [isoSeedLen_eq_add, isoWalkLen_two_pow_mul]

theorem isoSeedLenPow2_le (n ℓ : ℕ) :
    isoSeedLenPow2 n ℓ ≤
      (48 * isoWalkConst + Nat.clog 2 eccConst + 10) * (Nat.clog 2 (n + 1) + ℓ + 6) := by
  unfold isoSeedLenPow2
  have hb0 := isoStartBits_le_clog_const n
  have hsub : isoWalkConst * (2 * (ℓ + 5) + 8) - 1 ≤ isoWalkConst * (2 * (ℓ + 5) + 8) :=
    Nat.sub_le _ _
  have h1 : 6 * (isoWalkConst * (2 * (ℓ + 5) + 8) - 1) ≤
      6 * (isoWalkConst * (2 * (ℓ + 5) + 8)) := Nat.mul_le_mul_left 6 hsub
  have h2 : 6 * (isoWalkConst * (2 * (ℓ + 5) + 8)) ≤ 48 * isoWalkConst * (ℓ + 6) := by
    have : 6 * (2 * (ℓ + 5) + 8) ≤ 48 * (ℓ + 6) := by omega
    calc 6 * (isoWalkConst * (2 * (ℓ + 5) + 8))
        = isoWalkConst * (6 * (2 * (ℓ + 5) + 8)) := by ring
      _ ≤ isoWalkConst * (48 * (ℓ + 6)) := Nat.mul_le_mul_left isoWalkConst this
      _ = 48 * isoWalkConst * (ℓ + 6) := by ring
  have h3 : isoStartBits n ≤
      (Nat.clog 2 eccConst + 10) * (Nat.clog 2 (n + 1) + ℓ + 6) := by
    have hge1 : 1 ≤ Nat.clog 2 (n + 1) + ℓ + 6 := by omega
    have hge2 : 1 ≤ Nat.clog 2 eccConst + 10 := by omega
    have hmul : Nat.clog 2 (n + 1) + Nat.clog 2 eccConst + 1 ≤
        (Nat.clog 2 eccConst + 10) * (Nat.clog 2 (n + 1) + 1) := by
      have : (Nat.clog 2 eccConst + 10) * (Nat.clog 2 (n + 1) + 1) =
          Nat.clog 2 eccConst * Nat.clog 2 (n + 1) + Nat.clog 2 eccConst +
            10 * Nat.clog 2 (n + 1) + 10 := by ring
      omega
    have hmul2 : (Nat.clog 2 eccConst + 10) * (Nat.clog 2 (n + 1) + 1) ≤
        (Nat.clog 2 eccConst + 10) * (Nat.clog 2 (n + 1) + ℓ + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : 48 * isoWalkConst * (ℓ + 6) ≤
      48 * isoWalkConst * (Nat.clog 2 (n + 1) + ℓ + 6) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : 48 * isoWalkConst * (Nat.clog 2 (n + 1) + ℓ + 6) +
      (Nat.clog 2 eccConst + 10) * (Nat.clog 2 (n + 1) + ℓ + 6) =
      (48 * isoWalkConst + Nat.clog 2 eccConst + 10) * (Nat.clog 2 (n + 1) + ℓ + 6) := by ring
  omega

private lemma computableInPolyTime_seedFormula (C : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ => isoStartBits p.1 + 6 * (C * (2 * (p.2 + 5) + 8) - 1))
      (encPair encUnary encUnary) encUnary := by
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hℓ := ComputableInPolyTime.snd encUnary encUnary
  have hn_bin : ComputableInPolyTime (fun p : ℕ × ℕ => p.1)
      (encPair encUnary encUnary) encNat :=
    computableInPolyTime_unaryToBinary.comp hn
  have hbin : ComputableInPolyTime (fun p : ℕ × ℕ => eccConst * p.1)
      (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const (encOut := encNat) eccConst).prod hn_bin)
  have hb0 : ComputableInPolyTime (fun p : ℕ × ℕ => isoStartBits p.1)
      (encPair encUnary encUnary) encUnary := by
    have hsz : ComputableInPolyTime (fun p : ℕ × ℕ => (eccConst * p.1).size)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.binary_size.comp hbin
    exact hsz.of_enc_eq fun p => congrArg encUnary (isoStartBits_eq_size p.1)
  have h1 := ComputableInPolyTime.unary_add.comp (hℓ.prod (ComputableInPolyTime.const 5))
  have h2 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod h1)
  have h3 := ComputableInPolyTime.unary_add.comp (h2.prod (ComputableInPolyTime.const 8))
  have hwalk := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const C).prod h3)
  have hsub := ComputableInPolyTime.unary_sub.comp (hwalk.prod (ComputableInPolyTime.const 1))
  have h6 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 6).prod hsub)
  exact ComputableInPolyTime.unary_add.comp (hb0.prod h6)

theorem computableInPolyTime_isoSeedLenPow2 :
    ComputableInPolyTime (fun p : ℕ × ℕ => isoSeedLenPow2 p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
  (computableInPolyTime_seedFormula isoWalkConst).of_enc_eq fun _ => rfl

end Papers.lipics_icalp_2021_94
