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

public import Papers.arxiv_2101_02771.ExplicitDifference

import PaperLib.NumberTheory.SelbergClass.ZeroDensity
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Meromorphic.Counting.Basic

/-!
# Critical-Line Zero Multiplicity Differences and Good-Set Integral Bounds

Critical-line zero multiplicity difference counting, exceptional bad-set construction
$\mathcal{L}(W) \subseteq [T, 2T]$, outer shell tail bounds, and good-set $L^1$ bounds for
$Z_F(t, L, \mu) - Z_G(t, L, \mu)$ in Michael Farmer, *"Strong multiplicity one for the Selberg
class"* (`arXiv:2101.02771`, Section 3), proved under standard Lean axioms:

1. **Multiplicity differences and symmetric-difference counts** (`diffOrd`, `diffZeroCount`,
   `finite_criticalLineZeroOrdinates_diff`, `exists_diffZeroCount_le_mul_rhoBound`):
   signed multiplicity differences on $\mathrm{Re}(s) = 1/2$ and the bound
   $|Z_F(2T + 1) \triangle Z_G(2T + 1)| \ll T \rho(T)$ in both hypothesis regimes.
2. **Exceptional set $\mathcal{L}(W)$ and good-set integral estimate** (`badZeroSet`,
   `volume_real_badZeroSet_le`, `exists_integral_goodSet_zeroSumTerm_sub_le`):
   measure bound $\mathrm{meas}(\mathcal{L}(W)) \ll T / W$ (Section 3) and good-set bound on
   $L \int_{[T, 2T] \setminus \mathcal{L}(W)} \|Z_F(t, L, \mu) - Z_G(t, L, \mu)\|\,dt$ via the
   outer shell tail bound and inner Fourier tail integral (eq. (12)).

## Main declarations

- `Papers.«arxiv-2101.02771».diffOrd`, `diffZeroCount`, `badZeroSet`
- `Papers.«arxiv-2101.02771».finite_criticalLineZeroOrdinates_diff`
- `Papers.«arxiv-2101.02771».exists_diffZeroCount_le_mul_rhoBound`
- `Papers.«arxiv-2101.02771».measurableSet_badZeroSet`, `volume_real_badZeroSet_le`
- `Papers.«arxiv-2101.02771».exists_integral_goodSet_zeroSumTerm_sub_le`

## Source correspondence

- `main.tex` (`arXiv:2101.02771`):
  - Section 3 (eq. (12)): `badZeroSet`,
    `volume_real_badZeroSet_le`, `exists_integral_goodSet_zeroSumTerm_sub_le`.
-/

public section

namespace Papers.arxiv_2101_02771

open Complex Filter MeasureTheory Set Topology SelbergClass
open scoped BigOperators

noncomputable section

/-! ### 1. Multiplicity Differences and Growth Properties of `rhoBound` -/

/-- Signed multiplicity difference of critical-line zeros at $1/2 + i\gamma$:
$\mathrm{ord}_{1/2 + i\gamma}(\xi_F) - \mathrm{ord}_{1/2 + i\gamma}(\xi_G)$. -/
@[expose] def diffOrd (F G : SelbergLFunction) (γ : ℝ) : ℤ :=
  (analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) : ℤ) -
    (analyticOrderNatAt G.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) : ℤ)

/-- Definitional expansion of `diffOrd F G γ`. -/
theorem diffOrd_def (F G : SelbergLFunction) (γ : ℝ) :
    diffOrd F G γ =
      (analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) : ℤ) -
        (analyticOrderNatAt G.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) : ℤ) := rfl

private lemma analyticOrderAt_xiFunction_ne_top' {H : SelbergLFunction} (hH : H.IsSelbergClass)
    (z : ℂ) : analyticOrderAt H.xiFunction z ≠ ⊤ := fun htop ↦ by
  have hev : H.xiFunction =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hzero_all := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun w _ ↦ hH.xiEntire.analyticAt w) (fun _ _ ↦ analyticAt_const)
    isPreconnected_univ (Set.mem_univ z) (hev.filter_mono nhdsWithin_le_nhds).frequently
  exact hH.xiFunction_ne_zero_of_one_lt_re (s := 2) (by norm_num)
    (hzero_all (Set.mem_univ (2 : ℂ)))

private lemma analyticOrderNatAt_xiFunction_ne_zero_imp {H : SelbergLFunction}
    {z : ℂ} (h : analyticOrderNatAt H.xiFunction z ≠ 0) : H.xiFunction z = 0 := by
  by_contra hne
  have h0 : analyticOrderAt H.xiFunction z = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hne)
  exact h (by simp [analyticOrderNatAt, h0])

/-- Finiteness of uncancelled critical-line zero ordinates $|\gamma| \le T$. -/
theorem finite_criticalLineZeroOrdinates_diff {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) (T : ℝ) :
    {γ : ℝ | |γ| ≤ T ∧ diffOrd F G γ ≠ 0}.Finite := by
  refine ((finite_criticalLineZeroOrdinates hF T).union
    (finite_criticalLineZeroOrdinates hG T)).subset fun γ ⟨hγT, hdiff⟩ ↦ ?_
  rw [diffOrd_def] at hdiff
  by_cases h1 : analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) = 0
  · have h2 : analyticOrderNatAt G.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) ≠ 0 := by
      intro h2; apply hdiff; rw [h1, h2]; norm_num
    exact Or.inr ⟨hγT, analyticOrderNatAt_xiFunction_ne_zero_imp h2⟩
  · exact Or.inl ⟨hγT, analyticOrderNatAt_xiFunction_ne_zero_imp h1⟩

/-- Pointwise agreement of `(diffOrd F G γ).natAbs` with the symmetric-difference multiset
count for $|\gamma| \le T$. -/
theorem natAbs_diffOrd_eq_count_multisetSymmDiff {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {T γ : ℝ} (hγT : |γ| ≤ T) :
    (diffOrd F G γ).natAbs =
      (let _ := Classical.decEq ℝ
       multisetSymmDiff (zeroOrdinateMultiset F T) (zeroOrdinateMultiset G T)).count γ := by
  classical
  rw [count_multisetSymmDiff, count_zeroOrdinateMultiset hF hγT,
    count_zeroOrdinateMultiset hG hγT, diffOrd_def]
  omega

/-- Total multiplicity $|Z_F(U) \triangle Z_G(U)|$ of uncancelled critical-line zeros in
$[-U, U]$. -/
@[expose] def diffZeroCount (F G : SelbergLFunction) (U : ℝ) : ℕ := by
  classical
  exact (multisetSymmDiff (zeroOrdinateMultiset F U) (zeroOrdinateMultiset G U)).card

/-- Definitional expansion of `diffZeroCount F G U`. -/
theorem diffZeroCount_def (F G : SelbergLFunction) (U : ℝ) :
    diffZeroCount F G U =
      let _ := Classical.decEq ℝ
      (multisetSymmDiff (zeroOrdinateMultiset F U) (zeroOrdinateMultiset G U)).card := rfl

private lemma sum_natAbs_diffOrd_le_diffZeroCount {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {s : Finset ℝ} {U : ℝ}
    (hs : ∀ γ ∈ s, |γ| ≤ U) :
    ∑ γ ∈ s, (diffOrd F G γ).natAbs ≤ diffZeroCount F G U := by
  classical
  let M := multisetSymmDiff (zeroOrdinateMultiset F U) (zeroOrdinateMultiset G U)
  have hmatch : ∑ γ ∈ s, (diffOrd F G γ).natAbs = ∑ γ ∈ s, M.count γ :=
    Finset.sum_congr rfl fun γ hγ ↦ natAbs_diffOrd_eq_count_multisetSymmDiff hF hG (hs γ hγ)
  have hsub : ∑ γ ∈ s, M.count γ = ∑ γ ∈ s ∩ M.toFinset, M.count γ := by
    refine (Finset.sum_subset Finset.inter_subset_left fun γ _ hnot ↦ ?_).symm
    by_contra h0
    exact hnot (Finset.mem_inter.mpr ⟨‹_›, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
      (Nat.pos_of_ne_zero h0))⟩)
  rw [hmatch, hsub, diffZeroCount_def]
  exact (Finset.sum_le_sum_of_subset Finset.inter_subset_right).trans_eq
    (Multiset.toFinset_sum_count_eq M)

private lemma two_lt_log_of_sixteen_le {T : ℝ} (hT : 16 ≤ T) : (2 : ℝ) < Real.log T := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog16 : (2.76 : ℝ) < Real.log 16 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]; norm_num; linarith
  exact (by linarith : (2 : ℝ) < 2.76).trans (hlog16.trans_le (Real.log_le_log (by norm_num) hT))

private lemma exp_one_lt_log_of_sixteen_le {T : ℝ} (hT : 16 ≤ T) : Real.exp 1 < Real.log T := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog16 : (2.76 : ℝ) < Real.log 16 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]; norm_num; linarith
  have hexp1 : Real.exp 1 < 2.76 := by linarith [Real.exp_one_lt_d9]
  exact hexp1.trans (hlog16.trans_le (Real.log_le_log (by norm_num) hT))

private lemma log_log_gt_one_of_sixteen_le {T : ℝ} (hT : 16 ≤ T) :
    1 < Real.log (Real.log T) := by
  simpa using Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_log_of_sixteen_le hT)

/-- Lower bound `1 ≤ rhoBound isCase1 T` for `16 ≤ T`. -/
theorem one_le_rhoBound (isCase1 : Bool) {T : ℝ} (hT : 16 ≤ T) :
    1 ≤ rhoBound isCase1 T := by
  have hlogT := two_lt_log_of_sixteen_le hT
  rw [rhoBound_def]; split_ifs
  · have hll := log_log_gt_one_of_sixteen_le hT
    have hlt : Real.log (Real.log T) < Real.log T := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log T); linarith
    exact (one_le_div (by linarith)).mpr hlt.le
  · linarith

/-- Positivity of `rhoBound isCase1 T` for `16 ≤ T`. -/
theorem rhoBound_pos (isCase1 : Bool) {T : ℝ} (hT : 16 ≤ T) : 0 < rhoBound isCase1 T :=
  lt_of_lt_of_le zero_lt_one (one_le_rhoBound isCase1 hT)

private lemma rhoBound_two_mul_add_one_le (isCase1 : Bool) {T : ℝ} (hT : 16 ≤ T) :
    rhoBound isCase1 (2 * T + 1) ≤ 2 * rhoBound isCase1 T := by
  have hlog3 : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have hlog2T : Real.log (2 * T + 1) ≤ 2 * Real.log T := by
    calc Real.log (2 * T + 1) ≤ Real.log (3 * T) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 3 + Real.log T := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log T := by linarith
  rw [rhoBound_def, rhoBound_def]; split_ifs
  · have hll_pos : 0 < Real.log (Real.log T) :=
      zero_lt_one.trans (log_log_gt_one_of_sixteen_le hT)
    have hlogT_pos : 0 < Real.log T := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hT)
    have hll_mono : Real.log (Real.log T) ≤ Real.log (Real.log (2 * T + 1)) :=
      Real.log_le_log hlogT_pos (Real.log_le_log (by linarith) (by linarith))
    calc Real.log (2 * T + 1) / Real.log (Real.log (2 * T + 1))
        ≤ Real.log (2 * T + 1) / Real.log (Real.log T) :=
          div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hll_pos hll_mono
      _ ≤ (2 * Real.log T) / Real.log (Real.log T) :=
          div_le_div_of_nonneg_right hlog2T hll_pos.le
      _ = 2 * (Real.log T / Real.log (Real.log T)) := by ring
  · exact hlog2T

private lemma analyticOrderNatAt_xiFunction_eq_divisor_toNat {H : SelbergLFunction}
    (hH : H.IsSelbergClass) (z : ℂ) :
    analyticOrderNatAt H.xiFunction z = (MeromorphicOn.divisor H.xiFunction Set.univ z).toNat := by
  have hmer : MeromorphicOn H.xiFunction Set.univ := fun w _ ↦
    (hH.xiEntire.analyticAt w).meromorphicAt
  rw [MeromorphicOn.divisor_apply hmer (Set.mem_univ z),
    (hH.xiEntire.analyticAt z).meromorphicOrderAt_eq]
  have htop := analyticOrderAt_xiFunction_ne_top' hH z
  cases h : analyticOrderAt H.xiFunction z with
  | top => exact absurd h htop
  | coe n => simp [analyticOrderNatAt, h]

private lemma sum_analyticOrderNatAt_le_zeroCount {H : SelbergLFunction} (hH : H.IsSelbergClass)
    (S : Finset ℝ) (R : Set ℂ)
    (hSR : ∀ γ ∈ S, (1 / 2 + Complex.I * (γ : ℂ)) ∈ R)
    (hRfin : (R ∩ Function.support
      (fun z ↦ (MeromorphicOn.divisor H.xiFunction Set.univ z).toNat)).Finite) :
    ∑ γ ∈ S, analyticOrderNatAt H.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) ≤
      TauCeti.zeroCount H.xiFunction Set.univ R := by
  classical
  let ι : ℝ → ℂ := fun γ ↦ 1 / 2 + Complex.I * (γ : ℂ)
  have hinj : Function.Injective ι := fun a b hab ↦ by
    have hI : Complex.I * (a : ℂ) = Complex.I * (b : ℂ) := by linear_combination hab
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hI)
  let g : ℂ → ℕ := fun z ↦ (MeromorphicOn.divisor H.xiFunction Set.univ z).toNat
  let F_supp : Finset ℂ := hRfin.toFinset
  have hsum_eq : ∑ γ ∈ S, analyticOrderNatAt H.xiFunction (ι γ) = ∑ z ∈ S.image ι, g z := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    exact Finset.sum_congr rfl fun γ _ ↦ analyticOrderNatAt_xiFunction_eq_divisor_toNat hH (ι γ)
  have himg_sub : ∑ z ∈ S.image ι, g z = ∑ z ∈ (S.image ι) ∩ F_supp, g z := by
    refine (Finset.sum_subset Finset.inter_subset_left fun z hz hnot ↦ ?_).symm
    rcases Finset.mem_image.mp hz with ⟨γ, hγ, rfl⟩
    by_contra h0
    exact hnot (Finset.mem_inter.mpr ⟨hz, hRfin.mem_toFinset.mpr ⟨hSR γ hγ, h0⟩⟩)
  rw [hsum_eq, himg_sub, TauCeti.zeroCount_def, finsum_mem_def]
  have hfin_eq : ∑ z ∈ F_supp, g z = ∑ᶠ z : ℂ, R.indicator g z := by
    rw [finsum_eq_sum_of_support_subset (s := F_supp) _ fun z hz ↦ ?_]
    · exact Finset.sum_congr rfl fun z hz ↦
        (Set.indicator_of_mem (hRfin.mem_toFinset.mp hz).1 g).symm
    · rw [Function.mem_support] at hz
      by_cases hzR : z ∈ R
      · exact hRfin.mem_toFinset.mpr ⟨hzR, by rwa [Set.indicator_of_mem hzR] at hz⟩
      · exact absurd (Set.indicator_of_notMem hzR g) hz
  rw [← hfin_eq]
  exact Finset.sum_le_sum_of_subset Finset.inter_subset_right

private lemma finite_box_zeroCount_support {H : SelbergLFunction} (hH : H.IsSelbergClass)
    (M : ℝ) :
    ({s : ℂ | |s.im| ≤ M} ∩ Function.support
      (fun z ↦ (MeromorphicOn.divisor H.xiFunction Set.univ z).toNat)).Finite := by
  have hmer : MeromorphicOn H.xiFunction Set.univ := fun z _ ↦
    (hH.xiEntire.analyticAt z).meromorphicAt
  have hfin := TauCeti.zeroCount_support_finite
    (MeromorphicOn.divisor_finite_inter_support_of_isCompact (f := H.xiFunction) (U := Set.univ)
      (R := Metric.closedBall 0 (|M| + 2) ∩
        Function.support (MeromorphicOn.divisor H.xiFunction Set.univ))
      (isCompact_closedBall 0 (|M| + 2)) (Set.subset_univ _) Set.inter_subset_left)
  refine hfin.subset fun z ⟨hzM, hz_supp⟩ ↦ ⟨⟨?_, fun h0 ↦ hz_supp (by simp [h0])⟩, hz_supp⟩
  have hne : H.xiFunction z = 0 := by
    by_contra hne
    have hdiv0 : MeromorphicOn.divisor H.xiFunction Set.univ z = 0 := by
      rw [MeromorphicOn.divisor_apply hmer (Set.mem_univ z),
        (hH.xiEntire.analyticAt z).meromorphicOrderAt_eq]
      simp [analyticOrderAt_eq_zero.mpr (Or.inr hne)]
    exact hz_supp (by simp [hdiv0])
  have hre := hH.re_mem_Icc_of_xiFunction_eq_zero hne
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1 + |M| := add_le_add (abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩)
        ((Set.mem_ofPred_eq.mp hzM).trans (le_abs_self M))
    _ ≤ |M| + 2 := by linarith

private lemma card_zeroOrdinateMultiset_le_zeroCount {H : SelbergLFunction} (hH : H.IsSelbergClass)
    (U : ℝ) :
    (zeroOrdinateMultiset H U).card ≤
      TauCeti.zeroCount H.xiFunction Set.univ {s : ℂ | |s.im| ≤ U} := by
  classical
  let S : Finset ℝ := (zeroOrdinateMultiset H U).toFinset
  have hS : ∀ γ ∈ S, |γ| ≤ U := fun γ hγ ↦ by
    by_contra hgt; push Not at hgt
    have hpos : 0 < (zeroOrdinateMultiset H U).count γ :=
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hγ)
    rw [count_zeroOrdinateMultiset_of_gt hH hgt] at hpos
    omega
  have hcard : (zeroOrdinateMultiset H U).card =
      ∑ γ ∈ S, analyticOrderNatAt H.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) := by
    rw [← Multiset.toFinset_sum_count_eq (zeroOrdinateMultiset H U)]
    exact Finset.sum_congr rfl fun γ hγ ↦ count_zeroOrdinateMultiset hH (hS γ hγ)
  rw [hcard]
  refine sum_analyticOrderNatAt_le_zeroCount hH S {s : ℂ | |s.im| ≤ U} (fun γ hγ ↦ ?_)
    (finite_box_zeroCount_support hH U)
  simp [hS γ hγ]

private lemma card_multisetSymmDiff_le_add {α : Type*} [DecidableEq α] (A B : Multiset α) :
    (multisetSymmDiff A B).card ≤ A.card + B.card := by
  rw [multisetSymmDiff_def, Multiset.card_add]
  exact Nat.add_le_add (Multiset.card_le_card (Multiset.sub_le_self _ _))
    (Multiset.card_le_card (Multiset.sub_le_self _ _))

/-- Unified bound $|Z_F(2T + 1) \triangle Z_G(2T + 1)| \ll T \rho(T)$ covering both Case (i)
and Case (ii) / unconditional zero density. -/
theorem exists_diffZeroCount_le_mul_rhoBound {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) (isCase1 : Bool)
    (hReg : isCase1 = true → HasZeroCoincidenceBound F G) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 16 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → (diffZeroCount F G (2 * T + 1) : ℝ) ≤ C * T * rhoBound isCase1 T := by
  cases isCase1
  · obtain ⟨C_F, hCF, hboxF⟩ := hF.exists_zeroCount_box_le_mul_log
    obtain ⟨C_G, hCG, hboxG⟩ := hG.exists_zeroCount_box_le_mul_log
    refine ⟨6 * (C_F + C_G), by positivity, 16, le_rfl, fun T hT ↦ ?_⟩
    have hU2 : 2 ≤ 2 * T + 1 := by linarith
    have hle_sum : diffZeroCount F G (2 * T + 1) ≤
        (zeroOrdinateMultiset F (2 * T + 1)).card +
          (zeroOrdinateMultiset G (2 * T + 1)).card := by
      classical
      rw [diffZeroCount_def]; exact card_multisetSymmDiff_le_add _ _
    have hbox := add_le_add
      ((Nat.cast_le.mpr (card_zeroOrdinateMultiset_le_zeroCount hF (2 * T + 1))).trans
        (hboxF (2 * T + 1) hU2))
      ((Nat.cast_le.mpr (card_zeroOrdinateMultiset_le_zeroCount hG (2 * T + 1))).trans
        (hboxG (2 * T + 1) hU2))
    have hrho := rhoBound_two_mul_add_one_le false hT
    rw [rhoBound_def, rhoBound_def] at hrho; simp only [Bool.false_eq_true, ↓reduceIte] at hrho
    have hT_pos : 0 < T := by linarith
    have hlog_nn : 0 ≤ Real.log (2 * T + 1) := Real.log_nonneg (by linarith)
    calc (diffZeroCount F G (2 * T + 1) : ℝ)
        ≤ (zeroOrdinateMultiset F (2 * T + 1)).card +
            (zeroOrdinateMultiset G (2 * T + 1)).card := by exact_mod_cast hle_sum
      _ ≤ C_F * (2 * T + 1) * Real.log (2 * T + 1) +
            C_G * (2 * T + 1) * Real.log (2 * T + 1) := hbox
      _ = (C_F + C_G) * (2 * T + 1) * Real.log (2 * T + 1) := by ring
      _ ≤ (C_F + C_G) * (3 * T) * (2 * Real.log T) := by
          gcongr; linarith
      _ = 6 * (C_F + C_G) * T * rhoBound false T := by
          rw [rhoBound_def]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · obtain ⟨C₁, T₁, _, hbound⟩ := hReg rfl
    refine ⟨6 * max C₁ 1, by positivity, max T₁ 16, le_max_right _ _, fun T hT ↦ ?_⟩
    have hT1 : T₁ ≤ 2 * T + 1 := by linarith [(le_max_left T₁ 16).trans hT]
    have hT16 : 16 ≤ T := (le_max_right T₁ 16).trans hT
    have h1 := hbound (2 * T + 1) hT1
    have hrho := rhoBound_two_mul_add_one_le true hT16
    rw [rhoBound_def, rhoBound_def] at hrho; simp only [↓reduceIte] at hrho
    have hll_gt1 := log_log_gt_one_of_sixteen_le (by linarith : 16 ≤ 2 * T + 1)
    have hll_nn : 0 ≤ Real.log (2 * T + 1) / Real.log (Real.log (2 * T + 1)) :=
      div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    calc (diffZeroCount F G (2 * T + 1) : ℝ)
        ≤ C₁ * (2 * T + 1) * (Real.log (2 * T + 1) / Real.log (Real.log (2 * T + 1))) := by
          rw [diffZeroCount_def]; convert h1
      _ ≤ max C₁ 1 * (3 * T) * (2 * rhoBound true T) := by
          refine mul_le_mul (mul_le_mul (le_max_left _ _) (by linarith) (by linarith)
            (by positivity)) ?_ hll_nn (by positivity)
          simpa [rhoBound_def] using hrho
      _ = 6 * max C₁ 1 * T * rhoBound true T := by ring

/-! ### 2. Exceptional Bad-Zero Set $\mathcal{L}(W)$ -/

/-- Exceptional set $\mathcal{L} \subseteq [T, 2T]$ of points $t$ within distance $1 / (W \rho)$
of some uncancelled critical-line zero ordinate $\gamma \in Z_F(\infty) \triangle Z_G(\infty)$. -/
@[expose] def badZeroSet (F G : SelbergLFunction) (T W rho : ℝ) : Set ℝ :=
  {t ∈ Set.Icc T (2 * T) | ∃ γ : ℝ, diffOrd F G γ ≠ 0 ∧ |γ - t| < 1 / (W * rho)}

/-- Definitional expansion of `badZeroSet F G T W rho`. -/
theorem badZeroSet_def (F G : SelbergLFunction) (T W rho : ℝ) :
    badZeroSet F G T W rho =
      {t ∈ Set.Icc T (2 * T) | ∃ γ : ℝ, diffOrd F G γ ≠ 0 ∧ |γ - t| < 1 / (W * rho)} := rfl

/-- Containment `badZeroSet F G T W rho ⊆ Set.Icc T (2 * T)`. -/
theorem badZeroSet_subset_Icc (F G : SelbergLFunction) (T W rho : ℝ) :
    badZeroSet F G T W rho ⊆ Set.Icc T (2 * T) := fun _ ht ↦ ht.1

/-- Measurability of `badZeroSet F G T W rho`. -/
theorem measurableSet_badZeroSet {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) (T W rho : ℝ) :
    MeasurableSet (badZeroSet F G T W rho) := by
  let r : ℝ := 1 / (W * rho)
  by_cases hr : r ≤ 0
  · have hemp : badZeroSet F G T W rho = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ by
      rcases ht.2 with ⟨_, _, hlt⟩; exact absurd hlt (not_lt.mpr (hr.trans (abs_nonneg _)))
    rw [hemp]; exact MeasurableSet.empty
  · push Not at hr
    let U_b : ℝ := |T| + 2 * |T| + r + 1
    let S := (finite_criticalLineZeroOrdinates_diff hF hG U_b).toFinset
    have heq : badZeroSet F G T W rho = Set.Icc T (2 * T) ∩ ⋃ γ ∈ S, Set.Ioo (γ - r) (γ + r) := by
      ext t; constructor
      · rintro ⟨ht, γ, hdiff, hlt⟩
        have hlt_r : |γ - t| < r := hlt
        refine ⟨ht, Set.mem_iUnion₂.mpr ⟨γ, ?_,
          ⟨by linarith [(abs_lt.mp hlt_r).1, (abs_lt.mp hlt_r).2],
           by linarith [(abs_lt.mp hlt_r).1, (abs_lt.mp hlt_r).2]⟩⟩⟩
        rw [(finite_criticalLineZeroOrdinates_diff hF hG U_b).mem_toFinset]
        refine ⟨?_, hdiff⟩
        have ht_abs : |t| ≤ |T| + 2 * |T| := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2, neg_abs_le T, le_abs_self T]
        have hgam : |γ| ≤ |γ - t| + |t| := by simpa using abs_add_le (γ - t) t
        dsimp only [U_b]; linarith
      · rintro ⟨ht, hmem⟩
        rcases Set.mem_iUnion₂.mp hmem with ⟨γ, hγ, hIoo⟩
        rw [(finite_criticalLineZeroOrdinates_diff hF hG U_b).mem_toFinset] at hγ
        rw [Set.mem_Ioo] at hIoo
        change t ∈ Set.Icc T (2 * T) ∧ ∃ γ' : ℝ, diffOrd F G γ' ≠ 0 ∧ |γ' - t| < r
        exact ⟨ht, γ, hγ.2, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    rw [heq]
    exact measurableSet_Icc.inter (Finset.measurableSet_biUnion S fun _ _ ↦ measurableSet_Ioo)

/-- Measure bound $\mathrm{meas}(\mathcal{L}(W)) \ll T / W$ (Section 3). -/
theorem volume_real_badZeroSet_le {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) (isCase1 : Bool)
    (hReg : isCase1 = true → HasZeroCoincidenceBound F G) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 16 ≤ T₀ ∧
      ∀ {T W : ℝ}, T₀ ≤ T → 1 ≤ W →
        volume.real (badZeroSet F G T W (rhoBound isCase1 T)) ≤ C * T / W := by
  obtain ⟨C_z, hCz, T₀, hT₀, hdz⟩ := exists_diffZeroCount_le_mul_rhoBound hF hG isCase1 hReg
  refine ⟨2 * C_z, by positivity, T₀, hT₀, fun {T W} hT hW ↦ ?_⟩
  have hT16 : 16 ≤ T := hT₀.trans hT
  have hrho_ge1 : 1 ≤ rhoBound isCase1 T := one_le_rhoBound isCase1 hT16
  have hrho_pos : 0 < rhoBound isCase1 T := zero_lt_one.trans_le hrho_ge1
  let r : ℝ := 1 / (W * rhoBound isCase1 T)
  have hr_pos : 0 < r := div_pos zero_lt_one (mul_pos (by linarith) hrho_pos)
  have hr_le1 : r ≤ 1 := (div_le_one (mul_pos (by linarith) hrho_pos)).mpr (by nlinarith)
  let S := (finite_criticalLineZeroOrdinates_diff hF hG (2 * T + 1)).toFinset
  have hsub : badZeroSet F G T W (rhoBound isCase1 T) ⊆
      ⋃ γ ∈ S, Set.Ioo (γ - r) (γ + r) := by
    intro t ⟨ht, γ, hdiff, hlt⟩
    refine Set.mem_iUnion₂.mpr ⟨γ, ?_, by linarith [abs_lt.mp hlt], by linarith [abs_lt.mp hlt]⟩
    rw [(finite_criticalLineZeroOrdinates_diff hF hG (2 * T + 1)).mem_toFinset]
    refine ⟨?_, hdiff⟩
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, (abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
  have hvol_fin : volume (⋃ γ ∈ S, Set.Ioo (γ - r) (γ + r)) ≠ ⊤ :=
    (measure_biUnion_finset_le S fun γ ↦ Set.Ioo (γ - r) (γ + r)).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) |>.ne
  have hcard_le : (S.card : ℝ) ≤ C_z * T * rhoBound isCase1 T := by
    have hcard_nat : S.card ≤ ∑ γ ∈ S, (diffOrd F G γ).natAbs := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun γ hγ ↦ ?_
      have hdiff := ((finite_criticalLineZeroOrdinates_diff hF hG (2 * T + 1)).mem_toFinset.mp hγ).2
      exact Int.natAbs_pos.mpr hdiff
    have hsum_nat := sum_natAbs_diffOrd_le_diffZeroCount hF hG fun γ hγ ↦
      ((finite_criticalLineZeroOrdinates_diff hF hG (2 * T + 1)).mem_toFinset.mp hγ).1
    exact ((Nat.cast_le (α := ℝ)).mpr (hcard_nat.trans hsum_nat)).trans (hdz T hT)
  calc volume.real (badZeroSet F G T W (rhoBound isCase1 T))
      ≤ volume.real (⋃ γ ∈ S, Set.Ioo (γ - r) (γ + r)) := measureReal_mono hsub hvol_fin
    _ ≤ ∑ γ ∈ S, volume.real (Set.Ioo (γ - r) (γ + r)) := measureReal_biUnion_finset_le S _
    _ = (S.card : ℝ) * (2 * r) := by
        simp_rw [Real.volume_real_Ioo, show ∀ γ : ℝ, γ + r - (γ - r) = 2 * r by intro; ring,
          max_eq_left (by linarith : 0 ≤ 2 * r), Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_z * T * rhoBound isCase1 T) * (2 * r) := by gcongr
    _ = 2 * C_z * T / W := by dsimp only [r]; field_simp [hrho_pos.ne', (by linarith : W ≠ 0)]

/-! ### 3. Outer Shell Tail Bound and Good-Set Zero-Sum Estimate -/

private lemma tsum_zeroSumTerm_eq {H : SelbergLFunction} (hH : H.IsSelbergClass)
    (t : ℝ) {L : ℝ} (hL : 0 < L) {μ : ℕ} (hμ : 3 ≤ μ) :
    Summable (fun γ : ℝ ↦ (analyticOrderNatAt H.xiFunction
        (1 / 2 + Complex.I * (γ : ℂ)) : ℂ) * (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ)) ∧
      zeroSumTerm H t L (μ : ℝ) = ∑' γ : ℝ,
        (analyticOrderNatAt H.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) : ℂ) *
          (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ) := by
  let S_H : Set ℝ := {γ : ℝ | H.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) = 0}
  let f : ℝ → ℂ := fun γ ↦ (analyticOrderNatAt H.xiFunction
      (1 / 2 + Complex.I * (γ : ℂ)) : ℂ) * (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ)
  have hsupp : Function.support f ⊆ S_H := fun γ hγ ↦ by
    by_contra hnot
    have h0 : analyticOrderAt H.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hnot)
    have hf0 : f γ = 0 := by dsimp only [f]; rw [analyticOrderNatAt, h0]; simp
    exact hγ hf0
  have hsum_sub : Summable (f ∘ Subtype.val : ↑S_H → ℂ) :=
    summable_zeroSumTerm hH t hL (by exact_mod_cast hμ)
  have hsum_ind : Summable (S_H.indicator f) := summable_subtype_iff_indicator.mp hsum_sub
  have heq_f : S_H.indicator f = f := by
    ext γ; by_cases hγ : γ ∈ S_H
    · exact Set.indicator_of_mem hγ f
    · rw [Set.indicator_of_notMem hγ]
      exact (not_not.mp fun hne ↦ hγ (hsupp (Function.mem_support.mpr hne))).symm
  refine ⟨by change Summable f; rw [← heq_f]; exact hsum_ind, ?_⟩
  rw [zeroSumTerm_def]
  exact tsum_subtype_eq_of_support_subset hsupp

private lemma sum_le_sum_cover {α β : Type*} (s : Finset α) (I : Finset β)
    (P : β → α → Prop) [∀ b, DecidablePred (P b)] {g : α → ℝ} (hg : ∀ x ∈ s, 0 ≤ g x)
    (hcov : ∀ x ∈ s, ∃ b ∈ I, P b x) :
    ∑ x ∈ s, g x ≤ ∑ b ∈ I, ∑ x ∈ s.filter (P b), g x := by
  classical
  have hrhs : ∑ b ∈ I, ∑ x ∈ s.filter (P b), g x =
      ∑ x ∈ s, ∑ b ∈ I, if P b x then g x else 0 := by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  obtain ⟨b₀, hb₀, hP⟩ := hcov x hx
  calc g x = if P b₀ x then g x else 0 := (ite_eq_left_iff.mpr fun h ↦ absurd hP h).symm
    _ ≤ ∑ b ∈ I, if P b x then g x else 0 :=
        Finset.single_le_sum (f := fun b ↦ if P b x then g x else 0)
          (fun b _ ↦ by by_cases hb : P b x <;> simp [hb, hg x hx]) hb₀

private lemma exists_outer_zeroSum_shell_bound {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) :
    ∃ C_out : ℝ, 0 < C_out ∧ ∀ {T L : ℝ} {μ : ℕ}, 16 ≤ T → 4 ≤ L → 3 ≤ μ →
      ∀ t ∈ Set.Icc T (2 * T),
        ‖∑' γ : ↑(Set.Icc (T - 1) (2 * T + 1))ᶜ,
            (diffOrd F G γ.1 : ℂ) * (farmerFourier (μ : ℝ) (L * (γ.1 - t)) : ℂ)‖ ≤
          C_out * farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) * Real.log T := by
  obtain ⟨C_F, hCF, hbandF⟩ := hF.exists_zeroCount_band_le_log
  obtain ⟨C_G, hCG, hbandG⟩ := hG.exists_zeroCount_band_le_log
  have hsum2 : Summable fun m : ℕ ↦ ((m : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2 : ℝ))
  have hsum3 : Summable fun m : ℕ ↦ ((m : ℝ) ^ (3 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (3 : ℝ))
  let S_p : ℝ := 2 * (∑' m : ℕ, ((m : ℝ) ^ (3 : ℝ))⁻¹) + ∑' m : ℕ, ((m : ℝ) ^ (2 : ℝ))⁻¹
  have hS_p_pos : 0 < S_p := by
    have h1 : (0 : ℝ) < (((1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by norm_num
    have h2 : (((1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ ≤ ∑' m : ℕ, ((m : ℝ) ^ (2 : ℝ))⁻¹ :=
      hsum2.le_tsum 1 fun _ _ ↦ by positivity
    have h3 : 0 ≤ ∑' m : ℕ, ((m : ℝ) ^ (3 : ℝ))⁻¹ := tsum_nonneg fun _ ↦ by positivity
    dsimp only [S_p]; linarith
  let C_out : ℝ := 2 * (C_F + C_G) * S_p
  refine ⟨C_out, by positivity, fun {T L μ} hT hL hμ t ht ↦ ?_⟩
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hL_pos : 0 < L := by linarith
  have hCμ_nn : 0 ≤ farmerConstC (μ : ℝ) := (farmerConstC_pos (by linarith)).le
  have hlogT_ge1 : 1 ≤ Real.log T := (two_lt_log_of_sixteen_le hT).le.trans' (by norm_num)
  let S_in : Set ℝ := Set.Icc (T - 1) (2 * T + 1)
  let term : ℝ → ℂ := fun γ ↦
    (diffOrd F G γ : ℂ) * (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ)
  have hsum_F := (tsum_zeroSumTerm_eq hF t hL_pos hμ).1
  have hsum_G := (tsum_zeroSumTerm_eq hG t hL_pos hμ).1
  have hsum_diff : Summable term := by
    refine (hsum_F.sub hsum_G).congr fun γ ↦ ?_
    dsimp only [term]; rw [diffOrd_def]; push_cast; ring
  have hsum_compl : Summable (fun γ : ↑(S_inᶜ) ↦ term γ.1) :=
    hsum_diff.comp_injective Subtype.val_injective
  have hband_bound : ∀ {a b : ℝ}, b ≤ a + 1 →
      ({γ : ℝ | a ≤ γ ∧ γ ≤ b} ∩ Function.support
        (fun γ ↦ (diffOrd F G γ).natAbs)).Finite →
      ∀ s : Finset (↑(S_inᶜ)), (∀ γ ∈ s, a ≤ γ.1 ∧ γ.1 ≤ b) →
      (∑ γ ∈ s, ((diffOrd F G γ.1).natAbs : ℝ)) ≤ (C_F + C_G) * Real.log (|a| + 2) := by
    intro a b hba _ s hs
    have h1 : ∑ γ ∈ s, (diffOrd F G γ.1).natAbs ≤
        ∑ γ ∈ s.image Subtype.val, (analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) +
          analyticOrderNatAt G.xiFunction (1 / 2 + Complex.I * (γ : ℂ))) := by
      rw [Finset.sum_image (fun x _ y _ h ↦ Subtype.ext h)]
      refine Finset.sum_le_sum fun γ _ ↦ ?_; rw [diffOrd_def]; omega
    rw [Finset.sum_add_distrib] at h1
    have hfin_band : ∀ H : SelbergLFunction, H.IsSelbergClass →
        ({z : ℂ | a ≤ z.im ∧ z.im ≤ a + 1} ∩ Function.support
          (fun z ↦ (MeromorphicOn.divisor H.xiFunction Set.univ z).toNat)).Finite :=
      fun H hH ↦ (finite_box_zeroCount_support hH (|a| + 1)).subset fun z ⟨hz1, hz2⟩ ↦ by
        have hz1' : a ≤ z.im ∧ z.im ≤ a + 1 := hz1
        refine ⟨?_, hz2⟩
        rw [Set.mem_ofPred_eq, abs_le]
        exact ⟨by linarith [hz1'.1, neg_abs_le a], by linarith [hz1'.2, le_abs_self a]⟩
    have hF_cnt := sum_analyticOrderNatAt_le_zeroCount hF (s.image Subtype.val)
      {z : ℂ | a ≤ z.im ∧ z.im ≤ a + 1} (fun γ hγ ↦ by
        rcases Finset.mem_image.mp hγ with ⟨γ', hγ', rfl⟩
        simpa using And.intro (hs γ' hγ').1 ((hs γ' hγ').2.trans hba)) (hfin_band F hF)
    have hG_cnt := sum_analyticOrderNatAt_le_zeroCount hG (s.image Subtype.val)
      {z : ℂ | a ≤ z.im ∧ z.im ≤ a + 1} (fun γ hγ ↦ by
        rcases Finset.mem_image.mp hγ with ⟨γ', hγ', rfl⟩
        simpa using And.intro (hs γ' hγ').1 ((hs γ' hγ').2.trans hba)) (hfin_band G hG)
    have hnat : ∑ γ ∈ s, (diffOrd F G γ.1).natAbs ≤
        TauCeti.zeroCount F.xiFunction Set.univ {z : ℂ | a ≤ z.im ∧ z.im ≤ a + 1} +
        TauCeti.zeroCount G.xiFunction Set.univ {z : ℂ | a ≤ z.im ∧ z.im ≤ a + 1} :=
      h1.trans (Nat.add_le_add hF_cnt hG_cnt)
    calc (∑ γ ∈ s, ((diffOrd F G γ.1).natAbs : ℝ))
        ≤ (TauCeti.zeroCount F.xiFunction Set.univ {z : ℂ | a ≤ z.im ∧ z.im ≤ a + 1} : ℝ) +
            (TauCeti.zeroCount G.xiFunction Set.univ {z : ℂ | a ≤ z.im ∧ z.im ≤ a + 1} : ℝ) := by
          exact_mod_cast hnat
      _ ≤ C_F * Real.log (|a| + 2) + C_G * Real.log (|a| + 2) :=
          add_le_add (hbandF a) (hbandG a)
      _ = (C_F + C_G) * Real.log (|a| + 2) := by ring
  have hfin_sub_bound : ∀ s : Finset (↑(S_inᶜ)),
      ∑ γ ∈ s, ‖term γ.1‖ ≤ C_out * farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) * Real.log T := by
    intro s
    let R : ℝ := ∑ γ ∈ s, (|γ.1 - T| + |γ.1 - 2 * T|)
    let M : ℕ := ⌊R⌋₊ + 2
    let P_L : ℕ → ↑(S_inᶜ) → Prop := fun m γ ↦
      T - ((m : ℝ) + 1) < γ.1 ∧ γ.1 ≤ T - (m : ℝ)
    let P_R : ℕ → ↑(S_inᶜ) → Prop := fun m γ ↦
      2 * T + (m : ℝ) ≤ γ.1 ∧ γ.1 < 2 * T + ((m : ℝ) + 1)
    let P : ℕ → ↑(S_inᶜ) → Prop := fun m γ ↦ P_L m γ ∨ P_R m γ
    have hcov : ∀ γ ∈ s, ∃ m ∈ Finset.Icc 1 M, P m γ := by
      intro γ hγ
      have hnot : γ.1 ∉ Set.Icc (T - 1) (2 * T + 1) := γ.2
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      have hle_R : |γ.1 - T| + |γ.1 - 2 * T| ≤ R :=
        Finset.single_le_sum (f := fun x : ↑(S_inᶜ) ↦ |x.1 - T| + |x.1 - 2 * T|)
          (fun _ _ ↦ by positivity) hγ
      rcases hnot with hlt | hgt
      · let m : ℕ := ⌊T - γ.1⌋₊
        have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ T - γ.1))
        have hmM : m ≤ M := by
          have h1 : (m : ℝ) ≤ T - γ.1 := Nat.floor_le (by linarith)
          have h2 : T - γ.1 ≤ |γ.1 - T| := by rw [abs_sub_comm]; exact le_abs_self _
          have h3 : |γ.1 - T| ≤ R := by linarith [abs_nonneg (γ.1 - 2 * T)]
          have h4 : R < ((⌊R⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one R
          have hM : (M : ℝ) = (⌊R⌋₊ : ℝ) + 2 := by dsimp only [M]; push_cast; ring
          have hm_real : (m : ℝ) ≤ (M : ℝ) := by push_cast at h4; linarith
          exact_mod_cast hm_real
        refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmM⟩, Or.inl ⟨?_, ?_⟩⟩
        · have := Nat.lt_floor_add_one (T - γ.1); linarith
        · have := Nat.floor_le (by linarith : 0 ≤ T - γ.1); linarith
      · let m : ℕ := ⌊γ.1 - 2 * T⌋₊
        have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ γ.1 - 2 * T))
        have hmM : m ≤ M := by
          have h1 : (m : ℝ) ≤ γ.1 - 2 * T := Nat.floor_le (by linarith)
          have h2 : γ.1 - 2 * T ≤ |γ.1 - 2 * T| := le_abs_self _
          have h3 : |γ.1 - 2 * T| ≤ R := by linarith [abs_nonneg (γ.1 - T)]
          have h4 : R < ((⌊R⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one R
          have hM : (M : ℝ) = (⌊R⌋₊ : ℝ) + 2 := by dsimp only [M]; push_cast; ring
          have hm_real : (m : ℝ) ≤ (M : ℝ) := by push_cast at h4; linarith
          exact_mod_cast hm_real
        refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmM⟩, Or.inr ⟨?_, ?_⟩⟩
        · have := Nat.floor_le (by linarith : 0 ≤ γ.1 - 2 * T); linarith
        · have := Nat.lt_floor_add_one (γ.1 - 2 * T); linarith
    classical
    have hsplit_cov := sum_le_sum_cover s (Finset.Icc 1 M) P (g := fun γ ↦ ‖term γ.1‖)
      (fun γ _ ↦ norm_nonneg (term γ.1)) hcov
    have hsplit_LR : ∀ m ∈ Finset.Icc 1 M,
        ∑ γ ∈ s.filter (P m), ‖term γ.1‖ ≤
          (∑ γ ∈ s.filter (P_L m), ‖term γ.1‖) + ∑ γ ∈ s.filter (P_R m), ‖term γ.1‖ :=
      fun m _ ↦ by
        have hsub_u : s.filter (P m) ⊆ s.filter (P_L m) ∪ s.filter (P_R m) := fun γ hγ ↦ by
          simp only [Finset.mem_filter, Finset.mem_union, P] at hγ ⊢
          rcases hγ.2 with hL_ | hR_
          · exact Or.inl ⟨hγ.1, hL_⟩
          · exact Or.inr ⟨hγ.1, hR_⟩
        have hsu := Finset.sum_union_inter (s₁ := s.filter (P_L m)) (s₂ := s.filter (P_R m))
          (f := fun γ ↦ ‖term γ.1‖)
        have hinter_nn : 0 ≤ ∑ γ ∈ s.filter (P_L m) ∩ s.filter (P_R m), ‖term γ.1‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun γ _ _ ↦ norm_nonneg (term γ.1)]
    have hm_bound : ∀ m ∈ Finset.Icc 1 M,
        (∑ γ ∈ s.filter (P_L m), ‖term γ.1‖) + (∑ γ ∈ s.filter (P_R m), ‖term γ.1‖) ≤
          2 * (C_F + C_G) * farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) *
            (2 * ((m : ℝ) ^ (3 : ℝ))⁻¹ + ((m : ℝ) ^ (2 : ℝ))⁻¹) * Real.log T := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_rpow : (m : ℝ) ^ (-(μ : ℝ)) ≤ (m : ℝ) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
      have hterm_pt : ∀ (γ : ↑(S_inᶜ)), (m : ℝ) ≤ |γ.1 - t| →
          ‖term γ.1‖ ≤ ((diffOrd F G γ.1).natAbs : ℝ) *
            (farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) * (m : ℝ) ^ (-3 : ℝ)) := fun γ hdist ↦ by
        have hLγ_pos : 0 < L * |γ.1 - t| := mul_pos hL_pos (lt_of_lt_of_le hm_pos hdist)
        have hne0 : L * (γ.1 - t) ≠ 0 := by
          intro h0; have := congrArg abs h0
          rw [abs_mul, abs_of_pos hL_pos, abs_zero] at this; linarith
        have hf := abs_farmerFourier_le_const_mul_rpow hμ hne0
        rw [abs_mul, abs_of_pos hL_pos, Real.mul_rpow hL_pos.le (abs_nonneg _)] at hf
        have hrpow_m : (|γ.1 - t|) ^ (-(μ : ℝ)) ≤ (m : ℝ) ^ (-(μ : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hm_pos hdist (by linarith)
        dsimp only [term]
        rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
        calc |(diffOrd F G γ.1 : ℝ)| * |farmerFourier (μ : ℝ) (L * (γ.1 - t))|
            ≤ ((diffOrd F G γ.1).natAbs : ℝ) *
                (farmerConstC (μ : ℝ) * (L ^ (-(μ : ℝ)) * (m : ℝ) ^ (-(μ : ℝ)))) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              gcongr
              exact hf.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hrpow_m (Real.rpow_nonneg hL_pos.le _)) hCμ_nn)
          _ ≤ ((diffOrd F G γ.1).natAbs : ℝ) *
                (farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) * (m : ℝ) ^ (-3 : ℝ)) := by
              rw [mul_assoc (farmerConstC (μ : ℝ))]
              gcongr
      have hL_pt : ∑ γ ∈ s.filter (P_L m), ‖term γ.1‖ ≤
          (∑ γ ∈ s.filter (P_L m), ((diffOrd F G γ.1).natAbs : ℝ)) *
            (farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) * (m : ℝ) ^ (-3 : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun γ hγ ↦ hterm_pt γ (by
          have hP := (Finset.mem_filter.mp hγ).2
          have hneg : (m : ℝ) ≤ t - γ.1 := by linarith [ht.1, hP.2]
          exact hneg.trans (by rw [abs_sub_comm]; exact le_abs_self _))
      have hR_pt : ∑ γ ∈ s.filter (P_R m), ‖term γ.1‖ ≤
          (∑ γ ∈ s.filter (P_R m), ((diffOrd F G γ.1).natAbs : ℝ)) *
            (farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) * (m : ℝ) ^ (-3 : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun γ hγ ↦ hterm_pt γ (by
          have hP := (Finset.mem_filter.mp hγ).2
          have hpos : (m : ℝ) ≤ γ.1 - t := by linarith [ht.2, hP.1]
          exact hpos.trans (le_abs_self _))
      have hL_fin : ({γ : ℝ | T - ((m : ℝ) + 1) ≤ γ ∧ γ ≤ T - (m : ℝ)} ∩ Function.support
          (fun γ ↦ (diffOrd F G γ).natAbs)).Finite :=
        (finite_criticalLineZeroOrdinates_diff hF hG (|T| + m + 2)).subset fun γ ⟨h1, h2⟩ ↦
          ⟨abs_le.mpr ⟨by linarith [h1.1, neg_abs_le T], by linarith [h1.2, le_abs_self T]⟩,
            fun h0 ↦ h2 (by simp [h0])⟩
      have hR_fin : ({γ : ℝ | 2 * T + (m : ℝ) ≤ γ ∧ γ ≤ 2 * T + ((m : ℝ) + 1)} ∩ Function.support
          (fun γ ↦ (diffOrd F G γ).natAbs)).Finite :=
        (finite_criticalLineZeroOrdinates_diff hF hG (|2 * T| + m + 2)).subset fun γ ⟨h1, h2⟩ ↦
          ⟨abs_le.mpr ⟨by linarith [h1.1, neg_abs_le (2 * T)],
            by linarith [h1.2, le_abs_self (2 * T)]⟩, fun h0 ↦ h2 (by simp [h0])⟩
      have hL_cnt : ∑ γ ∈ s.filter (P_L m), ((diffOrd F G γ.1).natAbs : ℝ) ≤
          (C_F + C_G) * Real.log (|T - ((m : ℝ) + 1)| + 2) :=
        hband_bound (by linarith) hL_fin _ fun γ hγ ↦
          ⟨(Finset.mem_filter.mp hγ).2.1.le, (Finset.mem_filter.mp hγ).2.2⟩
      have hR_cnt : ∑ γ ∈ s.filter (P_R m), ((diffOrd F G γ.1).natAbs : ℝ) ≤
          (C_F + C_G) * Real.log (|2 * T + (m : ℝ)| + 2) :=
        hband_bound (by linarith) hR_fin _ fun γ hγ ↦
          ⟨(Finset.mem_filter.mp hγ).2.1, (Finset.mem_filter.mp hγ).2.2.le⟩
      have hlog_sub : Real.log (|T - ((m : ℝ) + 1)| + 2) ≤ (2 + (m : ℝ)) * Real.log T := by
        have hle : |T - ((m : ℝ) + 1)| + 2 ≤ (3 * T) * ((m : ℝ) + 1) := by
          have : |T - ((m : ℝ) + 1)| ≤ T + ((m : ℝ) + 1) := by
            rw [abs_le]; constructor <;> linarith
          nlinarith
        have h1 : Real.log (|T - ((m : ℝ) + 1)| + 2) ≤ Real.log (3 * T) + Real.log ((m : ℝ) + 1) :=
          (Real.log_le_log (by positivity) hle).trans_eq
            (Real.log_mul (by linarith) (by positivity))
        have hlog3 : Real.log (3 * T) ≤ 2 * Real.log T := by
          rw [Real.log_mul (by norm_num) (by linarith)]
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ T)]
        have hlogm : Real.log ((m : ℝ) + 1) ≤ (m : ℝ) * Real.log T := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)
          nlinarith
        linarith
      have hlog_add : Real.log (|2 * T + (m : ℝ)| + 2) ≤ (2 + (m : ℝ)) * Real.log T := by
        have hle : |2 * T + (m : ℝ)| + 2 ≤ (3 * T) * ((m : ℝ) + 1) := by
          rw [abs_of_nonneg (by positivity)]; nlinarith
        have h1 : Real.log (|2 * T + (m : ℝ)| + 2) ≤ Real.log (3 * T) + Real.log ((m : ℝ) + 1) :=
          (Real.log_le_log (by positivity) hle).trans_eq
            (Real.log_mul (by linarith) (by positivity))
        have hlog3 : Real.log (3 * T) ≤ 2 * Real.log T := by
          rw [Real.log_mul (by norm_num) (by linarith)]
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ T)]
        have hlogm : Real.log ((m : ℝ) + 1) ≤ (m : ℝ) * Real.log T := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)
          nlinarith
        linarith
      have hfac_eq : (2 + (m : ℝ)) * (m : ℝ) ^ (-3 : ℝ) =
          2 * ((m : ℝ) ^ (3 : ℝ))⁻¹ + ((m : ℝ) ^ (2 : ℝ))⁻¹ := by
        have hm3 : (m : ℝ) ^ (-3 : ℝ) = ((m : ℝ) ^ (3 : ℝ))⁻¹ := Real.rpow_neg hm_pos.le 3
        have hm2 : (m : ℝ) * ((m : ℝ) ^ (3 : ℝ))⁻¹ = ((m : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hm_pos.ne']
        rw [hm3, add_mul, hm2]
      calc (∑ γ ∈ s.filter (P_L m), ‖term γ.1‖) + ∑ γ ∈ s.filter (P_R m), ‖term γ.1‖
          ≤ ((C_F + C_G) * ((2 + (m : ℝ)) * Real.log T) +
              (C_F + C_G) * ((2 + (m : ℝ)) * Real.log T)) *
                (farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) * (m : ℝ) ^ (-3 : ℝ)) := by
              refine add_le_add (hL_pt.trans (mul_le_mul_of_nonneg_right
                  (hL_cnt.trans (mul_le_mul_of_nonneg_left hlog_sub (add_nonneg hCF.le hCG.le)))
                  (by positivity)))
                (hR_pt.trans (mul_le_mul_of_nonneg_right
                  (hR_cnt.trans (mul_le_mul_of_nonneg_left hlog_add (add_nonneg hCF.le hCG.le)))
                  (by positivity))) |>.trans_eq (by ring)
        _ = 2 * (C_F + C_G) * farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) *
              ((2 + (m : ℝ)) * (m : ℝ) ^ (-3 : ℝ)) * Real.log T := by ring
        _ = 2 * (C_F + C_G) * farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) *
              (2 * ((m : ℝ) ^ (3 : ℝ))⁻¹ + ((m : ℝ) ^ (2 : ℝ))⁻¹) * Real.log T := by
            rw [hfac_eq]
    have hsum_Icc : ∑ m ∈ Finset.Icc 1 M, (2 * ((m : ℝ) ^ (3 : ℝ))⁻¹ + ((m : ℝ) ^ (2 : ℝ))⁻¹) ≤
        S_p := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left
          (hsum3.sum_le_tsum (Finset.Icc 1 M) fun _ _ ↦ by positivity) zero_le_two)
        (hsum2.sum_le_tsum (Finset.Icc 1 M) fun _ _ ↦ by positivity)
    calc ∑ γ ∈ s, ‖term γ.1‖
        ≤ ∑ m ∈ Finset.Icc 1 M, ∑ γ ∈ s.filter (P m), ‖term γ.1‖ := hsplit_cov
      _ ≤ ∑ m ∈ Finset.Icc 1 M, ((∑ γ ∈ s.filter (P_L m), ‖term γ.1‖) +
            ∑ γ ∈ s.filter (P_R m), ‖term γ.1‖) :=
          Finset.sum_le_sum hsplit_LR
      _ ≤ ∑ m ∈ Finset.Icc 1 M, (2 * (C_F + C_G) * farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) *
            (2 * ((m : ℝ) ^ (3 : ℝ))⁻¹ + ((m : ℝ) ^ (2 : ℝ))⁻¹) * Real.log T) :=
          Finset.sum_le_sum hm_bound
      _ = 2 * (C_F + C_G) * farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) *
            (∑ m ∈ Finset.Icc 1 M, (2 * ((m : ℝ) ^ (3 : ℝ))⁻¹ + ((m : ℝ) ^ (2 : ℝ))⁻¹)) *
              Real.log T := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ C_out * farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) * Real.log T := by
          dsimp only [C_out]
          have h1 : 2 * (C_F + C_G) * farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) *
                (∑ m ∈ Finset.Icc 1 M, (2 * ((m : ℝ) ^ (3 : ℝ))⁻¹ + ((m : ℝ) ^ (2 : ℝ))⁻¹)) *
                  Real.log T ≤
              2 * (C_F + C_G) * farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) * S_p * Real.log T := by
            gcongr
          exact h1.trans_eq (by ring)
  refine (norm_tsum_le_tsum_norm hsum_compl.norm).trans ?_
  exact le_of_tendsto hsum_compl.norm.hasSum
    (Filter.Eventually.of_forall fun s ↦ hfin_sub_bound s)

/-- Good-set $L^1$ bound for `zeroSumTerm F - zeroSumTerm G` (eq. (12)). -/
theorem exists_integral_goodSet_zeroSumTerm_sub_le {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    (isCase1 : Bool) (hReg : isCase1 = true → HasZeroCoincidenceBound F G) :
    ∃ C_out C_in : ℝ, 0 < C_out ∧ 0 < C_in ∧ ∃ T₀ : ℝ, 16 ≤ T₀ ∧
      ∀ {T L W : ℝ} {μ : ℕ}, T₀ ≤ T → 4 ≤ L → 1 ≤ W → 3 ≤ μ →
        L * ∫ t in Set.Icc T (2 * T) \ badZeroSet F G T W (rhoBound isCase1 T),
            ‖zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)‖ ≤
          C_out * farmerConstC (μ : ℝ) * T * L ^ (1 - (μ : ℝ)) * Real.log T +
            C_in * T * rhoBound isCase1 T *
              ∫ y in {y : ℝ | L / (W * rhoBound isCase1 T) ≤ |y|}, |farmerFourier (μ : ℝ) y| := by
  obtain ⟨C_out, hC_out, houter⟩ := exists_outer_zeroSum_shell_bound hF hG
  obtain ⟨C_z, hCz, T₀, hT₀, hdz⟩ := exists_diffZeroCount_le_mul_rhoBound hF hG isCase1 hReg
  refine ⟨C_out, C_z, hC_out, hCz, T₀, hT₀, fun {T L W μ} hT hL hW hμ ↦ ?_⟩
  have hT16 : 16 ≤ T := hT₀.trans hT
  have hL_pos : 0 < L := by linarith
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hrho_pos : 0 < rhoBound isCase1 T := rhoBound_pos isCase1 hT16
  let goodSet : Set ℝ := Set.Icc T (2 * T) \ badZeroSet F G T W (rhoBound isCase1 T)
  let S_in : Set ℝ := Set.Icc (T - 1) (2 * T + 1)
  let S_fin : Finset ℝ :=
    (finite_criticalLineZeroOrdinates_diff hF hG (2 * T + 1)).toFinset.filter
      (fun γ ↦ T - 1 ≤ γ ∧ γ ≤ 2 * T + 1)
  let outerErr : ℝ := C_out * farmerConstC (μ : ℝ) * L ^ (-(μ : ℝ)) * Real.log T
  have hpt : ∀ t ∈ Set.Icc T (2 * T),
      ‖zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)‖ ≤
        (∑ γ ∈ S_fin, ((diffOrd F G γ).natAbs : ℝ) * |farmerFourier (μ : ℝ) (L * (γ - t))|) +
          outerErr := fun t ht ↦ by
    have hsum_F := tsum_zeroSumTerm_eq hF t hL_pos hμ
    have hsum_G := tsum_zeroSumTerm_eq hG t hL_pos hμ
    have hdiff_tsum : zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ) =
        ∑' γ : ℝ, (diffOrd F G γ : ℂ) * (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ) := by
      rw [hsum_F.2, hsum_G.2, ← hsum_F.1.tsum_sub hsum_G.1]
      refine tsum_congr fun γ ↦ ?_; rw [diffOrd_def]; push_cast; ring
    have hsum_diff : Summable fun γ : ℝ ↦
        (diffOrd F G γ : ℂ) * (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ) := by
      refine (hsum_F.1.sub hsum_G.1).congr fun γ ↦ ?_; rw [diffOrd_def]; push_cast; ring
    have hsplit := hsum_diff.tsum_subtype_add_tsum_subtype_compl S_in
    have hfin_eq : (∑' γ : ↑S_in, (diffOrd F G γ.1 : ℂ) *
          (farmerFourier (μ : ℝ) (L * (γ.1 - t)) : ℂ)) =
        ∑ γ ∈ S_fin, (diffOrd F G γ : ℂ) * (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ) := by
      have hst : (∑' γ : ↑S_in, (diffOrd F G γ.1 : ℂ) *
            (farmerFourier (μ : ℝ) (L * (γ.1 - t)) : ℂ)) =
          ∑' γ : ℝ, S_in.indicator
            (fun γ ↦ (diffOrd F G γ : ℂ) * (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ)) γ :=
        tsum_subtype S_in
          (fun γ ↦ (diffOrd F G γ : ℂ) * (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ))
      rw [hst]
      calc ∑' γ : ℝ, S_in.indicator
              (fun γ ↦ (diffOrd F G γ : ℂ) * (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ)) γ
          = ∑ γ ∈ S_fin, S_in.indicator
              (fun γ ↦ (diffOrd F G γ : ℂ) * (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ)) γ := by
            refine tsum_eq_sum (L := SummationFilter.unconditional ℝ) fun γ hγ ↦ ?_
            by_cases hγ_in : γ ∈ S_in
            · rw [Set.indicator_of_mem hγ_in]
              by_contra h0
              have hdiff0 : diffOrd F G γ ≠ 0 := fun hd ↦ h0 (by simp [hd])
              have hγ_abs : |γ| ≤ 2 * T + 1 := abs_le.mpr ⟨by linarith [hγ_in.1], hγ_in.2⟩
              exact hγ (Finset.mem_filter.mpr
                ⟨(finite_criticalLineZeroOrdinates_diff hF hG (2 * T + 1)).mem_toFinset.mpr
                  ⟨hγ_abs, hdiff0⟩, hγ_in.1, hγ_in.2⟩)
            · exact Set.indicator_of_notMem hγ_in _
        _ = ∑ γ ∈ S_fin, (diffOrd F G γ : ℂ) * (farmerFourier (μ : ℝ) (L * (γ - t)) : ℂ) :=
            Finset.sum_congr rfl fun γ hγ ↦ by
              have hmem := (Finset.mem_filter.mp hγ).2
              exact Set.indicator_of_mem (show γ ∈ S_in from ⟨hmem.1, hmem.2⟩) _
    rw [hdiff_tsum, ← hsplit, hfin_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ (houter hT16 hL hμ t ht))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
    rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  have hgood_ne_top : volume goodSet ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hint_lhs : IntegrableOn
      (fun t ↦ ‖zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)‖) goodSet :=
    ((continuousOn_zeroSumTerm_sub hF hG hE hagree (by linarith) hL hμ).integrableOn_Icc.mono_set
      Set.sdiff_subset).norm
  have hint_term : ∀ γ : ℝ, IntegrableOn
      (fun t ↦ ((diffOrd F G γ).natAbs : ℝ) * |farmerFourier (μ : ℝ) (L * (γ - t))|) goodSet :=
    fun γ ↦
      ((continuous_const.mul ((continuous_farmerFourier hμ_real).comp
        (continuous_const.mul (continuous_const.sub continuous_id))).abs).continuousOn
        |>.integrableOn_Icc.mono_set Set.sdiff_subset)
  have hint_sum_S : IntegrableOn (fun t ↦ ∑ γ ∈ S_fin,
      ((diffOrd F G γ).natAbs : ℝ) * |farmerFourier (μ : ℝ) (L * (γ - t))|) goodSet :=
    (continuous_finset_sum_real S_fin fun γ _ ↦ continuous_const.mul
      ((continuous_farmerFourier hμ_real).comp
        (continuous_const.mul (continuous_const.sub continuous_id))).abs).continuousOn
      |>.integrableOn_Icc.mono_set Set.sdiff_subset
  have hint_rhs : IntegrableOn (fun t ↦ (∑ γ ∈ S_fin,
        ((diffOrd F G γ).natAbs : ℝ) * |farmerFourier (μ : ℝ) (L * (γ - t))|) + outerErr)
      goodSet :=
    hint_sum_S.add (integrableOn_const hgood_ne_top)
  have hint_mono : ∫ t in goodSet, ‖zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)‖ ≤
      (∑ γ ∈ S_fin, ((diffOrd F G γ).natAbs : ℝ) *
        ∫ t in goodSet, |farmerFourier (μ : ℝ) (L * (γ - t))|) +
      volume.real goodSet * outerErr := by
    calc ∫ t in goodSet, ‖zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)‖
        ≤ ∫ t in goodSet, ((∑ γ ∈ S_fin,
            ((diffOrd F G γ).natAbs : ℝ) * |farmerFourier (μ : ℝ) (L * (γ - t))|) + outerErr) :=
          setIntegral_mono_on hint_lhs hint_rhs
            (measurableSet_Icc.diff (measurableSet_badZeroSet hF hG T W (rhoBound isCase1 T)))
            fun t ht ↦ hpt t ht.1
      _ = (∫ t in goodSet, ∑ γ ∈ S_fin,
            ((diffOrd F G γ).natAbs : ℝ) * |farmerFourier (μ : ℝ) (L * (γ - t))|) +
          ∫ _ in goodSet, outerErr :=
          integral_add hint_sum_S (integrableOn_const hgood_ne_top)
      _ = (∑ γ ∈ S_fin, ((diffOrd F G γ).natAbs : ℝ) *
            ∫ t in goodSet, |farmerFourier (μ : ℝ) (L * (γ - t))|) +
          volume.real goodSet * outerErr := by
          rw [MeasureTheory.integral_finsetSum S_fin fun γ _ ↦ hint_term γ, setIntegral_const,
            smul_eq_mul]
          congr 1; refine Finset.sum_congr rfl fun γ _ ↦ integral_const_mul _ _
  let A : ℝ := L / (W * rhoBound isCase1 T)
  have hinner_term : ∀ γ ∈ S_fin,
      ∫ t in goodSet, |farmerFourier (μ : ℝ) (L * (γ - t))| ≤
        (1 / L) * ∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y| := fun γ hγ ↦ by
    have hdiff0 : diffOrd F G γ ≠ 0 :=
      ((finite_criticalLineZeroOrdinates_diff hF hG (2 * T + 1)).mem_toFinset.mp
        (Finset.mem_filter.mp hγ).1).2
    let tailSet : Set ℝ := {t : ℝ | A ≤ |L * (t - γ)|}
    have hsub : goodSet ⊆ tailSet := fun t ⟨ht_icc, ht_not⟩ ↦ by
      have hdist : 1 / (W * rhoBound isCase1 T) ≤ |γ - t| := by
        by_contra hlt; push Not at hlt
        exact ht_not ⟨ht_icc, γ, hdiff0, hlt⟩
      change A ≤ |L * (t - γ)|
      rw [abs_mul, abs_of_pos hL_pos, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hdist hL_pos.le).trans_eq' (by dsimp only [A]; ring)
    have hint_global : Integrable fun t : ℝ ↦ |farmerFourier (μ : ℝ) (L * (t - γ))| :=
      (((integrable_farmerFourier hμ_real).abs).comp_mul_left' hL_pos.ne').comp_sub_right γ
    have hmeas_y : MeasurableSet {y : ℝ | A ≤ |y|} :=
      measurableSet_Ici.preimage continuous_abs.measurable
    have hmeas_t : MeasurableSet tailSet :=
      measurableSet_Ici.preimage
        (continuous_abs.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable
    calc ∫ t in goodSet, |farmerFourier (μ : ℝ) (L * (γ - t))|
        = ∫ t in goodSet, |farmerFourier (μ : ℝ) (L * (t - γ))| :=
          setIntegral_congr_fun
            (measurableSet_Icc.diff (measurableSet_badZeroSet hF hG T W (rhoBound isCase1 T)))
            fun t _ ↦ by
              rw [show L * (γ - t) = -(L * (t - γ)) by ring, farmerFourier_neg]
      _ ≤ ∫ t in tailSet, |farmerFourier (μ : ℝ) (L * (t - γ))| :=
          setIntegral_mono_set hint_global.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hsub.eventuallySubset
      _ = ∫ t : ℝ,
            ({y : ℝ | A ≤ |y|}.indicator fun y ↦ |farmerFourier (μ : ℝ) y|) (L * (t - γ)) := by
          rw [← integral_indicator hmeas_t]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          by_cases ht : A ≤ |L * (t - γ)|
          · have ht1 : t ∈ tailSet := ht
            have ht2 : L * (t - γ) ∈ {y : ℝ | A ≤ |y|} := ht
            simp [ht1, ht2]
          · have ht1 : t ∉ tailSet := ht
            have ht2 : L * (t - γ) ∉ {y : ℝ | A ≤ |y|} := ht
            simp [ht1, ht2]
      _ = ∫ u : ℝ, ({y : ℝ | A ≤ |y|}.indicator fun y ↦ |farmerFourier (μ : ℝ) y|) (L * u) :=
          integral_sub_right_eq_self
            (fun u : ℝ ↦ ({y : ℝ | A ≤ |y|}.indicator fun y ↦ |farmerFourier (μ : ℝ) y|) (L * u))
            γ
      _ = (1 / L) * ∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y| := by
          have hsc := Measure.integral_comp_mul_left
            (g := {y : ℝ | A ≤ |y|}.indicator fun y ↦ |farmerFourier (μ : ℝ) y|) L
          rw [abs_inv, abs_of_pos hL_pos, smul_eq_mul, integral_indicator hmeas_y] at hsc
          simpa [one_div] using hsc
  have hsum_nat := sum_natAbs_diffOrd_le_diffZeroCount hF hG (s := S_fin) (U := 2 * T + 1)
    fun γ hγ ↦ ((finite_criticalLineZeroOrdinates_diff hF hG (2 * T + 1)).mem_toFinset.mp
      (Finset.mem_filter.mp hγ).1).1
  have hsum_real : ∑ γ ∈ S_fin, ((diffOrd F G γ).natAbs : ℝ) ≤ C_z * T * rhoBound isCase1 T := by
    simpa only [Nat.cast_sum] using ((Nat.cast_le (α := ℝ)).mpr hsum_nat).trans (hdz T hT)
  have hvol_le : volume.real goodSet ≤ T :=
    (measureReal_mono Set.sdiff_subset (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans
      (by rw [Real.volume_real_Icc, show 2 * T - T = T by ring, max_eq_left (by linarith)])
  have hint_tail_nn : 0 ≤ ∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y| :=
    setIntegral_nonneg (measurableSet_Ici.preimage continuous_abs.measurable) fun _ _ ↦ abs_nonneg _
  have houter_nn : 0 ≤ outerErr := by
    dsimp only [outerErr]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC_out.le (farmerConstC_pos (by linarith)).le)
      (Real.rpow_nonneg hL_pos.le _)) (Real.log_nonneg (by linarith))
  have hrpow_mul : L * L ^ (-(μ : ℝ)) = L ^ (1 - (μ : ℝ)) := by
    calc L * L ^ (-(μ : ℝ)) = L ^ (1 : ℝ) * L ^ (-(μ : ℝ)) := by rw [Real.rpow_one]
      _ = L ^ ((1 : ℝ) + -(μ : ℝ)) := (Real.rpow_add hL_pos 1 (-(μ : ℝ))).symm
      _ = L ^ (1 - (μ : ℝ)) := by rw [sub_eq_add_neg]
  calc L * ∫ t in goodSet, ‖zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)‖
      ≤ L * ((∑ γ ∈ S_fin, ((diffOrd F G γ).natAbs : ℝ) *
            ((1 / L) * ∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y|)) +
          T * outerErr) := by
        refine mul_le_mul_of_nonneg_left (hint_mono.trans (add_le_add ?_ ?_)) hL_pos.le
        · exact Finset.sum_le_sum fun γ hγ ↦
            mul_le_mul_of_nonneg_left (hinner_term γ hγ) (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_right hvol_le houter_nn
    _ = (∑ γ ∈ S_fin, ((diffOrd F G γ).natAbs : ℝ)) *
          (∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y|) +
        C_out * farmerConstC (μ : ℝ) * T * (L * L ^ (-(μ : ℝ))) * Real.log T := by
        rw [← Finset.sum_mul, mul_add]
        have hcan : L * ((∑ γ ∈ S_fin, ((diffOrd F G γ).natAbs : ℝ)) *
              (1 / L * ∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y|)) =
            (∑ γ ∈ S_fin, ((diffOrd F G γ).natAbs : ℝ)) *
              ∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y| := by
          field_simp [hL_pos.ne']
        rw [hcan]; dsimp only [outerErr]; ring
    _ ≤ C_out * farmerConstC (μ : ℝ) * T * L ^ (1 - (μ : ℝ)) * Real.log T +
        C_z * T * rhoBound isCase1 T * ∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y| := by
        rw [hrpow_mul, add_comm ((∑ γ ∈ S_fin, ((diffOrd F G γ).natAbs : ℝ)) *
          (∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y|))]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum_real hint_tail_nn)

end

end Papers.arxiv_2101_02771
