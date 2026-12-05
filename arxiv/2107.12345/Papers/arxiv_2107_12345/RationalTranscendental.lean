module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of Meromorphic
   functions concerning k-th derivatives and difference operators", arXiv:2107.12345,
   https://arxiv.org/abs/2107.12345. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Papers.arxiv_2107_12345.Defs

import PaperLib.Analysis.Meromorphic.WeierstrassFactorization
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem

/-!
# Rational-Transcendental Dichotomy and Uniform Nevanlinna Estimates

Uniform Nevanlinna value-distribution tools for arbitrary non-constant meromorphic functions on
`ℂ` (covering both non-constant rational functions and transcendental meromorphic functions):

1. Any meromorphic function on `ℂ` with codiscretely vanishing derivative is codiscretely constant.
2. Every meromorphic function `f : ℂ → ℂ` is either rational (`IsRationalFunction`) or
   transcendental (`IsTranscendental`).
3. Every bounded quantity `S =O[atTop] (1 : ℝ → ℝ)` is a small error term (`IsSmallError f S`) for
   any non-constant meromorphic function `f`.
4. Logarithmic derivative proximity `proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤` and
   `proximity (logDeriv f) ⊤` satisfy `IsSmallError f` for every non-constant meromorphic `f`.
5. Nevanlinna's Second Main Theorem with ramification (`secondMainTheorem_ramification`) and its
   `{0, 1, ∞}` specialization hold with `IsSmallError f` error for every non-constant meromorphic
   function `f`.

## Main declarations

* `Papers.arxiv_2107_12345.eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero`
* `Papers.arxiv_2107_12345.isRationalFunction_or_isTranscendental`
* `Papers.arxiv_2107_12345.IsNonConstantMeromorphic.isSmallError_of_isBigO_one`
* `Papers.arxiv_2107_12345.IsNonConstantMeromorphic.isSmallError_proximity_iteratedDeriv_div`
* `Papers.arxiv_2107_12345.IsNonConstantMeromorphic.isSmallError_proximity_logDeriv`
* `Papers.arxiv_2107_12345.IsNonConstantMeromorphic.secondMainTheorem_ramification`

## Source correspondence

Supports Section 2 (Lemmas 2.1–2.11) and Section 3 (Equation (3.1), Case 2
integration of `H ≡ 0`) of `main.tex` (`arXiv:2107.12345v1`).
-/

public section

namespace Papers.arxiv_2107_12345

open Filter MeromorphicOn Metric Polynomial Real Set Topology ValueDistribution
open scoped ENNReal Finset

/-! ### Section 1: Codiscrete Derivative Congruence and Constancy -/

/-- Codiscrete congruence of `deriv` on `ℂ`. -/
theorem deriv_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g) :
    deriv f =ᶠ[codiscrete ℂ] deriv g := by
  rw [EventuallyEq, Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
  intro z
  have h_nhds : f =ᶠ[𝓝[≠] z] g := mem_codiscrete_iff_forall_mem_nhdsNE.mp hfg z
  exact h_nhds.nhdsNE_deriv

/-- Codiscrete congruence of `iteratedDeriv` on `ℂ`. -/
theorem iteratedDeriv_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g) (k : ℕ) :
    iteratedDeriv k f =ᶠ[codiscrete ℂ] iteratedDeriv k g := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hfg
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact deriv_congr_codiscrete ih

/-- If `h : ℂ → ℂ` is meromorphic on `ℂ` and `deriv h =ᶠ[codiscrete ℂ] 0`, then `h` is
codiscretely equal to a complex constant. -/
theorem eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero {h : ℂ → ℂ}
    (hh : Meromorphic h) (hd : deriv h =ᶠ[codiscrete ℂ] 0) :
    ∃ c : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  have hdiv_zero : divisor (deriv h) univ = 0 := by
    rw [divisor_congr_codiscreteWithin hd isOpen_univ]
    exact divisor_const 0
  have hneg : (divisor h univ)⁻ = 0 := by
    have hpole := divisor_deriv_negPart_eq hh
    rw [hdiv_zero] at hpole
    ext z
    have hz := congrArg (fun D : Function.locallyFinsupp ℂ ℤ ↦ D z) hpole
    have h0 : (0 : Function.locallyFinsupp ℂ ℤ)⁻ z = 0 := by simp
    rw [h0] at hz
    have h1 : 0 ≤ (divisor h univ)⁻ z := by simp
    have h2 : 0 ≤ (divisor h univ)⁻.truncate₁ z := by
      have hnn : 0 ≤ (divisor h univ)⁻ := by simp
      exact Function.locallyFinsuppWithin.truncate_nonneg (y := 1) zero_le_one hnn z
    have hz' : 0 = (divisor h univ)⁻ z + (divisor h univ)⁻.truncate₁ z := hz
    have h0z : (0 : Function.locallyFinsupp ℂ ℤ) z = 0 := rfl
    rw [h0z]
    omega
  have hord_nn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt h z := fun z ↦ by
    by_cases htop : meromorphicOrderAt h z = ⊤
    · simp [htop]
    · have hdz : divisor h univ z ≥ 0 := by
        have hz : (divisor h univ)⁻ z = 0 := by
          rw [hneg]; rfl
        rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def] at hz
        omega
      rw [divisor_apply hh.meromorphicOn (mem_univ z)] at hdz
      lift meromorphicOrderAt h z to ℤ using htop with m hm
      simp only [WithTop.untop₀_coe] at hdz
      exact_mod_cast hdz
  set h₀ := toMeromorphicNFOn h univ
  have hh₀_nf : MeromorphicNFOn h₀ univ := meromorphicNFOn_toMeromorphicNFOn h univ
  have hh_eq : h =ᶠ[codiscrete ℂ] h₀ := toMeromorphicNFOn_eqOn_codiscrete hh.meromorphicOn
  have hh₀_an : ∀ z : ℂ, AnalyticAt ℂ h₀ z := fun z ↦ by
    rw [← (hh₀_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hh.meromorphicOn (mem_univ z)]
    exact hord_nn z
  have hh₀_diff : Differentiable ℂ h₀ := fun z ↦ (hh₀_an z).differentiableAt
  have hdh₀_diff : Differentiable ℂ (deriv h₀) := fun z ↦ (hh₀_an z).deriv.differentiableAt
  have hd_eq : deriv h₀ =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) :=
    (deriv_congr_codiscrete hh_eq.symm).trans hd
  have hd_all : ∀ z : ℂ, deriv h₀ z = 0 :=
    eq_of_continuous_of_eventuallyEq_codiscrete hdh₀_diff.continuous continuous_const hd_eq
  have hconst := is_const_of_deriv_eq_zero hh₀_diff hd_all
  exact ⟨h₀ 0, hh_eq.trans (Eventually.of_forall fun z ↦ hconst z 0)⟩

/-! ### Section 2: Small-Error Helpers -/

/-- Any bounded real function `S =O[atTop] (1 : ℝ → ℝ)` satisfies `IsSmallError f S` for every
non-constant meromorphic function `f`. -/
theorem IsNonConstantMeromorphic.isSmallError_of_isBigO_one {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) {S : ℝ → ℝ} (hS : S =O[atTop] (1 : ℝ → ℝ)) :
    IsSmallError f S := by
  rw [isSmallError_def]
  obtain ⟨C, hC⟩ := hS.bound
  set C' := max C 0
  have htend := tendsto_characteristic_top_atTop hf.meromorphic hf.not_eventuallyEq_const
  refine ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦ ?_⟩
  filter_upwards [hC, htend.eventually_ge_atTop (C' / ε)] with r hr hTr _
  have hSr : |S r| ≤ C' := by
    have h1 : ‖S r‖ ≤ C * ‖(1 : ℝ)‖ := by simpa using hr
    rw [Real.norm_eq_abs, norm_one, mul_one] at h1
    exact h1.trans (le_max_left C 0)
  have hεC : C' ≤ ε * characteristic f ⊤ r := by
    have := (div_le_iff₀ hε).mp hTr
    linarith
  exact hSr.trans hεC

/-- A constant function `fun _ ↦ c` satisfies `IsSmallError f` for every non-constant meromorphic
function `f`. -/
theorem IsNonConstantMeromorphic.isSmallError_const {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (c : ℝ) :
    IsSmallError f (fun _ ↦ c) :=
  hf.isSmallError_of_isBigO_one (Asymptotics.isBigO_const_const c one_ne_zero atTop)

/-- Small-error invariance under shifting `f` by a constant `a : ℂ`. -/
theorem IsNonConstantMeromorphic.isSmallError_of_sub_const {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (a : ℂ) {S : ℝ → ℝ}
    (hS : IsSmallError (fun z ↦ f z - a) S) : IsSmallError f S := by
  set K := log⁺ ‖a‖ + Real.log 2
  obtain ⟨E, hE, hle⟩ := (isSmallError_def _ _).mp hS
  have htend := tendsto_characteristic_top_atTop hf.meromorphic hf.not_eventuallyEq_const
  refine (isSmallError_def _ _).mpr ⟨E, hE, fun ε hε ↦ ?_⟩
  filter_upwards [hle (ε / 2) (half_pos hε), htend.eventually_ge_atTop K] with r hr hT hrE
  have h := abs_le.mp
    (abs_characteristic_sub_characteristic_shift_le hf.meromorphic (a₀ := a) (r := r))
  have hT2 : characteristic (fun z ↦ f z - a) ⊤ r ≤ 2 * characteristic f ⊤ r := by linarith
  exact (hr hrE).trans (by nlinarith)

/-- Small-error invariance between `f ^ n` (`n ≥ 1`) and `f`. -/
theorem IsNonConstantMeromorphic.isSmallError_of_pow {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) {n : ℕ} (hn : 1 ≤ n) {S : ℝ → ℝ}
    (hS : IsSmallError (fun z ↦ f z ^ n) S) : IsSmallError f S := by
  have hXn : (Polynomial.X ^ n : ℂ[X]) ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
  obtain ⟨C, hC0, hC⟩ := exists_abs_characteristic_polynomial_comp_sub_le hXn hf.meromorphic
  have hdeg : ((Polynomial.X ^ n : ℂ[X]).natDegree : ℝ) = (n : ℝ) := by simp
  obtain ⟨E, hE, hle⟩ := (isSmallError_def _ _).mp hS
  have htend := tendsto_characteristic_top_atTop hf.meromorphic hf.not_eventuallyEq_const
  refine (isSmallError_def _ _).mpr ⟨E, hE, fun ε hε ↦ ?_⟩
  have hε' : 0 < ε / (2 * (n : ℝ)) := by positivity
  filter_upwards [hle (ε / (2 * (n : ℝ))) hε', htend.eventually_ge_atTop C] with r hr hT hrE
  have h1 := (abs_le.mp (hC r)).2
  rw [hdeg] at h1
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h1
  have hT_pow : characteristic (fun z ↦ f z ^ n) ⊤ r ≤ (2 * (n : ℝ)) * characteristic f ⊤ r := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hT0 : 0 ≤ characteristic f ⊤ r := hC0.trans hT
    nlinarith
  have hmul : ε / (2 * (n : ℝ)) * characteristic (fun z ↦ f z ^ n) ⊤ r ≤
      ε * characteristic f ⊤ r := by
    have hn0 : (2 * (n : ℝ)) ≠ 0 := by positivity
    calc ε / (2 * (n : ℝ)) * characteristic (fun z ↦ f z ^ n) ⊤ r
        ≤ ε / (2 * (n : ℝ)) * ((2 * (n : ℝ)) * characteristic f ⊤ r) :=
          mul_le_mul_of_nonneg_left hT_pow hε'.le
      _ = ε * characteristic f ⊤ r := by field_simp [hn0]
  exact (hr hrE).trans hmul

/-! ### Section 3: Rational vs. Transcendental Dichotomy for Meromorphic Functions -/

private lemma finite_poles_of_frequently_characteristic_le_mul_log {f : ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M)
    (hfreq : ∀ R₀ : ℝ, ∃ R ≥ R₀, characteristic f ⊤ R ≤ M * log R) :
    {z : ℂ | 0 < poleMultiplicity f z}.Finite := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M + 1)
  have hk_pos : 0 < k := by
    have : (1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast (zero_lt_one.trans this)
  by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf k
  have hs_ne : s.Nonempty := Finset.card_pos.mp (hs_card ▸ hk_pos)
  let r₀ : ℝ := max 1 ((s.image (‖·‖)).sup' (hs_ne.image _) id)
  have hr₀_1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀_1
  have hs_norm : ∀ z ∈ s, ‖z‖ ≤ r₀ := fun z hz ↦
    le_trans (Finset.le_sup' id (Finset.mem_image_of_mem (‖·‖) hz)) (le_max_right 1 _)
  classical
  let Ds : Function.locallyFinsupp ℂ ℤ :=
    ∑ z ∈ s, Function.locallyFinsuppWithin.single z 1
  have hsum_gen : ∀ (t : Finset ℂ) (w : ℂ),
      (∑ z ∈ t, Function.locallyFinsuppWithin.single z (1 : ℤ)) w =
        ∑ z ∈ t, Function.locallyFinsuppWithin.single z (1 : ℤ) w := fun t w ↦ by
    induction t using Finset.induction with
    | empty => rfl
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (_ + ·) ih
  have hDs_le : Ds ≤ (divisor f univ)⁻ := fun w ↦ by
    rw [hsum_gen s w]
    by_cases hw : w ∈ s
    · rw [Finset.sum_eq_single w
        (fun z _ hzw ↦ by simp [Function.locallyFinsuppWithin.single_apply, hzw.symm])
        (fun hnot ↦ absurd hw hnot)]
      simp only [Function.locallyFinsuppWithin.single_apply, ↓reduceIte]
      have hpos : 0 < poleMultiplicity f w := hs_sub hw
      rw [poleMultiplicity_def] at hpos
      rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def]
      omega
    · rw [Finset.sum_eq_zero fun z hz ↦ by
        have hzw : w ≠ z := fun h ↦ hw (h ▸ hz)
        simp [Function.locallyFinsuppWithin.single_apply, hzw]]
      exact negPart_nonneg (divisor f univ) w
  obtain ⟨R, hR_ge, hTR⟩ := hfreq (max (r₀ ^ 2) 2)
  have hR_sq : r₀ ^ 2 ≤ R := (le_max_left _ _).trans hR_ge
  have hR2 : 2 ≤ R := (le_max_right _ _).trans hR_ge
  have hR1 : 1 ≤ R := by linarith
  have hr₀R : r₀ ≤ R := by nlinarith
  have hlog_pos : 0 < log R := log_pos (by linarith)
  have hDs_count_le : Ds.logCounting R ≤ M * log R := by
    have hle1 : Ds.logCounting R ≤ ((divisor f univ)⁻).logCounting R :=
      Function.locallyFinsuppWithin.logCounting_le hDs_le hR1
    have hle2 : ((divisor f univ)⁻).logCounting R = logCounting f ⊤ R := by
      rw [ValueDistribution.logCounting_top]
    have hNR : logCounting f ⊤ R ≤ characteristic f ⊤ R := by
      have hp : 0 ≤ proximity f ⊤ R := proximity_nonneg R
      simp only [characteristic, Pi.add_apply]
      linarith
    linarith
  have hDs_count_ge : (k : ℝ) * (log R / 2) ≤ Ds.logCounting R := by
    dsimp only [Ds]
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ z ∈ s, log R / 2 ≤
        (Function.locallyFinsuppWithin.single z 1).logCounting R := fun z hz ↦ by
      have hzR : ‖z‖ ≤ R := (hs_norm z hz).trans hr₀R
      rw [Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const hzR]
      simp only [Int.cast_one, one_mul]
      by_cases hz0 : ‖z‖ ≤ 1
      · have hlogz : log ‖z‖ ≤ 0 := by
          rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
          · rw [← h0, log_zero]
          · exact log_nonpos hpos.le hz0
        linarith
      · push Not at hz0
        have hlogz_le : log ‖z‖ ≤ log r₀ := log_le_log (by linarith) (hs_norm z hz)
        have hsq_log : 2 * log r₀ ≤ log R := by
          have := log_le_log (sq_pos_of_pos hr₀_pos) hR_sq
          rwa [log_pow, Nat.cast_ofNat] at this
        linarith
    calc (k : ℝ) * (log R / 2)
        = ∑ _z ∈ s, (log R / 2) := by simp [hs_card]
      _ ≤ ∑ z ∈ s, (Function.locallyFinsuppWithin.single z 1).logCounting R :=
          Finset.sum_le_sum hterm
  nlinarith

private lemma finite_poly_roots {P : ℂ[X]} (hP : P ≠ 0) : {w : ℂ | P.eval w = 0}.Finite :=
  P.roots.toFinset.finite_toSet.subset fun _ hw ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP]
    exact hw

private lemma poly_eval_ne_zero_codiscrete {P : ℂ[X]} (hP : P ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, P.eval z ≠ 0 := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
  intro z
  have hopen : IsOpen ({w : ℂ | P.eval w = 0} \ {z})ᶜ :=
    ((finite_poly_roots hP).subset sdiff_subset).isClosed.isOpen_compl
  exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
    fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩

/-- **Nevanlinna rational-transcendental dichotomy**: every meromorphic function `f : ℂ → ℂ` is
either a rational function (`ValueDistribution.IsRationalFunction f`) or transcendental
(`ValueDistribution.IsTranscendental f`). -/
theorem isRationalFunction_or_isTranscendental {f : ℂ → ℂ} (hf : Meromorphic f) :
    IsRationalFunction f ∨ IsTranscendental f := by
  by_cases ht : IsTranscendental f
  · exact Or.inr ht
  · left
    rw [isRationalFunction_def]
    have hfreq_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ R₀ : ℝ, ∃ R ≥ R₀, characteristic f ⊤ R ≤ M * log R := by
      rw [isTranscendental_def] at ht
      by_cases hpos : ∀ᶠ r in atTop, 0 < characteristic f ⊤ r
      · have hnot_lim : ¬ Tendsto (fun r : ℝ ↦ log r / characteristic f ⊤ r) atTop (𝓝 0) :=
          fun hlim ↦ ht ⟨hf, hpos, hlim⟩
        rw [Metric.tendsto_atTop] at hnot_lim
        push Not at hnot_lim
        obtain ⟨ε, hε, hfreq⟩ := hnot_lim
        obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
        refine ⟨ε⁻¹, inv_nonneg.mpr hε.le, fun R₀ ↦ ?_⟩
        obtain ⟨R, hR_ge, hdist⟩ := hfreq (max R₀ (max R₁ 2))
        have hR₀ : R₀ ≤ R := (le_max_left _ _).trans hR_ge
        have hRR₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
        have hR2 : 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_ge
        have hT_pos : 0 < characteristic f ⊤ R := hR₁ R hRR₁
        have hlog_nn : 0 ≤ log R := log_nonneg (by linarith)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hT_pos.le),
          le_div_iff₀ hT_pos] at hdist
        exact ⟨R, hR₀, (le_inv_mul_iff₀ hε).mpr (by linarith)⟩
      · rw [eventually_atTop] at hpos
        push Not at hpos
        refine ⟨1, zero_le_one, fun R₀ ↦ ?_⟩
        obtain ⟨R, hR_ge, hle0⟩ := hpos (max R₀ 2)
        have hR₀ : R₀ ≤ R := (le_max_left _ _).trans hR_ge
        have hR2 : 2 ≤ R := (le_max_right _ _).trans hR_ge
        exact ⟨R, hR₀, hle0.trans (by simpa using log_nonneg (by linarith : 1 ≤ R))⟩
    obtain ⟨M, hM0, hfreq⟩ := hfreq_ex
    by_cases hf0 : f =ᶠ[codiscrete ℂ] 0
    · exact ⟨0, hf0.trans (Eventually.of_forall fun z ↦ (evalRatFunc_zero z).symm)⟩
    have hntop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
      hf0 ((hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
    have hfin := finite_poles_of_frequently_characteristic_le_mul_log hM0 hfreq
    let P_set := hfin.toFinset
    let Q : ℂ[X] := ∏ a ∈ P_set, (Polynomial.X - Polynomial.C a) ^ poleMultiplicity f a
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)
    have hQ_mero : Meromorphic Q.eval := fun z ↦ (Q.differentiable.analyticAt z).meromorphicAt
    have hQf_mero : Meromorphic (fun z ↦ Q.eval z * f z) := hQ_mero.fun_mul hf
    have hQf_nn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt (fun w ↦ Q.eval w * f w) z := fun z ↦ by
      have hmul_ord := meromorphicOrderAt_mul (hQ_mero z) (hf z)
      change 0 ≤ meromorphicOrderAt (Q.eval * f) z
      rw [hmul_ord]
      by_cases hpole : 0 < poleMultiplicity f z
      · have hz_mem : z ∈ P_set := hfin.mem_toFinset.mpr hpole
        have hdvd : (Polynomial.X - Polynomial.C z) ^ poleMultiplicity f z ∣ Q :=
          Finset.dvd_prod_of_mem (fun a : ℂ ↦ (Polynomial.X - Polynomial.C a) ^
            poleMultiplicity f a) hz_mem
        obtain ⟨R_poly, hR_poly⟩ := hdvd
        have hQ_eq : Q.eval = fun w ↦ (w - z) ^ poleMultiplicity f z * R_poly.eval w := by
          ext w
          rw [hR_poly]
          simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
        have hpow_an : AnalyticAt ℂ (fun w ↦ (w - z) ^ poleMultiplicity f z) z := by fun_prop
        have hR_an : AnalyticAt ℂ R_poly.eval z := R_poly.differentiable.analyticAt z
        have hord_pow : meromorphicOrderAt (fun w : ℂ ↦ (w - z) ^ poleMultiplicity f z) z =
            (poleMultiplicity f z : WithTop ℤ) := by
          have heq : (fun w : ℂ ↦ (w - z) ^ poleMultiplicity f z) =ᶠ[𝓝[≠] z]
              fun w : ℂ ↦ (w - z) ^ (poleMultiplicity f z : ℤ) • (1 : ℂ) := by
            filter_upwards with w
            simp [zpow_natCast]
          exact (meromorphicOrderAt_eq_int_iff hpow_an.meromorphicAt).mpr
            ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, heq⟩
        have hord_Q : (poleMultiplicity f z : WithTop ℤ) ≤ meromorphicOrderAt Q.eval z := by
          rw [hQ_eq]
          change _ ≤ meromorphicOrderAt ((fun w ↦ (w - z) ^ poleMultiplicity f z) * R_poly.eval) z
          rw [meromorphicOrderAt_mul hpow_an.meromorphicAt hR_an.meromorphicAt, hord_pow]
          exact le_add_of_nonneg_right hR_an.meromorphicOrderAt_nonneg
        have hord_f : meromorphicOrderAt f z = (-(poleMultiplicity f z : ℤ) : WithTop ℤ) := by
          lift meromorphicOrderAt f z to ℤ using hntop z with m hm
          have hdiv : divisor f univ z = m := by
            rw [divisor_apply hf.meromorphicOn (mem_univ z), ← hm]; simp
          have hpm : poleMultiplicity f z = (-m).toNat := by
            rw [poleMultiplicity_def, hdiv]
          have hm_eq : m = -(poleMultiplicity f z : ℤ) := by omega
          exact_mod_cast hm_eq
        rw [hord_f]
        have : (poleMultiplicity f z : WithTop ℤ) + (-(poleMultiplicity f z : ℤ) : WithTop ℤ) = 0 :=
          by exact_mod_cast add_neg_cancel (poleMultiplicity f z : ℤ)
        exact this ▸ add_le_add_left hord_Q _
      · have hpm0 : poleMultiplicity f z = 0 := by omega
        have hf_nn : 0 ≤ meromorphicOrderAt f z := by
          lift meromorphicOrderAt f z to ℤ using hntop z with m hm
          have hdiv : divisor f univ z = m := by
            rw [divisor_apply hf.meromorphicOn (mem_univ z), ← hm]; simp
          rw [poleMultiplicity_def, hdiv] at hpm0
          have hm_nn : 0 ≤ m := by omega
          exact_mod_cast hm_nn
        have hQ_an : AnalyticAt ℂ Q.eval z := Q.differentiable.analyticAt z
        exact add_nonneg hQ_an.meromorphicOrderAt_nonneg hf_nn
    set g := toMeromorphicNFOn (fun z ↦ Q.eval z * f z) univ
    have hg_nf : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn _ univ
    have hg_eq : (fun z ↦ Q.eval z * f z) =ᶠ[codiscrete ℂ] g :=
      toMeromorphicNFOn_eqOn_codiscrete hQf_mero.meromorphicOn
    have hg_diff : Differentiable ℂ g := fun z ↦
      (((hg_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
        (by rw [meromorphicOrderAt_toMeromorphicNFOn hQf_mero.meromorphicOn (mem_univ z)];
            exact hQf_nn z))).differentiableAt
    have hQ_bigO : characteristic Q.eval ⊤ =O[atTop] Real.log := by
      have heval : Q.eval = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) Q) :=
        funext fun z ↦ (evalRatFunc_algebraMap Q z).symm
      rw [heval]
      exact isBigO_characteristic_evalRatFunc_log _
    obtain ⟨C_Q, hCQ_ev⟩ := hQ_bigO.bound
    obtain ⟨R_Q, hRQ⟩ := eventually_atTop.mp hCQ_ev
    set C_Q' := max C_Q 0
    have hg_not_tr : ¬ IsTranscendental g := by
      intro htr
      have hlim := (isTranscendental_def g).mp htr |>.2.2
      obtain ⟨R_pos, hR_pos⟩ := eventually_atTop.mp ((isTranscendental_def g).mp htr |>.2.1)
      set K := C_Q' + M + 1
      have hK_pos : 0 < K := by positivity
      obtain ⟨R_lim, hR_lim⟩ := Metric.tendsto_atTop.mp hlim (2 * K)⁻¹ (by positivity)
      obtain ⟨R, hR_ge, hTR⟩ := hfreq (max 2 (max R_Q (max R_pos R_lim)))
      have hR2 : 2 ≤ R := (le_max_left _ _).trans hR_ge
      have hRRQ : R_Q ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
      have hRRpos : R_pos ≤ R :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_ge
      have hRRlim : R_lim ≤ R :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_ge
      have hR1 : 1 ≤ R := by linarith
      have hlog_pos : 0 < log R := log_pos (by linarith)
      have hTQ : characteristic Q.eval ⊤ R ≤ C_Q' * log R := by
        have h1 := hRQ R hRRQ
        rw [Real.norm_of_nonneg (characteristic_nonneg hR1),
          Real.norm_of_nonneg hlog_pos.le] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le)
      have hTg_le : characteristic g ⊤ R ≤ K * log R := by
        rw [characteristic_congr_codiscrete hg_eq.symm (by linarith : R ≠ 0)]
        have hmul := characteristic_mul_top_le_add hQ_mero hf hR1
        change characteristic (Q.eval * f) ⊤ R ≤ _ at hmul
        calc characteristic (fun z ↦ Q.eval z * f z) ⊤ R
            ≤ characteristic Q.eval ⊤ R + characteristic f ⊤ R := hmul
          _ ≤ C_Q' * log R + M * log R := add_le_add hTQ hTR
          _ ≤ (C_Q' + M + 1) * log R := by nlinarith
      have hTg_pos : 0 < characteristic g ⊤ R := hR_pos R hRRpos
      have hsmall := hR_lim R hRRlim
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hlog_pos hTg_pos),
        div_lt_iff₀ hTg_pos] at hsmall
      have hlt2 : log R < (2 * K)⁻¹ * (K * log R) := lt_of_lt_of_le hsmall
        (mul_le_mul_of_nonneg_left hTg_le (by positivity))
      have hsimp : (2 * K)⁻¹ * (K * log R) = log R / 2 := by field_simp [hK_pos.ne']
      linarith
    rcases exists_eq_polynomial_eval_or_isTranscendental hg_diff with ⟨P, hP⟩ | htr
    · refine ⟨algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q, ?_⟩
      have hrat := evalRatFunc_eq_div_eventuallyEq (p := P) (q := Q) hQ_ne rfl
      filter_upwards [hg_eq, poly_eval_ne_zero_codiscrete hQ_ne, hrat] with z hgz hQz hrz
      rw [hP] at hgz
      dsimp only at hgz
      rw [hrz]
      exact (eq_div_iff hQz).mpr (by linear_combination hgz)
    · exact absurd htr hg_not_tr

/-! ### Section 4: Logarithmic Derivative Proximity for Rational and Non-Constant Meromorphic -/

private noncomputable def ratIterDerivPair (p q : ℂ[X]) : ℕ → ℂ[X] × ℂ[X]
  | 0 => (p, q)
  | k + 1 =>
    let pq := ratIterDerivPair p q k
    (Polynomial.derivative pq.1 * pq.2 - pq.1 * Polynomial.derivative pq.2, pq.2 ^ 2)

private lemma ratIterDerivPair_spec (p q : ℂ[X]) (hq : q ≠ 0) :
    ∀ k : ℕ,
      (ratIterDerivPair p q k).2 ≠ 0 ∧
      (iteratedDeriv k (fun z ↦ p.eval z / q.eval z) =ᶠ[codiscrete ℂ]
        fun z ↦ (ratIterDerivPair p q k).1.eval z / (ratIterDerivPair p q k).2.eval z) ∧
      (ratIterDerivPair p q k).1.degree + q.degree ≤
        p.degree + (ratIterDerivPair p q k).2.degree
  | 0 => ⟨hq, by simp [ratIterDerivPair, iteratedDeriv_zero], le_rfl⟩
  | k + 1 => by
    obtain ⟨hqk, heqk, hdegk⟩ := ratIterDerivPair_spec p q hq k
    set pk := (ratIterDerivPair p q k).1
    set qk := (ratIterDerivPair p q k).2
    refine ⟨pow_ne_zero 2 hqk, ?_, ?_⟩
    · have hd1 : iteratedDeriv (k + 1) (fun z ↦ p.eval z / q.eval z) =ᶠ[codiscrete ℂ]
          deriv (fun z ↦ pk.eval z / qk.eval z) := by
        rw [iteratedDeriv_succ]
        exact deriv_congr_codiscrete heqk
      refine hd1.trans ?_
      filter_upwards [poly_eval_ne_zero_codiscrete hqk] with z hqkz
      have hd_div := ((pk.hasDerivAt z).div (qk.hasDerivAt z) hqkz).deriv
      change deriv (pk.eval / qk.eval) z = _
      simpa [ratIterDerivPair, pk, qk, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow] using hd_div
    · dsimp only [ratIterDerivPair]
      change (Polynomial.derivative pk * qk - pk * Polynomial.derivative qk).degree + q.degree ≤
        p.degree + (qk ^ 2).degree
      have hd_sub : (Polynomial.derivative pk * qk - pk * Polynomial.derivative qk).degree ≤
          pk.degree + qk.degree := by
        refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.degree_mul_le _ _).trans
            (add_le_add_left Polynomial.degree_derivative_le _)
        · exact (Polynomial.degree_mul_le _ _).trans
            (add_le_add_right Polynomial.degree_derivative_le _)
      have hsq : (qk ^ 2).degree = qk.degree + qk.degree := by
        rw [sq, Polynomial.degree_mul]
      rw [hsq]
      calc (Polynomial.derivative pk * qk - pk * Polynomial.derivative qk).degree + q.degree
          ≤ (pk.degree + qk.degree) + q.degree := add_le_add_left hd_sub _
        _ = (pk.degree + q.degree) + qk.degree := by ac_rfl
        _ ≤ (p.degree + qk.degree) + qk.degree := add_le_add_left hdegk _
        _ = p.degree + (qk.degree + qk.degree) := by ac_rfl

private lemma poly_norm_div_eventually_le {A B : ℂ[X]} (hB : B ≠ 0) (hdeg : A.degree ≤ B.degree) :
    ∃ K ≥ (0 : ℝ), ∃ R₀ ≥ (1 : ℝ), ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖A.eval z / B.eval z‖ ≤ K := by
  let d := B.natDegree
  have hndeg : A.natDegree ≤ d := Polynomial.natDegree_le_natDegree hdeg
  let SA : ℝ := ∑ i ∈ Finset.range (d + 1), ‖A.coeff i‖
  let SB : ℝ := ∑ i ∈ Finset.range d, ‖B.coeff i‖
  let b : ℝ := ‖B.leadingCoeff‖
  have hb_pos : 0 < b := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hB)
  have hSA_nn : 0 ≤ SA := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSB_nn : 0 ≤ SB := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨2 * SA / b, by positivity, max 1 (2 * SB / b + 1), le_max_left _ _, fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 _).trans hz
  have hzB : 2 * SB / b + 1 ≤ ‖z‖ := (le_max_right 1 _).trans hz
  have hA_sum : A.eval z = ∑ i ∈ Finset.range (d + 1), A.coeff i * z ^ i :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hndeg) z
  have hA_le : ‖A.eval z‖ ≤ SA * ‖z‖ ^ d := by
    rw [hA_sum]
    calc ‖∑ i ∈ Finset.range (d + 1), A.coeff i * z ^ i‖
        ≤ ∑ i ∈ Finset.range (d + 1), ‖A.coeff i * z ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (d + 1), ‖A.coeff i‖ * ‖z‖ ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_pow]
      _ ≤ ∑ i ∈ Finset.range (d + 1), ‖A.coeff i‖ * ‖z‖ ^ d := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact pow_le_pow_right₀ hz1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = SA * ‖z‖ ^ d := (Finset.sum_mul _ _ _).symm
  have hB_ge : b / 2 * ‖z‖ ^ d ≤ ‖B.eval z‖ := by
    have hB_sum : B.eval z = ∑ i ∈ Finset.range d, B.coeff i * z ^ i + B.leadingCoeff * z ^ d := by
      simpa [d, Polynomial.coeff_natDegree] using
        (B.eval_eq_sum_range z).trans (Finset.sum_range_succ _ B.natDegree)
    rw [hB_sum]
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · rw [hd0]
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]
      change b / 2 ≤ b
      linarith
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
      have hrem : ‖∑ i ∈ Finset.range d, B.coeff i * z ^ i‖ ≤ SB * ‖z‖ ^ m := by
        calc ‖∑ i ∈ Finset.range d, B.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range d, ‖B.coeff i * z ^ i‖ := norm_sum_le _ _
          _ = ∑ i ∈ Finset.range d, ‖B.coeff i‖ * ‖z‖ ^ i := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_pow]
          _ ≤ ∑ i ∈ Finset.range d, ‖B.coeff i‖ * ‖z‖ ^ m := by
              refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              have hid : i ≤ m := by
                have := Finset.mem_range.mp hi
                omega
              exact pow_le_pow_right₀ hz1 hid
          _ = SB * ‖z‖ ^ m := (Finset.sum_mul _ _ _).symm
      have hSB_le : SB ≤ b / 2 * ‖z‖ := by
        have := (div_le_iff₀ hb_pos).mp (by linarith : 2 * SB / b ≤ ‖z‖)
        linarith
      have hrem2 : SB * ‖z‖ ^ m ≤ b / 2 * ‖z‖ ^ d := by
        rw [hm, pow_succ']
        calc SB * ‖z‖ ^ m ≤ (b / 2 * ‖z‖) * ‖z‖ ^ m :=
              mul_le_mul_of_nonneg_right hSB_le (by positivity)
          _ = b / 2 * (‖z‖ * ‖z‖ ^ m) := by ring
      have htri : ‖B.leadingCoeff * z ^ d‖ - ‖∑ i ∈ Finset.range d, B.coeff i * z ^ i‖ ≤
          ‖∑ i ∈ Finset.range d, B.coeff i * z ^ i + B.leadingCoeff * z ^ d‖ := by
        have h := norm_sub_norm_le (B.leadingCoeff * z ^ d)
          (-(∑ i ∈ Finset.range d, B.coeff i * z ^ i))
        simpa [sub_neg_eq_add, add_comm] using h
      have hlead_norm : ‖B.leadingCoeff * z ^ d‖ = b * ‖z‖ ^ d := by
        rw [norm_mul, norm_pow]
      linarith
  have hzd_pos : 0 < ‖z‖ ^ d := pow_pos (zero_lt_one.trans_le hz1) d
  have hB_pos : 0 < ‖B.eval z‖ := lt_of_lt_of_le (by positivity) hB_ge
  rw [norm_div, div_le_iff₀ hB_pos]
  calc ‖A.eval z‖ ≤ SA * ‖z‖ ^ d := hA_le
    _ = (2 * SA / b) * (b / 2 * ‖z‖ ^ d) := by field_simp [hb_pos.ne']
    _ ≤ (2 * SA / b) * ‖B.eval z‖ :=
      mul_le_mul_of_nonneg_left hB_ge (by positivity)

/-- For any non-constant meromorphic function `f : ℂ → ℂ` and any `k : ℕ`, the proximity function
`proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤` satisfies `IsSmallError f`. -/
theorem IsNonConstantMeromorphic.isSmallError_proximity_iteratedDeriv_div {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (k : ℕ) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r) := by
  rcases isRationalFunction_or_isTranscendental hf.meromorphic with hrat | htr
  · obtain ⟨q, hq⟩ := (isRationalFunction_def f).mp hrat
    have hq0 : q ≠ 0 := fun h0 ↦ by
      subst h0
      exact hf.not_eventuallyEq_const ⟨0, hq.trans (Eventually.of_forall evalRatFunc_zero)⟩
    set p := q.num
    set d := q.denom
    have hp0 : p ≠ 0 := RatFunc.num_ne_zero hq0
    have hd0 : d ≠ 0 := RatFunc.denom_ne_zero q
    obtain ⟨hdk0, heqk, hdegk⟩ := ratIterDerivPair_spec p d hd0 k
    set pk := (ratIterDerivPair p d k).1
    set dk := (ratIterDerivPair p d k).2
    have hqd : f =ᶠ[codiscrete ℂ] fun z ↦ p.eval z / d.eval z :=
      hq.trans (Eventually.of_forall (evalRatFunc_def q))
    have hfk_eq : iteratedDeriv k f =ᶠ[codiscrete ℂ] fun z ↦ pk.eval z / dk.eval z :=
      (iteratedDeriv_congr_codiscrete hqd k).trans heqk
    have hquot_eq : (fun z ↦ iteratedDeriv k f z / f z) =ᶠ[codiscrete ℂ]
        fun z ↦ (pk * d).eval z / (dk * p).eval z := by
      filter_upwards [hfk_eq, hqd, poly_eval_ne_zero_codiscrete hp0,
        poly_eval_ne_zero_codiscrete hd0, poly_eval_ne_zero_codiscrete hdk0]
        with z hfkz hqz hpz hdz hdkz
      rw [hfkz, hqz]
      simp only [Polynomial.eval_mul]
      field_simp [hpz, hdz, hdkz]
    have hdeg_prod : (pk * d).degree ≤ (dk * p).degree := by
      calc (pk * d).degree ≤ pk.degree + d.degree := Polynomial.degree_mul_le _ _
        _ ≤ p.degree + dk.degree := hdegk
        _ = dk.degree + p.degree := add_comm _ _
        _ = (dk * p).degree := Polynomial.degree_mul.symm
    obtain ⟨K, hK0, R₀, hR₀1, hbd⟩ :=
      poly_norm_div_eventually_le (mul_ne_zero hdk0 hp0) hdeg_prod
    refine hf.isSmallError_of_isBigO_one ?_
    rw [Asymptotics.isBigO_iff]
    refine ⟨log⁺ K, ?_⟩
    filter_upwards [eventually_ge_atTop R₀] with r hr
    have hr1 : 1 ≤ r := hR₀1.trans hr
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hprox_eq : proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r =
        proximity (fun z ↦ (pk * d).eval z / (dk * p).eval z) ⊤ r :=
      proximity_congr_codiscrete hquot_eq hr0
    have hnn : 0 ≤ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r := proximity_nonneg r
    rw [Real.norm_of_nonneg hnn, Pi.one_apply, norm_one, mul_one, hprox_eq, proximity_top]
    have hmero_rat : Meromorphic (fun z ↦ (pk * d).eval z / (dk * p).eval z) :=
      (Meromorphic.fun_div
        (fun z ↦ ((pk * d).differentiable.analyticAt z).meromorphicAt)
        (fun z ↦ ((dk * p).differentiable.analyticAt z).meromorphicAt))
    have hint : CircleIntegrable (fun z ↦ log⁺ ‖(pk * d).eval z / (dk * p).eval z‖) 0 r :=
      hmero_rat.meromorphicOn.circleIntegrable_posLog_norm
    have hmono := circleAverage_mono hint (circleIntegrable_const (log⁺ K) 0 r) fun z hz ↦ by
      have hzr : ‖z‖ = r := by simpa [abs_of_pos (zero_lt_one.trans_le hr1)] using hz
      exact posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _))
        (hbd z (hr.trans_eq hzr.symm))
    rwa [circleAverage_const] at hmono
  · exact PaperLib.ValueDistribution.proximity_iteratedDeriv_div_isSmallError htr k

/-- For any non-constant meromorphic function `f : ℂ → ℂ`, `proximity (logDeriv f) ⊤` satisfies
`IsSmallError f`. -/
theorem IsNonConstantMeromorphic.isSmallError_proximity_logDeriv {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) :
    IsSmallError f (fun r ↦ proximity (logDeriv f) ⊤ r) := by
  have heq : logDeriv f = fun z ↦ iteratedDeriv 1 f z / f z := by
    ext z; simp [logDeriv_apply, iteratedDeriv_one]
  rw [heq]
  exact hf.isSmallError_proximity_iteratedDeriv_div 1

/-! ### Section 5: Uniform Second Main Theorem with Ramification -/

private lemma not_deriv_eventuallyEq_zero_nc {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f) :
    ¬ (deriv f =ᶠ[codiscrete ℂ] 0) :=
  fun hd ↦ hf.not_eventuallyEq_const
    (eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero hf.meromorphic hd)

/-- **Nevanlinna's Second Main Theorem with ramification (`IsSmallError` form)** for any
non-constant meromorphic function `f : ℂ → ℂ` (rational or transcendental) and finite target set
`S : Finset ℂ`. -/
theorem IsNonConstantMeromorphic.secondMainTheorem_ramification {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (S : Finset ℂ) :
    ∃ R : ℝ → ℝ, IsSmallError f R ∧ ∀ᶠ r in atTop,
      ((#S : ℝ) - 1) * characteristic f ⊤ r ≤
        truncatedLogCounting f ⊤ r + ∑ a ∈ S, truncatedLogCounting f a r -
          (logCounting (deriv f) 0 r -
            ∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r)) + R r := by
  classical
  have hfm := hf.meromorphic
  have hderiv_nz := not_deriv_eventuallyEq_zero_nc hf
  have hderiv_ntop : ∀ z, meromorphicOrderAt (deriv f) z ≠ ⊤ := fun z htop ↦
    hderiv_nz ((hfm.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
  let F : ℂ → ℂ := fun z ↦ ∑ a ∈ S, (f z - a)⁻¹
  have hF : Meromorphic F := Meromorphic.fun_sum fun a _ ↦ (hfm.fun_sub (Meromorphic.const a)).inv
  obtain ⟨C₁, hC₁⟩ := Real.exists_sum_posLog_inv_norm_sub_le (𝕜 := ℂ) S
  set C₁' := max C₁ 0
  have hC₁' : ∀ w : ℂ, ∑ a ∈ S, log⁺ ‖w - a‖⁻¹ ≤ log⁺ ‖∑ a ∈ S, (w - a)⁻¹‖ + C₁' := fun w ↦
    (hC₁ w).trans (add_le_add_right (le_max_left C₁ 0) _)
  have hF_fac : F =ᶠ[codiscrete ℂ] (deriv f)⁻¹ * ∑ a ∈ S, logDeriv (fun w ↦ f w - a) := by
    filter_upwards [hfm.meromorphicOn.analyticAt_mem_codiscreteWithin,
      hfm.deriv.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hderiv_ntop z]
      with z _ hdz
    simp only [F, Pi.mul_apply, Pi.inv_apply, Finset.sum_apply, logDeriv_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hda : deriv (fun w ↦ f w - a) z = deriv f z := deriv_sub_const a
    rw [hda, div_eq_mul_inv, inv_mul_cancel_left₀ hdz]
  set C_df := max |Real.log ‖deriv f 0‖| |Real.log ‖meromorphicTrailingCoeffAt (deriv f) 0‖|
  let C_shift (a : ℂ) : ℝ :=
    max |Real.log ‖f 0 - a‖| |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ f w - a) 0‖| +
      log⁺ ‖a‖ + Real.log 2
  set C_tot := C₁' + C_df + Real.log (#S : ℝ) + ∑ a ∈ S, C_shift a
  let R : ℝ → ℝ := fun r ↦
    proximity (logDeriv f) ⊤ r +
      (∑ a ∈ S, proximity (logDeriv (fun z ↦ f z - a)) ⊤ r) + C_tot
  have hR_small : IsSmallError f R := by
    refine ((hf.isSmallError_proximity_logDeriv).add ?_).add (hf.isSmallError_const C_tot)
    exact IsSmallError.sum S fun a _ ↦
      hf.isSmallError_of_sub_const a ((hf.sub_const a).isSmallError_proximity_logDeriv)
  refine ⟨R, hR_small, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have h_sum_prox : ∑ a ∈ S, proximity f a r ≤ proximity F ⊤ r + C₁' := by
    have hint_a : ∀ a ∈ S, CircleIntegrable (fun z ↦ log⁺ ‖f z - a‖⁻¹) 0 r := fun a _ ↦ by
      have hm := ((hfm.fun_sub (Meromorphic.const a)).fun_inv
        ).meromorphicOn.circleIntegrable_posLog_norm (c := 0) (R := r)
      simpa only [norm_inv] using hm
    have hint_F : CircleIntegrable (fun z ↦ log⁺ ‖F z‖) 0 r :=
      hF.meromorphicOn.circleIntegrable_posLog_norm
    have hmono := circleAverage_mono (CircleIntegrable.sum S hint_a)
      (hint_F.add (circleIntegrable_const C₁' 0 r)) fun z _ ↦ by
      simpa only [Finset.sum_apply, Pi.add_apply] using hC₁' (f z)
    rw [circleAverage_sum hint_a, circleAverage_add hint_F (circleIntegrable_const C₁' 0 r),
      circleAverage_const] at hmono
    simpa only [proximity_coe, proximity_top] using hmono
  have hF_prox : proximity F ⊤ r ≤
      proximity (deriv f) 0 r + ∑ a ∈ S, proximity (logDeriv (fun w ↦ f w - a)) ⊤ r +
        Real.log (#S : ℝ) := by
    rw [proximity_congr_codiscrete hF_fac hr0]
    have hlogD_m : ∀ a ∈ S, Meromorphic (logDeriv (fun w ↦ f w - a)) := fun a _ ↦
      (hfm.fun_sub (Meromorphic.const a)).logDeriv
    have h1 := proximity_mul_top_le hfm.deriv.inv (Meromorphic.sum hlogD_m) r
    have h2 := proximity_sum_top_le S (fun a ↦ logDeriv (fun w ↦ f w - a)) hlogD_m r
    rw [proximity_inv] at h1
    simp only [Pi.add_apply, Finset.sum_apply] at h1 h2
    linarith
  have hfmt_df : proximity (deriv f) 0 r ≤
      characteristic f ⊤ r + truncatedLogCounting f ⊤ r - logCounting (deriv f) 0 r +
        proximity (logDeriv f) ⊤ r + C_df := by
    have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hfm.deriv (R := r))).1
    have hprox_df : proximity (deriv f) ⊤ r ≤
        proximity f ⊤ r + proximity (logDeriv f) ⊤ r := by
      have hfac : deriv f =ᶠ[codiscrete ℂ] f * logDeriv f := by
        filter_upwards [hfm.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
          fun z _ ↦ hf.meromorphicOrderAt_ne_top z] with z hfz
        simp only [Pi.mul_apply, logDeriv_apply]
        exact (mul_div_cancel₀ _ hfz).symm
      rw [proximity_congr_codiscrete hfac hr0]
      exact proximity_mul_top_le hfm hfm.logDeriv r
    have hN_df := logCounting_deriv_top_eq hfm r
    simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv] at hfmt ⊢
    linarith
  have hfmt_a : ∀ a ∈ S,
      characteristic f ⊤ r ≤ proximity f a r + logCounting f a r + C_shift a := fun a _ ↦ by
    have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le hfm (a₀ := a)
      (r := r))).2
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le
      (hfm.fun_sub (Meromorphic.const a)) (R := r))).2
    have hchar_eq :
        characteristic (fun w ↦ f w - a)⁻¹ ⊤ r = proximity f a r + logCounting f a r := by
      simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv,
        proximity_coe_eq_proximity_sub_const_zero, logCounting_coe_eq_logCounting_sub_const_zero]
      rfl
    dsimp only [C_shift]
    linarith
  have hsum_char : (#S : ℝ) * characteristic f ⊤ r ≤
      (∑ a ∈ S, proximity f a r) + (∑ a ∈ S, logCounting f a r) + ∑ a ∈ S, C_shift a := by
    have h1 := Finset.sum_le_sum hfmt_a
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h1
    linarith
  have hmul_sub : ((#S : ℝ) - 1) * characteristic f ⊤ r =
      (#S : ℝ) * characteristic f ⊤ r - characteristic f ⊤ r := by ring
  have hram_eq : ∑ a ∈ S, truncatedLogCounting f a r -
      (logCounting (deriv f) 0 r -
        ∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r)) =
      ∑ a ∈ S, logCounting f a r - logCounting (deriv f) 0 r := by
    rw [Finset.sum_sub_distrib]; ring
  have hT_f : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
  dsimp only [R, C_tot]
  linarith

/-- Specialization of Nevanlinna's Second Main Theorem with `{0, 1, ∞}` and extra-derivative-zero
counting `extraDerivZeroCounting F` ($N_0(r, 0; F')$). -/
theorem IsNonConstantMeromorphic.secondMainTheorem_zero_one_top_extraDeriv {F : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) :
    ∃ R : ℝ → ℝ, IsSmallError F R ∧ ∀ᶠ r in atTop,
      characteristic F ⊤ r ≤
        truncatedLogCounting F ⊤ r + truncatedLogCounting F 0 r + truncatedLogCounting F 1 r -
          extraDerivZeroCounting F r + R r := by
  classical
  let S : Finset ℂ := {0, 1}
  have hcard : (#S : ℝ) - 1 = 1 := by simp [S]; norm_num
  obtain ⟨R, hR, hbd⟩ := hF.secondMainTheorem_ramification S
  refine ⟨R, hR, ?_⟩
  filter_upwards [hbd, eventually_ge_atTop (1 : ℝ)] with r hr hr1
  rw [hcard, one_mul] at hr
  have h0_coe : ((0 : ℂ) : WithTop ℂ) = 0 := rfl
  have h1_coe : ((1 : ℂ) : WithTop ℂ) = 1 := rfl
  have hS_trunc : ∑ a ∈ S, truncatedLogCounting F a r =
      truncatedLogCounting F 0 r + truncatedLogCounting F 1 r := by
    rw [Finset.sum_pair zero_ne_one, h0_coe, h1_coe]
  have hdiv_le : extraDerivZeroDivisor F +
      ((valueDivisor F 0 - (valueDivisor F 0).truncate₁) +
        (valueDivisor F 1 - (valueDivisor F 1).truncate₁)) ≤
      valueDivisor (deriv F) 0 := by
    intro z
    have h_sum := sum_divisor_sub_truncate_le_divisor_deriv hF.meromorphic S z
    have h_sum' :
        ((valueDivisor F 0 z - (valueDivisor F 0).truncate₁ z) +
          (valueDivisor F 1 z - (valueDivisor F 1).truncate₁ z)) ≤
        valueDivisor (deriv F) 0 z := by
      have h1 : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
      rw [h1, valueDivisor_zero, valueDivisor_coe, valueDivisor_zero]
      simp only [S, Finset.sum_pair zero_ne_one, sub_zero] at h_sum
      exact h_sum
    change extraDerivZeroDivisor F z +
        ((valueDivisor F 0 z - (valueDivisor F 0).truncate₁ z) +
          (valueDivisor F 1 z - (valueDivisor F 1).truncate₁ z)) ≤
      valueDivisor (deriv F) 0 z
    by_cases hz01 : valueMultiplicity F 0 z = 0 ∧ valueMultiplicity F 1 z = 0
    · have hd0 : valueDivisor F 0 z = 0 := by rw [← natCast_valueMultiplicity, hz01.1]; rfl
      have hd1 : valueDivisor F 1 z = 0 := by rw [← natCast_valueMultiplicity, hz01.2]; rfl
      have ht0 : (valueDivisor F 0).truncate₁ z = 0 := by
        change min (valueDivisor F 0 z) 1 = 0
        rw [hd0]; simp
      have ht1 : (valueDivisor F 1).truncate₁ z = 0 := by
        change min (valueDivisor F 1 z) 1 = 0
        rw [hd1]; simp
      rw [extraDerivZeroDivisor_apply, ite_eq_left hz01, hd0, hd1, ht0, ht1,
        ← natCast_valueMultiplicity (deriv F) 0 z]
      omega
    · have hex : extraDerivZeroDivisor F z = 0 := by
        rw [extraDerivZeroDivisor_apply, ite_eq_right hz01]
      rw [hex, zero_add]
      exact h_sum'
  have hcount_le := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, logCounting_valueDivisor,
    logCounting_truncate_valueDivisor, ← extraDerivZeroCounting_def] at hcount_le
  have hS_diff : ∑ a ∈ S, (logCounting F a r - truncatedLogCounting F a r) =
      (logCounting F 0 r - truncatedLogCounting F 0 r) +
        (logCounting F 1 r - truncatedLogCounting F 1 r) := by
    rw [Finset.sum_pair zero_ne_one, h0_coe, h1_coe]
  rw [hS_trunc, hS_diff] at hr
  linarith

end Papers.arxiv_2107_12345
