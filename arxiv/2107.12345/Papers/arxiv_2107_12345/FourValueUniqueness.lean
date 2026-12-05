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

public import Papers.arxiv_2107_12345.FourValueSharing

import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Four-Value IM Sharing Uniqueness for Derivatives and Difference Polynomials

Formalization of the four-value IM uniqueness theorems for $k$-th derivatives and linear
difference polynomials from `arXiv:2107.12345v1`:

1. Stability of `IsRationalFunction`, `IsTranscendental`, `HasOrderLE`, and
   `IsFiniteNevanlinnaOrder` under differentiation, `iteratedDeriv`, and `linearDiffPoly`.
2. **Uniqueness of $f^{(k)}$ and $L(z, f)$ sharing four finite values IM (Theorem 1.13)**: for any
   meromorphic function `f` of finite Nevanlinna order and `1 ≤ k`, if `iteratedDeriv k f` and
   `linearDiffPoly a_coeff c_shift f` share four distinct finite values IM, then
   `iteratedDeriv k f =ᶠ[codiscrete ℂ] linearDiffPoly a_coeff c_shift f`
   (`iteratedDeriv_eventuallyEq_linearDiffPoly_of_sharesIM_four`).
3. **Qi–Li–Yang uniqueness of $f'$ and $\Delta_c f$ sharing four finite values IM
   (Theorem 1.12)**: special case `k = 1`, `L(z, f) = Δ_c f`
   (`deriv_eventuallyEq_fwdDiff_of_sharesIM_four`).

## Main declarations

* `Papers.arxiv_2107_12345.hasOrderLE_deriv`
* `Papers.arxiv_2107_12345.isFiniteNevanlinnaOrder_iteratedDeriv`
* `Papers.arxiv_2107_12345.iteratedDeriv_eventuallyEq_linearDiffPoly_of_sharesIM_four`
* `Papers.arxiv_2107_12345.deriv_eventuallyEq_fwdDiff_of_sharesIM_four`

## Source correspondence

* `main.tex` (`arXiv:2107.12345v1`):
  - Theorem 1.12 (`main.tex:176-178`):
    `deriv_eventuallyEq_fwdDiff_of_sharesIM_four`
  - Theorem 1.13 (`main.tex:180-182, 285-297`):
    `iteratedDeriv_eventuallyEq_linearDiffPoly_of_sharesIM_four`
-/

public section

namespace Papers.arxiv_2107_12345

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
  ValueDistribution
open scoped ENNReal Finset fwdDiff

/-! ### Section 1: Rational, Transcendental, and Growth-Order Stability -/

private lemma isRationalFunction_deriv {g : ℂ → ℂ} (hg : IsRationalFunction g) :
    IsRationalFunction (deriv g) := by
  obtain ⟨q, hq⟩ := (isRationalFunction_def g).mp hg
  set p := q.num
  set d := q.denom
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero q
  let q' : RatFunc ℂ :=
    algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative p * d - p * Polynomial.derivative d) /
      algebraMap ℂ[X] (RatFunc ℂ) (d ^ 2)
  refine (isRationalFunction_def _).mpr ⟨q', ?_⟩
  have hqd : g =ᶠ[codiscrete ℂ] fun z ↦ p.eval z / d.eval z :=
    hq.trans (Eventually.of_forall (evalRatFunc_def q))
  have hden_cod : ∀ᶠ z : ℂ in codiscrete ℂ, d.eval z ≠ 0 := by
    rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
    intro z
    have hfin : ({w : ℂ | d.eval w = 0} \ {z}).Finite :=
      (d.roots.toFinset.finite_toSet.subset fun w hw ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hd0]; exact hw).subset sdiff_subset
    exact mem_of_superset
      (inter_mem_nhdsWithin _ (hfin.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl))
      fun w ⟨hwz, hwc⟩ h0 ↦ hwc ⟨h0, hwz⟩
  filter_upwards [deriv_congr_codiscrete hqd,
    evalRatFunc_eq_div_eventuallyEq (pow_ne_zero 2 hd0) (r := q') rfl,
    hden_cod] with z hdz hq'z hdnz
  rw [hdz, hq'z, ((p.hasDerivAt z).fun_div (d.hasDerivAt z) hdnz).deriv]
  simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]

private lemma isRationalFunction_iteratedDeriv {f : ℂ → ℂ} (hf : IsRationalFunction f) :
    ∀ k : ℕ, IsRationalFunction (iteratedDeriv k f)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact isRationalFunction_deriv (isRationalFunction_iteratedDeriv hf k)

/-- Codiscrete equality on `ℂ` is preserved under argument shift `z ↦ z + c₀`. -/
theorem eventuallyEq_codiscrete_shift {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g) (c₀ : ℂ) :
    (fun z ↦ f (z + c₀)) =ᶠ[codiscrete ℂ] fun z ↦ g (z + c₀) := by
  rw [EventuallyEq, Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
  intro z
  have hmem := mem_codiscrete_iff_forall_mem_nhdsNE.mp hfg (z + c₀)
  have htend : Tendsto (fun u : ℂ ↦ u + c₀) (𝓝[≠] z) (𝓝[≠] (z + c₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.add continuousAt_const).continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun u hu h ↦ hu (add_right_cancel h)⟩
  exact htend.eventually hmem

private lemma isRationalFunction_shift {f : ℂ → ℂ} (hf : IsRationalFunction f) (c₀ : ℂ) :
    IsRationalFunction (fun z ↦ f (z + c₀)) := by
  obtain ⟨q, hq⟩ := (isRationalFunction_def f).mp hf
  let S : ℂ[X] := Polynomial.X + Polynomial.C c₀
  let p₁ : ℂ[X] := q.num.comp S
  let d₁ : ℂ[X] := q.denom.comp S
  have hd₁0 : d₁ ≠ 0 := fun h0 ↦ by
    have hcomp := congrArg (·.comp (Polynomial.X - Polynomial.C c₀)) h0
    simp only [d₁, S, Polynomial.zero_comp, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X] at hcomp
    exact RatFunc.denom_ne_zero q hcomp
  let q₁ : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p₁ / algebraMap ℂ[X] (RatFunc ℂ) d₁
  refine (isRationalFunction_def _).mpr ⟨q₁, ?_⟩
  filter_upwards [eventuallyEq_codiscrete_shift hq c₀,
    evalRatFunc_eq_div_eventuallyEq hd₁0 (r := q₁) rfl] with z hqz hq₁z
  rw [hqz, hq₁z, evalRatFunc_def]
  simp [p₁, d₁, S, Polynomial.eval_comp]

private lemma isRationalFunction_linearDiffPoly {p : ℕ} (a_coeff c_shift : Fin (p + 1) → ℂ)
    {f : ℂ → ℂ} (hf : IsRationalFunction f) :
    IsRationalFunction (linearDiffPoly a_coeff c_shift f) := by
  have hsum : ∀ s : Finset (Fin (p + 1)),
      IsRationalFunction (fun z ↦ ∑ j ∈ s, a_coeff j * f (z + c_shift j)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      exact (isRationalFunction_def _).mpr ⟨0, Eventually.of_forall fun z ↦ by simp⟩
    | insert j t hj ih =>
      obtain ⟨q₁, hq₁⟩ := (isRationalFunction_def _).mp (isRationalFunction_shift hf (c_shift j))
      obtain ⟨q₂, hq₂⟩ := (isRationalFunction_def _).mp ih
      refine (isRationalFunction_def _).mpr ⟨RatFunc.C (a_coeff j) * q₁ + q₂, ?_⟩
      filter_upwards [hq₁, hq₂,
        evalRatFunc_add_eventuallyEq (RatFunc.C (a_coeff j) * q₁) q₂,
        evalRatFunc_mul_eventuallyEq (RatFunc.C (a_coeff j)) q₁] with z h1 h2 hadd hmul
      rw [Finset.sum_insert hj, hadd, hmul, evalRatFunc_C, h1, h2]
  simpa [linearDiffPoly_def] using hsum Finset.univ

private lemma isBigO_characteristic_log_of_deriv_isRationalFunction {g : ℂ → ℂ}
    (hg : Meromorphic g) (hd_rat : IsRationalFunction (deriv g)) :
    characteristic g ⊤ =O[atTop] Real.log := by
  classical
  obtain ⟨q, hq⟩ := (isRationalFunction_def (deriv g)).mp hd_rat
  set g₀ := toMeromorphicNFOn g univ
  have hg₀_nf : MeromorphicNFOn g₀ univ := meromorphicNFOn_toMeromorphicNFOn g univ
  have hg_eq : g =ᶠ[codiscrete ℂ] g₀ := toMeromorphicNFOn_eqOn_codiscrete hg.meromorphicOn
  have hg₀_m : Meromorphic g₀ := hg.congr_codiscrete hg_eq
  have hdg₀_eq : deriv g₀ =ᶠ[codiscrete ℂ] evalRatFunc q :=
    (deriv_congr_codiscrete hg_eq.symm).trans hq
  let P_set : Set ℂ := {z : ℂ | meromorphicOrderAt g₀ z < 0}
  have hP_fin : P_set.Finite := by
    refine (finite_poles_evalRatFunc q).subset fun z hz ↦ ?_
    change meromorphicOrderAt g₀ z < 0 at hz
    lift meromorphicOrderAt g₀ z to ℤ using hz.ne_top with m hm
    have hm_lt : m < 0 := by simpa [← hm] using hz
    have hdg₀_ord : meromorphicOrderAt (deriv g₀) z = ((m - 1 : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr (by omega)) hm.symm
    have hcongr : meromorphicOrderAt (evalRatFunc q) z = meromorphicOrderAt (deriv g₀) z :=
      meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hdg₀_eq.symm z)
    change meromorphicOrderAt (evalRatFunc q) z < 0
    rw [hcongr, hdg₀_ord, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    omega
  have hN_bigO : logCounting g ⊤ =O[atTop] Real.log := by
    refine (IsBigO.of_bound 1 ?_).trans hd_rat.isBigO_characteristic_log
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hN_nn : 0 ≤ logCounting g ⊤ r := by
      rw [← logCounting_valueDivisor]
      exact Function.locallyFinsuppWithin.logCounting_nonneg
        (fun z ↦ by rw [← natCast_valueMultiplicity]; positivity) hr1
    have htr_nn : 0 ≤ truncatedLogCounting g ⊤ r := by
      rw [← logCounting_truncate_valueDivisor]
      exact Function.locallyFinsuppWithin.logCounting_nonneg
        (fun z ↦ by
          change 0 ≤ min (valueDivisor g ⊤ z) 1
          rw [← natCast_valueMultiplicity]; positivity) hr1
    have hdg_eq := logCounting_deriv_top_eq hg r
    have hp_nn : 0 ≤ proximity (deriv g) ⊤ r := proximity_nonneg r
    rw [Real.norm_of_nonneg hN_nn, Real.norm_of_nonneg (characteristic_nonneg hr1), one_mul]
    simp only [characteristic, Pi.add_apply]
    linarith
  let D_roots : Set ℂ := {z : ℂ | q.denom.eval z = 0}
  have hD_fin : D_roots.Finite :=
    q.denom.roots.toFinset.finite_toSet.subset fun w hw ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (RatFunc.denom_ne_zero q)]; exact hw
  have hBad_fin : (P_set ∪ D_roots).Finite := hP_fin.union hD_fin
  let R₀ : ℝ := max 1 ((∑ w ∈ hBad_fin.toFinset, ‖w‖) + 1)
  have hR₀1 : 1 ≤ R₀ := le_max_left 1 _
  have hout_Bad : ∀ w : ℂ, R₀ ≤ ‖w‖ → w ∉ P_set ∪ D_roots := fun w hw hmem ↦ by
    have hle : ‖w‖ ≤ ∑ u ∈ hBad_fin.toFinset, ‖u‖ :=
      Finset.single_le_sum (fun u _ ↦ norm_nonneg u) (hBad_fin.mem_toFinset.mpr hmem)
    have hR₀_eq : (∑ u ∈ hBad_fin.toFinset, ‖u‖) + 1 ≤ R₀ := le_max_right 1 _
    linarith
  have han_g₀ : ∀ w : ℂ, R₀ ≤ ‖w‖ → AnalyticAt ℂ g₀ w := fun w hw ↦ by
    have hnotP : ¬ meromorphicOrderAt g₀ w < 0 := fun h ↦ hout_Bad w hw (Or.inl h)
    exact ((hg₀_nf (mem_univ w)).meromorphicOrderAt_nonneg_iff_analyticAt).mp (not_lt.mp hnotP)
  have hderiv_eq_out : ∀ w : ℂ, R₀ ≤ ‖w‖ → deriv g₀ w = evalRatFunc q w := fun w hw ↦ by
    have hnotD : q.denom.eval w ≠ 0 := fun h ↦ hout_Bad w hw (Or.inr h)
    have han_q : AnalyticAt ℂ (evalRatFunc q) w := by
      rw [show evalRatFunc q = fun x ↦ q.num.eval x / q.denom.eval x
        from funext (evalRatFunc_def q)]
      exact (q.num.differentiable.analyticAt w).fun_div
        (q.denom.differentiable.analyticAt w) hnotD
    have hnhds : evalRatFunc q =ᶠ[𝓝[≠] w] deriv g₀ :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hdg₀_eq.symm w
    have hlim1 : Tendsto (deriv g₀) (𝓝[≠] w) (𝓝 (deriv g₀ w)) :=
      (han_g₀ w hw).deriv.continuousAt.continuousWithinAt.tendsto
    have hlim2 : Tendsto (deriv g₀) (𝓝[≠] w) (𝓝 (evalRatFunc q w)) :=
      (han_q.continuousAt.continuousWithinAt (s := {w}ᶜ)).tendsto.congr' hnhds
    exact tendsto_nhds_unique hlim1 hlim2
  let d_den := q.denom.natDegree
  let S_den : ℝ := ∑ i ∈ Finset.range d_den, ‖q.denom.coeff i‖
  let d_num := q.num.natDegree
  let S_num : ℝ := ∑ i ∈ Finset.range (d_num + 1), ‖q.num.coeff i‖
  have hS_num_nn : 0 ≤ S_num := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let R₁ : ℝ := max R₀ (2 * S_den + 1)
  have hR₁_R₀ : R₀ ≤ R₁ := le_max_left _ _
  have hR₁1 : 1 ≤ R₁ := hR₀1.trans hR₁_R₀
  have hq_bd : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖evalRatFunc q w‖ ≤ 2 * S_num * ‖w‖ ^ d_num := fun w hw ↦ by
    have hw1 : 1 ≤ ‖w‖ := hR₁1.trans hw
    have hwS : 2 * S_den + 1 ≤ ‖w‖ := (le_max_right R₀ _).trans hw
    have hnum_le : ‖q.num.eval w‖ ≤ S_num * ‖w‖ ^ d_num := by
      rw [q.num.eval_eq_sum_range w]
      calc ‖∑ i ∈ Finset.range (d_num + 1), q.num.coeff i * w ^ i‖
          ≤ ∑ i ∈ Finset.range (d_num + 1), ‖q.num.coeff i * w ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (d_num + 1), ‖q.num.coeff i‖ * ‖w‖ ^ d_num := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hw1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (norm_nonneg _)
        _ = S_num * ‖w‖ ^ d_num := (Finset.sum_mul _ _ _).symm
    have hden_ge : (1 / 2 : ℝ) ≤ ‖q.denom.eval w‖ := by
      have hden_sum : q.denom.eval w =
          ∑ i ∈ Finset.range d_den, q.denom.coeff i * w ^ i + q.denom.leadingCoeff * w ^ d_den := by
        simpa [d_den, Polynomial.coeff_natDegree] using
          (q.denom.eval_eq_sum_range w).trans (Finset.sum_range_succ _ q.denom.natDegree)
      rw [hden_sum, (RatFunc.monic_denom q).leadingCoeff, one_mul]
      rcases Nat.eq_zero_or_pos d_den with hd0' | hd_pos
      · rw [hd0']; simp; norm_num
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
        have hrem : ‖∑ i ∈ Finset.range d_den, q.denom.coeff i * w ^ i‖ ≤ S_den * ‖w‖ ^ m := by
          calc ‖∑ i ∈ Finset.range d_den, q.denom.coeff i * w ^ i‖
              ≤ ∑ i ∈ Finset.range d_den, ‖q.denom.coeff i * w ^ i‖ := norm_sum_le _ _
            _ ≤ ∑ i ∈ Finset.range d_den, ‖q.denom.coeff i‖ * ‖w‖ ^ m := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                rw [norm_mul, norm_pow]
                have hid : i ≤ m := by have := Finset.mem_range.mp hi; omega
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 hid) (norm_nonneg _)
            _ = S_den * ‖w‖ ^ m := (Finset.sum_mul _ _ _).symm
        have hS_le : S_den ≤ 1 / 2 * ‖w‖ := by linarith
        have hrem2 : S_den * ‖w‖ ^ m ≤ 1 / 2 * ‖w‖ ^ d_den := by
          rw [hm, pow_succ']
          calc S_den * ‖w‖ ^ m ≤ (1 / 2 * ‖w‖) * ‖w‖ ^ m :=
                mul_le_mul_of_nonneg_right hS_le (by positivity)
            _ = 1 / 2 * (‖w‖ * ‖w‖ ^ m) := by ring
        have htri := norm_sub_norm_le (w ^ d_den)
          (-(∑ i ∈ Finset.range d_den, q.denom.coeff i * w ^ i))
        simp only [sub_neg_eq_add, norm_neg, norm_pow] at htri
        rw [add_comm] at htri
        have hw_pow1 : 1 ≤ ‖w‖ ^ d_den := one_le_pow₀ hw1
        linarith
    have hden_pos : 0 < ‖q.denom.eval w‖ := by linarith
    rw [evalRatFunc_def, norm_div, div_le_iff₀ hden_pos]
    calc ‖q.num.eval w‖ ≤ S_num * ‖w‖ ^ d_num := hnum_le
      _ = (2 * S_num * ‖w‖ ^ d_num) * (1 / 2) := by ring
      _ ≤ (2 * S_num * ‖w‖ ^ d_num) * ‖q.denom.eval w‖ :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hg₀_cont_sph : ContinuousOn g₀ (sphere (0 : ℂ) R₁) := fun w hw ↦ by
    have hw_norm : ‖w‖ = R₁ := by simpa using hw
    exact (han_g₀ w (hR₁_R₀.trans_eq hw_norm.symm)).continuousAt.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := (isCompact_sphere (0 : ℂ) R₁).exists_bound_of_continuousOn hg₀_cont_sph
  let K_amp : ℝ := |B₀| + 4 * S_num + 1
  have hK_amp1 : 1 ≤ K_amp := by
    have : 0 ≤ |B₀| + 4 * S_num := by positivity
    dsimp [K_amp]; linarith
  have hg₀_growth : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖g₀ z‖ ≤ K_amp * ‖z‖ ^ (d_num + 1) := fun z hz ↦ by
    set r := ‖z‖
    have hr1 : 1 ≤ r := hR₁1.trans hz
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    set z₁ : ℂ := (R₁ / r : ℝ) • z
    have hz₁_norm : ‖z₁‖ = R₁ := by
      rw [show z₁ = (R₁ / r : ℝ) • z from rfl, norm_smul,
        Real.norm_of_nonneg (div_nonneg (zero_le_one.trans hR₁1) hr_pos.le),
        div_mul_cancel₀ _ hr_pos.ne']
    have hz₁_sph : z₁ ∈ sphere (0 : ℂ) R₁ := by simpa using hz₁_norm
    have hseg_norm : ∀ w ∈ segment ℝ z₁ z, R₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r := by
      rintro w ⟨u, v, hu, hv, huv, rfl⟩
      have hw_eq : u • z₁ + v • z = (u * (R₁ / r) + v : ℝ) • z := by
        change u • ((R₁ / r : ℝ) • z) + v • z = _
        rw [smul_smul, ← add_smul]
      have hcoeff_nn : 0 ≤ u * (R₁ / r) + v :=
        add_nonneg (mul_nonneg hu (div_nonneg (zero_le_one.trans hR₁1) hr_pos.le)) hv
      have hw_n : ‖u • z₁ + v • z‖ = u * R₁ + v * r := by
        rw [hw_eq, norm_smul, Real.norm_of_nonneg hcoeff_nn, add_mul, mul_assoc,
          div_mul_cancel₀ _ hr_pos.ne']
      rw [hw_n]
      have h1 : R₁ = u * R₁ + v * R₁ := by linear_combination -R₁ * huv
      have h2 : r = u * r + v * r := by linear_combination -r * huv
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hz hv],
        by linarith [mul_le_mul_of_nonneg_left hz hu]⟩
    have hg₀_diff_seg : ∀ w ∈ segment ℝ z₁ z, DifferentiableAt ℂ g₀ w := fun w hw ↦
      (han_g₀ w (hR₁_R₀.trans (hseg_norm w hw).1)).differentiableAt
    have hderiv_seg : ∀ w ∈ segment ℝ z₁ z, ‖deriv g₀ w‖ ≤ 2 * S_num * r ^ d_num := fun w hw ↦ by
      have hn := hseg_norm w hw
      rw [hderiv_eq_out w (hR₁_R₀.trans hn.1)]
      exact (hq_bd w hn.1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hn.2 d_num) (by positivity))
    have hmvt := (convex_segment z₁ z).norm_image_sub_le_of_norm_deriv_le
      hg₀_diff_seg hderiv_seg (left_mem_segment ℝ z₁ z) (right_mem_segment ℝ z₁ z)
    have hdist_seg : ‖z - z₁‖ ≤ 2 * r :=
      (norm_sub_le z z₁).trans (by rw [hz₁_norm]; linarith)
    have hsub_bd : ‖g₀ z - g₀ z₁‖ ≤ 4 * S_num * r ^ (d_num + 1) := by
      calc ‖g₀ z - g₀ z₁‖ ≤ (2 * S_num * r ^ d_num) * ‖z - z₁‖ := hmvt
        _ ≤ (2 * S_num * r ^ d_num) * (2 * r) :=
            mul_le_mul_of_nonneg_left hdist_seg (by positivity)
        _ = 4 * S_num * r ^ (d_num + 1) := by rw [pow_succ]; ring
    have hg₀_z₁ : ‖g₀ z₁‖ ≤ |B₀| := (hB₀ z₁ hz₁_sph).trans (le_abs_self B₀)
    have htri : ‖g₀ z‖ ≤ ‖g₀ z₁‖ + ‖g₀ z - g₀ z₁‖ := by
      calc ‖g₀ z‖ = ‖g₀ z₁ + (g₀ z - g₀ z₁)‖ := by abel_nf
        _ ≤ ‖g₀ z₁‖ + ‖g₀ z - g₀ z₁‖ := norm_add_le _ _
    have hr_pow1 : 1 ≤ r ^ (d_num + 1) := one_le_pow₀ hr1
    have hB_mul := le_mul_of_one_le_right (abs_nonneg B₀) hr_pow1
    have hexp : K_amp * r ^ (d_num + 1) =
        |B₀| * r ^ (d_num + 1) + 4 * S_num * r ^ (d_num + 1) + r ^ (d_num + 1) := by
      dsimp [K_amp]; ring
    linarith
  have hm_bigO : proximity g ⊤ =O[atTop] Real.log := by
    refine IsBigO.of_bound (Real.log K_amp + ((d_num + 1 : ℕ) : ℝ)) ?_
    filter_upwards [eventually_ge_atTop (max R₁ (Real.exp 1))] with r hr
    have hrR₁ : R₁ ≤ r := (le_max_left _ _).trans hr
    have hr_exp : Real.exp 1 ≤ r := (le_max_right _ _).trans hr
    have hr1 : 1 ≤ r := hR₁1.trans hrR₁
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hlog_r1 : 1 ≤ Real.log r := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hr_exp
    rw [Real.norm_of_nonneg (proximity_nonneg r), Real.norm_of_nonneg (zero_le_one.trans hlog_r1),
      proximity_congr_codiscrete hg_eq hr_pos.ne', proximity_top]
    have hint := hg₀_m.meromorphicOn.circleIntegrable_posLog_norm (c := 0) (R := r)
    let bound_r := Real.log K_amp + ((d_num + 1 : ℕ) : ℝ) * Real.log r
    have hmono := circleAverage_mono hint (circleIntegrable_const bound_r 0 r) fun z hz ↦ by
      have hzr : ‖z‖ = r := by simpa [abs_of_pos hr_pos] using hz
      have hgz := hg₀_growth z (hrR₁.trans_eq hzr.symm)
      rw [hzr] at hgz
      have hpl := posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hgz
      have hprod_ge1 : 1 ≤ K_amp * r ^ (d_num + 1) :=
        one_le_mul_of_one_le_of_one_le hK_amp1 (one_le_pow₀ hr1)
      have hrhs : log⁺ (K_amp * r ^ (d_num + 1)) =
          Real.log K_amp + ((d_num + 1 : ℕ) : ℝ) * Real.log r := by
        rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hprod_ge1),
          Real.log_mul (zero_lt_one.trans_le hK_amp1).ne' (pow_pos hr_pos _).ne', Real.log_pow]
      rwa [hrhs] at hpl
    rw [circleAverage_const] at hmono
    have hlogK_nn : 0 ≤ Real.log K_amp := Real.log_nonneg hK_amp1
    have hmul_logK := le_mul_of_one_le_right hlogK_nn hlog_r1
    have hexp_b : (Real.log K_amp + ((d_num + 1 : ℕ) : ℝ)) * Real.log r =
        Real.log K_amp * Real.log r + ((d_num + 1 : ℕ) : ℝ) * Real.log r := by ring
    dsimp [bound_r] at hmono
    linarith
  exact hm_bigO.add hN_bigO

private lemma isTranscendental_deriv {g : ℂ → ℂ} (hg : IsTranscendental g) :
    IsTranscendental (deriv g) := by
  rcases isRationalFunction_or_isTranscendental hg.meromorphic.deriv with hrat | htr
  · exact absurd hg
      (not_isTranscendental_of_isBigO_log
        (isBigO_characteristic_log_of_deriv_isRationalFunction hg.meromorphic hrat))
  · exact htr

private lemma isTranscendental_iteratedDeriv {f : ℂ → ℂ} (hf : IsTranscendental f) :
    ∀ k : ℕ, IsTranscendental (iteratedDeriv k f)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact isTranscendental_deriv (isTranscendental_iteratedDeriv hf k)

/-- Differentiation preserves Nevanlinna growth upper bounds `HasOrderLE g σ` (`0 ≤ σ`). -/
theorem hasOrderLE_deriv {g : ℂ → ℂ} (hg : Meromorphic g) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hord : HasOrderLE g σ) : HasOrderLE (deriv g) σ := by
  rw [hasOrderLE_iff]
  intro σ' hσ'
  have hσ'_pos : 0 < σ' := hσ0.trans_lt hσ'
  obtain ⟨K, hK_ev⟩ := (hord σ' hσ').bound
  set K' := max K 0
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hK_ev
  obtain ⟨C_gg, hC_gg0, hgg⟩ := PaperLib.ValueDistribution.proximity_deriv_div_le hg
  let M_tot := 2 * K' + 2 * K' * (2 : ℝ) ^ σ' + C_gg + 2 * Real.log 2 + 1
  refine IsBigO.of_bound M_tot ?_
  filter_upwards [eventually_ge_atTop (max 1 R₀)] with r hr
  have hr1 : 1 ≤ r := (le_max_left 1 R₀).trans hr
  have hrR₀ : R₀ ≤ r := (le_max_right 1 R₀).trans hr
  have h2rR₀ : R₀ ≤ 2 * r := by linarith
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr_pow_ge1 : 1 ≤ r ^ σ' := Real.one_le_rpow hr1 hσ'_pos.le
  have h1 : characteristic g ⊤ r ≤ K' * r ^ σ' := by
    have hb := hR₀ r hrR₀
    rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
      Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le σ')] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.rpow_nonneg hr_pos.le σ'))
  have h2 : characteristic g ⊤ (2 * r) ≤ K' * (2 : ℝ) ^ σ' * r ^ σ' := by
    have hb := hR₀ (2 * r) h2rR₀
    have h2r1 : 1 ≤ 2 * r := by linarith
    rw [Real.norm_of_nonneg (characteristic_nonneg h2r1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) σ'),
      Real.mul_rpow zero_le_two hr_pos.le] at hb
    calc characteristic g ⊤ (2 * r) ≤ K * ((2 : ℝ) ^ σ' * r ^ σ') := hb
      _ ≤ K' * ((2 : ℝ) ^ σ' * r ^ σ') :=
          mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)
      _ = K' * (2 : ℝ) ^ σ' * r ^ σ' := by ring
  have hpl_T : log⁺ (characteristic g ⊤ (2 * r)) ≤ characteristic g ⊤ (2 * r) := by
    have hnn : 0 ≤ characteristic g ⊤ (2 * r) := characteristic_nonneg (by linarith)
    have h1p : 0 < 1 + characteristic g ⊤ (2 * r) := by linarith
    exact (posLog_le_log_one_add hnn).trans (by linarith [Real.log_le_sub_one_of_pos h1p])
  have hgg_r := hgg hr1 (by linarith : r < 2 * r)
  have hratio : 2 * r / (2 * r - r) = 2 := by field_simp [hr_pos.ne']; ring
  rw [hratio, posLog_eq_log (by norm_num)] at hgg_r
  have hT_df :=
    PaperLib.ValueDistribution.characteristic_deriv_le_two_mul_add_proximity hg hr1
  rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
    Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le σ')]
  have hconst_nn : 0 ≤ C_gg + 2 * Real.log 2 := by positivity [Real.log_nonneg one_le_two]
  have hconst_le := le_mul_of_one_le_right hconst_nn hr_pow_ge1
  dsimp only [M_tot]
  linarith

/-- Iterated differentiation preserves `IsFiniteNevanlinnaOrder` for meromorphic functions. -/
theorem isFiniteNevanlinnaOrder_iteratedDeriv {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : IsFiniteNevanlinnaOrder f) :
    ∀ k : ℕ, IsFiniteNevanlinnaOrder (iteratedDeriv k f) := by
  obtain ⟨σ, hσ0, hσ⟩ := (isFiniteNevanlinnaOrder_def f).mp hord
  have hind : ∀ k : ℕ, Meromorphic (iteratedDeriv k f) ∧ HasOrderLE (iteratedDeriv k f) σ := by
    intro k
    induction k with
    | zero => exact ⟨by simpa [iteratedDeriv_zero] using hf, by simpa [iteratedDeriv_zero] using hσ⟩
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ⟨ih.1.deriv, hasOrderLE_deriv ih.1 hσ0 ih.2⟩
  exact fun k ↦ (isFiniteNevanlinnaOrder_def _).mpr ⟨σ, hσ0, (hind k).2⟩

private lemma two_mul_truncatedLogCounting_deriv_top_le {h : ℂ → ℂ} (hh : Meromorphic h)
    {r : ℝ} (hr1 : 1 ≤ r) :
    2 * truncatedLogCounting (deriv h) ⊤ r ≤ characteristic (deriv h) ⊤ r := by
  have hdiv : 2 • (valueDivisor (deriv h) ⊤).truncate₁ ≤ valueDivisor (deriv h) ⊤ := fun z ↦ by
    change 2 * min (valueDivisor (deriv h) ⊤ z) 1 ≤ valueDivisor (deriv h) ⊤ z
    rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
      divisor_apply hh.deriv.meromorphicOn (mem_univ z)]
    rcases lt_or_ge (meromorphicOrderAt h z) 0 with hneg | hnn
    · lift meromorphicOrderAt h z to ℤ using hneg.ne_top with m hm
      have hm_lt : m < 0 := by simpa [← hm] using hneg
      have hdh : meromorphicOrderAt (deriv h) z = ((m - 1 : ℤ) : WithTop ℤ) :=
        meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr (by omega)) hm.symm
      rw [hdh]
      simp only [WithTop.untop₀_coe]
      omega
    · obtain ⟨G, hGa, hGeq⟩ := (hh z).meromorphicOrderAt_nonneg_iff.mp hnn
      have hdh_eq : deriv h =ᶠ[𝓝[≠] z] deriv G := hGeq.nhdsNE_deriv
      have hdh_nn : 0 ≤ meromorphicOrderAt (deriv h) z := by
        rw [meromorphicOrderAt_congr hdh_eq]
        exact hGa.deriv.meromorphicOrderAt_nonneg
      simp [WithTop.untop₀_nonneg.mpr hdh_nn]
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr1
  simp only [map_nsmul, logCounting_truncate_valueDivisor, logCounting_valueDivisor] at hle
  dsimp only [Pi.smul_apply] at hle
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hle
  have hp : 0 ≤ proximity (deriv h) ⊤ r := proximity_nonneg r
  simp only [characteristic, Pi.add_apply]
  linarith

/-! ### Section 2: Uniqueness of $f^{(k)}$ and $L(z, f)$ Sharing Four Values IM -/

/-- **Uniqueness of $f^{(k)}$ and $L(z, f)$ sharing four finite values IM (`\label{t4}`)**: let
`f` be a meromorphic function of finite Nevanlinna order, `1 ≤ k`, `a_coeff, c_shift :
Fin (p + 1) → ℂ`, and `a : Fin 4 → ℂ` be four distinct finite values. If `iteratedDeriv k f` and
`linearDiffPoly a_coeff c_shift f` share `(a j : WithTop ℂ)` IM for all `j : Fin 4`, then
`iteratedDeriv k f =ᶠ[codiscrete ℂ] linearDiffPoly a_coeff c_shift f`. -/
theorem iteratedDeriv_eventuallyEq_linearDiffPoly_of_sharesIM_four {p k : ℕ}
    {a_coeff c_shift : Fin (p + 1) → ℂ} {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : IsFiniteNevanlinnaOrder f) (hk : 1 ≤ k)
    {a : Fin 4 → ℂ} (ha : Function.Injective a)
    (hshare : ∀ j : Fin 4,
      SharesIM (a j : WithTop ℂ) (iteratedDeriv k f) (linearDiffPoly a_coeff c_shift f)) :
    iteratedDeriv k f =ᶠ[codiscrete ℂ] linearDiffPoly a_coeff c_shift f := by
  classical
  set F := iteratedDeriv k f
  set G := linearDiffPoly a_coeff c_shift f
  have hF_nc : IsNonConstantMeromorphic F := (sharesIM_iff.mp (hshare 0)).1
  have hG_nc : IsNonConstantMeromorphic G := (sharesIM_iff.mp (hshare 0)).2.1
  have ha_top : Function.Injective (fun j : Fin 4 ↦ (a j : WithTop ℂ)) :=
    fun _ _ h ↦ ha (WithTop.coe_inj.mp h)
  rcases isRationalFunction_or_isTranscendental hf with hf_rat | hf_tr
  · exact eventuallyEq_of_isRationalFunction_of_sharesIM_four hF_nc hG_nc
      (isRationalFunction_iteratedDeriv hf_rat k)
      (isRationalFunction_linearDiffPoly a_coeff c_shift hf_rat) ha_top hshare
  · by_contra hne
    have hF_tr : IsTranscendental F := isTranscendental_iteratedDeriv hf_tr k
    have hF_ord : IsFiniteNevanlinnaOrder F := isFiniteNevanlinnaOrder_iteratedDeriv hf hord k
    obtain ⟨σ, hσ0, hσ⟩ := (isFiniteNevanlinnaOrder_def F).mp hF_ord
    obtain ⟨M_pow, hM_pow⟩ := exists_nat_gt (σ + 1)
    have hσ_lt : σ < (M_pow : ℝ) := by linarith
    obtain ⟨K_pow, hK_pow⟩ := (hσ (M_pow : ℝ) hσ_lt).bound
    set K_p := max K_pow 1
    obtain ⟨R_pow, hR_pow⟩ := eventually_atTop.mp hK_pow
    obtain ⟨E₁, hEm₁, _, hEt₁, _, hsum_bigO⟩ :=
      exists_volume_lt_top_characteristic_and_sum_truncated_of_sharesIM_four
        hF_nc hG_nc hne ha_top hshare
    obtain ⟨K₁, hK₁_ev⟩ := hsum_bigO.bound
    set K₁' := max K₁ 0
    obtain ⟨t₁, ht₁_at, t₂, ht₂_pr, ht_sub⟩ := Filter.mem_inf_iff.mp hK₁_ev
    obtain ⟨R_gund, hR_gund⟩ := eventually_atTop.mp ht₁_at
    let S : Finset ℂ := Finset.univ.image a
    have hcardS : (#S : ℝ) = 4 := by
      rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
      norm_num
    obtain ⟨E₂, hEm₂, hEt₂, C₂, hC₂, hsmt₂⟩ :=
      secondMainTheorem_volume_lt_top hF_nc.meromorphic hF_nc.not_eventuallyEq_const S
    have hk_sub : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have h2top_F : ∀ ⦃r : ℝ⦄, 1 ≤ r → 2 * truncatedLogCounting F ⊤ r ≤ characteristic F ⊤ r := by
      intro r hr1
      have hF_eq : F = deriv (iteratedDeriv (k - 1) f) := by
        dsimp [F]; conv_lhs => rw [hk_sub, iteratedDeriv_succ]
      have hm_prev : Meromorphic (iteratedDeriv (k - 1) f) := by
        clear hF_eq
        induction (k - 1) with
        | zero => simpa [iteratedDeriv_zero] using hf
        | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
      rw [hF_eq]
      exact two_mul_truncatedLogCounting_deriv_top_le hm_prev hr1
    have htend_F := tendsto_characteristic_top_atTop hF_nc.meromorphic hF_nc.not_eventuallyEq_const
    obtain ⟨R_TF1, hR_TF1⟩ := eventually_atTop.mp (htend_F.eventually_ge_atTop 1)
    let K_tot : ℝ := 2 * K₁' * (Real.log K_p + (M_pow : ℝ) + 1) +
      2 * C₂ * (Real.log K_p + (M_pow : ℝ) + 2) + 1
    have hK_tot_pos : 0 < K_tot := by
      dsimp [K_tot]
      have hKp1 : 1 ≤ K_p := le_max_right K_pow 1
      positivity [Real.log_nonneg hKp1]
    have hlim_zero : Tendsto (fun r ↦ Real.log r / characteristic F ⊤ r) atTop (𝓝 0) :=
      ((isTranscendental_def F).mp hF_tr).2.2
    have hev_lt : ∀ᶠ r in atTop, Real.log r / characteristic F ⊤ r < 1 / K_tot :=
      hlim_zero.eventually (gt_mem_nhds (one_div_pos.mpr hK_tot_pos))
    obtain ⟨R_tr, hR_tr⟩ := eventually_atTop.mp hev_lt
    let R_star := max (max (max R_pow R_gund) (max R_TF1 R_tr)) (Real.exp 1)
    have hex_r : ∃ r : ℝ, R_star < r ∧ r ∉ E₁ ∪ E₂ := by
      by_contra hall
      push Not at hall
      have hsub_vol : Set.Ioi R_star ⊆ E₁ ∪ E₂ := fun r hr ↦ hall r hr
      have hvol_top : volume (Set.Ioi R_star) = ⊤ := Real.volume_Ioi
      have hvol_lt : volume (Set.Ioi R_star) < ⊤ :=
        (measure_mono hsub_vol).trans_lt (measure_union_lt_top hEt₁ hEt₂)
      exact hvol_lt.ne hvol_top
    obtain ⟨r, hr_gt, hr_notMem⟩ := hex_r
    have hr_exp : Real.exp 1 ≤ r := (le_max_right _ _).trans hr_gt.le
    have hr_pow : R_pow ≤ r :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hr_gt.le
    have hr_gund : R_gund ≤ r :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hr_gt.le
    have hr_TF1 : R_TF1 ≤ r :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hr_gt.le
    have hr_tr : R_tr ≤ r :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hr_gt.le
    have hlog_r1 : 1 ≤ Real.log r := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hr_exp
    have hr1 : 1 ≤ r := by
      have : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      linarith
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hTF1 : 1 ≤ characteristic F ⊤ r := hR_TF1 r hr_TF1
    have hTF_pos : 0 < characteristic F ⊤ r := zero_lt_one.trans_le hTF1
    have hrE₁ : r ∉ E₁ := fun h ↦ hr_notMem (Or.inl h)
    have hrE₂ : r ∉ E₂ := fun h ↦ hr_notMem (Or.inr h)
    have hgund_r : ‖2 * characteristic F ⊤ r - ∑ j : Fin 4, truncatedLogCounting F (a j) r‖ ≤
        K₁' * ‖Real.log (r * characteristic F ⊤ r)‖ := by
      have hm : r ∈ t₁ ∩ t₂ := ⟨hR_gund r hr_gund, ht₂_pr hrE₁⟩
      rw [← ht_sub] at hm
      exact (Set.mem_ofPred_eq.mp hm).trans
        (mul_le_mul_of_nonneg_right (le_max_left K₁ 0) (norm_nonneg _))
    have hrTF_ge1 : 1 ≤ r * characteristic F ⊤ r := one_le_mul_of_one_le_of_one_le hr1 hTF1
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hrTF_ge1)] at hgund_r
    have hsum_le_2T : ∑ j : Fin 4, truncatedLogCounting F (a j) r ≤
        2 * characteristic F ⊤ r + K₁' * Real.log (r * characteristic F ⊤ r) := by
      linarith [(abs_le.mp hgund_r).1]
    have hsmt_r := hsmt₂ hr1 hrE₂
    have hsum_S : ∑ x ∈ S, truncatedLogCounting F x r =
        ∑ j : Fin 4, truncatedLogCounting F (a j) r :=
      Finset.sum_image fun _ _ _ _ h ↦ ha h
    rw [hcardS, hsum_S] at hsmt_r
    have h2top := h2top_F hr1
    have hhalf_T : 1 / 2 * characteristic F ⊤ r ≤
        K₁' * Real.log (r * characteristic F ⊤ r) +
          C₂ * (log⁺ (characteristic F ⊤ r) + Real.log r + 1) := by linarith
    have hTF_pow : characteristic F ⊤ r ≤ K_p * r ^ M_pow := by
      have hb := hR_pow r hr_pow
      rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
        Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le (M_pow : ℝ)),
        Real.rpow_natCast] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left K_pow 1) (by positivity))
    have hKp1 : 1 ≤ K_p := le_max_right K_pow 1
    have hlog_TF : Real.log (characteristic F ⊤ r) ≤
        Real.log K_p + (M_pow : ℝ) * Real.log r := by
      have hle := Real.log_le_log hTF_pos hTF_pow
      rwa [Real.log_mul (zero_lt_one.trans_le hKp1).ne' (pow_pos hr_pos _).ne',
        Real.log_pow] at hle
    have hpl_TF : log⁺ (characteristic F ⊤ r) = Real.log (characteristic F ⊤ r) :=
      posLog_eq_log (by rw [abs_of_nonneg hTF_pos.le]; exact hTF1)
    have hlog_rTF : Real.log (r * characteristic F ⊤ r) =
        Real.log r + Real.log (characteristic F ⊤ r) :=
      Real.log_mul hr_pos.ne' hTF_pos.ne'
    have hTF_upper : characteristic F ⊤ r ≤ K_tot * Real.log r := by
      have hmul_Kp := le_mul_of_one_le_right (Real.log_nonneg hKp1) hlog_r1
      have h1 : K₁' * Real.log (r * characteristic F ⊤ r) ≤
          K₁' * ((Real.log K_p + (M_pow : ℝ) + 1) * Real.log r) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_right K₁ 0)
      have h2 : C₂ * (log⁺ (characteristic F ⊤ r) + Real.log r + 1) ≤
          C₂ * ((Real.log K_p + (M_pow : ℝ) + 2) * Real.log r) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₂
      have hexp : K_tot * Real.log r =
          2 * (K₁' * ((Real.log K_p + (M_pow : ℝ) + 1) * Real.log r)) +
            2 * (C₂ * ((Real.log K_p + (M_pow : ℝ) + 2) * Real.log r)) +
            Real.log r := by dsimp [K_tot]; ring
      linarith
    have hTF_lower : K_tot * Real.log r < characteristic F ⊤ r := by
      have hlt := hR_tr r hr_tr
      have := (div_lt_div_iff₀ hTF_pos hK_tot_pos).mp hlt
      linarith
    linarith

/-- **Uniqueness of $f'$ and $\Delta_c f$ sharing four finite values IM (`\label{t1.18}`,
Qi–Li–Yang 2018)**: if `f` is a meromorphic function of finite Nevanlinna order and `deriv f` and
`Δ_[c] f` share four distinct finite values `a : Fin 4 → ℂ` IM, then
`deriv f =ᶠ[codiscrete ℂ] Δ_[c] f`. -/
theorem deriv_eventuallyEq_fwdDiff_of_sharesIM_four {c : ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hord : IsFiniteNevanlinnaOrder f)
    {a : Fin 4 → ℂ} (ha : Function.Injective a)
    (hshare : ∀ j : Fin 4, SharesIM (a j : WithTop ℂ) (deriv f) (Δ_[c] f)) :
    deriv f =ᶠ[codiscrete ℂ] Δ_[c] f := by
  have hlin : linearDiffPoly ![1, -1] ![c, 0] f = Δ_[c] f := by
    ext z
    simp [linearDiffPoly_apply, Fin.sum_univ_two, fwdDiff, sub_eq_add_neg]
  have hshare' : ∀ j : Fin 4,
      SharesIM (a j : WithTop ℂ) (iteratedDeriv 1 f) (linearDiffPoly ![1, -1] ![c, 0] f) := by
    simpa [iteratedDeriv_one, hlin] using hshare
  simpa [iteratedDeriv_one, hlin] using
    iteratedDeriv_eventuallyEq_linearDiffPoly_of_sharesIM_four hf hord le_rfl ha hshare'

end Papers.arxiv_2107_12345
