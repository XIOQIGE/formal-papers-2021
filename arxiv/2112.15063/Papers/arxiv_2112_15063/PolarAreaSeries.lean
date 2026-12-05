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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2112_15063.PoissonLieSeries
public import Papers.arxiv_2112_15063.PolarSeriesAnalyticity
public import Papers.arxiv_2112_15063.ComplexPolarArea

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Power-Series Expansion of the Polar Action Area

Taylor-series analyticity of the polar action area `polarActionArea H ρ` and exact computation of
its Taylor coefficients in terms of `isochronicityCoeff` and `sigmaSum`, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2112_15063.polar_action_area_series`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §1.2 (`\label{H2=zz}`–`\label{eq_conj}`, lines 181–231): `polar_action_area_series`.
-/

public section

namespace Papers.arxiv_2112_15063

open Complex Filter Finset MeasureTheory Set
open scoped ContDiff Nat Topology

private lemma coeff_taylorSeries_X_mul_polarPsi {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (w : ℂ) (hw : w ∈ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}) :
    let Hw : PowerSeries ℂ :=
      TauCeti.taylorSeries (fun ζ ↦ ζ * polarPsiSeries c ζ w) 0
    PowerSeries.constantCoeff Hw = 0 ∧
      ∀ n : ℕ, PowerSeries.coeff n Hw =
        if n = 0 then 0
        else ∑ β ∈ Finset.filter (fun β : ℕ × ℕ ↦ 3 ≤ β.1 + β.2 ∧ β.1 + β.2 - 2 = n)
            (Finset.range (n + 3) ×ˢ Finset.range (n + 3)),
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β * w ^ β.1 * w⁻¹ ^ β.2 := by
  intro Hw
  have hPsi_an := analyticOnNhd_polarPsiSeries hr hconv
  have hPsi_w_an : AnalyticAt ℂ (fun ζ ↦ polarPsiSeries c ζ w) 0 :=
    AnalyticAt.comp_of_eq (g := fun q : ℂ × ℂ ↦ polarPsiSeries c q.1 q.2)
      (hPsi_an (0, w) ⟨Metric.mem_ball_self (by positivity), hw⟩)
      ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).prod (analyticAt_const (v := w))) rfl
  have hXw_an : AnalyticAt ℂ (fun ζ ↦ ζ * polarPsiSeries c ζ w) 0 :=
    analyticAt_id.mul hPsi_w_an
  have hconst : PowerSeries.constantCoeff Hw = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp only [Hw]
    rw [TauCeti.coeff_taylorSeries]
    simp
  refine ⟨hconst, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hconst
  · simp only [hn, ↓reduceIte]
    let δ : ℝ := r / 4
    have hδ : 0 < δ := by positivity
    have hδr : 2 * δ ≤ r := by dsimp [δ]; linarith
    have hw1 : (2 : ℝ)⁻¹ ≤ ‖w‖ := le_trans (by norm_num) hw.1.le
    have hw2 : ‖w‖ ≤ 2 := hw.2.le
    have hw_inv : ‖w⁻¹‖ ≤ 2 := by
      rw [norm_inv]; exact (inv_anti₀ (by positivity) hw1).trans_eq (by norm_num)
    let a : ℕ × ℕ → ℂ := fun β ↦
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β * w ^ β.1 * w⁻¹ ^ β.2
    let S : ℕ → Finset (ℕ × ℕ) := fun k ↦
      Finset.filter (fun β : ℕ × ℕ ↦ 3 ≤ β.1 + β.2 ∧ β.1 + β.2 - 2 = k)
        (Finset.range (k + 3) ×ˢ Finset.range (k + 3))
    let coeffFun : ℕ → ℂ := fun k ↦ if k = 0 then 0 else ∑ β ∈ S k, a β
    let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ coeffFun
    have hball : ∀ ζ ∈ Metric.ball (0 : ℂ) δ,
        HasSum (fun k : ℕ ↦ ζ ^ k • p.coeff k) ((fun z ↦ z * polarPsiSeries c z w) ζ) := by
      intro ζ hζ
      have hζ_le : ‖ζ‖ ≤ δ :=
        (by simpa [Metric.mem_ball, dist_zero_right] using hζ : ‖ζ‖ < δ).le
      have hsum_Psi : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
          a β.1 * ζ ^ (β.1.1 + β.1.2 - 3) := by
        have hB : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
            (2 * Real.pi)⁻¹ * (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * δ⁻¹ ^ 3 :=
          (hconv.mul_left _).mul_right _
        refine .of_norm_bounded hB fun β ↦ ?_
        have h3 : 3 ≤ β.1.1 + β.1.2 := β.2
        have hpow : ‖w‖ ^ β.1.1 * ‖w⁻¹‖ ^ β.1.2 ≤ 2 ^ (β.1.1 + β.1.2) := by
          rw [pow_add]; exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw2 _)
            (pow_le_pow_left₀ (norm_nonneg w⁻¹) hw_inv _) (by positivity) (by positivity)
        have hζ_pow : ‖ζ‖ ^ (β.1.1 + β.1.2 - 3) ≤ δ ^ (β.1.1 + β.1.2 - 3) :=
          pow_le_pow_left₀ (norm_nonneg ζ) hζ_le _
        have hδ_eq : δ ^ (β.1.1 + β.1.2 - 3) = δ ^ (β.1.1 + β.1.2) * δ⁻¹ ^ 3 := by
          have hadd : δ ^ (β.1.1 + β.1.2 - 3) * δ ^ 3 = δ ^ (β.1.1 + β.1.2) := by
            rw [← pow_add, Nat.sub_add_cancel h3]
          calc
            δ ^ (β.1.1 + β.1.2 - 3) = (δ ^ (β.1.1 + β.1.2 - 3) * δ ^ 3) * (δ⁻¹ ^ 3) := by
              rw [inv_pow]; field_simp [hδ.ne']
            _ = δ ^ (β.1.1 + β.1.2) * δ⁻¹ ^ 3 := by rw [hadd]
        have h2δ : (2 : ℝ) ^ (β.1.1 + β.1.2) * δ ^ (β.1.1 + β.1.2) ≤ r ^ (β.1.1 + β.1.2) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hδr _
        have hnorm_pi : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ = (2 * Real.pi)⁻¹ := by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
        dsimp only [a]
        simp only [norm_mul, norm_pow, hnorm_pi]
        calc
          (2 * Real.pi)⁻¹ * ‖c β.1‖ * ‖w‖ ^ β.1.1 * ‖w⁻¹‖ ^ β.1.2 *
              ‖ζ‖ ^ (β.1.1 + β.1.2 - 3)
            ≤ (2 * Real.pi)⁻¹ * ‖c β.1‖ * 2 ^ (β.1.1 + β.1.2) *
                δ ^ (β.1.1 + β.1.2 - 3) := by
              rw [mul_assoc ((2 * Real.pi)⁻¹ * ‖c β.1‖)]; gcongr
          _ = (2 * Real.pi)⁻¹ * ‖c β.1‖ * (2 ^ (β.1.1 + β.1.2) * δ ^ (β.1.1 + β.1.2)) *
                δ⁻¹ ^ 3 := by
              rw [hδ_eq]; ring
          _ ≤ (2 * Real.pi)⁻¹ * (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * δ⁻¹ ^ 3 := by
              rw [mul_assoc (2 * Real.pi)⁻¹]; gcongr
      have hsum_X : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
          a β.1 * ζ ^ (β.1.1 + β.1.2 - 2) := by
        refine (hsum_Psi.mul_left ζ).congr fun β ↦ ?_
        have h3 : 3 ≤ β.1.1 + β.1.2 := β.2
        rw [mul_left_comm, ← pow_succ', show β.1.1 + β.1.2 - 3 + 1 = β.1.1 + β.1.2 - 2 by omega]
      have hval : ζ * polarPsiSeries c ζ w =
          ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}, a β.1 * ζ ^ (β.1.1 + β.1.2 - 2) := by
        rw [polarPsiSeries_apply, ← hsum_Psi.tsum_mul_left]
        refine tsum_congr fun β ↦ ?_
        have h3 : 3 ≤ β.1.1 + β.1.2 := β.2
        have : ζ ^ (β.1.1 + β.1.2 - 2) = ζ * ζ ^ (β.1.1 + β.1.2 - 3) := by
          rw [← pow_succ', show β.1.1 + β.1.2 - 3 + 1 = β.1.1 + β.1.2 - 2 by omega]
        dsimp only [a]; rw [this]; ring
      let deg : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} → ℕ := fun β ↦ β.1.1 + β.1.2 - 2
      have hfib : ∀ k : ℕ, (∑' β : deg ⁻¹' {k},
          a β.1.1 * ζ ^ (β.1.1.1 + β.1.1.2 - 2)) = ζ ^ k • p.coeff k := fun k ↦ by
        simp only [p, smul_eq_mul, coeffFun, FormalMultilinearSeries.coeff_ofScalars]
        by_cases hk0 : k = 0
        · subst hk0
          have hempty : IsEmpty (deg ⁻¹' {0}) :=
            ⟨fun ⟨β, hβ⟩ ↦ by
              have h3 := β.2
              have hdeg : β.1.1 + β.1.2 - 2 = 0 := hβ
              omega⟩
          simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
          let hfin : (deg ⁻¹' {k}) ≃ S k :=
            { toFun := fun x ↦ ⟨x.1.1, by
                have h3 := x.1.2; have hdeg : x.1.1.1 + x.1.1.2 - 2 = k := x.2
                simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                exact ⟨⟨by omega, by omega⟩, h3, hdeg⟩⟩
              invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_filter.mp y.2).2.1⟩,
                (Finset.mem_filter.mp y.2).2.2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
          rw [← Equiv.tsum_eq hfin.symm, tsum_fintype, Finset.univ_eq_attach]
          have hsum_S : (∑ x ∈ (S k).attach, a x.1 * ζ ^ (x.1.1 + x.1.2 - 2)) =
              ∑ β ∈ S k, a β * ζ ^ k := by
            rw [← Finset.sum_attach (S k) fun β ↦ a β * ζ ^ k]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [(Finset.mem_filter.mp x.2).2.2]
          change (∑ x ∈ (S k).attach, a x.1 * ζ ^ (x.1.1 + x.1.2 - 2)) =
            ζ ^ k * ∑ β ∈ S k, a β
          rw [hsum_S, ← Finset.sum_mul, mul_comm]
      have hsum_sig : Summable fun q : Σ k : ℕ, deg ⁻¹' {k} ↦
          a q.2.1.1 * ζ ^ (q.2.1.1.1 + q.2.1.1.2 - 2) :=
        (Equiv.sigmaFiberEquiv deg).summable_iff.mpr hsum_X
      have hhas_sum : HasSum (fun k : ℕ ↦ ζ ^ k • p.coeff k)
          (∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}, a β.1 * ζ ^ (β.1.1 + β.1.2 - 2)) := by
        have hs := ((Equiv.sigmaFiberEquiv deg).hasSum_iff.mpr hsum_X.hasSum).sigma
          (g := fun k : ℕ ↦ ζ ^ k • p.coeff k)
          (fun k ↦ by rw [← hfib k]; exact (hsum_sig.sigma_factor k).hasSum)
        exact hs
      simpa [← hval] using hhas_sum
    have hp : HasFPowerSeriesAt (fun ζ ↦ ζ * polarPsiSeries c ζ w) p 0 := by
      rw [hasFPowerSeriesAt_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with ζ hζ
      simpa using hball ζ hζ
    have hc := hp.coeff_taylorSeries n
    change PowerSeries.coeff n Hw = ∑ β ∈ S n, a β
    rw [hc]
    simp [p, coeffFun, hn]

private lemma integral_fourier_polarPsi_pow {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (d s : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      PowerSeries.coeff (2 * d)
        ((TauCeti.taylorSeries
          (fun ζ ↦ ζ * polarPsiSeries c ζ (Complex.exp (θ * Complex.I))) 0) ^ s)) =
      ((2 * Real.pi : ℝ) : ℂ) * sigmaSum c d s := by
  let N : ℕ := 2 * d + 3
  let B : Finset (ℕ × ℕ) := Finset.filter (fun β : ℕ × ℕ ↦ 3 ≤ β.1 + β.2)
    (Finset.range N ×ˢ Finset.range N)
  let K : Finset (Fin s → ℕ) := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 (2 * d)
  let B_prod : Finset (Fin s → ℕ × ℕ) := Fintype.piFinset fun _ : Fin s ↦ B
  have hcoeff_sum : ∀ θ : ℝ,
      PowerSeries.coeff (2 * d)
        ((TauCeti.taylorSeries
          (fun ζ ↦ ζ * polarPsiSeries c ζ (Complex.exp (θ * Complex.I))) 0) ^ s) =
      ∑ l ∈ K, ∑ β ∈ B_prod.filter (fun β ↦ ∀ i, (β i).1 + (β i).2 - 2 = l i),
        if ∑ i, l i = 2 * d then
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s * (∏ i, c (β i)) *
            Complex.exp ((((∑ i : Fin s, ((β i).1 : ℤ)) -
              ∑ i : Fin s, ((β i).2 : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ))
        else 0 := fun θ ↦ by
    let w : ℂ := Complex.exp (θ * Complex.I)
    have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hwW : w ∈ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2} := by
      rw [Set.mem_ofPred_eq, hw_norm]; constructor <;> norm_num
    obtain ⟨hconst, hcoeff⟩ := coeff_taylorSeries_X_mul_polarPsi hr hconv w hwW
    let Hw := TauCeti.taylorSeries (fun ζ ↦ ζ * polarPsiSeries c ζ w) 0
    have hw_inv : w⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hcoeff_l : ∀ l ∈ Finset.Icc 1 (2 * d), PowerSeries.coeff l Hw =
        ∑ β ∈ B.filter (fun β : ℕ × ℕ ↦ β.1 + β.2 - 2 = l),
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β * w ^ β.1 * w⁻¹ ^ β.2 := fun l hl ↦ by
      have hl_pos : l ≠ 0 := by have := (Finset.mem_Icc.mp hl).1; omega
      have hl_le : l ≤ 2 * d := (Finset.mem_Icc.mp hl).2
      rw [hcoeff l, ite_eq_right_iff.mpr fun h ↦ absurd h hl_pos]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext β
      simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range, N]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, hdeg⟩
        exact ⟨⟨⟨by omega, by omega⟩, h3⟩, hdeg⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hdeg⟩
        exact ⟨⟨by omega, by omega⟩, h3, hdeg⟩
    rw [PowerSeries.coeff_pow]
    have hsum_restrict :
        (∑ l ∈ (Finset.range s).finsuppAntidiag (2 * d),
          ∏ i ∈ Finset.range s, PowerSeries.coeff (l i) Hw) =
        ∑ l ∈ K.filter (fun l ↦ ∑ i, l i = 2 * d), ∏ i : Fin s, PowerSeries.coeff (l i) Hw := by
      let f_emb : (Fin s → ℕ) → (ℕ →₀ ℕ) := fun l ↦
        Finsupp.onFinset (Finset.range s) (fun n ↦ if hn : n < s then l ⟨n, hn⟩ else 0)
          (fun _ h ↦ Finset.mem_range.mpr (by by_contra hnot; simp [hnot] at h))
      have hf_apply : ∀ l (i : Fin s), f_emb l i.1 = l i := fun l i ↦ by
        simp [f_emb, i.2]
      have hprod_fin : ∀ l : Fin s → ℕ,
          (∏ i ∈ Finset.range s, PowerSeries.coeff (f_emb l i) Hw) =
          ∏ i : Fin s, PowerSeries.coeff (l i) Hw := fun l ↦ by
        rw [Finset.prod_range]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hf_apply l i]
      have hsub : (K.filter (fun l ↦ ∑ i, l i = 2 * d)).image f_emb ⊆
          (Finset.range s).finsuppAntidiag (2 * d) := by
        intro μ hμ
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hμ
        rw [Finset.mem_finsuppAntidiag]
        refine ⟨?_, Finsupp.support_onFinset_subset⟩
        rw [Finset.sum_range, ← (Finset.mem_filter.mp hl).2]
        exact Finset.sum_congr rfl fun i _ ↦ hf_apply l i
      rw [← Finset.sum_sdiff hsub]
      have hrem : ∑ μ ∈ (Finset.range s).finsuppAntidiag (2 * d) \
            (K.filter (fun l ↦ ∑ i, l i = 2 * d)).image f_emb,
          ∏ i ∈ Finset.range s, PowerSeries.coeff (μ i) Hw = 0 := by
        apply Finset.sum_eq_zero
        intro μ hμ
        rw [Finset.mem_sdiff, Finset.mem_finsuppAntidiag, Finset.mem_image] at hμ
        let l : Fin s → ℕ := fun i ↦ μ i.1
        have hl_sum : ∑ i, l i = 2 * d := by
          simpa [l, Finset.sum_range] using hμ.1.1
        have hl_notK : ¬ l ∈ K := by
          intro hlK
          apply hμ.2
          refine ⟨l, Finset.mem_filter.mpr ⟨hlK, hl_sum⟩, ?_⟩
          ext n
          by_cases hn : n < s
          · simp [f_emb, hn, l]
          · simp only [f_emb, Finsupp.onFinset_apply, dite_eq_right_iff.mpr fun h ↦ absurd h hn]
            have hnot : n ∉ μ.support := fun hmem ↦
              hn (Finset.mem_range.mp (hμ.1.2 hmem))
            exact (Finsupp.notMem_support_iff.mp hnot).symm
        simp only [K, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and] at hl_notK
        obtain ⟨i, hi⟩ := hl_notK
        have hle : l i ≤ 2 * d :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hl_sum.le
        have hi0 : μ i.1 = 0 := by change l i = 0; omega
        refine Finset.prod_eq_zero (Finset.mem_range.mpr i.2) ?_
        rw [hi0, PowerSeries.coeff_zero_eq_constantCoeff]
        exact hconst
      rw [hrem, zero_add, Finset.sum_image]
      · exact Finset.sum_congr rfl fun l _ ↦ hprod_fin l
      · intro l₁ _ l₂ _ heq
        funext i
        simpa [hf_apply] using congrArg (· i.1) heq
    rw [hsum_restrict]
    have hprod_eq : ∀ l ∈ K,
        (if ∑ i, l i = 2 * d then ∏ i : Fin s, PowerSeries.coeff (l i) Hw else 0) =
        ∑ β ∈ B_prod.filter (fun β ↦ ∀ i, (β i).1 + (β i).2 - 2 = l i),
          if ∑ i, l i = 2 * d then
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s * (∏ i, c (β i)) *
              Complex.exp ((((∑ i : Fin s, ((β i).1 : ℤ)) -
                ∑ i : Fin s, ((β i).2 : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ))
          else 0 := fun l hl ↦ by
      split_ifs with hsum_l
      · have hprod_l : ∏ i : Fin s, PowerSeries.coeff (l i) Hw =
            ∏ i : Fin s, ∑ β ∈ B.filter (fun β : ℕ × ℕ ↦ β.1 + β.2 - 2 = l i),
              ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β * w ^ β.1 * w⁻¹ ^ β.2 :=
          Finset.prod_congr rfl fun i _ ↦ hcoeff_l (l i) ((Fintype.mem_piFinset.mp hl) i)
        rw [hprod_l, Finset.prod_univ_sum]
        have hfilt_eq : B_prod.filter (fun β ↦ ∀ i, (β i).1 + (β i).2 - 2 = l i) =
            Fintype.piFinset
              (fun i : Fin s ↦ B.filter (fun β : ℕ × ℕ ↦ β.1 + β.2 - 2 = l i)) := by
          ext β
          simp only [Finset.mem_filter, B_prod, Fintype.mem_piFinset]
          exact ⟨fun ⟨hB, hdeg⟩ i ↦ ⟨hB i, hdeg i⟩,
            fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
        rw [← hfilt_eq]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hpow_w : (∏ i : Fin s, w ^ (β i).1 * w⁻¹ ^ (β i).2) =
            Complex.exp ((((∑ i : Fin s, ((β i).1 : ℤ)) -
              ∑ i : Fin s, ((β i).2 : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
          have hw1 : (∏ i : Fin s, w ^ (β i).1) =
              Complex.exp ((∑ i : Fin s, ((β i).1 : ℂ)) * Complex.I * (θ : ℂ)) := by
            simp only [w, ← Complex.exp_nat_mul]
            rw [← Complex.exp_sum]
            congr 1; rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          have hw2 : (∏ i : Fin s, w⁻¹ ^ (β i).2) =
              Complex.exp (-((∑ i : Fin s, ((β i).2 : ℂ)) * Complex.I * (θ : ℂ))) := by
            simp only [hw_inv, ← Complex.exp_nat_mul]
            rw [← Complex.exp_sum]
            congr 1; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [Finset.prod_mul_distrib, hw1, hw2, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc
          ∏ i : Fin s, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c (β i) * w ^ (β i).1 * w⁻¹ ^ (β i).2
            = (∏ _i : Fin s, ((2 * Real.pi : ℝ) : ℂ)⁻¹) * (∏ i : Fin s, c (β i)) *
                (∏ i : Fin s, w ^ (β i).1 * w⁻¹ ^ (β i).2) := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ by ring
          _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s * (∏ i, c (β i)) *
                Complex.exp ((((∑ i : Fin s, ((β i).1 : ℤ)) -
                  ∑ i : Fin s, ((β i).2 : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow_w]
      · simp
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl hprod_eq
  simp_rw [hcoeff_sum]
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ ?_]; swap
  · refine Continuous.intervalIntegrable (continuous_finsetSum _ fun β _ ↦ ?_) _ _
    split_ifs <;> fun_prop
  have hsum_K : (∑ l ∈ K, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ β ∈ B_prod.filter (fun β ↦ ∀ i, (β i).1 + (β i).2 - 2 = l i),
        if ∑ i, l i = 2 * d then
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s * (∏ i, c (β i)) *
            Complex.exp ((((∑ i : Fin s, ((β i).1 : ℤ)) -
              ∑ i : Fin s, ((β i).2 : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ))
        else 0) =
      ∑ l ∈ K, ∑ β ∈ B_prod.filter (fun β ↦ ∀ i, (β i).1 + (β i).2 - 2 = l i),
        if ∑ i, l i = 2 * d ∧
            ((∑ i : Fin s, ((β i).1 : ℤ)) - ∑ i : Fin s, ((β i).2 : ℤ)) = 0 then
          ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s * (∏ i, c (β i)))
        else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun β _ ↦ ?_]; swap
    · refine Continuous.intervalIntegrable ?_ _ _
      split_ifs <;> fun_prop
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hl : ∑ i, l i = 2 * d
    · simp only [hl, ↓reduceIte, true_and, intervalIntegral.integral_const_mul,
        integral_exp_int_mul_I]
      split_ifs <;> ring
    · simp [hl]
  rw [hsum_K]
  have hsigma :
      (∑ l ∈ K, ∑ β ∈ B_prod.filter (fun β ↦ ∀ i, (β i).1 + (β i).2 - 2 = l i),
        if ∑ i, l i = 2 * d ∧
            ((∑ i : Fin s, ((β i).1 : ℤ)) - ∑ i : Fin s, ((β i).2 : ℤ)) = 0 then
          ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s * (∏ i, c (β i)))
        else 0) =
      ∑ β ∈ sigmaIndexSet d s,
        ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s * (∏ i, c (β i))) := by
    let P : (Fin s → ℕ × ℕ) → Prop := fun β ↦
      ∑ i, ((β i).1 + (β i).2 - 2) = 2 * d ∧
        ((∑ i : Fin s, ((β i).1 : ℤ)) - ∑ i : Fin s, ((β i).2 : ℤ)) = 0
    have hK_collapse : ∀ l ∈ K,
        (∑ β ∈ B_prod.filter (fun β ↦ ∀ i, (β i).1 + (β i).2 - 2 = l i),
          if ∑ i, l i = 2 * d ∧
              ((∑ i : Fin s, ((β i).1 : ℤ)) - ∑ i : Fin s, ((β i).2 : ℤ)) = 0 then
            ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s * (∏ i, c (β i)))
          else 0) =
        ∑ β ∈ B_prod.filter (fun β ↦ ∀ i, (β i).1 + (β i).2 - 2 = l i),
          if P β then
            ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s * (∏ i, c (β i)))
          else 0 := fun l _ ↦ by
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hdeg := (Finset.mem_filter.mp hβ).2
      have hsum_eq : ∑ i, ((β i).1 + (β i).2 - 2) = ∑ i, l i :=
        Finset.sum_congr rfl fun i _ ↦ hdeg i
      simp [P, hsum_eq]
    rw [Finset.sum_congr rfl hK_collapse]
    have hdisj : (K : Set (Fin s → ℕ)).PairwiseDisjoint
        (fun l ↦ B_prod.filter (fun β ↦ ∀ i, (β i).1 + (β i).2 - 2 = l i)) := by
      intro l₁ _ l₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro β h1 h2
      apply hne
      funext i
      exact ((Finset.mem_filter.mp h1).2 i).symm.trans ((Finset.mem_filter.mp h2).2 i)
    rw [← Finset.sum_biUnion hdisj]
    have hset_eq : (K.biUnion fun l ↦
          B_prod.filter (fun β ↦ ∀ i, (β i).1 + (β i).2 - 2 = l i)).filter P =
        sigmaIndexSet d s := by
      ext β
      rw [Finset.mem_filter, Finset.mem_biUnion, mem_sigmaIndexSet_iff]
      constructor
      · rintro ⟨⟨l, hlK, hβ_mem⟩, hP1, hP2⟩
        have hB : ∀ i, 3 ≤ (β i).1 + (β i).2 := fun i ↦
          (Finset.mem_filter.mp
            ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hβ_mem).1) i)).2
        have hsum_2 : ∑ i : Fin s, ((β i).1 + (β i).2) = 2 * (d + s) := by
          have hadd : ∀ i : Fin s, (β i).1 + (β i).2 = ((β i).1 + (β i).2 - 2) + 2 := fun i ↦ by
            have := hB i; omega
          calc
            ∑ i : Fin s, ((β i).1 + (β i).2)
              = ∑ i : Fin s, (((β i).1 + (β i).2 - 2) + 2) :=
                Finset.sum_congr rfl fun i _ ↦ hadd i
            _ = (∑ i : Fin s, ((β i).1 + (β i).2 - 2)) + ∑ _i : Fin s, 2 :=
                Finset.sum_add_distrib
            _ = 2 * d + 2 * s := by simp [hP1, mul_comm]
            _ = 2 * (d + s) := by ring
        have h12 : ∑ i : Fin s, (β i).1 = ∑ i : Fin s, (β i).2 := by
          have hz : (∑ i : Fin s, ((β i).1 : ℤ)) = ∑ i : Fin s, ((β i).2 : ℤ) :=
            sub_eq_zero.mp hP2
          exact_mod_cast hz
        have hsum_split : (∑ i : Fin s, (β i).1) + (∑ i : Fin s, (β i).2) = 2 * (d + s) := by
          rw [← Finset.sum_add_distrib]; exact hsum_2
        exact ⟨hB, by omega, by omega⟩
      · rintro ⟨h3, h1, h2⟩
        let l : Fin s → ℕ := fun i ↦ (β i).1 + (β i).2 - 2
        have hl_ge1 : ∀ i, 1 ≤ l i := fun i ↦ by have := h3 i; dsimp [l]; omega
        have hl_sum : ∑ i, l i = 2 * d := by
          have hadd : ∀ i : Fin s, (β i).1 + (β i).2 = l i + 2 := fun i ↦ by
            have := h3 i; dsimp [l]; omega
          have hsum_tot : ∑ i : Fin s, ((β i).1 + (β i).2) = 2 * (d + s) := by
            rw [Finset.sum_add_distrib, h1, h2]; ring
          have hsum_l2 : ∑ i : Fin s, ((β i).1 + (β i).2) = (∑ i, l i) + 2 * s := by
            calc
              ∑ i : Fin s, ((β i).1 + (β i).2) = ∑ i : Fin s, (l i + 2) :=
                Finset.sum_congr rfl fun i _ ↦ hadd i
              _ = (∑ i, l i) + ∑ _i : Fin s, 2 := Finset.sum_add_distrib
              _ = (∑ i, l i) + 2 * s := by simp [mul_comm]
          omega
        have hl_le : ∀ i, l i ≤ 2 * d := fun i ↦
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hl_sum.le
        have hlK : l ∈ K :=
          Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨hl_ge1 i, hl_le i⟩
        have hβB : β ∈ B_prod := Fintype.mem_piFinset.mpr fun i ↦ by
          have hli := hl_le i
          have h3i := h3 i
          simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range, N]
          exact ⟨⟨by dsimp [l] at hli; omega, by dsimp [l] at hli; omega⟩, h3i⟩
        refine ⟨⟨l, hlK, Finset.mem_filter.mpr ⟨hβB, fun _ ↦ rfl⟩⟩, hl_sum, ?_⟩
        have h12z : (∑ i : Fin s, ((β i).1 : ℤ)) = ∑ i : Fin s, ((β i).2 : ℤ) := by
          exact_mod_cast h1.trans h2.symm
        exact sub_eq_zero.mpr h12z
    rw [← Finset.sum_filter, hset_eq]
  rw [hsigma, sigmaSum_apply, Finset.mul_sum, Finset.mul_sum]

private lemma iteratedDeriv_integral_of_analytic {G : ℂ × ℂ → ℂ} {ρ₀ : ℝ}
    (hG : ∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      AnalyticAt ℂ G (ρ, w)) :
    ∀ n : ℕ, ∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀,
      iteratedDeriv n (fun z ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        G (z, Complex.exp (θ * Complex.I))) ρ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv n (fun z ↦ G (z, Complex.exp (θ * Complex.I))) ρ := by
  intro n
  induction n with
  | zero => intro ρ _; simp
  | succ n ih =>
    intro ρ hρ
    let F : ℂ → ℝ → ℂ := fun z θ ↦
      iteratedDeriv n (fun ζ ↦ G (ζ, Complex.exp (θ * Complex.I))) z
    have hW_mem : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5} :=
      fun θ ↦ by rw [Set.mem_ofPred_eq, Complex.norm_exp_ofReal_mul_I]; constructor <;> norm_num
    have hF_an : ∀ z ∈ Metric.ball (0 : ℂ) ρ₀, ∀ θ : ℝ,
        AnalyticAt ℂ (fun p : ℂ × ℂ ↦
          iteratedDeriv n (fun ζ ↦ G (ζ, p.2)) p.1) (z, Complex.exp (θ * Complex.I)) := by
      intro z hz θ
      let G' : ℂ × ℂ → ℂ := fun p ↦ G (p.2, p.1)
      have hG'_an : AnalyticAt ℂ G' (Complex.exp (θ * Complex.I), z) :=
        (hG z hz (Complex.exp (θ * Complex.I)) (hW_mem θ)).comp_of_eq
          (analyticAt_snd.prod analyticAt_fst) rfl
      have hid_an := hG'_an.iteratedDeriv_snd n
      exact hid_an.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
    have hderiv_at : HasDerivAt (fun z ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F z θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun ζ ↦ F ζ θ) ρ) ρ := by
      have hF₁ : ContinuousOn F.uncurry
          (Metric.ball (0 : ℂ) ρ₀ ×ˢ uIcc (0 : ℝ) (2 * Real.pi)) := by
        intro ⟨z, θ⟩ ⟨hz, _⟩
        have han := hF_an z hz θ
        have hcomp : ContinuousAt (fun p : ℂ × ℝ ↦ (p.1, Complex.exp (p.2 * Complex.I))) (z, θ) :=
          continuousAt_fst.prodMk
            ((Complex.continuous_exp.comp
              (Complex.continuous_ofReal.mul continuous_const)).continuousAt.comp
                continuousAt_snd)
        exact (han.continuousAt.comp_of_eq hcomp rfl).continuousWithinAt
      have hF₂ : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
          DifferentiableOn ℂ (fun z ↦ F z θ) (Metric.ball (0 : ℂ) ρ₀) := fun θ _ z hz ↦
        ((hF_an z hz θ).comp_of_eq ((analyticAt_id (𝕜 := ℂ) (z := z)).prod
          (analyticAt_const (v := Complex.exp (θ * Complex.I))))
            rfl).differentiableAt.differentiableWithinAt
      have hF₃ : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun z ↦ F z p.2) p.1)
          (Metric.ball (0 : ℂ) ρ₀ ×ˢ uIcc (0 : ℝ) (2 * Real.pi)) := by
        intro ⟨z, θ⟩ ⟨hz, _⟩
        let H : ℂ × ℂ → ℂ := fun p ↦ iteratedDeriv n (fun ζ ↦ G (ζ, p.2)) p.1
        have hH_an : AnalyticAt ℂ H (z, Complex.exp (θ * Complex.I)) := hF_an z hz θ
        have hH_fd : AnalyticAt ℂ (fun p : ℂ × ℂ ↦
            (fderiv ℂ H p).comp (ContinuousLinearMap.inl ℂ ℂ ℂ))
            (z, Complex.exp (θ * Complex.I)) :=
          ((ContinuousLinearMap.compL ℂ ℂ (ℂ × ℂ) ℂ).flip
            (ContinuousLinearMap.inl ℂ ℂ ℂ)).analyticAt _ |>.comp hH_an.fderiv
        have hcomp : ContinuousAt (fun p : ℂ × ℝ ↦ (p.1, Complex.exp (p.2 * Complex.I))) (z, θ) :=
          continuousAt_fst.prodMk
            ((Complex.continuous_exp.comp
              (Complex.continuous_ofReal.mul continuous_const)).continuousAt.comp
                continuousAt_snd)
        have hcongr : (fun p : ℂ × ℝ ↦ fderiv ℂ (fun z' ↦ F z' p.2) p.1) =ᶠ[𝓝 (z, θ)]
            fun p ↦ (fderiv ℂ H (p.1, Complex.exp (p.2 * Complex.I))).comp
              (ContinuousLinearMap.inl ℂ ℂ ℂ) := by
          filter_upwards [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩] with p hp
          have hHp : AnalyticAt ℂ H (p.1, Complex.exp (p.2 * Complex.I)) := hF_an p.1 hp.1 p.2
          have hd := hHp.differentiableAt.hasFDerivAt.comp p.1
            (hasFDerivAt_prodMk_left (𝕜 := ℂ) p.1 (Complex.exp (p.2 * Complex.I)))
          exact hd.fderiv
        exact ((hH_fd.continuousAt.comp_of_eq hcomp rfl).congr hcongr.symm).continuousWithinAt
      have hfderiv := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
        (μ := volume) (Metric.isOpen_ball.mem_nhds hρ) hF₁ hF₂ hF₃
      have hhas := hfderiv.hasDerivAt
      have hderiv_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℂ (fun z ↦ F z θ) ρ) 1 =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun ζ ↦ F ζ θ) ρ := by
        have hint : IntervalIntegrable
            (fun θ ↦ fderiv ℂ (fun z ↦ F z θ) ρ) volume 0 (2 * Real.pi) := by
          refine ContinuousOn.intervalIntegrable ?_
          intro θ hθ
          exact (hF₃ (ρ, θ) ⟨hρ, hθ⟩).comp
            (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
            (fun θ' hθ' ↦ ⟨hρ, hθ'⟩)
        rw [ContinuousLinearMap.intervalIntegral_apply hint 1]
        rfl
      rwa [hderiv_eq] at hhas
    have hev : (fun z ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F z θ) =ᶠ[𝓝 ρ]
        iteratedDeriv n (fun z ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          G (z, Complex.exp (θ * Complex.I))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hρ] with z hz
      exact (ih z hz).symm
    have hderiv_it := hderiv_at.congr_of_eventuallyEq hev.symm
    rw [iteratedDeriv_succ, hderiv_it.deriv]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [iteratedDeriv_succ]

private lemma polar_theta_coeff_two {c : ℕ × ℕ → ℂ} {ρ₀ δ₂ : ℝ}
    (Rc : ℂ → ℂ → ℂ) (hρ₀ : 0 < ρ₀)
    (hRc_prop : ∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      Rc ρ w ∈ Metric.ball (0 : ℂ) δ₂ ∧ polarComplexCoord c (Rc ρ w) w = ρ ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ρ, w) ∧ Rc (-ρ) (-w) = -Rc ρ w)
    (hRc0 : ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      Rc 0 w = 0 ∧ deriv (fun ρ ↦ Rc ρ w) 0 = 1)
    (θ : ℝ) :
    iteratedDeriv 2 (fun z ↦ Rc z (Complex.exp (θ * Complex.I)) ^ 2) 0 = 2 := by
  let w : ℂ := Complex.exp (θ * Complex.I)
  have hw : w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5} := by
    rw [Set.mem_ofPred_eq, Complex.norm_exp_ofReal_mul_I]; constructor <;> norm_num
  have hRc_z_an : AnalyticAt ℂ (fun z ↦ Rc z w) 0 :=
    (hRc_prop 0 (Metric.mem_ball_self hρ₀) w hw).2.2.1.comp_of_eq
      ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).prod (analyticAt_const (v := w))) rfl
  have hF2 : ((2 : ℕ).factorial : ℂ)⁻¹ *
      iteratedDeriv 2 (fun z ↦ Rc z w ^ 2) 0 =
      PowerSeries.coeff 2 (TauCeti.taylorSeries (fun z ↦ Rc z w ^ 2) 0) := by
    have hc := (hRc_z_an.pow 2).hasFPowerSeriesAt.coeff_taylorSeries 2
    change PowerSeries.coeff 2 (TauCeti.taylorSeries (fun z ↦ Rc z w ^ 2) 0) =
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        iteratedDeriv n (fun z ↦ Rc z w ^ 2) 0 / (n.factorial : ℂ)).coeff 2 at hc
    rw [FormalMultilinearSeries.coeff_ofScalars, div_eq_mul_inv,
      mul_comm (iteratedDeriv 2 (fun z ↦ Rc z w ^ 2) 0)] at hc
    exact hc.symm
  have hR_ps : PowerSeries.constantCoeff (TauCeti.taylorSeries (fun z ↦ Rc z w) 0) = 0 ∧
      PowerSeries.coeff 1 (TauCeti.taylorSeries (fun z ↦ Rc z w) 0) = 1 := by
    constructor
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.coeff_taylorSeries]
      simpa using (hRc0 w hw).1
    · have hc := hRc_z_an.hasFPowerSeriesAt.coeff_taylorSeries 1
      have hd1 : deriv (fun z ↦ Rc z w) 0 = 1 := (hRc0 w hw).2
      rw [FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_one, hd1] at hc
      simpa using hc
  have hpow_eq : TauCeti.taylorSeries (fun z ↦ Rc z w ^ 2) 0 =
      TauCeti.taylorSeries (fun z ↦ Rc z w) 0 ^ 2 := by
    change TauCeti.taylorSeries ((fun z ↦ Rc z w) ^ 2) 0 = _
    exact TauCeti.taylorSeries_pow hRc_z_an 2
  rw [hpow_eq, sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero] at hF2
  simp only [Nat.cast_ofNat, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff,
    hR_ps.1, hR_ps.2, zero_mul, mul_zero, zero_add, add_zero, one_mul, Nat.factorial_two] at hF2
  have := congrArg (2 * ·) hF2
  field_simp at this
  exact this

private lemma polar_theta_coeff_even {c : ℕ × ℕ → ℂ} {r ρ₀ δ₂ : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (Rc : ℂ → ℂ → ℂ) (hρ₀ : 0 < ρ₀)
    (hRc_prop : ∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      Rc ρ w ∈ Metric.ball (0 : ℂ) δ₂ ∧ polarComplexCoord c (Rc ρ w) w = ρ ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ρ, w) ∧ Rc (-ρ) (-w) = -Rc ρ w)
    (hRc0 : ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      Rc 0 w = 0 ∧ deriv (fun ρ ↦ Rc ρ w) 0 = 1)
    (d : ℕ) (θ : ℝ) :
    iteratedDeriv (2 * (d + 2)) (fun z ↦ Rc z (Complex.exp (θ * Complex.I)) ^ 2) 0 =
      ((2 * (d + 2)).factorial : ℂ) *
        (-∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
          isochronicityCoeff (d + 1) s *
            PowerSeries.coeff (2 * (d + 1))
              ((TauCeti.taylorSeries
                (fun ζ ↦ ζ * polarPsiSeries c ζ (Complex.exp (θ * Complex.I))) 0) ^ s)) := by
  let w : ℂ := Complex.exp (θ * Complex.I)
  have hw : w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5} := by
    rw [Set.mem_ofPred_eq, Complex.norm_exp_ofReal_mul_I]; constructor <;> norm_num
  have hwW : w ∈ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2} := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hRc_z_an : AnalyticAt ℂ (fun z ↦ Rc z w) 0 :=
    (hRc_prop 0 (Metric.mem_ball_self hρ₀) w hw).2.2.1.comp_of_eq
      ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).prod (analyticAt_const (v := w))) rfl
  have hPsi_an := analyticOnNhd_polarPsiSeries hr hconv
  have hPsi_w_an : AnalyticAt ℂ (fun ζ ↦ polarPsiSeries c ζ w) 0 :=
    AnalyticAt.comp_of_eq (g := fun q : ℂ × ℂ ↦ polarPsiSeries c q.1 q.2)
      (hPsi_an (0, w) ⟨Metric.mem_ball_self (by positivity), hwW⟩)
      ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).prod (analyticAt_const (v := w))) rfl
  have hZ_w_an : AnalyticAt ℂ (fun ζ ↦ 1 + ζ * polarPsiSeries c ζ w) 0 :=
    analyticAt_const.add (analyticAt_id.mul hPsi_w_an)
  have hW_w_an : AnalyticAt ℂ (fun ζ ↦ (1 + ζ * polarPsiSeries c ζ w) ^ (2⁻¹ : ℂ)) 0 :=
    hZ_w_an.cpow analyticAt_const (by simp)
  have hS_w_an : AnalyticAt ℂ (fun ζ ↦ polarComplexCoord c ζ w) 0 :=
    analyticAt_id.mul hW_w_an
  let U : PowerSeries ℂ := TauCeti.taylorSeries (fun ζ ↦ polarComplexCoord c ζ w) 0
  let F : PowerSeries ℂ := TauCeti.taylorSeries (fun z ↦ Rc z w ^ 2) 0
  let V : PowerSeries ℂ := TauCeti.taylorSeries (fun ζ ↦ 1 + ζ * polarPsiSeries c ζ w) 0
  have hS0 : polarComplexCoord c 0 w = 0 := by simp [polarComplexCoord_apply]
  have hd_S0 : deriv (fun ζ ↦ polarComplexCoord c ζ w) 0 = 1 := by
    have hd1 : HasDerivAt (fun ζ ↦ ζ * (1 + ζ * polarPsiSeries c ζ w) ^ (2⁻¹ : ℂ))
        (1 * (1 + 0 * polarPsiSeries c 0 w) ^ (2⁻¹ : ℂ) +
          0 * deriv (fun ζ ↦ (1 + ζ * polarPsiSeries c ζ w) ^ (2⁻¹ : ℂ)) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hW_w_an.differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun ζ ↦ polarComplexCoord c ζ w) 1 0 := by
      simpa [polarComplexCoord_apply] using hd1
    exact hd2.deriv
  have hU0 : PowerSeries.constantCoeff U = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.coeff_taylorSeries]
    exact hS0
  have hU1 : PowerSeries.coeff 1 U = 1 := by
    have hc := hS_w_an.hasFPowerSeriesAt.coeff_taylorSeries 1
    rw [FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_one, hd_S0] at hc
    simpa [U] using hc
  have hcomp_fun : (fun z ↦ Rc z w ^ 2) ∘ (fun ζ ↦ polarComplexCoord c ζ w) =ᶠ[𝓝 0]
      fun ζ ↦ ζ ^ 2 := by
    have hstrict := (hS_w_an.hasStrictDerivAt.congr_deriv hd_S0).hasStrictFDerivAt_equiv one_ne_zero
    obtain ⟨U₀, hU_nhds, hU_inj⟩ := hstrict.exists_mem_nhds_injOn
    have hRc_cont : ContinuousAt (fun z ↦ Rc z w) (polarComplexCoord c 0 w) := by
      simpa [hS0] using hRc_z_an.continuousAt
    have hS_cont : ContinuousAt (fun ζ ↦ polarComplexCoord c ζ w) 0 := hS_w_an.continuousAt
    have hRc_tendsto : Tendsto (fun ζ ↦ Rc (polarComplexCoord c ζ w) w) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt ((fun z ↦ Rc z w) ∘ fun ζ ↦ polarComplexCoord c ζ w) 0 :=
        ContinuousAt.comp hRc_cont hS_cont
      simp only [ContinuousAt, Function.comp_def, hS0, (hRc0 w hw).1] at hc
      exact hc
    have hRc_mem_U : ∀ᶠ ζ in 𝓝 (0 : ℂ), Rc (polarComplexCoord c ζ w) w ∈ U₀ :=
      hRc_tendsto.eventually hU_nhds
    have hball0 : Metric.ball (0 : ℂ) ρ₀ ∈ 𝓝 (polarComplexCoord c 0 w) := by
      rw [hS0]; exact Metric.ball_mem_nhds 0 hρ₀
    have hS_mem_ball : ∀ᶠ ζ in 𝓝 (0 : ℂ), polarComplexCoord c ζ w ∈ Metric.ball (0 : ℂ) ρ₀ :=
      hS_cont.eventually hball0
    filter_upwards [hU_nhds, hRc_mem_U, hS_mem_ball] with ζ hζU hRcU hSball
    have hS_inv := (hRc_prop (polarComplexCoord c ζ w) hSball w hw).2.1
    have hRc_eq : Rc (polarComplexCoord c ζ w) w = ζ := hU_inj hRcU hζU hS_inv
    dsimp only [Function.comp_apply]
    rw [hRc_eq]
  have hcomp_ts : F.subst U = PowerSeries.X ^ 2 := by
    have hts_eq : TauCeti.taylorSeries
        ((fun z ↦ Rc z w ^ 2) ∘ fun ζ ↦ polarComplexCoord c ζ w) 0 =
        TauCeti.taylorSeries (fun ζ : ℂ ↦ ζ ^ 2) 0 :=
      TauCeti.taylorSeries_congr hcomp_fun
    have hcomp_rw := taylorSeries_comp_zero (hRc_z_an.pow 2) hS_w_an hS0
    change TauCeti.taylorSeries ((fun z ↦ Rc z w ^ 2) ∘ fun ζ ↦ polarComplexCoord c ζ w) 0 =
        F.subst U at hcomp_rw
    rw [hcomp_rw] at hts_eq
    have hx2 : TauCeti.taylorSeries (fun ζ : ℂ ↦ ζ ^ 2) 0 = PowerSeries.X ^ 2 := by
      rw [show (fun ζ : ℂ ↦ ζ ^ 2) = (fun ζ : ℂ ↦ ζ - 0) ^ 2 by ext ζ; simp,
        TauCeti.taylorSeries_pow (analyticAt_id.sub analyticAt_const) 2,
        TauCeti.taylorSeries_sub_const]
    exact hts_eq.trans hx2
  have hUV : U ^ 2 = PowerSeries.X ^ 2 * V := by
    have hU_sq_fn : (fun ζ ↦ polarComplexCoord c ζ w) ^ 2 =
        (fun ζ : ℂ ↦ ζ ^ 2) * fun ζ ↦ 1 + ζ * polarPsiSeries c ζ w := by
      ext ζ
      dsimp only [Pi.pow_apply, Pi.mul_apply, polarComplexCoord_apply]
      rw [mul_pow, show (2⁻¹ : ℂ) = (((2 : ℕ) : ℂ)⁻¹) by norm_num,
        Complex.cpow_nat_inv_pow _ two_ne_zero]
    have hx2 : TauCeti.taylorSeries (fun ζ : ℂ ↦ ζ ^ 2) 0 = PowerSeries.X ^ 2 := by
      rw [show (fun ζ : ℂ ↦ ζ ^ 2) = (fun ζ : ℂ ↦ ζ - 0) ^ 2 by ext ζ; simp,
        TauCeti.taylorSeries_pow (analyticAt_id.sub analyticAt_const) 2,
        TauCeti.taylorSeries_sub_const]
    calc
      U ^ 2 = TauCeti.taylorSeries ((fun ζ ↦ polarComplexCoord c ζ w) ^ 2) 0 :=
        (TauCeti.taylorSeries_pow hS_w_an 2).symm
      _ = TauCeti.taylorSeries
            ((fun ζ : ℂ ↦ ζ ^ 2) * fun ζ ↦ 1 + ζ * polarPsiSeries c ζ w) 0 := by rw [hU_sq_fn]
      _ = TauCeti.taylorSeries (fun ζ : ℂ ↦ ζ ^ 2) 0 * V :=
        TauCeti.taylorSeries_mul (analyticAt_id.pow 2) hZ_w_an
      _ = PowerSeries.X ^ 2 * V := by rw [hx2]
  have hV0 : PowerSeries.constantCoeff V = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.coeff_taylorSeries]
    simp
  have hLag := coeff_even_of_subst_X_sq hU0 hU1 hcomp_ts V hV0 hUV (d + 1)
  let T : PowerSeries ℂ := TauCeti.taylorSeries (fun ζ ↦ ζ * polarPsiSeries c ζ w) 0
  have hT0 : PowerSeries.constantCoeff T = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.coeff_taylorSeries]
    simp
  have hV_eq : V = 1 + T := by
    let f1 : ℂ → ℂ := fun _ ↦ 1
    let f2 : ℂ → ℂ := fun ζ ↦ ζ * polarPsiSeries c ζ w
    have hf1 : AnalyticAt ℂ f1 0 := analyticAt_const
    have hf2 : AnalyticAt ℂ f2 0 := analyticAt_id.mul hPsi_w_an
    have hc1 : TauCeti.taylorSeries f1 0 = 1 := by simp [f1]
    have hadd := TauCeti.taylorSeries_add hf1 hf2
    change TauCeti.taylorSeries (fun ζ ↦ 1 + ζ * polarPsiSeries c ζ w) 0 =
      TauCeti.taylorSeries f1 0 + TauCeti.taylorSeries f2 0 at hadd
    rw [hc1] at hadd
    exact hadd
  have hnegT0 : PowerSeries.constantCoeff (-T) = 0 := by simp [hT0]
  have hV_inv_subst : V⁻¹ ^ (d + 2) =
      (PowerSeries.invOneSubPow ℂ (d + 2)).val.subst (-T) := by
    rw [PowerSeries.inv_pow]
    refine (PowerSeries.inv_eq_iff_mul_eq_one (by simp [hV0])).mpr ?_
    have hV_pow :
        V ^ (d + 2) = ((1 - PowerSeries.X : PowerSeries ℂ) ^ (d + 2)).subst (-T) := by
      have hsub : PowerSeries.HasSubst (-T) := PowerSeries.HasSubst.of_constantCoeff_zero' hnegT0
      rw [PowerSeries.subst_pow hsub, PowerSeries.subst_sub hsub, PowerSeries.subst_one,
        PowerSeries.subst_X hsub, sub_neg_eq_add, hV_eq]
    rw [hV_pow, ← PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero' hnegT0),
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.val_inv, PowerSeries.subst_one]
  have hcoeff_Vinv : PowerSeries.coeff (2 * (d + 1)) (V⁻¹ ^ (d + 2)) =
      ∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
        (((Nat.choose ((d + 1) + s) (d + 1) : ℕ) : ℂ) * (-1 : ℂ) ^ s) *
          PowerSeries.coeff (2 * (d + 1)) (T ^ s) := by
    rw [hV_inv_subst, PowerSeries.coeff_subst_eq_sum_range _ hnegT0 (2 * (d + 1)),
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    have hzero0 :
        PowerSeries.coeff 0 (PowerSeries.mk fun n ↦ (Nat.choose (d + 1 + n) (d + 1) : ℂ)) •
          PowerSeries.coeff (2 * (d + 1)) ((-T) ^ 0) = 0 := by
      simp [pow_zero, PowerSeries.coeff_one, show 2 * (d + 1) ≠ 0 by omega]
    rw [Finset.sum_range_succ', hzero0, add_zero]
    have hIcc : (Finset.range (2 * (d + 1))).image (· + 1) = Finset.Icc 1 (2 * (d + 1)) := by
      ext s; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨s - 1, by omega, by omega⟩
    rw [← hIcc, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mk, smul_eq_mul, neg_eq_neg_one_mul T, mul_pow,
      ← map_one PowerSeries.C, ← map_neg PowerSeries.C,
      ← map_pow PowerSeries.C (-1 : ℂ) (k + 1), PowerSeries.coeff_C_mul]
    ring
  have hF_coeff : ((2 * (d + 2)).factorial : ℂ)⁻¹ *
      iteratedDeriv (2 * (d + 2)) (fun z ↦ Rc z w ^ 2) 0 =
      PowerSeries.coeff (2 * (d + 2)) F := by
    have hc := (hRc_z_an.pow 2).hasFPowerSeriesAt.coeff_taylorSeries (2 * (d + 2))
    change PowerSeries.coeff (2 * (d + 2)) (TauCeti.taylorSeries (fun z ↦ Rc z w ^ 2) 0) =
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        iteratedDeriv n (fun z ↦ Rc z w ^ 2) 0 / (n.factorial : ℂ)).coeff (2 * (d + 2)) at hc
    rw [FormalMultilinearSeries.coeff_ofScalars, div_eq_mul_inv,
      mul_comm (iteratedDeriv (2 * (d + 2)) (fun z ↦ Rc z w ^ 2) 0)] at hc
    exact hc.symm
  have hcoeff_comb : ((2 * (d + 2)).factorial : ℂ)⁻¹ *
      iteratedDeriv (2 * (d + 2)) (fun z ↦ Rc z w ^ 2) 0 =
      -∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
        isochronicityCoeff (d + 1) s * PowerSeries.coeff (2 * (d + 1)) (T ^ s) := by
    have hd2_ne : ((d + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfact_rel : ∀ s ∈ Finset.Icc 1 (2 * (d + 1)),
        (((d + 2 : ℕ) : ℂ)⁻¹ *
          (((Nat.choose ((d + 1) + s) (d + 1) : ℕ) : ℂ) * (-1 : ℂ) ^ s)) =
          -isochronicityCoeff (d + 1) s := fun s hs ↦ by
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hch : Nat.choose (d + 1 + s) (d + 1) * (d + 1)! * s ! = (d + 1 + s)! := by
        have := Nat.add_choose_mul_factorial_mul_factorial (d + 1) s
        simpa [Nat.choose_symm_add] using this
      have hchC : ((Nat.choose (d + 1 + s) (d + 1) : ℕ) : ℂ) *
          (((d + 1)! : ℕ) : ℂ) * ((s ! : ℕ) : ℂ) = (((d + 1 + s)! : ℕ) : ℂ) := by
        exact_mod_cast hch
      have hd1_ne : (((d + 1)! : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
      have hs_ne : ((s ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hpow1 : (-1 : ℂ) ^ s = -((-1 : ℂ) ^ (s - 1)) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
        ring
      have hfac2 : ((d + 2 : ℕ) : ℂ) * (((d + 1)! : ℕ) : ℂ) = (((d + 2)! : ℕ) : ℂ) := by
        exact_mod_cast (Nat.factorial_succ (d + 1)).symm
      calc
        ((d + 2 : ℕ) : ℂ)⁻¹ * (((Nat.choose (d + 1 + s) (d + 1) : ℕ) : ℂ) * (-1 : ℂ) ^ s)
          = ((d + 2 : ℕ) : ℂ)⁻¹ *
              ((((d + 1 + s)! : ℕ) : ℂ) / ((((d + 1)! : ℕ) : ℂ) * ((s ! : ℕ) : ℂ)) *
                (-1 : ℂ) ^ s) := by
            congr 2; rw [← hchC]; field_simp [hd1_ne, hs_ne]
        _ = -(((-1 : ℂ) ^ (s - 1)) * (((d + 1 + s)! : ℕ) : ℂ) /
              (((s ! : ℕ) : ℂ) * (((d + 2)! : ℕ) : ℂ))) := by
            rw [hpow1, ← hfac2]; field_simp [hd2_ne, hd1_ne, hs_ne]
        _ = -isochronicityCoeff (d + 1) s := by
            rw [isochronicityCoeff_apply, Nat.cast_mul, show d + 1 + 1 = d + 2 from rfl]
    have hF_eq : PowerSeries.coeff (2 * (d + 2)) F =
        ((d + 2 : ℕ) : ℂ)⁻¹ * PowerSeries.coeff (2 * (d + 1)) (V⁻¹ ^ (d + 2)) := by
      have hLag' : ((d + 2 : ℕ) : ℂ) * PowerSeries.coeff (2 * (d + 2)) F =
          PowerSeries.coeff (2 * (d + 1)) (V⁻¹ ^ (d + 2)) := by
        simpa only [show d + 1 + 1 = d + 2 from rfl] using hLag
      have hmul := congrArg (((d + 2 : ℕ) : ℂ)⁻¹ * ·) hLag'
      rw [← mul_assoc, inv_mul_cancel₀ hd2_ne, one_mul] at hmul
      exact hmul
    rw [hF_coeff, hF_eq, hcoeff_Vinv, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← mul_assoc, hfact_rel s hs]; ring
  have hfac_ne : ((2 * (d + 2)).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * (d + 2))
  have hmul := congrArg (((2 * (d + 2)).factorial : ℂ) * ·) hcoeff_comb
  rw [← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul] at hmul
  exact hmul

private lemma intervalIntegrable_polarPsi_taylor_pow {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (m s : ℕ) (C : ℂ) :
    IntervalIntegrable (fun θ : ℝ ↦
      C * PowerSeries.coeff m
        ((TauCeti.taylorSeries
          (fun ζ ↦ ζ * polarPsiSeries c ζ (Complex.exp (θ * Complex.I))) 0) ^ s))
      volume 0 (2 * Real.pi) := by
  let w : ℝ → ℂ := fun θ ↦ Complex.exp (θ * Complex.I)
  have hw_cont : Continuous w :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hw_inv_cont : Continuous fun θ : ℝ ↦ (w θ)⁻¹ :=
    hw_cont.inv₀ fun θ ↦ Complex.exp_ne_zero _
  let g : ℕ → ℝ → ℂ := fun n θ ↦
    if n = 0 then 0
    else ∑ β ∈ Finset.filter (fun β : ℕ × ℕ ↦ 3 ≤ β.1 + β.2 ∧ β.1 + β.2 - 2 = n)
        (Finset.range (n + 3) ×ˢ Finset.range (n + 3)),
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β * (w θ) ^ β.1 * (w θ)⁻¹ ^ β.2
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦ by
    dsimp only [g]
    split_ifs
    · exact continuous_const
    · refine continuous_finsetSum _ fun β _ ↦ ?_
      exact (((continuous_const.mul (hw_cont.pow β.1)).mul (hw_inv_cont.pow β.2)))
  have hfun_eq : (fun θ : ℝ ↦
      C * PowerSeries.coeff m
        ((TauCeti.taylorSeries
          (fun ζ ↦ ζ * polarPsiSeries c ζ (Complex.exp (θ * Complex.I))) 0) ^ s)) =
      fun θ : ℝ ↦
        C * ∑ l ∈ (Finset.range s).finsuppAntidiag m, ∏ i ∈ Finset.range s, g (l i) θ := by
    funext θ
    have hwW : w θ ∈ {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
      rw [Set.mem_ofPred_eq, Complex.norm_exp_ofReal_mul_I]; constructor <;> norm_num
    have hcoeff := (coeff_taylorSeries_X_mul_polarPsi hr hconv (w θ) hwW).2
    rw [PowerSeries.coeff_pow]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    exact hcoeff (l i)
  rw [hfun_eq]
  refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
  exact continuous_const.mul
    (continuous_finsetSum _ fun l _ ↦ continuous_finsetProd _ fun i _ ↦ hg_cont (l i))

/-- **Power-series expansion of the polar action area.** Under `hconv` and `hH`, there exists
`ρ₀ > 0` such that `polarActionArea H` is real-analytic on `Metric.ball 0 ρ₀`, satisfies
`polarActionArea H (-ρ) = polarActionArea H ρ`, and admits the convergent Taylor expansion
`polarActionArea H ρ = 2π ρ^2 - 2π ∑' d, Re(∑_{s=1}^{2(d+1)} c_{d+1,s} Σ^{d+1}_s) ρ^{2(d+2)}`
on `(-ρ₀, ρ₀)`. -/
theorem polar_action_area_series {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    ∃ ρ₀ > (0 : ℝ), AnalyticOnNhd ℝ (polarActionArea H) (Metric.ball 0 ρ₀) ∧
      (∀ ρ : ℝ, |ρ| < ρ₀ → polarActionArea H (-ρ) = polarActionArea H ρ) ∧
      ∀ ρ : ℝ, |ρ| < ρ₀ →
        Summable (fun d : ℕ ↦
          (∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
            isochronicityCoeff (d + 1) s * sigmaSum c (d + 1) s).re *
              ρ ^ (2 * (d + 2))) ∧
        polarActionArea H ρ = 2 * Real.pi * ρ ^ 2 - 2 * Real.pi *
          ∑' d : ℕ, (∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
            isochronicityCoeff (d + 1) s * sigmaSum c (d + 1) s).re *
              ρ ^ (2 * (d + 2)) := by
  obtain ⟨Rc, ρ₀, δ₂, hρ₀, hδ₂, h4ρ₀, h4δ₂, _, hRc_prop, hRc0, hRc_real⟩ :=
    exists_complex_polar_radius_lift hr hconv hH
  let W₀ : Set ℂ := {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5}
  have hW_mem : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ∈ W₀ := fun θ ↦ by
    rw [Set.mem_ofPred_eq, Complex.norm_exp_ofReal_mul_I]; constructor <;> norm_num
  let G : ℂ × ℂ → ℂ := fun q ↦ Rc q.1 q.2 ^ 2
  have hG_an : ∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ W₀, AnalyticAt ℂ G (ρ, w) := fun ρ hρ w hw ↦
    (hRc_prop ρ hρ w hw).2.2.1.pow 2
  let AC : ℂ → ℂ := fun z ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), Rc z (Complex.exp (θ * Complex.I)) ^ 2
  have hAC_an : AnalyticOnNhd ℂ AC (Metric.ball (0 : ℂ) ρ₀) := by
    intro z hz
    let K : Set ℂ := Metric.sphere (0 : ℂ) 1
    have hK : IsCompact K := isCompact_sphere (0 : ℂ) 1
    have hφ : Continuous fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have hφK : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∈ K := fun θ ↦ by
      simp [K, Complex.norm_exp_ofReal_mul_I]
    have hG_K : ∀ y ∈ K, AnalyticAt ℂ G (z, y) := fun y hy ↦ by
      have hy_norm : ‖y‖ = 1 := by simpa [K] using hy
      exact hG_an z hz y (by rw [Set.mem_ofPred_eq, hy_norm]; constructor <;> norm_num)
    have hg : Integrable (fun _ : ℝ ↦ (1 : ℂ))
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hsm : AnalyticAt ℂ (fun q : ℂ ↦ ∫ θ : ℝ,
          (1 : ℂ) • G (q, Complex.exp ((θ : ℂ) * Complex.I))
            ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi)))) z :=
      TauCeti.analyticAt_integral_smul hK hφ hφK hG_K hg
    refine hsm.congr (Eventually.of_forall fun q ↦ ?_)
    dsimp only [AC, G]
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp only [one_smul]
  have hAC_real : ∀ ρ : ℝ, |ρ| < ρ₀ → AC ρ = ((polarActionArea H ρ : ℝ) : ℂ) := fun ρ hρ ↦ by
    rw [polarActionArea_apply]
    have hint : IntervalIntegrable
        (fun θ ↦ (polarRadius H ρ θ ^ 2 : ℝ)) volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      have hcont_c : Continuous fun θ : ℝ ↦ Rc (ρ : ℂ) (Complex.exp (θ * Complex.I)) := by
        rw [continuous_iff_continuousAt]; intro θ
        have hρ_ball : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) ρ₀ := by
          simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hρ
        have han := (hRc_prop (ρ : ℂ) hρ_ball _ (hW_mem θ)).2.2.1
        have hcomp : ContinuousAt (fun t : ℝ ↦ ((ρ : ℂ), Complex.exp (t * Complex.I))) θ :=
          continuousAt_const.prodMk
            ((Complex.continuous_exp.comp
              (Complex.continuous_ofReal.mul continuous_const)).continuousAt)
        exact han.continuousAt.comp_of_eq hcomp rfl
      have hre_eq : (fun θ : ℝ ↦ polarRadius H ρ θ ^ 2) =
          fun θ : ℝ ↦ (Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re ^ 2 := funext fun θ ↦ by
        rw [(hRc_real ρ hρ θ).2.2.2.2]
      rw [hre_eq]
      exact (Complex.continuous_re.comp hcont_c).pow 2
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hre := hRc_real ρ hρ θ
    rw [hre.2.2.2.2]
    have hc : Rc (ρ : ℂ) (Complex.exp (θ * Complex.I)) =
        ((Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re : ℂ) := hre.2.1
    conv_lhs => rw [hc]
    push_cast; rfl
  have harea_an : AnalyticOnNhd ℝ (polarActionArea H) (Metric.ball 0 ρ₀) := by
    intro ρ hρ
    have hρ' : |ρ| < ρ₀ := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hρ
    have hAC_at : AnalyticAt ℝ (fun t : ℝ ↦ (AC (t : ℂ)).re) ρ :=
      Complex.reCLM.analyticAt _ |>.comp
        (((hAC_an (ρ : ℂ) (by simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using
          hρ')).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt ρ))
    refine hAC_at.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hρ] with t ht
    have ht' : |t| < ρ₀ := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    rw [hAC_real t ht', Complex.ofReal_re]
  have hAC_even : ∀ z ∈ Metric.ball (0 : ℂ) ρ₀, AC (-z) = AC z := fun z hz ↦ by
    dsimp only [AC]
    have hstep1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Rc (-z) (Complex.exp (θ * Complex.I)) ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Rc z (Complex.exp (↑(θ + Real.pi) * Complex.I)) ^ 2 := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hexp : -Complex.exp (θ * Complex.I) = Complex.exp (↑(θ + Real.pi) * Complex.I) := by
        push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      have h2 := (hRc_prop z hz (-Complex.exp (θ * Complex.I))
        (by simpa [W₀] using hW_mem θ)).2.2.2
      rw [neg_neg] at h2
      rw [h2, neg_sq, hexp]
    rw [hstep1]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun θ ↦ Rc z (Complex.exp (θ * Complex.I)) ^ 2) Real.pi (a := 0) (b := 2 * Real.pi)
    rw [zero_add] at hcomp
    rw [hcomp]
    have hcont : Continuous fun θ : ℝ ↦ Rc z (Complex.exp (θ * Complex.I)) ^ 2 := by
      rw [continuous_iff_continuousAt]; intro θ
      have han := (hRc_prop z hz _ (hW_mem θ)).2.2.1
      have hc : ContinuousAt (fun t : ℝ ↦ (z, Complex.exp (t * Complex.I))) θ :=
        continuousAt_const.prodMk ((Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).continuousAt)
      exact (han.continuousAt.comp_of_eq hc rfl).pow 2
    have hper : ∀ θ : ℝ, Rc z (Complex.exp ((θ + 2 * Real.pi) * Complex.I)) ^ 2 =
        Rc z (Complex.exp (θ * Complex.I)) ^ 2 := fun θ ↦ by
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
      (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
      (hcont.intervalIntegrable (μ := volume) (2 * Real.pi) (2 * Real.pi + Real.pi))
    have hshift : (∫ θ in (2 * Real.pi)..(2 * Real.pi + Real.pi),
        Rc z (Complex.exp (θ * Complex.I)) ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi, Rc z (Complex.exp (θ * Complex.I)) ^ 2 := by
      have hc := intervalIntegral.integral_comp_add_right
        (fun θ ↦ Rc z (Complex.exp (θ * Complex.I)) ^ 2) (2 * Real.pi) (a := 0) (b := Real.pi)
      rw [zero_add, add_comm Real.pi (2 * Real.pi)] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      push_cast
      exact hper θ
    calc
      ∫ θ in Real.pi..(2 * Real.pi + Real.pi), Rc z (Complex.exp (θ * Complex.I)) ^ 2
        = (∫ θ in Real.pi..(2 * Real.pi), Rc z (Complex.exp (θ * Complex.I)) ^ 2) +
            ∫ θ in (2 * Real.pi)..(2 * Real.pi + Real.pi),
              Rc z (Complex.exp (θ * Complex.I)) ^ 2 := hadj2.symm
      _ = (∫ θ in Real.pi..(2 * Real.pi), Rc z (Complex.exp (θ * Complex.I)) ^ 2) +
            ∫ θ in (0 : ℝ)..Real.pi, Rc z (Complex.exp (θ * Complex.I)) ^ 2 := by rw [hshift]
      _ = (∫ θ in (0 : ℝ)..Real.pi, Rc z (Complex.exp (θ * Complex.I)) ^ 2) +
            ∫ θ in Real.pi..(2 * Real.pi), Rc z (Complex.exp (θ * Complex.I)) ^ 2 := add_comm _ _
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), Rc z (Complex.exp (θ * Complex.I)) ^ 2 := hadj1
  have harea_even : ∀ ρ : ℝ, |ρ| < ρ₀ → polarActionArea H (-ρ) = polarActionArea H ρ :=
    fun ρ hρ ↦ by
      have hev := hAC_even (ρ : ℂ) (by simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real]
        using hρ)
      rw [show -(ρ : ℂ) = ((-ρ : ℝ) : ℂ) by push_cast; rfl,
        hAC_real (-ρ) (by simpa using hρ), hAC_real ρ hρ] at hev
      exact Complex.ofReal_injective hev
  have hAC_coeff0 : ((0 : ℕ).factorial : ℂ)⁻¹ * iteratedDeriv 0 AC 0 = 0 := by
    have h0 : AC 0 = 0 := by
      dsimp only [AC]
      have hz : ∀ θ : ℝ, Rc 0 (Complex.exp (θ * Complex.I)) ^ 2 = 0 := fun θ ↦ by
        rw [(hRc0 _ (hW_mem θ)).1]; simp
      simp [hz]
    simp [h0]
  have hAC_coeff1 : ((1 : ℕ).factorial : ℂ)⁻¹ * iteratedDeriv 1 AC 0 = 0 := by
    rw [iteratedDeriv_integral_of_analytic hG_an 1 0 (Metric.mem_ball_self hρ₀)]
    have hz : ∀ θ : ℝ, iteratedDeriv 1 (fun z ↦ G (z, Complex.exp (θ * Complex.I))) 0 = 0 :=
      fun θ ↦ by
        rw [iteratedDeriv_one]
        have hRc_z_an : AnalyticAt ℂ (fun z ↦ Rc z (Complex.exp (θ * Complex.I))) 0 :=
          (hRc_prop 0 (Metric.mem_ball_self hρ₀) _ (hW_mem θ)).2.2.1.comp_of_eq
            ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).prod
              (analyticAt_const (v := Complex.exp (θ * Complex.I)))) rfl
        have hd : HasDerivAt (fun z ↦ Rc z (Complex.exp (θ * Complex.I)) ^ 2)
            (↑2 * Rc 0 (Complex.exp (θ * Complex.I)) ^ (2 - 1) *
              deriv (fun z ↦ Rc z (Complex.exp (θ * Complex.I))) 0) 0 :=
          hRc_z_an.differentiableAt.hasDerivAt.pow 2
        change deriv (fun z ↦ Rc z (Complex.exp (θ * Complex.I)) ^ 2) 0 = 0
        rw [hd.deriv, (hRc0 _ (hW_mem θ)).1]
        simp
    simp [hz]
  have hAC_coeff2 :
      ((2 : ℕ).factorial : ℂ)⁻¹ * iteratedDeriv 2 AC 0 = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [iteratedDeriv_integral_of_analytic hG_an 2 0 (Metric.mem_ball_self hρ₀)]
    have hz : ∀ θ : ℝ,
        iteratedDeriv 2 (fun z ↦ G (z, Complex.exp (θ * Complex.I))) 0 = 2 := fun θ ↦
      polar_theta_coeff_two Rc hρ₀ hRc_prop hRc0 θ
    simp only [hz, intervalIntegral.integral_const, sub_zero]
    norm_num; ring
  have hAC_coeff_odd :
      ∀ k : ℕ, ((2 * k + 1).factorial : ℂ)⁻¹ * iteratedDeriv (2 * k + 1) AC 0 = 0 :=
    fun k ↦ by
      have hev : (fun z : ℂ ↦ AC (-z)) =ᶠ[𝓝 0] AC := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ₀] with z hz
        exact hAC_even z hz
      have hd_neg := iteratedDeriv_comp_neg (2 * k + 1) AC (0 : ℂ)
      have hd_eq : iteratedDeriv (2 * k + 1) (fun z ↦ AC (-z)) 0 =
          iteratedDeriv (2 * k + 1) AC 0 := hev.iteratedDeriv_eq (2 * k + 1)
      rw [neg_zero, Odd.neg_one_pow ⟨k, rfl⟩] at hd_neg
      rw [hd_neg] at hd_eq
      have hit : iteratedDeriv (2 * k + 1) AC 0 = 0 := by
        have : (2 : ℂ) * iteratedDeriv (2 * k + 1) AC 0 = 0 := by linear_combination -hd_eq
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      simp [hit]
  have hAC_coeff_even : ∀ d : ℕ,
      ((2 * (d + 2)).factorial : ℂ)⁻¹ * iteratedDeriv (2 * (d + 2)) AC 0 =
        -((2 * Real.pi : ℝ) : ℂ) *
          (∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
            isochronicityCoeff (d + 1) s * sigmaSum c (d + 1) s) := fun d ↦ by
    rw [iteratedDeriv_integral_of_analytic hG_an (2 * (d + 2)) 0 (Metric.mem_ball_self hρ₀)]
    have hcoeff_eq : ∀ θ : ℝ,
        iteratedDeriv (2 * (d + 2)) (fun z ↦ G (z, Complex.exp (θ * Complex.I))) 0 =
        ∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
          (-(((2 * (d + 2)).factorial : ℂ) * isochronicityCoeff (d + 1) s)) *
            PowerSeries.coeff (2 * (d + 1))
              ((TauCeti.taylorSeries
                (fun ζ ↦ ζ * polarPsiSeries c ζ (Complex.exp (θ * Complex.I))) 0) ^ s) :=
      fun θ ↦ by
        rw [polar_theta_coeff_even hr hconv Rc hρ₀ hRc_prop hRc0 d θ,
          mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hcoeff_eq]
    have hint_s : ∀ s ∈ Finset.Icc 1 (2 * (d + 1)),
        IntervalIntegrable (fun θ : ℝ ↦
          (-(((2 * (d + 2)).factorial : ℂ) * isochronicityCoeff (d + 1) s)) *
            PowerSeries.coeff (2 * (d + 1))
              ((TauCeti.taylorSeries
                (fun ζ ↦ ζ * polarPsiSeries c ζ (Complex.exp (θ * Complex.I))) 0) ^ s))
          volume 0 (2 * Real.pi) := fun s _ ↦
      intervalIntegrable_polarPsi_taylor_pow hr hconv (2 * (d + 1)) s _
    rw [intervalIntegral.integral_finsetSum hint_s]
    have hsum_int :
        (∑ s ∈ Finset.Icc 1 (2 * (d + 1)), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (-(((2 * (d + 2)).factorial : ℂ) * isochronicityCoeff (d + 1) s)) *
            PowerSeries.coeff (2 * (d + 1))
              ((TauCeti.taylorSeries
                (fun ζ ↦ ζ * polarPsiSeries c ζ (Complex.exp (θ * Complex.I))) 0) ^ s)) =
        ((2 * (d + 2)).factorial : ℂ) * (-((2 * Real.pi : ℝ) : ℂ) *
          ∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
            isochronicityCoeff (d + 1) s * sigmaSum c (d + 1) s) := by
      have hterm : ∀ s ∈ Finset.Icc 1 (2 * (d + 1)),
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (-(((2 * (d + 2)).factorial : ℂ) * isochronicityCoeff (d + 1) s)) *
              PowerSeries.coeff (2 * (d + 1))
                ((TauCeti.taylorSeries
                  (fun ζ ↦ ζ * polarPsiSeries c ζ (Complex.exp (θ * Complex.I))) 0) ^ s)) =
          (-(((2 * (d + 2)).factorial : ℂ) * isochronicityCoeff (d + 1) s)) *
            (((2 * Real.pi : ℝ) : ℂ) * sigmaSum c (d + 1) s) := fun s _ ↦ by
        rw [intervalIntegral.integral_const_mul,
          integral_fourier_polarPsi_pow hr hconv (d + 1) s]
      rw [Finset.sum_congr rfl hterm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsum_int]
    have hfac_ne : ((2 * (d + 2)).factorial : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (2 * (d + 2))
    rw [← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
  refine ⟨ρ₀, hρ₀, harea_an, harea_even, fun ρ hρ ↦ ?_⟩
  have hρ_ball : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) ρ₀ := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hρ
  let b : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n AC 0 * (ρ : ℂ) ^ n
  have hb_hasSum : HasSum b (AC ρ) := by
    have h := Complex.hasSum_taylorSeries_on_ball hAC_an.differentiableOn hρ_ball
    refine h.congr_fun fun n ↦ ?_
    dsimp only [b]
    rw [sub_zero, smul_eq_mul, smul_eq_mul]; ring
  have hb_sum : Summable b := hb_hasSum.summable
  have hb_even_sum : Summable fun m : ℕ ↦ b (2 * m) :=
    hb_sum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hb_odd_zero : ∀ k : ℕ, b (2 * k + 1) = 0 := fun k ↦ by
    simp [b, hAC_coeff_odd k]
  have hb_even_tsum : ∑' m : ℕ, b (2 * m) = AC ρ := by
    have h := tsum_even_add_odd hb_even_sum
      (hb_sum.comp_injective
        ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ))))
    have hodd_tsum : (∑' k : ℕ, b (2 * k + 1)) = 0 := by simp [hb_odd_zero]
    rw [hodd_tsum, add_zero] at h
    exact h.trans hb_hasSum.tsum_eq
  have hb_shift2 : Summable fun d : ℕ ↦ b (2 * (d + 2)) :=
    (summable_nat_add_iff 2).mpr hb_even_sum
  -- Combine b 0 = 0, b 2 = 2π ρ^2, and b (2*(d+2)).
  let a : ℕ → ℂ := fun d ↦
    (∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
      isochronicityCoeff (d + 1) s * sigmaSum c (d + 1) s) * (ρ : ℂ) ^ (2 * (d + 2))
  have ha_eq : ∀ d : ℕ, b (2 * (d + 2)) = -((2 * Real.pi : ℝ) : ℂ) * a d := fun d ↦ by
    dsimp only [b, a]
    rw [hAC_coeff_even d]
    ring
  have ha_sum : Summable a := by
    have h2pi_ne : -((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by simp
    have heq : a = fun d ↦ (-((2 * Real.pi : ℝ) : ℂ))⁻¹ * b (2 * (d + 2)) := funext fun d ↦ by
      rw [ha_eq d, inv_mul_cancel_left₀ h2pi_ne]
    rw [heq]
    exact hb_shift2.mul_left _
  have ha_re_sum : Summable fun d : ℕ ↦ (a d).re :=
    Complex.reCLM.summable ha_sum
  have ha_re_eq : (fun d : ℕ ↦ (a d).re) = fun d : ℕ ↦
      (∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
        isochronicityCoeff (d + 1) s * sigmaSum c (d + 1) s).re * ρ ^ (2 * (d + 2)) :=
    funext fun d ↦ by
      dsimp only [a]
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
  refine ⟨ha_re_eq ▸ ha_re_sum, ?_⟩
  have hAC_val : AC ρ = ((2 * Real.pi : ℝ) : ℂ) * (ρ : ℂ) ^ 2 -
      ((2 * Real.pi : ℝ) : ℂ) * ∑' d : ℕ, a d := by
    have hsplit := (hb_even_sum.sum_add_tsum_nat_add 2).symm
    rw [hb_even_tsum, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    have hb0 : b (2 * 0) = 0 := by
      have h0 : AC 0 = 0 := by simpa using hAC_coeff0
      simp [b, h0]
    have hb2 : b (2 * 1) = ((2 * Real.pi : ℝ) : ℂ) * (ρ : ℂ) ^ 2 := by
      dsimp only [b]
      rw [mul_one, hAC_coeff2]
    have htsum_eq : ∑' d : ℕ, b (2 * (d + 2)) = -((2 * Real.pi : ℝ) : ℂ) * ∑' d : ℕ, a d := by
      simp_rw [ha_eq]
      exact ha_sum.tsum_mul_left _
    rw [hb0, zero_add, hb2, htsum_eq] at hsplit
    rw [hsplit]
    ring
  have hre := congrArg Complex.re hAC_val
  rw [hAC_real ρ hρ, Complex.ofReal_re, Complex.sub_re] at hre
  have hre1 : (((2 * Real.pi : ℝ) : ℂ) * (ρ : ℂ) ^ 2).re = 2 * Real.pi * ρ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre2 : (((2 * Real.pi : ℝ) : ℂ) * ∑' d : ℕ, a d).re =
      2 * Real.pi * ∑' d : ℕ, (a d).re := by
    rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply, Complex.reCLM.map_tsum ha_sum]
    rfl
  rw [hre1, hre2] at hre
  have ha_re_pt : ∀ d : ℕ, (a d).re =
      (∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
        isochronicityCoeff (d + 1) s * sigmaSum c (d + 1) s).re * ρ ^ (2 * (d + 2)) :=
    fun d ↦ congrFun ha_re_eq d
  simp_rw [ha_re_pt] at hre
  exact hre

end Papers.arxiv_2112_15063
