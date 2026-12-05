module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06416.Defs
public import Papers.arxiv_2108_06416.Injectivity

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dimension-General Runaway Counterexample (`arXiv:2108.06416v8`)

Formalizes the shared cubic-cutoff calculus and tail-exponential-stability helper lemmas together
with the dimension-general (`n > 0`) runaway counterexample `bnnmycRunawayFieldN` showing that
`(G1)`, `(G2)`, and `(G3*)` imply neither `IsGNUAS` nor `IsPartiallyInjective`, refuting both
Conjecture 2 (`BoundedNNMYConjectureFor n`) and Conjecture 3
(`NonautonomousWeakMYConjectureFor n`) for every positive dimension `n > 0`.

## Main declarations

* `Papers.arxiv_2108_06416.bnnmycCutoffDeriv`,
  `Papers.arxiv_2108_06416.hasDerivAt_bnnmycCutoff`,
  `Papers.arxiv_2108_06416.continuous_bnnmycCutoff`,
  `Papers.arxiv_2108_06416.nonuniformSpectrum_subset_Iio_zero_of_eq_neg_id_tail`:
  shared cubic-cutoff calculus and negative-identity tail spectrum helpers.
* `Papers.arxiv_2108_06416.bnnmycRunawayFieldN`,
  `Papers.arxiv_2108_06416.satisfiesG1_bnnmycRunawayFieldN`,
  `Papers.arxiv_2108_06416.satisfiesG2_bnnmycRunawayFieldN`,
  `Papers.arxiv_2108_06416.satisfiesG3Star_bnnmycRunawayFieldN`,
  `Papers.arxiv_2108_06416.not_isGNUAS_bnnmycRunawayFieldN`,
  `Papers.arxiv_2108_06416.not_isPartiallyInjective_bnnmycRunawayFieldN`,
  `Papers.arxiv_2108_06416.not_boundedNNMYConjectureFor_of_pos`,
  `Papers.arxiv_2108_06416.not_nonautonomousWeakMYConjectureFor_of_pos`:
  dimension-general counterexamples refuting `BoundedNNMYConjectureFor n` and
  `NonautonomousWeakMYConjectureFor n` (`0 < n`).

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`):
  Section 2.4 Conjecture 2 (`B-NUMYC`, lines 565–587) and Section 3 Conjecture 3 (Nonautonomous
  Weak Markus–Yamabe Conjecture, lines 815–818).

## Formalization Notes

* Restricting `(G3*)` to bounded piecewise continuous curves fails to control unbounded
  trajectories or collisions at exponentially growing scales: for every positive dimension `n > 0`,
  `bnnmycRunawayFieldN n hn` satisfies `(G1)`, `(G2)`, and `(G3*)`, while admitting an
  exponentially diverging forward trajectory `t ↦ (3 * exp t) • single ⟨0, hn⟩ 1`
  (`not_isGNUAS_bnnmycRunawayFieldN`) and failing partial injectivity at every time `t`
  (`not_isPartiallyInjective_bnnmycRunawayFieldN`). Thus `bnnmycRunawayFieldN n hn` refutes
  both Conjecture 2 (`BoundedNNMYConjectureFor n`, `main.tex:565–587`) via
  `not_boundedNNMYConjectureFor_of_pos` and Conjecture 3 (`NonautonomousWeakMYConjectureFor n`,
  `main.tex:815–818`) via `not_nonautonomousWeakMYConjectureFor_of_pos`.
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### 0. Shared Basis, Cutoff Calculus, and NUES Tail Helpers -/

section SharedHelpers

private lemma euc_single_self {n : ℕ} (i : Fin n) :
    (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
  simp

private lemma euc_single_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    (EuclideanSpace.single i (1 : ℝ)) j = 0 := by
  simp [h]

private lemma norm_euc_single {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i

private lemma abs_apply_le_norm {n : ℕ} (x : Euc n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Continuous derivative of the smooth `C¹` Hermite cubic cutoff `bnnmycCutoff`. -/
def bnnmycCutoffDeriv (s : ℝ) : ℝ := min 0 (-6 * (s - 1) * (2 - s))

/-- Definitional unfolding of `bnnmycCutoffDeriv`. -/
theorem bnnmycCutoffDeriv_def (s : ℝ) :
    bnnmycCutoffDeriv s = min 0 (-6 * (s - 1) * (2 - s)) := by
  unfold bnnmycCutoffDeriv; rfl

/-- The cutoff derivative `bnnmycCutoffDeriv` is continuous on `ℝ`. -/
theorem continuous_bnnmycCutoffDeriv : Continuous bnnmycCutoffDeriv := by
  unfold bnnmycCutoffDeriv; fun_prop

/-- `bnnmycCutoffDeriv` vanishes on `(-∞, 1]`. -/
theorem bnnmycCutoffDeriv_of_le_one {s : ℝ} (hs : s ≤ 1) : bnnmycCutoffDeriv s = 0 :=
  min_eq_left (by nlinarith)

/-- `bnnmycCutoffDeriv` vanishes on `[2, +∞)`. -/
theorem bnnmycCutoffDeriv_of_two_le {s : ℝ} (hs : 2 ≤ s) : bnnmycCutoffDeriv s = 0 :=
  min_eq_left (by nlinarith)

private lemma bnnmycCutoffDeriv_of_mem_Icc {s : ℝ} (hs : s ∈ Icc 1 2) :
    bnnmycCutoffDeriv s = -6 * (s - 1) * (2 - s) :=
  min_eq_right (by nlinarith [hs.1, hs.2])

/-- Uniform bound `|bnnmycCutoffDeriv s| ≤ 3 / 2` on `ℝ`. -/
theorem abs_bnnmycCutoffDeriv_le (s : ℝ) : |bnnmycCutoffDeriv s| ≤ 3 / 2 := by
  by_cases h1 : s ≤ 1
  · rw [bnnmycCutoffDeriv_of_le_one h1]; norm_num
  · by_cases h2 : 2 ≤ s
    · rw [bnnmycCutoffDeriv_of_two_le h2]; norm_num
    · have hs : s ∈ Icc 1 2 := ⟨by linarith, by linarith⟩
      rw [bnnmycCutoffDeriv_of_mem_Icc hs, abs_le]
      have hsq : 0 ≤ (2 * s - 3) ^ 2 := sq_nonneg _
      constructor <;> nlinarith [hs.1, hs.2]

private lemma bnnmycCutoff_eq_poly_of_mem_Icc {s : ℝ} (hs : s ∈ Icc 1 2) :
    bnnmycCutoff s = 1 - 3 * (s - 1) ^ 2 + 2 * (s - 1) ^ 3 := by
  rw [bnnmycCutoff_def]
  split_ifs with h1 h2
  · obtain rfl := le_antisymm h1 hs.1; norm_num
  · obtain rfl := le_antisymm hs.2 h2; norm_num
  · rfl

/-- The cubic cutoff `bnnmycCutoff` is everywhere nonnegative. -/
theorem bnnmycCutoff_nonneg (s : ℝ) : 0 ≤ bnnmycCutoff s := by
  by_cases h1 : s ≤ 1
  · rw [bnnmycCutoff_of_le_one h1]; norm_num
  · by_cases h2 : 2 ≤ s
    · rw [bnnmycCutoff_of_two_le h2]
    · have hs : s ∈ Icc 1 2 := ⟨by linarith, by linarith⟩
      rw [bnnmycCutoff_eq_poly_of_mem_Icc hs]
      have hlo : 0 ≤ (2 - s) ^ 2 * (2 * s - 1) :=
        mul_nonneg (sq_nonneg _) (by linarith [hs.1])
      linarith

/-- The cubic cutoff `bnnmycCutoff` is bounded above by `1`. -/
theorem bnnmycCutoff_le_one (s : ℝ) : bnnmycCutoff s ≤ 1 := by
  by_cases h1 : s ≤ 1
  · rw [bnnmycCutoff_of_le_one h1]
  · by_cases h2 : 2 ≤ s
    · rw [bnnmycCutoff_of_two_le h2]; norm_num
    · have hs : s ∈ Icc 1 2 := ⟨by linarith, by linarith⟩
      rw [bnnmycCutoff_eq_poly_of_mem_Icc hs]
      have hhi : 0 ≤ (s - 1) ^ 2 * (5 - 2 * s) :=
        mul_nonneg (sq_nonneg _) (by linarith [hs.2])
      linarith

private lemma hasDerivAt_bnnmycCutoff_poly (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - 3 * (u - 1) ^ 2 + 2 * (u - 1) ^ 3)
      (-6 * (s - 1) * (2 - s)) s := by
  have hd : HasDerivAt (fun u : ℝ ↦ u - 1) 1 s := (hasDerivAt_id' s).sub_const 1
  refine (((hasDerivAt_const s (1 : ℝ)).sub ((hd.pow 2).const_mul 3)).add
    ((hd.pow 3).const_mul 2)).congr_deriv ?_
  ring

/-- `bnnmycCutoff` is differentiable everywhere with derivative `bnnmycCutoffDeriv`. -/
theorem hasDerivAt_bnnmycCutoff (s : ℝ) :
    HasDerivAt bnnmycCutoff (bnnmycCutoffDeriv s) s := by
  rcases lt_trichotomy s 1 with hs1 | rfl | hs1
  · rw [bnnmycCutoffDeriv_of_le_one hs1.le]
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs1] with u hu
    exact bnnmycCutoff_of_le_one hu.le
  · rw [bnnmycCutoffDeriv_of_le_one le_rfl]
    have hL : HasDerivWithinAt bnnmycCutoff 0 (Iic 1) 1 :=
      (hasDerivWithinAt_const 1 (Iic 1) (1 : ℝ)).congr
        (fun u hu ↦ bnnmycCutoff_of_le_one hu) (bnnmycCutoff_of_le_one le_rfl)
    have hR_Icc : HasDerivWithinAt bnnmycCutoff 0 (Icc 1 2) 1 := by
      have hp : HasDerivWithinAt (fun u : ℝ ↦ 1 - 3 * (u - 1) ^ 2 + 2 * (u - 1) ^ 3)
          0 (Icc 1 2) 1 := by
        simpa using (hasDerivAt_bnnmycCutoff_poly 1).hasDerivWithinAt
      exact hp.congr (fun u hu ↦ bnnmycCutoff_eq_poly_of_mem_Icc hu)
        (bnnmycCutoff_eq_poly_of_mem_Icc ⟨le_rfl, by norm_num⟩)
    have hmem : Icc (1 : ℝ) 2 ∈ 𝓝[Ici 1] 1 := by
      rw [← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num)))
    have hU := hL.union (hR_Icc.mono_of_mem_nhdsWithin hmem)
    rw [Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · rcases lt_trichotomy s 2 with hs2 | rfl | hs2
    · rw [bnnmycCutoffDeriv_of_mem_Icc ⟨hs1.le, hs2.le⟩]
      refine (hasDerivAt_bnnmycCutoff_poly s).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs1 hs2] with u hu
      exact bnnmycCutoff_eq_poly_of_mem_Icc ⟨hu.1.le, hu.2.le⟩
    · rw [bnnmycCutoffDeriv_of_two_le le_rfl]
      have hL_Icc : HasDerivWithinAt bnnmycCutoff 0 (Icc 1 2) 2 := by
        have hp : HasDerivWithinAt (fun u : ℝ ↦ 1 - 3 * (u - 1) ^ 2 + 2 * (u - 1) ^ 3)
            0 (Icc 1 2) 2 := by
          simpa using (hasDerivAt_bnnmycCutoff_poly 2).hasDerivWithinAt
        exact hp.congr (fun u hu ↦ bnnmycCutoff_eq_poly_of_mem_Icc hu)
          (bnnmycCutoff_eq_poly_of_mem_Icc ⟨by norm_num, le_rfl⟩)
      have hmem : Icc (1 : ℝ) 2 ∈ 𝓝[Iic 2] 2 := by
        rw [← Ici_inter_Iic]
        exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num))) self_mem_nhdsWithin
      have hR : HasDerivWithinAt bnnmycCutoff 0 (Ici 2) 2 :=
        (hasDerivWithinAt_const 2 (Ici 2) (0 : ℝ)).congr
          (fun u hu ↦ bnnmycCutoff_of_two_le hu) (bnnmycCutoff_of_two_le le_rfl)
      have hU := (hL_Icc.mono_of_mem_nhdsWithin hmem).union hR
      rw [Iic_union_Ici] at hU
      exact hasDerivWithinAt_univ.mp hU
    · rw [bnnmycCutoffDeriv_of_two_le hs2.le]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs2] with u hu
      exact bnnmycCutoff_of_two_le hu.le

/-- The cubic cutoff `bnnmycCutoff` is continuous on `ℝ`. -/
theorem continuous_bnnmycCutoff : Continuous bnnmycCutoff :=
  Differentiable.continuous fun s ↦ (hasDerivAt_bnnmycCutoff s).differentiableAt

private lemma norm_linEvol_le_exp_of_norm_le {n : ℕ} {A : ℝ → Op n} {M s t : ℝ}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hM : 0 ≤ M) (hs : 0 ≤ s) (hst : s ≤ t)
    (hbnd : ∀ τ ∈ Icc s t, ‖A τ‖ ≤ M) :
    ‖linEvol A t s‖ ≤ Real.exp (M * (t - s)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun v ↦ ?_
  let u : ℝ → ℝ := fun r ↦ ‖linEvol A r s v‖
  have hu_cont : ContinuousOn u (Icc s t) :=
    continuous_norm.comp_continuousOn <|
      (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn <|
        (continuousOn_linEvol hA).comp (continuousOn_id.prodMk continuousOn_const)
          fun r hr ↦ ⟨hs.trans hr.1, hs⟩
  have hle : ∀ r ∈ Icc s t, u r ≤ ‖v‖ + ∫ τ in s..r, M * u τ := fun r hr ↦ by
    have heq := linEvol_eq_add_integral hA (hs.trans hr.1) hs v
    dsimp only [u]; rw [heq]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ ‖v‖)
    have hint_dom : IntervalIntegrable (fun τ ↦ M * u τ) volume s r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hu_cont.mono (Icc_subset_Icc_right hr.2)).integrableOn_Icc.const_mul M)
    refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hint_dom
    exact Filter.Eventually.of_forall fun τ hτ ↦
      ((A τ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hbnd τ ⟨hτ.1.le, hτ.2.trans hr.2⟩) (norm_nonneg _))
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Filter.Eventually.of_forall fun _ ↦ hM) hle t ⟨hst, le_rfl⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) M] at hgron
  simpa only [u, mul_comm ‖v‖] using hgron

private lemma linEvol_eq_exp_neg_of_eq_neg_id {n : ℕ} {A : ℝ → Op n} {T s t : ℝ}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hT : 0 ≤ T) (hs : T ≤ s) (hst : s ≤ t)
    (heq_id : ∀ τ ≥ T, A τ = (-1 : ℝ) • ContinuousLinearMap.id ℝ (Euc n)) :
    linEvol A t s = Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ (Euc n) := by
  ext1 v
  have hs0 : 0 ≤ s := hT.trans hs
  let z₁ : ℝ → Euc n := fun r ↦ linEvol A r s v
  let z₂ : ℝ → Euc n := fun r ↦ Real.exp (-(r - s)) • v
  have hz₁_cont : ContinuousOn z₁ (Icc s t) :=
    (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn <|
      (continuousOn_linEvol hA).comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr ↦ ⟨hs0.trans hr.1, hs0⟩
  have hz₂_cont : Continuous z₂ :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).smul continuous_const
  let B : ℝ → Op n := fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ (Euc n)
  have hcara : ODE.IsCaratheodoryLipschitzOn (fun τ (w : Euc n) ↦ B τ w) s t
      (fun τ ↦ ‖B τ‖) := by
    have hInt : IntegrableOn B (Icc s t) := integrableOn_const (hs := measure_Icc_lt_top.ne)
    simpa only [add_zero] using
      ODE.isCaratheodoryLipschitzOn_linear hst hInt.aestronglyMeasurable hInt.norm
        integrableOn_zero
  have hz₁_sol : ∀ r ∈ Icc s t, z₁ r = z₁ s + ∫ τ in s..r, B τ (z₁ τ) := fun r hr ↦ by
    dsimp only [z₁]; rw [linEvol_self A hs0, ContinuousLinearMap.id_apply]
    rw [linEvol_eq_add_integral hA (hs0.trans hr.1) hs0 v]
    congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr.1] at hτ; rw [heq_id τ (hs.trans hτ.1)]
  have hz₂_sol : ∀ r ∈ Icc s t, z₂ r = z₂ s + ∫ τ in s..r, B τ (z₂ τ) := fun r _ ↦ by
    have hd : ∀ u : ℝ, HasDerivAt z₂ (B u (z₂ u)) u := fun u ↦ by
      refine ((((hasDerivAt_id' u).sub_const s).neg).exp.smul_const v).congr_deriv ?_
      simp only [Pi.neg_apply]; change _ = (-1 : ℝ) • z₂ u
      dsimp only [z₂]; rw [smul_smul]; congr 1; ring
    have hint : IntervalIntegrable (fun τ ↦ B τ (z₂ τ)) volume s r :=
      (hz₂_cont.const_smul (-1 : ℝ)).intervalIntegrable s r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u) hint]; abel
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral hcara hz₁_cont hz₂_cont.continuousOn
    (hcara.integrableOn_comp hz₂_cont.continuousOn) hz₁_sol hz₂_sol t ⟨hst, le_rfl⟩
  have hinit : z₁ s = z₂ s := by simp [z₁, z₂, linEvol_self A hs0]
  simp only [hinit, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
    zero_mul] at hbnd
  simpa only [z₁, z₂, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply] using sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)

/-- If a locally integrable linear system `A` on `[0, ∞)` is uniformly bounded on `[0, T]` and
agrees with `-id` on `[T, ∞)`, then its nonuniform exponential dichotomy spectrum is strictly
negative. -/
theorem nonuniformSpectrum_subset_Iio_zero_of_eq_neg_id_tail {n : ℕ} {A : ℝ → Op n}
    {T M : ℝ} (hA : LocallyIntegrableOn A (Ici 0) volume) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hbnd : ∀ τ ∈ Icc 0 T, ‖A τ‖ ≤ M)
    (htail : ∀ τ ≥ T, A τ = (-1 : ℝ) • ContinuousLinearMap.id ℝ (Euc n)) :
    nonuniformSpectrum A ⊆ Iio 0 := by
  refine nonuniformSpectrum_subset_Iio_zero_of_isNUES hA ?_
  rw [isNUES_iff]
  refine ⟨Real.exp ((M + 1) * T), 1, 0, isNUESOnWith_iff.mpr
    ⟨Subset.rfl, Real.one_le_exp (by positivity), zero_lt_one, le_rfl, zero_lt_one,
      fun t _ s hs hst ↦ ?_⟩⟩
  rw [zero_mul, add_zero, neg_one_mul]
  by_cases hsT : T ≤ s
  · rw [linEvol_eq_exp_neg_of_eq_neg_id hA hT hsT hst htail, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc Real.exp (-(t - s)) * ‖ContinuousLinearMap.id ℝ (Euc n)‖
      _ ≤ Real.exp (-(t - s)) * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_nonneg _)
      _ ≤ Real.exp ((M + 1) * T) * Real.exp (-(t - s)) := by
          rw [mul_one]
          exact le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp (by positivity))
  · by_cases htT : t ≤ T
    · calc ‖linEvol A t s‖
        _ ≤ Real.exp (M * (t - s)) :=
            norm_linEvol_le_exp_of_norm_le hA hM hs hst
              fun τ hτ ↦ hbnd τ ⟨hs.trans hτ.1, hτ.2.trans htT⟩
        _ ≤ Real.exp ((M + 1) * T + -(t - s)) :=
            Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hs])
        _ = Real.exp ((M + 1) * T) * Real.exp (-(t - s)) := Real.exp_add _ _
    · have hsT_le : s ≤ T := le_of_not_ge hsT
      have htT_ge : T ≤ t := le_of_not_ge htT
      rw [← linEvol_comp hA (hs.trans hst) hT hs]
      have h1 : ‖linEvol A t T‖ ≤ Real.exp (-(t - T)) := by
        rw [linEvol_eq_exp_neg_of_eq_neg_id hA hT le_rfl htT_ge htail, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
          (Real.exp_nonneg _)).trans_eq (mul_one _)
      have h2 : ‖linEvol A T s‖ ≤ Real.exp (M * (T - s)) :=
        norm_linEvol_le_exp_of_norm_le hA hM hs hsT_le
          fun τ hτ ↦ hbnd τ ⟨hs.trans hτ.1, hτ.2⟩
      calc ‖(linEvol A t T).comp (linEvol A T s)‖
        _ ≤ ‖linEvol A t T‖ * ‖linEvol A T s‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Real.exp (-(t - T)) * Real.exp (M * (T - s)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (-(t - T) + M * (T - s)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((M + 1) * T + -(t - s)) :=
            Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hs])
        _ = Real.exp ((M + 1) * T) * Real.exp (-(t - s)) := Real.exp_add _ _

end SharedHelpers

/-! ### 1. Dimension-General Runaway Counterexample (`n > 0`) -/

section DimensionGeneralRunaway

/-- Dimension-`n` (`0 < n`) smooth nonautonomous runaway vector field equal to
`(1 - 2 * bnnmycCutoff (exp (-t) * x 0)) * x 0` on coordinate `0` and `-x i` on all `i ≠ 0`. -/
noncomputable def bnnmycRunawayFieldN (n : ℕ) (hn : 0 < n) (t : ℝ) (x : Euc n) :
    Euc n :=
  -x + (2 * (1 - bnnmycCutoff (Real.exp (-t) * x ⟨0, hn⟩)) * x ⟨0, hn⟩) •
    EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)

/-- Definitional unfolding of `bnnmycRunawayFieldN`. -/
theorem bnnmycRunawayFieldN_def (n : ℕ) (hn : 0 < n) (t : ℝ) (x : Euc n) :
    bnnmycRunawayFieldN n hn t x =
      -x + (2 * (1 - bnnmycCutoff (Real.exp (-t) * x ⟨0, hn⟩)) * x ⟨0, hn⟩) •
        EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) := by
  unfold bnnmycRunawayFieldN; rfl

/-- Coordinate `0` value of `bnnmycRunawayFieldN`. -/
@[simp, grind =] theorem bnnmycRunawayFieldN_apply_zero (n : ℕ) (hn : 0 < n) (t : ℝ) (x : Euc n) :
    bnnmycRunawayFieldN n hn t x ⟨0, hn⟩ =
      (1 - 2 * bnnmycCutoff (Real.exp (-t) * x ⟨0, hn⟩)) * x ⟨0, hn⟩ := by
  simp only [bnnmycRunawayFieldN, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    euc_single_self, smul_eq_mul, mul_one]
  ring

/-- Off-axis coordinate `i ≠ ⟨0, hn⟩` value of `bnnmycRunawayFieldN`. -/
@[simp, grind =] theorem bnnmycRunawayFieldN_apply_ne (n : ℕ) (hn : 0 < n) (t : ℝ) (x : Euc n)
    {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    bnnmycRunawayFieldN n hn t x i = -x i := by
  simp only [bnnmycRunawayFieldN, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    euc_single_ne hi, smul_eq_mul, mul_zero, add_zero]

private noncomputable def runawayJacScalarN (s : ℝ) : ℝ :=
  1 - 2 * bnnmycCutoff s - 2 * s * bnnmycCutoffDeriv s

private lemma continuous_runawayJacScalarN : Continuous runawayJacScalarN :=
  (continuous_const.sub (continuous_const.mul continuous_bnnmycCutoff)).sub
    ((continuous_const.mul continuous_id).mul continuous_bnnmycCutoffDeriv)

private lemma runawayJacScalarN_of_le_one {s : ℝ} (hs : s ≤ 1) : runawayJacScalarN s = -1 := by
  simp only [runawayJacScalarN, bnnmycCutoff_of_le_one hs, bnnmycCutoffDeriv_of_le_one hs]
  norm_num

private lemma abs_runawayJacScalarN_le (s : ℝ) : |runawayJacScalarN s| ≤ 7 := by
  by_cases h1 : s ≤ 1
  · rw [runawayJacScalarN_of_le_one h1]; norm_num
  · by_cases h2 : 2 ≤ s
    · simp only [runawayJacScalarN, bnnmycCutoff_of_two_le h2, bnnmycCutoffDeriv_of_two_le h2]
      norm_num
    · have hc0 : 0 ≤ bnnmycCutoff s := bnnmycCutoff_nonneg s
      have hc1 : bnnmycCutoff s ≤ 1 := bnnmycCutoff_le_one s
      have hcd : |bnnmycCutoffDeriv s| ≤ 3 / 2 := abs_bnnmycCutoffDeriv_le s
      have h1_abs : |1 - 2 * bnnmycCutoff s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hs_abs : |s| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2_abs : |2 * s * bnnmycCutoffDeriv s| ≤ 6 := by
        calc |2 * s * bnnmycCutoffDeriv s|
          _ = 2 * |s| * |bnnmycCutoffDeriv s| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * 2 * (3 / 2) := by gcongr
          _ = 6 := by norm_num
      calc |runawayJacScalarN s|
        _ = |(1 - 2 * bnnmycCutoff s) - 2 * s * bnnmycCutoffDeriv s| := rfl
        _ ≤ |1 - 2 * bnnmycCutoff s| + |2 * s * bnnmycCutoffDeriv s| := abs_sub _ _
        _ ≤ 1 + 6 := add_le_add h1_abs h2_abs
        _ = 7 := by norm_num

private noncomputable def runawayJacN (n : ℕ) (hn : 0 < n) (t : ℝ) (x : Euc n) : Op n :=
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Euc n := EuclideanSpace.single i₀ (1 : ℝ)
  let c₀ : Euc n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i₀
  (-ContinuousLinearMap.id ℝ (Euc n)) +
    ((runawayJacScalarN (Real.exp (-t) * x i₀) + 1) • c₀).smulRight e₀

private lemma hasFDerivAt_bnnmycRunawayFieldN {n : ℕ} (hn : 0 < n) (t : ℝ) (x : Euc n) :
    HasFDerivAt (bnnmycRunawayFieldN n hn t) (runawayJacN n hn t x) x := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Euc n := EuclideanSpace.single i₀ (1 : ℝ)
  let c₀ : Euc n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i₀
  let s : ℝ := Real.exp (-t) * x i₀
  have hlin : HasFDerivAt (fun y : Euc n ↦ Real.exp (-t) * y i₀) (Real.exp (-t) • c₀) x :=
    c₀.hasFDerivAt.const_mul (Real.exp (-t))
  have hcut : HasFDerivAt (fun y : Euc n ↦ bnnmycCutoff (Real.exp (-t) * y i₀))
      ((bnnmycCutoffDeriv s * Real.exp (-t)) • c₀) x := by
    refine ((hasDerivAt_bnnmycCutoff s).hasFDerivAt.comp x hlin).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hfac : HasFDerivAt (fun y : Euc n ↦ 2 * (1 - bnnmycCutoff (Real.exp (-t) * y i₀)))
      ((-2 * bnnmycCutoffDeriv s * Real.exp (-t)) • c₀) x := by
    refine (((hasFDerivAt_const (1 : ℝ) x).sub hcut).const_mul 2).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hprod : HasFDerivAt (fun y : Euc n ↦ 2 * (1 - bnnmycCutoff (Real.exp (-t) * y i₀)) * y i₀)
      ((runawayJacScalarN s + 1) • c₀) x := by
    refine (hfac.mul c₀.hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, c₀]
    dsimp only [runawayJacScalarN, s]
    change (2 * (1 - bnnmycCutoff (Real.exp (-t) * x.ofLp i₀))) * v.ofLp i₀ +
        x.ofLp i₀ * ((-2 * bnnmycCutoffDeriv (Real.exp (-t) * x.ofLp i₀) *
          Real.exp (-t)) * v.ofLp i₀) =
      (1 - 2 * bnnmycCutoff (Real.exp (-t) * x.ofLp i₀) -
        2 * (Real.exp (-t) * x.ofLp i₀) * bnnmycCutoffDeriv (Real.exp (-t) * x.ofLp i₀) + 1) *
      v.ofLp i₀
    ring
  exact (hasFDerivAt_id x).neg.add (hprod.smul_const e₀)

private lemma fderiv_bnnmycRunawayFieldN {n : ℕ} (hn : 0 < n) (t : ℝ) (x : Euc n) :
    fderiv ℝ (bnnmycRunawayFieldN n hn t) x = runawayJacN n hn t x :=
  (hasFDerivAt_bnnmycRunawayFieldN hn t x).fderiv

private lemma norm_runawayJacN_le {n : ℕ} (hn : 0 < n) (t : ℝ) (x : Euc n) :
    ‖runawayJacN n hn t x‖ ≤ 9 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Euc n := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := norm_euc_single i₀
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hr : |runawayJacScalarN (Real.exp (-t) * x i₀) + 1| ≤ 8 := by
    have h1 := abs_add_le (runawayJacScalarN (Real.exp (-t) * x i₀)) (1 : ℝ)
    rw [abs_one] at h1
    linarith [abs_runawayJacScalarN_le (Real.exp (-t) * x i₀)]
  have hsm : ‖((runawayJacScalarN (Real.exp (-t) * x i₀) + 1) * v i₀) • e₀‖ ≤ 8 * ‖v‖ := by
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul]
    calc |runawayJacScalarN (Real.exp (-t) * x i₀) + 1| * |v i₀|
      _ ≤ 8 * ‖v‖ := mul_le_mul hr (abs_apply_le_norm v i₀) (abs_nonneg _) (by norm_num)
  calc ‖runawayJacN n hn t x v‖
    _ = ‖-v + ((runawayJacScalarN (Real.exp (-t) * x i₀) + 1) * v i₀) • e₀‖ := by
        simp [runawayJacN, i₀, e₀, smul_eq_mul]
    _ ≤ ‖-v‖ + ‖((runawayJacScalarN (Real.exp (-t) * x i₀) + 1) * v i₀) • e₀‖ := norm_add_le _ _
    _ ≤ ‖v‖ + 8 * ‖v‖ := by rw [norm_neg]; exact add_le_add_right hsm ‖v‖
    _ = 9 * ‖v‖ := by ring

private lemma continuous_uncurry_bnnmycRunawayFieldN {n : ℕ} (hn : 0 < n) :
    Continuous (uncurry (bnnmycRunawayFieldN n hn)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let c₀ : Euc n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i₀
  have hp : Continuous fun p : ℝ × Euc n ↦ Real.exp (-p.1) * p.2 i₀ :=
    (Real.continuous_exp.comp continuous_fst.neg).mul (c₀.continuous.comp continuous_snd)
  have hcoord : Continuous fun p : ℝ × Euc n ↦ p.2 i₀ := c₀.continuous.comp continuous_snd
  have hscal : Continuous fun p : ℝ × Euc n ↦
      2 * (1 - bnnmycCutoff (Real.exp (-p.1) * p.2 i₀)) * p.2 i₀ :=
    (continuous_const.mul (continuous_const.sub (continuous_bnnmycCutoff.comp hp))).mul hcoord
  exact continuous_snd.neg.add (hscal.smul continuous_const)

/-- `bnnmycRunawayFieldN n hn` satisfies `(G1)` for every `n > 0` via uniform `9`-Lipschitz
spatial regularity. -/
theorem satisfiesG1_bnnmycRunawayFieldN {n : ℕ} (hn : 0 < n) :
    SatisfiesG1 (bnnmycRunawayFieldN n hn) := by
  rw [satisfiesG1_iff]
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Euc n := EuclideanSpace.single i₀ (1 : ℝ)
  let c₀ : Euc n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i₀
  have hlip : ∀ τ : ℝ, ∀ x y : Euc n,
      ‖bnnmycRunawayFieldN n hn τ x - bnnmycRunawayFieldN n hn τ y‖ ≤ 9 * ‖x - y‖ :=
    fun τ x y ↦
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hasFDerivAt_bnnmycRunawayFieldN hn τ z).differentiableAt)
        (fun z _ ↦ by rw [fderiv_bnnmycRunawayFieldN]; exact norm_runawayJacN_le hn τ z)
        convex_univ trivial trivial
  have hcont_jac : Continuous fun p : ℝ × Euc n ↦ runawayJacN n hn p.1 p.2 := by
    have hp : Continuous fun p : ℝ × Euc n ↦ Real.exp (-p.1) * p.2 i₀ :=
      (Real.continuous_exp.comp continuous_fst.neg).mul (c₀.continuous.comp continuous_snd)
    have hsr : Continuous fun f : Euc n →L[ℝ] ℝ ↦ f.smulRight e₀ :=
      ((ContinuousLinearMap.smulRightL ℝ (Euc n) (Euc n)).flip e₀).continuous
    exact continuous_const.add
      (hsr.comp (((continuous_runawayJacScalarN.comp hp).add continuous_const).smul
        continuous_const))
  refine ⟨(continuous_uncurry_bnnmycRunawayFieldN hn).continuousOn, fun t _ ↦ ?_,
    hcont_jac.continuousOn.congr fun p _ ↦ fderiv_bnnmycRunawayFieldN hn p.1 p.2,
    fun t₀ _ x₀ ↦ ⟨ODE.nonautFlowGlobal (bnnmycRunawayFieldN n hn) t₀ x₀,
      isForwardSol_iff.mpr ⟨ODE.nonautFlowGlobal_init _ t₀ x₀, fun t _ ↦
        (ODE.hasDerivAt_nonautFlowGlobal (continuous_uncurry_bnnmycRunawayFieldN hn) hlip
          t₀ x₀ t).hasDerivWithinAt⟩⟩⟩
  exact contDiff_one_iff_hasFDerivAt.mpr
    ⟨_, hcont_jac.comp (continuous_const.prodMk continuous_id),
      hasFDerivAt_bnnmycRunawayFieldN hn t⟩

/-- `bnnmycRunawayFieldN n hn` satisfies `(G2)`. -/
theorem satisfiesG2_bnnmycRunawayFieldN {n : ℕ} (hn : 0 < n) :
    SatisfiesG2 (bnnmycRunawayFieldN n hn) :=
  satisfiesG2_iff.mpr fun _ _ ↦ by simp [bnnmycRunawayFieldN]

/-- `bnnmycRunawayFieldN n hn` satisfies `(G3*)`: along any bounded piecewise continuous curve
`ω`, `fderiv` equals `-id` for `t ≥ log (max 1 (B + 1))`. -/
theorem satisfiesG3Star_bnnmycRunawayFieldN {n : ℕ} (hn : 0 < n) :
    SatisfiesG3Star (bnnmycRunawayFieldN n hn) := by
  rw [satisfiesG3Star_iff]
  intro ω hω
  let A : ℝ → Op n := fun t ↦ fderiv ℝ (bnnmycRunawayFieldN n hn t) (ω t)
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume :=
    (satisfiesG1_bnnmycRunawayFieldN hn).locallyIntegrableOn_fderiv_comp
      hω.isPiecewiseContinuousOnIci
  obtain ⟨_, B, hB⟩ := isBoundedPiecewiseContinuous_iff.mp hω
  let B' : ℝ := max 1 (max B 0 + 1)
  have hB'1 : 1 ≤ B' := le_max_left _ _
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one hB'1
  let T : ℝ := Real.log B'
  have hT0 : 0 ≤ T := Real.log_nonneg hB'1
  refine nonuniformSpectrum_subset_Iio_zero_of_eq_neg_id_tail hA_loc hT0
    (by norm_num : (0 : ℝ) ≤ 9)
    (fun τ _ ↦ by
      change ‖fderiv ℝ (bnnmycRunawayFieldN n hn τ) (ω τ)‖ ≤ 9
      rw [fderiv_bnnmycRunawayFieldN]; exact norm_runawayJacN_le hn τ _)
    fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := hT0.trans hτ
  have hexp_le : B' ≤ Real.exp τ := by
    rw [← Real.exp_log hB'_pos]; exact Real.exp_le_exp.mpr hτ
  have hω_le : ω τ ⟨0, hn⟩ ≤ B' := by
    calc ω τ ⟨0, hn⟩
      _ ≤ |ω τ ⟨0, hn⟩| := le_abs_self _
      _ ≤ ‖ω τ‖ := abs_apply_le_norm (ω τ) ⟨0, hn⟩
      _ ≤ B := hB τ hτ0
      _ ≤ B' := (le_max_left B 0).trans ((by linarith : max B 0 ≤ max B 0 + 1).trans
          (le_max_right _ _))
  have hs_le : Real.exp (-τ) * ω τ ⟨0, hn⟩ ≤ 1 := by
    calc Real.exp (-τ) * ω τ ⟨0, hn⟩
      _ ≤ Real.exp (-τ) * B' := mul_le_mul_of_nonneg_left hω_le (Real.exp_nonneg _)
      _ ≤ Real.exp (-τ) * Real.exp τ := mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  change fderiv ℝ (bnnmycRunawayFieldN n hn τ) (ω τ) = _
  rw [fderiv_bnnmycRunawayFieldN]
  dsimp only [runawayJacN]
  rw [runawayJacScalarN_of_le_one hs_le]
  ext v i; simp

/-- `bnnmycRunawayFieldN n hn` is not globally nonuniformly asymptotically stable: the explicit
forward trajectory `t ↦ (3 eᵗ) • single ⟨0, hn⟩ 1` diverges to `+∞`. -/
theorem not_isGNUAS_bnnmycRunawayFieldN {n : ℕ} (hn : 0 < n) :
    ¬ IsGNUAS (bnnmycRunawayFieldN n hn) := by
  intro hgnuas
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Euc n := EuclideanSpace.single i₀ (1 : ℝ)
  let x : ℝ → Euc n := fun t ↦ (3 * Real.exp t) • e₀
  have hsol : IsForwardSol (bnnmycRunawayFieldN n hn) 0 ((3 : ℝ) • e₀) x := by
    rw [isForwardSol_iff]
    refine ⟨by simp [x], fun t _ ↦ ?_⟩
    have hx0 : x t i₀ = 3 * Real.exp t := by simp [x, e₀, i₀]
    have hs_ge : 2 ≤ Real.exp (-t) * x t i₀ := by
      rw [hx0,
        show Real.exp (-t) * (3 * Real.exp t) = 3 * (Real.exp (-t) * Real.exp t) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      norm_num
    have hfield : bnnmycRunawayFieldN n hn t (x t) = x t := by
      ext i
      by_cases hi : i = i₀
      · subst hi
        rw [bnnmycRunawayFieldN_apply_zero, bnnmycCutoff_of_two_le hs_ge]
        simp [x, e₀, i₀]
      · rw [bnnmycRunawayFieldN_apply_ne n hn t (x t) hi]
        simp [x, e₀, i₀, hi]
    rw [hfield]
    exact (((Real.hasDerivAt_exp t).const_mul 3).smul_const e₀).hasDerivWithinAt
  have htend := tendsto_iff_norm_sub_tendsto_zero.mp
    ((isGNUAS_iff.mp hgnuas).2 0 le_rfl ((3 : ℝ) • e₀) x hsol)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let t := max N 0
  have hlt := hN t (le_max_left N 0)
  rw [sub_zero, Real.dist_eq, sub_zero, abs_norm] at hlt
  have hnorm : 3 ≤ ‖x t‖ := by
    have hx0 : x t i₀ = 3 * Real.exp t := by simp [x, e₀, i₀]
    have hexp : 1 ≤ Real.exp t := Real.one_le_exp (le_max_right N 0)
    have hle : |x t i₀| ≤ ‖x t‖ := abs_apply_le_norm (x t) i₀
    rw [hx0, abs_of_nonneg (by positivity)] at hle
    linarith
  linarith

/-- For every positive dimension `n > 0`, the unrestricted `BoundedNNMYConjectureFor n` predicate
is false, witnessed by `bnnmycRunawayFieldN n hn`. -/
theorem not_boundedNNMYConjectureFor_of_pos {n : ℕ} (hn : 0 < n) :
    ¬ BoundedNNMYConjectureFor n := fun h ↦
  not_isGNUAS_bnnmycRunawayFieldN hn
    (boundedNNMYConjectureFor_iff.mp h (bnnmycRunawayFieldN n hn)
      (satisfiesG1_bnnmycRunawayFieldN hn) (satisfiesG2_bnnmycRunawayFieldN hn)
      (satisfiesG3Star_bnnmycRunawayFieldN hn))

/-- `bnnmycRunawayFieldN n hn` is not partially injective: for every `t ∈ ℝ`, the distinct points
`(-2 * eᵗ) • single ⟨0, hn⟩ 1` and `(2 * eᵗ) • single ⟨0, hn⟩ 1` both map to
`(2 * eᵗ) • single ⟨0, hn⟩ 1`. -/
theorem not_isPartiallyInjective_bnnmycRunawayFieldN {n : ℕ} (hn : 0 < n) :
    ¬ IsPartiallyInjective (bnnmycRunawayFieldN n hn) := by
  rw [isPartiallyInjective_iff]
  intro h
  obtain ⟨t, _, hinj⟩ := h 0 le_rfl
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Euc n := EuclideanSpace.single i₀ (1 : ℝ)
  let x : Euc n := (-2 * Real.exp t) • e₀
  let y : Euc n := (2 * Real.exp t) • e₀
  have hx0 : x i₀ = -2 * Real.exp t := by simp [x, e₀, i₀]
  have hy0 : y i₀ = 2 * Real.exp t := by simp [y, e₀, i₀]
  have hxs : Real.exp (-t) * x i₀ ≤ 1 := by
    rw [hx0,
      show Real.exp (-t) * (-2 * Real.exp t) = -2 * (Real.exp (-t) * Real.exp t) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    norm_num
  have hys : 2 ≤ Real.exp (-t) * y i₀ := by
    rw [hy0,
      show Real.exp (-t) * (2 * Real.exp t) = 2 * (Real.exp (-t) * Real.exp t) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    norm_num
  have hfx : bnnmycRunawayFieldN n hn t x = (2 * Real.exp t) • e₀ := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      rw [bnnmycRunawayFieldN_apply_zero, bnnmycCutoff_of_le_one hxs]
      simp only [x, e₀, i₀, PiLp.smul_apply, euc_single_self, smul_eq_mul, mul_one]
      ring
    · rw [bnnmycRunawayFieldN_apply_ne n hn t x hi]
      simp [x, e₀, i₀, hi]
  have hfy : bnnmycRunawayFieldN n hn t y = (2 * Real.exp t) • e₀ := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      rw [bnnmycRunawayFieldN_apply_zero, bnnmycCutoff_of_two_le hys]
      simp [y, e₀, i₀]
    · rw [bnnmycRunawayFieldN_apply_ne n hn t y hi]
      simp [y, e₀, i₀, hi]
  have h0 : x i₀ = y i₀ := congrArg (fun v : Euc n ↦ v i₀) (hinj x y (hfx.trans hfy.symm))
  rw [hx0, hy0] at h0
  linarith [Real.exp_pos t]

/-- For every positive dimension `n > 0`, the unrestricted `NonautonomousWeakMYConjectureFor n`
predicate is false, witnessed by `bnnmycRunawayFieldN n hn`. -/
theorem not_nonautonomousWeakMYConjectureFor_of_pos {n : ℕ} (hn : 0 < n) :
    ¬ NonautonomousWeakMYConjectureFor n := fun h ↦
  not_isPartiallyInjective_bnnmycRunawayFieldN hn
    (nonautonomousWeakMYConjectureFor_iff.mp h (bnnmycRunawayFieldN n hn)
      (satisfiesG1_bnnmycRunawayFieldN hn) (satisfiesG3Star_bnnmycRunawayFieldN hn))

end DimensionGeneralRunaway

end Papers.arxiv_2108_06416
