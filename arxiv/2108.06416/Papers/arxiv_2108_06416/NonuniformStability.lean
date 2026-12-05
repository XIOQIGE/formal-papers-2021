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
public import Papers.arxiv_2108_06416.KarafyllisStability

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonuniform Exponential Dichotomy and Stability (`arXiv:2108.06416v8` §2.2)

Formalization of Section 2.2 of `arXiv:2108.06416v8` (`main.tex:331–464`):

1. **Invariant projectors (Remark 2(i))**:
   time-invariance of `finrank (ker (P t))` and `finrank (range (P t))` along a nonuniform
   exponential dichotomy on `J`.
2. **Roughness of nonuniform exponential stability (`\label{robustezresultado}`, Proposition 2)**:
   quantitative Barreira–Valls estimate `norm_linEvol_add_le_of_isNUESOnWith` for `δ < α / K`,
   preservation of `IsNUESOnWith` for `δ < (α - ε) / K`, non-degenerate joint-hypothesis witness
   `isNUESOnWith_add_of_lt_witness`, and `prop2_side_condition_counterexample`.
3. **Half-line dichotomy extension (`\label{extension}`, Lemma 1)**, **linear NUES → GNUAS
   (`\label{implicanciaglobal}`, Lemma 2)** in both Carathéodory (`LocallyIntegrableOn`) and
   classical (`ContinuousOn`) formulations, **discontinuous NUES non-vacuity witness**, and
   **Remark 3 (`ε = 0` uniform equivalence)**.

## Main declarations

* `Papers.«arxiv-2108.06416».finrank_ker_eq_of_hasNUEDOn`,
  `Papers.«arxiv-2108.06416».finrank_range_eq_of_hasNUEDOn`.
* `Papers.«arxiv-2108.06416».norm_linEvol_add_le_of_isNUESOnWith`,
  `Papers.«arxiv-2108.06416».isNUESOnWith_add_of_lt`,
  `Papers.«arxiv-2108.06416».isNUESOn_add_of_lt`,
  `Papers.«arxiv-2108.06416».prop2_side_condition_counterexample`,
  `Papers.«arxiv-2108.06416».isNUESOnWith_add_of_lt_witness`.
* `Papers.«arxiv-2108.06416».extendProjector`,
  `Papers.«arxiv-2108.06416».hasNUED_extendProjector_of_hasNUEDOn_Ici`,
  `Papers.«arxiv-2108.06416».hasNUED_of_hasNUEDOn_Ici_of_comm`,
  `Papers.«arxiv-2108.06416».isNUES_of_isNUESOn_Ici`.
* `Papers.«arxiv-2108.06416».IsCaratheodoryForwardSol`,
  `Papers.«arxiv-2108.06416».isCaratheodoryForwardSol_linEvol`,
  `Papers.«arxiv-2108.06416».eqOn_linEvol_of_isCaratheodoryForwardSol`,
  `Papers.«arxiv-2108.06416».IsForwardSol.isCaratheodoryForwardSol`,
  `Papers.«arxiv-2108.06416».isForwardSol_linEvol_of_continuousOn`,
  `Papers.«arxiv-2108.06416».IsCaratheodoryGNUAS`,
  `Papers.«arxiv-2108.06416».IsCaratheodoryGUAS`,
  `Papers.«arxiv-2108.06416».IsCaratheodoryKarafyllisGNUAS`.
* `Papers.«arxiv-2108.06416».isCaratheodoryKarafyllisGNUAS_of_isNUES`,
  `Papers.«arxiv-2108.06416».isCaratheodoryGNUAS_of_isNUES`,
  `Papers.«arxiv-2108.06416».isCaratheodoryGUAS_of_isNUES_zero`,
  `Papers.«arxiv-2108.06416».discontinuous_nues_caratheodory_witness`,
  `Papers.«arxiv-2108.06416».isKarafyllisGNUAS_of_isNUES`,
  `Papers.«arxiv-2108.06416».isGNUAS_of_isNUES`,
  `Papers.«arxiv-2108.06416».isGUAS_of_isNUES_zero`,
  `Papers.«arxiv-2108.06416».isNUES_zero_of_caratheodory_kl_bound_const_one`,
  `Papers.«arxiv-2108.06416».isNUES_zero_iff_caratheodory_kl_bound_const_one`,
  `Papers.«arxiv-2108.06416».isNUES_zero_of_kl_bound_const_one`,
  `Papers.«arxiv-2108.06416».isNUES_zero_iff_kl_bound_const_one`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`, §2.2, lines 331–464):
  linear system `\label{lin}` (lines 335–341), Definition 2 (`\label{dichotomy}`,
  `\label{dicotomia}`, lines 347–360), Remark 2 (lines 362–369), Definition 3 (`\label{NUES}`,
  lines 388–392), Proposition 2 (`\label{robustezresultado}`, `\label{linper}`, lines 402–407),
  Lemma 1 (`\label{extension}`, `\label{sistemaC}`, lines 411–441), Lemma 2
  (`\label{implicanciaglobal}`, lines 449–460), and Remark 3 (lines 462–463).

## Formalization Notes

* `\label{robustezresultado}` (`main.tex:402–407`): the Barreira–Valls estimate holds for all
  `0 ≤ δ < α / K` (`norm_linEvol_add_le_of_isNUESOnWith`), while preserving `ε < α - δ * K` in
  `IsNUESOnWith` requires `δ < (α - ε) / K` (`isNUESOnWith_add_of_lt`, jointly witnessed by
  `isNUESOnWith_add_of_lt_witness`; necessity of `δ < (α - ε) / K` is witnessed by
  `prop2_side_condition_counterexample`).
* `\label{extension}` (`main.tex:411–441`): extending from `[T, +∞)` to `[0, +∞)` uses
  `extendProjector C T P` (which equals `P` on `[T, +∞)` and globally when `P` already commutes
  with `linEvol C` on `[0, +∞)`).
* `\label{implicanciaglobal}` (`main.tex:333–341, 449–463`): `main.tex:338–341` assumes `A` is
  locally integrable on `[0, +∞)` and uses transition-matrix trajectories `x(t, t₀, x₀) =`
  `Φ_A(t, t₀) x₀`, i.e., Carathéodory integral solutions `IsCaratheodoryForwardSol`. When `A` has
  jump discontinuities, classical everywhere-differentiable `IsForwardSol` trajectories can fail to
  exist for `x₀ ≠ 0` (`discontinuous_nues_caratheodory_witness`). Accordingly,
  `isCaratheodoryKarafyllisGNUAS_of_isNUES`, `isCaratheodoryGNUAS_of_isNUES`,
  `isCaratheodoryGUAS_of_isNUES_zero`, and `isNUES_zero_iff_caratheodory_kl_bound_const_one` hold
  under `LocallyIntegrableOn A (Ici 0) volume`, while the classical `IsForwardSol` statements
  `isKarafyllisGNUAS_of_isNUES`, `isGNUAS_of_isNUES`, `isGUAS_of_isNUES_zero`, and
  `isNUES_zero_iff_kl_bound_const_one` assume `ContinuousOn A (Ici 0)` so that
  `t ↦ linEvol A t t₀ x₀` is a classical forward solution
  (`isForwardSol_linEvol_of_continuousOn`).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### 1. Remark 2(i): Invariant Projectors -/

section InvariantProjectors

/-- **Remark 2(i)**: if `A` is locally integrable on `[0, +∞)` and admits a nonuniform exponential
dichotomy on `J` with invariant projector `P`, then `finrank (ker (P t))` is independent of
`t ∈ J`. -/
theorem finrank_ker_eq_of_hasNUEDOn {n : ℕ} {A : ℝ → Op n} {J : Set ℝ} {P : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hP : HasNUEDOn A J P)
    {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) :
    Module.finrank ℝ (LinearMap.ker (P t).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (P s).toLinearMap) := by
  obtain ⟨K, α, ε, hP'⟩ := hasNUEDOn_iff.mp hP
  obtain ⟨hJ, _, _, _, _, _, hcomm, _, _⟩ := hasNUEDOnWith_iff.mp hP'
  have hle : ∀ a ∈ J, ∀ b ∈ J,
      Module.finrank ℝ (LinearMap.ker (P a).toLinearMap) ≤
        Module.finrank ℝ (LinearMap.ker (P b).toLinearMap) := fun a ha b hb ↦ by
    let φ : LinearMap.ker (P a).toLinearMap →ₗ[ℝ] LinearMap.ker (P b).toLinearMap :=
      { toFun := fun v ↦ ⟨linEvol A b a v.1, by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
          have hc := congrArg (fun L : Op n ↦ L v.1) (hcomm b hb a ha)
          dsimp only [ContinuousLinearMap.comp_apply] at hc
          rw [hc, show P a v.1 = 0 from v.2, map_zero]⟩
        map_add' := fun u v ↦ Subtype.ext (map_add (linEvol A b a) u.1 v.1)
        map_smul' := fun r v ↦ Subtype.ext (map_smul (linEvol A b a) r v.1) }
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) fun u v huv ↦ Subtype.ext ?_
    have h2 := congrArg (linEvol A a b) (congrArg Subtype.val huv)
    change ((linEvol A a b).comp (linEvol A b a)) u.1 =
      ((linEvol A a b).comp (linEvol A b a)) v.1 at h2
    simpa only [linEvol_comp_self hA (hJ ha) (hJ hb), ContinuousLinearMap.id_apply] using h2
  exact le_antisymm (hle t ht s hs) (hle s hs t ht)

/-- **Remark 2(i) (rank form)**: along a nonuniform exponential dichotomy on `J`,
`finrank (range (P t))` is independent of `t ∈ J`. -/
theorem finrank_range_eq_of_hasNUEDOn {n : ℕ} {A : ℝ → Op n} {J : Set ℝ} {P : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hP : HasNUEDOn A J P)
    {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) :
    Module.finrank ℝ (LinearMap.range (P t).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (P s).toLinearMap) := by
  have ht_rk := LinearMap.finrank_range_add_finrank_ker (P t).toLinearMap
  have hs_rk := LinearMap.finrank_range_add_finrank_ker (P s).toLinearMap
  have hker := finrank_ker_eq_of_hasNUEDOn hA hP ht hs
  omega

end InvariantProjectors

/-! ### 2. Proposition 2 (`\label{robustezresultado}`, Barreira–Valls Roughness) -/

section RoughnessProposition

/-- **Proposition 2 (`\label{robustezresultado}`, Barreira–Valls Thm. 3.2)**: if `x' = A(t) x` is
nonuniformly exponentially stable on `[T, +∞)` with constants `(K, α, ε)` and
`‖B(t)‖ ≤ δ e^{-ε t}` for `t ≥ T` with `0 ≤ δ < α / K`, then `α - δ * K > 0` and
`‖Φ_{A+B}(t, s)‖ ≤ K e^{-(α - δ K)(t - s) + ε s}` for all `T ≤ s ≤ t`. -/
theorem norm_linEvol_add_le_of_isNUESOnWith {n : ℕ} {A B : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hB : LocallyIntegrableOn B (Ici 0) volume)
    {T K α ε δ : ℝ} (hT : 0 ≤ T) (hA_nues : IsNUESOnWith A (Ici T) K α ε)
    (hδ0 : 0 ≤ δ) (hδ : δ < α / K) (hB_bnd : ∀ t : ℝ, T ≤ t → ‖B t‖ ≤ δ * Real.exp (-ε * t)) :
    0 < α - δ * K ∧ ∀ t s : ℝ, T ≤ s → s ≤ t →
      ‖linEvol (fun τ ↦ A τ + B τ) t s‖ ≤ K * Real.exp (-(α - δ * K) * (t - s) + ε * s) := by
  obtain ⟨_, hK, hα, _, _, hA_bnd⟩ := isNUESOnWith_iff.mp hA_nues
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨sub_pos.mpr ((lt_div_iff₀ hK_pos).mp hδ), fun t s hs hst ↦ ?_⟩
  have hs0 : 0 ≤ s := hT.trans hs
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK_pos.le (Real.exp_nonneg _)) fun v ↦ ?_
  let z : ℝ → Euc n := fun τ ↦ linEvol (fun u ↦ A u + B u) τ s v
  let u : ℝ → ℝ := fun τ ↦ Real.exp (α * (τ - s)) * ‖z τ‖
  have hAB : LocallyIntegrableOn (fun τ ↦ A τ + B τ) (Ici 0) volume := hA.add hB
  have hz_cont : ContinuousOn z (Icc s t) :=
    (ContinuousLinearMap.apply ℝ (Euc n) v).continuous.comp_continuousOn
      ((continuousOn_linEvol hAB).comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hs0.trans hτ.1, hs0⟩)
  have hu_cont : ContinuousOn u (Icc s t) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.continuousOn.mul hz_cont.norm
  have hgr : ∀ r ∈ Icc s t, u r ≤ K * Real.exp (ε * s) * ‖v‖ + ∫ τ in s..r, (δ * K) * u τ := by
    intro r hr
    have hsub : Icc s r ⊆ Icc s t := Icc_subset_Icc_right hr.2
    have hdom_cont : ContinuousOn
        (fun τ ↦ K * Real.exp (-α * (r - τ) + ε * τ) * (δ * Real.exp (-ε * τ) * ‖z τ‖))
        (Icc s r) :=
      ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add
          (continuousOn_const.mul continuousOn_id))))).mul
        ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul continuousOn_id))).mul (hz_cont.mono hsub).norm))
    have hdom_int : IntervalIntegrable
        (fun τ ↦ K * Real.exp (-α * (r - τ) + ε * τ) * (δ * Real.exp (-ε * τ) * ‖z τ‖))
        volume s r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hdom_cont.integrableOn_compact isCompact_Icc)
    have hpt : ∀ᵐ τ, τ ∈ Ioc s r →
        ‖linEvol A r τ (B τ (z τ))‖ ≤
          K * Real.exp (-α * (r - τ) + ε * τ) * (δ * Real.exp (-ε * τ) * ‖z τ‖) :=
      Eventually.of_forall fun τ hτ ↦ by
        have hτT : T ≤ τ := hs.trans hτ.1.le
        have h1 := ((linEvol A r τ).le_opNorm (B τ (z τ))).trans
          (mul_le_mul_of_nonneg_left (((B τ).le_opNorm (z τ)).trans
            (mul_le_mul_of_nonneg_right (hB_bnd τ hτT) (norm_nonneg _))) (norm_nonneg _))
        exact h1.trans (mul_le_mul_of_nonneg_right (hA_bnd r (hs.trans hr.1) τ hτT hτ.2)
          (mul_nonneg (mul_nonneg hδ0 (Real.exp_nonneg _)) (norm_nonneg _)))
    have hnorm_zr : ‖z r‖ ≤ ‖linEvol A r s v‖ +
        ∫ τ in s..r, K * Real.exp (-α * (r - τ) + ε * τ) * (δ * Real.exp (-ε * τ) * ‖z τ‖) := by
      have hduh := linEvol_add_eq_duhamel hA hB (hs0.trans hr.1) hs0 v
      calc ‖z r‖ = ‖linEvol A r s v + ∫ τ in s..r, linEvol A r τ (B τ (z τ))‖ := by
            dsimp only [z]; rw [hduh]
        _ ≤ ‖linEvol A r s v‖ + ‖∫ τ in s..r, linEvol A r τ (B τ (z τ))‖ := norm_add_le _ _
        _ ≤ ‖linEvol A r s v‖ +
              ∫ τ in s..r, K * Real.exp (-α * (r - τ) + ε * τ) * (δ * Real.exp (-ε * τ) * ‖z τ‖) :=
            add_le_add_right (intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt hdom_int) _
    have hfirst : ‖linEvol A r s v‖ ≤ K * Real.exp (-α * (r - s) + ε * s) * ‖v‖ :=
      ((linEvol A r s).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hA_bnd r (hs.trans hr.1) s hs hr.1) (norm_nonneg v))
    have hmul_exp : Real.exp (α * (r - s)) *
        (K * Real.exp (-α * (r - s) + ε * s) * ‖v‖) = K * Real.exp (ε * s) * ‖v‖ := by
      have hexp : Real.exp (α * (r - s)) * Real.exp (-α * (r - s) + ε * s) = Real.exp (ε * s) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (α * (r - s)) * (K * Real.exp (-α * (r - s) + ε * s) * ‖v‖)
        _ = K * (Real.exp (α * (r - s)) * Real.exp (-α * (r - s) + ε * s)) * ‖v‖ := by ring
        _ = K * Real.exp (ε * s) * ‖v‖ := by rw [hexp]
    have hint_simp : Real.exp (α * (r - s)) *
        (∫ τ in s..r, K * Real.exp (-α * (r - τ) + ε * τ) * (δ * Real.exp (-ε * τ) * ‖z τ‖)) =
        ∫ τ in s..r, (δ * K) * u τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [u]
      have hexp : Real.exp (α * (r - s)) * (Real.exp (-α * (r - τ) + ε * τ) * Real.exp (-ε * τ)) =
          Real.exp (α * (τ - s)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (α * (r - s)) *
            (K * Real.exp (-α * (r - τ) + ε * τ) * (δ * Real.exp (-ε * τ) * ‖z τ‖))
        _ = δ * K * (Real.exp (α * (r - s)) *
              (Real.exp (-α * (r - τ) + ε * τ) * Real.exp (-ε * τ))) * ‖z τ‖ := by ring
        _ = (δ * K) * (Real.exp (α * (τ - s)) * ‖z τ‖) := by rw [hexp]; ring
    dsimp only [u]
    calc Real.exp (α * (r - s)) * ‖z r‖
      _ ≤ Real.exp (α * (r - s)) * (‖linEvol A r s v‖ +
            ∫ τ in s..r, K * Real.exp (-α * (r - τ) + ε * τ) * (δ * Real.exp (-ε * τ) * ‖z τ‖)) :=
          mul_le_mul_of_nonneg_left hnorm_zr (Real.exp_nonneg _)
      _ ≤ Real.exp (α * (r - s)) * (K * Real.exp (-α * (r - s) + ε * s) * ‖v‖) +
            Real.exp (α * (r - s)) * (∫ τ in s..r,
              K * Real.exp (-α * (r - τ) + ε * τ) * (δ * Real.exp (-ε * τ) * ‖z τ‖)) := by
          rw [mul_add]; exact add_le_add_left
            (mul_le_mul_of_nonneg_left hfirst (Real.exp_nonneg _)) _
      _ = K * Real.exp (ε * s) * ‖v‖ + ∫ τ in s..r, (δ * K) * u τ := by rw [hmul_exp, hint_simp]
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ mul_nonneg hδ0 hK_pos.le) hgr t ⟨hst, le_rfl⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at hgron
  have hcancel : Real.exp (-(α * (t - s))) * u t = ‖z t‖ := by
    dsimp only [u]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc ‖z t‖ = Real.exp (-(α * (t - s))) * u t := hcancel.symm
    _ ≤ Real.exp (-(α * (t - s))) *
          (K * Real.exp (ε * s) * ‖v‖ * Real.exp ((t - s) * (δ * K))) :=
        mul_le_mul_of_nonneg_left hgron (Real.exp_nonneg _)
    _ = K * (Real.exp (-(α * (t - s))) * Real.exp (ε * s) *
          Real.exp ((t - s) * (δ * K))) * ‖v‖ := by ring
    _ = K * Real.exp (-(α - δ * K) * (t - s) + ε * s) * ‖v‖ := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 3; ring

/-- **Proposition 2 (`\label{robustezresultado}`) with explicit NUES constants**: under the sharp
condition `0 ≤ δ < (α - ε) / K`, `x' = [A(t) + B(t)] x` satisfies
`IsNUESOnWith (fun τ ↦ A τ + B τ) (Ici T) K (α - δ * K) ε`. -/
theorem isNUESOnWith_add_of_lt {n : ℕ} {A B : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hB : LocallyIntegrableOn B (Ici 0) volume)
    {T K α ε δ : ℝ} (hT : 0 ≤ T) (hA_nues : IsNUESOnWith A (Ici T) K α ε)
    (hδ0 : 0 ≤ δ) (hδ : δ < (α - ε) / K)
    (hB_bnd : ∀ t : ℝ, T ≤ t → ‖B t‖ ≤ δ * Real.exp (-ε * t)) :
    IsNUESOnWith (fun τ ↦ A τ + B τ) (Ici T) K (α - δ * K) ε := by
  obtain ⟨hJ, hK, _, hε0, _, _⟩ := isNUESOnWith_iff.mp hA_nues
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hε_lt : ε < α - δ * K := by linarith [(lt_div_iff₀ hK_pos).mp hδ]
  have hδ_lt_αK : δ < α / K :=
    hδ.trans_le (div_le_div_of_nonneg_right (by linarith) hK_pos.le)
  obtain ⟨hα', hbnd⟩ := norm_linEvol_add_le_of_isNUESOnWith hA hB hT hA_nues hδ0 hδ_lt_αK hB_bnd
  exact isNUESOnWith_iff.mpr ⟨hJ, hK, hα', hε0, hε_lt, fun t ht s hs hst ↦ hbnd t s hs hst⟩

/-- Corollary of `isNUESOnWith_add_of_lt`: `IsNUESOn (fun τ ↦ A τ + B τ) (Ici T)`. -/
theorem isNUESOn_add_of_lt {n : ℕ} {A B : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hB : LocallyIntegrableOn B (Ici 0) volume)
    {T K α ε δ : ℝ} (hT : 0 ≤ T) (hA_nues : IsNUESOnWith A (Ici T) K α ε)
    (hδ0 : 0 ≤ δ) (hδ : δ < (α - ε) / K)
    (hB_bnd : ∀ t : ℝ, T ≤ t → ‖B t‖ ≤ δ * Real.exp (-ε * t)) :
    IsNUESOn (fun τ ↦ A τ + B τ) (Ici T) :=
  isNUESOn_iff.mpr ⟨K, α - δ * K, ε, isNUESOnWith_add_of_lt hA hB hT hA_nues hδ0 hδ hB_bnd⟩

/-- **Side-condition witness for Proposition 2 (`\label{robustezresultado}`)**: when
`(α - ε) / K < δ < α / K`, the Barreira–Valls estimate holds with `0 < α - δ * K`, yet the
triple `(K, α - δ * K, ε)` violates `ε < α - δ * K` in `IsNUESOnWith`. -/
theorem prop2_side_condition_counterexample :
    ∃ (A B : ℝ → Op 2) (K α ε δ : ℝ),
      LocallyIntegrableOn A (Ici 0) volume ∧ LocallyIntegrableOn B (Ici 0) volume ∧
      IsNUESOnWith A (Ici 0) K α ε ∧ 0 ≤ δ ∧ (α - ε) / K < δ ∧ δ < α / K ∧
      (∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ δ * Real.exp (-ε * t)) ∧
      0 < α - δ * K ∧
      (∀ t s : ℝ, 0 ≤ s → s ≤ t →
        ‖linEvol (fun τ ↦ A τ + B τ) t s‖ ≤ K * Real.exp (-(α - δ * K) * (t - s) + ε * s)) ∧
      ¬ IsNUESOnWith (fun τ ↦ A τ + B τ) (Ici 0) K (α - δ * K) ε := by
  let A : ℝ → Op 2 := fun _ ↦ (-2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)
  let B : ℝ → Op 2 := fun t ↦ ((3 / 4 : ℝ) * Real.exp (-(3 / 2 : ℝ) * t)) •
    ContinuousLinearMap.id ℝ (Euc 2)
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume := locallyIntegrableOn_const _
  have hB_loc : LocallyIntegrableOn B (Ici 0) volume :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).smul
        continuous_const).locallyIntegrable.locallyIntegrableOn _
  have hA_nues : IsNUESOnWith A (Ici 0) 1 2 (3 / 2) := by
    rw [isNUESOnWith_iff]
    refine ⟨Subset.rfl, le_rfl, by norm_num, by norm_num, by norm_num, fun t ht s hs _ ↦ ?_⟩
    rw [linEvol_const_smul_id (-2) ht hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      one_mul]
    exact ((mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
      (Real.exp_nonneg _)).trans_eq (mul_one _)).trans
      (Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hs]))
  have hB_bnd : ∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ (3 / 4) * Real.exp (-(3 / 2) * t) := fun t _ ↦ by
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
      (mul_nonneg (by norm_num) (Real.exp_nonneg _))).trans_eq (mul_one _)
  obtain ⟨hα', hbnd⟩ := norm_linEvol_add_le_of_isNUESOnWith hA_loc hB_loc le_rfl hA_nues
    (by norm_num) (by norm_num) hB_bnd
  refine ⟨A, B, 1, 2, 3 / 2, 3 / 4, hA_loc, hB_loc, hA_nues, by norm_num, by norm_num,
    by norm_num, hB_bnd, hα', hbnd, fun hcontra ↦ ?_⟩
  obtain ⟨_, _, _, _, hε_lt, _⟩ := isNUESOnWith_iff.mp hcontra
  norm_num at hε_lt

/-- **Non-degenerate joint-hypothesis witness for Proposition 2 (`\label{robustezresultado}`)**:
the `2`-dimensional system `A(t) = -2 I₂` with perturbation `B(t) = (1/4) e^{-(3/2) t} I₂`
satisfies all hypotheses of `isNUESOnWith_add_of_lt` with `K = 1`, `α = 2`, `ε = 3 / 2 > 0`, and
`0 < δ = 1 / 4 < (α - ε) / K = 1 / 2`, yielding both
`IsNUESOnWith (A + B) (Ici 0) 1 (7 / 4) (3 / 2)` and `IsNUESOn (A + B) (Ici 0)`. -/
theorem isNUESOnWith_add_of_lt_witness :
    ∃ (A B : ℝ → Op 2) (K α ε δ : ℝ),
      LocallyIntegrableOn A (Ici 0) volume ∧ LocallyIntegrableOn B (Ici 0) volume ∧
      IsNUESOnWith A (Ici 0) K α ε ∧ 0 ≤ δ ∧ δ < (α - ε) / K ∧
      (∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ δ * Real.exp (-ε * t)) ∧
      IsNUESOnWith (fun τ ↦ A τ + B τ) (Ici 0) K (α - δ * K) ε ∧
      IsNUESOn (fun τ ↦ A τ + B τ) (Ici 0) := by
  let A : ℝ → Op 2 := fun _ ↦ (-2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)
  let B : ℝ → Op 2 := fun t ↦ ((1 / 4 : ℝ) * Real.exp (-(3 / 2 : ℝ) * t)) •
    ContinuousLinearMap.id ℝ (Euc 2)
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume := locallyIntegrableOn_const _
  have hB_loc : LocallyIntegrableOn B (Ici 0) volume :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).smul
        continuous_const).locallyIntegrable.locallyIntegrableOn _
  have hA_nues : IsNUESOnWith A (Ici 0) 1 2 (3 / 2) := by
    rw [isNUESOnWith_iff]
    refine ⟨Subset.rfl, le_rfl, by norm_num, by norm_num, by norm_num, fun t ht s hs _ ↦ ?_⟩
    rw [linEvol_const_smul_id (-2) ht hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      one_mul]
    exact ((mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
      (Real.exp_nonneg _)).trans_eq (mul_one _)).trans
      (Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hs]))
  have hB_bnd : ∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ (1 / 4) * Real.exp (-(3 / 2) * t) := fun t _ ↦ by
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
      (mul_nonneg (by norm_num) (Real.exp_nonneg _))).trans_eq (mul_one _)
  exact ⟨A, B, 1, 2, 3 / 2, 1 / 4, hA_loc, hB_loc, hA_nues, by norm_num, by norm_num, hB_bnd,
    isNUESOnWith_add_of_lt hA_loc hB_loc le_rfl hA_nues (by norm_num) (by norm_num) hB_bnd,
    isNUESOn_add_of_lt hA_loc hB_loc le_rfl hA_nues (by norm_num) (by norm_num) hB_bnd⟩

end RoughnessProposition

/-! ### 3. Lemma 1 (`\label{extension}`), Lemma 2 (`\label{implicanciaglobal}`), and Remark 3 -/

section ExtensionAndLinearGNUAS

/-- Canonical invariant extension of a dichotomy projector `P` on `[T, +∞)` to `[0, +∞)`:
`P̃(t) = Φ_C(t, T) P(T) Φ_C(T, t)`. -/
noncomputable def extendProjector {n : ℕ} (C : ℝ → Op n) (T : ℝ) (P : ℝ → Op n)
    (t : ℝ) : Op n :=
  (linEvol C t T).comp ((P T).comp (linEvol C T t))

theorem extendProjector_def {n : ℕ} (C : ℝ → Op n) (T : ℝ) (P : ℝ → Op n) (t : ℝ) :
    extendProjector C T P t = (linEvol C t T).comp ((P T).comp (linEvol C T t)) := by rfl

@[grind =] theorem extendProjector_apply {n : ℕ} (C : ℝ → Op n) (T : ℝ) (P : ℝ → Op n)
    (t : ℝ) : extendProjector C T P t = (linEvol C t T).comp ((P T).comp (linEvol C T t)) := by
  rfl

/-- On `[T, +∞)`, `extendProjector C T P` agrees identically with `P`. -/
theorem extendProjector_eq_of_ge {n : ℕ} {C : ℝ → Op n}
    (hC : LocallyIntegrableOn C (Ici 0) volume) {T : ℝ} (hT : 0 ≤ T) {P : ℝ → Op n}
    (hP : HasNUEDOn C (Ici T) P) {t : ℝ} (ht : T ≤ t) :
    extendProjector C T P t = P t := by
  obtain ⟨_, _, _, hP'⟩ := hasNUEDOn_iff.mp hP
  obtain ⟨_, _, _, _, _, _, hcomm, _, _⟩ := hasNUEDOnWith_iff.mp hP'
  rw [extendProjector_apply, ← ContinuousLinearMap.comp_assoc,
    ← hcomm t ht T le_rfl, ContinuousLinearMap.comp_assoc,
    linEvol_comp_self hC (hT.trans ht) hT, ContinuousLinearMap.comp_id]

/-- **Lemma 1 (`\label{extension}`)**: if `x' = C(t) x` has a nonuniform exponential dichotomy on
`[T, +∞)` (`T ≥ 0`) with projector `P`, then it has a nonuniform exponential dichotomy on `[0, +∞)`
with `extendProjector C T P` (which agrees with `P` on `[T, +∞)`). -/
theorem hasNUED_extendProjector_of_hasNUEDOn_Ici {n : ℕ} {C : ℝ → Op n}
    (hC : LocallyIntegrableOn C (Ici 0) volume) {T : ℝ} (hT : 0 ≤ T) {P : ℝ → Op n}
    (hP : HasNUEDOn C (Ici T) P) :
    HasNUED C (extendProjector C T P) := by
  obtain ⟨K, α, ε, hP'⟩ := hasNUEDOn_iff.mp hP
  obtain ⟨_, hidemp, hK, hα, hε0, hεα, hcomm, hfwd, hbwd⟩ := hasNUEDOnWith_iff.mp hP'
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hIcc_sub : Icc (0 : ℝ) T ⊆ Ici 0 := fun _ hx ↦ mem_Ici.mpr hx.1
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((continuousOn_linEvol hC).mono (prod_mono hIcc_sub hIcc_sub))
  let L : ℝ := max L₀ 1
  have hL1 : 1 ≤ L := le_max_right L₀ 1
  have hL_bnd : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, ‖linEvol C a b‖ ≤ L :=
    fun a ha b hb ↦ (hL₀ (a, b) ⟨ha, hb⟩).trans (le_max_left L₀ 1)
  let M_op : ℝ := max (max ‖P T‖ 1) (max ‖ContinuousLinearMap.id ℝ (Euc n) - P T‖ 1)
  have hMop1 : 1 ≤ M_op := (le_max_right ‖P T‖ 1).trans (le_max_left _ _)
  let K' : ℝ := L * M_op * L * K * Real.exp (α * T + ε * T)
  have hLM : 1 ≤ L * M_op := one_le_mul_of_one_le_of_one_le hL1 hMop1
  have hLML : 1 ≤ L * M_op * L := one_le_mul_of_one_le_of_one_le hLM hL1
  have hK'1 : 1 ≤ K' := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hLML hK) (Real.one_le_exp (by positivity))
  have hK_le : K ≤ K' := (mul_one K).symm.trans_le <|
    mul_le_mul (le_mul_of_one_le_left hK_pos.le hLML) (Real.one_le_exp (by positivity))
      zero_le_one (by positivity)
  have hLK_le : L * K * Real.exp (α * T + ε * T) ≤ K' := by
    have h1 : L * K ≤ L * M_op * L * K := by
      have h := mul_le_mul_of_nonneg_right hLM (mul_nonneg (zero_le_one.trans hL1) hK_pos.le)
      linarith [show 1 * (L * K) = L * K from one_mul _]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  rw [hasNUED_iff]
  refine ⟨K', α, ε, hasNUEDOnWith_iff.mpr ⟨Subset.rfl, ?_, hK'1, hα, hε0, hεα, ?_, ?_, ?_⟩⟩
  · intro t ht
    rw [IsIdempotentElem, extendProjector_apply]
    calc ((linEvol C t T).comp ((P T).comp (linEvol C T t))).comp
          ((linEvol C t T).comp ((P T).comp (linEvol C T t)))
      _ = (linEvol C t T).comp ((P T).comp (((linEvol C T t).comp (linEvol C t T)).comp
            ((P T).comp (linEvol C T t)))) := by simp only [ContinuousLinearMap.comp_assoc]
      _ = (linEvol C t T).comp (((P T).comp (P T)).comp (linEvol C T t)) := by
          rw [linEvol_comp_self hC hT (mem_Ici.mp ht), ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_assoc]
      _ = (linEvol C t T).comp ((P T).comp (linEvol C T t)) := by
          rw [show (P T).comp (P T) = P T from hidemp T le_rfl]
  · intro t ht s hs
    have ht0 : 0 ≤ t := mem_Ici.mp ht; have hs0 : 0 ≤ s := mem_Ici.mp hs
    simp only [extendProjector_apply]
    calc ((linEvol C t T).comp ((P T).comp (linEvol C T t))).comp (linEvol C t s)
      _ = (linEvol C t T).comp ((P T).comp (linEvol C T s)) := by
          rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
            linEvol_comp hC hT ht0 hs0]
      _ = ((linEvol C t T).comp (linEvol C T s)).comp
            ((linEvol C s T).comp ((P T).comp (linEvol C T s))) := by
          nth_rw 1 [← ContinuousLinearMap.comp_id (linEvol C t T),
            ← linEvol_comp_self hC hT hs0]
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (linEvol C t s).comp ((linEvol C s T).comp ((P T).comp (linEvol C T s))) := by
          rw [linEvol_comp hC ht0 hT hs0]
  · intro t ht s hs hst
    have hs0 : 0 ≤ s := mem_Ici.mp hs; have ht0 : 0 ≤ t := hs0.trans hst
    by_cases hsT : T ≤ s
    · rw [extendProjector_eq_of_ge hC hT hP hsT]
      exact (hfwd t (hsT.trans hst) s hsT hst).trans
        (mul_le_mul_of_nonneg_right hK_le (Real.exp_nonneg _))
    · have hs_lt_T : s < T := not_le.mp hsT
      rw [show (linEvol C t s).comp (extendProjector C T P s) =
          ((linEvol C t T).comp (P T)).comp (linEvol C T s) by
        rw [extendProjector_apply, ← ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc, linEvol_comp hC ht0 hs0 hT]]
      by_cases htT : T ≤ t
      · have h1 := (((linEvol C t T).comp (P T)).opNorm_comp_le (linEvol C T s)).trans
          (mul_le_mul (hfwd t htT T le_rfl htT) (hL_bnd T ⟨hT, le_rfl⟩ s ⟨hs0, hs_lt_T.le⟩)
            (norm_nonneg _) (mul_nonneg hK_pos.le (Real.exp_nonneg _)))
        have hexp : Real.exp (-α * (t - T) + ε * T) ≤
            Real.exp (α * T + ε * T) * Real.exp (-α * (t - s) + ε * s) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        exact h1.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK_pos.le)
          (zero_le_one.trans hL1)).trans <| (le_of_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right hLK_le (Real.exp_nonneg _))
      · have ht_lt_T : t < T := not_le.mp htT
        have h1 : ‖((linEvol C t T).comp (P T)).comp (linEvol C T s)‖ ≤ L * M_op * L :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans <|
            mul_le_mul (mul_le_mul (hL_bnd t ⟨ht0, ht_lt_T.le⟩ T ⟨hT, le_rfl⟩)
              ((le_max_left ‖P T‖ 1).trans (le_max_left _ _)) (norm_nonneg _)
              (zero_le_one.trans hL1)) (hL_bnd T ⟨hT, le_rfl⟩ s ⟨hs0, hs_lt_T.le⟩)
              (norm_nonneg _) (mul_nonneg (zero_le_one.trans hL1) (zero_le_one.trans hMop1))
        have hexp : 1 ≤ Real.exp (α * T + ε * T) * Real.exp (-α * (t - s) + ε * s) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        exact (h1.trans_eq (mul_one _).symm).trans <| (mul_le_mul_of_nonneg_left
          (one_le_mul_of_one_le_of_one_le hK hexp) (by positivity)).trans_eq (by dsimp [K']; ring)
  · intro t ht s hs hts
    have ht0 : 0 ≤ t := mem_Ici.mp ht; have hs0 : 0 ≤ s := ht0.trans hts
    by_cases htT : T ≤ t
    · rw [extendProjector_eq_of_ge hC hT hP (htT.trans hts)]
      exact (hbwd t htT s (htT.trans hts) hts).trans
        (mul_le_mul_of_nonneg_right hK_le (Real.exp_nonneg _))
    · have ht_lt_T : t < T := not_le.mp htT
      have hid_eq : ContinuousLinearMap.id ℝ (Euc n) - extendProjector C T P s =
          (linEvol C s T).comp ((ContinuousLinearMap.id ℝ (Euc n) - P T).comp (linEvol C T s)) := by
        symm; rw [extendProjector_apply, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.id_comp, ← ContinuousLinearMap.comp_assoc,
          linEvol_comp_self hC hs0 hT]
      rw [show (linEvol C t s).comp (ContinuousLinearMap.id ℝ (Euc n) - extendProjector C T P s) =
          ((linEvol C t T).comp (ContinuousLinearMap.id ℝ (Euc n) - P T)).comp (linEvol C T s) by
        rw [hid_eq, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
          linEvol_comp hC ht0 hs0 hT]]
      by_cases hsT : T ≤ s
      · have hcommQ : ((linEvol C t T).comp (ContinuousLinearMap.id ℝ (Euc n) - P T)).comp
            (linEvol C T s) = (linEvol C t T).comp
              ((linEvol C T s).comp (ContinuousLinearMap.id ℝ (Euc n) - P s)) := by
          rw [ContinuousLinearMap.comp_assoc]; congr 1
          rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
            ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hcomm T le_rfl s hsT]
        rw [hcommQ]
        have h1 := ((linEvol C t T).opNorm_comp_le ((linEvol C T s).comp
          (ContinuousLinearMap.id ℝ (Euc n) - P s))).trans (mul_le_mul
          (hL_bnd t ⟨ht0, ht_lt_T.le⟩ T ⟨hT, le_rfl⟩) (hbwd T le_rfl s hsT hsT)
          (norm_nonneg _) (zero_le_one.trans hL1))
        have hexp : Real.exp (-α * (s - T) + ε * s) ≤
            Real.exp (α * T + ε * T) * Real.exp (-α * (s - t) + ε * s) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        exact h1.trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hK_pos.le)
          (zero_le_one.trans hL1)).trans <| (le_of_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right hLK_le (Real.exp_nonneg _))
      · have hs_lt_T : s < T := not_le.mp hsT
        have h1 : ‖((linEvol C t T).comp (ContinuousLinearMap.id ℝ (Euc n) - P T)).comp
            (linEvol C T s)‖ ≤ L * M_op * L :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans <|
            mul_le_mul (mul_le_mul (hL_bnd t ⟨ht0, ht_lt_T.le⟩ T ⟨hT, le_rfl⟩)
              ((le_max_left ‖ContinuousLinearMap.id ℝ (Euc n) - P T‖ 1).trans (le_max_right _ _))
              (norm_nonneg _) (zero_le_one.trans hL1))
              (hL_bnd T ⟨hT, le_rfl⟩ s ⟨hs0, hs_lt_T.le⟩) (norm_nonneg _)
              (mul_nonneg (zero_le_one.trans hL1) (zero_le_one.trans hMop1))
        have hexp : 1 ≤ Real.exp (α * T + ε * T) * Real.exp (-α * (s - t) + ε * s) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        exact (h1.trans_eq (mul_one _).symm).trans <| (mul_le_mul_of_nonneg_left
          (one_le_mul_of_one_le_of_one_le hK hexp) (by positivity)).trans_eq (by dsimp [K']; ring)

/-- **Lemma 1 (`\label{extension}`, globally invariant projector form)**: if `P` already
commutes with `linEvol C` on `[0, +∞)` and admits a nonuniform exponential dichotomy on
`[T, +∞)` (`T ≥ 0`), then `C` admits a nonuniform exponential dichotomy on `[0, +∞)` with `P`. -/
theorem hasNUED_of_hasNUEDOn_Ici_of_comm {n : ℕ} {C : ℝ → Op n}
    (hC : LocallyIntegrableOn C (Ici 0) volume) {T : ℝ} (hT : 0 ≤ T) {P : ℝ → Op n}
    (hP : HasNUEDOn C (Ici T) P)
    (hcomm : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      (P t).comp (linEvol C t s) = (linEvol C t s).comp (P s)) :
    HasNUED C P := by
  obtain ⟨K', α', ε', hExt⟩ := hasNUED_iff.mp (hasNUED_extendProjector_of_hasNUEDOn_Ici hC hT hP)
  obtain ⟨hJ, hidemp, hK', hα', hε0', hεα', _, hfwd', hbwd'⟩ := hasNUEDOnWith_iff.mp hExt
  have hPe : ∀ t : ℝ, 0 ≤ t → extendProjector C T P t = P t := fun t ht ↦ by
    rw [extendProjector_apply, ← ContinuousLinearMap.comp_assoc, ← hcomm t ht T hT,
      ContinuousLinearMap.comp_assoc, linEvol_comp_self hC ht hT, ContinuousLinearMap.comp_id]
  exact hasNUED_iff.mpr ⟨K', α', ε', hasNUEDOnWith_iff.mpr
    ⟨hJ, fun t ht ↦ hPe t ht ▸ hidemp t ht, hK', hα', hε0', hεα',
      fun t ht s hs ↦ hcomm t ht s hs,
      fun t ht s hs hst ↦ hPe s hs ▸ hfwd' t ht s hs hst,
      fun t ht s hs hts ↦ hPe s hs ▸ hbwd' t ht s hs hts⟩⟩

/-- **Corollary of Lemma 1 (`\label{extension}`)**: nonuniform exponential stability on
`[T, +∞)` (`T ≥ 0`) extends to `[0, +∞)`. -/
theorem isNUES_of_isNUESOn_Ici {n : ℕ} {C : ℝ → Op n}
    (hC : LocallyIntegrableOn C (Ici 0) volume) {T : ℝ} (hT : 0 ≤ T)
    (hNUES : IsNUESOn C (Ici T)) : IsNUES C := by
  obtain ⟨K, α, ε, hN⟩ := isNUESOn_iff.mp hNUES
  have hP : HasNUEDOn C (Ici T) (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n)) :=
    hasNUEDOn_iff.mpr ⟨K, α, ε, (isNUESOnWith_iff_hasNUEDOnWith_id C (Ici T) K α ε).mp hN⟩
  obtain ⟨K', α', ε', hN'⟩ := hasNUED_iff.mp
    (hasNUED_of_hasNUEDOn_Ici_of_comm hC hT hP fun _ _ _ _ ↦ rfl)
  exact isNUES_iff.mpr
    ⟨K', α', ε', (isNUESOnWith_iff_hasNUEDOnWith_id C (Ici 0) K' α' ε').mpr hN'⟩

/-! ### 4. Carathéodory Linear Solutions, Lemma 2 (`\label{implicanciaglobal}`), and Remark 3 -/

/-- A curve `x : ℝ → ℝⁿ` is a Carathéodory forward solution of the linear ODE `x' = A(t) x`
starting at `(t₀, x₀)` if `x t₀ = x₀` and on every compact interval `[t₀, t]` (`t ≥ t₀`), `x` is
continuous and satisfies `x(t) = x₀ + ∫ τ in t₀..t, A τ (x τ)`. -/
def IsCaratheodoryForwardSol {n : ℕ} (A : ℝ → Op n) (t₀ : ℝ) (x₀ : Euc n)
    (x : ℝ → Euc n) : Prop :=
  x t₀ = x₀ ∧
    ∀ t : ℝ, t₀ ≤ t → ContinuousOn x (Icc t₀ t) ∧ x t = x₀ + ∫ τ in t₀..t, A τ (x τ)

theorem isCaratheodoryForwardSol_def {n : ℕ} (A : ℝ → Op n) (t₀ : ℝ) (x₀ : Euc n)
    (x : ℝ → Euc n) :
    IsCaratheodoryForwardSol A t₀ x₀ x =
      (x t₀ = x₀ ∧
        ∀ t : ℝ, t₀ ≤ t → ContinuousOn x (Icc t₀ t) ∧ x t = x₀ + ∫ τ in t₀..t, A τ (x τ)) := by
  rfl

@[simp, grind =] theorem isCaratheodoryForwardSol_iff {n : ℕ} {A : ℝ → Op n} {t₀ : ℝ}
    {x₀ : Euc n} {x : ℝ → Euc n} :
    IsCaratheodoryForwardSol A t₀ x₀ x ↔
      x t₀ = x₀ ∧
        ∀ t : ℝ, t₀ ≤ t → ContinuousOn x (Icc t₀ t) ∧ x t = x₀ + ∫ τ in t₀..t, A τ (x τ) := by
  exact Iff.rfl

/-- Initial condition of a Carathéodory forward solution. -/
theorem IsCaratheodoryForwardSol.initial {n : ℕ} {A : ℝ → Op n} {t₀ : ℝ} {x₀ : Euc n}
    {x : ℝ → Euc n} (h : IsCaratheodoryForwardSol A t₀ x₀ x) : x t₀ = x₀ := h.1

/-- Continuity on `[t₀, t]` of a Carathéodory forward solution. -/
theorem IsCaratheodoryForwardSol.continuousOn_Icc {n : ℕ} {A : ℝ → Op n} {t₀ : ℝ} {x₀ : Euc n}
    {x : ℝ → Euc n} (h : IsCaratheodoryForwardSol A t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    ContinuousOn x (Icc t₀ t) := (h.2 t ht).1

/-- Continuity on `[t₀, +∞)` of a Carathéodory forward solution. -/
theorem IsCaratheodoryForwardSol.continuousOn {n : ℕ} {A : ℝ → Op n} {t₀ : ℝ} {x₀ : Euc n}
    {x : ℝ → Euc n} (h : IsCaratheodoryForwardSol A t₀ x₀ x) : ContinuousOn x (Ici t₀) := by
  intro t ht
  have hm : Icc t₀ (t + 1) ∈ 𝓝[Ici t₀] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith)))
  exact ((h.continuousOn_Icc (by linarith [mem_Ici.mp ht])) t
    ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hm

/-- Integral identity satisfied by a Carathéodory forward solution on `[t₀, t]`. -/
theorem IsCaratheodoryForwardSol.eq_add_intervalIntegral {n : ℕ} {A : ℝ → Op n} {t₀ : ℝ}
    {x₀ : Euc n} {x : ℝ → Euc n} (h : IsCaratheodoryForwardSol A t₀ x₀ x) {t : ℝ}
    (ht : t₀ ≤ t) : x t = x₀ + ∫ τ in t₀..t, A τ (x τ) := (h.2 t ht).2

/-- For locally integrable `A` on `[0, +∞)`, `t ↦ linEvol A t t₀ x₀` is a Carathéodory forward
solution starting at `(t₀, x₀)` (`t₀ ≥ 0`). -/
theorem isCaratheodoryForwardSol_linEvol {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : Euc n) :
    IsCaratheodoryForwardSol A t₀ x₀ (fun t ↦ linEvol A t t₀ x₀) := by
  refine isCaratheodoryForwardSol_iff.mpr ⟨by simp [linEvol_self A ht₀], fun t ht ↦ ⟨?_,
    linEvol_eq_add_integral hA (ht₀.trans ht) ht₀ x₀⟩⟩
  exact (ContinuousLinearMap.apply ℝ (Euc n) x₀).continuous.comp_continuousOn
    ((continuousOn_linEvol hA).comp (continuousOn_id.prodMk continuousOn_const)
      fun τ hτ ↦ ⟨ht₀.trans hτ.1, ht₀⟩)

/-- **Uniqueness of Carathéodory forward solutions**: for a locally integrable linear system
`x' = A(t) x` on `[0, +∞)`, every `IsCaratheodoryForwardSol A t₀ x₀ x` (`t₀ ≥ 0`) coincides with
`t ↦ linEvol A t t₀ x₀` on `[t₀, +∞)`. -/
theorem eqOn_linEvol_of_isCaratheodoryForwardSol {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x₀ : Euc n}
    {x : ℝ → Euc n} (hx : IsCaratheodoryForwardSol A t₀ x₀ x) :
    EqOn x (fun t ↦ linEvol A t t₀ x₀) (Ici t₀) := fun t ht ↦ by
  have ht_le : t₀ ≤ t := mem_Ici.mp ht
  let z : ℝ → Euc n := fun τ ↦ linEvol A τ t₀ x₀
  have hz_cara := isCaratheodoryForwardSol_linEvol hA ht₀ x₀
  have hz0 : linEvol A t₀ t₀ x₀ = x₀ := hz_cara.initial
  have hA_int := hA.integrableOn_compact_subset (t := Icc t₀ t)
    (fun _ hτ ↦ ht₀.trans hτ.1) isCompact_Icc
  have hlip : ODE.IsCaratheodoryLipschitzOn (fun τ (v : Euc n) ↦ A τ v) t₀ t (fun τ ↦ ‖A τ‖) := by
    simpa only [add_zero] using
      ODE.isCaratheodoryLipschitzOn_linear ht_le hA_int.aestronglyMeasurable
        hA_int.norm integrableOn_zero
  have hdiff := ODE.norm_sub_le_of_eq_add_intervalIntegral hlip (hx.continuousOn_Icc ht_le)
    (hz_cara.continuousOn_Icc ht_le) (hlip.integrableOn_comp (hz_cara.continuousOn_Icc ht_le))
    (fun r hr ↦ by rw [hx.initial]; exact hx.eq_add_intervalIntegral hr.1)
    (fun r hr ↦ by rw [hz0]; exact hz_cara.eq_add_intervalIntegral hr.1) t ⟨ht_le, le_rfl⟩
  simp only [hx.initial, hz0, sub_self, norm_zero, zero_mul,
    intervalIntegral.integral_zero, add_zero] at hdiff
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)

/-- Any classical forward solution `IsForwardSol (fun t v ↦ A t v) t₀ x₀ x` on `[t₀, +∞)` of a
linear system locally integrable on `[t₀, +∞)` satisfies `IsCaratheodoryForwardSol` via FTC. -/
theorem IsForwardSol.isCaratheodoryForwardSol {n : ℕ} {A : ℝ → Op n} {t₀ : ℝ} {x₀ : Euc n}
    {x : ℝ → Euc n} (hx : IsForwardSol (fun t v ↦ A t v) t₀ x₀ x)
    (hA : LocallyIntegrableOn A (Ici t₀) volume) :
    IsCaratheodoryForwardSol A t₀ x₀ x := by
  refine isCaratheodoryForwardSol_iff.mpr ⟨hx.initial, fun t ht ↦ ?_⟩
  have hx_cont : ContinuousOn x (Icc t₀ t) := hx.continuousOn.mono Icc_subset_Ici_self
  have hA_int := hA.integrableOn_compact_subset (t := Icc t₀ t) Icc_subset_Ici_self isCompact_Icc
  have hlip : ODE.IsCaratheodoryLipschitzOn (fun τ (v : Euc n) ↦ A τ v) t₀ t (fun τ ↦ ‖A τ‖) := by
    simpa only [add_zero] using
      ODE.isCaratheodoryLipschitzOn_linear ht hA_int.aestronglyMeasurable
        hA_int.norm integrableOn_zero
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right (by rwa [uIcc_of_le ht])
    (fun τ hτ ↦ by
      rw [min_eq_left ht] at hτ
      exact (hx.hasDerivWithinAt hτ.1.le).mono (Ioi_subset_Ici hτ.1.le))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hlip.integrableOn_comp hx_cont))
  refine ⟨hx_cont, ?_⟩; rw [hint_eq, hx.initial]; abel

/-- When `A` is continuous on `[0, +∞)`, `t ↦ linEvol A t s v` is a classical forward solution
`IsForwardSol (fun t w ↦ A t w) s v` for every `s ≥ 0` and `v : Euc n`. -/
theorem isForwardSol_linEvol_of_continuousOn {n : ℕ} {A : ℝ → Op n}
    (hA : ContinuousOn A (Ici 0)) {s : ℝ} (hs : 0 ≤ s) (v : Euc n) :
    IsForwardSol (fun t w ↦ A t w) s v (fun t ↦ linEvol A t s v) := by
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume := hA.locallyIntegrableOn measurableSet_Ici
  refine isForwardSol_iff.mpr ⟨by simp [linEvol_self A hs], fun t ht ↦ ?_⟩
  let g : ℝ → Euc n := fun τ ↦ A τ (linEvol A τ s v)
  have hg_cont : ContinuousOn g (Ici s) := (hA.mono (Ici_subset_Ici.mpr hs)).clm_apply <|
    (ContinuousLinearMap.apply ℝ (Euc n) v).continuous.comp_continuousOn
      ((continuousOn_linEvol hA_loc).comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr ↦ ⟨hs.trans (mem_Ici.mp hr), hs⟩)
  have hev : (fun r ↦ v + ∫ τ in s..r, g τ) =ᶠ[𝓝[Ici s] t] fun r ↦ linEvol A r s v := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (linEvol_eq_add_integral hA_loc (hs.trans (mem_Ici.mp hr)) hs v).symm
  have hpt : v + ∫ τ in s..t, g τ = linEvol A t s v :=
    (linEvol_eq_add_integral hA_loc (hs.trans (mem_Ici.mp ht)) hs v).symm
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hst
  · exact ((intervalIntegral.integral_hasDerivWithinAt_right
      ((intervalIntegrable_iff_integrableOn_Icc_of_le le_rfl).mpr
        ((hg_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc))
      ⟨Ioi s, self_mem_nhdsWithin,
        (hg_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
      ((hg_cont s ht).mono Ioi_subset_Ici_self)).const_add v).congr_of_eventuallyEq hev.symm
      hpt.symm
  · exact ((intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hst.le).mpr
        ((hg_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc))
      ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t hst)
      ((hg_cont.mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds hst))).const_add v
      |>.hasDerivWithinAt).congr_of_eventuallyEq hev.symm hpt.symm

/-- **Global nonuniform asymptotic stability (Carathéodory linear form)** (`\label{DNU}`). -/
def IsCaratheodoryGNUAS {n : ℕ} (A : ℝ → Op n) : Prop :=
  (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : Euc n, ‖x₀‖ < δ →
    ∀ x : ℝ → Euc n, IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
  (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
    IsCaratheodoryForwardSol A t₀ x₀ x → Tendsto x atTop (𝓝 0))

theorem isCaratheodoryGNUAS_def {n : ℕ} (A : ℝ → Op n) : IsCaratheodoryGNUAS A =
    ((∀ t₀ : ℝ, 0 ≤ t₀ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀, ‖x₀‖ < δ →
      ∀ x, IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ x, IsCaratheodoryForwardSol A t₀ x₀ x → Tendsto x atTop (𝓝 0))) :=
  by rfl

@[simp, grind =] theorem isCaratheodoryGNUAS_iff {n : ℕ} {A : ℝ → Op n} : IsCaratheodoryGNUAS A ↔
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀, ‖x₀‖ < δ →
      ∀ x, IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ x, IsCaratheodoryForwardSol A t₀ x₀ x → Tendsto x atTop (𝓝 0)) :=
  by exact Iff.rfl

/-- **Global uniform asymptotic stability (Carathéodory linear form)**. -/
def IsCaratheodoryGUAS {n : ℕ} (A : ℝ → Op n) : Prop :=
  (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ‖x₀‖ < δ →
    ∀ x : ℝ → Euc n, IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
  (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
    IsCaratheodoryForwardSol A t₀ x₀ x → Tendsto x atTop (𝓝 0))

theorem isCaratheodoryGUAS_def {n : ℕ} (A : ℝ → Op n) : IsCaratheodoryGUAS A =
    ((∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀, ‖x₀‖ < δ →
      ∀ x, IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ x, IsCaratheodoryForwardSol A t₀ x₀ x → Tendsto x atTop (𝓝 0))) :=
  by rfl

@[simp, grind =] theorem isCaratheodoryGUAS_iff {n : ℕ} {A : ℝ → Op n} : IsCaratheodoryGUAS A ↔
    (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀, ‖x₀‖ < δ →
      ∀ x, IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ x, IsCaratheodoryForwardSol A t₀ x₀ x → Tendsto x atTop (𝓝 0)) :=
  by exact Iff.rfl

/-- Carathéodory GUAS implies Carathéodory GNUAS. -/
theorem IsCaratheodoryGUAS.isCaratheodoryGNUAS {n : ℕ} {A : ℝ → Op n}
    (h : IsCaratheodoryGUAS A) : IsCaratheodoryGNUAS A :=
  ⟨fun t₀ ht₀ η hη ↦ let ⟨δ, hδ, hb⟩ := h.1 η hη; ⟨δ, hδ, hb t₀ ht₀⟩, h.2⟩

/-- **Karafyllis–Tsinias GNUAS (Carathéodory linear form)**: `IsCaratheodoryGNUAS A` together with
uniform Lagrange boundedness and uniform attractivity on compact sets `[0, T] × closedBall 0 R`. -/
def IsCaratheodoryKarafyllisGNUAS {n : ℕ} (A : ℝ → Op n) : Prop :=
  IsCaratheodoryGNUAS A ∧
  (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ t₀ ∈ Icc 0 T,
    ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ M) ∧
  (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → ∃ S : ℝ, 0 ≤ S ∧ ∀ t₀ ∈ Icc 0 T,
    ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ + S ≤ t → ‖x t‖ < η)

theorem isCaratheodoryKarafyllisGNUAS_def {n : ℕ} (A : ℝ → Op n) :
    IsCaratheodoryKarafyllisGNUAS A = (IsCaratheodoryGNUAS A ∧
      (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ t₀ ∈ Icc 0 T,
        ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ M) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → ∃ S : ℝ, 0 ≤ S ∧ ∀ t₀ ∈ Icc 0 T,
        ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsCaratheodoryForwardSol A t₀ x₀ x →
          ∀ t : ℝ, t₀ + S ≤ t → ‖x t‖ < η)) := by rfl

@[simp, grind =] theorem isCaratheodoryKarafyllisGNUAS_iff {n : ℕ} {A : ℝ → Op n} :
    IsCaratheodoryKarafyllisGNUAS A ↔ IsCaratheodoryGNUAS A ∧
      (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ t₀ ∈ Icc 0 T,
        ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ M) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → ∃ S : ℝ, 0 ≤ S ∧ ∀ t₀ ∈ Icc 0 T,
        ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsCaratheodoryForwardSol A t₀ x₀ x →
          ∀ t : ℝ, t₀ + S ≤ t → ‖x t‖ < η) := by exact Iff.rfl

/-- `IsCaratheodoryKarafyllisGNUAS` implies `IsCaratheodoryGNUAS`. -/
theorem IsCaratheodoryKarafyllisGNUAS.isCaratheodoryGNUAS {n : ℕ} {A : ℝ → Op n}
    (h : IsCaratheodoryKarafyllisGNUAS A) : IsCaratheodoryGNUAS A := h.1

/-- For continuous `A` on `[0, +∞)`, `IsCaratheodoryGNUAS A` implies `IsGNUAS (fun t v ↦ A t v)`. -/
theorem IsCaratheodoryGNUAS.isGNUAS {n : ℕ} {A : ℝ → Op n} (h : IsCaratheodoryGNUAS A)
    (hA : ContinuousOn A (Ici 0)) : IsGNUAS (fun t v ↦ A t v) := by
  have hL : LocallyIntegrableOn A (Ici 0) volume := hA.locallyIntegrableOn measurableSet_Ici
  exact isGNUAS_iff.mpr
    ⟨fun t₀ ht₀ η hη ↦ let ⟨δ, hδ, hb⟩ := h.1 t₀ ht₀ η hη; ⟨δ, hδ, fun x₀ hx₀ x hx t ht ↦
      hb x₀ hx₀ x (hx.isCaratheodoryForwardSol (hL.mono_set (Ici_subset_Ici.mpr ht₀))) t ht⟩,
     fun t₀ ht₀ x₀ x hx ↦
      h.2 t₀ ht₀ x₀ x (hx.isCaratheodoryForwardSol (hL.mono_set (Ici_subset_Ici.mpr ht₀)))⟩

/-- For continuous `A` on `[0, +∞)`, `IsCaratheodoryGUAS A` implies `IsGUAS (fun t v ↦ A t v)`. -/
theorem IsCaratheodoryGUAS.isGUAS {n : ℕ} {A : ℝ → Op n} (h : IsCaratheodoryGUAS A)
    (hA : ContinuousOn A (Ici 0)) : IsGUAS (fun t v ↦ A t v) := by
  have hL : LocallyIntegrableOn A (Ici 0) volume := hA.locallyIntegrableOn measurableSet_Ici
  exact isGUAS_iff.mpr
    ⟨fun η hη ↦ let ⟨δ, hδ, hb⟩ := h.1 η hη; ⟨δ, hδ, fun t₀ ht₀ x₀ hx₀ x hx t ht ↦
      hb t₀ ht₀ x₀ hx₀ x (hx.isCaratheodoryForwardSol (hL.mono_set (Ici_subset_Ici.mpr ht₀)))
        t ht⟩,
     fun t₀ ht₀ x₀ x hx ↦
      h.2 t₀ ht₀ x₀ x (hx.isCaratheodoryForwardSol (hL.mono_set (Ici_subset_Ici.mpr ht₀)))⟩

/-- For continuous `A` on `[0, +∞)`, `IsCaratheodoryKarafyllisGNUAS A` implies
`IsKarafyllisGNUAS (fun t v ↦ A t v)`. -/
theorem IsCaratheodoryKarafyllisGNUAS.isKarafyllisGNUAS {n : ℕ} {A : ℝ → Op n}
    (h : IsCaratheodoryKarafyllisGNUAS A) (hA : ContinuousOn A (Ici 0)) :
    IsKarafyllisGNUAS (fun t v ↦ A t v) := by
  have hL : LocallyIntegrableOn A (Ici 0) volume := hA.locallyIntegrableOn measurableSet_Ici
  exact isKarafyllisGNUAS_iff.mpr ⟨h.isCaratheodoryGNUAS.isGNUAS hA,
    fun T hT R hR ↦ let ⟨M, hM, hb⟩ := h.2.1 T hT R hR; ⟨M, hM, fun t₀ ht₀ x₀ hx₀ x hx t ht ↦
      hb t₀ ht₀ x₀ hx₀ x (hx.isCaratheodoryForwardSol (hL.mono_set (Ici_subset_Ici.mpr ht₀.1)))
        t ht⟩,
    fun T hT R hR η hη ↦ let ⟨S, hS, hb⟩ := h.2.2 T hT R hR η hη
      ⟨S, hS, fun t₀ ht₀ x₀ hx₀ x hx t ht ↦
      hb t₀ ht₀ x₀ hx₀ x (hx.isCaratheodoryForwardSol (hL.mono_set (Ici_subset_Ici.mpr ht₀.1)))
        t ht⟩⟩

/-- Every Carathéodory forward solution of a locally integrable linear system `x' = A(t) x`
coincides with `linEvol A t t₀ x₀` on `[t₀, +∞)` and obeys the NUES exponential bound when
`IsNUESOnWith A (Ici 0) K α ε` holds. -/
theorem norm_caratheodory_le_of_isNUESOnWith {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {K α ε : ℝ}
    (hA_nues : IsNUESOnWith A (Ici 0) K α ε) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x₀ : Euc n}
    {x : ℝ → Euc n} (hx : IsCaratheodoryForwardSol A t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t‖ ≤ K * Real.exp (ε * t₀) * Real.exp (-α * (t - t₀)) * ‖x₀‖ := by
  obtain ⟨_, _, _, _, _, hbnd⟩ := isNUESOnWith_iff.mp hA_nues
  rw [eqOn_linEvol_of_isCaratheodoryForwardSol hA ht₀ hx ht]
  exact ((linEvol A t t₀).le_opNorm x₀).trans <|
    (mul_le_mul_of_nonneg_right (hbnd t (ht₀.trans ht) t₀ ht₀ ht) (norm_nonneg x₀)).trans_eq
      (by rw [show Real.exp (-α * (t - t₀) + ε * t₀) = Real.exp (ε * t₀) *
        Real.exp (-α * (t - t₀)) by rw [← Real.exp_add]; congr 1; ring]; ring)

/-- Every classical forward solution of a locally integrable linear system `x' = A(t) x` coincides
with `linEvol A t t₀ x₀` on `[t₀, +∞)` and obeys the NUES exponential bound when `IsNUESOnWith`
holds. -/
theorem norm_le_of_isNUESOnWith {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {K α ε : ℝ}
    (hA_nues : IsNUESOnWith A (Ici 0) K α ε) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x₀ : Euc n}
    {x : ℝ → Euc n} (hx : IsForwardSol (fun t v ↦ A t v) t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t‖ ≤ K * Real.exp (ε * t₀) * Real.exp (-α * (t - t₀)) * ‖x₀‖ :=
  norm_caratheodory_le_of_isNUESOnWith hA hA_nues ht₀
    (hx.isCaratheodoryForwardSol (hA.mono_set (Ici_subset_Ici.mpr ht₀))) ht

private lemma isCaratheodoryKarafyllisGNUAS_of_exp_bound {n : ℕ} {A : ℝ → Op n} {K α ε : ℝ}
    (hK : 1 ≤ K) (hα : 0 < α) (hε : 0 ≤ ε)
    (hbnd : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
      IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t →
        ‖x t‖ ≤ K * Real.exp (ε * t₀) * Real.exp (-α * (t - t₀)) * ‖x₀‖) :
    IsCaratheodoryKarafyllisGNUAS A := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hU_attr : ∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η →
      ∃ S : ℝ, 0 ≤ S ∧ ∀ t₀ ∈ Icc 0 T, ∀ x₀ : Euc n, ‖x₀‖ ≤ R →
        ∀ x : ℝ → Euc n, IsCaratheodoryForwardSol A t₀ x₀ x →
          ∀ t : ℝ, t₀ + S ≤ t → ‖x t‖ < η := fun T _ R hR η hη ↦ by
    let C : ℝ := K * Real.exp (ε * T) * R + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨max (Real.log (C / η) / α) 0, le_max_right _ 0, fun t₀ ht₀ x₀ hx₀ x hx t ht ↦ ?_⟩
    have hS : Real.log (C / η) / α ≤ t - t₀ := by linarith [le_max_left (Real.log (C / η) / α) 0]
    have hexp_le : Real.exp (-α * (t - t₀)) ≤ η / C := by
      have h1 : Real.log (C / η) ≤ α * (t - t₀) :=
        ((div_le_iff₀ hα).mp hS).trans_eq (mul_comm _ _)
      have h2 : C / η ≤ Real.exp (α * (t - t₀)) := by
        rw [← Real.exp_log (div_pos hC_pos hη)]; exact Real.exp_le_exp.mpr h1
      rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hC_pos, one_mul]
      exact ((div_le_iff₀ hη).mp h2).trans_eq (mul_comm _ _)
    have hpre : K * Real.exp (ε * t₀) * ‖x₀‖ < C := by
      have h1 : K * Real.exp (ε * t₀) * ‖x₀‖ ≤ K * Real.exp (ε * T) * R :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht₀.2 hε)) hK_pos.le) hx₀ (norm_nonneg _) (by positivity)
      linarith
    have hle := hbnd t₀ ht₀.1 x₀ x hx t (by linarith [le_max_right (Real.log (C / η) / α) 0])
    exact (le_trans (by linarith) (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans_lt
      ((mul_lt_mul_of_pos_right hpre (div_pos hη hC_pos)).trans_eq (mul_div_cancel₀ η hC_pos.ne'))
  refine isCaratheodoryKarafyllisGNUAS_iff.mpr ⟨isCaratheodoryGNUAS_iff.mpr ⟨?_, ?_⟩, ?_, hU_attr⟩
  · intro t₀ ht₀ η hη
    have hKe_pos : 0 < K * Real.exp (ε * t₀) := mul_pos hK_pos (Real.exp_pos _)
    refine ⟨η / (K * Real.exp (ε * t₀)), div_pos hη hKe_pos, fun x₀ hx₀ x hx t ht ↦ ?_⟩
    have hexp1 : Real.exp (-α * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (by linarith))
    have h1 := (hbnd t₀ ht₀ x₀ x hx t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hKe_pos.le) (norm_nonneg _))
    rw [mul_one] at h1
    exact h1.trans_lt
      ((mul_lt_mul_of_pos_left hx₀ hKe_pos).trans_eq (mul_div_cancel₀ η hKe_pos.ne'))
  · intro t₀ ht₀ x₀ x hx
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro η hη; obtain ⟨S, _, hS⟩ := hU_attr t₀ ht₀ ‖x₀‖ (norm_nonneg _) η hη
    exact ⟨t₀ + S, fun t ht ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using
        hS t₀ ⟨ht₀, le_rfl⟩ x₀ le_rfl x hx t ht⟩
  · intro T hT R hR
    refine ⟨K * Real.exp (ε * T) * R, by positivity, fun t₀ ht₀ x₀ hx₀ x hx t ht ↦ ?_⟩
    have hexp1 : Real.exp (-α * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (by linarith))
    have h1 := (hbnd t₀ ht₀.1 x₀ x hx t ht).trans
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht₀.2 hε)) hK_pos.le) hexp1 (Real.exp_nonneg _)
        (by positivity)) hx₀ (norm_nonneg _) (by positivity))
    simpa only [mul_one] using h1

/-- **Lemma 2 (`\label{implicanciaglobal}`, Carathéodory Karafyllis–Tsinias GNUAS form)**: if
`x' = A(t) x` is locally integrable and nonuniformly exponentially stable on `[0, +∞)`, then it is
`IsCaratheodoryKarafyllisGNUAS` with `θ(t₀) = e^{ε t₀}` and `β(r, s) = K r e^{-α s}`. -/
theorem isCaratheodoryKarafyllisGNUAS_of_isNUES {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hNUES : IsNUES A) :
    IsCaratheodoryKarafyllisGNUAS A := by
  obtain ⟨K, α, ε, hN⟩ := isNUES_iff.mp hNUES
  obtain ⟨_, hK, hα, hε0, _, _⟩ := isNUESOnWith_iff.mp hN
  exact isCaratheodoryKarafyllisGNUAS_of_exp_bound hK hα hε0 fun t₀ ht₀ x₀ x hx t ht ↦
    norm_caratheodory_le_of_isNUESOnWith hA hN ht₀ hx ht

/-- **Lemma 2 (`\label{implicanciaglobal}`, Carathéodory `IsCaratheodoryGNUAS` form)**: for any
locally integrable `A` on `[0, +∞)`, nonuniform exponential stability implies
`IsCaratheodoryGNUAS A`. -/
theorem isCaratheodoryGNUAS_of_isNUES {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hNUES : IsNUES A) :
    IsCaratheodoryGNUAS A :=
  (isCaratheodoryKarafyllisGNUAS_of_isNUES hA hNUES).isCaratheodoryGNUAS

/-- **Remark 3 (Carathéodory forward direction, `ε = 0`)**: for any locally integrable `A` on
`[0, +∞)`, uniform exponential stability (`ε = 0`) implies `IsCaratheodoryGUAS A` and the `θ ≡ 1`
class-`\mathcal{KL}` bound `K ‖x₀‖ e^{-α(t - t₀)}` on all Carathéodory forward solutions. -/
theorem isCaratheodoryGUAS_of_isNUES_zero {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {K α : ℝ}
    (hUES : IsNUESOnWith A (Ici 0) K α 0) :
    IsCaratheodoryGUAS A ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
        IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t →
          ‖x t‖ ≤ K * ‖x₀‖ * Real.exp (-α * (t - t₀)) := by
  obtain ⟨_, hK, hα, _, _, _⟩ := isNUESOnWith_iff.mp hUES
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hbnd : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
      IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t →
        ‖x t‖ ≤ K * ‖x₀‖ * Real.exp (-α * (t - t₀)) := fun t₀ ht₀ x₀ x hx t ht ↦ by
    have h := norm_caratheodory_le_of_isNUESOnWith hA hUES ht₀ hx ht
    rw [zero_mul, Real.exp_zero, mul_one] at h; linarith
  have hCara := isCaratheodoryKarafyllisGNUAS_of_exp_bound hK hα le_rfl fun t₀ ht₀ x₀ x hx t ht ↦ by
    rw [zero_mul, Real.exp_zero, mul_one]; exact (hbnd t₀ ht₀ x₀ x hx t ht).trans_eq (by ring)
  refine ⟨isCaratheodoryGUAS_iff.mpr ⟨fun η hη ↦ ?_, hCara.isCaratheodoryGNUAS.2⟩, hbnd⟩
  refine ⟨η / K, div_pos hη hK_pos, fun t₀ ht₀ x₀ hx₀ x hx t ht ↦ ?_⟩
  have hexp1 : Real.exp (-α * (t - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (by linarith))
  have h1 := (hbnd t₀ ht₀ x₀ x hx t ht).trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
  rw [mul_one] at h1
  exact h1.trans_lt ((mul_lt_mul_of_pos_left hx₀ hK_pos).trans_eq (mul_div_cancel₀ η hK_pos.ne'))

private noncomputable def jumpNuesA : ℝ → Op 1 :=
  fun t ↦ (if t < 1 then (-1 : ℝ) else (-2 : ℝ)) • ContinuousLinearMap.id ℝ (Euc 1)

private def jumpNuesPhi (t : ℝ) : ℝ := min (-t) (1 - 2 * t)

private lemma jumpNuesA_locallyIntegrableOn : LocallyIntegrableOn jumpNuesA (Ici 0) volume := by
  let idE := ContinuousLinearMap.id ℝ (Euc 1)
  have h_eq : ∀ t : ℝ, jumpNuesA t = (-2 : ℝ) • idE + (Iio (1 : ℝ)).indicator (fun _ ↦ idE) t :=
    fun t ↦ by
      dsimp only [jumpNuesA, idE]
      by_cases ht : t < 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, indicator_of_mem ht]
        ext v : 1; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
        calc (-1 : ℝ) • v = ((-2 : ℝ) + 1) • v := by norm_num
          _ = (-2 : ℝ) • v + v := by rw [add_smul, one_smul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, indicator_of_notMem ht, add_zero]
  intro x _
  refine ⟨Icc 0 (x + 1), by
    rw [← Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith))), ?_⟩
  have h1 : IntegrableOn (fun _ : ℝ ↦ (-2 : ℝ) • idE) (Icc 0 (x + 1)) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h2 : IntegrableOn (fun _ : ℝ ↦ idE) (Icc 0 (x + 1)) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  exact (h1.add (h2.indicator measurableSet_Iio)).congr_fun (fun t _ ↦ (h_eq t).symm)
    measurableSet_Icc

private lemma jumpNuesA_integral_le_one {a b s : ℝ} (hab : a ≤ b) (hb : b ≤ 1) (v : Euc 1) :
    (∫ τ in a..b, jumpNuesA τ (Real.exp (jumpNuesPhi τ - jumpNuesPhi s) • v)) =
      Real.exp (jumpNuesPhi b - jumpNuesPhi s) • v -
        Real.exp (jumpNuesPhi a - jumpNuesPhi s) • v := by
  let c : ℝ := jumpNuesPhi s; let g₁ : ℝ → Euc 1 := fun r ↦ Real.exp (-r - c) • v
  have hint1 : (∫ τ in a..b, (-1 : ℝ) • g₁ τ) = g₁ b - g₁ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ (((hasDerivAt_neg τ).sub_const c).exp.smul_const v).congr_deriv
        (by dsimp only [g₁]; rw [smul_smul]; congr 1; ring))
      (((Real.continuous_exp.comp (continuous_neg.sub continuous_const)).smul continuous_const
        |>.const_smul (-1 : ℝ)).intervalIntegrable a b)
  have h_ae : ∀ᵐ τ ∂volume, τ ∈ uIoc a b →
      jumpNuesA τ (Real.exp (jumpNuesPhi τ - c) • v) = (-1 : ℝ) • g₁ τ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with τ hτ1 hτ
    rw [uIoc_of_le hab] at hτ
    have hlt : τ < 1 := lt_of_le_of_ne (hτ.2.trans hb) hτ1
    dsimp only [jumpNuesA, g₁]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      show jumpNuesPhi τ = -τ from min_eq_left (by linarith), smul_apply,
      ContinuousLinearMap.id_apply]
  rw [intervalIntegral.integral_congr_ae h_ae, hint1]
  dsimp only [g₁, c]
  rw [show jumpNuesPhi a = -a from min_eq_left (by linarith),
    show jumpNuesPhi b = -b from min_eq_left (by linarith)]

private lemma jumpNuesA_integral_ge_one {a b s : ℝ} (hab : a ≤ b) (ha : 1 ≤ a) (v : Euc 1) :
    (∫ τ in a..b, jumpNuesA τ (Real.exp (jumpNuesPhi τ - jumpNuesPhi s) • v)) =
      Real.exp (jumpNuesPhi b - jumpNuesPhi s) • v -
        Real.exp (jumpNuesPhi a - jumpNuesPhi s) • v := by
  let c : ℝ := jumpNuesPhi s; let g₂ : ℝ → Euc 1 := fun r ↦ Real.exp (1 - 2 * r - c) • v
  have hint2 : (∫ τ in a..b, (-2 : ℝ) • g₂ τ) = g₂ b - g₂ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ ((((hasDerivAt_const τ (1 : ℝ)).sub ((hasDerivAt_id' τ).const_mul 2)).sub_const
        c).exp.smul_const v).congr_deriv (by
          dsimp only [g₂]; rw [smul_smul]; congr 1; simp only [Pi.sub_apply]; ring))
      (((Real.continuous_exp.comp ((continuous_const.sub (continuous_const.mul continuous_id)).sub
        continuous_const)).smul continuous_const |>.const_smul (-2 : ℝ)).intervalIntegrable a b)
  have h_ae : ∀ᵐ τ ∂volume, τ ∈ uIoc a b →
      jumpNuesA τ (Real.exp (jumpNuesPhi τ - c) • v) = (-2 : ℝ) • g₂ τ :=
    Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le hab] at hτ
      dsimp only [jumpNuesA, g₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (ha.trans hτ.1.le)),
        show jumpNuesPhi τ = 1 - 2 * τ from min_eq_right (by linarith [ha.trans hτ.1.le]),
        smul_apply, ContinuousLinearMap.id_apply]
  rw [intervalIntegral.integral_congr_ae h_ae, hint2]
  dsimp only [g₂, c]
  rw [show jumpNuesPhi a = 1 - 2 * a from min_eq_right (by linarith),
    show jumpNuesPhi b = 1 - 2 * b from min_eq_right (by linarith)]

private lemma jumpNuesA_linEvol {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (v : Euc 1) :
    linEvol jumpNuesA t s v = Real.exp (jumpNuesPhi t - jumpNuesPhi s) • v := by
  let y : ℝ → Euc 1 := fun r ↦ Real.exp (jumpNuesPhi r - jumpNuesPhi s) • v
  have hy_cont : Continuous y := (Real.continuous_exp.comp ((continuous_neg.min
    (continuous_const.sub (continuous_const.mul continuous_id))).sub continuous_const)).smul
    continuous_const
  have hy_sol : IsCaratheodoryForwardSol jumpNuesA s v y := by
    refine isCaratheodoryForwardSol_iff.mpr ⟨by simp [y], fun r hr ↦ ⟨hy_cont.continuousOn, ?_⟩⟩
    have hint : ∫ τ in s..r, jumpNuesA τ (y τ) = y r - y s := by
      by_cases hr1 : r ≤ 1
      · exact jumpNuesA_integral_le_one hr hr1 v
      · by_cases hs1 : 1 ≤ s
        · exact jumpNuesA_integral_ge_one hr hs1 v
        · have hs_lt1 : s < 1 := not_le.mp hs1
          have h1_lt : 1 < r := not_le.mp hr1
          have hA_int := jumpNuesA_locallyIntegrableOn.integrableOn_compact_subset (t := Icc s r)
            (fun _ hτ ↦ hs.trans hτ.1) isCompact_Icc
          have hlip : ODE.IsCaratheodoryLipschitzOn (fun τ (w : Euc 1) ↦ jumpNuesA τ w)
              s r (fun τ ↦ ‖jumpNuesA τ‖) := by
            simpa only [add_zero] using ODE.isCaratheodoryLipschitzOn_linear hr
              hA_int.aestronglyMeasurable hA_int.norm integrableOn_zero
          have hAy_int := hlip.integrableOn_comp hy_cont.continuousOn
          rw [← intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt1.le).mpr
              (hAy_int.mono_set (Icc_subset_Icc_right h1_lt.le)))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le h1_lt.le).mpr
              (hAy_int.mono_set (Icc_subset_Icc_left hs_lt1.le))),
            jumpNuesA_integral_le_one hs_lt1.le le_rfl v,
            jumpNuesA_integral_ge_one h1_lt.le le_rfl v]
          dsimp only [y]; abel
    rw [hint]; simp [y]
  exact (eqOn_linEvol_of_isCaratheodoryForwardSol jumpNuesA_locallyIntegrableOn hs hy_sol hst).symm

/-- **Non-vacuity witness for Carathéodory Lemma 2 (`\label{implicanciaglobal}`)**: the piecewise
constant jump operator family `A(t) = -I₁` (`t < 1`), `-2 I₁` (`t ≥ 1`) is locally integrable and
discontinuous on `[0, +∞)`, satisfies `IsNUES A` (hence `IsCaratheodoryKarafyllisGNUAS A`,
`IsCaratheodoryGNUAS A`, and `IsCaratheodoryGUAS A`), and admits nontrivial `x₀ ≠ 0` Carathéodory
trajectories `t ↦ linEvol A t 0 x₀` while admitting no classical `IsForwardSol` from `(0, x₀)`. -/
theorem discontinuous_nues_caratheodory_witness :
    ∃ A : ℝ → Op 1,
      LocallyIntegrableOn A (Ici 0) volume ∧ ¬ ContinuousOn A (Ici 0) ∧ IsNUES A ∧
      IsCaratheodoryKarafyllisGNUAS A ∧ IsCaratheodoryGNUAS A ∧ IsCaratheodoryGUAS A ∧
      ∃ x₀ : Euc 1, x₀ ≠ 0 ∧ IsCaratheodoryForwardSol A 0 x₀ (fun t ↦ linEvol A t 0 x₀) ∧
        (∀ t : ℝ, 0 ≤ t → linEvol A t 0 x₀ ≠ 0) ∧
        ¬ ∃ x : ℝ → Euc 1, IsForwardSol (fun t v ↦ A t v) 0 x₀ x := by
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (· 0) h
  have hNotCont : ¬ ContinuousOn jumpNuesA (Ici 0) := fun hcont ↦ by
    let f : ℝ → ℝ := fun t ↦ (jumpNuesA t e₀) 0
    have hlim : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (ContinuousLinearMap.apply ℝ
        (Euc 1) e₀).continuous).comp_continuousOn hcont |>.continuousAt
          (Ici_mem_nhds one_pos)).tendsto.mono_left nhdsWithin_le_nhds
    have hlt : ∀ᶠ t in 𝓝[<] (1 : ℝ), f t = -1 :=
      eventually_nhdsWithin_of_forall fun t ht ↦ by simp [f, jumpNuesA, e₀, mem_Iio.mp ht]
    rw [show f 1 = -2 by simp [f, jumpNuesA, e₀]] at hlim
    have heq := tendsto_const_nhds_iff.mp (hlim.congr' hlt); norm_num at heq
  have hNUES0 : IsNUESOnWith jumpNuesA (Ici 0) 1 1 0 :=
    isNUESOnWith_iff.mpr ⟨Subset.rfl, le_rfl, zero_lt_one, le_rfl, zero_lt_one,
      fun t _ s hs hst ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg zero_le_one (Real.exp_nonneg _)) fun v ↦ by
          rw [jumpNuesA_linEvol (mem_Ici.mp hs) hst v, norm_smul,
            Real.norm_of_nonneg (Real.exp_nonneg _), zero_mul, add_zero, one_mul]
          have hphi_le : jumpNuesPhi t - jumpNuesPhi s ≤ -1 * (t - s) := by
            dsimp only [jumpNuesPhi]; cases le_total (-t) (1 - 2 * t) <;>
              cases le_total (-s) (1 - 2 * s) <;> simp_all <;> linarith
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hphi_le) (norm_nonneg v)⟩
  have hNUES : IsNUES jumpNuesA := isNUES_iff.mpr ⟨1, 1, 0, hNUES0⟩
  have hCaraK := isCaratheodoryKarafyllisGNUAS_of_isNUES jumpNuesA_locallyIntegrableOn hNUES
  refine ⟨jumpNuesA, jumpNuesA_locallyIntegrableOn, hNotCont, hNUES, hCaraK,
    hCaraK.isCaratheodoryGNUAS,
    (isCaratheodoryGUAS_of_isNUES_zero jumpNuesA_locallyIntegrableOn hNUES0).1, e₀, he₀_ne,
    isCaratheodoryForwardSol_linEvol jumpNuesA_locallyIntegrableOn le_rfl e₀,
    fun t ht ↦ (by
      rw [jumpNuesA_linEvol le_rfl ht e₀]
      exact smul_ne_zero (Real.exp_pos _).ne' he₀_ne), ?_⟩
  rintro ⟨x, hx⟩
  have heq := eqOn_linEvol_of_isCaratheodoryForwardSol jumpNuesA_locallyIntegrableOn le_rfl
    (hx.isCaratheodoryForwardSol jumpNuesA_locallyIntegrableOn)
  have h_Iic : ∀ t ∈ Icc (0 : ℝ) 1, x t = Real.exp (-t) • e₀ := fun t ht ↦ by
    rw [show x t = linEvol jumpNuesA t 0 e₀ from heq ht.1, jumpNuesA_linEvol le_rfl ht.1 e₀]
    dsimp only [jumpNuesPhi]
    rw [min_eq_left (by norm_num : (-0 : ℝ) ≤ 1 - 2 * 0), neg_zero,
      min_eq_left (by linarith [ht.2]), sub_zero]
  have h1_eq : x 1 = Real.exp (-1) • e₀ := h_Iic 1 ⟨zero_le_one, le_rfl⟩
  have hR0 : HasDerivAt x ((-2 : ℝ) • x 1) 1 := by
    simpa [jumpNuesA] using hx.hasDerivAt (by norm_num : (1 : ℝ) ∈ Ioi 0)
  have hL0 : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t) • e₀)
      ((-1 : ℝ) • (Real.exp (-1) • e₀)) (Iic 1) 1 :=
    (((hasDerivAt_neg (1 : ℝ)).exp).smul_const e₀).congr_deriv
      (by rw [smul_smul]; congr 1; ring) |>.hasDerivWithinAt
  have hL : HasDerivWithinAt x ((-1 : ℝ) • x 1) (Iic 1) 1 := by
    rw [h1_eq]; refine hL0.congr_of_eventuallyEq (Filter.eventually_of_mem ?_ h_Iic) h1_eq
    rw [← Ici_inter_Iic]
    exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds one_pos)) self_mem_nhdsWithin
  have hderiv_eq := congrArg (fun L : ℝ →L[ℝ] Euc 1 ↦ L 1)
    ((uniqueDiffWithinAt_Iic (1 : ℝ)).eq hR0.hasDerivWithinAt hL)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hderiv_eq
  have hx1_zero : x 1 = 0 := (smul_eq_zero.mp (by rw [sub_smul, hderiv_eq, sub_self] :
    ((-2 : ℝ) - (-1 : ℝ)) • x 1 = 0)).resolve_left (by norm_num)
  rw [h1_eq] at hx1_zero
  exact he₀_ne ((smul_eq_zero.mp hx1_zero).resolve_left (Real.exp_pos _).ne')

/-- **Lemma 2 (`\label{implicanciaglobal}`, classical Karafyllis–Tsinias GNUAS form)**: if
`x' = A(t) x` is continuous and nonuniformly exponentially stable on `[0, +∞)`, then it is
`IsKarafyllisGNUAS` with `θ(t₀) = e^{ε t₀}` and `β(r, s) = K r e^{-α s}`. -/
theorem isKarafyllisGNUAS_of_isNUES {n : ℕ} {A : ℝ → Op n}
    (hA : ContinuousOn A (Ici 0)) (hNUES : IsNUES A) :
    IsKarafyllisGNUAS (fun t v ↦ A t v) :=
  (isCaratheodoryKarafyllisGNUAS_of_isNUES (hA.locallyIntegrableOn measurableSet_Ici)
    hNUES).isKarafyllisGNUAS hA

/-- **Lemma 2 (`\label{implicanciaglobal}`, classical `IsGNUAS` form)**: continuous nonuniform
exponential stability implies global nonuniform asymptotic stability (`IsGNUAS`). -/
theorem isGNUAS_of_isNUES {n : ℕ} {A : ℝ → Op n}
    (hA : ContinuousOn A (Ici 0)) (hNUES : IsNUES A) :
    IsGNUAS (fun t v ↦ A t v) :=
  (isKarafyllisGNUAS_of_isNUES hA hNUES).isGNUAS

/-- **Remark 3 (classical forward direction, `ε = 0`)**: for continuous `A` on `[0, +∞)`, uniform
exponential stability (`ε = 0`) implies `IsGUAS` and the `θ ≡ 1` class-`\mathcal{KL}` bound
`K ‖x₀‖ e^{-α(t - t₀)}`. -/
theorem isGUAS_of_isNUES_zero {n : ℕ} {A : ℝ → Op n}
    (hA : ContinuousOn A (Ici 0)) {K α : ℝ}
    (hUES : IsNUESOnWith A (Ici 0) K α 0) :
    IsGUAS (fun t v ↦ A t v) ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
        IsForwardSol (fun t v ↦ A t v) t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t →
          ‖x t‖ ≤ K * ‖x₀‖ * Real.exp (-α * (t - t₀)) := by
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume := hA.locallyIntegrableOn measurableSet_Ici
  obtain ⟨hCG, hbnd⟩ := isCaratheodoryGUAS_of_isNUES_zero hA_loc hUES
  exact ⟨hCG.isGUAS hA, fun t₀ ht₀ x₀ x hx t ht ↦
    hbnd t₀ ht₀ x₀ x (hx.isCaratheodoryForwardSol (hA_loc.mono_set (Ici_subset_Ici.mpr ht₀))) t ht⟩

private lemma isNUES_zero_of_linEvol_kl_bound {n : ℕ} {A : ℝ → Op n}
    (hA_loc : LocallyIntegrableOn A (Ici 0) volume) {β : ℝ → ℝ → ℝ} (hβ : IsPaperClassKL β)
    (hlin : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ w : Euc n, ‖linEvol A t s w‖ ≤ β ‖w‖ (t - s)) :
    ∃ K α : ℝ, IsNUESOnWith A (Ici 0) K α 0 := by
  obtain ⟨hβK, hβL⟩ := isPaperClassKL_iff.mp hβ
  have hβ1_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ β 1 u := fun u hu ↦ by
    have h0 := (hβK u hu).1; have hm := (hβK u hu).2 le_rfl zero_le_one zero_le_one; linarith
  have hop_le : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖linEvol A t s‖ ≤ β 1 (t - s) := fun s t hs hst ↦
    ContinuousLinearMap.opNorm_le_bound _ (hβ1_nonneg _ (sub_nonneg.mpr hst)) fun v ↦ by
      by_cases hv : v = 0
      · subst hv; simp
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hw := hlin s t hs hst (‖v‖⁻¹ • v)
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne'] at hw
        have hv_eq : linEvol A t s v = ‖v‖ • linEvol A t s (‖v‖⁻¹ • v) := by
          rw [← map_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
        rw [hv_eq, norm_smul, Real.norm_of_nonneg hv_pos.le, mul_comm ‖v‖]
        exact mul_le_mul_of_nonneg_right hw hv_pos.le
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (hβL 1 zero_le_one).2 (1 / 2) (by norm_num)
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_right T₀ 1)
  have hβT_le : β 1 T ≤ 1 / 2 := by
    have h1 := hT₀ T (le_max_left T₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ1_nonneg T hT_pos.le)] at h1; exact h1.le
  let M : ℝ := max (β 1 0) 1
  have hM1 : 1 ≤ M := le_max_right _ 1
  have hop_M : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖linEvol A t s‖ ≤ M := fun s t hs hst ↦
    (hop_le s t hs hst).trans
      (((hβL 1 zero_le_one).1 le_rfl (sub_nonneg.mpr hst) (sub_nonneg.mpr hst)).trans
        (le_max_left _ 1))
  have hop_step : ∀ (k : ℕ) (s : ℝ), 0 ≤ s →
      ‖linEvol A (s + (k : ℝ) * T) s‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero =>
      intro s hs; simp only [Nat.cast_zero, zero_mul, add_zero, linEvol_self A hs, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      intro s hs
      have hk0 : 0 ≤ s + (k : ℝ) * T := add_nonneg hs (mul_nonneg (Nat.cast_nonneg k) hT_pos.le)
      have h1 := hop_le (s + (k : ℝ) * T) (s + (k : ℝ) * T + T) hk0 (by linarith)
      rw [add_sub_cancel_left] at h1
      rw [show s + ((k + 1 : ℕ) : ℝ) * T = s + (k : ℝ) * T + T by push_cast; ring,
        ← linEvol_comp hA_loc (by linarith) hk0 hs]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul (h1.trans hβT_le) (ih s hs) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  let K : ℝ := 2 * M
  let α : ℝ := Real.log 2 / T
  have hα_pos : 0 < α := div_pos (Real.log_pos one_lt_two) hT_pos
  refine ⟨K, α, isNUESOnWith_iff.mpr ⟨Subset.rfl, by dsimp [K]; linarith, hα_pos, le_rfl, hα_pos,
    ?_⟩⟩
  intro t _ s hs hst
  have hs0 : 0 ≤ s := mem_Ici.mp hs
  let k : ℕ := ⌊(t - s) / T⌋₊
  have hk_le : (k : ℝ) ≤ (t - s) / T := Nat.floor_le (div_nonneg (sub_nonneg.mpr hst) hT_pos.le)
  have hk_lt : (t - s) / T < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsk_le : s + (k : ℝ) * T ≤ t := by linarith [(le_div_iff₀ hT_pos).mp hk_le]
  have hsk0 : 0 ≤ s + (k : ℝ) * T := add_nonneg hs0 (mul_nonneg (Nat.cast_nonneg k) hT_pos.le)
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ 2 * Real.exp (-α * (t - s)) := by
    have hexp_half : (1 / 2 : ℝ) ^ k = Real.exp (-(k : ℝ) * Real.log 2) := by
      rw [one_div, inv_pow]
      nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    have hexp_two : 2 * Real.exp (-α * (t - s)) = Real.exp (Real.log 2 - α * (t - s)) := by
      conv_lhs => rw [neg_mul]
      conv_rhs => rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hexp_half, hexp_two, Real.exp_le_exp]
    have hmul_lt : α * (t - s) < Real.log 2 * ((k : ℝ) + 1) := by
      dsimp only [α]; rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_lt_mul_of_pos_left hk_lt (Real.log_pos one_lt_two)
    linarith
  rw [← linEvol_comp hA_loc (hs0.trans hst) hsk0 hs0]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hop_M _ t hsk0 hsk_le) (hop_step k s hs0) (norm_nonneg _)
      (zero_le_one.trans hM1))).trans <|
    (mul_le_mul_of_nonneg_left hpow_le (zero_le_one.trans hM1)).trans_eq
      (by dsimp only [K]; simp only [zero_mul, add_zero]; ring)

/-- **Remark 3 (Carathéodory converse direction, `ε = 0`)**: for a locally integrable linear system
`x' = A(t) x` on `[0, +∞)`, a uniform (`θ ≡ 1`) class-`\mathcal{KL}` bound on Carathéodory
forward solutions implies uniform exponential stability `∃ K α, IsNUESOnWith A (Ici 0) K α 0`. -/
theorem isNUES_zero_of_caratheodory_kl_bound_const_one {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {β : ℝ → ℝ → ℝ} (hβ : IsPaperClassKL β)
    (hbnd : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
      IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t →
        ‖x t‖ ≤ β ‖x₀‖ (t - t₀)) :
    ∃ K α : ℝ, IsNUESOnWith A (Ici 0) K α 0 :=
  isNUES_zero_of_linEvol_kl_bound hA hβ fun s t hs hst w ↦
    hbnd s hs w (fun τ ↦ linEvol A τ s w) (isCaratheodoryForwardSol_linEvol hA hs w) t hst

/-- **Remark 3 (full Carathéodory `ε = 0` equivalence)**: for a locally integrable linear system
`x' = A(t) x` on `[0, +∞)`, uniform exponential stability (`∃ K α, IsNUESOnWith A (Ici 0) K α 0`)
holds if and only if there exists an `ODE.IsClassKL` comparison function `β` with `θ ≡ 1` bounding
every Carathéodory forward solution by `‖x t‖ ≤ β ‖x₀‖ (t - t₀)`. -/
theorem isNUES_zero_iff_caratheodory_kl_bound_const_one {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) :
    (∃ K α : ℝ, IsNUESOnWith A (Ici 0) K α 0) ↔
      ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
          IsCaratheodoryForwardSol A t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t →
            ‖x t‖ ≤ β ‖x₀‖ (t - t₀) := by
  constructor
  · rintro ⟨K, α, hUES⟩
    obtain ⟨_, hK, hα, _, _, _⟩ := isNUESOnWith_iff.mp hUES
    refine ⟨fun r s ↦ K * r * Real.exp (-α * s),
      ODE.isClassKL_mul_exp (zero_lt_one.trans_le hK) hα, fun t₀ ht₀ x₀ x hx t ht ↦ ?_⟩
    exact (isCaratheodoryGUAS_of_isNUES_zero hA hUES).2 t₀ ht₀ x₀ x hx t ht
  · rintro ⟨β, hβ, hbnd⟩
    exact isNUES_zero_of_caratheodory_kl_bound_const_one hA (isPaperClassKL_of_isClassKL hβ) hbnd

/-- **Remark 3 (classical converse direction, `ε = 0`)**: for a continuous linear system
`x' = A(t) x` on `[0, +∞)`, a uniform (`θ ≡ 1`) class-`\mathcal{KL}` bound
`‖x(t)‖ ≤ β(‖x₀‖, t - t₀)` implies uniform exponential stability
`∃ K α, IsNUESOnWith A (Ici 0) K α 0`. -/
theorem isNUES_zero_of_kl_bound_const_one {n : ℕ} {A : ℝ → Op n}
    (hA : ContinuousOn A (Ici 0)) {β : ℝ → ℝ → ℝ} (hβ : IsPaperClassKL β)
    (hbnd : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
      IsForwardSol (fun t v ↦ A t v) t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t →
        ‖x t‖ ≤ β ‖x₀‖ (t - t₀)) :
    ∃ K α : ℝ, IsNUESOnWith A (Ici 0) K α 0 :=
  isNUES_zero_of_linEvol_kl_bound (hA.locallyIntegrableOn measurableSet_Ici) hβ fun s t hs hst w ↦
    hbnd s hs w (fun τ ↦ linEvol A τ s w) (isForwardSol_linEvol_of_continuousOn hA hs w) t hst

/-- **Remark 3 (full classical `ε = 0` equivalence)**: for a continuous linear system
`x' = A(t) x` on `[0, +∞)`, uniform exponential stability (`∃ K α, IsNUESOnWith A (Ici 0) K α 0`)
holds if and only if there exists an `ODE.IsClassKL` comparison function `β` with `θ ≡ 1` bounding
every classical forward solution by `‖x t‖ ≤ β ‖x₀‖ (t - t₀)`. -/
theorem isNUES_zero_iff_kl_bound_const_one {n : ℕ} {A : ℝ → Op n}
    (hA : ContinuousOn A (Ici 0)) :
    (∃ K α : ℝ, IsNUESOnWith A (Ici 0) K α 0) ↔
      ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
          IsForwardSol (fun t v ↦ A t v) t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t →
            ‖x t‖ ≤ β ‖x₀‖ (t - t₀) := by
  constructor
  · rintro ⟨K, α, hUES⟩
    obtain ⟨_, hK, hα, _, _, _⟩ := isNUESOnWith_iff.mp hUES
    refine ⟨fun r s ↦ K * r * Real.exp (-α * s),
      ODE.isClassKL_mul_exp (zero_lt_one.trans_le hK) hα, fun t₀ ht₀ x₀ x hx t ht ↦ ?_⟩
    exact (isGUAS_of_isNUES_zero hA hUES).2 t₀ ht₀ x₀ x hx t ht
  · rintro ⟨β, hβ, hbnd⟩
    exact isNUES_zero_of_kl_bound_const_one hA (isPaperClassKL_of_isClassKL hβ) hbnd

end ExtensionAndLinearGNUAS

end Papers.arxiv_2108_06416
