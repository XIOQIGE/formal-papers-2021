module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2103_06699.AsymmetricCosine
public import Papers.arxiv_2103_06699.OscillatorFlow
public import Papers.arxiv_2103_06699.TwoTorus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Modified Action-Angle Transformation, Jacobian, and Infinite-Measure Image

This module formalizes in Lean under standard Lean axioms the modified action-angle coordinate
transformation (`\label{eq-polarmod}`), its `2π`-periodicity and covering-wedge injectivity, its
`C¹` regularity and exact Jacobian determinant `4 r_1 r_2`, and infinite Lebesgue measure of images
of covering wedges (`\label{eq-definsiemeE}`) from Subsections 2.2 and 3.2 and Section 4 of
A. Boscaggin, W. Dambrosio, and D. Papini, *Unbounded solutions to a system of coupled asymmetric
oscillators at resonance* (`arXiv:2103.06699v1`). The action-angle ODE system (`\label{thetaI}`)
and Poincaré flow map live in `ActionAngleODE`.

## Main declarations

- `oscillatorEnergy_actionAngleToPhase`: `oscillatorEnergy (a i) (b i) (x i) (y i) = n * (r i)^2`.
- `actionAngleToPhase_add_two_pi_int_mul`, `isPlanarTwoPiPeriodic_actionAngleToPhase`,
  `actionAngleToPhase_eq_of_toTwoTorus_eq`: planar `2π`-periodicity in `θ`.
- `injOn_actionAngleToPhase_coveringWedge`: injectivity on covering wedges for `0 < R`, `Θ < π`.
- `contDiff_actionAngleToPhase`, `continuous_actionAngleToPhase`,
  `differentiable_actionAngleToPhase`, `det_fderiv_actionAngleToPhase_eq`,
  `det_fderiv_actionAngleToPhase`: `C¹` regularity and exact Jacobian `4 r_0 r_1`.
- `measurableSet_coveringWedge`, `volume_coveringWedge_eq_top`,
  `measurableSet_image_coveringWedge`, `volume_image_coveringWedge_eq_top`: measurability and
  infinite Lebesgue measure of phase-space wedge images.

## Source correspondence

- Equation (2.12) (`\label{eq-polarmod}`): `oscillatorEnergy_actionAngleToPhase`,
  `injOn_actionAngleToPhase_coveringWedge`, `det_fderiv_actionAngleToPhase`,
  `volume_image_coveringWedge_eq_top`.
- Unnumbered display (`\label{eq-definsiemeE}`): `volume_coveringWedge_eq_top`,
  `measurableSet_image_coveringWedge`, `volume_image_coveringWedge_eq_top`.
-/

public section

namespace Papers.arxiv_2103_06699

/-! ### 1. Action-angle coordinates: energy, periodicity, injectivity, regularity, and volume -/

private lemma max_mul_zero_of_nonneg {c x : ℝ} (hc : 0 ≤ c) :
    max (c * x) 0 = c * max x 0 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hx), max_eq_right hx, mul_zero]
  · rw [max_eq_left (mul_nonneg hc hx), max_eq_left hx]

/-- Under the resonance condition `IsResonantPair n (a i) (b i)`, the uncoupled oscillator
energy at `(x_i, y_i) = (actionAngleToPhase n a b (θ, r))_i` equals `n * (r i)²` for `r i ≥ 0`.
-/
theorem oscillatorEnergy_actionAngleToPhase
    {n : ℕ} {a b : Fin 2 → ℝ} {i : Fin 2} (h : IsResonantPair n (a i) (b i))
    {θ r : EuclideanSpace ℝ (Fin 2)} (hr : 0 ≤ r i) :
    oscillatorEnergy (a i) (b i) ((actionAngleToPhase n a b (θ, r)).1 i)
      ((actionAngleToPhase n a b (θ, r)).2 i) = (n : ℝ) * (r i) ^ 2 := by
  rw [oscillatorEnergy_def, actionAngleToPhase_fst_apply, actionAngleToPhase_snd_apply]
  set γ := asymmetricGamma n (a i)
  set C := asymmetricCosine n (a i) (b i) (θ i / (n : ℝ))
  set S := asymmetricSine n (a i) (b i) (θ i / (n : ℝ))
  have hγr : 0 ≤ γ * r i := mul_nonneg (asymmetricGamma_pos h.n_pos h.a_pos).le hr
  have hmax_pos : max (γ * r i * C) 0 = (γ * r i) * max C 0 := max_mul_zero_of_nonneg hγr
  have hmax_neg : max (-(γ * r i * C)) 0 = (γ * r i) * max (-C) 0 := by
    rw [show -(γ * r i * C) = (γ * r i) * (-C) by ring]
    exact max_mul_zero_of_nonneg hγr
  rw [hmax_pos, hmax_neg]
  have hE := asymmetricCosine_energy_identity h (θ i / (n : ℝ))
  have hγsq : γ ^ 2 = 2 * (n : ℝ) / a i := asymmetricGamma_sq h.a_pos.le
  have ha_ne : a i ≠ 0 := h.a_pos.ne'
  calc
    (γ * r i * S) ^ 2 / 2 + a i * (γ * r i * max C 0) ^ 2 / 2 +
        b i * (γ * r i * max (-C) 0) ^ 2 / 2
        = (γ ^ 2 * (r i) ^ 2 / 2) * (S ^ 2 + a i * (max C 0) ^ 2 + b i * (max (-C) 0) ^ 2) := by
      ring
    _ = ((2 * (n : ℝ) / a i) * (r i) ^ 2 / 2) * a i := by rw [hγsq, hE]
    _ = (n : ℝ) * (r i) ^ 2 := by field_simp [ha_ne]

/-- Adding integer multiples of `2 * Real.pi` to each angular coordinate leaves
`actionAngleToPhase` unchanged. -/
theorem actionAngleToPhase_add_two_pi_int_mul
    {n : ℕ} (hn : 0 < n) (a b : Fin 2 → ℝ)
    (θ r : EuclideanSpace ℝ (Fin 2)) (k : Fin 2 → ℤ) :
    actionAngleToPhase n a b (WithLp.toLp 2 fun i ↦ θ i + 2 * Real.pi * (k i : ℝ), r) =
      actionAngleToPhase n a b (θ, r) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hshift : ∀ i : Fin 2,
      (θ i + 2 * Real.pi * (k i : ℝ)) / (n : ℝ) =
        θ i / (n : ℝ) + (k i : ℝ) * asymmetricPeriod n := fun i ↦ by
    rw [asymmetricPeriod_def]
    field_simp [hn_ne]
  refine Prod.ext ?_ ?_ <;> ext i
  · simp only [actionAngleToPhase_fst_apply, hshift i]
    exact (asymmetricCosine_periodic n (a i) (b i)).int_mul (k i) (θ i / (n : ℝ)) ▸ rfl
  · simp only [actionAngleToPhase_snd_apply, hshift i]
    exact (asymmetricSine_periodic n (a i) (b i)).int_mul (k i) (θ i / (n : ℝ)) ▸ rfl

/-- The map `θ ↦ actionAngleToPhase n a b (θ, r)` is planar `2π`-periodic in `θ`. -/
theorem isPlanarTwoPiPeriodic_actionAngleToPhase
    {n : ℕ} (hn : 0 < n) (a b : Fin 2 → ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    IsPlanarTwoPiPeriodic (fun θ ↦ actionAngleToPhase n a b (θ, r)) := by
  rw [isPlanarTwoPiPeriodic_iff]
  constructor
  · intro θ
    have heq : θ + (2 * Real.pi) • EuclideanSpace.single 0 (1 : ℝ) =
        WithLp.toLp 2 fun i ↦ θ i + 2 * Real.pi * ((![(1 : ℤ), 0] i) : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [heq]
    exact actionAngleToPhase_add_two_pi_int_mul hn a b θ r ![1, 0]
  · intro θ
    have heq : θ + (2 * Real.pi) • EuclideanSpace.single 1 (1 : ℝ) =
        WithLp.toLp 2 fun i ↦ θ i + 2 * Real.pi * ((![(0 : ℤ), 1] i) : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [heq]
    exact actionAngleToPhase_add_two_pi_int_mul hn a b θ r ![0, 1]

/-- If two angular vectors project to the same point on `TwoTorus`, then `actionAngleToPhase`
takes equal values at `(θ, r)` and `(θ', r)`. -/
theorem actionAngleToPhase_eq_of_toTwoTorus_eq
    {n : ℕ} (hn : 0 < n) (a b : Fin 2 → ℝ)
    {θ θ' : EuclideanSpace ℝ (Fin 2)} (hθ : toTwoTorus θ = toTwoTorus θ')
    (r : EuclideanSpace ℝ (Fin 2)) :
    actionAngleToPhase n a b (θ, r) = actionAngleToPhase n a b (θ', r) :=
  (isPlanarTwoPiPeriodic_actionAngleToPhase hn a b r).eq_of_toTwoTorus_eq hθ

private lemma eq_of_asymmetricCosine_eq_of_asymmetricSine_eq
    {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {s t : ℝ}
    (hC : asymmetricCosine n a b s = asymmetricCosine n a b t)
    (hS : asymmetricSine n a b s = asymmetricSine n a b t)
    (hdist : |s - t| < asymmetricPeriod n) : s = t := by
  set τ := asymmetricPeriod n
  have hτ : 0 < τ := asymmetricPeriod_pos h.n_pos
  set s' := asymmetricModRep n s
  set t' := asymmetricModRep n t
  set ks : ℤ := ⌊(s + τ / 2) / τ⌋
  set kt : ℤ := ⌊(t + τ / 2) / τ⌋
  have hs_Ico : s' ∈ Set.Ico (-(τ / 2)) (τ / 2) := asymmetricModRep_mem_Ico h.n_pos s
  have ht_Ico : t' ∈ Set.Ico (-(τ / 2)) (τ / 2) := asymmetricModRep_mem_Ico h.n_pos t
  have hs_eq : s = s' + (ks : ℝ) * τ := by
    have hdef := asymmetricModRep_def n s
    dsimp [s', ks, τ] at hdef ⊢; linarith
  have ht_eq : t = t' + (kt : ℝ) * τ := by
    have hdef := asymmetricModRep_def n t
    dsimp [t', kt, τ] at hdef ⊢; linarith
  have hCs' : asymmetricCosine n a b s' = asymmetricCosine n a b t' := by
    have hps := (asymmetricCosine_periodic n a b).int_mul ks s'
    have hpt := (asymmetricCosine_periodic n a b).int_mul kt t'
    rw [hs_eq, ht_eq, hps, hpt] at hC
    exact hC
  have hSs' : asymmetricSine n a b s' = asymmetricSine n a b t' := by
    have hps := (asymmetricSine_periodic n a b).int_mul ks s'
    have hpt := (asymmetricSine_periodic n a b).int_mul kt t'
    rw [hs_eq, ht_eq, hps, hpt] at hS
    exact hS
  have hCabs : asymmetricCosine n a b |s'| = asymmetricCosine n a b |t'| := by
    have h1 : asymmetricCosine n a b |s'| = asymmetricCosine n a b s' := by
      rcases le_total 0 s' with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, asymmetricCosine_even h.n_pos]
    have h2 : asymmetricCosine n a b |t'| = asymmetricCosine n a b t' := by
      rcases le_total 0 t' with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, asymmetricCosine_even h.n_pos]
    rw [h1, h2, hCs']
  have habs_eq : |s'| = |t'| :=
    (strictAntiOn_asymmetricCosine_Icc h).injOn
      ⟨abs_nonneg s', abs_le.mpr ⟨hs_Ico.1, hs_Ico.2.le⟩⟩
      ⟨abs_nonneg t', abs_le.mpr ⟨ht_Ico.1, ht_Ico.2.le⟩⟩ hCabs
  have hs't' : s' = t' := by
    rcases abs_eq_abs.mp habs_eq with heq | hneg
    · exact heq
    · have hS0 : asymmetricSine n a b t' = 0 := by
        rw [hneg, asymmetricSine_odd h] at hSs'
        linarith
      have ht'_neg_eq : t' ≠ -(τ / 2) := by
        intro heq
        rw [heq, neg_neg] at hneg
        linarith [hs_Ico.2]
      have ht'_gt : -(τ / 2) < t' := lt_of_le_of_ne ht_Ico.1 ht'_neg_eq.symm
      rcases lt_trichotomy t' 0 with ht_neg | ht_zero | ht_pos
      · have hpos : 0 < -t' := neg_pos.mpr ht_neg
        have hlt : -t' < τ / 2 := by linarith
        have hSneg := asymmetricSine_neg_on_Ioo h ⟨hpos, hlt⟩
        rw [asymmetricSine_odd h] at hSneg
        linarith
      · rw [hneg, ht_zero, neg_zero]
      · exact absurd hS0 (asymmetricSine_neg_on_Ioo h ⟨ht_pos, ht_Ico.2⟩).ne
  have hsub : s - t = ((ks - kt : ℤ) : ℝ) * τ := by
    rw [hs_eq, ht_eq, hs't']; push_cast; ring
  have hk_lt : |(ks - kt : ℤ)| < 1 := by
    have hmul : |((ks - kt : ℤ) : ℝ)| * τ < 1 * τ := by
      calc |((ks - kt : ℤ) : ℝ)| * τ
          = |((ks - kt : ℤ) : ℝ) * τ| := by rw [abs_mul, abs_of_pos hτ]
        _ = |s - t| := by rw [← hsub]
        _ < 1 * τ := by rwa [one_mul]
    have hr : |((ks - kt : ℤ) : ℝ)| < 1 := lt_of_mul_lt_mul_right hmul hτ.le
    exact_mod_cast hr
  have hk_eq : ks = kt := sub_eq_zero.mp (Int.abs_lt_one_iff.mp hk_lt)
  rw [hs_eq, ht_eq, hs't', hk_eq]

/-- The modified action-angle map `actionAngleToPhase n a b` is injective on `coveringWedge ω R Θ
lam η` whenever `0 < R` and `Θ < Real.pi`. -/
theorem injOn_actionAngleToPhase_coveringWedge
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    (ω : EuclideanSpace ℝ (Fin 2)) {R Θ lam η : ℝ}
    (hR : 0 < R) (hΘ : Θ < Real.pi) :
    Set.InjOn (actionAngleToPhase n a b) (coveringWedge ω R Θ lam η) := by
  intro p hp q hq heq
  rw [mem_coveringWedge_iff] at hp hq
  have hp_pos : ∀ i : Fin 2, 0 < p.2 i := fun i ↦ by
    fin_cases i <;> [exact hR.trans_le hp.1; exact hR.trans_le hp.2.1]
  have hq_pos : ∀ i : Fin 2, 0 < q.2 i := fun i ↦ by
    fin_cases i <;> [exact hR.trans_le hq.1; exact hR.trans_le hq.2.1]
  have hr_eq : p.2 = q.2 := by
    ext i
    have hE_p := oscillatorEnergy_actionAngleToPhase (h i) (θ := p.1) (r := p.2) (hp_pos i).le
    have hE_q := oscillatorEnergy_actionAngleToPhase (h i) (θ := q.1) (r := q.2) (hq_pos i).le
    have heq_fst : (actionAngleToPhase n a b p).1 i = (actionAngleToPhase n a b q).1 i :=
      congrArg (fun z ↦ z.1 i) heq
    have heq_snd : (actionAngleToPhase n a b p).2 i = (actionAngleToPhase n a b q).2 i :=
      congrArg (fun z ↦ z.2 i) heq
    rw [heq_fst, heq_snd] at hE_p
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h i).n_pos
    have hsq : p.2 i ^ 2 = q.2 i ^ 2 := mul_left_cancel₀ hn_pos.ne' (hE_p.symm.trans hE_q)
    nlinarith [hp_pos i, hq_pos i]
  have hθ_eq : p.1 = q.1 := by
    ext i
    have heq_fst : (actionAngleToPhase n a b p).1 i = (actionAngleToPhase n a b q).1 i :=
      congrArg (fun z ↦ z.1 i) heq
    have heq_snd : (actionAngleToPhase n a b p).2 i = (actionAngleToPhase n a b q).2 i :=
      congrArg (fun z ↦ z.2 i) heq
    rw [actionAngleToPhase_fst_apply, actionAngleToPhase_fst_apply, hr_eq] at heq_fst
    rw [actionAngleToPhase_snd_apply, actionAngleToPhase_snd_apply, hr_eq] at heq_snd
    have hγq : asymmetricGamma n (a i) * q.2 i ≠ 0 :=
      mul_ne_zero (asymmetricGamma_pos (h i).n_pos (h i).a_pos).ne' (hq_pos i).ne'
    have hC : asymmetricCosine n (a i) (b i) (p.1 i / (n : ℝ)) =
        asymmetricCosine n (a i) (b i) (q.1 i / (n : ℝ)) :=
      mul_left_cancel₀ hγq heq_fst
    have hS : asymmetricSine n (a i) (b i) (p.1 i / (n : ℝ)) =
        asymmetricSine n (a i) (b i) (q.1 i / (n : ℝ)) :=
      mul_left_cancel₀ hγq heq_snd
    have hp_coord : |p.1 i - ω i| ≤ Θ := by
      calc |p.1 i - ω i| = ‖(p.1 - ω) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖p.1 - ω‖ := PiLp.norm_apply_le (p.1 - ω) i
        _ ≤ Θ := hp.2.2.2.2
    have hq_coord : |q.1 i - ω i| ≤ Θ := by
      calc |q.1 i - ω i| = ‖(q.1 - ω) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖q.1 - ω‖ := PiLp.norm_apply_le (q.1 - ω) i
        _ ≤ Θ := hq.2.2.2.2
    have hpq_lt : |p.1 i - q.1 i| < 2 * Real.pi := by
      have htri : |p.1 i - q.1 i| ≤ |p.1 i - ω i| + |q.1 i - ω i| := by
        rw [show p.1 i - q.1 i = (p.1 i - ω i) - (q.1 i - ω i) by ring]
        exact abs_sub _ _
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h i).n_pos
    have hdiv_lt : |p.1 i / (n : ℝ) - q.1 i / (n : ℝ)| < asymmetricPeriod n := by
      rw [← sub_div, abs_div, abs_of_pos hn_pos, asymmetricPeriod_def]
      exact div_lt_div_of_pos_right hpq_lt hn_pos
    have hdiv_eq := eq_of_asymmetricCosine_eq_of_asymmetricSine_eq (h i) hC hS hdiv_lt
    exact div_left_inj₀ hn_pos.ne' |>.mp hdiv_eq
  exact Prod.ext hθ_eq hr_eq

private def phaseToBlocks :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun p := ((p.1 0, p.2 0), (p.1 1, p.2 1))
  invFun x := (WithLp.toLp 2 ![x.1.1, x.2.1], WithLp.toLp 2 ![x.1.2, x.2.2])
  left_inv p := by
    ext i <;> fin_cases i <;> rfl
  right_inv x := by
    ext <;> rfl
  map_add' p q := by
    ext <;> rfl
  map_smul' c p := by
    ext <;> rfl
  continuous_toFun := by
    have h10 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
    have h20 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
    have h11 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
    have h21 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
    exact (h10.prodMk h20).prodMk (h11.prodMk h21)
  continuous_invFun := by
    have h1 : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
        WithLp.toLp 2 ![x.1.1, x.2.1] := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_fst.comp continuous_snd
    have h2 : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
        WithLp.toLp 2 ![x.1.2, x.2.2] := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd.comp continuous_snd
    exact h1.prodMk h2

private noncomputable def blockActionAngle (n : ℕ) (a b : Fin 2 → ℝ) (i : Fin 2)
    (x : ℝ × ℝ) : ℝ × ℝ :=
  (asymmetricGamma n (a i) * x.2 * asymmetricCosine n (a i) (b i) (x.1 / (n : ℝ)),
   asymmetricGamma n (a i) * x.2 * asymmetricSine n (a i) (b i) (x.1 / (n : ℝ)))

private lemma actionAngleToPhase_eq_conj (n : ℕ) (a b : Fin 2 → ℝ) :
    actionAngleToPhase n a b =
      fun p ↦ phaseToBlocks.symm
        (Prod.map (blockActionAngle n a b 0) (blockActionAngle n a b 1) (phaseToBlocks p)) := by
  funext p
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    · simp only [actionAngleToPhase_fst_apply, actionAngleToPhase_snd_apply]
      rfl

/-- The coordinate map `actionAngleToPhase n a b` is `C¹` on `ℝ² × ℝ²` whenever `∀ i,
IsResonantPair n (a i) (b i)`. -/
theorem contDiff_actionAngleToPhase
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i)) :
    ContDiff ℝ 1 (actionAngleToPhase n a b) := by
  rw [actionAngleToPhase_eq_conj]
  have hblock : ∀ i : Fin 2, ContDiff ℝ 1 (blockActionAngle n a b i) := fun i ↦ by
    have harg : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ x.1 / (n : ℝ)) :=
      contDiff_fst.div_const (n : ℝ)
    have hC : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ asymmetricCosine n (a i) (b i) (x.1 / (n : ℝ))) :=
      ((contDiff_asymmetricCosine (h i)).of_le (by norm_num)).comp harg
    have hS : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ asymmetricSine n (a i) (b i) (x.1 / (n : ℝ))) :=
      (contDiff_asymmetricSine (h i)).comp harg
    have hγr : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ asymmetricGamma n (a i) * x.2) :=
      contDiff_const.mul contDiff_snd
    exact (hγr.mul hC).prodMk (hγr.mul hS)
  have hprod : ContDiff ℝ 1 (Prod.map (blockActionAngle n a b 0) (blockActionAngle n a b 1)) :=
    (hblock 0).prodMap (hblock 1)
  exact ((phaseToBlocks.symm.contDiff.of_le le_top).comp hprod).comp
    (phaseToBlocks.contDiff.of_le le_top)

/-- Continuity of `actionAngleToPhase n a b`. -/
theorem continuous_actionAngleToPhase
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i)) :
    Continuous (actionAngleToPhase n a b) :=
  (contDiff_actionAngleToPhase h).continuous

/-- Differentiability of `actionAngleToPhase n a b`. -/
theorem differentiable_actionAngleToPhase
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i)) :
    Differentiable ℝ (actionAngleToPhase n a b) :=
  (contDiff_actionAngleToPhase h).differentiable one_ne_zero

private noncomputable def blockActionAngleDeriv (n : ℕ) (a b : Fin 2 → ℝ) (i : Fin 2)
    (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  let γ := asymmetricGamma n (a i)
  let C := asymmetricCosine n (a i) (b i) (x.1 / (n : ℝ))
  let S := asymmetricSine n (a i) (b i) (x.1 / (n : ℝ))
  let S' := deriv (asymmetricSine n (a i) (b i)) (x.1 / (n : ℝ))
  let c11 := γ * x.2 * S / (n : ℝ)
  let c12 := γ * C
  let c21 := γ * x.2 * S' / (n : ℝ)
  let c22 := γ * S
  (c11 • ContinuousLinearMap.fst ℝ ℝ ℝ + c12 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c21 • ContinuousLinearMap.fst ℝ ℝ ℝ + c22 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_blockActionAngle
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    (i : Fin 2) (x : ℝ × ℝ) :
    HasFDerivAt (blockActionAngle n a b i) (blockActionAngleDeriv n a b i x) x := by
  have harg : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1 / (n : ℝ))
      (((n : ℝ)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    simpa [div_eq_inv_mul] using
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul ((n : ℝ)⁻¹)
  have hC : HasFDerivAt (fun y : ℝ × ℝ ↦ asymmetricCosine n (a i) (b i) (y.1 / (n : ℝ)))
      ((asymmetricSine n (a i) (b i) (x.1 / (n : ℝ)) * (n : ℝ)⁻¹) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    simpa [Function.comp_def, smul_smul] using
      (hasDerivAt_asymmetricCosine (h i) (x.1 / (n : ℝ))).comp_hasFDerivAt x harg
  have hS : HasFDerivAt (fun y : ℝ × ℝ ↦ asymmetricSine n (a i) (b i) (y.1 / (n : ℝ)))
      ((deriv (asymmetricSine n (a i) (b i)) (x.1 / (n : ℝ)) * (n : ℝ)⁻¹) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    have hs_deriv :=
      (hasDerivAt_asymmetricSine (h i) (x.1 / (n : ℝ))).differentiableAt.hasDerivAt
    simpa [Function.comp_def, smul_smul] using hs_deriv.comp_hasFDerivAt x harg
  have hγr : HasFDerivAt (fun y : ℝ × ℝ ↦ asymmetricGamma n (a i) * y.2)
      ((asymmetricGamma n (a i)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (asymmetricGamma n (a i))
  have h1 := hγr.mul hC
  have h2 := hγr.mul hS
  refine (h1.prodMk h2).congr_fderiv ?_
  ext <;> simp [blockActionAngleDeriv, div_eq_inv_mul] <;> ring

private def pairToFinTwo : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x.1, x.2]
  invFun v := (v 0, v 1)
  left_inv x := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

private lemma pairToFinTwo_apply (x : ℝ × ℝ) (k : Fin 2) :
    pairToFinTwo x k = ![x.1, x.2] k := rfl

private lemma pairToFinTwo_symm_apply (v : Fin 2 → ℝ) :
    pairToFinTwo.symm v = (v 0, v 1) := rfl

private lemma det_blockActionAngleDeriv
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    (i : Fin 2) (x : ℝ × ℝ) :
    LinearMap.det ((blockActionAngleDeriv n a b i x : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
      ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 2 * x.2 := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (blockActionAngleDeriv n a b i x : ℝ × ℝ →L[ℝ] ℝ × ℝ)
  have hconj := LinearMap.det_conj L pairToFinTwo
  rw [← hconj, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  have h01 : pairToFinTwo.symm (Pi.single 0 1) = (1, 0) := by
    rw [pairToFinTwo_symm_apply]; simp
  have h10 : pairToFinTwo.symm (Pi.single 1 1) = (0, 1) := by
    rw [pairToFinTwo_symm_apply]; simp
  have hM00 : (LinearMap.toMatrix' ((pairToFinTwo : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ∘ₗ
      L ∘ₗ (pairToFinTwo.symm : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ)))) 0 0 =
      asymmetricGamma n (a i) * x.2 * asymmetricSine n (a i) (b i) (x.1 / (n : ℝ)) /
        (n : ℝ) := by
    simp only [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h01,
      pairToFinTwo_apply]
    simp [L, blockActionAngleDeriv]
  have hM01 : (LinearMap.toMatrix' ((pairToFinTwo : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ∘ₗ
      L ∘ₗ (pairToFinTwo.symm : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ)))) 0 1 =
      asymmetricGamma n (a i) * asymmetricCosine n (a i) (b i) (x.1 / (n : ℝ)) := by
    simp only [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h10,
      pairToFinTwo_apply]
    simp [L, blockActionAngleDeriv]
  have hM10 : (LinearMap.toMatrix' ((pairToFinTwo : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ∘ₗ
      L ∘ₗ (pairToFinTwo.symm : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ)))) 1 0 =
      asymmetricGamma n (a i) * x.2 *
        deriv (asymmetricSine n (a i) (b i)) (x.1 / (n : ℝ)) / (n : ℝ) := by
    simp only [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h01,
      pairToFinTwo_apply]
    simp [L, blockActionAngleDeriv]
  have hM11 : (LinearMap.toMatrix' ((pairToFinTwo : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ∘ₗ
      L ∘ₗ (pairToFinTwo.symm : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ)))) 1 1 =
      asymmetricGamma n (a i) * asymmetricSine n (a i) (b i) (x.1 / (n : ℝ)) := by
    simp only [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h10,
      pairToFinTwo_apply]
    simp [L, blockActionAngleDeriv]
  rw [hM00, hM01, hM10, hM11]
  have hwr := asymmetricCosine_wronskian (h i) (x.1 / (n : ℝ))
  have hγsq := asymmetricGamma_sq (h i).a_pos.le (n := n)
  have ha_ne : a i ≠ 0 := (h i).a_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h i).n_pos.ne'
  calc
    (asymmetricGamma n (a i) * x.2 * asymmetricSine n (a i) (b i) (x.1 / (n : ℝ)) / (n : ℝ)) *
        (asymmetricGamma n (a i) * asymmetricSine n (a i) (b i) (x.1 / (n : ℝ))) -
      (asymmetricGamma n (a i) * asymmetricCosine n (a i) (b i) (x.1 / (n : ℝ))) *
        (asymmetricGamma n (a i) * x.2 *
          deriv (asymmetricSine n (a i) (b i)) (x.1 / (n : ℝ)) / (n : ℝ))
        = (asymmetricGamma n (a i) ^ 2 * x.2 / (n : ℝ)) *
          (asymmetricSine n (a i) (b i) (x.1 / (n : ℝ)) ^ 2 -
            asymmetricCosine n (a i) (b i) (x.1 / (n : ℝ)) *
              deriv (asymmetricSine n (a i) (b i)) (x.1 / (n : ℝ))) := by ring
    _ = ((2 * (n : ℝ) / a i) * x.2 / (n : ℝ)) * a i := by rw [hγsq, hwr]
    _ = 2 * x.2 := by field_simp [ha_ne, hn_ne]

/-- Exact signed Jacobian determinant of `actionAngleToPhase n a b` at `p = (θ, r)`. -/
theorem det_fderiv_actionAngleToPhase_eq
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (actionAngleToPhase n a b) p).det = 4 * (p.2 0 * p.2 1) := by
  have h0 := hasFDerivAt_blockActionAngle h 0 (phaseToBlocks p).1
  have h1 := hasFDerivAt_blockActionAngle h 1 (phaseToBlocks p).2
  have hprod : HasFDerivAt (Prod.map (blockActionAngle n a b 0) (blockActionAngle n a b 1))
      ((blockActionAngleDeriv n a b 0 (phaseToBlocks p).1).prodMap
        (blockActionAngleDeriv n a b 1 (phaseToBlocks p).2))
      (phaseToBlocks p) := HasFDerivAt.prodMap (p := phaseToBlocks p) h0 h1
  have hcomp : HasFDerivAt (actionAngleToPhase n a b)
      (phaseToBlocks.symm.toContinuousLinearMap.comp
        (((blockActionAngleDeriv n a b 0 (phaseToBlocks p).1).prodMap
          (blockActionAngleDeriv n a b 1 (phaseToBlocks p).2)).comp
          phaseToBlocks.toContinuousLinearMap)) p := by
    rw [actionAngleToPhase_eq_conj]
    have hcomp1 : HasFDerivAt (fun q ↦ Prod.map (blockActionAngle n a b 0)
        (blockActionAngle n a b 1) (phaseToBlocks q))
        (((blockActionAngleDeriv n a b 0 (phaseToBlocks p).1).prodMap
          (blockActionAngleDeriv n a b 1 (phaseToBlocks p).2)).comp
          phaseToBlocks.toContinuousLinearMap) p :=
      hprod.comp p phaseToBlocks.hasFDerivAt
    exact phaseToBlocks.symm.toContinuousLinearMap.hasFDerivAt.comp p hcomp1
  rw [hcomp.fderiv]
  change LinearMap.det ((phaseToBlocks.symm : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] _) ∘ₗ
    ((blockActionAngleDeriv n a b 0 (phaseToBlocks p).1 : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).prodMap
      (blockActionAngleDeriv n a b 1 (phaseToBlocks p).2 : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) ∘ₗ
    phaseToBlocks.symm.toLinearEquiv.symm.toLinearMap) = 4 * (p.2 0 * p.2 1)
  rw [LinearMap.det_conj _ phaseToBlocks.symm.toLinearEquiv,
    LinearMap.det_prodMap, det_blockActionAngleDeriv h 0 _, det_blockActionAngleDeriv h 1 _]
  change (2 * p.2 0) * (2 * p.2 1) = 4 * (p.2 0 * p.2 1)
  ring

/-- Absolute Jacobian determinant `|(fderiv ℝ (actionAngleToPhase n a b) (θ, r)).det| =
4 * |r 0 * r 1|`. -/
theorem det_fderiv_actionAngleToPhase
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    (θ r : EuclideanSpace ℝ (Fin 2)) :
    |(fderiv ℝ (actionAngleToPhase n a b) (θ, r)).det| = 4 * |r 0 * r 1| := by
  rw [det_fderiv_actionAngleToPhase_eq h (θ, r), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- Measurability of `coveringWedge ω R Θ lam η`. -/
theorem measurableSet_coveringWedge
    (ω : EuclideanSpace ℝ (Fin 2)) (R Θ lam η : ℝ) :
    MeasurableSet (coveringWedge ω R Θ lam η) := by
  rw [coveringWedge_def]
  have hr0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (p.2 0 : ℝ) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_snd
  have hr1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (p.2 1 : ℝ) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_snd
  have hθ : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.1 - ω‖ :=
    (continuous_fst.sub continuous_const).norm.measurable
  have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      R ≤ p.2 0} := measurableSet_le measurable_const hr0
  have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      R ≤ p.2 1} := measurableSet_le measurable_const hr1
  have h3 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      lam - η ≤ p.2 0 / p.2 1} := measurableSet_le measurable_const (hr0.div hr1)
  have h4 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      p.2 0 / p.2 1 ≤ lam + η} := measurableSet_le (hr0.div hr1) measurable_const
  have h5 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      ‖p.1 - ω‖ ≤ Θ} := measurableSet_le hθ measurable_const
  refine ((((h1.inter h2).inter h3).inter h4).inter h5).congr ?_
  ext p
  simp [Set.mem_inter_iff, and_assoc]

/-- The flat covering wedge `coveringWedge ω R Θ lam η` has infinite Lebesgue measure whenever
`0 < R`, `0 < Θ`, `0 < lam`, `0 < η`, and `η < lam`. -/
theorem volume_coveringWedge_eq_top
    (ω : EuclideanSpace ℝ (Fin 2)) {R Θ lam η : ℝ}
    (hR : 0 < R) (hΘ : 0 < Θ) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < lam) :
    MeasureTheory.volume (coveringWedge ω R Θ lam η) = ⊤ := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall ω Θ
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    {r | R ≤ r 0 ∧ R ≤ r 1 ∧ lam - η ≤ r 0 / r 1 ∧ r 0 / r 1 ≤ lam + η}
  have hsub : U ×ˢ V ⊆ coveringWedge ω R Θ lam η := by
    rintro ⟨θ, r⟩ ⟨hθ, hr⟩
    rw [mem_coveringWedge_iff]
    exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2,
      by simpa [U, Metric.mem_closedBall, dist_eq_norm] using hθ⟩
  have hU_pos : 0 < MeasureTheory.volume U :=
    lt_of_lt_of_le (Metric.measure_ball_pos MeasureTheory.volume ω hΘ)
      (MeasureTheory.measure_mono Metric.ball_subset_closedBall)
  have hV_top : MeasureTheory.volume V = ⊤ := by
    let T : ℝ := max (max R (R / (lam - η))) ((lam - η) / (2 * η)) + 1
    have hlam_sub : 0 < lam - η := sub_pos.mpr hη_lt
    have hT_R : R < T := by
      have : R ≤ max R (R / (lam - η)) := le_max_left _ _
      have : max R (R / (lam - η)) ≤ max (max R (R / (lam - η))) ((lam - η) / (2 * η)) :=
        le_max_left _ _
      linarith
    have hT_div : R / (lam - η) < T := by
      have : R / (lam - η) ≤ max R (R / (lam - η)) := le_max_right _ _
      have : max R (R / (lam - η)) ≤ max (max R (R / (lam - η))) ((lam - η) / (2 * η)) :=
        le_max_left _ _
      linarith
    have hT_width : (lam - η) / (2 * η) + 1 ≤ T := by
      have : (lam - η) / (2 * η) ≤ max (max R (R / (lam - η))) ((lam - η) / (2 * η)) :=
        le_max_right _ _
      linarith
    let I : ℕ → Set ℝ := fun k ↦ Set.Ico (T + (k : ℝ)) (T + (k : ℝ) + 1)
    let J : ℕ → Set ℝ := fun k ↦
      Set.Icc ((lam - η) * (T + (k : ℝ) + 1)) ((lam + η) * (T + (k : ℝ)))
    let S : Set (ℝ × ℝ) := ⋃ k : ℕ, J k ×ˢ I k
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))
    have he_mp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
      (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
        (PiLp.volume_preserving_ofLp (Fin 2))
    have hS_sub : S ⊆ e '' V := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hxJ, hxI⟩
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have he_symm : e.symm x = WithLp.toLp 2 ![x.1, x.2] := by
        ext i; fin_cases i <;> rfl
      rw [he_symm]
      change R ≤ (WithLp.toLp 2 ![x.1, x.2]) 0 ∧ R ≤ (WithLp.toLp 2 ![x.1, x.2]) 1 ∧
        lam - η ≤ (WithLp.toLp 2 ![x.1, x.2]) 0 / (WithLp.toLp 2 ![x.1, x.2]) 1 ∧
        (WithLp.toLp 2 ![x.1, x.2]) 0 / (WithLp.toLp 2 ![x.1, x.2]) 1 ≤ lam + η
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx1_pos : 0 < x.2 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith [hR, hT_R, hxI.1]
      have hx1_lt : x.2 < T + (k : ℝ) + 1 := hxI.2
      have hx1_ge : T + (k : ℝ) ≤ x.2 := hxI.1
      have hRT : R < (lam - η) * T := by
        have h := mul_lt_mul_of_pos_left hT_div hlam_sub
        rwa [mul_div_cancel₀ _ hlam_sub.ne'] at h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : (lam - η) * T ≤ (lam - η) * (T + (k : ℝ) + 1) := by
          gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [hxJ.1]
      · linarith [Nat.cast_nonneg (α := ℝ) k]
      · exact (le_div_iff₀ hx1_pos).mpr (le_trans (mul_le_mul_of_nonneg_left hx1_lt.le
          hlam_sub.le) hxJ.1)
      · exact (div_le_iff₀ hx1_pos).mpr (le_trans hxJ.2 (mul_le_mul_of_nonneg_left hx1_ge
          (add_pos hlam hη_pos).le))
    have hdisj : Pairwise fun i j : ℕ ↦ Disjoint (J i ×ˢ I i) (J j ×ˢ I j) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨_, hvi⟩ ⟨_, hvj⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [hvi.2, hvj.1]
      · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [hvj.2, hvi.1]
    have hmeas_JI : ∀ k : ℕ, MeasurableSet (J k ×ˢ I k) := fun k ↦
      measurableSet_Icc.prod measurableSet_Ico
    have hS_vol : MeasureTheory.volume S = ⊤ := by
      rw [MeasureTheory.measure_iUnion hdisj hmeas_JI]
      have hlb : ∀ k : ℕ, ENNReal.ofReal (2 * η) ≤ MeasureTheory.volume (J k ×ˢ I k) := fun k ↦ by
        rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
          Real.volume_Icc, Real.volume_Ico]
        have hI : T + (k : ℝ) + 1 - (T + (k : ℝ)) = 1 := by ring
        rw [hI, ENNReal.ofReal_one, mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hmul_T : (lam - η) + 2 * η ≤ 2 * η * T := by
          have hdiv : ((lam - η) + 2 * η) / (2 * η) ≤ T := by
            have heq : ((lam - η) + 2 * η) / (2 * η) = (lam - η) / (2 * η) + 1 := by
              have h2η : (2 * η) ≠ 0 := by positivity
              field_simp [h2η]
            linarith
          have hmul := (div_le_iff₀ (by positivity : 0 < 2 * η)).mp hdiv
          linarith
        nlinarith
      have htsum_top : (∑' _ : ℕ, ENNReal.ofReal (2 * η)) = ⊤ :=
        ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      exact top_unique (htsum_top ▸ tsum_le_tsum hlb)
    have hV_eq : MeasureTheory.volume V = MeasureTheory.volume (e '' V) := by
      rw [← he_mp.measure_preimage_emb e.measurableEmbedding]
      simp [Set.preimage_image_eq _ e.injective]
    exact top_unique (hV_eq ▸ hS_vol ▸ MeasureTheory.measure_mono hS_sub)
  have hprod_top : MeasureTheory.volume (U ×ˢ V) = ⊤ := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, hV_top,
      ENNReal.mul_top hU_pos.ne']
  exact top_unique (hprod_top ▸ MeasureTheory.measure_mono hsub)

/-- Measurability of the phase-space image `actionAngleToPhase n a b '' coveringWedge ω R Θ lam η`.
-/
theorem measurableSet_image_coveringWedge
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    (ω : EuclideanSpace ℝ (Fin 2)) {R Θ lam η : ℝ}
    (hR : 0 < R) (hΘ : Θ < Real.pi) :
    MeasurableSet (actionAngleToPhase n a b '' coveringWedge ω R Θ lam η) :=
  MeasureTheory.measurable_image_of_fderivWithin (measurableSet_coveringWedge ω R Θ lam η)
    (fun p _ ↦ ((differentiable_actionAngleToPhase h) p).hasFDerivAt.hasFDerivWithinAt)
    (injOn_actionAngleToPhase_coveringWedge h ω hR hΘ)

/-- The phase-space image `actionAngleToPhase n a b '' coveringWedge ω R Θ lam η` has infinite
Lebesgue measure whenever `0 < R`, `0 < Θ < Real.pi`, `0 < lam`, `0 < η < lam`. -/
theorem volume_image_coveringWedge_eq_top
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    (ω : EuclideanSpace ℝ (Fin 2)) {R Θ lam η : ℝ}
    (hR : 0 < R) (hΘ_pos : 0 < Θ) (hΘ_lt : Θ < Real.pi)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < lam) :
    MeasureTheory.volume (actionAngleToPhase n a b '' coveringWedge ω R Θ lam η) = ⊤ := by
  have hhaar : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have hvol_eq := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
    MeasureTheory.volume (measurableSet_coveringWedge ω R Θ lam η)
    (fun p _ ↦ ((differentiable_actionAngleToPhase h) p).hasFDerivAt.hasFDerivWithinAt)
    (injOn_actionAngleToPhase_coveringWedge h ω hR hΘ_lt)
  rw [← hvol_eq]
  have hbound : ∀ p ∈ coveringWedge ω R Θ lam η,
      ENNReal.ofReal (4 * R ^ 2) ≤
        ENNReal.ofReal |(fderiv ℝ (actionAngleToPhase n a b) p).det| := by
    intro p hp
    rw [mem_coveringWedge_iff] at hp
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Prod.eta p, det_fderiv_actionAngleToPhase h p.1 p.2]
    have h0 : R ≤ |p.2 0| := hp.1.trans (le_abs_self _)
    have h1 : R ≤ |p.2 1| := hp.2.1.trans (le_abs_self _)
    rw [abs_mul]
    nlinarith [sq_nonneg R]
  have hlint :
      ENNReal.ofReal (4 * R ^ 2) * MeasureTheory.volume (coveringWedge ω R Θ lam η) ≤
        ∫⁻ p in coveringWedge ω R Θ lam η,
          ENNReal.ofReal |(fderiv ℝ (actionAngleToPhase n a b) p).det| := by
    calc
      ENNReal.ofReal (4 * R ^ 2) * MeasureTheory.volume (coveringWedge ω R Θ lam η)
          = ∫⁻ _ in coveringWedge ω R Θ lam η, ENNReal.ofReal (4 * R ^ 2) := by
        rw [MeasureTheory.setLIntegral_const]
      _ ≤ ∫⁻ p in coveringWedge ω R Θ lam η,
            ENNReal.ofReal |(fderiv ℝ (actionAngleToPhase n a b) p).det| :=
        MeasureTheory.setLIntegral_mono' (measurableSet_coveringWedge ω R Θ lam η) hbound
  rw [volume_coveringWedge_eq_top ω hR hΘ_pos hlam hη_pos hη_lt,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlint
  exact top_unique hlint

end Papers.arxiv_2103_06699

end
