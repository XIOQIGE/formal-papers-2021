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

public import Papers.arxiv_2103_06699.AsymmetricCosine
public import Papers.arxiv_2103_06699.OscillatorFlow
public import Papers.arxiv_2103_06699.ActionAngleMap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Action-Angle ODE System, Well-Posedness on `[0, 2π]`, and Poincaré Flow Map

This module formalizes in Lean under standard Lean axioms the transformed first-order action-angle
ODE system (`\label{thetaI}`), local existence and uniqueness on `[0, 2π]` at large radii, the
Poincaré time-`2π` flow map `poincareFlowMap`, its forward and backward iteration identities, and
conjugation with `actionAngleToPhase` from Subsections 2.2 and Section 4 of A. Boscaggin,
W. Dambrosio, and D. Papini, *Unbounded solutions to a system of coupled asymmetric oscillators at
resonance* (`arXiv:2103.06699v1`).

## Main declarations

- `actionAngleRHS` (`_def`, `_fst_apply`, `_snd_apply`): right-hand side of `\eqref{thetaI}`.
- `hasDerivAt_actionAngleToPhase_of_hasDerivAt_actionAngleRHS`,
  `isCoupledAsymmetricOscillatorSolOn_actionAngleToPhase`: differential conjugation.
- `actionAngleRHS_add_two_pi_int_mul`, `exists_actionAngleODE_Icc`, `eqOn_Icc_actionAngleODE`:
  `2π`-periodicity, existence, and uniqueness of action-angle ODE trajectories on `[0, 2π]`.
- `poincareFlowMap` (`_def`, `_eq_of_sol`, `_spec`, `_iterate`, `_neg_iterate`),
  `eqOn_Icc_of_actionAngleODE`, `poincareFlowMap_actionAngleToPhase`: Poincaré map and conjugation.

## Source correspondence

- Equation (2.13) (`\label{thetaI}`): `actionAngleRHS`,
  `isCoupledAsymmetricOscillatorSolOn_actionAngleToPhase`, `exists_actionAngleODE_Icc`.
- Section 2.2 & Section 4 (`\label{teo-main}`): `poincareFlowMap`, `poincareFlowMap_iterate`,
  `poincareFlowMap_neg_iterate`, `poincareFlowMap_actionAngleToPhase`.
-/

public section

namespace Papers.arxiv_2103_06699

open scoped NNReal

/-! ### 1. Action-angle ODE system and differential conjugation -/

private lemma max_mul_zero_of_nonneg' {c x : ℝ} (hc : 0 ≤ c) :
    max (c * x) 0 = c * max x 0 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hx), max_eq_right hx, mul_zero]
  · rw [max_eq_left (mul_nonneg hc hx), max_eq_left hx]

/-- Right-hand side of the first-order action-angle ODE system `\eqref{thetaI}` on
`ℝ² × ℝ²`. -/
noncomputable def actionAngleRHS
    (n : ℕ) (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 fun i ↦
      (n : ℝ) -
        (asymmetricGamma n (a i) / (2 * q.2 i)) *
          asymmetricCosine n (a i) (b i) (q.1 i / (n : ℝ)) *
          (p i t - φ i (asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
            asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ)))),
   WithLp.toLp 2 fun i ↦
      (asymmetricGamma n (a i) / (2 * (n : ℝ))) *
        asymmetricSine n (a i) (b i) (q.1 i / (n : ℝ)) *
        (p i t - φ i (asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
          asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ)))))

/-- Definitional expansion of `actionAngleRHS`. -/
theorem actionAngleRHS_def
    (n : ℕ) (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    actionAngleRHS n a b φ p t q =
      (WithLp.toLp 2 fun i ↦
          (n : ℝ) -
            (asymmetricGamma n (a i) / (2 * q.2 i)) *
              asymmetricCosine n (a i) (b i) (q.1 i / (n : ℝ)) *
              (p i t - φ i (asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
                asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ)))),
       WithLp.toLp 2 fun i ↦
          (asymmetricGamma n (a i) / (2 * (n : ℝ))) *
            asymmetricSine n (a i) (b i) (q.1 i / (n : ℝ)) *
            (p i t - φ i (asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
              asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ))))) :=
  by rfl

/-- Angular component `θ̇_i` of `actionAngleRHS`. -/
@[simp, grind =]
theorem actionAngleRHS_fst_apply
    (n : ℕ) (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (actionAngleRHS n a b φ p t q).1 i =
      (n : ℝ) -
        (asymmetricGamma n (a i) / (2 * q.2 i)) *
          asymmetricCosine n (a i) (b i) (q.1 i / (n : ℝ)) *
          (p i t - φ i (asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
            asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ)))) :=
  by rfl

/-- Radial component `ṙ_i` of `actionAngleRHS`. -/
@[simp, grind =]
theorem actionAngleRHS_snd_apply
    (n : ℕ) (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (actionAngleRHS n a b φ p t q).2 i =
      (asymmetricGamma n (a i) / (2 * (n : ℝ))) *
        asymmetricSine n (a i) (b i) (q.1 i / (n : ℝ)) *
        (p i t - φ i (asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
          asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ)))) :=
  by rfl

/-- `actionAngleRHS` is invariant under shifting angular coordinates by `2π k` (`k : Fin 2 → ℤ`).
-/
theorem actionAngleRHS_add_two_pi_int_mul
    {n : ℕ} (hn : 0 < n) (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (θ r : EuclideanSpace ℝ (Fin 2)) (k : Fin 2 → ℤ) :
    actionAngleRHS n a b φ p t (WithLp.toLp 2 fun i ↦ θ i + 2 * Real.pi * (k i : ℝ), r) =
      actionAngleRHS n a b φ p t (θ, r) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hshift : ∀ i : Fin 2,
      (θ i + 2 * Real.pi * (k i : ℝ)) / (n : ℝ) =
        θ i / (n : ℝ) + (k i : ℝ) * asymmetricPeriod n := fun i ↦ by
    rw [asymmetricPeriod_def]
    field_simp [hn_ne]
  have hC : ∀ i : Fin 2,
      asymmetricCosine n (a i) (b i) ((θ i + 2 * Real.pi * (k i : ℝ)) / (n : ℝ)) =
        asymmetricCosine n (a i) (b i) (θ i / (n : ℝ)) := fun i ↦ by
    rw [hshift i]
    exact (asymmetricCosine_periodic n (a i) (b i)).int_mul (k i) (θ i / (n : ℝ))
  have hS : ∀ i : Fin 2,
      asymmetricSine n (a i) (b i) ((θ i + 2 * Real.pi * (k i : ℝ)) / (n : ℝ)) =
        asymmetricSine n (a i) (b i) (θ i / (n : ℝ)) := fun i ↦ by
    rw [hshift i]
    exact (asymmetricSine_periodic n (a i) (b i)).int_mul (k i) (θ i / (n : ℝ))
  refine Prod.ext ?_ ?_ <;> ext i <;>
    simp only [actionAngleRHS_fst_apply, actionAngleRHS_snd_apply, hC i, hC (i + 1), hS i]

/-- Pointwise differential conjugation: any action-angle trajectory satisfying `actionAngleRHS`
with `0 < r_i` pushes forward under `actionAngleToPhase` to a trajectory solving
`coupledOscillatorRHS`. -/
theorem hasDerivAt_actionAngleToPhase_of_hasDerivAt_actionAngleRHS
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hq : HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t)
    (hr0 : 0 < (q t).2 0) (hr1 : 0 < (q t).2 1) :
    HasDerivAt (fun s ↦ actionAngleToPhase n a b (q s))
      (coupledOscillatorRHS a b φ p t (actionAngleToPhase n a b (q t))) t := by
  have hr_pos : ∀ i : Fin 2, 0 < (q t).2 i := fun i ↦ by fin_cases i <;> [exact hr0; exact hr1]
  have hθ : ∀ i : Fin 2,
      HasDerivAt (fun s ↦ (q s).1 i) ((actionAngleRHS n a b φ p t (q t)).1 i) t := fun i ↦ by
    let p1 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    simpa [p1, Function.comp_def] using p1.hasFDerivAt.comp_hasDerivAt t hq
  have hr : ∀ i : Fin 2,
      HasDerivAt (fun s ↦ (q s).2 i) ((actionAngleRHS n a b φ p t (q t)).2 i) t := fun i ↦ by
    let p2 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    simpa [p2, Function.comp_def] using p2.hasFDerivAt.comp_hasDerivAt t hq
  have hcoord1 : ∀ i : Fin 2,
      HasDerivAt (fun s ↦ (actionAngleToPhase n a b (q s)).1 i)
        ((coupledOscillatorRHS a b φ p t (actionAngleToPhase n a b (q t))).1 i) t := fun i ↦ by
    have hCi : HasDerivAt (fun s ↦ asymmetricCosine n (a i) (b i) ((q s).1 i / (n : ℝ)))
        (asymmetricSine n (a i) (b i) ((q t).1 i / (n : ℝ)) *
          ((actionAngleRHS n a b φ p t (q t)).1 i / (n : ℝ))) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_asymmetricCosine (h i) ((q t).1 i / (n : ℝ))).comp t
          ((hθ i).div_const (n : ℝ))
    have hmul : HasDerivAt (fun s ↦ (asymmetricGamma n (a i) * (q s).2 i) *
        asymmetricCosine n (a i) (b i) ((q s).1 i / (n : ℝ)))
        ((asymmetricGamma n (a i) * (actionAngleRHS n a b φ p t (q t)).2 i) *
          asymmetricCosine n (a i) (b i) ((q t).1 i / (n : ℝ)) +
        (asymmetricGamma n (a i) * (q t).2 i) *
          (asymmetricSine n (a i) (b i) ((q t).1 i / (n : ℝ)) *
            ((actionAngleRHS n a b φ p t (q t)).1 i / (n : ℝ)))) t :=
      ((hr i).const_mul (asymmetricGamma n (a i))).mul hCi
    have heqfn : (fun s ↦ (actionAngleToPhase n a b (q s)).1 i) =
        fun s ↦ (asymmetricGamma n (a i) * (q s).2 i) *
          asymmetricCosine n (a i) (b i) ((q s).1 i / (n : ℝ)) := by
      funext s; exact actionAngleToPhase_fst_apply n a b (q s) i
    rw [heqfn]
    refine hmul.congr_deriv ?_
    rw [coupledOscillatorRHS_fst_apply, actionAngleToPhase_snd_apply,
      actionAngleRHS_fst_apply, actionAngleRHS_snd_apply]
    have hr_ne : (q t).2 i ≠ 0 := (hr_pos i).ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h i).n_pos.ne'
    field_simp [hr_ne, hn_ne]
    ring
  have hcoord2 : ∀ i : Fin 2,
      HasDerivAt (fun s ↦ (actionAngleToPhase n a b (q s)).2 i)
        ((coupledOscillatorRHS a b φ p t (actionAngleToPhase n a b (q t))).2 i) t := fun i ↦ by
    have hSi : HasDerivAt (fun s ↦ asymmetricSine n (a i) (b i) ((q s).1 i / (n : ℝ)))
        (deriv (asymmetricSine n (a i) (b i)) ((q t).1 i / (n : ℝ)) *
          ((actionAngleRHS n a b φ p t (q t)).1 i / (n : ℝ))) t := by
      have hs_d :=
        (hasDerivAt_asymmetricSine (h i) ((q t).1 i / (n : ℝ))).differentiableAt.hasDerivAt
      simpa [Function.comp_def] using hs_d.comp t ((hθ i).div_const (n : ℝ))
    have hmul : HasDerivAt (fun s ↦ (asymmetricGamma n (a i) * (q s).2 i) *
        asymmetricSine n (a i) (b i) ((q s).1 i / (n : ℝ)))
        ((asymmetricGamma n (a i) * (actionAngleRHS n a b φ p t (q t)).2 i) *
          asymmetricSine n (a i) (b i) ((q t).1 i / (n : ℝ)) +
        (asymmetricGamma n (a i) * (q t).2 i) *
          (deriv (asymmetricSine n (a i) (b i)) ((q t).1 i / (n : ℝ)) *
            ((actionAngleRHS n a b φ p t (q t)).1 i / (n : ℝ)))) t :=
      ((hr i).const_mul (asymmetricGamma n (a i))).mul hSi
    have heqfn : (fun s ↦ (actionAngleToPhase n a b (q s)).2 i) =
        fun s ↦ (asymmetricGamma n (a i) * (q s).2 i) *
          asymmetricSine n (a i) (b i) ((q s).1 i / (n : ℝ)) := by
      funext s; exact actionAngleToPhase_snd_apply n a b (q s) i
    rw [heqfn]
    refine hmul.congr_deriv ?_
    rw [coupledOscillatorRHS_snd_apply, actionAngleToPhase_fst_apply,
      actionAngleToPhase_fst_apply, actionAngleRHS_fst_apply, actionAngleRHS_snd_apply]
    set γ := asymmetricGamma n (a i)
    set C := asymmetricCosine n (a i) (b i) ((q t).1 i / (n : ℝ))
    set S := asymmetricSine n (a i) (b i) ((q t).1 i / (n : ℝ))
    set S' := deriv (asymmetricSine n (a i) (b i)) ((q t).1 i / (n : ℝ))
    set F := p i t - φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
      asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))
    have hr_ne : (q t).2 i ≠ 0 := (hr_pos i).ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h i).n_pos.ne'
    have ha_ne : a i ≠ 0 := (h i).a_pos.ne'
    have hwr : S ^ 2 - C * S' = a i := asymmetricCosine_wronskian (h i) ((q t).1 i / (n : ℝ))
    have hγsq : γ ^ 2 = 2 * (n : ℝ) / a i := asymmetricGamma_sq (h i).a_pos.le
    have hγr_nn : 0 ≤ γ * (q t).2 i :=
      mul_nonneg (asymmetricGamma_pos (h i).n_pos (h i).a_pos).le (hr_pos i).le
    have hmax_pos : max (γ * (q t).2 i * C) 0 = (γ * (q t).2 i) * max C 0 :=
      max_mul_zero_of_nonneg' hγr_nn
    have hmax_neg : max (-(γ * (q t).2 i * C)) 0 = (γ * (q t).2 i) * max (-C) 0 := by
      rw [show -(γ * (q t).2 i * C) = (γ * (q t).2 i) * (-C) by ring]
      exact max_mul_zero_of_nonneg' hγr_nn
    have halg :
        γ * (γ / (2 * (n : ℝ)) * S * F) * S +
            γ * (q t).2 i * (S' * ((↑n - γ / (2 * (q t).2 i) * C * F) / ↑n)) =
          γ * (q t).2 i * S' + (γ ^ 2 / (2 * (n : ℝ))) * (S ^ 2 - C * S') * F := by
      field_simp [hr_ne, hn_ne]
      ring
    have hS' : S' = -a i * max C 0 + b i * max (-C) 0 :=
      deriv_asymmetricSine (h i) ((q t).1 i / (n : ℝ))
    rw [halg, hwr, hγsq, hS', hmax_pos, hmax_neg]
    field_simp [hn_ne, ha_ne]
    ring
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have heuc : ∀ v : EuclideanSpace ℝ (Fin 2), v = v 0 • e0 + v 1 • e1 := fun v ↦ by
    ext i; fin_cases i <;> simp [e0, e1]
  have hd1 : HasDerivAt (fun s ↦ (actionAngleToPhase n a b (q s)).1)
      ((coupledOscillatorRHS a b φ p t (actionAngleToPhase n a b (q t))).1) t := by
    have hsum := ((hcoord1 0).smul_const e0).add ((hcoord1 1).smul_const e1)
    rw [show (fun s ↦ (actionAngleToPhase n a b (q s)).1) =
        fun s ↦ (actionAngleToPhase n a b (q s)).1 0 • e0 +
          (actionAngleToPhase n a b (q s)).1 1 • e1 from funext fun s ↦ heuc _]
    rw [heuc ((coupledOscillatorRHS a b φ p t (actionAngleToPhase n a b (q t))).1)]
    exact hsum
  have hd2 : HasDerivAt (fun s ↦ (actionAngleToPhase n a b (q s)).2)
      ((coupledOscillatorRHS a b φ p t (actionAngleToPhase n a b (q t))).2) t := by
    have hsum := ((hcoord2 0).smul_const e0).add ((hcoord2 1).smul_const e1)
    rw [show (fun s ↦ (actionAngleToPhase n a b (q s)).2) =
        fun s ↦ (actionAngleToPhase n a b (q s)).2 0 • e0 +
          (actionAngleToPhase n a b (q s)).2 1 • e1 from funext fun s ↦ heuc _]
    rw [heuc ((coupledOscillatorRHS a b φ p t (actionAngleToPhase n a b (q t))).2)]
    exact hsum
  exact hd1.prodMk hd2

/-- On `Set.Icc 0 (2 * Real.pi)`, any action-angle solution `(θ, r)` of `actionAngleRHS`
with positive radii `0 < r t 0`, `0 < r t 1` maps under `actionAngleToPhase` to a solution
of the coupled asymmetric oscillator ODE. -/
theorem isCoupledAsymmetricOscillatorSolOn_actionAngleToPhase
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ} {θ r : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hode : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivAt (fun s ↦ (θ s, r s)) (actionAngleRHS n a b φ p t (θ t, r t)) t)
    (hr : ∀ t ∈ Set.Icc 0 (2 * Real.pi), 0 < r t 0 ∧ 0 < r t 1) :
    let z := fun s ↦ actionAngleToPhase n a b (θ s, r s)
    ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivAt (fun s ↦ (z s).1) (z t).2 t ∧
      HasDerivAt (fun s ↦ (z s).2) (coupledOscillatorRHS a b φ p t (z t)).2 t := by
  intro z t ht
  have hpair := hasDerivAt_actionAngleToPhase_of_hasDerivAt_actionAngleRHS h (hode t ht)
    (hr t ht).1 (hr t ht).2
  have hfst := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t hpair
  have hsnd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t hpair
  refine ⟨?_, ?_⟩
  · simpa [z, Function.comp_def, coupledOscillatorRHS_fst] using hfst
  · simpa [z, Function.comp_def] using hsnd

/-! ### 2. Truncated action-angle vector field, existence, and uniqueness on `[0, 2π]` -/

private noncomputable def truncatedActionAngleRHS
    (n : ℕ) (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 fun i ↦
      (n : ℝ) -
        (asymmetricGamma n (a i) / (2 * max (q.2 i) 1)) *
          asymmetricCosine n (a i) (b i) (q.1 i / (n : ℝ)) *
          (p i t - φ i (asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
            asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ)))),
   WithLp.toLp 2 fun i ↦
      (asymmetricGamma n (a i) / (2 * (n : ℝ))) *
        asymmetricSine n (a i) (b i) (q.1 i / (n : ℝ)) *
        (p i t - φ i (asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
          asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ)))))

private lemma truncatedActionAngleRHS_eq_of_one_le
    {n : ℕ} {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ} {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hr0 : 1 ≤ q.2 0) (hr1 : 1 ≤ q.2 1) :
    truncatedActionAngleRHS n a b φ p t q = actionAngleRHS n a b φ p t q := by
  have hmax : ∀ i : Fin 2, max (q.2 i) 1 = q.2 i := fun i ↦ by
    fin_cases i <;> exact max_eq_left (by assumption)
  refine Prod.ext ?_ ?_ <;> ext i <;> simp [truncatedActionAngleRHS, actionAngleRHS, hmax i]

private lemma l2_dist_toLp_le' {f g : Fin 2 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ i : Fin 2, |f i - g i| ≤ C) :
    dist (WithLp.toLp 2 f) (WithLp.toLp 2 g) ≤ 2 * C := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_two]
  have h0 : ‖(WithLp.toLp 2 f - WithLp.toLp 2 g) 0‖ ≤ C := by
    simpa [Real.norm_eq_abs] using hfg 0
  have h1 : ‖(WithLp.toLp 2 f - WithLp.toLp 2 g) 1‖ ≤ C := by
    simpa [Real.norm_eq_abs] using hfg 1
  nlinarith [norm_nonneg ((WithLp.toLp 2 f - WithLp.toLp 2 g) 0),
    norm_nonneg ((WithLp.toLp 2 f - WithLp.toLp 2 g) 1)]

private lemma l2_norm_toLp_le' {f : Fin 2 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i : Fin 2, |f i| ≤ C) :
    ‖WithLp.toLp 2 f‖ ≤ 2 * C := by
  rw [PiLp.norm_eq_of_L2]
  refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_two]
  have h0 : ‖(WithLp.toLp 2 f) 0‖ ≤ C := by simpa [Real.norm_eq_abs] using hf 0
  have h1 : ‖(WithLp.toLp 2 f) 1‖ ≤ C := by simpa [Real.norm_eq_abs] using hf 1
  nlinarith [norm_nonneg ((WithLp.toLp 2 f) 0), norm_nonneg ((WithLp.toLp 2 f) 1)]

private lemma continuous_truncatedActionAngleRHS_time
    (n : ℕ) (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (hp_cont : ∀ i, Continuous (p i))
    (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun t ↦ truncatedActionAngleRHS n a b φ p t q) := by
  refine Continuous.prodMk ?_ ?_
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact continuous_const.sub ((continuous_const.mul ((hp_cont i).sub continuous_const)))
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact continuous_const.mul ((hp_cont i).sub continuous_const)

private lemma abs_inv_max_one_sub_le (u v : ℝ) :
    |1 / max u 1 - 1 / max v 1| ≤ |u - v| := by
  have hu1 : 1 ≤ max u 1 := le_max_right u 1
  have hv1 : 1 ≤ max v 1 := le_max_right v 1
  have hu_pos : 0 < max u 1 := zero_lt_one.trans_le hu1
  have hv_pos : 0 < max v 1 := zero_lt_one.trans_le hv1
  have huv_pos : 0 < max u 1 * max v 1 := by positivity
  have huv_ge : 1 ≤ max u 1 * max v 1 := one_le_mul_of_one_le_of_one_le hu1 hv1
  have hdiff : |1 / max u 1 - 1 / max v 1| = |max u 1 - max v 1| / (max u 1 * max v 1) := by
    rw [show 1 / max u 1 - 1 / max v 1 = (max v 1 - max u 1) / (max u 1 * max v 1) by
      field_simp [hu_pos.ne', hv_pos.ne'], abs_div, abs_of_pos huv_pos, abs_sub_comm]
  have hmax : |max u 1 - max v 1| ≤ |u - v| := by
    rcases le_total u 1 with hu | hu <;> rcases le_total v 1 with hv | hv
    · simp [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, abs_sub_comm 1 v,
        abs_of_nonneg (sub_nonneg.mpr hv), abs_sub_comm u v]
      exact le_trans (by linarith) (le_abs_self (v - u))
    · rw [max_eq_left hu, max_eq_right hv, abs_of_nonneg (sub_nonneg.mpr hu)]
      exact le_trans (by linarith) (le_abs_self (u - v))
    · simp [max_eq_left hu, max_eq_left hv]
  rw [hdiff]
  exact (div_le_self (abs_nonneg _) huv_ge).trans hmax

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ A B Da Db : ℝ}
    (ha₁ : |a₁| ≤ A) (hb₂ : |b₂| ≤ B) (hDa : |a₁ - a₂| ≤ Da) (hDb : |b₁ - b₂| ≤ Db)
    (hA : 0 ≤ A) :
    |a₁ * b₁ - a₂ * b₂| ≤ A * Db + Da * B := by
  rw [show a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ by ring]
  calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
      ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
    _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by simp [abs_mul]
    _ ≤ A * Db + Da * B := add_le_add
      (mul_le_mul ha₁ hDb (abs_nonneg _) hA)
      (mul_le_mul hDa hb₂ (abs_nonneg _) ((abs_nonneg _).trans hDa))

private lemma truncatedActionAngleRHS_norm_le
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ}
    {M_φ M_p : ℝ} (hM_φ : 0 ≤ M_φ) (hM_p : 0 ≤ M_p)
    (hφ_bdd : ∀ i u, |φ i u| ≤ M_φ) (hp_bdd : ∀ i t, |p i t| ≤ M_p) :
    ∃ M_r : ℝ, 0 ≤ M_r ∧ ∃ L_bound : ℝ, 1 ≤ L_bound ∧
      ∀ t q, ‖truncatedActionAngleRHS n a b φ p t q‖ ≤ L_bound ∧
        ∀ i : Fin 2, |(truncatedActionAngleRHS n a b φ p t q).2 i| ≤ M_r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h 0).n_pos
  let Γ : ℝ := max (asymmetricGamma n (a 0)) (asymmetricGamma n (a 1))
  let B_C : ℝ := max (max 1 (Real.sqrt (a 0 / b 0))) (max 1 (Real.sqrt (a 1 / b 1)))
  let B_S : ℝ := max (Real.sqrt (a 0)) (Real.sqrt (a 1))
  have hΓ : 0 ≤ Γ := le_trans (asymmetricGamma_pos (h 0).n_pos (h 0).a_pos).le (le_max_left _ _)
  have hBC : 0 ≤ B_C :=
    le_trans zero_le_one (le_trans (le_max_left (1 : ℝ) _) (le_max_left _ _))
  have hBS : 0 ≤ B_S := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  let M_r : ℝ := (Γ / (2 * (n : ℝ))) * B_S * (M_p + M_φ)
  let M_θ : ℝ := (n : ℝ) + (Γ / 2) * B_C * (M_p + M_φ)
  let L_bound : ℝ := max 1 (2 * max M_θ M_r)
  refine ⟨M_r, by positivity, L_bound, le_max_left _ _, fun t q ↦ ?_⟩
  have hpf : ∀ i : Fin 2,
      |p i t - φ i (asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
        asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ)))| ≤
      M_p + M_φ := fun i ↦ (abs_sub _ _).trans (add_le_add (hp_bdd i t) (hφ_bdd i _))
  have hγ_le : ∀ i : Fin 2, |asymmetricGamma n (a i)| ≤ Γ := fun i ↦ by
    rw [abs_of_nonneg (asymmetricGamma_pos (h i).n_pos (h i).a_pos).le]
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hC_le : ∀ i : Fin 2, |asymmetricCosine n (a i) (b i) (q.1 i / (n : ℝ))| ≤ B_C := fun i ↦ by
    have hi := abs_asymmetricCosine_le (h i) (q.1 i / (n : ℝ))
    fin_cases i <;> [exact hi.trans (le_max_left _ _); exact hi.trans (le_max_right _ _)]
  have hS_le : ∀ i : Fin 2, |asymmetricSine n (a i) (b i) (q.1 i / (n : ℝ))| ≤ B_S := fun i ↦ by
    have hi := abs_asymmetricSine_le (h i) (q.1 i / (n : ℝ))
    fin_cases i <;> [exact hi.trans (le_max_left _ _); exact hi.trans (le_max_right _ _)]
  have h1_le : ∀ i : Fin 2, |(truncatedActionAngleRHS n a b φ p t q).1 i| ≤ M_θ := fun i ↦ by
    change |(n : ℝ) - _| ≤ M_θ
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    have hinv : |1 / (2 * max (q.2 i) 1)| ≤ 1 / 2 := by
      have hm : 1 ≤ max (q.2 i) 1 := le_max_right _ 1
      rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)
    have hterm : |(asymmetricGamma n (a i) / (2 * max (q.2 i) 1)) *
        asymmetricCosine n (a i) (b i) (q.1 i / (n : ℝ)) *
        (p i t - φ i (asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
          asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ))))| ≤
        (Γ / 2) * B_C * (M_p + M_φ) := by
      rw [abs_mul, abs_mul, div_eq_mul_inv (asymmetricGamma n (a i)), abs_mul,
        show |(2 * max (q.2 i) 1)⁻¹| = |1 / (2 * max (q.2 i) 1)| by rw [one_div]]
      have h12 : |asymmetricGamma n (a i)| * |1 / (2 * max (q.2 i) 1)| ≤ Γ * (1 / 2) :=
        mul_le_mul (hγ_le i) hinv (abs_nonneg _) hΓ
      have h123 : |asymmetricGamma n (a i)| * |1 / (2 * max (q.2 i) 1)| *
          |asymmetricCosine n (a i) (b i) (q.1 i / (n : ℝ))| ≤ (Γ * (1 / 2)) * B_C :=
        mul_le_mul h12 (hC_le i) (abs_nonneg _) (by positivity)
      exact (mul_le_mul h123 (hpf i) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    dsimp [M_θ]
    linarith [hterm]
  have h2_le : ∀ i : Fin 2, |(truncatedActionAngleRHS n a b φ p t q).2 i| ≤ M_r := fun i ↦ by
    change |(asymmetricGamma n (a i) / (2 * (n : ℝ))) * _ * _| ≤ M_r
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    have h12 : (|asymmetricGamma n (a i)| / (2 * (n : ℝ))) *
        |asymmetricSine n (a i) (b i) (q.1 i / (n : ℝ))| ≤ (Γ / (2 * (n : ℝ))) * B_S :=
      mul_le_mul (div_le_div_of_nonneg_right (hγ_le i) (by positivity)) (hS_le i)
        (abs_nonneg _) (by positivity)
    exact mul_le_mul h12 (hpf i) (abs_nonneg _) (by positivity)
  refine ⟨?_, h2_le⟩
  rw [Prod.norm_def]
  have hMθ0 : 0 ≤ M_θ := by positivity
  have hn1 : ‖(truncatedActionAngleRHS n a b φ p t q).1‖ ≤ 2 * max M_θ M_r :=
    l2_norm_toLp_le' (le_max_of_le_left hMθ0) fun i ↦ (h1_le i).trans (le_max_left _ _)
  have hn2 : ‖(truncatedActionAngleRHS n a b φ p t q).2‖ ≤ 2 * max M_θ M_r :=
    l2_norm_toLp_le' (le_max_of_le_left hMθ0) fun i ↦ (h2_le i).trans (le_max_right _ _)
  exact (max_le hn1 hn2).trans (le_max_right _ _)

private lemma truncatedActionAngleRHS_lipschitzOnWith_closedBall
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ} (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    {M_φ M_p : ℝ} (hM_φ : 0 ≤ M_φ) (hM_p : 0 ≤ M_p)
    (hφ_bdd : ∀ i u, |φ i u| ≤ M_φ) (hp_bdd : ∀ i t, |p i t| ≤ M_p)
    (q₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, ∀ t : ℝ,
      LipschitzOnWith K (truncatedActionAngleRHS n a b φ p t) (Metric.closedBall q₀ R) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h 0).n_pos
  let s := Metric.closedBall q₀ R
  let Γ : ℝ := max (asymmetricGamma n (a 0)) (asymmetricGamma n (a 1))
  let B_C : ℝ := max (max (1 : ℝ) (Real.sqrt (a 0 / b 0))) (max (1 : ℝ) (Real.sqrt (a 1 / b 1)))
  let B_S : ℝ := max (Real.sqrt (a 0)) (Real.sqrt (a 1))
  let L_C : ℝ := max (Real.sqrt (a 0)) (Real.sqrt (a 1)) / (n : ℝ)
  let L_S : ℝ := max (max (a 0) (Real.sqrt (a 0 * b 0)))
    (max (a 1) (Real.sqrt (a 1 * b 1))) / (n : ℝ)
  have hΓ : 0 ≤ Γ := le_trans (asymmetricGamma_pos (h 0).n_pos (h 0).a_pos).le (le_max_left _ _)
  have hBC : 0 ≤ B_C :=
    le_trans zero_le_one (le_trans (le_max_left (1 : ℝ) _) (le_max_left _ _))
  have hBS : 0 ≤ B_S := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hLC : 0 ≤ L_C := div_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_left _ _))
    (Nat.cast_nonneg n)
  have hLS : 0 ≤ L_S := div_nonneg (le_trans (le_max_of_le_left (h 0).a_pos.le)
    (le_max_left _ _)) (Nat.cast_nonneg n)
  let B_r : ℝ := R + ‖q₀‖
  have hBr0 : 0 ≤ B_r := add_nonneg hR (norm_nonneg _)
  let B_x : ℝ := Γ * B_r * B_C
  have hs_lip : ∀ i : Fin 2, ∃ Kφ : ℝ≥0, LipschitzOnWith Kφ (φ i) (Set.Icc (-B_x) B_x) :=
    fun i ↦ LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
      (hφ_lip i).locallyLipschitzOn
  choose Kφ hKφ using hs_lip
  let Kφm : ℝ := max (Kφ 0 : ℝ) (Kφ 1 : ℝ)
  have hKφm : 0 ≤ Kφm := le_trans (Kφ 0).2 (le_max_left _ _)
  let K_x : ℝ := Γ * (B_r * L_C + 1 * B_C)
  let K_F : ℝ := Kφm * K_x
  let K₁ : ℝ := (Γ / 2) * ((1 * B_C) * K_F + (1 * L_C + 1 * B_C) * (M_p + M_φ))
  let K₂ : ℝ := (Γ / (2 * (n : ℝ))) * (B_S * K_F + L_S * (M_p + M_φ))
  let K_tot : ℝ := max 1 (2 * max K₁ K₂)
  have hKtot0 : 0 ≤ K_tot := le_trans zero_le_one (le_max_left _ _)
  refine ⟨⟨K_tot, hKtot0⟩, fun t ↦ LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  have hc1 : ∀ j : Fin 2, |q₁.1 j - q₂.1 j| ≤ dist q₁ q₂ := fun j ↦ by
    calc
      |q₁.1 j - q₂.1 j| = ‖(q₁.1 - q₂.1) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q₁.1 - q₂.1‖ := PiLp.norm_apply_le _ j
      _ = dist q₁.1 q₂.1 := (dist_eq_norm _ _).symm
      _ ≤ dist q₁ q₂ := le_max_left _ _
  have hc2 : ∀ j : Fin 2, |q₁.2 j - q₂.2 j| ≤ dist q₁ q₂ := fun j ↦ by
    calc
      |q₁.2 j - q₂.2 j| = ‖(q₁.2 - q₂.2) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q₁.2 - q₂.2‖ := PiLp.norm_apply_le _ j
      _ = dist q₁.2 q₂.2 := (dist_eq_norm _ _).symm
      _ ≤ dist q₁ q₂ := le_max_right _ _
  have hr_bdd : ∀ q ∈ s, ∀ j : Fin 2, |q.2 j| ≤ B_r := fun q hq j ↦ by
    have hdist : ‖q - q₀‖ ≤ R := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hq
    calc
      |q.2 j| = ‖q.2 j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q.2‖ := PiLp.norm_apply_le _ j
      _ ≤ ‖q‖ := le_max_right _ _
      _ = ‖(q - q₀) + q₀‖ := by simp
      _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_add_le _ _
      _ ≤ B_r := add_le_add hdist le_rfl
  have hγ : ∀ j : Fin 2, |asymmetricGamma n (a j)| ≤ Γ := fun j ↦ by
    rw [abs_of_nonneg (asymmetricGamma_pos (h j).n_pos (h j).a_pos).le]
    fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hC : ∀ (j : Fin 2) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      |asymmetricCosine n (a j) (b j) (q.1 j / (n : ℝ))| ≤ B_C := fun j q ↦ by
    have hj := abs_asymmetricCosine_le (h j) (q.1 j / (n : ℝ))
    fin_cases j <;> [exact hj.trans (le_max_left _ _); exact hj.trans (le_max_right _ _)]
  have hS : ∀ (j : Fin 2) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      |asymmetricSine n (a j) (b j) (q.1 j / (n : ℝ))| ≤ B_S := fun j q ↦ by
    have hj := abs_asymmetricSine_le (h j) (q.1 j / (n : ℝ))
    fin_cases j <;> [exact hj.trans (le_max_left _ _); exact hj.trans (le_max_right _ _)]
  have hCd : ∀ j : Fin 2,
      |asymmetricCosine n (a j) (b j) (q₁.1 j / (n : ℝ)) -
        asymmetricCosine n (a j) (b j) (q₂.1 j / (n : ℝ))| ≤ L_C * dist q₁ q₂ := fun j ↦ by
    have hdl := (lipschitzWith_asymmetricCosine (h j)).dist_le_mul
      (q₁.1 j / (n : ℝ)) (q₂.1 j / (n : ℝ))
    simp only [Real.dist_eq] at hdl
    rw [← sub_div, abs_div, show |(n : ℝ)| = (n : ℝ) from abs_of_pos hn_pos] at hdl
    have hdiv_le : |q₁.1 j - q₂.1 j| / (n : ℝ) ≤ dist q₁ q₂ / (n : ℝ) :=
      div_le_div_of_nonneg_right (hc1 j) (Nat.cast_nonneg n)
    have hsq_le : Real.sqrt (a j) ≤ max (Real.sqrt (a 0)) (Real.sqrt (a 1)) := by
      fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
    calc
      |_ - _| ≤ Real.sqrt (a j) * (|q₁.1 j - q₂.1 j| / (n : ℝ)) := hdl
      _ ≤ max (Real.sqrt (a 0)) (Real.sqrt (a 1)) * (dist q₁ q₂ / (n : ℝ)) :=
        mul_le_mul hsq_le hdiv_le (by positivity) (by positivity)
      _ = L_C * dist q₁ q₂ := by dsimp [L_C]; ring
  have hSd : ∀ j : Fin 2,
      |asymmetricSine n (a j) (b j) (q₁.1 j / (n : ℝ)) -
        asymmetricSine n (a j) (b j) (q₂.1 j / (n : ℝ))| ≤ L_S * dist q₁ q₂ := fun j ↦ by
    have hdl := (lipschitzWith_asymmetricSine (h j)).dist_le_mul
      (q₁.1 j / (n : ℝ)) (q₂.1 j / (n : ℝ))
    simp only [Real.dist_eq] at hdl
    rw [← sub_div, abs_div, show |(n : ℝ)| = (n : ℝ) from abs_of_pos hn_pos] at hdl
    have hdiv_le : |q₁.1 j - q₂.1 j| / (n : ℝ) ≤ dist q₁ q₂ / (n : ℝ) :=
      div_le_div_of_nonneg_right (hc1 j) (Nat.cast_nonneg n)
    have hmx_le : max (a j) (Real.sqrt (a j * b j)) ≤
        max (max (a 0) (Real.sqrt (a 0 * b 0))) (max (a 1) (Real.sqrt (a 1 * b 1))) := by
      fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
    calc
      |_ - _| ≤ max (a j) (Real.sqrt (a j * b j)) * (|q₁.1 j - q₂.1 j| / (n : ℝ)) := hdl
      _ ≤ max (max (a 0) (Real.sqrt (a 0 * b 0))) (max (a 1) (Real.sqrt (a 1 * b 1))) *
          (dist q₁ q₂ / (n : ℝ)) :=
        mul_le_mul hmx_le hdiv_le (by positivity) (by positivity)
      _ = L_S * dist q₁ q₂ := by dsimp [L_S]; ring
  have hFd : ∀ i : Fin 2,
      |(p i t - φ i (asymmetricGamma n (a (i + 1)) * q₁.2 (i + 1) *
          asymmetricCosine n (a (i + 1)) (b (i + 1)) (q₁.1 (i + 1) / (n : ℝ)))) -
       (p i t - φ i (asymmetricGamma n (a (i + 1)) * q₂.2 (i + 1) *
          asymmetricCosine n (a (i + 1)) (b (i + 1)) (q₂.1 (i + 1) / (n : ℝ))))| ≤
      K_F * dist q₁ q₂ := fun i ↦ by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    have hmem : ∀ q ∈ s, asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
        asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ)) ∈
        Set.Icc (-B_x) B_x := fun q hq ↦ abs_le.mp <| by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hγ (i + 1)) (hr_bdd q hq (i + 1)) (abs_nonneg _) hΓ)
        (hC (i + 1) q) (abs_nonneg _) (mul_nonneg hΓ hBr0)
    have hφd := (hKφ i).dist_le_mul _ (hmem q₁ hq₁) _ (hmem q₂ hq₂)
    simp only [Real.dist_eq] at hφd
    have hxd := abs_mul_sub_mul_le (hr_bdd q₁ hq₁ (i + 1)) (hC (i + 1) q₂)
      (hc2 (i + 1)) (hCd (i + 1)) hBr0
    have hKφ_le : (Kφ i : ℝ) ≤ Kφm := by
      fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    calc
      |φ i _ - φ i _| ≤ (Kφ i : ℝ) * |asymmetricGamma n (a (i + 1)) *
          (q₁.2 (i + 1) * asymmetricCosine n (a (i + 1)) (b (i + 1))
              (q₁.1 (i + 1) / (n : ℝ)) -
            q₂.2 (i + 1) * asymmetricCosine n (a (i + 1)) (b (i + 1))
              (q₂.1 (i + 1) / (n : ℝ)))| := by
        simpa only [mul_sub, mul_assoc] using hφd
      _ ≤ (Kφ i : ℝ) * (Γ * (B_r * (L_C * dist q₁ q₂) + dist q₁ q₂ * B_C)) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hγ (i + 1)) hxd (abs_nonneg _) hΓ) (Kφ i).2
      _ ≤ Kφm * (Γ * (B_r * (L_C * dist q₁ q₂) + dist q₁ q₂ * B_C)) := by gcongr
      _ = K_F * dist q₁ q₂ := by dsimp [K_F, K_x]; ring
  have hinv_b : ∀ (i : Fin 2) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      |1 / max (q.2 i) 1| ≤ 1 := fun i q ↦ by
    have hm : 1 ≤ max (q.2 i) 1 := le_max_right _ 1
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ hm (by positivity)
  have hpf_b : ∀ (i : Fin 2) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      |p i t - φ i (asymmetricGamma n (a (i + 1)) * q.2 (i + 1) *
        asymmetricCosine n (a (i + 1)) (b (i + 1)) (q.1 (i + 1) / (n : ℝ)))| ≤ M_p + M_φ :=
    fun i q ↦ (abs_sub _ _).trans (add_le_add (hp_bdd i t) (hφ_bdd i _))
  have hc1_le : ∀ i : Fin 2, |(truncatedActionAngleRHS n a b φ p t q₁).1 i -
      (truncatedActionAngleRHS n a b φ p t q₂).1 i| ≤ K₁ * dist q₁ q₂ := fun i ↦ by
    let x₁ := asymmetricGamma n (a (i + 1)) * q₁.2 (i + 1) *
      asymmetricCosine n (a (i + 1)) (b (i + 1)) (q₁.1 (i + 1) / (n : ℝ))
    let x₂ := asymmetricGamma n (a (i + 1)) * q₂.2 (i + 1) *
      asymmetricCosine n (a (i + 1)) (b (i + 1)) (q₂.1 (i + 1) / (n : ℝ))
    have hdiff : (truncatedActionAngleRHS n a b φ p t q₁).1 i -
        (truncatedActionAngleRHS n a b φ p t q₂).1 i =
        -(asymmetricGamma n (a i) / 2) *
          (((1 / max (q₁.2 i) 1) * asymmetricCosine n (a i) (b i) (q₁.1 i / (n : ℝ))) *
              (p i t - φ i x₁) -
           ((1 / max (q₂.2 i) 1) * asymmetricCosine n (a i) (b i) (q₂.1 i / (n : ℝ))) *
              (p i t - φ i x₂)) := by
      change ((n : ℝ) - _) - ((n : ℝ) - _) = _; ring
    have hinv_d : |1 / max (q₁.2 i) 1 - 1 / max (q₂.2 i) 1| ≤ dist q₁ q₂ :=
      (abs_inv_max_one_sub_le (q₁.2 i) (q₂.2 i)).trans (hc2 i)
    have hprod1_b : |(1 / max (q₁.2 i) 1) * asymmetricCosine n (a i) (b i)
        (q₁.1 i / (n : ℝ))| ≤ 1 * B_C := by
      rw [abs_mul]; exact mul_le_mul (hinv_b i q₁) (hC i q₁) (abs_nonneg _) zero_le_one
    have hprod1_d := abs_mul_sub_mul_le (hinv_b i q₁) (hC i q₂) hinv_d (hCd i) zero_le_one
    have hprod2_d := abs_mul_sub_mul_le hprod1_b (hpf_b i q₂) hprod1_d (hFd i)
      (mul_nonneg zero_le_one hBC)
    rw [hdiff, abs_mul, abs_neg, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
    calc
      (|asymmetricGamma n (a i)| / 2) * |_ - _|
          ≤ (Γ / 2) * ((1 * B_C) * (K_F * dist q₁ q₂) +
              (1 * (L_C * dist q₁ q₂) + dist q₁ q₂ * B_C) * (M_p + M_φ)) :=
        mul_le_mul (div_le_div_of_nonneg_right (hγ i) zero_le_two) hprod2_d
          (abs_nonneg _) (by positivity)
      _ = K₁ * dist q₁ q₂ := by dsimp [K₁]; ring
  have hc2_le : ∀ i : Fin 2, |(truncatedActionAngleRHS n a b φ p t q₁).2 i -
      (truncatedActionAngleRHS n a b φ p t q₂).2 i| ≤ K₂ * dist q₁ q₂ := fun i ↦ by
    let x₁ := asymmetricGamma n (a (i + 1)) * q₁.2 (i + 1) *
      asymmetricCosine n (a (i + 1)) (b (i + 1)) (q₁.1 (i + 1) / (n : ℝ))
    let x₂ := asymmetricGamma n (a (i + 1)) * q₂.2 (i + 1) *
      asymmetricCosine n (a (i + 1)) (b (i + 1)) (q₂.1 (i + 1) / (n : ℝ))
    have hdiff : (truncatedActionAngleRHS n a b φ p t q₁).2 i -
        (truncatedActionAngleRHS n a b φ p t q₂).2 i =
        (asymmetricGamma n (a i) / (2 * (n : ℝ))) *
          (asymmetricSine n (a i) (b i) (q₁.1 i / (n : ℝ)) * (p i t - φ i x₁) -
           asymmetricSine n (a i) (b i) (q₂.1 i / (n : ℝ)) * (p i t - φ i x₂)) := by
      dsimp only [truncatedActionAngleRHS]
      ring
    have hprod_d := abs_mul_sub_mul_le (hS i q₁) (hpf_b i q₂) (hSd i) (hFd i) hBS
    rw [hdiff, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    calc
      (|asymmetricGamma n (a i)| / (2 * (n : ℝ))) * |_ - _|
          ≤ (Γ / (2 * (n : ℝ))) * (B_S * (K_F * dist q₁ q₂) +
              (L_S * dist q₁ q₂) * (M_p + M_φ)) :=
        mul_le_mul (div_le_div_of_nonneg_right (hγ i) (by positivity)) hprod_d
          (abs_nonneg _) (by positivity)
      _ = K₂ * dist q₁ q₂ := by dsimp [K₂]; ring
  have hK10 : 0 ≤ K₁ := by positivity
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · calc
      dist (truncatedActionAngleRHS n a b φ p t q₁).1
          (truncatedActionAngleRHS n a b φ p t q₂).1
          ≤ 2 * (max K₁ K₂ * dist q₁ q₂) := l2_dist_toLp_le'
            (mul_nonneg (le_max_of_le_left hK10) dist_nonneg) fun i ↦
              (hc1_le i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      _ ≤ K_tot * dist q₁ q₂ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  · calc
      dist (truncatedActionAngleRHS n a b φ p t q₁).2
          (truncatedActionAngleRHS n a b φ p t q₂).2
          ≤ 2 * (max K₁ K₂ * dist q₁ q₂) := l2_dist_toLp_le'
            (mul_nonneg (le_max_of_le_left hK10) dist_nonneg) fun i ↦
              (hc2_le i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
      _ ≤ K_tot * dist q₁ q₂ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- Uniqueness of action-angle ODE solutions on `[0, 2π]` staying in `{1 ≤ r_0, 1 ≤ r_1}`. -/
theorem eqOn_Icc_actionAngleODE
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq₁ : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivAt q₁ (actionAngleRHS n a b φ p t (q₁ t)) t)
    (hq₂ : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivAt q₂ (actionAngleRHS n a b φ p t (q₂ t)) t)
    (hr₁ : ∀ t ∈ Set.Icc 0 (2 * Real.pi), 1 ≤ (q₁ t).2 0 ∧ 1 ≤ (q₁ t).2 1)
    (hr₂ : ∀ t ∈ Set.Icc 0 (2 * Real.pi), 1 ≤ (q₂ t).2 0 ∧ 1 ≤ (q₂ t).2 1)
    (h0 : q₁ 0 = q₂ 0) :
    Set.EqOn q₁ q₂ (Set.Icc 0 (2 * Real.pi)) := by
  choose Mφ_i hMφ_i using hφ_bdd
  have hp_ex : ∀ i : Fin 2, ∃ M ≥ 0, ∀ t, |p i t| ≤ M := fun i ↦
    exists_bound_of_continuous_periodic (hp_cont i) (hp_per i)
  choose Mp_i hMp_i_nn hMp_i using hp_ex
  let M_φ : ℝ := max (Mφ_i 0) (Mφ_i 1)
  let M_p : ℝ := max (Mp_i 0) (Mp_i 1)
  have hM_φ_nn : 0 ≤ M_φ := le_trans ((abs_nonneg _).trans (hMφ_i 0 0)) (le_max_left _ _)
  have hM_p_nn : 0 ≤ M_p := le_trans (hMp_i_nn 0) (le_max_left _ _)
  have hφ_all : ∀ i u, |φ i u| ≤ M_φ := fun i u ↦ by
    fin_cases i <;> [exact (hMφ_i 0 u).trans (le_max_left _ _);
      exact (hMφ_i 1 u).trans (le_max_right _ _)]
  have hp_all : ∀ i t, |p i t| ≤ M_p := fun i t ↦ by
    fin_cases i <;> [exact (hMp_i 0 t).trans (le_max_left _ _);
      exact (hMp_i 1 t).trans (le_max_right _ _)]
  have hq₁_cont : ContinuousOn q₁ (Set.Icc 0 (2 * Real.pi)) := fun t ht ↦
    (hq₁ t ht).continuousAt.continuousWithinAt
  have hq₂_cont : ContinuousOn q₂ (Set.Icc 0 (2 * Real.pi)) := fun t ht ↦
    (hq₂ t ht).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.bddAbove_image hq₁_cont.norm
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.bddAbove_image hq₂_cont.norm
  let R : ℝ := max 0 (max R₁ R₂)
  obtain ⟨K, hK⟩ := truncatedActionAngleRHS_lipschitzOnWith_closedBall h hφ_lip hM_φ_nn hM_p_nn
    hφ_all hp_all 0 (R := R) (le_max_left 0 _)
  refine ODE_solution_unique_of_mem_Icc_right (fun t _ ↦ hK t) hq₁_cont
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) hq₂_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_) h0
  · have ht' := Set.Ico_subset_Icc_self ht
    exact ((hq₁ t ht').congr_deriv
      (truncatedActionAngleRHS_eq_of_one_le (hr₁ t ht').1 (hr₁ t ht').2).symm).hasDerivWithinAt
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₁ ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have ht' := Set.Ico_subset_Icc_self ht
    exact ((hq₂ t ht').congr_deriv
      (truncatedActionAngleRHS_eq_of_one_le (hr₂ t ht').1 (hr₂ t ht').2).symm).hasDerivWithinAt
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₂ ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- Existence of solutions to the action-angle ODE `\eqref{thetaI}` on `[0, 2π]` for all
sufficiently large initial radii `r₀ 0, r₀ 1 ≥ R_aa`, with `R_aa / 2 ≤ r_i(t)` throughout
`[0, 2π]`. -/
theorem exists_actionAngleODE_Icc
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi)) :
    ∃ R_aa : ℝ, 2 ≤ R_aa ∧
      ∀ θ₀ r₀ : EuclideanSpace ℝ (Fin 2), R_aa ≤ r₀ 0 → R_aa ≤ r₀ 1 →
        ∃ q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          q 0 = (θ₀, r₀) ∧
          (∀ t ∈ Set.Icc 0 (2 * Real.pi),
            HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t) ∧
          (∀ t ∈ Set.Icc 0 (2 * Real.pi), ∀ i : Fin 2, R_aa / 2 ≤ (q t).2 i) := by
  choose Mφ_i hMφ_i using hφ_bdd
  have hp_ex : ∀ i : Fin 2, ∃ M ≥ 0, ∀ t, |p i t| ≤ M := fun i ↦
    exists_bound_of_continuous_periodic (hp_cont i) (hp_per i)
  choose Mp_i hMp_i_nn hMp_i using hp_ex
  let M_φ : ℝ := max (Mφ_i 0) (Mφ_i 1)
  let M_p : ℝ := max (Mp_i 0) (Mp_i 1)
  have hM_φ_nn : 0 ≤ M_φ := le_trans ((abs_nonneg _).trans (hMφ_i 0 0)) (le_max_left _ _)
  have hM_p_nn : 0 ≤ M_p := le_trans (hMp_i_nn 0) (le_max_left _ _)
  have hφ_all : ∀ i u, |φ i u| ≤ M_φ := fun i u ↦ by
    fin_cases i <;> [exact (hMφ_i 0 u).trans (le_max_left _ _);
      exact (hMφ_i 1 u).trans (le_max_right _ _)]
  have hp_all : ∀ i t, |p i t| ≤ M_p := fun i t ↦ by
    fin_cases i <;> [exact (hMp_i 0 t).trans (le_max_left _ _);
      exact (hMp_i 1 t).trans (le_max_right _ _)]
  obtain ⟨M_r, hM_r_nn, L_bound, hL_ge, hnorm⟩ :=
    truncatedActionAngleRHS_norm_le h hM_φ_nn hM_p_nn hφ_all hp_all
  let R_aa : ℝ := 4 * Real.pi * M_r + 4
  have hR_aa_ge : 4 ≤ R_aa := by
    have : 0 ≤ 4 * Real.pi * M_r := by positivity
    dsimp [R_aa]; linarith
  refine ⟨R_aa, by linarith, fun θ₀ r₀ hr0 hr1 ↦ ?_⟩
  let q₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (θ₀, r₀)
  let Tmax : ℝ := 2 * Real.pi + 1
  let rL : ℝ≥0 := ⟨L_bound, by linarith⟩
  let rA : ℝ≥0 := ⟨L_bound * Tmax, by positivity⟩
  obtain ⟨K, hK⟩ := truncatedActionAngleRHS_lipschitzOnWith_closedBall h hφ_lip hM_φ_nn hM_p_nn
    hφ_all hp_all q₀ rA.2
  have hpl : IsPicardLindelof (truncatedActionAngleRHS n a b φ p)
      (tmin := -1) (tmax := Tmax) ⟨0, ⟨by linarith, by dsimp [Tmax]; positivity⟩⟩
      q₀ rA 0 rL K := by
    refine
      { lipschitzOnWith := fun t _ ↦ hK t
        continuousOn := fun q _ ↦
          (continuous_truncatedActionAngleRHS_time n a b φ p hp_cont q).continuousOn
        norm_le := fun t _ q _ ↦ (hnorm t q).1
        mul_max_le := ?_ }
    have hmax_eq : max (Tmax - 0) (0 - (-1 : ℝ)) = Tmax := by
      rw [sub_zero, sub_neg_eq_add, zero_add, max_eq_left]
      dsimp [Tmax]; linarith [Real.two_pi_pos]
    change (rL : ℝ) * max (Tmax - 0) (0 - (-1 : ℝ)) ≤ (rA : ℝ) - ((0 : ℝ≥0) : ℝ)
    rw [hmax_eq, NNReal.coe_zero, sub_zero]
    exact le_rfl
  obtain ⟨q, hq0, hq_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hIcc_sub : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ Set.Ioo (-1) Tmax := fun t ht ↦
    ⟨by linarith [ht.1], by dsimp [Tmax]; linarith [ht.2]⟩
  have hq_derivAt : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt q (truncatedActionAngleRHS n a b φ p t (q t)) t := fun t ht ↦
    (hq_deriv t (Set.Ioo_subset_Icc_self (hIcc_sub ht))).hasDerivAt
      (Icc_mem_nhds (hIcc_sub ht).1 (hIcc_sub ht).2)
  have hq_rad_ge : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ i : Fin 2, R_aa / 2 ≤ (q t).2 i := by
    intro t ht i
    let proj2 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    have hr_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        HasDerivWithinAt (fun u ↦ (q u).2 i)
          ((truncatedActionAngleRHS n a b φ p s (q s)).2 i) (Set.Icc 0 (2 * Real.pi)) s :=
      fun s hs ↦ by
        have hs' : HasDerivAt (fun u ↦ (q u).2 i)
            ((truncatedActionAngleRHS n a b φ p s (q s)).2 i) s := by
          simpa [proj2, Function.comp_def] using proj2.hasFDerivAt.comp_hasDerivAt s
            (hq_derivAt s hs)
        exact hs'.hasDerivWithinAt
    have hr_bound : ∀ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        ‖(truncatedActionAngleRHS n a b φ p s (q s)).2 i‖ ≤ M_r := fun s _ ↦ by
      rw [Real.norm_eq_abs]; exact (hnorm s (q s)).2 i
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hr_deriv hr_bound t ht
    rw [sub_zero, Real.norm_eq_abs, hq0] at hmvt
    have hr0i : R_aa ≤ r₀ i := by fin_cases i <;> [exact hr0; exact hr1]
    have hsub_le : (q t).2 i - r₀ i ≥ -(M_r * t) := (abs_le.mp hmvt).1
    have hmt : M_r * t ≤ 2 * Real.pi * M_r := by
      have h1 := mul_le_mul_of_nonneg_left ht.2 hM_r_nn
      linarith
    have hhalf : R_aa / 2 + 2 * Real.pi * M_r ≤ R_aa := by dsimp [R_aa]; linarith
    linarith
  have hq_ode : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t := fun t ht ↦ by
    have hr0_ge : 1 ≤ (q t).2 0 :=
      le_trans (by linarith [hR_aa_ge]) (hq_rad_ge t ht 0)
    have hr1_ge : 1 ≤ (q t).2 1 :=
      le_trans (by linarith [hR_aa_ge]) (hq_rad_ge t ht 1)
    rw [← truncatedActionAngleRHS_eq_of_one_le hr0_ge hr1_ge]
    exact hq_derivAt t ht
  exact ⟨q, hq0, hq_ode, hq_rad_ge⟩

/-! ### 3. Poincaré flow map, iteration identities, and action-angle conjugation -/

/-- Time-`2π` Poincaré flow map `z₀ ↦ (x(2π), x'(2π))` for the coupled asymmetric oscillator
system `x_i'' + a_i x_i⁺ - b_i x_i⁻ + φ_i(x_{i+1}) = p_i(t)`. -/
noncomputable def poincareFlowMap
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  @dite _ (∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsCoupledAsymmetricOscillatorSol a b φ p x ∧ x 0 = z₀.1 ∧ deriv x 0 = z₀.2)
    (Classical.propDecidable _)
    (fun h ↦ (h.choose (2 * Real.pi), deriv h.choose (2 * Real.pi)))
    (fun _ ↦ z₀)

/-- Definitional expansion of `poincareFlowMap`. -/
theorem poincareFlowMap_def
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    poincareFlowMap a b φ p z₀ =
      @dite _ (∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
          IsCoupledAsymmetricOscillatorSol a b φ p x ∧ x 0 = z₀.1 ∧ deriv x 0 = z₀.2)
        (Classical.propDecidable _)
        (fun h ↦ (h.choose (2 * Real.pi), deriv h.choose (2 * Real.pi)))
        (fun _ ↦ z₀) :=
  by rfl

/-- Evaluation of `poincareFlowMap` along any classical solution `x` with `φ` locally
Lipschitz. -/
theorem poincareFlowMap_eq_of_sol
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsCoupledAsymmetricOscillatorSol a b φ p x) :
    poincareFlowMap a b φ p (x 0, deriv x 0) = (x (2 * Real.pi), deriv x (2 * Real.pi)) := by
  rw [poincareFlowMap_def]
  split_ifs with hex
  · exact congrArg (fun y ↦ (y (2 * Real.pi), deriv y (2 * Real.pi)))
      (eq_of_isCoupledAsymmetricOscillatorSol hφ_lip hex.choose_spec.1 hx
        hex.choose_spec.2.1 hex.choose_spec.2.2)
  · exact (hex ⟨x, hx, rfl, rfl⟩).elim

/-- Unique characterization of `poincareFlowMap` under global well-posedness hypotheses. -/
theorem poincareFlowMap_spec
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ∃! x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsCoupledAsymmetricOscillatorSol a b φ p x ∧ x 0 = z₀.1 ∧ deriv x 0 = z₀.2 ∧
      poincareFlowMap a b φ p z₀ = (x (2 * Real.pi), deriv x (2 * Real.pi)) := by
  obtain ⟨x, ⟨hx_sol, hx0, hdx0⟩, hx_uniq⟩ :=
    existsUnique_isCoupledAsymmetricOscillatorSol hφ_lip hφ_bdd hp_cont hp_per z₀.1 z₀.2
  refine ⟨x, ⟨hx_sol, hx0, hdx0, ?_⟩, fun y ⟨hy_sol, hy0, hdy0, _⟩ ↦
    hx_uniq y ⟨hy_sol, hy0, hdy0⟩⟩
  calc
    poincareFlowMap a b φ p z₀
        = poincareFlowMap a b φ p (x 0, deriv x 0) := by rw [hx0, hdx0]
    _ = (x (2 * Real.pi), deriv x (2 * Real.pi)) := poincareFlowMap_eq_of_sol hφ_lip hx_sol

/-- Forward iteration identity: `(poincareFlowMap a b φ p)^[k] (x 0, x' 0) =
(x (2kπ), x' (2kπ))` for every `k : ℕ`. -/
theorem poincareFlowMap_iterate
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsCoupledAsymmetricOscillatorSol a b φ p x) (k : ℕ) :
    (poincareFlowMap a b φ p)^[k] (x 0, deriv x 0) =
      (x (2 * (k : ℝ) * Real.pi), deriv x (2 * (k : ℝ) * Real.pi)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    let c : ℝ := 2 * (k : ℝ) * Real.pi
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x (t + c)
    have hy_sol : IsCoupledAsymmetricOscillatorSol a b φ p y :=
      isCoupledAsymmetricOscillatorSol_add_two_pi_nat hp_per hx k
    have hx_diff : Differentiable ℝ x := (isCoupledAsymmetricOscillatorSol_iff.mp hx).1
    have hy_deriv : ∀ t : ℝ, deriv y t = deriv x (t + c) := fun t ↦
      (HasDerivAt.comp_add_const t c (hx_diff (t + c)).hasDerivAt).deriv
    have hy0 : y 0 = x c := by simp [y]
    have hdy0 : deriv y 0 = deriv x c := by rw [hy_deriv 0, zero_add]
    have hstep := poincareFlowMap_eq_of_sol hφ_lip hy_sol
    rw [hy0, hdy0] at hstep
    rw [hstep, hy_deriv (2 * Real.pi)]
    have htime : 2 * Real.pi + c = 2 * ((k + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [c]; push_cast; ring
    simp only [y, htime]

/-- Backward-time iteration identity along time-reversed forcing `t ↦ p i (-t)`. -/
theorem poincareFlowMap_neg_iterate
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsCoupledAsymmetricOscillatorSol a b φ p x) (k : ℕ) :
    (poincareFlowMap a b φ (fun i t ↦ p i (-t)))^[k] (x 0, -deriv x 0) =
      (x (-(2 * (k : ℝ) * Real.pi)), -deriv x (-(2 * (k : ℝ) * Real.pi))) := by
  have hneg := isCoupledAsymmetricOscillatorSol_neg hx
  have hp_neg_per : ∀ i, Function.Periodic (fun t ↦ p i (-t)) (2 * Real.pi) := fun i t ↦ by
    have h1 := hp_per i (-(t + 2 * Real.pi))
    rw [show -(t + 2 * Real.pi) + 2 * Real.pi = -t by ring] at h1
    exact h1.symm
  have hy_deriv : ∀ t : ℝ, deriv (fun s ↦ x (-s)) t = -deriv x (-t) := fun t ↦
    deriv_comp_neg (f := x) (x := t)
  have hit := poincareFlowMap_iterate hφ_lip hp_neg_per hneg k
  simpa [hy_deriv, neg_zero] using hit

/-- Any action-angle ODE trajectory on `[0, 2π]` with positive radii coincides on `[0, 2π]`
under `actionAngleToPhase` with the unique classical oscillator solution starting at
`actionAngleToPhase n a b (q 0)`. -/
theorem eqOn_Icc_of_actionAngleODE
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    {q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t)
    (hr : ∀ t ∈ Set.Icc 0 (2 * Real.pi), 0 < (q t).2 0 ∧ 0 < (q t).2 1)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsCoupledAsymmetricOscillatorSol a b φ p x)
    (hx0 : (x 0, deriv x 0) = actionAngleToPhase n a b (q 0)) :
    Set.EqOn (fun t ↦ actionAngleToPhase n a b (q t)) (fun t ↦ (x t, deriv x t))
      (Set.Icc 0 (2 * Real.pi)) := by
  let z : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ actionAngleToPhase n a b (q t)
  let w : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (x t, deriv x t)
  have hz_deriv : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivAt z (coupledOscillatorRHS a b φ p t (z t)) t := fun t ht ↦
    hasDerivAt_actionAngleToPhase_of_hasDerivAt_actionAngleRHS h (hq t ht)
      (hr t ht).1 (hr t ht).2
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (coupledOscillatorRHS a b φ p t (w t)) t :=
    (isCoupledAsymmetricOscillatorSol_iff_hasDerivAt_prod.mp hx).2
  have hz_cont : ContinuousOn z (Set.Icc 0 (2 * Real.pi)) := fun t ht ↦
    (hz_deriv t ht).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (Set.Icc 0 (2 * Real.pi)) := fun t _ ↦
    (hw_deriv t).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.bddAbove_image hz_cont.norm
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.bddAbove_image hw_cont.norm
  obtain ⟨K, hK⟩ := coupledOscillatorRHS_lipschitzOnWith_closedBall a b φ p hφ_lip 0 (max R₁ R₂)
  exact ODE_solution_unique_of_mem_Icc_right (fun t _ ↦ hK t)
    hz_cont (fun t ht ↦ (hz_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₁ ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _))
    hw_cont (fun t _ ↦ (hw_deriv t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₂ ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩).trans (le_max_right _ _))
    hx0.symm

/-- Conjugation of `poincareFlowMap` by `actionAngleToPhase`: for any solution `q` of
`actionAngleRHS` on `[0, 2π]` with positive radii, `poincareFlowMap` sends
`actionAngleToPhase n a b (q 0)` to `actionAngleToPhase n a b (q (2π))`. -/
theorem poincareFlowMap_actionAngleToPhase
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    {q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t)
    (hr : ∀ t ∈ Set.Icc 0 (2 * Real.pi), 0 < (q t).2 0 ∧ 0 < (q t).2 1) :
    poincareFlowMap a b φ p (actionAngleToPhase n a b (q 0)) =
      actionAngleToPhase n a b (q (2 * Real.pi)) := by
  obtain ⟨x, ⟨hx_sol, hx0, hdx0, hpoinc⟩, _⟩ :=
    poincareFlowMap_spec hφ_lip hφ_bdd hp_cont hp_per (actionAngleToPhase n a b (q 0))
  have heq := eqOn_Icc_of_actionAngleODE h hφ_lip hq hr hx_sol (Prod.ext hx0 hdx0)
  have h2pi := heq ⟨Real.two_pi_pos.le, le_rfl⟩
  dsimp only at h2pi
  rw [hpoinc, ← h2pi]

end Papers.arxiv_2103_06699

end
