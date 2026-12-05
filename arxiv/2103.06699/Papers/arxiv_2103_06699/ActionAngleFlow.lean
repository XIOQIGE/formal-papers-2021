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

public import Papers.arxiv_2103_06699.ActionAngleODE
public import Papers.arxiv_2103_06699.ActionAngleMap
public import Papers.arxiv_2103_06699.ResolubilitySet
public import Papers.arxiv_2103_06699.TwoTorus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Time-`2π` Action-Angle Flow, Poincaré Remainders, and Trajectory Bounds

This module defines the canonical time-`2π` action-angle flow operator, the Poincaré asymptotic
remainders relative to `resonanceFun`, and uniform trajectory bounds used in Subsection 2.2
(`\label{subsec-poincare}`, equations `(2.17)–(2.24)`) of A. Boscaggin, W. Dambrosio, and
D. Papini, *Unbounded solutions to a system of coupled asymmetric oscillators at resonance*
(`arXiv:2103.06699v1`). Uniform asymptotic decay of `poincareRemainderG` and `poincareRemainderF`
is proved in `ActionAnglePoincare`.

## Main declarations

- **Time-`2π` action-angle flow operator**:
  - `actionAngleFlow2Pi` (`_def`, `_eq_of_sol`, `_add_two_pi_int_mul`),
    `exists_actionAngleFlow2Pi_threshold`, `exists_actionAngleFlow2Pi_uniform_bounds`: canonical
    solution operator on `[0, 2π]` staying in `{1 ≤ r_0, 1 ≤ r_1}`, `2π`-equivariance, and
    uniform radial/angular drift estimates.
- **Poincaré asymptotic remainders and conjugation**:
  - `poincareRemainderG`, `poincareRemainderF` (`_def`,
    `isPlanarTwoPiPeriodic_poincareRemainderG`, `isPlanarTwoPiPeriodic_poincareRemainderF`):
    planar `2π`-periodic remainders relative to `resonanceFun` and `planarJacobian resonanceFun`.
  - `poincareFlowMap_actionAngleToPhase_eq_lift`: exact conjugation between `poincareFlowMap` and
    `asymptoticDiscreteLift` on large-radius initial data.
- **Positivity/negativity set integral identities**:
  - `setIntegral_posSet_add_negSet`, `resonanceFun_apply_eq_setIntegral`,
    `neg_planarJacobian_resonanceFun_diag_eq_setIntegral`.

## Source correspondence

- Equations (2.14)–(2.23) (`\label{eq-stimaI}`, `\label{eq-thetapunto}`, `\label{proof1}`,
  `\label{proof2pre}`, `\label{proof2}`, `\label{proof4}`, `\label{proof6}`,
  `\label{sistema-asintotico}`): `actionAngleFlow2Pi`, `poincareRemainderG`, `poincareRemainderF`,
  `poincareFlowMap_actionAngleToPhase_eq_lift`, `exists_actionAngleFlow2Pi_uniform_bounds`.
-/

public section

namespace Papers.arxiv_2103_06699

/-! ### 1. Canonical time-`2π` action-angle flow operator -/

/-- Canonical action-angle ODE trajectory on `[0, 2π]` starting at `q₀` and remaining in
`{1 ≤ r_0, 1 ≤ r_1}`; defaults to the constant path `q₀` when no such solution exists. -/
noncomputable def actionAngleFlow2Pi
    (n : ℕ) (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  @dite _
    (∃ q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      q 0 = q₀ ∧
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t) ∧
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), 1 ≤ (q t).2 0 ∧ 1 ≤ (q t).2 1))
    (Classical.propDecidable _)
    (fun h ↦ h.choose)
    (fun _ _ ↦ q₀)

/-- Definitional expansion of `actionAngleFlow2Pi`. -/
theorem actionAngleFlow2Pi_def
    (n : ℕ) (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    actionAngleFlow2Pi n a b φ p q₀ =
      @dite _
        (∃ q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          q 0 = q₀ ∧
          (∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t) ∧
          (∀ t ∈ Set.Icc 0 (2 * Real.pi), 1 ≤ (q t).2 0 ∧ 1 ≤ (q t).2 1))
        (Classical.propDecidable _)
        (fun h ↦ h.choose)
        (fun _ _ ↦ q₀) :=
  by rfl

/-- Any action-angle ODE solution `q` on `[0, 2π]` satisfying `1 ≤ (q t).2 0` and `1 ≤ (q t).2 1`
agrees with `actionAngleFlow2Pi` on `[0, 2π]`. -/
theorem actionAngleFlow2Pi_eq_of_sol
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    {q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : ∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t)
    (hr : ∀ t ∈ Set.Icc 0 (2 * Real.pi), 1 ≤ (q t).2 0 ∧ 1 ≤ (q t).2 1) :
    Set.EqOn (actionAngleFlow2Pi n a b φ p (q 0)) q (Set.Icc 0 (2 * Real.pi)) := by
  rw [actionAngleFlow2Pi_def]
  split_ifs with hex
  · exact eqOn_Icc_actionAngleODE h hφ_lip hφ_bdd hp_cont hp_per
      hex.choose_spec.2.1 hq hex.choose_spec.2.2 hr hex.choose_spec.1
  · exact (hex ⟨q, rfl, hq, hr⟩).elim

private noncomputable def shiftAnglePath (k : Fin 2 → ℤ)
    (q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  fun t ↦ (WithLp.toLp 2 fun i ↦ (q t).1 i + 2 * Real.pi * (k i : ℝ), (q t).2)

private lemma hasDerivAt_shiftAnglePath
    {n : ℕ} (hn : 0 < n) {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    (k : Fin 2 → ℤ) {q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hq : HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t) :
    HasDerivAt (shiftAnglePath k q)
      (actionAngleRHS n a b φ p t (shiftAnglePath k q t)) t := by
  let shiftVec : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (WithLp.toLp 2 fun i ↦ 2 * Real.pi * (k i : ℝ), 0)
  have hshift_eq : shiftAnglePath k q = fun s ↦ q s + shiftVec := by
    ext s i <;> simp [shiftAnglePath, shiftVec]
  rw [hshift_eq]
  have hrhs : actionAngleRHS n a b φ p t (q t + shiftVec) = actionAngleRHS n a b φ p t (q t) := by
    have hfst : (q t + shiftVec).1 =
        WithLp.toLp 2 fun i ↦ (q t).1 i + 2 * Real.pi * (k i : ℝ) := by
      ext i; simp [shiftVec]
    have hsnd : (q t + shiftVec).2 = (q t).2 := by ext i; simp [shiftVec]
    rw [← Prod.eta (q t + shiftVec), hfst, hsnd]
    exact actionAngleRHS_add_two_pi_int_mul hn a b φ p t (q t).1 (q t).2 k
  rw [hrhs]
  exact hq.add_const shiftVec

/-- Adding `2π k` (`k : Fin 2 → ℤ`) to the initial angular coordinates shifts `actionAngleFlow2Pi`
by `(2π k, 0)` uniformly on `[0, 2π]`. -/
theorem actionAngleFlow2Pi_add_two_pi_int_mul
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (θ₀ r₀ : EuclideanSpace ℝ (Fin 2)) (k : Fin 2 → ℤ) :
    Set.EqOn
      (actionAngleFlow2Pi n a b φ p (WithLp.toLp 2 fun i ↦ θ₀ i + 2 * Real.pi * (k i : ℝ), r₀))
      (fun t ↦
        (WithLp.toLp 2 fun i ↦
            (actionAngleFlow2Pi n a b φ p (θ₀, r₀) t).1 i + 2 * Real.pi * (k i : ℝ),
          (actionAngleFlow2Pi n a b φ p (θ₀, r₀) t).2))
      (Set.Icc 0 (2 * Real.pi)) := by
  let θ₀' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ θ₀ i + 2 * Real.pi * (k i : ℝ)
  let Cond : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → Prop := fun q₀ ↦
    ∃ q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      q 0 = q₀ ∧
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t) ∧
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), 1 ≤ (q t).2 0 ∧ 1 ≤ (q t).2 1)
  have hcond_iff : Cond (θ₀', r₀) ↔ Cond (θ₀, r₀) := by
    constructor
    · rintro ⟨q, hq0, hq_ode, hq_r⟩
      refine ⟨shiftAnglePath (-k) q, ?_, ?_, ?_⟩
      · ext i <;> simp [shiftAnglePath, hq0, θ₀']
      · exact fun t ht ↦ hasDerivAt_shiftAnglePath (h 0).n_pos (-k) (hq_ode t ht)
      · exact fun t ht ↦ hq_r t ht
    · rintro ⟨q, hq0, hq_ode, hq_r⟩
      refine ⟨shiftAnglePath k q, ?_, ?_, ?_⟩
      · ext i <;> simp [shiftAnglePath, hq0, θ₀']
      · exact fun t ht ↦ hasDerivAt_shiftAnglePath (h 0).n_pos k (hq_ode t ht)
      · exact fun t ht ↦ hq_r t ht
  by_cases hc : Cond (θ₀, r₀)
  · have hc' : Cond (θ₀', r₀) := hcond_iff.mpr hc
    have hq_eq : actionAngleFlow2Pi n a b φ p (θ₀, r₀) = hc.choose := by
      rw [actionAngleFlow2Pi_def]
      split_ifs with h1
      · rfl
      · exact (h1 hc).elim
    have hq'_eq : actionAngleFlow2Pi n a b φ p (θ₀', r₀) = hc'.choose := by
      rw [actionAngleFlow2Pi_def]
      split_ifs with h1
      · rfl
      · exact (h1 hc').elim
    rw [hq_eq, hq'_eq]
    refine eqOn_Icc_actionAngleODE h hφ_lip hφ_bdd hp_cont hp_per
      hc'.choose_spec.2.1 (fun t ht ↦ hasDerivAt_shiftAnglePath (h 0).n_pos k
        (hc.choose_spec.2.1 t ht))
      hc'.choose_spec.2.2 (fun t ht ↦ hc.choose_spec.2.2 t ht) ?_
    ext i
    · change (hc'.choose 0).1 i = (shiftAnglePath k hc.choose 0).1 i
      simp only [shiftAnglePath, hc'.choose_spec.1, hc.choose_spec.1, θ₀']
    · change (hc'.choose 0).2 i = (shiftAnglePath k hc.choose 0).2 i
      simp only [shiftAnglePath, hc'.choose_spec.1, hc.choose_spec.1]
  · have hnc' : ¬ Cond (θ₀', r₀) := fun hc' ↦ hc (hcond_iff.mp hc')
    have hq_eq : actionAngleFlow2Pi n a b φ p (θ₀, r₀) = fun _ ↦ (θ₀, r₀) := by
      rw [actionAngleFlow2Pi_def]
      split_ifs with h1
      · exact (hc h1).elim
      · rfl
    have hq'_eq : actionAngleFlow2Pi n a b φ p (θ₀', r₀) = fun _ ↦ (θ₀', r₀) := by
      rw [actionAngleFlow2Pi_def]
      split_ifs with h1
      · exact (hnc' h1).elim
      · rfl
    intro t _
    simp [hq_eq, hq'_eq, θ₀']

/-- Existence of a radius threshold `R_aa ≥ 2` above which `actionAngleFlow2Pi` solves the
action-angle ODE on `[0, 2π]` with radii staying above `R_aa / 2 ≥ 1`. -/
theorem exists_actionAngleFlow2Pi_threshold
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi)) :
    ∃ R_aa : ℝ, 2 ≤ R_aa ∧
      ∀ θ₀ r₀ : EuclideanSpace ℝ (Fin 2), R_aa ≤ r₀ 0 → R_aa ≤ r₀ 1 →
        let q := actionAngleFlow2Pi n a b φ p (θ₀, r₀)
        q 0 = (θ₀, r₀) ∧
        (∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t) ∧
        (∀ t ∈ Set.Icc 0 (2 * Real.pi), ∀ i : Fin 2, R_aa / 2 ≤ (q t).2 i) := by
  obtain ⟨R_aa, hR_ge, hode⟩ := exists_actionAngleODE_Icc h hφ_lip hφ_bdd hp_cont hp_per
  refine ⟨R_aa, hR_ge, fun θ₀ r₀ hr0 hr1 ↦ ?_⟩
  obtain ⟨q₁, hq₁0, hq₁_ode, hq₁_r⟩ := hode θ₀ r₀ hr0 hr1
  have hr₁ : ∀ t ∈ Set.Icc 0 (2 * Real.pi), 1 ≤ (q₁ t).2 0 ∧ 1 ≤ (q₁ t).2 1 := fun t ht ↦
    ⟨by linarith [hq₁_r t ht 0], by linarith [hq₁_r t ht 1]⟩
  have hex : ∃ q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      q 0 = (θ₀, r₀) ∧
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t) ∧
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), 1 ≤ (q t).2 0 ∧ 1 ≤ (q t).2 1) :=
    ⟨q₁, hq₁0, hq₁_ode, hr₁⟩
  have hflow_eq : actionAngleFlow2Pi n a b φ p (θ₀, r₀) = hex.choose := by
    rw [actionAngleFlow2Pi_def]
    split_ifs
    rfl
  have heq_on : Set.EqOn hex.choose q₁ (Set.Icc 0 (2 * Real.pi)) :=
    eqOn_Icc_actionAngleODE h hφ_lip hφ_bdd hp_cont hp_per hex.choose_spec.2.1 hq₁_ode
      hex.choose_spec.2.2 hr₁ (hex.choose_spec.1.trans hq₁0.symm)
  rw [hflow_eq]
  refine ⟨hex.choose_spec.1, hex.choose_spec.2.1, fun t ht i ↦ ?_⟩
  rw [heq_on ht]
  exact hq₁_r t ht i

/-! ### 2. Poincaré remainders `G`, `F` and conjugation with `asymptoticDiscreteLift` -/

/-- Angular Poincaré remainder `G(θ₀, r₀)` relative to `resonanceFun n a b φ_inf p` for
`R_aa ≤ r₀ 0, R_aa ≤ r₀ 1`, totalized by `0` outside that region. -/
noncomputable def poincareRemainderG
    (n : ℕ) (a b : Fin 2 → ℝ) (φ : Fin 2 → ℝ → ℝ) (φ_inf : Fin 2 → ℝ)
    (p : Fin 2 → ℝ → ℝ) (R_aa : ℝ) (θ₀ r₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if R_aa ≤ r₀ 0 ∧ R_aa ≤ r₀ 1 then
    WithLp.toLp 2 fun i ↦
      r₀ i * ((actionAngleFlow2Pi n a b φ p (θ₀, r₀) (2 * Real.pi)).1 i - θ₀ i -
          2 * Real.pi * (n : ℝ)) -
        resonanceFun n a b φ_inf p θ₀ i
  else 0

/-- Definitional expansion of `poincareRemainderG`. -/
theorem poincareRemainderG_def
    (n : ℕ) (a b : Fin 2 → ℝ) (φ : Fin 2 → ℝ → ℝ) (φ_inf : Fin 2 → ℝ)
    (p : Fin 2 → ℝ → ℝ) (R_aa : ℝ) (θ₀ r₀ : EuclideanSpace ℝ (Fin 2)) :
    poincareRemainderG n a b φ φ_inf p R_aa θ₀ r₀ =
      if R_aa ≤ r₀ 0 ∧ R_aa ≤ r₀ 1 then
        WithLp.toLp 2 fun i ↦
          r₀ i * ((actionAngleFlow2Pi n a b φ p (θ₀, r₀) (2 * Real.pi)).1 i - θ₀ i -
              2 * Real.pi * (n : ℝ)) -
            resonanceFun n a b φ_inf p θ₀ i
      else 0 :=
  by rfl

/-- Radial Poincaré remainder `F(θ₀, r₀)` relative to `-planarJacobian (resonanceFun ...)` for
`R_aa ≤ r₀ 0, R_aa ≤ r₀ 1`, totalized by `0` outside that region. -/
noncomputable def poincareRemainderF
    (n : ℕ) (a b : Fin 2 → ℝ) (φ : Fin 2 → ℝ → ℝ) (φ_inf : Fin 2 → ℝ)
    (p : Fin 2 → ℝ → ℝ) (R_aa : ℝ) (θ₀ r₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if R_aa ≤ r₀ 0 ∧ R_aa ≤ r₀ 1 then
    WithLp.toLp 2 fun i ↦
      (actionAngleFlow2Pi n a b φ p (θ₀, r₀) (2 * Real.pi)).2 i - r₀ i +
        planarJacobian (resonanceFun n a b φ_inf p) θ₀ i i
  else 0

/-- Definitional expansion of `poincareRemainderF`. -/
theorem poincareRemainderF_def
    (n : ℕ) (a b : Fin 2 → ℝ) (φ : Fin 2 → ℝ → ℝ) (φ_inf : Fin 2 → ℝ)
    (p : Fin 2 → ℝ → ℝ) (R_aa : ℝ) (θ₀ r₀ : EuclideanSpace ℝ (Fin 2)) :
    poincareRemainderF n a b φ φ_inf p R_aa θ₀ r₀ =
      if R_aa ≤ r₀ 0 ∧ R_aa ≤ r₀ 1 then
        WithLp.toLp 2 fun i ↦
          (actionAngleFlow2Pi n a b φ p (θ₀, r₀) (2 * Real.pi)).2 i - r₀ i +
            planarJacobian (resonanceFun n a b φ_inf p) θ₀ i i
      else 0 :=
  by rfl

/-- For every fixed `r₀`, `θ₀ ↦ poincareRemainderG ... θ₀ r₀` is planar `2π`-periodic. -/
theorem isPlanarTwoPiPeriodic_poincareRemainderG
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ : Fin 2 → ℝ → ℝ} (φ_inf : Fin 2 → ℝ) {p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (R_aa : ℝ) (r₀ : EuclideanSpace ℝ (Fin 2)) :
    IsPlanarTwoPiPeriodic (fun θ₀ ↦ poincareRemainderG n a b φ φ_inf p R_aa θ₀ r₀) := by
  have hL_per := isPlanarTwoPiPeriodic_iff.mp (isPlanarTwoPiPeriodic_resonanceFun h φ_inf p)
  have h2pi_mem : (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨Real.two_pi_pos.le, le_rfl⟩
  rw [isPlanarTwoPiPeriodic_iff]
  refine ⟨fun θ₀ ↦ ?_, fun θ₀ ↦ ?_⟩
  · have hshift : θ₀ + (2 * Real.pi) • EuclideanSpace.single 0 1 =
        WithLp.toLp 2 fun i ↦ θ₀ i + 2 * Real.pi * ((![(1 : ℤ), 0] i) : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [poincareRemainderG_def, poincareRemainderG_def]
    split_ifs with hr
    · have hflow := actionAngleFlow2Pi_add_two_pi_int_mul h hφ_lip hφ_bdd hp_cont hp_per θ₀ r₀
        ![1, 0] h2pi_mem
      have hL := hL_per.1 θ₀
      rw [hshift]
      ext i
      have hflow_i := congrArg (fun q ↦ q.1 i) hflow
      have hL_i := congrArg (fun v ↦ v i) hL
      rw [hshift] at hL_i
      change r₀ i * ((actionAngleFlow2Pi n a b φ p (WithLp.toLp 2 fun j ↦
          θ₀ j + 2 * Real.pi * ((![(1 : ℤ), 0] j) : ℝ), r₀) (2 * Real.pi)).1 i -
          (θ₀ i + 2 * Real.pi * ((![(1 : ℤ), 0] i) : ℝ)) - 2 * Real.pi * (n : ℝ)) -
          resonanceFun n a b φ_inf p
            (WithLp.toLp 2 fun j ↦ θ₀ j + 2 * Real.pi * ((![(1 : ℤ), 0] j) : ℝ)) i =
        r₀ i * ((actionAngleFlow2Pi n a b φ p (θ₀, r₀) (2 * Real.pi)).1 i - θ₀ i -
          2 * Real.pi * (n : ℝ)) - resonanceFun n a b φ_inf p θ₀ i
      rw [hflow_i, hL_i]
      ring
    · rfl
  · have hshift : θ₀ + (2 * Real.pi) • EuclideanSpace.single 1 1 =
        WithLp.toLp 2 fun i ↦ θ₀ i + 2 * Real.pi * ((![(0 : ℤ), 1] i) : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [poincareRemainderG_def, poincareRemainderG_def]
    split_ifs with hr
    · have hflow := actionAngleFlow2Pi_add_two_pi_int_mul h hφ_lip hφ_bdd hp_cont hp_per θ₀ r₀
        ![0, 1] h2pi_mem
      have hL := hL_per.2 θ₀
      rw [hshift]
      ext i
      have hflow_i := congrArg (fun q ↦ q.1 i) hflow
      have hL_i := congrArg (fun v ↦ v i) hL
      rw [hshift] at hL_i
      change r₀ i * ((actionAngleFlow2Pi n a b φ p (WithLp.toLp 2 fun j ↦
          θ₀ j + 2 * Real.pi * ((![(0 : ℤ), 1] j) : ℝ), r₀) (2 * Real.pi)).1 i -
          (θ₀ i + 2 * Real.pi * ((![(0 : ℤ), 1] i) : ℝ)) - 2 * Real.pi * (n : ℝ)) -
          resonanceFun n a b φ_inf p
            (WithLp.toLp 2 fun j ↦ θ₀ j + 2 * Real.pi * ((![(0 : ℤ), 1] j) : ℝ)) i =
        r₀ i * ((actionAngleFlow2Pi n a b φ p (θ₀, r₀) (2 * Real.pi)).1 i - θ₀ i -
          2 * Real.pi * (n : ℝ)) - resonanceFun n a b φ_inf p θ₀ i
      rw [hflow_i, hL_i]
      ring
    · rfl

/-- For every fixed `r₀`, `θ₀ ↦ poincareRemainderF ... θ₀ r₀` is planar `2π`-periodic. -/
theorem isPlanarTwoPiPeriodic_poincareRemainderF
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ : Fin 2 → ℝ → ℝ} (φ_inf : Fin 2 → ℝ) {p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (R_aa : ℝ) (r₀ : EuclideanSpace ℝ (Fin 2)) :
    IsPlanarTwoPiPeriodic (fun θ₀ ↦ poincareRemainderF n a b φ φ_inf p R_aa θ₀ r₀) := by
  have hJ_per :=
    isPlanarTwoPiPeriodic_iff.mp (isPlanarTwoPiPeriodic_resonanceFun h φ_inf p).planarJacobian
  have h2pi_mem : (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨Real.two_pi_pos.le, le_rfl⟩
  rw [isPlanarTwoPiPeriodic_iff]
  refine ⟨fun θ₀ ↦ ?_, fun θ₀ ↦ ?_⟩
  · have hshift : θ₀ + (2 * Real.pi) • EuclideanSpace.single 0 1 =
        WithLp.toLp 2 fun i ↦ θ₀ i + 2 * Real.pi * ((![(1 : ℤ), 0] i) : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [poincareRemainderF_def, poincareRemainderF_def]
    split_ifs with hr
    · have hflow := actionAngleFlow2Pi_add_two_pi_int_mul h hφ_lip hφ_bdd hp_cont hp_per θ₀ r₀
        ![1, 0] h2pi_mem
      have hJ := hJ_per.1 θ₀
      rw [hshift]
      ext i
      have hflow_i := congrArg (fun q ↦ q.2 i) hflow
      have hJ_i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i i) hJ
      rw [hshift] at hJ_i
      change (actionAngleFlow2Pi n a b φ p (WithLp.toLp 2 fun j ↦
          θ₀ j + 2 * Real.pi * ((![(1 : ℤ), 0] j) : ℝ), r₀) (2 * Real.pi)).2 i - r₀ i +
          planarJacobian (resonanceFun n a b φ_inf p)
            (WithLp.toLp 2 fun j ↦ θ₀ j + 2 * Real.pi * ((![(1 : ℤ), 0] j) : ℝ)) i i =
        (actionAngleFlow2Pi n a b φ p (θ₀, r₀) (2 * Real.pi)).2 i - r₀ i +
          planarJacobian (resonanceFun n a b φ_inf p) θ₀ i i
      rw [hflow_i, hJ_i]
    · rfl
  · have hshift : θ₀ + (2 * Real.pi) • EuclideanSpace.single 1 1 =
        WithLp.toLp 2 fun i ↦ θ₀ i + 2 * Real.pi * ((![(0 : ℤ), 1] i) : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [poincareRemainderF_def, poincareRemainderF_def]
    split_ifs with hr
    · have hflow := actionAngleFlow2Pi_add_two_pi_int_mul h hφ_lip hφ_bdd hp_cont hp_per θ₀ r₀
        ![0, 1] h2pi_mem
      have hJ := hJ_per.2 θ₀
      rw [hshift]
      ext i
      have hflow_i := congrArg (fun q ↦ q.2 i) hflow
      have hJ_i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i i) hJ
      rw [hshift] at hJ_i
      change (actionAngleFlow2Pi n a b φ p (WithLp.toLp 2 fun j ↦
          θ₀ j + 2 * Real.pi * ((![(0 : ℤ), 1] j) : ℝ), r₀) (2 * Real.pi)).2 i - r₀ i +
          planarJacobian (resonanceFun n a b φ_inf p)
            (WithLp.toLp 2 fun j ↦ θ₀ j + 2 * Real.pi * ((![(0 : ℤ), 1] j) : ℝ)) i i =
        (actionAngleFlow2Pi n a b φ p (θ₀, r₀) (2 * Real.pi)).2 i - r₀ i +
          planarJacobian (resonanceFun n a b φ_inf p) θ₀ i i
      rw [hflow_i, hJ_i]
    · rfl

/-- Exact conjugation between `poincareFlowMap` and `asymptoticDiscreteLift` on action-angle
coordinates whenever `actionAngleFlow2Pi` solves the action-angle ODE on `[0, 2π]` with
positive radii and `R_aa > 0`. -/
theorem poincareFlowMap_actionAngleToPhase_eq_lift
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ : Fin 2 → ℝ → ℝ} (φ_inf : Fin 2 → ℝ) {p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    {R_aa : ℝ} (hR_pos : 0 < R_aa)
    {θ₀ r₀ : EuclideanSpace ℝ (Fin 2)}
    (hr0 : R_aa ≤ r₀ 0) (hr1 : R_aa ≤ r₀ 1)
    (hq_sol :
      let q := actionAngleFlow2Pi n a b φ p (θ₀, r₀)
      q 0 = (θ₀, r₀) ∧
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t) ∧
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), 0 < (q t).2 0 ∧ 0 < (q t).2 1)) :
    poincareFlowMap a b φ p (actionAngleToPhase n a b (θ₀, r₀)) =
      actionAngleToPhase n a b
        (asymptoticDiscreteLift (fun _ ↦ (n : ℤ)) (resonanceFun n a b φ_inf p)
          (poincareRemainderG n a b φ φ_inf p R_aa)
          (poincareRemainderF n a b φ φ_inf p R_aa) (θ₀, r₀)) := by
  let q := actionAngleFlow2Pi n a b φ p (θ₀, r₀)
  have hpoinc := poincareFlowMap_actionAngleToPhase h hφ_lip hφ_bdd hp_cont hp_per
    hq_sol.2.1 hq_sol.2.2
  rw [hq_sol.1] at hpoinc
  have hr_pos : ∀ i : Fin 2, r₀ i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact (hR_pos.trans_le hr0).ne'
    · exact (hR_pos.trans_le hr1).ne'
  have hG_i : ∀ i : Fin 2,
      poincareRemainderG n a b φ φ_inf p R_aa θ₀ r₀ i =
        r₀ i * ((q (2 * Real.pi)).1 i - θ₀ i - 2 * Real.pi * (n : ℝ)) -
          resonanceFun n a b φ_inf p θ₀ i := fun i ↦ by
    rw [poincareRemainderG_def]
    split_ifs with hr
    · rfl
    · exact (hr ⟨hr0, hr1⟩).elim
  have hF_i : ∀ i : Fin 2,
      poincareRemainderF n a b φ φ_inf p R_aa θ₀ r₀ i =
        (q (2 * Real.pi)).2 i - r₀ i +
          planarJacobian (resonanceFun n a b φ_inf p) θ₀ i i := fun i ↦ by
    rw [poincareRemainderF_def]
    split_ifs with hr
    · rfl
    · exact (hr ⟨hr0, hr1⟩).elim
  have hlift_eq :
      asymptoticDiscreteLift (fun _ ↦ (n : ℤ)) (resonanceFun n a b φ_inf p)
          (poincareRemainderG n a b φ φ_inf p R_aa)
          (poincareRemainderF n a b φ φ_inf p R_aa) (θ₀, r₀) =
        q (2 * Real.pi) := by
    refine Prod.ext ?_ ?_ <;> ext i
    · simp only [asymptoticDiscreteLift_fst, PiLp.toLp_apply, Int.cast_natCast, hG_i i]
      have hi := hr_pos i
      field_simp [hi]
      ring
    · simp only [asymptoticDiscreteLift_snd, PiLp.toLp_apply, hF_i i]
      ring
  rw [hpoinc, hlift_eq]

/-! ### 3. Integral identities and uniform trajectory bounds `(2.17)–(2.22)` -/

/-- Set-integral decomposition of `resonanceFun n a b φ_inf p θ₀ i` over `[0, 2π]` and the
positivity/negativity sets `J⁺_{i+1}`, `J⁻_{i+1}`. -/
theorem resonanceFun_apply_eq_setIntegral
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    (φ_inf : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    resonanceFun n a b φ_inf p θ₀ i =
      -(asymmetricGamma n (a i) / 2) *
          (∫ t in (0 : ℝ)..(2 * Real.pi),
            asymmetricCosine n (a i) (b i) (θ₀ i / (n : ℝ) + t) * p i t) +
        (asymmetricGamma n (a i) / 2) *
          (φ_inf i * (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)),
              asymmetricCosine n (a i) (b i) (θ₀ i / (n : ℝ) + t)) +
            (-φ_inf i) * (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)),
              asymmetricCosine n (a i) (b i) (θ₀ i / (n : ℝ) + t))) := by
  have hpos := setIntegral_asymmetricCosine_posSet (h i) (h (i + 1)) (θ₀ i) (θ₀ (i + 1))
  have hneg := setIntegral_asymmetricCosine_negSet (h i) (h (i + 1)) (θ₀ i) (θ₀ (i + 1))
  rw [resonanceFun_apply, scalarResonanceFun_def, hpos, hneg]
  ring

/-- Set-integral formula for the negated diagonal Jacobian entry
`-planarJacobian (resonanceFun n a b φ_inf p) θ₀ i i`. -/
theorem neg_planarJacobian_resonanceFun_diag_eq_setIntegral
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    (φ_inf : Fin 2 → ℝ) {p : Fin 2 → ℝ → ℝ} (hp : ∀ i, Continuous (p i))
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    -planarJacobian (resonanceFun n a b φ_inf p) θ₀ i i =
      (asymmetricGamma n (a i) / (2 * (n : ℝ))) *
          (∫ t in (0 : ℝ)..(2 * Real.pi),
            asymmetricSine n (a i) (b i) (θ₀ i / (n : ℝ) + t) * p i t) -
        (asymmetricGamma n (a i) / (2 * (n : ℝ))) *
          (φ_inf i * (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)),
              asymmetricSine n (a i) (b i) (θ₀ i / (n : ℝ) + t)) +
            (-φ_inf i) * (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)),
              asymmetricSine n (a i) (b i) (θ₀ i / (n : ℝ) + t))) := by
  have hpos := setIntegral_asymmetricSine_posSet (h i) (h (i + 1)) (θ₀ i) (θ₀ (i + 1))
  have hneg := setIntegral_asymmetricSine_negSet (h i) (h (i + 1)) (θ₀ i) (θ₀ (i + 1))
  rw [planarJacobian_resonanceFun_diag h φ_inf hp θ₀ i,
    deriv_scalarResonanceFun (h i) (hp i) (θ₀ i), hpos, hneg]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h i).n_pos.ne'
  field_simp [hn_ne]
  ring

/-- Splitting an integral over `[0, 2π]` into `asymmetricPosSet` and `asymmetricNegSet`. -/
theorem setIntegral_posSet_add_negSet
    {n : ℕ} {a_next b_next : ℝ} (h_next : IsResonantPair n a_next b_next)
    (θ_next : ℝ) {g : ℝ → ℝ}
    (hg : MeasureTheory.IntegrableOn g (Set.Icc (0 : ℝ) (2 * Real.pi))) :
    (∫ t in asymmetricPosSet n a_next b_next θ_next, g t) +
        (∫ t in asymmetricNegSet n a_next b_next θ_next, g t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), g t := by
  let I : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
  let P : Set ℝ := asymmetricPosSet n a_next b_next θ_next
  let N : Set ℝ := asymmetricNegSet n a_next b_next θ_next
  let Z : Set ℝ := {t ∈ I | asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t) = 0}
  have hP_sub : P ⊆ I := fun _ ht ↦ (mem_asymmetricPosSet_iff.mp ht).1
  have hN_sub : N ⊆ I := fun _ ht ↦ (mem_asymmetricNegSet_iff.mp ht).1
  have hPN_disj : Disjoint P N := Set.disjoint_left.mpr fun _ htP htN ↦
    lt_asymm (mem_asymmetricPosSet_iff.mp htP).2 (mem_asymmetricNegSet_iff.mp htN).2
  have hPN_eq : I \ Z = P ∪ N := by
    ext t
    constructor
    · rintro ⟨htI, htZ⟩
      rcases lt_or_gt_of_ne (fun heq ↦ htZ ⟨htI, heq⟩) with hlt | hgt
      · exact Or.inr (mem_asymmetricNegSet_iff.mpr ⟨htI, hlt⟩)
      · exact Or.inl (mem_asymmetricPosSet_iff.mpr ⟨htI, hgt⟩)
    · rintro (htP | htN)
      · exact ⟨hP_sub htP, fun htZ ↦ ne_of_gt (mem_asymmetricPosSet_iff.mp htP).2 htZ.2⟩
      · exact ⟨hN_sub htN, fun htZ ↦ ne_of_lt (mem_asymmetricNegSet_iff.mp htN).2 htZ.2⟩
  have hZ_meas : MeasurableSet Z := measurableSet_Icc.inter <|
    (measurableSet_singleton (0 : ℝ)).preimage
      (((continuous_asymmetricCosine h_next).comp
        (continuous_const.add continuous_id)).measurable)
  have hdiff := MeasureTheory.setIntegral_sdiff hZ_meas hg (fun _ ht ↦ ht.1)
  rw [hPN_eq, MeasureTheory.setIntegral_union hPN_disj
      (measurableSet_asymmetricNegSet n a_next b_next θ_next)
      (hg.mono_set hP_sub) (hg.mono_set hN_sub),
    MeasureTheory.setIntegral_measure_zero g (volume_asymmetricZeroSet_eq_zero h_next θ_next),
    sub_zero] at hdiff
  rw [hdiff, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]

private lemma actionAngleODE_radius_dist_le
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ} {M_φ M_p : ℝ} (hM_φ : 0 ≤ M_φ) (hM_p : 0 ≤ M_p)
    (hφ_bdd : ∀ i u, |φ i u| ≤ M_φ) (hp_bdd : ∀ i t, |p i t| ≤ M_p)
    {q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : ∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * Real.pi)) (i : Fin 2) :
    |(q t).2 i - (q 0).2 i| ≤
      2 * Real.pi * (asymmetricGamma n (a i) / (2 * (n : ℝ)) * Real.sqrt (a i) * (M_p + M_φ)) := by
  let proj2 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
  have hr_deriv : ∀ s ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivWithinAt (fun u ↦ (q u).2 i) ((actionAngleRHS n a b φ p s (q s)).2 i)
        (Set.Icc 0 (2 * Real.pi)) s := fun s hs ↦ by
    have hs' : HasDerivAt (fun u ↦ (q u).2 i) ((actionAngleRHS n a b φ p s (q s)).2 i) s := by
      simpa [proj2, Function.comp_def] using proj2.hasFDerivAt.comp_hasDerivAt s (hq s hs)
    exact hs'.hasDerivWithinAt
  let M_r : ℝ := asymmetricGamma n (a i) / (2 * (n : ℝ)) * Real.sqrt (a i) * (M_p + M_φ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h i).n_pos
  have hγ_pos : 0 < asymmetricGamma n (a i) := asymmetricGamma_pos (h i).n_pos (h i).a_pos
  have hM_r_nn : 0 ≤ M_r := by
    dsimp [M_r]
    positivity
  have hr_bound : ∀ s ∈ Set.Ico 0 (2 * Real.pi),
      ‖(actionAngleRHS n a b φ p s (q s)).2 i‖ ≤ M_r := fun s _ ↦ by
    rw [Real.norm_eq_abs, actionAngleRHS_snd_apply, abs_mul, abs_mul, abs_div,
      abs_of_pos hγ_pos, abs_of_pos (mul_pos two_pos hn_pos)]
    have h1 := abs_asymmetricSine_le (h i) ((q s).1 i / (n : ℝ))
    have h2 : |p i s - φ i (asymmetricGamma n (a (i + 1)) * (q s).2 (i + 1) *
        asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q s).1 (i + 1) / (n : ℝ)))| ≤
        M_p + M_φ := (abs_sub _ _).trans (add_le_add (hp_bdd i s) (hφ_bdd i _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (div_nonneg hγ_pos.le (by positivity))) h2
      (abs_nonneg _) (by positivity)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hr_deriv hr_bound t ht
  rw [sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt.trans ((mul_le_mul_of_nonneg_left ht.2 hM_r_nn).trans_eq (by dsimp [M_r]; ring))

private lemma actionAngleODE_angle_dist_le
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ} {M_φ M_p : ℝ} (hM_φ : 0 ≤ M_φ) (hM_p : 0 ≤ M_p)
    (hφ_bdd : ∀ i u, |φ i u| ≤ M_φ) (hp_bdd : ∀ i t, |p i t| ≤ M_p)
    {q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : ∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t)
    {r_lo : ℝ} (hr_lo_pos : 0 < r_lo)
    (i : Fin 2) (hr_ge : ∀ t ∈ Set.Icc 0 (2 * Real.pi), r_lo / 2 ≤ (q t).2 i)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
    |(q t).1 i - ((q 0).1 i + (n : ℝ) * t)| ≤
      2 * Real.pi *
        (asymmetricGamma n (a i) * max 1 (Real.sqrt (a i / b i)) * (M_p + M_φ)) / r_lo := by
  let proj1 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
  let g : ℝ → ℝ := fun u ↦ (q u).1 i - (n : ℝ) * u
  let M_ang : ℝ :=
    asymmetricGamma n (a i) * max 1 (Real.sqrt (a i / b i)) * (M_p + M_φ) / r_lo
  have hγ_pos : 0 < asymmetricGamma n (a i) := asymmetricGamma_pos (h i).n_pos (h i).a_pos
  have hB : (0 : ℝ) ≤ max 1 (Real.sqrt (a i / b i)) := le_trans zero_le_one (le_max_left _ _)
  have hMang_nn : 0 ≤ M_ang := by
    dsimp [M_ang]
    positivity
  have hg_deriv : ∀ s ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivWithinAt g ((actionAngleRHS n a b φ p s (q s)).1 i - (n : ℝ))
        (Set.Icc 0 (2 * Real.pi)) s := fun s hs ↦ by
    have hs1 : HasDerivAt (fun u ↦ (q u).1 i) ((actionAngleRHS n a b φ p s (q s)).1 i) s := by
      simpa [proj1, Function.comp_def] using proj1.hasFDerivAt.comp_hasDerivAt s (hq s hs)
    have hs2 : HasDerivAt (fun u ↦ (n : ℝ) * u) (n : ℝ) s := by
      simpa using (hasDerivAt_id s).const_mul (n : ℝ)
    exact (hs1.sub hs2).hasDerivWithinAt
  have hg_bound : ∀ s ∈ Set.Ico 0 (2 * Real.pi),
      ‖(actionAngleRHS n a b φ p s (q s)).1 i - (n : ℝ)‖ ≤ M_ang := fun s hs ↦ by
    rw [Real.norm_eq_abs, actionAngleRHS_fst_apply,
      show (n : ℝ) - _ - (n : ℝ) = -((asymmetricGamma n (a i) / (2 * (q s).2 i)) *
        asymmetricCosine n (a i) (b i) ((q s).1 i / (n : ℝ)) *
        (p i s - φ i (asymmetricGamma n (a (i + 1)) * (q s).2 (i + 1) *
          asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q s).1 (i + 1) / (n : ℝ))))) by ring,
      abs_neg, abs_mul, abs_mul, abs_div, abs_of_pos hγ_pos]
    have hs_ge : r_lo / 2 ≤ (q s).2 i := hr_ge s (Set.Ico_subset_Icc_self hs)
    have hinv : asymmetricGamma n (a i) / |2 * (q s).2 i| ≤ asymmetricGamma n (a i) / r_lo := by
      rw [abs_of_pos (by linarith)]
      exact div_le_div_of_nonneg_left hγ_pos.le hr_lo_pos (by linarith)
    have hC := abs_asymmetricCosine_le (h i) ((q s).1 i / (n : ℝ))
    have hpf : |p i s - φ i (asymmetricGamma n (a (i + 1)) * (q s).2 (i + 1) *
        asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q s).1 (i + 1) / (n : ℝ)))| ≤
        M_p + M_φ := (abs_sub _ _).trans (add_le_add (hp_bdd i s) (hφ_bdd i _))
    have h1 := mul_le_mul (mul_le_mul hinv hC (abs_nonneg _) (div_nonneg hγ_pos.le hr_lo_pos.le))
      hpf (abs_nonneg _) (by positivity)
    exact h1.trans_eq (by dsimp [M_ang]; ring)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hg_deriv hg_bound t ht
  rw [sub_zero, Real.norm_eq_abs] at hmvt
  have hdiff : g t - g 0 = (q t).1 i - ((q 0).1 i + (n : ℝ) * t) := by
    dsimp [g]; ring
  rw [hdiff] at hmvt
  exact hmvt.trans (by
    calc
      M_ang * t ≤ M_ang * (2 * Real.pi) := mul_le_mul_of_nonneg_left ht.2 hMang_nn
      _ = _ := by dsimp [M_ang]; ring)

/-- Uniform radial and angular bounds on `[0, 2π]` for `actionAngleFlow2Pi` (`\label{eq-stimaI}`,
`\label{eq-thetapunto}`, `\label{proof1}`). -/
theorem exists_actionAngleFlow2Pi_uniform_bounds
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi)) :
    ∃ (M_φ M_p C_r K_θ : ℝ),
      0 ≤ M_φ ∧ 0 ≤ M_p ∧ 0 ≤ C_r ∧ 0 ≤ K_θ ∧
      (∀ i u, |φ i u| ≤ M_φ) ∧ (∀ i t, |p i t| ≤ M_p) ∧
      ∃ R_ex : ℝ, 2 ≤ R_ex ∧
        ∀ θ₀ r₀ : EuclideanSpace ℝ (Fin 2), R_ex ≤ r₀ 0 → R_ex ≤ r₀ 1 →
          4 * C_r ≤ r₀ 0 → 4 * C_r ≤ r₀ 1 →
          let q := actionAngleFlow2Pi n a b φ p (θ₀, r₀)
          q 0 = (θ₀, r₀) ∧
          (∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt q (actionAngleRHS n a b φ p t (q t)) t) ∧
          (∀ t ∈ Set.Icc 0 (2 * Real.pi), ∀ i : Fin 2,
            r₀ i / 2 ≤ (q t).2 i ∧ |(q t).2 i - r₀ i| ≤ C_r ∧
              |(q t).1 i - (θ₀ i + (n : ℝ) * t)| ≤ K_θ / r₀ i) := by
  have hφ_lip' := hφ_lip
  have hφ_bdd' : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M := hφ_bdd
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
  let Γ : ℝ := max (asymmetricGamma n (a 0)) (asymmetricGamma n (a 1))
  let B_C : ℝ := max (max 1 (Real.sqrt (a 0 / b 0))) (max 1 (Real.sqrt (a 1 / b 1)))
  let B_S : ℝ := max (Real.sqrt (a 0)) (Real.sqrt (a 1))
  let C_r : ℝ := 2 * Real.pi * ((Γ / (2 * (n : ℝ))) * B_S * (M_p + M_φ))
  let K_θ : ℝ := 2 * Real.pi * (Γ * B_C * (M_p + M_φ))
  have hΓ : 0 ≤ Γ := le_trans (asymmetricGamma_pos (h 0).n_pos (h 0).a_pos).le (le_max_left _ _)
  have hBC : 0 ≤ B_C :=
    le_trans zero_le_one (le_trans (le_max_left 1 _) (le_max_left _ _))
  have hBS : 0 ≤ B_S := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hCr_nn : 0 ≤ C_r := by positivity
  have hKθ_nn : 0 ≤ K_θ := by positivity
  obtain ⟨R_ex, hR_ge, hflow⟩ :=
    exists_actionAngleFlow2Pi_threshold h hφ_lip' hφ_bdd' hp_cont hp_per
  refine ⟨M_φ, M_p, C_r, K_θ, hM_φ_nn, hM_p_nn, hCr_nn, hKθ_nn, hφ_all, hp_all,
    R_ex, hR_ge, fun θ₀ r₀ hr0 hr1 hc0 hc1 ↦ ?_⟩
  obtain ⟨hq0, hq_ode, _⟩ := hflow θ₀ r₀ hr0 hr1
  have hr_dist : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ∀ i : Fin 2,
      |(actionAngleFlow2Pi n a b φ p (θ₀, r₀) t).2 i - r₀ i| ≤ C_r := fun t ht i ↦ by
    have h1 := actionAngleODE_radius_dist_le h hM_φ_nn hM_p_nn hφ_all hp_all hq_ode ht i
    rw [hq0] at h1
    have hγ_le : asymmetricGamma n (a i) ≤ Γ := by
      fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    have hS_le : Real.sqrt (a i) ≤ B_S := by
      fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    refine h1.trans ?_
    dsimp [C_r]
    gcongr
  have hr_half : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ∀ i : Fin 2,
      r₀ i / 2 ≤ (actionAngleFlow2Pi n a b φ p (θ₀, r₀) t).2 i := fun t ht i ↦ by
    have hc : 4 * C_r ≤ r₀ i := by fin_cases i <;> [exact hc0; exact hc1]
    have hd := (abs_le.mp (hr_dist t ht i)).1
    linarith
  have hθ_dist : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ∀ i : Fin 2,
      |(actionAngleFlow2Pi n a b φ p (θ₀, r₀) t).1 i - (θ₀ i + (n : ℝ) * t)| ≤ K_θ / r₀ i :=
    fun t ht i ↦ by
      have hr0_ge : R_ex ≤ r₀ i := by fin_cases i <;> [exact hr0; exact hr1]
      have hr0_pos : 0 < r₀ i := lt_of_lt_of_le (by linarith) hr0_ge
      have h1 := actionAngleODE_angle_dist_le h hM_φ_nn hM_p_nn hφ_all hp_all hq_ode hr0_pos i
        (fun s hs ↦ hr_half s hs i) ht
      rw [hq0] at h1
      have hγ_le : asymmetricGamma n (a i) ≤ Γ := by
        fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
      have hC_le : max 1 (Real.sqrt (a i / b i)) ≤ B_C := by
        fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
      refine h1.trans ?_
      dsimp [K_θ]
      gcongr
  exact ⟨hq0, hq_ode, fun t ht i ↦ ⟨hr_half t ht i, hr_dist t ht i, hθ_dist t ht i⟩⟩

end Papers.arxiv_2103_06699

end
