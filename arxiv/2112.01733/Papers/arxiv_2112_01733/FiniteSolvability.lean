/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Alberto G. Setti, Radosław
   K. Wojciechowski, "The generalized porous medium equation on graphs: existence and uniqueness
   of solutions with $$\ell ^1$$ data", arXiv:2112.01733, https://arxiv.org/abs/2112.01733, DOI:
   https://doi.org/10.1007/s00526-022-02249-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_01733.Accretivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2112_01733.ComparisonAndExhaustion

/-!
# Finite-Graph Nonlinear Elliptic Solvability (Step I of Theorem 1)

Formalizes Step I of Theorem 1 (`\label{thm:main1}`, `lines 1249–1303`) of Davide Bianchi,
Alberto G. Setti, and Radosław K. Wojciechowski, *The generalized porous medium equation on graphs:
existence and uniqueness of solutions with $\ell^1$ data* (`arXiv:2112.01733v2`).

In the paper, finite-graph solvability of $(\Psi + \lambda \Delta) v = g$ invokes Willson's
theorem on diagonally dominant $M$-matrices. We prove the full finite-graph solvability theorem
directly under standard Lean axioms via coercive variational minimization of the convex energy
functional
$$
E(v) = \sum_{x \in X} \mu(x)\bigl(P_\psi(v(x)) - g(x) v(x)\bigr)
  + \frac{\lambda}{4}\sum_{x, y \in X} w(x, y)(v(x) - v(y))^2
  + \frac{\lambda}{2}\sum_{x \in X} \kappa(x) v(x)^2,
\qquad P_\psi(t) = \int_0^t \psi(s)\,ds,
$$
establishing finite-graph existence, uniqueness, $\ell^1$ contractivity $\|u\|_1 \le \|g\|_1$,
nonnegativity/nonpositivity preservation, and Dirichlet subgraph specializations without requiring
connectedness (`GPME.comparison_finite`).

## Main declarations

- **Variational antiderivative & coercivity**: `GPME.psiPrimitive`,
  `GPME.psiPrimitive_nonneg`, `GPME.hasDerivAt_psiPrimitive`,
  `GPME.continuous_psiPrimitive`, `GPME.linear_le_psiPrimitive_sub_mul`.
- **Finite-graph variational energy & Euler–Lagrange equation**: `GPME.gpmeEnergy`,
  `GPME.hasDerivAt_gpmeEnergy_update`.
- **Step I finite-graph solvability & properties (`lines 1249–1303`)**:
  `GPME.existsUnique_schrodinger_solve_finite`,
  `GPME.existsUnique_gpmeOp_solve_finite`,
  `GPME.norm_le_of_gpmeOp_solve_finite`,
  `GPME.nonneg_of_gpmeOp_solve_finite`,
  `GPME.nonpos_of_gpmeOp_solve_finite`,
  `GPME.existsUnique_dirichlet_solve_finite`.
- **Positive, negative, and Remark 10 counterexample witnesses**:
  `GPME.fin2_gpmeOp_solve_nonneg_witness`, `GPME.not_surjective_schrodinger_bounded_map`,
  `GPME.not_rem_omega_lmin_literal_rhs`.

## Source correspondence

- `GPMEgraphs_REVISED-FINAL.tex` (`arXiv:2112.01733v2`):
  - Section 4.1 Step I (`\label{eq:step-I-1.0}`, `\label{eq:step-I-1}`, `\label{eq:step-I-3}`,
    `lines 1249–1303`): `GPME.existsUnique_schrodinger_solve_finite`,
    `GPME.existsUnique_gpmeOp_solve_finite`, `GPME.norm_le_of_gpmeOp_solve_finite`,
    `GPME.nonneg_of_gpmeOp_solve_finite`, `GPME.nonpos_of_gpmeOp_solve_finite`,
    `GPME.existsUnique_dirichlet_solve_finite`.

## References

- D. Bianchi, A. G. Setti, and R. K. Wojciechowski, *The generalized porous medium equation on
  graphs: existence and uniqueness of solutions with $\ell^1$ data*, Calc. Var. Partial
  Differential Equations 61 (2022), Art. 171, `arXiv:2112.01733v2`.
- A. N. Willson Jr., *On the solutions of equations for nonlinear resistive networks*, Bell Syst.
  Tech. J. 47 (1968), 1755–1773.
-/

@[expose] public section

open WeightedGraph
open scoped ENNReal

namespace Papers.arxiv_2112_01733.GPME

/-! ### Variational Antiderivative $P_\psi(t) = \int_0^t \psi(s)\,ds$ and Coercivity -/

section VariationalPrimitive

/-- Variational antiderivative $P_\psi(t) = \int_0^t \psi(s)\,ds$ of an admissible filtration map
or inverse $\psi : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def psiPrimitive (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ψ s

lemma psiPrimitive_def (ψ : ℝ → ℝ) (t : ℝ) :
    psiPrimitive ψ t = ∫ s in (0 : ℝ)..t, ψ s := rfl

@[simp, grind =]
lemma psiPrimitive_zero (ψ : ℝ → ℝ) : psiPrimitive ψ 0 = 0 := by
  simp [psiPrimitive_def]

/-- Fundamental theorem of calculus for `psiPrimitive`: if `ψ` is continuous, then
`HasDerivAt (psiPrimitive ψ) (ψ t) t`. -/
theorem hasDerivAt_psiPrimitive {ψ : ℝ → ℝ} (hψ : Continuous ψ) (t : ℝ) :
    HasDerivAt (psiPrimitive ψ) (ψ t) t :=
  intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable 0 t)
    (hψ.stronglyMeasurableAtFilter _ _) hψ.continuousAt

/-- Continuity of `psiPrimitive ψ` when `ψ` is continuous. -/
theorem continuous_psiPrimitive {ψ : ℝ → ℝ} (hψ : Continuous ψ) : Continuous (psiPrimitive ψ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_psiPrimitive hψ t).continuousAt

/-- Nonnegativity of $P_\psi(t) = \int_0^t \psi(s)\,ds$ whenever $\psi$ is monotone with
$\psi(0) = 0$. -/
theorem psiPrimitive_nonneg {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ0 : ψ 0 = 0) (t : ℝ) :
    0 ≤ psiPrimitive ψ t := by
  rw [psiPrimitive_def]
  rcases le_total 0 t with ht | ht
  · refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
    exact hψ0 ▸ hψ_mono hs.1
  · rw [intervalIntegral.integral_symm t 0, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
    exact neg_nonneg.mpr (hψ0 ▸ hψ_mono hs.2)

/-- Linear coercivity lower bound for $P_\psi(t) - c t$: if `hψ : IsFiltrationMap ψ` and `c : ℝ`,
there exists $C \ge 0$ such that $|t| - C \le P_\psi(t) - c t$ for all $t \in \mathbb{R}$. -/
theorem linear_le_psiPrimitive_sub_mul {ψ : ℝ → ℝ} (hψ : IsFiltrationMap ψ) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| - C ≤ psiPrimitive ψ t - c * t := by
  obtain ⟨a, ha_eq⟩ := hψ.surjective (-(|c| + 1))
  obtain ⟨b, hb_eq⟩ := hψ.surjective (|c| + 1)
  have ha_neg : a < 0 := hψ.apply_neg_iff.mp (by rw [ha_eq]; linarith [abs_nonneg c])
  have hb_pos : 0 < b := hψ.apply_pos_iff.mp (by rw [hb_eq]; linarith [abs_nonneg c])
  let M : ℝ := max (-a) b
  have hM_pos : 0 < M := lt_max_of_lt_right hb_pos
  refine ⟨(|c| + 2) * M, by positivity, fun t ↦ ?_⟩
  have hψ_cont := hψ.continuous
  have hprim_nn : ∀ s, 0 ≤ psiPrimitive ψ s := psiPrimitive_nonneg hψ.monotone hψ.map_zero
  rcases le_or_gt b t with hbt | htb
  · have hsub : psiPrimitive ψ t - psiPrimitive ψ b = ∫ s in b..t, ψ s := by
      rw [psiPrimitive_def, psiPrimitive_def]
      exact intervalIntegral.integral_interval_sub_left (hψ_cont.intervalIntegrable 0 t)
        (hψ_cont.intervalIntegrable 0 b)
    have hint : (|c| + 1) * (t - b) ≤ ∫ s in b..t, ψ s := by
      have h1 : ∫ s in b..t, (|c| + 1 : ℝ) ≤ ∫ s in b..t, ψ s := by
        refine intervalIntegral.integral_mono_on hbt intervalIntegrable_const
          (hψ_cont.intervalIntegrable b t) fun s hs ↦ ?_
        rw [← hb_eq]
        exact hψ.monotone hs.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      calc (|c| + 1) * (t - b) = (t - b) * (|c| + 1) := mul_comm _ _
        _ ≤ ∫ s in b..t, ψ s := h1
    have ht_nonneg : 0 ≤ t := hb_pos.le.trans hbt
    have hbM : b ≤ M := le_max_right (-a) b
    have hpb : 0 ≤ psiPrimitive ψ b := hprim_nn b
    have hct : c * t ≤ |c| * t := mul_le_mul_of_nonneg_right (le_abs_self c) ht_nonneg
    have hbM' : (|c| + 1) * b ≤ (|c| + 1) * M := mul_le_mul_of_nonneg_left hbM (by positivity)
    rw [abs_of_nonneg ht_nonneg]
    linarith [hM_pos]
  · rcases le_or_gt t a with hta | hat
    · have hsub : psiPrimitive ψ t - psiPrimitive ψ a = ∫ s in t..a, (-ψ s) := by
        rw [psiPrimitive_def, psiPrimitive_def,
          intervalIntegral.integral_interval_sub_left (hψ_cont.intervalIntegrable 0 t)
            (hψ_cont.intervalIntegrable 0 a),
          intervalIntegral.integral_symm t a, ← intervalIntegral.integral_neg]
      have hint : (|c| + 1) * (a - t) ≤ ∫ s in t..a, (-ψ s) := by
        have h1 : ∫ s in t..a, (|c| + 1 : ℝ) ≤ ∫ s in t..a, (-ψ s) := by
          refine intervalIntegral.integral_mono_on hta intervalIntegrable_const
            (hψ_cont.neg.intervalIntegrable t a) fun s hs ↦ ?_
          have hs_le : ψ s ≤ ψ a := hψ.monotone hs.2
          rw [ha_eq] at hs_le
          linarith
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        calc (|c| + 1) * (a - t) = (a - t) * (|c| + 1) := mul_comm _ _
          _ ≤ ∫ s in t..a, (-ψ s) := h1
      have ht_nonpos : t ≤ 0 := hta.trans ha_neg.le
      have haM : -a ≤ M := le_max_left (-a) b
      have hpa : 0 ≤ psiPrimitive ψ a := hprim_nn a
      have hct : c * t ≤ |c| * (-t) := by
        have h1 := le_abs_self (c * t)
        rw [abs_mul, abs_of_nonpos ht_nonpos] at h1
        exact h1
      have haM' : (|c| + 1) * (-a) ≤ (|c| + 1) * M :=
        mul_le_mul_of_nonneg_left haM (by positivity)
      rw [abs_of_nonpos ht_nonpos]
      linarith [hM_pos]
    · have hta_abs : |t| ≤ M := by
        rw [abs_le]
        exact ⟨by linarith [hat, le_max_left (-a) b], by linarith [htb, le_max_right (-a) b]⟩
      have hct : c * t ≤ |c| * M := by
        calc c * t ≤ |c * t| := le_abs_self _
          _ = |c| * |t| := abs_mul c t
          _ ≤ |c| * M := mul_le_mul_of_nonneg_left hta_abs (abs_nonneg c)
      have hpt : 0 ≤ psiPrimitive ψ t := hprim_nn t
      nlinarith [abs_nonneg c, hM_pos]

end VariationalPrimitive

/-! ### Finite-Graph Variational Energy and Euler–Lagrange Equation -/

section VariationalEnergy

variable {X : Type*}

/-- Convex variational energy functional
$E(v) = \sum_x \mu(x)(P_\psi(v(x)) - g(x) v(x)) + \frac{\lambda}{4}\sum_{x, y} w(x, y)
(v(x) - v(y))^2 + \frac{\lambda}{2}\sum_x \kappa(x) v(x)^2$ whose Euler–Lagrange equation is
$(\Psi + \lambda \Delta) v = g$. -/
noncomputable def gpmeEnergy [Fintype X] (w : X → X → ℝ) (κ μ : X → ℝ) (ψ : ℝ → ℝ)
    (g : X → ℝ) (lam : ℝ) (v : X → ℝ) : ℝ :=
  (∑ x : X, μ x * (psiPrimitive ψ (v x) - g x * v x)) +
    (lam / 4) * (∑ x : X, ∑ y : X, w x y * (v x - v y) ^ 2) +
    (lam / 2) * (∑ x : X, κ x * (v x) ^ 2)

lemma gpmeEnergy_def [Fintype X] (w : X → X → ℝ) (κ μ : X → ℝ) (ψ : ℝ → ℝ) (g : X → ℝ)
    (lam : ℝ) (v : X → ℝ) :
    gpmeEnergy w κ μ ψ g lam v =
      (∑ x : X, μ x * (psiPrimitive ψ (v x) - g x * v x)) +
        (lam / 4) * (∑ x : X, ∑ y : X, w x y * (v x - v y) ^ 2) +
        (lam / 2) * (∑ x : X, κ x * (v x) ^ 2) :=
  rfl

@[simp]
lemma gpmeEnergy_zero [Fintype X] (w : X → X → ℝ) (κ μ : X → ℝ) (ψ : ℝ → ℝ) (g : X → ℝ)
    (lam : ℝ) :
    gpmeEnergy w κ μ ψ g lam 0 = 0 := by
  simp [gpmeEnergy_def]

/-- Continuity of `gpmeEnergy` on `X → ℝ` whenever `ψ` is continuous. -/
theorem continuous_gpmeEnergy [Fintype X] (w : X → X → ℝ) (κ μ : X → ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (g : X → ℝ) (lam : ℝ) : Continuous (gpmeEnergy w κ μ ψ g lam) := by
  have heq : gpmeEnergy w κ μ ψ g lam = fun v ↦
      (∑ x : X, μ x * (psiPrimitive ψ (v x) - g x * v x)) +
        (lam / 4) * (∑ x : X, ∑ y : X, w x y * (v x - v y) ^ 2) +
        (lam / 2) * (∑ x : X, κ x * (v x) ^ 2) :=
    funext fun v ↦ gpmeEnergy_def w κ μ ψ g lam v
  rw [heq]
  have hprim := continuous_psiPrimitive hψ
  fun_prop

private noncomputable def coordPerturb [DecidableEq X] (v : X → ℝ) (z : X) (t : ℝ) (x : X) : ℝ :=
  v x + if x = z then t else 0

@[simp]
private lemma coordPerturb_zero [DecidableEq X] (v : X → ℝ) (z : X) :
    coordPerturb v z 0 = v := by
  ext x; simp [coordPerturb]

private lemma coordPerturb_apply_self [DecidableEq X] (v : X → ℝ) (z : X) (t : ℝ) :
    coordPerturb v z t z = v z + t := by
  simp [coordPerturb]

private lemma coordPerturb_apply_of_ne [DecidableEq X] (v : X → ℝ) {z x : X} (hx : x ≠ z) (t : ℝ) :
    coordPerturb v z t x = v x := by
  simp [coordPerturb, hx]

/-- Directional derivative of `t ↦ gpmeEnergy ... (Function.update v z (v z + t))` at `t = 0`:
equals `μ z * (ψ (v z) - g z + lam * weightedSchrodinger w κ μ v z)`. -/
theorem hasDerivAt_gpmeEnergy_update [Fintype X] [DecidableEq X] {w : X → X → ℝ}
    (hw : IsGraphWeight w) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (g : X → ℝ) (lam : ℝ) (v : X → ℝ) (z : X) :
    HasDerivAt (fun t ↦ gpmeEnergy w κ μ ψ g lam (Function.update v z (v z + t)))
      (μ z * (ψ (v z) - g z + lam * weightedSchrodinger w κ μ v z)) 0 := by
  have hupd_eq : ∀ t, Function.update v z (v z + t) = coordPerturb v z t :=
    fun t ↦ funext fun x ↦ by
    by_cases hx : x = z
    · subst hx; simp [coordPerturb]
    · simp [Function.update, coordPerturb, hx]
  simp_rw [hupd_eq]
  let potTerm : ℝ → ℝ :=
    fun t ↦ ∑ x : X, μ x * (psiPrimitive ψ (coordPerturb v z t x) - g x * coordPerturb v z t x)
  have hpot : HasDerivAt potTerm (μ z * (ψ (v z) - g z)) 0 := by
    have hsum : ∀ x : X, HasDerivAt
        (fun t ↦ μ x * (psiPrimitive ψ (coordPerturb v z t x) - g x * coordPerturb v z t x))
        (if x = z then μ z * (ψ (v z) - g z) else 0) 0 := fun x ↦ by
      by_cases hx : x = z
      · subst hx
        simp only [↓reduceIte, coordPerturb_apply_self]
        have h1 : HasDerivAt (fun t : ℝ ↦ psiPrimitive ψ (v x + t)) (ψ (v x)) 0 := by
          have hadd : HasDerivAt (fun t : ℝ ↦ v x + t) 1 0 := (hasDerivAt_id 0).const_add (v x)
          simpa [Function.comp_def, add_zero] using
            (hasDerivAt_psiPrimitive hψ (v x + 0)).comp 0 hadd
        have h2 : HasDerivAt (fun t : ℝ ↦ g x * (v x + t)) (g x) 0 := by
          have hadd : HasDerivAt (fun t : ℝ ↦ v x + t) 1 0 := (hasDerivAt_id 0).const_add (v x)
          simpa using hadd.const_mul (g x)
        exact (h1.sub h2).const_mul (μ x)
      · simp only [hx, ↓reduceIte, coordPerturb_apply_of_ne v hx]
        exact hasDerivAt_const 0 _
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset X)) fun x _ ↦ hsum x
    simpa [potTerm] using hs
  let c₀ : ℝ := ∑ x : X, ∑ y : X, w x y * (v x - v y) ^ 2
  let c₁ : ℝ := ∑ x : X, ∑ y : X,
    2 * w x y * (v x - v y) * ((if x = z then (1 : ℝ) else 0) - if y = z then 1 else 0)
  let c₂ : ℝ := ∑ x : X, ∑ y : X,
    w x y * ((if x = z then (1 : ℝ) else 0) - if y = z then 1 else 0) ^ 2
  have hedge_eq : ∀ t, (∑ x : X, ∑ y : X,
        w x y * (coordPerturb v z t x - coordPerturb v z t y) ^ 2) =
      c₀ + c₁ * t + c₂ * t ^ 2 := fun t ↦ by
    dsimp only [c₀, c₁, c₂]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [coordPerturb]
    by_cases hx : x = z <;> by_cases hy : y = z <;> simp [hx, hy] <;> ring
  have hc₁_eq : c₁ = 4 * ∑ y : X, w z y * (v z - v y) := by
    dsimp only [c₁]
    have hsplit : ∀ x y : X,
        2 * w x y * (v x - v y) * ((if x = z then (1 : ℝ) else 0) - if y = z then 1 else 0) =
          (if x = z then 2 * w z y * (v z - v y) else 0) +
            (if y = z then 2 * w z x * (v z - v x) else 0) := fun x y ↦ by
      by_cases hx : x = z <;> by_cases hy : y = z
      · subst hx hy; simp [hw.diag]
      · subst hx; simp [hy]
      · subst hy; rw [hw.symm x y]; simp [hx]; ring
      · simp [hx, hy]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ x : X, ∑ y : X, if x = z then 2 * w z y * (v z - v y) else 0) =
        2 * ∑ y : X, w z y * (v z - v y) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    have h2 : (∑ x : X, ∑ y : X, if y = z then 2 * w z x * (v z - v x) else 0) =
        2 * ∑ x : X, w z x * (v z - v x) := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    rw [h1, h2]
    ring
  have hedge : HasDerivAt
      (fun t ↦ (lam / 4) * ∑ x : X, ∑ y : X,
        w x y * (coordPerturb v z t x - coordPerturb v z t y) ^ 2)
      (lam * ∑ y : X, w z y * (v z - v y)) 0 := by
    simp_rw [hedge_eq]
    have hpoly : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) c₁ 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t) c₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₁).const_add c₀
      have h2 : HasDerivAt (fun t : ℝ ↦ c₂ * t ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂)
      simpa using h1.fun_add h2
    have hscaled := hpoly.const_mul (lam / 4)
    convert hscaled using 1
    rw [hc₁_eq]
    ring
  let k₀ : ℝ := ∑ x : X, κ x * v x ^ 2
  let k₁ : ℝ := 2 * κ z * v z
  let k₂ : ℝ := κ z
  have hkill_eq : ∀ t, (∑ x : X, κ x * (coordPerturb v z t x) ^ 2) =
      k₀ + k₁ * t + k₂ * t ^ 2 := fun t ↦ by
    have hsingle : ∀ x : X, κ x * (coordPerturb v z t x) ^ 2 =
        κ x * v x ^ 2 + (if x = z then k₁ * t + k₂ * t ^ 2 else 0) := fun x ↦ by
      by_cases hx : x = z
      · subst hx; simp [coordPerturb, k₁, k₂]; ring
      · simp [coordPerturb, hx]
    simp_rw [hsingle, Finset.sum_add_distrib]
    simp [k₀]
    ring
  have hkill : HasDerivAt
      (fun t ↦ (lam / 2) * ∑ x : X, κ x * (coordPerturb v z t x) ^ 2)
      (lam * κ z * v z) 0 := by
    simp_rw [hkill_eq]
    have hpoly : HasDerivAt (fun t : ℝ ↦ k₀ + k₁ * t + k₂ * t ^ 2) k₁ 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ k₀ + k₁ * t) k₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k₁).const_add k₀
      have h2 : HasDerivAt (fun t : ℝ ↦ k₂ * t ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul k₂)
      simpa using h1.fun_add h2
    convert hpoly.const_mul (lam / 2) using 1
    dsimp only [k₁]
    ring
  have htot := (hpot.add hedge).add hkill
  refine htot.congr_deriv ?_
  rw [weightedSchrodinger_eq_add_div, formalLaplacian_def, tsum_fintype]
  have hμ0 : μ z ≠ 0 := (hμ z).ne'
  field_simp [hμ0]
  ring

end VariationalEnergy

/-! ### Step I: Finite-Graph Solvability, Contraction, Sign Preservation, and Dirichlet Subgraphs -/

section FiniteSolvability

variable {X : Type*}

private lemma exists_schrodinger_solve_finite_aux [Finite X] {w : X → X → ℝ}
    (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    {ψ : ℝ → ℝ} (hψ : IsFiltrationMap ψ) {lam : ℝ} (hlam : 0 < lam) (g : X → ℝ) :
    ∃ v : X → ℝ, ∀ x : X, ψ (v x) + lam * weightedSchrodinger w κ μ v x = g x := by
  classical
  let instF : Fintype X := Fintype.ofFinite X
  by_cases hne : Nonempty X
  swap
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact ⟨isEmptyElim, fun x ↦ isEmptyElim x⟩
  have : Nonempty X := hne
  have hC_exists : ∀ x : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| - C ≤ psiPrimitive ψ t - g x * t :=
    fun x ↦ linear_le_psiPrimitive_sub_mul hψ (g x)
  choose C hC_nn hC_bd using hC_exists
  let Ctot : ℝ := ∑ x : X, μ x * C x
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x).le (hC_nn x)
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ (Ctot + 1) / μ x) + 1
  have hR_pos : 0 < R := by
    obtain ⟨x₀⟩ := hne
    have h1 : 0 < (Ctot + 1) / μ x₀ := div_pos (by linarith) (hμ x₀)
    have h2 : (Ctot + 1) / μ x₀ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ (Ctot + 1) / μ x) :=
      Finset.le_sup' (fun x ↦ (Ctot + 1) / μ x) (Finset.mem_univ x₀)
    exact add_pos (h1.trans_le h2) zero_lt_one
  let K : Set (X → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨0, fun _ _ ↦ ⟨neg_nonpos.mpr hR_pos.le, hR_pos.le⟩⟩
  have hE_cont := continuous_gpmeEnergy w κ μ hψ.continuous g lam
  obtain ⟨v, _, hv_min⟩ := hK_comp.exists_isMinOn hK_ne hE_cont.continuousOn
  have hv_le_zero : gpmeEnergy w κ μ ψ g lam v ≤ 0 := by
    rw [← gpmeEnergy_zero w κ μ ψ g lam]
    exact hv_min (fun _ _ ↦ ⟨neg_nonpos.mpr hR_pos.le, hR_pos.le⟩)
  have hv_lt_R : ∀ x : X, |v x| < R := fun x₀ ↦ by
    by_contra hge
    push Not at hge
    have hquad : 0 ≤ (lam / 4) * (∑ x : X, ∑ y : X, w x y * (v x - v y) ^ 2) +
        (lam / 2) * (∑ x : X, κ x * (v x) ^ 2) := by
      refine add_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
          Finset.sum_nonneg fun y _ ↦ mul_nonneg (hw.nonneg x y) (sq_nonneg _)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
          mul_nonneg (hκ x) (sq_nonneg _)))
    have hpot_lb : (∑ x : X, μ x * |v x|) - Ctot ≤
        ∑ x : X, μ x * (psiPrimitive ψ (v x) - g x * v x) := by
      have hsum_sub : (∑ x : X, μ x * |v x|) - Ctot = ∑ x : X, μ x * (|v x| - C x) := by
        dsimp only [Ctot]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum_sub]
      exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hC_bd x (v x)) (hμ x).le
    have hterm_ge : Ctot + 1 ≤ ∑ x : X, μ x * |v x| := by
      have hx0_bd : (Ctot + 1) / μ x₀ < R :=
        (Finset.le_sup' (fun x ↦ (Ctot + 1) / μ x) (Finset.mem_univ x₀)).trans_lt (lt_add_one _)
      have hmul : Ctot + 1 ≤ μ x₀ * |v x₀| := by
        have hdiv : (Ctot + 1) / μ x₀ ≤ |v x₀| := hx0_bd.le.trans hge
        calc Ctot + 1 = μ x₀ * ((Ctot + 1) / μ x₀) := (mul_div_cancel₀ _ (hμ x₀).ne').symm
          _ ≤ μ x₀ * |v x₀| := mul_le_mul_of_nonneg_left hdiv (hμ x₀).le
      have hsingle : μ x₀ * |v x₀| ≤ ∑ x : X, μ x * |v x| :=
        Finset.single_le_sum (fun x _ ↦ mul_nonneg (hμ x).le (abs_nonneg _)) (Finset.mem_univ x₀)
      exact hmul.trans hsingle
    have hE_pos : 1 ≤ gpmeEnergy w κ μ ψ g lam v := by
      rw [gpmeEnergy_def]
      linarith
    linarith
  let U : Set (X → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (-R) R
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hv_mem_U : v ∈ U := fun x _ ↦ abs_lt.mp (hv_lt_R x)
  have hUK : U ⊆ K := fun _ hu x hx ↦ Set.Ioo_subset_Icc_self (hu x hx)
  have hv_local : IsLocalMin (gpmeEnergy w κ μ ψ g lam) v :=
    hv_min.isLocalMin (Filter.mem_of_superset (hU_open.mem_nhds hv_mem_U) hUK)
  refine ⟨v, fun z ↦ ?_⟩
  have hcomp : IsLocalMin (fun t ↦ gpmeEnergy w κ μ ψ g lam (Function.update v z (v z + t))) 0 := by
    have hcont_upd : Continuous (fun t : ℝ ↦ Function.update v z (v z + t)) :=
      continuous_pi fun x ↦ by
        by_cases hx : x = z
        · subst hx
          simp only [Function.update_self]
          exact continuous_const.add continuous_id
        · simp only [Function.update_of_ne hx]
          exact continuous_const
    have htend : Filter.Tendsto (fun t : ℝ ↦ Function.update v z (v z + t)) (nhds 0) (nhds v) := by
      simpa [add_zero, Function.update_eq_self] using
        (hcont_upd.continuousAt (x := (0 : ℝ))).tendsto
    simpa [IsLocalMin, IsMinFilter, add_zero, Function.update_eq_self] using
      htend.eventually hv_local
  have hderiv := hasDerivAt_gpmeEnergy_update hw κ μ hμ hψ.continuous g lam v z
  have hzero := hcomp.hasDerivAt_eq_zero hderiv
  have hfac := (mul_eq_zero.mp hzero).resolve_left (hμ z).ne'
  linarith

/-- **Step I of Theorem 1** (`\label{eq:step-I-1}`, `lines 1249–1279`): on any finite weighted
graph $(X, w, \kappa, \mu)$ with $\kappa \ge 0$, $\mu > 0$, strictly monotone surjective
$\psi : \mathbb{R} \to \mathbb{R}$ with $\psi(0) = 0$, $\lambda > 0$, and $g : X \to \mathbb{R}$,
there exists a unique $v : X \to \mathbb{R}$ solving $(\Psi + \lambda \Delta) v = g$. -/
theorem existsUnique_schrodinger_solve_finite [Finite X] {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    {ψ : ℝ → ℝ} (hψ : IsFiltrationMap ψ) {lam : ℝ} (hlam : 0 < lam) (g : X → ℝ) :
    ∃! v : X → ℝ, ∀ x : X, ψ (v x) + lam * weightedSchrodinger w κ μ v x = g x := by
  obtain ⟨v, hv⟩ := exists_schrodinger_solve_finite_aux hw hκ hμ hψ hlam g
  refine ⟨v, hv, fun v' hv' ↦ funext fun x ↦ ?_⟩
  have hle1 : ∀ y : X, ψ (v' y) + lam * weightedSchrodinger w κ μ v' y ≤
      ψ (v y) + lam * weightedSchrodinger w κ μ v y := fun y ↦ by rw [hv', hv]
  have hle2 : ∀ y : X, ψ (v y) + lam * weightedSchrodinger w κ μ v y ≤
      ψ (v' y) + lam * weightedSchrodinger w κ μ v' y := fun y ↦ by rw [hv', hv]
  exact le_antisymm
    (comparison_finite hw hκ hμ hψ.strictMono hψ.map_zero hlam hle1 x)
    (comparison_finite hw hκ hμ hψ.strictMono hψ.map_zero hlam hle2 x)

/-- $\ell^1(X, \mu)$ contraction estimate from Step I (`\label{eq:step-I-3}`, `lines 1281–1296`):
if $(u + \lambda \mathcal{L} u) = g$ on a finite graph with $\kappa \ge 0$, $\mu > 0$,
`StrictMono φ`, and $\phi(0) = 0$, then $\|u\|_{\ell^1(X, \mu)} \le \|g\|_{\ell^1(X, \mu)}$. -/
theorem norm_le_of_gpmeOp_solve_finite [Finite X] {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hφ0 : φ 0 = 0) {lam : ℝ} (hlam : 0 < lam) {u g : WeightedLp μ hμ 1}
    (hsol : u + lam • gpmeOp w κ μ hμ φ u = g) :
    ‖u‖ ≤ ‖g‖ := by
  let instF : Fintype X := Fintype.ofFinite X
  rw [u.norm_one_eq_tsum, g.norm_one_eq_tsum, tsum_fintype, tsum_fintype]
  have hnonneg : 0 ≤ lam * ∑ x : X,
      weightedSchrodinger w κ μ (nemytskii φ u) x * Real.sign (u x) * μ x := by
    refine mul_nonneg hlam.le ?_
    have hzero : nemytskii φ (0 : X → ℝ) = 0 := by ext x; simp [hφ0]
    simpa [hzero, weightedSchrodinger_zero] using prop_nonnegativity hw hκ hμ hφ (⇑u) 0
  have hsplit : (∑ x : X, |u x| * μ x) =
      (∑ x : X, g x * Real.sign (u x) * μ x) -
        lam * ∑ x : X, weightedSchrodinger w κ μ (nemytskii φ u) x * Real.sign (u x) * μ x := by
    have hL : ∀ x : X, u x = g x - lam * weightedSchrodinger w κ μ (nemytskii φ u) x := fun x ↦ by
      have hx := congrFun (congrArg DFunLike.coe hsol) x
      rw [WeightedLp.add_apply, WeightedLp.smul_apply,
        gpmeOp_apply_of_mem (inGpmeDomain_of_fintype w κ μ hμ φ u)] at hx
      linarith
    have hmul_sign : ∀ r : ℝ, |r| = r * Real.sign r := fun r ↦ by
      rcases lt_trichotomy r 0 with hn | rfl | hp
      · rw [Real.sign_of_neg hn, abs_of_neg hn, mul_neg_one]
      · simp
      · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]
    have hsum1 : (∑ x : X, |u x| * μ x) = ∑ x : X, u x * Real.sign (u x) * μ x :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hmul_sign (u x)]
    have hsum2 : (∑ x : X, u x * Real.sign (u x) * μ x) =
        ∑ x : X, (g x * Real.sign (u x) * μ x -
          lam * (weightedSchrodinger w κ μ (nemytskii φ u) x * Real.sign (u x) * μ x)) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hL x]; ring
    rw [hsum1, hsum2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hle_sign : ∑ x : X, g x * Real.sign (u x) * μ x ≤ ∑ x : X, |g x| * μ x := by
    refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right ?_ (hμ x).le
    have hsign_abs : |Real.sign (u x)| ≤ 1 := by
      rcases lt_trichotomy (u x) 0 with hneg | hz | hpos
      · rw [Real.sign_of_neg hneg]; norm_num
      · rw [hz, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos hpos]; norm_num
    calc g x * Real.sign (u x) ≤ |g x * Real.sign (u x)| := le_abs_self _
      _ = |g x| * |Real.sign (u x)| := abs_mul _ _
      _ ≤ |g x| * 1 := mul_le_mul_of_nonneg_left hsign_abs (abs_nonneg _)
      _ = |g x| := mul_one _
  linarith

/-- Nonnegativity preservation in Step I (`lines 1302–1303`): if
$u + \lambda \mathcal{L} u = g$ on a finite graph with $g \ge 0$, then $u \ge 0$. -/
theorem nonneg_of_gpmeOp_solve_finite [Finite X] {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {lam : ℝ} (hlam : 0 < lam) {u g : WeightedLp μ hμ 1}
    (hsol : u + lam • gpmeOp w κ μ hμ φ u = g) (hg : ∀ x, 0 ≤ g x) :
    ∀ x, 0 ≤ u x := by
  let ψ := hφ.inv
  have hψ := hφ.isFiltrationMap_inv
  let v : X → ℝ := nemytskii φ u
  have hv_le : ∀ x : X, ψ ((0 : X → ℝ) x) + lam * weightedSchrodinger w κ μ 0 x ≤
      ψ (v x) + lam * weightedSchrodinger w κ μ v x := fun x ↦ by
    have hvx : ψ (v x) = u x := hφ.inv_apply_self (u x)
    have hx := congrFun (congrArg DFunLike.coe hsol) x
    rw [WeightedLp.add_apply, WeightedLp.smul_apply,
      gpmeOp_apply_of_mem (inGpmeDomain_of_fintype w κ μ hμ φ u)] at hx
    dsimp only [ψ] at hvx ⊢
    rw [Pi.zero_apply, hψ.map_zero, weightedSchrodinger_zero, mul_zero, add_zero, hvx, hx]
    exact hg x
  have hv_nn : ∀ x, 0 ≤ v x :=
    comparison_finite hw hκ hμ hψ.strictMono hψ.map_zero hlam hv_le
  intro x
  simpa [v] using hψ.apply_nonneg_iff.mpr (hv_nn x)

/-- Nonpositivity preservation in Step I (`lines 1302–1303`): if
$u + \lambda \mathcal{L} u = g$ on a finite graph with $g \le 0$, then $u \le 0$. -/
theorem nonpos_of_gpmeOp_solve_finite [Finite X] {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {lam : ℝ} (hlam : 0 < lam) {u g : WeightedLp μ hμ 1}
    (hsol : u + lam • gpmeOp w κ μ hμ φ u = g) (hg : ∀ x, g x ≤ 0) :
    ∀ x, u x ≤ 0 := by
  let ψ := hφ.inv
  have hψ := hφ.isFiltrationMap_inv
  let v : X → ℝ := nemytskii φ u
  have hv_le : ∀ x : X, ψ (v x) + lam * weightedSchrodinger w κ μ v x ≤
      ψ ((0 : X → ℝ) x) + lam * weightedSchrodinger w κ μ 0 x := fun x ↦ by
    have hvx : ψ (v x) = u x := hφ.inv_apply_self (u x)
    have hx := congrFun (congrArg DFunLike.coe hsol) x
    rw [WeightedLp.add_apply, WeightedLp.smul_apply,
      gpmeOp_apply_of_mem (inGpmeDomain_of_fintype w κ μ hμ φ u)] at hx
    dsimp only [ψ] at hvx ⊢
    rw [Pi.zero_apply, hψ.map_zero, weightedSchrodinger_zero, mul_zero, add_zero, hvx, hx]
    exact hg x
  have hv_np : ∀ x, v x ≤ 0 :=
    comparison_finite hw hκ hμ hψ.strictMono hψ.map_zero hlam hv_le
  intro x
  simpa [v] using hψ.apply_nonpos_iff.mpr (hv_np x)

/-- **Step I of Theorem 1 ($\ell^1$ form)** (`lines 1249–1303`): on any finite graph
$(X, w, \kappa, \mu)$ with $\kappa \ge 0$, $\mu > 0$, `IsFiltrationMap φ`, and $\lambda > 0$,
the operator $\mathrm{id} + \lambda \mathcal{L}$ is bijective onto $\ell^1(X, \mu)$,
preserves $\ell^{1,\pm}(X, \mu)$, and satisfies $\|u\|_1 \le \|g\|_1$. In particular,
$\mathcal{L}$ is $m$-accretive on $\ell^1(X, \mu)$. -/
theorem existsUnique_gpmeOp_solve_finite [Finite X] {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {lam : ℝ} (hlam : 0 < lam) (g : WeightedLp μ hμ 1) :
    ∃! u : WeightedLp μ hμ 1, u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ ∧
      ((∀ x, 0 ≤ g x) → ∀ x, 0 ≤ u x) ∧
      ((∀ x, g x ≤ 0) → ∀ x, u x ≤ 0) := by
  let ψ := hφ.inv
  have hψ := hφ.isFiltrationMap_inv
  obtain ⟨v, hv_sol, _⟩ := existsUnique_schrodinger_solve_finite hw hκ hμ hψ hlam (⇑g)
  let u : WeightedLp μ hμ 1 := WeightedLp.ofMem hμ (nemytskii ψ v) (memWeightedLp_of_fintype _ _ _)
  have hnem : nemytskii φ u = v := by
    ext x
    dsimp only [nemytskii_apply, u]
    rw [WeightedLp.coe_ofMem, nemytskii_apply]
    exact hφ.self_apply_inv (v x)
  have hsol : u + lam • gpmeOp w κ μ hμ φ u = g := by
    ext x
    rw [WeightedLp.add_apply, WeightedLp.smul_apply,
      gpmeOp_apply_of_mem (inGpmeDomain_of_fintype w κ μ hμ φ u), hnem]
    have hux : u x = ψ (v x) := WeightedLp.coe_ofMem hμ (nemytskii ψ v) _ x
    rw [hux]
    exact hv_sol x
  refine ⟨u, ⟨hsol, norm_le_of_gpmeOp_solve_finite hw hκ hμ hφ.strictMono hφ.map_zero hlam hsol,
    fun hg ↦ nonneg_of_gpmeOp_solve_finite hw hκ hμ hφ hlam hsol hg,
    fun hg ↦ nonpos_of_gpmeOp_solve_finite hw hκ hμ hφ hlam hsol hg⟩, ?_⟩
  rintro u' ⟨hsol', _⟩
  have hacc := isAccretive_gpmeOp_finite hw hκ hμ hφ.strictMono
  exact hacc.resolvent_unique hlam.le
    (show gpmeOp w κ μ hμ φ u' ∈ AccretiveOperator.ofFun (gpmeOp w κ μ hμ φ) u' from rfl)
    (show gpmeOp w κ μ hμ φ u ∈ AccretiveOperator.ofFun (gpmeOp w κ μ hμ φ) u from rfl)
    hsol' hsol

/-- $m$-accretivity of $\mathcal{L} = \Delta \Phi$ on any finite graph (`Step I` + `Corollary B.3`).
-/
theorem isMAccretive_gpmeOp_finite [Finite X] {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ) :
    AccretiveOperator.IsMAccretive (AccretiveOperator.ofFun (gpmeOp w κ μ hμ φ)) := by
  refine ⟨isAccretive_gpmeOp_finite hw hκ hμ hφ.strictMono, fun lam hlam ↦ ?_⟩
  ext g
  simp only [AccretiveOperator.mem_resolventRange_iff, AccretiveOperator.mem_ofFun_iff,
    exists_eq_left, Set.mem_univ, iff_true]
  obtain ⟨u, hu, _⟩ := existsUnique_gpmeOp_solve_finite hw hκ hμ hφ hlam g
  exact ⟨u, hu.1⟩

/-- **Finite Dirichlet subgraph solvability**: specialization of Step I to any finite Dirichlet
subgraph $G_{\mathrm{dir}, A}$ ($A \subseteq X$ finite), yielding the unique solution $\hat{v}$
of $(\Psi + \lambda \Delta_{\mathrm{dir}, A}) \hat{v} = \hat{g}$ with $\hat{u} = \Psi \hat{v}$,
$\|\hat{u}\|_{1, A} \le \|\hat{g}\|_{1, A}$, and sign preservation. -/
theorem existsUnique_dirichlet_solve_finite {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {A : Set X} (hA : A.Finite) {lam : ℝ} (hlam : 0 < lam) (g : A → ℝ) :
    ∃! v : A → ℝ,
      (∀ x : A, hφ.inv (v x) + lam * dirichletSchrodinger w κ μ A v x = g x) ∧
      (∑' x : A, |hφ.inv (v x)| * μ x ≤ ∑' x : A, |g x| * μ x) ∧
      ((∀ x : A, 0 ≤ g x) → ∀ x : A, 0 ≤ v x) ∧
      ((∀ x : A, g x ≤ 0) → ∀ x : A, v x ≤ 0) := by
  have : Finite A := hA.to_subtype
  let μA : A → ℝ := fun x ↦ μ x.1
  let hμA : ∀ x : A, 0 < μA x := fun x ↦ hμ x.1
  let gLp : WeightedLp μA hμA 1 := WeightedLp.ofMem hμA g (memWeightedLp_of_fintype _ _ _)
  obtain ⟨u, ⟨hsol, hnorm, hnn, hnp⟩, _⟩ := existsUnique_gpmeOp_solve_finite
    (isGraphWeight_restrict hw A) (dirichletKilling_nonneg hw hκ A) hμA hφ hlam gLp
  let v : A → ℝ := nemytskii φ u
  have hv_inv : ∀ x : A, hφ.inv (v x) = u x := fun x ↦ hφ.inv_apply_self (u x)
  have hv_sol : ∀ x : A, hφ.inv (v x) + lam * dirichletSchrodinger w κ μ A v x = g x :=
    fun x ↦ by
    have hx := congrFun (congrArg DFunLike.coe hsol) x
    rw [WeightedLp.add_apply, WeightedLp.smul_apply,
      gpmeOp_apply_of_mem (inGpmeDomain_of_fintype _ _ _ _ _ _)] at hx
    have hg_eq : gLp x = g x := WeightedLp.coe_ofMem hμA g _ x
    rw [hv_inv, dirichletSchrodinger_def, ← hg_eq]
    exact hx
  have hv_norm : ∑' x : A, |hφ.inv (v x)| * μ x ≤ ∑' x : A, |g x| * μ x := by
    rw [u.norm_one_eq_tsum, gLp.norm_one_eq_tsum] at hnorm
    refine hnorm.trans_eq' (tsum_congr fun x ↦ ?_) |>.trans_eq (tsum_congr fun x ↦ ?_)
    · rw [hv_inv]
    · rw [WeightedLp.coe_ofMem hμA g _ x]
  have hv_nn : (∀ x : A, 0 ≤ g x) → ∀ x : A, 0 ≤ v x := fun hg x ↦ by
    have hug := hnn (fun y ↦ by rw [WeightedLp.coe_ofMem hμA g _ y]; exact hg y) x
    exact hφ.apply_nonneg_iff.mpr hug
  have hv_np : (∀ x : A, g x ≤ 0) → ∀ x : A, v x ≤ 0 := fun hg x ↦ by
    have hug := hnp (fun y ↦ by rw [WeightedLp.coe_ofMem hμA g _ y]; exact hg y) x
    exact hφ.apply_nonpos_iff.mpr hug
  refine ⟨v, ⟨hv_sol, hv_norm, hv_nn, hv_np⟩, fun v' ⟨hv', _⟩ ↦ ?_⟩
  have huniq := existsUnique_schrodinger_solve_finite (isGraphWeight_restrict hw A)
    (dirichletKilling_nonneg hw hκ A) hμA hφ.isFiltrationMap_inv hlam g
  refine huniq.unique (fun x ↦ ?_) (fun x ↦ ?_)
  · simpa [dirichletSchrodinger_def, μA] using hv' x
  · simpa [dirichletSchrodinger_def, μA] using hv_sol x

end FiniteSolvability

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: the Step I solver finds a unique nonnegative contraction solution
to $(\mathrm{id} + \lambda \mathcal{L}) u = g$ on the 2-vertex complete graph for the cubic
filtration nonlinearity $\phi(s) = s^3$ and $g = (1, 0)$. -/
theorem fin2_gpmeOp_solve_nonneg_witness :
    let w := simpleGraphWeight (SimpleGraph.completeGraph (Fin 2))
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let hμ : ∀ i, 0 < μ i := fun _ ↦ zero_lt_one
    let g : WeightedLp μ hμ 1 := WeightedLp.ofMem hμ ![1, 0] (memWeightedLp_of_fintype _ _ _)
    ∃ u : WeightedLp μ hμ 1,
      u + (1 : ℝ) • gpmeOp w 0 μ hμ (pmeFiltration 3) u = g ∧
      ‖u‖ ≤ ‖g‖ ∧ (∀ i : Fin 2, 0 ≤ u i) := by
  intro w μ hμ g
  obtain ⟨u, ⟨hsol, hnorm, hnn, _⟩, _⟩ := existsUnique_gpmeOp_solve_finite
    (isGraphWeight_simpleGraphWeight (SimpleGraph.completeGraph (Fin 2))) (fun _ ↦ le_rfl) hμ
    (isFiltrationMap_pmeFiltration (by norm_num : (0 : ℝ) < 3)) zero_lt_one g
  exact ⟨u, hsol, hnorm, hnn fun i ↦ by fin_cases i <;> simp [g]⟩

/-- Negative witness when surjectivity of $\psi$ fails: on the 1-vertex graph with
$\kappa \equiv 0$, $\mu \equiv 1$, and $\psi(s) = s / (1 + |s|)$ (strictly monotone with
$\psi(0) = 0$, bounded by $1$), the equation $\psi(v(0)) + (\Delta v)(0) = 2$ has no solution. -/
theorem not_surjective_schrodinger_bounded_map :
    ∃ (ψ : ℝ → ℝ), StrictMono ψ ∧ ψ 0 = 0 ∧
      ¬ ∃ v : Fin 1 → ℝ, ∀ i : Fin 1,
        ψ (v i) + weightedSchrodinger (fun _ _ : Fin 1 ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) v i = 2 := by
  refine ⟨fun s ↦ s / (1 + |s|), fun a b hab ↦ ?_, by simp, fun ⟨v, hv⟩ ↦ ?_⟩
  · have hda : 0 < 1 + |a| := by positivity
    have hdb : 0 < 1 + |b| := by positivity
    rw [div_lt_div_iff₀ hda hdb]
    rcases le_or_gt 0 a with ha | ha
    · have hb : 0 < b := ha.trans_lt hab
      rw [abs_of_nonneg ha, abs_of_pos hb]
      nlinarith
    · rcases le_or_gt 0 b with hb | hb
      · rw [abs_of_neg ha, abs_of_nonneg hb]
        nlinarith [mul_nonneg (neg_pos.mpr ha).le hb]
      · rw [abs_of_neg ha, abs_of_neg hb]
        nlinarith
  · have h0 := hv 0
    have hsch : weightedSchrodinger (fun _ _ : Fin 1 ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) v 0 = 0 := by
      simp [weightedSchrodinger_def, formalSchrodinger_def, formalLaplacian_def]
    rw [hsch, add_zero] at h0
    have hden : 0 < 1 + |v 0| := by positivity
    have hlt : v 0 / (1 + |v 0|) < 1 := by
      rw [div_lt_one hden]
      linarith [le_abs_self (v 0)]
    linarith

/-- Counterexample to the literal displayed right-hand side in Remark 10 (`\label{rem:Omega_Lmin}`,
`arXiv:2112.01733v2` lines 2554–2558): on the connected two-vertex graph `completeGraph (Fin 2)`
with $\kappa \equiv 0$, $\mu \equiv 1$, filtration $\phi(s) = s|s|^2$, $\lambda = 1$, $A = \{0\}$,
$u_0 = 2 \cdot \mathbf{1}_{\{0\}}$, and $g = (10, 0)$ solving $(\mathrm{id} + \lambda \mathcal{L}_A)
u_0 = g$ on $A$, at $x = 1 \notin A$ one has
$|(\mathrm{id} + \lambda \mathcal{L}_{\min}) u_0(1) - g(1)| = 8 \neq 2 =
\sum_{y \in A} w(1, y) u_0(y) + g(1)$. -/
theorem not_rem_omega_lmin_literal_rhs :
    let w := simpleGraphWeight (SimpleGraph.completeGraph (Fin 2))
    let hw : IsGraphWeight w := isGraphWeight_simpleGraphWeight (SimpleGraph.completeGraph (Fin 2))
    let κ : Fin 2 → ℝ := fun _ ↦ 0
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let hμ : ∀ i, 0 < μ i := fun _ ↦ zero_lt_one
    let φ : ℝ → ℝ := pmeFiltration 3
    let A : Set (Fin 2) := {0}
    let hA : A.Finite := Set.finite_singleton 0
    let ψ : Fin 2 →₀ ℝ := Finsupp.single 0 2
    let g : Fin 2 → ℝ := ![10, 0]
    (supportGraph w hw).Connected ∧ IsFiltrationMap φ ∧ (∀ i ∉ A, ψ i = 0) ∧
      (∀ i ∈ A,
        (WeightedLp.ofFinsupp μ hμ 1 ψ +
          (1 : ℝ) • approxGpmeOp w κ μ hμ φ hA (WeightedLp.ofFinsupp μ hμ 1 ψ)) i = g i) ∧
      |(WeightedLp.ofFinsupp μ hμ 1 ψ +
          (1 : ℝ) • gpmeOp w κ μ hμ φ (WeightedLp.ofFinsupp μ hμ 1 ψ)) 1 - g 1| ≠
        (∑ y ∈ hA.toFinset, w 1 y * ψ y) + g 1 := by
  intro w hw κ μ hμ φ A hA ψ g
  have hconn : (supportGraph w hw).Connected := by
    have hsg : supportGraph w hw = SimpleGraph.completeGraph (Fin 2) := by
      ext i j; simp [w, supportGraph_simpleGraphWeight]
    rw [hsg]
    exact SimpleGraph.connected_top
  have hφ : IsFiltrationMap φ := isFiltrationMap_pmeFiltration (by norm_num : (0 : ℝ) < 3)
  have hzero : ∀ i ∉ A, ψ i = 0 := by
    intro i hi
    fin_cases i
    · exact absurd (Set.mem_singleton 0) hi
    · simp [ψ]
  have hsol : ∀ i ∈ A,
      (WeightedLp.ofFinsupp μ hμ 1 ψ +
        (1 : ℝ) • approxGpmeOp w κ μ hμ φ hA (WeightedLp.ofFinsupp μ hμ 1 ψ)) i = g i := by
    rintro i (rfl : i = 0)
    have hmem0 : (0 : Fin 2) ∈ A := Set.mem_singleton 0
    rw [WeightedLp.add_apply, WeightedLp.smul_apply, one_mul, WeightedLp.coe_ofFinsupp,
      approxGpmeOp_apply, approxGpmeRaw_of_mem w κ μ φ _ hmem0]
    have hdir : dirichletSchrodinger w κ μ A
        (nemytskii φ (restrictToSet A ⇑(WeightedLp.ofFinsupp μ hμ 1 ψ))) ⟨0, hmem0⟩ = 8 := by
      rw [dirichletSchrodinger_def, weightedSchrodinger_def, formalSchrodinger_def,
        formalLaplacian_def]
      have hsub : Subsingleton ↑A := Set.Subsingleton.coe_sort (Set.subsingleton_singleton)
      have htsum0 : (∑' y : ↑A, w 0 ↑y *
          (nemytskii φ (restrictToSet A ⇑(WeightedLp.ofFinsupp μ hμ 1 ψ)) ⟨0, hmem0⟩ -
            nemytskii φ (restrictToSet A ⇑(WeightedLp.ofFinsupp μ hμ 1 ψ)) y)) = 0 := by
        rw [tsum_eq_single ⟨0, hmem0⟩]
        · simp
        · intro y hy; exact absurd (Subsingleton.elim y ⟨0, hmem0⟩) hy
      have hdk : dirichletKilling w κ A ⟨0, hmem0⟩ = 1 := by
        rw [dirichletKilling_def, dirichletBoundaryWeight_def,
          tsum_eq_single (⟨1, by simp [A]⟩ : ↑Aᶜ)]
        · simp [κ, w]
        · rintro ⟨y, hy⟩ hy1
          fin_cases y
          · exact absurd (Set.mem_singleton 0) hy
          · exact absurd rfl hy1
      have hφ2 : φ 2 = 8 := by
        dsimp [φ]
        rw [pmeFiltration_of_nonneg (by norm_num) (by norm_num)]
        norm_num
      rw [htsum0, zero_add, hdk, one_mul]
      simp [restrictToSet_apply, ψ, μ, hφ2]
    rw [hdir]
    simp [ψ, g]
    norm_num
  refine ⟨hconn, hφ, hzero, hsol, ?_⟩
  have habs := (abs_approxGpmeMinimal_sub_apply hw κ hμ hφ.map_zero hA hzero g 1 hsol).2 1
    (by simp [A])
  rw [habs]
  have hφ2 : φ 2 = 8 := by
    dsimp [φ]
    rw [pmeFiltration_of_nonneg (by norm_num) (by norm_num)]
    norm_num
  have htoFin : hA.toFinset = {0} := by ext i; simp [A]
  rw [htoFin]
  simp [μ, w, simpleGraphWeight_eq_ite, ψ, g, hφ2]

end Witnesses

end Papers.arxiv_2112_01733.GPME
