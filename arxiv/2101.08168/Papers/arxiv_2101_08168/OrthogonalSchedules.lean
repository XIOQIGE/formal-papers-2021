module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kindermann, "Optimal-order
   convergence of Nesterov acceleration for linear ill-posed problems", arXiv:2101.08168 (v1),
   https://arxiv.org/abs/2101.08168, DOI: https://doi.org/10.1088/1361-6420/abf5bc. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2101_08168.ResidualPolynomials

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Orthogonal-Polynomial Schedules, FISTA, and Hermite Recurrences for Nesterov Acceleration

Formalizes the correspondence between positive Nesterov momentum schedules and symmetric
three-term orthogonal polynomial recurrences, the converse erratum counterexample and sharp
repaired converse, and the FISTA and physicists' Hermite momentum schedules from Section 2 of
Stefan Kindermann, *Optimal-order convergence of Nesterov acceleration for linear ill-posed
problems* (`arXiv:2101.08168v1`, `mainnest.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2101.08168»`:

* **General three-term recurrence and Favard orthogonality**:
  `genOrthogonalPoly`, `genOrthogonalPoly_def`,
  `genOrthogonalPoly_zero`, `genOrthogonalPoly_one`,
  `genOrthogonalPoly_add_two`, `genOrthogonalPoly_succ_of_pos`,
  `favardMoment`, `favardMoment_def`, `favardMoment_zero`,
  `favardMoment_succ`, `favardFunctional`,
  `favardFunctional_one`, `favardFunctional_C_mul`,
  `favardFunctional_genOrthogonalPoly_mul_eq_zero`,
  `favardFunctional_genOrthogonalPoly_mul_self_pos`,
  `eval_one_genOrthogonalPoly_ne_zero_of_pos`,
  `nesterovResidualPoly_comp_one_sub_X_sq_eq_genOrthogonalPoly`,
  `eval_nesterovResidualPoly_eq_genOrthogonalPoly`,
  `exists_genOrthogonalPoly_of_pos`.
* **Converse erratum counterexample and sharp repaired converse**:
  `counterexample_genOrthogonalPoly_converse`,
  `exists_nesterovAlpha_of_genOrthogonalPoly`.
* **FISTA and physicists' Hermite schedules**:
  `fistaSeq`, `fistaSeq_succ_mul_sub_one`, `fistaAlpha`,
  `fistaAlpha_pos`, `fistaC`, `fistaD`,
  `fistaAlpha_mul_add_one_eq`, `fistaC_mul_div_fistaD`,
  `eval_one_genOrthogonalPoly_hermite_ne_zero`, `hermiteNesterovAlpha`,
  `hermiteNesterovAlpha_denom_ne_zero`,
  `hermiteNesterovAlpha_eq_div_eval_one`,
  `hermiteNesterovAlpha_cda`, `eval_nesterovResidualPoly_hermite`.

## Source correspondence

* Section 2, Theorem 2 (`\label{genrep}`, `\label{genrec}`, `\label{cda}`, lines 301–356):
  `genOrthogonalPoly` through `exists_nesterovAlpha_of_genOrthogonalPoly`.
* Section 2, FISTA and Hermite illustrations (lines 359–384):
  `fistaSeq` through `eval_nesterovResidualPoly_hermite`.

## Formalization Notes

* In the converse direction of Theorem 2 (`mainnest.tex`, lines 322–325 and 351–353), a symmetric
  three-term orthogonal polynomial family $P_{k+1}(x) = c_k x P_k(x) - d_k P_{k-1}(x)$ can have an
  interior root at $x = 1$ when its orthogonality support strictly contains $[-1, 1]$. Setting
  $c_n = d_n = 1$ gives $P_n(x) = U_n(x / 2)$ (orthogonal on $[-2, 2]$ against $\sqrt{4 - x^2}$
  with squared norm $2\pi$), for which $P_2(1) = 0$ and $c_1 c_0 / d_1 = 1 \neq 1 + 1 / \alpha_1$
  for every $\alpha_1 \neq 0$ (`counterexample_genOrthogonalPoly_converse`). Adding the
  sharp non-vanishing hypothesis $\forall n,\, P_n(1) \neq 0$ restores the converse unconditionally
  (`exists_nesterovAlpha_of_genOrthogonalPoly`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_08168

open Polynomial

/-! ### 1. General Three-Term Recurrence, Converse Discrepancy, FISTA, and Hermite -/

section GeneralRepresentation

/-- Symmetric three-term recurrence polynomial sequence $P_0(X) = 1$, $P_1(X) = c_0 X$, and
$P_{k + 2}(X) = c_{k + 1} X P_{k + 1}(X) - d_{k + 1} P_k(X)$ in $\mathbb{R}[X]$. -/
def genOrthogonalPoly (c d : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (c 0) * X
  | k + 2 => C (c (k + 1)) * X * genOrthogonalPoly c d (k + 1) -
      C (d (k + 1)) * genOrthogonalPoly c d k

/-- Definitional case split of `genOrthogonalPoly`. -/
theorem genOrthogonalPoly_def (c d : ℕ → ℝ) (n : ℕ) :
    genOrthogonalPoly c d n =
      match n with
      | 0 => 1
      | 1 => C (c 0) * X
      | k + 2 => C (c (k + 1)) * X * genOrthogonalPoly c d (k + 1) -
          C (d (k + 1)) * genOrthogonalPoly c d k := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =]
theorem genOrthogonalPoly_zero (c d : ℕ → ℝ) : genOrthogonalPoly c d 0 = 1 := rfl

@[simp, grind =]
theorem genOrthogonalPoly_one (c d : ℕ → ℝ) : genOrthogonalPoly c d 1 = C (c 0) * X := rfl

/-- Three-term recurrence for `genOrthogonalPoly c d (k + 2)`. -/
theorem genOrthogonalPoly_add_two (c d : ℕ → ℝ) (k : ℕ) :
    genOrthogonalPoly c d (k + 2) =
      C (c (k + 1)) * X * genOrthogonalPoly c d (k + 1) -
        C (d (k + 1)) * genOrthogonalPoly c d k := rfl

/-- Three-term recurrence for `genOrthogonalPoly c d (k + 1)` when `1 ≤ k`. -/
theorem genOrthogonalPoly_succ_of_pos (c d : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    genOrthogonalPoly c d (k + 1) =
      C (c k) * X * genOrthogonalPoly c d k -
        C (d k) * genOrthogonalPoly c d (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

private lemma comp_eq_genOrthogonalPoly_of_alpha_eq {α c d : ℕ → ℝ}
    (hp : ∀ n, (genOrthogonalPoly c d n).eval 1 ≠ 0)
    (hα : ∀ k, 1 ≤ k → α k =
      d k * (genOrthogonalPoly c d (k - 1)).eval 1 / (genOrthogonalPoly c d (k + 1)).eval 1)
    (n : ℕ) :
    (nesterovResidualPoly α n).comp (1 - X ^ 2) =
      C ((genOrthogonalPoly c d n).eval 1)⁻¹ * (X ^ n * genOrthogonalPoly c d n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hc0 : c 0 ≠ 0 := by simpa using hp 1
    rw [nesterovResidualPoly_one, sub_comp, one_comp, X_comp, genOrthogonalPoly_one,
      eval_mul, eval_C, eval_X, mul_one, pow_one,
      show X * (C (c 0) * X) = C (c 0) * X ^ 2 by ring,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
    ring
  | more m ih0 ih1 =>
    rw [nesterovResidualPoly_add_two, mul_comp, add_comp, mul_comp, sub_comp, C_comp, sub_comp,
      one_comp, X_comp, ih1, ih0]
    set p0 := (genOrthogonalPoly c d m).eval 1
    set p1 := (genOrthogonalPoly c d (m + 1)).eval 1
    set p2 := (genOrthogonalPoly c d (m + 2)).eval 1
    have hp0 : p0 ≠ 0 := hp m
    have hp1 : p1 ≠ 0 := hp (m + 1)
    have hp2 : p2 ≠ 0 := hp (m + 2)
    have hrec1 : p2 = c (m + 1) * p1 - d (m + 1) * p0 := by
      dsimp [p0, p1, p2]; simpa using congrArg (eval 1) (genOrthogonalPoly_add_two c d m)
    have hα_eq : α (m + 1) = d (m + 1) * p0 / p2 := by
      simpa [p0, p2] using hα (m + 1) (by omega)
    have h1α : (1 + α (m + 1)) * p1⁻¹ = p2⁻¹ * c (m + 1) := by
      rw [hα_eq]; field_simp [hp1, hp2]; linarith [hrec1]
    have h0α : α (m + 1) * p0⁻¹ = p2⁻¹ * d (m + 1) := by rw [hα_eq]; field_simp [hp0, hp2]
    rw [genOrthogonalPoly_add_two, show (1 - (1 - X ^ 2)) *
        (C p1⁻¹ * (X ^ (m + 1) * genOrthogonalPoly c d (m + 1)) +
          C (α (m + 1)) * (C p1⁻¹ * (X ^ (m + 1) * genOrthogonalPoly c d (m + 1)) -
            C p0⁻¹ * (X ^ m * genOrthogonalPoly c d m))) =
        X ^ (m + 2) * (C ((1 + α (m + 1)) * p1⁻¹) * X * genOrthogonalPoly c d (m + 1) -
          C (α (m + 1) * p0⁻¹) * genOrthogonalPoly c d m) by
      simp only [map_mul, map_add, map_one]; ring, h1α, h0α]
    simp only [map_mul]; ring

private lemma eval_eq_genOrthogonalPoly_of_alpha_eq {α c d : ℕ → ℝ}
    (hp : ∀ n, (genOrthogonalPoly c d n).eval 1 ≠ 0)
    (hα : ∀ k, 1 ≤ k → α k =
      d k * (genOrthogonalPoly c d (k - 1)).eval 1 / (genOrthogonalPoly c d (k + 1)).eval 1)
    (k : ℕ) {lam : ℝ} (hlam : lam ≤ 1) :
    (nesterovResidualPoly α k).eval lam =
      (1 - lam) ^ ((k : ℝ) / 2) *
        ((genOrthogonalPoly c d k).eval (Real.sqrt (1 - lam)) /
          (genOrthogonalPoly c d k).eval 1) := by
  set t : ℝ := Real.sqrt (1 - lam)
  have hev := congrArg (eval t) (comp_eq_genOrthogonalPoly_of_alpha_eq hp hα k)
  simp only [eval_comp, eval_sub, eval_one, eval_pow, eval_X, eval_mul, eval_C] at hev
  rw [show 1 - t ^ 2 = lam by dsimp [t]; rw [Real.sq_sqrt (sub_nonneg.mpr hlam)]; ring] at hev
  have hpow : (Real.sqrt (1 - lam)) ^ k = (1 - lam) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ k, ← Real.rpow_mul (sub_nonneg.mpr hlam)]
    congr 1; ring
  rw [hev, hpow, div_eq_mul_inv]; ring

private lemma genOrthogonalPoly_forward_step {α c d : ℕ → ℝ}
    (hα : ∀ k, 1 ≤ k → 0 < α k) (hc0 : c 0 ≠ 0) (hd : ∀ k, 1 ≤ k → d k ≠ 0)
    (hcda1 : c 1 * c 0 / d 1 = 1 + 1 / α 1)
    (hcda : ∀ k, 2 ≤ k → c k * c (k - 1) / d k = (1 + 1 / α k) * (α (k - 1) + 1)) :
    (∀ n, (genOrthogonalPoly c d n).eval 1 ≠ 0) ∧
      ∀ k, 1 ≤ k → α k =
        d k * (genOrthogonalPoly c d (k - 1)).eval 1 /
          (genOrthogonalPoly c d (k + 1)).eval 1 := by
  let p : ℕ → ℝ := fun n ↦ (genOrthogonalPoly c d n).eval 1
  have hrec : ∀ m, p (m + 2) = c (m + 1) * p (m + 1) - d (m + 1) * p m := fun m ↦ by
    dsimp [p]; simpa using congrArg (eval 1) (genOrthogonalPoly_add_two c d m)
  have hind : ∀ m : ℕ, p (m + 1) ≠ 0 ∧ p (m + 2) ≠ 0 ∧ α (m + 1) = d (m + 1) * p m / p (m + 2) := by
    intro m
    induction m with
    | zero =>
      have hp0 : p 0 = 1 := by simp [p]
      have hp1 : p 1 = c 0 := by simp [p]
      have hd1 : d 1 ≠ 0 := hd 1 le_rfl
      have hα1 : α 1 ≠ 0 := (hα 1 le_rfl).ne'
      have hp2_eq : p 2 = d 1 / α 1 := by
        have hr0 := hrec 0
        rw [Nat.zero_add, hp1, hp0, mul_one] at hr0
        rw [hr0, (div_eq_iff hd1).mp hcda1]; field_simp [hα1]; ring
      have hp2 : p 2 ≠ 0 := by rw [hp2_eq]; exact div_ne_zero hd1 hα1
      refine ⟨hp1.symm ▸ hc0, hp2, ?_⟩
      rw [Nat.zero_add, hp0, mul_one, hp2_eq]; field_simp [hd1, hα1]
    | succ m ih =>
      rcases ih with ⟨hp1, hp2, hα1_eq⟩
      have hd2 : d (m + 2) ≠ 0 := hd (m + 2) (by omega)
      have hα2 : α (m + 2) ≠ 0 := (hα (m + 2) (by omega)).ne'
      have hα1_add : α (m + 1) + 1 ≠ 0 := by linarith [hα (m + 1) (by omega)]
      have hc1_p1 : c (m + 1) * p (m + 1) = (α (m + 1) + 1) * p (m + 2) := by
        linarith [hrec m, ((eq_div_iff hp2).mp hα1_eq).symm]
      have hc21 : c (m + 2) * c (m + 1) = (1 + 1 / α (m + 2)) * (α (m + 1) + 1) * d (m + 2) := by
        have h := hcda (m + 2) (by omega)
        rw [show m + 2 - 1 = m + 1 by omega] at h
        exact (div_eq_iff hd2).mp h
      have hp3_eq : p (m + 3) = d (m + 2) / α (m + 2) * p (m + 1) := by
        apply mul_left_cancel₀ hα1_add
        rw [show (α (m + 1) + 1) * p (m + 3) =
            c (m + 2) * (c (m + 1) * p (m + 1)) - (α (m + 1) + 1) * d (m + 2) * p (m + 1) by
          rw [hrec (m + 1), hc1_p1]; ring, ← mul_assoc (c (m + 2)), hc21]
        field_simp [hα2]; ring
      have hp3 : p (m + 3) ≠ 0 := by rw [hp3_eq]; exact mul_ne_zero (div_ne_zero hd2 hα2) hp1
      refine ⟨hp2, hp3, ?_⟩
      rw [hp3_eq]; field_simp [hd2, hα2, hp1]
  refine ⟨fun n ↦ ?_, fun k hk ↦ ?_⟩
  · rcases n with _ | n; · simp
    exact (hind n).1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa [p] using (hind m).2.2

/-- Non-vanishing at $1$ of any recurrence family $P_n$ coupled to a positive momentum sequence
$\alpha_k > 0$ via $c_1 c_0 / d_1 = 1 + 1 / \alpha_1$ and
$c_k c_{k - 1} / d_k = (1 + 1 / \alpha_k)(\alpha_{k - 1} + 1)$. -/
theorem eval_one_genOrthogonalPoly_ne_zero_of_pos {α c d : ℕ → ℝ}
    (hα : ∀ k, 1 ≤ k → 0 < α k) (hc0 : c 0 ≠ 0) (hd : ∀ k, 1 ≤ k → d k ≠ 0)
    (hcda1 : c 1 * c 0 / d 1 = 1 + 1 / α 1)
    (hcda : ∀ k, 2 ≤ k → c k * c (k - 1) / d k = (1 + 1 / α k) * (α (k - 1) + 1)) (n : ℕ) :
    (genOrthogonalPoly c d n).eval 1 ≠ 0 :=
  (genOrthogonalPoly_forward_step hα hc0 hd hcda1 hcda).1 n

/-- Polynomial form of the general positive-$\alpha_k$ residual representation:
$r_k(1 - X^2) = P_k(1)^{-1} X^k P_k(X)$ in $\mathbb{R}[X]$. -/
theorem nesterovResidualPoly_comp_one_sub_X_sq_eq_genOrthogonalPoly {α c d : ℕ → ℝ}
    (hα : ∀ k, 1 ≤ k → 0 < α k) (hc0 : c 0 ≠ 0) (hd : ∀ k, 1 ≤ k → d k ≠ 0)
    (hcda1 : c 1 * c 0 / d 1 = 1 + 1 / α 1)
    (hcda : ∀ k, 2 ≤ k → c k * c (k - 1) / d k = (1 + 1 / α k) * (α (k - 1) + 1)) (k : ℕ) :
    (nesterovResidualPoly α k).comp (1 - X ^ 2) =
      C ((genOrthogonalPoly c d k).eval 1)⁻¹ * (X ^ k * genOrthogonalPoly c d k) := by
  obtain ⟨hp, hα_eq⟩ := genOrthogonalPoly_forward_step hα hc0 hd hcda1 hcda
  exact comp_eq_genOrthogonalPoly_of_alpha_eq hp hα_eq k

/-- Pointwise general positive-$\alpha_k$ residual representation: for all $k \in \mathbb{N}$ and
$\lambda \le 1$,
$r_k(\lambda) = (1 - \lambda)^{k / 2} \frac{P_k(\sqrt{1 - \lambda})}{P_k(1)}$. -/
theorem eval_nesterovResidualPoly_eq_genOrthogonalPoly {α c d : ℕ → ℝ}
    (hα : ∀ k, 1 ≤ k → 0 < α k) (hc0 : c 0 ≠ 0) (hd : ∀ k, 1 ≤ k → d k ≠ 0)
    (hcda1 : c 1 * c 0 / d 1 = 1 + 1 / α 1)
    (hcda : ∀ k, 2 ≤ k → c k * c (k - 1) / d k = (1 + 1 / α k) * (α (k - 1) + 1))
    (k : ℕ) {lam : ℝ} (hlam : lam ≤ 1) :
    (nesterovResidualPoly α k).eval lam =
      (1 - lam) ^ ((k : ℝ) / 2) *
        ((genOrthogonalPoly c d k).eval (Real.sqrt (1 - lam)) /
          (genOrthogonalPoly c d k).eval 1) := by
  obtain ⟨hp, hα_eq⟩ := genOrthogonalPoly_forward_step hα hc0 hd hcda1 hcda
  exact eval_eq_genOrthogonalPoly_of_alpha_eq hp hα_eq k hlam

private lemma monic_and_natDegree_genOrthogonalPoly_one (d : ℕ → ℝ) (n : ℕ) :
    (genOrthogonalPoly (fun _ ↦ 1) d n).Monic ∧
      (genOrthogonalPoly (fun _ ↦ 1) d n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨monic_one, natDegree_one⟩
  | one => simp
  | more k ih0 ih1 =>
    have hrec : genOrthogonalPoly (fun _ ↦ 1) d (k + 2) =
        genOrthogonalPoly (fun _ ↦ 1) d (k + 1) * X -
          C (d (k + 1)) * genOrthogonalPoly (fun _ ↦ 1) d k := by
      rw [genOrthogonalPoly_add_two, map_one, one_mul, mul_comm X]
    have hm1 : (genOrthogonalPoly (fun _ ↦ 1) d (k + 1) * X).Monic :=
      Monic.mul ih1.1 monic_X
    have hnd1 : (genOrthogonalPoly (fun _ ↦ 1) d (k + 1) * X).natDegree = k + 2 := by
      rw [natDegree_mul_X (Monic.ne_zero ih1.1), ih1.2]
    have hdeg_lt : (C (d (k + 1)) * genOrthogonalPoly (fun _ ↦ 1) d k).degree <
        (genOrthogonalPoly (fun _ ↦ 1) d (k + 1) * X).degree := by
      by_cases hz : C (d (k + 1)) * genOrthogonalPoly (fun _ ↦ 1) d k = 0
      · rw [hz, degree_zero, degree_eq_natDegree (Monic.ne_zero hm1)]
        exact WithBot.bot_lt_coe _
      · exact degree_lt_degree ((natDegree_C_mul_le _ _).trans_lt (by omega))
    have hm2 : (genOrthogonalPoly (fun _ ↦ 1) d (k + 1) * X -
        C (d (k + 1)) * genOrthogonalPoly (fun _ ↦ 1) d k).Monic :=
      Monic.sub_of_left hm1 hdeg_lt
    rw [hrec]
    refine ⟨hm2, natDegree_eq_of_degree_eq_some ?_⟩
    rw [degree_sub_eq_left_of_degree_lt hdeg_lt, degree_eq_natDegree (Monic.ne_zero hm1), hnd1]

/-- Canonical Favard moment sequence $m_n = \mathcal{L}(X^n)$ recursively determined by
$\mathcal{L}(1) = 1$ and $\mathcal{L}(P_{m+1}) = 0$ for the monic recurrence family
`genOrthogonalPoly (fun _ ↦ 1) d`. -/
def favardMoment (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
      -∑ j ∈ (Finset.range (m + 1)).attach,
        (genOrthogonalPoly (fun _ ↦ 1) d (m + 1)).coeff j.1 * favardMoment d j.1
  termination_by n => n
  decreasing_by exact Finset.mem_range.mp j.2

/-- Definitional case split of `favardMoment`. -/
theorem favardMoment_def (d : ℕ → ℝ) (n : ℕ) :
    favardMoment d n =
      match n with
      | 0 => 1
      | m + 1 =>
          -∑ j ∈ Finset.range (m + 1),
            (genOrthogonalPoly (fun _ ↦ 1) d (m + 1)).coeff j * favardMoment d j := by
  rcases n with _ | m
  · rw [favardMoment]
  · rw [favardMoment]
    congr 1
    exact Finset.sum_attach (Finset.range (m + 1))
      fun j ↦ (genOrthogonalPoly (fun _ ↦ 1) d (m + 1)).coeff j * favardMoment d j

/-- Base moment `favardMoment d 0 = 1`. -/
@[simp, grind =]
theorem favardMoment_zero (d : ℕ → ℝ) : favardMoment d 0 = 1 := by
  rw [favardMoment]

/-- Recursive moment formula for `favardMoment d (m + 1)`. -/
theorem favardMoment_succ (d : ℕ → ℝ) (m : ℕ) :
    favardMoment d (m + 1) =
      -∑ j ∈ Finset.range (m + 1),
        (genOrthogonalPoly (fun _ ↦ 1) d (m + 1)).coeff j * favardMoment d j :=
  favardMoment_def d (m + 1)

/-- Canonical Favard moment linear functional $\mathcal{L} : \mathbb{R}[X] \to \mathbb{R}$ making
the monic symmetric recurrence family `genOrthogonalPoly (fun _ ↦ 1) d` orthogonal with
$\mathcal{L}(1) = 1$ and $\mathcal{L}(P_n^2) = \prod_{j=1}^n d_j$. -/
def favardFunctional (d : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := p.sum fun m a ↦ a * favardMoment d m
  map_add' p q :=
    p.sum_add_index q (fun m a ↦ a * favardMoment d m) (fun _ ↦ zero_mul _)
      fun _ _ _ ↦ add_mul _ _ _
  map_smul' r p := by
    rw [RingHom.id_apply, smul_eq_mul,
      Polynomial.sum_smul_index' p r (fun m a ↦ a * favardMoment d m) (fun _ ↦ zero_mul _),
      Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [smul_eq_mul, mul_assoc]

private lemma favardFunctional_apply_eq (d : ℕ → ℝ) (p : ℝ[X]) :
    favardFunctional d p = p.sum fun m a ↦ a * favardMoment d m := rfl

/-- Normalization $\mathcal{L}(1) = 1$ of `favardFunctional`. -/
@[simp, grind =]
theorem favardFunctional_one (d : ℕ → ℝ) : favardFunctional d 1 = 1 := by
  rw [favardFunctional_apply_eq, ← C_1,
    sum_C_index (f := fun m a ↦ a * favardMoment d m) (zero_mul _),
    favardMoment_zero, one_mul]

/-- Constant-polynomial multiplication law $\mathcal{L}(C(r) q) = r \mathcal{L}(q)$ for
`favardFunctional`. -/
@[simp]
theorem favardFunctional_C_mul (d : ℕ → ℝ) (r : ℝ) (q : ℝ[X]) :
    favardFunctional d (C r * q) = r * favardFunctional d q := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma favardFunctional_genOrthogonalPoly_one (d : ℕ → ℝ) (n : ℕ) :
    favardFunctional d (genOrthogonalPoly (fun _ ↦ 1) d n) = if n = 0 then 1 else 0 := by
  rcases n with _ | m
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    obtain ⟨hm, hnd⟩ := monic_and_natDegree_genOrthogonalPoly_one d (m + 1)
    have hcoeff : (genOrthogonalPoly (fun _ ↦ 1) d (m + 1)).coeff (m + 1) = 1 :=
      (congrArg (genOrthogonalPoly (fun _ ↦ 1) d (m + 1)).coeff hnd.symm).trans
        (Monic.leadingCoeff hm)
    rw [favardFunctional_apply_eq,
      sum_over_range' _ (fun _ ↦ zero_mul _) (m + 2) (by omega), Finset.sum_range_succ,
      hcoeff, one_mul, favardMoment_succ, add_neg_cancel]

private lemma favardFunctional_genOrthogonalPoly_mul (d : ℕ → ℝ) (m n : ℕ) :
    favardFunctional d (genOrthogonalPoly (fun _ ↦ 1) d m * genOrthogonalPoly (fun _ ↦ 1) d n) =
      if m = n then ∏ j ∈ Finset.Icc 1 m, d j else 0 := by
  let P := genOrthogonalPoly (fun _ ↦ 1) d
  have hX : ∀ k : ℕ, X * P (k + 1) = P (k + 2) + C (d (k + 1)) * P k := fun k ↦ by
    have h := genOrthogonalPoly_add_two (fun _ ↦ 1) d k
    simp only [map_one, one_mul] at h
    change X * P (k + 1) = P (k + 2) + C (d (k + 1)) * P k
    linear_combination -h
  induction m using Nat.twoStepInduction generalizing n with
  | zero =>
    change favardFunctional d (P 0 * P n) = _
    rw [show P 0 = 1 from rfl, one_mul, favardFunctional_genOrthogonalPoly_one]
    rcases n with _ | n <;> simp
  | one =>
    change favardFunctional d (P 1 * P n) = _
    have hP1 : P 1 = X := by change genOrthogonalPoly (fun _ ↦ 1) d 1 = X; simp
    rcases n with _ | k
    · rw [hP1, show P 0 = 1 from rfl, mul_one, ← hP1, favardFunctional_genOrthogonalPoly_one]
      simp
    · rw [hP1, hX k, map_add, favardFunctional_C_mul, favardFunctional_genOrthogonalPoly_one,
        favardFunctional_genOrthogonalPoly_one]
      rcases k with _ | k <;> simp
  | more m ih0 ih1 =>
    change favardFunctional d (P (m + 2) * P n) = _
    rcases n with _ | k
    · rw [show P 0 = 1 from rfl, mul_one, favardFunctional_genOrthogonalPoly_one]; simp
    · have hexp : P (m + 2) * P (k + 1) =
          P (m + 1) * P (k + 2) + C (d (k + 1)) * (P (m + 1) * P k) -
            C (d (m + 1)) * (P m * P (k + 1)) := by
        have hm := hX m
        have hk := hX k
        linear_combination -P (k + 1) * hm + P (m + 1) * hk
      rw [hexp, map_sub, map_add, favardFunctional_C_mul, favardFunctional_C_mul]
      change favardFunctional d (genOrthogonalPoly (fun _ ↦ 1) d (m + 1) *
          genOrthogonalPoly (fun _ ↦ 1) d (k + 2)) +
        d (k + 1) * favardFunctional d (genOrthogonalPoly (fun _ ↦ 1) d (m + 1) *
          genOrthogonalPoly (fun _ ↦ 1) d k) -
        d (m + 1) * favardFunctional d (genOrthogonalPoly (fun _ ↦ 1) d m *
          genOrthogonalPoly (fun _ ↦ 1) d (k + 1)) = _
      rw [ih1 (k + 2), ih1 k, ih0 (k + 1)]
      by_cases hmk : m + 2 = k + 1
      · have hk_eq : k = m + 1 := by omega
        subst hk_eq
        simp only [show m + 1 ≠ m + 3 by omega, show m ≠ m + 2 by omega, ↓reduceIte,
          zero_add, mul_zero, sub_zero, show m + 1 + 1 = m + 2 by omega]
        rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]
      · simp only [hmk, ↓reduceIte, show m + 1 ≠ k by omega, mul_zero, add_zero]
        by_cases hmk' : m = k + 1
        · subst hmk'
          simp only [↓reduceIte]
          rw [show Finset.Icc 1 (k + 1 + 1) = insert (k + 2) (Finset.Icc 1 (k + 1)) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.prod_insert (by simp), show k + 1 + 1 = k + 2 from rfl, sub_self]
        · simp [hmk']

/-- Orthogonality of `genOrthogonalPoly (fun _ ↦ 1) d` with respect to `favardFunctional d`. -/
theorem favardFunctional_genOrthogonalPoly_mul_eq_zero (d : ℕ → ℝ) {m n : ℕ} (hmn : m ≠ n) :
    favardFunctional d (genOrthogonalPoly (fun _ ↦ 1) d m * genOrthogonalPoly (fun _ ↦ 1) d n) =
      0 := by
  rw [favardFunctional_genOrthogonalPoly_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hmn]

/-- Strict positivity of the Favard squared norms $\mathcal{L}(P_n^2) = \prod_{j=1}^n d_j > 0$
whenever $d_k > 0$ for all $k \ge 1$. -/
theorem favardFunctional_genOrthogonalPoly_mul_self_pos {d : ℕ → ℝ} (hd : ∀ k, 1 ≤ k → 0 < d k)
    (n : ℕ) :
    0 < favardFunctional d
      (genOrthogonalPoly (fun _ ↦ 1) d n * genOrthogonalPoly (fun _ ↦ 1) d n) := by
  rw [favardFunctional_genOrthogonalPoly_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  exact Finset.prod_pos fun j hj ↦ hd j (Finset.mem_Icc.mp hj).1

/-- Constructive existence of Favard-orthogonal three-term recurrence polynomials $P_n$ (equipped
with an explicit positive-norm moment functional $\mathcal{L} : \mathbb{R}[X] \to \mathbb{R}$)
representing $r_k(\lambda)$ for any strictly positive momentum sequence $\alpha_k > 0$. -/
theorem exists_genOrthogonalPoly_of_pos {α : ℕ → ℝ} (hα : ∀ k, 1 ≤ k → 0 < α k) :
    ∃ (c d : ℕ → ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ),
      (∀ m n, m ≠ n → L (genOrthogonalPoly c d m * genOrthogonalPoly c d n) = 0) ∧
      (∀ n, 0 < L (genOrthogonalPoly c d n * genOrthogonalPoly c d n)) ∧
      (∀ k, 1 ≤ k → 0 < d k / (c k * c (k - 1))) ∧
      c 1 * c 0 / d 1 = 1 + 1 / α 1 ∧
      (∀ k, 2 ≤ k → c k * c (k - 1) / d k = (1 + 1 / α k) * (α (k - 1) + 1)) ∧
      (∀ n, (genOrthogonalPoly c d n).eval 1 ≠ 0) ∧
      ∀ k, 1 ≤ k → ∀ lam ≤ 1,
        (nesterovResidualPoly α k).eval lam =
          (1 - lam) ^ ((k : ℝ) / 2) *
            ((genOrthogonalPoly c d k).eval (Real.sqrt (1 - lam)) /
              (genOrthogonalPoly c d k).eval 1) := by
  let c : ℕ → ℝ := fun _ ↦ 1
  let d : ℕ → ℝ := fun k ↦
    if k = 1 then α 1 / (α 1 + 1) else α k / ((α k + 1) * (α (k - 1) + 1))
  have hd_pos : ∀ k, 1 ≤ k → 0 < d k := fun k hk ↦ by
    dsimp [d]; split_ifs with hk1
    · have := hα 1 le_rfl; positivity
    · have := hα k hk; have := hα (k - 1) (by omega); positivity
  have hd_ne : ∀ k, 1 ≤ k → d k ≠ 0 := fun k hk ↦ (hd_pos k hk).ne'
  have hcda1 : c 1 * c 0 / d 1 = 1 + 1 / α 1 := by
    dsimp [c, d]
    have h1 : α 1 ≠ 0 := (hα 1 le_rfl).ne'
    have h11 : α 1 + 1 ≠ 0 := by linarith [hα 1 le_rfl]
    field_simp [h1, h11]
  have hcda : ∀ k, 2 ≤ k → c k * c (k - 1) / d k = (1 + 1 / α k) * (α (k - 1) + 1) := by
    intro k hk; dsimp [c, d]; rw [ite_eq_right_iff.mpr (by omega)]
    have hk0 : α k ≠ 0 := (hα k (by omega)).ne'
    have hk1 : α k + 1 ≠ 0 := by linarith [hα k (by omega)]
    have hkm1 : α (k - 1) + 1 ≠ 0 := by linarith [hα (k - 1) (by omega)]
    field_simp [hk0, hk1, hkm1]
  refine ⟨c, d, favardFunctional d,
    fun _ _ hmn ↦ favardFunctional_genOrthogonalPoly_mul_eq_zero d hmn,
    favardFunctional_genOrthogonalPoly_mul_self_pos hd_pos,
    fun k hk ↦ by dsimp [c]; simpa using hd_pos k hk, hcda1, hcda,
    eval_one_genOrthogonalPoly_ne_zero_of_pos hα one_ne_zero hd_ne hcda1 hcda,
    fun k _ lam hlam ↦
      eval_nesterovResidualPoly_eq_genOrthogonalPoly hα one_ne_zero hd_ne hcda1 hcda k hlam⟩

/-- Counterexample refuting the unqualified converse between symmetric three-term orthogonal
polynomials and Nesterov residual polynomials: for $c_n = d_n = 1$, $P_n(x) = U_n(x / 2)$ is
orthogonal on $[-2, 2]$ against $\sqrt{4 - x^2}$ with positive squared norm $2\pi$, yet
$P_2(1) = 0$, $c_1 c_0 / d_1 = 1 \neq 1 + 1 / \alpha_1$ for every $\alpha_1 \neq 0$, and the
residual representation fails at $k = 2$ both literally and after clearing denominators. -/
theorem counterexample_genOrthogonalPoly_converse :
    let c : ℕ → ℝ := fun _ ↦ 1
    let d : ℕ → ℝ := fun _ ↦ 1
    (∀ n : ℕ, genOrthogonalPoly c d n = (Chebyshev.U ℝ n).comp (C (1 / 2) * X)) ∧
    (∀ m n : ℕ, m ≠ n →
      ∫ x in (-2 : ℝ)..2, Real.sqrt (4 - x ^ 2) *
        (genOrthogonalPoly c d m).eval x * (genOrthogonalPoly c d n).eval x = 0) ∧
    (∀ n : ℕ,
      ∫ x in (-2 : ℝ)..2, Real.sqrt (4 - x ^ 2) *
        (genOrthogonalPoly c d n).eval x * (genOrthogonalPoly c d n).eval x = 2 * Real.pi) ∧
    (genOrthogonalPoly c d 2).eval 1 = 0 ∧
    (∀ α₁ : ℝ, α₁ ≠ 0 → c 1 * c 0 / d 1 ≠ 1 + 1 / α₁) ∧
    (∀ α : ℕ → ℝ, (nesterovResidualPoly α 2).eval 0 ≠
      (1 - (0 : ℝ)) ^ ((2 : ℝ) / 2) *
        ((genOrthogonalPoly c d 2).eval (Real.sqrt (1 - 0)) /
          (genOrthogonalPoly c d 2).eval 1)) ∧
    (∀ α : ℕ → ℝ,
      (genOrthogonalPoly c d 2).eval 1 * (nesterovResidualPoly α 2).eval (3 / 4) ≠
        (1 - (3 / 4 : ℝ)) ^ ((2 : ℝ) / 2) *
          (genOrthogonalPoly c d 2).eval (Real.sqrt (1 - 3 / 4))) := by
  dsimp only
  set c : ℕ → ℝ := fun _ ↦ 1
  set d : ℕ → ℝ := fun _ ↦ 1
  have h2half : (2 : ℝ[X]) * (C (1 / 2) * X) = X := by
    rw [← C_ofNat, ← mul_assoc, ← map_mul]; norm_num
  have hU : ∀ n : ℕ, genOrthogonalPoly c d n = (Chebyshev.U ℝ n).comp (C (1 / 2) * X) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one =>
      simp only [genOrthogonalPoly_one, c, map_one, one_mul, Nat.cast_one, Chebyshev.U_one,
        mul_comp, ofNat_comp, X_comp]
      exact h2half.symm
    | more k ih0 ih1 =>
      rw [genOrthogonalPoly_add_two, ih1, ih0]
      dsimp only [c, d]
      have hUrec := Chebyshev.U_add_two ℝ (k : ℤ)
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at hUrec
      rw [hUrec, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp, map_one, one_mul, one_mul,
        show (Nat.cast 2 : ℝ[X]) = 2 by simp, h2half]
  have hint : ∀ m n : ℕ,
      ∫ x in (-2 : ℝ)..2, Real.sqrt (4 - x ^ 2) *
        (genOrthogonalPoly c d m).eval x * (genOrthogonalPoly c d n).eval x =
      if m = n then 2 * Real.pi else 0 := by
    intro m n
    have hcongr : ∀ x : ℝ,
        Real.sqrt (4 - x ^ 2) *
          (genOrthogonalPoly c d m).eval x * (genOrthogonalPoly c d n).eval x =
        2 * (Real.sqrt (1 - (1 / 2 * x) ^ 2) *
          (Chebyshev.U ℝ m).eval (1 / 2 * x) * (Chebyshev.U ℝ n).eval (1 / 2 * x)) := fun x ↦ by
      rw [hU m, hU n, eval_comp, eval_comp, eval_mul, eval_C, eval_X,
        show 4 - x ^ 2 = 4 * (1 - (1 / 2 * x) ^ 2) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    simp_rw [hcongr, intervalIntegral.integral_const_mul]
    let F : ℝ → ℝ := fun u ↦
      Real.sqrt (1 - u ^ 2) * (Chebyshev.U ℝ m).eval u * (Chebyshev.U ℝ n).eval u
    have hsub := intervalIntegral.integral_comp_mul_left (f := F)
      (a := (-2 : ℝ)) (b := 2) (c := (1 / 2 : ℝ)) (by norm_num)
    dsimp only [F] at hsub
    rw [hsub, show (1 / 2 : ℝ) * -2 = -1 by norm_num, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      smul_eq_mul, PaperLib.Polynomial.Chebyshev.integral_sqrt_one_sub_sq_mul_U_mul_U]
    split_ifs <;> ring
  have hp2 : (genOrthogonalPoly c d 2).eval 1 = 0 := by
    rw [genOrthogonalPoly_add_two, genOrthogonalPoly_one, genOrthogonalPoly_zero]; simp [c, d]
  refine ⟨hU, fun m n hmn ↦ by rw [hint m n, ite_eq_right_iff.mpr (fun h ↦ absurd h hmn)],
    fun n ↦ by rw [hint n n]; simp, hp2, ?_, ?_, ?_⟩
  · intro α₁ hα₁ heq
    exact div_ne_zero one_ne_zero hα₁ (by linarith)
  · intro α; rw [eval_zero_nesterovResidualPoly, hp2, div_zero, mul_zero]; exact one_ne_zero
  · intro α
    rw [hp2, zero_mul, show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      genOrthogonalPoly_add_two, genOrthogonalPoly_one, genOrthogonalPoly_zero]
    dsimp only [c, d]; norm_num

/-- Repaired converse of the general orthogonal-polynomial representation: when $c_n \neq 0$,
$d_k \neq 0$ ($k \ge 1$), and the sharp non-vanishing condition $\forall n,\, P_n(1) \neq 0$ holds,
$\alpha_k = d_k P_{k - 1}(1) / P_{k + 1}(1)$ satisfies $\alpha_k \neq 0$, $\alpha_k + 1 \neq 0$,
the coefficient identities, and the residual representation. -/
theorem exists_nesterovAlpha_of_genOrthogonalPoly {c d : ℕ → ℝ}
    (hc : ∀ n, c n ≠ 0) (hd : ∀ k, 1 ≤ k → d k ≠ 0)
    (hp : ∀ n, (genOrthogonalPoly c d n).eval 1 ≠ 0) :
    let α : ℕ → ℝ := fun k ↦
      d k * (genOrthogonalPoly c d (k - 1)).eval 1 / (genOrthogonalPoly c d (k + 1)).eval 1
    (∀ k, 1 ≤ k → α k ≠ 0) ∧
    (∀ k, 1 ≤ k → α k + 1 ≠ 0) ∧
    c 1 * c 0 / d 1 = 1 + 1 / α 1 ∧
    (∀ k, 2 ≤ k → c k * c (k - 1) / d k = (1 + 1 / α k) * (α (k - 1) + 1)) ∧
    ∀ k, 1 ≤ k → ∀ lam ≤ 1,
      (nesterovResidualPoly α k).eval lam =
        (1 - lam) ^ ((k : ℝ) / 2) *
          ((genOrthogonalPoly c d k).eval (Real.sqrt (1 - lam)) /
            (genOrthogonalPoly c d k).eval 1) := by
  intro α
  let p : ℕ → ℝ := fun n ↦ (genOrthogonalPoly c d n).eval 1
  have hrec : ∀ k, 1 ≤ k → p (k + 1) = c k * p k - d k * p (k - 1) := fun k hk ↦ by
    dsimp [p]; simpa using congrArg (eval 1) (genOrthogonalPoly_succ_of_pos c d hk)
  have h1α : ∀ k, 1 ≤ k → α k + 1 = c k * p k / p (k + 1) := fun k hk ↦ by
    dsimp [α, p]
    have hp_succ : p (k + 1) ≠ 0 := hp (k + 1)
    dsimp [p] at hp_succ; field_simp [hp_succ]; linarith [hrec k hk]
  have hα_ne : ∀ k, 1 ≤ k → α k ≠ 0 := fun k hk ↦
    div_ne_zero (mul_ne_zero (hd k hk) (hp (k - 1))) (hp (k + 1))
  have h1α_ne : ∀ k, 1 ≤ k → α k + 1 ≠ 0 := fun k hk ↦ by
    rw [h1α k hk]; exact div_ne_zero (mul_ne_zero (hc k) (hp k)) (hp (k + 1))
  refine ⟨hα_ne, h1α_ne, ?_, ?_, fun k _ lam hlam ↦
    eval_eq_genOrthogonalPoly_of_alpha_eq hp (fun _ _ ↦ rfl) k hlam⟩
  · have hsum1 := h1α 1 le_rfl
    have hp2 : p 2 ≠ 0 := hp 2
    have hd1 : d 1 ≠ 0 := hd 1 le_rfl
    have hα1 : α 1 ≠ 0 := hα_ne 1 le_rfl
    rw [show 1 + 1 / α 1 = (α 1 + 1) / α 1 by field_simp [hα1], hsum1]
    dsimp [α, p] at hp2 ⊢
    simp only [eval_mul, eval_C, eval_X, mul_one, eval_one]
    field_simp [hd1, hp2]
  · intro k hk
    have hsumk := h1α k (by omega)
    have hsumkm1 := h1α (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hsumkm1
    have hαk : α k ≠ 0 := hα_ne k (by omega)
    rw [show 1 + 1 / α k = (α k + 1) / α k by field_simp [hαk], hsumk, hsumkm1]
    have hdk : d k ≠ 0 := hd k (by omega)
    have hpk1 : p (k + 1) ≠ 0 := hp (k + 1)
    have hpk : p k ≠ 0 := hp k
    have hpkm1 : p (k - 1) ≠ 0 := hp (k - 1)
    dsimp [α, p] at hpk1 hpk hpkm1 ⊢
    field_simp [hdk, hpk1, hpk, hpkm1]

/-! #### FISTA and Physicists' Hermite Illustrations -/

/-- Classical Nesterov / FISTA auxiliary sequence defined by $t_0 = 1$, $t_1 = 1$, and
$t_{k + 1} = \frac{1 + \sqrt{1 + 4 t_k^2}}{2}$ for $k \ge 1$. -/
def fistaSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => (1 + Real.sqrt (1 + 4 * fistaSeq (k + 1) ^ 2)) / 2

/-- Definitional case split of `fistaSeq`. -/
theorem fistaSeq_def (n : ℕ) :
    fistaSeq n =
      match n with
      | 0 => 1
      | 1 => 1
      | k + 2 => (1 + Real.sqrt (1 + 4 * fistaSeq (k + 1) ^ 2)) / 2 := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =]
theorem fistaSeq_zero : fistaSeq 0 = 1 := rfl

@[simp, grind =]
theorem fistaSeq_one : fistaSeq 1 = 1 := rfl

/-- Step equation for `fistaSeq (k + 2)`. -/
theorem fistaSeq_add_two (k : ℕ) :
    fistaSeq (k + 2) = (1 + Real.sqrt (1 + 4 * fistaSeq (k + 1) ^ 2)) / 2 := rfl

/-- Step equation for `fistaSeq (k + 1)` when `1 ≤ k`. -/
theorem fistaSeq_succ_of_pos {k : ℕ} (hk : 1 ≤ k) :
    fistaSeq (k + 1) = (1 + Real.sqrt (1 + 4 * fistaSeq k ^ 2)) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Every term of `fistaSeq` is strictly positive. -/
theorem fistaSeq_pos (k : ℕ) : 0 < fistaSeq k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more k _ _ => rw [fistaSeq_add_two]; positivity

/-- For `2 ≤ k`, `1 < fistaSeq k`. -/
theorem one_lt_fistaSeq {k : ℕ} (hk : 2 ≤ k) : 1 < fistaSeq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm : 0 < fistaSeq (m + 1) := fistaSeq_pos (m + 1)
  have hgt : 1 < Real.sqrt (1 + 4 * fistaSeq (m + 1) ^ 2) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  rw [fistaSeq_add_two]; linarith

/-- Defining quadratic identity $t_{k + 1}(t_{k + 1} - 1) = t_k^2$ of `fistaSeq` for $k \ge 1$. -/
theorem fistaSeq_succ_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    fistaSeq (k + 1) * (fistaSeq (k + 1) - 1) = fistaSeq k ^ 2 := by
  rw [fistaSeq_succ_of_pos hk]
  have hs : Real.sqrt (1 + 4 * fistaSeq k ^ 2) ^ 2 = 1 + 4 * fistaSeq k ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination hs / 4

/-- FISTA momentum parameter $\alpha_k = \frac{t_k - 1}{t_{k + 1}}$. -/
def fistaAlpha (k : ℕ) : ℝ :=
  (fistaSeq k - 1) / fistaSeq (k + 1)

/-- Definitional formula for `fistaAlpha`. -/
theorem fistaAlpha_def (k : ℕ) : fistaAlpha k = (fistaSeq k - 1) / fistaSeq (k + 1) := rfl

@[simp, grind =]
theorem fistaAlpha_one : fistaAlpha 1 = 0 := by simp [fistaAlpha_def]

/-- Strict positivity of `fistaAlpha k` for `2 ≤ k`. -/
theorem fistaAlpha_pos {k : ℕ} (hk : 2 ≤ k) : 0 < fistaAlpha k :=
  div_pos (sub_pos.mpr (one_lt_fistaSeq hk)) (fistaSeq_pos (k + 1))

/-- First three-term recurrence coefficient $c_k = 1 + \frac{t_k}{t_{k + 1}}$ associated with
FISTA. -/
def fistaC (k : ℕ) : ℝ :=
  1 + fistaSeq k / fistaSeq (k + 1)

/-- Definitional formula for `fistaC`. -/
theorem fistaC_def (k : ℕ) : fistaC k = 1 + fistaSeq k / fistaSeq (k + 1) := rfl

/-- Second three-term recurrence coefficient $d_k = c_{k - 1} - 1$ associated with FISTA. -/
def fistaD (k : ℕ) : ℝ :=
  fistaC (k - 1) - 1

/-- Definitional formula for `fistaD`. -/
theorem fistaD_def (k : ℕ) : fistaD k = fistaC (k - 1) - 1 := rfl

/-- Algebraic factorization of $(1 + 1 / \alpha_k)(\alpha_{k - 1} + 1)$ for the FISTA sequence
when $k \ge 2$. -/
theorem fistaAlpha_mul_add_one_eq {k : ℕ} (hk : 2 ≤ k) :
    (1 + 1 / fistaAlpha k) * (fistaAlpha (k - 1) + 1) =
      (fistaSeq k / fistaSeq (k - 1)) * (1 + fistaSeq k / fistaSeq (k + 1)) *
        (1 + fistaSeq (k - 1) / fistaSeq k) := by
  have ht_prev : fistaSeq (k - 1) ≠ 0 := (fistaSeq_pos (k - 1)).ne'
  have ht_curr : fistaSeq k ≠ 0 := (fistaSeq_pos k).ne'
  have ht_next : fistaSeq (k + 1) ≠ 0 := (fistaSeq_pos (k + 1)).ne'
  have ht_sub : fistaSeq k - 1 ≠ 0 := (sub_pos.mpr (one_lt_fistaSeq hk)).ne'
  have hq1 : fistaSeq (k + 1) * (fistaSeq (k + 1) - 1) = fistaSeq k ^ 2 :=
    fistaSeq_succ_mul_sub_one (by omega)
  have hq0 : fistaSeq k * (fistaSeq k - 1) = fistaSeq (k - 1) ^ 2 := by
    simpa [show k - 1 + 1 = k by omega] using fistaSeq_succ_mul_sub_one (k := k - 1) (by omega)
  have hf1 : 1 + 1 / fistaAlpha k =
      fistaSeq k * (1 + fistaSeq k / fistaSeq (k + 1)) / (fistaSeq k - 1) := by
    rw [fistaAlpha_def]; field_simp [ht_next, ht_sub]; linear_combination hq1
  have hf2 : fistaAlpha (k - 1) + 1 =
      fistaSeq (k - 1) * (1 + fistaSeq (k - 1) / fistaSeq k) / fistaSeq k := by
    rw [fistaAlpha_def, show k - 1 + 1 = k by omega]; field_simp [ht_curr]; linear_combination hq0
  rw [hf1, hf2]; field_simp [ht_prev, ht_curr, ht_sub]
  linear_combination -(fistaSeq (k + 1) + fistaSeq k) * (fistaSeq k + fistaSeq (k - 1)) * hq0

/-- Matching identity $c_k c_{k - 1} / d_k = (1 + 1 / \alpha_k)(\alpha_{k - 1} + 1)$ for FISTA
when $k \ge 2$. -/
theorem fistaC_mul_div_fistaD {k : ℕ} (hk : 2 ≤ k) :
    fistaC k * fistaC (k - 1) / fistaD k =
      (1 + 1 / fistaAlpha k) * (fistaAlpha (k - 1) + 1) := by
  rw [fistaAlpha_mul_add_one_eq hk, fistaD_def, fistaC_def, fistaC_def,
    show k - 1 + 1 = k by omega, add_sub_cancel_left]
  have ht_prev : fistaSeq (k - 1) ≠ 0 := (fistaSeq_pos (k - 1)).ne'
  have ht_curr : fistaSeq k ≠ 0 := (fistaSeq_pos k).ne'
  have ht_next : fistaSeq (k + 1) ≠ 0 := (fistaSeq_pos (k + 1)).ne'
  field_simp [ht_prev, ht_curr, ht_next]

private lemma exists_odd_eval_one_hermite_genOrthogonalPoly (n : ℕ) :
    ∃ b : ℤ, Odd b ∧
      (genOrthogonalPoly (fun _ ↦ 2) (fun k ↦ 2 * (k : ℝ)) n).eval 1 =
        (2 : ℝ) ^ ((n + 1) / 2) * (b : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, odd_one, by simp⟩
  | one => exact ⟨1, odd_one, by simp⟩
  | more k ih0 ih1 =>
    rcases ih0 with ⟨b0, hb0, heq0⟩
    rcases ih1 with ⟨b1, hb1, heq1⟩
    have hrec : (genOrthogonalPoly (fun _ ↦ 2) (fun m ↦ 2 * (m : ℝ)) (k + 2)).eval 1 =
        2 * (genOrthogonalPoly (fun _ ↦ 2) (fun m ↦ 2 * (m : ℝ)) (k + 1)).eval 1 -
          2 * ((k : ℝ) + 1) *
            (genOrthogonalPoly (fun _ ↦ 2) (fun m ↦ 2 * (m : ℝ)) k).eval 1 := by
      have h := congrArg (eval 1)
        (genOrthogonalPoly_add_two (fun _ ↦ (2 : ℝ)) (fun m ↦ 2 * (m : ℝ)) k)
      simpa only [eval_sub, eval_mul, eval_C, eval_X, mul_one, Nat.cast_add, Nat.cast_one] using h
    rw [hrec, heq1, heq0]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m + 1) / 2 = m by omega, show (m + m + 1 + 1) / 2 = m + 1 by omega,
        show (m + m + 2 + 1) / 2 = m + 1 by omega]
      refine ⟨2 * b1 - (2 * (m : ℤ) + 1) * b0,
        (even_two_mul b1).sub_odd ((even_two_mul (m : ℤ)).add_one.mul hb0), ?_⟩
      push_cast; rw [pow_succ]; ring
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1 + 2 + 1) / 2 = m + 2 by omega]
      refine ⟨b1 - 2 * ((m : ℤ) + 1) * b0,
        hb1.sub_even (Even.mul_right (even_two_mul _) b0), ?_⟩
      push_cast; rw [show m + 2 = (m + 1) + 1 by omega, pow_succ (2 : ℝ) (m + 1)]; ring

/-- Non-vanishing at $1$ of the physicists' Hermite polynomials $H_n$ generated by $c_k = 2$ and
$d_k = 2 k$: $H_n(1) \neq 0$ for all $n \in \mathbb{N}$. -/
theorem eval_one_genOrthogonalPoly_hermite_ne_zero (n : ℕ) :
    (genOrthogonalPoly (fun _ ↦ 2) (fun k ↦ 2 * (k : ℝ)) n).eval 1 ≠ 0 := by
  obtain ⟨b, hb, heq⟩ := exists_odd_eval_one_hermite_genOrthogonalPoly n
  rw [heq]
  have hb0 : b ≠ 0 := by rintro rfl; exact Int.not_even_iff_odd.mpr hb ⟨0, rfl⟩
  exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hb0)

/-- Recursive momentum sequence associated with the physicists' Hermite polynomials ($c_k = 2$,
$d_k = 2 k$): $a_0 = 0$, $a_1 = 1$, and
$a_{k + 2} = \frac{1 + a_{k + 1}}{\frac{2}{k + 2} - a_{k + 1} - 1}$. -/
def hermiteNesterovAlpha : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
      (1 + hermiteNesterovAlpha (k + 1)) /
        (2 / ((k : ℝ) + 2) - hermiteNesterovAlpha (k + 1) - 1)

/-- Definitional case split of `hermiteNesterovAlpha`. -/
theorem hermiteNesterovAlpha_def (n : ℕ) :
    hermiteNesterovAlpha n =
      match n with
      | 0 => 0
      | 1 => 1
      | k + 2 =>
          (1 + hermiteNesterovAlpha (k + 1)) /
            (2 / ((k : ℝ) + 2) - hermiteNesterovAlpha (k + 1) - 1) := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =]
theorem hermiteNesterovAlpha_zero : hermiteNesterovAlpha 0 = 0 := rfl

@[simp, grind =]
theorem hermiteNesterovAlpha_one : hermiteNesterovAlpha 1 = 1 := rfl

/-- Step recurrence for `hermiteNesterovAlpha (k + 2)`. -/
theorem hermiteNesterovAlpha_add_two (k : ℕ) :
    hermiteNesterovAlpha (k + 2) =
      (1 + hermiteNesterovAlpha (k + 1)) /
        (2 / ((k : ℝ) + 2) - hermiteNesterovAlpha (k + 1) - 1) := rfl

/-- Closed-form ratio $a_n = 2 n H_{n - 1}(1) / H_{n + 1}(1)$ of `hermiteNesterovAlpha` for all
$n \in \mathbb{N}$. -/
theorem hermiteNesterovAlpha_eq_div_eval_one (n : ℕ) :
    hermiteNesterovAlpha n =
      (2 * (n : ℝ)) *
        (genOrthogonalPoly (fun _ ↦ 2) (fun k ↦ 2 * (k : ℝ)) (n - 1)).eval 1 /
        (genOrthogonalPoly (fun _ ↦ 2) (fun k ↦ 2 * (k : ℝ)) (n + 1)).eval 1 := by
  let c : ℕ → ℝ := fun _ ↦ 2
  let d : ℕ → ℝ := fun k ↦ 2 * (k : ℝ)
  have hc : ∀ m, c m ≠ 0 := fun _ ↦ by norm_num [c]
  have hd : ∀ k, 1 ≤ k → d k ≠ 0 := fun k hk ↦ by
    dsimp [d]; exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hp : ∀ m, (genOrthogonalPoly c d m).eval 1 ≠ 0 := eval_one_genOrthogonalPoly_hermite_ne_zero
  obtain ⟨hα_ne, h1α_ne, _, hcda, _⟩ := exists_nesterovAlpha_of_genOrthogonalPoly hc hd hp
  set α_rep : ℕ → ℝ := fun k ↦
    d k * (genOrthogonalPoly c d (k - 1)).eval 1 / (genOrthogonalPoly c d (k + 1)).eval 1
  change hermiteNesterovAlpha n = α_rep n
  induction n with
  | zero => dsimp [α_rep, d]; norm_num
  | succ m ih =>
    rcases m with _ | k
    · simp only [Nat.zero_add, hermiteNesterovAlpha_one]; dsimp [α_rep, c, d]
      rw [genOrthogonalPoly_add_two, genOrthogonalPoly_one, genOrthogonalPoly_zero]; norm_num
    · rw [hermiteNesterovAlpha_add_two, ih]
      have hstep := hcda (k + 2) (by omega)
      rw [show k + 2 - 1 = k + 1 by omega] at hstep
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      rw [show c (k + 2) * c (k + 1) / d (k + 2) = 2 / ((k : ℝ) + 2) by
        dsimp [c, d]; push_cast; field_simp [hk2]] at hstep
      have h1_ne : α_rep (k + 1) + 1 ≠ 0 := h1α_ne (k + 1) (by omega)
      have hα2_ne : α_rep (k + 2) ≠ 0 := hα_ne (k + 2) (by omega)
      have h1_ne' : 1 + α_rep (k + 1) ≠ 0 := by rwa [add_comm]
      have hinv : 1 / α_rep (k + 2) =
          (2 / ((k : ℝ) + 2) - α_rep (k + 1) - 1) / (1 + α_rep (k + 1)) := by
        have hdiv := ((div_eq_iff h1_ne).mpr hstep).symm
        calc 1 / α_rep (k + 2) = (2 / ((k : ℝ) + 2)) / (α_rep (k + 1) + 1) - 1 := by linarith
          _ = (2 / ((k : ℝ) + 2) - α_rep (k + 1) - 1) / (1 + α_rep (k + 1)) := by
              rw [add_comm (α_rep (k + 1)) 1]; field_simp [h1_ne']; ring
      simpa only [one_div, inv_inv, inv_div] using (congrArg Inv.inv hinv).symm

/-- Non-vanishing of the denominator $\frac{2}{k + 2} - a_{k + 1} - 1 \neq 0$ at every step of
`hermiteNesterovAlpha`, confirming that the recurrence never divides by zero. -/
theorem hermiteNesterovAlpha_denom_ne_zero (k : ℕ) :
    2 / ((k : ℝ) + 2) - hermiteNesterovAlpha (k + 1) - 1 ≠ 0 := by
  intro hz
  have h0 : hermiteNesterovAlpha (k + 2) = 0 := by
    rw [hermiteNesterovAlpha_add_two, hz, div_zero]
  rw [hermiteNesterovAlpha_eq_div_eval_one (k + 2)] at h0
  have hk2 : 2 * (((k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  exact div_ne_zero
    (mul_ne_zero hk2 (eval_one_genOrthogonalPoly_hermite_ne_zero (k + 1)))
    (eval_one_genOrthogonalPoly_hermite_ne_zero (k + 3)) h0

/-- Coefficient coupling identities for `hermiteNesterovAlpha` with $c_k = 2$ and $d_k = 2 k$. -/
theorem hermiteNesterovAlpha_cda :
    let c : ℕ → ℝ := fun _ ↦ 2
    let d : ℕ → ℝ := fun k ↦ 2 * (k : ℝ)
    c 1 * c 0 / d 1 = 1 + 1 / hermiteNesterovAlpha 1 ∧
      ∀ k, 2 ≤ k → c k * c (k - 1) / d k =
        (1 + 1 / hermiteNesterovAlpha k) * (hermiteNesterovAlpha (k - 1) + 1) := by
  let c : ℕ → ℝ := fun _ ↦ 2
  let d : ℕ → ℝ := fun k ↦ 2 * (k : ℝ)
  have hc : ∀ m, c m ≠ 0 := fun _ ↦ by norm_num [c]
  have hd : ∀ k, 1 ≤ k → d k ≠ 0 := fun k hk ↦ by
    dsimp [d]; exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨_, _, hcda1, hcda, _⟩ :=
    exists_nesterovAlpha_of_genOrthogonalPoly hc hd eval_one_genOrthogonalPoly_hermite_ne_zero
  have hfun : hermiteNesterovAlpha = fun k ↦
      d k * (genOrthogonalPoly c d (k - 1)).eval 1 / (genOrthogonalPoly c d (k + 1)).eval 1 :=
    funext fun k ↦ hermiteNesterovAlpha_eq_div_eval_one k
  dsimp only; rw [hfun]; exact ⟨hcda1, hcda⟩

/-- Residual polynomial representation for `hermiteNesterovAlpha` in terms of the physicists'
Hermite polynomials $H_k$: for all $k \in \mathbb{N}$ and $\lambda \le 1$,
$r_k(\lambda) = (1 - \lambda)^{k / 2} \frac{H_k(\sqrt{1 - \lambda})}{H_k(1)}$. -/
theorem eval_nesterovResidualPoly_hermite (k : ℕ) {lam : ℝ} (hlam : lam ≤ 1) :
    (nesterovResidualPoly hermiteNesterovAlpha k).eval lam =
      (1 - lam) ^ ((k : ℝ) / 2) *
        ((genOrthogonalPoly (fun _ ↦ 2) (fun m ↦ 2 * (m : ℝ)) k).eval (Real.sqrt (1 - lam)) /
          (genOrthogonalPoly (fun _ ↦ 2) (fun m ↦ 2 * (m : ℝ)) k).eval 1) :=
  eval_eq_genOrthogonalPoly_of_alpha_eq eval_one_genOrthogonalPoly_hermite_ne_zero
    (fun m _ ↦ hermiteNesterovAlpha_eq_div_eval_one m) k hlam

end GeneralRepresentation


end Papers.arxiv_2101_08168

end
