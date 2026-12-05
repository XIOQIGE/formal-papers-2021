module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Bentbib, A. El Hachimi, K. Jbilou, A.
   Ratnani, "On the tensor nuclear norm and the total variation regularization for image and
   video completion", arXiv:2102.10393, https://arxiv.org/abs/2102.10393. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_2102_10393.«SaddlePoint»
public import «Papers».arxiv_2102_10393.«TSVT»

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Algorithm 6 and Global ADMM Convergence Analysis (Theorem 5)

Formalization of Section 3 (Algorithm 6, `\label{alg:6}`) and Section 4 (Theorem 5,
`Tensor-completion.tex:756–841`) of Bentbib, El Hachimi, Jbilou, and Ratnani (`arXiv:2102.10393v1`),
proving dual boundedness, primal residual convergence, and objective convergence via the full ADMM
Lyapunov energy, together with a `2 × 2 × 2` intended-domain witness and a counterexample to the
unconstrained `A`-update in literal Algorithm 6.

## Main declarations

- `IsTnnTv1AdmmTraj`, `tnnTv1_admm_convergence` (Theorem 5).
- `tnnTv1_nontrivial_domain_witness`, `alg6_unconstrained_A_update_counterexample`.

## Source correspondence

Anchored to `Tensor-completion.tex` (Sections 3 and 4):
- Algorithm 6 (`\label{alg:6}`), Theorem 5 (`Tensor-completion.tex:756–841`): `IsTnnTv1AdmmTraj`,
  `tnnTv1_admm_convergence`, `tnnTv1_nontrivial_domain_witness`.
- Unconstrained `A`-update counterexample (`Tensor-completion.tex:524–559, 606–619, 756–763`):
  `alg6_unconstrained_A_update_counterexample`.

## Formalization Notes

- **Constrained `A`-update repair (`Tensor-completion.tex:524–559, 606–619, 756–763`,
  `arXiv:2102.10393v1`)**: Literal Algorithm 6 (`\label{alg:6}`) updates `A^k` via unconstrained
  `\eqref{eq A1}` (`solveASubproblem1`) without enforcing `P_Ω(A^k) = P_Ω(M)`, which fails
  Theorem 5 (`alg6_unconstrained_A_update_counterexample`). `IsTnnTv1AdmmTraj` enforces the
  repaired constrained `A`-subproblem `sampleProj Ω (A k) = sampleProj Ω M`.
- **Lyapunov energy (`Tensor-completion.tex:778–818`, `arXiv:2102.10393v1`)**: The proof sketch
  omits `β₁² β₂ ‖Z^k - Z^*‖_F^2 + β₁ β₂² ‖W^k - W^*‖_F^2`; `tnnTv1_admm_convergence` includes them.
-/

@[expose] public section

namespace Papers.arxiv_2102_10393

open Filter Topology

/-! ### 3. Algorithm 6 and Theorem 5: Global Convergence Analysis (`\label{alg:6}`, Section 4)
-/

section Theorem5

variable {n₁ n₂ n₃ : ℕ}

private lemma tensorInner_zero_left (Y : Tensor3 n₁ n₂ n₃ ℝ) : tensorInner 0 Y = 0 := by
  simp
private lemma tensorInner_zero_right (X : Tensor3 n₁ n₂ n₃ ℝ) : tensorInner X 0 = 0 := by
  simp
private lemma tensorInner_neg_left (X Y : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner (-X) Y = -tensorInner X Y := by simp [tensorInner_apply, Finset.sum_neg_distrib]
private lemma tensorInner_neg_right (X Y : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner X (-Y) = -tensorInner X Y := by simp [tensorInner_apply, Finset.sum_neg_distrib]
private lemma tensorFrobNorm_zero : tensorFrobNorm (0 : Tensor3 n₁ n₂ n₃ ℝ) = 0 :=
  (tensorFrobNorm_eq_zero_iff _).mpr rfl
private lemma tensorFrobNorm_neg (X : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorFrobNorm (-X) = tensorFrobNorm X := by simp [tensorFrobNorm]
private lemma tensorFrobNorm_sub_comm (X Y : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorFrobNorm (X - Y) = tensorFrobNorm (Y - X) := by
  rw [show X - Y = -(Y - X) by abel, tensorFrobNorm_neg]

private lemma tensorFrobNorm_cauchy_schwarz (U W : Tensor3 n₁ n₂ n₃ ℝ) :
    |tensorInner U W| ≤ tensorFrobNorm U * tensorFrobNorm W := by
  have hhalf (X Y : Tensor3 n₁ n₂ n₃ ℝ) :
      tensorInner X Y ≤ tensorFrobNorm X * tensorFrobNorm Y := by
    let a : ℝ := tensorFrobNorm X
    let b : ℝ := tensorFrobNorm Y
    have ha : 0 ≤ a := tensorFrobNorm_nonneg X
    have hb : 0 ≤ b := tensorFrobNorm_nonneg Y
    by_cases ha0 : a = 0
    · have hX0 : X = 0 := (tensorFrobNorm_eq_zero_iff X).mp ha0
      simp [hX0, tensorFrobNorm_zero]
    · by_cases hb0 : b = 0
      · have hY0 : Y = 0 := (tensorFrobNorm_eq_zero_iff Y).mp hb0
        simp [hY0, tensorFrobNorm_zero]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hsq : 0 ≤ tensorFrobNorm (b • X - a • Y) ^ 2 := sq_nonneg _
        have hexp : tensorFrobNorm (b • X - a • Y) ^ 2 =
            2 * a * b * (a * b - tensorInner X Y) := by
          rw [tensorFrobNorm_sub_sq, tensorInner_smul_left, tensorInner_smul_right]
          have hbx : tensorFrobNorm (b • X) ^ 2 = b ^ 2 * a ^ 2 := by
            rw [tensorFrobNorm_sq_eq_tensorInner, tensorInner_smul_left, tensorInner_smul_right,
              ← tensorFrobNorm_sq_eq_tensorInner]
            dsimp only [a]; ring
          have hay : tensorFrobNorm (a • Y) ^ 2 = a ^ 2 * b ^ 2 := by
            rw [tensorFrobNorm_sq_eq_tensorInner, tensorInner_smul_left, tensorInner_smul_right,
              ← tensorFrobNorm_sq_eq_tensorInner]
            dsimp only [b]; ring
          rw [hbx, hay]; ring
        rw [hexp] at hsq
        have hdiv : 0 ≤ a * b - tensorInner X Y :=
          nonneg_of_mul_nonneg_right hsq (by positivity)
        linarith
  rw [abs_le]
  refine ⟨?_, hhalf U W⟩
  have hneg := hhalf (-U) W
  rw [tensorInner_neg_left, tensorFrobNorm_neg] at hneg
  linarith

private lemma tensorFrobNorm_triangle (U W : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorFrobNorm (U + W) ≤ tensorFrobNorm U + tensorFrobNorm W := by
  have hsq : tensorFrobNorm (U + W) ^ 2 ≤ (tensorFrobNorm U + tensorFrobNorm W) ^ 2 := by
    have hp := tensorFrobNorm_sub_sq U (-W)
    rw [sub_neg_eq_add, tensorFrobNorm_neg, tensorInner_neg_right] at hp
    have hle : tensorInner U W ≤ tensorFrobNorm U * tensorFrobNorm W :=
      le_trans (le_abs_self _) (tensorFrobNorm_cauchy_schwarz U W)
    nlinarith
  nlinarith [tensorFrobNorm_nonneg (U + W), tensorFrobNorm_nonneg U, tensorFrobNorm_nonneg W]

private lemma tensorFrobNorm_sub_triangle (U W : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorFrobNorm (U - W) ≤ tensorFrobNorm U + tensorFrobNorm W := by
  rw [sub_eq_add_neg, ← tensorFrobNorm_neg W]
  exact tensorFrobNorm_triangle U (-W)

private lemma convexOn_tvSplitObj {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ (Set.univ : Set (Tensor3 n₁ n₂ n₃ ℝ × Tensor3 n₁ n₂ n₃ ℝ))
      (fun p ↦ tvSplitObj lam p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [tvSplitObj, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hlin_rhs :
      a * (lam * ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
        Real.sqrt (p.1 k i j ^ 2 + p.2 k i j ^ 2)) +
      b * (lam * ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
        Real.sqrt (q.1 k i j ^ 2 + q.2 k i j ^ 2)) =
      lam * ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
        (a * Real.sqrt (p.1 k i j ^ 2 + p.2 k i j ^ 2) +
          b * Real.sqrt (q.1 k i j ^ 2 + q.2 k i j ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n₃)) = Finset.univ) fun k _ ↦
      Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n₁)) = Finset.univ) fun i _ ↦
        Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n₂)) = Finset.univ) fun j _ ↦ by ring
  rw [hlin_rhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun (k : Fin n₃) _ ↦
    Finset.sum_le_sum fun (i : Fin n₁) _ ↦ Finset.sum_le_sum fun (j : Fin n₂) _ ↦ ?_) hlam
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1 k i j, p.2 k i j]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![q.1 k i j, q.2 k i j]
  have hu : ‖u‖ = Real.sqrt (p.1 k i j ^ 2 + p.2 k i j ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [u, Fin.sum_univ_two]
  have hv : ‖v‖ = Real.sqrt (q.1 k i j ^ 2 + q.2 k i j ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [v, Fin.sum_univ_two]
  have huv : ‖a • u + b • v‖ = Real.sqrt ((a * p.1 k i j + b * q.1 k i j) ^ 2 +
      (a * p.2 k i j + b * q.2 k i j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [u, v, Fin.sum_univ_two]
  rw [← huv, ← hu, ← hv]
  calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
    _ = a * ‖u‖ + b * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Trajectory predicate for **Algorithm 6 (`\label{alg:6}`)** solving TNN-TV$_1$ (`\eqref{eq 3.7}`–
`\eqref{eq 3.9}`) with `β₁, β₂ > 0` and the repaired constrained `A`-subproblem
(`sampleProj Ω (A k) = sampleProj Ω M`; literal unconstrained `\eqref{eq A1}` fails Theorem 5 by
`alg6_unconstrained_A_update_counterexample`, `Tensor-completion.tex:524–559, 606–619, 756–763`,
`arXiv:2102.10393v1`): (1) `A k` minimizes `augLagrangian1` over `{A' | sampleProj Ω A' =
sampleProj Ω M}`, (2) `Z (k + 1) = tsvt β₁⁻¹ (A k + β₁⁻¹ • Q k)` (`\eqref{eq 3.11}`),
(3) `(W₁ (k + 1), W₂ (k + 1)) = wShrinkUpdate lam β₂ (D_1^1 A k + β₂⁻¹ • B₁ k) (D_1^2 A k +
β₂⁻¹ • B₂ k)` (`\eqref{eq 3.12}`), (4) `Q (k + 1) = Q k + β₁ • (A k - Z (k + 1))`
(`\eqref{eq 3.8}`), and (5) `B₁, B₂` dual updates (`\eqref{eq 3.9}`). -/
noncomputable def IsTnnTv1AdmmTraj [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)) (M : Tensor3 n₁ n₂ n₃ ℝ)
    (lam β₁ β₂ : ℝ)
    (A Z W₁ W₂ Q B₁ B₂ : ℕ → Tensor3 n₁ n₂ n₃ ℝ) : Prop :=
  ∀ k : ℕ,
    sampleProj Ω (A k) = sampleProj Ω M ∧
      (∀ A' : Tensor3 n₁ n₂ n₃ ℝ, sampleProj Ω A' = sampleProj Ω M →
        augLagrangian1 lam β₁ β₂ (A k) (Z k) (W₁ k) (W₂ k) (Q k) (B₁ k) (B₂ k) ≤
          augLagrangian1 lam β₁ β₂ A' (Z k) (W₁ k) (W₂ k) (Q k) (B₁ k) (B₂ k)) ∧
      Z (k + 1) = tsvt β₁⁻¹ (A k + β₁⁻¹ • Q k) ∧
      (W₁ (k + 1), W₂ (k + 1)) =
        wShrinkUpdate lam β₂ (tensorD1_1 (A k) + β₂⁻¹ • B₁ k)
          (tensorD1_2 (A k) + β₂⁻¹ • B₂ k) ∧
      Q (k + 1) = Q k + β₁ • (A k - Z (k + 1)) ∧
      B₁ (k + 1) = B₁ k + β₂ • (tensorD1_1 (A k) - W₁ (k + 1)) ∧
      B₂ (k + 1) = B₂ k + β₂ • (tensorD1_2 (A k) - W₂ (k + 1))

/-- First-order variational inequality for a convex proximal minimizer `xStar` of
`x ↦ φ x + (ρ / 2) * tensorFrobNorm (x - s) ^ 2` (`ρ > 0`). -/
private lemma proximal_convex_variational_le {φ : Tensor3 n₁ n₂ n₃ ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {ρ : ℝ} (hρ : 0 < ρ)
    (s xStar y : Tensor3 n₁ n₂ n₃ ℝ)
    (hmin : ∀ x : Tensor3 n₁ n₂ n₃ ℝ,
      φ xStar + (ρ / 2) * tensorFrobNorm (xStar - s) ^ 2 ≤
        φ x + (ρ / 2) * tensorFrobNorm (x - s) ^ 2) :
    φ xStar - φ y ≤ ρ * tensorInner (xStar - s) (y - xStar) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let d : Tensor3 n₁ n₂ n₃ ℝ := y - xStar
  let M : ℝ := (ρ / 2) * tensorFrobNorm d ^ 2 + 1
  have hM : 0 < M := by positivity
  let t : ℝ := min (1 / 2) (ε / M)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hM)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let xt : Tensor3 n₁ n₂ n₃ ℝ := (1 - t) • xStar + t • y
  have hxt_eq : xt - s = (xStar - s) + t • d := by
    ext k i j
    simp only [xt, d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hconv := hφ.2 (x := xStar) (y := y) trivial trivial
    (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
  rw [smul_eq_mul, smul_eq_mul] at hconv
  have hq := hmin xt
  have hsq : tensorFrobNorm ((xStar - s) + t • d) ^ 2 =
      tensorFrobNorm (xStar - s) ^ 2 + 2 * t * tensorInner (xStar - s) d +
        t ^ 2 * tensorFrobNorm d ^ 2 := by
    have hp := tensorFrobNorm_sub_sq (xStar - s) (-(t • d))
    rw [sub_neg_eq_add, tensorFrobNorm_neg, tensorInner_neg_right, tensorInner_smul_right] at hp
    have hn : tensorFrobNorm (t • d) ^ 2 = t ^ 2 * tensorFrobNorm d ^ 2 := by
      rw [tensorFrobNorm_sq_eq_tensorInner, tensorInner_smul_left, tensorInner_smul_right,
        ← tensorFrobNorm_sq_eq_tensorInner]; ring
    linarith
  rw [hxt_eq, hsq] at hq
  have hmul_t : t * (φ xStar - φ y - ρ * tensorInner (xStar - s) d) ≤
      t * (t * ((ρ / 2) * tensorFrobNorm d ^ 2)) := by
    nlinarith
  have hdiv := le_of_mul_le_mul_left hmul_t ht_pos
  have htM : t * ((ρ / 2) * tensorFrobNorm d ^ 2) ≤ ε := by
    have h1 : (ρ / 2) * tensorFrobNorm d ^ 2 ≤ M := by dsimp only [M]; linarith
    calc t * ((ρ / 2) * tensorFrobNorm d ^ 2)
        ≤ (ε / M) * M := mul_le_mul (min_le_right _ _) h1 (by positivity) (by positivity)
      _ = ε := div_mul_cancel₀ ε hM.ne'
  linarith

/-- Pairwise version of `proximal_convex_variational_le` for `(W₁, W₂)` under `tvSplitObj lam`. -/
private lemma proximal_pair_variational_le {lam : ℝ} (hlam : 0 ≤ lam)
    {ρ : ℝ} (hρ : 0 < ρ)
    (s₁ s₂ w₁Star w₂Star y₁ y₂ : Tensor3 n₁ n₂ n₃ ℝ)
    (hmin : ∀ x₁ x₂ : Tensor3 n₁ n₂ n₃ ℝ,
      tvSplitObj lam w₁Star w₂Star +
        (ρ / 2) * (tensorFrobNorm (w₁Star - s₁) ^ 2 + tensorFrobNorm (w₂Star - s₂) ^ 2) ≤
      tvSplitObj lam x₁ x₂ +
        (ρ / 2) * (tensorFrobNorm (x₁ - s₁) ^ 2 + tensorFrobNorm (x₂ - s₂) ^ 2)) :
    tvSplitObj lam w₁Star w₂Star - tvSplitObj lam y₁ y₂ ≤
      ρ * (tensorInner (w₁Star - s₁) (y₁ - w₁Star) +
        tensorInner (w₂Star - s₂) (y₂ - w₂Star)) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let d₁ : Tensor3 n₁ n₂ n₃ ℝ := y₁ - w₁Star
  let d₂ : Tensor3 n₁ n₂ n₃ ℝ := y₂ - w₂Star
  let M : ℝ := (ρ / 2) * (tensorFrobNorm d₁ ^ 2 + tensorFrobNorm d₂ ^ 2) + 1
  have hM : 0 < M := by positivity
  let t : ℝ := min (1 / 2) (ε / M)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hM)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let x₁t : Tensor3 n₁ n₂ n₃ ℝ := (1 - t) • w₁Star + t • y₁
  let x₂t : Tensor3 n₁ n₂ n₃ ℝ := (1 - t) • w₂Star + t • y₂
  have hxt1 : x₁t - s₁ = (w₁Star - s₁) + t • d₁ := by
    ext k i j
    simp only [x₁t, d₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hxt2 : x₂t - s₂ = (w₂Star - s₂) + t • d₂ := by
    ext k i j
    simp only [x₂t, d₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hconv := (convexOn_tvSplitObj (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hlam).2
    (x := (w₁Star, w₂Star)) (y := (y₁, y₂)) trivial trivial
    (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hconv
  have hq := hmin x₁t x₂t
  have hsq (u v : Tensor3 n₁ n₂ n₃ ℝ) :
      tensorFrobNorm (u + t • v) ^ 2 =
        tensorFrobNorm u ^ 2 + 2 * t * tensorInner u v + t ^ 2 * tensorFrobNorm v ^ 2 := by
    have hp := tensorFrobNorm_sub_sq u (-(t • v))
    rw [sub_neg_eq_add, tensorFrobNorm_neg, tensorInner_neg_right, tensorInner_smul_right] at hp
    have hn : tensorFrobNorm (t • v) ^ 2 = t ^ 2 * tensorFrobNorm v ^ 2 := by
      rw [tensorFrobNorm_sq_eq_tensorInner, tensorInner_smul_left, tensorInner_smul_right,
        ← tensorFrobNorm_sq_eq_tensorInner]; ring
    linarith
  rw [hxt1, hxt2, hsq (w₁Star - s₁) d₁, hsq (w₂Star - s₂) d₂] at hq
  have hmul_t : t * (tvSplitObj lam w₁Star w₂Star - tvSplitObj lam y₁ y₂ -
      ρ * (tensorInner (w₁Star - s₁) d₁ + tensorInner (w₂Star - s₂) d₂)) ≤
      t * (t * ((ρ / 2) * (tensorFrobNorm d₁ ^ 2 + tensorFrobNorm d₂ ^ 2))) := by
    nlinarith
  have hdiv := le_of_mul_le_mul_left hmul_t ht_pos
  have htM : t * ((ρ / 2) * (tensorFrobNorm d₁ ^ 2 + tensorFrobNorm d₂ ^ 2)) ≤ ε := by
    have h1 : (ρ / 2) * (tensorFrobNorm d₁ ^ 2 + tensorFrobNorm d₂ ^ 2) ≤ M := by
      dsimp only [M]; linarith
    calc t * ((ρ / 2) * (tensorFrobNorm d₁ ^ 2 + tensorFrobNorm d₂ ^ 2))
        ≤ (ε / M) * M := mul_le_mul (min_le_right _ _) h1 (by positivity) (by positivity)
      _ = ε := div_mul_cancel₀ ε hM.ne'
  linarith

/-- Complete ADMM Lyapunov energy (Section 4, `Tensor-completion.tex:778–818`, including the primal
regularization terms `β₁² β₂ ‖Z^k - Z^*‖_F^2 + β₁ β₂² ‖W^k - W^*‖_F^2`). -/
private noncomputable def admmLyapunovEnergy1
    (β₁ β₂ : ℝ) (ZStar W₁Star W₂Star QStar B₁Star B₂Star : Tensor3 n₁ n₂ n₃ ℝ)
    (Z W₁ W₂ Q B₁ B₂ : ℕ → Tensor3 n₁ n₂ n₃ ℝ) (k : ℕ) : ℝ :=
  β₂ * tensorFrobNorm (Q k - QStar) ^ 2 +
    β₁ * (tensorFrobNorm (B₁ k - B₁Star) ^ 2 + tensorFrobNorm (B₂ k - B₂Star) ^ 2) +
    β₁ ^ 2 * β₂ * tensorFrobNorm (Z k - ZStar) ^ 2 +
    β₁ * β₂ ^ 2 * (tensorFrobNorm (W₁ k - W₁Star) ^ 2 + tensorFrobNorm (W₂ k - W₂Star) ^ 2)

/-- One-step primal-dual dissipation sum along an Algorithm 6 trajectory. -/
private noncomputable def admmStepDissipation1 [NeZero n₁] [NeZero n₂]
    (β₁ β₂ : ℝ) (A Z W₁ W₂ : ℕ → Tensor3 n₁ n₂ n₃ ℝ) (k : ℕ) : ℝ :=
  β₁ ^ 2 * β₂ * (tensorFrobNorm (A k - Z (k + 1)) ^ 2 + tensorFrobNorm (Z (k + 1) - Z k) ^ 2) +
    β₁ * β₂ ^ 2 * (tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1)) ^ 2 +
      tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1)) ^ 2 +
      tensorFrobNorm (W₁ (k + 1) - W₁ k) ^ 2 +
      tensorFrobNorm (W₂ (k + 1) - W₂ k) ^ 2)

/-- Step-level variational inequalities, saddle-point lower bound, and Lyapunov descent
`admmStepDissipation1 (k + 1) ≤ admmLyapunovEnergy1 (k + 1) - admmLyapunovEnergy1 (k + 2)`. -/
private lemma tnnTv1_lyapunov_descent [NeZero n₁] [NeZero n₂] [NeZero n₃]
    {Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)} {M : Tensor3 n₁ n₂ n₃ ℝ}
    {lam β₁ β₂ : ℝ} (hlam : 0 ≤ lam) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star : Tensor3 n₁ n₂ n₃ ℝ}
    (hsad : IsTnnTv1SaddlePoint Ω M lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star)
    {A Z W₁ W₂ Q B₁ B₂ : ℕ → Tensor3 n₁ n₂ n₃ ℝ}
    (htraj : IsTnnTv1AdmmTraj Ω M lam β₁ β₂ A Z W₁ W₂ Q B₁ B₂) :
    (∀ k : ℕ,
      tensorNuclearNorm ZStar + tvSplitObj lam W₁Star W₂Star ≤
        tensorNuclearNorm (Z (k + 1)) + tvSplitObj lam (W₁ (k + 1)) (W₂ (k + 1)) +
          tensorInner (A k - Z (k + 1)) QStar +
          tensorInner (tensorD1_1 (A k) - W₁ (k + 1)) B₁Star +
          tensorInner (tensorD1_2 (A k) - W₂ (k + 1)) B₂Star) ∧
    (∀ (k : ℕ) (Y : Tensor3 n₁ n₂ n₃ ℝ),
      tensorNuclearNorm (Z (k + 1)) - tensorNuclearNorm Y ≤
        tensorInner (Q k + β₁ • (A k - Z (k + 1))) (Z (k + 1) - Y)) ∧
    (∀ (k : ℕ) (Y₁ Y₂ : Tensor3 n₁ n₂ n₃ ℝ),
      tvSplitObj lam (W₁ (k + 1)) (W₂ (k + 1)) - tvSplitObj lam Y₁ Y₂ ≤
        tensorInner (B₁ k + β₂ • (tensorD1_1 (A k) - W₁ (k + 1))) (W₁ (k + 1) - Y₁) +
          tensorInner (B₂ k + β₂ • (tensorD1_2 (A k) - W₂ (k + 1))) (W₂ (k + 1) - Y₂)) ∧
    (∀ k : ℕ,
      0 ≤ tensorInner (Q k + β₁ • (A k - Z k)) (AStar - A k) +
        tensorInner (B₁ k + β₂ • (tensorD1_1 (A k) - W₁ k)) (tensorD1_1 (AStar - A k)) +
        tensorInner (B₂ k + β₂ • (tensorD1_2 (A k) - W₂ k)) (tensorD1_2 (AStar - A k))) ∧
    (∀ k : ℕ,
      admmStepDissipation1 β₁ β₂ A Z W₁ W₂ (k + 1) ≤
        admmLyapunovEnergy1 β₁ β₂ ZStar W₁Star W₂Star QStar B₁Star B₂Star Z W₁ W₂ Q B₁ B₂ (k + 1) -
          admmLyapunovEnergy1 β₁ β₂ ZStar W₁Star W₂Star QStar B₁Star B₂Star
            Z W₁ W₂ Q B₁ B₂ (k + 2)) := by
  obtain ⟨_, hAZ_eq, hDW1_eq, hDW2_eq⟩ := hsad.primal_feasible
  have hvi_A (k : ℕ) :
      0 ≤ tensorInner (Q k + β₁ • (A k - Z k)) (AStar - A k) +
        tensorInner (B₁ k + β₂ • (tensorD1_1 (A k) - W₁ k)) (tensorD1_1 (AStar - A k)) +
        tensorInner (B₂ k + β₂ • (tensorD1_2 (A k) - W₂ k)) (tensorD1_2 (AStar - A k)) := by
    have hminA := (htraj k).2.1 AStar hsad.1
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let d : Tensor3 n₁ n₂ n₃ ℝ := AStar - A k
    let M₀ : ℝ := (β₁ / 2) * tensorFrobNorm d ^ 2 +
      (β₂ / 2) * (tensorFrobNorm (tensorD1_1 d) ^ 2 + tensorFrobNorm (tensorD1_2 d) ^ 2) + 1
    have hM₀ : 0 < M₀ := by positivity
    let t : ℝ := min (1 / 2) (ε / M₀)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hM₀)
    let At : Tensor3 n₁ n₂ n₃ ℝ := A k + t • d
    have hAt_feas : sampleProj Ω At = sampleProj Ω M := by
      ext r i j
      have h1 := congrFun (congrFun (congrFun (htraj k).1 r) i) j
      have h2 := congrFun (congrFun (congrFun hsad.1 r) i) j
      simp only [sampleProj, At, d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
      split_ifs with hmem
      · simp only [hmem, ↓reduceIte] at h1 h2; rw [h1, h2]; ring
      · rfl
    have hle := (htraj k).2.1 At hAt_feas
    have hd1 : tensorD1_1 At = tensorD1_1 (A k) + t • tensorD1_1 d := by
      ext r i j; simp [At, tensorD1_1, Matrix.add_mul, Matrix.smul_mul]
    have hd2 : tensorD1_2 At = tensorD1_2 (A k) + t • tensorD1_2 d := by
      ext r i j; simp [At, tensorD1_2, Matrix.mul_add, Matrix.mul_smul]
    have hsq (u v : Tensor3 n₁ n₂ n₃ ℝ) :
        tensorFrobNorm (u + t • v) ^ 2 =
          tensorFrobNorm u ^ 2 + 2 * t * tensorInner u v + t ^ 2 * tensorFrobNorm v ^ 2 := by
      have hp := tensorFrobNorm_sub_sq u (-(t • v))
      rw [sub_neg_eq_add, tensorFrobNorm_neg, tensorInner_neg_right, tensorInner_smul_right] at hp
      have hn : tensorFrobNorm (t • v) ^ 2 = t ^ 2 * tensorFrobNorm v ^ 2 := by
        rw [tensorFrobNorm_sq_eq_tensorInner, tensorInner_smul_left, tensorInner_smul_right,
          ← tensorFrobNorm_sq_eq_tensorInner]; ring
      linarith
    simp only [augLagrangian1, lagrangian1, hd1, hd2,
      show At - Z k = (A k - Z k) + t • d by ext; simp [At]; ring,
      show tensorD1_1 (A k) + t • tensorD1_1 d - W₁ k =
        (tensorD1_1 (A k) - W₁ k) + t • tensorD1_1 d by ext; simp; ring,
      show tensorD1_2 (A k) + t • tensorD1_2 d - W₂ k =
        (tensorD1_2 (A k) - W₂ k) + t • tensorD1_2 d by ext; simp; ring,
      tensorInner_add_left, tensorInner_smul_left, hsq] at hle
    have hlin0 : t * tensorInner (Q k + β₁ • (A k - Z k)) d =
        t * tensorInner d (Q k) + β₁ * (t * tensorInner (A k - Z k) d) := by
      rw [tensorInner_comm d (Q k), tensorInner_add_left, tensorInner_smul_left]; ring
    have hlin1 : t * tensorInner (B₁ k + β₂ • (tensorD1_1 (A k) - W₁ k)) (tensorD1_1 d) =
        t * tensorInner (tensorD1_1 d) (B₁ k) +
          β₂ * (t * tensorInner (tensorD1_1 (A k) - W₁ k) (tensorD1_1 d)) := by
      rw [tensorInner_comm (tensorD1_1 d) (B₁ k), tensorInner_add_left, tensorInner_smul_left]; ring
    have hlin2 : t * tensorInner (B₂ k + β₂ • (tensorD1_2 (A k) - W₂ k)) (tensorD1_2 d) =
        t * tensorInner (tensorD1_2 d) (B₂ k) +
          β₂ * (t * tensorInner (tensorD1_2 (A k) - W₂ k) (tensorD1_2 d)) := by
      rw [tensorInner_comm (tensorD1_2 d) (B₂ k), tensorInner_add_left, tensorInner_smul_left]; ring
    have hmul_t : t * (-(tensorInner (Q k + β₁ • (A k - Z k)) d +
        tensorInner (B₁ k + β₂ • (tensorD1_1 (A k) - W₁ k)) (tensorD1_1 d) +
        tensorInner (B₂ k + β₂ • (tensorD1_2 (A k) - W₂ k)) (tensorD1_2 d))) ≤
        t * (t * ((β₁ / 2) * tensorFrobNorm d ^ 2 +
          (β₂ / 2) * (tensorFrobNorm (tensorD1_1 d) ^ 2 + tensorFrobNorm (tensorD1_2 d) ^ 2))) := by
      linarith
    have hdiv := le_of_mul_le_mul_left hmul_t ht_pos
    have htM : t * ((β₁ / 2) * tensorFrobNorm d ^ 2 +
        (β₂ / 2) * (tensorFrobNorm (tensorD1_1 d) ^ 2 +
          tensorFrobNorm (tensorD1_2 d) ^ 2)) ≤ ε := by
      have h1 : (β₁ / 2) * tensorFrobNorm d ^ 2 +
          (β₂ / 2) * (tensorFrobNorm (tensorD1_1 d) ^ 2 +
            tensorFrobNorm (tensorD1_2 d) ^ 2) ≤ M₀ := by
        dsimp only [M₀]; linarith
      calc t * ((β₁ / 2) * tensorFrobNorm d ^ 2 +
            (β₂ / 2) * (tensorFrobNorm (tensorD1_1 d) ^ 2 + tensorFrobNorm (tensorD1_2 d) ^ 2))
          ≤ (ε / M₀) * M₀ := mul_le_mul (min_le_right _ _) h1 (by positivity) (by positivity)
        _ = ε := div_mul_cancel₀ ε hM₀.ne'
    linarith
  have hvi_Z (k : ℕ) (Y : Tensor3 n₁ n₂ n₃ ℝ) :
      tensorNuclearNorm (Z (k + 1)) - tensorNuclearNorm Y ≤
        tensorInner (Q k + β₁ • (A k - Z (k + 1))) (Z (k + 1) - Y) := by
    have hZeq := (htraj k).2.2.1
    have hminZ (X : Tensor3 n₁ n₂ n₃ ℝ) :
        tensorNuclearNorm (Z (k + 1)) +
          (β₁ / 2) * tensorFrobNorm (Z (k + 1) - (A k + β₁⁻¹ • Q k)) ^ 2 ≤
        tensorNuclearNorm X +
          (β₁ / 2) * tensorFrobNorm (X - (A k + β₁⁻¹ • Q k)) ^ 2 := by
      rw [hZeq]
      have htsvt := (tsvt_proximal_unique_min (inv_pos.mpr hβ₁) (A k + β₁⁻¹ • Q k) X).1
      have hmul := mul_le_mul_of_nonneg_left htsvt hβ₁.le
      rw [tensorFrobNorm_sub_comm (A k + β₁⁻¹ • Q k),
        tensorFrobNorm_sub_comm (A k + β₁⁻¹ • Q k) X] at hmul
      have hmul1 : β₁ * β₁⁻¹ = 1 := mul_inv_cancel₀ hβ₁.ne'
      linarith [show β₁ * (β₁⁻¹ * tensorNuclearNorm (tsvt β₁⁻¹ (A k + β₁⁻¹ • Q k)) +
          1 / 2 * tensorFrobNorm (tsvt β₁⁻¹ (A k + β₁⁻¹ • Q k) - (A k + β₁⁻¹ • Q k)) ^ 2) =
        tensorNuclearNorm (tsvt β₁⁻¹ (A k + β₁⁻¹ • Q k)) +
          β₁ / 2 * tensorFrobNorm (tsvt β₁⁻¹ (A k + β₁⁻¹ • Q k) - (A k + β₁⁻¹ • Q k)) ^ 2 by
        calc _ = (β₁ * β₁⁻¹) * tensorNuclearNorm (tsvt β₁⁻¹ (A k + β₁⁻¹ • Q k)) +
              β₁ / 2 * tensorFrobNorm (tsvt β₁⁻¹ (A k + β₁⁻¹ • Q k) - (A k + β₁⁻¹ • Q k)) ^ 2 := by
                ring
          _ = _ := by rw [hmul1, one_mul],
        show β₁ * (β₁⁻¹ * tensorNuclearNorm X +
          1 / 2 * tensorFrobNorm (X - (A k + β₁⁻¹ • Q k)) ^ 2) =
        tensorNuclearNorm X + β₁ / 2 * tensorFrobNorm (X - (A k + β₁⁻¹ • Q k)) ^ 2 by
        calc _ = (β₁ * β₁⁻¹) * tensorNuclearNorm X +
              β₁ / 2 * tensorFrobNorm (X - (A k + β₁⁻¹ • Q k)) ^ 2 := by ring
          _ = _ := by rw [hmul1, one_mul]]
    have hvi := proximal_convex_variational_le convexOn_tensorNuclearNorm hβ₁
      (A k + β₁⁻¹ • Q k) (Z (k + 1)) Y hminZ
    have hgrad : β₁ • (Z (k + 1) - (A k + β₁⁻¹ • Q k)) =
        -(Q k + β₁ • (A k - Z (k + 1))) := by
      ext r i j
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
      field_simp [hβ₁.ne']; ring
    have hflip : tensorInner (Q k + β₁ • (A k - Z (k + 1))) (Y - Z (k + 1)) =
        -tensorInner (Q k + β₁ • (A k - Z (k + 1))) (Z (k + 1) - Y) := by
      rw [← tensorInner_neg_right]; congr 1; ext; simp
    rw [← tensorInner_smul_left, hgrad, tensorInner_neg_left, hflip] at hvi
    linarith
  have hvi_W (k : ℕ) (Y₁ Y₂ : Tensor3 n₁ n₂ n₃ ℝ) :
      tvSplitObj lam (W₁ (k + 1)) (W₂ (k + 1)) - tvSplitObj lam Y₁ Y₂ ≤
        tensorInner (B₁ k + β₂ • (tensorD1_1 (A k) - W₁ (k + 1))) (W₁ (k + 1) - Y₁) +
          tensorInner (B₂ k + β₂ • (tensorD1_2 (A k) - W₂ (k + 1))) (W₂ (k + 1) - Y₂) := by
    have hWeq := (htraj k).2.2.2.1
    have hminW (X₁ X₂ : Tensor3 n₁ n₂ n₃ ℝ) :
        tvSplitObj lam (W₁ (k + 1)) (W₂ (k + 1)) +
          (β₂ / 2) * (tensorFrobNorm (W₁ (k + 1) - (tensorD1_1 (A k) + β₂⁻¹ • B₁ k)) ^ 2 +
            tensorFrobNorm (W₂ (k + 1) - (tensorD1_2 (A k) + β₂⁻¹ • B₂ k)) ^ 2) ≤
        tvSplitObj lam X₁ X₂ +
          (β₂ / 2) * (tensorFrobNorm (X₁ - (tensorD1_1 (A k) + β₂⁻¹ • B₁ k)) ^ 2 +
            tensorFrobNorm (X₂ - (tensorD1_2 (A k) + β₂⁻¹ • B₂ k)) ^ 2) := by
      have hw1 : W₁ (k + 1) = (wShrinkUpdate lam β₂
          (tensorD1_1 (A k) + β₂⁻¹ • B₁ k) (tensorD1_2 (A k) + β₂⁻¹ • B₂ k)).1 :=
        congrArg Prod.fst hWeq
      have hw2 : W₂ (k + 1) = (wShrinkUpdate lam β₂
          (tensorD1_1 (A k) + β₂⁻¹ • B₁ k) (tensorD1_2 (A k) + β₂⁻¹ • B₂ k)).2 :=
        congrArg Prod.snd hWeq
      rw [hw1, hw2]
      exact (wShrinkUpdate_unique_min hlam hβ₂
        (tensorD1_1 (A k) + β₂⁻¹ • B₁ k) (tensorD1_2 (A k) + β₂⁻¹ • B₂ k) X₁ X₂).1
    have hvi := proximal_pair_variational_le hlam hβ₂
      (tensorD1_1 (A k) + β₂⁻¹ • B₁ k) (tensorD1_2 (A k) + β₂⁻¹ • B₂ k)
      (W₁ (k + 1)) (W₂ (k + 1)) Y₁ Y₂ hminW
    have hgrad1 : β₂ • (W₁ (k + 1) - (tensorD1_1 (A k) + β₂⁻¹ • B₁ k)) =
        -(B₁ k + β₂ • (tensorD1_1 (A k) - W₁ (k + 1))) := by
      ext r i j
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
      field_simp [hβ₂.ne']; ring
    have hgrad2 : β₂ • (W₂ (k + 1) - (tensorD1_2 (A k) + β₂⁻¹ • B₂ k)) =
        -(B₂ k + β₂ • (tensorD1_2 (A k) - W₂ (k + 1))) := by
      ext r i j
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
      field_simp [hβ₂.ne']; ring
    have hflip1 : tensorInner (B₁ k + β₂ • (tensorD1_1 (A k) - W₁ (k + 1))) (Y₁ - W₁ (k + 1)) =
        -tensorInner (B₁ k + β₂ • (tensorD1_1 (A k) - W₁ (k + 1))) (W₁ (k + 1) - Y₁) := by
      rw [← tensorInner_neg_right]; congr 1; ext; simp
    have hflip2 : tensorInner (B₂ k + β₂ • (tensorD1_2 (A k) - W₂ (k + 1))) (Y₂ - W₂ (k + 1)) =
        -tensorInner (B₂ k + β₂ • (tensorD1_2 (A k) - W₂ (k + 1))) (W₂ (k + 1) - Y₂) := by
      rw [← tensorInner_neg_right]; congr 1; ext; simp
    rw [mul_add, ← tensorInner_smul_left, ← tensorInner_smul_left, hgrad1, hgrad2,
      tensorInner_neg_left, tensorInner_neg_left, hflip1, hflip2] at hvi
    linarith
  have hsad_k (k : ℕ) :
      tensorNuclearNorm ZStar + tvSplitObj lam W₁Star W₂Star ≤
        tensorNuclearNorm (Z (k + 1)) + tvSplitObj lam (W₁ (k + 1)) (W₂ (k + 1)) +
          tensorInner (A k - Z (k + 1)) QStar +
          tensorInner (tensorD1_1 (A k) - W₁ (k + 1)) B₁Star +
          tensorInner (tensorD1_2 (A k) - W₂ (k + 1)) B₂Star := by
    have hle := hsad.2.2 (A k) (Z (k + 1)) (W₁ (k + 1)) (W₂ (k + 1)) (htraj k).1
    simp only [lagrangian1, ← hAZ_eq, ← hDW1_eq, ← hDW2_eq, sub_self, tensorInner_zero_left] at hle
    rw [hDW1_eq, hDW2_eq, hAZ_eq] at hle
    linarith
  refine ⟨hsad_k, hvi_Z, hvi_W, hvi_A, fun k ↦ ?_⟩
  have hmon_Z :
      β₁ * tensorInner (Z (k + 2) - Z (k + 1)) (Z (k + 2) - A (k + 1)) ≤ 0 := by
    have h1 := hvi_Z (k + 1) (Z (k + 1))
    have h2 := hvi_Z k (Z (k + 2))
    rw [(htraj (k + 1)).2.2.2.2.1.symm] at h1
    rw [(htraj k).2.2.2.2.1.symm] at h2
    have hflip : tensorInner (Q (k + 1)) (Z (k + 1) - Z (k + 2)) =
        -tensorInner (Q (k + 1)) (Z (k + 2) - Z (k + 1)) := by
      rw [← tensorInner_neg_right]; congr 1; ext; simp
    rw [hflip] at h2
    have hsub : 0 ≤ tensorInner (Q (k + 2) - Q (k + 1)) (Z (k + 2) - Z (k + 1)) := by
      rw [tensorInner_sub_left]; linarith
    have hdiff : Q (k + 2) - Q (k + 1) = -(β₁ • (Z (k + 2) - A (k + 1))) := by
      rw [(htraj (k + 1)).2.2.2.2.1]; ext r i j; simp; ring
    rw [hdiff, tensorInner_neg_left, tensorInner_smul_left, tensorInner_comm] at hsub
    linarith
  have hmon_W :
      β₂ * tensorInner (W₁ (k + 2) - W₁ (k + 1)) (W₁ (k + 2) - tensorD1_1 (A (k + 1))) +
        β₂ * tensorInner (W₂ (k + 2) - W₂ (k + 1)) (W₂ (k + 2) - tensorD1_2 (A (k + 1))) ≤ 0 := by
    have h1 := hvi_W (k + 1) (W₁ (k + 1)) (W₂ (k + 1))
    have h2 := hvi_W k (W₁ (k + 2)) (W₂ (k + 2))
    rw [(htraj (k + 1)).2.2.2.2.2.1.symm, (htraj (k + 1)).2.2.2.2.2.2.symm] at h1
    rw [(htraj k).2.2.2.2.2.1.symm, (htraj k).2.2.2.2.2.2.symm] at h2
    have hflip1 : tensorInner (B₁ (k + 1)) (W₁ (k + 1) - W₁ (k + 2)) =
        -tensorInner (B₁ (k + 1)) (W₁ (k + 2) - W₁ (k + 1)) := by
      rw [← tensorInner_neg_right]; congr 1; ext; simp
    have hflip2 : tensorInner (B₂ (k + 1)) (W₂ (k + 1) - W₂ (k + 2)) =
        -tensorInner (B₂ (k + 1)) (W₂ (k + 2) - W₂ (k + 1)) := by
      rw [← tensorInner_neg_right]; congr 1; ext; simp
    rw [hflip1, hflip2] at h2
    have hsub : 0 ≤ tensorInner (B₁ (k + 2) - B₁ (k + 1)) (W₁ (k + 2) - W₁ (k + 1)) +
        tensorInner (B₂ (k + 2) - B₂ (k + 1)) (W₂ (k + 2) - W₂ (k + 1)) := by
      rw [tensorInner_sub_left, tensorInner_sub_left]; linarith
    have hdiff1 : B₁ (k + 2) - B₁ (k + 1) =
        -(β₂ • (W₁ (k + 2) - tensorD1_1 (A (k + 1)))) := by
      rw [(htraj (k + 1)).2.2.2.2.2.1]; ext r i j; simp; ring
    have hdiff2 : B₂ (k + 2) - B₂ (k + 1) =
        -(β₂ • (W₂ (k + 2) - tensorD1_2 (A (k + 1)))) := by
      rw [(htraj (k + 1)).2.2.2.2.2.2]; ext r i j; simp; ring
    rw [hdiff1, hdiff2, tensorInner_neg_left, tensorInner_neg_left,
      tensorInner_smul_left, tensorInner_smul_left,
      tensorInner_comm (W₁ (k + 2) - tensorD1_1 (A (k + 1))),
      tensorInner_comm (W₂ (k + 2) - tensorD1_2 (A (k + 1)))] at hsub
    linarith
  have hcross_sum :
      0 ≤ tensorInner (Q (k + 2) - QStar) (Z (k + 2) - A (k + 1)) +
        tensorInner (B₁ (k + 2) - B₁Star) (W₁ (k + 2) - tensorD1_1 (A (k + 1))) +
        tensorInner (B₂ (k + 2) - B₂Star) (W₂ (k + 2) - tensorD1_2 (A (k + 1))) +
        β₁ * tensorInner (Z (k + 2) - Z (k + 1)) (ZStar - Z (k + 2)) +
        β₁ * tensorInner (Z (k + 2) - Z (k + 1)) (Z (k + 2) - A (k + 1)) +
        β₂ * tensorInner (W₁ (k + 2) - W₁ (k + 1)) (W₁Star - W₁ (k + 2)) +
        β₂ * tensorInner (W₁ (k + 2) - W₁ (k + 1)) (W₁ (k + 2) - tensorD1_1 (A (k + 1))) +
        β₂ * tensorInner (W₂ (k + 2) - W₂ (k + 1)) (W₂Star - W₂ (k + 2)) +
        β₂ * tensorInner (W₂ (k + 2) - W₂ (k + 1)) (W₂ (k + 2) - tensorD1_2 (A (k + 1))) := by
    have hviZ_star := hvi_Z (k + 1) ZStar
    have hviW_star := hvi_W (k + 1) W₁Star W₂Star
    have hviA_star := hvi_A (k + 1)
    have hsad_step := hsad_k (k + 1)
    rw [(htraj (k + 1)).2.2.2.2.1.symm] at hviZ_star
    rw [(htraj (k + 1)).2.2.2.2.2.1.symm, (htraj (k + 1)).2.2.2.2.2.2.symm] at hviW_star
    have hQ_eq0 : Q (k + 1) + β₁ • (A (k + 1) - Z (k + 1)) =
        Q (k + 2) + β₁ • (Z (k + 2) - Z (k + 1)) := by
      rw [(htraj (k + 1)).2.2.2.2.1]; ext r i j; simp; ring
    have hB1_eq0 : B₁ (k + 1) + β₂ • (tensorD1_1 (A (k + 1)) - W₁ (k + 1)) =
        B₁ (k + 2) + β₂ • (W₁ (k + 2) - W₁ (k + 1)) := by
      rw [(htraj (k + 1)).2.2.2.2.2.1]; ext r i j; simp; ring
    have hB2_eq0 : B₂ (k + 1) + β₂ • (tensorD1_2 (A (k + 1)) - W₂ (k + 1)) =
        B₂ (k + 2) + β₂ • (W₂ (k + 2) - W₂ (k + 1)) := by
      rw [(htraj (k + 1)).2.2.2.2.2.2]; ext r i j; simp; ring
    rw [hQ_eq0, hB1_eq0, hB2_eq0] at hviA_star
    have hid_Q : tensorInner (Q (k + 2)) (Z (k + 2) - ZStar) +
        tensorInner (Q (k + 2)) (AStar - A (k + 1)) +
        tensorInner (A (k + 1) - Z (k + 2)) QStar =
        tensorInner (Q (k + 2) - QStar) (Z (k + 2) - A (k + 1)) := by
      rw [← tensorInner_add_right, tensorInner_comm (A (k + 1) - Z (k + 2)) QStar,
        tensorInner_sub_left]
      have h1 : (Z (k + 2) - ZStar) + (AStar - A (k + 1)) = Z (k + 2) - A (k + 1) := by
        rw [← hAZ_eq]; abel
      have h2 : tensorInner QStar (A (k + 1) - Z (k + 2)) =
          -tensorInner QStar (Z (k + 2) - A (k + 1)) := by
        rw [← tensorInner_neg_right]; congr 1; ext; simp
      rw [h1, h2]; ring
    have hid_B1 : tensorInner (B₁ (k + 2)) (W₁ (k + 2) - W₁Star) +
        tensorInner (B₁ (k + 2)) (tensorD1_1 (AStar - A (k + 1))) +
        tensorInner (tensorD1_1 (A (k + 1)) - W₁ (k + 2)) B₁Star =
        tensorInner (B₁ (k + 2) - B₁Star) (W₁ (k + 2) - tensorD1_1 (A (k + 1))) := by
      rw [← tensorInner_add_right, tensorInner_comm (tensorD1_1 (A (k + 1)) - W₁ (k + 2)) B₁Star,
        tensorInner_sub_left]
      have h1 : (W₁ (k + 2) - W₁Star) + tensorD1_1 (AStar - A (k + 1)) =
          W₁ (k + 2) - tensorD1_1 (A (k + 1)) := by
        have hd : tensorD1_1 (AStar - A (k + 1)) = tensorD1_1 AStar - tensorD1_1 (A (k + 1)) := by
          ext r i j; simp [tensorD1_1, Matrix.sub_mul]
        rw [hd, hDW1_eq]; abel
      have h2 : tensorInner B₁Star (tensorD1_1 (A (k + 1)) - W₁ (k + 2)) =
          -tensorInner B₁Star (W₁ (k + 2) - tensorD1_1 (A (k + 1))) := by
        rw [← tensorInner_neg_right]; congr 1; ext; simp
      rw [h1, h2]; ring
    have hid_B2 : tensorInner (B₂ (k + 2)) (W₂ (k + 2) - W₂Star) +
        tensorInner (B₂ (k + 2)) (tensorD1_2 (AStar - A (k + 1))) +
        tensorInner (tensorD1_2 (A (k + 1)) - W₂ (k + 2)) B₂Star =
        tensorInner (B₂ (k + 2) - B₂Star) (W₂ (k + 2) - tensorD1_2 (A (k + 1))) := by
      rw [← tensorInner_add_right, tensorInner_comm (tensorD1_2 (A (k + 1)) - W₂ (k + 2)) B₂Star,
        tensorInner_sub_left]
      have h1 : (W₂ (k + 2) - W₂Star) + tensorD1_2 (AStar - A (k + 1)) =
          W₂ (k + 2) - tensorD1_2 (A (k + 1)) := by
        have hd : tensorD1_2 (AStar - A (k + 1)) = tensorD1_2 AStar - tensorD1_2 (A (k + 1)) := by
          ext r i j; simp [tensorD1_2, Matrix.mul_sub]
        rw [hd, hDW2_eq]; abel
      have h2 : tensorInner B₂Star (tensorD1_2 (A (k + 1)) - W₂ (k + 2)) =
          -tensorInner B₂Star (W₂ (k + 2) - tensorD1_2 (A (k + 1))) := by
        rw [← tensorInner_neg_right]; congr 1; ext; simp
      rw [h1, h2]; ring
    have hsplit_Z : tensorInner (Q (k + 2) + β₁ • (Z (k + 2) - Z (k + 1))) (AStar - A (k + 1)) =
        tensorInner (Q (k + 2)) (AStar - A (k + 1)) +
          β₁ * tensorInner (Z (k + 2) - Z (k + 1)) (ZStar - Z (k + 2)) +
          β₁ * tensorInner (Z (k + 2) - Z (k + 1)) (Z (k + 2) - A (k + 1)) := by
      rw [tensorInner_add_left, tensorInner_smul_left]
      have ha : AStar - A (k + 1) = (ZStar - Z (k + 2)) + (Z (k + 2) - A (k + 1)) := by
        rw [← hAZ_eq]; abel
      rw [ha, tensorInner_add_right, tensorInner_add_right]; ring
    have hsplit_W1 : tensorInner (B₁ (k + 2) + β₂ • (W₁ (k + 2) - W₁ (k + 1)))
        (tensorD1_1 (AStar - A (k + 1))) =
        tensorInner (B₁ (k + 2)) (tensorD1_1 (AStar - A (k + 1))) +
          β₂ * tensorInner (W₁ (k + 2) - W₁ (k + 1)) (W₁Star - W₁ (k + 2)) +
          β₂ * tensorInner (W₁ (k + 2) - W₁ (k + 1)) (W₁ (k + 2) - tensorD1_1 (A (k + 1))) := by
      rw [tensorInner_add_left, tensorInner_smul_left]
      have ha : tensorD1_1 (AStar - A (k + 1)) =
          (W₁Star - W₁ (k + 2)) + (W₁ (k + 2) - tensorD1_1 (A (k + 1))) := by
        have hd : tensorD1_1 (AStar - A (k + 1)) = tensorD1_1 AStar - tensorD1_1 (A (k + 1)) := by
          ext r i j; simp [tensorD1_1, Matrix.sub_mul]
        rw [hd, hDW1_eq]; abel
      rw [ha, tensorInner_add_right, tensorInner_add_right]; ring
    have hsplit_W2 : tensorInner (B₂ (k + 2) + β₂ • (W₂ (k + 2) - W₂ (k + 1)))
        (tensorD1_2 (AStar - A (k + 1))) =
        tensorInner (B₂ (k + 2)) (tensorD1_2 (AStar - A (k + 1))) +
          β₂ * tensorInner (W₂ (k + 2) - W₂ (k + 1)) (W₂Star - W₂ (k + 2)) +
          β₂ * tensorInner (W₂ (k + 2) - W₂ (k + 1)) (W₂ (k + 2) - tensorD1_2 (A (k + 1))) := by
      rw [tensorInner_add_left, tensorInner_smul_left]
      have ha : tensorD1_2 (AStar - A (k + 1)) =
          (W₂Star - W₂ (k + 2)) + (W₂ (k + 2) - tensorD1_2 (A (k + 1))) := by
        have hd : tensorD1_2 (AStar - A (k + 1)) = tensorD1_2 AStar - tensorD1_2 (A (k + 1)) := by
          ext r i j; simp [tensorD1_2, Matrix.mul_sub]
        rw [hd, hDW2_eq]; abel
      rw [ha, tensorInner_add_right, tensorInner_add_right]; ring
    rw [hsplit_Z, hsplit_W1, hsplit_W2] at hviA_star
    linarith
  have hnorm_diff (u u' v : Tensor3 n₁ n₂ n₃ ℝ) :
      tensorFrobNorm (u - v) ^ 2 - tensorFrobNorm (u' - v) ^ 2 =
        tensorFrobNorm (u - u') ^ 2 + 2 * tensorInner (u - u') (u' - v) := by
    have hp := tensorFrobNorm_sub_sq (u - u') (-(u' - v))
    rw [sub_neg_eq_add, tensorFrobNorm_neg, tensorInner_neg_right] at hp
    have hsum : (u - u') + (u' - v) = u - v := by abel
    rw [hsum] at hp
    linarith
  have hQ_d : tensorFrobNorm (Q (k + 1) - QStar) ^ 2 - tensorFrobNorm (Q (k + 2) - QStar) ^ 2 =
      β₁ ^ 2 * tensorFrobNorm (A (k + 1) - Z (k + 2)) ^ 2 +
        2 * β₁ * tensorInner (Q (k + 2) - QStar) (Z (k + 2) - A (k + 1)) := by
    rw [hnorm_diff]
    have hd : Q (k + 1) - Q (k + 2) = β₁ • (Z (k + 2) - A (k + 1)) := by
      rw [(htraj (k + 1)).2.2.2.2.1]; ext r i j; simp; ring
    have hn : tensorFrobNorm (β₁ • (Z (k + 2) - A (k + 1))) ^ 2 =
        β₁ ^ 2 * tensorFrobNorm (A (k + 1) - Z (k + 2)) ^ 2 := by
      rw [tensorFrobNorm_sq_eq_tensorInner, tensorInner_smul_left, tensorInner_smul_right,
        ← tensorFrobNorm_sq_eq_tensorInner, tensorFrobNorm_sub_comm]; ring
    rw [hd, hn, tensorInner_smul_left, tensorInner_comm (Z (k + 2) - A (k + 1))]
    ring
  have hB1_d : tensorFrobNorm (B₁ (k + 1) - B₁Star) ^ 2 -
      tensorFrobNorm (B₁ (k + 2) - B₁Star) ^ 2 =
      β₂ ^ 2 * tensorFrobNorm (tensorD1_1 (A (k + 1)) - W₁ (k + 2)) ^ 2 +
        2 * β₂ * tensorInner (B₁ (k + 2) - B₁Star) (W₁ (k + 2) - tensorD1_1 (A (k + 1))) := by
    rw [hnorm_diff]
    have hd : B₁ (k + 1) - B₁ (k + 2) = β₂ • (W₁ (k + 2) - tensorD1_1 (A (k + 1))) := by
      rw [(htraj (k + 1)).2.2.2.2.2.1]; ext r i j; simp; ring
    have hn : tensorFrobNorm (β₂ • (W₁ (k + 2) - tensorD1_1 (A (k + 1)))) ^ 2 =
        β₂ ^ 2 * tensorFrobNorm (tensorD1_1 (A (k + 1)) - W₁ (k + 2)) ^ 2 := by
      rw [tensorFrobNorm_sq_eq_tensorInner, tensorInner_smul_left, tensorInner_smul_right,
        ← tensorFrobNorm_sq_eq_tensorInner, tensorFrobNorm_sub_comm]; ring
    rw [hd, hn, tensorInner_smul_left, tensorInner_comm (W₁ (k + 2) - tensorD1_1 (A (k + 1)))]
    ring
  have hB2_d : tensorFrobNorm (B₂ (k + 1) - B₂Star) ^ 2 -
      tensorFrobNorm (B₂ (k + 2) - B₂Star) ^ 2 =
      β₂ ^ 2 * tensorFrobNorm (tensorD1_2 (A (k + 1)) - W₂ (k + 2)) ^ 2 +
        2 * β₂ * tensorInner (B₂ (k + 2) - B₂Star) (W₂ (k + 2) - tensorD1_2 (A (k + 1))) := by
    rw [hnorm_diff]
    have hd : B₂ (k + 1) - B₂ (k + 2) = β₂ • (W₂ (k + 2) - tensorD1_2 (A (k + 1))) := by
      rw [(htraj (k + 1)).2.2.2.2.2.2]; ext r i j; simp; ring
    have hn : tensorFrobNorm (β₂ • (W₂ (k + 2) - tensorD1_2 (A (k + 1)))) ^ 2 =
        β₂ ^ 2 * tensorFrobNorm (tensorD1_2 (A (k + 1)) - W₂ (k + 2)) ^ 2 := by
      rw [tensorFrobNorm_sq_eq_tensorInner, tensorInner_smul_left, tensorInner_smul_right,
        ← tensorFrobNorm_sq_eq_tensorInner, tensorFrobNorm_sub_comm]; ring
    rw [hd, hn, tensorInner_smul_left, tensorInner_comm (W₂ (k + 2) - tensorD1_2 (A (k + 1)))]
    ring
  have hZ_d : tensorFrobNorm (Z (k + 1) - ZStar) ^ 2 - tensorFrobNorm (Z (k + 2) - ZStar) ^ 2 =
      tensorFrobNorm (Z (k + 2) - Z (k + 1)) ^ 2 +
        2 * tensorInner (Z (k + 2) - Z (k + 1)) (ZStar - Z (k + 2)) := by
    rw [hnorm_diff]
    have hd : Z (k + 1) - Z (k + 2) = -(Z (k + 2) - Z (k + 1)) := by abel
    rw [hd, tensorFrobNorm_neg, tensorInner_neg_left]
    have hflip : tensorInner (Z (k + 2) - Z (k + 1)) (Z (k + 2) - ZStar) =
        -tensorInner (Z (k + 2) - Z (k + 1)) (ZStar - Z (k + 2)) := by
      rw [← tensorInner_neg_right]; congr 1; ext; simp
    rw [hflip]; ring
  have hW1_d : tensorFrobNorm (W₁ (k + 1) - W₁Star) ^ 2 -
      tensorFrobNorm (W₁ (k + 2) - W₁Star) ^ 2 =
      tensorFrobNorm (W₁ (k + 2) - W₁ (k + 1)) ^ 2 +
        2 * tensorInner (W₁ (k + 2) - W₁ (k + 1)) (W₁Star - W₁ (k + 2)) := by
    rw [hnorm_diff]
    have hd : W₁ (k + 1) - W₁ (k + 2) = -(W₁ (k + 2) - W₁ (k + 1)) := by abel
    rw [hd, tensorFrobNorm_neg, tensorInner_neg_left]
    have hflip : tensorInner (W₁ (k + 2) - W₁ (k + 1)) (W₁ (k + 2) - W₁Star) =
        -tensorInner (W₁ (k + 2) - W₁ (k + 1)) (W₁Star - W₁ (k + 2)) := by
      rw [← tensorInner_neg_right]; congr 1; ext; simp
    rw [hflip]; ring
  have hW2_d : tensorFrobNorm (W₂ (k + 1) - W₂Star) ^ 2 -
      tensorFrobNorm (W₂ (k + 2) - W₂Star) ^ 2 =
      tensorFrobNorm (W₂ (k + 2) - W₂ (k + 1)) ^ 2 +
        2 * tensorInner (W₂ (k + 2) - W₂ (k + 1)) (W₂Star - W₂ (k + 2)) := by
    rw [hnorm_diff]
    have hd : W₂ (k + 1) - W₂ (k + 2) = -(W₂ (k + 2) - W₂ (k + 1)) := by abel
    rw [hd, tensorFrobNorm_neg, tensorInner_neg_left]
    have hflip : tensorInner (W₂ (k + 2) - W₂ (k + 1)) (W₂ (k + 2) - W₂Star) =
        -tensorInner (W₂ (k + 2) - W₂ (k + 1)) (W₂Star - W₂ (k + 2)) := by
      rw [← tensorInner_neg_right]; congr 1; ext; simp
    rw [hflip]; ring
  have hV_diff :
      admmLyapunovEnergy1 β₁ β₂ ZStar W₁Star W₂Star QStar B₁Star B₂Star Z W₁ W₂ Q B₁ B₂ (k + 1) -
        admmLyapunovEnergy1 β₁ β₂ ZStar W₁Star W₂Star QStar B₁Star B₂Star Z W₁ W₂ Q B₁ B₂ (k + 2) =
      admmStepDissipation1 β₁ β₂ A Z W₁ W₂ (k + 1) +
        2 * β₁ * β₂ * (tensorInner (Q (k + 2) - QStar) (Z (k + 2) - A (k + 1)) +
          tensorInner (B₁ (k + 2) - B₁Star) (W₁ (k + 2) - tensorD1_1 (A (k + 1))) +
          tensorInner (B₂ (k + 2) - B₂Star) (W₂ (k + 2) - tensorD1_2 (A (k + 1))) +
          β₁ * tensorInner (Z (k + 2) - Z (k + 1)) (ZStar - Z (k + 2)) +
          β₂ * tensorInner (W₁ (k + 2) - W₁ (k + 1)) (W₁Star - W₁ (k + 2)) +
          β₂ * tensorInner (W₂ (k + 2) - W₂ (k + 1)) (W₂Star - W₂ (k + 2))) := by
    dsimp only [admmLyapunovEnergy1, admmStepDissipation1]
    linear_combination β₂ * hQ_d + β₁ * hB1_d + β₁ * hB2_d +
      β₁ ^ 2 * β₂ * hZ_d + β₁ * β₂ ^ 2 * hW1_d + β₁ * β₂ ^ 2 * hW2_d
  have hrem_nonneg :
      0 ≤ tensorInner (Q (k + 2) - QStar) (Z (k + 2) - A (k + 1)) +
        tensorInner (B₁ (k + 2) - B₁Star) (W₁ (k + 2) - tensorD1_1 (A (k + 1))) +
        tensorInner (B₂ (k + 2) - B₂Star) (W₂ (k + 2) - tensorD1_2 (A (k + 1))) +
        β₁ * tensorInner (Z (k + 2) - Z (k + 1)) (ZStar - Z (k + 2)) +
        β₂ * tensorInner (W₁ (k + 2) - W₁ (k + 1)) (W₁Star - W₁ (k + 2)) +
        β₂ * tensorInner (W₂ (k + 2) - W₂ (k + 1)) (W₂Star - W₂ (k + 2)) := by
    linarith
  have hscale : 0 ≤ 2 * β₁ * β₂ *
      (tensorInner (Q (k + 2) - QStar) (Z (k + 2) - A (k + 1)) +
        tensorInner (B₁ (k + 2) - B₁Star) (W₁ (k + 2) - tensorD1_1 (A (k + 1))) +
        tensorInner (B₂ (k + 2) - B₂Star) (W₂ (k + 2) - tensorD1_2 (A (k + 1))) +
        β₁ * tensorInner (Z (k + 2) - Z (k + 1)) (ZStar - Z (k + 2)) +
        β₂ * tensorInner (W₁ (k + 2) - W₁ (k + 1)) (W₁Star - W₁ (k + 2)) +
        β₂ * tensorInner (W₂ (k + 2) - W₂ (k + 1)) (W₂Star - W₂ (k + 2))) :=
    mul_nonneg (by positivity) hrem_nonneg
  linarith

/-- **Theorem 5 (Section 4, `Tensor-completion.tex:756–841`)**:
Suppose `0 ≤ lam`, `0 < β₁`, `0 < β₂`, `(A*, Z*, W₁*, W₂*, Q*, B₁*, B₂*)` is a saddle point of
`lagrangian1` (`IsTnnTv1SaddlePoint`), and `(A^k, Z^k, W₁^k, W₂^k, Q^k, B₁^k, B₂^k)` is generated
by Algorithm 6 (`IsTnnTv1AdmmTraj`). Then:
1. `lim_{k → ∞} (‖Z^k‖_* + λ ‖W^k‖_{2,1}) = ‖Z*‖_* + λ ‖W*‖_{2,1}`,
2. `lim_{k → ∞} ‖A^k - Z^k‖_F = 0`,
3. `lim_{k → ∞} ‖D_1^1 A^k - W_1^k‖_F = 0` and `lim_{k → ∞} ‖D_1^2 A^k - W_2^k‖_F = 0`,
4. The dual sequences `(Q^k)`, `(B₁^k)`, `(B₂^k)` are uniformly bounded in Frobenius norm. -/
theorem tnnTv1_admm_convergence [NeZero n₁] [NeZero n₂] [NeZero n₃]
    {Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)} {M : Tensor3 n₁ n₂ n₃ ℝ}
    {lam β₁ β₂ : ℝ} (hlam : 0 ≤ lam) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star : Tensor3 n₁ n₂ n₃ ℝ}
    (hsad : IsTnnTv1SaddlePoint Ω M lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star)
    {A Z W₁ W₂ Q B₁ B₂ : ℕ → Tensor3 n₁ n₂ n₃ ℝ}
    (htraj : IsTnnTv1AdmmTraj Ω M lam β₁ β₂ A Z W₁ W₂ Q B₁ B₂) :
    Tendsto (fun k ↦ tensorNuclearNorm (Z k) + tvSplitObj lam (W₁ k) (W₂ k))
        atTop (nhds (tensorNuclearNorm ZStar + tvSplitObj lam W₁Star W₂Star)) ∧
      Tendsto (fun k ↦ tensorFrobNorm (A k - Z k)) atTop (nhds 0) ∧
      Tendsto (fun k ↦ tensorFrobNorm (tensorD1_1 (A k) - W₁ k)) atTop (nhds 0) ∧
      Tendsto (fun k ↦ tensorFrobNorm (tensorD1_2 (A k) - W₂ k)) atTop (nhds 0) ∧
      ∃ C : ℝ, ∀ k : ℕ,
        tensorFrobNorm (Q k) ≤ C ∧ tensorFrobNorm (B₁ k) ≤ C ∧ tensorFrobNorm (B₂ k) ≤ C := by
  obtain ⟨_, hAZ_eq, hDW1_eq, hDW2_eq⟩ := hsad.primal_feasible
  obtain ⟨hsad_k, hvi_Z, hvi_W, hvi_A, hlyap_succ⟩ :=
    tnnTv1_lyapunov_descent hlam hβ₁ hβ₂ hsad htraj
  let V := admmLyapunovEnergy1 β₁ β₂ ZStar W₁Star W₂Star QStar B₁Star B₂Star Z W₁ W₂ Q B₁ B₂
  let stepDiss := admmStepDissipation1 β₁ β₂ A Z W₁ W₂
  have hV_nonneg (k : ℕ) : 0 ≤ V k := by dsimp only [V, admmLyapunovEnergy1]; positivity
  have hstepDiss_nonneg (k : ℕ) : 0 ≤ stepDiss k := by
    dsimp only [stepDiss, admmStepDissipation1]; positivity
  -- Uniform boundedness of `V k` (`V k ≤ max (V 0) (V 1)`):
  have hV_le_V1 (m : ℕ) : V (m + 1) ≤ V 1 := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hd := hlyap_succ m
      have hs := hstepDiss_nonneg (m + 1)
      linarith
  let MV : ℝ := max (V 0) (V 1)
  have hMV_nonneg : 0 ≤ MV := le_trans (hV_nonneg 0) (le_max_left _ _)
  have hV_le_MV (k : ℕ) : V k ≤ MV := by
    cases k with
    | zero => exact le_max_left _ _
    | succ m => exact le_trans (hV_le_V1 m) (le_max_right _ _)
  let hcs := tensorFrobNorm_cauchy_schwarz (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
  let htri := tensorFrobNorm_triangle (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
  let htri_sub := tensorFrobNorm_sub_triangle (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
  -- Uniform bounds on `(Q k)`, `(B₁ k)`, `(B₂ k)`, `(Z k)`:
  have hc1 : 0 ≤ β₁ ^ 2 * β₂ := by positivity
  have hc2 : 0 ≤ β₁ * β₂ ^ 2 := by positivity
  let CQ : ℝ := Real.sqrt (MV / β₂) + tensorFrobNorm QStar
  let CB : ℝ := Real.sqrt (MV / β₁) + max (tensorFrobNorm B₁Star) (tensorFrobNorm B₂Star)
  let CZ : ℝ := Real.sqrt (MV / (β₁ ^ 2 * β₂)) + tensorFrobNorm ZStar
  have hQ_bdd (k : ℕ) : tensorFrobNorm (Q k) ≤ CQ := by
    have h1 : β₂ * tensorFrobNorm (Q k - QStar) ^ 2 ≤ MV := by
      have := hV_le_MV k; dsimp only [V, admmLyapunovEnergy1] at this
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (B₁ k - B₁Star)),
        sq_nonneg (tensorFrobNorm (B₂ k - B₂Star)),
        sq_nonneg (tensorFrobNorm (Z k - ZStar)),
        sq_nonneg (tensorFrobNorm (W₁ k - W₁Star)),
        sq_nonneg (tensorFrobNorm (W₂ k - W₂Star))]
    have h2 : tensorFrobNorm (Q k - QStar) ≤ Real.sqrt (MV / β₂) :=
      Real.le_sqrt_of_sq_le ((le_div_iff₀' hβ₂).mpr h1)
    have h3 : Q k = (Q k - QStar) + QStar := by abel
    rw [h3]
    linarith [htri (Q k - QStar) QStar]
  have hB1_bdd (k : ℕ) : tensorFrobNorm (B₁ k) ≤ CB := by
    have h1 : β₁ * tensorFrobNorm (B₁ k - B₁Star) ^ 2 ≤ MV := by
      have := hV_le_MV k; dsimp only [V, admmLyapunovEnergy1] at this
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (Q k - QStar)),
        sq_nonneg (tensorFrobNorm (B₂ k - B₂Star)),
        sq_nonneg (tensorFrobNorm (Z k - ZStar)),
        sq_nonneg (tensorFrobNorm (W₁ k - W₁Star)),
        sq_nonneg (tensorFrobNorm (W₂ k - W₂Star))]
    have h2 : tensorFrobNorm (B₁ k - B₁Star) ≤ Real.sqrt (MV / β₁) :=
      Real.le_sqrt_of_sq_le ((le_div_iff₀' hβ₁).mpr h1)
    have h3 : B₁ k = (B₁ k - B₁Star) + B₁Star := by abel
    rw [h3]
    linarith [htri (B₁ k - B₁Star) B₁Star,
      le_max_left (tensorFrobNorm B₁Star) (tensorFrobNorm B₂Star)]
  have hB2_bdd (k : ℕ) : tensorFrobNorm (B₂ k) ≤ CB := by
    have h1 : β₁ * tensorFrobNorm (B₂ k - B₂Star) ^ 2 ≤ MV := by
      have := hV_le_MV k; dsimp only [V, admmLyapunovEnergy1] at this
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (Q k - QStar)),
        sq_nonneg (tensorFrobNorm (B₁ k - B₁Star)),
        sq_nonneg (tensorFrobNorm (Z k - ZStar)),
        sq_nonneg (tensorFrobNorm (W₁ k - W₁Star)),
        sq_nonneg (tensorFrobNorm (W₂ k - W₂Star))]
    have h2 : tensorFrobNorm (B₂ k - B₂Star) ≤ Real.sqrt (MV / β₁) :=
      Real.le_sqrt_of_sq_le ((le_div_iff₀' hβ₁).mpr h1)
    have h3 : B₂ k = (B₂ k - B₂Star) + B₂Star := by abel
    rw [h3]
    linarith [htri (B₂ k - B₂Star) B₂Star,
      le_max_right (tensorFrobNorm B₁Star) (tensorFrobNorm B₂Star)]
  have hZ_bdd (k : ℕ) : tensorFrobNorm (Z k) ≤ CZ := by
    have h1 : β₁ ^ 2 * β₂ * tensorFrobNorm (Z k - ZStar) ^ 2 ≤ MV := by
      have := hV_le_MV k; dsimp only [V, admmLyapunovEnergy1] at this
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (Q k - QStar)),
        sq_nonneg (tensorFrobNorm (B₁ k - B₁Star)),
        sq_nonneg (tensorFrobNorm (B₂ k - B₂Star)),
        sq_nonneg (tensorFrobNorm (W₁ k - W₁Star)),
        sq_nonneg (tensorFrobNorm (W₂ k - W₂Star))]
    have h2 : tensorFrobNorm (Z k - ZStar) ≤ Real.sqrt (MV / (β₁ ^ 2 * β₂)) :=
      Real.le_sqrt_of_sq_le ((le_div_iff₀' (by positivity)).mpr h1)
    have h3 : Z k = (Z k - ZStar) + ZStar := by abel
    rw [h3]
    linarith [htri (Z k - ZStar) ZStar]
  let CW : ℝ := Real.sqrt (MV / (β₁ * β₂ ^ 2)) + max (tensorFrobNorm W₁Star) (tensorFrobNorm W₂Star)
  have hW1_bdd (k : ℕ) : tensorFrobNorm (W₁ k) ≤ CW := by
    have h1 : β₁ * β₂ ^ 2 * tensorFrobNorm (W₁ k - W₁Star) ^ 2 ≤ MV := by
      have := hV_le_MV k; dsimp only [V, admmLyapunovEnergy1] at this
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (Q k - QStar)),
        sq_nonneg (tensorFrobNorm (B₁ k - B₁Star)),
        sq_nonneg (tensorFrobNorm (B₂ k - B₂Star)),
        sq_nonneg (tensorFrobNorm (Z k - ZStar)),
        sq_nonneg (tensorFrobNorm (W₂ k - W₂Star))]
    have h2 : tensorFrobNorm (W₁ k - W₁Star) ≤ Real.sqrt (MV / (β₁ * β₂ ^ 2)) :=
      Real.le_sqrt_of_sq_le ((le_div_iff₀' (by positivity)).mpr h1)
    have h3 : W₁ k = (W₁ k - W₁Star) + W₁Star := by abel
    rw [h3]
    linarith [htri (W₁ k - W₁Star) W₁Star,
      le_max_left (tensorFrobNorm W₁Star) (tensorFrobNorm W₂Star)]
  have hW2_bdd (k : ℕ) : tensorFrobNorm (W₂ k) ≤ CW := by
    have h1 : β₁ * β₂ ^ 2 * tensorFrobNorm (W₂ k - W₂Star) ^ 2 ≤ MV := by
      have := hV_le_MV k; dsimp only [V, admmLyapunovEnergy1] at this
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (Q k - QStar)),
        sq_nonneg (tensorFrobNorm (B₁ k - B₁Star)),
        sq_nonneg (tensorFrobNorm (B₂ k - B₂Star)),
        sq_nonneg (tensorFrobNorm (Z k - ZStar)),
        sq_nonneg (tensorFrobNorm (W₁ k - W₁Star))]
    have h2 : tensorFrobNorm (W₂ k - W₂Star) ≤ Real.sqrt (MV / (β₁ * β₂ ^ 2)) :=
      Real.le_sqrt_of_sq_le ((le_div_iff₀' (by positivity)).mpr h1)
    have h3 : W₂ k = (W₂ k - W₂Star) + W₂Star := by abel
    rw [h3]
    linarith [htri (W₂ k - W₂Star) W₂Star,
      le_max_right (tensorFrobNorm W₁Star) (tensorFrobNorm W₂Star)]
  -- Summability of `stepDiss (j + 1)` and `Tendsto stepDiss atTop (nhds 0)`:
  have hsum_step : Summable (fun j : ℕ ↦ stepDiss (j + 1)) := by
    refine summable_of_sum_range_le (fun j ↦ hstepDiss_nonneg (j + 1)) (c := V 1) fun N ↦ ?_
    have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n, stepDiss (j + 1) ≤ V 1 - V (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hd := hlyap_succ n
        linarith
    linarith [htel N, hV_nonneg (N + 1)]
  have htend_step : Tendsto stepDiss atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hsum_step.tendsto_atTop_zero
  -- Helper extracting `Tendsto (fun k ↦ tensorFrobNorm (U k)) atTop (nhds 0)` from `stepDiss k`:
  have htend_norm_of_sq {U : ℕ → Tensor3 n₁ n₂ n₃ ℝ} {c : ℝ} (hc : 0 < c)
      (hle : ∀ k : ℕ, c * tensorFrobNorm (U k) ^ 2 ≤ stepDiss k) :
      Tendsto (fun k ↦ tensorFrobNorm (U k)) atTop (nhds 0) := by
    have hsq_tend : Tendsto (fun k ↦ tensorFrobNorm (U k) ^ 2) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using htend_step.div_const c)
        (fun k ↦ sq_nonneg _)
        (fun k ↦ (le_div_iff₀' hc).mpr (hle k))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    exact Real.sqrt_sq (tensorFrobNorm_nonneg (U k))
  have htend_AZ1 : Tendsto (fun k ↦ tensorFrobNorm (A k - Z (k + 1))) atTop (nhds 0) :=
    htend_norm_of_sq (by positivity : 0 < β₁ ^ 2 * β₂) fun k ↦ by
      dsimp only [stepDiss, admmStepDissipation1]
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (Z (k + 1) - Z k)),
        sq_nonneg (tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1))),
        sq_nonneg (tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1))),
        sq_nonneg (tensorFrobNorm (W₁ (k + 1) - W₁ k)),
        sq_nonneg (tensorFrobNorm (W₂ (k + 1) - W₂ k))]
  have htend_ZZ1 : Tendsto (fun k ↦ tensorFrobNorm (Z (k + 1) - Z k)) atTop (nhds 0) :=
    htend_norm_of_sq (by positivity : 0 < β₁ ^ 2 * β₂) fun k ↦ by
      dsimp only [stepDiss, admmStepDissipation1]
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (A k - Z (k + 1))),
        sq_nonneg (tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1))),
        sq_nonneg (tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1))),
        sq_nonneg (tensorFrobNorm (W₁ (k + 1) - W₁ k)),
        sq_nonneg (tensorFrobNorm (W₂ (k + 1) - W₂ k))]
  have htend_DW1 :
      Tendsto (fun k ↦ tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1))) atTop (nhds 0) :=
    htend_norm_of_sq (by positivity : 0 < β₁ * β₂ ^ 2) fun k ↦ by
      dsimp only [stepDiss, admmStepDissipation1]
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (A k - Z (k + 1))),
        sq_nonneg (tensorFrobNorm (Z (k + 1) - Z k)),
        sq_nonneg (tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1))),
        sq_nonneg (tensorFrobNorm (W₁ (k + 1) - W₁ k)),
        sq_nonneg (tensorFrobNorm (W₂ (k + 1) - W₂ k))]
  have htend_DW2 :
      Tendsto (fun k ↦ tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1))) atTop (nhds 0) :=
    htend_norm_of_sq (by positivity : 0 < β₁ * β₂ ^ 2) fun k ↦ by
      dsimp only [stepDiss, admmStepDissipation1]
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (A k - Z (k + 1))),
        sq_nonneg (tensorFrobNorm (Z (k + 1) - Z k)),
        sq_nonneg (tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1))),
        sq_nonneg (tensorFrobNorm (W₁ (k + 1) - W₁ k)),
        sq_nonneg (tensorFrobNorm (W₂ (k + 1) - W₂ k))]
  have htend_WW1 : Tendsto (fun k ↦ tensorFrobNorm (W₁ (k + 1) - W₁ k)) atTop (nhds 0) :=
    htend_norm_of_sq (by positivity : 0 < β₁ * β₂ ^ 2) fun k ↦ by
      dsimp only [stepDiss, admmStepDissipation1]
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (A k - Z (k + 1))),
        sq_nonneg (tensorFrobNorm (Z (k + 1) - Z k)),
        sq_nonneg (tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1))),
        sq_nonneg (tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1))),
        sq_nonneg (tensorFrobNorm (W₂ (k + 1) - W₂ k))]
  have htend_WW2 : Tendsto (fun k ↦ tensorFrobNorm (W₂ (k + 1) - W₂ k)) atTop (nhds 0) :=
    htend_norm_of_sq (by positivity : 0 < β₁ * β₂ ^ 2) fun k ↦ by
      dsimp only [stepDiss, admmStepDissipation1]
      nlinarith [hc1, hc2, sq_nonneg (tensorFrobNorm (A k - Z (k + 1))),
        sq_nonneg (tensorFrobNorm (Z (k + 1) - Z k)),
        sq_nonneg (tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1))),
        sq_nonneg (tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1))),
        sq_nonneg (tensorFrobNorm (W₁ (k + 1) - W₁ k))]
  -- Primal residual limits `‖A^k - Z^k‖_F → 0`, `‖D_1^1 A^k - W_1^k‖_F → 0`,
  -- and `‖D_1^2 A^k - W_2^k‖_F → 0`:
  have htend_AZ : Tendsto (fun k ↦ tensorFrobNorm (A k - Z k)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend_AZ1.add htend_ZZ1)
      (fun k ↦ tensorFrobNorm_nonneg _)
      (fun k ↦ by
        have h1 : A k - Z k = (A k - Z (k + 1)) + (Z (k + 1) - Z k) := by abel
        rw [h1]; exact htri _ _)
  have htend_DW1_0 : Tendsto (fun k ↦ tensorFrobNorm (tensorD1_1 (A k) - W₁ k)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend_DW1.add htend_WW1)
      (fun k ↦ tensorFrobNorm_nonneg _)
      (fun k ↦ by
        have h1 : tensorD1_1 (A k) - W₁ k =
            (tensorD1_1 (A k) - W₁ (k + 1)) + (W₁ (k + 1) - W₁ k) := by abel
        rw [h1]; exact htri _ _)
  have htend_DW2_0 : Tendsto (fun k ↦ tensorFrobNorm (tensorD1_2 (A k) - W₂ k)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend_DW2.add htend_WW2)
      (fun k ↦ tensorFrobNorm_nonneg _)
      (fun k ↦ by
        have h1 : tensorD1_2 (A k) - W₂ k =
            (tensorD1_2 (A k) - W₂ (k + 1)) + (W₂ (k + 1) - W₂ k) := by abel
        rw [h1]; exact htri _ _)
  -- Objective convergence `‖Z^k‖_* + λ ‖W^k‖_{2,1} → ‖Z*‖_* + λ ‖W*‖_{2,1}`:
  let obj (k : ℕ) : ℝ := tensorNuclearNorm (Z k) + tvSplitObj lam (W₁ k) (W₂ k)
  let objStar : ℝ := tensorNuclearNorm ZStar + tvSplitObj lam W₁Star W₂Star
  have htend_obj_succ : Tendsto (fun k ↦ obj (k + 1)) atTop (nhds objStar) := by
    let lb (k : ℕ) : ℝ := objStar -
      (tensorFrobNorm (A k - Z (k + 1)) * tensorFrobNorm QStar +
        tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1)) * tensorFrobNorm B₁Star +
        tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1)) * tensorFrobNorm B₂Star)
    have hA_ev_bdd : ∀ᶠ k in atTop, tensorFrobNorm (A k) ≤ CZ + 1 := by
      filter_upwards [htend_AZ.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tensorFrobNorm_nonneg _)] at hk
      have h1 : A k = Z k + (A k - Z k) := by abel
      rw [h1]; linarith [htri (Z k) (A k - Z k), hZ_bdd k]
    have hDW1_ev_bdd : ∀ᶠ k in atTop, tensorFrobNorm (tensorD1_1 (A k)) ≤ CW + 1 := by
      filter_upwards [htend_DW1_0.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tensorFrobNorm_nonneg _)] at hk
      have h1 : tensorD1_1 (A k) = W₁ k + (tensorD1_1 (A k) - W₁ k) := by abel
      rw [h1]; linarith [htri (W₁ k) (tensorD1_1 (A k) - W₁ k), hW1_bdd k]
    have hDW2_ev_bdd : ∀ᶠ k in atTop, tensorFrobNorm (tensorD1_2 (A k)) ≤ CW + 1 := by
      filter_upwards [htend_DW2_0.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tensorFrobNorm_nonneg _)] at hk
      have h1 : tensorD1_2 (A k) = W₂ k + (tensorD1_2 (A k) - W₂ k) := by abel
      rw [h1]; linarith [htri (W₂ k) (tensorD1_2 (A k) - W₂ k), hW2_bdd k]
    let Cdiff : ℝ := tensorFrobNorm AStar + (CZ + 1)
    let CD1 : ℝ := tensorFrobNorm (tensorD1_1 AStar) + (CW + 1)
    let CD2 : ℝ := tensorFrobNorm (tensorD1_2 AStar) + (CW + 1)
    let ub (k : ℕ) : ℝ := objStar +
      (CQ * tensorFrobNorm (A k - Z (k + 1)) +
        CB * tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1)) +
        CB * tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1)) +
        β₁ * Cdiff * tensorFrobNorm (Z (k + 1) - Z k) +
        β₂ * CD1 * tensorFrobNorm (W₁ (k + 1) - W₁ k) +
        β₂ * CD2 * tensorFrobNorm (W₂ (k + 1) - W₂ k))
    have hlb_tend : Tendsto lb atTop (nhds objStar) := by
      have hsub_tend : Tendsto (fun k ↦
          tensorFrobNorm (A k - Z (k + 1)) * tensorFrobNorm QStar +
          tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1)) * tensorFrobNorm B₁Star +
          tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1)) * tensorFrobNorm B₂Star)
          atTop (nhds 0) := by
        simpa using ((htend_AZ1.mul_const _).add (htend_DW1.mul_const _)).add
          (htend_DW2.mul_const _)
      simpa [lb] using tendsto_const_nhds.sub hsub_tend
    have hub_tend : Tendsto ub atTop (nhds objStar) := by
      have hadd_tend : Tendsto (fun k ↦
          CQ * tensorFrobNorm (A k - Z (k + 1)) +
          CB * tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1)) +
          CB * tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1)) +
          β₁ * Cdiff * tensorFrobNorm (Z (k + 1) - Z k) +
          β₂ * CD1 * tensorFrobNorm (W₁ (k + 1) - W₁ k) +
          β₂ * CD2 * tensorFrobNorm (W₂ (k + 1) - W₂ k)) atTop (nhds 0) := by
        simpa using (((((htend_AZ1.const_mul _).add (htend_DW1.const_mul _)).add
          (htend_DW2.const_mul _)).add (htend_ZZ1.const_mul _)).add
          (htend_WW1.const_mul _)).add (htend_WW2.const_mul _)
      simpa [ub] using tendsto_const_nhds.add hadd_tend
    have hlb_le : ∀ k : ℕ, lb k ≤ obj (k + 1) := by
      intro k
      have hs := hsad_k k
      have h1 : tensorInner (A k - Z (k + 1)) QStar ≤
          tensorFrobNorm (A k - Z (k + 1)) * tensorFrobNorm QStar :=
        le_trans (le_abs_self _) (hcs _ _)
      have h2 : tensorInner (tensorD1_1 (A k) - W₁ (k + 1)) B₁Star ≤
          tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1)) * tensorFrobNorm B₁Star :=
        le_trans (le_abs_self _) (hcs _ _)
      have h3 : tensorInner (tensorD1_2 (A k) - W₂ (k + 1)) B₂Star ≤
          tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1)) * tensorFrobNorm B₂Star :=
        le_trans (le_abs_self _) (hcs _ _)
      dsimp only [lb, obj, objStar]
      linarith
    have hub_le : ∀ᶠ k in atTop, obj (k + 1) ≤ ub k := by
      filter_upwards [hA_ev_bdd, hDW1_ev_bdd, hDW2_ev_bdd] with k hkA hkDW1 hkDW2
      have hviZ_star := hvi_Z k ZStar
      have hviW_star := hvi_W k W₁Star W₂Star
      have hviA_star := hvi_A k
      rw [(htraj k).2.2.2.2.1.symm] at hviZ_star
      rw [(htraj k).2.2.2.2.2.1.symm, (htraj k).2.2.2.2.2.2.symm] at hviW_star
      have hQ_eq0 : Q k + β₁ • (A k - Z k) = Q (k + 1) + β₁ • (Z (k + 1) - Z k) := by
        rw [(htraj k).2.2.2.2.1]; ext r i j; simp; ring
      have hB1_eq0 : B₁ k + β₂ • (tensorD1_1 (A k) - W₁ k) =
          B₁ (k + 1) + β₂ • (W₁ (k + 1) - W₁ k) := by
        rw [(htraj k).2.2.2.2.2.1]; ext r i j; simp; ring
      have hB2_eq0 : B₂ k + β₂ • (tensorD1_2 (A k) - W₂ k) =
          B₂ (k + 1) + β₂ • (W₂ (k + 1) - W₂ k) := by
        rw [(htraj k).2.2.2.2.2.2]; ext r i j; simp; ring
      rw [hQ_eq0, hB1_eq0, hB2_eq0, tensorInner_add_left, tensorInner_add_left,
        tensorInner_add_left, tensorInner_smul_left, tensorInner_smul_left,
        tensorInner_smul_left] at hviA_star
      have hcomb_Q : tensorInner (Q (k + 1)) (Z (k + 1) - ZStar) +
          tensorInner (Q (k + 1)) (AStar - A k) =
          tensorInner (Q (k + 1)) (Z (k + 1) - A k) := by
        rw [← tensorInner_add_right]
        have h1 : (Z (k + 1) - ZStar) + (AStar - A k) = Z (k + 1) - A k := by
          rw [← hAZ_eq]; abel
        rw [h1]
      have hcomb_B1 : tensorInner (B₁ (k + 1)) (W₁ (k + 1) - W₁Star) +
          tensorInner (B₁ (k + 1)) (tensorD1_1 (AStar - A k)) =
          tensorInner (B₁ (k + 1)) (W₁ (k + 1) - tensorD1_1 (A k)) := by
        rw [← tensorInner_add_right]
        have hd : tensorD1_1 (AStar - A k) = tensorD1_1 AStar - tensorD1_1 (A k) := by
          ext r i j; simp [tensorD1_1, Matrix.sub_mul]
        rw [hd, hDW1_eq]; congr 1; abel
      have hcomb_B2 : tensorInner (B₂ (k + 1)) (W₂ (k + 1) - W₂Star) +
          tensorInner (B₂ (k + 1)) (tensorD1_2 (AStar - A k)) =
          tensorInner (B₂ (k + 1)) (W₂ (k + 1) - tensorD1_2 (A k)) := by
        rw [← tensorInner_add_right]
        have hd : tensorD1_2 (AStar - A k) = tensorD1_2 AStar - tensorD1_2 (A k) := by
          ext r i j; simp [tensorD1_2, Matrix.mul_sub]
        rw [hd, hDW2_eq]; congr 1; abel
      have hsub_obj :
          (tensorNuclearNorm (Z (k + 1)) + tvSplitObj lam (W₁ (k + 1)) (W₂ (k + 1))) -
            (tensorNuclearNorm ZStar + tvSplitObj lam W₁Star W₂Star) ≤
          tensorInner (Q (k + 1)) (Z (k + 1) - A k) +
          tensorInner (B₁ (k + 1)) (W₁ (k + 1) - tensorD1_1 (A k)) +
          tensorInner (B₂ (k + 1)) (W₂ (k + 1) - tensorD1_2 (A k)) +
          β₁ * tensorInner (Z (k + 1) - Z k) (AStar - A k) +
          β₂ * tensorInner (W₁ (k + 1) - W₁ k) (tensorD1_1 (AStar - A k)) +
          β₂ * tensorInner (W₂ (k + 1) - W₂ k) (tensorD1_2 (AStar - A k)) := by
        linarith
      have hfn_AZ : tensorFrobNorm (Z (k + 1) - A k) = tensorFrobNorm (A k - Z (k + 1)) :=
        tensorFrobNorm_sub_comm _ _
      have hfn_DW1 : tensorFrobNorm (W₁ (k + 1) - tensorD1_1 (A k)) =
          tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1)) :=
        tensorFrobNorm_sub_comm _ _
      have hfn_DW2 : tensorFrobNorm (W₂ (k + 1) - tensorD1_2 (A k)) =
          tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1)) :=
        tensorFrobNorm_sub_comm _ _
      have b1 : tensorInner (Q (k + 1)) (Z (k + 1) - A k) ≤
          CQ * tensorFrobNorm (A k - Z (k + 1)) := by
        calc tensorInner (Q (k + 1)) (Z (k + 1) - A k)
            ≤ tensorFrobNorm (Q (k + 1)) * tensorFrobNorm (Z (k + 1) - A k) :=
              le_trans (le_abs_self _) (hcs _ _)
          _ ≤ CQ * tensorFrobNorm (A k - Z (k + 1)) := by
              rw [hfn_AZ]
              exact mul_le_mul_of_nonneg_right (hQ_bdd (k + 1)) (tensorFrobNorm_nonneg _)
      have b2 : tensorInner (B₁ (k + 1)) (W₁ (k + 1) - tensorD1_1 (A k)) ≤
          CB * tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1)) := by
        calc tensorInner (B₁ (k + 1)) (W₁ (k + 1) - tensorD1_1 (A k))
            ≤ tensorFrobNorm (B₁ (k + 1)) * tensorFrobNorm (W₁ (k + 1) - tensorD1_1 (A k)) :=
              le_trans (le_abs_self _) (hcs _ _)
          _ ≤ CB * tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1)) := by
              rw [hfn_DW1]
              exact mul_le_mul_of_nonneg_right (hB1_bdd (k + 1)) (tensorFrobNorm_nonneg _)
      have b3 : tensorInner (B₂ (k + 1)) (W₂ (k + 1) - tensorD1_2 (A k)) ≤
          CB * tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1)) := by
        calc tensorInner (B₂ (k + 1)) (W₂ (k + 1) - tensorD1_2 (A k))
            ≤ tensorFrobNorm (B₂ (k + 1)) * tensorFrobNorm (W₂ (k + 1) - tensorD1_2 (A k)) :=
              le_trans (le_abs_self _) (hcs _ _)
          _ ≤ CB * tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1)) := by
              rw [hfn_DW2]
              exact mul_le_mul_of_nonneg_right (hB2_bdd (k + 1)) (tensorFrobNorm_nonneg _)
      have hdiff_bdd : tensorFrobNorm (AStar - A k) ≤ Cdiff := by
        dsimp only [Cdiff]; linarith [htri_sub AStar (A k)]
      have b4 : β₁ * tensorInner (Z (k + 1) - Z k) (AStar - A k) ≤
          β₁ * Cdiff * tensorFrobNorm (Z (k + 1) - Z k) := by
        have h1 : tensorInner (Z (k + 1) - Z k) (AStar - A k) ≤
            Cdiff * tensorFrobNorm (Z (k + 1) - Z k) := by
          calc tensorInner (Z (k + 1) - Z k) (AStar - A k)
              ≤ tensorFrobNorm (Z (k + 1) - Z k) * tensorFrobNorm (AStar - A k) :=
                le_trans (le_abs_self _) (hcs _ _)
            _ ≤ tensorFrobNorm (Z (k + 1) - Z k) * Cdiff :=
                mul_le_mul_of_nonneg_left hdiff_bdd (tensorFrobNorm_nonneg _)
            _ = Cdiff * tensorFrobNorm (Z (k + 1) - Z k) := mul_comm _ _
        calc β₁ * tensorInner (Z (k + 1) - Z k) (AStar - A k)
            ≤ β₁ * (Cdiff * tensorFrobNorm (Z (k + 1) - Z k)) :=
              mul_le_mul_of_nonneg_left h1 hβ₁.le
          _ = β₁ * Cdiff * tensorFrobNorm (Z (k + 1) - Z k) := by ring
      have hdw1_bdd : tensorFrobNorm (tensorD1_1 (AStar - A k)) ≤ CD1 := by
        have hd : tensorD1_1 (AStar - A k) = tensorD1_1 AStar - tensorD1_1 (A k) := by
          ext r i j; simp [tensorD1_1, Matrix.sub_mul]
        rw [hd]; dsimp only [CD1]; linarith [htri_sub (tensorD1_1 AStar) (tensorD1_1 (A k))]
      have hdw2_bdd : tensorFrobNorm (tensorD1_2 (AStar - A k)) ≤ CD2 := by
        have hd : tensorD1_2 (AStar - A k) = tensorD1_2 AStar - tensorD1_2 (A k) := by
          ext r i j; simp [tensorD1_2, Matrix.mul_sub]
        rw [hd]; dsimp only [CD2]; linarith [htri_sub (tensorD1_2 AStar) (tensorD1_2 (A k))]
      have b5 : β₂ * tensorInner (W₁ (k + 1) - W₁ k) (tensorD1_1 (AStar - A k)) ≤
          β₂ * CD1 * tensorFrobNorm (W₁ (k + 1) - W₁ k) := by
        have h1 : tensorInner (W₁ (k + 1) - W₁ k) (tensorD1_1 (AStar - A k)) ≤
            CD1 * tensorFrobNorm (W₁ (k + 1) - W₁ k) := by
          calc tensorInner (W₁ (k + 1) - W₁ k) (tensorD1_1 (AStar - A k))
              ≤ tensorFrobNorm (W₁ (k + 1) - W₁ k) * tensorFrobNorm (tensorD1_1 (AStar - A k)) :=
                le_trans (le_abs_self _) (hcs _ _)
            _ ≤ tensorFrobNorm (W₁ (k + 1) - W₁ k) * CD1 :=
                mul_le_mul_of_nonneg_left hdw1_bdd (tensorFrobNorm_nonneg _)
            _ = CD1 * tensorFrobNorm (W₁ (k + 1) - W₁ k) := mul_comm _ _
        calc β₂ * tensorInner (W₁ (k + 1) - W₁ k) (tensorD1_1 (AStar - A k))
            ≤ β₂ * (CD1 * tensorFrobNorm (W₁ (k + 1) - W₁ k)) :=
              mul_le_mul_of_nonneg_left h1 hβ₂.le
          _ = β₂ * CD1 * tensorFrobNorm (W₁ (k + 1) - W₁ k) := by ring
      have b6 : β₂ * tensorInner (W₂ (k + 1) - W₂ k) (tensorD1_2 (AStar - A k)) ≤
          β₂ * CD2 * tensorFrobNorm (W₂ (k + 1) - W₂ k) := by
        have h1 : tensorInner (W₂ (k + 1) - W₂ k) (tensorD1_2 (AStar - A k)) ≤
            CD2 * tensorFrobNorm (W₂ (k + 1) - W₂ k) := by
          calc tensorInner (W₂ (k + 1) - W₂ k) (tensorD1_2 (AStar - A k))
              ≤ tensorFrobNorm (W₂ (k + 1) - W₂ k) * tensorFrobNorm (tensorD1_2 (AStar - A k)) :=
                le_trans (le_abs_self _) (hcs _ _)
            _ ≤ tensorFrobNorm (W₂ (k + 1) - W₂ k) * CD2 :=
                mul_le_mul_of_nonneg_left hdw2_bdd (tensorFrobNorm_nonneg _)
            _ = CD2 * tensorFrobNorm (W₂ (k + 1) - W₂ k) := mul_comm _ _
        calc β₂ * tensorInner (W₂ (k + 1) - W₂ k) (tensorD1_2 (AStar - A k))
            ≤ β₂ * (CD2 * tensorFrobNorm (W₂ (k + 1) - W₂ k)) :=
              mul_le_mul_of_nonneg_left h1 hβ₂.le
          _ = β₂ * CD2 * tensorFrobNorm (W₂ (k + 1) - W₂ k) := by ring
      change tensorNuclearNorm (Z (k + 1)) + tvSplitObj lam (W₁ (k + 1)) (W₂ (k + 1)) ≤
        (tensorNuclearNorm ZStar + tvSplitObj lam W₁Star W₂Star) +
          (CQ * tensorFrobNorm (A k - Z (k + 1)) +
            CB * tensorFrobNorm (tensorD1_1 (A k) - W₁ (k + 1)) +
            CB * tensorFrobNorm (tensorD1_2 (A k) - W₂ (k + 1)) +
            β₁ * Cdiff * tensorFrobNorm (Z (k + 1) - Z k) +
            β₂ * CD1 * tensorFrobNorm (W₁ (k + 1) - W₁ k) +
            β₂ * CD2 * tensorFrobNorm (W₂ (k + 1) - W₂ k))
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend hub_tend
      (Eventually.of_forall hlb_le) hub_le
  have htend_obj : Tendsto obj atTop (nhds objStar) :=
    (tendsto_add_atTop_iff_nat 1).mp htend_obj_succ
  exact ⟨htend_obj, htend_AZ, htend_DW1_0, htend_DW2_0,
    max CQ CB, fun k ↦ ⟨le_trans (hQ_bdd k) (le_max_left _ _),
      le_trans (hB1_bdd k) (le_max_right _ _),
      le_trans (hB2_bdd k) (le_max_right _ _)⟩⟩

end Theorem5

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness -/

section NonVacuity

/-- Concrete non-degenerate `2 × 2 × 2` intended-domain witness verifying that the hypotheses of
Theorems 4 and 5 (`IsTnnTv1SaddlePoint`, `ADMM.IsAdmmSaddlePoint`, and `IsTnnTv1AdmmTraj`) are
jointly consistent and inhabited for nonzero observed data `sampleProj Ω M ≠ 0`, nonzero
saddle-point components `(AStar, ZStar, QStar)`, and a strictly nonzero stationary ADMM trajectory
`(A k, Z k, Q k)` under a strict partial observation set `Ω` with `lam = 1 > 0`, `β₁ = 1 > 0`, and
`β₂ = 1 > 0`. -/
theorem tnnTv1_nontrivial_domain_witness :
    ∃ (Ω : Set (Fin 2 × Fin 2 × Fin 2)) (M : Tensor3 2 2 2 ℝ)
      (AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star : Tensor3 2 2 2 ℝ)
      (A Z W₁ W₂ Q B₁ B₂ : ℕ → Tensor3 2 2 2 ℝ),
      (0, 0, 0) ∈ Ω ∧ (0, 0, 1) ∉ Ω ∧ sampleProj Ω M ≠ 0 ∧
        AStar ≠ 0 ∧ ZStar ≠ 0 ∧ QStar ≠ 0 ∧
        (∀ k : ℕ, A k ≠ 0 ∧ Z k ≠ 0 ∧ Q k ≠ 0) ∧
        IsTnnTv1SaddlePoint Ω M 1 AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star ∧
        IsTnnTv1AdmmTraj Ω M 1 1 1 A Z W₁ W₂ Q B₁ B₂ := by
  let Ω : Set (Fin 2 × Fin 2 × Fin 2) := {p | p.2.2 = 0}
  let AStar : Tensor3 2 2 2 ℝ := fun r ↦ if r = 0 then Matrix.of (fun _ _ ↦ (1 : ℝ)) else 0
  let QStar : Tensor3 2 2 2 ℝ := (1 / 2 : ℝ) • AStar
  have hM_ne : sampleProj Ω AStar ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun (congrFun h0 0) 0) 0
    simp [sampleProj, Ω, AStar] at h1
  have hAStar_ne : AStar ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun (congrFun h0 0) 0) 0
    simp [AStar] at h1
  have hQStar_ne : QStar ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun (congrFun h0 0) 0) 0
    simp [QStar, AStar] at h1
  have hd1_A : tensorD1_1 AStar = 0 := by
    ext r i j
    change (AStar r * diffMat1Right 2) i j = 0
    rw [mul_diffMat1Right_apply]
    fin_cases r <;> simp [AStar]
  have hd2_A : tensorD1_2 AStar = 0 := by
    ext r i j
    change (diffMat1Left 2 * AStar r) i j = 0
    rw [diffMat1Left_mul_apply]
    fin_cases r <;> simp [AStar]
  have hinner_AQ : tensorInner AStar QStar = 2 := by
    simp only [tensorInner_apply, QStar, AStar, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    norm_num
  have hinner_feas (X : Tensor3 2 2 2 ℝ) (hX : sampleProj Ω X = sampleProj Ω AStar) :
      tensorInner X QStar = 2 := by
    have hX0 (i j : Fin 2) : X 0 i j = 1 := by
      have h1 := congrFun (congrFun (congrFun hX 0) i) j
      simpa [sampleProj, Ω, AStar] using h1
    rw [← hinner_AQ]
    simp only [tensorInner_apply, QStar, AStar, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    simp [hX0]
  have hspec_Q : tensorSpectralNorm QStar ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [tensorSpectralNorm, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg x)
    change ‖Matrix.toEuclideanLin (bcirc QStar) x‖ ^ 2 ≤ ‖x‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hmul_app (a : Fin 2 × Fin 2) :
        (Matrix.toEuclideanLin (bcirc QStar) x).ofLp a =
          Matrix.mulVec (bcirc QStar) x.ofLp a := by
      simp [Matrix.toEuclideanLin, Matrix.toLin'_apply]
    have hmul_entry (k i : Fin 2) :
        Matrix.mulVec (bcirc QStar) x.ofLp (k, i) =
          (1 / 2 : ℝ) * (x.ofLp (k, 0) + x.ofLp (k, 1)) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k]
      · simp only [Fin.sum_univ_two, bcirc_apply, sub_self, QStar, AStar, Pi.smul_apply,
          Matrix.smul_apply, ↓reduceIte, Matrix.of_apply, smul_eq_mul]
        ring
      · intro s _ hs
        have hks : k - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
        simp [QStar, AStar, hks]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    simp_rw [hmul_app, Fintype.sum_prod_type, hmul_entry, Fin.sum_univ_two, Real.norm_eq_abs,
      sq_abs]
    nlinarith [sq_nonneg (x.ofLp (0, 0) - x.ofLp (0, 1)),
      sq_nonneg (x.ofLp (1, 0) - x.ofLp (1, 1))]
  have hinner_le_nn (X : Tensor3 2 2 2 ℝ) : tensorInner X QStar ≤ tensorNuclearNorm X := by
    have habs := abs_tensorInner_le_spectralNorm_mul_nuclearNorm QStar X
    have hmul : tensorSpectralNorm QStar * tensorNuclearNorm X ≤ 1 * tensorNuclearNorm X :=
      mul_le_mul_of_nonneg_right hspec_Q (tensorNuclearNorm_nonneg X)
    linarith [le_abs_self (tensorInner X QStar)]
  have hnn_A : tensorNuclearNorm AStar = 2 := by
    have hge : 2 ≤ tensorNuclearNorm AStar := by
      have h := hinner_le_nn AStar
      rw [hinner_AQ] at h
      exact h
    have hle : tensorNuclearNorm AStar ≤ 2 := by
      open scoped Matrix Matrix.Norms.Frobenius in
      let L : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
        Matrix.of fun p r ↦ if p.1 = r then (1 : ℝ) else 0
      have hLL : L * Lᵀ = bcirc AStar := by
        ext ⟨k, i⟩ ⟨s, j⟩
        simp only [Matrix.mul_apply, Matrix.transpose_apply, bcirc_apply, L, AStar,
          Matrix.of_apply, Fin.sum_univ_two]
        fin_cases k <;> fin_cases s <;> norm_num
      have hbm := Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose hLL
      have hL_sq : ‖L‖ ^ 2 = 4 := by
        rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply,
          Fintype.sum_prod_type]
        simp only [L, Matrix.of_apply, Fin.sum_univ_two]
        norm_num
      rw [tensorNuclearNorm]
      norm_num at *
      linarith
    exact le_antisymm hle hge
  have hsad_R : ∀ A' Z' W₁' W₂' : Tensor3 2 2 2 ℝ,
      sampleProj Ω A' = sampleProj Ω AStar →
      lagrangian1 1 AStar AStar 0 0 QStar 0 0 ≤ lagrangian1 1 A' Z' W₁' W₂' QStar 0 0 := by
    intro A' Z' W₁' W₂' hA'
    have hA'Q : tensorInner A' QStar = 2 := hinner_feas A' hA'
    have hZ'Q : tensorInner Z' QStar ≤ tensorNuclearNorm Z' := hinner_le_nn Z'
    have htv0 : tvSplitObj 1 (0 : Tensor3 2 2 2 ℝ) 0 = 0 := by simp [tvSplitObj]
    have htv_nonneg : 0 ≤ tvSplitObj 1 W₁' W₂' := by
      simp only [tvSplitObj, one_mul]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    simp only [lagrangian1, hnn_A, htv0, sub_self, sub_zero, tensorInner_zero_left,
      tensorInner_zero_right, tensorInner_sub_left, hA'Q, add_zero]
    linarith
  refine ⟨Ω, AStar, AStar, AStar, 0, 0, QStar, 0, 0,
    fun _ ↦ AStar, fun _ ↦ AStar, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ QStar, fun _ ↦ 0, fun _ ↦ 0,
    ?_, ?_, hM_ne, hAStar_ne, hAStar_ne, hQStar_ne,
    fun _ ↦ ⟨hAStar_ne, hAStar_ne, hQStar_ne⟩, ?_, ?_⟩
  · simp [Ω]
  · simp [Ω]
  · refine ⟨rfl, fun Q B₁ B₂ ↦ ?_, hsad_R⟩
    simp [lagrangian1, hd1_A, hd2_A]
  · intro k
    have htsvt : tsvt (1 : ℝ)⁻¹ (AStar + (1 : ℝ)⁻¹ • QStar) = AStar := by
      have harg : AStar + (1 : ℝ)⁻¹ • QStar = AStar + QStar := by simp
      rw [harg]
      let XStar : Tensor3 2 2 2 ℝ := tsvt (1 : ℝ)⁻¹ (AStar + QStar)
      have hmin := (tsvt_proximal_unique_min (by norm_num : (0 : ℝ) < (1 : ℝ)⁻¹)
        (AStar + QStar) AStar).2
      symm
      refine hmin (le_antisymm (tsvt_proximal_unique_min (by norm_num : (0 : ℝ) < (1 : ℝ)⁻¹)
        (AStar + QStar) AStar).1 ?_)
      change (1 : ℝ)⁻¹ * tensorNuclearNorm AStar +
          (1 / 2 : ℝ) * tensorFrobNorm ((AStar + QStar) - AStar) ^ 2 ≤
        (1 : ℝ)⁻¹ * tensorNuclearNorm XStar +
          (1 / 2 : ℝ) * tensorFrobNorm ((AStar + QStar) - XStar) ^ 2
      have hdiff1 : (AStar + QStar) - AStar = QStar := by abel
      have hdiff2 : (AStar + QStar) - XStar = QStar - (XStar - AStar) := by abel
      have hsq : tensorFrobNorm (QStar - (XStar - AStar)) ^ 2 =
          tensorFrobNorm QStar ^ 2 - 2 * tensorInner QStar (XStar - AStar) +
            tensorFrobNorm (XStar - AStar) ^ 2 := tensorFrobNorm_sub_sq QStar (XStar - AStar)
      have hin : tensorInner QStar (XStar - AStar) = tensorInner XStar QStar - 2 := by
        rw [tensorInner_sub_right, tensorInner_comm QStar XStar, tensorInner_comm QStar AStar,
          hinner_AQ]
      have hXQ := hinner_le_nn XStar
      have hfn := sq_nonneg (tensorFrobNorm (XStar - AStar))
      rw [hdiff1, hdiff2, hsq, hin, hnn_A]
      norm_num
      linarith
    have hw0 : wShrinkUpdate 1 1 (tensorD1_1 AStar + (1 : ℝ)⁻¹ • 0)
        (tensorD1_2 AStar + (1 : ℝ)⁻¹ • 0) = (0, 0) := by
      rw [hd1_A, hd2_A]
      ext r i j <;> simp [wShrinkUpdate, shrink2D]
    refine ⟨rfl, fun A' hA' ↦ ?_, htsvt.symm, hw0.symm, ?_, ?_, ?_⟩
    · simp only [augLagrangian1, sub_self, hd1_A, hd2_A, tensorFrobNorm_zero]
      have hs := hsad_R A' AStar 0 0 hA'
      have h1 := sq_nonneg (tensorFrobNorm (A' - AStar))
      have h2 := sq_nonneg (tensorFrobNorm (tensorD1_1 A' - 0))
      have h3 := sq_nonneg (tensorFrobNorm (tensorD1_2 A' - 0))
      linarith
    · simp
    · simp [hd1_A]
    · simp [hd2_A]

/-- **Counterexample to literal Algorithm 6 (`\label{alg:6}`, `Tensor-completion.tex:524–559,
606–619`) for Theorem 5 (`Tensor-completion.tex:756–763`)**: on `1 × 1 × 1` with `Ω = Set.univ`,
`M = 1`, `lam = β₁ = β₂ = 1`, `(M, M, 0, 0, M, 0, 0)` is a saddle point of objective `1`, yet
`\eqref{eq A1}` maps it to `0 ≠ M` and the all-zero path satisfies Algorithm 6 with value `0`. -/
theorem alg6_unconstrained_A_update_counterexample :
    let Ω : Set (Fin 1 × Fin 1 × Fin 1) := Set.univ
    let M : Tensor3 1 1 1 ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let Z0 : ℕ → Tensor3 1 1 1 ℝ := fun _ ↦ 0
    IsTnnTv1SaddlePoint Ω M 1 M M 0 0 M 0 0 ∧
      tensorNuclearNorm M + tvSplitObj 1 (0 : Tensor3 1 1 1 ℝ) 0 = 1 ∧
      solveASubproblem1 1 1 (normalRhs1 1 1 M M 0 0 0 0) = 0 ∧
      sampleProj Ω (solveASubproblem1 1 1 (normalRhs1 1 1 M M 0 0 0 0)) ≠ sampleProj Ω M ∧
      (∀ k, Z0 k = solveASubproblem1 1 1
          (normalRhs1 1 1 (Z0 k) (Z0 k) (Z0 k) (Z0 k) (Z0 k) (Z0 k)) ∧
        Z0 (k + 1) = tsvt (1 : ℝ)⁻¹ (Z0 k + (1 : ℝ)⁻¹ • Z0 k) ∧
        (Z0 (k + 1), Z0 (k + 1)) = wShrinkUpdate 1 1
          (tensorD1_1 (Z0 k) + (1 : ℝ)⁻¹ • Z0 k) (tensorD1_2 (Z0 k) + (1 : ℝ)⁻¹ • Z0 k) ∧
        Z0 (k + 1) = Z0 k + (1 : ℝ) • (Z0 k - Z0 (k + 1)) ∧
        Z0 (k + 1) = Z0 k + (1 : ℝ) • (tensorD1_1 (Z0 k) - Z0 (k + 1)) ∧
        Z0 (k + 1) = Z0 k + (1 : ℝ) • (tensorD1_2 (Z0 k) - Z0 (k + 1))) ∧
      ¬ Tendsto (fun k ↦ tensorNuclearNorm (Z0 k) + tvSplitObj 1 (Z0 k) (Z0 k)) atTop
          (nhds (tensorNuclearNorm M + tvSplitObj 1 (0 : Tensor3 1 1 1 ℝ) 0)) := by
  intro Ω M Z0
  have hnn (X : Tensor3 1 1 1 ℝ) : tensorNuclearNorm X = |X 0 0 0| := by
    have hb : bcirc X = Matrix.diagonal fun _ : Fin 1 × Fin 1 ↦ X 0 0 0 := by
      ext ⟨k, i⟩ ⟨s, j⟩; fin_cases k; fin_cases i; fin_cases s; fin_cases j; simp
    simp [tensorNuclearNorm, hb, Matrix.nuclearNorm_diagonal]
  have hd1 (X : Tensor3 1 1 1 ℝ) : tensorD1_1 X = 0 := by
    ext r i j; simp only [tensorD1_1, mul_diffMat1Right_apply, Pi.zero_apply, Matrix.zero_apply]
    rw [Subsingleton.elim (j + 1) j, sub_self]
  have hd2 (X : Tensor3 1 1 1 ℝ) : tensorD1_2 X = 0 := by
    ext r i j; simp only [tensorD1_2, diffMat1Left_mul_apply, Pi.zero_apply, Matrix.zero_apply]
    rw [Subsingleton.elim (i + 1) i, sub_self]
  have hsolve0 : solveASubproblem1 1 1 (0 : Tensor3 1 1 1 ℝ) = 0 :=
    ((solveASubproblem1_spec zero_lt_one zero_le_one 0).2 0
      (by ext r i j; simp [normalOp1, hd1, hd2, tensorD1_1_adj, tensorD1_2_adj])).symm
  have hrhs (X : Tensor3 1 1 1 ℝ) : normalRhs1 1 1 X X 0 0 0 0 = 0 := by
    ext r i j; simp [normalRhs1, tensorD1_2_adj]
  have htv0 : tvSplitObj 1 (0 : Tensor3 1 1 1 ℝ) 0 = 0 := by simp [tvSplitObj]
  have htsvt0 : tsvt (1 : ℝ) (0 : Tensor3 1 1 1 ℝ) = 0 := by
    have h := tsvt_proximal_unique_min (zero_lt_one : (0 : ℝ) < 1) (0 : Tensor3 1 1 1 ℝ) 0
    refine (h.2 (le_antisymm h.1 ?_)).symm
    have h0 : tensorNuclearNorm (0 : Tensor3 1 1 1 ℝ) = 0 := by simp [hnn]
    rw [h0, sub_self, tensorFrobNorm_zero]
    nlinarith [tensorNuclearNorm_nonneg (tsvt (1 : ℝ) (0 : Tensor3 1 1 1 ℝ)),
      sq_nonneg (tensorFrobNorm ((0 : Tensor3 1 1 1 ℝ) - tsvt (1 : ℝ) 0))]
  refine ⟨⟨rfl, fun Q B₁ B₂ ↦ by simp [lagrangian1, hd1, hd2],
    fun A' Z' W₁' W₂' h ↦ ?_⟩, by simp [hnn, htv0, M], by rw [hrhs M, hsolve0], fun h ↦ by
      rw [hrhs M, hsolve0] at h
      simpa [sampleProj, Ω, M] using congrFun (congrFun (congrFun h 0) 0) 0,
    fun _ ↦ ⟨by simp [Z0, hrhs, hsolve0], by simp [Z0, htsvt0],
      by ext r i j <;> simp [Z0, hd1, hd2, wShrinkUpdate, shrink2D],
      by simp [Z0], by simp [Z0, hd1], by simp [Z0, hd2]⟩,
    fun ht ↦ by simp [Z0, hnn, htv0, M] at ht⟩
  have hA0 : A' 0 0 0 = 1 := by
    simpa [sampleProj, Ω, M] using congrFun (congrFun (congrFun h 0) 0) 0
  have htv : 0 ≤ tvSplitObj 1 W₁' W₂' := by
    simp only [tvSplitObj, one_mul, Fin.sum_univ_one]; exact Real.sqrt_nonneg _
  simp only [lagrangian1, hnn, htv0, sub_self, tensorInner_apply, Fin.sum_univ_one,
    Pi.sub_apply, Matrix.sub_apply, Pi.zero_apply, Matrix.zero_apply, M, Matrix.of_apply,
    abs_one, hA0, mul_one, mul_zero, add_zero]
  linarith [le_abs_self (Z' 0 0 0)]

end NonVacuity

end Papers.arxiv_2102_10393
