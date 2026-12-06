module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Alejandro Carderera, and
   Sebastian Pokutta, "FrankWolfe.jl: A high-performance and flexible toolbox for Frank-Wolfe
   algorithms and Conditional Gradients", arXiv:2104.06675 (2021-04-14),
   https://arxiv.org/abs/2104.06675. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2104_06675.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.List.Sort

/-!
# Polytope and Norm-Ball Linear Minimization Oracles

Formalizes the finite-dimensional polytope and norm-ball feasible regions, extreme-point
characterizations, and closed-form Linear Minimization Oracles (LMOs) described in Sections 3.1,
4.1, 4.3, 4.4, and 4.5 of Besançon, Carderera, and Pokutta (*FrankWolfe.jl*,
`main.tex`):

1. **$\ell_p$-norm balls (Section 3.1)**: `Metric.closedBall (0 : PiLp p (fun _ : Fin d ↦ ℝ)) r`
   for `1 ≤ p ≤ ∞`, convexity, compactness, and closed-form Hölder-dual LMOs for `1 < p < ∞` and
   `p = ∞`.
2. **$\ell_1$-norm ball (Sections 3.1 & 4.1)**: `Optimization.l1Ball r` on
   `EuclideanSpace ℝ (Fin d)`, compactness, exact extreme-point characterization
   `{ (s * r) • single i 1 | s ∈ {±1}, i : Fin d }` for `0 < r` and `0 < d`, and closed-form
   1-sparse LMO `l1BallLMO`.
3. **Scaled probability simplex (Sections 4.3 & 4.4)**: `scaledSimplex d r` (bridged to
   `Optimization.stdSimplex` at `r = 1`), convexity, compactness, extreme-point characterization
   `{ r • single i 1 | i : Fin d }` for `0 < d`, and closed-form vertex LMO `simplexLMO`.
4. **$K$-sparse polytope (Section 3.1)**: `kSparsePolytope d K τ`, convexity, compactness,
   convex-hull characterization via `K`-sparse `{±τ, 0}` vectors, and closed-form top-`K`
   thresholding LMO `kSparseLMO`.
5. **Birkhoff polytope (Sections 3.1 & 4.5)**: `doublyStochastic ℝ (Fin n)` under the Frobenius
   inner product (`TauCeti.Analysis.Matrix.Frobenius`), compactness, exact `n`-entry support of
   every permutation extreme point, and equivalence between the Birkhoff LMO and minimum-weight
   permutation assignment.

## Main declarations

- `Papers.arxiv_2104_06675.lpBall`, `Papers.arxiv_2104_06675.convex_lpBall`,
  `Papers.arxiv_2104_06675.isCompact_lpBall`, `Papers.arxiv_2104_06675.lpDualNorm`,
  `Papers.arxiv_2104_06675.lpBallLMO`, `Papers.arxiv_2104_06675.lpBallLMO_mem`,
  `Papers.arxiv_2104_06675.lpBallLMO_isMin`, `Papers.arxiv_2104_06675.linfBallLMO`,
  `Papers.arxiv_2104_06675.linfBallLMO_mem`, `Papers.arxiv_2104_06675.linfBallLMO_isMin`.
- `Papers.arxiv_2104_06675.isCompact_l1Ball`, `Papers.arxiv_2104_06675.l1Ball_nonempty`,
  `Papers.arxiv_2104_06675.extremePoints_l1Ball_eq`, `Papers.arxiv_2104_06675.l1BallLMO`,
  `Papers.arxiv_2104_06675.isLinearMin_l1BallLMO`,
  `Papers.arxiv_2104_06675.l1BallLMO_mem_extremePoints`,
  `Papers.arxiv_2104_06675.card_support_l1BallLMO_eq_one`.
- `Papers.arxiv_2104_06675.scaledSimplex`,
  `Papers.arxiv_2104_06675.scaledSimplex_one_eq_stdSimplex`,
  `Papers.arxiv_2104_06675.convex_scaledSimplex`,
  `Papers.arxiv_2104_06675.isCompact_scaledSimplex`,
  `Papers.arxiv_2104_06675.scaledSimplex_nonempty`,
  `Papers.arxiv_2104_06675.extremePoints_scaledSimplex_eq`,
  `Papers.arxiv_2104_06675.simplexLMO`, `Papers.arxiv_2104_06675.isLinearMin_simplexLMO`,
  `Papers.arxiv_2104_06675.simplexLMO_mem_extremePoints`.
- `Papers.arxiv_2104_06675.kSparsePolytope`, `Papers.arxiv_2104_06675.convex_kSparsePolytope`,
  `Papers.arxiv_2104_06675.isCompact_kSparsePolytope`,
  `Papers.arxiv_2104_06675.kSparseTopIndices`, `Papers.arxiv_2104_06675.kSparseLMO`,
  `Papers.arxiv_2104_06675.isLinearMin_kSparseLMO`,
  `Papers.arxiv_2104_06675.card_support_kSparseLMO_le`,
  `Papers.arxiv_2104_06675.kSparsePolytope_eq_convexHull`.
- `Papers.arxiv_2104_06675.isCompact_doublyStochastic`,
  `Papers.arxiv_2104_06675.card_support_permMatrix`,
  `Papers.arxiv_2104_06675.frobenius_inner_permMatrix`,
  `Papers.arxiv_2104_06675.isLinearMin_doublyStochastic_permMatrix_iff`,
  `Papers.arxiv_2104_06675.exists_perm_isLinearMin_doublyStochastic`.

## Source correspondence

- Section 3.1 (`main.tex`, lines 296–303): `lpBall`, `l1Ball`, `kSparsePolytope`,
  `doublyStochastic` (`isCompact_doublyStochastic`, `card_support_permMatrix`).
- Section 4.1 (`main.tex`, lines 378–381): `extremePoints_l1Ball_eq`, `l1BallLMO`,
  `isLinearMin_l1BallLMO`, `card_support_l1BallLMO_eq_one`.
- Sections 4.3–4.4 (`main.tex`, lines 469–473, 498–500): `scaledSimplex`, `simplexLMO`,
  `isLinearMin_simplexLMO`, `extremePoints_scaledSimplex_eq`.
- Section 4.5 (`main.tex`, lines 520–525): `card_support_permMatrix`,
  `isLinearMin_doublyStochastic_permMatrix_iff`, `exists_perm_isLinearMin_doublyStochastic`.
-/

public section

open Finset Set
open scoped InnerProductSpace ENNReal NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2104_06675

section LpBalls

/-- Closed $\ell_p$-norm ball of radius `r` in `PiLp p (fun _ : Fin d ↦ ℝ)` (`1 ≤ p ≤ ∞`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lpBall (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    Set (PiLp p (fun _ : Fin d ↦ ℝ)) :=
  Metric.closedBall (0 : PiLp p (fun _ : Fin d ↦ ℝ)) r

/-- Definitional unfolding of `lpBall`. -/
theorem lpBall_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    lpBall d p r = Metric.closedBall (0 : PiLp p (fun _ : Fin d ↦ ℝ)) r := rfl

@[simp, grind =]
theorem mem_lpBall_iff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ}
    {x : PiLp p (fun _ : Fin d ↦ ℝ)} : x ∈ lpBall d p r ↔ ‖x‖ ≤ r := by
  simp [lpBall_def]

/-- Every $\ell_p$-norm ball (`1 ≤ p ≤ ∞`) is convex. -/
theorem convex_lpBall (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    Convex ℝ (lpBall d p r) :=
  convex_closedBall (0 : PiLp p (fun _ : Fin d ↦ ℝ)) r

/-- Every $\ell_p$-norm ball (`1 ≤ p ≤ ∞`) is compact in finite dimension. -/
theorem isCompact_lpBall (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    IsCompact (lpBall d p r) :=
  isCompact_closedBall (0 : PiLp p (fun _ : Fin d ↦ ℝ)) r

/-- Discrete $\ell_q$ dual norm `(∑ i, |c i| ^ q) ^ (1 / q)` on `Fin d → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lpDualNorm {d : ℕ} (q : ℝ) (c : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, |c i| ^ q) ^ (1 / q)

/-- Definitional unfolding of `lpDualNorm`. -/
theorem lpDualNorm_def {d : ℕ} (q : ℝ) (c : Fin d → ℝ) :
    lpDualNorm q c = (∑ i : Fin d, |c i| ^ q) ^ (1 / q) := rfl

private lemma lpDualNorm_nonneg {d : ℕ} (q : ℝ) (c : Fin d → ℝ) : 0 ≤ lpDualNorm q c := by
  rw [lpDualNorm_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Closed-form LMO solution over the finite-dimensional $\ell_p$-ball (`1 < p < ∞`) with Hölder
conjugate `q`: returns `-(r * (|c i| ^ (q - 1) / ‖c‖_q ^ (q - 1)) * realSign(c i))` when
`‖c‖_q > 0` and `0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def lpBallLMO {d : ℕ} (p q : ℝ) (r : ℝ) (c : Fin d → ℝ) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal p) fun i ↦
    if lpDualNorm q c = 0 then 0
    else -(r * (|c i| ^ (q - 1) / (lpDualNorm q c) ^ (q - 1)) * Optimization.realSign (c i))

private lemma lpBall_norm_eq_sum {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (x : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    ‖x‖ = (∑ i : Fin d, |x i| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]
    linarith
  rw [PiLp.norm_eq_sum hp_pos]
  simp [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]

/-- Feasibility of `lpBallLMO` in `lpBall d (ENNReal.ofReal p) r` for `r ≥ 0` and Hölder
conjugate exponents `p.HolderConjugate q`. -/
theorem lpBallLMO_mem {d : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q) {r : ℝ} (hr : 0 ≤ r)
    (c : Fin d → ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le⟩
    lpBallLMO p q r c ∈ lpBall d (ENNReal.ofReal p) r := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le⟩
  rw [mem_lpBall_iff, lpBall_norm_eq_sum hpq.lt.le]
  by_cases hc : lpDualNorm q c = 0
  · simp only [lpBallLMO, hc, ↓reduceIte, PiLp.toLp_apply, abs_zero]
    have hp0 : p ≠ 0 := hpq.ne_zero
    simp only [Real.zero_rpow hp0, Finset.sum_const_zero, Real.zero_rpow (one_div_ne_zero hp0)]
    exact hr
  · have hnorm_pos : 0 < lpDualNorm q c := lt_of_le_of_ne (lpDualNorm_nonneg q c) (Ne.symm hc)
    have hq_pos : 0 < q := hpq.symm.pos
    have hp_pos : 0 < p := hpq.pos
    have hpq_mul : p * (q - 1) = q := by
      have hinv := hpq.inv_add_inv_eq_one
      field_simp at hinv ⊢
      linarith
    have hnorm_pow_q : (lpDualNorm q c) ^ q = ∑ i : Fin d, |c i| ^ q := by
      rw [lpDualNorm_def,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hsum_eq : ∑ i : Fin d, |lpBallLMO p q r c i| ^ p = r ^ p := by
      have hterm (i : Fin d) : |lpBallLMO p q r c i| ^ p =
          (r ^ p / (lpDualNorm q c) ^ q) * |c i| ^ q := by
        simp only [lpBallLMO, hc, ↓reduceIte, PiLp.toLp_apply, abs_neg]
        by_cases hci : c i = 0
        · have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hpq.symm.lt.ne'
          simp [hci, Real.zero_rpow hqm1, Real.zero_rpow hp_pos.ne', Real.zero_rpow hq_pos.ne']
        · have hsign : |Optimization.realSign (c i)| = 1 :=
            Optimization.abs_realSign_of_ne_zero hci
          have hdiv_nn : 0 ≤ |c i| ^ (q - 1) / (lpDualNorm q c) ^ (q - 1) :=
            div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hnorm_pos.le _)
          rw [abs_mul, abs_mul, hsign, mul_one, abs_of_nonneg hr, abs_of_nonneg hdiv_nn,
            Real.mul_rpow hr hdiv_nn,
            Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hnorm_pos.le _),
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hnorm_pos.le,
            mul_comm (q - 1) p, hpq_mul]
          ring
      simp_rw [hterm, ← Finset.mul_sum, ← hnorm_pow_q]
      field_simp [hnorm_pos.ne']
    rw [hsum_eq, ← Real.rpow_mul hr, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Exact linear minimization optimality of `lpBallLMO p q r c` over
`lpBall d (ENNReal.ofReal p) r`: lies in the ball (`0 ≤ r`) and achieves
`∑ i, c i * v i = -r * lpDualNorm q c ≤ ∑ i, c i * x i` for every `x` in the ball. -/
theorem lpBallLMO_isMin {d : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q) {r : ℝ} (hr : 0 ≤ r)
    (c : Fin d → ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le⟩
    lpBallLMO p q r c ∈ lpBall d (ENNReal.ofReal p) r ∧
      (∑ i : Fin d, c i * lpBallLMO p q r c i = -r * lpDualNorm q c) ∧
      ∀ x ∈ lpBall d (ENNReal.ofReal p) r,
        ∑ i : Fin d, c i * lpBallLMO p q r c i ≤ ∑ i : Fin d, c i * x i := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le⟩
  have hq_pos : 0 < q := hpq.symm.pos
  have hval : ∑ i : Fin d, c i * lpBallLMO p q r c i = -r * lpDualNorm q c := by
    by_cases hc : lpDualNorm q c = 0
    · simp [lpBallLMO, hc]
    · have hnorm_pos : 0 < lpDualNorm q c := lt_of_le_of_ne (lpDualNorm_nonneg q c) (Ne.symm hc)
      have hnorm_pow_q : (lpDualNorm q c) ^ q = ∑ i : Fin d, |c i| ^ q := by
        rw [lpDualNorm_def,
          ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hterm (i : Fin d) : c i * lpBallLMO p q r c i =
          -(r / (lpDualNorm q c) ^ (q - 1)) * |c i| ^ q := by
        simp only [lpBallLMO, hc, ↓reduceIte, PiLp.toLp_apply, mul_neg]
        by_cases hci : c i = 0
        · simp [hci, Real.zero_rpow hq_pos.ne']
        · have hcsign : c i * Optimization.realSign (c i) = |c i| := by
            rw [mul_comm, Optimization.realSign_mul_self]
          have hpow : |c i| ^ (q - 1) * |c i| = |c i| ^ q := by
            have hpos_ci : 0 < |c i| := abs_pos.mpr hci
            calc |c i| ^ (q - 1) * |c i| = |c i| ^ (q - 1) * |c i| ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
              _ = |c i| ^ (q - 1 + 1) := (Real.rpow_add hpos_ci _ _).symm
              _ = |c i| ^ q := by ring_nf
          calc -(c i * (r * (|c i| ^ (q - 1) / lpDualNorm q c ^ (q - 1)) *
                Optimization.realSign (c i)))
              = -(r / lpDualNorm q c ^ (q - 1)) *
                  (|c i| ^ (q - 1) * (c i * Optimization.realSign (c i))) := by ring
            _ = -(r / lpDualNorm q c ^ (q - 1)) * |c i| ^ q := by rw [hcsign, hpow]
      simp_rw [hterm, ← Finset.mul_sum, ← hnorm_pow_q]
      have hq_split : lpDualNorm q c ^ q = lpDualNorm q c ^ (q - 1) * lpDualNorm q c := by
        calc lpDualNorm q c ^ q
            = lpDualNorm q c ^ ((q - 1) + 1) := by congr 1; ring
          _ = lpDualNorm q c ^ (q - 1) * lpDualNorm q c := by
              rw [Real.rpow_add hnorm_pos, Real.rpow_one]
      rw [hq_split]
      field_simp [hnorm_pos.ne', (Real.rpow_pos_of_pos hnorm_pos _).ne']
  refine ⟨lpBallLMO_mem hpq hr c, hval, fun x hx ↦ ?_⟩
  rw [hval]
  rw [mem_lpBall_iff, lpBall_norm_eq_sum hpq.lt.le] at hx
  have hholder : ∑ i : Fin d, |c i| * |x i| ≤
      (∑ i : Fin d, |c i| ^ q) ^ (1 / q) * (∑ i : Fin d, |x i| ^ p) ^ (1 / p) := by
    have h0 := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d))
      (fun i ↦ |c i|) (fun i ↦ |x i|) hpq.symm
    simpa [abs_abs] using h0
  have hle_abs : -(∑ i : Fin d, c i * x i) ≤ ∑ i : Fin d, |c i| * |x i| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← abs_mul]
    exact neg_le_abs _
  have hr_mul : lpDualNorm q c * (∑ i : Fin d, |x i| ^ p) ^ (1 / p) ≤ lpDualNorm q c * r :=
    mul_le_mul_of_nonneg_left hx (lpDualNorm_nonneg q c)
  rw [← lpDualNorm_def] at hholder
  linarith

/-- Closed-form LMO solution over the $\ell_\infty$-ball `lpBall d ⊤ r`. -/
@[nolint defsWithUnderscore]
noncomputable def linfBallLMO {d : ℕ} (r : ℝ) (c : Fin d → ℝ) :
    PiLp ⊤ (fun _ : Fin d ↦ ℝ) :=
  WithLp.toLp ⊤ fun i ↦ -(r * Optimization.realSign (c i))

/-- Feasibility of `linfBallLMO r c` in `lpBall d ⊤ r` (`0 ≤ r`). -/
theorem linfBallLMO_mem {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (c : Fin d → ℝ) :
    linfBallLMO r c ∈ lpBall d ⊤ r := by
  rw [mem_lpBall_iff, PiLp.norm_eq_ciSup]
  rcases isEmpty_or_nonempty (Fin d) with hem | hne
  · simp [hr]
  · refine ciSup_le fun i ↦ ?_
    simp only [linfBallLMO, PiLp.toLp_apply, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr (Optimization.abs_realSign_le_one (c i))

/-- Exact linear minimization optimality of `linfBallLMO r c` over `lpBall d ⊤ r` (`0 ≤ r`). -/
theorem linfBallLMO_isMin {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (c : Fin d → ℝ) :
    linfBallLMO r c ∈ lpBall d ⊤ r ∧
      (∑ i : Fin d, c i * linfBallLMO r c i = -r * ∑ i : Fin d, |c i|) ∧
      ∀ x ∈ lpBall d ⊤ r,
        ∑ i : Fin d, c i * linfBallLMO r c i ≤ ∑ i : Fin d, c i * x i := by
  have hval : ∑ i : Fin d, c i * linfBallLMO r c i = -r * ∑ i : Fin d, |c i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [linfBallLMO, PiLp.toLp_apply]
    calc c i * -(r * Optimization.realSign (c i))
        = -r * (Optimization.realSign (c i) * c i) := by ring
      _ = -r * |c i| := by rw [Optimization.realSign_mul_self]
  refine ⟨linfBallLMO_mem hr c, hval, fun x hx ↦ ?_⟩
  rw [hval]
  rw [mem_lpBall_iff, PiLp.norm_eq_ciSup] at hx
  have hcoord : ∀ i : Fin d, |x i| ≤ r := by
    intro i
    have hbdd : BddAbove (Set.range fun j : Fin d ↦ ‖x j‖) := (Set.finite_range _).bddAbove
    exact (le_ciSup hbdd i).trans hx
  have hsum : -(∑ i : Fin d, c i * x i) ≤ r * ∑ i : Fin d, |c i| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc -(c i * x i) ≤ |c i * x i| := neg_le_abs _
      _ = |c i| * |x i| := abs_mul _ _
      _ ≤ |c i| * r := mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
      _ = r * |c i| := mul_comm _ _
  linarith

end LpBalls

section L1Ball

private lemma sum_sq_le_sq_sum_abs {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, |x i|) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, add_sq]
    have ht : 0 ≤ ∑ i ∈ t, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [abs_nonneg (x a), sq_abs (x a)]

/-- The finite-dimensional closed $\ell_1$-ball `Optimization.l1Ball r` is compact. -/
theorem isCompact_l1Ball (d : ℕ) (r : ℝ) :
    IsCompact (Optimization.l1Ball (d := Fin d) r) := by
  have hsub : Optimization.l1Ball (d := Fin d) r ⊆ Metric.closedBall 0 (max r 0) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin d, |x i|) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact sum_sq_le_sq_sum_abs Finset.univ x
    have hnorm : ‖x‖ ≤ ∑ i : Fin d, |x i| :=
      le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact hnorm.trans ((Optimization.mem_l1Ball_iff.1 hx).trans (le_max_left r 0))
  exact (isCompact_closedBall 0 (max r 0)).of_isClosed_subset
    (Optimization.isClosed_l1Ball (d := Fin d) r) hsub

/-- Nonemptiness of `Optimization.l1Ball r` when `0 ≤ r`. -/
theorem l1Ball_nonempty (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (Optimization.l1Ball (d := Fin d) r).Nonempty :=
  ⟨0, by simp [Optimization.mem_l1Ball_iff, hr]⟩

private lemma signedSingle_mem_l1Ball {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (i : Fin d)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (s * r) • EuclideanSpace.single i (1 : ℝ) ∈ Optimization.l1Ball (d := Fin d) r := by
  rw [Optimization.mem_l1Ball_iff]
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  have hsum : ∑ j : Fin d, |s * r * ite (j = i) (1 : ℝ) 0| = r := by
    rw [Finset.sum_eq_single i]
    · simp [hsabs, abs_of_nonneg hr]
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  linarith

/-- Exact characterization of the extreme points of `Optimization.l1Ball r` (`0 < r`, `0 < d`)
in `EuclideanSpace ℝ (Fin d)` as the `2 * d` signed basis vectors `(±r) • single i 1`. -/
theorem extremePoints_l1Ball_eq {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r) :
    (Optimization.l1Ball (d := Fin d) r).extremePoints ℝ =
      {v | ∃ (i : Fin d) (s : ℝ), (s = 1 ∨ s = -1) ∧
        v = (s * r) • EuclideanSpace.single i 1} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv
    have hv_mem : v ∈ Optimization.l1Ball (d := Fin d) r := extremePoints_subset hv
    have hsum_le : ∑ i : Fin d, |v i| ≤ r := Optimization.mem_l1Ball_iff.1 hv_mem
    have hv_ne : v ≠ 0 := by
      intro h0
      subst h0
      have hmem1 := signedSingle_mem_l1Ball hr.le (0 : Fin d) (Or.inl rfl)
      have hmem2 := signedSingle_mem_l1Ball hr.le (0 : Fin d) (Or.inr rfl)
      have hmid : (0 : EuclideanSpace ℝ (Fin d)) ∈
          openSegment ℝ ((1 * r) • EuclideanSpace.single (0 : Fin d) (1 : ℝ))
            ((-1 * r) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        module
      have heq := hv.2 hmem1 hmem2 hmid
      have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x 0) heq
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        ↓reduceIte, mul_one, one_mul, PiLp.zero_apply] at hc0
      linarith
    have hsum_pos : 0 < ∑ i : Fin d, |v i| := by
      by_contra hle
      have h0 : ∑ i : Fin d, |v i| = 0 :=
        le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hz : v = 0 := by
        ext i
        exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1 h0
          i (Finset.mem_univ i))
      exact hv_ne hz
    have hsum_eq : ∑ i : Fin d, |v i| = r := by
      refine le_antisymm hsum_le ?_
      by_contra hlt
      push Not at hlt
      set S := ∑ i : Fin d, |v i|
      have hS_lt : S < r := hlt
      have hx_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Optimization.l1Ball r := by
        simp [Optimization.mem_l1Ball_iff, hr.le]
      have hy_mem : (r / S) • v ∈ Optimization.l1Ball r := by
        rw [Optimization.mem_l1Ball_iff]
        have hrS : 0 ≤ r / S := div_nonneg hr.le hsum_pos.le
        simp_rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hrS, ← Finset.mul_sum]
        rw [show ∑ i : Fin d, |v i| = S from rfl, div_mul_cancel₀ r hsum_pos.ne']
      have hseg : v ∈ openSegment ℝ (0 : EuclideanSpace ℝ (Fin d)) ((r / S) • v) := by
        refine ⟨1 - S / r, S / r, sub_pos.2 ((div_lt_one hr).2 hS_lt), div_pos hsum_pos hr,
          by ring, ?_⟩
        have hc : (S / r) * (r / S) = 1 := by field_simp [hr.ne', hsum_pos.ne']
        rw [smul_zero, zero_add, smul_smul, hc, one_smul]
      have heq := hv.2 hx_mem hy_mem hseg
      exact hv_ne heq.symm
    have hsupp_one : ∃ i : Fin d, ∀ j : Fin d, j ≠ i → v j = 0 := by
      obtain ⟨i, hi_ne⟩ : ∃ i : Fin d, v i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv_ne (by ext i; exact hall i)
      refine ⟨i, fun j hj ↦ ?_⟩
      by_contra hj_ne
      have hi_pos : 0 < |v i| := abs_pos.2 hi_ne
      have hj_pos : 0 < |v j| := abs_pos.2 hj_ne
      have hi_lt : |v i| < r := by
        have hle1 : |v j| ≤ ∑ k ∈ Finset.univ.erase i, |v k| :=
          Finset.single_le_sum (f := fun k : Fin d ↦ |v k|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
        have hsp := Finset.add_sum_erase Finset.univ (fun k : Fin d ↦ |v k|) (Finset.mem_univ i)
        linarith
      let t : ℝ := |v i| / r
      have ht_pos : 0 < t := div_pos hi_pos hr
      have ht_lt : t < 1 := (div_lt_one hr).2 hi_lt
      let x : EuclideanSpace ℝ (Fin d) :=
        (Optimization.realSign (v i) * r) • EuclideanSpace.single i 1
      let y : EuclideanSpace ℝ (Fin d) :=
        (r / (r - |v i|)) • (v - (v i) • EuclideanSpace.single i 1)
      have hx_mem : x ∈ Optimization.l1Ball r :=
        signedSingle_mem_l1Ball hr.le i (by
          rcases lt_or_gt_of_ne hi_ne with h | h
          · exact Or.inr (by simp [Optimization.realSign_apply, h, h.not_gt])
          · exact Or.inl (by simp [Optimization.realSign_apply, h]))
      have hy_mem : y ∈ Optimization.l1Ball r := by
        rw [Optimization.mem_l1Ball_iff]
        have hr_sub : 0 < r - |v i| := sub_pos.2 hi_lt
        have hcoef : 0 ≤ r / (r - |v i|) := div_nonneg hr.le hr_sub.le
        have hsum_rest : ∑ k : Fin d, |v k - v i * if k = i then 1 else 0| = r - |v i| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hi0 : |v i - v i * (if i = i then (1 : ℝ) else 0)| = 0 := by simp
          rw [hi0, zero_add]
          have hrest : ∑ k ∈ Finset.univ.erase i, |v k - v i * (if k = i then (1 : ℝ) else 0)| =
              ∑ k ∈ Finset.univ.erase i, |v k| := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hki : k ≠ i := (Finset.mem_erase.1 hk).1
            simp [hki]
          rw [hrest]
          have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ |v k|) (Finset.mem_univ i)
          linarith
        simp_rw [y, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply, abs_mul, abs_of_nonneg hcoef,
          ← Finset.mul_sum]
        rw [hsum_rest, div_mul_cancel₀ r hr_sub.ne']
      have hseg : v ∈ openSegment ℝ x y := by
        refine ⟨t, 1 - t, ht_pos, sub_pos.2 ht_lt, add_sub_cancel t 1, ?_⟩
        have hxpart : t • x = v i • EuclideanSpace.single i (1 : ℝ) := by
          simp only [x, smul_smul, t]
          congr 1
          calc (|v i| / r) * (Optimization.realSign (v i) * r)
              = Optimization.realSign (v i) * |v i| := by field_simp [hr.ne']
            _ = v i := Optimization.realSign_mul_abs (v i)
        have hypart : (1 - t) • y = v - v i • EuclideanSpace.single i (1 : ℝ) := by
          simp only [y, smul_smul, t]
          have h1mt : (1 - |v i| / r) * (r / (r - |v i|)) = 1 := by
            have hr_sub : r - |v i| ≠ 0 := (sub_pos.2 hi_lt).ne'
            field_simp [hr.ne', hr_sub]
          rw [h1mt, one_smul]
        rw [hxpart, hypart]
        abel
      have heq := hv.2 hx_mem hy_mem hseg
      have hxj := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) heq
      simp only [x, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        hj, ↓reduceIte, mul_zero] at hxj
      exact hj_ne hxj.symm
    obtain ⟨i, hi⟩ := hsupp_one
    have hvi_abs : |v i| = r := by
      have hsum_single := Finset.add_sum_erase Finset.univ (fun k ↦ |v k|) (Finset.mem_univ i)
      have hrest : ∑ k ∈ Finset.univ.erase i, |v k| = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hi k (Finset.mem_erase.1 hk).1, abs_zero]
      linarith
    have hvi_ne : v i ≠ 0 := by intro h0; rw [h0, abs_zero] at hvi_abs; linarith
    refine ⟨i, Optimization.realSign (v i), ?_, ?_⟩
    · rcases lt_or_gt_of_ne hvi_ne with h | h
      · exact Or.inr (by simp [Optimization.realSign_apply, h, h.not_gt])
      · exact Or.inl (by simp [Optimization.realSign_apply, h])
    · ext k
      by_cases hki : k = i
      · subst hki
        simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
          ↓reduceIte, mul_one]
        rw [← hvi_abs, Optimization.realSign_mul_abs]
      · simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
          hki, ↓reduceIte, mul_zero, hi k hki]
  · rintro ⟨i, s, hs, rfl⟩
    refine mem_extremePoints_iff_left.2 ⟨signedSingle_mem_l1Ball hr.le i hs, ?_⟩
    intro x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩
    have hx_sum : ∑ j : Fin d, |x j| ≤ r := Optimization.mem_l1Ball_iff.1 hx
    have hy_sum : ∑ j : Fin d, |y j| ≤ r := Optimization.mem_l1Ball_iff.1 hy
    have hcomb_i : a * x i + b * y i = s * r := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hcomb
      simpa [EuclideanSpace.single] using h
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have hxi_le : |x i| ≤ ∑ j : Fin d, |x j| :=
      Finset.single_le_sum (f := fun j : Fin d ↦ |x j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
    have hyi_le : |y i| ≤ ∑ j : Fin d, |y j| :=
      Finset.single_le_sum (f := fun j : Fin d ↦ |y j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
    have htri : r ≤ a * |x i| + b * |y i| := by
      calc r = |s * r| := by rw [abs_mul, hsabs, one_mul, abs_of_pos hr]
        _ = |a * x i + b * y i| := by rw [hcomb_i]
        _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    have hxi_eq : |x i| = r := by nlinarith [hxi_le, hyi_le, hx_sum, hy_sum]
    have hyi_eq : |y i| = r := by nlinarith [hxi_le, hyi_le, hx_sum, hy_sum]
    have hx_rest : ∑ j ∈ Finset.univ.erase i, |x j| = 0 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun j ↦ |x j|) (Finset.mem_univ i)
      have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hy_rest : ∑ j ∈ Finset.univ.erase i, |y j| = 0 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun j ↦ |y j|) (Finset.mem_univ i)
      have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, |y j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hx_i_eq : x i = s * r := by
      rcases hs with rfl | rfl <;> rcases abs_eq hr.le |>.1 hxi_eq with h1 | h2 <;>
        rcases abs_eq hr.le |>.1 hyi_eq with h3 | h4 <;> nlinarith
    ext j
    by_cases hji : j = i
    · subst hji; simpa [EuclideanSpace.single] using hx_i_eq
    · have hjx : x j = 0 := abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ abs_nonneg _).1 hx_rest j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩))
      simp [EuclideanSpace.single, hji, hjx]

/-- Closed-form 1-sparse extreme-point LMO for the $\ell_1$-ball `Optimization.l1Ball r`
(`0 < d`): selects `i* ∈ argmax_i |c i|` and returns `(-sign(c i*) * r) • single i* 1`
(taking `-r • single i* 1` when `0 ≤ c i*`). -/
@[nolint defsWithUnderscore]
noncomputable def l1BallLMO {d : ℕ} [NeZero d] (r : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let iStar := (Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |c i|)
    Finset.univ_nonempty).choose
  let sStar : ℝ := if 0 ≤ c iStar then -1 else 1
  (sStar * r) • EuclideanSpace.single iStar 1

/-- `l1BallLMO r c` is an exact LMO minimizer over `Optimization.l1Ball r` (`0 ≤ r`), attaining
`⟪c, l1BallLMO r c⟫_ℝ = -r * max_i |c i|`. -/
theorem isLinearMin_l1BallLMO {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 ≤ r)
    (c : EuclideanSpace ℝ (Fin d)) :
    IsLinearMin (Optimization.l1Ball r) c (l1BallLMO r c) := by
  classical
  let hmax := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |c i|) Finset.univ_nonempty
  set iStar := hmax.choose
  have hiStar_max : ∀ j : Fin d, |c j| ≤ |c iStar| :=
    fun j ↦ hmax.choose_spec.2 j (Finset.mem_univ j)
  set sStar : ℝ := if 0 ≤ c iStar then -1 else 1
  have hsStar : sStar = 1 ∨ sStar = -1 := by
    by_cases h : 0 ≤ c iStar <;> simp [sStar, h]
  have hmem : l1BallLMO r c ∈ Optimization.l1Ball (d := Fin d) r :=
    signedSingle_mem_l1Ball hr iStar hsStar
  have hinner_val : ⟪c, l1BallLMO r c⟫_ℝ = -r * |c iStar| := by
    change ⟪c, (sStar * r) • EuclideanSpace.single iStar (1 : ℝ)⟫_ℝ = -r * |c iStar|
    rw [inner_smul_right, real_inner_comm, EuclideanSpace.inner_single_left]
    simp only [conj_trivial, one_mul]
    by_cases h : 0 ≤ c iStar
    · simp [sStar, h, abs_of_nonneg h]
    · have hlt : c iStar < 0 := not_le.1 h
      simp [sStar, h, abs_of_neg hlt]
  refine ⟨hmem, fun x hx ↦ ?_⟩
  rw [hinner_val]
  have hx_sum : ∑ j : Fin d, |x j| ≤ r := Optimization.mem_l1Ball_iff.1 hx
  have hbound : -(⟪c, x⟫_ℝ) ≤ r * |c iStar| := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    calc -(∑ j : Fin d, x j * c j) = ∑ j : Fin d, -(x j * c j) := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ j : Fin d, |x j * c j| := Finset.sum_le_sum fun j _ ↦ neg_le_abs _
      _ = ∑ j : Fin d, |x j| * |c j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin d, |x j| * |c iStar| := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hiStar_max j) (abs_nonneg _)
      _ = (∑ j : Fin d, |x j|) * |c iStar| := (Finset.sum_mul _ _ _).symm
      _ ≤ r * |c iStar| := mul_le_mul_of_nonneg_right hx_sum (abs_nonneg _)
  linarith

/-- For `0 < r`, `l1BallLMO r c` is an extreme point of `Optimization.l1Ball r`. -/
theorem l1BallLMO_mem_extremePoints {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r)
    (c : EuclideanSpace ℝ (Fin d)) :
    l1BallLMO r c ∈ (Optimization.l1Ball r).extremePoints ℝ := by
  rw [extremePoints_l1Ball_eq hr]
  set iStar := (Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |c i|)
    Finset.univ_nonempty).choose
  set sStar : ℝ := if 0 ≤ c iStar then -1 else 1
  refine ⟨iStar, sStar, ?_, rfl⟩
  by_cases h : 0 ≤ c iStar <;> simp [sStar, h]

/-- Every output of `l1BallLMO r c` (`0 < r`) has exactly one nonzero coordinate (Section 4.1). -/
theorem card_support_l1BallLMO_eq_one {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r)
    (c : EuclideanSpace ℝ (Fin d)) :
    (Finset.univ.filter fun i : Fin d ↦ l1BallLMO r c i ≠ 0).card = 1 := by
  set iStar := (Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |c i|)
    Finset.univ_nonempty).choose
  set sStar : ℝ := if 0 ≤ c iStar then -1 else 1
  have hs0 : sStar ≠ 0 := by by_cases h : 0 ≤ c iStar <;> simp [sStar, h]
  have hfilt : (Finset.univ.filter fun i : Fin d ↦ l1BallLMO r c i ≠ 0) = {iStar} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change (sStar * r) * (EuclideanSpace.single iStar (1 : ℝ) i) ≠ 0 ↔ i = iStar
    simp only [EuclideanSpace.single, PiLp.single_apply]
    constructor
    · intro h
      by_contra hne
      simp [hne] at h
    · rintro rfl
      simp [mul_ne_zero hs0 hr.ne']
  rw [hfilt, Finset.card_singleton]

end L1Ball

section ScaledSimplex

/-- Scaled probability simplex `{x : EuclideanSpace ℝ (Fin d) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = r}`
of radius `r` (Sections 4.3 & 4.4). -/
@[expose, nolint defsWithUnderscore]
def scaledSimplex (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = r}

/-- Definitional unfolding of `scaledSimplex`. -/
theorem scaledSimplex_def (d : ℕ) (r : ℝ) :
    scaledSimplex d r = {x : EuclideanSpace ℝ (Fin d) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = r} := rfl

@[simp, grind =]
theorem mem_scaledSimplex_iff {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ scaledSimplex d r ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = r := Iff.rfl

/-- At `r = 1`, `scaledSimplex d 1` coincides with `Optimization.stdSimplex (Fin d)`. -/
theorem scaledSimplex_one_eq_stdSimplex (d : ℕ) :
    scaledSimplex d 1 = Optimization.stdSimplex (Fin d) := rfl

/-- The scaled probability simplex `scaledSimplex d r` is convex. -/
theorem convex_scaledSimplex (d : ℕ) (r : ℝ) : Convex ℝ (scaledSimplex d r) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_scaledSimplex_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2, ← add_mul, hab,
    one_mul]

/-- The scaled probability simplex `scaledSimplex d r` is compact. -/
theorem isCompact_scaledSimplex (d : ℕ) (r : ℝ) : IsCompact (scaledSimplex d r) := by
  have hsub : scaledSimplex d r ⊆ Optimization.l1Ball r := by
    intro x hx
    rw [Optimization.mem_l1Ball_iff]
    have hsum : ∑ i : Fin d, |x i| = ∑ i : Fin d, x i :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx.1 i)
    linarith [hx.2]
  have hclosed : IsClosed (scaledSimplex d r) := by
    have heq : scaledSimplex d r =
        (⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x i}) ∩
          {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, x i = r} := by
      ext x; simp [mem_scaledSimplex_iff]
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_le continuous_const
      (PiLp.continuous_apply 2 _ i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ PiLp.continuous_apply 2 _ i) continuous_const)
  exact (isCompact_l1Ball d r).of_isClosed_subset hclosed hsub

private lemma smul_single_mem_scaledSimplex {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (i : Fin d) :
    r • EuclideanSpace.single i (1 : ℝ) ∈ scaledSimplex d r := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> positivity
  · simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Nonemptiness of `scaledSimplex d r` when `0 < d` and `0 ≤ r`. -/
theorem scaledSimplex_nonempty {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 ≤ r) :
    (scaledSimplex d r).Nonempty :=
  ⟨r • EuclideanSpace.single 0 1, smul_single_mem_scaledSimplex hr 0⟩

/-- Exact extreme points of `scaledSimplex d r` (`0 ≤ r`, `0 < d`) are the `d` simplex vertices
`r • EuclideanSpace.single i 1`. -/
theorem extremePoints_scaledSimplex_eq {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 ≤ r) :
    (scaledSimplex d r).extremePoints ℝ =
      {v | ∃ i : Fin d, v = r • EuclideanSpace.single i 1} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv
    have hv_mem : v ∈ scaledSimplex d r := extremePoints_subset hv
    rcases hr.eq_or_lt with rfl | hr_pos
    · have h0 : v = 0 := by
        ext i
        have hle := Finset.single_le_sum (fun j _ ↦ hv_mem.1 j) (Finset.mem_univ i)
        simp only [PiLp.zero_apply]
        linarith [hv_mem.1 i, hv_mem.2]
      exact ⟨0, by simp [h0]⟩
    · obtain ⟨i, hi_pos⟩ : ∃ i : Fin d, 0 < v i := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ i : Fin d, v i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hv_mem.1 i)
        linarith [hv_mem.2]
      refine ⟨i, ?_⟩
      by_contra hne
      have hvi_lt : v i < r := by
        refine lt_of_le_of_ne (by
          have := Finset.single_le_sum (fun j _ ↦ hv_mem.1 j) (Finset.mem_univ i)
          linarith [hv_mem.2]) ?_
        intro heq
        apply hne
        ext j
        by_cases hji : j = i
        · subst hji; simp [heq, EuclideanSpace.single]
        · have hrest : ∑ k ∈ Finset.univ.erase i, v k = 0 := by
            have := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
            linarith [hv_mem.2]
          have hj0 : v j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hv_mem.1 k).1 hrest
            j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
          simp [hj0, EuclideanSpace.single, hji]
      let t : ℝ := v i / r
      let x : EuclideanSpace ℝ (Fin d) := r • EuclideanSpace.single i 1
      let y : EuclideanSpace ℝ (Fin d) :=
        (r / (r - v i)) • (v - v i • EuclideanSpace.single i 1)
      have hx_mem : x ∈ scaledSimplex d r := smul_single_mem_scaledSimplex hr i
      have hy_mem : y ∈ scaledSimplex d r := by
        have hcoef : 0 ≤ r / (r - v i) := div_nonneg hr (sub_nonneg.2 hvi_lt.le)
        refine ⟨fun j ↦ ?_, ?_⟩
        · simp only [y, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            EuclideanSpace.single, PiLp.single_apply]
          by_cases hji : j = i
          · subst hji; simp
          · simp only [hji, ↓reduceIte, mul_zero, sub_zero]
            exact mul_nonneg hcoef (hv_mem.1 j)
        · have hsum_rest : ∑ k : Fin d, (v k - v i * if k = i then (1 : ℝ) else 0) = r - v i := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hi0 : v i - v i * (if i = i then (1 : ℝ) else 0) = 0 := by simp
            rw [hi0, zero_add]
            have hrest : ∑ k ∈ Finset.univ.erase i,
                (v k - v i * (if k = i then (1 : ℝ) else 0)) =
                ∑ k ∈ Finset.univ.erase i, v k :=
              Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.1 hk).1]
            rw [hrest]
            have := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
            linarith [hv_mem.2]
          simp_rw [y, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            EuclideanSpace.single, PiLp.single_apply, ← Finset.mul_sum]
          rw [hsum_rest, div_mul_cancel₀ r (sub_pos.2 hvi_lt).ne']
      have hseg : v ∈ openSegment ℝ x y := by
        refine ⟨t, 1 - t, div_pos hi_pos hr_pos, sub_pos.2 ((div_lt_one hr_pos).2 hvi_lt),
          add_sub_cancel t 1, ?_⟩
        have hxpart : t • x = v i • EuclideanSpace.single i (1 : ℝ) := by
          simp only [x, smul_smul, t]
          rw [div_mul_cancel₀ _ hr_pos.ne']
        have hypart : (1 - t) • y = v - v i • EuclideanSpace.single i (1 : ℝ) := by
          simp only [y, smul_smul, t]
          have h1mt : (1 - v i / r) * (r / (r - v i)) = 1 := by
            have hr_sub : r - v i ≠ 0 := (sub_pos.2 hvi_lt).ne'
            field_simp [hr_pos.ne', hr_sub]
          rw [h1mt, one_smul]
        rw [hxpart, hypart]
        abel
      exact hne (hv.2 hx_mem hy_mem hseg).symm
  · rintro ⟨i, rfl⟩
    refine mem_extremePoints_iff_left.2 ⟨smul_single_mem_scaledSimplex hr i, ?_⟩
    intro x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩
    have hcomb_i : a * x i + b * y i = r := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hcomb
      simpa [EuclideanSpace.single] using h
    have hxi_le : x i ≤ r := by
      have := Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
      linarith [hx.2]
    have hyi_le : y i ≤ r := by
      have := Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)
      linarith [hy.2]
    have hxi_eq : x i = r := by nlinarith
    have hx_rest : ∑ j ∈ Finset.univ.erase i, x j = 0 := by
      have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
      linarith [hx.2]
    ext j
    by_cases hji : j = i
    · subst hji; simp [EuclideanSpace.single, hxi_eq]
    · have hjx : x j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hx.1 k).1 hx_rest
        j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
      simp [EuclideanSpace.single, hji, hjx]

/-- Closed-form LMO over `scaledSimplex d r` (`0 < d`): selects `i* ∈ argmin_i c i` and
returns `r • EuclideanSpace.single i* 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def simplexLMO {d : ℕ} [NeZero d] (r : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let iStar := (Finset.exists_min_image Finset.univ (fun i : Fin d ↦ c i)
    Finset.univ_nonempty).choose
  r • EuclideanSpace.single iStar 1

/-- `simplexLMO r c` is an exact LMO minimizer over `scaledSimplex d r` (`0 ≤ r`), attaining
`⟪c, simplexLMO r c⟫_ℝ = r * min_i c i`. -/
theorem isLinearMin_simplexLMO {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 ≤ r)
    (c : EuclideanSpace ℝ (Fin d)) :
    IsLinearMin (scaledSimplex d r) c (simplexLMO r c) := by
  classical
  let hmin := Finset.exists_min_image Finset.univ (fun i : Fin d ↦ c i) Finset.univ_nonempty
  set iStar := hmin.choose
  have hiStar_min : ∀ j : Fin d, c iStar ≤ c j :=
    fun j ↦ hmin.choose_spec.2 j (Finset.mem_univ j)
  refine ⟨smul_single_mem_scaledSimplex hr iStar, fun x hx ↦ ?_⟩
  have hlhs : ⟪c, simplexLMO r c⟫_ℝ = r * c iStar := by
    change ⟪c, r • EuclideanSpace.single iStar (1 : ℝ)⟫_ℝ = r * c iStar
    rw [inner_smul_right, real_inner_comm, EuclideanSpace.inner_single_left]
    simp
  have hrhs : r * c iStar ≤ ⟪c, x⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    calc r * c iStar = (∑ j : Fin d, x j) * c iStar := by rw [hx.2]
      _ = ∑ j : Fin d, x j * c iStar := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin d, x j * c j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hiStar_min j) (hx.1 j)
  linarith

/-- Every `simplexLMO r c` (`0 ≤ r`, `0 < d`) is an extreme point of `scaledSimplex d r`. -/
theorem simplexLMO_mem_extremePoints {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 ≤ r)
    (c : EuclideanSpace ℝ (Fin d)) :
    simplexLMO r c ∈ (scaledSimplex d r).extremePoints ℝ := by
  rw [extremePoints_scaledSimplex_eq hr]
  exact ⟨_, rfl⟩

end ScaledSimplex

section KSparsePolytope

/-- $K$-sparse polytope of radius `τ` in `EuclideanSpace ℝ (Fin d)`:
`{x | (∀ i, |x i| ≤ τ) ∧ ∑ i, |x i| ≤ (K : ℝ) * τ}` (Section 3.1). -/
@[expose, nolint defsWithUnderscore]
def kSparsePolytope (d K : ℕ) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i, |x i| ≤ τ) ∧ ∑ i, |x i| ≤ (K : ℝ) * τ}

/-- Definitional unfolding of `kSparsePolytope`. -/
theorem kSparsePolytope_def (d K : ℕ) (τ : ℝ) :
    kSparsePolytope d K τ =
      {x : EuclideanSpace ℝ (Fin d) | (∀ i, |x i| ≤ τ) ∧ ∑ i, |x i| ≤ (K : ℝ) * τ} := rfl

@[simp, grind =]
theorem mem_kSparsePolytope_iff {d K : ℕ} {τ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ kSparsePolytope d K τ ↔ (∀ i, |x i| ≤ τ) ∧ ∑ i, |x i| ≤ (K : ℝ) * τ := Iff.rfl

/-- The $K$-sparse polytope is convex. -/
theorem convex_kSparsePolytope (d K : ℕ) (τ : ℝ) : Convex ℝ (kSparsePolytope d K τ) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_kSparsePolytope_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * τ + b * τ := add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha)
          (mul_le_mul_of_nonneg_left (hy.1 i) hb)
      _ = τ := by rw [← add_mul, hab, one_mul]
  · calc ∑ i : Fin d, |a * x i + b * y i|
        ≤ ∑ i : Fin d, (|a * x i| + |b * y i|) := Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
      _ = a * ∑ i : Fin d, |x i| + b * ∑ i : Fin d, |y i| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (by assumption)]
      _ ≤ a * ((K : ℝ) * τ) + b * ((K : ℝ) * τ) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = (K : ℝ) * τ := by rw [← add_mul, hab, one_mul]

/-- The $K$-sparse polytope is compact. -/
theorem isCompact_kSparsePolytope (d K : ℕ) (τ : ℝ) : IsCompact (kSparsePolytope d K τ) := by
  have hsub : kSparsePolytope d K τ ⊆ Optimization.l1Ball ((K : ℝ) * τ) := fun _ hx ↦ hx.2
  have hclosed : IsClosed (kSparsePolytope d K τ) := by
    have heq : kSparsePolytope d K τ =
        (⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| ≤ τ}) ∩
          Optimization.l1Ball ((K : ℝ) * τ) := by
      ext x; simp [mem_kSparsePolytope_iff, Optimization.mem_l1Ball_iff]
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_le (PiLp.continuous_apply 2 _ i).abs
      continuous_const).inter (Optimization.isClosed_l1Ball _)
  exact (isCompact_l1Ball d ((K : ℝ) * τ)).of_isClosed_subset hclosed hsub

/-- Top-`K` coordinate index set selecting the `min K d` indices of `c` with largest `|c i|`. -/
@[nolint defsWithUnderscore]
noncomputable def kSparseTopIndices {d : ℕ} (K : ℕ)
    (c : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  ((List.finRange d).mergeSort (fun i j ↦ decide (|c j| ≤ |c i|)) |>.take K).toFinset

private lemma kSparseTopIndices_card_le {d : ℕ} (K : ℕ) (c : EuclideanSpace ℝ (Fin d)) :
    (kSparseTopIndices K c).card ≤ K := by
  unfold kSparseTopIndices
  exact (List.toFinset_card_le _).trans (List.length_take_le K _)

private lemma kSparseTopIndices_card_eq_min {d : ℕ} (K : ℕ) (c : EuclideanSpace ℝ (Fin d)) :
    (kSparseTopIndices K c).card = min K d := by
  unfold kSparseTopIndices
  have hnodup : ((List.finRange d).mergeSort (fun i j ↦ decide (|c j| ≤ |c i|))).Nodup :=
    ((List.mergeSort_perm (List.finRange d) _).nodup_iff).2 (List.nodup_finRange d)
  rw [List.toFinset_card_of_nodup hnodup.take, List.length_take, List.length_mergeSort,
    List.length_finRange]

private lemma kSparseTopIndices_abs_ge {d : ℕ} (K : ℕ) (c : EuclideanSpace ℝ (Fin d))
    {i j : Fin d} (hi : i ∈ kSparseTopIndices K c) (hj : j ∉ kSparseTopIndices K c) :
    |c j| ≤ |c i| := by
  let leFn : Fin d → Fin d → Bool := fun a b ↦ decide (|c b| ≤ |c a|)
  let L := (List.finRange d).mergeSort leFn
  have hpair : L.Pairwise (fun a b ↦ leFn a b = true) := by
    refine List.pairwise_mergeSort (le := leFn) ?_ ?_ (List.finRange d)
    · intro a b c' hab hbc
      simp only [leFn, decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab
    · intro a b
      simp only [leFn, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total |c b| |c a|
  have hi_take : i ∈ L.take K := List.mem_toFinset.1 hi
  have hj_L : j ∈ L :=
    ((List.mergeSort_perm (List.finRange d) leFn).mem_iff).2 (List.mem_finRange j)
  have hj_not_take : j ∉ L.take K := fun h ↦ hj (List.mem_toFinset.2 h)
  obtain ⟨k₁, hk₁_lt, hk₁_eq⟩ := List.mem_iff_getElem.1 hi_take
  obtain ⟨k₂, hk₂_lt, hk₂_eq⟩ := List.mem_iff_getElem.1 hj_L
  have hk₁_lt_K : k₁ < K := by
    rw [List.length_take] at hk₁_lt
    exact lt_of_lt_of_le hk₁_lt (Nat.min_le_left _ _)
  have hk₂_ge_K : K ≤ k₂ := by
    by_contra hk₂_lt_K
    push Not at hk₂_lt_K
    apply hj_not_take
    refine List.mem_iff_getElem.2 ⟨k₂, by rw [List.length_take]; omega, ?_⟩
    simpa [List.getElem_take] using hk₂_eq
  have hk₁_lt_L : k₁ < L.length := by
    rw [List.length_take] at hk₁_lt
    exact lt_of_lt_of_le hk₁_lt (Nat.min_le_right _ _)
  have hrel := List.pairwise_iff_getElem.1 hpair k₁ k₂ hk₁_lt_L hk₂_lt (by omega)
  have hi_get : L[k₁]'hk₁_lt_L = i := by simpa [List.getElem_take] using hk₁_eq
  rw [hi_get, hk₂_eq] at hrel
  simpa [leFn] using hrel

/-- Closed-form top-`K` LMO solution over `kSparsePolytope d K τ`: sets coordinate `i` to
`-(realSign (c i) * τ)` on the `min K d` indices maximizing `|c i|`, and `0` elsewhere
(using `-τ` when `c i = 0` so that active vertices lie in `{±τ, 0}`). -/
@[nolint defsWithUnderscore]
noncomputable def kSparseLMO {d : ℕ} (K : ℕ) (τ : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    if i ∈ kSparseTopIndices K c then (if 0 ≤ c i then -1 else 1) * τ else 0

/-- Every output of `kSparseLMO` has at most `K` nonzero entries. -/
theorem card_support_kSparseLMO_le {d : ℕ} (K : ℕ) (τ : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    (Finset.univ.filter fun i : Fin d ↦ kSparseLMO K τ c i ≠ 0).card ≤ K := by
  have hsub : (Finset.univ.filter fun i : Fin d ↦ kSparseLMO K τ c i ≠ 0) ⊆
      kSparseTopIndices K c := by
    intro i hi
    have hne : kSparseLMO K τ c i ≠ 0 := (Finset.mem_filter.1 hi).2
    by_contra hnot
    apply hne
    simp [kSparseLMO, hnot]
  exact (Finset.card_le_card hsub).trans (kSparseTopIndices_card_le K c)

/-- Feasibility and exact linear minimization optimality of `kSparseLMO` over
`kSparsePolytope d K τ` for `τ ≥ 0`. -/
theorem isLinearMin_kSparseLMO {d : ℕ} (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (c : EuclideanSpace ℝ (Fin d)) :
    IsLinearMin (kSparsePolytope d K τ) c (kSparseLMO K τ c) := by
  let S := kSparseTopIndices K c
  have hS_le : S.card ≤ K := kSparseTopIndices_card_le K c
  have hS_eq : S.card = min K d := kSparseTopIndices_card_eq_min K c
  have hcoord_mem (i : Fin d) : |kSparseLMO K τ c i| ≤ τ := by
    simp only [kSparseLMO, PiLp.toLp_apply]
    split_ifs with hi hci
    · simp [abs_of_nonneg hτ]
    · simp [abs_of_nonneg hτ]
    · simpa [abs_zero] using hτ
  have hmem : kSparseLMO K τ c ∈ kSparsePolytope d K τ := by
    refine ⟨hcoord_mem, ?_⟩
    calc ∑ i : Fin d, |kSparseLMO K τ c i|
        = ∑ i ∈ S, |kSparseLMO K τ c i| := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            intro i _ hiS
            have hnot : i ∉ kSparseTopIndices K c := hiS
            simp [kSparseLMO, hnot]
      _ ≤ ∑ _i ∈ S, τ := Finset.sum_le_sum fun i _ ↦ hcoord_mem i
      _ = (S.card : ℝ) * τ := by simp
      _ ≤ (K : ℝ) * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS_le) hτ
  have hinner_val : ⟪c, kSparseLMO K τ c⟫_ℝ = -τ * ∑ i ∈ S, |c i| := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hterm (i : Fin d) : kSparseLMO K τ c i * c i =
        if i ∈ S then -τ * |c i| else 0 := by
      simp only [kSparseLMO, PiLp.toLp_apply]
      change (if i ∈ S then (if 0 ≤ c i then -1 else 1) * τ else 0) * c i =
        if i ∈ S then -τ * |c i| else 0
      split_ifs with hi hci
      · rw [abs_of_nonneg hci]; ring
      · rw [abs_of_neg (not_le.1 hci)]; ring
      · ring
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.mul_sum]
  refine ⟨hmem, fun x hx ↦ ?_⟩
  rw [hinner_val]
  by_cases hK0 : K = 0
  · subst hK0
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (by simpa using hS_eq)
    have hx_sum : ∑ i : Fin d, |x i| ≤ 0 := by simpa using hx.2
    have hx0 : x = 0 := by
      ext i
      have hle := Finset.single_le_sum (f := fun j : Fin d ↦ |x j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact abs_eq_zero.1 (le_antisymm (hle.trans hx_sum) (abs_nonneg _))
    simp [hS0, hx0]
  · rcases le_or_gt d K with hdK | hKd
    · have hS_univ : S = Finset.univ :=
        Finset.eq_univ_of_card S (by simpa [min_eq_right hdK] using hS_eq)
      rw [hS_univ]
      have hneg : -(⟪c, x⟫_ℝ) ≤ τ * ∑ i : Fin d, |c i| := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc -(x i * c i) ≤ |x i * c i| := neg_le_abs _
          _ = |x i| * |c i| := abs_mul _ _
          _ ≤ τ * |c i| := mul_le_mul_of_nonneg_right (hx.1 i) (abs_nonneg _)
      linarith
    · have hS_card : S.card = K := by rw [hS_eq, min_eq_left hKd.le]
      have hS_ne : S.Nonempty := Finset.card_pos.1 (by omega)
      set θ : ℝ := S.inf' hS_ne (fun i ↦ |c i|)
      have hθ_nn : 0 ≤ θ :=
        (Finset.le_inf'_iff hS_ne _).2 fun i _ ↦ abs_nonneg _
      have hθ_le : ∀ i ∈ S, θ ≤ |c i| := fun i hi ↦ Finset.inf'_le (fun j ↦ |c j|) hi
      have hle_θ : ∀ j ∉ S, |c j| ≤ θ := fun j hj ↦
        (Finset.le_inf'_iff hS_ne _).2 fun i hi ↦ kSparseTopIndices_abs_ge K c hi hj
      have hsplit : ∑ i : Fin d, |c i| * |x i| =
          ∑ i ∈ S, (|c i| - θ) * |x i| + ∑ j ∈ Finset.univ \ S, (|c j| - θ) * |x j| +
            θ * ∑ i : Fin d, |x i| := by
        have hp1 := (Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
          (f := fun i ↦ |c i| * |x i|)).symm
        have hp2 := (Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
          (f := fun i ↦ |x i|)).symm
        have hS_split : ∑ i ∈ S, (|c i| - θ) * |x i| =
            ∑ i ∈ S, |c i| * |x i| - θ * ∑ i ∈ S, |x i| := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hC_split : ∑ j ∈ Finset.univ \ S, (|c j| - θ) * |x j| =
            ∑ j ∈ Finset.univ \ S, |c j| * |x j| - θ * ∑ j ∈ Finset.univ \ S, |x j| := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hp1, hp2, hS_split, hC_split]
        ring
      have h1 : ∑ i ∈ S, (|c i| - θ) * |x i| ≤ ∑ i ∈ S, (|c i| - θ) * τ :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hx.1 i) (sub_nonneg.2 (hθ_le i hi))
      have h2 : ∑ j ∈ Finset.univ \ S, (|c j| - θ) * |x j| ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (hle_θ j (Finset.mem_sdiff.1 hj).2)) (abs_nonneg _)
      have h3 : θ * ∑ i : Fin d, |x i| ≤ θ * ((K : ℝ) * τ) :=
        mul_le_mul_of_nonneg_left hx.2 hθ_nn
      have hrhs_eq : ∑ i ∈ S, (|c i| - θ) * τ + θ * ((K : ℝ) * τ) = τ * ∑ i ∈ S, |c i| := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS_card,
          ← Finset.sum_mul]
        ring
      have hneg : -(⟪c, x⟫_ℝ) ≤ τ * ∑ i ∈ S, |c i| := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, ← Finset.sum_neg_distrib]
        calc ∑ i : Fin d, -(x i * c i) ≤ ∑ i : Fin d, |c i| * |x i| :=
              Finset.sum_le_sum fun i _ ↦ by
                calc -(x i * c i) ≤ |x i * c i| := neg_le_abs _
                  _ = |c i| * |x i| := by rw [abs_mul, mul_comm]
          _ ≤ τ * ∑ i ∈ S, |c i| := by linarith
      linarith

/-- Convex-hull characterization of `kSparsePolytope d K τ` (`0 ≤ τ`): it equals the convex hull
of all vectors in `ℝ^d` having at most `K` nonzero entries, each equal to `±τ`. -/
theorem kSparsePolytope_eq_convexHull (d K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    kSparsePolytope d K τ =
      convexHull ℝ {v : EuclideanSpace ℝ (Fin d) |
        (∀ i, v i = 0 ∨ |v i| = τ) ∧ (Finset.univ.filter fun i ↦ v i ≠ 0).card ≤ K} := by
  let V : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | (∀ i, v i = 0 ∨ |v i| = τ) ∧ (Finset.univ.filter fun i ↦ v i ≠ 0).card ≤ K}
  have hV_sub : V ⊆ kSparsePolytope d K τ := by
    intro v hv
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases hv.1 i with h0 | hτeq
      · simp [h0, hτ]
      · exact hτeq.le
    · let supp := Finset.univ.filter (fun i : Fin d ↦ v i ≠ 0)
      calc ∑ i : Fin d, |v i| = ∑ i ∈ supp, |v i| := by
            rw [← Finset.sum_subset (Finset.subset_univ supp)]
            intro i _ hi
            have h0 : v i = 0 := by simpa [supp] using hi
            simp [h0]
        _ ≤ ∑ _i ∈ supp, τ := Finset.sum_le_sum fun i _ ↦ by
            rcases hv.1 i with h0 | hτeq
            · simp [h0, hτ]
            · exact hτeq.le
        _ = (supp.card : ℝ) * τ := by simp
        _ ≤ (K : ℝ) * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hv.2) hτ
  refine Set.Subset.antisymm ?_ (convexHull_min hV_sub (convex_kSparsePolytope d K τ))
  have hV_fin : V.Finite := by
    let choices : Fin d → Finset ℝ := fun _ ↦ {0, τ, -τ}
    have hsub : V ⊆ {v : EuclideanSpace ℝ (Fin d) | ∀ i, v i ∈ choices i} := by
      intro v hv i
      rcases hv.1 i with h0 | hτeq
      · simp [choices, h0]
      · rcases abs_eq hτ |>.1 hτeq with hpos | hneg
        · simp [choices, hpos]
        · simp [choices, hneg]
    refine Set.Finite.subset ?_ hsub
    have hpi : ({f : Fin d → ℝ | ∀ i, f i ∈ choices i} : Set (Fin d → ℝ)).Finite :=
      Set.Finite.pi' fun _ ↦ Finset.finite_toSet _
    exact (hpi.image (WithLp.toLp 2)).subset fun v hv ↦
      ⟨v.ofLp, hv, by ext i; rfl⟩
  have hcomp : IsCompact (convexHull ℝ V) := hV_fin.isCompact_convexHull (𝕜 := ℝ)
  intro x hx
  by_contra hx_not
  obtain ⟨ℓ, u, hlt, hu_gt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ V) hcomp.isClosed hx_not
  let c : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ℓ
  have hc_apply (z : EuclideanSpace ℝ (Fin d)) : ℓ z = ⟪c, z⟫_ℝ := by
    have := congrArg (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ↦ f z)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply ℓ)
    simpa only [c, InnerProductSpace.toDual_apply_apply] using this.symm
  let vStar := kSparseLMO K τ (-c)
  have hvStar_V : vStar ∈ V := by
    refine ⟨fun i ↦ ?_, card_support_kSparseLMO_le K τ (-c)⟩
    simp only [vStar, kSparseLMO, PiLp.toLp_apply]
    split_ifs with hi hci
    · right; simp [abs_of_nonneg hτ]
    · right; simp [abs_of_nonneg hτ]
    · left; rfl
  have hmin : ⟪-c, kSparseLMO K τ (-c)⟫_ℝ ≤ ⟪-c, x⟫_ℝ :=
    (isLinearMin_kSparseLMO K hτ (-c)).inner_le hx
  have hv_lt : ℓ (kSparseLMO K τ (-c)) < u := hlt vStar (subset_convexHull ℝ V hvStar_V)
  rw [hc_apply (kSparseLMO K τ (-c))] at hv_lt
  rw [hc_apply x] at hu_gt
  rw [inner_neg_left, inner_neg_left] at hmin
  linarith

end KSparsePolytope

section BirkhoffPolytope

/-- The Birkhoff polytope `doublyStochastic ℝ (Fin n)` of doubly stochastic matrices is compact
(under the Frobenius norm/topology). -/
theorem isCompact_doublyStochastic (n : ℕ) :
    IsCompact (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have hsub : (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆
      Metric.closedBall 0 (n : ℝ) := by
    intro M hM
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖M‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hfr : ‖M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm
      rw [hfr]
      calc ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2
          ≤ ∑ i : Fin n, ∑ j : Fin n, M i j := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have h0 := nonneg_of_mem_doublyStochastic hM (i := i) (j := j)
              have h1 := le_one_of_mem_doublyStochastic hM (i := i) (j := j)
              nlinarith
        _ = ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ sum_row_of_mem_doublyStochastic hM i
        _ = (n : ℝ) := by simp
        _ ≤ (n : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
              nlinarith
    exact le_of_sq_le_sq hsq (Nat.cast_nonneg n)
  have hclosed : IsClosed (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have heq : (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) =
        (⋂ i : Fin n, ⋂ j : Fin n, {M : Matrix (Fin n) (Fin n) ℝ | 0 ≤ M i j}) ∩
          ((⋂ i : Fin n, {M : Matrix (Fin n) (Fin n) ℝ | ∑ j : Fin n, M i j = 1}) ∩
            (⋂ j : Fin n, {M : Matrix (Fin n) (Fin n) ℝ | ∑ i : Fin n, M i j = 1})) := by
      ext M
      simp only [SetLike.mem_coe, mem_doublyStochastic_iff_sum, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    have hcont (i j : Fin n) : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (hcont i j)).inter
      ((isClosed_iInter fun i ↦ isClosed_eq
        (continuous_finsetSum _ fun j _ ↦ hcont i j) continuous_const).inter
      (isClosed_iInter fun j ↦ isClosed_eq
        (continuous_finsetSum _ fun i _ ↦ hcont i j) continuous_const))
  exact (isCompact_closedBall 0 (n : ℝ)).of_isClosed_subset hclosed hsub

/-- Every permutation extreme point of the `n × n` Birkhoff polytope has exactly `n` nonzero
entries (Section 4.5). -/
theorem card_support_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ σ.permMatrix ℝ p.1 p.2 ≠ 0).card = n := by
  have heq : (Finset.univ.filter fun p : Fin n × Fin n ↦ σ.permMatrix ℝ p.1 p.2 ≠ 0) =
      Finset.univ.image (fun i : Fin n ↦ (i, σ i)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    constructor
    · intro h
      refine ⟨i, rfl, ?_⟩
      by_contra hne
      simp [hne] at h
    · rintro ⟨k, rfl, rfl⟩
      simp
  rw [heq, Finset.card_image_of_injective _ fun i₁ i₂ h ↦ (Prod.ext_iff.1 h).1]
  exact Finset.card_fin n

/-- Frobenius inner product with a permutation matrix `σ.permMatrix ℝ` equals the assignment sum
`∑ i, C i (σ i)`. -/
theorem frobenius_inner_permMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    ⟪C, σ.permMatrix ℝ⟫_ℝ = ∑ i : Fin n, C i (σ i) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (σ i)]
  · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro j _ hj; simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ (σ i)) h

/-- Linear minimization over the Birkhoff polytope at a permutation matrix `σ.permMatrix ℝ` is
equivalent to minimizing the assignment cost `∑ i, C i (τ i)` over all permutations
`τ : Equiv.Perm (Fin n)`. -/
theorem isLinearMin_doublyStochastic_permMatrix_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    IsLinearMin (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
      C (σ.permMatrix ℝ) ↔
      ∀ τ : Equiv.Perm (Fin n), ∑ i : Fin n, C i (σ i) ≤ ∑ i : Fin n, C i (τ i) := by
  constructor
  · intro hmin τ
    have hle := hmin.inner_le (permMatrix_mem_doublyStochastic (σ := τ))
    simpa only [frobenius_inner_permMatrix] using hle
  · intro hperm
    refine ⟨permMatrix_mem_doublyStochastic, fun M hM ↦ ?_⟩
    rw [frobenius_inner_permMatrix]
    have hM_ds : M ∈ doublyStochastic ℝ (Fin n) := hM
    obtain ⟨w, hw_nn, hw_sum, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM_ds
    rw [inner_sum]
    calc ∑ i : Fin n, C i (σ i)
        = (∑ τ : Equiv.Perm (Fin n), w τ) * ∑ i : Fin n, C i (σ i) := by rw [hw_sum, one_mul]
      _ = ∑ τ : Equiv.Perm (Fin n), w τ * ∑ i : Fin n, C i (σ i) := Finset.sum_mul _ _ _
      _ ≤ ∑ τ : Equiv.Perm (Fin n), ⟪C, w τ • τ.permMatrix ℝ⟫_ℝ := by
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          have hsmul : ⟪C, w τ • τ.permMatrix ℝ⟫_ℝ = w τ * ⟪C, τ.permMatrix ℝ⟫_ℝ := by
            rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
          rw [hsmul, frobenius_inner_permMatrix]
          exact mul_le_mul_of_nonneg_left (hperm τ) (hw_nn τ)

/-- For any cost matrix `C : Matrix (Fin n) (Fin n) ℝ`, there exists an extreme permutation matrix
`σ.permMatrix ℝ` solving the Birkhoff polytope LMO (`IsLinearMin`). -/
theorem exists_perm_isLinearMin_doublyStochastic {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      IsLinearMin (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
        C (σ.permMatrix ℝ) := by
  obtain ⟨σ, _, hσ_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun τ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, C i (τ i)) Finset.univ_nonempty
  exact ⟨σ, (isLinearMin_doublyStochastic_permMatrix_iff C σ).2
    fun τ ↦ hσ_min τ (Finset.mem_univ τ)⟩

end BirkhoffPolytope

end Papers.arxiv_2104_06675
