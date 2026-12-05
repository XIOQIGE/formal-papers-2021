module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Bai, Yuxue Ma, Hao Sun, Miao
   Zhang, "Iteration complexity analysis of a partial LQP-based alternating direction method of
   multipliers", arXiv:2103.16752, https://arxiv.org/abs/2103.16752. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16752.Defs
public import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic Quadratic Proximal (LQP) Variational Inequality (`arXiv:2103.16752` §2)

Existence, uniqueness, and fundamental variational inequality for the LQP subproblem over the
strictly positive orthant `\mathbb{R}_{++}^d`.

## Main declarations

- `lqp_vi_unique`, `existsUnique_posOrthant_lqp_vi`, `lqp_vi_fundamental_ineq`: existence,
  uniqueness, and fundamental variational inequality of the LQP subproblem.

## Source correspondence

- `main.tex` Section 2.
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix

public section

private lemma toEuclideanLin_diag_apply {d : ℕ} (p : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Matrix.toEuclideanLin (Matrix.diagonal p) u j = p j * u j := by
  change (Matrix.diagonal p *ᵥ u.ofLp) j = p j * u j
  simp [Matrix.mulVec_diagonal]

private lemma finset_sum_euc_apply {d : ℕ} (f : Fin d → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ j : Fin d, f j) k = ∑ j : Fin d, (f j) k := by
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma convexOn_univ_finset_sum {ι : Type*} {E : Type*}
    [AddCommMonoid E] [Module ℝ E] {θ : E → ℝ} (hθ : ConvexOn ℝ Set.univ θ)
    (s : Finset ι) (w : ι → ℝ) (x : ι → E)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    θ (∑ i ∈ s, w i • x i) ≤ ∑ i ∈ s, w i * θ (x i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp at hw1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw1 ⊢
    rw [Finset.sum_insert ha]
    have hwa0 : 0 ≤ w a := hw0 a (Finset.mem_insert_self a s)
    have hws0 : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw0 i (Finset.mem_insert_of_mem hi)
    have hsum_s_nn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hws0
    by_cases hwa1 : w a = 1
    · have hsum_s0 : ∑ i ∈ s, w i = 0 := by linarith only [hw1, hwa1]
      have hwi0 : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hws0).mp hsum_s0
      have hxs0 : ∑ i ∈ s, w i • x i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hwi0 i hi]
      have hths0 : ∑ i ∈ s, w i * θ (x i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hwi0 i hi]
      rw [hwa1, one_smul, hxs0, add_zero, one_mul, hths0, add_zero]
    · have hrem_pos : 0 < 1 - w a := by
        have : w a ≤ 1 := by linarith only [hw1, hsum_s_nn]
        exact sub_pos.mpr (lt_of_le_of_ne this hwa1)
      have hrem_ne : 1 - w a ≠ 0 := ne_of_gt hrem_pos
      let w' : ι → ℝ := fun i ↦ w i / (1 - w a)
      have hw'0 : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦ div_nonneg (hws0 i hi) (le_of_lt hrem_pos)
      have hw'1 : ∑ i ∈ s, w' i = 1 := by
        dsimp [w']
        rw [← Finset.sum_div, show ∑ i ∈ s, w i = 1 - w a by linarith only [hw1], div_self hrem_ne]
      let y : E := ∑ i ∈ s, w' i • x i
      have hy_repr : ∑ i ∈ s, w i • x i = (1 - w a) • y := by
        dsimp [y, w']
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hrem_ne]
      rw [hy_repr]
      have hconv2 : θ (w a • x a + (1 - w a) • y) ≤ w a * θ (x a) + (1 - w a) * θ y := by
        simpa [smul_eq_mul] using
          hθ.2 (Set.mem_univ (x a)) (Set.mem_univ y) hwa0 (le_of_lt hrem_pos) (by ring)
      have hih := ih w' hw'0 hw'1
      have hmul_ih : (1 - w a) * θ y ≤ ∑ i ∈ s, w i * θ (x i) := by
        calc
          (1 - w a) * θ y ≤ (1 - w a) * ∑ i ∈ s, w' i * θ (x i) :=
            mul_le_mul_of_nonneg_left hih (le_of_lt hrem_pos)
          _ = _ := by
            dsimp [w']
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hrem_ne]
      linarith only [hconv2, hmul_ih]

private lemma lqpGrad_diag_term_eq {p_j μ zBar_j z₁_j z₂_j : ℝ}
    (hz1 : z₁_j ≠ 0) (hz2 : z₂_j ≠ 0) :
    (p_j * (((z₁_j - zBar_j) + μ * (zBar_j - zBar_j ^ 2 / z₁_j)) -
      ((z₂_j - zBar_j) + μ * (zBar_j - zBar_j ^ 2 / z₂_j)))) * (z₁_j - z₂_j) =
    p_j * (z₁_j - z₂_j) ^ 2 * (1 + μ * zBar_j ^ 2 / (z₁_j * z₂_j)) := by
  field_simp [hz1, hz2]
  ring

private lemma lqpGrad_diag_term_nonneg {p_j μ zBar_j z₁_j z₂_j : ℝ}
    (hp : 0 < p_j) (hμ : 0 < μ) (hz1 : 0 < z₁_j) (hz2 : 0 < z₂_j) :
    0 ≤ (p_j * (((z₁_j - zBar_j) + μ * (zBar_j - zBar_j ^ 2 / z₁_j)) -
      ((z₂_j - zBar_j) + μ * (zBar_j - zBar_j ^ 2 / z₂_j)))) * (z₁_j - z₂_j) := by
  rw [lqpGrad_diag_term_eq (ne_of_gt hz1) (ne_of_gt hz2)]
  have hfac : 0 < 1 + μ * zBar_j ^ 2 / (z₁_j * z₂_j) := by positivity
  exact mul_nonneg (mul_nonneg (le_of_lt hp) (sq_nonneg _)) (le_of_lt hfac)

private lemma inner_diag_lqpGrad_diff_nonneg {d : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 < p j)
    {μ : ℝ} (hμ : 0 < μ) {zBar z₁ z₂ : EuclideanSpace ℝ (Fin d)}
    (_hzBar : zBar ∈ posOrthant d) (hz₁ : z₁ ∈ posOrthant d) (hz₂ : z₂ ∈ posOrthant d) :
    0 ≤ inner ℝ (z₁ - z₂)
      (Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z₁ - lqpGrad μ zBar z₂)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    toEuclideanLin_diag_apply, PiLp.sub_apply, lqpGrad_apply]
  exact Finset.sum_nonneg fun j _ ↦ lqpGrad_diag_term_nonneg (hp j) hμ (hz₁ j) (hz₂ j)

/-- Uniqueness of the positive solution `z \in \mathbb{R}_{++}^d` to the LQP variational
inequality (`Lemma 1`, part 1). -/
theorem lqp_vi_unique {d : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 < p j)
    {μ : ℝ} (hμ : 0 < μ)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq : GameTheory.IsMonotoneOperatorOn (nonnegOrthant d) q)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {zBar z₁ z₂ : EuclideanSpace ℝ (Fin d)}
    (hzBar : zBar ∈ posOrthant d) (hz₁ : z₁ ∈ posOrthant d) (hz₂ : z₂ ∈ posOrthant d)
    (hsol₁ : ∀ v ∈ nonnegOrthant d, 0 ≤ θ v - θ z₁ +
      inner ℝ (v - z₁) (q z₁ + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z₁)))
    (hsol₂ : ∀ v ∈ nonnegOrthant d, 0 ≤ θ v - θ z₂ +
      inner ℝ (v - z₂) (q z₂ + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z₂))) :
    z₁ = z₂ := by
  have h1 := hsol₁ z₂ (posOrthant_subset_nonnegOrthant d hz₂)
  have h2 := hsol₂ z₁ (posOrthant_subset_nonnegOrthant d hz₁)
  have hq_mono := hq z₁ (posOrthant_subset_nonnegOrthant d hz₁)
    z₂ (posOrthant_subset_nonnegOrthant d hz₂)
  have hadd :
      0 ≤ -inner ℝ (q z₁ - q z₂) (z₁ - z₂) -
        inner ℝ (z₁ - z₂)
          (Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z₁ - lqpGrad μ zBar z₂)) := by
    have hsum :
        (θ z₂ - θ z₁ + inner ℝ (z₂ - z₁)
          (q z₁ + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z₁))) +
        (θ z₁ - θ z₂ + inner ℝ (z₁ - z₂)
          (q z₂ + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z₂))) =
        -inner ℝ (q z₁ - q z₂) (z₁ - z₂) -
          inner ℝ (z₁ - z₂)
            (Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z₁ -
              lqpGrad μ zBar z₂)) := by
      have hflip : inner ℝ (z₂ - z₁)
          (q z₁ + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z₁)) =
          -(inner ℝ (z₁ - z₂) (q z₁) +
            inner ℝ (z₁ - z₂) (Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z₁))) := by
        rw [show z₂ - z₁ = -(z₁ - z₂) by abel, inner_neg_left, inner_add_right]
      have hq_split : inner ℝ (q z₁ - q z₂) (z₁ - z₂) =
          inner ℝ (z₁ - z₂) (q z₁) - inner ℝ (z₁ - z₂) (q z₂) := by
        rw [real_inner_comm, inner_sub_right]
      rw [hflip, hq_split, inner_add_right, map_sub, inner_sub_right]
      ring
    linarith only [h1, h2, hsum]
  have hlqp_le :
      inner ℝ (z₁ - z₂)
        (Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z₁ -
          lqpGrad μ zBar z₂)) ≤ 0 := by
    linarith only [hadd, hq_mono]
  have hlqp_ge := inner_diag_lqpGrad_diff_nonneg hp hμ hzBar hz₁ hz₂
  have hlqp_eq :
      inner ℝ (z₁ - z₂)
        (Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z₁ - lqpGrad μ zBar z₂)) = 0 :=
    le_antisymm hlqp_le hlqp_ge
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    toEuclideanLin_diag_apply, PiLp.sub_apply, lqpGrad_apply] at hlqp_eq
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    lqpGrad_diag_term_nonneg (hp j) hμ (hz₁ j) (hz₂ j)).mp hlqp_eq
  ext j
  have hj := hterms j (Finset.mem_univ j)
  rw [lqpGrad_diag_term_eq (ne_of_gt (hz₁ j)) (ne_of_gt (hz₂ j))] at hj
  have hfac : 0 < 1 + μ * zBar j ^ 2 / (z₁ j * z₂ j) := by
    have hz1 : 0 < z₁ j := hz₁ j
    have hz2 : 0 < z₂ j := hz₂ j
    positivity
  have hsq0 : (z₁ j - z₂ j) ^ 2 = 0 := by
    have hprod_pos : 0 < p j * (1 + μ * zBar j ^ 2 / (z₁ j * z₂ j)) := mul_pos (hp j) hfac
    have hrew : p j * (z₁ j - z₂ j) ^ 2 * (1 + μ * zBar j ^ 2 / (z₁ j * z₂ j)) =
        (p j * (1 + μ * zBar j ^ 2 / (z₁ j * z₂ j))) * (z₁ j - z₂ j) ^ 2 := by ring
    rw [hrew, mul_eq_zero] at hj
    exact hj.resolve_left (ne_of_gt hprod_pos)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private lemma convex_sub_le_linear_l1 {d : ℕ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ : ConvexOn ℝ Set.univ θ)
    (zBar : EuclideanSpace ℝ (Fin d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : EuclideanSpace ℝ (Fin d),
      θ zBar - θ z ≤ M * (1 + ∑ j : Fin d, |z j - zBar j|) := by
  let M : ℝ := ∑ j : Fin d,
    (|θ (zBar + EuclideanSpace.single j 1) - θ zBar| +
      |θ (zBar - EuclideanSpace.single j 1) - θ zBar|)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by positivity
  have hunit : ∀ w : EuclideanSpace ℝ (Fin d),
      (∑ j : Fin d, |w j - zBar j|) ≤ 1 → θ w - θ zBar ≤ M := by
    intro w hs
    let s : ℝ := ∑ j : Fin d, |w j - zBar j|
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hw_repr : w = (1 - s) • zBar +
        ∑ j : Fin d, |w j - zBar j| •
          (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1) := by
      ext k
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, finset_sum_euc_apply]
      have hsum_k :
          (∑ j : Fin d,
            (|w j - zBar j| •
              (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) •
                (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin d)))) k) =
          s * zBar k + (w k - zBar k) := by
        have hterm_eq : ∀ j : Fin d,
            (|w j - zBar j| •
              (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) •
                (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin d)))) k =
            |w j - zBar j| * zBar k +
              |w j - zBar j| * ((if 0 ≤ w j - zBar j then (1 : ℝ) else -1) *
                (if k = j then (1 : ℝ) else 0)) := by
          intro j
          simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.single_apply]
          ring
        simp_rw [hterm_eq, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_mul]
        · rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte, mul_one]
            split_ifs with hsign
            · rw [abs_of_nonneg hsign]; ring
            · rw [abs_of_neg (not_le.mp hsign)]; ring
          · intro j _ hjk
            simp [Ne.symm hjk]
          · intro hk
            exact False.elim (hk (Finset.mem_univ k))
      rw [hsum_k]
      ring
    have hconv_comb :
        θ ((1 - s) • zBar +
          ∑ j : Fin d, |w j - zBar j| •
            (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1)) ≤
        (1 - s) * θ zBar +
          ∑ j : Fin d, |w j - zBar j| *
            θ (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1) := by
      by_cases hs0 : s = 0
      · have hw0 : ∀ j : Fin d, |w j - zBar j| = 0 := fun j ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).mp hs0 j (Finset.mem_univ j)
        simp [hs0, hw0]
      · let u : EuclideanSpace ℝ (Fin d) :=
          ∑ j : Fin d, (|w j - zBar j| / s) •
            (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1)
        have hu_le : θ u ≤ ∑ j : Fin d, (|w j - zBar j| / s) *
            θ (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1) := by
          refine convexOn_univ_finset_sum hθ Finset.univ _ _
            (fun j _ ↦ div_nonneg (abs_nonneg _) hs_nonneg) ?_
          rw [← Finset.sum_div, div_self hs0]
        have hrepr2 :
            (1 - s) • zBar +
              ∑ j : Fin d, |w j - zBar j| •
                (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1) =
            (1 - s) • zBar + s • u := by
          congr 1
          dsimp [u]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, mul_div_cancel₀ _ hs0]
        rw [hrepr2]
        have h2 : θ ((1 - s) • zBar + s • u) ≤ (1 - s) * θ zBar + s * θ u := by
          simpa [smul_eq_mul] using
            hθ.2 (Set.mem_univ zBar) (Set.mem_univ u)
              (by linarith only [hs] : 0 ≤ 1 - s) hs_nonneg (by ring)
        have hs_mul : s * θ u ≤ ∑ j : Fin d, |w j - zBar j| *
            θ (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1) := by
          calc
            s * θ u ≤ s * ∑ j : Fin d, (|w j - zBar j| / s) *
                θ (zBar + (if 0 ≤ w j -
                  zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1) :=
              mul_le_mul_of_nonneg_left hu_le hs_nonneg
            _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              field_simp [hs0]
        linarith only [h2, hs_mul]
    rw [hw_repr]
    have hdiff_sum :
        (1 - s) * θ zBar +
          ∑ j : Fin d, |w j - zBar j| *
            θ (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1) -
          θ zBar =
        ∑ j : Fin d, |w j - zBar j| *
          (θ (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1) -
            θ zBar) := by
      have hsz : s * θ zBar = ∑ j : Fin d, |w j - zBar j| * θ zBar := Finset.sum_mul _ _ _
      calc
        (1 - s) * θ zBar +
            ∑ j : Fin d, |w j - zBar j| *
              θ (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1) -
            θ zBar
          = (∑ j : Fin d, |w j - zBar j| *
              θ (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1)) -
            s * θ zBar := by ring
        _ = (∑ j : Fin d, |w j - zBar j| *
              θ (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1)) -
            (∑ j : Fin d, |w j - zBar j| * θ zBar) := by rw [hsz]
        _ = _ := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc
      θ ((1 - s) • zBar +
          ∑ j : Fin d, |w j - zBar j| •
            (zBar + (if 0 ≤ w j - zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1)) -
              θ zBar
        ≤ ∑ j : Fin d, |w j - zBar j| *
            (θ (zBar + (if 0 ≤ w j -
              zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1) - θ zBar) := by
          linarith only [hconv_comb, hdiff_sum]
      _ ≤ ∑ j : Fin d, 1 *
            (|θ (zBar + EuclideanSpace.single j 1) - θ zBar| +
              |θ (zBar - EuclideanSpace.single j 1) - θ zBar|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have habs_le : |w j - zBar j| ≤ 1 :=
            le_trans (Finset.single_le_sum (fun k _ ↦ abs_nonneg (w k -
              zBar k)) (Finset.mem_univ j)) hs
          have hterm_abs :
              |θ (zBar + (if 0 ≤ w j -
                zBar j then (1 : ℝ) else -1) • EuclideanSpace.single j 1) - θ zBar| ≤
              |θ (zBar + EuclideanSpace.single j 1) - θ zBar| +
                |θ (zBar - EuclideanSpace.single j 1) - θ zBar| := by
            split_ifs
            · simp only [one_smul]
              linarith only [abs_nonneg (θ (zBar - EuclideanSpace.single j 1) - θ zBar)]
            · simp only [neg_smul, one_smul, ← sub_eq_add_neg]
              linarith only [abs_nonneg (θ (zBar + EuclideanSpace.single j 1) - θ zBar)]
          exact le_trans
            (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _))
            (mul_le_mul habs_le hterm_abs (abs_nonneg _) zero_le_one)
      _ = M := by simp [M]
  refine ⟨M, hM_nonneg, fun z ↦ ?_⟩
  let s : ℝ := ∑ j : Fin d, |z j - zBar j|
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  by_cases hs1 : s ≤ 1
  · let zRefl : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • zBar - z
    have hrefl_s : (∑ j : Fin d, |zRefl j - zBar j|) ≤ 1 := by
      have : (∑ j : Fin d, |zRefl j - zBar j|) = s := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomp : zRefl j - zBar j = -(z j - zBar j) := by
          simp only [zRefl, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hcomp, abs_neg]
      rw [this]
      exact hs1
    have hmid : zBar = ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • zRefl) := by
      dsimp [zRefl]
      module
    have hconv_mid : θ zBar ≤ (1 / 2 : ℝ) * θ z + (1 / 2 : ℝ) * θ zRefl := by
      conv_lhs => rw [hmid]
      exact hθ.2 (Set.mem_univ z) (Set.mem_univ zRefl) (by norm_num) (by norm_num) (by norm_num)
    have hrefl_le := hunit zRefl hrefl_s
    have h1 : θ zBar - θ z ≤ M := by linarith only [hconv_mid, hrefl_le]
    exact le_trans h1 (le_mul_of_one_le_right hM_nonneg (by linarith only [hs_nonneg]))
  · have hs_gt : 1 < s := not_le.mp hs1
    have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    let w : EuclideanSpace ℝ (Fin d) := zBar + s⁻¹ • (z - zBar)
    have hw_s : (∑ j : Fin d, |w j - zBar j|) ≤ 1 := by
      have : (∑ j : Fin d, |w j - zBar j|) = 1 := by
        calc
          ∑ j : Fin d, |w j - zBar j| = ∑ j : Fin d, s⁻¹ * |z j - zBar j| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcomp : w j - zBar j = s⁻¹ * (z j - zBar j) := by
              simp only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
              ring
            rw [hcomp, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
          _ = s⁻¹ * s := by rw [← Finset.mul_sum]
          _ = 1 := inv_mul_cancel₀ hs_ne
      rw [this]
    let hwRefl : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • zBar - w
    have hw_le : θ zBar - θ w ≤ M := by
      have hrefl_s : (∑ j : Fin d, |hwRefl j - zBar j|) ≤ 1 := by
        have : (∑ j : Fin d, |hwRefl j - zBar j|) = ∑ j : Fin d, |w j - zBar j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcomp : hwRefl j - zBar j = -(w j - zBar j) := by
            simp only [hwRefl, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hcomp, abs_neg]
        rw [this]
        exact hw_s
      have hmid : zBar = ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • hwRefl) := by
        dsimp [hwRefl]
        module
      have hconv_mid : θ zBar ≤ (1 / 2 : ℝ) * θ w + (1 / 2 : ℝ) * θ hwRefl := by
        conv_lhs => rw [hmid]
        exact hθ.2 (Set.mem_univ w) (Set.mem_univ hwRefl) (by norm_num) (by norm_num) (by norm_num)
      have hunit_refl := hunit hwRefl hrefl_s
      linarith only [hconv_mid, hunit_refl]
    have hw_comb : w = (1 - s⁻¹) • zBar + s⁻¹ • z := by
      dsimp [w]
      module
    have hconv_w : θ w ≤ (1 - s⁻¹) * θ zBar + s⁻¹ * θ z := by
      rw [hw_comb]
      exact hθ.2 (Set.mem_univ zBar) (Set.mem_univ z)
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt hs_gt)))
        (le_of_lt (inv_pos.mpr hs_pos)) (by ring)
    have hstep : s⁻¹ * (θ zBar - θ z) ≤ θ zBar - θ w := by linarith only [hconv_w]
    have hmul : θ zBar - θ z ≤ s * M := by
      have hmul_step := mul_le_mul_of_nonneg_left (le_trans hstep hw_le) (le_of_lt hs_pos)
      rwa [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at hmul_step
    have hadd : M * (1 + s) = M + s * M := by ring
    linarith only [hmul, hM_nonneg, hadd]

private lemma lqp_vi_of_interior_box {d : ℕ} [Nonempty (Fin d)] {eps R : ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ : ConvexOn ℝ Set.univ θ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d)}
    (hz_int : ∀ j : Fin d, eps < z j ∧ z j < R)
    (hz_K_vi : ∀ w ∈ {w : EuclideanSpace ℝ (Fin d) | ∀ j, eps ≤ w j ∧ w j ≤ R},
      0 ≤ θ w - θ z + inner ℝ (w - z) (F z)) :
    ∀ v ∈ nonnegOrthant d, 0 ≤ θ v - θ z + inner ℝ (v - z) (F z) := by
  intro v _hv
  let δ : ℝ := min
    (Finset.univ.inf' Finset.univ_nonempty fun j ↦ z j - eps)
    (Finset.univ.inf' Finset.univ_nonempty fun j ↦ R - z j)
  have hδ_pos : 0 < δ := lt_min
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ sub_pos.mpr (hz_int j).1)
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ sub_pos.mpr (hz_int j).2)
  let D : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j - z j|) + 1
  have hD_pos : 0 < D := by
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j - z j| :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun j ↦ |v j - z j|)
        (Finset.mem_univ (Classical.arbitrary _)))
    linarith only [hsup_nn]
  let t : ℝ := min (1 / 2 : ℝ) (δ / (2 * D))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let w : EuclideanSpace ℝ (Fin d) := (1 - t) • z + t • v
  have hw_K : ∀ j, eps ≤ w j ∧ w j ≤ R := by
    intro j
    have hcomp : w j = z j + t * (v j - z j) := by
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hstep_le : t * |v j - z j| ≤ δ / 2 := by
      have ht2 : t ≤ δ / (2 * D) := min_le_right _ _
      have hd_j : |v j - z j| ≤ D := by
        have hle_sup : |v j - z j| ≤ Finset.univ.sup' Finset.univ_nonempty fun k ↦ |v k - z k| :=
          Finset.le_sup' (fun k ↦ |v k - z k|) (Finset.mem_univ j)
        dsimp [D]
        linarith only [hle_sup]
      calc
        t * |v j - z j| ≤ (δ / (2 * D)) * D :=
          mul_le_mul ht2 hd_j (abs_nonneg _) (by positivity)
        _ = δ / 2 := by field_simp [ne_of_gt hD_pos]
    have hδ1 : δ ≤ z j - eps :=
      le_trans (min_le_left _ _) (Finset.inf'_le (fun k ↦ z k - eps) (Finset.mem_univ j))
    have hδ2 : δ ≤ R - z j :=
      le_trans (min_le_right _ _) (Finset.inf'_le (fun k ↦ R - z k) (Finset.mem_univ j))
    have habs_lo : -(t * |v j - z j|) ≤ t * (v j - z j) := by
      have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (v j - z j)) (le_of_lt ht_pos)
      linarith only [h1]
    have habs_hi : t * (v j - z j) ≤ t * |v j - z j| :=
      mul_le_mul_of_nonneg_left (le_abs_self (v j - z j)) (le_of_lt ht_pos)
    rw [hcomp]
    exact ⟨by linarith only [hδ1, hstep_le, habs_lo, hδ_pos],
      by linarith only [hδ2, hstep_le, habs_hi, hδ_pos]⟩
  have hvw := hz_K_vi w hw_K
  have hconv_w : θ w ≤ (1 - t) * θ z + t * θ v :=
    hθ.2 (Set.mem_univ z) (Set.mem_univ v) (by linarith only [ht_lt_one]) (le_of_lt ht_pos)
      (by ring)
  have hw_sub : w - z = t • (v - z) := by
    dsimp [w]
    module
  rw [hw_sub, inner_smul_left, conj_trivial] at hvw
  have hmul : 0 ≤ t * (θ v - θ z + inner ℝ (v - z) (F z)) := by linarith only [hvw, hconv_w]
  exact nonneg_of_mul_nonneg_right hmul ht_pos

private def lqpBox {d : ℕ} (eps R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ j, eps ≤ z j ∧ z j ≤ R}

private def lqpLiftEpi {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc z.ofLp t)

private def lqpProjX {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Fin.init u.ofLp)

private def lqpProjT {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  u.ofLp (Fin.last d)

private def lqpEpiBox {d : ℕ} (eps R M_epi : ℝ) (θ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {u | lqpProjX u ∈ lqpBox eps R ∧
    lqpProjT u ∈ Set.Icc (-M_epi) M_epi ∧ θ (lqpProjX u) ≤ lqpProjT u}

private lemma lqpProjX_liftEpi {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lqpProjX (lqpLiftEpi z t) = z := by
  ext j
  simp [lqpProjX, lqpLiftEpi, Fin.init_snoc]

private lemma lqpProjT_liftEpi {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lqpProjT (lqpLiftEpi z t) = t := by
  simp [lqpProjT, lqpLiftEpi, Fin.snoc_last]

private lemma lqpLiftEpi_proj {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) :
    lqpLiftEpi (lqpProjX u) (lqpProjT u) = u := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [lqpLiftEpi, lqpProjT, Fin.snoc_last]
  · simp [lqpLiftEpi, lqpProjX, Fin.snoc_castSucc, Fin.init_def]

private lemma lqpLiftEpi_sub {d : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin d)) (t₁ t₂ : ℝ) :
    lqpLiftEpi z₁ t₁ - lqpLiftEpi z₂ t₂ = lqpLiftEpi (z₁ - z₂) (t₁ - t₂) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [lqpLiftEpi, Fin.snoc_last]
  · simp [lqpLiftEpi, Fin.snoc_castSucc]

private lemma lqpInner_liftEpi {d : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin d)) (t₁ t₂ : ℝ) :
    inner ℝ (lqpLiftEpi v₁ t₁) (lqpLiftEpi v₂ t₂) = inner ℝ v₁ v₂ + t₁ * t₂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Fin.sum_univ_castSucc]
  simp [lqpLiftEpi, Fin.snoc_castSucc, Fin.snoc_last, mul_comm]

private lemma continuous_lqpProjX {d : ℕ} : Continuous (@lqpProjX d) := by
  have h_pi : Continuous (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦
      fun j : Fin d ↦ u.ofLp j.castSucc) :=
    continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j.castSucc).continuous
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp h_pi

private lemma continuous_lqpProjT {d : ℕ} : Continuous (@lqpProjT d) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous

private lemma convex_lqpBox {d : ℕ} (eps R : ℝ) : Convex ℝ (lqpBox (d := d) eps R) := by
  intro x hx y hy a b ha hb hab j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc
      eps = (a + b) * eps := by rw [hab, one_mul]
      _ = a * eps + b * eps := by ring
      _ ≤ a * x j + b * y j :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j).1 ha) (mul_le_mul_of_nonneg_left (hy j).1 hb)
  · calc
      a * x j + b * y j ≤ a * R + b * R :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j).2 ha) (mul_le_mul_of_nonneg_left (hy j).2 hb)
      _ = (a + b) * R := by ring
      _ = R := by rw [hab, one_mul]

private lemma isCompact_lqpBox {d : ℕ} (eps R : ℝ) : IsCompact (lqpBox (d := d) eps R) := by
  have h_eq : lqpBox (d := d) eps R = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc eps R) := by
    ext z
    constructor
    · intro hz j _
      exact hz j
    · intro hz j
      exact hz j (Set.mem_univ j)
  rw [h_eq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma lqp_vi_epi_mem_of_mem {d : ℕ} {eps R M_epi : ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ lqpBox eps R) (hb : |θ v| ≤ M_epi) :
    lqpLiftEpi v (θ v) ∈ lqpEpiBox eps R M_epi θ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lqpProjX_liftEpi]
    exact hv
  · rw [lqpProjT_liftEpi]
    exact abs_le.mp hb
  · rw [lqpProjX_liftEpi, lqpProjT_liftEpi]

private lemma convex_lqpEpiBox {d : ℕ} {eps R M_epi : ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ : ConvexOn ℝ Set.univ θ) :
    Convex ℝ (lqpEpiBox eps R M_epi θ) := by
  intro u hu v hv a b ha hb hab
  have hpx_lin : lqpProjX (a • u + b • v) = a • lqpProjX u + b • lqpProjX v := by
    ext j
    simp [lqpProjX, Fin.init_def]
  have hpt_lin : lqpProjT (a • u + b • v) = a * lqpProjT u + b * lqpProjT v := by
    simp [lqpProjT]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpx_lin]
    exact convex_lqpBox eps R hu.1 hv.1 ha hb hab
  · rw [hpt_lin]
    exact (convex_Icc (-M_epi) M_epi) hu.2.1 hv.2.1 ha hb hab
  · rw [hpx_lin, hpt_lin]
    calc
      θ (a • lqpProjX u + b • lqpProjX v) ≤ a * θ (lqpProjX u) + b * θ (lqpProjX v) :=
        hθ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      _ ≤ a * lqpProjT u + b * lqpProjT v :=
        add_le_add (mul_le_mul_of_nonneg_left hu.2.2 ha) (mul_le_mul_of_nonneg_left hv.2.2 hb)

private lemma isCompact_lqpEpiBox {d : ℕ} {eps R M_epi : ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_cont : Continuous θ) :
    IsCompact (lqpEpiBox eps R M_epi θ) := by
  have hclosed : IsClosed (lqpEpiBox eps R M_epi θ) := by
    have h1 : IsClosed {u : EuclideanSpace ℝ (Fin (d + 1)) | lqpProjX u ∈ lqpBox eps R} :=
      (isCompact_lqpBox eps R).isClosed.preimage continuous_lqpProjX
    have h2 : IsClosed {u : EuclideanSpace ℝ (Fin (d + 1)) |
        lqpProjT u ∈ Set.Icc (-M_epi) M_epi} :=
      isClosed_Icc.preimage continuous_lqpProjT
    have h3 : IsClosed {u : EuclideanSpace ℝ (Fin (d + 1)) | θ (lqpProjX u) ≤ lqpProjT u} :=
      isClosed_le (hθ_cont.comp continuous_lqpProjX) continuous_lqpProjT
    exact h1.inter (h2.inter h3)
  have hbox : IsCompact
      ((EuclideanSpace.equiv (Fin (d + 1)) ℝ) ⁻¹'
        (Set.pi Set.univ fun i : Fin (d + 1) ↦
          if i = Fin.last d then Set.Icc (-M_epi) M_epi else Set.Icc eps R)) :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc)
  refine hbox.of_isClosed_subset hclosed fun u hu i _ ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [↓reduceIte]
    exact hu.2.1
  · have hne : j.castSucc ≠ Fin.last d := Fin.castSucc_ne_last j
    simp only [hne, ↓reduceIte]
    exact hu.1 j

private lemma continuousOn_lqp_vi_op {d : ℕ} {p : Fin d → ℝ} {μ eps R : ℝ}
    (heps : 0 < eps) {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq_cont : ContinuousOn q (nonnegOrthant d)) {zBar : EuclideanSpace ℝ (Fin d)} :
    ContinuousOn
      (fun z ↦ q z + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z))
      (lqpBox eps R) := by
  have hK_sub : lqpBox eps R ⊆ posOrthant d := fun z hz j ↦ lt_of_lt_of_le heps (hz j).1
  refine (hq_cont.mono fun z hz ↦ posOrthant_subset_nonnegOrthant d (hK_sub hz)).add ?_
  refine (Matrix.toEuclideanLin (Matrix.diagonal
    p)).continuous_of_finiteDimensional.comp_continuousOn ?_
  have h_pi : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      fun j : Fin d ↦ (z j - zBar j) + μ * (zBar j - zBar j ^ 2 / z j)) (lqpBox eps R) := by
    refine continuousOn_pi.mpr fun j ↦ ?_
    refine ((EuclideanSpace.proj (𝕜 :=
      ℝ) j).continuous.continuousOn.sub continuousOn_const).add ?_
    refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn fun z hz ↦
        ne_of_gt (hK_sub hz j)))
  have h_eq : lqpGrad μ zBar = fun z : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun j : Fin d ↦ (z j - zBar j) + μ * (zBar j - zBar j ^ 2 / z j)) :=
    funext fun z ↦ lqpGrad_def μ zBar z
  rw [h_eq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn h_pi

private lemma continuousOn_lqp_vi_epi_op {d : ℕ} {eps R M_epi : ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF_cont : ContinuousOn F (lqpBox eps R)) :
    ContinuousOn (fun u ↦ lqpLiftEpi (F (lqpProjX u)) 1) (lqpEpiBox eps R M_epi θ) := by
  have h1 : ContinuousOn (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦ F (lqpProjX u))
      (lqpEpiBox eps R M_epi θ) :=
    hF_cont.comp continuous_lqpProjX.continuousOn fun _ hu ↦ hu.1
  have h_pi : ContinuousOn (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦
      Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℝ) (F (lqpProjX u)).ofLp (1 : ℝ))
      (lqpEpiBox eps R M_epi θ) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Fin.snoc_last] using
        (continuousOn_const : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (1 : ℝ))
          (lqpEpiBox eps R M_epi θ))
    · convert ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn h1) using 1
      ext u
      simp [Fin.snoc_castSucc]
  exact (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp_continuousOn h_pi

private lemma lqp_vi_epi_sol_to_box_vi {d : ℕ} {eps R M_epi : ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hbound : ∀ v ∈ lqpBox eps R, |θ v| ≤ M_epi)
    {zs : EuclideanSpace ℝ (Fin (d + 1))}
    (hzs_vi : GameTheory.IsVariationalInequalitySol (lqpEpiBox eps R M_epi θ)
      (fun u ↦ lqpLiftEpi (F (lqpProjX u)) 1) zs) :
    lqpProjX zs ∈ lqpBox eps R ∧
      ∀ v ∈ lqpBox eps R,
        0 ≤ θ v - θ (lqpProjX zs) + inner ℝ (v - lqpProjX zs) (F (lqpProjX zs)) := by
  let z : EuclideanSpace ℝ (Fin d) := lqpProjX zs
  let s : ℝ := lqpProjT zs
  have hzs_mem : zs ∈ lqpEpiBox eps R M_epi θ := hzs_vi.mem
  have hz_K : z ∈ lqpBox eps R := hzs_mem.1
  have hzs_eq : zs = lqpLiftEpi z s := (lqpLiftEpi_proj zs).symm
  have hs_eq : s = θ z := by
    have hz_epi := lqp_vi_epi_mem_of_mem hz_K (hbound z hz_K)
    have h1 := hzs_vi.inner_nonneg hz_epi
    have hdiff_lift : lqpLiftEpi z (θ z) - zs = lqpLiftEpi 0 (θ z - s) := by
      rw [hzs_eq, lqpLiftEpi_sub, sub_self]
    rw [hdiff_lift] at h1
    change 0 ≤ inner ℝ (lqpLiftEpi (F z) 1) (lqpLiftEpi 0 (θ z - s)) at h1
    rw [lqpInner_liftEpi, inner_zero_right, zero_add, one_mul] at h1
    linarith only [h1, hzs_mem.2.2]
  refine ⟨hz_K, fun v hv ↦ ?_⟩
  have hv_epi := lqp_vi_epi_mem_of_mem hv (hbound v hv)
  have h1 := hzs_vi.inner_nonneg hv_epi
  have hdiff_lift : lqpLiftEpi v (θ v) - zs = lqpLiftEpi (v - z) (θ v - s) := by
    rw [hzs_eq, lqpLiftEpi_sub]
  rw [hdiff_lift] at h1
  change 0 ≤ inner ℝ (lqpLiftEpi (F z) 1) (lqpLiftEpi (v - z) (θ v - s)) at h1
  rw [lqpInner_liftEpi, hs_eq, one_mul, real_inner_comm] at h1
  linarith only [h1]

private lemma inner_sub_lqpGrad_diag {d : ℕ} (p : Fin d → ℝ) (μ : ℝ)
    {zBar z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ posOrthant d) :
    inner ℝ (zBar - z) (Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z)) =
      -(∑ j : Fin d, p j * (z j - zBar j) ^ 2 * (1 + μ * zBar j / z j)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    toEuclideanLin_diag_apply, PiLp.sub_apply, lqpGrad_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hzj_ne : z j ≠ 0 := ne_of_gt (hz j)
  field_simp [hzj_ne]
  ring

private lemma inner_sub_bound_l1 {d : ℕ} (q_bar zBar z : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (zBar - z) q_bar ≤ (∑ j : Fin d, |q_bar j|) * (1 + ∑ j : Fin d, |z j - zBar j|) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, PiLp.sub_apply]
  calc
    ∑ j : Fin d, q_bar j * (zBar j - z j)
      ≤ ∑ j : Fin d, |q_bar j * (zBar j - z j)| :=
        Finset.sum_le_sum fun j _ ↦ le_abs_self _
    _ = ∑ j : Fin d, |q_bar j| * |z j - zBar j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_sub_comm]
    _ ≤ ∑ j : Fin d, |q_bar j| * (1 + ∑ k : Fin d, |z k - zBar k|) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hle : |z j - zBar j| ≤ ∑ k : Fin d, |z k - zBar k| :=
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (z k - zBar k)) (Finset.mem_univ j)
        linarith only [hle]
    _ = (∑ j : Fin d, |q_bar j|) * (1 + ∑ k : Fin d, |z k - zBar k|) := by
        rw [← Finset.sum_mul]

private lemma lqp_vi_S_le_linear {d : ℕ} {p : Fin d → ℝ} {μ Mθ C0 : ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq_mono : GameTheory.IsMonotoneOperatorOn (nonnegOrthant d) q)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {zBar z : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ posOrthant d) (hz : z ∈ posOrthant d)
    (hMθ : 0 ≤ Mθ) (hC0 : C0 = Mθ + ∑ j : Fin d, |q zBar j|)
    (hθ_bound : θ zBar - θ z ≤ Mθ * (1 + ∑ j : Fin d, |z j - zBar j|))
    (hz_bar_vi : 0 ≤ θ zBar - θ z +
      inner ℝ (zBar - z) (q z + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z))) :
    ∑ j : Fin d, p j * (z j - zBar j) ^ 2 * (1 + μ * zBar j / z j) ≤
      (C0 + Mθ) * (1 + ∑ j : Fin d, |z j - zBar j|) := by
  have hq_mono_test : inner ℝ (zBar - z) (q z) ≤ inner ℝ (zBar - z) (q zBar) := by
    have hm := hq_mono zBar (posOrthant_subset_nonnegOrthant d hzBar)
      z (posOrthant_subset_nonnegOrthant d hz)
    have hswap : inner ℝ (q zBar - q z) (zBar - z) =
        inner ℝ (zBar - z) (q zBar) - inner ℝ (zBar - z) (q z) := by
      rw [real_inner_comm, inner_sub_right]
    linarith only [hm, hswap]
  have hq_bar := inner_sub_bound_l1 (q zBar) zBar z
  have h_lqp := inner_sub_lqpGrad_diag p μ (zBar := zBar) hz
  have hlin_part :
      inner ℝ (zBar - z) (q z + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z)) =
      inner ℝ (zBar - z) (q z) +
      inner ℝ (zBar - z) (Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z)) :=
    inner_add_right _ _ _
  have hfac_c0 :
      Mθ * (1 + ∑ j : Fin d, |z j - zBar j|) +
        (∑ j : Fin d, |q zBar j|) * (1 + ∑ j : Fin d, |z j - zBar j|) ≤
      (C0 + Mθ) * (1 + ∑ j : Fin d, |z j - zBar j|) := by
    have hsum_nn : 0 ≤ 1 + ∑ j : Fin d, |z j - zBar j| :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hC0_le : C0 ≤ C0 + Mθ := by linarith only [hMθ]
    have h1 :
        Mθ * (1 + ∑ j : Fin d, |z j - zBar j|) +
          (∑ j : Fin d, |q zBar j|) * (1 + ∑ j : Fin d, |z j - zBar j|) =
        C0 * (1 + ∑ j : Fin d, |z j - zBar j|) := by
      rw [hC0]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hC0_le hsum_nn
  linarith only [hz_bar_vi, hθ_bound, hq_mono_test, hq_bar, h_lqp, hlin_part, hfac_c0]

private lemma lqp_vi_S_bound {d : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 < p j)
    {pMin : ℝ} (hpMin_pos : 0 < pMin) (hpMin : ∀ j, pMin ≤ p j)
    {μ : ℝ} (hμ : 0 < μ) {zBar z : EuclideanSpace ℝ (Fin d)}
    (hzBar : zBar ∈ posOrthant d) (hz : z ∈ posOrthant d)
    {C0 Mθ α S_max : ℝ} (hC0 : 0 ≤ C0) (hMθ : 0 ≤ Mθ)
    (hα : α = pMin / (2 * (C0 + Mθ + 1)))
    (hSmax : S_max = (4 / 3 : ℝ) * (C0 + Mθ) * (1 + (d : ℝ) / (2 * α)) + 1)
    (hS_lin : ∑ j : Fin d, p j * (z j - zBar j) ^ 2 * (1 + μ * zBar j / z j) ≤
      (C0 + Mθ) * (1 + ∑ j : Fin d, |z j - zBar j|)) :
    ∑ j : Fin d, p j * (z j - zBar j) ^ 2 * (1 + μ * zBar j / z j) ≤ S_max := by
  let S : ℝ := ∑ j : Fin d, p j * (z j - zBar j) ^ 2 * (1 + μ * zBar j / z j)
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hsum_abs : ∑ j : Fin d, |z j - zBar j| ≤
      ∑ j : Fin d, (1 / (2 * α) + (α / 2) * (z j - zBar j) ^ 2) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq : 0 ≤ (1 - α * |z j - zBar j|) ^ 2 := sq_nonneg _
    have h1 : 2 * α * |z j - zBar j| ≤ 1 + (α * |z j - zBar j|) ^ 2 := by nlinarith only [hsq]
    have h2 : |z j - zBar j| ≤ (1 + (α * |z j - zBar j|) ^ 2) / (2 * α) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [h1])
    have h3 : (1 + (α * |z j - zBar j|) ^ 2) / (2 * α) =
        1 / (2 * α) + (α / 2) * |z j - zBar j| ^ 2 := by
      field_simp [ne_of_gt hα_pos]
    have h4 : |z j - zBar j| ≤ 1 / (2 * α) + (α / 2) * |z j - zBar j| ^ 2 := by
      linarith only [h2, h3]
    rwa [sq_abs] at h4
  have hquad_S : (C0 + Mθ) * (α / 2) * (∑ j : Fin d, (z j - zBar j) ^ 2) ≤ S / 4 := by
    have hcoeff : (C0 + Mθ) * (α / 2) ≤ pMin / 4 := by
      have hcm_nn : 0 ≤ C0 + Mθ := add_nonneg hC0 hMθ
      have hpos : 0 < C0 + Mθ + 1 := by linarith only [hcm_nn]
      have hratio : (C0 + Mθ) / (C0 + Mθ + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith only) (le_of_lt hpos)
      have heq : (C0 + Mθ) * (α / 2) = ((C0 + Mθ) / (C0 + Mθ + 1)) * (pMin / 4) := by
        rw [hα]
        field_simp [ne_of_gt hpos]
        ring
      rw [heq]
      exact mul_le_of_le_one_left (by positivity) hratio
    have hp_sum : pMin * (∑ j : Fin d, (z j - zBar j) ^ 2) ≤ S := by
      dsimp [S]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hzj_pos : 0 < z j := hz j
      have hzbj_pos : 0 < zBar j := hzBar j
      have hfac : 1 ≤ 1 + μ * zBar j / z j := by
        have : 0 ≤ μ * zBar j / z j := by positivity
        linarith only [this]
      have h1 : pMin * (z j - zBar j) ^ 2 ≤ p j * (z j - zBar j) ^ 2 :=
        mul_le_mul_of_nonneg_right (hpMin j) (sq_nonneg _)
      have h2 : p j * (z j - zBar j) ^ 2 ≤
          p j * (z j - zBar j) ^ 2 * (1 + μ * zBar j / z j) :=
        le_mul_of_one_le_right (mul_nonneg (le_of_lt (hp j)) (sq_nonneg _)) hfac
      linarith only [h1, h2]
    have hsum_nonneg : 0 ≤ ∑ j : Fin d, (z j - zBar j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hcoeff hsum_nonneg
    linarith only [h1, hp_sum]
  have hamgm : (C0 + Mθ) * (∑ j : Fin d, |z j - zBar j|) ≤
      (C0 + Mθ) * ((d : ℝ) / (2 * α)) + S / 4 := by
    calc
      (C0 + Mθ) * (∑ j : Fin d, |z j - zBar j|)
        ≤ (C0 + Mθ) * (∑ j : Fin d, (1 / (2 * α) + (α / 2) * (z j - zBar j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_abs (add_nonneg hC0 hMθ)
      _ = (C0 + Mθ) * ((d : ℝ) / (2 * α)) +
          (C0 + Mθ) * (α / 2) * (∑ j : Fin d, (z j - zBar j) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ (C0 + Mθ) * ((d : ℝ) / (2 * α)) + S / 4 := by linarith only [hquad_S]
  have hmul1 : (C0 + Mθ) * (1 + ∑ j : Fin d, |z j - zBar j|) =
      (C0 + Mθ) + (C0 + Mθ) * ∑ j : Fin d, |z j - zBar j| := by ring
  have hmul2 : (C0 + Mθ) * (1 + (d : ℝ) / (2 * α)) =
      (C0 + Mθ) + (C0 + Mθ) * ((d : ℝ) / (2 * α)) := by ring
  change S ≤ S_max
  linarith only [hS_lin, hamgm, hmul1, hmul2, hSmax]

private lemma lqp_vi_term_le_S_max {d : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 < p j)
    {μ S_max : ℝ} (hμ : 0 < μ) {zBar z : EuclideanSpace ℝ (Fin d)}
    (hzBar : zBar ∈ posOrthant d) (hz : z ∈ posOrthant d)
    (hS : ∑ k : Fin d, p k * (z k - zBar k) ^ 2 * (1 + μ * zBar k / z k) ≤ S_max)
    (j : Fin d) :
    p j * (z j - zBar j) ^ 2 * (1 + μ * zBar j / z j) ≤ S_max := by
  refine le_trans (Finset.single_le_sum (f := fun k ↦ p k * (z k - zBar k) ^ 2 *
      (1 + μ * zBar k / z k)) (fun k _ ↦ ?_) (Finset.mem_univ j)) hS
  have hpk : 0 < p k := hp k
  have hzk : 0 < z k := hz k
  have hzbk : 0 < zBar k := hzBar k
  positivity

private lemma lqp_vi_box_interior_eps {p_j pMin μ z_j zBar_j zBarMin S_max eps : ℝ}
    (hp_j : 0 < p_j) (hpMin : pMin ≤ p_j) (hpMin_pos : 0 < pMin)
    (hμ : 0 < μ) (hz_j : 0 < z_j) (hzBarMin_pos : 0 < zBarMin)
    (hzBar_j : zBarMin ≤ zBar_j) (hS_max_pos : 0 < S_max)
    (hterm : p_j * (z_j - zBar_j) ^ 2 * (1 + μ * zBar_j / z_j) ≤ S_max)
    (heps : eps = min (zBarMin / 2) ((pMin * (zBarMin / 2) ^ 2 * μ * zBarMin) / (2 * S_max))) :
    eps < z_j := by
  by_cases hhalf : zBarMin / 2 < z_j
  · exact lt_of_le_of_lt (by rw [heps]; exact min_le_left _ _) hhalf
  · push Not at hhalf
    have hdiff : zBarMin / 2 ≤ zBar_j - z_j := by linarith only [hzBar_j, hhalf]
    have hsq : (zBarMin / 2) ^ 2 ≤ (z_j - zBar_j) ^ 2 := by
      have hsq1 : (zBarMin / 2) ^ 2 ≤ (zBar_j - z_j) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff 2
      have hsq2 : (zBar_j - z_j) ^ 2 = (z_j - zBar_j) ^ 2 := by ring
      linarith only [hsq1, hsq2]
    have h1 : p_j * (z_j - zBar_j) ^ 2 * (μ * zBar_j / z_j) ≤ S_max := by
      have hnn : 0 ≤ p_j * (z_j - zBar_j) ^ 2 := by positivity
      have hexp : p_j * (z_j - zBar_j) ^ 2 * (1 + μ * zBar_j / z_j) =
          p_j * (z_j - zBar_j) ^ 2 + p_j * (z_j - zBar_j) ^ 2 * (μ * zBar_j / z_j) := by ring
      linarith only [hterm, hnn, hexp]
    have h2 : p_j * (z_j - zBar_j) ^ 2 * (μ * zBar_j) ≤ S_max * z_j :=
      (div_le_iff₀ hz_j).mp (by simpa [mul_div_assoc] using h1)
    have ha : pMin * (zBarMin / 2) ^ 2 ≤ p_j * (z_j - zBar_j) ^ 2 :=
      mul_le_mul hpMin hsq (by positivity) (le_of_lt hp_j)
    have hb : μ * zBarMin ≤ μ * zBar_j :=
      mul_le_mul_of_nonneg_left hzBar_j (le_of_lt hμ)
    have h3 : pMin * (zBarMin / 2) ^ 2 * (μ * zBarMin) ≤
        p_j * (z_j - zBar_j) ^ 2 * (μ * zBar_j) :=
      mul_le_mul ha hb (by positivity) (by positivity)
    have hlow : pMin * (zBarMin / 2) ^ 2 * μ * zBarMin ≤ S_max * z_j := by
      have hassoc : pMin * (zBarMin / 2) ^ 2 * μ * zBarMin =
          pMin * (zBarMin / 2) ^ 2 * (μ * zBarMin) := by ring
      linarith only [h2, h3, hassoc]
    have heps2 : eps ≤ (pMin * (zBarMin / 2) ^ 2 * μ * zBarMin) / (2 * S_max) := by
      rw [heps]
      exact min_le_right _ _
    have hpos_num : 0 < pMin * (zBarMin / 2) ^ 2 * μ * zBarMin := by positivity
    have hzj_ge : (pMin * (zBarMin / 2) ^ 2 * μ * zBarMin) / S_max ≤ z_j :=
      (div_le_iff₀ hS_max_pos).mpr (by rw [mul_comm z_j S_max]; exact hlow)
    have h2S : 0 < 2 * S_max := by linarith only [hS_max_pos]
    have hhalf_lt : (pMin * (zBarMin / 2) ^ 2 * μ * zBarMin) / (2 * S_max) <
        (pMin * (zBarMin / 2) ^ 2 * μ * zBarMin) / S_max := by
      rw [div_lt_iff₀ h2S, div_mul_eq_mul_div, lt_div_iff₀ hS_max_pos]
      exact mul_lt_mul_of_pos_left (by linarith only [hS_max_pos]) hpos_num
    linarith only [heps2, hzj_ge, hhalf_lt]

private lemma lqp_vi_box_interior_R {p_j pMin μ z_j zBar_j zBarMax S_max R : ℝ}
    (hp_j : 0 < p_j) (hpMin_pos : 0 < pMin) (hpMin : pMin ≤ p_j)
    (hμ : 0 < μ) (hz_j : 0 < z_j) (hzBar_j_pos : 0 < zBar_j)
    (hzBar_j : zBar_j ≤ zBarMax)
    (hterm : p_j * (z_j - zBar_j) ^ 2 * (1 + μ * zBar_j / z_j) ≤ S_max)
    (hR : R = zBarMax + S_max / pMin + 2) :
    z_j < R := by
  have hfac : 1 ≤ 1 + μ * zBar_j / z_j := by
    have : 0 ≤ μ * zBar_j / z_j := by positivity
    linarith only [this]
  have hsq1 : pMin * (z_j - zBar_j) ^ 2 ≤ p_j * (z_j - zBar_j) ^ 2 :=
    mul_le_mul_of_nonneg_right hpMin (sq_nonneg _)
  have hsq2 : p_j * (z_j - zBar_j) ^ 2 ≤
      p_j * (z_j - zBar_j) ^ 2 * (1 + μ * zBar_j / z_j) :=
    le_mul_of_one_le_right (mul_nonneg (le_of_lt hp_j) (sq_nonneg _)) hfac
  have hsq : pMin * (z_j - zBar_j) ^ 2 ≤ S_max := le_trans (le_trans hsq1 hsq2) hterm
  have hsq_div : (z_j - zBar_j) ^ 2 ≤ S_max / pMin :=
    (le_div_iff₀ hpMin_pos).mpr (by linarith only [hsq])
  have hlin1 : z_j - zBar_j ≤ (z_j - zBar_j) ^ 2 + 1 := by
    have : 0 ≤ (z_j - zBar_j - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith only [this]
  linarith only [hsq_div, hlin1, hzBar_j, hR]

/-- Existence and uniqueness of the positive solution `z \in \mathbb{R}_{++}^d` to the LQP
variational inequality (`Lemma 1`, part 1). -/
theorem existsUnique_posOrthant_lqp_vi {d : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 < p j)
    {μ : ℝ} (hμ : 0 < μ)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq_mono : GameTheory.IsMonotoneOperatorOn (nonnegOrthant d) q)
    (hq_cont : ContinuousOn q (nonnegOrthant d))
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ : ConvexOn ℝ Set.univ θ)
    {zBar : EuclideanSpace ℝ (Fin d)} (hzBar : zBar ∈ posOrthant d) :
    ∃! z : EuclideanSpace ℝ (Fin d), z ∈ posOrthant d ∧
      ∀ v ∈ nonnegOrthant d, 0 ≤ θ v - θ z +
        inner ℝ (v - z) (q z + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z)) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, ⟨fun j ↦ Fin.elim0 j, fun v _ ↦ by
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      simp⟩, fun z ⟨_, _⟩ ↦ Subsingleton.elim z 0⟩
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    obtain ⟨Mθ, hMθ_nonneg, hθ_bound⟩ := convex_sub_le_linear_l1 hθ zBar
    let pMin : ℝ := Finset.univ.inf' Finset.univ_nonempty p
    have hpMin : 0 < pMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hp j
    let zBarMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ zBar j)
    have hzBarMin : 0 < zBarMin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hzBar j
    let zBarMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ zBar j)
    let C0 : ℝ := Mθ + ∑ j : Fin d, |q zBar j|
    have hC0_nonneg : 0 ≤ C0 := add_nonneg hMθ_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    let α : ℝ := pMin / (2 * (C0 + Mθ + 1))
    have hα_pos : 0 < α := by positivity
    let S_max : ℝ := (4 / 3 : ℝ) * (C0 + Mθ) * (1 + (d : ℝ) / (2 * α)) + 1
    have hS_max_pos : 0 < S_max := by positivity
    let R : ℝ := zBarMax + S_max / pMin + 2
    let eps : ℝ := min (zBarMin / 2) ((pMin * (zBarMin / 2) ^ 2 * μ * zBarMin) / (2 * S_max))
    have heps_pos : 0 < eps := lt_min (half_pos hzBarMin) (by positivity)
    have hzBar_K : zBar ∈ lqpBox eps R := fun j ↦ by
      have h1 : zBarMin ≤ zBar j := Finset.inf'_le (fun k ↦ zBar k) (Finset.mem_univ j)
      have h2 : eps ≤ zBarMin / 2 := min_le_left _ _
      have h3 : zBar j ≤ zBarMax := Finset.le_sup' (fun k ↦ zBar k) (Finset.mem_univ j)
      have h4 : 0 ≤ S_max / pMin := by positivity
      exact ⟨by linarith only [hzBarMin, h1, h2], by linarith only [h3, h4]⟩
    have hθ_cont : Continuous θ := by
      rw [← continuousOn_univ]
      simpa using hθ.continuousOn_interior
    obtain ⟨M_val, hM_val⟩ := (isCompact_lqpBox (d := d) eps R).exists_bound_of_continuousOn
      hθ_cont.continuousOn
    let M_epi : ℝ := max M_val (|θ zBar|) + 1
    have hbound_epi : ∀ v ∈ lqpBox eps R, |θ v| ≤ M_epi := fun v hv ↦ by
      have hb := hM_val v hv
      rw [Real.norm_eq_abs] at hb
      exact le_trans hb (le_trans (le_max_left _ _) (by linarith only))
    have hzBar_epi : lqpLiftEpi zBar (θ zBar) ∈ lqpEpiBox eps R M_epi θ :=
      lqp_vi_epi_mem_of_mem hzBar_K (le_trans (le_max_right M_val (|θ zBar|)) (by linarith only))
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ q z + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z)
    have hF_cont : ContinuousOn F (lqpBox eps R) := continuousOn_lqp_vi_op heps_pos hq_cont
    obtain ⟨zs, hzs_vi⟩ := GameTheory.exists_isVariationalInequalitySol_of_compact_convex
      ⟨lqpLiftEpi zBar (θ zBar), hzBar_epi⟩
      (isCompact_lqpEpiBox hθ_cont) (convex_lqpEpiBox hθ)
      (continuousOn_lqp_vi_epi_op hF_cont)
    obtain ⟨hz_K, hz_K_vi⟩ := lqp_vi_epi_sol_to_box_vi F hbound_epi hzs_vi
    let z : EuclideanSpace ℝ (Fin d) := lqpProjX zs
    have hz_pos : z ∈ posOrthant d := fun j ↦ lt_of_lt_of_le heps_pos (hz_K j).1
    have hS_lin : ∑ j : Fin d, p j * (z j - zBar j) ^ 2 * (1 + μ * zBar j / z j) ≤
        (C0 + Mθ) * (1 + ∑ j : Fin d, |z j - zBar j|) :=
      lqp_vi_S_le_linear hq_mono hzBar hz_pos hMθ_nonneg rfl (hθ_bound z) (hz_K_vi zBar hzBar_K)
    have hS_le_max : ∑ j : Fin d, p j * (z j - zBar j) ^ 2 * (1 + μ * zBar j / z j) ≤ S_max :=
      lqp_vi_S_bound hp hpMin (fun j ↦ Finset.inf'_le p (Finset.mem_univ j)) hμ hzBar hz_pos
        hC0_nonneg hMθ_nonneg rfl rfl hS_lin
    have hz_int : ∀ j : Fin d, eps < z j ∧ z j < R := fun j ↦ by
      have hterm := lqp_vi_term_le_S_max hp hμ hzBar hz_pos hS_le_max j
      refine ⟨?_, ?_⟩
      · exact lqp_vi_box_interior_eps (hp j) (Finset.inf'_le p (Finset.mem_univ j)) hpMin hμ
          (hz_pos j) hzBarMin (Finset.inf'_le (fun k ↦ zBar k) (Finset.mem_univ j))
          hS_max_pos hterm rfl
      · exact lqp_vi_box_interior_R (hp j) hpMin (Finset.inf'_le p (Finset.mem_univ j)) hμ
          (hz_pos j) (hzBar j) (Finset.le_sup' (fun k ↦ zBar k) (Finset.mem_univ j)) hterm rfl
    have hz_all_vi := lqp_vi_of_interior_box hθ hz_int hz_K_vi
    exact ⟨z, ⟨hz_pos, hz_all_vi⟩, fun z' ⟨hz'_pos, hz'_vi⟩ ↦
      lqp_vi_unique hp hμ hq_mono hzBar hz'_pos hz_pos hz'_vi hz_all_vi⟩

/-- Fundamental inequality for any positive solution `z \in \mathbb{R}_{++}^d` of the LQP
variational inequality (`Lemma 1`, part 2). -/
theorem lqp_vi_fundamental_ineq {d : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 < p j)
    {μ : ℝ} (hμ : 0 < μ)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {zBar z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ posOrthant d)
    (hsol : ∀ v ∈ nonnegOrthant d, 0 ≤ θ v - θ z +
      inner ℝ (v - z) (q z + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z))) :
    ∀ v ∈ nonnegOrthant d,
      (1 + μ) * inner ℝ (zBar - z) (Matrix.toEuclideanLin (Matrix.diagonal p) (v - z)) -
        μ * inner ℝ (zBar - z) (Matrix.toEuclideanLin (Matrix.diagonal p) (zBar - z)) ≤
      θ v - θ z + inner ℝ (v - z) (q z) := by
  intro v hv
  have hvi := hsol v hv
  have hdiff :
      inner ℝ (v - z) (Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z)) +
        (1 + μ) * inner ℝ (zBar - z) (Matrix.toEuclideanLin (Matrix.diagonal p) (v - z)) -
        μ * inner ℝ (zBar - z) (Matrix.toEuclideanLin (Matrix.diagonal p) (zBar - z)) ≤ 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      toEuclideanLin_diag_apply, PiLp.sub_apply, lqpGrad_apply]
    have hsum_eq :
        (∑ j : Fin d, (p j * ((z j - zBar j) + μ * (zBar j - zBar j ^ 2 / z j))) * (v j - z j)) +
        (1 + μ) * (∑ j : Fin d, (p j * (v j - z j)) * (zBar j - z j)) -
        μ * (∑ j : Fin d, (p j * (zBar j - z j)) * (zBar j - z j)) =
        ∑ j : Fin d, -(p j * μ * (v j / z j) * (z j - zBar j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzj_ne : z j ≠ 0 := ne_of_gt (hz j)
      field_simp [hzj_ne]
      ring
    rw [hsum_eq]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have hpj : 0 < p j := hp j
    have hvj : 0 ≤ v j := hv j
    have hzj : 0 < z j := hz j
    have hterm_nn : 0 ≤ p j * μ * (v j / z j) * (z j - zBar j) ^ 2 := by positivity
    linarith only [hterm_nn]
  have hlin : inner ℝ (v - z)
      (q z + Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z)) =
      inner ℝ (v - z) (q z) +
      inner ℝ (v - z) (Matrix.toEuclideanLin (Matrix.diagonal p) (lqpGrad μ zBar z)) :=
    inner_add_right _ _ _
  linarith only [hvi, hdiff, hlin]

end

end Papers.arxiv_2103_16752
