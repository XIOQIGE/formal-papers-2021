module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Soon-Mo Jung, "Hyers-Ulam stability of isometries on bounded domains",
arXiv:2105.00179 (v1), https://arxiv.org/abs/2105.00179.
Original paper copyright (c) 2021 Soon-Mo Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Topology.MetricSpace.QuasiIsometry
import Papers.arxiv_2105_00179.Defs

/-!
# Sharpness Counterexamples and Refutation of Unnormalized Fickett Bound

This module formalizes counterexamples to the unnormalized statement of Fickett's stability
theorem (Theorem 1.1, eq. (1.3), `main.tex:196`–`206`) on bounded subsets of $\mathbb{R}^n$,
showing that the uniform bound $27 \varepsilon^{1/2^n}$ fails both without an upper bound on
$\mathrm{diam}(D)$ and when $\mathrm{diam}(D) \le 1$ with $\varepsilon > 1$ arbitrarily large.
It also establishes the direct refutation of the literal unnormalized statement together with
non-vacuity of its standing hypotheses on `Metric.closedBall 0 1`.
-/

public section

namespace Papers.arxiv_2105_00179

private lemma midpoint_eq_of_collinear_norms {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p q r : E} {A : ℝ}
    (hrq : ‖r - q‖ = A) (hqp : ‖q - p‖ = A) (hrp : ‖r - p‖ = 2 * A) :
    (2 : ℝ) • q = r + p := by
  have hpara := parallelogram_law_with_norm ℝ (r - q) (q - p)
  have hsum : (r - q) + (q - p) = r - p := sub_add_sub_cancel r q p
  rw [hsum, hrp, hrq, hqp] at hpara
  have hsq_zero : ‖(r - q) - (q - p)‖ ^ 2 = 0 := by nlinarith
  have hnorm_zero : ‖(r - q) - (q - p)‖ = 0 := sq_eq_zero_iff.mp hsq_zero
  have hsub_zero : (r - q) - (q - p) = 0 := norm_eq_zero.mp hnorm_zero
  calc (2 : ℝ) • q = q + q := two_smul ℝ q
    _ = r + p - ((r - q) - (q - p)) := by abel
    _ = r + p := by rw [hsub_zero, sub_zero]

private lemma norm_sq_smul_single_sub_smul_single {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    (a b : ℝ) :
    ‖a • EuclideanSpace.single i₀ (1 : ℝ) - b • EuclideanSpace.single i₁ (1 : ℝ)‖ ^ 2 =
      a ^ 2 + b ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  have horth : inner ℝ (a • e₀) (b • e₁) = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right]
    simp [e₀, e₁, EuclideanSpace.inner_single_right, hne]
  rw [norm_sub_sq_real, horth]
  have ha : ‖a • e₀‖ ^ 2 = a ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    simp [e₀, sq_abs]
  have hb : ‖b • e₁‖ ^ 2 = b ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    simp [e₁, sq_abs]
  linarith

/-- Without an upper bound on $\mathrm{diam}(D)$, Fickett's bound $27 \varepsilon^{1/2^n}$ fails
for every dimension $n \ge 2$ and every $\varepsilon > 0$: there exist a bounded nonempty subset
$D \subseteq \mathbb{R}^n$ and an $\varepsilon$-isometry $f : D \to \mathbb{R}^n$ admitting no
isometry $U : D \to \mathbb{R}^n$ with $\|f(x) - U(x)\| \le 27 \varepsilon^{1/2^n}$ for all
$x \in D$. -/
theorem not_exists_isometry_bound_fickett_of_unbounded_diam {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded D ∧ D.Nonempty ∧
      ∃ f : D → EuclideanSpace ℝ (Fin n), Metric.IsRoughIsometricEmbedding ε f ∧
        ¬ ∃ U : D → EuclideanSpace ℝ (Fin n), Isometry U ∧
          ∀ x : D, ‖f x - U x‖ ≤ 27 * ε ^ ((1 : ℝ) / (2 ^ n : ℝ)) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  let u : ℝ := ε ^ ((1 : ℝ) / (2 ^ n : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hε _
  let B : ℝ := 55 * u
  have hB_pos : 0 < B := by positivity
  let A : ℝ := B ^ 2 / (2 * ε)
  have hA_pos : 0 < A := by positivity
  have h2Aε : 2 * A * ε = B ^ 2 := by
    dsimp [A]
    field_simp [hε.ne']
  let vNeg : EuclideanSpace ℝ (Fin n) := (-A) • e₀
  let vZero : EuclideanSpace ℝ (Fin n) := 0
  let vPos : EuclideanSpace ℝ (Fin n) := A • e₀
  have hvNeg_ne : vNeg ≠ 0 := by
    intro h
    have hnorm : ‖vNeg‖ = 0 := by simp [h]
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_neg, abs_of_pos hA_pos] at hnorm
    linarith
  have hvPos_ne : vPos ≠ 0 := by
    intro h
    have hnorm : ‖vPos‖ = 0 := by simp [h]
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_of_pos hA_pos] at hnorm
    linarith
  let D : Set (EuclideanSpace ℝ (Fin n)) := {vNeg, vZero, vPos}
  have hD_bdd : Bornology.IsBounded D :=
    (((Set.finite_singleton vPos).insert vZero).insert vNeg).isBounded
  have hD_ne : D.Nonempty := ⟨vZero, by simp [D]⟩
  let f : D → EuclideanSpace ℝ (Fin n) := fun x ↦ if x.1 = 0 then B • e₁ else x.1
  have hbend : ∀ s : ℝ, |s| = A →
      |‖B • e₁ - s • e₀‖ - ‖(0 : EuclideanSpace ℝ (Fin n)) - s • e₀‖| ≤ ε := by
    intro s hs
    have hdom : ‖(0 : EuclideanSpace ℝ (Fin n)) - s • e₀‖ = A := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, hs]
    have hcod_sq : ‖B • e₁ - s • e₀‖ ^ 2 = A ^ 2 + B ^ 2 := by
      have hsq := norm_sq_smul_single_sub_smul_single hi₀₁.symm B s
      have hs2 : s ^ 2 = A ^ 2 := by rw [← sq_abs s, hs]
      linarith
    have hlow : A ≤ ‖B • e₁ - s • e₀‖ := by
      rw [← sq_le_sq₀ hA_pos.le (norm_nonneg _)]
      nlinarith
    have hhigh : ‖B • e₁ - s • e₀‖ ≤ A + ε := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
      nlinarith
    rw [hdom, abs_le]
    constructor <;> linarith
  have hf_eps : Metric.IsRoughIsometricEmbedding ε f := by
    rw [isRoughIsometricEmbedding_subtype_iff]
    refine ⟨hε.le, fun x y ↦ ?_⟩
    by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
    · simp [f, hx, hy, hε.le]
    · have hy_cases : y.1 = vNeg ∨ y.1 = vPos := by
        rcases y.2 with hy1 | hmem | hmem
        · exact Or.inl hy1
        · exact absurd hmem hy
        · exact Or.inr hmem
      simp only [f, hx, hy, ↓reduceIte]
      rcases hy_cases with hy_eq | hy_eq
      · rw [hy_eq]
        exact hbend (-A) (by rw [abs_neg, abs_of_pos hA_pos])
      · rw [hy_eq]
        exact hbend A (abs_of_pos hA_pos)
    · have hx_cases : x.1 = vNeg ∨ x.1 = vPos := by
        rcases x.2 with hx1 | hmem | hmem
        · exact Or.inl hx1
        · exact absurd hmem hx
        · exact Or.inr hmem
      simp only [f, hx, hy, ↓reduceIte]
      rw [norm_sub_rev (x.1) (B • e₁), norm_sub_rev x.1 0]
      rcases hx_cases with hx_eq | hx_eq
      · rw [hx_eq]
        exact hbend (-A) (by rw [abs_neg, abs_of_pos hA_pos])
      · rw [hx_eq]
        exact hbend A (abs_of_pos hA_pos)
    · simp [f, hx, hy, hε.le]
  refine ⟨D, hD_bdd, hD_ne, f, hf_eps, ?_⟩
  rintro ⟨U, hU_iso, hU_bound⟩
  let p : D := ⟨vNeg, by simp [D]⟩
  let q : D := ⟨vZero, by simp [D]⟩
  let r : D := ⟨vPos, by simp [D]⟩
  have hrq : ‖U r - U q‖ = A := by
    rw [← dist_eq_norm, hU_iso.dist_eq, Subtype.dist_eq, dist_eq_norm]
    simp [r, q, vPos, vZero, norm_smul, he₀_norm, abs_of_pos hA_pos]
  have hqp : ‖U q - U p‖ = A := by
    rw [← dist_eq_norm, hU_iso.dist_eq, Subtype.dist_eq, dist_eq_norm]
    have hsub : vZero - vNeg = A • e₀ := by simp [vZero, vNeg]
    rw [hsub, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_of_pos hA_pos]
  have hrp : ‖U r - U p‖ = 2 * A := by
    rw [← dist_eq_norm, hU_iso.dist_eq, Subtype.dist_eq, dist_eq_norm]
    have hsub : vPos - vNeg = (2 * A) • e₀ := by
      simp [vPos, vNeg, ← add_smul]
      ring_nf
    rw [hsub, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_of_pos (by positivity)]
  have hmid : (2 : ℝ) • U q = U r + U p := midpoint_eq_of_collinear_norms hrq hqp hrp
  have hfq : f q = B • e₁ := by simp [f, q, vZero]
  have hfr : f r = A • e₀ := by
    simp only [f, r, hvPos_ne, ↓reduceIte]
    rfl
  have hfp : f p = (-A) • e₀ := by
    simp only [f, p, hvNeg_ne, ↓reduceIte]
    rfl
  have hcomb_lhs : (2 : ℝ) • f q - (f r + f p) = (2 * B) • e₁ := by
    rw [hfq, hfr, hfp, neg_smul, add_neg_cancel, sub_zero, smul_smul]
  have hcomb_rhs :
      (2 : ℝ) • f q - (f r + f p) =
        (2 : ℝ) • (f q - U q) - (f r - U r) - (f p - U p) := by
    have hU_zero : (2 : ℝ) • U q - (U r + U p) = 0 := sub_eq_zero.mpr hmid
    calc (2 : ℝ) • f q - (f r + f p)
        = ((2 : ℝ) • (f q - U q) - (f r - U r) - (f p - U p)) +
            ((2 : ℝ) • U q - (U r + U p)) := by
            rw [two_smul ℝ (f q), two_smul ℝ (f q - U q), two_smul ℝ (U q)]
            abel
      _ = (2 : ℝ) • (f q - U q) - (f r - U r) - (f p - U p) := by rw [hU_zero, add_zero]
  have hnorm_lhs : ‖(2 : ℝ) • f q - (f r + f p)‖ = 2 * B := by
    rw [hcomb_lhs, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one, abs_of_pos (by positivity)]
  have hnorm_rhs : ‖(2 : ℝ) • f q - (f r + f p)‖ ≤ 108 * u := by
    rw [hcomb_rhs]
    have htri₁ := norm_sub_le ((2 : ℝ) • (f q - U q) - (f r - U r)) (f p - U p)
    have htri₂ := norm_sub_le ((2 : ℝ) • (f q - U q)) (f r - U r)
    have hsmul : ‖(2 : ℝ) • (f q - U q)‖ = 2 * ‖f q - U q‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
    have hbq := hU_bound q
    have hbr := hU_bound r
    have hbp := hU_bound p
    linarith
  have h2B : 2 * B = 110 * u := by ring
  linarith

/-- Even when $\mathrm{diam}(D) \le 1$, Fickett's bound $27 \varepsilon^{1/2^n}$ requires bounding
$\varepsilon$: for every $n \ge 2$, there exist $\varepsilon > 1$, a bounded subset
$D \subseteq \mathbb{R}^n$ with $\mathrm{diam}(D) \le 1$, and an $\varepsilon$-isometry
$f : D \to \mathbb{R}^n$ admitting no isometry $U : D \to \mathbb{R}^n$ with
$\|f(x) - U(x)\| \le 27 \varepsilon^{1/2^n}$ for all $x \in D$. -/
theorem exists_diam_le_one_not_fickett_of_large_eps {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε : ℝ, 1 < ε ∧
      ∃ D : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded D ∧ Metric.diam D ≤ 1 ∧
          ∃ f : D → EuclideanSpace ℝ (Fin n), Metric.IsRoughIsometricEmbedding ε f ∧
            ¬ ∃ U : D → EuclideanSpace ℝ (Fin n), Isometry U ∧
              ∀ x : D, ‖f x - U x‖ ≤ 27 * ε ^ ((1 : ℝ) / (2 ^ n : ℝ)) := by
  let ε : ℝ := (60 : ℝ) ^ (2 ^ n)
  have h2n_ge : 4 ≤ 2 ^ n :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hε_large : (60 : ℝ) ^ 4 ≤ ε :=
    pow_le_pow_right₀ (by norm_num) h2n_ge
  have hε_gt_one : 1 < ε := by linarith [show (1 : ℝ) < (60 : ℝ) ^ 4 by norm_num]
  have hε_rpow : ε ^ ((1 : ℝ) / (2 ^ n : ℝ)) = 60 := by
    have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
    dsimp [ε]
    rw [← Real.rpow_natCast 60 (2 ^ n), Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel h2n_ne, Real.rpow_one]
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let D : Set (EuclideanSpace ℝ (Fin n)) := {0, e₀}
  have hD_bdd : Bornology.IsBounded D :=
    ((Set.finite_singleton e₀).insert 0).isBounded
  have hD_dist : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ 1 := by
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [he₀_norm]
  have hD_diam : Metric.diam D ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ by
      simpa only [dist_eq_norm] using hD_dist x hx y hy
  let f : D → EuclideanSpace ℝ (Fin n) := fun x ↦ (1 + ε) • x.1
  have hf_eps : Metric.IsRoughIsometricEmbedding ε f := by
    rw [isRoughIsometricEmbedding_subtype_iff]
    have h1ε : 0 ≤ 1 + ε := by linarith
    have hε0 : 0 ≤ ε := by linarith
    refine ⟨hε0, fun x y ↦ ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1ε]
    have hdiff :
        (1 + ε) * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ -
          ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ =
          ε * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ := by ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    calc ε * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ≤ ε * 1 :=
          mul_le_mul_of_nonneg_left (hD_dist x.1 x.2 y.1 y.2) hε0
      _ = ε := mul_one ε
  refine ⟨ε, hε_gt_one, D, hD_bdd, hD_diam, f, hf_eps, ?_⟩
  rintro ⟨U, hU_iso, hU_bound⟩
  let p : D := ⟨0, by simp [D]⟩
  let q : D := ⟨e₀, by simp [D]⟩
  have hU_dist : ‖U q - U p‖ = 1 := by
    rw [← dist_eq_norm, hU_iso.dist_eq, Subtype.dist_eq, dist_eq_norm]
    simp [p, q, he₀_norm]
  have hf_dist : ‖f q - f p‖ = 1 + ε := by
    simp only [f, p, q, smul_zero, sub_zero, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    exact abs_of_pos (by linarith)
  have hsplit : f q - f p = (f q - U q) + (U q - U p) - (f p - U p) := by abel
  have htri₁ := norm_sub_le ((f q - U q) + (U q - U p)) (f p - U p)
  have htri₂ := norm_add_le (f q - U q) (U q - U p)
  have hbq : ‖f q - U q‖ ≤ 27 * 60 := by simpa only [hε_rpow] using hU_bound q
  have hbp : ‖f p - U p‖ ≤ 27 * 60 := by simpa only [hε_rpow] using hU_bound p
  rw [← hsplit, hf_dist] at htri₁
  rw [hU_dist] at htri₂
  linarith [show (60 : ℝ) ^ 4 = 12960000 by norm_num]

/-- Direct refutation of the literal unnormalized statement of Fickett's theorem on arbitrary
bounded subsets $D \subseteq \mathbb{R}^n$ and arbitrary $\varepsilon > 0$. -/
theorem not_fickett_theorem_unnormalized :
    ¬ (∀ (n : ℕ), 2 ≤ n →
      ∀ (D : Set (EuclideanSpace ℝ (Fin n))), Bornology.IsBounded D →
        ∀ (ε : ℝ), 0 < ε →
          ∀ (f : D → EuclideanSpace ℝ (Fin n)), Metric.IsRoughIsometricEmbedding ε f →
            ∃ U : D → EuclideanSpace ℝ (Fin n), Isometry U ∧
              ∀ x : D, ‖f x - U x‖ ≤ 27 * ε ^ ((1 : ℝ) / (2 ^ n : ℝ))) := by
  intro h
  obtain ⟨D, hD_bdd, _, f, hf_eps, hno⟩ :=
    not_exists_isometry_bound_fickett_of_unbounded_diam (le_refl 2) zero_lt_one
  exact hno (h 2 (le_refl 2) D hD_bdd 1 zero_lt_one f hf_eps)

/-- Non-vacuity of the standing hypotheses of the unnormalized Fickett statement: for every
$n \ge 2$ and $\varepsilon > 0$, the closed unit ball `Metric.closedBall 0 1` in $\mathbb{R}^n$
is bounded and nonempty and carries a non-isometric $\varepsilon$-isometry into $\mathbb{R}^n$. -/
theorem fickett_unnormalized_hypotheses_nonempty {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded D ∧ D.Nonempty ∧
      ∃ f : D → EuclideanSpace ℝ (Fin n),
        Metric.IsRoughIsometricEmbedding ε f ∧ ¬ Isometry f := by
  let D : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_closedBall
  have hD_ne : D.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let f : D → EuclideanSpace ℝ (Fin n) := fun x ↦ (1 + ε / 2) • x.1
  have hf_eps : Metric.IsRoughIsometricEmbedding ε f := by
    rw [isRoughIsometricEmbedding_subtype_iff]
    have h1ε : 0 ≤ 1 + ε / 2 := by linarith
    refine ⟨hε.le, fun x y ↦ ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1ε]
    have hdiff :
        (1 + ε / 2) * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ -
          ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ =
          (ε / 2) * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ := by ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    have hx_norm : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp x.2
    have hy_norm : ‖(y : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp y.2
    have hxy : ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ≤ 2 := by
      calc ‖(x : EuclideanSpace ℝ (Fin n)) - y‖
          ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ + ‖(y : EuclideanSpace ℝ (Fin n))‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hx_norm hy_norm
        _ = 2 := by norm_num
    calc (ε / 2) * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ≤ (ε / 2) * 2 :=
          mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = ε := div_mul_cancel₀ ε two_ne_zero
  have hf_not_iso : ¬ Isometry f := by
    intro hf_iso
    let i₀ : Fin n := ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have he₀_mem : e₀ ∈ D := by
      simp [D, Metric.mem_closedBall, dist_zero_right, he₀_norm]
    let p : D := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let q : D := ⟨e₀, he₀_mem⟩
    have hdist_dom : dist q p = 1 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      simp [q, p, he₀_norm]
    have hdist_cod : dist (f q) (f p) = 1 + ε / 2 := by
      rw [dist_eq_norm]
      simp only [f, q, p, smul_zero, sub_zero, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      exact abs_of_pos (by linarith)
    have heq := hf_iso.dist_eq q p
    linarith
  exact ⟨D, hD_bdd, hD_ne, f, hf_eps, hf_not_iso⟩

end Papers.arxiv_2105_00179
