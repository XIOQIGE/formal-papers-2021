module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Christian Brennecke, Per von
   Soosten, Horng-Tzer Yau, "Dynamical Approach to the TAP Equations for the
   Sherrington–Kirkpatrick Model", arXiv:2102.10178, https://arxiv.org/abs/2102.10178, DOI:
   https://doi.org/10.1007/s10955-021-02773-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10178.GaussianSK
public import Papers.arxiv_2102_10178.PolyBounds

import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2102_10178.ConditionalIdentities
import Papers.arxiv_2102_10178.DerivBounds
import Papers.arxiv_2102_10178.Derivatives

/-!
# Bond-Derivative $L^2$ Estimates for SK Mixed-Moment Contraction

Pointwise and Gaussian $L^2$ bounds on single-bond derivatives of unconditioned magnetizations,
two-point correlations, three-point correlations, and the composite magnetization bond derivative
`skDMag` used in the double Gaussian integration-by-parts expansion for mixed-moment contraction,
proved under standard Lean axioms.

## Main declarations

- **Magnetization bond-derivative expression and uniform bounds**:
  `Papers.arxiv_2102_10178.skDMag`,
  `Papers.arxiv_2102_10178.polyDerivBounded_skDMag`,
  `Papers.arxiv_2102_10178.abs_skDMag_le`,
  `Papers.arxiv_2102_10178.abs_deriv_skDMag_mul_skMag_le`.
- **Continuity and integrability of single-bond derivatives**:
  `Papers.arxiv_2102_10178.integrable_of_cont_bounded_tc`,
  `Papers.arxiv_2102_10178.continuous_deriv_bondUpdate`,
  `Papers.arxiv_2102_10178.integrable_deriv_bondUpdate_sq`.
- **Gaussian $L^2$ derivative bound on distinct-site tuples**:
  `Papers.arxiv_2102_10178.ContractionBaseBd`,
  `Papers.arxiv_2102_10178.skDMag_mul_skMag_deriv_sq_integral_le`.

## Source correspondence

In `main.tex`:
- Section 6 (second-order Gaussian integration-by-parts derivative bounds for mixed-moment
  contraction, lines 858–871): `skDMag`, `ContractionBaseBd`,
  `skDMag_mul_skMag_deriv_sq_integral_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset

section BasicHelpers

private noncomputable abbrev skUnif {N : ℕ} (t : ℝ) (w : SKBond N → ℝ) : Fin N → Fin N → ℝ :=
  skScaledMatrix (fun _ ↦ t) w

/-- Every continuous uniformly bounded function on `SKBond N → ℝ` is integrable under
`skStdMeasure N`. -/
theorem integrable_of_cont_bounded_tc {N : ℕ} {f : (SKBond N → ℝ) → ℝ}
    (hf : Continuous f) {M : ℝ} (hbd : ∀ w, |f w| ≤ M) : Integrable f (skStdMeasure N) :=
  (integrable_const M).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hbd w)

private lemma sq_integral_le_of_abs_le_sum {N r : ℕ} {X : (SKBond N → ℝ) → ℝ}
    {f : Fin r → (SKBond N → ℝ) → ℝ} {c : Fin r → ℝ} {C : ℝ}
    (hX_int : Integrable (fun w ↦ (X w) ^ 2) (skStdMeasure N))
    (hf_int : ∀ m, Integrable (fun w ↦ (f m w) ^ 2) (skStdMeasure N))
    (hpt : ∀ w, |X w| ≤ ∑ m : Fin r, c m * |f m w|)
    (hbd : ∀ m, ∫ w, (f m w) ^ 2 ∂skStdMeasure N ≤ C / (N : ℝ)) :
    ∫ w, (X w) ^ 2 ∂skStdMeasure N ≤ (r : ℝ) * (∑ m : Fin r, (c m) ^ 2) * C / (N : ℝ) := by
  have hsq_pt (w : SKBond N → ℝ) :
      (X w) ^ 2 ≤ (r : ℝ) * ∑ m : Fin r, (c m) ^ 2 * (f m w) ^ 2 := by
    have h1 : (X w) ^ 2 ≤ (∑ m : Fin r, c m * |f m w|) ^ 2 := by
      rw [← sq_abs (X w)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt w) 2
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
      (f := fun m ↦ c m * |f m w|)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    refine h1.trans (h2.trans_eq ?_)
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, sq_abs]
  have him := integral_mono hX_int
    ((integrable_finsetSum _ fun m _ ↦ (hf_int m).const_mul ((c m) ^ 2)).const_mul (r : ℝ)) hsq_pt
  rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ (hf_int m).const_mul ((c m) ^ 2)] at him
  have hsum_le : (∑ m : Fin r, ∫ w, (c m) ^ 2 * (f m w) ^ 2 ∂skStdMeasure N) ≤
      (∑ m : Fin r, (c m) ^ 2) * (C / (N : ℝ)) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hbd m) (sq_nonneg (c m))
  exact him.trans ((mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg r)).trans_eq (by ring))

/-- Continuity of the single-bond derivative of a $C^2$ observable `Ψ` evaluated along
`skScaledMatrix s w`. -/
theorem continuous_deriv_bondUpdate {N : ℕ} (s : SKBond N → ℝ) {i k : Fin N}
    (hki : k ≠ i) {Ψ : (Fin N → Fin N → ℝ) → ℝ} (hΨ : ContDiff ℝ 2 Ψ) :
    Continuous (fun w : SKBond N → ℝ ↦
      deriv (fun y ↦ Ψ (skBondUpdate (skScaledMatrix s w) i k y)) (skScaledMatrix s w i k)) := by
  let e : SKBond N := skBondOfNe hki
  have heq (w : SKBond N → ℝ) :
      deriv (fun y ↦ Ψ (skBondUpdate (skScaledMatrix s w) i k y)) (skScaledMatrix s w i k) =
        fderiv ℝ Ψ (skScaledMatrix s w) (skBasisSym e) := by
    let g := skScaledMatrix s w
    let u : SKBond N → ℝ := fun e' ↦ √(s e' / N) * w e'
    have hg_eq : g = skSymMatrix u := rfl
    have hline (y : ℝ) : skBondUpdate g i k y = (g - g i k • skBasisSym e) + y • skBasisSym e := by
      have h1 := skBondUpdate_skSymMatrix_eq_add_smul u e (y - u e)
      rw [← hg_eq, skBondUpdate_skBondOfNe, ← skSymMatrix_skBondOfNe u hki, ← hg_eq] at h1
      rw [show g i k + (y - g i k) = y by ring] at h1; rw [h1, sub_smul]; abel
    have hline_d : HasDerivAt (fun y : ℝ ↦ skBondUpdate g i k y) (skBasisSym e) (g i k) := by
      simp_rw [hline]
      simpa using ((hasDerivAt_id (g i k)).smul_const (skBasisSym e)).const_add
        (g - g i k • skBasisSym e)
    have hd := ((hΨ.differentiable two_ne_zero
      (skBondUpdate g i k (g i k))).hasFDerivAt.comp_hasDerivAt (g i k) hline_d).deriv
    rwa [skBondUpdate_apply_self (skScaledMatrix_symm s w) i k] at hd
  simp_rw [heq]
  exact ((hΨ.continuous_fderiv two_ne_zero).comp (continuous_skScaledMatrix s)).clm_apply
    continuous_const

/-- Square-integrability under `skStdMeasure N` of a uniformly bounded single-bond derivative of a
$C^2$ observable `Ψ`. -/
theorem integrable_deriv_bondUpdate_sq {N : ℕ} (s : SKBond N → ℝ) {i k : Fin N}
    (hki : k ≠ i) {Ψ : (Fin N → Fin N → ℝ) → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {M : ℝ} (hM : ∀ g y, |deriv (fun y' ↦ Ψ (skBondUpdate g i k y')) y| ≤ M) :
    Integrable (fun w ↦ (deriv (fun y ↦ Ψ (skBondUpdate (skScaledMatrix s w) i k y))
      (skScaledMatrix s w i k)) ^ 2) (skStdMeasure N) :=
  integrable_of_cont_bounded_tc ((continuous_deriv_bondUpdate s hki hΨ).pow 2) (M := M ^ 2)
    fun w ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM _ _) 2

end BasicHelpers

section ContractionDerivativesAndBounds

/-- Unconditioned magnetization bond-derivative expression
$\partial_{jk} m_l = m_j m_{kl} + m_k m_{jl} + m_{jkl}$. -/
noncomputable def skDMag {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (j k l : Fin N)
    (g : Fin N → Fin N → ℝ) : ℝ :=
  skMag g h ∅ ∅ τ j * skTwoPt g h ∅ ∅ τ k l +
    skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ j l + skThreePt g h ∅ ∅ τ j k l

/-- Polynomial-derivative boundedness of `skDMag h τ j k l`. -/
theorem polyDerivBounded_skDMag {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (j k l : Fin N) :
    PolyDerivBounded (skDMag h τ j k l) :=
  (((polyDerivBounded_skMag h ∅ ∅ τ j).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ k l)).add
    ((polyDerivBounded_skMag h ∅ ∅ τ k).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ j l))).add
    (polyDerivBounded_skThreePt h ∅ ∅ τ j k l)

/-- Uniform $L^\infty$ bound `|skDMag h τ j k l g| ≤ 12`. -/
theorem abs_skDMag_le {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (j k l : Fin N)
    (g : Fin N → Fin N → ℝ) : |skDMag h τ j k l g| ≤ 12 := by
  have ha : |skMag g h ∅ ∅ τ j * skTwoPt g h ∅ ∅ τ k l| ≤ 2 := by
    rw [abs_mul]; exact (mul_le_mul (abs_skMag_le_one g h ∅ ∅ τ j) (abs_skTwoPt_le g h ∅ ∅ τ k l)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  have hb : |skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ j l| ≤ 2 := by
    rw [abs_mul]; exact (mul_le_mul (abs_skMag_le_one g h ∅ ∅ τ k) (abs_skTwoPt_le g h ∅ ∅ τ j l)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  have h3 := abs_skThreePt_le g h ∅ ∅ τ j k l
  dsimp [skDMag]
  linarith [abs_add_le (skMag g h ∅ ∅ τ j * skTwoPt g h ∅ ∅ τ k l)
    (skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ j l),
    abs_add_le (skMag g h ∅ ∅ τ j * skTwoPt g h ∅ ∅ τ k l +
      skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ j l) (skThreePt g h ∅ ∅ τ j k l)]

private lemma skThreePt_eq_expect_sub {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) (a b c : Fin N) :
    skThreePt g h A B τ a b c =
      skExpect g h A B τ (fun σ ↦ isingSpin (σ a) * isingSpin (σ b) * isingSpin (σ c)) -
        skMag g h A B τ a * skTwoPt g h A B τ b c - skMag g h A B τ b * skTwoPt g h A B τ a c -
        skMag g h A B τ c * skTwoPt g h A B τ a b -
        skMag g h A B τ a * skMag g h A B τ b * skMag g h A B τ c := by
  rw [skThreePt_def, skTwoPt_def, skTwoPt_def, skTwoPt_def]
  have hexp :
      (fun σ : Fin N → Bool ↦
        (isingSpin (σ a) - skMag g h A B τ a) *
        (isingSpin (σ b) - skMag g h A B τ b) * (isingSpin (σ c) - skMag g h A B τ c)) =
      fun σ ↦ isingSpin (σ a) * isingSpin (σ b) * isingSpin (σ c) -
        skMag g h A B τ a * (isingSpin (σ b) * isingSpin (σ c)) -
        skMag g h A B τ b * (isingSpin (σ a) * isingSpin (σ c)) -
        skMag g h A B τ c * (isingSpin (σ a) * isingSpin (σ b)) +
        skMag g h A B τ b * skMag g h A B τ c * isingSpin (σ a) +
        skMag g h A B τ a * skMag g h A B τ c * isingSpin (σ b) +
        skMag g h A B τ a * skMag g h A B τ b * isingSpin (σ c) -
        skMag g h A B τ a * skMag g h A B τ b * skMag g h A B τ c := by ext σ; ring
  rw [hexp, skExpect_sub, skExpect_add, skExpect_add, skExpect_add, skExpect_sub, skExpect_sub,
    skExpect_sub, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul,
    skExpect_smul, skExpect_const, ← skMag_def, ← skMag_def, ← skMag_def]; ring

private lemma abs_deriv_mul_le_tc {f1 f2 : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f1) (hf2 : ContDiff ℝ 1 f2)
    {B1 D1 B2 D2 y : ℝ} (hb1 : |f1 y| ≤ B1) (hd1 : |deriv f1 y| ≤ D1)
    (hb2 : |f2 y| ≤ B2) (hd2 : |deriv f2 y| ≤ D2) :
    |deriv (fun y' ↦ f1 y' * f2 y') y| ≤ D1 * B2 + B1 * D2 := by
  rw [((hf1.differentiable one_ne_zero y).hasDerivAt.fun_mul
    (hf2.differentiable one_ne_zero y).hasDerivAt).deriv]
  have h1 : |deriv f1 y * f2 y| ≤ D1 * B2 := by
    rw [abs_mul]; exact mul_le_mul hd1 hb2 (abs_nonneg _) (le_trans (abs_nonneg _) hd1)
  have h2 : |f1 y * deriv f2 y| ≤ B1 * D2 := by
    rw [abs_mul]; exact mul_le_mul hb1 hd2 (abs_nonneg _) (le_trans (abs_nonneg _) hb1)
  linarith [abs_add_le (deriv f1 y * f2 y) (f1 y * deriv f2 y)]

private lemma abs_deriv_skThreePt_bondUpdate_le {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i k : Fin N) (τ : Fin N → Bool) (a b c : Fin N) (y : ℝ) :
    |deriv (fun y' ↦ skThreePt (skBondUpdate g i k y') h A B τ a b c) y| ≤ 38 := by
  let u := fun y' ↦ skExpect (skBondUpdate g i k y') h A B τ
    (fun σ ↦ isingSpin (σ a) * isingSpin (σ b) * isingSpin (σ c))
  let m (q : Fin N) := fun y' ↦ skMag (skBondUpdate g i k y') h A B τ q
  let tp (q r : Fin N) := fun y' ↦ skTwoPt (skBondUpdate g i k y') h A B τ q r
  have hcu : ContDiff ℝ 1 u := (contDiff_skExpect h A B τ _).comp (contDiff_skBondUpdate g i k)
  have hcm (q : Fin N) : ContDiff ℝ 1 (m q) :=
    (contDiff_skMag h A B τ q).comp (contDiff_skBondUpdate g i k)
  have hctp (q r : Fin N) : ContDiff ℝ 1 (tp q r) :=
    (contDiff_skTwoPt h A B τ q r).comp (contDiff_skBondUpdate g i k)
  have hfn : (fun y' ↦ skThreePt (skBondUpdate g i k y') h A B τ a b c) = fun y' ↦
      u y' - m a y' * tp b c y' - m b y' * tp a c y' - m c y' * tp a b y' -
        m a y' * m b y' * m c y' := funext fun y' ↦ skThreePt_eq_expect_sub _ h A B τ a b c
  have hd_u := (hcu.differentiable one_ne_zero y).hasDerivAt
  have hd_mt (q r s : Fin N) := ((hcm q).differentiable one_ne_zero y).hasDerivAt.fun_mul
    ((hctp r s).differentiable one_ne_zero y).hasDerivAt
  have hd_mmm := (((hcm a).differentiable one_ne_zero y).hasDerivAt.fun_mul
    ((hcm b).differentiable one_ne_zero y).hasDerivAt).fun_mul
    ((hcm c).differentiable one_ne_zero y).hasDerivAt
  rw [hfn, ((((hd_u.fun_sub (hd_mt a b c)).fun_sub (hd_mt b a c)).fun_sub (hd_mt c a b)).fun_sub
    hd_mmm).deriv]
  have hbu : |deriv u y| ≤ 2 := by
    simpa [u] using abs_deriv_skExpect_bondUpdate_le g h A B i k τ zero_le_one
      (fun σ ↦ by rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, abs_isingSpin]; norm_num) y
  have hmt (q r s : Fin N) : |deriv (fun y' ↦ m q y' * tp r s y') y| ≤ 10 := by
    simpa only [← (hd_mt q r s).deriv] using
      (abs_deriv_mul_le_tc (hcm q) (hctp r s) (abs_skMag_le_one (skBondUpdate g i k y) h A B τ q)
        (abs_deriv_skMag_bondUpdate_le g h A B i k τ q y)
        (abs_skTwoPt_le (skBondUpdate g i k y) h A B τ r s)
        (abs_deriv_skTwoPt_bondUpdate_le g h A B i k τ r s y)).trans_eq (by norm_num)
  have hmmm : |deriv (fun y' ↦ (m a y' * m b y') * m c y') y| ≤ 6 := by
    have hab : |deriv (fun y' ↦ m a y' * m b y') y| ≤ 4 :=
      (abs_deriv_mul_le_tc (hcm a) (hcm b) (abs_skMag_le_one (skBondUpdate g i k y) h A B τ a)
        (abs_deriv_skMag_bondUpdate_le g h A B i k τ a y)
        (abs_skMag_le_one (skBondUpdate g i k y) h A B τ b)
        (abs_deriv_skMag_bondUpdate_le g h A B i k τ b y)).trans_eq (by norm_num)
    have h12 : |m a y * m b y| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul (abs_skMag_le_one (skBondUpdate g i k y) h A B τ a)
        (abs_skMag_le_one (skBondUpdate g i k y) h A B τ b) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    simpa only [← hd_mmm.deriv] using
      (abs_deriv_mul_le_tc ((hcm a).mul (hcm b)) (hcm c) h12 hab
        (abs_skMag_le_one (skBondUpdate g i k y) h A B τ c)
        (abs_deriv_skMag_bondUpdate_le g h A B i k τ c y)).trans_eq (by norm_num)
  have h1 := abs_sub (deriv u y) (deriv (m a) y * tp b c y + m a y * deriv (tp b c) y)
  have h2 := abs_sub (deriv u y - (deriv (m a) y * tp b c y + m a y * deriv (tp b c) y))
    (deriv (m b) y * tp a c y + m b y * deriv (tp a c) y)
  have h3 := abs_sub (deriv u y - (deriv (m a) y * tp b c y + m a y * deriv (tp b c) y) -
    (deriv (m b) y * tp a c y + m b y * deriv (tp a c) y))
    (deriv (m c) y * tp a b y + m c y * deriv (tp a b) y)
  have h4 := abs_sub (deriv u y - (deriv (m a) y * tp b c y + m a y * deriv (tp b c) y) -
    (deriv (m b) y * tp a c y + m b y * deriv (tp a c) y) -
    (deriv (m c) y * tp a b y + m c y * deriv (tp a b) y))
    ((deriv (m a) y * m b y + m a y * deriv (m b) y) * m c y + m a y * m b y * deriv (m c) y)
  have hm_a := hmt a b c; have hm_b := hmt b a c; have hm_c := hmt c a b
  rw [(hd_mt a b c).deriv] at hm_a; rw [(hd_mt b a c).deriv] at hm_b
  rw [(hd_mt c a b).deriv] at hm_c; rw [hd_mmm.deriv] at hmmm
  linarith

/-- Uniform bound `|∂_{j k₂} (skDMag h τ j k₁ l₁ * m_{l₂})| ≤ 82` along a single-bond update. -/
theorem abs_deriv_skDMag_mul_skMag_le {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (τ : Fin N → Bool) (j k₁ k₂ l₁ l₂ : Fin N) (y : ℝ) :
    |deriv (fun y' ↦ skDMag h τ j k₁ l₁ (skBondUpdate g j k₂ y') *
      skMag (skBondUpdate g j k₂ y') h ∅ ∅ τ l₂) y| ≤ 82 := by
  let dm := fun y' ↦ skDMag h τ j k₁ l₁ (skBondUpdate g j k₂ y')
  let m (q : Fin N) := fun y' ↦ skMag (skBondUpdate g j k₂ y') h ∅ ∅ τ q
  let tp (q r : Fin N) := fun y' ↦ skTwoPt (skBondUpdate g j k₂ y') h ∅ ∅ τ q r
  let th := fun y' ↦ skThreePt (skBondUpdate g j k₂ y') h ∅ ∅ τ j k₁ l₁
  have hcm (q : Fin N) : ContDiff ℝ 1 (m q) :=
    (contDiff_skMag h ∅ ∅ τ q).comp (contDiff_skBondUpdate g j k₂)
  have hct (q r : Fin N) : ContDiff ℝ 1 (tp q r) :=
    (contDiff_skTwoPt h ∅ ∅ τ q r).comp (contDiff_skBondUpdate g j k₂)
  have hcth : ContDiff ℝ 1 th :=
    (contDiff_skThreePt h ∅ ∅ τ j k₁ l₁).comp (contDiff_skBondUpdate g j k₂)
  have hdm : ContDiff ℝ 1 dm := (((hcm j).mul (hct k₁ l₁)).add ((hcm k₁).mul (hct j l₁))).add hcth
  have hd_dm : |deriv dm y| ≤ 58 := by
    have h1 : |deriv (fun y' ↦ m j y' * tp k₁ l₁ y') y| ≤ 10 :=
      (abs_deriv_mul_le_tc (hcm j) (hct k₁ l₁)
        (abs_skMag_le_one (skBondUpdate g j k₂ y) h ∅ ∅ τ j)
        (abs_deriv_skMag_bondUpdate_le g h ∅ ∅ j k₂ τ j y)
        (abs_skTwoPt_le (skBondUpdate g j k₂ y) h ∅ ∅ τ k₁ l₁)
        (abs_deriv_skTwoPt_bondUpdate_le g h ∅ ∅ j k₂ τ k₁ l₁ y)).trans_eq (by norm_num)
    have h2 : |deriv (fun y' ↦ m k₁ y' * tp j l₁ y') y| ≤ 10 :=
      (abs_deriv_mul_le_tc (hcm k₁) (hct j l₁)
        (abs_skMag_le_one (skBondUpdate g j k₂ y) h ∅ ∅ τ k₁)
        (abs_deriv_skMag_bondUpdate_le g h ∅ ∅ j k₂ τ k₁ y)
        (abs_skTwoPt_le (skBondUpdate g j k₂ y) h ∅ ∅ τ j l₁)
        (abs_deriv_skTwoPt_bondUpdate_le g h ∅ ∅ j k₂ τ j l₁ y)).trans_eq (by norm_num)
    have h3 : |deriv th y| ≤ 38 := abs_deriv_skThreePt_bondUpdate_le g h ∅ ∅ j k₂ τ j k₁ l₁ y
    have hd1 := (((hcm j).mul (hct k₁ l₁)).differentiable one_ne_zero y).hasDerivAt
    have hd2 := (((hcm k₁).mul (hct j l₁)).differentiable one_ne_zero y).hasDerivAt
    have hd3 := (hcth.differentiable one_ne_zero y).hasDerivAt
    rw [show deriv dm y = deriv (fun y' ↦ m j y' * tp k₁ l₁ y') y +
        deriv (fun y' ↦ m k₁ y' * tp j l₁ y') y + deriv th y from
      ((hd1.fun_add hd2).fun_add hd3).deriv]
    linarith [abs_add_le (deriv (fun y' ↦ m j y' * tp k₁ l₁ y') y)
      (deriv (fun y' ↦ m k₁ y' * tp j l₁ y') y),
      abs_add_le (deriv (fun y' ↦ m j y' * tp k₁ l₁ y') y +
        deriv (fun y' ↦ m k₁ y' * tp j l₁ y') y) (deriv th y)]
  exact (abs_deriv_mul_le_tc hdm (hcm l₂) (abs_skDMag_le h τ j k₁ l₁ _) hd_dm
    (abs_skMag_le_one (skBondUpdate g j k₂ y) h ∅ ∅ τ l₂)
    (abs_deriv_skMag_bondUpdate_le g h ∅ ∅ j k₂ τ l₂ y)).trans_eq (by norm_num)

/-- Bundled $O(1/N)$ second-moment hypotheses on two-point correlations, three-point correlations,
and spin-flip differences $\delta_a m_b^{[A \cup \{a\}, B]}$ at fixed `(N, t, h)`. -/
def ContractionBaseBd (N : ℕ) (t h C : ℝ) : Prop :=
  (∀ A B (τ' : Fin N → Bool) {a b : Fin N}, a ≠ b →
    ∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h A B τ' a b) ^ 2
      ∂skStdMeasure N ≤ C / (N : ℝ)) ∧
  (∀ A B (τ' : Fin N → Bool) {a b c : Fin N}, a ≠ b → a ≠ c → b ≠ c →
    ∫ w, (skThreePt (skScaledMatrix (fun _ ↦ t) w) h A B τ' a b c) ^ 2
      ∂skStdMeasure N ≤ C / (N : ℝ)) ∧
  (∀ A B (τ' : Fin N → Bool) {a b : Fin N}, a ≠ b → a ∉ A → a ∉ B →
    ∫ w, (skDelta a (fun τ₀ ↦ skMag (skScaledMatrix (fun _ ↦ t) w) h (insert a A) B τ₀ b) τ') ^ 2
      ∂skStdMeasure N ≤ C / (N : ℝ))

private lemma skTwoPt_uncond_deriv_sq_integral_le {N : ℕ} {t C_base : ℝ}
    (h : ℝ) (τ : Fin N → Bool) {j k₂ k₁ l₁ : Fin N}
    (hjk2 : j ≠ k₂) (hk1j : k₁ ≠ j) (hk1k2 : k₁ ≠ k₂)
    (hk1l1 : k₁ ≠ l₁) (hk2l1 : k₂ ≠ l₁) (hjl1 : j ≠ l₁)
    (hbd : ContractionBaseBd N t h C_base) :
    ∫ w, (deriv (fun y ↦ skTwoPt (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ k₁ l₁)
      (skUnif t w j k₂)) ^ 2 ∂skStdMeasure N ≤ (8085 / 2) * C_base / (N : ℝ) := by
  let s : SKBond N → ℝ := fun _ ↦ t
  let τp := Function.update τ k₁ true; let τm := Function.update τ k₁ false
  let f : Fin 7 → (SKBond N → ℝ) → ℝ :=
    ![fun w ↦ skDelta k₁ (fun τ' ↦ skMag (skUnif t w) h {k₁} ∅ τ' l₁) τ,
      fun w ↦ skTwoPt (skUnif t w) h {k₁} ∅ τp k₂ l₁,
      fun w ↦ skTwoPt (skUnif t w) h {k₁} ∅ τm k₂ l₁,
      fun w ↦ skTwoPt (skUnif t w) h {k₁} ∅ τp j l₁,
      fun w ↦ skTwoPt (skUnif t w) h {k₁} ∅ τm j l₁,
      fun w ↦ skThreePt (skUnif t w) h {k₁} ∅ τp j k₂ l₁,
      fun w ↦ skThreePt (skUnif t w) h {k₁} ∅ τm j k₂ l₁]
  let c : Fin 7 → ℝ := ![24, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2]
  have hf_int (m : Fin 7) : Integrable (fun w ↦ (f m w) ^ 2) (skStdMeasure N) := by
    fin_cases m
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (polyDerivBounded_skDelta k₁ (fun τ' ↦ polyDerivBounded_skMag h {k₁} ∅ τ' l₁) τ).sq
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (polyDerivBounded_skTwoPt h {k₁} ∅ τp k₂ l₁).sq
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (polyDerivBounded_skTwoPt h {k₁} ∅ τm k₂ l₁).sq
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (polyDerivBounded_skTwoPt h {k₁} ∅ τp j l₁).sq
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (polyDerivBounded_skTwoPt h {k₁} ∅ τm j l₁).sq
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (polyDerivBounded_skThreePt h {k₁} ∅ τp j k₂ l₁).sq
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (polyDerivBounded_skThreePt h {k₁} ∅ τm j k₂ l₁).sq
  have hpt (w : SKBond N → ℝ) :
      |deriv (fun y ↦ skTwoPt (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ k₁ l₁)
        (skUnif t w j k₂)| ≤ ∑ m : Fin 7, c m * |f m w| := by
    let g := skUnif t w
    have hd := hasDerivAt_skTwoPt_bondUpdate_uncond (skScaledMatrix_symm s w) h hjk2 hk1j hk1k2
      τ l₁ (g j k₂)
    rw [skBondUpdate_apply_self (skScaledMatrix_symm s w) j k₂] at hd; rw [hd.deriv]
    have h1 : |-2 * skMag g h ∅ ∅ τ k₁ * skDMag h τ j k₂ k₁ g * f 0 w| ≤ 24 * |f 0 w| := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
      have h24 : 2 * |skMag g h ∅ ∅ τ k₁| * |skDMag h τ j k₂ k₁ g| ≤ 24 := by
        have := abs_skMag_le_one g h ∅ ∅ τ k₁; have := abs_skDMag_le h τ j k₂ k₁ g
        nlinarith [abs_nonneg (skMag g h ∅ ∅ τ k₁)]
      exact mul_le_mul_of_nonneg_right h24 (abs_nonneg _)
    have hvar : |1 - (skMag g h ∅ ∅ τ k₁) ^ 2| ≤ 1 := by
      have := abs_le.mp (abs_skMag_le_one g h ∅ ∅ τ k₁); rw [abs_le]; constructor <;> nlinarith
    have hbr (τ' : Fin N → Bool) :
        |skMag g h {k₁} ∅ τ' j * skTwoPt g h {k₁} ∅ τ' k₂ l₁ +
          skMag g h {k₁} ∅ τ' k₂ * skTwoPt g h {k₁} ∅ τ' j l₁ +
          skThreePt g h {k₁} ∅ τ' j k₂ l₁| ≤
        |skTwoPt g h {k₁} ∅ τ' k₂ l₁| + |skTwoPt g h {k₁} ∅ τ' j l₁| +
          |skThreePt g h {k₁} ∅ τ' j k₂ l₁| := by
      have ha : |skMag g h {k₁} ∅ τ' j * skTwoPt g h {k₁} ∅ τ' k₂ l₁| ≤
          |skTwoPt g h {k₁} ∅ τ' k₂ l₁| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_skMag_le_one _ _ _ _ _ _)
      have hb : |skMag g h {k₁} ∅ τ' k₂ * skTwoPt g h {k₁} ∅ τ' j l₁| ≤
          |skTwoPt g h {k₁} ∅ τ' j l₁| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_skMag_le_one _ _ _ _ _ _)
      linarith [abs_add_le (skMag g h {k₁} ∅ τ' j * skTwoPt g h {k₁} ∅ τ' k₂ l₁)
        (skMag g h {k₁} ∅ τ' k₂ * skTwoPt g h {k₁} ∅ τ' j l₁),
        abs_add_le (skMag g h {k₁} ∅ τ' j * skTwoPt g h {k₁} ∅ τ' k₂ l₁ +
          skMag g h {k₁} ∅ τ' k₂ * skTwoPt g h {k₁} ∅ τ' j l₁) (skThreePt g h {k₁} ∅ τ' j k₂ l₁)]
    have h2 : |(1 - (skMag g h ∅ ∅ τ k₁) ^ 2) * skDelta k₁ (fun τ' ↦
        skMag g h {k₁} ∅ τ' j * skTwoPt g h {k₁} ∅ τ' k₂ l₁ +
        skMag g h {k₁} ∅ τ' k₂ * skTwoPt g h {k₁} ∅ τ' j l₁ +
        skThreePt g h {k₁} ∅ τ' j k₂ l₁) τ| ≤
        (1 / 2 : ℝ) * (|f 1 w| + |f 2 w| + |f 3 w| + |f 4 w| + |f 5 w| + |f 6 w|) := by
      rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) hvar).trans ?_
      rw [skDelta_def, abs_mul, abs_of_nonneg (by positivity)]
      have hsub := abs_sub
        (skMag g h {k₁} ∅ τp j * skTwoPt g h {k₁} ∅ τp k₂ l₁ +
          skMag g h {k₁} ∅ τp k₂ * skTwoPt g h {k₁} ∅ τp j l₁ + skThreePt g h {k₁} ∅ τp j k₂ l₁)
        (skMag g h {k₁} ∅ τm j * skTwoPt g h {k₁} ∅ τm k₂ l₁ +
          skMag g h {k₁} ∅ τm k₂ * skTwoPt g h {k₁} ∅ τm j l₁ + skThreePt g h {k₁} ∅ τm j k₂ l₁)
      have hsum := add_le_add (hbr τp) (hbr τm); dsimp [f, g]; linarith
    have hc_sum : (∑ m : Fin 7, c m * |f m w|) = 24 * |f 0 w| +
        (1 / 2 : ℝ) * (|f 1 w| + |f 2 w| + |f 3 w| + |f 4 w| + |f 5 w| + |f 6 w|) := by
      simp [Fin.sum_univ_succ, c]; ring
    rw [hc_sum]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hbd_m (m : Fin 7) : ∫ w, (f m w) ^ 2 ∂skStdMeasure N ≤ C_base / (N : ℝ) := by
    fin_cases m
    · simpa [f] using hbd.2.2 ∅ ∅ τ hk1l1 (Finset.notMem_empty k₁) (Finset.notMem_empty k₁)
    · exact hbd.1 {k₁} ∅ τp hk2l1
    · exact hbd.1 {k₁} ∅ τm hk2l1
    · exact hbd.1 {k₁} ∅ τp hjl1
    · exact hbd.1 {k₁} ∅ τm hjl1
    · exact hbd.2.1 {k₁} ∅ τp hjk2 hjl1 hk2l1
    · exact hbd.2.1 {k₁} ∅ τm hjk2 hjl1 hk2l1
  refine (sq_integral_le_of_abs_le_sum (integrable_deriv_bondUpdate_sq (fun _ ↦ t) hjk2.symm
    (contDiff_skTwoPt h ∅ ∅ τ k₁ l₁) (M := 6)
    (fun g y ↦ abs_deriv_skTwoPt_bondUpdate_le g h ∅ ∅ j k₂ τ k₁ l₁ y))
    hf_int hpt hbd_m).trans_eq ?_
  simp [Fin.sum_univ_succ, c]; ring

private lemma skTwoPt_pair_deriv_sq_integral_le {N : ℕ} {t C_base : ℝ}
    (h : ℝ) (τ : Fin N → Bool) {j k₂ l₁ : Fin N}
    (hjk2 : j ≠ k₂) (hjl1 : j ≠ l₁) (hk2l1 : k₂ ≠ l₁)
    (hbd : ContractionBaseBd N t h C_base) :
    ∫ w, (deriv (fun y ↦ skTwoPt (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ j l₁)
      (skUnif t w j k₂)) ^ 2 ∂skStdMeasure N ≤ 2710 * C_base / (N : ℝ) := by
  let s : SKBond N → ℝ := fun _ ↦ t
  let τp := Function.update τ l₁ true; let τm := Function.update τ l₁ false
  let f : Fin 4 → (SKBond N → ℝ) → ℝ :=
    ![fun w ↦ skDelta l₁ (fun τ' ↦ skMag (skUnif t w) h {l₁} ∅ τ' j) τ,
      fun w ↦ skDelta l₁ (fun τ' ↦ skMag (skUnif t w) h {l₁} ∅ τ' k₂) τ,
      fun w ↦ skTwoPt (skUnif t w) h {l₁} ∅ τp k₂ j,
      fun w ↦ skTwoPt (skUnif t w) h {l₁} ∅ τm k₂ j]
  let c : Fin 4 → ℝ := ![26, 1, 1 / 2, 1 / 2]
  have hf_int (m : Fin 4) : Integrable (fun w ↦ (f m w) ^ 2) (skStdMeasure N) := by
    fin_cases m
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (polyDerivBounded_skDelta l₁ (fun τ' ↦ polyDerivBounded_skMag h {l₁} ∅ τ' j) τ).sq
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (polyDerivBounded_skDelta l₁ (fun τ' ↦ polyDerivBounded_skMag h {l₁} ∅ τ' k₂) τ).sq
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (polyDerivBounded_skTwoPt h {l₁} ∅ τp k₂ j).sq
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (polyDerivBounded_skTwoPt h {l₁} ∅ τm k₂ j).sq
  have hpt (w : SKBond N → ℝ) :
      |deriv (fun y ↦ skTwoPt (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ j l₁)
        (skUnif t w j k₂)| ≤ ∑ m : Fin 4, c m * |f m w| := by
    let g := skUnif t w
    have hsym : ∀ a b, g b a = g a b := skScaledMatrix_symm s w
    have hd := hasDerivAt_skTwoPt_bondUpdate_of_ne_pair hsym h
      hjk2.symm hk2l1.symm hjl1.symm τ (g k₂ j)
    have hswap (y : ℝ) : skBondUpdate g j k₂ y = skBondUpdate g k₂ j y := by
      ext a b; simp only [skBondUpdate_def, or_comm]
    have hX_eq : deriv (fun y ↦ skTwoPt (skBondUpdate g j k₂ y) h ∅ ∅ τ j l₁) (g j k₂) =
        deriv (fun y' ↦ skTwoPt (skBondUpdate g k₂ j y') h ∅ ∅ τ j l₁) (g k₂ j) := by
      simp_rw [hswap]; rw [hsym k₂ j]
    rw [hX_eq, hd.deriv, skBondUpdate_apply_self hsym k₂ j,
      skTwoPt_symm g h ∅ ∅ τ j l₁, skThreePt_symm_snd_thd g h ∅ ∅ τ k₂ j l₁]
    have h1 : |-2 * skMag g h ∅ ∅ τ l₁ * skDMag h τ k₂ j l₁ g * f 0 w| ≤ 24 * |f 0 w| := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
      have h24 : 2 * |skMag g h ∅ ∅ τ l₁| * |skDMag h τ k₂ j l₁ g| ≤ 24 := by
        have := abs_skMag_le_one g h ∅ ∅ τ l₁; have := abs_skDMag_le h τ k₂ j l₁ g
        nlinarith [abs_nonneg (skMag g h ∅ ∅ τ l₁)]
      exact mul_le_mul_of_nonneg_right h24 (abs_nonneg _)
    have hvar : |1 - (skMag g h ∅ ∅ τ l₁) ^ 2| ≤ 1 := by
      have := abs_le.mp (abs_skMag_le_one g h ∅ ∅ τ l₁); rw [abs_le]; constructor <;> nlinarith
    have h2 : |(1 - (skMag g h ∅ ∅ τ l₁) ^ 2) * skDelta l₁ (fun τ' ↦
        (1 - (skMag g h {l₁} ∅ τ' j) ^ 2) * skMag g h {l₁} ∅ τ' k₂ -
          skMag g h {l₁} ∅ τ' j * skTwoPt g h {l₁} ∅ τ' k₂ j) τ| ≤
        2 * |f 0 w| + |f 1 w| + (1 / 2 : ℝ) * (|f 2 w| + |f 3 w|) := by
      rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) hvar).trans ?_
      let ap := skMag g h {l₁} ∅ τp j; let am := skMag g h {l₁} ∅ τm j
      let bm := skMag g h {l₁} ∅ τm k₂
      let cp := skTwoPt g h {l₁} ∅ τp k₂ j; let cm := skTwoPt g h {l₁} ∅ τm k₂ j
      have hid : skDelta l₁ (fun τ' ↦ (1 - (skMag g h {l₁} ∅ τ' j) ^ 2) *
          skMag g h {l₁} ∅ τ' k₂ - skMag g h {l₁} ∅ τ' j * skTwoPt g h {l₁} ∅ τ' k₂ j) τ =
          (1 - ap ^ 2) * f 1 w - (ap + am) * f 0 w * bm -
            (1 / 2 : ℝ) * (ap * cp - am * cm) := by
        dsimp [f, g, ap, am, bm, cp, cm, skDelta_def, τp, τm]; ring
      rw [hid]
      have h1a : |(1 - ap ^ 2) * f 1 w| ≤ |f 1 w| := by
        have hap : |1 - ap ^ 2| ≤ 1 := by
          have := abs_le.mp (abs_skMag_le_one g h {l₁} ∅ τp j)
          rw [abs_le]; constructor <;> nlinarith
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hap
      have h2a : |(ap + am) * f 0 w * bm| ≤ 2 * |f 0 w| := by
        rw [abs_mul, abs_mul]
        have hapm : |ap + am| ≤ 1 + 1 := (abs_add_le ap am).trans
          (add_le_add (abs_skMag_le_one g h {l₁} ∅ τp j) (abs_skMag_le_one g h {l₁} ∅ τm j))
        have hbm : |bm| ≤ 1 := abs_skMag_le_one g h {l₁} ∅ τm k₂
        exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hbm).trans
          ((mul_le_mul_of_nonneg_right hapm (abs_nonneg _)).trans_eq (by ring))
      have h3a : |(1 / 2 : ℝ) * (ap * cp - am * cm)| ≤ (1 / 2 : ℝ) * (|f 2 w| + |f 3 w|) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcp : |ap * cp| ≤ |f 2 w| := by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_skMag_le_one _ _ _ _ _ _)
        have hcm : |am * cm| ≤ |f 3 w| := by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_skMag_le_one _ _ _ _ _ _)
        linarith [abs_sub (ap * cp) (am * cm)]
      linarith [abs_sub ((1 - ap ^ 2) * f 1 w) ((ap + am) * f 0 w * bm),
        abs_sub ((1 - ap ^ 2) * f 1 w - (ap + am) * f 0 w * bm)
          ((1 / 2 : ℝ) * (ap * cp - am * cm))]
    have hc_sum : (∑ m : Fin 4, c m * |f m w|) =
        26 * |f 0 w| + |f 1 w| + (1 / 2 : ℝ) * (|f 2 w| + |f 3 w|) := by
      simp [Fin.sum_univ_succ, c]; ring
    dsimp [skDMag, f, g] at h1
    rw [hc_sum]; exact (abs_add_le _ _).trans (by dsimp [f, g] at h1 h2 ⊢; linarith)
  have hbd_m (m : Fin 4) : ∫ w, (f m w) ^ 2 ∂skStdMeasure N ≤ C_base / (N : ℝ) := by
    fin_cases m
    · simpa [f] using hbd.2.2 ∅ ∅ τ hjl1.symm (Finset.notMem_empty l₁) (Finset.notMem_empty l₁)
    · simpa [f] using hbd.2.2 ∅ ∅ τ hk2l1.symm (Finset.notMem_empty l₁) (Finset.notMem_empty l₁)
    · exact hbd.1 {l₁} ∅ τp hjk2.symm
    · exact hbd.1 {l₁} ∅ τm hjk2.symm
  refine (sq_integral_le_of_abs_le_sum (integrable_deriv_bondUpdate_sq (fun _ ↦ t) hjk2.symm
    (contDiff_skTwoPt h ∅ ∅ τ j l₁) (M := 6)
    (fun g y ↦ abs_deriv_skTwoPt_bondUpdate_le g h ∅ ∅ j k₂ τ j l₁ y))
    hf_int hpt hbd_m).trans_eq ?_
  simp [Fin.sum_univ_succ, c]; ring

private lemma skThreePt_deriv_sq_integral_le {N : ℕ} {t C_base : ℝ}
    (h : ℝ) (τ : Fin N → Bool) {j k₂ k₁ l₁ : Fin N}
    (hjk2 : j ≠ k₂) (hk1j : k₁ ≠ j) (hk1k2 : k₁ ≠ k₂)
    (hk1l1 : k₁ ≠ l₁) (hk2l1 : k₂ ≠ l₁) (hjl1 : j ≠ l₁)
    (hbd : ContractionBaseBd N t h C_base) :
    ∫ w, (deriv (fun y ↦ skThreePt (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ j k₁ l₁)
      (skUnif t w j k₂)) ^ 2 ∂skStdMeasure N ≤ 1754725 * C_base / (N : ℝ) := by
  let τjp := Function.update τ j true; let τjm := Function.update τ j false
  let f : Fin 7 → (SKBond N → ℝ) → ℝ :=
    ![fun w ↦ skTwoPt (skUnif t w) h {j} ∅ τjp k₁ l₁,
      fun w ↦ skTwoPt (skUnif t w) h {j} ∅ τjm k₁ l₁,
      fun w ↦ skThreePt (skUnif t w) h {j} ∅ τjp k₁ l₁ k₂,
      fun w ↦ skThreePt (skUnif t w) h {j} ∅ τjm k₁ l₁ k₂,
      fun w ↦ deriv (fun y ↦ skTwoPt (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ j l₁)
        (skUnif t w j k₂),
      fun w ↦ skTwoPt (skUnif t w) h ∅ ∅ τ j l₁,
      fun w ↦ skDelta j (fun τ' ↦ skMag (skUnif t w) h {j} ∅ τ' k₁) τ]
  let c : Fin 7 → ℝ := ![2, 2, 1 / 2, 1 / 2, 2, 4, 8]
  have hf_int (m : Fin 7) : Integrable (fun w ↦ (f m w) ^ 2) (skStdMeasure N) := by
    fin_cases m
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skTwoPt h {j} ∅ τjp k₁ l₁).sq)
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skTwoPt h {j} ∅ τjm k₁ l₁).sq)
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skThreePt h {j} ∅ τjp k₁ l₁ k₂).sq)
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skThreePt h {j} ∅ τjm k₁ l₁ k₂).sq)
    · exact integrable_deriv_bondUpdate_sq (fun _ ↦ t) hjk2.symm
        (contDiff_skTwoPt h ∅ ∅ τ j l₁) (M := 6)
        (fun g y ↦ abs_deriv_skTwoPt_bondUpdate_le g h ∅ ∅ j k₂ τ j l₁ y)
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skTwoPt h ∅ ∅ τ j l₁).sq)
    · exact integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skDelta j (fun τ' ↦ polyDerivBounded_skMag h {j} ∅ τ' k₁) τ).sq)
  have hpt (w : SKBond N → ℝ) :
      |deriv (fun y ↦ skThreePt (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ j k₁ l₁)
        (skUnif t w j k₂)| ≤ ∑ m : Fin 7, c m * |f m w| := by
    let g := skUnif t w
    have heq_y (y : ℝ) : skThreePt (skBondUpdate g j k₂ y) h ∅ ∅ τ j k₁ l₁ =
        (1 - (skMag (skBondUpdate g j k₂ y) h ∅ ∅ τ j) ^ 2) *
          skDelta j (fun τ' ↦ skTwoPt (skBondUpdate g j k₂ y) h {j} ∅ τ' k₁ l₁) τ -
        2 * skMag (skBondUpdate g j k₂ y) h ∅ ∅ τ j *
          skTwoPt (skBondUpdate g j k₂ y) h ∅ ∅ τ j l₁ *
          skDelta j (fun τ' ↦ skMag (skBondUpdate g j k₂ y) h {j} ∅ τ' k₁) τ := by
      have h0 := skThreePt_eq_cond (skBondUpdate_symm (skScaledMatrix_symm (fun _ ↦ t) w) j k₂ y) h
        (Finset.notMem_empty j) (Finset.notMem_empty j) τ k₁ l₁
      rwa [Finset.insert_empty] at h0
    let v := fun y ↦ 1 - (skMag (skBondUpdate g j k₂ y) h ∅ ∅ τ j) ^ 2
    let dt := fun y ↦ skDelta j (fun τ' ↦ skTwoPt (skBondUpdate g j k₂ y) h {j} ∅ τ' k₁ l₁) τ
    let tpjl := fun y ↦ skTwoPt (skBondUpdate g j k₂ y) h ∅ ∅ τ j l₁
    let p := fun y ↦ 2 * skMag (skBondUpdate g j k₂ y) h ∅ ∅ τ j * tpjl y
    let dm := fun y ↦ skDelta j (fun τ' ↦ skMag (skBondUpdate g j k₂ y) h {j} ∅ τ' k₁) τ
    have hcm (q : Fin N) : ContDiff ℝ 1 (fun y ↦ skMag (skBondUpdate g j k₂ y) h ∅ ∅ τ q) :=
      (contDiff_skMag h ∅ ∅ τ q).comp (contDiff_skBondUpdate g j k₂)
    have hctpjl : ContDiff ℝ 1 tpjl :=
      (contDiff_skTwoPt h ∅ ∅ τ j l₁).comp (contDiff_skBondUpdate g j k₂)
    have hdt_d : HasDerivAt dt
        (skDelta j (fun τ' ↦ isingSpin (τ' j) * skThreePt g h {j} ∅ τ' k₁ l₁ k₂) τ) (g j k₂) := by
      have hk2_not : k₂ ∉ ({j} : Finset (Fin N)) ∪ ∅ := by simp [hjk2.symm]
      have hb (τ' : Fin N → Bool) := hasDerivAt_skTwoPt_bondUpdate_cond g h hjk2
        (Finset.mem_singleton_self j) hk2_not τ' k₁ l₁ (g j k₂)
      rw [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) j k₂] at hb
      dsimp only [dt]; simp_rw [funext fun y ↦ skDelta_def j _ τ]
      exact ((hb _).fun_sub (hb _)).const_mul (1 / 2 : ℝ)
    have hdm_d : HasDerivAt dm
        (skDelta j (fun τ' ↦ isingSpin (τ' j) * skTwoPt g h {j} ∅ τ' k₁ k₂) τ) (g j k₂) := by
      have hk2_not : k₂ ∉ ({j} : Finset (Fin N)) ∪ ∅ := by simp [hjk2.symm]
      have hb (τ' : Fin N → Bool) := hasDerivAt_skMag_bondUpdate_cond g h hjk2
        (Finset.mem_singleton_self j) hk2_not τ' k₁ (g j k₂)
      rw [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) j k₂] at hb
      dsimp only [dm]; simp_rw [funext fun y ↦ skDelta_def j _ τ]
      exact ((hb _).fun_sub (hb _)).const_mul (1 / 2 : ℝ)
    have hv_d := (((hcm j).differentiable one_ne_zero (g j k₂)).hasDerivAt.fun_pow 2).const_sub 1
    have hp_d := (((hcm j).differentiable one_ne_zero (g j k₂)).hasDerivAt.const_mul 2).fun_mul
      (hctpjl.differentiable one_ne_zero (g j k₂)).hasDerivAt
    have hv_hd : HasDerivAt v (deriv v (g j k₂)) (g j k₂) := hv_d.differentiableAt.hasDerivAt
    have hp_hd : HasDerivAt p (deriv p (g j k₂)) (g j k₂) := hp_d.differentiableAt.hasDerivAt
    have hX_eq : deriv (fun y ↦ skThreePt (skBondUpdate g j k₂ y) h ∅ ∅ τ j k₁ l₁) (g j k₂) =
        deriv (fun y ↦ v y * dt y - p y * dm y) (g j k₂) := by
      dsimp [v, dt, tpjl, p, dm]; simp_rw [heq_y]
    rw [hX_eq, ((hv_hd.fun_mul hdt_d).fun_sub (hp_hd.fun_mul hdm_d)).deriv]
    have hdv_bd : |deriv v (g j k₂)| ≤ 4 := by
      have hvd : deriv v (g j k₂) = -(2 * skMag (skBondUpdate g j k₂ (g j k₂)) h ∅ ∅ τ j *
          deriv (fun y ↦ skMag (skBondUpdate g j k₂ y) h ∅ ∅ τ j) (g j k₂)) := by
        simpa [v] using hv_d.deriv
      have := abs_deriv_skMag_bondUpdate_le g h ∅ ∅ j k₂ τ j (g j k₂)
      have := abs_skMag_le_one (skBondUpdate g j k₂ (g j k₂)) h ∅ ∅ τ j
      rw [hvd, abs_neg, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      nlinarith [abs_nonneg (skMag (skBondUpdate g j k₂ (g j k₂)) h ∅ ∅ τ j)]
    have hdt_bd : |dt (g j k₂)| ≤ (1 / 2 : ℝ) * (|f 0 w| + |f 1 w|) := by
      dsimp only [dt, g]; rw [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) j k₂]
      dsimp [f]; rw [skDelta_def, abs_mul, abs_of_nonneg (by positivity)]
      linarith [abs_sub (skTwoPt g h {j} ∅ τjp k₁ l₁) (skTwoPt g h {j} ∅ τjm k₁ l₁)]
    have hddt_bd : |skDelta j (fun τ' ↦ isingSpin (τ' j) * skThreePt g h {j} ∅ τ' k₁ l₁ k₂) τ| ≤
        (1 / 2 : ℝ) * (|f 2 w| + |f 3 w|) := by
      dsimp [f, g]; rw [skDelta_def, abs_mul, abs_of_nonneg (by positivity)]
      have hp_eq : |isingSpin (τjp j) * skThreePt g h {j} ∅ τjp k₁ l₁ k₂| =
          |skThreePt g h {j} ∅ τjp k₁ l₁ k₂| := by rw [abs_mul, abs_isingSpin, one_mul]
      have hm_eq : |isingSpin (τjm j) * skThreePt g h {j} ∅ τjm k₁ l₁ k₂| =
          |skThreePt g h {j} ∅ τjm k₁ l₁ k₂| := by rw [abs_mul, abs_isingSpin, one_mul]
      linarith [abs_sub (isingSpin (τjp j) * skThreePt g h {j} ∅ τjp k₁ l₁ k₂)
        (isingSpin (τjm j) * skThreePt g h {j} ∅ τjm k₁ l₁ k₂)]
    have hv_bd : |v (g j k₂)| ≤ 1 := by
      have := abs_le.mp (abs_skMag_le_one (skBondUpdate g j k₂ (g j k₂)) h ∅ ∅ τ j)
      dsimp [v]; rw [abs_le]; constructor <;> nlinarith
    have hdp_bd : |deriv p (g j k₂)| ≤ 8 + 2 * |f 4 w| := by
      have hpd : deriv p (g j k₂) = 2 * deriv (fun y ↦ skMag (skBondUpdate g j k₂ y) h ∅ ∅ τ j)
          (g j k₂) * tpjl (g j k₂) + 2 * skMag (skBondUpdate g j k₂ (g j k₂)) h ∅ ∅ τ j *
          deriv tpjl (g j k₂) := by simpa [p] using hp_d.deriv
      have := abs_deriv_skMag_bondUpdate_le g h ∅ ∅ j k₂ τ j (g j k₂)
      have := abs_skMag_le_one (skBondUpdate g j k₂ (g j k₂)) h ∅ ∅ τ j
      have := abs_skTwoPt_le (skBondUpdate g j k₂ (g j k₂)) h ∅ ∅ τ j l₁
      rw [hpd]
      have h1 : |2 * deriv (fun y ↦ skMag (skBondUpdate g j k₂ y) h ∅ ∅ τ j) (g j k₂) *
          tpjl (g j k₂)| ≤ 8 := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]; nlinarith [abs_nonneg (tpjl (g j k₂))]
      have h2 : |2 * skMag (skBondUpdate g j k₂ (g j k₂)) h ∅ ∅ τ j *
          deriv tpjl (g j k₂)| ≤ 2 * |f 4 w| := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]; dsimp [f, tpjl, g]
        nlinarith [abs_nonneg
          (deriv (fun y ↦ skTwoPt (skBondUpdate g j k₂ y) h ∅ ∅ τ j l₁) (g j k₂))]
      linarith [abs_add_le (2 * deriv (fun y ↦ skMag (skBondUpdate g j k₂ y) h ∅ ∅ τ j) (g j k₂) *
        tpjl (g j k₂)) (2 * skMag (skBondUpdate g j k₂ (g j k₂)) h ∅ ∅ τ j * deriv tpjl (g j k₂))]
    have hp_bd : |p (g j k₂)| ≤ 2 * |f 5 w| := by
      dsimp [p, tpjl, g]; rw [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) j k₂]
      dsimp [f, g]; rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      nlinarith [abs_skMag_le_one g h ∅ ∅ τ j, abs_nonneg (skTwoPt g h ∅ ∅ τ j l₁)]
    have hdm_bd : |dm (g j k₂)| ≤ |f 6 w| := by
      dsimp only [dm, g]; rw [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) j k₂]; rfl
    have hdm_abs1 : |dm (g j k₂)| ≤ 1 := by
      dsimp only [dm, g]; rw [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) j k₂]
      exact abs_skDelta_le j τ
        (abs_skMag_le_one g h {j} ∅ τjp k₁) (abs_skMag_le_one g h {j} ∅ τjm k₁)
    have hddm_bd : |skDelta j (fun τ' ↦ isingSpin (τ' j) * skTwoPt g h {j} ∅ τ' k₁ k₂) τ| ≤ 2 := by
      refine abs_skDelta_le j τ ?_ ?_
      · rw [abs_mul, abs_isingSpin, one_mul]; exact abs_skTwoPt_le g h {j} ∅ τjp k₁ k₂
      · rw [abs_mul, abs_isingSpin, one_mul]; exact abs_skTwoPt_le g h {j} ∅ τjm k₁ k₂
    have ht1 : |deriv v (g j k₂) * dt (g j k₂)| ≤ 2 * (|f 0 w| + |f 1 w|) := by
      rw [abs_mul]; nlinarith [abs_nonneg (deriv v (g j k₂)), abs_nonneg (dt (g j k₂))]
    have ht2 : |v (g j k₂) * skDelta j (fun τ' ↦ isingSpin (τ' j) *
        skThreePt g h {j} ∅ τ' k₁ l₁ k₂) τ| ≤ (1 / 2 : ℝ) * (|f 2 w| + |f 3 w|) := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hv_bd).trans hddt_bd
    have ht3 : |deriv p (g j k₂) * dm (g j k₂)| ≤ 8 * |f 6 w| + 2 * |f 4 w| := by
      rw [abs_mul]
      nlinarith [abs_nonneg (deriv p (g j k₂)), abs_nonneg (dm (g j k₂)), abs_nonneg (f 4 w)]
    have ht4 : |p (g j k₂) * skDelta j (fun τ' ↦ isingSpin (τ' j) *
        skTwoPt g h {j} ∅ τ' k₁ k₂) τ| ≤ 4 * |f 5 w| := by
      rw [abs_mul]; nlinarith [abs_nonneg (p (g j k₂)),
        abs_nonneg (skDelta j (fun τ' ↦ isingSpin (τ' j) * skTwoPt g h {j} ∅ τ' k₁ k₂) τ)]
    have hc_sum : (∑ m : Fin 7, c m * |f m w|) = 2 * (|f 0 w| + |f 1 w|) +
        (1 / 2 : ℝ) * (|f 2 w| + |f 3 w|) + 2 * |f 4 w| + 4 * |f 5 w| + 8 * |f 6 w| := by
      simp [Fin.sum_univ_succ, c]; ring
    rw [hc_sum]
    linarith [abs_sub (deriv v (g j k₂) * dt (g j k₂) +
      v (g j k₂) * skDelta j (fun τ' ↦ isingSpin (τ' j) * skThreePt g h {j} ∅ τ' k₁ l₁ k₂) τ)
      (deriv p (g j k₂) * dm (g j k₂) +
        p (g j k₂) * skDelta j (fun τ' ↦ isingSpin (τ' j) * skTwoPt g h {j} ∅ τ' k₁ k₂) τ),
      abs_add_le (deriv v (g j k₂) * dt (g j k₂))
        (v (g j k₂) * skDelta j (fun τ' ↦ isingSpin (τ' j) * skThreePt g h {j} ∅ τ' k₁ l₁ k₂) τ),
      abs_add_le (deriv p (g j k₂) * dm (g j k₂))
        (p (g j k₂) * skDelta j (fun τ' ↦ isingSpin (τ' j) * skTwoPt g h {j} ∅ τ' k₁ k₂) τ)]
  have hC_pos : 0 ≤ C_base / (N : ℝ) :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hbd.1 {j} ∅ τjp hk1l1)
  have hup {x : ℝ} (hx : x ≤ C_base / (N : ℝ)) : x ≤ (2710 * C_base) / (N : ℝ) :=
    hx.trans ((le_mul_of_one_le_left hC_pos (by norm_num : (1 : ℝ) ≤ 2710)).trans_eq (by ring))
  have hbd_all (m : Fin 7) : ∫ w, (f m w) ^ 2 ∂skStdMeasure N ≤ (2710 * C_base) / (N : ℝ) := by
    fin_cases m
    · exact hup (hbd.1 {j} ∅ τjp hk1l1)
    · exact hup (hbd.1 {j} ∅ τjm hk1l1)
    · exact hup (hbd.2.1 {j} ∅ τjp hk1l1 hk1k2 hk2l1.symm)
    · exact hup (hbd.2.1 {j} ∅ τjm hk1l1 hk1k2 hk2l1.symm)
    · exact skTwoPt_pair_deriv_sq_integral_le h τ hjk2 hjl1 hk2l1 hbd
    · exact hup (hbd.1 ∅ ∅ τ hjl1)
    · refine hup ?_; simpa [f] using hbd.2.2 ∅ ∅ τ hk1j.symm
        (Finset.notMem_empty j) (Finset.notMem_empty j)
  refine (sq_integral_le_of_abs_le_sum (integrable_deriv_bondUpdate_sq (fun _ ↦ t) hjk2.symm
    (contDiff_skThreePt h ∅ ∅ τ j k₁ l₁) (M := 38)
    (fun g y ↦ abs_deriv_skThreePt_bondUpdate_le g h ∅ ∅ j k₂ τ j k₁ l₁ y))
    hf_int hpt hbd_all).trans_eq ?_
  simp [Fin.sum_univ_succ, c]; ring

/-- Gaussian $L^2$ bound on $\partial_{j k₂}((\partial_{j k₁} m_{l₁})\, m_{l₂})$ for pairwise
distinct sites `j, k₁, k₂, l₁` and arbitrary site `l₂`, assuming `ContractionBaseBd N t h C_base`.
-/
theorem skDMag_mul_skMag_deriv_sq_integral_le {N : ℕ} {t C_base : ℝ}
    (h : ℝ) (τ : Fin N → Bool) {j k₁ k₂ l₁ : Fin N} (l₂ : Fin N)
    (hjk1 : j ≠ k₁) (hjk2 : j ≠ k₂) (hjl1 : j ≠ l₁)
    (hk1k2 : k₁ ≠ k₂) (hk1l1 : k₁ ≠ l₁) (hk2l1 : k₂ ≠ l₁)
    (hbd : ContractionBaseBd N t h C_base) :
    ∫ w, (deriv (fun y ↦ skDMag h τ j k₁ l₁
        (skBondUpdate (skScaledMatrix (fun _ ↦ t) w) j k₂ y) *
      skMag (skBondUpdate (skScaledMatrix (fun _ ↦ t) w) j k₂ y) h ∅ ∅ τ l₂)
      (skScaledMatrix (fun _ ↦ t) w j k₂)) ^ 2 ∂skStdMeasure N ≤
        1631894250 * C_base / (N : ℝ) := by
  have hX_int : Integrable (fun w ↦ (deriv (fun y ↦ skDMag h τ j k₁ l₁
      (skBondUpdate (skUnif t w) j k₂ y) * skMag (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ l₂)
      (skUnif t w j k₂)) ^ 2) (skStdMeasure N) :=
    integrable_deriv_bondUpdate_sq (fun _ ↦ t) hjk2.symm
      ((polyDerivBounded_skDMag h τ j k₁ l₁).mul (polyDerivBounded_skMag h ∅ ∅ τ l₂)).1
      (M := 82) (fun g y ↦ abs_deriv_skDMag_mul_skMag_le g h τ j k₁ k₂ l₁ l₂ y)
  let f : Fin 6 → (SKBond N → ℝ) → ℝ :=
    ![fun w ↦ deriv (fun y ↦ skTwoPt (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ k₁ l₁)
        (skUnif t w j k₂),
      fun w ↦ deriv (fun y ↦ skTwoPt (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ j l₁)
        (skUnif t w j k₂),
      fun w ↦ deriv (fun y ↦ skThreePt (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ j k₁ l₁)
        (skUnif t w j k₂),
      fun w ↦ skTwoPt (skUnif t w) h ∅ ∅ τ k₁ l₁,
      fun w ↦ skTwoPt (skUnif t w) h ∅ ∅ τ j l₁,
      fun w ↦ skDMag h τ j k₁ l₁ (skUnif t w)]
  let c : Fin 6 → ℝ := ![1, 1, 1, 2, 2, 12]
  have hf_int (m : Fin 6) : Integrable (fun w ↦ (f m w) ^ 2) (skStdMeasure N) := by
    fin_cases m
    · simpa [f] using integrable_deriv_bondUpdate_sq (fun _ ↦ t) hjk2.symm
        (contDiff_skTwoPt h ∅ ∅ τ k₁ l₁) (M := 6)
        (fun g y ↦ abs_deriv_skTwoPt_bondUpdate_le g h ∅ ∅ j k₂ τ k₁ l₁ y)
    · simpa [f] using integrable_deriv_bondUpdate_sq (fun _ ↦ t) hjk2.symm
        (contDiff_skTwoPt h ∅ ∅ τ j l₁) (M := 6)
        (fun g y ↦ abs_deriv_skTwoPt_bondUpdate_le g h ∅ ∅ j k₂ τ j l₁ y)
    · simpa [f] using integrable_deriv_bondUpdate_sq (fun _ ↦ t) hjk2.symm
        (contDiff_skThreePt h ∅ ∅ τ j k₁ l₁) (M := 38)
        (fun g y ↦ abs_deriv_skThreePt_bondUpdate_le g h ∅ ∅ j k₂ τ j k₁ l₁ y)
    · simpa [f] using integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skTwoPt h ∅ ∅ τ k₁ l₁).sq)
    · simpa [f] using integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skTwoPt h ∅ ∅ τ j l₁).sq)
    · simpa [f] using integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skDMag h τ j k₁ l₁).sq)
  have hpt (w : SKBond N → ℝ) :
      |deriv (fun y ↦ skDMag h τ j k₁ l₁ (skBondUpdate (skUnif t w) j k₂ y) *
        skMag (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ l₂) (skUnif t w j k₂)| ≤
        ∑ m : Fin 6, c m * |f m w| := by
    let g := skUnif t w
    let dm := fun y ↦ skDMag h τ j k₁ l₁ (skBondUpdate g j k₂ y)
    let m (q : Fin N) := fun y ↦ skMag (skBondUpdate g j k₂ y) h ∅ ∅ τ q
    let tp (q r : Fin N) := fun y ↦ skTwoPt (skBondUpdate g j k₂ y) h ∅ ∅ τ q r
    let th := fun y ↦ skThreePt (skBondUpdate g j k₂ y) h ∅ ∅ τ j k₁ l₁
    have hcm (q : Fin N) : ContDiff ℝ 1 (m q) :=
      (contDiff_skMag h ∅ ∅ τ q).comp (contDiff_skBondUpdate g j k₂)
    have hct (q r : Fin N) : ContDiff ℝ 1 (tp q r) :=
      (contDiff_skTwoPt h ∅ ∅ τ q r).comp (contDiff_skBondUpdate g j k₂)
    have hcth : ContDiff ℝ 1 th :=
      (contDiff_skThreePt h ∅ ∅ τ j k₁ l₁).comp (contDiff_skBondUpdate g j k₂)
    have hdm : ContDiff ℝ 1 dm := (((hcm j).mul (hct k₁ l₁)).add ((hcm k₁).mul (hct j l₁))).add hcth
    have hd_prod := ((hdm.differentiable one_ne_zero (g j k₂)).hasDerivAt.fun_mul
      ((hcm l₂).differentiable one_ne_zero (g j k₂)).hasDerivAt).deriv
    have h1d := (((hcm j).mul (hct k₁ l₁)).differentiable one_ne_zero (g j k₂)).hasDerivAt
    have h2d := (((hcm k₁).mul (hct j l₁)).differentiable one_ne_zero (g j k₂)).hasDerivAt
    have h3d := (hcth.differentiable one_ne_zero (g j k₂)).hasDerivAt
    have hd_dm : deriv dm (g j k₂) = deriv (fun y ↦ m j y * tp k₁ l₁ y) (g j k₂) +
        deriv (fun y ↦ m k₁ y * tp j l₁ y) (g j k₂) + deriv th (g j k₂) :=
      ((h1d.fun_add h2d).fun_add h3d).deriv
    have hd_ml2 : deriv (m l₂) (g j k₂) = skDMag h τ j k₂ l₂ g := by
      have hb := hasDerivAt_skMag_bondUpdate g h hjk2
        (by simp : j ∉ (∅ : Finset (Fin N)) ∪ ∅) (by simp : k₂ ∉ (∅ : Finset (Fin N)) ∪ ∅)
        τ l₂ (g j k₂)
      dsimp only [g] at hb
      rw [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) j k₂] at hb; exact hb.deriv
    have htp1 : tp k₁ l₁ (g j k₂) = f 3 w := by
      dsimp [tp, f, g]; rw [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) j k₂]
    have htp2 : tp j l₁ (g j k₂) = f 4 w := by
      dsimp [tp, f, g]; rw [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) j k₂]
    have h1 : |deriv (fun y ↦ m j y * tp k₁ l₁ y) (g j k₂)| ≤ 2 * |f 3 w| + |f 0 w| := by
      have hb' := abs_deriv_mul_le_tc (hcm j) (hct k₁ l₁)
        (abs_skMag_le_one (skBondUpdate g j k₂ (g j k₂)) h ∅ ∅ τ j)
        (abs_deriv_skMag_bondUpdate_le g h ∅ ∅ j k₂ τ j (g j k₂))
        (le_of_eq (congrArg abs htp1)) (le_rfl : |deriv (tp k₁ l₁) (g j k₂)| ≤ |f 0 w|)
      exact hb'.trans_eq (by dsimp [tp, f, g]; ring)
    have h2 : |deriv (fun y ↦ m k₁ y * tp j l₁ y) (g j k₂)| ≤ 2 * |f 4 w| + |f 1 w| := by
      have hb' := abs_deriv_mul_le_tc (hcm k₁) (hct j l₁)
        (abs_skMag_le_one (skBondUpdate g j k₂ (g j k₂)) h ∅ ∅ τ k₁)
        (abs_deriv_skMag_bondUpdate_le g h ∅ ∅ j k₂ τ k₁ (g j k₂))
        (le_of_eq (congrArg abs htp2)) (le_rfl : |deriv (tp j l₁) (g j k₂)| ≤ |f 1 w|)
      exact hb'.trans_eq (by dsimp [tp, f, g]; ring)
    have hdm_self : dm (g j k₂) = f 5 w := by
      dsimp [dm, f, g]; rw [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) j k₂]
    have hml2_bd : |m l₂ (g j k₂)| ≤ 1 := abs_skMag_le_one _ h ∅ ∅ τ l₂
    have hddm_bd :
        |deriv dm (g j k₂)| ≤ |f 0 w| + |f 1 w| + |f 2 w| + 2 * |f 3 w| + 2 * |f 4 w| := by
      rw [hd_dm]
      have hth_eq : deriv th (g j k₂) = f 2 w := rfl
      rw [hth_eq]
      linarith [abs_add_le (deriv (fun y ↦ m j y * tp k₁ l₁ y) (g j k₂))
        (deriv (fun y ↦ m k₁ y * tp j l₁ y) (g j k₂)),
        abs_add_le (deriv (fun y ↦ m j y * tp k₁ l₁ y) (g j k₂) +
          deriv (fun y ↦ m k₁ y * tp j l₁ y) (g j k₂)) (f 2 w)]
    have hc_sum : (∑ m' : Fin 6, c m' * |f m' w|) =
        |f 0 w| + |f 1 w| + |f 2 w| + 2 * |f 3 w| + 2 * |f 4 w| + 12 * |f 5 w| := by
      simp [Fin.sum_univ_succ, c]; ring
    change |deriv (fun y ↦ dm y * m l₂ y) (g j k₂)| ≤ _; rw [hd_prod, hc_sum]
    have hp1 : |deriv dm (g j k₂) * m l₂ (g j k₂)| ≤
        |f 0 w| + |f 1 w| + |f 2 w| + 2 * |f 3 w| + 2 * |f 4 w| := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hml2_bd (abs_nonneg _)).trans
        ((mul_one _).trans_le hddm_bd)
    have hp2 : |dm (g j k₂) * deriv (m l₂) (g j k₂)| ≤ 12 * |f 5 w| := by
      rw [abs_mul, hdm_self, hd_ml2]; exact (mul_le_mul_of_nonneg_left
        (abs_skDMag_le h τ j k₂ l₂ g) (abs_nonneg _)).trans_eq (by ring)
    linarith [abs_add_le (deriv dm (g j k₂) * m l₂ (g j k₂)) (dm (g j k₂) * deriv (m l₂) (g j k₂))]
  have hC_pos : 0 ≤ C_base / (N : ℝ) :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hbd.1 ∅ ∅ τ hk1l1)
  have hup {x : ℝ} (hx : x ≤ C_base / (N : ℝ)) : x ≤ (1754725 * C_base) / (N : ℝ) :=
    hx.trans ((le_mul_of_one_le_left hC_pos (by norm_num : (1 : ℝ) ≤ 1754725)).trans_eq (by ring))
  have hbd_m (m' : Fin 6) : ∫ w, (f m' w) ^ 2 ∂skStdMeasure N ≤ (1754725 * C_base) / (N : ℝ) := by
    fin_cases m'
    · exact (skTwoPt_uncond_deriv_sq_integral_le h τ hjk2 hjk1.symm hk1k2 hk1l1 hk2l1 hjl1
        hbd).trans (by
          have : (8085 / 2 : ℝ) * C_base / (N : ℝ) ≤ (1754725 * C_base) / (N : ℝ) := by
            rw [show (8085 / 2 : ℝ) * C_base / (N : ℝ) = (8085 / 2 : ℝ) * (C_base / (N : ℝ)) by
              ring, show (1754725 * C_base) / (N : ℝ) = 1754725 * (C_base / (N : ℝ)) by ring]
            linarith
          exact this)
    · exact (skTwoPt_pair_deriv_sq_integral_le h τ hjk2 hjl1 hk2l1 hbd).trans (by
          have : 2710 * C_base / (N : ℝ) ≤ (1754725 * C_base) / (N : ℝ) := by
            rw [show 2710 * C_base / (N : ℝ) = 2710 * (C_base / (N : ℝ)) by ring,
              show (1754725 * C_base) / (N : ℝ) = 1754725 * (C_base / (N : ℝ)) by ring]
            linarith
          exact this)
    · exact skThreePt_deriv_sq_integral_le h τ hjk2 hjk1.symm hk1k2 hk1l1 hk2l1 hjl1 hbd
    · exact hup (hbd.1 ∅ ∅ τ hk1l1)
    · exact hup (hbd.1 ∅ ∅ τ hjl1)
    · have hdm_sq (w : SKBond N → ℝ) : (f 5 w) ^ 2 ≤ 3 * (skTwoPt (skUnif t w) h ∅ ∅ τ k₁ l₁) ^ 2 +
          3 * (skTwoPt (skUnif t w) h ∅ ∅ τ j l₁) ^ 2 +
          3 * (skThreePt (skUnif t w) h ∅ ∅ τ j k₁ l₁) ^ 2 := by
        let g := skUnif t w
        have htri (a b c' : ℝ) : (a + b + c') ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c' ^ 2 := by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c'), sq_nonneg (c' - a)]
        have ha : (skMag g h ∅ ∅ τ j * skTwoPt g h ∅ ∅ τ k₁ l₁) ^ 2 ≤
            (skTwoPt g h ∅ ∅ τ k₁ l₁) ^ 2 := by
          rw [mul_pow]
          have hm1 : (skMag g h ∅ ∅ τ j) ^ 2 ≤ 1 := by
            have := abs_le.mp (abs_skMag_le_one g h ∅ ∅ τ j); nlinarith
          exact mul_le_of_le_one_left (sq_nonneg _) hm1
        have hb : (skMag g h ∅ ∅ τ k₁ * skTwoPt g h ∅ ∅ τ j l₁) ^ 2 ≤
            (skTwoPt g h ∅ ∅ τ j l₁) ^ 2 := by
          rw [mul_pow]
          have hm1 : (skMag g h ∅ ∅ τ k₁) ^ 2 ≤ 1 := by
            have := abs_le.mp (abs_skMag_le_one g h ∅ ∅ τ k₁); nlinarith
          exact mul_le_of_le_one_left (sq_nonneg _) hm1
        have ht := htri (skMag g h ∅ ∅ τ j * skTwoPt g h ∅ ∅ τ k₁ l₁)
          (skMag g h ∅ ∅ τ k₁ * skTwoPt g h ∅ ∅ τ j l₁) (skThreePt g h ∅ ∅ τ j k₁ l₁)
        dsimp [f, skDMag, g]; linarith
      have hi1 := integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skTwoPt h ∅ ∅ τ k₁ l₁).sq)
      have hi2 := integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skTwoPt h ∅ ∅ τ j l₁).sq)
      have hi3 := integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_skThreePt h ∅ ∅ τ j k₁ l₁).sq)
      have him := integral_mono (hf_int 5)
        (((hi1.const_mul 3).fun_add (hi2.const_mul 3)).fun_add (hi3.const_mul 3)) hdm_sq
      rw [integral_add ((hi1.const_mul 3).fun_add (hi2.const_mul 3)) (hi3.const_mul 3),
        integral_add (hi1.const_mul 3) (hi2.const_mul 3),
        integral_const_mul, integral_const_mul, integral_const_mul] at him
      have b1 := hbd.1 ∅ ∅ τ hk1l1; have b2 := hbd.1 ∅ ∅ τ hjl1
      have b3 := hbd.2.1 ∅ ∅ τ hjk1 hjl1 hk1l1
      have h9 : ∫ w, (f 5 w) ^ 2 ∂skStdMeasure N ≤ 9 * (C_base / (N : ℝ)) := by linarith
      exact h9.trans ((mul_le_mul_of_nonneg_right (by norm_num : (9 : ℝ) ≤ 1754725)
        hC_pos).trans_eq (by ring))
  refine (sq_integral_le_of_abs_le_sum hX_int hf_int hpt hbd_m).trans_eq ?_
  simp [Fin.sum_univ_succ, c]; ring

end ContractionDerivativesAndBounds

end Papers.arxiv_2102_10178
