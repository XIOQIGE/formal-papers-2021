module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Ahuja, Asena Çetinkaya, Naveen Kumar
   Jain, "Mittag-Leffler Operator Connected with Certain Subclasses of Bazilevi\u{c} functions",
   arXiv:2109.13509 (v1), https://arxiv.org/abs/2109.13509. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.SinghBazilevic
public import Papers.arxiv_2109_13509.Classes

import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Bazilevič Representation, Univalent Subclass Chain, and Specializations

Formalizes the introductory Bazilevič integral representation, univalent inclusion chain
$\mathcal{K} \subseteq \mathcal{S}^* \subseteq \mathcal{C} \subseteq \mathcal{B} \subseteq
\mathcal{S}$, Singh subclasses $\mathcal{B}_1$–$\mathcal{B}_4$ (with a $\rho = -1 < 0$
zero-crossing counterexample showing why $\mathcal{B}_4(\rho) = \mathcal{P}'(\rho)$ requires
$\rho \ge 0$), Pinchuk–Padmanabhan decomposition `\eqref{e1.8}`, Remark 1.3, and Example 1.5 of
`arXiv:2109.13509v1`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_13509.bazilevic_integral_formula_slitPlane`,
  `Papers.arxiv_2109_13509.bazilevic_integral_formula_ofReal`,
  `Papers.arxiv_2109_13509.bazilevic_differential_iff`: Bazilevič principal-power
  representation `\eqref{eq:bazilevic}` and differential characterization.
- `Papers.arxiv_2109_13509.bazilevic_subset_schlicht`,
  `Papers.arxiv_2109_13509.univalent_inclusion_chain`: Bazilevič's univalence theorem and the
  inclusion chain $\mathcal{K} \subseteq \mathcal{S}^* \subseteq \mathcal{C} \subseteq
  \mathcal{B} \subseteq \mathcal{S}$.
- `Papers.arxiv_2109_13509.singh_b3_eq_starlike`,
  `Papers.arxiv_2109_13509.singh_b4_eq_noshiro_of_nonneg`,
  `Papers.arxiv_2109_13509.singh_b4_zero_eq_noshiro`,
  `Papers.arxiv_2109_13509.singh_inclusions_bazilevic_schlicht`,
  `Papers.arxiv_2109_13509.errata_5_singh_b4_neg_order_counterexample`: Singh subclass
  identifications, inclusions into $\mathcal{B} \subseteq \mathcal{S}$, and $\rho < 0$
  counterexample.
- `Papers.arxiv_2109_13509.pinchukPadmanabhan_iff_e1_8`,
  `Papers.arxiv_2109_13509.pinchukPadmanabhan_two_eq_caratheodoryOfOrder`,
  `Papers.arxiv_2109_13509.pinchukPadmanabhan_two_zero_eq_caratheodory`: Pinchuk–Padmanabhan
  Carathéodory decomposition `\eqref{e1.8}` and $k = 2$ / $\rho = 0$ remarks.
- `Papers.arxiv_2109_13509.inMittagLefflerBazilevic_zero_one_zero_one_two_iff`,
  `Papers.arxiv_2109_13509.remark_1_3`, `Papers.arxiv_2109_13509.example_1_5`,
  `Papers.arxiv_2109_13509.example_1_5_witness`: Remark 1.3, Example 1.5, and non-identity
  witness.

## Source correspondence

In `main.tex` (`arXiv:2109.13509v1`, Section 1, lines 113–168):
- `\eqref{eq:bazilevic}` (lines 113–117): `bazilevic_integral_formula_slitPlane`,
  `bazilevic_integral_formula_ofReal`, `bazilevic_differential_iff`, `bazilevic_subset_schlicht`,
  `univalent_inclusion_chain`.
- Singh subclasses and inclusions (lines 117–124): `singh_b3_eq_starlike`,
  `singh_b4_eq_noshiro_of_nonneg`, `singh_b4_zero_eq_noshiro`,
  `singh_inclusions_bazilevic_schlicht`, `errata_5_singh_b4_neg_order_counterexample`.
- `\eqref{e1.8}` and Pinchuk–Padmanabhan remarks (lines 140–145): `pinchukPadmanabhan_iff_e1_8`,
  `pinchukPadmanabhan_two_eq_caratheodoryOfOrder`, `pinchukPadmanabhan_two_zero_eq_caratheodory`.
- Remark 1.3 (lines 158–159): `remark_1_3`.
- Example 1.5 (lines 165–168): `inMittagLefflerBazilevic_zero_one_zero_one_two_iff`, `example_1_5`,
  `example_1_5_witness`.
-/

public section

namespace Papers.arxiv_2109_13509

open Complex Filter Metric Set Topology

/-! ### Bazilevič Integral Representation and Univalence Inclusion Chain -/

/-- Principal-power integral representation `\eqref{eq:bazilevic}` on
`Metric.ball (0 : ℂ) 1 ∩ Complex.slitPlane` for `Complex.IsBazilevicWith ϑ τ g p f`. -/
theorem bazilevic_integral_formula_slitPlane {ϑ τ : ℝ} {g p f : ℂ → ℂ}
    (hf : Complex.IsBazilevicWith ϑ τ g p f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz_slit : z ∈ Complex.slitPlane)
    (harg_g : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      z.arg + (dslope g 0 ((u : ℂ) * z)).arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (him : (((ϑ : ℂ) + (τ : ℂ) * I) *
      (Complex.log z + Complex.holomorphicLogBall (dslope f 0) z)).im ∈
        Set.Ioc (-Real.pi) Real.pi) :
    f z = (((ϑ : ℂ) + (τ : ℂ) * I) * ∫ u in (0 : ℝ)..1,
      p ((u : ℂ) * z) * g ((u : ℂ) * z) ^ (ϑ : ℂ) *
        ((u : ℂ) * z) ^ ((τ : ℂ) * I - 1) * z) ^ (((ϑ : ℂ) + (τ : ℂ) * I)⁻¹) :=
  hf.eq_integral_principal_pow_of_slitPlane hz hz_slit harg_g him

/-- Positive-real specialization of the Bazilevič integral formula `\eqref{eq:bazilevic}`. -/
theorem bazilevic_integral_formula_ofReal {ϑ τ : ℝ} {g p f : ℂ → ℂ}
    (hf : Complex.IsBazilevicWith ϑ τ g p f) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (him : (((ϑ : ℂ) + (τ : ℂ) * I) *
      (Complex.log (x : ℂ) + Complex.holomorphicLogBall (dslope f 0) (x : ℂ))).im ∈
        Set.Ioc (-Real.pi) Real.pi) :
    f (x : ℂ) = (((ϑ : ℂ) + (τ : ℂ) * I) * ∫ u in (0 : ℝ)..1,
      p ((u : ℂ) * (x : ℂ)) * g ((u : ℂ) * (x : ℂ)) ^ (ϑ : ℂ) *
        ((u : ℂ) * (x : ℂ)) ^ ((τ : ℂ) * I - 1) * (x : ℂ)) ^ (((ϑ : ℂ) + (τ : ℂ) * I)⁻¹) :=
  hf.eq_integral_principal_pow_ofReal hx him

/-- Differential equivalence for `Complex.IsBazilevicWith ϑ τ g p f` on `Metric.ball 0 1`. -/
theorem bazilevic_differential_iff {ϑ τ : ℝ} {g p f : ℂ → ℂ} :
    Complex.IsBazilevicWith ϑ τ g p f ↔
      0 < ϑ ∧ IsNormalizedAnalytic f ∧ Complex.IsStarlikeOfOrder 0 g ∧
        Complex.IsNormalizedCaratheodory p ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          logDerivNormalized f z *
              Complex.exp (((ϑ : ℂ) + (τ : ℂ) * I) * Complex.holomorphicLogBall (dslope f 0) z) =
            p z * dslope g 0 z ^ (ϑ : ℂ) :=
  Complex.isBazilevicWith_iff_differential

/-- Bazilevič's univalence theorem: every Bazilevič function is univalent (`Complex.IsSchlicht`)
on `Metric.ball (0 : ℂ) 1`. -/
theorem bazilevic_subset_schlicht {f : ℂ → ℂ} (hf : Complex.IsBazilevic f) :
    Complex.IsSchlicht f :=
  hf.isSchlicht

/-- Classical univalent-function inclusion chain
$\mathcal{K} \subseteq \mathcal{S}^* \subseteq \mathcal{C} \subseteq \mathcal{B} \subseteq
\mathcal{S}$ on `Metric.ball (0 : ℂ) 1`. -/
theorem univalent_inclusion_chain {f : ℂ → ℂ} :
    (Complex.IsConvexAnalytic f → Complex.IsStarlikeOfOrder 0 f) ∧
      (Complex.IsStarlikeOfOrder 0 f → Complex.IsCloseToConvex f) ∧
      (Complex.IsCloseToConvex f → Complex.IsBazilevic f) ∧
      (Complex.IsBazilevic f → Complex.IsSchlicht f) :=
  ⟨Complex.isStarlikeOfOrder_zero_of_isConvexAnalytic,
    Complex.IsStarlikeOfOrder.isCloseToConvex le_rfl,
    Complex.IsCloseToConvex.isBazilevic,
    Complex.IsBazilevic.isSchlicht⟩

/-! ### Singh Subclasses $\mathcal{B}_1$–$\mathcal{B}_4$ and Inclusions -/

/-- Boundary identification $\mathcal{B}_3(\rho) := \mathcal{B}_2(0, \rho) =
\mathcal{S}^*(\rho)$. -/
theorem singh_b3_eq_starlike {ρ : ℝ} {f : ℂ → ℂ} :
    Complex.IsBazilevicTypeTwo 0 ρ f ↔ Complex.IsStarlikeOfOrder ρ f :=
  Complex.isBazilevicTypeTwo_zero_iff

/-- Boundary identification $\mathcal{B}_4(\rho) := \mathcal{B}_2(1, \rho) = \mathcal{P}'(\rho)$ for
nonnegative order `0 ≤ ρ`. -/
theorem singh_b4_eq_noshiro_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℂ → ℂ} :
    Complex.IsBazilevicTypeTwo 1 ρ f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ρ < (deriv f z).re :=
  Complex.isBazilevicTypeTwo_one_iff_of_nonneg hρ

/-- Boundary identification $\mathcal{B}_4(0) := \mathcal{B}_2(1, 0) = \mathcal{P}'$ with
`Complex.IsNoshiroWarschawski`. -/
theorem singh_b4_zero_eq_noshiro {f : ℂ → ℂ} :
    Complex.IsBazilevicTypeTwo 1 0 f ↔ Complex.IsNoshiroWarschawski f :=
  Complex.isBazilevicTypeTwo_one_zero_iff

/-- Singh's inclusions: for $\vartheta > 0$, $\mathcal{B}_2(\vartheta, 0) \subseteq
\mathcal{B}_1(\vartheta, 0) \subseteq \mathcal{B} \subseteq \mathcal{S}$, as well as
$\mathcal{B}_3(0) = \mathcal{S}^* \subseteq \mathcal{B} \subseteq \mathcal{S}$ and
$\mathcal{B}_4(0) = \mathcal{P}' \subseteq \mathcal{B} \subseteq \mathcal{S}$. -/
theorem singh_inclusions_bazilevic_schlicht {ϑ : ℝ} (hϑ : 0 < ϑ) {f : ℂ → ℂ} :
    (Complex.IsBazilevicTypeTwo ϑ 0 f → Complex.IsBazilevicTypeOne ϑ 0 f) ∧
      (Complex.IsBazilevicTypeOne ϑ 0 f → Complex.IsBazilevic f ∧ Complex.IsSchlicht f) ∧
      (Complex.IsBazilevicTypeTwo ϑ 0 f → Complex.IsBazilevic f ∧ Complex.IsSchlicht f) ∧
      (Complex.IsStarlikeOfOrder 0 f → Complex.IsBazilevic f ∧ Complex.IsSchlicht f) ∧
      (Complex.IsNoshiroWarschawski f → Complex.IsBazilevic f ∧ Complex.IsSchlicht f) :=
  ⟨Complex.IsBazilevicTypeTwo.isBazilevicTypeOne,
    fun h1 ↦ ⟨h1.isBazilevic hϑ, h1.isSchlicht hϑ⟩,
    fun h2 ↦ ⟨h2.isBazilevic hϑ, h2.isSchlicht hϑ⟩,
    fun hs ↦ ⟨hs.isBazilevic le_rfl, hs.isSchlicht le_rfl⟩,
    fun hn ↦ ⟨hn.isCloseToConvex.isBazilevic, hn.isSchlicht⟩⟩

/-- **Errata #5 counterexample (Singh $\mathcal{B}_4(\rho) = \mathcal{P}'(\rho)$ for $\rho < 0$)**:
for $\rho = -1 < 0$, $f(z) = -3z + 4 \log(1 + z) \in \mathcal{A}$ satisfies
$\mathrm{Re}(f'(z)) > -1$ on $\mathbb{D}$, yet $f$ has a simple zero $x_0 \in (1/2, 4/5) \subset
\mathbb{D} \setminus \{0\}$ with $f'(x_0) \neq 0$, refuting `IsBazilevicTypeTwo 1 (-1) f` and
making the raw logarithmic-derivative expression $(z f'(z) / f(z))(f(z) / z)$ discontinuous at
$x_0$. -/
theorem errata_5_singh_b4_neg_order_counterexample :
    let f : ℂ → ℂ := fun z ↦ -3 * z + 4 * Complex.log (1 + z)
    IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, -1 < (deriv f z).re) ∧
      (∃ x₀ : ℝ, x₀ ∈ Set.Icc (1 / 2 : ℝ) (4 / 5) ∧ (x₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
        (x₀ : ℂ) ≠ 0 ∧ f (x₀ : ℂ) = 0 ∧ deriv f (x₀ : ℂ) ≠ 0 ∧
        dslope f 0 (x₀ : ℂ) = 0) ∧
      ¬ Complex.IsBazilevicTypeTwo 1 (-1) f ∧
      ¬ DifferentiableOn ℂ (fun z ↦ (z * deriv f z / f z) * (f z / z)) (Metric.ball 0 1) := by
  let f : ℂ → ℂ := fun z ↦ -3 * z + 4 * Complex.log (1 + z)
  have h_slit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ∈ Complex.slitPlane := fun z hz ↦ by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hre : -1 < z.re := by linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
    simp; linarith
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (-3 + 4 * (1 + z)⁻¹) z := fun z hz ↦ by
    have hlog := ((hasDerivAt_id' z).const_add (1 : ℂ)).clog (h_slit z hz)
    have hd := ((hasDerivAt_id' z).const_mul (-3 : ℂ)).add (hlog.const_mul 4)
    refine hd.congr_deriv ?_
    simp [div_eq_mul_inv]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = -3 + 4 * (1 + z)⁻¹ :=
    fun z hz ↦ (hderiv z hz).deriv
  have hf_norm : IsNormalizedAnalytic f := by
    refine Complex.isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], ?_⟩
    rw [hf_deriv 0 (mem_ball_self one_pos)]
    norm_num
  have hre_gt : ∀ z ∈ Metric.ball (0 : ℂ) 1, -1 < (deriv f z).re := fun z hz ↦ by
    have hneg : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    have hhalf := Complex.one_half_lt_re_inv_one_sub hneg
    rw [sub_neg_eq_add] at hhalf
    rw [hf_deriv z hz, Complex.add_re, Complex.neg_re, Complex.re_ofNat,
      show ((4 : ℂ) * (1 + z)⁻¹).re = 4 * ((1 + z)⁻¹).re by
        change ((4 : ℝ) * (1 + z)⁻¹).re = _; rw [Complex.re_ofReal_mul]]
    linarith
  let g : ℝ → ℝ := fun x ↦ -3 * x + 4 * Real.log (1 + x)
  have hf_real : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (4 / 5), f (x : ℂ) = (g x : ℂ) := fun x hx ↦ by
    have h1x : 0 ≤ 1 + x := by linarith [hx.1]
    simp only [f, g]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log h1x]
    push_cast; ring
  have hg_cont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) (4 / 5)) :=
    (continuousOn_id.const_mul (-3)).add
      ((Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun x hx ↦ by
        change 1 + x ≠ 0; linarith [hx.1]).const_mul 4)
  have hg_half : 0 < g (1 / 2) := by
    have hpow : (Real.exp (3 / 8 : ℝ)) ^ 8 < (3 / 2 : ℝ) ^ 8 := by
      rw [← Real.exp_nat_mul]
      norm_num
      have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; ring_nf
      have h3 : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.7182818286 : ℝ) ^ 3 < (3 / 2 : ℝ) ^ 8 by norm_num]
    have hexp : Real.exp (3 / 8 : ℝ) < 3 / 2 :=
      lt_of_pow_lt_pow_left₀ 8 (by norm_num) hpow
    have hlt := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3 / 2)).mpr hexp
    dsimp only [g]
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
    linarith
  have hg_four_fifth : g (4 / 5) < 0 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (3 / 5 : ℝ)) 4
    have hnum : (9 / 5 : ℝ) < ∑ i ∈ Finset.range 4, (3 / 5 : ℝ) ^ i / ↑i.factorial := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have hlt := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 9 / 5)).mpr (hnum.trans_le hsum)
    dsimp only [g]
    rw [show (1 : ℝ) + 4 / 5 = 9 / 5 by norm_num]
    linarith
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5) hg_cont
      ⟨hg_four_fifth.le, hg_half.le⟩
  have hx₀_ball : (x₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx₀_mem.1, hx₀_mem.2]
  have hx₀_ne : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx₀_mem.1])
  have hfx₀ : f (x₀ : ℂ) = 0 := by rw [hf_real x₀ hx₀_mem, hx₀_eq, Complex.ofReal_zero]
  have hderiv_re_le : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (4 / 5),
      (deriv f (x : ℂ)).re ≤ -1 / 3 := fun x hx ↦ by
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have h1x : 1 + x ≠ 0 := ne_of_gt (by linarith [hx.1])
    rw [hf_deriv (x : ℂ) hx_ball,
      show (-3 : ℂ) + 4 * (1 + (x : ℂ))⁻¹ = ((-3 + 4 / (1 + x) : ℝ) : ℂ) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr h1x],
      Complex.ofReal_re]
    have hle : 4 / (1 + x) ≤ 8 / 3 := (div_le_iff₀ (by linarith [hx.1])).mpr (by linarith [hx.1])
    linarith
  have hderiv_x₀_ne : deriv f (x₀ : ℂ) ≠ 0 := fun h0 ↦ by
    have hle := hderiv_re_le x₀ hx₀_mem
    rw [h0, Complex.zero_re] at hle
    linarith
  have hdslope_x₀ : dslope f 0 (x₀ : ℂ) = 0 := by
    rw [hf_norm.dslope_eq_div hx₀_ne, hfx₀, zero_div]
  have hnot_b2 : ¬ Complex.IsBazilevicTypeTwo 1 (-1) f := fun hb2 ↦
    hb2.dslope_ne_zero hx₀_ball hdslope_x₀
  have hg_anti : StrictAntiOn g (Set.Icc (1 / 2 : ℝ) (4 / 5)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hg_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have h1x : 1 + x ≠ 0 := ne_of_gt (by linarith [hx.1])
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      have hc := ((hasDerivAt_id' x).const_add (1 : ℝ)).log h1x
      simpa [div_eq_mul_inv] using hc
    have hdg : HasDerivAt g (-3 + 4 * (1 / (1 + x))) x :=
      (((hasDerivAt_id' x).const_mul (-3)).fun_add (hd1.const_mul 4)).congr_deriv (by ring)
    rw [hdg.deriv]
    have hle : 4 * (1 / (1 + x)) ≤ 8 / 3 := by
      rw [mul_one_div, div_le_iff₀ (by linarith [hx.1])]; linarith [hx.1]
    linarith
  have hnot_raw :
      ¬ DifferentiableOn ℂ (fun z ↦ (z * deriv f z / f z) * (f z / z)) (Metric.ball 0 1) := by
    intro hdiff_raw
    let R : ℂ → ℂ := fun z ↦ (z * deriv f z / f z) * (f z / z)
    have hR_cont : ContinuousAt R (x₀ : ℂ) :=
      (hdiff_raw.continuousOn.continuousWithinAt hx₀_ball).continuousAt
        (isOpen_ball.mem_nhds hx₀_ball)
    have hx₀_lt : x₀ < 4 / 5 := by
      rcases hx₀_mem.2.eq_or_lt with rfl | hlt
      · linarith
      · exact hlt
    have htend₁ : Tendsto (fun y : ℝ ↦ R (y : ℂ)) (𝓝[>] x₀) (𝓝 0) := by
      have hRx₀ : R (x₀ : ℂ) = 0 := by simp [R, hfx₀]
      rw [← hRx₀]
      exact (hR_cont.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have htend₂ : Tendsto (fun y : ℝ ↦ R (y : ℂ)) (𝓝[>] x₀)
        (𝓝 (deriv f (x₀ : ℂ))) := by
      have hf_cont : ContinuousAt (deriv f) (x₀ : ℂ) :=
        ((hf_diff.deriv isOpen_ball).continuousOn.continuousWithinAt hx₀_ball).continuousAt
          (isOpen_ball.mem_nhds hx₀_ball)
      have hlim : Tendsto (fun y : ℝ ↦ deriv f (y : ℂ)) (𝓝[>] x₀)
          (𝓝 (deriv f (x₀ : ℂ))) :=
        (hf_cont.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx₀_lt] with y hy
      have hy_mem : y ∈ Set.Icc (1 / 2 : ℝ) (4 / 5) := ⟨hx₀_mem.1.trans hy.1.le, hy.2.le⟩
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy_mem.1])
      have hgy_ne : g y ≠ 0 :=
        ne_of_lt (by rw [← hx₀_eq]; exact hg_anti hx₀_mem hy_mem hy.1)
      have hfy_ne : f (y : ℂ) ≠ 0 := by
        rw [hf_real y hy_mem]; exact Complex.ofReal_ne_zero.mpr hgy_ne
      dsimp only [R]
      field_simp [hy_ne, hfy_ne]
    exact hderiv_x₀_ne (tendsto_nhds_unique htend₁ htend₂).symm
  exact ⟨hf_norm, hre_gt,
    ⟨x₀, hx₀_mem, hx₀_ball, hx₀_ne, hfx₀, hderiv_x₀_ne, hdslope_x₀⟩, hnot_b2, hnot_raw⟩

/-! ### Pinchuk–Padmanabhan Carathéodory Decomposition `\eqref{e1.8}` and Remarks -/

/-- Decomposition `\eqref{e1.8}` of the Pinchuk–Padmanabhan class $\mathcal{P}_k(\rho)$ for
$k \ge 2$ and $\rho < 1$: $p \in \mathcal{P}_k(\rho)$ if and only if there exist
$p_1, p_2 \in \mathcal{P}(\rho)$ with $p = (k/4 + 1/2) p_1 - (k/4 - 1/2) p_2$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem pinchukPadmanabhan_iff_e1_8 {k ρ : ℝ} (hk : 2 ≤ k) (hρ : ρ < 1) {p : ℂ → ℂ} :
    Complex.IsPinchukPadmanabhan k ρ p ↔
      ∃ p₁ p₂ : ℂ → ℂ, Complex.IsCaratheodoryOfOrder ρ p₁ ∧ Complex.IsCaratheodoryOfOrder ρ p₂ ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          p z = ((k / 4 + 1 / 2 : ℝ) : ℂ) * p₁ z - ((k / 4 - 1 / 2 : ℝ) : ℂ) * p₂ z :=
  Complex.isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk hρ

/-- Specialization $\mathcal{P}_2(\rho) = \mathcal{P}(\rho)$ for $\rho < 1$. -/
theorem pinchukPadmanabhan_two_eq_caratheodoryOfOrder {ρ : ℝ} (hρ : ρ < 1) {p : ℂ → ℂ} :
    Complex.IsPinchukPadmanabhan 2 ρ p ↔ Complex.IsCaratheodoryOfOrder ρ p :=
  Complex.isPinchukPadmanabhan_two_iff hρ

/-- Specialization $\mathcal{P}_2(0) = \mathcal{P}$ with the normalized Carathéodory class. -/
theorem pinchukPadmanabhan_two_zero_eq_caratheodory {p : ℂ → ℂ} :
    Complex.IsPinchukPadmanabhan 2 0 p ↔ Complex.IsNormalizedCaratheodory p :=
  Complex.isPinchukPadmanabhan_two_zero_iff

/-! ### Remark 1.3 and Example 1.5 (Singh $\mathcal{B}_2$, $\mathcal{B}_3$, $\mathcal{B}_4$) -/

private lemma cpow_sub_one_eq_mul_inv {w : ℂ} (hw : w ≠ 0) (ϑ : ℝ) :
    w ^ ((ϑ - 1 : ℝ) : ℂ) = w ^ (ϑ : ℂ) * w⁻¹ := by
  have h1 : w⁻¹ = w ^ (-1 : ℂ) := (Complex.cpow_neg_one w).symm
  rw [h1, ← Complex.cpow_add _ _ hw]
  congr 1
  push_cast
  ring

private lemma dslope_mittagLefflerOp_zero_one_zero_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    Set.EqOn (dslope (mittagLefflerOp 0 1 0 1 f) 0) (dslope f 0) (Metric.ball 0 1) := by
  intro w hw
  have heq := mittagLefflerOp_zero_zero_one_eqOn 1 hf
  by_cases hw0 : w = 0
  · subst hw0
    rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq]
  · rw [dslope_of_ne _ hw0, dslope_of_ne _ hw0, slope_def_field, slope_def_field,
      heq hw, heq (mem_ball_self one_pos)]

private lemma dslope_mittagLefflerOp_one_one_zero_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    dslope (mittagLefflerOp 1 1 0 1 f) 0 w = deriv f w := by
  have hE0 := dslope_mittagLefflerOp_zero_one_zero_one hf
  have hrec := dslope_mittagLefflerOp_succ 0 1 (Or.inr rfl)
    (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
    hf.differentiableOn hw
  rw [hE0 hw, (hE0.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq] at hrec
  have hs := (hasDerivAt_id' w).fun_mul
    ((hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)
  have hfeq : (fun u ↦ u * dslope f 0 u) = f := funext fun u ↦ (hf.eq_mul_dslope u).symm
  rw [hfeq, one_mul] at hs
  rw [hrec, hs.deriv]
  simp

private lemma mittagLefflerBazilevicExpr_gamma_one_eqOn (ϑ : ℝ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    Set.EqOn (mittagLefflerBazilevicExpr 0 1 0 1 1 ϑ f)
      (fun z ↦ deriv f z * dslope f 0 z ^ ((ϑ - 1 : ℝ) : ℂ)) (Metric.ball 0 1) := fun z hz ↦ by
  rw [mittagLefflerBazilevicExpr_apply, dslope_mittagLefflerOp_zero_one_zero_one hf hz,
    dslope_mittagLefflerOp_one_one_zero_one hf hz]
  ring

private lemma mittagLefflerBazilevicExpr_gamma_one_eq_typeTwo (ϑ : ℝ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    Set.EqOn (mittagLefflerBazilevicExpr 0 1 0 1 1 ϑ f)
      (fun z ↦ logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ)) (Metric.ball 0 1) := fun z hz ↦ by
  rw [mittagLefflerBazilevicExpr_gamma_one_eqOn ϑ hf hz]
  dsimp only
  rw [cpow_sub_one_eq_mul_inv (hne z hz) ϑ,
    hf.logDerivNormalized_eq_deriv_div_dslope hz (hne z hz)]
  ring

/-- Core specialization equivalence for $m = 0, \lambda = 1, \alpha = 0, \beta = 1, \gamma = 1,
k = 2$, any $\vartheta \in \mathbb{R}$, and $0 \le \rho < 1$:
$\mathcal{M}^{0,1}_{1,0,1}(2,\vartheta,\rho) = \mathcal{B}_2(\vartheta,\rho)$. -/
theorem inMittagLefflerBazilevic_zero_one_zero_one_two_iff (ϑ : ℝ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : ℂ → ℂ} :
    InMittagLefflerBazilevic 0 1 0 1 1 2 ϑ ρ f ↔ Complex.IsBazilevicTypeTwo ϑ ρ f := by
  constructor
  · intro hf_in
    obtain ⟨hf, hp⟩ := (inMittagLefflerBazilevic_iff 0 1 0 1 1 2 ϑ ρ f).mp hf_in
    have hcara := (Complex.isPinchukPadmanabhan_two_iff hρ1).mp hp
    have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
      by_cases hϑ1 : ϑ = 1
      · subst hϑ1
        have hderiv_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z).re := fun z hz ↦ by
          have hexpr : mittagLefflerBazilevicExpr 0 1 0 1 1 1 f z = deriv f z := by
            rw [mittagLefflerBazilevicExpr_gamma_one_eqOn 1 hf hz]
            simp
          have hgt := hcara.re_gt hz
          rw [hexpr] at hgt
          exact hρ0.trans_lt hgt
        exact fun _ hz ↦ (Complex.isNoshiroWarschawski_iff_deriv_re_pos.mpr
          ⟨hf, hderiv_re⟩).isSchlicht.dslope_ne_zero hz
      · intro z hz h0
        have hre := hcara.re_gt hz
        have hsub_ne : ((ϑ - 1 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hϑ1)
        have hval : mittagLefflerBazilevicExpr 0 1 0 1 1 ϑ f z = 0 := by
          rw [mittagLefflerBazilevicExpr_gamma_one_eqOn ϑ hf hz]
          dsimp only
          rw [h0, Complex.zero_cpow hsub_ne, mul_zero]
        rw [hval, Complex.zero_re] at hre
        linarith
    exact Complex.isBazilevicTypeTwo_iff.mpr
      ⟨hf, hne, hcara.congr (mittagLefflerBazilevicExpr_gamma_one_eq_typeTwo ϑ hf hne)⟩
  · intro hf2
    obtain ⟨hf, hne, hp⟩ := Complex.isBazilevicTypeTwo_iff.mp hf2
    refine (inMittagLefflerBazilevic_iff 0 1 0 1 1 2 ϑ ρ f).mpr
      ⟨hf, (Complex.isPinchukPadmanabhan_two_iff hρ1).mpr ?_⟩
    exact hp.congr (mittagLefflerBazilevicExpr_gamma_one_eq_typeTwo ϑ hf hne).symm

/-- **Remark 1.3** (after Definition 1.2):
$\mathcal{M}^{0,1}_{1,0,1}(2,\vartheta,0) = \mathcal{B}_2(\vartheta,0)$ ($\vartheta > 0$),
$\mathcal{M}^{0,1}_{1,0,1}(2,0,0) = \mathcal{B}_3(0) = \mathcal{S}^*(0)$, and
$\mathcal{M}^{0,1}_{1,0,1}(2,1,0) = \mathcal{B}_4(0) = \mathcal{P}'$, all lying in
$\mathcal{B} \subseteq \mathcal{S}$. -/
theorem remark_1_3 {ϑ : ℝ} (hϑ : 0 < ϑ) {f : ℂ → ℂ} :
    ((InMittagLefflerBazilevic 0 1 0 1 1 2 ϑ 0 f ↔ Complex.IsBazilevicTypeTwo ϑ 0 f) ∧
        (InMittagLefflerBazilevic 0 1 0 1 1 2 ϑ 0 f →
          Complex.IsBazilevic f ∧ Complex.IsSchlicht f)) ∧
      ((InMittagLefflerBazilevic 0 1 0 1 1 2 0 0 f ↔ Complex.IsStarlikeOfOrder 0 f) ∧
        (InMittagLefflerBazilevic 0 1 0 1 1 2 0 0 f →
          Complex.IsBazilevic f ∧ Complex.IsSchlicht f)) ∧
      ((InMittagLefflerBazilevic 0 1 0 1 1 2 1 0 f ↔ Complex.IsNoshiroWarschawski f) ∧
        (InMittagLefflerBazilevic 0 1 0 1 1 2 1 0 f →
          Complex.IsBazilevic f ∧ Complex.IsSchlicht f)) := by
  have hb2 : InMittagLefflerBazilevic 0 1 0 1 1 2 ϑ 0 f ↔ Complex.IsBazilevicTypeTwo ϑ 0 f :=
    inMittagLefflerBazilevic_zero_one_zero_one_two_iff ϑ le_rfl one_pos
  have hb3 : InMittagLefflerBazilevic 0 1 0 1 1 2 0 0 f ↔ Complex.IsStarlikeOfOrder 0 f :=
    (inMittagLefflerBazilevic_zero_one_zero_one_two_iff 0 le_rfl one_pos).trans
      Complex.isBazilevicTypeTwo_zero_iff
  have hb4 : InMittagLefflerBazilevic 0 1 0 1 1 2 1 0 f ↔ Complex.IsNoshiroWarschawski f :=
    (inMittagLefflerBazilevic_zero_one_zero_one_two_iff 1 le_rfl one_pos).trans
      Complex.isBazilevicTypeTwo_one_zero_iff
  refine ⟨⟨hb2, fun hf ↦ ?_⟩, ⟨hb3, fun hf ↦ ?_⟩, ⟨hb4, fun hf ↦ ?_⟩⟩
  · have h2 := hb2.mp hf
    exact ⟨h2.isBazilevic hϑ, h2.isSchlicht hϑ⟩
  · have h3 := hb3.mp hf
    exact ⟨h3.isBazilevic le_rfl, h3.isSchlicht le_rfl⟩
  · have h4 := hb4.mp hf
    exact ⟨h4.isCloseToConvex.isBazilevic, h4.isSchlicht⟩

/-- **Example 1.5** (Bazilevič–Singh subclass): for any $\vartheta \in \mathbb{R}$ (in particular
$\vartheta > 0$) and $0 \le \rho < 1$, $\mathcal{M}^{0,1}_{1,0,1}(2,\vartheta,\rho)$ coincides with
$\mathcal{B}_2(\vartheta,\rho)$. -/
theorem example_1_5 (ϑ : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : ℂ → ℂ} :
    InMittagLefflerBazilevic 0 1 0 1 1 2 ϑ ρ f ↔ Complex.IsBazilevicTypeTwo ϑ ρ f :=
  inMittagLefflerBazilevic_zero_one_zero_one_two_iff ϑ hρ0 hρ1

/-- Non-identity witness for `example_1_5` and `remark_1_3`: there exists `f ≠ id` in
$\mathcal{M}^{0,1}_{1,0,1}(2,1,0) = \mathcal{B}_2(1,0) = \mathcal{P}' \subseteq \mathcal{B}$. -/
theorem example_1_5_witness :
    ∃ f : ℂ → ℂ, f ≠ id ∧ InMittagLefflerBazilevic 0 1 0 1 1 2 1 0 f ∧
      Complex.IsBazilevicTypeTwo 1 0 f ∧ Complex.IsNoshiroWarschawski f ∧
      Complex.IsBazilevic f ∧ Complex.IsSchlicht f := by
  obtain ⟨f, hne, hf2⟩ := Complex.exists_isBazilevicTypeTwo
  have hnw : Complex.IsNoshiroWarschawski f := Complex.isBazilevicTypeTwo_one_zero_iff.mp hf2
  have hin : InMittagLefflerBazilevic 0 1 0 1 1 2 1 0 f :=
    (example_1_5 1 le_rfl one_pos).mpr hf2
  exact ⟨f, hne, hin, hf2, hnw, hnw.isCloseToConvex.isBazilevic, hnw.isSchlicht⟩

end Papers.arxiv_2109_13509
