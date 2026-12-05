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
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic Quadratic Proximal (LQP) Regularizer Properties

Nonnegativity, strict definiteness, gradient, convexity, lower semicontinuity, and composite
first-order optimality for the Logarithmic Quadratic Proximal (LQP) regularizer (`arXiv:2103.16752`
§2).

## Main declarations

- `lqpRegVal_nonneg`, `lqpRegVal_eq_zero_iff`, `hasGradientAt_lqpRegVal`, `convexOn_lqpRegVal`:
  nonnegativity, strict definiteness, gradient, and convexity of the finite LQP regularizer
  on `\mathbb{R}_{++}^d`.
- `lqpReg_nonneg`, `lqpReg_eq_zero_iff`, `lowerSemicontinuous_lqpReg`: nonnegativity, strict
  definiteness, and lower semicontinuity of the extended-real LQP regularizer `d(v, z)`.
- `isMinOn_add_iff_vi`: first-order optimality condition for composite convex minimization.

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
    · have hsum_s0 : ∑ i ∈ s, w i = 0 := by linarith
      have hwi0 : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hws0).mp hsum_s0
      have hxs0 : ∑ i ∈ s, w i • x i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hwi0 i hi]
      have hths0 : ∑ i ∈ s, w i * θ (x i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hwi0 i hi]
      rw [hwa1, one_smul, hxs0, add_zero, one_mul, hths0, add_zero]
    · have hrem_pos : 0 < 1 - w a := by
        have : w a ≤ 1 := by linarith
        exact sub_pos.mpr (lt_of_le_of_ne this hwa1)
      have hrem_ne : 1 - w a ≠ 0 := ne_of_gt hrem_pos
      let w' : ι → ℝ := fun i ↦ w i / (1 - w a)
      have hw'0 : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦ div_nonneg (hws0 i hi) (le_of_lt hrem_pos)
      have hw'1 : ∑ i ∈ s, w' i = 1 := by
        dsimp [w']
        rw [← Finset.sum_div, show ∑ i ∈ s, w i = 1 - w a by linarith, div_self hrem_ne]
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
      linarith

private lemma lqp_scalar_term_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 ≤ a ^ 2 * Real.log (a / t) + t * a - a ^ 2 := by
  have hlog : Real.log (t / a) ≤ t / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht ha)
  have hlog_inv : Real.log (a / t) = -Real.log (t / a) := by
    rw [← inv_div, Real.log_inv]
  have h1 : a ^ 2 * Real.log (a / t) + t * a - a ^ 2 =
      a ^ 2 * (t / a - 1 - Real.log (t / a)) := by
    have hne : a ≠ 0 := ne_of_gt ha
    rw [hlog_inv]
    field_simp [hne]
    ring
  rw [h1]
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-- Nonnegativity of `lqpRegVal μ z v` for `0 ≤ μ` and `z, v ∈ \mathbb{R}_{++}^d`
(Section 2, line 241). -/
theorem lqpRegVal_nonneg {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {z v : EuclideanSpace ℝ (Fin d)} (hz : z ∈ posOrthant d) (hv : v ∈ posOrthant d) :
    0 ≤ lqpRegVal μ z v := by
  rw [lqpRegVal_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact add_nonneg (by positivity)
    (mul_nonneg hμ (lqp_scalar_term_nonneg (hz j) (hv j)))

/-- `lqpRegVal μ z v = 0` if and only if `v = z` for `0 ≤ μ` and `z, v ∈ \mathbb{R}_{++}^d`
(Section 2, line 241). -/
theorem lqpRegVal_eq_zero_iff {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {z v : EuclideanSpace ℝ (Fin d)} (hz : z ∈ posOrthant d) (hv : v ∈ posOrthant d) :
    lqpRegVal μ z v = 0 ↔ v = z := by
  constructor
  · intro h0
    rw [lqpRegVal_def] at h0
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      add_nonneg (by positivity) (mul_nonneg hμ (lqp_scalar_term_nonneg (hz j) (hv j)))).mp h0
    ext j
    have hj := hsum j (Finset.mem_univ j)
    have hmu_term : 0 ≤ μ * (z j ^ 2 * Real.log (z j / v j) + v j * z j - z j ^ 2) :=
      mul_nonneg hμ (lqp_scalar_term_nonneg (hz j) (hv j))
    have hsq0 : (1 / 2 : ℝ) * (v j - z j) ^ 2 = 0 := by
      linarith [sq_nonneg (v j - z j)]
    have hdiff : v j - z j = 0 := by nlinarith
    exact sub_eq_zero.mp hdiff
  · rintro rfl
    rw [lqpRegVal_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : v j ≠ 0 := ne_of_gt (hv j)
    simp only [div_self hne, Real.log_one, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0),
      zero_add]
    ring

/-- Gradient of `v ↦ lqpRegVal μ z v` at `v ∈ \mathbb{R}_{++}^d` (Section 2, line 244). -/
theorem hasGradientAt_lqpRegVal {d : ℕ} (μ : ℝ)
    {z v : EuclideanSpace ℝ (Fin d)} (hz : z ∈ posOrthant d) (hv : v ∈ posOrthant d) :
    HasGradientAt (lqpRegVal μ z) (lqpGrad μ z v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : lqpRegVal μ z = fun u : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin d, ((1 / 2 : ℝ) * (u j - z j) ^ 2 +
        μ * (z j ^ 2 * Real.log (z j / u j) + u j * z j - z j ^ 2)) := by
    ext u
    exact lqpRegVal_def μ z u
  rw [hfun]
  have hsum : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin d, ((1 / 2 : ℝ) * (u j - z j) ^ 2 +
          μ * (z j ^ 2 * Real.log (z j / u j) + u j * z j - z j ^ 2)))
      (∑ j : Fin d,
        (((v j - z j) + μ * (z j - z j ^ 2 / v j)) •
          (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) v := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hproj : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ u j)
        (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - z j) ^ 2 +
        μ * (z j ^ 2 * Real.log (z j / t) + t * z j - z j ^ 2))
        ((v j - z j) + μ * (z j - z j ^ 2 / v j)) (v j) := by
      have hvj : v j ≠ 0 := ne_of_gt (hv j)
      have hzj : z j ≠ 0 := ne_of_gt (hz j)
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (z j / t)) (-(v j)⁻¹) (v j) := by
        have hd : HasDerivAt (fun t : ℝ ↦ z j * t⁻¹) (z j * -(v j ^ 2)⁻¹) (v j) :=
          (hasDerivAt_inv hvj).const_mul (z j)
        have hpos : z j * (v j)⁻¹ ≠ 0 := mul_ne_zero hzj (inv_ne_zero hvj)
        have hcomp_log := HasDerivAt.comp (v j) (Real.hasDerivAt_log hpos) hd
        convert hcomp_log using 1
        · ext t
          simp [div_eq_mul_inv]
        · field_simp [hvj, hzj]
      have hquad : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - z j) ^ 2) (v j - z j) (v j) := by
        have hd : HasDerivAt (fun t : ℝ ↦ (t - z j) ^ 2) (2 * (v j - z j) ^ 1 * 1) (v j) :=
          ((hasDerivAt_id (v j)).sub_const (z j)).pow 2
        convert hd.const_mul (1 / 2 : ℝ) using 1
        ring
      have hlin : HasDerivAt (fun t : ℝ ↦ t * z j - z j ^ 2) (1 * z j) (v j) :=
        ((hasDerivAt_id (v j)).mul_const (z j)).sub_const (z j ^ 2)
      have hcomb := hquad.add (((hlog.const_mul (z j ^ 2)).add hlin).const_mul μ)
      convert hcomb using 1
      · ext t
        simp only [Pi.add_apply]
        ring
      · field_simp [hvj]
        ring
    have hcomp := h1.comp_hasFDerivAt v hproj
    convert hcomp using 1
    ext u
    simp [mul_comm]
  convert hsum using 1
  ext u
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    mul_comm]

/-- Convexity of `v ↦ lqpRegVal μ z v` on `\mathbb{R}_{++}^d` for `0 ≤ μ`
(Section 2, line 241). -/
theorem convexOn_lqpRegVal {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ posOrthant d) :
    ConvexOn ℝ (posOrthant d) (lqpRegVal μ z) := by
  have hfun : lqpRegVal μ z = fun u : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin d, ((1 / 2 : ℝ) * (u j - z j) ^ 2 +
        μ * (z j ^ 2 * Real.log (z j / u j) + u j * z j - z j ^ 2)) := by
    ext u
    exact lqpRegVal_def μ z u
  rw [hfun]
  have hterm : ∀ j : Fin d, ConvexOn ℝ (posOrthant d) (fun u : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * (u j - z j) ^ 2 +
        μ * (z j ^ 2 * Real.log (z j / u j) + u j * z j - z j ^ 2)) := by
    intro j
    have h1d : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦
        (1 / 2 : ℝ) * (t - z j) ^ 2 + μ * (z j ^ 2 * Real.log (z j / t) + t * z j - z j ^ 2)) := by
      have hq : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - z j) ^ 2) := by
        have hsq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (t - z j) ^ 2) := by
          refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
          have hlin : a * x + b * y - z j = a * (x - z j) + b * (y - z j) := by
            calc
              a * x + b * y - z j = a * x + b * y - (a + b) * z j := by rw [hab, one_mul]
              _ = a * (x - z j) + b * (y - z j) := by ring
          have hdiff : a * (x - z j) ^ 2 + b * (y - z j) ^ 2 -
              (a * (x - z j) + b * (y - z j)) ^ 2 =
              a * b * ((x - z j) - (y - z j)) ^ 2 := by
            calc
              a * (x - z j) ^ 2 + b * (y - z j) ^ 2 -
                  (a * (x - z j) + b * (y - z j)) ^ 2
                = (a + b) * (a * (x - z j) ^ 2 + b * (y - z j) ^ 2) -
                    (a * (x - z j) + b * (y - z j)) ^ 2 := by rw [hab, one_mul]
              _ = a * b * ((x - z j) - (y - z j)) ^ 2 := by ring
          have hnn : 0 ≤ a * b * ((x - z j) - (y - z j)) ^ 2 := by positivity
          simp only [smul_eq_mul]
          rw [hlin]
          linarith
        exact (hsq.subset (Set.subset_univ _) (convex_Ioi 0)).smul (by positivity)
      have hlog : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) :=
        strictConcaveOn_log_Ioi.concaveOn.neg
      have haff : ConvexOn ℝ (Set.Ioi (0 : ℝ))
          (fun t : ℝ ↦ μ * z j * t + μ * (z j ^ 2 * Real.log (z j) - z j ^ 2)) := by
        refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hlin_c : (a + b) * (μ * (z j ^ 2 * Real.log (z j) - z j ^ 2)) =
            μ * (z j ^ 2 * Real.log (z j) - z j ^ 2) := by rw [hab, one_mul]
        linarith
      have hconv_rhs : ConvexOn ℝ (Set.Ioi (0 : ℝ))
          (fun t : ℝ ↦ (μ * z j ^ 2) * (-Real.log t) +
            (μ * z j * t + μ * (z j ^ 2 * Real.log (z j) - z j ^ 2))) :=
        (hlog.smul (mul_nonneg hμ (sq_nonneg _))).add haff
      refine hq.add (hconv_rhs.congr fun t ht ↦ ?_)
      have ht_ne : t ≠ 0 := ne_of_gt ht
      have hzj : z j ≠ 0 := ne_of_gt (hz j)
      rw [Real.log_div hzj ht_ne]
      ring
    exact (h1d.comp_linearMap
      (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap).subset
        (fun u hu ↦ hu j) (convex_posOrthant d)
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) (convex_posOrthant d)
  | @insert a s ha ih =>
    have hsum_eq : (fun u : EuclideanSpace ℝ (Fin d) ↦
        ∑ j ∈ insert a s, ((1 / 2 : ℝ) * (u j - z j) ^ 2 +
          μ * (z j ^ 2 * Real.log (z j / u j) + u j * z j - z j ^ 2))) =
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          ((1 / 2 : ℝ) * (u a - z a) ^ 2 +
            μ * (z a ^ 2 * Real.log (z a / u a) + u a * z a - z a ^ 2)) +
          ∑ j ∈ s, ((1 / 2 : ℝ) * (u j - z j) ^ 2 +
            μ * (z j ^ 2 * Real.log (z j / u j) + u j * z j - z j ^ 2))) := by
      ext u
      exact Finset.sum_insert ha
    rw [hsum_eq]
    exact (hterm a).add ih

/-- First-order optimality condition for minimizing `f + h` over a convex set `\Omega`
(`Lemma 2`). -/
theorem isMinOn_add_iff_vi {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Convex ℝ Ω)
    {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Ω f) (hh : ConvexOn ℝ Ω h)
    {xStar gradH : EuclideanSpace ℝ (Fin d)}
    (hh' : HasGradientAt h gradH xStar) :
    (xStar ∈ Ω ∧ IsMinOn (fun x ↦ f x + h x) Ω xStar) ↔
      (xStar ∈ Ω ∧ ∀ x ∈ Ω, 0 ≤ f x - f xStar + inner ℝ (x - xStar) gradH) := by
  constructor
  · rintro ⟨hxStar, hmin⟩
    refine ⟨hxStar, fun x hx ↦ ?_⟩
    have ht_lim : Filter.Tendsto
        (fun t : ℝ ↦ (f x - f xStar) + t⁻¹ * (h (xStar + t • (x - xStar)) - h xStar))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((f x - f xStar) + inner ℝ gradH (x - xStar))) := by
      refine tendsto_const_nhds.add ?_
      have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • (x - xStar)) ((1 : ℝ) • (x - xStar)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (x - xStar)).const_add xStar
      have hh0 : HasFDerivAt h (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) gradH)
          (xStar + (0 : ℝ) • (x - xStar)) := by
        simpa using hh'.hasFDerivAt
      have hcomp := (hh0.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero
      simpa [smul_eq_mul] using
        hcomp.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht)
    have h_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 ≤ (f x - f xStar) + t⁻¹ * (h (xStar + t • (x - xStar)) - h xStar) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem : (1 - t) • xStar + t • x ∈ Ω :=
        hΩ hxStar hx (by linarith [ht.2]) (le_of_lt ht.1) (by ring)
      have hcomb : (1 - t) • xStar + t • x = xStar + t • (x - xStar) := by module
      rw [hcomb] at hmem
      have hle : f xStar + h xStar ≤ f (xStar + t • (x - xStar)) + h (xStar + t • (x - xStar)) :=
        hmin hmem
      have hf_conv : f (xStar + t • (x - xStar)) ≤ (1 - t) * f xStar + t * f x := by
        rw [← hcomb]
        exact hf.2 hxStar hx (by linarith [ht.2]) (le_of_lt ht.1) (by ring)
      have hmul : 0 ≤ t * ((f x - f xStar) + t⁻¹ * (h (xStar + t • (x - xStar)) - h xStar)) := by
        have ht0 : t ≠ 0 := ne_of_gt ht.1
        calc
          0 ≤ (f (xStar + t • (x - xStar)) + h (xStar + t • (x - xStar))) - (f xStar + h xStar) :=
            sub_nonneg.mpr hle
          _ ≤ ((1 - t) * f xStar + t * f x + h (xStar + t • (x - xStar))) - (f xStar +
            h xStar) := by
            linarith
          _ = t * ((f x - f xStar) + t⁻¹ * (h (xStar + t • (x - xStar)) - h xStar)) := by
            field_simp [ht0]
            ring
      exact nonneg_of_mul_nonneg_right hmul ht.1
    rw [real_inner_comm]
    exact ge_of_tendsto ht_lim h_ev
  · rintro ⟨hxStar, hvi⟩
    refine ⟨hxStar, fun x hx ↦ ?_⟩
    have ht_lim : Filter.Tendsto
        (fun t : ℝ ↦ t⁻¹ * (h (xStar + t • (x - xStar)) - h xStar))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (inner ℝ gradH (x - xStar))) := by
      have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • (x - xStar)) ((1 : ℝ) • (x - xStar)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (x - xStar)).const_add xStar
      have hh0 : HasFDerivAt h (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) gradH)
          (xStar + (0 : ℝ) • (x - xStar)) := by
        simpa using hh'.hasFDerivAt
      have hcomp := (hh0.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero
      simpa [smul_eq_mul] using
        hcomp.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht)
    have h_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        t⁻¹ * (h (xStar + t • (x - xStar)) - h xStar) ≤ h x - h xStar := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : (1 - t) • xStar + t • x = xStar + t • (x - xStar) := by module
      have hh_conv : h (xStar + t • (x - xStar)) ≤ (1 - t) * h xStar + t * h x := by
        rw [← hcomb]
        exact hh.2 hxStar hx (by linarith [ht.2]) (le_of_lt ht.1) (by ring)
      have ht0 : t ≠ 0 := ne_of_gt ht.1
      have hmul : t * (t⁻¹ * (h (xStar + t • (x - xStar)) - h xStar)) ≤ t * (h x - h xStar) := by
        calc
          t * (t⁻¹ * (h (xStar + t • (x - xStar)) - h xStar)) =
              h (xStar + t • (x - xStar)) - h xStar := by field_simp [ht0]
          _ ≤ ((1 - t) * h xStar + t * h x) - h xStar := by linarith
          _ = t * (h x - h xStar) := by ring
      exact le_of_mul_le_mul_left hmul ht.1
    have hgrad_le0 : inner ℝ gradH (x - xStar) ≤ h x - h xStar :=
      le_of_tendsto ht_lim h_ev
    have hgrad_le : inner ℝ (x - xStar) gradH ≤ h x - h xStar := by
      rwa [real_inner_comm] at hgrad_le0
    have hvix := hvi x hx
    change f xStar + h xStar ≤ f x + h x
    linarith

/-- Extended-real nonnegativity `0 ≤ d(v, z)` for `0 ≤ μ` and `z ∈ \mathbb{R}_{++}^d`
(Section 2, line 241). -/
theorem lqpReg_nonneg {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ posOrthant d)
    (v : EuclideanSpace ℝ (Fin d)) :
    (0 : EReal) ≤ lqpReg μ z v := by
  by_cases hv : v ∈ posOrthant d
  · rw [lqpReg_of_mem μ z hv]
    exact EReal.coe_nonneg.mpr (lqpRegVal_nonneg hμ hz hv)
  · rw [lqpReg_of_not_mem μ z hv]
    exact le_top

/-- Extended-real strict definiteness `d(v, z) = 0 ↔ v = z` for `0 ≤ μ` and
`z ∈ \mathbb{R}_{++}^d` (Section 2, line 241). -/
theorem lqpReg_eq_zero_iff {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ posOrthant d)
    (v : EuclideanSpace ℝ (Fin d)) :
    lqpReg μ z v = 0 ↔ v = z := by
  by_cases hv : v ∈ posOrthant d
  · rw [lqpReg_of_mem μ z hv, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    exact lqpRegVal_eq_zero_iff hμ hz hv
  · rw [lqpReg_of_not_mem μ z hv]
    refine ⟨fun h ↦ False.elim (EReal.top_ne_zero h), ?_⟩
    rintro rfl
    exact False.elim (hv hz)

/-- Lower semicontinuity (closedness) of the extended-real LQP regularizer `v ↦ d(v, z)` on
`\mathbb{R}^d` for `0 < μ` and `z ∈ \mathbb{R}_{++}^d` (Section 2, line 241). -/
theorem lowerSemicontinuous_lqpReg {d : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ posOrthant d) :
    LowerSemicontinuous (lqpReg μ z) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  induction y using EReal.rec with
  | bot =>
    have hemp : lqpReg μ z ⁻¹' Set.Ioi (⊥ : EReal) = Set.univ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le EReal.bot_lt_zero (lqpReg_nonneg (le_of_lt hμ) hz v)
    rw [hemp]
    exact isOpen_univ
  | top =>
    have hemp : lqpReg μ z ⁻¹' Set.Ioi (⊤ : EReal) = ∅ := by
      ext v
      simp
    rw [hemp]
    exact isOpen_empty
  | coe r =>
    rw [Metric.isOpen_iff]
    intro v0 hv0
    simp only [Set.mem_preimage, Set.mem_Ioi] at hv0
    by_cases hv0_pos : v0 ∈ posOrthant d
    · rw [lqpReg_of_mem μ z hv0_pos, EReal.coe_lt_coe_iff] at hv0
      have hcont : ContinuousOn (lqpRegVal μ z) (posOrthant d) := by
        have hfun : lqpRegVal μ z = fun u : EuclideanSpace ℝ (Fin d) ↦
            ∑ j : Fin d, ((1 / 2 : ℝ) * (u j - z j) ^ 2 +
              μ * (z j ^ 2 * Real.log (z j / u j) + u j * z j - z j ^ 2)) := by
          ext u
          exact lqpRegVal_def μ z u
        rw [hfun]
        have hterm_cont : ∀ j : Fin d, ContinuousOn (fun u : EuclideanSpace ℝ (Fin d) ↦
            (1 / 2 : ℝ) * (u j - z j) ^ 2 +
              μ * (z j ^ 2 * Real.log (z j / u j) + u j * z j - z j ^ 2)) (posOrthant d) := by
          intro j
          have hproj : ContinuousOn (fun u : EuclideanSpace ℝ (Fin d) ↦ u j) (posOrthant d) :=
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn
          have hdiv : ContinuousOn (fun u : EuclideanSpace ℝ (Fin d) ↦ z j / u j) (posOrthant d) :=
            continuousOn_const.div hproj fun u hu ↦ ne_of_gt (hu j)
          have hlog : ContinuousOn (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.log (z j / u j))
              (posOrthant d) :=
            Real.continuousOn_log.comp hdiv fun u hu ↦ ne_of_gt (div_pos (hz j) (hu j))
          exact (continuousOn_const.mul ((hproj.sub continuousOn_const).pow 2)).add
            (continuousOn_const.mul
              (((continuousOn_const.mul hlog).add (hproj.mul continuousOn_const)).sub
                continuousOn_const))
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty =>
          simpa using (continuousOn_const : ContinuousOn
            (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) (posOrthant d))
        | @insert a s ha ih =>
          have hsum_eq : (fun u : EuclideanSpace ℝ (Fin d) ↦
              ∑ j ∈ insert a s, ((1 / 2 : ℝ) * (u j - z j) ^ 2 +
                μ * (z j ^ 2 * Real.log (z j / u j) + u j * z j - z j ^ 2))) =
              (fun u : EuclideanSpace ℝ (Fin d) ↦
                ((1 / 2 : ℝ) * (u a - z a) ^ 2 +
                  μ * (z a ^ 2 * Real.log (z a / u a) + u a * z a - z a ^ 2)) +
                ∑ j ∈ s, ((1 / 2 : ℝ) * (u j - z j) ^ 2 +
                  μ * (z j ^ 2 * Real.log (z j / u j) + u j * z j - z j ^ 2))) := by
            ext u
            exact Finset.sum_insert ha
          rw [hsum_eq]
          exact (hterm_cont a).add ih
      have hopen_sub : IsOpen (posOrthant d ∩ {u | r < lqpRegVal μ z u}) :=
        hcont.isOpen_inter_preimage (isOpen_posOrthant d) isOpen_Ioi
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_sub v0 ⟨hv0_pos, hv0⟩
      refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
      obtain ⟨hu_pos, hu_gt⟩ := hball hu
      simp only [Set.mem_preimage, Set.mem_Ioi, lqpReg_of_mem μ z hu_pos, EReal.coe_lt_coe_iff]
      exact hu_gt
    · have hex_j : ∃ j0 : Fin d, v0 j0 ≤ 0 := by
        by_contra hall
        push Not at hall
        exact hv0_pos hall
      obtain ⟨j0, hj0⟩ := hex_j
      by_cases hj0_neg : v0 j0 < 0
      · refine ⟨-v0 j0 / 2, by linarith, fun u hu ↦ ?_⟩
        have hu_not : u ∉ posOrthant d := by
          intro hu_pos
          have hdist : |u j0 - v0 j0| < -v0 j0 / 2 := by
            have hle : |u j0 - v0 j0| ≤ ‖u - v0‖ := PiLp.norm_apply_le (u - v0) j0
            rw [Metric.mem_ball, dist_eq_norm] at hu
            linarith
          have hub := (abs_lt.mp hdist).2
          have hu_pos_j0 := hu_pos j0
          linarith
        simp [Set.mem_preimage, Set.mem_Ioi, lqpReg_of_not_mem μ z hu_not]
      · have hj0_eq : v0 j0 = 0 := le_antisymm hj0 (not_lt.mp hj0_neg)
        have hzj0 : 0 < z j0 := hz j0
        have hcoef_pos : 0 < μ * z j0 ^ 2 := mul_pos hμ (sq_pos_of_pos hzj0)
        let M : ℝ := max r 0 + 1
        have hM_pos : 0 < M := by dsimp [M]; positivity
        let δ : ℝ := z j0 * Real.exp (-(M / (μ * z j0 ^ 2) + 1))
        have hδ_pos : 0 < δ := mul_pos hzj0 (Real.exp_pos _)
        refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
        by_cases hu_pos : u ∈ posOrthant d
        · simp only [Set.mem_preimage, Set.mem_Ioi, lqpReg_of_mem μ z hu_pos, EReal.coe_lt_coe_iff]
          have huj0_lt : u j0 < δ := by
            have hle : |u j0 - v0 j0| ≤ ‖u - v0‖ := PiLp.norm_apply_le (u - v0) j0
            rw [hj0_eq, sub_zero] at hle
            rw [Metric.mem_ball, dist_eq_norm] at hu
            linarith [le_abs_self (u j0)]
          have huj0_pos : 0 < u j0 := hu_pos j0
          have hdiv_gt : Real.exp (M / (μ * z j0 ^ 2) + 1) < z j0 / u j0 := by
            rw [lt_div_iff₀ huj0_pos]
            have h1 : Real.exp (M / (μ * z j0 ^ 2) + 1) * δ = z j0 := by
              dsimp [δ]
              rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            nlinarith [Real.exp_pos (M / (μ * z j0 ^ 2) + 1)]
          have hlog_gt : M / (μ * z j0 ^ 2) + 1 < Real.log (z j0 / u j0) := by
            have := Real.log_lt_log (Real.exp_pos _) hdiv_gt
            rwa [Real.log_exp] at this
          have hterm_j0 : M ≤ (1 / 2 : ℝ) * (u j0 - z j0) ^ 2 +
              μ * (z j0 ^ 2 * Real.log (z j0 / u j0) + u j0 * z j0 - z j0 ^ 2) := by
            have hmul := mul_lt_mul_of_pos_left hlog_gt hcoef_pos
            rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hcoef_pos), mul_one] at hmul
            have hprod_pos : 0 < μ * (u j0 * z j0) := by positivity
            have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (u j0 - z j0) ^ 2 := by positivity
            nlinarith
          have hsingle : (1 / 2 : ℝ) * (u j0 - z j0) ^ 2 +
              μ * (z j0 ^ 2 * Real.log (z j0 / u j0) + u j0 * z j0 - z j0 ^ 2) ≤
              lqpRegVal μ z u := by
            rw [lqpRegVal_def]
            exact Finset.single_le_sum
              (f := fun j : Fin d ↦ (1 / 2 : ℝ) * (u j - z j) ^ 2 +
                μ * (z j ^ 2 * Real.log (z j / u j) + u j * z j - z j ^ 2))
              (fun j _ ↦ add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
                (mul_nonneg (le_of_lt hμ) (lqp_scalar_term_nonneg (hz j) (hu_pos j))))
              (Finset.mem_univ j0)
          have hr_lt_M : r < M := by
            dsimp [M]
            linarith [le_max_left r 0]
          linarith
        · simp [Set.mem_preimage, Set.mem_Ioi, lqpReg_of_not_mem μ z hu_pos]

end

end Papers.arxiv_2103_16752
