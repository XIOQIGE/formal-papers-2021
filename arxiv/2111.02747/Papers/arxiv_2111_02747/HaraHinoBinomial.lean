module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerhold, Thomas Simon, "A converse
   to the neo-classical inequality with an application to the Mittag-Leffler function",
   arXiv:2111.02747, https://arxiv.org/abs/2111.02747, DOI:
   https://doi.org/10.1007/s00605-022-01817-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02747.HaraHinoContour

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The Hara--Hino Generalized Binomial Theorem

Complete proof of the Hara--Hino generalized binomial theorem (`\label{thm:binom}`,
`\eqref{eq:binom}`) in Section 3 (`\label{se:prelim}`) of Stefan Gerhold and Thomas Simon, *A
converse to the neo-classical inequality with an application to the Mittag-Leffler function*
(`arXiv:2111.02747`):

1. **Left half-strip contour identity** (`haraHino_contour_left`): Cauchy--Goursat residue
   evaluation on $[-R, 0] \times [-\pi + \delta, \pi - \delta]$ after subtracting the simple poles
   at $\zeta_m = \log \lambda + i (2 m \pi / \alpha)$ for $m \in (\lfloor -\alpha/2 \rfloor,
   \lfloor \alpha/2 \rfloor] \cap \mathbb{Z}$.
2. **Non-integer case for $0 < \lambda \le 1$**: geometric-series summation of Cauchy's unit-circle
   Euler Beta integral for $0 < \lambda < 1$, followed by left-continuous passage $\lambda \to 1^-$
   via dominated convergence on $(0, 1)$.
3. **Full Hara--Hino generalized binomial theorem** (`haraHino_generalized_binomial_complex`,
   `haraHino_generalized_binomial`) for all $\alpha > 0$, $0 < \lambda \le 1$, and $k \in
   \mathbb{N}$, together with the $k = 0$ total-mass identity (`integral_haraHinoKernel_zero`).

## Main declarations

* `haraHino_contour_left`: left half-strip contour evaluation with root-of-unity residues for
  $\alpha > 0$, $\alpha \notin \mathbb{N}$, and $0 < \lambda < 1$.
* `haraHino_generalized_binomial_complex`, `haraHino_generalized_binomial`: complex and real forms
  of the Hara--Hino generalized binomial identity for all $\alpha > 0$, $0 < \lambda \le 1$, and
  $k \in \mathbb{N}$.
* `integral_haraHinoKernel_zero`: explicit evaluation of $\int_0^1 F(t, \lambda, 0)\,dt$ for
  $\alpha > 0$, $\alpha \notin \mathbb{N}$, and $0 < \lambda \le 1$.

## Source correspondence

* `mittag-leffler06.tex`, Section 3 (`\label{se:prelim}`):
  - Theorem 3.1 (`\label{thm:binom}`, `\eqref{eq:binom}`, Theorem 3.2 of Hara--Hino):
    `haraHino_generalized_binomial_complex`, `haraHino_generalized_binomial`,
    `integral_haraHinoKernel_zero`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2111_02747

/-! ### Finite-Sum Limit, Integral, and Kernel Helpers -/

private lemma tendsto_sum_finset {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_and_integral_sum_finset {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, intervalIntegral.integral_zero]
    exact ⟨intervalIntegrable_const, trivial⟩
  | @insert j s' hj ih =>
    obtain ⟨h_int_s, h_eq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hj_int := hf j (Finset.mem_insert_self j s')
    simp_rw [Finset.sum_insert hj]
    exact ⟨hj_int.add h_int_s, (intervalIntegral.integral_add hj_int h_int_s).trans
      (congrArg (fun z ↦ (∫ x in a..b, f j x) + z) h_eq_s)⟩

private noncomputable def haraHinoLeftKernel (α t lam : ℝ) (k : ℕ) : ℝ :=
  t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
    (1 / ‖((t ^ α : ℝ) : ℂ) -
      ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2)

private lemma leftDenomSq_pos {α lam : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hlam0 : 0 < lam) (t : ℝ) :
    0 < ‖((t ^ α : ℝ) : ℂ) -
      ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2 := by
  have hsin := sin_mul_pi_ne_zero_of_not_nat hα hnotint
  have hlamα_pos : 0 < lam ^ α := Real.rpow_pos_of_pos hlam0 α
  have him_ne : (((t ^ α : ℝ) : ℂ) -
      ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I)).im ≠ 0 := by
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero,
      show -(α : ℂ) * Real.pi * Complex.I = ((-(α * Real.pi) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg, neg_neg]
    exact mul_ne_zero hlamα_pos.ne' hsin
  exact sq_pos_of_pos (norm_pos_iff.mpr fun hz ↦ him_ne (by rw [hz, Complex.zero_im]))

private lemma continuousOn_haraHinoLeftKernel {α lam : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hlam0 : 0 < lam) (k : ℕ) {s : Set ℝ} (hs : ∀ t ∈ s, 0 < t ∧ t ≤ 1) :
    ContinuousOn (fun t : ℝ ↦ haraHinoLeftKernel α t lam k) s := by
  have hc1 : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1)) s :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hs t ht).1.ne'
  have hc2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (α * (k : ℝ))) s :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun _ _ ↦ Or.inr (by positivity)
  have hc_tα : ContinuousOn (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ)) s :=
    Complex.continuous_ofReal.continuousOn.comp
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hs t ht).1.ne')
      (mapsTo_univ _ _)
  have hden_c : ContinuousOn (fun t : ℝ ↦
      ‖((t ^ α : ℝ) : ℂ) -
        ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2) s :=
    ContinuousOn.pow (ContinuousOn.norm (hc_tα.sub continuousOn_const)) 2
  exact (hc1.mul hc2).mul
    (continuousOn_const.div hden_c fun t _ ↦ (leftDenomSq_pos hα hnotint hlam0 t).ne')

private lemma intervalIntegrable_haraHinoLeftKernel {α lam : ℝ} (hα : 0 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (haraHinoLeftKernel α t lam k : ℂ)) volume 0 1 := by
  have hbase := intervalIntegrable_haraHinoKernel hα hnotint hlam0 hlam1 k
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbase ⊢
  refine hbase.mono' ((Complex.continuous_ofReal.continuousOn.comp
    (continuousOn_haraHinoLeftKernel hα hnotint hlam0 k (s := Ioo 0 1)
      fun _ ht ↦ ⟨ht.1, ht.2.le⟩)
    (mapsTo_univ _ _)).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hd := leftDenomSq_pos hα hnotint hlam0 t
  have hp1 : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg ht.1.le _
  have hp2 : 0 ≤ (1 - t) ^ (α * (k : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
  rw [Complex.norm_real,
    Real.norm_of_nonneg (by dsimp [haraHinoLeftKernel]; positivity), haraHinoKernel_def]
  dsimp only [haraHinoLeftKernel]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-! ### Left Half-Strip Pole Geometry and Removable Singularities -/

private lemma strict_pole_angle_of_not_nat {α : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    {m : ℤ} (hm : m ∈ Finset.Ioc ⌊-α / 2⌋ ⌊α / 2⌋) :
    -Real.pi < 2 * (m : ℝ) * Real.pi / α ∧ 2 * (m : ℝ) * Real.pi / α < Real.pi := by
  rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor] at hm
  have hlt : (m : ℝ) < α / 2 := by
    rcases lt_or_eq_of_le hm.2 with hstrict | heq
    · exact hstrict
    · exfalso
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm_nn : 0 ≤ m := by exact_mod_cast hm_pos.le
      lift m to ℕ using hm_nn
      have hm_eq : (m : ℝ) = α / 2 := by exact_mod_cast heq
      apply hnotint (2 * m)
      push_cast
      linarith
  exact ⟨(lt_div_iff₀ hα).mpr (by nlinarith [Real.pi_pos]),
    (div_lt_iff₀ hα).mpr (by nlinarith [Real.pi_pos])⟩

private lemma exists_pole_margin (s : Finset ℤ) (θ : ℤ → ℝ)
    (hs : ∀ m ∈ s, -Real.pi < θ m ∧ θ m < Real.pi) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < Real.pi / 2 ∧
      ∀ m ∈ s, -Real.pi + δ₀ < θ m ∧ θ m < Real.pi - δ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos], fun _ hm ↦ False.elim
      (Finset.notMem_empty _ hm)⟩
  | @insert a s' _ ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_mem⟩ :=
      ih (fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
    have ha := hs a (Finset.mem_insert_self a s')
    set δ₀ : ℝ := min δ₁ (min ((θ a + Real.pi) / 2) ((Real.pi - θ a) / 2))
    have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos
      (lt_min (by linarith [ha.1]) (by linarith [ha.2]))
    have hδ₀_le1 : δ₀ ≤ δ₁ := min_le_left _ _
    have hδ₀_le2 : δ₀ ≤ (θ a + Real.pi) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ₀_le3 : δ₀ ≤ (Real.pi - θ a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ₀, hδ₀_pos, lt_of_le_of_lt hδ₀_le1 hδ₁_lt, fun m hm ↦ ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · have hm_ih := hδ₁_mem m hm'
      exact ⟨by linarith, by linarith⟩

private lemma cexp_pole_shift {α lam : ℝ} (hα : 0 < α) (hlam0 : 0 < lam) (m : ℤ) (ζ : ℂ) :
    ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ζ) =
      Complex.exp (-(α : ℂ) *
        (ζ - ((Real.log lam : ℂ) + ((2 * (m : ℝ) * Real.pi / α : ℝ) : ℂ) * Complex.I))) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  rw [Real.rpow_def_of_pos hlam0, Complex.ofReal_exp]
  have hsplit : -(α : ℂ) *
      (ζ - ((Real.log lam : ℂ) + ((2 * (m : ℝ) * Real.pi / α : ℝ) : ℂ) * Complex.I)) =
      ((Real.log lam * α : ℝ) : ℂ) + -(α : ℂ) * ζ +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hαc]
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

private lemma left_denom_eq_zero_iff {α lam : ℝ} (hα : 0 < α) (hlam0 : 0 < lam) {ζ : ℂ}
    (hlo : -Real.pi < ζ.im) (hhi : ζ.im < Real.pi) :
    1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ζ) = 0 ↔
      ∃ m ∈ Finset.Ioc ⌊-α / 2⌋ ⌊α / 2⌋,
        ζ = (Real.log lam : ℂ) + ((2 * (m : ℝ) * Real.pi / α : ℝ) : ℂ) * Complex.I := by
  constructor
  · intro h0
    have hexp : Complex.exp (-(α : ℂ) * (ζ - (Real.log lam : ℂ))) = Complex.exp 0 := by
      have hshift := cexp_pole_shift hα hlam0 0 ζ
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero, add_zero]
        at hshift
      rw [Complex.exp_zero, ← hshift]
      exact (sub_eq_zero.mp h0).symm
    obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    rw [zero_add] at hq
    set m : ℤ := -q
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    have hq_re : ((q : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by
      rw [show (q : ℂ) * (2 * Real.pi * Complex.I) =
        ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    have hq_im : ((q : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (q : ℝ) := by
      rw [show (q : ℂ) * (2 * Real.pi * Complex.I) =
        ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    have hre' : -α * (ζ.re - Real.log lam) = 0 := by simpa [hq_re] using hre
    have hζ_re : ζ.re = Real.log lam := by
      have := (mul_eq_zero.mp hre').resolve_left (neg_ne_zero.mpr hα.ne')
      linarith
    have him' : -α * ζ.im = 2 * Real.pi * (q : ℝ) := by simpa [hq_im] using him
    have hζ_im : ζ.im = 2 * (m : ℝ) * Real.pi / α := by
      rw [eq_div_iff hα.ne']
      have hm_cast : (m : ℝ) = -(q : ℝ) := by dsimp [m]; push_cast; rfl
      rw [hm_cast]
      linarith
    refine ⟨m, Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr ?_, Int.le_floor.mpr ?_⟩, ?_⟩
    · have : -Real.pi * α < ζ.im * α := mul_lt_mul_of_pos_right hlo hα
      rw [hζ_im, div_mul_cancel₀ _ hα.ne'] at this
      nlinarith [Real.pi_pos]
    · have : ζ.im * α < Real.pi * α := mul_lt_mul_of_pos_right hhi hα
      rw [hζ_im, div_mul_cancel₀ _ hα.ne'] at this
      nlinarith [Real.pi_pos]
    · apply Complex.ext <;> simp [hζ_re, hζ_im]
  · rintro ⟨m, _, rfl⟩
    rw [cexp_pole_shift hα hlam0 m]
    simp

private lemma tendsto_single_pole_sub {N : ℂ → ℂ} {ζ₀ : ℂ} (hN : DifferentiableAt ℂ N ζ₀)
    {α : ℝ} (hα : 0 < α) :
    ∃ L : ℂ, Tendsto (fun ζ : ℂ ↦
        N ζ / (1 - Complex.exp (-(α : ℂ) * (ζ - ζ₀))) -
          (α : ℂ)⁻¹ * N ζ₀ * (ζ - ζ₀)⁻¹)
      (𝓝[≠] ζ₀) (𝓝 L) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  obtain ⟨L₀, hL₀⟩ := exists_tendsto_inv_one_sub_cexp_sub_inv hα
  have hw_inv : Tendsto (fun w : ℂ ↦ w * (1 - Complex.exp (-(α : ℂ) * w))⁻¹)
      (𝓝[≠] 0) (𝓝 (α : ℂ)⁻¹) := by
    have h1 := ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hL₀).add_const (α : ℂ)⁻¹
    rw [zero_mul, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw0
    have hw : w ≠ 0 := hw0
    dsimp only [id_eq]; field_simp [hαc, hw]; ring
  have hsub : Tendsto (fun ζ : ℂ ↦ ζ - ζ₀) (𝓝[≠] ζ₀) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [sub_self] using
          ((continuous_sub_right ζ₀).continuousAt (x := ζ₀)).tendsto.mono_left nhdsWithin_le_nhds,
        Filter.Eventually.mono self_mem_nhdsWithin fun ζ hζ ↦ sub_ne_zero.mpr hζ⟩
  have hslope : Tendsto (fun ζ : ℂ ↦ (N ζ - N ζ₀) / (ζ - ζ₀))
      (𝓝[≠] ζ₀) (𝓝 (deriv N ζ₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hN.hasDerivAt).congr fun ζ ↦ slope_def_field N ζ₀ ζ
  refine ⟨deriv N ζ₀ * (α : ℂ)⁻¹ + N ζ₀ * L₀, ?_⟩
  have hcomb := (hslope.mul (hw_inv.comp hsub)).add ((hL₀.comp hsub).const_mul (N ζ₀))
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  have hw0 : ζ - ζ₀ ≠ 0 := sub_ne_zero.mpr hζ
  dsimp only [Function.comp_def]
  rw [div_eq_mul_inv (N ζ)]
  field_simp [hw0, hαc]
  ring

/-! ### Left Half-Strip Contour Identity -/

/-- Left half-strip contour evaluation with root-of-unity residues for $0 < \alpha$,
$\alpha \notin \mathbb{N}$, and $0 < \lambda < 1$. -/
theorem haraHino_contour_left {α lam : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (k : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ θ in (-Real.pi)..Real.pi,
          ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ ((α * (k : ℝ) : ℝ) : ℂ) /
            (1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((θ : ℂ) * Complex.I))) =
      (1 / (α : ℂ)) *
        (∑ ω ∈ rootsOfUnitySet α,
          ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)) -
      ((lam ^ α * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1,
          ((t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
            (1 / ‖((t ^ α : ℝ) : ℂ) -
              ((lam ^ α : ℝ) : ℂ) *
                Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2) : ℝ) : ℂ) := by
  classical
  set a : ℝ := α * (k : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hlamα_pos : 0 < lam ^ α := Real.rpow_pos_of_pos hlam0 α
  have hlamα_lt : lam ^ α < 1 := Real.rpow_lt_one hlam0.le hlam1 hα
  have hlog_lam_neg : Real.log lam < 0 := Real.log_neg hlam0 hlam1
  let M : Finset ℤ := Finset.Ioc ⌊-α / 2⌋ ⌊α / 2⌋
  let θ_m : ℤ → ℝ := fun m ↦ 2 * (m : ℝ) * Real.pi / α
  let ζ_m : ℤ → ℂ := fun m ↦ (Real.log lam : ℂ) + (θ_m m : ℂ) * Complex.I
  let ω_m : ℤ → ℂ := fun m ↦ Complex.exp (2 * (m : ℂ) * Real.pi * Complex.I / (α : ℂ))
  have hω_eq : ∀ m : ℤ, ω_m m = Complex.exp ((θ_m m : ℂ) * Complex.I) := by
    intro m; dsimp only [ω_m, θ_m]; congr 1; push_cast; ring
  have hexp_ζ : ∀ m : ℤ, Complex.exp (ζ_m m) = (lam : ℂ) * ω_m m := by
    intro m
    rw [hω_eq m]; dsimp only [ζ_m]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hlam0]
  have hinj_ω : Set.InjOn ω_m (M : Set ℤ) := by
    refine Finset.injOn_of_card_image_eq ?_
    change (rootsOfUnitySet α).card = M.card
    rw [card_rootsOfUnitySet hα, Int.card_Ioc]
  have hinj_ζ : Function.Injective ζ_m := by
    intro m₁ m₂ heq
    have him : θ_m m₁ = θ_m m₂ := by simpa [ζ_m] using congrArg Complex.im heq
    dsimp only [θ_m] at him
    have hmul : (m₁ : ℝ) = (m₂ : ℝ) := by
      field_simp [hα.ne'] at him
      linarith [Real.pi_ne_zero]
    exact_mod_cast hmul
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hδ₀_mem⟩ :=
    exists_pole_margin M θ_m fun m hm ↦ strict_pole_angle_of_not_nat hα hnotint hm
  let N : ℂ → ℂ := fun ζ ↦ ((1 : ℂ) + Complex.exp ζ) ^ (a : ℂ)
  have hN_diff : ∀ ζ : ℂ, -Real.pi < ζ.im → ζ.im < Real.pi → DifferentiableAt ℂ N ζ := by
    intro ζ hlo hhi
    have hslit : (1 : ℂ) + Complex.exp ζ ∈ Complex.slitPlane := by
      rw [← Complex.re_add_im ζ]; exact one_add_cexp_mem_slitPlane hlo hhi
    exact ((differentiableAt_const 1).add differentiableAt_id.cexp).cpow_const hslit
  let g₁ : ℂ → ℂ := fun ζ ↦
    N ζ / (1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ζ))
  let c : ℤ → ℂ := fun m ↦ (α : ℂ)⁻¹ * ((1 : ℂ) + (lam : ℂ) * ω_m m) ^ (a : ℂ)
  have hc_eq : ∀ m : ℤ, c m = (α : ℂ)⁻¹ * N (ζ_m m) := by
    intro m; dsimp only [c, N]; rw [hexp_ζ m]
  let F_raw : ℂ → ℂ := fun ζ ↦ g₁ ζ - ∑ m ∈ M, c m * (ζ - ζ_m m)⁻¹
  let P : Finset ℂ := M.image ζ_m
  have hmem_P_iff : ∀ ζ : ℂ, ζ ∈ P ↔ ∃ m ∈ M, ζ = ζ_m m := by
    intro ζ; rw [Finset.mem_image]; exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨m, hm, h.symm⟩,
      fun ⟨m, hm, h⟩ ↦ ⟨m, hm, h.symm⟩⟩
  have hF_raw_diff : ∀ ζ : ℂ, -Real.pi < ζ.im → ζ.im < Real.pi → ζ ∉ P →
      DifferentiableAt ℂ F_raw ζ := by
    intro ζ hlo hhi hnP
    have hden_ne : 1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ζ) ≠ 0 := by
      intro h0
      exact hnP ((hmem_P_iff ζ).mpr ((left_denom_eq_zero_iff hα hlam0 hlo hhi).mp h0))
    have hg₁_d : DifferentiableAt ℂ g₁ ζ :=
      (hN_diff ζ hlo hhi).div
        ((differentiableAt_const 1).sub
          ((differentiableAt_id.const_mul (-(α : ℂ))).cexp.const_mul _)) hden_ne
    have hsum_d : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ m ∈ M, c m * (w - ζ_m m)⁻¹) ζ := by
      refine DifferentiableAt.fun_sum fun m hm ↦ ?_
      have hne : ζ - ζ_m m ≠ 0 := sub_ne_zero.mpr fun heq ↦ hnP ((hmem_P_iff ζ).mpr ⟨m, hm, heq⟩)
      exact (((differentiableAt_id (x := ζ)).sub_const (ζ_m m)).inv hne).const_mul (c m)
    exact hg₁_d.sub hsum_d
  have hlim_P : ∀ p ∈ P, ∃ L : ℂ, Tendsto F_raw (𝓝[≠] p) (𝓝 L) := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := (hmem_P_iff p).mp hp
    have hm_ang := strict_pole_angle_of_not_nat hα hnotint hm
    have hN_m : DifferentiableAt ℂ N (ζ_m m) :=
      hN_diff (ζ_m m) (by simpa [ζ_m] using hm_ang.1) (by simpa [ζ_m] using hm_ang.2)
    obtain ⟨L₁, hL₁⟩ := tendsto_single_pole_sub hN_m hα
    have hrest_lim : Tendsto (fun ζ : ℂ ↦ ∑ m' ∈ M.erase m, c m' * (ζ - ζ_m m')⁻¹)
        (𝓝 (ζ_m m)) (𝓝 (∑ m' ∈ M.erase m, c m' * (ζ_m m - ζ_m m')⁻¹)) := by
      refine tendsto_sum_finset (M.erase m) fun m' hm' ↦ ?_
      have hne_m : m' ≠ m := (Finset.mem_erase.mp hm').1
      have hne_ζ : ζ_m m - ζ_m m' ≠ 0 := sub_ne_zero.mpr fun h ↦ hne_m (hinj_ζ h.symm)
      exact (continuousAt_const.mul
        (((continuous_sub_right (ζ_m m')).continuousAt (x := ζ_m m)).inv₀ hne_ζ)).tendsto
    refine ⟨L₁ - ∑ m' ∈ M.erase m, c m' * (ζ_m m - ζ_m m')⁻¹, ?_⟩
    have hcomb := hL₁.sub (hrest_lim.mono_left nhdsWithin_le_nhds)
    refine hcomb.congr fun ζ ↦ ?_
    dsimp only [F_raw, g₁]
    rw [← Finset.add_sum_erase _ _ hm, cexp_pole_shift hα hlam0 m ζ, hc_eq m]
    ring
  let F_reg : ℂ → ℂ := fun ζ ↦ if h : ζ ∈ P then Classical.choose (hlim_P ζ h) else F_raw ζ
  have hF_reg_eq : ∀ {ζ : ℂ}, ζ ∉ P → F_reg ζ = F_raw ζ := by
    intro ζ hnP; simp only [F_reg, hnP, ↓reduceDIte]
  have hF_reg_cont_P : ∀ p ∈ P, ContinuousAt F_reg p := by
    intro p hp
    rw [continuousAt_iff_punctured_nhds]
    have hpval : F_reg p = Classical.choose (hlim_P p hp) := by
      simp only [F_reg, hp, ↓reduceDIte]
    rw [hpval]
    have hspec := Classical.choose_spec (hlim_P p hp)
    have hcompl_mem : ((P.erase p : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 p :=
      (P.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    refine hspec.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hcompl_mem] with ζ hζ_ne hζ_er
    symm
    refine hF_reg_eq fun hζP ↦ hζ_er ?_
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hζ_ne, hζP⟩)
  have hS_open : IsOpen {ζ : ℂ | -Real.pi < ζ.im ∧ ζ.im < Real.pi} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hF_reg_diff : ∀ ζ : ℂ, -Real.pi < ζ.im → ζ.im < Real.pi → DifferentiableAt ℂ F_reg ζ := by
    have hdiff_off : ∀ ζ : ℂ, -Real.pi < ζ.im → ζ.im < Real.pi → ζ ∉ P →
        DifferentiableAt ℂ F_reg ζ := by
      intro ζ hlo hhi hnP
      have hopen_c : (P : Set ℂ)ᶜ ∈ 𝓝 ζ :=
        P.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hnP)
      refine (hF_raw_diff ζ hlo hhi hnP).congr_of_eventuallyEq ?_
      filter_upwards [hopen_c] with w hw
      exact hF_reg_eq (by simpa using hw)
    intro ζ₀ hlo hhi
    by_cases hP : ζ₀ ∈ P
    · set U : Set ℂ := {ζ : ℂ | -Real.pi < ζ.im ∧ ζ.im < Real.pi} ∩
          ((P.erase ζ₀ : Finset ℂ) : Set ℂ)ᶜ
      have hU_open : IsOpen U :=
        hS_open.inter (P.erase ζ₀).finite_toSet.isClosed.isOpen_compl
      have hζ₀_U : ζ₀ ∈ U := ⟨⟨hlo, hhi⟩, by simp⟩
      have hdiff_U : DifferentiableOn ℂ F_reg U := by
        rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
          (hU_open.mem_nhds hζ₀_U)]
        refine ⟨fun ζ hζ ↦ ?_, hF_reg_cont_P ζ₀ hP⟩
        have hnP : ζ ∉ P := fun hmem ↦ hζ.1.2 (Finset.mem_coe.mpr
          (Finset.mem_erase.mpr ⟨hζ.2, hmem⟩))
        exact (hdiff_off ζ hζ.1.1.1 hζ.1.1.2 hnP).differentiableWithinAt
      exact hdiff_U.differentiableAt (hU_open.mem_nhds hζ₀_U)
    · exact hdiff_off ζ₀ hlo hhi hP
  have hrect_g₁ : ∀ {R δ : ℝ}, -Real.log lam < R → 0 < δ → δ < δ₀ →
      (∫ u in (-R)..0, g₁ ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) -
        (∫ u in (-R)..0, g₁ ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ θ in (-Real.pi + δ)..(Real.pi - δ), g₁ ((0 : ℂ) + (θ : ℂ) * Complex.I)) -
        Complex.I * (∫ θ in (-Real.pi + δ)..(Real.pi - δ), g₁ (-(R : ℂ) + (θ : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * (∑ m ∈ M, c m) := by
    intro R δ hR hδ0 hδ_lt
    have hR_pos : 0 < R := by linarith [hlog_lam_neg]
    have hδ_pi : δ < Real.pi / 2 := lt_trans hδ_lt hδ₀_lt
    set y₁ : ℝ := -Real.pi + δ
    set y₂ : ℝ := Real.pi - δ
    have hy_le : y₁ ≤ y₂ := by dsimp [y₁, y₂]; linarith [Real.pi_pos]
    have hx_le : -R ≤ (0 : ℝ) := by linarith
    have hrect_reg :
        (∫ u in (-R)..0, F_reg ((u : ℂ) + (y₁ : ℂ) * Complex.I)) -
          (∫ u in (-R)..0, F_reg ((u : ℂ) + (y₂ : ℂ) * Complex.I)) +
          Complex.I * (∫ θ in y₁..y₂, F_reg ((0 : ℂ) + (θ : ℂ) * Complex.I)) -
          Complex.I * (∫ θ in y₁..y₂, F_reg (-(R : ℂ) + (θ : ℂ) * Complex.I)) = 0 := by
      have hraw := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F_reg
        ⟨-R, y₁⟩ ⟨0, y₂⟩ fun ζ hζ ↦ by
          rw [Complex.mem_reProdIm, uIcc_of_le hx_le, uIcc_of_le hy_le] at hζ
          exact (hF_reg_diff ζ (by dsimp [y₁] at hζ; linarith [hζ.2.1])
            (by dsimp [y₂] at hζ; linarith [hζ.2.2])).differentiableWithinAt
      simpa only [Complex.ofReal_neg, Complex.ofReal_zero, smul_eq_mul] using hraw
    have hg₁_cont_at : ∀ ζ : ℂ, -Real.pi < ζ.im → ζ.im < Real.pi → ζ ∉ P →
        ContinuousAt g₁ ζ := by
      intro ζ hlo hhi hnP
      have hden_ne : 1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ζ) ≠ 0 := fun h0 ↦
        hnP ((hmem_P_iff ζ).mpr ((left_denom_eq_zero_iff hα hlam0 hlo hhi).mp h0))
      exact (hN_diff ζ hlo hhi).continuousAt.div (by fun_prop) hden_ne
    have hsplit_seg : ∀ (γ : ℝ → ℂ) (p q : ℝ), Continuous γ →
        (∀ t ∈ uIcc p q, -Real.pi < (γ t).im ∧ (γ t).im < Real.pi ∧ γ t ∉ P) →
        (∫ t in p..q, F_reg (γ t)) =
          (∫ t in p..q, g₁ (γ t)) - ∑ m ∈ M, c m * ∫ t in p..q, (γ t - ζ_m m)⁻¹ := by
      intro γ p q hγ hcond
      have heq_reg : (∫ t in p..q, F_reg (γ t)) = ∫ t in p..q, F_raw (γ t) :=
        intervalIntegral.integral_congr fun t ht ↦ hF_reg_eq (hcond t ht).2.2
      have hint_g : IntervalIntegrable (fun t : ℝ ↦ g₁ (γ t)) volume p q := by
        refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
        have hc := hg₁_cont_at (γ t) (hcond t ht).1 (hcond t ht).2.1 (hcond t ht).2.2
        exact (ContinuousAt.comp (g := g₁) (f := γ) hc hγ.continuousAt).continuousWithinAt
      have hint_m : ∀ m ∈ M,
          IntervalIntegrable (fun t : ℝ ↦ c m * (γ t - ζ_m m)⁻¹) volume p q := by
        intro m hm
        refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
        have hne : γ t - ζ_m m ≠ 0 := sub_ne_zero.mpr fun h0 ↦
          (hcond t ht).2.2 ((hmem_P_iff (γ t)).mpr ⟨m, hm, h0⟩)
        exact (continuousAt_const.mul
          ((hγ.continuousAt.sub continuousAt_const).inv₀ hne)).continuousWithinAt
      obtain ⟨hint_sum, hsum_eq⟩ := intervalIntegrable_and_integral_sum_finset M hint_m
      rw [heq_reg]
      dsimp only [F_raw]
      rw [intervalIntegral.integral_sub hint_g hint_sum, hsum_eq]
      congr 1
      exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
    have hs_bot := hsplit_seg (fun u : ℝ ↦ (u : ℂ) + (y₁ : ℂ) * Complex.I) (-R) 0 (by fun_prop)
      fun u _ ↦ ⟨by simp; dsimp [y₁]; linarith,
        by simp; dsimp [y₁]; linarith [Real.pi_pos], fun hP ↦ by
          obtain ⟨m, hm, heq⟩ := (hmem_P_iff _).mp hP
          have him : y₁ = θ_m m := by simpa [ζ_m] using congrArg Complex.im heq
          dsimp [y₁] at him; linarith [(hδ₀_mem m hm).1]⟩
    have hs_top := hsplit_seg (fun u : ℝ ↦ (u : ℂ) + (y₂ : ℂ) * Complex.I) (-R) 0 (by fun_prop)
      fun u _ ↦ ⟨by simp; dsimp [y₂]; linarith [Real.pi_pos],
        by simp; dsimp [y₂]; linarith, fun hP ↦ by
          obtain ⟨m, hm, heq⟩ := (hmem_P_iff _).mp hP
          have him : y₂ = θ_m m := by simpa [ζ_m] using congrArg Complex.im heq
          dsimp [y₂] at him; linarith [(hδ₀_mem m hm).2]⟩
    have hs_right := hsplit_seg (fun θ : ℝ ↦ (0 : ℂ) + (θ : ℂ) * Complex.I) y₁ y₂ (by fun_prop)
      fun θ hθ ↦ by
        rw [uIcc_of_le hy_le] at hθ
        refine ⟨by simp; dsimp [y₁] at hθ; linarith [hθ.1],
          by simp; dsimp [y₂] at hθ; linarith [hθ.2], fun hP ↦ ?_⟩
        obtain ⟨m, _, heq⟩ := (hmem_P_iff _).mp hP
        have hre : (0 : ℝ) = Real.log lam := by simpa [ζ_m] using congrArg Complex.re heq
        linarith
    have hs_left := hsplit_seg (fun θ : ℝ ↦ -(R : ℂ) + (θ : ℂ) * Complex.I) y₁ y₂ (by fun_prop)
      fun θ hθ ↦ by
        rw [uIcc_of_le hy_le] at hθ
        refine ⟨by simp; dsimp [y₁] at hθ; linarith [hθ.1],
          by simp; dsimp [y₂] at hθ; linarith [hθ.2], fun hP ↦ ?_⟩
        obtain ⟨m, _, heq⟩ := (hmem_P_iff _).mp hP
        have hre : -R = Real.log lam := by simpa [ζ_m] using congrArg Complex.re heq
        linarith
    rw [hs_bot, hs_top, hs_right, hs_left] at hrect_reg
    have hpole_each : ∀ m ∈ M,
        (∫ u in (-R)..0, ((u : ℂ) + (y₁ : ℂ) * Complex.I - ζ_m m)⁻¹) -
          (∫ u in (-R)..0, ((u : ℂ) + (y₂ : ℂ) * Complex.I - ζ_m m)⁻¹) +
          Complex.I * (∫ θ in y₁..y₂, ((0 : ℂ) + (θ : ℂ) * Complex.I - ζ_m m)⁻¹) -
          Complex.I * (∫ θ in y₁..y₂, (-(R : ℂ) + (θ : ℂ) * Complex.I - ζ_m m)⁻¹) =
        2 * (Real.pi : ℂ) * Complex.I := by
      intro m hm
      have hbd := hδ₀_mem m hm
      simpa only [Complex.ofReal_neg, Complex.ofReal_zero] using
        integral_boundary_rect_inv_sub (x₁ := -R) (x₂ := 0) (by linarith) hlog_lam_neg
          (by dsimp [y₁]; linarith [hbd.1]) (by dsimp [y₂]; linarith [hbd.2])
    have hpole_sum :
        (∑ m ∈ M, c m * ∫ u in (-R)..0, ((u : ℂ) + (y₁ : ℂ) * Complex.I - ζ_m m)⁻¹) -
          (∑ m ∈ M, c m * ∫ u in (-R)..0, ((u : ℂ) + (y₂ : ℂ) * Complex.I - ζ_m m)⁻¹) +
          Complex.I * (∑ m ∈ M, c m * ∫ θ in y₁..y₂, ((0 : ℂ) + (θ : ℂ) * Complex.I - ζ_m m)⁻¹) -
          Complex.I * (∑ m ∈ M, c m * ∫ θ in y₁..y₂, (-(R : ℂ) + (θ : ℂ) * Complex.I - ζ_m m)⁻¹) =
        2 * (Real.pi : ℂ) * Complex.I * ∑ m ∈ M, c m := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      linear_combination (c m) * hpole_each m hm
    linear_combination hrect_reg + hpole_sum
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hden_id_left : ∀ u θ : ℝ,
      1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        1 - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
          Complex.exp (-(α : ℂ) * (θ : ℂ) * Complex.I) := by
    intro u θ
    rw [← Real.exp_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hden_bot_left : ∀ u : ℝ,
      1 - ((lam ^ α : ℝ) : ℂ) *
          Complex.exp (-(α : ℂ) * ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) =
        1 - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
          Complex.exp ((α : ℂ) * Real.pi * Complex.I) := by
    intro u; rw [hden_id_left]; congr 2; push_cast; ring
  have hden_top_left : ∀ u : ℝ,
      1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((u : ℂ) + (Real.pi : ℂ) * Complex.I)) =
        1 - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
          Complex.exp (-(α : ℂ) * Real.pi * Complex.I) := fun u ↦ hden_id_left u Real.pi
  set R₀ : ℝ := -Real.log lam + Real.log 2 / α
  have hR₀_gt_log : ∀ {R : ℝ}, R₀ < R → -Real.log lam < R := fun hR ↦ by
    have hdiv : 0 < Real.log 2 / α := div_pos (Real.log_pos one_lt_two) hα
    dsimp only [R₀] at hR; linarith
  have hden_left_ge : ∀ {R : ℝ}, R₀ < R → ∀ θ : ℝ,
      lam ^ α * Real.exp (α * R) - 1 ≤
        ‖1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * (-(R : ℂ) + (θ : ℂ) * Complex.I))‖ ∧
      1 < lam ^ α * Real.exp (α * R) - 1 := by
    intro R hR θ
    have hαR : -α * Real.log lam + Real.log 2 < α * R := by
      have hmul : α * R₀ < α * R := mul_lt_mul_of_pos_left hR hα
      have hR₀_eq : α * R₀ = -α * Real.log lam + Real.log 2 := by
        dsimp only [R₀]; rw [mul_add, mul_div_cancel₀ _ hα.ne']; ring
      linarith
    have hprod_gt : 2 < lam ^ α * Real.exp (α * R) := by
      rw [Real.rpow_def_of_pos hlam0, mul_comm (Real.log lam) α, ← Real.exp_add,
        ← Real.exp_log zero_lt_two]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hnorm_w : ‖((lam ^ α : ℝ) : ℂ) *
        Complex.exp (-(α : ℂ) * (-(R : ℂ) + (θ : ℂ) * Complex.I))‖ =
        lam ^ α * Real.exp (α * R) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlamα_pos, Complex.norm_exp]
      congr 2; simp
    refine ⟨?_, by linarith⟩
    rw [norm_sub_rev]
    calc lam ^ α * Real.exp (α * R) - 1
        = ‖((lam ^ α : ℝ) : ℂ) *
            Complex.exp (-(α : ℂ) * (-(R : ℂ) + (θ : ℂ) * Complex.I))‖ - ‖(1 : ℂ)‖ := by
          rw [hnorm_w, norm_one]
      _ ≤ ‖((lam ^ α : ℝ) : ℂ) *
            Complex.exp (-(α : ℂ) * (-(R : ℂ) + (θ : ℂ) * Complex.I)) - 1‖ :=
          norm_sub_norm_le _ _
  have hden_right_ge : ∀ θ : ℝ,
      1 - lam ^ α ≤
        ‖1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((0 : ℂ) + (θ : ℂ) * Complex.I))‖ := by
    intro θ
    have hnorm_w : ‖((lam ^ α : ℝ) : ℂ) *
        Complex.exp (-(α : ℂ) * ((0 : ℂ) + (θ : ℂ) * Complex.I))‖ = lam ^ α := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlamα_pos, Complex.norm_exp]
      simp
    calc 1 - lam ^ α
        = ‖(1 : ℂ)‖ - ‖((lam ^ α : ℝ) : ℂ) *
            Complex.exp (-(α : ℂ) * ((0 : ℂ) + (θ : ℂ) * Complex.I))‖ := by
          rw [norm_one, hnorm_w]
      _ ≤ ‖1 - ((lam ^ α : ℝ) : ℂ) *
            Complex.exp (-(α : ℂ) * ((0 : ℂ) + (θ : ℂ) * Complex.I))‖ :=
          norm_sub_norm_le _ _
  have hnorm_N_le : ∀ {u : ℝ}, u ≤ 0 → ∀ φ : ℝ,
      ‖N ((u : ℂ) + (φ : ℂ) * Complex.I)‖ ≤ 2 ^ a := by
    intro u hu φ
    refine norm_cpow_ofReal_le_rpow ha0 ?_
    calc ‖(1 : ℂ) + Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ = 1 + Real.exp u := by simp [Complex.norm_exp]
      _ ≤ 2 := by linarith [Real.exp_le_one_iff.mpr hu]
  have hdelta_lim : ∀ {R : ℝ}, R₀ < R →
      (∫ u in (-R)..0,
          (((1 - Real.exp u) ^ a : ℝ) : ℂ) *
            ((2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I * ((lam ^ α : ℝ) : ℂ) *
              (((Real.exp u) ^ (-α) : ℝ) : ℂ)) /
              ((‖(1 : ℂ) - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
                Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2 : ℝ) : ℂ))) +
        Complex.I * (∫ θ in (-Real.pi)..Real.pi, g₁ ((θ : ℂ) * Complex.I)) -
        Complex.I * (∫ θ in (-Real.pi)..Real.pi, g₁ (-(R : ℂ) + (θ : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * (∑ m ∈ M, c m) := by
    intro R hR
    have hR_log := hR₀_gt_log hR
    have hR_pos : 0 < R := lt_trans (neg_pos.mpr hlog_lam_neg) hR_log
    have hx_le : -R ≤ (0 : ℝ) := by linarith
    have hsin := sin_mul_pi_ne_zero_of_not_nat hα hnotint
    have hden_pi_ne : ∀ (u : ℝ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        1 - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
          Complex.exp ((sgn : ℂ) * (α : ℂ) * Real.pi * Complex.I) ≠ 0 := by
      intro u sgn hsgn h0
      rw [← Complex.ofReal_mul] at h0
      have him := congrArg Complex.im h0
      rw [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        show (sgn : ℂ) * (α : ℂ) * Real.pi * Complex.I =
          ((sgn * (α * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Complex.zero_im] at him
      have hsin_sgn : Real.sin (sgn * (α * Real.pi)) ≠ 0 := by
        rcases hsgn with rfl | rfl
        · simpa using hsin
        · rw [neg_one_mul, Real.sin_neg]; exact neg_ne_zero.mpr hsin
      exact mul_ne_zero (mul_ne_zero hlamα_pos.ne'
        (Real.rpow_pos_of_pos (Real.exp_pos u) (-α)).ne') hsin_sgn (neg_eq_zero.mp him)
    have hhor_lim : ∀ (φ : ℝ → ℝ) (θ₀ sgn : ℝ), Continuous φ → φ 0 = θ₀ →
        Complex.exp ((θ₀ : ℂ) * Complex.I) = -1 → (sgn = 1 ∨ sgn = -1) →
        (∀ u : ℝ, 1 - ((lam ^ α : ℝ) : ℂ) *
            Complex.exp (-(α : ℂ) * ((u : ℂ) + (θ₀ : ℂ) * Complex.I)) =
          1 - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
            Complex.exp ((sgn : ℂ) * (α : ℂ) * Real.pi * Complex.I)) →
        (∀ δ ∈ Ioc 0 (δ₀ / 2), -Real.pi < φ δ ∧ φ δ < Real.pi ∧ ∀ m ∈ M, φ δ ≠ θ_m m) →
        Tendsto (fun δ : ℝ ↦ ∫ u in (-R)..0, g₁ ((u : ℂ) + (φ δ : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 (∫ u in (-R)..0,
            (((1 - Real.exp u) ^ a : ℝ) : ℂ) *
              (1 - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
                Complex.exp ((sgn : ℂ) * (α : ℂ) * Real.pi * Complex.I))⁻¹)) := by
      intro φ θ₀ sgn hφ_c hφ0 hexp_θ₀ hsgn hden_θ₀ hφ_strip
      let D_φ : ℝ × ℝ → ℝ := fun p ↦
        ‖1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((p.1 : ℂ) + (φ p.2 : ℂ) * Complex.I))‖
      have hD_φ_cont : Continuous D_φ := by fun_prop
      set K_φ : Set (ℝ × ℝ) := Icc (-R) 0 ×ˢ Icc 0 (δ₀ / 2)
      have hK_φ_pos : ∀ p ∈ K_φ, 0 < D_φ p := by
        intro p hp
        rw [norm_pos_iff]
        rcases eq_or_lt_of_le hp.2.1 with h0_eq | hpos
        · rw [← h0_eq, hφ0, hden_θ₀ p.1]; exact hden_pi_ne p.1 sgn hsgn
        · intro hz
          have hst := hφ_strip p.2 ⟨hpos, hp.2.2⟩
          obtain ⟨m, hm, heq⟩ := (left_denom_eq_zero_iff hα hlam0
            (by simpa using hst.1) (by simpa using hst.2.1)).mp hz
          exact hst.2.2 m hm (by simpa [ζ_m] using congrArg Complex.im heq)
      obtain ⟨p_min, hp_mem, hp_min⟩ :=
        IsCompact.exists_isMinOn (s := K_φ) (isCompact_Icc.prod isCompact_Icc)
          ((nonempty_Icc.mpr hx_le).prod (nonempty_Icc.mpr (half_pos hδ₀_pos).le))
          hD_φ_cont.continuousOn
      have hc_pos : 0 < D_φ p_min := hK_φ_pos p_min hp_mem
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ 2 ^ a / D_φ p_min) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀_pos)] with δ hδ
        rw [uIoc_of_le hx_le]
        have hst := hφ_strip δ ⟨hδ.1, hδ.2.le⟩
        have hcont : ContinuousOn (fun u : ℝ ↦ g₁ ((u : ℂ) + (φ δ : ℂ) * Complex.I))
            (Ioc (-R) 0) := by
          intro u hu
          have hden_ne : 1 - ((lam ^ α : ℝ) : ℂ) *
              Complex.exp (-(α : ℂ) * ((u : ℂ) + (φ δ : ℂ) * Complex.I)) ≠ 0 :=
            norm_pos_iff.mp (hK_φ_pos (u, δ) ⟨⟨hu.1.le, hu.2⟩, ⟨hδ.1.le, hδ.2.le⟩⟩)
          have hg_c : ContinuousAt g₁ ((u : ℂ) + (φ δ : ℂ) * Complex.I) :=
            (hN_diff _ (by simpa using hst.1) (by simpa using hst.2.1)).continuousAt.div
              (by fun_prop) hden_ne
          exact (ContinuousAt.comp (g := g₁)
            (f := fun t : ℝ ↦ (t : ℂ) + (φ δ : ℂ) * Complex.I) hg_c
            (by fun_prop)).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀_pos)] with δ hδ
        refine ae_of_all _ fun u hu ↦ ?_
        rw [uIoc_of_le hx_le] at hu
        dsimp only [g₁]; rw [norm_div]
        have hle_min : D_φ p_min ≤ D_φ (u, δ) :=
          hp_min ⟨⟨hu.1.le, hu.2⟩, ⟨hδ.1.le, hδ.2.le⟩⟩
        exact div_le_div₀ (by positivity) (hnorm_N_le hu.2 _) hc_pos hle_min
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu0 hu
        rw [uIoc_of_le hx_le] at hu
        have hu_neg : u < 0 := lt_of_le_of_ne hu.2 hu0
        have hslit : ((1 - Real.exp u : ℝ) : ℂ) ∈ Complex.slitPlane :=
          Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr hu_neg))
        have hbase0 : (1 : ℂ) + Complex.exp ((u : ℂ) + (φ 0 : ℂ) * Complex.I) =
            ((1 - Real.exp u : ℝ) : ℂ) := by
          rw [hφ0, Complex.exp_add, ← Complex.ofReal_exp, hexp_θ₀]; push_cast; ring
        have hc_num : ContinuousAt (fun δ : ℝ ↦ N ((u : ℂ) + (φ δ : ℂ) * Complex.I)) 0 :=
          ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (a : ℂ))
            (f := fun δ : ℝ ↦ (1 : ℂ) + Complex.exp ((u : ℂ) + (φ δ : ℂ) * Complex.I))
            (continuousAt_cpow_const (hbase0 ▸ hslit)) (by fun_prop)
        have hden0_ne : 1 - ((lam ^ α : ℝ) : ℂ) *
            Complex.exp (-(α : ℂ) * ((u : ℂ) + (φ 0 : ℂ) * Complex.I)) ≠ 0 := by
          rw [hφ0, hden_θ₀ u]; exact hden_pi_ne u sgn hsgn
        have hc_tot : ContinuousAt (fun δ : ℝ ↦ g₁ ((u : ℂ) + (φ δ : ℂ) * Complex.I)) 0 :=
          hc_num.div (by fun_prop) hden0_ne
        have heval : g₁ ((u : ℂ) + (φ 0 : ℂ) * Complex.I) =
            (((1 - Real.exp u) ^ a : ℝ) : ℂ) *
              (1 - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
                Complex.exp ((sgn : ℂ) * (α : ℂ) * Real.pi * Complex.I))⁻¹ := by
          dsimp only [g₁, N]
          rw [hbase0, hφ0, hden_θ₀ u, div_eq_mul_inv,
            Complex.ofReal_cpow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hu_neg.le)) a]
        rw [← heval]; exact hc_tot.tendsto.mono_left nhdsWithin_le_nhds
    have hbot := hhor_lim (fun δ : ℝ ↦ -Real.pi + δ) (-Real.pi) 1 (by fun_prop) (by ring)
      (by rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one])
      (Or.inl rfl)
      (fun u ↦ by simpa only [Complex.ofReal_one, one_mul] using hden_bot_left u)
      (fun δ hδ ↦ ⟨by linarith [hδ.1], by linarith [hδ.2, hδ₀_lt], fun m hm heq ↦ by
        linarith [(hδ₀_mem m hm).1, hδ.2, hδ₀_pos]⟩)
    have htop := hhor_lim (fun δ : ℝ ↦ Real.pi - δ) Real.pi (-1) (by fun_prop) (by ring)
      Complex.exp_pi_mul_I (Or.inr rfl)
      (fun u ↦ by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using
        hden_top_left u)
      (fun δ hδ ↦ ⟨by linarith [hδ.2, hδ₀_lt], by linarith [hδ.1], fun m hm heq ↦ by
        linarith [(hδ₀_mem m hm).2, hδ.2, hδ₀_pos]⟩)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul] at hbot htop
    have hvert : ∀ (z₀ : ℂ) (B : ℝ), z₀.re ≤ 0 → z₀.im = 0 → 0 < B →
        (∀ θ : ℝ, B ≤ ‖1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) *
          (z₀ + (θ : ℂ) * Complex.I))‖) →
        Tendsto (fun δ : ℝ ↦
          ∫ θ in (-Real.pi + δ)..(Real.pi - δ), g₁ (z₀ + (θ : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 (∫ θ in (-Real.pi)..Real.pi, g₁ (z₀ + (θ : ℂ) * Complex.I))) := by
      intro z₀ B hz_re hz_im hB hden_B
      let g_z : ℝ → ℂ := fun θ ↦ g₁ (z₀ + (θ : ℂ) * Complex.I)
      have hz_eq : ∀ θ : ℝ, z₀ + (θ : ℂ) * Complex.I =
          (z₀.re : ℂ) + (θ : ℂ) * Complex.I := by
        intro θ; apply Complex.ext <;> simp [hz_im]
      have hcont_on : ContinuousOn g_z (Ioo (-Real.pi) Real.pi) := by
        intro θ hθ
        have hden_ne : 1 - ((lam ^ α : ℝ) : ℂ) *
            Complex.exp (-(α : ℂ) * (z₀ + (θ : ℂ) * Complex.I)) ≠ 0 := by
          intro h0; have := hden_B θ; rw [h0, norm_zero] at this; linarith
        have hg_c : ContinuousAt g₁ (z₀ + (θ : ℂ) * Complex.I) :=
          (hN_diff _ (by simpa [hz_im] using hθ.1)
            (by simpa [hz_im] using hθ.2)).continuousAt.div (by fun_prop) hden_ne
        exact (ContinuousAt.comp (g := g₁) (f := fun t : ℝ ↦ z₀ + (t : ℂ) * Complex.I)
          hg_c (by fun_prop)).continuousWithinAt
      have hint_z : IntervalIntegrable g_z volume (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi_le]
        refine (integrableOn_const (C := 2 ^ a / B) (hs := measure_Ioo_lt_top.ne)).mono'
          (hcont_on.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ _
        dsimp only [g_z, g₁]
        rw [norm_div]
        have hN_bd : ‖N (z₀ + (θ : ℂ) * Complex.I)‖ ≤ 2 ^ a := by
          rw [hz_eq θ]; exact hnorm_N_le hz_re θ
        exact div_le_div₀ (by positivity) hN_bd hB (hden_B θ)
      have hid0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hlo_t : Tendsto (fun δ : ℝ ↦ -Real.pi + δ) (𝓝[>] 0) (𝓝 (-Real.pi)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := -Real.pi)).add hid0
      have hhi_t : Tendsto (fun δ : ℝ ↦ Real.pi - δ) (𝓝[>] 0) (𝓝 Real.pi) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := Real.pi)).sub hid0
      refine tendsto_intervalIntegral_of_tendsto_endpoints hpi_le hint_z hlo_t hhi_t ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        exact ⟨by linarith [hδ.1], by linarith [hδ.2, Real.pi_pos]⟩
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        exact ⟨by linarith [hδ.2, Real.pi_pos], by linarith [hδ.1]⟩
    have hvert_right := hvert 0 (1 - lam ^ α) le_rfl Complex.zero_im
      (sub_pos.mpr hlamα_lt) hden_right_ge
    have hvert_left := hvert (-(R : ℂ)) (lam ^ α * Real.exp (α * R) - 1)
      (by simpa using hx_le) (by simp) (lt_trans zero_lt_one (hden_left_ge hR 0).2)
      fun θ ↦ (hden_left_ge hR θ).1
    have hcomb := ((hbot.sub htop).add (hvert_right.const_mul Complex.I)).sub
      (hvert_left.const_mul Complex.I)
    have hev_rect : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        (∫ u in (-R)..0, g₁ ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) -
          (∫ u in (-R)..0, g₁ ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) +
          Complex.I * (∫ θ in (-Real.pi + δ)..(Real.pi - δ), g₁ ((0 : ℂ) + (θ : ℂ) * Complex.I)) -
          Complex.I * (∫ θ in (-Real.pi + δ)..(Real.pi - δ), g₁ (-(R : ℂ) + (θ : ℂ) * Complex.I)) =
        2 * (Real.pi : ℂ) * Complex.I * (∑ m ∈ M, c m) := by
      filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ
      exact hrect_g₁ hR_log hδ.1 hδ.2
    have hlim_eq := tendsto_nhds_unique (hcomb.congr' hev_rect) tendsto_const_nhds
    have hpref_c : ContinuousOn (fun u : ℝ ↦ (((1 - Real.exp u) ^ a : ℝ) : ℂ)) (uIcc (-R) 0) :=
      Complex.continuous_ofReal.continuousOn.comp
        (ContinuousOn.rpow_const (by fun_prop : ContinuousOn (fun u : ℝ ↦ 1 - Real.exp u) _)
          fun _ _ ↦ Or.inr ha0) (mapsTo_univ _ _)
    have hrpow_c : ContinuousOn (fun u : ℝ ↦ (((Real.exp u) ^ (-α) : ℝ) : ℂ)) (uIcc (-R) 0) :=
      Complex.continuous_ofReal.continuousOn.comp
        (ContinuousOn.rpow_const (by fun_prop) fun u _ ↦ Or.inl (Real.exp_pos u).ne')
        (mapsTo_univ _ _)
    have hsub_hor :
        (∫ u in (-R)..0, (((1 - Real.exp u) ^ a : ℝ) : ℂ) *
            (1 - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
              Complex.exp ((α : ℂ) * Real.pi * Complex.I))⁻¹) -
          (∫ u in (-R)..0, (((1 - Real.exp u) ^ a : ℝ) : ℂ) *
            (1 - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
              Complex.exp (-(α : ℂ) * Real.pi * Complex.I))⁻¹) =
        ∫ u in (-R)..0, (((1 - Real.exp u) ^ a : ℝ) : ℂ) *
          ((2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I * ((lam ^ α : ℝ) : ℂ) *
            (((Real.exp u) ^ (-α) : ℝ) : ℂ)) /
            ((‖(1 : ℂ) - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
              Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2 : ℝ) : ℂ)) := by
      have hint1 := (hpref_c.mul (ContinuousOn.inv₀
        ((continuousOn_const (c := (1 : ℂ))).sub
          (((continuousOn_const (c := ((lam ^ α : ℝ) : ℂ))).mul hrpow_c).mul
            (continuousOn_const (c := Complex.exp ((α : ℂ) * Real.pi * Complex.I)))))
        fun u _ ↦ by
          intro h0; dsimp at h0
          exact hden_pi_ne u 1 (Or.inl rfl) (by simpa using h0))).intervalIntegrable (μ := volume)
      have hint2 := (hpref_c.mul (ContinuousOn.inv₀
        ((continuousOn_const (c := (1 : ℂ))).sub
          (((continuousOn_const (c := ((lam ^ α : ℝ) : ℂ))).mul hrpow_c).mul
            (continuousOn_const (c := Complex.exp (-(α : ℂ) * Real.pi * Complex.I)))))
        fun u _ ↦ by
          intro h0; dsimp at h0
          exact hden_pi_ne u (-1) (Or.inr rfl) (by simpa using h0))).intervalIntegrable
        (μ := volume)
      refine (intervalIntegral.integral_sub hint1 hint2).symm.trans
        (intervalIntegral.integral_congr fun u _ ↦ ?_)
      dsimp only [Pi.mul_apply, Pi.inv_apply, Pi.sub_apply]
      rw [← mul_sub, diff_branch_quotient_left]
    rw [hsub_hor] at hlim_eq
    simpa [zero_add] using hlim_eq
  let H₁ : ℝ → ℝ := fun t ↦ haraHinoLeftKernel α t lam k
  have hH₁_int : IntervalIntegrable (fun t : ℝ ↦ (H₁ t : ℂ)) volume 0 1 :=
    intervalIntegrable_haraHinoLeftKernel hα hnotint hlam0 hlam1.le k
  have hsub_R : ∀ {R : ℝ}, R₀ < R →
      (∫ u in (-R)..0,
          (((1 - Real.exp u) ^ a : ℝ) : ℂ) *
            ((2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I * ((lam ^ α : ℝ) : ℂ) *
              (((Real.exp u) ^ (-α) : ℝ) : ℂ)) /
              ((‖(1 : ℂ) - ((lam ^ α : ℝ) : ℂ) * (((Real.exp u) ^ (-α) : ℝ) : ℂ) *
                Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2 : ℝ) : ℂ))) =
        2 * (Real.pi : ℂ) * Complex.I *
          ((lam ^ α * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
          ∫ t in (Real.exp (-R))..1, (H₁ t : ℂ) := by
    intro R hR
    have hR_log := hR₀_gt_log hR
    have hR_pos : 0 < R := lt_trans (neg_pos.mpr hlog_lam_neg) hR_log
    have hx_le : -R ≤ (0 : ℝ) := by linarith
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := Real.exp) (f' := Real.exp) (a := -R) (b := 0) (g := H₁)
      (fun u _ ↦ Real.hasDerivAt_exp u)
      (Continuous.continuousOn Real.continuous_exp)
      ((continuousOn_haraHinoLeftKernel hα hnotint hlam0 k (s := Icc (Real.exp (-R)) 1) fun t ht ↦
        ⟨lt_of_lt_of_le (Real.exp_pos (-R)) ht.1, ht.2⟩).mono (by
          rintro _ ⟨u, hu, rfl⟩
          rw [uIcc_of_le hx_le] at hu
          exact ⟨Real.exp_le_exp.mpr hu.1, Real.exp_le_one_iff.mpr hu.2⟩))
    rw [Real.exp_zero] at hcomp
    have hcomp_c : (∫ t in (Real.exp (-R))..1, (H₁ t : ℂ)) =
        ∫ u in (-R)..0, (((H₁ ∘ Real.exp) u * Real.exp u : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hcomp]
    rw [hcomp_c, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    set t : ℝ := Real.exp u
    have ht_pos : 0 < t := Real.exp_pos u
    set z₀ : ℂ := Complex.exp (-(α : ℂ) * Real.pi * Complex.I)
    have ht_inv : t ^ α * t ^ (-α) = 1 := by
      rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
    have hnorm_scale : (t ^ α) ^ 2 * ‖(1 : ℂ) - ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ) * z₀‖ ^ 2 =
        ‖((t ^ α : ℝ) : ℂ) - ((lam ^ α : ℝ) : ℂ) * z₀‖ ^ 2 := by
      have hprod_z : ((t ^ α : ℝ) : ℂ) * ((1 : ℂ) - ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ) * z₀) =
          ((t ^ α : ℝ) : ℂ) - ((lam ^ α : ℝ) : ℂ) * z₀ := by
        have ht_inv_c : ((t ^ α : ℝ) : ℂ) * ((t ^ (-α) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ht_inv, Complex.ofReal_one]
        linear_combination -((lam ^ α : ℝ) : ℂ) * z₀ * ht_inv_c
      rw [← hprod_z, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos ht_pos α).le]
    have ht_pow : t ^ (α - 1) * t = t ^ α := by
      have := (Real.rpow_add ht_pos (α - 1) 1).symm
      rw [sub_add_cancel, Real.rpow_one] at this
      exact this
    have ht_sq_inv : t ^ (-α) = t ^ α / (t ^ α) ^ 2 := by
      have htα_ne : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht_pos α).ne'
      rw [eq_div_iff (pow_ne_zero 2 htα_ne)]
      linear_combination (t ^ α) * ht_inv
    have hden_ne_1 : ‖(1 : ℂ) - ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ) * z₀‖ ^ 2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hnorm_scale
      exact (leftDenomSq_pos hα hnotint hlam0 t).ne' hnorm_scale.symm
    have hquot_real : t ^ (-α) / ‖(1 : ℂ) - ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ) * z₀‖ ^ 2 =
        t ^ α / ‖((t ^ α : ℝ) : ℂ) - ((lam ^ α : ℝ) : ℂ) * z₀‖ ^ 2 := by
      rw [← hnorm_scale, ht_sq_inv]
      have htα_ne : (t ^ α) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.rpow_pos_of_pos ht_pos α).ne'
      field_simp [htα_ne, hden_ne_1]
    dsimp only [Function.comp_def, H₁, haraHinoLeftKernel, a]
    change (((1 - t) ^ (α * (k : ℝ)) : ℝ) : ℂ) *
        ((2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I * ((lam ^ α : ℝ) : ℂ) *
          ((t ^ (-α) : ℝ) : ℂ)) /
          ((‖(1 : ℂ) - ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ) * z₀‖ ^ 2 : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((lam ^ α * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
        (((t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
          (1 / ‖((t ^ α : ℝ) : ℂ) - ((lam ^ α : ℝ) : ℂ) * z₀‖ ^ 2) * t : ℝ) : ℂ))
    have hrhs_real : t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
          (1 / ‖((t ^ α : ℝ) : ℂ) - ((lam ^ α : ℝ) : ℂ) * z₀‖ ^ 2) * t =
        (1 - t) ^ (α * (k : ℝ)) *
          (t ^ (-α) / ‖(1 : ℂ) - ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ) * z₀‖ ^ 2) := by
      calc t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
            (1 / ‖((t ^ α : ℝ) : ℂ) - ((lam ^ α : ℝ) : ℂ) * z₀‖ ^ 2) * t
          = (1 - t) ^ (α * (k : ℝ)) *
              ((t ^ (α - 1) * t) / ‖((t ^ α : ℝ) : ℂ) - ((lam ^ α : ℝ) : ℂ) * z₀‖ ^ 2) := by ring
        _ = (1 - t) ^ (α * (k : ℝ)) *
              (t ^ (-α) / ‖(1 : ℂ) - ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ) * z₀‖ ^ 2) := by
            rw [ht_pow, hquot_real]
    rw [hrhs_real]
    simp only [Complex.ofReal_mul, Complex.ofReal_div]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi_ne]
  have hleft_edge_lim : Tendsto (fun R : ℝ ↦
      ∫ θ in (-Real.pi)..Real.pi, g₁ (-(R : ℂ) + (θ : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_R : ∀ᶠ R : ℝ in atTop,
        ‖∫ θ in (-Real.pi)..Real.pi, g₁ (-(R : ℂ) + (θ : ℂ) * Complex.I)‖ ≤
          (2 ^ a / (lam ^ α * Real.exp (α * R) - 1)) * |Real.pi - (-Real.pi)| := by
      filter_upwards [eventually_gt_atTop R₀] with R hR
      have hR_pos : 0 < R := lt_trans (neg_pos.mpr hlog_lam_neg) (hR₀_gt_log hR)
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
      dsimp only [g₁]
      rw [norm_div, ← Complex.ofReal_neg]
      have hN_bd : ‖N (((-R : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ 2 ^ a :=
        hnorm_N_le (by linarith) θ
      rw [Complex.ofReal_neg] at hN_bd ⊢
      exact div_le_div₀ (by positivity) hN_bd
        (lt_trans zero_lt_one (hden_left_ge hR θ).2) (hden_left_ge hR θ).1
    have hden_atTop : Tendsto (fun R : ℝ ↦ lam ^ α * Real.exp (α * R) - 1) atTop atTop :=
      Filter.Tendsto.atTop_add
        (Tendsto.const_mul_atTop hlamα_pos
          (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hα tendsto_id)))
        tendsto_const_nhds
    have hzero_lim : Tendsto (fun R : ℝ ↦
        (2 ^ a / (lam ^ α * Real.exp (α * R) - 1)) * |Real.pi - (-Real.pi)|) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden_atTop)).mul tendsto_const_nhds)
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_R hzero_lim
  have hhor_int_lim : Tendsto (fun R : ℝ ↦ ∫ t in (Real.exp (-R))..1, (H₁ t : ℂ))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, (H₁ t : ℂ))) := by
    refine tendsto_intervalIntegral_of_tendsto_endpoints zero_le_one hH₁_int
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact ⟨(Real.exp_pos (-R)).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hcomb_R := (((hhor_int_lim.const_mul
      (2 * (Real.pi : ℂ) * Complex.I *
        ((lam ^ α * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ))).add
      (tendsto_const_nhds
        (x := Complex.I * ∫ θ in (-Real.pi)..Real.pi, g₁ ((θ : ℂ) * Complex.I)))).sub
      (hleft_edge_lim.const_mul Complex.I))
  have hev_R : ∀ᶠ R : ℝ in atTop,
      2 * (Real.pi : ℂ) * Complex.I *
          ((lam ^ α * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
          (∫ t in (Real.exp (-R))..1, (H₁ t : ℂ)) +
        Complex.I * (∫ θ in (-Real.pi)..Real.pi, g₁ ((θ : ℂ) * Complex.I)) -
        Complex.I * (∫ θ in (-Real.pi)..Real.pi, g₁ (-(R : ℂ) + (θ : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * (∑ m ∈ M, c m) := by
    filter_upwards [eventually_gt_atTop R₀] with R hR
    rw [← hsub_R hR]
    exact hdelta_lim hR
  have hlim_R := tendsto_nhds_unique (hcomb_R.congr' hev_R) tendsto_const_nhds
  rw [mul_zero, sub_zero] at hlim_R
  have hres_sum : (∑ m ∈ M, c m) =
      (1 / (α : ℂ)) * ∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ (a : ℂ) := by
    rw [rootsOfUnitySet_def]
    change (∑ m ∈ M, c m) = (1 / (α : ℂ)) * ∑ ω ∈ M.image ω_m, ((1 : ℂ) + (lam : ℂ) * ω) ^ (a : ℂ)
    rw [Finset.sum_image hinj_ω, Finset.mul_sum, one_div]
  rw [hres_sum] at hlim_R
  have hfac : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply mul_left_cancel₀ hfac
  have hint_eq : (∫ θ in (-Real.pi)..Real.pi,
      ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ ((α * (k : ℝ) : ℝ) : ℂ) /
        (1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((θ : ℂ) * Complex.I)))) =
      ∫ θ in (-Real.pi)..Real.pi, g₁ ((θ : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [g₁, N, a]
  have hlhs_eq : (2 * (Real.pi : ℂ) * Complex.I) *
      ((1 / (2 * (Real.pi : ℂ))) * ∫ θ in (-Real.pi)..Real.pi, g₁ ((θ : ℂ) * Complex.I)) =
      Complex.I * ∫ θ in (-Real.pi)..Real.pi, g₁ ((θ : ℂ) * Complex.I) := by
    have h2pi : 2 * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi]
  rw [hint_eq, hlhs_eq]
  dsimp only [H₁, haraHinoLeftKernel, a] at hlim_R ⊢
  linear_combination hlim_R

/-! ### Non-Integer Case for $0 < \lambda < 1$ and Left-Continuous Passage $\lambda \to 1^-$ -/

private lemma haraHino_generalized_binomial_not_nat_lt_one {α lam : ℝ} (hα : 0 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (hlam0 : 0 < lam) (hlam1 : lam < 1) (k : ℕ) :
    (((α * ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ))) : ℝ) : ℂ) =
      (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)) -
        (((α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
          ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k) : ℝ) : ℂ) := by
  set a : ℝ := α * (k : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hlamα_pos : 0 < lam ^ α := Real.rpow_pos_of_pos hlam0 α
  have hlamα_lt : lam ^ α < 1 := Real.rpow_lt_one hlam0.le hlam1 hα
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let q : ℝ → ℂ := fun θ ↦ ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((θ : ℂ) * Complex.I))
  have hq_norm : ∀ θ : ℝ, ‖q θ‖ = lam ^ α := by
    intro θ
    dsimp only [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlamα_pos,
      show -(α : ℂ) * ((θ : ℂ) * Complex.I) = ((-(α * θ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hq_sub_ge : ∀ θ : ℝ, 1 - lam ^ α ≤ ‖1 - q θ‖ := by
    intro θ
    calc 1 - lam ^ α = ‖(1 : ℂ)‖ - ‖q θ‖ := by rw [norm_one, hq_norm θ]
      _ ≤ ‖1 - q θ‖ := norm_sub_norm_le _ _
  have hq_pow : ∀ (n : ℕ) (θ : ℝ),
      q θ ^ n = ((lam ^ (α * (n : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-((α * (n : ℝ) : ℝ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
    intro n θ
    dsimp only [q]
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hlam0.le,
      ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hbase_cont : ContinuousOn
      (fun θ : ℝ ↦ ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ))
      (Ioo (-Real.pi) Real.pi) := by
    intro θ hθ
    have hslit : (1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
      simpa using one_add_cexp_mem_slitPlane (u := 0) hθ.1 hθ.2
    exact (ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (a : ℂ))
      (f := fun t : ℝ ↦ (1 : ℂ) + Complex.exp ((t : ℂ) * Complex.I))
      (continuousAt_cpow_const hslit) (by fun_prop)).continuousWithinAt
  have hbase_norm : ∀ θ : ℝ,
      ‖((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ)‖ ≤ 2 ^ a := by
    intro θ
    refine norm_cpow_ofReal_le_rpow ha0 ?_
    calc ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hint_pow : ∀ n : ℕ, IntervalIntegrable
      (fun θ : ℝ ↦ ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) * q θ ^ n)
      volume (-Real.pi) Real.pi := by
    intro n
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi_le]
    refine (integrableOn_const (C := 2 ^ a * (lam ^ α) ^ n) (hs := measure_Ioo_lt_top.ne)).mono'
      ((hbase_cont.mul (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ _
    rw [norm_mul, norm_pow, hq_norm θ]
    exact mul_le_mul_of_nonneg_right (hbase_norm θ) (by positivity)
  have hint_div : ∀ n : ℕ, IntervalIntegrable
      (fun θ : ℝ ↦ ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) * q θ ^ n / (1 - q θ))
      volume (-Real.pi) Real.pi := by
    intro n
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi_le]
    have hcont : ContinuousOn
        (fun θ : ℝ ↦ ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) * q θ ^ n / (1 - q θ))
        (Ioo (-Real.pi) Real.pi) :=
      (hbase_cont.mul (Continuous.continuousOn (by fun_prop))).div
        (Continuous.continuousOn (by fun_prop)) fun θ _ h0 ↦ by
          have := hq_sub_ge θ; rw [h0, norm_zero] at this; linarith
    refine (integrableOn_const
      (C := 2 ^ a * (lam ^ α) ^ n / (1 - lam ^ α)) (hs := measure_Ioo_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ _
    rw [norm_div, norm_mul, norm_pow, hq_norm θ]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hbase_norm θ) (by positivity))
      (sub_pos.mpr hlamα_lt) (hq_sub_ge θ)
  have hterm_j : ∀ j ∈ Finset.range (k + 1),
      ((gammaChoose a (α * (j : ℝ)) * lam ^ (α * (j : ℝ)) : ℝ) : ℂ) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ θ in (-Real.pi)..Real.pi,
          ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) * q θ ^ j := by
    intro j _
    rw [Complex.ofReal_mul, ← integral_one_add_cexp_cpow_mul_cexp_gammaChoose ha0,
      mul_comm _ ((lam ^ (α * (j : ℝ)) : ℝ) : ℂ), ← mul_assoc,
      mul_comm ((lam ^ (α * (j : ℝ)) : ℝ) : ℂ), mul_assoc,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hq_pow j θ]
    ring
  have hsum_int :
      (((∑ j ∈ Finset.range (k + 1), gammaChoose a (α * (j : ℝ)) * lam ^ (α * (j : ℝ))) : ℝ) : ℂ) =
        ((1 / (2 * (Real.pi : ℂ))) * ∫ θ in (-Real.pi)..Real.pi,
          ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) / (1 - q θ)) -
        ((1 / (2 * (Real.pi : ℂ))) * ∫ θ in (-Real.pi)..Real.pi,
          ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) * q θ ^ (k + 1) / (1 - q θ)) := by
    have hsum_fn := (intervalIntegrable_and_integral_sum_finset (Finset.range (k + 1))
      fun j _ ↦ hint_pow j).2
    rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm_j, ← Finset.mul_sum, ← hsum_fn]
    have hgeom : (∫ θ in (-Real.pi)..Real.pi, ∑ j ∈ Finset.range (k + 1),
          ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) * q θ ^ j) =
        ∫ θ in (-Real.pi)..Real.pi,
          (((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) * q θ ^ 0 / (1 - q θ) -
            ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) * q θ ^ (k + 1) /
              (1 - q θ)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hq_ne1 : q θ ≠ 1 := fun h1 ↦ by
        have := hq_norm θ; rw [h1, norm_one] at this; linarith
      have hsub1 : q θ - 1 ≠ 0 := sub_ne_zero.mpr hq_ne1
      have hsub2 : 1 - q θ ≠ 0 := sub_ne_zero.mpr hq_ne1.symm
      rw [← Finset.mul_sum, geom_sum_eq hq_ne1 (k + 1), pow_zero, mul_one]
      field_simp [hsub1, hsub2]
      ring
    rw [hgeom, intervalIntegral.integral_sub (hint_div 0) (hint_div (k + 1)), mul_sub]
    simp only [pow_zero, mul_one]
  have hleft_eq := haraHino_contour_left hα hnotint hlam0 hlam1 k
  have hright_eq := haraHino_contour_right hα hnotint hlam0 hlam1 k
  have hright_match : (∫ θ in (-Real.pi)..Real.pi,
        ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) * q θ ^ (k + 1) / (1 - q θ)) =
      ∫ θ in (-Real.pi)..Real.pi,
        ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ ((α * (k : ℝ) : ℝ) : ℂ) *
          ((lam ^ (α * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-((α * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((θ : ℂ) * Complex.I)) /
          (1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((θ : ℂ) * Complex.I))) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hq_pow (k + 1) θ]; dsimp only [q, a]; ring
  rw [hright_match] at hsum_int
  dsimp only [q, a] at hsum_int
  rw [hleft_eq, hright_eq] at hsum_int
  let H₁ : ℝ → ℝ := fun t ↦ haraHinoLeftKernel α t lam k
  let H₂ : ℝ → ℝ := fun t ↦
    t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
      (lam ^ (α * (k : ℝ)) /
        ‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) - (((lam * t) ^ α : ℝ) : ℂ)‖ ^ 2)
  have hbase_k := intervalIntegrable_haraHinoKernel hα hnotint hlam0 hlam1.le k
  have hint_H₁ : IntervalIntegrable (fun t : ℝ ↦ (H₁ t : ℂ)) volume 0 1 :=
    intervalIntegrable_haraHinoLeftKernel hα hnotint hlam0 hlam1.le k
  have hint_H₂ : IntervalIntegrable (fun t : ℝ ↦ (H₂ t : ℂ)) volume 0 1 := by
    have hdiff_eq : (fun t : ℝ ↦ ((haraHinoKernel α t lam k : ℂ) - (H₁ t : ℂ))) =
        fun t : ℝ ↦ (H₂ t : ℂ) := by
      ext t; rw [← Complex.ofReal_sub, haraHinoKernel_def]
      dsimp only [H₁, haraHinoLeftKernel, H₂]; push_cast; ring
    rw [← hdiff_eq]
    exact IntervalIntegrable.sub ⟨hbase_k.1.ofReal, hbase_k.2.ofReal⟩ hint_H₁
  have hcomb_ker : (∫ t in (0 : ℝ)..1, (H₁ t : ℂ)) + (∫ t in (0 : ℝ)..1, (H₂ t : ℂ)) =
      ((∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_add hint_H₁ hint_H₂, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← Complex.ofReal_add, haraHinoKernel_def]
    dsimp only [H₁, haraHinoLeftKernel, H₂]; push_cast; ring
  change (((α * ∑ j ∈ Finset.range (k + 1),
      gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ))) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, hsum_int]
  change (α : ℂ) * ((1 / (α : ℂ)) *
        (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)) -
      ((lam ^ α * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
        (∫ t in (0 : ℝ)..1, (H₁ t : ℂ)) -
      ((lam ^ α * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
        (∫ t in (0 : ℝ)..1, (H₂ t : ℂ))) = _
  have hsub_add : ∀ x y z c : ℂ, x - c * y - c * z = x - c * (y + z) := by intros; ring
  rw [hsub_add, hcomb_ker]
  dsimp only [a]
  simp only [Complex.ofReal_mul, Complex.ofReal_div]
  field_simp [hαc]

private lemma one_add_rootOfUnity_mem_slitPlane {α : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    {ω : ℂ} (hω : ω ∈ rootsOfUnitySet α) :
    (1 : ℂ) + ω ∈ Complex.slitPlane := by
  obtain ⟨θ, hθ_lo, hθ_hi, rfl, hpow⟩ := (mem_rootsOfUnitySet_iff_exp hα).mp hω
  have hθ_lt : θ < Real.pi := by
    rcases lt_or_eq_of_le hθ_hi with hlt | rfl
    · exact hlt
    · exfalso
      have him := congrArg Complex.im hpow
      rw [show (Real.pi : ℂ) * (α : ℂ) * Complex.I = ((α * Real.pi : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
      exact sin_mul_pi_ne_zero_of_not_nat hα hnotint him
  simpa using one_add_cexp_mem_slitPlane (u := 0) hθ_lo hθ_lt

private lemma haraHino_generalized_binomial_not_nat_one {α : ℝ} (hα : 0 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (k : ℕ) :
    (((α * ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * (1 : ℝ) ^ (α * (j : ℝ))) : ℝ) : ℂ) =
      (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + ((1 : ℝ) : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)) -
        (((α * (1 : ℝ) ^ α * Real.sin (α * Real.pi) / Real.pi *
          ∫ t in (0 : ℝ)..1, haraHinoKernel α t 1 k) : ℝ) : ℂ) := by
  have hsin := sin_mul_pi_ne_zero_of_not_nat hα hnotint
  have hlhs_lim : Tendsto (fun lam : ℝ ↦
      (((α * ∑ j ∈ Finset.range (k + 1),
          gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ))) : ℝ) : ℂ))
      (𝓝[<] 1)
      (𝓝 ((((α * ∑ j ∈ Finset.range (k + 1),
          gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * (1 : ℝ) ^ (α * (j : ℝ))) : ℝ) : ℂ))) := by
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := α)).mul ?_)
    refine tendsto_sum_finset (Finset.range (k + 1)) fun j _ ↦ ?_
    exact (continuousAt_const.mul
      (ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hsum_ω_lim : Tendsto (fun lam : ℝ ↦
      ∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ))
      (𝓝[<] 1)
      (𝓝 (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + ((1 : ℝ) : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ))) := by
    refine tendsto_sum_finset (rootsOfUnitySet α) fun ω hω ↦ ?_
    have hslit : (1 : ℂ) + ((1 : ℝ) : ℂ) * ω ∈ Complex.slitPlane := by
      simpa using one_add_rootOfUnity_mem_slitPlane hα hnotint hω
    exact (ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((α * (k : ℝ) : ℝ) : ℂ))
      (f := fun lam : ℝ ↦ (1 : ℂ) + (lam : ℂ) * ω)
      (continuousAt_cpow_const hslit) (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  set C₀ : ℝ := ((1 / 2 : ℝ) ^ (2 * α) * Real.sin (α * Real.pi) ^ 2)⁻¹ +
    (Real.sin (α * Real.pi) ^ 2)⁻¹
  have hint_lim : Tendsto (fun lam : ℝ ↦ ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k)
      (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..1, haraHinoKernel α t 1 k)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ C₀ * t ^ (α - 1)) ?_ ?_
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).const_mul C₀) ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with lam hlam
      rw [uIoc_of_le zero_le_one]
      exact (intervalIntegrable_haraHinoKernel hα hnotint (by linarith [hlam.1])
        hlam.2.le k).1.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with lam hlam
      refine ae_of_all _ fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      have hlam0 : 0 < lam := by linarith [hlam.1]
      have hd1_lo : 0 < (1 / 2 : ℝ) ^ (2 * α) * Real.sin (α * Real.pi) ^ 2 := by positivity
      have hd2_lo : 0 < Real.sin (α * Real.pi) ^ 2 := by positivity
      have hid1 : t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α) =
          (t ^ α - lam ^ α * Real.cos (α * Real.pi)) ^ 2 +
            lam ^ (2 * α) * Real.sin (α * Real.pi) ^ 2 := by
        have h1 : (t ^ α) ^ 2 = t ^ (2 * α) := by
          rw [← Real.rpow_natCast, mul_comm 2 α, ← Real.rpow_mul ht.1.le]; push_cast; rfl
        have h2 : (lam ^ α) ^ 2 = lam ^ (2 * α) := by
          rw [← Real.rpow_natCast, mul_comm 2 α, ← Real.rpow_mul hlam0.le]; push_cast; rfl
        rw [← h1, ← h2]
        linear_combination -(lam ^ α) ^ 2 * Real.sin_sq_add_cos_sq (α * Real.pi)
      have hid2 : (lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1 =
          ((lam * t) ^ α - Real.cos (α * Real.pi)) ^ 2 + Real.sin (α * Real.pi) ^ 2 := by
        have h1 : ((lam * t) ^ α) ^ 2 = (lam * t) ^ (2 * α) := by
          rw [← Real.rpow_natCast, mul_comm 2 α, ← Real.rpow_mul (mul_pos hlam0 ht.1).le]
          push_cast; rfl
        rw [← h1]
        linear_combination -Real.sin_sq_add_cos_sq (α * Real.pi)
      have hlam_ge : (1 / 2 : ℝ) ^ (2 * α) ≤ lam ^ (2 * α) :=
        Real.rpow_le_rpow (by positivity) hlam.1.le (by positivity)
      have hge1 : (1 / 2 : ℝ) ^ (2 * α) * Real.sin (α * Real.pi) ^ 2 ≤
          t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α) := by
        rw [hid1]
        nlinarith [sq_nonneg (t ^ α - lam ^ α * Real.cos (α * Real.pi)),
          mul_le_mul_of_nonneg_right hlam_ge (sq_nonneg (Real.sin (α * Real.pi)))]
      have hge2 : Real.sin (α * Real.pi) ^ 2 ≤
          (lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1 := by
        rw [hid2]; linarith [sq_nonneg ((lam * t) ^ α - Real.cos (α * Real.pi))]
      have hker_nn : 0 ≤ haraHinoKernel α t lam k := by
        rw [haraHinoKernel_eq_real ht.1.le hlam0.le]
        have hp1 : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg ht.1.le _
        have hp2 : 0 ≤ (1 - t) ^ (α * (k : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
        have hp3 : 0 ≤ lam ^ (α * (k : ℝ)) := Real.rpow_nonneg hlam0.le _
        have hd1_p := lt_of_lt_of_le hd1_lo hge1
        have hd2_p := lt_of_lt_of_le hd2_lo hge2
        positivity
      rw [Real.norm_of_nonneg hker_nn, haraHinoKernel_eq_real ht.1.le hlam0.le]
      have hb_1t : (1 - t) ^ (α * (k : ℝ)) ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.mpr ht.2) (by linarith [ht.1]) (by positivity)
      have hb_lam : lam ^ (α * (k : ℝ)) ≤ 1 :=
        Real.rpow_le_one hlam0.le hlam.2.le (by positivity)
      have hb1 : 1 / (t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α)) ≤
          ((1 / 2 : ℝ) ^ (2 * α) * Real.sin (α * Real.pi) ^ 2)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hd1_lo hge1
      have hb2 : lam ^ (α * (k : ℝ)) /
            ((lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1) ≤
          (Real.sin (α * Real.pi) ^ 2)⁻¹ := by
        calc lam ^ (α * (k : ℝ)) / _
            ≤ 1 / ((lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1) :=
              div_le_div_of_nonneg_right hb_lam (lt_of_lt_of_le hd2_lo hge2).le
          _ ≤ (Real.sin (α * Real.pi) ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ hd2_lo hge2
      have hbrac_nn : 0 ≤ 1 / (t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) +
            lam ^ (2 * α)) +
          lam ^ (α * (k : ℝ)) /
            ((lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1) := by
        have hd1_p := lt_of_lt_of_le hd1_lo hge1
        have hd2_p := lt_of_lt_of_le hd2_lo hge2
        positivity
      calc t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) * _
          ≤ t ^ (α - 1) * 1 * _ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hb_1t (Real.rpow_nonneg ht.1.le _)) hbrac_nn
        _ ≤ t ^ (α - 1) * 1 * C₀ :=
            mul_le_mul_of_nonneg_left (add_le_add hb1 hb2)
              (mul_nonneg (Real.rpow_nonneg ht.1.le _) zero_le_one)
        _ = C₀ * t ^ (α - 1) := by ring
    · filter_upwards with t ht
      rw [uIoc_of_le zero_le_one] at ht
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      simp_rw [haraHinoKernel_def]
      have hd1_ne : ‖((t ^ α : ℝ) : ℂ) -
          (((1 : ℝ) ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2 ≠ 0 :=
        (leftDenomSq_pos hα hnotint zero_lt_one t).ne'
      have hd2_ne : ‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) -
          ((((1 : ℝ) * t) ^ α : ℝ) : ℂ)‖ ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 (norm_ne_zero_iff.mpr fun hz ↦ ?_)
        have him := congrArg Complex.im hz
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero,
          show -(α : ℂ) * Real.pi * Complex.I = ((-(α * Real.pi) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.zero_im] at him
        exact neg_ne_zero.mpr hsin him
      have hc_lα : ContinuousAt (fun lam : ℝ ↦ ((lam ^ α : ℝ) : ℂ)) 1 :=
        Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero))
      have hc_ltα : ContinuousAt (fun lam : ℝ ↦ (((lam * t) ^ α : ℝ) : ℂ)) 1 :=
        Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.rpow_const (continuousAt_id.mul continuousAt_const)
            (Or.inl (by linarith [ht.1])))
      have hc_lk : ContinuousAt (fun lam : ℝ ↦ lam ^ (α * (k : ℝ))) 1 :=
        ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)
      exact continuousAt_const.mul
        ((continuousAt_const.div
            (((continuousAt_const.sub (hc_lα.mul continuousAt_const)).norm).pow 2) hd1_ne).add
          (hc_lk.div
            (((continuousAt_const.sub hc_ltα).norm).pow 2) hd2_ne))
  have hpref_lim : Tendsto (fun lam : ℝ ↦ α * lam ^ α * Real.sin (α * Real.pi) / Real.pi)
      (𝓝[<] 1) (𝓝 (α * (1 : ℝ) ^ α * Real.sin (α * Real.pi) / Real.pi)) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    exact (((continuousAt_const.mul
      (ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero))).mul
      continuousAt_const).div_const _)
  have hrhs_lim : Tendsto (fun lam : ℝ ↦
      (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)) -
        (((α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
          ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k) : ℝ) : ℂ))
      (𝓝[<] 1)
      (𝓝 ((∑ ω ∈ rootsOfUnitySet α,
            ((1 : ℂ) + ((1 : ℝ) : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)) -
          (((α * (1 : ℝ) ^ α * Real.sin (α * Real.pi) / Real.pi *
            ∫ t in (0 : ℝ)..1, haraHinoKernel α t 1 k) : ℝ) : ℂ))) :=
    hsum_ω_lim.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp (hpref_lim.mul hint_lim))
  have hev_eq : ∀ᶠ lam : ℝ in 𝓝[<] 1,
      (((α * ∑ j ∈ Finset.range (k + 1),
          gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ))) : ℝ) : ℂ) =
        (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)) -
          (((α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
            ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with lam hlam
    exact haraHino_generalized_binomial_not_nat_lt_one hα hnotint hlam.1 hlam.2 k
  exact tendsto_nhds_unique (hlhs_lim.congr' hev_eq) hrhs_lim

/-! ### Main Hara--Hino Generalized Binomial Theorems -/

/-- Complex form of the Hara--Hino generalized binomial identity: for $\alpha > 0$,
$0 < \lambda \le 1$, and $k \in \mathbb{N}$,
$$\alpha \sum_{j=0}^k \binom{\alpha k}{\alpha j} \lambda^{\alpha j}
  = \sum_{\omega \in K_\alpha} (1 + \lambda \omega)^{\alpha k}
    - \frac{\alpha \lambda^\alpha \sin(\alpha\pi)}{\pi} \int_0^1 F(t, \lambda, k)\,dt.$$ -/
theorem haraHino_generalized_binomial_complex {α lam : ℝ} (hα : 0 < α) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (k : ℕ) :
    (((α * ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ))) : ℝ) : ℂ) =
      (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)) -
        (((α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
          ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k) : ℝ) : ℂ) := by
  by_cases hnat : ∃ n : ℕ, α = n
  · obtain ⟨n, rfl⟩ := hnat
    exact haraHino_generalized_binomial_nat_complex (Nat.cast_pos.mp hα) lam k
  · push Not at hnat
    rcases lt_or_eq_of_le hlam1 with hlt | rfl
    · exact haraHino_generalized_binomial_not_nat_lt_one hα hnat hlam0 hlt k
    · exact haraHino_generalized_binomial_not_nat_one hα hnat k

/-- Real form of the Hara--Hino generalized binomial identity for $\alpha > 0$,
$0 < \lambda \le 1$, and $k \in \mathbb{N}$. -/
theorem haraHino_generalized_binomial {α lam : ℝ} (hα : 0 < α) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (k : ℕ) :
    α * ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ)) =
      (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re -
        α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
          ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k := by
  simpa only [Complex.ofReal_re, Complex.sub_re] using
    congrArg Complex.re (haraHino_generalized_binomial_complex hα hlam0 hlam1 k)

/-- Explicit evaluation of $\int_0^1 F(t, \lambda, 0)\,dt$ for $\alpha > 0$, $\alpha \notin
\mathbb{N}$, and $0 < \lambda \le 1$, obtained by setting $k = 0$ in the Hara--Hino generalized
binomial identity. -/
theorem integral_haraHinoKernel_zero {α lam : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam 0 =
      Real.pi * (((rootsOfUnitySet α).card : ℝ) - α) /
        (α * lam ^ α * Real.sin (α * Real.pi)) := by
  have h0 := haraHino_generalized_binomial hα hlam0 hlam1 0
  rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at h0
  simp only [Nat.cast_zero, mul_zero, gammaChoose_zero_zero, Real.rpow_zero, mul_one,
    Complex.ofReal_zero, Complex.cpow_zero, Finset.sum_const, nsmul_eq_mul,
    Complex.natCast_re] at h0
  have hsin : Real.sin (α * Real.pi) ≠ 0 := sin_mul_pi_ne_zero_of_not_nat hα hnotint
  have hlamα : lam ^ α ≠ 0 := (Real.rpow_pos_of_pos hlam0 α).ne'
  have hden : α * lam ^ α * Real.sin (α * Real.pi) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα.ne' hlamα) hsin
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [eq_div_iff hden]
  have h0' : α * Real.pi = ((rootsOfUnitySet α).card : ℝ) * Real.pi -
      (∫ t in (0 : ℝ)..1, haraHinoKernel α t lam 0) *
        (α * lam ^ α * Real.sin (α * Real.pi)) := by
    field_simp [hpi] at h0
    linarith
  linarith

end Papers.arxiv_2111_02747
