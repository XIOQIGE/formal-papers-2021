module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Ashok Kumar,
   Bankteshwar Tiwari, "On minimal surfaces immersed in three dimensional Kropina Minkowski
   space", arXiv:2102.05834, https://arxiv.org/abs/2102.05834. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05834.RevolutionDisproof

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Classification of Minimal Surfaces of Revolution and Radial Graph Inversion

Formalizes the Beltrami first integral
`f(t) (1 - 2 f'(t)²) √(1 + f'(t)²) = C₀`
for the exact minimal-surface revolution ODE in three-dimensional Kropina Minkowski space,
classifies the `C₀ = 0` branch as the circular cones `f(t) = ±t / √2 + c`, constructs the
explicit elementary non-conical minimal family for `C₀ > 0` via the smooth parametrization
`(revParamRadius C₀ u, revParamHeight C₀ u)` on `u ∈ (-1 / √3, 1 / √3)`, derives a third
refutation of the source paper's literal classification (exhibiting genuine non-conical minimal
surfaces of revolution that do not satisfy the paper's claimed curve equation), and inverts the
parametrization to construct a smooth radial Kropina minimal graph profile `h(r)` with
`h'(r)² > 3` and `h''(r) ≠ 0`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set FinslerGeometry
open scoped Topology ContDiff

namespace Papers.arxiv_2102_05834

/-! ### 1. Private Calculus and Inversion Helpers -/

section Helpers

private lemma contDiffAt_two_differentiableAt_deriv {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) : DifferentiableAt ℝ (deriv f) t := by
  obtain ⟨u, hu, hcu⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  have ht_int : t ∈ interior u := mem_interior_iff_mem_nhds.mpr hu
  have hcu' : ContDiffOn ℝ 2 f (interior u) := hcu.mono interior_subset
  have hcd : ContDiffOn ℝ 1 (deriv f) (interior u) :=
    hcu'.deriv_of_isOpen isOpen_interior (m := 1) (by norm_cast)
  exact (hcd.differentiableOn one_ne_zero).differentiableAt (isOpen_interior.mem_nhds ht_int)

private lemma is_const_on_Ioo_of_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Set.Ioo a b, HasDerivAt g 0 t) :
    ∃ C : ℝ, ∀ t ∈ Set.Ioo a b, g t = C := by
  by_cases hne : (Set.Ioo a b).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    refine ⟨g t₀, fun t ht ↦ ?_⟩
    have hdiff : DifferentiableOn ℝ g (Set.Ioo a b) :=
      fun s hs ↦ (hg s hs).differentiableAt.differentiableWithinAt
    exact (convex_Ioo a b).is_const_of_fderivWithin_eq_zero hdiff (fun s hs ↦ by
      have hdv : HasDerivWithinAt g 0 (Set.Ioo a b) s := (hg s hs).hasDerivWithinAt
      have hfd := hdv.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hs)
      ext
      simp [hfd]) ht ht₀
  · refine ⟨0, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

private lemma param_domain_bounds {u : ℝ}
    (hu : u ∈ Set.Ioo (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3)) :
    3 * u ^ 2 < 1 ∧ 0 < 1 - 3 * u ^ 2 ∧ 0 < 1 - u ^ 2 ∧
      0 < 1 + Real.sqrt 3 * u ∧ 0 < 1 - Real.sqrt 3 * u := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : -(1 : ℝ) < Real.sqrt 3 * u := by
    have hlo : -(1 / Real.sqrt 3) < u := hu.1
    have hmul := mul_lt_mul_of_pos_left hlo hs3
    have hcancel : Real.sqrt 3 * -(1 / Real.sqrt 3) = -1 := by
      field_simp [hs3.ne']
    linarith
  have h2 : Real.sqrt 3 * u < 1 := by
    have hhi : u < 1 / Real.sqrt 3 := hu.2
    have hmul := mul_lt_mul_of_pos_left hhi hs3
    have hcancel : Real.sqrt 3 * (1 / Real.sqrt 3) = 1 := by
      field_simp [hs3.ne']
    linarith
  have h3 : 3 * u ^ 2 < 1 := by
    have hsq : (Real.sqrt 3 * u) ^ 2 < 1 ^ 2 := by nlinarith
    have hrew : (Real.sqrt 3 * u) ^ 2 = 3 * u ^ 2 := by
      rw [mul_pow, hs3sq]
    linarith
  refine ⟨h3, by linarith, by nlinarith [sq_nonneg u], by linarith, by linarith⟩

private lemma Ioo_quarter_half_subset_param_domain {u : ℝ}
    (hu : u ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) :
    u ∈ Set.Ioo (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := by
    rw [div_lt_div_iff₀ (by norm_num) hs3]
    have hsq : Real.sqrt 3 < 2 := by
      have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    linarith
  exact ⟨by linarith [hu.1, div_pos zero_lt_one hs3], lt_trans hu.2 hlt⟩

private lemma exists_smooth_local_inverse_on_Ioo {Φ : ℝ → ℝ} {u₀ c : ℝ}
    (hu₀ : u₀ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2))
    (hΦ_cd : ContDiffAt ℝ ω Φ u₀)
    (hΦ_deriv : HasDerivAt Φ c u₀) (hc : c ≠ 0) :
    ∃ (a₁ a₂ : ℝ) (ψ : ℝ → ℝ),
      a₁ < a₂ ∧ Φ u₀ ∈ Set.Ioo a₁ a₂ ∧
      ContDiffOn ℝ ∞ ψ (Set.Ioo a₁ a₂) ∧
      (∀ t ∈ Set.Ioo a₁ a₂, ψ t ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) ∧
      (∀ t ∈ Set.Ioo a₁ a₂, Φ (ψ t) = t) ∧
      (∀ t ∈ Set.Ioo a₁ a₂, ∀ d : ℝ, HasDerivAt Φ d (ψ t) → d ≠ 0 →
        HasDerivAt ψ d⁻¹ t) := by
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)
  have hΦ_fderiv : HasFDerivAt Φ (L : ℝ →L[ℝ] ℝ) u₀ := by
    convert hΦ_deriv.hasFDerivAt using 1
    ext
    simp [L]
  have hne0 : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let e : OpenPartialHomeomorph ℝ ℝ := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_fderiv hne0
  have he_symm_cd : ContDiffAt ℝ ω e.symm (Φ u₀) := hΦ_cd.to_localInverse hΦ_fderiv hne0
  obtain ⟨V, hV_nhds, hV_cd⟩ := he_symm_cd.contDiffOn (m := ∞) le_top (fun _ ↦ rfl)
  let U : Set ℝ := Set.Ioo (1 / 4 : ℝ) (1 / 2)
  let I : Set ℝ := interior V ∩ (e.target ∩ e.symm ⁻¹' U)
  have hI_open : IsOpen I :=
    isOpen_interior.inter (e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_Ioo)
  have hu₀_src : u₀ ∈ e.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ_cd hΦ_fderiv hne0
  have he_coe : ∀ u, e u = Φ u := fun u ↦
    congrFun (hΦ_cd.toOpenPartialHomeomorph_coe hΦ_fderiv hne0) u
  have hΦu₀_tgt : Φ u₀ ∈ e.target := by
    rw [← he_coe u₀]
    exact e.map_source hu₀_src
  have he_symm_u₀ : e.symm (Φ u₀) = u₀ := by
    rw [← he_coe u₀]
    exact e.left_inv hu₀_src
  have hΦu₀_I : Φ u₀ ∈ I := by
    refine ⟨mem_interior_iff_mem_nhds.mpr hV_nhds, hΦu₀_tgt, ?_⟩
    change e.symm (Φ u₀) ∈ U
    rw [he_symm_u₀]
    exact hu₀
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hI_open (Φ u₀) hΦu₀_I
  have hIoo_sub : Set.Ioo (Φ u₀ - δ) (Φ u₀ + δ) ⊆ I := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨Φ u₀ - δ, Φ u₀ + δ, e.symm, by linarith, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · exact hV_cd.mono (hIoo_sub.trans (inter_subset_left.trans interior_subset))
  · intro t ht
    exact (hIoo_sub ht).2.2
  · intro t ht
    rw [← he_coe (e.symm t)]
    exact e.right_inv (hIoo_sub ht).2.1
  · intro t ht d hd hd0
    have hcont : ContinuousAt e.symm t :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hIoo_sub ht).2.1)
    have hleft : ∀ᶠ s in 𝓝 t, Φ (e.symm s) = s := by
      filter_upwards [e.open_target.mem_nhds (hIoo_sub ht).2.1] with s hs
      rw [← he_coe (e.symm s)]
      exact e.right_inv hs
    exact HasDerivAt.of_local_left_inverse hcont hd hd0 hleft

end Helpers

/-! ### 2. Beltrami First Integral for Minimal Surfaces of Revolution -/

/-- The Beltrami first integral `f(t) (1 - 2 f'(t)²) √(1 + f'(t)²)` associated with the
minimal-surface revolution ODE in three-dimensional Kropina Minkowski space. -/
noncomputable def revBeltramiIntegral (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t * (1 - 2 * deriv f t ^ 2) * Real.sqrt (1 + deriv f t ^ 2)

/-- Unapplied definitional equality for `revBeltramiIntegral`. -/
theorem revBeltramiIntegral_def (f : ℝ → ℝ) :
    revBeltramiIntegral f =
      fun t ↦ f t * (1 - 2 * deriv f t ^ 2) * Real.sqrt (1 + deriv f t ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `revBeltramiIntegral`. -/
@[simp, grind =]
theorem revBeltramiIntegral_apply (f : ℝ → ℝ) (t : ℝ) :
    revBeltramiIntegral f t =
      f t * (1 - 2 * deriv f t ^ 2) * Real.sqrt (1 + deriv f t ^ 2) := by
  rfl

/-- Exact derivative of the Beltrami first integral along any `C²` profile `f`:
`(d/dt) [f (1 - 2 f'²) √(1 + f'²)] = -(f' / √(1 + f'²)) · revMinimalODE f t`. -/
theorem hasDerivAt_revBeltramiIntegral {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt (revBeltramiIntegral f)
      (-(deriv f t / Real.sqrt (1 + deriv f t ^ 2)) * revMinimalODE f t) t := by
  rw [revBeltramiIntegral_def, revMinimalODE_apply]
  have hdf : HasDerivAt f (deriv f t) t :=
    (hf.differentiableAt (by norm_num)).hasDerivAt
  have hddf : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    (contDiffAt_two_differentiableAt_deriv hf).hasDerivAt
  have hsq : HasDerivAt (fun s ↦ deriv f s ^ 2) (2 * deriv f t * deriv (deriv f) t) t := by
    convert hddf.fun_pow 2 using 1
    ring
  have hfac1 : HasDerivAt (fun s ↦ 1 - 2 * deriv f s ^ 2)
      (-(4 * deriv f t * deriv (deriv f) t)) t := by
    have h := (hsq.const_mul 2).const_sub 1
    convert h using 1
    ring
  have hrad_pos : 0 < 1 + deriv f t ^ 2 := by positivity
  have hrad : HasDerivAt (fun s ↦ 1 + deriv f s ^ 2) (2 * deriv f t * deriv (deriv f) t) t :=
    hsq.const_add 1
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (1 + deriv f s ^ 2))
      (2 * deriv f t * deriv (deriv f) t / (2 * Real.sqrt (1 + deriv f t ^ 2))) t :=
    hrad.sqrt hrad_pos.ne'
  have hprod : HasDerivAt
      (fun s ↦ f s * (1 - 2 * deriv f s ^ 2) * Real.sqrt (1 + deriv f s ^ 2))
      ((deriv f t * (1 - 2 * deriv f t ^ 2) +
          f t * -(4 * deriv f t * deriv (deriv f) t)) * Real.sqrt (1 + deriv f t ^ 2) +
        f t * (1 - 2 * deriv f t ^ 2) *
          (2 * deriv f t * deriv (deriv f) t / (2 * Real.sqrt (1 + deriv f t ^ 2)))) t :=
    (hdf.fun_mul hfac1).fun_mul hsqrt
  convert hprod using 1
  have hs_ne : Real.sqrt (1 + deriv f t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hs_sq : Real.sqrt (1 + deriv f t ^ 2) ^ 2 = 1 + deriv f t ^ 2 :=
    Real.sq_sqrt hrad_pos.le
  field_simp [hs_ne]
  rw [hs_sq]
  ring

/-- Any `C²` solution of the revolution minimal-surface ODE on an open interval `(a, b)` has
constant Beltrami first integral. -/
theorem revBeltramiIntegral_const_of_revMinimalODE {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hode : ∀ t ∈ Set.Ioo a b, revMinimalODE f t = 0) :
    ∃ C₀ : ℝ, ∀ t ∈ Set.Ioo a b, revBeltramiIntegral f t = C₀ := by
  refine is_const_on_Ioo_of_hasDerivAt_zero (fun t ht ↦ ?_)
  have hd := hasDerivAt_revBeltramiIntegral (hf.contDiffAt (isOpen_Ioo.mem_nhds ht))
  rw [hode t ht, mul_zero] at hd
  exact hd

/-- Any `C²` strictly positive profile generating a Shen minimal surface of revolution in
three-dimensional Kropina Minkowski space has constant Beltrami first integral on `(a₁, a₂)`. -/
theorem revBeltramiIntegral_const_of_minimal {b₀ a₁ a₂ : ℝ} (hb₀ : b₀ ≠ 0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioo a₁ a₂))
    (hfpos : ∀ t ∈ Set.Ioo a₁ a₂, 0 < f t)
    (hmin : ∀ t ∈ Set.Ioo a₁ a₂, ∀ θ : ℝ,
      IsShenMinimalImmersionAt (minkowskiKropina3 b₀) (revImmersion f)
        (WithLp.toLp 2 ![t, θ])) :
    ∃ C₀ : ℝ, ∀ t ∈ Set.Ioo a₁ a₂, revBeltramiIntegral f t = C₀ := by
  refine revBeltramiIntegral_const_of_revMinimalODE hf (fun t ht ↦ ?_)
  have hiff := isShenMinimalImmersionAt_revImmersion_iff hb₀ (f := f)
    (x := WithLp.toLp 2 ![t, 0]) (by simpa using hf.contDiffAt (isOpen_Ioo.mem_nhds ht))
    (by simpa using hfpos t ht)
  exact hiff.mp (hmin t ht 0)

/-! ### 3. Cone Branch (`C₀ = 0`) -/

/-- For a strictly positive profile value `f(t) > 0`, the Beltrami first integral vanishes if
and only if `f'(t)² = 1 / 2`. -/
theorem revBeltramiIntegral_eq_zero_iff {f : ℝ → ℝ} {t : ℝ} (hfpos : 0 < f t) :
    revBeltramiIntegral f t = 0 ↔ deriv f t ^ 2 = 1 / 2 := by
  rw [revBeltramiIntegral_apply]
  have hs : 0 < Real.sqrt (1 + deriv f t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · intro h
    have hmul : 1 - 2 * deriv f t ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · rcases mul_eq_zero.mp h1 with hf0 | hfac
        · exact absurd hf0 hfpos.ne'
        · exact hfac
      · exact absurd h2 hs.ne'
    linarith
  · intro h
    have hfac : 1 - 2 * deriv f t ^ 2 = 0 := by linarith
    simp [hfac]

/-- Complete classification of the zero-Beltrami-constant branch: every `C²` strictly positive
profile on a nonempty open interval `(a, b)` with identically vanishing Beltrami first integral
is an affine cone profile `f(t) = ±(1 / √2) t + c`. -/
theorem rev_cone_classification_of_beltrami_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hfpos : ∀ t ∈ Set.Ioo a b, 0 < f t)
    (hzero : ∀ t ∈ Set.Ioo a b, revBeltramiIntegral f t = 0) :
    ∃ sgn c : ℝ,
      (sgn = 1 / Real.sqrt 2 ∨ sgn = -(1 / Real.sqrt 2)) ∧
      ∀ t ∈ Set.Ioo a b, f t = sgn * t + c := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hderiv_sq : ∀ t ∈ Set.Ioo a b, deriv f t ^ 2 = 1 / 2 := fun t ht ↦
    (revBeltramiIntegral_eq_zero_iff (hfpos t ht)).mp (hzero t ht)
  have hderiv_pm : ∀ t ∈ Set.Ioo a b,
      deriv f t = 1 / Real.sqrt 2 ∨ deriv f t = -(1 / Real.sqrt 2) := fun t ht ↦ by
    have hsq : deriv f t ^ 2 = (1 / Real.sqrt 2) ^ 2 := by rw [hderiv_sq t ht, hs2sq]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hcont : ContinuousOn (deriv f) (Set.Ioo a b) :=
    (hf.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_cast)).continuousOn
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := by dsimp only [t₀]; exact ⟨by linarith, by linarith⟩
  let sgn : ℝ := deriv f t₀
  have hsgn_pm : sgn = 1 / Real.sqrt 2 ∨ sgn = -(1 / Real.sqrt 2) := hderiv_pm t₀ ht₀
  have hconst_deriv : ∀ t ∈ Set.Ioo a b, deriv f t = sgn := by
    intro t ht
    by_contra hne
    have hopp : deriv f t = -sgn := by
      rcases hsgn_pm with hs | hs <;> rcases hderiv_pm t ht with hdt | hdt <;> simp_all [sgn]
    have hzero_between : ∃ s ∈ Set.Ioo a b, deriv f s = 0 := by
      have hpos_val : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one hs2
      rcases le_total t₀ t with hle | hle
      · have hIcc : Set.Icc t₀ t ⊆ Set.Ioo a b :=
          fun x hx ↦ ⟨lt_of_lt_of_le ht₀.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩
        have hcont_sub : ContinuousOn (deriv f) (Set.Icc t₀ t) := hcont.mono hIcc
        rcases hsgn_pm with hs | hs
        · have h0 : (0 : ℝ) ∈ Set.Ioo (deriv f t) (deriv f t₀) := by
            change 0 ∈ Set.Ioo (deriv f t) sgn
            rw [hopp, hs]; exact ⟨by linarith, hpos_val⟩
          obtain ⟨s, hsI, hs0⟩ := intermediate_value_Ioo' hle hcont_sub h0
          exact ⟨s, hIcc (Set.Ioo_subset_Icc_self hsI), hs0⟩
        · have h0 : (0 : ℝ) ∈ Set.Ioo (deriv f t₀) (deriv f t) := by
            change 0 ∈ Set.Ioo sgn (deriv f t)
            rw [hopp, hs]; exact ⟨by linarith, by linarith⟩
          obtain ⟨s, hsI, hs0⟩ := intermediate_value_Ioo hle hcont_sub h0
          exact ⟨s, hIcc (Set.Ioo_subset_Icc_self hsI), hs0⟩
      · have hIcc : Set.Icc t t₀ ⊆ Set.Ioo a b :=
          fun x hx ↦ ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 ht₀.2⟩
        have hcont_sub : ContinuousOn (deriv f) (Set.Icc t t₀) := hcont.mono hIcc
        rcases hsgn_pm with hs | hs
        · have h0 : (0 : ℝ) ∈ Set.Ioo (deriv f t) (deriv f t₀) := by
            change 0 ∈ Set.Ioo (deriv f t) sgn
            rw [hopp, hs]; exact ⟨by linarith, hpos_val⟩
          obtain ⟨s, hsI, hs0⟩ := intermediate_value_Ioo hle hcont_sub h0
          exact ⟨s, hIcc (Set.Ioo_subset_Icc_self hsI), hs0⟩
        · have h0 : (0 : ℝ) ∈ Set.Ioo (deriv f t₀) (deriv f t) := by
            change 0 ∈ Set.Ioo sgn (deriv f t)
            rw [hopp, hs]; exact ⟨by linarith, by linarith⟩
          obtain ⟨s, hsI, hs0⟩ := intermediate_value_Ioo' hle hcont_sub h0
          exact ⟨s, hIcc (Set.Ioo_subset_Icc_self hsI), hs0⟩
    obtain ⟨s, hsI, hs0⟩ := hzero_between
    have hsq := hderiv_sq s hsI
    rw [hs0] at hsq
    norm_num at hsq
  have hg : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s ↦ f s - sgn * s) 0 t := fun t ht ↦ by
    have hdf : HasDerivAt f sgn t := by
      have hd := ((hf.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
        (by norm_num)).hasDerivAt
      rwa [hconst_deriv t ht] at hd
    have hlin : HasDerivAt (fun s ↦ sgn * s) sgn t := by
      simpa using (hasDerivAt_id t).const_mul sgn
    simpa using hdf.fun_sub hlin
  obtain ⟨c, hc⟩ := is_const_on_Ioo_of_hasDerivAt_zero hg
  exact ⟨sgn, c, hsgn_pm, fun t ht ↦ by linarith [hc t ht]⟩

/-! ### 4. Explicit Elementary Non-Cone Family (`C₀ > 0`) -/

/-- Radius coordinate `r(u) = C₀ (1 - u²) √(1 - u²) / (1 - 3 u²)` of the elementary parametric
non-conical minimal surface of revolution with Beltrami constant `C₀`. -/
noncomputable def revParamRadius (C₀ u : ℝ) : ℝ :=
  C₀ * ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2)) / (1 - 3 * u ^ 2)

/-- Unapplied definitional equality for `revParamRadius`. -/
theorem revParamRadius_def (C₀ : ℝ) :
    revParamRadius C₀ =
      fun u ↦ C₀ * ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2)) / (1 - 3 * u ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `revParamRadius`. -/
@[simp, grind =]
theorem revParamRadius_apply (C₀ u : ℝ) :
    revParamRadius C₀ u =
      C₀ * ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2)) / (1 - 3 * u ^ 2) := by
  rfl

/-- Height coordinate
`x(u) = C₀ (-u/3 + 4u / (3 (1 - 3u²)) + (1/√3) log ((1 + √3 u) / (1 - √3 u)))`
of the elementary parametric non-conical minimal surface of revolution with Beltrami constant
`C₀`. -/
noncomputable def revParamHeight (C₀ u : ℝ) : ℝ :=
  C₀ * (-u / 3 + 4 * u / (3 * (1 - 3 * u ^ 2)) +
    (1 / Real.sqrt 3) * Real.log ((1 + Real.sqrt 3 * u) / (1 - Real.sqrt 3 * u)))

/-- Unapplied definitional equality for `revParamHeight`. -/
theorem revParamHeight_def (C₀ : ℝ) :
    revParamHeight C₀ =
      fun u ↦ C₀ * (-u / 3 + 4 * u / (3 * (1 - 3 * u ^ 2)) +
        (1 / Real.sqrt 3) * Real.log ((1 + Real.sqrt 3 * u) / (1 - Real.sqrt 3 * u))) := by
  rfl

/-- Pointwise evaluation formula for `revParamHeight`. -/
@[simp, grind =]
theorem revParamHeight_apply (C₀ u : ℝ) :
    revParamHeight C₀ u =
      C₀ * (-u / 3 + 4 * u / (3 * (1 - 3 * u ^ 2)) +
        (1 / Real.sqrt 3) * Real.log ((1 + Real.sqrt 3 * u) / (1 - Real.sqrt 3 * u))) := by
  rfl

private lemma contDiffAt_revParamRadius_omega {C₀ u : ℝ}
    (hu : u ∈ Set.Ioo (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3)) :
    ContDiffAt ℝ ω (revParamRadius C₀) u := by
  obtain ⟨_, h13, h12, _, _⟩ := param_domain_bounds hu
  rw [revParamRadius_def]
  have hpoly : ContDiffAt ℝ ω (fun s : ℝ ↦ 1 - s ^ 2) u :=
    contDiffAt_const.sub (contDiffAt_id.pow 2)
  have hsqrt : ContDiffAt ℝ ω (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) u :=
    hpoly.sqrt h12.ne'
  have hden : ContDiffAt ℝ ω (fun s : ℝ ↦ 1 - 3 * s ^ 2) u :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))
  exact (contDiffAt_const.mul (hpoly.mul hsqrt)).div hden h13.ne'

private lemma contDiffAt_revParamHeight_omega {C₀ u : ℝ}
    (hu : u ∈ Set.Ioo (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3)) :
    ContDiffAt ℝ ω (revParamHeight C₀) u := by
  obtain ⟨_, h13, _, hplus, hminus⟩ := param_domain_bounds hu
  rw [revParamHeight_def]
  have ht1 : ContDiffAt ℝ ω (fun s : ℝ ↦ -s / 3) u :=
    contDiffAt_id.neg.div_const 3
  have ht2 : ContDiffAt ℝ ω (fun s : ℝ ↦ 4 * s / (3 * (1 - 3 * s ^ 2))) u := by
    have hnum : ContDiffAt ℝ ω (fun s : ℝ ↦ 4 * s) u := contDiffAt_const.mul contDiffAt_id
    have hden : ContDiffAt ℝ ω (fun s : ℝ ↦ 3 * (1 - 3 * s ^ 2)) u :=
      contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2)))
    exact hnum.div hden (by positivity)
  have harg : ContDiffAt ℝ ω
      (fun s : ℝ ↦ (1 + Real.sqrt 3 * s) / (1 - Real.sqrt 3 * s)) u := by
    have hnum : ContDiffAt ℝ ω (fun s : ℝ ↦ 1 + Real.sqrt 3 * s) u :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    have hden : ContDiffAt ℝ ω (fun s : ℝ ↦ 1 - Real.sqrt 3 * s) u :=
      contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
    exact hnum.div hden hminus.ne'
  have hlog : ContDiffAt ℝ ω
      (fun s : ℝ ↦ Real.log ((1 + Real.sqrt 3 * s) / (1 - Real.sqrt 3 * s))) u :=
    (Real.contDiffAt_log.mpr (div_pos hplus hminus).ne').fun_comp u harg
  exact contDiffAt_const.mul ((ht1.add ht2).add (contDiffAt_const.mul hlog))

/-- Smoothness (`C^∞`) of `revParamRadius C₀` on `(-1 / √3, 1 / √3)`. -/
theorem contDiffAt_revParamRadius {C₀ u : ℝ}
    (hu : u ∈ Set.Ioo (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3)) :
    ContDiffAt ℝ ∞ (revParamRadius C₀) u :=
  (contDiffAt_revParamRadius_omega hu).of_le le_top

/-- Smoothness (`C^∞`) of `revParamHeight C₀` on `(-1 / √3, 1 / √3)`. -/
theorem contDiffAt_revParamHeight {C₀ u : ℝ}
    (hu : u ∈ Set.Ioo (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3)) :
    ContDiffAt ℝ ∞ (revParamHeight C₀) u :=
  (contDiffAt_revParamHeight_omega hu).of_le le_top

/-- Exact derivative of the parametric height coordinate:
`x'(u) = 3 C₀ (1 - u⁴) / (1 - 3 u²)²`. -/
theorem hasDerivAt_revParamHeight (C₀ : ℝ) {u : ℝ}
    (hu : u ∈ Set.Ioo (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3)) :
    HasDerivAt (revParamHeight C₀) (3 * C₀ * (1 - u ^ 4) / (1 - 3 * u ^ 2) ^ 2) u := by
  obtain ⟨_, h13, _, hplus, hminus⟩ := param_domain_bounds hu
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [revParamHeight_def]
  have hd1 : HasDerivAt (fun s : ℝ ↦ -s / 3) (-(1 / 3 : ℝ)) u := by
    convert (hasDerivAt_id' u).fun_neg.div_const 3 using 1
    ring
  have hden2 : HasDerivAt (fun s : ℝ ↦ 3 * (1 - 3 * s ^ 2)) (-(18 * u)) u := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have h := ((hsq.const_mul 3).const_sub 1).const_mul 3
    convert h using 1
    ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ 4 * s / (3 * (1 - 3 * s ^ 2)))
      ((4 * (3 * (1 - 3 * u ^ 2)) - 4 * u * -(18 * u)) / (3 * (1 - 3 * u ^ 2)) ^ 2) u := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 u := by
      simpa using (hasDerivAt_id u).const_mul 4
    exact hnum.fun_div hden2 (by positivity)
  have hplus_d : HasDerivAt (fun s : ℝ ↦ 1 + Real.sqrt 3 * s) (Real.sqrt 3) u := by
    simpa using ((hasDerivAt_id u).const_mul (Real.sqrt 3)).const_add 1
  have hminus_d : HasDerivAt (fun s : ℝ ↦ 1 - Real.sqrt 3 * s) (-Real.sqrt 3) u := by
    simpa using ((hasDerivAt_id u).const_mul (Real.sqrt 3)).const_sub 1
  have hq_d : HasDerivAt (fun s : ℝ ↦ (1 + Real.sqrt 3 * s) / (1 - Real.sqrt 3 * s))
      ((Real.sqrt 3 * (1 - Real.sqrt 3 * u) - (1 + Real.sqrt 3 * u) * -Real.sqrt 3) /
        (1 - Real.sqrt 3 * u) ^ 2) u :=
    hplus_d.fun_div hminus_d hminus.ne'
  have hlog_d : HasDerivAt
      (fun s : ℝ ↦ Real.log ((1 + Real.sqrt 3 * s) / (1 - Real.sqrt 3 * s)))
      (2 * Real.sqrt 3 / (1 - 3 * u ^ 2)) u := by
    have hcomp := hq_d.log (div_pos hplus hminus).ne'
    convert hcomp using 1
    field_simp [h13.ne', hplus.ne', hminus.ne']
    have hprod : (1 + Real.sqrt 3 * u) * (1 - Real.sqrt 3 * u) = 1 - 3 * u ^ 2 := by
      nlinarith [hs3sq]
    nlinarith [hprod, hs3sq]
  have hlog_scaled : HasDerivAt
      (fun s : ℝ ↦ (1 / Real.sqrt 3) * Real.log ((1 + Real.sqrt 3 * s) / (1 - Real.sqrt 3 * s)))
      (2 / (1 - 3 * u ^ 2)) u := by
    convert hlog_d.const_mul (1 / Real.sqrt 3) using 1
    field_simp [hs3.ne', h13.ne']
  have hsum := ((hd1.fun_add hd2).fun_add hlog_scaled).const_mul C₀
  convert hsum using 1
  field_simp [h13.ne']
  ring

/-- Exact derivative of the parametric radius coordinate:
`r'(u) = 3 C₀ u (1 + u²) √(1 - u²) / (1 - 3 u²)²`. -/
theorem hasDerivAt_revParamRadius (C₀ : ℝ) {u : ℝ}
    (hu : u ∈ Set.Ioo (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3)) :
    HasDerivAt (revParamRadius C₀)
      (3 * C₀ * u * (1 + u ^ 2) * Real.sqrt (1 - u ^ 2) / (1 - 3 * u ^ 2) ^ 2) u := by
  obtain ⟨_, h13, h12, _, _⟩ := param_domain_bounds hu
  rw [revParamRadius_def]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have h1u2 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * u)) u := hsq.const_sub 1
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2))
      (-(2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u := h1u2.sqrt h12.ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ C₀ * ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)))
      (C₀ * (-(2 * u) * Real.sqrt (1 - u ^ 2) +
        (1 - u ^ 2) * (-(2 * u) / (2 * Real.sqrt (1 - u ^ 2))))) u :=
    (h1u2.fun_mul hsqrt).const_mul C₀
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - 3 * s ^ 2) (-(6 * u)) u := by
    have h := (hsq.const_mul 3).const_sub 1
    convert h using 1
    ring
  have hq := hnum.fun_div hden h13.ne'
  convert hq using 1
  have hs_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h12).ne'
  have hs_sq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h12.le
  field_simp [h13.ne', hs_ne]
  rw [hs_sq]
  ring

/-- Existence of a genuine smooth non-conical Shen minimal surface of revolution in
three-dimensional Kropina Minkowski space for every Kropina parameter `b > 0` and every
positive Beltrami constant `C₀ > 0`. -/
theorem exists_noncone_minimal_revImmersion {b C₀ : ℝ} (hb : 0 < b) (hC₀ : 0 < C₀) :
    ∃ (a₁ a₂ : ℝ) (f : ℝ → ℝ), a₁ < a₂ ∧
      ContDiffOn ℝ ∞ f (Set.Ioo a₁ a₂) ∧
      (∀ t ∈ Set.Ioo a₁ a₂, 0 < f t) ∧
      (∀ t ∈ Set.Ioo a₁ a₂, revBeltramiIntegral f t = C₀) ∧
      (∀ t ∈ Set.Ioo a₁ a₂, revMinimalODE f t = 0) ∧
      (∀ t ∈ Set.Ioo a₁ a₂, 0 < deriv (deriv f) t) ∧
      (∀ t ∈ Set.Ioo a₁ a₂, ∀ θ : ℝ,
        IsShenMinimalImmersionAt (minkowskiKropina3 b) (revImmersion f)
          (WithLp.toLp 2 ![t, θ])) ∧
      (∀ c₁ c₂ : ℝ, ¬ ∀ t ∈ Set.Ioo a₁ a₂, f t = c₁ * t + c₂) := by
  let u₀ : ℝ := 3 / 8
  have hu₀_qh : u₀ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) := by
    norm_num [u₀]
  have hu₀_dom := Ioo_quarter_half_subset_param_domain hu₀_qh
  have hx'_u₀_pos : 0 < 3 * C₀ * (1 - u₀ ^ 4) / (1 - 3 * u₀ ^ 2) ^ 2 := by
    have h14 : 0 < 1 - u₀ ^ 4 := by norm_num [u₀]
    have hden : 0 < (1 - 3 * u₀ ^ 2) ^ 2 := by norm_num [u₀]
    positivity
  obtain ⟨a₁, a₂, ψ, ha, _, hψ_cd, hψ_mem, hψ_inv, hψ_deriv⟩ :=
    exists_smooth_local_inverse_on_Ioo hu₀_qh
      (contDiffAt_revParamHeight_omega hu₀_dom)
      (hasDerivAt_revParamHeight C₀ hu₀_dom) hx'_u₀_pos.ne'
  let f : ℝ → ℝ := fun t ↦ revParamRadius C₀ (ψ t)
  have hf_cd : ContDiffOn ℝ ∞ f (Set.Ioo a₁ a₂) := by
    intro t ht
    have hdom := Ioo_quarter_half_subset_param_domain (hψ_mem t ht)
    exact ((contDiffAt_revParamRadius hdom).fun_comp t
      (hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))).contDiffWithinAt
  have hf_pos : ∀ t ∈ Set.Ioo a₁ a₂, 0 < f t := by
    intro t ht
    obtain ⟨_, h13, h12, _, _⟩ :=
      param_domain_bounds (Ioo_quarter_half_subset_param_domain (hψ_mem t ht))
    simp only [f, revParamRadius_apply]
    have hsqrt : 0 < Real.sqrt (1 - ψ t ^ 2) := Real.sqrt_pos.mpr h12
    positivity
  have hψ_hasDeriv : ∀ t ∈ Set.Ioo a₁ a₂,
      HasDerivAt ψ ((3 * C₀ * (1 - ψ t ^ 4) / (1 - 3 * ψ t ^ 2) ^ 2)⁻¹) t := by
    intro t ht
    have hmem := hψ_mem t ht
    have hdom := Ioo_quarter_half_subset_param_domain hmem
    obtain ⟨_, h13, h12, _, _⟩ := param_domain_bounds hdom
    have h14 : 0 < 1 - ψ t ^ 4 := by nlinarith [sq_nonneg (ψ t)]
    have hpos : 0 < 3 * C₀ * (1 - ψ t ^ 4) / (1 - 3 * ψ t ^ 2) ^ 2 := by positivity
    exact hψ_deriv t ht _ (hasDerivAt_revParamHeight C₀ hdom) hpos.ne'
  have hf_hasDeriv : ∀ t ∈ Set.Ioo a₁ a₂,
      HasDerivAt f (ψ t / Real.sqrt (1 - ψ t ^ 2)) t := by
    intro t ht
    have hmem := hψ_mem t ht
    have hdom := Ioo_quarter_half_subset_param_domain hmem
    obtain ⟨_, h13, h12, _, _⟩ := param_domain_bounds hdom
    have hcomp : HasDerivAt f
        ((3 * C₀ * ψ t * (1 + ψ t ^ 2) * Real.sqrt (1 - ψ t ^ 2) / (1 - 3 * ψ t ^ 2) ^ 2) *
          (3 * C₀ * (1 - ψ t ^ 4) / (1 - 3 * ψ t ^ 2) ^ 2)⁻¹) t :=
      (hasDerivAt_revParamRadius C₀ hdom).comp t (hψ_hasDeriv t ht)
    convert hcomp using 1
    have hs_ne : Real.sqrt (1 - ψ t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h12).ne'
    have hs_sq : Real.sqrt (1 - ψ t ^ 2) ^ 2 = 1 - ψ t ^ 2 := Real.sq_sqrt h12.le
    have h14_ne : (1 - ψ t ^ 4 : ℝ) ≠ 0 := by nlinarith [sq_nonneg (ψ t)]
    have h13' : 1 - ψ t ^ 2 * 3 ≠ 0 := by linarith
    field_simp [hC₀.ne', h13.ne', h13', h14_ne, hs_ne]
    rw [hs_sq]
    field_simp [h13']
    ring
  have hf_deriv : ∀ t ∈ Set.Ioo a₁ a₂, deriv f t = ψ t / Real.sqrt (1 - ψ t ^ 2) :=
    fun t ht ↦ (hf_hasDeriv t ht).deriv
  have hf_beltrami : ∀ t ∈ Set.Ioo a₁ a₂, revBeltramiIntegral f t = C₀ := by
    intro t ht
    have hdom := Ioo_quarter_half_subset_param_domain (hψ_mem t ht)
    obtain ⟨_, h13, h12, _, _⟩ := param_domain_bounds hdom
    rw [revBeltramiIntegral_apply, hf_deriv t ht]
    simp only [f, revParamRadius_apply]
    set u := ψ t
    have hs_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h12
    have hs_sq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h12.le
    have h1p2 : 1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2 = (1 / Real.sqrt (1 - u ^ 2)) ^ 2 := by
      field_simp [hs_pos.ne']
      linarith [hs_sq]
    rw [h1p2, Real.sqrt_sq (by positivity)]
    have h13' : 1 - u ^ 2 * 3 ≠ 0 := by linarith
    field_simp [h13.ne', h13', hs_pos.ne', h12.ne']
    rw [hs_sq]
    field_simp [h13']
    ring
  have hf_ode : ∀ t ∈ Set.Ioo a₁ a₂, revMinimalODE f t = 0 := by
    intro t ht
    have hfeq : revBeltramiIntegral f =ᶠ[𝓝 t] fun _ ↦ C₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hf_beltrami s hs
    have hd0 : HasDerivAt (revBeltramiIntegral f) 0 t :=
      (hasDerivAt_const t C₀).congr_of_eventuallyEq hfeq
    have hd1 : HasDerivAt (revBeltramiIntegral f)
        (-(deriv f t / Real.sqrt (1 + deriv f t ^ 2)) * revMinimalODE f t) t :=
      hasDerivAt_revBeltramiIntegral
        ((hf_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by simp))
    have heq : -(deriv f t / Real.sqrt (1 + deriv f t ^ 2)) * revMinimalODE f t = 0 :=
      hd1.unique hd0
    have hdp : 0 < deriv f t := by
      rw [hf_deriv t ht]
      have hu_pos : 0 < ψ t := by linarith [(hψ_mem t ht).1]
      obtain ⟨_, _, h12, _, _⟩ :=
        param_domain_bounds (Ioo_quarter_half_subset_param_domain (hψ_mem t ht))
      exact div_pos hu_pos (Real.sqrt_pos.mpr h12)
    have hcoeff_ne : -(deriv f t / Real.sqrt (1 + deriv f t ^ 2)) ≠ 0 := by
      have hs : 0 < Real.sqrt (1 + deriv f t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      exact neg_ne_zero.mpr (div_pos hdp hs).ne'
    exact (mul_eq_zero.mp heq).resolve_left hcoeff_ne
  have hf_d2_pos : ∀ t ∈ Set.Ioo a₁ a₂, 0 < deriv (deriv f) t := by
    intro t ht
    have hdom := Ioo_quarter_half_subset_param_domain (hψ_mem t ht)
    obtain ⟨_, h13, h12, _, _⟩ := param_domain_bounds hdom
    have hψd := hψ_hasDeriv t ht
    have h1u2_d : HasDerivAt (fun s ↦ 1 - ψ s ^ 2)
        (-(2 * ψ t * (3 * C₀ * (1 - ψ t ^ 4) / (1 - 3 * ψ t ^ 2) ^ 2)⁻¹)) t := by
      have hsq : HasDerivAt (fun s ↦ ψ s ^ 2)
          (2 * ψ t * (3 * C₀ * (1 - ψ t ^ 4) / (1 - 3 * ψ t ^ 2) ^ 2)⁻¹) t := by
        convert hψd.fun_pow 2 using 1
        ring
      exact hsq.const_sub 1
    have hsqrt_d : HasDerivAt (fun s ↦ Real.sqrt (1 - ψ s ^ 2))
        ((-(2 * ψ t * (3 * C₀ * (1 - ψ t ^ 4) / (1 - 3 * ψ t ^ 2) ^ 2)⁻¹)) /
          (2 * Real.sqrt (1 - ψ t ^ 2))) t := h1u2_d.sqrt h12.ne'
    have hs_pos : 0 < Real.sqrt (1 - ψ t ^ 2) := Real.sqrt_pos.mpr h12
    have hq_d := hψd.fun_div hsqrt_d hs_pos.ne'
    have hfeq : deriv f =ᶠ[𝓝 t] fun s ↦ ψ s / Real.sqrt (1 - ψ s ^ 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hf_deriv s hs
    have hd2 := hq_d.congr_of_eventuallyEq hfeq
    rw [hd2.deriv]
    have h14 : 0 < 1 - ψ t ^ 4 := by nlinarith [sq_nonneg (ψ t)]
    have hψ'_pos : 0 < (3 * C₀ * (1 - ψ t ^ 4) / (1 - 3 * ψ t ^ 2) ^ 2)⁻¹ := by positivity
    have hs_sq : Real.sqrt (1 - ψ t ^ 2) ^ 2 = 1 - ψ t ^ 2 := Real.sq_sqrt h12.le
    have hval : ((3 * C₀ * (1 - ψ t ^ 4) / (1 - 3 * ψ t ^ 2) ^ 2)⁻¹ *
          Real.sqrt (1 - ψ t ^ 2) -
          ψ t * (-(2 * ψ t * (3 * C₀ * (1 - ψ t ^ 4) / (1 - 3 * ψ t ^ 2) ^ 2)⁻¹) /
            (2 * Real.sqrt (1 - ψ t ^ 2)))) /
          Real.sqrt (1 - ψ t ^ 2) ^ 2 =
        (3 * C₀ * (1 - ψ t ^ 4) / (1 - 3 * ψ t ^ 2) ^ 2)⁻¹ /
          ((1 - ψ t ^ 2) * Real.sqrt (1 - ψ t ^ 2)) := by
      field_simp [hs_pos.ne', h12.ne']
      rw [hs_sq]
      ring
    rw [hval]
    positivity
  have hf_min : ∀ t ∈ Set.Ioo a₁ a₂, ∀ θ : ℝ,
      IsShenMinimalImmersionAt (minkowskiKropina3 b) (revImmersion f)
        (WithLp.toLp 2 ![t, θ]) := by
    intro t ht θ
    have hiff := isShenMinimalImmersionAt_revImmersion_iff hb.ne' (f := f)
      (x := WithLp.toLp 2 ![t, θ])
      (by simpa using (hf_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by simp))
      (by simpa using hf_pos t ht)
    exact hiff.mpr (by simpa using hf_ode t ht)
  have hf_not_aff : ∀ c₁ c₂ : ℝ, ¬ ∀ t ∈ Set.Ioo a₁ a₂, f t = c₁ * t + c₂ := by
    intro c₁ c₂ haff
    let t₀ : ℝ := (a₁ + a₂) / 2
    have ht₀ : t₀ ∈ Set.Ioo a₁ a₂ := by dsimp only [t₀]; exact ⟨by linarith, by linarith⟩
    have hdeq : deriv f =ᶠ[𝓝 t₀] fun _ ↦ c₁ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀] with s hs
      have hs_eq : f =ᶠ[𝓝 s] fun r ↦ c₁ * r + c₂ := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        exact haff r hr
      have hd : HasDerivAt (fun r ↦ c₁ * r + c₂) c₁ s := by
        simpa using ((hasDerivAt_id s).const_mul c₁).add_const c₂
      exact (hd.congr_of_eventuallyEq hs_eq).deriv
    have hd2_zero : deriv (deriv f) t₀ = 0 :=
      ((hasDerivAt_const t₀ c₁).congr_of_eventuallyEq hdeq).deriv
    linarith [hf_d2_pos t₀ ht₀]
  exact ⟨a₁, a₂, f, ha, hf_cd, hf_pos, hf_beltrami, hf_ode, hf_d2_pos, hf_min, hf_not_aff⟩

/-- **Refutation of Literal Classification (True Non-Cone Surface Excluded by Paper Curve).**
For every `b > 0`, there exist a nonempty open interval `(a₁, a₂)` and a smooth strictly positive
profile `f` whose surface of revolution is Shen minimal everywhere on `(a₁, a₂) × ℝ`, yet `f` is
neither an affine cone `c₁ * t + c₂` nor satisfies `IsClaimedPaperRevCurve f (Set.Ioo a₁ a₂) a d`
for any constants `a, d : ℝ`. -/
theorem refute_theorem_1_1_true_noncone_not_paper_curve {b : ℝ} (hb : 0 < b) :
    ∃ (a₁ a₂ : ℝ) (f : ℝ → ℝ), a₁ < a₂ ∧
      ContDiffOn ℝ ∞ f (Set.Ioo a₁ a₂) ∧
      (∀ t ∈ Set.Ioo a₁ a₂, 0 < f t) ∧
      (∀ t ∈ Set.Ioo a₁ a₂, ∀ θ : ℝ,
        IsShenMinimalImmersionAt (minkowskiKropina3 b) (revImmersion f)
          (WithLp.toLp 2 ![t, θ])) ∧
      (∀ c₁ c₂ : ℝ, ¬ ∀ t ∈ Set.Ioo a₁ a₂, f t = c₁ * t + c₂) ∧
      (∀ a d : ℝ, ¬ IsClaimedPaperRevCurve f (Set.Ioo a₁ a₂) a d) := by
  obtain ⟨a₁, a₂, f, ha, hf_cd, hf_pos, _, _, _, hf_min, hf_not_aff⟩ :=
    exists_noncone_minimal_revImmersion hb zero_lt_one
  refine ⟨a₁, a₂, f, ha, hf_cd, hf_pos, hf_min, hf_not_aff, fun a d hcurve ↦ ?_⟩
  let t₀ : ℝ := (a₁ + a₂) / 2
  have ht₀ : t₀ ∈ Set.Ioo a₁ a₂ := by dsimp only [t₀]; exact ⟨by linarith, by linarith⟩
  exact not_isShenMinimalImmersionAt_of_isClaimedPaperRevCurve hb isOpen_Ioo ht₀
    (hf_cd.of_le (by simp)) hcurve 0 (hf_min t₀ ht₀ 0)

/-! ### 5. Radial Graph Inversion (`h(r)` with `3 < h'(r)²`) -/

/-- Existence of a smooth radial Kropina minimal graph profile `h : ℝ → ℝ` on an open interval
`(r₁, r₂)` with `0 < r₁ < r₂`, strictly positive slope satisfying `3 < h'(r)²`, nonvanishing
second derivative `h''(r) ≠ 0`, and solving the radial Kropina minimal graph ODE
`3 r (h'² + 2) h'' + (h'² - 2)(h'² + 1) h' = 0`. -/
theorem exists_radial_minimal_graph_profile :
    ∃ (r₁ r₂ : ℝ) (h : ℝ → ℝ), 0 < r₁ ∧ r₁ < r₂ ∧
      ContDiffOn ℝ ∞ h (Set.Ioo r₁ r₂) ∧
      ∀ r ∈ Set.Ioo r₁ r₂,
        0 < deriv h r ∧ 3 < deriv h r ^ 2 ∧ deriv (deriv h) r ≠ 0 ∧
        3 * r * (deriv h r ^ 2 + 2) * deriv (deriv h) r +
          (deriv h r ^ 2 - 2) * (deriv h r ^ 2 + 1) * deriv h r = 0 := by
  let u₀ : ℝ := 3 / 8
  have hu₀_qh : u₀ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) := by
    norm_num [u₀]
  have hu₀_dom := Ioo_quarter_half_subset_param_domain hu₀_qh
  have hr'_u₀_pos :
      0 < 3 * (1 : ℝ) * u₀ * (1 + u₀ ^ 2) * Real.sqrt (1 - u₀ ^ 2) / (1 - 3 * u₀ ^ 2) ^ 2 := by
    have hs : 0 < Real.sqrt (1 - u₀ ^ 2) := Real.sqrt_pos.mpr (by norm_num [u₀])
    have hu₀_pos : 0 < u₀ := by norm_num [u₀]
    have hden : 0 < (1 - 3 * u₀ ^ 2) ^ 2 := by norm_num [u₀]
    positivity
  obtain ⟨r₁', r₂', ψ, _, hr₀_mem, hψ_cd, hψ_mem, hψ_inv, hψ_deriv⟩ :=
    exists_smooth_local_inverse_on_Ioo hu₀_qh
      (contDiffAt_revParamRadius_omega hu₀_dom)
      (hasDerivAt_revParamRadius 1 hu₀_dom) hr'_u₀_pos.ne'
  have hr₀_pos : 0 < revParamRadius 1 u₀ := by
    rw [revParamRadius_apply]
    obtain ⟨_, h13, h12, _, _⟩ := param_domain_bounds hu₀_dom
    have hs : 0 < Real.sqrt (1 - u₀ ^ 2) := Real.sqrt_pos.mpr h12
    positivity
  let r₁ : ℝ := max (revParamRadius 1 u₀ / 2) r₁'
  let r₂ : ℝ := r₂'
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr₁_lt_r₂ : r₁ < r₂ := max_lt (by linarith [hr₀_mem.2]) (lt_trans hr₀_mem.1 hr₀_mem.2)
  have hsub : Set.Ioo r₁ r₂ ⊆ Set.Ioo r₁' r₂' :=
    fun r hr ↦ ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, hr.2⟩
  let h : ℝ → ℝ := fun r ↦ revParamHeight 1 (ψ r)
  have hh_cd : ContDiffOn ℝ ∞ h (Set.Ioo r₁ r₂) := by
    intro r hr
    have hdom := Ioo_quarter_half_subset_param_domain (hψ_mem r (hsub hr))
    exact ((contDiffAt_revParamHeight hdom).fun_comp r
      ((hψ_cd.mono hsub).contDiffAt (isOpen_Ioo.mem_nhds hr))).contDiffWithinAt
  have hψ_hasDeriv : ∀ r ∈ Set.Ioo r₁ r₂,
      HasDerivAt ψ
        ((3 * (1 : ℝ) * ψ r * (1 + ψ r ^ 2) * Real.sqrt (1 - ψ r ^ 2) /
          (1 - 3 * ψ r ^ 2) ^ 2)⁻¹) r := by
    intro r hr
    have hmem := hψ_mem r (hsub hr)
    have hdom := Ioo_quarter_half_subset_param_domain hmem
    obtain ⟨_, h13, h12, _, _⟩ := param_domain_bounds hdom
    have hu_pos : 0 < ψ r := by linarith [hmem.1]
    have hs_pos : 0 < Real.sqrt (1 - ψ r ^ 2) := Real.sqrt_pos.mpr h12
    have hpos : 0 < 3 * (1 : ℝ) * ψ r * (1 + ψ r ^ 2) * Real.sqrt (1 - ψ r ^ 2) /
        (1 - 3 * ψ r ^ 2) ^ 2 := by positivity
    exact hψ_deriv r (hsub hr) _ (hasDerivAt_revParamRadius 1 hdom) hpos.ne'
  have hh_hasDeriv : ∀ r ∈ Set.Ioo r₁ r₂,
      HasDerivAt h (Real.sqrt (1 - ψ r ^ 2) / ψ r) r := by
    intro r hr
    have hmem := hψ_mem r (hsub hr)
    have hdom := Ioo_quarter_half_subset_param_domain hmem
    obtain ⟨_, h13, h12, _, _⟩ := param_domain_bounds hdom
    have hu_pos : 0 < ψ r := by linarith [hmem.1]
    have hs_pos : 0 < Real.sqrt (1 - ψ r ^ 2) := Real.sqrt_pos.mpr h12
    have hs_sq : Real.sqrt (1 - ψ r ^ 2) ^ 2 = 1 - ψ r ^ 2 := Real.sq_sqrt h12.le
    have hcomp : HasDerivAt h
        ((3 * (1 : ℝ) * (1 - ψ r ^ 4) / (1 - 3 * ψ r ^ 2) ^ 2) *
          (3 * (1 : ℝ) * ψ r * (1 + ψ r ^ 2) * Real.sqrt (1 - ψ r ^ 2) /
            (1 - 3 * ψ r ^ 2) ^ 2)⁻¹) r :=
      (hasDerivAt_revParamHeight 1 hdom).comp r (hψ_hasDeriv r hr)
    convert hcomp using 1
    have h1p2_ne : (1 + ψ r ^ 2 : ℝ) ≠ 0 := by positivity
    have h13' : 1 - ψ r ^ 2 * 3 ≠ 0 := by linarith
    field_simp [h13.ne', h13', hu_pos.ne', hs_pos.ne', h1p2_ne]
    rw [hs_sq]
    field_simp [h13']
    ring
  have hh_deriv : ∀ r ∈ Set.Ioo r₁ r₂, deriv h r = Real.sqrt (1 - ψ r ^ 2) / ψ r :=
    fun r hr ↦ (hh_hasDeriv r hr).deriv
  refine ⟨r₁, r₂, h, hr₁_pos, hr₁_lt_r₂, hh_cd, fun r hr ↦ ?_⟩
  have hmem := hψ_mem r (hsub hr)
  have hdom := Ioo_quarter_half_subset_param_domain hmem
  obtain ⟨_, h13, h12, _, _⟩ := param_domain_bounds hdom
  have hu_pos : 0 < ψ r := by linarith [hmem.1]
  have hs_pos : 0 < Real.sqrt (1 - ψ r ^ 2) := Real.sqrt_pos.mpr h12
  have hs_sq : Real.sqrt (1 - ψ r ^ 2) ^ 2 = 1 - ψ r ^ 2 := Real.sq_sqrt h12.le
  have hh'_pos : 0 < deriv h r := by
    rw [hh_deriv r hr]
    exact div_pos hs_pos hu_pos
  have hh'_sq_gt : 3 < deriv h r ^ 2 := by
    rw [hh_deriv r hr, div_pow, hs_sq]
    rw [lt_div_iff₀ (sq_pos_of_pos hu_pos)]
    have hlt : ψ r ^ 2 < 1 / 4 := by nlinarith [hmem.1, hmem.2]
    linarith
  have hh_d2_eq : deriv (deriv h) r =
      -((1 - 3 * ψ r ^ 2) ^ 2 / (3 * ψ r ^ 3 * (1 + ψ r ^ 2) * (1 - ψ r ^ 2))) := by
    have hψd := hψ_hasDeriv r hr
    let dψ : ℝ :=
      (3 * (1 : ℝ) * ψ r * (1 + ψ r ^ 2) * Real.sqrt (1 - ψ r ^ 2) /
        (1 - 3 * ψ r ^ 2) ^ 2)⁻¹
    have h1u2_d : HasDerivAt (fun s ↦ 1 - ψ s ^ 2) (-(2 * ψ r * dψ)) r := by
      have hsq : HasDerivAt (fun s ↦ ψ s ^ 2) (2 * ψ r * dψ) r := by
        convert hψd.fun_pow 2 using 1
        dsimp only [dψ]
        ring
      exact hsq.const_sub 1
    have hsqrt_d : HasDerivAt (fun s ↦ Real.sqrt (1 - ψ s ^ 2))
        ((-(2 * ψ r * dψ)) / (2 * Real.sqrt (1 - ψ r ^ 2))) r := h1u2_d.sqrt h12.ne'
    have hq_d := hsqrt_d.fun_div hψd hu_pos.ne'
    have hfeq : deriv h =ᶠ[𝓝 r] fun s ↦ Real.sqrt (1 - ψ s ^ 2) / ψ s := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      exact hh_deriv s hs
    rw [(hq_d.congr_of_eventuallyEq hfeq).deriv]
    have h1p2_ne : (1 + ψ r ^ 2 : ℝ) ≠ 0 := by positivity
    dsimp only [dψ]
    field_simp [hu_pos.ne', hs_pos.ne', h12.ne', h13.ne', h1p2_ne]
    rw [hs_sq]
    ring
  have hh_d2_ne : deriv (deriv h) r ≠ 0 := by
    rw [hh_d2_eq]
    have hpos : 0 < (1 - 3 * ψ r ^ 2) ^ 2 / (3 * ψ r ^ 3 * (1 + ψ r ^ 2) * (1 - ψ r ^ 2)) := by
      positivity
    exact neg_ne_zero.mpr hpos.ne'
  have hr_eq : r = ((1 - ψ r ^ 2) * Real.sqrt (1 - ψ r ^ 2)) / (1 - 3 * ψ r ^ 2) := by
    have hinv := hψ_inv r (hsub hr)
    simpa [revParamRadius_apply] using hinv.symm
  have hode : 3 * r * (deriv h r ^ 2 + 2) * deriv (deriv h) r +
      (deriv h r ^ 2 - 2) * (deriv h r ^ 2 + 1) * deriv h r = 0 := by
    rw [hh_deriv r hr, hh_d2_eq]
    set u := ψ r
    rw [hr_eq]
    have h1p2_ne : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hu_pos.ne', hs_pos.ne', h12.ne', h13.ne', h1p2_ne]
    rw [hs_sq]
    ring
  exact ⟨hh'_pos, hh'_sq_gt, hh_d2_ne, hode⟩

end Papers.arxiv_2102_05834
