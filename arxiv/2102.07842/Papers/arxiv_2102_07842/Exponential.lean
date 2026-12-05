module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Matt Hohertz, "An extension of the Geometric Modulus Principle to holomorphic and harmonic
functions", arXiv:2102.07842 (GeoMod-2021Mar.tex), https://arxiv.org/abs/2102.07842.
Original paper copyright (c) 2021 Matt Hohertz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_07842.Defs

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Exponential Bridge for Harmonic Ascent/Descent Cones and Higher Derivatives

Comparison of ascent and descent cones between `u = Re f` and `z ↦ exp (f z)`, together with the
higher-order Leibniz recurrence and leading nonvanishing derivative formulas for `z ↦ exp (f z)`
(`arXiv:2102.07842`, Section 2).

Because `‖exp w‖ = Real.exp w.re` and the real exponential is strictly increasing and injective,
strict radial increase, strict radial decrease, and local radial constancy of `u` near `z₀` agree
with the corresponding modulus properties of `z ↦ exp (f z)` whenever `u` agrees locally with
`z ↦ (f z).re`. Differentiating `(exp ∘ f)' = (exp ∘ f) · f'` `(k - 1)` times yields a binomial
recurrence for the `k`-th derivative of `exp ∘ f`, showing that `exp ∘ f` and `f` share the same
order `k` of first nonvanishing positive derivative at `z₀`, with leading derivative
`(exp ∘ f)^{(k)}(z₀) = exp (f z₀) · f^{(k)}(z₀) ≠ 0`.

## Main declarations

- **Ascent/descent cone and radial constancy equivalence (`u = Re f` vs. `exp ∘ f`)**:
  - Global real-part equivalences: `Papers.arxiv_2102_07842.isRealAscentArg_re_comp_iff`,
    `Papers.arxiv_2102_07842.isRealDescentArg_re_comp_iff`,
    `Papers.arxiv_2102_07842.realAscentCone_re_comp`,
    `Papers.arxiv_2102_07842.realDescentCone_re_comp`,
    `Papers.arxiv_2102_07842.exists_ray_re_comp_eq_iff_norm_exp_eq`.
  - Local germ equivalences:
    `Papers.arxiv_2102_07842.isRealAscentArg_iff_isModulusAscentArg_exp_of_eventuallyEq`,
    `Papers.arxiv_2102_07842.isRealDescentArg_iff_isModulusDescentArg_exp_of_eventuallyEq`,
    `Papers.arxiv_2102_07842.realAscentCone_eq_modulusAscentCone_exp_of_eventuallyEq`,
    `Papers.arxiv_2102_07842.realDescentCone_eq_modulusDescentCone_exp_of_eventuallyEq`,
    `Papers.arxiv_2102_07842.exists_ray_eq_iff_norm_exp_eq_of_eventuallyEq`.
  - Open-domain equivalences:
    `Papers.arxiv_2102_07842.isRealAscentArg_iff_isModulusAscentArg_exp`,
    `Papers.arxiv_2102_07842.isRealDescentArg_iff_isModulusDescentArg_exp`,
    `Papers.arxiv_2102_07842.realAscentCone_eq_modulusAscentCone_exp`,
    `Papers.arxiv_2102_07842.realDescentCone_eq_modulusDescentCone_exp`,
    `Papers.arxiv_2102_07842.exists_ray_eq_iff_norm_exp_eq`.
- **Higher-order derivative recurrence for `exp ∘ f`**:
  - `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp`,
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_of_eventually_differentiableAt`.
- **Vanishing below order `k`, leading `k`-th derivative, and order preservation**:
  - `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_eq_zero_of_lt`,
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_eq_mul`,
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_ne_zero`,
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_first_nonzero`,
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_first_nonzero_of_eventually_differentiableAt`.
  - `Papers.arxiv_2102_07842.exists_iteratedDeriv_exp_comp_ne_zero_iff`,
    `Papers.arxiv_2102_07842.firstNonzeroDerivOrder_exp_comp`,
    `Papers.arxiv_2102_07842.iteratedDeriv_firstNonzeroDerivOrder_exp_comp`.

## Source correspondence

- `GeoMod-2021Mar.tex` (`arXiv:2102.07842`, Section 2):
  - Lemma 3 (``, lines 129–140):
    `Papers.arxiv_2102_07842.realAscentCone_eq_modulusAscentCone_exp`,
    `Papers.arxiv_2102_07842.realDescentCone_eq_modulusDescentCone_exp`,
    `Papers.arxiv_2102_07842.isRealAscentArg_iff_isModulusAscentArg_exp`,
    `Papers.arxiv_2102_07842.isRealDescentArg_iff_isModulusDescentArg_exp`,
    `Papers.arxiv_2102_07842.realAscentCone_eq_modulusAscentCone_exp_of_eventuallyEq`,
    `Papers.arxiv_2102_07842.realDescentCone_eq_modulusDescentCone_exp_of_eventuallyEq`.
  - Lemma 4 (``, ``, lines 142–155):
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp`,
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_of_eventually_differentiableAt`.
  - Lemma 5 (``, ``, ``, lines 156–170):
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_eq_zero_of_lt`,
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_eq_mul`,
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_ne_zero`,
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_first_nonzero`,
    `Papers.arxiv_2102_07842.iteratedDeriv_exp_comp_first_nonzero_of_eventually_differentiableAt`,
    `Papers.arxiv_2102_07842.exists_iteratedDeriv_exp_comp_ne_zero_iff`,
    `Papers.arxiv_2102_07842.firstNonzeroDerivOrder_exp_comp`,
    `Papers.arxiv_2102_07842.iteratedDeriv_firstNonzeroDerivOrder_exp_comp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_07842

open Complex

/-! ### Private filter helpers -/

private lemma exists_Ioo_iff_eventually_nhdsGT {P : ℝ → Prop} :
    (∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar, P t) ↔
      ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), P t := by
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
  rfl

private lemma eventually_differentiableAt_of_differentiableOn {Ω : Set ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω) (hf : DifferentiableOn ℂ f Ω) :
    ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z :=
  (hΩ.eventually_mem hz₀).mono fun _ hz ↦ (hf _ hz).differentiableAt (hΩ.mem_nhds hz)

/-! ### 1. Ascent and descent cone equivalence between `Re f` and `exp ∘ f` -/

/-- An angle `θ` is an argument of real ascent of `z ↦ (f z).re` at `z₀` if and only if it is an
argument of modulus ascent of `z ↦ Complex.exp (f z)` at `z₀`. -/
@[simp]
theorem isRealAscentArg_re_comp_iff {f : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsRealAscentArg (fun z ↦ (f z).re) z₀ θ ↔
      IsModulusAscentArg (fun z ↦ Complex.exp (f z)) z₀ θ := by
  simp only [isRealAscentArg_iff, isModulusAscentArg_iff, Complex.norm_exp, Real.exp_lt_exp]

/-- An angle `θ` is an argument of real descent of `z ↦ (f z).re` at `z₀` if and only if it is an
argument of modulus descent of `z ↦ Complex.exp (f z)` at `z₀`. -/
@[simp]
theorem isRealDescentArg_re_comp_iff {f : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsRealDescentArg (fun z ↦ (f z).re) z₀ θ ↔
      IsModulusDescentArg (fun z ↦ Complex.exp (f z)) z₀ θ := by
  simp only [isRealDescentArg_iff, isModulusDescentArg_iff, Complex.norm_exp, Real.exp_lt_exp]

/-- The real ascent cone of `z ↦ (f z).re` at `z₀` equals the modulus ascent cone of
`z ↦ Complex.exp (f z)` at `z₀`. -/
@[simp]
theorem realAscentCone_re_comp (f : ℂ → ℂ) (z₀ : ℂ) :
    realAscentCone (fun z ↦ (f z).re) z₀ = modulusAscentCone (fun z ↦ Complex.exp (f z)) z₀ := by
  ext θ
  simp only [mem_realAscentCone_iff, mem_modulusAscentCone_iff, isRealAscentArg_re_comp_iff]

/-- The real descent cone of `z ↦ (f z).re` at `z₀` equals the modulus descent cone of
`z ↦ Complex.exp (f z)` at `z₀`. -/
@[simp]
theorem realDescentCone_re_comp (f : ℂ → ℂ) (z₀ : ℂ) :
    realDescentCone (fun z ↦ (f z).re) z₀ = modulusDescentCone (fun z ↦ Complex.exp (f z)) z₀ := by
  ext θ
  simp only [mem_realDescentCone_iff, mem_modulusDescentCone_iff, isRealDescentArg_re_comp_iff]

/-- Local radial constancy of `z ↦ (f z).re` along the ray from `z₀` in direction `θ` is
equivalent to local radial constancy of `z ↦ ‖Complex.exp (f z)‖` along the same ray. -/
theorem exists_ray_re_comp_eq_iff_norm_exp_eq {f : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    (∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        (f (z₀ + ↑t * Complex.exp (↑θ * Complex.I))).re = (f z₀).re) ↔
      (∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        ‖Complex.exp (f (z₀ + ↑t * Complex.exp (↑θ * Complex.I)))‖ =
          ‖Complex.exp (f z₀)‖) := by
  simp only [Complex.norm_exp, Real.exp_injective.eq_iff]

/-- If `u` agrees with `z ↦ (f z).re` on a neighborhood of `z₀`, then `θ` is an argument of real
ascent of `u` at `z₀` if and only if `θ` is an argument of modulus ascent of
`z ↦ Complex.exp (f z)` at `z₀`. -/
theorem isRealAscentArg_iff_isModulusAscentArg_exp_of_eventuallyEq
    {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} (huf : u =ᶠ[nhds z₀] fun z ↦ (f z).re) :
    IsRealAscentArg u z₀ θ ↔ IsModulusAscentArg (fun z ↦ Complex.exp (f z)) z₀ θ :=
  (isRealAscentArg_congr huf).trans isRealAscentArg_re_comp_iff

/-- If `u` agrees with `z ↦ (f z).re` on a neighborhood of `z₀`, then `θ` is an argument of real
descent of `u` at `z₀` if and only if `θ` is an argument of modulus descent of
`z ↦ Complex.exp (f z)` at `z₀`. -/
theorem isRealDescentArg_iff_isModulusDescentArg_exp_of_eventuallyEq
    {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} (huf : u =ᶠ[nhds z₀] fun z ↦ (f z).re) :
    IsRealDescentArg u z₀ θ ↔ IsModulusDescentArg (fun z ↦ Complex.exp (f z)) z₀ θ :=
  (isRealDescentArg_congr huf).trans isRealDescentArg_re_comp_iff

/-- If `u` agrees with `z ↦ (f z).re` on a neighborhood of `z₀`, then the real ascent cone of `u`
at `z₀` equals the modulus ascent cone of `z ↦ Complex.exp (f z)` at `z₀`. -/
theorem realAscentCone_eq_modulusAscentCone_exp_of_eventuallyEq
    {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} (huf : u =ᶠ[nhds z₀] fun z ↦ (f z).re) :
    realAscentCone u z₀ = modulusAscentCone (fun z ↦ Complex.exp (f z)) z₀ :=
  (realAscentCone_congr huf).trans (realAscentCone_re_comp f z₀)

/-- If `u` agrees with `z ↦ (f z).re` on a neighborhood of `z₀`, then the real descent cone of `u`
at `z₀` equals the modulus descent cone of `z ↦ Complex.exp (f z)` at `z₀`. -/
theorem realDescentCone_eq_modulusDescentCone_exp_of_eventuallyEq
    {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} (huf : u =ᶠ[nhds z₀] fun z ↦ (f z).re) :
    realDescentCone u z₀ = modulusDescentCone (fun z ↦ Complex.exp (f z)) z₀ :=
  (realDescentCone_congr huf).trans (realDescentCone_re_comp f z₀)

/-- If `u` agrees with `z ↦ (f z).re` on a neighborhood of `z₀`, then `u` is constant on
`(0, tStar)` along the ray from `z₀` in direction `θ` for some `tStar > 0` if and only if
`z ↦ ‖Complex.exp (f z)‖` is constant on `(0, tStar)` along the same ray for some `tStar > 0`. -/
theorem exists_ray_eq_iff_norm_exp_eq_of_eventuallyEq
    {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} (huf : u =ᶠ[nhds z₀] fun z ↦ (f z).re) :
    (∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        u (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) = u z₀) ↔
      (∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        ‖Complex.exp (f (z₀ + ↑t * Complex.exp (↑θ * Complex.I)))‖ =
          ‖Complex.exp (f z₀)‖) := by
  rw [← exists_ray_re_comp_eq_iff_norm_exp_eq, exists_Ioo_iff_eventually_nhdsGT,
    exists_Ioo_iff_eventually_nhdsGT, huf.eq_of_nhds]
  have hcont : Continuous (fun t : ℝ ↦ z₀ + ↑t * Complex.exp (↑θ * Complex.I)) := by fun_prop
  have htend : Filter.Tendsto (fun t : ℝ ↦ z₀ + ↑t * Complex.exp (↑θ * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds z₀) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact Filter.eventually_congr ((htend.eventually huf).mono fun _ ht ↦ by rw [ht])

/-- On an open set `Ω` containing `z₀` where `u` agrees with `z ↦ (f z).re`, an angle `θ` is an
argument of real ascent of `u` at `z₀` if and only if it is an argument of modulus ascent of
`z ↦ Complex.exp (f z)` at `z₀`. -/
theorem isRealAscentArg_iff_isModulusAscentArg_exp
    {Ω : Set ℂ} {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω) (huf : Set.EqOn u (fun z ↦ (f z).re) Ω) :
    IsRealAscentArg u z₀ θ ↔ IsModulusAscentArg (fun z ↦ Complex.exp (f z)) z₀ θ :=
  isRealAscentArg_iff_isModulusAscentArg_exp_of_eventuallyEq
    (huf.eventuallyEq_of_mem (hΩ.mem_nhds hz₀))

/-- On an open set `Ω` containing `z₀` where `u` agrees with `z ↦ (f z).re`, an angle `θ` is an
argument of real descent of `u` at `z₀` if and only if it is an argument of modulus descent of
`z ↦ Complex.exp (f z)` at `z₀`. -/
theorem isRealDescentArg_iff_isModulusDescentArg_exp
    {Ω : Set ℂ} {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω) (huf : Set.EqOn u (fun z ↦ (f z).re) Ω) :
    IsRealDescentArg u z₀ θ ↔ IsModulusDescentArg (fun z ↦ Complex.exp (f z)) z₀ θ :=
  isRealDescentArg_iff_isModulusDescentArg_exp_of_eventuallyEq
    (huf.eventuallyEq_of_mem (hΩ.mem_nhds hz₀))

/-- On an open set `Ω` containing `z₀` where `u` agrees with `z ↦ (f z).re`, the real ascent cone
of `u` at `z₀` equals the modulus ascent cone of `z ↦ Complex.exp (f z)` at `z₀`. -/
theorem realAscentCone_eq_modulusAscentCone_exp
    {Ω : Set ℂ} {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω) (huf : Set.EqOn u (fun z ↦ (f z).re) Ω) :
    realAscentCone u z₀ = modulusAscentCone (fun z ↦ Complex.exp (f z)) z₀ :=
  realAscentCone_eq_modulusAscentCone_exp_of_eventuallyEq
    (huf.eventuallyEq_of_mem (hΩ.mem_nhds hz₀))

/-- On an open set `Ω` containing `z₀` where `u` agrees with `z ↦ (f z).re`, the real descent cone
of `u` at `z₀` equals the modulus descent cone of `z ↦ Complex.exp (f z)` at `z₀`. -/
theorem realDescentCone_eq_modulusDescentCone_exp
    {Ω : Set ℂ} {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω) (huf : Set.EqOn u (fun z ↦ (f z).re) Ω) :
    realDescentCone u z₀ = modulusDescentCone (fun z ↦ Complex.exp (f z)) z₀ :=
  realDescentCone_eq_modulusDescentCone_exp_of_eventuallyEq
    (huf.eventuallyEq_of_mem (hΩ.mem_nhds hz₀))

/-- On an open set `Ω` containing `z₀` where `u` agrees with `z ↦ (f z).re`, local radial constancy
of `u` along the ray from `z₀` in direction `θ` is equivalent to local radial constancy of
`z ↦ ‖Complex.exp (f z)‖` along the same ray. -/
theorem exists_ray_eq_iff_norm_exp_eq
    {Ω : Set ℂ} {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω) (huf : Set.EqOn u (fun z ↦ (f z).re) Ω) :
    (∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        u (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) = u z₀) ↔
      (∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        ‖Complex.exp (f (z₀ + ↑t * Complex.exp (↑θ * Complex.I)))‖ =
          ‖Complex.exp (f z₀)‖) :=
  exists_ray_eq_iff_norm_exp_eq_of_eventuallyEq (huf.eventuallyEq_of_mem (hΩ.mem_nhds hz₀))

/-! ### 2. Higher-order derivative recurrence for `exp ∘ f` -/

/-- If `1 ≤ k` and `f : ℂ → ℂ` is `C^k` over `ℂ` at `z`, then the `k`-th iterated derivative of
`w ↦ Complex.exp (f w)` at `z` satisfies the binomial recurrence
`(exp ∘ f)^{(k)}(z) = ∑_{j = 0}^{k - 1} C(k - 1, j) f^{(k - j)}(z) (exp ∘ f)^{(j)}(z)`. -/
theorem iteratedDeriv_exp_comp {f : ℂ → ℂ} {z : ℂ} {k : ℕ}
    (hk : 1 ≤ k) (hf : ContDiffAt ℂ k f z) :
    iteratedDeriv k (fun w ↦ Complex.exp (f w)) z =
      ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℂ) * iteratedDeriv (k - j) f z *
          iteratedDeriv j (fun w ↦ Complex.exp (f w)) z := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have h_ev : deriv (fun w ↦ Complex.exp (f w)) =ᶠ[nhds z]
      fun w ↦ Complex.exp (f w) * deriv f w := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact deriv_cexp (hw.differentiableAt (by simp))
  rw [iteratedDeriv_succ', h_ev.iteratedDeriv_eq m]
  have hexp : ContDiffAt ℂ m (fun w ↦ Complex.exp (f w)) z :=
    (hf.of_le (by norm_cast; omega)).cexp
  have hdf : ContDiffAt ℂ m (deriv f) z := hf.derivWithin (m := m) (by norm_cast)
  rw [iteratedDeriv_fun_mul hexp hdf, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hsub : m + 1 - j = m - j + 1 := by omega
  rw [hsub, iteratedDeriv_succ', mul_right_comm]

/-- If `1 ≤ k` and `f : ℂ → ℂ` is complex-differentiable on a neighborhood of `z`, then the `k`-th
iterated derivative of `w ↦ Complex.exp (f w)` at `z` satisfies
`(exp ∘ f)^{(k)}(z) = ∑_{j = 0}^{k - 1} C(k - 1, j) f^{(k - j)}(z) (exp ∘ f)^{(j)}(z)`. -/
theorem iteratedDeriv_exp_comp_of_eventually_differentiableAt {f : ℂ → ℂ} {z : ℂ} {k : ℕ}
    (hk : 1 ≤ k) (hf : ∀ᶠ w in nhds z, DifferentiableAt ℂ f w) :
    iteratedDeriv k (fun w ↦ Complex.exp (f w)) z =
      ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℂ) * iteratedDeriv (k - j) f z *
          iteratedDeriv j (fun w ↦ Complex.exp (f w)) z :=
  iteratedDeriv_exp_comp hk (analyticAt_iff_eventually_differentiableAt.mpr hf).contDiffAt

/-! ### 3. Vanishing, leading derivative, and order preservation for `exp ∘ f` -/

/-- If `f : ℂ → ℂ` is complex-differentiable near `z₀` and `f^{(m)}(z₀) = 0` for all
`1 ≤ m < k`, then `(exp ∘ f)^{(ℓ)}(z₀) = 0` for every `ℓ` with `1 ≤ ℓ < k`. -/
theorem iteratedDeriv_exp_comp_eq_zero_of_lt {f : ℂ → ℂ} {z₀ : ℂ} {k ℓ : ℕ}
    (hf : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z)
    (hf_lt : ∀ m, 1 ≤ m → m < k → iteratedDeriv m f z₀ = 0)
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ < k) :
    iteratedDeriv ℓ (fun z ↦ Complex.exp (f z)) z₀ = 0 := by
  rw [iteratedDeriv_exp_comp_of_eventually_differentiableAt hℓ hf]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [hf_lt (ℓ - j) (by omega) (by omega), mul_zero, zero_mul]

/-- If `f : ℂ → ℂ` is complex-differentiable near `z₀`, `1 ≤ k`, and `f^{(ℓ)}(z₀) = 0` for all
`1 ≤ ℓ < k`, then `(exp ∘ f)^{(k)}(z₀) = Complex.exp (f z₀) * f^{(k)}(z₀)`. -/
theorem iteratedDeriv_exp_comp_eq_mul {f : ℂ → ℂ} {z₀ : ℂ} {k : ℕ}
    (hf : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z) (hk : 1 ≤ k)
    (hf_lt : ∀ ℓ, 1 ≤ ℓ → ℓ < k → iteratedDeriv ℓ f z₀ = 0) :
    iteratedDeriv k (fun z ↦ Complex.exp (f z)) z₀ =
      Complex.exp (f z₀) * iteratedDeriv k f z₀ := by
  rw [iteratedDeriv_exp_comp_of_eventually_differentiableAt hk hf]
  rw [Finset.sum_eq_single 0]
  · rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero, mul_comm]
  · intro j hj hj0
    rw [Finset.mem_range] at hj
    rw [hf_lt (k - j) (by omega) (by omega), mul_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_range.mpr hk) h0

/-- If `f : ℂ → ℂ` is complex-differentiable near `z₀`, `1 ≤ k`, `f^{(ℓ)}(z₀) = 0` for all
`1 ≤ ℓ < k`, and `f^{(k)}(z₀) ≠ 0`, then `(exp ∘ f)^{(k)}(z₀) ≠ 0`. -/
theorem iteratedDeriv_exp_comp_ne_zero {f : ℂ → ℂ} {z₀ : ℂ} {k : ℕ}
    (hf : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z) (hk : 1 ≤ k)
    (hf_lt : ∀ ℓ, 1 ≤ ℓ → ℓ < k → iteratedDeriv ℓ f z₀ = 0)
    (hfk : iteratedDeriv k f z₀ ≠ 0) :
    iteratedDeriv k (fun z ↦ Complex.exp (f z)) z₀ ≠ 0 := by
  rw [iteratedDeriv_exp_comp_eq_mul hf hk hf_lt]
  exact mul_ne_zero (Complex.exp_ne_zero (f z₀)) hfk

/-- If `f : ℂ → ℂ` is complex-differentiable near `z₀` with `1 ≤ k`, `f^{(k)}(z₀) ≠ 0`, and
`f^{(ℓ)}(z₀) = 0` for all `1 ≤ ℓ < k`, then `g := exp ∘ f` satisfies
`g^{(k)}(z₀) = g(z₀) · f^{(k)}(z₀) ≠ 0` and `g^{(ℓ)}(z₀) = 0` for all `1 ≤ ℓ < k`. -/
theorem iteratedDeriv_exp_comp_first_nonzero_of_eventually_differentiableAt
    {f : ℂ → ℂ} {z₀ : ℂ} {k : ℕ}
    (hf : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z) (hk : 1 ≤ k)
    (hfk : iteratedDeriv k f z₀ ≠ 0)
    (hf_lt : ∀ ℓ, 1 ≤ ℓ → ℓ < k → iteratedDeriv ℓ f z₀ = 0) :
    iteratedDeriv k (fun z ↦ Complex.exp (f z)) z₀ =
        Complex.exp (f z₀) * iteratedDeriv k f z₀ ∧
      iteratedDeriv k (fun z ↦ Complex.exp (f z)) z₀ ≠ 0 ∧
      ∀ ℓ, 1 ≤ ℓ → ℓ < k → iteratedDeriv ℓ (fun z ↦ Complex.exp (f z)) z₀ = 0 :=
  ⟨iteratedDeriv_exp_comp_eq_mul hf hk hf_lt,
    iteratedDeriv_exp_comp_ne_zero hf hk hf_lt hfk,
    fun _ h1 hlt ↦ iteratedDeriv_exp_comp_eq_zero_of_lt hf hf_lt h1 hlt⟩

/-- If `f : ℂ → ℂ` is complex-differentiable on an open set `Ω` containing `z₀` with `1 ≤ k`,
`f^{(k)}(z₀) ≠ 0`, and `f^{(ℓ)}(z₀) = 0` for all `1 ≤ ℓ < k`, then `g := exp ∘ f` satisfies
`g^{(k)}(z₀) = g(z₀) · f^{(k)}(z₀) ≠ 0` and `g^{(ℓ)}(z₀) = 0` for all `1 ≤ ℓ < k`. -/
theorem iteratedDeriv_exp_comp_first_nonzero
    {Ω : Set ℂ} {f : ℂ → ℂ} {z₀ : ℂ} {k : ℕ}
    (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω) (hf : DifferentiableOn ℂ f Ω) (hk : 1 ≤ k)
    (hfk : iteratedDeriv k f z₀ ≠ 0)
    (hf_lt : ∀ ℓ, 1 ≤ ℓ → ℓ < k → iteratedDeriv ℓ f z₀ = 0) :
    iteratedDeriv k (fun z ↦ Complex.exp (f z)) z₀ =
        Complex.exp (f z₀) * iteratedDeriv k f z₀ ∧
      iteratedDeriv k (fun z ↦ Complex.exp (f z)) z₀ ≠ 0 ∧
      ∀ ℓ, 1 ≤ ℓ → ℓ < k → iteratedDeriv ℓ (fun z ↦ Complex.exp (f z)) z₀ = 0 :=
  iteratedDeriv_exp_comp_first_nonzero_of_eventually_differentiableAt
    (eventually_differentiableAt_of_differentiableOn hΩ hz₀ hf) hk hfk hf_lt

/-- For `f : ℂ → ℂ` complex-differentiable near `z₀`, `z ↦ Complex.exp (f z)` has a nonvanishing
iterated derivative of order `≥ 1` at `z₀` if and only if `f` does. -/
theorem exists_iteratedDeriv_exp_comp_ne_zero_iff {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z) :
    (∃ ℓ ≥ 1, iteratedDeriv ℓ (fun z ↦ Complex.exp (f z)) z₀ ≠ 0) ↔
      (∃ ℓ ≥ 1, iteratedDeriv ℓ f z₀ ≠ 0) := by
  constructor
  · rintro ⟨ℓ, hℓ, hne⟩
    by_contra hnot
    push Not at hnot
    exact hne (iteratedDeriv_exp_comp_eq_zero_of_lt (k := ℓ + 1) hf
      (fun m hm _ ↦ hnot m hm) hℓ (Nat.lt_succ_self ℓ))
  · intro hnc
    refine ⟨firstNonzeroDerivOrder f z₀, one_le_firstNonzeroDerivOrder hnc, ?_⟩
    exact iteratedDeriv_exp_comp_ne_zero hf (one_le_firstNonzeroDerivOrder hnc)
      (fun _ h1 hlt ↦ iteratedDeriv_eq_zero_of_lt_firstNonzeroDerivOrder h1 hlt)
      (iteratedDeriv_firstNonzeroDerivOrder_ne_zero hnc)

/-- If `f : ℂ → ℂ` is complex-differentiable near `z₀` and has at least one nonvanishing
positive-order derivative at `z₀`, then `z ↦ Complex.exp (f z)` and `f` have the same order of
first nonvanishing derivative at `z₀`. -/
theorem firstNonzeroDerivOrder_exp_comp {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z)
    (hnc : ∃ ℓ ≥ 1, iteratedDeriv ℓ f z₀ ≠ 0) :
    firstNonzeroDerivOrder (fun z ↦ Complex.exp (f z)) z₀ = firstNonzeroDerivOrder f z₀ := by
  have hk : 1 ≤ firstNonzeroDerivOrder f z₀ := one_le_firstNonzeroDerivOrder hnc
  rw [firstNonzeroDerivOrder_eq_iff hk]
  exact ⟨iteratedDeriv_exp_comp_ne_zero hf hk
      (fun _ h1 hlt ↦ iteratedDeriv_eq_zero_of_lt_firstNonzeroDerivOrder h1 hlt)
      (iteratedDeriv_firstNonzeroDerivOrder_ne_zero hnc),
    fun _ h1 hlt ↦ iteratedDeriv_exp_comp_eq_zero_of_lt hf
      (fun _ hm1 hmlt ↦ iteratedDeriv_eq_zero_of_lt_firstNonzeroDerivOrder hm1 hmlt) h1 hlt⟩

/-- If `f : ℂ → ℂ` is complex-differentiable near `z₀` and has at least one nonvanishing
positive-order derivative at `z₀`, then at `k = firstNonzeroDerivOrder f z₀` the `k`-th derivative
of `z ↦ Complex.exp (f z)` equals `Complex.exp (f z₀) * iteratedDeriv k f z₀`. -/
theorem iteratedDeriv_firstNonzeroDerivOrder_exp_comp {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z)
    (hnc : ∃ ℓ ≥ 1, iteratedDeriv ℓ f z₀ ≠ 0) :
    iteratedDeriv (firstNonzeroDerivOrder f z₀) (fun z ↦ Complex.exp (f z)) z₀ =
      Complex.exp (f z₀) * iteratedDeriv (firstNonzeroDerivOrder f z₀) f z₀ :=
  iteratedDeriv_exp_comp_eq_mul hf (one_le_firstNonzeroDerivOrder hnc)
    (fun _ h1 hlt ↦ iteratedDeriv_eq_zero_of_lt_firstNonzeroDerivOrder h1 hlt)

end Papers.arxiv_2102_07842
