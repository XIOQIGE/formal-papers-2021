module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, S. Redner, "Immortal
   Branching Processes", arXiv:2101.04498, https://arxiv.org/abs/2101.04498, DOI:
   https://doi.org/10.1016/j.physa.2021.125853. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2101_04498.ImmigrationBranching

/-!
# Two-Type Immortal Branching Process with Steady Progenitor Input

Formalizes Section 4 (`\label{sec:stem}`, `main.tex:478-588`) and Appendix B
(`\label{app:Riccati}`, `main.tex:658-720`) of Krapivsky and Redner (`arXiv:2101.04498`):

- Two-type master equation `\eqref{master_long}` (`main.tex:501-505`) for progenitor cells $P$
  (symmetric division $P \to P + P$ at rate $r$, asymmetric division $P \to P + M$ at rate
  $1 - 2r$, symmetric differentiation $P \to M + M$ at rate $r$) fed by a steady stem-cell
  source $S \to S + P$ at rate $\beta$, together with post-mitotic cell loss $M \to \emptyset$
  at rate $\gamma$.
- Joint generating function $\mathcal{P}(x, y, t) = \sum_{m,n \ge 0} x^m y^n P_{m,n}(t)$
  (`main.tex:509`), first-order hyperbolic PDE `\eqref{P-eq}` (`main.tex:514-516`), method of
  characteristics `\eqref{char}`–`\eqref{xu:eq}` (`main.tex:522-562`), and exact Riccati
  solution `\eqref{xu-sol}`–`\eqref{xt-sol}` (`main.tex:666-676`) in the symmetric case
  $r = 1/4, \gamma = 1$.
- Exact generating function `\eqref{P-special}` (`main.tex:682-683`), progenitor marginal
  distribution `\eqref{Pm-special}` (`main.tex:576-577`), post-mitotic marginal distribution
  `\eqref{Pn-special}` (`main.tex:699`), empty-system probability `\eqref{P00}` (`main.tex:707`)
  with $P_0(t) > P_{0,0}(t)$, and zero-post-mitotic distribution `\eqref{Pm0-special}`
  (`main.tex:584-585`).
-/

public section

namespace Papers.arxiv_2101_04498

/-- Right-hand side of the two-type master equation `\eqref{master_long}` (`main.tex:503-504`) at
state $(m, n)$ for progenitor branching rate $r$, post-mitotic loss rate $\gamma$, and steady
progenitor input rate $\beta$:
$$[r(m - 1) + \beta]P_{m - 1, n} + r(m + 1)P_{m + 1, n - 2} + (1 - 2r)m P_{m, n - 1} +
  \gamma(n + 1)P_{m, n + 1} - (m + \gamma n + \beta)P_{m, n},$$
with terms involving negative indices set to zero. -/
def twoTypeMasterRhs (r γ β : ℝ) (P : ℕ → ℕ → ℝ → ℝ) (m n : ℕ) (t : ℝ) : ℝ :=
  (if m = 0 then 0 else (r * ((m : ℝ) - 1) + β) * P (m - 1) n t) +
  (if n < 2 then 0 else r * ((m : ℝ) + 1) * P (m + 1) (n - 2) t) +
  (if n = 0 then 0 else (1 - 2 * r) * (m : ℝ) * P m (n - 1) t) +
  γ * ((n : ℝ) + 1) * P m (n + 1) t -
  ((m : ℝ) + γ * (n : ℝ) + β) * P m n t

/-- Explicit formula lemma for `twoTypeMasterRhs`. -/
theorem twoTypeMasterRhs_def (r γ β : ℝ) (P : ℕ → ℕ → ℝ → ℝ) (m n : ℕ) (t : ℝ) :
    twoTypeMasterRhs r γ β P m n t =
      (if m = 0 then 0 else (r * ((m : ℝ) - 1) + β) * P (m - 1) n t) +
      (if n < 2 then 0 else r * ((m : ℝ) + 1) * P (m + 1) (n - 2) t) +
      (if n = 0 then 0 else (1 - 2 * r) * (m : ℝ) * P m (n - 1) t) +
      γ * ((n : ℝ) + 1) * P m (n + 1) t -
      ((m : ℝ) + γ * (n : ℝ) + β) * P m n t := by
  rfl

/-- A time-dependent joint distribution `P : ℕ → ℕ → ℝ → ℝ` solves the two-type master equation
`\eqref{master_long}` (`main.tex:503-504`) on $[0, \infty)$ if each `P m n` has right derivative
`twoTypeMasterRhs r γ β P m n t` for all $t \ge 0$. -/
def IsTwoTypeBranchingSol (r γ β : ℝ) (P : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ m n : ℕ, ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (P m n) (twoTypeMasterRhs r γ β P m n t) (Set.Ici 0) t

/-- Explicit characterization of `IsTwoTypeBranchingSol`. -/
theorem isTwoTypeBranchingSol_def (r γ β : ℝ) (P : ℕ → ℕ → ℝ → ℝ) :
    IsTwoTypeBranchingSol r γ β P ↔
      ∀ m n : ℕ, ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (P m n) (twoTypeMasterRhs r γ β P m n t) (Set.Ici 0) t := by
  rfl

/-- Canonical discrete joint distribution of $(m, n) \in \mathbb{N} \times \mathbb{N}$ at time $t$
represented as a `MeasureTheory.Measure (ℕ × ℕ)`. -/
noncomputable def twoTypeBranchingMeasure (P : ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    MeasureTheory.Measure (ℕ × ℕ) :=
  MeasureTheory.Measure.sum (fun p : ℕ × ℕ ↦
    ENNReal.ofReal (P p.1 p.2 t) • MeasureTheory.Measure.dirac p)

/-- Explicit definition lemma for `twoTypeBranchingMeasure`. -/
theorem twoTypeBranchingMeasure_def (P : ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    twoTypeBranchingMeasure P t =
      MeasureTheory.Measure.sum (fun p : ℕ × ℕ ↦
        ENNReal.ofReal (P p.1 p.2 t) • MeasureTheory.Measure.dirac p) := by
  rfl

/-- Whenever $P_{m,n}(t) \ge 0$ and $\sum_{m,n \ge 0} P_{m,n}(t) = 1$,
`twoTypeBranchingMeasure P t` is a probability measure on $\mathbb{N} \times \mathbb{N}$. -/
theorem instIsProbabilityMeasureTwoTypeBranchingMeasure {P : ℕ → ℕ → ℝ → ℝ} {t : ℝ}
    (hnonneg : ∀ m n : ℕ, 0 ≤ P m n t)
    (hsum : HasSum (fun p : ℕ × ℕ ↦ P p.1 p.2 t) 1) :
    MeasureTheory.IsProbabilityMeasure (twoTypeBranchingMeasure P t) := by
  refine ⟨?_⟩
  rw [twoTypeBranchingMeasure, MeasureTheory.Measure.sum_apply _ MeasurableSet.univ]
  have hterm : (fun p : ℕ × ℕ ↦
      (ENNReal.ofReal (P p.1 p.2 t) • MeasureTheory.Measure.dirac p) Set.univ) =
      fun p : ℕ × ℕ ↦ ENNReal.ofReal (P p.1 p.2 t) := by
    ext p
    simp
  rw [hterm]
  have htsum : (∑' p : ℕ × ℕ, ENNReal.ofReal (P p.1 p.2 t)) = ENNReal.ofReal 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p : ℕ × ℕ ↦ hnonneg p.1 p.2) hsum.summable,
      hsum.tsum_eq]
  simpa using htsum

/-- Joint generating function $\mathcal{P}(x, y, t) = \sum_{m, n \ge 0} x^m y^n P_{m,n}(t)$
(`main.tex:509`). -/
noncomputable def twoTypeGenFun (P : ℕ → ℕ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * P p.1 p.2 t

/-- Explicit series definition of `twoTypeGenFun`. -/
theorem twoTypeGenFun_def (P : ℕ → ℕ → ℝ → ℝ) (x y t : ℝ) :
    twoTypeGenFun P x y t = ∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * P p.1 p.2 t := by
  rfl

/-- Characteristic velocity $U(r, x, y) = x(1 - y) - r(x - y)^2$ (`main.tex:516`). -/
def twoTypeU (r x y : ℝ) : ℝ :=
  x * (1 - y) - r * (x - y) ^ 2

/-- Explicit formula lemma for `twoTypeU`. -/
theorem twoTypeU_def (r x y : ℝ) :
    twoTypeU r x y = x * (1 - y) - r * (x - y) ^ 2 := by
  rfl

/-- Characteristic velocity $V(\gamma, y) = \gamma(y - 1)$ (`main.tex:516`). -/
def twoTypeV (γ y : ℝ) : ℝ :=
  γ * (y - 1)

/-- Explicit formula lemma for `twoTypeV`. -/
theorem twoTypeV_def (γ y : ℝ) :
    twoTypeV γ y = γ * (y - 1) := by
  rfl

/-- Source coefficient $W(\beta, x) = \beta(x - 1)$ (`main.tex:516`). -/
def twoTypeW (β x : ℝ) : ℝ :=
  β * (x - 1)

/-- Explicit formula lemma for `twoTypeW`. -/
theorem twoTypeW_def (β x : ℝ) :
    twoTypeW β x = β * (x - 1) := by
  rfl

/-- First-order hyperbolic PDE `\eqref{P-eq}` (`main.tex:514`) on a domain
$D \subseteq \mathbb{R}^3$:
$$\partial_t \mathcal{P} + U(r, x, y)\,\partial_x \mathcal{P} + V(\gamma, y)\,\partial_y \mathcal{P}
  = W(\beta, x)\,\mathcal{P}.$$ -/
noncomputable def IsTwoTypeGenFunPDE (r γ β : ℝ) (D : Set (ℝ × ℝ × ℝ))
    (𝒢 : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ p ∈ D,
    deriv (fun τ : ℝ ↦ 𝒢 p.1 p.2.1 τ) p.2.2 +
      twoTypeU r p.1 p.2.1 * deriv (fun ξ : ℝ ↦ 𝒢 ξ p.2.1 p.2.2) p.1 +
      twoTypeV γ p.2.1 * deriv (fun η : ℝ ↦ 𝒢 p.1 η p.2.2) p.2.1 =
    twoTypeW β p.1 * 𝒢 p.1 p.2.1 p.2.2

/-- Explicit characterization of `IsTwoTypeGenFunPDE`. -/
theorem isTwoTypeGenFunPDE_def (r γ β : ℝ) (D : Set (ℝ × ℝ × ℝ)) (𝒢 : ℝ → ℝ → ℝ → ℝ) :
    IsTwoTypeGenFunPDE r γ β D 𝒢 ↔
      ∀ p ∈ D,
        deriv (fun τ : ℝ ↦ 𝒢 p.1 p.2.1 τ) p.2.2 +
          twoTypeU r p.1 p.2.1 * deriv (fun ξ : ℝ ↦ 𝒢 ξ p.2.1 p.2.2) p.1 +
          twoTypeV γ p.2.1 * deriv (fun η : ℝ ↦ 𝒢 p.1 η p.2.2) p.2.1 =
        twoTypeW β p.1 * 𝒢 p.1 p.2.1 p.2.2 := by
  rfl

/-- Characteristic ODE system `\eqref{char}` (`main.tex:522-527`) on a time domain
$I \subseteq \mathbb{R}$:
$$\frac{dx}{dt} = x(1 - y) - r(x - y)^2, \qquad \frac{dy}{dt} = \gamma(y - 1).$$ -/
def IsTwoTypeCharacteristic (r γ : ℝ) (I : Set ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt x (twoTypeU r (x t) (y t)) t ∧
    HasDerivAt y (twoTypeV γ (y t)) t

/-- Explicit characterization of `IsTwoTypeCharacteristic`. -/
theorem isTwoTypeCharacteristic_def (r γ : ℝ) (I : Set ℝ) (x y : ℝ → ℝ) :
    IsTwoTypeCharacteristic r γ I x y ↔
      ∀ t ∈ I,
        HasDerivAt x (twoTypeU r (x t) (y t)) t ∧
        HasDerivAt y (twoTypeV γ (y t)) t := by
  rfl

/-- Helper: a continuous function on $[a, b]$ with zero derivative on $(a, b)$ is constant on
$[a, b]$. -/
private lemma eq_of_hasDerivAt_zero_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hg : ∀ t ∈ Set.Ioo a b, HasDerivAt g 0 t) :
    g b = g a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hcont hg
    have hc0 : (0 : ℝ) = (g b - g a) / (b - a) := hslope
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub : g b - g a = 0 := (div_eq_zero_iff.mp hc0.symm).resolve_right hba
    exact sub_eq_zero.mp hsub

/-- Integration along characteristics `\eqref{P-sol}` (`main.tex:537`): if $f(t)$ satisfies
$f'(t) = \beta(x(t) - 1) f(t)$ on $[0, T]$ with $f(0) = 1$, then
$$f(T) = \exp\!\left(\beta \int_0^T (x(\tau) - 1)\,d\tau\right).$$ -/
theorem twoTypeGenFun_characteristic_sol {β T : ℝ} {x f : ℝ → ℝ} (hT : 0 ≤ T)
    (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hf0 : f 0 = 1)
    (hf_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt f (twoTypeW β (x t) * f t) t) :
    f T = Real.exp (β * ∫ τ in (0 : ℝ)..T, (x τ - 1)) := by
  let I : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, (x τ - 1)
  let g : ℝ → ℝ := fun t ↦ f t * Real.exp (-β * I t)
  have hcont_sub : ContinuousOn (fun τ : ℝ ↦ x τ - 1) (Set.Icc 0 T) :=
    hx_cont.sub continuousOn_const
  have hint : IntervalIntegrable (fun τ : ℝ ↦ x τ - 1) MeasureTheory.volume 0 T := by
    rw [← Set.uIcc_of_le hT] at hcont_sub
    exact hcont_sub.intervalIntegrable
  have hI_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt I (x t - 1) t := by
    intro t ht
    have hnhds : Set.Ioo 0 T ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
    have hmeas : StronglyMeasurableAtFilter (fun τ : ℝ ↦ x τ - 1) (nhds t)
        MeasureTheory.volume :=
      (hcont_sub.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hcontAt : ContinuousAt (fun τ : ℝ ↦ x τ - 1) t :=
      (hcont_sub.mono Set.Ioo_subset_Icc_self).continuousAt hnhds
    have hint_t : IntervalIntegrable (fun τ : ℝ ↦ x τ - 1) MeasureTheory.volume 0 t := by
      have hsub_t : ContinuousOn (fun τ : ℝ ↦ x τ - 1) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1.le]
        exact hcont_sub.mono (Set.Icc_subset_Icc_right ht.2.le)
      exact hsub_t.intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcontAt
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    fun t ht ↦ (hf_ode t ht).continuousAt.continuousWithinAt
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
    rw [← Set.uIcc_of_le hT] at hcont_sub ⊢
    exact intervalIntegral.continuousOn_primitive_interval hcont_sub.integrableOn_Icc
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    hf_cont.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hI_cont))
  have hg_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g 0 t := by
    intro t ht
    have hd_lin : HasDerivAt (fun u : ℝ ↦ -β * I u) (-β * (x t - 1)) t :=
      (hI_deriv t ht).const_mul (-β)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-β * I u))
        ((-β * (x t - 1)) * Real.exp (-β * I t)) t := by
      simpa [mul_comm] using hd_lin.exp
    refine ((hf_ode t (Set.Ioo_subset_Icc_self ht)).fun_mul hexp).congr_deriv ?_
    dsimp [twoTypeW]
    ring
  have hg_eq := eq_of_hasDerivAt_zero_Ioo hT hg_cont hg_deriv
  have hg0 : g 0 = 1 := by
    simp [g, I, hf0]
  rw [hg0] at hg_eq
  dsimp [g, I] at hg_eq
  have hexp_ne : Real.exp (-β * ∫ τ in (0 : ℝ)..T, (x τ - 1)) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_inv : (Real.exp (-β * ∫ τ in (0 : ℝ)..T, (x τ - 1)))⁻¹ =
      Real.exp (β * ∫ τ in (0 : ℝ)..T, (x τ - 1)) := by
    rw [← Real.exp_neg]; congr 1; ring
  calc f T = (f T * Real.exp (-β * ∫ τ in (0 : ℝ)..T, (x τ - 1))) *
        (Real.exp (-β * ∫ τ in (0 : ℝ)..T, (x τ - 1)))⁻¹ := by
        rw [mul_inv_cancel_right₀ hexp_ne]
    _ = Real.exp (β * ∫ τ in (0 : ℝ)..T, (x τ - 1)) := by
        rw [hg_eq, hexp_inv, one_mul]

/-- Exact solution `\eqref{y-eta}` (`main.tex:550`) of the post-mitotic characteristic equation
$dy/dt = \gamma(y - 1)$ with terminal condition $y(T) = Y$:
$$y(t) - 1 = (Y - 1)\,e^{\gamma(t - T)}.$$ -/
theorem characteristic_y_eq {γ T Y : ℝ} {y : ℝ → ℝ}
    (hy_ode : ∀ t : ℝ, HasDerivAt y (twoTypeV γ (y t)) t)
    (hyT : y T = Y) (t : ℝ) :
    y t - 1 = (Y - 1) * Real.exp (γ * (t - T)) := by
  let g : ℝ → ℝ := fun τ ↦ (y τ - 1) * Real.exp (-γ * (τ - T))
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g 0 τ := by
    intro τ
    have hd_y : HasDerivAt (fun u : ℝ ↦ y u - 1) (γ * (y τ - 1)) τ :=
      (hy_ode τ).sub_const 1
    have hd_lin : HasDerivAt (fun u : ℝ ↦ -γ * (u - T)) (-γ) τ := by
      simpa using ((hasDerivAt_id' τ).sub_const T).const_mul (-γ)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-γ * (u - T)))
        (-γ * Real.exp (-γ * (τ - T))) τ :=
      (hd_lin.exp).congr_deriv (by ring)
    refine (hd_y.fun_mul hexp).congr_deriv ?_
    ring
  have hg_cont : Continuous g :=
    (continuous_iff_continuousAt.mpr fun τ ↦ (hg_deriv τ).continuousAt)
  have hgt : g t = g T := by
    rcases lt_trichotomy t T with hlt | rfl | hgt
    · exact (eq_of_hasDerivAt_zero_Ioo hlt.le hg_cont.continuousOn (fun τ _ ↦ hg_deriv τ)).symm
    · rfl
    · exact eq_of_hasDerivAt_zero_Ioo hgt.le hg_cont.continuousOn (fun τ _ ↦ hg_deriv τ)
  have hgT : g T = Y - 1 := by simp [g, hyT]
  rw [hgT] at hgt
  dsimp [g] at hgt
  have hexp_ne : Real.exp (-γ * (t - T)) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_inv : (Real.exp (-γ * (t - T)))⁻¹ = Real.exp (γ * (t - T)) := by
    rw [← Real.exp_neg]; congr 1; ring
  calc y t - 1 = ((y t - 1) * Real.exp (-γ * (t - T))) * (Real.exp (-γ * (t - T)))⁻¹ := by
        rw [mul_inv_cancel_right₀ hexp_ne]
    _ = (Y - 1) * Real.exp (γ * (t - T)) := by
        rw [hgt, hexp_inv]

/-- Repaired Riccati ODE `\eqref{xu:eq}` (`main.tex:561`) under the variable change
$u(t) = \gamma(1 - Y)e^{\gamma(t - T)}$ (`\eqref{u-sol}`, `main.tex:556`): for $\gamma \ne 0$
and $Y < 1$,
$$\frac{d\tilde{x}}{du}(u) = \frac{\tilde{x}(u)}{\gamma^2} -
  \frac{r}{\gamma u}\left(\tilde{x}(u) - 1 + \frac{u}{\gamma}\right)^2.$$
(Note: Eq. (30) of `arXiv:2101.04498` omits the $\gamma^{-1}$ scaling factors on $u$, which
coincide with this exact formula at $\gamma = 1$.) -/
theorem characteristic_riccati_ode {r γ T Y t : ℝ} (hγ : γ ≠ 0) (hY : Y < 1)
    {x tildeX : ℝ → ℝ}
    (hx_eq : ∀ τ : ℝ, x τ = tildeX (γ * (1 - Y) * Real.exp (γ * (τ - T))))
    (hx_ode : HasDerivAt x (twoTypeU r (x t) (1 + (Y - 1) * Real.exp (γ * (t - T)))) t)
    (htilde : HasDerivAt tildeX (deriv tildeX (γ * (1 - Y) * Real.exp (γ * (t - T))))
      (γ * (1 - Y) * Real.exp (γ * (t - T)))) :
    deriv tildeX (γ * (1 - Y) * Real.exp (γ * (t - T))) =
      tildeX (γ * (1 - Y) * Real.exp (γ * (t - T))) / γ ^ 2 -
        (r / (γ * (γ * (1 - Y) * Real.exp (γ * (t - T))))) *
          (tildeX (γ * (1 - Y) * Real.exp (γ * (t - T))) - 1 +
            (γ * (1 - Y) * Real.exp (γ * (t - T))) / γ) ^ 2 := by
  let u : ℝ := γ * (1 - Y) * Real.exp (γ * (t - T))
  have hu_deriv : HasDerivAt (fun τ : ℝ ↦ γ * (1 - Y) * Real.exp (γ * (τ - T))) (γ * u) t := by
    have hd_lin : HasDerivAt (fun τ : ℝ ↦ γ * (τ - T)) γ t := by
      simpa using ((hasDerivAt_id' t).sub_const T).const_mul γ
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (γ * (τ - T)))
        (γ * Real.exp (γ * (t - T))) t :=
      (hd_lin.exp).congr_deriv (by ring)
    refine (hexp.const_mul (γ * (1 - Y))).congr_deriv ?_
    dsimp [u]
    ring
  have hcomp := htilde.comp t hu_deriv
  have hfun_eq : (tildeX ∘ fun τ : ℝ ↦ γ * (1 - Y) * Real.exp (γ * (τ - T))) = x := by
    ext τ; exact (hx_eq τ).symm
  rw [hfun_eq] at hcomp
  have hderiv_eq := hcomp.unique hx_ode
  have h1Y : 1 - Y ≠ 0 := sub_ne_zero.mpr hY.ne'
  have hu_ne : u ≠ 0 := by
    dsimp [u]
    exact mul_ne_zero (mul_ne_zero hγ h1Y) (Real.exp_pos _).ne'
  dsimp [twoTypeU] at hderiv_eq
  rw [hx_eq t] at hderiv_eq
  change deriv tildeX u * (γ * u) =
    tildeX u * (1 - (1 + (Y - 1) * Real.exp (γ * (t - T)))) -
      r * (tildeX u - (1 + (Y - 1) * Real.exp (γ * (t - T)))) ^ 2 at hderiv_eq
  have hy_rel : 1 - (1 + (Y - 1) * Real.exp (γ * (t - T))) = u / γ := by
    dsimp [u]; field_simp [hγ]; ring
  have hdiff_rel : tildeX u - (1 + (Y - 1) * Real.exp (γ * (t - T))) =
      tildeX u - 1 + u / γ := by
    dsimp [u]; field_simp [hγ]; ring
  rw [hy_rel, hdiff_rel] at hderiv_eq
  change deriv tildeX u = tildeX u / γ ^ 2 - (r / (γ * u)) * (tildeX u - 1 + u / γ) ^ 2
  have hmul_eq : deriv tildeX u * (γ * u) =
      (tildeX u / γ ^ 2 - (r / (γ * u)) * (tildeX u - 1 + u / γ) ^ 2) * (γ * u) := by
    rw [hderiv_eq]
    field_simp [hγ, hu_ne]
  exact mul_right_cancel₀ (mul_ne_zero hγ hu_ne) hmul_eq

/-- At $\gamma = 1$, `characteristic_riccati_ode` reduces verbatim to Eq. (30) (`\eqref{xu:eq}`,
`main.tex:561`):
$$\frac{d\tilde{x}}{du}(u) = \tilde{x}(u) - \frac{r}{u}(\tilde{x}(u) - 1 + u)^2.$$ -/
theorem characteristic_riccati_ode_gamma_one {r T Y t : ℝ} (hY : Y < 1)
    {x tildeX : ℝ → ℝ}
    (hx_eq : ∀ τ : ℝ, x τ = tildeX ((1 - Y) * Real.exp (τ - T)))
    (hx_ode : HasDerivAt x (twoTypeU r (x t) (1 + (Y - 1) * Real.exp (t - T))) t)
    (htilde : HasDerivAt tildeX (deriv tildeX ((1 - Y) * Real.exp (t - T)))
      ((1 - Y) * Real.exp (t - T))) :
    deriv tildeX ((1 - Y) * Real.exp (t - T)) =
      tildeX ((1 - Y) * Real.exp (t - T)) -
        (r / ((1 - Y) * Real.exp (t - T))) *
          (tildeX ((1 - Y) * Real.exp (t - T)) - 1 + (1 - Y) * Real.exp (t - T)) ^ 2 := by
  have h := characteristic_riccati_ode (r := r) (γ := 1) (T := T) (Y := Y) (t := t)
    one_ne_zero hY (by simpa using hx_eq) (by simpa using hx_ode) (by simpa using htilde)
  simpa using h

/-- Counterexample showing that Eq. (30) (`\eqref{xu:eq}`, `main.tex:561`) as printed without the
$\gamma^{-1}$ scaling factors fails when $\gamma \ne 1$ (specifically at $\gamma = 2, r = 0,
Y = 0, T = 0, t = 0$, where $u(t) = 2 e^{2t}$, $x(t) = \exp(\frac{1}{2} e^{2t})$, and
$\tilde{x}(u) = e^{u/4}$ satisfies $\tilde{x}'(2) = e^{1/2}/4 = \tilde{x}(2)/\gamma^2 \ne
\tilde{x}(2)/\gamma$). -/
theorem characteristic_riccati_ode_printed_false :
    let γ : ℝ := 2
    let r : ℝ := 0
    let Y : ℝ := 0
    let T : ℝ := 0
    let t : ℝ := 0
    let tildeX : ℝ → ℝ := fun u ↦ Real.exp (u / 4)
    let x : ℝ → ℝ := fun τ ↦ tildeX (γ * (1 - Y) * Real.exp (γ * (τ - T)))
    0 < γ ∧ 0 ≤ r ∧ r ≤ 1 / 2 ∧ Y < 1 ∧
      (∀ τ : ℝ, HasDerivAt x (twoTypeU r (x τ) (1 + (Y - 1) * Real.exp (γ * (τ - T)))) τ) ∧
      (∀ u : ℝ, HasDerivAt tildeX (deriv tildeX u) u) ∧
      deriv tildeX (γ * (1 - Y) * Real.exp (γ * (t - T))) ≠
        tildeX (γ * (1 - Y) * Real.exp (γ * (t - T))) / γ -
          (r / (γ * (γ * (1 - Y) * Real.exp (γ * (t - T))))) *
            (tildeX (γ * (1 - Y) * Real.exp (γ * (t - T))) - 1 +
              γ * (1 - Y) * Real.exp (γ * (t - T))) ^ 2 := by
  dsimp only
  have htilde_hd : ∀ u : ℝ,
      HasDerivAt (fun w : ℝ ↦ Real.exp (w / 4)) (Real.exp (u / 4) * (1 / 4)) u := by
    intro u
    simpa using ((hasDerivAt_id' u).div_const 4).exp
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro τ
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (s - 0)) 2 τ := by
      simpa using ((hasDerivAt_id' τ).sub_const 0).const_mul 2
    have h2 : HasDerivAt (fun s : ℝ ↦ (2 * (1 - 0) * Real.exp (2 * (s - 0))) / 4)
        ((2 * (1 - 0) * (2 * Real.exp (2 * (τ - 0)))) / 4) τ :=
      (((h1.exp).const_mul (2 * (1 - 0))).div_const 4).congr_deriv (by ring)
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp ((2 * (1 - 0) * Real.exp (2 * (s - 0))) / 4))
        (Real.exp ((2 * (1 - 0) * Real.exp (2 * (τ - 0))) / 4) *
          (1 - (1 + (0 - 1) * Real.exp (2 * (τ - 0))))) τ := by
      refine (h2.exp).congr_deriv ?_
      ring
    simpa [twoTypeU] using hd
  · intro u
    have hd := htilde_hd u
    rwa [hd.deriv]
  · rw [(htilde_hd (2 * (1 - 0) * Real.exp (2 * (0 - 0)))).deriv]
    simp only [sub_zero, mul_zero, Real.exp_zero, mul_one, zero_div, zero_mul]
    have hexp_pos : 0 < Real.exp ((2 : ℝ) / 4) := Real.exp_pos _
    linarith

/-! ### Appendix B: Exact Solution for $r = 1/4$ and $\gamma = 1$ -/

/-- Elementary solution `\eqref{xu-sol}` (`main.tex:666`) of the Riccati equation `\eqref{xu:eq}`
for $r = 1/4$ and $\gamma = 1$:
$$x_{\mathrm{ric}}(u, C) = 1 + u + \frac{1}{\frac{1}{4}\ln u + C}.$$ -/
noncomputable def riccatiSpecialSol (C u : ℝ) : ℝ :=
  1 + u + 1 / ((1 / 4) * Real.log u + C)

/-- Explicit formula lemma for `riccatiSpecialSol`. -/
theorem riccatiSpecialSol_def (C u : ℝ) :
    riccatiSpecialSol C u = 1 + u + 1 / ((1 / 4) * Real.log u + C) := by
  rfl

/-- `riccatiSpecialSol C` solves the Riccati ODE `\eqref{xu:eq}` at $r = 1/4, \gamma = 1$ for every
$u > 0$ with $\frac{1}{4}\ln u + C \ne 0$. -/
theorem hasDerivAt_riccatiSpecialSol {C u : ℝ} (hu : 0 < u)
    (hden : (1 / 4) * Real.log u + C ≠ 0) :
    HasDerivAt (riccatiSpecialSol C)
      (riccatiSpecialSol C u - (1 / (4 * u)) * (riccatiSpecialSol C u - 1 + u) ^ 2) u := by
  have hd_log : HasDerivAt (fun w : ℝ ↦ (1 / 4) * Real.log w + C) (1 / (4 * u)) u := by
    have h1 := ((Real.hasDerivAt_log hu.ne').const_mul (1 / 4)).add_const C
    refine h1.congr_deriv ?_
    field_simp [hu.ne']
  have hd_inv : HasDerivAt (fun w : ℝ ↦ 1 / ((1 / 4) * Real.log w + C))
      (-(1 / (4 * u)) / ((1 / 4) * Real.log u + C) ^ 2) u :=
    (hasDerivAt_const u (1 : ℝ)).fun_div hd_log hden |>.congr_deriv (by ring)
  have hd_lin : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 u :=
    (hasDerivAt_id' u).const_add 1
  refine (hd_lin.add hd_inv).congr_deriv ?_
  dsimp [riccatiSpecialSol]
  have hden' : Real.log u + 4 * C ≠ 0 := by
    intro h0
    apply hden
    linarith
  have h4 : (1 / 4) * Real.log u + C = (Real.log u + 4 * C) / 4 := by ring
  rw [h4]
  field_simp [hu.ne', hden']
  ring

/-- Integration constant $C = -\frac{1}{4}\ln(1 - Y) - (2 - X - Y)^{-1}$ (`main.tex:671`)
determined by the terminal condition $x(T) = X, u(T) = 1 - Y$. -/
noncomputable def riccatiSpecialConst (X Y : ℝ) : ℝ :=
  -(1 / 4) * Real.log (1 - Y) - 1 / (2 - X - Y)

/-- Explicit formula lemma for `riccatiSpecialConst`. -/
theorem riccatiSpecialConst_def (X Y : ℝ) :
    riccatiSpecialConst X Y = -(1 / 4) * Real.log (1 - Y) - 1 / (2 - X - Y) := by
  rfl

/-- Explicit time-dependent characteristic `\eqref{xt-sol}` (`main.tex:676`) for $r = 1/4,
\gamma = 1$:
$$x(t) = 1 + (1 - Y)e^{t - T} - \left(\frac{T - t}{4} + \frac{1}{2 - X - Y}\right)^{-1}.$$ -/
noncomputable def characteristicSpecialX (X Y T t : ℝ) : ℝ :=
  1 + (1 - Y) * Real.exp (t - T) - 1 / ((T - t) / 4 + 1 / (2 - X - Y))

/-- Explicit formula lemma for `characteristicSpecialX`. -/
theorem characteristicSpecialX_def (X Y T t : ℝ) :
    characteristicSpecialX X Y T t =
      1 + (1 - Y) * Real.exp (t - T) - 1 / ((T - t) / 4 + 1 / (2 - X - Y)) := by
  rfl

/-- Substituting $C = \mathrm{riccatiSpecialConst}(X, Y)$ and $u(t) = (1 - Y)e^{t - T}$ into
`\eqref{xu-sol}` yields `\eqref{xt-sol}` (`main.tex:676`). -/
theorem riccatiSpecialSol_eq_characteristicSpecialX {X Y T t : ℝ} (hY : Y < 1) :
    riccatiSpecialSol (riccatiSpecialConst X Y) ((1 - Y) * Real.exp (t - T)) =
      characteristicSpecialX X Y T t := by
  have h1Y : 0 < 1 - Y := sub_pos.mpr hY
  dsimp [riccatiSpecialSol, riccatiSpecialConst, characteristicSpecialX]
  rw [Real.log_mul h1Y.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hden : (1 / 4) * (Real.log (1 - Y) + (t - T)) +
      (-(1 / 4) * Real.log (1 - Y) - 1 / (2 - X - Y)) =
      -((T - t) / 4 + 1 / (2 - X - Y)) := by
    ring
  rw [hden, div_neg]
  ring

/-- Terminal condition $x(T) = X$ for `characteristicSpecialX` whenever $2 - X - Y \ne 0$. -/
theorem characteristicSpecialX_terminal {X Y T : ℝ} (hXY : 2 - X - Y ≠ 0) :
    characteristicSpecialX X Y T T = X := by
  dsimp [characteristicSpecialX]
  simp only [sub_self, Real.exp_zero, mul_one, zero_div, zero_add]
  have hinv : 1 / (1 / (2 - X - Y)) = 2 - X - Y :=
    (div_eq_iff (one_div_ne_zero hXY)).mpr (mul_one_div_cancel hXY).symm
  rw [hinv]
  ring

/-- Exact characteristic integral `\eqref{P-special}` exponent (`main.tex:678-683`): for $T \ge 0$,
$2 - X - Y \ne 0$, and $1 + \frac{T}{4}(2 - X - Y) > 0$,
$$\int_0^T (x(\tau) - 1)\,d\tau =
  (1 - Y)(1 - e^{-T}) - 4\ln\!\left(1 + \frac{T}{4}(2 - X - Y)\right).$$ -/
theorem integral_characteristicSpecialX_sub_one {X Y T : ℝ} (hT : 0 ≤ T)
    (hXY : 2 - X - Y ≠ 0) (hpos : 0 < 1 + (T / 4) * (2 - X - Y)) :
    (∫ τ in (0 : ℝ)..T, (characteristicSpecialX X Y T τ - 1)) =
      (1 - Y) * (1 - Real.exp (-T)) - 4 * Real.log (1 + (T / 4) * (2 - X - Y)) := by
  have haff_pos : ∀ τ ∈ Set.uIcc 0 T, 0 < 1 + ((T - τ) / 4) * (2 - X - Y) := by
    intro τ hτ
    rw [Set.uIcc_of_le hT] at hτ
    rcases le_total 0 (2 - X - Y) with hge | hle
    · have : 0 ≤ ((T - τ) / 4) * (2 - X - Y) := by
        have : 0 ≤ T - τ := sub_nonneg.mpr hτ.2
        positivity
      linarith
    · have : (T / 4) * (2 - X - Y) ≤ ((T - τ) / 4) * (2 - X - Y) := by
        nlinarith [hτ.1]
      linarith
  have hden2 : ∀ τ ∈ Set.uIcc 0 T, (T - τ) / 4 + 1 / (2 - X - Y) ≠ 0 := by
    intro τ hτ h0
    have hp := haff_pos τ hτ
    have : 1 + ((T - τ) / 4) * (2 - X - Y) = 0 := by
      have hmul := congr_arg (fun w : ℝ ↦ 4 * (2 - X - Y) * w) h0
      field_simp [hXY] at hmul
      linarith
    linarith
  let F : ℝ → ℝ := fun τ ↦
    (1 - Y) * Real.exp (τ - T) + 4 * Real.log (1 + ((T - τ) / 4) * (2 - X - Y))
  have hF_deriv : ∀ τ ∈ Set.uIcc 0 T,
      HasDerivAt F (characteristicSpecialX X Y T τ - 1) τ := by
    intro τ hτ
    have hp := haff_pos τ hτ
    have hd_exp : HasDerivAt (fun u : ℝ ↦ (1 - Y) * Real.exp (u - T))
        ((1 - Y) * Real.exp (τ - T)) τ := by
      have hd : HasDerivAt (fun u : ℝ ↦ u - T) 1 τ := (hasDerivAt_id' τ).sub_const T
      simpa using (hd.exp).const_mul (1 - Y)
    have hd_aff : HasDerivAt (fun u : ℝ ↦ 1 + ((T - u) / 4) * (2 - X - Y))
        (-(2 - X - Y) / 4) τ := by
      have hd1 : HasDerivAt (fun u : ℝ ↦ T - u) (-1) τ :=
        (hasDerivAt_const τ T).sub (hasDerivAt_id' τ) |>.congr_deriv (by ring)
      simpa using ((hd1.div_const 4).mul_const (2 - X - Y)).const_add 1 |>.congr_deriv (by ring)
    have hd_log : HasDerivAt
        (fun u : ℝ ↦ 4 * Real.log (1 + ((T - u) / 4) * (2 - X - Y)))
        (-(2 - X - Y) / (1 + ((T - τ) / 4) * (2 - X - Y))) τ := by
      have h1 := ((Real.hasDerivAt_log hp.ne').comp τ hd_aff).const_mul 4
      refine h1.congr_deriv ?_
      field_simp [hp.ne']
    refine (hd_exp.add hd_log).congr_deriv ?_
    dsimp [characteristicSpecialX]
    have hd2 := hden2 τ hτ
    field_simp [hp.ne', hXY, hd2]
    ring
  have hint : IntervalIntegrable (fun τ : ℝ ↦ characteristicSpecialX X Y T τ - 1)
      MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable fun τ hτ ↦ ?_
    unfold characteristicSpecialX
    have h1 : ContinuousAt (fun u : ℝ ↦ 1 + (1 - Y) * Real.exp (u - T)) τ :=
      continuousAt_const.add (continuousAt_const.mul
        (Real.continuous_exp.continuousAt.comp (continuousAt_id.sub continuousAt_const)))
    have h2 : ContinuousAt (fun u : ℝ ↦ 1 / ((T - u) / 4 + 1 / (2 - X - Y))) τ :=
      continuousAt_const.div
        (((continuousAt_const.sub continuousAt_id).div_const 4).add continuousAt_const)
        (hden2 τ hτ)
    exact ((h1.sub h2).sub continuousAt_const).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  rw [hftc]
  simp only [F, sub_self, Real.exp_zero, zero_div, zero_mul, add_zero, Real.log_one, zero_sub]
  ring_nf

/-- Exponential generating function `\eqref{P-special}` (`main.tex:682-683`) obtained by
substituting `\eqref{xt-sol}` into `\eqref{P-sol}`: for $T \ge 0$, $2 - X - Y \ne 0$, and
$1 + \frac{T}{4}(2 - X - Y) > 0$,
$$\exp\!\left(\beta \int_0^T (x(\tau) - 1)\,d\tau\right) =
  \frac{\exp[\beta(1 - e^{-T})(1 - Y)]}{\left[1 + \frac{T}{4}(2 - X - Y)\right]^{4\beta}}.$$ -/
theorem exp_beta_integral_characteristicSpecialX {β X Y T : ℝ} (hT : 0 ≤ T)
    (hXY : 2 - X - Y ≠ 0) (hpos : 0 < 1 + (T / 4) * (2 - X - Y)) :
    Real.exp (β * ∫ τ in (0 : ℝ)..T, (characteristicSpecialX X Y T τ - 1)) =
      Real.exp (β * (1 - Real.exp (-T)) * (1 - Y)) /
        (1 + (T / 4) * (2 - X - Y)) ^ (4 * β) := by
  rw [integral_characteristicSpecialX_sub_one hT hXY hpos]
  have hexp_sub : Real.exp (β * ((1 - Y) * (1 - Real.exp (-T)) -
      4 * Real.log (1 + (T / 4) * (2 - X - Y)))) =
      Real.exp (β * (1 - Real.exp (-T)) * (1 - Y)) *
        Real.exp (-(4 * β * Real.log (1 + (T / 4) * (2 - X - Y)))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_sub, Real.exp_neg (4 * β * Real.log (1 + (T / 4) * (2 - X - Y))),
    Real.rpow_def_of_pos hpos, div_eq_mul_inv]
  congr 2
  ring_nf

/-- Exact generating function `\eqref{P-special}` (`main.tex:682-683`) for
$r = 1/4, \gamma = 1$:
$$\mathcal{P}(x, y, t) =
  \frac{\exp\!\big[\beta(1 - e^{-t})(1 - y)\big]}{\left[1 + \frac{t}{4}(2 - x - y)\right]^{4\beta}}.
$$ -/
noncomputable def twoTypeSpecialGenFun (β x y t : ℝ) : ℝ :=
  Real.exp (β * (1 - Real.exp (-t)) * (1 - y)) /
    (1 + (t / 4) * (2 - x - y)) ^ (4 * β)

/-- Explicit formula lemma for `twoTypeSpecialGenFun`. -/
theorem twoTypeSpecialGenFun_def (β x y t : ℝ) :
    twoTypeSpecialGenFun β x y t =
      Real.exp (β * (1 - Real.exp (-t)) * (1 - y)) /
        (1 + (t / 4) * (2 - x - y)) ^ (4 * β) := by
  rfl

/-- Initial condition $\mathcal{P}(x, y, 0) = 1$ (`main.tex:517`) for `twoTypeSpecialGenFun`. -/
theorem twoTypeSpecialGenFun_zero_time (β x y : ℝ) :
    twoTypeSpecialGenFun β x y 0 = 1 := by
  simp [twoTypeSpecialGenFun]

/-- Direct verification that `twoTypeSpecialGenFun β` solves the hyperbolic PDE `\eqref{P-eq}`
(`main.tex:514`) with $r = 1/4$ and $\gamma = 1$ at every point $(x, y, t)$ where
$1 + \frac{t}{4}(2 - x - y) > 0$. -/
theorem twoTypeSpecialGenFun_pde {β x y t : ℝ} (hpos : 0 < 1 + (t / 4) * (2 - x - y)) :
    deriv (fun τ : ℝ ↦ twoTypeSpecialGenFun β x y τ) t +
      twoTypeU (1 / 4) x y * deriv (fun ξ : ℝ ↦ twoTypeSpecialGenFun β ξ y t) x +
      twoTypeV 1 y * deriv (fun η : ℝ ↦ twoTypeSpecialGenFun β x η t) y =
    twoTypeW β x * twoTypeSpecialGenFun β x y t := by
  let E : ℝ := Real.exp (β * (1 - Real.exp (-t)) * (1 - y))
  let D : ℝ := 1 + (t / 4) * (2 - x - y)
  have hD_ne : D ≠ 0 := hpos.ne'
  have hpow_ne : D ^ (4 * β) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hd_t : HasDerivAt (fun τ : ℝ ↦ twoTypeSpecialGenFun β x y τ)
      ((E * (β * Real.exp (-t) * (1 - y)) * D ^ (4 * β) -
        E * ((4 * β) * D ^ (4 * β - 1) * ((2 - x - y) / 4))) / (D ^ (4 * β)) ^ 2) t := by
    have hd_num : HasDerivAt (fun τ : ℝ ↦ Real.exp (β * (1 - Real.exp (-τ)) * (1 - y)))
        (E * (β * Real.exp (-t) * (1 - y))) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ β * (1 - Real.exp (-τ)) * (1 - y))
          (β * Real.exp (-t) * (1 - y)) t := by
        have he : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id' t).neg.exp
        simpa using (((he.const_sub 1).const_mul β).mul_const (1 - y)).congr_deriv (by ring)
      simpa [E] using h1.exp
    have hd_den : HasDerivAt (fun τ : ℝ ↦ (1 + (τ / 4) * (2 - x - y)) ^ (4 * β))
        ((4 * β) * D ^ (4 * β - 1) * ((2 - x - y) / 4)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ 1 + (τ / 4) * (2 - x - y)) ((2 - x - y) / 4) t :=
        (((hasDerivAt_id' t).div_const 4).mul_const (2 - x - y)).const_add 1 |>.congr_deriv
          (by ring)
      have h2 : HasDerivAt (fun τ : ℝ ↦ (1 + (τ / 4) * (2 - x - y)) ^ (4 * β))
          (((2 - x - y) / 4) * (4 * β) * (1 + (t / 4) * (2 - x - y)) ^ (4 * β - 1)) t :=
        h1.rpow_const (Or.inl hD_ne)
      exact h2.congr_deriv (by dsimp [D]; ring)
    exact hd_num.fun_div hd_den hpow_ne
  have hd_x : HasDerivAt (fun ξ : ℝ ↦ twoTypeSpecialGenFun β ξ y t)
      (E * (β * t * D ^ (4 * β - 1)) / (D ^ (4 * β)) ^ 2) x := by
    have hd_den : HasDerivAt (fun ξ : ℝ ↦ (1 + (t / 4) * (2 - ξ - y)) ^ (4 * β))
        ((4 * β) * D ^ (4 * β - 1) * (-t / 4)) x := by
      have h1 : HasDerivAt (fun ξ : ℝ ↦ 1 + (t / 4) * (2 - ξ - y)) (-t / 4) x := by
        have h2 : HasDerivAt (fun ξ : ℝ ↦ 2 - ξ - y) (-1) x :=
          (((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id' x)).sub_const y).congr_deriv
            (by ring)
        exact ((h2.const_mul (t / 4)).const_add 1).congr_deriv (by ring)
      have h3 : HasDerivAt (fun ξ : ℝ ↦ (1 + (t / 4) * (2 - ξ - y)) ^ (4 * β))
          ((-t / 4) * (4 * β) * (1 + (t / 4) * (2 - x - y)) ^ (4 * β - 1)) x :=
        h1.rpow_const (Or.inl hD_ne)
      exact h3.congr_deriv (by dsimp [D]; ring)
    have hd_all := (hasDerivAt_const x E).fun_div hd_den hpow_ne
    refine hd_all.congr_deriv ?_
    ring
  have hd_y : HasDerivAt (fun η : ℝ ↦ twoTypeSpecialGenFun β x η t)
      ((E * (-β * (1 - Real.exp (-t))) * D ^ (4 * β) -
        E * ((4 * β) * D ^ (4 * β - 1) * (-t / 4))) / (D ^ (4 * β)) ^ 2) y := by
    have hd_num : HasDerivAt (fun η : ℝ ↦ Real.exp (β * (1 - Real.exp (-t)) * (1 - η)))
        (E * (-β * (1 - Real.exp (-t)))) y := by
      have h1 : HasDerivAt (fun η : ℝ ↦ β * (1 - Real.exp (-t)) * (1 - η))
          (-β * (1 - Real.exp (-t))) y := by
        have h2 : HasDerivAt (fun η : ℝ ↦ 1 - η) (-1) y :=
          ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).congr_deriv (by ring)
        exact (h2.const_mul (β * (1 - Real.exp (-t)))).congr_deriv (by ring)
      simpa [E] using h1.exp
    have hd_den : HasDerivAt (fun η : ℝ ↦ (1 + (t / 4) * (2 - x - η)) ^ (4 * β))
        ((4 * β) * D ^ (4 * β - 1) * (-t / 4)) y := by
      have h1 : HasDerivAt (fun η : ℝ ↦ 1 + (t / 4) * (2 - x - η)) (-t / 4) y := by
        have h2 : HasDerivAt (fun η : ℝ ↦ 2 - x - η) (-1) y :=
          ((hasDerivAt_const y (2 - x)).sub (hasDerivAt_id' y)).congr_deriv (by ring)
        exact ((h2.const_mul (t / 4)).const_add 1).congr_deriv (by ring)
      have h3 : HasDerivAt (fun η : ℝ ↦ (1 + (t / 4) * (2 - x - η)) ^ (4 * β))
          ((-t / 4) * (4 * β) * (1 + (t / 4) * (2 - x - y)) ^ (4 * β - 1)) y :=
        h1.rpow_const (Or.inl hD_ne)
      exact h3.congr_deriv (by dsimp [D]; ring)
    exact hd_num.fun_div hd_den hpow_ne
  rw [hd_t.deriv, hd_x.deriv, hd_y.deriv]
  have hpow_rel : D ^ (4 * β) = D ^ (4 * β - 1) * D := by
    have : (4 * β : ℝ) = (4 * β - 1) + 1 := by ring
    conv_lhs => rw [this]
    rw [Real.rpow_add hpos, Real.rpow_one]
  dsimp [twoTypeSpecialGenFun, twoTypeU, twoTypeV, twoTypeW]
  change (E * (β * Real.exp (-t) * (1 - y)) * D ^ (4 * β) -
        E * ((4 * β) * D ^ (4 * β - 1) * ((2 - x - y) / 4))) / (D ^ (4 * β)) ^ 2 +
      (x * (1 - y) - 1 / 4 * (x - y) ^ 2) *
        (E * (β * t * D ^ (4 * β - 1)) / (D ^ (4 * β)) ^ 2) +
      1 * (y - 1) * ((E * (-β * (1 - Real.exp (-t))) * D ^ (4 * β) -
        E * ((4 * β) * D ^ (4 * β - 1) * (-t / 4))) / (D ^ (4 * β)) ^ 2) =
    β * (x - 1) * (E / D ^ (4 * β))
  rw [hpow_rel]
  have hD1_ne : D ^ (4 * β - 1) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  field_simp [hD1_ne, hD_ne]
  dsimp [D]
  ring

/-- Marginal progenitor cell distribution `\eqref{Pm-special}` (`main.tex:576-577`) for
$r = 1/4, \gamma = 1$:
$$P_m(t) = \frac{\Gamma(m + 4\beta)}{\Gamma(4\beta)\,\Gamma(m + 1)}
  \frac{1}{(1 + t/4)^{4\beta}} \left(\frac{t/4}{1 + t/4}\right)^m.$$ -/
noncomputable def twoTypeProgenitorProb (β : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (Real.Gamma ((m : ℝ) + 4 * β) / (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1))) *
    (1 / (1 + t / 4) ^ (4 * β)) * ((t / 4) / (1 + t / 4)) ^ m

/-- Explicit formula lemma for `twoTypeProgenitorProb`. -/
theorem twoTypeProgenitorProb_def (β : ℝ) (m : ℕ) (t : ℝ) :
    twoTypeProgenitorProb β m t =
      (Real.Gamma ((m : ℝ) + 4 * β) / (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1))) *
        (1 / (1 + t / 4) ^ (4 * β)) * ((t / 4) / (1 + t / 4)) ^ m := by
  rfl

/-- At $m = 0$, the progenitor extinction probability is $P_0(t) = (1 + t/4)^{-4\beta}$
(`main.tex:710`). -/
theorem twoTypeProgenitorProb_zero {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    twoTypeProgenitorProb β 0 t = 1 / (1 + t / 4) ^ (4 * β) := by
  have hΓ : Real.Gamma (4 * β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp [twoTypeProgenitorProb, Real.Gamma_one, hΓ]

/-- Exact equivalence (`main.tex:579-581`) between the progenitor marginal distribution
`\eqref{Pm-special}` and the single-type immigration branching distribution `\eqref{Pm:stem}`
under rescaled rate $4\beta$ and rescaled time $t / 4$:
`twoTypeProgenitorProb β m t = immigrationBranchingProb (4 * β) (m + 1) (t / 4)`. -/
theorem twoTypeProgenitorProb_eq_immigrationBranchingProb {β t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    twoTypeProgenitorProb β m t = immigrationBranchingProb (4 * β) (m + 1) (t / 4) := by
  have h1t : 0 < 1 + t / 4 := by linarith
  rw [twoTypeProgenitorProb_def, immigrationBranchingProb_succ]
  rw [div_pow, Real.rpow_add h1t, Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
  ring

/-- Progenitor generating function expansion (`main.tex:686-688`): setting $y = 1$ in
`\eqref{P-special}` yields $\sum_{m \ge 0} x^m P_m(t) = \mathcal{P}(x, 1, t)$ for
$\beta > 0$, $t \ge 0$, and $|(t/4)x| < 1 + t/4$. -/
theorem hasSum_twoTypeProgenitorProb_mul_pow {β t x : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (hx : |(t / 4) * x| < 1 + t / 4) :
    HasSum (fun m : ℕ ↦ x ^ m * twoTypeProgenitorProb β m t)
      (twoTypeSpecialGenFun β x 1 t) := by
  have h1t : 0 < 1 + t / 4 := by linarith
  have hsub : twoTypeSpecialGenFun β x 1 t = 1 / (1 + (t / 4) * (1 - x)) ^ (4 * β) := by
    dsimp [twoTypeSpecialGenFun]
    congr 1
    · simp
    · congr 1; ring
  rw [hsub]
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : (fun m : ℕ ↦ (0 : ℝ) ^ m * twoTypeProgenitorProb β m t) =
        fun m : ℕ ↦ if m = 0 then twoTypeProgenitorProb β 0 t else 0 := by
      ext m
      cases m <;> simp
    rw [h0, twoTypeProgenitorProb_zero hβ t]
    simpa using hasSum_single (0 : ℕ) (fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm)
  · have hsum := hasSum_immigrationBranchingProb_mul_pow (by positivity : 0 < 4 * β)
      (by positivity : 0 ≤ t / 4) hx
    have hmul := hsum.mul_left (x⁻¹)
    have hterm : (fun n : ℕ ↦
        x⁻¹ * (immigrationBranchingProb (4 * β) (n + 1) (t / 4) * x ^ (n + 1))) =
        fun m : ℕ ↦ x ^ m * twoTypeProgenitorProb β m t := by
      ext m
      rw [← twoTypeProgenitorProb_eq_immigrationBranchingProb ht m, pow_succ']
      field_simp [hx0]
    rw [hterm] at hmul
    convert hmul using 1
    have hden : 1 + t / 4 - (t / 4) * x = 1 + (t / 4) * (1 - x) := by ring
    rw [hden]
    field_simp [hx0]

/-- Marginal post-mitotic cell distribution `\eqref{Pn-special}` (`main.tex:699`) for
$r = 1/4, \gamma = 1$:
$$\Pi_n(t) = e^{\beta(1 - e^{-t})} \sum_{k = 0}^n
  \frac{[-\beta(1 - e^{-t})]^k}{k!}\,P_{n - k}(t).$$ -/
noncomputable def twoTypePostMitoticProb (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (β * (1 - Real.exp (-t))) *
    ∑ k ∈ Finset.range (n + 1),
      ((-β * (1 - Real.exp (-t))) ^ k / (k.factorial : ℝ)) * twoTypeProgenitorProb β (n - k) t

/-- Explicit formula lemma for `twoTypePostMitoticProb`. -/
theorem twoTypePostMitoticProb_def (β : ℝ) (n : ℕ) (t : ℝ) :
    twoTypePostMitoticProb β n t =
      Real.exp (β * (1 - Real.exp (-t))) *
        ∑ k ∈ Finset.range (n + 1),
          ((-β * (1 - Real.exp (-t))) ^ k / (k.factorial : ℝ)) *
            twoTypeProgenitorProb β (n - k) t := by
  rfl

/-- Post-mitotic generating function expansion `\eqref{gener-P}` (`main.tex:692`): setting $x = 1$
in `\eqref{P-special}` yields $\sum_{n \ge 0} y^n \Pi_n(t) = \mathcal{P}(1, y, t)$ for
$\beta > 0$, $t \ge 0$, and $|(t/4)y| < 1 + t/4$. -/
theorem hasSum_twoTypePostMitoticProb_mul_pow {β t y : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (hy : |(t / 4) * y| < 1 + t / 4) :
    HasSum (fun n : ℕ ↦ y ^ n * twoTypePostMitoticProb β n t)
      (twoTypeSpecialGenFun β 1 y t) := by
  let a : ℝ := -β * (1 - Real.exp (-t))
  let f : ℕ → ℝ := fun k ↦ (a ^ k / (k.factorial : ℝ)) * y ^ k
  let g : ℕ → ℝ := fun m ↦ y ^ m * twoTypeProgenitorProb β m t
  have hf_sum : HasSum f (Real.exp (a * y)) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (a * y)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    refine hexp.congr_fun fun k ↦ ?_
    dsimp only [f]
    ring_nf
  have hf_norm : Summable (fun k : ℕ ↦ ‖f k‖) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (|a * y|)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hexp.summable
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_pow,
      abs_mul a y, mul_pow]
    exact le_of_eq (by ring)
  have hg_sum : HasSum g (twoTypeSpecialGenFun β y 1 t) :=
    hasSum_twoTypeProgenitorProb_mul_pow hβ ht hy
  have hg_norm : Summable (fun m : ℕ ↦ ‖g m‖) := by
    have habs : |(t / 4) * abs y| < 1 + t / 4 := by
      simpa [abs_mul] using hy
    have hsum_abs := hasSum_twoTypeProgenitorProb_mul_pow hβ ht habs
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_abs.summable
    dsimp [g]
    rw [abs_mul, abs_pow]
    have hnonneg : 0 ≤ twoTypeProgenitorProb β m t := by
      rw [twoTypeProgenitorProb_def]
      have h1t : 0 < 1 + t / 4 := by linarith
      have hΓ1 : 0 < Real.Gamma ((m : ℝ) + 4 * β) := Real.Gamma_pos_of_pos (by positivity)
      have hΓ2 : 0 < Real.Gamma (4 * β) := Real.Gamma_pos_of_pos (by positivity)
      have hΓ3 : 0 < Real.Gamma ((m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    rw [abs_of_nonneg hnonneg]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq] at hcauchy
  have hscaled := hcauchy.mul_left (Real.exp (β * (1 - Real.exp (-t))))
  have hterm : (fun n : ℕ ↦
      Real.exp (β * (1 - Real.exp (-t))) *
        ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) =
      fun n : ℕ ↦ y ^ n * twoTypePostMitoticProb β n t := by
    ext n
    dsimp [f, g, twoTypePostMitoticProb, a]
    have hsum_eq : (∑ k ∈ Finset.range (n + 1),
          y ^ n * (((-β * (1 - Real.exp (-t))) ^ k / (k.factorial : ℝ)) *
            twoTypeProgenitorProb β (n - k) t)) =
        ∑ k ∈ Finset.range (n + 1),
          ((-β * (1 - Real.exp (-t))) ^ k / (k.factorial : ℝ) * y ^ k) *
            (y ^ (n - k) * twoTypeProgenitorProb β (n - k) t) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : y ^ n = y ^ k * y ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      rw [hpow]
      ring
    rw [← hsum_eq, ← Finset.mul_sum]
    ring
  rw [hterm] at hscaled
  convert hscaled using 1
  dsimp only [twoTypeSpecialGenFun, a]
  simp only [sub_self, mul_zero, Real.exp_zero]
  rw [← mul_assoc, ← Real.exp_add]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  · congr 1
    ring
  · rw [one_div]
    congr 2
    ring

/-- Empty-system probability `\eqref{P00}` (`main.tex:707`) for $r = 1/4, \gamma = 1$:
$$P_{0,0}(t) = \mathcal{P}(0, 0, t) = \frac{e^{\beta(1 - e^{-t})}}{(1 + t/2)^{4\beta}}.$$ -/
noncomputable def twoTypeEmptyProb (β t : ℝ) : ℝ :=
  Real.exp (β * (1 - Real.exp (-t))) / (1 + t / 2) ^ (4 * β)

/-- Explicit formula lemma for `twoTypeEmptyProb`. -/
theorem twoTypeEmptyProb_def (β t : ℝ) :
    twoTypeEmptyProb β t =
      Real.exp (β * (1 - Real.exp (-t))) / (1 + t / 2) ^ (4 * β) := by
  rfl

/-- Evaluation $\mathcal{P}(0, 0, t) = P_{0,0}(t)$ (`main.tex:707`). -/
theorem twoTypeSpecialGenFun_zero_zero (β t : ℝ) :
    twoTypeSpecialGenFun β 0 0 t = twoTypeEmptyProb β t := by
  dsimp [twoTypeSpecialGenFun, twoTypeEmptyProb]
  congr 1
  · congr 1; ring
  · congr 2; ring

/-- Strict inequality $P_{0,0}(t) < P_0(t)$ (`main.tex:712`) between the empty-system probability
$P_{0,0}(t)$ and the progenitor-free probability $P_0(t) = (1 + t/4)^{-4\beta}$ for all
$\beta > 0$ and $t > 0$. -/
theorem twoTypeEmptyProb_lt_progenitorZero {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    twoTypeEmptyProb β t < twoTypeProgenitorProb β 0 t := by
  rw [twoTypeEmptyProb_def, twoTypeProgenitorProb_zero hβ t]
  have h1t4 : 0 < 1 + t / 4 := by linarith
  have h1t2 : 0 < 1 + t / 2 := by linarith
  rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos h1t2 _) (Real.rpow_pos_of_pos h1t4 _), one_mul]
  let g : ℝ → ℝ := fun τ : ℝ ↦
    Real.log (1 + τ / 2) - Real.log (1 + τ / 4) - (1 - Real.exp (-τ)) / 4
  have hg_deriv : ∀ τ : ℝ, 0 ≤ τ →
      HasDerivAt g (1 / (2 + τ) - 1 / (4 + τ) - Real.exp (-τ) / 4) τ := by
    intro τ hτ
    have h2 : 0 < 1 + τ / 2 := by linarith
    have h4 : 0 < 1 + τ / 4 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s / 2)) (1 / (2 + τ)) τ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s / 2) (1 / 2) τ := by
        simpa using ((hasDerivAt_id' τ).div_const 2).const_add 1
      refine ((Real.hasDerivAt_log h2.ne').comp τ hlin).congr_deriv ?_
      field_simp [h2.ne']
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s / 4)) (1 / (4 + τ)) τ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s / 4) (1 / 4) τ := by
        simpa using ((hasDerivAt_id' τ).div_const 4).const_add 1
      refine ((Real.hasDerivAt_log h4.ne').comp τ hlin).congr_deriv ?_
      field_simp [h4.ne']
    have hd3 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-s)) / 4) (Real.exp (-τ) / 4) τ := by
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
        simpa using (hasDerivAt_id' τ).neg.exp
      simpa using ((he.const_sub 1).div_const 4).congr_deriv (by ring)
    exact (hd1.sub hd2).sub hd3
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    fun τ hτ ↦ (hg_deriv τ hτ.1).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun τ : ℝ ↦ 1 / (2 + τ) - 1 / (4 + τ) - Real.exp (-τ) / 4) ht hg_cont
    (fun τ hτ ↦ hg_deriv τ hτ.1.le)
  have hc_pos : 0 < c := hc.1
  have hderiv_pos : 0 < 1 / (2 + c) - 1 / (4 + c) - Real.exp (-c) / 4 := by
    have h2c : 0 < 2 + c := by linarith
    have h4c : 0 < 4 + c := by linarith
    have hexp_c : 0 < Real.exp c := Real.exp_pos c
    have hexp_inv : Real.exp (-c) = (Real.exp c)⁻¹ := Real.exp_neg c
    have htaylor : 1 + c + c ^ 2 / 2 ≤ Real.exp c := by
      have hsum := Real.sum_le_exp_of_nonneg hc_pos.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      linarith
    have hquad : (2 + c) * (4 + c) < 8 * Real.exp c := by nlinarith
    rw [hexp_inv]
    have hcommon : 1 / (2 + c) - 1 / (4 + c) - (Real.exp c)⁻¹ / 4 =
        (8 * Real.exp c - (2 + c) * (4 + c)) / (4 * (2 + c) * (4 + c) * Real.exp c) := by
      field_simp [h2c.ne', h4c.ne', hexp_c.ne']
      ring
    rw [hcommon]
    exact div_pos (by linarith) (by positivity)
  have hg0 : g 0 = 0 := by simp [g]
  have hgt_pos : 0 < g t := by
    rw [sub_zero] at hslope
    have hgt : g t = (1 / (2 + c) - 1 / (4 + c) - Real.exp (-c) / 4) * t := by
      have h1 := (div_eq_iff ht.ne').mp hslope.symm
      linarith [hg0]
    rw [hgt]
    exact mul_pos hderiv_pos ht
  have hlog_ineq : (1 - Real.exp (-t)) / 4 + Real.log (1 + t / 4) < Real.log (1 + t / 2) := by
    dsimp [g] at hgt_pos
    linarith
  have hmul_ineq : Real.exp ((1 - Real.exp (-t)) / 4) * (1 + t / 4) < 1 + t / 2 := by
    have hexp := Real.exp_lt_exp.mpr hlog_ineq
    rw [Real.exp_add, Real.exp_log h1t4, Real.exp_log h1t2] at hexp
    exact hexp
  have hrpow := Real.rpow_lt_rpow (by positivity) hmul_ineq (by positivity : 0 < 4 * β)
  rw [Real.mul_rpow (Real.exp_nonneg _) h1t4.le, ← Real.exp_mul] at hrpow
  have hexp_arg : ((1 - Real.exp (-t)) / 4) * (4 * β) = β * (1 - Real.exp (-t)) := by ring
  rwa [hexp_arg] at hrpow

/-- Asymptotic amplitude ratio between the empty-system probability `\eqref{P00}` and the
progenitor-free probability $P_0(t)$ (`main.tex:709-712`): for $\beta > 0$,
$$\frac{P_{0,0}(t)}{P_0(t)} \longrightarrow \frac{e^\beta}{2^{4\beta}}
  \qquad (t \to \infty).$$ -/
theorem tendsto_twoTypeEmptyProb_div_progenitorZero {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun t : ℝ ↦ twoTypeEmptyProb β t / twoTypeProgenitorProb β 0 t)
      Filter.atTop (nhds (Real.exp β / (2 : ℝ) ^ (4 * β))) := by
  have hexp_lim : Filter.Tendsto (fun t : ℝ ↦ Real.exp (β * (1 - Real.exp (-t))))
      Filter.atTop (nhds (Real.exp β)) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ β * (1 - Real.exp (-t))) Filter.atTop (nhds β) := by
      simpa using (tendsto_const_nhds (x := β)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero)
    exact (Real.continuous_exp.tendsto β).comp h1
  have hratio_lim : Filter.Tendsto (fun t : ℝ ↦ (1 + t / 4) / (1 + t / 2))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hnum : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ + 1 / 4) Filter.atTop (nhds (1 / 4 : ℝ)) := by
      simpa using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 / 4 : ℝ)))
    have hden : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ + 1 / 2) Filter.atTop (nhds (1 / 2 : ℝ)) := by
      simpa using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    have hquot : Filter.Tendsto (fun t : ℝ ↦ (t⁻¹ + 1 / 4) / (t⁻¹ + 1 / 2))
        Filter.atTop (nhds ((1 / 4 : ℝ) / (1 / 2))) :=
      hnum.div hden (by norm_num)
    rw [show ((1 / 4 : ℝ) / (1 / 2)) = 1 / 2 by norm_num] at hquot
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have h1t2 : 1 + t / 2 ≠ 0 := by positivity
    field_simp [ht.ne', h1t2]
  have hrpow_lim : Filter.Tendsto (fun t : ℝ ↦ ((1 + t / 4) / (1 + t / 2)) ^ (4 * β))
      Filter.atTop (nhds (1 / (2 : ℝ) ^ (4 * β))) := by
    have hpow := hratio_lim.rpow_const (p := 4 * β) (Or.inl (by norm_num))
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← one_div] at hpow
    exact hpow
  have hprod : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (β * (1 - Real.exp (-t))) * ((1 + t / 4) / (1 + t / 2)) ^ (4 * β))
      Filter.atTop (nhds (Real.exp β / (2 : ℝ) ^ (4 * β))) := by
    have hmul := hexp_lim.mul hrpow_lim
    rwa [mul_one_div] at hmul
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have h1t4 : 0 < 1 + t / 4 := by linarith
  have h1t2 : 0 < 1 + t / 2 := by linarith
  rw [twoTypeEmptyProb_def, twoTypeProgenitorProb_zero hβ t, Real.div_rpow h1t4.le h1t2.le]
  have hp4 : (1 + t / 4) ^ (4 * β) ≠ 0 := (Real.rpow_pos_of_pos h1t4 _).ne'
  have hp2 : (1 + t / 2) ^ (4 * β) ≠ 0 := (Real.rpow_pos_of_pos h1t2 _).ne'
  field_simp [hp4, hp2]

/-- Joint probability `\eqref{Pm0-special}` (`main.tex:584-585`) of having $m$ progenitor cells and
zero post-mitotic cells for $r = 1/4, \gamma = 1$:
$$P_{m,0}(t) = \frac{\Gamma(m + 4\beta)}{\Gamma(4\beta)\,\Gamma(m + 1)}
  \frac{e^{\beta(1 - e^{-t})}}{(1 + t/2)^{4\beta}} \left(\frac{t/4}{1 + t/2}\right)^m.$$ -/
noncomputable def twoTypeProgenitorOnlyProb (β : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (Real.Gamma ((m : ℝ) + 4 * β) / (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1))) *
    (Real.exp (β * (1 - Real.exp (-t))) / (1 + t / 2) ^ (4 * β)) *
    ((t / 4) / (1 + t / 2)) ^ m

/-- Explicit formula lemma for `twoTypeProgenitorOnlyProb`. -/
theorem twoTypeProgenitorOnlyProb_def (β : ℝ) (m : ℕ) (t : ℝ) :
    twoTypeProgenitorOnlyProb β m t =
      (Real.Gamma ((m : ℝ) + 4 * β) / (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1))) *
        (Real.exp (β * (1 - Real.exp (-t))) / (1 + t / 2) ^ (4 * β)) *
        ((t / 4) / (1 + t / 2)) ^ m := by
  rfl

/-- At $m = 0$, `twoTypeProgenitorOnlyProb β 0 t` reduces to `twoTypeEmptyProb β t`
(`\eqref{P00}`, `main.tex:707`). -/
theorem twoTypeProgenitorOnlyProb_zero {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    twoTypeProgenitorOnlyProb β 0 t = twoTypeEmptyProb β t := by
  have hΓ : Real.Gamma (4 * β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp [twoTypeProgenitorOnlyProb, twoTypeEmptyProb, Real.Gamma_one, hΓ]

/-- Generating function expansion `\eqref{P-special-y=0}` (`main.tex:715-716`): setting $y = 0$
in `\eqref{P-special}` yields $\sum_{m \ge 0} x^m P_{m,0}(t) = \mathcal{P}(x, 0, t)$ for
$\beta > 0$, $t \ge 0$, and $|(t/4)x| < 1 + t/2$. -/
theorem hasSum_twoTypeProgenitorOnlyProb_mul_pow {β t x : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (hx : |(t / 4) * x| < 1 + t / 2) :
    HasSum (fun m : ℕ ↦ x ^ m * twoTypeProgenitorOnlyProb β m t)
      (twoTypeSpecialGenFun β x 0 t) := by
  have hx' : |((2 * t) / 4) * (x / 2)| < 1 + (2 * t) / 4 := by
    have h1 : ((2 * t) / 4) * (x / 2) = (t / 4) * x := by ring
    have h2 : 1 + (2 * t) / 4 = 1 + t / 2 := by ring
    rw [h1, h2]
    exact hx
  have hbase := hasSum_twoTypeProgenitorProb_mul_pow hβ (by linarith : 0 ≤ 2 * t) hx'
  have hscaled := hbase.mul_left (Real.exp (β * (1 - Real.exp (-t))))
  have hterm : (fun m : ℕ ↦
      Real.exp (β * (1 - Real.exp (-t))) *
        ((x / 2) ^ m * twoTypeProgenitorProb β m (2 * t))) =
      fun m : ℕ ↦ x ^ m * twoTypeProgenitorOnlyProb β m t := by
    ext m
    dsimp [twoTypeProgenitorProb, twoTypeProgenitorOnlyProb]
    have h2t : 1 + (2 * t) / 4 = 1 + t / 2 := by ring
    rw [h2t]
    have hpow : (x / 2) ^ m * (((2 * t) / 4) / (1 + t / 2)) ^ m =
        x ^ m * ((t / 4) / (1 + t / 2)) ^ m := by
      simp only [div_pow, mul_pow]
      have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp [h2m]
    calc Real.exp (β * (1 - Real.exp (-t))) *
          ((x / 2) ^ m * (Real.Gamma ((m : ℝ) + 4 * β) /
            (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1)) *
            (1 / (1 + t / 2) ^ (4 * β)) * (((2 * t) / 4) / (1 + t / 2)) ^ m))
      _ = (Real.Gamma ((m : ℝ) + 4 * β) /
            (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1))) *
          (Real.exp (β * (1 - Real.exp (-t))) / (1 + t / 2) ^ (4 * β)) *
          ((x / 2) ^ m * (((2 * t) / 4) / (1 + t / 2)) ^ m) := by ring
      _ = (Real.Gamma ((m : ℝ) + 4 * β) /
            (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1))) *
          (Real.exp (β * (1 - Real.exp (-t))) / (1 + t / 2) ^ (4 * β)) *
          (x ^ m * ((t / 4) / (1 + t / 2)) ^ m) := by rw [hpow]
      _ = x ^ m * ((Real.Gamma ((m : ℝ) + 4 * β) /
            (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1))) *
          (Real.exp (β * (1 - Real.exp (-t))) / (1 + t / 2) ^ (4 * β)) *
          ((t / 4) / (1 + t / 2)) ^ m) := by ring
  rw [hterm] at hscaled
  convert hscaled using 1
  dsimp only [twoTypeSpecialGenFun]
  simp only [sub_self, mul_zero, Real.exp_zero]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  · congr 1
    ring
  · rw [one_div]
    congr 2
    ring

end Papers.arxiv_2101_04498

end
