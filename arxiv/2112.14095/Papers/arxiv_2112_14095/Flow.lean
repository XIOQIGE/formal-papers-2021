module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos Cantero, Joan Orobitg,
   "Skeleton for the one-dimensional aggregation equation", arXiv:2112.14095v2,
   https://arxiv.org/abs/2112.14095v2. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Straight-Line Flow and Patch Evolution for the 1D Aggregation Equation

This module formalizes the one-dimensional aggregation equation with Newtonian interaction
kernel $K(x) = -N_x(x) = -\frac{1}{2}\mathrm{sign}(x)$, the patch velocity field $v_0$,
the straight-line characteristic flow $X(\alpha, t) = \alpha + v_0(\alpha)t$ for $0 \le t < 1$,
velocity invariance along particle trajectories, mass conservation, the weak continuity
equation, and weak convergence of the evolving patch measures $\mu_t$ to the pushforward measure
$(X_1)_{\#}\mu_0$ as $t \to 1^-$.

## Main declarations

- `Papers.arxiv_2112_14095.interactionKernel`: the 1D Newtonian gradient kernel
  $K(x) = -N_x(x)$.
- `Papers.arxiv_2112_14095.initialVelocity`: the velocity field
  $v_0(x) = \frac{1}{2}(|\Omega_0 \cap (x, \infty)| - |\Omega_0 \cap (-\infty, x)|)$.
- `Papers.arxiv_2112_14095.flowMap`, `Papers.arxiv_2112_14095.flowHomeomorph`: the
  characteristic trajectory map $X(\alpha, t) = \alpha + v_0(\alpha)t$ and its homeomorphism
  $\mathbb{R} \simeq_t \mathbb{R}$ for $0 \le t < 1$.
- `Papers.arxiv_2112_14095.limitFlowMap`, `Papers.arxiv_2112_14095.skeleton`: the blow-up
  limit map $X_1(\alpha) = \alpha + v_0(\alpha)$ and skeleton $\Omega_1 = X_1(\Omega_0)$.
- `Papers.arxiv_2112_14095.patchSet`, `Papers.arxiv_2112_14095.patchDensity`,
  `Papers.arxiv_2112_14095.patchVelocity`: the evolving patch $\Omega_t = X(\Omega_0, t)$,
  density $\rho(\cdot, t) = (1-t)^{-1}\chi_{\Omega_t}$, and velocity $v(\cdot, t)$.
- `Papers.arxiv_2112_14095.evolvingFiniteMeasure`,
  `Papers.arxiv_2112_14095.limitFiniteMeasure`: the evolving finite measures $\mu_t$ and
  limit finite measure $(X_1)_{\#}\mu_0$.
- `Papers.arxiv_2112_14095.tendsto_evolvingFiniteMeasure`: weak convergence
  $\mu_t \overset{w}{\longrightarrow} (X_1)_{\#}\mu_0$ as $t \to 1^-$.

## Source correspondence

- Section 1 (`\eqref{jc100502}`–`\eqref{patchsolution}`): `interactionKernel`,
  `initialVelocity`, `flowMap`, `patchSet`, `patchDensity`, `patchVelocity`,
  `patchDensity_mass`, `hasDerivAt_flowMap_time`, `weak_continuity_equation`.
- Section 2 (`\eqref{1dimagg}`–`\eqref{eq1}`): `hasDerivAt_flowMap_space`,
  `patchVelocity_flowMap`, `initialVelocity_eq_sub_on_Ioo`.
- Section 3 (`\eqref{3.2}`): `initialVelocity_eq_on_Icc`,
  `evolvingFiniteMeasure_toMeasure_eq_map`, `tendsto_evolvingFiniteMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2112_14095

open MeasureTheory Set Filter Topology

/-- The one-dimensional Newtonian interaction kernel
$K(x) = -N_x(x) = -\frac{1}{2}\mathrm{sign}(x)$, equal to $1/2$ for $x < 0$ and $-1/2$ for
$x \ge 0$. -/
noncomputable def interactionKernel (x : ℝ) : ℝ :=
  if x < 0 then 1 / 2 else -1 / 2

/-- Unfolding lemma for `interactionKernel`. -/
theorem interactionKernel_def (x : ℝ) :
    interactionKernel x = if x < 0 then 1 / 2 else -1 / 2 := rfl

@[simp]
theorem interactionKernel_of_neg {x : ℝ} (hx : x < 0) :
    interactionKernel x = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ (h hx).elim

@[simp]
theorem interactionKernel_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    interactionKernel x = -1 / 2 := ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx h).elim

/-- The initial velocity field induced by a patch $\Omega_0 \subseteq \mathbb{R}$:
$v_0(x) = \frac{1}{2}(|\Omega_0 \cap (x, \infty)| - |\Omega_0 \cap (-\infty, x)|)$. -/
noncomputable def initialVelocity (Ω₀ : Set ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (volume.real (Ω₀ ∩ Ioi x) - volume.real (Ω₀ ∩ Iio x))

/-- Unfolding lemma for `initialVelocity`. -/
theorem initialVelocity_def (Ω₀ : Set ℝ) (x : ℝ) :
    initialVelocity Ω₀ x =
      (1 / 2 : ℝ) * (volume.real (Ω₀ ∩ Ioi x) - volume.real (Ω₀ ∩ Iio x)) := rfl

private lemma measureReal_sdiff_singleton (x : ℝ) (s : Set ℝ) :
    volume.real (s \ {x}) = volume.real s := by
  simp only [measureReal_def, measure_sdiff_null (measure_singleton x)]

/-- Convolution formula $v_0(x) = \int_{\mathbb{R}} K(x - y)\chi_{\Omega_0}(y)\,\mathrm{d}y$
for any measurable set $\Omega_0 \subseteq \mathbb{R}$ of finite Lebesgue measure. -/
theorem initialVelocity_eq_integral_kernel {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) (x : ℝ) :
    initialVelocity Ω₀ x = ∫ y, interactionKernel (x - y) * Ω₀.indicator (1 : ℝ → ℝ) y := by
  have hfin_Ioi : volume (Ω₀ ∩ Ioi x) ≠ ⊤ :=
    ne_top_of_le_ne_top hΩ₀_fin (measure_mono inter_subset_left)
  have hfin_Iio : volume (Ω₀ ∩ Iio x) ≠ ⊤ :=
    ne_top_of_le_ne_top hΩ₀_fin (measure_mono inter_subset_left)
  have h1 : IntegrableOn (fun y : ℝ ↦ if x < y then (1 / 2 : ℝ) else -1 / 2) (Ω₀ ∩ Ioi x) := by
    refine (integrableOn_const hfin_Ioi (C := (1 / 2 : ℝ))).congr_fun (fun y hy ↦ ?_)
      (hΩ₀_meas.inter measurableSet_Ioi)
    exact (ite_eq_left_iff.mpr fun h ↦ (h hy.2).elim).symm
  have h2 : IntegrableOn (fun y : ℝ ↦ if x < y then (1 / 2 : ℝ) else -1 / 2) (Ω₀ ∩ Iio x) := by
    refine (integrableOn_const hfin_Iio (C := (-1 / 2 : ℝ))).congr_fun (fun y hy ↦ ?_)
      (hΩ₀_meas.inter measurableSet_Iio)
    exact (ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy.2.le h).elim).symm
  have hdisj : Disjoint (Ω₀ ∩ Ioi x) (Ω₀ ∩ Iio x) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    exact not_lt.mpr hy1.2.le hy2.2
  have hunion : (Ω₀ ∩ Ioi x) ∪ (Ω₀ ∩ Iio x) = Ω₀ \ {x} := by
    ext y
    simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iio, Set.mem_sdiff]
    constructor
    · rintro (⟨hy, hgt⟩ | ⟨hy, hlt⟩)
      · exact ⟨hy, hgt.ne'⟩
      · exact ⟨hy, hlt.ne⟩
    · rintro ⟨hy, hne⟩
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact Or.inl ⟨hy, hlt⟩
      · exact (hne rfl).elim
      · exact Or.inr ⟨hy, hgt⟩
  have hae : (fun y ↦ interactionKernel (x - y) * Ω₀.indicator (1 : ℝ → ℝ) y) =ᵐ[volume]
      ((Ω₀ ∩ Ioi x) ∪ (Ω₀ ∩ Iio x)).indicator
        (fun y ↦ if x < y then (1 / 2 : ℝ) else -1 / 2) := by
    rw [hunion]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
    simp only [mem_compl_iff, mem_singleton_iff] at hy
    by_cases hyΩ : y ∈ Ω₀
    · have hy_mem : y ∈ Ω₀ \ {x} := ⟨hyΩ, hy⟩
      simp only [hyΩ, hy_mem, indicator_of_mem, Pi.one_apply, mul_one]
      by_cases hxy : x < y
      · simp [sub_neg.mpr hxy, ite_eq_left_iff.mpr fun h ↦ (h hxy).elim]
      · have hyx : y < x := lt_of_le_of_ne (not_lt.mp hxy) hy
        rw [interactionKernel_of_nonneg (sub_nonneg.mpr hyx.le)]
        exact (ite_eq_right_iff.mpr fun h ↦ (hxy h).elim).symm
    · simp [hyΩ]
  rw [initialVelocity_def, integral_congr_ae hae,
    integral_indicator
      ((hΩ₀_meas.inter measurableSet_Ioi).union (hΩ₀_meas.inter measurableSet_Iio)),
    setIntegral_union hdisj (hΩ₀_meas.inter measurableSet_Iio) h1 h2]
  have hint1 : ∫ y in Ω₀ ∩ Ioi x, (if x < y then (1 / 2 : ℝ) else -1 / 2) =
      (1 / 2 : ℝ) * volume.real (Ω₀ ∩ Ioi x) := by
    have hcongr : EqOn (fun y ↦ if x < y then (1 / 2 : ℝ) else -1 / 2)
        (fun _ ↦ (1 / 2 : ℝ)) (Ω₀ ∩ Ioi x) :=
      fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ (h hy.2).elim
    rw [setIntegral_congr_fun (hΩ₀_meas.inter measurableSet_Ioi) hcongr,
      setIntegral_const, smul_eq_mul, mul_comm]
  have hint2 : ∫ y in Ω₀ ∩ Iio x, (if x < y then (1 / 2 : ℝ) else -1 / 2) =
      (-1 / 2 : ℝ) * volume.real (Ω₀ ∩ Iio x) := by
    have hcongr : EqOn (fun y ↦ if x < y then (1 / 2 : ℝ) else -1 / 2)
        (fun _ ↦ (-1 / 2 : ℝ)) (Ω₀ ∩ Iio x) :=
      fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy.2.le h).elim
    rw [setIntegral_congr_fun (hΩ₀_meas.inter measurableSet_Iio) hcongr,
      setIntegral_const, smul_eq_mul, mul_comm]
  rw [hint1, hint2]
  ring

/-- Difference formula $v_0(x) - v_0(y) = |\Omega_0 \cap (x, y]|$ for $x \le y$. -/
theorem initialVelocity_sub_eq {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {x y : ℝ} (hxy : x ≤ y) :
    initialVelocity Ω₀ x - initialVelocity Ω₀ y = volume.real (Ω₀ ∩ Ioc x y) := by
  have hsplit1 : Ω₀ ∩ Ioi x = (Ω₀ ∩ Ioc x y) ∪ (Ω₀ ∩ Ioi y) := by
    ext z
    simp only [mem_inter_iff, mem_Ioi, mem_union, mem_Ioc]
    constructor
    · rintro ⟨hz, hxz⟩
      by_cases hzy : z ≤ y
      · exact Or.inl ⟨hz, hxz, hzy⟩
      · exact Or.inr ⟨hz, not_le.mp hzy⟩
    · rintro (⟨hz, hxz, _⟩ | ⟨hz, hyz⟩)
      · exact ⟨hz, hxz⟩
      · exact ⟨hz, hxy.trans_lt hyz⟩
  have hdisj1 : Disjoint (Ω₀ ∩ Ioc x y) (Ω₀ ∩ Ioi y) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact not_lt.mpr hz1.2.2 hz2.2
  have hsplit2 : Ω₀ ∩ Iio y = (Ω₀ ∩ Iio x) ∪ (Ω₀ ∩ Ico x y) := by
    ext z
    simp only [mem_inter_iff, mem_Iio, mem_union, mem_Ico]
    constructor
    · rintro ⟨hz, hzy⟩
      by_cases hzx : z < x
      · exact Or.inl ⟨hz, hzx⟩
      · exact Or.inr ⟨hz, not_lt.mp hzx, hzy⟩
    · rintro (⟨hz, hzx⟩ | ⟨hz, _, hzy⟩)
      · exact ⟨hz, hzx.trans_le hxy⟩
      · exact ⟨hz, hzy⟩
  have hdisj2 : Disjoint (Ω₀ ∩ Iio x) (Ω₀ ∩ Ico x y) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact not_le.mpr hz1.2 hz2.2.1
  have hm1 : volume.real (Ω₀ ∩ Ioi x) =
      volume.real (Ω₀ ∩ Ioc x y) + volume.real (Ω₀ ∩ Ioi y) := by
    rw [hsplit1, measureReal_union hdisj1 (hΩ₀_meas.inter measurableSet_Ioi)]
  have hm2 : volume.real (Ω₀ ∩ Iio y) =
      volume.real (Ω₀ ∩ Iio x) + volume.real (Ω₀ ∩ Ico x y) := by
    rw [hsplit2, measureReal_union hdisj2 (hΩ₀_meas.inter measurableSet_Ico)]
  have hIoc_Ico : volume.real (Ω₀ ∩ Ico x y) = volume.real (Ω₀ ∩ Ioc x y) := by
    rcases eq_or_lt_of_le hxy with rfl | _
    · simp
    · have h1 : (Ω₀ ∩ Ico x y) \ {x} = Ω₀ ∩ Ioo x y := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioo]
        constructor
        · rintro ⟨⟨hz, hxz, hzy⟩, hne⟩; exact ⟨hz, lt_of_le_of_ne hxz (Ne.symm hne), hzy⟩
        · rintro ⟨hz, hxz, hzy⟩; exact ⟨⟨hz, hxz.le, hzy⟩, hxz.ne'⟩
      have h2 : (Ω₀ ∩ Ioc x y) \ {y} = Ω₀ ∩ Ioo x y := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioo]
        constructor
        · rintro ⟨⟨hz, hxz, hzy⟩, hne⟩; exact ⟨hz, hxz, lt_of_le_of_ne hzy hne⟩
        · rintro ⟨hz, hxz, hzy⟩; exact ⟨⟨hz, hxz, hzy.le⟩, hzy.ne⟩
      rw [← measureReal_sdiff_singleton x (Ω₀ ∩ Ico x y), h1,
        ← measureReal_sdiff_singleton y (Ω₀ ∩ Ioc x y), h2]
  rw [initialVelocity_def, initialVelocity_def, hm1, hm2, hIoc_Ico]
  ring

/-- The velocity field $v_0$ is antitone on $\mathbb{R}$. -/
theorem initialVelocity_antitone {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) : Antitone (initialVelocity Ω₀) := by
  intro x y hxy
  have h := initialVelocity_sub_eq hΩ₀_meas hΩ₀_fin hxy
  linarith [measureReal_nonneg (μ := volume) (s := Ω₀ ∩ Ioc x y)]

/-- Continuity of the initial velocity field $v_0$ on $\mathbb{R}$. -/
theorem initialVelocity_continuous {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) : Continuous (initialVelocity Ω₀) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with hxy | hyx
  · have hd := initialVelocity_sub_eq hΩ₀_meas hΩ₀_fin hxy
    have hnonneg : 0 ≤ volume.real (Ω₀ ∩ Ioc x y) := measureReal_nonneg
    have hle : volume.real (Ω₀ ∩ Ioc x y) ≤ y - x :=
      (measureReal_mono inter_subset_right measure_Ioc_lt_top.ne).trans_eq
        (Real.volume_real_Ioc_of_le hxy)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hy
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have hd := initialVelocity_sub_eq hΩ₀_meas hΩ₀_fin hyx
    have hnonneg : 0 ≤ volume.real (Ω₀ ∩ Ioc y x) := measureReal_nonneg
    have hle : volume.real (Ω₀ ∩ Ioc y x) ≤ x - y :=
      (measureReal_mono inter_subset_right measure_Ioc_lt_top.ne).trans_eq
        (Real.volume_real_Ioc_of_le hyx)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hy
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Uniform upper bound $|v_0(x)| \le \frac{1}{2}|\Omega_0|$ for all $x \in \mathbb{R}$. -/
theorem abs_initialVelocity_le {Ω₀ : Set ℝ} (hΩ₀_fin : volume Ω₀ ≠ ⊤) (x : ℝ) :
    |initialVelocity Ω₀ x| ≤ (1 / 2 : ℝ) * volume.real Ω₀ := by
  have h1 : 0 ≤ volume.real (Ω₀ ∩ Ioi x) := measureReal_nonneg
  have h2 : 0 ≤ volume.real (Ω₀ ∩ Iio x) := measureReal_nonneg
  have h1le : volume.real (Ω₀ ∩ Ioi x) ≤ volume.real Ω₀ :=
    measureReal_mono inter_subset_left hΩ₀_fin
  have h2le : volume.real (Ω₀ ∩ Iio x) ≤ volume.real Ω₀ :=
    measureReal_mono inter_subset_left hΩ₀_fin
  rw [initialVelocity_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2), abs_le]
  constructor <;> linarith

/-- On any open interval $(\alpha, \beta) \subseteq \Omega_0$, the velocity field is affine with
slope $-1$: $v_0(x) = v_0(\alpha) - (x - \alpha)$ for all $x \in [\alpha, \beta]$. -/
theorem initialVelocity_eq_sub_on_Ioo {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {α β : ℝ} (hsub : Ioo α β ⊆ Ω₀) {x : ℝ}
    (hx : x ∈ Icc α β) :
    initialVelocity Ω₀ x = initialVelocity Ω₀ α - (x - α) := by
  have h1 := initialVelocity_sub_eq hΩ₀_meas hΩ₀_fin hx.1
  have hdiff : (Ω₀ ∩ Ioc α x) \ {x} = Ω₀ ∩ Ioo α x := by
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨⟨hz, haz, hzx⟩, hne⟩; exact ⟨hz, haz, lt_of_le_of_ne hzx hne⟩
    · rintro ⟨hz, haz, hzx⟩; exact ⟨⟨hz, haz, hzx.le⟩, hzx.ne⟩
  have hIoo_eq : Ω₀ ∩ Ioo α x = Ioo α x :=
    inter_eq_right.mpr fun z hz ↦ hsub ⟨hz.1, hz.2.trans_le hx.2⟩
  rw [← measureReal_sdiff_singleton x (Ω₀ ∩ Ioc α x), hdiff, hIoo_eq,
    Real.volume_real_Ioo_of_le hx.1] at h1
  linarith

/-- If $\Omega_0 \subseteq [a, b]$ has Lebesgue measure $2L$, then $v_0(x) = L$ for $x \le a$. -/
theorem initialVelocity_of_le_left {Ω₀ : Set ℝ} {a b L x : ℝ}
    (hsub : Ω₀ ⊆ Icc a b) (hmass : volume.real Ω₀ = 2 * L) (hxa : x ≤ a) :
    initialVelocity Ω₀ x = L := by
  have hIio : Ω₀ ∩ Iio x = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_Iio, mem_empty_iff_false, iff_false, not_and]
    intro hz hzx
    exact not_lt.mpr (hxa.trans (hsub hz).1) hzx
  have hIoi : Ω₀ ∩ Ioi x = Ω₀ \ {x} := by
    ext z
    simp only [mem_inter_iff, mem_Ioi, Set.mem_sdiff]
    constructor
    · rintro ⟨hz, hxz⟩; exact ⟨hz, hxz.ne'⟩
    · rintro ⟨hz, hne⟩
      have hax : a ≤ z := (hsub hz).1
      exact ⟨hz, lt_of_le_of_ne (hxa.trans hax) (Ne.symm hne)⟩
  rw [initialVelocity_def, hIio, hIoi, measureReal_empty, measureReal_sdiff_singleton, hmass]
  ring

/-- For $b \le x$ when $\Omega_0 \subseteq [a, b]$ and $|\Omega_0| = 2L$, $v_0(x) = -L$. -/
theorem initialVelocity_of_ge_right {Ω₀ : Set ℝ} {a b L x : ℝ}
    (hsub : Ω₀ ⊆ Icc a b) (hmass : volume.real Ω₀ = 2 * L) (hbx : b ≤ x) :
    initialVelocity Ω₀ x = -L := by
  have hIoi : Ω₀ ∩ Ioi x = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro hz hxz
    exact not_lt.mpr ((hsub hz).2.trans hbx) hxz
  have hIio : Ω₀ ∩ Iio x = Ω₀ \ {x} := by
    ext z
    simp only [mem_inter_iff, mem_Iio, Set.mem_sdiff]
    constructor
    · rintro ⟨hz, hzx⟩; exact ⟨hz, hzx.ne⟩
    · rintro ⟨hz, hne⟩
      have hzb : z ≤ b := (hsub hz).2
      exact ⟨hz, lt_of_le_of_ne (hzb.trans hbx) hne⟩
  rw [initialVelocity_def, hIoi, hIio, measureReal_empty, measureReal_sdiff_singleton, hmass]
  ring

/-- Inside $[a, b]$ when $\Omega_0 \subseteq [a, b]$ and $|\Omega_0| = 2L$,
$v_0(x) = L - |\Omega_0 \cap (a, x)|$. -/
theorem initialVelocity_eq_on_Icc {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    {a b L x : ℝ} (hsub : Ω₀ ⊆ Icc a b) (hmass : volume.real Ω₀ = 2 * L)
    (hx : x ∈ Icc a b) :
    initialVelocity Ω₀ x = L - volume.real (Ω₀ ∩ Ioo a x) := by
  have hfin : volume Ω₀ ≠ ⊤ := by
    have : volume Ω₀ ≤ volume (Icc a b) := measure_mono hsub
    exact ne_top_of_le_ne_top measure_Icc_lt_top.ne this
  have h1 := initialVelocity_sub_eq hΩ₀_meas hfin hx.1
  rw [initialVelocity_of_le_left hsub hmass le_rfl] at h1
  rw [← measureReal_sdiff_singleton x (Ω₀ ∩ Ioc a x)] at h1
  have hdiff : (Ω₀ ∩ Ioc a x) \ {x} = Ω₀ ∩ Ioo a x := by
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨⟨hz, haz, hzx⟩, hne⟩; exact ⟨hz, haz, lt_of_le_of_ne hzx hne⟩
    · rintro ⟨hz, haz, hzx⟩; exact ⟨⟨hz, haz, hzx.le⟩, hzx.ne⟩
  rw [hdiff] at h1
  linarith

/-- The characteristic trajectory map $X(\alpha, t) = \alpha + v_0(\alpha)t$. -/
noncomputable def flowMap (Ω₀ : Set ℝ) (t : ℝ) (α : ℝ) : ℝ :=
  α + initialVelocity Ω₀ α * t

/-- Unfolding lemma for `flowMap`. -/
theorem flowMap_def (Ω₀ : Set ℝ) (t α : ℝ) :
    flowMap Ω₀ t α = α + initialVelocity Ω₀ α * t := rfl

/-- The blow-up limit map $X_1(\alpha) = \lim_{t \to 1^-} X(\alpha, t) = \alpha + v_0(\alpha)$. -/
noncomputable def limitFlowMap (Ω₀ : Set ℝ) (α : ℝ) : ℝ :=
  α + initialVelocity Ω₀ α

/-- Unfolding lemma for `limitFlowMap`. -/
theorem limitFlowMap_def (Ω₀ : Set ℝ) (α : ℝ) :
    limitFlowMap Ω₀ α = α + initialVelocity Ω₀ α := rfl

/-- Pointwise convergence $X(\alpha, t) \to X_1(\alpha)$ as $t \to 1$. -/
theorem tendsto_flowMap_limitFlowMap (Ω₀ : Set ℝ) (α : ℝ) :
    Tendsto (fun t ↦ flowMap Ω₀ t α) (𝓝 1) (𝓝 (limitFlowMap Ω₀ α)) := by
  have h : Tendsto (fun t ↦ α + initialVelocity Ω₀ α * t) (𝓝 1)
      (𝓝 (α + initialVelocity Ω₀ α * 1)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
  simpa [flowMap_def, limitFlowMap_def] using h

/-- The blow-up skeleton $\Omega_1 = X_1(\Omega_0)$. -/
noncomputable def skeleton (Ω₀ : Set ℝ) : Set ℝ :=
  limitFlowMap Ω₀ '' Ω₀

/-- Unfolding lemma for `skeleton`. -/
theorem skeleton_def (Ω₀ : Set ℝ) :
    skeleton Ω₀ = limitFlowMap Ω₀ '' Ω₀ := rfl

/-- The evolved patch $\Omega_t = X(\Omega_0, t)$. -/
noncomputable def patchSet (Ω₀ : Set ℝ) (t : ℝ) : Set ℝ :=
  flowMap Ω₀ t '' Ω₀

/-- The evolved patch density $\rho(x, t) = \frac{1}{1 - t}\chi_{\Omega_t}(x)$. -/
noncomputable def patchDensity (Ω₀ : Set ℝ) (t : ℝ) (x : ℝ) : ℝ :=
  (1 - t)⁻¹ * (patchSet Ω₀ t).indicator (1 : ℝ → ℝ) x

/-- The velocity field generated by the evolving patch:
$v(x, t) = \int_{\mathbb{R}} K(x - y)\rho(y, t)\,\mathrm{d}y$. -/
noncomputable def patchVelocity (Ω₀ : Set ℝ) (t : ℝ) (x : ℝ) : ℝ :=
  (1 - t)⁻¹ * initialVelocity (patchSet Ω₀ t) x

/-- Lower and upper Lipschitz bounds for $X(\cdot, t)$ when $0 \le t$:
$(1 - t)(y - x) \le X(y, t) - X(x, t) \le y - x$ for $x \le y$. -/
theorem flowMap_sub_bounds {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) {x y : ℝ} (hxy : x ≤ y) :
    (1 - t) * (y - x) ≤ flowMap Ω₀ t y - flowMap Ω₀ t x ∧
      flowMap Ω₀ t y - flowMap Ω₀ t x ≤ y - x := by
  have hsub := initialVelocity_sub_eq hΩ₀_meas hΩ₀_fin hxy
  have hnonneg : 0 ≤ volume.real (Ω₀ ∩ Ioc x y) := measureReal_nonneg
  have hle : volume.real (Ω₀ ∩ Ioc x y) ≤ y - x := by
    calc volume.real (Ω₀ ∩ Ioc x y)
        ≤ volume.real (Ioc x y) :=
          measureReal_mono inter_subset_right measure_Ioc_lt_top.ne
      _ = y - x := Real.volume_real_Ioc_of_le hxy
  have hdiff : flowMap Ω₀ t y - flowMap Ω₀ t x =
      (y - x) - t * (initialVelocity Ω₀ x - initialVelocity Ω₀ y) := by
    simp only [flowMap_def]; ring
  rw [hdiff, hsub]
  constructor <;> nlinarith

/-- Monotonicity of the blow-up limit map $X_1(\alpha) = \alpha + v_0(\alpha)$. -/
theorem limitFlowMap_monotone {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) : Monotone (limitFlowMap Ω₀) := by
  intro x y hxy
  have h := (flowMap_sub_bounds hΩ₀_meas hΩ₀_fin zero_le_one hxy).1
  simp only [flowMap_def, mul_one, sub_self, zero_mul] at h
  simp only [limitFlowMap_def]
  linarith

/-- Continuity of the blow-up limit map $X_1(\alpha) = \alpha + v_0(\alpha)$. -/
theorem limitFlowMap_continuous {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) : Continuous (limitFlowMap Ω₀) :=
  continuous_id.add (initialVelocity_continuous hΩ₀_meas hΩ₀_fin)

/-- For $0 \le t < 1$, the characteristic flow map $X(\cdot, t)$ is strictly increasing. -/
theorem flowMap_strictMono {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    StrictMono (flowMap Ω₀ t) := by
  intro x y hxy
  have h := (flowMap_sub_bounds hΩ₀_meas hΩ₀_fin ht0 hxy.le).1
  have hpos : 0 < (1 - t) * (y - x) := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hxy)
  linarith

/-- For every $t \in \mathbb{R}$, $X(\cdot, t)$ is continuous on $\mathbb{R}$. -/
theorem flowMap_continuous {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) (t : ℝ) :
    Continuous (flowMap Ω₀ t) :=
  continuous_id.add ((initialVelocity_continuous hΩ₀_meas hΩ₀_fin).mul continuous_const)

/-- Surjectivity of the characteristic flow map $X(\cdot, t)$ onto $\mathbb{R}$ for
$0 \le t < 1$. -/
theorem flowMap_surjective {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Function.Surjective (flowMap Ω₀ t) := by
  refine (flowMap_continuous hΩ₀_meas hΩ₀_fin t).surjective ?_ ?_
  · refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    refine ⟨max 0 (B - flowMap Ω₀ t 0) / (1 - t), ?_⟩
    intro x hx
    have hx0 : 0 ≤ x := le_trans (div_nonneg (le_max_left _ _) (sub_pos.mpr ht1).le) hx
    have h := (flowMap_sub_bounds hΩ₀_meas hΩ₀_fin ht0 hx0).1
    have hmul : B - flowMap Ω₀ t 0 ≤ (1 - t) * x := by
      have := mul_le_mul_of_nonneg_left hx (sub_pos.mpr ht1).le
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr ht1.ne')] at this
      exact le_trans (le_max_right _ _) this
    linarith
  · refine tendsto_atBot_atBot.mpr fun B ↦ ?_
    refine ⟨min 0 (B - flowMap Ω₀ t 0) / (1 - t), ?_⟩
    intro x hx
    have hx0 : x ≤ 0 := le_trans hx (div_nonpos_of_nonpos_of_nonneg (min_le_left _ _)
      (sub_pos.mpr ht1).le)
    have h := (flowMap_sub_bounds hΩ₀_meas hΩ₀_fin ht0 hx0).1
    have hmul : (1 - t) * x ≤ B - flowMap Ω₀ t 0 := by
      have := mul_le_mul_of_nonneg_left hx (sub_pos.mpr ht1).le
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr ht1.ne')] at this
      exact le_trans this (min_le_right _ _)
    linarith

/-- For $0 \le t < 1$, the characteristic flow map $X(\cdot, t)$ is a homeomorphism
$\mathbb{R} \simeq_t \mathbb{R}$. -/
noncomputable def flowHomeomorph {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (flowMap Ω₀ t)
    (flowMap_strictMono hΩ₀_meas hΩ₀_fin ht0 ht1)
    (flowMap_surjective hΩ₀_meas hΩ₀_fin ht0 ht1)).toHomeomorph

private lemma flowMap_measurableEmbedding {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    MeasurableEmbedding (flowMap Ω₀ t) :=
  (flowHomeomorph hΩ₀_meas hΩ₀_fin ht0 ht1).measurableEmbedding

/-- Spatial derivative $\frac{\partial X}{\partial \alpha}(\alpha, t) = 1 - t$ for
$\alpha \in (\alpha_0, \beta_0) \subseteq \Omega_0$. -/
theorem hasDerivAt_flowMap_space {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {α₀ β₀ : ℝ} (hsub : Ioo α₀ β₀ ⊆ Ω₀) {x : ℝ}
    (hx : x ∈ Ioo α₀ β₀) (t : ℝ) :
    HasDerivAt (flowMap Ω₀ t) (1 - t) x := by
  have heq : ∀ᶠ y in 𝓝 x, flowMap Ω₀ t y =
      (1 - t) * y + (initialVelocity Ω₀ α₀ + α₀) * t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hv := initialVelocity_eq_sub_on_Ioo hΩ₀_meas hΩ₀_fin hsub (Ioo_subset_Icc_self hy)
    simp only [flowMap_def, hv]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  simpa using ((hasDerivAt_id x).const_mul (1 - t)).add_const
    ((initialVelocity Ω₀ α₀ + α₀) * t)

/-- Exact Jacobian image-measure identity for the flow $X(\cdot, t)$ ($0 \le t < 1$):
for every measurable set $S \subseteq \mathbb{R}$,
$|X(S, t)| = (1 - t)|S \cap \Omega_0| + |S \setminus \Omega_0|$. -/
theorem volume_flowMap_image {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {S : Set ℝ} (hS : MeasurableSet S) :
    volume (flowMap Ω₀ t '' S) =
      ENNReal.ofReal (1 - t) * volume (S ∩ Ω₀) + volume (S \ Ω₀) := by
  have hmono := flowMap_strictMono hΩ₀_meas hΩ₀_fin ht0 ht1
  have hmeas_emb := flowMap_measurableEmbedding hΩ₀_meas hΩ₀_fin ht0 ht1
  let μ : Measure ℝ := volume.comap (flowMap Ω₀ t)
  let ν : Measure ℝ := ENNReal.ofReal (1 - t) • volume.restrict Ω₀ + volume.restrict Ω₀ᶜ
  have hμ_eq_ν : μ = ν := by
    refine Measure.ext_of_Ioc' μ ν ?_ ?_
    · intro a b _
      rw [Measure.comap_apply _ hmeas_emb.injective hmeas_emb.measurableSet_image' _
        measurableSet_Ioc]
      have himg : flowMap Ω₀ t '' Ioc a b = Ioc (flowMap Ω₀ t a) (flowMap Ω₀ t b) :=
        hmono.orderIsoOfSurjective (flowMap Ω₀ t)
          (flowMap_surjective hΩ₀_meas hΩ₀_fin ht0 ht1) |>.image_Ioc a b
      rw [himg]
      exact measure_Ioc_lt_top.ne
    · intro a b hab
      rw [Measure.comap_apply _ hmeas_emb.injective hmeas_emb.measurableSet_image' _
        measurableSet_Ioc]
      have himg : flowMap Ω₀ t '' Ioc a b = Ioc (flowMap Ω₀ t a) (flowMap Ω₀ t b) :=
        hmono.orderIsoOfSurjective (flowMap Ω₀ t)
          (flowMap_surjective hΩ₀_meas hΩ₀_fin ht0 ht1) |>.image_Ioc a b
      rw [himg, Real.volume_Ioc]
      have hfin1 : volume (Ioc a b ∩ Ω₀) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_left)
      have hfin2 : volume (Ioc a b \ Ω₀) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono sdiff_subset)
      have hdiff : flowMap Ω₀ t b - flowMap Ω₀ t a =
          (1 - t) * volume.real (Ioc a b ∩ Ω₀) + volume.real (Ioc a b \ Ω₀) := by
        have hsub := initialVelocity_sub_eq hΩ₀_meas hΩ₀_fin hab.le
        rw [inter_comm Ω₀ (Ioc a b)] at hsub
        have hpart : Ioc a b = (Ioc a b ∩ Ω₀) ∪ (Ioc a b \ Ω₀) := (inter_union_sdiff _ _).symm
        have hdisj : Disjoint (Ioc a b ∩ Ω₀) (Ioc a b \ Ω₀) := disjoint_inf_sdiff
        have hm : volume.real (Ioc a b) =
            volume.real (Ioc a b ∩ Ω₀) + volume.real (Ioc a b \ Ω₀) := by
          conv_lhs => rw [hpart]
          exact measureReal_union (h₁ := hfin1) (h₂ := hfin2) hdisj
            (measurableSet_Ioc.diff hΩ₀_meas)
        rw [Real.volume_real_Ioc_of_le hab.le] at hm
        have hf : flowMap Ω₀ t b - flowMap Ω₀ t a =
            (b - a) - t * (initialVelocity Ω₀ a - initialVelocity Ω₀ b) := by
          simp only [flowMap_def]; ring
        rw [hf, hsub, hm]
        ring
      have hfin2' : volume (Ioc a b ∩ Ω₀ᶜ) ≠ ⊤ := by rwa [← Set.sdiff_eq]
      rw [hdiff, ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht1.le) measureReal_nonneg)
        measureReal_nonneg, ENNReal.ofReal_mul (sub_nonneg.mpr ht1.le)]
      simp only [ν, add_apply, smul_apply, Measure.restrict_apply measurableSet_Ioc, smul_eq_mul,
        measureReal_def, Set.sdiff_eq, ENNReal.ofReal_toReal hfin1, ENNReal.ofReal_toReal hfin2']
  have hS_apply := congr_arg (fun m : Measure ℝ ↦ m S) hμ_eq_ν
  simpa only [μ, ν, Measure.comap_apply _ hmeas_emb.injective hmeas_emb.measurableSet_image' _ hS,
    add_apply, smul_apply, Measure.restrict_apply hS, smul_eq_mul, Set.sdiff_eq] using hS_apply

/-- Mass decay of the evolving patch: $|\Omega_t| = (1 - t)|\Omega_0|$ for $0 \le t < 1$. -/
theorem volume_real_patchSet {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    volume.real (patchSet Ω₀ t) = (1 - t) * volume.real Ω₀ := by
  have h := volume_flowMap_image hΩ₀_meas hΩ₀_fin ht0 ht1 hΩ₀_meas
  simp only [inter_self, Set.sdiff_self, measure_empty, add_zero] at h
  rw [patchSet, measureReal_def, h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le), measureReal_def]

/-- Velocity invariance along trajectories: $v(X(\alpha, t), t) = v_0(\alpha)$ for $0 \le t < 1$. -/
theorem patchVelocity_flowMap {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (α : ℝ) :
    patchVelocity Ω₀ t (flowMap Ω₀ t α) = initialVelocity Ω₀ α := by
  have hmono := flowMap_strictMono hΩ₀_meas hΩ₀_fin ht0 ht1
  have himg_Ioi : patchSet Ω₀ t ∩ Ioi (flowMap Ω₀ t α) =
      flowMap Ω₀ t '' (Ω₀ ∩ Ioi α) := by
    ext y
    simp only [patchSet, mem_inter_iff, mem_image, mem_Ioi]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hgt⟩
      exact ⟨x, ⟨hx, hmono.lt_iff_lt.mp hgt⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hgt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hmono hgt⟩
  have himg_Iio : patchSet Ω₀ t ∩ Iio (flowMap Ω₀ t α) =
      flowMap Ω₀ t '' (Ω₀ ∩ Iio α) := by
    ext y
    simp only [patchSet, mem_inter_iff, mem_image, mem_Iio]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
      exact ⟨x, ⟨hx, hmono.lt_iff_lt.mp hlt⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hmono hlt⟩
  have hvol_Ioi : volume.real (patchSet Ω₀ t ∩ Ioi (flowMap Ω₀ t α)) =
      (1 - t) * volume.real (Ω₀ ∩ Ioi α) := by
    rw [himg_Ioi, measureReal_def,
      volume_flowMap_image hΩ₀_meas hΩ₀_fin ht0 ht1 (hΩ₀_meas.inter measurableSet_Ioi)]
    have h1 : (Ω₀ ∩ Ioi α) ∩ Ω₀ = Ω₀ ∩ Ioi α := by
      ext z; simp only [mem_inter_iff]; tauto
    have h2 : (Ω₀ ∩ Ioi α) \ Ω₀ = ∅ := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_empty_iff_false, iff_false]; tauto
    rw [h1, h2, measure_empty, add_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le), measureReal_def]
  have hvol_Iio : volume.real (patchSet Ω₀ t ∩ Iio (flowMap Ω₀ t α)) =
      (1 - t) * volume.real (Ω₀ ∩ Iio α) := by
    rw [himg_Iio, measureReal_def,
      volume_flowMap_image hΩ₀_meas hΩ₀_fin ht0 ht1 (hΩ₀_meas.inter measurableSet_Iio)]
    have h1 : (Ω₀ ∩ Iio α) ∩ Ω₀ = Ω₀ ∩ Iio α := by
      ext z; simp only [mem_inter_iff]; tauto
    have h2 : (Ω₀ ∩ Iio α) \ Ω₀ = ∅ := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_empty_iff_false, iff_false]; tauto
    rw [h1, h2, measure_empty, add_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le), measureReal_def]
  rw [patchVelocity, initialVelocity_def, initialVelocity_def, hvol_Ioi, hvol_Iio]
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
  field_simp [hne]

/-- Characteristic ODE along trajectories:
$\frac{\mathrm{d}}{\mathrm{d}t}X(\alpha, t) = v(X(\alpha, t), t)$ with $X(\alpha, 0) = \alpha$. -/
theorem hasDerivAt_flowMap_time {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (α : ℝ) :
    HasDerivAt (fun s ↦ flowMap Ω₀ s α) (patchVelocity Ω₀ t (flowMap Ω₀ t α)) t := by
  rw [patchVelocity_flowMap hΩ₀_meas hΩ₀_fin ht0 ht1 α]
  simpa [flowMap_def] using ((hasDerivAt_id t).const_mul (initialVelocity Ω₀ α)).const_add α

/-- Total mass conservation: $\int_{\mathbb{R}} \rho(x, t)\,\mathrm{d}x = |\Omega_0|$ for
$0 \le t < 1$. -/
theorem patchDensity_mass {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∫ x, patchDensity Ω₀ t x = volume.real Ω₀ := by
  have hmeas_patch : MeasurableSet (patchSet Ω₀ t) :=
    (flowMap_measurableEmbedding hΩ₀_meas hΩ₀_fin ht0 ht1).measurableSet_image.mpr hΩ₀_meas
  simp only [patchDensity, integral_const_mul, integral_indicator hmeas_patch,
    setIntegral_const, Pi.one_apply, smul_eq_mul, mul_one,
    volume_real_patchSet hΩ₀_meas hΩ₀_fin ht0 ht1]
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
  field_simp [hne]

/-- The initial patch measure $\mu_0 = \mathrm{Leb}|_{\Omega_0}$ as a `FiniteMeasure ℝ`. -/
noncomputable def initialFiniteMeasure (Ω₀ : Set ℝ) (hΩ₀_fin : volume Ω₀ ≠ ⊤) :
    FiniteMeasure ℝ :=
  ⟨volume.restrict Ω₀, ⟨by simpa using hΩ₀_fin.lt_top⟩⟩

/-- The blow-up limit measure $\mu_1 = (X_1)_{\#}\mu_0$ as a `FiniteMeasure ℝ`. -/
noncomputable def limitFiniteMeasure (Ω₀ : Set ℝ) (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) : FiniteMeasure ℝ :=
  ⟨(volume.restrict Ω₀).map (limitFlowMap Ω₀),
    ⟨by
      rw [Measure.map_apply (limitFlowMap_continuous hΩ₀_meas hΩ₀_fin).measurable
        MeasurableSet.univ]
      simpa using hΩ₀_fin.lt_top⟩⟩

/-- Underlying measure of `limitFiniteMeasure`. -/
@[simp]
theorem limitFiniteMeasure_toMeasure (Ω₀ : Set ℝ) (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) :
    (limitFiniteMeasure Ω₀ hΩ₀_meas hΩ₀_fin : Measure ℝ) =
      (volume.restrict Ω₀).map (limitFlowMap Ω₀) := rfl

/-- The evolving patch measure $\mathrm{d}\mu_t = \rho(x, t)\,\mathrm{d}x =
\frac{1}{1 - t}\chi_{\Omega_t}(x)\,\mathrm{d}x$ as a `FiniteMeasure ℝ` for $0 \le t < 1$. -/
noncomputable def evolvingFiniteMeasure (Ω₀ : Set ℝ) (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) (t : ℝ) : FiniteMeasure ℝ :=
  if ht : 0 ≤ t ∧ t < 1 then
    ⟨ENNReal.ofReal (1 - t)⁻¹ • volume.restrict (patchSet Ω₀ t), ⟨by
      have hfin : volume (patchSet Ω₀ t) ≠ ⊤ := by
        rw [patchSet, volume_flowMap_image hΩ₀_meas hΩ₀_fin ht.1 ht.2 hΩ₀_meas]
        simp only [inter_self, Set.sdiff_self, measure_empty, add_zero]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ₀_fin
      simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top⟩⟩
  else 0

private lemma evolvingFiniteMeasure_toMeasure_of_mem {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (evolvingFiniteMeasure Ω₀ hΩ₀_meas hΩ₀_fin t : Measure ℝ) =
      ENNReal.ofReal (1 - t)⁻¹ • volume.restrict (patchSet Ω₀ t) := by
  have ht : 0 ≤ t ∧ t < 1 := ⟨ht0, ht1⟩
  simp [evolvingFiniteMeasure, ht]

/-- For $0 \le t < 1$, the evolving measure $\mu_t$ equals the pushforward
$(X(\cdot, t))_{\#}\mu_0$. -/
theorem evolvingFiniteMeasure_toMeasure_eq_map {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (evolvingFiniteMeasure Ω₀ hΩ₀_meas hΩ₀_fin t : Measure ℝ) =
      (volume.restrict Ω₀).map (flowMap Ω₀ t) := by
  rw [evolvingFiniteMeasure_toMeasure_of_mem hΩ₀_meas hΩ₀_fin ht0 ht1]
  ext B hB
  rw [smul_apply, Measure.restrict_apply hB,
    Measure.map_apply (flowMap_continuous hΩ₀_meas hΩ₀_fin t).measurable hB,
    Measure.restrict_apply (hB.preimage (flowMap_continuous hΩ₀_meas hΩ₀_fin t).measurable),
    smul_eq_mul, inter_comm B (patchSet Ω₀ t)]
  have hpre : patchSet Ω₀ t ∩ B = flowMap Ω₀ t '' (Ω₀ ∩ flowMap Ω₀ t ⁻¹' B) := by
    ext y
    simp only [patchSet, mem_inter_iff, mem_image, mem_preimage]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hyB⟩
      exact ⟨x, ⟨hx, hyB⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hyB⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hyB⟩
  rw [hpre, volume_flowMap_image hΩ₀_meas hΩ₀_fin ht0 ht1
    (hΩ₀_meas.inter (hB.preimage (flowMap_continuous hΩ₀_meas hΩ₀_fin t).measurable))]
  have h1 : (Ω₀ ∩ flowMap Ω₀ t ⁻¹' B) ∩ Ω₀ = Ω₀ ∩ flowMap Ω₀ t ⁻¹' B := by
    ext x; simp only [mem_inter_iff]; tauto
  have h2 : (Ω₀ ∩ flowMap Ω₀ t ⁻¹' B) \ Ω₀ = ∅ := by
    ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_empty_iff_false, iff_false]; tauto
  rw [h1, h2, measure_empty, add_zero, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr ht1.le)),
    inv_mul_cancel₀ (sub_ne_zero.mpr ht1.ne'), ENNReal.ofReal_one, one_mul, inter_comm]

/-- Pairing any integrable function against $\rho(\cdot, t)\,\mathrm{d}x$ pulls back along
$X(\cdot, t)$: $\int_{\mathbb{R}} g(x)\rho(x, t)\,\mathrm{d}x =
\int_{\Omega_0} g(X(\alpha, t))\,\mathrm{d}\alpha$ for $0 \le t < 1$. -/
theorem integral_mul_patchDensity_eq {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {g : ℝ → ℝ} (hg : Integrable g ((volume.restrict Ω₀).map (flowMap Ω₀ t))) :
    ∫ x, g x * patchDensity Ω₀ t x = ∫ α in Ω₀, g (flowMap Ω₀ t α) := by
  have hmeas_patch : MeasurableSet (patchSet Ω₀ t) :=
    (flowMap_measurableEmbedding hΩ₀_meas hΩ₀_fin ht0 ht1).measurableSet_image.mpr hΩ₀_meas
  have h1 : ∫ x, g x * patchDensity Ω₀ t x =
      ∫ x, g x ∂(evolvingFiniteMeasure Ω₀ hΩ₀_meas hΩ₀_fin t : Measure ℝ) := by
    simp only [patchDensity]
    rw [evolvingFiniteMeasure_toMeasure_of_mem hΩ₀_meas hΩ₀_fin ht0 ht1, integral_smul_measure,
      ← integral_indicator hmeas_patch, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr ht1.le)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ patchSet Ω₀ t <;> simp [hx]; ring
  rw [h1, evolvingFiniteMeasure_toMeasure_eq_map hΩ₀_meas hΩ₀_fin ht0 ht1,
    integral_map (flowMap_continuous hΩ₀_meas hΩ₀_fin t).aemeasurable hg.aestronglyMeasurable]

/-- Weak continuity equation `\eqref{1dimagg}`: for every $C^1$ compactly supported test function
$\varphi : \mathbb{R} \to \mathbb{R}$ and $0 < t < 1$,
$\frac{\mathrm{d}}{\mathrm{d}t}\int_{\mathbb{R}} \varphi(x)\rho(x, t)\,\mathrm{d}x =
\int_{\mathbb{R}} \varphi'(x) v(x, t)\rho(x, t)\,\mathrm{d}x$. -/
theorem weak_continuity_equation {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {φ : ℝ → ℝ} (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    HasDerivAt (fun s ↦ ∫ x, φ x * patchDensity Ω₀ s x)
      (∫ x, deriv φ x * patchVelocity Ω₀ t x * patchDensity Ω₀ t x) t := by
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hφ_bdd : ∃ C, ∀ x, |φ x| ≤ C := by
    obtain ⟨C, hC⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
    exact ⟨C, fun x ↦ by simpa [Real.norm_eq_abs] using hC x⟩
  have hderiv_cont : Continuous (deriv φ) :=
    (contDiff_one_iff_deriv.mp hφ_diff).2
  have hderiv_supp : HasCompactSupport (deriv φ) := hφ_supp.deriv
  obtain ⟨M₁, hM₁⟩ := hderiv_supp.exists_bound_of_continuous hderiv_cont
  let M : ℝ := max M₁ 0 * ((1 / 2 : ℝ) * volume.real Ω₀)
  have hμ₀_fin : IsFiniteMeasure (volume.restrict Ω₀) := ⟨by simpa using hΩ₀_fin.lt_top⟩
  let ε : ℝ := min t (1 - t) / 2
  have hε_pos : 0 < ε := by
    have : 0 < min t (1 - t) := lt_min ht0 (sub_pos.mpr ht1)
    dsimp only [ε]
    linarith
  have hmain_deriv : HasDerivAt (fun s ↦ ∫ α in Ω₀, φ (flowMap Ω₀ s α))
      (∫ α in Ω₀, deriv φ (flowMap Ω₀ t α) * initialVelocity Ω₀ α) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s α ↦ φ (flowMap Ω₀ s α))
      (F' := fun s α ↦ deriv φ (flowMap Ω₀ s α) * initialVelocity Ω₀ α)
      (bound := fun _ ↦ M) (μ := volume.restrict Ω₀)
      (Metric.ball_mem_nhds t hε_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Eventually.of_forall fun s ↦ ?_
      exact (hφ_cont.comp (flowMap_continuous hΩ₀_meas hΩ₀_fin s)).aestronglyMeasurable
    · obtain ⟨C, hC⟩ := hφ_bdd
      exact Integrable.of_bound
        ((hφ_cont.comp (flowMap_continuous hΩ₀_meas hΩ₀_fin t)).aestronglyMeasurable)
        (max C 0) (ae_of_all _ fun α ↦ by
          rw [Real.norm_eq_abs]; exact (hC _).trans (le_max_left _ _))
    · exact ((hderiv_cont.comp (flowMap_continuous hΩ₀_meas hΩ₀_fin t)).mul
        (initialVelocity_continuous hΩ₀_meas hΩ₀_fin)).aestronglyMeasurable
    · refine ae_of_all _ fun α s _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hd : ‖deriv φ (flowMap Ω₀ s α)‖ ≤ max M₁ 0 :=
        (hM₁ _).trans (le_max_left M₁ 0)
      rw [Real.norm_eq_abs] at hd
      have hv : |initialVelocity Ω₀ α| ≤ (1 / 2 : ℝ) * volume.real Ω₀ :=
        abs_initialVelocity_le hΩ₀_fin α
      exact mul_le_mul hd hv (abs_nonneg _) (le_max_right M₁ 0)
    · exact integrable_const M
    · refine ae_of_all _ fun α s _ ↦ ?_
      have hd1 : HasDerivAt φ (deriv φ (flowMap Ω₀ s α)) (flowMap Ω₀ s α) :=
        (hφ_diff.differentiable one_ne_zero).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun u ↦ flowMap Ω₀ u α) (initialVelocity Ω₀ α) s := by
        simpa [flowMap_def] using ((hasDerivAt_id s).const_mul (initialVelocity Ω₀ α)).const_add α
      exact hd1.comp s hd2
  have hev : ∀ᶠ s in 𝓝 t,
      (∫ x, φ x * patchDensity Ω₀ s x) = ∫ α in Ω₀, φ (flowMap Ω₀ s α) := by
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩
    filter_upwards [hIoo] with s hs
    have hfin_map : IsFiniteMeasure ((volume.restrict Ω₀).map (flowMap Ω₀ s)) := by
      rw [← evolvingFiniteMeasure_toMeasure_eq_map hΩ₀_meas hΩ₀_fin hs.1.le hs.2]
      exact (evolvingFiniteMeasure Ω₀ hΩ₀_meas hΩ₀_fin s).isFiniteMeasure
    obtain ⟨C, hC⟩ := hφ_bdd
    have hint_φ : Integrable φ ((volume.restrict Ω₀).map (flowMap Ω₀ s)) :=
      Integrable.of_bound hφ_cont.aestronglyMeasurable (max C 0)
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hC x).trans (le_max_left _ _))
    exact integral_mul_patchDensity_eq hΩ₀_meas hΩ₀_fin hs.1.le hs.2 hint_φ
  refine (hmain_deriv.congr_of_eventuallyEq hev).congr_deriv ?_
  have hfin_map : IsFiniteMeasure ((volume.restrict Ω₀).map (flowMap Ω₀ t)) := by
    rw [← evolvingFiniteMeasure_toMeasure_eq_map hΩ₀_meas hΩ₀_fin ht0.le ht1]
    exact (evolvingFiniteMeasure Ω₀ hΩ₀_meas hΩ₀_fin t).isFiniteMeasure
  have hfin_p : volume (patchSet Ω₀ t) ≠ ⊤ := by
    rw [patchSet, volume_flowMap_image hΩ₀_meas hΩ₀_fin ht0.le ht1 hΩ₀_meas]
    simp only [inter_self, Set.sdiff_self, measure_empty, add_zero]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ₀_fin
  have hmeas_p : MeasurableSet (patchSet Ω₀ t) :=
    (flowMap_measurableEmbedding hΩ₀_meas hΩ₀_fin ht0.le ht1).measurableSet_image.mpr hΩ₀_meas
  have hψ_cont : Continuous (fun x ↦ deriv φ x * patchVelocity Ω₀ t x) :=
    hderiv_cont.mul (continuous_const.mul (initialVelocity_continuous hmeas_p hfin_p))
  let B : ℝ := max M₁ 0 * (|(1 - t)⁻¹| * ((1 / 2 : ℝ) * volume.real (patchSet Ω₀ t)))
  have hψ_bdd : ∀ x, |deriv φ x * patchVelocity Ω₀ t x| ≤ B := by
    intro x
    rw [abs_mul, patchVelocity, abs_mul]
    have hd : |deriv φ x| ≤ max M₁ 0 := by
      have hmx := (hM₁ x).trans (le_max_left M₁ 0)
      rwa [Real.norm_eq_abs] at hmx
    exact mul_le_mul hd (mul_le_mul_of_nonneg_left (abs_initialVelocity_le hfin_p x) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right M₁ 0)
  have hint_ψ : Integrable (fun x ↦ deriv φ x * patchVelocity Ω₀ t x)
      ((volume.restrict Ω₀).map (flowMap Ω₀ t)) :=
    Integrable.of_bound hψ_cont.aestronglyMeasurable (max B 0)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hψ_bdd x).trans (le_max_left _ _))
  rw [integral_mul_patchDensity_eq hΩ₀_meas hΩ₀_fin ht0.le ht1 hint_ψ]
  refine setIntegral_congr_fun hΩ₀_meas fun α _ ↦ ?_
  rw [patchVelocity_flowMap hΩ₀_meas hΩ₀_fin ht0.le ht1 α]

/-- Weak convergence of the evolving patch measures $\mu_t \overset{w}{\longrightarrow}
(X_1)_{\#}\mu_0$ as $t \to 1^-$ for any measurable set $\Omega_0 \subseteq \mathbb{R}$ of
finite Lebesgue measure. -/
theorem tendsto_evolvingFiniteMeasure {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) :
    Tendsto (evolvingFiniteMeasure Ω₀ hΩ₀_meas hΩ₀_fin) (nhdsWithin 1 (Iio 1))
      (nhds (limitFiniteMeasure Ω₀ hΩ₀_meas hΩ₀_fin)) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hμ₀_fin : IsFiniteMeasure (volume.restrict Ω₀) := ⟨by simpa using hΩ₀_fin.lt_top⟩
  have hlim_eq : ∫ x, f x ∂(limitFiniteMeasure Ω₀ hΩ₀_meas hΩ₀_fin : Measure ℝ) =
      ∫ α in Ω₀, f (limitFlowMap Ω₀ α) := by
    simp only [limitFiniteMeasure, FiniteMeasure.toMeasure_mk]
    exact integral_map (limitFlowMap_continuous hΩ₀_meas hΩ₀_fin).aemeasurable
      f.continuous.aestronglyMeasurable
  rw [hlim_eq]
  have hev_eq : ∀ᶠ t in nhdsWithin 1 (Iio 1),
      (∫ x, f x ∂(evolvingFiniteMeasure Ω₀ hΩ₀_meas hΩ₀_fin t : Measure ℝ)) =
        ∫ α in Ω₀, f (flowMap Ω₀ t α) := by
    have hIoo : Ioo (0 : ℝ) 1 ∈ nhdsWithin 1 (Iio 1) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hIoo] with t ht
    rw [evolvingFiniteMeasure_toMeasure_eq_map hΩ₀_meas hΩ₀_fin ht.1.le ht.2,
      integral_map (flowMap_continuous hΩ₀_meas hΩ₀_fin t).aemeasurable
        f.continuous.aestronglyMeasurable]
  refine Tendsto.congr' (EventuallyEq.symm hev_eq) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖) ?_ ?_
    (integrable_const ‖f‖) ?_
  · refine Eventually.of_forall fun t ↦ ?_
    exact (f.continuous.comp (flowMap_continuous hΩ₀_meas hΩ₀_fin t)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ae_of_all _ fun α ↦ ?_
    exact f.norm_coe_le_norm (flowMap Ω₀ t α)
  · refine ae_of_all _ fun α ↦ ?_
    exact (f.continuous.tendsto _).comp
      ((tendsto_flowMap_limitFlowMap Ω₀ α).mono_left nhdsWithin_le_nhds)

end Papers.arxiv_2112_14095
