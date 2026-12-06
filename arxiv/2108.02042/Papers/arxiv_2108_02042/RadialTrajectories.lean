module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Dozsa, Ferenc Schipp, "A
   generalization of the root function", arXiv:2108.02042 (v1), https://arxiv.org/abs/2108.02042.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2108_02042.Defs
public import Papers.arxiv_2108_02042.RadialBranches

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2108_02042.CircleBranches

/-!
# Radial ODE Trajectories and Critical-Ray Subinterval Maximal Lifts

This module formalizes the trajectory and critical-ray partitioning results from Section 2 of
Tamás Dózsa and Ferenc Schipp, *A generalization of the root function* (`arXiv:2108.02042v1`,
`cikk_SD_formazott.tex`, lines 296–316):

- Trajectory uniqueness / dichotomy, unrestricted local and maximal-to-boundary ODE solutions
  through every $(r_0, z_0) \in I \times \Omega$ for $\chi'(r) = f(\chi(r)) / r$, and full
  coverage $\bigcup \mathrm{range}(\chi) = \Omega$.
- Critical-ray radius set $\{r \in [0, 1] \mid r e^{it} \in K\}$, non-critical radial subintervals
  $\widehat{J} = (a, b) \subseteq (0, 1)$ corresponding to the components of $S_t \setminus K$, and
  existence, uniqueness, $C^\infty$ regularity, and ODE satisfaction for the maximal radial lift
  $\varphi_{\widehat{J}}$ on $\widehat{J}$ (plus a counterexample showing why $(0, 1)$ cannot be
  replaced by $(0, R)$ in the $w$-plane).
- Agreement of the maximal lift on $(0, 1)$ with Theorem 1's radial branch $\varphi_k(\cdot, t)$
  whenever $t \notin T_0$.

## Main declarations

- `Papers.arxiv_2108_02042.ode_trajectory_eqOn_of_isOpen_convex`,
  `Papers.arxiv_2108_02042.ode_trajectory_eqOn_Ioo`: uniqueness / dichotomy of radial ODE
  trajectories $\chi'(r) = f(\chi(r)) / r$ on open intervals $J \subset (0, \infty)$.
- `Papers.arxiv_2108_02042.exists_ode_trajectory_through_mem_regularDomain`,
  `Papers.arxiv_2108_02042.exists_maximal_ode_trajectory_on`,
  `Papers.arxiv_2108_02042.maximal_ode_trajectory_disjoint_or_eq`,
  `Papers.arxiv_2108_02042.iUnion_maximal_ode_trajectory_eq_regularDomain`: unrestricted local and
  maximal-to-boundary ODE trajectories through every point of $\Omega = \mathbb{D}_R \setminus
  (A \cup A')$, trajectory dichotomy, and union equality $\bigcup_{z_0 \in \Omega} \mathrm{range}
  (\chi_{z_0}) = \Omega$.
- `Papers.arxiv_2108_02042.criticalRadiusSet`,
  `Papers.arxiv_2108_02042.IsNoncriticalRadialIoo`: the finite critical-radius set of $S_t$ and
  open radial subintervals $\widehat{J} = (a, b) \subseteq (0, 1)$ disjoint from critical radii.
- `Papers.arxiv_2108_02042.exists_smooth_radialLift_on_Ioo`,
  `Papers.arxiv_2108_02042.uniqueOn_radialLift_on_Ioo`: existence, uniqueness, $C^\infty$
  regularity, and radial ODE satisfaction for maximal lifts on any non-critical open radial
  subinterval $(a, b) \subseteq (0, 1)$.
- `Papers.arxiv_2108_02042.radialInverseBranch_eqOn_maximal_lift_on_Ioo`: agreement with
  `radialInverseBranch` on $(0, 1)$ when $t \notin T_0$.
- `Papers.arxiv_2108_02042.radialLift_on_Ioo_R_counterexample`: counterexample showing that radial
  lifts in $\mathbb{D}_R$ do not extend to $(0, R)$ in general.
-/

public section

namespace Papers.arxiv_2108_02042

open Complex Filter Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Critical-ray radius set and non-critical open radial subintervals -/

section CriticalRaySubintervals

/-- The set of critical radii $\{r \in [0, 1] \mid r e^{it} \in K\}$ along the radial segment
$S_t$. -/
@[expose, nolint defsWithUnderscore] noncomputable def criticalRadiusSet
    (u : Circle) (A : Multiset ℂ) (t : ℝ) : Set ℝ :=
  {r ∈ Icc (0 : ℝ) 1 | (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ criticalValues u A}

/-- Definitional unfolding of `criticalRadiusSet`. -/
theorem criticalRadiusSet_def (u : Circle) (A : Multiset ℂ) (t : ℝ) :
    criticalRadiusSet u A t =
      {r ∈ Icc (0 : ℝ) 1 |
        (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ criticalValues u A} := rfl

/-- Membership characterization for `criticalRadiusSet`. -/
@[simp, grind =]
theorem mem_criticalRadiusSet_iff {u : Circle} {A : Multiset ℂ} {t r : ℝ} :
    r ∈ criticalRadiusSet u A t ↔
      r ∈ Icc (0 : ℝ) 1 ∧ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ criticalValues u A :=
  Iff.rfl

/-- Finiteness of `criticalRadiusSet u A t` for every angle $t \in \mathbb{R}$. -/
theorem finite_criticalRadiusSet (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (t : ℝ) :
    (criticalRadiusSet u A t).Finite :=
  finite_criticalRadii_on_radialSegment u hA hne t

/-- Predicate asserting that $\widehat{J} = (a, b) \subseteq (0, 1)$ is a non-empty open radial
subinterval along angle $t$ containing no critical radii ($r e^{it} \notin K$ for all
$r \in (a, b)$). -/
@[expose, nolint defsWithUnderscore] def IsNoncriticalRadialIoo
    (u : Circle) (A : Multiset ℂ) (t a b : ℝ) : Prop :=
  0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ Disjoint (Ioo a b) (criticalRadiusSet u A t)

/-- When $t \notin T_0$, the full open unit interval $(0, 1)$ is a non-critical radial subinterval
along angle $t$. -/
theorem isNoncriticalRadialIoo_zero_one_of_not_mem_criticalParams {u : Circle} {A : Multiset ℂ}
    {t : ℝ} (ht : t ∉ criticalParams u A) :
    IsNoncriticalRadialIoo u A t 0 1 := by
  refine ⟨le_rfl, zero_lt_one, le_rfl, Set.disjoint_left.mpr ?_⟩
  rintro r hr ⟨hr_Icc, hcrit⟩
  exact ht ⟨(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I), ⟨r, hr_Icc, rfl⟩, hcrit⟩

end CriticalRaySubintervals

/-! ### Local radial inversion and trajectory dichotomy on open intervals -/

section TrajectoryDichotomyAndSubintervalLifts

private lemma mem_regularDomain_of_blaschkeProd_eq_noncrit_radial {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hncrit : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∉ criticalValues u A) {z : ℂ}
    (hz : blaschkeProd u A z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    z ∈ regularDomain u A := by
  have hcb := mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne hr0 hr1 hz
  rw [mem_regularDomain_iff]
  refine ⟨closedBall_subset_poleFreeDisc hA hcb, ?_, ?_⟩
  · intro hzA
    rw [blaschkeProd_def] at hz
    have hprod0 : (A.map fun a ↦ blaschkeFn a z).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨z, hzA, blaschkeFn_self z⟩)
    rw [hprod0, mul_zero] at hz
    have hr_ne : ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
    exact hr_ne hz.symm
  · intro hzcrit
    exact hncrit ⟨z, hzcrit, hz⟩

private structure LocalSubintervalLift (u : Circle) (A : Multiset ℂ) (t r₁ : ℝ) (z₁ : ℂ) where
  e : OpenPartialHomeomorph ℂ ℂ
  V : Set ℝ
  hV_open : IsOpen V
  hr₁_mem : r₁ ∈ V
  he_coe : (e : ℂ → ℂ) = blaschkeProd u A
  hz₁_src : z₁ ∈ e.source
  he_symm_w : e.symm ((r₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = z₁
  hV_maps : ∀ r ∈ V, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ e.target
  hV_smooth : ∀ r ∈ V ∩ Ioc (0 : ℝ) 1,
    (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∉ criticalValues u A →
    ContDiffAt ℝ ⊤ (fun s : ℝ ↦ e.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) r

private lemma exists_localSubintervalLift {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t r₁ : ℝ} (hr₁0 : 0 < r₁)
    (hr₁1 : r₁ ≤ 1)
    (hncrit : (r₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∉ criticalValues u A) {z₁ : ℂ}
    (hz₁_eq : blaschkeProd u A z₁ = (r₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    Nonempty (LocalSubintervalLift u A t r₁ z₁) := by
  have hreg := mem_regularDomain_of_blaschkeProd_eq_noncrit_radial hA hne hr₁0 hr₁1 hncrit hz₁_eq
  have hderiv_ne : deriv (blaschkeProd u A) z₁ ≠ 0 :=
    deriv_blaschkeProd_ne_zero_of_mem_regularDomain hreg
  have hana : AnalyticAt ℂ (blaschkeProd u A) z₁ :=
    analyticOnNhd_blaschkeProd_poleFreeDisc u A z₁ (mem_regularDomain_iff.mp hreg).1
  have hstrict : HasStrictDerivAt (blaschkeProd u A) (deriv (blaschkeProd u A) z₁) z₁ :=
    hana.hasStrictDerivAt
  let e : OpenPartialHomeomorph ℂ ℂ :=
    (hstrict.hasStrictFDerivAt_equiv hderiv_ne).toOpenPartialHomeomorph (blaschkeProd u A)
  have he_coe : (e : ℂ → ℂ) = blaschkeProd u A :=
    HasStrictFDerivAt.toOpenPartialHomeomorph_coe _
  have hz₁_src : z₁ ∈ e.source :=
    HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have he_symm_w : e.symm ((r₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = z₁ := by
    rw [← hz₁_eq, ← he_coe]
    exact e.left_inv hz₁_src
  let w : ℝ → ℂ := fun r ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hw_cont : Continuous w :=
    ((Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).mul contDiff_const).continuous
  let U₀ : Set ℂ := {z : ℂ | ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1}
  have hU₀_open : IsOpen U₀ := Complex.isOpen_setOf_conj_mul_ne_one A
  let V : Set ℝ := (w ⁻¹' e.target) ∩ ((fun r ↦ e.symm (w r)) ⁻¹' U₀)
  have hw_r₁_tgt : w r₁ ∈ e.target := by
    change (r₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ e.target
    rw [← hz₁_eq, ← he_coe]
    exact e.map_source hz₁_src
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    refine Filter.inter_mem ((e.open_target.preimage hw_cont).mem_nhds hr.1) ?_
    have hcont_symm : ContinuousAt (fun s ↦ e.symm (w s)) r :=
      (e.continuousAt_symm hr.1).comp hw_cont.continuousAt
    exact hcont_symm.preimage_mem_nhds (hU₀_open.mem_nhds hr.2)
  have hr₁_mem : r₁ ∈ V := by
    refine ⟨hw_r₁_tgt, ?_⟩
    change e.symm ((r₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∈ U₀
    rw [he_symm_w]
    exact poleFreeDisc_subset_setOf_conj_mul_ne_one A (mem_regularDomain_iff.mp hreg).1
  refine ⟨⟨e, V, hV_open, hr₁_mem, he_coe, hz₁_src, he_symm_w, fun r hr ↦ hr.1, ?_⟩⟩
  rintro r ⟨hrV, _⟩ hncrit_r
  have hw_tgt : w r ∈ e.target := hrV.1
  have hz_U₀ : e.symm (w r) ∈ U₀ := hrV.2
  have hB_symm : blaschkeProd u A (e.symm (w r)) = w r := by
    rw [← he_coe]
    exact e.right_inv hw_tgt
  have hderiv_r : deriv (blaschkeProd u A) (e.symm (w r)) ≠ 0 := by
    intro hderiv0
    exact hncrit_r ⟨e.symm (w r), ⟨hz_U₀, hderiv0⟩, hB_symm⟩
  have hana_r : AnalyticAt ℂ (blaschkeProd u A) (e.symm (w r)) := by
    have heq : blaschkeProd u A = Complex.blaschkeProduct u A :=
      funext (blaschkeProd_eq_blaschkeProduct u A)
    rw [heq]
    exact Complex.analyticOnNhd_blaschkeProduct u A (e.symm (w r)) hz_U₀
  have hhasDeriv_e :
      HasDerivAt e (deriv (blaschkeProd u A) (e.symm (w r))) (e.symm (w r)) := by
    have hd := hana_r.differentiableAt.hasDerivAt
    rwa [← he_coe] at hd
  have hcd_e : ContDiffAt ℂ ⊤ e (e.symm (w r)) := by
    have hc : ContDiffAt ℂ ⊤ (blaschkeProd u A) (e.symm (w r)) := hana_r.contDiffAt
    rwa [← he_coe] at hc
  have hcd_symm_C : ContDiffAt ℂ ⊤ e.symm (w r) :=
    e.contDiffAt_symm_deriv hderiv_r hw_tgt hhasDeriv_e hcd_e
  have hcd_symm_R : ContDiffAt ℝ ⊤ e.symm (w r) :=
    (hcd_symm_C.analyticAt.restrictScalars).contDiffAt
  have hw_cd : ContDiffAt ℝ ⊤ w r :=
    ((Complex.ofRealCLM.contDiff (n := (⊤ : WithTop ℕ∞))).mul
      (contDiff_const (c := Complex.exp ((t : ℂ) * Complex.I)))).contDiffAt
  exact hcd_symm_R.comp r hw_cd

/-- Uniqueness of continuous radial lifts along any connected radius set $s \subseteq (0, 1]$
disjoint from critical radii. -/
theorem eqOn_of_continuousOn_blaschkeProd_eq_noncrit_radial {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t : ℝ} {s : Set ℝ}
    (hs : IsConnected s) (hs_sub : s ⊆ Ioc (0 : ℝ) 1)
    (hs_ncrit : ∀ r ∈ s, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∉ criticalValues u A)
    {r₀ : ℝ} (hr₀ : r₀ ∈ s) {φ₁ φ₂ : ℝ → ℂ} (hφ₁_cont : ContinuousOn φ₁ s)
    (hφ₂_cont : ContinuousOn φ₂ s) (heq₀ : φ₁ r₀ = φ₂ r₀)
    (hφ₁_eq : ∀ r ∈ s, blaschkeProd u A (φ₁ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (hφ₂_eq : ∀ r ∈ s, blaschkeProd u A (φ₂ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    EqOn φ₁ φ₂ s := by
  let S : Set s := {x : s | φ₁ x = φ₂ x}
  have hS_ne : S.Nonempty := ⟨⟨r₀, hr₀⟩, heq₀⟩
  have hS_closed : IsClosed S := isClosed_eq hφ₁_cont.domRestrict hφ₂_cont.domRestrict
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r₁, hr₁⟩ (h_eq1 : φ₁ r₁ = φ₂ r₁)
    obtain ⟨L⟩ := exists_localSubintervalLift hA hne (hs_sub hr₁).1 (hs_sub hr₁).2
      (hs_ncrit r₁ hr₁) (hφ₁_eq r₁ hr₁)
    have h1_nhds : ∀ᶠ x : s in 𝓝 ⟨r₁, hr₁⟩, φ₁ x ∈ L.e.source := by
      refine hφ₁_cont.domRestrict.continuousAt (L.e.open_source.mem_nhds ?_)
      simpa using L.hz₁_src
    have h2_nhds : ∀ᶠ x : s in 𝓝 ⟨r₁, hr₁⟩, φ₂ x ∈ L.e.source := by
      refine hφ₂_cont.domRestrict.continuousAt (L.e.open_source.mem_nhds ?_)
      simpa [h_eq1] using L.hz₁_src
    filter_upwards [h1_nhds, h2_nhds] with x hx1 hx2
    change φ₁ x = φ₂ x
    have hBx : blaschkeProd u A (φ₁ x) = blaschkeProd u A (φ₂ x) :=
      (hφ₁_eq x x.2).trans (hφ₂_eq x x.2).symm
    rw [← L.he_coe] at hBx
    calc φ₁ x = L.e.symm (L.e (φ₁ x)) := (L.e.left_inv hx1).symm
      _ = L.e.symm (L.e (φ₂ x)) := congrArg L.e.symm hBx
      _ = φ₂ x := L.e.left_inv hx2
  have : ConnectedSpace s := Subtype.connectedSpace hs
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro r hr
  exact (show (⟨r, hr⟩ : s) ∈ S by rw [hS_univ]; exact trivial)

/-- Along any differentiable radial ODE solution $\chi : J \to \Omega$ on an open convex set
$J \subseteq (0, \infty)$, the ratio $\mathrm{B}(\chi(r)) / r$ is constant on $J$. -/
theorem blaschkeProd_div_eq_const_of_ode {u : Circle} {A : Multiset ℂ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hJ_pos : J ⊆ Ioi (0 : ℝ))
    {r₀ : ℝ} (hr₀ : r₀ ∈ J) {χ : ℝ → ℂ}
    (hχ_mem : MapsTo χ J (regularDomain u A))
    (hχ_deriv : ∀ r ∈ J, HasDerivAt χ (deriv χ r) r)
    (hχ_ode : ∀ r ∈ J, deriv χ r = blaschkeRatio u A (χ r) / (r : ℂ)) :
    ∀ r ∈ J, blaschkeProd u A (χ r) / (r : ℂ) = blaschkeProd u A (χ r₀) / (r₀ : ℂ) := by
  have hB_ana : AnalyticOnNhd ℂ (blaschkeProd u A) (poleFreeDisc A) :=
    analyticOnNhd_blaschkeProd_poleFreeDisc u A
  let H : ℝ → ℂ := fun s ↦ blaschkeProd u A (χ s) / (s : ℂ)
  have hH_deriv : ∀ r ∈ J, HasDerivAt H 0 r := by
    intro r hr
    have hr_pos : 0 < r := hJ_pos hr
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hB'_ne : deriv (blaschkeProd u A) (χ r) ≠ 0 :=
      deriv_blaschkeProd_ne_zero_of_mem_regularDomain (hχ_mem hr)
    have h1 : HasDerivAt (blaschkeProd u A) (deriv (blaschkeProd u A) (χ r)) (χ r) :=
      (hB_ana (χ r) (mem_regularDomain_iff.mp (hχ_mem hr)).1).differentiableAt.hasDerivAt
    have hquot : HasDerivAt H
        ((deriv (blaschkeProd u A) (χ r) * deriv χ r * (r : ℂ) -
            blaschkeProd u A (χ r) * 1) / (r : ℂ) ^ 2) r :=
      (h1.comp r (hχ_deriv r hr)).div Complex.ofRealCLM.hasDerivAt hr_ne
    convert hquot using 1
    rw [hχ_ode r hr, blaschkeRatio_def]
    field_simp [hr_ne, hB'_ne]
    ring
  exact fun r hr ↦ hJ_open.is_const_of_deriv_eq_zero hJ_conv.isPreconnected
    (fun s hs ↦ (hH_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hH_deriv s hs).deriv) hr hr₀

private structure LocalBlaschkeInverse (u : Circle) (A : Multiset ℂ) (z : ℂ) where
  e : OpenPartialHomeomorph ℂ ℂ
  he_coe : (e : ℂ → ℂ) = blaschkeProd u A
  hz_src : z ∈ e.source
  hderiv_ne : deriv (blaschkeProd u A) z ≠ 0
  hana : AnalyticAt ℂ (blaschkeProd u A) z

private noncomputable def localBlaschkeInverse (u : Circle) (A : Multiset ℂ) {z : ℂ}
    (hz : z ∈ regularDomain u A) : LocalBlaschkeInverse u A z :=
  let hderiv_ne : deriv (blaschkeProd u A) z ≠ 0 :=
    deriv_blaschkeProd_ne_zero_of_mem_regularDomain hz
  let hana : AnalyticAt ℂ (blaschkeProd u A) z :=
    analyticOnNhd_blaschkeProd_poleFreeDisc u A z (mem_regularDomain_iff.mp hz).1
  let e : OpenPartialHomeomorph ℂ ℂ :=
    (hana.hasStrictDerivAt.hasStrictFDerivAt_equiv hderiv_ne).toOpenPartialHomeomorph
      (blaschkeProd u A)
  ⟨e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe _,
    HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, hderiv_ne, hana⟩

/-- **Section 2 (Trajectory uniqueness / dichotomy on open intervals)**: any two differentiable
trajectories $\chi_1, \chi_2 : \mathbb{R} \to \Omega$ of the radial differential equation
$\chi'(r) = f(\chi(r)) / r$ on an open convex set $J \subseteq (0, \infty)$ that meet at a point
$\chi_1(r_0) = \chi_2(r_0) = z_0 \in \Omega$ ($r_0 \in J$) coincide on all of $J$. -/
theorem ode_trajectory_eqOn_of_isOpen_convex {u : Circle} {A : Multiset ℂ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hJ_pos : J ⊆ Ioi (0 : ℝ))
    {r₀ : ℝ} (hr₀ : r₀ ∈ J) {z₀ : ℂ} {χ₁ χ₂ : ℝ → ℂ}
    (hχ₁_mem : MapsTo χ₁ J (regularDomain u A))
    (hχ₂_mem : MapsTo χ₂ J (regularDomain u A))
    (hχ₁_deriv : ∀ r ∈ J, HasDerivAt χ₁ (deriv χ₁ r) r)
    (hχ₂_deriv : ∀ r ∈ J, HasDerivAt χ₂ (deriv χ₂ r) r)
    (hχ₁_r₀ : χ₁ r₀ = z₀) (hχ₂_r₀ : χ₂ r₀ = z₀)
    (hχ₁_ode : ∀ r ∈ J, deriv χ₁ r = blaschkeRatio u A (χ₁ r) / (r : ℂ))
    (hχ₂_ode : ∀ r ∈ J, deriv χ₂ r = blaschkeRatio u A (χ₂ r) / (r : ℂ)) :
    EqOn χ₁ χ₂ J := by
  have hB_same : ∀ r ∈ J, blaschkeProd u A (χ₁ r) = blaschkeProd u A (χ₂ r) := by
    intro r hr
    have hr_pos : 0 < r := hJ_pos hr
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have h1 := blaschkeProd_div_eq_const_of_ode hJ_open hJ_conv hJ_pos hr₀
      hχ₁_mem hχ₁_deriv hχ₁_ode r hr
    have h2 := blaschkeProd_div_eq_const_of_ode hJ_open hJ_conv hJ_pos hr₀
      hχ₂_mem hχ₂_deriv hχ₂_ode r hr
    rw [hχ₁_r₀] at h1
    rw [hχ₂_r₀] at h2
    have h12 : blaschkeProd u A (χ₁ r) / (r : ℂ) = blaschkeProd u A (χ₂ r) / (r : ℂ) :=
      h1.trans h2.symm
    calc blaschkeProd u A (χ₁ r)
        = (blaschkeProd u A (χ₁ r) / (r : ℂ)) * (r : ℂ) := (div_mul_cancel₀ _ hr_ne).symm
      _ = (blaschkeProd u A (χ₂ r) / (r : ℂ)) * (r : ℂ) := by rw [h12]
      _ = blaschkeProd u A (χ₂ r) := div_mul_cancel₀ _ hr_ne
  let S : Set J := {x : J | χ₁ x = χ₂ x}
  have hS_ne : S.Nonempty := ⟨⟨r₀, hr₀⟩, hχ₁_r₀.trans hχ₂_r₀.symm⟩
  have hχ₁_cont : ContinuousOn χ₁ J := fun r hr ↦ (hχ₁_deriv r hr).continuousAt.continuousWithinAt
  have hχ₂_cont : ContinuousOn χ₂ J := fun r hr ↦ (hχ₂_deriv r hr).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := isClosed_eq hχ₁_cont.domRestrict hχ₂_cont.domRestrict
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r, hr⟩ (h_eq : χ₁ r = χ₂ r)
    let L := localBlaschkeInverse u A (hχ₁_mem hr)
    let e := L.e
    have he_coe : (e : ℂ → ℂ) = blaschkeProd u A := L.he_coe
    have hsrc : χ₁ r ∈ e.source := L.hz_src
    have h1_nhds : ∀ᶠ x : J in 𝓝 ⟨r, hr⟩, χ₁ x ∈ e.source :=
      hχ₁_cont.domRestrict.continuousAt (e.open_source.mem_nhds (by simpa using hsrc))
    have h2_nhds : ∀ᶠ x : J in 𝓝 ⟨r, hr⟩, χ₂ x ∈ e.source :=
      hχ₂_cont.domRestrict.continuousAt (e.open_source.mem_nhds (by simpa [h_eq] using hsrc))
    filter_upwards [h1_nhds, h2_nhds] with x hx1 hx2
    change χ₁ x = χ₂ x
    have hBx : blaschkeProd u A (χ₁ x) = blaschkeProd u A (χ₂ x) := hB_same x x.2
    rw [← he_coe] at hBx
    calc χ₁ x = e.symm (e (χ₁ x)) := (e.left_inv hx1).symm
      _ = e.symm (e (χ₂ x)) := congrArg e.symm hBx
      _ = χ₂ x := e.left_inv hx2
  have : ConnectedSpace J := Subtype.connectedSpace (hJ_conv.isConnected ⟨r₀, hr₀⟩)
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro r hr
  exact (show (⟨r, hr⟩ : J) ∈ S by rw [hS_univ]; exact trivial)

/-- **Section 2 (Trajectory uniqueness / dichotomy)**: any two differentiable trajectories
$\chi_1, \chi_2 : \mathbb{R} \to \Omega$ of the radial differential equation
$\chi'(r) = f(\chi(r)) / r$ on an open interval $J = (r_1, r_2) \subset (0, \infty)$ that meet at
a point $\chi_1(r_0) = \chi_2(r_0) = z_0 \in \Omega$ ($r_0 \in J$) coincide on all of $J$. -/
theorem ode_trajectory_eqOn_Ioo {u : Circle} {A : Multiset ℂ} {r₁ r₂ r₀ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₀ : r₀ ∈ Ioo r₁ r₂) {z₀ : ℂ}
    {χ₁ χ₂ : ℝ → ℂ}
    (hχ₁_mem : MapsTo χ₁ (Ioo r₁ r₂) (regularDomain u A))
    (hχ₂_mem : MapsTo χ₂ (Ioo r₁ r₂) (regularDomain u A))
    (hχ₁_deriv : ∀ r ∈ Ioo r₁ r₂, HasDerivAt χ₁ (deriv χ₁ r) r)
    (hχ₂_deriv : ∀ r ∈ Ioo r₁ r₂, HasDerivAt χ₂ (deriv χ₂ r) r)
    (hχ₁_r₀ : χ₁ r₀ = z₀) (hχ₂_r₀ : χ₂ r₀ = z₀)
    (hχ₁_ode : ∀ r ∈ Ioo r₁ r₂, deriv χ₁ r = blaschkeRatio u A (χ₁ r) / (r : ℂ))
    (hχ₂_ode : ∀ r ∈ Ioo r₁ r₂, deriv χ₂ r = blaschkeRatio u A (χ₂ r) / (r : ℂ)) :
    EqOn χ₁ χ₂ (Ioo r₁ r₂) :=
  ode_trajectory_eqOn_of_isOpen_convex isOpen_Ioo (convex_Ioo r₁ r₂)
    (fun _ hr ↦ lt_of_le_of_lt hr₁0 hr.1) hr₀ hχ₁_mem hχ₂_mem hχ₁_deriv hχ₂_deriv
    hχ₁_r₀ hχ₂_r₀ hχ₁_ode hχ₂_ode

private lemma glue_continuousOn_Icc_sub {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) (hfg : f b = g b) :
    ContinuousOn (fun r ↦ if r ≤ b then f r else g r) (Icc a c) := by
  have hunion : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc hab hbc).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine hf.congr fun r hr ↦ ?_
    simp [hr.2]
  · refine hg.congr fun r hr ↦ ?_
    rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · simp [hfg]
    · simp [not_le.mpr hlt]

private lemma exists_continuousOn_Icc_right_sub {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t r₀ b : ℝ} (hr₀0 : 0 < r₀)
    (hr₀b : r₀ ≤ b) (hb1 : b ≤ 1)
    (hncrit : ∀ r ∈ Icc r₀ b, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∉ criticalValues u A)
    {z₀ : ℂ} (hz₀_eq : blaschkeProd u A z₀ = (r₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc r₀ b) ∧ φ r₀ = z₀ ∧
      ∀ r ∈ Icc r₀ b, blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  let P : ℝ → Prop := fun c ↦
    ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc r₀ c) ∧ φ r₀ = z₀ ∧
      ∀ r ∈ Icc r₀ c, blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let E : Set ℝ := {c ∈ Icc r₀ b | P c}
  have hr₀_E : r₀ ∈ E := ⟨⟨le_rfl, hr₀b⟩, fun _ ↦ z₀, continuousOn_const, rfl, fun r hr ↦ by
    rw [le_antisymm hr.2 hr.1]
    exact hz₀_eq⟩
  have hE_bdd : BddAbove E := ⟨b, fun _ hc ↦ hc.1.2⟩
  let c_star : ℝ := sSup E
  have hc_star_ge : r₀ ≤ c_star := le_csSup hE_bdd hr₀_E
  have hc_star_le : c_star ≤ b := csSup_le ⟨r₀, hr₀_E⟩ (fun _ hc ↦ hc.1.2)
  have hc_star_P : P c_star := by
    by_cases h_mem : c_star ∈ E
    · exact h_mem.2
    · obtain ⟨u_seq, hu_mono, hu_tendsto, hu_mem⟩ :=
        exists_seq_tendsto_sSup ⟨r₀, hr₀_E⟩ hE_bdd
      have h_lt : ∀ m : ℕ, u_seq m < c_star := fun m ↦
        lt_of_le_of_ne (le_csSup hE_bdd (hu_mem m)) (fun heq ↦ h_mem (heq ▸ hu_mem m))
      have hr₀_lt_c_star : r₀ < c_star := lt_of_le_of_lt (hu_mem 0).1.1 (h_lt 0)
      let φ_seq : ℕ → ℝ → ℂ := fun m ↦ (hu_mem m).2.choose
      have hφ_cont : ∀ m, ContinuousOn (φ_seq m) (Icc r₀ (u_seq m)) :=
        fun m ↦ (hu_mem m).2.choose_spec.1
      have hφ_r₀ : ∀ m, φ_seq m r₀ = z₀ := fun m ↦ (hu_mem m).2.choose_spec.2.1
      have hφ_eq : ∀ m, ∀ r ∈ Icc r₀ (u_seq m),
          blaschkeProd u A (φ_seq m r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
        fun m ↦ (hu_mem m).2.choose_spec.2.2
      have hseq_sub : ∀ k : ℕ, ∃ m : ℕ, c_star - 1 / ((k : ℝ) + 1) < u_seq m := by
        intro k
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tendsto (1 / ((k : ℝ) + 1)) hpos
        refine ⟨N, ?_⟩
        have hdist := hN N le_rfl
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hE_bdd (hu_mem N))), neg_sub]
          at hdist
        linarith
      let ψ : ℕ → ℕ := fun k ↦ (hseq_sub k).choose
      have hψ_gt : ∀ k : ℕ, c_star - 1 / ((k : ℝ) + 1) < u_seq (ψ k) :=
        fun k ↦ (hseq_sub k).choose_spec
      have h_comp_bdd : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
      have h_mem_cb : ∀ k : ℕ, φ_seq (ψ k) (u_seq (ψ k)) ∈ closedBall (0 : ℂ) 1 := by
        intro k
        exact mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne
          (lt_of_lt_of_le hr₀0 (hu_mem (ψ k)).1.1) ((hu_mem (ψ k)).1.2.trans hb1)
          (hφ_eq (ψ k) (u_seq (ψ k)) (right_mem_Icc.mpr (hu_mem (ψ k)).1.1))
      obtain ⟨z_star, hz_star_cb, α, hα_mono, hα_tendsto⟩ :=
        h_comp_bdd.tendsto_subseq h_mem_cb
      have h_lim_u : Tendsto (fun j ↦ u_seq (ψ (α j))) atTop (𝓝 c_star) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
        refine ⟨K, fun j hj ↦ ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hE_bdd (hu_mem (ψ (α j))))),
          neg_sub]
        have h1 : 1 / ε < (α j : ℝ) + 1 := by
          have : (K : ℝ) ≤ (α j : ℝ) := Nat.cast_le.mpr (hj.trans (hα_mono.id_le j))
          linarith
        have h2 : 1 / ((α j : ℝ) + 1) < ε := (div_lt_comm₀ hε (by positivity)).mp h1
        linarith [hψ_gt (α j)]
      have hBz_star : blaschkeProd u A z_star =
          (c_star : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
        have hB_cont : ContinuousAt (blaschkeProd u A) z_star := by
          have heq : blaschkeProd u A = Complex.blaschkeProduct u A :=
            funext (blaschkeProd_eq_blaschkeProduct u A)
          rw [heq]
          exact (Complex.analyticOnNhd_blaschkeProduct_closedBall u hA z_star
            hz_star_cb).continuousAt
        have h_lim1 : Tendsto (fun j ↦ blaschkeProd u A (φ_seq (ψ (α j)) (u_seq (ψ (α j)))))
            atTop (𝓝 (blaschkeProd u A z_star)) := hB_cont.tendsto.comp hα_tendsto
        have h_lim2 : Tendsto (fun j ↦ (u_seq (ψ (α j)) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
            atTop (𝓝 ((c_star : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :=
          ((Complex.continuous_ofReal.tendsto c_star).comp h_lim_u).mul_const _
        have h_eq_fn : (fun j ↦ blaschkeProd u A (φ_seq (ψ (α j)) (u_seq (ψ (α j))))) =
            (fun j ↦ (u_seq (ψ (α j)) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
          funext fun j ↦ hφ_eq (ψ (α j)) (u_seq (ψ (α j)))
            (right_mem_Icc.mpr (hu_mem (ψ (α j))).1.1)
        rw [h_eq_fn] at h_lim1
        exact tendsto_nhds_unique h_lim1 h_lim2
      obtain ⟨L⟩ := exists_localSubintervalLift hA hne (lt_trans hr₀0 hr₀_lt_c_star)
        (hc_star_le.trans hb1) (hncrit c_star ⟨hc_star_ge, hc_star_le⟩) hBz_star
      obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open c_star L.hr₁_mem
      have h_ev_src : ∀ᶠ j in atTop, φ_seq (ψ (α j)) (u_seq (ψ (α j))) ∈ L.e.source :=
        hα_tendsto.eventually (L.e.open_source.mem_nhds L.hz₁_src)
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h_lim_u δ hδ_pos
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h_ev_src
      let j₁ := max N₁ N₂
      have hj₁_ball := hN₁ j₁ (le_max_left _ _)
      have hj₁_src := hN₂ j₁ (le_max_right _ _)
      let k₁ := ψ (α j₁)
      let φ_loc : ℝ → ℂ := fun s ↦ L.e.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      have hIcc_sub_V : Icc (u_seq k₁) c_star ⊆ L.V := by
        intro s hs
        apply hball_sub
        rw [Metric.mem_ball, Real.dist_eq]
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hE_bdd (hu_mem k₁))), neg_sub]
          at hj₁_ball
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
        linarith [hs.1]
      have hφ_loc_cont : ContinuousOn φ_loc (Icc (u_seq k₁) c_star) := fun s hs ↦
        (L.hV_smooth s ⟨hIcc_sub_V hs, lt_of_lt_of_le hr₀0 ((hu_mem k₁).1.1.trans hs.1),
          (hs.2.trans hc_star_le).trans hb1⟩
          (hncrit s
            ⟨(hu_mem k₁).1.1.trans hs.1, hs.2.trans hc_star_le⟩)).continuousAt.continuousWithinAt
      have h_glue_pt₁ : φ_seq k₁ (u_seq k₁) = φ_loc (u_seq k₁) := by
        dsimp only [φ_loc]
        have hb_eq_e : L.e (φ_seq k₁ (u_seq k₁)) =
            (u_seq k₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
          rw [L.he_coe]
          exact hφ_eq k₁ (u_seq k₁) (right_mem_Icc.mpr (hu_mem k₁).1.1)
        rw [← hb_eq_e, L.e.left_inv hj₁_src]
      refine ⟨fun s ↦ if s ≤ u_seq k₁ then φ_seq k₁ s else φ_loc s,
        glue_continuousOn_Icc_sub (hu_mem k₁).1.1 (le_csSup hE_bdd (hu_mem k₁))
          (hφ_cont k₁) hφ_loc_cont h_glue_pt₁, ?_, ?_⟩
      · simp [(hu_mem k₁).1.1, hφ_r₀ k₁]
      · intro s hs
        dsimp only
        split_ifs with hsb
        · exact hφ_eq k₁ s ⟨hs.1, hsb⟩
        · have hsV : s ∈ L.V := hIcc_sub_V ⟨le_of_not_ge hsb, hs.2⟩
          dsimp only [φ_loc]
          rw [← L.he_coe, L.e.right_inv (L.hV_maps s hsV)]
  by_cases hc_star_eq : c_star = b
  · rwa [hc_star_eq] at hc_star_P
  · have hc_star_lt : c_star < b := lt_of_le_of_ne hc_star_le hc_star_eq
    obtain ⟨φ_star, hφ_star_cont, hφ_star_r₀, hφ_star_eq⟩ := hc_star_P
    obtain ⟨L⟩ := exists_localSubintervalLift hA hne (lt_of_lt_of_le hr₀0 hc_star_ge)
      (hc_star_le.trans hb1) (hncrit c_star ⟨hc_star_ge, hc_star_le⟩)
      (hφ_star_eq c_star ⟨hc_star_ge, le_rfl⟩)
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open c_star L.hr₁_mem
    let c' : ℝ := min b (c_star + δ / 2)
    have hc_star_lt_c' : c_star < c' := lt_min hc_star_lt (by linarith)
    have hc'_le_b : c' ≤ b := min_le_left _ _
    let φ_loc : ℝ → ℂ := fun s ↦ L.e.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hIcc_sub_V : Icc c_star c' ⊆ L.V := by
      intro s hs
      apply hball_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : c' ≤ c_star + δ / 2 := min_le_right _ _
      linarith [hs.2]
    have hφ_loc_cont : ContinuousOn φ_loc (Icc c_star c') := fun s hs ↦
      (L.hV_smooth s ⟨hIcc_sub_V hs, lt_of_lt_of_le hr₀0 (hc_star_ge.trans hs.1),
        (hs.2.trans hc'_le_b).trans hb1⟩
        (hncrit s ⟨hc_star_ge.trans hs.1, hs.2.trans hc'_le_b⟩)).continuousAt.continuousWithinAt
    have hc'_E : c' ∈ E := by
      refine ⟨⟨hc_star_ge.trans hc_star_lt_c'.le, hc'_le_b⟩,
        fun s ↦ if s ≤ c_star then φ_star s else φ_loc s,
        glue_continuousOn_Icc_sub hc_star_ge hc_star_lt_c'.le hφ_star_cont hφ_loc_cont
          L.he_symm_w.symm, ?_, ?_⟩
      · simp [hc_star_ge, hφ_star_r₀]
      · intro s hs
        dsimp only
        split_ifs with hsb
        · exact hφ_star_eq s ⟨hs.1, hsb⟩
        · have hsV : s ∈ L.V := hIcc_sub_V ⟨le_of_not_ge hsb, hs.2⟩
          dsimp only [φ_loc]
          rw [← L.he_coe, L.e.right_inv (L.hV_maps s hsV)]
    exact False.elim (not_lt_of_ge (le_csSup hE_bdd hc'_E) hc_star_lt_c')

private lemma exists_continuousOn_Icc_left_sub {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t a r₀ : ℝ} (ha0 : 0 < a)
    (har₀ : a ≤ r₀) (hr₀1 : r₀ ≤ 1)
    (hncrit : ∀ r ∈ Icc a r₀, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∉ criticalValues u A)
    {z₀ : ℂ} (hz₀_eq : blaschkeProd u A z₀ = (r₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc a r₀) ∧ φ r₀ = z₀ ∧
      ∀ r ∈ Icc a r₀, blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  let P : ℝ → Prop := fun c ↦
    ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc c r₀) ∧ φ r₀ = z₀ ∧
      ∀ r ∈ Icc c r₀, blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let E : Set ℝ := {c ∈ Icc a r₀ | P c}
  have hr₀_E : r₀ ∈ E := ⟨⟨har₀, le_rfl⟩, fun _ ↦ z₀, continuousOn_const, rfl, fun r hr ↦ by
    rw [le_antisymm hr.2 hr.1]
    exact hz₀_eq⟩
  have hE_bdd : BddBelow E := ⟨a, fun _ hc ↦ hc.1.1⟩
  let c_star : ℝ := sInf E
  have hc_star_ge : a ≤ c_star := le_csInf ⟨r₀, hr₀_E⟩ (fun _ hc ↦ hc.1.1)
  have hc_star_le : c_star ≤ r₀ := csInf_le hE_bdd hr₀_E
  have hc_star_P : P c_star := by
    by_cases h_mem : c_star ∈ E
    · exact h_mem.2
    · obtain ⟨u_seq, hu_anti, hu_tendsto, hu_mem⟩ :=
        exists_seq_tendsto_sInf ⟨r₀, hr₀_E⟩ hE_bdd
      have h_gt : ∀ m : ℕ, c_star < u_seq m := fun m ↦
        lt_of_le_of_ne (csInf_le hE_bdd (hu_mem m)) (fun heq ↦ h_mem (heq.symm ▸ hu_mem m))
      have hc_star_lt_r₀ : c_star < r₀ := lt_of_lt_of_le (h_gt 0) (hu_mem 0).1.2
      let φ_seq : ℕ → ℝ → ℂ := fun m ↦ (hu_mem m).2.choose
      have hφ_cont : ∀ m, ContinuousOn (φ_seq m) (Icc (u_seq m) r₀) :=
        fun m ↦ (hu_mem m).2.choose_spec.1
      have hφ_r₀ : ∀ m, φ_seq m r₀ = z₀ := fun m ↦ (hu_mem m).2.choose_spec.2.1
      have hφ_eq : ∀ m, ∀ r ∈ Icc (u_seq m) r₀,
          blaschkeProd u A (φ_seq m r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
        fun m ↦ (hu_mem m).2.choose_spec.2.2
      have hseq_sub : ∀ k : ℕ, ∃ m : ℕ, u_seq m < c_star + 1 / ((k : ℝ) + 1) := by
        intro k
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tendsto (1 / ((k : ℝ) + 1)) hpos
        refine ⟨N, ?_⟩
        have hdist := hN N le_rfl
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hE_bdd (hu_mem N)))] at hdist
        linarith
      let ψ : ℕ → ℕ := fun k ↦ (hseq_sub k).choose
      have hψ_lt : ∀ k : ℕ, u_seq (ψ k) < c_star + 1 / ((k : ℝ) + 1) :=
        fun k ↦ (hseq_sub k).choose_spec
      have h_comp_bdd : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
      have h_mem_cb : ∀ k : ℕ, φ_seq (ψ k) (u_seq (ψ k)) ∈ closedBall (0 : ℂ) 1 := by
        intro k
        exact mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne
          (lt_of_lt_of_le ha0 (hu_mem (ψ k)).1.1) ((hu_mem (ψ k)).1.2.trans hr₀1)
          (hφ_eq (ψ k) (u_seq (ψ k)) (left_mem_Icc.mpr (hu_mem (ψ k)).1.2))
      obtain ⟨z_star, hz_star_cb, α, hα_mono, hα_tendsto⟩ :=
        h_comp_bdd.tendsto_subseq h_mem_cb
      have h_lim_u : Tendsto (fun j ↦ u_seq (ψ (α j))) atTop (𝓝 c_star) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
        refine ⟨K, fun j hj ↦ ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hE_bdd (hu_mem (ψ (α j)))))]
        have h1 : 1 / ε < (α j : ℝ) + 1 := by
          have : (K : ℝ) ≤ (α j : ℝ) := Nat.cast_le.mpr (hj.trans (hα_mono.id_le j))
          linarith
        have h2 : 1 / ((α j : ℝ) + 1) < ε := (div_lt_comm₀ hε (by positivity)).mp h1
        linarith [hψ_lt (α j)]
      have hBz_star : blaschkeProd u A z_star =
          (c_star : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
        have hB_cont : ContinuousAt (blaschkeProd u A) z_star := by
          have heq : blaschkeProd u A = Complex.blaschkeProduct u A :=
            funext (blaschkeProd_eq_blaschkeProduct u A)
          rw [heq]
          exact (Complex.analyticOnNhd_blaschkeProduct_closedBall u hA z_star
            hz_star_cb).continuousAt
        have h_lim1 : Tendsto (fun j ↦ blaschkeProd u A (φ_seq (ψ (α j)) (u_seq (ψ (α j)))))
            atTop (𝓝 (blaschkeProd u A z_star)) := hB_cont.tendsto.comp hα_tendsto
        have h_lim2 : Tendsto (fun j ↦ (u_seq (ψ (α j)) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
            atTop (𝓝 ((c_star : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :=
          ((Complex.continuous_ofReal.tendsto c_star).comp h_lim_u).mul_const _
        have h_eq_fn : (fun j ↦ blaschkeProd u A (φ_seq (ψ (α j)) (u_seq (ψ (α j))))) =
            (fun j ↦ (u_seq (ψ (α j)) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
          funext fun j ↦ hφ_eq (ψ (α j)) (u_seq (ψ (α j)))
            (left_mem_Icc.mpr (hu_mem (ψ (α j))).1.2)
        rw [h_eq_fn] at h_lim1
        exact tendsto_nhds_unique h_lim1 h_lim2
      obtain ⟨L⟩ := exists_localSubintervalLift hA hne (lt_of_lt_of_le ha0 hc_star_ge)
        (hc_star_le.trans hr₀1) (hncrit c_star ⟨hc_star_ge, hc_star_le⟩) hBz_star
      obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open c_star L.hr₁_mem
      have h_ev_src : ∀ᶠ j in atTop, φ_seq (ψ (α j)) (u_seq (ψ (α j))) ∈ L.e.source :=
        hα_tendsto.eventually (L.e.open_source.mem_nhds L.hz₁_src)
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h_lim_u δ hδ_pos
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h_ev_src
      let j₁ := max N₁ N₂
      have hj₁_ball := hN₁ j₁ (le_max_left _ _)
      have hj₁_src := hN₂ j₁ (le_max_right _ _)
      let k₁ := ψ (α j₁)
      let φ_loc : ℝ → ℂ := fun s ↦ L.e.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      have hIcc_sub_V : Icc c_star (u_seq k₁) ⊆ L.V := by
        intro s hs
        apply hball_sub
        rw [Metric.mem_ball, Real.dist_eq]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hE_bdd (hu_mem k₁)))] at hj₁_ball
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2]
      have hφ_loc_cont : ContinuousOn φ_loc (Icc c_star (u_seq k₁)) := fun s hs ↦
        (L.hV_smooth s ⟨hIcc_sub_V hs, lt_of_lt_of_le ha0 (hc_star_ge.trans hs.1),
          (hs.2.trans (hu_mem k₁).1.2).trans hr₀1⟩
          (hncrit s
            ⟨hc_star_ge.trans hs.1, hs.2.trans (hu_mem k₁).1.2⟩)).continuousAt.continuousWithinAt
      have h_glue_pt₁ : φ_loc (u_seq k₁) = φ_seq k₁ (u_seq k₁) := by
        dsimp only [φ_loc]
        have hb_eq_e : L.e (φ_seq k₁ (u_seq k₁)) =
            (u_seq k₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
          rw [L.he_coe]
          exact hφ_eq k₁ (u_seq k₁) (left_mem_Icc.mpr (hu_mem k₁).1.2)
        rw [← hb_eq_e, L.e.left_inv hj₁_src]
      refine ⟨fun s ↦ if s ≤ u_seq k₁ then φ_loc s else φ_seq k₁ s,
        glue_continuousOn_Icc_sub (csInf_le hE_bdd (hu_mem k₁)) (hu_mem k₁).1.2
          hφ_loc_cont (hφ_cont k₁) h_glue_pt₁, ?_, ?_⟩
      · dsimp only
        split_ifs with hle
        · have hu_eq : u_seq k₁ = r₀ := le_antisymm (hu_mem k₁).1.2 hle
          rw [← hu_eq, h_glue_pt₁, hu_eq, hφ_r₀ k₁]
        · exact hφ_r₀ k₁
      · intro s hs
        dsimp only
        split_ifs with hsb
        · have hsV : s ∈ L.V := hIcc_sub_V ⟨hs.1, hsb⟩
          dsimp only [φ_loc]
          rw [← L.he_coe, L.e.right_inv (L.hV_maps s hsV)]
        · exact hφ_eq k₁ s ⟨le_of_not_ge hsb, hs.2⟩
  by_cases hc_star_eq : c_star = a
  · rwa [hc_star_eq] at hc_star_P
  · have hc_star_gt : a < c_star := lt_of_le_of_ne hc_star_ge (Ne.symm hc_star_eq)
    obtain ⟨φ_star, hφ_star_cont, hφ_star_r₀, hφ_star_eq⟩ := hc_star_P
    obtain ⟨L⟩ := exists_localSubintervalLift hA hne (lt_of_lt_of_le ha0 hc_star_ge)
      (hc_star_le.trans hr₀1) (hncrit c_star ⟨hc_star_ge, hc_star_le⟩)
      (hφ_star_eq c_star ⟨le_rfl, hc_star_le⟩)
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open c_star L.hr₁_mem
    let c' : ℝ := max a (c_star - δ / 2)
    have hc'_lt_c_star : c' < c_star := max_lt hc_star_gt (by linarith)
    have ha_le_c' : a ≤ c' := le_max_left _ _
    let φ_loc : ℝ → ℂ := fun s ↦ L.e.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hIcc_sub_V : Icc c' c_star ⊆ L.V := by
      intro s hs
      apply hball_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      have : c_star - δ / 2 ≤ c' := le_max_right _ _
      linarith [hs.1]
    have hφ_loc_cont : ContinuousOn φ_loc (Icc c' c_star) := fun s hs ↦
      (L.hV_smooth s ⟨hIcc_sub_V hs, lt_of_lt_of_le ha0 (ha_le_c'.trans hs.1),
        (hs.2.trans hc_star_le).trans hr₀1⟩
        (hncrit s ⟨ha_le_c'.trans hs.1, hs.2.trans hc_star_le⟩)).continuousAt.continuousWithinAt
    have hc'_E : c' ∈ E := by
      refine ⟨⟨ha_le_c', hc'_lt_c_star.le.trans hc_star_le⟩,
        fun s ↦ if s ≤ c_star then φ_loc s else φ_star s,
        glue_continuousOn_Icc_sub hc'_lt_c_star.le hc_star_le hφ_loc_cont hφ_star_cont
          L.he_symm_w, ?_, ?_⟩
      · dsimp only
        split_ifs with hle
        · have hceq : c_star = r₀ := le_antisymm hc_star_le hle
          dsimp only [φ_loc]
          rw [← hceq, L.he_symm_w, hceq, hφ_star_r₀]
        · exact hφ_star_r₀
      · intro s hs
        dsimp only
        split_ifs with hsb
        · have hsV : s ∈ L.V := hIcc_sub_V ⟨hs.1, hsb⟩
          dsimp only [φ_loc]
          rw [← L.he_coe, L.e.right_inv (L.hV_maps s hsV)]
        · exact hφ_star_eq s ⟨le_of_not_ge hsb, hs.2⟩
    exact False.elim (not_lt_of_ge (csInf_le hE_bdd hc'_E) hc'_lt_c_star)

/-- **Section 2, Eq. (9) (Maximal smooth lifts on critical-ray subintervals)**: for any angle
$t \in \mathbb{R}$, any non-critical open radial subinterval $\widehat{J} = (a, b) \subseteq (0, 1)$
(`IsNoncriticalRadialIoo u A t a b`), any interior radius $r_0 \in (a, b)$, and any initial point
$z_0 \in \overline{\mathbb{D}}$ with $\mathrm{B}(z_0) = r_0 e^{it}$, there exists a smooth
($C^\infty$) lift $\varphi : \mathbb{R} \to \mathbb{C}$ on $(a, b)$ satisfying
$\varphi(r_0) = z_0$, $\mathrm{B}(\varphi(r)) = r e^{it}$, $\varphi(r) \in \Omega$, and the radial
differential equation $\varphi'(r) = f(\varphi(r)) / r$ for all $r \in (a, b)$. -/
theorem exists_smooth_radialLift_on_Ioo {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t a b r₀ : ℝ}
    (hJ : IsNoncriticalRadialIoo u A t a b) (hr₀ : r₀ ∈ Ioo a b) {z₀ : ℂ}
    (hz₀_ball : z₀ ∈ closedBall (0 : ℂ) 1)
    (hz₀_eq : blaschkeProd u A z₀ = (r₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    ∃ φ : ℝ → ℂ,
      ContDiffOn ℝ ⊤ φ (Ioo a b) ∧
      φ r₀ = z₀ ∧
      (∀ r ∈ Ioo a b, blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∧
      (∀ r ∈ Ioo a b, φ r ∈ regularDomain u A) ∧
      (∀ r ∈ Ioo a b, deriv φ r = blaschkeRatio u A (φ r) / (r : ℂ)) := by
  have _ := hz₀_ball
  obtain ⟨ha0, hab, hb1, hdisj⟩ := hJ
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt ha0 hr₀.1
  have hr₀_le1 : r₀ ≤ 1 := hr₀.2.le.trans hb1
  have hncrit_Ioo : ∀ r ∈ Ioo a b,
      (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∉ criticalValues u A := by
    intro r hr hcrit
    exact Set.disjoint_left.mp hdisj hr ⟨⟨ha0.trans hr.1.le, hr.2.le.trans hb1⟩, hcrit⟩
  let uR : ℕ → ℝ := fun n ↦ max r₀ (b - (b - r₀) / ((n : ℝ) + 2))
  let uL : ℕ → ℝ := fun n ↦ min r₀ (a + (r₀ - a) / ((n : ℝ) + 2))
  have huR_lt_b : ∀ n : ℕ, uR n < b := fun n ↦
    max_lt hr₀.2 (sub_lt_self b (div_pos (sub_pos.mpr hr₀.2) (by positivity)))
  have huR_ge : ∀ n : ℕ, r₀ ≤ uR n := fun n ↦ le_max_left _ _
  have huL_gt_a : ∀ n : ℕ, a < uL n := fun n ↦
    lt_min hr₀.1 (lt_add_of_pos_right a (div_pos (sub_pos.mpr hr₀.1) (by positivity)))
  have huL_le : ∀ n : ℕ, uL n ≤ r₀ := fun n ↦ min_le_left _ _
  have h_right : ∀ n : ℕ, ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc r₀ (uR n)) ∧ φ r₀ = z₀ ∧
      ∀ r ∈ Icc r₀ (uR n),
        blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro n
    exact exists_continuousOn_Icc_right_sub hA hne hr₀_pos (huR_ge n)
      ((huR_lt_b n).le.trans hb1)
      (fun r hr ↦ hncrit_Ioo r ⟨lt_of_lt_of_le hr₀.1 hr.1, lt_of_le_of_lt hr.2 (huR_lt_b n)⟩)
      hz₀_eq
  have h_left : ∀ n : ℕ, ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc (uL n) r₀) ∧ φ r₀ = z₀ ∧
      ∀ r ∈ Icc (uL n) r₀,
        blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro n
    exact exists_continuousOn_Icc_left_sub hA hne (lt_of_le_of_lt ha0 (huL_gt_a n)) (huL_le n)
      hr₀_le1
      (fun r hr ↦ hncrit_Ioo r ⟨lt_of_lt_of_le (huL_gt_a n) hr.1, lt_of_le_of_lt hr.2 hr₀.2⟩)
      hz₀_eq
  have hex_n : ∀ r ∈ Ioo a b, ∃ n : ℕ, r ∈ Icc (uL n) (uR n) := by
    intro r hr
    by_cases hle : r₀ ≤ r
    · obtain ⟨n, hn⟩ := exists_nat_gt ((b - r₀) / (b - r))
      refine ⟨n, (huL_le n).trans hle, le_max_of_le_right ?_⟩
      have hbr_pos : 0 < b - r := sub_pos.mpr hr.2
      have h1 : (b - r₀) / (b - r) < (n : ℝ) + 2 := by linarith
      have h2 : (b - r₀) / ((n : ℝ) + 2) < b - r := (div_lt_comm₀ hbr_pos (by positivity)).mp h1
      linarith
    · push Not at hle
      obtain ⟨n, hn⟩ := exists_nat_gt ((r₀ - a) / (r - a))
      refine ⟨n, min_le_of_right_le ?_, hle.le.trans (huR_ge n)⟩
      have hra_pos : 0 < r - a := sub_pos.mpr hr.1
      have h1 : (r₀ - a) / (r - a) < (n : ℝ) + 2 := by linarith
      have h2 : (r₀ - a) / ((n : ℝ) + 2) < r - a := (div_lt_comm₀ hra_pos (by positivity)).mp h1
      linarith
  let ψ_n : ℕ → ℝ → ℂ := fun n ↦
    fun r ↦ if r ≤ r₀ then (h_left n).choose r else (h_right n).choose r
  have hψ_n_cont : ∀ n : ℕ, ContinuousOn (ψ_n n) (Icc (uL n) (uR n)) := fun n ↦
    glue_continuousOn_Icc_sub (huL_le n) (huR_ge n) (h_left n).choose_spec.1
      (h_right n).choose_spec.1 ((h_left n).choose_spec.2.1.trans (h_right n).choose_spec.2.1.symm)
  have hψ_n_r₀ : ∀ n : ℕ, ψ_n n r₀ = z₀ := fun n ↦ by
    simp only [ψ_n, le_rfl, ↓reduceIte]
    exact (h_left n).choose_spec.2.1
  have hψ_n_eq : ∀ n : ℕ, ∀ r ∈ Icc (uL n) (uR n),
      blaschkeProd u A (ψ_n n r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro n r hr
    dsimp only [ψ_n]
    split_ifs with hle
    · exact (h_left n).choose_spec.2.2 r ⟨hr.1, hle⟩
    · exact (h_right n).choose_spec.2.2 r ⟨le_of_not_ge hle, hr.2⟩
  let φ_ext : ℝ → ℂ := fun r ↦
    if hr : r ∈ Ioo a b then ψ_n (hex_n r hr).choose r else z₀
  have hφ_ext_eq : ∀ r ∈ Ioo a b,
      blaschkeProd u A (φ_ext r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro r hr
    simp only [φ_ext, hr, ↓reduceDIte]
    exact hψ_n_eq _ r (hex_n r hr).choose_spec
  have hφ_ext_agree : ∀ n : ℕ, EqOn φ_ext (ψ_n n) (Icc (uL n) (uR n)) := by
    intro n r hr
    have hr_Ioo : r ∈ Ioo a b :=
      ⟨lt_of_lt_of_le (huL_gt_a n) hr.1, lt_of_le_of_lt hr.2 (huR_lt_b n)⟩
    simp only [φ_ext, hr_Ioo, ↓reduceDIte]
    let m := (hex_n r hr_Ioo).choose
    have hm_mem : r ∈ Icc (uL m) (uR m) := (hex_n r hr_Ioo).choose_spec
    let s : Set ℝ := Icc (uL n) (uR n) ∩ Icc (uL m) (uR m)
    have hs_conn : IsConnected s :=
      ((convex_Icc (uL n) (uR n)).inter (convex_Icc (uL m) (uR m))).isConnected
        ⟨r₀, ⟨huL_le n, huR_ge n⟩, ⟨huL_le m, huR_ge m⟩⟩
    have hs_sub : s ⊆ Ioc (0 : ℝ) 1 := by
      intro x hx
      have hx_Ioo : x ∈ Ioo a b :=
        ⟨lt_of_lt_of_le (huL_gt_a n) hx.1.1, lt_of_le_of_lt hx.1.2 (huR_lt_b n)⟩
      exact ⟨lt_of_le_of_lt ha0 hx_Ioo.1, hx_Ioo.2.le.trans hb1⟩
    have hs_ncrit : ∀ x ∈ s, (x : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∉ criticalValues u A :=
      fun x hx ↦ hncrit_Ioo x
        ⟨lt_of_lt_of_le (huL_gt_a n) hx.1.1, lt_of_le_of_lt hx.1.2 (huR_lt_b n)⟩
    exact eqOn_of_continuousOn_blaschkeProd_eq_noncrit_radial hA hne hs_conn hs_sub hs_ncrit
      ⟨⟨huL_le n, huR_ge n⟩, ⟨huL_le m, huR_ge m⟩⟩
      ((hψ_n_cont m).mono inter_subset_right) ((hψ_n_cont n).mono inter_subset_left)
      ((hψ_n_r₀ m).trans (hψ_n_r₀ n).symm)
      (fun x hx ↦ hψ_n_eq m x hx.2) (fun x hx ↦ hψ_n_eq n x hx.1) ⟨hr, hm_mem⟩
  have hφ_ext_r₀ : φ_ext r₀ = z₀ := by
    rw [hφ_ext_agree 0 ⟨huL_le 0, huR_ge 0⟩, hψ_n_r₀ 0]
  have hφ_ext_smooth : ContDiffOn ℝ ⊤ φ_ext (Ioo a b) := by
    intro r₁ hr₁
    obtain ⟨n, hn⟩ := hex_n r₁ hr₁
    have hn1_lt : uL (n + 1) < uL n := by
      have hpos : 0 < r₀ - a := sub_pos.mpr hr₀.1
      have hdiv : (r₀ - a) / (((n + 1 : ℕ) : ℝ) + 2) < (r₀ - a) / ((n : ℝ) + 2) :=
        div_lt_div_of_pos_left hpos (by positivity) (by push_cast; linarith)
      have h_le : uL (n + 1) ≤ a + (r₀ - a) / (((n + 1 : ℕ) : ℝ) + 2) := min_le_right _ _
      exact lt_min (lt_of_le_of_lt h_le (by
        have : (r₀ - a) / (((n + 1 : ℕ) : ℝ) + 2) < r₀ - a :=
          div_lt_self hpos (by push_cast; linarith)
        linarith)) (lt_of_le_of_lt h_le (add_lt_add_right hdiv a))
    have huR_lt_n1 : uR n < uR (n + 1) := by
      have hpos : 0 < b - r₀ := sub_pos.mpr hr₀.2
      have hdiv : (b - r₀) / (((n + 1 : ℕ) : ℝ) + 2) < (b - r₀) / ((n : ℝ) + 2) :=
        div_lt_div_of_pos_left hpos (by positivity) (by push_cast; linarith)
      have h_ge : b - (b - r₀) / (((n + 1 : ℕ) : ℝ) + 2) ≤ uR (n + 1) := le_max_right _ _
      exact max_lt (lt_of_lt_of_le (by
        have : (b - r₀) / (((n + 1 : ℕ) : ℝ) + 2) < b - r₀ :=
          div_lt_self hpos (by push_cast; linarith)
        linarith) h_ge) (lt_of_lt_of_le (sub_lt_sub_left hdiv b) h_ge)
    have hr₁_Ioo_n1 : r₁ ∈ Ioo (uL (n + 1)) (uR (n + 1)) :=
      ⟨lt_of_lt_of_le hn1_lt hn.1, lt_of_le_of_lt hn.2 huR_lt_n1⟩
    obtain ⟨L⟩ := exists_localSubintervalLift hA hne (lt_of_le_of_lt ha0 hr₁.1)
      (hr₁.2.le.trans hb1) (hncrit_Ioo r₁ hr₁) (hφ_ext_eq r₁ hr₁)
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open r₁ L.hr₁_mem
    let φ_loc : ℝ → ℂ := fun s ↦ L.e.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    let s : Set ℝ := Icc (uL (n + 1)) (uR (n + 1)) ∩ Metric.ball r₁ δ
    have hs_conn : IsConnected s :=
      ((convex_Icc (uL (n + 1)) (uR (n + 1))).inter (convex_ball r₁ δ)).isConnected
        ⟨r₁, ⟨Ioo_subset_Icc_self hr₁_Ioo_n1, Metric.mem_ball_self hδ_pos⟩⟩
    have hs_sub : s ⊆ Ioc (0 : ℝ) 1 := fun x hx ↦
      ⟨lt_of_le_of_lt ha0 (lt_of_lt_of_le (huL_gt_a (n + 1)) hx.1.1),
        (hx.1.2.trans (huR_lt_b (n + 1)).le).trans hb1⟩
    have hs_ncrit : ∀ x ∈ s, (x : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∉ criticalValues u A :=
      fun x hx ↦ hncrit_Ioo x
        ⟨lt_of_lt_of_le (huL_gt_a (n + 1)) hx.1.1, lt_of_le_of_lt hx.1.2 (huR_lt_b (n + 1))⟩
    have h_agree := eqOn_of_continuousOn_blaschkeProd_eq_noncrit_radial hA hne hs_conn hs_sub
      hs_ncrit ⟨Ioo_subset_Icc_self hr₁_Ioo_n1, Metric.mem_ball_self hδ_pos⟩
      (((hψ_n_cont (n + 1)).congr (hφ_ext_agree (n + 1))).mono inter_subset_left)
      (fun x hx ↦
        (L.hV_smooth x ⟨hball_sub hx.2, hs_sub hx⟩ (hs_ncrit x hx)).continuousAt.continuousWithinAt)
      L.he_symm_w.symm (fun x hx ↦ hφ_ext_eq x
        ⟨lt_of_lt_of_le (huL_gt_a (n + 1)) hx.1.1, lt_of_le_of_lt hx.1.2 (huR_lt_b (n + 1))⟩)
      (fun x hx ↦ by
        rw [← L.he_coe, L.e.right_inv (L.hV_maps x (hball_sub hx.2))])
    have hnhds_sub : s ∈ 𝓝 r₁ :=
      Filter.inter_mem (Icc_mem_nhds hr₁_Ioo_n1.1 hr₁_Ioo_n1.2) (Metric.ball_mem_nhds r₁ hδ_pos)
    have hev : φ_ext =ᶠ[𝓝 r₁] φ_loc := Filter.eventuallyEq_of_mem hnhds_sub h_agree
    exact ((L.hV_smooth r₁ ⟨L.hr₁_mem, lt_of_le_of_lt ha0 hr₁.1, hr₁.2.le.trans hb1⟩
      (hncrit_Ioo r₁ hr₁)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hφ_ext_reg : ∀ r ∈ Ioo a b, φ_ext r ∈ regularDomain u A := fun r hr ↦
    mem_regularDomain_of_blaschkeProd_eq_noncrit_radial hA hne (lt_of_le_of_lt ha0 hr.1)
      (hr.2.le.trans hb1) (hncrit_Ioo r hr) (hφ_ext_eq r hr)
  have hφ_ext_deriv : ∀ r ∈ Ioo a b, HasDerivAt φ_ext (deriv φ_ext r) r := fun r hr ↦
    ((hφ_ext_smooth r hr).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)
      |>.hasDerivAt
  refine ⟨φ_ext, hφ_ext_smooth, hφ_ext_r₀, hφ_ext_eq, hφ_ext_reg,
    (implicit_eq_iff_ode_Ioo ha0 hr₀ hz₀_eq hφ_ext_reg hφ_ext_deriv hφ_ext_r₀).mp hφ_ext_eq⟩

/-- Uniqueness of continuous radial lifts on any non-critical open subinterval
$\widehat{J} = (a, b) \subseteq (0, 1)$. -/
theorem uniqueOn_radialLift_on_Ioo {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t a b r₀ : ℝ}
    (hJ : IsNoncriticalRadialIoo u A t a b) (hr₀ : r₀ ∈ Ioo a b) {φ₁ φ₂ : ℝ → ℂ}
    (hφ₁_cont : ContinuousOn φ₁ (Ioo a b)) (hφ₂_cont : ContinuousOn φ₂ (Ioo a b))
    (heq₀ : φ₁ r₀ = φ₂ r₀)
    (hφ₁_eq : ∀ r ∈ Ioo a b,
      blaschkeProd u A (φ₁ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (hφ₂_eq : ∀ r ∈ Ioo a b,
      blaschkeProd u A (φ₂ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    EqOn φ₁ φ₂ (Ioo a b) := by
  obtain ⟨ha0, hab, hb1, hdisj⟩ := hJ
  have hncrit_Ioo : ∀ r ∈ Ioo a b,
      (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∉ criticalValues u A := by
    intro r hr hcrit
    exact Set.disjoint_left.mp hdisj hr ⟨⟨ha0.trans hr.1.le, hr.2.le.trans hb1⟩, hcrit⟩
  exact eqOn_of_continuousOn_blaschkeProd_eq_noncrit_radial hA hne
    ((convex_Ioo a b).isConnected ⟨r₀, hr₀⟩)
    (fun r hr ↦ ⟨lt_of_le_of_lt ha0 hr.1, hr.2.le.trans hb1⟩) hncrit_Ioo hr₀
    hφ₁_cont hφ₂_cont heq₀ hφ₁_eq hφ₂_eq

/-- **Section 2 (Agreement with Theorem 1 branches on $(0, 1)$)**: whenever $t \notin T_0$, any
continuous radial lift $\varphi$ on $\widehat{J} = (0, 1)$ passing through $\varphi_k(r_0, t)$
($r_0 \in (0, 1)$) agrees identically with $r \mapsto \varphi_k(r, t)$ on $(0, 1)$. -/
theorem radialInverseBranch_eqOn_maximal_lift_on_Ioo {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t : ℝ}
    (ht : t ∉ criticalParams u A) (k : Fin A.card) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    {φ : ℝ → ℂ} (hφ_cont : ContinuousOn φ (Ioo (0 : ℝ) 1))
    (hφ_r₀ : φ r₀ = radialInverseBranch u hA hne k ht ⟨r₀, hr₀.1.le, hr₀.2.le⟩)
    (hφ_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
      blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    EqOn φ
      (fun r : ℝ ↦ radialInverseBranch u hA hne k ht (Set.projIcc 0 1 zero_le_one r))
      (Ioo (0 : ℝ) 1) := by
  have hJ := isNoncriticalRadialIoo_zero_one_of_not_mem_criticalParams (u := u) (A := A) ht
  refine uniqueOn_radialLift_on_Ioo hA hne hJ hr₀ hφ_cont
    (((radialInverseBranch_continuous u hA hne k ht).comp continuous_projIcc).continuousOn)
    ?_ hφ_eq (fun r hr ↦ ?_)
  · rw [hφ_r₀, Set.projIcc_of_mem zero_le_one ⟨hr₀.1.le, hr₀.2.le⟩]
  · rw [Set.projIcc_of_mem zero_le_one ⟨hr.1.le, hr.2.le⟩]
    exact radialInverseBranch_spec u hA hne k ht ⟨r, hr.1.le, hr.2.le⟩

/-- **Section 2 (Trajectory coverage of $(\Omega \cap \mathbb{D}) \setminus \mathrm{B}^{-1}(K)$)**:
every point $z_0 \in \Omega \cap \mathbb{D}$ with $\mathrm{B}(z_0) \notin K$ lies on a smooth
radial ODE trajectory $\chi$ in $\Omega$ on an open radius interval
$J = (r_1, r_2) \subseteq (0, 1)$. -/
theorem exists_ode_trajectory_through_mem_regularDomain_inter_ball {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {z₀ : ℂ}
    (hz₀_reg : z₀ ∈ regularDomain u A) (hz₀_ball : z₀ ∈ ball (0 : ℂ) 1)
    (hBz₀_ncrit : blaschkeProd u A z₀ ∉ criticalValues u A) :
    ∃ (r₁ r₂ r₀ : ℝ) (χ : ℝ → ℂ),
      0 < r₁ ∧ r₀ ∈ Ioo r₁ r₂ ∧ r₂ ≤ 1 ∧
      ContDiffOn ℝ ⊤ χ (Ioo r₁ r₂) ∧
      MapsTo χ (Ioo r₁ r₂) (regularDomain u A) ∧
      χ r₀ = z₀ ∧
      ∀ r ∈ Ioo r₁ r₂, deriv χ r = blaschkeRatio u A (χ r) / (r : ℂ) := by
  set r₀ : ℝ := ‖blaschkeProd u A z₀‖
  have hBz₀_ne : blaschkeProd u A z₀ ≠ 0 := by
    intro h0
    rw [blaschkeProd_eq_blaschkeProduct] at h0
    have hz₀_A : z₀ ∈ A := (Complex.blaschkeProduct_eq_zero_iff u hA hz₀_ball).mp h0
    exact (mem_regularDomain_iff.mp hz₀_reg).2.1 hz₀_A
  have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hBz₀_ne
  have hr₀_lt1 : r₀ < 1 := by
    dsimp only [r₀]
    rw [blaschkeProd_eq_blaschkeProduct]
    exact Complex.norm_blaschkeProduct_lt_one u hA hne hz₀_ball
  obtain ⟨t₀, _, ht₀_exp, _⟩ :=
    exists_mem_unitIntervalI_exp_eq (Complex.arg (blaschkeProd u A z₀))
  have hBz₀_polar : blaschkeProd u A z₀ = (r₀ : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I) := by
    have hp := Complex.norm_mul_exp_arg_mul_I (blaschkeProd u A z₀)
    rw [← ht₀_exp] at hp
    exact hp.symm
  obtain ⟨L⟩ := exists_localSubintervalLift hA hne hr₀_pos hr₀_lt1.le
    (hBz₀_polar ▸ hBz₀_ncrit) hBz₀_polar
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open r₀ L.hr₁_mem
  have hfin_crit : (criticalRadiusSet u A t₀).Finite := finite_criticalRadiusSet u hA hne t₀
  have hr₀_not_crit : r₀ ∉ criticalRadiusSet u A t₀ := by
    intro hmem
    exact hBz₀_ncrit (hBz₀_polar ▸ hmem.2)
  have hopen_compl : IsOpen (criticalRadiusSet u A t₀)ᶜ := hfin_crit.isClosed.isOpen_compl
  obtain ⟨δ₂, hδ₂_pos, hball_compl⟩ := Metric.isOpen_iff.mp hopen_compl r₀ hr₀_not_crit
  let ε : ℝ := min (min (r₀ / 2) ((1 - r₀) / 2)) (min (δ / 2) (δ₂ / 2))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (half_pos hr₀_pos) (half_pos (sub_pos.mpr hr₀_lt1)))
      (lt_min (half_pos hδ_pos) (half_pos hδ₂_pos))
  let r₁ : ℝ := r₀ - ε
  let r₂ : ℝ := r₀ + ε
  have hr₁_pos : 0 < r₁ := by
    have : ε ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hr₂_le1 : r₂ ≤ 1 := by
    have : ε ≤ (1 - r₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hIoo_sub_V : Ioo r₁ r₂ ⊆ L.V := by
    intro r hr
    apply hball_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    constructor <;> linarith [hr.1, hr.2]
  have hIoo_ncrit : ∀ r ∈ Ioo r₁ r₂,
      (r : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I) ∉ criticalValues u A := by
    intro r hr hcrit
    have hr_ball : r ∈ Metric.ball r₀ δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : ε ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      constructor <;> linarith [hr.1, hr.2]
    have hr_Icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr₁_pos.le.trans hr.1.le, hr.2.le.trans hr₂_le1⟩
    exact hball_compl hr_ball ⟨hr_Icc, hcrit⟩
  let χ : ℝ → ℂ := fun r ↦ L.e.symm ((r : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I))
  have hχ_eq : ∀ r ∈ Ioo r₁ r₂,
      blaschkeProd u A (χ r) = (r : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I) := by
    intro r hr
    dsimp only [χ]
    rw [← L.he_coe, L.e.right_inv (L.hV_maps r (hIoo_sub_V hr))]
  have hχ_mem : MapsTo χ (Ioo r₁ r₂) (regularDomain u A) := fun r hr ↦
    mem_regularDomain_of_blaschkeProd_eq_noncrit_radial hA hne
      (hr₁_pos.trans hr.1) (hr.2.le.trans hr₂_le1) (hIoo_ncrit r hr) (hχ_eq r hr)
  have hχ_cd : ContDiffOn ℝ ⊤ χ (Ioo r₁ r₂) := fun r hr ↦
    (L.hV_smooth r ⟨hIoo_sub_V hr, hr₁_pos.trans hr.1, hr.2.le.trans hr₂_le1⟩
      (hIoo_ncrit r hr)).contDiffWithinAt
  have hχ_deriv : ∀ r ∈ Ioo r₁ r₂, HasDerivAt χ (deriv χ r) r := fun r hr ↦
    ((hχ_cd r hr).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp) |>.hasDerivAt
  refine ⟨r₁, r₂, r₀, χ, hr₁_pos, ⟨by linarith, by linarith⟩, hr₂_le1, hχ_cd, hχ_mem,
    L.he_symm_w, (implicit_eq_iff_ode_Ioo hr₁_pos.le ⟨by linarith, by linarith⟩ hBz₀_polar
      hχ_mem hχ_deriv L.he_symm_w).mp hχ_eq⟩

end TrajectoryDichotomyAndSubintervalLifts

/-! ### Unrestricted ODE trajectories on $\Omega$, maximal extensions, dichotomy, and coverage -/

section RegularDomainTrajectories

/-- The pole-free disc $\mathbb{D}_R$ is open in $\mathbb{C}$. -/
theorem isOpen_poleFreeDisc (A : Multiset ℂ) : IsOpen (poleFreeDisc A) := by
  have heq : poleFreeDisc A = ⋂ a ∈ A.toFinset, {z : ℂ | ‖a‖ * ‖z‖ < 1} := by
    ext z
    simp [mem_poleFreeDisc_iff]
  rw [heq]
  refine A.toFinset.finite_toSet.isOpen_biInter fun a _ ↦ ?_
  exact isOpen_lt (continuous_const.mul continuous_norm) continuous_const

/-- The regular domain $\Omega = \mathbb{D}_R \setminus (A \cup A')$ is open in $\mathbb{C}$. -/
theorem isOpen_regularDomain (u : Circle) (A : Multiset ℂ) : IsOpen (regularDomain u A) := by
  have heq : regularDomain u A =
      {z : ℂ | z ∈ poleFreeDisc A ∧ deriv (blaschkeProd u A) z ≠ 0} \
        (A.toFinset : Set ℂ) := by
    ext z
    simp only [mem_regularDomain_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe,
      Multiset.mem_toFinset, mem_criticalPoints_iff, not_and]
    constructor
    · rintro ⟨hz_pfd, hz_A, hncrit⟩
      refine ⟨⟨hz_pfd, ?_⟩, hz_A⟩
      exact fun h0 ↦ hncrit (poleFreeDisc_subset_setOf_conj_mul_ne_one A hz_pfd) h0
    · rintro ⟨⟨hz_pfd, hderiv⟩, hz_A⟩
      exact ⟨hz_pfd, hz_A, fun _ ↦ hderiv⟩
  rw [heq]
  refine IsOpen.sdiff ?_ A.toFinset.finite_toSet.isClosed
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz_pfd, hderiv⟩
  have hana : AnalyticAt ℂ (blaschkeProd u A) z :=
    analyticOnNhd_blaschkeProd_poleFreeDisc u A z hz_pfd
  have hcont_deriv : ContinuousAt (deriv (blaschkeProd u A)) z :=
    hana.deriv.continuousAt
  have h1 : poleFreeDisc A ∈ 𝓝 z := (isOpen_poleFreeDisc A).mem_nhds hz_pfd
  have h2 : {w : ℂ | deriv (blaschkeProd u A) w ≠ 0} ∈ 𝓝 z :=
    hcont_deriv.preimage_mem_nhds (isOpen_ne.mem_nhds hderiv)
  filter_upwards [h1, h2] with w hw1 hw2
  exact ⟨hw1, hw2⟩

/-- Predicate asserting that $\chi$ is a differentiable solution of the radial differential
equation $\chi'(r) = f(\chi(r)) / r$ mapping an open convex set $J \subseteq (0, \infty)$ into
$\Omega = \mathrm{regularDomain}\; u\; A$. -/
@[expose, nolint defsWithUnderscore]
def IsRadialODESolutionOn (u : Circle) (A : Multiset ℂ) (J : Set ℝ)
    (χ : ℝ → ℂ) : Prop :=
  IsOpen J ∧ Convex ℝ J ∧ J ⊆ Ioi (0 : ℝ) ∧
    MapsTo χ J (regularDomain u A) ∧
    DifferentiableOn ℝ χ J ∧
    ∀ r ∈ J, deriv χ r = blaschkeRatio u A (χ r) / (r : ℂ)

/-- Any differentiable radial ODE solution on an open convex set $J \subseteq (0, \infty)$ into
$\Omega$ is automatically $C^\infty$ on $J$. -/
theorem contDiffOn_of_isRadialODESolutionOn {u : Circle} {A : Multiset ℂ} {J : Set ℝ}
    {χ : ℝ → ℂ} (hχ : IsRadialODESolutionOn u A J χ) :
    ContDiffOn ℝ ⊤ χ J := by
  rcases hχ with ⟨hJ_open, hJ_conv, hJ_pos, hχ_mem, hχ_diff, hχ_ode⟩
  have hχ_hasDeriv : ∀ r ∈ J, HasDerivAt χ (deriv χ r) r := fun r hr ↦
    (hχ_diff.differentiableAt (hJ_open.mem_nhds hr)).hasDerivAt
  intro r₁ hr₁
  let L := localBlaschkeInverse u A (hχ_mem hr₁)
  let e := L.e
  have he_coe : (e : ℂ → ℂ) = blaschkeProd u A := L.he_coe
  have hsrc : χ r₁ ∈ e.source := L.hz_src
  have hderiv_ne : deriv (blaschkeProd u A) (χ r₁) ≠ 0 := L.hderiv_ne
  have hana : AnalyticAt ℂ (blaschkeProd u A) (χ r₁) := L.hana
  have hB_eq : ∀ r ∈ J, blaschkeProd u A (χ r) =
      ((r : ℂ) / (r₁ : ℂ)) * blaschkeProd u A (χ r₁) := by
    intro r hr
    have hdiv := blaschkeProd_div_eq_const_of_ode hJ_open hJ_conv hJ_pos hr₁
      hχ_mem hχ_hasDeriv hχ_ode r hr
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hJ_pos hr).ne'
    have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hJ_pos hr₁).ne'
    calc blaschkeProd u A (χ r)
        = (blaschkeProd u A (χ r) / (r : ℂ)) * (r : ℂ) := (div_mul_cancel₀ _ hr_ne).symm
      _ = (blaschkeProd u A (χ r₁) / (r₁ : ℂ)) * (r : ℂ) := by rw [hdiv]
      _ = ((r : ℂ) / (r₁ : ℂ)) * blaschkeProd u A (χ r₁) := by ring
  let w : ℝ → ℂ := fun r ↦ ((r : ℂ) / (r₁ : ℂ)) * blaschkeProd u A (χ r₁)
  have hcont_χ : ContinuousAt χ r₁ := (hχ_hasDeriv r₁ hr₁).continuousAt
  have h_nhds : ∀ᶠ r in 𝓝 r₁, r ∈ J ∧ χ r ∈ e.source :=
    Filter.inter_mem (hJ_open.mem_nhds hr₁)
      (hcont_χ.preimage_mem_nhds (e.open_source.mem_nhds hsrc))
  have hev : χ =ᶠ[𝓝 r₁] fun r ↦ e.symm (w r) := by
    filter_upwards [h_nhds] with r ⟨hrJ, hr_src⟩
    calc χ r = e.symm (e (χ r)) := (e.left_inv hr_src).symm
      _ = e.symm (blaschkeProd u A (χ r)) := by rw [he_coe]
      _ = e.symm (w r) := congrArg e.symm (hB_eq r hrJ)
  have hw_r₁_tgt : w r₁ ∈ e.target := by
    have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hJ_pos hr₁).ne'
    have hw_eq : w r₁ = blaschkeProd u A (χ r₁) := by simp [w, hr₁_ne]
    rw [hw_eq, ← he_coe]
    exact e.map_source hsrc
  have hhasDeriv_e : HasDerivAt e (deriv (blaschkeProd u A) (χ r₁)) (χ r₁) := by
    have hd := hana.differentiableAt.hasDerivAt
    rwa [← he_coe] at hd
  have hcd_e : ContDiffAt ℂ ⊤ e (χ r₁) := by
    have hc : ContDiffAt ℂ ⊤ (blaschkeProd u A) (χ r₁) :=
      hana.contDiffAt (n := (⊤ : WithTop ℕ∞))
    rwa [← he_coe] at hc
  have he_symm_w₁ : e.symm (w r₁) = χ r₁ := by
    have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hJ_pos hr₁).ne'
    have hw_eq : w r₁ = blaschkeProd u A (χ r₁) := by simp [w, hr₁_ne]
    rw [hw_eq, ← he_coe]
    exact e.left_inv hsrc
  have hcd_symm_C : ContDiffAt ℂ ⊤ e.symm (w r₁) := by
    rw [← he_symm_w₁] at hderiv_ne hhasDeriv_e hcd_e
    exact e.contDiffAt_symm_deriv hderiv_ne hw_r₁_tgt hhasDeriv_e hcd_e
  have hcd_symm_R : ContDiffAt ℝ ⊤ e.symm (w r₁) :=
    (hcd_symm_C.analyticAt.restrictScalars).contDiffAt
  have hw_cd : ContDiffAt ℝ ⊤ w r₁ :=
    (((Complex.ofRealCLM.contDiff (n := (⊤ : WithTop ℕ∞))).div_const (r₁ : ℂ)).mul
      contDiff_const).contDiffAt
  exact ((hcd_symm_R.comp r₁ hw_cd).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Local smooth ODE trajectory extension around an arbitrary point $(r_0, z_0) \in I \times \Omega$
inside any open subset $I \subseteq (0, \infty)$. -/
theorem exists_local_ode_extension {u : Circle} {A : Multiset ℂ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_pos : I ⊆ Ioi (0 : ℝ)) {r₀ : ℝ} (hr₀ : r₀ ∈ I) {z₀ : ℂ}
    (hz₀_reg : z₀ ∈ regularDomain u A) :
    ∃ δ > 0, Metric.ball r₀ δ ⊆ I ∧
      ∃ χ : ℝ → ℂ, ContDiffOn ℝ ⊤ χ (Metric.ball r₀ δ) ∧
        MapsTo χ (Metric.ball r₀ δ) (regularDomain u A) ∧
        χ r₀ = z₀ ∧
        (∀ r ∈ Metric.ball r₀ δ,
          blaschkeProd u A (χ r) = ((r : ℂ) / (r₀ : ℂ)) * blaschkeProd u A z₀) ∧
        ∀ r ∈ Metric.ball r₀ δ, deriv χ r = blaschkeRatio u A (χ r) / (r : ℂ) := by
  have hr₀_pos : 0 < r₀ := hI_pos hr₀
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  let L := localBlaschkeInverse u A hz₀_reg
  let e := L.e
  have he_coe : (e : ℂ → ℂ) = blaschkeProd u A := L.he_coe
  have hz₀_src : z₀ ∈ e.source := L.hz_src
  let w : ℝ → ℂ := fun r ↦ ((r : ℂ) / (r₀ : ℂ)) * blaschkeProd u A z₀
  have hw_r₀ : w r₀ = blaschkeProd u A z₀ := by simp [w, hr₀_ne]
  have hw_cont : Continuous w :=
    (((Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).div_const (r₀ : ℂ)).mul
      contDiff_const).continuous
  have hw_r₀_tgt : w r₀ ∈ e.target := by
    rw [hw_r₀, ← he_coe]
    exact e.map_source hz₀_src
  have he_symm_r₀ : e.symm (w r₀) = z₀ := by
    rw [hw_r₀, ← he_coe]
    exact e.left_inv hz₀_src
  let V : Set ℝ := I ∩ (w ⁻¹' e.target) ∩ ((fun r ↦ e.symm (w r)) ⁻¹' regularDomain u A)
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro r ⟨⟨hrI, hr_tgt⟩, hr_reg⟩
    have hcont_symm : ContinuousAt (fun s ↦ e.symm (w s)) r :=
      (e.continuousAt_symm hr_tgt).comp hw_cont.continuousAt
    exact Filter.inter_mem (Filter.inter_mem (hI_open.mem_nhds hrI)
      ((e.open_target.preimage hw_cont).mem_nhds hr_tgt))
      (hcont_symm.preimage_mem_nhds ((isOpen_regularDomain u A).mem_nhds hr_reg))
  have hr₀_V : r₀ ∈ V :=
    ⟨⟨hr₀, hw_r₀_tgt⟩, show e.symm (w r₀) ∈ regularDomain u A by rw [he_symm_r₀]; exact hz₀_reg⟩
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV_open r₀ hr₀_V
  let χ : ℝ → ℂ := fun r ↦ e.symm (w r)
  have hball_sub_I : Metric.ball r₀ δ ⊆ I := fun r hr ↦ (hball_sub hr).1.1
  have hχ_mem : MapsTo χ (Metric.ball r₀ δ) (regularDomain u A) :=
    fun r hr ↦ (hball_sub hr).2
  have hχ_r₀ : χ r₀ = z₀ := he_symm_r₀
  have hχ_B : ∀ r ∈ Metric.ball r₀ δ,
      blaschkeProd u A (χ r) = ((r : ℂ) / (r₀ : ℂ)) * blaschkeProd u A z₀ := by
    intro r hr
    dsimp only [χ]
    rw [← he_coe]
    exact e.right_inv (hball_sub hr).1.2
  have hχ_cd : ContDiffOn ℝ ⊤ χ (Metric.ball r₀ δ) := by
    intro r hr
    have hreg_r : χ r ∈ regularDomain u A := hχ_mem hr
    have hderiv_r : deriv (blaschkeProd u A) (χ r) ≠ 0 :=
      deriv_blaschkeProd_ne_zero_of_mem_regularDomain hreg_r
    have hana_r : AnalyticAt ℂ (blaschkeProd u A) (χ r) :=
      analyticOnNhd_blaschkeProd_poleFreeDisc u A (χ r) (mem_regularDomain_iff.mp hreg_r).1
    have hhasDeriv_e : HasDerivAt e (deriv (blaschkeProd u A) (χ r)) (χ r) := by
      have hd := hana_r.differentiableAt.hasDerivAt
      rwa [← he_coe] at hd
    have hcd_e : ContDiffAt ℂ ⊤ e (χ r) := by
      have hc : ContDiffAt ℂ ⊤ (blaschkeProd u A) (χ r) :=
        hana_r.contDiffAt (n := (⊤ : WithTop ℕ∞))
      rwa [← he_coe] at hc
    have hcd_symm_C : ContDiffAt ℂ ⊤ e.symm (w r) :=
      e.contDiffAt_symm_deriv hderiv_r (hball_sub hr).1.2 hhasDeriv_e hcd_e
    have hcd_symm_R : ContDiffAt ℝ ⊤ e.symm (w r) :=
      (hcd_symm_C.analyticAt.restrictScalars).contDiffAt
    have hw_cd : ContDiffAt ℝ ⊤ w r :=
      (((Complex.ofRealCLM.contDiff (n := (⊤ : WithTop ℕ∞))).div_const (r₀ : ℂ)).mul
        contDiff_const).contDiffAt
    exact (hcd_symm_R.comp r hw_cd).contDiffWithinAt
  have hχ_ode : ∀ r ∈ Metric.ball r₀ δ, deriv χ r = blaschkeRatio u A (χ r) / (r : ℂ) := by
    intro r hr
    have hr_pos : 0 < r := hI_pos (hball_sub_I hr)
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hreg_r := hχ_mem hr
    have hB'_ne : deriv (blaschkeProd u A) (χ r) ≠ 0 :=
      deriv_blaschkeProd_ne_zero_of_mem_regularDomain hreg_r
    have hana_r : AnalyticAt ℂ (blaschkeProd u A) (χ r) :=
      analyticOnNhd_blaschkeProd_poleFreeDisc u A (χ r) (mem_regularDomain_iff.mp hreg_r).1
    have hχ_deriv : HasDerivAt χ (deriv χ r) r :=
      ((hχ_cd r hr).contDiffAt (Metric.isOpen_ball.mem_nhds hr)).differentiableAt (by simp)
        |>.hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ blaschkeProd u A (χ s))
        (deriv (blaschkeProd u A) (χ r) * deriv χ r) r :=
      hana_r.differentiableAt.hasDerivAt.comp r hχ_deriv
    have hw_hasDeriv : HasDerivAt w (blaschkeProd u A z₀ / (r₀ : ℂ)) r := by
      simpa [w, div_eq_mul_inv, mul_comm] using
        ((Complex.ofRealCLM.hasDerivAt (x := r)).div_const (r₀ : ℂ)).mul_const
          (blaschkeProd u A z₀)
    have hcomp_eq : HasDerivAt w (deriv (blaschkeProd u A) (χ r) * deriv χ r) r := by
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hr] with s hs
      exact (hχ_B s hs).symm
    have hprod : deriv (blaschkeProd u A) (χ r) * deriv χ r =
        blaschkeProd u A z₀ / (r₀ : ℂ) := hcomp_eq.unique hw_hasDeriv
    have hB_r : blaschkeProd u A (χ r) = ((r : ℂ) / (r₀ : ℂ)) * blaschkeProd u A z₀ := hχ_B r hr
    have hderiv_χ : deriv χ r =
        (blaschkeProd u A z₀ / (r₀ : ℂ)) / deriv (blaschkeProd u A) (χ r) :=
      eq_div_of_mul_eq hB'_ne (by rw [mul_comm]; exact hprod)
    rw [blaschkeRatio_def, hB_r, hderiv_χ]
    field_simp [hr_ne, hr₀_ne, hB'_ne]
  exact ⟨δ, hδ_pos, hball_sub_I, χ, hχ_cd, hχ_mem, hχ_r₀, hχ_B, hχ_ode⟩

/-- **Section 2 (Unrestricted local ODE trajectory existence on $\Omega$)**: for every
$(r_0, z_0) \in (0, \infty) \times \Omega$ (with no unit-disc or non-critical-value restriction),
there exist an open interval $(r_1, r_2) \subset (0, \infty)$ containing $r_0$ and a smooth
($C^\infty$) trajectory $\chi : (r_1, r_2) \to \Omega$ satisfying $\chi(r_0) = z_0$ and
$\chi'(r) = f(\chi(r)) / r$. -/
theorem exists_ode_trajectory_through_mem_regularDomain {u : Circle} {A : Multiset ℂ}
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) {z₀ : ℂ} (hz₀_reg : z₀ ∈ regularDomain u A) :
    ∃ (r₁ r₂ : ℝ) (χ : ℝ → ℂ),
      0 < r₁ ∧ r₀ ∈ Ioo r₁ r₂ ∧
      ContDiffOn ℝ ⊤ χ (Ioo r₁ r₂) ∧
      MapsTo χ (Ioo r₁ r₂) (regularDomain u A) ∧
      χ r₀ = z₀ ∧
      ∀ r ∈ Ioo r₁ r₂, deriv χ r = blaschkeRatio u A (χ r) / (r : ℂ) := by
  obtain ⟨δ, hδ_pos, hball_sub, χ, hχ_cd, hχ_mem, hχ_r₀, _, hχ_ode⟩ :=
    exists_local_ode_extension isOpen_Ioi subset_rfl hr₀_pos hz₀_reg
  let ε : ℝ := min (r₀ / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr₀_pos) (half_pos hδ_pos)
  have hIoo_sub : Ioo (r₀ - ε) (r₀ + ε) ⊆ Metric.ball r₀ δ := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hε_δ : ε ≤ δ / 2 := min_le_right _ _
    constructor <;> linarith [hr.1, hr.2]
  refine ⟨r₀ - ε, r₀ + ε, χ, ?_, ⟨by linarith, by linarith⟩,
    hχ_cd.mono hIoo_sub, hχ_mem.mono_left hIoo_sub, hχ_r₀,
    fun r hr ↦ hχ_ode r (hIoo_sub hr)⟩
  have hε_r₀ : ε ≤ r₀ / 2 := min_le_left _ _
  linarith

end RegularDomainTrajectories

end Papers.arxiv_2108_02042

end
