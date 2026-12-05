module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Dozsa, Ferenc Schipp, "A
   generalization of the root function", arXiv:2108.02042, https://arxiv.org/abs/2108.02042.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2108_02042.Defs

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Circle Inverse Branches and Logarithmic Contour Equivalence

This module formalizes Theorem 2 (nested-circle inverse branches of finite Blaschke products,
Eq. (9)) and the logarithmic contour-integral equivalence (Section 3, Eq. (10) form (iii)) of
Tamás Dózsa and Ferenc Schipp, *A generalization of the root function* (`arXiv:2108.02042`).

## Main declarations

- `Papers.arxiv_2108_02042.existsUnique_circleInverseBranch`: Theorem 2, establishing global
  $C^\infty$ existence and uniqueness of lifted circle inverse branches $\psi : \mathbb{R} \to
  \mathbb{C}$ solving $\mathrm{B}(\psi(t)) = r e^{it}$ with $\psi(t_0) = z_0$ whenever
  $C_r \cap K = \emptyset$ and $0 < r \le 1$.
- `Papers.arxiv_2108_02042.uniqueOn_unitIntervalI_circleInverseBranch`: uniqueness on the
  principal angle interval $\mathbb{I} = [-\pi, \pi)$ among continuous lifts.
- `Papers.arxiv_2108_02042.circleInverseBranch_ode`,
  `Papers.arxiv_2108_02042.circleInverseBranch_mem_ball_of_lt_one`,
  `Papers.arxiv_2108_02042.circleInverseBranch_mem_sphere_of_eq_one`: angular differential
  equation $\psi'(t)\mathrm{B}'(\psi(t)) = i r e^{it}$ and open-disc / unit-circle localization.
- `Papers.arxiv_2108_02042.theorem_two_circle_branch_family`: simultaneous lifting of a full
  $n$-tuple of fiber points $z_{0,0}, \dots, z_{0,n-1}$ preserving injectivity and fiber
  surjectivity for all $t \in \mathbb{R}$.
- `Papers.arxiv_2108_02042.exp_intervalIntegral_logDeriv_eq_div`: exponential of the
  logarithmic-derivative contour integral along a $C^1$ curve in $\Omega$.
- `Papers.arxiv_2108_02042.sampleCircleBranch_witness`: concrete intended-domain witness for
  $A = \{1/2, -1/2\}$ and $r = 4/5$.
-/

public section

namespace Papers.arxiv_2108_02042

open Complex Filter Metric Real Set
open scoped ComplexConjugate Topology Interval

/-! ### Fiber localization, regularity, and local inverse homeomorphisms along nested circles -/

section CircleBranchProperties

private lemma circlePoint_mem_nestedCircle {r : ℝ} (t : ℝ) :
    (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ nestedCircle r := by
  obtain ⟨s, hs_mem, hs_exp, _⟩ := exists_mem_unitIntervalI_exp_eq t
  exact ⟨s, hs_mem, by rw [hs_exp]⟩

private lemma circlePoint_ne_zero {r : ℝ} (hr0 : 0 < r) (t : ℝ) :
    (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)

private lemma norm_circlePoint {r : ℝ} (hr0 : 0 ≤ r) (t : ℝ) :
    ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma conj_mul_ne_one_of_blaschkeProd_eq_circlePoint {u : Circle} {A : Multiset ℂ}
    {r : ℝ} (hr0 : 0 < r) {t : ℝ} {z : ℂ}
    (hz : blaschkeProd u A z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1 := by
  intro a ha hmul
  have hzero : blaschkeProd u A z = 0 := by
    rw [blaschkeProd_def]
    apply mul_eq_zero_of_right
    apply Multiset.prod_eq_zero
    rw [Multiset.mem_map]
    refine ⟨a, ha, ?_⟩
    rw [blaschkeFn_def, hmul, sub_self, div_zero]
  exact circlePoint_ne_zero hr0 t (hz.symm.trans hzero)

/-- Any preimage of a point on $C_r$ ($0 < r \le 1$) under a non-constant unit-disc Blaschke
product lies in the closed unit disc $\overline{B}(0, 1)$. -/
theorem mem_closedBall_of_blaschkeProd_eq_circlePoint {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {t : ℝ} {z : ℂ} (hz : blaschkeProd u A z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  by_contra! hgt
  have hden := conj_mul_ne_one_of_blaschkeProd_eq_circlePoint hr0 hz
  have hnorm_gt := Complex.one_lt_norm_blaschkeProduct u hA hne hgt hden
  rw [← blaschkeProd_eq_blaschkeProduct, hz, norm_circlePoint hr0.le t] at hnorm_gt
  linarith

/-- For $0 < r < 1$, every preimage of $r e^{it}$ lies strictly inside the open unit disc
$B(0, 1)$. -/
theorem mem_ball_of_blaschkeProd_eq_circlePoint_of_lt_one {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {t : ℝ} {z : ℂ} (hz : blaschkeProd u A z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    z ∈ ball (0 : ℂ) 1 := by
  have hcb := mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne hr0 hr1.le hz
  rw [mem_closedBall_zero_iff] at hcb
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne hcb fun hnorm ↦ ?_
  have hsphere : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hnorm
  have hB1 := Complex.norm_blaschkeProduct_eq_one u hA hsphere
  rw [← blaschkeProd_eq_blaschkeProduct, hz, norm_circlePoint hr0.le t] at hB1
  linarith

/-- For $r = 1$, every preimage of $e^{it}$ lies on the unit circle $\partial B(0, 1)$. -/
theorem mem_sphere_of_blaschkeProd_eq_circlePoint_of_eq_one {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr1 : r = 1) {t : ℝ} {z : ℂ}
    (hz : blaschkeProd u A z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    z ∈ sphere (0 : ℂ) 1 := by
  subst hr1
  have hcb := mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne zero_lt_one le_rfl hz
  rw [mem_closedBall_zero_iff] at hcb
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm hcb (not_lt.mp fun hlt ↦ ?_)
  have hBlt := Complex.norm_blaschkeProduct_lt_one u hA hne (mem_ball_zero_iff.mpr hlt)
  rw [← blaschkeProd_eq_blaschkeProduct, hz, norm_circlePoint zero_le_one t] at hBlt
  exact lt_irrefl 1 hBlt

/-- When $C_r \cap K = \emptyset$ and $0 < r \le 1$, every preimage of $r e^{it}$ lies in the
regular domain $\Omega = \mathbb{D}_R \setminus (A \cup A')$. -/
theorem mem_regularDomain_of_blaschkeProd_eq_circlePoint {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hCr : Disjoint (nestedCircle r) (criticalValues u A)) {t : ℝ} {z : ℂ}
    (hz : blaschkeProd u A z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    z ∈ regularDomain u A := by
  have hcb := mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne hr0 hr1 hz
  rw [mem_regularDomain_iff]
  refine ⟨closedBall_subset_poleFreeDisc hA hcb, ?_, ?_⟩
  · intro hzA
    have hB0 : blaschkeProd u A z = 0 := by
      rw [blaschkeProd_def]
      apply mul_eq_zero_of_right
      apply Multiset.prod_eq_zero
      rw [Multiset.mem_map]
      exact ⟨z, hzA, blaschkeFn_self z⟩
    exact circlePoint_ne_zero hr0 t (hz.symm.trans hB0)
  · intro hzCrit
    have hwCrit : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ criticalValues u A :=
      ⟨z, hzCrit, hz⟩
    exact Set.disjoint_left.mp hCr (circlePoint_mem_nestedCircle t) hwCrit

private lemma contDiff_circlePoint (r : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  have h1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ (t : ℂ) * Complex.I) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  exact contDiff_const.mul (Complex.contDiff_exp.comp h1)

private structure LocalCircleLift (u : Circle) (A : Multiset ℂ) (r t₁ : ℝ) (z₁ : ℂ) where
  e : OpenPartialHomeomorph ℂ ℂ
  V : Set ℝ
  hV_open : IsOpen V
  ht₁_mem : t₁ ∈ V
  he_coe : (e : ℂ → ℂ) = blaschkeProd u A
  hz₁_src : z₁ ∈ e.source
  he_symm_w : e.symm ((r : ℂ) * Complex.exp ((t₁ : ℂ) * Complex.I)) = z₁
  hV_maps : ∀ t ∈ V, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ e.target
  hV_smooth : ∀ t ∈ V,
    ContDiffAt ℝ ⊤ (fun s : ℝ ↦ e.symm ((r : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) t

private lemma exists_localCircleLift {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hCr : Disjoint (nestedCircle r) (criticalValues u A)) {t₁ : ℝ} {z₁ : ℂ}
    (hz₁ : blaschkeProd u A z₁ = (r : ℂ) * Complex.exp ((t₁ : ℂ) * Complex.I)) :
    Nonempty (LocalCircleLift u A r t₁ z₁) := by
  have hreg := mem_regularDomain_of_blaschkeProd_eq_circlePoint hA hne hr0 hr1 hCr hz₁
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
  have he_symm_w : e.symm ((r : ℂ) * Complex.exp ((t₁ : ℂ) * Complex.I)) = z₁ := by
    rw [← hz₁, ← he_coe]
    exact e.left_inv hz₁_src
  let w : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let V : Set ℝ := w ⁻¹' e.target
  have hV_open : IsOpen V := e.open_target.preimage (contDiff_circlePoint r).continuous
  have ht₁_mem : t₁ ∈ V := by
    change (r : ℂ) * Complex.exp ((t₁ : ℂ) * Complex.I) ∈ e.target
    rw [← hz₁, ← he_coe]
    exact e.map_source hz₁_src
  refine ⟨⟨e, V, hV_open, ht₁_mem, he_coe, hz₁_src, he_symm_w, fun t ht ↦ ht, ?_⟩⟩
  intro t ht
  have hw_tgt : w t ∈ e.target := ht
  have hB_symm : blaschkeProd u A (e.symm (w t)) = w t := by
    rw [← he_coe]
    exact e.right_inv hw_tgt
  have hreg_t := mem_regularDomain_of_blaschkeProd_eq_circlePoint hA hne hr0 hr1 hCr hB_symm
  have hderiv_t : deriv (blaschkeProd u A) (e.symm (w t)) ≠ 0 :=
    deriv_blaschkeProd_ne_zero_of_mem_regularDomain hreg_t
  have hana_t : AnalyticAt ℂ (blaschkeProd u A) (e.symm (w t)) :=
    analyticOnNhd_blaschkeProd_poleFreeDisc u A (e.symm (w t))
      (mem_regularDomain_iff.mp hreg_t).1
  have hhasDeriv_e :
      HasDerivAt e (deriv (blaschkeProd u A) (e.symm (w t))) (e.symm (w t)) := by
    have hd := hana_t.differentiableAt.hasDerivAt
    rwa [← he_coe] at hd
  have hcd_e : ContDiffAt ℂ ⊤ e (e.symm (w t)) := by
    have hc : ContDiffAt ℂ ⊤ (blaschkeProd u A) (e.symm (w t)) := hana_t.contDiffAt
    rwa [← he_coe] at hc
  have hcd_symm_C : ContDiffAt ℂ ⊤ e.symm (w t) :=
    e.contDiffAt_symm_deriv hderiv_t hw_tgt hhasDeriv_e hcd_e
  have hcd_symm_R : ContDiffAt ℝ ⊤ e.symm (w t) :=
    (hcd_symm_C.analyticAt.restrictScalars).contDiffAt
  exact hcd_symm_R.comp t (contDiff_circlePoint r).contDiffAt

end CircleBranchProperties

/-! ### Theorem 2: Existence, uniqueness, differential equation, and domain location -/

section CircleBranchExistenceUniqueness

/-- Any two continuous lifts of $t \mapsto r e^{it}$ along a connected domain
$s \subseteq \mathbb{R}$ that agree at one point $t_0 \in s$ agree everywhere on $s$. -/
theorem eqOn_of_continuousOn_blaschkeProd_eq_circlePoint {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hCr : Disjoint (nestedCircle r) (criticalValues u A)) {s : Set ℝ} (hs : IsConnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) {ψ₁ ψ₂ : ℝ → ℂ} (hψ₁_cont : ContinuousOn ψ₁ s)
    (hψ₂_cont : ContinuousOn ψ₂ s) (heq₀ : ψ₁ t₀ = ψ₂ t₀)
    (hψ₁_eq : ∀ t ∈ s, blaschkeProd u A (ψ₁ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (hψ₂_eq : ∀ t ∈ s, blaschkeProd u A (ψ₂ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    EqOn ψ₁ ψ₂ s := by
  let S : Set s := {x : s | ψ₁ x = ψ₂ x}
  have hS_ne : S.Nonempty := ⟨⟨t₀, ht₀⟩, heq₀⟩
  have hS_closed : IsClosed S :=
    isClosed_eq hψ₁_cont.domRestrict hψ₂_cont.domRestrict
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t₁, ht₁⟩ (h_eq1 : ψ₁ t₁ = ψ₂ t₁)
    obtain ⟨L⟩ := exists_localCircleLift hA hne hr0 hr1 hCr (hψ₁_eq t₁ ht₁)
    have h1_nhds : ∀ᶠ x : s in 𝓝 ⟨t₁, ht₁⟩, ψ₁ x ∈ L.e.source := by
      refine hψ₁_cont.domRestrict.continuousAt (L.e.open_source.mem_nhds ?_)
      simpa using L.hz₁_src
    have h2_nhds : ∀ᶠ x : s in 𝓝 ⟨t₁, ht₁⟩, ψ₂ x ∈ L.e.source := by
      refine hψ₂_cont.domRestrict.continuousAt (L.e.open_source.mem_nhds ?_)
      simpa [h_eq1] using L.hz₁_src
    filter_upwards [h1_nhds, h2_nhds] with x hx1 hx2
    change ψ₁ x = ψ₂ x
    have hBx : blaschkeProd u A (ψ₁ x) = blaschkeProd u A (ψ₂ x) :=
      (hψ₁_eq x x.2).trans (hψ₂_eq x x.2).symm
    rw [← L.he_coe] at hBx
    calc ψ₁ x = L.e.symm (L.e (ψ₁ x)) := (L.e.left_inv hx1).symm
      _ = L.e.symm (L.e (ψ₂ x)) := congrArg L.e.symm hBx
      _ = ψ₂ x := L.e.left_inv hx2
  have : ConnectedSpace s := Subtype.connectedSpace hs
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro t ht
  have hmem : (⟨t, ht⟩ : s) ∈ S := by rw [hS_univ]; exact trivial
  exact hmem

/-- Uniqueness of continuous inverse branches along $C_r$ on the principal interval
$\mathbb{I} = [-\pi, \pi)$. -/
theorem uniqueOn_unitIntervalI_circleInverseBranch {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hCr : Disjoint (nestedCircle r) (criticalValues u A)) {t₀ : ℝ} (ht₀ : t₀ ∈ unitIntervalI)
    {ψ₁ ψ₂ : ℝ → ℂ} (hψ₁_cont : ContinuousOn ψ₁ unitIntervalI)
    (hψ₂_cont : ContinuousOn ψ₂ unitIntervalI) (heq₀ : ψ₁ t₀ = ψ₂ t₀)
    (hψ₁_eq : ∀ t ∈ unitIntervalI,
      blaschkeProd u A (ψ₁ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (hψ₂_eq : ∀ t ∈ unitIntervalI,
      blaschkeProd u A (ψ₂ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    EqOn ψ₁ ψ₂ unitIntervalI :=
  eqOn_of_continuousOn_blaschkeProd_eq_circlePoint hA hne hr0 hr1 hCr
    (isConnected_Ico (neg_lt_self Real.pi_pos)) ht₀ hψ₁_cont hψ₂_cont heq₀ hψ₁_eq hψ₂_eq

private lemma glue_continuousOn_Icc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) (hfg : f b = g b) :
    ContinuousOn (fun t ↦ if t ≤ b then f t else g t) (Icc a c) := by
  have hunion : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc hab hbc).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine hf.congr fun t ht ↦ ?_
    simp [ht.2]
  · refine hg.congr fun t ht ↦ ?_
    by_cases htb : t ≤ b
    · have hbeq : t = b := le_antisymm htb ht.1
      subst hbeq
      simp [hfg]
    · simp [htb]

private lemma exists_continuousOn_Icc_right {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hCr : Disjoint (nestedCircle r) (criticalValues u A)) {t₀ : ℝ} {z₀ : ℂ}
    (hz₀_eq : blaschkeProd u A z₀ = (r : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I))
    {T : ℝ} (hT : t₀ ≤ T) :
    ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Icc t₀ T) ∧ ψ t₀ = z₀ ∧
      ∀ t ∈ Icc t₀ T, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  let P : ℝ → Prop := fun b ↦
    ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Icc t₀ b) ∧ ψ t₀ = z₀ ∧
      ∀ t ∈ Icc t₀ b, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let E : Set ℝ := {b ∈ Icc t₀ T | P b}
  have ht₀_E : t₀ ∈ E := by
    refine ⟨⟨le_rfl, hT⟩, fun _ ↦ z₀, continuousOn_const, rfl, fun t ht ↦ ?_⟩
    have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact hz₀_eq
  have hE_bdd : BddAbove E := ⟨T, fun b hb ↦ hb.1.2⟩
  let b_star : ℝ := sSup E
  have hb_star_ge : t₀ ≤ b_star := le_csSup hE_bdd ht₀_E
  have hb_star_le : b_star ≤ T := csSup_le ⟨t₀, ht₀_E⟩ fun b hb ↦ hb.1.2
  have hb_star_P : P b_star := by
    obtain ⟨seq, hseq_mono, hseq_lim, hseq_mem⟩ := exists_seq_tendsto_sSup ⟨t₀, ht₀_E⟩ hE_bdd
    have hseq_P : ∀ n, ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Icc t₀ (seq n)) ∧ ψ t₀ = z₀ ∧
        ∀ t ∈ Icc t₀ (seq n),
          blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
      fun n ↦ (hseq_mem n).2
    choose ψ_seq hψ_cont hψ_t₀ hψ_eq using hseq_P
    let z_seq : ℕ → ℂ := fun n ↦ ψ_seq n (seq n)
    have hz_mem : ∀ n, z_seq n ∈ closedBall (0 : ℂ) 1 := by
      intro n
      apply mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne hr0 hr1
      exact hψ_eq n (seq n) ⟨(hseq_mem n).1.1, le_rfl⟩
    obtain ⟨z_star, hz_star_cb, φ, hφ_mono, hz_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hz_mem
    have hseq_sub_lim : Tendsto (seq ∘ φ) atTop (𝓝 b_star) :=
      hseq_lim.comp hφ_mono.tendsto_atTop
    have hB_z_star :
        blaschkeProd u A z_star = (r : ℂ) * Complex.exp ((b_star : ℂ) * Complex.I) := by
      have hB_cont : ContinuousAt (blaschkeProd u A) z_star :=
        (analyticOnNhd_blaschkeProduct_closedBall u hA z_star hz_star_cb).continuousAt
      have h1 : Tendsto (fun k ↦ blaschkeProd u A (z_seq (φ k))) atTop
          (𝓝 (blaschkeProd u A z_star)) := hB_cont.tendsto.comp hz_lim
      have h2 : Tendsto (fun k ↦ (r : ℂ) * Complex.exp (((seq (φ k) : ℝ) : ℂ) * Complex.I)) atTop
          (𝓝 ((r : ℂ) * Complex.exp ((b_star : ℂ) * Complex.I))) :=
        (contDiff_circlePoint r).continuous.continuousAt.tendsto.comp hseq_sub_lim
      have heq_fn : (fun k ↦ blaschkeProd u A (z_seq (φ k))) =
          (fun k ↦ (r : ℂ) * Complex.exp (((seq (φ k) : ℝ) : ℂ) * Complex.I)) := by
        ext k
        exact hψ_eq (φ k) (seq (φ k)) ⟨(hseq_mem (φ k)).1.1, le_rfl⟩
      rw [heq_fn] at h1
      exact tendsto_nhds_unique h1 h2
    obtain ⟨L⟩ := exists_localCircleLift hA hne hr0 hr1 hCr hB_z_star
    let ψ_loc : ℝ → ℂ := fun t ↦ L.e.symm ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hψ_loc_cont : ContinuousAt ψ_loc b_star :=
      (L.hV_smooth b_star L.ht₁_mem).continuousAt
    have h_ev1 : ∀ᶠ k in atTop, seq (φ k) ∈ L.V :=
      hseq_sub_lim (L.hV_open.mem_nhds L.ht₁_mem)
    have h_ev2 : ∀ᶠ k in atTop, z_seq (φ k) ∈ L.e.source :=
      hz_lim (L.e.open_source.mem_nhds L.hz₁_src)
    have h_ev3 : ∀ᶠ k in atTop, ψ_loc (seq (φ k)) ∈ L.e.source :=
      (hψ_loc_cont.tendsto.comp hseq_sub_lim)
        (L.e.open_source.mem_nhds (by simpa [ψ_loc, L.he_symm_w] using L.hz₁_src))
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open b_star L.ht₁_mem
    have h_ev4 : ∀ᶠ k in atTop, seq (φ k) ∈ Metric.ball b_star δ :=
      hseq_sub_lim (Metric.ball_mem_nhds b_star hδ_pos)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (h_ev1.and (h_ev2.and (h_ev3.and h_ev4))).exists
    let b_k := seq (φ k)
    have hbk_ge : t₀ ≤ b_k := (hseq_mem (φ k)).1.1
    have hbk_le : b_k ≤ b_star := le_csSup hE_bdd (hseq_mem (φ k))
    have h_glue_pt : ψ_seq (φ k) b_k = ψ_loc b_k := by
      have hB_bk : blaschkeProd u A (z_seq (φ k)) = blaschkeProd u A (ψ_loc b_k) := by
        rw [hψ_eq (φ k) b_k ⟨hbk_ge, le_rfl⟩]
        dsimp only [ψ_loc]
        rw [← L.he_coe, L.e.right_inv (L.hV_maps b_k hk1)]
      rw [← L.he_coe] at hB_bk
      calc ψ_seq (φ k) b_k = L.e.symm (L.e (z_seq (φ k))) := (L.e.left_inv hk2).symm
        _ = L.e.symm (L.e (ψ_loc b_k)) := congrArg L.e.symm hB_bk
        _ = ψ_loc b_k := L.e.left_inv hk3
    have hIcc_sub_V : Icc b_k b_star ⊆ L.V := by
      intro t ht
      apply hball_sub
      rw [Metric.mem_ball, Real.dist_eq] at hk4 ⊢
      rw [abs_of_nonpos (sub_nonpos.mpr hbk_le), neg_sub] at hk4
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      linarith [ht.1]
    have hψ_loc_Icc_cont : ContinuousOn ψ_loc (Icc b_k b_star) := fun t ht ↦
      (L.hV_smooth t (hIcc_sub_V ht)).continuousAt.continuousWithinAt
    refine ⟨fun t ↦ if t ≤ b_k then ψ_seq (φ k) t else ψ_loc t,
      glue_continuousOn_Icc hbk_ge hbk_le (hψ_cont (φ k)) hψ_loc_Icc_cont h_glue_pt, ?_, ?_⟩
    · simp [hbk_ge, hψ_t₀ (φ k)]
    · intro t ht
      dsimp only
      split_ifs with htb
      · exact hψ_eq (φ k) t ⟨ht.1, htb⟩
      · have htV : t ∈ L.V := hIcc_sub_V ⟨le_of_not_ge htb, ht.2⟩
        dsimp only [ψ_loc]
        rw [← L.he_coe, L.e.right_inv (L.hV_maps t htV)]
  have hb_star_eq_T : b_star = T := by
    refine le_antisymm hb_star_le (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨ψ_star, hψ_star_cont, hψ_star_t₀, hψ_star_eq⟩ := hb_star_P
    obtain ⟨L⟩ := exists_localCircleLift hA hne hr0 hr1 hCr
      (hψ_star_eq b_star ⟨hb_star_ge, le_rfl⟩)
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open b_star L.ht₁_mem
    let b' : ℝ := min T (b_star + δ / 2)
    have hb_star_lt_b' : b_star < b' := lt_min hlt (by linarith)
    have hb'_le_T : b' ≤ T := min_le_left _ _
    let ψ_loc : ℝ → ℂ := fun t ↦ L.e.symm ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hIcc_sub_V : Icc b_star b' ⊆ L.V := by
      intro t ht
      apply hball_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have : b' ≤ b_star + δ / 2 := min_le_right _ _
      linarith [ht.2]
    have hψ_loc_cont : ContinuousOn ψ_loc (Icc b_star b') := fun t ht ↦
      (L.hV_smooth t (hIcc_sub_V ht)).continuousAt.continuousWithinAt
    have hb'_E : b' ∈ E := by
      refine ⟨⟨hb_star_ge.trans hb_star_lt_b'.le, hb'_le_T⟩,
        fun t ↦ if t ≤ b_star then ψ_star t else ψ_loc t,
        glue_continuousOn_Icc hb_star_ge hb_star_lt_b'.le hψ_star_cont hψ_loc_cont
          L.he_symm_w.symm, ?_, ?_⟩
      · simp [hb_star_ge, hψ_star_t₀]
      · intro t ht
        dsimp only
        split_ifs with htb
        · exact hψ_star_eq t ⟨ht.1, htb⟩
        · have htV : t ∈ L.V := hIcc_sub_V ⟨le_of_not_ge htb, ht.2⟩
          dsimp only [ψ_loc]
          rw [← L.he_coe, L.e.right_inv (L.hV_maps t htV)]
    exact not_lt_of_ge (le_csSup hE_bdd hb'_E) hb_star_lt_b'
  rw [← hb_star_eq_T]
  exact hb_star_P

private lemma exists_continuousOn_Icc_left {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hCr : Disjoint (nestedCircle r) (criticalValues u A)) {t₀ : ℝ} {z₀ : ℂ}
    (hz₀_eq : blaschkeProd u A z₀ = (r : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I))
    {T : ℝ} (hT : T ≤ t₀) :
    ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Icc T t₀) ∧ ψ t₀ = z₀ ∧
      ∀ t ∈ Icc T t₀, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  let P : ℝ → Prop := fun a ↦
    ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Icc a t₀) ∧ ψ t₀ = z₀ ∧
      ∀ t ∈ Icc a t₀, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let E : Set ℝ := {a ∈ Icc T t₀ | P a}
  have ht₀_E : t₀ ∈ E := by
    refine ⟨⟨hT, le_rfl⟩, fun _ ↦ z₀, continuousOn_const, rfl, fun t ht ↦ ?_⟩
    have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact hz₀_eq
  have hE_bdd : BddBelow E := ⟨T, fun a ha ↦ ha.1.1⟩
  let a_star : ℝ := sInf E
  have ha_star_le : a_star ≤ t₀ := csInf_le hE_bdd ht₀_E
  have ha_star_ge : T ≤ a_star := le_csInf ⟨t₀, ht₀_E⟩ fun a ha ↦ ha.1.1
  have ha_star_P : P a_star := by
    obtain ⟨seq, hseq_mono, hseq_lim, hseq_mem⟩ := exists_seq_tendsto_sInf ⟨t₀, ht₀_E⟩ hE_bdd
    have hseq_P : ∀ n, ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Icc (seq n) t₀) ∧ ψ t₀ = z₀ ∧
        ∀ t ∈ Icc (seq n) t₀,
          blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
      fun n ↦ (hseq_mem n).2
    choose ψ_seq hψ_cont hψ_t₀ hψ_eq using hseq_P
    let z_seq : ℕ → ℂ := fun n ↦ ψ_seq n (seq n)
    have hz_mem : ∀ n, z_seq n ∈ closedBall (0 : ℂ) 1 := by
      intro n
      apply mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne hr0 hr1
      exact hψ_eq n (seq n) ⟨le_rfl, (hseq_mem n).1.2⟩
    obtain ⟨z_star, hz_star_cb, φ, hφ_mono, hz_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hz_mem
    have hseq_sub_lim : Tendsto (seq ∘ φ) atTop (𝓝 a_star) :=
      hseq_lim.comp hφ_mono.tendsto_atTop
    have hB_z_star :
        blaschkeProd u A z_star = (r : ℂ) * Complex.exp ((a_star : ℂ) * Complex.I) := by
      have hB_cont : ContinuousAt (blaschkeProd u A) z_star :=
        (analyticOnNhd_blaschkeProduct_closedBall u hA z_star hz_star_cb).continuousAt
      have h1 : Tendsto (fun k ↦ blaschkeProd u A (z_seq (φ k))) atTop
          (𝓝 (blaschkeProd u A z_star)) := hB_cont.tendsto.comp hz_lim
      have h2 : Tendsto (fun k ↦ (r : ℂ) * Complex.exp (((seq (φ k) : ℝ) : ℂ) * Complex.I)) atTop
          (𝓝 ((r : ℂ) * Complex.exp ((a_star : ℂ) * Complex.I))) :=
        (contDiff_circlePoint r).continuous.continuousAt.tendsto.comp hseq_sub_lim
      have heq_fn : (fun k ↦ blaschkeProd u A (z_seq (φ k))) =
          (fun k ↦ (r : ℂ) * Complex.exp (((seq (φ k) : ℝ) : ℂ) * Complex.I)) := by
        ext k
        exact hψ_eq (φ k) (seq (φ k)) ⟨le_rfl, (hseq_mem (φ k)).1.2⟩
      rw [heq_fn] at h1
      exact tendsto_nhds_unique h1 h2
    obtain ⟨L⟩ := exists_localCircleLift hA hne hr0 hr1 hCr hB_z_star
    let ψ_loc : ℝ → ℂ := fun t ↦ L.e.symm ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hψ_loc_cont : ContinuousAt ψ_loc a_star :=
      (L.hV_smooth a_star L.ht₁_mem).continuousAt
    have h_ev1 : ∀ᶠ k in atTop, seq (φ k) ∈ L.V :=
      hseq_sub_lim (L.hV_open.mem_nhds L.ht₁_mem)
    have h_ev2 : ∀ᶠ k in atTop, z_seq (φ k) ∈ L.e.source :=
      hz_lim (L.e.open_source.mem_nhds L.hz₁_src)
    have h_ev3 : ∀ᶠ k in atTop, ψ_loc (seq (φ k)) ∈ L.e.source :=
      (hψ_loc_cont.tendsto.comp hseq_sub_lim)
        (L.e.open_source.mem_nhds (by simpa [ψ_loc, L.he_symm_w] using L.hz₁_src))
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open a_star L.ht₁_mem
    have h_ev4 : ∀ᶠ k in atTop, seq (φ k) ∈ Metric.ball a_star δ :=
      hseq_sub_lim (Metric.ball_mem_nhds a_star hδ_pos)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (h_ev1.and (h_ev2.and (h_ev3.and h_ev4))).exists
    let a_k := seq (φ k)
    have hak_le : a_k ≤ t₀ := (hseq_mem (φ k)).1.2
    have hak_ge : a_star ≤ a_k := csInf_le hE_bdd (hseq_mem (φ k))
    have h_glue_pt : ψ_loc a_k = ψ_seq (φ k) a_k := by
      have hB_ak : blaschkeProd u A (ψ_loc a_k) = blaschkeProd u A (z_seq (φ k)) := by
        rw [hψ_eq (φ k) a_k ⟨le_rfl, hak_le⟩]
        dsimp only [ψ_loc]
        rw [← L.he_coe, L.e.right_inv (L.hV_maps a_k hk1)]
      rw [← L.he_coe] at hB_ak
      calc ψ_loc a_k = L.e.symm (L.e (ψ_loc a_k)) := (L.e.left_inv hk3).symm
        _ = L.e.symm (L.e (z_seq (φ k))) := congrArg L.e.symm hB_ak
        _ = ψ_seq (φ k) a_k := L.e.left_inv hk2
    have hIcc_sub_V : Icc a_star a_k ⊆ L.V := by
      intro t ht
      apply hball_sub
      rw [Metric.mem_ball, Real.dist_eq] at hk4 ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hak_ge)] at hk4
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    have hψ_loc_Icc_cont : ContinuousOn ψ_loc (Icc a_star a_k) := fun t ht ↦
      (L.hV_smooth t (hIcc_sub_V ht)).continuousAt.continuousWithinAt
    refine ⟨fun t ↦ if t ≤ a_k then ψ_loc t else ψ_seq (φ k) t,
      glue_continuousOn_Icc hak_ge hak_le hψ_loc_Icc_cont (hψ_cont (φ k)) h_glue_pt, ?_, ?_⟩
    · by_cases ht₀_ak : t₀ ≤ a_k
      · have heq : t₀ = a_k := le_antisymm ht₀_ak hak_le
        simp only [ht₀_ak, ↓reduceIte]
        rw [heq, h_glue_pt, ← heq, hψ_t₀ (φ k)]
      · simp [ht₀_ak, hψ_t₀ (φ k)]
    · intro t ht
      dsimp only
      split_ifs with hta
      · have htV : t ∈ L.V := hIcc_sub_V ⟨ht.1, hta⟩
        dsimp only [ψ_loc]
        rw [← L.he_coe, L.e.right_inv (L.hV_maps t htV)]
      · exact hψ_eq (φ k) t ⟨le_of_not_ge hta, ht.2⟩
  have ha_star_eq_T : a_star = T := by
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_) ha_star_ge
    obtain ⟨ψ_star, hψ_star_cont, hψ_star_t₀, hψ_star_eq⟩ := ha_star_P
    obtain ⟨L⟩ := exists_localCircleLift hA hne hr0 hr1 hCr
      (hψ_star_eq a_star ⟨le_rfl, ha_star_le⟩)
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open a_star L.ht₁_mem
    let a' : ℝ := max T (a_star - δ / 2)
    have ha'_lt_a_star : a' < a_star := max_lt hlt (by linarith)
    have ha'_ge_T : T ≤ a' := le_max_left _ _
    let ψ_loc : ℝ → ℂ := fun t ↦ L.e.symm ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hIcc_sub_V : Icc a' a_star ⊆ L.V := by
      intro t ht
      apply hball_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      have : a_star - δ / 2 ≤ a' := le_max_right _ _
      linarith [ht.1]
    have hψ_loc_cont : ContinuousOn ψ_loc (Icc a' a_star) := fun t ht ↦
      (L.hV_smooth t (hIcc_sub_V ht)).continuousAt.continuousWithinAt
    have ha'_E : a' ∈ E := by
      refine ⟨⟨ha'_ge_T, ha'_lt_a_star.le.trans ha_star_le⟩,
        fun t ↦ if t ≤ a_star then ψ_loc t else ψ_star t,
        glue_continuousOn_Icc ha'_lt_a_star.le ha_star_le hψ_loc_cont hψ_star_cont
          L.he_symm_w, ?_, ?_⟩
      · by_cases ht₀_as : t₀ ≤ a_star
        · have heq : t₀ = a_star := le_antisymm ht₀_as ha_star_le
          simp only [ht₀_as, ↓reduceIte]
          dsimp only [ψ_loc]
          rw [heq, L.he_symm_w, ← heq, hψ_star_t₀]
        · simp [ht₀_as, hψ_star_t₀]
      · intro t ht
        dsimp only
        split_ifs with hta
        · have htV : t ∈ L.V := hIcc_sub_V ⟨ht.1, hta⟩
          dsimp only [ψ_loc]
          rw [← L.he_coe, L.e.right_inv (L.hV_maps t htV)]
        · exact hψ_star_eq t ⟨le_of_not_ge hta, ht.2⟩
    exact not_lt_of_ge (csInf_le hE_bdd ha'_E) ha'_lt_a_star
  rw [← ha_star_eq_T]
  exact ha_star_P

/-- Global smooth existence and uniqueness of a lifted circle inverse branch for an arbitrary
initial angle $t_0 \in \mathbb{R}$. -/
theorem existsUnique_circleInverseBranch_of_real {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hCr : Disjoint (nestedCircle r) (criticalValues u A)) {t₀ : ℝ} {z₀ : ℂ}
    (hz₀_eq : blaschkeProd u A z₀ = (r : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I)) :
    ∃! ψ : ℝ → ℂ, ContDiff ℝ ⊤ ψ ∧ ψ t₀ = z₀ ∧
      ∀ t : ℝ, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  have h_right : ∀ T : ℝ, t₀ ≤ T →
      ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Icc t₀ T) ∧ ψ t₀ = z₀ ∧
        ∀ t ∈ Icc t₀ T, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
    fun T hT ↦ exists_continuousOn_Icc_right hA hne hr0 hr1 hCr hz₀_eq hT
  have h_left : ∀ T : ℝ, T ≤ t₀ →
      ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Icc T t₀) ∧ ψ t₀ = z₀ ∧
        ∀ t ∈ Icc T t₀, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
    fun T hT ↦ exists_continuousOn_Icc_left hA hne hr0 hr1 hCr hz₀_eq hT
  let ψ : ℝ → ℂ := fun t ↦
    if ht : t₀ ≤ t then (h_right t ht).choose t
    else (h_left t (le_of_not_ge ht)).choose t
  have hψ_t₀ : ψ t₀ = z₀ := by
    simp only [ψ, le_rfl, ↓reduceDIte]
    exact (h_right t₀ le_rfl).choose_spec.2.1
  have hψ_eq : ∀ t : ℝ, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro t
    dsimp only [ψ]
    split_ifs with ht
    · exact (h_right t ht).choose_spec.2.2 t ⟨ht, le_rfl⟩
    · exact (h_left t (le_of_not_ge ht)).choose_spec.2.2 t ⟨le_rfl, le_of_not_ge ht⟩
  have hψ_cont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro t₁
    let a : ℝ := min t₀ t₁ - 1
    let b : ℝ := max t₀ t₁ + 1
    have hat₀ : a ≤ t₀ := by linarith [min_le_left t₀ t₁]
    have ht₀b : t₀ ≤ b := by linarith [le_max_left t₀ t₁]
    have hat₁ : a < t₁ := by linarith [min_le_right t₀ t₁]
    have ht₁b : t₁ < b := by linarith [le_max_right t₀ t₁]
    obtain ⟨ψ_l, hψl_cont, hψl_t₀, hψl_eq⟩ := h_left a hat₀
    obtain ⟨ψ_r, hψr_cont, hψr_t₀, hψr_eq⟩ := h_right b ht₀b
    let ψ_ab : ℝ → ℂ := fun t ↦ if t ≤ t₀ then ψ_l t else ψ_r t
    have hψab_cont : ContinuousOn ψ_ab (Icc a b) :=
      glue_continuousOn_Icc hat₀ ht₀b hψl_cont hψr_cont (hψl_t₀.trans hψr_t₀.symm)
    have hψab_eq : ∀ t ∈ Icc a b,
        blaschkeProd u A (ψ_ab t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      intro t ht
      dsimp only [ψ_ab]
      split_ifs with hlt
      · exact hψl_eq t ⟨ht.1, hlt⟩
      · exact hψr_eq t ⟨le_of_not_ge hlt, ht.2⟩
    have hψab_t₀ : ψ_ab t₀ = z₀ := by simp [ψ_ab, hψl_t₀]
    have hev : ψ =ᶠ[𝓝 t₁] ψ_ab := by
      filter_upwards [Ioo_mem_nhds hat₁ ht₁b] with t ht
      by_cases hlt : t₀ ≤ t
      · have h_agree := eqOn_of_continuousOn_blaschkeProd_eq_circlePoint hA hne hr0 hr1 hCr
          (isConnected_Icc hlt) (left_mem_Icc.mpr hlt)
          (h_right t hlt).choose_spec.1
          (hψab_cont.mono (Icc_subset_Icc hat₀ ht.2.le))
          ((h_right t hlt).choose_spec.2.1.trans hψab_t₀.symm)
          (h_right t hlt).choose_spec.2.2
          (fun s hs ↦ hψab_eq s ⟨hat₀.trans hs.1, hs.2.trans ht.2.le⟩)
        simpa [ψ, hlt] using h_agree (right_mem_Icc.mpr hlt)
      · have hle : t ≤ t₀ := le_of_not_ge hlt
        have h_agree := eqOn_of_continuousOn_blaschkeProd_eq_circlePoint hA hne hr0 hr1 hCr
          (isConnected_Icc hle) (right_mem_Icc.mpr hle)
          (h_left t hle).choose_spec.1
          (hψab_cont.mono (Icc_subset_Icc ht.1.le ht₀b))
          ((h_left t hle).choose_spec.2.1.trans hψab_t₀.symm)
          (h_left t hle).choose_spec.2.2
          (fun s hs ↦ hψab_eq s ⟨ht.1.le.trans hs.1, hs.2.trans ht₀b⟩)
        simpa [ψ, hlt] using h_agree (left_mem_Icc.mpr hle)
    exact (hψab_cont.continuousAt (Icc_mem_nhds hat₁ ht₁b)).congr_of_eventuallyEq hev
  have hψ_smooth : ContDiff ℝ ⊤ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro t₁
    obtain ⟨L⟩ := exists_localCircleLift hA hne hr0 hr1 hCr (hψ_eq t₁)
    let ψ_loc : ℝ → ℂ := fun t ↦ L.e.symm ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open t₁ L.ht₁_mem
    have hψ_loc_cont : ContinuousOn ψ_loc (Metric.ball t₁ δ) := fun t ht ↦
      (L.hV_smooth t (hball_sub ht)).continuousAt.continuousWithinAt
    have h_agree := eqOn_of_continuousOn_blaschkeProd_eq_circlePoint hA hne hr0 hr1 hCr
      ((convex_ball t₁ δ).isConnected (Metric.nonempty_ball.mpr hδ_pos))
      (Metric.mem_ball_self hδ_pos) hψ_cont.continuousOn hψ_loc_cont L.he_symm_w.symm
      (fun t _ ↦ hψ_eq t)
      (fun t ht ↦ by
        dsimp only [ψ_loc]
        rw [← L.he_coe, L.e.right_inv (L.hV_maps t (hball_sub ht))])
    have hev : ψ =ᶠ[𝓝 t₁] ψ_loc :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds t₁ hδ_pos) h_agree
    exact (L.hV_smooth t₁ L.ht₁_mem).congr_of_eventuallyEq hev
  refine ⟨ψ, ⟨hψ_smooth, hψ_t₀, hψ_eq⟩, ?_⟩
  rintro ψ' ⟨hψ'_smooth, hψ'_t₀, hψ'_eq⟩
  ext t
  exact eqOn_of_continuousOn_blaschkeProd_eq_circlePoint hA hne hr0 hr1 hCr isConnected_univ
    (mem_univ t₀) hψ'_smooth.continuous.continuousOn hψ_cont.continuousOn
    (hψ'_t₀.trans hψ_t₀.symm) (fun s _ ↦ hψ'_eq s) (fun s _ ↦ hψ_eq s) (mem_univ t)

/-- **Theorem 2 (Dózsa–Schipp, Eq. (9))**: for any nested circle $C_r$ ($0 < r \le 1$) disjoint
from the critical value set $K$, any initial angle $t_0 \in \mathbb{I} = [-\pi, \pi)$, and any
fiber point $z_0 \in \overline{\mathbb{D}}$ with $\mathrm{B}(z_0) = r e^{it_0}$, there exists a
unique smooth global solution $\psi : \mathbb{R} \to \mathbb{C}$ to
$\mathrm{B}(\psi(t)) = r e^{it}$ with $\psi(t_0) = z_0$. -/
theorem existsUnique_circleInverseBranch {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hCr : Disjoint (nestedCircle r) (criticalValues u A)) {t₀ : ℝ} (ht₀ : t₀ ∈ unitIntervalI)
    {z₀ : ℂ} (hz₀_ball : z₀ ∈ closedBall (0 : ℂ) 1)
    (hz₀_eq : blaschkeProd u A z₀ = (r : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I)) :
    ∃! ψ : ℝ → ℂ, ContDiff ℝ ⊤ ψ ∧ ψ t₀ = z₀ ∧
      ∀ t : ℝ, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  have _ := ht₀
  have _ := hz₀_ball
  exact existsUnique_circleInverseBranch_of_real hA hne hr0 hr1 hCr hz₀_eq

/-- Every smooth inverse branch $\psi$ solving $\mathrm{B}(\psi(t)) = r e^{it}$ satisfies the
angular differential equation $\psi'(t) \mathrm{B}'(\psi(t)) = i r e^{it}$. -/
theorem circleInverseBranch_ode {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {ψ : ℝ → ℂ} (hψ_diff : Differentiable ℝ ψ)
    (hψ_eq : ∀ t : ℝ, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (t : ℝ) :
    deriv ψ t * deriv (blaschkeProd u A) (ψ t) =
      Complex.I * (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  have hcb := mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne hr0 hr1 (hψ_eq t)
  have hB_deriv : HasDerivAt (blaschkeProd u A) (deriv (blaschkeProd u A) (ψ t)) (ψ t) :=
    (differentiableAt_blaschkeProduct_of_mem_closedBall u hA hcb).hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ blaschkeProd u A (ψ s))
      (deriv (blaschkeProd u A) (ψ t) * deriv ψ t) t :=
    hB_deriv.comp t (hψ_diff t).hasDerivAt
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
      ((r : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact (hlin.cexp.const_mul (r : ℂ))
  have hfun_eq : (fun s : ℝ ↦ blaschkeProd u A (ψ s)) =
      (fun s : ℝ ↦ (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) :=
    funext hψ_eq
  rw [hfun_eq] at hcomp
  have hd_eq := hcomp.unique hexp_deriv
  calc deriv ψ t * deriv (blaschkeProd u A) (ψ t)
      = deriv (blaschkeProd u A) (ψ t) * deriv ψ t := mul_comm _ _
    _ = (r : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) := hd_eq
    _ = Complex.I * (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by ring

/-- When $0 < r < 1$, every point $\psi(t)$ along a circle inverse branch lies in the open unit
disc $B(0, 1)$. -/
theorem circleInverseBranch_mem_ball_of_lt_one {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {ψ : ℝ → ℂ}
    (hψ_eq : ∀ t : ℝ, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (t : ℝ) :
    ψ t ∈ ball (0 : ℂ) 1 :=
  mem_ball_of_blaschkeProd_eq_circlePoint_of_lt_one hA hne hr0 hr1 (hψ_eq t)

/-- When $r = 1$, every point $\psi(t)$ along a circle inverse branch lies on the unit circle
$\partial B(0, 1)$. -/
theorem circleInverseBranch_mem_sphere_of_eq_one {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr1 : r = 1)
    {ψ : ℝ → ℂ}
    (hψ_eq : ∀ t : ℝ, blaschkeProd u A (ψ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (t : ℝ) :
    ψ t ∈ sphere (0 : ℂ) 1 :=
  mem_sphere_of_blaschkeProd_eq_circlePoint_of_eq_one hA hne hr1 (hψ_eq t)

end CircleBranchExistenceUniqueness

/-! ### Multi-branch family along nested circles -/

section MultiBranchFamily

private lemma coeff_card_prod_X_sub_C (A : Multiset ℂ) :
    ((A.map fun a ↦ Polynomial.X - Polynomial.C a).prod).coeff A.card = 1 := by
  have hmonic : (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
  have hdeg : (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod.natDegree = A.card := by
    rw [Polynomial.natDegree_multiset_prod_of_monic _ fun p hp ↦ ?_]
    · simp
    · rw [Multiset.mem_map] at hp
      obtain ⟨a, _, rfl⟩ := hp
      exact Polynomial.monic_X_sub_C a
  rw [← hdeg]
  exact hmonic.leadingCoeff

private lemma natDegree_prod_one_sub_C_mul_X_le (A : Multiset ℂ) :
    ((A.map fun a ↦ 1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).prod).natDegree ≤
      A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).natDegree ≤ 1 := by
      compute_degree!
    omega

private lemma coeff_card_prod_one_sub_C_mul_X (A : Multiset ℂ) :
    ((A.map fun a ↦ 1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).prod).coeff A.card =
      (A.map fun a ↦ -starRingEnd ℂ a).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set p : Polynomial ℂ := 1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X
    set q : Polynomial ℂ := (s.map fun b ↦ 1 - Polynomial.C (starRingEnd ℂ b) * Polynomial.X).prod
    have hp_deg : p.natDegree ≤ 1 := by
      dsimp only [p]
      compute_degree!
    have hq_deg : q.natDegree ≤ s.card := natDegree_prod_one_sub_C_mul_X_le s
    have hp1 : p.coeff 1 = -starRingEnd ℂ a := by
      simp [p, Polynomial.coeff_one]
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (1, s.card)]
    · rw [hp1, ih]
    · rintro ⟨i, j⟩ hij hne_pair
      have hij_sum : i + j = s.card + 1 := Finset.mem_antidiagonal.mp hij
      by_cases hi : 1 < i
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp_deg hi), zero_mul]
      · have hi1 : i ≤ 1 := not_lt.mp hi
        have hj : s.card < j := by
          by_contra! hj_le
          exact hne_pair (Prod.ext (by omega) (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg hj), mul_zero]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_antidiagonal]
      ring

private lemma norm_prod_neg_conj_lt_one {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    ‖(A.map fun a ↦ -starRingEnd ℂ a).prod‖ < 1 := by
  induction A using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_neg, Complex.norm_conj]
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a s)
    by_cases hs : s = 0
    · subst hs; simp [ha]
    · have hsA : Complex.IsUnitDiscBlaschkeZeros s :=
        fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
      have hs_lt : ‖(s.map fun b ↦ -starRingEnd ℂ b).prod‖ < 1 := ih hsA hs
      nlinarith [norm_nonneg a, norm_nonneg (s.map fun b ↦ -starRingEnd ℂ b).prod]

private lemma preimagePoly_coeff_card_ne_zero (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (preimagePoly u A w).coeff A.card ≠ 0 := by
  rw [preimagePoly_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    coeff_card_prod_X_sub_C, mul_one, coeff_card_prod_one_sub_C_mul_X]
  intro heq
  have hnorm_eq : ‖(u : ℂ)‖ = ‖w * (A.map fun a ↦ -starRingEnd ℂ a).prod‖ := by
    rw [sub_eq_zero.mp heq]
  have hu_norm : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  have hprod_lt : ‖(A.map fun a ↦ -starRingEnd ℂ a).prod‖ < 1 :=
    norm_prod_neg_conj_lt_one hA hne
  rw [hu_norm, norm_mul] at hnorm_eq
  have hprod_nonneg : 0 ≤ ‖(A.map fun a ↦ -starRingEnd ℂ a).prod‖ := norm_nonneg _
  nlinarith

private lemma finite_ncard_fiber_le_card (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    {z ∈ closedBall (0 : ℂ) 1 | blaschkeProd u A z = w}.Finite ∧
      {z ∈ closedBall (0 : ℂ) 1 | blaschkeProd u A z = w}.ncard ≤ A.card := by
  let P := preimagePoly u A w
  have hcoeff_ne : P.coeff A.card ≠ 0 := preimagePoly_coeff_card_ne_zero u hA hne hw
  have hP_ne : P ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [P, h0])
  have hdeg1 : (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod.natDegree = A.card := by
    rw [Polynomial.natDegree_multiset_prod_of_monic _ fun p hp ↦ ?_]
    · simp
    · rw [Multiset.mem_map] at hp
      obtain ⟨a, _, rfl⟩ := hp
      exact Polynomial.monic_X_sub_C a
  have hdeg_le : P.natDegree ≤ A.card := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hdeg1.le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_prod_one_sub_C_mul_X_le A)
  let S : Set ℂ := {z ∈ closedBall (0 : ℂ) 1 | blaschkeProd u A z = w}
  have hS_sub : S ⊆ (P.roots.toFinset : Set ℂ) := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    have hden := closedBall_subset_setOf_conj_mul_ne_one hA hz.1
    exact (blaschkeProd_eq_iff_eval_preimagePoly_eq_zero u hden).mp hz.2
  refine ⟨(P.roots.toFinset.finite_toSet).subset hS_sub, ?_⟩
  calc S.ncard ≤ (P.roots.toFinset : Set ℂ).ncard :=
        Set.ncard_le_ncard hS_sub P.roots.toFinset.finite_toSet
    _ = P.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ A.card := hdeg_le

/-- **Theorem 2 (Multi-branch family)**: given $n = |A|$ initial points $z_{0,j} \in
\overline{\mathbb{D}}$ with $\mathrm{B}(z_{0,j}) = r e^{it_0}$, there exists a unique family of
smooth circle inverse branches $\psi_j : \mathbb{R} \to \mathbb{C}$ with $\psi_j(t_0) = z_{0,j}$.
When the initial points $z_{0,j}$ are pairwise distinct, the points $\psi_j(t)$ remain pairwise
distinct and exhaust the full fiber $\{z \in \overline{\mathbb{D}} \mid \mathrm{B}(z) = r e^{it}\}$
for every $t \in \mathbb{R}$. -/
theorem theorem_two_circle_branch_family {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hCr : Disjoint (nestedCircle r) (criticalValues u A)) {t₀ : ℝ} (ht₀ : t₀ ∈ unitIntervalI)
    (z₀ : Fin A.card → ℂ)
    (hz₀ : ∀ j : Fin A.card, z₀ j ∈ closedBall (0 : ℂ) 1 ∧
      blaschkeProd u A (z₀ j) = (r : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I)) :
    ∃! ψ : Fin A.card → ℝ → ℂ,
      (∀ j : Fin A.card, ContDiff ℝ ⊤ (ψ j) ∧ ψ j t₀ = z₀ j ∧
        ∀ t : ℝ, blaschkeProd u A (ψ j t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∧
      (Function.Injective z₀ → ∀ t : ℝ,
        Function.Injective (fun j ↦ ψ j t) ∧
        Set.range (fun j ↦ ψ j t) =
          {z ∈ closedBall (0 : ℂ) 1 |
            blaschkeProd u A z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)}) := by
  have hex : ∀ j : Fin A.card, ∃! φ : ℝ → ℂ, ContDiff ℝ ⊤ φ ∧ φ t₀ = z₀ j ∧
      ∀ t : ℝ, blaschkeProd u A (φ t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
    fun j ↦ existsUnique_circleInverseBranch hA hne hr0 hr1 hCr ht₀ (hz₀ j).1 (hz₀ j).2
  let ψ : Fin A.card → ℝ → ℂ := fun j ↦ (hex j).choose
  have hψ_prop : ∀ j : Fin A.card, ContDiff ℝ ⊤ (ψ j) ∧ ψ j t₀ = z₀ j ∧
      ∀ t : ℝ, blaschkeProd u A (ψ j t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
    fun j ↦ (hex j).choose_spec.1
  have hψ_inj_surj : Function.Injective z₀ → ∀ t : ℝ,
      Function.Injective (fun j ↦ ψ j t) ∧
      Set.range (fun j ↦ ψ j t) =
        {z ∈ closedBall (0 : ℂ) 1 |
          blaschkeProd u A z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)} := by
    intro hinj t
    refine ⟨?_, ?_⟩
    · intro i j hij
      have huniq_t := existsUnique_circleInverseBranch_of_real hA hne hr0 hr1 hCr
        ((hψ_prop i).2.2 t)
      have hi_eq := huniq_t.unique ⟨(hψ_prop i).1, rfl, (hψ_prop i).2.2⟩
        ⟨(hψ_prop j).1, hij.symm, (hψ_prop j).2.2⟩
      apply hinj
      calc z₀ i = ψ i t₀ := ((hψ_prop i).2.1).symm
        _ = ψ j t₀ := congrFun hi_eq t₀
        _ = z₀ j := (hψ_prop j).2.1
    · let S : ℝ → Set ℂ := fun s ↦
        {z ∈ closedBall (0 : ℂ) 1 |
          blaschkeProd u A z = (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)}
      have hrange₀_sub : Set.range z₀ ⊆ S t₀ := by
        rintro _ ⟨j, rfl⟩
        exact hz₀ j
      obtain ⟨hSt₀_fin, hSt₀_card⟩ := finite_ncard_fiber_le_card u hA hne
        (by rw [norm_circlePoint hr0.le t₀]; exact hr1)
      have hrange₀_card : (Set.range z₀).ncard = A.card := by
        rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hle_card : (S t₀).ncard ≤ (Set.range z₀).ncard := by
        rw [hrange₀_card]
        exact hSt₀_card
      have hrange₀_eq : Set.range z₀ = S t₀ :=
        Set.eq_of_subset_of_ncard_le hrange₀_sub hle_card hSt₀_fin
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne hr0 hr1 ((hψ_prop j).2.2 t),
          (hψ_prop j).2.2 t⟩
      · rintro ⟨_, hz_eq⟩
        obtain ⟨φ, ⟨hφ_smooth, hφ_t, hφ_eq⟩, _⟩ :=
          existsUnique_circleInverseBranch_of_real hA hne hr0 hr1 hCr hz_eq
        have hφ_t₀_mem : φ t₀ ∈ S t₀ :=
          ⟨mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne hr0 hr1 (hφ_eq t₀), hφ_eq t₀⟩
        rw [← hrange₀_eq] at hφ_t₀_mem
        obtain ⟨j, hj⟩ := hφ_t₀_mem
        have hφ_eq_ψj : φ = ψ j :=
          (hex j).unique ⟨hφ_smooth, hj.symm, hφ_eq⟩ (hψ_prop j)
        refine ⟨j, ?_⟩
        dsimp only
        rw [← hφ_eq_ψj, hφ_t]
  refine ⟨ψ, ⟨hψ_prop, hψ_inj_surj⟩, ?_⟩
  rintro ψ' ⟨hψ'_prop, _⟩
  ext j t
  exact congrFun ((hex j).unique (hψ'_prop j) (hψ_prop j)) t

end MultiBranchFamily

/-! ### Logarithmic contour-integral equivalence (Section 3, Eq. (10) form (iii)) -/

section LogarithmicContourEquivalence

/-- A finite Blaschke product never vanishes on the regular domain
$\Omega = \mathbb{D}_R \setminus (A \cup A')$. -/
theorem blaschkeProd_ne_zero_of_mem_regularDomain {u : Circle} {A : Multiset ℂ} {z : ℂ}
    (hz : z ∈ regularDomain u A) :
    blaschkeProd u A z ≠ 0 := by
  rw [mem_regularDomain_iff] at hz
  rw [blaschkeProd_def]
  refine mul_ne_zero (Circle.coe_ne_zero u) ?_
  apply Multiset.prod_ne_zero
  rw [Multiset.mem_map]
  rintro ⟨a, ha, hzero⟩
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (poleFreeDisc_subset_setOf_conj_mul_ne_one A hz.1 a ha))
  rw [blaschkeFn_def, div_eq_zero_iff, or_iff_left hden, sub_eq_zero] at hzero
  exact hz.2.1 (hzero ▸ ha)

/-- **Section 3, Eq. (10) form (iii)**: along any $C^1$ path $\gamma : [a, b] \to \Omega$ in the
regular domain, exponentiating the logarithmic-derivative line integral recovers the ratio
$\mathrm{B}(\gamma(b)) / \mathrm{B}(\gamma(a))$. -/
theorem exp_intervalIntegral_logDeriv_eq_div {u : Circle} {A : Multiset ℂ}
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hγ_mem : MapsTo γ (Icc a b) (regularDomain u A)) :
    Complex.exp (∫ s in a..b,
      (deriv (blaschkeProd u A) (γ s) / blaschkeProd u A (γ s)) * deriv γ s) =
      blaschkeProd u A (γ b) / blaschkeProd u A (γ a) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [intervalIntegral.integral_same, Complex.exp_zero,
      div_self (blaschkeProd_ne_zero_of_mem_regularDomain (hγ_mem (left_mem_Icc.mpr le_rfl)))]
  have hγ_cont : ContinuousOn γ (Icc a b) := hγ.continuousOn
  have hγ_dw_cont : ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab_lt) le_rfl
  have hB_ana : AnalyticOnNhd ℂ (blaschkeProd u A) (poleFreeDisc A) :=
    analyticOnNhd_blaschkeProd_poleFreeDisc u A
  have hB_cont : ContinuousOn (blaschkeProd u A) (poleFreeDisc A) := hB_ana.continuousOn
  have hB'_cont : ContinuousOn (deriv (blaschkeProd u A)) (poleFreeDisc A) :=
    hB_ana.deriv.continuousOn
  have hγ_poleFree : MapsTo γ (Icc a b) (poleFreeDisc A) := fun s hs ↦
    (mem_regularDomain_iff.mp (hγ_mem hs)).1
  let g₀ : ℝ → ℂ := fun s ↦
    (deriv (blaschkeProd u A) (γ s) / blaschkeProd u A (γ s)) * derivWithin γ (Icc a b) s
  have hg₀_cont : ContinuousOn g₀ (Icc a b) :=
    ((hB'_cont.comp hγ_cont hγ_poleFree).div (hB_cont.comp hγ_cont hγ_poleFree)
      (fun s hs ↦ blaschkeProd_ne_zero_of_mem_regularDomain (hγ_mem hs))).mul hγ_dw_cont
  let g_ext : ℝ → ℂ := fun s ↦ g₀ (Set.projIcc a b hab s)
  have hg_ext_cont : Continuous g_ext :=
    hg₀_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc a b hab s).2
  let G : ℝ → ℂ := fun s ↦ ∫ τ in a..s, g_ext τ
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (g_ext s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_ext_cont.intervalIntegrable a s)
      (hg_ext_cont.stronglyMeasurableAtFilter _ (𝓝 s)) hg_ext_cont.continuousAt
  let H : ℝ → ℂ := fun s ↦ blaschkeProd u A (γ s) * Complex.exp (-G s)
  have hH_cont : ContinuousOn H (Icc a b) :=
    (hB_cont.comp hγ_cont hγ_poleFree).mul
      (Complex.continuous_exp.comp_continuousOn
        (fun s _ ↦ (hG_deriv s).continuousAt.continuousWithinAt.neg))
  have hH_deriv : ∀ s ∈ Ioo a b, HasDerivAt H 0 s := by
    intro s hs
    have hs_Icc : s ∈ Icc a b := Ioo_subset_Icc_self hs
    have hnhds : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hγ_diffAt : DifferentiableAt ℝ γ s :=
      (hγ.differentiableOn one_ne_zero s hs_Icc).differentiableAt hnhds
    have hγ_hasDeriv : HasDerivAt γ (derivWithin γ (Icc a b) s) s := by
      rw [derivWithin_of_mem_nhds hnhds]
      exact hγ_diffAt.hasDerivAt
    have hB_hasDeriv : HasDerivAt (blaschkeProd u A) (deriv (blaschkeProd u A) (γ s)) (γ s) :=
      (hB_ana (γ s) (hγ_poleFree hs_Icc)).differentiableAt.hasDerivAt
    have hBγ_hasDeriv : HasDerivAt (fun τ ↦ blaschkeProd u A (γ τ))
        (deriv (blaschkeProd u A) (γ s) * derivWithin γ (Icc a b) s) s := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hB_hasDeriv.scomp s hγ_hasDeriv
    have hexp_hasDeriv : HasDerivAt (fun τ ↦ Complex.exp (-G τ))
        (Complex.exp (-G s) * (-g_ext s)) s :=
      (hG_deriv s).neg.cexp
    have hg_ext_eq : g_ext s = g₀ s := by
      dsimp only [g_ext]
      rw [Set.projIcc_of_mem hab hs_Icc]
    have hB_ne : blaschkeProd u A (γ s) ≠ 0 :=
      blaschkeProd_ne_zero_of_mem_regularDomain (hγ_mem hs_Icc)
    convert hBγ_hasDeriv.mul hexp_hasDeriv using 1
    rw [hg_ext_eq]
    dsimp only [g₀]
    have hcancel : blaschkeProd u A (γ s) *
        (deriv (blaschkeProd u A) (γ s) / blaschkeProd u A (γ s) * derivWithin γ (Icc a b) s) =
        deriv (blaschkeProd u A) (γ s) * derivWithin γ (Icc a b) s := by
      rw [← mul_assoc, mul_div_cancel₀ _ hB_ne]
    calc (0 : ℂ)
        = deriv (blaschkeProd u A) (γ s) * derivWithin γ (Icc a b) s * Complex.exp (-G s) +
            -(deriv (blaschkeProd u A) (γ s) * derivWithin γ (Icc a b) s) * Complex.exp (-G s) := by
          ring
      _ = deriv (blaschkeProd u A) (γ s) * derivWithin γ (Icc a b) s * Complex.exp (-G s) +
            blaschkeProd u A (γ s) *
              (Complex.exp (-G s) * -(deriv (blaschkeProd u A) (γ s) /
                blaschkeProd u A (γ s) * derivWithin γ (Icc a b) s)) := by
          rw [← hcancel]
          ring
  have hH_sub : ∫ s in a..b, (0 : ℂ) = H b - H a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hH_cont hH_deriv
      intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hH_sub
  have hH_eq : H b = H a := sub_eq_zero.mp hH_sub.symm
  have hGa : G a = 0 := intervalIntegral.integral_same
  have hHb_eq : blaschkeProd u A (γ b) * Complex.exp (-G b) = blaschkeProd u A (γ a) := by
    simpa [H, hGa] using hH_eq
  have hBa_ne : blaschkeProd u A (γ a) ≠ 0 :=
    blaschkeProd_ne_zero_of_mem_regularDomain (hγ_mem (left_mem_Icc.mpr hab))
  have hexp_Gb : Complex.exp (G b) = blaschkeProd u A (γ b) / blaschkeProd u A (γ a) := by
    rw [eq_div_iff hBa_ne, ← hHb_eq]
    calc Complex.exp (G b) * (blaschkeProd u A (γ b) * Complex.exp (-G b))
        = blaschkeProd u A (γ b) * (Complex.exp (G b) * Complex.exp (-G b)) := by ring
      _ = blaschkeProd u A (γ b) * Complex.exp (G b + -G b) := by rw [← Complex.exp_add]
      _ = blaschkeProd u A (γ b) := by simp
  have hGb_eq : G b = ∫ s in a..b,
      (deriv (blaschkeProd u A) (γ s) / blaschkeProd u A (γ s)) * deriv γ s := by
    dsimp only [G]
    refine intervalIntegral.integral_congr_ae ?_
    have hne_b : ∀ᵐ s, s ≠ b := MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne_b] with s hsb hs_uIoc
    rw [Set.uIoc_of_le hab] at hs_uIoc
    have hs_Ioo : s ∈ Ioo a b := ⟨hs_uIoc.1, lt_of_le_of_ne hs_uIoc.2 hsb⟩
    have hs_Icc : s ∈ Icc a b := Ioo_subset_Icc_self hs_Ioo
    dsimp only [g_ext, g₀]
    rw [Set.projIcc_of_mem hab hs_Icc, derivWithin_of_mem_nhds (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)]
  rw [← hGb_eq]
  exact hexp_Gb

end LogarithmicContourEquivalence

/-! ### Concrete intended-domain witness (`sampleBlaschkeZeros`, $r = 4/5$) -/

section IntendedDomainWitness

private lemma sample_pole_free_factors {z : ℂ}
    (hden : ∀ a ∈ sampleBlaschkeZeros, starRingEnd ℂ a * z ≠ 1) :
    (1 - (1 / 2 : ℂ) * z) ≠ 0 ∧ (1 + (1 / 2 : ℂ) * z) ≠ 0 ∧
      1 - (1 / 4 : ℂ) * z ^ 2 ≠ 0 := by
  have h1 : (1 - (1 / 2 : ℂ) * z) ≠ 0 := by
    have h := hden (1 / 2) (by simp [sampleBlaschkeZeros_def])
    have hc : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simp only [map_div₀, map_one, map_ofNat]
    rw [hc] at h
    intro h0
    apply h
    linear_combination -h0
  have h2 : (1 + (1 / 2 : ℂ) * z) ≠ 0 := by
    have h := hden (-1 / 2) (by simp [sampleBlaschkeZeros_def])
    have hc : starRingEnd ℂ (-1 / 2 : ℂ) = (-1 / 2 : ℂ) := by
      simp only [map_div₀, map_neg, map_one, map_ofNat]
    rw [hc] at h
    intro h0
    apply h
    linear_combination -h0
  refine ⟨h1, h2, ?_⟩
  have hprod : (1 - (1 / 2 : ℂ) * z) * (1 + (1 / 2 : ℂ) * z) ≠ 0 := mul_ne_zero h1 h2
  convert hprod using 1
  ring

/-- On the pole-free locus, the sample Blaschke product with zeros $\{1/2, -1/2\}$ simplifies to
$(z^2 - 1/4) / (1 - z^2 / 4)$. -/
theorem blaschkeProd_one_sampleBlaschkeZeros_eq {z : ℂ}
    (hden : ∀ a ∈ sampleBlaschkeZeros, starRingEnd ℂ a * z ≠ 1) :
    blaschkeProd 1 sampleBlaschkeZeros z = (z ^ 2 - 1 / 4) / (1 - (1 / 4) * z ^ 2) := by
  obtain ⟨h1, h2, hden2⟩ := sample_pole_free_factors hden
  have hc1 : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
  have hc2 : starRingEnd ℂ (-1 / 2 : ℂ) = (-1 / 2 : ℂ) := by
    simp only [map_div₀, map_neg, map_one, map_ofNat]
  rw [sampleBlaschkeZeros_def, Multiset.insert_eq_cons, blaschkeProd_cons, blaschkeProd_def,
    Multiset.map_singleton, Multiset.prod_singleton, blaschkeFn_def, blaschkeFn_def, hc1, hc2,
    Circle.coe_one, one_mul]
  field_simp [h1, h2, hden2]
  ring

/-- Derivative of `blaschkeProd 1 sampleBlaschkeZeros` on its pole-free open domain. -/
theorem hasDerivAt_blaschkeProd_one_sampleBlaschkeZeros {z : ℂ}
    (hden : ∀ a ∈ sampleBlaschkeZeros, starRingEnd ℂ a * z ≠ 1) :
    HasDerivAt (blaschkeProd 1 sampleBlaschkeZeros)
      ((15 / 8 : ℂ) * z / (1 - (1 / 4 : ℂ) * z ^ 2) ^ 2) z := by
  let U : Set ℂ := {w : ℂ | ∀ a ∈ sampleBlaschkeZeros, starRingEnd ℂ a * w ≠ 1}
  have hU_open : IsOpen U := Complex.isOpen_setOf_conj_mul_ne_one sampleBlaschkeZeros
  obtain ⟨_, _, hden2⟩ := sample_pole_free_factors hden
  have hd_num : HasDerivAt (fun w : ℂ ↦ w ^ 2 - 1 / 4) (2 * z) z := by
    simpa using ((hasDerivAt_pow 2 z).sub_const (1 / 4 : ℂ))
  have hd_den : HasDerivAt (fun w : ℂ ↦ 1 - (1 / 4 : ℂ) * w ^ 2) (-(1 / 2 : ℂ) * z) z := by
    have hsq : HasDerivAt (fun w : ℂ ↦ (1 / 4 : ℂ) * w ^ 2) ((1 / 2 : ℂ) * z) z := by
      convert (hasDerivAt_pow 2 z).const_mul (1 / 4 : ℂ) using 1
      ring
    convert (hasDerivAt_const z (1 : ℂ)).sub hsq using 1
    ring
  have hd_rat : HasDerivAt (fun w : ℂ ↦ (w ^ 2 - 1 / 4) / (1 - (1 / 4 : ℂ) * w ^ 2))
      ((15 / 8 : ℂ) * z / (1 - (1 / 4 : ℂ) * z ^ 2) ^ 2) z := by
    convert hd_num.div hd_den hden2 using 1
    congr 1
    ring
  refine hd_rat.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hden] with w hw
  exact blaschkeProd_one_sampleBlaschkeZeros_eq hw

/-- The critical point set of `blaschkeProd 1 sampleBlaschkeZeros` is `{0}`. -/
theorem criticalPoints_one_sampleBlaschkeZeros :
    criticalPoints 1 sampleBlaschkeZeros = {(0 : ℂ)} := by
  ext b
  simp only [mem_criticalPoints_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hden, hderiv⟩
    have hd := (hasDerivAt_blaschkeProd_one_sampleBlaschkeZeros hden).deriv
    rw [hd, div_eq_zero_iff] at hderiv
    rcases hderiv with hnum | hden_zero
    · exact (mul_eq_zero.mp hnum).resolve_left (by norm_num)
    · obtain ⟨_, _, hden2⟩ := sample_pole_free_factors hden
      exact absurd (sq_eq_zero_iff.mp hden_zero) hden2
  · rintro rfl
    have hden : ∀ a ∈ sampleBlaschkeZeros, starRingEnd ℂ a * (0 : ℂ) ≠ 1 := by simp
    refine ⟨hden, ?_⟩
    rw [(hasDerivAt_blaschkeProd_one_sampleBlaschkeZeros hden).deriv]
    simp

/-- The critical value set of `blaschkeProd 1 sampleBlaschkeZeros` is `{-1 / 4}`. -/
theorem criticalValues_one_sampleBlaschkeZeros :
    criticalValues 1 sampleBlaschkeZeros = {(-1 / 4 : ℂ)} := by
  rw [criticalValues_def, criticalPoints_one_sampleBlaschkeZeros, Set.image_singleton]
  have hden : ∀ a ∈ sampleBlaschkeZeros, starRingEnd ℂ a * (0 : ℂ) ≠ 1 := by simp
  rw [blaschkeProd_one_sampleBlaschkeZeros_eq hden]
  norm_num

/-- The nested circle $C_{4/5}$ is disjoint from the critical value set $\{-1/4\}$ of
`blaschkeProd 1 sampleBlaschkeZeros`. -/
theorem disjoint_nestedCircle_four_fifths_criticalValues_sample :
    Disjoint (nestedCircle (4 / 5)) (criticalValues 1 sampleBlaschkeZeros) := by
  rw [nestedCircle_eq_sphere (by norm_num), criticalValues_one_sampleBlaschkeZeros,
    Set.disjoint_singleton_right, mem_sphere_zero_iff_norm]
  norm_num

/-- Concrete intended-domain instantiation of Theorem 2 on `sampleBlaschkeZeros = {1/2, -1/2}`
at radius $r = 4/5$, angle $t_0 = 0$, and initial preimage $z_0 = \sqrt{7/8} \in \mathbb{D}$. -/
theorem sampleCircleBranch_witness :
    let z₀ : ℂ := ((Real.sqrt (7 / 8) : ℝ) : ℂ)
    z₀ ∈ closedBall (0 : ℂ) 1 ∧
      blaschkeProd 1 sampleBlaschkeZeros z₀ =
        ((4 / 5 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I) ∧
      ∃! ψ : ℝ → ℂ, ContDiff ℝ ⊤ ψ ∧ ψ 0 = z₀ ∧
        ∀ t : ℝ, blaschkeProd 1 sampleBlaschkeZeros (ψ t) =
          ((4 / 5 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  intro z₀
  have hsqrt_nonneg : 0 ≤ Real.sqrt (7 / 8) := Real.sqrt_nonneg _
  have hsqrt_lt_one : Real.sqrt (7 / 8) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    norm_num
  have hz₀_ball : z₀ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    dsimp only [z₀]
    rw [Complex.norm_real, Real.norm_of_nonneg hsqrt_nonneg]
    exact hsqrt_lt_one.le
  have hz₀_sq : z₀ ^ 2 = (7 / 8 : ℂ) := by
    dsimp only [z₀]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hz₀_eq : blaschkeProd 1 sampleBlaschkeZeros z₀ =
      ((4 / 5 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I) := by
    have hden := closedBall_subset_setOf_conj_mul_ne_one
      isUnitDiscBlaschkeZeros_sampleBlaschkeZeros hz₀_ball
    rw [blaschkeProd_one_sampleBlaschkeZeros_eq hden, hz₀_sq]
    norm_num
  have hne : sampleBlaschkeZeros ≠ 0 := by simp [sampleBlaschkeZeros_def]
  have ht₀ : (0 : ℝ) ∈ unitIntervalI := ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos⟩
  refine ⟨hz₀_ball, hz₀_eq, ?_⟩
  exact existsUnique_circleInverseBranch isUnitDiscBlaschkeZeros_sampleBlaschkeZeros hne
    (by norm_num) (by norm_num) disjoint_nestedCircle_four_fifths_criticalValues_sample
    ht₀ hz₀_ball hz₀_eq

end IntendedDomainWitness

end Papers.arxiv_2108_02042

end
