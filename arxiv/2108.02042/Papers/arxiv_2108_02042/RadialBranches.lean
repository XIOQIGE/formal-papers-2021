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
public import Papers.arxiv_2108_02042.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2108_02042.CircleBranches

/-!
# Radial Inverse Branches, Riesz Factorization, and Differential Equation Form

This module formalizes Section 1 (Riesz factorization Eq. (5), boundary phase lifting Eq. (6), and
Theorem 1 on radial inverse branches) and Section 2 (critical-point localization, differential
equation equivalence Eqs. (7)–(8), trajectory dichotomy, and critical-ray partitioning) of
Tamás Dózsa and Ferenc Schipp, *A generalization of the root function* (`arXiv:2108.02042`).

## Main declarations

- `Papers.arxiv_2108_02042.finite_riesz_blaschke_on_poleFreeDisc`: Section 1, Eq. (5)
  Riesz–Blaschke factorization $f(z) = \mathrm{B}(z) S(z)$ on $B(0, R) \cap \mathbb{D}_R$.
- `Papers.arxiv_2108_02042.boundaryPhase`, `Papers.arxiv_2108_02042.boundaryAngle`,
  `Papers.arxiv_2108_02042.boundaryBranch`,
  `Papers.arxiv_2108_02042.exp_card_mul_boundaryPhase_mul_I`,
  `Papers.arxiv_2108_02042.bijOn_boundaryBranch`: Section 1, Eq. (6) boundary phase function
  $\beta$, inverse angles $\tau_k$, and boundary inverse branches
  $\varphi_k(1, t) = e^{i\tau_k(t)}$.
- `Papers.arxiv_2108_02042.ncard_criticalPoints_le`,
  `Papers.arxiv_2108_02042.criticalPoints_inter_poleFreeDisc_subset_ball`,
  `Papers.arxiv_2108_02042.inv_conj_mem_criticalPoints_iff`: Section 2 critical-point count
  ($\le 2n - 2$), open-disc localization, and circle-reflection symmetry.
- `Papers.arxiv_2108_02042.implicit_eq_iff_ode_Ioo`: Section 2, Eqs. (7)–(8) equivalence between
  the radial implicit equation $\mathrm{B}(\chi(r)) = r e^{it_0}$ and the initial value problem
  $\chi'(r) = f(\chi(r)) / r$ on open intervals $J = (r_1, r_2) \subset (0, \infty)$ in $\Omega$.
- `Papers.arxiv_2108_02042.existsUnique_radialInverseBranch`,
  `Papers.arxiv_2108_02042.radialInverseBranch`,
  `Papers.arxiv_2108_02042.radialInverseBranch_disjoint_of_pos`,
  `Papers.arxiv_2108_02042.theorem_one_radial_branch_family`: Theorem 1, establishing existence,
  uniqueness, $C^\infty$ regularity on $[0, 1]$, pairwise disjointness for $r > 0$, exact fiber
  exhaustion for $r \in (0, 1]$, and closed-disc coverage of the radial inverse branches
  $\varphi_k(r, t)$ for $t \notin T_0$.
- `Papers.arxiv_2108_02042.theorem_one_sampleBlaschkeZeros_witness`: concrete intended-domain
  instantiation of Theorem 1 on `sampleBlaschkeZeros = {1/2, -1/2}`.
-/

public section

namespace Papers.arxiv_2108_02042

open Complex Filter Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Section 1 bridges: Riesz factorization (Eq. (5)) and boundary branches (Eq. (6)) -/

section SectionOneBridges

/-- **Section 1, Eq. (5) (Riesz–Blaschke factorization on $\mathbb{D}_R$)**: every
non-identically-zero holomorphic function $f$ on $B(0, R)$ ($R > 1$) factors as
$f(z) = \mathrm{B}(z) S(z)$ on $B(0, R) \cap \mathbb{D}_R$ for a finite unit-disc zero multiset $A$
and a holomorphic function $S$ on $B(0, R)$ with no zeros in $\mathbb{D}$. -/
theorem finite_riesz_blaschke_on_poleFreeDisc {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hf_ne : ∃ z₀ ∈ ball (0 : ℂ) R, f z₀ ≠ 0) :
    ∃ (A : Multiset ℂ) (S : ℂ → ℂ),
      Complex.IsUnitDiscBlaschkeZeros A ∧
      DifferentiableOn ℂ S (ball (0 : ℂ) R) ∧
      (∀ z ∈ ball (0 : ℂ) 1, S z ≠ 0) ∧
      ∀ z ∈ ball (0 : ℂ) R ∩ poleFreeDisc A, f z = blaschkeProd 1 A z * S z :=
  Complex.finite_riesz_blaschke_factorization hR hf_diff hf_ne

/-- The boundary phase lifting function $\beta = \beta_n : \mathbb{R} \to \mathbb{R}$ from
Section 1, Eq. (6). -/
@[nolint defsWithUnderscore]
noncomputable def boundaryPhase (u : Circle) (A : Multiset ℂ) (t : ℝ) : ℝ :=
  Complex.blaschkeBoundaryPhase u A t

/-- Explicit formula unfolding `boundaryPhase`. -/
theorem boundaryPhase_def (u : Circle) (A : Multiset ℂ) (t : ℝ) :
    boundaryPhase u A t =
      (Complex.arg (u : ℂ) + (A.map fun a ↦ Complex.blaschkePhaseFactor a t).sum) /
        (A.card : ℝ) :=
  Complex.blaschkeBoundaryPhase_def u A t

/-- Smoothness ($C^\infty$) of `boundaryPhase u A` on $\mathbb{R}$. -/
theorem contDiff_boundaryPhase (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    ContDiff ℝ ⊤ (boundaryPhase u A) :=
  Complex.contDiff_blaschkeBoundaryPhase u hA

/-- Strict monotonicity of `boundaryPhase u A` on $\mathbb{R}$. -/
theorem strictMono_boundaryPhase (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    StrictMono (boundaryPhase u A) :=
  Complex.strictMono_blaschkeBoundaryPhase u hA hne

/-- $2\pi$-equivariance $\beta(t + 2\pi) = \beta(t) + 2\pi$ of `boundaryPhase u A`. -/
theorem boundaryPhase_add_two_pi (u : Circle) {A : Multiset ℂ} (hne : A ≠ 0) (t : ℝ) :
    boundaryPhase u A (t + 2 * Real.pi) = boundaryPhase u A t + 2 * Real.pi := by
  simpa [boundaryPhase] using Complex.blaschkeBoundaryPhase_add_two_pi_mul_int u hne t 1

/-- **Section 1, Eq. (6)**: $\mathrm{B}(e^{it}) = e^{i n \beta(t)}$ for all $t \in \mathbb{R}$. -/
theorem exp_card_mul_boundaryPhase_mul_I (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (t : ℝ) :
    Complex.exp ((A.card : ℂ) * (boundaryPhase u A t : ℂ) * Complex.I) =
      blaschkeProd u A (Complex.exp ((t : ℂ) * Complex.I)) :=
  Complex.exp_card_mul_blaschkeBoundaryPhase_mul_I u hA hne t

/-- The $k$-th boundary inverse angle $\tau_k(t) := \beta^{-1}((t + 2\pi k) / n)$. -/
@[nolint defsWithUnderscore]
noncomputable def boundaryAngle (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) : ℝ :=
  Complex.blaschkeBoundaryAngle u hA hne k t

/-- Explicit formula unfolding `boundaryAngle`. -/
theorem boundaryAngle_def (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) :
    boundaryAngle u hA hne k t =
      (Complex.blaschkeBoundaryPhaseOrderIso u hA hne).symm
        ((t + 2 * Real.pi * (k : ℝ)) / (A.card : ℝ)) :=
  Complex.blaschkeBoundaryAngle_def u hA hne k t

/-- The $k$-th boundary inverse branch $\varphi_k(1, t) := e^{i \tau_k(t)}$ on $\mathbb{T}$. -/
@[nolint defsWithUnderscore]
noncomputable def boundaryBranch (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) : ℂ :=
  Complex.blaschkeBoundaryBranch u hA hne k t

/-- Explicit formula unfolding `boundaryBranch`. -/
theorem boundaryBranch_def (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) :
    boundaryBranch u hA hne k t =
      Complex.exp ((boundaryAngle u hA hne k t : ℂ) * Complex.I) :=
  Complex.blaschkeBoundaryBranch_def u hA hne k t

/-- Smoothness ($C^\infty$) of `boundaryBranch u hA hne k` on $\mathbb{R}$. -/
theorem contDiff_boundaryBranch (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) :
    ContDiff ℝ ⊤ (boundaryBranch u hA hne k) :=
  Complex.contDiff_blaschkeBoundaryBranch u hA hne k

/-- Every boundary inverse branch lies on the unit circle $\mathbb{T}$. -/
theorem norm_boundaryBranch_eq_one (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) :
    ‖boundaryBranch u hA hne k t‖ = 1 :=
  Complex.norm_blaschkeBoundaryBranch_eq_one u hA hne k t

/-- Boundary right-inverse identity $\mathrm{B}(\varphi_k(1, t)) = e^{it}$. -/
theorem blaschkeProd_boundaryBranch (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) :
    blaschkeProd u A (boundaryBranch u hA hne k t) = Complex.exp ((t : ℂ) * Complex.I) :=
  Complex.blaschkeProduct_blaschkeBoundaryBranch u hA hne k t

/-- Bijection of the $n$ boundary inverse branches $k \mapsto \varphi_k(1, t)$ onto the unit-circle
fiber $\{z \in \mathbb{C} \mid \mathrm{B}(z) = e^{it}\}$. -/
theorem bijOn_boundaryBranch (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (t : ℝ) :
    BijOn (fun k : Fin A.card ↦ boundaryBranch u hA hne k t) univ
      {z : ℂ | blaschkeProd u A z = Complex.exp ((t : ℂ) * Complex.I)} :=
  Complex.bijOn_blaschkeBoundaryBranch u hA hne t

/-- Monomial specialization: when $u = 1$ and $A = \{0, \dots, 0\}$ ($n$ zeros at $0$),
`boundaryBranch` coincides with `posNthRootBranch n k 1 t`. -/
theorem boundaryBranch_one_replicate_zero {n : ℕ} (hn : n ≠ 0)
    (hA : Complex.IsUnitDiscBlaschkeZeros (Multiset.replicate n 0))
    (hne : (Multiset.replicate n (0 : ℂ)) ≠ 0)
    (k : Fin (Multiset.replicate n (0 : ℂ)).card) (t : ℝ) :
    boundaryBranch 1 hA hne k t = posNthRootBranch n k 1 t := by
  rw [boundaryBranch, Complex.blaschkeBoundaryBranch_one_replicate_zero hn hA hne k t,
    posNthRootBranch_def]
  simp only [Complex.ofReal_one, Real.one_rpow, one_mul]
  congr 1
  push_cast
  ring_nf

end SectionOneBridges

/-! ### Section 2 critical-locus properties, ODE equivalence, and trajectory partitioning -/

section CriticalLocusAndODE

/-- Identification of `criticalPoints` with `Complex.blaschkeCriticalPoints`. -/
theorem criticalPoints_eq_blaschkeCriticalPoints (u : Circle) (A : Multiset ℂ) :
    criticalPoints u A = Complex.blaschkeCriticalPoints u A := rfl

/-- Identification of `criticalValues` with `Complex.blaschkeCriticalValues`. -/
theorem criticalValues_eq_blaschkeCriticalValues (u : Circle) (A : Multiset ℂ) :
    criticalValues u A = Complex.blaschkeCriticalValues u A := rfl

/-- Identification of `poleFreeDisc` with `Complex.blaschkePoleFreeDisc`. -/
theorem poleFreeDisc_eq_blaschkePoleFreeDisc (A : Multiset ℂ) :
    poleFreeDisc A = Complex.blaschkePoleFreeDisc A := rfl

/-- **Section 2 (Critical point finiteness)**: $\mathrm{B}$ has finitely many critical points. -/
theorem finite_criticalPoints (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    (criticalPoints u A).Finite :=
  Complex.finite_blaschkeCriticalPoints u hA hne

/-- Upper bound $\# A' \le 2 \#A - 2$ on the number of critical points. -/
theorem ncard_criticalPoints_le (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    (criticalPoints u A).ncard ≤ 2 * A.card - 2 :=
  Complex.ncard_blaschkeCriticalPoints_le u hA hne

/-- Finiteness of the critical value set $K = \mathrm{B}(A')$. -/
theorem finite_criticalValues (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    (criticalValues u A).Finite :=
  Complex.finite_blaschkeCriticalValues u hA hne

/-- Every critical point in $\mathbb{D}_R$ lies in the open unit disc $\mathbb{D}$. -/
theorem criticalPoints_inter_poleFreeDisc_subset_ball (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    criticalPoints u A ∩ poleFreeDisc A ⊆ ball (0 : ℂ) 1 :=
  fun _ hz ↦ Complex.mem_ball_of_mem_blaschkeCriticalPoints_inter_poleFreeDisc u hA hne hz

/-- The derivative $\mathrm{B}'(z)$ never vanishes on the unit circle $\mathbb{T}$. -/
theorem deriv_blaschkeProd_ne_zero_on_sphere (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    deriv (blaschkeProd u A) z ≠ 0 :=
  Complex.deriv_blaschkeProduct_ne_zero_of_mem_sphere u hA hne hz

/-- Reflection symmetry $b \in A' \iff 1 / \overline{b} \in A'$ across $\mathbb{T}$. -/
theorem inv_conj_mem_criticalPoints_iff (u : Circle) (A : Multiset ℂ) {b : ℂ} (hb0 : b ≠ 0)
    (hden1 : ∀ a ∈ A, starRingEnd ℂ a * b ≠ 1)
    (hden2 : ∀ a ∈ A, starRingEnd ℂ a * (starRingEnd ℂ b)⁻¹ ≠ 1) :
    (starRingEnd ℂ b)⁻¹ ∈ criticalPoints u A ↔ b ∈ criticalPoints u A :=
  Complex.inv_conj_mem_blaschkeCriticalPoints_iff u A hb0 hden1 hden2

/-- **Section 2, Eqs. (7)–(8) (Differential equation equivalence)**: on any open interval
$J = (r_1, r_2) \subset (0, \infty)$ containing $r_0$, a differentiable trajectory
$\chi : \mathbb{R} \to \Omega$ with $\chi(r_0) = z_0$ and $\mathrm{B}(z_0) = r_0 e^{it_0}$ solves
the radial implicit equation $\mathrm{B}(\chi(r)) = r e^{it_0}$ on $J$ if and only if it solves the
initial value problem $\chi'(r) = f(\chi(r)) / r$ on $J$. -/
theorem implicit_eq_iff_ode_Ioo {u : Circle} {A : Multiset ℂ} {r₁ r₂ r₀ : ℝ}
    (hr₁_nonneg : 0 ≤ r₁) (hr₀ : r₀ ∈ Ioo r₁ r₂) {t₀ : ℝ} {z₀ : ℂ}
    (hz₀_eq : blaschkeProd u A z₀ = (r₀ : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I))
    {χ : ℝ → ℂ} (hχ_mem : MapsTo χ (Ioo r₁ r₂) (regularDomain u A))
    (hχ_deriv : ∀ r ∈ Ioo r₁ r₂, HasDerivAt χ (deriv χ r) r) (hχ_r₀ : χ r₀ = z₀) :
    (∀ r ∈ Ioo r₁ r₂, blaschkeProd u A (χ r) = (r : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I)) ↔
      (∀ r ∈ Ioo r₁ r₂, deriv χ r = blaschkeRatio u A (χ r) / (r : ℂ)) := by
  have hB_ana : AnalyticOnNhd ℂ (blaschkeProd u A) (poleFreeDisc A) :=
    analyticOnNhd_blaschkeProd_poleFreeDisc u A
  have hB_comp_deriv : ∀ r ∈ Ioo r₁ r₂,
      HasDerivAt (fun s : ℝ ↦ blaschkeProd u A (χ s))
        (deriv (blaschkeProd u A) (χ r) * deriv χ r) r := by
    intro r hr
    have h1 : HasDerivAt (blaschkeProd u A) (deriv (blaschkeProd u A) (χ r)) (χ r) :=
      (hB_ana (χ r) (mem_regularDomain_iff.mp (hχ_mem hr)).1).differentiableAt.hasDerivAt
    exact h1.comp r (hχ_deriv r hr)
  constructor
  · intro himpl r hr
    have hr_pos : 0 < r := lt_of_le_of_lt hr₁_nonneg hr.1
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hB'_ne : deriv (blaschkeProd u A) (χ r) ≠ 0 :=
      deriv_blaschkeProd_ne_zero_of_mem_regularDomain (hχ_mem hr)
    have h_rhs_deriv : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I))
        (Complex.exp ((t₀ : ℂ) * Complex.I)) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
        (Complex.exp ((t₀ : ℂ) * Complex.I))
    have h_lhs_deriv : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I))
        (deriv (blaschkeProd u A) (χ r) * deriv χ r) r := by
      refine (hB_comp_deriv r hr).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      exact (himpl s hs).symm
    have hprod_eq : deriv (blaschkeProd u A) (χ r) * deriv χ r =
        Complex.exp ((t₀ : ℂ) * Complex.I) :=
      h_lhs_deriv.unique h_rhs_deriv
    rw [blaschkeRatio_def, himpl r hr]
    field_simp [hr_ne, hB'_ne]
    exact (mul_comm _ _).trans hprod_eq
  · intro hode
    let H : ℝ → ℂ := fun s ↦ blaschkeProd u A (χ s) / (s : ℂ)
    have hH_deriv : ∀ r ∈ Ioo r₁ r₂, HasDerivAt H 0 r := by
      intro r hr
      have hr_pos : 0 < r := lt_of_le_of_lt hr₁_nonneg hr.1
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hB'_ne : deriv (blaschkeProd u A) (χ r) ≠ 0 :=
        deriv_blaschkeProd_ne_zero_of_mem_regularDomain (hχ_mem hr)
      have hquot : HasDerivAt H
          ((deriv (blaschkeProd u A) (χ r) * deriv χ r * (r : ℂ) -
              blaschkeProd u A (χ r) * 1) / (r : ℂ) ^ 2) r :=
        (hB_comp_deriv r hr).div Complex.ofRealCLM.hasDerivAt hr_ne
      convert hquot using 1
      rw [hode r hr, blaschkeRatio_def]
      field_simp [hr_ne, hB'_ne]
      ring
    have hH_const : ∀ r ∈ Ioo r₁ r₂, H r = H r₀ :=
      fun r hr ↦ isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo r₁ r₂).isPreconnected
        (fun s hs ↦ (hH_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hH_deriv s hs).deriv) hr hr₀
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt hr₁_nonneg hr.1
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hr₀_pos : 0 < r₀ := lt_of_le_of_lt hr₁_nonneg hr₀.1
    have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
    have hH_r := hH_const r hr
    dsimp only [H] at hH_r
    rw [hχ_r₀, hz₀_eq, mul_div_cancel_left₀ _ hr₀_ne, div_eq_iff hr_ne] at hH_r
    exact hH_r.trans (mul_comm _ _)

/-- **Section 2 (Critical-ray radius finiteness)**: for every angle $t \in \mathbb{R}$, the set of
critical radii $\{r \in [0, 1] \mid r e^{it} \in K\}$ is finite, partitioning $S_t \setminus K$
into finitely many open intervals. -/
theorem finite_criticalRadii_on_radialSegment (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (t : ℝ) :
    {r ∈ Icc (0 : ℝ) 1 |
      (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ criticalValues u A}.Finite := by
  let g : ℝ → ℂ := fun r ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hsub : {r ∈ Icc (0 : ℝ) 1 | g r ∈ criticalValues u A} ⊆
      g ⁻¹' criticalValues u A := fun _ hr ↦ hr.2
  refine ((finite_criticalValues u hA hne).preimage ?_).subset hsub
  intro r₁ _ r₂ _ heq
  dsimp only [g] at heq
  have hexp_ne : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  exact Complex.ofReal_injective (mul_right_cancel₀ hexp_ne heq)

end CriticalLocusAndODE

/-! ### Local radial lifts, trajectory dichotomy, and Theorem 1 -/

section RadialBranchesTheoremOne

private lemma radialPoint_mem_radialSegment {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : ℝ) :
    (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ radialSegment t :=
  ⟨r, ⟨hr0, hr1⟩, rfl⟩

private lemma contDiff_radialPoint (t : ℝ) :
    ContDiff ℝ ⊤ (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
  Complex.ofRealCLM.contDiff.mul contDiff_const

private lemma mem_regularDomain_of_blaschkeProd_eq_radialPoint {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t : ℝ}
    (ht : t ∉ criticalParams u A) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {z : ℂ}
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
    have hne0 : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
    exact hne0 (hz.symm.trans hB0)
  · intro hzCrit
    exact ht ⟨(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I),
      radialPoint_mem_radialSegment hr0.le hr1 t, ⟨z, hzCrit, hz⟩⟩

private structure LocalRadialLift (u : Circle) (A : Multiset ℂ) (t r₁ : ℝ) (z₁ : ℂ) where
  e : OpenPartialHomeomorph ℂ ℂ
  V : Set ℝ
  hV_open : IsOpen V
  hr₁_mem : r₁ ∈ V
  he_coe : (e : ℂ → ℂ) = blaschkeProd u A
  hz₁_src : z₁ ∈ e.source
  he_symm_w : e.symm ((r₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = z₁
  hV_maps : ∀ r ∈ V, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ e.target
  hV_smooth : ∀ r ∈ V ∩ Icc (0 : ℝ) 1,
    ContDiffAt ℝ ⊤ (fun s : ℝ ↦ e.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) r

private lemma exists_localRadialLift {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {t : ℝ} (ht : t ∉ criticalParams u A)
    {r₁ : ℝ} (hr₁ : r₁ ∈ Icc (0 : ℝ) 1) {z₁ : ℂ} (hz₁_ball : z₁ ∈ closedBall (0 : ℂ) 1)
    (hz₁_eq : blaschkeProd u A z₁ = (r₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    Nonempty (LocalRadialLift u A t r₁ z₁) := by
  have hz₁_pole : z₁ ∈ poleFreeDisc A := closedBall_subset_poleFreeDisc hA hz₁_ball
  have hderiv_ne : deriv (blaschkeProd u A) z₁ ≠ 0 := by
    intro hderiv0
    have hz₁_crit : z₁ ∈ criticalPoints u A :=
      ⟨poleFreeDisc_subset_setOf_conj_mul_ne_one A hz₁_pole, hderiv0⟩
    exact ht ⟨(r₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I),
      radialPoint_mem_radialSegment hr₁.1 hr₁.2 t, ⟨z₁, hz₁_crit, hz₁_eq⟩⟩
  have hana : AnalyticAt ℂ (blaschkeProd u A) z₁ :=
    analyticOnNhd_blaschkeProd_poleFreeDisc u A z₁ hz₁_pole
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
  let U₀ : Set ℂ := {z : ℂ | ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1}
  have hU₀_open : IsOpen U₀ := Complex.isOpen_setOf_conj_mul_ne_one A
  let V : Set ℝ :=
    (w ⁻¹' e.target) ∩ ((fun r ↦ e.symm (w r)) ⁻¹' U₀)
  have hw_r₁_tgt : w r₁ ∈ e.target := by
    change (r₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ e.target
    rw [← hz₁_eq, ← he_coe]
    exact e.map_source hz₁_src
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    refine Filter.inter_mem
      ((e.open_target.preimage (contDiff_radialPoint t).continuous).mem_nhds hr.1) ?_
    have hcont_symm : ContinuousAt (fun s ↦ e.symm (w s)) r :=
      (e.continuousAt_symm hr.1).comp (contDiff_radialPoint t).continuous.continuousAt
    exact hcont_symm.preimage_mem_nhds (hU₀_open.mem_nhds hr.2)
  have hr₁_mem : r₁ ∈ V := by
    refine ⟨hw_r₁_tgt, ?_⟩
    change e.symm ((r₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∈ U₀
    rw [he_symm_w]
    exact poleFreeDisc_subset_setOf_conj_mul_ne_one A hz₁_pole
  refine ⟨⟨e, V, hV_open, hr₁_mem, he_coe, hz₁_src, he_symm_w, fun r hr ↦ hr.1, ?_⟩⟩
  rintro r ⟨hrV, hr_Icc⟩
  have hw_tgt : w r ∈ e.target := hrV.1
  have hz_U₀ : e.symm (w r) ∈ U₀ := hrV.2
  have hB_symm : blaschkeProd u A (e.symm (w r)) = w r := by
    rw [← he_coe]
    exact e.right_inv hw_tgt
  have hderiv_r : deriv (blaschkeProd u A) (e.symm (w r)) ≠ 0 := by
    intro hderiv0
    have hcrit : e.symm (w r) ∈ criticalPoints u A := ⟨hz_U₀, hderiv0⟩
    exact ht ⟨w r, radialPoint_mem_radialSegment hr_Icc.1 hr_Icc.2 t,
      ⟨e.symm (w r), hcrit, hB_symm⟩⟩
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
  exact hcd_symm_R.comp r (contDiff_radialPoint t).contDiffAt

/-- **Section 2 (Trajectory uniqueness / dichotomy)**: any two continuous radial lifts of
$r \mapsto r e^{it}$ into $\overline{\mathbb{D}}$ along a connected radius set
$s \subseteq [0, 1]$ ($t \notin T_0$) that agree at one radius $r_0 \in s$ agree on all of $s$. -/
theorem eqOn_of_continuousOn_blaschkeProd_eq_radial {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {t : ℝ} (ht : t ∉ criticalParams u A)
    {s : Set ℝ} (hs : IsConnected s) (hs_sub : s ⊆ Icc (0 : ℝ) 1) {r₀ : ℝ} (hr₀ : r₀ ∈ s)
    {φ₁ φ₂ : ℝ → ℂ} (hφ₁_cont : ContinuousOn φ₁ s) (hφ₂_cont : ContinuousOn φ₂ s)
    (hφ₁_ball : MapsTo φ₁ s (closedBall (0 : ℂ) 1))
    (heq₀ : φ₁ r₀ = φ₂ r₀)
    (hφ₁_eq : ∀ r ∈ s, blaschkeProd u A (φ₁ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (hφ₂_eq : ∀ r ∈ s, blaschkeProd u A (φ₂ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    EqOn φ₁ φ₂ s := by
  let S : Set s := {x : s | φ₁ x = φ₂ x}
  have hS_ne : S.Nonempty := ⟨⟨r₀, hr₀⟩, heq₀⟩
  have hS_closed : IsClosed S :=
    isClosed_eq hφ₁_cont.domRestrict hφ₂_cont.domRestrict
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r₁, hr₁⟩ (h_eq1 : φ₁ r₁ = φ₂ r₁)
    obtain ⟨L⟩ := exists_localRadialLift hA ht (hs_sub hr₁) (hφ₁_ball hr₁) (hφ₁_eq r₁ hr₁)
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
  have hmem : (⟨r, hr⟩ : s) ∈ S := by rw [hS_univ]; exact trivial
  exact hmem

private lemma mapsTo_closedBall_of_continuousOn_Icc {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t a b : ℝ}
    (ha0 : 0 ≤ a) (hb_pos : 0 < b) (hb1 : b ≤ 1) {φ : ℝ → ℂ}
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_eq : ∀ r ∈ Icc a b, blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    MapsTo φ (Icc a b) (closedBall (0 : ℂ) 1) := by
  by_cases hab : a < b
  · have hIoc_maps : MapsTo φ (Ioc a b) (closedBall (0 : ℂ) 1) := by
      intro r hr
      exact mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne
        (lt_of_le_of_lt ha0 hr.1) (hr.2.trans hb1) (hφ_eq r ⟨hr.1.le, hr.2⟩)
    have hclos : closure (Ioc a b) = Icc a b := closure_Ioc hab.ne
    have hcont_clos : ContinuousOn φ (closure (Ioc a b)) := by rwa [hclos]
    intro r hr
    rw [← hclos] at hr
    exact (isClosed_closedBall.closure_subset_iff.mpr hIoc_maps.image_subset)
      (hcont_clos.image_closure (mem_image_of_mem φ hr))
  · intro r hr
    have hba : b ≤ a := not_lt.mp hab
    have hreq : r = b := le_antisymm hr.2 (hba.trans hr.1)
    subst hreq
    exact mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne hb_pos hb1 (hφ_eq r hr)

private lemma glue_continuousOn_Icc_radial {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) (hfg : f b = g b) :
    ContinuousOn (fun r ↦ if r ≤ b then f r else g r) (Icc a c) := by
  have hunion : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc hab hbc).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine hf.congr fun r hr ↦ ?_
    simp [hr.2]
  · refine hg.congr fun r hr ↦ ?_
    by_cases hrb : r ≤ b
    · have hbeq : r = b := le_antisymm hrb hr.1
      subst hbeq
      simp [hfg]
    · simp [hrb]

private lemma exists_continuousOn_Icc_left_radial {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t : ℝ}
    (ht : t ∉ criticalParams u A) {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1)
    {z₀ : ℂ} (hz₀_eq : blaschkeProd u A z₀ = (r₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc (0 : ℝ) r₀) ∧ φ r₀ = z₀ ∧
      ∀ r ∈ Icc (0 : ℝ) r₀,
        blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  let P : ℝ → Prop := fun a ↦
    ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc a r₀) ∧ φ r₀ = z₀ ∧
      ∀ r ∈ Icc a r₀, blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let E : Set ℝ := {a ∈ Icc (0 : ℝ) r₀ | P a}
  have hr₀_E : r₀ ∈ E := by
    refine ⟨⟨hr₀_pos.le, le_rfl⟩, fun _ ↦ z₀, continuousOn_const, rfl, fun r hr ↦ ?_⟩
    have hreq : r = r₀ := le_antisymm hr.2 hr.1
    subst hreq
    exact hz₀_eq
  have hE_bdd : BddBelow E := ⟨0, fun a ha ↦ ha.1.1⟩
  let a_star : ℝ := sInf E
  have ha_star_le : a_star ≤ r₀ := csInf_le hE_bdd hr₀_E
  have ha_star_ge : 0 ≤ a_star := le_csInf ⟨r₀, hr₀_E⟩ fun a ha ↦ ha.1.1
  have ha_star_P : P a_star := by
    obtain ⟨seq, hseq_mono, hseq_lim, hseq_mem⟩ := exists_seq_tendsto_sInf ⟨r₀, hr₀_E⟩ hE_bdd
    have hseq_P : ∀ n, ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc (seq n) r₀) ∧ φ r₀ = z₀ ∧
        ∀ r ∈ Icc (seq n) r₀,
          blaschkeProd u A (φ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
      fun n ↦ (hseq_mem n).2
    choose φ_seq hφ_cont hφ_r₀ hφ_eq using hseq_P
    let z_seq : ℕ → ℂ := fun n ↦ φ_seq n (seq n)
    have hz_mem : ∀ n, z_seq n ∈ closedBall (0 : ℂ) 1 := fun n ↦
      mapsTo_closedBall_of_continuousOn_Icc hA hne (hseq_mem n).1.1 hr₀_pos hr₀_le (hφ_cont n)
        (hφ_eq n) ⟨le_rfl, (hseq_mem n).1.2⟩
    obtain ⟨z_star, hz_star_cb, ψ, hψ_mono, hz_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hz_mem
    have hseq_sub_lim : Tendsto (seq ∘ ψ) atTop (𝓝 a_star) :=
      hseq_lim.comp hψ_mono.tendsto_atTop
    have hB_z_star :
        blaschkeProd u A z_star = (a_star : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      have hB_cont : ContinuousAt (blaschkeProd u A) z_star :=
        (analyticOnNhd_blaschkeProduct_closedBall u hA z_star hz_star_cb).continuousAt
      have h1 : Tendsto (fun k ↦ blaschkeProd u A (z_seq (ψ k))) atTop
          (𝓝 (blaschkeProd u A z_star)) := hB_cont.tendsto.comp hz_lim
      have h2 : Tendsto (fun k ↦ ((seq (ψ k) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) atTop
          (𝓝 ((a_star : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :=
        (contDiff_radialPoint t).continuous.continuousAt.tendsto.comp hseq_sub_lim
      have heq_fn : (fun k ↦ blaschkeProd u A (z_seq (ψ k))) =
          (fun k ↦ ((seq (ψ k) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
        ext k
        exact hφ_eq (ψ k) (seq (ψ k)) ⟨le_rfl, (hseq_mem (ψ k)).1.2⟩
      rw [heq_fn] at h1
      exact tendsto_nhds_unique h1 h2
    obtain ⟨L⟩ := exists_localRadialLift hA ht ⟨ha_star_ge, ha_star_le.trans hr₀_le⟩
      hz_star_cb hB_z_star
    let φ_loc : ℝ → ℂ := fun r ↦ L.e.symm ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hφ_loc_cont : ContinuousAt φ_loc a_star :=
      (L.hV_smooth a_star ⟨L.hr₁_mem, ha_star_ge, ha_star_le.trans hr₀_le⟩).continuousAt
    have h_ev1 : ∀ᶠ k in atTop, seq (ψ k) ∈ L.V :=
      hseq_sub_lim (L.hV_open.mem_nhds L.hr₁_mem)
    have h_ev2 : ∀ᶠ k in atTop, z_seq (ψ k) ∈ L.e.source :=
      hz_lim (L.e.open_source.mem_nhds L.hz₁_src)
    have h_ev3 : ∀ᶠ k in atTop, φ_loc (seq (ψ k)) ∈ L.e.source :=
      (hφ_loc_cont.tendsto.comp hseq_sub_lim)
        (L.e.open_source.mem_nhds (by simpa [φ_loc, L.he_symm_w] using L.hz₁_src))
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open a_star L.hr₁_mem
    have h_ev4 : ∀ᶠ k in atTop, seq (ψ k) ∈ Metric.ball a_star δ :=
      hseq_sub_lim (Metric.ball_mem_nhds a_star hδ_pos)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (h_ev1.and (h_ev2.and (h_ev3.and h_ev4))).exists
    let a_k := seq (ψ k)
    have hak_le : a_k ≤ r₀ := (hseq_mem (ψ k)).1.2
    have hak_ge : a_star ≤ a_k := csInf_le hE_bdd (hseq_mem (ψ k))
    have h_glue_pt : φ_loc a_k = φ_seq (ψ k) a_k := by
      have hB_ak : blaschkeProd u A (φ_loc a_k) = blaschkeProd u A (z_seq (ψ k)) := by
        rw [hφ_eq (ψ k) a_k ⟨le_rfl, hak_le⟩]
        dsimp only [φ_loc]
        rw [← L.he_coe, L.e.right_inv (L.hV_maps a_k hk1)]
      rw [← L.he_coe] at hB_ak
      calc φ_loc a_k = L.e.symm (L.e (φ_loc a_k)) := (L.e.left_inv hk3).symm
        _ = L.e.symm (L.e (z_seq (ψ k))) := congrArg L.e.symm hB_ak
        _ = φ_seq (ψ k) a_k := L.e.left_inv hk2
    have hIcc_sub_V : Icc a_star a_k ⊆ L.V := by
      intro r hr
      apply hball_sub
      rw [Metric.mem_ball, Real.dist_eq] at hk4 ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hak_ge)] at hk4
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
      linarith [hr.2]
    have hφ_loc_Icc_cont : ContinuousOn φ_loc (Icc a_star a_k) := fun r hr ↦
      (L.hV_smooth r ⟨hIcc_sub_V hr, ha_star_ge.trans hr.1,
        (hr.2.trans hak_le).trans hr₀_le⟩).continuousAt.continuousWithinAt
    refine ⟨fun r ↦ if r ≤ a_k then φ_loc r else φ_seq (ψ k) r,
      glue_continuousOn_Icc_radial hak_ge hak_le hφ_loc_Icc_cont (hφ_cont (ψ k)) h_glue_pt, ?_, ?_⟩
    · by_cases hr₀_ak : r₀ ≤ a_k
      · have heq : r₀ = a_k := le_antisymm hr₀_ak hak_le
        simp only [hr₀_ak, ↓reduceIte]
        rw [heq, h_glue_pt, ← heq, hφ_r₀ (ψ k)]
      · simp [hr₀_ak, hφ_r₀ (ψ k)]
    · intro r hr
      dsimp only
      split_ifs with hra
      · have hrV : r ∈ L.V := hIcc_sub_V ⟨hr.1, hra⟩
        dsimp only [φ_loc]
        rw [← L.he_coe, L.e.right_inv (L.hV_maps r hrV)]
      · exact hφ_eq (ψ k) r ⟨le_of_not_ge hra, hr.2⟩
  have ha_star_eq_zero : a_star = 0 := by
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_) ha_star_ge
    obtain ⟨φ_star, hφ_star_cont, hφ_star_r₀, hφ_star_eq⟩ := ha_star_P
    have hstar_cb : φ_star a_star ∈ closedBall (0 : ℂ) 1 :=
      mapsTo_closedBall_of_continuousOn_Icc hA hne ha_star_ge hr₀_pos hr₀_le hφ_star_cont
        hφ_star_eq ⟨le_rfl, ha_star_le⟩
    obtain ⟨L⟩ := exists_localRadialLift hA ht ⟨ha_star_ge, ha_star_le.trans hr₀_le⟩ hstar_cb
      (hφ_star_eq a_star ⟨le_rfl, ha_star_le⟩)
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open a_star L.hr₁_mem
    let a' : ℝ := max 0 (a_star - δ / 2)
    have ha'_lt_a_star : a' < a_star := max_lt hlt (by linarith)
    have ha'_ge_zero : 0 ≤ a' := le_max_left _ _
    let φ_loc : ℝ → ℂ := fun r ↦ L.e.symm ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hIcc_sub_V : Icc a' a_star ⊆ L.V := by
      intro r hr
      apply hball_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]
      have : a_star - δ / 2 ≤ a' := le_max_right _ _
      linarith [hr.1]
    have hφ_loc_cont : ContinuousOn φ_loc (Icc a' a_star) := fun r hr ↦
      (L.hV_smooth r ⟨hIcc_sub_V hr, ha'_ge_zero.trans hr.1,
        (hr.2.trans ha_star_le).trans hr₀_le⟩).continuousAt.continuousWithinAt
    have ha'_E : a' ∈ E := by
      refine ⟨⟨ha'_ge_zero, ha'_lt_a_star.le.trans ha_star_le⟩,
        fun r ↦ if r ≤ a_star then φ_loc r else φ_star r,
        glue_continuousOn_Icc_radial ha'_lt_a_star.le ha_star_le hφ_loc_cont hφ_star_cont
          L.he_symm_w, ?_, ?_⟩
      · by_cases hr₀_as : r₀ ≤ a_star
        · have heq : r₀ = a_star := le_antisymm hr₀_as ha_star_le
          simp only [hr₀_as, ↓reduceIte]
          dsimp only [φ_loc]
          rw [heq, L.he_symm_w, ← heq, hφ_star_r₀]
        · simp [hr₀_as, hφ_star_r₀]
      · intro r hr
        dsimp only
        split_ifs with hra
        · have hrV : r ∈ L.V := hIcc_sub_V ⟨hr.1, hra⟩
          dsimp only [φ_loc]
          rw [← L.he_coe, L.e.right_inv (L.hV_maps r hrV)]
        · exact hφ_star_eq r ⟨le_of_not_ge hra, hr.2⟩
    exact not_lt_of_ge (csInf_le hE_bdd ha'_E) ha'_lt_a_star
  rw [← ha_star_eq_zero]
  exact ha_star_P

/-- **Theorem 1 (Existence and uniqueness of radial inverse branches)**: for any non-critical
angle $t \notin T_0$ and branch index $k \in \{0, \dots, n - 1\}$, there exists a unique continuous
radial inverse branch $\varphi_k(\cdot, t) : [0, 1] \to \mathbb{C}$ satisfying
$\mathrm{B}(\varphi_k(r, t)) = r e^{it}$ for all $r \in [0, 1]$ and
$\varphi_k(1, t) = e^{i\tau_k(t)}$. -/
theorem existsUnique_radialInverseBranch (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) {t : ℝ}
    (ht : t ∉ criticalParams u A) :
    ∃! φ : Icc (0 : ℝ) 1 → ℂ, Continuous φ ∧
      φ ⟨1, zero_le_one, le_rfl⟩ = boundaryBranch u hA hne k t ∧
      ∀ r : Icc (0 : ℝ) 1,
        blaschkeProd u A (φ r) = ((r : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  have hz₀_eq : blaschkeProd u A (boundaryBranch u hA hne k t) =
      ((1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [Complex.ofReal_one, one_mul]
    exact blaschkeProd_boundaryBranch u hA hne k t
  obtain ⟨φ_ext, hφ_cont, hφ_one, hφ_eq⟩ :=
    exists_continuousOn_Icc_left_radial hA hne ht zero_lt_one le_rfl hz₀_eq
  refine ⟨fun r : Icc (0 : ℝ) 1 ↦ φ_ext r,
    ⟨hφ_cont.domRestrict, hφ_one, fun r ↦ hφ_eq r r.2⟩, ?_⟩
  rintro φ' ⟨hφ'_cont, hφ'_one, hφ'_eq⟩
  let ψ' : ℝ → ℂ := fun r ↦ φ' (Set.projIcc 0 1 zero_le_one r)
  have hψ'_cont : ContinuousOn ψ' (Icc (0 : ℝ) 1) :=
    (hφ'_cont.comp continuous_projIcc).continuousOn
  have hψ'_eq : ∀ r ∈ Icc (0 : ℝ) 1,
      blaschkeProd u A (ψ' r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro r hr
    dsimp only [ψ']
    rw [Set.projIcc_of_mem zero_le_one hr]
    exact hφ'_eq ⟨r, hr⟩
  have hψ'_ball : MapsTo ψ' (Icc (0 : ℝ) 1) (closedBall (0 : ℂ) 1) :=
    mapsTo_closedBall_of_continuousOn_Icc hA hne le_rfl zero_lt_one le_rfl hψ'_cont hψ'_eq
  have hψ'_one : ψ' 1 = boundaryBranch u hA hne k t := by
    dsimp only [ψ']
    rw [Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩]
    exact hφ'_one
  have h_agree := eqOn_of_continuousOn_blaschkeProd_eq_radial hA ht
    (isConnected_Icc zero_le_one) Subset.rfl (right_mem_Icc.mpr zero_le_one)
    hψ'_cont hφ_cont hψ'_ball (hψ'_one.trans hφ_one.symm) hψ'_eq hφ_eq
  ext r
  have hr := h_agree r.2
  dsimp only [ψ'] at hr
  rwa [Set.projIcc_of_mem zero_le_one r.2] at hr

/-- The unique continuous radial inverse branch $\varphi_k(\cdot, t) : [0, 1] \to \mathbb{C}$
for $t \notin T_0$. -/
@[nolint defsWithUnderscore]
noncomputable def radialInverseBranch (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) {t : ℝ}
    (ht : t ∉ criticalParams u A) : Icc (0 : ℝ) 1 → ℂ :=
  (existsUnique_radialInverseBranch u hA hne k ht).choose

/-- Continuity of `radialInverseBranch u hA hne k ht` on $[0, 1]$. -/
theorem radialInverseBranch_continuous (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) {t : ℝ}
    (ht : t ∉ criticalParams u A) :
    Continuous (radialInverseBranch u hA hne k ht) :=
  (existsUnique_radialInverseBranch u hA hne k ht).choose_spec.1.1

/-- Terminal boundary condition $\varphi_k(1, t) = e^{i\tau_k(t)}$. -/
theorem radialInverseBranch_one (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) {t : ℝ}
    (ht : t ∉ criticalParams u A) :
    radialInverseBranch u hA hne k ht ⟨1, zero_le_one, le_rfl⟩ =
      boundaryBranch u hA hne k t :=
  (existsUnique_radialInverseBranch u hA hne k ht).choose_spec.1.2.1

/-- Radial right-inverse property $\mathrm{B}(\varphi_k(r, t)) = r e^{it}$ for all
$r \in [0, 1]$. -/
theorem radialInverseBranch_spec (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) {t : ℝ}
    (ht : t ∉ criticalParams u A) (r : Icc (0 : ℝ) 1) :
    blaschkeProd u A (radialInverseBranch u hA hne k ht r) =
      ((r : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
  (existsUnique_radialInverseBranch u hA hne k ht).choose_spec.1.2.2 r

/-- Uniqueness of `radialInverseBranch`: any continuous lift on $[0, 1]$ matching
`boundaryBranch u hA hne k t` at $r = 1$ equals `radialInverseBranch u hA hne k ht`. -/
theorem radialInverseBranch_unique (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) {t : ℝ}
    (ht : t ∉ criticalParams u A) {φ : Icc (0 : ℝ) 1 → ℂ} (hφ_cont : Continuous φ)
    (hφ_one : φ ⟨1, zero_le_one, le_rfl⟩ = boundaryBranch u hA hne k t)
    (hφ_eq : ∀ r : Icc (0 : ℝ) 1,
      blaschkeProd u A (φ r) = ((r : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    φ = radialInverseBranch u hA hne k ht :=
  (existsUnique_radialInverseBranch u hA hne k ht).unique
    ⟨hφ_cont, hφ_one, hφ_eq⟩
    (existsUnique_radialInverseBranch u hA hne k ht).choose_spec.1

/-- Every point on a radial inverse branch lies in the closed unit disc $\overline{\mathbb{D}}$. -/
theorem radialInverseBranch_mem_closedBall (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) {t : ℝ}
    (ht : t ∉ criticalParams u A) (r : Icc (0 : ℝ) 1) :
    radialInverseBranch u hA hne k ht r ∈ closedBall (0 : ℂ) 1 := by
  let ψ : ℝ → ℂ := fun s ↦ radialInverseBranch u hA hne k ht (Set.projIcc 0 1 zero_le_one s)
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) :=
    ((radialInverseBranch_continuous u hA hne k ht).comp continuous_projIcc).continuousOn
  have hψ_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      blaschkeProd u A (ψ s) = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro s hs
    dsimp only [ψ]
    rw [Set.projIcc_of_mem zero_le_one hs]
    exact radialInverseBranch_spec u hA hne k ht ⟨s, hs⟩
  have hmem := mapsTo_closedBall_of_continuousOn_Icc hA hne le_rfl zero_lt_one le_rfl hψ_cont
    hψ_eq r.2
  dsimp only [ψ] at hmem
  rwa [Set.projIcc_of_mem zero_le_one r.2] at hmem

private lemma mem_ball_of_mem_closedBall_of_blaschkeProduct_eq_zero {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hBz : Complex.blaschkeProduct u A z = 0) : z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz) fun h1 ↦ ?_
  have hnorm := Complex.norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr h1)
  rw [hBz, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma norm_blaschkeProduct_le_one_of_mem_closedBall (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖Complex.blaschkeProduct u A z‖ ≤ 1 := by
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz) with h1 | hlt
  · exact (Complex.norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr h1)).le
  · exact Complex.norm_blaschkeProduct_le_one u hA (mem_ball_zero_iff.mpr hlt)

/-- At $r = 0$, every radial inverse branch terminates at a zero $a \in A$ of $\mathrm{B}$. -/
theorem radialInverseBranch_zero_mem (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) {t : ℝ}
    (ht : t ∉ criticalParams u A) :
    radialInverseBranch u hA hne k ht ⟨0, le_rfl, zero_le_one⟩ ∈ A := by
  have hcb := radialInverseBranch_mem_closedBall u hA hne k ht ⟨0, le_rfl, zero_le_one⟩
  have hB0 := radialInverseBranch_spec u hA hne k ht ⟨0, le_rfl, zero_le_one⟩
  simp only [Complex.ofReal_zero, zero_mul, blaschkeProd_eq_blaschkeProduct] at hB0
  exact (Complex.blaschkeProduct_eq_zero_iff u hA
    (mem_ball_of_mem_closedBall_of_blaschkeProduct_eq_zero hA hcb hB0)).mp hB0

/-- For every radius $0 \le r < 1$, $\varphi_k(r, t)$ lies strictly inside the open unit disc
$\mathbb{D}$. -/
theorem radialInverseBranch_mem_ball_of_lt_one (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) {t : ℝ}
    (ht : t ∉ criticalParams u A) {r : Icc (0 : ℝ) 1} (hr1 : (r : ℝ) < 1) :
    radialInverseBranch u hA hne k ht r ∈ ball (0 : ℂ) 1 := by
  rcases eq_or_lt_of_le r.2.1 with hr0 | hr0
  · have hr_eq : r = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hr0.symm
    rw [hr_eq, mem_ball_zero_iff]
    exact hA _ (radialInverseBranch_zero_mem u hA hne k ht)
  · exact mem_ball_of_blaschkeProd_eq_circlePoint_of_lt_one hA hne hr0 hr1
      (radialInverseBranch_spec u hA hne k ht r)

/-- For every positive radius $0 < r \le 1$, $\varphi_k(r, t)$ lies in the regular domain
$\Omega = \mathbb{D}_R \setminus (A \cup A')$. -/
theorem radialInverseBranch_mem_regularDomain_of_pos (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) {t : ℝ}
    (ht : t ∉ criticalParams u A) {r : Icc (0 : ℝ) 1} (hr0 : 0 < (r : ℝ)) :
    radialInverseBranch u hA hne k ht r ∈ regularDomain u A :=
  mem_regularDomain_of_blaschkeProd_eq_radialPoint hA hne ht hr0 r.2.2
    (radialInverseBranch_spec u hA hne k ht r)

/-- Smoothness ($C^\infty$) of the projected radial branch
$r \mapsto \varphi_k(\mathrm{proj}_{[0,1]}(r), t)$ on $[0, 1]$ (including at $r = 0$, since
$0 \notin K$ implies every zero of $\mathrm{B}$ has multiplicity $1$). -/
theorem radialInverseBranch_contDiffOn (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) {t : ℝ}
    (ht : t ∉ criticalParams u A) :
    ContDiffOn ℝ ⊤
      (fun r : ℝ ↦ radialInverseBranch u hA hne k ht (Set.projIcc 0 1 zero_le_one r))
      (Icc (0 : ℝ) 1) := by
  let ψ : ℝ → ℂ := fun r ↦ radialInverseBranch u hA hne k ht (Set.projIcc 0 1 zero_le_one r)
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) :=
    ((radialInverseBranch_continuous u hA hne k ht).comp continuous_projIcc).continuousOn
  have hψ_eq : ∀ r ∈ Icc (0 : ℝ) 1,
      blaschkeProd u A (ψ r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro r hr
    dsimp only [ψ]
    rw [Set.projIcc_of_mem zero_le_one hr]
    exact radialInverseBranch_spec u hA hne k ht ⟨r, hr⟩
  have hψ_ball : MapsTo ψ (Icc (0 : ℝ) 1) (closedBall (0 : ℂ) 1) :=
    mapsTo_closedBall_of_continuousOn_Icc hA hne le_rfl zero_lt_one le_rfl hψ_cont hψ_eq
  intro r₁ hr₁
  obtain ⟨L⟩ := exists_localRadialLift hA ht hr₁ (hψ_ball hr₁) (hψ_eq r₁ hr₁)
  let φ_loc : ℝ → ℂ := fun r ↦ L.e.symm ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open r₁ L.hr₁_mem
  let s : Set ℝ := Icc (0 : ℝ) 1 ∩ Metric.ball r₁ δ
  have hs_conn : IsConnected s :=
    ((convex_Icc (0 : ℝ) 1).inter (convex_ball r₁ δ)).isConnected
      ⟨r₁, hr₁, Metric.mem_ball_self hδ_pos⟩
  have hs_sub : s ⊆ Icc (0 : ℝ) 1 := inter_subset_left
  have hφ_loc_cont : ContinuousOn φ_loc s := fun r hr ↦
    (L.hV_smooth r ⟨hball_sub hr.2, hr.1⟩).continuousAt.continuousWithinAt
  have h_agree := eqOn_of_continuousOn_blaschkeProd_eq_radial hA ht hs_conn hs_sub
    ⟨hr₁, Metric.mem_ball_self hδ_pos⟩ (hψ_cont.mono hs_sub) hφ_loc_cont
    (hψ_ball.mono_left hs_sub) L.he_symm_w.symm (fun r hr ↦ hψ_eq r hr.1)
    (fun r hr ↦ by
      dsimp only [φ_loc]
      rw [← L.he_coe, L.e.right_inv (L.hV_maps r (hball_sub hr.2))])
  have hev : ψ =ᶠ[𝓝[Icc (0 : ℝ) 1] r₁] φ_loc := by
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds r₁ hδ_pos] with r hr_ball hr_Icc
    exact h_agree ⟨hr_Icc, hr_ball⟩
  exact (L.hV_smooth r₁ ⟨L.hr₁_mem, hr₁⟩).contDiffWithinAt.congr_of_eventuallyEq hev
    (h_agree ⟨hr₁, Metric.mem_ball_self hδ_pos⟩)

/-- **Theorem 1 (Pairwise disjointness for $r > 0$)**: for distinct branch indices $k_1 \ne k_2$
and $t \notin T_0$, the radial solution curves $\{\varphi_{k_1}(r, t) : 0 < r \le 1\}$ and
$\{\varphi_{k_2}(r, t) : 0 < r \le 1\}$ are disjoint. -/
theorem radialInverseBranch_disjoint_of_pos (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t : ℝ}
    (ht : t ∉ criticalParams u A) {k₁ k₂ : Fin A.card} (hk : k₁ ≠ k₂) :
    Disjoint ((radialInverseBranch u hA hne k₁ ht) '' {r : Icc (0 : ℝ) 1 | 0 < (r : ℝ)})
      ((radialInverseBranch u hA hne k₂ ht) '' {r : Icc (0 : ℝ) 1 | 0 < (r : ℝ)}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨r₁, hr₁_pos, rfl⟩ ⟨r₂, hr₂_pos, heq⟩
  have hB_eq : ((r₁ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) =
      ((r₂ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [← radialInverseBranch_spec u hA hne k₁ ht r₁, ← radialInverseBranch_spec u hA hne k₂ ht r₂,
      heq]
  have hr_eq : r₁ = r₂ := by
    have hexp_ne : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ hexp_ne hB_eq))
  subst hr_eq
  let ψ₁ : ℝ → ℂ := fun s ↦ radialInverseBranch u hA hne k₁ ht (Set.projIcc 0 1 zero_le_one s)
  let ψ₂ : ℝ → ℂ := fun s ↦ radialInverseBranch u hA hne k₂ ht (Set.projIcc 0 1 zero_le_one s)
  have hψ₁_cont : ContinuousOn ψ₁ (Icc (0 : ℝ) 1) :=
    ((radialInverseBranch_continuous u hA hne k₁ ht).comp continuous_projIcc).continuousOn
  have hψ₂_cont : ContinuousOn ψ₂ (Icc (0 : ℝ) 1) :=
    ((radialInverseBranch_continuous u hA hne k₂ ht).comp continuous_projIcc).continuousOn
  have hψ₁_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      blaschkeProd u A (ψ₁ s) = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro s hs
    dsimp only [ψ₁]
    rw [Set.projIcc_of_mem zero_le_one hs]
    exact radialInverseBranch_spec u hA hne k₁ ht ⟨s, hs⟩
  have hψ₂_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      blaschkeProd u A (ψ₂ s) = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro s hs
    dsimp only [ψ₂]
    rw [Set.projIcc_of_mem zero_le_one hs]
    exact radialInverseBranch_spec u hA hne k₂ ht ⟨s, hs⟩
  have hψ₁_ball : MapsTo ψ₁ (Icc (0 : ℝ) 1) (closedBall (0 : ℂ) 1) :=
    mapsTo_closedBall_of_continuousOn_Icc hA hne le_rfl zero_lt_one le_rfl hψ₁_cont hψ₁_eq
  have heq_r₁ : ψ₁ (r₁ : ℝ) = ψ₂ (r₁ : ℝ) := by
    dsimp only [ψ₁, ψ₂]
    rw [Set.projIcc_of_mem zero_le_one r₁.2]
    exact heq.symm
  have h_agree := eqOn_of_continuousOn_blaschkeProd_eq_radial hA ht
    (isConnected_Icc zero_le_one) Subset.rfl r₁.2
    hψ₁_cont hψ₂_cont hψ₁_ball heq_r₁ hψ₁_eq hψ₂_eq
  have h1_eq := h_agree ⟨zero_le_one, le_rfl⟩
  dsimp only [ψ₁, ψ₂] at h1_eq
  rw [Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩,
    radialInverseBranch_one, radialInverseBranch_one] at h1_eq
  exact hk ((bijOn_boundaryBranch u hA hne t).injOn (mem_univ k₁) (mem_univ k₂) h1_eq)

/-- For every positive radius $r \in (0, 1]$ and non-critical angle $t \notin T_0$, the $n$ radial
branches $k \mapsto \varphi_k(r, t)$ biject onto the fiber
$\{z \in \overline{\mathbb{D}} \mid \mathrm{B}(z) = r e^{it}\}$. -/
theorem bijOn_radialInverseBranch_of_pos (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t : ℝ}
    (ht : t ∉ criticalParams u A) {r : Icc (0 : ℝ) 1} (hr0 : 0 < (r : ℝ)) :
    BijOn (fun k : Fin A.card ↦ radialInverseBranch u hA hne k ht r) univ
      {z ∈ closedBall (0 : ℂ) 1 |
        blaschkeProd u A z = ((r : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)} := by
  refine ⟨fun k _ ↦ ⟨radialInverseBranch_mem_closedBall u hA hne k ht r,
    radialInverseBranch_spec u hA hne k ht r⟩, ?_, ?_⟩
  · intro k₁ _ k₂ _ heq
    by_contra hk
    exact Set.disjoint_left.mp (radialInverseBranch_disjoint_of_pos u hA hne ht hk)
      ⟨r, hr0, rfl⟩ ⟨r, hr0, heq.symm⟩
  · intro z ⟨hz_ball, hz_eq⟩
    let P : ℝ → Prop := fun b ↦
      ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc (r : ℝ) b) ∧ φ (r : ℝ) = z ∧
        ∀ s ∈ Icc (r : ℝ) b, blaschkeProd u A (φ s) = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
    let E : Set ℝ := {b ∈ Icc (r : ℝ) 1 | P b}
    have hr_E : (r : ℝ) ∈ E := by
      refine ⟨⟨le_rfl, r.2.2⟩, fun _ ↦ z, continuousOn_const, rfl, fun s hs ↦ ?_⟩
      have hseq : s = (r : ℝ) := le_antisymm hs.2 hs.1
      subst hseq
      exact hz_eq
    have hE_bdd : BddAbove E := ⟨1, fun b hb ↦ hb.1.2⟩
    let b_star : ℝ := sSup E
    have hb_star_ge : (r : ℝ) ≤ b_star := le_csSup hE_bdd hr_E
    have hb_star_le : b_star ≤ 1 := csSup_le ⟨(r : ℝ), hr_E⟩ fun b hb ↦ hb.1.2
    have hb_star_P : P b_star := by
      obtain ⟨seq, hseq_mono, hseq_lim, hseq_mem⟩ := exists_seq_tendsto_sSup ⟨(r : ℝ), hr_E⟩ hE_bdd
      have hseq_P : ∀ n, ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc (r : ℝ) (seq n)) ∧ φ (r : ℝ) = z ∧
          ∀ s ∈ Icc (r : ℝ) (seq n),
            blaschkeProd u A (φ s) = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
        fun n ↦ (hseq_mem n).2
      choose φ_seq hφ_cont hφ_r hφ_eq using hseq_P
      let z_seq : ℕ → ℂ := fun n ↦ φ_seq n (seq n)
      have hz_mem : ∀ n, z_seq n ∈ closedBall (0 : ℂ) 1 := fun n ↦
        mapsTo_closedBall_of_continuousOn_Icc hA hne r.2.1 (lt_of_lt_of_le hr0 (hseq_mem n).1.1)
          (hseq_mem n).1.2 (hφ_cont n) (hφ_eq n) ⟨(hseq_mem n).1.1, le_rfl⟩
      obtain ⟨z_star, hz_star_cb, ψ, hψ_mono, hz_lim⟩ :=
        (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hz_mem
      have hseq_sub_lim : Tendsto (seq ∘ ψ) atTop (𝓝 b_star) :=
        hseq_lim.comp hψ_mono.tendsto_atTop
      have hB_z_star :
          blaschkeProd u A z_star = (b_star : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
        have hB_cont : ContinuousAt (blaschkeProd u A) z_star :=
          (analyticOnNhd_blaschkeProduct_closedBall u hA z_star hz_star_cb).continuousAt
        have h1 : Tendsto (fun m ↦ blaschkeProd u A (z_seq (ψ m))) atTop
            (𝓝 (blaschkeProd u A z_star)) := hB_cont.tendsto.comp hz_lim
        have h2 : Tendsto (fun m ↦ ((seq (ψ m) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) atTop
            (𝓝 ((b_star : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :=
          (contDiff_radialPoint t).continuous.continuousAt.tendsto.comp hseq_sub_lim
        have heq_fn : (fun m ↦ blaschkeProd u A (z_seq (ψ m))) =
            (fun m ↦ ((seq (ψ m) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
          ext m
          exact hφ_eq (ψ m) (seq (ψ m)) ⟨(hseq_mem (ψ m)).1.1, le_rfl⟩
        rw [heq_fn] at h1
        exact tendsto_nhds_unique h1 h2
      obtain ⟨L⟩ := exists_localRadialLift hA ht ⟨r.2.1.trans hb_star_ge, hb_star_le⟩
        hz_star_cb hB_z_star
      let φ_loc : ℝ → ℂ := fun s ↦ L.e.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      have hφ_loc_cont : ContinuousAt φ_loc b_star :=
        (L.hV_smooth b_star ⟨L.hr₁_mem, r.2.1.trans hb_star_ge, hb_star_le⟩).continuousAt
      have h_ev1 : ∀ᶠ m in atTop, seq (ψ m) ∈ L.V :=
        hseq_sub_lim (L.hV_open.mem_nhds L.hr₁_mem)
      have h_ev2 : ∀ᶠ m in atTop, z_seq (ψ m) ∈ L.e.source :=
        hz_lim (L.e.open_source.mem_nhds L.hz₁_src)
      have h_ev3 : ∀ᶠ m in atTop, φ_loc (seq (ψ m)) ∈ L.e.source :=
        (hφ_loc_cont.tendsto.comp hseq_sub_lim)
          (L.e.open_source.mem_nhds (by simpa [φ_loc, L.he_symm_w] using L.hz₁_src))
      obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open b_star L.hr₁_mem
      have h_ev4 : ∀ᶠ m in atTop, seq (ψ m) ∈ Metric.ball b_star δ :=
        hseq_sub_lim (Metric.ball_mem_nhds b_star hδ_pos)
      obtain ⟨m, hm1, hm2, hm3, hm4⟩ := (h_ev1.and (h_ev2.and (h_ev3.and h_ev4))).exists
      let b_m := seq (ψ m)
      have hbm_ge : (r : ℝ) ≤ b_m := (hseq_mem (ψ m)).1.1
      have hbm_le : b_m ≤ b_star := le_csSup hE_bdd (hseq_mem (ψ m))
      have h_glue_pt : φ_seq (ψ m) b_m = φ_loc b_m := by
        have hB_bm : blaschkeProd u A (z_seq (ψ m)) = blaschkeProd u A (φ_loc b_m) := by
          rw [hφ_eq (ψ m) b_m ⟨hbm_ge, le_rfl⟩]
          dsimp only [φ_loc]
          rw [← L.he_coe, L.e.right_inv (L.hV_maps b_m hm1)]
        rw [← L.he_coe] at hB_bm
        calc φ_seq (ψ m) b_m = L.e.symm (L.e (z_seq (ψ m))) := (L.e.left_inv hm2).symm
          _ = L.e.symm (L.e (φ_loc b_m)) := congrArg L.e.symm hB_bm
          _ = φ_loc b_m := L.e.left_inv hm3
      have hIcc_sub_V : Icc b_m b_star ⊆ L.V := by
        intro s hs
        apply hball_sub
        rw [Metric.mem_ball, Real.dist_eq] at hm4 ⊢
        rw [abs_of_nonpos (sub_nonpos.mpr hbm_le), neg_sub] at hm4
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
        linarith [hs.1]
      have hφ_loc_Icc_cont : ContinuousOn φ_loc (Icc b_m b_star) := fun s hs ↦
        (L.hV_smooth s ⟨hIcc_sub_V hs, (r.2.1.trans hbm_ge).trans hs.1,
          hs.2.trans hb_star_le⟩).continuousAt.continuousWithinAt
      refine ⟨fun s ↦ if s ≤ b_m then φ_seq (ψ m) s else φ_loc s,
        glue_continuousOn_Icc_radial hbm_ge hbm_le (hφ_cont (ψ m)) hφ_loc_Icc_cont h_glue_pt,
        ?_, ?_⟩
      · simp [hbm_ge, hφ_r (ψ m)]
      · intro s hs
        dsimp only
        split_ifs with hsb
        · exact hφ_eq (ψ m) s ⟨hs.1, hsb⟩
        · have hsV : s ∈ L.V := hIcc_sub_V ⟨le_of_not_ge hsb, hs.2⟩
          dsimp only [φ_loc]
          rw [← L.he_coe, L.e.right_inv (L.hV_maps s hsV)]
    have hb_star_eq_one : b_star = 1 := by
      refine le_antisymm hb_star_le (not_lt.mp fun hlt ↦ ?_)
      obtain ⟨φ_star, hφ_star_cont, hφ_star_r, hφ_star_eq⟩ := hb_star_P
      have hstar_cb : φ_star b_star ∈ closedBall (0 : ℂ) 1 :=
        mapsTo_closedBall_of_continuousOn_Icc hA hne r.2.1 (lt_of_lt_of_le hr0 hb_star_ge)
          hb_star_le hφ_star_cont hφ_star_eq ⟨hb_star_ge, le_rfl⟩
      obtain ⟨L⟩ := exists_localRadialLift hA ht ⟨r.2.1.trans hb_star_ge, hb_star_le⟩ hstar_cb
        (hφ_star_eq b_star ⟨hb_star_ge, le_rfl⟩)
      obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open b_star L.hr₁_mem
      let b' : ℝ := min 1 (b_star + δ / 2)
      have hb_star_lt_b' : b_star < b' := lt_min hlt (by linarith)
      have hb'_le_one : b' ≤ 1 := min_le_left _ _
      let φ_loc : ℝ → ℂ := fun s ↦ L.e.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      have hIcc_sub_V : Icc b_star b' ⊆ L.V := by
        intro s hs
        apply hball_sub
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have : b' ≤ b_star + δ / 2 := min_le_right _ _
        linarith [hs.2]
      have hφ_loc_cont : ContinuousOn φ_loc (Icc b_star b') := fun s hs ↦
        (L.hV_smooth s ⟨hIcc_sub_V hs, (r.2.1.trans hb_star_ge).trans hs.1,
          hs.2.trans hb'_le_one⟩).continuousAt.continuousWithinAt
      have hb'_E : b' ∈ E := by
        refine ⟨⟨hb_star_ge.trans hb_star_lt_b'.le, hb'_le_one⟩,
          fun s ↦ if s ≤ b_star then φ_star s else φ_loc s,
          glue_continuousOn_Icc_radial hb_star_ge hb_star_lt_b'.le hφ_star_cont hφ_loc_cont
            L.he_symm_w.symm, ?_, ?_⟩
        · simp [hb_star_ge, hφ_star_r]
        · intro s hs
          dsimp only
          split_ifs with hsb
          · exact hφ_star_eq s ⟨hs.1, hsb⟩
          · have hsV : s ∈ L.V := hIcc_sub_V ⟨le_of_not_ge hsb, hs.2⟩
            dsimp only [φ_loc]
            rw [← L.he_coe, L.e.right_inv (L.hV_maps s hsV)]
      exact not_lt_of_ge (le_csSup hE_bdd hb'_E) hb_star_lt_b'
    rw [hb_star_eq_one] at hb_star_P
    obtain ⟨φ_up, hφ_up_cont, hφ_up_r, hφ_up_eq⟩ := hb_star_P
    have hB_one : blaschkeProd u A (φ_up 1) = Complex.exp ((t : ℂ) * Complex.I) := by
      have h1 := hφ_up_eq 1 ⟨r.2.2, le_rfl⟩
      simpa using h1
    obtain ⟨k, _, hk_eq⟩ := (bijOn_boundaryBranch u hA hne t).surjOn hB_one
    refine ⟨k, mem_univ _, ?_⟩
    dsimp only
    let ψ_k : ℝ → ℂ := fun s ↦ radialInverseBranch u hA hne k ht (Set.projIcc 0 1 zero_le_one s)
    have hψ_k_cont : ContinuousOn ψ_k (Icc (r : ℝ) 1) :=
      (((radialInverseBranch_continuous u hA hne k ht).comp continuous_projIcc).continuousOn).mono
        (Icc_subset_Icc_left r.2.1)
    have hψ_k_eq : ∀ s ∈ Icc (r : ℝ) 1,
        blaschkeProd u A (ψ_k s) = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      intro s hs
      dsimp only [ψ_k]
      rw [Set.projIcc_of_mem zero_le_one ⟨r.2.1.trans hs.1, hs.2⟩]
      exact radialInverseBranch_spec u hA hne k ht ⟨s, r.2.1.trans hs.1, hs.2⟩
    have hφ_up_ball : MapsTo φ_up (Icc (r : ℝ) 1) (closedBall (0 : ℂ) 1) :=
      mapsTo_closedBall_of_continuousOn_Icc hA hne r.2.1 zero_lt_one le_rfl hφ_up_cont hφ_up_eq
    have heq_one : φ_up 1 = ψ_k 1 := by
      dsimp only [ψ_k]
      rw [Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩, radialInverseBranch_one]
      exact hk_eq.symm
    have h_agree := eqOn_of_continuousOn_blaschkeProd_eq_radial hA ht
      (isConnected_Icc r.2.2) (Icc_subset_Icc_left r.2.1) (right_mem_Icc.mpr r.2.2)
      hφ_up_cont hψ_k_cont hφ_up_ball heq_one hφ_up_eq hψ_k_eq
    have hr_eq := h_agree ⟨le_rfl, r.2.2⟩
    dsimp only [ψ_k] at hr_eq
    rw [Set.projIcc_of_mem zero_le_one r.2, hφ_up_r] at hr_eq
    exact hr_eq.symm

/-- At $r = 0$, the terminal points $\varphi_k(0, t)$ ($k = 0, \dots, n - 1$) exhaust the zero set
of $\mathrm{B}$. -/
theorem range_radialInverseBranch_zero (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t : ℝ}
    (ht : t ∉ criticalParams u A) :
    Set.range (fun k : Fin A.card ↦ radialInverseBranch u hA hne k ht ⟨0, le_rfl, zero_le_one⟩) =
      {a : ℂ | a ∈ A} := by
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, rfl⟩
    exact radialInverseBranch_zero_mem u hA hne k ht
  · intro hzA
    have hz_ball : z ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall (mem_ball_zero_iff.mpr (hA z hzA))
    have hBz : blaschkeProd u A z = ((0 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      rw [Complex.ofReal_zero, zero_mul, blaschkeProd_def]
      apply mul_eq_zero_of_right
      apply Multiset.prod_eq_zero
      rw [Multiset.mem_map]
      exact ⟨z, hzA, blaschkeFn_self z⟩
    obtain ⟨L⟩ := exists_localRadialLift hA ht ⟨le_rfl, zero_le_one⟩ hz_ball hBz
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp L.hV_open 0 L.hr₁_mem
    let r₁ : ℝ := min (1 / 2) (δ / 2)
    have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (half_pos hδ_pos)
    have hr₁_le : r₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let φ_loc : ℝ → ℂ := fun r ↦ L.e.symm ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hIcc_sub_V : Icc (0 : ℝ) r₁ ⊆ L.V := by
      intro r hr
      apply hball_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      have : r₁ ≤ δ / 2 := min_le_right _ _
      linarith [hr.2]
    have hφ_loc_cont : ContinuousOn φ_loc (Icc (0 : ℝ) r₁) := fun r hr ↦
      (L.hV_smooth r ⟨hIcc_sub_V hr, hr.1, hr.2.trans hr₁_le⟩).continuousAt.continuousWithinAt
    have hφ_loc_eq : ∀ r ∈ Icc (0 : ℝ) r₁,
        blaschkeProd u A (φ_loc r) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      intro r hr
      dsimp only [φ_loc]
      rw [← L.he_coe, L.e.right_inv (L.hV_maps r (hIcc_sub_V hr))]
    have hz₁_ball : φ_loc r₁ ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_of_blaschkeProd_eq_circlePoint hA hne hr₁_pos hr₁_le
        (hφ_loc_eq r₁ ⟨hr₁_pos.le, le_rfl⟩)
    obtain ⟨k, _, hk_eq⟩ :=
      (bijOn_radialInverseBranch_of_pos u hA hne ht (r := ⟨r₁, hr₁_pos.le, hr₁_le⟩)
        hr₁_pos).surjOn ⟨hz₁_ball, hφ_loc_eq r₁ ⟨hr₁_pos.le, le_rfl⟩⟩
    refine ⟨k, ?_⟩
    let ψ_k : ℝ → ℂ := fun s ↦ radialInverseBranch u hA hne k ht (Set.projIcc 0 1 zero_le_one s)
    have hψ_k_cont : ContinuousOn ψ_k (Icc (0 : ℝ) r₁) :=
      (((radialInverseBranch_continuous u hA hne k ht).comp continuous_projIcc).continuousOn).mono
        (Icc_subset_Icc_right hr₁_le)
    have hψ_k_eq : ∀ s ∈ Icc (0 : ℝ) r₁,
        blaschkeProd u A (ψ_k s) = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      intro s hs
      dsimp only [ψ_k]
      rw [Set.projIcc_of_mem zero_le_one ⟨hs.1, hs.2.trans hr₁_le⟩]
      exact radialInverseBranch_spec u hA hne k ht ⟨s, hs.1, hs.2.trans hr₁_le⟩
    have hψ_k_ball : MapsTo ψ_k (Icc (0 : ℝ) r₁) (closedBall (0 : ℂ) 1) :=
      mapsTo_closedBall_of_continuousOn_Icc hA hne le_rfl hr₁_pos hr₁_le hψ_k_cont hψ_k_eq
    have heq_r₁ : ψ_k r₁ = φ_loc r₁ := by
      dsimp only [ψ_k]
      rw [Set.projIcc_of_mem zero_le_one ⟨hr₁_pos.le, hr₁_le⟩]
      exact hk_eq
    have h_agree := eqOn_of_continuousOn_blaschkeProd_eq_radial hA ht
      (isConnected_Icc hr₁_pos.le) (Icc_subset_Icc_right hr₁_le) (right_mem_Icc.mpr hr₁_pos.le)
      hψ_k_cont hφ_loc_cont hψ_k_ball heq_r₁ hψ_k_eq hφ_loc_eq
    have h0_eq := h_agree ⟨le_rfl, hr₁_pos.le⟩
    dsimp only [ψ_k, φ_loc] at h0_eq
    rw [Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩, L.he_symm_w] at h0_eq
    exact h0_eq

/-- For every non-critical angle $t \notin T_0$, the union of the $n$ radial branch curves
$\{\varphi_k(r, t) : r \in [0, 1]\}$ ($k = 0, \dots, n - 1$) equals the exact closed-disc preimage
$\{z \in \overline{\mathbb{D}} \mid \mathrm{B}(z) \in S_t\}$. -/
theorem iUnion_range_radialInverseBranch_eq_preimage_radialSegment (u : Circle)
    {A : Multiset ℂ} (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {t : ℝ}
    (ht : t ∉ criticalParams u A) :
    (⋃ k : Fin A.card, Set.range (radialInverseBranch u hA hne k ht)) =
      {z ∈ closedBall (0 : ℂ) 1 | blaschkeProd u A z ∈ radialSegment t} := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, r, rfl⟩
    refine ⟨radialInverseBranch_mem_closedBall u hA hne k ht r, ?_⟩
    rw [radialInverseBranch_spec u hA hne k ht r]
    exact radialPoint_mem_radialSegment r.2.1 r.2.2 t
  · rintro ⟨hz_ball, r, hr_Icc, hBz⟩
    rcases eq_or_lt_of_le hr_Icc.1 with hr0 | hr0
    · rw [← hr0, Complex.ofReal_zero, zero_mul, blaschkeProd_eq_blaschkeProduct] at hBz
      have hzA : z ∈ A :=
        (Complex.blaschkeProduct_eq_zero_iff u hA
          (mem_ball_of_mem_closedBall_of_blaschkeProduct_eq_zero hA hz_ball hBz)).mp hBz
      have hz_range := range_radialInverseBranch_zero u hA hne ht
      have hmem : z ∈ Set.range
          (fun k : Fin A.card ↦ radialInverseBranch u hA hne k ht ⟨0, le_rfl, zero_le_one⟩) := by
        rw [hz_range]
        exact hzA
      obtain ⟨k, rfl⟩ := hmem
      exact ⟨k, ⟨0, le_rfl, zero_le_one⟩, rfl⟩
    · obtain ⟨k, _, hk_eq⟩ := (bijOn_radialInverseBranch_of_pos u hA hne ht (r := ⟨r, hr_Icc⟩)
        hr0).surjOn ⟨hz_ball, hBz⟩
      exact ⟨k, ⟨r, hr_Icc⟩, hk_eq⟩

/-- When $0 \notin K$, only finitely many angles in $\mathbb{I} = [-\pi, \pi)$ belong to $T_0$; in
particular, $\mathbb{I} \setminus T_0$ is nonempty. -/
theorem finite_unitIntervalI_inter_criticalParams (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0)
    (h0_not_crit : (0 : ℂ) ∉ criticalValues u A) :
    (unitIntervalI ∩ criticalParams u A).Finite ∧
      (unitIntervalI \ criticalParams u A).Nonempty := by
  let ang : ℂ → ℝ := fun w ↦ (exists_mem_unitIntervalI_exp_eq (Complex.arg w)).choose
  have hang_mem : ∀ w : ℂ, ang w ∈ unitIntervalI := fun w ↦
    (exists_mem_unitIntervalI_exp_eq (Complex.arg w)).choose_spec.1
  have hang_exp : ∀ w : ℂ,
      Complex.exp ((ang w : ℂ) * Complex.I) = Complex.exp ((Complex.arg w : ℂ) * Complex.I) :=
    fun w ↦ (exists_mem_unitIntervalI_exp_eq (Complex.arg w)).choose_spec.2.1
  have hsub : unitIntervalI ∩ criticalParams u A ⊆ ang '' criticalValues u A := by
    rintro t ⟨ht_I, w, ⟨r, hr_Icc, rfl⟩, hw_crit⟩
    have hw_ne : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      exact h0_not_crit (h0 ▸ hw_crit)
    have hr_ne : r ≠ 0 := by
      rintro rfl
      simp at hw_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_Icc.1 (Ne.symm hr_ne)
    refine ⟨(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I), hw_crit, ?_⟩
    have hexp_eq :
        Complex.exp ((ang ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) := by
      rw [hang_exp]
      have hpolar := Complex.norm_mul_exp_arg_mul_I ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      have hnorm : ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm] at hpolar
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') hpolar
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hm_real :
        ang ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = t + m * (2 * Real.pi) := by
      have hm' : ((ang ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) : ℂ)) * Complex.I =
          ((t : ℂ) + (m : ℂ) * (2 * Real.pi)) * Complex.I := by
        calc ((ang ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) : ℂ)) * Complex.I
            = (t : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = ((t : ℂ) + (m : ℂ) * (2 * Real.pi)) * Complex.I := by ring
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hm'
    have h1 := (hang_mem ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).1
    have h2 := (hang_mem ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).2
    have hlt1 : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht_I.1]
    have hgt1 : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith [ht_I.2]
    have hm_lt : m < 1 := by exact_mod_cast (mul_lt_mul_iff_of_pos_right Real.two_pi_pos).mp hlt1
    have hm_gt : -1 < m := by exact_mod_cast (mul_lt_mul_iff_of_pos_right Real.two_pi_pos).mp hgt1
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm_real
    exact hm_real
  have hfin : (unitIntervalI ∩ criticalParams u A).Finite :=
    ((finite_criticalValues u hA hne).image ang).subset hsub
  refine ⟨hfin, ?_⟩
  have hinf : unitIntervalI.Infinite := Set.Ico_infinite (neg_lt_self Real.pi_pos)
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
  have hsub_inter : unitIntervalI ⊆ unitIntervalI ∩ criticalParams u A :=
    Set.subset_inter Subset.rfl hempty
  exact hinf (hfin.subset hsub_inter)

/-- **Theorem 1 (Dózsa–Schipp, Section 1, Eq. (7))**: for any non-critical angle $t \notin T_0$,
the $n = |A|$ continuous radial inverse branches $\varphi_k(\cdot, t) : [0, 1] \to \mathbb{C}$
($k = 0, \dots, n - 1$) satisfy $\mathrm{B}(\varphi_k(r, t)) = r e^{it}$ and
$\varphi_k(1, t) = e^{i\tau_k(t)}$, are pairwise disjoint for $r > 0$, exhaust every fiber
$\{z \in \overline{\mathbb{D}} \mid \mathrm{B}(z) = r e^{it}\}$ ($0 < r \le 1$) and the zero set
$A$ ($r = 0$), and as $t$ varies over $\mathbb{I} \setminus T_0$ cover the zero set $A$ together
with $\overline{\mathbb{D}} \setminus \mathrm{B}^{-1}(\bigcup_{s \in T_0} S_s)$ (and the entire
closed unit disc $\overline{\mathbb{D}}$ whenever $T_0 = \emptyset$). -/
theorem theorem_one_radial_branch_family (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    (∀ {t : ℝ}, t ∉ criticalParams u A → ∀ (k : Fin A.card),
      ∃! φ : Icc (0 : ℝ) 1 → ℂ, Continuous φ ∧
        φ ⟨1, zero_le_one, le_rfl⟩ = boundaryBranch u hA hne k t ∧
        ∀ r : Icc (0 : ℝ) 1,
          blaschkeProd u A (φ r) = ((r : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∧
    (∀ {t : ℝ} (ht : t ∉ criticalParams u A) {k₁ k₂ : Fin A.card}, k₁ ≠ k₂ →
      Disjoint
        ((radialInverseBranch u hA hne k₁ ht) '' {r : Icc (0 : ℝ) 1 | 0 < (r : ℝ)})
        ((radialInverseBranch u hA hne k₂ ht) '' {r : Icc (0 : ℝ) 1 | 0 < (r : ℝ)})) ∧
    ((⋃ (t : ℝ) (ht : t ∈ unitIntervalI \ criticalParams u A) (k : Fin A.card),
        Set.range (radialInverseBranch u hA hne k ht.2)) =
      {a : ℂ | a ∈ A ∧ (0 : ℂ) ∉ criticalValues u A} ∪
        (closedBall (0 : ℂ) 1 \
          (blaschkeProd u A ⁻¹' ⋃ s ∈ criticalParams u A, radialSegment s))) ∧
    (criticalParams u A = ∅ →
      (⋃ (t : ℝ) (ht : t ∈ unitIntervalI \ criticalParams u A) (k : Fin A.card),
        Set.range (radialInverseBranch u hA hne k ht.2)) = closedBall (0 : ℂ) 1) := by
  have hunion_eq :
      (⋃ (t : ℝ) (ht : t ∈ unitIntervalI \ criticalParams u A) (k : Fin A.card),
        Set.range (radialInverseBranch u hA hne k ht.2)) =
      {a : ℂ | a ∈ A ∧ (0 : ℂ) ∉ criticalValues u A} ∪
        (closedBall (0 : ℂ) 1 \
          (blaschkeProd u A ⁻¹' ⋃ s ∈ criticalParams u A, radialSegment s)) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht_I, ht_not⟩, k, r, rfl⟩
      have h0_not : (0 : ℂ) ∉ criticalValues u A := fun h0 ↦
        ht_not ⟨0, zero_mem_radialSegment t, h0⟩
      rcases eq_or_lt_of_le r.2.1 with hr0 | hr0
      · left
        have hr_eq : r = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hr0.symm
        rw [hr_eq]
        exact ⟨radialInverseBranch_zero_mem u hA hne k ht_not, h0_not⟩
      · right
        refine ⟨radialInverseBranch_mem_closedBall u hA hne k ht_not r, ?_⟩
        rintro ⟨s, hs_crit, hBs⟩
        rw [radialInverseBranch_spec u hA hne k ht_not r] at hBs
        rcases hBs with ⟨ρ, hρ_Icc, hρ_eq⟩
        have hnorm_eq : ‖((r : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ =
            ‖(ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)‖ := congr_arg norm hρ_eq
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1, Complex.norm_exp_ofReal_mul_I,
          mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_Icc.1,
          Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm_eq
        subst hnorm_eq
        have hexp_eq : Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((s : ℂ) * Complex.I) :=
          mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne') hρ_eq
        have hseg_eq : radialSegment t = radialSegment s := by
          ext w
          simp only [mem_radialSegment_iff, hexp_eq]
        apply ht_not
        rw [mem_criticalParams_iff, hseg_eq]
        exact hs_crit
    · rintro (⟨hzA, h0_not⟩ | ⟨hz_ball, hz_not_crit_ray⟩)
      · obtain ⟨t, ht_I, ht_not⟩ :=
          (finite_unitIntervalI_inter_criticalParams u hA hne h0_not).2
        have hz_range := range_radialInverseBranch_zero u hA hne ht_not
        have hmem : z ∈ Set.range
            (fun k : Fin A.card ↦
              radialInverseBranch u hA hne k ht_not ⟨0, le_rfl, zero_le_one⟩) := by
          rw [hz_range]
          exact hzA
        obtain ⟨k, rfl⟩ := hmem
        exact ⟨t, ⟨ht_I, ht_not⟩, k, ⟨0, le_rfl, zero_le_one⟩, rfl⟩
      · by_cases hBz0 : blaschkeProd u A z = 0
        · have h0_not : (0 : ℂ) ∉ criticalValues u A := by
            intro h0
            apply hz_not_crit_ray
            rw [hBz0]
            exact ⟨(0 : ℝ), ⟨(0 : ℂ), zero_mem_radialSegment 0, h0⟩, zero_mem_radialSegment 0⟩
          have hzA : z ∈ A := by
            rw [blaschkeProd_eq_blaschkeProduct] at hBz0
            exact (Complex.blaschkeProduct_eq_zero_iff u hA
              (mem_ball_of_mem_closedBall_of_blaschkeProduct_eq_zero hA hz_ball hBz0)).mp hBz0
          obtain ⟨t, ht_I, ht_not⟩ :=
            (finite_unitIntervalI_inter_criticalParams u hA hne h0_not).2
          have hz_range := range_radialInverseBranch_zero u hA hne ht_not
          have hmem : z ∈ Set.range
              (fun k : Fin A.card ↦
                radialInverseBranch u hA hne k ht_not ⟨0, le_rfl, zero_le_one⟩) := by
            rw [hz_range]
            exact hzA
          obtain ⟨k, rfl⟩ := hmem
          exact ⟨t, ⟨ht_I, ht_not⟩, k, ⟨0, le_rfl, zero_le_one⟩, rfl⟩
        · set r : ℝ := ‖blaschkeProd u A z‖
          have hr0 : 0 < r := norm_pos_iff.mpr hBz0
          have hr1 : r ≤ 1 := by
            dsimp only [r]
            rw [blaschkeProd_eq_blaschkeProduct]
            exact norm_blaschkeProduct_le_one_of_mem_closedBall u hA hz_ball
          obtain ⟨t, ht_I, ht_exp, _⟩ :=
            exists_mem_unitIntervalI_exp_eq (Complex.arg (blaschkeProd u A z))
          have hBz_polar :
              blaschkeProd u A z = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
            have hp := Complex.norm_mul_exp_arg_mul_I (blaschkeProd u A z)
            rw [← ht_exp] at hp
            exact hp.symm
          have ht_not : t ∉ criticalParams u A := by
            intro ht_crit
            apply hz_not_crit_ray
            refine ⟨t, ht_crit, ?_⟩
            rw [hBz_polar]
            exact radialPoint_mem_radialSegment hr0.le hr1 t
          obtain ⟨k, _, hk_eq⟩ := (bijOn_radialInverseBranch_of_pos u hA hne ht_not
            (r := ⟨r, hr0.le, hr1⟩) hr0).surjOn ⟨hz_ball, hBz_polar⟩
          exact ⟨t, ⟨ht_I, ht_not⟩, k, ⟨r, hr0.le, hr1⟩, hk_eq⟩
  refine ⟨fun ht k ↦ existsUnique_radialInverseBranch u hA hne k ht,
    fun {t} ht {k₁ k₂} hk ↦ radialInverseBranch_disjoint_of_pos u hA hne ht hk,
    hunion_eq,
    fun hEmpty ↦ ?_⟩
  rw [hunion_eq, hEmpty]
  have h0_not : (0 : ℂ) ∉ criticalValues u A := by
    intro h0
    have hmem : (0 : ℝ) ∈ criticalParams u A := ⟨0, zero_mem_radialSegment 0, h0⟩
    rw [hEmpty] at hmem
    exact hmem
  simp only [h0_not, not_false_eq_true, and_true, Set.mem_empty_iff_false, Set.iUnion_of_empty,
    Set.iUnion_empty, Set.preimage_empty, Set.sdiff_empty, Set.union_eq_right]
  intro a ha
  exact ball_subset_closedBall (mem_ball_zero_iff.mpr (hA a ha))

end RadialBranchesTheoremOne

/-! ### Concrete intended-domain witness for Theorem 1 (`sampleBlaschkeZeros`) -/

section IntendedDomainWitness

/-- On `sampleBlaschkeZeros = {1/2, -1/2}`, the angle $t = 0$ is non-critical ($0 \notin T_0$),
since $K = \{-1/4\}$ lies on the negative real axis $S_{-\pi}$. -/
theorem zero_not_mem_criticalParams_sampleBlaschkeZeros :
    (0 : ℝ) ∉ criticalParams 1 sampleBlaschkeZeros := by
  rintro ⟨w, ⟨r, hr_Icc, rfl⟩, hw_crit⟩
  rw [criticalValues_one_sampleBlaschkeZeros, Set.mem_singleton_iff] at hw_crit
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hw_crit
  have hre := congr_arg Complex.re hw_crit
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.div_ofNat, Complex.one_re] at hre
  linarith [hr_Icc.1]

/-- Concrete intended-domain instantiation of Theorem 1 on `sampleBlaschkeZeros = {1/2, -1/2}`
at non-critical angle $t = 0$, exhibiting the two unique continuous radial inverse branches
$\varphi_0(\cdot, 0), \varphi_1(\cdot, 0) : [0, 1] \to \mathbb{C}$, their pairwise disjointness on
$(0, 1]$, and their termination at the two zeros $\{1/2, -1/2\}$ at $r = 0$. -/
theorem theorem_one_sampleBlaschkeZeros_witness :
    let hA := isUnitDiscBlaschkeZeros_sampleBlaschkeZeros
    let hne : sampleBlaschkeZeros ≠ 0 := by simp [sampleBlaschkeZeros_def]
    let ht := zero_not_mem_criticalParams_sampleBlaschkeZeros
    (∀ k : Fin sampleBlaschkeZeros.card,
      ∃! φ : Icc (0 : ℝ) 1 → ℂ, Continuous φ ∧
        φ ⟨1, zero_le_one, le_rfl⟩ = boundaryBranch 1 hA hne k 0 ∧
        ∀ r : Icc (0 : ℝ) 1,
          blaschkeProd 1 sampleBlaschkeZeros (φ r) =
            ((r : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) ∧
    Disjoint
      ((radialInverseBranch 1 hA hne ⟨0, by simp [card_sampleBlaschkeZeros]⟩ ht) ''
        {r : Icc (0 : ℝ) 1 | 0 < (r : ℝ)})
      ((radialInverseBranch 1 hA hne ⟨1, by simp [card_sampleBlaschkeZeros]⟩ ht) ''
        {r : Icc (0 : ℝ) 1 | 0 < (r : ℝ)}) ∧
    Set.range (fun k : Fin sampleBlaschkeZeros.card ↦
      radialInverseBranch 1 hA hne k ht ⟨0, le_rfl, zero_le_one⟩) =
      {a : ℂ | a ∈ sampleBlaschkeZeros} := by
  intro hA hne ht
  refine ⟨fun k ↦ ?_, ?_, range_radialInverseBranch_zero 1 hA hne ht⟩
  · simpa using existsUnique_radialInverseBranch 1 hA hne k ht
  · exact radialInverseBranch_disjoint_of_pos 1 hA hne ht (by decide)

end IntendedDomainWitness

end Papers.arxiv_2108_02042

end
