module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
   Sultana Ben Aadi, Mourad El Ouali, "Generalized Nonlocal Robin Laplacian on Arbitrary
   Domains", arXiv:2105.05169 (v1), https://arxiv.org/abs/2105.05169, DOI:
   https://doi.org/10.1007/s00013-021-01663-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05169.SubMarkovian

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative

/-!
# Semigroup Domination (`arXiv:2105.05169`, §5)

Section 5 (`main.tex:530–635`, Theorems 5.1, 5.2, 5.3, and Corollary 5.4, including both the
Case-1 counterexample to Theorem 5.2 $(\Rightarrow)$ when $\kappa$ is infinite on $\partial\Omega$
and the sharp locally-finite equivalence) from Ait Oussaid, Akhlil, Ben Aadi, and El Ouali,
*Generalized Nonlocal Robin Laplacian on Arbitrary Domains* (`arXiv:2105.05169v1`).

## Main declarations

* `isDirichletForm_dirichletLaplacianForm`, `isDirichletForm_neumannLaplacianForm`,
  `isDirichletForm_localRobinClosedForm`.
* `theorem_5_1_dirichlet_le_nonlocalRobin` (Theorem 5.1).
* `theorem_5_2_domination_neumann_of_theta_zero`, `theorem_5_2_infinite_kappa_counterexample`,
  `theorem_5_2_infinite_kappa_counterexample_nonvacuous`, `theorem_5_2_domination_neumann_iff`
  (Theorem 5.2).
* `isAdmissibleMeasure_add_two_hatTheta`, `theorem_5_3_local_le_nonlocalRobin` (Theorem 5.3).
* `localRobin_semigroup_antitone`, `corollary_5_4_local_le_nonlocalRobin_of_ge` (Corollary 5.4).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05169

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  Topology

/-! ### Section 5: Domination (`main.tex:530–635`) -/

section Section5

section ReferenceDirichletForms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_w1p0_of_mem_dirichletDomain {Ω : Opens E} {g : L2Omega Ω}
    (hg : g ∈ (dirichletLaplacianForm Ω).domain) :
    ∃ u ∈ TauCeti.w1p0Submodule volume Ω 2, W1p.value u = g := by
  rw [dirichletLaplacianForm_domain] at hg
  exact mem_h10Submodule_iff.mp hg

private lemma exists_closedW1p_of_mem_nonlocalDomain {Ω : Opens E}
    {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)}
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ) {g : L2Omega Ω}
    (hg : g ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain) :
    ∃ u ∈ closedDomainW1p Ω κ θ hsym hadm, W1p.value u = g := by
  rw [nonlocalRobinClosedForm_domain] at hg
  exact mem_closedDomain_iff.mp hg

/-- `dirichletLaplacianForm Ω` is a Dirichlet form on $L^2(\Omega)$. -/
theorem isDirichletForm_dirichletLaplacianForm (Ω : Opens E) :
    (dirichletLaplacianForm Ω).IsDirichletForm := by
  let a := dirichletLaplacianForm Ω
  rw [a.isDirichletForm_def]
  refine ⟨fun f ↦ ?_, fun f hf0 ↦ ?_⟩
  · obtain ⟨u, hu0, huf⟩ := exists_w1p0_of_mem_dirichletDomain f.2
    let u_abs := TauCeti.W1p.abs (by norm_num) u
    have hu_abs0 : u_abs ∈ TauCeti.w1p0Submodule volume Ω 2 :=
      TauCeti.W1p.abs_mem_w1p0Submodule (by norm_num) hu0
    have habs_val : |(f : L2Omega Ω)| = W1p.value u_abs := by rw [← huf, value_w1p_abs_eq]
    have habs_mem : |(f : L2Omega Ω)| ∈ a.domain := by
      change |(f : L2Omega Ω)| ∈ (dirichletLaplacianForm Ω).domain
      rw [habs_val]; exact value_mem_dirichletLaplacianForm_domain hu_abs0
    refine ⟨habs_mem, ?_⟩
    rw [show (⟨|(f : L2Omega Ω)|, habs_mem⟩ : a.domain) =
        ⟨W1p.value u_abs, value_mem_dirichletLaplacianForm_domain hu_abs0⟩ from
          Subtype.ext habs_val,
      show f = ⟨W1p.value u, value_mem_dirichletLaplacianForm_domain hu0⟩ from
        Subtype.ext huf.symm,
      dirichletLaplacianForm_apply_w1p hu_abs0 hu_abs0
        (hmem_u := value_mem_dirichletLaplacianForm_domain hu_abs0)
        (hmem_v := value_mem_dirichletLaplacianForm_domain hu_abs0),
      dirichletLaplacianForm_apply_w1p hu0 hu0
        (hmem_u := value_mem_dirichletLaplacianForm_domain hu0)
        (hmem_v := value_mem_dirichletLaplacianForm_domain hu0),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_gradient_abs_sq_eq]
  · obtain ⟨u, hu0, huf⟩ := exists_w1p0_of_mem_dirichletDomain f.2
    have hu_nn : 0 ≤ W1p.value u := by rwa [huf]
    let u_cl := TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u
    have hu_cl0 : u_cl ∈ TauCeti.w1p0Submodule volume Ω 2 :=
      TauCeti.W1p.clamp_mem_w1p0Submodule (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one hu0
    have hcap_val : Analysis.lpUnitCap (f : L2Omega Ω) = W1p.value u_cl := by
      rw [← huf, (value_w1p_clamp01_eq_lpUnitCap hu_nn).symm]
    have hcap_mem : Analysis.lpUnitCap (f : L2Omega Ω) ∈ a.domain := by
      change Analysis.lpUnitCap (f : L2Omega Ω) ∈ (dirichletLaplacianForm Ω).domain
      rw [hcap_val]; exact value_mem_dirichletLaplacianForm_domain hu_cl0
    refine ⟨hcap_mem, ?_⟩
    rw [show (⟨Analysis.lpUnitCap (f : L2Omega Ω), hcap_mem⟩ : a.domain) =
        ⟨W1p.value u_cl, value_mem_dirichletLaplacianForm_domain hu_cl0⟩ from
          Subtype.ext hcap_val,
      show f = ⟨W1p.value u, value_mem_dirichletLaplacianForm_domain hu0⟩ from
        Subtype.ext huf.symm,
      dirichletLaplacianForm_apply_w1p hu_cl0 hu_cl0
        (hmem_u := value_mem_dirichletLaplacianForm_domain hu_cl0)
        (hmem_v := value_mem_dirichletLaplacianForm_domain hu_cl0),
      dirichletLaplacianForm_apply_w1p hu0 hu0
        (hmem_u := value_mem_dirichletLaplacianForm_domain hu0)
        (hmem_v := value_mem_dirichletLaplacianForm_domain hu0),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact norm_gradient_clamp_sq_le (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u

theorem isSubMarkovian_dirichletLaplacianForm (Ω : Opens E) :
    (dirichletLaplacianForm Ω).IsSubMarkovian :=
  (dirichletLaplacianForm Ω).isSubMarkovian_iff_isDirichletForm.mpr
    (isDirichletForm_dirichletLaplacianForm Ω)

theorem isPositiveSemigroup_dirichletLaplacianForm (Ω : Opens E) :
    (dirichletLaplacianForm Ω).IsPositiveSemigroup :=
  ((dirichletLaplacianForm Ω).isSubMarkovian_def.mp (isSubMarkovian_dirichletLaplacianForm Ω)).1

theorem isDirichletForm_neumannLaplacianForm (Ω : Opens E) :
    (neumannLaplacianForm Ω).IsDirichletForm := by
  rw [neumannLaplacianForm_eq]
  exact proposition_4_1_isDirichletForm Ω 0 0 (isSymmetricJumpMeasure_zero Ω)
    (isAdmissiblePair_zero Ω)

theorem isSubMarkovian_neumannLaplacianForm (Ω : Opens E) :
    (neumannLaplacianForm Ω).IsSubMarkovian := by
  rw [neumannLaplacianForm_eq]
  exact proposition_4_1_isSubMarkovian Ω 0 0 (isSymmetricJumpMeasure_zero Ω)
    (isAdmissiblePair_zero Ω)

theorem isPositiveSemigroup_neumannLaplacianForm (Ω : Opens E) :
    (neumannLaplacianForm Ω).IsPositiveSemigroup := by
  rw [neumannLaplacianForm_eq]
  exact proposition_4_1_isPositiveSemigroup Ω 0 0 (isSymmetricJumpMeasure_zero Ω)
    (isAdmissiblePair_zero Ω)

theorem isDirichletForm_localRobinClosedForm (Ω : Opens E) (κ : Measure (Boundary Ω))
    (hadm : IsAdmissibleMeasure κ) : (localRobinClosedForm Ω κ hadm).IsDirichletForm := by
  rw [localRobinClosedForm_eq]
  exact proposition_4_1_isDirichletForm Ω κ 0 (isSymmetricJumpMeasure_zero Ω)
    (isAdmissiblePair_zero_right hadm)

theorem isSubMarkovian_localRobinClosedForm (Ω : Opens E) (κ : Measure (Boundary Ω))
    (hadm : IsAdmissibleMeasure κ) : (localRobinClosedForm Ω κ hadm).IsSubMarkovian := by
  rw [localRobinClosedForm_eq]
  exact proposition_4_1_isSubMarkovian Ω κ 0 (isSymmetricJumpMeasure_zero Ω)
    (isAdmissiblePair_zero_right hadm)

theorem isPositiveSemigroup_localRobinClosedForm (Ω : Opens E) (κ : Measure (Boundary Ω))
    (hadm : IsAdmissibleMeasure κ) : (localRobinClosedForm Ω κ hadm).IsPositiveSemigroup := by
  rw [localRobinClosedForm_eq]
  exact proposition_4_1_isPositiveSemigroup Ω κ 0 (isSymmetricJumpMeasure_zero Ω)
    (isAdmissiblePair_zero_right hadm)

/-- Nonnegativity of `rqcBoundaryTrace` for `0 ≤ W1p.value u`. -/
private lemma rqc_nonneg_rqe_of_value_nonneg {Ω : Opens E} (u : Analysis.h1Tilde Ω)
    (hu0 : 0 ≤ W1p.value (u : W1p volume Ω 2)) :
    Analysis.RelQuasiEverywhere Ω (fun x ↦ 0 ≤ Analysis.rqcRep Ω u x) := by
  have h0_val : ⇑(W1p.value (0 : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)] fun _ ↦ (0 : ℝ) :=
    by rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
  have hle : W1p.value (0 : W1p volume Ω 2) ≤ᵐ[volume.restrict (Ω : Set E)]
      W1p.value (u : W1p volume Ω 2) := by
    filter_upwards [h0_val, (Lp.coeFn_nonneg (W1p.value (u : W1p volume Ω 2))).mpr hu0]
      with x hz hx
    rw [Pi.zero_apply] at hx; rw [hz]; exact hx
  exact Analysis.rqc_le_rqe_of_ae_le (Analysis.h1Tilde Ω).zero_mem u.2
    (Analysis.IsRelQuasiContinuous.const Ω 0) (Analysis.isRelQuasiContinuous_rqcRep Ω u)
    h0_val (Analysis.rqcRep_ae_eq Ω u).symm hle

/-- Comparison of `rqcRep` r.q.e. from `W1p.value u ≤ W1p.value v`. -/
private lemma rqc_le_rqe_of_value_le {Ω : Opens E} (u v : Analysis.h1Tilde Ω)
    (huv : W1p.value (u : W1p volume Ω 2) ≤ W1p.value (v : W1p volume Ω 2)) :
    Analysis.RelQuasiEverywhere Ω (fun x ↦ Analysis.rqcRep Ω u x ≤ Analysis.rqcRep Ω v x) :=
  Analysis.rqc_le_rqe_of_ae_le u.2 v.2
    (Analysis.isRelQuasiContinuous_rqcRep Ω u) (Analysis.isRelQuasiContinuous_rqcRep Ω v)
    (Analysis.rqcRep_ae_eq Ω u).symm (Analysis.rqcRep_ae_eq Ω v).symm
    ((Lp.coeFn_le _ _).mpr huv)

private lemma rqcBoundaryTrace_nonneg_ae {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u : Analysis.h1Tilde Ω)
    (hu0 : 0 ≤ W1p.value (u : W1p volume Ω 2)) :
    (∀ᵐ z ∂κ, 0 ≤ rqcBoundaryTrace Ω u z) ∧
      (∀ᵐ z ∂hatTheta θ, 0 ≤ rqcBoundaryTrace Ω u z) ∧
      (∀ᵐ q ∂θ, 0 ≤ rqcBoundaryTrace Ω u q.1.1 ∧ 0 ≤ rqcBoundaryTrace Ω u q.1.2) := by
  have hmeas : MeasurableSet {z : Boundary Ω | ¬ (0 ≤ Analysis.rqcRep Ω u z.1)} := by
    simp_rw [← rqcBoundaryTrace_apply]
    exact (measurableSet_le measurable_const (measurable_rqcBoundaryTrace Ω u)).compl
  obtain ⟨hk, hhat, hth⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm hmeas
    (rqc_nonneg_rqe_of_value_nonneg u hu0)
  exact ⟨hk.mono fun _ h ↦ by simp only [rqcBoundaryTrace_apply]; exact h,
    hhat.mono fun _ h ↦ by simp only [rqcBoundaryTrace_apply]; exact h,
    hth.mono fun _ h ↦ by simp only [rqcBoundaryTrace_apply]; exact h⟩

private lemma rqcBoundaryTrace_le_ae {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u v : Analysis.h1Tilde Ω)
    (huv : W1p.value (u : W1p volume Ω 2) ≤ W1p.value (v : W1p volume Ω 2)) :
    ∀ᵐ z ∂κ, rqcBoundaryTrace Ω u z ≤ rqcBoundaryTrace Ω v z := by
  have hmeas : MeasurableSet {z : Boundary Ω |
      ¬ (Analysis.rqcRep Ω u z.1 ≤ Analysis.rqcRep Ω v z.1)} := by
    simp_rw [← rqcBoundaryTrace_apply]
    exact (measurableSet_le (measurable_rqcBoundaryTrace Ω u)
      (measurable_rqcBoundaryTrace Ω v)).compl
  exact (ae_boundary_of_relQuasiEverywhere hsym hadm hmeas
    (rqc_le_rqe_of_value_le u v huv)).1.mono fun _ h ↦ by
      simp only [rqcBoundaryTrace_apply]; exact h

/-! #### Theorem 5.1 (`main.tex:534–557`): Dirichlet Domination -/

private lemma h10_rqcBoundaryTrace_zero_ae {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)}
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    {u : W1p volume Ω 2} (hu : u ∈ TauCeti.w1p0Submodule volume Ω 2) :
    let ht_u := Analysis.w1p0Submodule_le_h1Tilde Ω hu
    (rqcBoundaryTrace Ω ⟨u, ht_u⟩ =ᵐ[κ] 0) ∧
      (rqcJump Ω ⟨u, ht_u⟩ =ᵐ[θ] 0) ∧
      u ∈ closedDomainW1p Ω κ θ hsym hadm := by
  intro ht_u
  obtain ⟨hu', hrqe0⟩ := (mem_h10_iff_rqc_zero_on_boundary hΩ u).mp hu
  have hsub_eq : (⟨u, hu'⟩ : Analysis.h1Tilde Ω) = ⟨u, ht_u⟩ := Subtype.ext rfl
  rw [holdsRelQuasiEverywhere_iff, hsub_eq] at hrqe0
  have hrqe : Analysis.RelQuasiEverywhere Ω
      (fun x ↦ x ∈ frontier (Ω : Set E) → Analysis.rqcRep Ω ⟨u, ht_u⟩ x = 0) := by
    rw [Analysis.relQuasiEverywhere_def]; exact hrqe0
  have hmeas : MeasurableSet {z : Boundary Ω |
      ¬ (z.1 ∈ frontier (Ω : Set E) → Analysis.rqcRep Ω ⟨u, ht_u⟩ z.1 = 0)} := by
    have heq : {z : Boundary Ω |
        ¬ (z.1 ∈ frontier (Ω : Set E) → Analysis.rqcRep Ω ⟨u, ht_u⟩ z.1 = 0)} =
        {z : Boundary Ω | rqcBoundaryTrace Ω ⟨u, ht_u⟩ z ≠ 0} := by
      ext z; simp
    rw [heq]
    exact (measurableSet_eq_fun (measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩) measurable_const).compl
  obtain ⟨hk, _, hth⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm hmeas hrqe
  have hk0 : rqcBoundaryTrace Ω ⟨u, ht_u⟩ =ᵐ[κ] 0 :=
    hk.mono fun z hz ↦ by rw [rqcBoundaryTrace_apply, hz z.2, Pi.zero_apply]
  have ht0 : rqcJump Ω ⟨u, ht_u⟩ =ᵐ[θ] 0 :=
    hth.mono fun q ⟨h1, h2⟩ ↦ by
      rw [rqcJump_apply, rqcBoundaryTrace_apply, rqcBoundaryTrace_apply, h1 q.1.1.2, h2 q.1.2.2,
        sub_self, Pi.zero_apply]
  exact ⟨hk0, ht0, mem_closedDomainW1p_iff.mpr
    ⟨ht_u, MemLp.zero.ae_eq hk0.symm, MemLp.zero.ae_eq ht0.symm⟩⟩

/-- Theorem 5.1 (`main.tex:534–536`): on a bounded open set $\Omega$, for any symmetric Borel
jump measure $\theta$ and admissible pair $(\kappa, \theta)$, the Dirichlet heat semigroup is
dominated by the generalized nonlocal Robin semigroup:
$0 \le e^{t\Delta_D} f \le e^{t\Delta_{\kappa,\theta}} f$ for all $t \ge 0$ and $0 \le f \in
L^2(\Omega)$. -/
theorem theorem_5_1_dirichlet_le_nonlocalRobin {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)}
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    (t : ℝ≥0) {f : L2Omega Ω} (hf : 0 ≤ f) :
    (dirichletLaplacianForm Ω).semigroup t f ≤ nonlocalRobinSemigroup Ω κ θ hsym hadm t f := by
  rw [nonlocalRobinSemigroup_eq]
  let a := dirichletLaplacianForm Ω
  let b := nonlocalRobinClosedForm Ω κ θ hsym hadm
  have ha := isPositiveSemigroup_dirichletLaplacianForm Ω
  have hb := proposition_4_1_isPositiveSemigroup Ω κ θ hsym hadm
  refine ((a.semigroup_le_semigroup_iff ha hb).mpr
    ⟨(Analysis.isFormIdeal_def a b).mpr ⟨?_, ?_⟩, ?_⟩) t f hf
  · intro g
    obtain ⟨u, hu0, hug⟩ := exists_w1p0_of_mem_dirichletDomain g.2
    have hu_abs0 := TauCeti.W1p.abs_mem_w1p0Submodule (by norm_num) hu0
    have habs_val : |(g : L2Omega Ω)| = W1p.value (TauCeti.W1p.abs (by norm_num) u) := by
      rw [← hug, value_w1p_abs_eq]
    rw [habs_val]
    exact value_mem_nonlocalRobinClosedForm_domain
      (h10_rqcBoundaryTrace_zero_ae hΩ hsym hadm hu_abs0).2.2
  · intro g₁ g₂ hg₁0 hg₁₂ hg₂_a hg₁_b
    obtain ⟨v, hv0, hvg₂⟩ := exists_w1p0_of_mem_dirichletDomain hg₂_a
    obtain ⟨u, hu_dom, hug₁⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym hadm hg₁_b
    obtain ⟨ht_u, _, _⟩ := mem_closedDomainW1p_iff.mp hu_dom
    let ht_v := Analysis.w1p0Submodule_le_h1Tilde Ω hv0
    have hrqe_0u := rqc_nonneg_rqe_of_value_nonneg ⟨u, ht_u⟩ (by rwa [hug₁])
    have hrqe_uv := rqc_le_rqe_of_value_le ⟨u, ht_u⟩ ⟨v, ht_v⟩
      (by rwa [hug₁, hvg₂])
    obtain ⟨hv', hrqe_v0⟩ := (mem_h10_iff_rqc_zero_on_boundary hΩ v).mp hv0
    have hv_eq : (⟨v, hv'⟩ : Analysis.h1Tilde Ω) = ⟨v, ht_v⟩ := Subtype.ext rfl
    rw [holdsRelQuasiEverywhere_iff, hv_eq, ← Analysis.relQuasiEverywhere_def] at hrqe_v0
    have hrqe_u0 : Analysis.RelQuasiEverywhere Ω
        (fun x ↦ x ∈ frontier (Ω : Set E) → Analysis.rqcRep Ω ⟨u, ht_u⟩ x = 0) :=
      Analysis.relQuasiEverywhere_mono
        (fun x _ ⟨⟨h0, huv'⟩, hvz⟩ hxf ↦ le_antisymm (huv'.trans_eq (hvz hxf)) h0)
        (Analysis.relQuasiEverywhere_and (Analysis.relQuasiEverywhere_and hrqe_0u hrqe_uv) hrqe_v0)
    have hu0 : u ∈ TauCeti.w1p0Submodule volume Ω 2 :=
      (mem_h10_iff_rqc_zero_on_boundary hΩ u).mpr ⟨ht_u, by
        rw [holdsRelQuasiEverywhere_iff, ← Analysis.relQuasiEverywhere_def]; exact hrqe_u0⟩
    change g₁ ∈ (dirichletLaplacianForm Ω).domain
    rw [← hug₁]; exact value_mem_dirichletLaplacianForm_domain hu0
  · intro g₁ g₂ _ _ hg₁_b hg₂_b
    obtain ⟨u, hu0, hug₁⟩ := exists_w1p0_of_mem_dirichletDomain g₁.2
    obtain ⟨v, hv0, hvg₂⟩ := exists_w1p0_of_mem_dirichletDomain g₂.2
    obtain ⟨hku, htu, hu_dom⟩ := h10_rqcBoundaryTrace_zero_ae hΩ hsym hadm hu0
    obtain ⟨_, _, hv_dom⟩ := h10_rqcBoundaryTrace_zero_ae hΩ hsym hadm hv0
    let ht_u := Analysis.w1p0Submodule_le_h1Tilde Ω hu0
    let ht_v := Analysis.w1p0Submodule_le_h1Tilde Ω hv0
    have hmem_u_b : W1p.value u ∈ b.domain := by
      change W1p.value u ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain
      rwa [hug₁]
    have hmem_v_b : W1p.value v ∈ b.domain := by
      change W1p.value v ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain
      rwa [hvg₂]
    rw [show (⟨g₁, hg₁_b⟩ : b.domain) = ⟨W1p.value u, hmem_u_b⟩ from Subtype.ext hug₁.symm,
      show (⟨g₂, hg₂_b⟩ : b.domain) = ⟨W1p.value v, hmem_v_b⟩ from Subtype.ext hvg₂.symm,
      nonlocalRobinClosedForm_apply_w1p hsym hadm hu_dom hv_dom ht_u ht_v,
      show g₁ = ⟨W1p.value u, value_mem_dirichletLaplacianForm_domain hu0⟩ from
        Subtype.ext hug₁.symm,
      show g₂ = ⟨W1p.value v, value_mem_dirichletLaplacianForm_domain hv0⟩ from
        Subtype.ext hvg₂.symm,
      dirichletLaplacianForm_apply_w1p hu0 hv0
        (hmem_u := value_mem_dirichletLaplacianForm_domain hu0)
        (hmem_v := value_mem_dirichletLaplacianForm_domain hv0)]
    have hk0 : ∫ z, rqcBoundaryTrace Ω ⟨u, ht_u⟩ z * rqcBoundaryTrace Ω ⟨v, ht_v⟩ z ∂κ = 0 :=
      integral_eq_zero_of_ae (hku.mono fun z hz ↦ by dsimp only; rw [hz, Pi.zero_apply, zero_mul])
    have ht0 : ∫ q, rqcJump Ω ⟨u, ht_u⟩ q * rqcJump Ω ⟨v, ht_v⟩ q ∂θ = 0 :=
      integral_eq_zero_of_ae (htu.mono fun q hq ↦ by dsimp only; rw [hq, Pi.zero_apply, zero_mul])
    rw [hk0, ht0, add_zero, add_zero]

/-! #### Theorem 5.2 (`main.tex:562–589`): Neumann Domination and Case-1 Counterexample -/

/-- Theorem 5.2 $(\Leftarrow)$ (`main.tex:563–565, 587`): on any open set $\Omega \subseteq E$ and
for any admissible boundary measure $\kappa$, when $\theta = 0$, the local Robin semigroup is
dominated by the relative Neumann Laplacian semigroup:
$e^{t\Delta_{\kappa, 0}} f \le e^{t\Delta_N} f$ for all $t \ge 0$ and $0 \le f \in L^2(\Omega)$. -/
theorem theorem_5_2_domination_neumann_of_theta_zero {Ω : Opens E} {κ : Measure (Boundary Ω)}
    (hadm : IsAdmissibleMeasure κ) (t : ℝ≥0) {f : L2Omega Ω} (hf : 0 ≤ f) :
    nonlocalRobinSemigroup Ω κ 0 (isSymmetricJumpMeasure_zero Ω)
      (isAdmissiblePair_zero_right hadm) t f ≤ (neumannLaplacianForm Ω).semigroup t f := by
  rw [nonlocalRobinSemigroup_eq]
  have hsym0 := isSymmetricJumpMeasure_zero Ω
  have hadm0 := isAdmissiblePair_zero_right hadm
  let a := nonlocalRobinClosedForm Ω κ 0 hsym0 hadm0
  let b := neumannLaplacianForm Ω
  have ha := proposition_4_1_isPositiveSemigroup Ω κ 0 hsym0 hadm0
  have hb := isPositiveSemigroup_neumannLaplacianForm Ω
  refine ((a.semigroup_le_semigroup_iff ha hb).mpr
    ⟨(Analysis.isFormIdeal_def a b).mpr ⟨?_, ?_⟩, ?_⟩) t f hf
  · intro g
    obtain ⟨habs_a, _⟩ := (a.isPositiveSemigroup_iff_abs.mp ha) g
    obtain ⟨u, hu_dom, hug⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm0 habs_a
    rw [← hug]
    exact value_mem_neumannLaplacianForm_domain (mem_closedDomainW1p_iff.mp hu_dom).choose
  · intro g₁ g₂ hg₁0 hg₁₂ hg₂_a hg₁_b
    obtain ⟨v, hv_dom, hvg₂⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm0 hg₂_a
    obtain ⟨ht_v, hkv, _⟩ := mem_closedDomainW1p_iff.mp hv_dom
    change g₁ ∈ (neumannLaplacianForm Ω).domain at hg₁_b
    rw [neumannLaplacianForm_domain] at hg₁_b
    obtain ⟨u, ht_u, hug₁⟩ := mem_h1TildeSubmodule_iff.mp hg₁_b
    have hu_nn := (rqcBoundaryTrace_nonneg_ae hsym0 hadm0 ⟨u, ht_u⟩ (by rwa [hug₁])).1
    have huv_le := rqcBoundaryTrace_le_ae hsym0 hadm0 ⟨u, ht_u⟩ ⟨v, ht_v⟩
      (by rwa [hug₁, hvg₂])
    have hku : MemLp (rqcBoundaryTrace Ω ⟨u, ht_u⟩) 2 κ := by
      rw [memLp_two_iff_integrable_sq
        (measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).aestronglyMeasurable]
      refine hkv.integrable_sq.mono'
        ((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hu_nn, huv_le] with z hz0 hzv
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hz0 hzv 2
    have hu_dom : u ∈ closedDomainW1p Ω κ 0 hsym0 hadm0 :=
      mem_closedDomainW1p_iff.mpr ⟨ht_u, hku, MemLp.zero.ae_eq (by simp [EventuallyEq])⟩
    change g₁ ∈ (nonlocalRobinClosedForm Ω κ 0 hsym0 hadm0).domain
    rw [← hug₁]; exact value_mem_nonlocalRobinClosedForm_domain hu_dom
  · intro g₁ g₂ hg₁0 hg₂0 hg₁_b hg₂_b
    obtain ⟨u, hu_dom, hug₁⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm0 g₁.2
    obtain ⟨v, hv_dom, hvg₂⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm0 g₂.2
    obtain ⟨ht_u, hku, _⟩ := mem_closedDomainW1p_iff.mp hu_dom
    obtain ⟨ht_v, hkv, _⟩ := mem_closedDomainW1p_iff.mp hv_dom
    have hmem_u_b : W1p.value u ∈ b.domain := by
      change W1p.value u ∈ (neumannLaplacianForm Ω).domain; rwa [hug₁]
    have hmem_v_b : W1p.value v ∈ b.domain := by
      change W1p.value v ∈ (neumannLaplacianForm Ω).domain; rwa [hvg₂]
    rw [show (⟨g₁, hg₁_b⟩ : b.domain) = ⟨W1p.value u, hmem_u_b⟩ from Subtype.ext hug₁.symm,
      show (⟨g₂, hg₂_b⟩ : b.domain) = ⟨W1p.value v, hmem_v_b⟩ from Subtype.ext hvg₂.symm,
      neumannLaplacianForm_apply_w1p ht_u ht_v,
      show g₁ = ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_dom⟩ from
        Subtype.ext hug₁.symm,
      show g₂ = ⟨W1p.value v, value_mem_nonlocalRobinClosedForm_domain hv_dom⟩ from
        Subtype.ext hvg₂.symm,
      nonlocalRobinClosedForm_apply_w1p hsym0 hadm0 hu_dom hv_dom ht_u ht_v,
      integral_zero_measure, add_zero]
    have hu_nn := (rqcBoundaryTrace_nonneg_ae hsym0 hadm0 ⟨u, ht_u⟩ (by rwa [hug₁])).1
    have hv_nn := (rqcBoundaryTrace_nonneg_ae hsym0 hadm0 ⟨v, ht_v⟩ (by rwa [hvg₂])).1
    have hint_nn : 0 ≤ ∫ z, rqcBoundaryTrace Ω ⟨u, ht_u⟩ z * rqcBoundaryTrace Ω ⟨v, ht_v⟩ z ∂κ :=
      integral_nonneg_of_ae ((hu_nn.and hv_nn).mono fun _ ⟨h1, h2⟩ ↦ mul_nonneg h1 h2)
    linarith

end ReferenceDirichletForms

section Counterexample5_2

private lemma abstract_infinite_kappa_counterexample {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {z₀ z₁ : Boundary Ω} (hz01 : z₀ ≠ z₁)
    (hno_pol : ∀ x ∈ frontier (Ω : Set E), ¬ Analysis.IsRelPolar Ω {x}) :
    ∃ (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
      (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ),
      θ ≠ 0 ∧
      nonlocalRobinClosedForm Ω κ θ hsym hadm = dirichletLaplacianForm Ω ∧
      ∀ (t : ℝ≥0) (f : L2Omega Ω), 0 ≤ f →
        nonlocalRobinSemigroup Ω κ θ hsym hadm t f ≤ (neumannLaplacianForm Ω).semigroup t f := by
  let κ : Measure (Boundary Ω) := (⊤ : ℝ≥0∞) • Measure.count
  let θ : Measure (OffDiagBoundary Ω) := antipodalJumpMeasure hz01
  have hsym : IsSymmetricJumpMeasure θ := isSymmetricJumpMeasure_antipodalJumpMeasure hz01
  have hadm : IsAdmissiblePair κ θ := by
    rw [isAdmissiblePair_iff, isAdmissibleMeasure_iff]
    intro A _ hpol
    have hA_empty : A = ∅ := by
      ext z; simp only [mem_empty_iff_false, iff_false]
      intro hzA
      exact hno_pol z.1 z.2
        (Analysis.isRelPolar_mono (singleton_subset_iff.mpr (mem_image_of_mem Subtype.val hzA))
          hpol)
    rw [hA_empty, measure_empty]
  have hθ_ne : θ ≠ 0 := by
    intro h0
    have huniv : θ Set.univ = 0 := by rw [h0]; simp
    dsimp only [θ] at huniv
    rw [antipodalJumpMeasure_eq, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_of_mem (mem_univ _), indicator_of_mem (mem_univ _), Pi.one_apply, Pi.one_apply,
      smul_eq_mul] at huniv
    have h12 : (2 : ℝ≥0∞)⁻¹ * (1 + 1) = 1 := by
      rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
      exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    rw [h12] at huniv
    exact one_ne_zero huniv
  have htr_zero_of_mem_k {g : Boundary Ω → ℝ} (hg : MemLp g 2 κ) (z : Boundary Ω) : g z = 0 := by
    by_contra hne
    have hpos : 0 < (g z) ^ 2 := sq_pos_of_ne_zero hne
    have hint : Integrable (fun w ↦ (g w) ^ 2) κ := hg.integrable_sq
    have hlt_top : ∫⁻ w, ENNReal.ofReal ((g w) ^ 2) ∂κ < ⊤ :=
      (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr hint |>.lt_top
    have hge : ENNReal.ofReal ((g z) ^ 2) * κ {z} ≤ ∫⁻ w, ENNReal.ofReal ((g w) ^ 2) ∂κ := by
      calc ENNReal.ofReal ((g z) ^ 2) * κ {z}
          = ∫⁻ _ in ({z} : Set (Boundary Ω)), ENNReal.ofReal ((g z) ^ 2) ∂κ := by
            rw [setLIntegral_const, mul_comm]
        _ = ∫⁻ w in ({z} : Set (Boundary Ω)), ENNReal.ofReal ((g w) ^ 2) ∂κ :=
            setLIntegral_congr_fun (measurableSet_singleton z)
              (fun w hw ↦ by rw [mem_singleton_iff.mp hw])
        _ ≤ ∫⁻ w, ENNReal.ofReal ((g w) ^ 2) ∂κ := setLIntegral_le_lintegral _ _
    have hkz : κ {z} = ⊤ := by
      dsimp only [κ]
      rw [smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
    rw [hkz, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at hge
    exact hlt_top.not_ge hge
  have hdom_w1p (u : W1p volume Ω 2) :
      u ∈ closedDomainW1p Ω κ θ hsym hadm ↔ u ∈ TauCeti.w1p0Submodule volume Ω 2 := by
    constructor
    · intro hu_dom
      obtain ⟨ht_u, hku, _⟩ := mem_closedDomainW1p_iff.mp hu_dom
      have hall0 (z : Boundary Ω) : rqcBoundaryTrace Ω ⟨u, ht_u⟩ z = 0 :=
        htr_zero_of_mem_k hku z
      refine (mem_h10_iff_rqc_zero_on_boundary hΩ u).mpr ⟨ht_u, ?_⟩
      rw [holdsRelQuasiEverywhere_iff]
      have hempty : {x ∈ closure (Ω : Set E) |
          ¬ (x ∈ frontier (Ω : Set E) → Analysis.rqcRep Ω ⟨u, ht_u⟩ x = 0)} = ∅ := by
        ext x; simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and, Classical.not_not]
        intro _ hxf
        simpa only [rqcBoundaryTrace_apply] using hall0 ⟨x, hxf⟩
      rw [hempty, Analysis.isRelPolar_iff, Analysis.relCap_def]
      exact le_antisymm
        ((iInf₂_le (0 : Analysis.h1Tilde Ω) ⟨∅, isOpen_empty, Subset.rfl, by simp⟩).trans_eq
          (by simp)) zero_le
    · intro hu0
      obtain ⟨hu', hrqe0⟩ := (mem_h10_iff_rqc_zero_on_boundary hΩ u).mp hu0
      let ht_u := Analysis.w1p0Submodule_le_h1Tilde Ω hu0
      have hsub_eq : (⟨u, hu'⟩ : Analysis.h1Tilde Ω) = ⟨u, ht_u⟩ := Subtype.ext rfl
      rw [holdsRelQuasiEverywhere_iff, hsub_eq] at hrqe0
      have hall0 (z : Boundary Ω) : rqcBoundaryTrace Ω ⟨u, ht_u⟩ z = 0 := by
        by_contra hne
        have hmem : z.1 ∈ {x ∈ closure (Ω : Set E) |
            ¬ (x ∈ frontier (Ω : Set E) → Analysis.rqcRep Ω ⟨u, ht_u⟩ x = 0)} :=
          ⟨frontier_subset_closure z.2, fun h ↦ hne (by rw [rqcBoundaryTrace_apply]; exact h z.2)⟩
        exact hno_pol z.1 z.2 (Analysis.isRelPolar_mono (singleton_subset_iff.mpr hmem) hrqe0)
      have hk0 : rqcBoundaryTrace Ω ⟨u, ht_u⟩ = 0 := funext hall0
      have hj0 : rqcJump Ω ⟨u, ht_u⟩ = 0 := funext fun q ↦ by
        rw [rqcJump_apply, hall0 q.1.1, hall0 q.1.2, sub_self, Pi.zero_apply]
      exact mem_closedDomainW1p_iff.mpr
        ⟨ht_u, by rw [hk0]; exact MemLp.zero, by rw [hj0]; exact MemLp.zero⟩
  have hform_eq : nonlocalRobinClosedForm Ω κ θ hsym hadm = dirichletLaplacianForm Ω := by
    have hdom_eq : (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain =
        (dirichletLaplacianForm Ω).domain := by
      ext f
      rw [nonlocalRobinClosedForm_domain, dirichletLaplacianForm_domain, mem_closedDomain_iff,
        mem_h10Submodule_iff]
      exact exists_congr fun u ↦ and_congr_left fun _ ↦ hdom_w1p u
    refine Analysis.ClosedSymmetricForm.ext_diag hdom_eq fun f ↦ ?_
    obtain ⟨u, hu_dom, huf⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym hadm f.2
    have hu0 : u ∈ TauCeti.w1p0Submodule volume Ω 2 := (hdom_w1p u).mp hu_dom
    obtain ⟨ht_u, hku, _⟩ := mem_closedDomainW1p_iff.mp hu_dom
    have hall0 (z : Boundary Ω) : rqcBoundaryTrace Ω ⟨u, ht_u⟩ z = 0 :=
      htr_zero_of_mem_k hku z
    have hf_nl : f = ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_dom⟩ :=
      Subtype.ext huf.symm
    have hf_d : (⟨f, hdom_eq ▸ f.2⟩ : (dirichletLaplacianForm Ω).domain) =
        ⟨W1p.value u, value_mem_dirichletLaplacianForm_domain hu0⟩ :=
      Subtype.ext huf.symm
    rw [hf_d, hf_nl,
      nonlocalRobinClosedForm_apply_diag_w1p hsym hadm hu_dom ht_u,
      dirichletLaplacianForm_apply_w1p hu0 hu0
        (hmem_u := value_mem_dirichletLaplacianForm_domain hu0)
        (hmem_v := value_mem_dirichletLaplacianForm_domain hu0),
      real_inner_self_eq_norm_sq]
    have hk_int : ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2 ∂κ = 0 := by
      simp_rw [hall0, zero_pow two_ne_zero, integral_zero]
    have ht_int : ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2 ∂θ = 0 := by
      simp_rw [rqcJump_apply, hall0, sub_self, zero_pow two_ne_zero, integral_zero]
    rw [hk_int, ht_int, add_zero, add_zero]
  refine ⟨κ, θ, hsym, hadm, hθ_ne, hform_eq, fun t f hf ↦ ?_⟩
  rw [nonlocalRobinSemigroup_eq, hform_eq, neumannLaplacianForm_eq, ← nonlocalRobinSemigroup_eq]
  exact theorem_5_1_dirichlet_le_nonlocalRobin hΩ (isSymmetricJumpMeasure_zero Ω)
    (isAdmissiblePair_zero Ω) t hf

private lemma not_isRelPolar_unitBall_of_finrank_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 1) :
    let Ω : Opens E := ⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩
    ∀ x₀ ∈ frontier (Ω : Set E), ¬ Analysis.IsRelPolar Ω {x₀} := by
  intro Ω x₀ hx₀ hpol
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [Ω.isOpen.frontier_eq] at hx₀
    have hle : ‖x₀‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        Metric.closure_ball_subset_closedBall hx₀.1
    have hge : 1 ≤ ‖x₀‖ := by
      have hnb : x₀ ∉ Metric.ball (0 : E) 1 := hx₀.2
      simpa [Metric.mem_ball, dist_zero_right] using hnb
    exact le_antisymm hle hge
  have hp : (Module.finrank ℝ E : ℝ≥0∞) < 2 := by rw [hdim]; norm_num
  have hα_eq : (((1 : ℝ≥0∞) - (Module.finrank ℝ E : ℝ≥0∞) / 2).toNNReal : ℝ) = 1 / 2 := by
    rw [hdim, Nat.cast_one, ENNReal.coe_toNNReal_eq_toReal,
      show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by
        nth_rw 1 [← ENNReal.add_halves 1]
        exact ENNReal.add_sub_cancel_right (ENNReal.div_ne_top ENNReal.one_ne_top two_ne_zero),
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  obtain ⟨C, hC_pos, hdist⟩ := TauCeti.W1p.exists_dist_preciseRepresentative_le (mu := volume) hp
  have hrep_eq (u : Analysis.h1ContCompact Ω) {x : E} (hx : x ∈ (Ω : Set E)) :
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : W1p volume Ω 2)) x =
        Analysis.contCompactRep Ω u ⟨x, subset_closure hx⟩ := by
    let g_ext : E → ℝ :=
      Function.extend Subtype.val (Analysis.contCompactRep Ω u : closure (Ω : Set E) → ℝ) 0
    have hc1 : ContinuousOn
        (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : W1p volume Ω 2)))
        (Ω : Set E) :=
      TauCeti.W1p.continuousOn_preciseRepresentative hp (u : W1p volume Ω 2)
    have hc2 : ContinuousOn g_ext (Ω : Set E) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (((Analysis.contCompactRep Ω u).continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _)).congr fun y ↦
          (Subtype.val_injective.extend_apply
            (Analysis.contCompactRep Ω u : closure (Ω : Set E) → ℝ) 0
            ⟨y.1, subset_closure y.2⟩).symm)
    have hae : TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : W1p volume Ω 2))
        =ᵐ[volume.restrict (Ω : Set E)] g_ext :=
      (TauCeti.W1p.ae_eq_preciseRepresentative (u : W1p volume Ω 2)).symm.trans
        (Analysis.contCompactRep_ae Ω u)
    have heq := Measure.eqOn_open_of_ae_eq hae Ω.isOpen hc1 hc2 hx
    dsimp only [g_ext] at heq
    rwa [Subtype.val_injective.extend_apply _ _ ⟨x, subset_closure hx⟩] at heq
  have hstep_bound (u : Analysis.h1ContCompact Ω) {x y : E}
      (hxy : Metric.closedBall x (2 * dist x y) ⊆ (Ω : Set E)) :
      |Analysis.contCompactRep Ω u
          ⟨x, subset_closure (hxy (Metric.mem_closedBall_self (by positivity)))⟩ -
        Analysis.contCompactRep Ω u ⟨y, subset_closure (hxy (by
          rw [Metric.mem_closedBall, dist_comm]; linarith [dist_nonneg (x := x) (y := y)]))⟩| ≤
        C * ‖(u : W1p volume Ω 2)‖ * dist x y ^ (1 / 2 : ℝ) := by
    have hx : x ∈ (Ω : Set E) := hxy (Metric.mem_closedBall_self (by positivity))
    have hy : y ∈ (Ω : Set E) := hxy (by
      rw [Metric.mem_closedBall, dist_comm]; linarith [dist_nonneg (x := x) (y := y)])
    rw [← hrep_eq u hx, ← hrep_eq u hy, ← Real.dist_eq]
    have hd := hdist (u : W1p volume Ω 2) hxy
    rw [hα_eq] at hd
    refine hd.trans ?_
    have hgrad_le : (eLpNorm (W1p.gradient (u : W1p volume Ω 2)) 2
        (volume.restrict (Metric.ball x (2 * dist x y)))).toReal ≤ ‖(u : W1p volume Ω 2)‖ := by
      have h1 : eLpNorm (W1p.gradient (u : W1p volume Ω 2)) 2
          (volume.restrict (Metric.ball x (2 * dist x y))) ≤
          eLpNorm (W1p.gradient (u : W1p volume Ω 2)) 2 (volume.restrict (Ω : Set E)) :=
        eLpNorm_mono_measure _
          (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hxy) le_rfl)
      exact (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h1).trans
        ((Lp.norm_def _).symm.trans_le (TauCeti.W1p.norm_gradient_le _))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgrad_le hC_pos.le) (Real.rpow_nonneg dist_nonneg _)
  let p_seq : ℕ → E := fun m ↦ (1 - (3 / 4 : ℝ) ^ m) • x₀
  have hp_mem (m : ℕ) : p_seq m ∈ (Ω : Set E) := by
    change dist (p_seq m) 0 < 1
    have hpow_pos : 0 < (3 / 4 : ℝ) ^ m := pow_pos (by norm_num) m
    have hpow_le1 : (3 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [dist_zero_right, norm_smul, hx₀_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have hp_dist (m : ℕ) : dist (p_seq (m + 1)) (p_seq m) = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ m := by
    have hsub : p_seq (m + 1) - p_seq m = ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ m) • x₀ := by
      dsimp only [p_seq]; rw [← sub_smul, pow_succ]; congr 1; ring
    rw [dist_eq_norm, hsub, norm_smul, hx₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hp_cball (m : ℕ) :
      Metric.closedBall (p_seq (m + 1)) (2 * dist (p_seq (m + 1)) (p_seq m)) ⊆ (Ω : Set E) := by
    intro w hw
    rw [Metric.mem_closedBall, hp_dist] at hw
    change dist w 0 < 1
    rw [dist_zero_right]
    have htri : ‖w‖ ≤ dist w (p_seq (m + 1)) + ‖p_seq (m + 1)‖ := by
      simpa [dist_eq_norm] using norm_le_norm_sub_add w (p_seq (m + 1))
    have hp1_norm : ‖p_seq (m + 1)‖ = 1 - (3 / 4 : ℝ) ^ (m + 1) := by
      have hle1 : (3 / 4 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only [p_seq]; rw [norm_smul, hx₀_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    have hpow_pos : 0 < (3 / 4 : ℝ) ^ m := pow_pos (by norm_num) m
    rw [hp1_norm, pow_succ] at htri
    linarith
  have hrpow_bound (m : ℕ) : ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ m) ^ (1 / 2 : ℝ) ≤ (9 / 10 : ℝ) ^ m := by
    have hbase : (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ m ≤ ((9 / 10 : ℝ) ^ m) ^ (2 : ℝ) := by
      rw [Real.rpow_two, ← pow_mul, mul_comm m 2, pow_mul]
      have h75 : (3 / 4 : ℝ) ^ m ≤ ((9 / 10 : ℝ) ^ 2) ^ m :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) m
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ 2) m]
    calc ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ m) ^ (1 / 2 : ℝ)
        ≤ (((9 / 10 : ℝ) ^ m) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = (9 / 10 : ℝ) ^ m := by
          rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            Real.rpow_one]
  have htel (u : Analysis.h1ContCompact Ω) (M : ℕ) :
      |Analysis.contCompactRep Ω u ⟨p_seq M, subset_closure (hp_mem M)⟩ -
        Analysis.contCompactRep Ω u ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩| ≤
        C * ‖(u : W1p volume Ω 2)‖ * ∑ m ∈ Finset.range M, (9 / 10 : ℝ) ^ m := by
    induction M with
    | zero =>
      have h0 : (⟨p_seq 0, subset_closure (hp_mem 0)⟩ : closure (Ω : Set E)) =
          ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩ := by
        apply Subtype.ext; simp [p_seq]
      rw [h0, sub_self, abs_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
    | succ m ih =>
      have hstep : |Analysis.contCompactRep Ω u ⟨p_seq (m + 1), subset_closure (hp_mem (m + 1))⟩ -
          Analysis.contCompactRep Ω u ⟨p_seq m, subset_closure (hp_mem m)⟩| ≤
          C * ‖(u : W1p volume Ω 2)‖ * dist (p_seq (m + 1)) (p_seq m) ^ (1 / 2 : ℝ) :=
        hstep_bound u (hp_cball m)
      rw [hp_dist m] at hstep
      have hstep' : |Analysis.contCompactRep Ω u ⟨p_seq (m + 1), subset_closure (hp_mem (m + 1))⟩ -
          Analysis.contCompactRep Ω u ⟨p_seq m, subset_closure (hp_mem m)⟩| ≤
          C * ‖(u : W1p volume Ω 2)‖ * (9 / 10 : ℝ) ^ m :=
        hstep.trans (mul_le_mul_of_nonneg_left (hrpow_bound m) (by positivity))
      have htri := abs_sub_le
        (Analysis.contCompactRep Ω u ⟨p_seq (m + 1), subset_closure (hp_mem (m + 1))⟩)
        (Analysis.contCompactRep Ω u ⟨p_seq m, subset_closure (hp_mem m)⟩)
        (Analysis.contCompactRep Ω u ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩)
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have hsum_le (M : ℕ) : ∑ m ∈ Finset.range M, (9 / 10 : ℝ) ^ m ≤ 10 := by
    have hs : HasSum (fun m : ℕ ↦ (9 / 10 : ℝ) ^ m) 10 := by
      simpa [show (1 - 9 / 10 : ℝ)⁻¹ = 10 by norm_num] using
        hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (9 / 10 : ℝ) < 1)
    exact hs.summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ by positivity) |>.trans_eq hs.tsum_eq
  have hp_tend : Tendsto (fun M ↦ (⟨p_seq M, subset_closure (hp_mem M)⟩ : closure (Ω : Set E)))
      atTop (𝓝 ⟨x₀, frontier_subset_closure hx₀⟩) := by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) - (3 / 4 : ℝ) ^ M) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1))
    have h2 := h1.smul_const x₀
    rw [one_smul] at h2
    exact h2.congr fun M ↦ rfl
  obtain ⟨v, _, hv1, hv_norm⟩ := Analysis.exists_contCompact_unit_on_compact_of_isRelPolar
    Metric.isBounded_ball isCompact_singleton
    (singleton_subset_iff.mpr (frontier_subset_closure hx₀)) hpol
  have hcenter_bound (n : ℕ) :
      |1 - Analysis.contCompactRep Ω (v n)
        ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩| ≤
        10 * C * ‖((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)‖ := by
    have hcont : Tendsto
        (fun M ↦ Analysis.contCompactRep Ω (v n) ⟨p_seq M, subset_closure (hp_mem M)⟩)
        atTop (𝓝 (Analysis.contCompactRep Ω (v n) ⟨x₀, frontier_subset_closure hx₀⟩)) :=
      ((Analysis.contCompactRep Ω (v n)).continuous.tendsto _).comp hp_tend
    obtain ⟨hx₀_cl, hv1_eq⟩ := hv1 n x₀ (mem_singleton x₀)
    have hsub_eq : (⟨x₀, frontier_subset_closure hx₀⟩ : closure (Ω : Set E)) = ⟨x₀, hx₀_cl⟩ :=
      rfl
    rw [hsub_eq, hv1_eq] at hcont
    have hlim_abs := (hcont.sub (tendsto_const_nhds (x := Analysis.contCompactRep Ω (v n)
      ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩))).abs
    refine le_of_tendsto hlim_abs (Eventually.of_forall fun M ↦ ?_)
    exact (htel (v n) M).trans
      ((mul_le_mul_of_nonneg_left (hsum_le M) (by positivity)).trans_eq (by ring))
  let B_in : Set E := Metric.ball (0 : E) (1 / 3)
  have hB_sub : B_in ⊆ (Ω : Set E) := Metric.ball_subset_ball (by norm_num)
  have hB_pos : 0 < volume.real B_in :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) (by norm_num)).ne' measure_ball_lt_top.ne
  have hball_val (n : ℕ) {y : E} (hy : y ∈ B_in) :
      1 - 11 * C * ‖((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)‖ ≤
        Analysis.contCompactRep Ω (v n) ⟨y, subset_closure (hB_sub hy)⟩ := by
    have hy_cball : Metric.closedBall (0 : E) (2 * dist (0 : E) y) ⊆ (Ω : Set E) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hy' : dist (0 : E) y < 1 / 3 := by simpa [B_in, Metric.mem_ball, dist_comm] using hy
      change dist w 0 < 1
      rw [dist_zero_right]; linarith
    have hd_y := hstep_bound (v n) hy_cball
    have hrpow_le1 : dist (0 : E) y ^ (1 / 2 : ℝ) ≤ 1 := by
      have hd_lt1 : dist (0 : E) y ≤ 1 := by
        have hy' : dist (0 : E) y < 1 / 3 := by simpa [B_in, Metric.mem_ball, dist_comm] using hy
        linarith
      exact Real.rpow_le_one dist_nonneg hd_lt1 (by norm_num)
    have hd_y' : |Analysis.contCompactRep Ω (v n)
          ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩ -
        Analysis.contCompactRep Ω (v n) ⟨y, subset_closure (hB_sub hy)⟩| ≤
        C * ‖((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)‖ :=
      hd_y.trans ((mul_le_mul_of_nonneg_left hrpow_le1 (by positivity)).trans_eq (mul_one _))
    have hc_n := hcenter_bound n
    linarith [(abs_le.mp hc_n).2, (abs_le.mp hd_y').2]
  let δ : ℝ := min (1 / (22 * C)) (Real.sqrt (volume.real B_in / 8))
  have hδ : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨n, hn⟩ := (hv_norm.eventually (gt_mem_nhds hδ)).exists
  have hn1 : 11 * C * ‖((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)‖ ≤ 1 / 2 := by
    have hle : ‖((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)‖ ≤ 1 / (22 * C) :=
      hn.le.trans (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ 11 * C by positivity)
    have hsimp : 11 * C * (1 / (22 * C)) = 1 / 2 := by field_simp [hC_pos.ne']; ring
    linarith
  have hn2 : ‖((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)‖ ^ 2 < volume.real B_in / 4 := by
    have hlt : ‖((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)‖ ≤
        Real.sqrt (volume.real B_in / 8) := hn.le.trans (min_le_right _ _)
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hlt 2).trans_eq
      (Real.sq_sqrt (by positivity))
    linarith
  have hint_ge : volume.real B_in / 4 ≤
      ‖W1p.value ((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    have hsub_m : volume.restrict B_in ≤ volume.restrict (Ω : Set E) :=
      Measure.restrict_mono hB_sub le_rfl
    have hint_f : Integrable (fun x ↦
        (W1p.value ((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2) x) ^ 2)
        (volume.restrict (Ω : Set E)) :=
      (Lp.memLp _).integrable_sq
    calc volume.real B_in / 4
        = ∫ _ in B_in, ((1 / 2 : ℝ) ^ 2) ∂volume := by
          rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in B_in,
            (W1p.value ((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2) x) ^ 2 ∂volume := by
          refine setIntegral_mono_ae_restrict
            (integrableOn_const (C := (1 / 2 : ℝ) ^ 2) measure_ball_lt_top.ne)
            (hint_f.mono_measure hsub_m) ?_
          filter_upwards [(Analysis.contCompactRep_ae Ω (v n)).filter_mono (ae_mono hsub_m),
            ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hyB
          rw [hy, Subtype.val_injective.extend_apply _ _ ⟨y, subset_closure (hB_sub hyB)⟩]
          have hge_half : 1 / 2 ≤ Analysis.contCompactRep Ω (v n)
              ⟨y, subset_closure (hB_sub hyB)⟩ := by
            linarith [hball_val n hyB]
          exact pow_le_pow_left₀ (by norm_num) hge_half 2
      _ ≤ ∫ x, (W1p.value ((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2) x) ^ 2
            ∂volume.restrict (Ω : Set E) :=
          integral_mono_measure hsub_m (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_f
  have hval_le : ‖W1p.value ((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)‖ ^ 2 ≤
      ‖((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith [sq_nonneg ‖W1p.gradient ((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)‖]
  linarith

/-- Ambient 1D Euclidean space $\mathbb{R}^1$. -/
abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- Open 1D unit ball $(-1, 1) \subset \mathbb{R}^1$. -/
def unitBallFin1 : Opens E1 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

@[simp] theorem coe_unitBallFin1 : (unitBallFin1 : Set E1) = Metric.ball 0 1 := by rfl

theorem isBounded_unitBallFin1 : IsBounded (unitBallFin1 : Set E1) := by
  rw [coe_unitBallFin1]; exact Metric.isBounded_ball

private lemma finrank_E1 : Module.finrank ℝ E1 = 1 :=
  (Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis).trans
    (Fintype.card_fin 1)

private lemma exists_antipodal_boundary_E1 :
    ∃ z₀ z₁ : Boundary unitBallFin1, z₀ ≠ z₁ := by
  let e : E1 := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [e]
    nlinarith [norm_nonneg e]
  have hmem {v : E1} (hv : ‖v‖ = 1) : v ∈ frontier (unitBallFin1 : Set E1) := by
    rw [unitBallFin1.isOpen.frontier_eq]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩
    · let t : ℝ := max 0 (1 - ε / 2)
      have ht0 : 0 ≤ t := le_max_left _ _
      have ht1 : t < 1 := max_lt zero_lt_one (by linarith)
      refine ⟨t • v, ?_, ?_⟩
      · change dist (t • v) 0 < 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht0, hv, mul_one]; exact ht1
      · rw [dist_eq_norm, show v - t • v = (1 - t) • v by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (by linarith), hv, mul_one]
        linarith [le_max_right 0 (1 - ε / 2)]
    · change ¬ dist v 0 < 1
      rw [dist_zero_right, hv]; exact lt_irrefl 1
  refine ⟨⟨e, hmem he_norm⟩, ⟨-e, hmem (by rw [norm_neg, he_norm])⟩, fun h ↦ ?_⟩
  have h0 : (e : Fin 1 → ℝ) 0 = (-e : Fin 1 → ℝ) 0 :=
    congrFun (congrArg (fun z : Boundary unitBallFin1 ↦ (z.1 : Fin 1 → ℝ)) h) 0
  simp [e] at h0; norm_num at h0

/-- **Case-1 Counterexample to Theorem 5.2 $(\Rightarrow)$ without local finiteness of $\kappa$**
(`main.tex:562–565`): on the bounded 1D domain $\Omega = (-1, 1) \subset \mathbb{R}^1$, setting
$\kappa = \infty \cdot \mathrm{count}$ on $\partial\Omega$ and $\theta =
\frac{1}{2}(\delta_{(1,-1)} + \delta_{(-1,1)}) \ne 0$ yields an admissible pair $(\kappa, \theta)$
with $\overline{\mathcal{E}}_{\kappa,\theta} = \mathcal{E}_D$, so
$e^{t\Delta_{\kappa,\theta}} = e^{t\Delta_D} \le e^{t\Delta_N}$ holds for all $t \ge 0$ despite
$\theta \ne 0$. -/
theorem theorem_5_2_infinite_kappa_counterexample :
    ∃ (κ : Measure (Boundary unitBallFin1)) (θ : Measure (OffDiagBoundary unitBallFin1))
      (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ),
      θ ≠ 0 ∧
      nonlocalRobinClosedForm unitBallFin1 κ θ hsym hadm = dirichletLaplacianForm unitBallFin1 ∧
      ∀ (t : ℝ≥0) (f : L2Omega unitBallFin1), 0 ≤ f →
        nonlocalRobinSemigroup unitBallFin1 κ θ hsym hadm t f ≤
          (neumannLaplacianForm unitBallFin1).semigroup t f := by
  obtain ⟨z₀, z₁, hz01⟩ := exists_antipodal_boundary_E1
  exact abstract_infinite_kappa_counterexample Metric.isBounded_ball hz01
    (not_isRelPolar_unitBall_of_finrank_one finrank_E1)

/-- Non-vacuity witness for the Case-1 counterexample to Theorem 5.2 $(\Rightarrow)$. -/
theorem theorem_5_2_infinite_kappa_counterexample_nonvacuous :
    ∃ (κ : Measure (Boundary unitBallFin1)) (θ : Measure (OffDiagBoundary unitBallFin1))
      (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ),
      θ ≠ 0 ∧ ∀ (t : ℝ≥0) (f : L2Omega unitBallFin1), 0 ≤ f →
        nonlocalRobinSemigroup unitBallFin1 κ θ hsym hadm t f ≤
          (neumannLaplacianForm unitBallFin1).semigroup t f := by
  obtain ⟨κ, θ, hsym, hadm, hne, _, hdom⟩ := theorem_5_2_infinite_kappa_counterexample
  exact ⟨κ, θ, hsym, hadm, hne, hdom⟩

end Counterexample5_2

section SharpTheorem5_2And5_3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Theorem 5.2 (`main.tex:562–565`, sharp locally-finite equivalence): on a bounded open set
$\Omega \subseteq E$, when $\kappa$ and $\hat{\theta}$ are locally finite on $\partial\Omega$
(`[IsLocallyFiniteMeasure κ]`, `[IsLocallyFiniteMeasure (hatTheta θ)]`), $\theta$ is symmetric,
and $(\kappa, \theta)$ is admissible, $e^{t\Delta_{\kappa,\theta}} \le e^{t\Delta_N}$ holds on
nonnegative $L^2(\Omega)$ data if and only if $\theta = 0$. -/
theorem theorem_5_2_domination_neumann_iff {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    [IsLocallyFiniteMeasure κ] [IsLocallyFiniteMeasure (hatTheta θ)]
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ) :
    (∀ (t : ℝ≥0) (f : L2Omega Ω), 0 ≤ f →
      nonlocalRobinSemigroup Ω κ θ hsym hadm t f ≤ (neumannLaplacianForm Ω).semigroup t f) ↔
    θ = 0 := by
  refine ⟨fun hdom ↦ ?_, ?_⟩
  · have : CompactSpace (Boundary Ω) := compactSpace_boundary hΩ
    have : IsFiniteMeasure κ := inferInstance
    have : IsFiniteMeasure (hatTheta θ) := inferInstance
    have : IsFiniteMeasure θ := (isFiniteMeasure_hatTheta_iff θ).mp inferInstance
    by_contra hθ_ne
    have hpos_univ : 0 < hatTheta θ Set.univ := by
      rw [hatTheta_univ]
      exact pos_iff_ne_zero.mpr fun h0 ↦ hθ_ne (Measure.measure_univ_eq_zero.mp h0)
    obtain ⟨K, C, hK, hC, hdisj, _, hKC_pos⟩ :=
      lemma_3_5_exists_disjoint_compact_pos_theta θ MeasurableSet.univ hpos_univ
    let KC : Set (OffDiagBoundary Ω) := Subtype.val ⁻¹' (K ×ˢ C)
    have hKC_meas : MeasurableSet KC :=
      measurable_subtype_coe (hK.isClosed.measurableSet.prod hC.isClosed.measurableSet)
    rw [liftJumpMeasure_apply θ (hK.isClosed.measurableSet.prod hC.isClosed.measurableSet)]
      at hKC_pos
    have hKC_real_pos : 0 < θ.real KC :=
      ENNReal.toReal_pos hKC_pos.ne' (measure_lt_top θ KC).ne
    have hdisj_E : Disjoint (Subtype.val '' K) (Subtype.val '' C) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
      exact Set.disjoint_left.mp hdisj hz₁ (Subtype.ext heq ▸ hz₂)
    obtain ⟨U₁, U₂, hU₁, hU₂, hKU₁, hCU₂, hdisj_U⟩ := SeparatedNhds.of_isCompact_isCompact
      (hK.image continuous_subtype_val) (hC.image continuous_subtype_val) hdisj_E
    obtain ⟨ψ₁, hψ₁, hψ₁_01, hψ₁_one, hψ₁_cpt, hψ₁_ts⟩ :=
      (hK.image continuous_subtype_val).exists_contDiff_cutoff hU₁ hKU₁
    obtain ⟨ψ₂, hψ₂, hψ₂_01, hψ₂_one, hψ₂_cpt, hψ₂_ts⟩ :=
      (hC.image continuous_subtype_val).exists_contDiff_cutoff hU₂ hCU₂
    let mkU (φ : 𝓓((⊤ : Opens E), ℝ)) : W1p volume Ω 2 :=
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 φ)
    have hmkU_ae (φ : 𝓓((⊤ : Opens E), ℝ)) :
        ⇑(W1p.value (mkU φ)) =ᵐ[volume.restrict (Ω : Set E)] ⇑φ := by
      have hsub : volume.restrict (Ω : Set E) ≤ volume.restrict ((⊤ : Opens E) : Set E) :=
        Measure.restrict_mono (subset_univ _) le_rfl
      filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 φ),
        (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := (⊤ : Opens E)) (p := 2)
          φ).filter_mono (ae_mono hsub)]
        with _ h1 h2; exact h1.trans h2
    have hmkU_grad (φ : 𝓓((⊤ : Opens E), ℝ)) :
        ⇑(W1p.gradient (mkU φ)) =ᵐ[volume.restrict (Ω : Set E)] _root_.gradient ⇑φ := by
      filter_upwards [TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 φ),
        (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ).filter_mono
          (ae_mono Measure.restrict_le_self)]
        with _ h1 h2; exact h1.trans h2
    let φ₁ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ₁, hψ₁, hψ₁_cpt, subset_univ _⟩
    let φ₂ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ₂, hψ₂, hψ₂_cpt, subset_univ _⟩
    let u₁ : W1p volume Ω 2 := mkU φ₁; let u₂ : W1p volume Ω 2 := mkU φ₂
    have hu₁_ae : ⇑(W1p.value u₁) =ᵐ[volume.restrict (Ω : Set E)] ψ₁ := hmkU_ae φ₁
    have hu₂_ae : ⇑(W1p.value u₂) =ᵐ[volume.restrict (Ω : Set E)] ψ₂ := hmkU_ae φ₂
    have hu₁_cc : u₁ ∈ Analysis.h1ContCompact Ω := Analysis.testFunction_mem_h1ContCompact φ₁ hu₁_ae
    have hu₂_cc : u₂ ∈ Analysis.h1ContCompact Ω := Analysis.testFunction_mem_h1ContCompact φ₂ hu₂_ae
    have hrep {φ : 𝓓((⊤ : Opens E), ℝ)} (hu_cc : mkU φ ∈ Analysis.h1ContCompact Ω)
        (z : Boundary Ω) : contBoundaryTrace Ω ⟨mkU φ, hu_cc⟩ z = φ z.1 := by
      rw [contBoundaryTrace_apply, Analysis.contCompactRep_eq_of_ae ⟨mkU φ, hu_cc⟩
        (g := ⟨⟨fun y ↦ φ y, φ.contDiff.continuous.comp continuous_subtype_val⟩,
          φ.hasCompactSupport.comp_isClosedEmbedding isClosed_closure.isClosedEmbedding_subtypeVal⟩)
        (by filter_upwards [hmkU_ae φ, ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
            rw [hy, Subtype.val_injective.extend_apply _ _ ⟨y, subset_closure hyΩ⟩]; rfl)]; rfl
    have hrep₁ (z : Boundary Ω) : contBoundaryTrace Ω ⟨u₁, hu₁_cc⟩ z = ψ₁ z.1 := hrep hu₁_cc z
    have hrep₂ (z : Boundary Ω) : contBoundaryTrace Ω ⟨u₂, hu₂_cc⟩ z = ψ₂ z.1 := hrep hu₂_cc z
    have hu₁_pre : u₁ ∈ preDomainW1p Ω κ θ := h1ContCompact_mem_preDomainW1p_of_finite hΩ κ θ hu₁_cc
    have hu₂_pre : u₂ ∈ preDomainW1p Ω κ θ := h1ContCompact_mem_preDomainW1p_of_finite hΩ κ θ hu₂_cc
    have hmem₁_a : W1p.value u₁ ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain :=
      preDomain_le_nonlocalRobinClosedForm_domain hsym hadm (value_mem_preDomain hu₁_pre)
    have hmem₂_a : W1p.value u₂ ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain :=
      preDomain_le_nonlocalRobinClosedForm_domain hsym hadm (value_mem_preDomain hu₂_pre)
    have hmem₁_b : W1p.value u₁ ∈ (neumannLaplacianForm Ω).domain :=
      value_mem_neumannLaplacianForm_domain (Analysis.h1ContCompact_le_h1Tilde Ω hu₁_cc)
    have hmem₂_b : W1p.value u₂ ∈ (neumannLaplacianForm Ω).domain :=
      value_mem_neumannLaplacianForm_domain (Analysis.h1ContCompact_le_h1Tilde Ω hu₂_cc)
    have hf₁_nn : 0 ≤ W1p.value u₁ := (Lp.coeFn_nonneg _).mp
      (hu₁_ae.mono fun x hx ↦ by rw [Pi.zero_apply, hx]; exact (hψ₁_01 (mem_range_self x)).1)
    have hf₂_nn : 0 ≤ W1p.value u₂ := (Lp.coeFn_nonneg _).mp
      (hu₂_ae.mono fun x hx ↦ by rw [Pi.zero_apply, hx]; exact (hψ₂_01 (mem_range_self x)).1)
    have hgrad_orth : ⟪W1p.gradient u₁, W1p.gradient u₂⟫_ℝ = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hmkU_grad φ₁, hmkU_grad φ₂] with x hg1 hg2
      rw [hg1, hg2]
      change ⟪_root_.gradient ψ₁ x, _root_.gradient ψ₂ x⟫_ℝ = 0
      by_cases hxU₁ : x ∈ U₁
      · have hxU₂ : x ∉ U₂ := Set.disjoint_left.mp hdisj_U hxU₁
        have hev : ψ₂ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport ψ₂).isOpen_compl.mem_nhds
            (show x ∈ (tsupport ψ₂)ᶜ from fun h ↦ hxU₂ (hψ₂_ts h))] with y hy
          exact Function.notMem_support.mp fun hs ↦ hy (subset_tsupport _ hs)
        dsimp only [_root_.gradient]
        rw [hev.fderiv_eq, fderiv_const_apply, map_zero, inner_zero_right]
      · have hev : ψ₁ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport ψ₁).isOpen_compl.mem_nhds
            (show x ∈ (tsupport ψ₁)ᶜ from fun h ↦ hxU₁ (hψ₁_ts h))] with y hy
          exact Function.notMem_support.mp fun hs ↦ hy (subset_tsupport _ hs)
        dsimp only [_root_.gradient]
        rw [hev.fderiv_eq, fderiv_const_apply, map_zero, inner_zero_left]
    have hψ_prod_zero (x : E) : ψ₁ x * ψ₂ x = 0 := by
      by_cases hxU₁ : x ∈ U₁
      · have hxU₂ : x ∉ U₂ := Set.disjoint_left.mp hdisj_U hxU₁
        rw [Function.notMem_support.mp (fun hs ↦ hxU₂ (hψ₂_ts (subset_tsupport _ hs))), mul_zero]
      · rw [Function.notMem_support.mp (fun hs ↦ hxU₁ (hψ₁_ts (subset_tsupport _ hs))), zero_mul]
    have hdom' : ∀ (t : ℝ≥0) (f : L2Omega Ω), 0 ≤ f →
        (nonlocalRobinClosedForm Ω κ θ hsym hadm).semigroup t f ≤
          (neumannLaplacianForm Ω).semigroup t f := by
      simpa only [nonlocalRobinSemigroup_eq] using hdom
    have houh := ((nonlocalRobinClosedForm Ω κ θ hsym hadm).semigroup_le_semigroup_iff
      (proposition_4_1_isPositiveSemigroup Ω κ θ hsym hadm)
      (isPositiveSemigroup_neumannLaplacianForm Ω)).mp hdom' |>.2
      ⟨W1p.value u₁, hmem₁_a⟩ ⟨W1p.value u₂, hmem₂_a⟩ hf₁_nn hf₂_nn hmem₁_b hmem₂_b
    rw [neumannLaplacianForm_apply_w1p (Analysis.h1ContCompact_le_h1Tilde Ω hu₁_cc)
      (Analysis.h1ContCompact_le_h1Tilde Ω hu₂_cc) (hmem_u := hmem₁_b) (hmem_v := hmem₂_b),
      hgrad_orth,
      nonlocalRobinClosedForm_extends_preForm hsym hadm
        ⟨W1p.value u₁, value_mem_preDomain hu₁_pre⟩ ⟨W1p.value u₂, value_mem_preDomain hu₂_pre⟩,
      nonlocalRobinPreForm_apply_w1p κ θ hu₁_pre hu₂_pre hu₁_cc hu₂_cc, hgrad_orth, zero_add]
      at houh
    have hk_zero : ∫ z, contBoundaryTrace Ω ⟨u₁, hu₁_cc⟩ z *
        contBoundaryTrace Ω ⟨u₂, hu₂_cc⟩ z ∂κ = 0 := by
      simp_rw [hrep₁, hrep₂, hψ_prod_zero, integral_zero]
    rw [hk_zero, zero_add] at houh
    have ht_le : ∫ q, contJump Ω ⟨u₁, hu₁_cc⟩ q * contJump Ω ⟨u₂, hu₂_cc⟩ q ∂θ ≤ -θ.real KC := by
      have hcalc : -θ.real KC = ∫ q, KC.indicator (fun _ ↦ (-1 : ℝ)) q ∂θ := by
        rw [integral_indicator_const _ hKC_meas, smul_eq_mul]; ring
      rw [hcalc]
      refine integral_mono
        ((mem_preDomainW1p_iff.mp hu₁_pre).choose_spec.2.integrable_mul
          (mem_preDomainW1p_iff.mp hu₂_pre).choose_spec.2)
        ((integrableOn_const (C := (-1 : ℝ)) (measure_lt_top θ KC).ne).integrable_indicator
          hKC_meas) fun q ↦ ?_
      dsimp only
      rw [contJump_apply, contJump_apply, hrep₁, hrep₁, hrep₂, hrep₂]
      have hexp : (ψ₁ q.1.1.1 - ψ₁ q.1.2.1) * (ψ₂ q.1.1.1 - ψ₂ q.1.2.1) =
          -(ψ₁ q.1.1.1 * ψ₂ q.1.2.1 + ψ₁ q.1.2.1 * ψ₂ q.1.1.1) := by
        have p1 := hψ_prod_zero q.1.1.1
        have p2 := hψ_prod_zero q.1.2.1
        linarith [show (ψ₁ q.1.1.1 - ψ₁ q.1.2.1) * (ψ₂ q.1.1.1 - ψ₂ q.1.2.1) =
          ψ₁ q.1.1.1 * ψ₂ q.1.1.1 + ψ₁ q.1.2.1 * ψ₂ q.1.2.1 -
            (ψ₁ q.1.1.1 * ψ₂ q.1.2.1 + ψ₁ q.1.2.1 * ψ₂ q.1.1.1) by ring]
      rw [hexp]
      have h1a := (hψ₁_01 (mem_range_self q.1.1.1)).1
      have h1b := (hψ₁_01 (mem_range_self q.1.2.1)).1
      have h2a := (hψ₂_01 (mem_range_self q.1.1.1)).1
      have h2b := (hψ₂_01 (mem_range_self q.1.2.1)).1
      by_cases hq : q ∈ KC
      · rw [indicator_of_mem hq]
        have hv1 : ψ₁ q.1.1.1 = 1 := interior_subset (hψ₁_one ⟨q.1.1, hq.1, rfl⟩)
        have hv2 : ψ₂ q.1.2.1 = 1 := interior_subset (hψ₂_one ⟨q.1.2, hq.2, rfl⟩)
        rw [hv1, hv2]; nlinarith
      · rw [indicator_of_notMem hq]; nlinarith
    linarith
  · rintro rfl t f hf
    exact theorem_5_2_domination_neumann_of_theta_zero hadm.kappa t hf

/-! #### Theorem 5.3 and Corollary 5.4 (`main.tex:591–635`): Local Robin Domination -/

/-- If $(\kappa, \theta)$ is admissible, then $\kappa + 2\hat{\theta}$ is an admissible boundary
measure (`main.tex:592–595`). -/
theorem isAdmissibleMeasure_add_two_hatTheta {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hadm : IsAdmissiblePair κ θ) :
    IsAdmissibleMeasure (κ + (2 : ℝ≥0∞) • hatTheta θ) := by
  rw [isAdmissibleMeasure_iff]
  intro A hA hpol
  rw [FunLike.coe_add, Pi.add_apply, smul_apply,
    isAdmissibleMeasure_iff.mp hadm.kappa A hA hpol,
    isAdmissibleMeasure_iff.mp hadm.hatTheta A hA hpol, smul_zero, add_zero]

/-- Theorem 5.3 (`main.tex:591–596`): on any open set $\Omega \subseteq E$, for any symmetric Borel
jump measure $\theta$ and admissible pair $(\kappa, \theta)$, the local Robin semigroup with
boundary measure $\kappa + 2\hat{\theta}$ is dominated by the nonlocal Robin semigroup:
$0 \le e^{t\Delta_{\kappa + 2\hat{\theta}, 0}} f \le e^{t\Delta_{\kappa,\theta}} f$ for all
$t \ge 0$ and $0 \le f \in L^2(\Omega)$. -/
theorem theorem_5_3_local_le_nonlocalRobin {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (t : ℝ≥0) {f : L2Omega Ω} (hf : 0 ≤ f) :
    (localRobinClosedForm Ω (κ + (2 : ℝ≥0∞) • hatTheta θ)
      (isAdmissibleMeasure_add_two_hatTheta hadm)).semigroup t f ≤
      nonlocalRobinSemigroup Ω κ θ hsym hadm t f := by
  rw [localRobinClosedForm_eq, nonlocalRobinSemigroup_eq]
  let κ₂ := κ + (2 : ℝ≥0∞) • hatTheta θ
  have hsym0 := isSymmetricJumpMeasure_zero Ω
  have hadm₂ := isAdmissiblePair_zero_right (isAdmissibleMeasure_add_two_hatTheta hadm)
  let a := nonlocalRobinClosedForm Ω κ₂ 0 hsym0 hadm₂
  let b := nonlocalRobinClosedForm Ω κ θ hsym hadm
  have ha := proposition_4_1_isPositiveSemigroup Ω κ₂ 0 hsym0 hadm₂
  have hb := proposition_4_1_isPositiveSemigroup Ω κ θ hsym hadm
  have hle_k : κ ≤ κ₂ := Measure.le_add_right le_rfl
  have hle_hat : hatTheta θ ≤ κ₂ := by
    have h2 : hatTheta θ ≤ (2 : ℝ≥0∞) • hatTheta θ := by
      rw [two_smul]; exact Measure.le_add_right le_rfl
    exact h2.trans (Measure.le_add_left le_rfl)
  have hw1p_le {u : W1p volume Ω 2} (hu : u ∈ closedDomainW1p Ω κ₂ 0 hsym0 hadm₂) :
      u ∈ closedDomainW1p Ω κ θ hsym hadm := by
    obtain ⟨ht_u, hku₂, _⟩ := mem_closedDomainW1p_iff.mp hu
    let U := rqcBoundaryTrace Ω ⟨u, ht_u⟩
    have hU_meas : Measurable U := measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩
    have hku : MemLp U 2 κ := hku₂.mono_measure hle_k
    have hhat : MemLp U 2 (hatTheta θ) := hku₂.mono_measure hle_hat
    have hhat_lt : ∫⁻ z, ENNReal.ofReal ((U z) ^ 2) ∂hatTheta θ < ⊤ :=
      (lintegral_ofReal_ne_top_iff_integrable (hU_meas.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr hhat.integrable_sq |>.lt_top
    have htu : MemLp (rqcJump Ω ⟨u, ht_u⟩) 2 θ := by
      rw [memLp_two_iff_integrable_sq (measurable_rqcJump Ω ⟨u, ht_u⟩).aestronglyMeasurable]
      refine (lintegral_ofReal_ne_top_iff_integrable
        ((measurable_rqcJump Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp ?_
      have hbound : ∫⁻ q, ENNReal.ofReal ((rqcJump Ω ⟨u, ht_u⟩ q) ^ 2) ∂θ ≤
          2 * ∫⁻ z, ENNReal.ofReal ((U z) ^ 2) ∂hatTheta θ +
            2 * ∫⁻ z, ENNReal.ofReal ((U z) ^ 2) ∂hatTheta θ := by
        have hpt (q : OffDiagBoundary Ω) :
            ENNReal.ofReal ((rqcJump Ω ⟨u, ht_u⟩ q) ^ 2) ≤
              2 * ENNReal.ofReal ((U q.1.1) ^ 2) + 2 * ENNReal.ofReal ((U q.1.2) ^ 2) := by
          have h1 : (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2 ≤ 2 * (U q.1.1) ^ 2 + 2 * (U q.1.2) ^ 2 := by
            dsimp only [U]; rw [rqcJump_apply]
            nlinarith [sq_nonneg (U q.1.1 + U q.1.2)]
          calc ENNReal.ofReal ((rqcJump Ω ⟨u, ht_u⟩ q) ^ 2)
              ≤ ENNReal.ofReal (2 * (U q.1.1) ^ 2 + 2 * (U q.1.2) ^ 2) :=
                ENNReal.ofReal_le_ofReal h1
            _ = 2 * ENNReal.ofReal ((U q.1.1) ^ 2) + 2 * ENNReal.ofReal ((U q.1.2) ^ 2) := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                  ENNReal.ofReal_ofNat]
        have hm1 : Measurable (fun q : OffDiagBoundary Ω ↦ ENNReal.ofReal ((U q.1.1) ^ 2)) :=
          ((hU_meas.comp (measurable_fst.comp measurable_subtype_coe)).pow_const 2).ennreal_ofReal
        have hm2 : Measurable (fun q : OffDiagBoundary Ω ↦ ENNReal.ofReal ((U q.1.2) ^ 2)) :=
          ((hU_meas.comp (measurable_snd.comp measurable_subtype_coe)).pow_const 2).ennreal_ofReal
        calc ∫⁻ q, ENNReal.ofReal ((rqcJump Ω ⟨u, ht_u⟩ q) ^ 2) ∂θ
            ≤ ∫⁻ q, (2 * ENNReal.ofReal ((U q.1.1) ^ 2) +
                2 * ENNReal.ofReal ((U q.1.2) ^ 2)) ∂θ := lintegral_mono hpt
          _ = 2 * ∫⁻ q, ENNReal.ofReal ((U q.1.1) ^ 2) ∂θ +
                2 * ∫⁻ q, ENNReal.ofReal ((U q.1.2) ^ 2) ∂θ := by
              rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul _ hm1,
                lintegral_const_mul _ hm2]
          _ = 2 * ∫⁻ z, ENNReal.ofReal ((U z) ^ 2) ∂hatTheta θ +
                2 * ∫⁻ z, ENNReal.ofReal ((U z) ^ 2) ∂hatTheta θ := by
              rw [← lintegral_hatTheta θ (hU_meas.pow_const 2).ennreal_ofReal,
                lintegral_snd_eq_hatTheta hsym (hU_meas.pow_const 2).ennreal_ofReal]
      exact (hbound.trans_lt (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hhat_lt,
         ENNReal.mul_lt_top ENNReal.ofNat_lt_top hhat_lt⟩)).ne
    exact mem_closedDomainW1p_iff.mpr ⟨ht_u, hku, htu⟩
  refine ((a.semigroup_le_semigroup_iff ha hb).mpr
    ⟨(Analysis.isFormIdeal_def a b).mpr ⟨?_, ?_⟩, ?_⟩) t f hf
  · intro g
    obtain ⟨habs_a, _⟩ := (a.isPositiveSemigroup_iff_abs.mp ha) g
    obtain ⟨u, hu_dom, hug⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm₂ habs_a
    change |(g : L2Omega Ω)| ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain
    rw [← hug]; exact value_mem_nonlocalRobinClosedForm_domain (hw1p_le hu_dom)
  · intro g₁ g₂ hg₁0 hg₁₂ hg₂_a hg₁_b
    obtain ⟨v, hv_dom, hvg₂⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm₂ hg₂_a
    obtain ⟨ht_v, hkv₂, _⟩ := mem_closedDomainW1p_iff.mp hv_dom
    obtain ⟨u, hu_dom_b, hug₁⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym hadm hg₁_b
    obtain ⟨ht_u, _, _⟩ := mem_closedDomainW1p_iff.mp hu_dom_b
    have hu_nn := (rqcBoundaryTrace_nonneg_ae hsym0 hadm₂ ⟨u, ht_u⟩ (by rwa [hug₁])).1
    have huv_le := rqcBoundaryTrace_le_ae hsym0 hadm₂ ⟨u, ht_u⟩ ⟨v, ht_v⟩ (by rwa [hug₁, hvg₂])
    have hku₂ : MemLp (rqcBoundaryTrace Ω ⟨u, ht_u⟩) 2 κ₂ := by
      rw [memLp_two_iff_integrable_sq
        (measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).aestronglyMeasurable]
      refine hkv₂.integrable_sq.mono'
        ((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hu_nn, huv_le] with z hz0 hzv
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hz0 hzv 2
    change g₁ ∈ (nonlocalRobinClosedForm Ω κ₂ 0 hsym0 hadm₂).domain
    rw [← hug₁]
    exact value_mem_nonlocalRobinClosedForm_domain
      (mem_closedDomainW1p_iff.mpr ⟨ht_u, hku₂, MemLp.zero.ae_eq (by simp [EventuallyEq])⟩)
  · intro g₁ g₂ hg₁0 hg₂0 hg₁_b hg₂_b
    obtain ⟨u, hu_dom_a, hug₁⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm₂ g₁.2
    obtain ⟨v, hv_dom_a, hvg₂⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm₂ g₂.2
    obtain ⟨ht_u, hku₂, _⟩ := mem_closedDomainW1p_iff.mp hu_dom_a
    obtain ⟨ht_v, hkv₂, _⟩ := mem_closedDomainW1p_iff.mp hv_dom_a
    have hu_dom_b := hw1p_le hu_dom_a; have hv_dom_b := hw1p_le hv_dom_a
    have hmem_u_b : W1p.value u ∈ b.domain := by
      change W1p.value u ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain; rwa [hug₁]
    have hmem_v_b : W1p.value v ∈ b.domain := by
      change W1p.value v ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain; rwa [hvg₂]
    rw [show (⟨g₁, hg₁_b⟩ : b.domain) = ⟨W1p.value u, hmem_u_b⟩ from Subtype.ext hug₁.symm,
      show (⟨g₂, hg₂_b⟩ : b.domain) = ⟨W1p.value v, hmem_v_b⟩ from Subtype.ext hvg₂.symm,
      nonlocalRobinClosedForm_apply_w1p hsym hadm hu_dom_b hv_dom_b ht_u ht_v,
      show g₁ = ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_dom_a⟩ from
        Subtype.ext hug₁.symm,
      show g₂ = ⟨W1p.value v, value_mem_nonlocalRobinClosedForm_domain hv_dom_a⟩ from
        Subtype.ext hvg₂.symm,
      nonlocalRobinClosedForm_apply_w1p hsym0 hadm₂ hu_dom_a hv_dom_a ht_u ht_v,
      integral_zero_measure, add_zero]
    let U := rqcBoundaryTrace Ω ⟨u, ht_u⟩
    let V := rqcBoundaryTrace Ω ⟨v, ht_v⟩
    have hUV_meas : Measurable (fun z ↦ U z * V z) :=
      (measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).mul (measurable_rqcBoundaryTrace Ω ⟨v, ht_v⟩)
    have hUV_abs_meas : Measurable (fun z ↦ |U z * V z|) :=
      _root_.continuous_abs.measurable.comp hUV_meas
    have hint_k : Integrable (fun z ↦ U z * V z) κ :=
      (hku₂.mono_measure hle_k).integrable_mul (hkv₂.mono_measure hle_k)
    have hint_hat : Integrable (fun z ↦ U z * V z) (hatTheta θ) :=
      (hku₂.mono_measure hle_hat).integrable_mul (hkv₂.mono_measure hle_hat)
    have hint_2hat : Integrable (fun z ↦ U z * V z) ((2 : ℝ≥0∞) • hatTheta θ) :=
      hint_hat.smul_measure ENNReal.ofNat_ne_top
    have hk₂_split : ∫ z, U z * V z ∂κ₂ = ∫ z, U z * V z ∂κ + 2 * ∫ z, U z * V z ∂hatTheta θ := by
      dsimp only [κ₂]
      rw [integral_add_measure hint_k hint_2hat, integral_smul_measure, ENNReal.toReal_ofNat,
        smul_eq_mul]
    rw [hk₂_split]
    have hfst_int : Integrable (fun q : OffDiagBoundary Ω ↦ U q.1.1 * V q.1.1) θ := by
      have hlt : ∫⁻ q : OffDiagBoundary Ω, ENNReal.ofReal |U q.1.1 * V q.1.1| ∂θ < ⊤ := by
        rw [← lintegral_hatTheta θ hUV_abs_meas.ennreal_ofReal]
        exact (lintegral_ofReal_ne_top_iff_integrable hUV_abs_meas.aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ abs_nonneg _)).mpr hint_hat.abs |>.lt_top
      have habs : Integrable (fun q : OffDiagBoundary Ω ↦ |U q.1.1 * V q.1.1|) θ :=
        (lintegral_ofReal_ne_top_iff_integrable
          (hUV_abs_meas.comp (measurable_fst.comp measurable_subtype_coe)).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ abs_nonneg _)).mp hlt.ne
      exact habs.mono'
        (hUV_meas.comp (measurable_fst.comp measurable_subtype_coe)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs])
    have hsnd_int : Integrable (fun q : OffDiagBoundary Ω ↦ U q.1.2 * V q.1.2) θ := by
      have hlt : ∫⁻ q : OffDiagBoundary Ω, ENNReal.ofReal |U q.1.2 * V q.1.2| ∂θ < ⊤ := by
        rw [lintegral_snd_eq_hatTheta hsym hUV_abs_meas.ennreal_ofReal]
        exact (lintegral_ofReal_ne_top_iff_integrable hUV_abs_meas.aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ abs_nonneg _)).mpr hint_hat.abs |>.lt_top
      have habs : Integrable (fun q : OffDiagBoundary Ω ↦ |U q.1.2 * V q.1.2|) θ :=
        (lintegral_ofReal_ne_top_iff_integrable
          (hUV_abs_meas.comp (measurable_snd.comp measurable_subtype_coe)).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ abs_nonneg _)).mp hlt.ne
      exact habs.mono'
        (hUV_meas.comp (measurable_snd.comp measurable_subtype_coe)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs])
    have hU_nn := (rqcBoundaryTrace_nonneg_ae hsym hadm ⟨u, ht_u⟩ (by rwa [hug₁])).2.2
    have hV_nn := (rqcBoundaryTrace_nonneg_ae hsym hadm ⟨v, ht_v⟩ (by rwa [hvg₂])).2.2
    have hjump_le : ∫ q, rqcJump Ω ⟨u, ht_u⟩ q * rqcJump Ω ⟨v, ht_v⟩ q ∂θ ≤
        2 * ∫ z, U z * V z ∂hatTheta θ := by
      calc ∫ q, rqcJump Ω ⟨u, ht_u⟩ q * rqcJump Ω ⟨v, ht_v⟩ q ∂θ
          ≤ ∫ q, (U q.1.1 * V q.1.1 + U q.1.2 * V q.1.2) ∂θ := by
            refine integral_mono_ae
              ((mem_closedDomainW1p_iff.mp hu_dom_b).choose_spec.2.integrable_mul
                (mem_closedDomainW1p_iff.mp hv_dom_b).choose_spec.2)
              (hfst_int.add hsnd_int) ((hU_nn.and hV_nn).mono fun q ⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩ ↦ ?_)
            dsimp only [U, V]; rw [rqcJump_apply, rqcJump_apply]
            nlinarith [mul_nonneg u1 v2, mul_nonneg u2 v1]
        _ = ∫ q, U q.1.1 * V q.1.1 ∂θ + ∫ q, U q.1.2 * V q.1.2 ∂θ :=
            integral_add hfst_int hsnd_int
        _ = 2 * ∫ z, U z * V z ∂hatTheta θ := by
            rw [← integral_hatTheta θ hUV_meas, integral_snd_eq_hatTheta hsym hUV_meas, two_mul]
    linarith

/-- Monotonicity of local Robin semigroups with respect to the boundary measure (`[AW2, Thm 3.2]`,
cited in `main.tex:633`): if $\kappa_1 \le \kappa_2$ are admissible measures on $\partial\Omega$,
then $e^{t\Delta_{\kappa_2, 0}} f \le e^{t\Delta_{\kappa_1, 0}} f$ for all $t \ge 0$ and
$0 \le f \in L^2(\Omega)$. -/
theorem localRobin_semigroup_antitone {Ω : Opens E} {κ₁ κ₂ : Measure (Boundary Ω)}
    (hadm₁ : IsAdmissibleMeasure κ₁) (hadm₂ : IsAdmissibleMeasure κ₂) (hle : κ₁ ≤ κ₂)
    (t : ℝ≥0) {f : L2Omega Ω} (hf : 0 ≤ f) :
    (localRobinClosedForm Ω κ₂ hadm₂).semigroup t f ≤
      (localRobinClosedForm Ω κ₁ hadm₁).semigroup t f := by
  rw [localRobinClosedForm_eq Ω κ₂ hadm₂, localRobinClosedForm_eq Ω κ₁ hadm₁]
  have hsym0 := isSymmetricJumpMeasure_zero Ω
  have hadm₁' := isAdmissiblePair_zero_right hadm₁
  have hadm₂' := isAdmissiblePair_zero_right hadm₂
  let a := nonlocalRobinClosedForm Ω κ₂ 0 hsym0 hadm₂'
  let b := nonlocalRobinClosedForm Ω κ₁ 0 hsym0 hadm₁'
  have ha := proposition_4_1_isPositiveSemigroup Ω κ₂ 0 hsym0 hadm₂'
  have hb := proposition_4_1_isPositiveSemigroup Ω κ₁ 0 hsym0 hadm₁'
  refine ((a.semigroup_le_semigroup_iff ha hb).mpr
    ⟨(Analysis.isFormIdeal_def a b).mpr ⟨?_, ?_⟩, ?_⟩) t f hf
  · intro g
    obtain ⟨habs_a, _⟩ := (a.isPositiveSemigroup_iff_abs.mp ha) g
    obtain ⟨u, hu_dom, hug⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm₂' habs_a
    obtain ⟨ht_u, hku₂, _⟩ := mem_closedDomainW1p_iff.mp hu_dom
    have hu_dom₁ : u ∈ closedDomainW1p Ω κ₁ 0 hsym0 hadm₁' :=
      mem_closedDomainW1p_iff.mpr
        ⟨ht_u, hku₂.mono_measure hle, MemLp.zero.ae_eq (by simp [EventuallyEq])⟩
    change |(g : L2Omega Ω)| ∈ (nonlocalRobinClosedForm Ω κ₁ 0 hsym0 hadm₁').domain
    rw [← hug]; exact value_mem_nonlocalRobinClosedForm_domain hu_dom₁
  · intro g₁ g₂ hg₁0 hg₁₂ hg₂_a hg₁_b
    obtain ⟨v, hv_dom, hvg₂⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm₂' hg₂_a
    obtain ⟨ht_v, hkv₂, _⟩ := mem_closedDomainW1p_iff.mp hv_dom
    obtain ⟨u, hu_dom₁, hug₁⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm₁' hg₁_b
    obtain ⟨ht_u, _, _⟩ := mem_closedDomainW1p_iff.mp hu_dom₁
    have hu_nn := (rqcBoundaryTrace_nonneg_ae hsym0 hadm₂' ⟨u, ht_u⟩ (by rwa [hug₁])).1
    have huv_le := rqcBoundaryTrace_le_ae hsym0 hadm₂' ⟨u, ht_u⟩ ⟨v, ht_v⟩ (by rwa [hug₁, hvg₂])
    have hku₂ : MemLp (rqcBoundaryTrace Ω ⟨u, ht_u⟩) 2 κ₂ := by
      rw [memLp_two_iff_integrable_sq
        (measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).aestronglyMeasurable]
      refine hkv₂.integrable_sq.mono'
        ((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hu_nn, huv_le] with z hz0 hzv
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hz0 hzv 2
    change g₁ ∈ (nonlocalRobinClosedForm Ω κ₂ 0 hsym0 hadm₂').domain
    rw [← hug₁]
    exact value_mem_nonlocalRobinClosedForm_domain
      (mem_closedDomainW1p_iff.mpr ⟨ht_u, hku₂, MemLp.zero.ae_eq (by simp [EventuallyEq])⟩)
  · intro g₁ g₂ hg₁0 hg₂0 hg₁_b hg₂_b
    obtain ⟨u, hu_dom₂, hug₁⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm₂' g₁.2
    obtain ⟨v, hv_dom₂, hvg₂⟩ := exists_closedW1p_of_mem_nonlocalDomain hsym0 hadm₂' g₂.2
    obtain ⟨ht_u, hku₂, _⟩ := mem_closedDomainW1p_iff.mp hu_dom₂
    obtain ⟨ht_v, hkv₂, _⟩ := mem_closedDomainW1p_iff.mp hv_dom₂
    have hu_dom₁ : u ∈ closedDomainW1p Ω κ₁ 0 hsym0 hadm₁' :=
      mem_closedDomainW1p_iff.mpr ⟨ht_u, hku₂.mono_measure hle,
        MemLp.zero.ae_eq (by simp [EventuallyEq])⟩
    have hv_dom₁ : v ∈ closedDomainW1p Ω κ₁ 0 hsym0 hadm₁' :=
      mem_closedDomainW1p_iff.mpr ⟨ht_v, hkv₂.mono_measure hle,
        MemLp.zero.ae_eq (by simp [EventuallyEq])⟩
    have hmem_u_b : W1p.value u ∈ b.domain := by
      change W1p.value u ∈ (nonlocalRobinClosedForm Ω κ₁ 0 hsym0 hadm₁').domain; rwa [hug₁]
    have hmem_v_b : W1p.value v ∈ b.domain := by
      change W1p.value v ∈ (nonlocalRobinClosedForm Ω κ₁ 0 hsym0 hadm₁').domain; rwa [hvg₂]
    rw [show (⟨g₁, hg₁_b⟩ : b.domain) = ⟨W1p.value u, hmem_u_b⟩ from Subtype.ext hug₁.symm,
      show (⟨g₂, hg₂_b⟩ : b.domain) = ⟨W1p.value v, hmem_v_b⟩ from Subtype.ext hvg₂.symm,
      nonlocalRobinClosedForm_apply_w1p hsym0 hadm₁' hu_dom₁ hv_dom₁ ht_u ht_v,
      show g₁ = ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_dom₂⟩ from
        Subtype.ext hug₁.symm,
      show g₂ = ⟨W1p.value v, value_mem_nonlocalRobinClosedForm_domain hv_dom₂⟩ from
        Subtype.ext hvg₂.symm,
      nonlocalRobinClosedForm_apply_w1p hsym0 hadm₂' hu_dom₂ hv_dom₂ ht_u ht_v,
      integral_zero_measure, add_zero, add_zero]
    have hu_nn := (rqcBoundaryTrace_nonneg_ae hsym0 hadm₂' ⟨u, ht_u⟩ (by rwa [hug₁])).1
    have hv_nn := (rqcBoundaryTrace_nonneg_ae hsym0 hadm₂' ⟨v, ht_v⟩ (by rwa [hvg₂])).1
    have hint_le : ∫ z, rqcBoundaryTrace Ω ⟨u, ht_u⟩ z * rqcBoundaryTrace Ω ⟨v, ht_v⟩ z ∂κ₁ ≤
        ∫ z, rqcBoundaryTrace Ω ⟨u, ht_u⟩ z * rqcBoundaryTrace Ω ⟨v, ht_v⟩ z ∂κ₂ :=
      integral_mono_measure hle
        ((hu_nn.and hv_nn).mono fun _ ⟨h1, h2⟩ ↦ mul_nonneg h1 h2)
        (hku₂.integrable_mul hkv₂)
    linarith

/-- Corollary 5.4 (`main.tex:624–631`): for any admissible measure $\nu$ on $\partial\Omega$ such
that $\kappa + 2\hat{\theta} \le \nu$, we have
$0 \le e^{t\Delta_{\nu, 0}} f \le e^{t\Delta_{\kappa,\theta}} f$ for all $t \ge 0$ and
$0 \le f \in L^2(\Omega)$. -/
theorem corollary_5_4_local_le_nonlocalRobin_of_ge {Ω : Opens E} {κ ν : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (hadm_ν : IsAdmissibleMeasure ν)
    (hge : κ + (2 : ℝ≥0∞) • hatTheta θ ≤ ν) (t : ℝ≥0) {f : L2Omega Ω} (hf : 0 ≤ f) :
    0 ≤ (localRobinClosedForm Ω ν hadm_ν).semigroup t f ∧
      (localRobinClosedForm Ω ν hadm_ν).semigroup t f ≤
        nonlocalRobinSemigroup Ω κ θ hsym hadm t f :=
  ⟨((localRobinClosedForm Ω ν hadm_ν).isPositiveSemigroup_def.mp
      (isPositiveSemigroup_localRobinClosedForm Ω ν hadm_ν)) t f hf,
    (localRobin_semigroup_antitone (isAdmissibleMeasure_add_two_hatTheta hadm) hadm_ν hge t
      hf).trans (theorem_5_3_local_le_nonlocalRobin hsym hadm t hf)⟩

end SharpTheorem5_2And5_3

end Section5

end Papers.arxiv_2105_05169
