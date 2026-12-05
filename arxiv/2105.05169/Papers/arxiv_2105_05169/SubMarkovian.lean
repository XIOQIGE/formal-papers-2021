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

public import Papers.arxiv_2105_05169.Closure

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sub-Markovian Semigroup and Consistent $L^p$ Extension (`arXiv:2105.05169`, §4)

Section 4 (`main.tex:491–528`, Proposition 4.1 and Corollary 4.2) from Ait Oussaid, Akhlil,
Ben Aadi, and El Ouali, *Generalized Nonlocal Robin Laplacian on Arbitrary Domains*
(`arXiv:2105.05169v1`).

## Main declarations

* `rqcBoundaryTrace_abs_ae`, `proposition_4_1_isDirichletForm`,
  `proposition_4_1_isSubMarkovian`, `proposition_4_1_isPositiveSemigroup`,
  `proposition_4_1_semigroup_nonneg`, `proposition_4_1_linfty_contraction` (Proposition 4.1).
* `nonlocalRobinLpSemigroup`, `corollary_4_2_consistent_ae`, `corollary_4_2_two_eq`,
  `corollary_4_2_generator_two_eq` (Corollary 4.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05169

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  Topology

/-! ### Section 4: Sub-Markovian Semigroup and Consistent $L^p$ Extension (`main.tex:491–528`) -/

section Section4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Boundary and jump traces of `TauCeti.W1p.abs` agree $\kappa$-a.e. and $\theta$-a.e. with the
pointwise modulus of `rqcBoundaryTrace`. -/
theorem rqcBoundaryTrace_abs_ae {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u : Analysis.h1Tilde Ω) :
    let u_abs : Analysis.h1Tilde Ω :=
      ⟨TauCeti.W1p.abs (by norm_num) (u : W1p volume Ω 2), Analysis.abs_mem_h1Tilde u.2⟩
    (rqcBoundaryTrace Ω u_abs =ᵐ[κ] fun z ↦ |rqcBoundaryTrace Ω u z|) ∧
      (rqcJump Ω u_abs =ᵐ[θ] fun q ↦
        |rqcBoundaryTrace Ω u q.1.1| - |rqcBoundaryTrace Ω u q.1.2|) := by
  intro u_abs
  have hae : ⇑(W1p.value (u_abs : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ |Analysis.rqcRep Ω u x| := by
    filter_upwards [TauCeti.W1p.value_abs_ae (by norm_num) (u : W1p volume Ω 2),
      (Analysis.rqcRep_ae_eq Ω u).symm] with x h1 h2
    rw [h1, h2]
  have hrqc_rhs : Analysis.IsRelQuasiContinuous Ω (fun x ↦ |Analysis.rqcRep Ω u x|) :=
    isRelQuasiContinuous_comp_continuous continuous_abs (Analysis.isRelQuasiContinuous_rqcRep Ω u)
  have hrqe := Analysis.rqc_eq_rqe_of_ae_eq u_abs.2 u_abs.2
    (Analysis.isRelQuasiContinuous_rqcRep Ω u_abs) hrqc_rhs
    (Analysis.rqcRep_ae_eq Ω u_abs).symm hae EventuallyEq.rfl
  have hmeas : MeasurableSet {z : Boundary Ω |
      ¬ Analysis.rqcRep Ω u_abs z.1 = |Analysis.rqcRep Ω u z.1|} := by
    simp_rw [← rqcBoundaryTrace_apply]
    exact (measurableSet_eq_fun (measurable_rqcBoundaryTrace Ω u_abs)
      (_root_.continuous_abs.measurable.comp (measurable_rqcBoundaryTrace Ω u))).compl
  obtain ⟨hk, _, hth⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm hmeas hrqe
  exact ⟨hk.mono fun z hz ↦ by simp only [rqcBoundaryTrace_apply]; exact hz,
    hth.mono fun q ⟨h1, h2⟩ ↦ by
      simp only [rqcJump_apply, rqcBoundaryTrace_apply]; rw [h1, h2]⟩

theorem value_w1p_abs_eq {Ω : Opens E} (u : W1p volume Ω 2) :
    W1p.value (TauCeti.W1p.abs (by norm_num) u) = |W1p.value u| :=
  Lp.ext <| by
    filter_upwards [TauCeti.W1p.value_abs_ae (by norm_num) u, Lp.coeFn_abs (W1p.value u)]
      with x h1 h2
    rw [h1, h2]

theorem value_w1p_clamp01_eq_lpUnitCap {Ω : Opens E} {u : W1p volume Ω 2}
    (hu0 : 0 ≤ W1p.value u) :
    W1p.value (TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u) =
      Analysis.lpUnitCap (W1p.value u) :=
  Lp.ext <| by
    filter_upwards [TauCeti.W1p.value_clamp_ae (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u,
      Analysis.coeFn_lpUnitCap (W1p.value u), (Lp.coeFn_nonneg (W1p.value u)).mpr hu0]
      with x h1 h2 hx0
    rw [Pi.zero_apply] at hx0
    rw [h1, h2, max_eq_left hx0]

theorem norm_gradient_abs_sq_eq {Ω : Opens E} (u : W1p volume Ω 2) :
    ‖W1p.gradient (TauCeti.W1p.abs (by norm_num) u)‖ ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
  rw [l2_vec_norm_sq_eq_integral, l2_vec_norm_sq_eq_integral]
  exact integral_congr_ae
    ((TauCeti.W1p.norm_gradient_abs_ae (by norm_num) u).mono fun x hx ↦ by dsimp only; rw [hx])

theorem norm_gradient_clamp_sq_le {Ω : Opens E} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1p volume Ω 2) :
    ‖W1p.gradient (TauCeti.W1p.clamp (by norm_num) ha hb u)‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
  rw [l2_vec_norm_sq_eq_integral, l2_vec_norm_sq_eq_integral]
  refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq) ((Lp.memLp _).norm.integrable_sq) ?_
  filter_upwards [TauCeti.W1p.gradient_clamp_ae (by norm_num) ha hb u] with x hx
  rw [hx]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2

/-- Proposition 4.1 (Dirichlet-form property, `main.tex:491–521`): for any open set
$\Omega \subseteq E$, symmetric Borel jump measure $\theta$, and admissible pair $(\kappa, \theta)$,
`nonlocalRobinClosedForm Ω κ θ hsym hadm` is a Dirichlet form on $L^2(\Omega)$. -/
theorem proposition_4_1_isDirichletForm (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    (nonlocalRobinClosedForm Ω κ θ hsym hadm).IsDirichletForm := by
  let a := nonlocalRobinClosedForm Ω κ θ hsym hadm
  rw [a.isDirichletForm_def]
  refine ⟨fun f ↦ ?_, fun f hf0 ↦ ?_⟩
  · have hf_dom : (f : L2Omega Ω) ∈ closedDomain Ω κ θ hsym hadm :=
      (nonlocalRobinClosedForm_domain κ θ hsym hadm) ▸ f.2
    obtain ⟨u, hu_dom, huf⟩ := mem_closedDomain_iff.mp hf_dom
    obtain ⟨ht_u, hku, htu⟩ := mem_closedDomainW1p_iff.mp hu_dom
    let u_abs : W1p volume Ω 2 := TauCeti.W1p.abs (by norm_num) u
    have ht_abs : u_abs ∈ Analysis.h1Tilde Ω := Analysis.abs_mem_h1Tilde ht_u
    obtain ⟨hk_ae, ht_ae⟩ := rqcBoundaryTrace_abs_ae hsym hadm ⟨u, ht_u⟩
    have hku_abs : MemLp (rqcBoundaryTrace Ω ⟨u_abs, ht_abs⟩) 2 κ :=
      hku.abs.ae_eq hk_ae.symm
    have htu_abs : MemLp (rqcJump Ω ⟨u_abs, ht_abs⟩) 2 θ := by
      have h1 : MemLp (fun q : OffDiagBoundary Ω ↦
          |rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.1| - |rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.2|) 2 θ :=
        htu.of_le ((_root_.continuous_abs.measurable.comp
          ((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).comp
            (measurable_fst.comp measurable_subtype_coe))).sub
              (_root_.continuous_abs.measurable.comp
                ((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).comp
                  (measurable_snd.comp measurable_subtype_coe)))).aestronglyMeasurable
          (Eventually.of_forall fun q ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, rqcJump_apply]
            exact abs_abs_sub_abs_le _ _)
      exact h1.ae_eq ht_ae.symm
    have hu_abs_dom : u_abs ∈ closedDomainW1p Ω κ θ hsym hadm :=
      mem_closedDomainW1p_iff.mpr ⟨ht_abs, hku_abs, htu_abs⟩
    have habs_val : |(f : L2Omega Ω)| = W1p.value u_abs := by
      rw [← huf, value_w1p_abs_eq]
    have habs_mem : |(f : L2Omega Ω)| ∈ a.domain :=
      habs_val ▸ value_mem_nonlocalRobinClosedForm_domain hu_abs_dom
    refine ⟨habs_mem, ?_⟩
    rw [show (⟨|(f : L2Omega Ω)|, habs_mem⟩ : a.domain) =
        ⟨W1p.value u_abs, value_mem_nonlocalRobinClosedForm_domain hu_abs_dom⟩ from
          Subtype.ext habs_val,
      show f = ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_dom⟩ from
        Subtype.ext huf.symm,
      nonlocalRobinClosedForm_apply_diag_w1p hsym hadm hu_abs_dom ht_abs,
      nonlocalRobinClosedForm_apply_diag_w1p hsym hadm hu_dom ht_u, norm_gradient_abs_sq_eq]
    have hk_eq : ∫ z, (rqcBoundaryTrace Ω ⟨u_abs, ht_abs⟩ z) ^ 2 ∂κ =
        ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2 ∂κ :=
      integral_congr_ae (hk_ae.mono fun z hz ↦ by dsimp only; rw [hz, sq_abs])
    have ht_le : ∫ q, (rqcJump Ω ⟨u_abs, ht_abs⟩ q) ^ 2 ∂θ ≤
        ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2 ∂θ :=
      integral_mono_ae htu_abs.integrable_sq htu.integrable_sq (ht_ae.mono fun q hq ↦ by
        dsimp only; rw [hq, rqcJump_apply]
        have h := pow_le_pow_left₀ (abs_nonneg _)
          (abs_abs_sub_abs_le (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.1)
            (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.2)) 2
        rwa [sq_abs, sq_abs] at h)
    linarith
  · have hf_dom : (f : L2Omega Ω) ∈ closedDomain Ω κ θ hsym hadm :=
      (nonlocalRobinClosedForm_domain κ θ hsym hadm) ▸ f.2
    obtain ⟨u, hu_dom, huf⟩ := mem_closedDomain_iff.mp hf_dom
    obtain ⟨ht_u, hku, htu⟩ := mem_closedDomainW1p_iff.mp hu_dom
    have hu0 : 0 ≤ W1p.value u := huf ▸ hf0
    let u_cl : W1p volume Ω 2 :=
      TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u
    have ht_cl : u_cl ∈ Analysis.h1Tilde Ω :=
      Analysis.clamp_mem_h1Tilde (le_rfl : (0 : ℝ) ≤ 0) zero_le_one ht_u
    obtain ⟨hk_ae, ht_ae⟩ := rqcBoundaryTrace_clamp_ae hsym hadm
      (le_rfl : (0 : ℝ) ≤ 0) zero_le_one ⟨u, ht_u⟩
    have hcl_le_id (t : ℝ) : |min (max t 0) 1| ≤ |t| := by
      have h := abs_clamp_sub_clamp_le 0 1 t 0
      simpa using h
    have hku_cl : MemLp (rqcBoundaryTrace Ω ⟨u_cl, ht_cl⟩) 2 κ := by
      have h1 : MemLp (fun z ↦ min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) 0) 1) 2 κ :=
        hku.of_le (((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).max measurable_const).min
          measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hcl_le_id _)
      exact h1.ae_eq hk_ae.symm
    have htu_cl : MemLp (rqcJump Ω ⟨u_cl, ht_cl⟩) 2 θ := by
      have h1 : MemLp (fun q : OffDiagBoundary Ω ↦
          min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.1) 0) 1 -
            min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.2) 0) 1) 2 θ :=
        htu.of_le ((((((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).comp
          (measurable_fst.comp measurable_subtype_coe)).max measurable_const).min
            measurable_const).sub
          ((((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).comp
            (measurable_snd.comp measurable_subtype_coe)).max measurable_const).min
              measurable_const))).aestronglyMeasurable
          (Eventually.of_forall fun q ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, rqcJump_apply]
            exact abs_clamp_sub_clamp_le 0 1 _ _)
      exact h1.ae_eq ht_ae.symm
    have hu_cl_dom : u_cl ∈ closedDomainW1p Ω κ θ hsym hadm :=
      mem_closedDomainW1p_iff.mpr ⟨ht_cl, hku_cl, htu_cl⟩
    have hcap_val : Analysis.lpUnitCap (f : L2Omega Ω) = W1p.value u_cl := by
      rw [← huf, (value_w1p_clamp01_eq_lpUnitCap hu0).symm]
    have hcap_mem : Analysis.lpUnitCap (f : L2Omega Ω) ∈ a.domain :=
      hcap_val ▸ value_mem_nonlocalRobinClosedForm_domain hu_cl_dom
    refine ⟨hcap_mem, ?_⟩
    rw [show (⟨Analysis.lpUnitCap (f : L2Omega Ω), hcap_mem⟩ : a.domain) =
        ⟨W1p.value u_cl, value_mem_nonlocalRobinClosedForm_domain hu_cl_dom⟩ from
          Subtype.ext hcap_val,
      show f = ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_dom⟩ from
        Subtype.ext huf.symm,
      nonlocalRobinClosedForm_apply_diag_w1p hsym hadm hu_cl_dom ht_cl,
      nonlocalRobinClosedForm_apply_diag_w1p hsym hadm hu_dom ht_u]
    have hg_le := norm_gradient_clamp_sq_le (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u
    have hk_le : ∫ z, (rqcBoundaryTrace Ω ⟨u_cl, ht_cl⟩ z) ^ 2 ∂κ ≤
        ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2 ∂κ :=
      integral_mono_ae hku_cl.integrable_sq hku.integrable_sq (hk_ae.mono fun z hz ↦ by
        dsimp only; rw [hz]
        have h := pow_le_pow_left₀ (abs_nonneg _) (hcl_le_id (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z)) 2
        rwa [sq_abs, sq_abs] at h)
    have ht_le : ∫ q, (rqcJump Ω ⟨u_cl, ht_cl⟩ q) ^ 2 ∂θ ≤
        ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2 ∂θ :=
      integral_mono_ae htu_cl.integrable_sq htu.integrable_sq (ht_ae.mono fun q hq ↦ by
        dsimp only; rw [hq, rqcJump_apply]
        have h := pow_le_pow_left₀ (abs_nonneg _)
          (abs_clamp_sub_clamp_le 0 1 (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.1)
            (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.2)) 2
        rwa [sq_abs, sq_abs] at h)
    linarith

/-- Proposition 4.1 (`main.tex:491–495`): `nonlocalRobinClosedForm` generates a symmetric
sub-Markovian semigroup on $L^2(\Omega)$. -/
theorem proposition_4_1_isSubMarkovian (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    (nonlocalRobinClosedForm Ω κ θ hsym hadm).IsSubMarkovian :=
  (nonlocalRobinClosedForm Ω κ θ hsym hadm).isSubMarkovian_iff_isDirichletForm.mpr
    (proposition_4_1_isDirichletForm Ω κ θ hsym hadm)

theorem proposition_4_1_isPositiveSemigroup (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    (nonlocalRobinClosedForm Ω κ θ hsym hadm).IsPositiveSemigroup :=
  ((nonlocalRobinClosedForm Ω κ θ hsym hadm).isSubMarkovian_def.mp
    (proposition_4_1_isSubMarkovian Ω κ θ hsym hadm)).1

/-- Proposition 4.1 positivity (`main.tex:492`): $e^{t\Delta_{\kappa,\theta}} f \ge 0$ for all
$t \ge 0$ and $0 \le f \in L^2(\Omega)$. -/
theorem proposition_4_1_semigroup_nonneg {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (t : ℝ≥0) {f : L2Omega Ω} (hf : 0 ≤ f) :
    0 ≤ nonlocalRobinSemigroup Ω κ θ hsym hadm t f := by
  rw [nonlocalRobinSemigroup_eq]
  exact (nonlocalRobinClosedForm Ω κ θ hsym hadm).isPositiveSemigroup_def.mp
    (proposition_4_1_isPositiveSemigroup Ω κ θ hsym hadm) t f hf

/-- Proposition 4.1 $L^\infty$-contractivity (`main.tex:493–494`):
$\|e^{t\Delta_{\kappa,\theta}} f\|_\infty \le \|f\|_\infty$ for all $t \ge 0$ and
$f \in L^2(\Omega)$. -/
theorem proposition_4_1_linfty_contraction {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (t : ℝ≥0) (f : L2Omega Ω) :
    eLpNorm (nonlocalRobinSemigroup Ω κ θ hsym hadm t f) (⊤ : ℝ≥0∞)
        (volume.restrict (Ω : Set E)) ≤
      eLpNorm f (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set E)) := by
  rw [nonlocalRobinSemigroup_eq]
  exact (nonlocalRobinClosedForm Ω κ θ hsym hadm).eLpNorm_semigroup_top_le
    (proposition_4_1_isSubMarkovian Ω κ θ hsym hadm) t f

/-- Corollary 4.2 (`main.tex:523–525`): consistent $C_0$-contraction semigroup
$(e^{t\Delta_{p,\kappa,\theta}})_{t \ge 0}$ on $L^p(\Omega)$ for every $1 \le p < \infty$. -/
def nonlocalRobinLpSemigroup (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ p (volume.restrict (Ω : Set E))) :=
  (nonlocalRobinClosedForm Ω κ θ hsym hadm).lpSemigroup
    (proposition_4_1_isSubMarkovian Ω κ θ hsym hadm) p hp_top

/-- Corollary 4.2 consistency (`main.tex:524`): for any $1 \le p, q < \infty$ and
$f_p \in L^p(\Omega)$, $f_q \in L^q(\Omega)$ agreeing a.e. on $\Omega$,
$T_p(t) f_p = T_q(t) f_q$ a.e. for all $t \ge 0$. -/
theorem corollary_4_2_consistent_ae {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤) (t : ℝ≥0)
    {fp : Lp ℝ p (volume.restrict (Ω : Set E))} {fq : Lp ℝ q (volume.restrict (Ω : Set E))}
    (h_ae : ⇑fp =ᵐ[volume.restrict (Ω : Set E)] ⇑fq) :
    ⇑(nonlocalRobinLpSemigroup Ω κ θ hsym hadm p hp_top t fp) =ᵐ[volume.restrict (Ω : Set E)]
      ⇑(nonlocalRobinLpSemigroup Ω κ θ hsym hadm q hq_top t fq) :=
  (nonlocalRobinClosedForm Ω κ θ hsym hadm).lpSemigroup_consistent_ae
    (proposition_4_1_isSubMarkovian Ω κ θ hsym hadm) hp_top hq_top t h_ae

/-- Corollary 4.2 identification at $p = 2$ (`main.tex:524`): the $L^2$ member of the consistent
family coincides with `nonlocalRobinSemigroup`. -/
@[simp] theorem corollary_4_2_two_eq (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    nonlocalRobinLpSemigroup Ω κ θ hsym hadm 2 ENNReal.ofNat_ne_top =
      nonlocalRobinSemigroup Ω κ θ hsym hadm := by
  rw [nonlocalRobinSemigroup_eq]
  exact (nonlocalRobinClosedForm Ω κ θ hsym hadm).lpSemigroup_two_eq
    (proposition_4_1_isSubMarkovian Ω κ θ hsym hadm)

/-- Corollary 4.2 generator identification at $p = 2$ (`main.tex:524`,
$\Delta_{2,\kappa,\theta} = \Delta_{\kappa,\theta}$). -/
theorem corollary_4_2_generator_two_eq (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    (nonlocalRobinLpSemigroup Ω κ θ hsym hadm 2
      ENNReal.ofNat_ne_top).toStronglyContinuousSemigroup.generator =
      nonlocalRobinLaplacian Ω κ θ hsym hadm := by
  rw [corollary_4_2_two_eq, nonlocalRobinSemigroup_generator_eq]

end Section4

end Papers.arxiv_2105_05169

end
