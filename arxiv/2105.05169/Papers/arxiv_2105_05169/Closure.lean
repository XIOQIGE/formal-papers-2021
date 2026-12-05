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

public import Papers.arxiv_2105_05169.Closability

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Form Closure Characterization (Theorem 3.7, `arXiv:2105.05169`, §3)

Theorem 3.7 (`main.tex:429–440`):
1. `theorem_3_7_half_factor_counterexample`: public Case-1 counterexample disproving the spurious
   $\frac{1}{2}$ factor before the jump integral in `main.tex:432, 435` against the pre-form
   definition in `main.tex:251`.
2. `isRelQuasiContinuous_comp_continuous`, `abs_clamp_sub_clamp_le`, `rqcBoundaryTrace_clamp_ae`,
   and `theorem_3_7_closure_eq_nonlocalRobinClosedForm`: sharp form-closure identification
   `closureForm = nonlocalRobinClosedForm` on bounded $\Omega$ for locally finite admissible pairs
   $(\kappa, \theta)$ (with jump coefficient $1$ matching `main.tex:251`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05169

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  Topology

private lemma submodule_coe_sub {M : Type*} [SeminormedAddCommGroup M] [Module ℝ M]
    {S : Submodule ℝ M} (a b : S) : ((a - b : S) : M) = a.1 - b.1 := rfl

private lemma w1p_value_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (u v : W1p volume Ω 2) :
    W1p.value (u - v) = W1p.value u - W1p.value v := by
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
    ContinuousLinearMap.map_sub]

/-- **Case-1 Counterexample to the spurious $\frac{1}{2}$ factor in Theorem 3.7**
(`main.tex:432, 435` vs `main.tex:251`): on $\Omega = B(0, 1) \subset \mathbb{R}^2$ with
$\kappa = 0$ and $\theta = \frac{1}{2}(\delta_{(z, z')} + \delta_{(z', z)})$, there exists a smooth
function $u \in E$ for which the $\frac{1}{2}$-weighted jump formula strictly disagrees with the
pre-form $\mathcal{E}_{0,\theta}(u, u)$ of `main.tex:251` by $\frac{1}{2} \ne 0$. -/
theorem theorem_3_7_half_factor_counterexample :
    ∃ (u : W1p volume unitDiskFin2 2) (hcc : u ∈ Analysis.h1ContCompact unitDiskFin2)
      (hpre : u ∈ preDomainW1p unitDiskFin2 0 example3_1Theta),
      nonlocalRobinPreForm unitDiskFin2 0 example3_1Theta
        ⟨W1p.value u, value_mem_preDomain hpre⟩ ⟨W1p.value u, value_mem_preDomain hpre⟩ ≠
        ‖W1p.gradient u‖ ^ 2 +
          ∫ z, (contBoundaryTrace unitDiskFin2 ⟨u, hcc⟩ z) ^ 2 ∂(0 : Measure _) +
          (1 / 2 : ℝ) * ∫ q, (contJump unitDiskFin2 ⟨u, hcc⟩ q) ^ 2 ∂example3_1Theta := by
  obtain ⟨useq, huseq, _, heast, hwest, _, _⟩ := example_3_1_seq_not_closable
  let u := useq 0
  have hcc : u ∈ Analysis.h1ContCompact unitDiskFin2 := huseq 0
  have hpre : u ∈ preDomainW1p unitDiskFin2 0 example3_1Theta :=
    h1ContCompact_mem_preDomainW1p_of_finite isBounded_unitDiskFin2 0 example3_1Theta hcc
  refine ⟨u, hcc, hpre, ?_⟩
  rw [nonlocalRobinPreForm_zero_left_diag example3_1Theta hpre hcc,
    integral_zero_measure, add_zero]
  have hj1 : ∫ q, (contJump unitDiskFin2 ⟨u, hcc⟩ q) ^ 2 ∂example3_1Theta = 1 := by
    rw [integral_example3_1Theta]
    simp only [contJump_apply, u, heast 0, hwest 0]; norm_num
  rw [hj1]; linarith

section ClosureCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Composition of an r.q.c. function on $\overline{\Omega}$ with any continuous function
$g : \mathbb{R} \to \mathbb{R}$ remains relatively quasi-continuous. -/
theorem isRelQuasiContinuous_comp_continuous {Ω : Opens E} {g : ℝ → ℝ} (hg : Continuous g)
    {f : E → ℝ} (hf : Analysis.IsRelQuasiContinuous Ω f) :
    Analysis.IsRelQuasiContinuous Ω (fun x ↦ g (f x)) := by
  rw [Analysis.isRelQuasiContinuous_iff] at hf ⊢
  intro ε hε; obtain ⟨G, hG, hcap, hc⟩ := hf ε hε
  exact ⟨G, hG, hcap, hg.comp_continuousOn hc⟩

/-- Pointwise clamping contraction `|clamp(x) - clamp(y)| ≤ |x - y|`. -/
theorem abs_clamp_sub_clamp_le (a b x y : ℝ) :
    |min (max x a) b - min (max y a) b| ≤ |x - y| := by
  have hmax : |max x a - max y a| ≤ |x - y| := by
    rcases le_total x a with hxa | hax <;> rcases le_total y a with hya | hay
    · simp [max_eq_right hxa, max_eq_right hya]
    · rw [max_eq_right hxa, max_eq_left hay, abs_sub_comm, abs_of_nonneg (by linarith),
        abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hax, max_eq_right hya, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · simp [max_eq_left hax, max_eq_left hay]
  refine le_trans ?_ hmax
  rcases le_total (max x a) b with h1 | h1 <;> rcases le_total (max y a) b with h2 | h2
  · simp [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2, abs_sub_comm, abs_of_nonneg (by linarith),
      abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right h1, min_eq_left h2, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · simp [min_eq_right h1, min_eq_right h2]

/-- Boundary and jump traces of `TauCeti.W1p.clamp` agree $\kappa$-a.e. and $\theta$-a.e. with
pointwise clamping of `rqcBoundaryTrace`. -/
theorem rqcBoundaryTrace_clamp_ae {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : Analysis.h1Tilde Ω) :
    let u_cl : Analysis.h1Tilde Ω :=
      ⟨TauCeti.W1p.clamp (by norm_num) ha hb (u : W1p volume Ω 2),
        Analysis.clamp_mem_h1Tilde ha hb u.2⟩
    (rqcBoundaryTrace Ω u_cl =ᵐ[κ] fun z ↦ min (max (rqcBoundaryTrace Ω u z) a) b) ∧
      (rqcJump Ω u_cl =ᵐ[θ] fun q ↦
        min (max (rqcBoundaryTrace Ω u q.1.1) a) b -
          min (max (rqcBoundaryTrace Ω u q.1.2) a) b) := by
  intro u_cl
  have hae : ⇑(W1p.value (u_cl : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ min (max (Analysis.rqcRep Ω u x) a) b := by
    filter_upwards [TauCeti.W1p.value_clamp_ae (by norm_num) ha hb (u : W1p volume Ω 2),
      (Analysis.rqcRep_ae_eq Ω u).symm] with x h1 h2
    rw [h1, h2]
  have hrqc_rhs : Analysis.IsRelQuasiContinuous Ω
      (fun x ↦ min (max (Analysis.rqcRep Ω u x) a) b) :=
    isRelQuasiContinuous_comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      (Analysis.isRelQuasiContinuous_rqcRep Ω u)
  have hrqe := Analysis.rqc_eq_rqe_of_ae_eq u_cl.2 u_cl.2
    (Analysis.isRelQuasiContinuous_rqcRep Ω u_cl) hrqc_rhs
    (Analysis.rqcRep_ae_eq Ω u_cl).symm hae EventuallyEq.rfl
  have hmeas : MeasurableSet {z : Boundary Ω |
      ¬ Analysis.rqcRep Ω u_cl z.1 = min (max (Analysis.rqcRep Ω u z.1) a) b} := by
    simp_rw [← rqcBoundaryTrace_apply]
    exact (measurableSet_eq_fun (measurable_rqcBoundaryTrace Ω u_cl)
      (((measurable_rqcBoundaryTrace Ω u).max measurable_const).min measurable_const)).compl
  obtain ⟨hk, _, hth⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm hmeas hrqe
  exact ⟨hk.mono fun z hz ↦ by simp only [rqcBoundaryTrace_apply]; exact hz,
    hth.mono fun q ⟨h1, h2⟩ ↦ by
      simp only [rqcJump_apply, rqcBoundaryTrace_apply]; rw [h1, h2]⟩

private lemma formHilbert_dist_sq_w1p {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) {u v : W1p volume Ω 2}
    (hu : u ∈ closedDomainW1p Ω κ θ hsym hadm) (hv : v ∈ closedDomainW1p Ω κ θ hsym hadm)
    (ht_u : u ∈ Analysis.h1Tilde Ω) (ht_v : v ∈ Analysis.h1Tilde Ω) :
    let a := nonlocalRobinClosedForm Ω κ θ hsym hadm
    let yu : Analysis.FormHilbert a := ⟨⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu⟩⟩
    let yv : Analysis.FormHilbert a := ⟨⟨W1p.value v, value_mem_nonlocalRobinClosedForm_domain hv⟩⟩
    ‖yu - yv‖ ^ 2 = ‖u - v‖ ^ 2 +
      ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z - rqcBoundaryTrace Ω ⟨v, ht_v⟩ z) ^ 2 ∂κ +
      ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q - rqcJump Ω ⟨v, ht_v⟩ q) ^ 2 ∂θ := by
  intro a yu yv
  have hdiff_dom : u - v ∈ closedDomainW1p Ω κ θ hsym hadm :=
    (closedDomainW1p Ω κ θ hsym hadm).sub_mem hu hv
  have ht_diff : u - v ∈ Analysis.h1Tilde Ω := (Analysis.h1Tilde Ω).sub_mem ht_u ht_v
  have hsub_val : (yu - yv).val =
      ⟨W1p.value (u - v), value_mem_nonlocalRobinClosedForm_domain hdiff_dom⟩ := by
    rw [Analysis.FormHilbert.val_sub]
    apply SetLike.coe_eq_coe.mp
    rw [submodule_coe_sub]
    exact (w1p_value_sub u v).symm
  rw [Analysis.FormHilbert.norm_sq_eq_formNormSq, Analysis.ClosedSymmetricForm.formNormSq_def,
    hsub_val, nonlocalRobinClosedForm_apply_diag_w1p hsym hadm hdiff_dom ht_diff]
  obtain ⟨hk, ht⟩ := rqcBoundaryTrace_sub_ae hsym hadm ⟨u, ht_u⟩ ⟨v, ht_v⟩
  have hmk : (⟨u - v, ht_diff⟩ : Analysis.h1Tilde Ω) = ⟨u, ht_u⟩ - ⟨v, ht_v⟩ :=
    SetLike.coe_eq_coe.mp rfl
  have hk' : ∫ z, (rqcBoundaryTrace Ω ⟨u - v, ht_diff⟩ z) ^ 2 ∂κ =
      ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z - rqcBoundaryTrace Ω ⟨v, ht_v⟩ z) ^ 2 ∂κ :=
    integral_congr_ae (hk.mono fun z hz ↦ by dsimp only; rw [hmk, hz, Pi.sub_apply])
  have ht' : ∫ q, (rqcJump Ω ⟨u - v, ht_diff⟩ q) ^ 2 ∂θ =
      ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q - rqcJump Ω ⟨v, ht_v⟩ q) ^ 2 ∂θ :=
    integral_congr_ae (ht.mono fun q hq ↦ by dsimp only; rw [hmk, hq, Pi.sub_apply])
  rw [hk', ht']
  change ‖W1p.gradient (u - v)‖ ^ 2 + _ + _ + ‖W1p.value (u - v)‖ ^ 2 = _
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; ring

private lemma abs_clamp_nat_le (t : ℝ) (M : ℕ) :
    |min (max t (-(M : ℝ))) (M : ℝ)| ≤ (M : ℝ) :=
  abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) M]),
    min_le_right _ _⟩

private lemma stage1_clamp_approx {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} [IsFiniteMeasure κ] [IsFiniteMeasure θ]
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    {u : W1p volume Ω 2} (hu_dom : u ∈ closedDomainW1p Ω κ θ hsym hadm) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ),
      let u_M : W1p volume Ω 2 :=
        TauCeti.W1p.clamp (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M) u
      ∃ huM_dom : u_M ∈ closedDomainW1p Ω κ θ hsym hadm,
        let a := nonlocalRobinClosedForm Ω κ θ hsym hadm
        let yu : Analysis.FormHilbert a :=
          ⟨⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_dom⟩⟩
        let y_M : Analysis.FormHilbert a :=
          ⟨⟨W1p.value u_M, value_mem_nonlocalRobinClosedForm_domain huM_dom⟩⟩
        ‖yu - y_M‖ < ε := by
  obtain ⟨ht_u, hku, htu⟩ := mem_closedDomainW1p_iff.mp hu_dom
  let u_M (M : ℕ) : W1p volume Ω 2 :=
    TauCeti.W1p.clamp (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M) u
  have ht_M (M : ℕ) : u_M M ∈ Analysis.h1Tilde Ω :=
    Analysis.clamp_mem_h1Tilde (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M) ht_u
  have huM_dom (M : ℕ) : u_M M ∈ closedDomainW1p Ω κ θ hsym hadm := by
    obtain ⟨hk_ae, ht_ae⟩ := rqcBoundaryTrace_clamp_ae hsym hadm
      (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M) ⟨u, ht_u⟩
    have h1 : MemLp (fun z ↦ min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) (-(M : ℝ))) (M : ℝ)) 2 κ :=
      MemLp.of_bound (((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).max measurable_const).min
        measurable_const).aestronglyMeasurable (M : ℝ) (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]; exact abs_clamp_nat_le _ M)
    have h2 : MemLp (fun q : OffDiagBoundary Ω ↦
        min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.1) (-(M : ℝ))) (M : ℝ) -
          min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.2) (-(M : ℝ))) (M : ℝ)) 2 θ :=
      MemLp.of_bound
        ((((((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).comp
          (measurable_fst.comp measurable_subtype_coe)).max measurable_const).min
            measurable_const).sub
          ((((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).comp
            (measurable_snd.comp measurable_subtype_coe)).max measurable_const).min
              measurable_const))).aestronglyMeasurable (2 * (M : ℝ))
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs]
          have hb1 := abs_clamp_nat_le (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.1) M
          have hb2 := abs_clamp_nat_le (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.2) M
          exact (abs_sub _ _).trans (by linarith))
    exact mem_closedDomainW1p_iff.mpr ⟨ht_M M, h1.ae_eq hk_ae.symm, h2.ae_eq ht_ae.symm⟩
  let a := nonlocalRobinClosedForm Ω κ θ hsym hadm
  let yu : Analysis.FormHilbert a :=
    ⟨⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_dom⟩⟩
  let y_M (M : ℕ) : Analysis.FormHilbert a :=
    ⟨⟨W1p.value (u_M M), value_mem_nonlocalRobinClosedForm_domain (huM_dom M)⟩⟩
  have hclamp_tend_id (t : ℝ) :
      Tendsto (fun M : ℕ ↦ min (max t (-(M : ℝ))) (M : ℝ)) atTop (𝓝 t) := by
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    have hlt : |t| < (M : ℝ) := hN.trans_le (Nat.cast_le.mpr hM)
    rw [abs_lt] at hlt
    rw [max_eq_left hlt.1.le, min_eq_left hlt.2.le]
  have hw1p_0 : Tendsto (fun M ↦ ‖u - u_M M‖ ^ 2) atTop (𝓝 0) := by
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp
      (TauCeti.W1p.tendsto_clamp_nat_atTop (by norm_num) u)).pow 2
    rw [zero_pow two_ne_zero] at ht
    exact ht.congr fun M ↦ norm_sub_rev (u_M M) u ▸ rfl
  have hk_0 : Tendsto (fun M ↦
      ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z - rqcBoundaryTrace Ω ⟨u_M M, ht_M M⟩ z) ^ 2 ∂κ)
      atTop (𝓝 0) := by
    have hcongr (M : ℕ) :
        ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z - rqcBoundaryTrace Ω ⟨u_M M, ht_M M⟩ z) ^ 2 ∂κ =
          ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z -
            min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) (-(M : ℝ))) (M : ℝ)) ^ 2 ∂κ := by
      obtain ⟨hk_ae, _⟩ := rqcBoundaryTrace_clamp_ae hsym hadm
        (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M) ⟨u, ht_u⟩
      exact integral_congr_ae (hk_ae.mono fun z hz ↦ by dsimp only; rw [hz])
    simp_rw [hcongr]
    have h0 : ∫ _ : Boundary Ω, (0 : ℝ) ∂κ = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ 4 * (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2)
      (fun M ↦ (((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).sub
        (((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).max measurable_const).min
          measurable_const)).pow_const 2).aestronglyMeasurable)
      (hku.integrable_sq.const_mul 4)
      (fun M ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle := abs_clamp_sub_clamp_le (-(M : ℝ)) (M : ℝ) (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) 0
      simp only [max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) M)),
        min_eq_left (Nat.cast_nonneg (α := ℝ) M), sub_zero] at hle
      have htri : |rqcBoundaryTrace Ω ⟨u, ht_u⟩ z -
          min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) (-(M : ℝ))) (M : ℝ)| ≤
          2 * |rqcBoundaryTrace Ω ⟨u, ht_u⟩ z| :=
        (abs_sub _ _).trans (by linarith)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
      rwa [sq_abs, mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    · have h := ((tendsto_const_nhds (x := rqcBoundaryTrace Ω ⟨u, ht_u⟩ z)).sub
        (hclamp_tend_id (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z))).pow 2
      rwa [sub_self, zero_pow two_ne_zero] at h
  have ht_0 : Tendsto (fun M ↦
      ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q - rqcJump Ω ⟨u_M M, ht_M M⟩ q) ^ 2 ∂θ) atTop (𝓝 0) := by
    have hcongr (M : ℕ) :
        ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q - rqcJump Ω ⟨u_M M, ht_M M⟩ q) ^ 2 ∂θ =
          ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q -
            (min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.1) (-(M : ℝ))) (M : ℝ) -
              min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.2) (-(M : ℝ))) (M : ℝ))) ^ 2 ∂θ := by
      obtain ⟨_, ht_ae⟩ := rqcBoundaryTrace_clamp_ae hsym hadm
        (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M) ⟨u, ht_u⟩
      exact integral_congr_ae (ht_ae.mono fun q hq ↦ by dsimp only; rw [hq])
    simp_rw [hcongr]
    have h0 : ∫ _ : OffDiagBoundary Ω, (0 : ℝ) ∂θ = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence
      (fun q ↦ 4 * (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2)
      (fun M ↦ (((measurable_rqcJump Ω ⟨u, ht_u⟩).sub
        (((((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).comp
          (measurable_fst.comp measurable_subtype_coe)).max measurable_const).min
            measurable_const).sub
          ((((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).comp
            (measurable_snd.comp measurable_subtype_coe)).max measurable_const).min
              measurable_const))).pow_const 2).aestronglyMeasurable)
      (htu.integrable_sq.const_mul 4)
      (fun M ↦ Eventually.of_forall fun q ↦ ?_)
      (Eventually.of_forall fun q ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle := abs_clamp_sub_clamp_le (-(M : ℝ)) (M : ℝ)
        (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.1) (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.2)
      rw [← rqcJump_apply] at hle
      have htri : |rqcJump Ω ⟨u, ht_u⟩ q -
          (min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.1) (-(M : ℝ))) (M : ℝ) -
            min (max (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.2) (-(M : ℝ))) (M : ℝ))| ≤
          2 * |rqcJump Ω ⟨u, ht_u⟩ q| :=
        (abs_sub _ _).trans (by linarith)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
      rwa [sq_abs, mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    · have hsub_lim := (hclamp_tend_id (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.1)).sub
        (hclamp_tend_id (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.2))
      rw [← rqcJump_apply] at hsub_lim
      have h := ((tendsto_const_nhds (x := rqcJump Ω ⟨u, ht_u⟩ q)).sub hsub_lim).pow 2
      rwa [sub_self, zero_pow two_ne_zero] at h
  have hsum : Tendsto (fun M ↦ ‖yu - y_M M‖ ^ 2) atTop (𝓝 0) := by
    have h0 := (hw1p_0.add hk_0).add ht_0
    simp only [add_zero] at h0
    exact h0.congr fun M ↦ (formHilbert_dist_sq_w1p hsym hadm hu_dom (huM_dom M) ht_u (ht_M M)).symm
  obtain ⟨M, hM_lt⟩ := (hsum.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  exact ⟨M, huM_dom M, by nlinarith [norm_nonneg (yu - y_M M)]⟩

private lemma stage2_contCompact_approx {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)} [IsFiniteMeasure κ]
    [IsFiniteMeasure θ] (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    {u : W1p volume Ω 2} (ht_u : u ∈ Analysis.h1Tilde Ω) (M : ℕ)
    (huM_dom : TauCeti.W1p.clamp (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg M))
      (Nat.cast_nonneg M) u ∈ closedDomainW1p Ω κ θ hsym hadm)
    {ε : ℝ} (hε : 0 < ε) :
    let a := nonlocalRobinClosedForm Ω κ θ hsym hadm
    let u_M := TauCeti.W1p.clamp (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg M))
      (Nat.cast_nonneg M) u
    let y_M : Analysis.FormHilbert a :=
      ⟨⟨W1p.value u_M, value_mem_nonlocalRobinClosedForm_domain huM_dom⟩⟩
    ∃ x : Analysis.FormHilbert a, (x.val : L2Omega Ω) ∈ preDomain Ω κ θ ∧ ‖y_M - x‖ < ε := by
  intro a u_M y_M
  have ht_M : u_M ∈ Analysis.h1Tilde Ω :=
    Analysis.clamp_mem_h1Tilde (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M) ht_u
  obtain ⟨v_seq, hv_mem, hv_tend⟩ :=
    mem_closure_iff_seq_limit.mp (Analysis.mem_h1Tilde_iff.mp ht_u)
  let v_cc (k : ℕ) : Analysis.h1ContCompact Ω := ⟨v_seq k, hv_mem k⟩
  let w_seq (k : ℕ) : W1p volume Ω 2 :=
    TauCeti.W1p.clamp (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M)
      (v_cc k : W1p volume Ω 2)
  have hw_cc (k : ℕ) : w_seq k ∈ Analysis.h1ContCompact Ω :=
    Analysis.clamp_mem_h1ContCompact (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M)
      (v_cc k).2
  have hw_pre (k : ℕ) : w_seq k ∈ preDomainW1p Ω κ θ :=
    h1ContCompact_mem_preDomainW1p_of_finite hΩ κ θ (hw_cc k)
  have hw_tend : Tendsto w_seq atTop (𝓝 u_M) :=
    ((TauCeti.W1p.continuous_clamp (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg M))
      (Nat.cast_nonneg M)).tendsto u).comp hv_tend
  let wt (k : ℕ) : Analysis.h1Tilde Ω :=
    ⟨w_seq k, Analysis.h1ContCompact_le_h1Tilde Ω (hw_cc k)⟩
  obtain ⟨φ, hφ, hrqe⟩ := Analysis.exists_subseq_tendsto_rqe (u := wt) (u₀ := ⟨u_M, ht_M⟩)
    (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hw_tend)
  obtain ⟨hk_lim, _, hth_lim⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm
    (measurableSet_not_tendsto_rqcRep (fun j ↦ wt (φ j)) ⟨u_M, ht_M⟩) hrqe
  have hw_dom (k : ℕ) : w_seq k ∈ closedDomainW1p Ω κ θ hsym hadm := by
    obtain ⟨w', hw', hweq⟩ := mem_closedDomain_iff.mp
      (preDomain_le_closedDomain hsym hadm (value_mem_preDomain (hw_pre k)))
    exact TauCeti.W1p.ext_value hweq ▸ hw'
  have hwt_bdd (k : ℕ) : (∀ᵐ z ∂κ, |rqcBoundaryTrace Ω (wt k) z| ≤ (M : ℝ)) ∧
      (∀ᵐ q ∂θ, |rqcJump Ω (wt k) q| ≤ 2 * (M : ℝ)) := by
    have hmeas_eq : MeasurableSet {z : Boundary Ω |
        ¬ ∀ hx : z.1 ∈ frontier (Ω : Set E),
          Analysis.rqcRep Ω (wt k) z.1 = contBoundaryTrace Ω ⟨w_seq k, hw_cc k⟩ ⟨z.1, hx⟩} := by
      have heq : {z : Boundary Ω | ¬ ∀ hx : z.1 ∈ frontier (Ω : Set E),
          Analysis.rqcRep Ω (wt k) z.1 = contBoundaryTrace Ω ⟨w_seq k, hw_cc k⟩ ⟨z.1, hx⟩} =
          {z : Boundary Ω | rqcBoundaryTrace Ω (wt k) z ≠
            contBoundaryTrace Ω ⟨w_seq k, hw_cc k⟩ z} := by ext z; simp
      rw [heq]
      exact (measurableSet_eq_fun (measurable_rqcBoundaryTrace Ω (wt k))
        (measurable_contBoundaryTrace Ω ⟨w_seq k, hw_cc k⟩)).compl
    obtain ⟨hk_c, _, ht_c⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm hmeas_eq
      (rqcBoundaryTrace_eq_cont_rqe ⟨w_seq k, hw_cc k⟩)
    refine ⟨hk_c.mono fun z hz ↦ ?_, ht_c.mono fun q ⟨h1, h2⟩ ↦ ?_⟩
    · rw [rqcBoundaryTrace_apply, hz z.2, contBoundaryTrace_apply]
      dsimp only [w_seq]; rw [Analysis.contCompactRep_clamp]
      exact abs_clamp_nat_le _ M
    · rw [rqcJump_apply, rqcBoundaryTrace_apply, rqcBoundaryTrace_apply, h1 q.1.1.2, h2 q.1.2.2,
        contBoundaryTrace_apply, contBoundaryTrace_apply]
      dsimp only [w_seq]; rw [Analysis.contCompactRep_clamp, Analysis.contCompactRep_clamp]
      have hb1 := abs_clamp_nat_le
        (Analysis.contCompactRep Ω (v_cc k) ⟨q.1.1.1, frontier_subset_closure q.1.1.2⟩) M
      have hb2 := abs_clamp_nat_le
        (Analysis.contCompactRep Ω (v_cc k) ⟨q.1.2.1, frontier_subset_closure q.1.2.2⟩) M
      exact (abs_sub _ _).trans (by linarith)
  obtain ⟨hk_uM_ae, ht_uM_ae⟩ := rqcBoundaryTrace_clamp_ae hsym hadm
    (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M) ⟨u, ht_u⟩
  have huM_bdd_k : ∀ᵐ z ∂κ, |rqcBoundaryTrace Ω ⟨u_M, ht_M⟩ z| ≤ (M : ℝ) :=
    hk_uM_ae.mono fun z hz ↦ by rw [hz]; exact abs_clamp_nat_le _ M
  have huM_bdd_t : ∀ᵐ q ∂θ, |rqcJump Ω ⟨u_M, ht_M⟩ q| ≤ 2 * (M : ℝ) :=
    ht_uM_ae.mono fun q hq ↦ by
      rw [hq]
      have hb1 := abs_clamp_nat_le (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.1) M
      have hb2 := abs_clamp_nat_le (rqcBoundaryTrace Ω ⟨u, ht_u⟩ q.1.2) M
      exact (abs_sub _ _).trans (by linarith)
  let x_seq (j : ℕ) : Analysis.FormHilbert a :=
    ⟨⟨W1p.value (w_seq (φ j)), value_mem_nonlocalRobinClosedForm_domain (hw_dom (φ j))⟩⟩
  have hx_tend : Tendsto (fun j ↦ ‖y_M - x_seq j‖ ^ 2) atTop (𝓝 0) := by
    have hw_sub_0 : Tendsto (fun j ↦ ‖u_M - w_seq (φ j)‖ ^ 2) atTop (𝓝 0) := by
      have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (hw_tend.comp hφ.tendsto_atTop)).pow 2
      rw [zero_pow two_ne_zero] at ht
      exact ht.congr fun j ↦ norm_sub_rev (w_seq (φ j)) u_M ▸ rfl
    have hk_sub_0 : Tendsto (fun j ↦
        ∫ z, (rqcBoundaryTrace Ω ⟨u_M, ht_M⟩ z - rqcBoundaryTrace Ω (wt (φ j)) z) ^ 2 ∂κ)
        atTop (𝓝 0) := by
      have h0 : ∫ _ : Boundary Ω, (0 : ℝ) ∂κ = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * (M : ℝ)) ^ 2)
        (fun j ↦ (((measurable_rqcBoundaryTrace Ω ⟨u_M, ht_M⟩).sub
          (measurable_rqcBoundaryTrace Ω (wt (φ j)))).pow_const 2).aestronglyMeasurable)
        (integrable_const _)
        (fun j ↦ (huM_bdd_k.and (hwt_bdd (φ j)).1).mono fun z ⟨h1, h2⟩ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2)
        (hk_lim.mono fun z hz ↦ by
          simp only [rqcBoundaryTrace_apply]
          have h := ((tendsto_const_nhds (x := Analysis.rqcRep Ω ⟨u_M, ht_M⟩ z.1)).sub hz).pow 2
          rwa [sub_self, zero_pow two_ne_zero] at h)
    have ht_sub_0 : Tendsto (fun j ↦
        ∫ q, (rqcJump Ω ⟨u_M, ht_M⟩ q - rqcJump Ω (wt (φ j)) q) ^ 2 ∂θ) atTop (𝓝 0) := by
      have h0 : ∫ _ : OffDiagBoundary Ω, (0 : ℝ) ∂θ = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 * (M : ℝ)) ^ 2)
        (fun j ↦ (((measurable_rqcJump Ω ⟨u_M, ht_M⟩).sub
          (measurable_rqcJump Ω (wt (φ j)))).pow_const 2).aestronglyMeasurable)
        (integrable_const _)
        (fun j ↦ (huM_bdd_t.and (hwt_bdd (φ j)).2).mono fun q ⟨h1, h2⟩ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2)
        (hth_lim.mono fun q ⟨h1, h2⟩ ↦ by
          simp only [rqcJump_apply, rqcBoundaryTrace_apply]
          have h := ((tendsto_const_nhds
            (x := Analysis.rqcRep Ω ⟨u_M, ht_M⟩ q.1.1.1 -
              Analysis.rqcRep Ω ⟨u_M, ht_M⟩ q.1.2.1)).sub (h1.sub h2)).pow 2
          rwa [sub_self, zero_pow two_ne_zero] at h)
    have hsum := (hw_sub_0.add hk_sub_0).add ht_sub_0
    simp only [add_zero] at hsum
    exact hsum.congr fun j ↦
      (formHilbert_dist_sq_w1p hsym hadm huM_dom (hw_dom (φ j)) ht_M (wt (φ j)).2).symm
  obtain ⟨j, hj_lt⟩ := (hx_tend.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  exact ⟨x_seq j, value_mem_preDomain (hw_pre (φ j)), by nlinarith [norm_nonneg (y_M - x_seq j)]⟩

/-- Density of `preDomain Ω κ θ` inside `FormHilbert (nonlocalRobinClosedForm Ω κ θ hsym hadm)` on a
bounded open set $\Omega$ for locally finite admissible $(\kappa, \theta)$ (`main.tex:660, 664`). -/
theorem dense_preDomain_in_formHilbert {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)}
    [IsLocallyFiniteMeasure κ] [IsLocallyFiniteMeasure (hatTheta θ)]
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ) :
    Dense {y : Analysis.FormHilbert (nonlocalRobinClosedForm Ω κ θ hsym hadm) |
      (y.val : L2Omega Ω) ∈ preDomain Ω κ θ} := by
  have : CompactSpace (Boundary Ω) := compactSpace_boundary hΩ
  have : IsFiniteMeasure κ := inferInstance
  have : IsFiniteMeasure (hatTheta θ) := inferInstance
  have : IsFiniteMeasure θ := (isFiniteMeasure_hatTheta_iff θ).mp inferInstance
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hy_mem : (y.val : L2Omega Ω) ∈ closedDomain Ω κ θ hsym hadm := by
    rw [← nonlocalRobinClosedForm_domain κ θ hsym hadm]; exact y.val.2
  obtain ⟨u, hu_dom, huy⟩ := mem_closedDomain_iff.mp hy_mem
  obtain ⟨ht_u, _, _⟩ := mem_closedDomainW1p_iff.mp hu_dom
  have hy_eq : y = ⟨⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_dom⟩⟩ :=
    Analysis.FormHilbert.ext (Subtype.ext huy.symm)
  obtain ⟨M, huM_dom, hy_yM⟩ := stage1_clamp_approx hsym hadm hu_dom (half_pos hε)
  obtain ⟨x, hx_pre, hyM_x⟩ := stage2_contCompact_approx hΩ hsym hadm ht_u M huM_dom (half_pos hε)
  refine ⟨x, hx_pre, ?_⟩
  rw [dist_eq_norm, hy_eq]
  calc ‖(⟨⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_dom⟩⟩ :
        Analysis.FormHilbert (nonlocalRobinClosedForm Ω κ θ hsym hadm)) - x‖
      ≤ _ + _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hy_yM hyM_x
    _ = ε := add_halves ε

/-- Theorem 3.7 (`main.tex:429–440`, sharp form-closure characterization): on a bounded open set
$\Omega$, for any Borel measure $\kappa$ on $\partial\Omega$ and symmetric Borel measure $\theta$ on
$(\partial\Omega \times \partial\Omega) \setminus d$ such that $\kappa$ and $\hat{\theta}$ are
locally finite on $\partial\Omega$ (`[IsLocallyFiniteMeasure κ]`,
`[IsLocallyFiniteMeasure (hatTheta θ)]`) and `IsAdmissiblePair κ θ` holds, the form closure of
$(\mathcal{E}_{\kappa,\theta}, E)$ equals `nonlocalRobinClosedForm Ω κ θ hsym hadm` (with jump
coefficient $1$ matching `main.tex:251`). -/
theorem theorem_3_7_closure_eq_nonlocalRobinClosedForm {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    [IsLocallyFiniteMeasure κ] [IsLocallyFiniteMeasure (hatTheta θ)]
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ) :
    Analysis.closureForm (dense_preDomain Ω κ θ) (isClosableForm_of_isAdmissiblePair hsym hadm) =
      nonlocalRobinClosedForm Ω κ θ hsym hadm :=
  (Analysis.eq_closureForm_of_dense (dense_preDomain Ω κ θ)
    (isClosableForm_of_isAdmissiblePair hsym hadm)
    (nonlocalRobinClosedForm Ω κ θ hsym hadm)
    (preDomain_le_nonlocalRobinClosedForm_domain hsym hadm)
    (nonlocalRobinClosedForm_extends_preForm hsym hadm)
    (dense_preDomain_in_formHilbert hΩ hsym hadm)).symm

end ClosureCharacterization

end Papers.arxiv_2105_05169

end
