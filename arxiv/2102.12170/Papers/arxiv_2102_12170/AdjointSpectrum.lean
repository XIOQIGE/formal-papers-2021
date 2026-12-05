module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amouch, Otmane Benchiheb, "On
   super-recurrent operators", arXiv:2102.12170v1, https://arxiv.org/abs/2102.12170v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Banach
public import Papers.arxiv_2102_12170.Properties

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Adjoint Point Spectrum, Eigenvector Span, and Invariant Hyperplanes

This module formalizes the adjoint point spectrum and invariant hyperplane results of Section 4 of
Amouch–Benchiheb (`arXiv:2102.12170v1`):

- **Adjoint point spectrum (Theorem 4.2)**: if $T \in \mathcal{B}(X)$ is super-recurrent on a
  complex Banach space, then there exists $R > 0$ such that $\sigma_p(T^*) \subseteq
  \{z \in \mathbb{C} : |z| = R\}$; in particular, $T - \lambda I$ has dense range whenever
  $|\lambda| \neq R$.
- **Sufficient eigenvector criterion**: if the linear span of eigenvectors of $T$ whose
  eigenvalues lie on a circle $\{|\lambda| = R\}$ ($R > 0$) is dense in $X$, then $T$ is
  super-recurrent.
- **Diagonal operators on $\ell^2(\mathbb{N})$**: a diagonal operator $T(x_n) = (d_n x_n)$ with
  $|d_n| = R > 0$ is super-recurrent and has infinitely many adjoint eigenvalues when $d$ is
  injective.
- **Invariant hyperplane closure & partial cases (L671–710)**: for $T$ super-recurrent and
  $\mu \in \sigma_p(T^*)$ with $\ker x^* \neq \{0\}$, $T_0 := \mu^{-1} T|_{\ker x^*}$ satisfies
  $(\mu^{-1} T)u - u \in \overline{\mathrm{range}(T_0 - I)}$ for $x^*(u) = 1$, and $T_0$ is
  recurrent whenever $T_0 - I$ has dense range or $(\mu^{-1} T)u - u \in \mathrm{range}(T_0 - I)$.
  See `Papers/arxiv-2102.12170/HyperplaneRecurrence.lean` for the unconditional
  finite-dimensional, multiplicity-one, and separable complex Banach-space hyperplane theorems, and
  `Papers/arxiv-2102.12170/HyperplaneCounterexample.lean` for a counterexample showing recurrence
  can fail on $\ker x_0^*$ for an arbitrarily chosen adjoint eigenvector $x_0^*$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.12170v1`), Section 4:
- Theorem 4.2 (L629–653): `adjointPointSpectrum`,
  `IsSuperRecurrent.exists_adjointPointSpectrum_subset_sphere`,
  `IsSuperRecurrent.denseRange_sub_smul_id_of_notMem_sphere`,
  `IsSuperRecurrent.exists_sphere_adjointPointSpectrum_and_denseRange`.
- Remark (L655–663): `diagLpCLM`, `isSuperRecurrent_diagLpCLM`,
  `infinite_adjointPointSpectrum_diagLpCLM`.
- Theorem (L671–710, closure membership & dense/closed-range cases):
  `IsSuperRecurrent.mem_closure_range_sub_id_of_adjoint_eigenvector`,
  `IsSuperRecurrent.isRecurrentOperator_restrict_of_denseRange_or_mem_range`, with shared
  invariant-kernel helper `ker_restrict_invariant`.
- Proposition (L715–732): `IsSuperRecurrent.of_dense_span_eigenvectors_sphere`.
-/

public section

open Filter Set Topology
open scoped Topology ENNReal

namespace Papers.arxiv_2102_12170

section Helpers

private lemma isSuperRecurrentVector_smul_vec {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousConstSMul ℂ X] {T : X →L[ℂ] X} {x : X}
    (hx : IsSuperRecurrentVector T x) {a : ℂ} (ha : a ≠ 0) :
    IsSuperRecurrentVector T (a • x) := by
  obtain ⟨hx0, k, c, hmono, hk1, hlim⟩ := isSuperRecurrentVector_iff.mp hx
  refine isSuperRecurrentVector_iff.mpr ⟨smul_ne_zero ha hx0, k, c, hmono, hk1, ?_⟩
  have heq : (fun n : ℕ ↦ c n • (T ^ k n) (a • x)) = fun n : ℕ ↦ a • (c n • (T ^ k n) x) := by
    ext n; rw [map_smul, smul_comm]
  rw [heq]; exact hlim.const_smul a

/-- Separating continuous linear functional outside a closed submodule via Hahn–Banach. -/
lemma exists_dual_not_mem_of_notMem_closed {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (M : Submodule ℂ X) (hM : IsClosed (M : Set X)) {x₀ : X} (hx₀ : x₀ ∉ M) :
    ∃ φ : StrongDual ℂ X, φ x₀ ≠ 0 ∧ ∀ y ∈ M, φ y = 0 := by
  have : IsClosed (M : Set X) := hM
  have hq_ne : (Submodule.Quotient.mk x₀ : X ⧸ M) ≠ 0 :=
    fun h0 ↦ hx₀ ((Submodule.Quotient.mk_eq_zero M).mp h0)
  have hnorm_ne : ‖(Submodule.Quotient.mk x₀ : X ⧸ M)‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
  obtain ⟨g, _, hg_eq⟩ := exists_dual_vector ℂ (Submodule.Quotient.mk x₀ : X ⧸ M) hnorm_ne
  let mkL : X →L[ℂ] (X ⧸ M) := M.mkQ.mkContinuous 1 fun x ↦ by
    simpa using Submodule.Quotient.norm_mk_le M x
  exact ⟨g.comp mkL, by simp [mkL, hg_eq, hnorm_ne],
    fun y hy ↦ by simp [mkL, (Submodule.Quotient.mk_eq_zero M).mpr hy]⟩

end Helpers

section AdjointPointSpectrum

/-- The **adjoint point spectrum** $\sigma_p(T^*)$ of a bounded linear operator
$T : X \to_L[\mathbb{C}] X$, consisting of all $\mu \in \mathbb{C}$ admitting a nonzero
continuous linear functional $\varphi \in X^*$ with $T^* \varphi = \mu \varphi$
(i.e., $\varphi \circ T = \mu \varphi$). -/
@[expose] def adjointPointSpectrum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ∃ φ : StrongDual ℂ X, φ ≠ 0 ∧ φ.comp T = μ • φ}

/-- Definitional equality for `adjointPointSpectrum`. -/
theorem adjointPointSpectrum_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    adjointPointSpectrum T = {μ : ℂ | ∃ φ : StrongDual ℂ X, φ ≠ 0 ∧ φ.comp T = μ • φ} :=
  rfl

/-- Membership characterization for `adjointPointSpectrum`. -/
@[simp]
theorem mem_adjointPointSpectrum_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ adjointPointSpectrum T ↔ ∃ φ : StrongDual ℂ X, φ ≠ 0 ∧ φ.comp T = μ • φ :=
  Iff.rfl

/-- Zero cannot belong to the adjoint point spectrum of a super-recurrent operator. -/
lemma zero_notMem_adjointPointSpectrum {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) :
    (0 : ℂ) ∉ adjointPointSpectrum T := by
  rintro ⟨φ, hφ0, hφ_eig⟩
  have hdense : DenseRange T := hT.denseRange
  have hsub : Set.range T ⊆ {x : X | φ x = 0} := by
    rintro _ ⟨x, rfl⟩; simpa using DFunLike.congr_fun hφ_eig x
  have huniv : ({x : X | φ x = 0} : Set X) = Set.univ := Subset.antisymm (subset_univ _) <| by
    rw [← hdense.closure_eq]
    exact (isClosed_eq φ.continuous continuous_const).closure_subset_iff.mpr hsub
  apply hφ0; ext x; change x ∈ ({x : X | φ x = 0} : Set X); rw [huniv]; trivial

/-- **Theorem 4.2 (Part 1)**: if $T \in \mathcal{B}(X)$ is super-recurrent on a complex
Banach space, then there exists $R > 0$ such that $\sigma_p(T^*) \subseteq \{z \in \mathbb{C} :
|z| = R\}$. -/
theorem IsSuperRecurrent.exists_adjointPointSpectrum_subset_sphere
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) :
    ∃ R : ℝ, 0 < R ∧ adjointPointSpectrum T ⊆ Metric.sphere (0 : ℂ) R := by
  by_cases hemp : (adjointPointSpectrum T).Nonempty
  · obtain ⟨μ₀, hμ₀⟩ := hemp
    have hμ₀_ne : μ₀ ≠ 0 := fun h0 ↦ zero_notMem_adjointPointSpectrum hT (h0 ▸ hμ₀)
    refine ⟨‖μ₀‖, norm_pos_iff.mpr hμ₀_ne, fun μ hμ ↦ ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]; by_contra hne_norm
    have hpair : ∃ (μ₁ μ₂ : ℂ), μ₁ ∈ adjointPointSpectrum T ∧ μ₂ ∈ adjointPointSpectrum T ∧
        ‖μ₂‖ < ‖μ₁‖ := by
      rcases lt_or_gt_of_ne hne_norm with hlt | hgt
      · exact ⟨μ₀, μ, hμ₀, hμ, hlt⟩
      · exact ⟨μ, μ₀, hμ, hμ₀, hgt⟩
    obtain ⟨μ₁, μ₂, ⟨φ₁, hφ₁0, hφ₁_eig⟩, ⟨φ₂, hφ₂0, hφ₂_eig⟩, hlt_norm⟩ := hpair
    obtain ⟨x₁, hx₁⟩ : ∃ x₁ : X, φ₁ x₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ₁0 (ContinuousLinearMap.ext hall)
    obtain ⟨x₂, hx₂⟩ : ∃ x₂ : X, φ₂ x₂ ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ₂0 (ContinuousLinearMap.ext hall)
    have : Nontrivial X := ⟨⟨x₁, 0, fun h0 ↦ hx₁ (by simp [h0])⟩⟩
    let m : ℝ := (‖μ₂‖ + ‖μ₁‖) / 2
    have hm_gt : ‖μ₂‖ < m := by dsimp [m]; linarith
    have hm_lt : m < ‖μ₁‖ := by dsimp [m]; linarith
    have hm_pos : 0 < m := (norm_nonneg μ₂).trans_lt hm_gt
    let mc : ℂ := (m : ℂ)
    have hmc_ne : mc ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
    have hmc_norm : ‖mc‖ = m := by simp [mc, Complex.norm_real, Real.norm_of_nonneg hm_pos.le]
    let S : X →L[ℂ] X := mc⁻¹ • T
    let U₁ : Set X := {x : X | φ₁ x ≠ 0}
    let U₂ : Set X := {x : X | φ₂ x ≠ 0}
    have hU₁₂_ne : (U₁ ∩ U₂).Nonempty := by
      by_cases hx₁₂ : φ₂ x₁ ≠ 0
      · exact ⟨x₁, hx₁, hx₁₂⟩
      · push Not at hx₁₂
        by_cases hx₂₁ : φ₁ x₂ ≠ 0
        · exact ⟨x₂, hx₂₁, hx₂⟩
        · push Not at hx₂₁
          exact ⟨x₁ + x₂, by dsimp [U₁]; rw [map_add, hx₂₁, add_zero]; exact hx₁,
            by dsimp [U₂]; rw [map_add, hx₁₂, zero_add]; exact hx₂⟩
    have hS_dense : Dense (superRecurrentVectors S) :=
      (isSuperRecurrent_iff_dense_superRecurrentVectors S).mp
        ((isSuperRecurrent_smul_iff T (inv_ne_zero hmc_ne)).mpr hT)
    obtain ⟨z₀, ⟨hz₀_φ₁, hz₀_φ₂⟩, hz₀_srec⟩ :=
      hS_dense.inter_open_nonempty (U₁ ∩ U₂)
        ((isClosed_singleton.isOpen_compl.preimage φ₁.continuous).inter
          (isClosed_singleton.isOpen_compl.preimage φ₂.continuous)) hU₁₂_ne
    obtain ⟨_, k, β, hmono, _, hlim⟩ :=
      isSuperRecurrentVector_iff.mp (mem_superRecurrentVectors_iff.mp hz₀_srec)
    have hlim_pair : ∀ (φ : StrongDual ℂ X) (μ : ℂ), φ.comp T = μ • φ → φ z₀ ≠ 0 →
        Tendsto (fun j : ℕ ↦ β j * (μ / mc) ^ k j) atTop (nhds 1) := fun φ μ hφ_eig hz₀_φ ↦ by
      have hpow : ∀ j : ℕ, φ ((S ^ j) z₀) = (μ / mc) ^ j * φ z₀ := fun j ↦ by
        induction j with
        | zero => simp
        | succ i ih =>
          rw [pow_succ', mul_apply_eq_comp]
          have h1 := DFunLike.congr_fun hφ_eig ((S ^ i) z₀)
          simp only [S, ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_eq_mul] at h1 ⊢
          rw [h1, ih, pow_succ', div_eq_inv_mul]; ring
      have h1 : Tendsto (fun j : ℕ ↦ φ (β j • (S ^ k j) z₀)) atTop (nhds (φ z₀)) :=
        (φ.continuous.tendsto z₀).comp hlim
      have heq : (fun j : ℕ ↦ φ (β j • (S ^ k j) z₀)) =
          fun j : ℕ ↦ (β j * (μ / mc) ^ k j) * φ z₀ := by
        ext j; simp only [map_smul, smul_eq_mul, hpow, mul_assoc]
      rw [heq] at h1
      simpa [mul_div_cancel_right₀ _ hz₀_φ, div_self hz₀_φ] using h1.div_const (φ z₀)
    have hlim₁ := hlim_pair φ₁ μ₁ hφ₁_eig hz₀_φ₁
    have hlim₂ := hlim_pair φ₂ μ₂ hφ₂_eig hz₀_φ₂
    let q₁ : ℝ := ‖μ₁ / mc‖
    let q₂ : ℝ := ‖μ₂ / mc‖
    have hq₁_gt : 1 < q₁ := by dsimp [q₁]; rw [norm_div, hmc_norm, one_lt_div hm_pos]; exact hm_lt
    have hq₂_lt : q₂ < 1 := by dsimp [q₂]; rw [norm_div, hmc_norm, div_lt_one hm_pos]; exact hm_gt
    have hβ_zero : Tendsto (fun j : ℕ ↦ ‖β j‖) atTop (nhds 0) := by
      have hq₁_atTop : Tendsto (fun j : ℕ ↦ q₁ ^ k j) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hq₁_gt).comp hmono.tendsto_atTop
      have hprod1 : Tendsto (fun j : ℕ ↦ ‖β j‖ * q₁ ^ k j) atTop (nhds 1) := by
        simpa [norm_mul, norm_pow, q₁] using hlim₁.norm
      have heq : ∀ᶠ j : ℕ in atTop, ‖β j‖ = (‖β j‖ * q₁ ^ k j) * (q₁ ^ k j)⁻¹ := by
        filter_upwards [hq₁_atTop.eventually_gt_atTop 0] with j hj
        rw [mul_assoc, mul_inv_cancel₀ hj.ne', mul_one]
      rw [tendsto_congr' heq]; simpa using hprod1.mul (tendsto_inv_atTop_zero.comp hq₁_atTop)
    have hprod2_zero : Tendsto (fun j : ℕ ↦ ‖β j‖ * q₂ ^ k j) atTop (nhds 0) :=
      squeeze_zero (fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
        (fun j ↦ mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hq₂_lt.le)) hβ_zero
    have hprod2_one : Tendsto (fun j : ℕ ↦ ‖β j‖ * q₂ ^ k j) atTop (nhds 1) := by
      simpa [norm_mul, norm_pow, q₂] using hlim₂.norm
    exact zero_ne_one (tendsto_nhds_unique hprod2_zero hprod2_one)
  · rw [Set.not_nonempty_iff_eq_empty] at hemp; exact ⟨1, zero_lt_one, by simp [hemp]⟩

/-- **Theorem 4.2 (Part 2)**: if $\sigma_p(T^*) \subseteq \{z \in \mathbb{C} : |z| = R\}$,
then $T - \mu I$ has dense range for every $\mu \notin \{z \in \mathbb{C} : |z| = R\}$. -/
theorem IsSuperRecurrent.denseRange_sub_smul_id_of_notMem_sphere
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {R : ℝ} (hR : adjointPointSpectrum T ⊆ Metric.sphere (0 : ℂ) R)
    {μ : ℂ} (hμ : μ ∉ Metric.sphere (0 : ℂ) R) :
    DenseRange (T - μ • ContinuousLinearMap.id ℂ X) := by
  let D : X →L[ℂ] X := T - μ • ContinuousLinearMap.id ℂ X
  let M : Submodule ℂ X := (LinearMap.range D.toLinearMap).topologicalClosure
  by_contra hnot
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ hnot <| by
    rw [denseRange_iff_closure_range]; exact congrArg SetLike.coe htop
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, x₀ ∉ M := by
    by_contra hall; push Not at hall; exact hM_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨φ, hφ_x₀, hφ_M⟩ := exists_dual_not_mem_of_notMem_closed M
    (LinearMap.range D.toLinearMap).isClosed_topologicalClosure hx₀
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hφ_x₀ (by simp [h0])
  have hφ_eig : φ.comp T = μ • φ := by
    ext x
    have h0 := hφ_M (D x) (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
    simp only [D, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
      smul_eq_mul, sub_eq_zero] at h0
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, h0]
  exact hμ (hR ⟨φ, hφ_ne, hφ_eig⟩)

/-- Combined adjoint point spectrum and dense-range theorem: if $T \in \mathcal{B}(X)$ is
super-recurrent on a complex Banach space, then there exists $R > 0$ such that
$\sigma_p(T^*) \subseteq \{z \in \mathbb{C} : |z| = R\}$ and $T - \mu I$ has dense range for
every $\mu \in \mathbb{C}$ with $|\mu| \ne R$. -/
theorem IsSuperRecurrent.exists_sphere_adjointPointSpectrum_and_denseRange
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) :
    ∃ R : ℝ, 0 < R ∧ adjointPointSpectrum T ⊆ Metric.sphere (0 : ℂ) R ∧
      ∀ μ : ℂ, μ ∉ Metric.sphere (0 : ℂ) R →
        DenseRange (T - μ • ContinuousLinearMap.id ℂ X) := by
  obtain ⟨R, hR, hsub⟩ := hT.exists_adjointPointSpectrum_subset_sphere
  exact ⟨R, hR, hsub, fun _ hμ ↦ IsSuperRecurrent.denseRange_sub_smul_id_of_notMem_sphere hsub hμ⟩

end AdjointPointSpectrum

section SufficientEigenvectorsAndLpDiagonal

/-- **Proposition (L715–732)**: if $R > 0$ and the linear span of eigenvectors of $T$ with
eigenvalues on $\{z \in \mathbb{C} : |z| = R\}$ is dense in $X$, then $T$ is super-recurrent. -/
theorem IsSuperRecurrent.of_dense_span_eigenvectors_sphere
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {R : ℝ} (hR : 0 < R)
    (hdense : Dense (Submodule.span ℂ
      {x : X | ∃ μ : ℂ, ‖μ‖ = R ∧ T x = μ • x} : Set X)) :
    IsSuperRecurrent T := by
  classical
  intro U hU hUne
  obtain ⟨y, hyU, hy_span⟩ := hdense.inter_open_nonempty U hU hUne
  obtain ⟨c, hc_supp, rfl⟩ := Submodule.mem_span_set.mp hy_span
  let s : Finset X := c.support
  let μ : s → ℂ := fun i ↦ Classical.choose (hc_supp i.2)
  have hμ_spec : ∀ i : s, ‖μ i‖ = R ∧ T i.1 = μ i • i.1 :=
    fun i ↦ Classical.choose_spec (hc_supp i.2)
  let rInv : ℂ := ((R : ℂ)⁻¹)
  have hrInv_norm : ‖rInv‖ = R⁻¹ := by
    simp [rInv, Complex.norm_real, Real.norm_of_nonneg hR.le]
  let w : s → ℂ := fun i ↦ rInv * μ i
  obtain ⟨k, _, hk1, hlim⟩ := exists_strictMono_tendsto_pow_one w fun i ↦ by
    dsimp [w]; rw [norm_mul, hrInv_norm, (hμ_spec i).1, inv_mul_cancel₀ hR.ne']
  have hpow_eig : ∀ (i : s) (m : ℕ), (T ^ m) i.1 = (μ i) ^ m • i.1 := fun i m ↦ by
    induction m with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, (hμ_spec i).2, smul_smul, ← pow_succ]
  have hsum_eq : ∀ m : ℕ,
      (rInv ^ k m) • (T ^ k m) (c.sum fun x a ↦ a • x) =
        ∑ i ∈ s.attach, ((w i) ^ k m * c i.1) • i.1 := fun m ↦ by
    rw [Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hpow_eig i (k m), smul_smul, smul_smul]
    congr 1; dsimp [w]; rw [mul_pow]; ring
  have hlim_vec : Tendsto (fun m : ℕ ↦ (rInv ^ k m) • (T ^ k m) (c.sum fun x a ↦ a • x))
      atTop (nhds (c.sum fun x a ↦ a • x)) := by
    simp_rw [hsum_eq]
    rw [show (c.sum fun x a ↦ a • x) = ∑ i ∈ s.attach, c i.1 • i.1 by
      rw [Finsupp.sum, ← Finset.sum_attach]]
    induction s.attach using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_lim : Tendsto (fun m : ℕ ↦ ((w a) ^ k m * c a.1) • a.1) atTop
          (nhds (c a.1 • a.1)) := by
        simpa only [one_mul] using ((hlim a).mul_const (c a.1)).smul_const a.1
      exact ha_lim.add ih
  obtain ⟨m, hm⟩ := (hlim_vec.eventually (hU.mem_nhds hyU)).exists
  exact ⟨k m, hk1 m, rInv ^ k m, _, ⟨_, hyU, rfl⟩, hm⟩

/-- Bounded diagonal multiplication operator $T(x_n) = (d_n x_n)$ on $\ell^2(\mathbb{N})$ for a
bounded sequence $d : \mathbb{N} \to \mathbb{C}$ (Remark L655–663). -/
noncomputable def diagLpCLM (d : ℕ → ℂ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := by
  classical
  by_cases hd : BddAbove (Set.range fun n : ℕ ↦ ‖d n‖)
  · let M : ℝ := max (Classical.choose hd) 0
    have hM_nonneg : 0 ≤ M := le_max_right _ _
    have hd_le : ∀ n : ℕ, ‖d n‖ ≤ M := fun n ↦
      (Classical.choose_spec hd ⟨n, rfl⟩).trans (le_max_left _ _)
    have hp_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hp_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hmem : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, Memℓp (fun n : ℕ ↦ d n * x n) 2 := fun x ↦ by
      rw [memℓp_gen_iff hp_pos]
      refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
        ((x.2.summable hp_pos).mul_left (M ^ (2 : ℝ≥0∞).toReal))
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hd_le n) hp_pos.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    refine LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨fun n ↦ d n * x n, hmem x⟩
        map_add' := fun x y ↦ by ext n; exact mul_add (d n) (x n) (y n)
        map_smul' := fun c x ↦ by ext n; exact mul_left_comm (d n) c (x n) }
      M fun x ↦ ?_
    let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ d n * x n, hmem x⟩
    have hnorm_sq : ‖y‖ ^ (2 : ℝ) ≤ (M * ‖x‖) ^ (2 : ℝ) := by
      have h1 := lp.norm_rpow_eq_tsum hp_pos y; have h2 := lp.norm_rpow_eq_tsum hp_pos x
      rw [hp_eq] at h1 h2
      rw [h1, Real.mul_rpow hM_nonneg (norm_nonneg _), h2, ← tsum_mul_left]
      refine (by simpa [hp_eq] using y.2.summable hp_pos :
          Summable fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ)).tsum_le_tsum (fun n ↦ ?_)
        (by simpa [hp_eq] using (x.2.summable hp_pos).mul_left (M ^ (2 : ℝ)))
      change ‖d n * x n‖ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ‖x n‖ ^ (2 : ℝ)
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hd_le n) (by norm_num))
        (Real.rpow_nonneg (norm_nonneg _) _)
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg _))
      (by norm_num : (0 : ℝ) < 2)).mp hnorm_sq
  · exact 0

/-- Coordinatewise evaluation of `diagLpCLM d`. -/
@[simp]
theorem diagLpCLM_apply (d : ℕ → ℂ) (hd : BddAbove (Set.range fun n : ℕ ↦ ‖d n‖))
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    diagLpCLM d x n = d n * x n := by
  simp only [diagLpCLM, dite_eq_left_of_eq_true (eq_true hd)]; rfl

/-- **Remark (L658–661)**: on $\ell^2(\mathbb{N})$, any diagonal operator $T(x_n) = (d_n x_n)$
whose diagonal entries all have the same modulus $|d_n| = R > 0$ is super-recurrent. -/
theorem isSuperRecurrent_diagLpCLM (d : ℕ → ℂ) {R : ℝ} (hR : 0 < R)
    (hd : ∀ n : ℕ, ‖d n‖ = R) :
    IsSuperRecurrent (diagLpCLM d) := by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖d n‖) :=
    ⟨R, by rintro _ ⟨n, rfl⟩; exact (hd n).le⟩
  refine IsSuperRecurrent.of_dense_span_eigenvectors_sphere hR ?_
  let E : Set (lp (fun _ : ℕ ↦ ℂ) 2) :=
    {x | ∃ μ : ℂ, ‖μ‖ = R ∧ diagLpCLM d x = μ • x}
  have hsingle_mem : ∀ (n : ℕ) (a : ℂ),
      lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) n a ∈ Submodule.span ℂ E := by
    intro n a
    have heig : lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) n (1 : ℂ) ∈ E := by
      refine ⟨d n, hd n, ?_⟩
      ext m
      rw [diagLpCLM_apply d hbdd, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
      by_cases hmn : m = n
      · subst hmn; simp
      · simp [hmn]
    have hsmul : a • lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) n (1 : ℂ) =
        lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) n a := by
      ext m; simp [lp.single_apply, Pi.single_apply]
    rw [← hsmul]; exact Submodule.smul_mem _ a (Submodule.subset_span heig)
  rw [Metric.dense_iff]; intro x ε hε
  have hp_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hp_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hx_sum : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := by
    simpa [hp_eq] using x.2.summable hp_pos
  have htail : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖x (n + N)‖ ^ (2 : ℝ)) atTop (nhds 0) := by
    have heq : (fun N : ℕ ↦ ∑' n : ℕ, ‖x (n + N)‖ ^ (2 : ℝ)) =
        fun N : ℕ ↦ (∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)) - ∑ n ∈ Finset.range N, ‖x n‖ ^ (2 : ℝ) := by
      ext N; linarith [hx_sum.sum_add_tsum_nat_add N]
    rw [heq]
    have hsub := tendsto_const_nhds (x := ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)) |>.sub
      hx_sum.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  obtain ⟨N, hN⟩ :=
    (htail.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) ^ (2 : ℝ)))).exists
  let sN : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ∑ n ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) n (x n)
  refine ⟨sN, ?_, Submodule.sum_mem _ fun n _ ↦ hsingle_mem n (x n)⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have hdiff_coord : ∀ n : ℕ, (x - sN) n = if n < N then 0 else x n := fun n ↦ by
    simp only [sN, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply, lp.single_apply,
      Pi.single_apply]
    by_cases hn : n < N
    · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hn), Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [Ne.symm hbn]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hn))
    · rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (hn hmem), Finset.sum_eq_zero]
      · simp
      · intro b hb; simp [show n ≠ b by have := Finset.mem_range.mp hb; omega]
  have hnorm_diff : ‖x - sN‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖x (n + N)‖ ^ (2 : ℝ) := by
    have h1 := lp.norm_rpow_eq_tsum hp_pos (x - sN); rw [hp_eq] at h1; rw [h1]
    have heq_fn : (fun n : ℕ ↦ ‖(x - sN) n‖ ^ (2 : ℝ)) =
        fun n : ℕ ↦ if n < N then 0 else ‖x n‖ ^ (2 : ℝ) := by
      ext n; rw [hdiff_coord n]; split_ifs <;> simp
    rw [heq_fn]
    have hsum_ite : Summable (fun n : ℕ ↦ if n < N then (0 : ℝ) else ‖x n‖ ^ (2 : ℝ)) :=
      Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
        (fun n ↦ by by_cases h : n < N <;> simp [h]) hx_sum
    rw [← hsum_ite.sum_add_tsum_nat_add N, Finset.sum_eq_zero fun i hi ↦
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Finset.mem_range.mp hi)), zero_add]
    congr 1; ext i; exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (by omega)
  have hlt_half : ‖x - sN‖ < ε / 2 :=
    (Real.rpow_lt_rpow_iff (norm_nonneg _) (by positivity) (by norm_num : (0 : ℝ) < 2)).mp
      (hnorm_diff.trans_lt hN)
  linarith

/-- **Remark (L662)**: when $d : \mathbb{N} \to \mathbb{C}$ is injective and bounded,
$\sigma_p((T_d)^*)$ contains $\mathrm{range}(d)$ and is therefore infinite. -/
theorem infinite_adjointPointSpectrum_diagLpCLM (d : ℕ → ℂ)
    (hd : BddAbove (Set.range fun n : ℕ ↦ ‖d n‖)) (hinj : Function.Injective d) :
    (adjointPointSpectrum (diagLpCLM d)).Infinite := by
  have hsub : Set.range d ⊆ adjointPointSpectrum (diagLpCLM d) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n, ?_, ?_⟩
    · intro h0
      have h1 := DFunLike.congr_fun h0 (lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) n (1 : ℂ))
      change (lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) n (1 : ℂ)) n = 0 at h1
      simp [lp.single_apply] at h1
    · ext x; change diagLpCLM d x n = d n * x n; rw [diagLpCLM_apply d hd]
  exact (Set.infinite_range_of_injective hinj).mono hsub

end SufficientEigenvectorsAndLpDiagonal

section InvariantHyperplaneRecurrence

private lemma xStar_apply_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {μ : ℂ} {xStar : StrongDual ℂ X} (heig : xStar.comp T = μ • xStar)
    (x : X) : xStar (T x) = μ * xStar x := by
  simpa using DFunLike.congr_fun heig x

/-- Kernel invariance of $\mu^{-1} T$ for an adjoint eigenvector $x^* \circ T = \mu x^*$. -/
lemma ker_restrict_invariant {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {μ : ℂ} {xStar : StrongDual ℂ X} (heig : xStar.comp T = μ • xStar)
    (x : X) (hx : x ∈ LinearMap.ker xStar.toLinearMap) :
    (μ⁻¹ • T) x ∈ LinearMap.ker xStar.toLinearMap := by
  simp [LinearMap.mem_ker, xStar_apply_apply heig, show xStar x = 0 from hx]

/-- Affine shift vector $(\mu^{-1} T) u - u \in \ker x^*$ when $x^*(u) = 1$. -/
lemma hyperplane_aff_vec_mem_ker {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) {μ : ℂ}
    {xStar : StrongDual ℂ X} (hxStar : xStar ≠ 0) (heig : xStar.comp T = μ • xStar)
    {u : X} (hu : xStar u = 1) :
    (μ⁻¹ • T) u - u ∈ LinearMap.ker xStar.toLinearMap := by
  have hμ_ne : μ ≠ 0 := fun h0 ↦
    zero_notMem_adjointPointSpectrum hT ⟨xStar, hxStar, h0 ▸ heig⟩
  simp [LinearMap.mem_ker, xStar_apply_apply heig, hu, inv_mul_cancel₀ hμ_ne]

/-- Continuous linear projection $x \mapsto x - x^*(x) w$ onto $\ker x^*$ when $x^*(w) = 1$. -/
noncomputable def mkHyperplaneProj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (xStar : StrongDual ℂ X) (w : X) (hw : xStar w = 1) :
    X →L[ℂ] LinearMap.ker xStar.toLinearMap :=
  (ContinuousLinearMap.id ℂ X - xStar.smulRight w).codRestrict
    (LinearMap.ker xStar.toLinearMap) fun x ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_smul,
        smul_eq_mul, hw, mul_one, sub_self]

/-- Underlying vector value of `mkHyperplaneProj xStar w hw x`. -/
@[simp]
lemma mkHyperplaneProj_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (xStar : StrongDual ℂ X) (w : X) (hw : xStar w = 1) (x : X) :
    (mkHyperplaneProj xStar w hw x : X) = x - xStar x • w := by
  unfold mkHyperplaneProj
  rw [ContinuousLinearMap.coe_codRestrict_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]

/-- Left-inverse property of `mkHyperplaneProj` on affine slices $w + z$. -/
@[simp]
lemma mkHyperplaneProj_add_coe {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (xStar : StrongDual ℂ X) (w : X) (hw : xStar w = 1)
    (z : LinearMap.ker xStar.toLinearMap) :
    mkHyperplaneProj xStar w hw (w + (z : X)) = z :=
  Subtype.ext (by simp [mkHyperplaneProj, map_add, hw])

/-- Density and affine orbit return limits on the slice $u + \ker x^*$ ($x^*(u) = 1$). -/
lemma hyperplane_dense_slice_limits {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) {μ : ℂ}
    {xStar : StrongDual ℂ X} (hxStar : xStar ≠ 0) (heig : xStar.comp T = μ • xStar)
    {u : X} (hu : xStar u = 1) :
    let X₀ : Submodule ℂ X := LinearMap.ker xStar.toLinearMap
    let T₀ : X₀ →L[ℂ] X₀ := (μ⁻¹ • T).restrict (ker_restrict_invariant heig)
    let y : X₀ := ⟨(μ⁻¹ • T) u - u, hyperplane_aff_vec_mem_ker hT hxStar heig hu⟩
    let B : Set X₀ := {z : X₀ | u + (z : X) ∈ superRecurrentVectors (μ⁻¹ • T)}
    Dense B ∧ ∀ z ∈ B, ∃ (k : ℕ → ℕ),
      (∀ m : ℕ, 1 ≤ k m) ∧
      Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range (k m), (T₀ ^ j) y) + (T₀ ^ k m) z)
        atTop (nhds z) := by
  intro X₀ T₀ y B
  have hμ_ne : μ ≠ 0 := fun h0 ↦
    zero_notMem_adjointPointSpectrum hT ⟨xStar, hxStar, h0 ▸ heig⟩
  have : Nontrivial X := ⟨⟨u, 0, fun h ↦ by simp [h] at hu⟩⟩
  let S : X →L[ℂ] X := μ⁻¹ • T
  have hS : IsSuperRecurrent S := (isSuperRecurrent_smul_iff T (inv_ne_zero hμ_ne)).mpr hT
  have hxStar_S : ∀ x : X, xStar (S x) = xStar x := fun x ↦ by
    have h1 := DFunLike.congr_fun heig x
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] at h1
    simp only [S, smul_apply, map_smul, smul_eq_mul, h1, ← mul_assoc, inv_mul_cancel₀ hμ_ne,
      one_mul]
  have hxStar_pow : ∀ (n : ℕ) (x : X), xStar ((S ^ n) x) = xStar x := fun n ↦ by
    induction n with
    | zero => intro _; simp
    | succ k ih => intro x; rw [pow_succ', mul_apply_eq_comp, hxStar_S, ih]
  have hS_step : ∀ z : X₀, S (u + (z : X)) = u + ((y + T₀ z : X₀) : X) := fun z ↦ by
    simp only [S, map_add, Submodule.coe_add, y, T₀, ContinuousLinearMap.restrict_apply]; abel
  have hS_pow_affine : ∀ (n : ℕ) (z : X₀),
      (S ^ n) (u + (z : X)) =
        u + (((∑ j ∈ Finset.range n, (T₀ ^ j) y) + (T₀ ^ n) z : X₀) : X) := fun n ↦ by
    induction n with
    | zero => intro z; simp
    | succ k ih =>
      intro z; rw [pow_succ', mul_apply_eq_comp, ih, hS_step]; congr 1
      refine congrArg Subtype.val ?_
      have hpow : ∀ (j : ℕ) (w : X₀), T₀ ((T₀ ^ j) w) = (T₀ ^ (j + 1)) w := fun j w ↦ by
        rw [pow_succ', mul_apply_eq_comp]
      simp only [map_add, map_sum, Finset.sum_range_succ', hpow, pow_zero, one_apply_eq_self]; abel
  let proj : X →L[ℂ] X₀ := mkHyperplaneProj xStar u hu
  have hproj_uz : ∀ w : X₀, proj (u + (w : X)) = w := mkHyperplaneProj_add_coe xStar u hu
  refine ⟨?_, ?_⟩
  · rw [dense_iff_inter_open]; intro V hV ⟨z₁, hz₁V⟩
    let splitMap : X →L[ℂ] (ℂ × X₀) := xStar.prod proj
    let scaleAct : ℂ × X₀ → X₀ := fun p ↦ p.1⁻¹ • p.2
    have hcont_on : ContinuousOn scaleAct {p : ℂ × X₀ | p.1 ≠ 0} :=
      (continuousOn_fst.inv₀ fun _ hp ↦ hp).smul continuousOn_snd
    let U_prod : Set (ℂ × X₀) :=
      (Metric.ball (1 : ℂ) (1 / 2) ×ˢ (Set.univ : Set X₀)) ∩
        ({p : ℂ × X₀ | p.1 ≠ 0} ∩ scaleAct ⁻¹' V)
    have hU_prod_open : IsOpen U_prod := (Metric.isOpen_ball.prod isOpen_univ).inter
      (hcont_on.isOpen_inter_preimage (isClosed_singleton.isOpen_compl.preimage continuous_fst) hV)
    let W : Set X := splitMap ⁻¹' U_prod
    have hW_ne : W.Nonempty := ⟨u + (z₁ : X), by
      have hsp : splitMap (u + (z₁ : X)) = (1, z₁) :=
        Prod.ext (by simp [splitMap, map_add, hu]) (by simp [splitMap, hproj_uz])
      simp [W, U_prod, hsp, Metric.mem_ball, scaleAct, hz₁V]⟩
    obtain ⟨w, hwW, hw_srec⟩ :=
      ((isSuperRecurrent_iff_dense_superRecurrentVectors S).mp hS).inter_open_nonempty
        W (hU_prod_open.preimage splitMap.continuous) hW_ne
    have hc_ne : xStar w ≠ 0 := hwW.2.1
    let z' : X₀ := (xStar w)⁻¹ • proj w
    have hw_decomp : (xStar w)⁻¹ • w = u + (z' : X) := by
      have hp_val : (proj w : X) = w - xStar w • u := rfl
      simp only [z', Submodule.coe_smul_of_tower, hp_val, smul_sub, smul_smul,
        inv_mul_cancel₀ hc_ne, one_smul]; abel
    refine ⟨z', hwW.2.2, ?_⟩; dsimp [B]; rw [← hw_decomp]
    exact mem_superRecurrentVectors_iff.mpr
      (isSuperRecurrentVector_smul_vec (mem_superRecurrentVectors_iff.mp hw_srec)
        (inv_ne_zero hc_ne))
  · intro z hzB
    obtain ⟨_, k, c, _, hk1, hlim⟩ :=
      isSuperRecurrentVector_iff.mp (mem_superRecurrentVectors_iff.mp hzB)
    have hxz : xStar (u + (z : X)) = 1 := by simp [map_add, hu]
    have hc_lim : Tendsto c atTop (nhds 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ xStar (c m • (S ^ k m) (u + (z : X))))
          atTop (nhds (xStar (u + (z : X)))) := (xStar.continuous.tendsto (u + (z : X))).comp hlim
      rw [hxz] at h1
      rwa [show (fun m : ℕ ↦ xStar (c m • (S ^ k m) (u + (z : X)))) = c by
        ext m; simp only [map_smul, smul_eq_mul, hxStar_pow, hxz, mul_one]] at h1
    have hproj_lim : Tendsto
        (fun m : ℕ ↦ c m • ((∑ j ∈ Finset.range (k m), (T₀ ^ j) y) + (T₀ ^ k m) z))
        atTop (nhds z) := by
      have h1 : Tendsto (fun m : ℕ ↦ proj (c m • (S ^ k m) (u + (z : X))))
          atTop (nhds (proj (u + (z : X)))) := (proj.continuous.tendsto (u + (z : X))).comp hlim
      rw [hproj_uz z] at h1
      rwa [show (fun m : ℕ ↦ proj (c m • (S ^ k m) (u + (z : X)))) =
        fun m : ℕ ↦ c m • ((∑ j ∈ Finset.range (k m), (T₀ ^ j) y) + (T₀ ^ k m) z) by
          ext m; simp only [map_smul, hS_pow_affine, hproj_uz]] at h1
    refine ⟨k, hk1, (one_smul ℂ z ▸ ((by simpa using hc_lim.inv₀ one_ne_zero :
      Tendsto (fun m : ℕ ↦ (c m)⁻¹) atTop (nhds 1)).smul hproj_lim)).congr' ?_⟩
    filter_upwards [hc_lim.eventually_ne one_ne_zero] with m hm
    rw [smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- **Invariant hyperplane affine shift closure (`main.tex` L671–701)**: let $X$ be a complex
Banach space, $T \in \mathcal{B}(X)$ super-recurrent, and $\mu \in \sigma_p(T^*)$ with nonzero
adjoint eigenvector $x^* \in X^*$ ($x^* \circ T = \mu x^*$) and kernel $X_0 = \ker x^*$. Set
$T_0 := \mu^{-1} T|_{X_0}$. For any $u \in X$ with $x^*(u) = 1$, the vector
$y := (\mu^{-1} T)u - u \in X_0$ lies unconditionally in $\overline{\mathrm{range}(T_0 - I)}$.
(Note that `main.tex` L691 erroneously claims $\overline{\mathrm{range}(T_0 - I)} = X_0$; see
`id_euclidean_three_hyperplane_sub_id_not_denseRange`.) -/
theorem IsSuperRecurrent.mem_closure_range_sub_id_of_adjoint_eigenvector
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) {μ : ℂ} {xStar : StrongDual ℂ X}
    (hxStar : xStar ≠ 0) (heig : xStar.comp T = μ • xStar)
    (u : X) (hu : xStar u = 1) :
    let X₀ : Submodule ℂ X := LinearMap.ker xStar.toLinearMap
    have hX₀ : ∀ x ∈ X₀, (μ⁻¹ • T) x ∈ X₀ := fun x hx ↦ by
      simp [X₀, LinearMap.mem_ker, xStar_apply_apply heig, show xStar x = 0 from hx]
    let T₀ : X₀ →L[ℂ] X₀ := (μ⁻¹ • T).restrict hX₀
    have hy_mem : (μ⁻¹ • T) u - u ∈ X₀ := by
      have hμ_ne : μ ≠ 0 := fun h0 ↦
        zero_notMem_adjointPointSpectrum hT ⟨xStar, hxStar, h0 ▸ heig⟩
      simp [X₀, LinearMap.mem_ker, xStar_apply_apply heig, hu, inv_mul_cancel₀ hμ_ne]
    let y : X₀ := ⟨(μ⁻¹ • T) u - u, hy_mem⟩
    y ∈ closure (Set.range (T₀ - ContinuousLinearMap.id ℂ X₀)) := by
  intro X₀ hX₀ T₀ hy_mem y
  have : CompleteSpace X₀ := (isClosed_eq xStar.continuous continuous_const).completeSpace_coe
  obtain ⟨hB_dense, hB_limit⟩ := hyperplane_dense_slice_limits hT hxStar heig hu
  let D : X₀ →L[ℂ] X₀ := T₀ - ContinuousLinearMap.id ℂ X₀
  by_contra hy_not
  let M : Submodule ℂ X₀ := (LinearMap.range D.toLinearMap).topologicalClosure
  obtain ⟨kStar, hkStar_y, hkStar_M⟩ := exists_dual_not_mem_of_notMem_closed M
    (LinearMap.range D.toLinearMap).isClosed_topologicalClosure hy_not
  have hkStar_T₀ : ∀ w : X₀, kStar (T₀ w) = kStar w := fun w ↦ by
    have h0 := hkStar_M (D w) (Submodule.le_topologicalClosure _ ⟨w, rfl⟩)
    simp only [D, sub_apply, ContinuousLinearMap.id_apply, map_sub, sub_eq_zero] at h0; exact h0
  have hkStar_pow : ∀ (j : ℕ) (w : X₀), kStar ((T₀ ^ j) w) = kStar w := fun j ↦ by
    induction j with
    | zero => intro _; simp
    | succ i ih => intro w; rw [pow_succ', mul_apply_eq_comp, hkStar_T₀, ih]
  obtain ⟨z₀, _, hz₀B⟩ := hB_dense.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨k, hk1, hsum_lim⟩ := hB_limit z₀ hz₀B
  have h1 : Tendsto (fun m : ℕ ↦ kStar ((∑ j ∈ Finset.range (k m), (T₀ ^ j) y) + (T₀ ^ k m) z₀))
      atTop (nhds (kStar z₀)) := (kStar.continuous.tendsto z₀).comp hsum_lim
  rw [show (fun m : ℕ ↦ kStar ((∑ j ∈ Finset.range (k m), (T₀ ^ j) y) + (T₀ ^ k m) z₀)) =
    fun m : ℕ ↦ (k m : ℂ) * kStar y + kStar z₀ by
      ext m; simp only [map_add, map_sum, hkStar_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]] at h1
  have h2 : Tendsto (fun m : ℕ ↦ (k m : ℂ)) atTop (nhds 0) := by
    have hsub := h1.sub_const (kStar z₀); simp only [add_sub_cancel_right, sub_self] at hsub
    simpa [mul_div_cancel_right₀ _ hkStar_y] using hsub.div_const (kStar y)
  obtain ⟨m, hm⟩ := (h2.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))).exists
  simp only [Complex.norm_natCast] at hm
  have hge : (1 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hk1 m
  linarith

/-- **Theorem (L671–710, dense-range and closed-range cases)**: under the hypotheses of
`IsSuperRecurrent.mem_closure_range_sub_id_of_adjoint_eigenvector` with nontrivial kernel
$X_0 = \ker x^*$, the restriction $T_0 := \mu^{-1} T|_{X_0}$ is recurrent on $X_0$ whenever
$T_0 - I$ has dense range or $y := (\mu^{-1} T)u - u \in \mathrm{range}(T_0 - I)$ (covering
all finite-dimensional and closed-range cases; see `HyperplaneRecurrence.lean` for the
multiplicity-one and separable complex Banach-space theorems). -/
theorem IsSuperRecurrent.isRecurrentOperator_restrict_of_denseRange_or_mem_range
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) {μ : ℂ} {xStar : StrongDual ℂ X}
    (hxStar : xStar ≠ 0) (heig : xStar.comp T = μ • xStar)
    (hker_nt : Nontrivial (LinearMap.ker xStar.toLinearMap))
    (u : X) (hu : xStar u = 1) :
    let X₀ : Submodule ℂ X := LinearMap.ker xStar.toLinearMap
    have hX₀ : ∀ x ∈ X₀, (μ⁻¹ • T) x ∈ X₀ := fun x hx ↦ by
      simp [X₀, LinearMap.mem_ker, xStar_apply_apply heig, show xStar x = 0 from hx]
    let T₀ : X₀ →L[ℂ] X₀ := (μ⁻¹ • T).restrict hX₀
    have hy_mem : (μ⁻¹ • T) u - u ∈ X₀ := by
      have hμ_ne : μ ≠ 0 := fun h0 ↦
        zero_notMem_adjointPointSpectrum hT ⟨xStar, hxStar, h0 ▸ heig⟩
      simp [X₀, LinearMap.mem_ker, xStar_apply_apply heig, hu, inv_mul_cancel₀ hμ_ne]
    let y : X₀ := ⟨(μ⁻¹ • T) u - u, hy_mem⟩
    DenseRange (T₀ - ContinuousLinearMap.id ℂ X₀) ∨
      y ∈ Set.range (T₀ - ContinuousLinearMap.id ℂ X₀) →
      IsRecurrentOperator T₀ := by
  intro X₀ hX₀ T₀ hy_mem y
  have hμ_ne : μ ≠ 0 := fun h0 ↦
    zero_notMem_adjointPointSpectrum hT ⟨xStar, hxStar, h0 ▸ heig⟩
  let S : X →L[ℂ] X := μ⁻¹ • T
  have hS : IsSuperRecurrent S := (isSuperRecurrent_smul_iff T (inv_ne_zero hμ_ne)).mpr hT
  have : CompleteSpace X₀ := (isClosed_eq xStar.continuous continuous_const).completeSpace_coe
  have : Nontrivial X := by
    obtain ⟨⟨v, _⟩, ⟨w, _⟩, hvw⟩ := hker_nt; exact ⟨⟨v, w, fun h ↦ hvw (Subtype.ext h)⟩⟩
  obtain ⟨hB_dense, hB_limit⟩ := hyperplane_dense_slice_limits hT hxStar heig hu
  let D : X₀ →L[ℂ] X₀ := T₀ - ContinuousLinearMap.id ℂ X₀
  rintro (hD_dense | ⟨v, hv⟩)
  · have hD_tel : ∀ (n : ℕ) (w : X₀), D (∑ j ∈ Finset.range n, (T₀ ^ j) w) = (T₀ ^ n) w - w :=
      fun n w ↦ by
        induction n with
        | zero => simp
        | succ i ih =>
          rw [Finset.sum_range_succ, map_add, ih]
          simp only [D, sub_apply, ContinuousLinearMap.id_apply, pow_succ', mul_apply_eq_comp]
          abel
    have hD_comm : ∀ (n : ℕ) (w : X₀), D ((T₀ ^ n) w) = (T₀ ^ n) (D w) := fun n ↦ by
      induction n with
      | zero => intro _; simp
      | succ i ih =>
        intro w; rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
        simp [D, sub_apply, ContinuousLinearMap.id_apply, map_sub]
    have hdense_im : Dense ((fun z : X₀ ↦ y + D z) '' {z : X₀ | u + (z : X) ∈
        superRecurrentVectors S}) := by
      have h1 := (Homeomorph.addLeft y).surjective.denseRange.dense_image
        (Homeomorph.addLeft y).continuous (hD_dense.dense_image D.continuous hB_dense)
      rwa [Set.image_image] at h1
    intro U₀ hU₀ hU₀ne
    obtain ⟨_, hwU₀, z, hzB, rfl⟩ := hdense_im.inter_open_nonempty U₀ hU₀ hU₀ne
    obtain ⟨k, hk1, hsum_lim⟩ := hB_limit z hzB
    have h1 : Tendsto (fun m : ℕ ↦ D ((∑ j ∈ Finset.range (k m), (T₀ ^ j) y) + (T₀ ^ k m) z))
        atTop (nhds (D z)) := (D.continuous.tendsto z).comp hsum_lim
    rw [show (fun m : ℕ ↦ D ((∑ j ∈ Finset.range (k m), (T₀ ^ j) y) + (T₀ ^ k m) z)) =
      fun m : ℕ ↦ (T₀ ^ k m) (y + D z) - y by
        ext m; simp only [map_add, hD_tel, hD_comm]; abel_nf]
      at h1
    have hlim_w : Tendsto (fun m : ℕ ↦ (T₀ ^ k m) (y + D z)) atTop (nhds (y + D z)) := by
      have h2 := h1.add_const y; simp only [sub_add_cancel] at h2; rwa [add_comm (D z) y] at h2
    obtain ⟨m, hm⟩ := (hlim_w.eventually (hU₀.mem_nhds hwU₀)).exists
    exact ⟨k m, hk1 m, (T₀ ^ k m) (y + D z), ⟨y + D z, hwU₀, rfl⟩, hm⟩
  · let u' : X := u - (v : X)
    have hu' : xStar u' = 1 := by simp [u', map_sub, hu]
    have hSu' : S u' = u' := by
      have hv_val : S (v : X) - (v : X) = S u - u := congrArg Subtype.val hv
      simp only [u', map_sub]
      calc S u - S ↑v = (S u - u) - (S ↑v - ↑v) + (u - ↑v) := by abel
        _ = u - ↑v := by rw [hv_val, sub_self, zero_add]
    have hS_pow_split : ∀ (n : ℕ) (c : ℂ) (z : X₀),
        (S ^ n) (c • u' + (z : X)) = c • u' + ((T₀ ^ n) z : X) := fun n ↦ by
      induction n with
      | zero => intro c z; simp
      | succ i ih =>
        intro c z; rw [pow_succ', mul_apply_eq_comp, ih]
        simp only [map_add, map_smul, hSu', pow_succ', mul_apply_eq_comp]; rfl
    let proj' : X →L[ℂ] X₀ := mkHyperplaneProj xStar u' hu'
    let split' : X →L[ℂ] (ℂ × X₀) := xStar.prod proj'
    have hsplit'_apply : ∀ (c : ℂ) (z : X₀), split' (c • u' + (z : X)) = (c, z) := fun c z ↦ by
      ext <;> simp [split', proj', mkHyperplaneProj, map_add, map_smul, hu']
    intro U₀ hU₀ ⟨z₀, hz₀U₀⟩
    obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hU₀ z₀ hz₀U₀
    let C : ℝ := ‖z₀‖ + r + 1
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := min (1 / 2) (r / (24 * C))
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    let W' : Set X := split' ⁻¹' (Metric.ball (1 : ℂ) δ ×ˢ Metric.ball z₀ (r / 2))
    have hW'_ne : W'.Nonempty := ⟨u' + (z₀ : X), by
      have hsp : split' (u' + (z₀ : X)) = (1, z₀) := by simpa using hsplit'_apply 1 z₀
      simp [W', hsp, Metric.mem_ball, hδ, show (0 : ℝ) < r / 2 by positivity]⟩
    obtain ⟨n, hn, lam, w₂, ⟨w₁, hw₁W', hw₁₂⟩, hw₂W'⟩ := hS W'
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).preimage split'.continuous) hW'_ne
    dsimp only at hw₁₂
    let c : ℂ := xStar w₁
    let z : X₀ := proj' w₁
    have hw₁_eq : w₁ = c • u' + (z : X) := by
      have hp : (proj' w₁ : X) = w₁ - xStar w₁ • u' := rfl; simp only [c, z, hp]; abel
    have hw₁_ball : ‖c - 1‖ < δ ∧ ‖z - z₀‖ < r / 2 := by
      simpa only [W', Set.mem_preimage, Set.mem_prod, Metric.mem_ball, dist_eq_norm,
        split', ContinuousLinearMap.prod_apply] using hw₁W'
    have hw₂_eq : w₂ = (lam * c) • u' + ((lam • (T₀ ^ n) z : X₀) : X) := by
      rw [← hw₁₂, hw₁_eq, hS_pow_split, smul_add, smul_smul, Submodule.coe_smul_of_tower]
    have hw₂_ball : ‖lam * c - 1‖ < δ ∧ ‖lam • (T₀ ^ n) z - z₀‖ < r / 2 := by
      simpa only [W', Set.mem_preimage, hw₂_eq, hsplit'_apply, Set.mem_prod, Metric.mem_ball,
        dist_eq_norm] using hw₂W'
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have h_one_sub : ∀ w : ℂ, ‖w - 1‖ < δ → 1 / 2 < ‖w‖ ∧ ‖w‖ < 3 / 2 := fun w hw ↦
      ⟨by have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one, norm_sub_rev] at this; linarith,
       by have := norm_sub_norm_le w (1 : ℂ); rw [norm_one] at this; linarith⟩
    obtain ⟨hc_low, hc_high⟩ := h_one_sub c hw₁_ball.1
    have hlamc_low : 1 / 2 < ‖lam * c‖ := (h_one_sub (lam * c) hw₂_ball.1).1
    have hlam_low : 1 / 3 < ‖lam‖ := by rw [norm_mul] at hlamc_low; nlinarith [norm_nonneg lam]
    have hlam_sub : ‖lam - 1‖ < 4 * δ := by
      have h1 : ‖lam - 1‖ * ‖c‖ ≤ ‖lam * c - 1‖ + ‖c - 1‖ := by
        rw [← norm_mul, show (lam - 1) * c = (lam * c - 1) - (c - 1) by ring]
        exact norm_sub_le _ _
      nlinarith [norm_nonneg (lam - 1), hw₁_ball.1, hw₂_ball.1]
    have hTz_bound : ‖(T₀ ^ n) z‖ < 3 * C := by
      have h1 : ‖lam‖ * ‖(T₀ ^ n) z‖ < ‖z₀‖ + r / 2 := by
        have := norm_sub_norm_le (lam • (T₀ ^ n) z) z₀; rw [norm_smul] at this
        linarith [hw₂_ball.2]
      have h2 : ‖z₀‖ + r / 2 < C := by dsimp [C]; linarith
      nlinarith [norm_nonneg ((T₀ ^ n) z)]
    have hTz_dist : ‖(T₀ ^ n) z - z₀‖ < r := by
      have hsplit_norm : ‖(T₀ ^ n) z - z₀‖ ≤
          ‖lam • (T₀ ^ n) z - z₀‖ + ‖lam - 1‖ * ‖(T₀ ^ n) z‖ := by
        have heq : (T₀ ^ n) z - z₀ = (lam • (T₀ ^ n) z - z₀) - (lam - 1) • (T₀ ^ n) z := by
          rw [sub_smul, one_smul]; abel
        rw [heq, ← norm_smul]; exact norm_sub_le _ _
      have hmul_bound : (4 * δ) * (3 * C) ≤ r / 2 := by
        have h1 : 12 * C * δ ≤ 12 * C * (r / (24 * C)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        have h2 : 12 * C * (r / (24 * C)) = r / 2 := by field_simp [hC_pos.ne']; norm_num
        linarith
      have hterm : ‖lam - 1‖ * ‖(T₀ ^ n) z‖ < (4 * δ) * (3 * C) :=
        mul_lt_mul'' hlam_sub hTz_bound (norm_nonneg _) (norm_nonneg _)
      linarith [hw₂_ball.2]
    exact ⟨n, hn, (T₀ ^ n) z,
      ⟨z, hr_ball (by rw [Metric.mem_ball, dist_eq_norm]; linarith [hw₁_ball.2]), rfl⟩,
      hr_ball (by rw [Metric.mem_ball, dist_eq_norm]; exact hTz_dist)⟩

end InvariantHyperplaneRecurrence

end Papers.arxiv_2102_12170
