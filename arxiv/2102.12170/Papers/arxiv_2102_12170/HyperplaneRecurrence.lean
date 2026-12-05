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

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Papers.arxiv_2102_12170.AdjointSpectrum

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Subsingleton
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Bases
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Metrizable.Basic

/-!
# Recurrent Vectors Equivalence and Invariant Hyperplane Theorems

This module completes the dynamical recurrence bridge of Section 1 and establishes the invariant
hyperplane theorem (Theorem 4.4, `main.tex` L671–710) unconditionally under standard Lean axioms in
every finite-dimensional space, every multiplicity-one adjoint eigenspace, and every separable
complex Banach space of dimension $> 1$:

- **Recurrent vectors density equivalence (`main.tex` L221)**:
  `isRecurrentOperator_iff_dense_recurrentSet` bridges `IsRecurrentOperator T` and
  `Dense (Dynamics.recurrentSet (⇑T))` on any complex Banach space.
- **Finite-dimensional Theorem 4.4**:
  `IsSuperRecurrent.isRecurrentOperator_restrict_of_finiteDimensional` proves that for any
  finite-dimensional complex normed space with $\dim_{\mathbb{C}} X > 1$ and any $\mu \in
  \sigma_p(T^*)$ with adjoint eigenvector $x^* \ne 0$, the restriction $\mu^{-1} T|_{\ker x^*}$ is
  recurrent.
- **Multiplicity-one Theorem 4.4**:
  `IsSuperRecurrent.denseRange_sub_id_restrict_of_eigenspace_dim_one` and
  `IsSuperRecurrent.isRecurrentOperator_restrict_of_eigenspace_dim_one` show that on an arbitrary
  (not necessarily separable) complex Banach space with $\dim_{\mathbb{C}} X > 1$, when
  $\ker(T^* - \mu I)$ is one-dimensional, $(T_0 - I)$ has dense range and $\mu^{-1} T|_{\ker x^*}$
  is recurrent.
- **General separable Banach space Theorem 4.4**: `isGδ_superRecurrentVectors`,
  `dense_slice_of_dense_isGδ_prod` (Kuratowski–Ulam for dense $G_\delta$ sets in $Z \times
  \mathbb{C}$), and `IsSuperRecurrent.exists_hyperplane_isRecurrentOperator_of_separableSpace` prove
  Theorem 4.4 for every separable complex Banach space with $\dim_{\mathbb{C}} X > 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.12170v1`):
- Section 1 (L221): `isRecurrentOperator_iff_dense_recurrentSet`.
- Section 4, Theorem (L671–710):
  `IsSuperRecurrent.isRecurrentOperator_restrict_of_finiteDimensional`,
  `IsSuperRecurrent.denseRange_sub_id_restrict_of_eigenspace_dim_one`,
  `IsSuperRecurrent.isRecurrentOperator_restrict_of_eigenspace_dim_one`,
  `IsSuperRecurrent.exists_hyperplane_isRecurrentOperator_of_separableSpace`.
-/

public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2102_12170

section RecurrentOperatorBridge

private lemma isRecurrentOperator_exists_gt {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {T : X →L[ℂ] X} (hT : IsRecurrentOperator T) {U : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) (K : ℕ) :
    ∃ k : ℕ, K < k ∧ 1 ≤ k ∧ ((⇑(T ^ k)) '' U ∩ U).Nonempty := by
  have hind : ∀ m : ℕ, ∃ (V : Set X) (k : ℕ),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ m + 1 ≤ k ∧ ∀ x ∈ V, (T ^ k) x ∈ U := by
    intro m
    induction m with
    | zero =>
      obtain ⟨k, hk1, _, ⟨x, hxU, rfl⟩, hTxU⟩ := hT U hU hUne
      refine ⟨U ∩ ((⇑(T ^ k)) ⁻¹' U), k, hU.inter (hU.preimage (T ^ k).continuous),
        ⟨x, hxU, hTxU⟩, Set.inter_subset_left, hk1, fun _ hz ↦ hz.2⟩
    | succ m ih =>
      obtain ⟨V, k, hV, hVne, hVU, hmk, hV_map⟩ := ih
      obtain ⟨d, hd1, _, ⟨z, hzV, rfl⟩, hTzV⟩ := hT V hV hVne
      refine ⟨V ∩ ((⇑(T ^ d)) ⁻¹' V), k + d, hV.inter (hV.preimage (T ^ d).continuous),
        ⟨z, hzV, hTzV⟩, Set.inter_subset_left.trans hVU, by omega, fun w hw ↦ ?_⟩
      rw [pow_add, mul_apply_eq_comp]
      exact hV_map ((T ^ d) w) hw.2
  obtain ⟨V, k, _, ⟨x, hxV⟩, hVU, hKk, hV_map⟩ := hind K
  exact ⟨k, by omega, by omega, (T ^ k) x, ⟨x, hVU hxV, rfl⟩, hV_map x hxV⟩

/-- On a complex Banach space, a continuous linear operator $T : X \to_L[\mathbb{C}] X$ is
recurrent if and only if the set `Dynamics.recurrentSet` of its recurrent vectors is dense in
$X$. -/
theorem isRecurrentOperator_iff_dense_recurrentSet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) :
    IsRecurrentOperator T ↔ Dense (Dynamics.recurrentSet (⇑T)) := by
  constructor
  · intro hT
    rw [Metric.dense_iff]
    intro x₀ r₀ hr₀
    let SType := {p : X × ℝ × ℕ // 0 < p.2.1}
    let StepProp (s s' : SType) : Prop :=
      s'.1.2.1 < 1 / (2 : ℝ) ^ (s.1.2.2 + 2) ∧
      s.1.2.2 < s'.1.2.2 ∧ 1 ≤ s'.1.2.2 ∧
      Metric.closedBall s'.1.1 s'.1.2.1 ⊆ Metric.closedBall s.1.1 s.1.2.1 ∧
      ∀ z ∈ Metric.closedBall s'.1.1 s'.1.2.1,
        (T ^ s'.1.2.2) z ∈ Metric.closedBall s.1.1 s.1.2.1
    have hstep : ∀ s : SType, ∃ s' : SType, StepProp s s' := by
      rintro ⟨⟨xc, εc, prevK⟩, hεc⟩
      dsimp only at hεc
      obtain ⟨k_next, hK_lt, hk1, _, ⟨z_next, hz_ball, rfl⟩, hTz_ball⟩ :=
        isRecurrentOperator_exists_gt hT Metric.isOpen_ball (Metric.nonempty_ball.mpr hεc) prevK
      let V : Set X := Metric.ball xc εc ∩ ((⇑(T ^ k_next)) ⁻¹' Metric.ball xc εc)
      have hV_open : IsOpen V :=
        Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (T ^ k_next).continuous)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open z_next ⟨hz_ball, hTz_ball⟩
      let ε_next : ℝ := min (δ / 2) (1 / (2 : ℝ) ^ (prevK + 3))
      have hε_next_lt : ε_next < 1 / (2 : ℝ) ^ (prevK + 2) :=
        lt_of_le_of_lt (min_le_right _ _)
          (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega)))
      have hcb_sub_V : Metric.closedBall z_next ε_next ⊆ V := fun z hz ↦ hδ_sub <|
        lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
      exact ⟨⟨(z_next, ε_next, k_next), lt_min (by positivity) (by positivity)⟩,
        hε_next_lt, hK_lt, hk1,
        fun z hz ↦ Metric.ball_subset_closedBall (hcb_sub_V hz).1,
        fun z hz ↦ Metric.ball_subset_closedBall (hcb_sub_V hz).2⟩
    let seq : ℕ → SType :=
      Nat.rec ⟨(x₀, min (r₀ / 2) (1 / 4), 0), lt_min (by positivity) (by norm_num)⟩
        fun _ prev ↦ Classical.choose (hstep prev)
    have hseq : ∀ n : ℕ, StepProp (seq n) (seq (n + 1)) :=
      fun n ↦ Classical.choose_spec (hstep (seq n))
    let x : ℕ → X := fun n ↦ (seq n).1.1
    let ε : ℕ → ℝ := fun n ↦ (seq n).1.2.1
    let k : ℕ → ℕ := fun n ↦ (seq (n + 1)).1.2.2
    have hk_ge : ∀ n : ℕ, n ≤ (seq n).1.2.2 := by
      intro n; induction n with
      | zero => simp [seq]
      | succ n ih => have := (hseq n).2.1; omega
    have hε_bound : ∀ n : ℕ, ε n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      intro n; rcases n with _ | n
      · exact le_trans (min_le_right _ _) (by norm_num)
      · calc ε (n + 1) ≤ 1 / (2 : ℝ) ^ ((seq n).1.2.2 + 2) := (hseq n).1.le
          _ = (1 / (2 : ℝ)) ^ ((seq n).1.2.2 + 2) := (one_div_pow (2 : ℝ) _).symm
          _ ≤ (1 / 2 : ℝ) ^ (n + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hk_ge n; omega)
    have hnest : ∀ {m n : ℕ}, m ≤ n →
        Metric.closedBall (x n) (ε n) ⊆ Metric.closedBall (x m) (ε m) := by
      intro m n hmn; induction hmn with
      | refl => exact Subset.rfl
      | @step j _ ih => exact (hseq j).2.2.2.1.trans ih
    have hCauchy : CauchySeq x := by
      refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n ↦ ?_
      have hx_mem : dist (x n) (x (n + 1)) ≤ ε n := by
        rw [dist_comm, ← Metric.mem_closedBall]
        exact hnest (Nat.le_succ n) (Metric.mem_closedBall_self (seq (n + 1)).2.le)
      have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 * (1 / 2 : ℝ) ^ n := by
        rw [one_mul, pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
      exact le_trans hx_mem (le_trans (hε_bound n) hpow)
    obtain ⟨y, hy_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hy_in_ball : ∀ m : ℕ, y ∈ Metric.closedBall (x m) (ε m) := fun m ↦
      Metric.isClosed_closedBall.mem_of_tendsto hy_lim <|
        (eventually_ge_atTop m).mono fun n hmn ↦
          hnest hmn (Metric.mem_closedBall_self (seq n).2.le)
    have hy_init : y ∈ Metric.ball x₀ r₀ :=
      Metric.mem_ball.mpr
        (lt_of_le_of_lt (le_trans (Metric.mem_closedBall.mp (hy_in_ball 0)) (min_le_left _ _))
          (half_lt_self hr₀))
    have hy_tend : Tendsto (fun n : ℕ ↦ (T ^ k n) y) atTop (nhds y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      calc dist ((T ^ k n) y) y
          ≤ dist ((T ^ k n) y) (x n) + dist (x n) y := dist_triangle _ _ _
        _ ≤ ε n + ε n := add_le_add
            (Metric.mem_closedBall.mp ((hseq n).2.2.2.2 y (hy_in_ball (n + 1))))
            (by rw [dist_comm]; exact Metric.mem_closedBall.mp (hy_in_ball n))
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) :=
            add_le_add (hε_bound n) (hε_bound n)
        _ = (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
    have hy_rec : y ∈ Dynamics.recurrentSet (⇑T) := by
      rw [Dynamics.mem_recurrentSet_iff, Dynamics.isRecurrentPt_iff_isOpen]
      intro U hU hyU M
      obtain ⟨n, hnM, hnU⟩ :=
        ((eventually_ge_atTop M).and (hy_tend.eventually (hU.mem_nhds hyU))).exists
      have hkn_ge : M ≤ k n := le_trans hnM (by have := hk_ge (n + 1); exact Nat.le_of_succ_le this)
      exact ⟨k n, hkn_ge, by rwa [← Dynamics.clm_pow_apply_eq_iterate]⟩
    exact ⟨y, hy_init, hy_rec⟩
  · intro hdense U hU hUne
    obtain ⟨x, hxU, hx_rec⟩ := hdense.inter_open_nonempty U hU hUne
    rw [Dynamics.mem_recurrentSet_iff, Dynamics.isRecurrentPt_iff_isOpen] at hx_rec
    obtain ⟨n, hn1, hnx⟩ := hx_rec U hU hxU 1
    rw [← Dynamics.clm_pow_apply_eq_iterate] at hnx
    exact ⟨n, hn1, (T ^ n) x, ⟨x, hxU, rfl⟩, hnx⟩

end RecurrentOperatorBridge

section FiniteDimAndMultiplicityOneHyperplane

private lemma xStar_apply_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {μ : ℂ} {xStar : StrongDual ℂ X} (heig : xStar.comp T = μ • xStar)
    (x : X) : xStar (T x) = μ * xStar x := by
  simpa using DFunLike.congr_fun heig x

private lemma exists_dual_apply_eq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {xStar : StrongDual ℂ X} (hxStar : xStar ≠ 0) :
    ∃ u : X, xStar u = 1 := by
  obtain ⟨v, hv⟩ : ∃ v : X, xStar v ≠ 0 := by
    by_contra hall; push Not at hall; exact hxStar (ContinuousLinearMap.ext hall)
  exact ⟨(xStar v)⁻¹ • v, by simp [hv]⟩

/-- A nonzero continuous linear functional on a complex normed space with $\dim_{\mathbb{C}} X > 1$
has a nontrivial kernel. -/
lemma nontrivial_ker_of_one_lt_rank {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hdim : (1 : Cardinal) < Module.rank ℂ X) {xStar : StrongDual ℂ X} (hxStar : xStar ≠ 0) :
    Nontrivial (LinearMap.ker xStar.toLinearMap) := by
  obtain ⟨u, hu⟩ := exists_dual_apply_eq_one hxStar
  have hsurj : Function.Surjective xStar.toLinearMap := fun c ↦ ⟨c • u, by simp [hu]⟩
  have hrk := LinearMap.lift_rank_eq_of_surjective hsurj
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hr0 : Module.rank ℂ (LinearMap.ker xStar.toLinearMap) = 0 :=
    rank_subsingleton' ℂ (LinearMap.ker xStar.toLinearMap)
  simp only [Cardinal.lift_id', Module.rank_self, Cardinal.lift_one, hr0, add_zero] at hrk
  exact hdim.ne' hrk

/-- Finite-dimensional invariant hyperplane recurrence: if $X$ is a finite-dimensional complex
normed space with $\dim_{\mathbb{C}} X > 1$, $T \in \mathcal{B}(X)$ is super-recurrent, and
$\mu \in \sigma_p(T^*)$ with nonzero adjoint eigenvector $x^* \in X^*$ ($x^* \circ T = \mu x^*$),
then $X_0 := \ker x^*$ is a nontrivial closed $T$-invariant hyperplane and $T_0 := \mu^{-1}
T|_{X_0}$ is recurrent on $X_0$. -/
theorem IsSuperRecurrent.isRecurrentOperator_restrict_of_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (hdim : 1 < Module.finrank ℂ X) {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) {μ : ℂ}
    {xStar : StrongDual ℂ X} (hxStar : xStar ≠ 0) (heig : xStar.comp T = μ • xStar) :
    let X₀ : Submodule ℂ X := LinearMap.ker xStar.toLinearMap
    let T₀ : X₀ →L[ℂ] X₀ := (μ⁻¹ • T).restrict (ker_restrict_invariant heig)
    IsClosed (X₀ : Set X) ∧ Nontrivial X₀ ∧ IsRecurrentOperator T₀ := by
  intro X₀ T₀
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  have hrank : (1 : Cardinal) < Module.rank ℂ X := by
    rw [← Module.finrank_eq_rank]; exact_mod_cast hdim
  have hker_nt : Nontrivial X₀ := nontrivial_ker_of_one_lt_rank hrank hxStar
  obtain ⟨u, hu⟩ := exists_dual_apply_eq_one hxStar
  have hy_cl := hT.mem_closure_range_sub_id_of_adjoint_eigenvector hxStar heig u hu
  let D : X₀ →L[ℂ] X₀ := T₀ - ContinuousLinearMap.id ℂ X₀
  have hD_cl : IsClosed (Set.range D) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      (LinearMap.range D.toLinearMap).isClosed_of_finiteDimensional
  have hy_rng : (⟨(μ⁻¹ • T) u - u, hyperplane_aff_vec_mem_ker hT hxStar heig hu⟩ : X₀) ∈
      Set.range D := by
    rwa [← hD_cl.closure_eq]
  exact ⟨xStar.isClosed_ker, hker_nt,
    hT.isRecurrentOperator_restrict_of_denseRange_or_mem_range hxStar heig hker_nt u hu
      (Or.inr hy_rng)⟩

/-- Multiplicity-one dense-range criterion: on an arbitrary complex Banach space $X$, if $T$ is
super-recurrent and $\mu \in \sigma_p(T^*)$ has a one-dimensional adjoint eigenspace spanned by
$x^* \in X^* \setminus \{0\}$, then $T_0 - I$ has dense range on $X_0 = \ker x^*$, where
$T_0 := \mu^{-1} T|_{X_0}$. -/
theorem IsSuperRecurrent.denseRange_sub_id_restrict_of_eigenspace_dim_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) {μ : ℂ} {xStar : StrongDual ℂ X}
    (hxStar : xStar ≠ 0) (heig : xStar.comp T = μ • xStar)
    (heig_one : ∀ φ : StrongDual ℂ X, φ.comp T = μ • φ → ∃ a : ℂ, φ = a • xStar) :
    let X₀ : Submodule ℂ X := LinearMap.ker xStar.toLinearMap
    let T₀ : X₀ →L[ℂ] X₀ := (μ⁻¹ • T).restrict (ker_restrict_invariant heig)
    DenseRange (T₀ - ContinuousLinearMap.id ℂ X₀) := by
  intro X₀ T₀
  have hμ_ne : μ ≠ 0 := fun h0 ↦
    zero_notMem_adjointPointSpectrum hT ⟨xStar, hxStar, h0 ▸ heig⟩
  obtain ⟨u, hu⟩ := exists_dual_apply_eq_one hxStar
  have hy_cl := hT.mem_closure_range_sub_id_of_adjoint_eigenvector hxStar heig u hu
  let y : X₀ := ⟨(μ⁻¹ • T) u - u, hyperplane_aff_vec_mem_ker hT hxStar heig hu⟩
  let D : X₀ →L[ℂ] X₀ := T₀ - ContinuousLinearMap.id ℂ X₀
  let M : Submodule ℂ X₀ := (LinearMap.range D.toLinearMap).topologicalClosure
  by_contra hnot
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ hnot <| by
    rw [denseRange_iff_closure_range]; exact congrArg SetLike.coe htop
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : X₀, w₀ ∉ M := by
    by_contra hall; push Not at hall; exact hM_ne_top (eq_top_iff.mpr fun w _ ↦ hall w)
  obtain ⟨kStar, hkStar_w₀, hkStar_M⟩ := exists_dual_not_mem_of_notMem_closed M
    (LinearMap.range D.toLinearMap).isClosed_topologicalClosure hw₀
  have hy_M : y ∈ M := by
    have hy_cl' : (y : X₀) ∈ closure (Set.range D) := hy_cl
    change (y : X₀) ∈ (M : Set X₀)
    rw [Submodule.topologicalClosure_coe]
    exact hy_cl'
  have hkStar_y : kStar y = 0 := hkStar_M y hy_M
  have hkStar_T₀ : ∀ z : X₀, kStar (T₀ z) = kStar z := fun z ↦ by
    have h0 := hkStar_M (D z) (Submodule.le_topologicalClosure _ ⟨z, rfl⟩)
    simp only [D, sub_apply, ContinuousLinearMap.id_apply, map_sub, sub_eq_zero] at h0
    exact h0
  let proj : X →L[ℂ] X₀ := mkHyperplaneProj xStar u hu
  let kTilde : StrongDual ℂ X := kStar.comp proj
  have hproj_S : ∀ x : X, proj ((μ⁻¹ • T) x) = xStar x • y + T₀ (proj x) := fun x ↦ by
    have hx_eq : x = xStar x • u + (proj x : X) := by
      have hp : (proj x : X) = x - xStar x • u := mkHyperplaneProj_apply xStar u hu x
      rw [hp]; abel
    have hSx_eq : (μ⁻¹ • T) x = xStar x • u +
        ((xStar x • y + T₀ (proj x) : X₀) : X) := by
      calc (μ⁻¹ • T) x = (μ⁻¹ • T) (xStar x • u + (proj x : X)) := by rw [← hx_eq]
        _ = xStar x • (μ⁻¹ • T) u + (μ⁻¹ • T) (proj x : X) := by
            rw [map_add, map_smul]
        _ = xStar x • u + (xStar x • ((μ⁻¹ • T) u - u) + ((μ⁻¹ • T) (proj x : X))) := by
            rw [smul_sub]; abel
        _ = xStar x • u + ((xStar x • y + T₀ (proj x) : X₀) : X) := by
            simp only [y, T₀, ContinuousLinearMap.restrict_apply, Submodule.coe_add,
              Submodule.coe_smul_of_tower]
    have hproj_u : proj u = 0 := by
      apply Subtype.ext
      rw [mkHyperplaneProj_apply, hu, one_smul, sub_self, Submodule.coe_zero]
    have hproj_coe : ∀ w : X₀, proj (w : X) = w := fun w ↦ by
      apply Subtype.ext
      rw [mkHyperplaneProj_apply, show xStar (w : X) = 0 from w.2, zero_smul, sub_zero]
    rw [hSx_eq, map_add, map_smul, hproj_u, smul_zero, zero_add, hproj_coe]
  have hkTilde_eig : kTilde.comp T = μ • kTilde := by
    ext x
    have h1 : kTilde ((μ⁻¹ • T) x) = kTilde x := by
      simp only [kTilde, ContinuousLinearMap.comp_apply, hproj_S, map_add, map_smul,
        smul_eq_mul, hkStar_y, mul_zero, zero_add, hkStar_T₀]
    have h2 : μ⁻¹ * kTilde (T x) = kTilde x := by
      simpa only [smul_apply, map_smul, smul_eq_mul] using h1
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
    calc kTilde (T x) = μ * (μ⁻¹ * kTilde (T x)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hμ_ne, one_mul]
      _ = μ * kTilde x := by rw [h2]
  obtain ⟨a, ha⟩ := heig_one kTilde hkTilde_eig
  have hw₀_eq : kStar w₀ = kTilde (w₀ : X) := by
    have hproj_w : proj (w₀ : X) = w₀ := by
      apply Subtype.ext
      rw [mkHyperplaneProj_apply, show xStar (w₀ : X) = 0 from w₀.2, zero_smul, sub_zero]
    simp [kTilde, hproj_w]
  rw [ha, smul_apply, smul_eq_mul,
    show xStar (w₀ : X) = 0 from w₀.2, mul_zero] at hw₀_eq
  exact hkStar_w₀ hw₀_eq

/-- Multiplicity-one invariant hyperplane recurrence: on an arbitrary complex Banach space $X$
with $\dim_{\mathbb{C}} X > 1$, if $T$ is super-recurrent and $\mu \in \sigma_p(T^*)$ has a
one-dimensional adjoint eigenspace spanned by $x^* \in X^* \setminus \{0\}$, then
$X_0 = \ker x^*$ is a nontrivial closed $T$-invariant hyperplane and $T_0 := \mu^{-1} T|_{X_0}$
is recurrent on $X_0$. -/
theorem IsSuperRecurrent.isRecurrentOperator_restrict_of_eigenspace_dim_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (hdim : (1 : Cardinal) < Module.rank ℂ X) {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) {μ : ℂ}
    {xStar : StrongDual ℂ X} (hxStar : xStar ≠ 0) (heig : xStar.comp T = μ • xStar)
    (heig_one : ∀ φ : StrongDual ℂ X, φ.comp T = μ • φ → ∃ a : ℂ, φ = a • xStar) :
    let X₀ : Submodule ℂ X := LinearMap.ker xStar.toLinearMap
    let T₀ : X₀ →L[ℂ] X₀ := (μ⁻¹ • T).restrict (ker_restrict_invariant heig)
    IsClosed (X₀ : Set X) ∧ Nontrivial X₀ ∧ IsRecurrentOperator T₀ := by
  intro X₀ T₀
  have hker_nt : Nontrivial X₀ := nontrivial_ker_of_one_lt_rank hdim hxStar
  obtain ⟨u, hu⟩ := exists_dual_apply_eq_one hxStar
  exact ⟨xStar.isClosed_ker, hker_nt,
    hT.isRecurrentOperator_restrict_of_denseRange_or_mem_range hxStar heig hker_nt u hu
      (Or.inl (hT.denseRange_sub_id_restrict_of_eigenspace_dim_one hxStar heig heig_one))⟩

end FiniteDimAndMultiplicityOneHyperplane

section SeparableBanachHyperplaneTheorem

/-- The set $\mathrm{SRec}(T)$ of super-recurrent vectors of any bounded linear operator
$T : X \to_L[\mathbb{C}] X$ is a $G_\delta$ subset of $X$. -/
theorem isGδ_superRecurrentVectors {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    IsGδ (superRecurrentVectors T) := by
  let V : ℕ → Set X := fun m ↦
    ⋃ n : ℕ, {x : X | ∃ c : ℂ, ‖c • (T ^ (n + 1)) x - x‖ < 1 / ((m : ℝ) + 1)}
  have hV_open : ∀ m : ℕ, IsOpen (V m) := fun m ↦ by
    refine isOpen_iUnion fun n ↦ ?_
    have heq : {x : X | ∃ c : ℂ, ‖c • (T ^ (n + 1)) x - x‖ < 1 / ((m : ℝ) + 1)} =
        ⋃ c : ℂ, {x : X | ‖c • (T ^ (n + 1)) x - x‖ < 1 / ((m : ℝ) + 1)} := by
      ext x; simp
    rw [heq]
    refine isOpen_iUnion fun c ↦ ?_
    exact isOpen_lt ((((T ^ (n + 1)).continuous.const_smul c).sub continuous_id).norm)
      continuous_const
  have heq_set : superRecurrentVectors T = ({(0 : X)}ᶜ : Set X) ∩ ⋂ m : ℕ, V m := by
    ext x
    simp only [mem_superRecurrentVectors_iff, isSuperRecurrentVector_iff, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iInter, V, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    refine and_congr_right fun hx0 ↦ ⟨?_, ?_⟩
    · rintro ⟨k, c, _, hk1, hlim⟩ m
      obtain ⟨N, hN⟩ := (hlim.eventually (Metric.ball_mem_nhds x (by positivity :
        (0 : ℝ) < 1 / ((m : ℝ) + 1)))).exists
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hk1 N; omega : k N ≠ 0)
      refine ⟨n, c N, ?_⟩
      rw [Nat.succ_eq_add_one] at hn
      rw [← hn, ← dist_eq_norm]; exact Metric.mem_ball.mp hN
    · intro happrox
      have hstep : ∀ (M : ℕ) (ε : ℝ), 0 < ε →
          ∃ n : ℕ, M < n ∧ 1 ≤ n ∧ ∃ c : ℂ, ‖c • (T ^ n) x - x‖ < ε := by
        intro M ε hε
        by_cases hM0 : M = 0
        · subst hM0
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
          obtain ⟨n, c, hc⟩ := happrox m
          exact ⟨n + 1, by omega, by omega, c, hc.trans hm⟩
        · by_cases hsp : ∃ j ∈ Finset.Icc 1 M, ∃ α : ℂ, α • (T ^ j) x = x
          · obtain ⟨j, hj, α, hα⟩ := hsp
            rw [Finset.mem_Icc] at hj
            have hpow : ∀ r : ℕ, (α ^ r) • (T ^ (r * j)) x = x := fun r ↦ by
              induction r with
              | zero => simp
              | succ r ih =>
                rw [Nat.succ_mul, pow_add α r 1, pow_add T (r * j) j, mul_apply_eq_comp,
                  pow_one, mul_smul, ← map_smul, hα, ih]
            refine ⟨(M + 1) * j, by nlinarith [hj.1], by nlinarith [hj.1], α ^ (M + 1), ?_⟩
            rw [hpow (M + 1), sub_self, norm_zero]
            exact hε
          · push Not at hsp
            have hδ_each : ∀ j ∈ Finset.Icc 1 M, ∃ δ : ℝ, 0 < δ ∧
                ∀ c : ℂ, δ ≤ ‖c • (T ^ j) x - x‖ := fun j hj ↦ by
              let L : Submodule ℂ X := Submodule.span ℂ {(T ^ j) x}
              have hxL : x ∉ (L : Set X) := by
                intro hxmem
                obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hxmem
                exact hsp j hj α hα
              obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp
                L.isClosed_of_finiteDimensional.isOpen_compl x hxL
              refine ⟨δ, hδ_pos, fun c ↦ ?_⟩
              by_contra hlt
              push Not at hlt
              have hmem : c • (T ^ j) x ∈ Metric.ball x δ := by
                rw [Metric.mem_ball, dist_eq_norm]; exact hlt
              exact hδ_ball hmem (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
            choose δ hδ_pos hδ_ge using hδ_each
            let S : Finset ℕ := Finset.Icc 1 M
            let j₁ : S := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
            let δmin : ℝ := S.attach.inf' ⟨j₁, Finset.mem_attach _ j₁⟩ fun j ↦ δ j.1 j.2
            have hδmin_pos : 0 < δmin := by
              dsimp only [δmin]
              exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j.1 j.2
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hε hδmin_pos)
            obtain ⟨n, c, hc⟩ := happrox m
            have hlt_min : ‖c • (T ^ (n + 1)) x - x‖ < min ε δmin := hc.trans hm
            have hn_gt : M < n + 1 := by
              by_contra hle
              have hn_mem : n + 1 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hle_δ : δ (n + 1) hn_mem ≤ ‖c • (T ^ (n + 1)) x - x‖ := hδ_ge (n + 1) hn_mem c
              have hle_min : δmin ≤ δ (n + 1) hn_mem :=
                Finset.inf'_le (fun j : S ↦ δ j.1 j.2) (Finset.mem_attach S ⟨n + 1, hn_mem⟩)
              linarith [lt_min_iff.mp hlt_min]
            exact ⟨n + 1, hn_gt, by omega, c, (lt_min_iff.mp hlt_min).1⟩
      let next (prev : ℕ) (m : ℕ) : ℕ × ℂ :=
        let h := hstep prev (1 / ((m : ℝ) + 1)) (by positivity)
        (Classical.choose h, Classical.choose (Classical.choose_spec h).2.2)
      have hnext : ∀ (prev m : ℕ), prev < (next prev m).1 ∧ 1 ≤ (next prev m).1 ∧
          ‖(next prev m).2 • (T ^ (next prev m).1) x - x‖ < 1 / ((m : ℝ) + 1) := fun prev m ↦ by
        have h1 := Classical.choose_spec (hstep prev (1 / ((m : ℝ) + 1)) (by positivity))
        have h2 := Classical.choose_spec h1.2.2
        exact ⟨h1.1, h1.2.1, h2⟩
      let seq : ℕ → ℕ × ℂ :=
        Nat.rec (next 0 0) fun m prev ↦ next prev.1 (m + 1)
      have hseq_lt : ∀ m : ℕ, (seq m).1 < (seq (m + 1)).1 := fun m ↦ (hnext (seq m).1 (m + 1)).1
      have hseq_pos : ∀ m : ℕ, 1 ≤ (seq m).1 := fun m ↦ by
        rcases m with _ | m
        · exact (hnext 0 0).2.1
        · exact (hnext (seq m).1 (m + 1)).2.1
      have hseq_bound : ∀ m : ℕ, ‖(seq m).2 • (T ^ (seq m).1) x - x‖ < 1 / ((m : ℝ) + 1) :=
        fun m ↦ by
          rcases m with _ | m
          · simpa [seq] using (hnext 0 0).2.2
          · simpa [seq, Nat.cast_add, Nat.cast_one, add_assoc] using (hnext (seq m).1 (m + 1)).2.2
      refine ⟨fun m ↦ (seq m).1, fun m ↦ (seq m).2, strictMono_nat_of_lt_succ hseq_lt, hseq_pos, ?_⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (g := fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) (fun _ ↦ norm_nonneg _)
        (fun m ↦ (hseq_bound m).le) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [heq_set]
  exact isClosed_singleton.isOpen_compl.isGδ.inter (IsGδ.iInter fun m ↦ (hV_open m).isGδ)

/-- **Kuratowski–Ulam dense-slice theorem** for dense $G_\delta$ sets in $Z \times \mathbb{C}$ when
$Z$ is second-countable and a Baire space. -/
lemma dense_slice_of_dense_isGδ_prod {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    [BaireSpace Z] {R : Set (Z × ℂ)} (hGδ : IsGδ R) (hdense : Dense R) :
    ∃ γ : ℂ, Dense {z : Z | (z, γ) ∈ R} := by
  obtain ⟨G, hG_open, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hGδ
  have hG_dense : ∀ m : ℕ, Dense (G m) := fun m ↦ hdense.mono (Set.iInter_subset G m)
  obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis Z
  let b_ne : Set (Set Z) := {U ∈ b | U.Nonempty}
  have hb_ne_count : b_ne.Countable := hb_count.mono fun _ h ↦ h.1
  let W : ℕ → Set Z → Set ℂ := fun m U ↦ {γ : ℂ | ∃ z ∈ U, (z, γ) ∈ G m}
  have hW_open : ∀ m : ℕ, ∀ U : Set Z, IsOpen (W m U) := fun m U ↦ by
    have heq : W m U = ⋃ z ∈ U, (fun γ : ℂ ↦ (z, γ)) ⁻¹' G m := by ext γ; simp [W]
    rw [heq]
    exact isOpen_biUnion fun z _ ↦ (hG_open m).preimage (continuous_const.prodMk continuous_id)
  have hW_dense : ∀ m : ℕ, ∀ U ∈ b_ne, Dense (W m U) := fun m U hU ↦ by
    rw [dense_iff_inter_open]
    intro V hV hVne
    obtain ⟨⟨z, γ⟩, ⟨hzU, hγV⟩, hzγG⟩ := (hG_dense m).inter_open_nonempty (U ×ˢ V)
      ((hb_basis.isOpen hU.1).prod hV) (hU.2.prod hVne)
    exact ⟨γ, hγV, z, hzU, hzγG⟩
  let I : Set (ℕ × Set Z) := Set.univ ×ˢ b_ne
  have hI_count : I.Countable := Set.countable_univ.prod hb_ne_count
  have hΓ_dense : Dense (⋂ p ∈ I, W p.1 p.2) :=
    dense_biInter_of_isOpen (fun p _ ↦ hW_open p.1 p.2) hI_count
      fun p hp ↦ hW_dense p.1 p.2 hp.2
  obtain ⟨γ, hγ⟩ := hΓ_dense.nonempty
  refine ⟨γ, ?_⟩
  have heq_slice : {z : Z | (z, γ) ∈ ⋂ m : ℕ, G m} = ⋂ m : ℕ, {z : Z | (z, γ) ∈ G m} := by
    ext z; simp
  rw [heq_slice]
  refine dense_iInter_of_isOpen
    (fun m ↦ (hG_open m).preimage (continuous_id.prodMk continuous_const)) fun m ↦ ?_
  rw [dense_iff_inter_open]
  intro O hO ⟨z₀, hz₀O⟩
  obtain ⟨U, hUb, hz₀U, hUO⟩ := hb_basis.isOpen_iff.mp hO z₀ hz₀O
  have hmem : γ ∈ W m U := Set.mem_iInter₂.mp hγ (m, U) ⟨Set.mem_univ m, hUb, ⟨z₀, hz₀U⟩⟩
  obtain ⟨z, hzU, hzγG⟩ := hmem
  exact ⟨z, hUO hzU, hzγG⟩

private lemma exists_biOrthogonal_of_not_collinear {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {x₁Star x₂Star : StrongDual ℂ X} (hx₁ : x₁Star ≠ 0)
    (hnot : ¬ ∃ a : ℂ, x₂Star = a • x₁Star) :
    ∃ u₁ u₂ : X, x₁Star u₁ = 1 ∧ x₂Star u₁ = 0 ∧ x₁Star u₂ = 0 ∧ x₂Star u₂ = 1 := by
  let Φ : X →ₗ[ℂ] (ℂ × ℂ) := x₁Star.toLinearMap.prod x₂Star.toLinearMap
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    let M : Submodule ℂ (ℂ × ℂ) := LinearMap.range Φ
    have hM_cl : IsClosed (M : Set (ℂ × ℂ)) := M.isClosed_of_finiteDimensional
    obtain ⟨w, hw⟩ : ∃ w : ℂ × ℂ, w ∉ M := by
      by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨α, hα_w, hα_M⟩ := exists_dual_not_mem_of_notMem_closed M hM_cl hw
    let c₁ : ℂ := α (1, 0)
    let c₂ : ℂ := α (0, 1)
    have hcomb : ∀ x : X, c₁ * x₁Star x + c₂ * x₂Star x = 0 := fun x ↦ by
      have h0 := hα_M (Φ x) ⟨x, rfl⟩
      have hsplit : Φ x = x₁Star x • (1, 0) + x₂Star x • (0, 1) := by ext <;> simp [Φ]
      rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
      linear_combination h0
    by_cases hc₂ : c₂ = 0
    · have hc₁ : c₁ ≠ 0 := by
        intro hc₁0; apply hα_w
        have hdecomp : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
        rw [hdecomp, map_add, map_smul, map_smul]; simp [c₁, c₂, hc₁0, hc₂]
      apply hx₁; ext x
      have := hcomb x; rw [hc₂, zero_mul, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hc₁
    · apply hnot; refine ⟨-(c₂⁻¹ * c₁), ?_⟩
      ext x
      have := hcomb x
      simp only [smul_apply, smul_eq_mul]
      calc x₂Star x = c₂⁻¹ * (c₂ * x₂Star x) := by rw [← mul_assoc, inv_mul_cancel₀ hc₂, one_mul]
        _ = c₂⁻¹ * (-(c₁ * x₁Star x)) := by rw [← eq_neg_of_add_eq_zero_right this]
        _ = -(c₂⁻¹ * c₁) * x₁Star x := by ring
  obtain ⟨u₁, hu₁⟩ := hΦ_surj (1, 0)
  obtain ⟨u₂, hu₂⟩ := hΦ_surj (0, 1)
  exact ⟨u₁, u₂, congrArg Prod.fst hu₁, congrArg Prod.snd hu₁,
    congrArg Prod.fst hu₂, congrArg Prod.snd hu₂⟩

/-- Separable Banach space invariant hyperplane recurrence: let $X$ be a separable complex Banach
space with $\dim_{\mathbb{C}} X > 1$, let $T \in \mathcal{B}(X)$ be super-recurrent, and let
$\mu \in \sigma_p(T^*)$. Then there exists an adjoint eigenvector $x^* \in X^* \setminus \{0\}$
with $x^* \circ T = \mu x^*$ whose kernel $X_0 = \ker x^*$ is a closed $T$-invariant hyperplane
($X_0 \ne X$, $\mathrm{codim}_{\mathbb{C}} X_0 = 1$, $X_0$ nontrivial) such that
$T_0 := \mu^{-1} T|_{X_0}$ is recurrent on $X_0$. -/
theorem IsSuperRecurrent.exists_hyperplane_isRecurrentOperator_of_separableSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (hdim : (1 : Cardinal) < Module.rank ℂ X)
    {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) {μ : ℂ} (hμ : μ ∈ adjointPointSpectrum T) :
    ∃ (xStar : StrongDual ℂ X) (heig : xStar.comp T = μ • xStar), xStar ≠ 0 ∧
      let X₀ : Submodule ℂ X := LinearMap.ker xStar.toLinearMap
      IsClosed (X₀ : Set X) ∧ X₀ ≠ ⊤ ∧ Module.rank ℂ (X ⧸ X₀) = 1 ∧ Nontrivial X₀ ∧
        (∀ x ∈ X₀, T x ∈ X₀) ∧
        IsRecurrentOperator ((μ⁻¹ • T).restrict (ker_restrict_invariant heig)) := by
  have hμ_ne : μ ≠ 0 := fun h0 ↦ zero_notMem_adjointPointSpectrum hT (h0 ▸ hμ)
  obtain ⟨x₁Star, hx₁_ne, hx₁_eig⟩ := mem_adjointPointSpectrum_iff.mp hμ
  by_cases heig_one : ∀ φ : StrongDual ℂ X, φ.comp T = μ • φ → ∃ a : ℂ, φ = a • x₁Star
  · obtain ⟨hX₁_cl, hX₁_nt, hrec⟩ :=
      hT.isRecurrentOperator_restrict_of_eigenspace_dim_one hdim hx₁_ne hx₁_eig heig_one
    obtain ⟨u₁, hu₁⟩ := exists_dual_apply_eq_one hx₁_ne
    have hX₁_ne_top : LinearMap.ker x₁Star.toLinearMap ≠ ⊤ := fun htop ↦ by
      have hu_mem : u₁ ∈ LinearMap.ker x₁Star.toLinearMap := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hu₁] at hu_mem
      exact one_ne_zero hu_mem
    have hX₁_codim : Module.rank ℂ (X ⧸ LinearMap.ker x₁Star.toLinearMap) = 1 := by
      have hsurj : Function.Surjective x₁Star.toLinearMap := fun c ↦ ⟨c • u₁, by simp [hu₁]⟩
      have hlr := (x₁Star.toLinearMap.quotKerEquivOfSurjective hsurj).lift_rank_eq
      simpa [Module.rank_self] using hlr
    exact ⟨x₁Star, hx₁_eig, hx₁_ne, hX₁_cl, hX₁_ne_top, hX₁_codim, hX₁_nt,
      fun x hx ↦ by simp [LinearMap.mem_ker, xStar_apply_apply hx₁_eig, show x₁Star x = 0 from hx],
      hrec⟩
  · push Not at heig_one
    obtain ⟨x₂Star, hx₂_eig, hnot_col⟩ := heig_one
    obtain ⟨u₁, u₂, hx₁u₁, hx₂u₁, hx₁u₂, hx₂u₂⟩ :=
      exists_biOrthogonal_of_not_collinear hx₁_ne (fun ⟨a, ha⟩ ↦ hnot_col a ha)
    let S : X →L[ℂ] X := μ⁻¹ • T
    have hx₁_S : ∀ x : X, x₁Star (S x) = x₁Star x := fun x ↦ by
      simp only [S, smul_apply, map_smul, smul_eq_mul, xStar_apply_apply hx₁_eig, ← mul_assoc,
        inv_mul_cancel₀ hμ_ne, one_mul]
    have hx₁_pow : ∀ (n : ℕ) (x : X), x₁Star ((S ^ n) x) = x₁Star x := fun n ↦ by
      induction n with
      | zero => intro _; simp
      | succ k ih => intro x; rw [pow_succ', mul_apply_eq_comp, hx₁_S, ih]
    let X₁ : Submodule ℂ X := LinearMap.ker x₁Star.toLinearMap
    let Z : Submodule ℂ X :=
      LinearMap.ker x₁Star.toLinearMap ⊓ LinearMap.ker x₂Star.toLinearMap
    have hZ_cl : IsClosed (Z : Set X) := x₁Star.isClosed_ker.inter x₂Star.isClosed_ker
    have : CompleteSpace Z := hZ_cl.completeSpace_coe
    have : SecondCountableTopology X :=
      have : SecondCountableTopology (Set.univ : Set X) :=
        (TopologicalSpace.isSeparable_univ_iff.mpr inferInstance).secondCountableTopology
      (Homeomorph.Set.univ X).symm.isInducing.secondCountableTopology
    have : SecondCountableTopology Z := Topology.IsInducing.subtypeVal.secondCountableTopology
    have hB_dense : Dense {z' : X₁ | u₁ + (z' : X) ∈ superRecurrentVectors S} :=
      (hyperplane_dense_slice_limits hT hx₁_ne hx₁_eig hx₁u₁).1
    let g_to : Z × ℂ → X₁ := fun p ↦ ⟨p.2 • u₂ + (p.1 : X), by
      simp only [X₁, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_add, map_smul,
        smul_eq_mul, hx₁u₂, mul_zero, zero_add, show x₁Star (p.1 : X) = 0 from p.1.2.1]⟩
    let g_inv : X₁ → Z × ℂ := fun w ↦
      (⟨(w : X) - x₂Star (w : X) • u₂, by
        refine ⟨?_, ?_⟩
        · simp [LinearMap.mem_ker, map_sub, map_smul, hx₁u₂]
        · simp [LinearMap.mem_ker, map_sub, map_smul, hx₂u₂]⟩,
       x₂Star (w : X))
    have hg_cont : Continuous g_to :=
      ((continuous_snd.smul continuous_const).add
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _
    have hg_inv_cont : Continuous g_inv :=
      (((continuous_subtype_val.sub ((x₂Star.continuous.comp continuous_subtype_val).smul
        continuous_const)).subtype_mk _).prodMk (x₂Star.continuous.comp continuous_subtype_val))
    let gHomeo : (Z × ℂ) ≃ₜ X₁ :=
      { toFun := g_to
        invFun := g_inv
        left_inv := fun ⟨z, γ⟩ ↦ by
          have hz₂ : x₂Star (z : X) = 0 := z.2.2
          ext <;> simp [g_to, g_inv, map_add, map_smul, hx₂u₂, hz₂]
        right_inv := fun w ↦ Subtype.ext (by simp [g_to, g_inv])
        continuous_toFun := hg_cont
        continuous_invFun := hg_inv_cont }
    let f : Z × ℂ → X := fun p ↦ u₁ + (gHomeo p : X)
    have hf_cont : Continuous f :=
      continuous_const.add (continuous_subtype_val.comp gHomeo.continuous)
    let R : Set (Z × ℂ) := f ⁻¹' superRecurrentVectors S
    have hR_eq : R = gHomeo ⁻¹' {z' : X₁ | u₁ + (z' : X) ∈ superRecurrentVectors S} := rfl
    have hR_dense : Dense R := by
      rw [hR_eq, dense_iff_inter_open]
      intro U hU ⟨p, hpU⟩
      obtain ⟨w, hwU, hwB⟩ := hB_dense.inter_open_nonempty (gHomeo '' U)
        (gHomeo.isOpenMap U hU) ⟨gHomeo p, ⟨p, hpU, rfl⟩⟩
      obtain ⟨q, hqU, rfl⟩ := hwU
      exact ⟨q, hqU, hwB⟩
    have hR_Gδ : IsGδ R := (isGδ_superRecurrentVectors S).preimage hf_cont
    obtain ⟨γ, hγ_dense⟩ := dense_slice_of_dense_isGδ_prod hR_Gδ hR_dense
    let xStar : StrongDual ℂ X := x₂Star - γ • x₁Star
    have hxStar_u₁ : xStar u₁ = -γ := by simp [xStar, hx₂u₁, hx₁u₁]
    have hxStar_u₂ : xStar u₂ = 1 := by simp [xStar, hx₂u₂, hx₁u₂]
    have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
      have h1 := DFunLike.congr_fun h0 u₂; simp [hxStar_u₂] at h1
    have hxStar_eig : xStar.comp T = μ • xStar := by
      ext x
      simp only [xStar, ContinuousLinearMap.comp_apply, sub_apply, smul_apply, smul_eq_mul,
        xStar_apply_apply hx₂_eig, xStar_apply_apply hx₁_eig]
      ring
    let X₀ : Submodule ℂ X := LinearMap.ker xStar.toLinearMap
    let T₀ : X₀ →L[ℂ] X₀ := S.restrict (ker_restrict_invariant hxStar_eig)
    have hker_nt : Nontrivial X₀ := nontrivial_ker_of_one_lt_rank hdim hxStar_ne
    have hX₀_ne_top : X₀ ≠ ⊤ := fun htop ↦ by
      have h1 : u₂ ∈ X₀ := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hxStar_u₂] at h1
      exact one_ne_zero h1
    have hX₀_codim : Module.rank ℂ (X ⧸ X₀) = 1 := by
      have hsurj : Function.Surjective xStar.toLinearMap := fun c ↦ ⟨c • u₂, by simp [hxStar_u₂]⟩
      have hlr := (xStar.toLinearMap.quotKerEquivOfSurjective hsurj).lift_rank_eq
      simpa [Module.rank_self] using hlr
    refine ⟨xStar, hxStar_eig, hxStar_ne, xStar.isClosed_ker, hX₀_ne_top, hX₀_codim, hker_nt,
      fun x hx ↦ by simp [LinearMap.mem_ker, xStar_apply_apply hxStar_eig,
        show xStar x = 0 from hx],
      ?_⟩
    intro U₀ hU₀ ⟨w₀, hw₀U₀⟩
    let v₀ : X := u₁ + γ • u₂
    have hv₀_X₀ : v₀ ∈ X₀ := by
      simp [X₀, LinearMap.mem_ker, xStar, v₀, map_add, map_smul, hx₂u₁, hx₁u₁, hx₂u₂, hx₁u₂]
    have hv₀_x₁ : x₁Star v₀ = 1 := by simp [v₀, map_add, map_smul, hx₁u₁, hx₁u₂]
    have hZ_sub_X₀ : ∀ z : Z, (z : X) ∈ X₀ := fun z ↦ by
      simp [X₀, LinearMap.mem_ker, xStar, show x₁Star (z : X) = 0 from z.2.1,
        show x₂Star (z : X) = 0 from z.2.2]
    have hperturb : ∃ w₁ ∈ U₀, x₁Star (w₁ : X) ≠ 0 := by
      by_cases hw₀1 : x₁Star (w₀ : X) ≠ 0
      · exact ⟨w₀, hw₀U₀, hw₀1⟩
      · push Not at hw₀1
        let v₀_sub : X₀ := ⟨v₀, hv₀_X₀⟩
        have hcont_t : Continuous (fun t : ℝ ↦ w₀ + ((t : ℂ) • v₀_sub)) :=
          continuous_const.add ((Complex.continuous_ofReal.smul continuous_const))
        have hlim_t : Tendsto (fun t : ℝ ↦ w₀ + ((t : ℂ) • v₀_sub)) (nhds 0) (nhds w₀) := by
          simpa using (hcont_t.continuousAt (x := (0 : ℝ))).tendsto
        obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
          Metric.mem_nhds_iff.mp (hlim_t.eventually (hU₀.mem_nhds hw₀U₀))
        have ht0 : δ / 2 ≠ 0 := (half_pos hδ_pos).ne'
        have ht_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
          linarith
        refine ⟨w₀ + (((δ / 2 : ℝ) : ℂ) • v₀_sub), hδ_sub ht_mem, ?_⟩
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul, smul_eq_mul,
          hw₀1, zero_add, v₀_sub, hv₀_x₁, mul_one]
        exact Complex.ofReal_ne_zero.mpr ht0
    obtain ⟨w₁, hw₁U₀, ha_ne⟩ := hperturb
    let a : ℂ := x₁Star (w₁ : X)
    let z₁ : Z := ⟨a⁻¹ • (w₁ : X) - v₀, by
      refine ⟨?_, ?_⟩
      · simp [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, a, inv_mul_cancel₀ ha_ne, hv₀_x₁]
      · have hw₁_X₀ : x₂Star (w₁ : X) - γ * x₁Star (w₁ : X) = 0 := w₁.2
        have hv₀_x₂ : x₂Star v₀ = γ := by simp [v₀, map_add, map_smul, hx₂u₁, hx₂u₂]
        change x₂Star (a⁻¹ • (w₁ : X) - v₀) = 0
        have ha0 : a ≠ 0 := ha_ne
        rw [map_sub, map_smul, smul_eq_mul, hv₀_x₂,
          show x₂Star (w₁ : X) = γ * a from sub_eq_zero.mp hw₁_X₀]
        calc a⁻¹ * (γ * a) - γ = γ * (a⁻¹ * a) - γ := by ring
          _ = γ * 1 - γ := by rw [inv_mul_cancel₀ ha0]
          _ = 0 := by ring⟩
    let ψ : Z → X₀ := fun z ↦ ⟨a • (v₀ + (z : X)), X₀.smul_mem a (X₀.add_mem hv₀_X₀ (hZ_sub_X₀ z))⟩
    have hψ_cont : Continuous ψ :=
      (continuous_const.smul (continuous_const.add continuous_subtype_val)).subtype_mk _
    have hψ_z₁ : ψ z₁ = w₁ := Subtype.ext (by
      simp only [ψ, z₁, v₀]
      rw [add_sub_cancel, smul_inv_smul₀ ha_ne])
    obtain ⟨z, hzU₀, hz_slice⟩ :=
      hγ_dense.inter_open_nonempty (ψ ⁻¹' U₀) (hU₀.preimage hψ_cont) ⟨z₁, by simpa [hψ_z₁]⟩
    have hz_srec : v₀ + (z : X) ∈ superRecurrentVectors S := by
      have heq : v₀ + (z : X) = f (z, γ) := by
        simp [v₀, f, gHomeo, g_to, add_assoc]
      rw [heq]; exact hz_slice
    obtain ⟨_, k, c, _, hk1, hlim⟩ :=
      isSuperRecurrentVector_iff.mp (mem_superRecurrentVectors_iff.mp hz_srec)
    have hxv : x₁Star (v₀ + (z : X)) = 1 := by
      simp [map_add, hv₀_x₁, show x₁Star (z : X) = 0 from z.2.1]
    have hc_lim : Tendsto c atTop (nhds 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ x₁Star (c m • (S ^ k m) (v₀ + (z : X))))
          atTop (nhds (x₁Star (v₀ + (z : X)))) :=
        (x₁Star.continuous.tendsto (v₀ + (z : X))).comp hlim
      rw [hxv] at h1
      rwa [show (fun m : ℕ ↦ x₁Star (c m • (S ^ k m) (v₀ + (z : X)))) = c by
        ext m; simp only [map_smul, smul_eq_mul, hx₁_pow, hxv, mul_one]] at h1
    have hlim_v : Tendsto (fun m : ℕ ↦ (S ^ k m) (v₀ + (z : X)))
        atTop (nhds (v₀ + (z : X))) := by
      have hinv : Tendsto (fun m : ℕ ↦ (c m)⁻¹) atTop (nhds 1) := by
        simpa using hc_lim.inv₀ one_ne_zero
      refine (one_smul ℂ (v₀ + (z : X)) ▸ (hinv.smul hlim)).congr' ?_
      filter_upwards [hc_lim.eventually_ne one_ne_zero] with m hm
      rw [smul_smul, inv_mul_cancel₀ hm, one_smul]
    have hT₀_pow_val : ∀ (m : ℕ) (w : X₀), ((T₀ ^ m) w : X) = (S ^ m) (w : X) := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ j ih =>
        intro w; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl
    have hlim_ψ : Tendsto (fun m : ℕ ↦ (T₀ ^ k m) (ψ z)) atTop (nhds (ψ z)) := by
      rw [tendsto_subtype_rng]
      have heq : (fun m : ℕ ↦ (((T₀ ^ k m) (ψ z) : X₀) : X)) =
          fun m : ℕ ↦ a • (S ^ k m) (v₀ + (z : X)) := by
        ext m; simp only [hT₀_pow_val, ψ, map_smul]
      rw [heq]; exact hlim_v.const_smul a
    obtain ⟨m, hmU₀⟩ := (hlim_ψ.eventually (hU₀.mem_nhds hzU₀)).exists
    exact ⟨k m, hk1 m, (T₀ ^ k m) (ψ z), ⟨ψ z, hzU₀, rfl⟩, hmU₀⟩

end SeparableBanachHyperplaneTheorem

end Papers.arxiv_2102_12170
