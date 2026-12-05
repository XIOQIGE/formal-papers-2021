module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Youngdae Kim, Michel
   Schanen, François Pacaud, Mihai Anitescu, "A Globally Convergent Distributed Jacobi Scheme
   for Block-Structured Nonconvex Constrained Optimization Problems", arXiv:2112.09027,
   https://arxiv.org/abs/2112.09027. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09027.LocalPrelims

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local Convergence Bounds: Augmented Lower Bound (Lemma 7) and Envelope Upper Bound (Lemma 8)

Intermediate augmented-Lagrangian lower bound and perturbed optimal-value upper bound from
`local_convergence.tex` (Appendix B, Lemmas 7 & 8):

1. **Debreu quadratic-form lemma & augmented lower bound (Lemma 7)**:
   `exists_quadForm_add_norm_sq_pos_on_subspace`, `exists_norm_le_of_injective`,
   `fderiv_and_sndFDeriv_sq_of_eq_zero`, and `BlockEqProblem.exists_augmented_lower_bound`
   (`\label{lemma:lower_bound}`, `local_convergence.tex:83-93`, with $\rho$-independent radius
   $\varepsilon_3 > 0$).
2. **Envelope derivative & perturbed upper bound (Lemma 8)**:
   `BlockEqProblem.exists_perturbed_upper_bound` and
   `BlockEqProblem.perturbed_upper_bound_at_iterate` (`\label{lemma:upper_bound}`,
   `local_convergence.tex:123-133`, with $\rho$-independent radius $\varepsilon_4 > 0$).
-/

public section

namespace Papers.arxiv_2112_09027

open Filter Set Optimization
open scoped Topology BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Subspace Debreu Lemma and Augmented Lower Bound (Lemma 7) -/

section AugmentedLowerBound

/-- **Coordinate-free Debreu lemma on a finite-dimensional normed space**
(Bertsekas 1999, Lemma 3.2.1): if a continuous homogeneous-of-degree-$2$ function
$Q : V \to \mathbb{R}$ is strictly positive on `(S : Set V) ∩ ker K \ {0}` for a continuous linear
map $K : V \to_L W$ and subspace $S \le V$, then there exist $\rho_0 > 0$ and $\alpha > 0$ such
that $\alpha \|v\|^2 \le Q(v) + \rho_0 \|K v\|^2$ for all $v \in S$. -/
theorem exists_quadForm_add_norm_sq_pos_on_subspace
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : Submodule ℝ V) {Q : V → ℝ} (hQ_cont : Continuous Q)
    (hQ_hom : ∀ (c : ℝ) (v : V), Q (c • v) = c ^ 2 * Q v)
    (K : V →L[ℝ] W)
    (hpos : ∀ v ∈ S, K v = 0 → v ≠ 0 → 0 < Q v) :
    ∃ ρ₀ > 0, ∃ α > 0, ∀ v ∈ S, α * ‖v‖ ^ 2 ≤ Q v + ρ₀ * ‖K v‖ ^ 2 := by
  let C : Set V := (S : Set V) ∩ Metric.sphere 0 1
  have hC_compact : IsCompact C :=
    (isCompact_sphere (0 : V) 1).inter_left S.isClosed_of_finiteDimensional
  have hQ0 : Q 0 = 0 := by simpa using hQ_hom 0 0
  by_cases hC_ne : C.Nonempty
  · have hex_ρ : ∃ ρ₀ > 0, ∀ u ∈ C, 0 < Q u + ρ₀ * ‖K u‖ ^ 2 := by
      by_contra hnot
      push Not at hnot
      have hex_k : ∀ k : ℕ, ∃ u ∈ C, Q u + ((k : ℝ) + 1) * ‖K u‖ ^ 2 ≤ 0 := fun k ↦
        hnot ((k : ℝ) + 1) (by positivity)
      choose u hu_C hu_le using hex_k
      obtain ⟨u₀, hu₀_C, φ, hφ_mono, hφ_lim⟩ := hC_compact.tendsto_subseq hu_C
      obtain ⟨B, hB⟩ := hC_compact.bddBelow_image hQ_cont.continuousOn
      have hB_le : ∀ n : ℕ, B ≤ Q (u (φ n)) := fun n ↦ hB (mem_image_of_mem Q (hu_C (φ n)))
      have hKn_le : ∀ n : ℕ, ‖K (u (φ n))‖ ^ 2 ≤ max (-B) 0 / ((n : ℝ) + 1) := fun n ↦ by
        have hφ_ge : (n : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le n) 1
        have hprod : ((n : ℝ) + 1) * ‖K (u (φ n))‖ ^ 2 ≤ max (-B) 0 := by
          calc ((n : ℝ) + 1) * ‖K (u (φ n))‖ ^ 2
              ≤ ((φ n : ℝ) + 1) * ‖K (u (φ n))‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hφ_ge (sq_nonneg _)
            _ ≤ -Q (u (φ n)) := by linarith [hu_le (φ n)]
            _ ≤ -B := neg_le_neg (hB_le n)
            _ ≤ max (-B) 0 := le_max_left _ _
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
          (by rwa [mul_comm])
      have hK_zero_lim : Tendsto (fun n ↦ ‖K (u (φ n))‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) hKn_le ?_
        simpa using (tendsto_const_nhds (x := max (-B) 0)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hK_cont_lim : Tendsto (fun n ↦ ‖K (u (φ n))‖ ^ 2) atTop (𝓝 (‖K u₀‖ ^ 2)) :=
        ((K.continuous.norm.pow 2).continuousAt.tendsto).comp hφ_lim
      have hKu₀_sq : ‖K u₀‖ ^ 2 = 0 := tendsto_nhds_unique hK_cont_lim hK_zero_lim
      have hKu₀ : K u₀ = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hKu₀_sq)
      have hQu_nonpos : ∀ n : ℕ, Q (u (φ n)) ≤ 0 := fun n ↦ by
        have hnn : 0 ≤ ((φ n : ℝ) + 1) * ‖K (u (φ n))‖ ^ 2 := by positivity
        linarith [hu_le (φ n)]
      have hQu₀_le : Q u₀ ≤ 0 :=
        le_of_tendsto (hQ_cont.continuousAt.tendsto.comp hφ_lim) (Eventually.of_forall hQu_nonpos)
      have hu₀_ne : u₀ ≠ 0 := by
        intro h0
        have hs : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀_C.2
        rw [h0, norm_zero] at hs
        norm_num at hs
      linarith [hpos u₀ hu₀_C.1 hKu₀ hu₀_ne]
    obtain ⟨ρ₀, hρ₀, hC_pos⟩ := hex_ρ
    have hcont_aug : ContinuousOn (fun v : V ↦ Q v + ρ₀ * ‖K v‖ ^ 2) C :=
      (hQ_cont.add (continuous_const.mul (K.continuous.norm.pow 2))).continuousOn
    obtain ⟨uMin, huMin_C, huMin_le⟩ := hC_compact.exists_isMinOn hC_ne hcont_aug
    let α : ℝ := Q uMin + ρ₀ * ‖K uMin‖ ^ 2
    refine ⟨ρ₀, hρ₀, α, hC_pos uMin huMin_C, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0, hQ0]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
      let u : V := ‖v‖⁻¹ • v
      have hu_C : u ∈ C := ⟨S.smul_mem ‖v‖⁻¹ hv, by
        simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']⟩
      have hge : α ≤ Q u + ρ₀ * ‖K u‖ ^ 2 := huMin_le hu_C
      have hsc : Q u + ρ₀ * ‖K u‖ ^ 2 = ‖v‖⁻¹ ^ 2 * (Q v + ρ₀ * ‖K v‖ ^ 2) := by
        simp only [u, hQ_hom, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
        ring
      rw [hsc] at hge
      have hmul := mul_le_mul_of_nonneg_left hge (sq_nonneg ‖v‖)
      have hcancel : ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * (Q v + ρ₀ * ‖K v‖ ^ 2)) =
          Q v + ρ₀ * ‖K v‖ ^ 2 := by field_simp [hnv.ne']
      rw [hcancel, mul_comm] at hmul
      exact hmul
  · refine ⟨1, one_pos, 1, one_pos, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0, hQ0]
    · exfalso
      have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
      exact hC_ne ⟨‖v‖⁻¹ • v, S.smul_mem ‖v‖⁻¹ hv,
        by simp [norm_smul, inv_mul_cancel₀ hnv.ne']⟩

/-- Finite-dimensional injective continuous linear maps are bounded below:
`∃ γ > 0, ∀ v, γ * ‖v‖ ≤ ‖L v‖`. -/
theorem exists_norm_le_of_injective
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : V →L[ℝ] W} (hinj : Function.Injective L) :
    ∃ γ > 0, ∀ v : V, γ * ‖v‖ ≤ ‖L v‖ := by
  let S : Set V := Metric.sphere 0 1
  by_cases hS_ne : S.Nonempty
  · obtain ⟨uMin, huMin_S, huMin_le⟩ :=
      (isCompact_sphere (0 : V) 1).exists_isMinOn hS_ne L.continuous.norm.continuousOn
    have huMin_ne : uMin ≠ 0 := by
      intro h0
      have hs : ‖uMin‖ = 1 := by simpa [S, Metric.mem_sphere] using huMin_S
      rw [h0, norm_zero] at hs; norm_num at hs
    have hLu_pos : 0 < ‖L uMin‖ := norm_pos_iff.2 fun hL0 ↦ huMin_ne (hinj (by simpa using hL0))
    refine ⟨‖L uMin‖, hLu_pos, fun v ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hu_S : ‖v‖⁻¹ • v ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ hnv.ne']
      have hge : ‖L uMin‖ ≤ ‖L (‖v‖⁻¹ • v)‖ := huMin_le hu_S
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm] at hge
      have hmul := mul_le_mul_of_nonneg_left hge hnv.le
      have hcancel : ‖v‖ * (‖v‖⁻¹ * ‖L v‖) = ‖L v‖ := by field_simp [hnv.ne']
      rw [hcancel, mul_comm] at hmul
      exact hmul
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · exfalso
      have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
      exact hS_ne ⟨‖v‖⁻¹ • v, by simp [S, norm_smul, inv_mul_cancel₀ hnv.ne']⟩

/-- First and second Fréchet derivatives of `y ↦ (h y) ^ 2` at a zero `h y₀ = 0`. -/
theorem fderiv_and_sndFDeriv_sq_of_eq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : V → ℝ} {y₀ : V} (hh : ContDiff ℝ 2 h) (hh0 : h y₀ = 0) :
    ContDiff ℝ 2 (fun y ↦ (h y) ^ 2) ∧
      fderiv ℝ (fun y ↦ (h y) ^ 2) y₀ = 0 ∧
      ∀ v : V, fderiv ℝ (fderiv ℝ (fun y ↦ (h y) ^ 2)) y₀ v v =
        2 * (fderiv ℝ h y₀ v) ^ 2 := by
  refine ⟨hh.pow 2, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun y ↦ (h y) ^ 2) ((2 * h y₀) • fderiv ℝ h y₀) y₀ := by
      simpa [pow_one, mul_comm] using (hh.differentiable (by norm_num) y₀).hasFDerivAt.pow 2
    rw [h1.fderiv, hh0, mul_zero, zero_smul]
  · intro v
    have hfd_eq : fderiv ℝ (fun z ↦ (h z) ^ 2) =
        fun y ↦ (2 * h y) • fderiv ℝ h y := by
      ext y w
      have hy : HasFDerivAt (fun z ↦ (h z) ^ 2) ((2 * h y) • fderiv ℝ h y) y := by
        simpa [pow_one, mul_comm] using (hh.differentiable (by norm_num) y).hasFDerivAt.pow 2
      rw [hy.fderiv]
    rw [hfd_eq]
    have hd_scalar : HasFDerivAt (fun y ↦ 2 * h y) ((2 : ℝ) • fderiv ℝ h y₀) y₀ :=
      (hh.differentiable (by norm_num) y₀).hasFDerivAt.const_mul (2 : ℝ)
    have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ h) y₀ :=
      (hh.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hprod := hd_scalar.fun_smul hd_fderiv.hasFDerivAt
    rw [hprod.fderiv]
    simp [hh0, sq, mul_assoc]

variable {T : ℕ} {n r : Fin T → ℕ} {m : ℕ}

private lemma sum_baseEqCon_sq_eq (E : BlockEqProblem T n r m) (xz : PrimalSlackVec n m) :
    (∑ idx : FullEqIdx T r m, (E.baseEqCon idx xz) ^ 2) =
      (∑ t : Fin T, ‖E.c t (xz.fst t)‖ ^ 2) + ‖E.couplingMap xz.fst + xz.snd - E.b‖ ^ 2 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, BlockEqProblem.baseEqCon_inl,
    BlockEqProblem.baseEqCon_inr]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  · rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- **Lemma 7: Augmented Lagrangian lower bound** (`\label{lemma:lower_bound}`,
`local_convergence.tex:83-93`): under Assumptions (A2) and (A5)–(A7), there exist $\rho_1 > 0$
and a $\rho$-independent radius $\varepsilon_3 > 0$ such that for all $\rho > \rho_1$ and any
block-feasible $(x, z) \in B_{\varepsilon_3}((x^*, z^*))$ ($c_t(x_t) = 0$ for all $t$),
$\sum_t f_t(x_t^*) + \frac{\theta}{2}\|z^*\|^2 \le \sum_t f_t(x_t) + \frac{\theta}{2}\|z\|^2 +
(\lambda^*)^\top (A x + z - b) + \frac{\rho}{4}\|A x + z - b\|^2$. -/
theorem BlockEqProblem.exists_augmented_lower_bound (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints) {θ : ℝ}
    {xStar : BlockVec n} {zStar : DualVec m} {muStar : BlockEqMult r} {lamStar : DualVec m}
    (hA6 : E.HasPenalizedLICQ θ xStar zStar)
    (hA7 : E.HasPenalizedSSOSC θ xStar zStar muStar lamStar) :
    ∃ (ρ₁ ε₃ : ℝ), 0 < ρ₁ ∧ 0 < ε₃ ∧
      ∀ ρ > ρ₁, ∀ (x : BlockVec n) (z : DualVec m),
        (∀ t, x t ∈ E.X t) →
        WithLp.toLp 2 (x, z) ∈ Metric.ball (WithLp.toLp 2 (xStar, zStar)) ε₃ →
        (∑ t : Fin T, E.f t (xStar t)) + (θ / 2) * ‖zStar‖ ^ 2 ≤
          (∑ t : Fin T, E.f t (x t)) + (θ / 2) * ‖z‖ ^ 2 +
            ⟪lamStar, E.couplingMap x + z - E.b⟫_ℝ +
            (ρ / 4) * ‖E.couplingMap x + z - E.b‖ ^ 2 := by
  let xzStar : PrimalSlackVec n m := WithLp.toLp 2 (xStar, zStar)
  let νStar : FullEqIdx T r m → ℝ := packFullMult muStar lamStar
  let P₀ := E.perturbedNLP θ 0 0
  have hcd := E.contDiff_basePenalizedObj_and_eqCon hf hEq.2 θ
  have hO_cd : ContDiff ℝ 2 P₀.obj := by
    have heq : P₀.obj = E.basePenalizedObj θ := by ext xz; simp [P₀]
    rw [heq]; exact hcd.1
  have hE_cd : ∀ idx, ContDiff ℝ 2 (P₀.eqCon idx) := fun idx ↦ by
    have heq : P₀.eqCon idx = E.baseEqCon idx := by
      ext xz; simp [P₀]
    rw [heq]; exact hcd.2 idx
  have hkkt₀ : P₀.IsKKTPoint xzStar νStar isEmptyElim :=
    (E.perturbedNLP_isKKTPoint_iff hf hEq θ 0 0 xzStar muStar lamStar).2
      ⟨hA6.1, by rw [add_zero]; exact hA6.2.1,
        fun t ↦ by change _ - 0 = 0; rw [sub_zero]; exact hA7.1 t,
        by change _ - 0 = 0; rw [sub_zero]; exact hA7.2.1⟩
  have hssosc₀ : P₀.HasSSOSC xzStar νStar isEmptyElim :=
    E.perturbedNLP_zero_hasSSOSC hf hEq hA7
  let L₀ : PrimalSlackVec n m → ℝ := fun xz ↦ P₀.lagrangian xz νStar isEmptyElim
  have hL₀_cd : ContDiff ℝ 2 L₀ := by
    have heq : L₀ = fun xz ↦ P₀.obj xz - ∑ idx : FullEqIdx T r m, νStar idx * P₀.eqCon idx xz := by
      ext xz; simp [L₀, NonlinearProgram.lagrangian_apply]
    rw [heq]
    suffices ∀ s : Finset (FullEqIdx T r m),
        ContDiff ℝ 2 (fun xz ↦ ∑ idx ∈ s, νStar idx * P₀.eqCon idx xz) from
      hO_cd.sub (this Finset.univ)
    intro s; induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert idx s hni ih =>
        simp only [Finset.sum_insert hni]
        exact (contDiff_const.mul (hE_cd idx)).add ih
  let H₀ := P₀.lagrangianSecondDeriv xzStar νStar isEmptyElim
  let Q : PrimalSlackVec n m → ℝ := fun v ↦ H₀ v v
  have hQ_cont : Continuous Q := H₀.isBoundedBilinearMap.continuous.comp
    (continuous_id.prodMk continuous_id)
  have hQ_hom : ∀ (c : ℝ) (v : PrimalSlackVec n m), Q (c • v) = c ^ 2 * Q v := fun c v ↦ by
    simp only [Q, map_smul, smul_apply, smul_eq_mul]; ring
  let K : PrimalSlackVec n m →L[ℝ] EuclideanSpace ℝ (FullEqIdx T r m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : FullEqIdx T r m ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun idx ↦ fderiv ℝ (E.baseEqCon idx) xzStar)
  have hK_ker_pos : ∀ v ∈ (⊤ : Submodule ℝ (PrimalSlackVec n m)),
      K v = 0 → v ≠ 0 → 0 < Q v := by
    intro v _ hKv hv_ne
    refine hssosc₀ v ((P₀.mem_activeKernel_iff).2 ⟨fun idx ↦ ?_, isEmptyElim⟩) hv_ne
    have heq : P₀.eqCon idx = E.baseEqCon idx := by
      ext xz; simp [P₀]
    rw [heq]
    exact congr_arg (fun u : EuclideanSpace ℝ (FullEqIdx T r m) ↦ u idx) hKv
  obtain ⟨ρ₀, hρ₀, α, hα, hDebreu⟩ :=
    exists_quadForm_add_norm_sq_pos_on_subspace ⊤ hQ_cont hQ_hom K hK_ker_pos
  let ρ₁ : ℝ := 2 * ρ₀
  have hρ₁ : 0 < ρ₁ := by positivity
  let penSq : PrimalSlackVec n m → ℝ :=
    fun xz ↦ ∑ idx : FullEqIdx T r m, (E.baseEqCon idx xz) ^ 2
  have hbase0 : ∀ idx, E.baseEqCon idx xzStar = 0 := fun idx ↦ by
    have hf_star := ((P₀.isFeasible_iff xzStar).1 hkkt₀.1).1 idx
    simpa [P₀] using hf_star
  have hsq_idx := fun idx ↦ fderiv_and_sndFDeriv_sq_of_eq_zero (hcd.2 idx) (hbase0 idx)
  have hpen_cd : ContDiff ℝ 2 penSq := by
    suffices ∀ s : Finset (FullEqIdx T r m),
        ContDiff ℝ 2 (fun xz ↦ ∑ idx ∈ s, (E.baseEqCon idx xz) ^ 2) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert idx s hni ih =>
        simp only [Finset.sum_insert hni]; exact (hsq_idx idx).1.add ih
  have hpen_d1 : fderiv ℝ penSq xzStar = 0 := by
    have hs : HasFDerivAt penSq
        (∑ idx : FullEqIdx T r m, fderiv ℝ (fun xz ↦ (E.baseEqCon idx xz) ^ 2) xzStar) xzStar :=
      HasFDerivAt.fun_sum fun idx _ ↦
        (((hsq_idx idx).1.differentiable (by norm_num) xzStar).hasFDerivAt)
    rw [hs.fderiv]
    exact Finset.sum_eq_zero fun idx _ ↦ (hsq_idx idx).2.1
  have hpen_d2 : ∀ v, fderiv ℝ (fderiv ℝ penSq) xzStar v v = 2 * ‖K v‖ ^ 2 := fun v ↦ by
    have hfd_sum : fderiv ℝ penSq =
        fun y ↦ ∑ idx : FullEqIdx T r m, fderiv ℝ (fun xz ↦ (E.baseEqCon idx xz) ^ 2) y := by
      ext y w
      have hy : HasFDerivAt penSq
          (∑ idx : FullEqIdx T r m, fderiv ℝ (fun xz ↦ (E.baseEqCon idx xz) ^ 2) y) y :=
        HasFDerivAt.fun_sum fun idx _ ↦
          (((hsq_idx idx).1.differentiable (by norm_num) y).hasFDerivAt)
      rw [hy.fderiv, sum_apply]
    rw [hfd_sum]
    have hd2_sum : HasFDerivAt
        (fun y ↦ ∑ idx : FullEqIdx T r m, fderiv ℝ (fun xz ↦ (E.baseEqCon idx xz) ^ 2) y)
        (∑ idx : FullEqIdx T r m,
          fderiv ℝ (fderiv ℝ (fun xz ↦ (E.baseEqCon idx xz) ^ 2)) xzStar) xzStar :=
      HasFDerivAt.fun_sum fun idx _ ↦
        (((hsq_idx idx).1.contDiffAt.fderiv_right (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt
    rw [hd2_sum.fderiv, sum_apply, sum_apply]
    simp only [(hsq_idx _).2.2 v, ← Finset.mul_sum]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  let augS : PrimalSlackVec n m → ℝ := fun xz ↦ L₀ xz + (ρ₁ / 4) * penSq xz
  let P_uncon : NonlinearProgram (PrimalSlackVec n m) Empty Empty :=
    ⟨augS, isEmptyElim, isEmptyElim⟩
  have hL₀_d1 : fderiv ℝ L₀ xzStar = 0 := by
    rw [P₀.fderiv_lagrangian νStar isEmptyElim (hO_cd.differentiable (by norm_num) xzStar)
      (fun idx ↦ (hE_cd idx).differentiable (by norm_num) xzStar) isEmptyElim]
    simpa [Fintype.sum_empty, sub_zero] using hkkt₀.stationarity
  have haug_d1 : fderiv ℝ P_uncon.obj xzStar = 0 := by
    have h2 := (hpen_cd.differentiable (by norm_num) xzStar).hasFDerivAt.const_mul (ρ₁ / 4)
    rw [((hL₀_cd.differentiable (by norm_num) xzStar).hasFDerivAt.fun_add h2).fderiv,
      hL₀_d1, hpen_d1, smul_zero, add_zero]
  have hkkt_uncon : P_uncon.IsKKTPoint xzStar isEmptyElim isEmptyElim := by
    rw [P_uncon.isKKTPoint_iff, P_uncon.isFeasible_iff]
    exact ⟨⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, isEmptyElim, by simp [haug_d1]⟩
  have hssosc_uncon : P_uncon.HasSSOSC xzStar isEmptyElim isEmptyElim := by
    intro v _ hv_ne
    have hlag_uncon : (fun y ↦ P_uncon.lagrangian y isEmptyElim isEmptyElim) = augS := by
      ext y; simp [P_uncon, NonlinearProgram.lagrangian_apply]
    rw [NonlinearProgram.lagrangianSecondDeriv_def, hlag_uncon]
    have hfd_aug : fderiv ℝ augS = fderiv ℝ L₀ + (ρ₁ / 4) • fderiv ℝ penSq := by
      ext y w
      have h1 := (hL₀_cd.differentiable (by norm_num) y).hasFDerivAt
      have h2 := (hpen_cd.differentiable (by norm_num) y).hasFDerivAt.const_mul (ρ₁ / 4)
      rw [(h1.fun_add h2).fderiv]
      rfl
    rw [hfd_aug]
    have hd2_L₀ : DifferentiableAt ℝ (fderiv ℝ L₀) xzStar :=
      (hL₀_cd.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hd2_pen : DifferentiableAt ℝ (fderiv ℝ penSq) xzStar :=
      (hpen_cd.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    rw [(hd2_L₀.hasFDerivAt.add (hd2_pen.hasFDerivAt.const_smul (ρ₁ / 4))).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hval :
        fderiv ℝ (fderiv ℝ L₀) xzStar v v + (ρ₁ / 4) * fderiv ℝ (fderiv ℝ penSq) xzStar v v =
          Q v + ρ₀ * ‖K v‖ ^ 2 := by
      rw [hpen_d2 v]; dsimp [Q, H₀, L₀, NonlinearProgram.lagrangianSecondDeriv_def, ρ₁]; ring
    rw [hval]
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv_ne)
    exact lt_of_lt_of_le (mul_pos hα hv_pos) (hDebreu v Submodule.mem_top)
  have hmin_uncon : IsLocalMinOn P_uncon.obj P_uncon.feasibleSet xzStar :=
    (P_uncon.isStrictLocalMinOn_of_ssosc
      ((hL₀_cd.add (contDiff_const.mul hpen_cd)).contDiffAt) isEmptyElim isEmptyElim
      hkkt_uncon (fun j ↦ isEmptyElim j) hssosc_uncon).isLocalMinOn
  have hfeas_univ : P_uncon.feasibleSet = Set.univ := by
    ext y; simp [P_uncon, NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff]
  rw [IsLocalMinOn, IsMinFilter, hfeas_univ, nhdsWithin_univ] at hmin_uncon
  obtain ⟨ε₃, hε₃, hball⟩ := Metric.eventually_nhds_iff.1 hmin_uncon
  refine ⟨ρ₁, ε₃, hρ₁, hε₃, fun ρ hρ x z hx hxz_ball ↦ ?_⟩
  let xz : PrimalSlackVec n m := WithLp.toLp 2 (x, z)
  have hge_aug : augS xzStar ≤ augS xz := hball hxz_ball
  have hc_star : ∀ t, E.c t (xStar t) = 0 := fun t ↦ by
    have ht := hA6.1 t; rwa [hEq.1 t, Set.mem_ofPred_eq] at ht
  have hc_x : ∀ t, E.c t (x t) = 0 := fun t ↦ by
    have ht := hx t; rwa [hEq.1 t, Set.mem_ofPred_eq] at ht
  have hstar_val : augS xzStar = (∑ t : Fin T, E.f t (xStar t)) + (θ / 2) * ‖zStar‖ ^ 2 := by
    have hL : L₀ xzStar = E.penalizedLagrangian θ xStar zStar muStar lamStar :=
      E.perturbedNLP_zero_lagrangian_eq θ xzStar muStar lamStar
    have hpen0 : penSq xzStar = 0 := Finset.sum_eq_zero fun idx _ ↦ by rw [hbase0 idx]; ring
    have hcoup_star : E.couplingMap xStar - E.b = -zStar :=
      sub_eq_of_eq_add (by rw [← hA6.2.1]; abel)
    dsimp only [augS]
    rw [hL, hpen0, mul_zero, add_zero, BlockEqProblem.penalizedLagrangian_apply,
      BlockEqProblem.fullLagrangian_apply, hcoup_star, inner_neg_right]
    have hsum_c : ∑ t : Fin T, (E.f t (xStar t) + ⟪muStar t, E.c t (xStar t)⟫_ℝ) =
        ∑ t : Fin T, E.f t (xStar t) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [hc_star t, inner_zero_right, add_zero]
    rw [hsum_c]; ring
  have hxz_val : augS xz = (∑ t : Fin T, E.f t (x t)) + (θ / 2) * ‖z‖ ^ 2 +
      ⟪lamStar, E.couplingMap x + z - E.b⟫_ℝ +
      (ρ₁ / 4) * ‖E.couplingMap x + z - E.b‖ ^ 2 := by
    have hL : L₀ xz = E.penalizedLagrangian θ x z muStar lamStar :=
      E.perturbedNLP_zero_lagrangian_eq θ xz muStar lamStar
    have hpen_x : penSq xz = ‖E.couplingMap x + z - E.b‖ ^ 2 := by
      dsimp only [penSq]
      rw [sum_baseEqCon_sq_eq]
      change (∑ t : Fin T, ‖E.c t (x t)‖ ^ 2) + ‖E.couplingMap x + z - E.b‖ ^ 2 =
        ‖E.couplingMap x + z - E.b‖ ^ 2
      have h0 : ∑ t : Fin T, ‖E.c t (x t)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by rw [hc_x t, norm_zero, zero_pow two_ne_zero]
      rw [h0, zero_add]
    have hsum_c : ∑ t : Fin T, (E.f t (x t) + ⟪muStar t, E.c t (x t)⟫_ℝ) =
        ∑ t : Fin T, E.f t (x t) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [hc_x t, inner_zero_right, add_zero]
    have hlam_add : ⟪lamStar, E.couplingMap x - E.b⟫_ℝ + ⟪lamStar, z⟫_ℝ =
        ⟪lamStar, E.couplingMap x + z - E.b⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    dsimp only [augS]
    rw [hL, hpen_x, BlockEqProblem.penalizedLagrangian_apply,
      BlockEqProblem.fullLagrangian_apply, hsum_c]
    linarith [hlam_add]
  rw [hstar_val, hxz_val] at hge_aug
  have hρ_mono : (ρ₁ / 4) * ‖E.couplingMap x + z - E.b‖ ^ 2 ≤
      (ρ / 4) * ‖E.couplingMap x + z - E.b‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

end AugmentedLowerBound

/-! ### 2. Envelope Theorem Specialization and Perturbed Upper Bound (Lemma 8) -/

section PerturbedUpperBound

variable {T : ℕ} {n r : Fin T → ℕ} {m : ℕ}

/-- **Lemma 8: Perturbed primal value upper bound** (`\label{lemma:upper_bound}`,
`local_convergence.tex:123-133`): given the $C^1$ sensitivity trajectory
$(\hat x, \hat z, \hat\mu, \hat\lambda)$ on $B_{\varepsilon_1}(0)$ from Lemma 5, there exist
$\rho_2 > 0$ and a $\rho$-independent radius $\varepsilon_4 \in (0, \varepsilon_1]$ such that for
all $\rho > \rho_2$ and $(p, d) \in B_{\varepsilon_4}(0)$, evaluating at $(x_k, z_k, \lambda_k) =
(\hat x(p, d), \hat z(p, d), \hat\lambda(p, d))$ satisfies Equation (17)
(`local_convergence.tex:125-132`). -/
theorem BlockEqProblem.exists_perturbed_upper_bound (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints) {θ : ℝ}
    {xStar : BlockVec n} {zStar : DualVec m}
    (hfeas_star : (∀ t, xStar t ∈ E.X t) ∧ E.couplingMap xStar + zStar = E.b)
    {ε₁ r_opt : ℝ} (hε₁ : 0 < ε₁) (hr_opt : 0 < r_opt)
    {xHat : PerturbParamVec n m → BlockVec n}
    {zHat : PerturbParamVec n m → DualVec m}
    {muHat : PerturbParamVec n m → BlockEqMult r}
    {lamHat : PerturbParamVec n m → DualVec m}
    (hcd_x : ContDiffOn ℝ 1 xHat (Metric.ball 0 ε₁))
    (hcd_z : ContDiffOn ℝ 1 zHat (Metric.ball 0 ε₁))
    (hcd_lam : ContDiffOn ℝ 1 lamHat (Metric.ball 0 ε₁))
    (hprops : ∀ pd ∈ Metric.ball (0 : PerturbParamVec n m) ε₁,
      let xz := WithLp.toLp 2 (xHat pd, zHat pd)
      (E.perturbedNLP θ pd.fst pd.snd).IsKKTPoint xz
        (packFullMult (muHat pd) (lamHat pd)) isEmptyElim ∧
      (∀ y ∈ Metric.ball (WithLp.toLp 2 (xStar, zStar)) r_opt,
        (E.perturbedNLP θ pd.fst pd.snd).IsFeasible y →
          (E.perturbedNLP θ pd.fst pd.snd).obj xz ≤
            (E.perturbedNLP θ pd.fst pd.snd).obj y)) :
    ∃ (ρ₂ ε₄ : ℝ), 0 < ρ₂ ∧ 0 < ε₄ ∧ ε₄ ≤ ε₁ ∧
      ∀ ρ > ρ₂, ∀ pd ∈ Metric.ball (0 : PerturbParamVec n m) ε₄,
        (∑ t : Fin T, (E.f t (xHat pd t) - ⟪pd.snd.fst t, xHat pd t⟫_ℝ)) +
          (θ / 2) * ‖zHat pd‖ ^ 2 - ⟪pd.snd.snd, zHat pd⟫_ℝ +
          ⟪lamHat pd, pd.fst⟫_ℝ - (ρ / 4) * ‖pd.fst‖ ^ 2 ≤
        (∑ t : Fin T, (E.f t (xStar t) - ⟪pd.snd.fst t, xStar t⟫_ℝ)) +
          (θ / 2) * ‖zStar‖ ^ 2 - ⟪pd.snd.snd, zStar⟫_ℝ := by
  let U : Set (PerturbParamVec n m) := Metric.ball 0 ε₁
  have h0_U : (0 : PerturbParamVec n m) ∈ U := Metric.mem_ball_self hε₁
  let M : ℝ := ‖fderiv ℝ lamHat 0‖ + 1
  have hM_pos : 0 < M := by positivity
  have hcont_dlam : ContinuousAt (fderiv ℝ lamHat) 0 :=
    (hcd_lam.contDiffAt (Metric.ball_mem_nhds 0 hε₁)).continuousAt_fderiv one_ne_zero
  have hev_lam : ∀ᶠ q in 𝓝 (0 : PerturbParamVec n m), ‖fderiv ℝ lamHat q‖ < M :=
    (hcont_dlam.norm.tendsto).eventually (Iio_mem_nhds (lt_add_one ‖fderiv ℝ lamHat 0‖))
  obtain ⟨r_lam, hr_lam, hball_lam⟩ := Metric.eventually_nhds_iff.1 hev_lam
  let ε₄ : ℝ := min ε₁ r_lam
  have hε₄ : 0 < ε₄ := lt_min hε₁ hr_lam
  let ρ₂ : ℝ := 2 * M
  refine ⟨ρ₂, ε₄, by positivity, hε₄, min_le_left _ _, fun ρ hρ pd hpd ↦ ?_⟩
  let p : DualVec m := pd.fst
  let d : DualPerturbVec n m := pd.snd
  let xzHat : PerturbParamVec n m → PrimalSlackVec n m := fun q ↦ WithLp.toLp 2 (xHat q, zHat q)
  let νHat : PerturbParamVec n m → (FullEqIdx T r m → ℝ) :=
    fun q ↦ packFullMult (muHat q) (lamHat q)
  let objP : PerturbParamVec n m → PrimalSlackVec n m → ℝ :=
    fun q xz ↦ (E.perturbedNLP θ q.fst q.snd).obj xz
  let eqP : PerturbParamVec n m → FullEqIdx T r m → PrimalSlackVec n m → ℝ :=
    fun q idx xz ↦ (E.perturbedNLP θ q.fst q.snd).eqCon idx xz
  obtain ⟨hObj_cd, hEq_cd⟩ := E.contDiff_perturbedNLP hf hEq.2 θ
  have hcd_xz : ContDiffOn ℝ 1 xzHat U := by
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (BlockVec n) (DualVec m)).symm
    exact e.toContinuousLinearMap.contDiff.comp_contDiffOn (hcd_x.prodMk hcd_z)
  let Q : PerturbParamVec n m → ℝ := fun q ↦ objP q (xzHat q)
  let seg : ℝ → PerturbParamVec n m := fun s ↦ WithLp.toLp 2 (s • p, d)
  have hseg_ball : ∀ s : ℝ, |s| ≤ 1 → seg s ∈ Metric.ball (0 : PerturbParamVec n m) ε₄ := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right]
    have hpd_lt : ‖pd‖ < ε₄ := by simpa [Metric.mem_ball, dist_zero_right] using hpd
    have hsq_le : ‖seg s‖ ^ 2 ≤ ‖pd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2 (seg s), WithLp.prod_norm_sq_eq_of_L2 pd]
      change ‖s • p‖ ^ 2 + ‖d‖ ^ 2 ≤ ‖p‖ ^ 2 + ‖d‖ ^ 2
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      have hs2 : |s| ^ 2 ≤ 1 := by nlinarith [abs_nonneg s]
      nlinarith [sq_nonneg ‖p‖]
    have hnorm_le : ‖seg s‖ ≤ ‖pd‖ := (abs_le_of_sq_le_sq' hsq_le (norm_nonneg pd)).2
    exact lt_of_le_of_lt hnorm_le hpd_lt
  have hseg_deriv : ∀ s : ℝ, HasDerivAt seg (WithLp.toLp 2 (p, 0)) s := fun s ↦ by
    have heq : seg = fun t : ℝ ↦ WithLp.toLp 2 (0, d) + t • WithLp.toLp 2 (p, 0) := by
      ext t; exact perturbParamVec_ext (by simp [seg]) (by simp [seg])
    rw [heq]
    simpa only [one_smul] using
      ((hasDerivAt_id' s).smul_const (WithLp.toLp 2 (p, (0 : DualPerturbVec n m)))).const_add
        (WithLp.toLp 2 ((0 : DualVec m), d))
  have hQ_seg_deriv : ∀ s : ℝ, |s| ≤ 1 →
      HasDerivAt (fun t ↦ Q (seg t)) (-⟪lamHat (seg s), p⟫_ℝ) s := by
    intro s hs
    have hq_U : seg s ∈ U := Metric.ball_subset_ball (min_le_left _ _) (hseg_ball s hs)
    have hxz_diff : DifferentiableAt ℝ xzHat (seg s) :=
      (hcd_xz.contDiffAt (Metric.isOpen_ball.mem_nhds hq_U)).differentiableAt one_ne_zero
    let objS : ℝ → PrimalSlackVec n m → ℝ := fun t xz ↦ objP (seg t) xz
    let eqS : ℝ → FullEqIdx T r m → PrimalSlackVec n m → ℝ := fun t idx xz ↦ eqP (seg t) idx xz
    let xHatS : ℝ → PrimalSlackVec n m := fun t ↦ xzHat (seg t)
    let muHatS : ℝ → (FullEqIdx T r m → ℝ) := fun t ↦ νHat (seg t)
    have hxHatS_diff : DifferentiableAt ℝ xHatS s :=
      (hxz_diff.hasFDerivAt.comp_hasDerivAt s (hseg_deriv s)).differentiableAt
    have hlift_diff : DifferentiableAt ℝ
        (fun txz : ℝ × PrimalSlackVec n m ↦ (seg txz.1, txz.2)) (s, xHatS s) := by
      have h1 : DifferentiableAt ℝ (seg ∘ Prod.fst) (s, xHatS s) :=
        (hseg_deriv s).differentiableAt.comp (s, xHatS s) differentiableAt_fst
      exact h1.prodMk differentiableAt_snd
    have hObjS_diff : DifferentiableAt ℝ (Function.uncurry objS) (s, xHatS s) := by
      change DifferentiableAt ℝ
        (Function.uncurry objP ∘ fun txz : ℝ × PrimalSlackVec n m ↦ (seg txz.1, txz.2)) (s, xHatS s)
      exact (hObj_cd.differentiable (by norm_num) (seg s, xHatS s)).comp (s, xHatS s) hlift_diff
    have hEqS_diff : ∀ idx, DifferentiableAt ℝ
        (Function.uncurry (fun t ↦ eqS t idx)) (s, xHatS s) := fun idx ↦ by
      change DifferentiableAt ℝ (Function.uncurry (fun q ↦ eqP q idx) ∘
        fun txz : ℝ × PrimalSlackVec n m ↦ (seg txz.1, txz.2)) (s, xHatS s)
      exact ((hEq_cd idx).differentiable (by norm_num) (seg s, xHatS s)).comp
        (s, xHatS s) hlift_diff
    have hfeasS : ∀ᶠ t in 𝓝 s, ∀ idx, eqS t idx (xHatS t) = 0 := by
      have hseg_ev : ∀ᶠ t in 𝓝 s, seg t ∈ U :=
        (hseg_deriv s).continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hq_U)
      filter_upwards [hseg_ev] with t ht
      exact ((NonlinearProgram.isFeasible_iff _ _).1
        ((NonlinearProgram.isKKTPoint_iff _ _ _ _).1 (hprops (seg t) ht).1).1).1
    have hkktS : (⟨objS s, eqS s, isEmptyElim⟩ :
        NonlinearProgram (PrimalSlackVec n m) (FullEqIdx T r m) Empty).IsKKTPoint
          (xHatS s) (muHatS s) isEmptyElim := (hprops (seg s) hq_U).1
    have henv := (Optimization.hasFDerivAt_parametricOptimalValue
      hxHatS_diff hObjS_diff hEqS_diff hfeasS hkktS).hasDerivAt
    refine henv.congr_deriv ?_
    have hd_obj0 : (fderiv ℝ (fun t : ℝ ↦ objS t (xHatS s)) s) 1 = 0 := by
      have hc : (fun t : ℝ ↦ objS t (xHatS s)) =
          fun _ : ℝ ↦ E.basePenalizedObj θ (xHatS s) - ⟪d, xHatS s⟫_ℝ := rfl
      rw [hc, (hasFDerivAt_const _ s).fderiv, zero_apply]
    have hd_eq_inl : ∀ ti : Σ t : Fin T, Fin (r t),
        (fderiv ℝ (fun t : ℝ ↦ eqS t (Sum.inl ti) (xHatS s)) s) 1 = 0 := fun ti ↦ by
      have hc : (fun t : ℝ ↦ eqS t (Sum.inl ti) (xHatS s)) =
          fun _ : ℝ ↦ E.baseEqCon (Sum.inl ti) (xHatS s) := by ext t; simp [eqS, eqP]
      rw [hc, (hasFDerivAt_const _ s).fderiv, zero_apply]
    have hd_eq_inr : ∀ j : Fin m,
        (fderiv ℝ (fun t : ℝ ↦ eqS t (Sum.inr j) (xHatS s)) s) 1 = -(p j) := fun j ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ eqS t (Sum.inr j) (xHatS s)) (-(p j)) s := by
        change HasDerivAt (fun t : ℝ ↦ E.baseEqCon (Sum.inr j) (xHatS s) - t * p j) (-(p j)) s
        have hlin : HasDerivAt (fun t : ℝ ↦ t * p j) (p j) s := by
          simpa [one_mul] using (hasDerivAt_id' s).mul_const (p j)
        simpa [zero_sub] using (hlin.const_sub (E.baseEqCon (Sum.inr j) (xHatS s)))
      rw [hd1.hasFDerivAt.fderiv]
      simp
    simp only [sub_apply, Fintype.sum_sum_type, add_apply, sum_apply, smul_apply, smul_eq_mul,
      hd_obj0, zero_sub, hd_eq_inl, mul_zero, Finset.sum_const_zero, zero_add,
      hd_eq_inr, muHatS, νHat, packFullMult_inr]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let slope1 : ℝ := -⟪lamHat pd, p⟫_ℝ + (ρ / 2) * ‖p‖ ^ 2
  let φ : ℝ → ℝ := fun s ↦ Q (seg s) + ((ρ / 4) * ‖p‖ ^ 2) * s ^ 2 - s * slope1
  let φ' : ℝ → ℝ := fun s ↦ -⟪lamHat (seg s), p⟫_ℝ + (ρ / 2) * s * ‖p‖ ^ 2 - slope1
  have hφ_deriv : ∀ s : ℝ, |s| ≤ 1 → HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have h1 := hQ_seg_deriv s hs
    have h2 : HasDerivAt (fun t : ℝ ↦ ((ρ / 4) * ‖p‖ ^ 2) * t ^ 2) ((ρ / 2) * s * ‖p‖ ^ 2) s := by
      simpa [pow_one] using ((hasDerivAt_id' s).pow 2).const_mul ((ρ / 4) * ‖p‖ ^ 2)
        |>.congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ t * slope1) slope1 s := by
      simpa [one_mul] using (hasDerivAt_id' s).mul_const slope1
    exact (h1.fun_add h2).fun_sub h3
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := fun s hs ↦
    (hφ_deriv s (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)).continuousAt.continuousWithinAt
  obtain ⟨c, hc_Ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hφ_cont
    (fun s hs ↦ hφ_deriv s (abs_le.2 ⟨by linarith [hs.1], hs.2.le⟩))
  have hdiff_lam_ball : ∀ q ∈ Metric.ball (0 : PerturbParamVec n m) ε₄,
      DifferentiableAt ℝ lamHat q := fun q hq ↦
    (hcd_lam.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (min_le_left _ _) hq))).differentiableAt one_ne_zero
  have hbound_lam_ball : ∀ q ∈ Metric.ball (0 : PerturbParamVec n m) ε₄,
      ‖fderiv ℝ lamHat q‖ ≤ M := fun q hq ↦
    (hball_lam (Metric.ball_subset_ball (min_le_right _ _) hq)).le
  have hc_abs : |c| ≤ 1 := abs_le.2 ⟨by linarith [hc_Ioo.1], hc_Ioo.2.le⟩
  have hlip_c : ‖lamHat pd - lamHat (seg c)‖ ≤ M * ‖pd - seg c‖ :=
    (convex_ball (0 : PerturbParamVec n m) ε₄).norm_image_sub_le_of_norm_fderiv_le
      hdiff_lam_ball hbound_lam_ball (hseg_ball c hc_abs) hpd
  have hnorm_sub_seg : ‖pd - seg c‖ = (1 - c) * ‖p‖ := by
    have hsub : pd - seg c = WithLp.toLp 2 ((1 - c) • p, 0) :=
      perturbParamVec_ext (by simp [seg, p, sub_smul, one_smul]) (by simp [seg, d])
    rw [hsub]
    have hsq : ‖WithLp.toLp 2 ((1 - c) • p, (0 : DualPerturbVec n m))‖ ^ 2 =
        ((1 - c) * ‖p‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [norm_smul, Real.norm_eq_abs, mul_pow]
    have hnn : 0 ≤ (1 - c) * ‖p‖ := mul_nonneg (by linarith [hc_Ioo.2]) (norm_nonneg p)
    nlinarith [norm_nonneg (WithLp.toLp 2 ((1 - c) • p, (0 : DualPerturbVec n m))), hsq, hnn]
  have hφ'c_nonpos : φ' c ≤ 0 := by
    have hrew : φ' c = ⟪lamHat pd - lamHat (seg c), p⟫_ℝ - (ρ / 2) * (1 - c) * ‖p‖ ^ 2 := by
      dsimp only [φ', slope1]
      rw [inner_sub_left]; ring
    rw [hrew]
    have hcs : ⟪lamHat pd - lamHat (seg c), p⟫_ℝ ≤ M * (1 - c) * ‖p‖ ^ 2 := by
      calc ⟪lamHat pd - lamHat (seg c), p⟫_ℝ
          ≤ ‖lamHat pd - lamHat (seg c)‖ * ‖p‖ := real_inner_le_norm _ _
        _ ≤ (M * ((1 - c) * ‖p‖)) * ‖p‖ :=
            mul_le_mul_of_nonneg_right (hnorm_sub_seg ▸ hlip_c) (norm_nonneg p)
        _ = M * (1 - c) * ‖p‖ ^ 2 := by ring
    have h1mc : 0 ≤ (1 - c) * ‖p‖ ^ 2 := mul_nonneg (by linarith [hc_Ioo.2]) (sq_nonneg ‖p‖)
    have hMρ : M < ρ / 2 := by dsimp [ρ₂] at hρ; linarith
    nlinarith
  have hφ1_le_φ0 : φ 1 ≤ φ 0 := by
    rw [sub_zero, div_one] at hc_eq
    linarith [hc_eq, hφ'c_nonpos]
  have hseg1 : seg 1 = pd := perturbParamVec_ext (by simp [seg, p]) (by simp [seg, d])
  have hφ1_eq : φ 1 = Q pd + ⟪lamHat pd, p⟫_ℝ - (ρ / 4) * ‖p‖ ^ 2 := by
    dsimp only [φ, slope1]; rw [hseg1]; ring
  have hφ0_eq : φ 0 = Q (seg 0) := by dsimp only [φ]; ring
  have hseg0_U : seg 0 ∈ U :=
    Metric.ball_subset_ball (min_le_left _ _) (hseg_ball 0 (by norm_num))
  let xzStar : PrimalSlackVec n m := WithLp.toLp 2 (xStar, zStar)
  have h0_fst : (seg 0).fst = 0 := by simp [seg]
  have hstar_feas_0d : (E.perturbedNLP θ (seg 0).fst (seg 0).snd).IsFeasible xzStar := by
    rw [E.perturbedNLP_isFeasible_iff hEq]
    refine ⟨hfeas_star.1, ?_⟩
    change E.couplingMap xStar + zStar = E.b + (seg 0).fst
    rw [h0_fst, add_zero]
    exact hfeas_star.2
  have hQ0_le : Q (seg 0) ≤ (E.perturbedNLP θ 0 d).obj xzStar := by
    have hmin := (hprops (seg 0) hseg0_U).2 xzStar (Metric.mem_ball_self hr_opt) hstar_feas_0d
    change (E.perturbedNLP θ (seg 0).fst d).obj (xzHat (seg 0)) ≤
      (E.perturbedNLP θ (seg 0).fst d).obj xzStar at hmin
    change (E.perturbedNLP θ (seg 0).fst d).obj (xzHat (seg 0)) ≤
      (E.perturbedNLP θ 0 d).obj xzStar
    rw [h0_fst] at hmin ⊢
    exact hmin
  have hQpd_eq : Q pd = (∑ t : Fin T, (E.f t (xHat pd t) - ⟪d.fst t, xHat pd t⟫_ℝ)) +
      (θ / 2) * ‖zHat pd‖ ^ 2 - ⟪d.snd, zHat pd⟫_ℝ :=
    E.perturbedNLP_obj_apply θ p d (xzHat pd)
  have hstar_obj_eq : (E.perturbedNLP θ 0 d).obj xzStar =
      (∑ t : Fin T, (E.f t (xStar t) - ⟪d.fst t, xStar t⟫_ℝ)) +
        (θ / 2) * ‖zStar‖ ^ 2 - ⟪d.snd, zStar⟫_ℝ :=
    E.perturbedNLP_obj_apply θ 0 d xzStar
  linarith [hφ1_le_φ0, hφ1_eq, hφ0_eq, hQ0_le, hQpd_eq, hstar_obj_eq]

/-- Iterate-level corollary of Lemma 8 combining `exists_perturbed_upper_bound` with Lemma 6
(`iterates_eq_perturbed_sensitivity`). -/
theorem BlockEqProblem.perturbed_upper_bound_at_iterate (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints)
    {ρ θ τ_x τ_z : ℝ} (hτz : τ_z ≠ 0) (hdenom : τ_z + ρ + θ ≠ 0)
    {seq : ℕ → BlockIterate T n m} (hseq : E.IsJacobiSeq ρ θ τ_x τ_z seq)
    {xStar : BlockVec n} {zStar : DualVec m} {muStar : BlockEqMult r} {lamStar : DualVec m}
    {ε₁ ε₂ ε₄ : ℝ} (hε₄_le : ε₄ ≤ ε₁)
    {xHat : PerturbParamVec n m → BlockVec n} {zHat : PerturbParamVec n m → DualVec m}
    {muHat : PerturbParamVec n m → BlockEqMult r} {lamHat : PerturbParamVec n m → DualVec m}
    (huniq : ∀ pd ∈ Metric.ball (0 : PerturbParamVec n m) ε₁,
      ∀ (xBar : BlockVec n) (zBar : DualVec m) (muBar : BlockEqMult r) (lamBar : DualVec m),
        (E.perturbedNLP θ pd.fst pd.snd).IsKKTPoint (WithLp.toLp 2 (xBar, zBar))
          (packFullMult muBar lamBar) isEmptyElim →
        ‖xBar - xStar‖ < ε₂ → ‖zBar - zStar‖ < ε₂ →
        ‖muBar - muStar‖ < ε₂ → ‖lamBar - lamStar‖ < ε₂ →
        xBar = xHat pd ∧ zBar = zHat pd ∧ muBar = muHat pd ∧ lamBar = lamHat pd)
    (hub : ∀ pd ∈ Metric.ball (0 : PerturbParamVec n m) ε₄,
      (∑ t : Fin T, (E.f t (xHat pd t) - ⟪pd.snd.fst t, xHat pd t⟫_ℝ)) +
        (θ / 2) * ‖zHat pd‖ ^ 2 - ⟪pd.snd.snd, zHat pd⟫_ℝ +
        ⟪lamHat pd, pd.fst⟫_ℝ - (ρ / 4) * ‖pd.fst‖ ^ 2 ≤
      (∑ t : Fin T, (E.f t (xStar t) - ⟪pd.snd.fst t, xStar t⟫_ℝ)) +
        (θ / 2) * ‖zStar‖ ^ 2 - ⟪pd.snd.snd, zStar⟫_ℝ)
    {k : ℕ} {μ_k : BlockEqMult r}
    (hμ_k : ∀ t, gradient (E.f t) ((seq k).x t) + cGradMul (E.c t) ((seq k).x t) (μ_k t) +
      adjointMulVec (E.A t) (seq k).lam -
      E.dualPerturbX ρ τ_x t (deltaX seq k) (deltaZ θ τ_z seq k) = 0)
    (hpd_ε₄ : E.perturbParam ρ θ τ_x τ_z seq k ∈ Metric.ball (0 : PerturbParamVec n m) ε₄)
    (hx_ball : ‖(seq k).x - xStar‖ < ε₂) (hz_ball : ‖(seq k).z - zStar‖ < ε₂)
    (hmu_ball : ‖μ_k - muStar‖ < ε₂) (hlam_ball : ‖(seq k).lam - lamStar‖ < ε₂) :
    let p_k := E.primalPerturb (seq k)
    let d_k := E.dualPerturb ρ θ τ_x τ_z seq k
    (∑ t : Fin T, (E.f t ((seq k).x t) - ⟪d_k.fst t, (seq k).x t⟫_ℝ)) +
      (θ / 2) * ‖(seq k).z‖ ^ 2 - ⟪d_k.snd, (seq k).z⟫_ℝ +
      ⟪(seq k).lam, p_k⟫_ℝ - (ρ / 4) * ‖p_k‖ ^ 2 ≤
    (∑ t : Fin T, (E.f t (xStar t) - ⟪d_k.fst t, xStar t⟫_ℝ)) +
      (θ / 2) * ‖zStar‖ ^ 2 - ⟪d_k.snd, zStar⟫_ℝ := by
  intro p_k d_k
  let pd := E.perturbParam ρ θ τ_x τ_z seq k
  have hpd_ε₁ : pd ∈ Metric.ball (0 : PerturbParamVec n m) ε₁ :=
    Metric.ball_subset_ball hε₄_le hpd_ε₄
  obtain ⟨hx_eq, hz_eq, _, hlam_eq⟩ := E.iterates_eq_perturbed_sensitivity hf hEq hτz hdenom hseq
    huniq hμ_k hpd_ε₁ hx_ball hz_ball hmu_ball hlam_ball
  have hineq := hub pd hpd_ε₄
  rw [hx_eq, hz_eq, hlam_eq] at hineq
  exact hineq

end PerturbedUpperBound

end

end Papers.arxiv_2112_09027

end
