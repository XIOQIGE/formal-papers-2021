module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Burger, "Variational Regularization in Inverse Problems and Machine Learning",
arXiv:2112.04591 (v1), https://arxiv.org/abs/2112.04591. Original paper copyright (c) 2021
Martin Burger, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2112_04591.VariationalGammaConvergence

import TauCeti.Analysis.Normed.Module.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Variational Regularization: Convergence of Minimizers

This module formalizes the qualitative convergence theory for variational regularization
minimizers in Section 3.1 of Martin Burger, *"Variational Regularization in Inverse Problems and
Machine Learning"* (`arXiv:2112.04591v1`, `main.tex`,
lines 380--401):

1. **Subsequence convergence and objective convergence (Corollary 3.5,
   lines 380--386)**: under $v_n \to v^* = F u^*$ ($u^* \in \mathrm{dom}(J)$), $\alpha_n > 0$,
   $\alpha_n \to 0$, and $\|v_n - v^*\|^2 / \alpha_n \to 0$, any sequence
   $u_n \in \Phi_{\alpha_n}(v_n)$ admits a weak-star convergent subsequence, every weak-star
   cluster point $u^{**}$ minimizes the constrained limit functional $E_0$, and
   $J(u_n) \to J(u^{**})$
   (`Papers.arxiv_2112_04591.isMinOn_constrainedRegFunctional_of_tendsto_weakStar`,
   `Papers.arxiv_2112_04591.tendsto_reg_of_isMinOn_constrainedRegFunctional`,
   `Papers.arxiv_2112_04591.exists_weakStar_subseq_isMinOn_constrainedRegFunctional`).
2. **Whole-sequence weak-star and Bregman convergence under uniqueness (lines 391--392)**:
   if $E_0$ has a unique minimizer $u^{**}$, then the entire sequence $u_n$ converges weak-star
   to $u^{**}$, and if $p^{**} \in \partial J(u^{**}) \cap \mathcal{W}$, then
   $d_J^{p^{**}}(u_n, u^{**}) \to 0$
   (`Papers.arxiv_2112_04591.tendsto_weakStar_of_unique_isMinOn_constrainedRegFunctional`,
   `Papers.arxiv_2112_04591.tendsto_bregmanDist_of_unique_isMinOn_constrainedRegFunctional`).
3. **Non-reconstructibility of non-$J$-minimizing solutions (lines 394--396)**: no solution
   $u^*$ of $F u^* = v^*$ that fails to minimize $E_0$ can be a weak-star limit of regularized
   minimizers
   (`Papers.arxiv_2112_04591.not_tendsto_weakStar_of_not_isMinOn_constrainedRegFunctional`).
4. **Strong convergence under the Radon--Riesz property (line 397)**: every real Hilbert space
   satisfies the weak-star Radon--Riesz property
   (`Papers.arxiv_2112_04591.hilbert_weakStar_radonRiesz`),
   and whenever $\mathcal{W}^*$ has the weak-star Radon--Riesz property, regularized minimizers
   admit norm-convergent subsequences for $J(u) = \|u\|$ and $J(u) = \frac{1}{2}\|u\|^2$
   (`Papers.arxiv_2112_04591.exists_norm_subseq_of_radonRiesz`,
   `Papers.arxiv_2112_04591.exists_norm_subseq_of_fenchel_sq_radonRiesz`).

## Main declarations

- `Papers.arxiv_2112_04591.isMinOn_constrainedRegFunctional_of_tendsto_weakStar`,
  `Papers.arxiv_2112_04591.tendsto_reg_of_isMinOn_constrainedRegFunctional`,
  `Papers.arxiv_2112_04591.exists_weakStar_subseq_isMinOn_constrainedRegFunctional`.
- `Papers.arxiv_2112_04591.tendsto_weakStar_of_unique_isMinOn_constrainedRegFunctional`,
  `Papers.arxiv_2112_04591.tendsto_bregmanDist_of_unique_isMinOn_constrainedRegFunctional`.
- `Papers.arxiv_2112_04591.not_tendsto_weakStar_of_not_isMinOn_constrainedRegFunctional`.
- `Papers.arxiv_2112_04591.hilbert_weakStar_radonRiesz`,
  `Papers.arxiv_2112_04591.exists_norm_subseq_of_radonRiesz`,
  `Papers.arxiv_2112_04591.exists_norm_subseq_of_fenchel_sq_radonRiesz`.

## Source correspondence

From `main.tex` (Section 3.1, lines 380--401):
- Corollary 3.5 (lines 380--386):
  `isMinOn_constrainedRegFunctional_of_tendsto_weakStar`,
  `tendsto_reg_of_isMinOn_constrainedRegFunctional`,
  `exists_weakStar_subseq_isMinOn_constrainedRegFunctional`.
- Uniqueness and Bregman convergence bullet (lines 391--392):
  `tendsto_weakStar_of_unique_isMinOn_constrainedRegFunctional`,
  `tendsto_bregmanDist_of_unique_isMinOn_constrainedRegFunctional`.
- Non-reconstructibility bullet (lines 394--396):
  `not_tendsto_weakStar_of_not_isMinOn_constrainedRegFunctional`.
- Radon--Riesz strong convergence bullet (line 397):
  `hilbert_weakStar_radonRiesz`, `exists_norm_subseq_of_radonRiesz`,
  `exists_norm_subseq_of_fenchel_sq_radonRiesz`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_04591

/-! ### Convergence of Regularized Solutions (Corollary 3.5) -/

section ConvergenceOfMinimizers

/-- Any weak-star cluster point $u^{**}$ of minimizers $u_n \in \Phi_{\alpha_n}(v_n)$ (with
$v_n \to v^*$, $\alpha_n > 0$, $\alpha_n \to 0$, and $\|v_n - v^*\|^2 / \alpha_n \to 0$) is a
minimizer of the constrained limit functional $E_0$. -/
theorem isMinOn_constrainedRegFunctional_of_tendsto_weakStar {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_nonneg : ∀ u : StrongDual ℝ 𝒲, 0 ≤ fenchelConjugatePredual H u)
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop (𝓝 0))
    {u : ℕ → StrongDual ℝ 𝒲}
    (hu_min : ∀ n : ℕ, u n ∈ tikhonovArgMin F (fenchelConjugatePredual H) (α n) (v n))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {u_star_star : StrongDual ℝ 𝒲}
    (hu_lim : Tendsto (fun k ↦ StrongDual.toWeakDual (u (φ k))) atTop
      (𝓝 (StrongDual.toWeakDual u_star_star))) :
    IsMinOn (constrainedRegFunctional F (fenchelConjugatePredual H) v_star)
      Set.univ u_star_star := by
  have hgamma := rescaledTikhonovFunctional_tendstoGamma F E hFE H hJ_nonneg hv hα_pos hα hrate
  have hmin_weak : ∀ n : ℕ,
      IsMinOn (fun x : WeakDual ℝ 𝒲 ↦
        rescaledTikhonovFunctional F (fenchelConjugatePredual H) (α n) (v n)
          (WeakDual.toStrongDual x)) Set.univ (StrongDual.toWeakDual (u n)) := by
    intro n x _
    exact (mem_tikhonovArgMin_iff_isMinOn_rescaled F _ (hα_pos n) (v n) (u n)).mp
      (hu_min n) (mem_univ (WeakDual.toStrongDual x))
  have hlim_weak : Tendsto ((fun n ↦ StrongDual.toWeakDual (u n)) ∘ φ) atTop
      (𝓝 (StrongDual.toWeakDual u_star_star)) := hu_lim
  have hmin0 := hgamma.isMinOn_of_tendsto hmin_weak hφ hlim_weak
  intro w _
  exact hmin0 (mem_univ (StrongDual.toWeakDual w))

/-- Uniform norm boundedness of minimizers $u_n \in \Phi_{\alpha_n}(v_n)$ under the source
parameter condition $\|v_n - v^*\|^2 / \alpha_n \to 0$ when $v^* = F u^*$ with
$u^* \in \mathrm{dom}(J)$. -/
private lemma exists_norm_bound_of_mem_tikhonovArgMin {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (H : 𝒲 → ℝ)
    (hJ_coercive : ∀ C : ℝ, 0 < C →
      Bornology.IsBounded {u : StrongDual ℝ 𝒲 | fenchelConjugatePredual H u ≤ (C : EReal)})
    {v : ℕ → 𝒱} {v_star : 𝒱}
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n)
    (hrate : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop (𝓝 0))
    {u_star : StrongDual ℝ 𝒲} (hv_star : F u_star = v_star)
    (hu_star_top : fenchelConjugatePredual H u_star ≠ ⊤)
    {u : ℕ → StrongDual ℝ 𝒲}
    (hu_min : ∀ n : ℕ, u n ∈ tikhonovArgMin F (fenchelConjugatePredual H) (α n) (v n)) :
    ∃ R : ℝ, ∀ n : ℕ, ‖u n‖ ≤ R := by
  let J := fenchelConjugatePredual H
  have hu_star_bot : J u_star ≠ ⊥ := fenchelConjugatePredual_ne_bot H u_star
  obtain ⟨M_r, hM_r⟩ := hrate.bddAbove_range
  let C : ℝ := max ((1 / 2 : ℝ) * max M_r 0 + (J u_star).toReal + 1) 1
  have hC_pos : 0 < C := by positivity
  have hu_sub : Set.range u ⊆ {w : StrongDual ℝ 𝒲 | J w ≤ (C : EReal)} := by
    rintro _ ⟨n, rfl⟩
    have hmin := (mem_tikhonovArgMin_iff_isMinOn_rescaled F J (hα_pos n) (v n) (u n)).mp
      (hu_min n) (mem_univ u_star)
    simp only [Set.mem_ofPred_eq, rescaledTikhonovFunctional_apply, hv_star,
      norm_sub_rev v_star (v n)] at hmin
    have hαn := hα_pos n
    have h0 : (0 : EReal) ≤ (((1 / (2 * α n) : ℝ) * ‖F (u n) - v n‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    have hrn : ‖v n - v_star‖ ^ 2 / α n ≤ max M_r 0 :=
      (hM_r ⟨n, rfl⟩).trans (le_max_left M_r 0)
    have hcalc : (1 / (2 * α n)) * ‖v n - v_star‖ ^ 2 = (1 / 2) * (‖v n - v_star‖ ^ 2 / α n) := by
      ring
    calc J (u n)
        = 0 + J (u n) := (zero_add _).symm
      _ ≤ (((1 / (2 * α n) : ℝ) * ‖F (u n) - v n‖ ^ 2 : ℝ) : EReal) + J (u n) :=
          add_le_add_left h0 _
      _ ≤ (((1 / (2 * α n) : ℝ) * ‖v n - v_star‖ ^ 2 : ℝ) : EReal) + J u_star := hmin
      _ ≤ (C : EReal) := by
          have hu_star_top' : J u_star ≠ ⊤ := hu_star_top
          rw [← EReal.coe_toReal hu_star_top' hu_star_bot, ← EReal.coe_add, EReal.coe_le_coe_iff,
            hcalc]
          have hC1 : (1 / 2 : ℝ) * max M_r 0 + (J u_star).toReal + 1 ≤ C := le_max_left _ _
          linarith
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ 𝒲)).mp
    ((hJ_coercive C hC_pos).subset hu_sub)
  exact ⟨R, fun n ↦ mem_closedBall_zero_iff.mp (hR ⟨n, rfl⟩)⟩

/-- Convergence of regularization values $J(u_n) \to J(u^{**})$ along the full sequence of
minimizers $u_n \in \Phi_{\alpha_n}(v_n)$ toward any minimizer $u^{**}$ of $E_0$. -/
theorem tendsto_reg_of_isMinOn_constrainedRegFunctional {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (hmetr : ∀ s : Set (WeakDual ℝ 𝒲),
      Bornology.IsBounded s → TopologicalSpace.MetrizableSpace s)
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_nonneg : ∀ u : StrongDual ℝ 𝒲, 0 ≤ fenchelConjugatePredual H u)
    (hJ_coercive : ∀ C : ℝ, 0 < C →
      Bornology.IsBounded {u : StrongDual ℝ 𝒲 | fenchelConjugatePredual H u ≤ (C : EReal)})
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop (𝓝 0))
    {u_star : StrongDual ℝ 𝒲} (hv_star : F u_star = v_star)
    (hu_star_top : fenchelConjugatePredual H u_star ≠ ⊤)
    {u : ℕ → StrongDual ℝ 𝒲}
    (hu_min : ∀ n : ℕ, u n ∈ tikhonovArgMin F (fenchelConjugatePredual H) (α n) (v n))
    {u_star_star : StrongDual ℝ 𝒲}
    (hmin0 : IsMinOn (constrainedRegFunctional F (fenchelConjugatePredual H) v_star)
      Set.univ u_star_star) :
    Tendsto (fun n : ℕ ↦ fenchelConjugatePredual H (u n)) atTop
      (𝓝 (fenchelConjugatePredual H u_star_star)) := by
  let J := fenchelConjugatePredual H
  have hE0_le : constrainedRegFunctional F J v_star u_star_star ≤ J u_star := by
    have h0 := hmin0 (mem_univ u_star)
    dsimp only [Set.mem_ofPred_eq] at h0
    rwa [constrainedRegFunctional_of_eq hv_star] at h0
  have hFeq : F u_star_star = v_star := by
    by_contra hne
    rw [constrainedRegFunctional_of_ne hne, top_le_iff] at hE0_le
    exact hu_star_top hE0_le
  have hJss_top : J u_star_star ≠ ⊤ := by
    rw [constrainedRegFunctional_of_eq hFeq] at hE0_le
    exact ne_top_of_le_ne_top hu_star_top hE0_le
  have hJss_bot : J u_star_star ≠ ⊥ := fenchelConjugatePredual_ne_bot H u_star_star
  obtain ⟨R, hR⟩ := exists_norm_bound_of_mem_tikhonovArgMin F H hJ_coercive hα_pos hrate
    hv_star hu_star_top hu_min
  have hlimsup : limsup (fun n : ℕ ↦ J (u n)) atTop ≤ J u_star_star := by
    have htend : Tendsto
        (fun n : ℕ ↦ rescaledTikhonovFunctional F J (α n) (v n) u_star_star)
        atTop (𝓝 (J u_star_star)) := by
      have hfun : (fun n : ℕ ↦ rescaledTikhonovFunctional F J (α n) (v n) u_star_star) =
          fun n : ℕ ↦
            ((((1 / 2 : ℝ) * (‖v n - v_star‖ ^ 2 / α n) + (J u_star_star).toReal : ℝ) :
              EReal)) := by
        ext n
        simp only [rescaledTikhonovFunctional_apply, hFeq, norm_sub_rev v_star (v n)]
        conv_lhs => rw [← EReal.coe_toReal hJss_top hJss_bot, ← EReal.coe_add]
        rw [EReal.coe_eq_coe_iff]
        ring
      rw [hfun, ← EReal.coe_toReal hJss_top hJss_bot]
      refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
      simpa using (hrate.const_mul (1 / 2 : ℝ)).add tendsto_const_nhds
    refine (limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)).trans htend.limsup_eq.le
    have hαn := hα_pos n
    have h0 : (0 : EReal) ≤ (((1 / (2 * α n) : ℝ) * ‖F (u n) - v n‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    calc J (u n)
        = 0 + J (u n) := (zero_add _).symm
      _ ≤ (((1 / (2 * α n) : ℝ) * ‖F (u n) - v n‖ ^ 2 : ℝ) : EReal) + J (u n) :=
          add_le_add_left h0 _
      _ ≤ rescaledTikhonovFunctional F J (α n) (v n) u_star_star :=
          (mem_tikhonovArgMin_iff_isMinOn_rescaled F J hαn (v n) (u n)).mp
            (hu_min n) (mem_univ u_star_star)
  have hliminf : J u_star_star ≤ liminf (fun n : ℕ ↦ J (u n)) atTop := by
    by_contra! hlt
    obtain ⟨c, hlc, hcf⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop
      (frequently_lt_of_liminf_lt (by isBoundedDefault) hlc)
    obtain ⟨u₁, η, hη, hu₁_lim⟩ := exists_weakStar_subseq_of_bounded hmetr
      (fun k ↦ u (ψ k)) (fun k ↦ hR (ψ k))
    have hmin₁ := isMinOn_constrainedRegFunctional_of_tendsto_weakStar F E hFE H hJ_nonneg hv
      hα_pos hα hrate hu_min (hψ.tendsto_atTop.comp hη.tendsto_atTop) hu₁_lim
    have hE0_le₁ : constrainedRegFunctional F J v_star u₁ ≤ J u_star := by
      have h0 := hmin₁ (mem_univ u_star)
      dsimp only [Set.mem_ofPred_eq] at h0
      rwa [constrainedRegFunctional_of_eq hv_star] at h0
    have hFeq₁ : F u₁ = v_star := by
      by_contra hne
      rw [constrainedRegFunctional_of_ne hne, top_le_iff] at hE0_le₁
      exact hu_star_top hE0_le₁
    have hJss_le₁ : J u_star_star ≤ J u₁ := by
      have hle := hmin0 (mem_univ u₁)
      dsimp only [Set.mem_ofPred_eq] at hle
      rwa [constrainedRegFunctional_of_eq hFeq, constrainedRegFunctional_of_eq hFeq₁] at hle
    have hlsc := lowerSemicontinuous_fenchelConjugatePredual H
    have hJ₁_le : J u₁ ≤ (c : EReal) := by
      calc J u₁
          ≤ liminf (fun j ↦ J (u (ψ (η j)))) atTop :=
            (hlsc.le_liminf (StrongDual.toWeakDual u₁)).trans
              (hu₁_lim.liminf_le_liminf_comp
                (u := fun x : WeakDual ℝ 𝒲 ↦ J (WeakDual.toStrongDual x)))
        _ ≤ liminf (fun _ : ℕ ↦ (c : EReal)) atTop :=
            liminf_le_liminf (Filter.Eventually.of_forall fun j ↦ (hψc (η j)).le)
        _ = (c : EReal) := liminf_const _
    exact hcf.not_ge (hJss_le₁.trans hJ₁_le)
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup

/-- Weak-star subsequence convergence, constrained minimization, and objective convergence:
under $v_n \to v^* = F u^*$ with $u^* \in \mathrm{dom}(J)$, $\alpha_n > 0$, $\alpha_n \to 0$, and
$\|v_n - v^*\|^2 / \alpha_n \to 0$, any sequence $u_n \in \Phi_{\alpha_n}(v_n)$ admits a
weak-star convergent subsequence, every weak-star cluster point $u^{**}$ minimizes $E_0$, and
$J(u_n) \to J(u^{**})$. -/
theorem exists_weakStar_subseq_isMinOn_constrainedRegFunctional {𝒱 𝒲 : Type*}
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (hmetr : ∀ s : Set (WeakDual ℝ 𝒲),
      Bornology.IsBounded s → TopologicalSpace.MetrizableSpace s)
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_nonneg : ∀ u : StrongDual ℝ 𝒲, 0 ≤ fenchelConjugatePredual H u)
    (hJ_coercive : ∀ C : ℝ, 0 < C →
      Bornology.IsBounded {u : StrongDual ℝ 𝒲 | fenchelConjugatePredual H u ≤ (C : EReal)})
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop (𝓝 0))
    {u_star : StrongDual ℝ 𝒲} (hv_star : F u_star = v_star)
    (hu_star_top : fenchelConjugatePredual H u_star ≠ ⊤)
    {u : ℕ → StrongDual ℝ 𝒲}
    (hu_min : ∀ n : ℕ, u n ∈ tikhonovArgMin F (fenchelConjugatePredual H) (α n) (v n)) :
    (∃ (u_star_star : StrongDual ℝ 𝒲) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun k ↦ StrongDual.toWeakDual (u (φ k))) atTop
          (𝓝 (StrongDual.toWeakDual u_star_star)) ∧
        IsMinOn (constrainedRegFunctional F (fenchelConjugatePredual H) v_star)
          Set.univ u_star_star ∧
        Tendsto (fun n : ℕ ↦ fenchelConjugatePredual H (u n)) atTop
          (𝓝 (fenchelConjugatePredual H u_star_star))) ∧
      (∀ (u_star_star : StrongDual ℝ 𝒲) (φ : ℕ → ℕ),
        Tendsto φ atTop atTop →
          Tendsto (fun k ↦ StrongDual.toWeakDual (u (φ k))) atTop
            (𝓝 (StrongDual.toWeakDual u_star_star)) →
          IsMinOn (constrainedRegFunctional F (fenchelConjugatePredual H) v_star)
            Set.univ u_star_star ∧
          Tendsto (fun n : ℕ ↦ fenchelConjugatePredual H (u n)) atTop
            (𝓝 (fenchelConjugatePredual H u_star_star))) := by
  have hcluster : ∀ (u_star_star : StrongDual ℝ 𝒲) (φ : ℕ → ℕ),
      Tendsto φ atTop atTop →
        Tendsto (fun k ↦ StrongDual.toWeakDual (u (φ k))) atTop
          (𝓝 (StrongDual.toWeakDual u_star_star)) →
        IsMinOn (constrainedRegFunctional F (fenchelConjugatePredual H) v_star)
          Set.univ u_star_star ∧
        Tendsto (fun n : ℕ ↦ fenchelConjugatePredual H (u n)) atTop
          (𝓝 (fenchelConjugatePredual H u_star_star)) := by
    intro u_star_star φ hφ hlim
    have hmin := isMinOn_constrainedRegFunctional_of_tendsto_weakStar F E hFE H hJ_nonneg hv
      hα_pos hα hrate hu_min hφ hlim
    exact ⟨hmin, tendsto_reg_of_isMinOn_constrainedRegFunctional hmetr F E hFE H hJ_nonneg
      hJ_coercive hv hα_pos hα hrate hv_star hu_star_top hu_min hmin⟩
  refine ⟨?_, hcluster⟩
  obtain ⟨R, hR⟩ := exists_norm_bound_of_mem_tikhonovArgMin F H hJ_coercive hα_pos hrate
    hv_star hu_star_top hu_min
  obtain ⟨u_star_star, φ, hφ, hlim⟩ := exists_weakStar_subseq_of_bounded hmetr u hR
  exact ⟨u_star_star, φ, hφ, hlim, hcluster u_star_star φ hφ.tendsto_atTop hlim⟩

/-- Whole-sequence weak-star convergence under uniqueness of the $J$-minimizing solution:
if $u^{**}$ is the unique minimizer of $E_0$, then $u_n \rightharpoonup^* u^{**}$. -/
theorem tendsto_weakStar_of_unique_isMinOn_constrainedRegFunctional {𝒱 𝒲 : Type*}
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (hmetr : ∀ s : Set (WeakDual ℝ 𝒲),
      Bornology.IsBounded s → TopologicalSpace.MetrizableSpace s)
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_nonneg : ∀ u : StrongDual ℝ 𝒲, 0 ≤ fenchelConjugatePredual H u)
    (hJ_coercive : ∀ C : ℝ, 0 < C →
      Bornology.IsBounded {u : StrongDual ℝ 𝒲 | fenchelConjugatePredual H u ≤ (C : EReal)})
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop (𝓝 0))
    {u_star : StrongDual ℝ 𝒲} (hv_star : F u_star = v_star)
    (hu_star_top : fenchelConjugatePredual H u_star ≠ ⊤)
    {u : ℕ → StrongDual ℝ 𝒲}
    (hu_min : ∀ n : ℕ, u n ∈ tikhonovArgMin F (fenchelConjugatePredual H) (α n) (v n))
    {u_star_star : StrongDual ℝ 𝒲}
    (huniq : ∀ w : StrongDual ℝ 𝒲,
      IsMinOn (constrainedRegFunctional F (fenchelConjugatePredual H) v_star) Set.univ w →
        w = u_star_star) :
    Tendsto (fun n : ℕ ↦ StrongDual.toWeakDual (u n)) atTop
      (𝓝 (StrongDual.toWeakDual u_star_star)) := by
  obtain ⟨R, hR⟩ := exists_norm_bound_of_mem_tikhonovArgMin F H hJ_coercive hα_pos hrate
    hv_star hu_star_top hu_min
  rw [tendsto_nhds]
  intro U hU_open hU_mem
  by_contra hnot
  have hfreq : ∃ᶠ n : ℕ in atTop, StrongDual.toWeakDual (u n) ∉ U :=
    Filter.not_eventually.mp hnot
  obtain ⟨ψ, hψ, hψ_out⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨u₁, η, hη, hu₁_lim⟩ := exists_weakStar_subseq_of_bounded hmetr
    (fun k ↦ u (ψ k)) (fun k ↦ hR (ψ k))
  have hmin₁ := isMinOn_constrainedRegFunctional_of_tendsto_weakStar F E hFE H hJ_nonneg hv
    hα_pos hα hrate hu_min (hψ.tendsto_atTop.comp hη.tendsto_atTop) hu₁_lim
  rw [huniq u₁ hmin₁] at hu₁_lim
  obtain ⟨j, hj⟩ := (hu₁_lim.eventually (hU_open.mem_nhds hU_mem)).exists
  exact hψ_out (η j) hj

/-- Bregman convergence $d_J^{p^{**}}(u_n, u^{**}) \to 0$ under uniqueness of the $J$-minimizing
solution and predual subgradient regularity $p^{**} \in \partial J(u^{**}) \cap \mathcal{W}$. -/
theorem tendsto_bregmanDist_of_unique_isMinOn_constrainedRegFunctional {𝒱 𝒲 : Type*}
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (hmetr : ∀ s : Set (WeakDual ℝ 𝒲),
      Bornology.IsBounded s → TopologicalSpace.MetrizableSpace s)
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_nonneg : ∀ u : StrongDual ℝ 𝒲, 0 ≤ fenchelConjugatePredual H u)
    (hJ_coercive : ∀ C : ℝ, 0 < C →
      Bornology.IsBounded {u : StrongDual ℝ 𝒲 | fenchelConjugatePredual H u ≤ (C : EReal)})
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop (𝓝 0))
    {u_star : StrongDual ℝ 𝒲} (hv_star : F u_star = v_star)
    (hu_star_top : fenchelConjugatePredual H u_star ≠ ⊤)
    {u : ℕ → StrongDual ℝ 𝒲}
    (hu_min : ∀ n : ℕ, u n ∈ tikhonovArgMin F (fenchelConjugatePredual H) (α n) (v n))
    {u_star_star : StrongDual ℝ 𝒲}
    (hmin0 : IsMinOn (constrainedRegFunctional F (fenchelConjugatePredual H) v_star)
      Set.univ u_star_star)
    (huniq : ∀ w : StrongDual ℝ 𝒲,
      IsMinOn (constrainedRegFunctional F (fenchelConjugatePredual H) v_star) Set.univ w →
        w = u_star_star)
    {w_star_star : 𝒲}
    (hp : NormedSpace.inclusionInDoubleDual ℝ 𝒲 w_star_star ∈
      TauCeti.subdifferential (topDualPairing ℝ (StrongDual ℝ 𝒲)).flip
        (fenchelConjugatePredual H) u_star_star) :
    Tendsto
        (fun n : ℕ ↦
          (bregmanDist (fenchelConjugatePredual H)
            (NormedSpace.inclusionInDoubleDual ℝ 𝒲 w_star_star) (u n) u_star_star).toReal)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ ↦
          bregmanDist (fenchelConjugatePredual H)
            (NormedSpace.inclusionInDoubleDual ℝ 𝒲 w_star_star) (u n) u_star_star)
        atTop (𝓝 0) := by
  let J := fenchelConjugatePredual H
  let p_star_star := NormedSpace.inclusionInDoubleDual ℝ 𝒲 w_star_star
  have hw_lim : Tendsto (fun n : ℕ ↦ StrongDual.toWeakDual (u n)) atTop
      (𝓝 (StrongDual.toWeakDual u_star_star)) :=
    tendsto_weakStar_of_unique_isMinOn_constrainedRegFunctional hmetr F E hFE H hJ_nonneg
      hJ_coercive hv hα_pos hα hrate hv_star hu_star_top hu_min huniq
  have hJ_lim : Tendsto (fun n : ℕ ↦ J (u n)) atTop (𝓝 (J u_star_star)) :=
    tendsto_reg_of_isMinOn_constrainedRegFunctional hmetr F E hFE H hJ_nonneg hJ_coercive
      hv hα_pos hα hrate hv_star hu_star_top hu_min hmin0
  have hJss_top : J u_star_star ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential _ hp
  have hJss_bot : J u_star_star ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential _ hp
  have hJ_real_lim : Tendsto (fun n : ℕ ↦ (J (u n)).toReal) atTop (𝓝 (J u_star_star).toReal) := by
    have hcont : ContinuousAt EReal.toReal (J u_star_star) :=
      EReal.continuousOn_toReal.continuousAt
        ((isOpen_compl_iff.mpr (Set.toFinite {(⊥ : EReal), ⊤}).isClosed).mem_nhds
          (by simp [hJss_bot, hJss_top]))
    exact hcont.tendsto.comp hJ_lim
  have hJun_top : ∀ n : ℕ, J (u n) ≠ ⊤ := by
    intro n htop
    have hle := (mem_tikhonovArgMin_iff_isMinOn_rescaled F J (hα_pos n) (v n) (u n)).mp
      (hu_min n) (mem_univ u_star)
    simp only [Set.mem_ofPred_eq, rescaledTikhonovFunctional_apply, htop, EReal.coe_add_top,
      top_le_iff] at hle
    have hαn := hα_pos n
    have hbot : J u_star ≠ ⊥ := fenchelConjugatePredual_ne_bot H u_star
    have hu_star_top' : J u_star ≠ ⊤ := hu_star_top
    rw [← EReal.coe_toReal hu_star_top' hbot, ← EReal.coe_add] at hle
    exact EReal.coe_ne_top _ hle
  have hp_lim : Tendsto (fun n : ℕ ↦ p_star_star (u n - u_star_star)) atTop (𝓝 0) := by
    have hev : (fun n : ℕ ↦ p_star_star (u n - u_star_star)) =
        fun n : ℕ ↦ (StrongDual.toWeakDual (u n)) w_star_star -
          (StrongDual.toWeakDual u_star_star) w_star_star := by
      ext n
      change NormedSpace.inclusionInDoubleDual ℝ 𝒲 w_star_star (u n - u_star_star) = _
      rw [map_sub, NormedSpace.dual_def, NormedSpace.dual_def]
      rfl
    rw [hev]
    simpa using (((WeakDual.eval_continuous w_star_star).tendsto
      (StrongDual.toWeakDual u_star_star)).comp hw_lim).sub
      (tendsto_const_nhds (x := (StrongDual.toWeakDual u_star_star) w_star_star))
  have hreal_lim : Tendsto
      (fun n : ℕ ↦ (bregmanDist J p_star_star (u n) u_star_star).toReal) atTop (𝓝 0) := by
    have hev : (fun n : ℕ ↦ (bregmanDist J p_star_star (u n) u_star_star).toReal) =
        fun n : ℕ ↦
          (J (u n)).toReal - (J u_star_star).toReal - p_star_star (u n - u_star_star) := by
      ext n
      exact toReal_bregmanDist_of_ne_top hp (hJun_top n)
    rw [hev]
    simpa using (hJ_real_lim.sub (tendsto_const_nhds (x := (J u_star_star).toReal))).sub hp_lim
  refine ⟨hreal_lim, ?_⟩
  have hereal_eq : (fun n : ℕ ↦ bregmanDist J p_star_star (u n) u_star_star) =
      fun n : ℕ ↦ (((bregmanDist J p_star_star (u n) u_star_star).toReal : ℝ) : EReal) := by
    ext n
    rw [bregmanDist_eq_coe_of_ne_top hp (hJun_top n), EReal.toReal_coe]
  rw [hereal_eq, ← EReal.coe_zero]
  exact continuous_coe_real_ereal.continuousAt.tendsto.comp hreal_lim

/-- Non-reconstructibility of non-$J$-minimizing solutions: if $u^*$ is not a minimizer of $E_0$,
then $u^*$ cannot be the weak-star limit of any sequence (or subsequence) of minimizers
$u_n \in \Phi_{\alpha_n}(v_n)$. -/
theorem not_tendsto_weakStar_of_not_isMinOn_constrainedRegFunctional {𝒱 𝒲 : Type*}
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_nonneg : ∀ u : StrongDual ℝ 𝒲, 0 ≤ fenchelConjugatePredual H u)
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop (𝓝 0))
    {u : ℕ → StrongDual ℝ 𝒲}
    (hu_min : ∀ n : ℕ, u n ∈ tikhonovArgMin F (fenchelConjugatePredual H) (α n) (v n))
    {u_nonmin : StrongDual ℝ 𝒲}
    (hnot : ¬ IsMinOn (constrainedRegFunctional F (fenchelConjugatePredual H) v_star)
      Set.univ u_nonmin)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ¬ Tendsto (fun k ↦ StrongDual.toWeakDual (u (φ k))) atTop
        (𝓝 (StrongDual.toWeakDual u_nonmin)) :=
  fun hlim ↦ hnot (isMinOn_constrainedRegFunctional_of_tendsto_weakStar F E hFE H hJ_nonneg hv
    hα_pos hα hrate hu_min hφ hlim)

/-- Every real Hilbert space $\mathcal{H}$ satisfies the weak-star Radon--Riesz property on
`StrongDual ℝ ℋ`: weak-star convergence $x_k \rightharpoonup^* x_0$ together with norm
convergence $\|x_k\| \to \|x_0\|$ implies strong norm convergence $\|x_k - x_0\| \to 0$. -/
theorem hilbert_weakStar_radonRiesz {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (x : ℕ → StrongDual ℝ ℋ) (x₀ : StrongDual ℝ ℋ)
    (hw : Tendsto (fun k ↦ StrongDual.toWeakDual (x k)) atTop (𝓝 (StrongDual.toWeakDual x₀)))
    (hnorm : Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 ‖x₀‖)) :
    Tendsto x atTop (𝓝 x₀) := by
  let y : ℕ → ℋ := fun k ↦ (InnerProductSpace.toDual ℝ ℋ).symm (x k)
  let y₀ : ℋ := (InnerProductSpace.toDual ℝ ℋ).symm x₀
  have hynorm : ∀ k : ℕ, ‖y k‖ = ‖x k‖ := fun k ↦ LinearIsometryEquiv.norm_map _ (x k)
  have hy₀norm : ‖y₀‖ = ‖x₀‖ := LinearIsometryEquiv.norm_map _ x₀
  have hinner : Tendsto (fun k ↦ inner ℝ (y k) y₀) atTop (𝓝 (‖y₀‖ ^ 2)) := by
    have hev : (fun k ↦ inner ℝ (y k) y₀) = fun k ↦ (StrongDual.toWeakDual (x k)) y₀ := by
      ext k
      simp only [y, InnerProductSpace.toDual_symm_apply]
      rfl
    have h0 : (StrongDual.toWeakDual x₀) y₀ = ‖y₀‖ ^ 2 := by
      change x₀ y₀ = ‖y₀‖ ^ 2
      rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq]
    rw [hev, ← h0]
    exact ((WeakDual.eval_continuous y₀).tendsto (StrongDual.toWeakDual x₀)).comp hw
  have hnorm_sq : Tendsto (fun k ↦ ‖y k‖ ^ 2) atTop (𝓝 (‖y₀‖ ^ 2)) := by
    simp only [hynorm, hy₀norm]
    exact hnorm.pow 2
  have hdiff_sq : Tendsto (fun k ↦ ‖y k - y₀‖ ^ 2) atTop (𝓝 0) := by
    have hev : (fun k ↦ ‖y k - y₀‖ ^ 2) =
        fun k ↦ ‖y k‖ ^ 2 - 2 * inner ℝ (y k) y₀ + ‖y₀‖ ^ 2 := by
      ext k
      rw [norm_sub_sq_real]
    rw [hev]
    have hlim := (hnorm_sq.sub (hinner.const_mul 2)).add (tendsto_const_nhds (x := ‖y₀‖ ^ 2))
    have hzero : ‖y₀‖ ^ 2 - 2 * ‖y₀‖ ^ 2 + ‖y₀‖ ^ 2 = 0 := by ring
    rwa [hzero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have heq : (fun k ↦ ‖x k - x₀‖) = fun k ↦ ‖y k - y₀‖ := by
    ext k
    simp only [y, y₀, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [heq]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hdiff_sq
  dsimp only [Function.comp_def] at hsqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Strong subsequence convergence under the Radon--Riesz property when $J(u) = \|u\|$: if
$\mathcal{U} = \mathcal{W}^*$ has the weak-star Radon--Riesz property and $J$ is the dual norm,
then every weak-star convergent subsequence of $u_n \in \Phi_{\alpha_n}(v_n)$ converges strongly
in norm, and such a strongly convergent subsequence exists. -/
theorem exists_norm_subseq_of_radonRiesz {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (hmetr : ∀ s : Set (WeakDual ℝ 𝒲),
      Bornology.IsBounded s → TopologicalSpace.MetrizableSpace s)
    (hrr : ∀ (x : ℕ → StrongDual ℝ 𝒲) (x₀ : StrongDual ℝ 𝒲),
      Tendsto (fun k ↦ StrongDual.toWeakDual (x k)) atTop (𝓝 (StrongDual.toWeakDual x₀)) →
        Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 ‖x₀‖) → Tendsto x atTop (𝓝 x₀))
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (J : StrongDual ℝ 𝒲 → EReal)
    (hJ_lsc : LowerSemicontinuous (fun u : WeakDual ℝ 𝒲 ↦ J (WeakDual.toStrongDual u)))
    (hJ_norm : ∀ u : StrongDual ℝ 𝒲, J u = (‖u‖ : EReal))
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop (𝓝 0))
    {u_star : StrongDual ℝ 𝒲} (hv_star : F u_star = v_star)
    {u : ℕ → StrongDual ℝ 𝒲}
    (hu_min : ∀ n : ℕ, u n ∈ tikhonovArgMin F J (α n) (v n)) :
    ∃ (u_star_star : StrongDual ℝ 𝒲) (φ : ℕ → ℕ),
      StrictMono φ ∧
        IsMinOn (constrainedRegFunctional F J v_star) Set.univ u_star_star ∧
        Tendsto (fun k ↦ u (φ k)) atTop (𝓝 u_star_star) := by
  have hJ_nonneg : ∀ w : StrongDual ℝ 𝒲, 0 ≤ J w := fun w ↦ by
    rw [hJ_norm]
    exact EReal.coe_nonneg.mpr (norm_nonneg w)
  have hJ_bot : ∀ w : StrongDual ℝ 𝒲, J w ≠ ⊥ := fun w ↦ by
    rw [hJ_norm]
    exact EReal.coe_ne_bot _
  have hJ_coercive : ∀ C : ℝ, 0 < C →
      Bornology.IsBounded {w : StrongDual ℝ 𝒲 | J w ≤ (C : EReal)} := fun C _ ↦ by
    refine (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ 𝒲)).mpr ⟨C, fun w hw ↦ ?_⟩
    rw [Set.mem_ofPred_eq, hJ_norm, EReal.coe_le_coe_iff] at hw
    exact mem_closedBall_zero_iff.mpr hw
  have hu_star_top : J u_star ≠ ⊤ := by
    rw [hJ_norm]
    exact EReal.coe_ne_top _
  obtain ⟨M_r, hM_r⟩ := hrate.bddAbove_range
  let C : ℝ := max ((1 / 2 : ℝ) * max M_r 0 + (J u_star).toReal + 1) 1
  have hC_pos : 0 < C := by positivity
  have hu_sub : Set.range u ⊆ {w : StrongDual ℝ 𝒲 | J w ≤ (C : EReal)} := by
    rintro _ ⟨n, rfl⟩
    have hmin := (mem_tikhonovArgMin_iff_isMinOn_rescaled F J (hα_pos n) (v n) (u n)).mp
      (hu_min n) (mem_univ u_star)
    simp only [Set.mem_ofPred_eq, rescaledTikhonovFunctional_apply, hv_star,
      norm_sub_rev v_star (v n)] at hmin
    have hαn := hα_pos n
    have h0 : (0 : EReal) ≤ (((1 / (2 * α n) : ℝ) * ‖F (u n) - v n‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    have hrn : ‖v n - v_star‖ ^ 2 / α n ≤ max M_r 0 :=
      (hM_r ⟨n, rfl⟩).trans (le_max_left M_r 0)
    have hcalc : (1 / (2 * α n)) * ‖v n - v_star‖ ^ 2 = (1 / 2) * (‖v n - v_star‖ ^ 2 / α n) := by
      ring
    calc J (u n)
        = 0 + J (u n) := (zero_add _).symm
      _ ≤ (((1 / (2 * α n) : ℝ) * ‖F (u n) - v n‖ ^ 2 : ℝ) : EReal) + J (u n) :=
          add_le_add_left h0 _
      _ ≤ (((1 / (2 * α n) : ℝ) * ‖v n - v_star‖ ^ 2 : ℝ) : EReal) + J u_star := hmin
      _ ≤ (C : EReal) := by
          rw [hJ_norm u_star, ← EReal.coe_add, EReal.coe_le_coe_iff, hcalc]
          have hJ_real : (J u_star).toReal = ‖u_star‖ := by rw [hJ_norm, EReal.toReal_coe]
          have hC1 : (1 / 2 : ℝ) * max M_r 0 + (J u_star).toReal + 1 ≤ C := le_max_left _ _
          linarith
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ 𝒲)).mp
    ((hJ_coercive C hC_pos).subset hu_sub)
  obtain ⟨u_star_star, φ, hφ, hlim⟩ := exists_weakStar_subseq_of_bounded hmetr u
    (fun n ↦ mem_closedBall_zero_iff.mp (hR ⟨n, rfl⟩))
  have hgamma := rescaledTikhonovFunctional_tendstoGamma_of_lsc F E hFE J hJ_lsc hJ_nonneg
    hJ_bot hv hα_pos hα hrate
  have hmin_weak : ∀ n : ℕ,
      IsMinOn (fun x : WeakDual ℝ 𝒲 ↦
        rescaledTikhonovFunctional F J (α n) (v n) (WeakDual.toStrongDual x)) Set.univ
        (StrongDual.toWeakDual (u n)) := by
    intro n x _
    exact (mem_tikhonovArgMin_iff_isMinOn_rescaled F J (hα_pos n) (v n) (u n)).mp
      (hu_min n) (mem_univ (WeakDual.toStrongDual x))
  have hmin0 : IsMinOn (constrainedRegFunctional F J v_star) Set.univ u_star_star := by
    have h0 := hgamma.isMinOn_of_tendsto hmin_weak hφ.tendsto_atTop hlim
    intro w _
    exact h0 (mem_univ (StrongDual.toWeakDual w))
  have hE0_le : constrainedRegFunctional F J v_star u_star_star ≤ J u_star := by
    simpa [constrainedRegFunctional_of_eq hv_star] using hmin0 (mem_univ u_star)
  have hFeq : F u_star_star = v_star := by
    by_contra hne
    rw [constrainedRegFunctional_of_ne hne, top_le_iff] at hE0_le
    exact hu_star_top hE0_le
  have hlimsup : limsup (fun k ↦ ((‖u (φ k)‖ : ℝ) : EReal)) atTop ≤
      ((‖u_star_star‖ : ℝ) : EReal) := by
    have htend : Tendsto
        (fun k ↦ ((((1 / 2 : ℝ) * (‖v (φ k) - v_star‖ ^ 2 / α (φ k)) + ‖u_star_star‖ : ℝ) :
          EReal)))
        atTop (𝓝 ((‖u_star_star‖ : ℝ) : EReal)) := by
      refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
      simpa using ((hrate.comp hφ.tendsto_atTop).const_mul (1 / 2 : ℝ)).add tendsto_const_nhds
    refine (limsup_le_limsup (Filter.Eventually.of_forall fun k ↦ ?_)).trans htend.limsup_eq.le
    have hle := (mem_tikhonovArgMin_iff_isMinOn_rescaled F J (hα_pos (φ k)) (v (φ k))
      (u (φ k))).mp (hu_min (φ k)) (mem_univ u_star_star)
    simp only [Set.mem_ofPred_eq, rescaledTikhonovFunctional_apply, hFeq,
      norm_sub_rev v_star (v (φ k)), hJ_norm] at hle
    have hαk := hα_pos (φ k)
    have h0 : (0 : EReal) ≤
        (((1 / (2 * α (φ k)) : ℝ) * ‖F (u (φ k)) - v (φ k)‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    calc ((‖u (φ k)‖ : ℝ) : EReal)
        = 0 + ((‖u (φ k)‖ : ℝ) : EReal) := (zero_add _).symm
      _ ≤ (((1 / (2 * α (φ k)) : ℝ) * ‖F (u (φ k)) - v (φ k)‖ ^ 2 : ℝ) : EReal) +
            ((‖u (φ k)‖ : ℝ) : EReal) := add_le_add_left h0 _
      _ ≤ (((1 / (2 * α (φ k)) : ℝ) * ‖v (φ k) - v_star‖ ^ 2 : ℝ) : EReal) +
            ((‖u_star_star‖ : ℝ) : EReal) := hle
      _ = ((((1 / 2 : ℝ) * (‖v (φ k) - v_star‖ ^ 2 / α (φ k)) + ‖u_star_star‖ : ℝ) : EReal)) := by
          rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
          ring
  have hliminf : ((‖u_star_star‖ : ℝ) : EReal) ≤
      liminf (fun k ↦ ((‖u (φ k)‖ : ℝ) : EReal)) atTop := by
    have hle := (hJ_lsc.le_liminf (StrongDual.toWeakDual u_star_star)).trans
      (hlim.liminf_le_liminf_comp (u := fun x : WeakDual ℝ 𝒲 ↦ J (WeakDual.toStrongDual x)))
    dsimp only [Function.comp_def] at hle
    have hev : (fun k ↦ J (WeakDual.toStrongDual (StrongDual.toWeakDual (u (φ k))))) =
        fun k ↦ ((‖u (φ k)‖ : ℝ) : EReal) := by
      ext k
      simp [hJ_norm]
    rw [hJ_norm, hev] at hle
    exact hle
  have h_ereal_lim : Tendsto (fun k ↦ ((‖u (φ k)‖ : ℝ) : EReal)) atTop
      (𝓝 ((‖u_star_star‖ : ℝ) : EReal)) :=
    tendsto_of_le_liminf_of_limsup_le hliminf hlimsup
  have hnorm_lim : Tendsto (fun k ↦ ‖u (φ k)‖) atTop (𝓝 ‖u_star_star‖) := by
    have hcont : ContinuousAt EReal.toReal ((‖u_star_star‖ : ℝ) : EReal) :=
      EReal.continuousOn_toReal.continuousAt
        ((isOpen_compl_iff.mpr (Set.toFinite {(⊥ : EReal), ⊤}).isClosed).mem_nhds
          (by simp [EReal.coe_ne_bot, EReal.coe_ne_top]))
    exact (hcont.tendsto.comp h_ereal_lim).congr fun k ↦ EReal.toReal_coe _
  exact ⟨u_star_star, φ, hφ, hmin0, hrr (fun k ↦ u (φ k)) u_star_star hlim hnorm_lim⟩

/-- Strong subsequence convergence under the Radon--Riesz property when $J = H^\star$ equals
$\frac{1}{2}\|\cdot\|^2$ (e.g. classical Tikhonov--Phillips regularization on a Hilbert space). -/
theorem exists_norm_subseq_of_fenchel_sq_radonRiesz {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (hmetr : ∀ s : Set (WeakDual ℝ 𝒲),
      Bornology.IsBounded s → TopologicalSpace.MetrizableSpace s)
    (hrr : ∀ (x : ℕ → StrongDual ℝ 𝒲) (x₀ : StrongDual ℝ 𝒲),
      Tendsto (fun k ↦ StrongDual.toWeakDual (x k)) atTop (𝓝 (StrongDual.toWeakDual x₀)) →
        Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 ‖x₀‖) → Tendsto x atTop (𝓝 x₀))
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_sq : ∀ u : StrongDual ℝ 𝒲,
      fenchelConjugatePredual H u = (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal))
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop (𝓝 0))
    {u_star : StrongDual ℝ 𝒲} (hv_star : F u_star = v_star)
    {u : ℕ → StrongDual ℝ 𝒲}
    (hu_min : ∀ n : ℕ, u n ∈ tikhonovArgMin F (fenchelConjugatePredual H) (α n) (v n)) :
    ∃ (u_star_star : StrongDual ℝ 𝒲) (φ : ℕ → ℕ),
      StrictMono φ ∧
        IsMinOn (constrainedRegFunctional F (fenchelConjugatePredual H) v_star)
          Set.univ u_star_star ∧
        Tendsto (fun k ↦ u (φ k)) atTop (𝓝 u_star_star) := by
  have hJ_nonneg : ∀ w : StrongDual ℝ 𝒲, 0 ≤ fenchelConjugatePredual H w := fun w ↦ by
    rw [hJ_sq]
    exact EReal.coe_nonneg.mpr (by positivity)
  have hJ_coercive : ∀ C : ℝ, 0 < C →
      Bornology.IsBounded {w : StrongDual ℝ 𝒲 | fenchelConjugatePredual H w ≤ (C : EReal)} :=
    fun C hC ↦ by
      refine (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ 𝒲)).mpr
        ⟨2 * C + 1, fun w hw ↦ ?_⟩
      rw [Set.mem_ofPred_eq, hJ_sq, EReal.coe_le_coe_iff] at hw
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 1)]
  have hu_star_top : fenchelConjugatePredual H u_star ≠ ⊤ := by
    rw [hJ_sq]
    exact EReal.coe_ne_top _
  obtain ⟨⟨u_star_star, φ, hφ, hlim, hmin0, hJ_lim⟩, _⟩ :=
    exists_weakStar_subseq_isMinOn_constrainedRegFunctional hmetr F E hFE H hJ_nonneg hJ_coercive
      hv hα_pos hα hrate hv_star hu_star_top hu_min
  have hsq_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖u (φ k)‖ ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * ‖u_star_star‖ ^ 2)) := by
    have hsub := hJ_lim.comp hφ.tendsto_atTop
    dsimp only [Function.comp_def] at hsub
    have hev : (fun k ↦ fenchelConjugatePredual H (u (φ k))) =
        fun k ↦ ((((1 / 2 : ℝ) * ‖u (φ k)‖ ^ 2 : ℝ) : EReal)) := by
      ext k
      exact hJ_sq (u (φ k))
    rw [hev, hJ_sq u_star_star] at hsub
    have hcont : ContinuousAt EReal.toReal ((((1 / 2 : ℝ) * ‖u_star_star‖ ^ 2 : ℝ) : EReal)) :=
      EReal.continuousOn_toReal.continuousAt
        ((isOpen_compl_iff.mpr (Set.toFinite {(⊥ : EReal), ⊤}).isClosed).mem_nhds
          (by
            rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩))
    exact (hcont.tendsto.comp hsub).congr fun k ↦ EReal.toReal_coe _
  have hnorm_lim : Tendsto (fun k ↦ ‖u (φ k)‖) atTop (𝓝 ‖u_star_star‖) := by
    have hsq : Tendsto (fun k ↦ ‖u (φ k)‖ ^ 2) atTop (𝓝 (‖u_star_star‖ ^ 2)) := by
      simpa using hsq_lim.const_mul 2
    have hsqrt := (Real.continuous_sqrt.tendsto (‖u_star_star‖ ^ 2)).comp hsq
    dsimp only [Function.comp_def] at hsqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact ⟨u_star_star, φ, hφ, hmin0, hrr (fun k ↦ u (φ k)) u_star_star hlim hnorm_lim⟩

end ConvergenceOfMinimizers

end Papers.arxiv_2112_04591
