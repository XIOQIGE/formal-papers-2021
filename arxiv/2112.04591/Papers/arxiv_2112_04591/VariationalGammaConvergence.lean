module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Burger, "Variational Regularization in Inverse Problems and Machine Learning",
arXiv:2112.04591 (v1), https://arxiv.org/abs/2112.04591. Original paper copyright (c) 2021
Martin Burger, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2112_04591.VariationalWellPosedness
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import TauCeti.Analysis.Normed.Module.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Variational Regularization: Well-Posedness and $\Gamma$-Convergence

This module formalizes the existence, weak-star stability, and $\Gamma$-convergence theory in
Section 3.1 of Martin Burger, *"Variational Regularization in Inverse Problems and Machine
Learning"* (`arXiv:2112.04591v1`, `main.tex`, lines 327--378):

1. **Weak-star lower semicontinuity and well-posedness (Theorem 3.1, lines 331--333)**:
   weak-star lower semicontinuity of $\frac{1}{2}\|Fu - v\|^2$ and $D_\alpha$
   (`Papers.arxiv_2112_04591.lowerSemicontinuous_half_norm_sq_sub_weakDual`,
   `Papers.arxiv_2112_04591.lowerSemicontinuous_tikhonovFunctional_weakDual`), existence of
   Tikhonov minimizers (`Papers.arxiv_2112_04591.exists_mem_tikhonovArgMin`), weak-star closedness
   of the argmin graph (`Papers.arxiv_2112_04591.mem_tikhonovArgMin_of_tendsto_weakStar`), and
   weak-star sequential stability
   (`Papers.arxiv_2112_04591.exists_weakStar_subseq_mem_tikhonovArgMin`).
2. **$\Gamma$-convergence of $D_{\alpha_n}$ and $E_{\alpha_n}$
   (Lemmas 3.3 and 3.4, lines 357--378)**:
   weak-star $\Gamma$-convergence of $D_{\alpha_n}$ to $D_0$ on $\mathrm{dom}(J)$
   (`Papers.arxiv_2112_04591.tikhonovFunctional_le_liminf`,
   `Papers.arxiv_2112_04591.tikhonovFunctional_exists_recovery_of_ne_top`,
   `Papers.arxiv_2112_04591.tikhonovFunctional_tendstoGamma`), weak-star $\Gamma$-convergence and
   equicoercivity of the rescaled functionals $E_{\alpha_n}$ to $E_0$
   (`Papers.arxiv_2112_04591.rescaledTikhonovFunctional_tendstoGamma_of_lsc`,
   `Papers.arxiv_2112_04591.rescaledTikhonovFunctional_tendstoGamma`,
   `Papers.arxiv_2112_04591.rescaledTikhonovFunctional_equicoercive`), a sufficient orthogonal
   divergence criterion
   (`Papers.arxiv_2112_04591.rescaledTikhonovFunctional_tendsto_top_of_orthog`),
   and compiling counterexamples for the two $\Gamma$-limit discrepancies in Section 3.1
   (`Papers.arxiv_2112_04591.erratum_gamma_limit_D_alpha_counterexample`,
   `Papers.arxiv_2112_04591.erratum_rescaled_divergence_liminf_counterexample`).

## Main declarations

- `Papers.arxiv_2112_04591.lowerSemicontinuous_half_norm_sq_sub_weakDual`,
  `Papers.arxiv_2112_04591.lowerSemicontinuous_tikhonovFunctional_weakDual`,
  `Papers.arxiv_2112_04591.exists_mem_tikhonovArgMin`,
  `Papers.arxiv_2112_04591.mem_tikhonovArgMin_of_tendsto_weakStar`,
  `Papers.arxiv_2112_04591.exists_weakStar_subseq_mem_tikhonovArgMin`.
- `Papers.arxiv_2112_04591.tikhonovFunctional_le_liminf`,
  `Papers.arxiv_2112_04591.tikhonovFunctional_exists_recovery_of_ne_top`,
  `Papers.arxiv_2112_04591.tikhonovFunctional_tendstoGamma`,
  `Papers.arxiv_2112_04591.erratum_gamma_limit_D_alpha_counterexample`,
  `Papers.arxiv_2112_04591.rescaledTikhonovFunctional_tendstoGamma_of_lsc`,
  `Papers.arxiv_2112_04591.rescaledTikhonovFunctional_tendstoGamma`,
  `Papers.arxiv_2112_04591.rescaledTikhonovFunctional_equicoercive`,
  `Papers.arxiv_2112_04591.rescaledTikhonovFunctional_tendsto_top_of_orthog`,
  `Papers.arxiv_2112_04591.erratum_rescaled_divergence_liminf_counterexample`.

## Source correspondence

From `main.tex` (Section 3.1, lines 327--378):
- Well-posedness and weak-star stability theorem (lines 331--333):
  `exists_mem_tikhonovArgMin`, `exists_weakStar_subseq_mem_tikhonovArgMin`,
  `mem_tikhonovArgMin_of_tendsto_weakStar`.
- $\Gamma$-convergence of $D_{\alpha_n}$ (lines 357--363):
  `tikhonovFunctional_le_liminf`, `tikhonovFunctional_exists_recovery_of_ne_top`,
  `tikhonovFunctional_tendstoGamma`, `erratum_gamma_limit_D_alpha_counterexample`.
- $\Gamma$-convergence and equicoercivity of $E_{\alpha_n}$ and divergence remark (lines 366--378):
  `rescaledTikhonovFunctional_tendstoGamma_of_lsc`, `rescaledTikhonovFunctional_tendstoGamma`,
  `rescaledTikhonovFunctional_equicoercive`,
  `rescaledTikhonovFunctional_tendsto_top_of_orthog`,
  `erratum_rescaled_divergence_liminf_counterexample`.

## Formalization notes

Two statement discrepancies in Section 3.1 of `arXiv:2112.04591v1` are repaired and documented:
1. **$\Gamma$-limit of $D_{\alpha_n}$ outside $\mathrm{dom}(J)$ (`main.tex` lines 357--363)**:
   When $J : \mathcal{U} \to \mathbb{R} \cup \{+\infty\}$ takes the value $+\infty$, the
   $\Gamma$-limit of $D_{\alpha_n}(u) = \frac{1}{2}\|Fu - v_n\|^2 + \alpha_n J(u)$ equals
   $\frac{1}{2}\|Fu - v^*\|^2$ on $\mathrm{dom}(J)$ rather than everywhere on $\mathcal{U}$. On
   $\mathcal{W} = \mathcal{V} = \mathbb{R}$ with $F = \mathrm{id}$, $H \equiv 0$,
   $J = \delta_{\{0\}}$, $v_n = v^* = 0$, and $\alpha_n = 1/(n+1)$, at $u = 1$ one has
   $D_0(1) = 1/2$ whereas $D_{\alpha_n}(u_n) = +\infty$ eventually along every sequence $u_n \to 1$
   (`Papers.arxiv_2112_04591.erratum_gamma_limit_D_alpha_counterexample`).
2. **Divergence criterion for $E_{\alpha_n}$ (`main.tex` line 376)**:
   The condition $\liminf_{n \to \infty} \|v_n - v^*\|^2 / \alpha_n > 0$ alone does not imply
   that $E_{\alpha_n}$ diverges to the constant functional $+\infty$ (even when the quotient tends
   to $+\infty$): on $\mathcal{W} = \mathcal{V} = \mathbb{R}$ with $F = \mathrm{id}$,
   $J(u) = \frac{1}{2}u^2$, $u^* = v^* = 0$, $v_n = 1/(n+1)$, and $\alpha_n = 1/(n+1)^3$, one has
   $\|v_n - v^*\|^2 / \alpha_n = n + 1 \to +\infty$, yet choosing $u_n = v_n \to 0$ gives
   $E_{\alpha_n}(u_n) = \frac{1}{2}(n+1)^{-2} \to 0$
   (`Papers.arxiv_2112_04591.erratum_rescaled_divergence_liminf_counterexample`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_04591

/-! ### Existence and Weak-Star Stability -/

section WellPosedness

/-- Variational supremum identity $\frac{1}{2}\|z\|^2 = \sup_{y \in \mathcal{V}} \bigl(\langle z, y
\rangle_{\mathcal{V}} - \frac{1}{2}\|y\|^2\bigr)$ on any real inner product space $\mathcal{V}$. -/
private lemma half_norm_sq_eq_iSup {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (z : 𝒱) :
    (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal) =
      ⨆ y : 𝒱, (((inner ℝ z y - (1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)) := by
  refine le_antisymm ?_ (iSup_le fun y ↦ ?_)
  · refine (le_iSup
        (fun y : 𝒱 ↦ (((inner ℝ z y - (1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal))) z).trans_eq' ?_
    rw [real_inner_self_eq_norm_sq, EReal.coe_eq_coe_iff]
    ring
  · rw [EReal.coe_le_coe_iff]
    have hcs : inner ℝ z y ≤ ‖z‖ * ‖y‖ := real_inner_le_norm z y
    nlinarith [sq_nonneg (‖z‖ - ‖y‖)]

/-- Weak-star lower semicontinuity of $u \mapsto \frac{1}{2}\|F u - v\|^2$ on `WeakDual ℝ 𝒲`
when $F$ is the adjoint of $E : \mathcal{V} \toL[\mathbb{R}] \mathcal{W}$. -/
theorem lowerSemicontinuous_half_norm_sq_sub_weakDual {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y)) (v : 𝒱) :
    LowerSemicontinuous
      (fun u : WeakDual ℝ 𝒲 ↦
        (((1 / 2 : ℝ) * ‖F (WeakDual.toStrongDual u) - v‖ ^ 2 : ℝ) : EReal)) := by
  have heq : (fun u : WeakDual ℝ 𝒲 ↦
        (((1 / 2 : ℝ) * ‖F (WeakDual.toStrongDual u) - v‖ ^ 2 : ℝ) : EReal)) =
      fun u : WeakDual ℝ 𝒲 ↦
        ⨆ y : 𝒱, (((u (E y) - inner ℝ v y - (1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)) := by
    ext u
    rw [half_norm_sq_eq_iSup]
    refine iSup_congr fun y ↦ ?_
    rw [inner_sub_left, hFE]
    rfl
  rw [heq]
  refine lowerSemicontinuous_iSup fun y ↦ ?_
  exact (continuous_coe_real_ereal.comp
    (((WeakDual.eval_continuous (E y)).sub continuous_const).sub
      continuous_const)).lowerSemicontinuous

/-- Positive real scaling preserves lower semicontinuity of `EReal`-valued functions that never
take `⊥`. -/
private lemma lowerSemicontinuous_coe_mul {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) (hf_bot : ∀ x : X, f x ≠ ⊥) {α : ℝ} (hα : 0 < α) :
    LowerSemicontinuous (fun x : X ↦ (α : EReal) * f x) := by
  intro x c hc
  induction c using EReal.rec with
  | bot =>
    refine Filter.Eventually.of_forall fun y ↦ ?_
    exact lt_of_le_of_ne bot_le ((EReal.mul_ne_bot (α : EReal) (f y)).mpr
      ⟨.inl (EReal.coe_ne_bot α), .inr (hf_bot y), .inl (EReal.coe_ne_top α),
        .inl (EReal.coe_nonneg.mpr hα.le)⟩).symm
  | top => exact absurd hc not_top_lt
  | coe r =>
    dsimp only at hc
    have hlt : ((r / α : ℝ) : EReal) < f x := by
      induction hfx : f x with
      | bot => exact absurd hfx (hf_bot x)
      | top => exact EReal.coe_lt_top _
      | coe s =>
        rw [hfx, ← EReal.coe_mul, gt_iff_lt, EReal.coe_lt_coe_iff] at hc
        rw [EReal.coe_lt_coe_iff, div_lt_iff₀ hα]
        linarith
    filter_upwards [hf x ((r / α : ℝ) : EReal) hlt] with y hy
    induction hfy : f y with
    | bot => exact absurd hfy (hf_bot y)
    | top =>
      rw [EReal.coe_mul_top_of_pos hα]
      exact EReal.coe_lt_top r
    | coe s =>
      rw [hfy, gt_iff_lt, EReal.coe_lt_coe_iff, div_lt_iff₀ hα] at hy
      rw [← EReal.coe_mul, gt_iff_lt, EReal.coe_lt_coe_iff]
      linarith

/-- Weak-star lower semicontinuity of $D_\alpha(\cdot; v)$ on `WeakDual ℝ 𝒲` for $\alpha \ge 0$
when $J = H^\star$. -/
theorem lowerSemicontinuous_tikhonovFunctional_weakDual {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ) {α : ℝ} (hα : 0 ≤ α) (v : 𝒱) :
    LowerSemicontinuous
      (fun u : WeakDual ℝ 𝒲 ↦
        tikhonovFunctional F (fenchelConjugatePredual H) α v (WeakDual.toStrongDual u)) := by
  have h1 := lowerSemicontinuous_half_norm_sq_sub_weakDual F E hFE v
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simpa [tikhonovFunctional_apply] using h1
  · have h2 : LowerSemicontinuous
        (fun u : WeakDual ℝ 𝒲 ↦
          (α : EReal) * fenchelConjugatePredual H (WeakDual.toStrongDual u)) :=
      lowerSemicontinuous_coe_mul (lowerSemicontinuous_fenchelConjugatePredual H)
        (fun u ↦ fenchelConjugatePredual_ne_bot H (WeakDual.toStrongDual u)) hα_pos
    refine h1.add' h2 fun u ↦ EReal.continuousAt_add (.inr ?_) (.inl (EReal.coe_ne_bot _))
    exact (EReal.mul_ne_bot (α : EReal) (fenchelConjugatePredual H (WeakDual.toStrongDual u))).mpr
      ⟨.inl (EReal.coe_ne_bot α), .inr (fenchelConjugatePredual_ne_bot H (WeakDual.toStrongDual u)),
        .inl (EReal.coe_ne_top α), .inl (EReal.coe_nonneg.mpr hα_pos.le)⟩

/-- Existence of a Tikhonov minimizer: under the standing predual, adjoint, properness,
nonnegativity, and sublevel-boundedness assumptions, $\Phi_\alpha(v)$ is nonempty for every
$v \in \mathcal{V}$ and every $\alpha > 0$. -/
theorem exists_mem_tikhonovArgMin {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_proper : ∃ u₀ : StrongDual ℝ 𝒲, fenchelConjugatePredual H u₀ ≠ ⊤)
    (hJ_coercive : ∀ C : ℝ, 0 < C →
      Bornology.IsBounded {u : StrongDual ℝ 𝒲 | fenchelConjugatePredual H u ≤ (C : EReal)})
    (v : 𝒱) {α : ℝ} (hα : 0 < α) :
    ∃ u : StrongDual ℝ 𝒲, u ∈ tikhonovArgMin F (fenchelConjugatePredual H) α v := by
  let J := fenchelConjugatePredual H
  rcases hJ_proper with ⟨u₀, hu₀⟩
  have hu₀_bot : J u₀ ≠ ⊥ := fenchelConjugatePredual_ne_bot H u₀
  have hJu₀ : J u₀ = ((J u₀).toReal : EReal) := (EReal.coe_toReal hu₀ hu₀_bot).symm
  let M : ℝ := (1 / 2 : ℝ) * ‖F u₀ - v‖ ^ 2 + α * (J u₀).toReal
  have hM_eq : tikhonovFunctional F J α v u₀ = (M : EReal) := by
    rw [tikhonovFunctional_apply, hJu₀, ← EReal.coe_mul, ← EReal.coe_add]
  let S : Set (WeakDual ℝ 𝒲) :=
    {u : WeakDual ℝ 𝒲 | tikhonovFunctional F J α v (WeakDual.toStrongDual u) ≤ (M : EReal)}
  have hu₀_mem : StrongDual.toWeakDual u₀ ∈ S := hM_eq.le
  have hlsc := lowerSemicontinuous_tikhonovFunctional_weakDual F E hFE H hα.le v
  have hS_closed : IsClosed S := hlsc.isClosed_preimage M
  have hS_bdd : Bornology.IsBounded S := by
    have hsub : WeakDual.toStrongDual '' S ⊆
        {u : StrongDual ℝ 𝒲 | J u ≤ ((max (M / α) 1 : ℝ) : EReal)} := by
      rintro _ ⟨u, hu, rfl⟩
      simp only [S, Set.mem_ofPred_eq, tikhonovFunctional_apply] at hu
      have hJu_le : (α : EReal) * J (WeakDual.toStrongDual u) ≤ (M : EReal) := by
        have h0 : (0 : EReal) ≤
            (((1 / 2 : ℝ) * ‖F (WeakDual.toStrongDual u) - v‖ ^ 2 : ℝ) : EReal) :=
          EReal.coe_nonneg.mpr (by positivity)
        calc (α : EReal) * J (WeakDual.toStrongDual u)
            = 0 + (α : EReal) * J (WeakDual.toStrongDual u) := (zero_add _).symm
          _ ≤ (((1 / 2 : ℝ) * ‖F (WeakDual.toStrongDual u) - v‖ ^ 2 : ℝ) : EReal) +
                (α : EReal) * J (WeakDual.toStrongDual u) := add_le_add_left h0 _
          _ ≤ (M : EReal) := hu
      have hJu_top : J (WeakDual.toStrongDual u) ≠ ⊤ := by
        intro htop
        rw [htop, EReal.coe_mul_top_of_pos hα, top_le_iff] at hJu_le
        exact EReal.coe_ne_top M hJu_le
      have hJu_bot : J (WeakDual.toStrongDual u) ≠ ⊥ :=
        fenchelConjugatePredual_ne_bot H (WeakDual.toStrongDual u)
      rw [← EReal.coe_toReal hJu_top hJu_bot, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hJu_le
      change J (WeakDual.toStrongDual u) ≤ ((max (M / α) 1 : ℝ) : EReal)
      rw [← EReal.coe_toReal hJu_top hJu_bot, EReal.coe_le_coe_iff]
      exact ((le_div_iff₀' hα).mpr hJu_le).trans (le_max_left _ _)
    have hbdd_img : Bornology.IsBounded (WeakDual.toStrongDual '' S) :=
      (hJ_coercive (max (M / α) 1) (by positivity)).subset hsub
    rw [← WeakDual.isBounded_toWeakDual_preimage_iff_isBounded]
    refine hbdd_img.subset fun u hu ↦ ⟨StrongDual.toWeakDual u, hu, rfl⟩
  have hS_compact : IsCompact S := WeakDual.isCompact_of_bounded_of_closed hS_bdd hS_closed
  obtain ⟨u_min, _, hu_min⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨StrongDual.toWeakDual u₀, hu₀_mem⟩ hS_compact (hlsc.lowerSemicontinuousOn S)
  refine ⟨WeakDual.toStrongDual u_min, ?_⟩
  rw [mem_tikhonovArgMin_iff]
  intro u'
  by_cases hu'S : StrongDual.toWeakDual u' ∈ S
  · exact hu_min hu'S
  · simp only [S, Set.mem_ofPred_eq, not_le] at hu'S
    have hmin_le : tikhonovFunctional F J α v (WeakDual.toStrongDual u_min) ≤ (M : EReal) :=
      (hu_min hu₀_mem).trans hM_eq.le
    exact hmin_le.trans hu'S.le

/-- Liminf inequality for the quadratic discrepancy along weak-star convergent sequences with
strongly convergent data: if $u_n \rightharpoonup^* u$ in `WeakDual ℝ 𝒲` and $v_n \to v^*$ in
$\mathcal{V}$, then $\frac{1}{2}\|F u - v^*\|^2 \le \liminf_{n \to \infty}
\frac{1}{2}\|F u_n - v_n\|^2$. -/
private lemma half_norm_sq_le_liminf_weakStar {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {u : ℕ → WeakDual ℝ 𝒲} {u₀ : WeakDual ℝ 𝒲} (hu : Tendsto u atTop (𝓝 u₀)) :
    (((1 / 2 : ℝ) * ‖F (WeakDual.toStrongDual u₀) - v_star‖ ^ 2 : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦
        (((1 / 2 : ℝ) * ‖F (WeakDual.toStrongDual (u n)) - v n‖ ^ 2 : ℝ) : EReal)) atTop := by
  rw [half_norm_sq_eq_iSup]
  refine iSup_le fun y ↦ ?_
  have htend : Tendsto
      (fun n : ℕ ↦
        (((inner ℝ (F (WeakDual.toStrongDual (u n)) - v n) y - (1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) :
          EReal)))
      atTop
      (𝓝 (((inner ℝ (F (WeakDual.toStrongDual u₀) - v_star) y - (1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) :
        EReal))) := by
    refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
    have hev : (fun n : ℕ ↦ inner ℝ (F (WeakDual.toStrongDual (u n)) - v n) y -
        (1 / 2 : ℝ) * ‖y‖ ^ 2) =
        fun n : ℕ ↦ (u n) (E y) - inner ℝ (v n) y - (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      ext n
      rw [inner_sub_left, hFE]
      rfl
    rw [hev, inner_sub_left, hFE]
    exact (((WeakDual.eval_continuous (E y)).tendsto u₀).comp hu |>.sub
      ((continuous_id.inner continuous_const).tendsto v_star |>.comp hv)).sub tendsto_const_nhds
  rw [← htend.liminf_eq]
  refine liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [EReal.coe_le_coe_iff]
  have hcs := real_inner_le_norm (F (WeakDual.toStrongDual (u n)) - v n) y
  nlinarith [sq_nonneg (‖F (WeakDual.toStrongDual (u n)) - v n‖ - ‖y‖)]

/-- Weak-star closedness of the Tikhonov argmin graph: if $\alpha > 0$, $v_n \to v$ strongly in
$\mathcal{V}$, $u_n \in \Phi_\alpha(v_n)$ for all $n$, and $u_n \rightharpoonup^* u$ in
`WeakDual ℝ 𝒲`, then $u \in \Phi_\alpha(v)$. -/
theorem mem_tikhonovArgMin_of_tendsto_weakStar {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ) {α : ℝ} (hα : 0 < α)
    {v : ℕ → 𝒱} {v₀ : 𝒱} (hv : Tendsto v atTop (𝓝 v₀))
    {u : ℕ → StrongDual ℝ 𝒲}
    (hu_min : ∀ n : ℕ, u n ∈ tikhonovArgMin F (fenchelConjugatePredual H) α (v n))
    {u₀ : StrongDual ℝ 𝒲}
    (hu_lim : Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual u₀))) :
    u₀ ∈ tikhonovArgMin F (fenchelConjugatePredual H) α v₀ := by
  let J := fenchelConjugatePredual H
  rw [mem_tikhonovArgMin_iff]
  intro w
  have h1 := half_norm_sq_le_liminf_weakStar F E hFE hv hu_lim
  have h2 : (α : EReal) * J u₀ ≤
      liminf (fun n : ℕ ↦ (α : EReal) * J (u n)) atTop := by
    have hlsc2 := lowerSemicontinuous_coe_mul (lowerSemicontinuous_fenchelConjugatePredual H)
      (fun x ↦ fenchelConjugatePredual_ne_bot H (WeakDual.toStrongDual x)) hα
    exact (hlsc2.le_liminf (StrongDual.toWeakDual u₀)).trans
      (hu_lim.liminf_le_liminf_comp
        (u := fun x : WeakDual ℝ 𝒲 ↦ (α : EReal) * J (WeakDual.toStrongDual x)))
  have h3 : liminf (fun n : ℕ ↦ tikhonovFunctional F J α (v n) (u n)) atTop ≤
      tikhonovFunctional F J α v₀ w := by
    rcases eq_or_ne (J w) ⊤ with hwt | hwt
    · rw [tikhonovFunctional_apply, hwt, EReal.coe_mul_top_of_pos hα,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · have hwbot : J w ≠ ⊥ := fenchelConjugatePredual_ne_bot H w
      have hw_lim : Tendsto (fun n : ℕ ↦ tikhonovFunctional F J α (v n) w) atTop
          (𝓝 (tikhonovFunctional F J α v₀ w)) := by
        simp only [tikhonovFunctional_apply]
        rw [← EReal.coe_toReal hwt hwbot, ← EReal.coe_mul]
        simp only [← EReal.coe_add]
        have hcont : Continuous (fun y : 𝒱 ↦
            ((((1 / 2 : ℝ) * ‖F w - y‖ ^ 2 + α * (J w).toReal : ℝ) : EReal))) :=
          continuous_coe_real_ereal.comp
            (((continuous_const.sub continuous_id).norm.pow 2).const_mul (1 / 2 : ℝ) |>.add
              continuous_const)
        exact (hcont.tendsto v₀).comp hv
      rw [← hw_lim.liminf_eq]
      exact liminf_le_liminf (Filter.Eventually.of_forall fun n ↦
        (mem_tikhonovArgMin_iff.mp (hu_min n)) w)
  calc tikhonovFunctional F J α v₀ u₀
      ≤ liminf (fun n : ℕ ↦
          (((1 / 2 : ℝ) * ‖F (u n) - v n‖ ^ 2 : ℝ) : EReal)) atTop +
          liminf (fun n : ℕ ↦ (α : EReal) * J (u n)) atTop := add_le_add h1 h2
    _ ≤ liminf (fun n : ℕ ↦ tikhonovFunctional F J α (v n) (u n)) atTop := EReal.le_liminf_add
    _ ≤ tikhonovFunctional F J α v₀ w := h3

/-- Weak-star sequential stability of Tikhonov regularization: if $\alpha > 0$, $v_n \to v$
strongly in $\mathcal{V}$, and $u_n \in \Phi_\alpha(v_n)$ for all $n$, then $(u_n)$ admits a
weak-star convergent subsequence $u_{n_k} \rightharpoonup^* u$ and every weak-star cluster point
satisfies $u \in \Phi_\alpha(v)$. -/
theorem exists_weakStar_subseq_mem_tikhonovArgMin {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (hmetr : ∀ s : Set (WeakDual ℝ 𝒲),
      Bornology.IsBounded s → TopologicalSpace.MetrizableSpace s)
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_proper : ∃ u₀ : StrongDual ℝ 𝒲, fenchelConjugatePredual H u₀ ≠ ⊤)
    (hJ_coercive : ∀ C : ℝ, 0 < C →
      Bornology.IsBounded {u : StrongDual ℝ 𝒲 | fenchelConjugatePredual H u ≤ (C : EReal)})
    {α : ℝ} (hα : 0 < α) {v : ℕ → 𝒱} {v₀ : 𝒱} (hv : Tendsto v atTop (𝓝 v₀))
    {u : ℕ → StrongDual ℝ 𝒲}
    (hu_min : ∀ n : ℕ, u n ∈ tikhonovArgMin F (fenchelConjugatePredual H) α (v n)) :
    (∃ (u_lim : StrongDual ℝ 𝒲) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun k ↦ StrongDual.toWeakDual (u (φ k))) atTop
          (𝓝 (StrongDual.toWeakDual u_lim)) ∧
        u_lim ∈ tikhonovArgMin F (fenchelConjugatePredual H) α v₀) ∧
      (∀ (u_lim : StrongDual ℝ 𝒲) (φ : ℕ → ℕ),
        Tendsto φ atTop atTop →
          Tendsto (fun k ↦ StrongDual.toWeakDual (u (φ k))) atTop
            (𝓝 (StrongDual.toWeakDual u_lim)) →
          u_lim ∈ tikhonovArgMin F (fenchelConjugatePredual H) α v₀) := by
  let J := fenchelConjugatePredual H
  have hcluster : ∀ (u_lim : StrongDual ℝ 𝒲) (φ : ℕ → ℕ),
      Tendsto φ atTop atTop →
        Tendsto (fun k ↦ StrongDual.toWeakDual (u (φ k))) atTop
          (𝓝 (StrongDual.toWeakDual u_lim)) →
        u_lim ∈ tikhonovArgMin F J α v₀ := fun u_lim φ hφ hlim ↦
    mem_tikhonovArgMin_of_tendsto_weakStar F E hFE H hα (hv.comp hφ)
      (fun k ↦ hu_min (φ k)) hlim
  refine ⟨?_, hcluster⟩
  rcases hJ_proper with ⟨u₀, hu₀⟩
  have hu₀_bot : J u₀ ≠ ⊥ := fenchelConjugatePredual_ne_bot H u₀
  obtain ⟨R_v, hR_v⟩ : ∃ R_v : ℝ, ∀ n : ℕ, ‖v n‖ ≤ R_v := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : 𝒱)).mp
      hv.cauchySeq.isBounded_range
    exact ⟨max R 0, fun n ↦ (mem_closedBall_zero_iff.mp (hR ⟨n, rfl⟩)).trans (le_max_left R 0)⟩
  let C : ℝ := max (((1 / 2 : ℝ) * (‖F u₀‖ + max R_v 0) ^ 2 + α * (J u₀).toReal) / α) 1
  have hC_pos : 0 < C := by positivity
  have hu_sub : Set.range u ⊆ {w : StrongDual ℝ 𝒲 | J w ≤ (C : EReal)} := by
    rintro _ ⟨n, rfl⟩
    have hmin := (mem_tikhonovArgMin_iff.mp (hu_min n)) u₀
    simp only [tikhonovFunctional_apply] at hmin
    have hJu_le : (α : EReal) * J (u n) ≤
        (((1 / 2 : ℝ) * (‖F u₀‖ + max R_v 0) ^ 2 + α * (J u₀).toReal : ℝ) : EReal) := by
      have h0 : (0 : EReal) ≤ (((1 / 2 : ℝ) * ‖F (u n) - v n‖ ^ 2 : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (by positivity)
      calc (α : EReal) * J (u n)
          = 0 + (α : EReal) * J (u n) := (zero_add _).symm
        _ ≤ (((1 / 2 : ℝ) * ‖F (u n) - v n‖ ^ 2 : ℝ) : EReal) + (α : EReal) * J (u n) :=
            add_le_add_left h0 _
        _ ≤ (((1 / 2 : ℝ) * ‖F u₀ - v n‖ ^ 2 : ℝ) : EReal) + (α : EReal) * J u₀ := hmin
        _ ≤ (((1 / 2 : ℝ) * (‖F u₀‖ + max R_v 0) ^ 2 + α * (J u₀).toReal : ℝ) : EReal) := by
            have hu₀' : J u₀ ≠ ⊤ := hu₀
            conv_lhs => rw [← EReal.coe_toReal hu₀' hu₀_bot, ← EReal.coe_mul, ← EReal.coe_add]
            rw [EReal.coe_le_coe_iff]
            have hnorm : ‖F u₀ - v n‖ ≤ ‖F u₀‖ + max R_v 0 := by
              linarith [norm_sub_le (F u₀) (v n), hR_v n, le_max_left R_v 0]
            have hsq : ‖F u₀ - v n‖ ^ 2 ≤ (‖F u₀‖ + max R_v 0) ^ 2 := by
              nlinarith [norm_nonneg (F u₀ - v n)]
            linarith
    have hJu_top : J (u n) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_mul_top_of_pos hα, top_le_iff] at hJu_le
      exact EReal.coe_ne_top _ hJu_le
    have hJu_bot : J (u n) ≠ ⊥ := fenchelConjugatePredual_ne_bot H (u n)
    rw [← EReal.coe_toReal hJu_top hJu_bot, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hJu_le
    rw [Set.mem_ofPred_eq, ← EReal.coe_toReal hJu_top hJu_bot, EReal.coe_le_coe_iff]
    exact ((le_div_iff₀' hα).mpr hJu_le).trans (le_max_left _ _)
  obtain ⟨R_u, hR_u⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ 𝒲)).mp
    ((hJ_coercive C hC_pos).subset hu_sub)
  obtain ⟨u_lim, φ, hφ, hlim⟩ := exists_weakStar_subseq_of_bounded hmetr u
    (fun n ↦ mem_closedBall_zero_iff.mp (hR_u ⟨n, rfl⟩))
  exact ⟨u_lim, φ, hφ, hlim, hcluster u_lim φ hφ.tendsto_atTop hlim⟩

end WellPosedness

/-! ### $\Gamma$-Convergence and Asymptotic Regularization -/

section GammaConvergence

/-- Liminf inequality for $D_{\alpha_n}$: if $v_n \to v^*$ in $\mathcal{V}$, $\alpha_n \ge 0$,
$J = H^\star$ is nonnegative, and $u_n \rightharpoonup^* u$ in `WeakDual ℝ 𝒲`, then
$D_0(u) \le \liminf_{n \to \infty} D_{\alpha_n}(u_n)$. -/
theorem tikhonovFunctional_le_liminf {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_nonneg : ∀ u : StrongDual ℝ 𝒲, 0 ≤ fenchelConjugatePredual H u)
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα : ∀ n : ℕ, 0 ≤ α n)
    {u : ℕ → WeakDual ℝ 𝒲} {u₀ : WeakDual ℝ 𝒲} (hu : Tendsto u atTop (𝓝 u₀)) :
    ((limitDiscrepancy F v_star (WeakDual.toStrongDual u₀) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦
        tikhonovFunctional F (fenchelConjugatePredual H) (α n) (v n)
          (WeakDual.toStrongDual (u n))) atTop := by
  refine (half_norm_sq_le_liminf_weakStar F E hFE hv hu).trans (liminf_le_liminf ?_)
  refine Filter.Eventually.of_forall fun n ↦ ?_
  simp only [tikhonovFunctional_apply]
  have hnonneg : (0 : EReal) ≤
      (α n : EReal) * fenchelConjugatePredual H (WeakDual.toStrongDual (u n)) :=
    EReal.mul_nonneg (EReal.coe_nonneg.mpr (hα n)) (hJ_nonneg _)
  exact le_add_of_nonneg_right hnonneg

/-- Recovery sequence for $D_{\alpha_n}$ on $\mathrm{dom}(J)$: if $v_n \to v^*$, $\alpha_n \to 0$,
and $J(u) \neq \top$, then the constant sequence $u_n = u$ satisfies
$\limsup_{n \to \infty} D_{\alpha_n}(u) \le D_0(u)$. -/
theorem tikhonovFunctional_exists_recovery_of_ne_top {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (H : 𝒲 → ℝ)
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0))
    {u : WeakDual ℝ 𝒲} (hu : fenchelConjugatePredual H (WeakDual.toStrongDual u) ≠ ⊤) :
    ∃ seq : ℕ → WeakDual ℝ 𝒲,
      Tendsto seq atTop (𝓝 u) ∧
        limsup (fun n : ℕ ↦
          tikhonovFunctional F (fenchelConjugatePredual H) (α n) (v n)
            (WeakDual.toStrongDual (seq n))) atTop ≤
          ((limitDiscrepancy F v_star (WeakDual.toStrongDual u) : ℝ) : EReal) := by
  let J := fenchelConjugatePredual H
  have hubot : J (WeakDual.toStrongDual u) ≠ ⊥ :=
    fenchelConjugatePredual_ne_bot H (WeakDual.toStrongDual u)
  refine ⟨fun _ ↦ u, tendsto_const_nhds, ?_⟩
  have htend : Tendsto
      (fun n : ℕ ↦
        tikhonovFunctional F J (α n) (v n) (WeakDual.toStrongDual u))
      atTop
      (𝓝 ((limitDiscrepancy F v_star (WeakDual.toStrongDual u) : ℝ) : EReal)) := by
    have hfun : (fun n : ℕ ↦
          tikhonovFunctional F J (α n) (v n) (WeakDual.toStrongDual u)) =
        fun n : ℕ ↦
          ((((1 / 2 : ℝ) * ‖F (WeakDual.toStrongDual u) - v n‖ ^ 2 +
            α n * (J (WeakDual.toStrongDual u)).toReal : ℝ) : EReal)) := by
      ext n
      simp only [tikhonovFunctional_apply]
      have hu' : J (WeakDual.toStrongDual u) ≠ ⊤ := hu
      conv_lhs => rw [← EReal.coe_toReal hu' hubot, ← EReal.coe_mul, ← EReal.coe_add]
    rw [hfun, limitDiscrepancy_apply]
    refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
    have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ‖F (WeakDual.toStrongDual u) - v n‖ ^ 2)
        atTop (𝓝 ((1 / 2 : ℝ) * ‖F (WeakDual.toStrongDual u) - v_star‖ ^ 2)) := by
      have hc : Continuous (fun y : 𝒱 ↦
          (1 / 2 : ℝ) * ‖F (WeakDual.toStrongDual u) - y‖ ^ 2) :=
        ((continuous_const.sub continuous_id).norm.pow 2).const_mul (1 / 2 : ℝ)
      exact (hc.tendsto v_star).comp hv
    have h2 : Tendsto (fun n : ℕ ↦ α n * (J (WeakDual.toStrongDual u)).toReal) atTop (𝓝 0) := by
      simpa using hα.mul_const (J (WeakDual.toStrongDual u)).toReal
    simpa using h1.add h2
  exact htend.limsup_eq.le

/-- Weak-star $\Gamma$-convergence of $D_{\alpha_n}$ to $D_0$ when $J = H^\star$ is finite-valued
everywhere ($\mathrm{dom}(J) = \mathcal{U}$), $v_n \to v^*$, $\alpha_n \ge 0$, and
$\alpha_n \to 0$. -/
theorem tikhonovFunctional_tendstoGamma {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_nonneg : ∀ u : StrongDual ℝ 𝒲, 0 ≤ fenchelConjugatePredual H u)
    (hJ_finite : ∀ u : StrongDual ℝ 𝒲, fenchelConjugatePredual H u ≠ ⊤)
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα_nonneg : ∀ n : ℕ, 0 ≤ α n) (hα : Tendsto α atTop (𝓝 0)) :
    TauCeti.TendstoGamma
      (fun n (u : WeakDual ℝ 𝒲) ↦
        tikhonovFunctional F (fenchelConjugatePredual H) (α n) (v n) (WeakDual.toStrongDual u))
      (fun u : WeakDual ℝ 𝒲 ↦
        ((limitDiscrepancy F v_star (WeakDual.toStrongDual u) : ℝ) : EReal)) where
  le_liminf _ _ hu := tikhonovFunctional_le_liminf F E hFE H hJ_nonneg hv hα_nonneg hu
  exists_tendsto_limsup_le u :=
    tikhonovFunctional_exists_recovery_of_ne_top F H hv hα (hJ_finite (WeakDual.toStrongDual u))

/-- Counterexample showing that when $J : \mathcal{U} \to \mathbb{R} \cup \{+\infty\}$ takes
$+\infty$ outside $\mathrm{dom}(J)$, $D_{\alpha_n}$ does not $\Gamma$-converge to
$D_0(u) = \frac{1}{2}\|Fu - v^*\|^2$ on all of $\mathcal{U}$: on $\mathcal{W} = \mathcal{V} =
\mathbb{R}$ with $F = \mathrm{id}$, $H \equiv 0$, $J = \delta_{\{0\}}$, $v_n = v^* = 0$, and
$\alpha_n = 1/(n+1)$, all predual, positivity, and coercivity hypotheses hold, yet no recovery
sequence exists at $u = 1$. -/
theorem erratum_gamma_limit_D_alpha_counterexample :
    let E : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let F : StrongDual ℝ ℝ →L[ℝ] ℝ := adjointFromPredual E
    let H : ℝ → ℝ := fun _ ↦ 0
    let J := fenchelConjugatePredual H
    let v : ℕ → ℝ := fun _ ↦ 0
    let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    (∃ u₀ : StrongDual ℝ ℝ, J u₀ ≠ ⊤) ∧
      (∀ u : StrongDual ℝ ℝ, 0 ≤ J u) ∧
      (∀ C : ℝ, 0 < C → Bornology.IsBounded {u : StrongDual ℝ ℝ | J u ≤ (C : EReal)}) ∧
      Tendsto v atTop (𝓝 (0 : ℝ)) ∧
      (∀ n : ℕ, 0 < α n) ∧
      Tendsto α atTop (𝓝 (0 : ℝ)) ∧
      ¬ TauCeti.TendstoGamma
        (fun n (u : WeakDual ℝ ℝ) ↦
          tikhonovFunctional F J (α n) (v n) (WeakDual.toStrongDual u))
        (fun u : WeakDual ℝ ℝ ↦
          ((limitDiscrepancy F 0 (WeakDual.toStrongDual u) : ℝ) : EReal)) := by
  dsimp only
  let E : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let F : StrongDual ℝ ℝ →L[ℝ] ℝ := adjointFromPredual E
  let H : ℝ → ℝ := fun _ ↦ 0
  let J := fenchelConjugatePredual H
  have hJ0 : J 0 = 0 := by
    refine le_antisymm ?_
      (fenchelConjugatePredual_nonneg_of_apply_zero_nonpos (H := H) le_rfl 0)
    simp only [J, fenchelConjugatePredual_apply, H]
    exact iSup_le fun _ ↦ by simp
  have hJ_top_of_ne : ∀ u : StrongDual ℝ ℝ, u ≠ 0 → J u = ⊤ := by
    intro u hu
    have hu1 : u (1 : ℝ) ≠ 0 := by
      intro h0
      apply hu
      refine ContinuousLinearMap.ext fun x ↦ ?_
      conv_lhs => rw [show x = x • (1 : ℝ) by simp, map_smul, h0, smul_zero]
      rw [zero_apply]
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot => exact bot_lt_iff_ne_bot.mpr (fenchelConjugatePredual_ne_bot H u)
    | top => exact (lt_irrefl ⊤ hc).elim
    | coe M =>
      let w : ℝ := (M + 1) / u (1 : ℝ)
      have hlt : (M : EReal) < ((u w : ℝ) : EReal) - (H w : EReal) := by
        have hw : u w = M + 1 := by
          conv_lhs =>
            rw [show w = w • (1 : ℝ) by simp, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu1]
        simp only [H, EReal.coe_zero, sub_zero, hw, EReal.coe_lt_coe_iff]
        linarith
      exact hlt.trans_le
        (TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ ℝ).flip (fun x : ℝ ↦ (H x : EReal)) w u)
  refine ⟨⟨0, by change J 0 ≠ ⊤; rw [hJ0]; exact EReal.coe_ne_top 0⟩,
    fenchelConjugatePredual_nonneg_of_apply_zero_nonpos (H := H) le_rfl,
    fun C _ ↦ ?_, tendsto_const_nhds, fun n ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  · refine (Bornology.isBounded_singleton (x := (0 : StrongDual ℝ ℝ))).subset fun u hu ↦ ?_
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    have hu' : J u ≤ (C : EReal) := hu
    rw [hJ_top_of_ne u hne, top_le_iff] at hu'
    exact EReal.coe_ne_top C hu'
  · intro hgamma
    let u₁ : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)
    obtain ⟨seq, hseq_lim, hseq_sup⟩ := hgamma.exists_tendsto_limsup_le u₁
    have hlim1 : Tendsto (fun n : ℕ ↦ seq n (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
      ((WeakDual.eval_continuous (1 : ℝ)).tendsto u₁).comp hseq_lim
    have hev_top : ∀ᶠ n : ℕ in atTop,
        tikhonovFunctional F J (1 / ((n : ℝ) + 1)) 0 (WeakDual.toStrongDual (seq n)) = ⊤ := by
      filter_upwards [hlim1.eventually_ne one_ne_zero] with n hn
      have hne : WeakDual.toStrongDual (seq n) ≠ 0 := by
        intro h0
        apply hn
        exact congrArg (fun f : StrongDual ℝ ℝ ↦ f (1 : ℝ)) h0
      simp only [tikhonovFunctional_apply, hJ_top_of_ne _ hne,
        EReal.coe_mul_top_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)),
        EReal.coe_add_top]
    have hsup_eq : limsup
        (fun n : ℕ ↦ tikhonovFunctional F J (1 / ((n : ℝ) + 1)) 0 (WeakDual.toStrongDual (seq n)))
        atTop = ⊤ := by
      rw [limsup_congr hev_top, limsup_const]
    rw [hsup_eq, top_le_iff] at hseq_sup
    exact EReal.coe_ne_top _ hseq_sup

/-- Weak-star $\Gamma$-convergence of the rescaled Tikhonov functionals
$E_{\alpha_n}(u) = \frac{1}{2\alpha_n}\|Fu - v_n\|^2 + J(u)$ to $E_0$ for any weak-star lower
semicontinuous nonnegative regularization functional $J : \mathcal{W}^* \to \mathbb{R} \cup
\{+\infty\}$ with $J > -\infty$: if $v_n \to v^*$ in $\mathcal{V}$, $\alpha_n > 0$,
$\alpha_n \to 0$, and $\|v_n - v^*\|^2 / \alpha_n \to 0$, then $E_{\alpha_n} \xrightarrow{\Gamma}
E_0$ in `WeakDual ℝ 𝒲`. -/
theorem rescaledTikhonovFunctional_tendstoGamma_of_lsc {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (J : StrongDual ℝ 𝒲 → EReal)
    (hJ_lsc : LowerSemicontinuous (fun u : WeakDual ℝ 𝒲 ↦ J (WeakDual.toStrongDual u)))
    (hJ_nonneg : ∀ u : StrongDual ℝ 𝒲, 0 ≤ J u)
    (hJ_bot : ∀ u : StrongDual ℝ 𝒲, J u ≠ ⊥)
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop (𝓝 0)) :
    TauCeti.TendstoGamma
      (fun n (u : WeakDual ℝ 𝒲) ↦
        rescaledTikhonovFunctional F J (α n) (v n) (WeakDual.toStrongDual u))
      (fun u : WeakDual ℝ 𝒲 ↦
        constrainedRegFunctional F J v_star (WeakDual.toStrongDual u)) where
  le_liminf u₀ u hu := by
    by_cases hFeq : F (WeakDual.toStrongDual u₀) = v_star
    · rw [constrainedRegFunctional_of_eq hFeq]
      refine ((hJ_lsc.le_liminf u₀).trans (hu.liminf_le_liminf_comp
        (u := fun x : WeakDual ℝ 𝒲 ↦ J (WeakDual.toStrongDual x)))).trans (liminf_le_liminf ?_)
      refine Filter.Eventually.of_forall fun n ↦ ?_
      simp only [rescaledTikhonovFunctional_apply]
      have hαn := hα_pos n
      exact le_add_of_nonneg_left (EReal.coe_nonneg.mpr (by positivity))
    · rw [constrainedRegFunctional_of_ne hFeq, top_le_iff]
      let y : 𝒱 := F (WeakDual.toStrongDual u₀) - v_star
      have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hFeq))
      have hinner_lim : Tendsto
          (fun n : ℕ ↦ inner ℝ (F (WeakDual.toStrongDual (u n)) - v n) y)
          atTop (𝓝 (‖y‖ ^ 2)) := by
        have hev : (fun n : ℕ ↦ inner ℝ (F (WeakDual.toStrongDual (u n)) - v n) y) =
            fun n : ℕ ↦ (u n) (E y) - inner ℝ (v n) y := by
          ext n
          rw [inner_sub_left, hFE]
          rfl
        rw [hev, ← real_inner_self_eq_norm_sq]
        have hy_eq : inner ℝ y y = u₀ (E y) - inner ℝ v_star y := by
          simp only [y, inner_sub_left, hFE]
          rfl
        rw [hy_eq]
        exact (((WeakDual.eval_continuous (E y)).tendsto u₀).comp hu).sub
          ((continuous_id.inner continuous_const).tendsto v_star |>.comp hv)
      have hev_ge : ∀ᶠ n : ℕ in atTop,
          (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤ inner ℝ (F (WeakDual.toStrongDual (u n)) - v n) y :=
        hinner_lim.eventually
          (le_mem_nhds (show (1 / 2 : ℝ) * ‖y‖ ^ 2 < ‖y‖ ^ 2 by nlinarith [hy_pos]))
      have hdiv_top : Tendsto (fun n : ℕ ↦ ((‖y‖ ^ 2 / (8 * α n) : ℝ) : EReal)) atTop (𝓝 ⊤) := by
        rw [EReal.tendsto_nhds_top_iff_real]
        intro M
        have hpos_eps : 0 < ‖y‖ ^ 2 / (8 * (max M 1)) := by positivity
        filter_upwards [hα.eventually (gt_mem_nhds hpos_eps)] with n hn
        have hαn := hα_pos n
        have hM1 : M ≤ max M 1 := le_max_left M 1
        have hmax_pos : 0 < max M 1 := by positivity
        have h1 : 8 * α n * max M 1 < ‖y‖ ^ 2 := by
          have := (lt_div_iff₀ (by positivity : 0 < 8 * max M 1)).mp hn
          linarith
        have h2 : max M 1 < ‖y‖ ^ 2 / (8 * α n) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        exact EReal.coe_lt_coe_iff.mpr (hM1.trans_lt h2)
      refine eq_top_iff.mpr ?_
      rw [← hdiv_top.liminf_eq]
      refine liminf_le_liminf ?_
      filter_upwards [hev_ge] with n hn
      simp only [rescaledTikhonovFunctional_apply]
      have hJ0 : (0 : EReal) ≤ J (WeakDual.toStrongDual (u n)) := hJ_nonneg _
      refine (le_add_of_nonneg_right hJ0).trans' ?_
      rw [EReal.coe_le_coe_iff]
      have hcs : inner ℝ (F (WeakDual.toStrongDual (u n)) - v n) y ≤
          ‖F (WeakDual.toStrongDual (u n)) - v n‖ * ‖y‖ :=
        real_inner_le_norm _ _
      have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hFeq)
      have hnorm_ge : ‖y‖ / 2 ≤ ‖F (WeakDual.toStrongDual (u n)) - v n‖ := by
        nlinarith
      have hsq_ge : ‖y‖ ^ 2 / 4 ≤ ‖F (WeakDual.toStrongDual (u n)) - v n‖ ^ 2 := by
        nlinarith [norm_nonneg (F (WeakDual.toStrongDual (u n)) - v n)]
      have hαn := hα_pos n
      rw [div_le_iff₀ (by positivity)]
      have hmul : (1 / (2 * α n)) * ‖F (WeakDual.toStrongDual (u n)) - v n‖ ^ 2 * (8 * α n) =
          4 * ‖F (WeakDual.toStrongDual (u n)) - v n‖ ^ 2 := by
        have hα0 : α n ≠ 0 := hαn.ne'
        field_simp
        ring
      linarith
  exists_tendsto_limsup_le u₀ := by
    refine ⟨fun _ ↦ u₀, tendsto_const_nhds, ?_⟩
    by_cases hFeq : F (WeakDual.toStrongDual u₀) = v_star
    · rw [constrainedRegFunctional_of_eq hFeq]
      rcases eq_or_ne (J (WeakDual.toStrongDual u₀)) ⊤ with htop | htop
      · simp [htop]
      · have hbot : J (WeakDual.toStrongDual u₀) ≠ ⊥ := hJ_bot (WeakDual.toStrongDual u₀)
        have htend : Tendsto
            (fun n : ℕ ↦
              rescaledTikhonovFunctional F J (α n) (v n) (WeakDual.toStrongDual u₀))
            atTop (𝓝 (J (WeakDual.toStrongDual u₀))) := by
          have hfun : (fun n : ℕ ↦
                rescaledTikhonovFunctional F J (α n) (v n) (WeakDual.toStrongDual u₀)) =
              fun n : ℕ ↦
                ((((1 / 2 : ℝ) * (‖v n - v_star‖ ^ 2 / α n) +
                  (J (WeakDual.toStrongDual u₀)).toReal : ℝ) : EReal)) := by
            ext n
            simp only [rescaledTikhonovFunctional_apply, hFeq, norm_sub_rev v_star (v n)]
            conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]
            rw [EReal.coe_eq_coe_iff]
            ring
          rw [hfun, ← EReal.coe_toReal htop hbot]
          refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
          simpa using (hrate.const_mul (1 / 2 : ℝ)).add tendsto_const_nhds
        exact htend.limsup_eq.le
    · rw [constrainedRegFunctional_of_ne hFeq]
      exact le_top

/-- Weak-star $\Gamma$-convergence of the rescaled Tikhonov functionals
$E_{\alpha_n}(u) = \frac{1}{2\alpha_n}\|Fu - v_n\|^2 + J(u)$ to $E_0$: if $v_n \to v^*$ in
$\mathcal{V}$, $\alpha_n > 0$, $\alpha_n \to 0$, and $\|v_n - v^*\|^2 / \alpha_n \to 0$, then
$E_{\alpha_n} \xrightarrow{\Gamma} E_0$ in `WeakDual ℝ 𝒲`. -/
theorem rescaledTikhonovFunctional_tendstoGamma {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    (H : 𝒲 → ℝ)
    (hJ_nonneg : ∀ u : StrongDual ℝ 𝒲, 0 ≤ fenchelConjugatePredual H u)
    {v : ℕ → 𝒱} {v_star : 𝒱} (hv : Tendsto v atTop (𝓝 v_star))
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop (𝓝 0)) :
    TauCeti.TendstoGamma
      (fun n (u : WeakDual ℝ 𝒲) ↦
        rescaledTikhonovFunctional F (fenchelConjugatePredual H) (α n) (v n)
          (WeakDual.toStrongDual u))
      (fun u : WeakDual ℝ 𝒲 ↦
        constrainedRegFunctional F (fenchelConjugatePredual H) v_star
          (WeakDual.toStrongDual u)) :=
  rescaledTikhonovFunctional_tendstoGamma_of_lsc F E hFE (fenchelConjugatePredual H)
    (lowerSemicontinuous_fenchelConjugatePredual H) hJ_nonneg
    (fenchelConjugatePredual_ne_bot H) hv hα_pos hα hrate

/-- Equicoercivity of the rescaled Tikhonov functionals $E_{\alpha_n}$ on `WeakDual ℝ 𝒲` when
$\alpha_n > 0$ and $J = H^\star$ has bounded positive sublevel sets. -/
theorem rescaledTikhonovFunctional_equicoercive {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (H : 𝒲 → ℝ)
    (hJ_coercive : ∀ C : ℝ, 0 < C →
      Bornology.IsBounded {u : StrongDual ℝ 𝒲 | fenchelConjugatePredual H u ≤ (C : EReal)})
    (v : ℕ → 𝒱) {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) :
    TauCeti.Equicoercive
      (fun n (u : WeakDual ℝ 𝒲) ↦
        rescaledTikhonovFunctional F (fenchelConjugatePredual H) (α n) (v n)
          (WeakDual.toStrongDual u)) := by
  rw [TauCeti.equicoercive_def]
  intro t
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ 𝒲)).mp
    (hJ_coercive (max t 1) (by positivity))
  refine ⟨WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ 𝒲) r,
    WeakDual.isCompact_closedBall 0 r, fun n u hu ↦ ?_⟩
  simp only [rescaledTikhonovFunctional_apply] at hu
  have hαn := hα_pos n
  have h0 : (0 : EReal) ≤
      (((1 / (2 * α n) : ℝ) * ‖F (WeakDual.toStrongDual u) - v n‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (by positivity)
  have hJu : fenchelConjugatePredual H (WeakDual.toStrongDual u) ≤ (max t 1 : EReal) := by
    calc fenchelConjugatePredual H (WeakDual.toStrongDual u)
        = 0 + fenchelConjugatePredual H (WeakDual.toStrongDual u) := (zero_add _).symm
      _ ≤ (((1 / (2 * α n) : ℝ) * ‖F (WeakDual.toStrongDual u) - v n‖ ^ 2 : ℝ) : EReal) +
            fenchelConjugatePredual H (WeakDual.toStrongDual u) := add_le_add_left h0 _
      _ ≤ (t : EReal) := hu
      _ ≤ (max t 1 : EReal) := EReal.coe_le_coe_iff.mpr (le_max_left t 1)
  exact hr hJu

/-- Sufficient divergence criterion for $E_{\alpha_n}$: when $v_n - v^*$ is orthogonal to
$\mathrm{Ran}(F) - v^*$ and $\|v_n - v^*\|^2 / \alpha_n \to +\infty$ (with $\alpha_n > 0$ and
$J \ge 0$), $E_{\alpha_n}(u) \to \top$ for every $u \in \mathcal{U}$. -/
theorem rescaledTikhonovFunctional_tendsto_top_of_orthog {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (H : 𝒲 → ℝ)
    (hJ_nonneg : ∀ u : StrongDual ℝ 𝒲, 0 ≤ fenchelConjugatePredual H u)
    {v : ℕ → 𝒱} {v_star : 𝒱}
    (horth : ∀ (n : ℕ) (u : StrongDual ℝ 𝒲), inner ℝ (F u - v_star) (v_star - v n) = 0)
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n)
    (hdiv : Tendsto (fun n : ℕ ↦ ‖v n - v_star‖ ^ 2 / α n) atTop atTop)
    (u : StrongDual ℝ 𝒲) :
    Tendsto (fun n : ℕ ↦ rescaledTikhonovFunctional F (fenchelConjugatePredual H) (α n) (v n) u)
      atTop (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro M
  filter_upwards [hdiv.eventually_gt_atTop (2 * max M 0)] with n hn
  have hαn := hα_pos n
  have hpyth : ‖F u - v n‖ ^ 2 = ‖F u - v_star‖ ^ 2 + ‖v_star - v n‖ ^ 2 := by
    have hsplit : F u - v n = (F u - v_star) + (v_star - v n) := by abel
    rw [hsplit, norm_add_sq_real, horth n u]
    ring
  have hle : (M : EReal) <
      (((1 / (2 * α n) : ℝ) * ‖F u - v n‖ ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_lt_coe_iff, hpyth, norm_sub_rev v_star (v n)]
    have h1 : 2 * max M 0 * α n < ‖v n - v_star‖ ^ 2 := (lt_div_iff₀ hαn).mp hn
    have h2 : max M 0 < (1 / (2 * α n)) * ‖v n - v_star‖ ^ 2 := by
      rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
      linarith
    have hpos : 0 < 1 / (2 * α n) := by positivity
    have h3 : (1 / (2 * α n)) * ‖v n - v_star‖ ^ 2 ≤
        (1 / (2 * α n)) * (‖F u - v_star‖ ^ 2 + ‖v n - v_star‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hpos.le
    exact (le_max_left M 0).trans_lt (h2.trans_le h3)
  simp only [rescaledTikhonovFunctional_apply]
  exact hle.trans_le (le_add_of_nonneg_right (hJ_nonneg u))

/-- Counterexample showing that $\liminf_{n \to \infty} \|v_n - v^*\|^2 / \alpha_n > 0$ (even
when the quotient tends to $+\infty$) does not force $E_{\alpha_n}$ to diverge to $+\infty$:
on $\mathcal{W} = \mathcal{V} = \mathbb{R}$ with $F = \mathrm{id}$, $J(u) = \frac{1}{2}u^2$,
$u^* = v^* = 0$, $v_n = 1/(n+1)$, and $\alpha_n = 1/(n+1)^3$, one has
$\|v_n - v^*\|^2 / \alpha_n = n + 1 \to +\infty$, yet $u_n = v_n \to 0$ achieves
$E_{\alpha_n}(u_n) = \frac{1}{2}(n+1)^{-2} \to 0$. -/
theorem erratum_rescaled_divergence_liminf_counterexample :
    let E : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let F : StrongDual ℝ ℝ →L[ℝ] ℝ := adjointFromPredual E
    let H : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
    let J := fenchelConjugatePredual H
    let v : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ 3
    (∃ u₀ : StrongDual ℝ ℝ, J u₀ ≠ ⊤) ∧
      (∀ u : StrongDual ℝ ℝ, 0 ≤ J u) ∧
      (∀ C : ℝ, 0 < C → Bornology.IsBounded {u : StrongDual ℝ ℝ | J u ≤ (C : EReal)}) ∧
      Tendsto v atTop (𝓝 (0 : ℝ)) ∧
      (∀ n : ℕ, 0 < α n) ∧
      Tendsto α atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ ‖v n - (0 : ℝ)‖ ^ 2 / α n) atTop atTop ∧
      ¬ TauCeti.TendstoGamma
        (fun n (u : WeakDual ℝ ℝ) ↦
          rescaledTikhonovFunctional F J (α n) (v n) (WeakDual.toStrongDual u))
        (fun _ : WeakDual ℝ ℝ ↦ (⊤ : EReal)) := by
  dsimp only
  let E : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let F : StrongDual ℝ ℝ →L[ℝ] ℝ := adjointFromPredual E
  let H : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
  let J := fenchelConjugatePredual H
  have hJ_eq : ∀ u : StrongDual ℝ ℝ, J u = (((1 / 2 : ℝ) * (u (1 : ℝ)) ^ 2 : ℝ) : EReal) := by
    intro u
    refine le_antisymm ?_ ?_
    · dsimp only [J]
      rw [fenchelConjugatePredual_apply]
      refine iSup_le fun w ↦ ?_
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hw : u w = w * u (1 : ℝ) := by
        conv_lhs => rw [show w = w • (1 : ℝ) by simp, map_smul, smul_eq_mul]
      rw [hw]
      dsimp only [H]
      nlinarith [sq_nonneg (w - u (1 : ℝ))]
    · dsimp only [J]
      refine (TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ ℝ).flip
        (fun w : ℝ ↦ (H w : EReal)) (u (1 : ℝ)) u).trans_eq' ?_
      have huu : u (u (1 : ℝ)) = u (1 : ℝ) * u (1 : ℝ) := by
        conv_lhs => rw [show u (1 : ℝ) = u (1 : ℝ) • (1 : ℝ) by simp, map_smul, smul_eq_mul]
      rw [LinearMap.flip_apply, topDualPairing_apply, huu]
      simp only [H, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring
  have hα_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 3) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [one_div, inv_pow] using h1.pow 3
  have hdiv : Tendsto (fun n : ℕ ↦ ‖1 / ((n : ℝ) + 1) - (0 : ℝ)‖ ^ 2 / (1 / ((n : ℝ) + 1) ^ 3))
      atTop atTop := by
    have hsimp : (fun n : ℕ ↦ ‖1 / ((n : ℝ) + 1) - (0 : ℝ)‖ ^ 2 / (1 / ((n : ℝ) + 1) ^ 3)) =
        fun n : ℕ ↦ (n : ℝ) + 1 := by
      ext n
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hsimp]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨⟨0, by change J 0 ≠ ⊤; rw [hJ_eq]; simp⟩,
    fun u ↦ by change 0 ≤ J u; rw [hJ_eq]; exact EReal.coe_nonneg.mpr (by positivity),
    fun C hC ↦ ?_, tendsto_one_div_add_atTop_nhds_zero_nat, fun n ↦ by positivity, hα_lim,
    hdiv, ?_⟩
  · refine (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ ℝ)).mpr ⟨2 * C + 1, ?_⟩
    intro u hu
    have hu' : J u ≤ (C : EReal) := hu
    rw [hJ_eq u, EReal.coe_le_coe_iff] at hu'
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hx : u x = x * u (1 : ℝ) := by
      conv_lhs => rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul]
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hu1 : |u (1 : ℝ)| ≤ 2 * C + 1 := by
      nlinarith [sq_abs (u (1 : ℝ)), sq_nonneg (|u (1 : ℝ)| - 1)]
    calc |x| * |u (1 : ℝ)|
        ≤ |x| * (2 * C + 1) := mul_le_mul_of_nonneg_left hu1 (abs_nonneg x)
      _ = (2 * C + 1) * |x| := mul_comm _ _
  · intro hgamma
    let f : ℕ → StrongDual ℝ ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ
    let seq : ℕ → WeakDual ℝ ℝ := fun n ↦ StrongDual.toWeakDual (f n)
    have hseq_lim : Tendsto seq atTop (𝓝 (0 : WeakDual ℝ ℝ)) := by
      have hstr : Tendsto f atTop (𝓝 (0 : StrongDual ℝ ℝ)) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [f] using h1.smul_const (ContinuousLinearMap.id ℝ ℝ)
      exact (NormedSpace.Dual.toWeakDual_continuous.tendsto 0).comp hstr
    have hFseq : ∀ n : ℕ, F (WeakDual.toStrongDual (seq n)) = 1 / ((n : ℝ) + 1) := by
      intro n
      have h0 : inner ℝ (F (WeakDual.toStrongDual (seq n)) - 1 / ((n : ℝ) + 1))
          (F (WeakDual.toStrongDual (seq n)) - 1 / ((n : ℝ) + 1)) = 0 := by
        rw [inner_sub_left, inner_adjointFromPredual]
        change (f n) (E (F (f n) - 1 / ((n : ℝ) + 1))) -
          inner ℝ (1 / ((n : ℝ) + 1)) (F (f n) - 1 / ((n : ℝ) + 1)) = 0
        simp only [f, E, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          RCLike.inner_apply, conj_trivial]
        ring
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have hE_lim : Tendsto
        (fun n : ℕ ↦
          rescaledTikhonovFunctional F J (1 / ((n : ℝ) + 1) ^ 3) (1 / ((n : ℝ) + 1))
            (WeakDual.toStrongDual (seq n)))
        atTop (𝓝 (0 : EReal)) := by
      have hfun : (fun n : ℕ ↦
            rescaledTikhonovFunctional F J (1 / ((n : ℝ) + 1) ^ 3) (1 / ((n : ℝ) + 1))
              (WeakDual.toStrongDual (seq n))) =
          fun n : ℕ ↦ ((((1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) ^ 2 : ℝ) : EReal)) := by
        ext n
        simp only [rescaledTikhonovFunctional_apply, hFseq n, sub_self, norm_zero, hJ_eq]
        rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
        simp [seq, f]
      rw [hfun, ← EReal.coe_zero]
      refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h1.pow 2).const_mul (1 / 2 : ℝ)
    have hle := hgamma.le_liminf hseq_lim
    rw [hE_lim.liminf_eq, top_le_iff] at hle
    exact EReal.coe_ne_top 0 hle

end GammaConvergence

end Papers.arxiv_2112_04591
