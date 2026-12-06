module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Chen, Andrew L. Liu, "Distributed and
   Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints",
   arXiv:2103.13560 (v1), https://arxiv.org/abs/2103.13560. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13560.ConvergenceRates

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Linear Convergence of Synchronous N-Block PCPM

This module formalizes the inverse saddle-point mapping $\mathcal{S}^{-1}$, the local Lipschitz
inverse assumption (Assumption 2.4), and the local linear convergence rate (Theorem 2.5) of
synchronous $N$-block PCPM from `arXiv:2103.13560v1`, in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13560.invSaddleMap`,
  `Papers.arxiv_2103_13560.mem_invSaddleMap_iff`,
  `Papers.arxiv_2103_13560.mem_invSaddleMap_zero_iff`,
  `Papers.arxiv_2103_13560.HasLipschitzInvSaddle`,
  `Papers.arxiv_2103_13560.pcpm_linear_convergence`.

## Source correspondence

- Lipschitz inverse saddle mapping and linear convergence rate
  (`assp: lip_inverse_mapping`, `thm: N-PCPM linear convergence`,
  Appendix A.3): `invSaddleMap`, `HasLipschitzInvSaddle`, `pcpm_linear_convergence`.
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2103_13560

/-! ### 4. Inverse Saddle Mapping and Linear Convergence Rate (Assumption 2.4 & Theorem 2.5) -/

section LinearConvergence

variable {N m M : ℕ} {n : Fin N → ℕ}

/-- Inverse saddle-point mapping $\mathcal{S}^{-1}(\mathbf{u}, \mathbf{v}, \mathbf{w})$
(Assumption 2.4, `assp: lip_inverse_mapping`, `main.tex:317-333`):
the set of primal-dual points $(\mathbf{x}, \bm{\lambda}, \bm{\mu}) \in \prod_{i=1}^N \mathcal{X}_i
\times \mathbb{R}^m \times \mathbb{R}_+^M$ forming a saddle point of the linearly tilted Lagrangian
$\mathcal{L}(\mathbf{x}', \bm{\lambda}', \bm{\mu}') - \sum_{i=1}^N \langle \mathbf{x}_i',
\mathbf{u}_i \rangle + \langle \bm{\lambda}', \mathbf{v} \rangle +
\langle \bm{\mu}', \mathbf{w} \rangle$. -/
@[expose, nolint defsWithUnderscore]
def invSaddleMap (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (u : BlockVec n) (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin M)) :
    Set (BlockVec n × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin M)) :=
  {p | (∀ i : Fin N, p.1 i ∈ X i) ∧ p.2.2 ∈ nonnegOrthant M ∧
    (∀ (lam' : EuclideanSpace ℝ (Fin m)) (mu' : EuclideanSpace ℝ (Fin M)),
      mu' ∈ nonnegOrthant M →
      lagrangian f A b g p.1 lam' mu' + ⟪lam', v⟫_ℝ + ⟪mu', w⟫_ℝ ≤
        lagrangian f A b g p.1 p.2.1 p.2.2 + ⟪p.2.1, v⟫_ℝ + ⟪p.2.2, w⟫_ℝ) ∧
    (∀ x' : BlockVec n, (∀ i : Fin N, x' i ∈ X i) →
      lagrangian f A b g p.1 p.2.1 p.2.2 - (∑ i : Fin N, ⟪p.1 i, u i⟫_ℝ) ≤
        lagrangian f A b g x' p.2.1 p.2.2 - (∑ i : Fin N, ⟪x' i, u i⟫_ℝ))}

/-- Membership characterization for the tilted inverse saddle-point mapping `invSaddleMap`. -/
theorem mem_invSaddleMap_iff
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {u : BlockVec n} {v : EuclideanSpace ℝ (Fin m)} {w : EuclideanSpace ℝ (Fin M)}
    {x : BlockVec n} {lam : EuclideanSpace ℝ (Fin m)} {mu : EuclideanSpace ℝ (Fin M)} :
    (x, lam, mu) ∈ invSaddleMap X f A b g u v w ↔
      (∀ i : Fin N, x i ∈ X i) ∧ mu ∈ nonnegOrthant M ∧
      (∀ (lam' : EuclideanSpace ℝ (Fin m)) (mu' : EuclideanSpace ℝ (Fin M)),
        mu' ∈ nonnegOrthant M →
        lagrangian f A b g x lam' mu' + ⟪lam', v⟫_ℝ + ⟪mu', w⟫_ℝ ≤
          lagrangian f A b g x lam mu + ⟪lam, v⟫_ℝ + ⟪mu, w⟫_ℝ) ∧
      (∀ x' : BlockVec n, (∀ i : Fin N, x' i ∈ X i) →
        lagrangian f A b g x lam mu - (∑ i : Fin N, ⟪x i, u i⟫_ℝ) ≤
          lagrangian f A b g x' lam mu - (∑ i : Fin N, ⟪x' i, u i⟫_ℝ)) := .rfl

/-- At zero tilt $(\mathbf{0}, \mathbf{0}, \mathbf{0})$, membership in `invSaddleMap` coincides
with `IsSaddlePoint`. -/
@[simp]
theorem mem_invSaddleMap_zero_iff
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {x : BlockVec n} {lam : EuclideanSpace ℝ (Fin m)} {mu : EuclideanSpace ℝ (Fin M)} :
    (x, lam, mu) ∈ invSaddleMap X f A b g 0 0 0 ↔
      IsSaddlePoint X f A b g x lam mu := by
  simp [mem_invSaddleMap_iff, isSaddlePoint_iff]

/-- Local Lipschitz continuity of the inverse saddle mapping $\mathcal{S}^{-1}$ at the origin
(Assumption 2.4, `assp: lip_inverse_mapping`, `main.tex:317-333`) with modulus $a \ge 0$ on
the $\tau$-ball ($\tau > 0$), together with uniqueness of the saddle point. -/
@[expose, nolint defsWithUnderscore]
def HasLipschitzInvSaddle (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (xStar : BlockVec n) (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin M))
    (τ a : ℝ) : Prop :=
  IsSaddlePoint X f A b g xStar lamStar muStar ∧
    (∀ x' lam' mu', IsSaddlePoint X f A b g x' lam' mu' →
      x' = xStar ∧ lam' = lamStar ∧ mu' = muStar) ∧
    0 < τ ∧ 0 ≤ a ∧
    ∀ u v w x lam mu,
      (x, lam, mu) ∈ invSaddleMap X f A b g u v w →
      blockNormSq u + ‖v‖ ^ 2 + ‖w‖ ^ 2 ≤ τ ^ 2 →
      blockNormSq (x - xStar) + ‖lam - lamStar‖ ^ 2 + ‖mu - muStar‖ ^ 2 ≤
        a ^ 2 * (blockNormSq u + ‖v‖ ^ 2 + ‖w‖ ^ 2)

theorem hasLipschitzInvSaddle_def (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (xStar : BlockVec n) (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin M))
    (τ a : ℝ) :
    HasLipschitzInvSaddle X f A b g xStar lamStar muStar τ a =
      (IsSaddlePoint X f A b g xStar lamStar muStar ∧
        (∀ x' lam' mu', IsSaddlePoint X f A b g x' lam' mu' →
          x' = xStar ∧ lam' = lamStar ∧ mu' = muStar) ∧
        0 < τ ∧ 0 ≤ a ∧
        ∀ u v w x lam mu,
          (x, lam, mu) ∈ invSaddleMap X f A b g u v w →
          blockNormSq u + ‖v‖ ^ 2 + ‖w‖ ^ 2 ≤ τ ^ 2 →
          blockNormSq (x - xStar) + ‖lam - lamStar‖ ^ 2 + ‖mu - muStar‖ ^ 2 ≤
            a ^ 2 * (blockNormSq u + ‖v‖ ^ 2 + ‖w‖ ^ 2)) := rfl

/-! #### Private McShane-infimal convex extension & nonsmooth Fermat subdifferential calculus -/

private noncomputable def lipConvexExt {E : Type*} [NormedAddCommGroup E]
    (C : Set E) (φ : E → ℝ) (Lval : ℝ) (x : E) : ℝ :=
  sInf ((fun y ↦ φ y + Lval * ‖x - y‖) '' C)

private lemma lipConvexExt_bddBelow {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {φ : E → ℝ} {Lval : ℝ} (hC_ne : C.Nonempty) (hL : 0 ≤ Lval)
    (hφ_lip : ∀ x₁ ∈ C, ∀ x₂ ∈ C, |φ x₁ - φ x₂| ≤ Lval * ‖x₁ - x₂‖) (x : E) :
    BddBelow ((fun y ↦ φ y + Lval * ‖x - y‖) '' C) := by
  obtain ⟨y₀, hy₀⟩ := hC_ne
  refine ⟨φ y₀ - Lval * ‖x - y₀‖, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 : φ y₀ - φ y ≤ Lval * ‖y₀ - y‖ := (abs_le.mp (hφ_lip y₀ hy₀ y hy)).2
  have htri : ‖y₀ - y‖ ≤ ‖x - y₀‖ + ‖x - y‖ := by
    rw [show y₀ - y = (x - y) - (x - y₀) by abel]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hLtri : Lval * ‖y₀ - y‖ ≤ Lval * ‖x - y₀‖ + Lval * ‖x - y‖ := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left htri hL
  calc φ y₀ - Lval * ‖x - y₀‖
      ≤ φ y + Lval * ‖y₀ - y‖ - Lval * ‖x - y₀‖ := by linarith
    _ ≤ φ y + (Lval * ‖x - y₀‖ + Lval * ‖x - y‖) - Lval * ‖x - y₀‖ := by linarith
    _ = φ y + Lval * ‖x - y‖ := by ring

private lemma lipConvexExt_eq_on {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {φ : E → ℝ} {Lval : ℝ} (hL : 0 ≤ Lval)
    (hφ_lip : ∀ x₁ ∈ C, ∀ x₂ ∈ C, |φ x₁ - φ x₂| ≤ Lval * ‖x₁ - x₂‖) {x : E} (hx : x ∈ C) :
    lipConvexExt C φ Lval x = φ x := by
  apply le_antisymm
  · refine csInf_le (lipConvexExt_bddBelow ⟨x, hx⟩ hL hφ_lip x) ⟨x, hx, ?_⟩
    simp
  · refine le_csInf (Set.Nonempty.image _ ⟨x, hx⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 : φ x - φ y ≤ Lval * ‖x - y‖ := (abs_le.mp (hφ_lip x hx y hy)).2
    dsimp only
    linarith

private lemma lipConvexExt_lipschitz {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {φ : E → ℝ} {Lval : ℝ} (hC_ne : C.Nonempty) (hL : 0 ≤ Lval)
    (hφ_lip : ∀ x₁ ∈ C, ∀ x₂ ∈ C, |φ x₁ - φ x₂| ≤ Lval * ‖x₁ - x₂‖) (x₁ x₂ : E) :
    |lipConvexExt C φ Lval x₁ - lipConvexExt C φ Lval x₂| ≤ Lval * ‖x₁ - x₂‖ := by
  have hle : ∀ a b : E, lipConvexExt C φ Lval a - lipConvexExt C φ Lval b ≤ Lval * ‖a - b‖ := by
    intro a b
    have hbd_a := lipConvexExt_bddBelow hC_ne hL hφ_lip a
    have h_sub : lipConvexExt C φ Lval a - Lval * ‖a - b‖ ≤ lipConvexExt C φ Lval b := by
      refine le_csInf (Set.Nonempty.image _ hC_ne) ?_
      rintro _ ⟨y, hy, rfl⟩
      have htri : ‖a - y‖ ≤ ‖a - b‖ + ‖b - y‖ := by
        rw [show a - y = (a - b) + (b - y) by abel]
        exact norm_add_le _ _
      have ha_le : lipConvexExt C φ Lval a ≤ φ y + Lval * ‖a - y‖ :=
        csInf_le hbd_a ⟨y, hy, rfl⟩
      nlinarith [mul_le_mul_of_nonneg_left htri hL]
    linarith
  have h1 := hle x₁ x₂
  have h2 := hle x₂ x₁
  rw [norm_sub_rev x₂ x₁] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma lipConvexExt_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_conv : Convex ℝ C) {φ : E → ℝ} {Lval : ℝ} (hC_ne : C.Nonempty) (hL : 0 ≤ Lval)
    (hφ_conv : ConvexOn ℝ C φ)
    (hφ_lip : ∀ x₁ ∈ C, ∀ x₂ ∈ C, |φ x₁ - φ x₂| ≤ Lval * ‖x₁ - x₂‖) :
    ConvexOn ℝ Set.univ (lipConvexExt C φ Lval) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let x : E := a • x₁ + b • x₂
  have hx_bd := lipConvexExt_bddBelow hC_ne hL hφ_lip x
  have hS1_ne : ((fun y ↦ φ y + Lval * ‖x₁ - y‖) '' C).Nonempty := Set.Nonempty.image _ hC_ne
  have hS2_ne : ((fun y ↦ φ y + Lval * ‖x₂ - y‖) '' C).Nonempty := Set.Nonempty.image _ hC_ne
  have h1 : ∀ y₁ ∈ C, ∀ y₂ ∈ C,
      lipConvexExt C φ Lval x ≤ a * (φ y₁ + Lval * ‖x₁ - y₁‖) +
        b * (φ y₂ + Lval * ‖x₂ - y₂‖) := by
    intro y₁ hy₁ y₂ hy₂
    have hy_C : a • y₁ + b • y₂ ∈ C := hC_conv hy₁ hy₂ ha hb hab
    have hx_le : lipConvexExt C φ Lval x ≤ φ (a • y₁ + b • y₂) + Lval * ‖x - (a • y₁ + b • y₂)‖ :=
      csInf_le hx_bd ⟨a • y₁ + b • y₂, hy_C, rfl⟩
    have hφ_le := hφ_conv.2 hy₁ hy₂ ha hb hab
    simp only [smul_eq_mul] at hφ_le
    have hnorm : ‖x - (a • y₁ + b • y₂)‖ ≤ a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖ := by
      have heq : x - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) := by
        dsimp only [x]; module
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith [mul_le_mul_of_nonneg_left hnorm hL]
  have h2 : ∀ y₁ ∈ C,
      lipConvexExt C φ Lval x - a * (φ y₁ + Lval * ‖x₁ - y₁‖) ≤ b * lipConvexExt C φ Lval x₂ := by
    intro y₁ hy₁
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      obtain ⟨y₂, hy₂⟩ := hC_ne
      have := h1 y₁ hy₁ y₂ hy₂
      linarith
    · have hdiv : (lipConvexExt C φ Lval x - a * (φ y₁ + Lval * ‖x₁ - y₁‖)) / b ≤
          lipConvexExt C φ Lval x₂ := by
        refine le_csInf hS2_ne ?_
        rintro _ ⟨y₂, hy₂, rfl⟩
        rw [div_le_iff₀ hb_pos]
        linarith [h1 y₁ hy₁ y₂ hy₂]
      have hmul := (div_le_iff₀ hb_pos).mp hdiv
      linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    obtain ⟨y₁, hy₁⟩ := hC_ne
    have := h2 y₁ hy₁
    linarith
  · have h3 : (lipConvexExt C φ Lval x - b * lipConvexExt C φ Lval x₂) / a ≤
        lipConvexExt C φ Lval x₁ := by
      refine le_csInf hS1_ne ?_
      rintro _ ⟨y₁, hy₁, rfl⟩
      rw [div_le_iff₀ ha_pos]
      linarith [h2 y₁ hy₁]
    rw [div_le_iff₀ ha_pos] at h3
    linarith

private lemma norm_le_of_mem_subdifferential_lipConvexExt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {φ : E → ℝ} {Lval : ℝ} (hC_ne : C.Nonempty) (hL : 0 ≤ Lval)
    (hφ_lip : ∀ x₁ ∈ C, ∀ x₂ ∈ C, |φ x₁ - φ x₂| ≤ Lval * ‖x₁ - x₂‖)
    {x₀ ξ : E}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ E) (fun x ↦ (lipConvexExt C φ Lval x : EReal)) x₀) :
    ‖ξ‖ ≤ Lval := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hξ
  have htest := hξ (x₀ + ξ)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at htest
  have hlip := (abs_le.mp (lipConvexExt_lipschitz hC_ne hL hφ_lip (x₀ + ξ) x₀)).2
  rw [add_sub_cancel_left] at hlip
  have hsq : ‖ξ‖ ^ 2 ≤ Lval * ‖ξ‖ := by linarith
  by_cases h0 : ‖ξ‖ = 0
  · linarith
  · have hpos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm h0)
    exact le_of_mul_le_mul_right (by linarith [sq ‖ξ‖]) hpos

private lemma exists_subgrad_tilt_of_pcpmStep
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} (b : EuclideanSpace ℝ (Fin m))
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {L : Fin M → Fin N → ℝ}
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hX_conv : ∀ i : Fin N, Convex ℝ (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    (hg_lip : HasLipschitzCoupling X g L)
    {ρ : ℝ} (hρ : 0 < ρ) (s : PCPMState N m M n) :
    let gam := pcpmPredictorGam A b ρ s.x s.lam
    let nu := pcpmPredictorNu g ρ s.x s.mu
    let sNext := pcpmStep X f A b g ρ s
    ∃ ξ : Fin M → BlockVec n,
      (∀ (j : Fin M) (i : Fin N), ‖ξ j i‖ ≤ L j i) ∧
      (let u : BlockVec n := fun i ↦
        toEuclideanCLM (A i)ᵀ (sNext.lam - gam) +
          (∑ j : Fin M, (sNext.mu.ofLp j - nu.ofLp j) • ξ j i) -
          (1 / ρ) • (sNext.x i - s.x i)
       let v : EuclideanSpace ℝ (Fin m) := -(1 / ρ) • (sNext.lam - s.lam)
       let w : EuclideanSpace ℝ (Fin M) := -(1 / ρ) • (sNext.mu - s.mu)
       (sNext.x, sNext.lam, sNext.mu) ∈ invSaddleMap X f A b g u v w) := by
  intro gam nu sNext
  have hnu : nu ∈ nonnegOrthant M := pcpmPredictorNu_mem_nonnegOrthant g ρ s.x s.mu
  have hmuNext : sNext.mu ∈ nonnegOrthant M := pcpmCorrectorMu_mem_nonnegOrthant g ρ sNext.x s.mu
  let gExt : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ :=
    fun j i z ↦ lipConvexExt (X i) (g j i) (L j i) z
  have hgExt_eq : ∀ (j : Fin M) (i : Fin N) {z : EuclideanSpace ℝ (Fin (n i))},
      z ∈ X i → gExt j i z = g j i z := fun j i {z} hz ↦
    lipConvexExt_eq_on (hg_lip j i).1 (hg_lip j i).2 hz
  have hgExt_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ Set.univ (gExt j i) := fun j i ↦
    lipConvexExt_convexOn (hX_conv i) (hX_ne i) (hg_lip j i).1 (hg_conv j i) (hg_lip j i).2
  have hgExt_sub_bd : ∀ (j : Fin M) (i : Fin N) (x₀ ξ : EuclideanSpace ℝ (Fin (n i))),
      ξ ∈ TauCeti.subdifferential (innerₗ _) (fun z ↦ (gExt j i z : EReal)) x₀ → ‖ξ‖ ≤ L j i :=
    fun j i x₀ ξ hξ ↦ norm_le_of_mem_subdifferential_lipConvexExt (hX_ne i) (hg_lip j i).1
      (hg_lip j i).2 hξ
  have hblock_sub : ∀ i : Fin N, ∃ (ξi : Fin M → EuclideanSpace ℝ (Fin (n i)))
      (ηi : EuclideanSpace ℝ (Fin (n i))),
      (∀ j : Fin M, ‖ξi j‖ ≤ L j i ∧
        ξi j ∈ TauCeti.subdifferential (innerₗ _) (fun z ↦ (gExt j i z : EReal)) (sNext.x i)) ∧
      (∀ z ∈ X i, f i (sNext.x i) + ⟪ηi, z - sNext.x i⟫_ℝ ≤ f i z) ∧
      ηi + toEuclideanCLM (A i)ᵀ gam + (∑ j : Fin M, nu.ofLp j • ξi j) +
        (1 / ρ) • (sNext.x i - s.x i) = 0 := by
    intro i
    have hstep_i := pcpmPrimalStep_mem_and_isMinOn A gam s.x hX_ne hX_closed hf_conv hf_cont
      hg_conv hg_cont hnu hρ i
    have hsNext_i : sNext.x i ∈ X i := hstep_i.1
    let Fi : EuclideanSpace ℝ (Fin (n i)) → EReal :=
      fun z ↦ (f i z : EReal) + Optimization.erealIndicator (X i) z
    let Φ₁ : EuclideanSpace ℝ (Fin (n i)) → ℝ :=
      fun z ↦ ⟪toEuclideanCLM (A i)ᵀ gam, z⟫_ℝ + (1 / (2 * ρ)) * ‖z - s.x i‖ ^ 2
    let Φ₂ : EuclideanSpace ℝ (Fin (n i)) → ℝ :=
      fun z ↦ ∑ j : Fin M, nu.ofLp j * gExt j i z
    let Φi : EuclideanSpace ℝ (Fin (n i)) → EReal := fun z ↦ ((Φ₁ z + Φ₂ z : ℝ) : EReal)
    have hFi_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin (n i)) × ℝ | Fi p.1 ≤ p.2} := by
      classical
      have heq : Fi = fun z ↦ if z ∈ X i then (f i z : EReal) else ⊤ := by
        ext z
        by_cases hz : z ∈ X i
        · simp [Fi, hz]
        · simp [Fi, hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      rw [heq]
      exact (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := X i) (u := f i)).1 (hf_conv i)
    have hFi_bot : ∀ z, Fi z ≠ ⊥ := fun z ↦ by
      by_cases hz : z ∈ X i
      · simp [Fi, hz]
      · simp [Fi, hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    have hΦ₁_conv : ConvexOn ℝ Set.univ Φ₁ := by
      have hlin : ConvexOn ℝ Set.univ (fun z ↦ ⟪toEuclideanCLM (A i)ᵀ gam, z⟫_ℝ) :=
        ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
          simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]; exact le_rfl⟩
      have hquad : ConvexOn ℝ Set.univ (fun z ↦ (1 / (2 * ρ)) * ‖z - s.x i‖ ^ 2) := by
        have hsc := strongConvexOn_add_prox_term (convexOn_const (0 : ℝ) convex_univ) hρ (s.x i)
        simpa only [zero_add] using hsc.convexOn fun r ↦ by positivity
      exact hlin.add hquad
    have hΦ₂_conv : ConvexOn ℝ Set.univ Φ₂ :=
      Optimization.convexOn_finset_sum_mul convex_univ Finset.univ (fun j _ ↦ hnu j)
        (fun j _ ↦ hgExt_conv j i)
    have hΦ_conv : ConvexOn ℝ Set.univ (fun z ↦ Φ₁ z + Φ₂ z) := hΦ₁_conv.add hΦ₂_conv
    have hΦ_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin (n i)) × ℝ | Φi p.1 ≤ p.2} := by
      classical
      simpa only [Φi, Set.mem_univ, ↓reduceIte] using
        (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ)
          (u := fun z ↦ Φ₁ z + Φ₂ z)).1 hΦ_conv
    have hΦ_bot : ∀ z, Φi z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
    have hΦ_cont : Continuous (fun z ↦ Φ₁ z + Φ₂ z) := hΦ_conv.locallyLipschitz.continuous
    have hqual : ∃ z₀ : EuclideanSpace ℝ (Fin (n i)),
        Fi z₀ ≠ ⊤ ∧ Φi z₀ ≠ ⊤ ∧ ∃ Mval : ℝ, ∀ᶠ w in 𝓝 z₀, Φi w ≤ Mval := by
      refine ⟨sNext.x i, ?_, EReal.coe_ne_top _, Φ₁ (sNext.x i) + Φ₂ (sNext.x i) + 1, ?_⟩
      · simp [Fi, hsNext_i]
      · exact (hΦ_cont.continuousAt.eventually
          (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le
    have hmin_sum : IsMinOn (fun z ↦ f i z + (Φ₁ z + Φ₂ z)) (X i) (sNext.x i) := by
      intro z hz
      change f i (sNext.x i) + (Φ₁ (sNext.x i) + Φ₂ (sNext.x i)) ≤ f i z + (Φ₁ z + Φ₂ z)
      have hobj_eq : ∀ w ∈ X i,
          f i w + (Φ₁ w + Φ₂ w) = pcpmPrimalBlockObj f A g ρ gam nu s.x i w := by
        intro w hw
        rw [pcpmPrimalBlockObj_def]
        dsimp only [Φ₁, Φ₂]
        rw [← inner_toEuclideanCLM_right]
        have hsum_g : ∑ j : Fin M, nu.ofLp j * gExt j i w =
            ∑ j : Fin M, nu.ofLp j * g j i w :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hgExt_eq j i hw]
        rw [hsum_g]; ring
      rw [hobj_eq (sNext.x i) hsNext_i, hobj_eq z hz]
      exact hstep_i.2 hz
    have hzero_total : (0 : EuclideanSpace ℝ (Fin (n i))) ∈
        TauCeti.subdifferential (innerₗ _) (Fi + Φi) (sNext.x i) := by
      have hmin_ind :=
        (Optimization.isMinOn_iff_zero_mem_subdifferential_add_erealIndicator hsNext_i).1 hmin_sum
      have hfun_eq : (fun x : EuclideanSpace ℝ (Fin (n i)) ↦
          ((f i x + (Φ₁ x + Φ₂ x) : ℝ) : EReal) + Optimization.erealIndicator (X i) x) =
          Fi + Φi := by
        ext z
        change ((f i z + (Φ₁ z + Φ₂ z) : ℝ) : EReal) + Optimization.erealIndicator (X i) z =
          ((f i z : EReal) + Optimization.erealIndicator (X i) z) + ((Φ₁ z + Φ₂ z : ℝ) : EReal)
        rw [EReal.coe_add]
        by_cases hz : z ∈ X i
        · simp [hz]
        · simp [hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      rwa [hfun_eq] at hmin_ind
    have hmr1 := TauCeti.subdifferential_innerₗ_add_eq hFi_epi hΦ_epi hFi_bot hΦ_bot hqual
      (sNext.x i)
    rw [hmr1, Set.mem_add] at hzero_total
    obtain ⟨ηi, hηi, ui, hui, hsum0⟩ := hzero_total
    have hηi_ineq : ∀ z ∈ X i, f i (sNext.x i) + ⟪ηi, z - sNext.x i⟫_ℝ ≤ f i z := by
      intro z hz
      have h1 := (TauCeti.mem_subdifferential_iff (innerₗ _) (f := Fi)).1 hηi
      have h2 := h1.2.2 z
      simp only [Fi, Optimization.erealIndicator_of_mem hsNext_i,
        Optimization.erealIndicator_of_mem hz, add_zero, innerₗ_apply_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
      have hcomm : ⟪z - sNext.x i, ηi⟫_ℝ = ⟪ηi, z - sNext.x i⟫_ℝ :=
        real_inner_comm ηi (z - sNext.x i)
      linarith
    have hΦ₁_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin (n i)) × ℝ | (Φ₁ p.1 : EReal) ≤ p.2} := by
      classical
      simpa only [Set.mem_univ, ↓reduceIte] using
        (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := Φ₁)).1 hΦ₁_conv
    have hΦ₂_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin (n i)) × ℝ | (Φ₂ p.1 : EReal) ≤ p.2} := by
      classical
      simpa only [Set.mem_univ, ↓reduceIte] using
        (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := Φ₂)).1 hΦ₂_conv
    have hΦ₂_cont : Continuous Φ₂ := hΦ₂_conv.locallyLipschitz.continuous
    have hqual₂ : ∃ z₀ : EuclideanSpace ℝ (Fin (n i)),
        (Φ₁ z₀ : EReal) ≠ ⊤ ∧ (Φ₂ z₀ : EReal) ≠ ⊤ ∧
          ∃ Mval : ℝ, ∀ᶠ w in 𝓝 z₀, (Φ₂ w : EReal) ≤ Mval :=
      ⟨sNext.x i, EReal.coe_ne_top _, EReal.coe_ne_top _, Φ₂ (sNext.x i) + 1,
        (hΦ₂_cont.continuousAt.eventually
          (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
    have hΦ_eq : Φi = (fun z ↦ (Φ₁ z : EReal)) + (fun z ↦ (Φ₂ z : EReal)) :=
      funext fun z ↦ EReal.coe_add (Φ₁ z) (Φ₂ z)
    have hmr2 := TauCeti.subdifferential_innerₗ_add_eq hΦ₁_epi hΦ₂_epi
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual₂ (sNext.x i)
    rw [← hΦ_eq] at hmr2
    rw [hmr2, Set.mem_add] at hui
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hui
    have hu₁_eq : u₁ = toEuclideanCLM (A i)ᵀ gam + (1 / ρ) • (sNext.x i - s.x i) := by
      have hdiff : ∀ z : EuclideanSpace ℝ (Fin (n i)),
          Φ₁ z - Φ₁ (sNext.x i) = ⟪toEuclideanCLM (A i)ᵀ gam + (1 / ρ) • (sNext.x i - s.x i),
            z - sNext.x i⟫_ℝ + (1 / (2 * ρ)) * ‖z - sNext.x i‖ ^ 2 := fun z ↦ by
        dsimp only [Φ₁]
        have hid_lin : ⟪toEuclideanCLM (A i)ᵀ gam, z⟫_ℝ - ⟪toEuclideanCLM (A i)ᵀ gam, sNext.x i⟫_ℝ =
            ⟪toEuclideanCLM (A i)ᵀ gam, z - sNext.x i⟫_ℝ := (inner_sub_right _ _ _).symm
        have hid_norm : ‖z - s.x i‖ ^ 2 - ‖sNext.x i - s.x i‖ ^ 2 =
            2 * ⟪sNext.x i - s.x i, z - sNext.x i⟫_ℝ + ‖z - sNext.x i‖ ^ 2 := by
          have h := norm_add_sq_real (sNext.x i - s.x i) (z - sNext.x i)
          rw [show (sNext.x i - s.x i) + (z - sNext.x i) = z - s.x i by abel] at h
          linarith
        rw [inner_add_left, real_inner_smul_left]
        have hmul : (1 / (2 * ρ)) * (‖z - s.x i‖ ^ 2 - ‖sNext.x i - s.x i‖ ^ 2) =
            (1 / ρ) * ⟪sNext.x i - s.x i, z - sNext.x i⟫_ℝ +
              (1 / (2 * ρ)) * ‖z - sNext.x i‖ ^ 2 := by
          rw [hid_norm]; field_simp [hρ.ne']
        have hmul2 : (1 / (2 * ρ)) * ‖z - s.x i‖ ^ 2 - (1 / (2 * ρ)) * ‖sNext.x i - s.x i‖ ^ 2 =
            (1 / (2 * ρ)) * (‖z - s.x i‖ ^ 2 - ‖sNext.x i - s.x i‖ ^ 2) := by ring
        linarith
      rw [TauCeti.mem_subdifferential_coe_iff] at hu₁
      let d := u₁ - (toEuclideanCLM (A i)ᵀ gam + (1 / ρ) • (sNext.x i - s.x i))
      have hquad : ∀ t : ℝ, 0 < t →
          t * ‖d‖ ^ 2 ≤ (1 / (2 * ρ)) * (t ^ 2 * ‖d‖ ^ 2) := fun t ht ↦ by
        have ht1 := hu₁ (sNext.x i + t • d)
        rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left] at ht1
        have hcomm_u : ⟪d, u₁⟫_ℝ = ⟪u₁, d⟫_ℝ := real_inner_comm u₁ d
        have hd_diff := hdiff (sNext.x i + t • d)
        rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le,
          mul_pow] at hd_diff
        have hsub_in : ⟪u₁, d⟫_ℝ -
            ⟪toEuclideanCLM (A i)ᵀ gam + (1 / ρ) • (sNext.x i - s.x i), d⟫_ℝ = ‖d‖ ^ 2 := by
          rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq d
        have hlin : t * (⟪u₁, d⟫_ℝ -
            ⟪toEuclideanCLM (A i)ᵀ gam + (1 / ρ) • (sNext.x i - s.x i), d⟫_ℝ) = t * ‖d‖ ^ 2 := by
          rw [hsub_in]
        nlinarith
      have hd0 : ‖d‖ ^ 2 = 0 := by
        by_contra hne
        have hd_pos : 0 < ‖d‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        have hbad := hquad ρ hρ
        have hpos_ρ : 0 < ρ * ‖d‖ ^ 2 := mul_pos hρ hd_pos
        have hlt : (1 / (2 * ρ)) * (ρ ^ 2 * ‖d‖ ^ 2) = (1 / 2) * (ρ * ‖d‖ ^ 2) := by
          field_simp [hρ.ne']
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd0))
    have hsub₂ := Optimization.subdifferential_innerₗ_sum_mul_of_finiteDimensional
      (p := fun j ↦ nu.ofLp j) hnu (fun j ↦ hgExt_conv j i) (sNext.x i)
    change u₂ ∈ TauCeti.subdifferential (innerₗ _)
      (fun z ↦ ((∑ j : Fin M, nu.ofLp j * gExt j i z : ℝ) : EReal)) (sNext.x i) at hu₂
    rw [hsub₂] at hu₂
    obtain ⟨ξi, hξi, rfl⟩ := hu₂
    refine ⟨ξi, ηi, fun j ↦ ⟨hgExt_sub_bd j i (sNext.x i) (ξi j) (hξi j), hξi j⟩, hηi_ineq, ?_⟩
    rw [hu₁_eq] at hsum0
    calc ηi + toEuclideanCLM (A i)ᵀ gam + (∑ j : Fin M, nu.ofLp j • ξi j) +
          (1 / ρ) • (sNext.x i - s.x i)
        = ηi + ((toEuclideanCLM (A i)ᵀ gam + (1 / ρ) • (sNext.x i - s.x i)) +
            ∑ j : Fin M, nu.ofLp j • ξi j) := by abel
      _ = 0 := hsum0
  choose ξi ηi hξi_bd hηi_ineq hzero_eq using hblock_sub
  let ξ : Fin M → BlockVec n := fun j i ↦ ξi i j
  let u : BlockVec n := fun i ↦
    toEuclideanCLM (A i)ᵀ (sNext.lam - gam) +
      (∑ j : Fin M, (sNext.mu.ofLp j - nu.ofLp j) • ξ j i) -
      (1 / ρ) • (sNext.x i - s.x i)
  let v : EuclideanSpace ℝ (Fin m) := -(1 / ρ) • (sNext.lam - s.lam)
  let w : EuclideanSpace ℝ (Fin M) := -(1 / ρ) • (sNext.mu - s.mu)
  refine ⟨ξ, fun j i ↦ (hξi_bd i j).1, ?_⟩
  have hprimal_mem : ∀ i : Fin N, sNext.x i ∈ X i := fun i ↦
    (pcpmPrimalStep_mem_and_isMinOn A gam s.x hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont
      hnu hρ i).1
  have hdual_max : ∀ (lam' : EuclideanSpace ℝ (Fin m)) (mu' : EuclideanSpace ℝ (Fin M)),
      mu' ∈ nonnegOrthant M →
      lagrangian f A b g sNext.x lam' mu' + ⟪lam', v⟫_ℝ + ⟪mu', w⟫_ℝ ≤
        lagrangian f A b g sNext.x sNext.lam sNext.mu + ⟪sNext.lam, v⟫_ℝ + ⟪sNext.mu, w⟫_ℝ := by
    intro lam' mu' hmu'
    have hlam_eq : linearCoupling A sNext.x - b + v = 0 := by
      have hcorr : sNext.lam - s.lam = ρ • (linearCoupling A sNext.x - b) := by
        change pcpmCorrectorLam A b ρ sNext.x s.lam - s.lam = _
        rw [pcpmCorrectorLam_def]; abel
      dsimp only [v]
      rw [hcorr, neg_smul, smul_smul, one_div_mul_cancel hρ.ne', one_smul]; abel
    have hmu_vi : ∀ j : Fin M,
        ((∑ i : Fin N, g j i (sNext.x i)) + w.ofLp j) * (mu'.ofLp j - sNext.mu.ofLp j) ≤ 0 := by
      intro j
      let tj : ℝ := s.mu.ofLp j + ρ * ∑ i : Fin N, g j i (sNext.x i)
      have hproj := projNonneg_sub_mul_nonpos tj (hmu' j)
      have hsNext_j : sNext.mu.ofLp j = projNonneg tj := by
        change (pcpmCorrectorMu g ρ sNext.x s.mu).ofLp j = projNonneg tj
        rw [ofLp_pcpmCorrectorMu]
      have hdiv_eq : (tj - sNext.mu.ofLp j) =
          ρ * ((∑ i : Fin N, g j i (sNext.x i)) + w.ofLp j) := by
        have hwj : w.ofLp j = -(1 / ρ) * (sNext.mu.ofLp j - s.mu.ofLp j) := rfl
        rw [hwj]; dsimp only [tj]
        field_simp [hρ.ne']; ring
      rw [← hsNext_j, hdiv_eq, mul_assoc] at hproj
      exact nonpos_of_mul_nonpos_right hproj hρ
    have hlam_split : ⟪lam', linearCoupling A sNext.x - b⟫_ℝ + ⟪lam', v⟫_ℝ -
        (⟪sNext.lam, linearCoupling A sNext.x - b⟫_ℝ + ⟪sNext.lam, v⟫_ℝ) = 0 := by
      have h : ⟪lam' - sNext.lam, linearCoupling A sNext.x - b + v⟫_ℝ = 0 := by
        rw [hlam_eq, inner_zero_right]
      rw [inner_sub_left, inner_add_right, inner_add_right] at h
      linarith
    have hmu_part : ∑ j : Fin M, (mu'.ofLp j - sNext.mu.ofLp j) *
        ((∑ i : Fin N, g j i (sNext.x i)) + w.ofLp j) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ by rw [mul_comm]; exact hmu_vi j
    have hinner_w : ∀ z : EuclideanSpace ℝ (Fin M),
        ⟪z, w⟫_ℝ = ∑ j : Fin M, z.ofLp j * w.ofLp j := fun z ↦ by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    rw [lagrangian_def, lagrangian_def, hinner_w, hinner_w]
    have hsub_mu : ∑ j : Fin M, (mu'.ofLp j - sNext.mu.ofLp j) *
          ((∑ i : Fin N, g j i (sNext.x i)) + w.ofLp j) =
        (∑ j : Fin M, mu'.ofLp j * ∑ i : Fin N, g j i (sNext.x i) +
          ∑ j : Fin M, mu'.ofLp j * w.ofLp j) -
        (∑ j : Fin M, sNext.mu.ofLp j * ∑ i : Fin N, g j i (sNext.x i) +
          ∑ j : Fin M, sNext.mu.ofLp j * w.ofLp j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hprimal_min : ∀ x' : BlockVec n, (∀ i : Fin N, x' i ∈ X i) →
      lagrangian f A b g sNext.x sNext.lam sNext.mu - (∑ i : Fin N, ⟪sNext.x i, u i⟫_ℝ) ≤
        lagrangian f A b g x' sNext.lam sNext.mu - (∑ i : Fin N, ⟪x' i, u i⟫_ℝ) := by
    intro x' hx'
    have hblock_le : ∀ i : Fin N,
        f i (sNext.x i) + ⟪sNext.lam, toEuclideanCLM (A i) (sNext.x i)⟫_ℝ +
          (∑ j : Fin M, sNext.mu.ofLp j * g j i (sNext.x i)) - ⟪sNext.x i, u i⟫_ℝ ≤
        f i (x' i) + ⟪sNext.lam, toEuclideanCLM (A i) (x' i)⟫_ℝ +
          (∑ j : Fin M, sNext.mu.ofLp j * g j i (x' i)) - ⟪x' i, u i⟫_ℝ := by
      intro i
      have hfi_le := hηi_ineq i (x' i) (hx' i)
      have hgi_le : ∀ j : Fin M,
          sNext.mu.ofLp j * g j i (sNext.x i) +
            ⟪sNext.mu.ofLp j • ξ j i, x' i - sNext.x i⟫_ℝ ≤
            sNext.mu.ofLp j * g j i (x' i) := fun j ↦ by
        have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ _)
          (fun z ↦ gExt j i z)).1 (hξi_bd i j).2 (x' i)
        rw [hgExt_eq j i (hprimal_mem i), hgExt_eq j i (hx' i), innerₗ_apply_apply] at hsub
        have hcomm : ⟪x' i - sNext.x i, ξi i j⟫_ℝ = ⟪ξ j i, x' i - sNext.x i⟫_ℝ :=
          real_inner_comm (ξi i j) (x' i - sNext.x i)
        have hsub' : g j i (sNext.x i) + ⟪ξ j i, x' i - sNext.x i⟫_ℝ ≤ g j i (x' i) := by
          linarith
        rw [real_inner_smul_left]
        nlinarith [hmuNext j]
      have hsum_gi : (∑ j : Fin M, sNext.mu.ofLp j * g j i (sNext.x i)) +
          ⟪∑ j : Fin M, sNext.mu.ofLp j • ξ j i, x' i - sNext.x i⟫_ℝ ≤
          ∑ j : Fin M, sNext.mu.ofLp j * g j i (x' i) := by
        rw [sum_inner, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hgi_le j
      have hAi : ⟪sNext.lam, toEuclideanCLM (A i) (x' i)⟫_ℝ -
          ⟪sNext.lam, toEuclideanCLM (A i) (sNext.x i)⟫_ℝ =
          ⟪toEuclideanCLM (A i)ᵀ sNext.lam, x' i - sNext.x i⟫_ℝ := by
        rw [← inner_sub_right, ← map_sub, inner_toEuclideanCLM_right]
      have hsum_vec : ηi i + toEuclideanCLM (A i)ᵀ sNext.lam +
          (∑ j : Fin M, sNext.mu.ofLp j • ξ j i) = u i := by
        have h0 := hzero_eq i
        have hlin_sub : toEuclideanCLM (A i)ᵀ (sNext.lam - gam) =
            toEuclideanCLM (A i)ᵀ sNext.lam - toEuclideanCLM (A i)ᵀ gam := map_sub _ _ _
        have hsum_sub : (∑ j : Fin M, (sNext.mu.ofLp j - nu.ofLp j) • ξ j i) =
            (∑ j : Fin M, sNext.mu.ofLp j • ξ j i) - ∑ j : Fin M, nu.ofLp j • ξ j i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ _
        change ηi i + toEuclideanCLM (A i)ᵀ sNext.lam + ∑ j : Fin M, sNext.mu.ofLp j • ξ j i =
          toEuclideanCLM (A i)ᵀ (sNext.lam - gam) +
            (∑ j : Fin M, (sNext.mu.ofLp j - nu.ofLp j) • ξ j i) -
            (1 / ρ) • (sNext.x i - s.x i)
        rw [hlin_sub, hsum_sub]
        calc ηi i + toEuclideanCLM (A i)ᵀ sNext.lam + ∑ j : Fin M, sNext.mu.ofLp j • ξ j i
            = (toEuclideanCLM (A i)ᵀ sNext.lam - toEuclideanCLM (A i)ᵀ gam) +
                ((∑ j : Fin M, sNext.mu.ofLp j • ξ j i) - ∑ j : Fin M, nu.ofLp j • ξ j i) -
                (1 / ρ) • (sNext.x i - s.x i) +
                (ηi i + toEuclideanCLM (A i)ᵀ gam + (∑ j : Fin M, nu.ofLp j • ξ j i) +
                  (1 / ρ) • (sNext.x i - s.x i)) := by abel
          _ = _ := by rw [h0, add_zero]
      have hu_in : ⟪u i, x' i - sNext.x i⟫_ℝ = ⟪x' i, u i⟫_ℝ - ⟪sNext.x i, u i⟫_ℝ := by
        rw [inner_sub_right, real_inner_comm (u i) (x' i), real_inner_comm (u i) (sNext.x i)]
      have hcomb_in : ⟪u i, x' i - sNext.x i⟫_ℝ =
          ⟪ηi i, x' i - sNext.x i⟫_ℝ + ⟪toEuclideanCLM (A i)ᵀ sNext.lam, x' i - sNext.x i⟫_ℝ +
            ⟪∑ j : Fin M, sNext.mu.ofLp j • ξ j i, x' i - sNext.x i⟫_ℝ := by
        rw [← hsum_vec, inner_add_left, inner_add_left]
      have hu_eq : ⟪x' i, u i⟫_ℝ - ⟪sNext.x i, u i⟫_ℝ =
          ⟪ηi i, x' i - sNext.x i⟫_ℝ + ⟪toEuclideanCLM (A i)ᵀ sNext.lam, x' i - sNext.x i⟫_ℝ +
            ⟪∑ j : Fin M, sNext.mu.ofLp j • ξ j i, x' i - sNext.x i⟫_ℝ := by
        rw [← hu_in, hcomb_in]
      calc f i (sNext.x i) + ⟪sNext.lam, toEuclideanCLM (A i) (sNext.x i)⟫_ℝ +
            (∑ j : Fin M, sNext.mu.ofLp j * g j i (sNext.x i)) - ⟪sNext.x i, u i⟫_ℝ
          = f i (sNext.x i) + (∑ j : Fin M, sNext.mu.ofLp j * g j i (sNext.x i)) +
              (⟪ηi i, x' i - sNext.x i⟫_ℝ +
                ⟪∑ j : Fin M, sNext.mu.ofLp j • ξ j i, x' i - sNext.x i⟫_ℝ +
                ⟪toEuclideanCLM (A i)ᵀ sNext.lam, x' i - sNext.x i⟫_ℝ) +
              ⟪sNext.lam, toEuclideanCLM (A i) (sNext.x i)⟫_ℝ -
              ⟪x' i, u i⟫_ℝ := by linarith [hu_eq]
        _ ≤ (f i (x' i) + ∑ j : Fin M, sNext.mu.ofLp j * g j i (x' i)) +
              (⟪sNext.lam, toEuclideanCLM (A i) (x' i)⟫_ℝ -
                ⟪sNext.lam, toEuclideanCLM (A i) (sNext.x i)⟫_ℝ) +
              ⟪sNext.lam, toEuclideanCLM (A i) (sNext.x i)⟫_ℝ - ⟪x' i, u i⟫_ℝ := by
            linarith [hfi_le, hsum_gi, hAi]
        _ = f i (x' i) + ⟪sNext.lam, toEuclideanCLM (A i) (x' i)⟫_ℝ +
              (∑ j : Fin M, sNext.mu.ofLp j * g j i (x' i)) - ⟪x' i, u i⟫_ℝ := by ring
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hblock_le i
    have hexp : ∀ z : BlockVec n,
        ∑ i : Fin N, (f i (z i) + ⟪sNext.lam, toEuclideanCLM (A i) (z i)⟫_ℝ +
          (∑ j : Fin M, sNext.mu.ofLp j * g j i (z i)) - ⟪z i, u i⟫_ℝ) =
        lagrangian f A b g z sNext.lam sNext.mu - (∑ i : Fin N, ⟪z i, u i⟫_ℝ) +
          ⟪sNext.lam, b⟫_ℝ := fun z ↦ by
      have hswap : (∑ i : Fin N, ∑ j : Fin M, sNext.mu.ofLp j * g j i (z i)) =
          ∑ j : Fin M, sNext.mu.ofLp j * ∑ i : Fin N, g j i (z i) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← inner_sum, ← linearCoupling_def,
        hswap]
      rw [lagrangian_def, inner_sub_right]; ring
    rw [hexp sNext.x, hexp x'] at hsum
    linarith
  exact ⟨hprimal_mem, hmuNext, hdual_max, hprimal_min⟩

/-- **Linear convergence rate of synchronous $N$-block PCPM** (Theorem 2.5,
`thm: N-PCPM linear convergence`, `main.tex:344-353`): assuming local Lipschitz
continuity of the inverse saddle mapping at the unique saddle point
$(\mathbf{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$ (`HasLipschitzInvSaddle`), nonempty closed convex
block sets $\mathcal{X}_i$, continuous convex block objectives, Lipschitz convex coupling
functions, and an admissible step size $\rho$, the squared saddle-point distance contracts at rate
$\theta^2$ with $0 < \theta < 1$ for all $k \ge \bar{k}$. -/
theorem pcpm_linear_convergence
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {L : Fin M → Fin N → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)} {τ a : ℝ}
    (hlipInv : HasLipschitzInvSaddle X f A b g xStar lamStar muStar τ a)
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hX_conv : ∀ i : Fin N, Convex ℝ (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    (hg_lip : HasLipschitzCoupling X g L)
    {ε ρ : ℝ} (hε : 0 < ε) (hstep : IsAdmissibleStepSize N M (aMax A) (lMax L) ε ρ)
    (s₀ : PCPMState N m M n) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ kBar : ℕ, ∀ k ≥ kBar,
      pcpmSaddleDistSq (pcpmIter X f A b g ρ s₀ (k + 1)) xStar lamStar muStar ≤
        θ ^ 2 * pcpmSaddleDistSq (pcpmIter X f A b g ρ s₀ k) xStar lamStar muStar := by
  obtain ⟨hs, _, hτ, ha, hinv_bound⟩ := hlipInv
  have hρ : 0 < ρ := hstep.1
  let seq := pcpmIter X f A b g ρ s₀
  let gam := fun k ↦ pcpmPredictorGam A b ρ (seq k).x (seq k).lam
  let nu := fun k ↦ pcpmPredictorNu g ρ (seq k).x (seq k).mu
  let R : ℕ → ℝ := fun k ↦
    blockNormSq ((seq (k + 1)).x - (seq k).x) + ‖gam k - (seq (k + 1)).lam‖ ^ 2 +
      ‖nu k - (seq (k + 1)).mu‖ ^ 2 + ‖gam k - (seq k).lam‖ ^ 2 + ‖nu k - (seq k).mu‖ ^ 2
  let Cconst : ℝ :=
    3 * (N : ℝ) * aMax A ^ 2 + 3 * (N : ℝ) * (M : ℝ) * lMax L ^ 2 + 3 / ρ ^ 2 + 2 / ρ ^ 2 + 1
  have hC_pos : 0 < Cconst := by
    have : 0 ≤ 3 * (N : ℝ) * aMax A ^ 2 := by positivity
    have : 0 ≤ 3 * (N : ℝ) * (M : ℝ) * lMax L ^ 2 := by positivity
    have : 0 ≤ 3 / ρ ^ 2 := by positivity
    have : 0 ≤ 2 / ρ ^ 2 := by positivity
    dsimp only [Cconst]; linarith
  obtain ⟨hres_x, hres_gam_lam, hres_nu_mu, hres_gam_prev, hres_nu_prev, _, _⟩ :=
    pcpm_residuals_tendsto_zero hs hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont
      hg_lip hε hstep s₀
  have hR_tendsto : Tendsto R atTop (𝓝 0) := by
    have hz := (((hres_x.add hres_gam_lam).add hres_nu_mu).add hres_gam_prev).add hres_nu_prev
    simpa only [add_zero] using hz
  have hτ2_pos : 0 < τ ^ 2 / Cconst := div_pos (sq_pos_of_pos hτ) hC_pos
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.1 hR_tendsto) (τ ^ 2 / Cconst) hτ2_pos
  let kBar : ℕ := max 1 k₀
  let β : ℝ := ε / ((a ^ 2 + 1) * Cconst)
  have hβ_pos : 0 < β := by positivity
  let θ : ℝ := Real.sqrt (1 / (1 + β))
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hθ_lt : θ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]
    linarith
  refine ⟨θ, hθ_pos, hθ_lt, kBar, fun k hk ↦ ?_⟩
  have hk_ge1 : 1 ≤ k := (le_max_left 1 k₀).trans hk
  have hk_ge_k0 : k₀ ≤ k := (le_max_right 1 k₀).trans hk
  have hRk_lt : R k < τ ^ 2 / Cconst := by
    have hmem := hk₀ k hk_ge_k0
    rw [dist_zero_right, Real.norm_of_nonneg] at hmem
    · exact hmem
    · have := blockNormSq_nonneg ((seq (k + 1)).x - (seq k).x)
      have : 0 ≤ ‖gam k - (seq (k + 1)).lam‖ ^ 2 := sq_nonneg _
      have : 0 ≤ ‖nu k - (seq (k + 1)).mu‖ ^ 2 := sq_nonneg _
      have : 0 ≤ ‖gam k - (seq k).lam‖ ^ 2 := sq_nonneg _
      have : 0 ≤ ‖nu k - (seq k).mu‖ ^ 2 := sq_nonneg _
      dsimp only [R]; linarith
  obtain ⟨ξ, hξ_bd, hinv⟩ := exists_subgrad_tilt_of_pcpmStep (A := A) b hX_ne hX_closed hX_conv
    hf_conv hf_cont hg_conv hg_cont hg_lip hρ (seq k)
  dsimp only at hinv
  let uk : BlockVec n := fun i ↦
    toEuclideanCLM (A i)ᵀ ((seq (k + 1)).lam - gam k) +
      (∑ j : Fin M, ((seq (k + 1)).mu.ofLp j - (nu k).ofLp j) • ξ j i) -
      (1 / ρ) • ((seq (k + 1)).x i - (seq k).x i)
  let vk : EuclideanSpace ℝ (Fin m) := -(1 / ρ) • ((seq (k + 1)).lam - (seq k).lam)
  let wk : EuclideanSpace ℝ (Fin M) := -(1 / ρ) • ((seq (k + 1)).mu - (seq k).mu)
  have hnorm_uk : blockNormSq uk ≤
      3 * (N : ℝ) * aMax A ^ 2 * ‖gam k - (seq (k + 1)).lam‖ ^ 2 +
        3 * (N : ℝ) * (M : ℝ) * lMax L ^ 2 * ‖nu k - (seq (k + 1)).mu‖ ^ 2 +
        (3 / ρ ^ 2) * blockNormSq ((seq (k + 1)).x - (seq k).x) := by
    have hblock : ∀ i : Fin N, ‖uk i‖ ^ 2 ≤
        3 * aMax A ^ 2 * ‖gam k - (seq (k + 1)).lam‖ ^ 2 +
          3 * (M : ℝ) * lMax L ^ 2 * ‖nu k - (seq (k + 1)).mu‖ ^ 2 +
          (3 / ρ ^ 2) * ‖(seq (k + 1)).x i - (seq k).x i‖ ^ 2 := fun i ↦ by
      let t₁ := toEuclideanCLM (A i)ᵀ ((seq (k + 1)).lam - gam k)
      let t₂ := ∑ j : Fin M, ((seq (k + 1)).mu.ofLp j - (nu k).ofLp j) • ξ j i
      let t₃ := (1 / ρ) • ((seq (k + 1)).x i - (seq k).x i)
      have huk_tri : ‖uk i‖ ≤ ‖t₁‖ + ‖t₂‖ + ‖t₃‖ :=
        (norm_sub_le (t₁ + t₂) t₃).trans (add_le_add_left (norm_add_le t₁ t₂) ‖t₃‖)
      have hsq3 : ‖uk i‖ ^ 2 ≤ 3 * (‖t₁‖ ^ 2 + ‖t₂‖ ^ 2 + ‖t₃‖ ^ 2) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) huk_tri 2
        nlinarith [sq_nonneg (‖t₁‖ - ‖t₂‖), sq_nonneg (‖t₁‖ - ‖t₃‖), sq_nonneg (‖t₂‖ - ‖t₃‖)]
      have ht₁ : ‖t₁‖ ^ 2 ≤ aMax A ^ 2 * ‖gam k - (seq (k + 1)).lam‖ ^ 2 := by
        have h := norm_transpose_toEuclideanCLM_apply_le_aMax A i ((seq (k + 1)).lam - gam k)
        rw [norm_sub_rev ((seq (k + 1)).lam) (gam k)] at h
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
      have ht₂ : ‖t₂‖ ^ 2 ≤ (M : ℝ) * lMax L ^ 2 * ‖nu k - (seq (k + 1)).mu‖ ^ 2 := by
        have hsum_norm : ‖t₂‖ ≤
            ∑ j : Fin M, |(seq (k + 1)).mu.ofLp j - (nu k).ofLp j| * lMax L := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hξ_bd j i).trans (le_lMax (hg_lip j i).1))
            (abs_nonneg _)
        have hcs : (∑ j : Fin M, |(seq (k + 1)).mu.ofLp j - (nu k).ofLp j| * lMax L) ^ 2 ≤
            (M : ℝ) * ∑ j : Fin M, (|(seq (k + 1)).mu.ofLp j - (nu k).ofLp j| * lMax L) ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
            (fun _ : Fin M ↦ (1 : ℝ))
            (fun j ↦ |(seq (k + 1)).mu.ofLp j - (nu k).ofLp j| * lMax L)
          simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
            using h
        have hsum_eq : ∑ j : Fin M, (|(seq (k + 1)).mu.ofLp j - (nu k).ofLp j| * lMax L) ^ 2 =
            lMax L ^ 2 * ‖nu k - (seq (k + 1)).mu‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, mul_pow]
          rw [← sq_abs ((nu k).ofLp j - (seq (k + 1)).mu.ofLp j), abs_sub_comm]
          simp only [sq_abs]
          ring
        have hsq1 := (pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2).trans hcs
        rw [hsum_eq] at hsq1; linarith
      have ht₃ : ‖t₃‖ ^ 2 = (1 / ρ ^ 2) * ‖(seq (k + 1)).x i - (seq k).x i‖ ^ 2 := by
        dsimp only [t₃]
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hρ.le), mul_pow, _root_.one_div_pow]
      calc ‖uk i‖ ^ 2 ≤ 3 * (‖t₁‖ ^ 2 + ‖t₂‖ ^ 2 + ‖t₃‖ ^ 2) := hsq3
        _ ≤ 3 * (aMax A ^ 2 * ‖gam k - (seq (k + 1)).lam‖ ^ 2 +
            (M : ℝ) * lMax L ^ 2 * ‖nu k - (seq (k + 1)).mu‖ ^ 2 +
            (1 / ρ ^ 2) * ‖(seq (k + 1)).x i - (seq k).x i‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add ht₁ ht₂) ht₃.le) (by norm_num)
        _ = 3 * aMax A ^ 2 * ‖gam k - (seq (k + 1)).lam‖ ^ 2 +
            3 * (M : ℝ) * lMax L ^ 2 * ‖nu k - (seq (k + 1)).mu‖ ^ 2 +
            (3 / ρ ^ 2) * ‖(seq (k + 1)).x i - (seq k).x i‖ ^ 2 := by ring
    rw [blockNormSq_def]
    calc ∑ i : Fin N, ‖uk i‖ ^ 2
        ≤ ∑ i : Fin N, (3 * aMax A ^ 2 * ‖gam k - (seq (k + 1)).lam‖ ^ 2 +
            3 * (M : ℝ) * lMax L ^ 2 * ‖nu k - (seq (k + 1)).mu‖ ^ 2 +
            (3 / ρ ^ 2) * ‖(seq (k + 1)).x i - (seq k).x i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hblock i
      _ = 3 * (N : ℝ) * aMax A ^ 2 * ‖gam k - (seq (k + 1)).lam‖ ^ 2 +
            3 * (N : ℝ) * (M : ℝ) * lMax L ^ 2 * ‖nu k - (seq (k + 1)).mu‖ ^ 2 +
            (3 / ρ ^ 2) * blockNormSq ((seq (k + 1)).x - (seq k).x) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, blockNormSq_def, Pi.sub_apply]; ring
  have hnorm_vk : ‖vk‖ ^ 2 ≤
      (2 / ρ ^ 2) * (‖gam k - (seq (k + 1)).lam‖ ^ 2 + ‖gam k - (seq k).lam‖ ^ 2) := by
    have htri : ‖(seq (k + 1)).lam - (seq k).lam‖ ≤
        ‖gam k - (seq k).lam‖ + ‖gam k - (seq (k + 1)).lam‖ := by
      rw [show (seq (k + 1)).lam - (seq k).lam =
        (gam k - (seq k).lam) - (gam k - (seq (k + 1)).lam) by abel]
      exact norm_sub_le _ _
    have hsq : ‖(seq (k + 1)).lam - (seq k).lam‖ ^ 2 ≤
        2 * (‖gam k - (seq (k + 1)).lam‖ ^ 2 + ‖gam k - (seq k).lam‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖gam k - (seq k).lam‖ - ‖gam k - (seq (k + 1)).lam‖)]
    have hvk_eq : ‖vk‖ ^ 2 = (1 / ρ ^ 2) * ‖(seq (k + 1)).lam - (seq k).lam‖ ^ 2 := by
      dsimp only [vk]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hρ), mul_pow,
        _root_.one_div_pow]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / ρ ^ 2)
    calc ‖vk‖ ^ 2 = (1 / ρ ^ 2) * ‖(seq (k + 1)).lam - (seq k).lam‖ ^ 2 := hvk_eq
      _ ≤ (1 / ρ ^ 2) * (2 * (‖gam k - (seq (k + 1)).lam‖ ^ 2 + ‖gam k - (seq k).lam‖ ^ 2)) :=
          hmul
      _ = (2 / ρ ^ 2) * (‖gam k - (seq (k + 1)).lam‖ ^ 2 + ‖gam k - (seq k).lam‖ ^ 2) := by ring
  have hnorm_wk : ‖wk‖ ^ 2 ≤
      (2 / ρ ^ 2) * (‖nu k - (seq (k + 1)).mu‖ ^ 2 + ‖nu k - (seq k).mu‖ ^ 2) := by
    have htri : ‖(seq (k + 1)).mu - (seq k).mu‖ ≤
        ‖nu k - (seq k).mu‖ + ‖nu k - (seq (k + 1)).mu‖ := by
      rw [show (seq (k + 1)).mu - (seq k).mu =
        (nu k - (seq k).mu) - (nu k - (seq (k + 1)).mu) by abel]
      exact norm_sub_le _ _
    have hsq : ‖(seq (k + 1)).mu - (seq k).mu‖ ^ 2 ≤
        2 * (‖nu k - (seq (k + 1)).mu‖ ^ 2 + ‖nu k - (seq k).mu‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖nu k - (seq k).mu‖ - ‖nu k - (seq (k + 1)).mu‖)]
    have hwk_eq : ‖wk‖ ^ 2 = (1 / ρ ^ 2) * ‖(seq (k + 1)).mu - (seq k).mu‖ ^ 2 := by
      dsimp only [wk]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hρ), mul_pow,
        _root_.one_div_pow]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / ρ ^ 2)
    calc ‖wk‖ ^ 2 = (1 / ρ ^ 2) * ‖(seq (k + 1)).mu - (seq k).mu‖ ^ 2 := hwk_eq
      _ ≤ (1 / ρ ^ 2) * (2 * (‖nu k - (seq (k + 1)).mu‖ ^ 2 + ‖nu k - (seq k).mu‖ ^ 2)) := hmul
      _ = (2 / ρ ^ 2) * (‖nu k - (seq (k + 1)).mu‖ ^ 2 + ‖nu k - (seq k).mu‖ ^ 2) := by ring
  have htilt_le_CR : blockNormSq uk + ‖vk‖ ^ 2 + ‖wk‖ ^ 2 ≤ Cconst * R k := by
    have hc1 : 3 / ρ ^ 2 ≤ Cconst := by
      have h1 : 0 ≤ 3 * (N : ℝ) * aMax A ^ 2 := by positivity
      have h2 : 0 ≤ 3 * (N : ℝ) * (M : ℝ) * lMax L ^ 2 := by positivity
      have h3 : 0 ≤ 2 / ρ ^ 2 := by positivity
      dsimp only [Cconst]; linarith
    have hc2 : 3 * (N : ℝ) * aMax A ^ 2 + 2 / ρ ^ 2 ≤ Cconst := by
      have h1 : 0 ≤ 3 * (N : ℝ) * (M : ℝ) * lMax L ^ 2 := by positivity
      have h2 : 0 ≤ 3 / ρ ^ 2 := by positivity
      dsimp only [Cconst]; linarith
    have hc3 : 3 * (N : ℝ) * (M : ℝ) * lMax L ^ 2 + 2 / ρ ^ 2 ≤ Cconst := by
      have h1 : 0 ≤ 3 * (N : ℝ) * aMax A ^ 2 := by positivity
      have h2 : 0 ≤ 3 / ρ ^ 2 := by positivity
      dsimp only [Cconst]; linarith
    have hc4 : 2 / ρ ^ 2 ≤ Cconst := by
      have h1 : 0 ≤ 3 * (N : ℝ) * aMax A ^ 2 := by positivity
      have h2 : 0 ≤ 3 * (N : ℝ) * (M : ℝ) * lMax L ^ 2 := by positivity
      have h3 : 0 ≤ 3 / ρ ^ 2 := by positivity
      dsimp only [Cconst]; linarith
    have ht1 := mul_le_mul_of_nonneg_right hc1 (blockNormSq_nonneg ((seq (k + 1)).x - (seq k).x))
    have ht2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖gam k - (seq (k + 1)).lam‖)
    have ht3 := mul_le_mul_of_nonneg_right hc3 (sq_nonneg ‖nu k - (seq (k + 1)).mu‖)
    have ht4 := mul_le_mul_of_nonneg_right hc4 (sq_nonneg ‖gam k - (seq k).lam‖)
    have ht5 := mul_le_mul_of_nonneg_right hc4 (sq_nonneg ‖nu k - (seq k).mu‖)
    calc blockNormSq uk + ‖vk‖ ^ 2 + ‖wk‖ ^ 2
        ≤ (3 / ρ ^ 2) * blockNormSq ((seq (k + 1)).x - (seq k).x) +
            (3 * (N : ℝ) * aMax A ^ 2 + 2 / ρ ^ 2) * ‖gam k - (seq (k + 1)).lam‖ ^ 2 +
            (3 * (N : ℝ) * (M : ℝ) * lMax L ^ 2 + 2 / ρ ^ 2) * ‖nu k - (seq (k + 1)).mu‖ ^ 2 +
            (2 / ρ ^ 2) * ‖gam k - (seq k).lam‖ ^ 2 + (2 / ρ ^ 2) * ‖nu k - (seq k).mu‖ ^ 2 := by
          linarith [hnorm_uk, hnorm_vk, hnorm_wk]
      _ ≤ Cconst * blockNormSq ((seq (k + 1)).x - (seq k).x) +
            Cconst * ‖gam k - (seq (k + 1)).lam‖ ^ 2 +
            Cconst * ‖nu k - (seq (k + 1)).mu‖ ^ 2 +
            Cconst * ‖gam k - (seq k).lam‖ ^ 2 +
            Cconst * ‖nu k - (seq k).mu‖ ^ 2 :=
          add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5
      _ = Cconst * R k := by dsimp only [R]; ring
  have htilt_le_tau : blockNormSq uk + ‖vk‖ ^ 2 + ‖wk‖ ^ 2 ≤ τ ^ 2 :=
    htilt_le_CR.trans ((mul_le_mul_of_nonneg_left hRk_lt.le hC_pos.le).trans_eq
      (mul_div_cancel₀ (τ ^ 2) hC_pos.ne'))
  have hdist_tilt : pcpmSaddleDistSq (seq (k + 1)) xStar lamStar muStar ≤
      a ^ 2 * (blockNormSq uk + ‖vk‖ ^ 2 + ‖wk‖ ^ 2) := by
    rw [pcpmSaddleDistSq_def]
    exact hinv_bound uk vk wk (seq (k + 1)).x (seq (k + 1)).lam (seq (k + 1)).mu hinv htilt_le_tau
  have hdist_a1 : pcpmSaddleDistSq (seq (k + 1)) xStar lamStar muStar ≤
      (a ^ 2 + 1) * Cconst * R k := by
    have hnn : 0 ≤ blockNormSq uk + ‖vk‖ ^ 2 + ‖wk‖ ^ 2 :=
      add_nonneg (add_nonneg (blockNormSq_nonneg uk) (sq_nonneg _)) (sq_nonneg _)
    have h1 : a ^ 2 * (blockNormSq uk + ‖vk‖ ^ 2 + ‖wk‖ ^ 2) ≤
        (a ^ 2 + 1) * (blockNormSq uk + ‖vk‖ ^ 2 + ‖wk‖ ^ 2) := by nlinarith
    have h2 : (a ^ 2 + 1) * (blockNormSq uk + ‖vk‖ ^ 2 + ‖wk‖ ^ 2) ≤
        (a ^ 2 + 1) * (Cconst * R k) := mul_le_mul_of_nonneg_left htilt_le_CR (by positivity)
    exact hdist_tilt.trans (h1.trans (h2.trans_eq (by ring)))
  have hmem_k : ∀ i : Fin N, (seq k).x i ∈ X i := fun i ↦
    pcpmIter_x_mem A b hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont hρ s₀ hk_ge1 i
  have hdesc := pcpm_lyapunov_descent_le hs hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont hg_lip
    hstep hmem_k
  change pcpmSaddleDistSq (seq (k + 1)) xStar lamStar muStar ≤
    pcpmSaddleDistSq (seq k) xStar lamStar muStar - ε * R k at hdesc
  have hβ_le : β * pcpmSaddleDistSq (seq (k + 1)) xStar lamStar muStar ≤ ε * R k := by
    have hmul := mul_le_mul_of_nonneg_left hdist_a1 hβ_pos.le
    have hβ_eq : β * ((a ^ 2 + 1) * Cconst * R k) = ε * R k := by
      dsimp only [β]
      have hden : (a ^ 2 + 1) * Cconst ≠ 0 := by positivity
      field_simp [hden]
    exact hmul.trans_eq hβ_eq
  have h1β : (1 + β) * pcpmSaddleDistSq (seq (k + 1)) xStar lamStar muStar ≤
      pcpmSaddleDistSq (seq k) xStar lamStar muStar := by
    calc (1 + β) * pcpmSaddleDistSq (seq (k + 1)) xStar lamStar muStar
        = pcpmSaddleDistSq (seq (k + 1)) xStar lamStar muStar +
            β * pcpmSaddleDistSq (seq (k + 1)) xStar lamStar muStar := by ring
      _ ≤ (pcpmSaddleDistSq (seq k) xStar lamStar muStar - ε * R k) + ε * R k :=
          add_le_add hdesc hβ_le
      _ = pcpmSaddleDistSq (seq k) xStar lamStar muStar := by ring
  have hθ_sq : θ ^ 2 = 1 / (1 + β) := Real.sq_sqrt (by positivity)
  rw [hθ_sq, one_div_mul_eq_div, le_div_iff₀ (by linarith)]
  exact h1β.trans_eq' (mul_comm _ _)

end LinearConvergence

end Papers.arxiv_2103_13560
