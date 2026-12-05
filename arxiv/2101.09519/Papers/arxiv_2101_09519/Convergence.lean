module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Dang Quang Long, "A unified
   approach to study the existence and numerical solution of functional differential equation",
   arXiv:2101.09519 (v1), https://arxiv.org/abs/2101.09519. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09519.OperatorExistence
public import Papers.arxiv_2101_09519.QuadratureAndRegularity

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Discrete Iterate Convergence and Total Error Estimates

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Proposition 4 (``) and Theorem 3 (``) from Section 3 of
`Preprint_Paper2.tex` (`arXiv:2101.09519v1`).

## Main declarations

* **Discrete quadrature error propagation helpers**:
  - `Papers.arxiv_2101_09519.stripRadius_add`: additive decomposition
    `stripRadius B a b (M + δ) = stripRadius B a b M + greenL1Bound B a * δ`.
  - `Papers.arxiv_2101_09519.abs_discU_sub_contU_le`,
    `Papers.arxiv_2101_09519.abs_discV_sub_contV_le`: single-step grid error propagation bounds
    relating `|U_k(t_i) - u_k(t_i)|` and `|V_k(t_i) - v_k(t_i)|` to
    `‖Ψ_k - ψ_k‖_{\bar{ω}_h}` and the `O((a / N)²)` trapezoidal quadrature error.
* **Discrete vs. continuous iterate error (Proposition 4, ``)**:
  - `Papers.arxiv_2101_09519.prop4_discrete_error`: inductive `O((a / N)²)` grid max-norm
    estimates for `Ψ_k - ψ_k`, `U_k - u_k`, and `V_k - v_k` at each iteration `k : ℕ` for all
    sufficiently large grid sizes `N ≥ N₀`.
* **Total discrete method error estimate (Theorem 3, ``)**:
  - `Papers.arxiv_2101_09519.thm3_total_error`: combination of Theorem 2 (``) and
    Proposition 4 (``) yielding the total grid max-norm bound
    `‖U_k - u‖_{\bar{\omega}_h} ≤ M₀ (q^k / (1 - q)) d + C_k (a / N)²`.
* **Discrete strip-escape counterexample**:
  - `Papers.arxiv_2101_09519.discrete_iterate_exits_domainDM`: concrete non-resonant BVP
    satisfying all hypotheses of Theorem 1 on `\mathcal{D}_M` where for every grid size `N ≥ 1`,
    the discrete iterate `U_0` leaves `[-stripRadius, stripRadius]`.

## Source correspondence

`Preprint_Paper2.tex` (`arXiv:2101.09519v1`), Section 3:
* Proposition 4 (``, `\eqref{est1}`–`\eqref{eq:39}`):
  `Papers.arxiv_2101_09519.abs_discU_sub_contU_le`,
  `Papers.arxiv_2101_09519.abs_discV_sub_contV_le`,
  `Papers.arxiv_2101_09519.prop4_discrete_error`.
* Theorem 3 (``):
  `Papers.arxiv_2101_09519.thm3_total_error`.

## Formalization Notes

* Section 3 (``, ``):
  1. The statements say "Under the assumptions of Theorem 1" without repeating Proposition 2's
     and Proposition 3's `C²` smoothness assumptions on `f` and `φ`.
  2. The proof invokes the Lipschitz condition for `f` on `\mathcal{D}_M` directly on the discrete
     iterates `(t_i, U_k(t_i), V_k(t_i))` (`\eqref{eq:35}`), whereas for every finite step size
     `h = a / N`, discrete quadrature errors can move `(t_i, U_k(t_i), V_k(t_i))` outside
     `\mathcal{D}_M` by `O(h²)` (`Papers.arxiv_2101_09519.discrete_iterate_exits_domainDM`).
     Here `prop4_discrete_error` and `thm3_total_error` state `C²` regularity of `φ` on `[0, a]`
     and of `f` on the enlarged compact strip `domainDM B a b (M + 1)`, from which Lipschitz
     continuity on `domainDM B a b (M + 1)` follows automatically via the mean value theorem.
-/

@[expose] public section

namespace Papers.arxiv_2101_09519

open Set intervalIntegral ODE.ThirdOrderBVP

/-! ### 1. Strip Radius and Discrete Quadrature Error Propagation Helpers -/

/-- Additive decomposition of the strip radius `stripRadius B a b (M + δ)`. -/
lemma stripRadius_add (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ) (M δ : ℝ) :
    stripRadius B a b (M + δ) = stripRadius B a b M + greenL1Bound B a * δ := by
  rw [stripRadius_def, stripRadius_def]
  ring

private lemma abs_bvpApprox_sub_bvpSolution_le {B : Fin 3 → BoundaryFunctional} {a : ℝ}
    (ha : 0 ≤ a) (b : Fin 3 → ℝ) {N : ℕ} (hN : 0 < N) (t : ℝ) {Ψ : ℕ → ℝ} {ψ : ℝ → ℝ}
    {Cq Ct : ℝ}
    (hq : |greenOp B a ψ t - discGreenOp B a N t (fun j ↦ ψ (gridNode a N j))| ≤
      Cq * (a / N) ^ 2)
    (ht : trapSum (fun s ↦ |greenKernel B a t s|) a N ≤
      greenL1Bound B a + Ct * (a / N) ^ 2) :
    |(boundaryPoly B a b t + discGreenOp B a N t Ψ) - bvpSolution B a b ψ t| ≤
      (greenL1Bound B a + Ct * (a / N) ^ 2) *
        gridMaxNorm N (fun j ↦ Ψ j - ψ (gridNode a N j)) + Cq * (a / N) ^ 2 := by
  have hsplit :
      (boundaryPoly B a b t + discGreenOp B a N t Ψ) - bvpSolution B a b ψ t =
        (discGreenOp B a N t Ψ -
            discGreenOp B a N t (fun j ↦ ψ (gridNode a N j))) +
          (discGreenOp B a N t (fun j ↦ ψ (gridNode a N j)) - greenOp B a ψ t) := by
    rw [bvpSolution_def]
    ring
  have hstab :
      |discGreenOp B a N t Ψ - discGreenOp B a N t (fun j ↦ ψ (gridNode a N j))| ≤
        (greenL1Bound B a + Ct * (a / N) ^ 2) *
          gridMaxNorm N (fun j ↦ Ψ j - ψ (gridNode a N j)) := by
    have h1 := abs_discGreenOp_sub_le B ha hN t Ψ (fun j ↦ ψ (gridNode a N j))
    rw [← trapSum_eq_compositeTrapezoidal _ a hN] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ht (gridMaxNorm_nonneg N _))
  have hquad :
      |discGreenOp B a N t (fun j ↦ ψ (gridNode a N j)) - greenOp B a ψ t| ≤
        Cq * (a / N) ^ 2 := by
    rw [abs_sub_comm]
    exact hq
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hstab hquad)

/-- Pointwise error propagation bound for `discU` against `contU` at `t_i = gridNode a N i` in
terms of the grid max-norm
`gridMaxNorm N (fun j ↦ discPsi ... k j - contPsi ... k (gridNode a N j))` and the trapezoidal
quadrature error (`\eqref{eq:39}`). -/
theorem abs_discU_sub_contU_le {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (b : Fin 3 → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (k i : ℕ) {Cq Ct : ℝ}
    (hq : |greenOp B a (contPsi B a b f φ ψ₀ k) (gridNode a N i) -
        discGreenOp B a N (gridNode a N i)
          (fun j ↦ contPsi B a b f φ ψ₀ k (gridNode a N j))| ≤
      Cq * (a / N) ^ 2)
    (ht : trapSum (fun s ↦ |greenKernel B a (gridNode a N i) s|) a N ≤
      greenL1Bound B a + Ct * (a / N) ^ 2) :
    |discU B a b f φ N k i - contU B a b f φ ψ₀ k (gridNode a N i)| ≤
      (greenL1Bound B a + Ct * (a / N) ^ 2) *
        gridMaxNorm N
          (fun j ↦ discPsi B a b f φ N k j - contPsi B a b f φ ψ₀ k (gridNode a N j)) +
        Cq * (a / N) ^ 2 := by
  rw [discU_def, contU_def]
  exact abs_bvpApprox_sub_bvpSolution_le ha.le b hN (gridNode a N i) hq ht

/-- Pointwise error propagation bound for `discV` against `contV` at `t_i = gridNode a N i` (i.e.,
at delayed nodes `ξ_i = φ(t_i)`) in terms of the grid max-norm
`gridMaxNorm N (fun j ↦ discPsi ... k j - contPsi ... k (gridNode a N j))` and the trapezoidal
quadrature error (`\eqref{eq:36}`). -/
theorem abs_discV_sub_contV_le {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (b : Fin 3 → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (k i : ℕ) {Cq Ct : ℝ}
    (hq : |greenOp B a (contPsi B a b f φ ψ₀ k) (φ (gridNode a N i)) -
        discGreenOp B a N (φ (gridNode a N i))
          (fun j ↦ contPsi B a b f φ ψ₀ k (gridNode a N j))| ≤
      Cq * (a / N) ^ 2)
    (ht : trapSum (fun s ↦ |greenKernel B a (φ (gridNode a N i)) s|) a N ≤
      greenL1Bound B a + Ct * (a / N) ^ 2) :
    |discV B a b f φ N k i - contV B a b f φ ψ₀ k (gridNode a N i)| ≤
      (greenL1Bound B a + Ct * (a / N) ^ 2) *
        gridMaxNorm N
          (fun j ↦ discPsi B a b f φ N k j - contPsi B a b f φ ψ₀ k (gridNode a N j)) +
        Cq * (a / N) ^ 2 := by
  rw [discV_def, contV_eq_bvpSolution]
  exact abs_bvpApprox_sub_bvpSolution_le ha.le b hN (φ (gridNode a N i)) hq ht

private lemma defaultContIterates_abs_le_stripRadius {B : Fin 3 → BoundaryFunctional} {a : ℝ}
    (ha : 0 < a) {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 a) :
    |contU B a b f φ (defaultPsi0 f) k t| ≤ stripRadius B a b M ∧
      |contV B a b f φ (defaultPsi0 f) k t| ≤ stripRadius B a b M := by
  have hψ₀_cont : ContinuousOn (defaultPsi0 f) (Icc 0 a) :=
    defaultPsi0_continuousOn (B := B) (b := b) ha.le hM hf_cont
  have hψ₀_bound : ∀ s ∈ Icc 0 a, |defaultPsi0 f s| ≤ M := fun _ hs ↦
    abs_defaultPsi0_le (B := B) (b := b) ha.le hM hf_bound hs
  have hψk_cont : ContinuousOn (contPsi B a b f φ (defaultPsi0 f) k) (Icc 0 a) :=
    contPsi_continuousOn ha hφ_cont hφ_mem hf_cont hf_bound hψ₀_cont hψ₀_bound k
  have hψk_bound : ∀ s ∈ Icc 0 a, |contPsi B a b f φ (defaultPsi0 f) k s| ≤ M := fun _ hs ↦
    abs_contPsi_le ha hφ_cont hφ_mem hf_cont hf_bound hψ₀_cont hψ₀_bound k hs
  refine ⟨?_, ?_⟩
  · rw [contU_def]
    exact abs_bvpSolution_le_stripRadius b hψk_cont hψk_bound ht
  · rw [contV_eq_bvpSolution]
    exact abs_bvpSolution_le_stripRadius b hψk_cont hψk_bound (hφ_mem t ht)

private lemma domainDM_subset_add {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a)
    (b : Fin 3 → ℝ) {M δ : ℝ} (hδ : 0 ≤ δ) :
    domainDM B a b M ⊆ domainDM B a b (M + δ) := by
  intro p hp
  rw [mem_domainDM_iff] at hp ⊢
  have hR_le : stripRadius B a b M ≤ stripRadius B a b (M + δ) := by
    rw [stripRadius_add]
    have hM0 : 0 ≤ greenL1Bound B a := greenL1Bound_nonneg B ha
    linarith [mul_nonneg hM0 hδ]
  exact ⟨hp.1, hp.2.1.trans hR_le, hp.2.2.trans hR_le⟩

private lemma exists_lip_on_domainDM_of_contDiffOn {B : Fin 3 → BoundaryFunctional} {a : ℝ}
    (ha : 0 < a) (hB : IsNonresonant B a) (b : Fin 3 → ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hf_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b (M + δ))) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ p₁ ∈ domainDM B a b (M + δ), ∀ p₂ ∈ domainDM B a b (M + δ),
        p₁.1 = p₂.1 → |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤
          K * |p₂.2.1 - p₁.2.1| + K * |p₂.2.2 - p₁.2.2| := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ f p.1 p.2.1 p.2.2
  let s : Set (ℝ × ℝ × ℝ) := domainDM B a b (M + δ)
  have hR : 0 < stripRadius B a b (M + δ) := stripRadius_pos ha hB b (by linarith)
  have hs_ud : UniqueDiffOn ℝ s := uniqueDiffOn_domainDM ha hR
  have hs_comp : IsCompact s := isCompact_domainDM B a b (M + δ)
  have hs_ne : s.Nonempty := ⟨(0, 0, 0), zero_mem_domainDM ha.le hR.le⟩
  have hs_conv : Convex ℝ s := by
    rw [show s = domainDM B a b (M + δ) from rfl, domainDM_def]
    exact (convex_Icc 0 a).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hcont : ContinuousOn (fun x ↦ ‖fderivWithin ℝ F s x‖) s :=
    (hf_cd.continuousOn_fderivWithin hs_ud (by norm_num)).norm
  obtain ⟨x₀, _, hx₀⟩ := hs_comp.exists_isMaxOn hs_ne hcont
  refine ⟨‖fderivWithin ℝ F s x₀‖, norm_nonneg _, fun p₁ hp₁ p₂ hp₂ h1 ↦ ?_⟩
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt F (fderivWithin ℝ F s x) s x := fun x hx ↦
    (hf_cd.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  have hbound : ∀ x ∈ s, ‖fderivWithin ℝ F s x‖ ≤ ‖fderivWithin ℝ F s x₀‖ := fun x hx ↦ hx₀ hx
  have hmv := hs_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound hp₁ hp₂
  rw [Real.norm_eq_abs] at hmv
  have hnorm : ‖p₂ - p₁‖ ≤ |p₂.2.1 - p₁.2.1| + |p₂.2.2 - p₁.2.2| := by
    rw [Prod.norm_def, Prod.norm_def]
    simp only [Prod.snd_sub, Prod.fst_sub, Real.norm_eq_abs, h1, sub_self, abs_zero]
    have h02 : 0 ≤ |p₂.2.1 - p₁.2.1| := abs_nonneg _
    have h03 : 0 ≤ |p₂.2.2 - p₁.2.2| := abs_nonneg _
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  calc
    |F p₂ - F p₁| ≤ ‖fderivWithin ℝ F s x₀‖ * ‖p₂ - p₁‖ := hmv
    _ ≤ ‖fderivWithin ℝ F s x₀‖ * (|p₂.2.1 - p₁.2.1| + |p₂.2.2 - p₁.2.2|) :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = ‖fderivWithin ℝ F s x₀‖ * |p₂.2.1 - p₁.2.1| +
        ‖fderivWithin ℝ F s x₀‖ * |p₂.2.2 - p₁.2.2| := by ring

private lemma exists_grid_threshold_sq_le {a C ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ N₀ ≤ N₁ ∧ ∀ {N : ℕ}, N₁ ≤ N → C * (a / N) ^ 2 ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (C * a ^ 2 / ε)
  refine ⟨max N₀ (max 1 M), le_trans (le_max_left 1 M) (le_max_right N₀ _),
    le_max_left N₀ _, fun {N} hN ↦ ?_⟩
  have h1N : 1 ≤ N := le_trans (le_trans (le_max_left 1 M) (le_max_right N₀ _)) hN
  have hMN : M ≤ N := le_trans (le_trans (le_max_right 1 M) (le_max_right N₀ _)) hN
  have h1N_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1N
  have hMN_real : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hCa2 : C * a ^ 2 ≤ ε * (N : ℝ) ^ 2 := by
    have hlt : C * a ^ 2 / ε ≤ (N : ℝ) ^ 2 := hM.le.trans (hMN_real.trans hN_sq)
    linarith [(div_le_iff₀ hε).mp hlt]
  calc
    C * (a / (N : ℝ)) ^ 2 = (C * a ^ 2) / (N : ℝ) ^ 2 := by ring
    _ ≤ ε := (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr hCa2

private lemma discIterate_mem_domainDM_add {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {M δ : ℝ}
    {N k i : ℕ} (hN : 0 < N) (hi : i ≤ N)
    (hu_cont : |contU B a b f φ (defaultPsi0 f) k (gridNode a N i)| ≤ stripRadius B a b M)
    (hv_cont : |contV B a b f φ (defaultPsi0 f) k (gridNode a N i)| ≤ stripRadius B a b M)
    (hu_err : |discU B a b f φ N k i - contU B a b f φ (defaultPsi0 f) k (gridNode a N i)| ≤
      greenL1Bound B a * δ)
    (hv_err : |discV B a b f φ N k i - contV B a b f φ (defaultPsi0 f) k (gridNode a N i)| ≤
      greenL1Bound B a * δ) :
    (gridNode a N i, discU B a b f φ N k i, discV B a b f φ N k i) ∈
      domainDM B a b (M + δ) := by
  rw [mem_domainDM_iff]
  refine ⟨gridNode_mem_Icc ha.le hN hi, ?_, ?_⟩
  · have htri : |discU B a b f φ N k i| ≤
        |discU B a b f φ N k i - contU B a b f φ (defaultPsi0 f) k (gridNode a N i)| +
          |contU B a b f φ (defaultPsi0 f) k (gridNode a N i)| := by
      simpa using abs_add_le
        (discU B a b f φ N k i - contU B a b f φ (defaultPsi0 f) k (gridNode a N i))
        (contU B a b f φ (defaultPsi0 f) k (gridNode a N i))
    rw [stripRadius_add]
    linarith
  · have htri : |discV B a b f φ N k i| ≤
        |discV B a b f φ N k i - contV B a b f φ (defaultPsi0 f) k (gridNode a N i)| +
          |contV B a b f φ (defaultPsi0 f) k (gridNode a N i)| := by
      simpa using abs_add_le
        (discV B a b f φ N k i - contV B a b f φ (defaultPsi0 f) k (gridNode a N i))
        (contV B a b f φ (defaultPsi0 f) k (gridNode a N i))
    rw [stripRadius_add]
    linarith

/-! ### 2. Proposition 4 (``): `O(h²)` Discrete vs. Continuous Iterate Error -/

/-- **Proposition 4 (``, `\eqref{est1}`–`\eqref{eq:39}`)**: under the bound
`|f| ≤ M` on `domainDM B a b M` together with `C²` regularity of `φ` on `[0, a]` and of `f` on
the slightly enlarged compact strip `domainDM B a b (M + 1)`, for every iteration index `k : ℕ`,
there exist `C_k ≥ 0` and `N_0 ≥ 1` such that for all `N ≥ N_0`, the discrete iterates
`discPsi`, `discU`, and `discV` approximate the continuous iterates `contPsi`, `contU`, and `contV`
to order `O((a / N)²)` in the discrete grid max-norm `gridMaxNorm N`. -/
theorem prop4_discrete_error {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hφ_cd : ContDiffOn ℝ 2 φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b (M + 1)))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M) :
    ∀ k : ℕ, ∃ C_k ≥ 0, ∃ N_0 ≥ 1, ∀ {N : ℕ}, N_0 ≤ N →
      gridMaxNorm N
          (fun i ↦ discPsi B a b f φ N k i -
            contPsi B a b f φ (defaultPsi0 f) k (gridNode a N i)) ≤
        C_k * (a / N) ^ 2 ∧
      gridMaxNorm N
          (fun i ↦ discU B a b f φ N k i -
            contU B a b f φ (defaultPsi0 f) k (gridNode a N i)) ≤
        C_k * (a / N) ^ 2 ∧
      gridMaxNorm N
          (fun i ↦ discV B a b f φ N k i -
            contV B a b f φ (defaultPsi0 f) k (gridNode a N i)) ≤
        C_k * (a / N) ^ 2 := by
  have hsub : domainDM B a b M ⊆ domainDM B a b (M + 1) :=
    domainDM_subset_add ha.le b zero_le_one
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M) :=
    hf_cd.continuousOn.mono hsub
  have hψ₀_cont : ContinuousOn (defaultPsi0 f) (Icc 0 a) :=
    defaultPsi0_continuousOn (B := B) (b := b) ha.le hM hf_cont
  have hψ₀_bound : ∀ t ∈ Icc 0 a, |defaultPsi0 f t| ≤ M := fun _ ht ↦
    abs_defaultPsi0_le (B := B) (b := b) ha.le hM hf_bound ht
  have hψ₀_cd : ContDiffOn ℝ 2 (defaultPsi0 f) (Icc 0 a) :=
    defaultPsi0_contDiffOn_of_contDiffOn (hf_cd.mono hsub) fun t ht ↦ by
      rw [mem_domainDM_iff]
      exact ⟨ht, by simpa using stripRadius_nonneg ha.le b hM,
        by simpa using stripRadius_nonneg ha.le b hM⟩
  have hreg := prop2_contDiffOn_iterates (B := B) ha b (hf_cd.mono hsub) hφ_cd hφ_mem hψ₀_cd
    fun k t ht ↦ by
      have hcb := defaultContIterates_abs_le_stripRadius (B := B) ha hM
        hφ_cd.continuousOn hφ_mem hf_cont hf_bound k ht
      rw [mem_domainDM_iff]
      exact ⟨ht, hcb.1, hcb.2⟩
  obtain ⟨L', hL'_nn, hf_lip_ext⟩ :=
    exists_lip_on_domainDM_of_contDiffOn ha hB b hM zero_lt_one hf_cd
  obtain ⟨Ct, hCt_nn, htrap⟩ := remark_prop3_trapSum_absGreen_le (B := B) ha hφ_mem
  have hM0_pos : 0 < greenL1Bound B a := greenL1Bound_pos ha hB
  have hε_pos : 0 < greenL1Bound B a * 1 := by simpa using hM0_pos
  have hR_le : stripRadius B a b M ≤ stripRadius B a b (M + 1) := by
    rw [stripRadius_add]
    linarith
  intro k
  induction k with
  | zero =>
      obtain ⟨Cq₀, hCq₀_nn, hquad₀⟩ :=
        prop3_greenOp_grid_and_delay (B := B) ha hφ_mem (hreg 0).1
      refine ⟨Cq₀, hCq₀_nn, 1, le_rfl, fun {N} hN1 ↦ ?_⟩
      have hN : 0 < N := Nat.succ_le_iff.mp hN1
      have hpsi0_zero :
          gridMaxNorm N
              (fun i ↦ discPsi B a b f φ N 0 i -
                contPsi B a b f φ (defaultPsi0 f) 0 (gridNode a N i)) = 0 := by
        refine le_antisymm (gridMaxNorm_le_iff.mpr fun i _ ↦ ?_) (gridMaxNorm_nonneg N _)
        simp [discPsi_zero, contPsi_zero, defaultPsi0_def]
      refine ⟨?_, ?_, ?_⟩
      · rw [hpsi0_zero]
        exact mul_nonneg hCq₀_nn (sq_nonneg _)
      · refine gridMaxNorm_le_iff.mpr fun i hi ↦ ?_
        have h1 := abs_discU_sub_contU_le ha b f φ (defaultPsi0 f) hN 0 i
          (hquad₀ hN i hi).1 (htrap hN i hi).1
        rw [hpsi0_zero, mul_zero, zero_add] at h1
        exact h1
      · refine gridMaxNorm_le_iff.mpr fun i hi ↦ ?_
        have h1 := abs_discV_sub_contV_le ha b f φ (defaultPsi0 f) hN 0 i
          (hquad₀ hN i hi).2 (htrap hN i hi).2
        rw [hpsi0_zero, mul_zero, zero_add] at h1
        exact h1
  | succ k ih =>
      obtain ⟨Ck, hCk_nn, N₀, hN₀_ge, hih⟩ := ih
      obtain ⟨N₁, hN₁_ge, hN₀_le, hsmall⟩ :=
        exists_grid_threshold_sq_le (a := a) (C := Ck) hε_pos N₀
      obtain ⟨Cq₁, hCq₁_nn, hquad₁⟩ :=
        prop3_greenOp_grid_and_delay (B := B) ha hφ_mem (hreg (k + 1)).1
      let L_tot : ℝ := L' + L'
      let K_trap : ℝ := greenL1Bound B a + Ct * a ^ 2
      have hL_tot_nn : 0 ≤ L_tot := add_nonneg hL'_nn hL'_nn
      have hK_trap_nn : 0 ≤ K_trap :=
        add_nonneg hM0_pos.le (mul_nonneg hCt_nn (sq_nonneg a))
      let C_next : ℝ := max (L_tot * Ck) (K_trap * (L_tot * Ck) + Cq₁)
      have hC_next_nn : 0 ≤ C_next :=
        le_trans (mul_nonneg hL_tot_nn hCk_nn) (le_max_left _ _)
      refine ⟨C_next, hC_next_nn, N₁, hN₁_ge, fun {N} hN_ge ↦ ?_⟩
      have hN : 0 < N := Nat.succ_le_iff.mp (le_trans hN₁_ge hN_ge)
      have hN₀ : N₀ ≤ N := le_trans hN₀_le hN_ge
      have hpsi_next :
          gridMaxNorm N
              (fun i ↦ discPsi B a b f φ N (k + 1) i -
                contPsi B a b f φ (defaultPsi0 f) (k + 1) (gridNode a N i)) ≤
            (L_tot * Ck) * (a / N) ^ 2 := by
        refine gridMaxNorm_le_iff.mpr fun i hi ↦ ?_
        have hti : gridNode a N i ∈ Icc 0 a := gridNode_mem_Icc ha.le hN hi
        have hcont_bounds := defaultContIterates_abs_le_stripRadius (B := B) ha hM
          hφ_cd.continuousOn hφ_mem hf_cont hf_bound k hti
        have hu_err :
            |discU B a b f φ N k i -
                contU B a b f φ (defaultPsi0 f) k (gridNode a N i)| ≤
              Ck * (a / N) ^ 2 :=
          (abs_le_gridMaxNorm hi _).trans (hih hN₀).2.1
        have hv_err :
            |discV B a b f φ N k i -
                contV B a b f φ (defaultPsi0 f) k (gridNode a N i)| ≤
              Ck * (a / N) ^ 2 :=
          (abs_le_gridMaxNorm hi _).trans (hih hN₀).2.2
        have hp_disc :
            (gridNode a N i, discU B a b f φ N k i, discV B a b f φ N k i) ∈
              domainDM B a b (M + 1) :=
          discIterate_mem_domainDM_add ha hN hi hcont_bounds.1 hcont_bounds.2
            (hu_err.trans (by simpa using hsmall hN_ge))
            (hv_err.trans (by simpa using hsmall hN_ge))
        have hp_cont :
            (gridNode a N i, contU B a b f φ (defaultPsi0 f) k (gridNode a N i),
              contV B a b f φ (defaultPsi0 f) k (gridNode a N i)) ∈
              domainDM B a b (M + 1) := by
          rw [mem_domainDM_iff]
          exact ⟨hti, hcont_bounds.1.trans hR_le, hcont_bounds.2.trans hR_le⟩
        have hcont_eq :
            contPsi B a b f φ (defaultPsi0 f) (k + 1) (gridNode a N i) =
              f (gridNode a N i)
                (contU B a b f φ (defaultPsi0 f) k (gridNode a N i))
                (contV B a b f φ (defaultPsi0 f) k (gridNode a N i)) := by
          rw [contPsi_succ, fdeOp_def, contU_def, contV_eq_bvpSolution]
        rw [discPsi_succ_eq, hcont_eq]
        calc
          |f (gridNode a N i) (discU B a b f φ N k i) (discV B a b f φ N k i) -
              f (gridNode a N i)
                (contU B a b f φ (defaultPsi0 f) k (gridNode a N i))
                (contV B a b f φ (defaultPsi0 f) k (gridNode a N i))|
              ≤ L' * |discU B a b f φ N k i -
                  contU B a b f φ (defaultPsi0 f) k (gridNode a N i)| +
                L' * |discV B a b f φ N k i -
                  contV B a b f φ (defaultPsi0 f) k (gridNode a N i)| :=
            hf_lip_ext _ hp_cont _ hp_disc rfl
          _ ≤ L' * (Ck * (a / N) ^ 2) + L' * (Ck * (a / N) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hu_err hL'_nn)
              (mul_le_mul_of_nonneg_left hv_err hL'_nn)
          _ = (L_tot * Ck) * (a / N) ^ 2 := by
            dsimp [L_tot]
            ring
      have hstep_sq_le : (a / (N : ℝ)) ^ 2 ≤ a ^ 2 := by
        have h1N_real : (1 : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (le_trans hN₁_ge hN_ge)
        have hdiv_le : a / (N : ℝ) ≤ a := div_le_self ha.le h1N_real
        have hdiv_nn : 0 ≤ a / (N : ℝ) := div_nonneg ha.le (Nat.cast_nonneg N)
        nlinarith
      have htrap_factor_le : greenL1Bound B a + Ct * (a / (N : ℝ)) ^ 2 ≤ K_trap := by
        dsimp [K_trap]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep_sq_le hCt_nn)
      have hsq_nn : 0 ≤ (a / (N : ℝ)) ^ 2 := sq_nonneg _
      refine ⟨?_, ?_, ?_⟩
      · exact hpsi_next.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_nn)
      · refine gridMaxNorm_le_iff.mpr fun i hi ↦ ?_
        have h1 := abs_discU_sub_contU_le ha b f φ (defaultPsi0 f) hN (k + 1) i
          (hquad₁ hN i hi).1 (htrap hN i hi).1
        calc
          |discU B a b f φ N (k + 1) i -
              contU B a b f φ (defaultPsi0 f) (k + 1) (gridNode a N i)|
              ≤ (greenL1Bound B a + Ct * (a / (N : ℝ)) ^ 2) *
                  gridMaxNorm N
                    (fun j ↦ discPsi B a b f φ N (k + 1) j -
                      contPsi B a b f φ (defaultPsi0 f) (k + 1) (gridNode a N j)) +
                  Cq₁ * (a / (N : ℝ)) ^ 2 := h1
          _ ≤ K_trap * ((L_tot * Ck) * (a / (N : ℝ)) ^ 2) + Cq₁ * (a / (N : ℝ)) ^ 2 :=
            add_le_add
              (mul_le_mul htrap_factor_le hpsi_next (gridMaxNorm_nonneg N _) hK_trap_nn)
              le_rfl
          _ = (K_trap * (L_tot * Ck) + Cq₁) * (a / (N : ℝ)) ^ 2 := by ring
          _ ≤ C_next * (a / (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hsq_nn
      · refine gridMaxNorm_le_iff.mpr fun i hi ↦ ?_
        have h1 := abs_discV_sub_contV_le ha b f φ (defaultPsi0 f) hN (k + 1) i
          (hquad₁ hN i hi).2 (htrap hN i hi).2
        calc
          |discV B a b f φ N (k + 1) i -
              contV B a b f φ (defaultPsi0 f) (k + 1) (gridNode a N i)|
              ≤ (greenL1Bound B a + Ct * (a / (N : ℝ)) ^ 2) *
                  gridMaxNorm N
                    (fun j ↦ discPsi B a b f φ N (k + 1) j -
                      contPsi B a b f φ (defaultPsi0 f) (k + 1) (gridNode a N j)) +
                  Cq₁ * (a / (N : ℝ)) ^ 2 := h1
          _ ≤ K_trap * ((L_tot * Ck) * (a / (N : ℝ)) ^ 2) + Cq₁ * (a / (N : ℝ)) ^ 2 :=
            add_le_add
              (mul_le_mul htrap_factor_le hpsi_next (gridMaxNorm_nonneg N _) hK_trap_nn)
              le_rfl
          _ = (K_trap * (L_tot * Ck) + Cq₁) * (a / (N : ℝ)) ^ 2 := by ring
          _ ≤ C_next * (a / (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hsq_nn

/-! ### 3. Theorem 3 (``): Total Error Estimate for the Discrete Iterative Method -/

/-- **Theorem 3 (``)**: total grid max-norm error estimate between the `k`-th discrete
iterate `discU B a b f φ N k` and the exact solution `u` of `\eqref{eq:2}`–`\eqref{eq:3}`,
combining the geometric continuous convergence rate `M₀ (q^k / (1 - q)) d` of Theorem 2
(``) with the `O((a / N)²)` discretization error of Proposition 4 (``). -/
theorem thm3_total_error {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ u : ℝ → ℝ}
    {M L₁ L₂ : ℝ} (hM : 0 ≤ M)
    (hφ_cd : ContDiffOn ℝ 2 φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b (M + 1)))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_lip : ∀ p₁ ∈ domainDM B a b M, ∀ p₂ ∈ domainDM B a b M,
      p₁.1 = p₂.1 → |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤
        L₁ * |p₂.2.1 - p₁.2.1| + L₂ * |p₂.2.2 - p₁.2.2|)
    (hq : (L₁ + L₂) * greenL1Bound B a < 1)
    (hu_sol : IsBVPSolution B a b f φ u)
    (hu_bound : ∀ t ∈ Icc 0 a, |u t| ≤ stripRadius B a b M) :
    let q : ℝ := (L₁ + L₂) * greenL1Bound B a
    let d : ℝ := supNormOn (fun s ↦ contPsi B a b f φ (defaultPsi0 f) 1 s - defaultPsi0 f s) a
    ∀ k : ℕ, ∃ C_k ≥ 0, ∃ N_0 ≥ 1, ∀ {N : ℕ}, N_0 ≤ N →
      gridMaxNorm N (fun i ↦ discU B a b f φ N k i - u (gridNode a N i)) ≤
        greenL1Bound B a * ((q ^ k / (1 - q)) * d) + C_k * (a / N) ^ 2 := by
  intro q d k
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M) :=
    hf_cd.continuousOn.mono (domainDM_subset_add ha.le b zero_le_one)
  obtain ⟨Ck, hCk_nn, N₀, hN₀_ge, hprop4⟩ :=
    prop4_discrete_error ha hB hM hφ_cd hφ_mem hf_cd hf_bound k
  refine ⟨Ck, hCk_nn, N₀, hN₀_ge, fun {N} hN_ge ↦ ?_⟩
  have hN : 0 < N := Nat.succ_le_iff.mp (le_trans hN₀_ge hN_ge)
  refine gridMaxNorm_le_iff.mpr fun i hi ↦ ?_
  have hti : gridNode a N i ∈ Icc 0 a := gridNode_mem_Icc ha.le hN hi
  have hdisc :
      |discU B a b f φ N k i - contU B a b f φ (defaultPsi0 f) k (gridNode a N i)| ≤
        Ck * (a / N) ^ 2 :=
    (abs_le_gridMaxNorm hi _).trans (hprop4 hN_ge).2.1
  have hcont :
      |contU B a b f φ (defaultPsi0 f) k (gridNode a N i) - u (gridNode a N i)| ≤
        greenL1Bound B a * ((q ^ k / (1 - q)) * d) :=
    (thm2_defaultPsi0_convergence ha hB hM hφ_cd.continuousOn hφ_mem
      hf_cont hf_bound hL₁ hL₂ hf_lip hq hu_sol hu_bound k hti).2
  have htri :
      |discU B a b f φ N k i - u (gridNode a N i)| ≤
        |discU B a b f φ N k i - contU B a b f φ (defaultPsi0 f) k (gridNode a N i)| +
          |contU B a b f φ (defaultPsi0 f) k (gridNode a N i) - u (gridNode a N i)| := by
    simpa using abs_add_le
      (discU B a b f φ N k i - contU B a b f φ (defaultPsi0 f) k (gridNode a N i))
      (contU B a b f φ (defaultPsi0 f) k (gridNode a N i) - u (gridNode a N i))
  linarith

/-! ### 4. Counterexample: Discrete Iterates Can Exit `\mathcal{D}_M` -/

private def ivpZeroBC : Fin 3 → BoundaryFunctional := fun i : Fin 3 ↦
  match i with
  | 0 => BoundaryFunctional.atZero 1 0 0
  | 1 => BoundaryFunctional.atZero 0 1 0
  | 2 => BoundaryFunctional.atZero 0 0 1

private lemma isNonresonant_ivpZeroBC : IsNonresonant ivpZeroBC 1 := by
  rw [isNonresonant_iff, Matrix.det_fin_three]
  simp only [collocationMatrix_apply_zero, collocationMatrix_apply_one,
    collocationMatrix_apply_two, ivpZeroBC, BoundaryFunctional.atZero_α₀,
    BoundaryFunctional.atZero_β₀, BoundaryFunctional.atZero_γ₀,
    BoundaryFunctional.atZero_α₁, BoundaryFunctional.atZero_β₁,
    BoundaryFunctional.atZero_γ₁]
  norm_num

private lemma greenKernel_ivpZeroBC (t s : ℝ) :
    greenKernel ivpZeroBC 1 t s = if s ≤ t then (t - s) ^ 2 / 2 else 0 := by
  rw [greenKernel_def, Fin.sum_univ_three]
  have hr : ∀ k : Fin 3, rightResidual (ivpZeroBC k) 1 s = 0 := fun k ↦ by
    fin_cases k <;> simp [rightResidual_def, ivpZeroBC]
  simp [hr]

private lemma greenKernel_ivpZeroBC_nonneg (t s : ℝ) : 0 ≤ greenKernel ivpZeroBC 1 t s := by
  rw [greenKernel_ivpZeroBC]
  split_ifs <;> positivity

private lemma greenOp_ivpZeroBC_const_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    greenOp ivpZeroBC 1 (fun _ ↦ 1) t = t ^ 3 / 6 := by
  rw [greenOp_def]
  have hcont_gk : Continuous (fun s ↦ greenKernel ivpZeroBC 1 t s * 1) :=
    ((continuous_greenKernel ivpZeroBC 1).comp
      (continuous_const.prodMk continuous_id)).mul continuous_const
  have hsplit : (∫ s in (0 : ℝ)..1, greenKernel ivpZeroBC 1 t s * 1) =
      (∫ s in (0 : ℝ)..t, (t - s) ^ 2 / 2) + ∫ s in t..1, (0 : ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_gk.intervalIntegrable 0 t) (hcont_gk.intervalIntegrable t 1)]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [greenKernel_ivpZeroBC]
      simp [hs.2]
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.2] at hs
      rcases hs.1.eq_or_lt with rfl | hts
      · simp [greenKernel_ivpZeroBC]
      · rw [greenKernel_ivpZeroBC]
        simp [not_le.mpr hts]
  rw [hsplit, intervalIntegral.integral_zero, add_zero]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ -(t - x) ^ 3 / 6) ((t - s) ^ 2 / 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
    have h2 : HasDerivAt (fun x : ℝ ↦ -((t - x) ^ 3) / 6)
        (-((3 : ℝ) * (t - s) ^ 2 * (-1)) / 6) s := ((h1.pow 3).neg).div_const 6
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (t - x) ^ 2 / 2) MeasureTheory.volume 0 t :=
    (((continuous_const.sub continuous_id).pow 2).div_const 2).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma greenL1Bound_ivpZeroBC : greenL1Bound ivpZeroBC 1 = 1 / 6 := by
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, greenL1Norm ivpZeroBC 1 t = t ^ 3 / 6 := fun t ht ↦ by
    rw [greenL1Norm_def]
    have hcongr : (∫ s in (0 : ℝ)..1, |greenKernel ivpZeroBC 1 t s|) =
        greenOp ivpZeroBC 1 (fun _ ↦ 1) t := by
      rw [greenOp_def]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [abs_of_nonneg (greenKernel_ivpZeroBC_nonneg t s), mul_one]
    rw [hcongr, greenOp_ivpZeroBC_const_one ht]
  have h1 : greenL1Norm ivpZeroBC 1 1 = 1 / 6 := by
    rw [hnorm 1 (right_mem_Icc.mpr zero_le_one)]
    norm_num
  refine le_antisymm ?_ ?_
  · rw [greenL1Bound_def]
    refine csSup_le ⟨1 / 6, 1, right_mem_Icc.mpr zero_le_one, h1⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [hnorm t ht]
    have ht3 : t ^ 3 ≤ 1 := by nlinarith [ht.1, ht.2, sq_nonneg t]
    linarith
  · rw [← h1]
    exact greenL1Norm_le_greenL1Bound ivpZeroBC (right_mem_Icc.mpr zero_le_one)

private lemma sum_nat_add_one_sq (N : ℕ) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2) =
      (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma compositeTrapezoidal_sq_half {N : ℕ} (hN : 0 < N) :
    compositeTrapezoidal (fun s : ℝ ↦ (1 - s) ^ 2 / 2) 0 1 N =
      1 / 6 + 1 / (12 * (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [compositeTrapezoidal_def]
  have hstep : trapezoidalStep 0 1 N = 1 / (N : ℝ) := by
    rw [trapezoidalStep_def, sub_zero]
  have hnode : ∀ j : ℕ, trapezoidalNode 0 1 N j = (j : ℝ) / (N : ℝ) := fun j ↦ by
    rw [trapezoidalNode_def, hstep, zero_add]
    ring
  have hsum_term :
      (∑ j ∈ Finset.range N,
        trapezoidalRule (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (trapezoidalNode 0 1 N j)
          (trapezoidalNode 0 1 N (j + 1))) =
        (∑ j ∈ Finset.range N,
          (1 / (4 * (N : ℝ) ^ 3)) * (((N : ℝ) - j) ^ 2 + ((N : ℝ) - j - 1) ^ 2)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trapezoidalRule_def, hnode j, hnode (j + 1)]
    have hdiff : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      push_cast
      ring
    rw [hdiff]
    push_cast
    field_simp [hN_pos.ne']
    ring
  rw [hsum_term, ← Finset.mul_sum]
  have hrev :
      (∑ j ∈ Finset.range N, ((N : ℝ) - j) ^ 2) =
        ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun j ↦ ((j : ℝ) + 1) ^ 2) N]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    have hnat : (N - 1 - j : ℕ) + 1 = N - j := by omega
    have hr : ((N - 1 - j : ℕ) : ℝ) + 1 = (N : ℝ) - j := by
      have hcast : ((N - 1 - j + 1 : ℕ) : ℝ) = ((N - j : ℕ) : ℝ) := by rw [hnat]
      rw [Nat.cast_add, Nat.cast_one] at hcast
      rw [hcast, Nat.cast_sub hjN.le]
    rw [hr]
  have hrev2 :
      (∑ j ∈ Finset.range N, ((N : ℝ) - j - 1) ^ 2) =
        ∑ j ∈ Finset.range N, (j : ℝ) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun j ↦ (j : ℝ) ^ 2) N]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    have h1N : 1 ≤ N := hN
    have hr : ((N - 1 - j : ℕ) : ℝ) = (N : ℝ) - j - 1 := by
      rw [Nat.cast_sub (by omega : j ≤ N - 1), Nat.cast_sub h1N, Nat.cast_one]
      ring
    rw [hr]
  have hshift :
      (∑ j ∈ Finset.range N, (j : ℝ) ^ 2) =
        (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2) - (N : ℝ) ^ 2 := by
    have h1 := Finset.sum_range_succ (fun j ↦ (j : ℝ) ^ 2) N
    have h2 := Finset.sum_range_succ' (fun j ↦ (j : ℝ) ^ 2) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at h1 h2
    linarith
  have htele :
      (∑ j ∈ Finset.range N, (((N : ℝ) - j) ^ 2 + ((N : ℝ) - j - 1) ^ 2)) =
        2 * (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2) - (N : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib, hrev, hrev2, hshift]
    ring
  rw [htele, sum_nat_add_one_sq]
  field_simp [hN_pos.ne']
  ring

/-- **Discrete strip-escape counterexample**: under all hypotheses of Theorem 1 on `\mathcal{D}_1`
(with `a = 1`, `b = 0`, `f ≡ 1`, `L₁ = L₂ = 0`, `M = 1`), the exact solution `u(t) = t³ / 6`
lies inside `\mathcal{D}_1`, yet for **every** grid size `N ≥ 1` the discrete iterate
`(t_N, U_0(t_N), V_0(t_N))` exits `\mathcal{D}_1` because
`U_0(1) = 1 / 6 + 1 / (12 N²) > 1 / 6 = stripRadius ivpZeroBC 1 0 1`. -/
theorem discrete_iterate_exits_domainDM :
    let B : Fin 3 → BoundaryFunctional := fun i : Fin 3 ↦ match i with
      | 0 => BoundaryFunctional.atZero 1 0 0
      | 1 => BoundaryFunctional.atZero 0 1 0
      | 2 => BoundaryFunctional.atZero 0 0 1
    let a : ℝ := 1
    let b : Fin 3 → ℝ := 0
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let φ : ℝ → ℝ := fun t ↦ t
    let M : ℝ := 1
    IsNonresonant B a ∧
      ContinuousOn φ (Icc 0 a) ∧
      (∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M) ∧
      (∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M) ∧
      (∀ p₁ ∈ domainDM B a b M, ∀ p₂ ∈ domainDM B a b M,
        p₁.1 = p₂.1 → |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤ 0) ∧
      ((0 + 0) * greenL1Bound B a < 1) ∧
      (∀ N : ℕ, 0 < N →
        discU B a b f φ N 0 N = stripRadius B a b M + 1 / (12 * (N : ℝ) ^ 2) ∧
        (gridNode a N N, discU B a b f φ N 0 N, discV B a b f φ N 0 N) ∉
          domainDM B a b M) := by
  refine ⟨isNonresonant_ivpZeroBC, continuousOn_id, fun _ ht ↦ ht, continuousOn_const,
    fun _ _ ↦ by norm_num, fun _ _ _ _ _ ↦ by norm_num, by norm_num, fun N hN ↦ ?_⟩
  change discU ivpZeroBC 1 0 (fun _ _ _ ↦ 1) (fun t ↦ t) N 0 N =
        stripRadius ivpZeroBC 1 0 1 + 1 / (12 * (N : ℝ) ^ 2) ∧
      (gridNode 1 N N, discU ivpZeroBC 1 0 (fun _ _ _ ↦ 1) (fun t ↦ t) N 0 N,
          discV ivpZeroBC 1 0 (fun _ _ _ ↦ 1) (fun t ↦ t) N 0 N) ∉
        domainDM ivpZeroBC 1 0 1
  have hbp0 : ∀ t : ℝ, boundaryPoly ivpZeroBC 1 0 t = 0 := fun t ↦ by
    simp [boundaryPoly_def]
  have hR : stripRadius ivpZeroBC 1 0 1 = 1 / 6 := by
    rw [stripRadius_def, greenL1Bound_ivpZeroBC]
    have hsup0 : supNormOn (boundaryPoly ivpZeroBC 1 0) 1 = 0 := by
      have heq : boundaryPoly ivpZeroBC 1 0 = fun _ ↦ 0 := funext hbp0
      rw [heq, supNormOn_const zero_le_one, abs_zero]
    rw [hsup0, zero_add, mul_one]
  have htN : gridNode 1 N N = 1 := gridNode_self 1 hN
  have hU :
      discU ivpZeroBC 1 0 (fun _ _ _ ↦ 1) (fun t ↦ t) N 0 N =
        1 / 6 + 1 / (12 * (N : ℝ) ^ 2) := by
    rw [discU_def, hbp0, zero_add, htN,
      discGreenOp_eq_compositeTrapezoidal ivpZeroBC 1 hN 1 (ψ := fun _ ↦ 1)
        fun _ _ ↦ by simp [discPsi_zero]]
    have htrap_eq :
        compositeTrapezoidal (fun s ↦ greenKernel ivpZeroBC 1 1 s * 1) 0 1 N =
          compositeTrapezoidal (fun s ↦ (1 - s) ^ 2 / 2) 0 1 N := by
      rw [← trapSum_eq_compositeTrapezoidal _ 1 hN, ← trapSum_eq_compositeTrapezoidal _ 1 hN,
        trapSum_def, trapSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hj_mem : gridNode 1 N j ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc zero_le_one hN hjN
      rw [greenKernel_ivpZeroBC]
      simp [hj_mem.2]
    rw [htrap_eq, compositeTrapezoidal_sq_half hN]
  refine ⟨by rw [hU, hR], ?_⟩
  rw [mem_domainDM_iff]
  intro ⟨_, hu_le, _⟩
  rw [hU, hR] at hu_le
  have hpos : (0 : ℝ) < 1 / (12 * (N : ℝ) ^ 2) := by positivity
  linarith [le_abs_self (1 / 6 + 1 / (12 * (N : ℝ) ^ 2))]

end Papers.arxiv_2101_09519
