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

public import Papers.arxiv_2101_09519.Defs

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Operator Equivalence, Existence and Uniqueness, and Continuous Iterative Convergence

Formalization under standard Lean axioms of Section 2 (``: Proposition 1 and
Theorem 1) and the continuous iterative method convergence Theorem 2 (``) from
`Preprint_Paper2.tex` (`arXiv:2101.09519v1`).

## Main declarations

* **Operator reduction (Proposition 1, ``)**:
  - `Papers.arxiv_2101_09519.prop1_forward`: fixed points of `fdeOp` yield `C³([0, a])`
    solutions of the third-order functional differential equation BVP via `bvpSolution`.
  - `Papers.arxiv_2101_09519.prop1_backward`: every `C³([0, a])` solution `u` induces a fixed
    point `ψ(t) = f(t, u(t), u(φ(t)))` of `fdeOp` with `u = bvpSolution ... ψ` on `[0, a]`.
  - `Papers.arxiv_2101_09519.prop1_iff`: equivalence between `IsBVPSolution` for
    `bvpSolution B a b ψ` and the fixed-point equation `fdeOp B a b f φ ψ = ψ` on `[0, a]`.
* **Invariant ball and contraction estimates**:
  - `Papers.arxiv_2101_09519.fdeOp_maps_ball`: `fdeOp` maps the closed ball `B[0, M]` in
    `C([0, a])` into itself.
  - `Papers.arxiv_2101_09519.fdeOp_contraction`: Lipschitz contraction bound
    `‖A ψ₂ - A ψ₁‖ ≤ (L₁ + L₂) M₀ ‖ψ₂ - ψ₁‖` on `B[0, M]`.
  - `Papers.arxiv_2101_09519.contPsi_continuousOn`, `Papers.arxiv_2101_09519.abs_contPsi_le`,
    `Papers.arxiv_2101_09519.defaultPsi0_continuousOn`,
    `Papers.arxiv_2101_09519.abs_defaultPsi0_le`: invariance of `B[0, M]` along the continuous
    iterative sequence `contPsi` and its default initialization `defaultPsi0`.
* **Existence, uniqueness, and continuous convergence (Theorems 1 and 2)**:
  - `Papers.arxiv_2101_09519.thm1_existence_uniqueness`: Banach fixed-point existence and
    uniqueness of a `C³([0, a])` solution in the strip `|u(t)| ≤ ‖g‖ + M₀ M` (``).
  - `Papers.arxiv_2101_09519.thm2_continuous_convergence`,
    `Papers.arxiv_2101_09519.thm2_defaultPsi0_convergence`: geometric error bounds
    `‖ψ_k - ψ*‖ ≤ (q^k / (1 - q)) d` and `‖u_k - u‖ ≤ M₀ (q^k / (1 - q)) d` (``).

## Source correspondence

`Preprint_Paper2.tex` (`arXiv:2101.09519v1`):
* Proposition 1 (``, `\eqref{eq:5}`–`\eqref{eq:7}`):
  `Papers.arxiv_2101_09519.prop1_forward`, `Papers.arxiv_2101_09519.prop1_backward`,
  `Papers.arxiv_2101_09519.prop1_iff`.
* Theorem 1 (``, `\eqref{eq:12}`–`\eqref{eq:14}`):
  `Papers.arxiv_2101_09519.fdeOp_maps_ball`, `Papers.arxiv_2101_09519.fdeOp_contraction`,
  `Papers.arxiv_2101_09519.thm1_existence_uniqueness`.
* Theorem 2 (``, `\eqref{iter1c}`–`\eqref{eqpkd}`):
  `Papers.arxiv_2101_09519.contPsi_continuousOn`, `Papers.arxiv_2101_09519.abs_contPsi_le`,
  `Papers.arxiv_2101_09519.defaultPsi0_continuousOn`,
  `Papers.arxiv_2101_09519.abs_defaultPsi0_le`,
  `Papers.arxiv_2101_09519.thm2_continuous_convergence`,
  `Papers.arxiv_2101_09519.thm2_defaultPsi0_convergence`.

## Formalization Notes

* Section 1–2 (``, ``): the preprint states boundary well-posedness solely
  as rank 3 of the `3 × 6` coefficient matrix (`coeffMatrix`) and writes endpoint `1` alongside `a`
  in `\eqref{eq:6}` and `\eqref{eq:10}`. Here `ODE.ThirdOrderBVP.IsNonresonant B a` is used on
  `[0, a]`.
-/

@[expose] public section

namespace Papers.arxiv_2101_09519

open Set Filter NNReal ENNReal ODE.ThirdOrderBVP

/-! ### 1. Operator Reduction (Proposition 1, ``) -/

/-- Forward direction of Proposition 1 (``): if `ψ ∈ C⁰([0, a])` is a fixed point of
`fdeOp B a b f φ` on `[0, a]`, then `bvpSolution B a b ψ` is a `C³([0, a])` solution of the
third-order functional differential equation BVP `\eqref{eq:2}`–`\eqref{eq:3}`. -/
theorem prop1_forward {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 a)) (hfix : ∀ t ∈ Icc 0 a, fdeOp B a b f φ ψ t = ψ t) :
    IsBVPSolution B a b f φ (bvpSolution B a b ψ) := by
  have hbvp := (bvp_iff_eqOn_boundaryPoly_add_greenOp ha hB hψ (b := b)
    (u := bvpSolution B a b ψ)).mpr fun t _ ↦ bvpSolution_def B a b ψ t
  refine (isBVPSolution_iff B a b f φ (bvpSolution B a b ψ)).mpr ⟨hbvp.1, fun t ht ↦ ?_, hbvp.2.2⟩
  rw [hbvp.2.1 t ht, ← hfix t ht, fdeOp_def]

/-- Backward direction of Proposition 1 (``): if `u` is a `C³([0, a])` solution of
`\eqref{eq:2}`–`\eqref{eq:3}`, then `ψ(t) := f(t, u(t), u(φ(t)))` is a fixed point of
`fdeOp B a b f φ` on `[0, a]` and `u` agrees with `bvpSolution B a b ψ` on `[0, a]`. -/
theorem prop1_backward {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ u : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hu : IsBVPSolution B a b f φ u) :
    let ψ : ℝ → ℝ := fun t ↦ f t (u t) (u (φ t))
    (∀ t ∈ Icc 0 a, fdeOp B a b f φ ψ t = ψ t) ∧
      EqOn u (bvpSolution B a b ψ) (Icc 0 a) := by
  intro ψ
  rcases (isBVPSolution_iff B a b f φ u).mp hu with ⟨hu_cd, hu_ode, hu_bc⟩
  have hψ : ContinuousOn ψ (Icc 0 a) :=
    (hu_cd.continuousOn_iteratedDerivWithin (m := 3) le_rfl (uniqueDiffOn_Icc ha)).congr
      fun t ht ↦ (hu_ode t ht).symm
  have heq : EqOn u (bvpSolution B a b ψ) (Icc 0 a) :=
    (bvp_iff_eqOn_boundaryPoly_add_greenOp ha hB hψ (b := b) (u := u)).mp ⟨hu_cd, hu_ode, hu_bc⟩
  refine ⟨fun t ht ↦ ?_, heq⟩
  rw [fdeOp_def, ← heq ht, ← heq (hφ t ht)]

/-- Equivalence form of Proposition 1 (``): for `ψ ∈ C⁰([0, a])`,
`bvpSolution B a b ψ` solves the BVP `\eqref{eq:2}`–`\eqref{eq:3}` if and only if `ψ` is a fixed
point of `fdeOp B a b f φ` on `[0, a]`. -/
theorem prop1_iff {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 a)) :
    IsBVPSolution B a b f φ (bvpSolution B a b ψ) ↔
      ∀ t ∈ Icc 0 a, fdeOp B a b f φ ψ t = ψ t := by
  refine ⟨fun hu t ht ↦ ?_, prop1_forward ha hB hψ⟩
  have hode := ((isBVPSolution_iff B a b f φ (bvpSolution B a b ψ)).mp hu).2.1 t ht
  have hgreen := ((bvp_iff_eqOn_boundaryPoly_add_greenOp ha hB hψ (b := b)
    (u := bvpSolution B a b ψ)).mpr fun s _ ↦ bvpSolution_def B a b ψ s).2.1 t ht
  rw [fdeOp_def, ← hode, hgreen]

/-! ### 2. Invariant Ball, Contraction, and Continuous Iterate Bounds -/

private lemma triple_mem_domainDM {B : Fin 3 → BoundaryFunctional} {a : ℝ}
    {b : Fin 3 → ℝ} {φ ψ : ℝ → ℝ} {M : ℝ}
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hψ_cont : ContinuousOn ψ (Icc 0 a))
    (hψ_bound : ∀ t ∈ Icc 0 a, |ψ t| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 a) :
    (t, bvpSolution B a b ψ t, bvpSolution B a b ψ (φ t)) ∈ domainDM B a b M := by
  rw [mem_domainDM_iff]
  exact ⟨ht, abs_bvpSolution_le_stripRadius b hψ_cont hψ_bound ht,
    abs_bvpSolution_le_stripRadius b hψ_cont hψ_bound (hφ_mem t ht)⟩

/-- Self-mapping of the closed ball `B[0, M]` in `C([0, a])` under `fdeOp B a b f φ`. -/
theorem fdeOp_maps_ball {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {M : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Icc 0 a))
    (hψ_bound : ∀ t ∈ Icc 0 a, |ψ t| ≤ M) :
    ContinuousOn (fdeOp B a b f φ ψ) (Icc 0 a) ∧
      ∀ t ∈ Icc 0 a, |fdeOp B a b f φ ψ t| ≤ M := by
  have hu_cont : ContinuousOn (bvpSolution B a b ψ) (Icc 0 a) :=
    continuousOn_bvpSolution ha b hψ_cont
  have huφ_cont : ContinuousOn (fun t ↦ bvpSolution B a b ψ (φ t)) (Icc 0 a) :=
    hu_cont.comp hφ_cont hφ_mem
  have hmap : MapsTo (fun t ↦ (t, bvpSolution B a b ψ t, bvpSolution B a b ψ (φ t)))
      (Icc 0 a) (domainDM B a b M) := fun t ht ↦
    triple_mem_domainDM hφ_mem hψ_cont hψ_bound ht
  have hfun : fdeOp B a b f φ ψ =
      (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∘
        fun t ↦ (t, bvpSolution B a b ψ t, bvpSolution B a b ψ (φ t)) :=
    funext fun t ↦ fdeOp_def B a b f φ ψ t
  refine ⟨?_, fun t ht ↦ hf_bound _ (hmap ht)⟩
  rw [hfun]
  exact hf_cont.comp (continuousOn_id.prodMk (hu_cont.prodMk huφ_cont)) hmap

/-- Contraction bound for `fdeOp B a b f φ` on `B[0, M]`:
`‖A ψ₂ - A ψ₁‖ ≤ (L₁ + L₂) M₀ ‖ψ₂ - ψ₁‖`. -/
theorem fdeOp_contraction {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {M L₁ L₂ : ℝ}
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_lip : ∀ p₁ ∈ domainDM B a b M, ∀ p₂ ∈ domainDM B a b M,
      p₁.1 = p₂.1 → |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤
        L₁ * |p₂.2.1 - p₁.2.1| + L₂ * |p₂.2.2 - p₁.2.2|)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁_cont : ContinuousOn ψ₁ (Icc 0 a))
    (hψ₁_bound : ∀ t ∈ Icc 0 a, |ψ₁ t| ≤ M)
    (hψ₂_cont : ContinuousOn ψ₂ (Icc 0 a))
    (hψ₂_bound : ∀ t ∈ Icc 0 a, |ψ₂ t| ≤ M) :
    supNormOn (fun t ↦ fdeOp B a b f φ ψ₂ t - fdeOp B a b f φ ψ₁ t) a ≤
      (L₁ + L₂) * greenL1Bound B a * supNormOn (fun t ↦ ψ₂ t - ψ₁ t) a := by
  refine supNormOn_le ha.le fun t ht ↦ ?_
  have hdiff_cont : ContinuousOn (ψ₂ - ψ₁) (Icc 0 a) := hψ₂_cont.sub hψ₁_cont
  have hu_diff : ∀ s ∈ Icc 0 a,
      |bvpSolution B a b ψ₂ s - bvpSolution B a b ψ₁ s| ≤
        greenL1Bound B a * supNormOn (fun r ↦ ψ₂ r - ψ₁ r) a := by
    intro s hs
    have hsub : bvpSolution B a b ψ₂ s - bvpSolution B a b ψ₁ s = greenOp B a (ψ₂ - ψ₁) s := by
      rw [bvpSolution_def, bvpSolution_def, add_sub_add_left_eq_sub,
        greenOp_sub ha.le hψ₂_cont hψ₁_cont s]
    rw [hsub]
    exact abs_greenOp_le hdiff_cont (fun r hr ↦ abs_le_supNormOn hdiff_cont hr) hs
  have hp₁ := triple_mem_domainDM (B := B) (b := b) hφ_mem hψ₁_cont hψ₁_bound ht
  have hp₂ := triple_mem_domainDM (B := B) (b := b) hφ_mem hψ₂_cont hψ₂_bound ht
  calc
    |fdeOp B a b f φ ψ₂ t - fdeOp B a b f φ ψ₁ t|
        ≤ L₁ * |bvpSolution B a b ψ₂ t - bvpSolution B a b ψ₁ t| +
            L₂ * |bvpSolution B a b ψ₂ (φ t) - bvpSolution B a b ψ₁ (φ t)| :=
          hf_lip _ hp₁ _ hp₂ rfl
    _ ≤ L₁ * (greenL1Bound B a * supNormOn (fun r ↦ ψ₂ r - ψ₁ r) a) +
          L₂ * (greenL1Bound B a * supNormOn (fun r ↦ ψ₂ r - ψ₁ r) a) :=
        add_le_add (mul_le_mul_of_nonneg_left (hu_diff t ht) hL₁)
          (mul_le_mul_of_nonneg_left (hu_diff (φ t) (hφ_mem t ht)) hL₂)
    _ = (L₁ + L₂) * greenL1Bound B a * supNormOn (fun r ↦ ψ₂ r - ψ₁ r) a := by ring

private lemma contPsi_mem_ball {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ ψ₀ : ℝ → ℝ} {M : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 a))
    (hψ₀_bound : ∀ t ∈ Icc 0 a, |ψ₀ t| ≤ M) (k : ℕ) :
    ContinuousOn (contPsi B a b f φ ψ₀ k) (Icc 0 a) ∧
      ∀ t ∈ Icc 0 a, |contPsi B a b f φ ψ₀ k t| ≤ M := by
  induction k with
  | zero => exact ⟨hψ₀_cont, hψ₀_bound⟩
  | succ k ih =>
      exact fdeOp_maps_ball ha hφ_cont hφ_mem hf_cont hf_bound ih.1 ih.2

/-- Continuity of the `k`-th continuous forcing iterate `contPsi B a b f φ ψ₀ k` on `[0, a]`. -/
theorem contPsi_continuousOn {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ ψ₀ : ℝ → ℝ} {M : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 a))
    (hψ₀_bound : ∀ t ∈ Icc 0 a, |ψ₀ t| ≤ M) (k : ℕ) :
    ContinuousOn (contPsi B a b f φ ψ₀ k) (Icc 0 a) :=
  (contPsi_mem_ball ha hφ_cont hφ_mem hf_cont hf_bound hψ₀_cont hψ₀_bound k).1

/-- Uniform `C⁰` bound `|contPsi B a b f φ ψ₀ k t| ≤ M` for `t ∈ [0, a]`. -/
theorem abs_contPsi_le {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ ψ₀ : ℝ → ℝ} {M : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 a))
    (hψ₀_bound : ∀ t ∈ Icc 0 a, |ψ₀ t| ≤ M) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 a) :
    |contPsi B a b f φ ψ₀ k t| ≤ M :=
  (contPsi_mem_ball ha hφ_cont hφ_mem hf_cont hf_bound hψ₀_cont hψ₀_bound k).2 t ht

private lemma zero_section_mem_domainDM {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a)
    {b : Fin 3 → ℝ} {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : t ∈ Icc 0 a) :
    (t, (0 : ℝ), (0 : ℝ)) ∈ domainDM B a b M := by
  have h0 := (mem_domainDM_iff B a b M (0, 0, 0)).mp
    (zero_mem_domainDM ha (stripRadius_nonneg ha b hM))
  exact (mem_domainDM_iff B a b M (t, 0, 0)).mpr ⟨ht, h0.2.1, h0.2.2⟩

/-- Continuity of the default initial iterate `defaultPsi0 f t = f(t, 0, 0)` on `[0, a]`. -/
theorem defaultPsi0_continuousOn {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M)) :
    ContinuousOn (defaultPsi0 f) (Icc 0 a) := by
  have hfun : defaultPsi0 f =
      (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∘ fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ)) :=
    funext fun t ↦ defaultPsi0_def f t
  rw [hfun]
  exact hf_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
    fun t ht ↦ zero_section_mem_domainDM ha hM ht

/-- Uniform bound `|defaultPsi0 f t| ≤ M` for `t ∈ [0, a]`. -/
theorem abs_defaultPsi0_le {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 a) :
    |defaultPsi0 f t| ≤ M :=
  hf_bound (t, 0, 0) (zero_section_mem_domainDM ha hM ht)

/-! ### 3. Existence and Uniqueness (Theorem 1, ``) -/

private abbrev BallCont (a M : ℝ) : Type :=
  {ψ : C(Icc 0 a, ℝ) // ∀ t, |ψ t| ≤ M}

private noncomputable instance instCompleteSpaceBallCont (a M : ℝ) :
    CompleteSpace (BallCont a M) := by
  have hclosed : IsClosed {ψ : C(Icc 0 a, ℝ) | ∀ t, |ψ t| ≤ M} := by
    rw [show {ψ : C(Icc 0 a, ℝ) | ∀ t, |ψ t| ≤ M} =
        ⋂ t : Icc 0 a, {ψ : C(Icc 0 a, ℝ) | |ψ t| ≤ M} by ext; simp]
    exact isClosed_iInter fun t ↦ isClosed_le (continuous_eval_const t).abs continuous_const
  exact hclosed.isComplete.completeSpace_coe

private noncomputable def extendIcc {a : ℝ} (ψ : C(Icc 0 a, ℝ)) (t : ℝ) : ℝ :=
  if h : t ∈ Icc 0 a then ψ ⟨t, h⟩ else 0

private lemma extendIcc_of_mem {a : ℝ} (ψ : C(Icc 0 a, ℝ)) {t : ℝ} (ht : t ∈ Icc 0 a) :
    extendIcc ψ t = ψ ⟨t, ht⟩ := by
  rw [extendIcc]
  split_ifs
  rfl

private lemma continuousOn_extendIcc {a : ℝ} (ψ : C(Icc 0 a, ℝ)) :
    ContinuousOn (extendIcc ψ) (Icc 0 a) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert ψ.continuous
  ext x
  exact extendIcc_of_mem ψ x.2

private lemma dist_eq_supNormOn_extendIcc {a : ℝ} (ha : 0 ≤ a) (ψ₁ ψ₂ : C(Icc 0 a, ℝ)) :
    dist ψ₁ ψ₂ = supNormOn (fun t ↦ extendIcc ψ₁ t - extendIcc ψ₂ t) a := by
  have hcont : ContinuousOn (fun t ↦ extendIcc ψ₁ t - extendIcc ψ₂ t) (Icc 0 a) :=
    (continuousOn_extendIcc ψ₁).sub (continuousOn_extendIcc ψ₂)
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.dist_le (supNormOn_nonneg ha hcont)]
    intro x
    rw [Real.dist_eq, ← extendIcc_of_mem ψ₁ x.2, ← extendIcc_of_mem ψ₂ x.2]
    exact abs_le_supNormOn hcont x.2
  · refine supNormOn_le ha fun t ht ↦ ?_
    rw [extendIcc_of_mem ψ₁ ht, extendIcc_of_mem ψ₂ ht, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (⟨t, ht⟩ : Icc 0 a)

private noncomputable def ballOp (B : Fin 3 → BoundaryFunctional) {a : ℝ} (ha : 0 < a)
    (b : Fin 3 → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) {M : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (ψ : BallCont a M) : BallCont a M :=
  have hmaps := fdeOp_maps_ball ha hφ_cont hφ_mem hf_cont hf_bound
    (continuousOn_extendIcc ψ.1) fun t ht ↦ by
      rw [extendIcc_of_mem ψ.1 ht]
      exact ψ.2 ⟨t, ht⟩
  ⟨⟨(Icc 0 a).domRestrict (fdeOp B a b f φ (extendIcc ψ.1)), hmaps.1.domRestrict⟩,
    fun t ↦ hmaps.2 t.1 t.2⟩

private lemma contractingWith_ballOp {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {M L₁ L₂ : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_lip : ∀ p₁ ∈ domainDM B a b M, ∀ p₂ ∈ domainDM B a b M,
      p₁.1 = p₂.1 → |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤
        L₁ * |p₂.2.1 - p₁.2.1| + L₂ * |p₂.2.2 - p₁.2.2|)
    (hq : (L₁ + L₂) * greenL1Bound B a < 1) :
    ContractingWith
      ⟨(L₁ + L₂) * greenL1Bound B a,
        mul_nonneg (add_nonneg hL₁ hL₂) (greenL1Bound_nonneg B ha.le)⟩
      (ballOp B ha b f φ hφ_cont hφ_mem hf_cont hf_bound) := by
  refine ⟨Subtype.mk_lt_mk.mpr hq, LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_⟩
  have h1 : ∀ t ∈ Icc 0 a,
      extendIcc (ballOp B ha b f φ hφ_cont hφ_mem hf_cont hf_bound ψ₁).1 t =
        fdeOp B a b f φ (extendIcc ψ₁.1) t := fun t ht ↦
    extendIcc_of_mem _ ht
  have h2 : ∀ t ∈ Icc 0 a,
      extendIcc (ballOp B ha b f φ hφ_cont hφ_mem hf_cont hf_bound ψ₂).1 t =
        fdeOp B a b f φ (extendIcc ψ₂.1) t := fun t ht ↦
    extendIcc_of_mem _ ht
  have hnorm_eq :
      supNormOn (fun t ↦
          extendIcc (ballOp B ha b f φ hφ_cont hφ_mem hf_cont hf_bound ψ₁).1 t -
            extendIcc (ballOp B ha b f φ hφ_cont hφ_mem hf_cont hf_bound ψ₂).1 t) a =
        supNormOn (fun t ↦
          fdeOp B a b f φ (extendIcc ψ₂.1) t - fdeOp B a b f φ (extendIcc ψ₁.1) t) a := by
    rw [supNormOn_sub_comm]
    simp only [supNormOn_def]
    congr 1
    ext r
    simp only [mem_image]
    constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, ht, by rw [h1 t ht, h2 t ht]⟩
  have hcontr := fdeOp_contraction (B := B) (b := b) ha hφ_mem hL₁ hL₂ hf_lip
    (continuousOn_extendIcc ψ₁.1) (fun t ht ↦ by rw [extendIcc_of_mem ψ₁.1 ht]; exact ψ₁.2 ⟨t, ht⟩)
    (continuousOn_extendIcc ψ₂.1) (fun t ht ↦ by rw [extendIcc_of_mem ψ₂.1 ht]; exact ψ₂.2 ⟨t, ht⟩)
  change dist (ballOp B ha b f φ hφ_cont hφ_mem hf_cont hf_bound ψ₁).1
      (ballOp B ha b f φ hφ_cont hφ_mem hf_cont hf_bound ψ₂).1 ≤
    ((L₁ + L₂) * greenL1Bound B a) * dist ψ₁.1 ψ₂.1
  rw [dist_eq_supNormOn_extendIcc ha.le, hnorm_eq, dist_eq_supNormOn_extendIcc ha.le ψ₁.1 ψ₂.1,
    supNormOn_sub_comm (extendIcc ψ₁.1) (extendIcc ψ₂.1) a]
  exact hcontr

private lemma unique_fixedPoint_fdeOp {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {M L₁ L₂ : ℝ}
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_lip : ∀ p₁ ∈ domainDM B a b M, ∀ p₂ ∈ domainDM B a b M,
      p₁.1 = p₂.1 → |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤
        L₁ * |p₂.2.1 - p₁.2.1| + L₂ * |p₂.2.2 - p₁.2.2|)
    (hq : (L₁ + L₂) * greenL1Bound B a < 1)
    {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁_cont : ContinuousOn ψ₁ (Icc 0 a)) (hψ₁_bound : ∀ t ∈ Icc 0 a, |ψ₁ t| ≤ M)
    (hψ₁_fix : ∀ t ∈ Icc 0 a, fdeOp B a b f φ ψ₁ t = ψ₁ t)
    (hψ₂_cont : ContinuousOn ψ₂ (Icc 0 a)) (hψ₂_bound : ∀ t ∈ Icc 0 a, |ψ₂ t| ≤ M)
    (hψ₂_fix : ∀ t ∈ Icc 0 a, fdeOp B a b f φ ψ₂ t = ψ₂ t) :
    EqOn ψ₁ ψ₂ (Icc 0 a) := by
  have hdiff_cont : ContinuousOn (fun t ↦ ψ₂ t - ψ₁ t) (Icc 0 a) := hψ₂_cont.sub hψ₁_cont
  have hnorm_eq : supNormOn (fun t ↦ ψ₂ t - ψ₁ t) a =
      supNormOn (fun t ↦ fdeOp B a b f φ ψ₂ t - fdeOp B a b f φ ψ₁ t) a := by
    simp only [supNormOn_def]
    congr 1
    ext r
    simp only [mem_image]
    constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, ht, by rw [hψ₁_fix t ht, hψ₂_fix t ht]⟩
  have hle : supNormOn (fun t ↦ ψ₂ t - ψ₁ t) a ≤
      (L₁ + L₂) * greenL1Bound B a * supNormOn (fun t ↦ ψ₂ t - ψ₁ t) a := by
    conv_lhs => rw [hnorm_eq]
    exact fdeOp_contraction ha hφ_mem hL₁ hL₂ hf_lip hψ₁_cont hψ₁_bound hψ₂_cont hψ₂_bound
  have hnn : 0 ≤ supNormOn (fun t ↦ ψ₂ t - ψ₁ t) a := supNormOn_nonneg ha.le hdiff_cont
  have hzero : supNormOn (fun t ↦ ψ₂ t - ψ₁ t) a ≤ 0 := by nlinarith
  intro t ht
  have habs : |ψ₂ t - ψ₁ t| ≤ 0 := (abs_le_supNormOn hdiff_cont ht).trans hzero
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp habs)).symm

private lemma rhs_bvp_mem_ball {B : Fin 3 → BoundaryFunctional} {a : ℝ}
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ u : ℝ → ℝ} {M : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (hu_sol : IsBVPSolution B a b f φ u)
    (hu_bound : ∀ t ∈ Icc 0 a, |u t| ≤ stripRadius B a b M) :
    ContinuousOn (fun t ↦ f t (u t) (u (φ t))) (Icc 0 a) ∧
      ∀ t ∈ Icc 0 a, |f t (u t) (u (φ t))| ≤ M := by
  have hu_cont : ContinuousOn u (Icc 0 a) :=
    ((isBVPSolution_iff B a b f φ u).mp hu_sol).1.continuousOn
  have hmap : MapsTo (fun t ↦ (t, u t, u (φ t))) (Icc 0 a) (domainDM B a b M) := by
    intro t ht
    rw [mem_domainDM_iff]
    exact ⟨ht, hu_bound t ht, hu_bound (φ t) (hφ_mem t ht)⟩
  have hfun : (fun t ↦ f t (u t) (u (φ t))) =
      (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∘ fun t ↦ (t, u t, u (φ t)) := rfl
  refine ⟨?_, fun t ht ↦ hf_bound _ (hmap ht)⟩
  rw [hfun]
  exact hf_cont.comp (continuousOn_id.prodMk (hu_cont.prodMk (hu_cont.comp hφ_cont hφ_mem))) hmap

/-- Theorem 1 (``): under the invariant-ball and contraction hypotheses on
`\mathcal{D}_M`, the third-order functional differential equation BVP `\eqref{eq:2}`–`\eqref{eq:3}`
admits a unique `C³([0, a])` solution `u` satisfying `|u(t)| ≤ ‖g‖ + M₀ M` on `[0, a]`. -/
theorem thm1_existence_uniqueness {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {M L₁ L₂ : ℝ} (hM : 0 ≤ M)
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_lip : ∀ p₁ ∈ domainDM B a b M, ∀ p₂ ∈ domainDM B a b M,
      p₁.1 = p₂.1 → |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤
        L₁ * |p₂.2.1 - p₁.2.1| + L₂ * |p₂.2.2 - p₁.2.2|)
    (hq : (L₁ + L₂) * greenL1Bound B a < 1) :
    (∃ u : ℝ → ℝ, IsBVPSolution B a b f φ u ∧
      ∀ t ∈ Icc 0 a, |u t| ≤ stripRadius B a b M) ∧
    (∀ u₁ u₂ : ℝ → ℝ, IsBVPSolution B a b f φ u₁ →
      (∀ t ∈ Icc 0 a, |u₁ t| ≤ stripRadius B a b M) →
      IsBVPSolution B a b f φ u₂ →
      (∀ t ∈ Icc 0 a, |u₂ t| ≤ stripRadius B a b M) →
      EqOn u₁ u₂ (Icc 0 a)) := by
  constructor
  · let ψ₀_ball : BallCont a M :=
      ⟨⟨(Icc 0 a).domRestrict (defaultPsi0 f),
        (defaultPsi0_continuousOn (B := B) (b := b) ha.le hM hf_cont).domRestrict⟩,
        fun t ↦ abs_defaultPsi0_le (B := B) (b := b) ha.le hM hf_bound t.2⟩
    have hcontr := contractingWith_ballOp (B := B) ha hφ_cont hφ_mem hf_cont hf_bound
      hL₁ hL₂ hf_lip hq
    obtain ⟨ψStar, hfix_ball, _, _⟩ :=
      hcontr.exists_fixedPoint ψ₀_ball (edist_ne_top ψ₀_ball _)
    let ψ : ℝ → ℝ := extendIcc ψStar.1
    have hψ_cont : ContinuousOn ψ (Icc 0 a) := continuousOn_extendIcc ψStar.1
    have hψ_bound : ∀ t ∈ Icc 0 a, |ψ t| ≤ M := fun t ht ↦ by
      rw [show ψ t = ψStar.1 ⟨t, ht⟩ from extendIcc_of_mem ψStar.1 ht]
      exact ψStar.2 ⟨t, ht⟩
    have hfix : ∀ t ∈ Icc 0 a, fdeOp B a b f φ ψ t = ψ t := fun t ht ↦ by
      have hpt := congrArg (fun g : BallCont a M ↦ g.1 ⟨t, ht⟩) hfix_ball
      change fdeOp B a b f φ ψ t = ψStar.1 ⟨t, ht⟩ at hpt
      rw [hpt, show ψ t = ψStar.1 ⟨t, ht⟩ from extendIcc_of_mem ψStar.1 ht]
    exact ⟨bvpSolution B a b ψ, prop1_forward ha hB hψ_cont hfix,
      fun t ht ↦ abs_bvpSolution_le_stripRadius b hψ_cont hψ_bound ht⟩
  · intro u₁ u₂ hu₁ hu₁_bound hu₂ hu₂_bound
    have h1 := rhs_bvp_mem_ball hφ_cont hφ_mem hf_cont hf_bound hu₁ hu₁_bound
    have h2 := rhs_bvp_mem_ball hφ_cont hφ_mem hf_cont hf_bound hu₂ hu₂_bound
    have hb1 := prop1_backward ha hB hφ_mem hu₁
    have hb2 := prop1_backward ha hB hφ_mem hu₂
    have hψ_eq := unique_fixedPoint_fdeOp ha hφ_mem hL₁ hL₂ hf_lip hq
      h1.1 h1.2 hb1.1 h2.1 h2.2 hb2.1
    intro t ht
    rw [hb1.2 ht, hb2.2 ht]
    exact bvpSolution_congr ha.le b hψ_eq t

/-! ### 4. Convergence of the Continuous Iterative Method (Theorem 2, ``) -/

private lemma supNormOn_contPsi_step_le {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ ψ₀ : ℝ → ℝ} {M L₁ L₂ : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_lip : ∀ p₁ ∈ domainDM B a b M, ∀ p₂ ∈ domainDM B a b M,
      p₁.1 = p₂.1 → |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤
        L₁ * |p₂.2.1 - p₁.2.1| + L₂ * |p₂.2.2 - p₁.2.2|)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 a))
    (hψ₀_bound : ∀ t ∈ Icc 0 a, |ψ₀ t| ≤ M) (k : ℕ) :
    supNormOn (fun t ↦ contPsi B a b f φ ψ₀ (k + 1) t - contPsi B a b f φ ψ₀ k t) a ≤
      ((L₁ + L₂) * greenL1Bound B a) ^ k *
        supNormOn (fun t ↦ contPsi B a b f φ ψ₀ 1 t - ψ₀ t) a := by
  let q : ℝ := (L₁ + L₂) * greenL1Bound B a
  have hq_nn : 0 ≤ q := mul_nonneg (add_nonneg hL₁ hL₂) (greenL1Bound_nonneg B ha.le)
  induction k with
  | zero =>
      simp [contPsi_zero]
  | succ k ih =>
      have hstep :
          supNormOn (fun t ↦ contPsi B a b f φ ψ₀ (k + 2) t - contPsi B a b f φ ψ₀ (k + 1) t) a ≤
            q * supNormOn (fun t ↦ contPsi B a b f φ ψ₀ (k + 1) t - contPsi B a b f φ ψ₀ k t) a :=
        fdeOp_contraction ha hφ_mem hL₁ hL₂ hf_lip
          (contPsi_continuousOn ha hφ_cont hφ_mem hf_cont hf_bound hψ₀_cont hψ₀_bound k)
          (fun t ht ↦ abs_contPsi_le ha hφ_cont hφ_mem hf_cont hf_bound hψ₀_cont hψ₀_bound k ht)
          (contPsi_continuousOn ha hφ_cont hφ_mem hf_cont hf_bound hψ₀_cont hψ₀_bound (k + 1))
          (fun t ht ↦
            abs_contPsi_le ha hφ_cont hφ_mem hf_cont hf_bound hψ₀_cont hψ₀_bound (k + 1) ht)
      calc
        supNormOn (fun t ↦ contPsi B a b f φ ψ₀ (k + 2) t - contPsi B a b f φ ψ₀ (k + 1) t) a
            ≤ q * supNormOn
                (fun t ↦ contPsi B a b f φ ψ₀ (k + 1) t - contPsi B a b f φ ψ₀ k t) a := hstep
        _ ≤ q * (q ^ k * supNormOn (fun t ↦ contPsi B a b f φ ψ₀ 1 t - ψ₀ t) a) :=
            mul_le_mul_of_nonneg_left ih hq_nn
        _ = q ^ (k + 1) * supNormOn (fun t ↦ contPsi B a b f φ ψ₀ 1 t - ψ₀ t) a := by
            dsimp only [q]
            ring

/-- Theorem 2 (``): geometric convergence of the continuous iterative method
`\eqref{iter1c}`–`\eqref{iter3c}` to the unique solution `u` of `\eqref{eq:2}`–`\eqref{eq:3}`. -/
theorem thm2_continuous_convergence {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ ψ₀ u : ℝ → ℝ}
    {M L₁ L₂ : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_lip : ∀ p₁ ∈ domainDM B a b M, ∀ p₂ ∈ domainDM B a b M,
      p₁.1 = p₂.1 → |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤
        L₁ * |p₂.2.1 - p₁.2.1| + L₂ * |p₂.2.2 - p₁.2.2|)
    (hq : (L₁ + L₂) * greenL1Bound B a < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 a))
    (hψ₀_bound : ∀ t ∈ Icc 0 a, |ψ₀ t| ≤ M)
    (hu_sol : IsBVPSolution B a b f φ u)
    (hu_bound : ∀ t ∈ Icc 0 a, |u t| ≤ stripRadius B a b M)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 a) :
    let q : ℝ := (L₁ + L₂) * greenL1Bound B a
    let d : ℝ := supNormOn (fun s ↦ contPsi B a b f φ ψ₀ 1 s - ψ₀ s) a
    |contPsi B a b f φ ψ₀ k t - f t (u t) (u (φ t))| ≤ (q ^ k / (1 - q)) * d ∧
      |contU B a b f φ ψ₀ k t - u t| ≤ greenL1Bound B a * ((q ^ k / (1 - q)) * d) := by
  intro q d
  let ψStar : ℝ → ℝ := fun s ↦ f s (u s) (u (φ s))
  let ψk : ℝ → ℝ := contPsi B a b f φ ψ₀ k
  have hstar := rhs_bvp_mem_ball hφ_cont hφ_mem hf_cont hf_bound hu_sol hu_bound
  have hb := prop1_backward ha hB hφ_mem hu_sol
  have hψk_cont : ContinuousOn ψk (Icc 0 a) :=
    contPsi_continuousOn ha hφ_cont hφ_mem hf_cont hf_bound hψ₀_cont hψ₀_bound k
  have hψk_bound : ∀ s ∈ Icc 0 a, |ψk s| ≤ M := fun s hs ↦
    abs_contPsi_le ha hφ_cont hφ_mem hf_cont hf_bound hψ₀_cont hψ₀_bound k hs
  have hψk1_cont : ContinuousOn (contPsi B a b f φ ψ₀ (k + 1)) (Icc 0 a) :=
    contPsi_continuousOn ha hφ_cont hφ_mem hf_cont hf_bound hψ₀_cont hψ₀_bound (k + 1)
  have hcontr :
      supNormOn (fun s ↦ contPsi B a b f φ ψ₀ (k + 1) s - ψStar s) a ≤
        q * supNormOn (fun s ↦ ψk s - ψStar s) a := by
    have hnorm_eq :
        supNormOn (fun s ↦ contPsi B a b f φ ψ₀ (k + 1) s - ψStar s) a =
          supNormOn (fun s ↦ fdeOp B a b f φ ψk s - fdeOp B a b f φ ψStar s) a := by
      simp only [supNormOn_def]
      congr 1
      ext r
      simp only [mem_image]
      constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, by rw [contPsi_succ, hb.1 s hs]⟩
    rw [hnorm_eq]
    exact fdeOp_contraction ha hφ_mem hL₁ hL₂ hf_lip hstar.1 hstar.2 hψk_cont hψk_bound
  have htri :
      supNormOn (fun s ↦ ψk s - ψStar s) a ≤
        supNormOn (fun s ↦ contPsi B a b f φ ψ₀ (k + 1) s - ψk s) a +
          q * supNormOn (fun s ↦ ψk s - ψStar s) a := by
    refine supNormOn_le ha.le fun s hs ↦ ?_
    have hsplit : ψk s - ψStar s =
        -(contPsi B a b f φ ψ₀ (k + 1) s - ψk s) + (contPsi B a b f φ ψ₀ (k + 1) s - ψStar s) := by
      ring
    calc
      |ψk s - ψStar s|
          ≤ |contPsi B a b f φ ψ₀ (k + 1) s - ψk s| +
              |contPsi B a b f φ ψ₀ (k + 1) s - ψStar s| := by
            rw [hsplit, ← abs_neg (contPsi B a b f φ ψ₀ (k + 1) s - ψk s)]
            exact abs_add_le _ _
      _ ≤ supNormOn (fun r ↦ contPsi B a b f φ ψ₀ (k + 1) r - ψk r) a +
            supNormOn (fun r ↦ contPsi B a b f φ ψ₀ (k + 1) r - ψStar r) a :=
          add_le_add (abs_le_supNormOn (hψk1_cont.sub hψk_cont) hs)
            (abs_le_supNormOn (hψk1_cont.sub hstar.1) hs)
      _ ≤ supNormOn (fun r ↦ contPsi B a b f φ ψ₀ (k + 1) r - ψk r) a +
            q * supNormOn (fun r ↦ ψk r - ψStar r) a :=
          add_le_add le_rfl hcontr
  have hstep := supNormOn_contPsi_step_le ha hφ_cont hφ_mem hf_cont hf_bound
    hL₁ hL₂ hf_lip hψ₀_cont hψ₀_bound k
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hδ_le : supNormOn (fun s ↦ ψk s - ψStar s) a ≤ (q ^ k / (1 - q)) * d := by
    have hmul : (1 - q) * supNormOn (fun s ↦ ψk s - ψStar s) a ≤ q ^ k * d := by
      have : (1 - q) * supNormOn (fun s ↦ ψk s - ψStar s) a ≤
          supNormOn (fun s ↦ contPsi B a b f φ ψ₀ (k + 1) s - ψk s) a := by linarith
      exact this.trans hstep
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ h1q).mpr (by linarith)
  have hψ_est : |ψk t - ψStar t| ≤ (q ^ k / (1 - q)) * d :=
    (abs_le_supNormOn (hψk_cont.sub hstar.1) ht).trans hδ_le
  refine ⟨hψ_est, ?_⟩
  have hu_diff : contU B a b f φ ψ₀ k t - u t = greenOp B a (ψk - ψStar) t := by
    rw [contU_def, hb.2 ht, bvpSolution_def, bvpSolution_def, add_sub_add_left_eq_sub,
      greenOp_sub ha.le hψk_cont hstar.1 t]
  rw [hu_diff]
  exact abs_greenOp_le (hψk_cont.sub hstar.1)
    (fun _ hs ↦ (abs_le_supNormOn (hψk_cont.sub hstar.1) hs).trans hδ_le) ht

/-- Specialization of Theorem 2 (``) to the canonical initial guess
`ψ₀(t) = f(t, 0, 0)` (`defaultPsi0 f`). -/
theorem thm2_defaultPsi0_convergence {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ u : ℝ → ℝ}
    {M L₁ L₂ : ℝ} (hM : 0 ≤ M)
    (hφ_cont : ContinuousOn φ (Icc 0 a))
    (hφ_mem : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (domainDM B a b M))
    (hf_bound : ∀ p ∈ domainDM B a b M, |f p.1 p.2.1 p.2.2| ≤ M)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_lip : ∀ p₁ ∈ domainDM B a b M, ∀ p₂ ∈ domainDM B a b M,
      p₁.1 = p₂.1 → |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤
        L₁ * |p₂.2.1 - p₁.2.1| + L₂ * |p₂.2.2 - p₁.2.2|)
    (hq : (L₁ + L₂) * greenL1Bound B a < 1)
    (hu_sol : IsBVPSolution B a b f φ u)
    (hu_bound : ∀ t ∈ Icc 0 a, |u t| ≤ stripRadius B a b M)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 a) :
    let q : ℝ := (L₁ + L₂) * greenL1Bound B a
    let d : ℝ := supNormOn (fun s ↦ contPsi B a b f φ (defaultPsi0 f) 1 s - defaultPsi0 f s) a
    |contPsi B a b f φ (defaultPsi0 f) k t - f t (u t) (u (φ t))| ≤ (q ^ k / (1 - q)) * d ∧
      |contU B a b f φ (defaultPsi0 f) k t - u t| ≤ greenL1Bound B a * ((q ^ k / (1 - q)) * d) :=
  thm2_continuous_convergence ha hB hφ_cont hφ_mem hf_cont hf_bound hL₁ hL₂ hf_lip hq
    (defaultPsi0_continuousOn (B := B) (b := b) ha.le hM hf_cont)
    (fun _ hs ↦ abs_defaultPsi0_le (B := B) (b := b) ha.le hM hf_bound hs)
    hu_sol hu_bound k ht

end Papers.arxiv_2101_09519
