module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13248.ImplicitExplicitStability
public import Papers.arxiv_2110_13248.SubspaceConstants

/-!
# Partially Explicit L1 Caputo Scheme and Stability Analysis

This module formalizes the partially explicit L1 Caputo splitting scheme on a direct-sum
decomposition `V_H = V_{H,1} ⊕ V_{H,2}` (Section 3.3), the strengthened Cauchy–Schwarz energy
dissipation lower bound, the directional cross-variation estimate, and the contrast-independent
stability theorem (`\label{eq:stab_cond}`) together with the mesh-scaling time-step corollary
(`arXiv:2110.13248v1`).

## Main declarations

- `IsPartiallyExplicitCaputoScheme`: coupled variational equations on `V_{H,1}` and `V_{H,2}`
  for `u = u₁ + u₂` with implicit diffusion in `V_{H,1}`, explicit diffusion in `V_{H,2}`, and
  fully explicit reaction (`paper1.tex`, lines 394–401).
- `subspaceCrossBound`, `subspaceCoercivityInf`: `C̄₂ = sup_{ξ ∈ V_H} C₂(ξ)` and
  `c̄ = inf_{u ∈ V_H} c(u)` (`paper1.tex`, lines 406–410).
- `partially_explicit_energy_stability_cleared`, `partially_explicit_energy_stability`: Section 3.3
  stability theorem (`\label{eq:stab_cond}`, `paper1.tex`, lines 405–422).
- `partially_explicit_mesh_scaling_stability`: mesh-scaling time-step specialization when the
  Rayleigh quotient on `V_{H,2}` is bounded by `D * H ^ (-2)` (`paper1.tex`, lines 531–534).

## Source correspondence

- Section 3.3 (`paper1.tex`, lines 392–534): partially explicit
  time-fractional splitting scheme, direct sum `V_H = V_{H,1} ⊕ V_{H,2}`, strengthened
  Cauchy–Schwarz constant `γ < 1`, stability theorem `\label{eq:stab_cond}`, and contrast-free
  mesh-scaling remark `D H⁻²`.

## Formalization notes

See `README.md#formalization-notes` regarding the missing square on `\bar{C}_2` in
`(C̄₂ / c̄)` vs `(C̄₂² / c̄)` in `paper1.tex` Equation `(3.3)` (`\label{eq:stab_cond}`,
lines 411–415) and the unnumbered display at line 505: the Cauchy inequality
`C̄₂ a b ≤ (c̄ / 2) a² + (C̄₂² / (2 c̄)) b²` yields factor `C̄₂² / c̄` unless `C̄₂ ≤ 1`
(which holds for quadratic Dirichlet energy `F = \frac{1}{2}\int κ|∇u|²` where `C̄₂ ≤ C = 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open NumericalAnalysis.CaputoL1
open scoped InnerProductSpace

section Constants

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The uniform cross-variation supremum `C̄₂ = sup_{ξ ∈ V_H} C₂(ξ)` over `ξ ∈ V_H`
(`paper1.tex`, line 406). -/
def subspaceCrossBound (F : V → ℝ) (V_H V₂ : Submodule ℝ V) : ℝ :=
  sSup ((crossVariationConst F V_H V₂) '' (V_H : Set V))

lemma subspaceCrossBound_def (F : V → ℝ) (V_H V₂ : Submodule ℝ V) :
    subspaceCrossBound F V_H V₂ = sSup ((crossVariationConst F V_H V₂) '' (V_H : Set V)) := by
  rw [subspaceCrossBound]

/-- Nonnegativity of `subspaceCrossBound F V_H V₂`. -/
theorem subspaceCrossBound_nonneg (F : V → ℝ) (V_H V₂ : Submodule ℝ V) :
    0 ≤ subspaceCrossBound F V_H V₂ := by
  rw [subspaceCrossBound_def]
  exact Real.sSup_nonneg fun _ ⟨ξ, _, hξ⟩ ↦ hξ ▸ crossVariationConst_nonneg F V_H V₂ ξ

/-- Upper bound `subspaceCrossBound F V_H V₂ ≤ C_max` when `∀ ξ ∈ V_H, C ξ ≤ C_max`. -/
theorem subspaceCrossBound_le {F c C : V → ℝ} [hF : IsDiffusionPotential F c C]
    (V_H V₂ : Submodule ℝ V) {C_max : ℝ} (hCmax : 0 ≤ C_max)
    (hC : ∀ ξ ∈ V_H, C ξ ≤ C_max) :
    subspaceCrossBound F V_H V₂ ≤ C_max := by
  rw [subspaceCrossBound_def]
  refine Real.sSup_le ?_ hCmax
  rintro _ ⟨ξ, hξ, rfl⟩
  exact (crossVariationConst_le_upper c V_H V₂ ξ).trans (hC ξ hξ)

/-- Pointwise inequality `crossVariationConst F V_H V₂ ξ ≤ subspaceCrossBound F V_H V₂` when the
image is bounded above. -/
theorem crossVariationConst_le_subspaceCrossBound {F : V → ℝ} {V_H V₂ : Submodule ℝ V}
    (hbdd : BddAbove ((crossVariationConst F V_H V₂) '' (V_H : Set V)))
    {ξ : V} (hξ : ξ ∈ V_H) :
    crossVariationConst F V_H V₂ ξ ≤ subspaceCrossBound F V_H V₂ :=
  le_csSup hbdd ⟨ξ, hξ, rfl⟩

/-- The uniform coercivity infimum `c̄ = inf_{u ∈ V_H} c(u)` over `u ∈ V_H`
(`paper1.tex`, line 406). -/
def subspaceCoercivityInf (c : V → ℝ) (V_H : Submodule ℝ V) : ℝ :=
  sInf (c '' (V_H : Set V))

lemma subspaceCoercivityInf_def (c : V → ℝ) (V_H : Submodule ℝ V) :
    subspaceCoercivityInf c V_H = sInf (c '' (V_H : Set V)) := by
  rw [subspaceCoercivityInf]

/-- Nonnegativity of `subspaceCoercivityInf` whenever `0 ≤ c u` for all `u : V`. -/
theorem subspaceCoercivityInf_nonneg {c : V → ℝ} (hc : ∀ u, 0 ≤ c u) (V_H : Submodule ℝ V) :
    0 ≤ subspaceCoercivityInf c V_H := by
  rw [subspaceCoercivityInf_def]
  exact Real.sInf_nonneg fun _ ⟨u, _, hu⟩ ↦ hu ▸ hc u

/-- Pointwise lower bound `subspaceCoercivityInf c V_H ≤ c u` for `u ∈ V_H` when `0 ≤ c` everywhere.
-/
theorem subspaceCoercivityInf_le {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {V_H : Submodule ℝ V}
    {u : V} (hu : u ∈ V_H) :
    subspaceCoercivityInf c V_H ≤ c u :=
  csInf_le ⟨0, fun _ ⟨v, _, hv⟩ ↦ hv ▸ hc v⟩ ⟨u, hu, rfl⟩

end Constants

/-! ### 1. Partially Explicit Scheme and Stability Theorem (Section 3.3) -/

section PartiallyExplicit

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Partially explicit L1 Caputo splitting scheme** (`paper1.tex`, lines 393–401):
for a splitting `V_H = V₁ ⊕ V₂`, sequences `u₁, u₂ : ℕ → V` satisfy `u₁ k ∈ V₁`, `u₂ k ∈ V₂`
for `0 ≤ k ≤ K`, and at each step `0 ≤ k < K` solve the coupled variational system
with `u = u₁ + u₂`, implicit diffusion `f(u₁^{k+1} + u₂^k)`, and explicit reaction
`g(u₁^k + u₂^k)` against both `v₁ ∈ V₁` and `v₂ ∈ V₂`. -/
def IsPartiallyExplicitCaputoScheme (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V)
    (F : V → ℝ) (g : V → H) (α dt : ℝ) (K : ℕ) (u₁ u₂ : ℕ → V) : Prop :=
  (∀ k ≤ K, u₁ k ∈ V₁ ∧ u₂ k ∈ V₂) ∧
    (∀ k < K, ∀ v₁ ∈ V₁,
      ⟪caputoL1Diff α dt (fun j ↦ ι (u₁ j + u₂ j)) k, ι v₁⟫_ℝ +
        fderiv ℝ F (u₁ (k + 1) + u₂ k) v₁ + ⟪g (u₁ k + u₂ k), ι v₁⟫_ℝ = 0) ∧
    (∀ k < K, ∀ v₂ ∈ V₂,
      ⟪caputoL1Diff α dt (fun j ↦ ι (u₁ j + u₂ j)) k, ι v₂⟫_ℝ +
        fderiv ℝ F (u₁ (k + 1) + u₂ k) v₂ + ⟪g (u₁ k + u₂ k), ι v₂⟫_ℝ = 0)

lemma isPartiallyExplicitCaputoScheme_def (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V)
    (F : V → ℝ) (g : V → H) (α dt : ℝ) (K : ℕ) (u₁ u₂ : ℕ → V) :
    IsPartiallyExplicitCaputoScheme ι V₁ V₂ F g α dt K u₁ u₂ =
      ((∀ k ≤ K, u₁ k ∈ V₁ ∧ u₂ k ∈ V₂) ∧
        (∀ k < K, ∀ v₁ ∈ V₁,
          ⟪caputoL1Diff α dt (fun j ↦ ι (u₁ j + u₂ j)) k, ι v₁⟫_ℝ +
            fderiv ℝ F (u₁ (k + 1) + u₂ k) v₁ + ⟪g (u₁ k + u₂ k), ι v₁⟫_ℝ = 0) ∧
        (∀ k < K, ∀ v₂ ∈ V₂,
          ⟪caputoL1Diff α dt (fun j ↦ ι (u₁ j + u₂ j)) k, ι v₂⟫_ℝ +
            fderiv ℝ F (u₁ (k + 1) + u₂ k) v₂ + ⟪g (u₁ k + u₂ k), ι v₂⟫_ℝ = 0)) := by
  rfl

/-- Strengthened Cauchy–Schwarz L1 memory lower bound for split trajectories `u = u₁ + u₂` with
`u₁ k ∈ V₁`, `u₂ k ∈ V₂`, and `γ = subspaceCosine ι V₁ V₂` (`paper1.tex`, lines 438–448). -/
theorem split_l1CaputoDiff_inner_ge {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    (ι : V →L[ℝ] H) {V₁ V₂ : Submodule ℝ V} {u₁ u₂ : ℕ → V} (N : ℕ)
    (hu₁ : ∀ k ≤ N + 1, u₁ k ∈ V₁) (hu₂ : ∀ k ≤ N + 1, u₂ k ∈ V₂) :
    ((1 - subspaceCosine ι V₁ V₂) / (2 * caputoL1Scale α dt)) *
        ∑ k ∈ Finset.range (N + 1),
          (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) ≤
      ∑ k ∈ Finset.range (N + 1),
        ⟪caputoL1Diff α dt (fun j ↦ ι (u₁ j + u₂ j)) k,
          ι ((u₁ (k + 1) + u₂ (k + 1)) - (u₁ k + u₂ k))⟫_ℝ := by
  have hscale_pos : 0 < caputoL1Scale α dt := caputoL1Scale_pos (by linarith) hdt
  have hbase := l1CaputoDiff_inner_ge hα0 hα1 hdt ι (fun j ↦ u₁ j + u₂ j) N
  have hsub :
      ((1 - subspaceCosine ι V₁ V₂) / (2 * caputoL1Scale α dt)) *
          ∑ k ∈ Finset.range (N + 1),
            (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) ≤
        (1 / (2 * caputoL1Scale α dt)) *
          ∑ k ∈ Finset.range (N + 1), ‖ι ((u₁ (k + 1) + u₂ (k + 1)) - (u₁ k + u₂ k))‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hd1 : u₁ (k + 1) - u₁ k ∈ V₁ := V₁.sub_mem (hu₁ (k + 1) (by omega)) (hu₁ k (by omega))
    have hd2 : u₂ (k + 1) - u₂ k ∈ V₂ := V₂.sub_mem (hu₂ (k + 1) (by omega)) (hu₂ k (by omega))
    have hscs := one_sub_subspaceCosine_mul_le_norm_add_sq (ι := ι) hd1 hd2
    have hadd : (u₁ (k + 1) + u₂ (k + 1)) - (u₁ k + u₂ k) =
        (u₁ (k + 1) - u₁ k) + (u₂ (k + 1) - u₂ k) := by abel
    rw [hadd]
    have hinv_nn : 0 ≤ (2 * caputoL1Scale α dt)⁻¹ :=
      (inv_pos.mpr (by positivity : 0 < 2 * caputoL1Scale α dt)).le
    have hmul := mul_le_mul_of_nonneg_left hscs hinv_nn
    have hlhs : (2 * caputoL1Scale α dt)⁻¹ *
          ((1 - subspaceCosine ι V₁ V₂) *
            (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2)) =
        ((1 - subspaceCosine ι V₁ V₂) / (2 * caputoL1Scale α dt)) *
          (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) := by ring
    have hrhs : (2 * caputoL1Scale α dt)⁻¹ *
          ‖ι ((u₁ (k + 1) - u₁ k) + (u₂ (k + 1) - u₂ k))‖ ^ 2 =
        (1 / (2 * caputoL1Scale α dt)) *
          ‖ι ((u₁ (k + 1) - u₁ k) + (u₂ (k + 1) - u₂ k))‖ ^ 2 := by
      ring
    rwa [hlhs, hrhs] at hmul
  exact hsub.trans hbase

/-- **Section 3.3 Partially Explicit Stability Theorem (sharp cleared-denominator form)**
(`paper1.tex`, lines 405–422, 504–528):
for a splitting `V₁, V₂ ≤ V_H` (`V_H = V₁ ⊕ V₂`), `γ = subspaceCosine ι V₁ V₂`, a positive
lower bound `c_bar` for `c` on `V_H`, and an upper bound `C2_bar` for `crossVariationConst F V_H V₂`
on `V_H`, if `(1 - γ) / α₀ - B * (1 + γ) ≥ 0` and at every step `0 ≤ k ≤ N`
`(C2_bar ^ 2 / c_bar) * ‖u₂ (k + 1) - u₂ k‖_V² ≤`
`((1 - γ) / α₀ - B * (1 + γ)) * ‖ι (u₂ (k + 1) - u₂ k)‖_H²`, then
`F (u₁ (N + 1) + u₂ (N + 1)) + G (u₁ (N + 1) + u₂ (N + 1)) ≤ F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0)`.
-/
theorem partially_explicit_energy_stability_cleared
    {ι : V →L[ℝ] H} {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    {F : V → ℝ} {c C : V → ℝ} [hF : IsDiffusionPotential F c C]
    {G : V → ℝ} {g : V → H} {b : V → ℝ} {b_low B : ℝ}
    [hG : IsReactionPotential ι G g b b_low B]
    {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {K : ℕ} {u₁ u₂ : ℕ → V} (hscheme : IsPartiallyExplicitCaputoScheme ι V₁ V₂ F g α dt K u₁ u₂)
    {N : ℕ} (hNK : N < K)
    {c_bar C2_bar : ℝ} (hc_bar_pos : 0 < c_bar)
    (hc_bar : ∀ w ∈ V_H, c_bar ≤ c w)
    (hC2_bar : ∀ w ∈ V_H, crossVariationConst F V_H V₂ w ≤ C2_bar)
    (hcoef_nonneg : 0 ≤ (1 - subspaceCosine ι V₁ V₂) / caputoL1Scale α dt -
        B * (1 + subspaceCosine ι V₁ V₂))
    (hstab_step : ∀ k ≤ N,
      (C2_bar ^ 2 / c_bar) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 ≤
        ((1 - subspaceCosine ι V₁ V₂) / caputoL1Scale α dt - B * (1 + subspaceCosine ι V₁ V₂)) *
          ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) :
    F (u₁ (N + 1) + u₂ (N + 1)) + G (u₁ (N + 1) + u₂ (N + 1)) ≤
      F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) := by
  set u : ℕ → V := fun j ↦ u₁ j + u₂ j
  set γ : ℝ := subspaceCosine ι V₁ V₂
  have hu_mem : ∀ k ≤ K, u k ∈ V_H := fun k hk ↦
    V_H.add_mem (hV₁ (hscheme.1 k hk).1) (hV₂ (hscheme.1 k hk).2)
  have hsum_step : ∀ k ∈ Finset.range (N + 1),
      ⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι (u (k + 1) - u k)⟫_ℝ +
        fderiv ℝ F (u₁ (k + 1) + u₂ k) (u (k + 1) - u k) +
        ⟪g (u k), ι (u (k + 1) - u k)⟫_ℝ = 0 := by
    intro k hk
    have hk_lt : k < K := (Finset.mem_range.mp hk).trans_le hNK
    have hd1 : u₁ (k + 1) - u₁ k ∈ V₁ :=
      V₁.sub_mem (hscheme.1 (k + 1) (by omega)).1 (hscheme.1 k (by omega)).1
    have hd2 : u₂ (k + 1) - u₂ k ∈ V₂ :=
      V₂.sub_mem (hscheme.1 (k + 1) (by omega)).2 (hscheme.1 k (by omega)).2
    have h1 := hscheme.2.1 k hk_lt (u₁ (k + 1) - u₁ k) hd1
    have h2 := hscheme.2.2 k hk_lt (u₂ (k + 1) - u₂ k) hd2
    have hsplit : u (k + 1) - u k = (u₁ (k + 1) - u₁ k) + (u₂ (k + 1) - u₂ k) := by
      dsimp only [u]; abel
    rw [hsplit, map_add, map_add, inner_add_right, inner_add_right]
    linarith
  have hsum_zero :
      ∑ k ∈ Finset.range (N + 1),
        (⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι (u (k + 1) - u k)⟫_ℝ +
          fderiv ℝ F (u₁ (k + 1) + u₂ k) (u (k + 1) - u k) +
          ⟪g (u k), ι (u (k + 1) - u k)⟫_ℝ) = 0 :=
    Finset.sum_eq_zero hsum_step
  have hmem := split_l1CaputoDiff_inner_ge hα0 hα1 hdt ι N
    (fun k hk ↦ (hscheme.1 k (by omega)).1) (fun k hk ↦ (hscheme.1 k (by omega)).2)
  have hF_step : ∀ k ∈ Finset.range (N + 1),
      (F (u (k + 1)) - F (u k)) + (c_bar / 2) * ‖u (k + 1) - u k‖ ^ 2 -
          (fderiv ℝ F (u (k + 1)) (u (k + 1) - u k) -
            fderiv ℝ F (u₁ (k + 1) + u₂ k) (u (k + 1) - u k)) ≤
        fderiv ℝ F (u₁ (k + 1) + u₂ k) (u (k + 1) - u k) := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨θ, _, hEq⟩ := exists_mem_Icc_taylor_backward hF.contDiff (u k) (u (k + 1))
    have hseg_mem : θ • u k + (1 - θ) • u (k + 1) ∈ V_H :=
      smul_add_one_sub_smul_mem (hu_mem k (by omega)) (hu_mem (k + 1) (by omega)) θ
    have hc_seg : c_bar ≤ c (θ • u k + (1 - θ) • u (k + 1)) := hc_bar _ hseg_mem
    have hlow : c_bar * ‖u (k + 1) - u k‖ ^ 2 ≤
        secondVariation F (θ • u k + (1 - θ) • u (k + 1)) (u (k + 1) - u k) (u (k + 1) - u k) :=
      (mul_le_mul_of_nonneg_right hc_seg (sq_nonneg _)).trans
        (hF.secondVariation_lower _ (u (k + 1) - u k))
    linarith
  have hcross_step : ∀ k ∈ Finset.range (N + 1),
      fderiv ℝ F (u (k + 1)) (u (k + 1) - u k) -
          fderiv ℝ F (u₁ (k + 1) + u₂ k) (u (k + 1) - u k) ≤
        (c_bar / 2) * ‖u (k + 1) - u k‖ ^ 2 +
          (C2_bar ^ 2 / (2 * c_bar)) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨θ, _, hEq⟩ := exists_mem_Icc_fderiv_sub_eq_secondVariation hF.contDiff
      (u₁ (k + 1) + u₂ k) (u (k + 1)) (u (k + 1) - u k)
    have hdiff_u : u (k + 1) - (u₁ (k + 1) + u₂ k) = u₂ (k + 1) - u₂ k := by
      dsimp only [u]; abel
    have hmid_mem : u₁ (k + 1) + u₂ k ∈ V_H :=
      V_H.add_mem (hV₁ (hscheme.1 (k + 1) (by omega)).1) (hV₂ (hscheme.1 k (by omega)).2)
    have hseg_mem : θ • (u₁ (k + 1) + u₂ k) + (1 - θ) • u (k + 1) ∈ V_H :=
      smul_add_one_sub_smul_mem hmid_mem (hu_mem (k + 1) (by omega)) θ
    have hd_mem : u (k + 1) - u k ∈ V_H :=
      V_H.sub_mem (hu_mem (k + 1) (by omega)) (hu_mem k (by omega))
    have hd2_mem : u₂ (k + 1) - u₂ k ∈ V₂ :=
      V₂.sub_mem (hscheme.1 (k + 1) (by omega)).2 (hscheme.1 k (by omega)).2
    have hbound := abs_secondVariation_le_crossVariationConst F
      (θ • (u₁ (k + 1) + u₂ k) + (1 - θ) • u (k + 1)) hd_mem hd2_mem
    have hC2 := hC2_bar _ hseg_mem
    have hprod :
        fderiv ℝ F (u (k + 1)) (u (k + 1) - u k) -
            fderiv ℝ F (u₁ (k + 1) + u₂ k) (u (k + 1) - u k) ≤
          C2_bar * ‖u (k + 1) - u k‖ * ‖u₂ (k + 1) - u₂ k‖ := by
      rw [hEq, hdiff_u]
      exact (le_abs_self _).trans <| hbound.trans <|
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC2 (norm_nonneg _)) (norm_nonneg _)
    have hyoung : 0 ≤ (c_bar * ‖u (k + 1) - u k‖ - C2_bar * ‖u₂ (k + 1) - u₂ k‖) ^ 2 :=
      sq_nonneg _
    have hdiv :
        (2 * c_bar * (C2_bar * ‖u (k + 1) - u k‖ * ‖u₂ (k + 1) - u₂ k‖)) / (2 * c_bar) ≤
          (c_bar ^ 2 * ‖u (k + 1) - u k‖ ^ 2 + C2_bar ^ 2 * ‖u₂ (k + 1) - u₂ k‖ ^ 2) /
            (2 * c_bar) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hlhs :
        (2 * c_bar * (C2_bar * ‖u (k + 1) - u k‖ * ‖u₂ (k + 1) - u₂ k‖)) / (2 * c_bar) =
          C2_bar * ‖u (k + 1) - u k‖ * ‖u₂ (k + 1) - u₂ k‖ := by
      field_simp [hc_bar_pos.ne']
    have hrhs :
        (c_bar ^ 2 * ‖u (k + 1) - u k‖ ^ 2 + C2_bar ^ 2 * ‖u₂ (k + 1) - u₂ k‖ ^ 2) /
            (2 * c_bar) =
          (c_bar / 2) * ‖u (k + 1) - u k‖ ^ 2 +
            (C2_bar ^ 2 / (2 * c_bar)) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 := by
      field_simp [hc_bar_pos.ne']
    rw [hlhs, hrhs] at hdiv
    exact hprod.trans hdiv
  have hF_net : ∀ k ∈ Finset.range (N + 1),
      (F (u (k + 1)) - F (u k)) - (C2_bar ^ 2 / (2 * c_bar)) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 ≤
        fderiv ℝ F (u₁ (k + 1) + u₂ k) (u (k + 1) - u k) := fun k hk ↦ by
    linarith [hF_step k hk, hcross_step k hk]
  have hG_step : ∀ k ∈ Finset.range (N + 1),
      (G (u (k + 1)) - G (u k)) -
          (B / 2) * (1 + γ) * (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) ≤
        ⟪g (u k), ι (u (k + 1) - u k)⟫_ℝ := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨θ, -, hEq⟩ := exists_mem_Icc_inner_taylor_forward
      (ι := ι) (G := G) (g := g) b b_low B (u k) (u (k + 1))
    have hbound := (abs_le.mp (hG.secondVariation_bounded
      (θ • u k + (1 - θ) • u (k + 1)) (u (k + 1) - u k) (u (k + 1) - u k))).2
    have hdiag : secondVariation G (θ • u k + (1 - θ) • u (k + 1))
        (u (k + 1) - u k) (u (k + 1) - u k) ≤ B * ‖ι (u (k + 1) - u k)‖ ^ 2 := by
      simpa only [sq, mul_assoc] using hbound
    have hd1 : u₁ (k + 1) - u₁ k ∈ V₁ :=
      V₁.sub_mem (hscheme.1 (k + 1) (by omega)).1 (hscheme.1 k (by omega)).1
    have hd2 : u₂ (k + 1) - u₂ k ∈ V₂ :=
      V₂.sub_mem (hscheme.1 (k + 1) (by omega)).2 (hscheme.1 k (by omega)).2
    have hscs := norm_add_sq_le_one_add_subspaceCosine_mul (ι := ι) hd1 hd2
    have hadd : u (k + 1) - u k = (u₁ (k + 1) - u₁ k) + (u₂ (k + 1) - u₂ k) := by
      dsimp only [u]; abel
    rw [← hadd] at hscs
    have hB2 : 0 ≤ B / 2 := div_nonneg hG.B_pos.le (by norm_num)
    have hG_upper :
        (1 / 2 : ℝ) * secondVariation G (θ • u k + (1 - θ) • u (k + 1))
            (u (k + 1) - u k) (u (k + 1) - u k) ≤
          (B / 2) * (1 + γ) * (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) := by
      calc
        (1 / 2 : ℝ) * secondVariation G (θ • u k + (1 - θ) • u (k + 1))
            (u (k + 1) - u k) (u (k + 1) - u k)
            ≤ (B / 2) * ‖ι (u (k + 1) - u k)‖ ^ 2 := by linarith
        _ ≤ (B / 2) * ((1 + γ) * (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hscs hB2
        _ = (B / 2) * (1 + γ) * (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) := by
            ring
    linarith
  have hF_sum :
      (F (u (N + 1)) - F (u 0)) -
          ∑ k ∈ Finset.range (N + 1), (C2_bar ^ 2 / (2 * c_bar)) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 ≤
        ∑ k ∈ Finset.range (N + 1), fderiv ℝ F (u₁ (k + 1) + u₂ k) (u (k + 1) - u k) := by
    rw [← Finset.sum_range_sub (fun k ↦ F (u k)) (N + 1), ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k hk ↦ hF_net k hk
  have hG_sum :
      (G (u (N + 1)) - G (u 0)) -
          ∑ k ∈ Finset.range (N + 1),
            (B / 2) * (1 + γ) * (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) ≤
        ∑ k ∈ Finset.range (N + 1), ⟪g (u k), ι (u (k + 1) - u k)⟫_ℝ := by
    rw [← Finset.sum_range_sub (fun k ↦ G (u k)) (N + 1), ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k hk ↦ hG_step k hk
  have hstab_sum :
      ∑ k ∈ Finset.range (N + 1), (C2_bar ^ 2 / (2 * c_bar)) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 +
          ∑ k ∈ Finset.range (N + 1),
            (B / 2) * (1 + γ) * (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) ≤
        ((1 - γ) / (2 * caputoL1Scale α dt)) *
          ∑ k ∈ Finset.range (N + 1),
            (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hstep_k := mul_le_mul_of_nonneg_right (hstab_step k hk_le) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h1_nonneg :
        0 ≤ ((1 - γ) / caputoL1Scale α dt - B * (1 + γ)) / 2 * ‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 :=
      mul_nonneg (div_nonneg hcoef_nonneg (by norm_num)) (sq_nonneg _)
    have hlhs :
        (C2_bar ^ 2 / c_bar) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 * (1 / 2) =
          (C2_bar ^ 2 / (2 * c_bar)) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 := by ring
    have hrhs :
        ((1 - γ) / caputoL1Scale α dt - B * (1 + γ)) * ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2 * (1 / 2) =
          ((1 - γ) / caputoL1Scale α dt - B * (1 + γ)) / 2 * ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2 := by
      ring
    rw [hlhs, hrhs] at hstep_k
    have hcomb :
        (C2_bar ^ 2 / (2 * c_bar)) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 ≤
          ((1 - γ) / caputoL1Scale α dt - B * (1 + γ)) / 2 *
            (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) := by
      linarith
    have hrearr :
        ((1 - γ) / caputoL1Scale α dt - B * (1 + γ)) / 2 *
              (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) +
            (B / 2) * (1 + γ) * (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) =
          ((1 - γ) / (2 * caputoL1Scale α dt)) *
            (‖ι (u₁ (k + 1) - u₁ k)‖ ^ 2 + ‖ι (u₂ (k + 1) - u₂ k)‖ ^ 2) := by ring
    linarith
  have hsum_split :
      (∑ k ∈ Finset.range (N + 1),
          ⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι (u (k + 1) - u k)⟫_ℝ) +
        (∑ k ∈ Finset.range (N + 1), fderiv ℝ F (u₁ (k + 1) + u₂ k) (u (k + 1) - u k)) +
        (∑ k ∈ Finset.range (N + 1), ⟪g (u k), ι (u (k + 1) - u k)⟫_ℝ) = 0 := by
    simpa only [Finset.sum_add_distrib] using hsum_zero
  linarith

/-- **Section 3.3 Partially Explicit Stability Theorem (Rayleigh-quotient form)**
(`paper1.tex`, lines 405–422, `\label{eq:stab_cond}`):
on finite-dimensional subspaces `V₁, V₂ ≤ V_H` with injective pivot embedding `ι : V →L[ℝ] H`,
using `c_bar = subspaceCoercivityInf c V_H`, `C2_bar = subspaceCrossBound F V_H V₂`, and
`γ = subspaceCosine ι V₁ V₂`, if `0 < c_bar` and
`(C2_bar ^ 2 / c_bar) * subspaceRayleighSup ι V₂ ≤ (1 - γ) / α₀ - B * (1 + γ)`,
then `F (u₁ (N + 1) + u₂ (N + 1)) + G (u₁ (N + 1) + u₂ (N + 1)) ≤`
`F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0)`. -/
theorem partially_explicit_energy_stability
    {ι : V →L[ℝ] H} {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    [FiniteDimensional ℝ V₂] (hι : Function.Injective ι)
    {F : V → ℝ} {c C : V → ℝ} [hF : IsDiffusionPotential F c C]
    {G : V → ℝ} {g : V → H} {b : V → ℝ} {b_low B : ℝ}
    [hG : IsReactionPotential ι G g b b_low B]
    {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {K : ℕ} {u₁ u₂ : ℕ → V} (hscheme : IsPartiallyExplicitCaputoScheme ι V₁ V₂ F g α dt K u₁ u₂)
    {N : ℕ} (hNK : N < K)
    (hc_bar_pos : 0 < subspaceCoercivityInf c V_H)
    (hC_bdd : BddAbove ((crossVariationConst F V_H V₂) '' (V_H : Set V)))
    (hstab :
      (subspaceCrossBound F V_H V₂ ^ 2 / subspaceCoercivityInf c V_H) *
          subspaceRayleighSup ι V₂ ≤
        (1 - subspaceCosine ι V₁ V₂) / caputoL1Scale α dt -
          B * (1 + subspaceCosine ι V₁ V₂)) :
    F (u₁ (N + 1) + u₂ (N + 1)) + G (u₁ (N + 1) + u₂ (N + 1)) ≤
      F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) := by
  have hray_nn : 0 ≤ subspaceRayleighSup ι V₂ := subspaceRayleighSup_nonneg ι V₂
  have hcoef_nonneg :
      0 ≤ (1 - subspaceCosine ι V₁ V₂) / caputoL1Scale α dt -
        B * (1 + subspaceCosine ι V₁ V₂) :=
    (mul_nonneg (div_nonneg (sq_nonneg _) hc_bar_pos.le) hray_nn).trans hstab
  refine partially_explicit_energy_stability_cleared (c := c) (C := C) (b := b) (b_low := b_low)
    (B := B) hV₁ hV₂ hα0 hα1 hdt hscheme hNK hc_bar_pos
    (fun w hw ↦ subspaceCoercivityInf_le hF.lower_nonneg hw)
    (fun w hw ↦ crossVariationConst_le_subspaceCrossBound hC_bdd hw) hcoef_nonneg fun k hk ↦ ?_
  have hd2 : u₂ (k + 1) - u₂ k ∈ V₂ :=
    V₂.sub_mem (hscheme.1 (k + 1) (by omega)).2 (hscheme.1 k (by omega)).2
  have hray := norm_sq_le_subspaceRayleighSup_mul (ι := ι) hι hd2
  have hmul := mul_le_mul_of_nonneg_left hray
    (div_nonneg (sq_nonneg (subspaceCrossBound F V_H V₂)) hc_bar_pos.le)
  have hmul2 := mul_le_mul_of_nonneg_right hstab (sq_nonneg ‖ι (u₂ (k + 1) - u₂ k)‖)
  linarith

/-- **Quadratic / unit-cross-variation exactness of the paper's condition `(C̄₂ / c̄)`**:
whenever `subspaceCrossBound F V_H V₂ ≤ 1` (for example for `F(u) = (1 / 2) ‖u‖²` where `C(u) = 1`),
the paper's printed inequality `(C̄₂ / c̄) * Λ₂ ≤ (1 - γ) / α₀ - B (1 + γ)` directly implies the
sharp squared inequality `(C̄₂² / c̄) * Λ₂ ≤ (1 - γ) / α₀ - B (1 + γ)`, yielding stability. -/
theorem partially_explicit_energy_stability_of_crossBound_le_one
    {ι : V →L[ℝ] H} {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    [FiniteDimensional ℝ V₂] (hι : Function.Injective ι)
    {F : V → ℝ} {c C : V → ℝ} [hF : IsDiffusionPotential F c C]
    {G : V → ℝ} {g : V → H} {b : V → ℝ} {b_low B : ℝ}
    [hG : IsReactionPotential ι G g b b_low B]
    {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {K : ℕ} {u₁ u₂ : ℕ → V} (hscheme : IsPartiallyExplicitCaputoScheme ι V₁ V₂ F g α dt K u₁ u₂)
    {N : ℕ} (hNK : N < K)
    (hc_bar_pos : 0 < subspaceCoercivityInf c V_H)
    (hC_bdd : BddAbove ((crossVariationConst F V_H V₂) '' (V_H : Set V)))
    (hC2_le_one : subspaceCrossBound F V_H V₂ ≤ 1)
    (hstab_printed :
      (subspaceCrossBound F V_H V₂ / subspaceCoercivityInf c V_H) *
          subspaceRayleighSup ι V₂ ≤
        (1 - subspaceCosine ι V₁ V₂) / caputoL1Scale α dt -
          B * (1 + subspaceCosine ι V₁ V₂)) :
    F (u₁ (N + 1) + u₂ (N + 1)) + G (u₁ (N + 1) + u₂ (N + 1)) ≤
      F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) := by
  have hC2_nn : 0 ≤ subspaceCrossBound F V_H V₂ := subspaceCrossBound_nonneg F V_H V₂
  have hsq : subspaceCrossBound F V_H V₂ ^ 2 ≤ subspaceCrossBound F V_H V₂ := by
    nlinarith
  have hle :
      (subspaceCrossBound F V_H V₂ ^ 2 / subspaceCoercivityInf c V_H) *
          subspaceRayleighSup ι V₂ ≤
        (subspaceCrossBound F V_H V₂ / subspaceCoercivityInf c V_H) *
          subspaceRayleighSup ι V₂ :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hsq hc_bar_pos.le)
      (subspaceRayleighSup_nonneg ι V₂)
  exact partially_explicit_energy_stability (c := c) (C := C) (b := b) (b_low := b_low) (B := B)
    hV₁ hV₂ hι hα0 hα1 hdt hscheme hNK hc_bar_pos hC_bdd (hle.trans hstab_printed)

/-- **Mesh-scaling contrast-independent stability (`paper1.tex`, lines 531–534)**:
if `subspaceRayleighSup ι V₂ ≤ D * H ^ (-2)` (`D, H > 0`) and
`α₀ * ((C̄₂² / c̄) * D * H ^ (-2) + B * (1 + γ)) ≤ 1 - γ`, then the partially explicit scheme is
energy-stable with `Δt^α = O(H^2)` independent of the permeability contrast. -/
theorem partially_explicit_mesh_scaling_stability
    {ι : V →L[ℝ] H} {V_H V₁ V₂ : Submodule ℝ V} (hV₁ : V₁ ≤ V_H) (hV₂ : V₂ ≤ V_H)
    [FiniteDimensional ℝ V₂] (hι : Function.Injective ι)
    {F : V → ℝ} {c C : V → ℝ} [hF : IsDiffusionPotential F c C]
    {G : V → ℝ} {g : V → H} {b : V → ℝ} {b_low B : ℝ}
    [hG : IsReactionPotential ι G g b b_low B]
    {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {K : ℕ} {u₁ u₂ : ℕ → V} (hscheme : IsPartiallyExplicitCaputoScheme ι V₁ V₂ F g α dt K u₁ u₂)
    {N : ℕ} (hNK : N < K)
    (hc_bar_pos : 0 < subspaceCoercivityInf c V_H)
    (hC_bdd : BddAbove ((crossVariationConst F V_H V₂) '' (V_H : Set V)))
    {D H_mesh : ℝ}
    (hray : subspaceRayleighSup ι V₂ ≤ D * H_mesh ^ (-2 : ℤ))
    (hcfl : caputoL1Scale α dt *
        ((subspaceCrossBound F V_H V₂ ^ 2 / subspaceCoercivityInf c V_H) *
            (D * H_mesh ^ (-2 : ℤ)) +
          B * (1 + subspaceCosine ι V₁ V₂)) ≤
        1 - subspaceCosine ι V₁ V₂) :
    F (u₁ (N + 1) + u₂ (N + 1)) + G (u₁ (N + 1) + u₂ (N + 1)) ≤
      F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) := by
  have hscale_pos : 0 < caputoL1Scale α dt := caputoL1Scale_pos (by linarith) hdt
  have hstep1 :
      (subspaceCrossBound F V_H V₂ ^ 2 / subspaceCoercivityInf c V_H) *
          subspaceRayleighSup ι V₂ ≤
        (subspaceCrossBound F V_H V₂ ^ 2 / subspaceCoercivityInf c V_H) * (D * H_mesh ^ (-2 : ℤ)) :=
    mul_le_mul_of_nonneg_left hray (div_nonneg (sq_nonneg _) hc_bar_pos.le)
  have hstep2 :
      (subspaceCrossBound F V_H V₂ ^ 2 / subspaceCoercivityInf c V_H) * (D * H_mesh ^ (-2 : ℤ)) ≤
        (1 - subspaceCosine ι V₁ V₂) / caputoL1Scale α dt -
          B * (1 + subspaceCosine ι V₁ V₂) := by
    have hcfl' :
        ((subspaceCrossBound F V_H V₂ ^ 2 / subspaceCoercivityInf c V_H) *
            (D * H_mesh ^ (-2 : ℤ)) +
          B * (1 + subspaceCosine ι V₁ V₂)) * caputoL1Scale α dt ≤
          1 - subspaceCosine ι V₁ V₂ := by
      simpa only [mul_comm (caputoL1Scale α dt) _] using hcfl
    have hdiv := (le_div_iff₀ hscale_pos).mpr hcfl'
    linarith
  exact partially_explicit_energy_stability (c := c) (C := C) (b := b) (b_low := b_low) (B := B)
    hV₁ hV₂ hι hα0 hα1 hdt hscheme hNK hc_bar_pos hC_bdd (hstep1.trans hstep2)

end PartiallyExplicit

end Papers.arxiv_2110_13248
