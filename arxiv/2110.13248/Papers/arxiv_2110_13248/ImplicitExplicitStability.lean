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

public import PaperLib.NumericalAnalysis.CaputoDifference.L1Coercivity
public import Papers.arxiv_2110_13248.VariationalPotentials

/-!
# Implicit and Explicit L1 Caputo Time-Fractional Stability

This module formalizes Lemma 2.1 (the Gelfand-triple L1 Caputo memory coercivity bound), the
discrete implicit backward-Euler L1 Caputo scheme (Section 3.1) and its unconditional energy
stability theorem, and the discrete explicit L1 Caputo scheme (Section 3.2) and its conditional
energy stability theorem (`arXiv:2110.13248v1`).

## Main declarations

- `l1CaputoMemoryInner_ge`: Lemma 2.1 (`\label{lem1}`) in Gelfand-triple `ι : V →L[ℝ] H` form.
- `IsImplicitCaputoScheme`: variational equation `(\ref{ImplicitSys})` on `V_H ≤ V`.
- `implicit_energy_stability`: Section 3.1 stability theorem showing
  `F(u(N + 1)) + G(u(N + 1)) ≤ F(u 0) + G(u 0)` whenever `α₀ ≤ 1 / b_low`.
- `IsExplicitCaputoScheme`: variational equation `(\ref{ExplicitSys})` on `V_H ≤ V`.
- `explicit_energy_stability_cleared`, `explicit_energy_stability`: Section 3.2 stability theorem
  in cleared-denominator and Rayleigh-quotient forms.

## Source correspondence

- Section 2 (`paper1.tex`, lines 194–228, 254–292): L1 Caputo
  time discretization `α₀ = Γ(2 - α) (Δt)^α`, `b_k = (k + 1)^{1-α} - k^{1-α}`, and Lemma
  `\label{lem1}`.
- Section 3.1 (`paper1.tex`, lines 295–346): implicit scheme
  `\label{ImplicitSys}` and its energy stability theorem.
- Section 3.2 (`paper1.tex`, lines 348–389): explicit scheme
  `\label{ExplicitSys}` and its energy stability theorem.

## Formalization notes

In the proof of Section 3.2 (`paper1.tex`, line 385), the final display line prints `+ G(u^0)`
instead of `- G(u^0)` due to a sign slip when combining `- F(u^0) - G(u^0)`. Both the Section 3.2
theorem statement (`paper1.tex`, line 357) and the proof's conclusion (`paper1.tex`, line 388)
have the true inequality `F(u^{N+1}) + G(u^{N+1}) ≤ F(u^0) + G(u^0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open NumericalAnalysis.CaputoL1
open scoped InnerProductSpace

section GelfandCaputoLemma

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Paper Lemma 2.1 (`\label{lem1}`)** in Gelfand-triple pivot form: for `α ∈ (0, 1)` and
`u : ℕ → V`,
`(1 / 2) ∑_{k=0}^N ‖ι (u (k + 1) - u k)‖² ≤`
`∑_{k=0}^N ∑_{j=0}^k b_{k-j} ⟪ι(u(j+1) - u j), ι(u(k+1) - u k)⟫`. -/
theorem l1CaputoMemoryInner_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ι : V →L[ℝ] H) (u : ℕ → V) (N : ℕ) :
    (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), ‖ι (u (k + 1) - u k)‖ ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
        caputoL1Weight α (k - j) * ⟪ι (u (j + 1) - u j), ι (u (k + 1) - u k)⟫_ℝ := by
  simpa only [Function.comp_apply, map_sub] using
    half_sum_norm_sub_sq_le_sum_caputoL1Weight_inner hα0 hα1 (fun j ↦ ι (u j)) N

/-- Scaled Gelfand-triple L1 Caputo difference memory coercivity:
`(1 / (2 * α₀)) ∑_{k=0}^N ‖ι (u (k + 1) - u k)‖² ≤`
`∑_{k=0}^N ⟪caputoL1Diff α dt (ι ∘ u) k, ι (u (k + 1) - u k)⟫`. -/
theorem l1CaputoDiff_inner_ge {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    (ι : V →L[ℝ] H) (u : ℕ → V) (N : ℕ) :
    (1 / (2 * caputoL1Scale α dt)) * ∑ k ∈ Finset.range (N + 1), ‖ι (u (k + 1) - u k)‖ ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1),
        ⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι (u (k + 1) - u k)⟫_ℝ := by
  simpa only [Function.comp_apply, map_sub] using
    sum_inner_caputoL1Diff_ge hα0 hα1 hdt (fun j ↦ ι (u j)) N

end GelfandCaputoLemma

/-! ### 1. Implicit Scheme (Section 3.1) -/

section ImplicitScheme

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Implicit L1 Caputo scheme** (`\label{ImplicitSys}`, `paper1.tex`, lines 299–303):
a discrete sequence `u : ℕ → V` satisfies `u k ∈ V_H` for `0 ≤ k ≤ K` and solves the weak
variational equation
`⟪δ_t^α (ι ∘ u)^{k+1}, ι v⟫_ℝ + DF(u^{k+1})(v) + ⟪g(u^{k+1}), ι v⟫_ℝ = 0`
for every `0 ≤ k ≤ K - 1` and every test function `v ∈ V_H`. -/
def IsImplicitCaputoScheme (ι : V →L[ℝ] H) (V_H : Submodule ℝ V)
    (F : V → ℝ) (g : V → H) (α dt : ℝ) (K : ℕ) (u : ℕ → V) : Prop :=
  (∀ k ≤ K, u k ∈ V_H) ∧
    ∀ k < K, ∀ v ∈ V_H,
      ⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι v⟫_ℝ +
        fderiv ℝ F (u (k + 1)) v + ⟪g (u (k + 1)), ι v⟫_ℝ = 0

lemma isImplicitCaputoScheme_def (ι : V →L[ℝ] H) (V_H : Submodule ℝ V)
    (F : V → ℝ) (g : V → H) (α dt : ℝ) (K : ℕ) (u : ℕ → V) :
    IsImplicitCaputoScheme ι V_H F g α dt K u =
      ((∀ k ≤ K, u k ∈ V_H) ∧
        ∀ k < K, ∀ v ∈ V_H,
          ⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι v⟫_ℝ +
            fderiv ℝ F (u (k + 1)) v + ⟪g (u (k + 1)), ι v⟫_ℝ = 0) := by
  rfl

/-- **Section 3.1 Stability Theorem (`paper1.tex`, lines 305–310)**: if `0 < α < 1`, `0 < dt`,
`F` satisfies `IsDiffusionPotential F c C`, `G` satisfies `IsReactionPotential ι G g b b_low B`,
and the time-step scaling `α₀ = Γ(2 - α) (Δt)^α` obeys `α₀ ≤ 1 / b_low`, then any solution `u` of
the implicit L1 Caputo scheme (`\label{ImplicitSys}`) satisfies
`F(u^{N+1}) + G(u^{N+1}) ≤ F(u^0) + G(u^0)` for every `N < K`. -/
theorem implicit_energy_stability
    {ι : V →L[ℝ] H} {V_H : Submodule ℝ V}
    {F : V → ℝ} {c C : V → ℝ} [hF : IsDiffusionPotential F c C]
    {G : V → ℝ} {g : V → H} {b : V → ℝ} {b_low B : ℝ}
    [hG : IsReactionPotential ι G g b b_low B]
    {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {K : ℕ} {u : ℕ → V} (hscheme : IsImplicitCaputoScheme ι V_H F g α dt K u)
    {N : ℕ} (hNK : N < K)
    (hstep : caputoL1Scale α dt ≤ 1 / b_low) :
    F (u (N + 1)) + G (u (N + 1)) ≤ F (u 0) + G (u 0) := by
  have hscale_pos : 0 < caputoL1Scale α dt := caputoL1Scale_pos (by linarith) hdt
  have htest : ∀ k ∈ Finset.range (N + 1),
      ⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι (u (k + 1) - u k)⟫_ℝ +
        fderiv ℝ F (u (k + 1)) (u (k + 1) - u k) +
        ⟪g (u (k + 1)), ι (u (k + 1) - u k)⟫_ℝ = 0 := by
    intro k hk
    have hk_lt : k < K := (Finset.mem_range.mp hk).trans_le hNK
    exact hscheme.2 k hk_lt (u (k + 1) - u k)
      (V_H.sub_mem (hscheme.1 (k + 1) (by omega)) (hscheme.1 k (by omega)))
  have hsum_zero :
      ∑ k ∈ Finset.range (N + 1),
        (⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι (u (k + 1) - u k)⟫_ℝ +
          fderiv ℝ F (u (k + 1)) (u (k + 1) - u k) +
          ⟪g (u (k + 1)), ι (u (k + 1) - u k)⟫_ℝ) = 0 :=
    Finset.sum_eq_zero htest
  have hF_step : ∀ k : ℕ,
      F (u (k + 1)) - F (u k) ≤ fderiv ℝ F (u (k + 1)) (u (k + 1) - u k) := fun k ↦ by
    obtain ⟨θ, -, hEq⟩ := exists_mem_Icc_taylor_backward hF.contDiff (u k) (u (k + 1))
    have hpos2 : 0 ≤ secondVariation F (θ • u k + (1 - θ) • u (k + 1))
        (u (k + 1) - u k) (u (k + 1) - u k) :=
      hF.secondVariation_self_nonneg _ _
    linarith
  have hG_step : ∀ k : ℕ,
      G (u (k + 1)) - G (u k) - (b_low / 2) * ‖ι (u (k + 1) - u k)‖ ^ 2 ≤
        ⟪g (u (k + 1)), ι (u (k + 1) - u k)⟫_ℝ := fun k ↦ by
    obtain ⟨θ, -, hEq⟩ := exists_mem_Icc_inner_taylor_backward
      (ι := ι) (G := G) (g := g) b b_low B (u k) (u (k + 1))
    have hlow := secondVariation_neg_b_low (ι := ι) (G := G) g b (b_low := b_low) B
      (θ • u k + (1 - θ) • u (k + 1)) (u (k + 1) - u k)
    linarith
  have hmem := l1CaputoDiff_inner_ge hα0 hα1 hdt ι u N
  have hF_sum : F (u (N + 1)) - F (u 0) ≤
      ∑ k ∈ Finset.range (N + 1), fderiv ℝ F (u (k + 1)) (u (k + 1) - u k) := by
    rw [← Finset.sum_range_sub (fun k ↦ F (u k)) (N + 1)]
    exact Finset.sum_le_sum fun k _ ↦ hF_step k
  have hG_sum :
      (G (u (N + 1)) - G (u 0)) -
          (b_low / 2) * ∑ k ∈ Finset.range (N + 1), ‖ι (u (k + 1) - u k)‖ ^ 2 ≤
        ∑ k ∈ Finset.range (N + 1), ⟪g (u (k + 1)), ι (u (k + 1) - u k)⟫_ℝ := by
    rw [← Finset.sum_range_sub (fun k ↦ G (u k)) (N + 1), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ ↦ hG_step k
  have hsum_split :
      (∑ k ∈ Finset.range (N + 1),
          ⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι (u (k + 1) - u k)⟫_ℝ) +
        (∑ k ∈ Finset.range (N + 1), fderiv ℝ F (u (k + 1)) (u (k + 1) - u k)) +
        (∑ k ∈ Finset.range (N + 1), ⟪g (u (k + 1)), ι (u (k + 1) - u k)⟫_ℝ) = 0 := by
    simpa only [Finset.sum_add_distrib] using hsum_zero
  have hcoef : 0 ≤ 1 / (2 * caputoL1Scale α dt) - b_low / 2 := by
    have hinv : b_low ≤ 1 / caputoL1Scale α dt := (le_div_iff₀ hscale_pos).mpr <| by
      simpa only [mul_comm] using (le_div_iff₀ hG.b_low_pos).mp hstep
    have hinv2 : b_low / 2 ≤ (1 / caputoL1Scale α dt) / 2 :=
      div_le_div_of_nonneg_right hinv (by norm_num)
    have heq : (1 / caputoL1Scale α dt) / 2 = 1 / (2 * caputoL1Scale α dt) := by ring
    linarith
  have hnorm_nonneg : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖ι (u (k + 1) - u k)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiss :
      0 ≤ (1 / (2 * caputoL1Scale α dt) - b_low / 2) *
        ∑ k ∈ Finset.range (N + 1), ‖ι (u (k + 1) - u k)‖ ^ 2 :=
    mul_nonneg hcoef hnorm_nonneg
  linarith

end ImplicitScheme

/-! ### 2. Explicit Scheme (Section 3.2) -/

section ExplicitScheme

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Explicit L1 Caputo scheme** (`\label{ExplicitSys}`, `paper1.tex`, lines 350–354):
a discrete sequence `u : ℕ → V` satisfies `u k ∈ V_H` for `0 ≤ k ≤ K` and solves the weak
variational equation
`⟪δ_t^α (ι ∘ u)^{k+1}, ι v⟫_ℝ + DF(u^k)(v) + ⟪g(u^k), ι v⟫_ℝ = 0`
for every `0 ≤ k ≤ K - 1` and every test function `v ∈ V_H`. -/
def IsExplicitCaputoScheme (ι : V →L[ℝ] H) (V_H : Submodule ℝ V)
    (F : V → ℝ) (g : V → H) (α dt : ℝ) (K : ℕ) (u : ℕ → V) : Prop :=
  (∀ k ≤ K, u k ∈ V_H) ∧
    ∀ k < K, ∀ v ∈ V_H,
      ⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι v⟫_ℝ +
        fderiv ℝ F (u k) v + ⟪g (u k), ι v⟫_ℝ = 0

lemma isExplicitCaputoScheme_def (ι : V →L[ℝ] H) (V_H : Submodule ℝ V)
    (F : V → ℝ) (g : V → H) (α dt : ℝ) (K : ℕ) (u : ℕ → V) :
    IsExplicitCaputoScheme ι V_H F g α dt K u =
      ((∀ k ≤ K, u k ∈ V_H) ∧
        ∀ k < K, ∀ v ∈ V_H,
          ⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι v⟫_ℝ +
            fderiv ℝ F (u k) v + ⟪g (u k), ι v⟫_ℝ = 0) := by
  rfl

/-- **Section 3.2 Stability Theorem (cleared-denominator form)** (`paper1.tex`, lines 355–359):
for `0 < α < 1`, `0 < dt`, `IsDiffusionPotential F c C`, `IsReactionPotential ι G g b b_low B`,
and any solution `u` of the explicit L1 Caputo scheme (`\label{ExplicitSys}`), if at every
step `0 ≤ k ≤ N` and every segment point `ξ = (1 - λ) • u^{k+1} + λ • u^k` (`λ ∈ [0, 1]`),
`α₀ * (C(ξ) * ‖u^{k+1} - u^k‖_V² + B * ‖ι (u^{k+1} - u^k)‖_H²) ≤ ‖ι (u^{k+1} - u^k)‖_H²`,
then `F(u^{N+1}) + G(u^{N+1}) ≤ F(u^0) + G(u^0)`. -/
theorem explicit_energy_stability_cleared
    {ι : V →L[ℝ] H} {V_H : Submodule ℝ V}
    {F : V → ℝ} {c C : V → ℝ} [hF : IsDiffusionPotential F c C]
    {G : V → ℝ} {g : V → H} {b : V → ℝ} {b_low B : ℝ}
    [hG : IsReactionPotential ι G g b b_low B]
    {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {K : ℕ} {u : ℕ → V} (hscheme : IsExplicitCaputoScheme ι V_H F g α dt K u)
    {N : ℕ} (hNK : N < K)
    (hcfl : ∀ k ≤ N, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      caputoL1Scale α dt *
        (C ((1 - lam) • u (k + 1) + lam • u k) * ‖u (k + 1) - u k‖ ^ 2 +
          B * ‖ι (u (k + 1) - u k)‖ ^ 2) ≤ ‖ι (u (k + 1) - u k)‖ ^ 2) :
    F (u (N + 1)) + G (u (N + 1)) ≤ F (u 0) + G (u 0) := by
  have hscale_pos : 0 < caputoL1Scale α dt := caputoL1Scale_pos (by linarith) hdt
  have htest : ∀ k ∈ Finset.range (N + 1),
      ⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι (u (k + 1) - u k)⟫_ℝ +
        fderiv ℝ F (u k) (u (k + 1) - u k) + ⟪g (u k), ι (u (k + 1) - u k)⟫_ℝ = 0 := by
    intro k hk
    have hk_lt : k < K := (Finset.mem_range.mp hk).trans_le hNK
    exact hscheme.2 k hk_lt (u (k + 1) - u k)
      (V_H.sub_mem (hscheme.1 (k + 1) (by omega)) (hscheme.1 k (by omega)))
  have hsum_zero :
      ∑ k ∈ Finset.range (N + 1),
        (⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι (u (k + 1) - u k)⟫_ℝ +
          fderiv ℝ F (u k) (u (k + 1) - u k) + ⟪g (u k), ι (u (k + 1) - u k)⟫_ℝ) = 0 :=
    Finset.sum_eq_zero htest
  have hF_step : ∀ k : ℕ,
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        (F (u (k + 1)) - F (u k)) -
            (1 / 2 : ℝ) * C (θ • u k + (1 - θ) • u (k + 1)) * ‖u (k + 1) - u k‖ ^ 2 ≤
          fderiv ℝ F (u k) (u (k + 1) - u k) := fun k ↦ by
    obtain ⟨θ, hθ, hEq⟩ := exists_mem_Icc_taylor_forward hF.contDiff (u k) (u (k + 1))
    have hupper := hF.secondVariation_self_le (θ • u k + (1 - θ) • u (k + 1)) (u (k + 1) - u k)
    refine ⟨θ, hθ, ?_⟩
    linarith
  have hG_step : ∀ k ∈ Finset.range (N + 1),
      (G (u (k + 1)) - G (u k)) - (B / 2) * ‖ι (u (k + 1) - u k)‖ ^ 2 ≤
        ⟪g (u k), ι (u (k + 1) - u k)⟫_ℝ := fun k _ ↦ by
    obtain ⟨θ, -, hEq⟩ := exists_mem_Icc_inner_taylor_forward
      (ι := ι) (G := G) (g := g) b b_low B (u k) (u (k + 1))
    have hbound := (abs_le.mp (hG.secondVariation_bounded
      (θ • u k + (1 - θ) • u (k + 1)) (u (k + 1) - u k) (u (k + 1) - u k))).2
    have hdiag : secondVariation G (θ • u k + (1 - θ) • u (k + 1))
        (u (k + 1) - u k) (u (k + 1) - u k) ≤ B * ‖ι (u (k + 1) - u k)‖ ^ 2 := by
      simpa only [sq, mul_assoc] using hbound
    linarith
  choose θF hθF hF_bound using hF_step
  have hF_sum :
      (F (u (N + 1)) - F (u 0)) -
          ∑ k ∈ Finset.range (N + 1),
            (1 / 2 : ℝ) * C (θF k • u k + (1 - θF k) • u (k + 1)) *
              ‖u (k + 1) - u k‖ ^ 2 ≤
        ∑ k ∈ Finset.range (N + 1), fderiv ℝ F (u k) (u (k + 1) - u k) := by
    rw [← Finset.sum_range_sub (fun k ↦ F (u k)) (N + 1), ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ ↦ hF_bound k
  have hG_sum :
      (G (u (N + 1)) - G (u 0)) -
          ∑ k ∈ Finset.range (N + 1), (B / 2) * ‖ι (u (k + 1) - u k)‖ ^ 2 ≤
        ∑ k ∈ Finset.range (N + 1), ⟪g (u k), ι (u (k + 1) - u k)⟫_ℝ := by
    rw [← Finset.sum_range_sub (fun k ↦ G (u k)) (N + 1), ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k hk ↦ hG_step k hk
  have hmem := l1CaputoDiff_inner_ge hα0 hα1 hdt ι u N
  have hcfl_sum :
      ∑ k ∈ Finset.range (N + 1),
          (1 / 2 : ℝ) * C (θF k • u k + (1 - θF k) • u (k + 1)) * ‖u (k + 1) - u k‖ ^ 2 +
        ∑ k ∈ Finset.range (N + 1), (B / 2) * ‖ι (u (k + 1) - u k)‖ ^ 2 ≤
      (1 / (2 * caputoL1Scale α dt)) * ∑ k ∈ Finset.range (N + 1), ‖ι (u (k + 1) - u k)‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcfl_k := hcfl k hk_le (θF k) (hθF k)
    have hseg : (1 - θF k) • u (k + 1) + θF k • u k =
        θF k • u k + (1 - θF k) • u (k + 1) := add_comm _ _
    rw [hseg] at hcfl_k
    have hdiv' : (caputoL1Scale α dt *
        (C (θF k • u k + (1 - θF k) • u (k + 1)) * ‖u (k + 1) - u k‖ ^ 2 +
          B * ‖ι (u (k + 1) - u k)‖ ^ 2)) / (2 * caputoL1Scale α dt) ≤
        ‖ι (u (k + 1) - u k)‖ ^ 2 / (2 * caputoL1Scale α dt) :=
      div_le_div_of_nonneg_right hcfl_k (by positivity)
    have hlhs : (caputoL1Scale α dt *
        (C (θF k • u k + (1 - θF k) • u (k + 1)) * ‖u (k + 1) - u k‖ ^ 2 +
          B * ‖ι (u (k + 1) - u k)‖ ^ 2)) / (2 * caputoL1Scale α dt) =
        (1 / 2 : ℝ) * C (θF k • u k + (1 - θF k) • u (k + 1)) * ‖u (k + 1) - u k‖ ^ 2 +
          (B / 2) * ‖ι (u (k + 1) - u k)‖ ^ 2 := by
      field_simp [hscale_pos.ne']
    have hrhs : ‖ι (u (k + 1) - u k)‖ ^ 2 / (2 * caputoL1Scale α dt) =
        (1 / (2 * caputoL1Scale α dt)) * ‖ι (u (k + 1) - u k)‖ ^ 2 := by
      ring
    rwa [hlhs, hrhs] at hdiv'
  have hsum_split :
      (∑ k ∈ Finset.range (N + 1),
          ⟪caputoL1Diff α dt (fun j ↦ ι (u j)) k, ι (u (k + 1) - u k)⟫_ℝ) +
        (∑ k ∈ Finset.range (N + 1), fderiv ℝ F (u k) (u (k + 1) - u k)) +
        (∑ k ∈ Finset.range (N + 1), ⟪g (u k), ι (u (k + 1) - u k)⟫_ℝ) = 0 := by
    simpa only [Finset.sum_add_distrib] using hsum_zero
  linarith

/-- **Section 3.2 Stability Theorem (Rayleigh-quotient form)** (`paper1.tex`, lines 355–359):
for `0 < α < 1`, `0 < dt`, `IsDiffusionPotential F c C`, `IsReactionPotential ι G g b b_low B`,
if `ι (u (k + 1) - u k) ≠ 0` (when `u (k + 1) = u k` the step vanishes automatically) implies
`α₀ * (C ξ * ‖u (k + 1) - u k‖² / ‖ι (u (k + 1) - u k)‖² + B) ≤ 1` for all `0 ≤ k ≤ N` and
`ξ = (1 - λ) • u (k + 1) + λ • u k` (`λ ∈ [0, 1]`), and `ι` is injective on `V_H`, then
`F (u (N + 1)) + G (u (N + 1)) ≤ F (u 0) + G (u 0)`. -/
theorem explicit_energy_stability
    {ι : V →L[ℝ] H} {V_H : Submodule ℝ V}
    {F : V → ℝ} {c C : V → ℝ} [hF : IsDiffusionPotential F c C]
    {G : V → ℝ} {g : V → H} {b : V → ℝ} {b_low B : ℝ}
    [hG : IsReactionPotential ι G g b b_low B]
    {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {K : ℕ} {u : ℕ → V} (hscheme : IsExplicitCaputoScheme ι V_H F g α dt K u)
    {N : ℕ} (hNK : N < K)
    (hι_inj : ∀ v ∈ V_H, ι v = 0 → v = 0)
    (hcfl : ∀ k ≤ N, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ι (u (k + 1) - u k) ≠ 0 →
        caputoL1Scale α dt *
          (C ((1 - lam) • u (k + 1) + lam • u k) * ‖u (k + 1) - u k‖ ^ 2 /
            ‖ι (u (k + 1) - u k)‖ ^ 2 + B) ≤ 1) :
    F (u (N + 1)) + G (u (N + 1)) ≤ F (u 0) + G (u 0) := by
  refine explicit_energy_stability_cleared (c := c) (C := C) (b := b) (b_low := b_low) (B := B)
    hα0 hα1 hdt hscheme hNK fun k hk lam hlam ↦ ?_
  by_cases h0 : ι (u (k + 1) - u k) = 0
  · have hmem_diff : u (k + 1) - u k ∈ V_H :=
      V_H.sub_mem (hscheme.1 (k + 1) (by omega)) (hscheme.1 k (by omega))
    have hu_diff0 : u (k + 1) - u k = 0 := hι_inj (u (k + 1) - u k) hmem_diff h0
    simp [hu_diff0]
  · have hnorm_pos : 0 < ‖ι (u (k + 1) - u k)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hmul := mul_le_mul_of_nonneg_right (hcfl k hk lam hlam h0) hnorm_pos.le
    rw [one_mul] at hmul
    have heq : caputoL1Scale α dt *
        (C ((1 - lam) • u (k + 1) + lam • u k) * ‖u (k + 1) - u k‖ ^ 2 /
          ‖ι (u (k + 1) - u k)‖ ^ 2 + B) * ‖ι (u (k + 1) - u k)‖ ^ 2 =
        caputoL1Scale α dt *
          (C ((1 - lam) • u (k + 1) + lam • u k) * ‖u (k + 1) - u k‖ ^ 2 +
            B * ‖ι (u (k + 1) - u k)‖ ^ 2) := by
      field_simp [hnorm_pos.ne']
    rwa [heq] at hmul

end ExplicitScheme

end Papers.arxiv_2110_13248
