module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav, "Hemivariational Inequalities on
Graphs", arXiv:2106.05136 (v1), https://arxiv.org/abs/2106.05136. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_05136.MultivaluedOperators
public import Papers.arxiv_2106_05136.WeightedGraphSobolev

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Nonconvex Sum Functionals and Discrete Aubin–Clarke Theorem on Graphs

This module formalizes Section 3 ("Nonconvex sum functionals on graphs", Propositions 3.1 and 3.2,
and the Clarke regularity remark) of Nouhayla Ait Oussaid, Khalid Akhlil, Sultana Ben Aadi,
Mourad El Ouali, and Anand Srivastav, *Hemivariational Inequalities on Graphs*
(`arXiv:2106.05136v1`, lines 295–411).

## Main declarations

- `Papers.arxiv_2106_05136.HasSublinearClarkeGrowth`: hypothesis $\mathsf{H}(\mathsf{j})$ for
  locally Lipschitz $\mathsf{j} : \mathbb{R} \to \mathbb{R}$ with linear subdifferential growth.
- `Papers.arxiv_2106_05136.sumFunctional`: superpotential
  $\mathsf{J}(\varphi) = \sum_{\mathsf{v} \in \mathsf{V}}
  \mu(\mathsf{v})\,\mathsf{j}(\varphi(\mathsf{v}))$ on $\ell^2(\mathsf{V}, \mu)$.
- `Papers.arxiv_2106_05136.summable_sumFunctional`,
  `Papers.arxiv_2106_05136.locallyLipschitz_sumFunctional`,
  `Papers.arxiv_2106_05136.clarkeDirDeriv_sumFunctional_le`,
  `Papers.arxiv_2106_05136.clarkeSubdiff_sumFunctional_subset`: discrete Aubin–Clarke theorem
  (Proposition 3.1, ``, ``).
- `Papers.arxiv_2106_05136.isClarkeRegular_sumFunctional_of_isClarkeRegular`,
  `Papers.arxiv_2106_05136.clarkeDirDeriv_sumFunctional_eq_of_isClarkeRegular_neg`: Clarke
  regularity and equality in `\eqref{eqj0}` (lines 363–380).
- `Papers.arxiv_2106_05136.alphaJ`,
  `Papers.arxiv_2106_05136.clarkeDirDeriv_sumFunctional_le_alphaJ`,
  `Papers.arxiv_2106_05136.norm_le_alphaJ_of_mem_clarkeSubdiff`: quantitative growth bounds
  (Proposition 3.2, ``).

## Source correspondence

- Section 3 (`main.tex`, lines 300–311): `HasSublinearClarkeGrowth` ($\mathsf{H}(\mathsf{j})$)
  and `sumFunctional` ($\mathsf{J}$).
- Proposition 3.1 (`main.tex`, lines 314–361, ``, ``):
  `summable_sumFunctional`, `locallyLipschitz_sumFunctional`,
  `clarkeDirDeriv_sumFunctional_le`, `clarkeSubdiff_sumFunctional_subset`.
- Regularity remark (`main.tex`, lines 363–380):
  `isClarkeRegular_sumFunctional_of_isClarkeRegular`,
  `clarkeDirDeriv_sumFunctional_eq_of_isClarkeRegular_neg`.
- Proposition 3.2 (`main.tex`, lines 382–411, ``): `alphaJ`,
  `clarkeDirDeriv_sumFunctional_le_alphaJ`, `norm_le_alphaJ_of_mem_clarkeSubdiff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2106_05136

/-! ### Hypothesis `H(j)` and scalar Lebourg bounds -/

section ScalarGrowth

/-- Hypothesis `H(j)` (lines 300–306): `j : ℝ → ℝ` is locally Lipschitz and there exists
`α_j > 0` such that `|z| ≤ α_j * (1 + |s|)` for every `s : ℝ` and every `z ∈ ∂j(s)` (identified
with `ζ 1` for `ζ ∈ TauCeti.clarkeSubdiff j s`). -/
@[expose] def HasSublinearClarkeGrowth (j : ℝ → ℝ) (α_j : ℝ) : Prop :=
  0 < α_j ∧ LocallyLipschitz j ∧
    ∀ s : ℝ, ∀ ζ ∈ TauCeti.clarkeSubdiff j s, |ζ 1| ≤ α_j * (1 + |s|)

/-- Definitional unfolding of `HasSublinearClarkeGrowth`. -/
theorem hasSublinearClarkeGrowth_def (j : ℝ → ℝ) (α_j : ℝ) :
    HasSublinearClarkeGrowth j α_j ↔
      0 < α_j ∧ LocallyLipschitz j ∧
        ∀ s : ℝ, ∀ ζ ∈ TauCeti.clarkeSubdiff j s, |ζ 1| ≤ α_j * (1 + |s|) := Iff.rfl

/-- Negating a function preserves `HasSublinearClarkeGrowth` with the same constant `α_j`. -/
theorem hasSublinearClarkeGrowth_neg {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) : HasSublinearClarkeGrowth (-j) α_j := by
  refine ⟨hj.1, fun x ↦ ?_, fun s ζ hζ ↦ ?_⟩
  · obtain ⟨K, U, hU, hlip⟩ := hj.2.1 x
    exact ⟨K, U, hU, fun a ha b hb ↦ by simpa [edist_neg_neg] using hlip ha hb⟩
  · rw [TauCeti.clarkeSubdiff_neg, Set.mem_neg] at hζ
    simpa [abs_neg] using hj.2.2 s (-ζ) hζ

/-- Lebourg mean-value difference bound under `HasSublinearClarkeGrowth j α_j`:
`|j s₁ - j s₂| ≤ α_j * (1 + |s₁| + |s₂|) * |s₁ - s₂|`. -/
theorem abs_sub_le_of_hasSublinearClarkeGrowth {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (s₁ s₂ : ℝ) :
    |j s₁ - j s₂| ≤ α_j * (1 + |s₁| + |s₂|) * |s₁ - s₂| := by
  rcases eq_or_ne s₁ s₂ with rfl | hne
  · simp
  · obtain ⟨τ, hτ, ζ, hζ, heq⟩ :=
      TauCeti.lebourg_mvt isOpen_univ hj.2.1.locallyLipschitzOn (subset_univ _) hne
    have hdiff : j s₁ - j s₂ = -(ζ 1 * (s₂ - s₁)) := by
      have hlin : ζ (s₂ - s₁) = (s₂ - s₁) * ζ 1 := by
        simpa [smul_eq_mul] using ζ.map_smul (s₂ - s₁) (1 : ℝ)
      linarith
    have hu_abs : |s₁ + τ • (s₂ - s₁)| ≤ |s₁| + |s₂| := by
      have hconv : s₁ + τ • (s₂ - s₁) = (1 - τ) * s₁ + τ * s₂ := by
        rw [smul_eq_mul]; ring
      rw [hconv]
      calc |(1 - τ) * s₁ + τ * s₂|
          ≤ |(1 - τ) * s₁| + |τ * s₂| := abs_add_le _ _
        _ = (1 - τ) * |s₁| + τ * |s₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ.2.le), abs_of_nonneg hτ.1.le]
        _ ≤ 1 * |s₁| + 1 * |s₂| := by
            gcongr <;> linarith [hτ.1, hτ.2]
        _ = |s₁| + |s₂| := by ring
    have hζ_bd : |ζ 1| ≤ α_j * (1 + |s₁| + |s₂|) :=
      (hj.2.2 _ ζ hζ).trans (mul_le_mul_of_nonneg_left (by linarith) hj.1.le)
    rw [hdiff, abs_neg, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hζ_bd (abs_nonneg _)

/-- Pointwise growth bound `|j s| ≤ |j 0| + α_j * (1 + |s|) * |s|` under
`HasSublinearClarkeGrowth`. -/
theorem abs_apply_le_of_hasSublinearClarkeGrowth {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (s : ℝ) :
    |j s| ≤ |j 0| + α_j * (1 + |s|) * |s| := by
  have h0 := abs_sub_le_of_hasSublinearClarkeGrowth hj s 0
  simp only [abs_zero, add_zero, sub_zero] at h0
  linarith [abs_sub_abs_le_abs_sub (j s) (j 0)]

/-- Clarke directional derivative bound `|j°(s; d)| ≤ α_j * (1 + |s|) * |d|` under
`HasSublinearClarkeGrowth`. -/
theorem abs_clarkeDirDeriv_le_of_hasSublinearClarkeGrowth {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (s d : ℝ) :
    |TauCeti.clarkeDirDeriv j s d| ≤ α_j * (1 + |s|) * |d| := by
  obtain ⟨ζ, hζ, hζ_eq⟩ :=
    TauCeti.exists_mem_clarkeSubdiff_apply_eq isOpen_univ hj.2.1.locallyLipschitzOn (mem_univ s) d
  have hlin : ζ d = d * ζ 1 := by simpa [smul_eq_mul] using ζ.map_smul d (1 : ℝ)
  rw [← hζ_eq, hlin, abs_mul, mul_comm |d|]
  exact mul_le_mul_of_nonneg_right (hj.2.2 s ζ hζ) (abs_nonneg d)

end ScalarGrowth

/-! ### Superpotential `J` and Discrete Aubin–Clarke Theorem (Proposition 3.1) -/

section SumFunctional

variable {V : Type*}

/-- Nonconvex sum superpotential `J(φ) = ∑' v, μ(v) * j(φ(v))` on `ℓ^2(V, μ)` (line 310). -/
@[expose] def sumFunctional (G : WeightedDigraph V) (j : ℝ → ℝ) (φ : VertexL2 G) : ℝ :=
  ∑' v : V, G.μ v * j (φ v)

/-- Definitional formula for `sumFunctional`. -/
theorem sumFunctional_def (G : WeightedDigraph V) (j : ℝ → ℝ) (φ : VertexL2 G) :
    sumFunctional G j φ = ∑' v : V, G.μ v * j (φ v) := rfl

private def absVertexL2 (G : WeightedDigraph V) (f : VertexL2 G) : VertexL2 G :=
  weightedL2OfFun G.μ_pos (fun v ↦ |f v|)
    ((weightedL2_summable_sq f).congr fun v ↦ by rw [sq_abs])

private theorem norm_absVertexL2 (G : WeightedDigraph V) (f : VertexL2 G) :
    ‖absVertexL2 G f‖ = ‖f‖ := by
  have hsq : ‖absVertexL2 G f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [weightedL2_norm_sq_eq, weightedL2_norm_sq_eq]
    congr 1; ext v; simp [absVertexL2, sq_abs]
  nlinarith [norm_nonneg (absVertexL2 G f), norm_nonneg f]

/-- Cauchy–Schwarz inequality `∑' v, μ(v) * |f v| * |g v| ≤ ‖f‖ * ‖g‖` on `ℓ^2(V, μ)`. -/
theorem summable_weightedL2_mul_abs (G : WeightedDigraph V) (f g : VertexL2 G) :
    Summable (fun v : V ↦ G.μ v * |f v| * |g v|) := by
  refine .of_nonneg_of_le (fun v ↦ by
      have := (G.μ_pos v).le; have := abs_nonneg (f v); have := abs_nonneg (g v); positivity)
    (fun v ↦ ?_) ((weightedL2_summable_sq f).add (weightedL2_summable_sq g))
  have hμ := (G.μ_pos v).le
  nlinarith [sq_nonneg (|f v| - |g v|), sq_abs (f v), sq_abs (g v)]

/-- Cauchy–Schwarz bound `∑' v, μ(v) * |f v| * |g v| ≤ ‖f‖ * ‖g‖` on `ℓ^2(V, μ)`. -/
theorem tsum_weightedL2_mul_abs_le (G : WeightedDigraph V) (f g : VertexL2 G) :
    ∑' v : V, G.μ v * |f v| * |g v| ≤ ‖f‖ * ‖g‖ := by
  have hinner : ∑' v : V, G.μ v * |f v| * |g v| =
      @inner ℝ _ _ (absVertexL2 G f) (absVertexL2 G g) := by
    rw [weightedL2_inner_eq]; congr 1; ext v; simp [absVertexL2]
  rw [hinner, ← norm_absVertexL2 G f, ← norm_absVertexL2 G g]
  exact real_inner_le_norm (absVertexL2 G f) (absVertexL2 G g)

/-- Summability of `v ↦ μ(v) * |f v|` when `μ(V) < ∞` and `f ∈ ℓ^2(V, μ)`. -/
theorem summable_weightedL2_abs_of_finiteMeasure (G : WeightedDigraph V)
    (hμ : G.HasFiniteVertexMeasure) (f : VertexL2 G) :
    Summable (fun v : V ↦ G.μ v * |f v|) := by
  refine .of_nonneg_of_le (fun v ↦ by
      have := (G.μ_pos v).le; have := abs_nonneg (f v); positivity)
    (fun v ↦ ?_) (hμ.add (weightedL2_summable_sq f))
  have hμv := (G.μ_pos v).le
  nlinarith [sq_nonneg (|f v| - 1), sq_abs (f v)]

/-- `L^1`-`L^2` embedding bound `∑' v, μ(v) * |f v| ≤ √(∑' v, μ(v)) * ‖f‖`. -/
theorem tsum_weightedL2_abs_le (G : WeightedDigraph V) (hμ : G.HasFiniteVertexMeasure)
    (f : VertexL2 G) :
    ∑' v : V, G.μ v * |f v| ≤ Real.sqrt (∑' v : V, G.μ v) * ‖f‖ := by
  have hs1 : Summable (fun v : V ↦ G.μ v * (1 : ℝ) ^ 2) :=
    (hμ : Summable G.μ).congr fun v ↦ by ring
  let oneFun : VertexL2 G := weightedL2OfFun G.μ_pos (fun _ ↦ 1) hs1
  have hone_norm : ‖oneFun‖ = Real.sqrt (∑' v : V, G.μ v) := by
    have hsq : ‖oneFun‖ ^ 2 = ∑' v : V, G.μ v := by
      rw [weightedL2_norm_sq_eq]; congr 1; ext a; simp [oneFun]
    rw [← hsq, Real.sqrt_sq (norm_nonneg oneFun)]
  have h := tsum_weightedL2_mul_abs_le G oneFun f
  rw [hone_norm] at h
  refine (le_of_eq ?_).trans h
  congr 1; ext v; simp [oneFun]

/-- Proposition 3.1 (1) (``, line 317): under `HasFiniteVertexMeasure` and
`HasSublinearClarkeGrowth`, `v ↦ μ(v) * j(φ(v))` is summable for every `φ ∈ ℓ^2(V, μ)`. -/
theorem summable_sumFunctional {G : WeightedDigraph V} (hμ : G.HasFiniteVertexMeasure)
    {j : ℝ → ℝ} {α_j : ℝ} (hj : HasSublinearClarkeGrowth j α_j) (φ : VertexL2 G) :
    Summable (fun v : V ↦ G.μ v * j (φ v)) := by
  refine Summable.of_norm_bounded
    ((hμ.mul_left (|j 0| + α_j)).add ((weightedL2_summable_sq φ).mul_left (2 * α_j))) fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.μ_pos v)]
  have h1 := abs_apply_le_of_hasSublinearClarkeGrowth hj (φ v)
  have hμv := (G.μ_pos v).le
  have hα := hj.1.le
  have hquad : (1 + |φ v|) * |φ v| ≤ 1 + 2 * (φ v) ^ 2 := by
    nlinarith [sq_nonneg (|φ v| - 1), sq_abs (φ v)]
  calc G.μ v * |j (φ v)|
      ≤ G.μ v * (|j 0| + α_j * ((1 + |φ v|) * |φ v|)) := by gcongr; linarith
    _ ≤ G.μ v * (|j 0| + α_j * (1 + 2 * (φ v) ^ 2)) := by gcongr
    _ = (|j 0| + α_j) * G.μ v + 2 * α_j * (G.μ v * (φ v) ^ 2) := by ring

/-- Quantitative Lipschitz estimate for `sumFunctional G j` on `ℓ^2(V, μ)` (lines 335–342). -/
theorem abs_sumFunctional_sub_le {G : WeightedDigraph V} (hμ : G.HasFiniteVertexMeasure)
    {j : ℝ → ℝ} {α_j : ℝ} (hj : HasSublinearClarkeGrowth j α_j) (φ₁ φ₂ : VertexL2 G) :
    |sumFunctional G j φ₁ - sumFunctional G j φ₂| ≤
      α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖φ₁‖ + ‖φ₂‖) * ‖φ₁ - φ₂‖ := by
  have hs1 := summable_sumFunctional hμ hj φ₁
  have hs2 := summable_sumFunctional hμ hj φ₂
  have hs01 := (summable_weightedL2_abs_of_finiteMeasure G hμ (φ₁ - φ₂)).add
    (summable_weightedL2_mul_abs G φ₁ (φ₁ - φ₂))
  have hs_dom : Summable (fun v : V ↦
      α_j * (G.μ v * |(φ₁ - φ₂) v| + G.μ v * |φ₁ v| * |(φ₁ - φ₂) v| +
        G.μ v * |φ₂ v| * |(φ₁ - φ₂) v|)) :=
    (hs01.add (summable_weightedL2_mul_abs G φ₂ (φ₁ - φ₂))).mul_left α_j
  have h_abs : |sumFunctional G j φ₁ - sumFunctional G j φ₂| ≤
      ∑' v : V, G.μ v * |j (φ₁ v) - j (φ₂ v)| := by
    rw [sumFunctional_def, sumFunctional_def, ← hs1.tsum_sub hs2]
    refine (norm_tsum_le_tsum_norm (hs1.sub hs2).norm).trans (le_of_eq ?_)
    congr 1; ext v
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (G.μ_pos v)]
  have hpoint : ∀ v : V, G.μ v * |j (φ₁ v) - j (φ₂ v)| ≤
      α_j * (G.μ v * |(φ₁ - φ₂) v| + G.μ v * |φ₁ v| * |(φ₁ - φ₂) v| +
        G.μ v * |φ₂ v| * |(φ₁ - φ₂) v|) := fun v ↦ by
    have hstep := abs_sub_le_of_hasSublinearClarkeGrowth hj (φ₁ v) (φ₂ v)
    rw [← WeightedLp.sub_apply φ₁ φ₂ v] at hstep
    calc G.μ v * |j (φ₁ v) - j (φ₂ v)|
        ≤ G.μ v * (α_j * (1 + |φ₁ v| + |φ₂ v|) * |(φ₁ - φ₂) v|) :=
          mul_le_mul_of_nonneg_left hstep (G.μ_pos v).le
      _ = α_j * (G.μ v * |(φ₁ - φ₂) v| + G.μ v * |φ₁ v| * |(φ₁ - φ₂) v| +
            G.μ v * |φ₂ v| * |(φ₁ - φ₂) v|) := by ring
  refine h_abs.trans ((Summable.tsum_le_tsum hpoint
    (hs_dom.of_nonneg_of_le (fun v ↦ by
      have := (G.μ_pos v).le; have := abs_nonneg (j (φ₁ v) - j (φ₂ v)); positivity) hpoint)
    hs_dom).trans ?_)
  rw [tsum_mul_left,
    Summable.tsum_add hs01 (summable_weightedL2_mul_abs G φ₂ (φ₁ - φ₂)),
    Summable.tsum_add (summable_weightedL2_abs_of_finiteMeasure G hμ (φ₁ - φ₂))
      (summable_weightedL2_mul_abs G φ₁ (φ₁ - φ₂))]
  have hb0 := tsum_weightedL2_abs_le G hμ (φ₁ - φ₂)
  have hb1 := tsum_weightedL2_mul_abs_le G φ₁ (φ₁ - φ₂)
  have hb2 := tsum_weightedL2_mul_abs_le G φ₂ (φ₁ - φ₂)
  have hsum_le :
      (∑' v, G.μ v * |(φ₁ - φ₂) v|) + (∑' v, G.μ v * |φ₁ v| * |(φ₁ - φ₂) v|) +
        (∑' v, G.μ v * |φ₂ v| * |(φ₁ - φ₂) v|) ≤
      (Real.sqrt (∑' v : V, G.μ v) + ‖φ₁‖ + ‖φ₂‖) * ‖φ₁ - φ₂‖ := by linarith
  calc α_j * ((∑' v, G.μ v * |(φ₁ - φ₂) v|) + (∑' v, G.μ v * |φ₁ v| * |(φ₁ - φ₂) v|) +
          (∑' v, G.μ v * |φ₂ v| * |(φ₁ - φ₂) v|))
      ≤ α_j * ((Real.sqrt (∑' v : V, G.μ v) + ‖φ₁‖ + ‖φ₂‖) * ‖φ₁ - φ₂‖) :=
        mul_le_mul_of_nonneg_left hsum_le hj.1.le
    _ = α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖φ₁‖ + ‖φ₂‖) * ‖φ₁ - φ₂‖ := by ring

/-- Proposition 3.1 (2) (``, line 318): `sumFunctional G j` is locally Lipschitz on
`ℓ^2(V, μ)`. -/
theorem locallyLipschitz_sumFunctional {G : WeightedDigraph V} (hμ : G.HasFiniteVertexMeasure)
    {j : ℝ → ℝ} {α_j : ℝ} (hj : HasSublinearClarkeGrowth j α_j) :
    LocallyLipschitz (sumFunctional G j) := by
  intro φ₀
  let C : ℝ≥0 := ⟨α_j * (Real.sqrt (∑' v : V, G.μ v) + 2 * (‖φ₀‖ + 1)), by
    have := hj.1.le; positivity⟩
  refine ⟨C, Metric.ball φ₀ 1, Metric.ball_mem_nhds φ₀ zero_lt_one, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro φ₁ hφ₁ φ₂ hφ₂
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : ‖φ₁‖ ≤ ‖φ₀‖ + 1 := by
    have := norm_sub_norm_le φ₁ φ₀
    rw [Metric.mem_ball, dist_eq_norm] at hφ₁
    linarith
  have h2 : ‖φ₂‖ ≤ ‖φ₀‖ + 1 := by
    have := norm_sub_norm_le φ₂ φ₀
    rw [Metric.mem_ball, dist_eq_norm] at hφ₂
    linarith
  refine (abs_sumFunctional_sub_le hμ hj φ₁ φ₂).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith) hj.1.le

/-- Summability of `v ↦ μ(v) * j°(φ(v); ψ(v))` for `φ, ψ ∈ ℓ^2(V, μ)`. -/
theorem summable_clarkeDirDeriv_sumFunctional {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (φ ψ : VertexL2 G) :
    Summable (fun v : V ↦ G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v)) := by
  refine Summable.of_norm_bounded
    (((summable_weightedL2_abs_of_finiteMeasure G hμ ψ).add
      (summable_weightedL2_mul_abs G φ ψ)).mul_left α_j) fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.μ_pos v)]
  have h1 := abs_clarkeDirDeriv_le_of_hasSublinearClarkeGrowth hj (φ v) (ψ v)
  calc G.μ v * |TauCeti.clarkeDirDeriv j (φ v) (ψ v)|
      ≤ G.μ v * (α_j * (1 + |φ v|) * |ψ v|) := mul_le_mul_of_nonneg_left h1 (G.μ_pos v).le
    _ = α_j * (G.μ v * |ψ v| + G.μ v * |φ v| * |ψ v|) := by ring

private lemma summable_clarkeDom (G : WeightedDigraph V) (hμ : G.HasFiniteVertexMeasure)
    {α_j : ℝ} (hj_pos : 0 < α_j) (φ ψ : VertexL2 G) :
    Summable (fun v : V ↦
      α_j * (G.μ v * |ψ v| + 2 * (G.μ v * |φ v| * |ψ v|) + G.μ v * |ψ v| ^ 2)) := by
  have _ := hj_pos
  have hψ_sq : Summable (fun v : V ↦ G.μ v * |ψ v| ^ 2) :=
    (weightedL2_summable_sq ψ).congr fun v ↦ by rw [sq_abs]
  exact ((((summable_weightedL2_abs_of_finiteMeasure G hμ ψ).add
    ((summable_weightedL2_mul_abs G φ ψ).mul_left 2)).add hψ_sq).mul_left α_j)

/-- Coordinate evaluation `θ ↦ θ v` is continuous on `VertexL2 G`. -/
theorem continuous_vertexL2_eval (G : WeightedDigraph V) (v : V) :
    Continuous (fun θ : VertexL2 G ↦ θ v) := by
  rw [Metric.continuous_iff]
  intro θ ε hε
  refine ⟨ε * Real.sqrt (G.μ v), mul_pos hε (Real.sqrt_pos.mpr (G.μ_pos v)), fun θ' hθ' ↦ ?_⟩
  rw [Real.dist_eq, ← WeightedLp.sub_apply]
  rw [dist_eq_norm] at hθ'
  calc |(θ' - θ) v| ≤ (Real.sqrt (G.μ v))⁻¹ * ‖θ' - θ‖ := weightedL2_abs_apply_le (θ' - θ) v
    _ < (Real.sqrt (G.μ v))⁻¹ * (ε * Real.sqrt (G.μ v)) :=
        mul_lt_mul_of_pos_left hθ' (inv_pos.mpr (Real.sqrt_pos.mpr (G.μ_pos v)))
    _ = ε := by
        rw [← mul_assoc, mul_comm _ ε, mul_assoc,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (G.μ_pos v)).ne', mul_one]

/-- Proposition 3.1 (3) (``, line 321): discrete Aubin–Clarke inequality
`J°(φ; ψ) ≤ ∑' v, μ(v) * j°(φ(v); ψ(v))` for all `φ, ψ ∈ ℓ^2(V, μ)`. -/
theorem clarkeDirDeriv_sumFunctional_le {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (φ ψ : VertexL2 G) :
    TauCeti.clarkeDirDeriv (sumFunctional G j) φ ψ ≤
      ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v) := by
  have hJ_lip := locallyLipschitz_sumFunctional hμ hj
  have hs_rhs := summable_clarkeDirDeriv_sumFunctional hμ hj φ ψ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let dom : V → ℝ := fun v ↦
    α_j * (G.μ v * |ψ v| + 2 * (G.μ v * |φ v| * |ψ v|) + G.μ v * |ψ v| ^ 2)
  have hs_dom : Summable dom := summable_clarkeDom G hμ hj.1 φ ψ
  have hdom_nonneg : ∀ v : V, 0 ≤ dom v := fun v ↦ by
    dsimp [dom]
    have := (G.μ_pos v).le; have := hj.1.le
    have := abs_nonneg (φ v); have := abs_nonneg (ψ v); positivity
  have htail_dom : ∃ S₁ : Finset V, ∑' v : ↑(↑S₁ : Set V)ᶜ, dom v.1 < ε / 4 := by
    have h_abs := Metric.tendsto_nhds.mp hs_dom.hasSum (ε / 4) (by positivity)
    obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp h_abs
    refine ⟨S₁, ?_⟩
    have heq := (hs_dom.sum_add_tsum_compl (s := S₁)).symm
    have hdist := hS₁ S₁ le_rfl
    rw [Real.dist_eq, abs_of_nonpos (by
      have : 0 ≤ ∑' v : ↑(↑S₁ : Set V)ᶜ, dom v.1 := tsum_nonneg fun v ↦ hdom_nonneg v.1
      linarith)] at hdist
    linarith
  have htail_rhs : ∃ S₂ : Finset V,
      ∑' v : ↑(↑S₂ : Set V)ᶜ, |G.μ v.1 * TauCeti.clarkeDirDeriv j (φ v.1) (ψ v.1)| < ε / 4 := by
    have hs_abs := hs_rhs.abs
    have h_abs := Metric.tendsto_nhds.mp hs_abs.hasSum (ε / 4) (by positivity)
    obtain ⟨S₂, hS₂⟩ := Filter.eventually_atTop.mp h_abs
    refine ⟨S₂, ?_⟩
    have heq := (hs_abs.sum_add_tsum_compl (s := S₂)).symm
    have hdist := hS₂ S₂ le_rfl
    rw [Real.dist_eq, abs_of_nonpos (by
      have : 0 ≤ ∑' v : ↑(↑S₂ : Set V)ᶜ,
          |G.μ v.1 * TauCeti.clarkeDirDeriv j (φ v.1) (ψ v.1)| :=
        tsum_nonneg fun _ ↦ abs_nonneg _
      linarith)] at hdist
    linarith
  obtain ⟨S₁, hS₁⟩ := htail_dom
  obtain ⟨S₂, hS₂⟩ := htail_rhs
  let S₀ : Finset V := by classical exact S₁ ∪ S₂
  let M_S : ℝ := ∑ v ∈ S₀, G.μ v
  have hM_nonneg : 0 ≤ M_S := Finset.sum_nonneg fun v _ ↦ (G.μ_pos v).le
  let η : ℝ := ε / (4 * (M_S + 1))
  have hη_pos : 0 < η := by positivity
  have hfin_ev : ∀ᶠ p : VertexL2 G × ℝ in 𝓝 φ ×ˢ 𝓝[>] (0 : ℝ),
      ∀ v ∈ S₀, (j (p.1 v + p.2 * ψ v) - j (p.1 v)) / p.2 ≤
        TauCeti.clarkeDirDeriv j (φ v) (ψ v) + η := by
    refine S₀.eventually_all.mpr fun v _ ↦ ?_
    have hlt : Filter.limsup (fun q : ℝ × ℝ ↦ (j (q.1 + q.2 • ψ v) - j q.1) / q.2)
        (𝓝 (φ v) ×ˢ 𝓝[>] (0 : ℝ)) < TauCeti.clarkeDirDeriv j (φ v) (ψ v) + η := by
      rw [← TauCeti.clarkeDirDeriv_def]
      exact lt_add_of_pos_right _ hη_pos
    have hev_v := Filter.eventually_lt_of_limsup_lt hlt
      (TauCeti.isBoundedUnder_le_clarkeDirDeriv isOpen_univ hj.2.1.locallyLipschitzOn
        (mem_univ (φ v)) (ψ v))
    have hmap : Tendsto (fun p : VertexL2 G × ℝ ↦ (p.1 v, p.2))
        (𝓝 φ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (φ v) ×ˢ 𝓝[>] (0 : ℝ)) :=
      (((continuous_vertexL2_eval G v).tendsto φ).comp tendsto_fst).prodMk tendsto_snd
    exact (hmap.eventually hev_v).mono fun p hp ↦ by
      simpa only [smul_eq_mul] using hp.le
  let δ : ℝ := min 1 (ε / (8 * α_j * (‖ψ‖ + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by have := hj.1; positivity)
  have hquot : ∀ᶠ p : VertexL2 G × ℝ in 𝓝 φ ×ˢ 𝓝[>] (0 : ℝ),
      (sumFunctional G j (p.1 + p.2 • ψ) - sumFunctional G j p.1) / p.2 ≤
        (∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v)) + ε := by
    filter_upwards [hfin_ev,
      prod_mem_prod (Metric.ball_mem_nhds φ hδ_pos) (Ioo_mem_nhdsGT zero_lt_one)] with
      p hp_fin ⟨hp_ball, hp_t0, hp_t1⟩
    rw [Metric.mem_ball, dist_eq_norm] at hp_ball
    have hs_p1 := summable_sumFunctional hμ hj (p.1 + p.2 • ψ)
    have hs_p0 := summable_sumFunctional hμ hj p.1
    have hterm : ∀ v : V,
        G.μ v * ((j (p.1 v + p.2 * ψ v) - j (p.1 v)) / p.2) =
          (G.μ v * j ((p.1 + p.2 • ψ) v) - G.μ v * j (p.1 v)) / p.2 := fun v ↦ by
      simp only [WeightedLp.add_apply, WeightedLp.smul_apply]; ring
    have hs_all : Summable (fun v : V ↦
        G.μ v * ((j (p.1 v + p.2 * ψ v) - j (p.1 v)) / p.2)) :=
      ((hs_p1.sub hs_p0).div_const p.2).congr fun v ↦ (hterm v).symm
    have hsplit_lhs : (sumFunctional G j (p.1 + p.2 • ψ) - sumFunctional G j p.1) / p.2 =
        (∑ v ∈ S₀, G.μ v * ((j (p.1 v + p.2 * ψ v) - j (p.1 v)) / p.2)) +
          ∑' v : ↑(↑S₀ : Set V)ᶜ,
            G.μ v.1 * ((j (p.1 v.1 + p.2 * ψ v.1) - j (p.1 v.1)) / p.2) := by
      have hfull : (sumFunctional G j (p.1 + p.2 • ψ) - sumFunctional G j p.1) / p.2 =
          ∑' v : V, G.μ v * ((j (p.1 v + p.2 * ψ v) - j (p.1 v)) / p.2) := by
        rw [sumFunctional_def, sumFunctional_def, ← hs_p1.tsum_sub hs_p0, ← tsum_div_const]
        exact tsum_congr fun v ↦ (hterm v).symm
      rw [hfull, ← hs_all.sum_add_tsum_compl (s := S₀)]
    have hfin_le :
        (∑ v ∈ S₀, G.μ v * ((j (p.1 v + p.2 * ψ v) - j (p.1 v)) / p.2)) ≤
          (∑ v ∈ S₀, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v)) + ε / 4 := by
      calc ∑ v ∈ S₀, G.μ v * ((j (p.1 v + p.2 * ψ v) - j (p.1 v)) / p.2)
          ≤ ∑ v ∈ S₀, G.μ v * (TauCeti.clarkeDirDeriv j (φ v) (ψ v) + η) :=
            Finset.sum_le_sum fun v hv ↦
              mul_le_mul_of_nonneg_left (hp_fin v hv) (G.μ_pos v).le
        _ = (∑ v ∈ S₀, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v)) + M_S * η := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M_S]
        _ ≤ (∑ v ∈ S₀, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v)) + ε / 4 := by
            gcongr
            calc M_S * η ≤ (M_S + 1) * (ε / (4 * (M_S + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
              _ = ε / 4 := by field_simp
    have htail_le :
        (∑' v : ↑(↑S₀ : Set V)ᶜ,
          G.μ v.1 * ((j (p.1 v.1 + p.2 * ψ v.1) - j (p.1 v.1)) / p.2)) ≤ ε / 2 := by
      let f1 : ↑(↑S₀ : Set V)ᶜ → ℝ := fun v ↦ dom v.1
      let f2 : ↑(↑S₀ : Set V)ᶜ → ℝ := fun v ↦
        2 * α_j * (G.μ v.1 * |(p.1 - φ) v.1| * |ψ v.1|)
      have hs1_sub : Summable f1 := hs_dom.subtype _
      have hs2_sub : Summable f2 :=
        ((summable_weightedL2_mul_abs G (p.1 - φ) ψ).subtype _).mul_left (2 * α_j)
      have hpoint : ∀ v : ↑(↑S₀ : Set V)ᶜ,
          G.μ v.1 * ((j (p.1 v.1 + p.2 * ψ v.1) - j (p.1 v.1)) / p.2) ≤ f1 v + f2 v := by
        intro v
        have hleb := abs_sub_le_of_hasSublinearClarkeGrowth hj (p.1 v.1 + p.2 * ψ v.1) (p.1 v.1)
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hp_t0] at hleb
        have hquot_abs : |(j (p.1 v.1 + p.2 * ψ v.1) - j (p.1 v.1)) / p.2| ≤
            α_j * (1 + |p.1 v.1 + p.2 * ψ v.1| + |p.1 v.1|) * |ψ v.1| := by
          rw [abs_div, abs_of_pos hp_t0, div_le_iff₀ hp_t0]
          linarith
        have hp1_le : |p.1 v.1| ≤ |φ v.1| + |(p.1 - φ) v.1| := by
          have : p.1 v.1 = φ v.1 + (p.1 - φ) v.1 := by simp
          rw [this]; exact abs_add_le _ _
        have hstep_le : |p.1 v.1 + p.2 * ψ v.1| ≤ |φ v.1| + |(p.1 - φ) v.1| + |ψ v.1| := by
          calc |p.1 v.1 + p.2 * ψ v.1| ≤ |p.1 v.1| + |p.2 * ψ v.1| := abs_add_le _ _
            _ = |p.1 v.1| + p.2 * |ψ v.1| := by rw [abs_mul, abs_of_pos hp_t0]
            _ ≤ (|φ v.1| + |(p.1 - φ) v.1|) + 1 * |ψ v.1| := by gcongr
            _ = |φ v.1| + |(p.1 - φ) v.1| + |ψ v.1| := by ring
        have hsum_abs : 1 + |p.1 v.1 + p.2 * ψ v.1| + |p.1 v.1| ≤
            1 + 2 * |φ v.1| + 2 * |(p.1 - φ) v.1| + |ψ v.1| := by linarith
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_pos (G.μ_pos v.1)]
        refine (mul_le_mul_of_nonneg_left hquot_abs (G.μ_pos v.1).le).trans ?_
        have hα := hj.1.le
        have hψv := abs_nonneg (ψ v.1)
        have hprod : α_j * (1 + |p.1 v.1 + p.2 * ψ v.1| + |p.1 v.1|) * |ψ v.1| ≤
            α_j * (1 + 2 * |φ v.1| + 2 * |(p.1 - φ) v.1| + |ψ v.1|) * |ψ v.1| := by
          gcongr
        calc G.μ v.1 * (α_j * (1 + |p.1 v.1 + p.2 * ψ v.1| + |p.1 v.1|) * |ψ v.1|)
            ≤ G.μ v.1 * (α_j * (1 + 2 * |φ v.1| + 2 * |(p.1 - φ) v.1| + |ψ v.1|) * |ψ v.1|) :=
              mul_le_mul_of_nonneg_left hprod (G.μ_pos v.1).le
          _ = f1 v + f2 v := by dsimp [f1, f2, dom]; ring
      have hs_lhs_tail : Summable (fun v : ↑(↑S₀ : Set V)ᶜ ↦
          G.μ v.1 * ((j (p.1 v.1 + p.2 * ψ v.1) - j (p.1 v.1)) / p.2)) :=
        hs_all.subtype _
      refine (Summable.tsum_le_tsum hpoint hs_lhs_tail (hs1_sub.add hs2_sub)).trans ?_
      rw [Summable.tsum_add hs1_sub hs2_sub]
      have h1_sub : ∑' v : ↑(↑S₀ : Set V)ᶜ, f1 v ≤ ∑' v : ↑(↑S₁ : Set V)ᶜ, dom v.1 := by
        have hsub : (↑S₀ : Set V)ᶜ ⊆ (↑S₁ : Set V)ᶜ := by
          intro v hv hmem; exact hv (by classical exact Finset.mem_union_left S₂ hmem)
        rw [tsum_subtype (↑S₀ : Set V)ᶜ dom, tsum_subtype (↑S₁ : Set V)ᶜ dom]
        refine Summable.tsum_le_tsum (fun w ↦ ?_) (hs_dom.indicator _) (hs_dom.indicator _)
        by_cases hw : w ∈ (↑S₀ : Set V)ᶜ
        · simp [hw, hsub hw]
        · by_cases hw' : w ∈ (↑S₁ : Set V)ᶜ <;> simp [hw, hw', hdom_nonneg w]
      have h2_sub : ∑' v : ↑(↑S₀ : Set V)ᶜ, f2 v ≤ 2 * α_j * (‖p.1 - φ‖ * ‖ψ‖) := by
        dsimp [f2]; rw [tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ (by have := hj.1.le; positivity)
        have hle_full : ∑' v : ↑(↑S₀ : Set V)ᶜ, G.μ v.1 * |(p.1 - φ) v.1| * |ψ v.1| ≤
            ∑' v : V, G.μ v * |(p.1 - φ) v| * |ψ v| := by
          rw [tsum_subtype (↑S₀ : Set V)ᶜ (fun w ↦ G.μ w * |(p.1 - φ) w| * |ψ w|)]
          refine Summable.tsum_le_tsum (fun w ↦ ?_)
            ((summable_weightedL2_mul_abs G (p.1 - φ) ψ).indicator _)
            (summable_weightedL2_mul_abs G (p.1 - φ) ψ)
          by_cases hw : w ∈ (↑S₀ : Set V)ᶜ
          · simp [hw]
          · simp only [Set.indicator_of_notMem hw]
            have := (G.μ_pos w).le; have := abs_nonneg ((p.1 - φ) w); have := abs_nonneg (ψ w)
            positivity
        exact hle_full.trans (tsum_weightedL2_mul_abs_le G (p.1 - φ) ψ)
      have h2_bd : 2 * α_j * (‖p.1 - φ‖ * ‖ψ‖) ≤ ε / 4 := by
        have hδ2 : ‖p.1 - φ‖ ≤ ε / (8 * α_j * (‖ψ‖ + 1)) :=
          hp_ball.le.trans (min_le_right _ _)
        have hα := hj.1
        calc 2 * α_j * (‖p.1 - φ‖ * ‖ψ‖)
            ≤ 2 * α_j * ((ε / (8 * α_j * (‖ψ‖ + 1))) * (‖ψ‖ + 1)) := by gcongr; linarith
          _ = ε / 4 := by field_simp; norm_num
      linarith [h1_sub.trans_lt hS₁, h2_sub.trans h2_bd]
    have hrhs_cmp :
        (∑ v ∈ S₀, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v)) ≤
          (∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v)) + ε / 4 := by
      rw [← hs_rhs.sum_add_tsum_compl (s := S₀)]
      have htail_rhs' :
          |∑' v : ↑(↑S₀ : Set V)ᶜ, G.μ v.1 * TauCeti.clarkeDirDeriv j (φ v.1) (ψ v.1)| ≤
            ε / 4 := by
        refine (norm_tsum_le_tsum_norm (hs_rhs.norm.subtype _)).trans ?_
        have hsub : (↑S₀ : Set V)ᶜ ⊆ (↑S₂ : Set V)ᶜ := by
          intro v hv hmem; exact hv (by classical exact Finset.mem_union_right S₁ hmem)
        have hle2 : ∑' v : ↑(↑S₀ : Set V)ᶜ,
            |G.μ v.1 * TauCeti.clarkeDirDeriv j (φ v.1) (ψ v.1)| ≤
            ∑' v : ↑(↑S₂ : Set V)ᶜ,
              |G.μ v.1 * TauCeti.clarkeDirDeriv j (φ v.1) (ψ v.1)| := by
          rw [tsum_subtype (↑S₀ : Set V)ᶜ (fun w ↦ |G.μ w * TauCeti.clarkeDirDeriv j (φ w) (ψ w)|),
            tsum_subtype (↑S₂ : Set V)ᶜ (fun w ↦ |G.μ w * TauCeti.clarkeDirDeriv j (φ w) (ψ w)|)]
          refine Summable.tsum_le_tsum (fun w ↦ ?_)
            (hs_rhs.abs.indicator _) (hs_rhs.abs.indicator _)
          by_cases hw : w ∈ (↑S₀ : Set V)ᶜ
          · simp [hw, hsub hw]
          · by_cases hw' : w ∈ (↑S₂ : Set V)ᶜ
            · simp only [Set.indicator_of_notMem hw, Set.indicator_of_mem hw']; positivity
            · simp [hw, hw']
        exact hle2.trans hS₂.le
      linarith [(abs_le.mp htail_rhs').1]
    linarith
  exact Filter.limsup_le_of_le
    (TauCeti.isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hJ_lip.locallyLipschitzOn
      (mem_univ φ) ψ) hquot

/-- Canonical coordinate basis vector `e_v` in `ℓ^2(V, μ)`. -/
def vertexBasisVec (G : WeightedDigraph V) (v : V) : VertexL2 G := by
  classical
  exact weightedL2OfFun G.μ_pos (fun w ↦ if w = v then 1 else 0)
    (summable_of_ne_finset_zero (s := {v}) fun w hw ↦ by
      simp at hw; simp [hw])

/-- Pointwise evaluation of `vertexBasisVec G v`. -/
theorem vertexBasisVec_apply (G : WeightedDigraph V) (v w : V) :
    vertexBasisVec G v w = by classical exact if w = v then 1 else 0 := by
  classical
  simp [vertexBasisVec]

/-- Unconditional orthogonal series expansion `ψ = ∑' v, ψ v • vertexBasisVec G v` in
`ℓ^2(V, μ)`. -/
theorem hasSum_smul_vertexBasisVec (G : WeightedDigraph V) (ψ : VertexL2 G) :
    HasSum (fun v : V ↦ ψ v • vertexBasisVec G v) ψ := by
  classical
  have hfin_eval : ∀ (T : Finset V) (a : V),
      (∑ v ∈ T, ψ v • vertexBasisVec G v) a = ∑ v ∈ T, (ψ v • vertexBasisVec G v) a := by
    intro T a
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, WeightedLp.add_apply, ih]
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  have hsq_sum := weightedL2_summable_sq ψ
  have h_abs := Metric.tendsto_nhds.mp hsq_sum.hasSum (ε ^ 2 / 2) (by positivity)
  filter_upwards [h_abs] with S hS
  rw [dist_eq_norm]
  have hnorm_sq : ‖(∑ v ∈ S, ψ v • vertexBasisVec G v) - ψ‖ ^ 2 =
      (∑' w : V, G.μ w * (ψ w) ^ 2) - ∑ w ∈ S, G.μ w * (ψ w) ^ 2 := by
    rw [weightedL2_norm_sq_eq, ← hsq_sum.sum_add_tsum_compl (s := S)]
    have hsplit : (∑' a : V, G.μ a * ((∑ v ∈ S, ψ v • vertexBasisVec G v) - ψ) a ^ 2) =
        (∑ a ∈ S, G.μ a * ((∑ v ∈ S, ψ v • vertexBasisVec G v) - ψ) a ^ 2) +
          ∑' a : ↑(↑S : Set V)ᶜ,
            G.μ a.1 * ((∑ v ∈ S, ψ v • vertexBasisVec G v) - ψ) a.1 ^ 2 :=
      ((weightedL2_summable_sq _).sum_add_tsum_compl (s := S)).symm
    have heval : ∀ a : V,
        ((∑ v ∈ S, ψ v • vertexBasisVec G v) - ψ) a = if a ∈ S then 0 else -ψ a := by
      intro a
      rw [WeightedLp.sub_apply, hfin_eval]
      simp only [WeightedLp.smul_apply, vertexBasisVec_apply, mul_ite, mul_one, mul_zero]
      by_cases ha : a ∈ S
      · simp [ha]
      · have hzero : ∀ v ∈ S, (if a = v then ψ v else 0) = 0 := fun v hv ↦ by
          have : a ≠ v := fun h ↦ ha (h ▸ hv)
          simp [this]
        simp [ha, Finset.sum_congr rfl hzero]
    rw [hsplit]
    have hfin0 : (∑ a ∈ S, G.μ a * ((∑ v ∈ S, ψ v • vertexBasisVec G v) - ψ) a ^ 2) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [heval a, ha]
    rw [hfin0, zero_add]
    have htail_eq :
        (∑' a : ↑(↑S : Set V)ᶜ,
          G.μ a.1 * ((∑ v ∈ S, ψ v • vertexBasisVec G v) - ψ) a.1 ^ 2) =
          ∑' a : ↑(↑S : Set V)ᶜ, G.μ a.1 * (ψ a.1) ^ 2 := by
      congr 1; ext a; have ha : a.1 ∉ S := a.2; simp [heval a.1, ha]
    rw [htail_eq]; ring
  rw [Real.dist_eq] at hS
  have hsq_lt : ‖(∑ v ∈ S, ψ v • vertexBasisVec G v) - ψ‖ ^ 2 < ε ^ 2 := by
    have h1 := (abs_lt.mp hS).1
    nlinarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg ((∑ v ∈ S, ψ v • vertexBasisVec G v) - ψ)]

/-- Proposition 3.1 (4) (``, lines 323–330): discrete Aubin–Clarke subdifferential
inclusion `∂J(φ) ⊂ ∑_{v ∈ V} μ(v) ∂j(φ(v))`: every `φStar ∈ ∂J(φ)` is represented against all
`ψ ∈ ℓ^2(V, μ)` by a selection `v ↦ ξ(v) ∈ ∂j(φ(v))`. -/
theorem clarkeSubdiff_sumFunctional_subset {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (φ : VertexL2 G)
    {φStar : StrongDual ℝ (VertexL2 G)}
    (hφStar : φStar ∈ TauCeti.clarkeSubdiff (sumFunctional G j) φ) :
    ∃ ξ : V → ℝ,
      (∀ v : V, (ξ v • ContinuousLinearMap.id ℝ ℝ) ∈ TauCeti.clarkeSubdiff j (φ v)) ∧
      ∀ ψ : VertexL2 G,
        Summable (fun v : V ↦ G.μ v * ξ v * ψ v) ∧ φStar ψ = ∑' v : V, G.μ v * ξ v * ψ v := by
  let ξ : V → ℝ := fun v ↦ φStar (vertexBasisVec G v) / G.μ v
  refine ⟨ξ, fun v r ↦ ?_, fun ψ ↦ ?_⟩
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    let ψ_v : VertexL2 G := (r / G.μ v) • vertexBasisVec G v
    have hpair : φStar ψ_v = r * ξ v := by
      dsimp [ψ_v, ξ]
      rw [φStar.map_smul, smul_eq_mul, div_mul_eq_mul_div, mul_comm r, mul_div_assoc]
      ring
    have hle1 : r * ξ v ≤ ∑' w : V, G.μ w * TauCeti.clarkeDirDeriv j (φ w) (ψ_v w) :=
      hpair ▸ (hφStar ψ_v).trans (clarkeDirDeriv_sumFunctional_le hμ hj φ ψ_v)
    have hsingle : (∑' w : V, G.μ w * TauCeti.clarkeDirDeriv j (φ w) (ψ_v w)) =
        G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ_v v) := by
      refine tsum_eq_single v fun w hw ↦ ?_
      have hψw : ψ_v w = 0 := by
        dsimp [ψ_v]; rw [WeightedLp.smul_apply, vertexBasisVec_apply]; simp [hw]
      rw [hψw, TauCeti.clarkeDirDeriv_zero_right, mul_zero]
    have hψv_val : ψ_v v = r / G.μ v := by
      dsimp [ψ_v]; rw [WeightedLp.smul_apply, vertexBasisVec_apply]; simp
    rw [hsingle, hψv_val] at hle1
    have hhom : G.μ v * TauCeti.clarkeDirDeriv j (φ v) (r / G.μ v) =
        TauCeti.clarkeDirDeriv j (φ v) r := by
      have hsmul : (r / G.μ v) = (G.μ v)⁻¹ • r := by
        rw [smul_eq_mul, inv_mul_eq_div]
      rw [hsmul, clarkeDirDeriv_smul_pos_of_locallyLipschitz hj.2.1 (φ v) r
        (inv_pos.mpr (G.μ_pos v)), ← mul_assoc, mul_inv_cancel₀ (G.μ_pos v).ne', one_mul]
    linarith
  · have hsum_vec := (hasSum_smul_vertexBasisVec G ψ).map φStar φStar.continuous
    have hterm : (fun v : V ↦ φStar (ψ v • vertexBasisVec G v)) =
        fun v : V ↦ G.μ v * ξ v * ψ v := by
      ext v
      dsimp [ξ]
      rw [φStar.map_smul, smul_eq_mul, mul_div_cancel₀ _ (G.μ_pos v).ne', mul_comm]
    change HasSum (fun v : V ↦ φStar (ψ v • vertexBasisVec G v)) (φStar ψ) at hsum_vec
    rw [hterm] at hsum_vec
    exact ⟨hsum_vec.summable, hsum_vec.tsum_eq.symm⟩

/-! ### Clarke Regularity of `J` (lines 363–380) -/

/-- If `j` is Clarke regular (`IsClarkeRegular j`), then `sumFunctional G j` is Clarke regular
and equality holds in the discrete Aubin–Clarke inequality `\eqref{eqj0}` (lines 363–380). -/
theorem isClarkeRegular_sumFunctional_of_isClarkeRegular {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (hreg : IsClarkeRegular j) :
    IsClarkeRegular (sumFunctional G j) ∧
      ∀ φ ψ : VertexL2 G,
        TauCeti.clarkeDirDeriv (sumFunctional G j) φ ψ =
          ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v) := by
  have hJ_lip := locallyLipschitz_sumFunctional hμ hj
  have hmain : ∀ φ ψ : VertexL2 G,
      HasDerivWithinAt (fun h : ℝ ↦ sumFunctional G j (φ + h • ψ))
        (∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v)) (Ioi 0) 0 ∧
      TauCeti.clarkeDirDeriv (sumFunctional G j) φ ψ =
        ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v) := by
    intro φ ψ
    let dom : V → ℝ := fun v ↦
      α_j * (G.μ v * |ψ v| + 2 * (G.μ v * |φ v| * |ψ v|) + G.μ v * |ψ v| ^ 2)
    have hs_dom : Summable dom := summable_clarkeDom G hμ hj.1 φ ψ
    have hslope_tendsto :
        Tendsto (fun h : ℝ ↦ (sumFunctional G j (φ + h • ψ) - sumFunctional G j φ) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v))) := by
      have heq_fun :
          (fun h : ℝ ↦ (sumFunctional G j (φ + h • ψ) - sumFunctional G j φ) / h) =
            fun h : ℝ ↦ ∑' v : V, G.μ v * ((j (φ v + h * ψ v) - j (φ v)) / h) := by
        ext h
        have hs1 := summable_sumFunctional hμ hj (φ + h • ψ)
        have hs0 := summable_sumFunctional hμ hj φ
        rw [sumFunctional_def, sumFunctional_def, ← hs1.tsum_sub hs0, ← tsum_div_const]
        congr 1; ext v
        simp only [WeightedLp.add_apply, WeightedLp.smul_apply]; ring
      rw [heq_fun]
      refine tendsto_tsum_of_dominated_convergence (bound := dom) hs_dom (fun v ↦ ?_) ?_
      · have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hreg (φ v) (ψ v))
        have hd' : Tendsto (fun h : ℝ ↦ (j (φ v + h * ψ v) - j (φ v)) / h) (𝓝[>] (0 : ℝ))
            (𝓝 (TauCeti.clarkeDirDeriv j (φ v) (ψ v))) :=
          hd.congr fun h ↦ by simp [slope_def_field]
        exact hd'.const_mul (G.μ v)
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h ⟨hh0, hh1⟩ v
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.μ_pos v)]
        have hleb := abs_sub_le_of_hasSublinearClarkeGrowth hj (φ v + h * ψ v) (φ v)
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hh0] at hleb
        have hquot_abs : |(j (φ v + h * ψ v) - j (φ v)) / h| ≤
            α_j * (1 + |φ v + h * ψ v| + |φ v|) * |ψ v| := by
          rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]; linarith
        have hstep_le : |φ v + h * ψ v| ≤ |φ v| + |ψ v| := by
          calc |φ v + h * ψ v| ≤ |φ v| + |h * ψ v| := abs_add_le _ _
            _ = |φ v| + h * |ψ v| := by rw [abs_mul, abs_of_pos hh0]
            _ ≤ |φ v| + 1 * |ψ v| := by gcongr
            _ = |φ v| + |ψ v| := by ring
        have hsum_abs : 1 + |φ v + h * ψ v| + |φ v| ≤ 1 + 2 * |φ v| + |ψ v| := by linarith
        have hμv := (G.μ_pos v).le
        have hα := hj.1.le
        have hψv := abs_nonneg (ψ v)
        have hprod : α_j * (1 + |φ v + h * ψ v| + |φ v|) * |ψ v| ≤
            α_j * (1 + 2 * |φ v| + |ψ v|) * |ψ v| := by gcongr
        calc G.μ v * |(j (φ v + h * ψ v) - j (φ v)) / h|
            ≤ G.μ v * (α_j * (1 + |φ v + h * ψ v| + |φ v|) * |ψ v|) :=
              mul_le_mul_of_nonneg_left hquot_abs hμv
          _ ≤ G.μ v * (α_j * (1 + 2 * |φ v| + |ψ v|) * |ψ v|) :=
              mul_le_mul_of_nonneg_left hprod hμv
          _ = dom v := by dsimp [dom]; ring
    have hderiv : HasDerivWithinAt (fun h : ℝ ↦ sumFunctional G j (φ + h • ψ))
        (∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v)) (Ioi 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
      refine hslope_tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h (hh : 0 < h)
      simp [slope_def_field]
    have hle1 : (∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v)) ≤
        TauCeti.clarkeDirDeriv (sumFunctional G j) φ ψ := by
      rw [← hslope_tendsto.limsup_eq, TauCeti.clarkeDirDeriv_def]
      have hcob : (𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≤ ·)
          (fun h : ℝ ↦ (sumFunctional G j (φ + h • ψ) - sumFunctional G j φ) / h) :=
        hslope_tendsto.isBoundedUnder_ge.isCoboundedUnder_le
      exact Filter.limsup_le_limsup_of_le ((tendsto_const_nhds (x := φ)).prodMk tendsto_id) hcob
        (TauCeti.isBoundedUnder_le_clarkeDirDeriv isOpen_univ hJ_lip.locallyLipschitzOn
          (mem_univ φ) ψ)
    exact ⟨hderiv, le_antisymm (clarkeDirDeriv_sumFunctional_le hμ hj φ ψ) hle1⟩
  refine ⟨fun φ ψ ↦ ?_, fun φ ψ ↦ (hmain φ ψ).2⟩
  have hd := (hmain φ ψ).1
  rw [← (hmain φ ψ).2] at hd
  exact hd

/-- Equality in `\eqref{eqj0}` also holds when `-j` is Clarke regular (lines 363–380). -/
theorem clarkeDirDeriv_sumFunctional_eq_of_isClarkeRegular_neg {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (hreg_neg : IsClarkeRegular (-j))
    (φ ψ : VertexL2 G) :
    TauCeti.clarkeDirDeriv (sumFunctional G j) φ ψ =
      ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v) := by
  have hj_neg := hasSublinearClarkeGrowth_neg hj
  have hreg_sum := (isClarkeRegular_sumFunctional_of_isClarkeRegular hμ hj_neg hreg_neg).2 φ (-ψ)
  have hsum_neg : sumFunctional G (-j) = -sumFunctional G j := by
    ext θ; simp [sumFunctional_def, tsum_neg]
  rw [hsum_neg, TauCeti.clarkeDirDeriv_neg_left, neg_neg] at hreg_sum
  rw [hreg_sum]
  congr 1; ext v
  rw [TauCeti.clarkeDirDeriv_neg_left, WeightedLp.neg_apply, neg_neg]

/-! ### Quantitative Growth Bounds for `J°` and `∂J` (Proposition 3.2) -/

/-- Effective growth constant `α_J = √(2 * max (∑' v, μ(v)) 1) * α_j` appearing in Proposition 3.2
(``, lines 385–389). -/
def alphaJ (G : WeightedDigraph V) (α_j : ℝ) : ℝ :=
  Real.sqrt (2 * max (∑' v : V, G.μ v) 1) * α_j

/-- Definitional unfolding of `alphaJ`. -/
theorem alphaJ_def (G : WeightedDigraph V) (α_j : ℝ) :
    alphaJ G α_j = Real.sqrt (2 * max (∑' v : V, G.μ v) 1) * α_j := by rfl

/-- Strict positivity of `alphaJ G α_j` when `0 < α_j`. -/
theorem alphaJ_pos (G : WeightedDigraph V) {α_j : ℝ} (hα : 0 < α_j) :
    0 < alphaJ G α_j := by
  dsimp [alphaJ]
  have : 0 < 2 * max (∑' v : V, G.μ v) 1 := by positivity
  positivity

/-- Sharp vertexwise Cauchy–Schwarz bound on the Clarke directional derivative of `sumFunctional`:
`J°(φ; ψ) ≤ α_j * (√(∑' v, μ(v)) + ‖φ‖) * ‖ψ‖` (``, lines 397–405). -/
theorem clarkeDirDeriv_sumFunctional_le_sharp {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (φ ψ : VertexL2 G) :
    TauCeti.clarkeDirDeriv (sumFunctional G j) φ ψ ≤
      α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖φ‖) * ‖ψ‖ := by
  have h1 := clarkeDirDeriv_sumFunctional_le hμ hj φ ψ
  have hs_rhs := summable_clarkeDirDeriv_sumFunctional hμ hj φ ψ
  have hs_dom : Summable (fun v : V ↦ α_j * (G.μ v * |ψ v| + G.μ v * |φ v| * |ψ v|)) :=
    ((summable_weightedL2_abs_of_finiteMeasure G hμ ψ).add
      (summable_weightedL2_mul_abs G φ ψ)).mul_left α_j
  refine h1.trans ((Summable.tsum_le_tsum (fun v ↦ ?_) hs_rhs hs_dom).trans ?_)
  · have hbd := abs_clarkeDirDeriv_le_of_hasSublinearClarkeGrowth hj (φ v) (ψ v)
    calc G.μ v * TauCeti.clarkeDirDeriv j (φ v) (ψ v)
        ≤ G.μ v * |TauCeti.clarkeDirDeriv j (φ v) (ψ v)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (G.μ_pos v).le
      _ ≤ G.μ v * (α_j * (1 + |φ v|) * |ψ v|) :=
          mul_le_mul_of_nonneg_left hbd (G.μ_pos v).le
      _ = α_j * (G.μ v * |ψ v| + G.μ v * |φ v| * |ψ v|) := by ring
  · rw [tsum_mul_left, Summable.tsum_add
      (summable_weightedL2_abs_of_finiteMeasure G hμ ψ) (summable_weightedL2_mul_abs G φ ψ)]
    have hb1 := tsum_weightedL2_abs_le G hμ ψ
    have hb2 := tsum_weightedL2_mul_abs_le G φ ψ
    calc α_j * ((∑' v, G.μ v * |ψ v|) + ∑' v, G.μ v * |φ v| * |ψ v|)
        ≤ α_j * (Real.sqrt (∑' v : V, G.μ v) * ‖ψ‖ + ‖φ‖ * ‖ψ‖) := by
          gcongr; exact hj.1.le
      _ = α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖φ‖) * ‖ψ‖ := by ring

/-- Sharp dual-norm bound `‖φStar‖ ≤ α_j * (√(∑' v, μ(v)) + ‖φ‖)` for `φStar ∈ ∂J(φ)`. -/
theorem norm_le_sharp_of_mem_clarkeSubdiff {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (φ : VertexL2 G)
    {φStar : StrongDual ℝ (VertexL2 G)}
    (hφStar : φStar ∈ TauCeti.clarkeSubdiff (sumFunctional G j) φ) :
    ‖φStar‖ ≤ α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖φ‖) := by
  refine ContinuousLinearMap.opNorm_le_bound φStar
    (mul_nonneg hj.1.le (by positivity)) fun ψ ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, (hφStar ψ).trans (clarkeDirDeriv_sumFunctional_le_sharp hμ hj φ ψ)⟩
  have hneg := (hφStar (-ψ)).trans (clarkeDirDeriv_sumFunctional_le_sharp hμ hj φ (-ψ))
  rw [φStar.map_neg, norm_neg] at hneg
  linarith

/-- Lowercase `α_j` is bounded above by `alphaJ G α_j` whenever `0 ≤ α_j`. -/
theorem le_alphaJ_of_nonneg (G : WeightedDigraph V) {α_j : ℝ} (hα : 0 ≤ α_j) :
    α_j ≤ alphaJ G α_j := by
  dsimp [alphaJ]
  have hM : (1 : ℝ) ≤ 2 * max (∑' v : V, G.μ v) 1 := by
    have : (1 : ℝ) ≤ max (∑' v : V, G.μ v) 1 := le_max_right _ _
    linarith
  have hsqrt1 : 1 ≤ Real.sqrt (2 * max (∑' v : V, G.μ v) 1) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hM)
  nlinarith

/-- Proposition 3.2 (1) (``, line 385): under `HasFiniteVertexMeasure` and
`HasSublinearClarkeGrowth`, `J°(φ; ψ) ≤ alphaJ G α_j * (1 + ‖φ‖) * ‖ψ‖` for all
`φ, ψ ∈ ℓ^2(V, μ)`. -/
theorem clarkeDirDeriv_sumFunctional_le_alphaJ {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (φ ψ : VertexL2 G) :
    TauCeti.clarkeDirDeriv (sumFunctional G j) φ ψ ≤
      alphaJ G α_j * (1 + ‖φ‖) * ‖ψ‖ := by
  have hM : max (∑' v : V, G.μ v) (1 : ℝ) ≤ 2 * max (∑' v : V, G.μ v) (1 : ℝ) := by
    have : (0 : ℝ) ≤ max (∑' v : V, G.μ v) 1 := le_trans zero_le_one (le_max_right _ _)
    linarith
  have hsqrt1 : 1 ≤ Real.sqrt (2 * max (∑' v : V, G.μ v) 1) :=
    Real.sqrt_one.symm.trans_le
      (Real.sqrt_le_sqrt ((le_max_right (∑' v : V, G.μ v) (1 : ℝ)).trans hM))
  have hsqrt2 : Real.sqrt (∑' v : V, G.μ v) ≤ Real.sqrt (2 * max (∑' v : V, G.μ v) 1) :=
    Real.sqrt_le_sqrt ((le_max_left (∑' v : V, G.μ v) (1 : ℝ)).trans hM)
  refine (clarkeDirDeriv_sumFunctional_le_sharp hμ hj φ ψ).trans ?_
  dsimp [alphaJ]
  have hα := hj.1.le
  have hφ := norm_nonneg φ
  have hψ := norm_nonneg ψ
  have hmul : (Real.sqrt (∑' v : V, G.μ v) + ‖φ‖) ≤
      Real.sqrt (2 * max (∑' v : V, G.μ v) 1) * (1 + ‖φ‖) := by
    nlinarith
  calc α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖φ‖) * ‖ψ‖
      ≤ α_j * (Real.sqrt (2 * max (∑' v : V, G.μ v) 1) * (1 + ‖φ‖)) * ‖ψ‖ := by
        gcongr
    _ = Real.sqrt (2 * max (∑' v : V, G.μ v) 1) * α_j * (1 + ‖φ‖) * ‖ψ‖ := by ring

/-- Proposition 3.2 (2) (``, line 388): dual norm bound
`‖φStar‖ ≤ alphaJ G α_j * (1 + ‖φ‖)` for every `φStar ∈ ∂J(φ)`. -/
theorem norm_le_alphaJ_of_mem_clarkeSubdiff {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (φ : VertexL2 G)
    {φStar : StrongDual ℝ (VertexL2 G)}
    (hφStar : φStar ∈ TauCeti.clarkeSubdiff (sumFunctional G j) φ) :
    ‖φStar‖ ≤ alphaJ G α_j * (1 + ‖φ‖) := by
  refine ContinuousLinearMap.opNorm_le_bound φStar
    (mul_nonneg (alphaJ_pos G hj.1).le (by positivity)) fun ψ ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, (hφStar ψ).trans (clarkeDirDeriv_sumFunctional_le_alphaJ hμ hj φ ψ)⟩
  have hneg := (hφStar (-ψ)).trans (clarkeDirDeriv_sumFunctional_le_alphaJ hμ hj φ (-ψ))
  rw [φStar.map_neg, norm_neg] at hneg
  linarith

end SumFunctional

end Papers.arxiv_2106_05136
