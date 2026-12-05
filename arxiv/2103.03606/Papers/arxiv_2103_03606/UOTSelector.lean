module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Fatras, Thibault Séjourné, Nicolas
   Courty, Rémi Flamary, "Unbalanced minibatch Optimal Transport; applications to Domain
   Adaptation", arXiv:2103.03606 (v1), https://arxiv.org/abs/2103.03606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2103_03606.UOTProperties

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# UOT Plan Convexity, Measurable Selector, and Lipschitz Continuity (`arXiv:2103.03606v1`)

This module formalizes Custom Lemmas 3 and 4 of Fatras, Séjourné, Courty, and Flamary,
*Unbalanced minibatch Optimal Transport; applications to Domain Adaptation*
(`arXiv:2103.03606v1`, Section 4.2 and Appendix B.1.2), together with the canonical
Borel-measurable optimal transport plan selector, under standard Lean axioms:

1. **Custom Lemma 3 — Convexity, Uniqueness for $\varepsilon > 0$, and Borel-Measurable Selector**
   (`\label{app:convexity_plan_set}`, `appendix.tex:275-286, 483`).
2. **Custom Lemma 4 — Local and Global Lipschitz Continuity of UOT in the Cost Matrix $C$**
   (`\label{lemma:Lipschitz}`, `appendix.tex:291-315`).
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2103_03606

/-! ### 1. Custom Lemma 3: Convexity, Uniqueness for $\varepsilon > 0$, and Measurable Selector -/

private lemma abs_entry_le_norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (i : ι) (j : κ) : |C i j| ≤ ‖C‖ := by
  simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm C (i := i) (j := j)

/-- The nonnegative cone `{P : Matrix ι κ ℝ | NonnegPlan P}` is convex. -/
theorem convex_nonnegPlan {ι κ : Type*} : Convex ℝ {P : Matrix ι κ ℝ | NonnegPlan P} :=
  fun _ hP₁ _ hP₂ _ _ hu hv _ i j ↦ add_nonneg (mul_nonneg hu (hP₁ i j)) (mul_nonneg hv (hP₂ i j))

/-- The admissible finite-energy cone `uotAdmissiblePlanSet φ τ ε a b` is convex. -/
theorem convex_uotAdmissiblePlanSet (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*}
    (a : ι → ℝ) (b : κ → ℝ) : Convex ℝ (uotAdmissiblePlanSet φ τ ε a b) := by
  intro P₁ hP₁ P₂ hP₂ u v hu hv huv
  refine ⟨convex_nonnegPlan hP₁.1 hP₂.1 hu hv huv, fun hcond i j hab ↦ ?_⟩
  simp [hP₁.2 hcond i j hab, hP₂.2 hcond i j hab]

private lemma discreteCsiszarDiv_planLeftMarginal_add_le {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) {P₁ P₂ : Matrix ι κ ℝ}
    (hP₁ : NonnegPlan P₁) (hP₂ : NonnegPlan P₂) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 1) :
    discreteCsiszarDiv φ (planLeftMarginal (u • P₁ + v • P₂)) a ≤
      u * discreteCsiszarDiv φ (planLeftMarginal P₁) a +
        v * discreteCsiszarDiv φ (planLeftMarginal P₂) a := by
  classical
  rw [discreteCsiszarDiv_def, discreteCsiszarDiv_def, discreteCsiszarDiv_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : planLeftMarginal (u • P₁ + v • P₂) i =
      u * planLeftMarginal P₁ i + v * planLeftMarginal P₂ i := by
    simp [planLeftMarginal_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs with hai
  · rw [show planLeftMarginal (u • P₁ + v • P₂) i / a i =
        u • (planLeftMarginal P₁ i / a i) + v • (planLeftMarginal P₂ i / a i) by
      rw [hlin, smul_eq_mul, smul_eq_mul]; ring]
    have hcvx := hφ.convexOn.2
      (Set.mem_Ici.mpr (div_nonneg (hP₁.planLeftMarginal_nonneg i) hai.le))
      (Set.mem_Ici.mpr (div_nonneg (hP₂.planLeftMarginal_nonneg i) hai.le)) hu hv huv
    simp only [smul_eq_mul] at hcvx ⊢; nlinarith [hai]
  · rw [hlin]; linarith

/-- `P ↦ uotEnergy φ τ ε a b C P` is convex on `uotAdmissiblePlanSet φ τ ε a b` for nonnegative
weights $\aa, \bb \ge 0$ (`appendix.tex:278-286`). -/
theorem convexOn_uotEnergy {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (C : Matrix ι κ ℝ) :
    ConvexOn ℝ (uotAdmissiblePlanSet φ τ ε a b) (uotEnergy φ τ ε a b C) := by
  refine ⟨convex_uotAdmissiblePlanSet φ τ ε a b, fun P₁ hP₁ P₂ hP₂ u v hu hv huv ↦ ?_⟩
  have hpair : transportPairing (u • P₁ + v • P₂) C =
      u * transportPairing P₁ C + v * transportPairing P₂ C := by
    simp only [transportPairing_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiv_l := discreteCsiszarDiv_planLeftMarginal_add_le hφ a hP₁.1 hP₂.1 hu hv huv
  have hdiv_r : discreteCsiszarDiv φ (planRightMarginal (u • P₁ + v • P₂)) b ≤
      u * discreteCsiszarDiv φ (planRightMarginal P₁) b +
        v * discreteCsiszarDiv φ (planRightMarginal P₂) b :=
    discreteCsiszarDiv_planLeftMarginal_add_le hφ b (P₁ := P₁.transpose) (P₂ := P₂.transpose)
      (fun j i ↦ hP₁.1 i j) (fun j i ↦ hP₂.1 i j) hu hv huv
  have hkl : planKLDiv a b (u • P₁ + v • P₂) ≤ u * planKLDiv a b P₁ + v * planKLDiv a b P₂ := by
    rw [planKLDiv_def, planKLDiv_def, planKLDiv_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases eq_or_lt_of_le (mul_nonneg (ha i) (hb j)) with hab0 | hab
    · rw [← hab0]; ring_nf; rfl
    · rw [show (u • P₁ + v • P₂) i j / (a i * b j) =
          u • (P₁ i j / (a i * b j)) + v • (P₂ i j / (a i * b j)) by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
      have hcvx := convexOn_klFun.2 (Set.mem_Ici.mpr (div_nonneg (hP₁.1 i j) hab.le))
        (Set.mem_Ici.mpr (div_nonneg (hP₂.1 i j) hab.le)) hu hv huv
      simp only [smul_eq_mul] at hcvx ⊢; nlinarith
  simp only [uotEnergy_def, smul_eq_mul]; rw [hpair]
  linarith [mul_le_mul_of_nonneg_left hdiv_l hτ, mul_le_mul_of_nonneg_left hdiv_r hτ,
    mul_le_mul_of_nonneg_left hkl hε]

/-- **Custom Lemma 3 (Convexity of the set of optimal UOT transport plans)**
(`\label{app:convexity_plan_set}`, `appendix.tex:275-286`). -/
theorem convex_uotOptimalPlanSet {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (C : Matrix ι κ ℝ) :
    Convex ℝ (uotOptimalPlanSet φ τ ε a b C) := by
  have hcvx := convexOn_uotEnergy hφ hτ hε ha hb C
  intro P₁ hP₁ P₂ hP₂ u v hu hv huv
  refine ⟨convex_uotAdmissiblePlanSet φ τ ε a b hP₁.1 hP₂.1 hu hv huv, fun P hP ↦ ?_⟩
  have hcomb := hcvx.2 hP₁.1 hP₂.1 hu hv huv; simp only [smul_eq_mul] at hcomb
  have hle₁ : uotEnergy φ τ ε a b C P₁ ≤ uotEnergy φ τ ε a b C P := hP₁.2 hP
  have hle₂ : uotEnergy φ τ ε a b C P₂ ≤ uotEnergy φ τ ε a b C P := hP₂.2 hP
  exact hcomb.trans ((add_le_add (mul_le_mul_of_nonneg_left hle₁ hu)
    (mul_le_mul_of_nonneg_left hle₂ hv)).trans_eq
      (by linear_combination uotEnergy φ τ ε a b C P * huv))

private lemma eq_of_strictConvexOn_isMinOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} (hscvx : StrictConvexOn ℝ S f)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hminx : IsMinOn f S x) (hminy : IsMinOn f S y) :
    x = y := by
  by_contra hne
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S :=
    hscvx.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hst := hscvx.2 hx hy hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hst
  have hx_le : f x ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hminx hmid
  have hy_le : f y ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hminy hmid
  linarith

/-- When $\varepsilon > 0$, `uotEnergy φ τ ε a b C` is strictly convex on
`uotAdmissiblePlanSet φ τ ε a b` (`appendix.tex:279, 483`). -/
theorem strictConvexOn_uotEnergy_of_eps_pos {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (C : Matrix ι κ ℝ) :
    StrictConvexOn ℝ (uotAdmissiblePlanSet φ τ ε a b) (uotEnergy φ τ ε a b C) := by
  have hadm_sub : uotAdmissiblePlanSet φ τ ε a b ⊆ uotAdmissiblePlanSet φ τ 0 a b :=
    fun P hP ↦ ⟨hP.1, fun hcond ↦ hP.2 (Or.inr (hcond.resolve_left (not_not.mpr rfl)))⟩
  have hbase := (convexOn_uotEnergy hφ hτ le_rfl ha hb C).subset hadm_sub
    (convex_uotAdmissiblePlanSet φ τ ε a b)
  have hkl_strict : StrictConvexOn ℝ (uotAdmissiblePlanSet φ τ ε a b)
      (fun P ↦ ε * planKLDiv a b P) := by
    refine ⟨convex_uotAdmissiblePlanSet φ τ ε a b, fun P₁ hP₁ P₂ hP₂ hne u v hu hv huv ↦ ?_⟩
    have hex : ∃ i j, P₁ i j ≠ P₂ i j := by
      by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
    obtain ⟨i₀, j₀, hij₀⟩ := hex
    have hab₀_ne : a i₀ * b j₀ ≠ 0 := fun hab0 ↦
      hij₀ ((hP₁.2 (Or.inl hε.ne') i₀ j₀ hab0).trans (hP₂.2 (Or.inl hε.ne') i₀ j₀ hab0).symm)
    have hab₀ : 0 < a i₀ * b j₀ := lt_of_le_of_ne (mul_nonneg (ha i₀) (hb j₀)) hab₀_ne.symm
    simp only [smul_eq_mul]
    rw [show u * (ε * planKLDiv a b P₁) + v * (ε * planKLDiv a b P₂) =
      ε * (u * planKLDiv a b P₁ + v * planKLDiv a b P₂) by ring]
    refine mul_lt_mul_of_pos_left ?_ hε
    have hterm_le (i : ι) (j : κ) :
        klFun ((u • P₁ + v • P₂) i j / (a i * b j)) * (a i * b j) ≤
          u * (klFun (P₁ i j / (a i * b j)) * (a i * b j)) +
            v * (klFun (P₂ i j / (a i * b j)) * (a i * b j)) := by
      rcases eq_or_lt_of_le (mul_nonneg (ha i) (hb j)) with hab0 | hab
      · rw [← hab0]; ring_nf; exact le_rfl
      · rw [show (u • P₁ + v • P₂) i j / (a i * b j) =
            u • (P₁ i j / (a i * b j)) + v • (P₂ i j / (a i * b j)) by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
        have hcvx := convexOn_klFun.2 (Set.mem_Ici.mpr (div_nonneg (hP₁.1 i j) hab.le))
          (Set.mem_Ici.mpr (div_nonneg (hP₂.1 i j) hab.le)) hu.le hv.le huv
        simp only [smul_eq_mul] at hcvx ⊢; nlinarith
    rw [planKLDiv_def, planKLDiv_def, planKLDiv_def]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j)
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j _ ↦ hterm_le i₀ j)
        ⟨j₀, Finset.mem_univ j₀, ?_⟩⟩
    have hdiv_ne : P₁ i₀ j₀ / (a i₀ * b j₀) ≠ P₂ i₀ j₀ / (a i₀ * b j₀) :=
      fun h ↦ hij₀ ((div_left_inj₀ hab₀.ne').mp h)
    rw [show (u • P₁ + v • P₂) i₀ j₀ / (a i₀ * b j₀) =
        u • (P₁ i₀ j₀ / (a i₀ * b j₀)) + v • (P₂ i₀ j₀ / (a i₀ * b j₀)) by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
    have hscvx := strictConvexOn_klFun.2 (Set.mem_Ici.mpr (div_nonneg (hP₁.1 i₀ j₀) hab₀.le))
      (Set.mem_Ici.mpr (div_nonneg (hP₂.1 i₀ j₀) hab₀.le)) hdiv_ne hu hv huv
    simp only [smul_eq_mul] at hscvx ⊢; nlinarith
  exact (hbase.add_strictConvexOn hkl_strict).congr fun P _ ↦ by simp [uotEnergy_def]

/-- When $\varepsilon > 0$, `uotOptimalPlanSet φ τ ε a b C` has at most one element
(`appendix.tex:279, 483, 493`). -/
theorem subsingleton_uotOptimalPlanSet_of_eps_pos {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (C : Matrix ι κ ℝ) :
    (uotOptimalPlanSet φ τ ε a b C).Subsingleton :=
  fun _ hP₁ _ hP₂ ↦ eq_of_strictConvexOn_isMinOn
    (strictConvexOn_uotEnergy_of_eps_pos hφ hτ hε ha hb C) hP₁.1 hP₂.1 hP₁.2 hP₂.2

/-- When $\varepsilon > 0$, there exists a unique optimal UOT plan for any cost matrix $C$
(`appendix.tex:279, 483, 493`). -/
theorem existsUnique_mem_uotOptimalPlanSet_of_eps_pos {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (C : Matrix ι κ ℝ) :
    ∃! P, P ∈ uotOptimalPlanSet φ τ ε a b C := by
  obtain ⟨U, _, _, hCU, _, hU⟩ :=
    exists_open_nhds_superlinear_subset_box hφ hτ hε.le (Or.inl hε) ha hb C
  obtain ⟨⟨P, hP⟩, _⟩ := hU C hCU
  exact ⟨P, hP, fun P' hP' ↦ subsingleton_uotOptimalPlanSet_of_eps_pos hφ hτ hε ha hb C hP' hP⟩

/-- Tikhonov-regularized UOT objective $\mathcal{F}(P, C) + (n + 1)^{-1} \langle P, P \rangle$. -/
noncomputable def uotTikhonovEnergy (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (n : ℕ) (C P : Matrix ι κ ℝ) : ℝ :=
  uotEnergy φ τ ε a b C P + ((n : ℝ) + 1)⁻¹ * transportPairing P P

/-- Definitional unfolding of `uotTikhonovEnergy`. -/
theorem uotTikhonovEnergy_def (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (n : ℕ) (C P : Matrix ι κ ℝ) :
    uotTikhonovEnergy φ τ ε a b n C P =
      uotEnergy φ τ ε a b C P + ((n : ℝ) + 1)⁻¹ * transportPairing P P := rfl

private lemma continuous_transportPairing_self {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (fun P : Matrix ι κ ℝ ↦ transportPairing P P) := by
  have hPij (i : ι) (j : κ) : Continuous (fun P : Matrix ι κ ℝ ↦ P i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (hPij i j).mul (hPij i j)

private lemma strictConvexOn_transportPairing_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S : Set (Matrix ι κ ℝ)} (hS : Convex ℝ S) :
    StrictConvexOn ℝ S (fun P ↦ transportPairing P P) := by
  refine ⟨hS, fun P₁ _ P₂ _ hne u v hu hv huv ↦ ?_⟩
  have hex : ∃ i j, P₁ i j ≠ P₂ i j := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hv' : v = 1 - u := by linarith
  have hterm (i : ι) (j : κ) :
      ((u • P₁ + v • P₂) i j) * ((u • P₁ + v • P₂) i j) ≤
        u * (P₁ i j * P₁ i j) + v * (P₂ i j * P₂ i j) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hid : u * (P₁ i j * P₁ i j) + v * (P₂ i j * P₂ i j) -
        (u * P₁ i j + v * P₂ i j) * (u * P₁ i j + v * P₂ i j) =
        u * v * (P₁ i j - P₂ i j) ^ 2 := by rw [hv']; ring
    nlinarith [sq_nonneg (P₁ i j - P₂ i j), mul_pos hu hv]
  simp only [transportPairing_def, smul_eq_mul]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j _ ↦ hterm i₀ j)
      ⟨j₀, Finset.mem_univ j₀, ?_⟩⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hid : u * (P₁ i₀ j₀ * P₁ i₀ j₀) + v * (P₂ i₀ j₀ * P₂ i₀ j₀) -
      (u * P₁ i₀ j₀ + v * P₂ i₀ j₀) * (u * P₁ i₀ j₀ + v * P₂ i₀ j₀) =
      u * v * (P₁ i₀ j₀ - P₂ i₀ j₀) ^ 2 := by rw [hv']; ring
  linarith [mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hij₀))]

private lemma entry_le_transportPairing_self_add_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ ℝ) (i : ι) (j : κ) : P i j ≤ transportPairing P P + 1 := by
  have hsq : P i j * P i j ≤ transportPairing P P :=
    (Finset.single_le_sum (fun j' _ ↦ mul_self_nonneg (P i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ mul_self_nonneg (P i' j')) (Finset.mem_univ i))
  nlinarith [sq_nonneg (P i j - 1)]

private lemma exists_tikhonov_minimizer_and_box {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (n : ℕ) (R : ℝ) :
    ∃ B : ℝ, ∀ C : Matrix ι κ ℝ, ‖C‖ ≤ R →
      (∃ P ∈ uotAdmissiblePlanSet φ τ ε a b,
        IsMinOn (uotTikhonovEnergy φ τ ε a b n C) (uotAdmissiblePlanSet φ τ ε a b) P) ∧
      ∀ P ∈ uotAdmissiblePlanSet φ τ ε a b,
        uotTikhonovEnergy φ τ ε a b n C P ≤ uotTikhonovEnergy φ τ ε a b n C 0 →
        P ∈ uotPlanCompactBox B := by
  let α : ℝ := ((n : ℝ) + 1)⁻¹
  have hα : 0 < α := by positivity
  let E₀ : ℝ := τ * discreteCsiszarDiv φ (planLeftMarginal (0 : Matrix ι κ ℝ)) a +
    τ * discreteCsiszarDiv φ (planRightMarginal (0 : Matrix ι κ ℝ)) b +
    ε * (vectorMass a * vectorMass b)
  let Q₀ : ℝ := (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (R ^ 2 / (2 * α))
  let B : ℝ := (E₀ + Q₀) / (α / 2) + 1
  refine ⟨B, fun C hCR ↦ ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg C).trans hCR
  have hE0_eq : uotTikhonovEnergy φ τ ε a b n C 0 = E₀ := by
    simp [uotTikhonovEnergy_def, uotEnergy_def, E₀]
  have hbox {P : Matrix ι κ ℝ} (hP : P ∈ uotAdmissiblePlanSet φ τ ε a b)
      (hPE : uotTikhonovEnergy φ τ ε a b n C P ≤ E₀) : P ∈ uotPlanCompactBox B := by
    have hdiv0 := add_nonneg
      (add_nonneg
        (mul_nonneg hτ (hφ.discreteCsiszarDiv_nonneg (q := a) hP.1.planLeftMarginal_nonneg))
        (mul_nonneg hτ (hφ.discreteCsiszarDiv_nonneg (q := b) hP.1.planRightMarginal_nonneg)))
      (mul_nonneg hε (planKLDiv_nonneg ha hb hP.1))
    have hpoint (i : ι) (j : κ) :
        -(R ^ 2 / (2 * α)) ≤ P i j * C i j + (α / 2) * (P i j * P i j) := by
      have hcsq : C i j ^ 2 ≤ R ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hR0]; exact (abs_entry_le_norm C i j).trans hCR)
      have hcomp : 0 ≤ (α / 2) * (P i j + C i j / α) ^ 2 := by positivity
      have hid : P i j * C i j + (α / 2) * (P i j * P i j) =
          (α / 2) * (P i j + C i j / α) ^ 2 - C i j ^ 2 / (2 * α) := by field_simp [hα.ne']; ring
      linarith [div_le_div_of_nonneg_right hcsq (by positivity : 0 ≤ 2 * α)]
    have hsum : -Q₀ ≤ ∑ i : ι, ∑ j : κ, (P i j * C i j + (α / 2) * (P i j * P i j)) := by
      calc -Q₀ = ∑ _ : ι, ∑ _ : κ, -(R ^ 2 / (2 * α)) := by
            simp [Q₀, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint i j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    change -Q₀ ≤ transportPairing P C + (α / 2) * transportPairing P P at hsum
    have hlow : (α / 2) * transportPairing P P - Q₀ ≤ uotTikhonovEnergy φ τ ε a b n C P := by
      rw [uotTikhonovEnergy_def, uotEnergy_def]; change _ ≤ _ + α * transportPairing P P; linarith
    have hPP_le : transportPairing P P ≤ (E₀ + Q₀) / (α / 2) := by
      rw [le_div_iff₀ (half_pos hα), mul_comm]; linarith
    exact fun i j ↦ ⟨hP.1 i j, (entry_le_transportPairing_self_add_one P i j).trans
      (by dsimp [B]; linarith)⟩
  let K := uotAdmissiblePlanSet φ τ ε a b ∩ uotPlanCompactBox B
  have hK_comp : IsCompact K :=
    (isCompact_uotPlanCompactBox B).inter_left (isClosed_uotAdmissiblePlanSet φ τ ε a b)
  have h0K : (0 : Matrix ι κ ℝ) ∈ K :=
    ⟨zero_mem_uotAdmissiblePlanSet φ τ ε a b,
      hbox (zero_mem_uotAdmissiblePlanSet φ τ ε a b) hE0_eq.le⟩
  have hcont : ContinuousOn (uotTikhonovEnergy φ τ ε a b n C) (uotAdmissiblePlanSet φ τ ε a b) :=
    (continuousOn_uotEnergy hφ τ ε a b C).add
      (continuousOn_const.mul continuous_transportPairing_self.continuousOn)
  obtain ⟨P_opt, hPK, hminK⟩ := hK_comp.exists_isMinOn ⟨0, h0K⟩ (hcont.mono Set.inter_subset_left)
  refine ⟨⟨P_opt, hPK.1, fun P hP ↦ ?_⟩, fun P hP hle ↦ hbox hP (by rwa [← hE0_eq])⟩
  by_cases hPB : P ∈ uotPlanCompactBox B
  · exact hminK ⟨hP, hPB⟩
  · exact ((hminK h0K).trans_eq hE0_eq).trans (not_le.mp fun hle ↦ hPB (hbox hP hle)).le

/-- Minimizer of `uotTikhonovEnergy φ τ ε a b n C` on `uotAdmissiblePlanSet φ τ ε a b`
(or `0` when none exists). -/
noncomputable def uotTikhonovPlan (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (n : ℕ) (C : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  @dite _ (∃ P ∈ uotAdmissiblePlanSet φ τ ε a b,
      IsMinOn (uotTikhonovEnergy φ τ ε a b n C) (uotAdmissiblePlanSet φ τ ε a b) P)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Canonical Borel-measurable optimal UOT transport plan selector, defined as the Tikhonov
vanishing-regularization limit `limUnder atTop (fun n ↦ uotTikhonovPlan φ τ ε a b n C)`. -/
noncomputable def uotOptimalPlan (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  limUnder atTop (fun n : ℕ ↦ uotTikhonovPlan φ τ ε a b n C)

/-- Definitional unfolding of `uotOptimalPlan`. -/
theorem uotOptimalPlan_def (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    uotOptimalPlan φ τ ε a b C = limUnder atTop (fun n : ℕ ↦ uotTikhonovPlan φ τ ε a b n C) := rfl

private lemma uotTikhonovPlan_spec {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (n : ℕ) (C : Matrix ι κ ℝ) :
    uotTikhonovPlan φ τ ε a b n C ∈ uotAdmissiblePlanSet φ τ ε a b ∧
      IsMinOn (uotTikhonovEnergy φ τ ε a b n C) (uotAdmissiblePlanSet φ τ ε a b)
        (uotTikhonovPlan φ τ ε a b n C) := by
  classical
  obtain ⟨_, hR⟩ := exists_tikhonov_minimizer_and_box hφ hτ hε ha hb n ‖C‖
  unfold uotTikhonovPlan; split_ifs with h
  · exact Classical.choose_spec h
  · exact absurd (hR C le_rfl).1 h

private lemma uotTikhonovPlan_eq_of_isMinOn {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (n : ℕ) (C : Matrix ι κ ℝ) {Q : Matrix ι κ ℝ}
    (hQ : Q ∈ uotAdmissiblePlanSet φ τ ε a b)
    (hmin : IsMinOn (uotTikhonovEnergy φ τ ε a b n C) (uotAdmissiblePlanSet φ τ ε a b) Q) :
    Q = uotTikhonovPlan φ τ ε a b n C := by
  have hP := uotTikhonovPlan_spec hφ hτ hε ha hb n C
  have hscvx_q : StrictConvexOn ℝ (uotAdmissiblePlanSet φ τ ε a b)
      (fun P ↦ ((n : ℝ) + 1)⁻¹ * transportPairing P P) := by
    have hs := strictConvexOn_transportPairing_self (convex_uotAdmissiblePlanSet φ τ ε a b)
    refine ⟨hs.1, fun P₁ h₁ P₂ h₂ hne u v hu hv huv ↦ ?_⟩
    have hlt := hs.2 h₁ h₂ hne hu hv huv; simp only [smul_eq_mul] at hlt ⊢
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    nlinarith
  have hscvx := ((convexOn_uotEnergy hφ hτ hε ha hb C).add_strictConvexOn hscvx_q).congr
    fun _ _ ↦ rfl
  exact eq_of_strictConvexOn_isMinOn hscvx hQ hP.1 hmin hP.2

private lemma tendsto_of_compact_unique_limit {X : Type*} [MetricSpace X]
    {K : Set X} (hK : IsCompact K) {u : ℕ → X} {x₀ : X} (hev : ∀ᶠ k in atTop, u k ∈ K)
    (huniq : ∀ y ∈ K, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (u ∘ φ) atTop (𝓝 y) → y = x₀) :
    Tendsto u atTop (𝓝 x₀) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨r, hr, hbad⟩ := hnot
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let step : ℕ → ℕ := fun N ↦ Classical.choose (hbad (max N N₀))
  have hstep_ge (N : ℕ) : max N N₀ ≤ step N := (Classical.choose_spec (hbad (max N N₀))).1
  have hstep_dist (N : ℕ) : r ≤ dist (u (step N)) x₀ := (Classical.choose_spec (hbad (max N N₀))).2
  let φ : ℕ → ℕ := fun m ↦ Nat.recOn m (step 0) (fun _ prev ↦ step (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le ((le_max_left (φ m + 1) N₀).trans (hstep_ge (φ m + 1)))
  have hφ_K (m : ℕ) : u (φ m) ∈ K := by
    cases m with
    | zero => exact hN₀ _ ((le_max_right 0 N₀).trans (hstep_ge 0))
    | succ m => exact hN₀ _ ((le_max_right _ N₀).trans (hstep_ge (φ m + 1)))
  have hφ_dist (m : ℕ) : r ≤ dist (u (φ m)) x₀ := by
    cases m with
    | zero => exact hstep_dist 0
    | succ m => exact hstep_dist (φ m + 1)
  obtain ⟨y, hyK, ψ, hψ_mono, hlim⟩ := hK.tendsto_subseq hφ_K
  have hy_eq : y = x₀ := huniq y hyK (φ ∘ ψ) (hφ_mono.comp hψ_mono) hlim
  subst hy_eq
  obtain ⟨m, hm⟩ := ((tendsto_iff_dist_tendsto_zero.mp hlim).eventually (gt_mem_nhds hr)).exists
  dsimp only [Function.comp_apply] at hm
  linarith [hφ_dist (ψ m)]

/-- Continuity of the Tikhonov-regularized plan map `C ↦ uotTikhonovPlan φ τ ε a b n C`. -/
theorem continuous_uotTikhonovPlan {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (n : ℕ) :
    Continuous (uotTikhonovPlan φ τ ε a b n) := by
  let _ : SequentialSpace (Matrix ι κ ℝ) := inferInstanceAs (SequentialSpace (ι → κ → ℝ))
  rw [continuous_iff_seqContinuous]
  intro Cseq C hCseq
  obtain ⟨B, hB⟩ := exists_tikhonov_minimizer_and_box hφ hτ hε ha hb n (‖C‖ + 1)
  let K := uotAdmissiblePlanSet φ τ ε a b ∩ uotPlanCompactBox B
  have hK_comp : IsCompact K :=
    (isCompact_uotPlanCompactBox B).inter_left (isClosed_uotAdmissiblePlanSet φ τ ε a b)
  have hev_K : ∀ᶠ k in atTop, uotTikhonovPlan φ τ ε a b n (Cseq k) ∈ K := by
    filter_upwards [hCseq.norm.eventually (gt_mem_nhds (lt_add_one ‖C‖))] with k hk
    have hsp := uotTikhonovPlan_spec hφ hτ hε ha hb n (Cseq k)
    exact ⟨hsp.1, (hB (Cseq k) hk.le).2 _ hsp.1 (hsp.2 (zero_mem_uotAdmissiblePlanSet φ τ ε a b))⟩
  refine tendsto_of_compact_unique_limit hK_comp hev_K fun Q hQK ψ hψ_mono hQlim ↦ ?_
  refine uotTikhonovPlan_eq_of_isMinOn hφ hτ hε ha hb n C hQK.1 fun P' hP' ↦ ?_
  let Ebase : Matrix ι κ ℝ → ℝ := uotTikhonovEnergy φ τ ε a b n 0
  have hcontE : ContinuousOn Ebase (uotAdmissiblePlanSet φ τ ε a b) :=
    (continuousOn_uotEnergy hφ τ ε a b 0).add
      (continuousOn_const.mul continuous_transportPairing_self.continuousOn)
  have hsplit (C' P'' : Matrix ι κ ℝ) :
      uotTikhonovEnergy φ τ ε a b n C' P'' = transportPairing P'' C' + Ebase P'' := by
    simp only [Ebase, uotTikhonovEnergy_def, uotEnergy_def, transportPairing_zero_right]; ring
  have hPij (i : ι) (j : κ) : Continuous (fun M : Matrix ι κ ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hpair_cont : Continuous (fun p : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ transportPairing p.1 p.2) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      ((hPij i j).comp continuous_fst).mul ((hPij i j).comp continuous_snd)
  have hCψ : Tendsto (Cseq ∘ ψ) atTop (𝓝 C) := hCseq.comp hψ_mono.tendsto_atTop
  have hlhs : Tendsto (fun m ↦ uotTikhonovEnergy φ τ ε a b n (Cseq (ψ m))
      (uotTikhonovPlan φ τ ε a b n (Cseq (ψ m)))) atTop
      (𝓝 (uotTikhonovEnergy φ τ ε a b n C Q)) := by
    simp_rw [hsplit]
    exact (hpair_cont.continuousAt.tendsto.comp (hQlim.prodMk_nhds hCψ)).add
      ((hcontE.continuousWithinAt hQK.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hQlim
          (Filter.Eventually.of_forall fun m ↦
            (uotTikhonovPlan_spec hφ hτ hε ha hb n (Cseq (ψ m))).1)))
  have hrhs : Tendsto (fun m ↦ uotTikhonovEnergy φ τ ε a b n (Cseq (ψ m)) P') atTop
      (𝓝 (uotTikhonovEnergy φ τ ε a b n C P')) := by
    simp_rw [hsplit]
    exact (hpair_cont.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hCψ)).add
      tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun m ↦
    (uotTikhonovPlan_spec hφ hτ hε ha hb n (Cseq (ψ m))).2 hP')

/-- **Borel measurability of the canonical UOT optimal plan selector `uotOptimalPlan`**. -/
theorem measurable_uotOptimalPlan {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    Measurable (uotOptimalPlan φ τ ε a b) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix ι κ ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ι → κ → ℝ))
  let _ : TopologicalSpace.IsCompletelyMetrizableSpace (Matrix ι κ ℝ) :=
    inferInstanceAs (TopologicalSpace.IsCompletelyMetrizableSpace (ι → κ → ℝ))
  let _ : SecondCountableTopology (Matrix ι κ ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → κ → ℝ))
  exact (StronglyMeasurable.limUnder fun n ↦
    (continuous_uotTikhonovPlan hφ hτ hε ha hb n).stronglyMeasurable).measurable

/-- Whenever `uotOptimalPlanSet φ τ ε a b C` is nonempty, `uotOptimalPlan φ τ ε a b C` converges
to the minimum-Frobenius-norm optimal plan and belongs to `uotOptimalPlanSet φ τ ε a b C`. -/
theorem uotOptimalPlan_mem_uotOptimalPlanSet {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C : Matrix ι κ ℝ}
    (hne : (uotOptimalPlanSet φ τ ε a b C).Nonempty) :
    uotOptimalPlan φ τ ε a b C ∈ uotOptimalPlanSet φ τ ε a b C := by
  obtain ⟨P₀, hP₀⟩ := hne
  let B := transportPairing P₀ P₀ + 1
  let S₀ := uotOptimalPlanSet φ τ ε a b C ∩ uotPlanCompactBox B
  have hS₀_comp : IsCompact S₀ :=
    (isCompact_uotPlanCompactBox B).inter_left (isClosed_uotOptimalPlanSet hφ τ ε a b C)
  have hP₀_S₀ : P₀ ∈ S₀ :=
    ⟨hP₀, fun i j ↦ ⟨hP₀.1.1 i j, entry_le_transportPairing_self_add_one P₀ i j⟩⟩
  obtain ⟨P_min, hP_min_S₀, hmin_S₀⟩ :=
    hS₀_comp.exists_isMinOn ⟨P₀, hP₀_S₀⟩ continuous_transportPairing_self.continuousOn
  have hP_min : P_min ∈ uotOptimalPlanSet φ τ ε a b C := hP_min_S₀.1
  have hP_min_all :
      IsMinOn (fun P ↦ transportPairing P P) (uotOptimalPlanSet φ τ ε a b C) P_min := by
    intro P hP
    by_cases hPB : P ∈ uotPlanCompactBox B
    · exact hmin_S₀ ⟨hP, hPB⟩
    · have hgt : transportPairing P₀ P₀ < transportPairing P P := not_le.mp fun hle ↦ hPB fun i j ↦
        ⟨hP.1.1 i j, (entry_le_transportPairing_self_add_one P i j).trans (by dsimp [B]; linarith)⟩
      exact (hmin_S₀ hP₀_S₀).trans hgt.le
  let B_min := transportPairing P_min P_min + 1
  let K := uotAdmissiblePlanSet φ τ ε a b ∩ uotPlanCompactBox B_min
  have hK_comp : IsCompact K :=
    (isCompact_uotPlanCompactBox B_min).inter_left (isClosed_uotAdmissiblePlanSet φ τ ε a b)
  have hPn_bound (n : ℕ) :
      transportPairing (uotTikhonovPlan φ τ ε a b n C) (uotTikhonovPlan φ τ ε a b n C) ≤
        transportPairing P_min P_min := by
    have hsp := uotTikhonovPlan_spec hφ hτ hε ha hb n C
    have hle : uotTikhonovEnergy φ τ ε a b n C (uotTikhonovPlan φ τ ε a b n C) ≤
        uotTikhonovEnergy φ τ ε a b n C P_min := hsp.2 hP_min.1
    rw [uotTikhonovEnergy_def, uotTikhonovEnergy_def] at hle
    have hE : uotEnergy φ τ ε a b C P_min ≤
        uotEnergy φ τ ε a b C (uotTikhonovPlan φ τ ε a b n C) := hP_min.2 hsp.1
    exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < ((n : ℝ) + 1)⁻¹)
  have hev_K : ∀ᶠ n in atTop, uotTikhonovPlan φ τ ε a b n C ∈ K :=
    Filter.Eventually.of_forall fun n ↦
      ⟨(uotTikhonovPlan_spec hφ hτ hε ha hb n C).1, fun i j ↦
        ⟨(uotTikhonovPlan_spec hφ hτ hε ha hb n C).1.1 i j,
          (entry_le_transportPairing_self_add_one _ i j).trans
            (by dsimp [B_min]; linarith [hPn_bound n])⟩⟩
  suffices hlim : Tendsto (fun n ↦ uotTikhonovPlan φ τ ε a b n C) atTop (𝓝 P_min) by
    rw [uotOptimalPlan_def, hlim.limUnder_eq]; exact hP_min
  refine tendsto_of_compact_unique_limit hK_comp hev_K fun Q hQK ψ hψ_mono hQlim ↦ ?_
  have hQ_opt : Q ∈ uotOptimalPlanSet φ τ ε a b C := by
    refine ⟨hQK.1, fun P' hP' ↦ ?_⟩
    have hlhs : Tendsto (fun m ↦ uotEnergy φ τ ε a b C (uotTikhonovPlan φ τ ε a b (ψ m) C))
        atTop (𝓝 (uotEnergy φ τ ε a b C Q)) :=
      ((continuousOn_uotEnergy hφ τ ε a b C).continuousWithinAt hQK.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hQlim
          (Filter.Eventually.of_forall fun m ↦
            (uotTikhonovPlan_spec hφ hτ hε ha hb (ψ m) C).1))
    have hinv0 : Tendsto (fun m ↦ (((ψ m : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop))
    have hrhs : Tendsto (fun m ↦ uotEnergy φ τ ε a b C P' +
        ((ψ m : ℝ) + 1)⁻¹ * transportPairing P' P') atTop (𝓝 (uotEnergy φ τ ε a b C P' + 0)) :=
      tendsto_const_nhds.add (by simpa using hinv0.mul tendsto_const_nhds)
    rw [add_zero] at hrhs
    refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun m ↦ ?_)
    have hsp : uotTikhonovEnergy φ τ ε a b (ψ m) C (uotTikhonovPlan φ τ ε a b (ψ m) C) ≤
        uotTikhonovEnergy φ τ ε a b (ψ m) C P' :=
      (uotTikhonovPlan_spec hφ hτ hε ha hb (ψ m) C).2 hP'
    rw [uotTikhonovEnergy_def, uotTikhonovEnergy_def] at hsp
    have hnn : 0 ≤ ((ψ m : ℝ) + 1)⁻¹ *
        transportPairing (uotTikhonovPlan φ τ ε a b (ψ m) C)
          (uotTikhonovPlan φ τ ε a b (ψ m) C) :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    linarith
  have hQ_PP : IsMinOn (fun P ↦ transportPairing P P) (uotOptimalPlanSet φ τ ε a b C) Q :=
    fun P hP ↦ (le_of_tendsto (continuous_transportPairing_self.continuousAt.tendsto.comp hQlim)
      (Filter.Eventually.of_forall fun m ↦ hPn_bound (ψ m))).trans (hP_min_all hP)
  exact eq_of_strictConvexOn_isMinOn
    (strictConvexOn_transportPairing_self (convex_uotOptimalPlanSet hφ hτ hε ha hb C))
    hQ_opt hP_min hQ_PP hP_min_all

/-! ### 2. Custom Lemma 4: Local and Global Lipschitz Continuity of UOT in the Cost $C$ -/

/-- $\mathcal{F}(P, C_1) - \mathcal{F}(P, C_2) = \langle P, C_1 - C_2 \rangle$
(`appendix.tex:301-302`). -/
theorem uotEnergy_sub_uotEnergy_eq_transportPairing (φ : ℝ → ℝ) (τ ε : ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (C₁ C₂ P : Matrix ι κ ℝ) :
    uotEnergy φ τ ε a b C₁ P - uotEnergy φ τ ε a b C₂ P = transportPairing P (C₁ - C₂) := by
  simp only [uotEnergy_def, transportPairing_def, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Entrywise supremum norm bound $|\langle P, D \rangle| \le (\mathrm{planTotalMass}\;P) \|D\|$. -/
theorem abs_transportPairing_le_planTotalMass_mul_norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι κ ℝ} (hP : NonnegPlan P) (D : Matrix ι κ ℝ) :
    |transportPairing P D| ≤ planTotalMass P * ‖D‖ := by
  rw [transportPairing_def, planTotalMass_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hP i j)]
  exact mul_le_mul_of_nonneg_left (abs_entry_le_norm D i j) (hP i j)

/-- **Custom Lemma 4 (One-sided envelope subgradient bound)** (`\label{lemma:Lipschitz}`,
`appendix.tex:296-302`). -/
theorem uotValue_sub_le_transportPairing {φ : ℝ → ℝ} {τ ε : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} {C₁ C₂ P₂ : Matrix ι κ ℝ}
    (hbdd₁ : BddBelow (uotEnergy φ τ ε a b C₁ '' uotAdmissiblePlanSet φ τ ε a b))
    (hP₂ : P₂ ∈ uotOptimalPlanSet φ τ ε a b C₂) :
    uotValue φ τ ε a b C₁ - uotValue φ τ ε a b C₂ ≤ transportPairing P₂ (C₁ - C₂) := by
  rw [uotValue_eq_uotEnergy_of_mem_uotOptimalPlanSet hP₂,
    ← uotEnergy_sub_uotEnergy_eq_transportPairing φ τ ε a b C₁ C₂ P₂]
  have hle : uotValue φ τ ε a b C₁ ≤ uotEnergy φ τ ε a b C₁ P₂ := csInf_le hbdd₁ ⟨P₂, hP₂.1, rfl⟩
  linarith

/-- **Custom Lemma 4 (Two-sided optimal-plan Lipschitz bound)** (`\label{lemma:Lipschitz}`,
`appendix.tex:300-308`). -/
theorem abs_uotValue_sub_le_of_mem_uotOptimalPlanSet {φ : ℝ → ℝ} {τ ε : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} {C₁ C₂ P₁ P₂ : Matrix ι κ ℝ}
    (hP₁ : P₁ ∈ uotOptimalPlanSet φ τ ε a b C₁) (hP₂ : P₂ ∈ uotOptimalPlanSet φ τ ε a b C₂) :
    |uotValue φ τ ε a b C₁ - uotValue φ τ ε a b C₂| ≤
      max (planTotalMass P₁) (planTotalMass P₂) * ‖C₁ - C₂‖ := by
  have hbdd₁ : BddBelow (uotEnergy φ τ ε a b C₁ '' uotAdmissiblePlanSet φ τ ε a b) :=
    ⟨uotEnergy φ τ ε a b C₁ P₁, by rintro _ ⟨P, hP, rfl⟩; exact hP₁.2 hP⟩
  have hbdd₂ : BddBelow (uotEnergy φ τ ε a b C₂ '' uotAdmissiblePlanSet φ τ ε a b) :=
    ⟨uotEnergy φ τ ε a b C₂ P₂, by rintro _ ⟨P, hP, rfl⟩; exact hP₂.2 hP⟩
  have h12 := (uotValue_sub_le_transportPairing hbdd₁ hP₂).trans
    ((le_abs_self _).trans (abs_transportPairing_le_planTotalMass_mul_norm hP₂.1.1 (C₁ - C₂)))
  have h21 := (uotValue_sub_le_transportPairing hbdd₂ hP₁).trans
    ((le_abs_self _).trans (abs_transportPairing_le_planTotalMass_mul_norm hP₁.1.1 (C₂ - C₁)))
  rw [norm_sub_rev C₂ C₁] at h21
  exact abs_sub_le_iff.mpr
    ⟨h12.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
      h21.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

/-- **Custom Lemma 4 (Global Lipschitz continuity on uniformly bounded costs $0 \le C \le M$)**
(`\label{lemma:Lipschitz}`, `appendix.tex:291-314`). -/
theorem abs_uotValue_sub_le_uotPlanMassBound_mul_norm {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C₁ C₂ : Matrix ι κ ℝ}
    (hC₁0 : ∀ i j, 0 ≤ C₁ i j) (hC₁M : ∀ i j, C₁ i j ≤ M)
    (hC₂0 : ∀ i j, 0 ≤ C₂ i j) (hC₂M : ∀ i j, C₂ i j ≤ M) :
    |uotValue φ τ ε a b C₁ - uotValue φ τ ε a b C₂| ≤
      uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b) * ‖C₁ - C₂‖ := by
  obtain ⟨P₁, hP₁⟩ := nonempty_uotOptimalPlanSet hφ hτ hε hcoerc ha hb hC₁0
  obtain ⟨P₂, hP₂⟩ := nonempty_uotOptimalPlanSet hφ hτ hε hcoerc ha hb hC₂0
  exact (abs_uotValue_sub_le_of_mem_uotOptimalPlanSet hP₁ hP₂).trans
    (mul_le_mul_of_nonneg_right
      (max_le (uotOptimalPlan_totalMass_le hφ hτ hε hcoerc ha hb hC₁0 hC₁M hP₁)
        (uotOptimalPlan_totalMass_le hφ hτ hε hcoerc ha hb hC₂0 hC₂M hP₂)) (norm_nonneg _))

private lemma isLocallyLipschitzAt_of_open_nhds_box {φ : ℝ → ℝ} {τ ε B : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    {C : Matrix ι κ ℝ} {U : Set (Matrix ι κ ℝ)}
    (hU_open : IsOpen U) (hCU : C ∈ U) (hB0 : 0 ≤ B)
    (hU_opt : ∀ C' ∈ U, (uotOptimalPlanSet φ τ ε a b C').Nonempty ∧
      uotOptimalPlanSet φ τ ε a b C' ⊆ uotPlanCompactBox B) :
    VariationalAnalysis.IsLocallyLipschitzAt (uotValue φ τ ε a b) C := by
  let L : ℝ := (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B
  refine ⟨L, ⟨by positivity, U, hU_open.mem_nhds hCU, fun C₁ hC₁ C₂ hC₂ ↦ ?_⟩⟩
  obtain ⟨⟨P₁, hP₁⟩, hsub₁⟩ := hU_opt C₁ hC₁
  obtain ⟨⟨P₂, hP₂⟩, hsub₂⟩ := hU_opt C₂ hC₂
  have hmass_box {P : Matrix ι κ ℝ} (hP : P ∈ uotPlanCompactBox B) : planTotalMass P ≤ L :=
    calc ∑ i : ι, ∑ j : κ, P i j ≤ ∑ _ : ι, ∑ _ : κ, B :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hP i j).2
      _ = L := by simp [Finset.sum_const, nsmul_eq_mul, L]; ring
  exact (abs_uotValue_sub_le_of_mem_uotOptimalPlanSet hP₁ hP₂).trans
    (mul_le_mul_of_nonneg_right (max_le (hmass_box (hsub₁ hP₁)) (hmass_box (hsub₂ hP₂)))
      (norm_nonneg _))

/-- **Custom Lemma 4 (Local Lipschitz continuity of
$C \mapsto \mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C)$ at $C \ge 0$)**
(`\label{lemma:Lipschitz}`, `appendix.tex:291-312`). -/
theorem isLocallyLipschitzAt_uotValue {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j) :
    VariationalAnalysis.IsLocallyLipschitzAt (uotValue φ τ ε a b) C := by
  obtain ⟨U, B, hU_open, hCU, hB0, hU⟩ :=
    exists_open_nhds_uotOptimalPlanSet_subset_box hφ hτ hε hcoerc ha hb hC0
  exact isLocallyLipschitzAt_of_open_nhds_box hU_open hCU hB0 hU

/-- **Custom Lemma 4 (Unconditional local Lipschitz continuity under superlinear penalties)**:
When $\varepsilon > 0$ or $(\tau > 0 \land \phi'_\infty = \infty)$, `uotValue φ τ ε a b` is
locally Lipschitz at **every** matrix $C : \mathrm{Matrix}\;\iota\;\kappa\;\mathbb{R}$. -/
theorem isLocallyLipschitzAt_uotValue_of_superlinear {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hsup : 0 < ε ∨ (0 < τ ∧ recessionConstant φ = ∞))
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (C : Matrix ι κ ℝ) :
    VariationalAnalysis.IsLocallyLipschitzAt (uotValue φ τ ε a b) C := by
  obtain ⟨U, B, hU_open, hCU, hB0, hU⟩ :=
    exists_open_nhds_superlinear_subset_box hφ hτ hε hsup ha hb C
  exact isLocallyLipschitzAt_of_open_nhds_box hU_open hCU hB0 hU

end Papers.arxiv_2103_03606
