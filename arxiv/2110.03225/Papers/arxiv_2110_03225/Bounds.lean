module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinglensana Phanjoubam, Sainkupar Mn
   Mawiong, "On general Sombor index", arXiv:2110.03225, https://arxiv.org/abs/2110.03225, DOI:
   https://doi.org/10.1142/S1793557123500523. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03225.Defs
public import Papers.arxiv_2110_03225.Inequalities
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.TopologicalIndex.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Bounds for the General Sombor Index (`arXiv:2110.03225v1`, §3.1)

This module formalizes Subsection 3.1 (Theorem 3.1, Corollary 3.2, and Theorem 3.3 /
``) of Phanjoubam and Mawiong, *On general Sombor index* (`arXiv:2110.03225v1`),
under standard Lean axioms.

## Main declarations

- **Theorem 3.1 (bounds in terms of $m$ and $F(G)$, plus Case-1 repairs and counterexamples)**:
  `Papers.arxiv_2110_03225.theorem1_lower_of_neg`,
  `Papers.arxiv_2110_03225.theorem1_lower_of_two_lt`,
  `Papers.arxiv_2110_03225.theorem1_eq_at_two`,
  `Papers.arxiv_2110_03225.theorem1_upper_of_Ioo_zero_two`,
  `Papers.arxiv_2110_03225.theorem1_upper`,
  `Papers.arxiv_2110_03225.theorem1_eq_iff_const_deg_sq_sum`,
  `Papers.arxiv_2110_03225.theorem1_eq_iff_isRegular_or_isBiregular`,
  `Papers.arxiv_2110_03225.theorem1_eq_iff_isBiregular_of_not_isRegular`,
  `Papers.arxiv_2110_03225.theorem1_counterexample_alpha_Ioo_one_two`,
  `Papers.arxiv_2110_03225.theorem1_eq_counterexample_regular_nonBipartite`,
  `Papers.arxiv_2110_03225.theorem1_eq_counterexample_at_two`,
  `Papers.arxiv_2110_03225.theorem1_eq_counterexample_disconnected`.
- **Corollary 3.2 (bounds in terms of $n$ and $m$, plus Case-1 repairs and counterexamples)**:
  `Papers.arxiv_2110_03225.corollary2_lower_of_pos`,
  `Papers.arxiv_2110_03225.corollary2_eq_iff_isRegular_of_pos`,
  `Papers.arxiv_2110_03225.corollary2_counterexample_neg_lt`,
  `Papers.arxiv_2110_03225.corollary2_counterexample_neg_gt`,
  `Papers.arxiv_2110_03225.corollary2_counterexample_Ioo_zero_one`.
- **Theorem 3.3 (``, bounds in terms of $F(G)$, $n$, and $m$)**:
  `Papers.arxiv_2110_03225.theorem2_part1_le`,
  `Papers.arxiv_2110_03225.theorem2_part1_eq_iff_card_edgeFinset_le_one`,
  `Papers.arxiv_2110_03225.theorem2_part1_eq_iff`,
  `Papers.arxiv_2110_03225.theorem2_part1`,
  `Papers.arxiv_2110_03225.theorem2_part2_le`,
  `Papers.arxiv_2110_03225.theorem2_part2_eq_iff`,
  `Papers.arxiv_2110_03225.theorem2_part2_eq_iff_iso_completeGraph_two`,
  `Papers.arxiv_2110_03225.theorem2_part2`,
  `Papers.arxiv_2110_03225.theorem2_part3_le`,
  `Papers.arxiv_2110_03225.theorem2_part3_eq_iff`,
  `Papers.arxiv_2110_03225.theorem2_part3`.

## Source correspondence

- `main.tex` lines 154–169 (Theorem 3.1): `theorem1_*`.
- `main.tex` lines 171–177 (Corollary 3.2): `corollary2_*`.
- `main.tex` lines 179–194 (Theorem 3.3, ``): `theorem2_part1*`,
  `theorem2_part2*`, `theorem2_part3*`.

## Formalization Notes

Two Case-1 errata in Subsection 3.1 are proved with concrete counterexamples and sharp repairs:
- In Theorem 3.1 (`main.tex` lines 154–169), the convexity/concavity threshold is on the exponent
  $\alpha / 2$ rather than $\alpha$: the upper bound $SO_\alpha(G) \le m^{1-\alpha/2}
  F(G)^{\alpha/2}$ holds on all of $(0, 2)$ (so the claimed lower bound fails on $(1, 2)$,
  witnessed by $P_4$ at $\alpha = 3/2$), equality holds identically at $\alpha = 2$ (witnessed by
  $P_4$), and for $\alpha \notin \{0, 2\}$ equality on connected graphs holds iff $G$ is regular
  or bi-regular ($K_3$ achieves equality while not being bi-regular).
- In Corollary 3.2 (`main.tex` lines 171–177), the bound $SO_\alpha(G) \ge 8^{\alpha/2} m^{1+\alpha}
  n^{-\alpha}$ (equality iff $G$ is regular) holds for all $\alpha > 0$ (including $(0, 1)$,
  witnessed by $P_3$ at $\alpha = 1/2$), whereas for $\alpha < 0$ neither inequality holds in
  general (witnessed at $\alpha = -2$ by $P_3$ for $<$ and $K_3 \oplus K_2$ for $>$).
-/

public section

namespace Papers.arxiv_2110_03225

open SimpleGraph
open scoped Finset

section AnalyticHelpers

private noncomputable def edgeDegSqSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2,
    fun _ _ ↦ by dsimp only; rw [add_comm]⟩

private lemma edgeDegSqSum_mk {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    edgeDegSqSum G s(u, v) = (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 := rfl

private lemma edgeDegSqSum_pos_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    0 < edgeDegSqSum G e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hu : 1 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have hv : 1 ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
    rw [edgeDegSqSum_mk]; positivity

private lemma generalSomborIndex_eq_sum_edgeDegSqSum_rpow {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    generalSomborIndex G α = ∑ e ∈ G.edgeFinset, edgeDegSqSum G e ^ (α / 2) := by
  rw [generalSomborIndex_eq_sum_edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => rfl

private lemma sum_edgeDegSqSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, edgeDegSqSum G e = G.forgottenIndex := by
  rw [← generalSomborIndex_two G, generalSomborIndex_eq_sum_edgeDegSqSum_rpow G 2]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

private lemma forgottenIndex_pos_of_one_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) : 0 < G.forgottenIndex := by
  rw [← sum_edgeDegSqSum G]
  exact Finset.sum_pos (fun _ he ↦ edgeDegSqSum_pos_of_mem he) (Finset.card_pos.mp hm)

private lemma edgeDegSqSum_eq_const_iff_forall_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, edgeDegSqSum G e₁ = edgeDegSqSum G e₂) ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
        (G.degree u₁ : ℝ) ^ 2 + (G.degree v₁ : ℝ) ^ 2 =
          (G.degree u₂ : ℝ) ^ 2 + (G.degree v₂ : ℝ) ^ 2 := by
  constructor
  · intro h u₁ v₁ u₂ v₂ h1 h2
    exact h s(u₁, v₁) (G.mem_edgeFinset.mpr h1) s(u₂, v₂) (G.mem_edgeFinset.mpr h2)
  · intro h e₁ he₁ e₂ he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ => exact h (G.mem_edgeFinset.mp he₁) (G.mem_edgeFinset.mp he₂)

private lemma strictConvexOn_rpow_Ioi_of_neg {q : ℝ} (hq : q < 0) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi (0 : ℝ))
    (fun x hx ↦ (Real.continuousAt_rpow_const x q (Or.inl (ne_of_gt hx))).continuousWithinAt)
    fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  have hderiv_eq : deriv (fun t : ℝ ↦ t ^ q) =ᶠ[nhds x] fun t : ℝ ↦ q * t ^ (q - 1) := by
    filter_upwards [Ioi_mem_nhds hx_pos] with t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ q * t ^ (q - 1)) (q * ((q - 1) * x ^ (q - 1 - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).const_mul q
  have hiter : deriv^[2] (fun t : ℝ ↦ t ^ q) x = q * ((q - 1) * x ^ (q - 1 - 1)) := by
    change deriv (deriv fun t : ℝ ↦ t ^ q) x = _
    rw [Filter.EventuallyEq.deriv_eq hderiv_eq, hd2.deriv]
  rw [hiter]
  have hqq : 0 < q * (q - 1) := mul_pos_of_neg_of_neg hq (by linarith)
  have hpow : 0 < x ^ (q - 1 - 1) := Real.rpow_pos_of_pos hx_pos _
  nlinarith

private lemma rpow_add_lt_add_rpow {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp1 : p < 1) :
    (a + b) ^ p < a ^ p + b ^ p := by
  have hab : 0 < a + b := add_pos ha hb
  have habp : 0 < (a + b) ^ p := Real.rpow_pos_of_pos hab p
  have ha_lt : a / (a + b) < (a / (a + b)) ^ p := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
      (div_pos ha hab) ((div_lt_one hab).mpr (by linarith)) hp1
  have hb_lt : b / (a + b) < (b / (a + b)) ^ p := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
      (div_pos hb hab) ((div_lt_one hab).mpr (by linarith)) hp1
  rw [Real.div_rpow ha.le hab.le] at ha_lt
  rw [Real.div_rpow hb.le hab.le] at hb_lt
  have h1 : a / (a + b) + b / (a + b) = 1 := by field_simp
  have hsum : 1 < (a ^ p + b ^ p) / (a + b) ^ p := by
    linarith [add_div (a ^ p) (b ^ p) ((a + b) ^ p)]
  exact (one_lt_div habp).mp hsum

private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg hs0) hp0.le hp1).trans (add_le_add_right (ih hs0) _)

private lemma rpow_sum_lt_sum_rpow_of_two_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (hs : 2 ≤ #s) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ i ∈ s, f i) ^ p < ∑ i ∈ s, f i ^ p := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #s)
  have hrest_pos : 0 < ∑ i ∈ s.erase a, f i :=
    Finset.sum_pos (fun i hi ↦ hf i (Finset.mem_of_mem_erase hi))
      ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩⟩
  have hlt := rpow_add_lt_add_rpow (hf a ha) hrest_pos hp1
  have hle := rpow_sum_le_sum_rpow (s.erase a) f
    (fun i hi ↦ (hf i (Finset.mem_of_mem_erase hi)).le) hp0 hp1.le
  rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase s (fun i ↦ f i ^ p) ha]
  linarith

private lemma regular_m_and_d {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) (hreg : G.IsRegular) :
    ∃ d : ℕ, 1 ≤ d ∧ G.IsRegularOfDegree d ∧
      (Fintype.card V : ℝ) * (d : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
  obtain ⟨d, hd⟩ := hreg
  have hsum : Fintype.card V * d = 2 * #G.edgeFinset := by
    have h := G.sum_degrees_eq_twice_card_edges
    have h' : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hd.degree_eq]
    omega
  have hd_pos : 1 ≤ d := by
    by_contra h0; have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hsum; omega
  exact ⟨d, hd_pos, hd, by exact_mod_cast hsum⟩

private lemma theorem1_jensen_setup {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) (α : ℝ) :
    let m : ℝ := #G.edgeFinset
    0 < m ∧ 0 < G.forgottenIndex ∧
      ∑ e ∈ G.edgeFinset, edgeDegSqSum G e / m = G.forgottenIndex / m ∧
      (1 / m) * ∑ e ∈ G.edgeFinset, edgeDegSqSum G e ^ (α / 2) =
        generalSomborIndex G α / m ∧
      (G.forgottenIndex / m) ^ (α / 2) * m =
        m ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) := by
  intro m
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm
  have hF_pos : 0 < G.forgottenIndex := forgottenIndex_pos_of_one_le hm
  refine ⟨hm_pos, hF_pos, by rw [← Finset.sum_div, sum_edgeDegSqSum],
    by rw [← generalSomborIndex_eq_sum_edgeDegSqSum_rpow, one_div, inv_mul_eq_div], ?_⟩
  rw [Real.div_rpow hF_pos.le hm_pos.le, Real.rpow_sub hm_pos, Real.rpow_one]
  field_simp

private lemma theorem1_convex_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) {α : ℝ}
    (hconv : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ (α / 2))) :
    ((#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) ≤
      generalSomborIndex G α) ∧
    (generalSomborIndex G α =
      (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
        (G.degree u₁ : ℝ) ^ 2 + (G.degree v₁ : ℝ) ^ 2 =
          (G.degree u₂ : ℝ) ^ 2 + (G.degree v₂ : ℝ) ^ 2) := by
  obtain ⟨hm_pos, _, hmean, hrhs, hpow⟩ := theorem1_jensen_setup hm α
  have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp hm
  have hmem : ∀ e ∈ G.edgeFinset, edgeDegSqSum G e ∈ Set.Ioi (0 : ℝ) :=
    fun _ he ↦ edgeDegSqSum_pos_of_mem he
  have hle := strictConvexOn_finset_mean_le hconv hne hmem
  rw [hmean, hrhs] at hle
  have hle' := mul_le_mul_of_nonneg_right hle hm_pos.le
  rw [hpow, div_mul_cancel₀ _ hm_pos.ne'] at hle'
  refine ⟨hle', ?_⟩
  have heq := strictConvexOn_finset_mean_eq_iff hconv hne hmem
  rw [hmean, hrhs] at heq
  rw [← edgeDegSqSum_eq_const_iff_forall_adj, ← heq]
  constructor
  · intro h
    have hmul := congrArg (· / (#G.edgeFinset : ℝ)) h
    rw [← hpow, mul_div_cancel_right₀ _ hm_pos.ne'] at hmul
    exact hmul.symm
  · intro h
    have hmul := congrArg (· * (#G.edgeFinset : ℝ)) h
    rw [hpow, div_mul_cancel₀ _ hm_pos.ne'] at hmul
    exact hmul.symm

private lemma theorem1_concave_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (generalSomborIndex G α ≤
      (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2)) ∧
    (generalSomborIndex G α =
      (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
        (G.degree u₁ : ℝ) ^ 2 + (G.degree v₁ : ℝ) ^ 2 =
          (G.degree u₂ : ℝ) ^ 2 + (G.degree v₂ : ℝ) ^ 2) := by
  have hconv : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -(x ^ (α / 2))) :=
    (Real.strictConcaveOn_rpow (by linarith) (by linarith)).neg.subset
      (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  obtain ⟨hm_pos, _, hmean, hrhs, hpow⟩ := theorem1_jensen_setup hm α
  have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp hm
  have hmem : ∀ e ∈ G.edgeFinset, edgeDegSqSum G e ∈ Set.Ioi (0 : ℝ) :=
    fun _ he ↦ edgeDegSqSum_pos_of_mem he
  have hge := strictConvexOn_neg_finset_mean_ge hconv hne hmem
  rw [hmean, hrhs] at hge
  have hge' := mul_le_mul_of_nonneg_right hge hm_pos.le
  rw [hpow, div_mul_cancel₀ _ hm_pos.ne'] at hge'
  refine ⟨hge', ?_⟩
  have heq := strictConvexOn_neg_finset_mean_eq_iff hconv hne hmem
  rw [hmean, hrhs] at heq
  rw [← edgeDegSqSum_eq_const_iff_forall_adj, ← heq]
  constructor
  · intro h
    have hmul := congrArg (· / (#G.edgeFinset : ℝ)) h
    rw [← hpow, mul_div_cancel_right₀ _ hm_pos.ne'] at hmul
    exact hmul.symm
  · intro h
    have hmul := congrArg (· * (#G.edgeFinset : ℝ)) h
    rw [hpow, div_mul_cancel₀ _ hm_pos.ne'] at hmul
    exact hmul.symm

end AnalyticHelpers

/-! ### 1. Theorem 3.1: Bounds in Terms of $m$ and $F(G)$ -/

section Theorem1

/-- Lower bound of Theorem 3.1 for $\alpha < 0$:
$m^{1 - \alpha / 2} F(G)^{\alpha / 2} \le SO_\alpha(G)$. -/
theorem theorem1_lower_of_neg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα : α < 0) :
    (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) ≤
      generalSomborIndex G α :=
  (theorem1_convex_aux hm (strictConvexOn_rpow_Ioi_of_neg (by linarith))).1

/-- Sharp lower bound of Theorem 3.1 for $\alpha > 2$:
$m^{1 - \alpha / 2} F(G)^{\alpha / 2} \le SO_\alpha(G)$. -/
theorem theorem1_lower_of_two_lt {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα : 2 < α) :
    (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) ≤
      generalSomborIndex G α :=
  (theorem1_convex_aux hm
    ((strictConvexOn_rpow (by linarith)).subset (Set.Ioi_subset_Ici le_rfl)
      (convex_Ioi (0 : ℝ)))).1

/-- At the boundary exponent $\alpha = 2$, Theorem 3.1 holds identically with equality for every
graph `G`. -/
theorem theorem1_eq_at_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    generalSomborIndex G 2 =
      (#G.edgeFinset : ℝ) ^ (1 - (2 : ℝ) / 2) * G.forgottenIndex ^ ((2 : ℝ) / 2) := by
  rw [generalSomborIndex_two, show (1 - (2 : ℝ) / 2 : ℝ) = 0 by norm_num, Real.rpow_zero,
    show ((2 : ℝ) / 2 : ℝ) = 1 by norm_num, Real.rpow_one, one_mul]

/-- Sharp upper bound of Theorem 3.1 across the full concavity range $0 < \alpha < 2$:
$SO_\alpha(G) \le m^{1 - \alpha / 2} F(G)^{\alpha / 2}$. -/
theorem theorem1_upper_of_Ioo_zero_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    generalSomborIndex G α ≤
      (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) :=
  (theorem1_concave_aux hm hα0 hα2).1

/-- Upper bound of Theorem 3.1 specialized to $0 < \alpha < 1$. -/
theorem theorem1_upper {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    generalSomborIndex G α ≤
      (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) :=
  theorem1_upper_of_Ioo_zero_two G hm hα0 (by linarith)

/-- Sharp equality characterization in Theorem 3.1 for all $\alpha \notin \{0, 2\}$: equality holds
if and only if $d_G(u)^2 + d_G(v)^2$ is constant across all edges of `G`. -/
theorem theorem1_eq_iff_const_deg_sq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) :
    generalSomborIndex G α =
      (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
        (G.degree u₁ : ℝ) ^ 2 + (G.degree v₁ : ℝ) ^ 2 =
          (G.degree u₂ : ℝ) ^ 2 + (G.degree v₂ : ℝ) ^ 2 := by
  rcases lt_or_gt_of_ne hα0 with hneg | hpos
  · exact (theorem1_convex_aux hm (strictConvexOn_rpow_Ioi_of_neg (by linarith))).2
  · rcases lt_or_gt_of_ne hα2 with hlt2 | hgt2
    · exact (theorem1_concave_aux hm hpos hlt2).2
    · exact (theorem1_convex_aux hm
        ((strictConvexOn_rpow (by linarith)).subset (Set.Ioi_subset_Ici le_rfl)
          (convex_Ioi (0 : ℝ)))).2

/-- Sharp connected equality characterization for Theorem 3.1 ($\alpha \notin \{0, 2\}$): equality
holds if and only if `G` is regular or bi-regular. -/
theorem theorem1_eq_iff_isRegular_or_isBiregular {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hm : 1 ≤ #G.edgeFinset) {α : ℝ}
    (hα0 : α ≠ 0) (hα2 : α ≠ 2) :
    generalSomborIndex G α =
      (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) ↔
      G.IsRegular ∨ IsBiregular G := by
  rw [theorem1_eq_iff_const_deg_sq_sum G hm hα0 hα2, ← const_deg_sq_sum_iff_forall_adj,
    const_deg_sq_sum_iff_isRegular_or_isBiregular hconn]

/-- For a connected non-regular graph and $\alpha \notin \{0, 2\}$, equality in Theorem 3.1 holds
if and only if `G` is bi-regular. -/
theorem theorem1_eq_iff_isBiregular_of_not_isRegular {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hnreg : ¬ G.IsRegular)
    (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) :
    generalSomborIndex G α =
      (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) ↔
      IsBiregular G := by
  rw [theorem1_eq_iff_isRegular_or_isBiregular G hconn hm hα0 hα2]
  simp only [hnreg, false_or]

private lemma card_edgeFinset_pathGraph_of_three_le {l : ℕ} (hl : 3 ≤ l) :
    (#(pathGraph l).edgeFinset : ℝ) = (l : ℝ) - 1 := by
  have h := SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hl
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  rw [SimpleGraph.edgeDegreeSum_const, mul_one] at h; linarith

private lemma one_le_card_edgeFinset_pathGraph {l : ℕ} (hl : 3 ≤ l) :
    1 ≤ #(pathGraph l).edgeFinset := by
  have hr := card_edgeFinset_pathGraph_of_three_le hl
  have hl_r : (3 : ℝ) ≤ l := Nat.cast_le.mpr hl
  exact_mod_cast (by linarith : (1 : ℝ) ≤ #(pathGraph l).edgeFinset)

/-- Case-1 counterexample to Theorem 3.1 for $\alpha \in (1, 2)$: on `pathGraph 4` ($P_4$) with
$\alpha = 3/2 > 1$, the reverse strict inequality $SO_{3/2}(P_4) < m^{1 - 3/4} F(P_4)^{3/4}$
holds. -/
theorem theorem1_counterexample_alpha_Ioo_one_two :
    (pathGraph 4).Connected ∧ 1 ≤ #(pathGraph 4).edgeFinset ∧ (1 : ℝ) < 3 / 2 ∧
      generalSomborIndex (pathGraph 4) (3 / 2) <
        (#(pathGraph 4).edgeFinset : ℝ) ^ (1 - (3 / 2 : ℝ) / 2) *
          (pathGraph 4).forgottenIndex ^ ((3 / 2 : ℝ) / 2) := by
  have hm := one_le_card_edgeFinset_pathGraph (l := 4) (by decide)
  have hle := theorem1_upper_of_Ioo_zero_two (pathGraph 4) hm (α := 3 / 2)
    (by norm_num) (by norm_num)
  refine ⟨connected_pathGraph.mpr (by decide), hm, by norm_num, lt_of_le_of_ne hle ?_⟩
  intro heq
  have hconst := (theorem1_eq_iff_const_deg_sq_sum (pathGraph 4) hm
    (by norm_num) (by norm_num)).mp heq
    (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 4).Adj ⟨0, by decide⟩ ⟨1, by decide⟩)
    (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 4).Adj ⟨1, by decide⟩ ⟨2, by decide⟩)
  rw [degree_pathGraph_zero (by decide),
    degree_pathGraph_of_interior (i := ⟨1, by decide⟩) (by decide) (by decide),
    degree_pathGraph_of_interior (i := ⟨2, by decide⟩) (by decide) (by decide)] at hconst
  norm_num at hconst

/-- Case-1 counterexample to Theorem 3.1's equality claim: the connected regular non-bipartite
graph $K_3$ achieves equality for all $\alpha \in \mathbb{R}$, yet is not bi-regular. -/
theorem theorem1_eq_counterexample_regular_nonBipartite :
    1 ≤ #(⊤ : SimpleGraph (Fin 3)).edgeFinset ∧ (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (∀ α : ℝ, generalSomborIndex (⊤ : SimpleGraph (Fin 3)) α =
        (#(⊤ : SimpleGraph (Fin 3)).edgeFinset : ℝ) ^ (1 - α / 2) *
          (⊤ : SimpleGraph (Fin 3)).forgottenIndex ^ (α / 2)) ∧
      ¬ IsBiregular (⊤ : SimpleGraph (Fin 3)) := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  have hm_card : #K3.edgeFinset = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two]; decide
  have hm : 1 ≤ #K3.edgeFinset := by omega
  have hconn : K3.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    rcases eq_or_ne u v with rfl | huv
    · exact Reachable.refl u
    · exact Adj.reachable (by simp [K3, huv])
  have hreg : K3.IsRegularOfDegree 2 := IsRegularOfDegree.top
  refine ⟨hm, hconn, fun α ↦ ?_, ?_⟩
  · have hSO := generalSomborIndex_of_isRegularOfDegree K3 hreg (by decide) α
    have hF : K3.forgottenIndex = 24 := by
      rw [← generalSomborIndex_two K3,
        generalSomborIndex_of_isRegularOfDegree K3 hreg (by decide) 2, hm_card]
      norm_num
    have h24 : (24 : ℝ) ^ (α / 2) = (3 : ℝ) ^ (α / 2) * 2 ^ (3 * (α / 2)) := by
      rw [show (24 : ℝ) = 3 * 2 ^ (3 : ℝ) by norm_num, Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul (by norm_num)]
    rw [hSO, hF, hm_card, Nat.cast_ofNat, h24]
    calc (2 : ℝ) ^ (α / 2) * 3 * (2 : ℝ) ^ α
        = 3 * ((2 : ℝ) ^ (α / 2) * 2 ^ α) := by ring
      _ = (3 : ℝ) ^ (1 : ℝ) * 2 ^ (3 * (α / 2)) := by
          rw [← Real.rpow_add (by norm_num), Real.rpow_one]; congr 2; ring
      _ = ((3 : ℝ) ^ (1 - α / 2) * 3 ^ (α / 2)) * 2 ^ (3 * (α / 2)) := by
          rw [← Real.rpow_add (by norm_num), show 1 - α / 2 + α / 2 = 1 by ring]
      _ = (3 : ℝ) ^ (1 - α / 2) * (3 ^ (α / 2) * 2 ^ (3 * (α / 2))) := by ring
  · rw [isBiregular_def]
    rintro ⟨_, A, B, _, _, _, hbp, _, _⟩
    have h01 : K3.Adj 0 1 := by decide
    have h12 : K3.Adj 1 2 := by decide
    have h02 : K3.Adj 0 2 := by decide
    rcases hbp.mem_of_adj h01 with ⟨h0A, h1B⟩ | ⟨h0B, h1A⟩
    · have h2A : (2 : Fin 3) ∈ A := (hbp.mem_of_adj h12).elim
        (fun ⟨h1A, _⟩ ↦ absurd h1A (Set.disjoint_right.mp hbp.disjoint h1B)) (·.2)
      have h2B : (2 : Fin 3) ∈ B := (hbp.mem_of_adj h02).elim (·.2)
        (fun ⟨h0B, _⟩ ↦ absurd h0B (Set.disjoint_left.mp hbp.disjoint h0A))
      exact Set.disjoint_left.mp hbp.disjoint h2A h2B
    · have h2B : (2 : Fin 3) ∈ B := (hbp.mem_of_adj h12).elim (·.2)
        (fun ⟨h1B, _⟩ ↦ absurd h1B (Set.disjoint_left.mp hbp.disjoint h1A))
      have h2A : (2 : Fin 3) ∈ A := (hbp.mem_of_adj h02).elim (·.2) |> fun _ ↦
        (hbp.mem_of_adj h02).elim (fun ⟨h0A, _⟩ ↦ absurd h0A
          (Set.disjoint_right.mp hbp.disjoint h0B)) (·.2)
      exact Set.disjoint_left.mp hbp.disjoint h2A h2B

/-- Case-1 counterexample to Theorem 3.1's equality claim at $\alpha = 2$: `pathGraph 4` ($P_4$)
achieves equality at $\alpha = 2$, yet is neither regular nor bi-regular. -/
theorem theorem1_eq_counterexample_at_two :
    (pathGraph 4).Connected ∧ 1 ≤ #(pathGraph 4).edgeFinset ∧
      generalSomborIndex (pathGraph 4) 2 =
        (#(pathGraph 4).edgeFinset : ℝ) ^ (1 - (2 : ℝ) / 2) *
          (pathGraph 4).forgottenIndex ^ ((2 : ℝ) / 2) ∧
      ¬ (pathGraph 4).IsRegular ∧ ¬ IsBiregular (pathGraph 4) := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph.mpr (by decide)
  have hm := one_le_card_edgeFinset_pathGraph (l := 4) (by decide)
  have hd0 : (pathGraph 4).degree ⟨0, by decide⟩ = 1 := degree_pathGraph_zero (by decide)
  have hd1 : (pathGraph 4).degree ⟨1, by decide⟩ = 2 :=
    degree_pathGraph_of_interior (by decide) (by decide)
  have hd2 : (pathGraph 4).degree ⟨2, by decide⟩ = 2 :=
    degree_pathGraph_of_interior (by decide) (by decide)
  have hnreg : ¬ (pathGraph 4).IsRegular := by
    rintro ⟨d, hd⟩; have h0 := hd ⟨0, by decide⟩; have h1 := hd ⟨1, by decide⟩; omega
  have hnbi : ¬ IsBiregular (pathGraph 4) := by
    intro hbi
    rcases (const_deg_sq_sum_iff_isRegular_or_isBiregular hconn).mpr (Or.inr hbi) with ⟨c, hc⟩
    have h01 := hc (pathGraph_adj.mpr (Or.inl rfl) :
      (pathGraph 4).Adj ⟨0, by decide⟩ ⟨1, by decide⟩)
    have h12 := hc (pathGraph_adj.mpr (Or.inl rfl) :
      (pathGraph 4).Adj ⟨1, by decide⟩ ⟨2, by decide⟩)
    rw [hd0, hd1] at h01
    rw [hd1, hd2] at h12
    norm_num at h01 h12
    linarith
  exact ⟨hconn, hm, theorem1_eq_at_two (pathGraph 4), hnreg, hnbi⟩

/-- Case-1 counterexample showing why Theorem 3.1's equality clause requires connectedness even
when regular graphs are included: $K_2 \oplus K_1$ achieves equality for all
$\alpha \in \mathbb{R}$, yet is neither regular nor bi-regular. -/
theorem theorem1_eq_counterexample_disconnected :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))
    1 ≤ #G.edgeFinset ∧
      (∀ α : ℝ, generalSomborIndex G α =
        (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2)) ∧
      ¬ G.IsRegular ∧ ¬ IsBiregular G := by
  dsimp only
  let K2 : SimpleGraph (Fin 2) := ⊤
  let K1 : SimpleGraph (Fin 1) := ⊥
  let G := K2 ⊕g K1
  have hm2 : (#K2.edgeFinset : ℝ) = 1 := by
    rw [card_edgeFinset_top_eq_card_choose_two]; norm_num
  have hreg2 : K2.IsRegularOfDegree 1 := IsRegularOfDegree.top
  have hSO2 : ∀ α : ℝ, generalSomborIndex K2 α = (2 : ℝ) ^ (α / 2) := fun α ↦ by
    rw [generalSomborIndex_of_isRegularOfDegree K2 hreg2 (by decide) α, hm2]
    norm_num
  have hSO : ∀ α : ℝ, generalSomborIndex G α = (2 : ℝ) ^ (α / 2) := fun α ↦ by
    rw [generalSomborIndex_sum K2 K1 α, hSO2 α, generalSomborIndex_bot, add_zero]
  have hm_real : (#G.edgeFinset : ℝ) = 1 := by
    have h0 := hSO 0
    rw [generalSomborIndex_zero, zero_div, Real.rpow_zero] at h0
    exact h0
  have hm : 1 ≤ #G.edgeFinset := by
    exact_mod_cast (by rw [hm_real] : (1 : ℝ) ≤ #G.edgeFinset)
  have hF : G.forgottenIndex = 2 := by
    rw [← generalSomborIndex_two G, hSO 2]
    norm_num
  have hnreg : ¬ G.IsRegular := by
    rintro ⟨d, hd⟩
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hsum' : ∑ v : Fin 2 ⊕ Fin 1, G.degree v = 3 * d := by
      simp [hd.degree_eq]
    have hcongr :
        (∑ v : Fin 2 ⊕ Fin 1, G.degree v) =
          ∑ v : Fin 2 ⊕ Fin 1,
            @SimpleGraph.degree _ G v (Subtype.fintype (Membership.mem (G.neighborSet v))) :=
      Finset.sum_congr rfl fun v _ ↦ congrArg (@SimpleGraph.degree _ G v) (Subsingleton.elim _ _)
    have hm_nat : #G.edgeFinset = 1 := by exact_mod_cast hm_real
    omega
  have hnconn : ¬ G.Connected := by
    intro hconn
    obtain ⟨w⟩ := hconn.preconnected (.inl 0) (.inr 0)
    have hno :
        ∀ {x y : Fin 2 ⊕ Fin 1}, G.Walk x y → ∀ a b, x = .inl a → y = .inr b → False := by
      intro x y w
      induction w with
      | nil => intro a b h1 h2; cases h1.symm.trans h2
      | @cons x z y hadj _ ih =>
        intro a b rfl h2
        rcases z with z | z
        · exact ih z b rfl h2
        · simp [G] at hadj
    exact hno w 0 0 rfl rfl
  refine ⟨hm, fun α ↦ ?_, hnreg, fun hbi ↦ hnconn hbi.connected⟩
  rw [hSO α, hm_real, hF, Real.one_rpow, one_mul]

end Theorem1

/-! ### 2. Corollary 3.2: Bounds in Terms of $n$ and $m$ -/

section Corollary2

private lemma corollary2_eq_of_isRegular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset)
    (hreg : G.IsRegular) (α : ℝ) :
    generalSomborIndex G α =
      (8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) := by
  have : Nonempty V := by obtain ⟨e, _⟩ := Finset.card_pos.mp hm; exact ⟨e.out.1⟩
  obtain ⟨d, hd_pos, hd, hnd⟩ := regular_m_and_d hm hreg
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : (0 : ℝ) < #G.edgeFinset := Nat.cast_pos.mpr hm
  have hd_eq : (d : ℝ) = 2 * (#G.edgeFinset : ℝ) / Fintype.card V :=
    eq_div_of_mul_eq hn.ne' (by linarith)
  rw [generalSomborIndex_of_isRegularOfDegree G hd hd_pos α, hd_eq,
    Real.div_rpow (by positivity) hn.le, Real.mul_rpow (by positivity) hm_pos.le,
    Real.rpow_neg hn.le]
  have h8 : (8 : ℝ) ^ (α / 2) = 2 ^ (α / 2) * 2 ^ α := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1; ring
  have hm1 : (#G.edgeFinset : ℝ) ^ (1 + α) = #G.edgeFinset * (#G.edgeFinset : ℝ) ^ α := by
    rw [Real.rpow_add hm_pos, Real.rpow_one]
  rw [h8, hm1]; ring

private lemma pair_rpow_half_ge {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα2 : α < 2) :
    (2 : ℝ) ^ (α / 2 - 1) * (a ^ α + b ^ α) ≤ (a ^ 2 + b ^ 2) ^ (α / 2) := by
  have hj := (Real.strictConcaveOn_rpow (by linarith) (by linarith : α / 2 < 1)).concaveOn.2
    (sq_nonneg a) (sq_nonneg b) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hj
  have ha2 : (a ^ 2) ^ (α / 2) = a ^ α := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]; congr 1; ring
  have hb2 : (b ^ 2) ^ (α / 2) = b ^ α := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb]; congr 1; ring
  rw [ha2, hb2] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (α / 2))
  have hleft : (2 : ℝ) ^ (α / 2) * ((1 / 2) * a ^ α + (1 / 2) * b ^ α) =
      (2 : ℝ) ^ (α / 2 - 1) * (a ^ α + b ^ α) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  have hright : (2 : ℝ) ^ (α / 2) * ((1 / 2) * a ^ 2 + (1 / 2) * b ^ 2) ^ (α / 2) =
      (a ^ 2 + b ^ 2) ^ (α / 2) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]; congr 1; ring
  linarith

private lemma corollary2_Ioo_zero_two_aux {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ((8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) ≤
      generalSomborIndex G α) ∧
    (generalSomborIndex G α =
      (8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) ↔
      G.IsRegular) := by
  have : Nonempty V := by obtain ⟨e, _⟩ := Finset.card_pos.mp hm; exact ⟨e.out.1⟩
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : (0 : ℝ) < #G.edgeFinset := Nat.cast_pos.mpr hm
  have hSO_ge : (2 : ℝ) ^ (α / 2 - 1) * ∑ u : V, (G.degree u : ℝ) ^ (1 + α) ≤
      generalSomborIndex G α := by
    rw [generalSomborIndex_def, SimpleGraph.generalSomborIndex_def]
    have hsum_v : ∑ u : V, (G.degree u : ℝ) ^ (1 + α) =
        G.edgeDegreeSum (fun x y ↦ (x : ℝ) ^ α + (y : ℝ) ^ α) (fun _ _ ↦ add_comm _ _) := by
      rw [G.edgeDegreeSum_add_eq_sum_degree_mul (fun x : ℕ ↦ (x : ℝ) ^ α)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rcases Nat.eq_zero_or_pos (G.degree u) with h0 | hpos
      · simp [h0, Real.zero_rpow (by linarith : 1 + α ≠ 0)]
      · rw [Real.rpow_add (Nat.cast_pos.mpr hpos), Real.rpow_one]
    rw [hsum_v, ← G.edgeDegreeSum_mul_left ((2 : ℝ) ^ (α / 2 - 1))]
    exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦
      pair_rpow_half_ge (Nat.cast_nonneg _) (Nat.cast_nonneg _) hα0 hα2
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (1 + α)) :=
    strictConvexOn_rpow (by linarith)
  have hj := strictConvexOn_finset_mean_le hconv (Finset.univ_nonempty (α := V))
    (x := fun u : V ↦ (G.degree u : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  simp only [Finset.card_univ] at hj
  have hdeg_sum : ∑ u : V, (G.degree u : ℝ) / (Fintype.card V : ℝ) =
      2 * (#G.edgeFinset : ℝ) / Fintype.card V := by
    rw [← Finset.sum_div]; congr 1
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdeg_sum] at hj
  have hj_mul : (Fintype.card V : ℝ) * (2 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ (1 + α) ≤
      ∑ u : V, (G.degree u : ℝ) ^ (1 + α) := by
    have h1 := mul_le_mul_of_nonneg_left hj hn.le
    have h2 : (Fintype.card V : ℝ) * ((1 / (Fintype.card V : ℝ)) *
        ∑ u : V, (G.degree u : ℝ) ^ (1 + α)) = ∑ u : V, (G.degree u : ℝ) ^ (1 + α) := by
      field_simp
    linarith
  have hbase : (Fintype.card V : ℝ) * (2 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ (1 + α) =
      (2 : ℝ) ^ (1 + α) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) := by
    rw [Real.div_rpow (by positivity) hn.le, Real.mul_rpow (by positivity) hm_pos.le,
      Real.rpow_add hn, Real.rpow_one, Real.rpow_neg hn.le]
    field_simp
  have hcomb : (8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) =
      (2 : ℝ) ^ (α / 2 - 1) *
        ((Fintype.card V : ℝ) * (2 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ (1 + α)) := by
    rw [hbase]
    have h2 : (8 : ℝ) ^ (α / 2) = (2 : ℝ) ^ (α / 2 - 1) * (2 : ℝ) ^ (1 + α) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity)]
      congr 1; ring
    rw [h2]; ring
  have hchain :
      (8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) ≤
        generalSomborIndex G α := by
    rw [hcomb]; exact (mul_le_mul_of_nonneg_left hj_mul (by positivity)).trans hSO_ge
  refine ⟨hchain, ⟨fun heq ↦ ?_, fun hreg ↦ corollary2_eq_of_isRegular G hm hreg α⟩⟩
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (α / 2 - 1) := by positivity
  have hmul_le1 := mul_le_mul_of_nonneg_left hj_mul h2_pos.le
  have hmul_le2 : (2 : ℝ) ^ (α / 2 - 1) * ∑ u : V, (G.degree u : ℝ) ^ (1 + α) ≤
      (2 : ℝ) ^ (α / 2 - 1) *
        ((Fintype.card V : ℝ) * (2 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ (1 + α)) :=
    hSO_ge.trans (heq.trans hcomb).le
  have hsum_eq := (mul_right_inj' h2_pos.ne').mp (le_antisymm hmul_le2 hmul_le1)
  have hj_eq : (∑ u : V, (G.degree u : ℝ) / (Fintype.card V : ℝ)) ^ (1 + α) =
      (1 / (Fintype.card V : ℝ)) * ∑ u : V, (G.degree u : ℝ) ^ (1 + α) := by
    rw [hdeg_sum]
    have hdiv := congrArg (· / (Fintype.card V : ℝ)) hsum_eq
    field_simp at hdiv ⊢
    exact hdiv.symm
  have hconst := (strictConvexOn_finset_mean_eq_iff hconv (Finset.univ_nonempty (α := V))
    (x := fun u : V ↦ (G.degree u : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)).mp
    (by simpa [Finset.card_univ] using hj_eq)
  obtain ⟨u₀⟩ := ‹Nonempty V›
  exact ⟨G.degree u₀, fun u ↦ Nat.cast_injective (hconst u (Finset.mem_univ u) u₀
    (Finset.mem_univ u₀))⟩

private lemma corollary2_two_le_aux {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset)
    {α : ℝ} (hα : 2 ≤ α) :
    ((8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) ≤
      generalSomborIndex G α) ∧
    (generalSomborIndex G α =
      (8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) ↔
      G.IsRegular) := by
  have : Nonempty V := by obtain ⟨e, _⟩ := Finset.card_pos.mp hm; exact ⟨e.out.1⟩
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : (0 : ℝ) < #G.edgeFinset := Nat.cast_pos.mpr hm
  have hpow_le : (8 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2) ^ (α / 2) ≤
      G.forgottenIndex ^ (α / 2) :=
    Real.rpow_le_rpow (by positivity) (eight_mul_pow_three_div_sq_le_forgottenIndex G)
      (by linarith)
  have hident : (#G.edgeFinset : ℝ) ^ (1 - α / 2) *
      (8 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2) ^ (α / 2) =
      (8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (#G.edgeFinset : ℝ) 3, ← Real.rpow_mul hm_pos.le,
      ← Real.rpow_natCast (Fintype.card V : ℝ) 2, ← Real.rpow_mul hn.le,
      Real.rpow_neg hn.le]
    have hmul : (#G.edgeFinset : ℝ) ^ (1 - α / 2) * (#G.edgeFinset : ℝ) ^ ((3 : ℝ) * (α / 2)) =
        (#G.edgeFinset : ℝ) ^ (1 + α) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    have h2 : (Fintype.card V : ℝ) ^ ((2 : ℝ) * (α / 2)) = (Fintype.card V : ℝ) ^ α := by
      congr 1; ring
    push_cast at *
    rw [h2]
    calc (#G.edgeFinset : ℝ) ^ (1 - α / 2) *
          ((8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ ((3 : ℝ) * (α / 2)) /
            (Fintype.card V : ℝ) ^ α)
        = (8 : ℝ) ^ (α / 2) *
            ((#G.edgeFinset : ℝ) ^ (1 - α / 2) * (#G.edgeFinset : ℝ) ^ ((3 : ℝ) * (α / 2))) *
            ((Fintype.card V : ℝ) ^ α)⁻¹ := by ring
      _ = _ := by rw [hmul]
  have hthm1 : (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) ≤
      generalSomborIndex G α := by
    rcases eq_or_lt_of_le hα with rfl | hgt
    · exact (theorem1_eq_at_two G).ge
    · exact theorem1_lower_of_two_lt G hm hgt
  have hchain :
      (8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) ≤
        generalSomborIndex G α := by
    rw [← hident]; exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hthm1
  refine ⟨hchain, ⟨fun heq ↦ ?_, fun hreg ↦ corollary2_eq_of_isRegular G hm hreg α⟩⟩
  have hmul1 : (#G.edgeFinset : ℝ) ^ (1 - α / 2) *
      (8 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2) ^ (α / 2) ≤
      (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) :=
    mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hmul2 : (#G.edgeFinset : ℝ) ^ (1 - α / 2) * G.forgottenIndex ^ (α / 2) ≤
      (#G.edgeFinset : ℝ) ^ (1 - α / 2) *
        (8 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2) ^ (α / 2) :=
    hthm1.trans (heq.trans hident.symm).le
  have hpow_eq := (mul_right_inj' (Real.rpow_pos_of_pos hm_pos _).ne').mp
    (le_antisymm hmul2 hmul1)
  have hF_eq : G.forgottenIndex = 8 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 :=
    (Real.rpow_left_inj G.forgottenIndex_nonneg (by positivity) (by linarith)).mp hpow_eq
  exact (forgottenIndex_eq_eight_mul_pow_three_div_sq_iff_isRegular G).mp hF_eq

/-- Sharp repaired lower bound of Corollary 3.2 for all $\alpha > 0$:
$8^{\alpha/2} m^{1+\alpha} n^{-\alpha} \le SO_\alpha(G)$. -/
theorem corollary2_lower_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα : 0 < α) :
    (8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) ≤
      generalSomborIndex G α := by
  rcases lt_or_ge α 2 with hlt | hge
  · exact (corollary2_Ioo_zero_two_aux G hm hα hlt).1
  · exact (corollary2_two_le_aux G hm hge).1

/-- Sharp equality characterization of Corollary 3.2 for all $\alpha > 0$: equality holds if and
only if `G` is regular. -/
theorem corollary2_eq_iff_isRegular_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα : 0 < α) :
    generalSomborIndex G α =
      (8 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) ^ (1 + α) * (Fintype.card V : ℝ) ^ (-α) ↔
      G.IsRegular := by
  rcases lt_or_ge α 2 with hlt | hge
  · exact (corollary2_Ioo_zero_two_aux G hm hα hlt).2
  · exact (corollary2_two_le_aux G hm hge).2

/-- Case-1 counterexample to Corollary 3.2 for $\alpha < 0$ (lower bound fails): on `pathGraph 3`
($P_3$) at $\alpha = -2$, $SO_{-2}(P_3) = 2/5 < 9/16 = 8^{-1} \cdot 2^{-1} \cdot 3^2$. -/
theorem corollary2_counterexample_neg_lt :
    (pathGraph 3).Connected ∧ 1 ≤ #(pathGraph 3).edgeFinset ∧ (-2 : ℝ) < 0 ∧
      generalSomborIndex (pathGraph 3) (-2) <
        (8 : ℝ) ^ ((-2 : ℝ) / 2) * (#(pathGraph 3).edgeFinset : ℝ) ^ (1 + (-2 : ℝ)) *
          (3 : ℝ) ^ (-(-2 : ℝ)) := by
  have hm := one_le_card_edgeFinset_pathGraph (l := 3) (by decide)
  have hm_real : (#(pathGraph 3).edgeFinset : ℝ) = 2 := by
    rw [card_edgeFinset_pathGraph_of_three_le (by decide)]; norm_num
  have hSO : generalSomborIndex (pathGraph 3) (-2) = 2 / 5 := by
    rw [generalSomborIndex_def, SimpleGraph.generalSomborIndex_def,
      SimpleGraph.edgeDegreeSum_pathGraph_of_three_le (by decide)]
    norm_num [show ((-2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg]
  refine ⟨connected_pathGraph.mpr (by decide), hm, by norm_num, ?_⟩
  rw [hSO, hm_real]
  norm_num [Real.rpow_neg, show (8 : ℝ) ^ (-1 : ℝ) = 8⁻¹ by norm_num,
    show (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ by norm_num, show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num]

/-- Case-1 counterexample to Corollary 3.2 for $\alpha < 0$ (upper bound also fails): on
$K_3 \oplus K_2$ at $\alpha = -2$, $8^{-1} \cdot 4^{-1} \cdot 5^2 = 25/32 < 7/8 =
SO_{-2}(K_3 \oplus K_2)$. -/
theorem corollary2_counterexample_neg_gt :
    let G := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))
    1 ≤ #G.edgeFinset ∧ (-2 : ℝ) < 0 ∧
      (8 : ℝ) ^ ((-2 : ℝ) / 2) * (#G.edgeFinset : ℝ) ^ (1 + (-2 : ℝ)) *
        (5 : ℝ) ^ (-(-2 : ℝ)) < generalSomborIndex G (-2) := by
  dsimp only
  let K3 : SimpleGraph (Fin 3) := ⊤
  let K2 : SimpleGraph (Fin 2) := ⊤
  let G := K3 ⊕g K2
  have hm3 : (#K3.edgeFinset : ℝ) = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two]; norm_num
  have hm2 : (#K2.edgeFinset : ℝ) = 1 := by
    rw [card_edgeFinset_top_eq_card_choose_two]; norm_num
  have hm_real : (#G.edgeFinset : ℝ) = 4 := by
    have h0 := generalSomborIndex_sum K3 K2 0
    rw [generalSomborIndex_zero, generalSomborIndex_zero, generalSomborIndex_zero,
      hm3, hm2] at h0
    linarith
  have hm : 1 ≤ #G.edgeFinset := by
    exact_mod_cast (by rw [hm_real]; norm_num : (1 : ℝ) ≤ #G.edgeFinset)
  have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hSO3 : generalSomborIndex K3 (-2) = 3 / 8 := by
    rw [generalSomborIndex_of_isRegularOfDegree K3 IsRegularOfDegree.top (by decide) (-2), hm3]
    simp only [Fintype.card_fin]
    norm_num [show ((-2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg, h2m2]
  have hSO2 : generalSomborIndex K2 (-2) = 1 / 2 := by
    rw [generalSomborIndex_of_isRegularOfDegree K2 IsRegularOfDegree.top (by decide) (-2), hm2]
    norm_num [show ((-2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg]
  have hSO : generalSomborIndex G (-2) = 7 / 8 := by
    rw [generalSomborIndex_sum K3 K2 (-2), hSO3, hSO2]; norm_num
  refine ⟨hm, by norm_num, ?_⟩
  rw [hSO, hm_real]
  norm_num [Real.rpow_neg, show (8 : ℝ) ^ (-1 : ℝ) = 8⁻¹ by norm_num,
    show (4 : ℝ) ^ (-1 : ℝ) = 4⁻¹ by norm_num, show (5 : ℝ) ^ (2 : ℝ) = 25 by norm_num]

/-- Case-1 counterexample to Corollary 3.2(2) for $\alpha \in (0, 1)$: on `pathGraph 3` ($P_3$) at
$\alpha = 1/2$, $8^{1/4} \cdot 2^{3/2} \cdot 3^{-1/2} < SO_{1/2}(P_3)$. -/
theorem corollary2_counterexample_Ioo_zero_one :
    (pathGraph 3).Connected ∧ 1 ≤ #(pathGraph 3).edgeFinset ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (8 : ℝ) ^ ((1 / 2 : ℝ) / 2) * (#(pathGraph 3).edgeFinset : ℝ) ^ (1 + (1 / 2 : ℝ)) *
        (3 : ℝ) ^ (-(1 / 2 : ℝ)) < generalSomborIndex (pathGraph 3) (1 / 2) := by
  have hm := one_le_card_edgeFinset_pathGraph (l := 3) (by decide)
  have hle := corollary2_lower_of_pos (pathGraph 3) hm (α := 1 / 2) (by norm_num)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hle
  refine ⟨connected_pathGraph.mpr (by decide), hm, by norm_num, by norm_num,
    lt_of_le_of_ne hle ?_⟩
  intro heq
  obtain ⟨d, hd⟩ := (corollary2_eq_iff_isRegular_of_pos (pathGraph 3) hm
    (α := 1 / 2) (by norm_num)).mp (by simpa using heq.symm)
  have hd0 := hd ⟨0, by decide⟩
  have hd1 := hd ⟨1, by decide⟩
  rw [degree_pathGraph_zero (by decide)] at hd0
  rw [degree_pathGraph_of_interior (by decide) (by decide)] at hd1
  omega

end Corollary2

/-! ### 3. Theorem 3.3 (``): Bounds in Terms of $F(G)$, $n$, and $m$ -/

section Theorem2

/-- Lower bound of Theorem 3.3(1) across the full subadditive range $0 < \alpha < 2$:
$F(G)^{\alpha/2} \le SO_\alpha(G)$. -/
theorem theorem2_part1_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    G.forgottenIndex ^ (α / 2) ≤ generalSomborIndex G α := by
  rw [← sum_edgeDegSqSum G, generalSomborIndex_eq_sum_edgeDegSqSum_rpow G α]
  exact rpow_sum_le_sum_rpow G.edgeFinset (edgeDegSqSum G)
    (fun _ he ↦ (edgeDegSqSum_pos_of_mem he).le) (by linarith) (by linarith)

/-- Edge-count equality characterization for Theorem 3.3(1) ($0 < \alpha < 2$):
$SO_\alpha(G) = F(G)^{\alpha/2}$ if and only if $|E(G)| \le 1$. -/
theorem theorem2_part1_eq_iff_card_edgeFinset_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    generalSomborIndex G α = G.forgottenIndex ^ (α / 2) ↔ #G.edgeFinset ≤ 1 := by
  constructor
  · intro heq
    by_contra! hgt
    have hlt := rpow_sum_lt_sum_rpow_of_two_le (p := α / 2) G.edgeFinset (edgeDegSqSum G)
      (fun _ he ↦ edgeDegSqSum_pos_of_mem he) hgt (by linarith) (by linarith)
    rw [sum_edgeDegSqSum G, ← generalSomborIndex_eq_sum_edgeDegSqSum_rpow G α] at hlt
    exact hlt.ne' heq
  · intro hm1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h0 | h1
    · have hem : G.edgeFinset = ∅ := Finset.card_eq_zero.mp h0
      rw [← sum_edgeDegSqSum G, generalSomborIndex_eq_sum_edgeDegSqSum_rpow G α, hem,
        Finset.sum_empty, Finset.sum_empty, Real.zero_rpow (by linarith)]
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
      rw [← sum_edgeDegSqSum G, generalSomborIndex_eq_sum_edgeDegSqSum_rpow G α, he,
        Finset.sum_singleton, Finset.sum_singleton]

private lemma card_edgeFinset_le_one_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    #G.edgeFinset ≤ 1 ↔
      G = ⊥ ∨ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - 2)))) := by
  classical
  constructor
  · intro hm1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h0 | h1
    · exact Or.inl (G.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp h0))
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
      induction e using Sym2.ind with
      | _ u v =>
        have hne : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp (he ▸ Finset.mem_singleton_self _))
        let S : Finset V := (Finset.univ.erase u).erase v
        have hS_card : Fintype.card S = Fintype.card V - 2 := by
          rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,
            Finset.mem_univ v⟩), Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
          omega
        let eS : S ≃ Fin (Fintype.card V - 2) := Fintype.equivFinOfCardEq hS_card
        let toFun : V → Fin 2 ⊕ Fin (Fintype.card V - 2) := fun x ↦
          if hxu : x = u then .inl 0
          else if hxv : x = v then .inl 1
          else .inr (eS ⟨x, Finset.mem_erase.mpr ⟨hxv,
            Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩⟩)
        let invFun : Fin 2 ⊕ Fin (Fintype.card V - 2) → V := fun
          | .inl i => if i = 0 then u else v
          | .inr k => (eS.symm k).1
        have hleft : Function.LeftInverse invFun toFun := by
          intro x; by_cases hxu : x = u
          · subst hxu; simp [toFun, invFun]
          · by_cases hxv : x = v
            · subst hxv; simp [toFun, invFun, hxu]
            · simp [toFun, invFun, hxu, hxv]
        have hright : Function.RightInverse invFun toFun := by
          rintro (i | k)
          · fin_cases i
            · simp [toFun, invFun]
            · simp [toFun, invFun, hne.symm]
          · have hk := (eS.symm k).2
            simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hk
            simp [toFun, invFun, hk.1, hk.2]
        refine Or.inr ⟨{ toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := ?_ }⟩
        intro a b
        have hadj_iff : G.Adj a b ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
          rw [← G.mem_edgeSet, ← G.mem_edgeFinset, he, Finset.mem_singleton, Sym2.eq_iff]
        rw [hadj_iff]
        by_cases hau : a = u <;> by_cases hav : a = v <;>
          by_cases hbu : b = u <;> by_cases hbv : b = v <;>
          simp [toFun, hau, hav, hbu, hbv, hne, hne.symm]
  · rintro (hbot | hne)
    · rw [G.edgeFinset_eq_empty.mpr hbot, Finset.card_empty]; omega
    · obtain ⟨φ⟩ := hne
      have h0 := generalSomborIndex_iso φ 0
      have hs := generalSomborIndex_sum (⊤ : SimpleGraph (Fin 2))
        (⊥ : SimpleGraph (Fin (Fintype.card V - 2))) 0
      rw [hs, generalSomborIndex_bot, generalSomborIndex_zero, generalSomborIndex_zero,
        card_edgeFinset_top_eq_card_choose_two] at h0
      norm_num at h0
      omega

/-- Full structural equality characterization for Theorem 3.3(1) ($0 < \alpha < 2$):
$SO_\alpha(G) = F(G)^{\alpha/2}$ if and only if `G = ⊥` or `G ≃g K_2 ⊕g ⊥_{n-2}`. -/
theorem theorem2_part1_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    generalSomborIndex G α = G.forgottenIndex ^ (α / 2) ↔
      G = ⊥ ∨ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - 2)))) :=
  (theorem2_part1_eq_iff_card_edgeFinset_le_one G hα0 hα2).trans
    (card_edgeFinset_le_one_iff G hn)

/-- **Theorem 3.3(1)** (``, specialized to $0 < \alpha < 1$). -/
theorem theorem2_part1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    G.forgottenIndex ^ (α / 2) ≤ generalSomborIndex G α ∧
      (generalSomborIndex G α = G.forgottenIndex ^ (α / 2) ↔
        G = ⊥ ∨ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g
          (⊥ : SimpleGraph (Fin (Fintype.card V - 2))))) :=
  ⟨theorem2_part1_le G hα0 (by linarith), theorem2_part1_eq_iff G hn hα0 (by linarith)⟩

private lemma cast_degree_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V) (u : V) :
    (G.degree u : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
  have h1 : G.degree u ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
  have h2 : ((G.degree u : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
  rwa [Nat.cast_sub hn, Nat.cast_one] at h2

private lemma theorem2_part2_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : α < 0) :
    generalSomborIndex G α ≤
      2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ∧
    (generalSomborIndex G α =
      2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) →
      Fintype.card V = 2 ∧ G = ⊤) := by
  classical
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn; linarith
  have hrhs_pos : 0 < 2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    positivity
  by_cases hbot : G = ⊥
  · refine ⟨?_, fun heq ↦ ?_⟩
    · rw [generalSomborIndex_eq_of_eq hbot α, generalSomborIndex_bot]; exact hrhs_pos.le
    · rw [generalSomborIndex_eq_of_eq hbot α, generalSomborIndex_bot] at heq; linarith
  · let G₁ : SimpleGraph G.support := G.induce G.support
    obtain ⟨e₀, he₀⟩ := G.edgeFinset_nonempty.mpr hbot
    have hsup_ne : Nonempty G.support := by
      induction e₀ using Sym2.ind with
      | _ u₀ v₀ => exact ⟨⟨u₀, v₀, G.mem_edgeFinset.mp he₀⟩⟩
    have hdeg_pos : ∀ x : G.support, 1 ≤ G₁.degree x := fun x ↦ by
      rw [G.degree_induce_support x]; obtain ⟨y, hxy⟩ := x.2
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨y, (G.mem_neighborFinset x.1 y).mpr hxy⟩
    have hδ_pos : 1 ≤ G₁.minDegree := G₁.le_minDegree_of_forall_le_degree _ hdeg_pos
    have hδ_le_Δ : G₁.minDegree ≤ G₁.maxDegree := G₁.minDegree_le_maxDegree
    have hn1_le : Fintype.card G.support ≤ Fintype.card V := Fintype.card_subtype_le _
    have hΔ_le : G₁.maxDegree ≤ Fintype.card V - 1 :=
      G₁.maxDegree_le_of_forall_degree_le _ fun x ↦ by
        have hlt := G₁.degree_lt_card_verts x; omega
    have hmin_real : (1 : ℝ) ≤ G₁.minDegree := by exact_mod_cast hδ_pos
    have hmax_real : (1 : ℝ) ≤ G₁.maxDegree := by exact_mod_cast hδ_pos.trans hδ_le_Δ
    have h2δ_pos : (0 : ℝ) < 2 * (G₁.minDegree : ℝ) ^ 2 := by positivity
    have hstep1 : generalSomborIndex G α ≤
        (#G₁.edgeFinset : ℝ) * (2 * (G₁.minDegree : ℝ) ^ 2) ^ (α / 2) := by
      rw [← generalSomborIndex_induce_support G α, generalSomborIndex_def,
        SimpleGraph.generalSomborIndex_def]
      refine G₁.edgeDegreeSum_le_card_mul _ fun u v _ ↦ ?_
      have hu : (G₁.minDegree : ℝ) ≤ G₁.degree u := Nat.cast_le.mpr (G₁.minDegree_le_degree u)
      have hv : (G₁.minDegree : ℝ) ≤ G₁.degree v := Nat.cast_le.mpr (G₁.minDegree_le_degree v)
      have hbase : 2 * (G₁.minDegree : ℝ) ^ 2 ≤ (G₁.degree u : ℝ) ^ 2 + (G₁.degree v : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (G₁.degree u : ℝ), sq_nonneg (G₁.degree v : ℝ)]
      exact Real.rpow_le_rpow_of_nonpos h2δ_pos hbase (by linarith)
    have hhand : 2 * (#G₁.edgeFinset : ℝ) ≤ (Fintype.card G.support : ℝ) * G₁.maxDegree := by
      have h1 : 2 * #G₁.edgeFinset = ∑ x : G.support, G₁.degree x :=
        G₁.sum_degrees_eq_twice_card_edges.symm
      have h2 : ∑ x : G.support, G₁.degree x ≤ ∑ _x : G.support, G₁.maxDegree :=
        Finset.sum_le_sum fun x _ ↦ G₁.degree_le_maxDegree x
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
      exact_mod_cast h1.le.trans h2
    have hpow_simp : (2 * (G₁.minDegree : ℝ) ^ 2) ^ (α / 2) / 2 =
        2 ^ (-1 + α / 2) * (G₁.minDegree : ℝ) ^ α := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (G₁.minDegree : ℝ) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring, Real.rpow_add (by norm_num),
        show (2 : ℝ) ^ (-1 : ℝ) = (2 : ℝ)⁻¹ by rw [Real.rpow_neg (by norm_num), Real.rpow_one]]
      ring
    have hstep2 : (#G₁.edgeFinset : ℝ) * (2 * (G₁.minDegree : ℝ) ^ 2) ^ (α / 2) ≤
        2 ^ (-1 + α / 2) * (Fintype.card G.support : ℝ) * (G₁.maxDegree : ℝ) *
          (G₁.minDegree : ℝ) ^ α := by
      have hmul := mul_le_mul_of_nonneg_right (by linarith :
        (#G₁.edgeFinset : ℝ) ≤ (Fintype.card G.support : ℝ) * G₁.maxDegree / 2)
        (Real.rpow_nonneg h2δ_pos.le (α / 2))
      calc (#G₁.edgeFinset : ℝ) * (2 * (G₁.minDegree : ℝ) ^ 2) ^ (α / 2)
          ≤ ((Fintype.card G.support : ℝ) * G₁.maxDegree / 2) *
              (2 * (G₁.minDegree : ℝ) ^ 2) ^ (α / 2) := hmul
        _ = (Fintype.card G.support : ℝ) * G₁.maxDegree *
              ((2 * (G₁.minDegree : ℝ) ^ 2) ^ (α / 2) / 2) := by ring
        _ = _ := by rw [hpow_simp]; ring
    have hδ_pow_le : (G₁.minDegree : ℝ) ^ α ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hmin_real hα.le
    have hn1_real : (Fintype.card G.support : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn1_le
    have hΔ_real : (G₁.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have h : (G₁.maxDegree : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hΔ_le
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
    have h1_prod : (Fintype.card G.support : ℝ) * (G₁.maxDegree : ℝ) ≤
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
      mul_le_mul hn1_real hΔ_real (by positivity) hn_pos.le
    have hstep3 : 2 ^ (-1 + α / 2) * (Fintype.card G.support : ℝ) * (G₁.maxDegree : ℝ) *
          (G₁.minDegree : ℝ) ^ α ≤
        2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      have hA : 2 ^ (-1 + α / 2) * (Fintype.card G.support : ℝ) * (G₁.maxDegree : ℝ) *
            (G₁.minDegree : ℝ) ^ α ≤
          2 ^ (-1 + α / 2) * (Fintype.card G.support : ℝ) * (G₁.maxDegree : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hδ_pow_le (by positivity)
      have hB : 2 ^ (-1 + α / 2) * (Fintype.card G.support : ℝ) * (G₁.maxDegree : ℝ) ≤
          2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
        nlinarith [show (0 : ℝ) ≤ 2 ^ (-1 + α / 2) by positivity]
      linarith
    refine ⟨hstep1.trans (hstep2.trans hstep3), fun heq ↦ ?_⟩
    have heq2 : (#G₁.edgeFinset : ℝ) * (2 * (G₁.minDegree : ℝ) ^ 2) ^ (α / 2) =
        2 ^ (-1 + α / 2) * (Fintype.card G.support : ℝ) * (G₁.maxDegree : ℝ) *
          (G₁.minDegree : ℝ) ^ α := by linarith
    have heq3 : 2 ^ (-1 + α / 2) * (Fintype.card G.support : ℝ) * (G₁.maxDegree : ℝ) *
          (G₁.minDegree : ℝ) ^ α =
        2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by linarith
    have hδ_pow_eq : (G₁.minDegree : ℝ) ^ α = 1 := by
      by_contra hne1
      have hlt : (G₁.minDegree : ℝ) ^ α < 1 := lt_of_le_of_ne hδ_pow_le hne1
      have h1lt := mul_lt_mul_of_pos_left hlt
        (by positivity : 0 < 2 ^ (-1 + α / 2) * (Fintype.card G.support : ℝ) * G₁.maxDegree)
      have h2le : 2 ^ (-1 + α / 2) * (Fintype.card G.support : ℝ) * G₁.maxDegree * 1 ≤
          2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
        nlinarith [show (0 : ℝ) < 2 ^ (-1 + α / 2) by positivity]
      linarith
    have hδ_eq_1 : G₁.minDegree = 1 := by
      by_contra hne_nat
      have hgt1 : (1 : ℝ) < G₁.minDegree := by exact_mod_cast (by omega : 1 < G₁.minDegree)
      have hlt := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 1) hgt1 hα
      rw [Real.one_rpow] at hlt; exact hlt.ne hδ_pow_eq
    rw [hδ_pow_eq, mul_one] at heq3
    have hprod_eq : (Fintype.card G.support : ℝ) * (G₁.maxDegree : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
      (mul_right_inj' (by positivity : (2 : ℝ) ^ (-1 + α / 2) ≠ 0)).mp (by linarith)
    have hΔ_eq_n1 : (G₁.maxDegree : ℝ) = (Fintype.card V : ℝ) - 1 := by
      by_contra hne_Δ
      have hlt_Δ : (G₁.maxDegree : ℝ) < (Fintype.card V : ℝ) - 1 := lt_of_le_of_ne hΔ_real hne_Δ
      have hlt_prod : (Fintype.card G.support : ℝ) * (G₁.maxDegree : ℝ) <
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
        (mul_lt_mul_of_pos_left hlt_Δ (by positivity)).trans_le
          (mul_le_mul_of_nonneg_right hn1_real hn1_pos.le)
      exact hlt_prod.ne hprod_eq
    have hhand_eq : 2 * (#G₁.edgeFinset : ℝ) = (Fintype.card G.support : ℝ) * G₁.maxDegree := by
      have hmul : (#G₁.edgeFinset : ℝ) * (2 * (G₁.minDegree : ℝ) ^ 2) ^ (α / 2) =
          ((Fintype.card G.support : ℝ) * G₁.maxDegree / 2) *
            (2 * (G₁.minDegree : ℝ) ^ 2) ^ (α / 2) := by
        rw [heq2]
        calc 2 ^ (-1 + α / 2) * (Fintype.card G.support : ℝ) * (G₁.maxDegree : ℝ) *
              (G₁.minDegree : ℝ) ^ α
            = (Fintype.card G.support : ℝ) * G₁.maxDegree *
                (2 ^ (-1 + α / 2) * (G₁.minDegree : ℝ) ^ α) := by ring
          _ = (Fintype.card G.support : ℝ) * G₁.maxDegree *
                ((2 * (G₁.minDegree : ℝ) ^ 2) ^ (α / 2) / 2) := by rw [← hpow_simp]
          _ = _ := by ring
      linarith [(mul_left_inj' (Real.rpow_pos_of_pos h2δ_pos _).ne').mp hmul]
    have hsum_eq : ∑ x : G.support, G₁.degree x = ∑ _x : G.support, G₁.maxDegree := by
      have hnat : (2 * #G₁.edgeFinset : ℕ) = Fintype.card G.support * G₁.maxDegree := by
        exact_mod_cast hhand_eq
      rw [← G₁.sum_degrees_eq_twice_card_edges] at hnat
      simpa [Finset.sum_const, smul_eq_mul] using hnat
    have hreg_G1 : ∀ x : G.support, G₁.degree x = G₁.maxDegree := fun x ↦
      (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun y _ ↦ G₁.degree_le_maxDegree y)).mp hsum_eq x (Finset.mem_univ x)
    have hΔ_eq_δ : G₁.maxDegree = G₁.minDegree :=
      le_antisymm (G₁.le_minDegree_of_forall_le_degree _ fun x ↦ (hreg_G1 x).ge) hδ_le_Δ
    have hn_eq_two : Fintype.card V = 2 := by
      have h1 : (Fintype.card V : ℝ) - 1 = 1 := by
        rw [← hΔ_eq_n1, hΔ_eq_δ, hδ_eq_1, Nat.cast_one]
      exact_mod_cast (by linarith : (Fintype.card V : ℝ) = 2)
    have htop : G = ⊤ := by
      ext u v; simp only [SimpleGraph.top_adj]
      refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
      have hm1_eq : #G₁.edgeFinset = 1 := by
        have hnat : (2 * #G₁.edgeFinset : ℕ) = Fintype.card G.support * G₁.maxDegree := by
          exact_mod_cast hhand_eq
        have hn1_2 : Fintype.card G.support = 2 := by
          obtain ⟨x₀⟩ := hsup_ne; have := hdeg_pos x₀; have := G₁.degree_lt_card_verts x₀; omega
        rw [hn1_2, hΔ_eq_δ, hδ_eq_1] at hnat; omega
      have hm_eq : #G.edgeFinset = 1 := by
        rw [← G.map_edgeFinset_induce_of_support_subset subset_rfl, Finset.card_map]; exact hm1_eq
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hm_eq
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp (he ▸ Finset.mem_singleton_self _)
        have hpair : ({a, b} : Finset V) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_pair (G.ne_of_adj hab), hn_eq_two])
        have hu_mem : u ∈ ({a, b} : Finset V) := hpair ▸ Finset.mem_univ u
        have hv_mem : v ∈ ({a, b} : Finset V) := hpair ▸ Finset.mem_univ v
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
        rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
        · exact absurd rfl huv
        · exact hab
        · exact hab.symm
        · exact absurd rfl huv
    exact ⟨hn_eq_two, htop⟩

/-- **Theorem 3.3(2)** (``, `main.tex` lines 182, 188–190): for a graph `G` on
$n \ge 2$ vertices and $\alpha < 0$, $SO_\alpha(G) \le 2^{-1 + \alpha / 2} n (n - 1)$. -/
theorem theorem2_part2_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : α < 0) :
    generalSomborIndex G α ≤
      2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
  (theorem2_part2_aux G hn hα).1

/-- Equality characterization for Theorem 3.3(2): equality holds if and only if $n = 2$ and
`G = ⊤` ($K_2$). -/
theorem theorem2_part2_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : α < 0) :
    generalSomborIndex G α =
      2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ↔
      Fintype.card V = 2 ∧ G = ⊤ := by
  classical
  refine ⟨(theorem2_part2_aux G hn hα).2, ?_⟩
  rintro ⟨hn2, htop⟩
  have hnb : ∀ v : V, G.neighborFinset v = Finset.univ.erase v := fun v ↦ by
    ext w; simp [htop, SimpleGraph.mem_neighborFinset, Finset.mem_erase, ne_comm]
  have hreg : G.IsRegularOfDegree 1 := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree, hnb v, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hn2]
  have hm_eq : #G.edgeFinset = 1 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hsum' : ∑ v : V, G.degree v = 2 := by simp [hreg.degree_eq, hn2]
    omega
  rw [generalSomborIndex_of_isRegularOfDegree G hreg (by decide) α, hm_eq, hn2]
  norm_num
  calc (2 : ℝ) ^ (α / 2) = 2 ^ ((-1 + α / 2) + 1) := by ring_nf
    _ = 2 ^ (-1 + α / 2) * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]

private lemma card_eq_two_and_top_iff_iso_completeGraph_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (Fintype.card V = 2 ∧ G = ⊤) ↔ Nonempty (G ≃g completeGraph (Fin 2)) := by
  constructor
  · rintro ⟨hn2, htop⟩
    refine ⟨{ toEquiv := Fintype.equivFinOfCardEq hn2, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    simp [htop, completeGraph]
  · rintro ⟨φ⟩
    refine ⟨(Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 2), ?_⟩
    ext u v
    simp only [SimpleGraph.top_adj, ← φ.map_rel_iff, completeGraph_eq_top,
      φ.injective.ne_iff]

/-- Alternative isomorphism formulation of Theorem 3.3(2)'s equality characterization: equality
holds if and only if `G` is isomorphic to $K_2$. -/
theorem theorem2_part2_eq_iff_iso_completeGraph_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : α < 0) :
    generalSomborIndex G α =
      2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ↔
      Nonempty (G ≃g completeGraph (Fin 2)) :=
  (theorem2_part2_eq_iff G hn hα).trans (card_eq_two_and_top_iff_iso_completeGraph_two G)

/-- **Theorem 3.3(2)** (``, `main.tex` lines 182, 188–190): for a graph `G` on
$n \ge 2$ vertices and $\alpha < 0$, $SO_\alpha(G) \le 2^{-1 + \alpha / 2} n (n - 1)$, with
equality if and only if `G` is isomorphic to $K_2$. -/
theorem theorem2_part2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : α < 0) :
    generalSomborIndex G α ≤
      2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ∧
      (generalSomborIndex G α =
        2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ↔
        Nonempty (G ≃g completeGraph (Fin 2))) :=
  ⟨theorem2_part2_le G hn hα, theorem2_part2_eq_iff_iso_completeGraph_two G hn hα⟩

private lemma theorem2_part3_const_eq {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    (2 * ((n : ℝ) - 1) ^ 2) ^ (α / 2) = 2 ^ (α / 2) * ((n : ℝ) - 1) ^ α := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ((n : ℝ) - 1) 2,
    ← Real.rpow_mul hn1.le]
  congr 2; push_cast; ring

private lemma theorem2_part3_term_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : 0 < α) (u v : V) :
    ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2) ≤
      (2 * ((Fintype.card V : ℝ) - 1) ^ 2) ^ (α / 2) := by
  have hsq_u : (G.degree u : ℝ) ^ 2 ≤ ((Fintype.card V : ℝ) - 1) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (cast_degree_le_card_sub_one G (by omega) u) 2
  have hsq_v : (G.degree v : ℝ) ^ 2 ≤ ((Fintype.card V : ℝ) - 1) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (cast_degree_le_card_sub_one G (by omega) v) 2
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)

/-- Upper bound of Theorem 3.3(3) for all $\alpha > 0$:
$SO_\alpha(G) \le 2^{\alpha/2} m (n - 1)^\alpha$. -/
theorem theorem2_part3_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : 0 < α) :
    generalSomborIndex G α ≤
      2 ^ (α / 2) * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) ^ α := by
  have hc := theorem2_part3_const_eq hn α
  rw [generalSomborIndex_def, SimpleGraph.generalSomborIndex_def]
  have hle := G.edgeDegreeSum_le_card_mul (w := fun x y ↦ ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ^ (α / 2))
    (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)])
    (c := 2 ^ (α / 2) * ((Fintype.card V : ℝ) - 1) ^ α)
    fun u v _ ↦ (theorem2_part3_term_le G hn hα u v).trans_eq hc
  linarith

/-- Equality characterization for Theorem 3.3(3) ($\alpha > 0$, $n \ge 2$):
$SO_\alpha(G) = 2^{\alpha/2} m (n - 1)^\alpha$ if and only if `G = ⊤` ($K_n$) or `G = ⊥`
($\overline{K_n}$). -/
theorem theorem2_part3_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : 0 < α) :
    generalSomborIndex G α =
      2 ^ (α / 2) * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) ^ α ↔
      G = ⊤ ∨ G = ⊥ := by
  classical
  have hc := theorem2_part3_const_eq hn α
  constructor
  · intro heq
    by_cases hbot : G = ⊥
    · exact Or.inr hbot
    · refine Or.inl ?_
      have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn; linarith
      have hsum_eq : ∑ e ∈ G.edgeFinset, edgeDegSqSum G e ^ (α / 2) =
          ∑ _e ∈ G.edgeFinset, (2 * ((Fintype.card V : ℝ) - 1) ^ 2) ^ (α / 2) := by
        rw [← generalSomborIndex_eq_sum_edgeDegSqSum_rpow G α, heq, Finset.sum_const,
          nsmul_eq_mul, hc]; ring
      have hterm_le : ∀ e ∈ G.edgeFinset,
          edgeDegSqSum G e ^ (α / 2) ≤ (2 * ((Fintype.card V : ℝ) - 1) ^ 2) ^ (α / 2) := by
        intro e _; induction e using Sym2.ind with
        | _ u v => exact theorem2_part3_term_le G hn hα u v
      have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq
      have hadj_deg : ∀ ⦃u v : V⦄, G.Adj u v →
          G.degree u = Fintype.card V - 1 ∧ G.degree v = Fintype.card V - 1 := by
        intro u v huv
        have hpow_eq := hterm_eq s(u, v) (G.mem_edgeFinset.mpr huv)
        rw [edgeDegSqSum_mk] at hpow_eq
        have hsq_eq : (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 =
            2 * ((Fintype.card V : ℝ) - 1) ^ 2 :=
          (Real.rpow_left_inj (by positivity) (by positivity) (by linarith)).mp hpow_eq
        have hsq_u : (G.degree u : ℝ) ^ 2 ≤ ((Fintype.card V : ℝ) - 1) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (cast_degree_le_card_sub_one G (by omega) u) 2
        have hsq_v : (G.degree v : ℝ) ^ 2 ≤ ((Fintype.card V : ℝ) - 1) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (cast_degree_le_card_sub_one G (by omega) v) 2
        have hsq_u_eq : (G.degree u : ℝ) ^ 2 = ((Fintype.card V : ℝ) - 1) ^ 2 := by linarith
        have hsq_v_eq : (G.degree v : ℝ) ^ 2 = ((Fintype.card V : ℝ) - 1) ^ 2 := by linarith
        have hu_eq_r : (G.degree u : ℝ) = (Fintype.card V : ℝ) - 1 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree u)]
        have hv_eq_r : (G.degree v : ℝ) = (Fintype.card V : ℝ) - 1 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree v)]
        exact ⟨by exact_mod_cast (by rw [hu_eq_r, Nat.cast_sub (by omega), Nat.cast_one] :
            (G.degree u : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ)),
          by exact_mod_cast (by rw [hv_eq_r, Nat.cast_sub (by omega), Nat.cast_one] :
            (G.degree v : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ))⟩
      obtain ⟨e₀, he₀⟩ := G.edgeFinset_nonempty.mpr hbot
      obtain ⟨u₀, hu₀_deg⟩ : ∃ u₀ : V, G.degree u₀ = Fintype.card V - 1 := by
        induction e₀ using Sym2.ind with
        | _ a b => exact ⟨a, (hadj_deg (G.mem_edgeFinset.mp he₀)).1⟩
      have hnb_eq : ∀ z : V, G.degree z = Fintype.card V - 1 →
          G.neighborFinset z = Finset.univ.erase z := fun z hz ↦
        Finset.eq_of_subset_of_card_le
          (fun w hw ↦ Finset.mem_erase.mpr
            ⟨(G.ne_of_adj ((G.mem_neighborFinset z w).mp hw)).symm, Finset.mem_univ w⟩)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
            G.card_neighborFinset_eq_degree, hz])
      have hall_deg : ∀ w : V, G.degree w = Fintype.card V - 1 := fun w ↦ by
        rcases eq_or_ne w u₀ with rfl | hne
        · exact hu₀_deg
        · exact (hadj_deg ((G.mem_neighborFinset u₀ w).mp
            (hnb_eq u₀ hu₀_deg ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩))).2
      ext x y; simp only [SimpleGraph.top_adj]
      refine ⟨G.ne_of_adj, fun hxy ↦ (G.mem_neighborFinset x y).mp ?_⟩
      rw [hnb_eq x (hall_deg x)]
      exact Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  · rintro (htop | hbot)
    · have hreg : G.IsRegularOfDegree (Fintype.card V - 1) := fun v ↦ by
        have hnb : G.neighborFinset v = Finset.univ.erase v := by
          ext w; simp [htop, SimpleGraph.mem_neighborFinset, Finset.mem_erase, ne_comm]
        rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ]
      rw [generalSomborIndex_of_isRegularOfDegree G hreg (by omega) α,
        Nat.cast_sub (by omega), Nat.cast_one]
    · have hm0 : #G.edgeFinset = 0 := Finset.card_eq_zero.mpr (G.edgeFinset_eq_empty.mpr hbot)
      rw [generalSomborIndex_eq_of_eq hbot α, generalSomborIndex_bot, hm0, Nat.cast_zero,
        mul_zero, zero_mul]

/-- **Theorem 3.3(3)** (``, specialized to $\alpha > 1$). -/
theorem theorem2_part3 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : 1 < α) :
    generalSomborIndex G α ≤
      2 ^ (α / 2) * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) ^ α ∧
      (generalSomborIndex G α =
        2 ^ (α / 2) * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) ^ α ↔
        G = ⊤ ∨ G = ⊥) :=
  ⟨theorem2_part3_le G hn (by linarith), theorem2_part3_eq_iff G hn (by linarith)⟩

end Theorem2

end Papers.arxiv_2110_03225
