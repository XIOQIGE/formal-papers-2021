module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Strong and Weighted
   Matchings in Inhomogenous Random Graphs", arXiv:2108.07650 (v1),
   https://arxiv.org/abs/2108.07650, DOI: https://doi.org/10.1214/21-ecp408. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2108_07650.Defs
public import Papers.arxiv_2108_07650.AppendixLemmas

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration

/-!
# Edge-Indicator Identities and Simple-Path Second Moments (`arXiv:2108.07650v1`)

Deterministic degree/edge-count bridges and the simple-path second-moment expectation bound
(`J_k(n) ≤ U_k(n) + V_k(n) ≤ C₆ n^{(k+2)(1 - β + δ_av) + 1}`) for the inhomogeneous random
graph `G = edgeIndicatorGraph (fun e ↦ X e ω)` in Section 3:

1. **Edge-count, vertex-degree, and ball-moment identities**:
   `edgeIndicatorGraph_ncard_edgeSet`, `edgeIndicatorGraph_degree_eq`,
   `sum_incidentTopEdges_eq_twice`, `card_incidentTopEdges`, and
   `sum_degree_mul_card_closedBallFinset_le`.
2. **Simple-path second moment (`J_k`, `U_k + V_k`)**:
   splits `(v, u, w₁, ..., w_j)` according to `v = w₁` (`V_k`) vs `v ≠ w₁` (`U_k`), factors
   independent edge products, applies AM-GM and `h_cond`, and deduces both
   `expected_simplePath_moment_le` and `expected_ball_moment_le`.
3. **Analytic helpers**: `sum_pow_le_card_pow_mul_sum_pow` (Jensen degree-moment bound) and
   `exp_neg_mul_rpow_le_div_rpow` (super-polynomial decay of stretched-exponential tails).

## Main declarations

- `Papers.arxiv_2108_07650.incidentTopEdges`
- `Papers.arxiv_2108_07650.edgeIndicatorGraph_ncard_edgeSet`
- `Papers.arxiv_2108_07650.edgeIndicatorGraph_degree_eq`
- `Papers.arxiv_2108_07650.expected_simplePath_moment_le`
- `Papers.arxiv_2108_07650.expected_ball_moment_le`

## Source correspondence

Corresponds to `str_match_ecp_fin.tex` (`arXiv:2108.07650v1`):
- Section 3, Eqs. (3.8)--(3.15) (lines 352--397).

## Formalization notes

None in the results proved here; see `Papers/arxiv_2108_07650/Errata.lean` for the subsequent
variance-reduction step in the proof of Theorem 2 (lines 409--412).
-/

public section

namespace Papers.arxiv_2108_07650

open MeasureTheory ProbabilityTheory Real Set

/-! ### 1. Edge-Indicator Graph Sums, Degrees, and Measurability -/

section IndicatorGraphHelpers

/-- The finite set of edges of `K_V` incident to vertex `v`. -/
noncomputable def incidentTopEdges {V : Type*} [Fintype V] (v : V) :
    Finset (⊤ : SimpleGraph V).edgeSet := by
  classical
  exact Finset.univ.filter fun e : (⊤ : SimpleGraph V).edgeSet ↦ v ∈ e.1

@[simp]
theorem mem_incidentTopEdges {V : Type*} [Fintype V] {v : V}
    {e : (⊤ : SimpleGraph V).edgeSet} :
    e ∈ incidentTopEdges v ↔ v ∈ e.1 := by
  classical
  simp [incidentTopEdges]

/-- Each edge `s(u, v)` of `K_V` belongs to `incidentTopEdges` of exactly two vertices (`u` and
`v`). -/
theorem sum_incidentTopEdges_eq_twice {V : Type*} [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (f : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    ∑ v : V, ∑ e ∈ incidentTopEdges v, f e = 2 * ∑ e : (⊤ : SimpleGraph V).edgeSet, f e := by
  classical
  have h1 : ∀ v : V, ∑ e ∈ incidentTopEdges v, f e =
      ∑ e : (⊤ : SimpleGraph V).edgeSet, if v ∈ e.1 then f e else 0 := fun v ↦ by
    unfold incidentTopEdges
    rw [Finset.sum_filter]
    refine Finset.sum_congr ?_ fun e _ ↦ by split_ifs <;> rfl
    congr 1
    exact Subsingleton.elim _ _
  have hswap : ∑ v : V, ∑ e ∈ incidentTopEdges v, f e =
      ∑ e : (⊤ : SimpleGraph V).edgeSet, ∑ v : V, if v ∈ e.1 then f e else 0 := by
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hnotdiag : ¬ e.1.IsDiag := (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.2
  have hcard : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e.1 hnotdiag
  have hsum : ∑ v : V, (if v ∈ e.1 then f e else 0) = (e.1.toFinset.card : ℝ) * f e := by
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ e.1) = e.1.toFinset := by
      ext v
      simp [Sym2.mem_toFinset]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hcard]
  norm_num

/-- Every vertex has `Fintype.card V - 1` incident edges in `K_V`. -/
theorem card_incidentTopEdges {V : Type*} [Fintype V] (v : V) :
    (incidentTopEdges v).card = Fintype.card V - 1 := by
  classical
  have hbij : (incidentTopEdges v).card = (Finset.univ.erase v).card := by
    refine Finset.card_bij (fun e he ↦ Sym2.Mem.other (mem_incidentTopEdges.mp he))
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun w hw ↦ ?_)
    · simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true]
      have hnotdiag : ¬ e.1.IsDiag := (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.2
      exact Sym2.other_ne hnotdiag (mem_incidentTopEdges.mp he)
    · apply Subtype.ext
      have h1 := Sym2.other_spec (mem_incidentTopEdges.mp he₁)
      have h2 := Sym2.other_spec (mem_incidentTopEdges.mp he₂)
      rw [← h1, ← h2, heq]
    · simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true] at hw
      refine ⟨⟨s(v, w), Ne.symm hw⟩, mem_incidentTopEdges.mpr (Sym2.mem_mk_left v w), ?_⟩
      have hmem : v ∈ (⟨s(v, w), Ne.symm hw⟩ : (⊤ : SimpleGraph V).edgeSet).1 :=
        Sym2.mem_mk_left v w
      have hspec := Sym2.other_spec hmem
      rcases Sym2.eq_iff.mp hspec with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (Ne.symm hw)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Cardinality of `(⊤ : SimpleGraph V).edgeSet` equals `(Fintype.card V).choose 2`. -/
theorem card_top_edgeSet_eq_choose_two {V : Type*} [Fintype V]
    [inst : Fintype (⊤ : SimpleGraph V).edgeSet] :
    (Finset.univ : Finset (⊤ : SimpleGraph V).edgeSet).card = Nat.choose (Fintype.card V) 2 := by
  rw [Finset.card_univ]
  let _ : DecidableEq V := Classical.decEq V
  rw [Subsingleton.elim inst (⊤ : SimpleGraph V).fintypeEdgeSet,
    ← @SimpleGraph.edgeFinset_card V ⊤ (⊤ : SimpleGraph V).fintypeEdgeSet]
  exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two

/-- For binary `x : K_V.edgeSet → ℕ`, `|(edgeIndicatorGraph x).edgeSet| = ∑ e, x e`. -/
theorem edgeIndicatorGraph_ncard_edgeSet {V : Type*} [Fintype (⊤ : SimpleGraph V).edgeSet]
    (x : (⊤ : SimpleGraph V).edgeSet → ℕ) (hx : ∀ e, x e = 0 ∨ x e = 1) :
    ((edgeIndicatorGraph x).edgeSet.ncard : ℝ) =
      ∑ e : (⊤ : SimpleGraph V).edgeSet, (x e : ℝ) := by
  classical
  let s : Finset (⊤ : SimpleGraph V).edgeSet :=
    Finset.univ.filter fun e : (⊤ : SimpleGraph V).edgeSet ↦ x e = 1
  have hset : (edgeIndicatorGraph x).edgeSet = (s.image Subtype.val : Finset (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, edgeIndicatorGraph_adj, Finset.coe_image,
        Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, s]
      constructor
      · rintro ⟨hab, hx1⟩
        exact ⟨⟨s(a, b), hab⟩, hx1, rfl⟩
      · rintro ⟨⟨e', he'⟩, hx1, rfl⟩
        exact ⟨he', hx1⟩
  have hcard : (edgeIndicatorGraph x).edgeSet.ncard = s.card := by
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective s Subtype.val_injective]
  have hsum_nat : s.card = ∑ e : (⊤ : SimpleGraph V).edgeSet, x e := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases hx e with h0 | h1
    · simp [h0]
    · simp [h1]
  exact_mod_cast hcard.trans hsum_nat

/-- For binary `x : K_V.edgeSet → ℕ`, `(edgeIndicatorGraph x).degree v` equals
`∑ e ∈ incidentTopEdges v, x e`. -/
theorem edgeIndicatorGraph_degree_eq {V : Type*} [Fintype V]
    (x : (⊤ : SimpleGraph V).edgeSet → ℕ)
    [DecidableRel (edgeIndicatorGraph x).Adj] (hx : ∀ e, x e = 0 ∨ x e = 1) (v : V) :
    ((edgeIndicatorGraph x).degree v : ℝ) = ∑ e ∈ incidentTopEdges v, (x e : ℝ) := by
  classical
  let G := edgeIndicatorGraph x
  have hdeg : G.degree v =
      ((incidentTopEdges v).filter fun e ↦ x e = 1).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw ↦ ⟨s(v, w), ?_⟩) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ _ heq ↦ ?_)
      (fun e he ↦ ?_)
    · exact ((SimpleGraph.mem_neighborFinset G v w).mp hw).choose
    · rw [SimpleGraph.mem_neighborFinset] at hw
      rw [Finset.mem_filter, mem_incidentTopEdges]
      exact ⟨Sym2.mem_mk_left v w, hw.choose_spec⟩
    · have h1 := (SimpleGraph.mem_neighborFinset G v w₁).mp hw₁
      have hs : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨_, hw₁v⟩
      · rfl
      · exact False.elim (h1.ne hw₁v.symm)
    · rw [Finset.mem_filter, mem_incidentTopEdges] at he
      have hnotdiag : ¬ e.1.IsDiag := (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.2
      let w := Sym2.Mem.other he.1
      have hne : v ≠ w := (Sym2.other_ne hnotdiag he.1).symm
      have hspec : s(v, w) = e.1 := Sym2.other_spec he.1
      have hadj : G.Adj v w := ⟨hne, by
        have hsub : (⟨s(v, w), hne⟩ : (⊤ : SimpleGraph V).edgeSet) = e := Subtype.ext hspec
        rw [hsub]
        exact he.2⟩
      exact ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hadj, Subtype.ext hspec⟩
  have hsum : ((incidentTopEdges v).filter fun e ↦ x e = 1).card =
      ∑ e ∈ incidentTopEdges v, x e := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases hx e with h0 | h1
    · simp [h0]
    · simp [h1]
  exact_mod_cast hdeg.trans hsum

variable {V : Type*} [Fintype V]

/-- On any finite simple graph `G`, `∑ u, d_G(u) * |B_r(u)| ≤ 2 * ∑ u, d_G(u) * p_r(u)` whenever
`1 ≤ r`. -/
theorem sum_degree_mul_card_closedBallFinset_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) :
    ∑ u : V, G.degree u * (G.closedBallFinset u r).card ≤
      2 * ∑ u : V, G.degree u * G.simplePathCount u r := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hdu : G.degree u = 0
  · simp [hdu]
  · have hp : 1 ≤ G.simplePathCount u r :=
      (Nat.pos_of_ne_zero hdu).trans_le (G.degree_le_simplePathCount u hr)
    have hcb : (G.closedBallFinset u r).card = (G.puncturedBallFinset u r).card + 1 :=
      G.card_closedBallFinset_eq_card_puncturedBallFinset_add_one u r
    have hpb : (G.puncturedBallFinset u r).card ≤ G.simplePathCount u r :=
      G.card_puncturedBallFinset_le_simplePathCount u r
    have hle : (G.closedBallFinset u r).card ≤ 2 * G.simplePathCount u r := by omega
    calc G.degree u * (G.closedBallFinset u r).card
        ≤ G.degree u * (2 * G.simplePathCount u r) := Nat.mul_le_mul_left _ hle
      _ = 2 * (G.degree u * G.simplePathCount u r) := by ring

/-- Any function from `(ι → ℕ)` with finite index type `ι` is measurable. -/
theorem measurable_pi_nat_fun {ι β : Type*} [Finite ι] [MeasurableSpace β]
    (f : (ι → ℕ) → β) : Measurable f := by
  intro s _
  have hset : f ⁻¹' s = ⋃ x ∈ f ⁻¹' s, ({x} : Set (ι → ℕ)) := by ext; simp
  rw [hset]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ ↦ measurableSet_singleton x

/-- Jensen power-sum inequality: for `f ≥ 0` and `s ≥ 1`,
`(∑ i ∈ t, f i) ^ s ≤ |t| ^ (s - 1) * ∑ i ∈ t, (f i) ^ s`. -/
theorem sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ t, 0 ≤ f i) {s : ℕ} (hs : 1 ≤ s) :
    (∑ i ∈ t, f i) ^ s ≤ (t.card : ℝ) ^ (s - 1) * ∑ i ∈ t, f i ^ s := by
  by_cases hte : t.Nonempty
  · have ht_pos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr hte.card_pos
    have hj := Real.pow_arith_mean_le_arith_mean_pow t (fun _ ↦ (t.card : ℝ)⁻¹) f
      (fun _ _ ↦ by positivity) (by simp [Finset.sum_const, nsmul_eq_mul, ht_pos.ne']) hf s
    have hlhs : (∑ i ∈ t, (t.card : ℝ)⁻¹ * f i) ^ s =
        (t.card : ℝ)⁻¹ ^ s * (∑ i ∈ t, f i) ^ s := by
      rw [← Finset.mul_sum, mul_pow]
    have hrhs : ∑ i ∈ t, (t.card : ℝ)⁻¹ * f i ^ s =
        (t.card : ℝ)⁻¹ * ∑ i ∈ t, f i ^ s := (Finset.mul_sum _ _ _).symm
    rw [hlhs, hrhs] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (pow_nonneg ht_pos.le s)
    have hL : (t.card : ℝ) ^ s * ((t.card : ℝ)⁻¹ ^ s * (∑ i ∈ t, f i) ^ s) =
        (∑ i ∈ t, f i) ^ s := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht_pos.ne', one_pow, one_mul]
    have hR : (t.card : ℝ) ^ s * ((t.card : ℝ)⁻¹ * ∑ i ∈ t, f i ^ s) =
        (t.card : ℝ) ^ (s - 1) * ∑ i ∈ t, f i ^ s := by
      have hs' : s = s - 1 + 1 := (Nat.sub_add_cancel hs).symm
      calc (t.card : ℝ) ^ s * ((t.card : ℝ)⁻¹ * ∑ i ∈ t, f i ^ s)
          = (t.card : ℝ) ^ (s - 1 + 1) * (t.card : ℝ)⁻¹ * ∑ i ∈ t, f i ^ s := by
            rw [← hs']; ring
        _ = (t.card : ℝ) ^ (s - 1) * ((t.card : ℝ) * (t.card : ℝ)⁻¹) * ∑ i ∈ t, f i ^ s := by
            rw [pow_succ]; ring
        _ = (t.card : ℝ) ^ (s - 1) * ∑ i ∈ t, f i ^ s := by
            rw [mul_inv_cancel₀ ht_pos.ne', mul_one]
    rwa [hL, hR] at hmul
  · rw [Finset.not_nonempty_iff_eq_empty] at hte
    subst hte
    have hs0 : s ≠ 0 := by omega
    simp [hs0]

/-- Super-polynomial decay of stretched-exponential tails: for `A > 0`, `α > 0`, and any
`θ : ℝ`, there exists `C > 0` such that `n * exp (-A * n^α) ≤ C / n^θ` for all `n ≥ 1`. -/
theorem exp_neg_mul_rpow_le_div_rpow {A α : ℝ} (θ : ℝ) (hA : 0 < A) (hα : 0 < α) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * Real.exp (-A * (n : ℝ) ^ α) ≤ C / (n : ℝ) ^ θ := by
  let m : ℕ := Nat.ceil ((max θ 0 + 1) / α) + 1
  let C : ℝ := (m.factorial : ℝ) / A ^ m
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let y : ℝ := A * (n : ℝ) ^ α
  have hy : 0 ≤ y := by positivity
  have hy_pos : 0 < y := by positivity
  have hexp_ge : y ^ m / (m.factorial : ℝ) ≤ Real.exp y := Real.pow_div_factorial_le_exp y hy m
  have hexp_le : Real.exp (-y) ≤ (m.factorial : ℝ) / y ^ m := by
    have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (pow_pos hy_pos m)]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge hm_pos.le
    rw [div_mul_cancel₀ _ hm_pos.ne'] at hmul
    linarith
  have hmα : θ + 1 ≤ (m : ℝ) * α := by
    have hceil : (max θ 0 + 1) / α ≤ (Nat.ceil ((max θ 0 + 1) / α) : ℝ) := Nat.le_ceil _
    have hceil' : (max θ 0 + 1) / α ≤ (m : ℝ) :=
      hceil.trans (by exact_mod_cast Nat.le_succ _)
    have hm_ge : max θ 0 + 1 ≤ (m : ℝ) * α := (div_le_iff₀ hα).mp hceil'
    linarith [le_max_left θ 0]
  have hpow : (n : ℝ) ^ (θ + 1) ≤ (n : ℝ) ^ ((m : ℝ) * α) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hmα
  have hym : y ^ m = A ^ m * (n : ℝ) ^ ((m : ℝ) * α) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) m, ← Real.rpow_mul hn_pos.le, mul_comm α m]
  have hexp_le' : Real.exp (-A * (n : ℝ) ^ α) ≤ (m.factorial : ℝ) / y ^ m := by
    rw [neg_mul]
    exact hexp_le
  calc (n : ℝ) * Real.exp (-A * (n : ℝ) ^ α)
      ≤ (n : ℝ) * ((m.factorial : ℝ) / y ^ m) := mul_le_mul_of_nonneg_left hexp_le' hn_pos.le
    _ = (n : ℝ) * ((m.factorial : ℝ) / (A ^ m * (n : ℝ) ^ ((m : ℝ) * α))) := by rw [hym]
    _ ≤ (n : ℝ) * ((m.factorial : ℝ) / (A ^ m * (n : ℝ) ^ (θ + 1))) := by
        gcongr
    _ = C / (n : ℝ) ^ θ := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
        have h1 : (n : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hn_pos θ).ne'
        have h2 : (n : ℝ) ≠ 0 := hn_pos.ne'
        have h3 : A ^ m ≠ 0 := (pow_pos hA m).ne'
        simp only [C]
        field_simp [h1, h2, h3]

end IndicatorGraphHelpers

/-! ### 2. Simple-Path Second Moment `J_k(n) ≤ U_k(n) + V_k(n)` -/

section SecondMomentEstimate

private lemma integral_finset_prod_eq_prod_integral {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P) (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (s : Finset ι) :
    P[fun ω ↦ ∏ i ∈ s, (X i ω : ℝ)] = ∏ i ∈ s, P[fun ω ↦ (X i ω : ℝ)] := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hindepR : iIndepFun (fun (i : ι) ω ↦ (X i ω : ℝ)) P :=
    hindep.comp (fun _ n ↦ (n : ℝ)) fun _ ↦ measurable_from_top
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
    have hi := hindepR.indepFun_finset₀ {a} s hdisj fun i ↦
      measurable_from_top.comp_aemeasurable (hX i)
    have hf_meas : Measurable (fun z : ({a} : Finset ι) → ℝ ↦ z ⟨a, Finset.mem_singleton_self a⟩) :=
      measurable_pi_apply _
    have hg_meas : Measurable (fun z : s → ℝ ↦ ∏ i : s, z i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i
    have hind : IndepFun (fun ω ↦ (X a ω : ℝ)) (fun ω ↦ ∏ i ∈ s, (X i ω : ℝ)) P := by
      have hL : (fun z : ({a} : Finset ι) → ℝ ↦ z ⟨a, Finset.mem_singleton_self a⟩) ∘
          (fun ω (i : ({a} : Finset ι)) ↦ (X i.1 ω : ℝ)) = fun ω ↦ (X a ω : ℝ) := rfl
      have hR : (fun z : s → ℝ ↦ ∏ i : s, z i) ∘ (fun ω (i : s) ↦ (X i.1 ω : ℝ)) =
          fun ω ↦ ∏ i ∈ s, (X i ω : ℝ) := by
        ext ω
        dsimp only [Function.comp_def]
        exact Finset.prod_coe_sort s (fun i ↦ (X i ω : ℝ))
      rw [← hL, ← hR]
      exact hi.comp hf_meas hg_meas
    have ha_int : Integrable (fun ω ↦ (X a ω : ℝ)) P := by
      refine Integrable.of_mem_Icc 0 1 (measurable_from_top.comp_aemeasurable (hX a)) ?_
      filter_upwards with ω
      rcases h01 a ω with h0 | h1
      · simp [h0]
      · simp [h1]
    have hs_int : Integrable (fun ω ↦ ∏ i ∈ s, (X i ω : ℝ)) P := by
      refine Integrable.of_mem_Icc 0 1 ?_ ?_
      · exact s.aemeasurable_fun_prod fun i _ ↦
          measurable_from_top.comp_aemeasurable (hX i)
      · filter_upwards with ω
        refine ⟨Finset.prod_nonneg fun i _ ↦ by positivity, ?_⟩
        refine Finset.prod_le_one₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
        rcases h01 i ω with h0 | h1
        · simp [h0]
        · simp [h1]
    rw [show (fun ω ↦ (X a ω : ℝ) * ∏ i ∈ s, (X i ω : ℝ)) =
        (fun ω ↦ (X a ω : ℝ)) * (fun ω ↦ ∏ i ∈ s, (X i ω : ℝ)) from rfl,
      hind.integral_mul_eq_mul_integral ha_int.aestronglyMeasurable hs_int.aestronglyMeasurable, ih]

section PathWalkCounting

variable {V : Type*}

private noncomputable def walkStarEdges [DecidableEq V] {j : ℕ} (u v : V) (hvu : v ≠ u)
    (z : Fin (j + 1) → V) (hz : Function.Injective z) :
    Finset (⊤ : SimpleGraph V).edgeSet :=
  insert ⟨s(v, u), hvu⟩
    ((Finset.univ : Finset (Fin j)).image fun i ↦
      ⟨s(z i.castSucc, z i.succ), hz.ne (Fin.castSucc_lt_succ (i := i)).ne⟩)

private lemma card_walkStarEdges_ge_and_le [DecidableEq V] {j : ℕ} (hj : 1 ≤ j) (u v : V)
    (hvu : v ≠ u) (z : Fin (j + 1) → V) (hz0 : z 0 = u) (hz : Function.Injective z) :
    (if v = z ⟨1, by omega⟩ then j else j + 1) = (walkStarEdges u v hvu z hz).card ∧
      1 ≤ (walkStarEdges u v hvu z hz).card ∧
      (walkStarEdges u v hvu z hz).card ≤ j + 1 := by
  let img := (Finset.univ : Finset (Fin j)).image fun i ↦
    (⟨s(z i.castSucc, z i.succ), hz.ne (Fin.castSucc_lt_succ (i := i)).ne⟩ :
      (⊤ : SimpleGraph V).edgeSet)
  have himg_card : img.card = j := by
    dsimp only [img]
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ heq
      have hsym : s(z i₁.castSucc, z i₁.succ) = s(z i₂.castSucc, z i₂.succ) :=
        congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact Fin.castSucc_injective j (hz ha)
      · have h1 := hz ha
        have h2 := hz hb
        have hlt1 : i₁.castSucc.val < i₁.succ.val := Fin.castSucc_lt_succ (i := i₁)
        have hlt2 : i₂.castSucc.val < i₂.succ.val := Fin.castSucc_lt_succ (i := i₂)
        have he1 : i₁.castSucc.val = i₂.succ.val := congrArg Fin.val h1
        have he2 : i₁.succ.val = i₂.castSucc.val := congrArg Fin.val h2
        omega
  have hmem_iff : (⟨s(v, u), hvu⟩ : (⊤ : SimpleGraph V).edgeSet) ∈ img ↔
      v = z ⟨1, by omega⟩ := by
    simp only [img, Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff]
    constructor
    · rintro ⟨i, hi⟩
      have hmem0 : u ∈ s(z i.castSucc, z i.succ) := by rw [hi]; exact Sym2.mem_mk_right v u
      rw [Sym2.mem_iff] at hmem0
      rcases hmem0 with hzu | hzu
      · have hi0 : i = ⟨0, hj⟩ := Fin.ext (by
          have hcs : (0 : Fin (j + 1)) = i.castSucc := hz (hz0.trans hzu)
          simpa using (congrArg Fin.val hcs).symm)
        rw [hi0] at hi
        rw [show (⟨0, hj⟩ : Fin j).castSucc = 0 from by ext; simp, hz0] at hi
        rcases Sym2.eq_iff.mp hi.symm with ⟨h, _⟩ | ⟨h, _⟩
        · exact False.elim (hvu h)
        · have heq : (⟨1, by omega⟩ : Fin (j + 1)) = (⟨0, hj⟩ : Fin j).succ := by ext; simp
          exact heq ▸ h
      · have hne0 : (0 : Fin (j + 1)) = i.succ := hz (hz0.trans hzu)
        exact absurd (congrArg Fin.val hne0) (Nat.succ_ne_zero i.val).symm
    · intro hv
      refine ⟨⟨0, hj⟩, ?_⟩
      have h0 : (⟨0, hj⟩ : Fin j).castSucc = 0 := by ext; simp
      have h1 : (⟨0, hj⟩ : Fin j).succ = ⟨1, by omega⟩ := by ext; simp
      rw [h0, h1, hz0, ← hv, Sym2.eq_swap]
  have hcard : (walkStarEdges u v hvu z hz).card =
      if v = z ⟨1, by omega⟩ then j else j + 1 := by
    unfold walkStarEdges
    split_ifs with h
    · rw [Finset.insert_eq_of_mem (hmem_iff.mpr h), himg_card]
    · rw [Finset.card_insert_of_notMem (mt hmem_iff.mp h), himg_card]
  refine ⟨hcard.symm, ?_, ?_⟩ <;> split_ifs at hcard <;> omega

private lemma path_edges_present_iff [DecidableEq V] {x : (⊤ : SimpleGraph V).edgeSet → ℕ}
    (hx : ∀ e, x e = 0 ∨ x e = 1) {j : ℕ} (u v : V) (hvu : v ≠ u)
    (z : Fin (j + 1) → V) (hz : Function.Injective z) :
    ((edgeIndicatorGraph x).Adj v u ∧ (edgeIndicatorGraph x).IsWalkTuple z) ↔
      ∏ e ∈ walkStarEdges u v hvu z hz, (x e : ℝ) = 1 := by
  have hprod01 : ∀ s : Finset (⊤ : SimpleGraph V).edgeSet,
      (∏ e ∈ s, (x e : ℝ) = 1 ↔ ∀ e ∈ s, x e = 1) := fun s ↦ by
    constructor
    · intro hprod e he
      rcases hx e with h0 | h1
      · have hzero : ∏ e' ∈ s, (x e' : ℝ) = 0 := Finset.prod_eq_zero he (by simp [h0])
        linarith
      · exact h1
    · intro hall
      refine Finset.prod_eq_one fun e he ↦ ?_
      simp [hall e he]
  rw [hprod01]
  simp only [walkStarEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff, edgeIndicatorGraph_adj]
  exact ⟨fun ⟨⟨_, hvu1⟩, hw⟩ ↦ ⟨hvu1, fun i ↦ (hw i).2⟩,
    fun ⟨hvu1, hw⟩ ↦ ⟨⟨hvu, hvu1⟩, fun i ↦ ⟨hz.ne (Fin.castSucc_lt_succ (i := i)).ne, hw i⟩⟩⟩

private lemma prod_h_le_sum_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (h : ι → ℝ)
    (hh : ∀ e ∈ s, 0 ≤ h e) :
    ∏ e ∈ s, h e ≤ ∑ e ∈ s, h e ^ s.card := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hgm := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (s.card : ℝ)⁻¹)
    (fun e ↦ h e ^ s.card) (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne'])
    (fun e he ↦ pow_nonneg (hh e he) s.card)
  have hlhs : ∏ e ∈ s, (h e ^ s.card) ^ (s.card : ℝ)⁻¹ = ∏ e ∈ s, h e := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hh e he), mul_inv_cancel₀ hcard_pos.ne',
      Real.rpow_one]
  have hrhs : ∑ e ∈ s, (s.card : ℝ)⁻¹ * h e ^ s.card =
      (s.card : ℝ)⁻¹ * ∑ e ∈ s, h e ^ s.card := (Finset.mul_sum _ _ _).symm
  rw [hlhs, hrhs] at hgm
  have h1 : (s.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs.card_pos)
  exact hgm.trans (mul_le_of_le_one_left
    (Finset.sum_nonneg fun e he ↦ pow_nonneg (hh e he) s.card) h1)

private lemma h_pow_le_const_mul_pow_top {a γ₁ : ℝ} {s M : ℕ}
    (hγ₁ : 0 < γ₁) (ha : γ₁ ≤ a) (hs : s ≤ M) :
    a ^ s ≤ ((max γ₁ 1) / γ₁) ^ M * a ^ M := by
  have hratio : 1 ≤ a / γ₁ := (one_le_div hγ₁).mpr ha
  have hm_ge : 1 ≤ max γ₁ 1 := le_max_right _ _
  have hm_ge_γ : γ₁ ≤ max γ₁ 1 := le_max_left _ _
  have hs1 : (a / γ₁) ^ s ≤ (a / γ₁) ^ M := pow_le_pow_right₀ hratio hs
  have hs2 : γ₁ ^ s ≤ (max γ₁ 1) ^ M :=
    (pow_le_pow_left₀ hγ₁.le hm_ge_γ s).trans (pow_le_pow_right₀ hm_ge hs)
  calc a ^ s = γ₁ ^ s * (a / γ₁) ^ s := by rw [← mul_pow, mul_div_cancel₀ _ hγ₁.ne']
    _ ≤ (max γ₁ 1) ^ M * (a / γ₁) ^ M := mul_le_mul hs2 hs1 (by positivity) (by positivity)
    _ = ((max γ₁ 1) / γ₁) ^ M * a ^ M := by rw [div_pow, div_pow]; ring

private noncomputable def patchEdgeTuple {j : ℕ} (a b : V) (i : Fin j) (flip : Bool)
    (rest : Fin (j - 1) → V) : Fin (j + 1) → V := by
  classical
  exact fun m ↦
    if hm1 : m = i.castSucc then (if flip then b else a)
    else if hm2 : m = i.succ then (if flip then a else b)
    else
      let S := (Finset.univ \ {i.castSucc, i.succ} : Finset (Fin (j + 1))).sort (· ≤ ·)
      let ecard : S.length = j - 1 := by
        have hlen : S.length = (Finset.univ \ {i.castSucc, i.succ}).card := Finset.length_sort _
        have hpair : ({i.castSucc, i.succ} : Finset (Fin (j + 1))).card = 2 :=
          Finset.card_pair (Fin.castSucc_lt_succ (i := i)).ne
        have hsub : {i.castSucc, i.succ} ⊆ (Finset.univ : Finset (Fin (j + 1))) :=
          Finset.subset_univ _
        rw [hlen, Finset.card_sdiff_of_subset hsub, Finset.card_fin, hpair]
        omega
      let idx : Fin S.length := ⟨S.idxOf m, List.idxOf_lt_length_iff.mpr
        ((Finset.mem_sort _).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hm1, hm2]⟩))⟩
      rest (idx.cast ecard)

private lemma exists_patchEdgeTuple {j : ℕ} (a b : V) (i : Fin j) (flip : Bool)
    (z : Fin (j + 1) → V)
    (h1 : z i.castSucc = if flip then b else a)
    (h2 : z i.succ = if flip then a else b) :
    ∃ rest : Fin (j - 1) → V, patchEdgeTuple a b i flip rest = z := by
  classical
  let S := (Finset.univ \ {i.castSucc, i.succ} : Finset (Fin (j + 1))).sort (· ≤ ·)
  have ecard : S.length = j - 1 := by
    have hlen : S.length = (Finset.univ \ {i.castSucc, i.succ}).card := Finset.length_sort _
    have hpair : ({i.castSucc, i.succ} : Finset (Fin (j + 1))).card = 2 :=
      Finset.card_pair (Fin.castSucc_lt_succ (i := i)).ne
    have hsub : {i.castSucc, i.succ} ⊆ (Finset.univ : Finset (Fin (j + 1))) :=
      Finset.subset_univ _
    rw [hlen, Finset.card_sdiff_of_subset hsub, Finset.card_fin, hpair]
    omega
  refine ⟨fun k ↦ z (S.get ⟨k.val, by omega⟩), funext fun m ↦ ?_⟩
  unfold patchEdgeTuple
  by_cases hm1 : m = i.castSucc
  · subst hm1; simp [h1]
  · by_cases hm2 : m = i.succ
    · subst hm2; simp [hm1, h2]
    · simp only [hm1, ↓reduceDIte, hm2]
      exact congrArg z (List.idxOf_get _)

private lemma card_tuples_containing_edge_split [Fintype V] [DecidableEq V] {j : ℕ} (hj : 1 ≤ j)
    (e : (⊤ : SimpleGraph V).edgeSet) (b_eq : Bool) :
    (Finset.univ.filter fun p : (Σ u : V, {v : V // v ≠ u} × {z : Fin (j + 1) → V //
        z 0 = u ∧ Function.Injective z}) ↦
        ((p.2.1.1 = p.2.2.1 ⟨1, by omega⟩) = b_eq) ∧
          e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2).card ≤
      if b_eq then 2 * j * Fintype.card V ^ (j - 1)
      else 2 * (j + 1) * Fintype.card V ^ j := by
  let T := Finset.univ.filter fun p : (Σ u : V, {v : V // v ≠ u} × {z : Fin (j + 1) → V //
      z 0 = u ∧ Function.Injective z}) ↦
      ((p.2.1.1 = p.2.2.1 ⟨1, by omega⟩) = b_eq) ∧
        e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2
  change T.card ≤ _
  obtain ⟨a, b, hab⟩ : ∃ a b : V, e.1 = s(a, b) := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ x y => exact ⟨x, y, rfl⟩
  let emb : (Σ u : V, {v : V // v ≠ u} × {z : Fin (j + 1) → V //
      z 0 = u ∧ Function.Injective z}) → (V × V × (Fin (j + 1) → V)) :=
    fun p ↦ (p.1, p.2.1.1, p.2.2.1)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨u₁, ⟨v₁, _⟩, ⟨z₁, _, _⟩⟩ ⟨u₂, ⟨v₂, _⟩, ⟨z₂, _, _⟩⟩ h
    simp only [emb, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  cases b_eq
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let g_head : (Bool × (Fin j → V)) → (V × V × (Fin (j + 1) → V)) := fun ⟨flip, tail⟩ ↦
      let u := if flip then b else a
      let v := if flip then a else b
      (u, v, Fin.cons u tail)
    let g_edge : (Fin j × Bool × V × (Fin (j - 1) → V)) → (V × V × (Fin (j + 1) → V)) :=
      fun ⟨i, flip, v, rest⟩ ↦
        let w := patchEdgeTuple a b i flip rest
        (w 0, v, w)
    have hsub : T.image emb ⊆
        (Finset.univ.image g_head) ∪ (Finset.univ.image g_edge) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨u, ⟨v, hvu⟩, ⟨z, hz0, _⟩⟩, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      have hedge := hp.2.2
      simp only [walkStarEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Subtype.ext_iff, hab] at hedge
      rcases hedge with htop | ⟨i, hi⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
        rcases Sym2.eq_iff.mp htop with ⟨hva, hub⟩ | ⟨hua, hvb⟩
        · refine ⟨(true, fun k ↦ z k.succ), Finset.mem_univ _, ?_⟩
          simp only [g_head, emb, ↓reduceIte]
          refine Prod.ext hub (Prod.ext hva ?_)
          ext m; cases m using Fin.cases with | zero => simp [hz0, hub] | succ k => simp
        · refine ⟨(false, fun k ↦ z k.succ), Finset.mem_univ _, ?_⟩
          simp only [g_head, emb, Bool.false_eq_true, ↓reduceIte]
          refine Prod.ext hua (Prod.ext hvb ?_)
          ext m; cases m using Fin.cases with | zero => simp [hz0, hua] | succ k => simp
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
        rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨rest, hrest⟩ := exists_patchEdgeTuple a b i false z (by simp [h1]) (by simp [h2])
          refine ⟨(i, false, v, rest), Finset.mem_univ _, ?_⟩
          simp only [g_edge, emb, hrest, hz0]
        · obtain ⟨rest, hrest⟩ := exists_patchEdgeTuple a b i true z (by simp [h1]) (by simp [h2])
          refine ⟨(i, true, v, rest), Finset.mem_univ _, ?_⟩
          simp only [g_edge, emb, hrest, hz0]
    calc T.card = (T.image emb).card := (Finset.card_image_of_injective T hemb_inj).symm
      _ ≤ ((Finset.univ.image g_head) ∪ (Finset.univ.image g_edge)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.image g_head).card + (Finset.univ.image g_edge).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Bool × (Fin j → V))).card +
            (Finset.univ : Finset (Fin j × Bool × V × (Fin (j - 1) → V))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * Fintype.card V ^ j + j * 2 * Fintype.card V * Fintype.card V ^ (j - 1) := by
          simp [Fintype.card_bool, Fintype.card_pi, Fintype.card_fin]; ring
      _ = 2 * (j + 1) * Fintype.card V ^ j := by
          have hpow : Fintype.card V * Fintype.card V ^ (j - 1) = Fintype.card V ^ j := by
            conv_rhs => rw [← Nat.sub_add_cancel hj]
            rw [pow_succ']
          calc 2 * Fintype.card V ^ j + j * 2 * Fintype.card V * Fintype.card V ^ (j - 1)
              = 2 * Fintype.card V ^ j + 2 * j * (Fintype.card V * Fintype.card V ^ (j - 1)) := by
                ring
            _ = 2 * Fintype.card V ^ j + 2 * j * Fintype.card V ^ j := by rw [hpow]
            _ = 2 * (j + 1) * Fintype.card V ^ j := by ring
  · simp only [↓reduceIte]
    let g_edge : (Fin j × Bool × (Fin (j - 1) → V)) → (V × V × (Fin (j + 1) → V)) :=
      fun ⟨i, flip, rest⟩ ↦
        let w := patchEdgeTuple a b i flip rest
        (w 0, w ⟨1, by omega⟩, w)
    have hsub : T.image emb ⊆ Finset.univ.image g_edge := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨u, ⟨v, hvu⟩, ⟨z, hz0, hzinj⟩⟩, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      have hv_eq : v = z ⟨1, by omega⟩ := by simpa using hp.2.1
      have hedge := hp.2.2
      have hin_img : e ∈ (Finset.univ : Finset (Fin j)).image (fun i ↦
          (⟨s(z i.castSucc, z i.succ), hzinj.ne (Fin.castSucc_lt_succ (i := i)).ne⟩ :
            (⊤ : SimpleGraph V).edgeSet)) := by
        simp only [walkStarEdges, Finset.mem_insert] at hedge
        rcases hedge with htop | himg
        · refine Finset.mem_image.mpr ⟨⟨0, hj⟩, Finset.mem_univ _, ?_⟩
          apply Subtype.ext
          have h0 : (⟨0, hj⟩ : Fin j).castSucc = 0 := by ext; simp
          have h1 : (⟨0, hj⟩ : Fin j).succ = ⟨1, by omega⟩ := by ext; simp
          have hlhs : s(z (⟨0, hj⟩ : Fin j).castSucc, z (⟨0, hj⟩ : Fin j).succ) = s(u, v) := by
            rw [h0, h1, hz0, ← hv_eq]
          dsimp only
          rw [hlhs, Sym2.eq_swap]
          exact (congrArg Subtype.val htop).symm
        · exact himg
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff, hab] at hin_img
      rcases hin_img with ⟨i, hi⟩
      rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rest, hrest⟩ := exists_patchEdgeTuple a b i false z (by simp [h1]) (by simp [h2])
        refine Finset.mem_image.mpr ⟨(i, false, rest), Finset.mem_univ _, ?_⟩
        simp only [g_edge, emb, hrest, hz0, hv_eq]
      · obtain ⟨rest, hrest⟩ := exists_patchEdgeTuple a b i true z (by simp [h1]) (by simp [h2])
        refine Finset.mem_image.mpr ⟨(i, true, rest), Finset.mem_univ _, ?_⟩
        simp only [g_edge, emb, hrest, hz0, hv_eq]
    calc T.card = (T.image emb).card := (Finset.card_image_of_injective T hemb_inj).symm
      _ ≤ (Finset.univ.image g_edge).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin j × Bool × (Fin (j - 1) → V))).card := Finset.card_image_le
      _ = 2 * j * Fintype.card V ^ (j - 1) := by
          simp [Fintype.card_bool, Fintype.card_pi, Fintype.card_fin]; ring

end PathWalkCounting

/-- **Simple-path second-moment expectation bound (`J_k`, `U_k + V_k`)**: under Theorem 2
hypotheses (`h_cond`, `β < 1`, `0 ≤ δ_low`),
`E[∑ u, d_G(u) * p_{k+1}(u)] ≤ C₆ * n ^ ((k + 2) * (1 - β + δ_av) + 1)`. -/
theorem expected_simplePath_moment_le (k : ℕ) {β δ_low δ_av γ₀ γ₁ : ℝ}
    (hβ₁ : β < 1) (hδ₀ : 0 ≤ δ_low)
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) :
    ∃ C₆ > 0, ∀ {V : Type*} [Fintype V] [Fintype (⊤ : SimpleGraph V).edgeSet],
      2 ≤ Fintype.card V →
      ∀ (h : (⊤ : SimpleGraph V).edgeSet → ℝ),
      (∀ e, γ₁ * (Fintype.card V : ℝ) ^ δ_low ≤ h e) →
      ((Nat.choose (Fintype.card V) 2 : ℝ)⁻¹ *
          ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2) ≤
        γ₀ * (Fintype.card V : ℝ) ^ ((k + 2 : ℕ) * δ_av)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (X : (⊤ : SimpleGraph V).edgeSet → Ω → ℕ),
      (∀ e, AEMeasurable (X e) P) → (∀ e ω, X e ω = 0 ∨ X e ω = 1) →
      iIndepFun X P →
      (∀ e, P.real {ω | X e ω = 1} = h e / (Fintype.card V : ℝ) ^ β) →
      P[fun ω ↦ by
        classical
        let G := edgeIndicatorGraph (fun e ↦ X e ω)
        exact ∑ u : V, (G.degree u : ℝ) * (G.simplePathCount u (k + 1) : ℝ)] ≤
        C₆ * (Fintype.card V : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by
  classical
  let K0 : ℝ := ((max γ₁ 1) / γ₁) ^ (k + 2)
  let C₆ : ℝ := 4 * (k + 2 : ℝ) ^ 2 * K0 * γ₀
  have hK0_pos : 0 < K0 := pow_pos (div_pos (lt_max_of_lt_left hγ₁) hγ₁) _
  have hC₆_pos : 0 < C₆ := by positivity
  refine ⟨C₆, hC₆_pos, fun {V} _ _ hn_ge2 h hh_lo hh_avg {Ω} _ P X hX_meas h01 hindep hp_eq ↦ ?_⟩
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hh_ge_γ₁ : ∀ e, γ₁ ≤ h e := fun e ↦ by
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ δ_low := Real.one_le_rpow hn1 hδ₀
    calc γ₁ = γ₁ * 1 := (mul_one γ₁).symm
      _ ≤ γ₁ * (n : ℝ) ^ δ_low := mul_le_mul_of_nonneg_left hpow hγ₁.le
      _ ≤ h e := hh_lo e
  have hh_nn : ∀ e, 0 ≤ h e := fun e ↦ hγ₁.le.trans (hh_ge_γ₁ e)
  have hX_exp : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      P[fun ω ↦ (X e ω : ℝ)] = h e / (n : ℝ) ^ β := fun e ↦ by
    let g := (hX_meas e).mk (X e)
    have hgm : Measurable g := (hX_meas e).measurable_mk
    have hae : X e =ᵐ[P] g := (hX_meas e).ae_eq_mk
    have hs : MeasurableSet {ω | g ω = 1} := hgm (measurableSet_singleton 1)
    have hfun_ae : (fun ω ↦ (X e ω : ℝ)) =ᵐ[P] ({ω | g ω = 1}.indicator 1) := by
      filter_upwards [hae] with ω hω
      rcases h01 e ω with h0 | h1
      · simp [← hω, h0]
      · simp [← hω, h1]
    have hset_ae : ({ω | X e ω = 1} : Set Ω) =ᵐ[P] ({ω | g ω = 1} : Set Ω) := by
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [integral_congr_ae hfun_ae, integral_indicator_one hs,
      ← measureReal_congr hset_ae, hp_eq e]
  have hdet_eq : ∀ ω : Ω,
      (by
        classical
        let G := edgeIndicatorGraph (fun e ↦ X e ω)
        exact ∑ u : V, (G.degree u : ℝ) * (G.simplePathCount u (k + 1) : ℝ)) =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        ∑ p : (Σ u : V, {v : V // v ≠ u} × {z : Fin (j + 1) → V //
            z 0 = u ∧ Function.Injective z}),
          ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (X e ω : ℝ) := fun ω ↦ by
    classical
    let x := fun e ↦ X e ω
    let G := edgeIndicatorGraph x
    have hx := fun e ↦ h01 e ω
    have hsum_u : ∀ u : V,
        (G.degree u : ℝ) * (G.simplePathCount u (k + 1) : ℝ) =
        ∑ j ∈ Finset.Icc 1 (k + 1),
          ∑ v : {v : V // v ≠ u}, ∑ z : {z : Fin (j + 1) → V // z 0 = u ∧ Function.Injective z},
            ∏ e ∈ walkStarEdges u v.1 v.2 z.1 z.2.2, (x e : ℝ) := fun u ↦ by
      have hdeg_sum : (G.degree u : ℝ) =
          ∑ v : {v : V // v ≠ u}, if G.Adj v.1 u then (1 : ℝ) else 0 := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum]
        symm
        have hbij : ∑ v ∈ (Finset.univ : Finset {v : V // v ≠ u}),
              (if G.Adj v.1 u then (1 : ℝ) else 0) =
            ∑ _v ∈ G.neighborFinset u, (1 : ℝ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact (G.mem_neighborFinset u v.1).mpr hv.symm
          · have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
            refine ⟨⟨w, hadj.ne.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, rfl⟩
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_one] using hbij
      have hsp_sum : (G.simplePathCount u (k + 1) : ℝ) =
          ∑ j ∈ Finset.Icc 1 (k + 1),
            ∑ z : {z : Fin (j + 1) → V // z 0 = u ∧ Function.Injective z},
              if G.IsWalkTuple z.1 then (1 : ℝ) else 0 := by
        rw [G.simplePathCount_eq_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun z _ ↦ z.1) (fun z hz ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_) (fun _ _ ↦ by simp)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact G.mem_simplePathLayerFinset.mpr ⟨z.2.1, z.2.2, hz⟩
        · rw [G.mem_simplePathLayerFinset] at hz
          exact ⟨⟨z, hz.1, hz.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2.2⟩, rfl⟩
      rw [hdeg_sum, hsp_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hiff := path_edges_present_iff hx u v.1 v.2 z.1 z.2.2
      by_cases hadj : G.Adj v.1 u ∧ G.IsWalkTuple z.1
      · simp only [hadj.1, hadj.2, ↓reduceIte, mul_one]
        exact (hiff.mp hadj).symm
      · have hne1 : ∏ e ∈ walkStarEdges u v.1 v.2 z.1 z.2.2, (x e : ℝ) ≠ 1 := mt hiff.mpr hadj
        have h01_prod : ∏ e ∈ walkStarEdges u v.1 v.2 z.1 z.2.2, (x e : ℝ) = 0 ∨
            ∏ e ∈ walkStarEdges u v.1 v.2 z.1 z.2.2, (x e : ℝ) = 1 := by
          have hall : ∀ s : Finset (⊤ : SimpleGraph V).edgeSet,
              ∏ e ∈ s, (x e : ℝ) = 0 ∨ ∏ e ∈ s, (x e : ℝ) = 1 := fun s ↦ by
            induction s using Finset.induction with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha]
              rcases hx a with h0 | h1
              · left; dsimp only [x]; rw [h0]; simp
              · rcases ih with h0' | h1'
                · left; dsimp only [x] at h0' ⊢; rw [h0']; simp
                · right; dsimp only [x] at h1' ⊢; rw [h1, h1']; norm_num
          exact hall _
        have hzero : ∏ e ∈ walkStarEdges u v.1 v.2 z.1 z.2.2, (x e : ℝ) = 0 :=
          h01_prod.resolve_right hne1
        rw [hzero]
        by_cases ha1 : G.Adj v.1 u
        · have ha2 : ¬ G.IsWalkTuple z.1 := fun h2 ↦ hadj ⟨ha1, h2⟩
          simp [ha1, ha2]
        · simp [ha1]
    change ∑ u : V, (G.degree u : ℝ) * (G.simplePathCount u (k + 1) : ℝ) = _
    calc ∑ u : V, (G.degree u : ℝ) * (G.simplePathCount u (k + 1) : ℝ)
        = ∑ u : V, ∑ j ∈ Finset.Icc 1 (k + 1),
            ∑ v : {v : V // v ≠ u}, ∑ z : {z : Fin (j + 1) → V // z 0 = u ∧ Function.Injective z},
              ∏ e ∈ walkStarEdges u v.1 v.2 z.1 z.2.2, (x e : ℝ) :=
            Finset.sum_congr rfl fun u _ ↦ hsum_u u
      _ = ∑ j ∈ Finset.Icc 1 (k + 1), ∑ u : V,
            ∑ v : {v : V // v ≠ u}, ∑ z : {z : Fin (j + 1) → V // z 0 = u ∧ Function.Injective z},
              ∏ e ∈ walkStarEdges u v.1 v.2 z.1 z.2.2, (x e : ℝ) := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 (k + 1),
            ∑ p : (Σ u : V, {v : V // v ≠ u} × {z : Fin (j + 1) → V //
                z 0 = u ∧ Function.Injective z}),
              ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (X e ω : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          symm
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          exact Fintype.sum_prod_type _
  have hterm_int : ∀ j ∈ Finset.Icc 1 (k + 1),
      ∀ p : (Σ u : V, {v : V // v ≠ u} × {z : Fin (j + 1) → V //
          z 0 = u ∧ Function.Injective z}),
      Integrable (fun ω ↦
        ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (X e ω : ℝ)) P := by
    intro j _ p
    refine Integrable.of_mem_Icc 0 1 ?_ ?_
    · refine (walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2).aemeasurable_fun_prod
        fun e _ ↦ measurable_from_top.comp_aemeasurable (hX_meas e)
    · filter_upwards with ω
      refine ⟨Finset.prod_nonneg fun e _ ↦ by positivity, ?_⟩
      refine Finset.prod_le_one₀ (fun e _ ↦ by positivity) fun e _ ↦ ?_
      rcases h01 e ω with h0 | h1
      · simp [h0]
      · simp [h1]
  have hint_eq :
      P[fun ω ↦ by
        classical
        let G := edgeIndicatorGraph (fun e ↦ X e ω)
        exact ∑ u : V, (G.degree u : ℝ) * (G.simplePathCount u (k + 1) : ℝ)] =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        ∑ p : (Σ u : V, {v : V // v ≠ u} × {z : Fin (j + 1) → V //
            z 0 = u ∧ Function.Injective z}),
          ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (h e / (n : ℝ) ^ β) := by
    have hfun : (fun ω ↦ by
        classical
        let G := edgeIndicatorGraph (fun e ↦ X e ω)
        exact ∑ u : V, (G.degree u : ℝ) * (G.simplePathCount u (k + 1) : ℝ)) =
        fun ω ↦ ∑ j ∈ Finset.Icc 1 (k + 1),
          ∑ p : (Σ u : V, {v : V // v ≠ u} × {z : Fin (j + 1) → V //
              z 0 = u ∧ Function.Injective z}),
            ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (X e ω : ℝ) :=
      funext hdet_eq
    rw [hfun, integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun p _ ↦ hterm_int j hj p]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun p _ ↦ hterm_int j hj p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finset_prod_eq_prod_integral hX_meas hindep h01]
    refine Finset.prod_congr rfl fun e _ ↦ hX_exp e
  rw [hint_eq]
  have hsum_h_top : ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2) ≤
      γ₀ * (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av) := by
    have hch_le : (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      rw [Nat.choose_two_right]
      have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have h2 : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
      have hnat : n * (n - 1) / 2 ≤ n ^ 2 := by nlinarith [show n * n = n ^ 2 by ring]
      have : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa using this
    have hch_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
      have hc : 0 < Nat.choose n 2 := Nat.choose_pos hn_ge2
      exact_mod_cast hc
    have h1 : ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2) ≤
        (Nat.choose n 2 : ℝ) * (γ₀ * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av)) := by
      rwa [inv_mul_le_iff₀ hch_pos] at hh_avg
    calc ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2)
        ≤ (Nat.choose n 2 : ℝ) * (γ₀ * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av)) := h1
      _ ≤ (n : ℝ) ^ (2 : ℕ) * (γ₀ * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av)) :=
          mul_le_mul_of_nonneg_right hch_le (by positivity)
      _ = γ₀ * (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av) := by ring
  have h_layer_bound : ∀ j ∈ Finset.Icc 1 (k + 1),
      (∑ p : (Σ u : V, {v : V // v ≠ u} × {z : Fin (j + 1) → V //
            z 0 = u ∧ Function.Injective z}),
          ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (h e / (n : ℝ) ^ β)) ≤
        4 * (j + 1 : ℝ) * K0 * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    let Ptype := Σ u : V, {v : V // v ≠ u} × {z : Fin (j + 1) → V //
      z 0 = u ∧ Function.Injective z}
    let P_T := (Finset.univ : Finset Ptype).filter fun p ↦ p.2.1.1 = p.2.2.1 ⟨1, by omega⟩
    let P_F := (Finset.univ : Finset Ptype).filter fun p ↦ p.2.1.1 ≠ p.2.2.1 ⟨1, by omega⟩
    have hsplit : ∑ p : Ptype,
          ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (h e / (n : ℝ) ^ β) =
        (∑ p ∈ P_T,
            ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (h e / (n : ℝ) ^ β)) +
          (∑ p ∈ P_F,
            ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (h e / (n : ℝ) ^ β)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Ptype ↦ p.2.1.1 = p.2.2.1 ⟨1, by omega⟩) _).symm
    have hterm_le : ∀ (b_eq : Bool) (p : Ptype),
        ((p.2.1.1 = p.2.2.1 ⟨1, by omega⟩) = b_eq) →
        ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (h e / (n : ℝ) ^ β) ≤
          K0 / (n : ℝ) ^ ((if b_eq then (j : ℝ) else ((j + 1 : ℕ) : ℝ)) * β) *
            ∑ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, h e ^ (k + 2) := by
      intro b_eq p hb
      let S := walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2
      have hcard := card_walkStarEdges_ge_and_le hj.1 p.1 p.2.1.1 p.2.1.2 p.2.2.1
        p.2.2.2.1 p.2.2.2.2
      have hcard1 : 1 ≤ S.card := hcard.2.1
      have hcard2 : S.card ≤ j + 1 := hcard.2.2
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hScard_eq : S.card = if b_eq then j else j + 1 := by
        calc S.card = if p.2.1.1 = p.2.2.1 ⟨1, by omega⟩ then j else j + 1 := hcard.1.symm
          _ = if b_eq then j else j + 1 := by
            cases b_eq
            · have hf : p.2.1.1 ≠ p.2.2.1 ⟨1, by omega⟩ := by simpa using hb
              simp [hf]
            · have ht : p.2.1.1 = p.2.2.1 ⟨1, by omega⟩ := by simpa using hb
              simp [ht]
      have hprod_div : ∏ e ∈ S, (h e / (n : ℝ) ^ β) = (∏ e ∈ S, h e) / ((n : ℝ) ^ β) ^ S.card := by
        rw [Finset.prod_div_distrib, Finset.prod_const]
      have hpow_beta : ((n : ℝ) ^ β) ^ S.card =
          (n : ℝ) ^ ((if b_eq then (j : ℝ) else ((j + 1 : ℕ) : ℝ)) * β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, hScard_eq]
        cases b_eq <;> simp [mul_comm]
      have hsum_h : ∏ e ∈ S, h e ≤ K0 * ∑ e ∈ S, h e ^ (k + 2) := by
        have h1 := prod_h_le_sum_pow S hS_ne h fun e _ ↦ hh_nn e
        have h2 : ∑ e ∈ S, h e ^ S.card ≤ ∑ e ∈ S, K0 * h e ^ (k + 2) :=
          Finset.sum_le_sum fun e _ ↦ h_pow_le_const_mul_pow_top hγ₁ (hh_ge_γ₁ e) (by omega)
        exact h1.trans (h2.trans (Finset.mul_sum S _ K0).symm.le)
      rw [hprod_div, hpow_beta, div_eq_mul_inv, mul_comm (∏ e ∈ S, h e) _]
      calc ((n : ℝ) ^ ((if b_eq then (j : ℝ) else ((j + 1 : ℕ) : ℝ)) * β))⁻¹ * ∏ e ∈ S, h e
          ≤ ((n : ℝ) ^ ((if b_eq then (j : ℝ) else ((j + 1 : ℕ) : ℝ)) * β))⁻¹ *
              (K0 * ∑ e ∈ S, h e ^ (k + 2)) := mul_le_mul_of_nonneg_left hsum_h (by positivity)
        _ = K0 / (n : ℝ) ^ ((if b_eq then (j : ℝ) else ((j + 1 : ℕ) : ℝ)) * β) *
              ∑ e ∈ S, h e ^ (k + 2) := by ring
    have hsplit_sum : ∀ (b_eq : Bool) (P_sub : Finset Ptype),
        (∀ p ∈ P_sub, (p.2.1.1 = p.2.2.1 ⟨1, by omega⟩) = b_eq) →
        ∑ p ∈ P_sub,
            ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (h e / (n : ℝ) ^ β) ≤
          K0 / (n : ℝ) ^ ((if b_eq then (j : ℝ) else ((j + 1 : ℕ) : ℝ)) * β) *
            ((if b_eq then (2 * j * n ^ (j - 1) : ℝ) else (2 * (j + 1) * n ^ j : ℝ)) *
              ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2)) := by
      intro b_eq P_sub hPb
      have h1 : ∑ p ∈ P_sub,
            ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (h e / (n : ℝ) ^ β) ≤
          K0 / (n : ℝ) ^ ((if b_eq then (j : ℝ) else ((j + 1 : ℕ) : ℝ)) * β) *
            ∑ p ∈ P_sub, ∑ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2,
              h e ^ (k + 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun p hp ↦ hterm_le b_eq p (hPb p hp)
      have hswap :
          ∑ p ∈ P_sub, ∑ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2,
              h e ^ (k + 2) ≤
            (if b_eq then (2 * j * n ^ (j - 1) : ℝ) else (2 * (j + 1) * n ^ j : ℝ)) *
              ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2) := by
        have hind_sum : ∀ p ∈ P_sub,
            ∑ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, h e ^ (k + 2) =
              ∑ e : (⊤ : SimpleGraph V).edgeSet,
                if e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2
                then h e ^ (k + 2) else 0 := fun p _ ↦ by
          symm
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
        calc ∑ p ∈ P_sub, ∑ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2,
                h e ^ (k + 2)
            = ∑ p ∈ P_sub, ∑ e : (⊤ : SimpleGraph V).edgeSet,
                if e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2
                then h e ^ (k + 2) else 0 := Finset.sum_congr rfl hind_sum
          _ = ∑ e : (⊤ : SimpleGraph V).edgeSet, ∑ p ∈ P_sub,
                if e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2
                then h e ^ (k + 2) else 0 := Finset.sum_comm
          _ ≤ ∑ e : (⊤ : SimpleGraph V).edgeSet,
                (if b_eq then (2 * j * n ^ (j - 1) : ℝ) else (2 * (j + 1) * n ^ j : ℝ)) *
                  h e ^ (k + 2) := by
              refine Finset.sum_le_sum fun e _ ↦ ?_
              have hcount_sub : (P_sub.filter fun p ↦
                  e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2) ⊆
                  Finset.univ.filter fun p : Ptype ↦
                    ((p.2.1.1 = p.2.2.1 ⟨1, by omega⟩) = b_eq) ∧
                      e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2 := fun p hp ↦ by
                rw [Finset.mem_filter] at hp ⊢
                exact ⟨Finset.mem_univ _, hPb p hp.1, hp.2⟩
              have hcard_le := (Finset.card_le_card hcount_sub).trans
                (card_tuples_containing_edge_split hj.1 e b_eq)
              have hcard_cast : ((P_sub.filter fun p ↦
                    e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2).card : ℝ) ≤
                  if b_eq then (2 * j * n ^ (j - 1) : ℝ) else (2 * (j + 1) * n ^ j : ℝ) := by
                cases b_eq <;> exact_mod_cast hcard_le
              have hsum_e : ∑ p ∈ P_sub,
                  (if e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2
                  then h e ^ (k + 2) else 0) =
                  ((P_sub.filter fun p ↦
                    e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2).card : ℝ) *
                    h e ^ (k + 2) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              rw [hsum_e]
              exact mul_le_mul_of_nonneg_right hcard_cast (pow_nonneg (hh_nn e) _)
          _ = (if b_eq then (2 * j * n ^ (j - 1) : ℝ) else (2 * (j + 1) * n ^ j : ℝ)) *
                ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2) := (Finset.mul_sum _ _ _).symm
      exact h1.trans (mul_le_mul_of_nonneg_left hswap (by positivity))
    have hT_bd := hsplit_sum true P_T fun p hp ↦ by rw [Finset.mem_filter] at hp; simpa using hp.2
    have hF_bd := hsplit_sum false P_F fun p hp ↦ by rw [Finset.mem_filter] at hp; simpa using hp.2
    have hT_pow :
        K0 / (n : ℝ) ^ ((j : ℝ) * β) *
            ((2 * j * n ^ (j - 1) : ℝ) * ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2)) ≤
          2 * (j + 1 : ℝ) * K0 * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by
      have hexp : (n : ℝ) ^ (j - 1) * (n : ℝ) ^ (2 : ℕ) / (n : ℝ) ^ ((j : ℝ) * β) *
          (n : ℝ) ^ ((k + 2 : ℕ) * δ_av) =
          (n : ℝ) ^ ((j : ℝ) * (1 - β) + 1 + (k + 2 : ℝ) * δ_av) := by
        rw [← Real.rpow_natCast (n : ℝ) (j - 1), ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_add hn_pos, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
          ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1
        have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj.1, Nat.cast_one]
        simp only [Nat.cast_add, Nat.cast_ofNat]; rw [hj1]; ring
      have hmono : (n : ℝ) ^ ((j : ℝ) * (1 - β) + 1 + (k + 2 : ℝ) * δ_av) ≤
          (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        have hjle : (j : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast (by omega : j ≤ k + 2)
        have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
        nlinarith
      calc K0 / (n : ℝ) ^ ((j : ℝ) * β) *
              ((2 * j * n ^ (j - 1) : ℝ) * ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2))
          ≤ K0 / (n : ℝ) ^ ((j : ℝ) * β) *
              ((2 * j * n ^ (j - 1) : ℝ) *
                (γ₀ * (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av))) := by gcongr
        _ = 2 * (j : ℝ) * K0 * γ₀ *
              ((n : ℝ) ^ (j - 1) * (n : ℝ) ^ (2 : ℕ) / (n : ℝ) ^ ((j : ℝ) * β) *
                (n : ℝ) ^ ((k + 2 : ℕ) * δ_av)) := by ring
        _ = 2 * (j : ℝ) * K0 * γ₀ *
              (n : ℝ) ^ ((j : ℝ) * (1 - β) + 1 + (k + 2 : ℝ) * δ_av) := by rw [hexp]
        _ ≤ 2 * (j + 1 : ℝ) * K0 * γ₀ *
              (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by
            refine mul_le_mul ?_ hmono (by positivity) (by positivity)
            have hj1 : (j : ℝ) ≤ (j + 1 : ℝ) := by linarith
            gcongr
    have hF_pow :
        K0 / (n : ℝ) ^ (((j + 1 : ℕ) : ℝ) * β) *
            ((2 * (j + 1) * n ^ j : ℝ) * ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2)) ≤
          2 * (j + 1 : ℝ) * K0 * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by
      have hexp : (n : ℝ) ^ j * (n : ℝ) ^ (2 : ℕ) /
            (n : ℝ) ^ (((j + 1 : ℕ) : ℝ) * β) * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av) =
          (n : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (1 - β) + 1 + (k + 2 : ℝ) * δ_av) := by
        rw [← Real.rpow_natCast (n : ℝ) j, ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_add hn_pos, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
          ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1; simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
      have hmono : (n : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (1 - β) + 1 + (k + 2 : ℝ) * δ_av) ≤
          (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        have hjle : ((j + 1 : ℕ) : ℝ) ≤ (k + 2 : ℝ) := by
          exact_mod_cast (by omega : j + 1 ≤ k + 2)
        have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
        nlinarith
      calc K0 / (n : ℝ) ^ (((j + 1 : ℕ) : ℝ) * β) *
              ((2 * (j + 1) * n ^ j : ℝ) * ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2))
          ≤ K0 / (n : ℝ) ^ (((j + 1 : ℕ) : ℝ) * β) *
              ((2 * (j + 1) * n ^ j : ℝ) *
                (γ₀ * (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av))) := by gcongr
        _ = 2 * ((j + 1 : ℕ) : ℝ) * K0 * γ₀ *
              ((n : ℝ) ^ j * (n : ℝ) ^ (2 : ℕ) / (n : ℝ) ^ (((j + 1 : ℕ) : ℝ) * β) *
                (n : ℝ) ^ ((k + 2 : ℕ) * δ_av)) := by
            simp only [Nat.cast_add, Nat.cast_one]; ring
        _ = 2 * (j + 1 : ℝ) * K0 * γ₀ *
              (n : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (1 - β) + 1 + (k + 2 : ℝ) * δ_av) := by
            rw [hexp]; simp [Nat.cast_add, Nat.cast_one]
        _ ≤ 2 * (j + 1 : ℝ) * K0 * γ₀ *
              (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
    rw [hsplit]
    calc _ ≤ 2 * (j + 1 : ℝ) * K0 * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) +
            2 * (j + 1 : ℝ) * K0 * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) :=
          add_le_add (hT_bd.trans (by simpa using hT_pow)) (hF_bd.trans (by simpa using hF_pow))
      _ = 4 * (j + 1 : ℝ) * K0 * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by ring
  calc ∑ j ∈ Finset.Icc 1 (k + 1),
          ∑ p : (Σ u : V, {v : V // v ≠ u} × {z : Fin (j + 1) → V //
              z 0 = u ∧ Function.Injective z}),
            ∏ e ∈ walkStarEdges p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2, (h e / (n : ℝ) ^ β)
      ≤ ∑ j ∈ Finset.Icc 1 (k + 1),
          4 * (j + 1 : ℝ) * K0 * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) :=
        Finset.sum_le_sum h_layer_bound
    _ ≤ ∑ _j ∈ Finset.Icc 1 (k + 1),
          4 * (k + 2 : ℝ) * K0 * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hjk : (j + 1 : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k + 2)
        gcongr
    _ ≤ C₆ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcnt : ((k + 1 + 1 - 1 : ℕ) : ℝ) ≤ (k + 2 : ℝ) := by
          exact_mod_cast (by omega : k + 1 + 1 - 1 ≤ k + 2)
        calc ((k + 1 + 1 - 1 : ℕ) : ℝ) *
              (4 * (k + 2 : ℝ) * K0 * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1))
            ≤ (k + 2 : ℝ) *
              (4 * (k + 2 : ℝ) * K0 * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1)) :=
              mul_le_mul_of_nonneg_right hcnt (by positivity)
          _ = C₆ * (n : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by simp [C₆]; ring

private noncomputable def simplePathMomentSum {V : Type*} [Fintype V] (k : ℕ)
    (x : (⊤ : SimpleGraph V).edgeSet → ℕ) : ℝ := by
  classical
  let G := edgeIndicatorGraph x
  exact ∑ u : V, (G.degree u : ℝ) * (G.simplePathCount u (k + 1) : ℝ)

private noncomputable def closedBallMomentSum {V : Type*} [Fintype V] (k : ℕ)
    (x : (⊤ : SimpleGraph V).edgeSet → ℕ) : ℝ := by
  classical
  let G := edgeIndicatorGraph x
  exact ∑ u : V, (G.degree u : ℝ) * (G.closedBallFinset u (k + 1)).card

private lemma simplePathMomentSum_norm_le {V : Type*} [Fintype V] (k : ℕ)
    (x : (⊤ : SimpleGraph V).edgeSet → ℕ) :
    ‖simplePathMomentSum k x‖ ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) *
      ∑ j ∈ Finset.Icc 1 (k + 1), (Fintype.card V : ℝ) ^ (j + 1) := by
  classical
  unfold simplePathMomentSum
  dsimp only
  let G := edgeIndicatorGraph x
  have hsp : ∀ u : V, (G.simplePathCount u (k + 1) : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 (k + 1), (Fintype.card V : ℝ) ^ (j + 1) := fun u ↦ by
    rw [G.simplePathCount_eq_sum, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle : (G.simplePathLayerFinset u j).card ≤
        (Finset.univ : Finset (Fin (j + 1) → V)).card := Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hnn : 0 ≤ ∑ u : V, (G.degree u : ℝ) * (G.simplePathCount u (k + 1) : ℝ) := by
    refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  calc ∑ u : V, (G.degree u : ℝ) * (G.simplePathCount u (k + 1) : ℝ)
      ≤ ∑ _u : V, (Fintype.card V : ℝ) *
          ∑ j ∈ Finset.Icc 1 (k + 1), (Fintype.card V : ℝ) ^ (j + 1) := by
        refine Finset.sum_le_sum fun u _ ↦ mul_le_mul
          (by exact_mod_cast (G.degree_lt_card_verts u).le)
          (hsp u) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) *
          ∑ j ∈ Finset.Icc 1 (k + 1), (Fintype.card V : ℝ) ^ (j + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma closedBallMomentSum_norm_le {V : Type*} [Fintype V] (k : ℕ)
    (x : (⊤ : SimpleGraph V).edgeSet → ℕ) :
    ‖closedBallMomentSum k x‖ ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
  classical
  unfold closedBallMomentSum
  dsimp only
  let G := edgeIndicatorGraph x
  have hnn : 0 ≤ ∑ u : V, (G.degree u : ℝ) * (G.closedBallFinset u (k + 1)).card := by
    refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  calc ∑ u : V, (G.degree u : ℝ) * (G.closedBallFinset u (k + 1)).card
      ≤ ∑ _u : V, (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
        refine Finset.sum_le_sum fun u _ ↦ mul_le_mul
          (by exact_mod_cast (G.degree_lt_card_verts u).le)
          (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma closedBallMomentSum_le {V : Type*} [Fintype V] (k : ℕ)
    (x : (⊤ : SimpleGraph V).edgeSet → ℕ) :
    closedBallMomentSum k x ≤ 2 * simplePathMomentSum k x := by
  classical
  unfold closedBallMomentSum simplePathMomentSum
  dsimp only
  let G := edgeIndicatorGraph x
  have hnat := sum_degree_mul_card_closedBallFinset_le G (r := k + 1) (by omega)
  have hcast : ((∑ u : V, G.degree u * (G.closedBallFinset u (k + 1)).card : ℕ) : ℝ) ≤
      ((2 * ∑ u : V, G.degree u * G.simplePathCount u (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  exact hcast

/-- **Ball-moment expectation bound (`J_k(n)`)**: consequence of
`expected_simplePath_moment_le` and `sum_degree_mul_card_closedBallFinset_le` matching eq.
`jk_est`. -/
theorem expected_ball_moment_le (k : ℕ) {β δ_low δ_av γ₀ γ₁ : ℝ}
    (hβ₁ : β < 1) (hδ₀ : 0 ≤ δ_low)
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) :
    ∃ C₆ > 0, ∀ {V : Type*} [Fintype V] [Fintype (⊤ : SimpleGraph V).edgeSet],
      2 ≤ Fintype.card V →
      ∀ (h : (⊤ : SimpleGraph V).edgeSet → ℝ),
      (∀ e, γ₁ * (Fintype.card V : ℝ) ^ δ_low ≤ h e) →
      ((Nat.choose (Fintype.card V) 2 : ℝ)⁻¹ *
          ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2) ≤
        γ₀ * (Fintype.card V : ℝ) ^ ((k + 2 : ℕ) * δ_av)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (X : (⊤ : SimpleGraph V).edgeSet → Ω → ℕ),
      (∀ e, AEMeasurable (X e) P) → (∀ e ω, X e ω = 0 ∨ X e ω = 1) →
      iIndepFun X P →
      (∀ e, P.real {ω | X e ω = 1} = h e / (Fintype.card V : ℝ) ^ β) →
      P[fun ω ↦ by
        classical
        let G := edgeIndicatorGraph (fun e ↦ X e ω)
        exact ∑ u : V, (G.degree u : ℝ) * (G.closedBallFinset u (k + 1)).card] ≤
        C₆ * (Fintype.card V : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by
  classical
  obtain ⟨C, hC_pos, hC⟩ := expected_simplePath_moment_le k hβ₁ hδ₀ hγ₀ hγ₁
  refine ⟨2 * C, by positivity, fun {V} _ _ hn h hh_lo hh_avg {Ω} _ P X hX h01 hindep hp ↦ ?_⟩
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hX_pi : AEMeasurable (fun ω e ↦ X e ω) P := aemeasurable_pi_iff.mpr hX
  have hint_rhs : Integrable (fun ω ↦ simplePathMomentSum k (fun e ↦ X e ω)) P :=
    Integrable.of_bound
      ((measurable_pi_nat_fun (simplePathMomentSum k)).comp_aemeasurable hX_pi).aestronglyMeasurable
      _ (Filter.Eventually.of_forall fun ω ↦ simplePathMomentSum_norm_le k (fun e ↦ X e ω))
  have hint_lhs : Integrable (fun ω ↦ closedBallMomentSum k (fun e ↦ X e ω)) P :=
    Integrable.of_bound
      ((measurable_pi_nat_fun (closedBallMomentSum k)).comp_aemeasurable hX_pi).aestronglyMeasurable
      _ (Filter.Eventually.of_forall fun ω ↦ closedBallMomentSum_norm_le k (fun e ↦ X e ω))
  have hmono : P[fun ω ↦ closedBallMomentSum k (fun e ↦ X e ω)] ≤
      P[fun ω ↦ 2 * simplePathMomentSum k (fun e ↦ X e ω)] :=
    integral_mono hint_lhs (hint_rhs.const_mul 2) fun ω ↦
      closedBallMomentSum_le k (fun e ↦ X e ω)
  have hmain := hC hn h hh_lo hh_avg P X hX h01 hindep hp
  change P[fun ω ↦ simplePathMomentSum k (fun e ↦ X e ω)] ≤ _ at hmain
  change P[fun ω ↦ closedBallMomentSum k (fun e ↦ X e ω)] ≤ _
  calc P[fun ω ↦ closedBallMomentSum k (fun e ↦ X e ω)]
      ≤ P[fun ω ↦ 2 * simplePathMomentSum k (fun e ↦ X e ω)] := hmono
    _ = (2 : ℝ) * P[fun ω ↦ simplePathMomentSum k (fun e ↦ X e ω)] :=
        integral_const_mul (2 : ℝ) _
    _ ≤ 2 * (C * (Fintype.card V : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1)) :=
        mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = 2 * C * (Fintype.card V : ℝ) ^ ((k + 2 : ℝ) * (1 - β + δ_av) + 1) := by ring

end SecondMomentEstimate

end Papers.arxiv_2108_07650
