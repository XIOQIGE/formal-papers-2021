module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kozik, "Improving Gebauer's
   construction of 3-chromatic hypergraphs with few edges", arXiv:2102.11674 (v1),
   https://arxiv.org/abs/2102.11674. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11674.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gebauer's Construction of Non-2-Colorable Uniform Hypergraphs

This module formalizes Gebauer's deterministic construction of 3-chromatic `k`-uniform hypergraphs
with `2 ^ (k + Θ(k ^ (2 / 3)))` edges and its probabilistic correctness and counting analysis,
following Jakub Kozik, *"Improving Gebauer's construction of 3-chromatic hypergraphs with few
edges"* (`arXiv:2102.11674v1`, `constructivePropB.arXiv.tex`, Section 2: Sections 2.1, 2.2, 2.3,
and Section 3 lines 313–318).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

* Section 2.2 (`constructivePropB.arXiv.tex`, lines 251–272): submatrix and global hypergraphs
  `gebauerSubmatrixHypergraph` and `gebauerHypergraph` using all shift sequences `[s] ^ t`, and
  edge `(t * q)`-uniformity (`isUniform_gebauerHypergraph`).
* Section 2.2 (`constructivePropB.arXiv.tex`, lines 276–281) & Section 3 (lines 316–318): exact
  per-column shift count `card_shifts_col_mono`, fixed-column monochromatic probability bound
  `prob_col_mono_ge_two_zpow`, expected monochromatic column formula `expected_monoCols_eq` and
  lower bound `expected_monoCols_ge`, existence of a good shift `exists_isGoodShift`, existence of
  a monochromatic submatrix hyperedge `exists_monochromatic_edge_gebauerSubmatrixHypergraph`,
  failure of 2-colorability and Property B (`gebauerHypergraph_not_isTwoColorable`,
  `gebauerHypergraph_not_hasPropertyB`), and 3-colorability (`gebauerHypergraph_isThreeColorable`).
* Section 2.3 (`constructivePropB.arXiv.tex`, lines 283–304): binomial upper bound
  `choose_le_exp_mul_div_pow`, submatrix edge bound `card_gebauerSubmatrixHypergraph_le`, exact
  base-2 exponential rewrite `gebauer_submatrix_bound_eq_two_rpow` at `s = q * 2 ^ t`, global
  strict edge bound `card_gebauerHypergraph_lt`, `Θ(k ^ (2 / 3))` optimization of the excess
  exponent `gebauerExcessExponent` (`gebauerExcessExponent_ge_two_thirds`,
  `gebauerExcessExponent_le_two_thirds`), full `2 ^ (k + Θ(k ^ (2 / 3)))` hypergraph realization
  `gebauerHypergraph_two_thirds_regime`, and concrete witness `gebauerHypergraph_witness_four`.

## Formalization notes

None. See `Papers/arxiv-2102.11674/README.md` (Formalization Notes) for paper-wide notes.
-/

public section

namespace Papers.arxiv_2102_11674

open scoped Finset

section Construction

/-- Gebauer's `(t * q)`-uniform submatrix hypergraph `H_M` generated on `SubmatrixVertex t s` by
pairing every shift sequence `σ ∈ [s] ^ t` with every `q`-element column subset `I ⊆ ZMod s`. -/
def gebauerSubmatrixHypergraph (t q s : ℕ) [NeZero s] :
    TauCeti.UniformHypergraph (t * q) (SubmatrixVertex t s) :=
  shiftSetSubmatrixHypergraph t q s Finset.univ

/-- Definitional unfolding of `gebauerSubmatrixHypergraph`. -/
theorem gebauerSubmatrixHypergraph_def (t q s : ℕ) [NeZero s] :
    gebauerSubmatrixHypergraph t q s = shiftSetSubmatrixHypergraph t q s Finset.univ := by rfl

/-- Hyperedge membership characterization for `gebauerSubmatrixHypergraph`. -/
@[simp, grind =] theorem mem_edges_gebauerSubmatrixHypergraph_iff {t q s : ℕ} [NeZero s]
    {e : Finset (SubmatrixVertex t s)} :
    e ∈ (gebauerSubmatrixHypergraph t q s).edges ↔
      ∃ (σ : Fin t → ZMod s) (I : Finset (ZMod s)), #I = q ∧ submatrixEdge σ I = e := by
  simp [gebauerSubmatrixHypergraph]

/-- Gebauer's `(t * q)`-uniform global hypergraph on `MatrixVertex t s` obtained by uniting the
lifted submatrix hypergraphs `H_M` over all `M : RowSubmatrix t`. -/
noncomputable def gebauerHypergraph (t q s : ℕ) [NeZero s] :
    TauCeti.UniformHypergraph (t * q) (MatrixVertex t s) :=
  shiftSetGlobalHypergraph t q s Finset.univ

/-- Definitional unfolding of `gebauerHypergraph`. -/
theorem gebauerHypergraph_def (t q s : ℕ) [NeZero s] :
    gebauerHypergraph t q s = shiftSetGlobalHypergraph t q s Finset.univ := by rfl

/-- Hyperedge membership characterization for `gebauerHypergraph`. -/
@[simp, grind =] theorem mem_edges_gebauerHypergraph_iff {t q s : ℕ} [NeZero s]
    {e : Finset (MatrixVertex t s)} :
    e ∈ (gebauerHypergraph t q s).edges ↔
      ∃ M : RowSubmatrix t, ∃ f ∈ (gebauerSubmatrixHypergraph t q s).edges,
        liftSubmatrixEdge M f = e := by
  simp [gebauerHypergraph, gebauerSubmatrixHypergraph]

/-- Every hyperedge of `(gebauerHypergraph t q s).toHypergraph` has cardinality `t * q`. -/
theorem isUniform_gebauerHypergraph (t q s : ℕ) [NeZero s] :
    (gebauerHypergraph t q s).toHypergraph.IsUniform (t * q) :=
  isUniform_toHypergraph_shiftSetGlobalHypergraph t q s Finset.univ

end Construction

section ExpectationAndCorrectness

private def colShiftEquiv (t : ℕ) {s : ℕ} (y : ZMod s) :
    (Fin t → ZMod s) ≃ (Fin t → ZMod s) where
  toFun τ i := y - τ i
  invFun σ i := y - σ i
  left_inv τ := funext fun i ↦ sub_sub_cancel y (τ i)
  right_inv σ := funext fun i ↦ sub_sub_cancel y (σ i)

@[simp] private theorem colShiftEquiv_symm_apply {t s : ℕ} (y : ZMod s)
    (σ : Fin t → ZMod s) (i : Fin t) :
    (colShiftEquiv t y).symm σ i = y - σ i := by rfl

/-- For any fixed column `y : ZMod s`, the number of shift sequences `σ : Fin t → ZMod s` making
column `y` monochromatic of color `b` equals `∏ i : Fin t, #(rowColorCols C b i)`. -/
theorem card_shifts_col_mono {t s : ℕ} [NeZero s] (C : SubmatrixVertex t s → Bool)
    (b : Bool) (y : ZMod s) :
    #(Finset.univ.filter (fun σ : Fin t → ZMod s ↦ y ∈ monoCols C b σ)) =
      ∏ i : Fin t, #(rowColorCols C b i) := by
  let P : Finset (Fin t → ZMod s) := Fintype.piFinset (fun i : Fin t ↦ rowColorCols C b i)
  have hmap : P.map (colShiftEquiv t y).toEmbedding =
      Finset.univ.filter (fun σ : Fin t → ZMod s ↦ y ∈ monoCols C b σ) := by
    ext σ
    simp [P, Finset.mem_map_equiv]
  rw [← hmap, Finset.card_map, Fintype.card_piFinset]

/-- Under a uniformly random shift sequence `σ ∈ [s] ^ t`, if `b` dominates every row of `C`, the
probability that a fixed column `y` is `b`-monochromatic is at least `(1 / 2) ^ t`. -/
theorem prob_col_mono_ge_two_zpow {t s : ℕ} [NeZero s] {C : SubmatrixVertex t s → Bool}
    {b : Bool} (hC : IsConsistentlyDominatedBy C b) (y : ZMod s) :
    (1 / (2 : ℝ)) ^ t ≤
      (#(Finset.univ.filter (fun σ : Fin t → ZMod s ↦ y ∈ monoCols C b σ)) : ℝ) /
        ((s : ℝ) ^ t) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  rw [card_shifts_col_mono, Nat.cast_prod]
  have hpow : ((s : ℝ) ^ t) = ∏ _i : Fin t, (s : ℝ) := by simp
  have hhalf : (1 / (2 : ℝ)) ^ t = ∏ _i : Fin t, (1 / (2 : ℝ)) := by simp
  rw [hpow, hhalf, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
  have hdom : (s : ℝ) / 2 ≤ (#(rowColorCols C b i) : ℝ) :=
    isRowDominating_iff_real.mp (isConsistentlyDominatedBy_iff.mp hC i)
  rw [div_le_div_iff₀ (by norm_num) hs_pos]
  linarith

/-- Double-counting identity summing monochromatic columns over all shift sequences `σ`. -/
theorem sum_card_monoCols_eq {t s : ℕ} [NeZero s] (C : SubmatrixVertex t s → Bool) (b : Bool) :
    (∑ σ : Fin t → ZMod s, #(monoCols C b σ)) = s * ∏ i : Fin t, #(rowColorCols C b i) := by
  have h1 : ∀ σ : Fin t → ZMod s,
      #(monoCols C b σ) = ∑ y : ZMod s, if y ∈ monoCols C b σ then 1 else 0 := fun σ ↦ by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_univ_mem]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ y : ZMod s,
      (∑ σ : Fin t → ZMod s, if y ∈ monoCols C b σ then 1 else 0) =
        #(Finset.univ.filter (fun σ : Fin t → ZMod s ↦ y ∈ monoCols C b σ)) := fun y ↦ by
    rw [Finset.sum_boole, Nat.cast_id]
  simp_rw [h2, card_shifts_col_mono]
  simp

/-- Exact expected number of `b`-monochromatic columns in `M(σ)` under a uniformly random shift
sequence `σ ∈ [s] ^ t`. -/
theorem expected_monoCols_eq {t s : ℕ} [NeZero s] (C : SubmatrixVertex t s → Bool) (b : Bool) :
    (∑ σ : Fin t → ZMod s, (#(monoCols C b σ) : ℝ)) / ((s : ℝ) ^ t) =
      (s : ℝ) * ∏ i : Fin t, ((#(rowColorCols C b i) : ℝ) / (s : ℝ)) := by
  have hsum : (∑ σ : Fin t → ZMod s, (#(monoCols C b σ) : ℝ)) =
      (s : ℝ) * ∏ i : Fin t, (#(rowColorCols C b i) : ℝ) := by
    exact_mod_cast sum_card_monoCols_eq C b
  have hpow : ((s : ℝ) ^ t) = ∏ _i : Fin t, (s : ℝ) := by simp
  rw [hsum, mul_div_assoc, hpow, ← Finset.prod_div_distrib]

/-- When `b` dominates every row of `C`, the expected number of `b`-monochromatic columns under a
uniformly random shift `σ ∈ [s] ^ t` is at least `s / 2 ^ t`. -/
theorem expected_monoCols_ge {t s : ℕ} [NeZero s] {C : SubmatrixVertex t s → Bool}
    {b : Bool} (hC : IsConsistentlyDominatedBy C b) :
    (s : ℝ) / (2 : ℝ) ^ t ≤
      (∑ σ : Fin t → ZMod s, (#(monoCols C b σ) : ℝ)) / ((s : ℝ) ^ t) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  rw [expected_monoCols_eq]
  have hlhs : (s : ℝ) / (2 : ℝ) ^ t = (s : ℝ) * ∏ _i : Fin t, (1 / (2 : ℝ)) := by
    simp [div_eq_mul_inv]
  rw [hlhs]
  refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
  have hdom : (s : ℝ) / 2 ≤ (#(rowColorCols C b i) : ℝ) :=
    isRowDominating_iff_real.mp (isConsistentlyDominatedBy_iff.mp hC i)
  rw [div_le_div_iff₀ (by norm_num) hs_pos]
  linarith

/-- Averaging principle: if `b` dominates every row of `C`, there exists a shift sequence `σ` with
at least `s / 2 ^ t` monochromatic columns of color `b`. -/
theorem exists_monoCols_ge_div_two_pow {t s : ℕ} [NeZero s] {C : SubmatrixVertex t s → Bool}
    {b : Bool} (hC : IsConsistentlyDominatedBy C b) :
    ∃ σ : Fin t → ZMod s, (s : ℝ) / (2 : ℝ) ^ t ≤ (#(monoCols C b σ) : ℝ) := by
  by_contra! hlt
  have hs_pos : (0 : ℝ) < (s : ℝ) ^ t := by
    positivity [Nat.pos_of_ne_zero (NeZero.ne s)]
  have hne : (Finset.univ : Finset (Fin t → ZMod s)).Nonempty :=
    ⟨fun _ ↦ 0, Finset.mem_univ _⟩
  have hsum_lt : (∑ σ : Fin t → ZMod s, (#(monoCols C b σ) : ℝ)) <
      ∑ _σ : Fin t → ZMod s, (s : ℝ) / (2 : ℝ) ^ t :=
    Finset.sum_lt_sum_of_nonempty hne fun σ _ ↦ hlt σ
  have hsum_eq : (∑ _σ : Fin t → ZMod s, (s : ℝ) / (2 : ℝ) ^ t) =
      ((s : ℝ) ^ t) * ((s : ℝ) / (2 : ℝ) ^ t) := by simp
  have havg_lt : (∑ σ : Fin t → ZMod s, (#(monoCols C b σ) : ℝ)) / ((s : ℝ) ^ t) <
      (s : ℝ) / (2 : ℝ) ^ t := by
    rw [div_lt_iff₀ hs_pos, mul_comm]
    linarith
  linarith [expected_monoCols_ge hC]

/-- Every red-dominated coloring of `SubmatrixVertex t s` admits at least one good shift sequence
`σ : Fin t → ZMod s`. -/
theorem exists_isGoodShift {t s : ℕ} [NeZero s] {C : SubmatrixVertex t s → Bool}
    (hC : IsRedDominated C) : ∃ σ : Fin t → ZMod s, IsGoodShift C σ := by
  rcases exists_monoCols_ge_div_two_pow (isRedDominated_iff.mp hC) with ⟨σ, hσ⟩
  exact ⟨σ, isGoodShift_iff.mpr hσ⟩

/-- When `q * 2 ^ t ≤ s` and `b` dominates every row of `C`, some shift `σ` produces at least `q`
monochromatic columns of color `b`. -/
theorem exists_monoCols_ge_of_consistentlyDominatedBy {t q s : ℕ} [NeZero s]
    {C : SubmatrixVertex t s → Bool} {b : Bool} (hC : IsConsistentlyDominatedBy C b)
    (hs : (q : ℝ) * (2 : ℝ) ^ t ≤ (s : ℝ)) :
    ∃ σ : Fin t → ZMod s, q ≤ #(monoCols C b σ) := by
  rcases exists_monoCols_ge_div_two_pow hC with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  have hq : (q : ℝ) ≤ (s : ℝ) / (2 : ℝ) ^ t :=
    (le_div_iff₀ (by positivity)).mpr hs
  exact_mod_cast hq.trans hσ

/-- When `q * 2 ^ t ≤ s`, every `b`-consistently dominated coloring of `SubmatrixVertex t s`
produces a `b`-monochromatic hyperedge in `gebauerSubmatrixHypergraph t q s`. -/
theorem exists_monochromatic_edge_gebauerSubmatrixHypergraph {t q s : ℕ} [NeZero s]
    {C : SubmatrixVertex t s → Bool} {b : Bool} (hC : IsConsistentlyDominatedBy C b)
    (hs : q * 2 ^ t ≤ s) :
    ∃ e ∈ (gebauerSubmatrixHypergraph t q s).edges, ∀ p ∈ e, C p = b := by
  have hsR : (q : ℝ) * (2 : ℝ) ^ t ≤ (s : ℝ) := by exact_mod_cast hs
  rcases exists_monoCols_ge_of_consistentlyDominatedBy hC hsR with ⟨σ, hq⟩
  exact exists_monochromatic_edge_shiftSetSubmatrixHypergraph (Finset.mem_univ σ) hq

/-- **Gebauer non-2-colorability.** Whenever `1 ≤ t` and `q * 2 ^ t ≤ s`,
`(gebauerHypergraph t q s).toHypergraph` is not 2-colorable. -/
theorem gebauerHypergraph_not_isTwoColorable {t q s : ℕ} [NeZero s] (ht : 1 ≤ t)
    (hs : q * 2 ^ t ≤ s) : ¬ (gebauerHypergraph t q s).toHypergraph.IsTwoColorable := by
  refine not_isTwoColorable_shiftSetGlobalHypergraph ht fun C hC ↦ ?_
  have hsR : (q : ℝ) * (2 : ℝ) ^ t ≤ (s : ℝ) := by exact_mod_cast hs
  rcases exists_monoCols_ge_of_consistentlyDominatedBy (isRedDominated_iff.mp hC) hsR with ⟨σ, hq⟩
  exact ⟨σ, Finset.mem_univ σ, hq⟩

/-- **Gebauer failure of Property B.** Whenever `1 ≤ t` and `q * 2 ^ t ≤ s`,
`(gebauerHypergraph t q s).toHypergraph` does not have Property B. -/
theorem gebauerHypergraph_not_hasPropertyB {t q s : ℕ} [NeZero s] (ht : 1 ≤ t)
    (hs : q * 2 ^ t ≤ s) : ¬ (gebauerHypergraph t q s).toHypergraph.HasPropertyB := by
  rw [← isTwoColorable_toHypergraph_iff_hasPropertyB]
  exact gebauerHypergraph_not_isTwoColorable ht hs

/-- **Gebauer 3-colorability.** Whenever `2 ≤ t` and `1 ≤ q`,
`(gebauerHypergraph t q s).toHypergraph` admits a proper 3-coloring. -/
theorem gebauerHypergraph_isThreeColorable {t q s : ℕ} [NeZero s] (ht : 2 ≤ t) (hq : 1 ≤ q) :
    ∃ c : MatrixVertex t s → Fin 3,
      (gebauerHypergraph t q s).toHypergraph.IsProperColoring c :=
  isThreeColorable_shiftSetGlobalHypergraph ht hq Finset.univ

end ExpectationAndCorrectness

section CountingAndOptimization

/-- Standard upper bound `(s.choose q : ℝ) ≤ (e * s / q) ^ q` for `1 ≤ q` and all `s : ℕ`. -/
theorem choose_le_exp_mul_div_pow (s : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (s.choose q : ℝ) ≤ (Real.exp 1 * (s : ℝ) / (q : ℝ)) ^ q := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hfact_pos : (0 : ℝ) < q.factorial := by positivity [Nat.factorial_pos q]
  have hdesc : s.choose q * q.factorial ≤ s ^ q := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow s q
  have hdescR : (s.choose q : ℝ) * (q.factorial : ℝ) ≤ (s : ℝ) ^ q := by exact_mod_cast hdesc
  have hexp_term : (q : ℝ) ^ q / (q.factorial : ℝ) ≤ Real.exp (q : ℝ) := by
    calc (q : ℝ) ^ q / (q.factorial : ℝ)
        ≤ ∑ i ∈ Finset.range (q + 1), (q : ℝ) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ ↦ (q : ℝ) ^ i / (i.factorial : ℝ))
            (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
      _ ≤ Real.exp (q : ℝ) := Real.sum_le_exp_of_nonneg hq_pos.le (q + 1)
  have hexp_pow : Real.exp (q : ℝ) = (Real.exp 1) ^ q := by simp
  rw [hexp_pow] at hexp_term
  have hinv_fact : 1 / (q.factorial : ℝ) ≤ (Real.exp 1 / (q : ℝ)) ^ q := by
    rw [div_pow, div_le_div_iff₀ hfact_pos (pow_pos hq_pos q)]
    have h1 := (div_le_iff₀ hfact_pos).mp hexp_term
    linarith
  calc (s.choose q : ℝ)
      ≤ (s : ℝ) ^ q * (1 / (q.factorial : ℝ)) := by
        rw [mul_one_div, le_div_iff₀ hfact_pos]; exact hdescR
    _ ≤ (s : ℝ) ^ q * (Real.exp 1 / (q : ℝ)) ^ q :=
        mul_le_mul_of_nonneg_left hinv_fact (by positivity)
    _ = (Real.exp 1 * (s : ℝ) / (q : ℝ)) ^ q := by
        rw [← mul_pow]; ring

/-- Submatrix hyperedge count bound `≤ s ^ t * (e * s / q) ^ q` for `1 ≤ q`. -/
theorem card_gebauerSubmatrixHypergraph_le {t q s : ℕ} [NeZero s] (hq : 1 ≤ q) :
    (#(gebauerSubmatrixHypergraph t q s).edges : ℝ) ≤
      (s : ℝ) ^ t * (Real.exp 1 * (s : ℝ) / (q : ℝ)) ^ q := by
  have hcard : #(gebauerSubmatrixHypergraph t q s).edges ≤ s ^ t * s.choose q := by
    simpa [gebauerSubmatrixHypergraph] using
      card_edges_shiftSetSubmatrixHypergraph_le t q s Finset.univ
  calc (#(gebauerSubmatrixHypergraph t q s).edges : ℝ)
      ≤ ((s ^ t * s.choose q : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (s : ℝ) ^ t * (s.choose q : ℝ) := by push_cast; rfl
    _ ≤ (s : ℝ) ^ t * (Real.exp 1 * (s : ℝ) / (q : ℝ)) ^ q :=
        mul_le_mul_of_nonneg_left (choose_le_exp_mul_div_pow s hq) (by positivity)

/-- Base-2 exponential identity for the submatrix edge bound at `s = q * 2 ^ t` (`k = t * q`). -/
theorem gebauer_submatrix_bound_eq_two_rpow (t : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ((q * 2 ^ t : ℕ) : ℝ) ^ t * (Real.exp 1 * ((q * 2 ^ t : ℕ) : ℝ) / (q : ℝ)) ^ q =
      (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (q : ℝ) + (t : ℝ) ^ 2 +
        (q : ℝ) * Real.logb 2 (Real.exp 1) + (t : ℝ) * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne : (2 : ℝ) ≠ 1 := by norm_num
  push_cast
  have hsimp : Real.exp 1 * ((q : ℝ) * (2 : ℝ) ^ t) / (q : ℝ) = Real.exp 1 * (2 : ℝ) ^ t := by
    field_simp
  rw [hsimp, mul_pow, mul_pow]
  have hqt : (q : ℝ) ^ t = (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (q : ℝ)) := by
    conv_lhs => rw [← Real.rpow_logb h2pos h2ne hq_pos]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le, mul_comm]
  have htt : ((2 : ℝ) ^ t) ^ t = (2 : ℝ) ^ ((t : ℝ) ^ 2) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    push_cast; ring_nf
  have heq : (Real.exp 1) ^ q = (2 : ℝ) ^ ((q : ℝ) * Real.logb 2 (Real.exp 1)) := by
    conv_lhs => rw [← Real.rpow_logb h2pos h2ne (Real.exp_pos 1)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le, mul_comm]
  have htq : ((2 : ℝ) ^ t) ^ q = (2 : ℝ) ^ ((t : ℝ) * (q : ℝ)) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    push_cast; rfl
  rw [hqt, htt, heq, htq, ← Real.rpow_add h2pos, ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
  ring_nf

/-- Strict global hyperedge upper bound at `s = q * 2 ^ t` for `1 ≤ t` and `1 ≤ q`. -/
theorem card_gebauerHypergraph_lt {t q s : ℕ} [NeZero s] (ht : 1 ≤ t) (hq : 1 ≤ q)
    (hs : s = q * 2 ^ t) :
    (#(gebauerHypergraph t q s).edges : ℝ) <
      (2 : ℝ) ^ (2 * (t : ℝ) + (t : ℝ) * Real.logb 2 (q : ℝ) + (t : ℝ) ^ 2 +
        (q : ℝ) * Real.logb 2 (Real.exp 1) + (t : ℝ) * (q : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have hq_pos : (0 : ℝ) < q := by positivity
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hglob : #(gebauerHypergraph t q s).edges ≤
      (2 * t - 1).choose t * (s ^ t * s.choose q) := by
    simpa [gebauerHypergraph] using card_edges_shiftSetGlobalHypergraph_le t q s Finset.univ
  have hsub_pos : 0 < (s : ℝ) ^ t * (Real.exp 1 * (s : ℝ) / (q : ℝ)) ^ q := by positivity
  have hrow_lt : ((2 * t - 1).choose t : ℝ) < (2 : ℝ) ^ (2 * (t : ℝ)) := by
    have h := card_rowSubmatrix_lt_two_pow ht
    rwa [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  calc (#(gebauerHypergraph t q s).edges : ℝ)
      ≤ ((2 * t - 1).choose t : ℝ) * ((s : ℝ) ^ t * (s.choose q : ℝ)) := by
        exact_mod_cast hglob
    _ ≤ ((2 * t - 1).choose t : ℝ) *
          ((s : ℝ) ^ t * (Real.exp 1 * (s : ℝ) / (q : ℝ)) ^ q) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (choose_le_exp_mul_div_pow s hq) (by positivity)
    _ < (2 : ℝ) ^ (2 * (t : ℝ)) *
          ((s : ℝ) ^ t * (Real.exp 1 * (s : ℝ) / (q : ℝ)) ^ q) :=
        mul_lt_mul_of_pos_right hrow_lt hsub_pos
    _ = (2 : ℝ) ^ (2 * (t : ℝ) + (t : ℝ) * Real.logb 2 (q : ℝ) + (t : ℝ) ^ 2 +
          (q : ℝ) * Real.logb 2 (Real.exp 1) + (t : ℝ) * (q : ℝ)) := by
        subst hs
        rw [gebauer_submatrix_bound_eq_two_rpow t hq, ← Real.rpow_add h2pos]
        ring_nf

/-- Excess exponent `2 * t + t * log₂(k / t) + t ^ 2 + (k / t) * log₂(e)` over `k` in Gebauer's
global hyperedge bound. -/
noncomputable def gebauerExcessExponent (k t : ℝ) : ℝ :=
  2 * t + t * Real.logb 2 (k / t) + t ^ 2 + (k / t) * Real.logb 2 (Real.exp 1)
/-- Definitional unfolding of `gebauerExcessExponent`. -/
theorem gebauerExcessExponent_def (k t : ℝ) :
    gebauerExcessExponent k t =
      2 * t + t * Real.logb 2 (k / t) + t ^ 2 + (k / t) * Real.logb 2 (Real.exp 1) := by rfl

/-- Universal `Ω(k ^ (2 / 3))` lower bound: for every `1 ≤ k` and every `0 < t ≤ k`, the excess
exponent is at least `k ^ (2 / 3)`, showing no parameter choice beats `k ^ (2 / 3)`. -/
theorem gebauerExcessExponent_ge_two_thirds {k t : ℝ} (hk : 1 ≤ k) (ht0 : 0 < t) (htk : t ≤ k) :
    k ^ (2 / 3 : ℝ) ≤ gebauerExcessExponent k t := by
  have hk0 : 0 < k := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogbe : 1 ≤ Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp, le_div_iff₀ hlog2_pos]
    linarith
  have hlog_kt : 0 ≤ t * Real.logb 2 (k / t) := by
    refine mul_nonneg ht0.le ?_
    exact Real.logb_nonneg (by norm_num) ((one_le_div ht0).mpr htk)
  have hcore : k ^ (2 / 3 : ℝ) ≤ t ^ 2 + k / t := by
    by_cases hcase : k ^ (1 / 3 : ℝ) ≤ t
    · have hsq : (k ^ (1 / 3 : ℝ)) ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcase 2
      have hrpow : (k ^ (1 / 3 : ℝ)) ^ 2 = k ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
        norm_num
      have hdiv_nn : 0 ≤ k / t := by positivity
      linarith
    · push Not at hcase
      have hk_split : k = k ^ (1 / 3 : ℝ) * k ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hk0]
        norm_num
      have hdiv : k ^ (2 / 3 : ℝ) ≤ k / t := by
        rw [le_div_iff₀ ht0]
        conv_rhs => rw [hk_split]
        rw [mul_comm (k ^ (2 / 3 : ℝ)) t]
        exact mul_le_mul_of_nonneg_right hcase.le (by positivity)
      have hsq_nn : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
  have hmul : k / t ≤ (k / t) * Real.logb 2 (Real.exp 1) :=
    le_mul_of_one_le_right (by positivity) hlogbe
  rw [gebauerExcessExponent]
  linarith

/-- Explicit constant for the `O(k ^ (2 / 3))` upper bound when `c₁ * k ^ (1 / 3) ≤ t ≤
c₂ * k ^ (1 / 3)`. -/
noncomputable def gebauerExcessUpperConst (c₁ c₂ : ℝ) : ℝ :=
  2 * c₂ + c₂ * ((2 + |Real.log c₁|) / Real.log 2) + c₂ ^ 2 + Real.logb 2 (Real.exp 1) / c₁
/-- Definitional unfolding of `gebauerExcessUpperConst`. -/
theorem gebauerExcessUpperConst_def (c₁ c₂ : ℝ) :
    gebauerExcessUpperConst c₁ c₂ =
      2 * c₂ + c₂ * ((2 + |Real.log c₁|) / Real.log 2) + c₂ ^ 2 +
        Real.logb 2 (Real.exp 1) / c₁ := by rfl

/-- `O(k ^ (2 / 3))` upper bound: when `t ∈ [c₁ * k ^ (1 / 3), c₂ * k ^ (1 / 3)]`, the excess
exponent is bounded above by `gebauerExcessUpperConst c₁ c₂ * k ^ (2 / 3)`. -/
theorem gebauerExcessExponent_le_two_thirds {k t c₁ c₂ : ℝ} (hk : 1 ≤ k) (hc₁ : 0 < c₁)
    (hle1 : c₁ * k ^ (1 / 3 : ℝ) ≤ t) (hle2 : t ≤ c₂ * k ^ (1 / 3 : ℝ)) :
    gebauerExcessExponent k t ≤ gebauerExcessUpperConst c₁ c₂ * k ^ (2 / 3 : ℝ) := by
  have hk0 : 0 < k := by linarith
  set x : ℝ := k ^ (1 / 3 : ℝ)
  have hx1 : 1 ≤ x := Real.one_le_rpow hk (by norm_num)
  have hx_pos : 0 < x := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hc₁ hx_pos) hle1
  have hc₂_pos : 0 < c₂ := by
    have h := lt_of_lt_of_le ht_pos hle2
    exact (mul_pos_iff_of_pos_right hx_pos).mp h
  have hx2 : x ^ 2 = k ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    norm_num
  have hx3 : x ^ 3 = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    norm_num
  have hx_le_x2 : x ≤ x ^ 2 := by nlinarith
  have hterm1 : 2 * t ≤ 2 * c₂ * x ^ 2 := by nlinarith
  have hterm3 : t ^ 2 ≤ c₂ ^ 2 * x ^ 2 := by nlinarith
  have hkt_le : k / t ≤ x ^ 2 / c₁ := by
    rw [div_le_div_iff₀ ht_pos hc₁, ← hx3]
    have h := mul_le_mul_of_nonneg_left hle1 (sq_nonneg x)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogbe_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp]; positivity
  have hterm4 : (k / t) * Real.logb 2 (Real.exp 1) ≤
      (Real.logb 2 (Real.exp 1) / c₁) * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hkt_le hlogbe_pos.le
    linarith [show (x ^ 2 / c₁) * Real.logb 2 (Real.exp 1) =
      (Real.logb 2 (Real.exp 1) / c₁) * x ^ 2 by ring]
  have hlog_x : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hlog_kt : Real.logb 2 (k / t) ≤ ((2 + |Real.log c₁|) / Real.log 2) * x := by
    rw [Real.logb, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2_pos]
    have h1 : Real.log (k / t) ≤ Real.log (x ^ 2 / c₁) :=
      Real.log_le_log (by positivity) hkt_le
    have h2 : Real.log (x ^ 2 / c₁) = 2 * Real.log x - Real.log c₁ := by
      rw [Real.log_div (by positivity) hc₁.ne', Real.log_pow]; ring
    have h3 : -Real.log c₁ ≤ |Real.log c₁| * x := by
      calc -Real.log c₁ ≤ |Real.log c₁| * 1 := by simp [neg_le_abs]
        _ ≤ |Real.log c₁| * x := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
    linarith
  have hterm2 : t * Real.logb 2 (k / t) ≤
      c₂ * ((2 + |Real.log c₁|) / Real.log 2) * x ^ 2 := by
    by_cases hlog_nn : 0 ≤ Real.logb 2 (k / t)
    · calc t * Real.logb 2 (k / t)
          ≤ (c₂ * x) * (((2 + |Real.log c₁|) / Real.log 2) * x) :=
            mul_le_mul hle2 hlog_kt hlog_nn (by positivity)
        _ = c₂ * ((2 + |Real.log c₁|) / Real.log 2) * x ^ 2 := by ring
    · push Not at hlog_nn
      have hneg : t * Real.logb 2 (k / t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht_pos.le hlog_nn.le
      exact hneg.trans (by positivity)
  rw [gebauerExcessExponent, gebauerExcessUpperConst, ← hx2]
  linarith

/-- **Complete Gebauer `2 ^ (k + Θ(k ^ (2 / 3)))` hypergraph theorem.** For `2 ≤ t`, `1 ≤ q`,
`k = t * q`, `s = q * 2 ^ t`, and `t ∈ [c₁ * k ^ (1 / 3), c₂ * k ^ (1 / 3)]`, the `(t * q)`-uniform
hypergraph `gebauerHypergraph t q s` is 3-chromatic (not 2-colorable, Proper 3-colorable) and
satisfies `2 ^ (k - 1) ≤ #edges < 2 ^ (k + C * k ^ (2 / 3))`. -/
theorem gebauerHypergraph_two_thirds_regime {t q s : ℕ} [NeZero s] (ht : 2 ≤ t) (hq : 1 ≤ q)
    (hs : s = q * 2 ^ t) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (ht_lo : c₁ * ((t * q : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (t : ℝ))
    (ht_hi : (t : ℝ) ≤ c₂ * ((t * q : ℕ) : ℝ) ^ (1 / 3 : ℝ)) :
    (gebauerHypergraph t q s).toHypergraph.IsUniform (t * q) ∧
      ¬ (gebauerHypergraph t q s).toHypergraph.IsTwoColorable ∧
      (∃ c : MatrixVertex t s → Fin 3,
        (gebauerHypergraph t q s).toHypergraph.IsProperColoring c) ∧
      (2 : ℝ) ^ (((t * q : ℕ) : ℝ) - 1) ≤ (#(gebauerHypergraph t q s).edges : ℝ) ∧
      (#(gebauerHypergraph t q s).edges : ℝ) <
        (2 : ℝ) ^ (((t * q : ℕ) : ℝ) +
          gebauerExcessUpperConst c₁ c₂ * ((t * q : ℕ) : ℝ) ^ (2 / 3 : ℝ)) := by
  have ht1 : 1 ≤ t := by omega
  have hs_ge : q * 2 ^ t ≤ s := by omega
  have hnotB : ¬ (gebauerHypergraph t q s).toHypergraph.HasPropertyB :=
    gebauerHypergraph_not_hasPropertyB ht1 hs_ge
  refine ⟨isUniform_gebauerHypergraph t q s,
    gebauerHypergraph_not_isTwoColorable ht1 hs_ge,
    gebauerHypergraph_isThreeColorable ht hq, ?_, ?_⟩
  · have hk2 : 2 ≤ t * q := by nlinarith
    have herd : 2 ^ (t * q - 1) ≤ #(gebauerHypergraph t q s).edges := by
      by_contra! hlt
      exact hnotB (TauCeti.UniformHypergraph.hasPropertyB_of_card_edges_lt _ hk2 hlt)
    have hsub : (((t * q : ℕ) : ℝ) - 1) = ((t * q - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub, Real.rpow_natCast]
    exact_mod_cast herd
  · have hlt := card_gebauerHypergraph_lt ht1 hq hs
    have hk1 : (1 : ℝ) ≤ ((t * q : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ t * q by nlinarith)
    have ht_pos : (0 : ℝ) < t := by positivity
    have hq_eq : (q : ℝ) = ((t * q : ℕ) : ℝ) / (t : ℝ) := by
      push_cast; field_simp
    have hex : 2 * (t : ℝ) + (t : ℝ) * Real.logb 2 (q : ℝ) + (t : ℝ) ^ 2 +
        (q : ℝ) * Real.logb 2 (Real.exp 1) + (t : ℝ) * (q : ℝ) =
        ((t * q : ℕ) : ℝ) + gebauerExcessExponent ((t * q : ℕ) : ℝ) (t : ℝ) := by
      rw [gebauerExcessExponent, ← hq_eq]; push_cast; ring
    rw [hex] at hlt
    exact hlt.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (add_le_add_right (gebauerExcessExponent_le_two_thirds hk1 hc₁ ht_lo ht_hi) _))

/-- Concrete 4-uniform non-vacuity witness `gebauerHypergraph 2 2 8` (`24` vertices): 4-uniform,
not 2-colorable, lacking Property B, and 3-colorable. -/
theorem gebauerHypergraph_witness_four :
    (gebauerHypergraph 2 2 8).toHypergraph.IsUniform 4 ∧
      ¬ (gebauerHypergraph 2 2 8).toHypergraph.IsTwoColorable ∧
      ¬ (gebauerHypergraph 2 2 8).toHypergraph.HasPropertyB ∧
      ∃ c : MatrixVertex 2 8 → Fin 3,
        (gebauerHypergraph 2 2 8).toHypergraph.IsProperColoring c :=
  ⟨isUniform_gebauerHypergraph 2 2 8,
    gebauerHypergraph_not_isTwoColorable (by decide) (by decide),
    gebauerHypergraph_not_hasPropertyB (by decide) (by decide),
    gebauerHypergraph_isThreeColorable (by decide) (by decide)⟩

end CountingAndOptimization

end Papers.arxiv_2102_11674
