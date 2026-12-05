module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, Renata Del-Vecchio, Lucas
   Portugal, Vilmar Trevisan, "Adjacency energy of hypergraphs", arXiv:2106.07042v1,
   https://arxiv.org/abs/2106.07042, DOI: https://doi.org/10.1016/j.laa.2022.04.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07042.CompleteBipartite

import Papers.arxiv_2106_07042.NeverOdd
import Papers.arxiv_2106_07042.UpperBounds

/-!
# Zagreb, Degree-Comparison, and Largest-Eigenvalue Energy Lower Bounds

Formalization of the second part of Section 7 Part 2A ("Sharp bounds for energy") of Cardoso,
Del-Vecchio, Portugal, and Trevisan, *Adjacency energy of hypergraphs* (`arXiv:2106.07042v1`),
under standard Lean axioms, establishing the Zagreb-index energy lower bound together with its `K_2`
equality counterexample and sharp repairs (for both `n` and `n - 1` denominators), the three-step
comparison chains and regular trichotomy between the average-degree bound `b(H)` and the Zagreb
bound `B(H)` with concrete `3`-uniform benchmarks, and the largest-eigenvalue energy lower bound
with its exact equality characterization.

## Main declarations

- **Zagreb energy lower bound, errata disproof & sharp repairs**:
  `Hypergraph.sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_le_energy`,
  `Hypergraph.not_forall_energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_iff`,
  `Hypergraph.energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_iff`,
  `Hypergraph.sqrt_two_mul_coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_le_energy`,
  `Hypergraph.energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_iff`.
- **Comparison of `avgDegreeLowerBound` and `zagrebLowerBound`**:
  `Hypergraph.avgDegreeLowerBound`, `Hypergraph.avgDegreeLowerBound_def`,
  `Hypergraph.zagrebLowerBound`, `Hypergraph.zagrebLowerBound_def`,
  `Hypergraph.avgDegreeLowerBound_le_zagrebLowerBound_of_div_ge`,
  `Hypergraph.zagrebLowerBound_le_avgDegreeLowerBound_of_div_le`,
  `Hypergraph.IsRegularOfDegree.avgDegreeLowerBound_eq_zagrebLowerBound`,
  `Hypergraph.IsRegularOfDegree.avgDegreeLowerBound_lt_zagrebLowerBound`,
  `Hypergraph.IsRegularOfDegree.zagrebLowerBound_lt_avgDegreeLowerBound`.
- **Largest-eigenvalue energy lower bound & `3`-uniform comparison benchmarks**:
  `Hypergraph.sqrt_two_mul_order_div_order_sub_one_mul_maxEigenvalue_sq_le_energy`,
  `Hypergraph.energy_eq_sqrt_two_mul_order_div_order_sub_one_mul_maxEigenvalue_sq_iff`,
  `Hypergraph.cyclicThreeRegularSix`,
  `Hypergraph.lowerBounds_comparison_three_uniform_benchmarks`.

## Source correspondence

`Energia_hipergrafos.tex`, `\label{bounds}` (lines 834–881):
- `\label{cota-inf2}` (lines 834–846):
  `Hypergraph.sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_le_energy`,
  `Hypergraph.not_forall_energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_iff`,
  `Hypergraph.energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_iff`,
  `Hypergraph.sqrt_two_mul_coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_le_energy`,
  `Hypergraph.energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_iff`.
- `\label{obs-cota2}` (lines 850–866): `Hypergraph.avgDegreeLowerBound`,
  `Hypergraph.zagrebLowerBound`,
  `Hypergraph.avgDegreeLowerBound_le_zagrebLowerBound_of_div_ge`,
  `Hypergraph.zagrebLowerBound_le_avgDegreeLowerBound_of_div_le`,
  `Hypergraph.IsRegularOfDegree.avgDegreeLowerBound_eq_zagrebLowerBound`,
  `Hypergraph.IsRegularOfDegree.avgDegreeLowerBound_lt_zagrebLowerBound`,
  `Hypergraph.IsRegularOfDegree.zagrebLowerBound_lt_avgDegreeLowerBound`,
  `Hypergraph.lowerBounds_comparison_three_uniform_benchmarks`.
- `\label{cota-inf3}` (lines 869–881):
  `Hypergraph.sqrt_two_mul_order_div_order_sub_one_mul_maxEigenvalue_sq_le_energy`,
  `Hypergraph.energy_eq_sqrt_two_mul_order_div_order_sub_one_mul_maxEigenvalue_sq_iff`.

## Formalization Notes

- **`\label{cota-inf2}` equality characterization (lines 837 & 843–845)**: In line 843, the proof
  bounds the off-diagonal row sum of `n - 1` pair degrees `∑_{j ≠ i} d({i, j})^2` from below by
  `(1 / n) (∑_{j ≠ i} d({i, j}))^2` instead of `(1 / (n - 1)) (∑_{j ≠ i} d({i, j}))^2` (implicitly
  including the zero diagonal entry `d(i, i) = 0` in the `n`-term Cauchy–Schwarz inequality).
  Equality in that `n`-term Cauchy–Schwarz step forces all `n` row entries—including `0` on the
  diagonal—to be equal, so `E(H) = ∅` is the unique equality case for denominator `n`; in
  particular, on `K_2` (`completeUniform 2 2`), `E(K_2) = 2 ≠ √2 = √(2 · 1^2 / 2 · 2)`. We
  disprove the literal equality claim on `completeUniform 2 2`, prove the exact `E(H) = ∅`
  characterization for denominator `n`, and prove the sharper `(n - 1)`-denominator bound where the
  paper's stated characterization (`E(H) = ∅` or a single `2`-edge with no isolated vertices) holds
  exactly.
-/

@[expose] public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial _root_.Matrix

namespace Hypergraph

open _root_.Hypergraph

/-! ### 1. Second Energy Lower Bound (Zagreb Index), Errata Disproof & Sharp Repairs -/

private lemma lagrange_sum_sq_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((#s : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
  have hexp : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      (#s : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i _ ↦ by
    have h1 : ∀ j ∈ s, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hmid : ∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
    rw [sq, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hmid]; ring

private lemma sq_sum_eq_card_mul_sum_sq_iff_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = (#s : ℝ) * ∑ i ∈ s, f i ^ 2 ↔ ∀ i ∈ s, ∀ j ∈ s, f i = f j := by
  have hid := lagrange_sum_sq_sub s f
  refine ⟨fun heq i hi j hj ↦ ?_, fun hall ↦ ?_⟩
  · have hzero : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 = 0 := by linarith
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (f a - f b)).mp hzero i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (f i - f b)).mp hrow j hj))
  · have hzero : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by simp [hall i hi j hj]
    linarith

section SecondEnergyLowerBound

variable {V : Type*}

/-- Second energy lower bound in terms of co-rank, order, and Zagreb index:
for any hypergraph `H` with finite `V(H)` and nonempty hyperedges (`H.HasNonemptyEdges`),
`√(2 (s - 1)^2 / n * Z(H)) ≤ energy H`. -/
theorem sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_le_energy {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ)) ≤
      energy H := by
  rw [← Real.sqrt_sq (energy_nonneg H)]
  refine Real.sqrt_le_sqrt ?_
  have h1 := mul_le_mul_of_nonneg_left
    (coRank_sub_one_sq_div_order_mul_zagrebIndex_le_sum_adjEigenvalues_sq hV hne)
    (by norm_num : (0 : ℝ) ≤ 2)
  linarith [two_mul_sum_adjEigenvalues_sq_le_energy_sq H,
    show 2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) =
      2 * (((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ)) by ring]

/-- Disproof of the literal `n`-denominator equality characterization in the Zagreb lower bound,
witnessed on `completeUniform 2 2` (`K_2`, a single `2`-edge with no isolated vertices, where
`E(K_2) = 2 ≠ √2`). -/
theorem not_forall_energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_iff :
    ¬ ∀ (n : ℕ) (H : Hypergraph (Fin n)), (∀ e ∈ E(H), 2 ≤ e.ncard) →
      (energy H = Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) *
        (zagrebIndex H : ℝ)) ↔
        E(H) = ∅ ∨ (H.IsUniform 2 ∧ E(H).ncard = 1 ∧ ∀ v ∈ V(H), ¬ H.IsIsolated v)) := by
  intro hall
  let H := completeUniform 2 2
  have hu : H.IsUniform 2 := isUniform_completeUniform 2 2
  have hE : ∀ e ∈ E(H), 2 ≤ e.ncard := fun e he ↦ (hu.ncard_eq he).ge
  have hE_eq : E(H) = {Set.univ} := Set.ext fun s ↦ by
    simp only [H, mem_completeUniform_edgeSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hc ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ s) (by simp [hc]),
      fun hs ↦ hs ▸ by simp⟩
  have hcard1 : E(H).ncard = 1 := by rw [hE_eq, Set.ncard_singleton]
  have hnoiso : ∀ v ∈ V(H), ¬ H.IsIsolated v := fun v _ hiso ↦
    hiso Set.univ (hE_eq ▸ Set.mem_singleton _) trivial
  have heq := (hall 2 H hE).mpr (Or.inr ⟨hu, hcard1, hnoiso⟩)
  have henergy : energy H = 2 := by
    rw [show energy H = energy (completeUniform 2 2) from rfl,
      completeUniform_self_energy (by omega)]
    norm_num
  have hcoRank : coRank H = 2 := IsUniform.coRank_eq hu ⟨Set.univ, hE_eq ▸ Set.mem_singleton _⟩
  have hzag : zagrebIndex H = 2 := completeUniform_self_zagrebIndex 2
  have hord : H.order = 2 := completeUniform_order 2 2
  rw [henergy, hcoRank, hzag, hord] at heq
  have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Exact repaired equality characterization for the `n`-denominator Zagreb lower bound:
when `V(H)` is finite and every hyperedge has cardinality at least `2`,
`energy H = √(2 (s - 1)^2 / n * Z(H))` holds if and only if `E(H) = ∅`. -/
theorem energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_iff
    {H : Hypergraph V} (hV : V(H).Finite) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    energy H = Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ)) ↔
      E(H) = ∅ := by
  have hneE : H.HasNonemptyEdges := fun e he ↦
    (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mp (by have := hE e he; omega)
  constructor
  · intro heq
    by_contra hnonemp
    obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hnonemp
    have hn2 : 2 ≤ H.order := order_def H ▸
      (hE e₀ he₀).trans (Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he₀) hV)
    have hs2 : 2 ≤ coRank H := le_coRank_of_forall ⟨e₀, he₀⟩ hE
    have hzag_pos : 0 < zagrebIndex H := Nat.pos_of_ne_zero fun hz0 ↦
      hnonemp ((zagrebIndex_eq_zero_iff hV hneE).mp hz0)
    have hrad_nn : 0 ≤ 2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) := by
      positivity
    have hsq : energy H ^ 2 =
        2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) := by
      have h := congrArg (· ^ 2) heq
      rwa [Real.sq_sqrt hrad_nn] at h
    have hlo_sharp := coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_le_sum_adjEigenvalues_sq
      hV hneE
    have hlo_en := two_mul_sum_adjEigenvalues_sq_le_energy_sq H
    have hn_pos : (0 : ℝ) < (H.order : ℝ) := by exact_mod_cast (by omega : 0 < H.order)
    have hn1_pos : (0 : ℝ) < (H.order : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn2
      linarith
    have hs_pos : (0 : ℝ) < ((coRank H : ℝ) - 1) ^ 2 := by
      have : (2 : ℝ) ≤ (coRank H : ℝ) := by exact_mod_cast hs2
      exact sq_pos_of_pos (by linarith)
    have hz_real : (0 : ℝ) < (zagrebIndex H : ℝ) := Nat.cast_pos.mpr hzag_pos
    have hstrict_div : ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) <
        ((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) :=
      div_lt_div_of_pos_left hs_pos hn1_pos (by linarith)
    have hstrict : 2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) <
        2 * (((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * (zagrebIndex H : ℝ)) := by
      rw [show 2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) =
        2 * (((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ)) by ring]
      nlinarith
    have hle : 2 * (((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * (zagrebIndex H : ℝ)) ≤
        energy H ^ 2 := by linarith
    linarith
  · intro hemp
    rw [(energy_eq_zero_iff_edgeSet_eq_empty hV hE).mpr hemp,
      (zagrebIndex_eq_zero_iff hV hneE).mpr hemp, Nat.cast_zero, mul_zero, Real.sqrt_zero]

/-- Sharper `(n - 1)`-denominator Zagreb lower bound on hypergraph energy:
for any hypergraph `H` with finite `V(H)` and nonempty hyperedges (`H.HasNonemptyEdges`),
`√(2 (s - 1)^2 / (n - 1) * Z(H)) ≤ energy H`. -/
theorem sqrt_two_mul_coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_le_energy
    {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * (zagrebIndex H : ℝ)) ≤
      energy H := by
  rw [← Real.sqrt_sq (energy_nonneg H)]
  refine Real.sqrt_le_sqrt ?_
  have h1 := mul_le_mul_of_nonneg_left
    (coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_le_sum_adjEigenvalues_sq hV hne)
    (by norm_num : (0 : ℝ) ≤ 2)
  linarith [two_mul_sum_adjEigenvalues_sq_le_energy_sq H,
    show 2 * ((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * (zagrebIndex H : ℝ) =
      2 * (((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * (zagrebIndex H : ℝ)) by ring]

/-- Exact equality characterization for the sharper `(n - 1)`-denominator Zagreb lower bound:
when `V(H)` is finite and every hyperedge has cardinality at least `2`,
`energy H = √(2 (s - 1)^2 / (n - 1) * Z(H))` holds if and only if `E(H) = ∅` or `H` is `2`-uniform
with `E(H).ncard = 1` and no isolated vertices (`H ≅ K_2`). -/
theorem energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_iff
    {H : Hypergraph V} (hV : V(H).Finite) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    energy H =
        Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * (zagrebIndex H : ℝ)) ↔
      E(H) = ∅ ∨ (H.IsUniform 2 ∧ E(H).ncard = 1 ∧ ∀ v ∈ V(H), ¬ H.IsIsolated v) := by
  classical
  have hneE : H.HasNonemptyEdges := fun e he ↦
    (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mp (by have := hE e he; omega)
  constructor
  · intro heq
    rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · exact Or.inl hemp
    · right
      have hn2 : 2 ≤ H.order := order_def H ▸
        (hE e₀ he₀).trans (Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he₀) hV)
      have hn1_pos : (0 : ℝ) < (H.order : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn2
        linarith
      have hspos : 1 ≤ coRank H := by have := le_coRank_of_forall ⟨e₀, he₀⟩ hE; omega
      have hrad_nn : 0 ≤
          2 * ((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * (zagrebIndex H : ℝ) :=
        mul_nonneg (div_nonneg (by positivity) hn1_pos.le) (Nat.cast_nonneg _)
      have hsq : energy H ^ 2 =
          2 * (((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * (zagrebIndex H : ℝ)) := by
        have h := congrArg (· ^ 2) heq
        rw [Real.sq_sqrt hrad_nn] at h
        rw [h]; ring
      have hlo1 := coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_le_sum_adjEigenvalues_sq
        hV hneE
      have hlo2 := two_mul_sum_adjEigenvalues_sq_le_energy_sq H
      have hbip : IsAtMostOneCompleteBipartite H :=
        (energy_sq_eq_two_mul_sum_adjEigenvalues_sq_iff hV hE).mp (by linarith)
      have hu2 : H.IsUniform 2 := hbip.isUniform_two
      have hs2 : coRank H = 2 := IsUniform.coRank_eq hu2 ⟨e₀, he₀⟩
      have hmom_eq : ∑ i : Fin H.order, adjEigenvalues H i ^ 2 =
          ((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * (zagrebIndex H : ℝ) := by linarith
      rw [sum_adjEigenvalues_sq_eq hV, zagrebIndex_eq_sum hV, Nat.cast_sum,
        Finset.mul_sum] at hmom_eq
      have hrow_eq_all := (Finset.sum_eq_sum_iff_of_le fun u hu ↦ by
        rw [show ((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * ((H.degree u ^ 2 : ℕ) : ℝ) =
          (((coRank H : ℝ) - 1) * (H.degree u : ℝ)) ^ 2 / ((H.order : ℝ) - 1) by push_cast; ring]
        exact row_cs_order_sub_one hV hspos (by omega) hu).mp hmom_eq.symm
      obtain ⟨A, B, hAV, hBV, hdisj, hE_eq⟩ := hbip
      rw [hE_eq] at he₀
      obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := he₀
      have ha₀V : a₀ ∈ V(H) := hAV ha₀
      have hb₀V : b₀ ∈ V(H) := hBV hb₀
      have hconst_row : ∀ u ∈ V(H), ∀ w₁ ∈ V(H), w₁ ≠ u → ∀ w₂ ∈ V(H), w₂ ≠ u →
          setDegree H {u, w₁} = setDegree H {u, w₂} := by
        intro u hu w₁ hw₁ hw₁u w₂ hw₂ hw₂u
        have hu_fin : u ∈ hV.toFinset := hV.mem_toFinset.mpr hu
        have hreq := hrow_eq_all u hu_fin
        rw [hs2, show (((2 : ℕ) : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * ((H.degree u ^ 2 : ℕ) : ℝ) =
          (H.degree u : ℝ) ^ 2 / ((H.order : ℝ) - 1) by push_cast; ring] at hreq
        have hsum_pair : (∑ w ∈ hV.toFinset.filter (· ≠ u), (setDegree H {u, w} : ℝ)) =
            (H.degree u : ℝ) := by
          have hn := IsUniform.sum_setDegree_pair_eq hu2 hV u
          simpa using congrArg ((↑) : ℕ → ℝ) hn
        have hc : (#(hV.toFinset.filter (· ≠ u)) : ℝ) = (H.order : ℝ) - 1 := by
          rw [card_filter_ne_of_mem hV hu_fin, Nat.cast_sub (by omega), Nat.cast_one]
        have hcs_eq : (∑ w ∈ hV.toFinset.filter (· ≠ u), (setDegree H {u, w} : ℝ)) ^ 2 =
            (#(hV.toFinset.filter (· ≠ u)) : ℝ) *
              ∑ w ∈ hV.toFinset.filter (· ≠ u), (setDegree H {u, w} : ℝ) ^ 2 := by
          rw [hsum_pair, hc, ← hreq]
          field_simp [hn1_pos.ne']
        have hall := (sq_sum_eq_card_mul_sum_sq_iff_const (hV.toFinset.filter (· ≠ u))
          (fun w ↦ (setDegree H {u, w} : ℝ))).mp hcs_eq
        exact_mod_cast hall w₁ (Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr hw₁, hw₁u⟩)
          w₂ (Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr hw₂, hw₂u⟩)
      have hab₀_ne : a₀ ≠ b₀ := fun h ↦ Set.disjoint_left.mp hdisj ha₀ (h ▸ hb₀)
      have hdeg_ab₀ : setDegree H {a₀, b₀} = 1 := by
        rw [setDegree_pair_of_bipartite_edges hdisj hE_eq hab₀_ne]
        simp [ha₀, hb₀]
      have hV_sub : V(H) ⊆ {a₀, b₀} := fun x hx ↦ by
        by_cases hxa : x = a₀
        · exact hxa ▸ Set.mem_insert a₀ {b₀}
        · by_cases hxb : x = b₀
          · exact Set.mem_insert_of_mem a₀ (Set.mem_singleton_iff.mpr hxb)
          · by_cases hxB : x ∈ B
            · have hxA : x ∉ A := Set.disjoint_right.mp hdisj hxB
              have h1 := hconst_row b₀ hb₀V a₀ ha₀V hab₀_ne x hx hxb
              rw [setDegree_pair_comm H b₀ a₀, hdeg_ab₀,
                setDegree_pair_of_bipartite_edges hdisj hE_eq (Ne.symm hxb)] at h1
              have hb₀A : b₀ ∉ A := Set.disjoint_right.mp hdisj hb₀
              simp [hb₀A, hxA] at h1
            · have h1 := hconst_row a₀ ha₀V b₀ hb₀V hab₀_ne.symm x hx hxa
              rw [hdeg_ab₀, setDegree_pair_of_bipartite_edges hdisj hE_eq (Ne.symm hxa)] at h1
              have ha₀B : a₀ ∉ B := Set.disjoint_left.mp hdisj ha₀
              simp [hxB, ha₀B] at h1
      have hA_eq : A = {a₀} := Set.Subset.antisymm (fun x hxA ↦ by
        rcases hV_sub (hAV hxA) with rfl | hxb
        · exact Set.mem_singleton _
        · rw [Set.mem_singleton_iff] at hxb
          exact False.elim (Set.disjoint_left.mp hdisj hxA (hxb ▸ hb₀)))
        (Set.singleton_subset_iff.mpr ha₀)
      have hB_eq : B = {b₀} := Set.Subset.antisymm (fun x hxB ↦ by
        rcases hV_sub (hBV hxB) with rfl | hxb
        · exact False.elim (Set.disjoint_left.mp hdisj ha₀ hxB)
        · exact hxb)
        (Set.singleton_subset_iff.mpr hb₀)
      have hE_single : E(H) = {{a₀, b₀}} := by
        rw [hE_eq, hA_eq, hB_eq]
        ext e; simp
      refine ⟨hu2, by rw [hE_single, Set.ncard_singleton], fun v hv hiso_v ↦ ?_⟩
      exact hiso_v {a₀, b₀} (hE_single ▸ Set.mem_singleton _) (hV_sub hv)
  · rintro (hemp | ⟨hu2, hcard1, hnoiso⟩)
    · rw [(energy_eq_zero_iff_edgeSet_eq_empty hV hE).mpr hemp,
        (zagrebIndex_eq_zero_iff hV hneE).mpr hemp, Nat.cast_zero, mul_zero, Real.sqrt_zero]
    · obtain ⟨e₀, he₀_eq⟩ := Set.ncard_eq_one.mp hcard1
      have he₀_mem : e₀ ∈ E(H) := he₀_eq ▸ Set.mem_singleton e₀
      have hV_eq : V(H) = e₀ := Set.Subset.antisymm (fun v hv ↦ by
        by_contra hve
        exact hnoiso v hv fun e he hve' ↦ hve ((Set.mem_singleton_iff.mp (he₀_eq ▸ he)) ▸ hve'))
        (H.subset_vertexSet_of_mem_edgeSet he₀_mem)
      have hord2 : H.order = 2 := by rw [order_def, hV_eq, hu2.ncard_eq he₀_mem]
      have hiso_edges : HasIsolatedEdges H := fun e₁ he₁ e₂ he₂ hne ↦ by
        rw [he₀_eq, Set.mem_singleton_iff] at he₁ he₂
        exact False.elim (hne (he₁.trans he₂.symm))
      have henergy : energy H = 2 := by
        rw [hiso_edges.energy_eq_order hV hu2 hnoiso, hord2]; norm_num
      have hzag : zagrebIndex H = 2 := by
        rw [IsRegularOfDegree.zagrebIndex_eq hV (hiso_edges.isRegularOfDegree_one hnoiso), hord2]
        norm_num
      have hs2 : coRank H = 2 := IsUniform.coRank_eq hu2 ⟨e₀, he₀_mem⟩
      rw [henergy, hs2, hord2, hzag]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end SecondEnergyLowerBound

/-! ### 2. Comparison of `avgDegreeLowerBound` and `zagrebLowerBound` (`b(H)` vs `B(H)`) -/

section ComparisonOfDegreeLowerBounds

variable {V : Type*}

/-- The first parameter-based energy lower bound
`b(H) = √(2 n (s - 1) d(H))`. -/
noncomputable def avgDegreeLowerBound (H : Hypergraph V) : ℝ :=
  Real.sqrt (2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H)

/-- Definitional unfolding of `Hypergraph.avgDegreeLowerBound`. -/
lemma avgDegreeLowerBound_def (H : Hypergraph V) :
    avgDegreeLowerBound H =
      Real.sqrt (2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H) := rfl

/-- The second parameter-based energy lower bound
`B(H) = √(2 (s - 1)^2 / n * Z(H))`. -/
noncomputable def zagrebLowerBound (H : Hypergraph V) : ℝ :=
  Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ))

/-- Definitional unfolding of `Hypergraph.zagrebLowerBound`. -/
lemma zagrebLowerBound_def (H : Hypergraph V) :
    zagrebLowerBound H =
      Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ)) := rfl

private lemma avgDegree_le_maxDegree_real {H : Hypergraph V} (hV : V(H).Finite) :
    avgDegree H ≤ (H.maxDegree : ℝ) := by
  rcases V(H).eq_empty_or_nonempty with hVemp | hVne
  · rw [avgDegree_def, hVemp]; simp
  · have hn_pos : (0 : ℝ) < (H.order : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos hV).mpr hVne)
    rw [avgDegree_eq_sum_div hV, div_le_iff₀ hn_pos]
    have hnat : ∑ v ∈ hV.toFinset, H.degree v ≤ H.maxDegree * H.order := by
      rw [order_def, Set.ncard_eq_toFinset_card V(H) hV, mul_comm, ← smul_eq_mul,
        ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv ↦ H.degree_le_maxDegree hV (hV.mem_toFinset.mp hv)
    exact_mod_cast hnat

private lemma minDegree_le_avgDegree_real {H : Hypergraph V} (hV : V(H).Finite) :
    (H.minDegree : ℝ) ≤ avgDegree H := by
  rcases V(H).eq_empty_or_nonempty with hVemp | hVne
  · simp [minDegree_def, hVemp, avgDegree_def]
  · have hn_pos : (0 : ℝ) < (H.order : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos hV).mpr hVne)
    rw [avgDegree_eq_sum_div hV, le_div_iff₀ hn_pos]
    have hnat : H.minDegree * H.order ≤ ∑ v ∈ hV.toFinset, H.degree v := by
      rw [order_def, Set.ncard_eq_toFinset_card V(H) hV, mul_comm, ← smul_eq_mul,
        ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv ↦ H.minDegree_le_degree (hV.mem_toFinset.mp hv)
    exact_mod_cast hnat

private lemma order_mul_minDegree_sq_le_zagrebIndex {H : Hypergraph V} (hV : V(H).Finite) :
    H.order * H.minDegree ^ 2 ≤ zagrebIndex H := by
  rw [zagrebIndex_eq_sum hV, order_def, Set.ncard_eq_toFinset_card V(H) hV,
    ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun v hv ↦
    Nat.pow_le_pow_left (H.minDegree_le_degree (hV.mem_toFinset.mp hv)) 2

private lemma zagrebIndex_le_order_mul_maxDegree_sq {H : Hypergraph V} (hV : V(H).Finite) :
    zagrebIndex H ≤ H.order * H.maxDegree ^ 2 := by
  rw [zagrebIndex_eq_sum hV, order_def, Set.ncard_eq_toFinset_card V(H) hV,
    ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun v hv ↦
    Nat.pow_le_pow_left (H.degree_le_maxDegree hV (hV.mem_toFinset.mp hv)) 2

/-- Three-step comparison chain `b(H) ≤ √(2 n (s - 1) Δ) ≤ √(2 (s - 1)^2 δ^2) ≤ B(H)` when
`n / (s - 1) ≤ δ^2 / Δ` (`2 ≤ s`, `0 < Δ`). -/
theorem avgDegreeLowerBound_le_zagrebLowerBound_of_div_ge {H : Hypergraph V}
    (hV : V(H).Finite) (hs : 2 ≤ coRank H) (hΔ : 0 < H.maxDegree)
    (hdiv : (H.order : ℝ) / ((coRank H : ℝ) - 1) ≤ (H.minDegree : ℝ) ^ 2 / (H.maxDegree : ℝ)) :
    avgDegreeLowerBound H ≤
        Real.sqrt (2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * (H.maxDegree : ℝ)) ∧
      Real.sqrt (2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * (H.maxDegree : ℝ)) ≤
        Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 * (H.minDegree : ℝ) ^ 2) ∧
      Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 * (H.minDegree : ℝ) ^ 2) ≤
        zagrebLowerBound H := by
  have hs_pos : (0 : ℝ) < (coRank H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (coRank H : ℝ) := by exact_mod_cast hs
    linarith
  have hΔ_pos : (0 : ℝ) < (H.maxDegree : ℝ) := Nat.cast_pos.mpr hΔ
  have hVne : V(H).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [maxDegree_def, hemp] at hΔ
  have hn_pos : (0 : ℝ) < (H.order : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hV).mpr hVne)
  refine ⟨?_, ?_, ?_⟩
  · rw [avgDegreeLowerBound_def]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (avgDegree_le_maxDegree_real hV)
      (mul_nonneg (by positivity) hs_pos.le))
  · refine Real.sqrt_le_sqrt ?_
    have hcross : (H.order : ℝ) * (H.maxDegree : ℝ) ≤
        ((coRank H : ℝ) - 1) * (H.minDegree : ℝ) ^ 2 := by
      have h := (div_le_div_iff₀ hs_pos hΔ_pos).mp hdiv
      linarith
    nlinarith [hs_pos]
  · rw [zagrebLowerBound_def]
    refine Real.sqrt_le_sqrt ?_
    have hz : (H.order : ℝ) * (H.minDegree : ℝ) ^ 2 ≤ (zagrebIndex H : ℝ) := by
      exact_mod_cast order_mul_minDegree_sq_le_zagrebIndex hV
    have hdiv_z : (H.minDegree : ℝ) ^ 2 ≤ (zagrebIndex H : ℝ) / (H.order : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by linarith)
    have hmul :=
      mul_le_mul_of_nonneg_left hdiv_z (by positivity : 0 ≤ 2 * ((coRank H : ℝ) - 1) ^ 2)
    linarith [show 2 * ((coRank H : ℝ) - 1) ^ 2 * ((zagrebIndex H : ℝ) / (H.order : ℝ)) =
      2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) by ring]

/-- Three-step comparison chain `B(H) ≤ √(2 (s - 1)^2 Δ^2) ≤ √(2 n (s - 1) δ) ≤ b(H)` when
`Δ^2 / δ ≤ n / (s - 1)` (`2 ≤ s`, `0 < δ`). -/
theorem zagrebLowerBound_le_avgDegreeLowerBound_of_div_le {H : Hypergraph V}
    (hV : V(H).Finite) (hs : 2 ≤ coRank H) (hδ : 0 < H.minDegree)
    (hdiv : (H.maxDegree : ℝ) ^ 2 / (H.minDegree : ℝ) ≤ (H.order : ℝ) / ((coRank H : ℝ) - 1)) :
    zagrebLowerBound H ≤
        Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 * (H.maxDegree : ℝ) ^ 2) ∧
      Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 * (H.maxDegree : ℝ) ^ 2) ≤
        Real.sqrt (2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * (H.minDegree : ℝ)) ∧
      Real.sqrt (2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * (H.minDegree : ℝ)) ≤
        avgDegreeLowerBound H := by
  have hs_pos : (0 : ℝ) < (coRank H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (coRank H : ℝ) := by exact_mod_cast hs
    linarith
  have hδ_pos : (0 : ℝ) < (H.minDegree : ℝ) := Nat.cast_pos.mpr hδ
  have hVne : V(H).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [minDegree_def, hemp] at hδ
  have hn_pos : (0 : ℝ) < (H.order : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hV).mpr hVne)
  refine ⟨?_, ?_, ?_⟩
  · rw [zagrebLowerBound_def]
    refine Real.sqrt_le_sqrt ?_
    have hz : (zagrebIndex H : ℝ) ≤ (H.order : ℝ) * (H.maxDegree : ℝ) ^ 2 := by
      exact_mod_cast zagrebIndex_le_order_mul_maxDegree_sq hV
    have hdiv_z : (zagrebIndex H : ℝ) / (H.order : ℝ) ≤ (H.maxDegree : ℝ) ^ 2 :=
      (div_le_iff₀ hn_pos).mpr (by linarith)
    have hmul :=
      mul_le_mul_of_nonneg_left hdiv_z (by positivity : 0 ≤ 2 * ((coRank H : ℝ) - 1) ^ 2)
    linarith [show 2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) =
      2 * ((coRank H : ℝ) - 1) ^ 2 * ((zagrebIndex H : ℝ) / (H.order : ℝ)) by ring]
  · refine Real.sqrt_le_sqrt ?_
    have hcross : ((coRank H : ℝ) - 1) * (H.maxDegree : ℝ) ^ 2 ≤
        (H.order : ℝ) * (H.minDegree : ℝ) := by
      have h := (div_le_div_iff₀ hδ_pos hs_pos).mp hdiv
      linarith
    nlinarith [hs_pos]
  · rw [avgDegreeLowerBound_def]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (minDegree_le_avgDegree_real hV)
      (mul_nonneg (by positivity) hs_pos.le))

private lemma regular_bounds_radicands {H : Hypergraph V} {d : ℕ} (hV : V(H).Finite)
    (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) (hreg : H.IsRegularOfDegree d) :
    0 < (H.order : ℝ) ∧ 0 < (coRank H : ℝ) - 1 ∧ 0 < (d : ℝ) ∧
      2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H =
        2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * (d : ℝ) ∧
      2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) =
        2 * ((coRank H : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 := by
  obtain ⟨e₀, he₀⟩ := hne
  have he2 := hE e₀ he₀
  obtain ⟨v₀, hv₀⟩ := (Set.ncard_pos (H.finite_of_mem_edgeSet hV he₀)).mp (by omega)
  have hv₀V : v₀ ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he₀ hv₀
  have hn_pos : (0 : ℝ) < (H.order : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hV).mpr ⟨v₀, hv₀V⟩)
  have hs2 : 2 ≤ coRank H := le_coRank_of_forall ⟨e₀, he₀⟩ hE
  have hs_pos : (0 : ℝ) < (coRank H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (coRank H : ℝ) := by exact_mod_cast hs2
    linarith
  have hd_pos : 0 < d := by
    rw [← hreg v₀ hv₀V]; exact H.degree_pos_of_mem_edge hV he₀ hv₀
  refine ⟨hn_pos, hs_pos, Nat.cast_pos.mpr hd_pos, ?_, ?_⟩
  · rw [IsRegularOfDegree.avgDegree_eq hV ⟨v₀, hv₀V⟩ hreg]
  · rw [IsRegularOfDegree.zagrebIndex_eq hV hreg, Nat.cast_mul, Nat.cast_pow]
    field_simp [hn_pos.ne']

/-- On a finite nonempty `d`-regular hypergraph with hyperedges of cardinality at least `2`,
`d = n / (s - 1)` implies `avgDegreeLowerBound H = zagrebLowerBound H`. -/
theorem IsRegularOfDegree.avgDegreeLowerBound_eq_zagrebLowerBound {H : Hypergraph V} {d : ℕ}
    (hV : V(H).Finite) (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (hreg : H.IsRegularOfDegree d) (hd : (d : ℝ) = (H.order : ℝ) / ((coRank H : ℝ) - 1)) :
    avgDegreeLowerBound H = zagrebLowerBound H := by
  obtain ⟨-, hs_pos, -, hrad1, hrad2⟩ := regular_bounds_radicands hV hne hE hreg
  have hn_eq : (H.order : ℝ) = (d : ℝ) * ((coRank H : ℝ) - 1) :=
    ((eq_div_iff hs_pos.ne').mp hd).symm
  rw [avgDegreeLowerBound_def, zagrebLowerBound_def, hrad1, hrad2, hn_eq]
  exact congrArg Real.sqrt (by ring)

/-- On a finite nonempty `d`-regular hypergraph with hyperedges of cardinality at least `2`,
`n / (s - 1) < d` implies `avgDegreeLowerBound H < zagrebLowerBound H`. -/
theorem IsRegularOfDegree.avgDegreeLowerBound_lt_zagrebLowerBound {H : Hypergraph V} {d : ℕ}
    (hV : V(H).Finite) (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (hreg : H.IsRegularOfDegree d) (hd : (H.order : ℝ) / ((coRank H : ℝ) - 1) < (d : ℝ)) :
    avgDegreeLowerBound H < zagrebLowerBound H := by
  obtain ⟨hn_pos, hs_pos, hd_pos, hrad1, hrad2⟩ := regular_bounds_radicands hV hne hE hreg
  have hn_lt : (H.order : ℝ) < (d : ℝ) * ((coRank H : ℝ) - 1) := (div_lt_iff₀ hs_pos).mp hd
  rw [avgDegreeLowerBound_def, zagrebLowerBound_def, hrad1, hrad2]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- On a finite nonempty `d`-regular hypergraph with hyperedges of cardinality at least `2`,
`d < n / (s - 1)` implies `zagrebLowerBound H < avgDegreeLowerBound H`. -/
theorem IsRegularOfDegree.zagrebLowerBound_lt_avgDegreeLowerBound {H : Hypergraph V} {d : ℕ}
    (hV : V(H).Finite) (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (hreg : H.IsRegularOfDegree d) (hd : (d : ℝ) < (H.order : ℝ) / ((coRank H : ℝ) - 1)) :
    zagrebLowerBound H < avgDegreeLowerBound H := by
  obtain ⟨-, hs_pos, hd_pos, hrad1, hrad2⟩ := regular_bounds_radicands hV hne hE hreg
  have hn_gt : (d : ℝ) * ((coRank H : ℝ) - 1) < (H.order : ℝ) := (lt_div_iff₀ hs_pos).mp hd
  rw [zagrebLowerBound_def, avgDegreeLowerBound_def, hrad2, hrad1]
  have hlt : 2 * ((coRank H : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 <
      2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * (d : ℝ) := by
    have hmul : 2 * ((coRank H : ℝ) - 1) * (d : ℝ) * ((d : ℝ) * ((coRank H : ℝ) - 1)) <
        2 * ((coRank H : ℝ) - 1) * (d : ℝ) * (H.order : ℝ) :=
      mul_lt_mul_of_pos_left hn_gt (by positivity)
    linarith
  exact Real.sqrt_lt_sqrt (by positivity) hlt

end ComparisonOfDegreeLowerBounds

/-! ### 3. Third Energy Lower Bound (Largest Eigenvalue) & Equality Characterization -/

section ThirdEnergyLowerBound

variable {V : Type*}

/-- Third energy lower bound in terms of order and largest adjacency eigenvalue:
for any hypergraph `H`, `√(2 n / (n - 1) * λ_1(H)^2) ≤ energy H`. -/
theorem sqrt_two_mul_order_div_order_sub_one_mul_maxEigenvalue_sq_le_energy (H : Hypergraph V) :
    Real.sqrt (2 * (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2) ≤ energy H := by
  rw [← Real.sqrt_sq (energy_nonneg H)]
  refine Real.sqrt_le_sqrt ?_
  have h1 := mul_le_mul_of_nonneg_left
    (order_div_order_sub_one_mul_maxEigenvalue_sq_le_sum_adjEigenvalues_sq H)
    (by norm_num : (0 : ℝ) ≤ 2)
  linarith [two_mul_sum_adjEigenvalues_sq_le_energy_sq H,
    show 2 * (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 =
      2 * ((H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2) by ring]

/-- Exact equality characterization for the largest-eigenvalue energy lower bound:
when `V(H)` is finite and every hyperedge has cardinality at least `2`,
`energy H = √(2 n / (n - 1) * λ_1(H)^2)` holds if and only if `E(H) = ∅` or `H` is `2`-uniform
with `H.order = 2` and `E(H).ncard = 1` (`H ≅ K_2`). -/
theorem energy_eq_sqrt_two_mul_order_div_order_sub_one_mul_maxEigenvalue_sq_iff
    {H : Hypergraph V} (hV : V(H).Finite) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    energy H = Real.sqrt (2 * (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2) ↔
      E(H) = ∅ ∨ (H.IsUniform 2 ∧ H.order = 2 ∧ E(H).ncard = 1) := by
  constructor
  · intro heq
    rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · exact Or.inl hemp
    · right
      have hn2 : 2 ≤ H.order := order_def H ▸
        (hE e₀ he₀).trans (Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he₀) hV)
      have hpos : 0 < H.order := by omega
      have hn1_pos : (0 : ℝ) < (H.order : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn2
        linarith
      have hrad_nn : 0 ≤ 2 * (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 :=
        mul_nonneg (div_nonneg (by positivity) hn1_pos.le) (sq_nonneg _)
      have hsq : energy H ^ 2 =
          2 * ((H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2) := by
        have h := congrArg (· ^ 2) heq
        rw [Real.sq_sqrt hrad_nn] at h
        rw [h]; ring
      have hlo1 := order_div_order_sub_one_mul_maxEigenvalue_sq_le_sum_adjEigenvalues_sq H
      have hlo2 := two_mul_sum_adjEigenvalues_sq_le_energy_sq H
      have hbip : IsAtMostOneCompleteBipartite H :=
        (energy_sq_eq_two_mul_sum_adjEigenvalues_sq_iff hV hE).mp (by linarith)
      have hu2 : H.IsUniform 2 := hbip.isUniform_two
      have hmom_eq : ∑ i : Fin H.order, adjEigenvalues H i ^ 2 =
          (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 := by linarith
      have hmax_pos : 0 < maxEigenvalue H := by
        have he_pos : 0 < energy H := lt_of_le_of_ne (energy_nonneg H) fun h0 ↦
          Set.nonempty_iff_ne_empty.mp ⟨e₀, he₀⟩
            ((energy_eq_zero_iff_edgeSet_eq_empty hV hE).mp h0.symm)
        by_contra hle; push Not at hle
        have hm0 : maxEigenvalue H = 0 := le_antisymm hle (maxEigenvalue_nonneg H)
        rw [hm0] at hsq
        nlinarith [he_pos]
      let i₀ : Fin H.order := ⟨0, hpos⟩
      let s : Finset (Fin H.order) := Finset.univ.erase i₀
      have hc : (#s : ℝ) = (H.order : ℝ) - 1 := by
        have hcard : #s = H.order - 1 := by simp [s]
        rw [hcard, Nat.cast_sub hpos, Nat.cast_one]
      have hsum_s : ∑ i ∈ s, adjEigenvalues H i = -maxEigenvalue H := by
        have hadd := Finset.add_sum_erase Finset.univ (adjEigenvalues H) (Finset.mem_univ i₀)
        rw [sum_adjEigenvalues_eq_zero H, ← maxEigenvalue_eq_adjEigenvalues_zero hpos] at hadd
        linarith
      have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ adjEigenvalues H i ^ 2)
        (Finset.mem_univ i₀)
      rw [← maxEigenvalue_eq_adjEigenvalues_zero hpos, hmom_eq] at hsplit
      have htail_sq : ∑ i ∈ s, adjEigenvalues H i ^ 2 =
          maxEigenvalue H ^ 2 / ((H.order : ℝ) - 1) := by
        have hcomb : (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 =
            maxEigenvalue H ^ 2 + maxEigenvalue H ^ 2 / ((H.order : ℝ) - 1) := by
          field_simp [hn1_pos.ne']; ring
        linarith
      have hcs_eq : (∑ i ∈ s, adjEigenvalues H i) ^ 2 =
          (#s : ℝ) * ∑ i ∈ s, adjEigenvalues H i ^ 2 := by
        rw [hsum_s, neg_sq, hc, htail_sq]
        field_simp [hn1_pos.ne']
      have hall_s := (sq_sum_eq_card_mul_sum_sq_iff_const s (adjEigenvalues H)).mp hcs_eq
      have hord_eq2 : H.order = 2 := by
        by_contra hne2
        have hn3 : 3 ≤ H.order := by omega
        let i₁ : Fin H.order := ⟨1, by omega⟩
        let i₂ : Fin H.order := ⟨H.order - 1, by omega⟩
        have h10 : i₁ ≠ i₀ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [i₁, i₀] at hv; omega
        have h20 : i₂ ≠ i₀ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [i₂, i₀] at hv; omega
        have hi₁_s : i₁ ∈ s := Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩
        have hi₂_s : i₂ ∈ s := Finset.mem_erase.mpr ⟨h20, Finset.mem_univ _⟩
        have heq12 := hall_s i₁ hi₁_s i₂ hi₂_s
        have hconst_s : ∀ j ∈ s, adjEigenvalues H j = adjEigenvalues H i₁ := fun j hj ↦
          hall_s j hj i₁ hi₁_s
        have hsum_val : ∑ j ∈ s, adjEigenvalues H j =
            ((H.order : ℝ) - 1) * adjEigenvalues H i₁ := by
          rw [Finset.sum_congr rfl hconst_s, Finset.sum_const, nsmul_eq_mul, hc]
        have hi₁_neg : adjEigenvalues H i₁ < 0 := by nlinarith [hsum_s, hsum_val, hmax_pos, hn1_pos]
        have hi₂_neg : adjEigenvalues H i₂ < 0 := heq12 ▸ hi₁_neg
        have hne12 : i₁ ≠ i₂ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
        have hid := energy_sq_sub_two_mul_sum_sq H
        have hzero : ∑ i : Fin H.order, ∑ j ∈ Finset.univ.erase i,
            (|adjEigenvalues H i * adjEigenvalues H j| +
              adjEigenvalues H i * adjEigenvalues H j) = 0 := by linarith
        have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦
            by linarith [neg_abs_le (adjEigenvalues H a * adjEigenvalues H b)]).mp
          hzero i₁ (Finset.mem_univ i₁)
        have hpair := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          by linarith [neg_abs_le (adjEigenvalues H i₁ * adjEigenvalues H b)]).mp
          hrow i₂ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i₂⟩)
        have hprod_pos : 0 < adjEigenvalues H i₁ * adjEigenvalues H i₂ :=
          mul_pos_of_neg_of_neg hi₁_neg hi₂_neg
        rw [abs_of_pos hprod_pos] at hpair
        linarith
      have hcard1 : E(H).ncard = 1 := by
        have hE_single : E(H) = {V(H)} := Set.ext fun e ↦
          ⟨fun he ↦ Set.mem_singleton_iff.mpr (Set.eq_of_subset_of_ncard_le
            (H.subset_vertexSet_of_mem_edgeSet he)
            (by rw [← order_def, hord_eq2, hu2.ncard_eq he]) hV),
           fun he ↦ by
            rw [Set.mem_singleton_iff] at he
            have he₀_eq : e₀ = V(H) := Set.eq_of_subset_of_ncard_le
              (H.subset_vertexSet_of_mem_edgeSet he₀)
              (by rw [← order_def, hord_eq2, hu2.ncard_eq he₀]) hV
            exact he ▸ he₀_eq ▸ he₀⟩
        rw [hE_single, Set.ncard_singleton]
      exact ⟨hu2, hord_eq2, hcard1⟩
  · rintro (hemp | ⟨hu2, hord2, hcard1⟩)
    · have he0 : energy H = 0 := (energy_eq_zero_iff_edgeSet_eq_empty hV hE).mpr hemp
      have hmax0 : maxEigenvalue H = 0 := by
        by_cases hpos : 0 < H.order
        · rw [maxEigenvalue_eq_adjEigenvalues_zero hpos]
          exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            abs_nonneg (adjEigenvalues H j)).mp he0 ⟨0, hpos⟩ (Finset.mem_univ _))
        · rw [maxEigenvalue_def, dite_eq_right hpos]
      simp [he0, hmax0]
    · obtain ⟨e₀, he₀_eq⟩ := Set.ncard_eq_one.mp hcard1
      have he₀_mem : e₀ ∈ E(H) := he₀_eq ▸ Set.mem_singleton e₀
      have hEV : E(H) = {V(H)} := by
        have he₀_V : e₀ = V(H) := Set.eq_of_subset_of_ncard_le
          (H.subset_vertexSet_of_mem_edgeSet he₀_mem)
          (by rw [← order_def, hord2, hu2.ncard_eq he₀_mem]) hV
        rwa [he₀_V] at he₀_eq
      have hnoiso : ∀ v ∈ V(H), ¬ H.IsIsolated v := fun v hv hiso_v ↦
        hiso_v V(H) (hEV ▸ Set.mem_singleton _) hv
      have hiso_edges : HasIsolatedEdges H := fun e₁ he₁ e₂ he₂ hne ↦ by
        rw [hEV, Set.mem_singleton_iff] at he₁ he₂
        exact False.elim (hne (he₁.trans he₂.symm))
      have henergy : energy H = 2 := by
        rw [hiso_edges.energy_eq_order hV hu2 hnoiso, hord2]; norm_num
      have hreg1 : H.IsRegularOfDegree 1 := hiso_edges.isRegularOfDegree_one hnoiso
      obtain ⟨v₀, hv₀⟩ := (hu2.hasNonemptyEdges (by omega)) V(H) (hEV ▸ Set.mem_singleton _)
      have hmax1 : maxEigenvalue H = 1 := by
        have h := IsUniform.maxEigenvalue_eq_of_isRegularOfDegree hV ⟨v₀, hv₀⟩ (by omega) hu2 hreg1
        norm_num at h; exact h
      rw [henergy, hord2, hmax1]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end ThirdEnergyLowerBound

/-! ### 4. Concrete `3`-Uniform Comparison Benchmarks -/

section ComparisonBenchmarks

/-- Cyclic `3`-uniform, `3`-regular hypergraph on `Fin 6` with `6` consecutive `3`-subsets
`{i, i + 1, i + 2}`, realizing the critical equality regime `d = 3 = 6 / (3 - 1) = n / (s - 1)`
where `avgDegreeLowerBound = zagrebLowerBound = 6`. -/
def cyclicThreeRegularSix : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 5}, {4, 5, 0}, {5, 0, 1}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma cyclicThreeRegularSix_def :
    cyclicThreeRegularSix =
      ⟨Set.univ, {{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 5}, {4, 5, 0}, {5, 0, 1}},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
theorem cyclicThreeRegularSix_vertexSet : V(cyclicThreeRegularSix) = Set.univ := rfl

private lemma isUniform_cyclicThreeRegularSix : cyclicThreeRegularSix.IsUniform 3 := by
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨Set.toFinite _, by
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]⟩

private lemma isRegular_cyclicThreeRegularSix : cyclicThreeRegularSix.IsRegularOfDegree 3 := by
  intro v _
  rw [← card_incEdgeFinset]
  have hfin : cyclicThreeRegularSix.incEdgeFinset v =
      (({{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 5}, {4, 5, 0}, {5, 0, 1}} :
        Finset (Finset (Fin 6)))).filter (v ∈ ·) := by
    ext s
    simp only [mem_incEdgeFinset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨he, hvs⟩ ↦ ⟨?_, hvs⟩, fun ⟨hs, hvs⟩ ↦ ⟨?_, hvs⟩⟩
    · rcases he with h | h | h | h | h | h
      · exact Or.inl (Finset.coe_injective (by simpa using h))
      · exact Or.inr (Or.inl (Finset.coe_injective (by simpa using h)))
      · exact Or.inr (Or.inr (Or.inl (Finset.coe_injective (by simpa using h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.coe_injective (by simpa using h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.coe_injective (by simpa using h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.coe_injective (by simpa using h))))))
    · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cyclicThreeRegularSix_def]
  rw [hfin]
  fin_cases v <;> decide

/-- Concrete `3`-uniform benchmarks witnessing all three comparison regimes between
`b(H) = avgDegreeLowerBound H` and `B(H) = zagrebLowerBound H`:
1. `completeUniform 4 3` (`K_4^[3]`, `3`-regular on `4` vertices, `3 > 4 / 2`) satisfies
   `b(K_4^[3]) < B(K_4^[3])` and `avgDegreeLowerBound_le_zagrebLowerBound_of_div_ge`;
2. `completeUniform 3 3` (`K_3^[3]`, `1`-regular on `3` vertices, `1 < 3 / 2`) satisfies
   `B(K_3^[3]) < b(K_3^[3])` and `zagrebLowerBound_le_avgDegreeLowerBound_of_div_le`;
3. `cyclicThreeRegularSix` (`3`-regular on `6` vertices, `3 = 6 / 2`) satisfies
   `b(H) = B(H)`. -/
theorem lowerBounds_comparison_three_uniform_benchmarks :
    avgDegreeLowerBound (completeUniform 4 3) < zagrebLowerBound (completeUniform 4 3) ∧
      zagrebLowerBound (completeUniform 3 3) < avgDegreeLowerBound (completeUniform 3 3) ∧
      avgDegreeLowerBound cyclicThreeRegularSix = zagrebLowerBound cyclicThreeRegularSix := by
  obtain ⟨hu4, hreg4, hord4, -, -, -, -, -, -, -⟩ :=
    completeUniform_four_three_upper_bounds_benchmark
  obtain ⟨hu3, hreg3, hord3, -, -, -, -, -, -, -⟩ :=
    completeUniform_three_three_upper_bounds_benchmark
  have hne4 : E(completeUniform 4 3).Nonempty :=
    ⟨{0, 1, 2}, by
      rw [mem_completeUniform_edgeSet_iff, Set.ncard_insert_of_notMem (by decide),
        Set.ncard_pair (by decide)]⟩
  have hE4 : ∀ e ∈ E(completeUniform 4 3), 2 ≤ e.ncard := fun e he ↦ by
    have := hu4.ncard_eq he; omega
  have hco4 : coRank (completeUniform 4 3) = 3 := IsUniform.coRank_eq hu4 hne4
  have h1 : avgDegreeLowerBound (completeUniform 4 3) < zagrebLowerBound (completeUniform 4 3) :=
    IsRegularOfDegree.avgDegreeLowerBound_lt_zagrebLowerBound (Set.toFinite _) hne4 hE4 hreg4
      (by rw [hord4, hco4]; norm_num)
  have hne3 : E(completeUniform 3 3).Nonempty := ⟨Set.univ, by simp⟩
  have hE3 : ∀ e ∈ E(completeUniform 3 3), 2 ≤ e.ncard := fun e he ↦ by
    have := hu3.ncard_eq he; omega
  have hco3 : coRank (completeUniform 3 3) = 3 := IsUniform.coRank_eq hu3 hne3
  have h2 : zagrebLowerBound (completeUniform 3 3) < avgDegreeLowerBound (completeUniform 3 3) :=
    IsRegularOfDegree.zagrebLowerBound_lt_avgDegreeLowerBound (Set.toFinite _) hne3 hE3 hreg3
      (by rw [hord3, hco3]; norm_num)
  have hne6 : E(cyclicThreeRegularSix).Nonempty := ⟨{0, 1, 2}, Or.inl rfl⟩
  have hE6 : ∀ e ∈ E(cyclicThreeRegularSix), 2 ≤ e.ncard := fun e he ↦ by
    have := isUniform_cyclicThreeRegularSix.ncard_eq he; omega
  have hord6 : cyclicThreeRegularSix.order = 6 := by simp [order_def]
  have hco6 : coRank cyclicThreeRegularSix = 3 :=
    IsUniform.coRank_eq isUniform_cyclicThreeRegularSix hne6
  have h3 : avgDegreeLowerBound cyclicThreeRegularSix = zagrebLowerBound cyclicThreeRegularSix :=
    IsRegularOfDegree.avgDegreeLowerBound_eq_zagrebLowerBound (Set.toFinite _)
      hne6 hE6 isRegular_cyclicThreeRegularSix (by rw [hord6, hco6]; norm_num)
  exact ⟨h1, h2, h3⟩

end ComparisonBenchmarks

end Hypergraph

end Papers.arxiv_2106_07042
