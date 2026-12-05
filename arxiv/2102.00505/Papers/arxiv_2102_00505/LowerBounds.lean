module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Racicot, Giovanni Rosso, "Domination
   in Kn\"odel Graphs", arXiv:2102.00505, https://arxiv.org/abs/2102.00505, DOI:
   https://doi.org/10.46298/dmtcs.7158. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.KnodelGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.KnodelGraph.Domination

/-!
# Domination Lower Bounds, Efficient Domination, and Conjectures for Knödel Graphs

Formalization under standard Lean axioms of Sections 3 and 4 of Jesse Racicot and
Giovanni Rosso, *Domination in Knödel graphs* (`arXiv:2102.00505`,
`Discrete Math. Theor. Comput. Sci.` 24(1), 2022).

## Main declarations

- **Berge's lower bound**:
  `Papers.«arxiv-2102.00505».berge_dominationNumber_lower_bound`,
  `Papers.«arxiv-2102.00505».berge_dominationNumber_rat_ceil_lower_bound`,
  `Papers.«arxiv-2102.00505».knodelGraph_dominationNumber_lower_bound`,
  `Papers.«arxiv-2102.00505».knodelGraph_dominationNumber_rat_ceil_lower_bound`.
- **Perfect and efficient dominating sets & Haynes–Hedetniemi–Slater**:
  `Papers.«arxiv-2102.00505».IsPerfectDominatingSet`,
  `Papers.«arxiv-2102.00505».isPerfectDominatingSet_def`,
  `Papers.«arxiv-2102.00505».isPerfectDominatingSet_iff`,
  `Papers.«arxiv-2102.00505».IsEfficientDominatingSet`,
  `Papers.«arxiv-2102.00505».isEfficientDominatingSet_def`,
  `Papers.«arxiv-2102.00505».isEfficientDominatingSet_iff`,
  `Papers.«arxiv-2102.00505».isEfficientDominatingSet_iff_isPerfectCode`,
  `Papers.«arxiv-2102.00505».haynes_hedetniemi_slater_efficient_domination`,
  `Papers.«arxiv-2102.00505».haynes_hedetniemi_slater_efficient_domination_rat`,
  `Papers.«arxiv-2102.00505».knodelGraph_isEfficientDominatingSet_of_dominationNumber_eq`.
- **Bipartite regular parity and remainder obstructions**:
  `Papers.«arxiv-2102.00505».bipartite_regular_even_dominationNumber_and_partition`,
  `Papers.«arxiv-2102.00505».knodelGraph_even_dominationNumber_and_parity_partition`,
  `Papers.«arxiv-2102.00505».bipartite_regular_remainder_dominationNumber_gt`,
  `Papers.«arxiv-2102.00505».knodelGraph_remainder_dominationNumber_gt`.
- **Open conjectures, unconditional sandwich, and intended-domain benchmarks**:
  `Papers.«arxiv-2102.00505».knodelModPrimeDomination_of_conjecture`,
  `Papers.«arxiv-2102.00505».knodelModPrimePowDomination_of_conjecture`,
  `Papers.«arxiv-2102.00505».knodelAsymptoticDomination_of_conjecture`,
  `Papers.«arxiv-2102.00505».knodelGraph_dominationNumber_sandwich`,
  `Papers.«arxiv-2102.00505».knodelGraph_six_efficient_witness`,
  `Papers.«arxiv-2102.00505».knodelGraph_eight_efficient_witness`,
  `Papers.«arxiv-2102.00505».knodelGraph_sixteen_tight_witness`,
  `Papers.«arxiv-2102.00505».knodelGraph_twentyfour_remainder_witness`.

## Source correspondence

Corresponds to `Knodel_graph.tex` (Sections 3 and 4):
- Section 3 (`\label{sec: lowerbounds}`):
  - `\label{thm:3}`: Berge's lower bound in ceiling-division and rational forms.
  - Perfect and efficient dominating sets and `\label{thm: Efficient-DS}`:
    Haynes–Hedetniemi–Slater characterization of `γ`-sets attaining `|V| / (Δ(G) + 1)`.
  - First Proposition and Corollary: parity of `|V| / (k + 1)` and equal-cardinality bipartition
    of every `γ`-set in `k`-regular bipartite graphs (`k ≥ 2`) and Knödel graphs `KG_n`.
  - Second Proposition and Corollary: strict remainder lower bound `2j + 1 < γ(G)` when
    `|V| = 2j(k + 1) + r` with `4 ≤ r < k + 1` in `k`-regular bipartite graphs and `KG_n`.
- Section 4 (Conclusions and Further Research):
  - Conditional consequences of the three domination conjectures
    (`SimpleGraph.KnodelModPrimeDominationConjecture`,
    `SimpleGraph.KnodelModPrimePowDominationConjecture`,
    `SimpleGraph.KnodelAsymptoticDominationConjecture`), the unconditional two-sided sandwich,
    and concrete benchmark witnesses at `n ∈ {6, 8, 16, 24}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_00505

open SimpleGraph

/-! ### 1. Berge's Domination Lower Bound -/

section BergeLowerBound

/-- **Berge's lower bound** (ceiling-division form): for every finite simple graph `G` with
maximum degree `Δ(G)`, `⌈|V| / (Δ(G) + 1)⌉ ≤ γ(G)`. -/
theorem berge_dominationNumber_lower_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V + G.maxDegree) / (G.maxDegree + 1) ≤ G.dominationNumber :=
  G.ceil_card_div_maxDegree_add_one_le_dominationNumber

/-- **Berge's lower bound** (rational-ceiling form): for every finite simple graph `G` with
maximum degree `Δ(G)`, `⌈(|V| : ℚ) / (Δ(G) + 1)⌉ ≤ γ(G)`. -/
theorem berge_dominationNumber_rat_ceil_lower_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.ceil ((Fintype.card V : ℚ) / (G.maxDegree + 1 : ℚ)) ≤ G.dominationNumber :=
  G.rat_ceil_card_div_maxDegree_add_one_le_dominationNumber

/-- Specialization of Berge's ceiling-division lower bound to even-order Knödel graphs
`knodelGraph n`: `⌈n / (⌊log₂ n⌋ + 1)⌉ ≤ γ(KG_n)`. -/
theorem knodelGraph_dominationNumber_lower_bound {n : ℕ} (hn : Even n) :
    (n + Nat.log 2 n) / (Nat.log 2 n + 1) ≤ (knodelGraph n).dominationNumber :=
  ceil_div_log_le_dominationNumber_knodelGraph hn

/-- Specialization of Berge's rational-ceiling lower bound to even-order Knödel graphs
`knodelGraph n`: `⌈(n : ℚ) / (⌊log₂ n⌋ + 1)⌉ ≤ γ(KG_n)`. -/
theorem knodelGraph_dominationNumber_rat_ceil_lower_bound {n : ℕ} (hn : Even n) :
    Nat.ceil ((n : ℚ) / (Nat.log 2 n + 1 : ℚ)) ≤ (knodelGraph n).dominationNumber :=
  rat_ceil_div_log_le_dominationNumber_knodelGraph hn

end BergeLowerBound

/-! ### 2. Perfect and Efficient Dominating Sets & Haynes–Hedetniemi–Slater -/

section EfficientDomination

/-- A vertex subset `D` is a **perfect dominating set** of a simple graph `G` if `D` dominates `G`
and every vertex `v ∉ D` has a unique neighbor in `D`. -/
def IsPerfectDominatingSet {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsDominatingSet D ∧ ∀ v ∉ D, ∃! u : V, u ∈ D ∧ G.Adj v u

/-- Definitional unfolding of `IsPerfectDominatingSet`. -/
theorem isPerfectDominatingSet_def {V : Type*} (G : SimpleGraph V) (D : Set V) :
    IsPerfectDominatingSet G D =
      (G.IsDominatingSet D ∧ ∀ v ∉ D, ∃! u : V, u ∈ D ∧ G.Adj v u) :=
  rfl

@[simp, grind =]
theorem isPerfectDominatingSet_iff {V : Type*} {G : SimpleGraph V} {D : Set V} :
    IsPerfectDominatingSet G D ↔
      G.IsDominatingSet D ∧ ∀ v ∉ D, ∃! u : V, u ∈ D ∧ G.Adj v u :=
  Iff.rfl

/-- Every perfect dominating set of `G` is a dominating set of `G`. -/
theorem IsPerfectDominatingSet.isDominatingSet {V : Type*} {G : SimpleGraph V} {D : Set V}
    (h : IsPerfectDominatingSet G D) : G.IsDominatingSet D :=
  h.1

/-- Every vertex outside a perfect dominating set `D` has a unique neighbor in `D`. -/
theorem IsPerfectDominatingSet.existsUnique_adj {V : Type*} {G : SimpleGraph V} {D : Set V}
    (h : IsPerfectDominatingSet G D) {v : V} (hv : v ∉ D) :
    ∃! u : V, u ∈ D ∧ G.Adj v u :=
  h.2 v hv

/-- A vertex subset `D` is an **efficient dominating set** of a simple graph `G` if `D` is both a
perfect dominating set and an independent set of `G`. -/
def IsEfficientDominatingSet {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  IsPerfectDominatingSet G D ∧ G.IsIndepSet D

/-- Definitional unfolding of `IsEfficientDominatingSet`. -/
theorem isEfficientDominatingSet_def {V : Type*} (G : SimpleGraph V) (D : Set V) :
    IsEfficientDominatingSet G D = (IsPerfectDominatingSet G D ∧ G.IsIndepSet D) :=
  rfl

@[simp, grind =]
theorem isEfficientDominatingSet_iff {V : Type*} {G : SimpleGraph V} {D : Set V} :
    IsEfficientDominatingSet G D ↔ IsPerfectDominatingSet G D ∧ G.IsIndepSet D :=
  Iff.rfl

/-- Every efficient dominating set of `G` is a perfect dominating set of `G`. -/
theorem IsEfficientDominatingSet.isPerfectDominatingSet {V : Type*} {G : SimpleGraph V}
    {D : Set V} (h : IsEfficientDominatingSet G D) : IsPerfectDominatingSet G D :=
  h.1

/-- Every efficient dominating set of `G` is a dominating set of `G`. -/
theorem IsEfficientDominatingSet.isDominatingSet {V : Type*} {G : SimpleGraph V} {D : Set V}
    (h : IsEfficientDominatingSet G D) : G.IsDominatingSet D :=
  h.1.1

/-- Every efficient dominating set of `G` is an independent set of `G`. -/
theorem IsEfficientDominatingSet.isIndepSet {V : Type*} {G : SimpleGraph V} {D : Set V}
    (h : IsEfficientDominatingSet G D) : G.IsIndepSet D :=
  h.2

/-- Equivalence between paper-level `IsEfficientDominatingSet` and canonical
`SimpleGraph.IsPerfectCode`. -/
theorem isEfficientDominatingSet_iff_isPerfectCode {V : Type*}
    {G : SimpleGraph V} {D : Set V} :
    IsEfficientDominatingSet G D ↔ G.IsPerfectCode D := by
  rw [isEfficientDominatingSet_iff, isPerfectDominatingSet_iff]
  exact ⟨fun ⟨⟨_, huniq⟩, hindep⟩ ↦ isPerfectCode_iff.mpr ⟨hindep, huniq⟩,
    fun h ↦ ⟨⟨h.isDominatingSet, h.2⟩, h.1⟩⟩

/-- **Haynes–Hedetniemi–Slater theorem** (exact integer-quotient form): if `(Δ(G) + 1) ∣ |V|`
and `γ(G) = |V| / (Δ(G) + 1)`, then every `γ`-set `D` of `G` is an efficient dominating set (and
a perfect code) of `G`. -/
theorem haynes_hedetniemi_slater_efficient_domination {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdvd : (G.maxDegree + 1) ∣ Fintype.card V)
    (hdom : G.dominationNumber = Fintype.card V / (G.maxDegree + 1))
    {D : Set V} (hD : G.IsGammaSet D) :
    IsEfficientDominatingSet G D ∧ G.IsPerfectCode D := by
  have hC : G.IsPerfectCode D := isPerfectCode_of_dominationNumber_eq_card_div G hdvd hdom hD
  exact ⟨isEfficientDominatingSet_iff_isPerfectCode.mpr hC, hC⟩

/-- **Haynes–Hedetniemi–Slater theorem** (rational-equality form): if
`(γ(G) : ℚ) = |V| / (Δ(G) + 1)`, then every `γ`-set `D` of `G` is an efficient dominating set
(and a perfect code) of `G`. -/
theorem haynes_hedetniemi_slater_efficient_domination_rat {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdom : (G.dominationNumber : ℚ) = (Fintype.card V : ℚ) / (G.maxDegree + 1 : ℚ))
    {D : Set V} (hD : G.IsGammaSet D) :
    IsEfficientDominatingSet G D ∧ G.IsPerfectCode D := by
  have hpos : (0 : ℚ) < (G.maxDegree + 1 : ℚ) := by positivity
  have hmulQ : (G.dominationNumber : ℚ) * (G.maxDegree + 1 : ℚ) = (Fintype.card V : ℚ) :=
    (eq_div_iff hpos.ne').mp hdom
  have hmul : G.dominationNumber * (G.maxDegree + 1) = Fintype.card V := by
    exact_mod_cast hmulQ
  have hC : G.IsPerfectCode D :=
    isPerfectCode_of_dominationNumber_mul_eq_card G (by rw [Nat.mul_comm, hmul]) hD
  exact ⟨isEfficientDominatingSet_iff_isPerfectCode.mpr hC, hC⟩

/-- Specialization of the Haynes–Hedetniemi–Slater theorem to Knödel graphs `knodelGraph n`:
when `n ≥ 6` is even, `(⌊log₂ n⌋ + 1) ∣ n`, and `γ(KG_n) = n / (⌊log₂ n⌋ + 1)`, every `γ`-set
`D` of `knodelGraph n` is an efficient dominating set and a perfect code. -/
theorem knodelGraph_isEfficientDominatingSet_of_dominationNumber_eq {n : ℕ}
    (hn : Even n) (hn6 : 6 ≤ n) (hdvd : (Nat.log 2 n + 1) ∣ n)
    (hdom : (knodelGraph n).dominationNumber = n / (Nat.log 2 n + 1))
    {D : Set (Fin n)} (hD : (knodelGraph n).IsGammaSet D) :
    IsEfficientDominatingSet (knodelGraph n) D ∧ (knodelGraph n).IsPerfectCode D := by
  have hmax : (knodelGraph n).maxDegree = Nat.log 2 n :=
    maxDegree_knodelGraph hn (by omega)
  exact haynes_hedetniemi_slater_efficient_domination (knodelGraph n)
    (by simpa [hmax] using hdvd) (by simpa [hmax] using hdom) hD

end EfficientDomination

/-! ### 3. Bipartite Regular Parity and Remainder Obstructions -/

section BipartiteRegularObstructions

/-- **Bipartite regular parity and equal-partition obstruction**: if `G` is a finite `k`-regular
bipartite graph with `k ≥ 2`, `(k + 1) ∣ |V|`, and `γ(G) = |V| / (k + 1)`, then `|V| / (k + 1)`
(equivalently `γ(G)`) is even and every `γ`-set `D` meets both parts of any covering bipartition
`(X, Y)` in equal cardinality `|D ∩ X| = |D ∩ Y|`. -/
theorem bipartite_regular_even_dominationNumber_and_partition {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hreg : G.IsRegularOfDegree k) (hbip : G.IsBipartite)
    (hdvd : (k + 1) ∣ Fintype.card V)
    (hdom : G.dominationNumber = Fintype.card V / (k + 1)) :
    Even (Fintype.card V / (k + 1)) ∧ Even G.dominationNumber ∧
      ∀ {D : Set V}, G.IsGammaSet D →
        ∀ {X Y : Set V}, G.IsBipartiteWith X Y → X ∪ Y = Set.univ →
          (D ∩ X).ncard = (D ∩ Y).ncard := by
  obtain ⟨heven, hpart⟩ :=
    even_dominationNumber_and_partition_of_isRegularOfDegree_of_isBipartite G hk hreg hbip
      hdvd hdom
  exact ⟨hdom ▸ heven, heven, hpart⟩

/-- **Knödel parity and equal-partition obstruction**: if `n ≥ 6` is even, `(⌊log₂ n⌋ + 1) ∣ n`,
and `γ(KG_n) = n / (⌊log₂ n⌋ + 1)`, then `n / (⌊log₂ n⌋ + 1)` (equivalently `γ(KG_n)`) is even
and every `γ`-set `D` of `knodelGraph n` splits into equal-sized even- and odd-vertex subsets
`|D ∩ V_even| = |D ∩ V_odd|`. -/
theorem knodelGraph_even_dominationNumber_and_parity_partition {n : ℕ}
    (hn : Even n) (hn6 : 6 ≤ n) (hdvd : (Nat.log 2 n + 1) ∣ n)
    (hdom : (knodelGraph n).dominationNumber = n / (Nat.log 2 n + 1)) :
    Even (n / (Nat.log 2 n + 1)) ∧ Even (knodelGraph n).dominationNumber ∧
      ∀ {D : Set (Fin n)}, (knodelGraph n).IsGammaSet D →
        (D ∩ knodelEvenVertices n).ncard = (D ∩ knodelOddVertices n).ncard := by
  obtain ⟨heven, hpart⟩ :=
    even_dominationNumber_and_parity_partition_knodelGraph hn hn6 hdvd hdom
  exact ⟨hdom ▸ heven, heven, hpart⟩

/-- **Bipartite regular remainder obstruction**: if `G` is a finite `k`-regular bipartite graph
with `k ≥ 2` and `|V| = 2j(k + 1) + r` for `4 ≤ r < k + 1`, then
`2j + 1 < γ(G)` and `2j + 1 = ⌈|V| / (k + 1)⌉`. -/
theorem bipartite_regular_remainder_dominationNumber_gt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k j r : ℕ} (hk : 2 ≤ k)
    (hreg : G.IsRegularOfDegree k) (hbip : G.IsBipartite)
    (hn : Fintype.card V = 2 * j * (k + 1) + r) (hr4 : 4 ≤ r) (hrk : r < k + 1) :
    2 * j + 1 < G.dominationNumber ∧ 2 * j + 1 = (Fintype.card V + k) / (k + 1) :=
  two_mul_add_one_lt_dominationNumber_of_isRegularOfDegree_of_isBipartite
    G hk hreg hbip hn hr4 hrk

/-- **Knödel remainder obstruction**: if `n ≥ 6` is even and
`n = 2j(⌊log₂ n⌋ + 1) + r` with `4 ≤ r < ⌊log₂ n⌋ + 1`, then
`2j + 1 < γ(KG_n)` and `2j + 1 = ⌈n / (⌊log₂ n⌋ + 1)⌉`. -/
theorem knodelGraph_remainder_dominationNumber_gt {n j r : ℕ}
    (hn : Even n) (hn6 : 6 ≤ n)
    (hdecomp : n = 2 * j * (Nat.log 2 n + 1) + r)
    (hr4 : 4 ≤ r) (hrk : r < Nat.log 2 n + 1) :
    2 * j + 1 < (knodelGraph n).dominationNumber ∧
      2 * j + 1 = (n + Nat.log 2 n) / (Nat.log 2 n + 1) :=
  two_mul_add_one_lt_dominationNumber_knodelGraph hn hn6 hdecomp hr4 hrk

end BipartiteRegularObstructions

/-! ### 4. Section 4 Open Conjectures, Unconditional Sandwich, and Intended-Domain Benchmarks -/

section ConjecturesAndBenchmarks

/-- **Conditional prime-modulus domination bound**: assuming
`SimpleGraph.KnodelModPrimeDominationConjecture`, for every even `n ≥ 6` and odd prime
`p ≤ ⌈log₂ n⌉` having `2` as a primitive root modulo `p`, `γ(KG_n) ≤ ⌈n / p⌉`. -/
theorem knodelModPrimeDomination_of_conjecture
    (hconj : KnodelModPrimeDominationConjecture)
    {n p : ℕ} (hn : Even n) (hn6 : 6 ≤ n) (hp : p.Prime) (hp_odd : Odd p)
    (hp_le : p ≤ Nat.clog 2 n) (hprim : IsPrimitiveRoot (2 : ZMod p) (p - 1)) :
    (knodelGraph n).dominationNumber ≤ (n + p - 1) / p :=
  hconj n p hn hn6 hp hp_odd hp_le hprim

/-- **Conditional prime-power-modulus domination bound**: assuming
`SimpleGraph.KnodelModPrimePowDominationConjecture`, for every even `n ≥ 6`, odd prime `p`, and
`k ≥ 2` with `φ(p ^ k) < ⌈log₂ n⌉` having `2` as a primitive root modulo `p ^ k`,
`γ(KG_n) ≤ ⌈2n / p ^ k⌉`. -/
theorem knodelModPrimePowDomination_of_conjecture
    (hconj : KnodelModPrimePowDominationConjecture)
    {n p k : ℕ} (hn : Even n) (hn6 : 6 ≤ n) (hp : p.Prime) (hp_odd : Odd p)
    (hk2 : 2 ≤ k) (htot : (p ^ k).totient < Nat.clog 2 n)
    (hprim : IsPrimitiveRoot (2 : ZMod (p ^ k)) (p ^ k).totient) :
    (knodelGraph n).dominationNumber ≤ (2 * n + p ^ k - 1) / p ^ k :=
  hconj n p k hn hn6 hp hp_odd hk2 htot hprim

/-- **Conditional logarithmic-additive asymptotic domination bound**: assuming
`SimpleGraph.KnodelAsymptoticDominationConjecture`, there exists `C > 0` such that for all even
`n ≥ 6`, `⌈n / (⌊log₂ n⌋ + 1)⌉ ≤ γ(KG_n) ≤ ⌈n / (⌊log₂ n⌋ + 1)⌉ + C * log n`. -/
theorem knodelAsymptoticDomination_of_conjecture
    (hconj : KnodelAsymptoticDominationConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Even n → 6 ≤ n →
      (((n + Nat.log 2 n) / (Nat.log 2 n + 1) : ℕ) : ℝ) ≤
        ((knodelGraph n).dominationNumber : ℝ) ∧
      ((knodelGraph n).dominationNumber : ℝ) ≤
        (((n + Nat.log 2 n) / (Nat.log 2 n + 1) : ℕ) : ℝ) + C * Real.log (n : ℝ) :=
  hconj

/-- **Unconditional two-sided domination sandwich**: for every even `n ≥ 6`,
`⌈n / (⌊log₂ n⌋ + 1)⌉ ≤ γ(KG_n) ≤ n / 4 + 1`. -/
theorem knodelGraph_dominationNumber_sandwich {n : ℕ} (hn : Even n) (hn6 : 6 ≤ n) :
    (n + Nat.log 2 n) / (Nat.log 2 n + 1) ≤ (knodelGraph n).dominationNumber ∧
      (knodelGraph n).dominationNumber ≤ n / 4 + 1 :=
  ⟨ceil_div_log_le_dominationNumber_knodelGraph hn,
    dominationNumber_knodelGraph_le_div_four_add_one hn hn6⟩

/-- Intended-domain witness on `knodelGraph 6`: `n = 6` attains `γ(KG_6) = 6 / (⌊log₂ 6⌋ + 1) = 2`
(even), and `D₆ = {0, 5}` is an explicit `γ`-set, efficient dominating set, and perfect code
splitting into one even vertex (`0`) and one odd vertex (`5`). -/
theorem knodelGraph_six_efficient_witness :
    let D : Set (Fin 6) := (({0, 5} : Finset (Fin 6)) : Set (Fin 6))
    Even 6 ∧ 6 ≤ 6 ∧ (Nat.log 2 6 + 1) ∣ 6 ∧
      (knodelGraph 6).dominationNumber = 6 / (Nat.log 2 6 + 1) ∧
      Even (6 / (Nat.log 2 6 + 1)) ∧ (knodelGraph 6).IsGammaSet D ∧
      IsEfficientDominatingSet (knodelGraph 6) D ∧ (knodelGraph 6).IsPerfectCode D ∧
      (D ∩ knodelEvenVertices 6).ncard = 1 ∧ (D ∩ knodelOddVertices 6).ncard = 1 := by
  intro D
  have hlog : Nat.log 2 6 = 2 := by decide
  have hdvd : (Nat.log 2 6 + 1) ∣ 6 := by rw [hlog]; decide
  have hdom : (knodelGraph 6).dominationNumber = 6 / (Nat.log 2 6 + 1) := by
    rw [knodelGraph_six_dominationNumber, hlog]
  have hDdom : (knodelGraph 6).IsDominatingSet D := by decide
  have hDcard : D.ncard = (knodelGraph 6).dominationNumber := by
    rw [knodelGraph_six_dominationNumber, Set.ncard_coe_finset]
    decide
  have hD : (knodelGraph 6).IsGammaSet D := ⟨hDdom, hDcard⟩
  obtain ⟨heven, -, hpart⟩ :=
    knodelGraph_even_dominationNumber_and_parity_partition (by decide : Even 6) le_rfl hdvd hdom
  obtain ⟨heff, hcode⟩ :=
    knodelGraph_isEfficientDominatingSet_of_dominationNumber_eq
      (by decide : Even 6) le_rfl hdvd hdom hD
  have heven_card : (D ∩ knodelEvenVertices 6).ncard = 1 := by
    have hEq : D ∩ knodelEvenVertices 6 = ({0} : Set (Fin 6)) := by
      ext x
      simp only [D, Set.mem_inter_iff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, mem_knodelEvenVertices]
      fin_cases x <;> decide
    rw [hEq, Set.ncard_singleton]
  exact ⟨by decide, le_rfl, hdvd, hdom, heven, hD, heff, hcode,
    heven_card, (hpart hD).symm.trans heven_card⟩

/-- Intended-domain witness on `knodelGraph 8`: `n = 8` attains `γ(KG_8) = 8 / (⌊log₂ 8⌋ + 1) = 2`
(even), and `D₈ = {0, 5}` is an explicit `γ`-set, efficient dominating set, and perfect code
splitting into one even vertex (`0`) and one odd vertex (`5`). -/
theorem knodelGraph_eight_efficient_witness :
    let D : Set (Fin 8) := (({0, 5} : Finset (Fin 8)) : Set (Fin 8))
    Even 8 ∧ 6 ≤ 8 ∧ (Nat.log 2 8 + 1) ∣ 8 ∧
      (knodelGraph 8).dominationNumber = 8 / (Nat.log 2 8 + 1) ∧
      Even (8 / (Nat.log 2 8 + 1)) ∧ (knodelGraph 8).IsGammaSet D ∧
      IsEfficientDominatingSet (knodelGraph 8) D ∧ (knodelGraph 8).IsPerfectCode D ∧
      (D ∩ knodelEvenVertices 8).ncard = 1 ∧ (D ∩ knodelOddVertices 8).ncard = 1 := by
  intro D
  have hlog : Nat.log 2 8 = 3 := by decide
  have hdvd : (Nat.log 2 8 + 1) ∣ 8 := by rw [hlog]; decide
  have hdom : (knodelGraph 8).dominationNumber = 8 / (Nat.log 2 8 + 1) := by
    rw [knodelGraph_eight_dominationNumber, hlog]
  have hDdom : (knodelGraph 8).IsDominatingSet D := by decide
  have hDcard : D.ncard = (knodelGraph 8).dominationNumber := by
    rw [knodelGraph_eight_dominationNumber, Set.ncard_coe_finset]
    decide
  have hD : (knodelGraph 8).IsGammaSet D := ⟨hDdom, hDcard⟩
  obtain ⟨heven, -, hpart⟩ :=
    knodelGraph_even_dominationNumber_and_parity_partition
      (by decide : Even 8) (by decide) hdvd hdom
  obtain ⟨heff, hcode⟩ :=
    knodelGraph_isEfficientDominatingSet_of_dominationNumber_eq
      (by decide : Even 8) (by decide) hdvd hdom hD
  have heven_card : (D ∩ knodelEvenVertices 8).ncard = 1 := by
    have hEq : D ∩ knodelEvenVertices 8 = ({0} : Set (Fin 8)) := by
      ext x
      simp only [D, Set.mem_inter_iff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, mem_knodelEvenVertices]
      fin_cases x <;> decide
    rw [hEq, Set.ncard_singleton]
  exact ⟨by decide, by decide, hdvd, hdom, heven, hD, heff, hcode,
    heven_card, (hpart hD).symm.trans heven_card⟩

/-- Intended-domain witness on `knodelGraph 16`: Berge's lower bound `⌈16 / (⌊log₂ 16⌋ + 1)⌉ = 4`
meets the exact quarter upper bound `16 / 4 = 4`, giving `γ(KG_{16}) = 4`. -/
theorem knodelGraph_sixteen_tight_witness :
    (16 + Nat.log 2 16) / (Nat.log 2 16 + 1) = 4 ∧
      16 / 4 = 4 ∧ (knodelGraph 16).dominationNumber = 4 := by
  have hlog : Nat.log 2 16 = 4 := by decide
  exact ⟨by rw [hlog], rfl, knodelGraph_sixteen_dominationNumber⟩

/-- Intended-domain witness on `knodelGraph 24`: `24 = 2 * 2 * (⌊log₂ 24⌋ + 1) + 4` with `j = 2`
and `r = 4` (`4 ≤ r < 5`), witnessing the Knödel remainder obstruction `5 < γ(KG_{24})` alongside
the exact evaluation `γ(KG_{24}) = 6`. -/
theorem knodelGraph_twentyfour_remainder_witness :
    Even 24 ∧ 6 ≤ 24 ∧
      24 = 2 * 2 * (Nat.log 2 24 + 1) + 4 ∧
      4 ≤ 4 ∧ 4 < Nat.log 2 24 + 1 ∧
      5 < (knodelGraph 24).dominationNumber ∧
      (knodelGraph 24).dominationNumber = 6 := by
  have hlog : Nat.log 2 24 = 4 := by decide
  have hdecomp : 24 = 2 * 2 * (Nat.log 2 24 + 1) + 4 := by rw [hlog]
  have hrk : 4 < Nat.log 2 24 + 1 := by rw [hlog]; decide
  have hrem := knodelGraph_remainder_dominationNumber_gt
    (by decide : Even 24) (by decide : 6 ≤ 24) hdecomp (by decide : 4 ≤ 4) hrk
  exact ⟨by decide, by decide, hdecomp, le_rfl, hrk, by omega,
    knodelGraph_twentyfour_dominationNumber⟩

end ConjecturesAndBenchmarks

end Papers.arxiv_2102_00505
