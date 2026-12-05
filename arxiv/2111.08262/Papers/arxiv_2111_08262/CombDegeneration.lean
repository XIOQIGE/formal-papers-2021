module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2111_08262.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Int.Interval

/-!
# Combinatorial Degenerations, Shannon Capacity Lower Bounds, and Integer Programming

This module formalizes combinatorial degenerations (`\Psi \unrhd \Phi`), the combinatorial
degeneration lower-bound method for hypergraph Shannon capacity, the combinatorial degeneration
parameter `\beta(H)` and its integer linear program characterization, and the weight-slice
refinements of Section 1.2, Section 2.2, and Section 2.3 of Christandl, Fawzi, Ta, and Zuiddam
(`arXiv:2111.08262v1`).

## Main declarations

* `Papers.arxiv_2111_08262.IsCombDegeneration`: Definition 21 (`\label{def:comb-degen}`),
  combinatorial degeneration `\Psi \unrhd \Phi` between sets of `k`-tuples.
* `Papers.arxiv_2111_08262.isCombDegeneration_example18`: Example 22 verifying `\Psi \unrhd \Phi`
  on `Fin 3 → Fin 2`.
* `Papers.arxiv_2111_08262.DirectedHypergraph.IsLoopless`: absence of constant self-loop
  hyperedges `(v, ..., v) \in E`.
* `Papers.arxiv_2111_08262.weightSlice`, `Papers.arxiv_2111_08262.vertexWeightSlice`,
  `Papers.arxiv_2111_08262.biUnion_zero_sum_weightSlice_eq`: Remark 27 weight-slice decomposition
  `\Phi^{\otimes n} = \bigsqcup_{\sum p_i = 0} [\Psi^{\otimes n}]_p` (`\label{eq:Phi}`).
* `Papers.arxiv_2111_08262.isIndepSet_uniformStrings`,
  `Papers.arxiv_2111_08262.card_uniformStringsFinset_eq_multinomial`,
  `Papers.arxiv_2111_08262.multinomial_le_central`,
  `Papers.arxiv_2111_08262.indepNum_strongPow_ge_div_pow`,
  `Papers.arxiv_2111_08262.exists_pos_indepNum_strongPow_ge_div_rpow`,
  `Papers.arxiv_2111_08262.shannonCapacity_ge_of_combDegeneration`: Theorem 23 / Theorem 5
  (`\label{thm:combinatorial_degeneration}`, `\label{thm:combinatorial_degeneration-intro}`) and
  both explicit polynomial lower bounds of Remark 27 (`\label{eq:precise-lower}`).
* `Papers.arxiv_2111_08262.combDegenNum`,
  `Papers.arxiv_2111_08262.combDegenNum_le_shannonCapacity`,
  `Papers.arxiv_2111_08262.rpow_combDegenNum_strongPow_le_shannonCapacity`,
  `Papers.arxiv_2111_08262.IsCombDegenILPFeasible`,
  `Papers.arxiv_2111_08262.exists_combDegenNum_eq_sSup_ilp`: Definition 24 (`\label{def:beta}`)
  and the integer linear program equivalence (`\label{pro:combinatorial_degeration}`).

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, L455-480, Definition 21 (`\label{def:comb-degen}`,
  L1147-1150), and Example 22 (L1152-1159).
* `larger-corner-free-sets-itcs-arxiv.tex`, Theorem 5
  (`\label{thm:combinatorial_degeneration-intro}`, L467-477), Theorem 23
  (`\label{thm:combinatorial_degeneration}`, L1201-1222), and Remark 27 (`\label{eq:precise-lower}`,
  `\label{eq:Phi}`, L1619-1651).
* `larger-corner-free-sets-itcs-arxiv.tex`, Definition 24 (`\label{def:beta}`, L1224-1228) and
  Equation (2) (`\label{pro:combinatorial_degeration}`, L1234-1270).
-/

public section

namespace Papers.arxiv_2111_08262

/-! ### Loopless hypergraphs and isomorphism combinators -/

/-- A directed `k`-uniform hypergraph is loopless if it contains no constant hyperedge
`(v, ..., v)`. -/
def DirectedHypergraph.IsLoopless {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) : Prop :=
  ∀ v : V, (fun _ : Fin k ↦ v) ∉ H.edges

lemma DirectedHypergraph.isLoopless_def {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) :
    H.IsLoopless = ∀ v : V, (fun _ : Fin k ↦ v) ∉ H.edges := by
  rfl

@[simp]
lemma DirectedHypergraph.isLoopless_iff {k : ℕ} {V : Type*} {H : DirectedHypergraph k V} :
    H.IsLoopless ↔ ∀ v : V, (fun _ : Fin k ↦ v) ∉ H.edges := by
  rfl

/-- Strong powers preserve looplessness. -/
theorem DirectedHypergraph.IsLoopless.strongPow {k : ℕ} {V : Type*} {H : DirectedHypergraph k V}
    (h : H.IsLoopless) (n : ℕ) : (H.strongPow n).IsLoopless := by
  rw [isLoopless_iff]
  intro x hx
  obtain ⟨-, j, hj⟩ := mem_strongPow_edges_iff.mp hx
  exact h (x j) hj

/-- Strong products preserve looplessness. -/
theorem DirectedHypergraph.IsLoopless.strongProd {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂}
    (hG : G.IsLoopless) (hH : H.IsLoopless) : (G.strongProd H).IsLoopless := by
  rw [isLoopless_iff]
  intro ⟨g, h⟩ he
  rcases mem_strongProd_edges_iff.mp he with ⟨-, hH'⟩ | ⟨hG', -⟩ | ⟨hG', -⟩
  · exact hH h hH'
  · exact hG g hG'
  · exact hG g hG'

/-- Inverse of a hypergraph isomorphism. -/
def DirectedHypergraph.Iso.symm {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} (φ : G.Iso H) : H.Iso G where
  toEquiv := φ.toEquiv.symm
  mem_edges_iff e := by
    rw [← φ.mem_edges_iff (φ.toEquiv.symm ∘ e)]
    have hcomp : φ.toEquiv ∘ (φ.toEquiv.symm ∘ e) = e := by ext i; simp
    rw [hcomp]

/-- Composition of hypergraph isomorphisms. -/
def DirectedHypergraph.Iso.trans {k : ℕ} {V₁ V₂ V₃ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} {K : DirectedHypergraph k V₃}
    (φ : G.Iso H) (ψ : H.Iso K) : G.Iso K where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  mem_edges_iff e := (ψ.mem_edges_iff (φ.toEquiv ∘ e)).trans (φ.mem_edges_iff e)

/-- Functoriality of `strongPow` on hypergraph isomorphisms. -/
def DirectedHypergraph.Iso.strongPow {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂}
    (φ : G.Iso H) (n : ℕ) : (G.strongPow n).Iso (H.strongPow n) where
  toEquiv := Equiv.arrowCongr (Equiv.refl (Fin n)) φ.toEquiv
  mem_edges_iff x := by
    simp only [mem_strongPow_edges_iff, mem_adjSupport_iff]
    refine and_congr (forall_congr' fun j ↦ ?_) (exists_congr fun j ↦ φ.mem_edges_iff _)
    refine or_congr (φ.mem_edges_iff (fun i ↦ x i j)) ?_
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨φ.toEquiv.symm w, ?_⟩
      ext i
      exact φ.toEquiv.injective (by simpa using congr_fun hw i)
    · rintro ⟨v, hv⟩
      refine ⟨φ.toEquiv v, ?_⟩
      ext i
      simpa using congr_arg φ.toEquiv (congr_fun hv i)

/-- Canonical isomorphism `(H^{\boxtimes n})^{\boxtimes m} \cong H^{\boxtimes (m * n)}` for
`k \ge 1`. -/
def DirectedHypergraph.strongPowMulIso {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    (H : DirectedHypergraph k V) (n m : ℕ) :
    ((H.strongPow n).strongPow m).Iso (H.strongPow (m * n)) where
  toEquiv := (Equiv.curry (Fin m) (Fin n) V).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl V))
  mem_edges_iff x := by
    simp only [mem_strongPow_edges_iff, mem_strongPow_adjSupport_iff hk]
    have happ : ∀ (i : Fin k) (r : Fin m) (s : Fin n),
        (((Equiv.curry (Fin m) (Fin n) V).symm.trans
          (Equiv.arrowCongr finProdFinEquiv (Equiv.refl V))) (x i)) (finProdFinEquiv (r, s)) =
          x i r s := fun _ _ _ ↦ by simp [Equiv.arrowCongr]
    constructor
    · rintro ⟨hall, j, hj⟩
      obtain ⟨⟨r₀, s₀⟩, rfl⟩ := finProdFinEquiv.surjective j
      refine ⟨fun r s ↦ by simpa [happ] using hall (finProdFinEquiv (r, s)), r₀,
        fun s ↦ by simpa [happ] using hall (finProdFinEquiv (r₀, s)), s₀,
        by simpa [happ] using hj⟩
    · rintro ⟨hall, r₀, -, s₀, hs₀⟩
      refine ⟨fun j ↦ ?_, finProdFinEquiv (r₀, s₀), by simpa [happ] using hs₀⟩
      obtain ⟨⟨r, s⟩, rfl⟩ := finProdFinEquiv.surjective j
      simpa [happ] using hall r s

/-- Hypergraph isomorphisms preserve and reflect looplessness. -/
theorem DirectedHypergraph.Iso.isLoopless_iff {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} (φ : G.Iso H) :
    G.IsLoopless ↔ H.IsLoopless := by
  simp only [DirectedHypergraph.isLoopless_iff]
  constructor
  · intro hG w hw
    have hw' : (φ.toEquiv ∘ fun _ : Fin k ↦ φ.toEquiv.symm w) ∈ H.edges := by
      convert hw using 1
      ext i
      simp
    exact hG (φ.toEquiv.symm w) ((φ.mem_edges_iff _).mp hw')
  · intro hH v hv
    exact hH (φ.toEquiv v) ((φ.mem_edges_iff (fun _ ↦ v)).mpr hv)

private lemma diagTuples_subset_adjSupport {k : ℕ} {V : Type*} (H : DirectedHypergraph k V)
    (S : Set V) : diagTuples k S ⊆ H.adjSupport := by
  intro e he
  obtain ⟨v, -, rfl⟩ := mem_diagTuples_iff.mp he
  exact H.mem_adjSupport_iff.mpr (Or.inr ⟨v, rfl⟩)

/-! ### Definition 21 and Example 22: Combinatorial degeneration -/

/-- Definition 21 (`\label{def:comb-degen}`): for sets `\Phi, \Psi` of `k`-tuples in
`\prod_{i : Fin k} I i`, `\Phi` is a combinatorial degeneration of `\Psi` (`\Psi \unrhd \Phi`)
if `\Phi \subseteq \Psi` and there exist integer maps `u_i : I i → ℤ` whose coordinate sum is
strictly positive on `\Psi \setminus \Phi` and zero on `\Phi`. -/
def IsCombDegeneration {k : ℕ} {I : Fin k → Type*}
    (Ψ Φ : Set (∀ i : Fin k, I i)) : Prop :=
  Φ ⊆ Ψ ∧ ∃ u : ∀ i : Fin k, I i → ℤ,
    (∀ x ∈ Ψ \ Φ, 0 < ∑ i : Fin k, u i (x i)) ∧
    ∀ x ∈ Φ, ∑ i : Fin k, u i (x i) = 0

lemma isCombDegeneration_def {k : ℕ} {I : Fin k → Type*}
    (Ψ Φ : Set (∀ i : Fin k, I i)) :
    IsCombDegeneration Ψ Φ = (Φ ⊆ Ψ ∧ ∃ u : ∀ i : Fin k, I i → ℤ,
      (∀ x ∈ Ψ \ Φ, 0 < ∑ i : Fin k, u i (x i)) ∧
      ∀ x ∈ Φ, ∑ i : Fin k, u i (x i) = 0) := by
  rfl

@[simp]
lemma isCombDegeneration_iff {k : ℕ} {I : Fin k → Type*}
    {Ψ Φ : Set (∀ i : Fin k, I i)} :
    IsCombDegeneration Ψ Φ ↔ Φ ⊆ Ψ ∧ ∃ u : ∀ i : Fin k, I i → ℤ,
      (∀ x ∈ Ψ \ Φ, 0 < ∑ i : Fin k, u i (x i)) ∧
      ∀ x ∈ Φ, ∑ i : Fin k, u i (x i) = 0 := by
  rfl

lemma IsCombDegeneration.subset {k : ℕ} {I : Fin k → Type*}
    {Ψ Φ : Set (∀ i : Fin k, I i)} (h : IsCombDegeneration Ψ Φ) : Φ ⊆ Ψ :=
  h.1

/-- Every set of `k`-tuples is a combinatorial degeneration of itself via zero weights. -/
theorem IsCombDegeneration.refl {k : ℕ} {I : Fin k → Type*}
    (Ψ : Set (∀ i : Fin k, I i)) : IsCombDegeneration Ψ Ψ :=
  ⟨Set.Subset.rfl, fun _ _ ↦ 0, fun _ hx ↦ False.elim (hx.2 hx.1), fun _ _ ↦ by simp⟩

/-- The target tuple set `\Phi = {(0,0,0), (1,1,0), (1,0,1)}` of Example 22. -/
def example18Phi : Set (Fin 3 → Fin 2) :=
  {![0, 0, 0], ![1, 1, 0], ![1, 0, 1]}

/-- The ambient tuple set `\Psi = {(0,0,0), (1,1,0), (1,0,1), (0,1,1)}` of Example 22. -/
def example18Psi : Set (Fin 3 → Fin 2) :=
  {![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]}

/-- Example 22 (L458-463, L1152-1159): `\Psi \unrhd \Phi` via `u_1 = ![0, -1]` and
`u_2 = u_3 = ![0, 1]`. -/
theorem isCombDegeneration_example18 : IsCombDegeneration example18Psi example18Phi := by
  refine ⟨?_, ![![0, -1], ![0, 1], ![0, 1]], ?_, ?_⟩
  · rintro x (rfl | rfl | rfl) <;> simp [example18Psi]
  · rintro x ⟨hxΨ, hxΦ⟩
    rcases hxΨ with rfl | rfl | rfl | rfl
    · exact False.elim (hxΦ (by simp [example18Phi]))
    · exact False.elim (hxΦ (by simp [example18Phi]))
    · exact False.elim (hxΦ (by simp [example18Phi]))
    · decide
  · rintro x (rfl | rfl | rfl) <;> decide

/-! ### Remark 27: Weight-slice decomposition of `\Psi^{\otimes n}` and `\Phi^{\otimes n}` -/

/-- The `n`-fold Cartesian/tensor power `\Psi^{\otimes n} \subseteq (Fin n → V)^k` of a set of
`k`-tuples `\Psi \subseteq V^k`. -/
def tupleTensorPow {k : ℕ} {V : Type*} (Ψ : Set (Fin k → V)) (n : ℕ) :
    Set (Fin k → Fin n → V) :=
  {x | ∀ j : Fin n, (fun i ↦ x i j) ∈ Ψ}

@[simp]
lemma mem_tupleTensorPow_iff {k : ℕ} {V : Type*} {Ψ : Set (Fin k → V)} {n : ℕ}
    {x : Fin k → Fin n → V} :
    x ∈ tupleTensorPow Ψ n ↔ ∀ j : Fin n, (fun i ↦ x i j) ∈ Ψ := by
  rfl

lemma DirectedHypergraph.adjSupport_strongPow_eq_tupleTensorPow {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    (H : DirectedHypergraph k V) (n : ℕ) :
    (H.strongPow n).adjSupport = tupleTensorPow H.adjSupport n := by
  ext x
  exact H.mem_strongPow_adjSupport_iff hk

/-- The weight slice `[\Psi^{\otimes n}]_{p_1, ..., p_k}` of Remark 27 (L1628). -/
def weightSlice {k : ℕ} {V : Type*} (Ψ : Set (Fin k → V)) (u : Fin k → V → ℤ) (n : ℕ)
    (p : Fin k → ℤ) : Set (Fin k → Fin n → V) :=
  {x ∈ tupleTensorPow Ψ n | ∀ i : Fin k, ∑ j : Fin n, u i (x i j) = p i}

@[simp]
lemma mem_weightSlice_iff {k : ℕ} {V : Type*} {Ψ : Set (Fin k → V)} {u : Fin k → V → ℤ}
    {n : ℕ} {p : Fin k → ℤ} {x : Fin k → Fin n → V} :
    x ∈ weightSlice Ψ u n p ↔
      x ∈ tupleTensorPow Ψ n ∧ ∀ i : Fin k, ∑ j : Fin n, u i (x i j) = p i := by
  rfl

/-- Disjointness of `[\Psi^{\otimes n}]_p` across distinct weight profiles `p : Fin k → ℤ`
(Remark 27, L1631). -/
theorem pairwise_disjoint_weightSlice {k : ℕ} {V : Type*} (Ψ : Set (Fin k → V))
    (u : Fin k → V → ℤ) (n : ℕ) :
    Pairwise fun p q : Fin k → ℤ ↦ Disjoint (weightSlice Ψ u n p) (weightSlice Ψ u n q) := by
  intro p q hpq
  rw [Set.disjoint_left]
  rintro x ⟨-, hxp⟩ ⟨-, hxq⟩
  exact hpq (funext fun i ↦ (hxp i).symm.trans (hxq i))

/-- Partition `\Psi^{\otimes n} = \bigcup_p [\Psi^{\otimes n}]_p` (Remark 27, L1631). -/
theorem iUnion_weightSlice_eq {k : ℕ} {V : Type*} (Ψ : Set (Fin k → V))
    (u : Fin k → V → ℤ) (n : ℕ) :
    (⋃ p : Fin k → ℤ, weightSlice Ψ u n p) = tupleTensorPow Ψ n := by
  ext x
  simp only [Set.mem_iUnion, mem_weightSlice_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨fun i ↦ ∑ j : Fin n, u i (x i j), hx, fun _ ↦ rfl⟩⟩

/-- Equation (3) of Remark 27 (`\label{eq:Phi}`, L1635): for a combinatorial degeneration witness
`u` of `\Psi \unrhd \Phi`, `\Phi^{\otimes n}` is the union of `[\Psi^{\otimes n}]_p` over all
`p : Fin k → ℤ` with `\sum_i p_i = 0`. -/
theorem biUnion_zero_sum_weightSlice_eq {k : ℕ} {V : Type*} {Ψ Φ : Set (Fin k → V)}
    (hsub : Φ ⊆ Ψ) {u : Fin k → V → ℤ}
    (hpos : ∀ y ∈ Ψ \ Φ, 0 < ∑ i : Fin k, u i (y i))
    (hzero : ∀ y ∈ Φ, ∑ i : Fin k, u i (y i) = 0) (n : ℕ) :
    (⋃ (p : Fin k → ℤ) (_ : ∑ i : Fin k, p i = 0), weightSlice Ψ u n p) = tupleTensorPow Φ n := by
  ext x
  simp only [Set.mem_iUnion, mem_weightSlice_iff, mem_tupleTensorPow_iff]
  constructor
  · rintro ⟨p, hp0, hxΨ, hxp⟩ j
    have hnonneg : ∀ j' : Fin n, 0 ≤ ∑ i : Fin k, u i (x i j') := fun j' ↦ by
      by_cases hj' : (fun i ↦ x i j') ∈ Φ
      · exact (hzero _ hj').ge
      · exact (hpos _ ⟨hxΨ j', hj'⟩).le
    have hsum_zero : ∑ j' : Fin n, ∑ i : Fin k, u i (x i j') = 0 := by
      rw [Finset.sum_comm]
      simpa [hxp] using hp0
    have hj_zero : ∑ i : Fin k, u i (x i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnonneg j').mp hsum_zero j (Finset.mem_univ j)
    by_contra hjΦ
    exact (hpos _ ⟨hxΨ j, hjΦ⟩).ne' hj_zero
  · intro hxΦ
    refine ⟨fun i ↦ ∑ j : Fin n, u i (x i j), ?_, fun j ↦ hsub (hxΦ j), fun _ ↦ rfl⟩
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ hzero _ (hxΦ j)

/-- Vertex-level weight slice `\bigcap_{i=1}^k [S^n]^{(i)}_{p_i}` from Remark 27 (L1627, L1637). -/
def vertexWeightSlice {k : ℕ} {V : Type*} (S : Set V) (u : Fin k → V → ℤ) (n : ℕ)
    (p : Fin k → ℤ) : Set (Fin n → V) :=
  {x | (∀ j : Fin n, x j ∈ S) ∧ ∀ i : Fin k, ∑ j : Fin n, u i (x j) = p i}

@[simp]
lemma mem_vertexWeightSlice_iff {k : ℕ} {V : Type*} {S : Set V} {u : Fin k → V → ℤ}
    {n : ℕ} {p : Fin k → ℤ} {x : Fin n → V} :
    x ∈ vertexWeightSlice S u n p ↔
      (∀ j : Fin n, x j ∈ S) ∧ ∀ i : Fin k, ∑ j : Fin n, u i (x j) = p i := by
  rfl

/-- Remark 27 (L1637): when `u` witnesses `H.adjSupport \unrhd diagTuples k S` and `\sum_i p_i = 0`,
`[\Psi^{\otimes n}]_p` consists precisely of the diagonal `k`-tuples `(x, ..., x)` for
`x \in vertexWeightSlice S u n p`. -/
theorem weightSlice_adjSupport_eq_diagTuples {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    (H : DirectedHypergraph k V) {S : Set V} {u : Fin k → V → ℤ}
    (hpos : ∀ y ∈ H.adjSupport \ diagTuples k S, 0 < ∑ i : Fin k, u i (y i))
    (hzero : ∀ y ∈ diagTuples k S, ∑ i : Fin k, u i (y i) = 0)
    (n : ℕ) {p : Fin k → ℤ} (hp : ∑ i : Fin k, p i = 0) :
    weightSlice H.adjSupport u n p = diagTuples k (vertexWeightSlice S u n p) := by
  have hsub := diagTuples_subset_adjSupport H S
  have hbi := biUnion_zero_sum_weightSlice_eq hsub hpos hzero n
  ext e
  rw [mem_diagTuples_iff]
  constructor
  · intro he
    have heΦ : e ∈ tupleTensorPow (diagTuples k S) n := by
      rw [← hbi]
      exact Set.mem_iUnion₂.mpr ⟨p, hp, he⟩
    have i0 : Fin k := ⟨0, hk⟩
    refine ⟨e i0, ⟨fun j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · obtain ⟨s, hs, hje⟩ := mem_diagTuples_iff.mp (heΦ j)
      exact (congr_fun hje i0).symm ▸ hs
    · have heq : ∀ j : Fin n, e i j = e i0 j := fun j ↦ by
        obtain ⟨s, -, hje⟩ := mem_diagTuples_iff.mp (heΦ j)
        exact (congr_fun hje i).trans (congr_fun hje i0).symm
      simp_rw [← heq]
      exact he.2 i
    · ext i j
      obtain ⟨s, -, hje⟩ := mem_diagTuples_iff.mp (heΦ j)
      exact (congr_fun hje i).trans (congr_fun hje i0).symm
  · rintro ⟨x, ⟨hxS, hxp⟩, rfl⟩
    exact ⟨fun j ↦ hsub (mem_diagTuples_iff.mpr ⟨x j, hxS j, rfl⟩), hxp⟩

/-- Remark 27 (L1640): every zero-sum vertex weight slice is an independent set of
`H^{\boxtimes n}`, provided `H` has no constant loop `(s, ..., s)` on `S`. -/
theorem isIndepSet_vertexWeightSlice {k : ℕ} {V : Type*} (H : DirectedHypergraph k V)
    {S : Set V} (hloop : ∀ s ∈ S, (fun _ : Fin k ↦ s) ∉ H.edges) {u : Fin k → V → ℤ}
    (hpos : ∀ y ∈ H.adjSupport \ diagTuples k S, 0 < ∑ i : Fin k, u i (y i))
    (hzero : ∀ y ∈ diagTuples k S, ∑ i : Fin k, u i (y i) = 0)
    (n : ℕ) {p : Fin k → ℤ} (hp : ∑ i : Fin k, p i = 0) :
    (H.strongPow n).IsIndepSet (vertexWeightSlice S u n p) := by
  have hbi := biUnion_zero_sum_weightSlice_eq (diagTuples_subset_adjSupport H S) hpos hzero n
  rw [DirectedHypergraph.isIndepSet_iff]
  intro e he
  by_contra hall
  push Not at hall
  rw [DirectedHypergraph.mem_strongPow_edges_iff] at he
  have he_slice : e ∈ weightSlice H.adjSupport u n p := ⟨he.1, fun i ↦ (hall i).2 i⟩
  have heΦ : e ∈ tupleTensorPow (diagTuples k S) n := by
    rw [← hbi]
    exact Set.mem_iUnion₂.mpr ⟨p, hp, he_slice⟩
  obtain ⟨j₀, hj₀⟩ := he.2
  obtain ⟨s, hs, hs_eq⟩ := mem_diagTuples_iff.mp (heΦ j₀)
  exact hloop s hs (hs_eq ▸ hj₀)

/-! ### Type classes, uniform strings, central multinomials, and Theorem 23 -/

/-- Strings in `Fin n → V` supported on `S` with prescribed letter multiplicities `c : V → ℕ`. -/
def typeClass {V : Type*} [DecidableEq V] (S : Finset V) (c : V → ℕ) (n : ℕ) :
    Set (Fin n → V) :=
  {x | (∀ j : Fin n, x j ∈ S) ∧ ∀ s ∈ S,
    (Finset.univ.filter (fun j : Fin n ↦ x j = s)).card = c s}

/-- Uniform strings in `S^n` where every element of `S` appears `m` times (Theorem 23, L1207). -/
def uniformStrings {V : Type*} [DecidableEq V] (S : Finset V) (m n : ℕ) : Set (Fin n → V) :=
  typeClass S (fun _ ↦ m) n

private lemma typeClass_subset_vertexWeightSlice {k : ℕ} {V : Type*} [DecidableEq V]
    (S : Finset V) (u : Fin k → V → ℤ) (c : V → ℕ) (n : ℕ) :
    typeClass S c n ⊆
      vertexWeightSlice (S : Set V) u n (fun i ↦ ∑ s ∈ S, (c s : ℤ) * u i s) := by
  rintro x ⟨hxS, hxc⟩
  refine ⟨hxS, fun i ↦ ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := S) (fun j _ ↦ hxS j)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j = s), u i (x j) =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ x j = s), u i s :=
    Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr, Finset.sum_const, hxc s hs, nsmul_eq_mul]

/-- Every count-profile type class in `S^n` is an independent set of `H^{\boxtimes n}` under
`H.adjSupport \unrhd diagTuples k S`. -/
theorem isIndepSet_typeClass {k : ℕ} {V : Type*} [DecidableEq V] (H : DirectedHypergraph k V)
    {S : Finset V} (hloop : ∀ s ∈ S, (fun _ : Fin k ↦ s) ∉ H.edges)
    (hdeg : IsCombDegeneration H.adjSupport (diagTuples k (S : Set V)))
    (c : V → ℕ) (n : ℕ) :
    (H.strongPow n).IsIndepSet (typeClass S c n) := by
  obtain ⟨-, u, hpos, hzero⟩ := hdeg
  have hp : ∑ i : Fin k, ∑ s ∈ S, (c s : ℤ) * u i s = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [← Finset.mul_sum, hzero (fun _ ↦ s) (mem_diagTuples_iff.mpr ⟨s, hs, rfl⟩), mul_zero]
  exact (isIndepSet_vertexWeightSlice H hloop hpos hzero n hp).mono
    (typeClass_subset_vertexWeightSlice S u c n)

/-- Theorem 23 step (L1217): the uniform strings in `S^n` form an independent set of
`H^{\boxtimes n}`. -/
theorem isIndepSet_uniformStrings {k : ℕ} {V : Type*} [DecidableEq V] (H : DirectedHypergraph k V)
    {S : Finset V} (hloop : ∀ s ∈ S, (fun _ : Fin k ↦ s) ∉ H.edges)
    (hdeg : IsCombDegeneration H.adjSupport (diagTuples k (S : Set V))) (m n : ℕ) :
    (H.strongPow n).IsIndepSet (uniformStrings S m n) :=
  isIndepSet_typeClass H hloop hdeg (fun _ ↦ m) n

/-- Finite `Finset` carrier for `typeClass S c n` via `S` as a finite subtype. -/
noncomputable def typeClassFinset {V : Type*} [DecidableEq V] (S : Finset V) (c : V → ℕ)
    (n : ℕ) : Finset (Fin n → V) :=
  let emb : (Fin n → S) ↪ (Fin n → V) :=
    ⟨fun f j ↦ (f j).1, fun _ _ h ↦ funext fun j ↦ Subtype.ext (congr_fun h j)⟩
  (Finset.univ.map emb).filter fun x ↦
    ∀ s ∈ S, (Finset.univ.filter (fun j : Fin n ↦ x j = s)).card = c s

/-- Finite `Finset` carrier for `uniformStrings S m n`. -/
noncomputable def uniformStringsFinset {V : Type*} [DecidableEq V] (S : Finset V) (m n : ℕ) :
    Finset (Fin n → V) :=
  typeClassFinset S (fun _ ↦ m) n

@[simp]
lemma coe_typeClassFinset {V : Type*} [DecidableEq V] (S : Finset V) (c : V → ℕ) (n : ℕ) :
    (typeClassFinset S c n : Set (Fin n → V)) = typeClass S c n := by
  ext x
  simp only [typeClassFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
    true_and]
  change ((∃ a : Fin n → S, (fun j ↦ (a j).1) = x) ∧ _) ↔ ((∀ j, x j ∈ S) ∧ _)
  exact and_congr_left fun _ ↦
    ⟨fun ⟨f, hf⟩ j ↦ hf ▸ (f j).2, fun hx ↦ ⟨fun j ↦ ⟨x j, hx j⟩, rfl⟩⟩

@[simp]
lemma coe_uniformStringsFinset {V : Type*} [DecidableEq V] (S : Finset V) (m n : ℕ) :
    (uniformStringsFinset S m n : Set (Fin n → V)) = uniformStrings S m n :=
  coe_typeClassFinset S (fun _ ↦ m) n

/-- The cardinality of `typeClassFinset S c n` equals `Nat.multinomial S c` whenever
`∑ s ∈ S, c s = n`. -/
theorem card_typeClassFinset_eq_multinomial {V : Type*} [DecidableEq V] (S : Finset V)
    (c : V → ℕ) {n : ℕ} (hsum : ∑ s ∈ S, c s = n) :
    (typeClassFinset S c n).card = Nat.multinomial S c := by
  induction S using Finset.cons_induction generalizing n with
  | empty =>
    subst hsum
    rw [Finset.sum_empty, Nat.multinomial_empty]
    have hsub : (typeClassFinset (∅ : Finset V) c 0 : Set (Fin 0 → V)) = {Fin.elim0} := by
      rw [coe_typeClassFinset]
      ext x
      rw [Set.mem_singleton_iff]
      change ((∀ j : Fin 0, x j ∈ (∅ : Finset V)) ∧ _) ↔ x = Fin.elim0
      exact ⟨fun _ ↦ Subsingleton.elim x Fin.elim0,
        fun _ ↦ ⟨fun j ↦ Fin.elim0 j, fun _ hs ↦ False.elim (Finset.notMem_empty _ hs)⟩⟩
    exact Finset.card_eq_one.mpr ⟨Fin.elim0, Finset.coe_inj.mp (by simpa using hsub)⟩
  | cons a S ha ih =>
    rw [Finset.cons_eq_insert] at hsum ⊢
    rw [Finset.sum_insert ha] at hsum
    rw [Nat.multinomial_insert ha]
    set m := ∑ s ∈ S, c s
    have hcompl_card : ∀ A ∈ Finset.powersetCard (c a) (Finset.univ : Finset (Fin n)),
        Aᶜ.card = m := by
      intro A hA
      have hcardA := (Finset.mem_powersetCard.mp hA).2
      rw [Finset.card_compl, Fintype.card_fin, hcardA]
      omega
    have hequiv : {x // x ∈ typeClassFinset (insert a S) c n} ≃
        {A // A ∈ Finset.powersetCard (c a) (Finset.univ : Finset (Fin n))} ×
          {y // y ∈ typeClassFinset S c m} :=
      { toFun := fun ⟨x, hx⟩ ↦ by
          have hx' : x ∈ typeClass (insert a S) c n := by
            simpa only [← coe_typeClassFinset] using Finset.mem_coe.mpr hx
          let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ x j = a)
          have hA : A ∈ Finset.powersetCard (c a) Finset.univ :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx'.2 a (Finset.mem_insert_self a S)⟩
          let iso := Aᶜ.orderIsoOfFin (hcompl_card A hA)
          let y : Fin m → V := fun r ↦ x (iso r).1
          have hy : y ∈ typeClassFinset S c m := by
            rw [← Finset.mem_coe, coe_typeClassFinset]
            refine ⟨fun r ↦ ?_, fun s hs ↦ ?_⟩
            · have hne : x (iso r).1 ≠ a := by
                have hc := Finset.mem_compl.mp (iso r).2
                simpa [A] using hc
              exact Finset.mem_of_mem_insert_of_ne (hx'.1 (iso r).1) hne
            · have hs_ne : s ≠ a := fun h ↦ ha (h ▸ hs)
              have hcard_eq : (Finset.univ.filter (fun r : Fin m ↦ y r = s)).card =
                  (Finset.univ.filter (fun j : Fin n ↦ x j = s)).card :=
                Finset.card_bij (fun r _ ↦ (iso r).1)
                  (fun r hr ↦ Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
                  (fun _ _ _ _ h ↦ iso.injective (Subtype.ext h))
                  (fun j hj ↦ by
                    have hxj := (Finset.mem_filter.mp hj).2
                    have hjA : j ∈ Aᶜ := by
                      rw [Finset.mem_compl, Finset.mem_filter]
                      exact fun ⟨_, hja⟩ ↦ hs_ne (hxj.symm.trans hja)
                    exact ⟨iso.symm ⟨j, hjA⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [y, hxj]⟩, by simp⟩)
              exact hcard_eq.trans (hx'.2 s (Finset.mem_insert_of_mem hs))
          exact (⟨A, hA⟩, ⟨y, hy⟩)
        invFun := fun ⟨⟨A, hA⟩, ⟨y, hy⟩⟩ ↦ by
          let iso := Aᶜ.orderIsoOfFin (hcompl_card A hA)
          let x : Fin n → V := fun j ↦
            if hj : j ∈ A then a else y (iso.symm ⟨j, Finset.mem_compl.mpr hj⟩)
          have hy' : y ∈ typeClass S c m := by
            simpa only [← coe_typeClassFinset] using Finset.mem_coe.mpr hy
          have hx : x ∈ typeClassFinset (insert a S) c n := by
            rw [← Finset.mem_coe, coe_typeClassFinset]
            refine ⟨fun j ↦ ?_, fun s hs ↦ ?_⟩
            · dsimp only [x]
              split_ifs with hj
              · exact Finset.mem_insert_self a S
              · exact Finset.mem_insert_of_mem (hy'.1 _)
            · rcases Finset.mem_insert.mp hs with rfl | hsS
              · have hfilterA : Finset.univ.filter (fun j : Fin n ↦ x j = s) = A := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
                  split_ifs with hj
                  · simp [hj]
                  · simp only [hj, iff_false]
                    exact fun hya ↦ ha (hya ▸ hy'.1 _)
                rw [hfilterA]
                exact (Finset.mem_powersetCard.mp hA).2
              · have hs_ne : s ≠ a := fun h ↦ ha (h ▸ hsS)
                have hcard_eq : (Finset.univ.filter (fun j : Fin n ↦ x j = s)).card =
                    (Finset.univ.filter (fun r : Fin m ↦ y r = s)).card :=
                  (Finset.card_bij (fun r _ ↦ (iso r).1)
                    (fun r hr ↦ by
                      have hj : (iso r).1 ∉ A := Finset.mem_compl.mp (iso r).2
                      have hyr := (Finset.mem_filter.mp hr).2
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x, hj, hyr]⟩)
                    (fun _ _ _ _ h ↦ iso.injective (Subtype.ext h))
                    (fun j hj ↦ by
                      have hxj := (Finset.mem_filter.mp hj).2
                      dsimp only [x] at hxj
                      split_ifs at hxj with hjA
                      · exact False.elim (hs_ne hxj.symm)
                      · exact ⟨iso.symm ⟨j, Finset.mem_compl.mpr hjA⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩, by simp⟩)).symm
                exact hcard_eq.trans (hy'.2 s hsS)
          exact ⟨x, hx⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          ext j
          dsimp only
          split_ifs with hj
          · exact (Finset.mem_filter.mp hj).2.symm
          · simp
        right_inv := fun ⟨⟨A, hA⟩, ⟨y, hy⟩⟩ ↦ by
          have hy' : y ∈ typeClass S c m := by
            simpa only [← coe_typeClassFinset] using Finset.mem_coe.mpr hy
          let iso := Aᶜ.orderIsoOfFin (hcompl_card A hA)
          let x : Fin n → V := fun j ↦
            if hj : j ∈ A then a else y (iso.symm ⟨j, Finset.mem_compl.mpr hj⟩)
          let A' : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ x j = a)
          have hA_eq : A' = A := by
            ext j
            simp only [A', Finset.mem_filter, Finset.mem_univ, true_and, x]
            split_ifs with hj
            · simp [hj]
            · simp only [hj, iff_false]
              exact fun hya ↦ ha (hya ▸ hy'.1 _)
          refine Prod.ext (Subtype.ext hA_eq) (Subtype.ext ?_)
          funext r
          have hiso : ∀ (B : Finset (Fin n)) (_ : B = A) (hB : Bᶜ.card = m),
              (Bᶜ.orderIsoOfFin hB r).1 = (iso r).1 := by
            rintro B rfl hB
            rfl
          dsimp only
          rw [hiso A' hA_eq]
          have hj : (iso r).1 ∉ A := Finset.mem_compl.mp (iso r).2
          change (if hj' : (iso r).1 ∈ A then a else
            y (iso.symm ⟨(iso r).1, Finset.mem_compl.mpr hj'⟩)) = y r
          split_ifs
          exact congr_arg y (iso.symm_apply_apply r) }
    have hcard := Fintype.card_congr hequiv
    simp only [Fintype.card_coe, Fintype.card_prod, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] at hcard
    rw [hcard, ← hsum, ih rfl]

/-- Theorem 23 step (L1218-1219): there are `Nat.multinomial S (fun _ ↦ m)` uniform strings of
length `m * S.card` over `S`. -/
theorem card_uniformStringsFinset_eq_multinomial {V : Type*} [DecidableEq V] (S : Finset V)
    (m : ℕ) : (uniformStringsFinset S m (m * S.card)).card = Nat.multinomial S (fun _ ↦ m) :=
  card_typeClassFinset_eq_multinomial S (fun _ ↦ m) (by simp [Nat.mul_comm])

private lemma prod_factorial_const_le {V : Type*} (S : Finset V) (m : ℕ) :
    ∀ (D : ℕ) (c : V → ℕ), ∑ s ∈ S, c s = m * S.card → ∑ s ∈ S, (c s - m) = D →
      ∏ _s ∈ S, m.factorial ≤ ∏ s ∈ S, (c s).factorial := by
  classical
  intro D
  induction D with
  | zero =>
    intro c hsum hD
    have hle : ∀ s ∈ S, c s ≤ m := fun s hs ↦
      Nat.sub_eq_zero_iff_le.mp ((Finset.sum_eq_zero_iff.mp hD) s hs)
    have heq : ∀ s ∈ S, c s = m := by
      intro s hs
      by_contra hne
      have hlt : c s < m := lt_of_le_of_ne (hle s hs) hne
      have hsum_lt : ∑ t ∈ S, c t < ∑ _t ∈ S, m := Finset.sum_lt_sum hle ⟨s, hs, hlt⟩
      simp only [Finset.sum_const, smul_eq_mul, Nat.mul_comm S.card m] at hsum_lt
      omega
    exact le_of_eq (Finset.prod_congr rfl fun s hs ↦ by rw [heq s hs])
  | succ D ih =>
    intro c hsum hD
    have hex_gt : ∃ b ∈ S, m < c b := by
      by_contra hall
      push Not at hall
      have hz : ∑ s ∈ S, (c s - m) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ Nat.sub_eq_zero_iff_le.mpr (hall s hs)
      omega
    obtain ⟨b, hb, hcb⟩ := hex_gt
    have hex_lt : ∃ a ∈ S, c a < m := by
      by_contra hall
      push Not at hall
      have hsum_lt : ∑ _t ∈ S, m < ∑ t ∈ S, c t := Finset.sum_lt_sum hall ⟨b, hb, hcb⟩
      simp only [Finset.sum_const, smul_eq_mul, Nat.mul_comm S.card m] at hsum_lt
      omega
    obtain ⟨a, ha, hca⟩ := hex_lt
    have hab : a ≠ b := fun h ↦ by subst h; omega
    have ha_er : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    let c' : V → ℕ := Function.update (Function.update c a (c a + 1)) b (c b - 1)
    have hc'b : c' b = c b - 1 := by simp [c']
    have hc'a : c' a = c a + 1 := by simp [c', Function.update_of_ne hab]
    have hc'rest : ∀ s ∈ (S.erase b).erase a, c' s = c s := fun s hs ↦ by
      have h1 : s ≠ a := (Finset.mem_erase.mp hs).1
      have h2 : s ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      simp [c', Function.update_of_ne h1, Function.update_of_ne h2]
    have hsum' : ∑ s ∈ S, c' s = m * S.card := by
      have horig := hsum
      rw [← Finset.add_sum_erase S (fun s ↦ c s) hb,
        ← Finset.add_sum_erase (S.erase b) (fun s ↦ c s) ha_er] at horig
      rw [← Finset.add_sum_erase S (fun s ↦ c' s) hb,
        ← Finset.add_sum_erase (S.erase b) (fun s ↦ c' s) ha_er,
        Finset.sum_congr rfl fun s hs ↦ by rw [hc'rest s hs], hc'b, hc'a, ← horig]
      change c b - 1 + (c a + 1 + ∑ x ∈ (S.erase b).erase a, c x) =
        c b + (c a + ∑ x ∈ (S.erase b).erase a, c x)
      omega
    have hD' : ∑ s ∈ S, (c' s - m) = D := by
      have horig := hD
      rw [← Finset.add_sum_erase S (fun s ↦ c s - m) hb,
        ← Finset.add_sum_erase (S.erase b) (fun s ↦ c s - m) ha_er] at horig
      rw [← Finset.add_sum_erase S (fun s ↦ c' s - m) hb,
        ← Finset.add_sum_erase (S.erase b) (fun s ↦ c' s - m) ha_er,
        Finset.sum_congr rfl fun s hs ↦ by rw [hc'rest s hs], hc'b, hc'a]
      omega
    have hprod_le : ∏ s ∈ S, (c' s).factorial ≤ ∏ s ∈ S, (c s).factorial := by
      rw [← Finset.mul_prod_erase S (fun s ↦ (c' s).factorial) hb,
        ← Finset.mul_prod_erase (S.erase b) (fun s ↦ (c' s).factorial) ha_er,
        Finset.prod_congr rfl fun s hs ↦ by rw [hc'rest s hs], hc'b, hc'a,
        ← Finset.mul_prod_erase S (fun s ↦ (c s).factorial) hb,
        ← Finset.mul_prod_erase (S.erase b) (fun s ↦ (c s).factorial) ha_er]
      have hcb_eq : (c b).factorial = c b * (c b - 1).factorial := by
        have h1 : 1 ≤ c b := by omega
        conv_lhs => rw [← Nat.sub_add_cancel h1, Nat.factorial_succ]
        rw [Nat.sub_add_cancel h1]
      have hpair : (c b - 1).factorial * (c a + 1).factorial ≤
          (c b).factorial * (c a).factorial := by
        rw [Nat.factorial_succ (c a), hcb_eq]
        have hle : c a + 1 ≤ c b := by omega
        calc
          (c b - 1).factorial * ((c a + 1) * (c a).factorial)
            = (c a + 1) * ((c b - 1).factorial * (c a).factorial) := by ring
          _ ≤ c b * ((c b - 1).factorial * (c a).factorial) := Nat.mul_le_mul_right _ hle
          _ = c b * (c b - 1).factorial * (c a).factorial := by ring
      calc
        (c b - 1).factorial * ((c a + 1).factorial * ∏ x ∈ (S.erase b).erase a, (c x).factorial)
          = ((c b - 1).factorial * (c a + 1).factorial) *
              ∏ x ∈ (S.erase b).erase a, (c x).factorial := by ring
        _ ≤ ((c b).factorial * (c a).factorial) *
              ∏ x ∈ (S.erase b).erase a, (c x).factorial := Nat.mul_le_mul_right _ hpair
        _ = (c b).factorial * ((c a).factorial *
              ∏ x ∈ (S.erase b).erase a, (c x).factorial) := by ring
    exact (ih c' hsum' hD').trans hprod_le

/-- Central multinomial maximality (Theorem 23, L1220-1221): among count profiles `c` on `S`
summing to `m * S.card`, the balanced profile `fun _ ↦ m` maximizes `Nat.multinomial S c`. -/
theorem multinomial_le_central {V : Type*} (S : Finset V) (m : ℕ) {c : V → ℕ}
    (hsum : ∑ s ∈ S, c s = m * S.card) :
    Nat.multinomial S c ≤ Nat.multinomial S (fun _ ↦ m) := by
  have hprod := prod_factorial_const_le S m (∑ s ∈ S, (c s - m)) c hsum rfl
  have hpos : 0 < ∏ _s ∈ S, m.factorial := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos m
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc
    (∏ _s ∈ S, m.factorial) * Nat.multinomial S c
      ≤ (∏ s ∈ S, (c s).factorial) * Nat.multinomial S c := Nat.mul_le_mul_right _ hprod
    _ = (∑ s ∈ S, c s).factorial := Nat.multinomial_spec S c
    _ = (∑ _s ∈ S, m).factorial := by simp [hsum, Nat.mul_comm]
    _ = (∏ _s ∈ S, m.factorial) * Nat.multinomial S (fun _ ↦ m) :=
        (Nat.multinomial_spec S (fun _ ↦ m)).symm

private lemma card_piAntidiag_le {V : Type*} [DecidableEq V] (S : Finset V) (n : ℕ) :
    (Finset.piAntidiag S n).card ≤ (n + 1) ^ S.card := by
  let f : {c : V → ℕ // c ∈ Finset.piAntidiag S n} → (S → Fin (n + 1)) := fun ⟨c, hc⟩ s ↦
    ⟨c s.1, Nat.lt_succ_of_le <|
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) s.2).trans_eq (Finset.mem_piAntidiag.mp hc).1⟩
  have hinj : Function.Injective f := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hfg
    refine Subtype.ext (funext fun v ↦ ?_)
    by_cases hv : v ∈ S
    · exact congr_arg Fin.val (congr_fun hfg ⟨v, hv⟩)
    · have h1 : c₁ v = 0 := Decidable.byContradiction fun h ↦
        hv ((Finset.mem_piAntidiag.mp hc₁).2 v h)
      have h2 : c₂ v = 0 := Decidable.byContradiction fun h ↦
        hv ((Finset.mem_piAntidiag.mp hc₂).2 v h)
      exact h1.trans h2.symm
  simpa using Fintype.card_le_of_injective f hinj

/-- Central multinomial lower bound (Theorem 23, L1219-1220):
`S.card ^ (m * S.card) ≤ (m * S.card + 1) ^ S.card * Nat.multinomial S (fun _ ↦ m)`. -/
theorem pow_le_mul_central_multinomial {V : Type*} (S : Finset V) (m : ℕ) :
    S.card ^ (m * S.card) ≤ (m * S.card + 1) ^ S.card * Nat.multinomial S (fun _ ↦ m) := by
  classical
  set n := m * S.card
  calc
    S.card ^ n
      = (∑ _s ∈ S, (1 : ℕ)) ^ n := by simp
    _ = ∑ c ∈ Finset.piAntidiag S n, Nat.multinomial S c * ∏ _s ∈ S, 1 ^ c _s :=
        Finset.sum_pow_eq_sum_piAntidiag S (fun _ ↦ 1) n
    _ = ∑ c ∈ Finset.piAntidiag S n, Nat.multinomial S c := by simp
    _ ≤ ∑ _c ∈ Finset.piAntidiag S n, Nat.multinomial S (fun _ ↦ m) :=
        Finset.sum_le_sum fun c hc ↦ multinomial_le_central S m (Finset.mem_piAntidiag.mp hc).1
    _ = (Finset.piAntidiag S n).card * Nat.multinomial S (fun _ ↦ m) := by simp
    _ ≤ (n + 1) ^ S.card * Nat.multinomial S (fun _ ↦ m) :=
        Nat.mul_le_mul_right _ (card_piAntidiag_le S n)

/-- Remark 27 first bound in `ℕ` (`\label{eq:precise-lower}`, L1621-1623): for every `n : ℕ`,
`S.card ^ n ≤ (n + 1) ^ S.card * (H.strongPow n).indepNum`. -/
theorem pow_card_le_mul_indepNum_strongPow {k : ℕ} {V : Type*} [Finite V]
    (H : DirectedHypergraph k V) {S : Finset V} (hloop : ∀ s ∈ S, (fun _ : Fin k ↦ s) ∉ H.edges)
    (hdeg : IsCombDegeneration H.adjSupport (diagTuples k (S : Set V))) (n : ℕ) :
    S.card ^ n ≤ (n + 1) ^ S.card * (H.strongPow n).indepNum := by
  classical
  have hterm : ∀ c ∈ Finset.piAntidiag S n, Nat.multinomial S c ≤ (H.strongPow n).indepNum := by
    intro c hc
    rw [← card_typeClassFinset_eq_multinomial S c (Finset.mem_piAntidiag.mp hc).1]
    refine DirectedHypergraph.card_le_indepNum ?_
    rw [coe_typeClassFinset]
    exact isIndepSet_typeClass H hloop hdeg c n
  calc
    S.card ^ n
      = (∑ _s ∈ S, (1 : ℕ)) ^ n := by simp
    _ = ∑ c ∈ Finset.piAntidiag S n, Nat.multinomial S c * ∏ _s ∈ S, 1 ^ c _s :=
        Finset.sum_pow_eq_sum_piAntidiag S (fun _ ↦ 1) n
    _ = ∑ c ∈ Finset.piAntidiag S n, Nat.multinomial S c := by simp
    _ ≤ ∑ _c ∈ Finset.piAntidiag S n, (H.strongPow n).indepNum := Finset.sum_le_sum hterm
    _ = (Finset.piAntidiag S n).card * (H.strongPow n).indepNum := by simp
    _ ≤ (n + 1) ^ S.card * (H.strongPow n).indepNum :=
        Nat.mul_le_mul_right _ (card_piAntidiag_le S n)

/-- Remark 27 first bound in `ℝ` (`\label{eq:precise-lower}`, L1621-1623):
`|S|^n / (n + 1)^{|S|} ≤ \alpha(H^{\boxtimes n})` for every `n : ℕ`. -/
theorem indepNum_strongPow_ge_div_pow {k : ℕ} {V : Type*} [Finite V]
    (H : DirectedHypergraph k V) {S : Finset V} (hloop : ∀ s ∈ S, (fun _ : Fin k ↦ s) ∉ H.edges)
    (hdeg : IsCombDegeneration H.adjSupport (diagTuples k (S : Set V))) (n : ℕ) :
    (S.card : ℝ) ^ n / ((n : ℝ) + 1) ^ S.card ≤ ((H.strongPow n).indepNum : ℝ) := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ S.card := by positivity
  rw [div_le_iff₀ hpos, mul_comm]
  exact_mod_cast pow_card_le_mul_indepNum_strongPow H hloop hdeg n

/-- Remark 27 second bound (L1646-1650): there exists `C > 0` such that for all `n ≥ 1`,
`|S|^n / (C * n^{k - 1}) ≤ \alpha(H^{\boxtimes n})`. -/
theorem exists_pos_indepNum_strongPow_ge_div_rpow {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    (H : DirectedHypergraph k V) {S : Finset V} (hloop : ∀ s ∈ S, (fun _ : Fin k ↦ s) ∉ H.edges)
    (hdeg : IsCombDegeneration H.adjSupport (diagTuples k (S : Set V))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (S.card : ℝ) ^ n / (C * (n : ℝ) ^ (k - 1)) ≤ ((H.strongPow n).indepNum : ℝ) := by
  classical
  obtain ⟨-, u, hpos, hzero⟩ := hdeg
  let w : V × Fin k → ℕ := fun q ↦ (u q.2 q.1).natAbs
  let U : ℕ := (S ×ˢ (Finset.univ : Finset (Fin k))).sup w
  refine ⟨((2 * U + 1) ^ (k - 1) : ℝ), by positivity, fun n hn ↦ ?_⟩
  have hden_pos : (0 : ℝ) < ((2 * U + 1) ^ (k - 1) : ℝ) * (n : ℝ) ^ (k - 1) := by positivity
  rw [div_le_iff₀ hden_pos, mul_comm]
  suffices hnat : S.card ^ n ≤ ((2 * U + 1) * n) ^ (k - 1) * (H.strongPow n).indepNum by
    rw [Nat.mul_pow (2 * U + 1) n (k - 1)] at hnat
    exact_mod_cast hnat
  let emb : (Fin n → S) ↪ (Fin n → V) :=
    ⟨fun f j ↦ (f j).1, fun f g h ↦ funext fun j ↦ Subtype.ext (congr_fun h j)⟩
  let W : Finset (Fin n → V) := Finset.univ.map emb
  have hWcard : W.card = S.card ^ n := by simp [W]
  let prof : (Fin n → V) → (Fin (k - 1) → ℤ) := fun x r ↦
    ∑ j : Fin n, u ⟨r.1, by omega⟩ (x j)
  let M : ℕ := n * U
  let B : ℤ := (M : ℤ)
  let box : Finset (Fin (k - 1) → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-B) B
  have hmaps : ∀ x ∈ W, prof x ∈ box := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro r
    rcases Finset.mem_map.mp hx with ⟨f, -, rfl⟩
    rw [Finset.mem_Icc]
    let idx : Fin k := ⟨r.1, by omega⟩
    have hterm : ∀ j : Fin n,
        -(U : ℤ) ≤ u idx (f j).1 ∧ u idx (f j).1 ≤ (U : ℤ) := by
      intro j
      have hmem : ((f j).1, idx) ∈ S ×ˢ (Finset.univ : Finset (Fin k)) :=
        Finset.mem_product.mpr ⟨(f j).2, Finset.mem_univ idx⟩
      have hleU : (u idx (f j).1).natAbs ≤ U := Finset.le_sup (f := w) hmem
      dsimp only [U] at hleU ⊢
      exact ⟨by omega, by omega⟩
    refine ⟨?_, ?_⟩
    · calc
        -B = ∑ _j : Fin n, -(U : ℤ) := by simp [B, M]
        _ ≤ ∑ j : Fin n, u idx (f j).1 := Finset.sum_le_sum fun j _ ↦ (hterm j).1
    · calc
        ∑ j : Fin n, u idx (f j).1 ≤ ∑ _j : Fin n, (U : ℤ) :=
          Finset.sum_le_sum fun j _ ↦ (hterm j).2
        _ = B := by simp [B, M]
  have hbox_card : box.card ≤ ((2 * U + 1) * n) ^ (k - 1) := by
    rw [Fintype.card_piFinset_const]
    refine Nat.pow_le_pow_left ?_ (k - 1)
    rw [Int.card_Icc]
    have htoNat : (B + 1 - -B).toNat = 2 * M + 1 := by
      dsimp only [B]
      omega
    rw [htoNat]
    dsimp only [M]
    nlinarith
  have hk1 : k - 1 < k := by omega
  have hfiber_le : ∀ q ∈ box, (W.filter (fun x ↦ prof x = q)).card ≤ (H.strongPow n).indepNum := by
    intro q _
    let p : Fin k → ℤ := fun i ↦
      if hi : i.1 < k - 1 then q ⟨i.1, hi⟩ else -∑ r : Fin (k - 1), q r
    have hp_sum : ∑ i : Fin k, p i = 0 := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hsplit : ∑ i : Fin k, p i =
          (∑ r : Fin (k - 1), p ⟨r.1, by omega⟩) + p ⟨k - 1, hk1⟩ := by
        let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
        rfl
      rw [hsplit]
      have hinit : ∑ r : Fin (k - 1), p ⟨r.1, by omega⟩ = ∑ r : Fin (k - 1), q r :=
        Finset.sum_congr rfl fun r _ ↦ by simp [p, r.2]
      have hlast : p ⟨k - 1, hk1⟩ = -∑ r : Fin (k - 1), q r := by simp [p]
      rw [hinit, hlast, add_neg_cancel]
    refine DirectedHypergraph.card_le_indepNum
      ((isIndepSet_vertexWeightSlice H hloop hpos hzero n hp_sum).mono ?_)
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rcases Finset.mem_map.mp hx.1 with ⟨f, -, rfl⟩
    have hxS : ∀ j : Fin n, (emb f) j ∈ S := fun j ↦ (f j).2
    have hsum_all : ∑ i : Fin k, ∑ j : Fin n, u i ((emb f) j) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦
        hzero (fun _ ↦ (emb f) j) (mem_diagTuples_iff.mpr ⟨(emb f) j, hxS j, rfl⟩)
    refine ⟨hxS, fun i ↦ ?_⟩
    by_cases hi : i.1 < k - 1
    · simp only [p, hi, ↓reduceDIte, ← hx.2, prof]
    · have hi_eq : i = ⟨k - 1, hk1⟩ := by
        ext
        have hlt : i.1 < k := i.2
        change i.1 = k - 1
        omega
      subst hi_eq
      simp only [p, lt_irrefl, ↓reduceDIte]
      have hsplit : ∑ m : Fin k, ∑ j : Fin n, u m ((emb f) j) =
          (∑ r : Fin (k - 1), ∑ j : Fin n, u ⟨r.1, by omega⟩ ((emb f) j)) +
            ∑ j : Fin n, u ⟨k - 1, hk1⟩ ((emb f) j) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
        rfl
      have hinit : ∑ r : Fin (k - 1), ∑ j : Fin n, u ⟨r.1, by omega⟩ ((emb f) j) =
          ∑ r : Fin (k - 1), q r := by
        rw [← hx.2]
      linarith
  calc
    S.card ^ n = W.card := hWcard.symm
    _ = ∑ q ∈ box, (W.filter (fun x ↦ prof x = q)).card := Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _q ∈ box, (H.strongPow n).indepNum := Finset.sum_le_sum hfiber_le
    _ = box.card * (H.strongPow n).indepNum := by simp
    _ ≤ ((2 * U + 1) * n) ^ (k - 1) * (H.strongPow n).indepNum :=
        Nat.mul_le_mul_right _ hbox_card

/-- Theorem 23 / Theorem 5 (`\label{thm:combinatorial_degeneration}`,
`\label{thm:combinatorial_degeneration-intro}`, L467-477, L1201-1222): if
`H.adjSupport \unrhd diagTuples k S` and `H` has no constant loop on `S`, then
`\Theta(H) \ge |S|`. -/
theorem shannonCapacity_ge_of_combDegeneration {k : ℕ} {V : Type*} [Finite V]
    (H : DirectedHypergraph k V) {S : Finset V}
    (hloop : ∀ s ∈ S, (fun _ : Fin k ↦ s) ∉ H.edges)
    (hdeg : IsCombDegeneration H.adjSupport (diagTuples k (S : Set V))) :
    (S.card : ℝ) ≤ H.shannonCapacity := by
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.cast_zero]
    exact H.shannonCapacity_nonneg
  have hS_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have h1_indep : 1 ≤ H.indepNum := by
    have h1 := pow_card_le_mul_indepNum_strongPow H hloop hdeg 1
    rw [H.indepNum_strongPow_one, pow_one] at h1
    by_contra h0
    have hz : H.indepNum = 0 := by omega
    rw [hz, mul_zero] at h1
    omega
  have hθ_pos : 0 < H.shannonCapacity := by
    have hle := H.rpow_indepNum_strongPow_le_shannonCapacity (n := 1) le_rfl
    rw [H.indepNum_strongPow_one, Nat.cast_one, div_self one_ne_zero, Real.rpow_one] at hle
    have h1r : (1 : ℝ) ≤ (H.indepNum : ℝ) := Nat.one_le_cast.mpr h1_indep
    linarith
  have hlog_step : ∀ m : ℕ, 2 ≤ m →
      Real.log (S.card : ℝ) ≤ Real.log H.shannonCapacity + (4 * S.card : ℝ) / (m : ℝ) := by
    intro m hm
    let n : ℕ := m ^ 2 - 1
    have hn1 : 1 ≤ n := by
      have : 4 ≤ m ^ 2 := by nlinarith
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_add : (n : ℝ) + 1 = (m : ℝ) ^ 2 := by
      have h1 : 1 ≤ m ^ 2 := by nlinarith
      dsimp only [n]
      exact_mod_cast Nat.sub_add_cancel h1
    have hpow_le : (S.card : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ S.card * H.shannonCapacity ^ n := by
      have hind_r : (S.card : ℝ) ^ n ≤
          ((n : ℝ) + 1) ^ S.card * ((H.strongPow n).indepNum : ℝ) := by
        exact_mod_cast pow_card_le_mul_indepNum_strongPow H hloop hdeg n
      have hcap : ((H.strongPow n).indepNum : ℝ) ≤ H.shannonCapacity ^ n := by
        have hr := H.rpow_indepNum_strongPow_le_shannonCapacity hn1
        calc
          ((H.strongPow n).indepNum : ℝ)
            = (((H.strongPow n).indepNum : ℝ) ^ (1 / (n : ℝ))) ^ (n : ℝ) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hn_pos.ne',
                Real.rpow_one]
          _ ≤ H.shannonCapacity ^ (n : ℝ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hr hn_pos.le
          _ = H.shannonCapacity ^ n := Real.rpow_natCast H.shannonCapacity n
      exact hind_r.trans (mul_le_mul_of_nonneg_left hcap (by positivity))
    have hlog := Real.log_le_log (pow_pos hS_pos n) hpow_le
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos hθ_pos n).ne',
      Real.log_pow, Real.log_pow, hn_add, Real.log_pow] at hlog
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlog_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos hm_pos
      linarith
    have hn_ge : (m : ℝ) ^ 2 / 2 ≤ (n : ℝ) := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hSc : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hdiv : ((S.card : ℝ) * ((2 : ℕ) * Real.log (m : ℝ))) / (n : ℝ) ≤
        (4 * S.card : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hm_pos]
      have h1 : (S.card : ℝ) * ((2 : ℕ) * Real.log (m : ℝ)) * (m : ℝ) ≤
          2 * (S.card : ℝ) * (m : ℝ) ^ 2 := by
        push_cast
        nlinarith [mul_nonneg hSc hm_pos.le]
      have h2 : 2 * (S.card : ℝ) * (m : ℝ) ^ 2 ≤ (4 * S.card : ℝ) * (n : ℝ) := by
        nlinarith
      exact h1.trans h2
    have hdiv2 : Real.log (S.card : ℝ) ≤
        ((S.card : ℝ) * ((2 : ℕ) * Real.log (m : ℝ))) / (n : ℝ) +
          Real.log H.shannonCapacity := by
      rw [div_add' _ _ _ hn_pos.ne', le_div_iff₀ hn_pos]
      linarith
    linarith
  rw [← Real.log_le_log_iff hS_pos hθ_pos]
  by_contra hlt
  push Not at hlt
  set δ : ℝ := Real.log (S.card : ℝ) - Real.log H.shannonCapacity
  have hδ : 0 < δ := sub_pos.mpr hlt
  let m : ℕ := max 2 (Nat.floor ((4 * S.card : ℝ) / δ) + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_gt : (4 * S.card : ℝ) / δ < (m : ℝ) := by
    have hgt : (4 * S.card : ℝ) / δ < ((Nat.floor ((4 * S.card : ℝ) / δ) + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have hle_m : ((Nat.floor ((4 * S.card : ℝ) / δ) + 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_max_right 2 _)
    exact hgt.trans_le hle_m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfrac_lt : (4 * S.card : ℝ) / (m : ℝ) < δ :=
    (div_lt_iff₀ hm_pos).mpr ((div_lt_iff₀ hδ).mp hm_gt |>.trans_eq (mul_comm _ _))
  have hstep := hlog_step m hm2
  linarith

/-! ### Definition 24: `\beta(H)`, Shannon capacity bounds, and ILP formulation -/

/-- Definition 24 (`\label{def:beta}`, L1224-1227): `\beta(H)` is the maximum cardinality of a
finite subset `S \subseteq V` such that `H.adjSupport \unrhd diagTuples k S`. -/
noncomputable def combDegenNum {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) : ℕ :=
  sSup {s : ℕ | ∃ S : Finset V, S.card = s ∧
    IsCombDegeneration H.adjSupport (diagTuples k (S : Set V))}

lemma combDegenNum_def {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) :
    combDegenNum H = sSup {s : ℕ | ∃ S : Finset V, S.card = s ∧
      IsCombDegeneration H.adjSupport (diagTuples k (S : Set V))} := by
  rfl

/-- Every finite subset `S` witnessing `H.adjSupport \unrhd diagTuples k S` satisfies
`S.card ≤ combDegenNum H`. -/
theorem card_le_combDegenNum {k : ℕ} {V : Type*} [Finite V] {H : DirectedHypergraph k V}
    {S : Finset V} (hdeg : IsCombDegeneration H.adjSupport (diagTuples k (S : Set V))) :
    S.card ≤ combDegenNum H := by
  cases nonempty_fintype V
  exact le_csSup ⟨Fintype.card V, fun _ ⟨T, hcard, _⟩ ↦ hcard ▸ T.card_le_univ⟩ ⟨S, rfl, hdeg⟩

/-- `\beta(H) \le |V|` on every finite vertex type. -/
theorem combDegenNum_le_card {k : ℕ} {V : Type*} [Fintype V] (H : DirectedHypergraph k V) :
    combDegenNum H ≤ Fintype.card V := by
  rw [combDegenNum_def]
  by_cases hne : {s : ℕ | ∃ S : Finset V, S.card = s ∧
      IsCombDegeneration H.adjSupport (diagTuples k (S : Set V))}.Nonempty
  · exact csSup_le hne fun _ ⟨S, hcard, _⟩ ↦ hcard ▸ S.card_le_univ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- For `k ≥ 1`, `combDegenNum H` is attained by some `S : Finset V`. -/
theorem exists_isCombDegeneration_card_eq_combDegenNum {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    [Finite V] (H : DirectedHypergraph k V) :
    ∃ S : Finset V, S.card = combDegenNum H ∧
      IsCombDegeneration H.adjSupport (diagTuples k (S : Set V)) := by
  cases nonempty_fintype V
  have hempty : IsCombDegeneration H.adjSupport (diagTuples k ((∅ : Finset V) : Set V)) := by
    refine ⟨diagTuples_subset_adjSupport H _, fun _ _ ↦ 1, fun _ _ ↦ ?_, fun e he ↦ ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      omega
    · obtain ⟨_, hv, -⟩ := mem_diagTuples_iff.mp he
      simp at hv
  exact Nat.sSup_mem
    (s := {s : ℕ | ∃ S : Finset V, S.card = s ∧
      IsCombDegeneration H.adjSupport (diagTuples k (S : Set V))})
    ⟨0, ∅, Finset.card_empty, hempty⟩
    ⟨Fintype.card V, fun _ ⟨T, hcard, _⟩ ↦ hcard ▸ T.card_le_univ⟩

private lemma DirectedHypergraph.Iso.isCombDegeneration_map {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} (φ : G.Iso H) (S : Finset V₁)
    (hdeg : IsCombDegeneration G.adjSupport (diagTuples k (S : Set V₁))) :
    IsCombDegeneration H.adjSupport
      (diagTuples k ((S.map φ.toEquiv.toEmbedding : Finset V₂) : Set V₂)) := by
  obtain ⟨-, u, hpos, hzero⟩ := hdeg
  refine ⟨diagTuples_subset_adjSupport H _, fun i w ↦ u i (φ.toEquiv.symm w), ?_, ?_⟩
  · intro y ⟨hyH, hyΦ⟩
    have hyG : (φ.toEquiv.symm ∘ y) ∈ G.adjSupport := by
      rcases (DirectedHypergraph.mem_adjSupport_iff).mp hyH with he | ⟨w, rfl⟩
      · refine (DirectedHypergraph.mem_adjSupport_iff).mpr
          (Or.inl ((φ.mem_edges_iff _).mp ?_))
        convert he using 1
        ext i
        simp
      · exact (DirectedHypergraph.mem_adjSupport_iff).mpr (Or.inr ⟨φ.toEquiv.symm w, rfl⟩)
    have hyG_not : (φ.toEquiv.symm ∘ y) ∉ diagTuples k (S : Set V₁) := by
      intro hmem
      obtain ⟨s, hs, hsy⟩ := mem_diagTuples_iff.mp hmem
      refine hyΦ (mem_diagTuples_iff.mpr ⟨φ.toEquiv s, by simpa using hs, ?_⟩)
      ext i
      simpa using congr_arg φ.toEquiv (congr_fun hsy i)
    exact hpos (φ.toEquiv.symm ∘ y) ⟨hyG, hyG_not⟩
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_diagTuples_iff.mp hy
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hw
    rcases hw with ⟨s, hs, rfl⟩
    simpa using hzero (fun _ ↦ s) (mem_diagTuples_iff.mpr ⟨s, hs, rfl⟩)

/-- Isomorphic directed `k`-uniform hypergraphs have equal combinatorial degeneration numbers. -/
theorem DirectedHypergraph.Iso.combDegenNum_eq {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} (φ : G.Iso H) :
    combDegenNum G = combDegenNum H := by
  have hset : {s : ℕ | ∃ S : Finset V₁, S.card = s ∧
        IsCombDegeneration G.adjSupport (diagTuples k (S : Set V₁))} =
      {s : ℕ | ∃ T : Finset V₂, T.card = s ∧
        IsCombDegeneration H.adjSupport (diagTuples k (T : Set V₂))} := by
    ext s
    exact ⟨fun ⟨S, hcard, hS⟩ ↦ ⟨S.map φ.toEquiv.toEmbedding, by simpa using hcard,
        φ.isCombDegeneration_map S hS⟩,
      fun ⟨T, hcard, hT⟩ ↦ ⟨T.map φ.symm.toEquiv.toEmbedding, by simpa using hcard,
        φ.symm.isCombDegeneration_map T hT⟩⟩
  simp only [combDegenNum_def, hset]

/-- Definition 24 consequence (L1228): `\beta(H) \le \Theta(H)` for every finite loopless directed
`k`-uniform hypergraph (`k \ge 1`). -/
theorem combDegenNum_le_shannonCapacity {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    {H : DirectedHypergraph k V} (hloop : H.IsLoopless) :
    (combDegenNum H : ℝ) ≤ H.shannonCapacity := by
  obtain ⟨S, hcard, hdeg⟩ := exists_isCombDegeneration_card_eq_combDegenNum hk H
  rw [← hcard]
  exact shannonCapacity_ge_of_combDegeneration H (fun s _ ↦ hloop s) hdeg

/-- Higher-power lower bound `\beta(H^{\boxtimes n})^{1/n} \le \Theta(H)` for `k \ge 1`, `n \ge 1`,
and loopless `H` (used in Theorem 26). -/
theorem rpow_combDegenNum_strongPow_le_shannonCapacity {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    {H : DirectedHypergraph k V} (hloop : H.IsLoopless) {n : ℕ} (hn : 1 ≤ n) :
    (combDegenNum (H.strongPow n) : ℝ) ^ (1 / (n : ℝ)) ≤ H.shannonCapacity := by
  have hpow_cap : (H.strongPow n).shannonCapacity ≤ H.shannonCapacity ^ n := by
    rw [DirectedHypergraph.shannonCapacity_def]
    have : Nonempty {m : ℕ // 1 ≤ m} := ⟨⟨1, le_rfl⟩⟩
    refine ciSup_le fun ⟨m, hm⟩ ↦ ?_
    have hiso := (H.strongPowMulIso hk n m).indepNum_eq
    have hmn : 1 ≤ m * n := Nat.mul_le_mul hm hn
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hiso]
    calc
      ((H.strongPow (m * n)).indepNum : ℝ) ^ (1 / (m : ℝ))
        = (((H.strongPow (m * n)).indepNum : ℝ) ^ (1 / ((m * n : ℕ) : ℝ))) ^ n := by
          rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul]
          congr 1
          field_simp
      _ ≤ H.shannonCapacity ^ n :=
          pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (H.rpow_indepNum_strongPow_le_shannonCapacity hmn) n
  have hbeta := combDegenNum_le_shannonCapacity hk (hloop.strongPow n)
  have hle : (combDegenNum (H.strongPow n) : ℝ) ≤ H.shannonCapacity ^ n := hbeta.trans hpow_cap
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    (combDegenNum (H.strongPow n) : ℝ) ^ (1 / (n : ℝ))
      ≤ (H.shannonCapacity ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
    _ = H.shannonCapacity := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul H.shannonCapacity_nonneg,
          mul_one_div_cancel hn_pos.ne', Real.rpow_one]

/-- Feasibility predicate for the integer linear program (`\label{pro:combinatorial_degeration}`,
L1234-1243) computing `\beta(H)`. -/
def IsCombDegenILPFeasible {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) (M : ℕ)
    (t : V → ℕ) (u : Fin k → V → ℤ) : Prop :=
  (∀ v : V, t v ≤ 1) ∧
  (∀ e ∈ H.edges, 1 ≤ ∑ i : Fin k, u i (e i)) ∧
  ∀ v : V, 1 - (t v : ℤ) ≤ ∑ i : Fin k, u i v ∧
    ∑ i : Fin k, u i v ≤ (M : ℤ) * (1 - (t v : ℤ))

/-- Any feasible solution `(t, u)` of the ILP (`\label{pro:combinatorial_degeration}`, L1269) yields
a combinatorial degeneration on `{v | t v = 1}` and has objective `∑ v, t v ≤ combDegenNum H`. -/
theorem sum_le_combDegenNum_of_ilpFeasible {k : ℕ} {V : Type*} [Fintype V]
    {H : DirectedHypergraph k V} {M : ℕ} {t : V → ℕ} {u : Fin k → V → ℤ}
    (hfeas : IsCombDegenILPFeasible H M t u) :
    ∑ v : V, t v ≤ combDegenNum H := by
  classical
  obtain ⟨ht01, hedges, hdiag⟩ := hfeas
  let S : Finset V := Finset.univ.filter fun v ↦ t v = 1
  have hsum_eq : ∑ v : V, t v = S.card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv := ht01 v
    split_ifs with h1 <;> omega
  rw [hsum_eq]
  refine card_le_combDegenNum ⟨diagTuples_subset_adjSupport H _, u, ?_, ?_⟩
  · rintro e ⟨heΨ, heΦ⟩
    rcases (DirectedHypergraph.mem_adjSupport_iff).mp heΨ with heE | ⟨v, rfl⟩
    · have h1 := hedges e heE
      omega
    · have hvS : v ∉ S := fun hv ↦ heΦ (mem_diagTuples_iff.mpr ⟨v, hv, rfl⟩)
      have htv0 : t v = 0 := by
        have hv1 : t v ≠ 1 := by simpa [S] using hvS
        have hvle := ht01 v
        omega
      have h1 := (hdiag v).1
      rw [htv0] at h1
      dsimp only
      omega
  · intro e he
    obtain ⟨v, hvS, rfl⟩ := mem_diagTuples_iff.mp he
    have htv1 : t v = 1 := (Finset.mem_filter.mp hvS).2
    have h1 := (hdiag v).1
    have h2 := (hdiag v).2
    rw [htv1] at h1 h2
    dsimp only
    omega

/-- Integer Linear Program characterization (`\label{pro:combinatorial_degeration}`, L1234-1270):
for every finite loopless directed `k`-uniform hypergraph (`k \ge 1`), there exists `M₀ : ℕ` such
that for every `M \ge M₀`, `\beta(H)` equals the maximum objective value of the ILP. -/
theorem exists_combDegenNum_eq_sSup_ilp {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {H : DirectedHypergraph k V} (hloop : H.IsLoopless) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      combDegenNum H = sSup {val : ℕ | ∃ (t : V → ℕ) (u : Fin k → V → ℤ),
        IsCombDegenILPFeasible H M t u ∧ ∑ v : V, t v = val} ∧
      ∃ (t : V → ℕ) (u : Fin k → V → ℤ),
        IsCombDegenILPFeasible H M t u ∧ ∑ v : V, t v = combDegenNum H := by
  classical
  obtain ⟨S, hScard, -, u, hpos, hzero⟩ := exists_isCombDegeneration_card_eq_combDegenNum hk H
  let M₀ : ℕ := Finset.univ.sup fun v : V ↦ (∑ i : Fin k, u i v).toNat
  refine ⟨M₀, fun M hM ↦ ?_⟩
  let t : V → ℕ := fun v ↦ if v ∈ S then 1 else 0
  have hsum : ∑ v : V, t v = combDegenNum H := by
    simpa [t, Finset.sum_boole] using hScard
  have hfeas : IsCombDegenILPFeasible H M t u := by
    refine ⟨fun v ↦ by dsimp only [t]; split_ifs <;> omega, fun e he ↦ ?_, fun v ↦ ?_⟩
    · have he_not : e ∉ diagTuples k (S : Set V) := by
        intro hmem
        obtain ⟨s, -, rfl⟩ := mem_diagTuples_iff.mp hmem
        exact hloop s he
      have hgt := hpos e ⟨(DirectedHypergraph.mem_adjSupport_iff).mpr (Or.inl he), he_not⟩
      omega
    · dsimp only [t]
      split_ifs with hv
      · have hz : ∑ i : Fin k, u i v = 0 :=
          hzero (fun _ ↦ v) (mem_diagTuples_iff.mpr ⟨v, hv, rfl⟩)
        simp [hz]
      · have hv_not : (fun _ : Fin k ↦ v) ∉ diagTuples k (S : Set V) := by
          rw [const_mem_diagTuples_iff hk]
          exact hv
        have hgt : 0 < ∑ i : Fin k, u i v := hpos (fun _ ↦ v)
          ⟨(DirectedHypergraph.mem_adjSupport_iff).mpr (Or.inr ⟨v, rfl⟩), hv_not⟩
        have hle_M₀ : (∑ i : Fin k, u i v).toNat ≤ M₀ :=
          Finset.le_sup (f := fun w : V ↦ (∑ i : Fin k, u i w).toNat) (Finset.mem_univ v)
        simp only [Nat.cast_zero, sub_zero, mul_one]
        omega
  refine ⟨le_antisymm ?_ ?_, t, u, hfeas, hsum⟩
  · exact le_csSup ⟨combDegenNum H, fun _ ⟨t', u', hf', hval⟩ ↦
      hval ▸ sum_le_combDegenNum_of_ilpFeasible hf'⟩ ⟨t, u, hfeas, hsum⟩
  · exact csSup_le ⟨combDegenNum H, t, u, hfeas, hsum⟩ fun _ ⟨t', u', hf', hval⟩ ↦
      hval ▸ sum_le_combDegenNum_of_ilpFeasible hf'

/-- Counterexample showing `DirectedHypergraph.IsLoopless` cannot be omitted from Theorem 23,
`combDegenNum_le_shannonCapacity`, or `exists_combDegenNum_eq_sSup_ilp`: on `Fin 1` with the single
constant hyperedge `(0, 0, 0)`, `\Psi = \Phi = {(0, 0, 0)}` satisfies `\Psi \unrhd \Phi` and
`\beta(H) = 1`, whereas `\Theta(H) = 0` and every ILP-feasible solution has objective `0`. -/
theorem exists_counterexample_of_not_isLoopless :
    ∃ (H : DirectedHypergraph 3 (Fin 1)) (S : Finset (Fin 1)),
      ¬ H.IsLoopless ∧
      IsCombDegeneration H.adjSupport (diagTuples 3 (S : Set (Fin 1))) ∧
      H.shannonCapacity = 0 ∧
      ¬ ((S.card : ℝ) ≤ H.shannonCapacity) ∧
      combDegenNum H = 1 ∧
      ¬ ((combDegenNum H : ℝ) ≤ H.shannonCapacity) ∧
      ∀ (M : ℕ) (t : Fin 1 → ℕ) (u : Fin 3 → Fin 1 → ℤ),
        IsCombDegenILPFeasible H M t u → ∑ v : Fin 1, t v = 0 := by
  let H : DirectedHypergraph 3 (Fin 1) := ⟨Set.univ⟩
  let S : Finset (Fin 1) := Finset.univ
  have hdiag : diagTuples 3 (S : Set (Fin 1)) = Set.univ := by
    ext e
    simp only [mem_diagTuples_iff, S, Finset.coe_univ, Set.mem_univ, true_and, iff_true]
    exact ⟨(0 : Fin 1), funext fun i ↦ Subsingleton.elim (e i) (0 : Fin 1)⟩
  have hsupp : H.adjSupport = Set.univ := by
    ext e
    simp [H]
  have hdeg : IsCombDegeneration H.adjSupport (diagTuples 3 (S : Set (Fin 1))) := by
    rw [hsupp, hdiag]
    exact IsCombDegeneration.refl Set.univ
  have hind0 : ∀ n : ℕ, 1 ≤ n → (H.strongPow n).indepNum = 0 := by
    intro n hn
    obtain ⟨T, hTcard, hT⟩ := (H.strongPow n).exists_isIndepSet_card_eq_indepNum (by decide)
    rw [← hTcard, Finset.card_eq_zero]
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hedge : (fun _ : Fin 3 ↦ x) ∈ (H.strongPow n).edges :=
      DirectedHypergraph.mem_strongPow_edges_iff.mpr
        ⟨fun _ ↦ DirectedHypergraph.mem_adjSupport_iff.mpr (Or.inl trivial), ⟨0, hn⟩, trivial⟩
    obtain ⟨_, hi⟩ := DirectedHypergraph.isIndepSet_iff.mp hT (fun _ ↦ x) hedge
    exact hi hx
  have hcap : H.shannonCapacity = 0 := by
    refine le_antisymm ?_ H.shannonCapacity_nonneg
    rw [DirectedHypergraph.shannonCapacity_def]
    refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
    have hn0 : (1 : ℝ) / (n : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [hind0 n hn, Nat.cast_zero, Real.zero_rpow hn0]
  have hbeta : combDegenNum H = 1 :=
    le_antisymm (by simpa using combDegenNum_le_card H)
      (by simpa [S] using card_le_combDegenNum hdeg)
  refine ⟨H, S, fun h ↦ h 0 trivial, hdeg, hcap, by simp [S, hcap], hbeta, by simp [hbeta, hcap],
    fun M t u ⟨ht01, hedges, hdiag0⟩ ↦ ?_⟩
  have h1 : 1 ≤ ∑ i : Fin 3, u i 0 := hedges (fun _ ↦ 0) trivial
  have h2 := (hdiag0 0).2
  have ht := ht01 0
  have ht0 : t 0 = 0 := by
    by_contra hne0
    have ht1 : t 0 = 1 := by omega
    rw [ht1] at h2
    omega
  simp [ht0]

end Papers.arxiv_2111_08262
