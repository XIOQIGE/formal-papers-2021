module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Takeuchi, Yasuhiro Takahashi, Tomoyuki
   Morimae, Seiichiro Tani, "Divide-and-conquer verification method for noisy intermediate-scale
   quantum computation", arXiv:2109.14928, https://arxiv.org/abs/2109.14928, DOI:
   https://doi.org/10.22331/q-2022-07-07-758. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Quantum States and Generalized Stabilizer Operators

Formalizes Section II (`\label{II}`, Definitions `\ref{sparse}` and `\ref{sparse2}`) and
Section III.A (`\label{IIIA}`, Eq. `(\ref{sampling1})`) of Takeuchi, Takahashi, Morimae, and Tani,
*Divide-and-conquer verification method for noisy intermediate-scale quantum computation*
(`arXiv:2109.14928`).

## Main definitions

* `edgeCut`, `IsSparseChipFamily`, `linearChipGraph`: sparse quantum computing chips
  (Definition `\ref{sparse}`) and the 1D linear chain example.
* `czGate`, `singleQubitAndCZGateSet`, `isCrossCZ`, `czCutCount`, `circuitDenseness`:
  the universal gate set `{single-qubit gates, CZ}`, cut count `CUT(A:B)`, and denseness
  of pure states (Definition `\ref{sparse2}`).
* `ChipLayer`, `flattenLayers`: depth-`d` circuits implemented on a chip connectivity graph.
* `allZeroKet`, `targetState`, `pureStateFidelity`, `pauliZOn`, `pauliZProd`,
  `genStabilizer`, `genStabilizerProd`: target pure state `|ψ_t⟩ = U|0^n⟩`, fidelity
  `⟨ψ_t|ρ|ψ_t⟩`, and generalized stabilizer operators `g_i = U Z_i U†`, `s_k = ∏_i g_i^{k_i}`.

## Main results

* `isSparseChipFamily_linearChipGraph`: the 1D chain chip is sparse.
* `czCutCount_flattenLayers_le`: a `d`-depth circuit on a chip graph `G` has
  `CUT(A:B) ≤ d * edgeCut G A`, so its denseness on a sparse chip is `O(d)`.
* `genStabilizer_eval_targetState`, `genStabilizer_comm`: `g_i |ψ_t⟩ = |ψ_t⟩` and
  pairwise commutativity of generalized stabilizers.
* `pureState_targetState_eq_prod`, `pureState_targetState_eq_sum`:
  `|ψ_t⟩⟨ψ_t| = ∏_i (I + g_i) / 2 = (1 / 2^n) ∑_k s_k`.
* `fidelity_eq_avg_re_trace_genStabilizerProd`: Eq. `(\ref{sampling1})`,
  `⟨ψ_t|ρ|ψ_t⟩ = (1 / 2^n) ∑_k Re[Tr(ρ s_k)]`.
-/

public section

namespace Papers.arxiv_2109_14928

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

/-! ### Section II: Sparse quantum computing chips (Definition 1) -/

/-- Number of edges of a qubit connectivity graph `G` crossing the cut `(A, Aᶜ)`. -/
noncomputable def edgeCut {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (@Finset.filter (Fin n × Fin n) (fun p ↦ G.Adj p.1 p.2)
    (fun _ ↦ Classical.propDecidable _) (A ×ˢ Aᶜ)).card

theorem edgeCut_compl {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    edgeCut G Aᶜ = edgeCut G A := by
  simp only [edgeCut, compl_compl]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_compl] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p₁ _ p₂ _ h
    cases p₁
    cases p₂
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro p hp
    simp only [mem_filter, mem_product, mem_compl] at hp ⊢
    exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩

/-- A family of `n`-qubit quantum computing chips `C n` is **sparse** (Definition `\ref{sparse}`)
if for all sufficiently large `n`, `C n` can be partitioned into two subgraphs each having
`Θ(n)` vertices (specifically at least `c * n` vertices for a fixed `c > 0`) by removing at most
a constant number `K` of edges. -/
def IsSparseChipFamily (C : (n : ℕ) → SimpleGraph (Fin n)) : Prop :=
  ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∃ A : Finset (Fin n),
      c * (n : ℝ) ≤ (A.card : ℝ) ∧
      c * (n : ℝ) ≤ ((n - A.card : ℕ) : ℝ) ∧
      edgeCut (C n) A ≤ K

/-- The one-dimensional linear chain chip on `n` qubits: qubits `i` and `j` are connected
iff `|i - j| = 1`. -/
def linearChipGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

/-- On the 1D chain chip, any prefix cut `{i | i < m}` crosses at most one edge. -/
theorem edgeCut_linearChipGraph_prefix_le_one (n m : ℕ) :
    edgeCut (linearChipGraph n) (univ.filter (fun i : Fin n ↦ i.val < m)) ≤ 1 := by
  classical
  rw [edgeCut, Finset.card_le_one_iff]
  intro p q hp hq
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_filter,
    Finset.mem_filter] at hp hq
  have hp1 : p.1.val < m := hp.1.1.2
  have hp2 : m ≤ p.2.val := Nat.le_of_not_lt (fun h ↦ hp.1.2 ⟨mem_univ _, h⟩)
  have hq1 : q.1.val < m := hq.1.1.2
  have hq2 : m ≤ q.2.val := Nat.le_of_not_lt (fun h ↦ hq.1.2 ⟨mem_univ _, h⟩)
  have hadjp : p.1.val + 1 = p.2.val ∨ p.2.val + 1 = p.1.val := hp.2
  have hadjq : q.1.val + 1 = q.2.val ∨ q.2.val + 1 = q.1.val := hq.2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The 1D chain chip is a sparse quantum computing chip (`main.tex:147-148`). -/
theorem isSparseChipFamily_linearChipGraph : IsSparseChipFamily linearChipGraph := by
  refine ⟨1, 1 / 3, by norm_num, 2, fun n hn ↦ ?_⟩
  let m := n / 2
  let A : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.val < m)
  have hcard : A.card = m := by
    have hbij : A.card = (univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro a _ b _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _
        exact ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩
    simpa [Fintype.card_fin] using hbij
  refine ⟨A, ?_, ?_, edgeCut_linearChipGraph_prefix_le_one n m⟩
  · rw [hcard]
    have hm2 : n ≤ 3 * m := by omega
    have hcast : (n : ℝ) ≤ (3 * m : ℕ) := by exact_mod_cast hm2
    push_cast at hcast
    linarith
  · rw [hcard]
    have hsub : n ≤ 3 * (n - m) := by omega
    have hcast : (n : ℝ) ≤ (3 * (n - m) : ℕ) := by exact_mod_cast hsub
    push_cast at hcast
    linarith

/-! ### Section II: Gate set, `CUT(A:B)`, denseness, and shallow chip circuits (Definition 2) -/

/-- The controlled-`Z` two-qubit gate `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ Z`. -/
noncomputable def czGate : Gate 2 :=
  Gate.controlled Gate.pauliZ

/-- Matrix entries of `czGate`: diagonal with `-1` on `|11⟩` and `+1` on the other three basis
states. -/
theorem czGate_apply (y x : Fin 2 → Bool) :
    (czGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then -1 else 1) else 0 := by
  rw [czGate, Gate.controlled_apply]
  by_cases h0 : y 0 = x 0
  · simp only [h0, ↓reduceIte]
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      by_cases h1 : y 1 = x 1
      · have hyx : y = x := by
          funext i
          fin_cases i
          · exact h0
          · exact h1
        simp [hyx]
      · have hyx : y ≠ x := fun h ↦ h1 (congrFun h 1)
        simp [h1, hyx]
    · simp only [↓reduceIte, Bool.true_and, Gate.pauliZ_apply]
      by_cases h1 : y 1 = x 1
      · have hyx : y = x := by
          funext i
          fin_cases i
          · exact h0
          · exact h1
        simp [hyx]
      · have hyx : y ≠ x := fun h ↦ h1 (congrFun h 1)
        simp [h1, hyx]
  · have hyx : y ≠ x := fun h ↦ h0 (congrFun h 0)
    simp [h0, hyx]

/-- The universal gate set of Definition `\ref{sparse2}`: all single-qubit gates and `CZ`. -/
def singleQubitAndCZGateSet : Set (Σ k, Gate k) :=
  { g | g.1 = 1 ∨ g = ⟨2, czGate⟩ }

theorem mem_singleQubitAndCZGateSet_iff (g : Σ k, Gate k) :
    g ∈ singleQubitAndCZGateSet ↔ g.1 = 1 ∨ g = ⟨2, czGate⟩ := by
  unfold singleQubitAndCZGateSet
  rfl

/-- Predicate asserting that a placed gate `g` is a `CZ` gate acting across the bipartition
`(A, Aᶜ)`. -/
def isCrossCZ {n : ℕ} (A : Finset (Fin n)) (g : PlacedGate n) : Prop :=
  (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, czGate⟩ ∧
    ∃ i j : Fin g.arity, g.wires i ∈ A ∧ g.wires j ∉ A

theorem isCrossCZ_iff {n : ℕ} (A : Finset (Fin n)) (g : PlacedGate n) :
    isCrossCZ A g ↔
      (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, czGate⟩ ∧
        ∃ i j : Fin g.arity, g.wires i ∈ A ∧ g.wires j ∉ A := by
  unfold isCrossCZ
  rfl

/-- `CUT(A:B)`: the number of `CZ` gates in `C` acting across `A` and `Aᶜ`
(Definition `\ref{sparse2}`). -/
noncomputable def czCutCount {n : ℕ} (C : Circuit n) (A : Finset (Fin n)) : ℕ := by
  classical
  exact (C.filter (fun g ↦ decide (isCrossCZ A g))).length

@[simp]
theorem czCutCount_nil {n : ℕ} (A : Finset (Fin n)) :
    czCutCount ([] : Circuit n) A = 0 := by
  classical
  simp [czCutCount]

theorem czCutCount_cons {n : ℕ} (g : PlacedGate n) (C : Circuit n) (A : Finset (Fin n)) :
    czCutCount (g :: C) A =
      (by classical exact if isCrossCZ A g then 1 else 0) + czCutCount C A := by
  classical
  unfold czCutCount
  by_cases h : isCrossCZ A g
  · simp [h, Nat.add_comm]
  · simp [h]

theorem czCutCount_append {n : ℕ} (C₁ C₂ : Circuit n) (A : Finset (Fin n)) :
    czCutCount (C₁ ++ C₂) A = czCutCount C₁ A + czCutCount C₂ A := by
  classical
  simp [czCutCount, List.filter_append]

theorem czCutCount_compl {n : ℕ} (C : Circuit n) (A : Finset (Fin n)) :
    czCutCount C Aᶜ = czCutCount C A := by
  classical
  have hiff : ∀ g : PlacedGate n, isCrossCZ Aᶜ g ↔ isCrossCZ A g := fun g ↦ by
    constructor
    · rintro ⟨hg, i, j, hi, hj⟩
      simp only [mem_compl] at hi hj
      exact ⟨hg, j, i, by simpa using hj, hi⟩
    · rintro ⟨hg, i, j, hi, hj⟩
      exact ⟨hg, j, i, mem_compl.mpr hj, by simp [hi]⟩
  unfold czCutCount
  congr 1
  refine List.filter_congr fun g _ ↦ ?_
  simp [hiff g]

/-- The set of `c`-balanced partitions `A ⊆ Fin n` with `|A| ≥ c n` and `|Aᶜ| ≥ c n`. -/
def balancedPartitions (n : ℕ) (c : ℝ) : Set (Finset (Fin n)) :=
  { A | c * (n : ℝ) ≤ (A.card : ℝ) ∧ c * (n : ℝ) ≤ ((n - A.card : ℕ) : ℝ) }

/-- The **denseness** of a circuit `C` with respect to `c`-balanced partitions
(Definition `\ref{sparse2}`): the minimum of `CUT(A:Aᶜ)` over all `A ∈ balancedPartitions n c`. -/
noncomputable def circuitDenseness {n : ℕ} (C : Circuit n) (c : ℝ) : ℕ :=
  sInf (czCutCount C '' balancedPartitions n c)

theorem circuitDenseness_le_of_balanced {n : ℕ} (C : Circuit n) {c : ℝ}
    {A : Finset (Fin n)} (hA : A ∈ balancedPartitions n c) :
    circuitDenseness C c ≤ czCutCount C A :=
  Nat.sInf_le ⟨A, hA, rfl⟩

theorem exists_partition_czCutCount_eq_circuitDenseness {n : ℕ} (C : Circuit n) {c : ℝ}
    (hne : (balancedPartitions n c).Nonempty) :
    ∃ A ∈ balancedPartitions n c, czCutCount C A = circuitDenseness C c := by
  obtain ⟨A, hA⟩ := hne
  have hmem : circuitDenseness C c ∈ czCutCount C '' balancedPartitions n c :=
    Nat.sInf_mem ⟨czCutCount C A, A, hA, rfl⟩
  exact hmem

/-- A single parallel layer of gates executed on a quantum computing chip `G`: all gates belong to
`{single-qubit gates, CZ}`, their wire supports are pairwise disjoint, and every two-qubit gate
acts along an edge of `G`. -/
structure ChipLayer {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- The list of gates executed in parallel during this time step. -/
  gates : Circuit n
  /-- All gates are chosen from `{single-qubit gates, CZ}`. -/
  isOver : gates.IsOver singleQubitAndCZGateSet
  /-- Distinct gates in the layer act on disjoint qubits. -/
  disjoint_wires : gates.Pairwise fun g₁ g₂ ↦
    ∀ (i₁ : Fin g₁.arity) (i₂ : Fin g₂.arity), g₁.wires i₁ ≠ g₂.wires i₂
  /-- Every two-qubit gate acts along an edge of `G`. -/
  respects_graph : ∀ g ∈ gates, ∀ (i j : Fin g.arity), i ≠ j → G.Adj (g.wires i) (g.wires j)

/-- Flattening a sequence of `d` parallel chip layers into a quantum circuit. -/
def flattenLayers {n : ℕ} {G : SimpleGraph (Fin n)} (L : List (ChipLayer G)) : Circuit n :=
  L.flatMap ChipLayer.gates

theorem flattenLayers_isOver {n : ℕ} {G : SimpleGraph (Fin n)} (L : List (ChipLayer G)) :
    (flattenLayers L).IsOver singleQubitAndCZGateSet := by
  intro g hg
  simp only [flattenLayers, List.mem_flatMap] at hg
  obtain ⟨layer, _, hmem⟩ := hg
  exact layer.isOver g hmem

/-- A single parallel layer on chip `G` contains at most `edgeCut G A` cross-`CZ` gates. -/
theorem czCutCount_layer_le_edgeCut {n : ℕ} {G : SimpleGraph (Fin n)}
    (layer : ChipLayer G) (A : Finset (Fin n)) :
    czCutCount layer.gates A ≤ edgeCut G A := by
  classical
  let cross := layer.gates.filter (fun g ↦ decide (isCrossCZ A g))
  have hpair : cross.Pairwise fun g₁ g₂ ↦
      ∀ (i₁ : Fin g₁.arity) (i₂ : Fin g₂.arity), g₁.wires i₁ ≠ g₂.wires i₂ :=
    layer.disjoint_wires.filter _
  let E : Finset (Fin n × Fin n) :=
    @Finset.filter (Fin n × Fin n) (fun p ↦ G.Adj p.1 p.2)
      (fun _ ↦ Classical.propDecidable _) (A ×ˢ Aᶜ)
  have hmap : ∀ g ∈ cross, ∃ p ∈ E, ∃ i j : Fin g.arity, g.wires i = p.1 ∧ g.wires j = p.2 := by
    intro g hg
    have hg' := List.mem_filter.mp hg
    have hcr : isCrossCZ A g := of_decide_eq_true hg'.2
    obtain ⟨_, i, j, hi, hj⟩ := hcr
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    have hadj : G.Adj (g.wires i) (g.wires j) := layer.respects_graph g hg'.1 i j hij
    exact ⟨(g.wires i, g.wires j),
      mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_compl.mpr hj⟩, hadj⟩, i, j, rfl, rfl⟩
  let f : Fin cross.length → Fin n × Fin n := fun k ↦
    (hmap (cross.get k) (List.get_mem _ _)).choose
  have hf_mem : ∀ k : Fin cross.length, f k ∈ E := fun k ↦
    (hmap (cross.get k) (List.get_mem _ _)).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hEq
    by_contra hne
    have hspec₁ := (hmap (cross.get k₁) (List.get_mem _ _)).choose_spec.2
    have hspec₂ := (hmap (cross.get k₂) (List.get_mem _ _)).choose_spec.2
    obtain ⟨i₁, _, hi₁, _⟩ := hspec₁
    obtain ⟨i₂, _, hi₂, _⟩ := hspec₂
    have hdisj : (cross.get k₁).wires i₁ ≠ (cross.get k₂).wires i₂ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (List.pairwise_iff_get.mp hpair k₁ k₂ hlt) i₁ i₂
      · exact Ne.symm ((List.pairwise_iff_get.mp hpair k₂ k₁ hgt) i₂ i₁)
    have hEq1 : (f k₁).1 = (f k₂).1 := congrArg Prod.fst hEq
    exact hdisj (by rw [hi₁, hi₂]; exact hEq1)
  have hle : Fintype.card (Fin cross.length) ≤ E.card := by
    calc Fintype.card (Fin cross.length)
        = (univ.image f).card := (Finset.card_image_of_injective univ hf_inj).symm
      _ ≤ E.card := Finset.card_le_card (fun p hp ↦ by
          obtain ⟨k, _, rfl⟩ := mem_image.mp hp
          exact hf_mem k)
  simpa [czCutCount, edgeCut, cross, E] using hle

/-- A `d`-depth circuit implemented on chip `G` has `CUT(A:Aᶜ) ≤ d * edgeCut G A`
(`main.tex:159-160`). -/
theorem czCutCount_flattenLayers_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (L : List (ChipLayer G)) (A : Finset (Fin n)) :
    czCutCount (flattenLayers L) A ≤ L.length * edgeCut G A := by
  induction L with
  | nil => simp [flattenLayers]
  | cons layer rest ih =>
    simp only [flattenLayers, List.flatMap_cons, List.length_cons]
    rw [czCutCount_append, Nat.succ_mul, Nat.add_comm (rest.length * _)]
    exact Nat.add_le_add (czCutCount_layer_le_edgeCut layer A) ih

/-- On a chip with cut size at most `K` across a `c`-balanced partition, any depth-`d` circuit
has denseness at most `K * d` (`main.tex:159-160`). -/
theorem circuitDenseness_flattenLayers_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (L : List (ChipLayer G)) {c : ℝ} {A : Finset (Fin n)} {K : ℕ}
    (hA : A ∈ balancedPartitions n c) (hcut : edgeCut G A ≤ K) :
    circuitDenseness (flattenLayers L) c ≤ K * L.length := by
  calc circuitDenseness (flattenLayers L) c
      ≤ czCutCount (flattenLayers L) A := circuitDenseness_le_of_balanced _ hA
    _ ≤ L.length * edgeCut G A := czCutCount_flattenLayers_le L A
    _ ≤ L.length * K := Nat.mul_le_mul_left _ hcut
    _ = K * L.length := Nat.mul_comm _ _

/-! ### Section III.A: Generalized stabilizer operators -/

/-- The all-zero computational basis state `|0^n⟩` on `n` qubits. -/
noncomputable def allZeroKet (n : ℕ) : Qubits n :=
  ket (fun _ : Fin n ↦ false)

theorem norm_allZeroKet (n : ℕ) : ‖allZeroKet n‖ = 1 :=
  norm_ket _

/-- The ideal `n`-qubit target state `|ψ_t⟩ = U |0^n⟩`. -/
noncomputable def targetState {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) : Qubits n :=
  unitaryEquiv U (allZeroKet n)

theorem norm_targetState {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    ‖targetState U‖ = 1 := by
  rw [targetState, LinearIsometryEquiv.norm_map, norm_allZeroKet]

/-- The fidelity `⟨ψ|ρ|ψ⟩ = Re[Tr(ρ |ψ⟩⟨ψ|)]` between a pure state `ψ` and a state `ρ`. -/
noncomputable def pureStateFidelity {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) : ℝ :=
  (ρ * pureState ψ).trace.re

/-- `Tr(ρ |ψ⟩⟨ψ|) = ⟨ψ|ρ|ψ⟩` as complex numbers (`main.tex:192`). -/
theorem trace_mul_pureState_eq_dotProduct {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) :
    (ρ * pureState ψ).trace = star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
    dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For a Hermitian matrix `ρ`, `⟨ψ|ρ|ψ⟩` is real and equals `pureStateFidelity ψ ρ`. -/
theorem ofReal_pureStateFidelity {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (pureStateFidelity ψ ρ : ℂ) = star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) := by
  rw [pureStateFidelity, trace_mul_pureState_eq_dotProduct]
  have hconj : star (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)) = star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (ρ j i) = ρ i j := by
      have := congrFun (congrFun hρ.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij]
    ring
  rw [Complex.star_def, Complex.conj_eq_iff_re] at hconj
  exact hconj

/-- For a density matrix `ρ` and unit vector `ψ`, the fidelity lies in `[0, 1]`. -/
theorem pureStateFidelity_mem_Icc {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    pureStateFidelity ψ ρ ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  constructor
  · have hnn := hρ.posSemidef.trace_mul_nonneg (posSemidef_pureState ψ)
    exact (Complex.nonneg_iff.mp hnn).1
  · have hsub : (1 - pureState ψ).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_one.sub (posSemidef_pureState ψ).isHermitian, fun v ↦ ?_⟩
      rw [sub_mulVec, one_mulVec, dotProduct_sub]
      have hcs : ‖star ψ.ofLp ⬝ᵥ v‖ ≤ ‖ψ‖ * ‖WithLp.toLp 2 v‖ := by
        have h := norm_inner_le_norm (𝕜 := ℂ) ψ (WithLp.toLp 2 v)
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h
      have hcs2 : ‖star ψ.ofLp ⬝ᵥ v‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [hψ, one_mul] at hcs
        nlinarith [norm_nonneg (star ψ.ofLp ⬝ᵥ v), norm_nonneg (WithLp.toLp 2 v)]
      have hlhs : star v ⬝ᵥ (pureState ψ *ᵥ v) =
          ((‖star ψ.ofLp ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : pureState ψ *ᵥ v = (star ψ.ofLp ⬝ᵥ v) • ψ.ofLp := by
          ext i
          simp [mulVec, dotProduct, pureState_apply, Finset.mul_sum, mul_comm, mul_left_comm]
        rw [h1, dotProduct_smul, smul_eq_mul]
        have h2 : star v ⬝ᵥ ψ.ofLp = star (star ψ.ofLp ⬝ᵥ v) := by
          simp [dotProduct, star_sum, mul_comm]
        rw [h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hrhs : star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      rw [hlhs, hrhs, ← Complex.ofReal_sub]
      exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hcs2, rfl⟩
    have hnn := hρ.posSemidef.trace_mul_nonneg hsub
    rw [mul_sub, mul_one, trace_sub, hρ.trace_eq_one] at hnn
    have hre := (Complex.nonneg_iff.mp hnn).1
    simp only [Complex.sub_re, Complex.one_re] at hre
    rw [pureStateFidelity]
    linarith

/-- Parity inner product `a · b = ⊕_i a_i b_i` of two bit strings indexed by a finite type. -/
def bitDot {ι : Type*} [Fintype ι] (a b : ι → Bool) : Bool :=
  decide (Odd (univ.filter (fun i : ι ↦ a i && b i)).card)

theorem bitDot_comm {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    bitDot a b = bitDot b a := by
  simp only [bitDot, Bool.and_comm]

/-- The `±1` sign `(-1)^{a · b}` associated to two bit strings. -/
def bitDotSign {ι : Type*} [Fintype ι] (a b : ι → Bool) : ℝ :=
  if bitDot a b then -1 else 1

theorem bitDotSign_eq_ite {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    bitDotSign a b = if bitDot a b then -1 else 1 := by
  unfold bitDotSign
  rfl

theorem bitDotSign_eq_prod {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    bitDotSign a b = ∏ i : ι, if a i && b i then (-1 : ℝ) else 1 := by
  have hprod : (∏ i : ι, if a i && b i then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (univ.filter (fun i : ι ↦ a i && b i)).card := by
    rw [← Finset.prod_filter (p := fun i ↦ (a i && b i) = true)]
    simp [Finset.prod_const]
  rw [hprod, bitDotSign, bitDot]
  by_cases h : Odd (univ.filter (fun i : ι ↦ a i && b i)).card
  · rw [decide_eq_true h, h.neg_one_pow]
    rfl
  · rw [decide_eq_false h, (Nat.not_odd_iff_even.mp h).neg_one_pow]
    rfl

theorem bitDotSign_empty {ι : Type*} [Fintype ι] [IsEmpty ι] (a b : ι → Bool) :
    bitDotSign a b = 1 := by
  rw [bitDotSign_eq_prod]
  simp

theorem bitDotSign_comm {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    bitDotSign a b = bitDotSign b a := by
  simp [bitDotSign, bitDot_comm]

theorem bitDotSign_sq {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    bitDotSign a b ^ 2 = 1 := by
  unfold bitDotSign
  split_ifs <;> norm_num

theorem abs_bitDotSign {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    |bitDotSign a b| = 1 := by
  unfold bitDotSign
  split_ifs <;> norm_num

theorem bitDotSign_xor_left {ι : Type*} [Fintype ι] (a₁ a₂ b : ι → Bool) :
    bitDotSign (fun i ↦ xor (a₁ i) (a₂ i)) b = bitDotSign a₁ b * bitDotSign a₂ b := by
  rw [bitDotSign_eq_prod, bitDotSign_eq_prod, bitDotSign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases a₁ i <;> cases a₂ i <;> cases b i <;> norm_num

theorem bitDotSign_xor_right {ι : Type*} [Fintype ι] (a b₁ b₂ : ι → Bool) :
    bitDotSign a (fun i ↦ xor (b₁ i) (b₂ i)) = bitDotSign a b₁ * bitDotSign a b₂ := by
  rw [bitDotSign_comm, bitDotSign_xor_left, bitDotSign_comm a b₁, bitDotSign_comm a b₂]

/-- Embedding of a single wire `i : Fin n` as a `1`-wire embedding. -/
@[expose] def singleWire {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

@[simp]
theorem singleWire_apply {n : ℕ} (i : Fin n) (a : Fin 1) :
    singleWire i a = i :=
  rfl

/-- Pauli-`Z` gate `Z_i` acting on the `i`-th qubit of an `n`-qubit register. -/
noncomputable def pauliZOn {n : ℕ} (i : Fin n) : unitaryGroup (Fin n → Bool) ℂ :=
  place (singleWire i) Gate.pauliZ

theorem pauliZOn_apply {n : ℕ} (i : Fin n) (y x : Fin n → Bool) :
    (pauliZOn i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x i then -1 else 1) else 0 := by
  rw [pauliZOn, place_apply]
  by_cases hyx : y = x
  · subst hyx
    simp [Gate.pauliZ_apply]
    rfl
  · simp only [hyx, ↓reduceIte]
    split_ifs with hoff
    · simp only [Gate.pauliZ_apply, Function.comp_apply, singleWire_apply]
      have hne : y i ≠ x i := by
        intro hEq
        apply hyx
        funext j
        by_cases hj : j = i
        · exact hj ▸ hEq
        · exact hoff j (fun ⟨_, ha⟩ ↦ hj ha.symm)
      simp [hne]
    · rfl

theorem pauliZOn_eq_diagonal {n : ℕ} (i : Fin n) :
    (pauliZOn i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      Matrix.diagonal (fun x ↦ if x i then (-1 : ℂ) else 1) := by
  ext y x
  rw [pauliZOn_apply, Matrix.diagonal_apply]
  by_cases h : y = x <;> simp [h]

theorem pauliZOn_isHermitian {n : ℕ} (i : Fin n) :
    (pauliZOn i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian := by
  rw [pauliZOn_eq_diagonal, Matrix.isHermitian_diagonal_iff]
  intro x
  cases x i <;> simp [IsSelfAdjoint]

theorem pauliZOn_mul_self {n : ℕ} (i : Fin n) : pauliZOn i * pauliZOn i = 1 := by
  apply Subtype.ext
  change (pauliZOn i).val * (pauliZOn i).val = 1
  rw [pauliZOn_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  cases x i <;> norm_num

theorem pauliZOn_comm {n : ℕ} (i j : Fin n) :
    pauliZOn i * pauliZOn j = pauliZOn j * pauliZOn i := by
  apply Subtype.ext
  change (pauliZOn i).val * (pauliZOn j).val = (pauliZOn j).val * (pauliZOn i).val
  simp only [pauliZOn_eq_diagonal, Matrix.diagonal_mul_diagonal, mul_comm]

/-- The diagonal Pauli-`Z` product `∏_{i=1}^n Z_i^{k_i}` indexed by a bit string `k`. -/
noncomputable def pauliZProd {n : ℕ} (k : Fin n → Bool) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.diagonal (fun x ↦ (bitDotSign k x : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h : y = x
    · subst h
      simp only [↓reduceIte, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      have hsq := bitDotSign_sq k y
      rw [sq] at hsq
      exact_mod_cast hsq
    · simp [h]⟩

theorem pauliZProd_apply {n : ℕ} (k : Fin n → Bool) (y x : Fin n → Bool) :
    (pauliZProd k : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (bitDotSign k x : ℂ) else 0 := by
  simp only [pauliZProd, Matrix.diagonal_apply]
  by_cases h : y = x <;> simp [h]

theorem pauliZProd_eq_diagonal {n : ℕ} (k : Fin n → Bool) :
    (pauliZProd k : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      Matrix.diagonal (fun x ↦ (bitDotSign k x : ℂ)) := by
  ext y x
  rw [pauliZProd_apply, Matrix.diagonal_apply]
  by_cases h : y = x <;> simp [h]

theorem pauliZProd_isHermitian {n : ℕ} (k : Fin n → Bool) :
    (pauliZProd k : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian := by
  rw [pauliZProd_eq_diagonal, Matrix.isHermitian_diagonal_iff]
  intro x
  simp [IsSelfAdjoint]

theorem pauliZProd_mul_self {n : ℕ} (k : Fin n → Bool) : pauliZProd k * pauliZProd k = 1 := by
  apply Subtype.ext
  change (pauliZProd k).val * (pauliZProd k).val = 1
  rw [pauliZProd_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  have hsq := bitDotSign_sq k x
  rw [sq] at hsq
  exact_mod_cast hsq

/-- `pauliZProd k` equals the ordered product `∏_{i=1}^n Z_i^{k_i}`. -/
theorem pauliZProd_eq_list_prod {n : ℕ} (k : Fin n → Bool) :
    pauliZProd k = ((List.finRange n).map fun i ↦ if k i then pauliZOn i else 1).prod := by
  apply Subtype.ext
  have hprod : ∀ l : List (Fin n),
      (((l.map fun i ↦ if k i then pauliZOn i else 1).prod : unitaryGroup _ ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        Matrix.diagonal (fun x ↦ (l.map fun i ↦ if k i && x i then (-1 : ℂ) else 1).prod) := by
    intro l
    induction l with
    | nil =>
      simp [Matrix.diagonal_one]
    | cons i rest ih =>
      simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, ih]
      have hhead : ((if k i then pauliZOn i else 1 : unitaryGroup _ ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
          Matrix.diagonal (fun x ↦ if k i && x i then (-1 : ℂ) else 1) := by
        cases hki : k i
        · simp [Matrix.diagonal_one]
        · simpa using pauliZOn_eq_diagonal i
      rw [hhead, Matrix.diagonal_mul_diagonal]
  rw [hprod, pauliZProd_eq_diagonal]
  congr 1
  funext x
  rw [bitDotSign_eq_prod]
  have hlist : ((List.finRange n).map fun i ↦ if k i && x i then (-1 : ℂ) else 1).prod =
      ∏ i : Fin n, if k i && x i then (-1 : ℂ) else 1 := by
    have hfin : (List.finRange n).toFinset = (univ : Finset (Fin n)) := by
      ext i
      simp
    rw [← hfin, List.prod_toFinset _ (List.nodup_finRange n)]
  rw [hlist]
  push_cast
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases k i <;> cases x i <;> simp

/-- The `i`-th generalized stabilizer operator `g_i = U Z_i U†` (`main.tex:178`). -/
noncomputable def genStabilizer {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) (i : Fin n) :
    unitaryGroup (Fin n → Bool) ℂ :=
  U * pauliZOn i * star U

/-- Every generalized stabilizer fixes the target state: `g_i |ψ_t⟩ = |ψ_t⟩` (`main.tex:179`). -/
theorem genStabilizer_eval_targetState {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ) (i : Fin n) :
    unitaryEquiv (genStabilizer U i) (targetState U) = targetState U := by
  rw [targetState, genStabilizer, ← unitaryEquiv_mul, mul_assoc, mul_assoc,
    Unitary.star_mul_self, mul_one, unitaryEquiv_mul]
  congr 1
  ext x
  simp only [unitaryEquiv_apply, allZeroKet, pauliZOn_eq_diagonal, Matrix.mulVec_diagonal,
    ket_apply]
  by_cases hx : x = fun _ ↦ false
  · subst hx
    simp
  · simp [hx]

/-- Generalized stabilizer operators pairwise commute (`main.tex:180`). -/
theorem genStabilizer_comm {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) (i j : Fin n) :
    genStabilizer U i * genStabilizer U j = genStabilizer U j * genStabilizer U i := by
  simp only [genStabilizer, mul_assoc]
  have h1 : star U * (U * (pauliZOn j * star U)) = pauliZOn j * star U := by
    rw [← mul_assoc (star U) U, Unitary.star_mul_self, one_mul]
  have h2 : star U * (U * (pauliZOn i * star U)) = pauliZOn i * star U := by
    rw [← mul_assoc (star U) U, Unitary.star_mul_self, one_mul]
  rw [h1, h2, ← mul_assoc (pauliZOn i), pauliZOn_comm, mul_assoc]

theorem genStabilizer_isHermitian {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) (i : Fin n) :
    (genStabilizer U i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian := by
  change Matrix.IsHermitian (U.val * (pauliZOn i).val * U.valᴴ)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (pauliZOn_isHermitian i).eq, Matrix.mul_assoc]

theorem genStabilizer_mul_self {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) (i : Fin n) :
    genStabilizer U i * genStabilizer U i = 1 := by
  simp only [genStabilizer, mul_assoc]
  rw [← mul_assoc (star U) U, Unitary.star_mul_self, one_mul,
    ← mul_assoc (pauliZOn i), pauliZOn_mul_self, one_mul, Unitary.mul_star_self]

/-- Product generalized stabilizer operator `s_k = ∏_{i=1}^n g_i^{k_i} = U (∏_i Z_i^{k_i}) U†`
(`main.tex:188, 252`). -/
noncomputable def genStabilizerProd {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ) (k : Fin n → Bool) :
    unitaryGroup (Fin n → Bool) ℂ :=
  U * pauliZProd k * star U

theorem genStabilizerProd_val {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ) (k : Fin n → Bool) :
    (genStabilizerProd U k).val = U.val * (pauliZProd k).val * U.valᴴ := by
  simp [genStabilizerProd, star_eq_conjTranspose]

/-- Conjugating `∏_i Z_i^{k_i}` by `U` equals the product `∏_i g_i^{k_i}` (`main.tex:188, 252`). -/
theorem genStabilizerProd_eq_list_prod {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ) (k : Fin n → Bool) :
    genStabilizerProd U k =
      ((List.finRange n).map fun i ↦ if k i then genStabilizer U i else 1).prod := by
  rw [genStabilizerProd, pauliZProd_eq_list_prod]
  have hconj : ∀ l : List (Fin n),
      U * ((l.map fun i ↦ if k i then pauliZOn i else 1).prod) * star U =
        (l.map fun i ↦ if k i then genStabilizer U i else 1).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i rest ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← ih]
      have hmid : (if k i then genStabilizer U i else 1) =
          U * (if k i then pauliZOn i else 1) * star U := by
        cases k i <;> simp [genStabilizer]
      rw [hmid]
      simp only [mul_assoc]
      rw [← mul_assoc (star U) U, Unitary.star_mul_self, one_mul]
  exact hconj (List.finRange n)

theorem genStabilizerProd_isHermitian {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ) (k : Fin n → Bool) :
    (genStabilizerProd U k : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian := by
  change Matrix.IsHermitian (U.val * (pauliZProd k).val * U.valᴴ)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (pauliZProd_isHermitian k).eq, Matrix.mul_assoc]

/-- For any density matrix `ρ` and any unitary `W`, `|Re[Tr(ρ W)]| ≤ 1`. -/
theorem abs_re_trace_mul_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) :
    |(ρ * W).trace.re| ≤ 1 := by
  have htn : ρ.traceNorm = 1 := by
    rw [hρ.posSemidef.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
    have heig := hρ.posSemidef.eigenvalues_nonneg
    have hsum : ∑ i, |hρ.posSemidef.isHermitian.eigenvalues i| =
        ∑ i, hρ.posSemidef.isHermitian.eigenvalues i :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (heig i)
    rw [hsum]
    have htr := hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  have hWstar : Wᴴ ∈ unitaryGroup ι ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hW
  have hnegWstar : (-Wᴴ) ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hWstar
  rw [abs_le]
  constructor
  · have h := Matrix.re_trace_conjTranspose_mul_le_traceNorm ρ (-Wᴴ) hnegWstar
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Matrix.neg_mul,
      Matrix.trace_neg, Complex.neg_re, Matrix.trace_mul_comm, htn] at h
    linarith
  · have h := Matrix.re_trace_conjTranspose_mul_le_traceNorm ρ Wᴴ hWstar
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, htn] at h
    exact h

/-- `|Re[Tr(ρ s_k)]| ≤ 1` for every density matrix `ρ` and bit string `k`. -/
theorem abs_re_trace_mul_genStabilizerProd_le_one {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ) (k : Fin n → Bool)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    |(ρ * (genStabilizerProd U k : Matrix _ _ ℂ)).trace.re| ≤ 1 :=
  abs_re_trace_mul_unitary_le_one hρ (genStabilizerProd U k).2

/-- For a Hermitian matrix `ρ` and Hermitian `S`, `Tr(ρ S)` is real (`main.tex:196-198`). -/
theorem ofReal_re_trace_mul_of_isHermitian {ι : Type*} [Fintype ι]
    {ρ S : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hS : S.IsHermitian) :
    ((ρ * S).trace.re : ℂ) = (ρ * S).trace := by
  have hconj : star (ρ * S).trace = (ρ * S).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hS.eq, hρ.eq,
      Matrix.trace_mul_comm]
  rw [Complex.star_def, Complex.conj_eq_iff_re] at hconj
  exact hconj

/-- Product expansion of `|0^n⟩⟨0^n|`: `|0^n⟩⟨0^n| = ∏_{i=1}^n (I + Z_i) / 2`. -/
theorem pureState_allZeroKet_eq_prod (n : ℕ) :
    pureState (allZeroKet n) =
      ((List.finRange n).map fun i ↦
        (2 : ℂ)⁻¹ • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
          (pauliZOn i : Matrix _ _ ℂ))).prod := by
  have hdiag : ∀ l : List (Fin n),
      (l.map fun i ↦ (2 : ℂ)⁻¹ • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        (pauliZOn i : Matrix _ _ ℂ))).prod =
      Matrix.diagonal (fun x ↦ (l.map fun i ↦ if x i then (0 : ℂ) else 1).prod) := by
    intro l
    induction l with
    | nil => simp [Matrix.diagonal_one]
    | cons i rest ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have hterm : (2 : ℂ)⁻¹ • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
          (pauliZOn i : Matrix _ _ ℂ)) =
          Matrix.diagonal (fun x ↦ if x i then (0 : ℂ) else 1) := by
        ext y x
        rw [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauliZOn_apply,
          Matrix.diagonal_apply]
        by_cases hyx : y = x
        · subst hyx
          cases y i <;> norm_num
        · simp [hyx]
      rw [hterm, Matrix.diagonal_mul_diagonal]
  rw [hdiag]
  ext y x
  rw [pureState_apply, allZeroKet, ket_apply, ket_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    by_cases h0 : y = fun _ ↦ false
    · subst h0
      simp only [↓reduceIte, star_one, mul_one]
      have hall : ∀ a ∈ (List.finRange n).map (fun _ ↦ if (false : Bool) then (0 : ℂ) else 1),
          a = 1 := by
        intro a ha
        simp only [List.mem_map] at ha
        obtain ⟨_, _, rfl⟩ := ha
        simp
      exact (List.prod_eq_one hall).symm
    · simp only [h0, ↓reduceIte, star_zero, mul_zero]
      have hex : ∃ i : Fin n, y i = true := by
        by_contra hall
        push Not at hall
        apply h0
        funext i
        cases hyi : y i
        · rfl
        · exact absurd hyi (hall i)
      obtain ⟨i, hi⟩ := hex
      have h0mem : (0 : ℂ) ∈ (List.finRange n).map (fun j ↦ if y j then (0 : ℂ) else 1) :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, by simp [hi]⟩
      exact (List.prod_eq_zero h0mem).symm
  · simp only [hyx, ↓reduceIte]
    by_cases hy0 : y = fun _ ↦ false
    · have hx0 : x ≠ fun _ ↦ false := fun hx ↦ hyx (hy0.trans hx.symm)
      simp [hy0, hx0]
    · simp [hy0]

/-- Sum expansion of `|0^n⟩⟨0^n|`: `|0^n⟩⟨0^n| = (1 / 2^n) ∑_{k ∈ {0,1}^n} ∏_i Z_i^{k_i}`. -/
theorem pureState_allZeroKet_eq_sum (n : ℕ) :
    pureState (allZeroKet n) =
      ((2 ^ n : ℂ)⁻¹) • ∑ k : Fin n → Bool, (pauliZProd k : Matrix _ _ ℂ) := by
  ext y x
  rw [pureState_apply, allZeroKet, ket_apply, ket_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  simp_rw [pauliZProd_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    have hsum : (∑ k : Fin n → Bool, (bitDotSign k y : ℂ)) =
        ∏ i : Fin n, (1 + if y i then (-1 : ℂ) else 1) := by
      calc (∑ k : Fin n → Bool, (bitDotSign k y : ℂ))
          = ∑ k : Fin n → Bool, ∏ i : Fin n, (if k i && y i then (-1 : ℂ) else 1) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [bitDotSign_eq_prod]
              push_cast
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              cases k i <;> cases y i <;> simp
        _ = ∏ i : Fin n, ∑ b : Bool, (if b && y i then (-1 : ℂ) else 1) := by
              rw [Fintype.prod_sum]
        _ = ∏ i : Fin n, (1 + if y i then (-1 : ℂ) else 1) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp [add_comm]
    rw [hsum]
    by_cases hy0 : y = fun _ ↦ false
    · subst hy0
      simp only [↓reduceIte, star_one, mul_one, Bool.false_eq_true]
      have htwo : (∏ _i : Fin n, ((1 : ℂ) + 1)) = (2 : ℂ) ^ n := by
        norm_num
      rw [htwo, inv_mul_cancel₀ (pow_ne_zero n (by norm_num))]
    · simp only [hy0, ↓reduceIte, star_zero, mul_zero]
      have hex : ∃ i : Fin n, y i = true := by
        by_contra hall
        push Not at hall
        apply hy0
        funext i
        cases hyi : y i
        · rfl
        · exact absurd hyi (hall i)
      obtain ⟨i, hi⟩ := hex
      have hzero : (∏ j : Fin n, (1 + if y j then (-1 : ℂ) else 1)) = 0 :=
        Finset.prod_eq_zero (mem_univ i) (by simp [hi])
      rw [hzero, mul_zero]
  · simp only [hyx, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    by_cases hy0 : y = fun _ ↦ false
    · have hx0 : x ≠ fun _ ↦ false := fun hx ↦ hyx (hy0.trans hx.symm)
      simp [hy0, hx0]
    · simp [hy0]

/-- Conjugating a pure state by a unitary `U`: `|U ψ⟩⟨U ψ| = U |ψ⟩⟨ψ| U†`. -/
theorem pureState_unitaryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    pureState (unitaryEquiv U ψ) =
      (U : Matrix ι ι ℂ) * pureState ψ * (U : Matrix ι ι ℂ)ᴴ := by
  ext i j
  simp only [pureState_apply, unitaryEquiv_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Product expansion of `|ψ_t⟩⟨ψ_t|` in generalized stabilizers (`main.tex:186`):
`|ψ_t⟩⟨ψ_t| = ∏_{i=1}^n (I + g_i) / 2`. -/
theorem pureState_targetState_eq_prod {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    pureState (targetState U) =
      ((List.finRange n).map fun i ↦
        (2 : ℂ)⁻¹ • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
          (genStabilizer U i : Matrix _ _ ℂ))).prod := by
  rw [targetState, pureState_unitaryEquiv, pureState_allZeroKet_eq_prod]
  have hconj : ∀ l : List (Fin n),
      U.val *
        (l.map fun i ↦ (2 : ℂ)⁻¹ • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
          (pauliZOn i : Matrix _ _ ℂ))).prod * U.valᴴ =
      (l.map fun i ↦ (2 : ℂ)⁻¹ • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        (genStabilizer U i : Matrix _ _ ℂ))).prod := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, mul_one]
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    | cons i rest ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← ih]
      have hhead : (2 : ℂ)⁻¹ • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
          (genStabilizer U i : Matrix _ _ ℂ)) =
          U.val *
            ((2 : ℂ)⁻¹ • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
              (pauliZOn i : Matrix _ _ ℂ))) * U.valᴴ := by
        have hUU : U.val * U.valᴴ = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
        simp only [genStabilizer, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, mul_one, hUU]
      rw [hhead]
      have hU'U : U.valᴴ * U.val = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U.valᴴ U.val, hU'U, one_mul]
  exact hconj (List.finRange n)

/-- Sum expansion of `|ψ_t⟩⟨ψ_t|` in generalized stabilizers (`main.tex:186`):
`|ψ_t⟩⟨ψ_t| = (1 / 2^n) ∑_{k ∈ {0,1}^n} s_k`. -/
theorem pureState_targetState_eq_sum {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    pureState (targetState U) =
      ((2 ^ n : ℂ)⁻¹) • ∑ k : Fin n → Bool, (genStabilizerProd U k : Matrix _ _ ℂ) := by
  rw [targetState, pureState_unitaryEquiv, pureState_allZeroKet_eq_sum,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1

/-- Complex-trace form of Eq. `(\ref{sampling1})` (`main.tex:192-194`):
`Tr(ρ |ψ_t⟩⟨ψ_t|) = (1 / 2^n) ∑_k Tr(ρ s_k)`. -/
theorem trace_mul_pureState_targetState_eq_avg {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (ρ * pureState (targetState U)).trace =
      ((2 ^ n : ℂ)⁻¹) *
        ∑ k : Fin n → Bool, (ρ * (genStabilizerProd U k : Matrix _ _ ℂ)).trace := by
  rw [pureState_targetState_eq_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_sum, Matrix.trace_sum]

/-- Eq. `(\ref{sampling1})` (`main.tex:192-196`):
`⟨ψ_t|ρ|ψ_t⟩ = (1 / 2^n) ∑_{k ∈ {0,1}^n} Re[Tr(ρ s_k)]`. -/
theorem fidelity_eq_avg_re_trace_genStabilizerProd {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pureStateFidelity (targetState U) ρ =
      (2 ^ n : ℝ)⁻¹ *
        ∑ k : Fin n → Bool, (ρ * (genStabilizerProd U k : Matrix _ _ ℂ)).trace.re := by
  rw [pureStateFidelity, trace_mul_pureState_targetState_eq_avg]
  have hcast : ((2 ^ n : ℂ)⁻¹) = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]

end Papers.arxiv_2109_14928
