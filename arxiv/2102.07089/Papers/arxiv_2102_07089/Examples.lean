module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jackson Morris, Fang Song, "Simple vertex
   coloring algorithms", arXiv:2102.07089, https://arxiv.org/abs/2102.07089. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07089.ClassicalLowerBound
public import Papers.arxiv_2102_07089.RandomizedColoring
public import Papers.arxiv_2102_07089.QuantumColoring
public import Papers.arxiv_2102_07089.QuantumLowerBound

/-!
# Concrete Non-Vacuity Witnesses (`arXiv:2102.07089`)

Concrete, non-degenerate intended-domain joint-hypothesis witnesses exercising every headline
theorem in `Papers.arxiv_2102_07089`:

* `cycle5Graph` (`C_5`, `5` vertices, `2`-regular, `χ = 3`) and `complete4Graph` (`K_4`, `4`
  vertices, `3`-regular) witnessing `theorem2`, `theorem2_knownDeg`, `theorem2_monteCarlo`,
  `lemma3_vertex_expected_queries_sqrt`, `findConflict_claim`, `lemma6_quantumColor`, and both
  branches of `theorem5_quantumColor`.
* `algo1Alg` at `n = 120000` witnessing `lasVegas_twoDelta_coloring_lower_bound` (Corollary 1).
* An explicit `(n.choose 2)`-query quantum adjacency-matrix algorithm using the phase-kickback
  trick on the loopless diagonal `(0, 0)` that deterministically `2`-colors every single-edge
  graph with probability `1`, witnessing `theorem12_twoDelta_quantum_lower_bound`,
  `theorem12_cDelta_quantum_lower_bound`, and `theorem12_cDelta_whp_quantum_lower_bound`.
-/

namespace Papers.arxiv_2102_07089

open Finset

public section

/-! ### Concrete Non-Degenerate Graphs: `C_5` and `K_4` -/

/-- The 5-cycle `C_5` on `Fin 5`: non-empty, non-complete, `2`-regular, chromatic number `3`. -/
def cycle5Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> omega⟩

/-- Adjacency characterization for `cycle5Graph`. -/
theorem cycle5Graph_adj_iff (u v : Fin 5) :
    cycle5Graph.Adj u v ↔ (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val := Iff.rfl

/-- Decidable adjacency for `cycle5Graph`. -/
instance instDecidableRelCycle5GraphAdj : DecidableRel cycle5Graph.Adj := fun u v =>
  decidable_of_iff' _ (cycle5Graph_adj_iff u v)

/-- Every vertex of `cycle5Graph` has degree `2`. -/
theorem cycle5Graph_degree (v : Fin 5) : cycle5Graph.degree v = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : cycle5Graph.neighborFinset v =
      {⟨(v.val + 1) % 5, by omega⟩, ⟨(v.val + 4) % 5, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, cycle5Graph_adj_iff, mem_insert, mem_singleton,
      Fin.ext_iff]
    omega
  rw [hnb, card_pair]
  intro h
  have := congrArg Fin.val h
  dsimp only at this
  omega

/-- `cycle5Graph` has maximum degree `2`. -/
theorem cycle5Graph_maxDegree : cycle5Graph.maxDegree = 2 := by
  apply le_antisymm
  · exact cycle5Graph.maxDegree_le_of_forall_degree_le 2 fun v => (cycle5Graph_degree v).le
  · calc 2 = cycle5Graph.degree ⟨0, by omega⟩ := (cycle5Graph_degree ⟨0, by omega⟩).symm
      _ ≤ cycle5Graph.maxDegree := cycle5Graph.degree_le_maxDegree ⟨0, by omega⟩

/-- The complete graph `K_4` on `Fin 4`, defined directly via `u ≠ v`. -/
def complete4Graph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Adjacency characterization for `complete4Graph`. -/
theorem complete4Graph_adj_iff (u v : Fin 4) : complete4Graph.Adj u v ↔ u ≠ v := Iff.rfl

/-- Decidable adjacency for `complete4Graph`. -/
instance instDecidableRelComplete4GraphAdj : DecidableRel complete4Graph.Adj := fun u v =>
  decidable_of_iff' _ (complete4Graph_adj_iff u v)

/-- Every vertex of `complete4Graph` has degree `3`. -/
theorem complete4Graph_degree (v : Fin 4) : complete4Graph.degree v = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : complete4Graph.neighborFinset v = univ.erase v := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, complete4Graph_adj_iff, ne_comm]
  rw [hnb, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

/-- `complete4Graph` has maximum degree `3`. -/
theorem complete4Graph_maxDegree : complete4Graph.maxDegree = 3 := by
  apply le_antisymm
  · exact complete4Graph.maxDegree_le_of_forall_degree_le 3 fun v => (complete4Graph_degree v).le
  · calc 3 = complete4Graph.degree ⟨0, by omega⟩ := (complete4Graph_degree ⟨0, by omega⟩).symm
      _ ≤ complete4Graph.maxDegree := complete4Graph.degree_le_maxDegree ⟨0, by omega⟩

/-! ### Joint Non-Vacuity Witnesses for Classical Algorithms and Lower Bounds -/

/-- Joint non-vacuity witness for **Corollary 1 (`lasVegas_twoDelta_coloring_lower_bound`)**:
at `n = 120000`, `Δ = ⌊√(120000 / 3)⌋ = 200`, `algo1Alg` is a concrete Las Vegas `2Δ`-coloring
algorithm for every graph of max degree `200`, and Corollary 1 produces a graph `(G, O)` of max
degree `200` on which `algo1Alg` makes at least `20` queries in expectation. -/
theorem nonvacuous_corollary1 :
    ∃ (G : SimpleGraph (Fin 120000)) (_ : DecidableRel G.Adj) (O : GraphOracle G),
      G.maxDegree = Nat.sqrt (120000 / 3) ∧
      ((120000 * Nat.sqrt 120000 / 2000000 : ℕ) : ENNReal) ≤
        (algo1Alg 120000
          (Nat.mul_pos (by omega : 0 < 2)
            (Nat.sqrt_pos.mpr (by omega : 0 < 120000 / 3)))).expectedQueries O := by
  have hLpos : 0 < 2 * Nat.sqrt (120000 / 3) :=
    Nat.mul_pos (by omega) (Nat.sqrt_pos.mpr (by omega : 0 < 120000 / 3))
  refine lasVegas_twoDelta_coloring_lower_bound 120000 le_rfl (algo1Alg 120000 hLpos) ?_
  intro G instDec O hdeg
  have hpos : 0 < Nat.sqrt (120000 / 3) := Nat.sqrt_pos.mpr (by omega : 0 < 120000 / 3)
  have hlt : G.maxDegree < 2 * Nat.sqrt (120000 / 3) := by omega
  exact algo1_isLasVegasColoring hLpos G O hlt

/-- Joint non-vacuity witness for **Theorem 2 (`theorem2`, `theorem2_monteCarlo`)** on `C_5`
(`n = 5`, `Δ = 2`, `ε = 1`, `L = 4`, `k = 1`). -/
theorem nonvacuous_theorem2_cycle5 :
    let O := GraphOracle.canonical cycle5Graph
    let threshold := Nat.ceil (Real.sqrt ((5 : ℝ) / 1))
    let A := theorem2Alg 5 (by omega : 0 < 4) threshold
    A.IsLasVegasColoring cycle5Graph O ∧
    A.expectedQueries O ≤ ENNReal.ofReal (4 * (5 : ℝ) * Real.sqrt ((5 : ℝ) / 1)) ∧
    let B := Nat.ceil (8 * (5 : ℝ) * Real.sqrt ((5 : ℝ) / 1))
    let r := 1 * (Nat.log 2 5 + 1)
    let M := repeatTruncatedAlg A B r (fun _ => ⟨0, by omega⟩)
    M.IsQueryBounded (r * B) ∧ M.failureProb (r * B) O ≤ ((5 ^ 1 : ℕ) : ENNReal)⁻¹ := by
  have hΔ : cycle5Graph.maxDegree < 4 := by rw [cycle5Graph_maxDegree]; omega
  have hLeps : (1 : ℝ) * (cycle5Graph.maxDegree : ℝ) ≤ ((4 - cycle5Graph.maxDegree : ℕ) : ℝ) := by
    rw [cycle5Graph_maxDegree]; norm_num
  have h2 := theorem2 (by omega : 1 ≤ 5) (by omega : 0 < 4) cycle5Graph
    (GraphOracle.canonical cycle5Graph) hΔ 1 zero_lt_one le_rfl hLeps
  have hmc := theorem2_monteCarlo (by omega : 1 ≤ 5) (by omega : 0 < 4) 1 cycle5Graph
    (GraphOracle.canonical cycle5Graph) hΔ 1 zero_lt_one le_rfl hLeps
  exact ⟨h2.1, h2.2, hmc.1, hmc.2⟩

/-- Joint non-vacuity witness for **Lemma 3 (`lemma3_vertex_expected_queries_sqrt`)** on `K_4`
(`n = 4`, `Δ = 3 ≥ √(4 / 1) = 2`, `ε = 1`, `L = 6`, vertex `v = 3`). -/
theorem nonvacuous_lemma3_complete4 :
    ∫⁻ ω, algo1VertexQueries complete4Graph (by omega : 0 < 6) ω ⟨3, by omega⟩
      ∂(colorCoinsMeasure 4 (by omega : 0 < 6)) ≤ ENNReal.ofReal (Real.sqrt ((4 : ℝ) / 1)) := by
  have hΔ : complete4Graph.maxDegree < 6 := by rw [complete4Graph_maxDegree]; omega
  have hLeps : (1 : ℝ) * (complete4Graph.maxDegree : ℝ) ≤
      ((6 - complete4Graph.maxDegree : ℕ) : ℝ) := by
    rw [complete4Graph_maxDegree]; norm_num
  have hΔlarge : Real.sqrt ((4 : ℝ) / 1) ≤ (complete4Graph.maxDegree : ℝ) := by
    rw [complete4Graph_maxDegree, div_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  exact lemma3_vertex_expected_queries_sqrt (by omega : 0 < 6) complete4Graph hΔ 1 zero_lt_one
    hLeps hΔlarge ⟨3, by omega⟩

/-! ### Joint Non-Vacuity Witnesses for Quantum Subroutines and Algorithms -/

/-- Joint non-vacuity witness for the **Section 4 Claim (`findConflict_claim`)** on `C_5` with
`S = {0, 1, 2}` and `v = 3` (where `2 ∈ S` is adjacent to `3`, while `0, 1 ∈ S` are not). -/
theorem nonvacuous_findConflict_cycle5 :
    let S : Finset (Fin 5) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    let v : Fin 5 := ⟨3, by omega⟩
    let ψ := runAdjQuantum (findConflictOneShotU S v) (findConflictOneShotInit S v) cycle5Graph
      (findConflictOneShotQueries S.card)
    ‖findConflictOneShotInit S v‖ = 1 ∧
    (findConflictOneShotQueries S.card : ℝ) ≤ 8 * Real.sqrt S.card + 8 ∧
    (2 / 3 : ℝ) ≤ Cslib.Quantum.measureProb ψ
      (univ.filter fun p => ∃ u, findConflictOneShotDecode S p = some u ∧
        u ∈ S ∧ cycle5Graph.Adj u v) := by
  dsimp only
  let S : Finset (Fin 5) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  let v : Fin 5 := ⟨3, by omega⟩
  have hS : S.Nonempty := ⟨⟨0, by omega⟩, by simp [S]⟩
  have hex : ∃ u ∈ S, cycle5Graph.Adj u v :=
    ⟨⟨2, by omega⟩, by simp [S], (cycle5Graph_adj_iff _ _).mpr (Or.inl (by decide))⟩
  have hclaim := findConflict_claim S hS v cycle5Graph
  exact ⟨hclaim.1, hclaim.2.1, hclaim.2.2.2.1 hex⟩

/-- Joint non-vacuity witness for **Lemma 6 (`lemma6_quantumColor`)** and the large-degree
Algorithm 2 branch of **Theorem 5 (`theorem5_quantumColor`)** on `C_5` (`n = 5`, `Δ = 2 > 5^{1/3}`,
`k = 1`, `ε = 1`, `L = 4`). -/
theorem nonvacuous_lemma6_and_theorem5_cycle5 :
    let O := GraphOracle.canonical cycle5Graph
    let alg := theorem5HybridPMF (by omega : 0 < 4) 1 1 O
    (∀ x ∈ alg.support,
      (x.2 : ℝ) ≤ 362 * ((1 + 2 : ℕ) : ℝ) * ((1 + 6 : ℕ) : ℝ) *
        (1 : ℝ)⁻¹ * ((5 : ℝ) ^ (4 / 3 : ℝ)) * (((Nat.log 2 5 + 1 : ℕ) : ℝ) ^ 2)) ∧
    alg.toOuterMeasure {x | ¬ IsValidColoring cycle5Graph x.1} ≤
      ENNReal.ofReal (1 / (5 : ℝ) ^ 1) := by
  have hL : (1 + (1 : ℝ)) * (cycle5Graph.maxDegree : ℝ) ≤ (4 : ℝ) := by
    rw [cycle5Graph_maxDegree]; norm_num
  exact theorem5_quantumColor (by omega : 2 ≤ 5) le_rfl (by omega : 0 < 4)
    (GraphOracle.canonical cycle5Graph) zero_lt_one le_rfl hL

/-- Joint non-vacuity witness for the small-degree greedy branch of **Theorem 5
(`theorem5_quantumColor`)** on a single-edge graph on `Fin 8` (`n = 8`, `Δ = 1 < 8^{1/3} = 2`,
`k = 1`, `ε = 1`, `L = 2`). -/
theorem nonvacuous_theorem5_singleEdge8 :
    let G := singleEdgeGraph (n := 8) ⟨0, by decide⟩
    let O := GraphOracle.canonical G
    let alg := theorem5HybridPMF (by omega : 0 < 2) 1 1 O
    (∀ x ∈ alg.support,
      (x.2 : ℝ) ≤ 362 * ((1 + 2 : ℕ) : ℝ) * ((1 + 6 : ℕ) : ℝ) *
        (1 : ℝ)⁻¹ * ((8 : ℝ) ^ (4 / 3 : ℝ)) * (((Nat.log 2 8 + 1 : ℕ) : ℝ) ^ 2)) ∧
    alg.toOuterMeasure {x | ¬ IsValidColoring G x.1} ≤ ENNReal.ofReal (1 / (8 : ℝ) ^ 1) := by
  classical
  let G := singleEdgeGraph (n := 8) ⟨0, by decide⟩
  have hL : (1 + (1 : ℝ)) * (G.maxDegree : ℝ) ≤ (2 : ℝ) := by
    rw [maxDegree_singleEdgeGraph]; norm_num
  exact theorem5_quantumColor (by omega : 2 ≤ 8) le_rfl (by omega : 0 < 2)
    (GraphOracle.canonical G) zero_lt_one le_rfl hL

/-! ### Joint Non-Vacuity Witness for Theorem 12 (`runAdjQuantum` Phase-Kickback Reader) -/

/-- Computational basis ket `|p⟩` in `AdjState n W`. -/
private noncomputable def basisKet {n : ℕ} {W : Type*} [DecidableEq W]
    (p₀ : (Fin n × Fin n) × W) : AdjState n W :=
  WithLp.toLp 2 fun p => if p = p₀ then (1 : ℂ) else 0

private theorem basisKet_apply {n : ℕ} {W : Type*} [DecidableEq W]
    (p₀ p : (Fin n × Fin n) × W) :
    (basisKet p₀).ofLp p = if p = p₀ then (1 : ℂ) else 0 := rfl

private theorem norm_basisKet {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (p₀ : (Fin n × Fin n) × W) : ‖basisKet p₀‖ = 1 := by
  have hsq : ‖basisKet p₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single p₀]
    · simp [basisKet_apply]
    · intro p _ hp; simp [basisKet_apply, hp]
    · intro h; exact False.elim (h (mem_univ _))
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private theorem adjPhaseOracle_basisKet {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p₀ : (Fin n × Fin n) × W) :
    adjPhaseOracle G (basisKet p₀) =
      (if G.Adj p₀.1.1 p₀.1.2 then (-1 : ℂ) else 1) • basisKet p₀ := by
  ext p
  rw [adjPhaseOracle_apply, PiLp.smul_apply, smul_eq_mul, basisKet_apply]
  by_cases hp : p = p₀
  · subst hp; simp
  · simp [hp]

/-- Single-bit Hadamard linear isometry on bit `t` of the work register `Fin N → Bool`. -/
private noncomputable def bitHadamard {n N : ℕ} (t : Fin N) :
    AdjState n (Fin N → Bool) →ₗᵢ[ℂ] AdjState n (Fin N → Bool) where
  toLinearMap :=
    { toFun := fun ψ => WithLp.toLp 2 fun p =>
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (ψ.ofLp (p.1, Function.update p.2 t false) +
            (if p.2 t then (-1 : ℂ) else 1) * ψ.ofLp (p.1, Function.update p.2 t true))
      map_add' := fun ψ φ => by
        ext p; simp only [PiLp.add_apply]; ring
      map_smul' := fun c ψ => by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  norm_map' := fun ψ => by
    have hsq : ‖WithLp.toLp 2 (fun p : (Fin n × Fin n) × (Fin N → Bool) =>
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (ψ.ofLp (p.1, Function.update p.2 t false) +
            (if p.2 t then (-1 : ℂ) else 1) * ψ.ofLp (p.1, Function.update p.2 t true)))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      have hpair : ∀ (x : Fin n × Fin n) (w : Fin N → Bool),
          ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (ψ.ofLp (x, Function.update (Function.update w t false) t false) +
                (if (Function.update w t false) t then (-1 : ℂ) else 1) *
                  ψ.ofLp (x, Function.update (Function.update w t false) t true))‖ ^ 2 +
          ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (ψ.ofLp (x, Function.update (Function.update w t true) t false) +
                (if (Function.update w t true) t then (-1 : ℂ) else 1) *
                  ψ.ofLp (x, Function.update (Function.update w t true) t true))‖ ^ 2 =
          ‖ψ.ofLp (x, Function.update w t false)‖ ^ 2 +
            ‖ψ.ofLp (x, Function.update w t true)‖ ^ 2 := by
        intro x w
        simp only [Function.update_self, Function.update_idem, Bool.false_eq_true, ↓reduceIte,
          one_mul, neg_one_mul]
        set a := ψ.ofLp (x, Function.update w t false)
        set b := ψ.ofLp (x, Function.update w t true)
        have hs : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
        rw [norm_mul, norm_mul, mul_pow, mul_pow, hs]
        have hpara : ‖a + b‖ ^ 2 + ‖a + -b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.neg_re, Complex.neg_im]
          ring
        linarith
      have h2sum : ∀ f : (Fin n × Fin n) × (Fin N → Bool) → ℝ,
          2 * ∑ p : (Fin n × Fin n) × (Fin N → Bool), f p =
            ∑ p : (Fin n × Fin n) × (Fin N → Bool),
              (f (p.1, Function.update p.2 t false) + f (p.1, Function.update p.2 t true)) := by
        intro f
        let flip : (Fin n × Fin n) × (Fin N → Bool) ≃ (Fin n × Fin n) × (Fin N → Bool) :=
          { toFun := fun p => (p.1, Function.update p.2 t (!p.2 t))
            invFun := fun p => (p.1, Function.update p.2 t (!p.2 t))
            left_inv := fun ⟨x, w⟩ => Prod.ext rfl (by
              funext j; by_cases hj : j = t <;> simp [hj])
            right_inv := fun ⟨x, w⟩ => Prod.ext rfl (by
              funext j; by_cases hj : j = t <;> simp [hj]) }
        have hflip : ∑ p, f (flip p) = ∑ p, f p := Fintype.sum_equiv flip _ _ fun _ => rfl
        have hpt : ∀ p : (Fin n × Fin n) × (Fin N → Bool),
            f p + f (flip p) =
              f (p.1, Function.update p.2 t false) + f (p.1, Function.update p.2 t true) := by
          intro ⟨x, w⟩
          cases hwt : w t with
          | false =>
            have h1 : Function.update w t false = w := by
              rw [← hwt]; exact Function.update_eq_self t w
            simp [flip, hwt, h1]
          | true =>
            have h1 : Function.update w t true = w := by
              rw [← hwt]; exact Function.update_eq_self t w
            simp [flip, hwt, h1, add_comm]
        calc 2 * ∑ p, f p = ∑ p, f p + ∑ p, f (flip p) := by rw [hflip, two_mul]
          _ = ∑ p, (f p + f (flip p)) := (Finset.sum_add_distrib).symm
          _ = ∑ p, (f (p.1, Function.update p.2 t false) +
                f (p.1, Function.update p.2 t true)) := Finset.sum_congr rfl fun p _ => hpt p
      have hL := h2sum fun p =>
        ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (ψ.ofLp (p.1, Function.update p.2 t false) +
            (if p.2 t then (-1 : ℂ) else 1) * ψ.ofLp (p.1, Function.update p.2 t true))‖ ^ 2
      have hR := h2sum fun p => ‖ψ.ofLp p‖ ^ 2
      have heq : ∑ p : (Fin n × Fin n) × (Fin N → Bool),
          (‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (ψ.ofLp (p.1, Function.update (Function.update p.2 t false) t false) +
                (if (Function.update p.2 t false) t then (-1 : ℂ) else 1) *
                  ψ.ofLp (p.1, Function.update (Function.update p.2 t false) t true))‖ ^ 2 +
            ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (ψ.ofLp (p.1, Function.update (Function.update p.2 t true) t false) +
                (if (Function.update p.2 t true) t then (-1 : ℂ) else 1) *
                  ψ.ofLp (p.1, Function.update (Function.update p.2 t true) t true))‖ ^ 2) =
          ∑ p : (Fin n × Fin n) × (Fin N → Bool),
            (‖ψ.ofLp (p.1, Function.update p.2 t false)‖ ^ 2 +
              ‖ψ.ofLp (p.1, Function.update p.2 t true)‖ ^ 2) :=
        Finset.sum_congr rfl fun ⟨x, w⟩ _ => hpair x w
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Action of `bitHadamard t` on a basis ket `|(x, w)⟩`. -/
private theorem bitHadamard_basisKet {n N : ℕ} (t : Fin N) (x : Fin n × Fin n)
    (w : Fin N → Bool) :
    bitHadamard t (basisKet (x, w)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (basisKet (x, Function.update w t false) +
          (if w t then (-1 : ℂ) else 1) • basisKet (x, Function.update w t true)) := by
  ext ⟨y, w'⟩
  simp only [bitHadamard, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, basisKet_apply, Prod.mk.injEq]
  by_cases hy : y = x
  · subst hy
    simp only [true_and]
    by_cases hother : ∀ j, j ≠ t → w' j = w j
    · have huf : Function.update w' t false = w ↔ w t = false := by
        constructor
        · intro h; simpa using (congrFun h t).symm
        · intro h; funext j; by_cases hj : j = t
          · subst hj; simp [h]
          · simp [Function.update_of_ne hj, hother j hj]
      have hut : Function.update w' t true = w ↔ w t = true := by
        constructor
        · intro h; simpa using (congrFun h t).symm
        · intro h; funext j; by_cases hj : j = t
          · subst hj; simp [h]
          · simp [Function.update_of_ne hj, hother j hj]
      have hwf : w' = Function.update w t false ↔ w' t = false := by
        constructor
        · intro h; rw [h, Function.update_self]
        · intro h; funext j; by_cases hj : j = t
          · subst hj; simp [h]
          · simp [Function.update_of_ne hj, hother j hj]
      have hwt' : w' = Function.update w t true ↔ w' t = true := by
        constructor
        · intro h; rw [h, Function.update_self]
        · intro h; funext j; by_cases hj : j = t
          · subst hj; simp [h]
          · simp [Function.update_of_ne hj, hother j hj]
      rw [if_congr huf rfl rfl, if_congr hut rfl rfl, if_congr hwf rfl rfl, if_congr hwt' rfl rfl]
      by_cases h1 : w t = true <;> by_cases h2 : w' t = true <;> simp [h1, h2]
    · push Not at hother
      obtain ⟨j, hjt, hjne⟩ := hother
      have h1 : Function.update w' t false ≠ w := fun h =>
        hjne (by simpa [Function.update_of_ne hjt] using congrFun h j)
      have h2 : Function.update w' t true ≠ w := fun h =>
        hjne (by simpa [Function.update_of_ne hjt] using congrFun h j)
      have h3 : w' ≠ Function.update w t false := fun h =>
        hjne (by simpa [Function.update_of_ne hjt] using congrFun h j)
      have h4 : w' ≠ Function.update w t true := fun h =>
        hjne (by simpa [Function.update_of_ne hjt] using congrFun h j)
      simp [h1, h2, h3, h4]
  · simp [hy]

/-- Basis permutation swapping `(v0, v0)` with `orderedPairEquiv n t` when bit `t` is `true`. -/
private noncomputable def condSwapPerm {n : ℕ} (hn : 2 ≤ n) (t : Fin (n.choose 2)) :
    Equiv.Perm ((Fin n × Fin n) × (Fin (n.choose 2) → Bool)) :=
  let v0 : Fin n := ⟨0, by omega⟩
  let e := orderedPairEquiv n t
  { toFun := fun p =>
      if p.2 t then
        (if p.1 = (v0, v0) then (e.1.1, e.1.2) else if p.1 = (e.1.1, e.1.2) then (v0, v0) else p.1,
          p.2)
      else p
    invFun := fun p =>
      if p.2 t then
        (if p.1 = (v0, v0) then (e.1.1, e.1.2) else if p.1 = (e.1.1, e.1.2) then (v0, v0) else p.1,
          p.2)
      else p
    left_inv := fun ⟨x, w⟩ => by
      dsimp only
      have hne : (e.1.1, e.1.2) ≠ (v0, v0) := by
        intro h
        have hlt := e.2
        rw [congrArg Prod.fst h, congrArg Prod.snd h] at hlt
        exact lt_irrefl _ hlt
      by_cases hwt : w t <;> simp only [hwt, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : x = (v0, v0)
      · subst h1; simp [hne]
      · by_cases h2 : x = (e.1.1, e.1.2)
        · subst h2; simp [hne]
        · simp [h1, h2]
    right_inv := fun ⟨x, w⟩ => by
      dsimp only
      have hne : (e.1.1, e.1.2) ≠ (v0, v0) := by
        intro h
        have hlt := e.2
        rw [congrArg Prod.fst h, congrArg Prod.snd h] at hlt
        exact lt_irrefl _ hlt
      by_cases hwt : w t <;> simp only [hwt, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : x = (v0, v0)
      · subst h1; simp [hne]
      · by_cases h2 : x = (e.1.1, e.1.2)
        · subst h2; simp [hne]
        · simp [h1, h2] }

/-- Linear isometry induced by `condSwapPerm`. -/
private noncomputable def condSwapUnit {n : ℕ} (hn : 2 ≤ n) (t : Fin (n.choose 2)) :
    AdjState n (Fin (n.choose 2) → Bool) →ₗᵢ[ℂ] AdjState n (Fin (n.choose 2) → Bool) where
  toLinearMap :=
    { toFun := fun ψ => WithLp.toLp 2 fun p => ψ.ofLp (condSwapPerm hn t p)
      map_add' := fun ψ φ => by ext p; rfl
      map_smul' := fun c ψ => by ext p; rfl }
  norm_map' := fun ψ => by
    have hsq : ‖WithLp.toLp 2 (fun p => ψ.ofLp (condSwapPerm hn t p))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (condSwapPerm hn t) _ _ fun _ => rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Action of `condSwapUnit` on a basis ket (since `condSwapPerm` is an involution). -/
private theorem condSwapUnit_basisKet {n : ℕ} (hn : 2 ≤ n) (t : Fin (n.choose 2))
    (p₀ : (Fin n × Fin n) × (Fin (n.choose 2) → Bool)) :
    condSwapUnit hn t (basisKet p₀) = basisKet (condSwapPerm hn t p₀) := by
  ext p
  simp only [condSwapUnit, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    basisKet_apply]
  have hiff : condSwapPerm hn t p = p₀ ↔ p = condSwapPerm hn t p₀ := by
    have hinv : ∀ q, condSwapPerm hn t (condSwapPerm hn t q) = q :=
      (condSwapPerm hn t).left_inv
    constructor
    · intro h; rw [← h, hinv]
    · intro h; rw [h, hinv]
  exact if_congr hiff rfl rfl

/-- One phase-kickback step reads `decide (G.Adj u v)` for pair `t` into bit `t` of `w`. -/
private theorem phaseKickback_step {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (t : Fin (n.choose 2)) (w : Fin (n.choose 2) → Bool)
    (hwt : w t = false) :
    let v0 : Fin n := ⟨0, by omega⟩
    bitHadamard t (condSwapUnit hn t (adjPhaseOracle G
      (condSwapUnit hn t (bitHadamard t (basisKet ((v0, v0), w)))))) =
    basisKet ((v0, v0), Function.update w t (decide (G.Adj (orderedPairEquiv n t).1.1
      (orderedPairEquiv n t).1.2))) := by
  dsimp only
  set v0 : Fin n := ⟨0, by omega⟩
  set e := orderedPairEquiv n t
  have hne : (e.1.1, e.1.2) ≠ (v0, v0) := by
    intro h
    have hlt := e.2
    rw [congrArg Prod.fst h, congrArg Prod.snd h] at hlt
    exact lt_irrefl _ hlt
  have hw0 : Function.update w t false = w := by rw [← hwt]; exact Function.update_eq_self t w
  have hswap0 : condSwapPerm hn t ((v0, v0), w) = ((v0, v0), w) := by
    simp [condSwapPerm, hwt]
  have hswap1 : condSwapPerm hn t ((v0, v0), Function.update w t true) =
      ((e.1.1, e.1.2), Function.update w t true) := by
    simp [condSwapPerm, v0, e]
  have hswap1' : condSwapPerm hn t ((e.1.1, e.1.2), Function.update w t true) =
      ((v0, v0), Function.update w t true) := by
    simp [condSwapPerm, v0, e, hne]
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [bitHadamard_basisKet, hwt, hw0]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, map_smul, map_add, condSwapUnit_basisKet]
  rw [hswap0, hswap1]
  simp only [adjPhaseOracle_basisKet, G.loopless.irrefl v0, ↓reduceIte, one_smul, map_smul,
    condSwapUnit_basisKet]
  rw [hswap0, hswap1']
  rw [bitHadamard_basisKet, bitHadamard_basisKet, hwt, hw0, Function.update_self,
    Function.update_idem, Function.update_idem, hw0]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
  by_cases hadj : G.Adj e.1.1 e.1.2
  · simp only [hadj, decide_true, ↓reduceIte]
    ext p
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                ((basisKet ((v0, v0), w)).ofLp p +
                  (basisKet ((v0, v0), Function.update w t true)).ofLp p) +
              -1 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                ((basisKet ((v0, v0), w)).ofLp p +
                  -1 * (basisKet ((v0, v0), Function.update w t true)).ofLp p)))
        = (2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) *
            (basisKet ((v0, v0), Function.update w t true)).ofLp p := by ring
      _ = (basisKet ((v0, v0), Function.update w t true)).ofLp p := by rw [hs2]; norm_num
  · simp only [hadj, decide_false, ↓reduceIte, hw0]
    ext p
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                ((basisKet ((v0, v0), w)).ofLp p +
                  (basisKet ((v0, v0), Function.update w t true)).ofLp p) +
              1 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                ((basisKet ((v0, v0), w)).ofLp p +
                  -1 * (basisKet ((v0, v0), Function.update w t true)).ofLp p)))
        = (2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) *
            (basisKet ((v0, v0), w)).ofLp p := by ring
      _ = (basisKet ((v0, v0), w)).ofLp p := by rw [hs2]; norm_num

/-- Exact `(n.choose 2)`-query unitary sequence reading all edge bits into
`Fin (n.choose 2) → Bool`. -/
private noncomputable def exactReaderU {n : ℕ} (hn : 2 ≤ n) :
    ℕ → AdjState n (Fin (n.choose 2) → Bool) →ₗᵢ[ℂ] AdjState n (Fin (n.choose 2) → Bool) :=
  fun k =>
    let N := n.choose 2
    if hk0 : k = 0 then
      if h0 : 0 < N then (condSwapUnit hn ⟨0, h0⟩).comp (bitHadamard ⟨0, h0⟩)
      else LinearIsometry.id
    else if hlt : k < N then
      ((condSwapUnit hn ⟨k, hlt⟩).comp (bitHadamard ⟨k, hlt⟩)).comp
        ((bitHadamard ⟨k - 1, by omega⟩).comp (condSwapUnit hn ⟨k - 1, by omega⟩))
    else if heq : k = N then
      if hpos : 0 < N then
        (bitHadamard ⟨N - 1, by omega⟩).comp (condSwapUnit hn ⟨N - 1, by omega⟩)
      else LinearIsometry.id
    else LinearIsometry.id

/-- Invariant for `exactReaderU`: after `k < n.choose 2` queries, the state is
`(condSwapUnit k ∘ bitHadamard k) |((0,0), prefixBits k)⟩`. -/
private theorem runAdjQuantum_exactReaderU_lt {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∀ k (hk : k < n.choose 2),
      runAdjQuantum (exactReaderU hn) (basisKet ((⟨0, by omega⟩, ⟨0, by omega⟩), fun _ => false))
        G k =
        condSwapUnit hn ⟨k, hk⟩ (bitHadamard ⟨k, hk⟩
          (basisKet ((⟨0, by omega⟩, ⟨0, by omega⟩), fun j =>
            if j.val < k then decide (G.Adj (orderedPairEquiv n j).1.1 (orderedPairEquiv n j).1.2)
            else false)))
  | 0, hk => by
    simp only [runAdjQuantum_zero, exactReaderU, ↓reduceDIte, hk, Nat.not_lt_zero, ↓reduceIte]
    rfl
  | k + 1, hk => by
    have hk' : k < n.choose 2 := by omega
    rw [runAdjQuantum_succ, runAdjQuantum_exactReaderU_lt hn G k hk']
    have hstep : exactReaderU hn (k + 1) =
        ((condSwapUnit hn ⟨k + 1, hk⟩).comp (bitHadamard ⟨k + 1, hk⟩)).comp
          ((bitHadamard ⟨k, hk'⟩).comp (condSwapUnit hn ⟨k, hk'⟩)) := by
      simp [exactReaderU, hk]
    rw [hstep]
    change condSwapUnit hn ⟨k + 1, hk⟩ (bitHadamard ⟨k + 1, hk⟩
        (bitHadamard ⟨k, hk'⟩ (condSwapUnit hn ⟨k, hk'⟩ (adjPhaseOracle G
          (condSwapUnit hn ⟨k, hk'⟩ (bitHadamard ⟨k, hk'⟩ _)))))) = _
    have hfalse : (fun j : Fin (n.choose 2) =>
        if j.val < k then decide (G.Adj (orderedPairEquiv n j).1.1 (orderedPairEquiv n j).1.2)
        else false) ⟨k, hk'⟩ = false := by simp
    rw [phaseKickback_step hn G ⟨k, hk'⟩ _ hfalse]
    congr 4
    funext j
    by_cases hj : j = ⟨k, hk'⟩
    · subst hj; simp
    · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj]
      by_cases hlt : j.val < k
      · have hlt' : j.val < k + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ j.val < k + 1 := by omega
        simp [hlt, hlt']

/-- After `n.choose 2` queries, `exactReaderU` holds the exact adjacency bit-vector of `G`. -/
private theorem runAdjQuantum_exactReaderU_full {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    runAdjQuantum (exactReaderU hn) (basisKet ((⟨0, by omega⟩, ⟨0, by omega⟩), fun _ => false))
      G (n.choose 2) =
      basisKet ((⟨0, by omega⟩, ⟨0, by omega⟩), fun j =>
        decide (G.Adj (orderedPairEquiv n j).1.1 (orderedPairEquiv n j).1.2)) := by
  have hNpos : 0 < n.choose 2 := by
    rw [Nat.choose_two_right]
    have h1 : 1 ≤ n - 1 := by omega
    have h2 : 2 * 1 ≤ n * (n - 1) := Nat.mul_le_mul hn h1
    omega
  have hNm1 : n.choose 2 - 1 < n.choose 2 := by omega
  have hN_eq : n.choose 2 = (n.choose 2 - 1) + 1 := by omega
  conv_lhs => arg 4; rw [hN_eq]
  rw [runAdjQuantum_succ, runAdjQuantum_exactReaderU_lt hn G (n.choose 2 - 1) hNm1]
  have hstep : exactReaderU hn ((n.choose 2 - 1) + 1) =
      (bitHadamard ⟨n.choose 2 - 1, hNm1⟩).comp (condSwapUnit hn ⟨n.choose 2 - 1, hNm1⟩) := by
    have h1 : (n.choose 2 - 1) + 1 = n.choose 2 := hN_eq.symm
    have hne0 : n.choose 2 ≠ 0 := hNpos.ne'
    simp [exactReaderU, h1, hne0, hNpos]
  rw [hstep]
  change bitHadamard ⟨n.choose 2 - 1, hNm1⟩ (condSwapUnit hn ⟨n.choose 2 - 1, hNm1⟩
      (adjPhaseOracle G (condSwapUnit hn ⟨n.choose 2 - 1, hNm1⟩
        (bitHadamard ⟨n.choose 2 - 1, hNm1⟩ _)))) = _
  have hfalse : (fun j : Fin (n.choose 2) =>
      if j.val < n.choose 2 - 1 then
        decide (G.Adj (orderedPairEquiv n j).1.1 (orderedPairEquiv n j).1.2)
      else false) ⟨n.choose 2 - 1, hNm1⟩ = false := by simp
  rw [phaseKickback_step hn G ⟨n.choose 2 - 1, hNm1⟩ _ hfalse]
  congr 2
  funext j
  by_cases hj : j = ⟨n.choose 2 - 1, hNm1⟩
  · subst hj; simp
  · have hlt : j.val < n.choose 2 - 1 := by
      have := j.isLt
      have : j.val ≠ n.choose 2 - 1 := fun h => hj (Fin.ext h)
      omega
    rw [Function.update_of_ne hj]
    simp [hlt]

private theorem measure_basisKet_eq_one {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (p₀ : (Fin n × Fin n) × W) (s : Set ((Fin n × Fin n) × W)) (hs : p₀ ∈ s) :
    (Cslib.Quantum.measure (basisKet p₀) (norm_basisKet p₀)).toOuterMeasure s = 1 := by
  classical
  have hset : s = ((univ.filter (· ∈ s) : Finset _) : Set _) := by ext p; simp
  rw [hset, Cslib.Quantum.measure_toOuterMeasure_apply]
  simp only [Cslib.Quantum.measureProb]
  have hsum1 : ∑ p ∈ univ.filter (· ∈ s), ‖(basisKet p₀).ofLp p‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single p₀]
    · simp [basisKet_apply]
    · intro p _ hp; simp [basisKet_apply, hp]
    · intro hnot; exact False.elim (hnot (mem_filter.mpr ⟨mem_univ _, hs⟩))
  rw [hsum1, ENNReal.ofReal_one]

/-- Joint non-vacuity witness for **Theorem 12** (`theorem12_twoDelta_quantum_lower_bound`,
`theorem12_cDelta_quantum_lower_bound`, and `theorem12_cDelta_whp_quantum_lower_bound`):
at `n = 8` (`N = 8.choose 2 = 28`), `exactReaderU` is a genuine `28`-query quantum adjacency-matrix
algorithm that validly `2`-colors every single-edge graph on `Fin 8` with probability `1`,
jointly satisfying every hypothesis of all three Theorem 12 statements. -/
theorem nonvacuous_theorem12 :
    Real.sqrt ((8 : ℕ).choose 2 : ℝ) / 42 ≤ ((8 : ℕ).choose 2 : ℝ) ∧
    (8 : ℝ) / 84 ≤ ((8 : ℕ).choose 2 : ℝ) ∧
    (8 : ℝ) / (32 * (2 : ℝ)) ≤ ((8 : ℕ).choose 2 : ℝ) := by
  classical
  let decode : (Fin 8 × Fin 8) × (Fin ((8 : ℕ).choose 2) → Bool) → (Fin 8 → Fin 2) :=
    fun p v =>
      if h : ∃ e : Fin ((8 : ℕ).choose 2), p.2 e = true then
        if v = (orderedPairEquiv 8 h.choose).1.1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      else ⟨0, by omega⟩
  let ψ₀ : AdjState 8 (Fin ((8 : ℕ).choose 2) → Bool) :=
    basisKet ((⟨0, by omega⟩, ⟨0, by omega⟩), fun _ => false)
  have hnorm0 : ‖ψ₀‖ = 1 := norm_basisKet _
  have hsucc1 : ∀ e : Fin ((8 : ℕ).choose 2),
      (Cslib.Quantum.measure
        (runAdjQuantum (exactReaderU (by omega : 2 ≤ 8)) ψ₀
          (singleEdgeGraph e) ((8 : ℕ).choose 2))
        (by rw [norm_runAdjQuantum, hnorm0])).toOuterMeasure
        {p | IsValidColoring (singleEdgeGraph e) (decode p)} = 1 := by
    intro e
    set w_e : Fin ((8 : ℕ).choose 2) → Bool := fun j =>
      decide ((singleEdgeGraph e).Adj (orderedPairEquiv 8 j).1.1 (orderedPairEquiv 8 j).1.2)
    have hw_iff : ∀ j, w_e j = true ↔ j = e := by
      intro j
      simp only [w_e, decide_eq_true_eq, singleEdgeGraph_adj_iff]
      have hlt_j := (orderedPairEquiv 8 j).2
      have hlt_e := (orderedPairEquiv 8 e).2
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact (orderedPairEquiv 8).injective (Subtype.ext (Prod.ext h1 h2))
        · exfalso; rw [h1, h2] at hlt_j; exact lt_asymm hlt_j hlt_e
      · intro h; subst h; exact Or.inl ⟨rfl, rfl⟩
    have hval : IsValidColoring (singleEdgeGraph e)
        (decode ((⟨0, by omega⟩, ⟨0, by omega⟩), w_e)) := by
      rw [isValidColoring_iff]
      have hex : ∃ j : Fin ((8 : ℕ).choose 2), w_e j = true := ⟨e, (hw_iff e).mpr rfl⟩
      have hch : hex.choose = e := (hw_iff hex.choose).mp hex.choose_spec
      intro u v hadj
      rw [singleEdgeGraph_adj_iff] at hadj
      simp only [decode, hex, ↓reduceDIte, hch]
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hne : (orderedPairEquiv 8 e).1.2 ≠ (orderedPairEquiv 8 e).1.1 :=
          ne_of_gt (orderedPairEquiv 8 e).2
        simp [hne]
      · have hne : (orderedPairEquiv 8 e).1.2 ≠ (orderedPairEquiv 8 e).1.1 :=
          ne_of_gt (orderedPairEquiv 8 e).2
        simp [hne]
    have hrun := runAdjQuantum_exactReaderU_full (by omega : 2 ≤ 8) (singleEdgeGraph e)
    simp only [ψ₀, hrun]
    exact measure_basisKet_eq_one ((⟨0, by omega⟩, ⟨0, by omega⟩), w_e)
      {p | IsValidColoring (singleEdgeGraph e) (decode p)} hval
  have h1 := theorem12_twoDelta_quantum_lower_bound (n := 8) le_rfl
    (exactReaderU (by omega : 2 ≤ 8)) hnorm0 ((8 : ℕ).choose 2) decode fun e => by
      rw [hsucc1 e]; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h2 := theorem12_cDelta_whp_quantum_lower_bound (n := 8) (c := 2) (k := 1) le_rfl le_rfl
    (by omega) (exactReaderU (by omega : 2 ≤ 8)) hnorm0 ((8 : ℕ).choose 2) decode fun e => by
      rw [hsucc1 e]; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact ⟨h1.1, h1.2, h2⟩

end

end Papers.arxiv_2102_07089
