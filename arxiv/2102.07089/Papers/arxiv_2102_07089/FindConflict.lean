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

public import Papers.arxiv_2102_07089.Defs
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantum `Find-Conflict` Subroutine and Appendix A Analysis (§4 & Appendix A)

This module formalizes the quantum conflict-detection subroutine (`Find-Conflict`) of Section 4
(`main.tex:540–544`) and the analysis of Appendix A Algorithm 3 (`main.tex:628–648`) in the
quantum adjacency-matrix phase-oracle model (`runAdjQuantum`) from `Defs.lean`.

## Main definitions

* `Papers.arxiv_2102_07089.embedAdjState`, `Papers.arxiv_2102_07089.embedAdjUnitary`:
  isometric embedding of an unstructured-search quantum query algorithm (`Cslib.Quantum.State`)
  into the graph adjacency-matrix phase-oracle model (`AdjState`) for a fixed vertex `v` and
  candidate set `S ⊆ Fin n`, using the loopless diagonal entry `(v, v)` to realize the control bit.
* `Papers.arxiv_2102_07089.findConflictOneShot`: the `O(√|S|)`-query adjacency-matrix quantum
  algorithm (via `Cslib.Quantum.orSearch` / BBHT98) realizing the Claim at `main.tex:540–542`.
* `Papers.arxiv_2102_07089.findConflictStage`: a single `4 (⌊√|S|⌋ + 1)`-query stage (via
  `Cslib.Quantum.orStage`) with zero false positives and success probability at least `7/16`.
* `Papers.arxiv_2102_07089.findConflictAmplifiedPMF`: `R` independent repetitions of
  `findConflictStage` returning a boolean conflict indicator with zero false positives and false
  negative probability at most `(9/16)^R`.

## Main results

* `Papers.arxiv_2102_07089.runAdjQuantum_embed`: exact simulation identity between
  `runAdjQuantum` on the embedded isometries and `Cslib.Quantum.run` on the neighborhood indicator.
* `Papers.arxiv_2102_07089.findConflict_claim`: proof of the §4 Claim (`main.tex:540–542`) —
  at most `8 √|S| + 8` adjacency-matrix queries, zero false positives, genuine witness vertex
  `u ∈ S` with `G.Adj u v` upon acceptance, and success probability at least `175/256 > 2/3`.
* `Papers.arxiv_2102_07089.findConflictAmplifiedPMF_spec`: amplified `Find-Conflict`
  (`main.tex:543`) using `4 * R * (Nat.sqrt S.card + 1)` queries with zero false positives and
  false-negative probability at most `(9/16)^R`.
* `Papers.arxiv_2102_07089.appendix3_step1_counterexample` and
  `Papers.arxiv_2102_07089.appendix3_combined_counterexample`: compiling counterexamples on
  explicit `SimpleGraph` instances refuting the deterministic `t = 1, 2` iteration claim in
  Appendix A Algorithm 3 (`main.tex:632–648`), motivating the BBHT98 realization above.
-/

public section

namespace Papers.arxiv_2102_07089

open Finset Cslib.Quantum Cslib.BitString

/-! ### Part A: Isometric Embedding of `Cslib.Quantum.run` into `runAdjQuantum` -/

/-- Canonical enumeration `Fin S.card ≃ S` of a finset `S : Finset (Fin n)`. -/
noncomputable def finsetEnum {n : ℕ} (S : Finset (Fin n)) : Fin S.card ≃ S :=
  S.equivFin.symm

/-- Neighborhood indicator `x : Fin S.card → Bool` encoding adjacency to `v` in `G`. -/
noncomputable def adjIndicator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : Fin n) : Fin S.card → Bool :=
  fun i => decide (G.Adj (finsetEnum S i).val v)

/-- Injective basis map embedding `Fin S.card × Bool × W` into `(Fin n × Fin n) × (Fin S.card ×
Bool × W)`. When `b = true`, the queried matrix entry is `(enum i, v)`; when `b = false`, it is
the diagonal `(v, v)`, on which `adjPhaseOracle G` always acts as `+1` because `G` is loopless. -/
noncomputable def adjBasisEmbed {n : ℕ} {W : Type*} (S : Finset (Fin n)) (v : Fin n) :
    (Fin S.card × Bool × W) ↪ ((Fin n × Fin n) × (Fin S.card × Bool × W)) where
  toFun q := ((if q.2.1 then (finsetEnum S q.1).val else v, v), q)
  inj' _ _ h := (Prod.mk.inj h).2

/-- Coordinate formula for `adjBasisEmbed`. -/
theorem adjBasisEmbed_apply {n : ℕ} {W : Type*} (S : Finset (Fin n)) (v : Fin n)
    (q : Fin S.card × Bool × W) :
    adjBasisEmbed S v q = ((if q.2.1 then (finsetEnum S q.1).val else v, v), q) := by rfl

/-- Embed a state of `Cslib.Quantum.State S.card W` isometrically into
`AdjState n (Fin S.card × Bool × W)`. -/
noncomputable def embedAdjState {n : ℕ} {W : Type*} (S : Finset (Fin n)) (v : Fin n)
    (ψ : State S.card W) : AdjState n (Fin S.card × Bool × W) :=
  WithLp.toLp 2 fun p =>
    if p.1 = (if p.2.2.1 then (finsetEnum S p.2.1).val else v, v) then ψ.ofLp p.2 else 0

/-- Coordinate projection from `AdjState n (Fin S.card × Bool × W)` onto the embedded subspace
`State S.card W`. -/
noncomputable def projAdjState {n : ℕ} {W : Type*} (S : Finset (Fin n)) (v : Fin n)
    (φ : AdjState n (Fin S.card × Bool × W)) : State S.card W :=
  WithLp.toLp 2 fun q => φ.ofLp (adjBasisEmbed S v q)

/-- Coordinate formula for `embedAdjState`. -/
theorem embedAdjState_apply {n : ℕ} {W : Type*} (S : Finset (Fin n)) (v : Fin n)
    (ψ : State S.card W) (p : (Fin n × Fin n) × (Fin S.card × Bool × W)) :
    (embedAdjState S v ψ).ofLp p =
      if p.1 = (if p.2.2.1 then (finsetEnum S p.2.1).val else v, v) then ψ.ofLp p.2 else 0 := by
  rfl

/-- `embedAdjState` evaluated at an embedded basis element recovers `ψ.ofLp q`. -/
@[simp]
theorem embedAdjState_apply_embed {n : ℕ} {W : Type*} (S : Finset (Fin n)) (v : Fin n)
    (ψ : State S.card W) (q : Fin S.card × Bool × W) :
    (embedAdjState S v ψ).ofLp (adjBasisEmbed S v q) = ψ.ofLp q := by
  simp [embedAdjState_apply, adjBasisEmbed_apply]

/-- `projAdjState` is a left inverse to `embedAdjState`. -/
@[simp]
theorem projAdjState_embedAdjState {n : ℕ} {W : Type*} (S : Finset (Fin n)) (v : Fin n)
    (ψ : State S.card W) :
    projAdjState S v (embedAdjState S v ψ) = ψ := by
  ext q
  simp [projAdjState]

/-- `embedAdjState` preserves norms. -/
theorem norm_embedAdjState {n : ℕ} {W : Type*} [Fintype W] (S : Finset (Fin n)) (v : Fin n)
    (ψ : State S.card W) :
    ‖embedAdjState S v ψ‖ = ‖ψ‖ := by
  have h : ‖embedAdjState S v ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun q _ => ?_
    let target : Fin n × Fin n := (if q.2.1 then (finsetEnum S q.1).val else v, v)
    rw [Finset.sum_eq_single target]
    · simp [embedAdjState_apply, target]
    · intro x _ hx; simp [embedAdjState_apply, target, hx]
    · intro hnot; exact False.elim (hnot (mem_univ _))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Lift any linear isometry `U : State S.card W →ₗᵢ[ℂ] State S.card W` to a linear isometry on
`AdjState n (Fin S.card × Bool × W)` acting as `U` on the embedded subspace and as the identity on
its orthogonal complement. -/
noncomputable def embedAdjUnitary {n : ℕ} {W : Type*} [Fintype W] (S : Finset (Fin n)) (v : Fin n)
    (U : State S.card W →ₗᵢ[ℂ] State S.card W) :
    AdjState n (Fin S.card × Bool × W) →ₗᵢ[ℂ] AdjState n (Fin S.card × Bool × W) where
  toFun φ := WithLp.toLp 2 fun p =>
    if p.1 = (if p.2.2.1 then (finsetEnum S p.2.1).val else v, v) then
      (U (projAdjState S v φ)).ofLp p.2
    else φ.ofLp p
  map_add' φ₁ φ₂ := by
    ext p
    have hproj : projAdjState S v (φ₁ + φ₂) = projAdjState S v φ₁ + projAdjState S v φ₂ := rfl
    simp only [PiLp.add_apply, hproj, map_add]
    split_ifs <;> rfl
  map_smul' c φ := by
    ext p
    have hproj : projAdjState S v (c • φ) = c • projAdjState S v φ := rfl
    simp only [PiLp.smul_apply, hproj, map_smul, RingHom.id_apply]
    split_ifs <;> rfl
  norm_map' φ := by
    have h : ‖(WithLp.toLp 2 fun p : (Fin n × Fin n) × (Fin S.card × Bool × W) =>
        if p.1 = (if p.2.2.1 then (finsetEnum S p.2.1).val else v, v) then
          (U (projAdjState S v φ)).ofLp p.2
        else φ.ofLp p : AdjState n (Fin S.card × Bool × W))‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let tgt (q : Fin S.card × Bool × W) : Fin n × Fin n :=
        (if q.2.1 then (finsetEnum S q.1).val else v, v)
      have hsplit (f : (Fin n × Fin n) × (Fin S.card × Bool × W) → ℝ) :
          ∑ p, f p =
            (∑ q, f (tgt q, q)) + ∑ q, ∑ x ∈ univ.erase (tgt q), f (x, q) := by
        rw [Fintype.sum_prod_type_right, ← sum_add_distrib]
        refine sum_congr rfl fun q _ => (Finset.add_sum_erase univ (fun x => f (x, q))
          (mem_univ (tgt q))).symm
      rw [hsplit (f := fun p : (Fin n × Fin n) × (Fin S.card × Bool × W) =>
            ‖(if p.1 = tgt p.2 then (U (projAdjState S v φ)).ofLp p.2 else φ.ofLp p)‖ ^ 2),
        hsplit (f := fun p => ‖φ.ofLp p‖ ^ 2)]
      have h1 : (∑ q : Fin S.card × Bool × W,
          ‖(if tgt q = tgt q then (U (projAdjState S v φ)).ofLp q else φ.ofLp (tgt q, q))‖ ^ 2) =
          ∑ q : Fin S.card × Bool × W, ‖φ.ofLp (tgt q, q)‖ ^ 2 := by
        simp only [↓reduceIte]
        have hnorm := U.norm_map (projAdjState S v φ)
        have hsq : ‖U (projAdjState S v φ)‖ ^ 2 = ‖projAdjState S v φ‖ ^ 2 := by rw [hnorm]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
        exact hsq
      have h2 : (∑ q : Fin S.card × Bool × W, ∑ x ∈ univ.erase (tgt q),
          ‖(if x = tgt q then (U (projAdjState S v φ)).ofLp q else φ.ofLp (x, q))‖ ^ 2) =
          ∑ q : Fin S.card × Bool × W, ∑ x ∈ univ.erase (tgt q), ‖φ.ofLp (x, q)‖ ^ 2 := by
        refine sum_congr rfl fun q _ => sum_congr rfl fun x hx => ?_
        have hne : x ≠ tgt q := (mem_erase.mp hx).1
        simp only [hne, ↓reduceIte]
      rw [h1, h2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- `embedAdjUnitary U` intertwines with `embedAdjState`. -/
theorem embedAdjUnitary_embedAdjState {n : ℕ} {W : Type*} [Fintype W] (S : Finset (Fin n))
    (v : Fin n) (U : State S.card W →ₗᵢ[ℂ] State S.card W) (ψ : State S.card W) :
    embedAdjUnitary S v U (embedAdjState S v ψ) = embedAdjState S v (U ψ) := by
  ext p
  simp only [embedAdjUnitary, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, projAdjState_embedAdjState, embedAdjState_apply]
  split_ifs <;> rfl

/-- `adjPhaseOracle G` intertwines with `Cslib.Quantum.phaseOracle (adjIndicator G S v)` via
`embedAdjState`. -/
theorem adjPhaseOracle_embedAdjState {n : ℕ} {W : Type*} [Fintype W]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) (v : Fin n)
    (ψ : State S.card W) :
    adjPhaseOracle G (embedAdjState S v ψ) =
      embedAdjState S v (phaseOracle (adjIndicator G S v) ψ) := by
  ext ⟨x, i, b, w⟩
  rw [adjPhaseOracle_apply, embedAdjState_apply, embedAdjState_apply, phaseOracle_apply]
  by_cases hx : x = (if b then (finsetEnum S i).val else v, v)
  · subst hx
    simp only [↓reduceIte, adjIndicator]
    cases b
    · simp
    · simp
  · simp [hx]

/-- Exact simulation identity: running the embedded isometries in the quantum adjacency-matrix
query model (`runAdjQuantum`) produces the embedded state of `Cslib.Quantum.run` on the
neighborhood indicator `adjIndicator G S v`. -/
theorem runAdjQuantum_embed {n : ℕ} {W : Type*} [Fintype W] (S : Finset (Fin n)) (v : Fin n)
    (U : ℕ → State S.card W →ₗᵢ[ℂ] State S.card W) (ψ₀ : State S.card W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) :
    runAdjQuantum (fun s => embedAdjUnitary S v (U s)) (embedAdjState S v ψ₀) G t =
      embedAdjState S v (run U ψ₀ (adjIndicator G S v) t) := by
  induction t with
  | zero =>
    rw [runAdjQuantum_zero, run, embedAdjUnitary_embedAdjState]
  | succ t ih =>
    rw [runAdjQuantum_succ, run, ih, adjPhaseOracle_embedAdjState, embedAdjUnitary_embedAdjState]

/-- Measurement probability of any lifted event `A.map (adjBasisEmbed S v)` under `embedAdjState`
equals `measureProb ψ A`. -/
theorem measureProb_embedAdjState_map {n : ℕ} {W : Type*} (S : Finset (Fin n)) (v : Fin n)
    (ψ : State S.card W) (A : Finset (Fin S.card × Bool × W)) :
    measureProb (embedAdjState S v ψ) (A.map (adjBasisEmbed S v)) = measureProb ψ A := by
  simp only [measureProb, sum_map, embedAdjState_apply_embed]

/-- Measurement probability of any predicate depending only on the workspace coordinate `p.2` under
`embedAdjState` equals the corresponding probability under `ψ`. -/
theorem measureProb_embedAdjState_snd {n : ℕ} {W : Type*} [Fintype W] (S : Finset (Fin n))
    (v : Fin n) (ψ : State S.card W) (P : Fin S.card × Bool × W → Prop) [DecidablePred P] :
    measureProb (embedAdjState S v ψ)
        (univ.filter fun p : (Fin n × Fin n) × (Fin S.card × Bool × W) => P p.2) =
      measureProb ψ (univ.filter P) := by
  rw [measureProb, measureProb, sum_filter, sum_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun q _ => ?_
  let target : Fin n × Fin n := (if q.2.1 then (finsetEnum S q.1).val else v, v)
  rw [Finset.sum_eq_single target]
  · simp [embedAdjState_apply, target]
  · intro x _ hx; simp [embedAdjState_apply, target, hx]
  · intro hnot; exact False.elim (hnot (mem_univ _))

/-! ### Part B: `Find-Conflict` (Section 4 Claim, `main.tex:540–544`) -/

/-- Workspace type of the one-shot `Find-Conflict` quantum algorithm (`Cslib.Quantum.orSearch`
embedded into `AdjState`). -/
abbrev FindConflictWork (N : ℕ) : Type :=
  Fin N × Bool × ((Unit × Fin (orRange N)) × QueryBasis N (Unit × Fin (orRange N)))

/-- Isometries of one-shot `Find-Conflict` in the quantum adjacency-matrix query model. -/
noncomputable def findConflictOneShotU {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    ℕ → AdjState n (FindConflictWork S.card) →ₗᵢ[ℂ] AdjState n (FindConflictWork S.card) :=
  fun s => embedAdjUnitary S v (orSearch S.card s)

/-- Initial unit state of one-shot `Find-Conflict` in the quantum adjacency-matrix query model. -/
noncomputable def findConflictOneShotInit {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    AdjState n (FindConflictWork S.card) :=
  embedAdjState S v (orSearchInit S.card)

/-- Query count of one-shot `Find-Conflict`: `2 * orRange |S| = 8 (⌊√|S|⌋ + 1)`. -/
def findConflictOneShotQueries (m : ℕ) : ℕ :=
  orRange m + orRange m

/-- Classical post-processing decoder for one-shot `Find-Conflict`: returns `some u` with the
verified conflicting vertex `u ∈ S` when either of the two BBHT98 check stages accepts, and `none`
otherwise. -/
noncomputable def findConflictOneShotDecode {n : ℕ} (S : Finset (Fin n))
    (p : (Fin n × Fin n) × FindConflictWork S.card) : Option (Fin n) :=
  let (i, b, (_, q)) := p.2
  if b then some (finsetEnum S i).val
  else if q.ctrl then some (finsetEnum S q.index).val
  else none

/-- Every nonzero-amplitude outcome of `orStage` has `b = x i`. -/
private theorem orStage_ofLp_eq_zero_of_ne {N : ℕ} (hN : 0 < N) (x : Fin N → Bool)
    (i : Fin N) (b : Bool) (w : Unit × Fin (orRange N)) (hne : b ≠ x i) :
    (run (orStage N) (randomGroverInit N (orRange N)) x (orRange N)).ofLp (i, b, w) = 0 := by
  have hpos : 0 < orRange N := by unfold orRange; omega
  have hstep := run_check (T := orRange N - 1) (U := randomGrover N (orRange N))
    (ψ₀ := randomGroverInit N (orRange N)) (x := x)
    (fun i' w' => run_randomGrover_ctrl hN (by omega) x i' w') i b w
  rw [Nat.sub_add_cancel hpos] at hstep
  change (run (orStage N) (randomGroverInit N (orRange N)) x (orRange N)).ofLp (i, b, w) = _
    at hstep
  rw [hstep]
  simp [hne]

/-- **Section 4 Claim (`main.tex:540–542`)**: for any nonempty `S ⊆ Fin n` and `v : Fin n`,
`findConflictOneShot` runs in the quantum adjacency-matrix phase-oracle model (`runAdjQuantum`)
from a unit initial state, makes `8 (⌊√|S|⌋ + 1) ≤ 8 √|S| + 8` queries, never produces a false
positive (every outcome with nonzero probability returning `some u` satisfies `u ∈ S ∧ G.Adj u v`),
and finds a conflicting neighbor `u ∈ S` with probability at least `175/256 > 2/3` whenever one
exists (and returns `none` with probability `1` otherwise). -/
theorem findConflict_claim {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) (v : Fin n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let ψ := runAdjQuantum (findConflictOneShotU S v) (findConflictOneShotInit S v) G
      (findConflictOneShotQueries S.card)
    ‖findConflictOneShotInit S v‖ = 1 ∧
    (findConflictOneShotQueries S.card : ℝ) ≤ 8 * Real.sqrt S.card + 8 ∧
    (∀ p, ψ.ofLp p ≠ 0 → ∀ u, findConflictOneShotDecode S p = some u → u ∈ S ∧ G.Adj u v) ∧
    (∀ (_ : ∃ u ∈ S, G.Adj u v),
      (2 / 3 : ℝ) ≤ measureProb ψ
        (univ.filter fun p => ∃ u, findConflictOneShotDecode S p = some u ∧ u ∈ S ∧ G.Adj u v)) ∧
    (∀ (_ : ¬ ∃ u ∈ S, G.Adj u v),
      measureProb ψ (univ.filter fun p => findConflictOneShotDecode S p = none) = 1) := by
  classical
  dsimp only
  have hN : 0 < S.card := hS.card_pos
  have hnorm_init : ‖findConflictOneShotInit S v‖ = 1 := by
    rw [findConflictOneShotInit, norm_embedAdjState, norm_orSearchInit hN]
  have hq_le : (findConflictOneShotQueries S.card : ℝ) ≤ 8 * Real.sqrt S.card + 8 :=
    (orSearch_spec hN).2.1
  have hsim : runAdjQuantum (findConflictOneShotU S v) (findConflictOneShotInit S v) G
      (findConflictOneShotQueries S.card) =
      embedAdjState S v
        (run (orSearch S.card) (orSearchInit S.card) (adjIndicator G S v)
          (orRange S.card + orRange S.card)) :=
    runAdjQuantum_embed S v (orSearch S.card) (orSearchInit S.card) G
      (orRange S.card + orRange S.card)
  have hsound : ∀ p,
      (runAdjQuantum (findConflictOneShotU S v) (findConflictOneShotInit S v) G
        (findConflictOneShotQueries S.card)).ofLp p ≠ 0 →
      ∀ u, findConflictOneShotDecode S p = some u → u ∈ S ∧ G.Adj u v := by
    intro ⟨x, i, b, w, q⟩ hne u hdec
    rw [hsim, embedAdjState_apply] at hne
    have hamp : (run (orSearch S.card) (orSearchInit S.card) (adjIndicator G S v)
        (orRange S.card + orRange S.card)).ofLp (i, b, w, q) ≠ 0 := by
      intro h0; exact hne (by simp [h0])
    rw [orSearch, orSearchInit, run_twice] at hamp
    have h1 : (run (orStage S.card) (randomGroverInit S.card (orRange S.card))
        (adjIndicator G S v) (orRange S.card)).ofLp (i, b, w) ≠ 0 := left_ne_zero_of_mul hamp
    have h2 : (run (orStage S.card) (randomGroverInit S.card (orRange S.card))
        (adjIndicator G S v) (orRange S.card)).ofLp (QueryBasis.equiv q) ≠ 0 :=
      right_ne_zero_of_mul hamp
    simp only [findConflictOneShotDecode] at hdec
    by_cases hb : b = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at hdec
      subst hdec
      have hind : adjIndicator G S v i = true := by
        by_contra hf
        exact h1 (orStage_ofLp_eq_zero_of_ne hN (adjIndicator G S v) i b w
          (by rw [hb]; exact Ne.symm hf))
      exact ⟨(finsetEnum S i).2, of_decide_eq_true hind⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hdec
      by_cases hqc : q.ctrl = true
      · simp only [hqc, ↓reduceIte, Option.some.injEq] at hdec
        subst hdec
        have hind : adjIndicator G S v q.index = true := by
          by_contra hf
          have hzero := orStage_ofLp_eq_zero_of_ne hN (adjIndicator G S v) q.index q.ctrl q.work
            (by rw [hqc]; exact Ne.symm hf)
          exact h2 hzero
        exact ⟨(finsetEnum S q.index).2, of_decide_eq_true hind⟩
      · simp [hqc] at hdec
  have hacc_eq : measureProb
      (runAdjQuantum (findConflictOneShotU S v) (findConflictOneShotInit S v) G
        (findConflictOneShotQueries S.card))
      (univ.filter fun p => (findConflictOneShotDecode S p).isSome) =
      measureProb (run (orSearch S.card) (orSearchInit S.card) (adjIndicator G S v)
        (orRange S.card + orRange S.card)) (orAccept S.card) := by
    rw [hsim]
    have hpred : (univ.filter fun p : (Fin n × Fin n) × FindConflictWork S.card =>
        (findConflictOneShotDecode S p).isSome) =
        univ.filter fun p : (Fin n × Fin n) × FindConflictWork S.card =>
          p.2.2.1 = true ∨ p.2.2.2.2.ctrl = true := by
      ext ⟨x, i, b, w, q⟩
      simp only [mem_filter, mem_univ, true_and]
      cases b <;> cases hqc : q.ctrl <;> simp [findConflictOneShotDecode, hqc]
    rw [hpred, measureProb_embedAdjState_snd S v _
      (P := fun q : FindConflictWork S.card => q.2.1 = true ∨ q.2.2.2.ctrl = true)]
    rfl
  refine ⟨hnorm_init, hq_le, hsound, ?_, ?_⟩
  · intro hex
    have hex_ind : ∃ i : Fin S.card, adjIndicator G S v i = true := by
      obtain ⟨u, huS, hadj⟩ := hex
      refine ⟨(finsetEnum S).symm ⟨u, huS⟩, ?_⟩
      simp [adjIndicator, hadj]
    have hge : (2 / 3 : ℝ) ≤ measureProb
        (run (orSearch S.card) (orSearchInit S.card) (adjIndicator G S v)
          (orRange S.card + orRange S.card)) (orAccept S.card) := by
      have habs := abs_measureProb_run_orSearch_sub_le hN (adjIndicator G S v)
      rw [Cslib.threshold_one_right] at habs
      simp only [hex_ind, decide_true, bitVal_true] at habs
      linarith [(abs_le.mp habs).1]
    rw [← hacc_eq] at hge
    refine hge.trans (le_of_eq (Eq.symm ?_))
    simp only [measureProb]
    refine Finset.sum_subset (fun p hp => by
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      obtain ⟨u, hdec, _, _⟩ := hp
      simp [hdec]) fun p hp hnot => ?_
    simp only [mem_filter, mem_univ, true_and] at hp hnot
    obtain ⟨u, hdec⟩ := Option.isSome_iff_exists.mp hp
    by_cases h0 : (runAdjQuantum (findConflictOneShotU S v) (findConflictOneShotInit S v) G
        (findConflictOneShotQueries S.card)).ofLp p = 0
    · simp [h0]
    · exact False.elim (hnot ⟨u, hdec, hsound p h0 u hdec⟩)
  · intro hno
    have hno_ind : ¬ ∃ i : Fin S.card, adjIndicator G S v i = true := by
      rintro ⟨i, hi⟩
      exact hno ⟨(finsetEnum S i).val, (finsetEnum S i).2, of_decide_eq_true hi⟩
    have hacc0 : measureProb
        (run (orSearch S.card) (orSearchInit S.card) (adjIndicator G S v)
          (orRange S.card + orRange S.card)) (orAccept S.card) = 0 := by
      rw [measureProb_run_orSearch hN]
      have hw : weight (adjIndicator G S v) = 0 := by
        rw [weight, card_eq_zero, filter_eq_empty_iff]
        intro i _ hi
        exact hno_ind ⟨i, hi⟩
      simp [hw, searchAngle_zero]
    rw [← hacc_eq] at hacc0
    have hcompl : (univ.filter fun p : (Fin n × Fin n) × FindConflictWork S.card =>
        findConflictOneShotDecode S p = none) =
        (univ.filter fun p : (Fin n × Fin n) × FindConflictWork S.card =>
          (findConflictOneShotDecode S p).isSome)ᶜ := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_compl]
      cases findConflictOneShotDecode S p <;> simp
    rw [hcompl, measureProb_compl, norm_runAdjQuantum, hnorm_init, hacc0]
    norm_num

/-! ### Part C: Single-Stage & Amplified `Find-Conflict` (`main.tex:543`) -/

/-- Workspace type of a single `Find-Conflict` BBHT98 stage (`Cslib.Quantum.orStage` embedded into
`AdjState`). -/
abbrev FindConflictStageWork (N : ℕ) : Type :=
  Fin N × Bool × (Unit × Fin (orRange N))

/-- Isometries of one `Find-Conflict` stage (`orRange |S|` quantum adjacency-matrix queries). -/
noncomputable def findConflictStageU {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    ℕ → AdjState n (FindConflictStageWork S.card) →ₗᵢ[ℂ]
      AdjState n (FindConflictStageWork S.card) :=
  fun s => embedAdjUnitary S v (orStage S.card s)

/-- Initial unit state of one `Find-Conflict` stage. -/
noncomputable def findConflictStageInit {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    AdjState n (FindConflictStageWork S.card) :=
  embedAdjState S v (randomGroverInit S.card (orRange S.card))

/-- Initial state of `findConflictStage` is a unit vector whenever `S` is nonempty. -/
theorem norm_findConflictStageInit {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) (v : Fin n) :
    ‖findConflictStageInit S v‖ = 1 := by
  have hpos : 0 < orRange S.card := by unfold orRange; omega
  rw [findConflictStageInit, norm_embedAdjState, norm_randomGroverInit hS.card_pos hpos]

/-- Outcome `PMF Bool` of one `findConflictStage` execution measured via `Cslib.Quantum.measure`
(returns `false` with certainty on empty `S`, using `0` queries). -/
noncomputable def findConflictStagePMF {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (v : Fin n) : PMF Bool :=
  if hS : S.Nonempty then
    (Cslib.Quantum.measure
      (runAdjQuantum (findConflictStageU S v) (findConflictStageInit S v) G (orRange S.card))
      (by rw [norm_runAdjQuantum, norm_findConflictStageInit S hS v])).map
      (fun p => p.2.2.1)
  else
    PMF.pure false

/-- Acceptance probability of one `findConflictStagePMF` call: `0` when no conflict exists, and
at least `7/16` when a conflict exists. -/
theorem findConflictStagePMF_spec {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (v : Fin n) :
    ((¬ ∃ u ∈ S, G.Adj u v) → findConflictStagePMF G S v true = 0) ∧
    ((∃ u ∈ S, G.Adj u v) → ENNReal.ofReal (7 / 16) ≤ findConflictStagePMF G S v true) := by
  classical
  by_cases hS : S.Nonempty
  · have hN : 0 < S.card := hS.card_pos
    have hnorm : ‖runAdjQuantum (findConflictStageU S v) (findConflictStageInit S v) G
        (orRange S.card)‖ = 1 := by
      rw [norm_runAdjQuantum, norm_findConflictStageInit S hS v]
    have hpmf_true : findConflictStagePMF G S v true =
        ENNReal.ofReal (measureProb
          (run (orStage S.card) (randomGroverInit S.card (orRange S.card))
            (adjIndicator G S v) (orRange S.card))
          (univ.filter fun (_, b, _) => b = true)) := by
      unfold findConflictStagePMF
      split_ifs
      have hmap : ((Cslib.Quantum.measure
          (runAdjQuantum (findConflictStageU S v) (findConflictStageInit S v) G (orRange S.card))
          hnorm).map (fun p => p.2.2.1)) true =
          (Cslib.Quantum.measure
            (runAdjQuantum (findConflictStageU S v) (findConflictStageInit S v) G (orRange S.card))
            hnorm).toOuterMeasure
            ↑(univ.filter fun p : (Fin n × Fin n) × FindConflictStageWork S.card =>
              p.2.2.1 = true) := by
        rw [PMF.map_apply, PMF.toOuterMeasure_apply_fintype]
        rw [tsum_eq_sum (s := univ) (fun _ h => False.elim (h (mem_univ _)))]
        refine sum_congr rfl fun p _ => ?_
        by_cases hb : p.2.2.1 = true <;> simp [Set.indicator, hb]
      rw [hmap, Cslib.Quantum.measure_toOuterMeasure_apply]
      congr 1
      have hsim : runAdjQuantum (findConflictStageU S v) (findConflictStageInit S v) G
          (orRange S.card) =
          embedAdjState S v (run (orStage S.card) (randomGroverInit S.card (orRange S.card))
            (adjIndicator G S v) (orRange S.card)) :=
        runAdjQuantum_embed S v (orStage S.card) (randomGroverInit S.card (orRange S.card)) G
          (orRange S.card)
      rw [hsim, measureProb_embedAdjState_snd S v _
        (P := fun q : FindConflictStageWork S.card => q.2.1 = true)]
    constructor
    · intro hno
      rw [hpmf_true, measureProb_run_orStage hN]
      have h0 : ∑ i with adjIndicator G S v i = true,
          regProb (run (randomGrover S.card (orRange S.card))
            (randomGroverInit S.card (orRange S.card)) (adjIndicator G S v)
            (orRange S.card - 1)) i = 0 :=
        Finset.sum_eq_zero fun i hi =>
          False.elim (hno ⟨(finsetEnum S i).val, (finsetEnum S i).2,
            of_decide_eq_true (mem_filter.mp hi).2⟩)
      simp [h0]
    · intro ⟨u, huS, hadj⟩
      rw [hpmf_true, measureProb_run_orStage hN]
      refine ENNReal.ofReal_le_ofReal ?_
      have hex : ∃ i : Fin S.card, adjIndicator G S v i = true :=
        ⟨(finsetEnum S).symm ⟨u, huS⟩, by simp [adjIndicator, hadj]⟩
      have hge := le_sum_regProb_run_randomGrover hN (m := orRange S.card) (c := 4) (by norm_num)
        (by
          have h' : (S.card : ℝ) ≤ ((Nat.sqrt S.card + 1 : ℕ) : ℝ) ^ 2 := by
            exact_mod_cast (Nat.lt_succ_sqrt' S.card).le
          calc (4 : ℝ) ^ 2 * S.card ≤ 4 ^ 2 * ((Nat.sqrt S.card + 1 : ℕ) : ℝ) ^ 2 := by gcongr
            _ = (orRange S.card : ℝ) ^ 2 := by
              simp only [orRange, Nat.cast_mul, Nat.cast_ofNat]; ring)
        (adjIndicator G S v) hex
      linarith
  · constructor
    · intro _
      unfold findConflictStagePMF
      split_ifs
      simp
    · intro ⟨u, huS, _⟩
      exact False.elim (hS ⟨u, huS⟩)

/-- `R` independent repetitions of `findConflictStagePMF` returning `true` iff at least one stage
reports a conflict (`Find-Conflict` amplified, `main.tex:543`). Uses `R * orRange |S|` quantum
adjacency-matrix queries in the worst case (`0` when `S = ∅`). -/
noncomputable def findConflictAmplifiedPMF {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (v : Fin n) : ℕ → PMF Bool
  | 0 => PMF.pure false
  | R + 1 =>
    (findConflictStagePMF G S v).bind fun b =>
      if b then PMF.pure true else findConflictAmplifiedPMF G S v R

/-- Query count of `findConflictAmplifiedPMF` for `R` repetitions on a set of size `m`. -/
def findConflictAmplifiedQueries (R m : ℕ) : ℕ :=
  R * orRange m

/-- Amplified `Find-Conflict` query count identity: `4 * R * (Nat.sqrt m + 1)`. -/
theorem findConflictAmplifiedQueries_eq (R m : ℕ) :
    findConflictAmplifiedQueries R m = 4 * R * (Nat.sqrt m + 1) := by
  unfold findConflictAmplifiedQueries orRange; ring

/-- **Amplified `Find-Conflict` specification (`main.tex:543`)**: `R` independent repetitions have
zero false positives and false-negative probability at most `(9/16)^R`. -/
theorem findConflictAmplifiedPMF_spec {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (v : Fin n) (R : ℕ) :
    ((¬ ∃ u ∈ S, G.Adj u v) → findConflictAmplifiedPMF G S v R true = 0) ∧
    ((∃ u ∈ S, G.Adj u v) →
      findConflictAmplifiedPMF G S v R false ≤ ENNReal.ofReal ((9 / 16 : ℝ) ^ R)) := by
  induction R with
  | zero =>
    constructor
    · intro _; simp [findConflictAmplifiedPMF]
    · intro _; simp [findConflictAmplifiedPMF]
  | succ R ih =>
    have hstage := findConflictStagePMF_spec G S v
    have hsum1 : findConflictStagePMF G S v true + findConflictStagePMF G S v false = 1 := by
      have ht := (findConflictStagePMF G S v).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at ht
      exact ht
    constructor
    · intro hno
      unfold findConflictAmplifiedPMF
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp [hstage.1 hno, ih.1 hno]
    · intro hex
      unfold findConflictAmplifiedPMF
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [↓reduceIte, PMF.pure_apply, Bool.false_eq_true, mul_zero, zero_add]
      have hfalse_le : findConflictStagePMF G S v false ≤ ENNReal.ofReal (9 / 16 : ℝ) := by
        have htrue_ge := hstage.2 hex
        have hadd : ENNReal.ofReal (7 / 16) + ENNReal.ofReal (9 / 16) = 1 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        have hle : findConflictStagePMF G S v false = 1 - findConflictStagePMF G S v true :=
          (ENNReal.sub_eq_of_eq_add (PMF.apply_ne_top _ _) (by rw [add_comm, hsum1])).symm
        rw [hle, ← hadd]
        exact tsub_le_tsub_left htrue_ge _ |>.trans_eq
          (ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top)
      calc findConflictStagePMF G S v false * findConflictAmplifiedPMF G S v R false
          ≤ ENNReal.ofReal (9 / 16 : ℝ) * ENNReal.ofReal ((9 / 16 : ℝ) ^ R) :=
            mul_le_mul' hfalse_le (ih.2 hex)
        _ = ENNReal.ofReal ((9 / 16 : ℝ) ^ (R + 1)) := by
            rw [← ENNReal.ofReal_mul (by norm_num), pow_succ']

/-! ### Part D: Counterexamples to Appendix A Algorithm 3 (`main.tex:632–648`) -/

/-- Exact success probability of a single deterministic `k`-iteration Grover search in Appendix A
Algorithm 3 (`main.tex:636–642`), evaluated inside the quantum adjacency-matrix query model
`runAdjQuantum` on graph `G`, vertex `v`, and subset `S`. -/
noncomputable def appendix3StepProb {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : Fin n) (k : ℕ) : ℝ :=
  measureProb
    (runAdjQuantum (fun s => embedAdjUnitary S v (grover S.card s))
      (embedAdjState S v (uniform S.card)) G k)
    (univ.filter fun p => G.Adj (finsetEnum S p.2.1).val v)

/-- Closed-form formula `sin²((2 k + 1) θ)` for `appendix3StepProb` via `runAdjQuantum_embed`
and `Cslib.Quantum.sum_regProb_run_grover`. -/
theorem appendix3StepProb_eq_sin_sq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (hS : S.Nonempty) (v : Fin n) (k : ℕ) :
    appendix3StepProb G S v k =
      Real.sin ((2 * (k : ℝ) + 1) * searchAngle S.card (S.filter fun u => G.Adj u v).card) ^ 2 := by
  rw [appendix3StepProb, runAdjQuantum_embed,
    measureProb_embedAdjState_snd S v _
      (P := fun q : Fin S.card × Bool × Unit => G.Adj (finsetEnum S q.1).val v)]
  have hwt : weight (adjIndicator G S v) = (S.filter fun u => G.Adj u v).card := by
    rw [weight]
    refine Finset.card_bij (fun i _ => (finsetEnum S i).val) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, adjIndicator, decide_eq_true_eq] at hi ⊢
      exact ⟨(finsetEnum S i).2, hi⟩
    · intro i₁ _ i₂ _ h
      exact (finsetEnum S).injective (Subtype.ext h)
    · intro u hu
      rw [mem_filter] at hu
      refine ⟨(finsetEnum S).symm ⟨u, hu.1⟩, ?_, by simp⟩
      simp [adjIndicator, hu.2]
  have hsum : measureProb (run (grover S.card) (uniform S.card) (adjIndicator G S v) k)
      (univ.filter fun q : Fin S.card × Bool × Unit => G.Adj (finsetEnum S q.1).val v) =
      ∑ i with adjIndicator G S v i = true,
        regProb (run (grover S.card) (uniform S.card) (adjIndicator G S v) k) i := by
    simp only [measureProb, regProb_eq_sum, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : G.Adj (finsetEnum S i).val v
    · simp [adjIndicator, h]
    · simp [adjIndicator, h]
  rw [hsum, sum_regProb_run_grover hS.card_pos, hwt]

/-- Combined success probability of the two independent iterations `k₁, k₂` in Appendix A
Algorithm 3 (`main.tex:635–643`): `1 - (1 - p₁)(1 - p₂)`. -/
noncomputable def appendix3CombinedProb {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : Fin n) (k₁ k₂ : ℕ) : ℝ :=
  1 - (1 - appendix3StepProb G S v k₁) * (1 - appendix3StepProb G S v k₂)

/-- Star graph on `N + 1` vertices where vertex `N` is adjacent to the first `t₀ ≤ N` vertices
`0, ..., t₀ - 1` (and no other edges exist). -/
def conflictStarGraph (N t₀ : ℕ) (ht₀ : t₀ ≤ N) : SimpleGraph (Fin (N + 1)) where
  Adj u w := (u.val = N ∧ w.val < t₀) ∨ (w.val = N ∧ u.val < t₀)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

instance (N t₀ : ℕ) (ht₀ : t₀ ≤ N) : DecidableRel (conflictStarGraph N t₀ ht₀).Adj :=
  fun u w => inferInstanceAs (Decidable ((u.val = N ∧ w.val < t₀) ∨ (w.val = N ∧ u.val < t₀)))

/-- Tight bounds on `θ = arcsin(1/100)`: `1/100 ≤ θ < 10001/1000000`. -/
private theorem arcsin_one_hundredth_bounds :
    (1 / 100 : ℝ) ≤ Real.arcsin (1 / 100) ∧ Real.arcsin (1 / 100) < 10001 / 1000000 := by
  have h1 : (1 / 100 : ℝ) ≤ Real.arcsin (1 / 100) := by
    have hnn : 0 ≤ Real.arcsin (1 / 100) := Real.arcsin_nonneg.mpr (by norm_num)
    have hsin : Real.sin (Real.arcsin (1 / 100)) = 1 / 100 :=
      Real.sin_arcsin (by norm_num) (by norm_num)
    linarith [Real.sin_le hnn]
  have h2 : Real.arcsin (1 / 100) < 10001 / 1000000 := by
    have hu_pos : (0 : ℝ) < 10001 / 1000000 := by norm_num
    have hgt : (10001 / 1000000 : ℝ) - (10001 / 1000000) ^ 3 / 6 <
        Real.sin (10001 / 1000000) := Real.sin_gt_sub_cube hu_pos
    have hlt_sin : (1 / 100 : ℝ) < Real.sin (10001 / 1000000) := by
      have hnum : (1 / 100 : ℝ) < (10001 / 1000000 : ℝ) - (10001 / 1000000) ^ 3 / 6 := by norm_num
      linarith
    have hu_mem : (10001 / 1000000 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [Real.pi_gt_three]
    have hmono := Real.arcsin_lt_arcsin (by norm_num) hlt_sin (Real.sin_le_one _)
    rwa [Real.arcsin_sin hu_mem.1 hu_mem.2] at hmono
  exact ⟨h1, h2⟩

/-- Helper: `|sin x| ≤ |x - m * π|` for any integer `m : ℤ`. -/
private theorem abs_sin_le_abs_sub_int_mul_pi (x : ℝ) (m : ℤ) :
    |Real.sin x| ≤ |x - (m : ℝ) * Real.pi| := by
  have hsin : |Real.sin x| = |Real.sin (x - (m : ℝ) * Real.pi)| := by
    have h1 : x = (x - (m : ℝ) * Real.pi) + (m : ℝ) * Real.pi := by ring
    conv_lhs => rw [h1, Real.sin_add_int_mul_pi]
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin]
  exact Real.abs_sin_le_abs

/-- The hub vertex `N : Fin (N + 1)` of `conflictStarGraph N t₀`. -/
def conflictStarCenter (N : ℕ) : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩

/-- The `N` non-hub vertices `univ.erase (conflictStarCenter N)` of `conflictStarGraph N t₀`. -/
def conflictStarOthers (N : ℕ) : Finset (Fin (N + 1)) := univ.erase (conflictStarCenter N)

/-- On `conflictStarGraph N t₀ ht₀`, `conflictStarOthers N` has cardinality `N`, excludes
`conflictStarCenter N`, and contains `t₀` conflicting neighbors of `conflictStarCenter N`. -/
theorem conflictStarGraph_counts {N t₀ : ℕ} (ht₀ : t₀ ≤ N) :
    conflictStarCenter N ∉ conflictStarOthers N ∧
    (conflictStarOthers N).card = N ∧
    ((conflictStarOthers N).filter fun u =>
      (conflictStarGraph N t₀ ht₀).Adj u (conflictStarCenter N)).card = t₀ := by
  let v : Fin (N + 1) := conflictStarCenter N
  refine ⟨notMem_erase v univ, by simp [conflictStarOthers, card_erase_of_mem], ?_⟩
  have hbij : ((univ.erase v).filter fun u => (conflictStarGraph N t₀ ht₀).Adj u v).card =
      (univ : Finset (Fin t₀)).card := by
    refine Finset.card_bij (fun u hu => ⟨u.val, by
      simp only [mem_filter, mem_erase, mem_univ, and_true, conflictStarGraph,
        conflictStarCenter, v] at hu
      rcases hu.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact False.elim (hu.1 (Fin.ext h1))
      · exact h2⟩) (fun _ _ => mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin t₀ → ℕ) h))
      (fun b _ => ⟨⟨b.val, by omega⟩, ?_, rfl⟩)
    simp only [mem_filter, mem_erase, mem_univ, and_true, conflictStarGraph,
      conflictStarCenter, v]
    refine ⟨fun h => ?_, Or.inr ⟨trivial, b.isLt⟩⟩
    have hval := congrArg Fin.val h
    dsimp only at hval
    omega
  rw [conflictStarOthers, hbij, card_univ, Fintype.card_fin]

/-- **Counterexample 1 to Appendix A Algorithm 3 (`main.tex:647`)**: on the concrete graph
`conflictStarGraph 40000 4` (`|S| = 40000`, `v ∉ S`, `t₀ = 4 > 2` conflicts), the `t = 1` search
using `k₁ = ⌊(π/4) √|S|⌋ = 157` (or `⌈(π/4) √|S|⌉ = 158`) has Grover success probability strictly
below `1/100 < 1/2`, refuting the proof claim at `main.tex:647` that each of `t = 1, 2` succeeds
with probability at least `1/2` whenever `t₀ > 2`. -/
theorem appendix3_step1_counterexample :
    let G := conflictStarGraph 40000 4 (by omega)
    let v := conflictStarCenter 40000
    let S := conflictStarOthers 40000
    v ∉ S ∧ S.card = 40000 ∧ (S.filter fun u => G.Adj u v).card = 4 ∧
    Nat.floor ((Real.pi / 4) * Real.sqrt (S.card : ℝ)) = 157 ∧
    ∀ k₁, (k₁ = 157 ∨ k₁ = 158) → appendix3StepProb G S v k₁ < 1 / 100 := by
  dsimp only
  have hc := conflictStarGraph_counts (N := 40000) (t₀ := 4) (by omega)
  refine ⟨hc.1, hc.2.1, hc.2.2, ?_, ?_⟩
  · rw [hc.2.1]
    have hsq : Real.sqrt ((40000 : ℕ) : ℝ) = 200 := by
      push_cast; rw [show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]
  · intro k₁ hk₁
    have hS : (conflictStarOthers 40000).Nonempty := card_pos.mp (by rw [hc.2.1]; omega)
    rw [appendix3StepProb_eq_sin_sq _ _ hS, hc.2.1, hc.2.2]
    have hθ : searchAngle 40000 4 = Real.arcsin (1 / 100) := by
      unfold searchAngle
      congr 1
      push_cast
      rw [show (4 : ℝ) / 40000 = (1 / 100 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hθ]
    obtain ⟨hlo, hhi⟩ := arcsin_one_hundredth_bounds
    have hpi_lo := Real.pi_gt_d4
    have hpi_hi := Real.pi_lt_d4
    have habs : |Real.sin ((2 * (k₁ : ℝ) + 1) * Real.arcsin (1 / 100))| < 1 / 10 := by
      refine lt_of_le_of_lt (abs_sin_le_abs_sub_int_mul_pi _ 1) ?_
      rw [Int.cast_one, one_mul, abs_lt]
      rcases hk₁ with rfl | rfl <;> (push_cast; constructor <;> linarith)
    have hsq : Real.sin ((2 * (k₁ : ℝ) + 1) * Real.arcsin (1 / 100)) ^ 2 < (1 / 10 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin ((2 * (k₁ : ℝ) + 1) *
        Real.arcsin (1 / 100)))]) habs
    linarith [show (1 / 10 : ℝ) ^ 2 = 1 / 100 by norm_num]

/-- **Counterexample 2 to Appendix A Algorithm 3 (`main.tex:632–648`)**: on the concrete graph
`conflictStarGraph 1960000 196` (`|S| = 1960000`, `v ∉ S`, `t₀ = 196 > 2` conflicts), for ALL
choices `k₁ ∈ {1099, 1100}` (covering `⌊(π/4) √|S|⌋ = 1099` and `⌈(π/4) √|S|⌉ = 1100`) and
`k₂ ∈ {777, 778}` (covering `⌊(π/4) √(|S|/2)⌋ = 777` and `⌈(π/4) √(|S|/2)⌉ = 778`), the combined
two-stage success probability of Appendix A Algorithm 3 is strictly below `1/20 < 2/3`. -/
theorem appendix3_combined_counterexample :
    let G := conflictStarGraph 1960000 196 (by omega)
    let v := conflictStarCenter 1960000
    let S := conflictStarOthers 1960000
    v ∉ S ∧ S.card = 1960000 ∧ (S.filter fun u => G.Adj u v).card = 196 ∧
    Nat.floor ((Real.pi / 4) * Real.sqrt (S.card : ℝ)) = 1099 ∧
    Nat.floor ((Real.pi / 4) * Real.sqrt ((S.card : ℝ) / 2)) = 777 ∧
    ∀ k₁, (k₁ = 1099 ∨ k₁ = 1100) → ∀ k₂, (k₂ = 777 ∨ k₂ = 778) →
      appendix3CombinedProb G S v k₁ k₂ < 1 / 20 := by
  dsimp only
  have hc := conflictStarGraph_counts (N := 1960000) (t₀ := 196) (by omega)
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  refine ⟨hc.1, hc.2.1, hc.2.2, ?_, ?_, ?_⟩
  · rw [hc.2.1]
    have hsq : Real.sqrt ((1960000 : ℕ) : ℝ) = 1400 := by
      push_cast; rw [show (1960000 : ℝ) = 1400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  · rw [hc.2.1, Nat.floor_eq_iff (by positivity)]
    have hsqrt_lo : (989.94 : ℝ) < Real.sqrt (((1960000 : ℕ) : ℝ) / 2) := by
      push_cast; rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt_hi : Real.sqrt (((1960000 : ℕ) : ℝ) / 2) < (989.95 : ℝ) := by
      push_cast; rw [Real.sqrt_lt' (by norm_num)]; norm_num
    constructor <;> nlinarith only [hpi_lo, hpi_hi, hsqrt_lo, hsqrt_hi]
  · intro k₁ hk₁ k₂ hk₂
    have hS : (conflictStarOthers 1960000).Nonempty := card_pos.mp (by rw [hc.2.1]; omega)
    have hθ : searchAngle 1960000 196 = Real.arcsin (1 / 100) := by
      unfold searchAngle
      congr 1
      push_cast
      rw [show (196 : ℝ) / 1960000 = (1 / 100 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    obtain ⟨hlo, hhi⟩ := arcsin_one_hundredth_bounds
    have hp1_lt : appendix3StepProb (conflictStarGraph 1960000 196 (by omega))
        (conflictStarOthers 1960000) (conflictStarCenter 1960000) k₁ < 1 / 100 := by
      rw [appendix3StepProb_eq_sin_sq _ _ hS, hc.2.1, hc.2.2, hθ]
      have habs : |Real.sin ((2 * (k₁ : ℝ) + 1) * Real.arcsin (1 / 100))| < 1 / 10 := by
        refine lt_of_le_of_lt (abs_sin_le_abs_sub_int_mul_pi _ 7) ?_
        rw [abs_lt]
        rcases hk₁ with rfl | rfl <;> (push_cast; constructor <;> linarith)
      have hsq : Real.sin ((2 * (k₁ : ℝ) + 1) * Real.arcsin (1 / 100)) ^ 2 < (1 / 10 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin ((2 * (k₁ : ℝ) + 1) *
          Real.arcsin (1 / 100)))]) habs
      linarith [show (1 / 10 : ℝ) ^ 2 = 1 / 100 by norm_num]
    have hp2_lt : appendix3StepProb (conflictStarGraph 1960000 196 (by omega))
        (conflictStarOthers 1960000) (conflictStarCenter 1960000) k₂ < 3 / 100 := by
      rw [appendix3StepProb_eq_sin_sq _ _ hS, hc.2.1, hc.2.2, hθ]
      have habs : |Real.sin ((2 * (k₂ : ℝ) + 1) * Real.arcsin (1 / 100))| < 17 / 100 := by
        refine lt_of_le_of_lt (abs_sin_le_abs_sub_int_mul_pi _ 5) ?_
        rw [abs_lt]
        rcases hk₂ with rfl | rfl <;> (push_cast; constructor <;> linarith)
      have hsq : Real.sin ((2 * (k₂ : ℝ) + 1) * Real.arcsin (1 / 100)) ^ 2 <
          (17 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin ((2 * (k₂ : ℝ) + 1) *
          Real.arcsin (1 / 100)))]) habs
      linarith [show (17 / 100 : ℝ) ^ 2 = 289 / 10000 by norm_num]
    have hp1_nn : 0 ≤ appendix3StepProb (conflictStarGraph 1960000 196 (by omega))
        (conflictStarOthers 1960000) (conflictStarCenter 1960000) k₁ := by
      rw [appendix3StepProb_eq_sin_sq _ _ hS]; exact sq_nonneg _
    have hp2_nn : 0 ≤ appendix3StepProb (conflictStarGraph 1960000 196 (by omega))
        (conflictStarOthers 1960000) (conflictStarCenter 1960000) k₂ := by
      rw [appendix3StepProb_eq_sin_sq _ _ hS]; exact sq_nonneg _
    unfold appendix3CombinedProb
    nlinarith only [hp1_lt, hp2_lt, hp1_nn, hp2_nn]

end Papers.arxiv_2102_07089
