module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Jingquan Luo, Lvzhou Li,
   "Quantum Speedup and Limitations on Matroid Property Problems", arXiv:2111.12900,
   https://arxiv.org/abs/2111.12900. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2111_12900.NoisyBinarySearch
public import Papers.arxiv_2111_12900.UpperBounds

/-!
# Quantum Algorithm for Matroid Girth (Theorem 6) and Non-Vacuity Witnesses

This module formalizes Theorem 6 (`main.tex`, Section 3.3, ``) in the
`Cslib.Quantum.run` independence-oracle query model (`Defs.lean`), together with concrete
non-degenerate joint-hypothesis witnesses for all headline theorems of `arXiv:2111.12900`.

## Main results

- `girthQuantumAlg`, `girthQuantumAlg_computes`: adaptive `iterComp` quantum query algorithm
  realizing backtracking noisy binary search (`NoisyBinarySearch.lean`) with 6-fold `repeatOrStage`
  subroutines (`QuantumComposition.lean`), computing `matroidGirth` with error at most `1 / 3`.
- `girth_quantum_upper_bound`: **Theorem 6** — universal constant `C = 3456 > 0` such that for
  every `n ≥ 2`, `matroidGirth` on `Fin n` is computed with error `≤ 1 / 3` using at most
  `C * Real.log n * Real.sqrt (Nat.choose n (n / 2))` independence-oracle queries.
- `matroid_families_nonvacuity_witness`, `quantum_bounds_joint_nonvacuity_witness`: concrete
  non-degenerate matroids (`Fin 4`, `Fin 5`) and instantiated quantum algorithms verifying joint
  non-vacuity of all headline results.
-/

public section

namespace Papers.arxiv_2111_12900

open Finset Cslib.Quantum

/-! ### Section 1: Theorem 6 — Quantum Girth Algorithm in `Cslib.Quantum.run` -/

section Theorem6

/-- Workspace for a single stage of the quantum girth algorithm: either a parked 6-fold
`repeatOrStage` search over `(k + 1)`-subsets (`k : Fin n`) or a parked trivial deterministic
answer `Bool`. -/
abbrev GirthStageWork (n : ℕ) :=
  ((k : Fin n) × RepeatOrWork (Nat.choose n (k.val + 1)) 6 × Bool) ⊕ (Bool × (Unit × Bool))

/-- Embedding of the parked `repeatOrStage` workspace for size `k + 1` into `GirthStageWork n`. -/
def embGirthSearch (n : ℕ) (k : Fin n) :
    (RepeatOrWork (Nat.choose n (k.val + 1)) 6 × Bool) ↪ GirthStageWork n :=
  ⟨fun w => Sum.inl ⟨k, w⟩, fun _ _ h =>
    eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2⟩

/-- Embedding of the parked deterministic-constant workspace for boolean `b` into
`GirthStageWork n`. -/
def embGirthConst (n : ℕ) (b : Bool) : (Unit × Bool) ↪ GirthStageWork n :=
  ⟨fun w => Sum.inr (b, w), fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩

/-- Decode the boolean test outcome from a single stage's final computational basis state. -/
def decodeGirthStage {n : ℕ} (q : QueryBasis (2 ^ n) (GirthStageWork n)) : Bool :=
  match q.work with
  | Sum.inl ⟨_, w, _⟩ => repeatOrStageAccept w.2
  | Sum.inr ⟨b, _⟩ => b

/-- Default basis state for `iterComp` in the quantum girth algorithm. -/
noncomputable def girthDefaultBasis (n : ℕ) : QueryBasis (2 ^ n) (GirthStageWork n) :=
  ⟨finsetEquivFin n ∅, false, Sum.inr (false, (), false)⟩

/-- Query budget per individual stage: `6 * orRange (Nat.choose n (n / 2))`. -/
def girthStageQueries (n : ℕ) : ℕ :=
  6 * orRange (Nat.choose n (n / 2))

private theorem girthStageQueries_pos (n : ℕ) : 0 < girthStageQueries n :=
  Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _))

/-- Single-stage quantum algorithm realizing a test specification `spec : Fin n ⊕ Bool` parked to
`girthStageQueries n` queries. -/
noncomputable def girthStageAlg (n : ℕ) (spec : Fin n ⊕ Bool) :
    ℕ → State (2 ^ n) (GirthStageWork n) →ₗᵢ[ℂ] State (2 ^ n) (GirthStageWork n) :=
  match spec with
  | Sum.inl k =>
    have hpos : 0 < Nat.choose n (k.val + 1) := Nat.choose_pos (Nat.succ_le_of_lt k.isLt)
    liftWorkAlg (embGirthSearch n k)
      (parkAny (6 * orRange (Nat.choose n (k.val + 1)))
        (negOracleAlg (embedAlg (rSetsEmb n (k.val + 1)) (repeatOrStage hpos 6))))
  | Sum.inr b =>
    liftWorkAlg (embGirthConst n b) (parkAny 0 (fun _ => LinearIsometry.id))

/-- Initial unit state for `girthStageAlg n spec`. -/
noncomputable def girthStageInit (n : ℕ) (spec : Fin n ⊕ Bool) :
    State (2 ^ n) (GirthStageWork n) :=
  match spec with
  | Sum.inl k =>
    have hpos : 0 < Nat.choose n (k.val + 1) := Nat.choose_pos (Nat.succ_le_of_lt k.isLt)
    liftWorkState (embGirthSearch n k)
      (parkAnyInit (embedState (rSetsEmb n (k.val + 1)) (repeatOrStageInit hpos 6)))
  | Sum.inr b =>
    liftWorkState (embGirthConst n b) (parkAnyInit (ket (finsetEquivFin n ∅, false, ())))

/-- `girthStageInit n spec` is a unit vector. -/
theorem norm_girthStageInit (n : ℕ) (spec : Fin n ⊕ Bool) : ‖girthStageInit n spec‖ = 1 := by
  cases spec with
  | inl k =>
    dsimp only [girthStageInit]
    rw [LinearIsometry.norm_map, norm_parkAnyInit, LinearIsometry.norm_map,
      norm_repeatOrStageInit]
  | inr b =>
    dsimp only [girthStageInit]
    rw [LinearIsometry.norm_map, norm_parkAnyInit, norm_ket]

/-- Single-stage error probability bound: for any `M` with `M.E = Set.univ` and any test
specification `spec`, `girthStageAlg n spec` outputs a bit disagreeing with
`specTrueVal (girthThreshold M) spec` with probability at most `(9 / 16) ^ 6`. -/
theorem girthStage_error_le {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (spec : Fin n ⊕ Bool) :
    ∑ q ∈ Finset.univ.filter (fun q : QueryBasis (2 ^ n) (GirthStageWork n) =>
        decodeGirthStage q ≠ specTrueVal (girthThreshold M) spec),
        ‖(run (girthStageAlg n spec) (girthStageInit n spec) (indepOracle M)
          (girthStageQueries n)).ofLp (QueryBasis.equiv q)‖ ^ 2 ≤
      (9 / 16 : ℝ) ^ 6 := by
  classical
  set ψ := run (girthStageAlg n spec) (girthStageInit n spec) (indepOracle M) (girthStageQueries n)
  have hsum_eq : (∑ q ∈ Finset.univ.filter (fun q : QueryBasis (2 ^ n) (GirthStageWork n) =>
      decodeGirthStage q ≠ specTrueVal (girthThreshold M) spec),
      ‖ψ.ofLp (QueryBasis.equiv q)‖ ^ 2) =
      measureProb ψ (Finset.univ.filter fun p : Fin (2 ^ n) × Bool × GirthStageWork n =>
        decodeGirthStage ⟨p.1, p.2.1, p.2.2⟩ ≠ specTrueVal (girthThreshold M) spec) := by
    rw [measureProb]
    refine Finset.sum_bij' (fun (q : QueryBasis (2 ^ n) (GirthStageWork n)) _ =>
        QueryBasis.equiv q)
      (fun (p : Fin (2 ^ n) × Bool × GirthStageWork n) _ => QueryBasis.equiv.symm p)
      (fun q hq => by simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact hq)
      (fun p hp => by simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp)
      (fun q _ => QueryBasis.equiv.symm_apply_apply q)
      (fun p _ => QueryBasis.equiv.apply_symm_apply p)
      (fun _ _ => rfl)
  rw [hsum_eq]
  cases spec with
  | inr b =>
    dsimp only [ψ, girthStageAlg, girthStageInit]
    rw [run_liftWorkAlg, measureProb_liftWorkState]
    have hemp : (Finset.univ.filter fun p : Fin (2 ^ n) × Bool × (Unit × Bool) =>
        decodeGirthStage ⟨(p.1, p.2.1, embGirthConst n b p.2.2).1,
          (p.1, p.2.1, embGirthConst n b p.2.2).2.1,
          (p.1, p.2.1, embGirthConst n b p.2.2).2.2⟩ ≠
          specTrueVal (n := n) (girthThreshold M) (Sum.inr b)) = ∅ := by
      ext ⟨i, c, w⟩
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_not, specTrueVal_inr]
      rfl
    rw [hemp, measureProb, sum_empty]
    positivity
  | inl k =>
    have hpos : 0 < Nat.choose n (k.val + 1) := Nat.choose_pos (Nat.succ_le_of_lt k.isLt)
    have hTle : 6 * orRange (Nat.choose n (k.val + 1)) ≤ girthStageQueries n :=
      Nat.mul_le_mul_left 6 (orRange_mono (Nat.choose_le_middle (k.val + 1) n))
    dsimp only [ψ, girthStageAlg, girthStageInit]
    rw [run_liftWorkAlg, measureProb_liftWorkState]
    have hfilt : (Finset.univ.filter fun p :
        Fin (2 ^ n) × Bool × (RepeatOrWork (Nat.choose n (k.val + 1)) 6 × Bool) =>
        decodeGirthStage ⟨(p.1, p.2.1, embGirthSearch n k p.2.2).1,
          (p.1, p.2.1, embGirthSearch n k p.2.2).2.1,
          (p.1, p.2.1, embGirthSearch n k p.2.2).2.2⟩ ≠
          specTrueVal (girthThreshold M) (Sum.inl k)) =
        Finset.univ.filter (fun p :
          Fin (2 ^ n) × Bool × (RepeatOrWork (Nat.choose n (k.val + 1)) 6 × Bool) =>
          (fun q : Fin (2 ^ n) × Bool × RepeatOrWork (Nat.choose n (k.val + 1)) 6 =>
            repeatOrStageAccept q.2.2.2 ≠ decide (girthThreshold M ≤ k.val))
            (p.1, p.2.2.2, p.2.2.1)) := by
      ext ⟨i, c, w, b'⟩
      simp only [mem_filter, mem_univ, true_and, specTrueVal_inl]
      rfl
    have hp := measureProb_run_parkAny hTle
      (negOracleAlg (embedAlg (rSetsEmb n (k.val + 1)) (repeatOrStage hpos 6)))
      (embedState (rSetsEmb n (k.val + 1)) (repeatOrStageInit hpos 6))
      (indepOracle M)
      (fun q : Fin (2 ^ n) × Bool × RepeatOrWork (Nat.choose n (k.val + 1)) 6 =>
        repeatOrStageAccept q.2.2.2 ≠ decide (girthThreshold M ≤ k.val))
    rw [hfilt]
    refine le_of_eq_of_le (by convert hp) ?_
    rw [run_negOracleAlg, run_embedAlg, measureProb_embedState]
    set xk : Fin (Nat.choose n (k.val + 1)) → Bool :=
      (fun i => !(indepOracle M i)) ∘ rSetsEmb n (k.val + 1)
    have hspec := repeatOrStage_spec hpos 6 xk
    have hex_iff : (∃ j : Fin (Nat.choose n (k.val + 1)), xk j = true) ↔
        girthThreshold M ≤ k.val := by
      change (∃ j : Fin (Nat.choose n (k.val + 1)),
        (!(indepOracle M (rSetsEmb n (k.val + 1) j))) = true) ↔ _
      rw [exists_neg_indepOracle_rSetsEmb_iff M,
        exists_dep_card_succ_iff_girthThreshold_le M hE k.isLt]
    by_cases hle : girthThreshold M ≤ k.val
    · have hex : ∃ j, xk j = true := hex_iff.mpr hle
      have hge := hspec.2 hex
      have hdec : decide (girthThreshold M ≤ k.val) = true := decide_eq_true hle
      have hcompl : (Finset.univ.filter fun p :
          Fin (Nat.choose n (k.val + 1)) × Bool × RepeatOrWork (Nat.choose n (k.val + 1)) 6 =>
          repeatOrStageAccept p.2.2.2 ≠ decide (girthThreshold M ≤ k.val)) =
          (Finset.univ.filter fun p :
          Fin (Nat.choose n (k.val + 1)) × Bool × RepeatOrWork (Nat.choose n (k.val + 1)) 6 =>
          repeatOrStageAccept p.2.2.2 = true)ᶜ := by
        ext p; simp [hdec]
      have hnorm : ‖run (repeatOrStage hpos 6) (repeatOrStageInit hpos 6) xk
          (6 * orRange (Nat.choose n (k.val + 1)))‖ = 1 := by
        rw [norm_run, norm_repeatOrStageInit]
      rw [hcompl, measureProb_compl, hnorm, one_pow]
      linarith
    · have hall : ∀ j, xk j = false := fun j =>
        Bool.eq_false_iff.mpr fun ht => hle (hex_iff.mp ⟨j, ht⟩)
      have heq0 := hspec.1 hall
      have hdec : decide (girthThreshold M ≤ k.val) = false := decide_eq_false hle
      have hfilt_t : (Finset.univ.filter fun p :
          Fin (Nat.choose n (k.val + 1)) × Bool × RepeatOrWork (Nat.choose n (k.val + 1)) 6 =>
          repeatOrStageAccept p.2.2.2 ≠ decide (girthThreshold M ≤ k.val)) =
          Finset.univ.filter fun p :
          Fin (Nat.choose n (k.val + 1)) × Bool × RepeatOrWork (Nat.choose n (k.val + 1)) 6 =>
          repeatOrStageAccept p.2.2.2 = true := by
        ext p; simp [hdec]
      rw [hfilt_t, heq0]
      positivity

/-- Number of noisy binary search steps `K(n) = 4 * Nat.clog 2 (n + 1) + 4`. -/
def girthWalkSteps (n : ℕ) : ℕ :=
  4 * Nat.clog 2 (n + 1) + 4

/-- Stage-`j` algorithm selector for `girthQuantumAlg n`. -/
noncomputable def girthStepU (n : ℕ) (j : Fin (3 * girthWalkSteps n))
    (h : Fin (3 * girthWalkSteps n) → QueryBasis (2 ^ n) (GirthStageWork n)) :
    ℕ → State (2 ^ n) (GirthStageWork n) →ₗᵢ[ℂ] State (2 ^ n) (GirthStageWork n) :=
  girthStageAlg n (girthQuerySpec n (Nat.clog 2 (n + 1))
    (walkPos (Nat.clog 2 (n + 1)) (girthWalkSteps n)
      (fun i => decodeGirthStage (h i)) (j.val / 3) (by omega)) (j.val % 3))

/-- Stage-`j` initial state selector for `girthQuantumAlg n`. -/
noncomputable def girthStepPsi (n : ℕ) (j : Fin (3 * girthWalkSteps n))
    (h : Fin (3 * girthWalkSteps n) → QueryBasis (2 ^ n) (GirthStageWork n)) :
    State (2 ^ n) (GirthStageWork n) :=
  girthStageInit n (girthQuerySpec n (Nat.clog 2 (n + 1))
    (walkPos (Nat.clog 2 (n + 1)) (girthWalkSteps n)
      (fun i => decodeGirthStage (h i)) (j.val / 3) (by omega)) (j.val % 3))

/-- Full adaptive quantum algorithm for computing `matroidGirth` on `Fin n` (`n ≥ 1`): runs
`3 * girthWalkSteps n` stages of `girthStepU n` via `iterComp`. -/
noncomputable def girthQuantumAlg (n : ℕ) :
    ℕ → State (2 ^ n) (GirthStageWork n ×
      (Fin (3 * girthWalkSteps n) → QueryBasis (2 ^ n) (GirthStageWork n))) →ₗᵢ[ℂ]
      State (2 ^ n) (GirthStageWork n ×
      (Fin (3 * girthWalkSteps n) → QueryBasis (2 ^ n) (GirthStageWork n))) := by
  classical
  exact iterComp (3 * girthWalkSteps n) (girthStageQueries n) (girthStageQueries_pos n)
    (girthStepU n) (girthStepPsi n) (girthDefaultBasis n)

/-- Initial unit state for `girthQuantumAlg n`. -/
noncomputable def girthQuantumInit (n : ℕ) :
    State (2 ^ n) (GirthStageWork n ×
      (Fin (3 * girthWalkSteps n) → QueryBasis (2 ^ n) (GirthStageWork n))) := by
  classical
  exact iterCompInit (3 * girthWalkSteps n) (girthDefaultBasis n)

/-- Outcome decoder for `girthQuantumAlg n`: runs `walkPos` on the recorded transcript and decodes
the final leaf index into `ℕ∞`. -/
def girthQuantumOut (n : ℕ)
    (p : Fin (2 ^ n) × Bool × (GirthStageWork n ×
      (Fin (3 * girthWalkSteps n) → QueryBasis (2 ^ n) (GirthStageWork n)))) : ℕ∞ :=
  decodeGirthThreshold n
    (walkPos (Nat.clog 2 (n + 1)) (girthWalkSteps n)
      (fun i => decodeGirthStage (p.2.2.2 i)) (girthWalkSteps n) (le_refl _)).idx

/-- Correctness of `girthQuantumAlg n` for every `n ≥ 1` with error at most `1 / 3`. -/
theorem girthQuantumAlg_computes {n : ℕ} (hn : 1 ≤ n) :
    ComputesMatroidFunc (girthQuantumAlg n) (girthQuantumInit n)
      (3 * girthWalkSteps n * girthStageQueries n)
      (girthQuantumOut n) matroidGirth (1 / 3) := by
  classical
  set d := Nat.clog 2 (n + 1)
  set K := girthWalkSteps n
  set T_st := girthStageQueries n
  have hd1 : 1 ≤ d := Nat.clog_pos (by decide) (by omega)
  have hcausal : ∀ (s : Fin (3 * K)) (h₁ h₂ : Fin (3 * K) → QueryBasis (2 ^ n) (GirthStageWork n)),
      (∀ i < s, h₁ i = h₂ i) →
        girthStepU n s h₁ = girthStepU n s h₂ ∧ girthStepPsi n s h₁ = girthStepPsi n s h₂ := by
    intro s h₁ h₂ heq
    have hwp : walkPos d K (fun i => decodeGirthStage (h₁ i)) (s.val / 3) (by omega) =
        walkPos d K (fun i => decodeGirthStage (h₂ i)) (s.val / 3) (by omega) :=
      walkPos_congr (s.val / 3) (by omega) fun i hi => by
        have his : i < s := by
          change i.val < s.val
          omega
        rw [heq i his]
    exact ⟨congrArg (fun pos => girthStageAlg n (girthQuerySpec n d pos (s.val % 3))) hwp,
      congrArg (fun pos => girthStageInit n (girthQuerySpec n d pos (s.val % 3))) hwp⟩
  rw [computesMatroidFunc_iff]
  refine ⟨by simp only [girthQuantumInit, norm_iterCompInit], fun M hE => ?_⟩
  set tstar := girthThreshold M
  have htn : tstar ≤ n := girthThreshold_le M hE
  have htd : tstar < 2 ^ d := lt_of_lt_of_le (Nat.lt_succ_of_le htn)
    (Nat.le_pow_clog (by decide : 1 < 2) (n + 1))
  let p : Fin (3 * K) → (Fin (3 * K) → QueryBasis (2 ^ n) (GirthStageWork n)) →
      QueryBasis (2 ^ n) (GirthStageWork n) → ℝ :=
    fun j h q => ‖(run (girthStepU n j h) (girthStepPsi n j h) (indepOracle M) T_st).ofLp
      (QueryBasis.equiv q)‖ ^ 2
  let Bad : Fin (3 * K) → (Fin (3 * K) → QueryBasis (2 ^ n) (GirthStageWork n)) → Prop :=
    fun j h => stageWrong n d K tstar (fun i => decodeGirthStage (h i)) j = true
  have hp_causal : ∀ (j : Fin (3 * K)) (h₁ h₂ : _), (∀ i < j, h₁ i = h₂ i) → p j h₁ = p j h₂ := by
    intro j h₁ h₂ heq
    have hc := hcausal j h₁ h₂ heq
    ext q
    simp only [p, hc.1, hc.2]
  have hbad_causal : ∀ (j : Fin (3 * K)) (h₁ h₂ : _),
      (∀ i ≤ j, h₁ i = h₂ i) → (Bad j h₁ ↔ Bad j h₂) := by
    intro j h₁ h₂ heq
    have hwp : walkPos d K (fun i => decodeGirthStage (h₁ i)) (j.val / 3) (by omega) =
        walkPos d K (fun i => decodeGirthStage (h₂ i)) (j.val / 3) (by omega) :=
      walkPos_congr (j.val / 3) (by omega) fun i hi => by
        have hij : i ≤ j := by
          change i.val ≤ j.val
          omega
        rw [heq i hij]
    simp only [Bad, stageWrong_eq_true_iff, heq j (le_refl j), hwp]
  have hp_nonneg : ∀ j h q, 0 ≤ p j h q := fun _ _ _ => sq_nonneg _
  have hp_sum : ∀ j h, ∑ q : QueryBasis (2 ^ n) (GirthStageWork n), p j h q = 1 := by
    intro j h
    have hnorm : ‖run (girthStepU n j h) (girthStepPsi n j h) (indepOracle M) T_st‖ = 1 := by
      rw [norm_run]
      exact norm_girthStageInit n _
    have h1 : (∑ q : QueryBasis (2 ^ n) (GirthStageWork n), p j h q) =
        measureProb (run (girthStepU n j h) (girthStepPsi n j h) (indepOracle M) T_st)
          Finset.univ := by
      rw [measureProb]
      exact Equiv.sum_comp QueryBasis.equiv (fun x =>
        ‖(run (girthStepU n j h) (girthStepPsi n j h) (indepOracle M) T_st).ofLp x‖ ^ 2)
    rw [h1, measureProb_univ, hnorm, one_pow]
  have hp_bad : ∀ j h,
      ∑ q ∈ Finset.univ.filter (fun q => Bad j (Function.update h j q)), p j h q ≤
        (9 / 16 : ℝ) ^ 6 := by
    intro j h
    have hwp : ∀ q, walkPos d K (fun i => decodeGirthStage (Function.update h j q i))
        (j.val / 3) (by omega) =
        walkPos d K (fun i => decodeGirthStage (h i)) (j.val / 3) (by omega) := fun q =>
      walkPos_congr (j.val / 3) (by omega) fun i hi => by
        have hne : i ≠ j := fun he => by subst he; omega
        rw [Function.update_of_ne hne]
    have hfilt : (Finset.univ.filter fun q => Bad j (Function.update h j q)) =
        Finset.univ.filter fun q =>
          decodeGirthStage q ≠ specTrueVal tstar (girthQuerySpec n d
            (walkPos d K (fun i => decodeGirthStage (h i)) (j.val / 3) (by omega))
            (j.val % 3)) := by
      ext q
      simp only [mem_filter, mem_univ, true_and, Bad, stageWrong_eq_true_iff,
        Function.update_self, hwp]
    rw [hfilt]
    exact girthStage_error_le M hE _
  have hnorm_tot : ‖run (girthQuantumAlg n) (girthQuantumInit n) (indepOracle M)
      (3 * K * T_st)‖ = 1 := by
    rw [norm_run]; simp only [girthQuantumInit, norm_iterCompInit]
  set FailPred : (Fin (3 * K) → QueryBasis (2 ^ n) (GirthStageWork n)) → Prop := fun h =>
    decodeGirthThreshold n (walkPos d K (fun i => decodeGirthStage (h i)) K (le_refl K)).idx ≠
      matroidGirth M
  set S_fail := Finset.univ.filter fun p : Fin (2 ^ n) × Bool × (GirthStageWork n ×
      (Fin (3 * K) → QueryBasis (2 ^ n) (GirthStageWork n))) => FailPred p.2.2.2
  have hcompl_prob : measureProb (run (girthQuantumAlg n) (girthQuantumInit n) (indepOracle M)
      (3 * K * T_st)) S_fail =
      ∑ h ∈ Finset.univ.filter FailPred, ∏ j : Fin (3 * K), p j h (h j) := by
    rw [girthQuantumAlg, girthQuantumInit]
    exact measureProb_run_iterComp (3 * K) T_st (girthStageQueries_pos n)
      (girthStepU n) (girthStepPsi n) (fun j h => norm_girthStageInit n _) hcausal
      (girthDefaultBasis n) (indepOracle M) FailPred
  have : Nonempty (QueryBasis (2 ^ n) (GirthStageWork n)) := ⟨girthDefaultBasis n⟩
  have hfail_le : (∑ h ∈ Finset.univ.filter FailPred, ∏ j : Fin (3 * K), p j h (h j)) ≤ 1 / 3 := by
    set Fail := Finset.univ.filter FailPred
    have hmarkov : ((K - d : ℕ) : ℝ) * (∑ h ∈ Fail, ∏ j : Fin (3 * K), p j h (h j)) ≤
        ∑ h : Fin (3 * K) → QueryBasis (2 ^ n) (GirthStageWork n),
          (2 * ((Finset.univ.filter fun j : Fin (3 * K) => Bad j h).card : ℝ)) *
            ∏ j : Fin (3 * K), p j h (h j) := by
      rw [Finset.mul_sum]
      calc
        ∑ h ∈ Fail, ((K - d : ℕ) : ℝ) * ∏ j : Fin (3 * K), p j h (h j)
            ≤ ∑ h ∈ Fail, (2 * ((Finset.univ.filter fun j : Fin (3 * K) => Bad j h).card : ℝ)) *
              ∏ j : Fin (3 * K), p j h (h j) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hne : FailPred h := (mem_filter.mp hh).2
          have hgt : K - d < 2 * (Finset.univ.filter fun j : Fin (3 * K) => Bad j h).card := by
            by_contra hle
            have hwrong_le : 2 * (Finset.univ.filter fun j : Fin (3 * K) =>
                stageWrong n d K tstar (fun i => decodeGirthStage (h i)) j = true).card + d ≤
                  K := by
              have hceq : (Finset.univ.filter fun j : Fin (3 * K) =>
                  stageWrong n d K tstar (fun i => decodeGirthStage (h i)) j = true).card =
                  (Finset.univ.filter fun j : Fin (3 * K) => Bad j h).card := rfl
              have hKd : d ≤ K := by dsimp [K, girthWalkSteps]; omega
              omega
            have hidx := walkPos_idx_eq_of_wrong_le hd1 htn htd
              (fun i => decodeGirthStage (h i)) hwrong_le
            apply hne
            rw [hidx, decodeGirthThreshold_girthThreshold M hE]
          have hle_r : ((K - d : ℕ) : ℝ) ≤
              2 * ((Finset.univ.filter fun j : Fin (3 * K) => Bad j h).card : ℝ) := by
            exact_mod_cast hgt.le
          exact mul_le_mul_of_nonneg_right hle_r
            (Finset.prod_nonneg fun j _ => hp_nonneg j h (h j))
        _ ≤ ∑ h : Fin (3 * K) → QueryBasis (2 ^ n) (GirthStageWork n),
              (2 * ((Finset.univ.filter fun j : Fin (3 * K) => Bad j h).card : ℝ)) *
                ∏ j : Fin (3 * K), p j h (h j) :=
          Finset.sum_le_univ_sum_of_nonneg fun h =>
            mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hp_nonneg j h (h j))
    have hexp_eq : (∑ h : Fin (3 * K) → QueryBasis (2 ^ n) (GirthStageWork n),
        (2 * ((Finset.univ.filter fun j : Fin (3 * K) => Bad j h).card : ℝ)) *
          ∏ j : Fin (3 * K), p j h (h j)) =
        2 * ∑ j₀ : Fin (3 * K),
          ∑ h ∈ Finset.univ.filter (Bad j₀), ∏ j : Fin (3 * K), p j h (h j) := by
      have hcard_sum : ∀ h : Fin (3 * K) → QueryBasis (2 ^ n) (GirthStageWork n),
          ((Finset.univ.filter fun j : Fin (3 * K) => Bad j h).card : ℝ) =
            ∑ j₀ : Fin (3 * K), if Bad j₀ h then (1 : ℝ) else 0 := fun h => by
        simp [Finset.sum_boole]
      simp_rw [hcard_sum, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs <;> ring
    have hexp_le : (2 * ∑ j₀ : Fin (3 * K),
        ∑ h ∈ Finset.univ.filter (Bad j₀), ∏ j : Fin (3 * K), p j h (h j)) ≤
        2 * ((3 * K : ℕ) : ℝ) * (9 / 16 : ℝ) ^ 6 := by
      have hsum_le : (∑ j₀ : Fin (3 * K),
          ∑ h ∈ Finset.univ.filter (Bad j₀), ∏ j : Fin (3 * K), p j h (h j)) ≤
          ((3 * K : ℕ) : ℝ) * (9 / 16 : ℝ) ^ 6 := by
        calc
          ∑ j₀ : Fin (3 * K), _ ≤ ∑ _j₀ : Fin (3 * K), (9 / 16 : ℝ) ^ 6 :=
            Finset.sum_le_sum fun j₀ _ =>
              sum_filter_bad_le (3 * K) p Bad ((9 / 16 : ℝ) ^ 6) hp_causal hbad_causal
                hp_nonneg hp_sum hp_bad j₀
          _ = ((3 * K : ℕ) : ℝ) * (9 / 16 : ℝ) ^ 6 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hKd_pos : (0 : ℝ) < ((K - d : ℕ) : ℝ) := by
      have : 0 < K - d := by dsimp [K, girthWalkSteps]; omega
      exact_mod_cast this
    have hKd_eq : ((K - d : ℕ) : ℝ) = 3 * (d : ℝ) + 4 := by
      have : K - d = 3 * d + 4 := by dsimp [K, girthWalkSteps]; omega
      rw [this]; push_cast; ring
    have h3K_eq : ((3 * K : ℕ) : ℝ) = 12 * (d : ℝ) + 12 := by
      have : 3 * K = 12 * d + 12 := by dsimp [K, girthWalkSteps]; omega
      rw [this]; push_cast; ring
    have hcomb : ((K - d : ℕ) : ℝ) * (∑ h ∈ Fail, ∏ j : Fin (3 * K), p j h (h j)) ≤
        ((K - d : ℕ) : ℝ) * (1 / 3 : ℝ) := by
      calc
        ((K - d : ℕ) : ℝ) * (∑ h ∈ Fail, ∏ j : Fin (3 * K), p j h (h j))
            ≤ 2 * ((3 * K : ℕ) : ℝ) * (9 / 16 : ℝ) ^ 6 := hmarkov.trans (hexp_eq ▸ hexp_le)
        _ ≤ ((K - d : ℕ) : ℝ) * (1 / 3 : ℝ) := by
            rw [hKd_eq, h3K_eq]
            have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            nlinarith [show (9 / 16 : ℝ) ^ 6 < 1 / 24 by norm_num]
    exact le_of_mul_le_mul_left hcomb hKd_pos
  set ψF := run (girthQuantumAlg n) (girthQuantumInit n) (indepOracle M) (3 * K * T_st)
  have hsum_part :
      measureProb ψF (Finset.univ.filter fun p => girthQuantumOut n p = matroidGirth M) +
      measureProb ψF S_fail = 1 := by
    have hfilt_not : S_fail = Finset.univ.filter (fun p : Fin (2 ^ n) × Bool × (GirthStageWork n ×
        (Fin (3 * K) → QueryBasis (2 ^ n) (GirthStageWork n))) =>
        ¬ girthQuantumOut n p = matroidGirth M) := by
      ext q
      simp only [S_fail, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hfilt_not, measureProb, measureProb, Finset.sum_filter_add_sum_filter_not,
      ← measureProb, measureProb_univ, hnorm_tot, one_pow]
  rw [hcompl_prob] at hsum_part
  linarith

/-- Elementary logarithmic bound: for `n ≥ 2`, `Nat.clog 2 (n + 1) + 1 ≤ 6 * Real.log n`. -/
private theorem clog_add_one_le_six_mul_log {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) ≤ 6 * Real.log n := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogn_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hd_pos : 1 ≤ Nat.clog 2 (n + 1) :=
    Nat.clog_pos (by decide) (by omega)
  have hpow_lt : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 := by
    by_contra hge
    push Not at hge
    have hle : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + 1) - 1 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
    omega
  have hpow_le : (2 : ℝ) ^ (Nat.clog 2 (n + 1) - 1) ≤ (n : ℝ) := by
    have : 2 ^ (Nat.clog 2 (n + 1) - 1) ≤ n := by omega
    exact_mod_cast this
  have hlog_pow : ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    have h1 := Real.log_le_log
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 (n + 1) - 1)) hpow_le
    rwa [Real.log_pow] at h1
  have hd_cast : ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) =
      ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) + 2 := by
    have : Nat.clog 2 (n + 1) + 1 = (Nat.clog 2 (n + 1) - 1) + 2 := by omega
    rw [this]; push_cast; ring
  rw [hd_cast]
  nlinarith

/-- **Theorem 6 (Quantum algorithm for matroid girth)**
(`main.tex`, Section 3.3, ``):
there exists a universal constant `C > 0` such that for every `n ≥ 2`, there is a quantum query
algorithm computing `matroidGirth` on `Fin n` with bounded error `≤ 1 / 3` using at most
`C * Real.log n * Real.sqrt (Nat.choose n (n / 2))` independence-oracle queries. -/
theorem girth_quantum_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (W : Type) (_ : Fintype W)
        (U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W) (ψ₀ : State (2 ^ n) W) (T : ℕ)
        (out : Fin (2 ^ n) × Bool × W → ℕ∞),
        (T : ℝ) ≤ C * Real.log n * Real.sqrt (Nat.choose n (n / 2)) ∧
        ComputesMatroidFunc U ψ₀ T out matroidGirth (1 / 3) := by
  refine ⟨3456, by norm_num, fun n hn => ?_⟩
  refine ⟨GirthStageWork n ×
      (Fin (3 * girthWalkSteps n) → QueryBasis (2 ^ n) (GirthStageWork n)),
    inferInstance, girthQuantumAlg n, girthQuantumInit n,
    3 * girthWalkSteps n * girthStageQueries n, girthQuantumOut n, ?_,
    girthQuantumAlg_computes (by omega)⟩
  have hpos : 0 < Nat.choose n (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
  have h1 : (1 : ℝ) ≤ Real.sqrt (Nat.choose n (n / 2)) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast hpos
  have hor : (orRange (Nat.choose n (n / 2)) : ℝ) ≤ 8 * Real.sqrt (Nat.choose n (n / 2)) := by
    have h2 := (orSearch_spec hpos).2.1
    push_cast at h2
    linarith
  have hlog := clog_add_one_le_six_mul_log hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hT_eq : ((3 * girthWalkSteps n * girthStageQueries n : ℕ) : ℝ) =
      72 * ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) * (orRange (Nat.choose n (n / 2)) : ℝ) := by
    unfold girthWalkSteps girthStageQueries
    push_cast
    ring
  rw [hT_eq]
  calc
    72 * ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) * (orRange (Nat.choose n (n / 2)) : ℝ)
        ≤ 72 * (6 * Real.log n) * (8 * Real.sqrt (Nat.choose n (n / 2))) := by
      gcongr
    _ = 3456 * Real.log n * Real.sqrt (Nat.choose n (n / 2)) := by ring

end Theorem6

/-! ### Section 2: Concrete Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-degenerate matroid witnesses on `Fin 4` and `Fin 5` jointly inhabiting the
separation families and all hypotheses of Facts 1–3 and Theorems 3–9:
- `U_{2,4}` is uniform, paving, loopless, non-trivial, non-Eulerian, with `girth = 3` and
  `baseCount = 6`.
- `A¹_{2,4}` is non-uniform with strictly smaller girth (`2`), circuit count, base count (`5`),
  flat count, and hyperplane count than `U_{2,4}`.
- `A²_{2,4}` (even `n = 4`) and `A¹_{2,5}` (odd `n = 5`) are Eulerian.
- `M_A` (`n = 4, r = 3, A = {0, 1}`) is rank-`3` and non-paving.
- `singletonBaseMatroid (0 : Fin 4)` is non-trivial and `singleLoopRankOneMatroid (0 : Fin 4)` is
  non-loopless. -/
theorem matroid_families_nonvacuity_witness :
    let A4 : Finset (Fin 4) := {0, 1}
    let A5 : Finset (Fin 5) := {0, 1}
    have hA4 : A4.card = 2 := by decide
    have hA5 : A5.card = 2 := by decide
    let U24 := uniformMatroid 4 2
    let M1 := minusOneBaseMatroid 4 2 A4 hA4 (by decide) (by decide)
    let M2 := minusTwoBaseMatroid 4 2 A4 hA4 rfl (by decide)
    let M15 := minusOneBaseMatroid 5 2 A5 hA5 (by decide) (by decide)
    let Mnp := nonPavingMatroid 4 3 A4 hA4 (by decide) (by decide)
    (U24.E = Set.univ ∧ IsUniformMatroid U24 ∧ U24.IsPaving ∧ ¬ IsEulerianMatroid U24 ∧
      matroidGirth U24 = 3 ∧ baseCount U24 = 6) ∧
    (M1.E = Set.univ ∧ ¬ IsUniformMatroid M1 ∧ matroidGirth M1 = 2 ∧ baseCount M1 = 5 ∧
      circuitCount M1 < circuitCount U24 ∧ flatCount M1 < flatCount U24 ∧
      hyperplaneCount M1 < hyperplaneCount U24) ∧
    (M2.E = Set.univ ∧ IsEulerianMatroid M2 ∧ M15.E = Set.univ ∧ IsEulerianMatroid M15) ∧
    (Mnp.E = Set.univ ∧ Mnp.rank = 3 ∧ ¬ Mnp.IsPaving) ∧
    (IsTrivialMatroid (Matroid.loopyOn (Set.univ : Set (Fin 4))) ∧
      ¬ IsTrivialMatroid (singletonBaseMatroid (0 : Fin 4)) ∧
      (uniformMatroid 4 1).Loopless ∧
      ¬ (singleLoopRankOneMatroid (0 : Fin 4)).Loopless) := by
  refine ⟨⟨uniformMatroid_ground 4 2, uniformMatroid_isUniform 4 2, uniformMatroid_isPaving 4 2,
      uniformMatroid_not_eulerian (by decide), ?_, ?_⟩,
    ⟨minusOneBaseMatroid_ground _ _ _, minusOneBaseMatroid_not_uniform _ _ _,
      minusOneBaseMatroid_girth _ _ _, ?_,
      minusOneBaseMatroid_circuitCount_lt (n := 4) (r := 2) _ (by decide) (by decide),
      minusOneBaseMatroid_flatCount_lt (n := 4) (r := 2) _ (by decide) (by decide),
      minusOneBaseMatroid_hyperplaneCount_lt (n := 4) (r := 2) _ (by decide) (by decide)⟩,
    ⟨minusTwoBaseMatroid_ground _ _ _,
      minusTwoBaseMatroid_isEulerian (n := 4) (r := 2) _ rfl (by decide),
      minusOneBaseMatroid_ground _ _ _,
      minusOneBaseMatroid_isEulerian_of_odd (n := 5) (r := 2) _ (by decide) rfl⟩,
    ⟨nonPavingMatroid_ground _ _ _, nonPavingMatroid_rank _ _ _,
      nonPavingMatroid_not_isPaving _ _ _⟩,
    ⟨isTrivialMatroid_iff_eq_loopyOn.mpr (by simp),
      singletonBaseMatroid_not_trivial (0 : Fin 4),
      uniformMatroid_one_loopless 4,
      singleLoopRankOneMatroid_not_loopless (0 : Fin 4)⟩⟩
  · simpa using uniformMatroid_girth (n := 4) (r := 2) (by decide)
  · rw [uniformMatroid_baseCount (by decide)]; decide
  · rw [minusOneBaseMatroid_baseCount]; decide

/-- Joint non-vacuity of the quantum upper and lower bounds at `n = 4`: the concrete algorithms
constructed by Theorems 5, 6, 7, and 9 simultaneously satisfy all hypotheses of Theorems 3, 4, 8,
and 9, yielding strictly positive query counts. -/
theorem quantum_bounds_joint_nonvacuity_witness :
    (∃ (W : Type) (_ : Fintype W)
        (U : ℕ → State (2 ^ 4) W →ₗᵢ[ℂ] State (2 ^ 4) W) (ψ₀ : State (2 ^ 4) W) (T : ℕ)
        (out : Fin (2 ^ 4) × Bool × W → Bool),
        DecidesMatroidProp U ψ₀ T out IsUniformMatroid (1 / 3) ∧
        (1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3))) * Real.sqrt (Nat.choose 4 2) ≤ 2 * T ∧
        (T : ℝ) ≤ 18 * Real.sqrt (Nat.choose 4 2)) ∧
    (∃ (W : Type) (_ : Fintype W)
        (U : ℕ → State (2 ^ 4) W →ₗᵢ[ℂ] State (2 ^ 4) W) (ψ₀ : State (2 ^ 4) W) (T : ℕ)
        (out : Fin (2 ^ 4) × Bool × W → ℕ∞),
        ComputesMatroidFunc U ψ₀ T out matroidGirth (1 / 3) ∧
        (1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3))) * Real.sqrt (Nat.choose 4 2) ≤ 2 * T) ∧
    (∃ (W : Type) (_ : Fintype W)
        (U : ℕ → State (2 ^ 4) W →ₗᵢ[ℂ] State (2 ^ 4) W) (ψ₀ : State (2 ^ 4) W) (T : ℕ)
        (out : Fin (2 ^ 4) × Bool × W → Bool),
        DecidesMatroidProp U ψ₀ T out Matroid.IsPaving (1 / 3) ∧
        (1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3))) * Real.sqrt ((Nat.choose 4 2 : ℝ) / 4) ≤
          2 * T ∧
        (T : ℝ) ≤ 18 * Real.sqrt (Nat.choose 4 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨W, _, U, ψ₀, T, out, hT, hcomp⟩ := uniform_quantum_upper_bound 4
    exact ⟨W, inferInstance, U, ψ₀, T, out, hcomp,
      uniform_quantum_lower_bound (by decide) hcomp (by norm_num), hT⟩
  · obtain ⟨_, _, hgen⟩ := girth_quantum_upper_bound
    obtain ⟨W, _, U, ψ₀, T, out, _, hcomp⟩ := hgen 4 (by decide)
    exact ⟨W, inferInstance, U, ψ₀, T, out, hcomp,
      girth_quantum_lower_bound (by decide) hcomp (by norm_num)⟩
  · obtain ⟨W, _, U, ψ₀, T, out, hT, hcomp⟩ := paving_quantum_upper_bound 4
    exact ⟨W, inferInstance, U, ψ₀, T, out, hcomp,
      paving_quantum_lower_bound (by decide) hcomp (by norm_num), hT⟩

end NonVacuityWitnesses

end Papers.arxiv_2111_12900
