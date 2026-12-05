module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhou, Songfeng Lu, "Hash function
   based on controlled alternate quantum walks with memory", arXiv:2105.14788,
   https://arxiv.org/abs/2105.14788. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Papers.arxiv_2105_14788.Walk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# QHFM Hash Function Construction on Cycles

This module formalizes Section 3 (`main.tex:208-215`) and the seven benchmark parameter
instances in Table 1 (`main.tex:223-242`) of Qing Zhou and Songfeng Lu, *Hash function based on
controlled alternate quantum walks with memory* (`arXiv:2105.14788`).

## Main definitions

- `Papers.arxiv_2105_14788.QHFMParams`: parameter bundle `(n, m, l, θ₀, θ₁, α)` satisfying the
  Section 3 Step (1) constraints (`n` odd, `0 < m`, `2^m < 10^l`, `θ₀, θ₁, α ∈ (0, π/2)`).
- `Papers.arxiv_2105_14788.initialState`: initial quantum state
  `|ψ₀⟩ = cos α |0, 2⟩ + sin α |0, 3⟩` (Section 3 Step (2)).
- `Papers.arxiv_2105_14788.finalState`, `nodeProb`, `positionPMF`: evolved state
  `U_{msg} |ψ₀⟩` and position probability distribution `(p₀, …, p_{n-1})` (Section 3 Step (3)).
- `Papers.arxiv_2105_14788.nodeWord`, `nodeBlock`, `qhfmHash`, `qhfmHashBitString`:
  concatenation `B₀ ‖ ⋯ ‖ B_{n-1}` of `m`-bit binary representations of
  `⌊p_x · 10^l⌋ mod 2^m` (Section 3 Step (4)).
- `Papers.arxiv_2105_14788.qhfm296`, `qhfm264`, `qhfm221`, `qhfm200`, `qhfm195`, `qhfm136`,
  `qhfm120`: the seven Table 1 benchmark instances.

## Main results

- `Papers.arxiv_2105_14788.initialState_eq_fourTerm`: equivalence between 4-term and 2-term
  forms of `|ψ₀⟩`.
- `Papers.arxiv_2105_14788.norm_initialState`, `Papers.arxiv_2105_14788.norm_finalState`:
  unit-norm preservation `‖U_{msg} |ψ₀⟩‖ = 1`.
- `Papers.arxiv_2105_14788.nodeProb_nonneg`, `Papers.arxiv_2105_14788.nodeProb_le_one`,
  `Papers.arxiv_2105_14788.sum_nodeProb`, `Papers.arxiv_2105_14788.positionPMF_apply`:
  `(p₀, …, p_{n-1})` forms a valid probability distribution on `ZMod n`.
- `Papers.arxiv_2105_14788.length_qhfmHash`: fixed digest bit length `n * m` for any finite
  binary input message `msg`.
- `Papers.arxiv_2105_14788.table1_digest_lengths`: verification of all seven Table 1 digest
  lengths.
-/

public section

namespace Papers.arxiv_2105_14788

/-! ### Section 3 Step (1): QHFM parameter constraints -/

/-- Parameter tuple `(n, m, l, θ₀, θ₁, α)` satisfying the Section 3 Step (1) constraints
(`main.tex:211`). -/
@[ext]
structure QHFMParams where
  /-- Number of nodes `n` in the cycle. -/
  n : ℕ
  /-- Number of hash bits `m` contributed by each cycle node. -/
  m : ℕ
  /-- Decimal scaling exponent `l` used in `⌊p_x · 10^l⌋ mod 2^m`. -/
  l : ℕ
  /-- Coin angle `θ₀` for QW1M steps (controlling bit `0`). -/
  θ₀ : ℝ
  /-- Coin angle `θ₁` for QW2M steps (controlling bit `1`). -/
  θ₁ : ℝ
  /-- Initial-state superposition angle `α`. -/
  α : ℝ
  /-- Cycle length `n` is odd. -/
  hn_odd : Odd n
  /-- Each node contributes at least one bit. -/
  hm_pos : 0 < m
  /-- Scaling dominance `2^m < 10^l` (formalizing `10^l ≫ 2^m`). -/
  hscale : 2 ^ m < 10 ^ l
  /-- `θ₀ ∈ (0, π / 2)`. -/
  hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2)
  /-- `θ₁ ∈ (0, π / 2)`. -/
  hθ₁ : θ₁ ∈ Set.Ioo 0 (Real.pi / 2)
  /-- `α ∈ (0, π / 2)`. -/
  hα : α ∈ Set.Ioo 0 (Real.pi / 2)

/-- Every valid `QHFMParams` has nonzero cycle size `n`. -/
theorem QHFMParams.neZero_n (p : QHFMParams) : NeZero p.n :=
  ⟨Nat.ne_of_gt p.hn_odd.pos⟩

/-- Digest bit length `n * m` of a `QHFMParams` instance (`main.tex:211`). -/
def QHFMParams.digestLength (p : QHFMParams) : ℕ := p.n * p.m

/-! ### Section 3 Step (2): Initial state `|ψ₀⟩` -/

/-- Initial state `|ψ₀⟩ = cos α |0, 2⟩ + sin α |0, 3⟩` in 2-term basis on `ZMod n × Fin 8`
(`main.tex:212`). -/
noncomputable def initialState (n : ℕ) (α : ℝ) :
    EuclideanSpace ℂ (ZMod n × Fin 8) :=
  (Real.cos α : ℂ) • Cslib.Quantum.ket ((0 : ZMod n), (2 : Fin 8)) +
    (Real.sin α : ℂ) • Cslib.Quantum.ket ((0 : ZMod n), (3 : Fin 8))

/-- Equivalence of 2-term and 4-term forms of `|ψ₀⟩`:
`cos α |0, 2⟩ + sin α |0, 3⟩ = cos α |0, 1, 0, 0⟩ + sin α |0, 1, 0, 1⟩` (`main.tex:212`). -/
theorem initialState_eq_fourTerm (n : ℕ) (α : ℝ) :
    initialState n α =
      (Real.cos α : ℂ) • Cslib.Quantum.ket ((0 : ZMod n), internalStateEquiv ⟨1, 0, 0⟩) +
        (Real.sin α : ℂ) • Cslib.Quantum.ket ((0 : ZMod n), internalStateEquiv ⟨1, 0, 1⟩) := by
  have h2 : internalStateEquiv ⟨1, 0, 0⟩ = (2 : Fin 8) := by
    rw [internalStateEquiv_mk]
    decide
  have h3 : internalStateEquiv ⟨1, 0, 1⟩ = (3 : Fin 8) := by
    rw [internalStateEquiv_mk]
    decide
  rw [h2, h3]
  rfl

/-- Explicit coordinate formula for `|ψ₀⟩` (`main.tex:458`):
`A₀^{0,2} = cos α`, `A₀^{0,3} = sin α`, and `A₀^{x,j} = 0` otherwise. -/
theorem initialState_apply (n : ℕ) (α : ℝ) (x : ZMod n) (j : Fin 8) :
    (initialState n α).ofLp (x, j) =
      if x = 0 ∧ j = 2 then (Real.cos α : ℂ)
      else if x = 0 ∧ j = 3 then (Real.sin α : ℂ)
      else 0 := by
  simp only [initialState, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Cslib.Quantum.ket_apply, Prod.mk.injEq]
  by_cases h2 : x = 0 ∧ j = 2
  · simp [h2]
  · by_cases h3 : x = 0 ∧ j = 3
    · simp [h3]
    · simp [h2, h3]

/-- The initial state `|ψ₀⟩` has unit `ℓ²` norm: `‖|ψ₀⟩‖ = 1`. -/
theorem norm_initialState (n : ℕ) [NeZero n] (α : ℝ) : ‖initialState n α‖ = 1 := by
  have hsq : ‖initialState n α‖ ^ 2 = 1 := by
    rw [← Cslib.Quantum.measureProb_univ, Cslib.Quantum.measureProb,
      Fintype.sum_prod_type]
    have hinner : ∀ x : ZMod n,
        ∑ j : Fin 8, ‖(initialState n α).ofLp (x, j)‖ ^ 2 =
          if x = 0 then (Real.cos α) ^ 2 + (Real.sin α) ^ 2 else 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx
        have hsum : ∑ j : Fin 8, ‖(initialState n α).ofLp (0, j)‖ ^ 2 =
            ‖(initialState n α).ofLp (0, 2)‖ ^ 2 + ‖(initialState n α).ofLp (0, 3)‖ ^ 2 := by
          rw [Fin.sum_univ_eight]
          simp [initialState_apply]
        rw [hsum, initialState_apply, initialState_apply]
        have h32 : (3 : Fin 8) ≠ 2 := by decide
        simp only [h32, and_false, and_self, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]
      · simp [initialState_apply, hx]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (initialState n α)]

/-! ### Section 3 Step (3): Evolved state and position probability distribution -/

/-- Final quantum state `|ψ_t⟩ = U_{msg} |ψ₀⟩` after processing `msg` (`main.tex:213`). -/
noncomputable def finalState (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    EuclideanSpace ℂ (ZMod n × Fin 8) :=
  (walkOp n θ₀ θ₁ msg).toEuclideanLin (initialState n α)

/-- Empty message leaves `|ψ₀⟩` unchanged. -/
@[simp]
theorem finalState_nil (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) :
    finalState n θ₀ θ₁ α [] = initialState n α := by
  simp [finalState, walkOp_nil]

/-- Appending bit `b` applies `U^{(b)}` to the current state. -/
theorem finalState_concat (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (b : Bool) :
    finalState n θ₀ θ₁ α (msg ++ [b]) =
      (stepOp n θ₀ θ₁ b).toEuclideanLin (finalState n θ₀ θ₁ α msg) := by
  unfold finalState
  rw [walkOp_concat, toEuclideanLin_mul_apply]

/-- The final state `U_{msg} |ψ₀⟩` has unit `ℓ²` norm for every message `msg`. -/
theorem norm_finalState (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    ‖finalState n θ₀ θ₁ α msg‖ = 1 := by
  unfold finalState
  rw [norm_walkOp_toEuclideanLin, norm_initialState]

/-- Position fiber `{(x, j) | j ∈ Fin 8}` at cycle node `x`. -/
def positionFiber (n : ℕ) (x : ZMod n) : Finset (ZMod n × Fin 8) :=
  ({x} : Finset (ZMod n)) ×ˢ (Finset.univ : Finset (Fin 8))

/-- Probability `p_x` that the walker is measured at cycle node `x ∈ ZMod n` after processing
`msg` (`main.tex:213`), defined via `Cslib.Quantum.measureProb`. -/
noncomputable def nodeProb (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (x : ZMod n) : ℝ :=
  Cslib.Quantum.measureProb (finalState n θ₀ θ₁ α msg) (positionFiber n x)

/-- Coordinate sum formula `p_x = ∑_{j ∈ ℤ₈} |A_t^{x, j}|²`. -/
theorem nodeProb_eq_sum (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (x : ZMod n) :
    nodeProb n θ₀ θ₁ α msg x = ∑ j : Fin 8, ‖(finalState n θ₀ θ₁ α msg).ofLp (x, j)‖ ^ 2 := by
  simp [nodeProb, Cslib.Quantum.measureProb, positionFiber]

/-- Nonnegativity `0 ≤ p_x`. -/
theorem nodeProb_nonneg (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (x : ZMod n) :
    0 ≤ nodeProb n θ₀ θ₁ α msg x :=
  Cslib.Quantum.measureProb_nonneg _ _

/-- Upper bound `p_x ≤ 1`. -/
theorem nodeProb_le_one (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (x : ZMod n) :
    nodeProb n θ₀ θ₁ α msg x ≤ 1 := by
  have hle := Cslib.Quantum.measureProb_le_measureProb_univ
    (finalState n θ₀ θ₁ α msg) (positionFiber n x)
  rw [Cslib.Quantum.measureProb_univ, norm_finalState, one_pow] at hle
  exact hle

/-- Position probabilities sum to `1`: `∑_{x ∈ ℤ_n} p_x = 1`. -/
theorem sum_nodeProb (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    ∑ x : ZMod n, nodeProb n θ₀ θ₁ α msg x = 1 := by
  simp_rw [nodeProb_eq_sum]
  rw [← Fintype.sum_prod_type
    (f := fun p : ZMod n × Fin 8 ↦ ‖(finalState n θ₀ θ₁ α msg).ofLp p‖ ^ 2)]
  have huniv := Cslib.Quantum.measureProb_univ (finalState n θ₀ θ₁ α msg)
  rw [norm_finalState, one_pow] at huniv
  simpa [Cslib.Quantum.measureProb] using huniv

/-- Resulting position probability mass function on `ZMod n` obtained by marginalizing
`Cslib.Quantum.measure` (`main.tex:213`). -/
noncomputable def positionPMF (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    PMF (ZMod n) :=
  (Cslib.Quantum.measure (finalState n θ₀ θ₁ α msg) (norm_finalState n θ₀ θ₁ α msg)).map Prod.fst

/-- `positionPMF` assigns mass `ENNReal.ofReal (nodeProb ... x)` to node `x`. -/
theorem positionPMF_apply (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (x : ZMod n) :
    positionPMF n θ₀ θ₁ α msg x = ENNReal.ofReal (nodeProb n θ₀ θ₁ α msg x) := by
  rw [positionPMF, PMF.map_apply, nodeProb_eq_sum,
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg _), tsum_fintype, Fintype.sum_prod_type]
  simp only [Cslib.Quantum.measure_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-! ### Section 3 Step (4): QHFM digest construction -/

/-- Node integer word `⌊p_x · 10^l⌋ mod 2^m` (`main.tex:214`). -/
noncomputable def nodeWord (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (x : ZMod n) :
    ℕ :=
  Nat.floor (nodeProb n θ₀ θ₁ α msg x * (10 : ℝ) ^ l) % 2 ^ m

/-- Every node word lies strictly below `2^m`. -/
theorem nodeWord_lt_two_pow (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (x : ZMod n) :
    nodeWord n m l θ₀ θ₁ α msg x < 2 ^ m :=
  Nat.mod_lt _ (by positivity)

/-- `m`-bit binary block `B_x` contributed by node `x` (`main.tex:214`). -/
noncomputable def nodeBlock (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (x : ZMod n) :
    List Bool :=
  Cslib.BitString.binaryWord m (nodeWord n m l θ₀ θ₁ α msg x)

/-- Every node block `B_x` has bit length `m`. -/
theorem length_nodeBlock (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (x : ZMod n) :
    (nodeBlock n m l θ₀ θ₁ α msg x).length = m :=
  Cslib.BitString.length_binaryWord (nodeWord_lt_two_pow n m l θ₀ θ₁ α msg x)

/-- The unsigned binary value of `B_x` recovers `⌊p_x · 10^l⌋ mod 2^m`. -/
theorem binaryValue_nodeBlock (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool)
    (x : ZMod n) :
    Cslib.BitString.binaryValue (nodeBlock n m l θ₀ θ₁ α msg x) =
      nodeWord n m l θ₀ θ₁ α msg x :=
  Cslib.BitString.binaryValue_binaryWord m (nodeWord n m l θ₀ θ₁ α msg x)

/-- Explicit binary-word formula for `nodeBlock`. -/
theorem nodeBlock_eq (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (x : ZMod n) :
    nodeBlock n m l θ₀ θ₁ α msg x =
      Cslib.BitString.binaryWord m (Nat.floor (nodeProb n θ₀ θ₁ α msg x * (10 : ℝ) ^ l) % 2 ^ m) :=
  by rfl

/-- QHFM hash value `H(msg) = B₀ ‖ B₁ ‖ ⋯ ‖ B_{n-1}` as a list of `n * m` bits
(`main.tex:214`). -/
noncomputable def qhfmHash (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) : List Bool :=
  (List.finRange n).flatMap fun i ↦ nodeBlock n m l θ₀ θ₁ α msg (i.val : ZMod n)

/-- Flatten-of-map formula for `qhfmHash`. -/
theorem qhfmHash_eq_flatten (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    qhfmHash n m l θ₀ θ₁ α msg =
      ((List.finRange n).map fun i ↦ nodeBlock n m l θ₀ θ₁ α msg (i.val : ZMod n)).flatten := by
  unfold qhfmHash
  rw [List.flatMap_def]

/-- QHFM maps any finite binary message `msg` to a fixed-length digest of `n * m` bits
(`main.tex:137, 211, 214`). -/
theorem length_qhfmHash (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmHash n m l θ₀ θ₁ α msg).length = n * m := by
  unfold qhfmHash
  rw [List.length_flatMap]
  have hmap : ((List.finRange n).map fun i ↦
      (nodeBlock n m l θ₀ θ₁ α msg (i.val : ZMod n)).length) = List.replicate n m := by
    refine List.ext_getElem ?_ ?_
    · simp
    · intro k hk1 hk2
      simp [length_nodeBlock]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Fixed-length `Cslib.BitString (n * m)` view of `qhfmHash`. -/
noncomputable def qhfmHashBitString (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    Cslib.BitString (n * m) :=
  Cslib.BitString.ofList (n * m) (qhfmHash n m l θ₀ θ₁ α msg)

/-- QHFM hash function packaged on a `QHFMParams` parameter bundle. -/
noncomputable def QHFMParams.hash (p : QHFMParams) (msg : List Bool) : List Bool :=
  let _ : NeZero p.n := p.neZero_n
  qhfmHash p.n p.m p.l p.θ₀ p.θ₁ p.α msg

/-- Every `QHFMParams` instance outputs digests of exact bit length `p.digestLength = p.n * p.m`. -/
theorem QHFMParams.length_hash (p : QHFMParams) (msg : List Bool) :
    (p.hash msg).length = p.digestLength := by
  let _ : NeZero p.n := p.neZero_n
  exact length_qhfmHash p.n p.m p.l p.θ₀ p.θ₁ p.α msg

/-! ### Table 1 benchmark instances (`main.tex:223-242`) -/

private theorem pi_div_four_mem : Real.pi / 4 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem pi_div_three_mem : Real.pi / 3 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Table 1 instance `QHFM-296`: `n = 37, m = 8, l = 8, θ₀ = π/4, θ₁ = π/3, α = π/4`. -/
noncomputable def qhfm296 : QHFMParams where
  n := 37
  m := 8
  l := 8
  θ₀ := Real.pi / 4
  θ₁ := Real.pi / 3
  α := Real.pi / 4
  hn_odd := ⟨18, rfl⟩
  hm_pos := by norm_num
  hscale := by norm_num
  hθ₀ := pi_div_four_mem
  hθ₁ := pi_div_three_mem
  hα := pi_div_four_mem

/-- Table 1 instance `QHFM-264`: `n = 33, m = 8, l = 8, θ₀ = π/4, θ₁ = π/3, α = π/4`. -/
noncomputable def qhfm264 : QHFMParams where
  n := 33
  m := 8
  l := 8
  θ₀ := Real.pi / 4
  θ₁ := Real.pi / 3
  α := Real.pi / 4
  hn_odd := ⟨16, rfl⟩
  hm_pos := by norm_num
  hscale := by norm_num
  hθ₀ := pi_div_four_mem
  hθ₁ := pi_div_three_mem
  hα := pi_div_four_mem

/-- Table 1 instance `QHFM-221`: `n = 17, m = 13, l = 8, θ₀ = π/4, θ₁ = π/3, α = π/4`. -/
noncomputable def qhfm221 : QHFMParams where
  n := 17
  m := 13
  l := 8
  θ₀ := Real.pi / 4
  θ₁ := Real.pi / 3
  α := Real.pi / 4
  hn_odd := ⟨8, rfl⟩
  hm_pos := by norm_num
  hscale := by norm_num
  hθ₀ := pi_div_four_mem
  hθ₁ := pi_div_three_mem
  hα := pi_div_four_mem

/-- Table 1 instance `QHFM-200`: `n = 25, m = 8, l = 8, θ₀ = π/4, θ₁ = π/3, α = π/4`. -/
noncomputable def qhfm200 : QHFMParams where
  n := 25
  m := 8
  l := 8
  θ₀ := Real.pi / 4
  θ₁ := Real.pi / 3
  α := Real.pi / 4
  hn_odd := ⟨12, rfl⟩
  hm_pos := by norm_num
  hscale := by norm_num
  hθ₀ := pi_div_four_mem
  hθ₁ := pi_div_three_mem
  hα := pi_div_four_mem

/-- Table 1 instance `QHFM-195`: `n = 15, m = 13, l = 8, θ₀ = π/4, θ₁ = π/3, α = π/4`. -/
noncomputable def qhfm195 : QHFMParams where
  n := 15
  m := 13
  l := 8
  θ₀ := Real.pi / 4
  θ₁ := Real.pi / 3
  α := Real.pi / 4
  hn_odd := ⟨7, rfl⟩
  hm_pos := by norm_num
  hscale := by norm_num
  hθ₀ := pi_div_four_mem
  hθ₁ := pi_div_three_mem
  hα := pi_div_four_mem

/-- Table 1 instance `QHFM-136`: `n = 17, m = 8, l = 8, θ₀ = π/4, θ₁ = π/3, α = π/4`. -/
noncomputable def qhfm136 : QHFMParams where
  n := 17
  m := 8
  l := 8
  θ₀ := Real.pi / 4
  θ₁ := Real.pi / 3
  α := Real.pi / 4
  hn_odd := ⟨8, rfl⟩
  hm_pos := by norm_num
  hscale := by norm_num
  hθ₀ := pi_div_four_mem
  hθ₁ := pi_div_three_mem
  hα := pi_div_four_mem

/-- Table 1 instance `QHFM-120`: `n = 15, m = 8, l = 8, θ₀ = π/4, θ₁ = π/3, α = π/4`. -/
noncomputable def qhfm120 : QHFMParams where
  n := 15
  m := 8
  l := 8
  θ₀ := Real.pi / 4
  θ₁ := Real.pi / 3
  α := Real.pi / 4
  hn_odd := ⟨7, rfl⟩
  hm_pos := by norm_num
  hscale := by norm_num
  hθ₀ := pi_div_four_mem
  hθ₁ := pi_div_three_mem
  hα := pi_div_four_mem

/-- Explicit hash formula for Table 1's `QHFM-195` instance. -/
theorem qhfm195_hash_eq (msg : List Bool) :
    qhfm195.hash msg = qhfmHash 15 13 8 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) msg := by
  rfl

/-- All seven Table 1 instances satisfy the parameter constraints and produce digests of exact
bit lengths `296, 264, 221, 200, 195, 136, 120` (`main.tex:223-242`). -/
theorem table1_digest_lengths (msg : List Bool) :
    (qhfm296.hash msg).length = 296 ∧
    (qhfm264.hash msg).length = 264 ∧
    (qhfm221.hash msg).length = 221 ∧
    (qhfm200.hash msg).length = 200 ∧
    (qhfm195.hash msg).length = 195 ∧
    (qhfm136.hash msg).length = 136 ∧
    (qhfm120.hash msg).length = 120 :=
  ⟨QHFMParams.length_hash qhfm296 msg,
   QHFMParams.length_hash qhfm264 msg,
   QHFMParams.length_hash qhfm221 msg,
   QHFMParams.length_hash qhfm200 msg,
   QHFMParams.length_hash qhfm195 msg,
   QHFMParams.length_hash qhfm136 msg,
   QHFMParams.length_hash qhfm120 msg⟩

end Papers.arxiv_2105_14788
