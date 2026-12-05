module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aravind Gollakota, Daniel Liang, "On the
   Hardness of PAC-learning Stabilizer States with Noise", arXiv:2102.05174,
   https://arxiv.org/abs/2102.05174, DOI: https://doi.org/10.22331/q-2022-02-02-640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05174.Stabilizer
public import Papers.arxiv_2102_05174.NoiseTolerance
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lower Bounds via Direct Reduction from Learning Parities

This module formalizes Section 4.3 of arXiv:2102.05174:

* `parityPauli`, `parityPOVM` (Definition 4.9): the parity Pauli observables
  `P_x = ∑_y χ_x(y) |y⟩⟨y| = Z^x` (`pauliZPow_eq_sum_pureState`) and their two-outcome Pauli
  measurements `E_x = (I + P_x) / 2`.
* `basisStabilizerGroup`, `basisState`: every computational basis state `|y⟩⟨y|` is a stabilizer
  state (`basisStabilizerGroup_projector_eq`), and `quantumPConcept (basisState y) (parityPOVM x)`
  equals `signVal (x · y) = signVal (parityOn (supportFinset y) x)`.
* `basisSQ_to_paritySQ`, `paritySQ_to_basisSQ`, `basisPAC_to_parityPAC`, `parityPAC_to_basisPAC`
  (Proposition 4.10 / `prop:parity_hardness`): full equivalence between learning computational
  basis states under parity measurements and learning parities (both noiseless and under
  classification noise at rate `η`), hence learning stabilizer states is at least as hard as
  learning parities.
* `stabilizer_parityPOVM_sq_lower_bound` and `stabilizer_parityPOVM_sq_lower_bound_one_third`
  (Corollary 4.11 / `cor:stab-sq-lower`): exponential `2^{Ω(n)}` SQ lower bound for learning
  stabilizer states under uniform parity measurements even at constant squared loss `ε = 1 / 3`.
* `stabilizer_lpn_reduction` (Corollary 4.12 / `cor:stab-lpn`): PAC-learning stabilizer states
  under uniform parity measurements with classification noise rate `η` is at least as hard as
  Learning Parity with Noise (LPN) at noise rate `η`.
-/

public section

namespace Papers.arxiv_2102_05174

open Matrix Finset
open Cslib Cslib.Quantum Cslib.MachineLearning Cslib.MachineLearning.StatisticalQuery
open Cslib.Probability Cslib.BitString
open scoped BigOperators

private theorem bool_zero_eq_false' : (0 : Bool) = false := rfl

private theorem euclideanSingle_apply {ι : Type*} [DecidableEq ι] (y a : ι) (c : ℂ) :
    (EuclideanSpace.single y c).ofLp a = if a = y then c else 0 := by
  change (WithLp.toLp 2 (Pi.single y c : ι → ℂ)).ofLp a = if a = y then c else 0
  simp [Pi.single_apply]

/-! ### Definition 4.9: Parity measurements -/

/-- The signed Pauli operator `P_x = +Z^x ∈ 𝒫_n` for `x ∈ {0, 1}^n`. -/
@[expose] def parityPauli {n : ℕ} (x : Fin n → Bool) : SignedPauli n :=
  ⟨false, 0, x⟩

/-- **Definition 4.9 (Parity measurement)**: the two-outcome Pauli POVM `E_x = (I + P_x) / 2`
for `x ∈ {0, 1}^n`. -/
noncomputable def parityPOVM {n : ℕ} (x : Fin n → Bool) : TwoOutcomePOVM n :=
  (parityPauli x).toPOVM

/-- The matrix of `parityPauli x` is `pauliZPow x`. -/
theorem parityPauli_toMatrix {n : ℕ} (x : Fin n → Bool) :
    (parityPauli x).toMatrix = pauliZPow x := by
  rw [SignedPauli.toMatrix_eq, parityPauli, SignedPauli.overlapCount_zero_left]
  simp [signVal_false, pauliString, pauliXPow_zero]

/-- Explicit spectral decomposition `P_x = ∑_{y ∈ {0, 1}^n} χ_x(y) |y⟩⟨y|` matching
Definition 4.9 (`main.tex:367`). -/
theorem pauliZPow_eq_sum_pureState {n : ℕ} (x : Fin n → Bool) :
    pauliZPow x =
      ∑ y : Fin n → Bool,
        (signVal (x ⬝ᵥ y) : ℂ) • pureState (EuclideanSpace.single y (1 : ℂ)) := by
  ext a b
  simp only [pauliZPow_apply, Matrix.sum_apply, Matrix.smul_apply, pureState_apply, smul_eq_mul,
    euclideanSingle_apply]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, Finset.sum_eq_single a]
    · simp
    · intro y _ hy
      simp [hy.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  · rw [ite_eq_right hab]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hay : a = y
    · subst hay; simp [Ne.symm hab]
    · simp [hay]

/-! ### Computational basis states as stabilizer states -/

/-- The stabilizer group `{ (-1)^{y · b} Z^b : b ∈ {0, 1}^n }` of the computational basis state
`|y⟩⟨y|`. -/
def basisStabilizerGroup {n : ℕ} (y : Fin n → Bool) : StabilizerGroup n where
  elems := Finset.univ.image fun b : Fin n → Bool => ⟨y ⬝ᵥ b, 0, b⟩
  one_mem := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by
    ext i
    · simp [SignedPauli.one_sign, bool_zero_eq_false']
    · rfl
    · rfl⟩
  negOne_notMem := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro b h
    have hz : b = 0 := congrArg SignedPauli.z h
    subst hz
    have hs := congrArg SignedPauli.sign h
    simp [SignedPauli.negOne_sign, bool_zero_eq_false'] at hs
  commute := by
    intro P hP Q hQ
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hQ
    rw [SignedPauli.commute_iff_symplectic]
    simp [bool_zero_eq_false']
  mul_mem := by
    intro P hP Q hQ
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hQ
    refine ⟨⟨y ⬝ᵥ (b₁ + b₂), 0, b₁ + b₂⟩,
      Finset.mem_image.mpr ⟨b₁ + b₂, Finset.mem_univ _, rfl⟩, ?_⟩
    simp only [SignedPauli.toMatrix_eq, SignedPauli.overlapCount_zero_left, pow_zero, mul_one,
      pauliString, pauliXPow_zero, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pauliZPow_mul]
    congr 1
    rw [dotProduct_add]
    have hmul : signVal (y ⬝ᵥ b₁ + y ⬝ᵥ b₂) = signVal (y ⬝ᵥ b₂) * signVal (y ⬝ᵥ b₁) := by
      have hadd : ∀ u v : Bool, u + v = (u ^^ v) := fun u v => by cases u <;> cases v <;> rfl
      rw [hadd, mul_comm]
      exact signVal_xor (y ⬝ᵥ b₁) (y ⬝ᵥ b₂)
    exact_mod_cast hmul
  card_eq := by
    rw [Finset.card_image_of_injective]
    · simp [Fintype.card_bool, Fintype.card_fin]
    · intro b₁ b₂ h; exact congrArg SignedPauli.z h

/-- The computational basis state `|y⟩⟨y|` viewed as a `QuantumState n` via its stabilizer group. -/
noncomputable def basisState {n : ℕ} (y : Fin n → Bool) : QuantumState n :=
  (basisStabilizerGroup y).toState

/-- Every computational basis state belongs to the class of `n`-qubit stabilizer states. -/
theorem basisState_mem_stabilizerStates {n : ℕ} (y : Fin n → Bool) :
    basisState y ∈ Set.range (StabilizerGroup.toState (n := n)) :=
  ⟨basisStabilizerGroup y, rfl⟩

/-- The stabilizer projector of `basisStabilizerGroup y` is literally `|y⟩⟨y|`. -/
theorem basisStabilizerGroup_projector_eq {n : ℕ} (y : Fin n → Bool) :
    (basisStabilizerGroup y).projector = pureState (EuclideanSpace.single y (1 : ℂ)) := by
  rw [StabilizerGroup.projector_eq]
  ext a b
  simp only [basisStabilizerGroup, Matrix.smul_apply, Matrix.sum_apply, pureState_apply,
    euclideanSingle_apply, smul_eq_mul]
  rw [Finset.sum_image (fun b₁ _ b₂ _ h => congrArg SignedPauli.z h)]
  have hterm (z : Fin n → Bool) :
      (⟨y ⬝ᵥ z, 0, z⟩ : SignedPauli n).toMatrix a b =
        if a = b then (signVal (y ⬝ᵥ z) : ℂ) * (signVal (z ⬝ᵥ a) : ℂ) else 0 := by
    rw [SignedPauli.toMatrix_eq, SignedPauli.overlapCount_zero_left]
    simp only [pow_zero, mul_one, pauliString, pauliXPow_zero, Matrix.one_mul, Matrix.smul_apply,
      pauliZPow_apply, smul_eq_mul]
    split_ifs with h
    · subst h; simp
    · simp
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hsum := sum_signVal_dotProduct_mul_signVal_dotProduct y a
    have hcast : (∑ z : Fin n → Bool, (signVal (y ⬝ᵥ z) : ℂ) * (signVal (z ⬝ᵥ a) : ℂ)) =
        ((∑ z : Fin n → Bool, signVal (y ⬝ᵥ z) * signVal (a ⬝ᵥ z) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun z _ => by rw [dotProduct_comm z a]
    rw [hcast, hsum]
    by_cases hya : y = a
    · subst hya
      simp only [↓reduceIte, Fintype.card_fin, mul_one, star_one]
      push_cast
      exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
    · simp [hya, Ne.symm hya]
  · simp only [hab, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    by_cases hay : a = y
    · subst hay; simp [Ne.symm hab]
    · simp [hay]

theorem basisState_val {n : ℕ} (y : Fin n → Bool) :
    (basisState y).val = pureState (EuclideanSpace.single y (1 : ℂ)) := by
  rw [basisState, StabilizerGroup.toState_val, basisStabilizerGroup_projector_eq]

/-- Indicator bitstring of a subset `S ⊆ Fin n`. -/
def indicatorBitString {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

/-- Support subset `{ i | y i = true }` of a bitstring `y : Fin n → Bool`. -/
def supportFinset {n : ℕ} (y : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => y i = true

theorem indicatorBitString_supportFinset {n : ℕ} (y : Fin n → Bool) :
    indicatorBitString (supportFinset y) = y := by
  funext i
  cases hy : y i <;> simp [indicatorBitString, supportFinset, hy]

theorem supportFinset_indicatorBitString {n : ℕ} (S : Finset (Fin n)) :
    supportFinset (indicatorBitString S) = S := by
  ext i
  simp [supportFinset, indicatorBitString]

/-- Dot product with `indicatorBitString S` equals `Cslib.parityOn S`. -/
theorem dotProduct_indicatorBitString {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    x ⬝ᵥ indicatorBitString S = parityOn S x := by
  rw [parityOn_eq_sum, dotProduct]
  have hterm : ∀ i : Fin n, x i * indicatorBitString S i = if i ∈ S then x i else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [indicatorBitString, hi, decide_true, ↓reduceIte]
      cases x i <;> rfl
    · simp only [indicatorBitString, hi, decide_false, ↓reduceIte]
      cases x i <;> rfl
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- Exact p-concept value of `|y⟩⟨y|` on parity measurement `E_x`:
`f_{|y⟩⟨y|}(E_x) = signVal (x · y) = (-1)^{x · y}`. -/
theorem quantumPConcept_basisState_parityPOVM {n : ℕ} (y x : Fin n → Bool) :
    quantumPConcept (basisState y).val (parityPOVM x) = signVal (x ⬝ᵥ y) := by
  rw [basisState, StabilizerGroup.toState_val, parityPOVM,
    SignedPauli.quantumPConcept_toPOVM (basisStabilizerGroup y).isDensityMatrix_projector,
    basisStabilizerGroup_projector_eq, parityPauli_toMatrix]
  have htr : (pauliZPow x * pureState (EuclideanSpace.single y (1 : ℂ))).trace =
      (signVal (x ⬝ᵥ y) : ℂ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, pauliZPow_apply, pureState_apply,
      euclideanSingle_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hz; simp [hz.symm]
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [ha]
    · intro h; exact absurd (Finset.mem_univ y) h
  rw [htr, Complex.ofReal_re]

/-- For `S ⊆ Fin n`, `f_{|1_S⟩⟨1_S|}(E_x) = signVal (parityOn S x)`. -/
theorem quantumPConcept_basisState_indicator {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    quantumPConcept (basisState (indicatorBitString S)).val (parityPOVM x) =
      signVal (parityOn S x) := by
  rw [quantumPConcept_basisState_parityPOVM, dotProduct_indicatorBitString]

/-- Measurement outcome distribution of `parityPOVM x` on `|y⟩⟨y|` is deterministic at `x · y`. -/
theorem measureDensity_basisState_parityPOVM {n : ℕ} (y x : Fin n → Bool) :
    (parityPOVM x).measureDensity (basisState y).val (basisState y).prop =
      PMF.pure (x ⬝ᵥ y) := by
  have h := pconceptLabelPMF_quantumPConcept (basisState y).prop (parityPOVM x)
  ext b
  rw [← h]
  cases b
  · rw [pconceptLabelPMF_false, quantumPConcept_basisState_parityPOVM]
    cases x ⬝ᵥ y <;>
      simp [signVal_false, signVal_true, PMF.pure_apply]
  · rw [pconceptLabelPMF_true, quantumPConcept_basisState_parityPOVM]
    cases x ⬝ᵥ y <;>
      simp [signVal_false, signVal_true, PMF.pure_apply]

/-! ### Proposition 4.10 (`prop:parity_hardness`): Equivalence with learning parities -/

/-- Round any `n`-qubit quantum state `σ` to a Boolean parity hypothesis via `parityPOVM`:
output `true` iff `f_σ(E_x) < 0` (equivalently `Tr(E_x σ) < 1 / 2`). -/
noncomputable def roundStateToBool {n : ℕ} (σ : QuantumState n) : (Fin n → Bool) → Bool :=
  fun x => decide (quantumPConcept σ.val (parityPOVM x) < 0)

/-- Rounding a p-concept to `Bool` via threshold `0` incurs disagreement error at most the squared
loss against any `±1`-valued Boolean target `c` (with no constant-factor loss). -/
theorem disagreement_roundStateToBool_le_sqLoss {n : ℕ} (D : PMF (Fin n → Bool))
    (σ : QuantumState n) (c : (Fin n → Bool) → Bool) :
    disagreement D c (roundStateToBool σ) ≤
      pconceptSqLoss D (fun x => quantumPConcept σ.val (parityPOVM x))
        (fun x => signVal (c x)) := by
  rw [disagreement, pconceptSqLoss_eq_sum]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  set p := quantumPConcept σ.val (parityPOVM x)
  change (if c x = decide (p < 0) then (0 : ℝ) else 1) ≤ (p - signVal (c x)) * (p - signVal (c x))
  by_cases heq : c x = decide (p < 0)
  · rw [ite_eq_left heq]
    exact mul_self_nonneg _
  · rw [ite_eq_right heq]
    cases hcx : c x
    · have hlt : p < 0 := by
        have : decide (p < 0) = true := by
          cases hd : decide (p < 0)
          · exact absurd (hcx.trans hd.symm) heq
          · rfl
        exact of_decide_eq_true this
      rw [signVal_false]
      nlinarith
    · have hge : 0 ≤ p := by
        have : decide (p < 0) = false := by
          cases hd : decide (p < 0)
          · rfl
          · exact absurd (hcx.trans hd.symm) heq
        exact not_lt.mp (of_decide_eq_false this)
      rw [signVal_true]
      nlinarith

/-- **Proposition 4.10 (`prop:parity_hardness`, SQ forward direction)**:
any stateless SQ learner for a class `F` containing all computational basis states under `D` on
`parityPOVM` yields a stateless Boolean SQ learner for all parities under `D` with the same query
count `q`, same tolerance `τ`, and disagreement error at most `ε`. -/
theorem basisSQ_to_paritySQ {n : ℕ} {D : PMF (Fin n → Bool)} {F : Set (QuantumState n)}
    (hbasis : ∀ y : Fin n → Bool, basisState y ∈ F)
    {A : SQAlgorithm (Fin n → Bool) (QuantumState n)} {q : ℕ} (hq : A.IsQueryBounded q)
    {τ ε : ℝ} (hA : QuantumSQLearnsStateless parityPOVM A D F τ ε) :
    let A' : StatisticalQuery.Algorithm (Fin n → Bool) := A.bind fun σ => pure (roundStateToBool σ)
    A'.IsQueryBounded q ∧
      LearnsStateless A' D { f | ∃ S : Finset (Fin n), f = parityOn S } τ ε := by
  dsimp only
  refine ⟨hq.bind fun _ => OracleComp.IsCostBounded.pure _ 0, ?_⟩
  rintro _ ⟨S, rfl⟩ answer hanswer
  let y := indicatorBitString S
  have hc_mem : (fun x => quantumPConcept (basisState y).val (parityPOVM x)) ∈
      (fun ρ : QuantumState n => fun x => quantumPConcept ρ.val (parityPOVM x)) '' F :=
    ⟨basisState y, hbasis y, rfl⟩
  have hpc : (fun x => quantumPConcept (basisState y).val (parityPOVM x)) =
      fun x => signVal (parityOn S x) :=
    funext fun x => quantumPConcept_basisState_indicator S x
  have hvalid : ∀ φ, |answer φ -
      pconceptExpect D (fun x => quantumPConcept (basisState y).val (parityPOVM x)) φ| ≤ τ := by
    intro φ
    have heq : pconceptExpect D
        (fun x => quantumPConcept (basisState y).val (parityPOVM x)) φ =
        StatisticalQuery.expect D (parityOn S) φ := by
      rw [hpc, pconceptExpect_signVal]
    rw [heq]
    exact hanswer φ
  have hloss := hA _ hc_mem answer hvalid
  have hrun : StatisticalQuery.run (A.bind fun σ => pure (roundStateToBool σ)) answer =
      roundStateToBool (runSQ A answer) := by
    rw [runSQ_eq]
    simp [StatisticalQuery.run]
    rfl
  rw [hrun]
  refine (disagreement_roundStateToBool_le_sqLoss D (runSQ A answer) (parityOn S)).trans ?_
  rw [← hpc]
  exact hloss

/-- **Proposition 4.10 (`prop:parity_hardness`, SQ reverse direction)**:
any Boolean SQ learner for parities under `D` yields a p-concept SQ learner for computational basis
states under `D` on `parityPOVM` with the same query count `q`, same tolerance `τ`, and squared
loss at most `4 ε`. -/
theorem paritySQ_to_basisSQ {n : ℕ} {D : PMF (Fin n → Bool)}
    {A : StatisticalQuery.Algorithm (Fin n → Bool)} {τ ε : ℝ}
    (hA : Learns A D { f | ∃ S : Finset (Fin n), f = parityOn S } τ ε) :
    PConceptSQLearns A (fun h x => signVal (h x)) D
      ((fun ρ : QuantumState n => fun x => quantumPConcept ρ.val (parityPOVM x)) ''
        Set.range basisState) τ (4 * ε) := by
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩ h hh
  let S := supportFinset y
  have hy : indicatorBitString S = y := indicatorBitString_supportFinset y
  have hvalid_eq : pconceptValid D (fun x => quantumPConcept (basisState y).val (parityPOVM x)) τ =
      StatisticalQuery.valid D (parityOn S) τ := by
    funext φ
    ext a
    simp only [mem_pconceptValid_iff, StatisticalQuery.valid, Set.mem_ofPred_eq]
    have heq : pconceptExpect D (fun x => quantumPConcept (basisState y).val (parityPOVM x)) φ =
        StatisticalQuery.expect D (parityOn S) φ := by
      have hpc : (fun x => quantumPConcept (basisState y).val (parityPOVM x)) =
          fun x => signVal (parityOn S x) := by
        funext x; rw [← hy, quantumPConcept_basisState_indicator]
      rw [hpc, pconceptExpect_signVal]
    rw [heq]
  rw [hvalid_eq] at hh
  have hdis := hA (parityOn S) ⟨S, rfl⟩ h hh
  have hsq : pconceptSqLoss D (fun x => signVal (h x))
      (fun x => quantumPConcept (basisState y).val (parityPOVM x)) =
      4 * disagreement D (parityOn S) h := by
    have hpc : (fun x => quantumPConcept (basisState y).val (parityPOVM x)) =
        fun x => signVal (parityOn S x) := by
      funext x; rw [← hy, quantumPConcept_basisState_indicator]
    rw [hpc, pconceptSqLoss_eq_sum, disagreement, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases h1 : parityOn S x <;> cases h2 : h x <;>
      simp [signVal_false, signVal_true] <;> ring
  rw [hsq]
  linarith

/-- **Classification-noise example distribution** for a Boolean target `c` under `D` at noise rate
`η ∈ [0, 1]`: draw `x ∼ D` and flip `c x` independently with probability `η`. -/
noncomputable def noisyBoolExamplePMF {X : Type*} (D : PMF X) (c : X → Bool)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : PMF (X × Bool) :=
  pconceptExamplePMF D (fun x => (1 - 2 * η) * signVal (c x)) (show IsPConcept _ from fun x => by
    rw [abs_mul]
    have h1 : |signVal (c x)| = 1 := by cases c x <;> simp [signVal_false, signVal_true]
    rw [h1, mul_one, abs_le]
    constructor <;> linarith)

/-- **Classification-noise quantum example distribution** for a quantum state `ρ` under measurement
distribution `D` at noise rate `η ∈ [0, 1]`: draw `e ∼ D`, perform `meas e` on `ρ`, and flip the
binary outcome independently with probability `η`. -/
noncomputable def noisyQuantumExamplePMF {n : ℕ} {E : Type*} (meas : E → TwoOutcomePOVM n)
    (D : PMF E) (ρ : QuantumState n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : PMF (E × Bool) :=
  pconceptExamplePMF D (fun e => (1 - 2 * η) * quantumPConcept ρ.val (meas e))
    (show IsPConcept _ from fun e => by
      rw [abs_mul]
      have h1 : |1 - 2 * η| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |quantumPConcept ρ.val (meas e)| ≤ 1 :=
        abs_quantumPConcept_le_one ρ.prop (meas e)
      nlinarith [abs_nonneg (1 - 2 * η), abs_nonneg (quantumPConcept ρ.val (meas e))])

/-- Exact identity of classification-noise example distributions between `|1_S⟩⟨1_S|` under
`parityPOVM` and `parityOn S` at any noise rate `η ∈ [0, 1]`. -/
theorem noisyQuantumExamplePMF_basisState_eq_noisyParity {n : ℕ} (D : PMF (Fin n → Bool))
    (S : Finset (Fin n)) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    noisyQuantumExamplePMF parityPOVM D (basisState (indicatorBitString S)) η hη0 hη1 =
      noisyBoolExamplePMF D (parityOn S) η hη0 hη1 := by
  ext ⟨x, b⟩
  rw [noisyQuantumExamplePMF, noisyBoolExamplePMF, pconceptExamplePMF_apply,
    pconceptExamplePMF_apply]
  congr 1
  cases b
  · rw [pconceptLabelPMF_false, pconceptLabelPMF_false, quantumPConcept_basisState_indicator]
  · rw [pconceptLabelPMF_true, pconceptLabelPMF_true, quantumPConcept_basisState_indicator]

/-- **Proposition 4.10 (`prop:parity_hardness`, PAC with classification noise — forward)**:
any `m`-sample randomized PAC learner `L` for a class `F` containing all computational basis states
under `D` on `parityPOVM` with classification noise rate `η` (squared loss `≤ ε`, failure prob
`≤ δ`) immediately yields an `m`-sample randomized PAC learner for all parities under `D` with
classification noise rate `η` (disagreement `≤ ε`, failure prob `≤ δ`). -/
theorem basisPAC_to_parityPAC {n m : ℕ} {D : PMF (Fin n → Bool)} {F : Set (QuantumState n)}
    (hbasis : ∀ y : Fin n → Bool, basisState y ∈ F)
    (L : (Fin m → (Fin n → Bool) × Bool) → PMF (QuantumState n))
    {η ε : ℝ} {δ : ENNReal} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hL : ∀ ρ ∈ F,
      ((PMF.pi fun _ : Fin m =>
        noisyQuantumExamplePMF parityPOVM D ρ η hη0 hη1).bind L).toOuterMeasure
        { σ | ε < pconceptSqLoss D (fun x => quantumPConcept σ.val (parityPOVM x))
            (fun x => quantumPConcept ρ.val (parityPOVM x)) } ≤ δ) :
    let L' : (Fin m → (Fin n → Bool) × Bool) → PMF ((Fin n → Bool) → Bool) :=
      fun sample => (L sample).map roundStateToBool
    ∀ S : Finset (Fin n),
      ((PMF.pi fun _ : Fin m =>
        noisyBoolExamplePMF D (parityOn S) η hη0 hη1).bind L').toOuterMeasure
        { h | ε < disagreement D (parityOn S) h } ≤ δ := by
  intro L' S
  let y := indicatorBitString S
  have hdist :
      (PMF.pi fun _ : Fin m => noisyBoolExamplePMF D (parityOn S) η hη0 hη1).bind L' =
      ((PMF.pi fun _ : Fin m =>
        noisyQuantumExamplePMF parityPOVM D (basisState y) η hη0 hη1).bind L).map
          roundStateToBool := by
    dsimp only [L', y]
    simp_rw [noisyQuantumExamplePMF_basisState_eq_noisyParity]
    rw [PMF.map_bind]
  rw [hdist, PMF.toOuterMeasure_map_apply]
  refine (((PMF.pi fun _ : Fin m =>
    noisyQuantumExamplePMF parityPOVM D (basisState y) η hη0 hη1).bind L).toOuterMeasure.mono
      fun σ hσ => ?_).trans (hL (basisState y) (hbasis y))
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hσ ⊢
  have hle := disagreement_roundStateToBool_le_sqLoss D σ (parityOn S)
  have hpc : (fun x => quantumPConcept (basisState y).val (parityPOVM x)) =
      fun x => signVal (parityOn S x) :=
    funext fun x => quantumPConcept_basisState_indicator S x
  rw [hpc]
  exact hσ.trans_le hle

/-- **Proposition 4.10 (`prop:parity_hardness`, PAC with classification noise — reverse)**:
any `m`-sample randomized PAC learner `L` for parities under `D` with classification noise rate `η`
(disagreement `≤ ε`, failure prob `≤ δ`) yields an `m`-sample randomized p-concept PAC learner for
computational basis states under `D` on `parityPOVM` with noise rate `η` (squared loss `≤ 4 ε`,
failure prob `≤ δ`). -/
theorem parityPAC_to_basisPAC {n m : ℕ} {D : PMF (Fin n → Bool)}
    (L : (Fin m → (Fin n → Bool) × Bool) → PMF ((Fin n → Bool) → Bool))
    {η ε : ℝ} {δ : ENNReal} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hL : ∀ S : Finset (Fin n),
      ((PMF.pi fun _ : Fin m =>
        noisyBoolExamplePMF D (parityOn S) η hη0 hη1).bind L).toOuterMeasure
        { h | ε < disagreement D (parityOn S) h } ≤ δ) :
    let L' : (Fin m → (Fin n → Bool) × Bool) → PMF ((Fin n → Bool) → ℝ) :=
      fun sample => (L sample).map fun h x => signVal (h x)
    ∀ y : Fin n → Bool,
      ((PMF.pi fun _ : Fin m =>
        noisyQuantumExamplePMF parityPOVM D (basisState y) η hη0 hη1).bind L').toOuterMeasure
        { g | 4 * ε < pconceptSqLoss D g
            (fun x => quantumPConcept (basisState y).val (parityPOVM x)) } ≤ δ := by
  intro L' y
  let S := supportFinset y
  have hy : indicatorBitString S = y := indicatorBitString_supportFinset y
  have hdist :
      (PMF.pi fun _ : Fin m =>
        noisyQuantumExamplePMF parityPOVM D (basisState y) η hη0 hη1).bind L' =
      ((PMF.pi fun _ : Fin m =>
        noisyBoolExamplePMF D (parityOn S) η hη0 hη1).bind L).map fun h x => signVal (h x) := by
    dsimp only [L']
    rw [← hy]
    simp_rw [noisyQuantumExamplePMF_basisState_eq_noisyParity]
    rw [PMF.map_bind]
  rw [hdist, PMF.toOuterMeasure_map_apply]
  refine (((PMF.pi fun _ : Fin m =>
    noisyBoolExamplePMF D (parityOn S) η hη0 hη1).bind L).toOuterMeasure.mono
      fun h hh => ?_).trans (hL S)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hh ⊢
  have hsq : pconceptSqLoss D (fun x => signVal (h x))
      (fun x => quantumPConcept (basisState y).val (parityPOVM x)) =
      4 * disagreement D (parityOn S) h := by
    have hpc : (fun x => quantumPConcept (basisState y).val (parityPOVM x)) =
        fun x => signVal (parityOn S x) := by
      funext x; rw [← hy, quantumPConcept_basisState_indicator]
    rw [hpc, pconceptSqLoss_eq_sum, disagreement, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases h1 : parityOn S x <;> cases h2 : h x <;>
      simp [signVal_false, signVal_true] <;> ring
  rw [hsq] at hh
  linarith

/-! ### Corollary 4.11 (`cor:stab-sq-lower`) & Corollary 4.12 (`cor:stab-lpn`) -/

/-- **Corollary 4.11 (`cor:stab-sq-lower`)**:
any stateless SQ learner for `n`-qubit stabilizer states under the uniform distribution on parity
measurements using at most `q` queries of tolerance `τ > 0` up to squared loss `ε ∈ [0, 1 / 2)`
satisfies `2^n ≤ q / τ^2 + 1 / (1 - 2 ε)^2` (hence requires `2^{Ω(n)}` queries or tolerance
`2^{-Ω(n)}`). -/
theorem stabilizer_parityPOVM_sq_lower_bound (n : ℕ)
    {A : SQAlgorithm (Fin n → Bool) (QuantumState n)} {q : ℕ} (hq : A.IsQueryBounded q)
    {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hA : QuantumSQLearnsStateless parityPOVM A (PMF.uniformOfFintype (Fin n → Bool))
      (Set.range StabilizerGroup.toState) τ ε) :
    (2 : ℝ) ^ n ≤ q / τ ^ 2 + 1 / (1 - 2 * ε) ^ 2 := by
  obtain ⟨hq', hlearn⟩ := basisSQ_to_paritySQ basisState_mem_stabilizerStates hq hA
  exact kearns_parity_sq_lower_bound (n := n) hlearn hq' (fun S => ⟨S, rfl⟩) hτ hε0 hε

/-- **Corollary 4.11 (`cor:stab-sq-lower`, constant error `ε = 1 / 3`)**:
at constant squared loss `ε = 1 / 3`, `2^n ≤ q / τ^2 + 9`. -/
theorem stabilizer_parityPOVM_sq_lower_bound_one_third (n : ℕ)
    {A : SQAlgorithm (Fin n → Bool) (QuantumState n)} {q : ℕ} (hq : A.IsQueryBounded q)
    {τ : ℝ} (hτ : 0 < τ)
    (hA : QuantumSQLearnsStateless parityPOVM A (PMF.uniformOfFintype (Fin n → Bool))
      (Set.range StabilizerGroup.toState) τ (1 / 3)) :
    (2 : ℝ) ^ n ≤ q / τ ^ 2 + 9 := by
  have h := stabilizer_parityPOVM_sq_lower_bound n hq hτ (by norm_num) (by norm_num) hA
  norm_num at h
  exact h

/-- **Corollary 4.12 (`cor:stab-lpn`)**:
PAC-learning `n`-qubit stabilizer states under the uniform distribution on parity measurements
with classification noise rate `η ∈ [0, 1]` is at least as hard as Learning Parity with Noise
(LPN) at noise rate `η`. -/
theorem stabilizer_lpn_reduction {n m : ℕ}
    (L : (Fin m → (Fin n → Bool) × Bool) → PMF (QuantumState n))
    {η ε : ℝ} {δ : ENNReal} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hL : ∀ S : StabilizerGroup n,
      ((PMF.pi fun _ : Fin m =>
        noisyQuantumExamplePMF parityPOVM (PMF.uniformOfFintype (Fin n → Bool))
          S.toState η hη0 hη1).bind L).toOuterMeasure
        { σ | ε < pconceptSqLoss (PMF.uniformOfFintype (Fin n → Bool))
            (fun x => quantumPConcept σ.val (parityPOVM x))
            (fun x => quantumPConcept S.projector (parityPOVM x)) } ≤ δ) :
    let L' : (Fin m → (Fin n → Bool) × Bool) → PMF ((Fin n → Bool) → Bool) :=
      fun sample => (L sample).map roundStateToBool
    ∀ S : Finset (Fin n),
      ((PMF.pi fun _ : Fin m =>
        noisyBoolExamplePMF (PMF.uniformOfFintype (Fin n → Bool)) (parityOn S) η hη0 hη1).bind
          L').toOuterMeasure
        { h | ε < disagreement (PMF.uniformOfFintype (Fin n → Bool)) (parityOn S) h } ≤ δ := by
  refine basisPAC_to_parityPAC (F := Set.range StabilizerGroup.toState)
    basisState_mem_stabilizerStates L hη0 hη1 ?_
  rintro _ ⟨S, rfl⟩
  simpa only [StabilizerGroup.toState_val] using hL S

end Papers.arxiv_2102_05174
