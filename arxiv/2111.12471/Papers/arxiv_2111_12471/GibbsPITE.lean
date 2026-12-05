module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichi Kosugi, Yusuke Nishiya, Hirofumi
   Nishi, Yu-ichiro Matsushita, "Probabilistic imaginary-time evolution by using forward and
   backward real-time evolution with a single ancilla: first-quantized eigensolver of quantum
   chemistry for ground states", arXiv:2111.12471, https://arxiv.org/abs/2111.12471. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2111_12471.ExactPITE
public import TauCeti.Analysis.CStarAlgebra.Action.Gibbs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# PITE for Finite-Temperature Gibbs States and Partition Functions

This module formalizes Section 2.3 (`sec:methods:PITE_for_finite_temperatures`, Fig. 3) of
Kosugi, Nishiya, Nishi, and Matsushita, `arXiv:2111.12471`, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2111_12471.partitionFunction`, `partitionFunctionReal`: Partition function
  `Z(β) = Tr exp(-β H)` (line 897).
* `Papers.arxiv_2111_12471.helmholtzFreeEnergy`: Helmholtz free energy `F(β) = -(ln Z(β)) / β`
  (line 890).
* `Papers.arxiv_2111_12471.gibbsDensity`: Normalized Gibbs density matrix
  `e^{-β H} / Z(β)` (line 903).
* `Papers.arxiv_2111_12471.gateUME`: `2n`-qubit Bell-pair preparation unitary `U_ME`
  (Fig. 3(a)).
* `Papers.arxiv_2111_12471.gibbsPreMeasureState`: `(2n + 1)`-qubit state `|Ψ⟩` produced by
  `C_Gibbs` immediately before ancilla measurement (Eq. (9), lines 916–949).
* `Papers.arxiv_2111_12471.gibbsReducedDensity`: Reduced `(n + 1)`-qubit density operator
  `ρ = Tr_env |Ψ⟩⟨Ψ|` (lines 957–986).

## Main results

* `isDensityMatrix_gibbsDensity`: `gibbsDensity H β` is a valid quantum density matrix
  (`Cslib.Quantum.IsDensityMatrix`).
* `gibbsState_eq_trace_gibbsDensity`: Exact bridge to `TauCeti`'s `Matrix.gibbsState`.
* `exp_neg_beta_mul_helmholtzFreeEnergy`: Thermodynamic identity `e^{-β F(β)} = Z(β)`.
* `gateUME_mem_unitaryGroup`, `gateUME_apply_zero`: `U_ME` is unitary and prepares
  `Cslib.Quantum.maxEntangled (Fin n → Bool)` from `|0⟩^⊗n ⊗ |0⟩^⊗n`.
* `gibbsReducedDensity_eq`: Explicit 4-block Kronecker form of `ρ = Tr_env |Ψ⟩⟨Ψ|`.
* `gibbs_successProb_eq`: Eq. (8) (`PITE_at_finite_temperatures:prob_0`),
  `P₀ = Tr(P₀ ρ) = m₀² Z(β) / |ι|`.
* `gibbs_postMeasure_eq`: Post-measurement state `P₀ ρ P₀ / P₀ = (e^{-β H} / Z(β)) ⊗ |0⟩⟨0|`.
* `gibbs_partitionFunction_and_prob_bounds`: Spectral bounds showing `Z(β) = Θ(|ι|)` and
  `P₀ = Θ(1)` for uniformly bounded spectra.
-/

public section

noncomputable section

open Complex Matrix Cslib.Quantum
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2111_12471

/-! ### Partition function, free energy, and Gibbs density matrix -/

section GibbsCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partition function `Z(β) = Tr exp(-β H)` (Section 2.3, line 897). -/
def partitionFunction (H : Matrix ι ι ℂ) (β : ℝ) : ℂ :=
  (NormedSpace.exp (-(β • H))).trace

/-- Real-valued partition function `Z(β) ∈ ℝ`. -/
def partitionFunctionReal (H : Matrix ι ι ℂ) (β : ℝ) : ℝ :=
  (partitionFunction H β).re

/-- Helmholtz free energy `F(β) = -(ln Z(β)) / β` (Section 2.3, line 890). -/
def helmholtzFreeEnergy (H : Matrix ι ι ℂ) (β : ℝ) : ℝ :=
  -(Real.log (partitionFunctionReal H β)) / β

/-- Normalized Gibbs density matrix `ρ_Gibbs(β) = exp(-β H) / Z(β)` (Section 2.3, line 903). -/
def gibbsDensity (H : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ :=
  (partitionFunction H β)⁻¹ • NormedSpace.exp (-(β • H))

/-- Spectral formula for the partition function: `Z(β) = ∑_j exp(-β ε_j)`. -/
theorem partitionFunction_eq_sum_exp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    partitionFunction H β = ∑ j : ι, ((Real.exp (-(β * hH.eigenvalues j)) : ℝ) : ℂ) := by
  have hsmul : -(β • H) = ((-β : ℝ) : ℂ) • H := by
    ext i j; simp [Complex.real_smul]
  unfold partitionFunction
  rw [hsmul, exp_smul_eq_conjStarAlgAut hH ((-β : ℝ) : ℂ), Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, neg_mul]

/-- `partitionFunction H β` equals the complex coercion of `partitionFunctionReal H β`. -/
theorem ofReal_partitionFunctionReal {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (partitionFunctionReal H β : ℂ) = partitionFunction H β := by
  unfold partitionFunctionReal
  rw [partitionFunction_eq_sum_exp hH β, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- `partitionFunctionReal H β = ∑_j exp(-β ε_j)`. -/
theorem partitionFunctionReal_eq_sum_exp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    partitionFunctionReal H β = ∑ j : ι, Real.exp (-(β * hH.eigenvalues j)) := by
  exact Complex.ofReal_injective <| by
    rw [ofReal_partitionFunctionReal hH β, partitionFunction_eq_sum_exp hH β, Complex.ofReal_sum]

/-- Positivity of the partition function `0 < Z(β)` for any Hermitian `H` on a nonempty space. -/
theorem partitionFunctionReal_pos [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < partitionFunctionReal H β := by
  rw [partitionFunctionReal_eq_sum_exp hH β]
  exact Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- `partitionFunction H β ≠ 0` for any Hermitian `H` on a nonempty space. -/
theorem partitionFunction_ne_zero [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    partitionFunction H β ≠ 0 := by
  rw [← ofReal_partitionFunctionReal hH β]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (partitionFunctionReal_pos hH β))

/-- Thermodynamic identity `exp(-β F(β)) = Z(β)` (Section 2.3, lines 890 & 1023). -/
theorem exp_neg_beta_mul_helmholtzFreeEnergy [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {β : ℝ} (hβ : β ≠ 0) :
    Real.exp (-(β * helmholtzFreeEnergy H β)) = partitionFunctionReal H β := by
  unfold helmholtzFreeEnergy
  have harg : -(β * (-(Real.log (partitionFunctionReal H β)) / β)) =
      Real.log (partitionFunctionReal H β) := by
    field_simp [hβ]
  rw [harg, Real.exp_log (partitionFunctionReal_pos hH β)]

/-- The Gibbs density matrix `e^{-β H} / Z(β)` is a valid density matrix
(`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_gibbsDensity [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β : ℝ) : IsDensityMatrix (gibbsDensity H β) := by
  have hpos : 0 < partitionFunctionReal H β := partitionFunctionReal_pos hH β
  have hZne : partitionFunction H β ≠ 0 := partitionFunction_ne_zero hH β
  have hpsd_exp : (NormedSpace.exp (-(β • H))).PosSemidef := by
    have h1 : iteOp H 1 β = NormedSpace.exp (-(β • H)) := by
      rw [iteOp_eq]; simp
    rw [← h1]
    exact (iteOp_posDef hH one_pos β).posSemidef
  refine ⟨?_, ?_⟩
  · unfold gibbsDensity
    rw [← ofReal_partitionFunctionReal hH β, ← Complex.ofReal_inv]
    have hsm : (((partitionFunctionReal H β)⁻¹ : ℝ) : ℂ) • NormedSpace.exp (-(β • H)) =
        (partitionFunctionReal H β)⁻¹ • NormedSpace.exp (-(β • H)) := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact hpsd_exp.smul (inv_nonneg.mpr hpos.le)
  · unfold gibbsDensity
    rw [Matrix.trace_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hZne

/-- Direct equivalence with `TauCeti`'s C*-algebraic `Matrix.gibbsState`:
`Matrix.gibbsState H hH β x = Tr(gibbsDensity H β * x)`. -/
theorem gibbsState_eq_trace_gibbsDensity [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β : ℝ) (x : Matrix ι ι ℂ) :
    Matrix.gibbsState H hH β x = (gibbsDensity H β * x).trace := by
  rw [hH.gibbsState_apply β x, gibbsDensity, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    div_eq_inv_mul, partitionFunction]

/-- Relation between `iteOp H m₀ (β / 2)` squared and the Boltzmann operator:
`M² = m₀² exp(-β H)` when `Δτ = β / 2` (Section 2.3, line 914). -/
theorem iteOp_half_sq (H : Matrix ι ι ℂ) (m₀ β : ℝ) :
    iteOp H m₀ (β / 2) ^ 2 = ((m₀ ^ 2 : ℝ) : ℂ) • NormedSpace.exp (-(β • H)) := by
  have hsq_exp : NormedSpace.exp (-((β / 2) • H)) * NormedSpace.exp (-((β / 2) • H)) =
      NormedSpace.exp (-(β • H)) := by
    have h := Matrix.exp_eq_mul_exp_half (-(β • H))
    have harg : (1 / 2 : ℝ) • (-(β • H)) = -((β / 2) • H) := by
      ext i j; simp [Complex.real_smul]; ring
    rw [harg] at h
    exact h.symm
  have hM : iteOp H m₀ (β / 2) = (m₀ : ℂ) • NormedSpace.exp (-((β / 2) • H)) :=
    iteOp_eq H m₀ (β / 2)
  rw [sq, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq_exp]
  congr 1
  push_cast; ring

end GibbsCore

/-! ### `2n`-qubit maximally entangled state gate `U_ME` (Fig. 3(a)) -/

/-- `n`-qubit transversal Hadamard layer `H^{⊗ n}` on `Fin n → Bool`. -/
def hadamardLayer (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ ∏ q : Fin n, Gate.hadamardMatrix (y q) (x q)

/-- `2n`-qubit transversal CNOT layer from the first `n`-qubit register to the second. -/
def cnotLayer (n : ℕ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = (fun i ↦ xor (q.2 i) (q.1 i)) then 1 else 0

/-- `2n`-qubit gate `U_ME` preparing `n` Bell pairs from `|0⟩^{⊗ n} ⊗ |0⟩^{⊗ n}` (Fig. 3(a)). -/
def gateUME (n : ℕ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  cnotLayer n * (hadamardLayer n ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))

/-- `hadamardLayer n` is unitary. -/
theorem hadamardLayer_mem_unitaryGroup (n : ℕ) :
    hadamardLayer n ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext y z
  simp only [hadamardLayer, Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply, star_prod]
  have hfact :
      ∑ x : Fin n → Bool,
        (∏ q : Fin n, Gate.hadamardMatrix (y q) (x q)) *
        (∏ q : Fin n, star (Gate.hadamardMatrix (z q) (x q))) =
      ∏ q : Fin n, ∑ b : Bool,
        Gate.hadamardMatrix (y q) b * star (Gate.hadamardMatrix (z q) b) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun q b ↦
      Gate.hadamardMatrix (y q) b * star (Gate.hadamardMatrix (z q) b)).symm
  rw [hfact]
  have h1 : ∀ q : Fin n,
      ∑ b : Bool, Gate.hadamardMatrix (y q) b * star (Gate.hadamardMatrix (z q) b) =
      if y q = z q then (1 : ℂ) else 0 := by
    intro q
    have hH := Gate.hadamardMatrix_mem_unitaryGroup
    rw [mem_unitaryGroup_iff] at hH
    have hq := congrFun (congrFun hH (y q)) (z q)
    simpa [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hq
  simp_rw [h1]
  by_cases hyz : y = z
  · subst hyz; simp
  · simp only [hyz, ite_false]
    have hex : ∃ q, y q ≠ z q := Function.ne_iff.mp hyz
    obtain ⟨q₀, hq₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])

/-- `cnotLayer n` is unitary. -/
theorem cnotLayer_mem_unitaryGroup (n : ℕ) :
    cnotLayer n ∈ unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ := by
  let σ : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) :=
    fun p ↦ (p.1, fun i ↦ xor (p.2 i) (p.1 i))
  have hσ_invol : Function.Involutive σ := by
    intro ⟨a, b⟩
    ext i
    · rfl
    · simp [σ]
  have hEntry : ∀ p q, cnotLayer n p q = if p = σ q then 1 else 0 := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩
    simp [cnotLayer, σ, Prod.ext_iff]
  rw [mem_unitaryGroup_iff]
  ext p r
  simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply, hEntry,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ p)]
  · rw [hσ_invol p]
    by_cases hpr : p = r
    · subst hpr; simp
    · simp [hpr, Ne.symm hpr]
  · intro q _ hqp
    have hne : p ≠ σ q := by
      intro h
      apply hqp
      rw [h, hσ_invol q]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ (σ p)) h

/-- `gateUME n` is unitary. -/
theorem gateUME_mem_unitaryGroup (n : ℕ) :
    gateUME n ∈ unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  mul_mem (cnotLayer_mem_unitaryGroup n)
    (kronecker_mem_unitaryGroup (hadamardLayer_mem_unitaryGroup n) (one_mem _))

/-- Fig. 3(a) identity: `U_ME (|0⟩^{⊗ n} ⊗ |0⟩^{⊗ n}) = maxEntangled (Fin n → Bool)`. -/
theorem gateUME_apply_zero (n : ℕ) :
    gateUME n *ᵥ
      (prodState (ket (fun _ : Fin n ↦ false)) (ket (fun _ : Fin n ↦ false))).ofLp =
    (maxEntangled (Fin n → Bool)).ofLp := by
  ext ⟨j, k⟩
  rw [gateUME, ← Matrix.mulVec_mulVec, kronecker_mulVec_prodState, one_mulVec]
  have hH0 : ∀ a : Fin n → Bool,
      (hadamardLayer n *ᵥ (ket (fun _ : Fin n ↦ false)).ofLp) a =
      (((Real.sqrt (Fintype.card (Fin n → Bool)))⁻¹ : ℝ) : ℂ) := by
    intro a
    simp only [hadamardLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, ket_apply]
    rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
    · simp only [ite_true, mul_one, Gate.hadamardMatrix, Bool.and_false, Bool.false_eq_true,
        ite_false, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsqrt_pow : ∀ m : ℕ, (Real.sqrt 2) ^ m = Real.sqrt ((2 : ℝ) ^ m) := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity)]
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        ← Complex.ofReal_pow, inv_pow, hsqrt_pow n]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum :
      (cnotLayer n *ᵥ
        fun p : (Fin n → Bool) × (Fin n → Bool) ↦
          (hadamardLayer n *ᵥ (ket (fun _ : Fin n ↦ false)).ofLp) p.1 *
            (ket (fun _ : Fin n ↦ false)).ofLp p.2) (j, k) =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        if (j = a ∧ k = fun i ↦ xor (b i) (a i)) ∧ b = (fun _ ↦ false) then
          (((Real.sqrt (Fintype.card (Fin n → Bool)))⁻¹ : ℝ) : ℂ) else 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hH0 a, ket_apply]
    simp only [cnotLayer, Matrix.of_apply]
    split_ifs <;> simp_all
  rw [hsum, maxEntangled_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ haj
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [Ne.symm haj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hjk, ite_false]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨⟨rfl, hk⟩, rfl⟩
    exfalso
    apply hjk
    ext i
    have hi := congrFun hk i
    simpa using hi.symm

/-! ### Finite-temperature PITE circuit `C_Gibbs`, reduced density matrix, and Eq. (8) -/

/-- Initial `(2n + 1)`-qubit state `maxEntangled ⊗ |0⟩_anc` on `ι × (ι × Bool)`. -/
def gibbsInitState (ι : Type*) [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℂ (ι × (ι × Bool)) :=
  WithLp.toLp 2 fun p ↦ (maxEntangled ι).ofLp (p.1, p.2.1) * (ket false).ofLp p.2.2

/-- Ancilla-`|0⟩` projector `P₀ = I_sys ⊗ |0⟩⟨0|` on `ι × Bool`. -/
def ancillaProjZero (ι : Type*) [DecidableEq ι] : Matrix (ι × Bool) (ι × Bool) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ projZero

section GibbsCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pre-measurement state `|Ψ⟩ = (I_env ⊗ C_PITE(Δτ = β/2)) (|Φ+⟩_env,sys ⊗ |0⟩_anc)`
(Section 2.3, Eq. (9), lines 916–949). -/
def gibbsPreMeasureState (H : Matrix ι ι ℂ) (m₀ β : ℝ) :
    EuclideanSpace ℂ (ι × (ι × Bool)) :=
  WithLp.toLp 2
    (((1 : Matrix ι ι ℂ) ⊗ₖ exactPiteCircuitSigned H m₀ (β / 2)) *ᵥ (gibbsInitState ι).ofLp)

/-- Reduced `(n + 1)`-qubit density operator `ρ = Tr_env |Ψ⟩⟨Ψ|` (Section 2.3, lines 956–986). -/
def gibbsReducedDensity (H : Matrix ι ι ℂ) (m₀ β : ℝ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  partialTraceLeft (pureState (gibbsPreMeasureState H m₀ β))

/-- Entry formula for `|Ψ⟩` before ancilla measurement (lines 930–948):
`⟨j, k, 0 | Ψ⟩ = (1 / √|ι|) M_{k, j}` and `⟨j, k, 1 | Ψ⟩ = (1 / √|ι|) (√(1 - M²))_{k, j}`
where `M = iteOp H m₀ (β / 2)`. -/
theorem gibbsPreMeasureState_apply {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ β : ℝ)
    (hspec : ∀ μ ∈ spectrum ℝ (iteOp H m₀ (β / 2)), 0 ≤ μ ∧ μ ≤ 1)
    (j k : ι) (b : Bool) :
    (gibbsPreMeasureState H m₀ β).ofLp (j, (k, b)) =
      (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
        (if b then (CFC.sqrt (1 - (iteOp H m₀ (β / 2)) ^ 2) : Matrix ι ι ℂ) k j
         else iteOp H m₀ (β / 2) k j) := by
  set U := exactPiteCircuitSigned H m₀ (β / 2)
  have hinit : ∀ a c d, (gibbsInitState ι).ofLp (a, (c, d)) =
      (if a = c then (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0) * (ket false).ofLp d := by
    intro a c d
    simp [gibbsInitState, maxEntangled_apply]
  have hlhs :
      (gibbsPreMeasureState H m₀ β).ofLp (j, (k, b)) =
      (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
        (U *ᵥ (prodState (ket j) (ket false)).ofLp) (k, b) := by
    change (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ (gibbsInitState ι).ofLp) (j, (k, b)) = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hkr : ∀ a c d,
        ((1 : Matrix ι ι ℂ) ⊗ₖ U) (j, (k, b)) (a, (c, d)) * (gibbsInitState ι).ofLp (a, (c, d)) =
        (if j = a then (1 : ℂ) else 0) * U (k, b) (c, d) *
          ((if a = c then (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0) *
            (ket false).ofLp d) := by
      intro a c d
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply, hinit a c d]
    simp_rw [hkr]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, one_mul, prodState_apply, ket_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hjc : j = c
      · subst hjc; simp [mul_comm]
      · simp [hjc, Ne.symm hjc]
    · intro a _ haj
      simp [Ne.symm haj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hlhs, exactPiteCircuitSigned_apply hH m₀ (β / 2) hspec (ket j)]
  have hmv : ∀ (A : Matrix ι ι ℂ), (A *ᵥ (ket j).ofLp) k = A k j := by
    intro A
    simp only [Matrix.mulVec, dotProduct, ket_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj; simp [hxj]
    · intro h; exact absurd (Finset.mem_univ j) h
  cases b
  · simp [PiLp.add_apply, prodState_apply, ket_apply, hmv]
  · simp [PiLp.add_apply, prodState_apply, ket_apply, hmv]

/-- **Reduced density matrix formula** (Section 2.3, lines 956–987):
Tracing out the environment register yields
`ρ = (1 / |ι|) (M² ⊗ |0⟩⟨0| + M √(1 - M²) ⊗ |0⟩⟨1| + √(1 - M²) M ⊗ |1⟩⟨0| + (1 - M²) ⊗ |1⟩⟨1|)`
where `M = iteOp H m₀ (β / 2)`. -/
theorem gibbsReducedDensity_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ β : ℝ)
    (hspec : ∀ μ ∈ spectrum ℝ (iteOp H m₀ (β / 2)), 0 ≤ μ ∧ μ ≤ 1) :
    let M := iteOp H m₀ (β / 2)
    let S : Matrix ι ι ℂ := CFC.sqrt (1 - M ^ 2)
    gibbsReducedDensity H m₀ β =
      ((Fintype.card ι : ℂ)⁻¹) •
        ((M ^ 2) ⊗ₖ projZero + (M * S) ⊗ₖ Matrix.single false true 1 +
         (S * M) ⊗ₖ Matrix.single true false 1 + (1 - M ^ 2) ⊗ₖ projOne) := by
  intro M S
  have hM : M.IsHermitian := isHermitian_iteOp hH m₀ (β / 2)
  have hS : S.IsHermitian := by
    have h1 : S = cfc (fun μ : ℝ ↦ Real.sqrt (1 - μ ^ 2)) M := cfc_sqrt_one_sub_sq hM hspec
    rw [h1]
    exact cfc_predicate (R := ℝ) (fun μ : ℝ ↦ Real.sqrt (1 - μ ^ 2)) M
  have hSsq : S * S = 1 - M ^ 2 := by
    have hMsa : IsSelfAdjoint M := hM
    have h1M : 1 - M ^ 2 = cfc (fun μ : ℝ ↦ 1 - μ ^ 2) M := by
      rw [cfc_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun μ : ℝ ↦ μ ^ 2)
        (hf := continuousOn_const) (hg := (continuous_pow 2).continuousOn),
        cfc_const (1 : ℝ) M, cfc_pow_id (R := ℝ) M 2]
      simp
    have hnonneg : 0 ≤ 1 - M ^ 2 := by
      rw [h1M]
      exact cfc_nonneg fun μ hμ ↦ by
        have ⟨h0, h1⟩ := hspec μ hμ
        nlinarith
    exact CFC.sqrt_mul_sqrt_self (1 - M ^ 2) hnonneg
  have hcard :
      (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
        star (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) =
      (Fintype.card ι : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
  ext ⟨k, b⟩ ⟨k', b'⟩
  rw [gibbsReducedDensity, partialTraceLeft_apply]
  simp_rw [pureState_apply, gibbsPreMeasureState_apply hH m₀ β hspec]
  have hmul_sum :
      ∑ j : ι,
        ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
          if b then S k j else M k j) *
        star ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
          if b' then S k' j else M k' j) =
      (Fintype.card ι : ℂ)⁻¹ *
        ∑ j : ι, (if b then S k j else M k j) * star (if b' then S k' j else M k' j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul', ← hcard]
    ring
  rw [hmul_sum]
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1
  have hmat : ∀ (A B : Matrix ι ι ℂ), B.IsHermitian →
      ∑ j : ι, A k j * star (B k' j) = (A * B) k k' := by
    intro A B hB
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hBj : star (B k' j) = B j k' := by
      have h := congrFun (congrFun hB.eq j) k'
      simpa [Matrix.conjTranspose_apply] using h
    rw [hBj]
  cases b <;> cases b'
  · simp only [Bool.false_eq_true, ite_false]
    rw [hmat M M hM]
    simp [projZero_apply, projOne_apply, Matrix.single, sq]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [hmat M S hS]
    simp [projZero_apply, projOne_apply, Matrix.single]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [hmat S M hM]
    simp [projZero_apply, projOne_apply, Matrix.single]
  · simp only [ite_true]
    rw [hmat S S hS, hSsq]
    simp [projZero_apply, projOne_apply, Matrix.single]

/-- **Eq. (8) (`PITE_at_finite_temperatures:prob_0`, lines 989–999)**:
The probability of obtaining `|0⟩` upon measuring the ancilla in `C_Gibbs` is
`P₀ = Tr(P₀ ρ) = m₀² * Z(β) / |ι|` (where `|ι| = 2^n` for an `n`-qubit system). -/
theorem gibbs_successProb_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ β : ℝ)
    (hspec : ∀ μ ∈ spectrum ℝ (iteOp H m₀ (β / 2)), 0 ≤ μ ∧ μ ≤ 1) :
    (ancillaProjZero ι * gibbsReducedDensity H m₀ β).trace =
      ((m₀ ^ 2 : ℝ) : ℂ) * (partitionFunction H β / (Fintype.card ι : ℂ)) := by
  rw [gibbsReducedDensity_eq hH m₀ β hspec, ancillaProjZero, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  set M := iteOp H m₀ (β / 2)
  set S : Matrix ι ι ℂ := CFC.sqrt (1 - M ^ 2)
  have hP0_10 : projZero * Matrix.single true false (1 : ℂ) = 0 := by
    ext b c; cases b <;> cases c <;> simp [projZero_apply, Matrix.mul_apply, Matrix.single]
  have hP0_01 : projZero * Matrix.single false true (1 : ℂ) = Matrix.single false true 1 := by
    ext b c; cases b <;> cases c <;> simp [projZero_apply, Matrix.mul_apply, Matrix.single]
  have hmul :
      ((1 : Matrix ι ι ℂ) ⊗ₖ projZero) *
        ((M ^ 2) ⊗ₖ projZero + (M * S) ⊗ₖ Matrix.single false true 1 +
         (S * M) ⊗ₖ Matrix.single true false 1 + (1 - M ^ 2) ⊗ₖ projOne) =
      (M ^ 2) ⊗ₖ projZero + (M * S) ⊗ₖ Matrix.single false true 1 := by
    simp only [mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      projZero_mul_projZero, projZero_mul_projOne, hP0_10, hP0_01, kronecker_zero, add_zero]
  rw [hmul, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker]
  have htr0 : projZero.trace = 1 := by simp [Matrix.trace, projZero_apply]
  have htr01 : (Matrix.single false true (1 : ℂ)).trace = 0 := by
    simp [Matrix.trace, Matrix.single]
  rw [htr0, htr01, mul_one, mul_zero, add_zero, iteOp_half_sq H m₀ β, Matrix.trace_smul,
    smul_eq_mul, partitionFunction]
  ring

/-- **Post-measurement Gibbs state theorem** (Section 2.3, lines 1002–1011):
Conditioned on measuring ancilla `|0⟩`, the `(n + 1)`-qubit post-measurement state is the exact
product of the normalized Gibbs state and `|0⟩⟨0|`:
`P₀ ρ P₀ / P₀ = gibbsDensity H β ⊗ |0⟩⟨0|`. -/
theorem gibbs_postMeasure_eq [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (β : ℝ)
    (hspec : ∀ μ ∈ spectrum ℝ (iteOp H m₀ (β / 2)), 0 ≤ μ ∧ μ ≤ 1) :
    ((ancillaProjZero ι * gibbsReducedDensity H m₀ β).trace)⁻¹ •
      (ancillaProjZero ι * gibbsReducedDensity H m₀ β * ancillaProjZero ι) =
    gibbsDensity H β ⊗ₖ projZero := by
  rw [gibbs_successProb_eq hH m₀ β hspec, gibbsReducedDensity_eq hH m₀ β hspec, ancillaProjZero]
  set M := iteOp H m₀ (β / 2)
  set S : Matrix ι ι ℂ := CFC.sqrt (1 - M ^ 2)
  have h01_0 : Matrix.single false true (1 : ℂ) * projZero = 0 := by
    ext b c; cases b <;> cases c <;> simp [projZero_apply, Matrix.mul_apply, Matrix.single]
  have hP0_10 : projZero * Matrix.single true false (1 : ℂ) = 0 := by
    ext b c; cases b <;> cases c <;> simp [projZero_apply, Matrix.mul_apply, Matrix.single]
  have hP0_01 : projZero * Matrix.single false true (1 : ℂ) = Matrix.single false true 1 := by
    ext b c; cases b <;> cases c <;> simp [projZero_apply, Matrix.mul_apply, Matrix.single]
  have hconj :
      ((1 : Matrix ι ι ℂ) ⊗ₖ projZero) *
        ((M ^ 2) ⊗ₖ projZero + (M * S) ⊗ₖ Matrix.single false true 1 +
         (S * M) ⊗ₖ Matrix.single true false 1 + (1 - M ^ 2) ⊗ₖ projOne) *
        ((1 : Matrix ι ι ℂ) ⊗ₖ projZero) =
      (M ^ 2) ⊗ₖ projZero := by
    simp only [mul_add, add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      projZero_mul_projZero, projZero_mul_projOne, hP0_10, hP0_01, h01_0, kronecker_zero, add_zero]
  rw [Matrix.mul_smul, Matrix.smul_mul, hconj, smul_smul, iteOp_half_sq H m₀ β,
    smul_kronecker, smul_smul, gibbsDensity, smul_kronecker]
  congr 1
  have hm0_sq : ((m₀ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hm₀)
  have hZne : partitionFunction H β ≠ 0 := partitionFunction_ne_zero hH β
  have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hm0_sq, hZne, hcard_ne]

/-- Scaling bounds on the partition function and success probability (Section 2.3, lines 1012–1018):
if all eigenvalues of `H` lie in `[Emin, Emax]` and `β ≥ 0`, then
`|ι| e^{-β Emax} ≤ Z(β) ≤ |ι| e^{-β Emin}` and
`m₀² e^{-β Emax} ≤ m₀² Z(β) / |ι| ≤ m₀² e^{-β Emin}`. -/
theorem gibbs_partitionFunction_and_prob_bounds [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {β Emin Emax : ℝ} (hβ : 0 ≤ β) (hE : ∀ j : ι, Emin ≤ hH.eigenvalues j ∧ hH.eigenvalues j ≤ Emax)
    (m₀ : ℝ) :
    (Fintype.card ι : ℝ) * Real.exp (-(β * Emax)) ≤ partitionFunctionReal H β ∧
    partitionFunctionReal H β ≤ (Fintype.card ι : ℝ) * Real.exp (-(β * Emin)) ∧
    m₀ ^ 2 * Real.exp (-(β * Emax)) ≤
      m₀ ^ 2 * (partitionFunctionReal H β / (Fintype.card ι : ℝ)) ∧
    m₀ ^ 2 * (partitionFunctionReal H β / (Fintype.card ι : ℝ)) ≤
      m₀ ^ 2 * Real.exp (-(β * Emin)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlo : (Fintype.card ι : ℝ) * Real.exp (-(β * Emax)) ≤ partitionFunctionReal H β := by
    rw [partitionFunctionReal_eq_sum_exp hH β]
    calc (Fintype.card ι : ℝ) * Real.exp (-(β * Emax))
        = ∑ _j : ι, Real.exp (-(β * Emax)) := by simp
      _ ≤ ∑ j : ι, Real.exp (-(β * hH.eigenvalues j)) := by
          refine Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr ?_
          nlinarith [(hE j).2]
  have hhi : partitionFunctionReal H β ≤ (Fintype.card ι : ℝ) * Real.exp (-(β * Emin)) := by
    rw [partitionFunctionReal_eq_sum_exp hH β]
    calc ∑ j : ι, Real.exp (-(β * hH.eigenvalues j))
        ≤ ∑ _j : ι, Real.exp (-(β * Emin)) := by
          refine Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr ?_
          nlinarith [(hE j).1]
      _ = (Fintype.card ι : ℝ) * Real.exp (-(β * Emin)) := by simp
  refine ⟨hlo, hhi, ?_, ?_⟩
  · have hdiv : Real.exp (-(β * Emax)) ≤ partitionFunctionReal H β / Fintype.card ι :=
      (le_div_iff₀ hcard_pos).mpr (by linarith)
    exact mul_le_mul_of_nonneg_left hdiv (sq_nonneg m₀)
  · have hdiv : partitionFunctionReal H β / Fintype.card ι ≤ Real.exp (-(β * Emin)) :=
      (div_le_iff₀ hcard_pos).mpr (by linarith)
    exact mul_le_mul_of_nonneg_left hdiv (sq_nonneg m₀)

end GibbsCircuit

end Papers.arxiv_2111_12471

end
