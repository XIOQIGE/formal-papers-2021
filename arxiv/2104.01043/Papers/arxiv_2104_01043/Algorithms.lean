module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Yohann D'Anello, Simon
   Perdrix, "Quantum Algorithms and Oracles with the Scalable ZX-calculus", arXiv:2104.01043,
   https://arxiv.org/abs/2104.01043, DOI: https://doi.org/10.4204/EPTCS.343.10. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa
public import Papers.arxiv_2104_01043.Oracles
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalable ZX Verification of Quantum Algorithms (§3.1–§3.3)

This module formalizes Sections 3.1–3.3 of T. Carette, Y. D'Anello, and S. Perdrix, *Quantum
Algorithms and Oracles with the Scalable ZX-calculus* (`arXiv:2104.01043`,
`main.tex` lines 482–580):

- §3.1 **Bernstein–Vazirani** (`main.tex:482–507`): diagrammatic reduction using phase kickback,
  the red-matrix Hadamard rule (`ihad`), and `fapply`, together with a bridge to
  `Cslib.Quantum.regProb_run_bernsteinVazirani`.
- §3.2 **Multi-bit Deutsch–Jozsa** (`main.tex:508–548`): exact amplitude formula for arbitrary
  `f : BitString n → BitString m` (`m ≥ 1`), showing probability `0` on balanced functions via
  Lemma 4 (`isBalancedFn_iff_zState`) and `1` on constant functions, plus a `m = 1` bridge to
  `Cslib.Quantum.regProb_run_bernsteinVazirani_zero_of_{const,isBalanced}`.
- §3.3 **Simon's algorithm** (`main.tex:549–580`): explicit symmetric `𝔽₂`-matrix `h` with
  `ker h = {0, s}` and `im h = s^⊥` for every `s ≠ 0` (together with a counterexample witness
  showing no idempotent projector exists when `s · s = 0`, `main.tex:572`), bijection factorization
  `f = g ∘ linFun h`, and the exact `CPM₂` output density matrix `2^{-(n-1)} ∑_{y ∈ s^⊥} |y⟩⟨y|`.

Section 3.4 (Grover's algorithm and Lemma 5) is formalized in `Papers.arxiv_2104_01043.Grover`.

## Main definitions

- `Papers.arxiv_2104_01043.ketBasisPow`, `ketZeroPow`, `ketPlusPow`
- `Papers.arxiv_2104_01043.bvRowMatrix`, `djAmp`, `IsStrictlyPeriodic`
- `Papers.arxiv_2104_01043.simonSymmMatrix`, `simonCircuitCPM`, `simonUniformPerp`

## Main results

- `Papers.arxiv_2104_01043.bernsteinVazirani_diagram_fhilb`,
  `Papers.arxiv_2104_01043.bernsteinVazirani_cpm`,
  `Papers.arxiv_2104_01043.bernsteinVazirani_eq_cslib_prob`
- `Papers.arxiv_2104_01043.djAmp_eq_diagram`,
  `Papers.arxiv_2104_01043.deutschJozsa_prob_zero_of_balanced`,
  `Papers.arxiv_2104_01043.deutschJozsa_prob_zero_of_const`,
  `Papers.arxiv_2104_01043.deutschJozsa_eq_cslib_prob`
- `Papers.arxiv_2104_01043.no_idempotent_projector_of_self_perp`,
  `Papers.arxiv_2104_01043.no_idempotent_symm_projector_even_weight`,
  `Papers.arxiv_2104_01043.exists_symm_ker_span_of_ne_zero`,
  `Papers.arxiv_2104_01043.exists_bijective_comp_of_strictly_periodic`,
  `Papers.arxiv_2104_01043.simon_output_eq_uniform_perp`
-/

public section

namespace Papers.arxiv_2104_01043

open Matrix Finset Cslib Cslib.Quantum Cslib.QueryComplexity Cslib.BitString

/-! ### Multi-qubit computational basis and uniform superposition states -/

/-- `n`-qubit computational basis state `|s⟩ = 2^{-n/4} X_{0→1}(π·s) : 0 → n`. -/
noncomputable def ketBasisPow {n : ℕ} (s : BitString n) : Matrix (BitString n) (BitString 0) ℂ :=
  twoRpow (-(n : ℝ) / 4) • xBasisState n s

/-- `n`-qubit zero state `|0^n⟩ = ketBasisPow (fun _ ↦ false)`. -/
noncomputable def ketZeroPow (n : ℕ) : Matrix (BitString n) (BitString 0) ℂ :=
  ketBasisPow (fun _ : Fin n ↦ false)

/-- `n`-qubit uniform superposition `|+^n⟩ = 2^{-n/4} Z_{0→1}(0) : 0 → n`. -/
noncomputable def ketPlusPow (n : ℕ) : Matrix (BitString n) (BitString 0) ℂ :=
  twoRpow (-(n : ℝ) / 4) • zState n 0

/-- Entry formula for `ketBasisPow`. -/
theorem ketBasisPow_apply {n : ℕ} (s y : BitString n) (u : BitString 0) :
    ketBasisPow s y u = if y = s then 1 else 0 := by
  simp only [ketBasisPow, Matrix.smul_apply, smul_eq_mul, xBasisState_apply]
  split_ifs
  · rw [twoRpow_add, show -(n : ℝ) / 4 + (n : ℝ) / 4 = 0 by ring, twoRpow_zero]
  · simp

/-- Entry formula for `ketZeroPow`. -/
theorem ketZeroPow_apply (n : ℕ) (y : BitString n) (u : BitString 0) :
    ketZeroPow n y u = if y = (fun _ ↦ false) then 1 else 0 :=
  ketBasisPow_apply (fun _ ↦ false) y u

/-- Entry formula for `ketPlusPow`. -/
theorem ketPlusPow_apply (n : ℕ) (y : BitString n) (u : BitString 0) :
    ketPlusPow n y u = twoRpow (-(n : ℝ) / 2) := by
  simp only [ketPlusPow, Matrix.smul_apply, smul_eq_mul, zState_apply, Pi.zero_apply, ite_self,
    Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, twoRpow_add]
  congr 1; ring

theorem ketBasisPow_isometry {n : ℕ} (s : BitString n) :
    (ketBasisPow s)ᴴ * ketBasisPow s = 1 := by
  ext u v
  simp only [Matrix.mul_apply, conjTranspose_apply, ketBasisPow_apply, Matrix.one_apply,
    eq_bitString_zero u v, ↓reduceIte]
  rw [Finset.sum_eq_single s]
  · simp
  · intro w _ hw; simp [hw]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hadamardPow_mul_ketZeroPow (n : ℕ) :
    hadamardPow n * ketZeroPow n = ketPlusPow n := by
  ext y u
  simp only [Matrix.mul_apply, hadamardPow_apply, ketZeroPow_apply, ketPlusPow_apply]
  rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
  · simp [bitInnerSign_apply]
  · intro w _ hw; simp [hw]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ketZeroPow_conjTranspose_mul_hadamardPow (n : ℕ) :
    (ketZeroPow n)ᴴ * hadamardPow n = (ketPlusPow n)ᴴ := by
  rw [← hadamardPow_conjTranspose, ← Matrix.conjTranspose_mul, hadamardPow_mul_ketZeroPow]

private theorem discard_zero_eq_id :
    CPMMap.discard 0 = CPMMap.ofMatrix (1 : Matrix (BitString 0) (BitString 0) ℂ) := by
  apply CPMMap.ext_apply
  intro ρ; ext u v
  rw [CPMMap.discard_apply, CPMMap.ofMatrix_apply, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.trace, Finset.sum_eq_single u]
  · simp [eq_bitString_zero u v]
  · intro w _ hw; exact absurd (eq_bitString_zero w u) hw
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem cpm_comp_assoc {a b c d : ℕ} (Φ : CPMMap a b) (Ψ : CPMMap b c) (Θ : CPMMap c d) :
    (Φ.comp Ψ).comp Θ = Φ.comp (Ψ.comp Θ) :=
  cpmProp.comp_assoc Φ Ψ Θ

/-! ### §3.1 Bernstein–Vazirani algorithm (`main.tex:482–507`) -/

/-- Row matrix `sᵀ ∈ M_{1×n}(𝔽₂)` encoding the linear promise `f(x) = sᵀ · x`
(`main.tex:490, 500`). -/
def bvRowMatrix {n : ℕ} (s : BitString n) : Matrix (Fin 1) (Fin n) (ZMod 2) :=
  Matrix.of fun _ j ↦ boolEquivZMod2 (s j)

theorem linFun_bvRowMatrix_apply {n : ℕ} (s x : BitString n) :
    linFun (bvRowMatrix s) x 0 = decide ((toZMod2 n s ⬝ᵥ toZMod2 n x : ZMod 2) = 1) := by
  have h := congrFun (toZMod2_linFun (bvRowMatrix s) x) 0
  have hdot : (bvRowMatrix s *ᵥ toZMod2 n x) 0 = toZMod2 n s ⬝ᵥ toZMod2 n x := rfl
  rw [hdot] at h
  have h1 : boolEquivZMod2 (linFun (bvRowMatrix s) x 0) = toZMod2 n s ⬝ᵥ toZMod2 n x := h
  have h2 := congrArg boolEquivZMod2.symm h1
  simpa [boolEquivZMod2_symm_apply] using h2

theorem linFun_bvRowMatrix_eq_cslib_dotProduct {n : ℕ} (s x : BitString n) :
    linFun (bvRowMatrix s) x 0 = s ⬝ᵥ x := by
  rw [linFun_bvRowMatrix_apply]
  have haux : ∀ (t : Finset (Fin n)),
      decide ((∑ j ∈ t, boolEquivZMod2 (s j) * boolEquivZMod2 (x j) : ZMod 2) = 1) =
        ∑ j ∈ t, (s j && x j) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp; rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      set r : ZMod 2 := ∑ j ∈ t, boolEquivZMod2 (s j) * boolEquivZMod2 (x j)
      have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz r with hr | hr
      · rw [hr]; cases s a <;> cases x a <;> decide
      · rw [hr]; cases s a <;> cases x a <;> decide
  exact haux Finset.univ

theorem hadamardPow_one_mul_zState_pi :
    hadamardPow 1 * zState 1 (fun _ ↦ Real.pi) = xBasisState 1 (fun _ ↦ true) := by
  ext y u
  simp only [Matrix.mul_apply, hadamardPow_apply, zState_apply, xBasisState_apply,
    bitInnerSign_apply, Fin.prod_univ_one, Fin.sum_univ_one, Nat.cast_one]
  let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← e1.symm.sum_comp, Fintype.sum_bool]
  have he0 : e1.symm false 0 = false := rfl
  have he1 : e1.symm true 0 = true := rfl
  have hiff : y = (fun _ ↦ true) ↔ y 0 = true :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩
  have hsc : twoRpow (-1 / 2 : ℝ) * twoRpow (-1 / 4 : ℝ) * 2 = twoRpow (1 / 4 : ℝ) := by
    rw [twoRpow_add, twoRpow_mul_two]; congr 1; ring
  simp only [he0, he1, hiff]
  cases hy : y 0 <;>
    simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.exp_pi_mul_I, mul_one, mul_neg]
  · ring
  · rw [← hsc]; ring

/-- **Bernstein–Vazirani diagrammatic core (`main.tex:503`, `BV5 = ... = BV10`)**:
applying `H^{⊗n} · D_f · H^{⊗n}` to `|0^n⟩` for `f(x) = sᵀ · x` yields `|s⟩`, proven directly via
the red-matrix Hadamard rule (`ihad`) and `fapply`. -/
theorem bernsteinVazirani_diag_fhilb {n : ℕ} (s : BitString n) :
    hadamardPow n * diagOracle (linFun (bvRowMatrix s)) * hadamardPow n * ketZeroPow n =
      ketBasisPow s := by
  rw [Matrix.mul_assoc (hadamardPow n * diagOracle _), hadamardPow_mul_ketZeroPow]
  -- Step 1 (`BV6 → BV7`): rewrite `D_f * |+^n⟩` in terms of `(redArrow (bvRowMatrix s))ᴴ * Z_1(π)`.
  have hstep1 : diagOracle (linFun (bvRowMatrix s)) * ketPlusPow n =
      twoRpow (-(n : ℝ) / 4) • ((redArrow (bvRowMatrix s))ᴴ * zState 1 (fun _ ↦ Real.pi)) := by
    ext x u
    simp only [Matrix.mul_apply, diagOracle_apply, ketPlusPow_apply, Matrix.smul_apply,
      smul_eq_mul, conjTranspose_apply, redArrow_eq, funcArrow_apply, zState_apply,
      Fin.sum_univ_one, Nat.cast_one]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single (linFun (bvRowMatrix s) x)]
    · simp only [↓reduceIte, twoRpow_star]
      have hsc : twoRpow (-(n : ℝ) / 4) *
          (twoRpow ((1 - (n : ℝ)) / 4) * twoRpow (-(1 : ℝ) / 4)) = twoRpow (-(n : ℝ) / 2) := by
        rw [twoRpow_add, twoRpow_add]; congr 1; ring
      cases linFun (bvRowMatrix s) x 0 <;>
        simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          Complex.exp_pi_mul_I, mul_one] <;>
        · rw [← hsc]; ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hw; simp [Ne.symm hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 2 (`BV7 → BV9`, using `ihad`!): `H^{⊗n} * V_{sᵀ}ᴴ = V_s * H_1`.
  have hihad : hadamardPow n * (redArrow (bvRowMatrix s))ᴴ =
      redArrow (bvRowMatrix s)ᵀ * hadamardPow 1 := by
    have h := congrArg Matrix.conjTranspose
      (hadamardPow_mul_redArrow_mul_hadamardPow (bvRowMatrix s))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hadamardPow_conjTranspose,
      hadamardPow_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
    have h1 := congrArg (· * hadamardPow 1) h
    rw [Matrix.mul_assoc (hadamardPow n), Matrix.mul_assoc ((redArrow (bvRowMatrix s))ᴴ),
      hadamardPow_mul_self, Matrix.mul_one] at h1
    exact h1
  -- Step 3 (`BV9 → BV10`, using `fapply`!): `V_s * X_1(π) = X_n(π·s)`.
  have hlin : linFun (bvRowMatrix s)ᵀ (fun _ ↦ true) = s := by
    apply (toZMod2 n).injective
    funext i
    rw [toZMod2_linFun]
    simp [bvRowMatrix, mulVec, dotProduct, toZMod2_apply, boolEquivZMod2_apply]
  rw [Matrix.mul_assoc (hadamardPow n), hstep1, Matrix.mul_smul, ← Matrix.mul_assoc, hihad,
    Matrix.mul_assoc, hadamardPow_one_mul_zState_pi, redArrow_eq, funcArrow_apply_xBasisState, hlin,
    ketBasisPow]

/-- **Bernstein–Vazirani full circuit in `FHilb₂`** (`main.tex:494, 503`):
with ancilla `|-⟩`, the circuit `(H^{⊗n} ⊗ I_1) · U_f · (H^{⊗n} ⊗ I_1)` maps `|0^n⟩ ⊗ |-⟩` to
`|s⟩ ⊗ |-⟩`. -/
theorem bernsteinVazirani_diagram_fhilb {n : ℕ} (s : BitString n) :
    let f := linFun (bvRowMatrix s)
    fhilbTensor (hadamardPow n) (1 : Matrix (BitString 1) (BitString 1) ℂ) *
      quantumOracle f *
      fhilbTensor (hadamardPow n) (1 : Matrix (BitString 1) (BitString 1) ℂ) *
      fhilbTensor (ketZeroPow n) (ketMinusPow 1) =
    fhilbTensor (ketBasisPow s) (ketMinusPow 1) := by
  intro f
  have h1 : fhilbTensor (hadamardPow n) (1 : Matrix (BitString 1) (BitString 1) ℂ) *
      fhilbTensor (ketZeroPow n) (ketMinusPow 1) =
      fhilbTensor (hadamardPow n * ketZeroPow n) (ketMinusPow 1) := by
    rw [fhilbTensor_mul, Matrix.one_mul]
  have h2 : quantumOracle f * fhilbTensor (hadamardPow n * ketZeroPow n) (ketMinusPow 1) =
      fhilbTensor (diagOracle f * (hadamardPow n * ketZeroPow n)) (ketMinusPow 1) := by
    have hsplit : fhilbTensor (hadamardPow n * ketZeroPow n) (ketMinusPow 1) =
        fhilbTensor (1 : Matrix (BitString n) (BitString n) ℂ) (ketMinusPow 1) *
        fhilbTensor (hadamardPow n * ketZeroPow n) (1 : Matrix (BitString 0) (BitString 0) ℂ) := by
      rw [fhilbTensor_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hsplit, ← Matrix.mul_assoc, diagOracleMulti_from_quantumOracle, diagOracleMulti_one,
      fhilbTensor_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc _ _ (fhilbTensor (ketZeroPow n) (ketMinusPow 1)), h1,
    Matrix.mul_assoc (fhilbTensor (hadamardPow n) _), h2, fhilbTensor_mul, Matrix.one_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, bernsteinVazirani_diag_fhilb s]

/-- **Bernstein–Vazirani full circuit in `CPM₂`** (`main.tex:494, 506`):
discarding the ancilla after running the circuit produces the exact pure state `|s⟩⟨s|`. -/
theorem bernsteinVazirani_cpm {n : ℕ} (s : BitString n) :
    let f := linFun (bvRowMatrix s)
    let prep := (CPMMap.ofMatrix (ketZeroPow n)).tensor (CPMMap.ofMatrix (ketMinusPow 1))
    let hLayer := (CPMMap.ofMatrix (hadamardPow n)).tensor (CPMMap.id 1)
    let disc := (CPMMap.id n).tensor (CPMMap.discard 1)
    prep.comp (hLayer.comp ((quantumOracleCPM f).comp (hLayer.comp disc))) =
      (CPMMap.ofMatrix (ketBasisPow s)).tensor (CPMMap.id 0) := by
  intro f prep hLayer disc
  dsimp only [prep, hLayer, disc]
  rw [quantumOracleCPM_eq, CPMMap.id_eq_ofMatrix, CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_tensor,
    ← cpm_comp_assoc, CPMMap.ofMatrix_comp,
    ← cpm_comp_assoc, CPMMap.ofMatrix_comp,
    ← cpm_comp_assoc, CPMMap.ofMatrix_comp]
  have hmul : fhilbTensor (hadamardPow n) (1 : Matrix (BitString 1) (BitString 1) ℂ) *
      (quantumOracle f *
        (fhilbTensor (hadamardPow n) (1 : Matrix (BitString 1) (BitString 1) ℂ) *
          fhilbTensor (ketZeroPow n) (ketMinusPow 1))) =
      fhilbTensor (ketBasisPow s) (ketMinusPow 1) := by
    simpa [Matrix.mul_assoc] using bernsteinVazirani_diagram_fhilb s
  rw [hmul, ← CPMMap.ofMatrix_tensor]
  have htensor :
      ((CPMMap.ofMatrix (ketBasisPow s)).tensor (CPMMap.ofMatrix (ketMinusPow 1))).comp
        ((CPMMap.id n).tensor (CPMMap.discard 1)) =
      ((CPMMap.ofMatrix (ketBasisPow s)).comp (CPMMap.id n)).tensor
        ((CPMMap.ofMatrix (ketMinusPow 1)).comp (CPMMap.discard 1)) :=
    cpmProp.tensor_comp _ _ _ _
  rw [htensor, CPMMap.id_eq_ofMatrix, CPMMap.ofMatrix_comp, Matrix.one_mul,
    CPMMap.ofMatrix_comp_discard_of_isometry (ketMinusPow_isometry 1), discard_zero_eq_id]
  rfl

/-- Bridge between the scalable ZX Bernstein–Vazirani verification and
`Cslib.Quantum.regProb_run_bernsteinVazirani`: both give exact probability `1` for measuring `s`. -/
theorem bernsteinVazirani_eq_cslib_prob {n N : ℕ} (e : Fin N ≃ BitString n) (s : BitString n) :
    ‖((ketBasisPow s)ᴴ *
        (hadamardPow n * diagOracle (linFun (bvRowMatrix s)) *
          hadamardPow n * ketZeroPow n)) Fin.elim0 Fin.elim0‖ ^ 2 =
      regProb (run (bernsteinVazirani e) (bernsteinVaziraniInit e) (linearTable e s) 1)
        (e.symm s) := by
  rw [bernsteinVazirani_diag_fhilb, ketBasisPow_isometry, Matrix.one_apply_eq, norm_one, one_pow,
    regProb_run_bernsteinVazirani]

/-! ### §3.2 Multi-bit Deutsch–Jozsa algorithm (`main.tex:508–548`) -/

/-- Outcome `|0^n⟩` amplitude of the multi-bit Deutsch–Jozsa circuit for
`f : BitString n → BitString m` (`main.tex:528–532`). -/
noncomputable def djAmp {n m : ℕ} (f : BitString n → BitString m) : ℂ :=
  ((ketZeroPow n)ᴴ *
    (hadamardPow n * diagOracleMulti f * hadamardPow n * ketZeroPow n)) Fin.elim0 Fin.elim0

/-- **Diagrammatic reduction `DJ00 = DJ1 = DJ2 = DJ3` (`main.tex:531`)**:
the `|0^n⟩` amplitude equals `2^{-n/2} · (Z_{1→0}(π)_{[m]} · V_f · Z_{0→1}(0)_{[n]})`. -/
theorem djAmp_eq_diagram {n m : ℕ} (f : BitString n → BitString m) :
    djAmp f =
      twoRpow (-(n : ℝ) / 2) *
        (zEffect m (fun _ ↦ Real.pi) * (funcArrow f * zState n 0)) Fin.elim0 Fin.elim0 := by
  have hL : djAmp f =
      twoRpow (-(n : ℝ)) * ∑ x : BitString n, ∏ j : Fin m, if f x j then (-1 : ℂ) else 1 := by
    rw [djAmp, Matrix.mul_assoc (hadamardPow n * diagOracleMulti f), hadamardPow_mul_ketZeroPow,
      ← Matrix.mul_assoc (ketZeroPow n)ᴴ, ← Matrix.mul_assoc (ketZeroPow n)ᴴ,
      ketZeroPow_conjTranspose_mul_hadamardPow]
    simp only [Matrix.mul_apply, conjTranspose_apply, ketPlusPow_apply, diagOracleMulti_apply,
      twoRpow_star]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      have hsc : twoRpow (-(n : ℝ) / 2) * twoRpow (-(n : ℝ) / 2) = twoRpow (-(n : ℝ)) := by
        rw [twoRpow_add]; congr 1; ring
      rw [← hsc]; ring
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (zEffect m (fun _ ↦ Real.pi) * (funcArrow f * zState n 0)) Fin.elim0 Fin.elim0 =
      twoRpow (-(n : ℝ) / 2) * ∑ x : BitString n, ∏ j : Fin m, if f x j then (-1 : ℂ) else 1 := by
    simp only [Matrix.mul_apply, zEffect_apply, funcArrow_apply, zState_apply, Pi.zero_apply,
      ite_self, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    have hswap : ∑ y : BitString m,
        (twoRpow (-(m : ℝ) / 4) *
          Complex.exp ((∑ j : Fin m, if y j then Real.pi else 0) * Complex.I)) *
        ∑ x : BitString n,
          (if y = f x then twoRpow (((m : ℝ) - n) / 4) else 0) * twoRpow (-(n : ℝ) / 4) =
        ∑ x : BitString n, ∑ y : BitString m,
          (twoRpow (-(m : ℝ) / 4) *
            Complex.exp ((∑ j : Fin m, if y j then Real.pi else 0) * Complex.I)) *
          ((if y = f x then twoRpow (((m : ℝ) - n) / 4) else 0) * twoRpow (-(n : ℝ) / 4)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (f x)]
    · simp only [↓reduceIte]
      have hexp : Complex.exp ((∑ j : Fin m, if f x j then Real.pi else 0) * Complex.I) =
          ∏ j : Fin m, if f x j then (-1 : ℂ) else 1 := by
        rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
        exact Finset.prod_congr rfl fun j _ ↦ by cases f x j <;> simp [Complex.exp_pi_mul_I]
      have hsc : twoRpow (-(m : ℝ) / 4) * (twoRpow (((m : ℝ) - n) / 4) * twoRpow (-(n : ℝ) / 4)) =
          twoRpow (-(n : ℝ) / 2) := by
        rw [twoRpow_add, twoRpow_add]; congr 1; ring
      rw [hexp, ← hsc]; ring
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, ← mul_assoc, twoRpow_add]
  congr 2; ring

/-- `Z_{1→0}(π)_{[m]} · Z_{0→1}(0)_{[m]} = 0` for `m ≥ 1` (`main.tex:537`, `DJ4 = 0`). -/
theorem zEffect_pi_mul_zState_zero {m : ℕ} (hm : 0 < m) :
    zEffect m (fun _ ↦ Real.pi) * zState m 0 = 0 := by
  ext u v
  simp only [Matrix.mul_apply, zEffect_apply, zState_apply, Pi.zero_apply, ite_self,
    Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Matrix.zero_apply]
  have hprod : ∑ y : BitString m,
      Complex.exp ((∑ j : Fin m, if y j then Real.pi else 0) * Complex.I) = 0 := by
    have hterm : ∀ y : BitString m,
        Complex.exp ((∑ j : Fin m, if y j then Real.pi else 0) * Complex.I) =
          ∏ j : Fin m, if y j then (-1 : ℂ) else 1 := fun y ↦ by
      rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      exact Finset.prod_congr rfl fun j _ ↦ by cases y j <;> simp [Complex.exp_pi_mul_I]
    simp_rw [hterm]
    have hps := (Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦ if b then (-1 : ℂ) else 1)).symm
    rw [hps]
    have h0 : Fin.mk 0 hm ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    exact Finset.prod_eq_zero h0 (by simp)
  have hfac : ∑ y : BitString m,
      twoRpow (-(m : ℝ) / 4) *
        Complex.exp ((∑ j : Fin m, if y j then Real.pi else 0) * Complex.I) *
        twoRpow (-(m : ℝ) / 4) =
      (twoRpow (-(m : ℝ) / 4) * twoRpow (-(m : ℝ) / 4)) *
        ∑ y : BitString m, Complex.exp ((∑ j : Fin m, if y j then Real.pi else 0) * Complex.I) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hfac, hprod, mul_zero]

/-- **Multi-bit Deutsch–Jozsa, balanced case (`main.tex:537`)**:
if `f : BitString n → BitString m` (`m ≥ 1`) is balanced, then by Lemma 4
(`isBalancedFn_iff_zState`) the `|0^n⟩` amplitude and outcome probability are `0`. -/
theorem deutschJozsa_prob_zero_of_balanced {n m : ℕ} (hm : 0 < m)
    {f : BitString n → BitString m} (hbal : IsBalancedFn f) :
    djAmp f = 0 ∧ ‖djAmp f‖ ^ 2 = 0 := by
  have hamp : djAmp f = 0 := by
    rw [djAmp_eq_diagram, (isBalancedFn_iff_zState f).mp hbal, Matrix.mul_smul,
      zEffect_pi_mul_zState_zero hm, smul_zero, Matrix.zero_apply, mul_zero]
  exact ⟨hamp, by simp [hamp]⟩

/-- **Multi-bit Deutsch–Jozsa, constant case (`main.tex:539–543`)**:
if `f : BitString n → BitString m` is constant (`f x = c`), then the `|0^n⟩` amplitude is `±1` and
the outcome probability is `1`. -/
theorem deutschJozsa_prob_zero_of_const {n m : ℕ} (c : BitString m)
    {f : BitString n → BitString m} (hconst : ∀ x, f x = c) :
    djAmp f = (∏ j : Fin m, if c j then (-1 : ℂ) else 1) ∧ ‖djAmp f‖ ^ 2 = 1 := by
  have hamp : djAmp f = ∏ j : Fin m, if c j then (-1 : ℂ) else 1 := by
    rw [djAmp_eq_diagram]
    have hfun : funcArrow f * zState n 0 = twoRpow ((n : ℝ) / 2) • xBasisState m c := by
      ext y u
      simp only [Matrix.mul_apply, funcArrow_apply, zState_apply, Matrix.smul_apply, smul_eq_mul,
        xBasisState_apply, Pi.zero_apply, ite_self, Finset.sum_const_zero, Complex.ofReal_zero,
        zero_mul, Complex.exp_zero, mul_one, hconst]
      by_cases hy : y = c
      · simp only [hy, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          ← twoRpow_natCast n, twoRpow_add]
        congr 1; ring
      · simp [hy]
    rw [hfun, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.mul_apply, zEffect_apply, xBasisState_apply]
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte]
      have hexp : Complex.exp ((∑ j : Fin m, if c j then Real.pi else 0) * Complex.I) =
          ∏ j : Fin m, if c j then (-1 : ℂ) else 1 := by
        rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
        exact Finset.prod_congr rfl fun j _ ↦ by cases c j <;> simp [Complex.exp_pi_mul_I]
      have hsc : twoRpow (-(n : ℝ) / 2) *
          (twoRpow ((n : ℝ) / 2) * (twoRpow (-(m : ℝ) / 4) * twoRpow ((m : ℝ) / 4))) = 1 := by
        rw [twoRpow_add, twoRpow_add, twoRpow_add,
          show -(n : ℝ) / 2 + ((n : ℝ) / 2 + (-(m : ℝ) / 4 + (m : ℝ) / 4)) = 0 by ring,
          twoRpow_zero]
      rw [hexp]
      calc twoRpow (-(n : ℝ) / 2) *
            (twoRpow ((n : ℝ) / 2) *
              (twoRpow (-(m : ℝ) / 4) * (∏ j : Fin m, if c j then (-1 : ℂ) else 1) *
                twoRpow ((m : ℝ) / 4)))
          = (twoRpow (-(n : ℝ) / 2) *
              (twoRpow ((n : ℝ) / 2) *
                (twoRpow (-(m : ℝ) / 4) * twoRpow ((m : ℝ) / 4)))) *
            (∏ j : Fin m, if c j then (-1 : ℂ) else 1) := by ring
        _ = ∏ j : Fin m, if c j then (-1 : ℂ) else 1 := by rw [hsc, one_mul]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hamp, ?_⟩
  rw [hamp, norm_prod]
  have h1 : ∏ j : Fin m, ‖if c j then (-1 : ℂ) else 1‖ = 1 :=
    Finset.prod_eq_one fun j _ ↦ by cases c j <;> simp
  rw [h1, one_pow]

/-- **Multi-bit Deutsch–Jozsa full circuit in `CPM₂`** (`main.tex:522, 547`):
preparing `|0^n⟩ ⊗ |-⟩^{⊗m}`, applying `H^{⊗n} ⊗ I_m`, `U_f`, `H^{⊗n} ⊗ I_m`, discarding the
`m`-qubit ancilla, and measuring `⟨0^n|·|0^n⟩` produces the scalar `(‖djAmp f‖² : ℂ)`. -/
theorem deutschJozsa_prob_zero_cpm {n m : ℕ} (f : BitString n → BitString m) :
    let prep := (CPMMap.ofMatrix (ketZeroPow n)).tensor (CPMMap.ofMatrix (ketMinusPow m))
    let hLayer := (CPMMap.ofMatrix (hadamardPow n)).tensor (CPMMap.id m)
    let disc := (CPMMap.id n).tensor (CPMMap.discard m)
    let meas0 := (CPMMap.ofMatrix (ketZeroPow n)ᴴ).tensor (CPMMap.id 0)
    (prep.comp (hLayer.comp ((quantumOracleCPM f).comp (hLayer.comp (disc.comp meas0))))).apply
        1 Fin.elim0 Fin.elim0 =
      ((‖djAmp f‖ ^ 2 : ℝ) : ℂ) := by
  intro prep hLayer disc meas0
  dsimp only [prep, hLayer, disc, meas0]
  have hfhilb :
      fhilbTensor (hadamardPow n) (1 : Matrix (BitString m) (BitString m) ℂ) *
        (quantumOracle f *
          (fhilbTensor (hadamardPow n) (1 : Matrix (BitString m) (BitString m) ℂ) *
            fhilbTensor (ketZeroPow n) (ketMinusPow m))) =
      fhilbTensor (hadamardPow n * diagOracleMulti f * hadamardPow n * ketZeroPow n)
        (ketMinusPow m) := by
    have h1 : fhilbTensor (hadamardPow n) (1 : Matrix (BitString m) (BitString m) ℂ) *
        fhilbTensor (ketZeroPow n) (ketMinusPow m) =
        fhilbTensor (1 : Matrix (BitString n) (BitString n) ℂ) (ketMinusPow m) *
          fhilbTensor (hadamardPow n * ketZeroPow n)
            (1 : Matrix (BitString 0) (BitString 0) ℂ) := by
      rw [fhilbTensor_mul, fhilbTensor_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    rw [h1, ← Matrix.mul_assoc (quantumOracle f), diagOracleMulti_from_quantumOracle,
      fhilbTensor_mul, Matrix.mul_one, fhilbTensor_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [quantumOracleCPM_eq, CPMMap.id_eq_ofMatrix, CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_tensor,
    ← cpm_comp_assoc, CPMMap.ofMatrix_comp,
    ← cpm_comp_assoc, CPMMap.ofMatrix_comp,
    ← cpm_comp_assoc, CPMMap.ofMatrix_comp, hfhilb, ← CPMMap.ofMatrix_tensor,
    ← cpm_comp_assoc]
  have ht1 :
      ((CPMMap.ofMatrix (hadamardPow n * diagOracleMulti f * hadamardPow n * ketZeroPow n)).tensor
          (CPMMap.ofMatrix (ketMinusPow m))).comp
        ((CPMMap.id n).tensor (CPMMap.discard m)) =
      ((CPMMap.ofMatrix (hadamardPow n * diagOracleMulti f * hadamardPow n * ketZeroPow n)).comp
          (CPMMap.id n)).tensor
        ((CPMMap.ofMatrix (ketMinusPow m)).comp (CPMMap.discard m)) :=
    cpmProp.tensor_comp _ _ _ _
  rw [ht1, CPMMap.id_eq_ofMatrix, CPMMap.ofMatrix_comp, Matrix.one_mul,
    CPMMap.ofMatrix_comp_discard_of_isometry (ketMinusPow_isometry m), discard_zero_eq_id]
  have ht2 :
      ((CPMMap.ofMatrix (hadamardPow n * diagOracleMulti f * hadamardPow n * ketZeroPow n)).tensor
          (CPMMap.ofMatrix (1 : Matrix (BitString 0) (BitString 0) ℂ))).comp
        ((CPMMap.ofMatrix (ketZeroPow n)ᴴ).tensor (CPMMap.id 0)) =
      ((CPMMap.ofMatrix (hadamardPow n * diagOracleMulti f * hadamardPow n * ketZeroPow n)).comp
          (CPMMap.ofMatrix (ketZeroPow n)ᴴ)).tensor
        ((CPMMap.ofMatrix (1 : Matrix (BitString 0) (BitString 0) ℂ)).comp (CPMMap.id 0)) :=
    cpmProp.tensor_comp _ _ _ _
  rw [ht2, CPMMap.id_eq_ofMatrix, CPMMap.ofMatrix_comp, CPMMap.ofMatrix_comp, Matrix.one_mul,
    CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_apply, Matrix.mul_one, Matrix.mul_apply,
    Finset.sum_eq_single (Fin.elim0 : BitString (0 + 0))]
  · simp only [conjTranspose_apply, fhilbTensor_apply, Matrix.one_apply, ↓reduceIte, mul_one,
      eq_bitString_zero (splitBits 0 0 Fin.elim0).1 Fin.elim0]
    change djAmp f * star (djAmp f) = _
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  · intro w _ hw; exact absurd (eq_bitString_zero w Fin.elim0) hw
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Bridge between our `m = 1` Deutsch–Jozsa outcome probability and
`Cslib.Quantum.regProb_run_bernsteinVazirani_zero`. -/
theorem deutschJozsa_eq_cslib_prob {n N : ℕ} (e : Fin N ≃ BitString n)
    (f : BitString n → BitString 1) :
    ‖djAmp f‖ ^ 2 =
      regProb (run (bernsteinVazirani e) (bernsteinVaziraniInit e) (fun i ↦ f (e i) 0) 1)
        (e.symm 0) := by
  rw [regProb_run_bernsteinVazirani_zero]
  have hsum_real : djAmp f =
      ((((2 : ℝ) ^ n)⁻¹ * ∑ i : Fin N, signVal (f (e i) 0) : ℝ) : ℂ) := by
    rw [djAmp_eq_diagram]
    have hdiag : (zEffect 1 (fun _ ↦ Real.pi) * (funcArrow f * zState n 0)) Fin.elim0 Fin.elim0 =
        twoRpow (-(n : ℝ) / 2) * ∑ x : BitString n, if f x 0 then (-1 : ℂ) else 1 := by
      simp only [Matrix.mul_apply, zEffect_apply, funcArrow_apply, zState_apply, Pi.zero_apply,
        ite_self, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        Fin.sum_univ_one, Nat.cast_one]
      have hswap : ∑ y : BitString 1,
          (twoRpow (-(1 : ℝ) / 4) *
            Complex.exp ((if y 0 then Real.pi else 0) * Complex.I)) *
          ∑ x : BitString n,
            (if y = f x then twoRpow (((1 : ℝ) - n) / 4) else 0) * twoRpow (-(n : ℝ) / 4) =
          ∑ x : BitString n, ∑ y : BitString 1,
            (twoRpow (-(1 : ℝ) / 4) *
              Complex.exp ((if y 0 then Real.pi else 0) * Complex.I)) *
            ((if y = f x then twoRpow (((1 : ℝ) - n) / 4) else 0) * twoRpow (-(n : ℝ) / 4)) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single (f x)]
      · simp only [↓reduceIte]
        have hsc : twoRpow (-(1 : ℝ) / 4) * (twoRpow (((1 : ℝ) - n) / 4) * twoRpow (-(n : ℝ) / 4)) =
            twoRpow (-(n : ℝ) / 2) := by
          rw [twoRpow_add, twoRpow_add]; congr 1; ring
        cases f x 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, zero_mul,
            Complex.exp_zero, mul_one]
          rw [← hsc]
        · simp only [↓reduceIte, Complex.exp_pi_mul_I]
          rw [← hsc]; ring
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag, ← mul_assoc, twoRpow_add, show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring]
    have hinv : twoRpow (-(n : ℝ)) = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
      have hmul : twoRpow (-(n : ℝ)) * (2 : ℂ) ^ n = 1 := by
        rw [← twoRpow_natCast n, twoRpow_add, neg_add_cancel, twoRpow_zero]
      have hne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      have hdiv : twoRpow (-(n : ℝ)) = ((2 : ℂ) ^ n)⁻¹ :=
        mul_right_cancel₀ hne (by rw [hmul, inv_mul_cancel₀ hne])
      rw [hdiv]; push_cast; rfl
    rw [hinv, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
    cases f (e i) 0 <;> simp
  rw [hsum_real, Complex.norm_real, Real.norm_eq_abs, sq_abs, Fintype.card_fin]

/-! ### §3.3 Simon's algorithm (`main.tex:549–580`) -/

/-- Strict `s`-periodicity promise for Simon's problem (`main.tex:560–561`):
`s ≠ 0^n` and `f(x) = f(y) ↔ y = x ∨ y = x ⊕ s`. -/
@[expose] def IsStrictlyPeriodic {n : ℕ} (s : BitString n) (f : BitString n → BitString n) : Prop :=
  s ≠ (fun _ ↦ false) ∧
    ∀ x y : BitString n, f x = f y ↔ y = x ∨ y = (fun j ↦ x j ^^ s j)

/-- **Formalization note (`main.tex:572`)**: over `𝔽₂`, if `s ≠ 0` is self-orthogonal (`s · s = 0`,
i.e. even Hamming weight), then no idempotent matrix `h` (`h * h = h`) can have `ker h = {0, s}`
and `im h = s^⊥`. -/
theorem no_idempotent_projector_of_self_perp {n : ℕ} (s : Fin n → ZMod 2)
    (hs : s ≠ 0) (hperp : s ⬝ᵥ s = 0) :
    ¬∃ h : Matrix (Fin n) (Fin n) (ZMod 2),
      h * h = h ∧
      (∀ x, h *ᵥ x = 0 ↔ x = 0 ∨ x = s) ∧
      (∀ y, (∃ x, h *ᵥ x = y) ↔ s ⬝ᵥ y = 0) := by
  rintro ⟨h, hidem, hker, him⟩
  obtain ⟨x, hx⟩ := (him s).mpr hperp
  have hhs : h *ᵥ s = 0 := (hker s).mpr (Or.inr rfl)
  have hhs' : h *ᵥ s = s := by
    rw [← hx, Matrix.mulVec_mulVec, hidem, hx]
  exact hs (hhs'.symm.trans hhs)

/-- Concrete witness for `main.tex:572`: for `n = 2` and `s = (1, 1) ∈ 𝔽₂²`, no idempotent
projector onto `s^⊥` with kernel `{0, s}` exists. -/
theorem no_idempotent_symm_projector_even_weight :
    ¬∃ h : Matrix (Fin 2) (Fin 2) (ZMod 2),
      h * h = h ∧
      (∀ x, h *ᵥ x = 0 ↔ x = 0 ∨ x = fun _ ↦ 1) ∧
      (∀ y, (∃ x, h *ᵥ x = y) ↔ (fun _ : Fin 2 ↦ (1 : ZMod 2)) ⬝ᵥ y = 0) :=
  no_idempotent_projector_of_self_perp (fun _ : Fin 2 ↦ (1 : ZMod 2))
    (by intro h; have := congrFun h 0; revert this; decide)
    (by decide)

/-- Explicit symmetric `𝔽₂`-matrix
`h_{a,b} = ∑_{k ≠ i} (δ_{a,k} + s_k δ_{a,i})(δ_{b,k} + s_k δ_{b,i})` for any `s : Fin n → ZMod 2`
with `s i = 1`, satisfying `hᵀ = h`, `ker h = {0, s}`, and `im h = s^⊥` (`main.tex:572–578`). -/
def simonSymmMatrix {n : ℕ} (s : Fin n → ZMod 2) (i : Fin n) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun a b ↦
    ∑ k ∈ Finset.univ.erase i,
      ((if a = k then (1 : ZMod 2) else 0) + s k * (if a = i then 1 else 0)) *
      ((if b = k then (1 : ZMod 2) else 0) + s k * (if b = i then 1 else 0))

theorem simonSymmMatrix_transpose {n : ℕ} (s : Fin n → ZMod 2) (i : Fin n) :
    (simonSymmMatrix s i)ᵀ = simonSymmMatrix s i := by
  ext a b
  simp only [Matrix.transpose_apply, simonSymmMatrix, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private theorem simonSymmMatrix_mulVec_ne {n : ℕ} (s : Fin n → ZMod 2) (i : Fin n)
    (x : Fin n → ZMod 2) {a : Fin n} (ha : a ≠ i) :
    (simonSymmMatrix s i *ᵥ x) a = x a + s a * x i := by
  simp only [mulVec, dotProduct, simonSymmMatrix, Matrix.of_apply, ha, ↓reduceIte, mul_zero,
    add_zero]
  have hterm : ∀ b : Fin n,
      (∑ k ∈ Finset.univ.erase i,
        (if a = k then (1 : ZMod 2) else 0) *
          ((if b = k then 1 else 0) + s k * if b = i then 1 else 0)) * x b =
      ((if b = a then 1 else 0) + s a * if b = i then 1 else 0) * x b := by
    intro b
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩) hnot
  simp_rw [hterm, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_eq_single a, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [hbi]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hba; simp [hba]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem simonSymmMatrix_mulVec_pivot {n : ℕ} (s : Fin n → ZMod 2) (i : Fin n)
    (x : Fin n → ZMod 2) :
    (simonSymmMatrix s i *ᵥ x) i =
      ∑ k ∈ Finset.univ.erase i, s k * (x k + s k * x i) := by
  simp only [mulVec, dotProduct, simonSymmMatrix, Matrix.of_apply, ↓reduceIte, mul_one]
  have hinner : ∀ b : Fin n,
      (∑ k ∈ Finset.univ.erase i,
        ((if i = k then (1 : ZMod 2) else 0) + s k) *
          ((if b = k then 1 else 0) + s k * if b = i then 1 else 0)) * x b =
      ∑ k ∈ Finset.univ.erase i,
        s k * (((if b = k then 1 else 0) + s k * if b = i then 1 else 0) * x b) := by
    intro b
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
    simp only [hki, ↓reduceIte, zero_add, mul_assoc]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_eq_single k, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [hbi]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hbk; simp [hbk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For every nonzero `s : Fin n → ZMod 2`, there exists a symmetric `𝔽₂`-matrix `h` with
`hᵀ = h`, `ker h = {0, s}`, and `im h = s^⊥` (valid for both odd and even weight `s`,
repairing the idempotence remark at `main.tex:572`). -/
theorem exists_symm_ker_span_of_ne_zero {n : ℕ} {s : Fin n → ZMod 2} (hs : s ≠ 0) :
    ∃ h : Matrix (Fin n) (Fin n) (ZMod 2),
      hᵀ = h ∧
      (∀ x, h *ᵥ x = 0 ↔ x = 0 ∨ x = s) ∧
      (∀ y, (∃ x, h *ᵥ x = y) ↔ s ⬝ᵥ y = 0) := by
  have hex : ∃ i : Fin n, s i = 1 := by
    by_contra hall
    push Not at hall
    apply hs
    funext j
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact (hz (s j)).resolve_right (hall j)
  obtain ⟨i, hi⟩ := hex
  refine ⟨simonSymmMatrix s i, simonSymmMatrix_transpose s i, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hcoord : ∀ a : Fin n, x a = s a * x i := by
        intro a
        by_cases ha : a = i
        · subst ha; simp [hi]
        · have h0 := congrFun hx a
          rw [simonSymmMatrix_mulVec_ne s i x ha, Pi.zero_apply] at h0
          have hadd : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
          exact hadd _ _ h0
      have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz (x i) with hxi | hxi
      · left; funext a; rw [hcoord a, hxi, mul_zero]; rfl
      · right; funext a; rw [hcoord a, hxi, mul_one]
    · rintro (rfl | hx)
      · exact Matrix.mulVec_zero _
      · rw [hx]
        funext a
        have hz2 : ∀ u : ZMod 2, u + u = 0 := by decide
        by_cases ha : a = i
        · subst ha
          rw [simonSymmMatrix_mulVec_pivot, Pi.zero_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [hi, mul_one, hz2, mul_zero]
        · rw [simonSymmMatrix_mulVec_ne s i s ha, hi, mul_one, hz2]; rfl
  · intro y
    have hdot_split : ∀ v : Fin n → ZMod 2,
        s ⬝ᵥ v = v i + ∑ k ∈ Finset.univ.erase i, s k * v k := by
      intro v
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, one_mul]
    have hz2 : ∀ u : ZMod 2, u + u = 0 := by decide
    constructor
    · rintro ⟨x, rfl⟩
      rw [hdot_split, simonSymmMatrix_mulVec_pivot]
      have hsum_eq : ∑ k ∈ Finset.univ.erase i, s k * (simonSymmMatrix s i *ᵥ x) k =
          ∑ k ∈ Finset.univ.erase i, s k * (x k + s k * x i) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [simonSymmMatrix_mulVec_ne s i x (Finset.mem_erase.mp hk).1]
      rw [hsum_eq, hz2]
    · intro hperp
      refine ⟨fun a ↦ if a = i then 0 else y a, ?_⟩
      funext a
      by_cases ha : a = i
      · subst ha
        rw [simonSymmMatrix_mulVec_pivot]
        have hsum : ∑ k ∈ Finset.univ.erase a,
            s k * ((if k = a then (0 : ZMod 2) else y k) + s k * (if a = a then 0 else y a)) =
            ∑ k ∈ Finset.univ.erase a, s k * y k :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp [(Finset.mem_erase.mp hk).1]
        rw [hsum]
        rw [hdot_split] at hperp
        have hadd : ∀ u v : ZMod 2, u + v = 0 → v = u := by decide
        exact hadd _ _ hperp
      · rw [simonSymmMatrix_mulVec_ne s i _ ha]
        simp [ha]

/-- **Graphical promise factorization for Simon's algorithm (`main.tex:572`)**:
for any strictly `s`-periodic `f : BitString n → BitString n` and any matrix `h` with
`ker h = {0, s}`, there exists a bijection `g : BitString n → BitString n` such that
`f = g ∘ linFun h`, hence `funcArrow f = funcArrow g * redArrow h`. -/
theorem exists_bijective_comp_of_strictly_periodic {n : ℕ} {s : BitString n}
    {f : BitString n → BitString n} (hf : IsStrictlyPeriodic s f)
    {h : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hker : ∀ x, h *ᵥ x = 0 ↔ x = 0 ∨ x = toZMod2 n s) :
    ∃ g : BitString n → BitString n,
      Function.Bijective g ∧ f = g ∘ linFun h ∧ funcArrow f = funcArrow g * redArrow h := by
  classical
  have hsame : ∀ x y : BitString n, linFun h x = linFun h y ↔ f x = f y := by
    intro x y
    rw [hf.2 x y, ← (toZMod2 n).injective.eq_iff, toZMod2_linFun, toZMod2_linFun]
    have hadd : ∀ u v : Fin n → ZMod 2, u = v ↔ u + v = 0 := by
      intro u v
      constructor
      · intro huv; rw [huv]; funext j
        have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
        exact hz2 (v j)
      · intro h0; funext j; have hj := congrFun h0 j
        have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact hz2 _ _ hj
    rw [hadd (h *ᵥ toZMod2 n x) (h *ᵥ toZMod2 n y), ← Matrix.mulVec_add, hker]
    constructor
    · rintro (h0 | hs')
      · left; apply (toZMod2 n).injective; exact ((hadd _ _).mpr h0).symm
      · right; apply (toZMod2 n).injective
        rw [toZMod2_xor]
        apply (hadd _ _).mpr
        funext j
        have hj := congrFun hs' j
        simp only [Pi.add_apply] at hj ⊢
        have hz3 : ∀ a b c : ZMod 2, a + b = c → b + (a + c) = 0 := by decide
        exact hz3 _ _ _ hj
    · rintro (rfl | rfl)
      · left; funext j
        have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
        exact hz2 _
      · right; rw [toZMod2_xor]; funext j
        have hz3 : ∀ a b : ZMod 2, a + (a + b) = b := by decide
        exact hz3 _ _
  -- Build a bijection between `Finset.image (linFun h) univ` and `Finset.image f univ`.
  let imH : Finset (BitString n) := Finset.univ.image (linFun h)
  let imF : Finset (BitString n) := Finset.univ.image f
  have hmap : ∀ u : BitString n, u ∈ imH → ∃ x : BitString n, linFun h x = u := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  let gIm : ↥imH → ↥imF := fun ⟨u, hu⟩ ↦
    ⟨f (Classical.choose (hmap u hu)), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  have hgIm_eq : ∀ (x : BitString n) (hu : linFun h x ∈ imH),
      (gIm ⟨linFun h x, hu⟩).1 = f x := fun x hu ↦
    ((hsame _ x).mp (Classical.choose_spec (hmap (linFun h x) hu)))
  have hgIm_bij : Function.Bijective gIm := by
    constructor
    · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
      have h1 := Classical.choose_spec (hmap u₁ hu₁)
      have h2 := Classical.choose_spec (hmap u₂ hu₂)
      have hfeq : f (Classical.choose (hmap u₁ hu₁)) = f (Classical.choose (hmap u₂ hu₂)) :=
        congrArg Subtype.val heq
      apply Subtype.ext; dsimp only; rw [← h1, ← h2]; exact (hsame _ _).mpr hfeq
    · rintro ⟨v, hv⟩
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      have hu : linFun h x ∈ imH := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      exact ⟨⟨linFun h x, hu⟩, Subtype.ext (hgIm_eq x hu)⟩
  have hcard_eq : imH.card = imF.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_of_bijective hgIm_bij
  have hcompl_card : (imHᶜ : Finset (BitString n)).card = (imFᶜ : Finset (BitString n)).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard_eq]
  have heComp : Nonempty (↥(imHᶜ : Finset (BitString n)) ≃ ↥(imFᶜ : Finset (BitString n))) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe]
    exact hcompl_card
  obtain ⟨eComp⟩ := heComp
  let g : BitString n → BitString n := fun u ↦
    if hu : u ∈ imH then (gIm ⟨u, hu⟩).1 else (eComp ⟨u, Finset.mem_compl.mpr hu⟩).1
  have hcomp : f = g ∘ linFun h := by
    funext x
    have hu : linFun h x ∈ imH := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    simp only [Function.comp_apply, g, hu, ↓reduceDIte]
    exact (hgIm_eq x hu).symm
  have hgbij : Function.Bijective g := by
    have hinj : Function.Injective g := by
      intro u₁ u₂ heq
      by_cases h1 : u₁ ∈ imH <;> by_cases h2 : u₂ ∈ imH
      · simp only [g, h1, h2, ↓reduceDIte] at heq
        have hsub : gIm ⟨u₁, h1⟩ = gIm ⟨u₂, h2⟩ := Subtype.ext heq
        have hres : (⟨u₁, h1⟩ : ↥imH) = ⟨u₂, h2⟩ := @hgIm_bij.1 ⟨u₁, h1⟩ ⟨u₂, h2⟩ hsub
        exact congrArg Subtype.val hres
      · simp only [g, h1, h2, ↓reduceDIte] at heq
        have hmem := (gIm ⟨u₁, h1⟩).2
        have hnot := Finset.mem_compl.mp (eComp ⟨u₂, Finset.mem_compl.mpr h2⟩).2
        exact absurd (heq ▸ hmem) hnot
      · simp only [g, h1, h2, ↓reduceDIte] at heq
        have hmem := (gIm ⟨u₂, h2⟩).2
        have hnot := Finset.mem_compl.mp (eComp ⟨u₁, Finset.mem_compl.mpr h1⟩).2
        exact absurd (heq.symm ▸ hmem) hnot
      · simp only [g, h1, h2, ↓reduceDIte] at heq
        have hsub : eComp ⟨u₁, Finset.mem_compl.mpr h1⟩ = eComp ⟨u₂, Finset.mem_compl.mpr h2⟩ :=
          Subtype.ext heq
        exact congrArg Subtype.val (eComp.injective hsub)
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  exact ⟨g, hgbij, hcomp, by rw [hcomp, ← funcArrow_comp, redArrow_eq]⟩

/-- The `CPM₂` superoperator of Simon's quantum subroutine (`main.tex:566, 575`):
prepare `|0^n⟩ ⊗ |0^n⟩`, apply `H^{⊗n} ⊗ I_n`, `U_f`, `H^{⊗n} ⊗ I_n`, and discard the second
register. -/
noncomputable def simonCircuitCPM {n : ℕ} (f : BitString n → BitString n) : CPMMap 0 (n + 0) :=
  let prep := (CPMMap.ofMatrix (ketZeroPow n)).tensor (CPMMap.ofMatrix (ketZeroPow n))
  let hLayer := (CPMMap.ofMatrix (hadamardPow n)).tensor (CPMMap.id n)
  let disc := (CPMMap.id n).tensor (CPMMap.discard n)
  prep.comp (hLayer.comp ((quantumOracleCPM f).comp (hLayer.comp disc)))

/-- The uniform mixed density matrix over `s^⊥ = {y ∈ {0,1}^n | s · y = 0}` (`main.tex:578`):
`ρ_{s^⊥} = 2^{-(n-1)} ∑_{y ∈ s^⊥} |y⟩⟨y|`. -/
noncomputable def simonUniformPerp {n : ℕ} (s : BitString n) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun y ↦
    if (toZMod2 n s ⬝ᵥ toZMod2 n y : ZMod 2) = 0 then twoRpow (1 - (n : ℝ)) else 0

/-- **Simon's algorithm diagrammatic theorem (`main.tex:572–578`)**:
for every strictly `s`-periodic function `f : BitString n → BitString n`, Simon's circuit outputs
the exact uniform mixed state over `s^⊥`:
`ρ_{y, y'} = δ_{y, y'} · [s · y = 0] · 2^{-(n-1)}`. -/
theorem simon_output_eq_uniform_perp {n : ℕ} {s : BitString n}
    {f : BitString n → BitString n} (hf : IsStrictlyPeriodic s f) :
    ∀ y y' : BitString n,
      (simonCircuitCPM f).apply 1 (joinBits y Fin.elim0) (joinBits y' Fin.elim0) =
        simonUniformPerp s y y' := by
  have hs0 : toZMod2 n s ≠ 0 := by
    intro h0
    apply hf.1
    apply (toZMod2 n).injective
    rw [h0, toZMod2_zero]
  obtain ⟨h, hsymm, hker, him⟩ := exists_symm_ker_span_of_ne_zero hs0
  obtain ⟨g, hgbij, hfg, _⟩ := exists_bijective_comp_of_strictly_periodic hf hker
  -- Pure-state matrix before discarding the second register.
  let U : Matrix (BitString (n + n)) (BitString (0 + 0)) ℂ :=
    fhilbTensor (hadamardPow n) (1 : Matrix (BitString n) (BitString n) ℂ) *
      quantumOracle f *
      fhilbTensor (hadamardPow n) (1 : Matrix (BitString n) (BitString n) ℂ) *
      fhilbTensor (ketZeroPow n) (ketZeroPow n)
  -- Step 1 (`sim01 → sim5`): compute `U` via `f = g ∘ linFun h` and `ihad` + `hᵀ = h`.
  have hU_apply : ∀ (y w : BitString n),
      U (joinBits y w) Fin.elim0 =
        twoRpow (-(n : ℝ)) *
          ∑ x : BitString n,
            if w = g (linFun h x) then bitInnerSign y x else 0 := by
    intro y w
    have hstep1 : fhilbTensor (hadamardPow n) (1 : Matrix (BitString n) (BitString n) ℂ) *
        fhilbTensor (ketZeroPow n) (ketZeroPow n) =
        fhilbTensor (ketPlusPow n) (ketZeroPow n) := by
      rw [fhilbTensor_mul, hadamardPow_mul_ketZeroPow, Matrix.one_mul]
    have hstep2 : quantumOracle f * fhilbTensor (ketPlusPow n) (ketZeroPow n) =
        Matrix.of fun z _ ↦
          if (splitBits n n z).2 = f (splitBits n n z).1 then twoRpow (-(n : ℝ) / 2) else 0 := by
      ext z u
      simp only [Matrix.mul_apply, quantumOracle_apply, fhilbTensor_apply, ketPlusPow_apply,
        ketZeroPow_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (joinBits (splitBits n n z).1 (fun _ ↦ false))]
      · simp only [splitBits_joinBits, Bool.xor_false, true_and, ↓reduceIte, mul_one]
        split_ifs <;> simp
      · intro v _ hv
        have hne : ¬((splitBits n n z).1 = (splitBits n n v).1 ∧
            (splitBits n n v).2 = fun _ ↦ false) := by
          rintro ⟨h1, h2⟩; exact hv (by rw [← joinBits_splitBits v, ← h1, h2])
        by_cases h1 : (splitBits n n z).1 = (splitBits n n v).1
        · have h2 : (splitBits n n v).2 ≠ fun _ ↦ false := fun h2 ↦ hne ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hUeq : U = fhilbTensor (hadamardPow n) (1 : Matrix (BitString n) (BitString n) ℂ) *
        (quantumOracle f * fhilbTensor (ketPlusPow n) (ketZeroPow n)) := by
      simp only [U, Matrix.mul_assoc, hstep1]
    rw [hUeq, hstep2]
    simp only [Matrix.mul_apply, fhilbTensor_apply, hadamardPow_apply, Matrix.one_apply,
      Matrix.of_apply, splitBits_joinBits]
    rw [← (splitBits n n).symm.sum_comp, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single w]
    · simp only [splitBits_symm_apply, splitBits_joinBits, ↓reduceIte, mul_one, hfg,
        Function.comp_apply]
      by_cases hw : w = g (linFun h x)
      · simp only [hw, ↓reduceIte]
        have hsc : twoRpow (-(n : ℝ) / 2) * twoRpow (-(n : ℝ) / 2) = twoRpow (-(n : ℝ)) := by
          rw [twoRpow_add]; congr 1; ring
        rw [← hsc]; ring
      · simp [hw]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  -- Step 2 (`sim5 → sim7`): discard the second register (`g` is bijective so `∑_w` reindexes).
  have hcircuit : ∀ y y' : BitString n,
      (simonCircuitCPM f).apply 1 (joinBits y Fin.elim0) (joinBits y' Fin.elim0) =
        ∑ w : BitString n, U (joinBits y w) Fin.elim0 * star (U (joinBits y' w) Fin.elim0) := by
    intro y y'
    have hcomp : simonCircuitCPM f =
        (CPMMap.ofMatrix U).comp ((CPMMap.id n).tensor (CPMMap.discard n)) := by
      dsimp only [simonCircuitCPM, U]
      rw [quantumOracleCPM_eq, CPMMap.id_eq_ofMatrix, CPMMap.ofMatrix_tensor,
        CPMMap.ofMatrix_tensor, ← cpm_comp_assoc, CPMMap.ofMatrix_comp,
        ← cpm_comp_assoc, CPMMap.ofMatrix_comp,
        ← cpm_comp_assoc, CPMMap.ofMatrix_comp]
      congr 2; simp [Matrix.mul_assoc]
    rw [hcomp, CPMMap.comp_apply, CPMMap.id_tensor_discard_eq_partialTraceRight,
      partialTraceRight_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Matrix.submatrix_apply, splitBits_symm_apply, CPMMap.ofMatrix_apply,
      Matrix.mul_one, Matrix.mul_apply, conjTranspose_apply]
    rw [Finset.sum_eq_single (Fin.elim0 : BitString (0 + 0))]
    · intro u _ hu; exact absurd (eq_bitString_zero u Fin.elim0) hu
    · intro h0; exact absurd (Finset.mem_univ _) h0
  intro y y'
  rw [hcircuit y y']
  simp_rw [hU_apply]
  -- Reindex `∑ w` using bijectivity of `g`.
  have hsum : ∑ w : BitString n,
      (twoRpow (-(n : ℝ)) *
        ∑ x : BitString n, if w = g (linFun h x) then bitInnerSign y x else 0) *
      star (twoRpow (-(n : ℝ)) *
        ∑ x' : BitString n, if w = g (linFun h x') then bitInnerSign y' x' else 0) =
      twoRpow (-2 * (n : ℝ)) *
        ∑ x : BitString n, ∑ x' : BitString n,
          if linFun h x = linFun h x' then bitInnerSign y x * bitInnerSign y' x' else 0 := by
    have hstar_sign : ∀ a b : BitString n, star (bitInnerSign a b) = bitInnerSign a b := by
      intro a b; rw [bitInnerSign_apply, star_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by cases a j <;> cases b j <;> simp
    have hterm : ∀ w : BitString n,
        (twoRpow (-(n : ℝ)) *
          ∑ x : BitString n, if w = g (linFun h x) then bitInnerSign y x else 0) *
        star (twoRpow (-(n : ℝ)) *
          ∑ x' : BitString n, if w = g (linFun h x') then bitInnerSign y' x' else 0) =
        twoRpow (-2 * (n : ℝ)) *
          ∑ x : BitString n, ∑ x' : BitString n,
            if w = g (linFun h x) ∧ w = g (linFun h x')
              then bitInnerSign y x * bitInnerSign y' x' else 0 := by
      intro w
      rw [star_mul', twoRpow_star, star_sum]
      have hsc : twoRpow (-(n : ℝ)) * twoRpow (-(n : ℝ)) = twoRpow (-2 * (n : ℝ)) := by
        rw [twoRpow_add]; congr 1; ring
      have hprod_sum : (∑ x : BitString n, if w = g (linFun h x) then bitInnerSign y x else 0) *
          (∑ x' : BitString n, star (if w = g (linFun h x') then bitInnerSign y' x' else 0)) =
          ∑ x : BitString n, ∑ x' : BitString n,
            if w = g (linFun h x) ∧ w = g (linFun h x')
              then bitInnerSign y x * bitInnerSign y' x' else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        by_cases h1 : w = g (linFun h x)
        · subst h1
          by_cases h2 : g (linFun h x) = g (linFun h x')
          · simp only [true_and, h2, ↓reduceIte, hstar_sign]
          · simp only [true_and, h2, ↓reduceIte, star_zero, mul_zero]
        · simp only [h1, false_and, ↓reduceIte, zero_mul]
      calc _ = (twoRpow (-(n : ℝ)) * twoRpow (-(n : ℝ))) *
            ((∑ x, if w = g (linFun h x) then bitInnerSign y x else 0) *
              (∑ x', star (if w = g (linFun h x') then bitInnerSign y' x' else 0))) := by ring
        _ = _ := by rw [hsc, hprod_sum]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.sum_eq_single (g (linFun h x))]
    · have hiff : g (linFun h x) = g (linFun h x') ↔ linFun h x = linFun h x' :=
        hgbij.1.eq_iff
      simp only [true_and, hiff]
    · intro w _ hw; simp [hw]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hsum]
  -- Evaluate the inner sum: `linFun h x = linFun h x' ↔ x' = x ∨ x' = x ⊕ s`!
  have hker_bit : ∀ x x' : BitString n,
      linFun h x = linFun h x' ↔ x' = x ∨ x' = fun j ↦ x j ^^ s j := by
    intro x x'
    have hsame : linFun h x = linFun h x' ↔ f x = f x' := by
      rw [hfg]; exact hgbij.1.eq_iff.symm
    rw [hsame, hf.2 x x']
  have hinner : ∀ x : BitString n,
      (∑ x' : BitString n,
        if linFun h x = linFun h x' then bitInnerSign y x * bitInnerSign y' x' else 0) =
      bitInnerSign y x * bitInnerSign y' x * (1 + bitInnerSign y' s) := by
    intro x
    have hne : x ≠ fun j ↦ x j ^^ s j := by
      intro heq
      apply hf.1
      funext j
      have hj := congrFun heq j
      clear heq
      cases hx : x j <;> cases hs : s j <;> simp [hx, hs] at hj ⊢
    simp_rw [hker_bit]
    have hpair : (Finset.univ.filter fun x' : BitString n ↦ x' = x ∨ x' = fun j ↦ x j ^^ s j) =
        {x, fun j ↦ x j ^^ s j} := by
      ext x'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
    rw [← Finset.sum_filter, hpair, Finset.sum_pair hne, bitInnerSign_xor_right]
    ring
  simp_rw [hinner]
  have hfactor : ∑ x : BitString n, bitInnerSign y x * bitInnerSign y' x * (1 + bitInnerSign y' s) =
      (∑ x : BitString n, bitInnerSign y x * bitInnerSign x y') * (1 + bitInnerSign y' s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [bitInnerSign_comm y' x]
  rw [hfactor, sum_bitInnerSign_mul, simonUniformPerp, Matrix.diagonal_apply]
  by_cases hyy' : y = y'
  · subst hyy'
    simp only [↓reduceIte]
    rw [bitInnerSign_comm y s, bitInnerSign_eq_zmod2_dotProduct]
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases hz (toZMod2 n s ⬝ᵥ toZMod2 n y) with hdot | hdot
    · simp only [hdot, h01, ↓reduceIte]
      rw [← twoRpow_natCast n, ← mul_assoc, twoRpow_add]
      have h11 : (1 : ℂ) + 1 = 2 := by norm_num
      rw [h11, twoRpow_mul_two]
      congr 1; ring
    · simp only [hdot, Ne.symm h01, ↓reduceIte]
      ring
  · simp [hyy']

end Papers.arxiv_2104_01043
