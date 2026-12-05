module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João H. Romeiro, Frederico Brito, "Quantum
   amplitude damping for solving homogeneous linear differential equations: A noninterferometric
   algorithm", arXiv:2111.05646, https://arxiv.org/abs/2111.05646, DOI:
   https://doi.org/10.1103/PhysRevA.107.012431. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Register
public import Papers.arxiv_2111_05646.SpectralODE

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Phase Estimation (QPE) Module

Formalizes Section 3.2.2 (`sec:QPE`, Eq. 3) and the exact QPE amplitude and tail-probability
analysis used in Appendix C (`tech_err`) of Romeiro and Brito (`arXiv:2111.05646`):

* Unitarity of `exp(i r H)` for Hermitian `H`, in particular `ℳ = exp(-2πi Ā)` (`posDefUnitary`)
  and its eigenphases `φ_i = 1 - a_i / ‖A‖₂`.
* Explicit QPE unitary `qpeUnitary U l` built from `Cslib.Quantum.qft`, `Cslib.Quantum.onFirst`,
  and controlled powers `ctrlPowUnitary U l` (with its `l`-gate binary decomposition into
  controlled `U^{2^r}` gates).
* Exact QPE output `|ψ₂⟩ = ∑_i c_i |φ̃_i⟩ |v_i⟩` (Eq. 3), exact recovery `|φ̃_N⟩ = |0⟩` for the
  top eigenvalue, and Parseval normalization `∑_j |β_{i;j}|² = 1`.
* Exact geometric-series modulus `|β_j| = |sin(π L θ)| / (L |sin(π θ)|)` and the Nielsen–Chuang
  tail probability bound `∑_{|j| > p} |β_{(d+j) mod L}|² ≤ 1 / (2 p) ≤ 1 / (2 (p - 1))`.
-/

public section

namespace Papers.arxiv_2111_05646

open scoped Kronecker Matrix
open Matrix NormedSpace

section UnitaryEvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For any Hermitian matrix `H` and real scalar `r`, `exp (i r H)` is unitary. -/
theorem exp_I_smul_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    exp ((Complex.I * (r : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  let B : Matrix ι ι ℂ := (Complex.I * (r : ℂ)) • H
  have hB : Bᴴ = -B := by
    simp [B, Matrix.conjTranspose_smul, hH.eq, mul_comm]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change (exp B)ᴴ * exp B = 1
  have hstar : (exp B)ᴴ = exp (-B) := by
    rw [← Matrix.exp_conjTranspose, hB]
  rw [hstar, ← Matrix.exp_add_of_commute (-B) B (Commute.neg_left (Commute.refl B)),
    neg_add_cancel, NormedSpace.exp_zero]

/-- `posDefUnitary A = exp(-2πi Ā)` is unitary for any Hermitian matrix `A` (Section 3.2.2). -/
theorem posDefUnitary_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    posDefUnitary A ∈ Matrix.unitaryGroup ι ℂ := by
  rw [posDefUnitary_eq, normalizedMatrix_eq, smul_smul]
  have hcoeff : (-2 * (Real.pi : ℂ) * Complex.I) * ((spectralOpNorm A : ℂ)⁻¹) =
      Complex.I * (((-2 * Real.pi * (spectralOpNorm A)⁻¹ : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hcoeff]
  exact exp_I_smul_mem_unitaryGroup hA _

/-- Eigenvalue equation `ℳ v_i = exp(2πi φ_i) v_i` with `φ_i = 1 - a_i / ‖A‖₂` (Section 3.2.2). -/
theorem posDefUnitary_toEuclideanCLM_eigenvectorBasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (i : ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (posDefUnitary A) (hA.eigenvectorBasis i) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (posDefPhase hA i : ℂ)) •
        hA.eigenvectorBasis i := by
  rw [posDefUnitary_eq, normalizedMatrix_eq, smul_smul,
    exp_smul_toEuclideanCLM_eigenvectorBasis hA]
  congr 1
  rw [posDefPhase_eq]
  have harg :
      ((-2 * (Real.pi : ℂ) * Complex.I) * ((spectralOpNorm A : ℂ)⁻¹)) * (hA.eigenvalues i : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((1 - hA.eigenvalues i / spectralOpNorm A : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

end UnitaryEvolution

section QPECircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Helper: a block-diagonal matrix with unitary blocks is unitary. -/
private theorem blockDiag_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (U : α → Matrix.unitaryGroup ι ℂ) :
    (Matrix.of fun p q : α × ι ↦
      if p.1 = q.1 then (U p.1 : Matrix ι ι ℂ) p.2 q.2 else 0) ∈
      Matrix.unitaryGroup (α × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  by_cases hpq : p.1 = q.1
  · rw [Finset.sum_eq_single p.1]
    · simp only [hpq, ↓reduceIte]
      have hunit := congrFun (congrFun (Unitary.coe_star_mul_self (U q.1)) p.2) q.2
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hunit
      rw [hunit]
      by_cases h2 : p.2 = q.2 <;> simp [hpq, h2, Prod.ext_iff]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ p.1) h
  · have hne : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hk : k = p.1
    · subst hk; simp [hpq]
    · simp [hk]

/-- Controlled power unitary `∑_k |k⟩⟨k| ⊗ U^k` on `ZMod (2 ^ l) × ι`. -/
noncomputable def ctrlPowUnitary (U : Matrix.unitaryGroup ι ℂ) (l : ℕ) :
    Matrix.unitaryGroup (ZMod (2 ^ l) × ι) ℂ :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  ⟨Matrix.of fun p q ↦ if p.1 = q.1 then ((U ^ p.1.val : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)
      p.2 q.2 else 0,
    blockDiag_mem_unitaryGroup (fun k : ZMod (2 ^ l) ↦ U ^ k.val)⟩

/-- Matrix entries of `ctrlPowUnitary`. -/
theorem ctrlPowUnitary_apply (U : Matrix.unitaryGroup ι ℂ) (l : ℕ)
    (p q : ZMod (2 ^ l) × ι) :
    (ctrlPowUnitary U l : Matrix (ZMod (2 ^ l) × ι) (ZMod (2 ^ l) × ι) ℂ) p q =
      if p.1 = q.1 then ((U : Matrix ι ι ℂ) ^ p.1.val) p.2 q.2 else 0 := by
  simp [ctrlPowUnitary]

/-- Single-bit controlled `U^{2^r}` gate acting on the `r`-th phase qubit and work register
(Section 5.1, QPE gate decomposition). -/
noncomputable def ctrlPowBit (U : Matrix.unitaryGroup ι ℂ) (l : ℕ) (r : Fin l) :
    Matrix.unitaryGroup (ZMod (2 ^ l) × ι) ℂ :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  ⟨Matrix.of fun p q ↦
      if p.1 = q.1 then
        ((if p.1.val.testBit r.val then U ^ (2 ^ r.val) else 1 : Matrix.unitaryGroup ι ℂ) :
          Matrix ι ι ℂ) p.2 q.2
      else 0,
    blockDiag_mem_unitaryGroup (fun k : ZMod (2 ^ l) ↦
      if k.val.testBit r.val then U ^ (2 ^ r.val) else 1)⟩

/-- Matrix entries of `ctrlPowBit`. -/
theorem ctrlPowBit_apply (U : Matrix.unitaryGroup ι ℂ) (l : ℕ) (r : Fin l)
    (p q : ZMod (2 ^ l) × ι) :
    (ctrlPowBit U l r : Matrix (ZMod (2 ^ l) × ι) (ZMod (2 ^ l) × ι) ℂ) p q =
      if p.1 = q.1 then
        ((U : Matrix ι ι ℂ) ^ (if p.1.val.testBit r.val then 2 ^ r.val else 0)) p.2 q.2
      else 0 := by
  simp only [ctrlPowBit, Matrix.of_apply]
  by_cases h1 : p.1 = q.1
  · simp only [h1, ↓reduceIte]
    by_cases hb : q.1.val.testBit r.val <;> simp [hb]
  · simp [h1]

omit [DecidableEq ι] in
/-- Multiplication of two block-diagonal matrices on `α × ι`. -/
private theorem blockDiag_mul {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → Matrix ι ι ℂ) :
    (Matrix.of fun p q : α × ι ↦ if p.1 = q.1 then f p.1 p.2 q.2 else 0) *
      (Matrix.of fun p q : α × ι ↦ if p.1 = q.1 then g p.1 p.2 q.2 else 0) =
    Matrix.of fun p q : α × ι ↦ if p.1 = q.1 then (f p.1 * g p.1) p.2 q.2 else 0 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hpq : p.1 = q.1
  · rw [Finset.sum_eq_single p.1]
    · simp [hpq]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ p.1) h
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hk : p.1 = k
    · subst hk; simp [hpq]
    · simp [hk]

/-- Binary gate decomposition of `ctrlPowUnitary`: it is the product of the `l` single-bit
controlled-`U^{2^r}` gates (Section 5.1). -/
theorem ctrlPowUnitary_eq_prod_ctrlPowBit (U : Matrix.unitaryGroup ι ℂ) (l : ℕ) :
    (ctrlPowUnitary U l : Matrix (ZMod (2 ^ l) × ι) (ZMod (2 ^ l) × ι) ℂ) =
      (List.ofFn fun r : Fin l ↦
        (ctrlPowBit U l r : Matrix (ZMod (2 ^ l) × ι) (ZMod (2 ^ l) × ι) ℂ)).prod := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  have hprod : ∀ (s : List (Fin l)),
      (s.map fun r ↦
        (ctrlPowBit U l r : Matrix (ZMod (2 ^ l) × ι) (ZMod (2 ^ l) × ι) ℂ)).prod =
      Matrix.of fun p q : ZMod (2 ^ l) × ι ↦
        if p.1 = q.1 then
          ((U : Matrix ι ι ℂ) ^ (s.map fun r ↦ if p.1.val.testBit r.val then 2 ^ r.val else 0).sum)
            p.2 q.2
        else 0 := by
    intro s
    induction s with
    | nil =>
      ext p q
      by_cases hp : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
        simp [Matrix.one_apply, hp, h2, Prod.ext_iff]
    | cons r rs ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.sum_cons]
      have hbit : (ctrlPowBit U l r : Matrix (ZMod (2 ^ l) × ι) (ZMod (2 ^ l) × ι) ℂ) =
          Matrix.of fun p q : ZMod (2 ^ l) × ι ↦
            if p.1 = q.1 then
              ((U : Matrix ι ι ℂ) ^ (if p.1.val.testBit r.val then 2 ^ r.val else 0)) p.2 q.2
            else 0 := by
        ext p q
        exact ctrlPowBit_apply U l r p q
      rw [hbit]
      have hmul := blockDiag_mul
        (f := fun k : ZMod (2 ^ l) ↦
          (U : Matrix ι ι ℂ) ^ (if k.val.testBit r.val then 2 ^ r.val else 0))
        (g := fun k : ZMod (2 ^ l) ↦
          (U : Matrix ι ι ℂ) ^ (rs.map fun r' ↦ if k.val.testBit r'.val then 2 ^ r'.val else 0).sum)
      rw [hmul]
      ext p q
      by_cases h1 : p.1 = q.1 <;> simp [h1, pow_add]
  have hof : (List.ofFn fun r : Fin l ↦
      (ctrlPowBit U l r : Matrix (ZMod (2 ^ l) × ι) (ZMod (2 ^ l) × ι) ℂ)) =
      (List.finRange l).map fun r ↦
        (ctrlPowBit U l r : Matrix (ZMod (2 ^ l) × ι) (ZMod (2 ^ l) × ι) ℂ) := by
    rw [List.ofFn_eq_map]
  rw [hof, hprod (List.finRange l)]
  ext p q
  rw [ctrlPowUnitary_apply, Matrix.of_apply]
  by_cases h1 : p.1 = q.1
  · simp only [h1, ↓reduceIte]
    have hsum : ((List.finRange l).map fun r ↦
        if q.1.val.testBit r.val then 2 ^ r.val else 0).sum = q.1.val := by
      have hnat : ∀ (m : ℕ),
          ∑ r : Fin l, (if m.testBit r.val then 2 ^ r.val else 0) = m % 2 ^ l := by
        intro m
        rw [← bitsToNat_natToBits l m, bitsToNat_eq]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have htb : (natToBits l m) r = m.testBit r.val := by
          have := testBit_bitsToNat (natToBits l m) r
          rw [bitsToNat_natToBits, Nat.testBit_mod_two_pow] at this
          simpa [r.isLt] using this.symm
        rw [htb]
      have h1' : ((List.finRange l).map fun r ↦
          if q.1.val.testBit r.val then 2 ^ r.val else 0).sum =
          ∑ r : Fin l, (if q.1.val.testBit r.val then 2 ^ r.val else 0) := by
        rw [Fin.sum_univ_def]
      rw [h1', hnat q.1.val, Nat.mod_eq_of_lt q.1.val_lt]
    rw [hsum]
  · simp [h1]

/-- Explicit Quantum Phase Estimation unitary circuit `U_QPE(U, l) = (QFT† ⊗ I) · ctrlPow(U) ·
(QFT ⊗ I)` on `ZMod (2 ^ l) × ι` (Section 3.2.2). -/
noncomputable def qpeUnitary (U : Matrix.unitaryGroup ι ℂ) (l : ℕ) :
    Matrix.unitaryGroup (ZMod (2 ^ l) × ι) ℂ :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  Cslib.Quantum.onFirst (star (Cslib.Quantum.qft (2 ^ l))) *
    ctrlPowUnitary U l *
    Cslib.Quantum.onFirst (Cslib.Quantum.qft (2 ^ l))

/-- QPE phase-register amplitude `β_j = (1/L) ∑_{k=0}^{L-1} exp(-2πi k j / L) exp(2πi k φ)`
(Section 3.2.2). -/
noncomputable def qpeAmp (L : ℕ) [NeZero L] (φ : ℝ) (j : ZMod L) : ℂ :=
  ((L : ℂ)⁻¹) * ∑ k : ZMod L,
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (L : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (φ : ℂ))

/-- Expansion of `qpeAmp`. -/
theorem qpeAmp_eq (L : ℕ) [NeZero L] (φ : ℝ) (j : ZMod L) :
    qpeAmp L φ j =
      ((L : ℂ)⁻¹) * ∑ k : ZMod L,
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (L : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (φ : ℂ)) := by
  rfl

/-- QPE phase-register state `|φ̃⟩ = ∑_j β_j |j⟩` (Section 3.2.2). -/
noncomputable def qpePhaseState (L : ℕ) [NeZero L] (φ : ℝ) : EuclideanSpace ℂ (ZMod L) :=
  WithLp.toLp 2 (qpeAmp L φ)

/-- Coordinate formula for `qpePhaseState`. -/
@[simp]
theorem qpePhaseState_ofLp (L : ℕ) [NeZero L] (φ : ℝ) (j : ZMod L) :
    (qpePhaseState L φ).ofLp j = qpeAmp L φ j := by
  rfl

/-- Action of `U^k` on an eigenstate with eigenvalue `exp(2πi φ)`. -/
private theorem unitary_pow_mulVec_of_eigen {U : Matrix.unitaryGroup ι ℂ} {v : EuclideanSpace ℂ ι}
    {φ : ℝ}
    (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix ι ι ℂ) v =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ)) • v) (k : ℕ) :
    ((U : Matrix ι ι ℂ) ^ k) *ᵥ v.ofLp =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (φ : ℂ)) • v.ofLp := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    have hstep : (U : Matrix ι ι ℂ) *ᵥ v.ofLp =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ)) • v.ofLp := by
      simpa [Matrix.ofLp_toEuclideanCLM] using congrArg WithLp.ofLp hv
    rw [hstep, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- **QPE eigenstate theorem (Section 3.2.2):** applying `qpeUnitary U l` to `|0⟩ ⊗ |v⟩` where
`U v = exp(2πi φ) v` produces `|φ̃⟩ ⊗ |v⟩`. -/
theorem qpeUnitary_apply_eigenstate (U : Matrix.unitaryGroup ι ℂ) (l : ℕ)
    {v : EuclideanSpace ℂ ι} {φ : ℝ}
    (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix ι ι ℂ) v =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ)) • v) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (qpeUnitary U l : Matrix _ _ ℂ)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) v) =
      Cslib.Quantum.prodState (qpePhaseState (2 ^ l) φ) v := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  set L : ℕ := 2 ^ l
  apply PiLp.ext
  rintro ⟨j, a⟩
  rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.prodState_apply, qpePhaseState_ofLp]
  have hqpe : (qpeUnitary U l : Matrix (ZMod L × ι) (ZMod L × ι) ℂ) =
      ((star (Cslib.Quantum.qft L) : Matrix (ZMod L) (ZMod L) ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *
        (ctrlPowUnitary U l : Matrix (ZMod L × ι) (ZMod L × ι) ℂ) *
        ((Cslib.Quantum.qft L : Matrix (ZMod L) (ZMod L) ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    simp [qpeUnitary, L, Cslib.Quantum.coe_onFirst]
  rw [hqpe, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  -- Step 1: (QFT ⊗ 1) applied to |0⟩ ⊗ v
  have hstep1 :
      (((Cslib.Quantum.qft L : Matrix (ZMod L) (ZMod L) ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L)) v).ofLp) =
      fun p : ZMod L × ι ↦ (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * v.ofLp p.2 := by
    rw [Cslib.Quantum.kronecker_mulVec_prodState]
    funext ⟨k, b⟩
    simp only [Matrix.one_mulVec]
    have hqft0 : ((Cslib.Quantum.qft L : Matrix (ZMod L) (ZMod L) ℂ) *ᵥ
        (Cslib.Quantum.ket (0 : ZMod L)).ofLp) k = (((Real.sqrt L)⁻¹ : ℝ) : ℂ) := by
      have hket : (Cslib.Quantum.ket (0 : ZMod L)).ofLp = Pi.single (0 : ZMod L) (1 : ℂ) := by
        ext x; simp [Cslib.Quantum.ket_apply, Pi.single_apply]
      rw [hket, Matrix.mulVec_single_one, Matrix.col_apply, Cslib.Quantum.qft_apply_eq_exp]
      simp [div_eq_mul_inv]
    rw [hqft0]
  rw [hstep1]
  -- Step 2: ctrlPowUnitary applied
  have hstep2 :
      ((ctrlPowUnitary U l : Matrix (ZMod L × ι) (ZMod L × ι) ℂ) *ᵥ
        fun p : ZMod L × ι ↦ (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * v.ofLp p.2) =
      fun p : ZMod L × ι ↦
        (((Real.sqrt L)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p.1.val : ℂ) * (φ : ℂ)) * v.ofLp p.2) := by
    funext ⟨k, b⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ctrlPowUnitary_apply]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      have hfactor : ∑ c : ι, ((U : Matrix ι ι ℂ) ^ k.val) b c *
            ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) * v.ofLp c) =
          (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * (((U : Matrix ι ι ℂ) ^ k.val) *ᵥ v.ofLp) b := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      rw [hfactor, unitary_pow_mulVec_of_eigen hv k.val]
      simp [Pi.smul_apply, smul_eq_mul]
    · intro k' _ hk'; simp [Ne.symm hk']
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hstep2]
  -- Step 3: (QFT† ⊗ 1) applied
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  have hsum_inner : ∀ k : ZMod L,
      ∑ b : ι, (star (Cslib.Quantum.qft L : Matrix (ZMod L) (ZMod L) ℂ) j k *
          if a = b then 1 else 0) *
        ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (φ : ℂ)) * v.ofLp b)) =
      star (Cslib.Quantum.qft L : Matrix (ZMod L) (ZMod L) ℂ) j k *
        ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (φ : ℂ)) * v.ofLp a)) := by
    intro k
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hsum_inner]
  rw [qpeAmp_eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hqft_star : star (Cslib.Quantum.qft L : Matrix (ZMod L) (ZMod L) ℂ) j k =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (L : ℂ)) *
        (((Real.sqrt L)⁻¹ : ℝ) : ℂ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Cslib.Quantum.qft_apply_eq_exp,
      star_div₀, Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal, div_eq_mul_inv]
    congr 1
    · congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    · push_cast; rfl
  rw [hqft_star]
  have hsq : (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * (((Real.sqrt L)⁻¹ : ℝ) : ℂ) = (L : ℂ)⁻¹ :=
    Cslib.Quantum.sqrt_inv_mul_sqrt_inv L
  calc (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (L : ℂ)) *
          (((Real.sqrt L)⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (φ : ℂ)) * v.ofLp a))
      = ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) * (((Real.sqrt L)⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (L : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (φ : ℂ))) * v.ofLp a := by
        ring
    _ = (L : ℂ)⁻¹ *
          (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (L : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (φ : ℂ))) * v.ofLp a := by
        rw [hsq]

/-- Expansion of `normalizedState x₀` in the orthonormal eigenbasis of `A`. -/
theorem normalizedState_eq_sum_eigenbasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) :
    normalizedState x₀ = ∑ i : ι, normalizedCoeff hA x₀ i • hA.eigenvectorBasis i := by
  have hx₀ : x₀ = ∑ i : ι, eigenCoeff hA x₀ i • hA.eigenvectorBasis i := by
    simpa [eigenCoeff_eq_repr] using (hA.eigenvectorBasis.sum_repr x₀).symm
  calc normalizedState x₀
      = ((‖x₀‖ : ℂ)⁻¹) • x₀ := normalizedState_eq x₀
    _ = ((‖x₀‖ : ℂ)⁻¹) • ∑ i : ι, eigenCoeff hA x₀ i • hA.eigenvectorBasis i :=
        congrArg (((‖x₀‖ : ℂ)⁻¹) • ·) hx₀
    _ = ∑ i : ι, normalizedCoeff hA x₀ i • hA.eigenvectorBasis i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [normalizedCoeff_eq_div, smul_smul, div_eq_inv_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- Right-linearity of `Cslib.Quantum.prodState` over finite linear combinations. -/
theorem prodState_sum_right {α κ : Type*} (ψ : EuclideanSpace ℂ α)
    (s : Finset κ) (c : κ → ℂ) (v : κ → EuclideanSpace ℂ ι) :
    Cslib.Quantum.prodState ψ (∑ i ∈ s, c i • v i) =
      ∑ i ∈ s, c i • Cslib.Quantum.prodState ψ (v i) := by
  apply PiLp.ext
  rintro ⟨j, a⟩
  simp only [Cslib.Quantum.prodState_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Eq. 3 (`eq:QPEform1`, Section 3.2.2):** exact output of the QPE stage on `|0⟩ ⊗ |x₀⟩` for a
Hermitian matrix `A`. -/
theorem qpeUnitary_apply_posDef {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (l : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ)
        (qpeUnitary ⟨posDefUnitary A, posDefUnitary_mem_unitaryGroup hA⟩ l : Matrix _ _ ℂ)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (normalizedState x₀)) =
      ∑ i : ι, normalizedCoeff hA x₀ i •
        Cslib.Quantum.prodState (qpePhaseState (2 ^ l) (posDefPhase hA i))
          (hA.eigenvectorBasis i) := by
  rw [normalizedState_eq_sum_eigenbasis hA x₀, prodState_sum_right, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  exact congrArg (normalizedCoeff hA x₀ i • ·)
    (qpeUnitary_apply_eigenstate ⟨posDefUnitary A, posDefUnitary_mem_unitaryGroup hA⟩ l
      (posDefUnitary_toEuclideanCLM_eigenvectorBasis hA i))

end QPECircuit

section QPEPropertiesAndTailBound

/-- Exact phase recovery: if `L * φ = d.val + m * L` for an integer `m`, then
`qpePhaseState L φ = ket d` (Section 3.2.2). -/
theorem qpePhaseState_exact {L : ℕ} [NeZero L] {φ : ℝ} {d : ZMod L}
    (hφ : ∃ m : ℤ, (L : ℝ) * φ = (d.val : ℝ) + (m : ℝ) * (L : ℝ)) :
    qpePhaseState L φ = Cslib.Quantum.ket d := by
  obtain ⟨m, hm⟩ := hφ
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hφ_eq : φ = (d.val : ℝ) / (L : ℝ) + (m : ℝ) := by
    field_simp [hLpos.ne']
    linarith
  apply PiLp.ext
  intro j
  rw [qpePhaseState_ofLp, qpeAmp_eq]
  have hterm : ∀ k : ZMod L,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (L : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (φ : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d.val : ℤ) - (j.val : ℤ)) / (L : ℂ)) ^
        k.val := by
    intro k
    rw [← Complex.exp_add, ← Complex.exp_nat_mul, hφ_eq]
    have hdiff :
        (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (L : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) *
            (((d.val : ℝ) / (L : ℝ) + (m : ℝ) : ℝ) : ℂ)) =
        (k.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((d.val : ℤ) - (j.val : ℤ)) / (L : ℂ)) +
          (((k.val : ℤ) * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hLc]
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hterm]
  have hsum_fin : (∑ k : ZMod L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d.val : ℤ) - (j.val : ℤ)) / (L : ℂ)) ^
        k.val) =
      ∑ k ∈ Finset.range L,
        Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * ((d.val : ℤ) - (j.val : ℤ)) / (L : ℂ)) ^ k := by
    let heq : Fin L ≃ ZMod L := ZMod.finEquiv L
    rw [← Equiv.sum_comp heq]
    have hval : ∀ i : Fin L, (heq i).val = i.val := by
      intro i
      cases L with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ n => rfl
    simp_rw [hval]
    exact Fin.sum_univ_eq_sum_range _ L
  rw [hsum_fin]
  set ζ : ℂ :=
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d.val : ℤ) - (j.val : ℤ)) / (L : ℂ))
  have hket : (Cslib.Quantum.ket d).ofLp j = if j = d then 1 else 0 := by
    simp [Cslib.Quantum.ket_apply]
  rw [hket]
  by_cases hjd : j = d
  · subst hjd
    have hζ : ζ = 1 := by simp [ζ]
    rw [hζ]
    simp [hLc]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hq' : (((d.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) = (q : ℂ) * (L : ℂ) := by
        have hmul := congrArg (fun x ↦ x * (L : ℂ)) hq
        simp only [div_mul_cancel₀ _ hLc] at hmul
        have hmul' : (2 * (Real.pi : ℂ) * Complex.I) * (((d.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((q : ℂ) * (L : ℂ)) := by
          push_cast
          linear_combination hmul
        exact mul_left_cancel₀ h2piI hmul'
      have hint : ((d.val : ℤ) - (j.val : ℤ)) = q * (L : ℤ) := by
        exact_mod_cast hq'
      have hdv : d.val < L := d.val_lt
      have hjv : j.val < L := j.val_lt
      have hq0 : q = 0 := by nlinarith
      rw [hq0, zero_mul] at hint
      have hvaleq : d.val = j.val := by omega
      exact hjd (ZMod.val_injective L hvaleq.symm)
    rw [geom_sum_eq hζ_ne]
    have hζL : ζ ^ L = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (L : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I * ((d.val : ℤ) - (j.val : ℤ)) / (L : ℂ)) =
          (((d.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hLc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hjd, hζL]

/-- For the largest eigenvalue `a_N = ‖A‖₂`, the QPE phase state is exact: `|φ̃_N⟩ = |0⟩^l`
(Section 3.2.2). -/
theorem qpePhaseState_top_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {i : ι} (hi : hA.eigenvalues i = spectralOpNorm A)
    (hAne : A ≠ 0) (l : ℕ) :
    qpePhaseState (2 ^ l) (posDefPhase hA i) = Cslib.Quantum.ket (0 : ZMod (2 ^ l)) := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  have hnorm : spectralOpNorm A ≠ 0 := (spectralOpNorm_pos_of_ne_zero hAne).ne'
  have hφ : posDefPhase hA i = 0 := by
    rw [posDefPhase_eq, hi, div_self hnorm, sub_self]
  rw [hφ]
  exact qpePhaseState_exact ⟨0, by simp⟩

/-- Unitary matrices preserve Euclidean norms of state vectors. -/
theorem norm_toEuclideanCLM_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix.unitaryGroup α ℂ) (ψ : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Matrix α α ℂ) ψ‖ = ‖ψ‖ := by
  have hinner : inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Matrix α α ℂ) ψ)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Matrix α α ℂ) ψ) = inner ℂ ψ ψ := by
    have hadj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Matrix α α ℂ)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (star (W : Matrix α α ℂ)) :=
      (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) (W : Matrix α α ℂ)).symm
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← map_mul, Unitary.coe_star_mul_self, map_one]
    rfl
  have hre := congrArg Complex.re hinner
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Matrix α α ℂ) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
    simp only [RCLike.ofReal_eq_complex_ofReal] at hre
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Matrix α α ℂ) ψ), norm_nonneg ψ]

/-- Parseval identity for QPE amplitudes: `∑_{j : ZMod (2 ^ l)} ‖qpeAmp (2 ^ l) φ j‖² = 1`. -/
theorem sum_norm_sq_qpeAmp (l : ℕ) (φ : ℝ) :
    ∑ j : ZMod (2 ^ l), ‖qpeAmp (2 ^ l) φ j‖ ^ 2 = 1 := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  let U : Matrix.unitaryGroup Unit ℂ :=
    ⟨Matrix.diagonal fun _ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ)), by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext a b
      cases a; cases b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.one_apply, ↓reduceIte, Finset.univ_unique, Finset.sum_singleton, Complex.star_def,
        ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I]
      have h0 : 2 * (Real.pi : ℂ) * -Complex.I * (φ : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]⟩
  have hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix Unit Unit ℂ) (Cslib.Quantum.ket ()) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ)) • Cslib.Quantum.ket () := by
    apply PiLp.ext
    intro a
    cases a
    simp [U, Cslib.Quantum.ket_apply]
  have happly := qpeUnitary_apply_eigenstate U l hv
  have hnorm1 : ‖Cslib.Quantum.prodState (qpePhaseState (2 ^ l) φ) (Cslib.Quantum.ket ())‖ = 1 := by
    rw [← happly, norm_toEuclideanCLM_unitary, Cslib.Quantum.norm_prodState,
      Cslib.Quantum.norm_ket, Cslib.Quantum.norm_ket, mul_one]
  rw [Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, mul_one] at hnorm1
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hnorm1
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa using hsq

/-- Exact geometric-series modulus for `qpeAmp`: when `θ = φ - j.val / L ∉ ℤ`,
`‖qpeAmp L φ j‖ = |sin(π L θ)| / (L |sin(π θ)|)`. -/
theorem norm_qpeAmp_eq_sin_div {L : ℕ} [NeZero L] (φ : ℝ) (j : ZMod L)
    (hθ : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((φ - (j.val : ℝ) / (L : ℝ) : ℝ) : ℂ)) ≠ 1) :
    ‖qpeAmp L φ j‖ =
      |Real.sin (Real.pi * (L : ℝ) * (φ - (j.val : ℝ) / (L : ℝ)))| /
        ((L : ℝ) * |Real.sin (Real.pi * (φ - (j.val : ℝ) / (L : ℝ)))|) := by
  set θ : ℝ := φ - (j.val : ℝ) / (L : ℝ)
  set ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hqpe_geom : qpeAmp L φ j = ((L : ℂ)⁻¹) * ((ω ^ L - 1) / (ω - 1)) := by
    rw [qpeAmp_eq]
    congr 1
    have hterm : ∀ k : ZMod L,
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (L : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (φ : ℂ)) = ω ^ k.val := by
      intro k
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      simp only [θ, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hLc]
      ring
    simp_rw [hterm]
    have hsum_fin : (∑ k : ZMod L, ω ^ k.val) = ∑ k ∈ Finset.range L, ω ^ k := by
      let heq : Fin L ≃ ZMod L := ZMod.finEquiv L
      rw [← Equiv.sum_comp heq]
      have hval : ∀ i : Fin L, (heq i).val = i.val := by
        intro i
        cases L with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ n => rfl
      simp_rw [hval]
      exact Fin.sum_univ_eq_sum_range _ L
    rw [hsum_fin, geom_sum_eq hθ]
  have hnorm_exp_sub_one : ∀ x : ℝ,
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1‖ =
        2 * |Real.sin (Real.pi * x)| := by
    intro x
    have hfac : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1 =
        Complex.exp ((Real.pi : ℂ) * Complex.I * (x : ℂ)) *
          (2 * Complex.I * (Real.sin (Real.pi * x) : ℂ)) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : 2 * Complex.I * ((Complex.exp (-↑(Real.pi * x) * Complex.I) -
            Complex.exp (↑(Real.pi * x) * Complex.I)) * Complex.I / 2) =
          Complex.exp (↑(Real.pi * x) * Complex.I) -
            Complex.exp (-↑(Real.pi * x) * Complex.I) := by
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [h1, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · have h0 : (Real.pi : ℂ) * Complex.I * (x : ℂ) + -↑(Real.pi * x) * Complex.I = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero]
    rw [hfac, norm_mul, norm_mul, norm_mul]
    have hunit : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (x : ℂ))‖ = 1 := by
      have harg : (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hωL : ω ^ L = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((L : ℝ) * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hqpe_geom, norm_mul, norm_inv, Complex.norm_natCast, norm_div, hωL,
    hnorm_exp_sub_one ((L : ℝ) * θ), hnorm_exp_sub_one θ]
  have hmul_assoc : Real.pi * ((L : ℝ) * θ) = Real.pi * (L : ℝ) * θ := by ring
  rw [hmul_assoc]
  field_simp [hLpos.ne']

/-- Pointwise upper bound on QPE amplitudes from the circular distance `r ∈ (0, 1/2]` to integers:
`‖qpeAmp L φ j‖ ≤ 1 / (2 L r)`. -/
theorem norm_qpeAmp_le_inv_two_mul {L : ℕ} [NeZero L] (φ : ℝ) (j : ZMod L)
    {r : ℝ} (hr0 : 0 < r) (hr : ∀ m : ℤ, r ≤ |φ - (j.val : ℝ) / (L : ℝ) - (m : ℝ)|) :
    ‖qpeAmp L φ j‖ ≤ 1 / (2 * (L : ℝ) * r) := by
  set θ : ℝ := φ - (j.val : ℝ) / (L : ℝ)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  let m₀ : ℤ := round θ
  set u : ℝ := |θ - (m₀ : ℝ)|
  have hu_le : u ≤ 1 / 2 := abs_sub_round θ
  have hr_le_u : r ≤ u := hr m₀
  have hu_pos : 0 < u := lt_of_lt_of_le hr0 hr_le_u
  have hsin_eq : |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * u) := by
    have hshift : Real.pi * θ = Real.pi * (θ - (m₀ : ℝ)) + (m₀ : ℝ) * Real.pi := by ring
    rw [hshift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow,
      one_mul]
    rcases le_or_gt 0 (θ - (m₀ : ℝ)) with hnn | hneg
    · have hu_eq : u = θ - (m₀ : ℝ) := abs_of_nonneg hnn
      rw [← hu_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]))]
    · have hu_eq : u = -(θ - (m₀ : ℝ)) := abs_of_neg hneg
      have harg : Real.pi * (θ - (m₀ : ℝ)) = -(Real.pi * u) := by rw [hu_eq]; ring
      rw [harg, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos]))]
  have hjordan : 2 * u ≤ Real.sin (Real.pi * u) := by
    have h := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith [Real.pi_pos])
    have hsimp : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [Real.pi_ne_zero]
    rwa [hsimp] at h
  have hsin_pos : 0 < |Real.sin (Real.pi * θ)| := by
    rw [hsin_eq]; linarith
  have hθ_ne : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm' : (θ : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hm)
    have hθm : θ = (m : ℝ) := by exact_mod_cast hm'
    have hcontr := hr m
    rw [hθm, sub_self, abs_zero] at hcontr
    linarith
  rw [norm_qpeAmp_eq_sin_div φ j hθ_ne]
  have hnum : |Real.sin (Real.pi * (L : ℝ) * θ)| ≤ 1 := Real.abs_sin_le_one _
  have hden : 2 * (L : ℝ) * r ≤ (L : ℝ) * |Real.sin (Real.pi * θ)| := by
    rw [hsin_eq]
    nlinarith
  calc |Real.sin (Real.pi * (L : ℝ) * θ)| / ((L : ℝ) * |Real.sin (Real.pi * θ)|)
      ≤ 1 / ((L : ℝ) * |Real.sin (Real.pi * θ)|) := by
        exact div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 1 / (2 * (L : ℝ) * r) := by
        exact one_div_le_one_div_of_le (by positivity) hden

/-- The QPE tail index set `{m : ZMod (2 ^ l) | m ∉ {d + j | -p ≤ j ≤ p}}` for `p : ℕ`
(Appendix C). -/
def qpeTailSet (l : ℕ) (d : ZMod (2 ^ l)) (p : ℕ) : Finset (ZMod (2 ^ l)) :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  Finset.univ.filter fun m : ZMod (2 ^ l) ↦
    ∀ j ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), m ≠ d + (j : ZMod (2 ^ l))

/-- Membership criterion for `qpeTailSet`. -/
theorem mem_qpeTailSet_iff {l : ℕ} {d m : ZMod (2 ^ l)} {p : ℕ} :
    m ∈ qpeTailSet l d p ↔ ∀ j : ℤ, |j| ≤ (p : ℤ) → m ≠ d + (j : ZMod (2 ^ l)) := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  simp only [qpeTailSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · intro h j hj
    exact h j (abs_le.mp hj)
  · intro h j hj
    exact h j (abs_le.mpr hj)

/-- Telescoping bound `∑_{r = p+1}^{M} 1 / (r - 1/2)² ≤ 1 / p` for `p ≥ 1`. -/
private theorem sum_inv_sq_half_le (p M : ℕ) (hp : 1 ≤ p) :
    ∑ r ∈ Finset.Icc (p + 1) M, (1 : ℝ) / (((r : ℝ) - 1 / 2) ^ 2) ≤ 1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hle : p + 1 ≤ M
  · calc ∑ r ∈ Finset.Icc (p + 1) M, (1 : ℝ) / (((r : ℝ) - 1 / 2) ^ 2)
        ≤ ∑ r ∈ Finset.Icc (p + 1) M, ((1 : ℝ) / ((r : ℝ) - 1) - 1 / (r : ℝ)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr1 : p + 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hr_gt : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
          have hsub_pos : 0 < (r : ℝ) - 1 := by linarith
          have hr_pos : 0 < (r : ℝ) := by linarith
          have hdiff : (1 : ℝ) / ((r : ℝ) - 1) - 1 / (r : ℝ) =
              1 / (((r : ℝ) - 1) * (r : ℝ)) := by
            field_simp [hsub_pos.ne', hr_pos.ne']
            ring
          rw [hdiff]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
      _ = 1 / (p : ℝ) - 1 / (M : ℝ) := by
          have htel : ∀ k : ℕ,
              ∑ r ∈ Finset.Icc (p + 1) (p + k), ((1 : ℝ) / ((r : ℝ) - 1) - 1 / (r : ℝ)) =
                1 / (p : ℝ) - 1 / ((p + k : ℕ) : ℝ) := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              have hsplit : Finset.Icc (p + 1) (p + (k + 1)) =
                  insert (p + k + 1) (Finset.Icc (p + 1) (p + k)) := by
                ext x
                simp only [Finset.mem_Icc, Finset.mem_insert]
                omega
              have hnotmem : p + k + 1 ∉ Finset.Icc (p + 1) (p + k) := by
                simp only [Finset.mem_Icc]; omega
              rw [hsplit, Finset.sum_insert hnotmem, ih]
              push_cast
              ring
          have hM : M = p + (M - p) := by omega
          conv_lhs => rw [hM]
          rw [htel (M - p), ← hM]
      _ ≤ 1 / (p : ℝ) := by
          have hMpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith
  · have hemp : Finset.Icc (p + 1) M = ∅ := Finset.Icc_eq_empty hle
    rw [hemp, Finset.sum_empty]
    positivity

/-- **QPE tail probability bound (Appendix C / Nielsen–Chuang p. 224):**
for `l ≥ 2` (`L = 2 ^ l`), `φ : ℝ`, `d = nearestPhaseIndex (2 ^ l) φ`, and `1 ≤ p`,
`∑_{m ∈ qpeTailSet l d p} ‖qpeAmp (2 ^ l) φ m‖² ≤ 1 / (2 p)`. -/
theorem qpe_tail_prob_le_inv_two_mul {l : ℕ} (hl : 2 ≤ l) (φ : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∑ m ∈ qpeTailSet l (nearestPhaseIndex (2 ^ l) φ) p,
        ‖qpeAmp (2 ^ l) φ m‖ ^ 2 ≤ 1 / (2 * (p : ℝ)) := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  set L : ℕ := 2 ^ l
  set H : ℕ := 2 ^ (l - 1)
  have hL_eq : L = 2 * H := by
    change 2 ^ l = 2 * 2 ^ (l - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hH_ge : 2 ≤ H := by
    have h1 : 1 ≤ l - 1 := by omega
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) h1)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by positivity)
  set d₀ : ℤ := round ((L : ℝ) * φ)
  set d : ZMod L := nearestPhaseIndex L φ
  have hd_eq : d = (d₀ : ZMod L) := nearestPhaseIndex_eq L φ
  have hδ : |(L : ℝ) * φ - (d₀ : ℝ)| ≤ 1 / 2 := abs_sub_round ((L : ℝ) * φ)
  let offs : Finset ℤ :=
    (Finset.Icc (-(H : ℤ) + 1) (H : ℤ)).filter fun j : ℤ ↦ (p : ℤ) < |j|
  let f : ℤ → ZMod L := fun j ↦ d + (j : ZMod L)
  have hfinj : Set.InjOn f (offs : Set ℤ) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    have h1 : -(H : ℤ) + 1 ≤ j₁ ∧ j₁ ≤ (H : ℤ) :=
      Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1
    have h2 : -(H : ℤ) + 1 ≤ j₂ ∧ j₂ ≤ (H : ℤ) :=
      Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1
    have hsub : ((j₁ - j₂ : ℤ) : ZMod L) = 0 := by
      have h' : (j₁ : ZMod L) = (j₂ : ZMod L) := add_left_cancel hEq
      simp [h']
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
    obtain ⟨q, hq⟩ := hsub
    have hLZ : (L : ℤ) = 2 * (H : ℤ) := by exact_mod_cast hL_eq
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  have hsub_set : qpeTailSet l d p ⊆ offs.image f := by
    intro m hm
    rw [mem_qpeTailSet_iff] at hm
    let k : ℕ := (m - d).val
    have hklt : k < L := (m - d).val_lt
    by_cases hk : k ≤ H
    · refine Finset.mem_image.mpr ⟨(k : ℤ), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        by_contra hle
        push Not at hle
        apply hm (k : ℤ) hle
        simp [k]
      · simp [f, k]
    · refine Finset.mem_image.mpr ⟨(k : ℤ) - (L : ℤ), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        by_contra hle
        push Not at hle
        apply hm ((k : ℤ) - (L : ℤ)) hle
        simp [k]
      · simp [f, k]
  have hterm_bound : ∀ j ∈ offs,
      ‖qpeAmp L φ (f j)‖ ^ 2 ≤ 1 / (4 * ((|j| : ℝ) - 1 / 2) ^ 2) := by
    intro j hj
    have hj_mem := Finset.mem_filter.mp hj
    have hj_icc := Finset.mem_Icc.mp hj_mem.1
    have hj_gt : (p : ℤ) < |j| := hj_mem.2
    have habs_ge : (2 : ℝ) ≤ (|j| : ℝ) := by
      exact_mod_cast (show (2 : ℤ) ≤ |j| by omega)
    have hsub_pos : 0 < (|j| : ℝ) - 1 / 2 := by linarith
    set r : ℝ := ((|j| : ℝ) - 1 / 2) / (L : ℝ)
    have hr_pos : 0 < r := div_pos hsub_pos hL_pos
    have hcirc : ∀ m : ℤ, r ≤ |φ - ((f j).val : ℝ) / (L : ℝ) - (m : ℝ)| := by
      intro m
      have hdvd : (L : ℤ) ∣ ((f j).val : ℤ) - (d₀ + j) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [f, hd_eq]
      obtain ⟨q, hq⟩ := hdvd
      have hval_eq : ((f j).val : ℝ) = (d₀ : ℝ) + (j : ℝ) + (L : ℝ) * (q : ℝ) := by
        have hq' : ((f j).val : ℤ) = d₀ + j + (L : ℤ) * q := by linarith
        exact_mod_cast hq'
      have hexpr : (L : ℝ) * (φ - ((f j).val : ℝ) / (L : ℝ) - (m : ℝ)) =
          ((L : ℝ) * φ - (d₀ : ℝ)) - ((j : ℝ) + (L : ℝ) * ((q + m : ℤ) : ℝ)) := by
        rw [hval_eq]
        push_cast
        field_simp [hL_pos.ne']
        ring
      have hdist_int : (|j| : ℝ) ≤ |(j : ℝ) + (L : ℝ) * ((q + m : ℤ) : ℝ)| := by
        have hLZ : (L : ℤ) = 2 * (H : ℤ) := by exact_mod_cast hL_eq
        have hint : |j| ≤ |j + (L : ℤ) * (q + m)| := by
          rcases lt_trichotomy (q + m) 0 with hneg | hzero | hpos
          · have h1 : q + m ≤ -1 := by omega
            have h2 : j + (L : ℤ) * (q + m) ≤ j - (L : ℤ) := by nlinarith
            have h3 : -(j + (L : ℤ) * (q + m)) ≥ (L : ℤ) - j := by linarith
            have h4 : |j| ≤ (L : ℤ) - j := by
              rcases le_or_gt 0 j with hj0 | hj0
              · rw [abs_of_nonneg hj0]; omega
              · rw [abs_of_neg hj0]; omega
            exact le_trans h4 (le_trans h3 (neg_le_abs _))
          · rw [hzero, mul_zero, add_zero]
          · have h1 : 1 ≤ q + m := by omega
            have h2 : j + (L : ℤ) ≤ j + (L : ℤ) * (q + m) := by nlinarith
            have h4 : |j| ≤ j + (L : ℤ) := by
              rcases le_or_gt 0 j with hj0 | hj0
              · rw [abs_of_nonneg hj0]; omega
              · rw [abs_of_neg hj0]; omega
            exact le_trans h4 (le_trans h2 (le_abs_self _))
        exact_mod_cast hint
      have htri : (|j| : ℝ) - 1 / 2 ≤
          |(L : ℝ) * (φ - ((f j).val : ℝ) / (L : ℝ) - (m : ℝ))| := by
        rw [hexpr]
        have hrev : |(j : ℝ) + (L : ℝ) * ((q + m : ℤ) : ℝ)| - |(L : ℝ) * φ - (d₀ : ℝ)| ≤
            |((L : ℝ) * φ - (d₀ : ℝ)) - ((j : ℝ) + (L : ℝ) * ((q + m : ℤ) : ℝ))| := by
          rw [abs_sub_comm ((L : ℝ) * φ - (d₀ : ℝ))]
          exact abs_sub_abs_le_abs_sub ((j : ℝ) + (L : ℝ) * ((q + m : ℤ) : ℝ))
            ((L : ℝ) * φ - (d₀ : ℝ))
        linarith
      rw [abs_mul, abs_of_pos hL_pos] at htri
      exact (div_le_iff₀' hL_pos).mpr htri
    have hamp := norm_qpeAmp_le_inv_two_mul φ (f j) hr_pos hcirc
    have h2Lr : 2 * (L : ℝ) * r = 2 * ((|j| : ℝ) - 1 / 2) := by
      simp only [r]
      field_simp [hL_pos.ne']
    rw [h2Lr] at hamp
    have hrhs_nn : 0 ≤ 1 / (2 * ((|j| : ℝ) - 1 / 2)) := by positivity
    have hsq := sq_le_sq' (by linarith [norm_nonneg (qpeAmp L φ (f j))]) hamp
    have hsimp : (1 / (2 * ((|j| : ℝ) - 1 / 2))) ^ 2 = 1 / (4 * ((|j| : ℝ) - 1 / 2) ^ 2) := by
      field_simp [hsub_pos.ne']
      ring
    rwa [hsimp] at hsq
  calc ∑ m ∈ qpeTailSet l d p, ‖qpeAmp L φ m‖ ^ 2
      ≤ ∑ m ∈ offs.image f, ‖qpeAmp L φ m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun _ _ _ ↦ sq_nonneg _
    _ = ∑ j ∈ offs, ‖qpeAmp L φ (f j)‖ ^ 2 := Finset.sum_image hfinj
    _ ≤ ∑ j ∈ offs, (1 : ℝ) / (4 * ((|j| : ℝ) - 1 / 2) ^ 2) :=
        Finset.sum_le_sum hterm_bound
    _ ≤ (1 / 4) * (∑ r ∈ Finset.Icc (p + 1) H, (1 : ℝ) / (((r : ℝ) - 1 / 2) ^ 2)) +
          (1 / 4) * (∑ r ∈ Finset.Icc (p + 1) H, (1 : ℝ) / (((r : ℝ) - 1 / 2) ^ 2)) := by
        let posPart := offs.filter fun j : ℤ ↦ 0 < j
        let negPart := offs.filter fun j : ℤ ↦ ¬(0 < j)
        have hsplit : ∑ j ∈ offs, (1 : ℝ) / (4 * ((|j| : ℝ) - 1 / 2) ^ 2) =
            (∑ j ∈ posPart, (1 : ℝ) / (4 * ((|j| : ℝ) - 1 / 2) ^ 2)) +
            (∑ j ∈ negPart, (1 : ℝ) / (4 * ((|j| : ℝ) - 1 / 2) ^ 2)) :=
          (Finset.sum_filter_add_sum_filter_not offs (fun j : ℤ ↦ 0 < j) _).symm
        rw [hsplit]
        refine add_le_add ?_ ?_
        · have hpos_sub : posPart ⊆ (Finset.Icc (p + 1) H).image (fun r : ℕ ↦ (r : ℤ)) := by
            intro j hj
            have h1 := Finset.mem_filter.mp hj
            have h2 := Finset.mem_filter.mp h1.1
            have h3 := Finset.mem_Icc.mp h2.1
            have hjpos : 0 < j := h1.2
            have hjabs : |j| = j := abs_of_pos hjpos
            have hjgt : (p : ℤ) < j := by linarith [h2.2]
            refine Finset.mem_image.mpr ⟨j.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩ <;> omega
          calc ∑ j ∈ posPart, (1 : ℝ) / (4 * ((|j| : ℝ) - 1 / 2) ^ 2)
              ≤ ∑ j ∈ (Finset.Icc (p + 1) H).image (fun r : ℕ ↦ (r : ℤ)),
                  (1 : ℝ) / (4 * ((|j| : ℝ) - 1 / 2) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hpos_sub fun _ _ _ ↦ by positivity
            _ = ∑ r ∈ Finset.Icc (p + 1) H, (1 : ℝ) / (4 * (((r : ℝ)) - 1 / 2) ^ 2) := by
                rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
            _ = (1 / 4) * ∑ r ∈ Finset.Icc (p + 1) H, (1 : ℝ) / (((r : ℝ) - 1 / 2) ^ 2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                have hr_ne : ((r : ℝ) - 1 / 2) ^ 2 ≠ 0 := by
                  have hne : (r : ℝ) ≠ 1 / 2 := by
                    intro h
                    have : (2 * r : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * r : ℝ) = 1)
                    omega
                  exact pow_ne_zero 2 (sub_ne_zero.mpr hne)
                field_simp [hr_ne]
        · have hneg_sub : negPart ⊆ (Finset.Icc (p + 1) H).image (fun r : ℕ ↦ -(r : ℤ)) := by
            intro j hj
            have h1 := Finset.mem_filter.mp hj
            have h2 := Finset.mem_filter.mp h1.1
            have h3 := Finset.mem_Icc.mp h2.1
            have hjnp : j ≤ 0 := not_lt.mp h1.2
            have hjabs : |j| = -j := abs_of_nonpos hjnp
            have hjgt : (p : ℤ) < -j := by linarith [h2.2]
            refine Finset.mem_image.mpr ⟨(-j).toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩ <;> omega
          calc ∑ j ∈ negPart, (1 : ℝ) / (4 * ((|j| : ℝ) - 1 / 2) ^ 2)
              ≤ ∑ j ∈ (Finset.Icc (p + 1) H).image (fun r : ℕ ↦ -(r : ℤ)),
                  (1 : ℝ) / (4 * ((|j| : ℝ) - 1 / 2) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hneg_sub fun _ _ _ ↦ by positivity
            _ = ∑ r ∈ Finset.Icc (p + 1) H, (1 : ℝ) / (4 * (((r : ℝ)) - 1 / 2) ^ 2) := by
                rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective (neg_injective h))]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
            _ = (1 / 4) * ∑ r ∈ Finset.Icc (p + 1) H, (1 : ℝ) / (((r : ℝ) - 1 / 2) ^ 2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                have hr_ne : ((r : ℝ) - 1 / 2) ^ 2 ≠ 0 := by
                  have hne : (r : ℝ) ≠ 1 / 2 := by
                    intro h
                    have : (2 * r : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * r : ℝ) = 1)
                    omega
                  exact pow_ne_zero 2 (sub_ne_zero.mpr hne)
                field_simp [hr_ne]
    _ ≤ (1 / 4) * (1 / (p : ℝ)) + (1 / 4) * (1 / (p : ℝ)) := by
        have htel := sum_inv_sq_half_le p H hp
        linarith
    _ = 1 / (2 * (p : ℝ)) := by ring

/-- Nielsen–Chuang `1 / (2 (p - 1))` tail bound form cited in Appendix C (line 496). -/
theorem qpe_tail_prob_le_inv_two_mul_sub_one {l : ℕ} (hl : 2 ≤ l) (φ : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    ∑ m ∈ qpeTailSet l (nearestPhaseIndex (2 ^ l) φ) p,
        ‖qpeAmp (2 ^ l) φ m‖ ^ 2 ≤ 1 / (2 * ((p : ℝ) - 1)) := by
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  calc ∑ m ∈ qpeTailSet l (nearestPhaseIndex (2 ^ l) φ) p, ‖qpeAmp (2 ^ l) φ m‖ ^ 2
      ≤ 1 / (2 * (p : ℝ)) := qpe_tail_prob_le_inv_two_mul hl φ hp1
    _ ≤ 1 / (2 * ((p : ℝ) - 1)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)

end QPEPropertiesAndTailBound

end Papers.arxiv_2111_05646

end
