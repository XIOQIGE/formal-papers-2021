module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu,
   "Quantum Identity-Based Encryption from the Learning with Errors Problem", arXiv:2109.15049,
   https://arxiv.org/abs/2109.15049. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.NoCloning
public import Papers.arxiv_2109_15049.ClassicIBE
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Identity-Based Encryption (`QIBE`), Correctness, and No-Cloning (Sections 3.1–3.3, 3.5)

This module formalizes:
1. **Section 3.1 (`main.tex:276–282`)**: **Definition 2** (`IsQIBE`) and the 16-type classification
   of `(KeyGen, Extract, Encrypt, Decrypt)` into classic vs. quantum processes (`card_ibeType = 16`,
   `card_isQIBE = 15`), placing the paper's scheme at `(classic, classic, quantum, quantum)`.
2. **Section 3.2 (`main.tex:311–347`)**: the four QIBE algorithms `qKeyGen`, `qExtract`,
   `qEncryptState` / `qEncrypt`, and the exact unentangling unitary `qDecryptUnitary` (Steps 1–10).
3. **Section 3.3 (`main.tex:349–357`)**: exact equality of Step 2 of `QDecrypt` with classic `b`
   (`qibe_step2_eq_classic_b`), exact unentangled recovery `|x⟩ ⊗ ψ` for arbitrary `n`-qubit
   superpositions `ψ` under the noise threshold (`qDecryptUnitary_qEncryptState_of_noise_lt`),
   concrete failure bound (`qibe_decrypt_failure_le`), and negligible decryption error in `λ`
   (`qibe_correctness`).
4. **Section 3.5 (`main.tex:443–446`)**: no-cloning of QIBE ciphertext states (both universally via
   `Cslib.Quantum.not_exists_matrix_clone` / `not_exists_matrix_clone_apparatus` and restricted to
   the fixed-`x` QIBE ciphertext subspace via
   `Cslib.Quantum.inner_eq_zero_or_exists_smul_of_unitary_clone_apparatus`).
5. **Measurement & Sharpness**: exact computational-basis uniformity of `qEncryptState P x ψ` under
   uniform `x` (`qEncrypt_computational_measurement_uniform`, used in Game 5 of Theorem 2), together
   with a constructive projective Fourier distinguisher (`qEncrypt_fourier_distinguisher_advantage`)
   achieving advantage `1 / q` against `|0^n⟩` vs. `|+⟩ ⊗ |0^{n-1}⟩` for every `x`, proving that
   Theorem 2's classical-adversary restriction is sharp.

## Main definitions

* `Papers.arxiv_2109_15049.ProcessKind`, `Papers.arxiv_2109_15049.IBEType`,
  `Papers.arxiv_2109_15049.IsQIBE`: **Definition 2** (`main.tex:279–281`).
* `Papers.arxiv_2109_15049.qKeyGen`, `Papers.arxiv_2109_15049.qExtract`,
  `Papers.arxiv_2109_15049.qEncryptState`, `Papers.arxiv_2109_15049.qEncrypt`,
  `Papers.arxiv_2109_15049.qDecryptPerm`, `Papers.arxiv_2109_15049.qDecryptUnitary`:
  the four QIBE algorithms (`Section 3.2`, `main.tex:313–347`).
* `Papers.arxiv_2109_15049.fourierCoord0AcceptProb`: projective measurement on coordinate `0` in
  the uniform Fourier basis.

## Main results

* `Papers.arxiv_2109_15049.card_ibeType`, `Papers.arxiv_2109_15049.card_isQIBE`:
  `16` total `(KeyGen, Extract, Encrypt, Decrypt)` types and `15` QIBE types.
* `Papers.arxiv_2109_15049.qDecryptUnitary_qEncryptState_of_noise_lt`: exact unentangled
  superposition decryption `qDecryptUnitary (qEncryptState x ψ ⊗ |0^n⟩) = |x⟩ ⊗ ψ`.
* `Papers.arxiv_2109_15049.qibe_correctness`: negligible QIBE decryption failure probability
  over arbitrary `n`-qubit quantum messages (`Section 3.3`, `main.tex:349–357`).
* `Papers.arxiv_2109_15049.qibe_no_cloning_ciphertext_subspace`,
  `Papers.arxiv_2109_15049.qibe_no_cloning_universal_apparatus`: no-cloning of QIBE ciphertexts
  (`Section 3.5`, `main.tex:443–446`).
* `Papers.arxiv_2109_15049.qEncrypt_computational_measurement_uniform`: exact computational-basis
  uniformity of `qEncryptState P x ψ` under uniform `x` for every unit `ψ`.
* `Papers.arxiv_2109_15049.qEncrypt_fourier_distinguisher_advantage`: `1 / q` quantum Fourier
  distinguishing advantage for every `x`.
-/

public section

namespace Papers.arxiv_2109_15049

open Cslib.Crypto Cslib.Probability Cslib.Quantum Filter Matrix Real
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

/-! ### Section 3.1: Definition 2 and 16-Type QIBE Classification (`main.tex:276–282`) -/

/-- Whether an algorithm in an IBE quadruple is a classic or quantum process (`Section 3.1`). -/
inductive ProcessKind
  | classic
  | quantum
  deriving DecidableEq, Repr

/-- `ProcessKind` is equivalent to `Bool` (`false ↦ classic`, `true ↦ quantum`). -/
def processKindEquivBool : ProcessKind ≃ Bool where
  toFun
    | .classic => false
    | .quantum => true
  invFun
    | false => .classic
    | true => .quantum
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

instance : Fintype ProcessKind :=
  Fintype.ofEquiv Bool processKindEquivBool.symm

/-- Classification quadruple `(KeyGen, Extract, Encrypt, Decrypt)` of an IBE scheme into classic
and quantum processes (`Section 3.1`, `main.tex:279–281`). -/
@[ext]
structure IBEType where
  /-- Process kind of `KeyGen`. -/
  keyGen : ProcessKind
  /-- Process kind of `Extract`. -/
  extract : ProcessKind
  /-- Process kind of `Encrypt`. -/
  encrypt : ProcessKind
  /-- Process kind of `Decrypt`. -/
  decrypt : ProcessKind
  deriving DecidableEq, Repr

/-- `IBEType` is equivalent to `ProcessKind × ProcessKind × ProcessKind × ProcessKind`. -/
def ibeTypeEquivProd : IBEType ≃ ProcessKind × ProcessKind × ProcessKind × ProcessKind where
  toFun t := (t.keyGen, t.extract, t.encrypt, t.decrypt)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

instance : Fintype IBEType :=
  Fintype.ofEquiv _ ibeTypeEquivProd.symm

/-- **Definition 2 (`Section 3.1`, `main.tex:279–280`)**: an IBE scheme is a quantum IBE (QIBE)
scheme if one or more of `(KeyGen, Extract, Encrypt, Decrypt)` are quantum processes. -/
@[expose] def IsQIBE (t : IBEType) : Prop :=
  t.keyGen = .quantum ∨ t.extract = .quantum ∨ t.encrypt = .quantum ∨ t.decrypt = .quantum

instance (t : IBEType) : Decidable (IsQIBE t) :=
  inferInstanceAs
    (Decidable
      (t.keyGen = .quantum ∨ t.extract = .quantum ∨ t.encrypt = .quantum ∨ t.decrypt = .quantum))

/-- The paper's QIBE scheme has classic `KeyGen`/`Extract` and quantum `Encrypt`/`Decrypt`
(`Section 3.2`, `main.tex:313`). -/
def ourQIBEType : IBEType :=
  ⟨.classic, .classic, .quantum, .quantum⟩

/-- The paper's scheme is a QIBE scheme according to Definition 2. -/
theorem isQIBE_ourQIBEType : IsQIBE ourQIBEType :=
  Or.inr (Or.inr (Or.inl rfl))

/-- There are `16` total `(KeyGen, Extract, Encrypt, Decrypt)` process-type combinations
(`Section 3.1`, `main.tex:281`). -/
theorem card_ibeType : Fintype.card IBEType = 16 := by
  have hk : Fintype.card ProcessKind = 2 := by
    rw [Fintype.card_congr processKindEquivBool, Fintype.card_bool]
  rw [Fintype.card_congr ibeTypeEquivProd]
  simp [hk]

/-- Exactly `15` of the `16` IBE types satisfy Definition 2 (`IsQIBE`), leaving only the single
all-classic tuple `(classic, classic, classic, classic)`. -/
theorem card_isQIBE : (Finset.univ.filter fun t : IBEType => IsQIBE t).card = 15 := by
  have hcompl : (Finset.univ.filter fun t : IBEType => ¬ IsQIBE t) =
      {⟨.classic, .classic, .classic, .classic⟩} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, IsQIBE, not_or]
    cases t with
    | mk a b c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> simp
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset IBEType))
    (p := fun t => IsQIBE t)
  rw [hcompl, Finset.card_singleton, Finset.card_univ, card_ibeType] at hsum
  omega

/-! ### Section 3.2: QIBE Algorithms (`QKeyGen`, `QExtract`, `QEncrypt`, `QDecrypt`) -/

/-- `QKeyGen` (`Section 3.2`, `main.tex:314`): identical classic `TrapGen` key generation. -/
noncomputable abbrev qKeyGen (P : GPVParams) :
    PMF (Matrix (Fin P.n) (Fin P.m) (ZMod P.q) × Matrix (Fin P.m) (Fin P.m) ℤ) :=
  gpvKeyGen P

/-- `QExtract` (`Section 3.2`, `main.tex:315`): identical classic `SampleD` key extraction. -/
noncomputable abbrev qExtract (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (T : Matrix (Fin P.m) (Fin P.m) ℤ) (hB : IsLatticeBasis A T)
    (hsurj : ∀ u : Fin P.n → ZMod P.q, (qArySyndromeCoset A u).Nonempty)
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) :
    PMF (Matrix (Fin P.m) (Fin P.n) ℤ) :=
  gpvExtract P A T hB hsurj U

/-- Codeword map `m ↦ (x + ⌊q / 2⌋ · m) mod q` used by `QEncrypt` (`main.tex:323`). -/
def qEncryptCodeword (P : GPVParams) (x : Fin P.n → ZMod P.q) (m : Fin P.n → Bool) :
    Fin P.n → ZMod P.q :=
  fun i => x i + if m i then ((P.q / 2 : ℕ) : ZMod P.q) else 0

/-- For `q ≥ 5`, `⌊q / 2⌋ ≠ 0 (mod q)`. -/
theorem half_mod_ne_zero (P : GPVParams) : ((P.q / 2 : ℕ) : ZMod P.q) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  have hlt : P.q / 2 < P.q := by have := P.hq; omega
  have hpos : 0 < P.q / 2 := by have := P.hq; omega
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
  omega

/-- The ciphertext codeword map `m ↦ (x + ⌊q / 2⌋ · m) mod q` is injective for every `x`. -/
theorem qEncryptCodeword_injective (P : GPVParams) (x : Fin P.n → ZMod P.q) :
    Function.Injective (qEncryptCodeword P x) := by
  intro m₁ m₂ h
  funext i
  have hi := congrFun h i
  dsimp [qEncryptCodeword] at hi
  have hdiff : (if m₁ i then ((P.q / 2 : ℕ) : ZMod P.q) else 0) =
      (if m₂ i then ((P.q / 2 : ℕ) : ZMod P.q) else 0) :=
    add_left_cancel hi
  cases hm1 : m₁ i <;> cases hm2 : m₂ i
  · rfl
  · simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte] at hdiff
    exact absurd hdiff.symm (half_mod_ne_zero P)
  · simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte] at hdiff
    exact absurd hdiff (half_mod_ne_zero P)
  · rfl

/-- Helper: inner product of two computational-basis kets. -/
private theorem inner_ket_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    inner ℂ (ket a) (ket b) = if a = b then 1 else 0 := by
  rw [ket, EuclideanSpace.inner_single_left]
  simp

/-- `QEncrypt` quantum state encoder (`Section 3.2`, Steps 1–3, `main.tex:318–323`):
maps an `n`-qubit quantum plaintext `∑_m α_m |m⟩` to the unentangled ciphertext state
`∑_m α_m |(x + ⌊q / 2⌋ · m) mod q⟩` as a `ℂ`-linear isometry. -/
noncomputable def qEncryptState (P : GPVParams) (x : Fin P.n → ZMod P.q) :
    Qubits P.n →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin P.n → ZMod P.q) where
  toFun ψ := ∑ m : Fin P.n → Bool, ψ.ofLp m • ket (qEncryptCodeword P x m)
  map_add' ψ φ := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]
  norm_map' ψ := by
    have hinner :
        inner ℂ (∑ m : Fin P.n → Bool, ψ.ofLp m • ket (qEncryptCodeword P x m))
          (∑ m : Fin P.n → Bool, ψ.ofLp m • ket (qEncryptCodeword P x m)) =
        inner ℂ ψ ψ := by
      rw [sum_inner]
      have hterm : ∀ m : Fin P.n → Bool,
          inner ℂ (ψ.ofLp m • ket (qEncryptCodeword P x m))
            (∑ m' : Fin P.n → Bool, ψ.ofLp m' • ket (qEncryptCodeword P x m')) =
          star (ψ.ofLp m) * ψ.ofLp m := by
        intro m
        rw [inner_sum, Finset.sum_eq_single m]
        · rw [inner_smul_left, inner_smul_right, inner_ket_ket]
          simp [mul_comm]
        · intro m' _ hne
          rw [inner_smul_left, inner_smul_right, inner_ket_ket]
          have hcw : qEncryptCodeword P x m ≠ qEncryptCodeword P x m' :=
            fun h => hne (qEncryptCodeword_injective P x h).symm
          simp [hcw]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      simp_rw [hterm]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun m _ => by simp [mul_comm]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    have hsq : ‖∑ m : Fin P.n → Bool, ψ.ofLp m • ket (qEncryptCodeword P x m)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      exact_mod_cast hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit superposition expansion of `qEncryptState`. -/
theorem qEncryptState_eq_sum (P : GPVParams) (x : Fin P.n → ZMod P.q) (ψ : Qubits P.n) :
    qEncryptState P x ψ = ∑ m : Fin P.n → Bool, ψ.ofLp m • ket (qEncryptCodeword P x m) := by
  rfl

/-- `qEncryptState` maps computational basis states `|m⟩` to `|(x + ⌊q / 2⌋ · m) mod q⟩`. -/
theorem qEncryptState_ket (P : GPVParams) (x : Fin P.n → ZMod P.q) (m : Fin P.n → Bool) :
    qEncryptState P x (ket m) = ket (qEncryptCodeword P x m) := by
  rw [qEncryptState_eq_sum, Finset.sum_eq_single m]
  · simp
  · intro m' _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- `qEncryptState` preserves norms (`‖qEncryptState P x ψ‖ = ‖ψ‖`). -/
theorem norm_qEncryptState (P : GPVParams) (x : Fin P.n → ZMod P.q) (ψ : Qubits P.n) :
    ‖qEncryptState P x ψ‖ = ‖ψ‖ :=
  (qEncryptState P x).norm_map ψ

/-- Coordinate formula for `qEncryptState`: at `y`, its amplitude is `ψ_m` if `y = x + ⌊q/2⌋ m`
and `0` if `y` is outside the codeword image. -/
theorem qEncryptState_apply (P : GPVParams) (x : Fin P.n → ZMod P.q) (ψ : Qubits P.n)
    (y : Fin P.n → ZMod P.q) :
    (qEncryptState P x ψ).ofLp y =
      ∑ m : Fin P.n → Bool, if y = qEncryptCodeword P x m then ψ.ofLp m else 0 := by
  rw [qEncryptState_eq_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [ket_apply]

/-- Randomized `QEncrypt` algorithm (`Section 3.2`, `main.tex:317–324`):
samples `s ← ZMod q ^ n`, `e0 ← D_{ℤ^n, σ}`, `e ← D_{ℤ^m, σ}`, sets
`x = Uᵀ s + e0 mod q` and `c1 = Aᵀ s + e mod q`, and outputs `(c1, qEncryptState P x ψ)`. -/
noncomputable def qEncrypt (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (ψ : Qubits P.n) :
    PMF ((Fin P.m → ZMod P.q) × EuclideanSpace ℂ (Fin P.n → ZMod P.q)) :=
  (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
    (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
      (discreteGaussianVec P.m P.hσ_pos).map fun e =>
        (fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q),
         qEncryptState P (fun i => (Uᵀ *ᵥ s) i + (e0 i : ZMod P.q)) ψ)

/-- Steps 1–7 of `QDecrypt` (`main.tex:327–338`) as a self-inverse permutation on the joint
register `(c0, b)`: computes `gpvDecrypt P R (c0, c1)` into the second register via XOR while
uncomputing the first register back to `c0`. -/
def qDecryptStep1to7 (P : GPVParams) (R : Matrix (Fin P.m) (Fin P.n) ℤ)
    (c1 : Fin P.m → ZMod P.q) :
    Equiv.Perm ((Fin P.n → ZMod P.q) × (Fin P.n → Bool)) where
  toFun p := (p.1, fun i => xor (p.2 i) (gpvDecrypt P R (p.1, c1) i))
  invFun p := (p.1, fun i => xor (p.2 i) (gpvDecrypt P R (p.1, c1) i))
  left_inv p := by
    ext i
    · rfl
    · simp
  right_inv p := by
    ext i
    · rfl
    · simp

/-- Steps 8–10 of `QDecrypt` (`main.tex:339–345`) as a permutation on `(c0, b)`:
subtracts `⌊q / 2⌋ · b` modulo `q` from the first register to unentangle `|x⟩` from `|m⟩`. -/
def qDecryptStep8to10 (P : GPVParams) :
    Equiv.Perm ((Fin P.n → ZMod P.q) × (Fin P.n → Bool)) where
  toFun p := (fun i => p.1 i - if p.2 i then ((P.q / 2 : ℕ) : ZMod P.q) else 0, p.2)
  invFun p := (fun i => p.1 i + if p.2 i then ((P.q / 2 : ℕ) : ZMod P.q) else 0, p.2)
  left_inv p := by
    ext i
    · simp
    · rfl
  right_inv p := by
    ext i
    · simp
    · rfl

/-- Complete 10-step `QDecrypt` basis permutation (`Section 3.2`, `main.tex:326–346`). -/
def qDecryptPerm (P : GPVParams) (R : Matrix (Fin P.m) (Fin P.n) ℤ)
    (c1 : Fin P.m → ZMod P.q) :
    Equiv.Perm ((Fin P.n → ZMod P.q) × (Fin P.n → Bool)) :=
  (qDecryptStep1to7 P R c1).trans (qDecryptStep8to10 P)

/-- Complete 10-step `QDecrypt` unitary operator on the joint ciphertext-and-ancilla space
`ℂ^{(ZMod q)^n × {0,1}^n}` (`Section 3.2`, `main.tex:326–346`). -/
noncomputable def qDecryptUnitary (P : GPVParams) (R : Matrix (Fin P.m) (Fin P.n) ℤ)
    (c1 : Fin P.m → ZMod P.q) :
    EuclideanSpace ℂ ((Fin P.n → ZMod P.q) × (Fin P.n → Bool)) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ ((Fin P.n → ZMod P.q) × (Fin P.n → Bool)) where
  toFun Ψ := WithLp.toLp 2 fun p => Ψ.ofLp ((qDecryptPerm P R c1).symm p)
  invFun Ψ := WithLp.toLp 2 fun p => Ψ.ofLp (qDecryptPerm P R c1 p)
  left_inv Ψ := by ext p; simp
  right_inv Ψ := by ext p; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' Ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p => Ψ.ofLp ((qDecryptPerm P R c1).symm p))‖ ^ 2 =
        ‖Ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp (qDecryptPerm P R c1).symm fun p => ‖Ψ.ofLp p‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `qDecryptUnitary` acts on computational basis states by `qDecryptPerm`. -/
theorem qDecryptUnitary_ket (P : GPVParams) (R : Matrix (Fin P.m) (Fin P.n) ℤ)
    (c1 : Fin P.m → ZMod P.q) (p : (Fin P.n → ZMod P.q) × (Fin P.n → Bool)) :
    qDecryptUnitary P R c1 (ket p) = ket (qDecryptPerm P R c1 p) := by
  ext p'
  change (ket p).ofLp ((qDecryptPerm P R c1).symm p') = (ket (qDecryptPerm P R c1 p)).ofLp p'
  simp only [ket_apply, Equiv.symm_apply_eq]

/-! ### Section 3.3: QIBE Correctness (`main.tex:349–357`) -/

/-- **Section 3.3 equation (`main.tex:353–356`)**: Step 2 of `QDecrypt` computes the exact same
residue `((c0 - y) mod q) - ⌊q / 2⌋` as `b` in classic `Decrypt` of Theorem 1. -/
theorem qibe_step2_eq_classic_b (P : GPVParams) (x y : Fin P.n → ZMod P.q)
    (m : Fin P.n → Bool) (i : Fin P.n) :
    (((qEncryptCodeword P x m i - y i).val : ℤ) - ((P.q / 2 : ℕ) : ℤ)) =
      (((x i + (if m i then ((P.q / 2 : ℕ) : ZMod P.q) else 0) - y i).val : ℤ) -
        ((P.q / 2 : ℕ) : ℤ)) := by
  unfold qEncryptCodeword
  rfl

/-- **Exact unentangled superposition decryption (`Section 3.2–3.3`, `main.tex:326–357`)**:
whenever `A * R ≡ U (mod q)` and `|e0_i - (Rᵀ e)_i| < ⌊q / 4⌋` for all `i : Fin n`, applying
`qDecryptUnitary` to `qEncryptState P x ψ ⊗ |0^n⟩` outputs `|x⟩ ⊗ ψ` **completely unentangled**
for every `n`-qubit quantum plaintext `ψ : Qubits P.n`. -/
theorem qDecryptUnitary_qEncryptState_of_noise_lt (P : GPVParams)
    {A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)}
    {U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)}
    {R : Matrix (Fin P.m) (Fin P.n) ℤ}
    (hAR : A * R.map (Int.cast : ℤ → ZMod P.q) = U)
    (s : Fin P.n → ZMod P.q) (e0 : Fin P.n → ℤ) (e : Fin P.m → ℤ)
    (hnoise : ∀ i : Fin P.n, Int.natAbs (e0 i - (Rᵀ *ᵥ e) i) < P.q / 4)
    (ψ : Qubits P.n) :
    let x : Fin P.n → ZMod P.q := fun i => (Uᵀ *ᵥ s) i + (e0 i : ZMod P.q)
    let c1 : Fin P.m → ZMod P.q := fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q)
    qDecryptUnitary P R c1
      (prodState (qEncryptState P x ψ) (ket (fun _ : Fin P.n => false))) =
      prodState (ket x) ψ := by
  intro x c1
  have hprod_sum :
      prodState (qEncryptState P x ψ) (ket (fun _ : Fin P.n => false)) =
        ∑ m : Fin P.n → Bool,
          ψ.ofLp m • ket (qEncryptCodeword P x m, (fun _ : Fin P.n => false)) := by
    ext ⟨c0, b⟩
    rw [prodState_apply, qEncryptState_eq_sum, WithLp.ofLp_sum, WithLp.ofLp_sum,
      Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Prod.mk.injEq]
    by_cases hc : c0 = qEncryptCodeword P x m <;>
      by_cases hb : b = (fun _ : Fin P.n => false) <;>
      simp [hc, hb]
  rw [hprod_sum, map_sum]
  have hterm : ∀ m : Fin P.n → Bool,
      qDecryptUnitary P R c1
        (ψ.ofLp m • ket (qEncryptCodeword P x m, (fun _ : Fin P.n => false))) =
        ψ.ofLp m • prodState (ket x) (ket m) := by
    intro m
    rw [map_smul, qDecryptUnitary_ket, prodState_ket]
    congr 1
    have hdec : gpvDecrypt P R (qEncryptCodeword P x m, c1) = m := by
      have hpair : (qEncryptCodeword P x m, c1) = gpvEncryptDet P A U m s e0 e := by
        rw [gpvEncryptDet_eq]
        rfl
      rw [hpair]
      exact gpvDecrypt_eq_of_noise_lt P hAR m s e0 e hnoise
    have hperm : qDecryptPerm P R c1 (qEncryptCodeword P x m, fun _ : Fin P.n => false) =
        (x, m) := by
      dsimp [qDecryptPerm, qDecryptStep1to7, qDecryptStep8to10]
      rw [hdec]
      ext i
      · simp [qEncryptCodeword]
      · simp
    rw [hperm]
  simp_rw [hterm]
  ext ⟨c0, b⟩
  rw [WithLp.ofLp_sum, Finset.sum_apply, prodState_apply]
  rw [Finset.sum_eq_single b]
  · simp [ket_apply, mul_comm]
  · intro m _ hne
    simp [ket_apply, Ne.symm hne]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Probability that `QDecrypt` fails to recover `|x⟩ ⊗ ψ` cleanly for an `n`-qubit quantum state
`ψ`, measured over fresh `(R ← QExtract, s, e0, e)` (`Section 3.3`, `main.tex:349–357`). -/
noncomputable def qibeDecryptFailureProb (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (T : Matrix (Fin P.m) (Fin P.m) ℤ) (hB : IsLatticeBasis A T)
    (hsurj : ∀ u : Fin P.n → ZMod P.q, (qArySyndromeCoset A u).Nonempty)
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (ψ : Qubits P.n) : ℝ :=
  (((qExtract P A T hB hsurj U).bind fun R =>
    (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
      (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
        (discreteGaussianVec P.m P.hσ_pos).map fun e =>
          let x : Fin P.n → ZMod P.q := fun i => (Uᵀ *ᵥ s) i + (e0 i : ZMod P.q)
          let c1 : Fin P.m → ZMod P.q := fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q)
          qDecryptUnitary P R c1
            (prodState (qEncryptState P x ψ) (ket (fun _ : Fin P.n => false))) =
            prodState (ket x) ψ).toOuterMeasure {ok | ¬ ok}).toReal

/-- **Concrete non-asymptotic QIBE decryption failure bound (`Section 3.3`, `main.tex:349–357`)**:
for any valid `(A, T)` with `gramSchmidtNorm T ≤ P.σ`, any `U`, any `n`-qubit superposition `ψ`,
and any `t ≥ 0` with `t * σ + t² * σ² * m < ⌊q / 4⌋`, QIBE decryption fails with probability at
most `3 * (n + m + n * m) * exp(-π * t² / 2)`. -/
theorem qibe_decrypt_failure_le (P : GPVParams)
    {A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)}
    {T : Matrix (Fin P.m) (Fin P.m) ℤ} (hB : IsLatticeBasis A T)
    (hsurj : ∀ u : Fin P.n → ZMod P.q, (qArySyndromeCoset A u).Nonempty)
    (hgs : gramSchmidtNorm T ≤ P.σ)
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (ψ : Qubits P.n)
    {t : ℝ} (ht : 0 ≤ t)
    (hmargin : t * P.σ + t ^ 2 * P.σ ^ 2 * (P.m : ℝ) < ((P.q / 4 : ℕ) : ℝ)) :
    qibeDecryptFailureProb P A T hB hsurj U ψ ≤
      3 * ((P.n + P.m + P.n * P.m : ℕ) : ℝ) * Real.exp (-π * t ^ 2 / 2) :=
  gpv_event_failure_le P hB hsurj hgs U
    (fun R s e0 e =>
      let x : Fin P.n → ZMod P.q := fun i => (Uᵀ *ᵥ s) i + (e0 i : ZMod P.q)
      let c1 : Fin P.m → ZMod P.q := fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q)
      qDecryptUnitary P R c1
        (prodState (qEncryptState P x ψ) (ket (fun _ : Fin P.n => false))) =
        prodState (ket x) ψ)
    (fun _ s e0 e hAR hnoise =>
      qDecryptUnitary_qEncryptState_of_noise_lt P hAR s e0 e hnoise ψ)
    ht hmargin

/-- **Section 3.3 QIBE correctness (`main.tex:349–357`)**: for any security-parameter family
`P : ℕ → GPVParams` with polynomially bounded `n, m` and eventually valid noise margin
`√λ * σ + λ * σ² * m < ⌊q / 4⌋`, `QDecrypt` recovers `|x⟩ ⊗ ψ` cleanly for every `n`-qubit quantum
superposition `ψ` with probability `1 - negl(λ)`. -/
theorem qibe_correctness (P : ℕ → GPVParams)
    (hn_poly : Cslib.PolynomiallyBounded fun l => (P l).n)
    (hm_poly : Cslib.PolynomiallyBounded fun l => (P l).m)
    (hmargin : ∀ᶠ (l : ℕ) in atTop,
      Real.sqrt l * (P l).σ + (l : ℝ) * (P l).σ ^ 2 * ((P l).m : ℝ) < (((P l).q / 4 : ℕ) : ℝ)) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ l : ℕ, ∀ p (hp : p ∈ (qKeyGen (P l)).support),
        ∀ (U : Matrix (Fin (P l).n) (Fin (P l).n) (ZMod (P l).q)) (ψ : Qubits (P l).n),
          qibeDecryptFailureProb (P l) p.1 p.2
            (gpvKeyGen_support_isLatticeBasis hp)
            (gpvKeyGen_support_surjective hp) U ψ ≤ (ε l : ℝ) := by
  classical
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hmargin
  let ratio : ℝ≥0 := ⟨Real.exp (-π / 2), (Real.exp_pos _).le⟩
  have hratio_lt : ratio < 1 := by
    change Real.exp (-π / 2) < 1
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  let polyFactor : ℕ → ℕ := fun l => 3 * ((P l).n + (P l).m + (P l).n * (P l).m)
  have hpoly : Cslib.PolynomiallyBounded polyFactor := by
    obtain ⟨cn, dn, hcn⟩ := Cslib.polynomiallyBounded_iff_le.mp hn_poly
    obtain ⟨cm, dm, hcm⟩ := Cslib.polynomiallyBounded_iff_le.mp hm_poly
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨3 * (cn + cm + cn * cm), dn + dm, fun l => ?_⟩
    have h1 : (P l).n ≤ cn * (l + 1) ^ (dn + dm) := by
      calc (P l).n ≤ cn * (l + 1) ^ dn := hcn l
        _ ≤ cn * (l + 1) ^ (dn + dm) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos l) (Nat.le_add_right dn dm))
    have h2 : (P l).m ≤ cm * (l + 1) ^ (dn + dm) := by
      calc (P l).m ≤ cm * (l + 1) ^ dm := hcm l
        _ ≤ cm * (l + 1) ^ (dn + dm) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos l) (Nat.le_add_left dm dn))
    have h3 : (P l).n * (P l).m ≤ (cn * cm) * (l + 1) ^ (dn + dm) := by
      calc (P l).n * (P l).m
          ≤ (cn * (l + 1) ^ dn) * (cm * (l + 1) ^ dm) := Nat.mul_le_mul (hcn l) (hcm l)
        _ = (cn * cm) * (l + 1) ^ (dn + dm) := by rw [pow_add]; ring
    dsimp [polyFactor]
    calc 3 * ((P l).n + (P l).m + (P l).n * (P l).m)
        ≤ 3 * (cn * (l + 1) ^ (dn + dm) + cm * (l + 1) ^ (dn + dm) +
            (cn * cm) * (l + 1) ^ (dn + dm)) := by omega
      _ = 3 * (cn + cm + cn * cm) * (l + 1) ^ (dn + dm) := by ring
  let εTail : ℕ → ℝ≥0 := fun l => (polyFactor l : ℝ≥0) * ratio ^ l
  have hεTail_neg : Negligible εTail :=
    (negligible_geometric hratio_lt).polynomiallyBounded_mul hpoly
  let ε : ℕ → ℝ≥0 := fun l => if l < L0 then 1 else εTail l
  have hε_neg : Negligible ε := by
    refine hεTail_neg.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop L0] with l hl
    simp [ε, not_lt.mpr hl]
  refine ⟨ε, hε_neg, fun l p hp U ψ => ?_⟩
  by_cases hl : l < L0
  · simp only [ε, hl, ↓reduceIte, NNReal.coe_one]
    have h1 : qibeDecryptFailureProb (P l) p.1 p.2
        (gpvKeyGen_support_isLatticeBasis hp)
        (gpvKeyGen_support_surjective hp) U ψ ≤ (1 : ℝ≥0∞).toReal :=
      ENNReal.toReal_mono ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
    simpa using h1
  · have hge : L0 ≤ l := Nat.le_of_not_lt hl
    simp only [ε, hl, ↓reduceIte]
    have hgs : gramSchmidtNorm p.2 ≤ (P l).σ := gpvKeyGen_support_gramSchmidtNorm_le hp
    have hmarg : Real.sqrt l * (P l).σ + (Real.sqrt l) ^ 2 * (P l).σ ^ 2 * ((P l).m : ℝ) <
        (((P l).q / 4 : ℕ) : ℝ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg l)]
      exact hL0 l hge
    have hfail := qibe_decrypt_failure_le (P l)
      (gpvKeyGen_support_isLatticeBasis hp)
      (gpvKeyGen_support_surjective hp) hgs U ψ (Real.sqrt_nonneg l) hmarg
    have hrhs : 3 * (((P l).n + (P l).m + (P l).n * (P l).m : ℕ) : ℝ) *
          Real.exp (-π * (Real.sqrt l) ^ 2 / 2) = (εTail l : ℝ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg l)]
      have hexp : Real.exp (-π * (l : ℝ) / 2) = (ratio : ℝ) ^ l := by
        change Real.exp (-π * (l : ℝ) / 2) = (Real.exp (-π / 2)) ^ l
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [hexp]
      simp only [εTail, polyFactor, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow]
      push_cast; ring
    rwa [hrhs] at hfail

/-! ### Section 3.5: No-Cloning of QIBE Ciphertext States (`main.tex:443–446`) -/

/-- The ciphertext basis type `Fin P.n → ZMod P.q` is nontrivial for every `P : GPVParams`. -/
theorem nontrivial_ciphertextBasis (P : GPVParams) : Nontrivial (Fin P.n → ZMod P.q) := by
  refine ⟨fun _ => 0, fun _ => 1, ?_⟩
  intro h
  have h0 := congrFun h ⟨0, P.hn⟩
  have h1 : (0 : ZMod P.q) = 1 := h0
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_zero, ZMod.val_one'' (by have := P.hq; omega)] at hv
  omega

/-- **Section 3.5 universal no-cloning on QIBE ciphertext space (`main.tex:443–446`)**:
no linear operator (in particular no unitary) can clone arbitrary unknown unit quantum ciphertext
states in `ℂ^{(ZMod q)^n}`, instantiating `Cslib.Quantum.not_exists_matrix_clone`. -/
theorem qibe_no_cloning_universal (P : GPVParams)
    (e : EuclideanSpace ℂ (Fin P.n → ZMod P.q)) :
    ¬ ∃ U : Matrix ((Fin P.n → ZMod P.q) × (Fin P.n → ZMod P.q))
        ((Fin P.n → ZMod P.q) × (Fin P.n → ZMod P.q)) ℂ,
      ∀ ψ : EuclideanSpace ℂ (Fin P.n → ZMod P.q), ‖ψ‖ = 1 →
        U *ᵥ (prodState ψ e).ofLp = (prodState ψ ψ).ofLp := by
  have _ : Nontrivial (Fin P.n → ZMod P.q) := nontrivial_ciphertextBasis P
  exact Cslib.Quantum.not_exists_matrix_clone e

/-- **Section 3.5 apparatus-assisted universal no-cloning (`main.tex:443–446`)**:
even with an arbitrary finite quantum apparatus `α`, no matrix `U` clones all unit states of
`ℂ^{(ZMod q)^n}`, instantiating `Cslib.Quantum.not_exists_matrix_clone_apparatus`. -/
theorem qibe_no_cloning_universal_apparatus (P : GPVParams) {α : Type*} [Fintype α]
    (e : EuclideanSpace ℂ (Fin P.n → ZMod P.q)) (a₀ : EuclideanSpace ℂ α) :
    ¬ ∃ U : Matrix (((Fin P.n → ZMod P.q) × (Fin P.n → ZMod P.q)) × α)
        (((Fin P.n → ZMod P.q) × (Fin P.n → ZMod P.q)) × α) ℂ,
      ∀ ψ : EuclideanSpace ℂ (Fin P.n → ZMod P.q), ‖ψ‖ = 1 →
        ∃ aψ : EuclideanSpace ℂ α, aψ ≠ 0 ∧
          U *ᵥ (prodState (prodState ψ e) a₀).ofLp = (prodState (prodState ψ ψ) aψ).ofLp := by
  have _ : Nontrivial (Fin P.n → ZMod P.q) := nontrivial_ciphertextBasis P
  exact Cslib.Quantum.not_exists_matrix_clone_apparatus e a₀

/-- Standard all-zero basis message `m₀ = 0^n`. -/
def zeroMsg (n : ℕ) : Fin n → Bool :=
  Function.const (Fin n) false

/-- Single-bit message `m₁ = 1 0^{n-1}` with coordinate `0` set to `true`. -/
def bit0Msg (n : ℕ) (hn : 0 < n) : Fin n → Bool :=
  fun i => decide (i = ⟨0, hn⟩)

/-- `|+⟩ ⊗ |0^{n-1}⟩` superposition state on `n ≥ 1` qubits. -/
noncomputable def plusZeroState (n : ℕ) (hn : 0 < n) : Qubits n :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (ket (zeroMsg n) + ket (bit0Msg n hn))

/-- `zeroMsg n ≠ bit0Msg n hn` for `0 < n`. -/
theorem zeroMsg_ne_bit0Msg (n : ℕ) (hn : 0 < n) : zeroMsg n ≠ bit0Msg n hn := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp [zeroMsg, bit0Msg] at h0

/-- `plusZeroState n hn` is a unit `n`-qubit quantum state (`‖|+⟩ ⊗ |0^{n-1}⟩‖ = 1`). -/
theorem norm_plusZeroState (n : ℕ) (hn : 0 < n) : ‖plusZeroState n hn‖ = 1 := by
  have hne : zeroMsg n ≠ bit0Msg n hn := zeroMsg_ne_bit0Msg n hn
  have hinner : inner ℂ (plusZeroState n hn) (plusZeroState n hn) = 1 := by
    unfold plusZeroState
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_ket_ket, inner_ket_ket, inner_ket_ket, inner_ket_ket]
    simp only [↓reduceIte, hne, hne.symm, add_zero, zero_add]
    have hconj : (starRingEnd ℂ) ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    rw [hconj]
    have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hreal : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (1 + 1)) = 1 := by
      field_simp; linarith
    exact_mod_cast hreal
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖plusZeroState n hn‖ ^ 2 = (1 : ℝ) ^ 2 := by
    have h1 : ((‖plusZeroState n hn‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      simpa using hinner
    have h2 : ‖plusZeroState n hn‖ ^ 2 = 1 := by exact_mod_cast h1
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- **Section 3.5 ciphertext-subspace no-cloning (`main.tex:443–446`)**:
even restricted exclusively to valid QIBE ciphertext states `{qEncryptState P x ψ | ‖ψ‖ = 1}` for
a **fixed known** vector `x`, no unitary operator (even with an arbitrary finite quantum apparatus
`α` starting in any unit state `a₀`) can clone all QIBE ciphertexts. -/
theorem qibe_no_cloning_ciphertext_subspace (P : GPVParams) {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin P.n → ZMod P.q) (e : EuclideanSpace ℂ (Fin P.n → ZMod P.q)) (he : ‖e‖ = 1)
    (a₀ : EuclideanSpace ℂ α) (ha₀ : ‖a₀‖ = 1) :
    ¬ ∃ U : Matrix (((Fin P.n → ZMod P.q) × (Fin P.n → ZMod P.q)) × α)
        (((Fin P.n → ZMod P.q) × (Fin P.n → ZMod P.q)) × α) ℂ,
      U ∈ Matrix.unitaryGroup (((Fin P.n → ZMod P.q) × (Fin P.n → ZMod P.q)) × α) ℂ ∧
      ∀ ψ : Qubits P.n, ‖ψ‖ = 1 →
        ∃ aψ : EuclideanSpace ℂ α,
          U *ᵥ (prodState (prodState (qEncryptState P x ψ) e) a₀).ofLp =
            (prodState (prodState (qEncryptState P x ψ) (qEncryptState P x ψ)) aψ).ofLp := by
  rintro ⟨U, hU, hclone⟩
  let ψ₀ : Qubits P.n := ket (zeroMsg P.n)
  let ψ_plus : Qubits P.n := plusZeroState P.n P.hn
  have hψ₀ : ‖ψ₀‖ = 1 := norm_ket _
  have hψ_plus : ‖ψ_plus‖ = 1 := norm_plusZeroState P.n P.hn
  obtain ⟨a₀', ha₀'⟩ := hclone ψ₀ hψ₀
  obtain ⟨a_plus', ha_plus'⟩ := hclone ψ_plus hψ_plus
  have hres := Cslib.Quantum.inner_eq_zero_or_exists_smul_of_unitary_clone_apparatus
    hU (by rw [norm_qEncryptState, hψ₀]) (by rw [norm_qEncryptState, hψ_plus])
    he ha₀ ha₀' ha_plus'
  have hne : zeroMsg P.n ≠ bit0Msg P.n P.hn := zeroMsg_ne_bit0Msg P.n P.hn
  rcases hres with horth | ⟨c, _, hsmul⟩
  · rw [(qEncryptState P x).inner_map_map] at horth
    have hval : inner ℂ ψ₀ ψ_plus = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      dsimp [ψ₀, ψ_plus]
      unfold plusZeroState
      rw [inner_smul_right, inner_add_right, inner_ket_ket, inner_ket_ket]
      simp [hne]
    rw [hval] at horth
    have hreal : (Real.sqrt 2)⁻¹ = 0 := by exact_mod_cast horth
    have hpos : 0 < (Real.sqrt 2)⁻¹ := by positivity
    linarith
  · have heq : ψ_plus = c • ψ₀ := by
      apply (qEncryptState P x).injective
      rw [map_smul, hsmul]
    have hat1 := congrArg (fun v : Qubits P.n => v.ofLp (bit0Msg P.n P.hn)) heq
    dsimp [ψ₀, ψ_plus, plusZeroState] at hat1
    simp only [ket_apply, hne.symm, ↓reduceIte, zero_add, mul_one, mul_zero] at hat1
    have hreal : (Real.sqrt 2)⁻¹ = 0 := by exact_mod_cast hat1
    have hpos : 0 < (Real.sqrt 2)⁻¹ := by positivity
    linarith

/-! ### Computational-Basis Measurement Uniformity (Game 5) & Fourier Sharpness Note -/

/-- **Computational-basis uniformity under uniform `x` (Game 5 of Theorem 2)**:
for ANY unit `n`-qubit quantum state `ψ` (`‖ψ‖ = 1`), measuring `qEncryptState P x ψ` in the
computational basis when `x` is uniformly random over `(ZMod q)^n` yields the exact uniform
distribution over `(ZMod q)^n`, completely independent of `ψ`. -/
theorem qEncrypt_computational_measurement_uniform (P : GPVParams)
    (ψ : Qubits P.n) (hψ : ‖ψ‖ = 1) :
    (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind
      (fun x => Cslib.Quantum.measure (qEncryptState P x ψ) (by rw [norm_qEncryptState, hψ])) =
      PMF.uniformOfFintype (Fin P.n → ZMod P.q) := by
  ext y
  rw [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  have hstep : ∀ x : Fin P.n → ZMod P.q,
      ‖(qEncryptState P x ψ).ofLp y‖ ^ 2 =
        ∑ m : Fin P.n → Bool, if y = qEncryptCodeword P x m then ‖ψ.ofLp m‖ ^ 2 else 0 := by
    intro x
    rw [qEncryptState_apply]
    by_cases hex : ∃ m : Fin P.n → Bool, y = qEncryptCodeword P x m
    · obtain ⟨m₀, hm₀⟩ := hex
      have hsum1 : (∑ m : Fin P.n → Bool, if y = qEncryptCodeword P x m then ψ.ofLp m else 0) =
          ψ.ofLp m₀ := by
        rw [Finset.sum_eq_single m₀]
        · simp [hm₀]
        · intro m _ hne
          have hne' : y ≠ qEncryptCodeword P x m := by
            rw [hm₀]
            exact fun h => hne (qEncryptCodeword_injective P x h).symm
          simp [hne']
        · intro hm; exact absurd (Finset.mem_univ m₀) hm
      have hsum2 : (∑ m : Fin P.n → Bool,
            if y = qEncryptCodeword P x m then ‖ψ.ofLp m‖ ^ 2 else 0) =
          ‖ψ.ofLp m₀‖ ^ 2 := by
        rw [Finset.sum_eq_single m₀]
        · simp [hm₀]
        · intro m _ hne
          have hne' : y ≠ qEncryptCodeword P x m := by
            rw [hm₀]
            exact fun h => hne (qEncryptCodeword_injective P x h).symm
          simp [hne']
        · intro hm; exact absurd (Finset.mem_univ m₀) hm
      rw [hsum1, hsum2]
    · push Not at hex
      simp [hex]
  have hsum_real : (∑ x : Fin P.n → ZMod P.q, ‖(qEncryptState P x ψ).ofLp y‖ ^ 2) = 1 := by
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hinner : ∀ m : Fin P.n → Bool,
        (∑ x : Fin P.n → ZMod P.q, if y = qEncryptCodeword P x m then ‖ψ.ofLp m‖ ^ 2 else 0) =
          ‖ψ.ofLp m‖ ^ 2 := by
      intro m
      let x₀ : Fin P.n → ZMod P.q := fun i =>
        y i - if m i then ((P.q / 2 : ℕ) : ZMod P.q) else 0
      rw [Finset.sum_eq_single x₀]
      · have hy : y = qEncryptCodeword P x₀ m := by
          funext i; simp [x₀, qEncryptCodeword]
        simp [hy]
      · intro x _ hne
        have hne' : y ≠ qEncryptCodeword P x m := by
          intro h
          apply hne
          funext i
          have hi := congrFun h i
          dsimp [qEncryptCodeword] at hi
          simp [x₀, hi]
        simp [hne']
      · intro hx; exact absurd (Finset.mem_univ x₀) hx
    simp_rw [hinner]
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  calc ∑ x : Fin P.n → ZMod P.q,
        PMF.uniformOfFintype (Fin P.n → ZMod P.q) x *
          Cslib.Quantum.measure (qEncryptState P x ψ) (by rw [norm_qEncryptState, hψ]) y
      = ∑ x : Fin P.n → ZMod P.q,
          (Fintype.card (Fin P.n → ZMod P.q) : ℝ≥0∞)⁻¹ *
            ENNReal.ofReal (‖(qEncryptState P x ψ).ofLp y‖ ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => by
            rw [PMF.uniformOfFintype_apply, Cslib.Quantum.measure_apply]
    _ = (Fintype.card (Fin P.n → ZMod P.q) : ℝ≥0∞)⁻¹ *
          ∑ x : Fin P.n → ZMod P.q, ENNReal.ofReal (‖(qEncryptState P x ψ).ofLp y‖ ^ 2) := by
          rw [← Finset.mul_sum]
    _ = (Fintype.card (Fin P.n → ZMod P.q) : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (∑ x : Fin P.n → ZMod P.q, ‖(qEncryptState P x ψ).ofLp y‖ ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    _ = (Fintype.card (Fin P.n → ZMod P.q) : ℝ≥0∞)⁻¹ := by
          rw [hsum_real, ENNReal.ofReal_one, mul_one]

/-- Projective measurement acceptance probability onto the uniform Fourier state
`|φ₀⟩ = (1 / √q) ∑_{z : ZMod q} |z⟩` on coordinate `0` (`⟨φ₀| ⊗ I`), witnessing that a quantum
adversary can distinguish `qEncryptState P x |0^n⟩` from `qEncryptState P x (|+⟩ ⊗ |0^{n-1}⟩)`
with non-negligible advantage `1 / q` for **every** `x : Fin P.n → ZMod P.q`. -/
noncomputable def fourierCoord0AcceptProb (P : GPVParams)
    (Φ : EuclideanSpace ℂ (Fin P.n → ZMod P.q)) : ℝ :=
  ∑ yRest : Fin P.n → ZMod P.q,
    if yRest ⟨0, P.hn⟩ = 0 then
      (1 / (P.q : ℝ)) * ‖∑ z : ZMod P.q, Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖ ^ 2
    else 0

/-- Helper: Cauchy–Schwarz on finite sums `(∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2`. -/
private theorem sq_sum_le_card_mul_sum_sq_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hinner : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * ∑ j ∈ s, f j + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      calc ∑ j ∈ s, (f i - f j) ^ 2
          = ∑ j ∈ s, (f i ^ 2 - 2 * f i * f j + f j ^ 2) := by
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ _j ∈ s, f i ^ 2) - (∑ j ∈ s, 2 * f i * f j) + ∑ j ∈ s, f j ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * f i ^ 2 - 2 * f i * ∑ j ∈ s, f j + ∑ j ∈ s, f j ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  linarith

/-- The coordinate-0 Fourier basis vectors `u_r = (1/√q) ∑_z |update r 0 z⟩` (for `r 0 = 0`)
realize `fourierCoord0AcceptProb` as a sum of squared projections `∑_{r : r 0 = 0} ‖⟪u_r, Φ⟫‖²`,
confirming it is a genuine projective quantum measurement with probabilities in `[0, 1]`. -/
theorem fourierCoord0AcceptProb_le_one (P : GPVParams)
    (Φ : EuclideanSpace ℂ (Fin P.n → ZMod P.q)) (hΦ : ‖Φ‖ = 1) :
    0 ≤ fourierCoord0AcceptProb P Φ ∧ fourierCoord0AcceptProb P Φ ≤ 1 := by
  have hqpos : (0 : ℝ) < P.q := by exact_mod_cast P.hq_pos
  constructor
  · refine Finset.sum_nonneg fun yRest _ => ?_
    split_ifs <;> positivity
  · have hfiber : ∀ yRest : Fin P.n → ZMod P.q,
        (1 / (P.q : ℝ)) * ‖∑ z : ZMod P.q, Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖ ^ 2 ≤
          ∑ z : ZMod P.q, ‖Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖ ^ 2 := by
      intro yRest
      have hcs := sq_sum_le_card_mul_sum_sq_aux (Finset.univ : Finset (ZMod P.q))
        (fun z => ‖Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖)
      have htri : ‖∑ z : ZMod P.q, Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖ ≤
          ∑ z : ZMod P.q, ‖Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖ := norm_sum_le _ _
      have hsq : ‖∑ z : ZMod P.q, Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖ ^ 2 ≤
          (P.q : ℝ) * ∑ z : ZMod P.q, ‖Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖ ^ 2 := by
        calc ‖∑ z : ZMod P.q, Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖ ^ 2
            ≤ (∑ z : ZMod P.q, ‖Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ ((Finset.univ : Finset (ZMod P.q)).card : ℝ) *
                ∑ z : ZMod P.q, ‖Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖ ^ 2 := hcs
          _ = (P.q : ℝ) * ∑ z : ZMod P.q, ‖Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖ ^ 2 := by
              simp [ZMod.card]
      rw [one_div, inv_mul_le_iff₀ hqpos]
      exact hsq
    calc fourierCoord0AcceptProb P Φ
        ≤ ∑ yRest : Fin P.n → ZMod P.q,
            if yRest ⟨0, P.hn⟩ = 0 then
              ∑ z : ZMod P.q, ‖Φ.ofLp (Function.update yRest ⟨0, P.hn⟩ z)‖ ^ 2
            else 0 := by
          refine Finset.sum_le_sum fun yRest _ => ?_
          split_ifs
          · exact hfiber yRest
          · exact le_rfl
      _ = ∑ y : Fin P.n → ZMod P.q, ‖Φ.ofLp y‖ ^ 2 := by
          let e : {r : Fin P.n → ZMod P.q // r ⟨0, P.hn⟩ = 0} × ZMod P.q ≃
              (Fin P.n → ZMod P.q) :=
            { toFun := fun p => Function.update p.1.1 ⟨0, P.hn⟩ p.2
              invFun := fun y => (⟨Function.update y ⟨0, P.hn⟩ 0, by simp⟩, y ⟨0, P.hn⟩)
              left_inv := fun ⟨⟨r, hr⟩, z⟩ => by
                ext i
                · by_cases hi : i = ⟨0, P.hn⟩
                  · subst hi; simp [hr]
                  · simp [hi]
                · simp
              right_inv := fun y => by
                funext i
                by_cases hi : i = ⟨0, P.hn⟩
                · subst hi; simp
                · simp [hi] }
          rw [← Finset.sum_filter]
          have hsub :
              (∑ r ∈ Finset.univ.filter fun r : Fin P.n → ZMod P.q => r ⟨0, P.hn⟩ = 0,
                ∑ z : ZMod P.q, ‖Φ.ofLp (Function.update r ⟨0, P.hn⟩ z)‖ ^ 2) =
              ∑ r : {r : Fin P.n → ZMod P.q // r ⟨0, P.hn⟩ = 0},
                ∑ z : ZMod P.q, ‖Φ.ofLp (Function.update r.1 ⟨0, P.hn⟩ z)‖ ^ 2 :=
            Finset.sum_subtype (Finset.univ.filter fun r => r ⟨0, P.hn⟩ = 0)
              (fun _ => by simp)
              (fun r => ∑ z : ZMod P.q, ‖Φ.ofLp (Function.update r ⟨0, P.hn⟩ z)‖ ^ 2)
          rw [hsub, ← Fintype.sum_prod_type']
          exact Equiv.sum_comp e (fun y => ‖Φ.ofLp y‖ ^ 2)
      _ = ‖Φ‖ ^ 2 := (EuclideanSpace.norm_sq_eq Φ).symm
      _ = 1 := by rw [hΦ, one_pow]

/-- **Sharpness witness for Theorem 2's classical-adversary hypothesis (`main.tex:364, 433`)**:
for **every** `x : Fin P.n → ZMod P.q` (even uniformly random `x` as in Game 5), the projective
coordinate-0 Fourier measurement accepts `qEncryptState P x |0^n⟩` with probability `1 / q` and
`qEncryptState P x (|+⟩ ⊗ |0^{n-1}⟩)` with probability `2 / q`, achieving non-negligible
distinguishing advantage `1 / q` for polynomial `q`. -/
theorem qEncrypt_fourier_distinguisher_advantage (P : GPVParams) (x : Fin P.n → ZMod P.q) :
    fourierCoord0AcceptProb P (qEncryptState P x (ket (zeroMsg P.n))) = 1 / (P.q : ℝ) ∧
    fourierCoord0AcceptProb P (qEncryptState P x (plusZeroState P.n P.hn)) = 2 / (P.q : ℝ) ∧
    |fourierCoord0AcceptProb P (qEncryptState P x (plusZeroState P.n P.hn)) -
      fourierCoord0AcceptProb P (qEncryptState P x (ket (zeroMsg P.n)))| = 1 / (P.q : ℝ) := by
  let xRest : Fin P.n → ZMod P.q := Function.update x ⟨0, P.hn⟩ 0
  have hxRest0 : xRest ⟨0, P.hn⟩ = 0 := by simp [xRest]
  have hcw0 : qEncryptCodeword P x (zeroMsg P.n) = x := by
    funext i; simp [qEncryptCodeword, zeroMsg]
  have hcw1 : qEncryptCodeword P x (bit0Msg P.n P.hn) =
      Function.update x ⟨0, P.hn⟩ (x ⟨0, P.hn⟩ + ((P.q / 2 : ℕ) : ZMod P.q)) := by
    funext i
    by_cases hi : i = ⟨0, P.hn⟩
    · subst hi; simp [qEncryptCodeword, bit0Msg]
    · simp [qEncryptCodeword, bit0Msg, hi]
  have hupd_eq : ∀ yRest : Fin P.n → ZMod P.q, yRest ⟨0, P.hn⟩ = 0 →
      ∀ z : ZMod P.q,
        (Function.update yRest ⟨0, P.hn⟩ z = x ↔ yRest = xRest ∧ z = x ⟨0, P.hn⟩) := by
    intro yRest hy0 z
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · funext i
        by_cases hi : i = ⟨0, P.hn⟩
        · subst hi; simp [hy0, xRest]
        · have hi' := congrFun h i
          simpa [xRest, hi] using hi'
      · have h0 := congrFun h ⟨0, P.hn⟩
        simpa using h0
    · rintro ⟨rfl, rfl⟩
      funext i
      by_cases hi : i = ⟨0, P.hn⟩
      · subst hi; simp
      · simp [xRest, hi]
  have hupd_eq1 : ∀ yRest : Fin P.n → ZMod P.q, yRest ⟨0, P.hn⟩ = 0 →
      ∀ z : ZMod P.q,
        (Function.update yRest ⟨0, P.hn⟩ z = qEncryptCodeword P x (bit0Msg P.n P.hn) ↔
          yRest = xRest ∧ z = x ⟨0, P.hn⟩ + ((P.q / 2 : ℕ) : ZMod P.q)) := by
    intro yRest hy0 z
    rw [hcw1]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · funext i
        by_cases hi : i = ⟨0, P.hn⟩
        · subst hi; simp [hy0, xRest]
        · have hi' := congrFun h i
          simpa [xRest, hi] using hi'
      · have h0 := congrFun h ⟨0, P.hn⟩
        simpa using h0
    · rintro ⟨rfl, rfl⟩
      funext i
      by_cases hi : i = ⟨0, P.hn⟩
      · subst hi; simp
      · simp [xRest, hi]
  have hprob0 : fourierCoord0AcceptProb P (qEncryptState P x (ket (zeroMsg P.n))) =
      1 / (P.q : ℝ) := by
    rw [qEncryptState_ket, hcw0, fourierCoord0AcceptProb, Finset.sum_eq_single xRest]
    · simp only [hxRest0, ↓reduceIte]
      have hsum : (∑ z : ZMod P.q, (ket x).ofLp (Function.update xRest ⟨0, P.hn⟩ z)) = 1 := by
        rw [Finset.sum_eq_single (x ⟨0, P.hn⟩)]
        · have heq := (hupd_eq xRest hxRest0 (x ⟨0, P.hn⟩)).mpr ⟨rfl, rfl⟩
          simp [ket_apply, heq]
        · intro z _ hne
          have hne' : Function.update xRest ⟨0, P.hn⟩ z ≠ x :=
            fun h => hne ((hupd_eq xRest hxRest0 z).mp h).2
          simp [ket_apply, hne']
        · intro hx; exact absurd (Finset.mem_univ _) hx
      rw [hsum]; simp
    · intro yRest _ hne
      by_cases hy0 : yRest ⟨0, P.hn⟩ = 0
      · simp only [hy0, ↓reduceIte]
        have hsum : (∑ z : ZMod P.q, (ket x).ofLp (Function.update yRest ⟨0, P.hn⟩ z)) = 0 := by
          refine Finset.sum_eq_zero fun z _ => ?_
          have hne' : Function.update yRest ⟨0, P.hn⟩ z ≠ x :=
            fun h => hne ((hupd_eq yRest hy0 z).mp h).1
          simp [ket_apply, hne']
        rw [hsum]; simp
      · simp [hy0]
    · intro hx; exact absurd (Finset.mem_univ xRest) hx
  have hprob1 : fourierCoord0AcceptProb P (qEncryptState P x (plusZeroState P.n P.hn)) =
      2 / (P.q : ℝ) := by
    have hstate : qEncryptState P x (plusZeroState P.n P.hn) =
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
          (ket x + ket (qEncryptCodeword P x (bit0Msg P.n P.hn))) := by
      unfold plusZeroState
      rw [map_smul, map_add, qEncryptState_ket, qEncryptState_ket, hcw0]
    rw [hstate, fourierCoord0AcceptProb, Finset.sum_eq_single xRest]
    · simp only [hxRest0, ↓reduceIte]
      have hsum : (∑ z : ZMod P.q,
          ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
            (ket x + ket (qEncryptCodeword P x (bit0Msg P.n P.hn)))).ofLp
              (Function.update xRest ⟨0, P.hn⟩ z)) = ((Real.sqrt 2 : ℝ) : ℂ) := by
        simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          ← Finset.mul_sum, Finset.sum_add_distrib]
        have hs0 : (∑ z : ZMod P.q, (ket x).ofLp (Function.update xRest ⟨0, P.hn⟩ z)) = 1 := by
          rw [Finset.sum_eq_single (x ⟨0, P.hn⟩)]
          · have heq := (hupd_eq xRest hxRest0 (x ⟨0, P.hn⟩)).mpr ⟨rfl, rfl⟩
            simp [ket_apply, heq]
          · intro z _ hne
            have hne' : Function.update xRest ⟨0, P.hn⟩ z ≠ x :=
              fun h => hne ((hupd_eq xRest hxRest0 z).mp h).2
            simp [ket_apply, hne']
          · intro hx; exact absurd (Finset.mem_univ _) hx
        have hs1 : (∑ z : ZMod P.q,
            (ket (qEncryptCodeword P x (bit0Msg P.n P.hn))).ofLp
              (Function.update xRest ⟨0, P.hn⟩ z)) = 1 := by
          rw [Finset.sum_eq_single (x ⟨0, P.hn⟩ + ((P.q / 2 : ℕ) : ZMod P.q))]
          · have heq := (hupd_eq1 xRest hxRest0 _).mpr ⟨rfl, rfl⟩
            simp [ket_apply, heq]
          · intro z _ hne
            have hne' : Function.update xRest ⟨0, P.hn⟩ z ≠
                qEncryptCodeword P x (bit0Msg P.n P.hn) :=
              fun h => hne ((hupd_eq1 xRest hxRest0 z).mp h).2
            simp [ket_apply, hne']
          · intro hx; exact absurd (Finset.mem_univ _) hx
        rw [hs0, hs1]
        have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hreal : (Real.sqrt 2)⁻¹ * (1 + 1 : ℝ) = Real.sqrt 2 := by
          field_simp; linarith
        exact_mod_cast hreal
      rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        Real.sq_sqrt (by norm_num)]
      ring
    · intro yRest _ hne
      by_cases hy0 : yRest ⟨0, P.hn⟩ = 0
      · simp only [hy0, ↓reduceIte]
        have hsum : (∑ z : ZMod P.q,
            ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
              (ket x + ket (qEncryptCodeword P x (bit0Msg P.n P.hn)))).ofLp
                (Function.update yRest ⟨0, P.hn⟩ z)) = 0 := by
          refine Finset.sum_eq_zero fun z _ => ?_
          have hne0 : Function.update yRest ⟨0, P.hn⟩ z ≠ x :=
            fun h => hne ((hupd_eq yRest hy0 z).mp h).1
          have hne1 : Function.update yRest ⟨0, P.hn⟩ z ≠
              qEncryptCodeword P x (bit0Msg P.n P.hn) :=
            fun h => hne ((hupd_eq1 yRest hy0 z).mp h).1
          simp [ket_apply, hne0, hne1]
        rw [hsum]; simp
      · simp [hy0]
    · intro hx; exact absurd (Finset.mem_univ xRest) hx
  refine ⟨hprob0, hprob1, ?_⟩
  rw [hprob0, hprob1]
  have hsub : 2 / (P.q : ℝ) - 1 / (P.q : ℝ) = 1 / (P.q : ℝ) := by ring
  have hqpos : (0 : ℝ) < P.q := by exact_mod_cast P.hq_pos
  rw [hsub, abs_of_pos (by positivity)]

end Papers.arxiv_2109_15049
