module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Obojska, "A Quaternionic Map Causing
   Bipartite Entanglement", arXiv:2111.05640 (v1), https://arxiv.org/abs/2111.05640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05640.BiquatConjugationNorm
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Single-Qubit Embeddings, Wootters Concurrence, and Two-Qubit Hilbert Space Bridges

This module formalizes Section 3 (lines 335–382, Eqs. (34)–(38), ``–``, and
Footnote 2) of Lidia Obojska, *"A Quaternionic Map Causing Bipartite Entanglement"*
(`arXiv:2111.05640v1`), under standard Lean axioms:

1. **Single-qubit states (`QubitSpace 1`, Eq. (34))**: `IsNormalizedQubitPair`,
   `IsSuperpositionQubitPair`, `qubitVec1` ($\alpha |0\rangle + \beta |1\rangle$),
   `singleQubitSpaceEquiv_qubitVec1_apply`, and `isNormalizedState_qubitVec1_iff`.
2. **Biquaternion embeddings (Eqs. (35)–(38))**: `embedState1`..`embedState4`,
   `IsEmbeddedQubitState`, `excludedStateA`, `excludedStateB`, and norm/concurrence formulas.
3. **Concurrence and two-qubit bridges (Section 1 line 52, Footnote 2, Section 4)**:
   `biquatAmplitudeMatrix`, `concurrenceDet`, `biquatConcurrence` ($C(q) = 2|q_1 q_4 - q_2 q_3|
   \le N_q$), `IsBiquatEntangled`, `IsBiquatSeparable`, `IsMaximallyEntangled`,
   `biquatToTensorQubit : ℍ[ℂ] ≃ₗ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))`
   (`isBiquatSeparable_iff_exists_tmul`, `isBiquatEntangled_iff_not_exists_tmul`), and
   `biquatToQubitSpace : ℍ[ℂ] ≃ₗ[ℂ] QubitSpace 2` (`norm_sq_biquatToQubitSpace`,
   `isNormalizedState_biquatToQubitSpace_iff`).
4. **Excluded states & pure-to-mixed products (lines 367–381)**: concurrence/entanglement of
   `excludedStateA`/`excludedStateB`, `pure_re_mul_imJ_imK`..`pure_imK_mul_imJ_imK`, and
   superposition nonzeroness when $a_3 \ne 0 \land a_4 \ne 0$.

## Source correspondence

* `OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex` (Section 3,
  lines 335–382 of `arXiv:2111.05640v1`):
  - Eq. (34) (lines 339–344): `IsNormalizedQubitPair`, `IsSuperpositionQubitPair`, `qubitVec1`,
    `singleQubitSpaceEquiv_qubitVec1_apply`, `isNormalizedState_qubitVec1_iff`.
  - Eqs. (35)–(38) (``–``, lines 348–367): `embedState1`..`4`,
    `IsEmbeddedQubitState`, `excludedStateA`/`B`, `hermitianNormSq_embedState1`..`4`,
    `IsEmbeddedQubitState.hermitianNormSq_eq_one`, `biquatConcurrence_embedState1`..`4`,
    `IsEmbeddedQubitState.isBiquatSeparable`, `biquatToTensorQubit_embedState1`..`4`.
  - Footnote 2 & two-qubit bridges (lines 52, 337, 367): `biquatAmplitudeMatrix`, `concurrenceDet`,
    `det_biquatAmplitudeMatrix`, `biquatConcurrence`, `biquatConcurrence_le_hermitianNormSq`,
    `IsBiquatEntangled`, `IsBiquatSeparable`, `IsMaximallyEntangled`, `biquatToTensorQubit`,
    `isBiquatSeparable_iff_exists_tmul`, `isBiquatEntangled_iff_not_exists_tmul`,
    `biquatToQubitSpace`, `norm_sq_biquatToQubitSpace`, `isNormalizedState_biquatToQubitSpace_iff`.
  - Excluded states & pure-to-mixed products (lines 367–381):
    `biquatConcurrence_excludedStateA`/`B`, `isBiquatEntangled_excludedStateA_iff`/`B_iff`,
    `pure_re_mul_imJ_imK`..`pure_imK_mul_imJ_imK`,
    `isSuperpositionQubitPair_pure_re_mul_imJ_imK`..`pure_imK_mul_imJ_imK`,
    `exists_isEmbeddedQubitState_superposition_of_single_coord_mul`.

## Formalization Notes

* **Typographical ket notation in Eq. (34) (line 342, `arXiv:2111.05640v1`)**: Eq. (34) prints
  $|\psi\rangle = \alpha |0\rangle + |\beta\rangle$ instead of $|\psi\rangle = \alpha |0\rangle +
  \beta |1\rangle$ ($\alpha, \beta \in \mathbb{C}$, $|\alpha|^2 + |\beta|^2 = 1$), as confirmed by
  Eqs. (35)–(38); `qubitVec1` formalizes $\alpha |0\rangle + \beta |1\rangle$ in `QubitSpace 1`.
-/

public section

namespace Papers.arxiv_2111_05640

open Quaternion QuantumInformation
open scoped Matrix Quaternion RealInnerProductSpace TensorProduct

/-! ### 1. Single-particle qubit states and `QubitSpace 1` bridge (Eq. (34)) -/

section SingleQubitBridge

/-- Normalization condition $\|\alpha\|^2 + \|\beta\|^2 = 1$ for single-qubit amplitudes. -/
def IsNormalizedQubitPair (α β : ℂ) : Prop := ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1

theorem isNormalizedQubitPair_def (α β : ℂ) :
    IsNormalizedQubitPair α β ↔ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := Iff.rfl
@[simp, grind =] theorem isNormalizedQubitPair_iff (α β : ℂ) :
    IsNormalizedQubitPair α β ↔ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := Iff.rfl

/-- Two-state superposition condition $\alpha \ne 0 \land \beta \ne 0$ for single-qubit amplitudes,
excluding single-basis pure states. -/
def IsSuperpositionQubitPair (α β : ℂ) : Prop := α ≠ 0 ∧ β ≠ 0

theorem isSuperpositionQubitPair_def (α β : ℂ) :
    IsSuperpositionQubitPair α β ↔ α ≠ 0 ∧ β ≠ 0 := Iff.rfl
@[simp, grind =] theorem isSuperpositionQubitPair_iff (α β : ℂ) :
    IsSuperpositionQubitPair α β ↔ α ≠ 0 ∧ β ≠ 0 := Iff.rfl

/-- Canonical single-qubit state vector $\alpha |0\rangle + \beta |1\rangle$ in
`QuantumInformation.QubitSpace 1` associated with amplitudes `α β : ℂ`. -/
noncomputable def qubitVec1 (α β : ℂ) : QubitSpace 1 := α • ket ![false] + β • ket ![true]

theorem qubitVec1_def (α β : ℂ) : qubitVec1 α β = α • ket ![false] + β • ket ![true] := by rfl

private lemma singleQubitIndexEquiv_symm_zero : singleQubitIndexEquiv.symm 0 = ![false] := by
  ext i; fin_cases i; rfl
private lemma singleQubitIndexEquiv_symm_one : singleQubitIndexEquiv.symm 1 = ![true] := by
  ext i; fin_cases i; rfl

/-- Under `QuantumInformation.singleQubitSpaceEquiv`, `qubitVec1 α β` has coordinate vector
`![α, β]` in `EuclideanSpace ℂ (Fin 2)`. -/
theorem singleQubitSpaceEquiv_qubitVec1_apply (α β : ℂ) :
    (singleQubitSpaceEquiv (qubitVec1 α β)).ofLp = ![α, β] := by
  ext a; fin_cases a
  · simp [qubitVec1_def, singleQubitIndexEquiv_symm_zero, ket_apply]
  · simp [qubitVec1_def, singleQubitIndexEquiv_symm_one, ket_apply]

/-- A single-qubit vector `qubitVec1 α β` in `QubitSpace 1` satisfies
`QuantumInformation.IsNormalizedState` if and only if `IsNormalizedQubitPair α β` holds. -/
theorem isNormalizedState_qubitVec1_iff (α β : ℂ) :
    IsNormalizedState (qubitVec1 α β) ↔ IsNormalizedQubitPair α β := by
  rw [← singleQubitSpaceEquiv.isNormalizedState_iff, isNormalizedState_iff]
  have hsq : ‖singleQubitSpaceEquiv (qubitVec1 α β)‖ = 1 ↔
      ‖singleQubitSpaceEquiv (qubitVec1 α β)‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow],
      fun h ↦ by nlinarith [norm_nonneg (singleQubitSpaceEquiv (qubitVec1 α β))]⟩
  rw [hsq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, singleQubitSpaceEquiv_qubitVec1_apply]
  simp [isNormalizedQubitPair_iff]

end SingleQubitBridge

/-! ### 2. Biquaternion embeddings Eqs. (35)–(38) (``–``) and excluded states -/

section BiquaternionEmbeddings

/-- First biquaternion embedding $(\alpha, \beta, 0, 0) \in \mathbb{H}[\mathbb{C}]$ of `(α, β)`. -/
def embedState1 (α β : ℂ) : ℍ[ℂ] := ⟨α, β, 0, 0⟩
theorem embedState1_def (α β : ℂ) : embedState1 α β = ⟨α, β, 0, 0⟩ := by rfl
@[simp, grind =] theorem re_embedState1 (α β : ℂ) : (embedState1 α β).re = α := by rfl
@[simp, grind =] theorem imI_embedState1 (α β : ℂ) : (embedState1 α β).imI = β := by rfl
@[simp, grind =] theorem imJ_embedState1 (α β : ℂ) : (embedState1 α β).imJ = 0 := by rfl
@[simp, grind =] theorem imK_embedState1 (α β : ℂ) : (embedState1 α β).imK = 0 := by rfl

/-- Second biquaternion embedding $(0, 0, \alpha, \beta) \in \mathbb{H}[\mathbb{C}]$ of `(α, β)`. -/
def embedState2 (α β : ℂ) : ℍ[ℂ] := ⟨0, 0, α, β⟩
theorem embedState2_def (α β : ℂ) : embedState2 α β = ⟨0, 0, α, β⟩ := by rfl
@[simp, grind =] theorem re_embedState2 (α β : ℂ) : (embedState2 α β).re = 0 := by rfl
@[simp, grind =] theorem imI_embedState2 (α β : ℂ) : (embedState2 α β).imI = 0 := by rfl
@[simp, grind =] theorem imJ_embedState2 (α β : ℂ) : (embedState2 α β).imJ = α := by rfl
@[simp, grind =] theorem imK_embedState2 (α β : ℂ) : (embedState2 α β).imK = β := by rfl

/-- Third biquaternion embedding $(\alpha, 0, \beta, 0) \in \mathbb{H}[\mathbb{C}]$ of `(α, β)`. -/
def embedState3 (α β : ℂ) : ℍ[ℂ] := ⟨α, 0, β, 0⟩
theorem embedState3_def (α β : ℂ) : embedState3 α β = ⟨α, 0, β, 0⟩ := by rfl
@[simp, grind =] theorem re_embedState3 (α β : ℂ) : (embedState3 α β).re = α := by rfl
@[simp, grind =] theorem imI_embedState3 (α β : ℂ) : (embedState3 α β).imI = 0 := by rfl
@[simp, grind =] theorem imJ_embedState3 (α β : ℂ) : (embedState3 α β).imJ = β := by rfl
@[simp, grind =] theorem imK_embedState3 (α β : ℂ) : (embedState3 α β).imK = 0 := by rfl

/-- Fourth biquaternion embedding $(0, \alpha, 0, \beta) \in \mathbb{H}[\mathbb{C}]$ of `(α, β)`. -/
def embedState4 (α β : ℂ) : ℍ[ℂ] := ⟨0, α, 0, β⟩
theorem embedState4_def (α β : ℂ) : embedState4 α β = ⟨0, α, 0, β⟩ := by rfl
@[simp, grind =] theorem re_embedState4 (α β : ℂ) : (embedState4 α β).re = 0 := by rfl
@[simp, grind =] theorem imI_embedState4 (α β : ℂ) : (embedState4 α β).imI = α := by rfl
@[simp, grind =] theorem imJ_embedState4 (α β : ℂ) : (embedState4 α β).imJ = 0 := by rfl
@[simp, grind =] theorem imK_embedState4 (α β : ℂ) : (embedState4 α β).imK = β := by rfl

/-- Predicate asserting that `q : ℍ[ℂ]` is one of the four separable two-component biquaternion
embeddings `embedState1 α β`, `embedState2 α β`, `embedState3 α β`, or `embedState4 α β`. -/
def IsEmbeddedQubitState (q : ℍ[ℂ]) (α β : ℂ) : Prop :=
  q = embedState1 α β ∨ q = embedState2 α β ∨ q = embedState3 α β ∨ q = embedState4 α β

theorem isEmbeddedQubitState_def (q : ℍ[ℂ]) (α β : ℂ) :
    IsEmbeddedQubitState q α β ↔
      q = embedState1 α β ∨ q = embedState2 α β ∨ q = embedState3 α β ∨ q = embedState4 α β :=
  Iff.rfl
theorem isEmbeddedQubitState_iff (q : ℍ[ℂ]) (α β : ℂ) :
    IsEmbeddedQubitState q α β ↔
      q = embedState1 α β ∨ q = embedState2 α β ∨ q = embedState3 α β ∨ q = embedState4 α β :=
  Iff.rfl

/-- First anti-diagonal two-component biquaternion state $(0, \alpha, \beta, 0) \in
\mathbb{H}[\mathbb{C}]$. -/
def excludedStateA (α β : ℂ) : ℍ[ℂ] := ⟨0, α, β, 0⟩
theorem excludedStateA_def (α β : ℂ) : excludedStateA α β = ⟨0, α, β, 0⟩ := by rfl
@[simp, grind =] theorem re_excludedStateA (α β : ℂ) : (excludedStateA α β).re = 0 := by rfl
@[simp, grind =] theorem imI_excludedStateA (α β : ℂ) : (excludedStateA α β).imI = α := by rfl
@[simp, grind =] theorem imJ_excludedStateA (α β : ℂ) : (excludedStateA α β).imJ = β := by rfl
@[simp, grind =] theorem imK_excludedStateA (α β : ℂ) : (excludedStateA α β).imK = 0 := by rfl

/-- Second diagonal two-component biquaternion state $(\alpha, 0, 0, \beta) \in
\mathbb{H}[\mathbb{C}]$. -/
def excludedStateB (α β : ℂ) : ℍ[ℂ] := ⟨α, 0, 0, β⟩
theorem excludedStateB_def (α β : ℂ) : excludedStateB α β = ⟨α, 0, 0, β⟩ := by rfl
@[simp, grind =] theorem re_excludedStateB (α β : ℂ) : (excludedStateB α β).re = α := by rfl
@[simp, grind =] theorem imI_excludedStateB (α β : ℂ) : (excludedStateB α β).imI = 0 := by rfl
@[simp, grind =] theorem imJ_excludedStateB (α β : ℂ) : (excludedStateB α β).imJ = 0 := by rfl
@[simp, grind =] theorem imK_excludedStateB (α β : ℂ) : (excludedStateB α β).imK = β := by rfl

/-- Hermitian norm squared of each of the four embedded states equals `‖α‖ ^ 2 + ‖β‖ ^ 2`. -/
@[simp, grind =] theorem hermitianNormSq_embedState1 (α β : ℂ) :
    hermitianNormSq (embedState1 α β) = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  simp [hermitianNormSq_eq_norm_sq_add]
@[simp, grind =] theorem hermitianNormSq_embedState2 (α β : ℂ) :
    hermitianNormSq (embedState2 α β) = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  simp [hermitianNormSq_eq_norm_sq_add]
@[simp, grind =] theorem hermitianNormSq_embedState3 (α β : ℂ) :
    hermitianNormSq (embedState3 α β) = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  simp [hermitianNormSq_eq_norm_sq_add]
@[simp, grind =] theorem hermitianNormSq_embedState4 (α β : ℂ) :
    hermitianNormSq (embedState4 α β) = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  simp [hermitianNormSq_eq_norm_sq_add]

/-- Every embedded single-qubit state of a normalized pair `IsNormalizedQubitPair α β` has unit
Hermitian norm squared `hermitianNormSq q = 1`. -/
theorem IsEmbeddedQubitState.hermitianNormSq_eq_one {q : ℍ[ℂ]} {α β : ℂ}
    (hq : IsEmbeddedQubitState q α β) (hnorm : IsNormalizedQubitPair α β) :
    hermitianNormSq q = 1 := by
  rcases hq with rfl | rfl | rfl | rfl <;> simpa using hnorm

end BiquaternionEmbeddings

/-! ### 3. Concurrence, amplitude matrix, and canonical two-qubit Hilbert space bridges -/

section ConcurrenceAndTwoQubitBridges

/-- The $2 \times 2$ two-qubit amplitude matrix $\begin{pmatrix} q_1 & q_2 \\ q_3 & q_4
\end{pmatrix}$ of a biquaternion $q = (q_1, q_2, q_3, q_4) \in \mathbb{H}[\mathbb{C}]$. -/
def biquatAmplitudeMatrix (q : ℍ[ℂ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![q.re, q.imI], ![q.imJ, q.imK]]

theorem biquatAmplitudeMatrix_def (q : ℍ[ℂ]) :
    biquatAmplitudeMatrix q = Matrix.of ![![q.re, q.imI], ![q.imJ, q.imK]] := by rfl

/-- Complex concurrence determinant $q_1 q_4 - q_2 q_3$ of $q \in \mathbb{H}[\mathbb{C}]$. -/
def concurrenceDet (q : ℍ[ℂ]) : ℂ := q.re * q.imK - q.imI * q.imJ

theorem concurrenceDet_def (q : ℍ[ℂ]) : concurrenceDet q = q.re * q.imK - q.imI * q.imJ := by rfl
@[simp, grind =] theorem concurrenceDet_apply (q : ℍ[ℂ]) :
    concurrenceDet q = q.re * q.imK - q.imI * q.imJ := by rfl

/-- The determinant of `biquatAmplitudeMatrix q` equals `concurrenceDet q`. -/
theorem det_biquatAmplitudeMatrix (q : ℍ[ℂ]) :
    (biquatAmplitudeMatrix q).det = concurrenceDet q := by
  simp [biquatAmplitudeMatrix_def, Matrix.det_fin_two]

/-- Wootters' concurrence $C(q) = 2|q_1 q_4 - q_2 q_3|$ of $q \in \mathbb{H}[\mathbb{C}]$. -/
noncomputable def biquatConcurrence (q : ℍ[ℂ]) : ℝ := 2 * ‖concurrenceDet q‖

theorem biquatConcurrence_def (q : ℍ[ℂ]) :
    biquatConcurrence q = 2 * ‖q.re * q.imK - q.imI * q.imJ‖ := by rfl

/-- Wootters' concurrence is nonnegative for every `q : ℍ[ℂ]`. -/
theorem biquatConcurrence_nonneg (q : ℍ[ℂ]) : 0 ≤ biquatConcurrence q := by
  rw [biquatConcurrence_def]; positivity

@[simp, grind =] theorem biquatConcurrence_zero : biquatConcurrence 0 = 0 := by
  simp [biquatConcurrence_def]

@[simp, grind =] theorem biquatConcurrence_neg (q : ℍ[ℂ]) :
    biquatConcurrence (-q) = biquatConcurrence q := by simp [biquatConcurrence_def]

@[simp, grind =] theorem biquatConcurrence_complexConj (q : ℍ[ℂ]) :
    biquatConcurrence (complexConj q) = biquatConcurrence q := by
  rw [biquatConcurrence_def, biquatConcurrence_def]
  simp only [re_complexConj, imI_complexConj, imJ_complexConj, imK_complexConj,
    Complex.star_def, ← map_mul, ← map_sub, RCLike.norm_conj]

/-- Wootters' concurrence is bounded above by the Hermitian norm squared:
$C(q) = 2|q_1 q_4 - q_2 q_3| \le \|q_1\|^2 + \|q_2\|^2 + \|q_3\|^2 + \|q_4\|^2 = N_q$. -/
theorem biquatConcurrence_le_hermitianNormSq (q : ℍ[ℂ]) :
    biquatConcurrence q ≤ hermitianNormSq q := by
  rw [biquatConcurrence_def, hermitianNormSq_eq_norm_sq_add]
  have htri : ‖q.re * q.imK - q.imI * q.imJ‖ ≤ ‖q.re‖ * ‖q.imK‖ + ‖q.imI‖ * ‖q.imJ‖ := by
    calc
      ‖q.re * q.imK - q.imI * q.imJ‖ ≤ ‖q.re * q.imK‖ + ‖q.imI * q.imJ‖ := norm_sub_le _ _
      _ = ‖q.re‖ * ‖q.imK‖ + ‖q.imI‖ * ‖q.imJ‖ := by rw [norm_mul, norm_mul]
  linarith [sq_nonneg (‖q.re‖ - ‖q.imK‖), sq_nonneg (‖q.imI‖ - ‖q.imJ‖)]

/-- For any normalized biquaternion state (`hermitianNormSq q = 1`), `biquatConcurrence q ≤ 1`. -/
theorem biquatConcurrence_le_one_of_hermitianNormSq_eq_one {q : ℍ[ℂ]}
    (hq : hermitianNormSq q = 1) : biquatConcurrence q ≤ 1 := by
  simpa [hq] using biquatConcurrence_le_hermitianNormSq q

/-- A biquaternion `q : ℍ[ℂ]` is bipartite entangled when its concurrence is nonzero. -/
def IsBiquatEntangled (q : ℍ[ℂ]) : Prop := biquatConcurrence q ≠ 0

theorem isBiquatEntangled_def (q : ℍ[ℂ]) : IsBiquatEntangled q ↔ biquatConcurrence q ≠ 0 := Iff.rfl

@[simp, grind =] theorem isBiquatEntangled_iff (q : ℍ[ℂ]) :
    IsBiquatEntangled q ↔ q.re * q.imK ≠ q.imI * q.imJ := by
  rw [isBiquatEntangled_def, biquatConcurrence_def, mul_ne_zero_iff, norm_ne_zero_iff, sub_ne_zero,
    and_iff_right (by norm_num : (2 : ℝ) ≠ 0)]

/-- A biquaternion `q : ℍ[ℂ]` is separable (unentangled) when its concurrence vanishes. -/
def IsBiquatSeparable (q : ℍ[ℂ]) : Prop := biquatConcurrence q = 0

theorem isBiquatSeparable_def (q : ℍ[ℂ]) : IsBiquatSeparable q ↔ biquatConcurrence q = 0 := Iff.rfl

@[simp, grind =] theorem isBiquatSeparable_iff (q : ℍ[ℂ]) :
    IsBiquatSeparable q ↔ q.re * q.imK = q.imI * q.imJ := by
  rw [isBiquatSeparable_def, biquatConcurrence_def, mul_eq_zero, norm_eq_zero, sub_eq_zero,
    or_iff_right (by norm_num : (2 : ℝ) ≠ 0)]

/-- A biquaternion is entangled if and only if it is not separable. -/
theorem isBiquatEntangled_iff_not_isBiquatSeparable (q : ℍ[ℂ]) :
    IsBiquatEntangled q ↔ ¬IsBiquatSeparable q := by
  rw [isBiquatEntangled_iff, isBiquatSeparable_iff]

/-- A biquaternion `q : ℍ[ℂ]` is maximally entangled when its concurrence equals `1`. -/
def IsMaximallyEntangled (q : ℍ[ℂ]) : Prop := biquatConcurrence q = 1

theorem isMaximallyEntangled_def (q : ℍ[ℂ]) :
    IsMaximallyEntangled q ↔ biquatConcurrence q = 1 := Iff.rfl

@[simp, grind =] theorem isMaximallyEntangled_iff (q : ℍ[ℂ]) :
    IsMaximallyEntangled q ↔ biquatConcurrence q = 1 := Iff.rfl

/-- Every maximally entangled biquaternion state (`biquatConcurrence q = 1`) is entangled. -/
theorem IsMaximallyEntangled.isBiquatEntangled {q : ℍ[ℂ]} (hq : IsMaximallyEntangled q) :
    IsBiquatEntangled q := by
  rw [isBiquatEntangled_def, (isMaximallyEntangled_iff q).mp hq]
  exact one_ne_zero

/-- Concurrence of each of the four embedded single-qubit states vanishes. -/
@[simp, grind =] theorem biquatConcurrence_embedState1 (α β : ℂ) :
    biquatConcurrence (embedState1 α β) = 0 := by simp [biquatConcurrence_def]
@[simp, grind =] theorem biquatConcurrence_embedState2 (α β : ℂ) :
    biquatConcurrence (embedState2 α β) = 0 := by simp [biquatConcurrence_def]
@[simp, grind =] theorem biquatConcurrence_embedState3 (α β : ℂ) :
    biquatConcurrence (embedState3 α β) = 0 := by simp [biquatConcurrence_def]
@[simp, grind =] theorem biquatConcurrence_embedState4 (α β : ℂ) :
    biquatConcurrence (embedState4 α β) = 0 := by simp [biquatConcurrence_def]

/-- Every embedded single-qubit state `IsEmbeddedQubitState q α β` is separable. -/
theorem IsEmbeddedQubitState.isBiquatSeparable {q : ℍ[ℂ]} {α β : ℂ}
    (hq : IsEmbeddedQubitState q α β) : IsBiquatSeparable q := by
  rcases hq with rfl | rfl | rfl | rfl <;> simp

/-- Coordinate factorization characterization of separability: `IsBiquatSeparable q` holds iff
there exist `u₀ u₁ v₀ v₁ : ℂ` with `q = ⟨u₀ * v₀, u₀ * v₁, u₁ * v₀, u₁ * v₁⟩`. -/
theorem isBiquatSeparable_iff_exists_tensor_mul (q : ℍ[ℂ]) :
    IsBiquatSeparable q ↔
      ∃ u₀ u₁ v₀ v₁ : ℂ, q = ⟨u₀ * v₀, u₀ * v₁, u₁ * v₀, u₁ * v₁⟩ := by
  rw [isBiquatSeparable_iff]
  constructor
  · intro h
    by_cases h1 : q.re ≠ 0
    · refine ⟨1, q.imJ / q.re, q.re, q.imI, ?_⟩
      ext
      · simp
      · simp
      · simp [div_mul_cancel₀ _ h1]
      · dsimp
        rw [div_mul_eq_mul_div, mul_comm q.imJ q.imI, ← h, mul_div_cancel_left₀ _ h1]
    · push Not at h1
      by_cases h2 : q.imI ≠ 0
      · refine ⟨1, q.imK / q.imI, 0, q.imI, ?_⟩
        have h3 : q.imJ = 0 :=
          (mul_eq_zero.mp (by simpa [h1] using h.symm)).resolve_left h2
        ext <;> simp [h1, h3, div_mul_cancel₀ _ h2]
      · push Not at h2
        exact ⟨0, 1, q.imJ, q.imK, by ext <;> simp [h1, h2]⟩
  · rintro ⟨u₀, u₁, v₀, v₁, rfl⟩; ring

/-- Coordinate non-factorization characterization of entanglement: `IsBiquatEntangled q` holds iff
`q` cannot be factored as `⟨u₀ * v₀, u₀ * v₁, u₁ * v₀, u₁ * v₁⟩`. -/
theorem isBiquatEntangled_iff_not_exists_tensor_mul (q : ℍ[ℂ]) :
    IsBiquatEntangled q ↔
      ¬∃ u₀ u₁ v₀ v₁ : ℂ, q = ⟨u₀ * v₀, u₀ * v₁, u₁ * v₀, u₁ * v₁⟩ := by
  rw [isBiquatEntangled_iff_not_isBiquatSeparable, isBiquatSeparable_iff_exists_tensor_mul]

private noncomputable def biquatToTensorLinearMap :
    ℍ[ℂ] →ₗ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun q :=
    q.re • (EuclideanSpace.single 0 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 0 (1 : ℂ)) +
      q.imI • (EuclideanSpace.single 0 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 1 (1 : ℂ)) +
      q.imJ • (EuclideanSpace.single 1 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 0 (1 : ℂ)) +
      q.imK • (EuclideanSpace.single 1 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 1 (1 : ℂ))
  map_add' p q := by simp only [re_add, imI_add, imJ_add, imK_add, add_smul]; abel
  map_smul' c q := by
    simp only [re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul, RingHom.id_apply, mul_smul,
      smul_add]

private def tensorToBiquatBilin :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℍ[ℂ] :=
  LinearMap.mk₂ ℂ
    (fun u v ↦ ⟨u.ofLp 0 * v.ofLp 0, u.ofLp 0 * v.ofLp 1,
      u.ofLp 1 * v.ofLp 0, u.ofLp 1 * v.ofLp 1⟩)
    (fun u₁ u₂ v ↦ by ext <;> simp [add_mul]) (fun c u v ↦ by ext <;> simp [mul_assoc])
    (fun u v₁ v₂ ↦ by ext <;> simp [mul_add]) (fun c u v ↦ by ext <;> simp [mul_left_comm])

private lemma euclidean_fin_two_decomp (u : EuclideanSpace ℂ (Fin 2)) :
    u = u.ofLp 0 • EuclideanSpace.single 0 (1 : ℂ) +
      u.ofLp 1 • EuclideanSpace.single 1 (1 : ℂ) := by
  ext a; fin_cases a <;> simp [EuclideanSpace.single]

/-- Canonical `ℂ`-linear equivalence between biquaternions `ℍ[ℂ]` and the two-qubit tensor product
space `EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def biquatToTensorQubit :
    ℍ[ℂ] ≃ₗ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  { biquatToTensorLinearMap with
    invFun := TensorProduct.lift tensorToBiquatBilin
    left_inv := fun q ↦ by
      simp only [biquatToTensorLinearMap, map_add, map_smul,
        TensorProduct.lift.tmul, tensorToBiquatBilin, LinearMap.mk₂_apply]
      ext <;> simp [EuclideanSpace.single]
    right_inv := fun t ↦ TensorProduct.inductionOn t
      (fun u v ↦ by
        simp only [TensorProduct.lift.tmul, tensorToBiquatBilin, LinearMap.mk₂_apply,
          biquatToTensorLinearMap]
        conv_rhs => rw [euclidean_fin_two_decomp u, euclidean_fin_two_decomp v]
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_add, smul_smul, mul_comm (v.ofLp _)]
        abel)
      (fun x y hx hy ↦ by
        change biquatToTensorLinearMap (TensorProduct.lift tensorToBiquatBilin (x + y)) = x + y
        change biquatToTensorLinearMap (TensorProduct.lift tensorToBiquatBilin x) = x at hx
        change biquatToTensorLinearMap (TensorProduct.lift tensorToBiquatBilin y) = y at hy
        rw [map_add, map_add, hx, hy]) }

/-- Explicit basis expansion of `biquatToTensorQubit q`. -/
theorem biquatToTensorQubit_apply (q : ℍ[ℂ]) :
    biquatToTensorQubit q =
      q.re • (EuclideanSpace.single 0 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 0 (1 : ℂ)) +
        q.imI • (EuclideanSpace.single 0 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 1 (1 : ℂ)) +
        q.imJ • (EuclideanSpace.single 1 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 0 (1 : ℂ)) +
        q.imK • (EuclideanSpace.single 1 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 1 (1 : ℂ)) := by
  rfl

/-- Action of `biquatToTensorQubit.symm` on a pure tensor `u ⊗ₜ[ℂ] v`. -/
@[simp, grind =] theorem biquatToTensorQubit_symm_tmul (u v : EuclideanSpace ℂ (Fin 2)) :
    biquatToTensorQubit.symm (u ⊗ₜ[ℂ] v) =
      ⟨u.ofLp 0 * v.ofLp 0, u.ofLp 0 * v.ofLp 1,
        u.ofLp 1 * v.ofLp 0, u.ofLp 1 * v.ofLp 1⟩ := by rfl

/-- Tensor-product realizations of `embedState1`..`embedState4` via `qubitVec1` and `ket`. -/
theorem biquatToTensorQubit_embedState1 (α β : ℂ) :
    biquatToTensorQubit (embedState1 α β) =
      singleQubitSpaceEquiv (ket ![false]) ⊗ₜ[ℂ] singleQubitSpaceEquiv (qubitVec1 α β) := by
  rw [← biquatToTensorQubit.eq_symm_apply]
  ext <;> simp [qubitVec1_def, singleQubitIndexEquiv_symm_zero, singleQubitIndexEquiv_symm_one,
    ket_apply]

theorem biquatToTensorQubit_embedState2 (α β : ℂ) :
    biquatToTensorQubit (embedState2 α β) =
      singleQubitSpaceEquiv (ket ![true]) ⊗ₜ[ℂ] singleQubitSpaceEquiv (qubitVec1 α β) := by
  rw [← biquatToTensorQubit.eq_symm_apply]
  ext <;> simp [qubitVec1_def, singleQubitIndexEquiv_symm_zero, singleQubitIndexEquiv_symm_one,
    ket_apply]

theorem biquatToTensorQubit_embedState3 (α β : ℂ) :
    biquatToTensorQubit (embedState3 α β) =
      singleQubitSpaceEquiv (qubitVec1 α β) ⊗ₜ[ℂ] singleQubitSpaceEquiv (ket ![false]) := by
  rw [← biquatToTensorQubit.eq_symm_apply]
  ext <;> simp [qubitVec1_def, singleQubitIndexEquiv_symm_zero, singleQubitIndexEquiv_symm_one,
    ket_apply]

theorem biquatToTensorQubit_embedState4 (α β : ℂ) :
    biquatToTensorQubit (embedState4 α β) =
      singleQubitSpaceEquiv (qubitVec1 α β) ⊗ₜ[ℂ] singleQubitSpaceEquiv (ket ![true]) := by
  rw [← biquatToTensorQubit.eq_symm_apply]
  ext <;> simp [qubitVec1_def, singleQubitIndexEquiv_symm_zero, singleQubitIndexEquiv_symm_one,
    ket_apply]

/-- Canonical tensor-product characterization of separability: `IsBiquatSeparable q` holds iff
`biquatToTensorQubit q` is a pure tensor `u ⊗ₜ[ℂ] v`. -/
theorem isBiquatSeparable_iff_exists_tmul (q : ℍ[ℂ]) :
    IsBiquatSeparable q ↔
      ∃ u v : EuclideanSpace ℂ (Fin 2), biquatToTensorQubit q = u ⊗ₜ[ℂ] v := by
  rw [isBiquatSeparable_iff_exists_tensor_mul]
  constructor
  · rintro ⟨u₀, u₁, v₀, v₁, hq⟩
    refine ⟨(WithLp.equiv 2 (Fin 2 → ℂ)).symm ![u₀, u₁],
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![v₀, v₁], ?_⟩
    rw [← biquatToTensorQubit.eq_symm_apply, biquatToTensorQubit_symm_tmul]
    exact hq
  · rintro ⟨u, v, h⟩
    refine ⟨u.ofLp 0, u.ofLp 1, v.ofLp 0, v.ofLp 1, ?_⟩
    calc
      q = biquatToTensorQubit.symm (biquatToTensorQubit q) :=
        (biquatToTensorQubit.symm_apply_apply q).symm
      _ = biquatToTensorQubit.symm (u ⊗ₜ[ℂ] v) := by rw [h]
      _ = ⟨u.ofLp 0 * v.ofLp 0, u.ofLp 0 * v.ofLp 1,
            u.ofLp 1 * v.ofLp 0, u.ofLp 1 * v.ofLp 1⟩ :=
        biquatToTensorQubit_symm_tmul u v

/-- Canonical tensor-product characterization of entanglement: `IsBiquatEntangled q` holds iff
`biquatToTensorQubit q` is not a pure tensor `u ⊗ₜ[ℂ] v`. -/
theorem isBiquatEntangled_iff_not_exists_tmul (q : ℍ[ℂ]) :
    IsBiquatEntangled q ↔
      ¬∃ u v : EuclideanSpace ℂ (Fin 2), biquatToTensorQubit q = u ⊗ₜ[ℂ] v := by
  rw [isBiquatEntangled_iff_not_isBiquatSeparable, isBiquatSeparable_iff_exists_tmul]

private lemma fin_two_bool_eta (x : Fin 2 → Bool) : x = ![x 0, x 1] := by
  ext i; fin_cases i <;> rfl

/-- Canonical `ℂ`-linear equivalence between biquaternions `ℍ[ℂ]` and the two-qubit Hilbert space
`QuantumInformation.QubitSpace 2` sending `(q.re, q.imI, q.imJ, q.imK)` to the computational ket
expansion `q.re |00⟩ + q.imI |01⟩ + q.imJ |10⟩ + q.imK |11⟩`. -/
noncomputable def biquatToQubitSpace : ℍ[ℂ] ≃ₗ[ℂ] QubitSpace 2 where
  toFun q :=
    q.re • ket ![false, false] + q.imI • ket ![false, true] +
      q.imJ • ket ![true, false] + q.imK • ket ![true, true]
  map_add' p q := by simp only [re_add, imI_add, imJ_add, imK_add, add_smul]; abel
  map_smul' c q := by
    simp only [re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul, RingHom.id_apply, mul_smul,
      smul_add]
  invFun ψ :=
    ⟨ψ.ofLp ![false, false], ψ.ofLp ![false, true],
      ψ.ofLp ![true, false], ψ.ofLp ![true, true]⟩
  left_inv q := by ext <;> simp [ket_apply]
  right_inv ψ := by
    ext x; rw [fin_two_bool_eta x]; cases x 0 <;> cases x 1 <;> simp [ket_apply]

/-- Explicit computational-ket expansion of `biquatToQubitSpace q`. -/
theorem biquatToQubitSpace_apply (q : ℍ[ℂ]) :
    biquatToQubitSpace q =
      q.re • ket ![false, false] + q.imI • ket ![false, true] +
        q.imJ • ket ![true, false] + q.imK • ket ![true, true] := by rfl

/-- Inverse coordinate formula for `biquatToQubitSpace.symm`. -/
@[simp, grind =] theorem biquatToQubitSpace_symm_apply (ψ : QubitSpace 2) :
    biquatToQubitSpace.symm ψ =
      ⟨ψ.ofLp ![false, false], ψ.ofLp ![false, true],
        ψ.ofLp ![true, false], ψ.ofLp ![true, true]⟩ := by rfl

/-- The squared Hilbert-space norm on `QubitSpace 2` of `biquatToQubitSpace q` equals the
biquaternionic Hermitian norm squared `hermitianNormSq q`. -/
theorem norm_sq_biquatToQubitSpace (q : ℍ[ℂ]) :
    ‖biquatToQubitSpace q‖ ^ 2 = hermitianNormSq q := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (finTwoArrowEquiv Bool).symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, finTwoArrowEquiv_symm_apply,
    biquatToQubitSpace_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    ket_apply, hermitianNormSq_eq_norm_sq_add]
  simp; ring

/-- A biquaternion `q : ℍ[ℂ]` defines a normalized two-qubit state
`IsNormalizedState (biquatToQubitSpace q)` in `QubitSpace 2` if and only if `hermitianNormSq q = 1`.
-/
theorem isNormalizedState_biquatToQubitSpace_iff (q : ℍ[ℂ]) :
    IsNormalizedState (biquatToQubitSpace q) ↔ hermitianNormSq q = 1 := by
  rw [isNormalizedState_iff, ← norm_sq_biquatToQubitSpace]
  exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg (biquatToQubitSpace q)]⟩

end ConcurrenceAndTwoQubitBridges

/-! ### 4. Excluded states and pure-to-mixed basis products (lines 367–381) -/

section ExcludedStatesAndPureProducts

/-- Concurrence of `excludedStateA` and `excludedStateB` equals `2 * ‖α * β‖`. -/
@[simp, grind =] theorem biquatConcurrence_excludedStateA (α β : ℂ) :
    biquatConcurrence (excludedStateA α β) = 2 * ‖α * β‖ := by simp [biquatConcurrence_def]
@[simp, grind =] theorem biquatConcurrence_excludedStateB (α β : ℂ) :
    biquatConcurrence (excludedStateB α β) = 2 * ‖α * β‖ := by simp [biquatConcurrence_def]

/-- The excluded states `excludedStateA α β` and `excludedStateB α β` are entangled iff
`α ≠ 0 ∧ β ≠ 0`. -/
theorem isBiquatEntangled_excludedStateA_iff (α β : ℂ) :
    IsBiquatEntangled (excludedStateA α β) ↔ α ≠ 0 ∧ β ≠ 0 := by simp [ne_eq, not_or]
theorem isBiquatEntangled_excludedStateB_iff (α β : ℂ) :
    IsBiquatEntangled (excludedStateB α β) ↔ α ≠ 0 ∧ β ≠ 0 := by simp [ne_eq, not_or]

/-- Right-multiplication identities transforming single-coordinate basis states into two-component
embedded states (`embedState2` or `embedState1`). -/
theorem pure_re_mul_imJ_imK (α a₃ a₄ : ℂ) :
    (⟨α, 0, 0, 0⟩ : ℍ[ℂ]) * ⟨0, 0, a₃, a₄⟩ = embedState2 (α * a₃) (α * a₄) := by
  ext <;> simp [embedState2_def]
theorem pure_imI_mul_imJ_imK (α a₃ a₄ : ℂ) :
    (⟨0, α, 0, 0⟩ : ℍ[ℂ]) * ⟨0, 0, a₃, a₄⟩ = embedState2 (-α * a₄) (α * a₃) := by
  ext <;> simp [embedState2_def]
theorem pure_imJ_mul_imJ_imK (β a₃ a₄ : ℂ) :
    (⟨0, 0, β, 0⟩ : ℍ[ℂ]) * ⟨0, 0, a₃, a₄⟩ = embedState1 (-β * a₃) (β * a₄) := by
  ext <;> simp [embedState1_def]
theorem pure_imK_mul_imJ_imK (β a₃ a₄ : ℂ) :
    (⟨0, 0, 0, β⟩ : ℍ[ℂ]) * ⟨0, 0, a₃, a₄⟩ = embedState1 (-β * a₄) (-β * a₃) := by
  ext <;> simp [embedState1_def]

/-- Superposition characterizations for the output amplitudes of the four pure-to-mixed products. -/
theorem isSuperpositionQubitPair_pure_re_mul_imJ_imK (α a₃ a₄ : ℂ) :
    IsSuperpositionQubitPair (α * a₃) (α * a₄) ↔ α ≠ 0 ∧ a₃ ≠ 0 ∧ a₄ ≠ 0 := by
  simp only [isSuperpositionQubitPair_iff, mul_ne_zero_iff]; tauto
theorem isSuperpositionQubitPair_pure_imI_mul_imJ_imK (α a₃ a₄ : ℂ) :
    IsSuperpositionQubitPair (-α * a₄) (α * a₃) ↔ α ≠ 0 ∧ a₃ ≠ 0 ∧ a₄ ≠ 0 := by
  simp only [isSuperpositionQubitPair_iff, mul_ne_zero_iff, neg_ne_zero]; tauto
theorem isSuperpositionQubitPair_pure_imJ_mul_imJ_imK (β a₃ a₄ : ℂ) :
    IsSuperpositionQubitPair (-β * a₃) (β * a₄) ↔ β ≠ 0 ∧ a₃ ≠ 0 ∧ a₄ ≠ 0 := by
  simp only [isSuperpositionQubitPair_iff, mul_ne_zero_iff, neg_ne_zero]; tauto
theorem isSuperpositionQubitPair_pure_imK_mul_imJ_imK (β a₃ a₄ : ℂ) :
    IsSuperpositionQubitPair (-β * a₄) (-β * a₃) ↔ β ≠ 0 ∧ a₃ ≠ 0 ∧ a₄ ≠ 0 := by
  simp only [isSuperpositionQubitPair_iff, mul_ne_zero_iff, neg_ne_zero]; tauto

/-- When `c ≠ 0` and both `a₃ ≠ 0` and `a₄ ≠ 0`, right multiplication by `⟨0, 0, a₃, a₄⟩` maps
each of the four single-coordinate basis states `⟨c, 0, 0, 0⟩`, `⟨0, c, 0, 0⟩`, `⟨0, 0, c, 0⟩`,
and `⟨0, 0, 0, c⟩` to an embedded state (`embedState1` or `embedState2`) whose amplitudes satisfy
`IsSuperpositionQubitPair`. -/
theorem exists_isEmbeddedQubitState_superposition_of_single_coord_mul {q : ℍ[ℂ]} {c a₃ a₄ : ℂ}
    (hc : c ≠ 0) (ha₃ : a₃ ≠ 0) (ha₄ : a₄ ≠ 0)
    (hq : q = ⟨c, 0, 0, 0⟩ ∨ q = ⟨0, c, 0, 0⟩ ∨ q = ⟨0, 0, c, 0⟩ ∨ q = ⟨0, 0, 0, c⟩) :
    ∃ α' β' : ℂ, IsSuperpositionQubitPair α' β' ∧
      (q * ⟨0, 0, a₃, a₄⟩ = embedState1 α' β' ∨ q * ⟨0, 0, a₃, a₄⟩ = embedState2 α' β') ∧
      IsEmbeddedQubitState (q * ⟨0, 0, a₃, a₄⟩) α' β' := by
  rcases hq with rfl | rfl | rfl | rfl
  · refine ⟨c * a₃, c * a₄, ?_, Or.inr (pure_re_mul_imJ_imK c a₃ a₄),
      Or.inr (Or.inl (pure_re_mul_imJ_imK c a₃ a₄))⟩
    exact (isSuperpositionQubitPair_pure_re_mul_imJ_imK c a₃ a₄).mpr ⟨hc, ha₃, ha₄⟩
  · refine ⟨-c * a₄, c * a₃, ?_, Or.inr (pure_imI_mul_imJ_imK c a₃ a₄),
      Or.inr (Or.inl (pure_imI_mul_imJ_imK c a₃ a₄))⟩
    exact (isSuperpositionQubitPair_pure_imI_mul_imJ_imK c a₃ a₄).mpr ⟨hc, ha₃, ha₄⟩
  · refine ⟨-c * a₃, c * a₄, ?_, Or.inl (pure_imJ_mul_imJ_imK c a₃ a₄),
      Or.inl (pure_imJ_mul_imJ_imK c a₃ a₄)⟩
    exact (isSuperpositionQubitPair_pure_imJ_mul_imJ_imK c a₃ a₄).mpr ⟨hc, ha₃, ha₄⟩
  · refine ⟨-c * a₄, -c * a₃, ?_, Or.inl (pure_imK_mul_imJ_imK c a₃ a₄),
      Or.inl (pure_imK_mul_imJ_imK c a₃ a₄)⟩
    exact (isSuperpositionQubitPair_pure_imK_mul_imJ_imK c a₃ a₄).mpr ⟨hc, ha₃, ha₄⟩

end ExcludedStatesAndPureProducts

end Papers.arxiv_2111_05640
