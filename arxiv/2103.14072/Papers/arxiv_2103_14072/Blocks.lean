module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Loučka, Petr Vašík, "On
   multi-conditioned conic fitting in Geometric algebra for conics", arXiv:2103.14072,
   https://arxiv.org/abs/2103.14072. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14072.GAC
public import Papers.arxiv_2103_14072.QuadraticOpt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Decompositions and Matrix Operators for GAC Conic Fitting

This module defines the four constrained IPNS conic families, the corresponding block
decompositions of the GAC data matrix `P = gacDataMatrix pts`, the reduced data matrices
(`6 × 6`, `5 × 5`, `4 × 4`, `3 × 3`), and the four matrix operators (`Pcon`, `PconAl`,
`PconCentred`, `PconAlCentred`) together with their positive-definiteness inheritance and
quadratic-form reduction identities, all under standard Lean axioms.

## Main Definitions

- Conic classes & constructors: `IsAlignedIPNSConic`, `IsCentredIPNSConic`,
  `IsAlignedCentredIPNSConic`, `gacGeneralConic`, `gacAlignedConic`, `gacCentredConic`,
  `gacAlignedCentredConic`.
- Data-matrix subblocks: `dataBlockP0`, `dataBlockP1`, `dataBlockPc`, `p0Al`, `dataBlockP0Al`,
  `dataBlockP1Al`, `dataBlockP1Centred`, `dataBlockPcCentred`, `dataBlockP1AlCentred`.
- Reduced data matrices: `reducedDataMatrix`, `reducedAlignedDataMatrix`,
  `reducedCentredDataMatrix`, `reducedAlignedCentredDataMatrix`.
- Matrix operators & `w`-recovery maps: `Pcon`, `generalW`, `PconAl`, `alignedW`,
  `PconCentred`, `centredW`, `PconAlCentred`, `alignedCentredW`.
-/

namespace Papers.arxiv_2103_14072

open Matrix

public section

noncomputable section

/-! ## Section 1: Conic Families and Constructors -/

/-- Predicate for an axes-aligned IPNS conic (`Q 0 = 0`, `Q 6 = 0`, `Q 7 = 0`). -/
def IsAlignedIPNSConic (Q : Fin 8 → ℝ) : Prop :=
  IsIPNSConic Q ∧ Q 0 = 0

/-- Definitional equation for `IsAlignedIPNSConic`. -/
theorem isAlignedIPNSConic_def :
    IsAlignedIPNSConic = fun Q : Fin 8 → ℝ ↦ IsIPNSConic Q ∧ Q 0 = 0 := by rfl

/-- Characterization of `IsAlignedIPNSConic`. -/
@[simp]
theorem isAlignedIPNSConic_iff (Q : Fin 8 → ℝ) :
    IsAlignedIPNSConic Q ↔ IsIPNSConic Q ∧ Q 0 = 0 := Iff.rfl

/-- Predicate for an origin-centred IPNS conic (`Q 3 = 0`, `Q 4 = 0`, `Q 6 = 0`, `Q 7 = 0`). -/
def IsCentredIPNSConic (Q : Fin 8 → ℝ) : Prop :=
  IsIPNSConic Q ∧ Q 3 = 0 ∧ Q 4 = 0

/-- Definitional equation for `IsCentredIPNSConic`. -/
theorem isCentredIPNSConic_def :
    IsCentredIPNSConic = fun Q : Fin 8 → ℝ ↦ IsIPNSConic Q ∧ Q 3 = 0 ∧ Q 4 = 0 := by rfl

/-- Characterization of `IsCentredIPNSConic`. -/
@[simp]
theorem isCentredIPNSConic_iff (Q : Fin 8 → ℝ) :
    IsCentredIPNSConic Q ↔ IsIPNSConic Q ∧ Q 3 = 0 ∧ Q 4 = 0 := Iff.rfl

/-- Predicate for an axes-aligned origin-centred IPNS conic
(`Q 0 = 0`, `Q 3 = 0`, `Q 4 = 0`, `Q 6 = 0`, `Q 7 = 0`). -/
def IsAlignedCentredIPNSConic (Q : Fin 8 → ℝ) : Prop :=
  IsIPNSConic Q ∧ Q 0 = 0 ∧ Q 3 = 0 ∧ Q 4 = 0

/-- Definitional equation for `IsAlignedCentredIPNSConic`. -/
theorem isAlignedCentredIPNSConic_def :
    IsAlignedCentredIPNSConic =
      fun Q : Fin 8 → ℝ ↦ IsIPNSConic Q ∧ Q 0 = 0 ∧ Q 3 = 0 ∧ Q 4 = 0 := by rfl

/-- Characterization of `IsAlignedCentredIPNSConic`. -/
@[simp]
theorem isAlignedCentredIPNSConic_iff (Q : Fin 8 → ℝ) :
    IsAlignedCentredIPNSConic Q ↔ IsIPNSConic Q ∧ Q 0 = 0 ∧ Q 3 = 0 ∧ Q 4 = 0 := Iff.rfl

/-- Constructor for a general IPNS conic `Q = (w, v, 0, 0)ᵀ`. -/
def gacGeneralConic (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) : Fin 8 → ℝ :=
  ![w 0, w 1, v 0, v 1, v 2, v 3, 0, 0]

/-- Definitional equation for `gacGeneralConic`. -/
theorem gacGeneralConic_def (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacGeneralConic w v = ![w 0, w 1, v 0, v 1, v 2, v 3, 0, 0] := by rfl

/-- Coordinate access for `gacGeneralConic`. -/
@[simp] theorem gacGeneralConic_zero (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacGeneralConic w v 0 = w 0 := by rfl
/-- Coordinate 1 of `gacGeneralConic`. -/
@[simp] theorem gacGeneralConic_one (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacGeneralConic w v 1 = w 1 := by rfl
/-- Coordinate 2 of `gacGeneralConic`. -/
@[simp] theorem gacGeneralConic_two (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacGeneralConic w v 2 = v 0 := by rfl
/-- Coordinate 3 of `gacGeneralConic`. -/
@[simp] theorem gacGeneralConic_three (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacGeneralConic w v 3 = v 1 := by rfl
/-- Coordinate 4 of `gacGeneralConic`. -/
@[simp] theorem gacGeneralConic_four (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacGeneralConic w v 4 = v 2 := by rfl
/-- Coordinate 5 of `gacGeneralConic`. -/
@[simp] theorem gacGeneralConic_five (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacGeneralConic w v 5 = v 3 := by rfl
/-- Coordinate 6 of `gacGeneralConic`. -/
@[simp] theorem gacGeneralConic_six (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacGeneralConic w v 6 = 0 := by rfl
/-- Coordinate 7 of `gacGeneralConic`. -/
@[simp] theorem gacGeneralConic_seven (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacGeneralConic w v 7 = 0 := by rfl

/-- Every `gacGeneralConic w v` is an IPNS conic. -/
theorem isIPNSConic_gacGeneralConic (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    IsIPNSConic (gacGeneralConic w v) :=
  (isIPNSConic_iff _).mpr ⟨rfl, rfl⟩

/-- Decomposition of an arbitrary IPNS conic into `(w, v)`. -/
theorem eq_gacGeneralConic_of_isIPNSConic {Q : Fin 8 → ℝ} (hQ : IsIPNSConic Q) :
    Q = gacGeneralConic ![Q 0, Q 1] ![Q 2, Q 3, Q 4, Q 5] := by
  rcases (isIPNSConic_iff Q).mp hQ with ⟨h6, h7⟩
  ext i
  fin_cases i <;> simp [h6, h7]

/-- Constructor for an axes-aligned IPNS conic `Q^{al} = (0, w, v, 0, 0)ᵀ`. -/
def gacAlignedConic (w : ℝ) (v : Fin 4 → ℝ) : Fin 8 → ℝ :=
  ![0, w, v 0, v 1, v 2, v 3, 0, 0]

/-- Definitional equation for `gacAlignedConic`. -/
theorem gacAlignedConic_def (w : ℝ) (v : Fin 4 → ℝ) :
    gacAlignedConic w v = ![0, w, v 0, v 1, v 2, v 3, 0, 0] := by rfl

/-- Every `gacAlignedConic w v` is an axes-aligned IPNS conic. -/
theorem isAlignedIPNSConic_gacAlignedConic (w : ℝ) (v : Fin 4 → ℝ) :
    IsAlignedIPNSConic (gacAlignedConic w v) :=
  ⟨(isIPNSConic_iff _).mpr ⟨rfl, rfl⟩, rfl⟩

/-- Decomposition of an arbitrary axes-aligned IPNS conic into `(w, v)`. -/
theorem eq_gacAlignedConic_of_isAligned {Q : Fin 8 → ℝ} (hQ : IsAlignedIPNSConic Q) :
    Q = gacAlignedConic (Q 1) ![Q 2, Q 3, Q 4, Q 5] := by
  rcases hQ with ⟨hIPNS, h0⟩
  rcases (isIPNSConic_iff Q).mp hIPNS with ⟨h6, h7⟩
  ext i
  fin_cases i <;> simp [gacAlignedConic_def, h0, h6, h7]

/-- Constructor for an origin-centred IPNS conic `Q^0 = (w 0, w 1, v0 0, 0, 0, v0 1, 0, 0)ᵀ`. -/
def gacCentredConic (w : Fin 2 → ℝ) (v0 : Fin 2 → ℝ) : Fin 8 → ℝ :=
  ![w 0, w 1, v0 0, 0, 0, v0 1, 0, 0]

/-- Definitional equation for `gacCentredConic`. -/
theorem gacCentredConic_def (w : Fin 2 → ℝ) (v0 : Fin 2 → ℝ) :
    gacCentredConic w v0 = ![w 0, w 1, v0 0, 0, 0, v0 1, 0, 0] := by rfl

/-- Every `gacCentredConic w v0` is an origin-centred IPNS conic. -/
theorem isCentredIPNSConic_gacCentredConic (w : Fin 2 → ℝ) (v0 : Fin 2 → ℝ) :
    IsCentredIPNSConic (gacCentredConic w v0) :=
  ⟨(isIPNSConic_iff _).mpr ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Decomposition of an arbitrary origin-centred IPNS conic into `(w, v0)`. -/
theorem eq_gacCentredConic_of_isCentred {Q : Fin 8 → ℝ} (hQ : IsCentredIPNSConic Q) :
    Q = gacCentredConic ![Q 0, Q 1] ![Q 2, Q 5] := by
  rcases hQ with ⟨hIPNS, h3, h4⟩
  rcases (isIPNSConic_iff Q).mp hIPNS with ⟨h6, h7⟩
  ext i
  fin_cases i <;> simp [gacCentredConic_def, h3, h4, h6, h7]

/-- Constructor for an axes-aligned origin-centred IPNS conic
`Q^{al,0} = (0, w, v0 0, 0, 0, v0 1, 0, 0)ᵀ`. -/
def gacAlignedCentredConic (w : ℝ) (v0 : Fin 2 → ℝ) : Fin 8 → ℝ :=
  ![0, w, v0 0, 0, 0, v0 1, 0, 0]

/-- Definitional equation for `gacAlignedCentredConic`. -/
theorem gacAlignedCentredConic_def (w : ℝ) (v0 : Fin 2 → ℝ) :
    gacAlignedCentredConic w v0 = ![0, w, v0 0, 0, 0, v0 1, 0, 0] := by rfl

/-- Every `gacAlignedCentredConic w v0` is an axes-aligned origin-centred IPNS conic. -/
theorem isAlignedCentredIPNSConic_gacAlignedCentredConic (w : ℝ) (v0 : Fin 2 → ℝ) :
    IsAlignedCentredIPNSConic (gacAlignedCentredConic w v0) :=
  ⟨(isIPNSConic_iff _).mpr ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- Decomposition of an arbitrary axes-aligned origin-centred IPNS conic into `(w, v0)`. -/
theorem eq_gacAlignedCentredConic_of_isAlignedCentred {Q : Fin 8 → ℝ}
    (hQ : IsAlignedCentredIPNSConic Q) :
    Q = gacAlignedCentredConic (Q 1) ![Q 2, Q 5] := by
  rcases hQ with ⟨hIPNS, h0, h3, h4⟩
  rcases (isIPNSConic_iff Q).mp hIPNS with ⟨h6, h7⟩
  ext i
  fin_cases i <;> simp [gacAlignedCentredConic_def, h0, h3, h4, h6, h7]

/-- `craCentredMetricMatrix` equals `J2`. -/
theorem craCentredMetricMatrix_eq_J2 : craCentredMetricMatrix = J2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [craCentredMetricMatrix_apply, J2_apply]

/-- GAC inner-product constraint for `gacGeneralConic w v`. -/
theorem gacInner_gacGeneralConic (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacInner (gacGeneralConic w v) (gacGeneralConic w v) =
      v ⬝ᵥ (craMetricMatrix *ᵥ v) := by
  rw [gacInner_ipns_eq_cra (isIPNSConic_gacGeneralConic w v)]
  have hv : (fun i : Fin 4 ↦ gacGeneralConic w v ⟨i.val + 2, by omega⟩) = v := by
    ext i; fin_cases i <;> rfl
  rw [hv]

/-- GAC inner-product constraint for `gacAlignedConic w v`. -/
theorem gacInner_gacAlignedConic (w : ℝ) (v : Fin 4 → ℝ) :
    gacInner (gacAlignedConic w v) (gacAlignedConic w v) =
      v ⬝ᵥ (craMetricMatrix *ᵥ v) := by
  rw [gacInner_ipns_eq_cra (isAlignedIPNSConic_gacAlignedConic w v).1]
  have hv : (fun i : Fin 4 ↦ gacAlignedConic w v ⟨i.val + 2, by omega⟩) = v := by
    ext i; fin_cases i <;> rfl
  rw [hv]

/-- GAC inner-product constraint for `gacCentredConic w v0`. -/
theorem gacInner_gacCentredConic (w : Fin 2 → ℝ) (v0 : Fin 2 → ℝ) :
    gacInner (gacCentredConic w v0) (gacCentredConic w v0) =
      v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) := by
  have hQ := isCentredIPNSConic_gacCentredConic w v0
  rw [gacInner_ipns_centred_eq_cra hQ.1 hQ.2.1 hQ.2.2]
  have hv : (![gacCentredConic w v0 2, gacCentredConic w v0 5] : Fin 2 → ℝ) = v0 := by
    ext i; fin_cases i <;> rfl
  rw [hv]

/-- GAC inner-product constraint for `gacAlignedCentredConic w v0`. -/
theorem gacInner_gacAlignedCentredConic (w : ℝ) (v0 : Fin 2 → ℝ) :
    gacInner (gacAlignedCentredConic w v0) (gacAlignedCentredConic w v0) =
      v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) := by
  have hQ := isAlignedCentredIPNSConic_gacAlignedCentredConic w v0
  rw [gacInner_ipns_centred_eq_cra hQ.1 hQ.2.2.1 hQ.2.2.2]
  have hv :
      (![gacAlignedCentredConic w v0 2, gacAlignedCentredConic w v0 5] : Fin 2 → ℝ) = v0 := by
    ext i; fin_cases i <;> rfl
  rw [hv]

/-! ## Section 2: Data-Matrix Subblocks and Reduced Data Matrices -/

/-- Index map `{0, 1} ↪ Fin 8` picking the origin-centred CRA coordinates `(2, 5)`. -/
def centredIdx (i : Fin 2) : Fin 8 :=
  if i = 0 then 2 else 5

/-- Entrywise values of `centredIdx`. -/
@[simp] theorem centredIdx_zero : centredIdx 0 = 2 := by rfl
/-- Second value of `centredIdx`. -/
@[simp] theorem centredIdx_one : centredIdx 1 = 5 := by rfl

/-- The `2 × 2` top-left subblock `P_0` of `gacDataMatrix pts` (indices `0, 1`). -/
def dataBlockP0 {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ gacDataMatrix pts ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

/-- Entrywise evaluation of `dataBlockP0`. -/
@[simp]
theorem dataBlockP0_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 2) :
    dataBlockP0 pts i j = gacDataMatrix pts ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by rfl

/-- The `2 × 4` off-diagonal subblock `P_1` of `gacDataMatrix pts` (rows `0, 1`, cols `2..5`). -/
def dataBlockP1 {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ gacDataMatrix pts ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩

/-- Entrywise evaluation of `dataBlockP1`. -/
@[simp]
theorem dataBlockP1_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i : Fin 2) (j : Fin 4) :
    dataBlockP1 pts i j = gacDataMatrix pts ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩ := by rfl

/-- The `4 × 4` CRA subblock `P_c` of `gacDataMatrix pts` (indices `2..5`). -/
def dataBlockPc {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ gacDataMatrix pts ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩

/-- Entrywise evaluation of `dataBlockPc`. -/
@[simp]
theorem dataBlockPc_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 4) :
    dataBlockPc pts i j = gacDataMatrix pts ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ := by rfl

/-- The scalar `P_0^{al} = p_{22} = gacDataMatrix pts 1 1`. -/
def p0Al {N : ℕ} (pts : Fin N → ℝ × ℝ) : ℝ :=
  gacDataMatrix pts 1 1

/-- Definitional equation for `p0Al`. -/
@[simp]
theorem p0Al_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) : p0Al pts = gacDataMatrix pts 1 1 := by rfl

/-- The `1 × 1` subblock `P_0^{al}` of `gacDataMatrix pts` (row `1`, col `1`). -/
def dataBlockP0Al {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ p0Al pts

/-- Entrywise evaluation of `dataBlockP0Al`. -/
@[simp]
theorem dataBlockP0Al_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 1) :
    dataBlockP0Al pts i j = p0Al pts := by rfl

/-- The `1 × 4` subblock `P_1^{al}` of `gacDataMatrix pts` (row `1`, cols `2..5`). -/
def dataBlockP1Al {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j ↦ gacDataMatrix pts 1 ⟨j.val + 2, by omega⟩

/-- Entrywise evaluation of `dataBlockP1Al`. -/
@[simp]
theorem dataBlockP1Al_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i : Fin 1) (j : Fin 4) :
    dataBlockP1Al pts i j = gacDataMatrix pts 1 ⟨j.val + 2, by omega⟩ := by rfl

/-- The `2 × 2` subblock `P_1^0` of `gacDataMatrix pts` (rows `0, 1`, cols `2, 5`). -/
def dataBlockP1Centred {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ gacDataMatrix pts ⟨i.val, by omega⟩ (centredIdx j)

/-- Entrywise evaluation of `dataBlockP1Centred`. -/
@[simp]
theorem dataBlockP1Centred_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 2) :
    dataBlockP1Centred pts i j = gacDataMatrix pts ⟨i.val, by omega⟩ (centredIdx j) := by rfl

/-- The `2 × 2` subblock `P_c^0` of `gacDataMatrix pts` (rows/cols `2, 5`). -/
def dataBlockPcCentred {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ gacDataMatrix pts (centredIdx i) (centredIdx j)

/-- Entrywise evaluation of `dataBlockPcCentred`. -/
@[simp]
theorem dataBlockPcCentred_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 2) :
    dataBlockPcCentred pts i j = gacDataMatrix pts (centredIdx i) (centredIdx j) := by rfl

/-- The `1 × 2` subblock `P_1^{al,0}` of `gacDataMatrix pts` (row `1`, cols `2, 5`). -/
def dataBlockP1AlCentred {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ gacDataMatrix pts 1 (centredIdx j)

/-- Entrywise evaluation of `dataBlockP1AlCentred`. -/
@[simp]
theorem dataBlockP1AlCentred_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i : Fin 1) (j : Fin 2) :
    dataBlockP1AlCentred pts i j = gacDataMatrix pts 1 (centredIdx j) := by rfl

/-- The reduced `6 × 6` data matrix `P̂` (top-left `6 × 6` principal submatrix of `P`). -/
def reducedDataMatrix {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ gacDataMatrix pts ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

/-- Entrywise evaluation of `reducedDataMatrix`. -/
@[simp]
theorem reducedDataMatrix_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 6) :
    reducedDataMatrix pts i j = gacDataMatrix pts ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by rfl

/-- The reduced `5 × 5` axes-aligned data matrix `P̂^{al}` (indices `1..5` of `P`). -/
def reducedAlignedDataMatrix {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ gacDataMatrix pts ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩

/-- Entrywise evaluation of `reducedAlignedDataMatrix`. -/
@[simp]
theorem reducedAlignedDataMatrix_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 5) :
    reducedAlignedDataMatrix pts i j =
      gacDataMatrix pts ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by rfl

/-- Index map `Fin 4 ↪ Fin 8` picking the origin-centred coordinates `(0, 1, 2, 5)`. -/
def centredFullIdx (i : Fin 4) : Fin 8 :=
  ![0, 1, 2, 5] i

/-- Values of `centredFullIdx`. -/
@[simp] theorem centredFullIdx_zero : centredFullIdx 0 = 0 := by rfl
/-- Second value of `centredFullIdx`. -/
@[simp] theorem centredFullIdx_one : centredFullIdx 1 = 1 := by rfl
/-- Third value of `centredFullIdx`. -/
@[simp] theorem centredFullIdx_two : centredFullIdx 2 = 2 := by rfl
/-- Fourth value of `centredFullIdx`. -/
@[simp] theorem centredFullIdx_three : centredFullIdx 3 = 5 := by rfl

/-- The reduced `4 × 4` origin-centred data matrix `P̂^0` (indices `0, 1, 2, 5` of `P`). -/
def reducedCentredDataMatrix {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ gacDataMatrix pts (centredFullIdx i) (centredFullIdx j)

/-- Entrywise evaluation of `reducedCentredDataMatrix`. -/
@[simp]
theorem reducedCentredDataMatrix_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 4) :
    reducedCentredDataMatrix pts i j =
      gacDataMatrix pts (centredFullIdx i) (centredFullIdx j) := by rfl

/-- Index map `Fin 3 ↪ Fin 8` picking the axes-aligned origin-centred coordinates `(1, 2, 5)`. -/
def alignedCentredFullIdx (i : Fin 3) : Fin 8 :=
  ![1, 2, 5] i

/-- Values of `alignedCentredFullIdx`. -/
@[simp] theorem alignedCentredFullIdx_zero : alignedCentredFullIdx 0 = 1 := by rfl
/-- Second value of `alignedCentredFullIdx`. -/
@[simp] theorem alignedCentredFullIdx_one : alignedCentredFullIdx 1 = 2 := by rfl
/-- Third value of `alignedCentredFullIdx`. -/
@[simp] theorem alignedCentredFullIdx_two : alignedCentredFullIdx 2 = 5 := by rfl

/-- The reduced `3 × 3` axes-aligned origin-centred data matrix `P̂^{al,0}`
(indices `1, 2, 5` of `P`). -/
def reducedAlignedCentredDataMatrix {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ gacDataMatrix pts (alignedCentredFullIdx i) (alignedCentredFullIdx j)

/-- Entrywise evaluation of `reducedAlignedCentredDataMatrix`. -/
@[simp]
theorem reducedAlignedCentredDataMatrix_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 3) :
    reducedAlignedCentredDataMatrix pts i j =
      gacDataMatrix pts (alignedCentredFullIdx i) (alignedCentredFullIdx j) := by rfl

/-! ## Section 3: Matrix Operators and `w`-Recovery Maps -/

/-- The `4 × 4` matrix operator `P_{con} = B_c (P_c - P_1ᵀ P_0⁻¹ P_1)` (Proposition 1). -/
def Pcon {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  craMetricMatrix * schurMatrix (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts)

/-- Definitional equation for `Pcon`. -/
theorem Pcon_def {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    Pcon pts =
      craMetricMatrix * schurMatrix (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts) := by
  rfl

/-- Recovery map `w = -P_0⁻¹ P_1 v` for general conics (Proposition 1). -/
def generalW {N : ℕ} (pts : Fin N → ℝ × ℝ) (v : Fin 4 → ℝ) : Fin 2 → ℝ :=
  -((dataBlockP0 pts)⁻¹ *ᵥ (dataBlockP1 pts *ᵥ v))

/-- Definitional equation for `generalW`. -/
theorem generalW_def {N : ℕ} (pts : Fin N → ℝ × ℝ) (v : Fin 4 → ℝ) :
    generalW pts v = -((dataBlockP0 pts)⁻¹ *ᵥ (dataBlockP1 pts *ᵥ v)) := by rfl

/-- The `4 × 4` matrix operator `P_{con}^{al} = B_c (P_c - (P_1^{al})ᵀ (P_0^{al})⁻¹ P_1^{al})`
(Proposition 2). -/
def PconAl {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  craMetricMatrix * schurMatrix (dataBlockP0Al pts) (dataBlockP1Al pts) (dataBlockPc pts)

/-- Definitional equation for `PconAl`. -/
theorem PconAl_def {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    PconAl pts =
      craMetricMatrix * schurMatrix (dataBlockP0Al pts) (dataBlockP1Al pts) (dataBlockPc pts) := by
  rfl

/-- Scalar recovery map `w^{al} = -(P_0^{al})⁻¹ (P_1^{al} v)` (Proposition 2). -/
def alignedW {N : ℕ} (pts : Fin N → ℝ × ℝ) (v : Fin 4 → ℝ) : ℝ :=
  -((p0Al pts)⁻¹ * ((fun j : Fin 4 ↦ gacDataMatrix pts 1 ⟨j.val + 2, by omega⟩) ⬝ᵥ v))

/-- Definitional equation for `alignedW`. -/
theorem alignedW_def {N : ℕ} (pts : Fin N → ℝ × ℝ) (v : Fin 4 → ℝ) :
    alignedW pts v =
      -((p0Al pts)⁻¹ * ((fun j : Fin 4 ↦ gacDataMatrix pts 1 ⟨j.val + 2, by omega⟩) ⬝ᵥ v)) := by
  rfl

/-- The `2 × 2` matrix operator `P_{con}^0 = B_c^0 (P_c^0 - (P_1^0)ᵀ P_0⁻¹ P_1^0)`
(Propositions 3 and 4). -/
def PconCentred {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  craCentredMetricMatrix *
    schurMatrix (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts)

/-- Definitional equation for `PconCentred`. -/
theorem PconCentred_def {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    PconCentred pts =
      craCentredMetricMatrix *
        schurMatrix (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts) := by rfl

/-- Recovery map `w = -P_0⁻¹ P_1^0 v^0` for origin-centred conics (Propositions 3 and 4). -/
def centredW {N : ℕ} (pts : Fin N → ℝ × ℝ) (v0 : Fin 2 → ℝ) : Fin 2 → ℝ :=
  -((dataBlockP0 pts)⁻¹ *ᵥ (dataBlockP1Centred pts *ᵥ v0))

/-- Definitional equation for `centredW`. -/
theorem centredW_def {N : ℕ} (pts : Fin N → ℝ × ℝ) (v0 : Fin 2 → ℝ) :
    centredW pts v0 = -((dataBlockP0 pts)⁻¹ *ᵥ (dataBlockP1Centred pts *ᵥ v0)) := by rfl

/-- The `2 × 2` matrix operator
`P_{con}^{al,0} = B_c^0 (P_c^0 - (P_1^{al,0})ᵀ (P_0^{al})⁻¹ P_1^{al,0})`
(Propositions 6 and 7). -/
def PconAlCentred {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  craCentredMetricMatrix *
    schurMatrix (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)

/-- Definitional equation for `PconAlCentred`. -/
theorem PconAlCentred_def {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    PconAlCentred pts =
      craCentredMetricMatrix *
        schurMatrix (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts) := by
  rfl

/-- Scalar recovery map `w^{al} = -(P_0^{al})⁻¹ (P_1^{al,0} v^0)` (Propositions 6 and 7). -/
def alignedCentredW {N : ℕ} (pts : Fin N → ℝ × ℝ) (v0 : Fin 2 → ℝ) : ℝ :=
  -((p0Al pts)⁻¹ * (gacDataMatrix pts 1 2 * v0 0 + gacDataMatrix pts 1 5 * v0 1))

/-- Definitional equation for `alignedCentredW`. -/
theorem alignedCentredW_def {N : ℕ} (pts : Fin N → ℝ × ℝ) (v0 : Fin 2 → ℝ) :
    alignedCentredW pts v0 =
      -((p0Al pts)⁻¹ * (gacDataMatrix pts 1 2 * v0 0 + gacDataMatrix pts 1 5 * v0 1)) := by rfl

/-- `1 × 1` matrix inverse formula for `dataBlockP0Al`. -/
theorem dataBlockP0Al_inv_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 1) :
    (dataBlockP0Al pts)⁻¹ i j = (p0Al pts)⁻¹ := by
  fin_cases i; fin_cases j
  rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
  simp [dataBlockP0Al_apply]

/-- Matrix-vector form of `alignedW`. -/
theorem alignedW_eq_neg_inv_mulVec {N : ℕ} (pts : Fin N → ℝ × ℝ) (v : Fin 4 → ℝ) :
    (fun _ : Fin 1 ↦ alignedW pts v) =
      -((dataBlockP0Al pts)⁻¹ *ᵥ (dataBlockP1Al pts *ᵥ v)) := by
  ext i
  fin_cases i
  simp only [Pi.neg_apply, alignedW_def, mulVec, dotProduct, Fin.sum_univ_one,
    dataBlockP0Al_inv_apply, dataBlockP1Al_apply, p0Al_apply]

/-- Matrix-vector form of `alignedCentredW`. -/
theorem alignedCentredW_eq_neg_inv_mulVec {N : ℕ} (pts : Fin N → ℝ × ℝ) (v0 : Fin 2 → ℝ) :
    (fun _ : Fin 1 ↦ alignedCentredW pts v0) =
      -((dataBlockP0Al pts)⁻¹ *ᵥ (dataBlockP1AlCentred pts *ᵥ v0)) := by
  ext i
  fin_cases i
  simp only [Pi.neg_apply, alignedCentredW_def, mulVec, dotProduct, Fin.sum_univ_one,
    Fin.sum_univ_two, dataBlockP0Al_inv_apply, dataBlockP1AlCentred_apply, centredIdx_zero,
    centredIdx_one, p0Al_apply]

/-! ## Section 4: Block Quadratic-Form Reductions and `PosDef` Inheritance -/

/-- Exact symmetry helper for `gacDataMatrix`. -/
private theorem gacDataMatrix_symm_entry {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 8) :
    gacDataMatrix pts j i = gacDataMatrix pts i j :=
  congrFun (congrFun (gacDataMatrix_isSymm pts) i) j

/-- Objective cost of `gacGeneralConic w v` equals `blockQuadForm P_0 P_1 P_c w v`. -/
theorem gacCost_general_eq_blockQuadForm {N : ℕ} (pts : Fin N → ℝ × ℝ)
    (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacCost pts (gacGeneralConic w v) =
      blockQuadForm (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts) w v := by
  rw [gacCost_eq_quadForm, blockQuadForm_apply]
  have hsym := gacDataMatrix_symm_entry pts
  have h3 : (3 : Fin 4).val = 3 := rfl
  simp only [dotProduct, mulVec, Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_two,
    gacGeneralConic_zero, gacGeneralConic_one, gacGeneralConic_two, gacGeneralConic_three,
    gacGeneralConic_four, gacGeneralConic_five, gacGeneralConic_six, gacGeneralConic_seven,
    dataBlockP0_apply, dataBlockP1_apply, dataBlockPc_apply, Fin.isValue]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.reduceFinMk, Nat.zero_add,
    Nat.reduceAdd, Fin.zero_eta, Fin.mk_one]
  simp only [hsym 2 0, hsym 3 0, hsym 4 0, hsym 5 0, hsym 2 1, hsym 3 1, hsym 4 1, hsym 5 1]
  ring

/-- Objective cost of `gacAlignedConic w v` equals
`blockQuadForm P_0^{al} P_1^{al} P_c (fun _ ↦ w) v`. -/
theorem gacCost_aligned_eq_blockQuadForm {N : ℕ} (pts : Fin N → ℝ × ℝ)
    (w : ℝ) (v : Fin 4 → ℝ) :
    gacCost pts (gacAlignedConic w v) =
      blockQuadForm (dataBlockP0Al pts) (dataBlockP1Al pts) (dataBlockPc pts) (fun _ ↦ w) v := by
  rw [gacCost_eq_quadForm, blockQuadForm_apply]
  have hsym := gacDataMatrix_symm_entry pts
  have h3 : (3 : Fin 4).val = 3 := rfl
  simp only [dotProduct, mulVec, Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_one,
    gacAlignedConic_def, cons_val_zero, cons_val_one, cons_val, dataBlockP0Al_apply, p0Al_apply,
    dataBlockP1Al_apply, dataBlockPc_apply, Fin.isValue]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.reduceFinMk, Nat.zero_add,
    Nat.reduceAdd]
  simp only [hsym 2 1, hsym 3 1, hsym 4 1, hsym 5 1]
  ring

/-- Objective cost of `gacCentredConic w v0` equals `blockQuadForm P_0 P_1^0 P_c^0 w v0`. -/
theorem gacCost_centred_eq_blockQuadForm {N : ℕ} (pts : Fin N → ℝ × ℝ)
    (w : Fin 2 → ℝ) (v0 : Fin 2 → ℝ) :
    gacCost pts (gacCentredConic w v0) =
      blockQuadForm (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts) w v0 := by
  rw [gacCost_eq_quadForm, blockQuadForm_apply]
  have hsym := gacDataMatrix_symm_entry pts
  simp only [dotProduct, mulVec, Fin.sum_univ_eight, Fin.sum_univ_two, gacCentredConic_def,
    cons_val_zero, cons_val_one, cons_val, dataBlockP0_apply, dataBlockP1Centred_apply,
    dataBlockPcCentred_apply, centredIdx_zero, centredIdx_one, Fin.isValue]
  simp only [Fin.val_zero, Fin.val_one, Fin.zero_eta, Fin.mk_one]
  simp only [hsym 2 0, hsym 5 0, hsym 2 1, hsym 5 1]
  ring

/-- Objective cost of `gacAlignedCentredConic w v0` equals
`blockQuadForm P_0^{al} P_1^{al,0} P_c^0 (fun _ ↦ w) v0`. -/
theorem gacCost_aligned_centred_eq_blockQuadForm {N : ℕ} (pts : Fin N → ℝ × ℝ)
    (w : ℝ) (v0 : Fin 2 → ℝ) :
    gacCost pts (gacAlignedCentredConic w v0) =
      blockQuadForm (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)
        (fun _ ↦ w) v0 := by
  rw [gacCost_eq_quadForm, blockQuadForm_apply]
  have hsym := gacDataMatrix_symm_entry pts
  simp only [dotProduct, mulVec, Fin.sum_univ_eight, Fin.sum_univ_two, Fin.sum_univ_one,
    gacAlignedCentredConic_def, cons_val_zero, cons_val_one, cons_val, dataBlockP0Al_apply,
    p0Al_apply, dataBlockP1AlCentred_apply, dataBlockPcCentred_apply, centredIdx_zero,
    centredIdx_one, Fin.isValue]
  simp only [hsym 2 1, hsym 5 1]
  ring

/-- Helper: principal submatrix of a positive-definite real matrix along an injective index map
is positive definite. -/
private theorem submatrix_posDef_of_injective {m n : Type*} [Finite m] [Finite n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {f : m → n} (hf : Function.Injective f) :
    (A.submatrix f f).PosDef := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    have hsym := congrFun (congrFun hA.isHermitian.eq (f i)) (f j)
    simpa [conjTranspose_apply, star_trivial, submatrix_apply] using hsym
  · let y : n → ℝ := fun k ↦ ∑ i : m, if f i = k then x i else 0
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      ext i
      have hval := congrFun hy0 (f i)
      have hsum : y (f i) = x i := by
        simp only [y]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hf.ne hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simpa [hsum] using hval
    have hquad : y ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (A.submatrix f f *ᵥ x) := by
      have hAy : ∀ k, (A *ᵥ y) k = ∑ j : m, A k (f j) * x j := by
        intro k
        simp only [mulVec, dotProduct, y, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single (f j)]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro hfj; exact absurd (Finset.mem_univ (f j)) hfj
      simp only [dotProduct, hAy, y, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (f i)]
      · simp [mulVec, dotProduct, submatrix_apply, Finset.mul_sum]
      · intro l _ hl; simp [Ne.symm hl]
      · intro hfi; exact absurd (Finset.mem_univ (f i)) hfi
    simpa [star_trivial, hquad] using hA.dotProduct_mulVec_pos hy_ne

/-- Helper: positive definiteness of `fromBlocks P0 P1 P1ᵀ Pc` from `PosDef` of a principal
submatrix indexed by an equivalence `m ⊕ n ≃ k`. -/
private theorem fromBlocks_posDef_of_equiv {m n k : Type*} [Finite m] [Finite n] [Finite k]
    {A : Matrix k k ℝ} (hA : A.PosDef) (e : m ⊕ n ≃ k)
    {P0 : Matrix m m ℝ} {P1 : Matrix m n ℝ} {Pc : Matrix n n ℝ}
    (h0 : ∀ i j, P0 i j = A (e (Sum.inl i)) (e (Sum.inl j)))
    (h1 : ∀ i j, P1 i j = A (e (Sum.inl i)) (e (Sum.inr j)))
    (hc : ∀ i j, Pc i j = A (e (Sum.inr i)) (e (Sum.inr j))) :
    (fromBlocks P0 P1 P1ᵀ Pc).PosDef := by
  have heq : fromBlocks P0 P1 P1ᵀ Pc = A.submatrix e e := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simpa [submatrix_apply] using h0 i j
    · simpa [submatrix_apply] using h1 i j
    · have hsym := congrFun (congrFun hA.isHermitian.eq (e (Sum.inr i))) (e (Sum.inl j))
      simp only [fromBlocks_apply₂₁, transpose_apply, submatrix_apply, h1]
      simpa [conjTranspose_apply, star_trivial] using hsym
    · simpa [submatrix_apply] using hc i j
  rw [heq]
  exact submatrix_posDef_of_injective hA e.injective

/-- Positive definiteness of `reducedDataMatrix pts` implies positive definiteness of
`dataBlockP0 pts` and the general Schur complement `schurMatrix P_0 P_1 P_c`. -/
theorem general_blocks_posDef {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef) :
    (dataBlockP0 pts).PosDef ∧
      (schurMatrix (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts)).PosDef := by
  have hB : (fromBlocks (dataBlockP0 pts) (dataBlockP1 pts)
      (dataBlockP1 pts)ᵀ (dataBlockPc pts)).PosDef :=
    fromBlocks_posDef_of_equiv hP (finSumFinEquiv (m := 2) (n := 4))
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
  exact schurMatrix_posDef_of_block_posDef hB

/-- Positive definiteness of `reducedAlignedDataMatrix pts` implies positive definiteness of
`dataBlockP0Al pts` (hence `0 < p0Al pts`) and the aligned Schur complement. -/
theorem aligned_blocks_posDef {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedAlignedDataMatrix pts).PosDef) :
    (dataBlockP0Al pts).PosDef ∧
      (schurMatrix (dataBlockP0Al pts) (dataBlockP1Al pts) (dataBlockPc pts)).PosDef := by
  have hB : (fromBlocks (dataBlockP0Al pts) (dataBlockP1Al pts)
      (dataBlockP1Al pts)ᵀ (dataBlockPc pts)).PosDef :=
    fromBlocks_posDef_of_equiv hP (finSumFinEquiv (m := 1) (n := 4))
      (fun i j ↦ by fin_cases i; fin_cases j; rfl)
      (fun i j ↦ by fin_cases i; fin_cases j <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
  exact schurMatrix_posDef_of_block_posDef hB

/-- Positive definiteness of `reducedCentredDataMatrix pts` implies positive definiteness of
`dataBlockP0 pts` and the origin-centred `2 × 2` Schur complement. -/
theorem centred_blocks_posDef {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedCentredDataMatrix pts).PosDef) :
    (dataBlockP0 pts).PosDef ∧
      (schurMatrix (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts)).PosDef := by
  have hB : (fromBlocks (dataBlockP0 pts) (dataBlockP1Centred pts)
      (dataBlockP1Centred pts)ᵀ (dataBlockPcCentred pts)).PosDef :=
    fromBlocks_posDef_of_equiv hP (finSumFinEquiv (m := 2) (n := 2))
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
  exact schurMatrix_posDef_of_block_posDef hB

/-- Positive definiteness of `reducedAlignedCentredDataMatrix pts` implies positive definiteness
of `dataBlockP0Al pts` and the axes-aligned origin-centred `2 × 2` Schur complement. -/
theorem aligned_centred_blocks_posDef {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedAlignedCentredDataMatrix pts).PosDef) :
    (dataBlockP0Al pts).PosDef ∧
      (schurMatrix (dataBlockP0Al pts) (dataBlockP1AlCentred pts)
        (dataBlockPcCentred pts)).PosDef := by
  have hB : (fromBlocks (dataBlockP0Al pts) (dataBlockP1AlCentred pts)
      (dataBlockP1AlCentred pts)ᵀ (dataBlockPcCentred pts)).PosDef :=
    fromBlocks_posDef_of_equiv hP (finSumFinEquiv (m := 1) (n := 2))
      (fun i j ↦ by fin_cases i; fin_cases j; rfl)
      (fun i j ↦ by fin_cases i; fin_cases j <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
  exact schurMatrix_posDef_of_block_posDef hB

/-- `reducedAlignedDataMatrix pts` inherits positive definiteness from `reducedDataMatrix pts`. -/
theorem reducedAlignedDataMatrix_posDef_of_reduced {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef) :
    (reducedAlignedDataMatrix pts).PosDef := by
  let f : Fin 5 → Fin 6 := fun i ↦ ⟨i.val + 1, by omega⟩
  have hf : Function.Injective f := fun i j hij ↦ Fin.ext (by
    have := congrArg Fin.val hij; dsimp [f] at this; omega)
  have heq : reducedAlignedDataMatrix pts = (reducedDataMatrix pts).submatrix f f := by
    ext i j; simp [f]
  rw [heq]
  exact submatrix_posDef_of_injective hP hf

/-- `reducedCentredDataMatrix pts` inherits positive definiteness from `reducedDataMatrix pts`. -/
theorem reducedCentredDataMatrix_posDef_of_reduced {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef) :
    (reducedCentredDataMatrix pts).PosDef := by
  let f : Fin 4 → Fin 6 := ![0, 1, 2, 5]
  have hf : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  have heq : reducedCentredDataMatrix pts = (reducedDataMatrix pts).submatrix f f := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f]
  rw [heq]
  exact submatrix_posDef_of_injective hP hf

/-- `reducedAlignedCentredDataMatrix pts` inherits positive definiteness from
`reducedAlignedDataMatrix pts`. -/
theorem reducedAlignedCentredDataMatrix_posDef_of_aligned {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedAlignedDataMatrix pts).PosDef) :
    (reducedAlignedCentredDataMatrix pts).PosDef := by
  let f : Fin 3 → Fin 5 := ![0, 1, 4]
  have hf : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  have heq :
      reducedAlignedCentredDataMatrix pts = (reducedAlignedDataMatrix pts).submatrix f f := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f]
  rw [heq]
  exact submatrix_posDef_of_injective hP hf

/-- `reducedAlignedCentredDataMatrix pts` inherits positive definiteness from
`reducedCentredDataMatrix pts`. -/
theorem reducedAlignedCentredDataMatrix_posDef_of_centred {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedCentredDataMatrix pts).PosDef) :
    (reducedAlignedCentredDataMatrix pts).PosDef := by
  let f : Fin 3 → Fin 4 := ![1, 2, 3]
  have hf : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  have heq :
      reducedAlignedCentredDataMatrix pts = (reducedCentredDataMatrix pts).submatrix f f := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f]
  rw [heq]
  exact submatrix_posDef_of_injective hP hf

/-- `reducedAlignedCentredDataMatrix pts` inherits positive definiteness from
`reducedDataMatrix pts`. -/
theorem reducedAlignedCentredDataMatrix_posDef_of_reduced {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef) :
    (reducedAlignedCentredDataMatrix pts).PosDef :=
  reducedAlignedCentredDataMatrix_posDef_of_aligned (reducedAlignedDataMatrix_posDef_of_reduced hP)

/-- `dataBlockP0Al pts` is positive definite if and only if `0 < p0Al pts`. -/
theorem dataBlockP0Al_posDef_iff {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (dataBlockP0Al pts).PosDef ↔ 0 < p0Al pts := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have hne : (![1] : Fin 1 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have h := hpos hne
    simpa [dotProduct, mulVec] using h
  · intro hp
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hsq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
    have hval : star x ⬝ᵥ (dataBlockP0Al pts *ᵥ x) = p0Al pts * (x 0) ^ 2 := by
      simp [dotProduct, mulVec]; ring
    rw [hval]
    exact mul_pos hp hsq

end

end

end Papers.arxiv_2103_14072
