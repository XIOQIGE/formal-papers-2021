module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Geth, James Foster, "Improving
   Optimal Power Flow Relaxations Using 3-Cycle Second-Order Cone Constraints",
   arXiv:2104.06695v1, https://arxiv.org/abs/2104.06695. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for 3-Cycle Second-Order Cone OPF Relaxations (`arXiv:2104.06695v1`)

Shared definitions and definitional entry lemmas for Sections 3, 4, and 6 of Geth and Foster
(`arXiv:2104.06695v1`, `UnbalancedSDPSOC.tex`), placed strictly inside
`namespace Papers.arxiv_2104_06695`.
-/

public section

namespace Papers.arxiv_2104_06695

open Matrix
open scoped Matrix ComplexConjugate

/-- Rank-1 Hermitian outer product `U Uᴴ` of a 3-bus complex voltage vector `U : Fin 3 → ℂ`. -/
@[expose] def voltageOuter3 (U : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.vecMulVec U (star U)

lemma voltageOuter3_def (U : Fin 3 → ℂ) :
    voltageOuter3 U = Matrix.vecMulVec U (star U) := rfl

@[simp, grind =] lemma voltageOuter3_apply (U : Fin 3 → ℂ) (i j : Fin 3) :
    voltageOuter3 U i j = U i * star (U j) := rfl

/-- Principal minor SOC inequality on entries `(0, 1)` (`UnbalancedSDPSOC.tex`, line 438). -/
@[expose] def pmSoc01 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 0 1).re ^ 2 + (M 0 1).im ^ 2 ≤ (M 0 0).re * (M 1 1).re

lemma pmSoc01_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    pmSoc01 M ↔ (M 0 1).re ^ 2 + (M 0 1).im ^ 2 ≤ (M 0 0).re * (M 1 1).re := Iff.rfl

/-- Principal minor SOC inequality on entries `(0, 2)` (`UnbalancedSDPSOC.tex`, line 439). -/
@[expose] def pmSoc02 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 0 2).re ^ 2 + (M 0 2).im ^ 2 ≤ (M 0 0).re * (M 2 2).re

lemma pmSoc02_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    pmSoc02 M ↔ (M 0 2).re ^ 2 + (M 0 2).im ^ 2 ≤ (M 0 0).re * (M 2 2).re := Iff.rfl

/-- Principal minor SOC inequality on entries `(1, 2)` (`UnbalancedSDPSOC.tex`, line 444). -/
@[expose] def pmSoc12 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 1 2).re ^ 2 + (M 1 2).im ^ 2 ≤ (M 1 1).re * (M 2 2).re

lemma pmSoc12_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    pmSoc12 M ↔ (M 1 2).re ^ 2 + (M 1 2).im ^ 2 ≤ (M 1 1).re * (M 2 2).re := Iff.rfl

/-- Linear Frobenius form for pivot 0 (`UnbalancedSDPSOC.tex`, line 503). -/
@[expose] noncomputable def frobFormPivot0 (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) : ℝ :=
  (M 1 1).re + r ^ 2 * (M 2 2).re +
    2 * r * (Real.cos θ * (M 1 2).re - Real.sin θ * (M 1 2).im)

lemma frobFormPivot0_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    frobFormPivot0 M r θ =
      (M 1 1).re + r ^ 2 * (M 2 2).re +
        2 * r * (Real.cos θ * (M 1 2).re - Real.sin θ * (M 1 2).im) := rfl

/-- Linear Frobenius form for pivot 1 (`UnbalancedSDPSOC.tex`, line 504). -/
@[expose] noncomputable def frobFormPivot1 (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) : ℝ :=
  (M 0 0).re + r ^ 2 * (M 2 2).re +
    2 * r * (Real.cos θ * (M 0 2).re - Real.sin θ * (M 0 2).im)

lemma frobFormPivot1_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    frobFormPivot1 M r θ =
      (M 0 0).re + r ^ 2 * (M 2 2).re +
        2 * r * (Real.cos θ * (M 0 2).re - Real.sin θ * (M 0 2).im) := rfl

/-- Linear Frobenius form for pivot 2 (`UnbalancedSDPSOC.tex`, line 505). -/
@[expose] noncomputable def frobFormPivot2 (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) : ℝ :=
  (M 0 0).re + r ^ 2 * (M 1 1).re +
    2 * r * (Real.cos θ * (M 0 1).re - Real.sin θ * (M 0 1).im)

lemma frobFormPivot2_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    frobFormPivot2 M r θ =
      (M 0 0).re + r ^ 2 * (M 1 1).re +
        2 * r * (Real.cos θ * (M 0 1).re - Real.sin θ * (M 0 1).im) := rfl

/-- Parameterized Kim–Kojima 3-cycle SOC inequality for pivot 0
(`UnbalancedSDPSOC.tex`, lines 479–485). -/
@[expose] def kimSocPivot0 (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) : Prop :=
  ((M 0 1).re + r * Real.cos θ * (M 0 2).re - r * Real.sin θ * (M 0 2).im) ^ 2 +
    ((M 0 1).im + r * Real.cos θ * (M 0 2).im + r * Real.sin θ * (M 0 2).re) ^ 2 ≤
    (M 0 0).re * frobFormPivot0 M r θ

lemma kimSocPivot0_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot0 M r θ ↔
      ((M 0 1).re + r * Real.cos θ * (M 0 2).re - r * Real.sin θ * (M 0 2).im) ^ 2 +
        ((M 0 1).im + r * Real.cos θ * (M 0 2).im + r * Real.sin θ * (M 0 2).re) ^ 2 ≤
        (M 0 0).re * frobFormPivot0 M r θ := Iff.rfl

/-- Parameterized Kim–Kojima 3-cycle SOC inequality for pivot 1
(`UnbalancedSDPSOC.tex`, lines 488–496). -/
@[expose] def kimSocPivot1 (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) : Prop :=
  ((M 0 1).re + r * Real.cos θ * (M 1 2).re - r * Real.sin θ * (M 1 2).im) ^ 2 +
    ((M 0 1).im - r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 ≤
    (M 1 1).re * frobFormPivot1 M r θ

lemma kimSocPivot1_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot1 M r θ ↔
      ((M 0 1).re + r * Real.cos θ * (M 1 2).re - r * Real.sin θ * (M 1 2).im) ^ 2 +
        ((M 0 1).im - r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 ≤
        (M 1 1).re * frobFormPivot1 M r θ := Iff.rfl

/-- Parameterized Kim–Kojima 3-cycle SOC inequality for pivot 2
(`UnbalancedSDPSOC.tex`, lines 497–500). -/
@[expose] def kimSocPivot2 (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) : Prop :=
  ((M 0 2).re + r * Real.cos θ * (M 1 2).re + r * Real.sin θ * (M 1 2).im) ^ 2 +
    ((M 0 2).im + r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 ≤
    (M 2 2).re * frobFormPivot2 M r θ

lemma kimSocPivot2_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot2 M r θ ↔
      ((M 0 2).re + r * Real.cos θ * (M 1 2).re + r * Real.sin θ * (M 1 2).im) ^ 2 +
        ((M 0 2).im + r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 ≤
        (M 2 2).re * frobFormPivot2 M r θ := Iff.rfl

/-- Normalized complex direction `c(r, θ) = [1, r (cos θ + i sin θ)]ᵀ` on `Fin 2`. -/
@[expose] noncomputable def polarDirVec (r θ : ℝ) : Fin 2 → ℂ :=
  ![1, ⟨r * Real.cos θ, r * Real.sin θ⟩]

lemma polarDirVec_def (r θ : ℝ) :
    polarDirVec r θ = ![1, ⟨r * Real.cos θ, r * Real.sin θ⟩] := rfl

@[simp, grind =] lemma polarDirVec_zero (r θ : ℝ) : polarDirVec r θ 0 = 1 := rfl

@[simp, grind =] lemma polarDirVec_one (r θ : ℝ) :
    polarDirVec r θ 1 = ⟨r * Real.cos θ, r * Real.sin θ⟩ := rfl

/-- Complex 3-cycle KVL identity for pivot 0
(repaired from `UnbalancedSDPSOC.tex`, lines 528–529). -/
@[expose] def kvl3ComplexPivot0 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  star (M 0 1) * M 0 2 = ((M 0 0).re : ℂ) * M 1 2

lemma kvl3ComplexPivot0_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3ComplexPivot0 M ↔ star (M 0 1) * M 0 2 = ((M 0 0).re : ℂ) * M 1 2 := Iff.rfl

/-- Real part of repaired pivot-0 3-cycle KVL (`UnbalancedSDPSOC.tex`, line 528). -/
@[expose] def kvl3RePivot0 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 0 1).re * (M 0 2).re + (M 0 1).im * (M 0 2).im = (M 0 0).re * (M 1 2).re

lemma kvl3RePivot0_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3RePivot0 M ↔
      (M 0 1).re * (M 0 2).re + (M 0 1).im * (M 0 2).im = (M 0 0).re * (M 1 2).re := Iff.rfl

/-- Imaginary part of repaired pivot-0 3-cycle KVL (`UnbalancedSDPSOC.tex`, line 529). -/
@[expose] def kvl3ImPivot0 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 0 1).re * (M 0 2).im - (M 0 1).im * (M 0 2).re = (M 0 0).re * (M 1 2).im

lemma kvl3ImPivot0_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3ImPivot0 M ↔
      (M 0 1).re * (M 0 2).im - (M 0 1).im * (M 0 2).re = (M 0 0).re * (M 1 2).im := Iff.rfl

/-- Complex 3-cycle KVL identity for pivot 1
(repaired from `UnbalancedSDPSOC.tex`, lines 530–531). -/
@[expose] def kvl3ComplexPivot1 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  M 0 1 * M 1 2 = ((M 1 1).re : ℂ) * M 0 2

lemma kvl3ComplexPivot1_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3ComplexPivot1 M ↔ M 0 1 * M 1 2 = ((M 1 1).re : ℂ) * M 0 2 := Iff.rfl

/-- Real part of repaired pivot-1 3-cycle KVL (`UnbalancedSDPSOC.tex`, line 530). -/
@[expose] def kvl3RePivot1 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 0 1).re * (M 1 2).re - (M 0 1).im * (M 1 2).im = (M 1 1).re * (M 0 2).re

lemma kvl3RePivot1_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3RePivot1 M ↔
      (M 0 1).re * (M 1 2).re - (M 0 1).im * (M 1 2).im = (M 1 1).re * (M 0 2).re := Iff.rfl

/-- Imaginary part of repaired pivot-1 3-cycle KVL (`UnbalancedSDPSOC.tex`, line 531). -/
@[expose] def kvl3ImPivot1 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 0 1).re * (M 1 2).im + (M 0 1).im * (M 1 2).re = (M 1 1).re * (M 0 2).im

lemma kvl3ImPivot1_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3ImPivot1 M ↔
      (M 0 1).re * (M 1 2).im + (M 0 1).im * (M 1 2).re = (M 1 1).re * (M 0 2).im := Iff.rfl

/-- Complex 3-cycle KVL identity for pivot 2 (`UnbalancedSDPSOC.tex`, line 518). -/
@[expose] def kvl3ComplexPivot2 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  star (M 0 2) * M 1 2 = ((M 2 2).re : ℂ) * star (M 0 1)

lemma kvl3ComplexPivot2_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3ComplexPivot2 M ↔ star (M 0 2) * M 1 2 = ((M 2 2).re : ℂ) * star (M 0 1) := Iff.rfl

/-- Real part of pivot-2 3-cycle KVL (`UnbalancedSDPSOC.tex`, line 523). -/
@[expose] def kvl3RePivot2 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 0 2).re * (M 1 2).re + (M 0 2).im * (M 1 2).im = (M 2 2).re * (M 0 1).re

lemma kvl3RePivot2_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3RePivot2 M ↔
      (M 0 2).re * (M 1 2).re + (M 0 2).im * (M 1 2).im = (M 2 2).re * (M 0 1).re := Iff.rfl

/-- Imaginary part of pivot-2 3-cycle KVL (`UnbalancedSDPSOC.tex`, line 524). -/
@[expose] def kvl3ImPivot2 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 0 2).re * (M 1 2).im - (M 0 2).im * (M 1 2).re = -((M 2 2).re * (M 0 1).im)

lemma kvl3ImPivot2_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3ImPivot2 M ↔
      (M 0 2).re * (M 1 2).im - (M 0 2).im * (M 1 2).re = -((M 2 2).re * (M 0 1).im) := Iff.rfl

/-- Active $2 \times 2$ PM SOC equality on entries `(0, 1)`. -/
@[expose] def pmSoc01Eq (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 0 1).re ^ 2 + (M 0 1).im ^ 2 = (M 0 0).re * (M 1 1).re

lemma pmSoc01Eq_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    pmSoc01Eq M ↔ (M 0 1).re ^ 2 + (M 0 1).im ^ 2 = (M 0 0).re * (M 1 1).re := Iff.rfl

/-- Active $2 \times 2$ PM SOC equality on entries `(0, 2)` (`UnbalancedSDPSOC.tex`, line 553). -/
@[expose] def pmSoc02Eq (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 0 2).re ^ 2 + (M 0 2).im ^ 2 = (M 0 0).re * (M 2 2).re

lemma pmSoc02Eq_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    pmSoc02Eq M ↔ (M 0 2).re ^ 2 + (M 0 2).im ^ 2 = (M 0 0).re * (M 2 2).re := Iff.rfl

/-- Active $2 \times 2$ PM SOC equality on entries `(1, 2)` (`UnbalancedSDPSOC.tex`, line 554). -/
@[expose] def pmSoc12Eq (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (M 1 2).re ^ 2 + (M 1 2).im ^ 2 = (M 1 1).re * (M 2 2).re

lemma pmSoc12Eq_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    pmSoc12Eq M ↔ (M 1 2).re ^ 2 + (M 1 2).im ^ 2 = (M 1 1).re * (M 2 2).re := Iff.rfl

/-- Equality form of `kimSocPivot0` at parameters `(r, θ)`. -/
@[expose] def kimSocPivot0Eq (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) : Prop :=
  ((M 0 1).re + r * Real.cos θ * (M 0 2).re - r * Real.sin θ * (M 0 2).im) ^ 2 +
    ((M 0 1).im + r * Real.cos θ * (M 0 2).im + r * Real.sin θ * (M 0 2).re) ^ 2 =
    (M 0 0).re * frobFormPivot0 M r θ

lemma kimSocPivot0Eq_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot0Eq M r θ ↔
      ((M 0 1).re + r * Real.cos θ * (M 0 2).re - r * Real.sin θ * (M 0 2).im) ^ 2 +
        ((M 0 1).im + r * Real.cos θ * (M 0 2).im + r * Real.sin θ * (M 0 2).re) ^ 2 =
        (M 0 0).re * frobFormPivot0 M r θ := Iff.rfl

/-- Equality form of `kimSocPivot1` at parameters `(r, θ)`. -/
@[expose] def kimSocPivot1Eq (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) : Prop :=
  ((M 0 1).re + r * Real.cos θ * (M 1 2).re - r * Real.sin θ * (M 1 2).im) ^ 2 +
    ((M 0 1).im - r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 =
    (M 1 1).re * frobFormPivot1 M r θ

lemma kimSocPivot1Eq_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot1Eq M r θ ↔
      ((M 0 1).re + r * Real.cos θ * (M 1 2).re - r * Real.sin θ * (M 1 2).im) ^ 2 +
        ((M 0 1).im - r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 =
        (M 1 1).re * frobFormPivot1 M r θ := Iff.rfl

/-- Equality form of `kimSocPivot2` at parameters `(r, θ)`. -/
@[expose] def kimSocPivot2Eq (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) : Prop :=
  ((M 0 2).re + r * Real.cos θ * (M 1 2).re + r * Real.sin θ * (M 1 2).im) ^ 2 +
    ((M 0 2).im + r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 =
    (M 2 2).re * frobFormPivot2 M r θ

lemma kimSocPivot2Eq_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot2Eq M r θ ↔
      ((M 0 2).re + r * Real.cos θ * (M 1 2).re + r * Real.sin θ * (M 1 2).im) ^ 2 +
        ((M 0 2).im + r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 =
        (M 2 2).re * frobFormPivot2 M r θ := Iff.rfl

end Papers.arxiv_2104_06695
