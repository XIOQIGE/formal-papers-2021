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

public import Papers.arxiv_2111_05640.QubitEmbeddings

/-!
# Quaternionic Entanglement Operator and Coordinate Support Restrictions

This module formalizes the quaternionic entanglement operator $\Lambda(q) = p q p$ and the three
entanglement restrictions (R1)–(R3) from Section 3 (Eq. (39), lines 390–456) of Lidia Obojska,
*"A Quaternionic Map Causing Bipartite Entanglement"* (`arXiv:2111.05640v1`), under standard Lean
axioms:

1. **Entanglement operator and norm scaling (Eq. (39), lines 390–398)**: `biquatEntanglementMap`,
   `realEntanglementMap`, sign invariance in $p$, $\mathbb{C}$-linearity in $q$, and Hermitian norm
   scaling $N_{\Lambda_p(q)} = N_p^2 N_q$ (`hermitianNormSq_realEntanglementMap`).
2. **Coordinate projections and active supports**: `biquatCoord`, `quatCoord`, `biquatSupport`, and
   `quatSupport` on `Fin 4`, compatible with `Quaternion.toComplex`.
3. **Restrictions (R1)–(R3) and admissible operator classification (lines 403–456)**: `SatisfiesR1`,
   `SatisfiesR2`, `SatisfiesR3`, `SatisfiesEntanglementRestrictions`, boundary behavior under
   single-axis operators, elimination of 3-coordinate, diagonal/anti-diagonal 2-coordinate, and
   4-coordinate operators, and `satisfiesEntanglementRestrictions_embedState1_iff`..`4_iff`.

## Source correspondence

* `OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex` (Section 3,
  lines 390–456 of `arXiv:2111.05640v1`):
  - Eq. (39) & norm scaling (lines 390–398): `biquatEntanglementMap`, `realEntanglementMap`,
    `hermitianNormSq_toComplex_mul`, `hermitianNormSq_mul_toComplex`,
    `hermitianNormSq_realEntanglementMap`, `hermitianNormSq_realEntanglementMap_of_normSq_eq_one`.
  - Restrictions (R1)–(R3) & boundary cases (lines 403–408): `biquatCoord`, `quatCoord`,
    `biquatSupport`, `quatSupport`, `SatisfiesR1`..`SatisfiesR3`,
    `SatisfiesEntanglementRestrictions`, `isBiquatSeparable_realEntanglementMap_of_single_coord`.
  - Operator elimination & classification (lines 445–456): `not_satisfiesR1_of_three_coords`,
    `not_satisfiesR1_re_imK`, `not_satisfiesR1_imI_imJ`, `not_satisfiesR3_of_four_coords`,
    `satisfiesEntanglementRestrictions_embedState1_iff`..`4_iff`.

## Formalization Notes

* **Two common coordinate dimensions on line 439 (`arXiv:2111.05640v1`)**: Line 439 states
  "Two dimensions in common would violate (R1)." Sharing two active coordinate dimensions between a
  unit rotation quaternion $p \in \mathbb{H}[\mathbb{R}]$ and an embedded superposition state
  $q \in \mathbb{H}[\mathbb{C}]$ instead violates (R3) while remaining compatible with (R1) and
  (R2), e.g. $p = (1/\sqrt{2}, 1/\sqrt{2}, 0, 0)$ and $q = (i/\sqrt{2}, i/\sqrt{2}, 0, 0)$
  (`exists_embedded_two_common_coords_satisfiesR1_not_satisfiesR3` and
  `exists_two_common_coords_satisfiesR1_not_satisfiesR3`).
-/

public section

namespace Papers.arxiv_2111_05640

open Quaternion
open scoped Matrix Quaternion RealInnerProductSpace TensorProduct

/-! ### 1. The entanglement operator $\Lambda(q) = p q p$ and Hermitian norm scaling (Eq. (39)) -/

section EntanglementOperator

/-- The quaternionic entanglement operator $\Lambda_p(q) = p q p$ on biquaternions
$\mathbb{H}[\mathbb{C}]$. -/
def biquatEntanglementMap (p q : ℍ[ℂ]) : ℍ[ℂ] := p * q * p

theorem biquatEntanglementMap_def (p q : ℍ[ℂ]) : biquatEntanglementMap p q = p * q * p := by rfl
@[simp, grind =] theorem biquatEntanglementMap_apply (p q : ℍ[ℂ]) :
    biquatEntanglementMap p q = p * q * p := by rfl

/-- The quaternionic entanglement operator $\Lambda_p(q) = p q p$ specialized to a real rotation
quaternion $p \in \mathbb{H}[\mathbb{R}]$ acting on $q \in \mathbb{H}[\mathbb{C}]$. -/
noncomputable def realEntanglementMap (p : ℍ[ℝ]) (q : ℍ[ℂ]) : ℍ[ℂ] :=
  biquatEntanglementMap (toComplex p) q

theorem realEntanglementMap_def (p : ℍ[ℝ]) (q : ℍ[ℂ]) :
    realEntanglementMap p q = toComplex p * q * toComplex p := by rfl
@[simp, grind =] theorem realEntanglementMap_apply (p : ℍ[ℝ]) (q : ℍ[ℂ]) :
    realEntanglementMap p q = toComplex p * q * toComplex p := by rfl

private lemma toComplex_eq_mk (p : ℍ[ℝ]) :
    toComplex p = ⟨(p.re : ℂ), (p.imI : ℂ), (p.imJ : ℂ), (p.imK : ℂ)⟩ := by ext <;> simp

private lemma realEntanglementMap_eq_mk_mul (p : ℍ[ℝ]) (q : ℍ[ℂ]) :
    realEntanglementMap p q =
      (⟨(p.re : ℂ), (p.imI : ℂ), (p.imJ : ℂ), (p.imK : ℂ)⟩ : ℍ[ℂ]) * q *
        ⟨(p.re : ℂ), (p.imI : ℂ), (p.imJ : ℂ), (p.imK : ℂ)⟩ := by
  rw [realEntanglementMap_apply, toComplex_eq_mk]

/-- Negating `p` leaves `biquatEntanglementMap p q = p * q * p` unchanged. -/
@[grind =] theorem biquatEntanglementMap_neg_left (p q : ℍ[ℂ]) :
    biquatEntanglementMap (-p) q = biquatEntanglementMap p q := by simp

/-- Negating the real rotation quaternion `p` leaves `realEntanglementMap p q` unchanged. -/
@[grind =] theorem realEntanglementMap_neg_left (p : ℍ[ℝ]) (q : ℍ[ℂ]) :
    realEntanglementMap (-p) q = realEntanglementMap p q := by simp

/-- `biquatEntanglementMap p` is additive in the state `q`. -/
theorem biquatEntanglementMap_add (p q₁ q₂ : ℍ[ℂ]) :
    biquatEntanglementMap p (q₁ + q₂) =
      biquatEntanglementMap p q₁ + biquatEntanglementMap p q₂ := by
  simp [mul_add, add_mul]

/-- `biquatEntanglementMap p` is `ℂ`-homogeneous in the state `q`. -/
theorem biquatEntanglementMap_smul (p : ℍ[ℂ]) (c : ℂ) (q : ℍ[ℂ]) :
    biquatEntanglementMap p (c • q) = c • biquatEntanglementMap p q := by
  simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- `realEntanglementMap p` is additive in the state `q`. -/
theorem realEntanglementMap_add (p : ℍ[ℝ]) (q₁ q₂ : ℍ[ℂ]) :
    realEntanglementMap p (q₁ + q₂) =
      realEntanglementMap p q₁ + realEntanglementMap p q₂ := by
  simp [mul_add, add_mul]

/-- `realEntanglementMap p` is `ℂ`-homogeneous in the state `q`. -/
theorem realEntanglementMap_smul (p : ℍ[ℝ]) (c : ℂ) (q : ℍ[ℂ]) :
    realEntanglementMap p (c • q) = c • realEntanglementMap p q := by
  simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Left multiplication by a real quaternion `toComplex p` scales `hermitianNormSq` by
`p.normSq`. -/
theorem hermitianNormSq_toComplex_mul (p : ℍ[ℝ]) (q : ℍ[ℂ]) :
    hermitianNormSq (toComplex p * q) = p.normSq * hermitianNormSq q := by
  rw [← hermitianNormSq_star (toComplex p * q), star_mul]
  have hstar : complexConj (star (toComplex p)) = star (toComplex p) := by
    rw [complexConj_star, complexConj_toComplex]
  rw [hermitianNormSq_mul_of_eq_complexConj (star q) hstar.symm, hermitianNormSq_star,
    hermitianNormSq_star, hermitianNormSq_toComplex, mul_comm]

/-- Right multiplication by a real quaternion `toComplex p` scales `hermitianNormSq` by
`p.normSq`. -/
theorem hermitianNormSq_mul_toComplex (q : ℍ[ℂ]) (p : ℍ[ℝ]) :
    hermitianNormSq (q * toComplex p) = hermitianNormSq q * p.normSq := by
  rw [hermitianNormSq_mul_of_eq_complexConj q (complexConj_toComplex p).symm,
    hermitianNormSq_toComplex]

/-- For any real quaternion $p \in \mathbb{H}[\mathbb{R}]$ and state $q \in \mathbb{H}[\mathbb{C}]$,
the entanglement operator $\Lambda_p(q) = p q p$ scales the Hermitian norm squared by $N_p^2$:
$N_{\Lambda_p(q)} = N_p^2 N_q$. -/
theorem hermitianNormSq_realEntanglementMap (p : ℍ[ℝ]) (q : ℍ[ℂ]) :
    hermitianNormSq (realEntanglementMap p q) = p.normSq ^ 2 * hermitianNormSq q := by
  rw [realEntanglementMap_apply, hermitianNormSq_mul_toComplex, hermitianNormSq_toComplex_mul]
  ring

/-- When $p \in \mathbb{H}[\mathbb{R}]$ is a unit rotation quaternion ($N_p = 1$), the entanglement
map $\Lambda_p(q) = p q p$ preserves the quantum state norm $N_q$ identically. -/
theorem hermitianNormSq_realEntanglementMap_of_normSq_eq_one {p : ℍ[ℝ]} (hp : p.normSq = 1)
    (q : ℍ[ℂ]) : hermitianNormSq (realEntanglementMap p q) = hermitianNormSq q := by
  rw [hermitianNormSq_realEntanglementMap, hp, one_pow, one_mul]

end EntanglementOperator

/-! ### 2. Coordinate projections and active coordinate supports -/

section CoordinateSupports

/-- The $i$-th coordinate ($i \in \mathrm{Fin}\; 4$) of a biquaternion
$q = (q_1, q_2, q_3, q_4) \in \mathbb{H}[\mathbb{C}]$. -/
def biquatCoord (q : ℍ[ℂ]) : Fin 4 → ℂ
  | 0 => q.re
  | 1 => q.imI
  | 2 => q.imJ
  | 3 => q.imK

theorem biquatCoord_def (q : ℍ[ℂ]) (i : Fin 4) :
    biquatCoord q i = ![q.re, q.imI, q.imJ, q.imK] i := by fin_cases i <;> rfl
@[simp, grind =] theorem biquatCoord_zero (q : ℍ[ℂ]) : biquatCoord q 0 = q.re := by rfl
@[simp, grind =] theorem biquatCoord_one (q : ℍ[ℂ]) : biquatCoord q 1 = q.imI := by rfl
@[simp, grind =] theorem biquatCoord_two (q : ℍ[ℂ]) : biquatCoord q 2 = q.imJ := by rfl
@[simp, grind =] theorem biquatCoord_three (q : ℍ[ℂ]) : biquatCoord q 3 = q.imK := by rfl

/-- The $i$-th coordinate ($i \in \mathrm{Fin}\; 4$) of a real quaternion
$p = (a_1, a_2, a_3, a_4) \in \mathbb{H}[\mathbb{R}]$. -/
def quatCoord (p : ℍ[ℝ]) : Fin 4 → ℝ
  | 0 => p.re
  | 1 => p.imI
  | 2 => p.imJ
  | 3 => p.imK

theorem quatCoord_def (p : ℍ[ℝ]) (i : Fin 4) :
    quatCoord p i = ![p.re, p.imI, p.imJ, p.imK] i := by fin_cases i <;> rfl
@[simp, grind =] theorem quatCoord_zero (p : ℍ[ℝ]) : quatCoord p 0 = p.re := by rfl
@[simp, grind =] theorem quatCoord_one (p : ℍ[ℝ]) : quatCoord p 1 = p.imI := by rfl
@[simp, grind =] theorem quatCoord_two (p : ℍ[ℝ]) : quatCoord p 2 = p.imJ := by rfl
@[simp, grind =] theorem quatCoord_three (p : ℍ[ℝ]) : quatCoord p 3 = p.imK := by rfl

@[simp, grind =] theorem biquatCoord_toComplex (p : ℍ[ℝ]) (i : Fin 4) :
    biquatCoord (toComplex p) i = (quatCoord p i : ℂ) := by fin_cases i <;> simp

/-- The finite set of active (nonzero) coordinate directions of a biquaternion
$q \in \mathbb{H}[\mathbb{C}]$ in $\mathrm{Fin}\; 4$. -/
noncomputable def biquatSupport (q : ℍ[ℂ]) : Finset (Fin 4) :=
  @Finset.filter (Fin 4) (fun i ↦ biquatCoord q i ≠ 0) (Classical.decPred _) Finset.univ

theorem biquatSupport_def (q : ℍ[ℂ]) :
    biquatSupport q =
      @Finset.filter (Fin 4) (fun i ↦ biquatCoord q i ≠ 0)
        (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_biquatSupport_iff (q : ℍ[ℂ]) (i : Fin 4) :
    i ∈ biquatSupport q ↔ biquatCoord q i ≠ 0 := by simp [biquatSupport_def]

/-- The finite set of active (nonzero) coordinate directions of a real quaternion
$p \in \mathbb{H}[\mathbb{R}]$ in $\mathrm{Fin}\; 4$. -/
noncomputable def quatSupport (p : ℍ[ℝ]) : Finset (Fin 4) :=
  @Finset.filter (Fin 4) (fun i ↦ quatCoord p i ≠ 0) (Classical.decPred _) Finset.univ

theorem quatSupport_def (p : ℍ[ℝ]) :
    quatSupport p =
      @Finset.filter (Fin 4) (fun i ↦ quatCoord p i ≠ 0)
        (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_quatSupport_iff (p : ℍ[ℝ]) (i : Fin 4) :
    i ∈ quatSupport p ↔ quatCoord p i ≠ 0 := by simp [quatSupport_def]
@[simp, grind =] theorem biquatSupport_toComplex (p : ℍ[ℝ]) :
    biquatSupport (toComplex p) = quatSupport p := by ext i; simp

end CoordinateSupports

/-! ### 3. Restrictions (R1)–(R3), boundary behavior, and operator classification -/

section RestrictionsAndClassification

/-- First entanglement restriction on a rotation quaternion $p \in \mathbb{H}[\mathbb{R}]$:
$p$ is not entangled (`¬IsBiquatEntangled (toComplex p)`). -/
def SatisfiesR1 (p : ℍ[ℝ]) : Prop := ¬IsBiquatEntangled (toComplex p)

theorem satisfiesR1_def (p : ℍ[ℝ]) : SatisfiesR1 p ↔ ¬IsBiquatEntangled (toComplex p) := Iff.rfl

/-- Coordinate characterization of `SatisfiesR1`: $p = (a_1, a_2, a_3, a_4) \in
\mathbb{H}[\mathbb{R}]$ is unentangled if and only if $a_1 a_4 = a_2 a_3$. -/
@[simp, grind =] theorem satisfiesR1_iff (p : ℍ[ℝ]) :
    SatisfiesR1 p ↔ p.re * p.imK = p.imI * p.imJ := by
  rw [satisfiesR1_def, isBiquatEntangled_iff, not_ne_iff]
  simp only [re_toComplex, imI_toComplex, imJ_toComplex, imK_toComplex]
  norm_cast

/-- Second entanglement restriction on a rotation quaternion $p \in \mathbb{H}[\mathbb{R}]$:
$p$ is not a single-basis-coordinate pure state (nor zero), i.e., `quatSupport p` has at least two
active coordinate directions. -/
def SatisfiesR2 (p : ℍ[ℝ]) : Prop := 2 ≤ (quatSupport p).card

theorem satisfiesR2_def (p : ℍ[ℝ]) : SatisfiesR2 p ↔ 2 ≤ (quatSupport p).card := Iff.rfl
theorem satisfiesR2_iff (p : ℍ[ℝ]) : SatisfiesR2 p ↔ 2 ≤ (quatSupport p).card := Iff.rfl

/-- Third entanglement restriction on $p \in \mathbb{H}[\mathbb{R}]$ relative to
$q \in \mathbb{H}[\mathbb{C}]$: the active coordinate supports of $p$ and $q$ intersect in exactly
one coordinate direction. -/
def SatisfiesR3 (p : ℍ[ℝ]) (q : ℍ[ℂ]) : Prop := (quatSupport p ∩ biquatSupport q).card = 1

theorem satisfiesR3_def (p : ℍ[ℝ]) (q : ℍ[ℂ]) :
    SatisfiesR3 p q ↔ (quatSupport p ∩ biquatSupport q).card = 1 := Iff.rfl
theorem satisfiesR3_iff (p : ℍ[ℝ]) (q : ℍ[ℂ]) :
    SatisfiesR3 p q ↔ (quatSupport p ∩ biquatSupport q).card = 1 := Iff.rfl

/-- Combined entanglement restrictions `SatisfiesR1 p ∧ SatisfiesR2 p ∧ SatisfiesR3 p q` on a
rotation quaternion $p \in \mathbb{H}[\mathbb{R}]$ and state $q \in \mathbb{H}[\mathbb{C}]$. -/
def SatisfiesEntanglementRestrictions (p : ℍ[ℝ]) (q : ℍ[ℂ]) : Prop :=
  SatisfiesR1 p ∧ SatisfiesR2 p ∧ SatisfiesR3 p q

theorem satisfiesEntanglementRestrictions_def (p : ℍ[ℝ]) (q : ℍ[ℂ]) :
    SatisfiesEntanglementRestrictions p q ↔
      SatisfiesR1 p ∧ SatisfiesR2 p ∧ SatisfiesR3 p q := Iff.rfl
theorem satisfiesEntanglementRestrictions_iff (p : ℍ[ℝ]) (q : ℍ[ℂ]) :
    SatisfiesEntanglementRestrictions p q ↔
      SatisfiesR1 p ∧ SatisfiesR2 p ∧ SatisfiesR3 p q := Iff.rfl

theorem SatisfiesEntanglementRestrictions.satisfiesR1 {p : ℍ[ℝ]} {q : ℍ[ℂ]}
    (h : SatisfiesEntanglementRestrictions p q) : SatisfiesR1 p := h.1
theorem SatisfiesEntanglementRestrictions.satisfiesR2 {p : ℍ[ℝ]} {q : ℍ[ℂ]}
    (h : SatisfiesEntanglementRestrictions p q) : SatisfiesR2 p := h.2.1
theorem SatisfiesEntanglementRestrictions.satisfiesR3 {p : ℍ[ℝ]} {q : ℍ[ℂ]}
    (h : SatisfiesEntanglementRestrictions p q) : SatisfiesR3 p q := h.2.2

/-- Reflection boundary behavior when `SatisfiesR2` is violated by $p = (0, 1, 0, 0) = \mathbf{i}$:
for $q = (\alpha, \beta, 0, 0)$, $\Lambda_p(q) = -q$. -/
theorem realEntanglementMap_imI_embedState1 (α β : ℂ) :
    realEntanglementMap ⟨0, 1, 0, 0⟩ (embedState1 α β) = -embedState1 α β := by
  ext <;> simp [embedState1_def]

/-- Identity boundary behavior when `SatisfiesR2` is violated by $p = (1, 0, 0, 0) = 1$:
for $q = (\alpha, \beta, 0, 0)$, $\Lambda_p(q) = q$. -/
theorem realEntanglementMap_one_embedState1 (α β : ℂ) :
    realEntanglementMap ⟨1, 0, 0, 0⟩ (embedState1 α β) = embedState1 α β := by
  ext <;> simp [embedState1_def]

/-- For any single-coordinate quaternion $p \in \mathbb{H}[\mathbb{R}]$ supported along at most one
basis axis and any embedded state $q$, $\Lambda_p(q)$ remains separable. -/
theorem isBiquatSeparable_realEntanglementMap_of_single_coord {p : ℍ[ℝ]} {q : ℍ[ℂ]} {α β : ℂ}
    (hp : (p.imI = 0 ∧ p.imJ = 0 ∧ p.imK = 0) ∨
      (p.re = 0 ∧ p.imJ = 0 ∧ p.imK = 0) ∨
      (p.re = 0 ∧ p.imI = 0 ∧ p.imK = 0) ∨
      (p.re = 0 ∧ p.imI = 0 ∧ p.imJ = 0))
    (hq : IsEmbeddedQubitState q α β) :
    IsBiquatSeparable (realEntanglementMap p q) := by
  rw [isEmbeddedQubitState_iff] at hq
  rw [isBiquatSeparable_iff, realEntanglementMap_eq_mk_mul]
  rcases hp with ⟨h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h2, h3⟩ <;>
    rcases hq with rfl | rfl | rfl | rfl <;>
    simp_all

/-- Any rotation quaternion in $\mathbb{H}[\mathbb{R}]$ with exactly three nonzero coordinates is
entangled and therefore fails `SatisfiesR1`. -/
theorem not_satisfiesR1_of_three_coords {a₁ a₂ a₃ a₄ : ℝ} :
    (a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → ¬SatisfiesR1 ⟨a₁, a₂, a₃, 0⟩) ∧
      (a₁ ≠ 0 → a₂ ≠ 0 → a₄ ≠ 0 → ¬SatisfiesR1 ⟨a₁, a₂, 0, a₄⟩) ∧
      (a₁ ≠ 0 → a₃ ≠ 0 → a₄ ≠ 0 → ¬SatisfiesR1 ⟨a₁, 0, a₃, a₄⟩) ∧
      (a₂ ≠ 0 → a₃ ≠ 0 → a₄ ≠ 0 → ¬SatisfiesR1 ⟨0, a₂, a₃, a₄⟩) := by
  refine ⟨fun h1 h2 h3 ↦ ?_, fun h1 h2 h4 ↦ ?_, fun h1 h3 h4 ↦ ?_, fun h2 h3 h4 ↦ ?_⟩
  · simp [h2, h3]
  · simp [h1, h4]
  · simp [h1, h4]
  · simp [h2, h3]

/-- Diagonal two-coordinate quaternions $(a_1, 0, 0, a_4)$ with $a_1 \ne 0$ and $a_4 \ne 0$ are
entangled and fail `SatisfiesR1`. -/
theorem not_satisfiesR1_re_imK {a₁ a₄ : ℝ} (h1 : a₁ ≠ 0) (h4 : a₄ ≠ 0) :
    ¬SatisfiesR1 ⟨a₁, 0, 0, a₄⟩ := by simp [h1, h4]

/-- Anti-diagonal two-coordinate quaternions $(0, a_2, a_3, 0)$ with $a_2 \ne 0$ and $a_3 \ne 0$
are entangled and fail `SatisfiesR1`. -/
theorem not_satisfiesR1_imI_imJ {a₂ a₃ : ℝ} (h2 : a₂ ≠ 0) (h3 : a₃ ≠ 0) :
    ¬SatisfiesR1 ⟨0, a₂, a₃, 0⟩ := by simp [h2, h3]

/-- Active coordinate supports of `embedState1`..`embedState4` when $\alpha \ne 0$ and
$\beta \ne 0$. -/
theorem biquatSupport_embedState1 {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    biquatSupport (embedState1 α β) = {0, 1} := by ext i; fin_cases i <;> simp [hα, hβ]
theorem biquatSupport_embedState2 {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    biquatSupport (embedState2 α β) = {2, 3} := by ext i; fin_cases i <;> simp [hα, hβ]
theorem biquatSupport_embedState3 {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    biquatSupport (embedState3 α β) = {0, 2} := by ext i; fin_cases i <;> simp [hα, hβ]
theorem biquatSupport_embedState4 {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    biquatSupport (embedState4 α β) = {1, 3} := by ext i; fin_cases i <;> simp [hα, hβ]

/-- Every embedded superposition state (`IsEmbeddedQubitState q α β` with $\alpha \ne 0$ and
$\beta \ne 0$) has active coordinate support of cardinality `2`. -/
theorem IsEmbeddedQubitState.card_biquatSupport {q : ℍ[ℂ]} {α β : ℂ}
    (hq : IsEmbeddedQubitState q α β) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (biquatSupport q).card = 2 := by
  rw [isEmbeddedQubitState_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · rw [biquatSupport_embedState1 hα hβ]; decide
  · rw [biquatSupport_embedState2 hα hβ]; decide
  · rw [biquatSupport_embedState3 hα hβ]; decide
  · rw [biquatSupport_embedState4 hα hβ]; decide

/-- Any rotation quaternion $p \in \mathbb{H}[\mathbb{R}]$ with all four coordinates nonzero shares
two active coordinate directions with every embedded superposition state $q$ and therefore fails
`SatisfiesR3 p q`. -/
theorem not_satisfiesR3_of_four_coords {p : ℍ[ℝ]} {q : ℍ[ℂ]} {α β : ℂ}
    (h1 : p.re ≠ 0) (h2 : p.imI ≠ 0) (h3 : p.imJ ≠ 0) (h4 : p.imK ≠ 0)
    (hq : IsEmbeddedQubitState q α β) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬SatisfiesR3 p q := by
  have hp_univ : quatSupport p = Finset.univ := by ext i; fin_cases i <;> simp [h1, h2, h3, h4]
  rw [satisfiesR3_def, hp_univ, Finset.univ_inter, hq.card_biquatSupport hα hβ]
  decide

/-- There exist a unit real rotation quaternion $p \in \mathbb{H}[\mathbb{R}]$ and a normalized
embedded superposition state $q \in \mathbb{H}[\mathbb{C}]$ sharing two active coordinate
directions such that $p$ satisfies both `SatisfiesR1 p` and `SatisfiesR2 p`, fails
`SatisfiesR3 p q`, and leaves $\Lambda_p(q)$ separable. -/
theorem exists_embedded_two_common_coords_satisfiesR1_not_satisfiesR3 :
    ∃ (p : ℍ[ℝ]) (q : ℍ[ℂ]) (α β : ℂ),
      p.normSq = 1 ∧ IsNormalizedQubitPair α β ∧ IsSuperpositionQubitPair α β ∧
        IsEmbeddedQubitState q α β ∧ (quatSupport p ∩ biquatSupport q).card = 2 ∧
        SatisfiesR1 p ∧ SatisfiesR2 p ∧ ¬SatisfiesR3 p q ∧
        IsBiquatSeparable (realEntanglementMap p q) := by
  have hsqrt2_pos : (0 : ℝ) < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (1 / √(2 : ℝ)) ^ 2 + (1 / √(2 : ℝ)) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let α : ℂ := Complex.I / (√(2 : ℝ) : ℂ)
  have hα_ne : α ≠ 0 := div_ne_zero Complex.I_ne_zero (by exact_mod_cast hsqrt2_pos.ne')
  have hα_norm : ‖α‖ = 1 / √(2 : ℝ) := by
    simp only [α, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hsqrt2_pos.le]
  let p : ℍ[ℝ] := ⟨1 / √(2 : ℝ), 1 / √(2 : ℝ), 0, 0⟩
  have hp_supp : quatSupport p = {0, 1} := by ext i; fin_cases i <;> simp [p]
  have hq_supp : biquatSupport (embedState1 α α) = {0, 1} := biquatSupport_embedState1 hα_ne hα_ne
  refine ⟨p, embedState1 α α, α, α, ?_, ?_, (isSuperpositionQubitPair_iff α α).mpr ⟨hα_ne, hα_ne⟩,
    (isEmbeddedQubitState_iff _ _ _).mpr (Or.inl rfl), ?_, ?_, ?_, ?_, ?_⟩
  · rw [normSq_def']; simp only [p]; linear_combination hsq
  · rw [isNormalizedQubitPair_iff, hα_norm]; exact hsq
  · rw [hp_supp, hq_supp, Finset.inter_self]; decide
  · simp [p]
  · rw [satisfiesR2_def, hp_supp]; decide
  · rw [satisfiesR3_def, hp_supp, hq_supp, Finset.inter_self]; decide
  · rw [isBiquatSeparable_iff, realEntanglementMap_eq_mk_mul]
    simp [p, embedState1_def]

/-- Sharing two active coordinate dimensions between a unit rotation quaternion
$p \in \mathbb{H}[\mathbb{R}]$ and a biquaternion $q \in \mathbb{H}[\mathbb{C}]$ is compatible with
`SatisfiesR1 p` and instead violates `SatisfiesR3 p q`. -/
theorem exists_two_common_coords_satisfiesR1_not_satisfiesR3 :
    ∃ p : ℍ[ℝ], ∃ q : ℍ[ℂ],
      p.normSq = 1 ∧ (quatSupport p ∩ biquatSupport q).card = 2 ∧
        SatisfiesR1 p ∧ ¬SatisfiesR3 p q := by
  obtain ⟨p, q, _, _, hp1, _, _, _, hcard, hr1, _, hnr3, _⟩ :=
    exists_embedded_two_common_coords_satisfiesR1_not_satisfiesR3
  exact ⟨p, q, hp1, hcard, hr1, hnr3⟩

private lemma quatSupport_eq_of_flags (p : ℍ[ℝ]) :
    quatSupport p =
      (if p.re ≠ 0 then {0} else ∅) ∪
        (if p.imI ≠ 0 then {1} else ∅) ∪
        (if p.imJ ≠ 0 then {2} else ∅) ∪
        (if p.imK ≠ 0 then {3} else ∅) := by
  ext i
  by_cases h1 : p.re = 0 <;> by_cases h2 : p.imI = 0 <;>
    by_cases h3 : p.imJ = 0 <;> by_cases h4 : p.imK = 0 <;>
    fin_cases i <;> simp [h1, h2, h3, h4]

/-- Exact coordinate classification of rotation quaternions $p \in \mathbb{H}[\mathbb{R}]$
satisfying `SatisfiesEntanglementRestrictions` for `embedState1 α β` when $\alpha \ne 0$ and
$\beta \ne 0$: either $p = (a_1, 0, a_3, 0)$ with $a_1, a_3 \ne 0$, or $p = (0, a_2, 0, a_4)$ with
$a_2, a_4 \ne 0$. -/
theorem satisfiesEntanglementRestrictions_embedState1_iff (p : ℍ[ℝ]) {α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    SatisfiesEntanglementRestrictions p (embedState1 α β) ↔
      (p.imI = 0 ∧ p.imK = 0 ∧ p.re ≠ 0 ∧ p.imJ ≠ 0) ∨
        (p.re = 0 ∧ p.imJ = 0 ∧ p.imI ≠ 0 ∧ p.imK ≠ 0) := by
  rw [satisfiesEntanglementRestrictions_def, satisfiesR1_iff, satisfiesR2_def, satisfiesR3_def,
    biquatSupport_embedState1 hα hβ, quatSupport_eq_of_flags p]
  by_cases h1 : p.re = 0 <;> by_cases h2 : p.imI = 0 <;>
    by_cases h3 : p.imJ = 0 <;> by_cases h4 : p.imK = 0 <;>
    simp_all [mul_eq_zero]

/-- Exact coordinate classification of rotation quaternions $p \in \mathbb{H}[\mathbb{R}]$
satisfying `SatisfiesEntanglementRestrictions` for `embedState2 α β` when $\alpha \ne 0$ and
$\beta \ne 0$: either $p = (a_1, 0, a_3, 0)$ with $a_1, a_3 \ne 0$, or $p = (0, a_2, 0, a_4)$ with
$a_2, a_4 \ne 0$. -/
theorem satisfiesEntanglementRestrictions_embedState2_iff (p : ℍ[ℝ]) {α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    SatisfiesEntanglementRestrictions p (embedState2 α β) ↔
      (p.imI = 0 ∧ p.imK = 0 ∧ p.re ≠ 0 ∧ p.imJ ≠ 0) ∨
        (p.re = 0 ∧ p.imJ = 0 ∧ p.imI ≠ 0 ∧ p.imK ≠ 0) := by
  rw [satisfiesEntanglementRestrictions_def, satisfiesR1_iff, satisfiesR2_def, satisfiesR3_def,
    biquatSupport_embedState2 hα hβ, quatSupport_eq_of_flags p]
  by_cases h1 : p.re = 0 <;> by_cases h2 : p.imI = 0 <;>
    by_cases h3 : p.imJ = 0 <;> by_cases h4 : p.imK = 0 <;>
    simp_all [mul_eq_zero]

/-- Exact coordinate classification of rotation quaternions $p \in \mathbb{H}[\mathbb{R}]$
satisfying `SatisfiesEntanglementRestrictions` for `embedState3 α β` when $\alpha \ne 0$ and
$\beta \ne 0$: either $p = (a_1, a_2, 0, 0)$ with $a_1, a_2 \ne 0$, or $p = (0, 0, a_3, a_4)$ with
$a_3, a_4 \ne 0$. -/
theorem satisfiesEntanglementRestrictions_embedState3_iff (p : ℍ[ℝ]) {α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    SatisfiesEntanglementRestrictions p (embedState3 α β) ↔
      (p.imJ = 0 ∧ p.imK = 0 ∧ p.re ≠ 0 ∧ p.imI ≠ 0) ∨
        (p.re = 0 ∧ p.imI = 0 ∧ p.imJ ≠ 0 ∧ p.imK ≠ 0) := by
  rw [satisfiesEntanglementRestrictions_def, satisfiesR1_iff, satisfiesR2_def, satisfiesR3_def,
    biquatSupport_embedState3 hα hβ, quatSupport_eq_of_flags p]
  by_cases h1 : p.re = 0 <;> by_cases h2 : p.imI = 0 <;>
    by_cases h3 : p.imJ = 0 <;> by_cases h4 : p.imK = 0 <;>
    simp_all [mul_eq_zero]

/-- Exact coordinate classification of rotation quaternions $p \in \mathbb{H}[\mathbb{R}]$
satisfying `SatisfiesEntanglementRestrictions` for `embedState4 α β` when $\alpha \ne 0$ and
$\beta \ne 0$: either $p = (a_1, a_2, 0, 0)$ with $a_1, a_2 \ne 0$, or $p = (0, 0, a_3, a_4)$ with
$a_3, a_4 \ne 0$. -/
theorem satisfiesEntanglementRestrictions_embedState4_iff (p : ℍ[ℝ]) {α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    SatisfiesEntanglementRestrictions p (embedState4 α β) ↔
      (p.imJ = 0 ∧ p.imK = 0 ∧ p.re ≠ 0 ∧ p.imI ≠ 0) ∨
        (p.re = 0 ∧ p.imI = 0 ∧ p.imJ ≠ 0 ∧ p.imK ≠ 0) := by
  rw [satisfiesEntanglementRestrictions_def, satisfiesR1_iff, satisfiesR2_def, satisfiesR3_def,
    biquatSupport_embedState4 hα hβ, quatSupport_eq_of_flags p]
  by_cases h1 : p.re = 0 <;> by_cases h2 : p.imI = 0 <;>
    by_cases h3 : p.imJ = 0 <;> by_cases h4 : p.imK = 0 <;>
    simp_all [mul_eq_zero]

end RestrictionsAndClassification

end Papers.arxiv_2111_05640
