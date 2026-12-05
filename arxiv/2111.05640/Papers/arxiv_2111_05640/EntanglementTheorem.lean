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

public import Papers.arxiv_2111_05640.EntanglementMap
public import Papers.arxiv_2111_05640.RealQuaternionsPolar
public import Papers.arxiv_2111_05640.RightHandedFrames
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Quaternionic Bipartite Entanglement Theorem, Examples, Kocher Angle, and Rank Analysis

This module formalizes Theorem 1 (Cases 1–8), Examples 1–3, the Kocher $\pi/4$ maximal-entanglement
analysis from Section 3 (lines 410–515), and the amplitude-matrix / Schmidt rank comparison from
Section 4 ("Discussion", lines 520–526) of Lidia Obojska, *"A Quaternionic Map Causing Bipartite
Entanglement"* (`arXiv:2111.05640v1`), under standard Lean axioms:

1. **Cases 1–8 of Theorem 1 (Section 3, lines 464–508)**: explicit formulas for $\Lambda_p(q) =
   p q p$ and uniform concurrence $C(p q p) = 4\|\alpha\beta\| |a_i a_j|$ across `embedState1`..`4`
   and admissible unit two-coordinate rotation quaternions, plus
   `imK_realEntanglementMap_embedState3_imJ_imK_ne` for the fourth-coordinate sign in Case 6.
2. **Unified Theorem 1 and superposition sharpness (lines 461–508)**:
   `realEntanglementMap_isBiquatEntangled`, `realEntanglementMap_isBiquatEntangled_of_unit`, and
   `isBiquatSeparable_realEntanglementMap_of_mul_eq_zero` showing that when $\alpha = 0 \lor
   \beta = 0$, $\Lambda_p(q)$ stays separable for all Case 1–8 coordinate patterns.
3. **Examples 1–3 (lines 410–438)**: `example1P`/`Q`, `example1_setup`,
   `realEntanglementMap_example1`; `example2P`/`Q`, `example2_setup`,
   `realEntanglementMap_example2`, `realEntanglementMap_example2_ne`; and `example3P`/`Q`,
   `example3_setup`, `realEntanglementMap_example3`.
4. **Kocher $\pi/4$ maximal entanglement and Section 4 rank analysis (lines 512–526)**:
   `four_mul_norm_mul_abs_eq_one_iff`, `isMaximallyEntangled_kocher_cases`,
   `realRotCos_kocher_re_imJ`, and the `Matrix.rank` characterization
   `rank_biquatAmplitudeMatrix_eq_zero_iff`,
   `rank_biquatAmplitudeMatrix_eq_one_of_isBiquatSeparable`,
   `rank_biquatAmplitudeMatrix_eq_two_iff`, `det_biquatAmplitudeMatrix_realEntanglementMap_ne_zero`,
   and `rank_biquatAmplitudeMatrix_comparison`.

## Source correspondence

* `OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex` (Section 3
  lines 410–515 and Section 4 lines 520–526 of `arXiv:2111.05640v1`):
  - Examples 1–3 (lines 410–438): `example1P`..`example3Q`, `example1_setup`..`example3_setup`,
    `realEntanglementMap_example1`..`example3`, `realEntanglementMap_example2_ne`.
  - Theorem 1 & Cases 1–8 (lines 461–508): `realEntanglementMap_embedState1_re_imJ`..`4_imJ_imK`,
    `biquatConcurrence_realEntanglementMap_embedState1_re_imJ`..`4_imJ_imK`,
    `imK_realEntanglementMap_embedState3_imJ_imK_ne`, `realEntanglementMap_isBiquatEntangled`,
    `realEntanglementMap_isBiquatEntangled_of_unit`,
    `isBiquatSeparable_realEntanglementMap_of_mul_eq_zero`.
  - Kocher $\pi/4$ & Section 4 rank comparison (lines 512–526):
    `four_mul_norm_mul_abs_eq_one_iff`, `isMaximallyEntangled_kocher_cases`,
    `realRotCos_kocher_re_imJ`, `rank_biquatAmplitudeMatrix_eq_zero_iff`,
    `rank_biquatAmplitudeMatrix_eq_one_of_isBiquatSeparable`,
    `rank_biquatAmplitudeMatrix_eq_two_iff`,
    `det_biquatAmplitudeMatrix_realEntanglementMap_ne_zero`,
    `rank_biquatAmplitudeMatrix_comparison`.

## Formalization Notes

* **Case 2 five-tuple and subscript typos on lines 472 & 474 (`arXiv:2111.05640v1`)**: Line 472
  prints the 5-tuple $p = (0, a_2, 0, a_4, 0)$ instead of $p = (0, a_2, 0, a_4)$, and line 474
  prints the 5-tuple $p q p = (-\alpha, -\beta(a_2^2 - a_4^2), 0, -2\beta a_2 a_2, 0)$ with
  $-2\beta a_2 a_2$ instead of $(-\alpha, -\beta(a_2^2 - a_4^2), 0, -2\beta a_2 a_4)$ (whose
  concurrence on line 475 is $C = 4|\alpha\beta a_2 a_4|$);
  `realEntanglementMap_embedState1_imI_imK` proves the exact 4-tuple formula.
* **Case 6 fourth-coordinate sign on line 494 (`arXiv:2111.05640v1`)**: Line 494 prints
  $p q p = (-\alpha, 0, -\beta a_3^2 + \beta a_4^2, 2\beta a_3 a_4)$ with $+2\beta a_3 a_4$,
  whereas for $q = (\alpha, 0, \beta, 0)$ and $p = (0, 0, a_3, a_4)$ the fourth coordinate is
  $-2\beta a_3 a_4$ (`realEntanglementMap_embedState3_imJ_imK` and
  `imK_realEntanglementMap_embedState3_imJ_imK_ne`), leaving $C = 4|\alpha\beta a_3 a_4|$ unchanged.
* **Example 2 fourth-coordinate sign on line 423 (`arXiv:2111.05640v1`)**: Line 423 prints
  $\Lambda(q) = (-i/\sqrt{2}, 0, 0, -i/\sqrt{2})$ for $p = (0, 0, 1/\sqrt{2}, 1/\sqrt{2})$ and
  $q = (i/\sqrt{2}, 0, -i/\sqrt{2}, 0)$. Substituting $\beta = -i/\sqrt{2}$ and
  $a_3 = a_4 = 1/\sqrt{2}$ into $-2\beta a_3 a_4$ gives $+i/\sqrt{2}$, so
  $\Lambda(q) = (-i/\sqrt{2}, 0, 0, i/\sqrt{2})$ (`realEntanglementMap_example2` and
  `realEntanglementMap_example2_ne`). Also, in Examples 2 and 3 (lines 421 & 430) $\hat{w}$ denotes
  the normalized vector part of $\hat{q}\hat{v}$ (`example2_setup` and `example3_setup`).
-/

public section

namespace Papers.arxiv_2111_05640

open Quaternion
open scoped Matrix Quaternion RealInnerProductSpace TensorProduct

/-! ### 1. Explicit formulas for Cases 1–8 of Theorem 1 (Section 3, lines 464–508) -/

section TheoremOneCases

private lemma realEntanglementMap_eq_mk_mul (p : ℍ[ℝ]) (q : ℍ[ℂ]) :
    realEntanglementMap p q =
      (⟨(p.re : ℂ), (p.imI : ℂ), (p.imJ : ℂ), (p.imK : ℂ)⟩ : ℍ[ℂ]) * q *
        ⟨(p.re : ℂ), (p.imI : ℂ), (p.imJ : ℂ), (p.imK : ℂ)⟩ := by
  have hp : toComplex p = ⟨(p.re : ℂ), (p.imI : ℂ), (p.imJ : ℂ), (p.imK : ℂ)⟩ := by ext <;> simp
  rw [realEntanglementMap_apply, hp]

private lemma biquatConcurrence_of_det_eq {q : ℍ[ℂ]} {α β : ℂ} {a b : ℝ}
    (h : (q.re * q.imK - q.imI * q.imJ = 2 * α * β * (a : ℂ) * (b : ℂ)) ∨
      (q.re * q.imK - q.imI * q.imJ = -(2 * α * β * (a : ℂ) * (b : ℂ)))) :
    biquatConcurrence q = 4 * ‖α * β‖ * |a * b| := by
  rw [biquatConcurrence_def]
  rcases h with h | h <;> rw [h] <;> simp <;> ring

/-- For $q = (\alpha, \beta, 0, 0)$ (`embedState1 α β`) and unit rotation quaternion
$p = (a_1, 0, a_3, 0) \in \mathbb{H}[\mathbb{R}]$ with $a_1^2 + a_3^2 = 1$,
$\Lambda_p(q) = (\alpha(a_1^2 - a_3^2), \beta, 2\alpha a_1 a_3, 0)$. -/
theorem realEntanglementMap_embedState1_re_imJ (α β : ℂ) {a₁ a₃ : ℝ}
    (hp : a₁ ^ 2 + a₃ ^ 2 = 1) :
    realEntanglementMap ⟨a₁, 0, a₃, 0⟩ (embedState1 α β) =
      ⟨α * ((a₁ : ℂ) ^ 2 - (a₃ : ℂ) ^ 2), β, 2 * α * a₁ * a₃, 0⟩ := by
  have hpC : (a₁ : ℂ) ^ 2 + (a₃ : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  rw [realEntanglementMap_eq_mk_mul]
  ext <;> simp only [embedState1_def, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero] <;>
    first | ring1 | linear_combination β * hpC

/-- Wootters concurrence of $\Lambda_p(\mathrm{embedState1}\;\alpha\;\beta)$ for unit
$p = (a_1, 0, a_3, 0)$ equals $4\|\alpha\beta\| |a_1 a_3|$. -/
theorem biquatConcurrence_realEntanglementMap_embedState1_re_imJ (α β : ℂ) {a₁ a₃ : ℝ}
    (hp : a₁ ^ 2 + a₃ ^ 2 = 1) :
    biquatConcurrence (realEntanglementMap ⟨a₁, 0, a₃, 0⟩ (embedState1 α β)) =
      4 * ‖α * β‖ * |a₁ * a₃| := by
  rw [realEntanglementMap_embedState1_re_imJ α β hp]
  exact biquatConcurrence_of_det_eq (Or.inr (by dsimp; ring))

/-- For $q = (\alpha, \beta, 0, 0)$ (`embedState1 α β`) and unit rotation quaternion
$p = (0, a_2, 0, a_4) \in \mathbb{H}[\mathbb{R}]$ with $a_2^2 + a_4^2 = 1$,
$\Lambda_p(q) = (-\alpha, -\beta(a_2^2 - a_4^2), 0, -2\beta a_2 a_4)$. -/
theorem realEntanglementMap_embedState1_imI_imK (α β : ℂ) {a₂ a₄ : ℝ}
    (hp : a₂ ^ 2 + a₄ ^ 2 = 1) :
    realEntanglementMap ⟨0, a₂, 0, a₄⟩ (embedState1 α β) =
      ⟨-α, -β * ((a₂ : ℂ) ^ 2 - (a₄ : ℂ) ^ 2), 0, -2 * β * a₂ * a₄⟩ := by
  have hpC : (a₂ : ℂ) ^ 2 + (a₄ : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  rw [realEntanglementMap_eq_mk_mul]
  ext <;> simp only [embedState1_def, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero] <;>
    first | ring1 | linear_combination -α * hpC

/-- Wootters concurrence of $\Lambda_p(\mathrm{embedState1}\;\alpha\;\beta)$ for unit
$p = (0, a_2, 0, a_4)$ equals $4\|\alpha\beta\| |a_2 a_4|$. -/
theorem biquatConcurrence_realEntanglementMap_embedState1_imI_imK (α β : ℂ) {a₂ a₄ : ℝ}
    (hp : a₂ ^ 2 + a₄ ^ 2 = 1) :
    biquatConcurrence (realEntanglementMap ⟨0, a₂, 0, a₄⟩ (embedState1 α β)) =
      4 * ‖α * β‖ * |a₂ * a₄| := by
  rw [realEntanglementMap_embedState1_imI_imK α β hp]
  exact biquatConcurrence_of_det_eq (Or.inl (by dsimp; ring))

/-- For $q = (0, 0, \alpha, \beta)$ (`embedState2 α β`) and unit rotation quaternion
$p = (a_1, 0, a_3, 0) \in \mathbb{H}[\mathbb{R}]$ with $a_1^2 + a_3^2 = 1$,
$\Lambda_p(q) = (-2\alpha a_1 a_3, 0, \alpha(a_1^2 - a_3^2), \beta)$. -/
theorem realEntanglementMap_embedState2_re_imJ (α β : ℂ) {a₁ a₃ : ℝ}
    (hp : a₁ ^ 2 + a₃ ^ 2 = 1) :
    realEntanglementMap ⟨a₁, 0, a₃, 0⟩ (embedState2 α β) =
      ⟨-2 * α * a₁ * a₃, 0, α * ((a₁ : ℂ) ^ 2 - (a₃ : ℂ) ^ 2), β⟩ := by
  have hpC : (a₁ : ℂ) ^ 2 + (a₃ : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  rw [realEntanglementMap_eq_mk_mul]
  ext <;> simp only [embedState2_def, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero] <;>
    first | ring1 | linear_combination β * hpC

/-- Wootters concurrence of $\Lambda_p(\mathrm{embedState2}\;\alpha\;\beta)$ for unit
$p = (a_1, 0, a_3, 0)$ equals $4\|\alpha\beta\| |a_1 a_3|$. -/
theorem biquatConcurrence_realEntanglementMap_embedState2_re_imJ (α β : ℂ) {a₁ a₃ : ℝ}
    (hp : a₁ ^ 2 + a₃ ^ 2 = 1) :
    biquatConcurrence (realEntanglementMap ⟨a₁, 0, a₃, 0⟩ (embedState2 α β)) =
      4 * ‖α * β‖ * |a₁ * a₃| := by
  rw [realEntanglementMap_embedState2_re_imJ α β hp]
  exact biquatConcurrence_of_det_eq (Or.inr (by dsimp; ring))

/-- For $q = (0, 0, \alpha, \beta)$ (`embedState2 α β`) and unit rotation quaternion
$p = (0, a_2, 0, a_4) \in \mathbb{H}[\mathbb{R}]$ with $a_2^2 + a_4^2 = 1$,
$\Lambda_p(q) = (0, -2\beta a_2 a_4, \alpha, -\beta(a_4^2 - a_2^2))$. -/
theorem realEntanglementMap_embedState2_imI_imK (α β : ℂ) {a₂ a₄ : ℝ}
    (hp : a₂ ^ 2 + a₄ ^ 2 = 1) :
    realEntanglementMap ⟨0, a₂, 0, a₄⟩ (embedState2 α β) =
      ⟨0, -2 * β * a₂ * a₄, α, -β * ((a₄ : ℂ) ^ 2 - (a₂ : ℂ) ^ 2)⟩ := by
  have hpC : (a₂ : ℂ) ^ 2 + (a₄ : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  rw [realEntanglementMap_eq_mk_mul]
  ext <;> simp only [embedState2_def, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero] <;>
    first | ring1 | linear_combination α * hpC

/-- Wootters concurrence of $\Lambda_p(\mathrm{embedState2}\;\alpha\;\beta)$ for unit
$p = (0, a_2, 0, a_4)$ equals $4\|\alpha\beta\| |a_2 a_4|$. -/
theorem biquatConcurrence_realEntanglementMap_embedState2_imI_imK (α β : ℂ) {a₂ a₄ : ℝ}
    (hp : a₂ ^ 2 + a₄ ^ 2 = 1) :
    biquatConcurrence (realEntanglementMap ⟨0, a₂, 0, a₄⟩ (embedState2 α β)) =
      4 * ‖α * β‖ * |a₂ * a₄| := by
  rw [realEntanglementMap_embedState2_imI_imK α β hp]
  exact biquatConcurrence_of_det_eq (Or.inl (by dsimp; ring))

/-- For $q = (\alpha, 0, \beta, 0)$ (`embedState3 α β`) and unit rotation quaternion
$p = (a_1, a_2, 0, 0) \in \mathbb{H}[\mathbb{R}]$ with $a_1^2 + a_2^2 = 1$,
$\Lambda_p(q) = (\alpha a_1^2 - \alpha a_2^2, 2\alpha a_1 a_2, \beta, 0)$. -/
theorem realEntanglementMap_embedState3_re_imI (α β : ℂ) {a₁ a₂ : ℝ}
    (hp : a₁ ^ 2 + a₂ ^ 2 = 1) :
    realEntanglementMap ⟨a₁, a₂, 0, 0⟩ (embedState3 α β) =
      ⟨α * (a₁ : ℂ) ^ 2 - α * (a₂ : ℂ) ^ 2, 2 * α * a₁ * a₂, β, 0⟩ := by
  have hpC : (a₁ : ℂ) ^ 2 + (a₂ : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  rw [realEntanglementMap_eq_mk_mul]
  ext <;> simp only [embedState3_def, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero] <;>
    first | ring1 | linear_combination β * hpC

/-- Wootters concurrence of $\Lambda_p(\mathrm{embedState3}\;\alpha\;\beta)$ for unit
$p = (a_1, a_2, 0, 0)$ equals $4\|\alpha\beta\| |a_1 a_2|$. -/
theorem biquatConcurrence_realEntanglementMap_embedState3_re_imI (α β : ℂ) {a₁ a₂ : ℝ}
    (hp : a₁ ^ 2 + a₂ ^ 2 = 1) :
    biquatConcurrence (realEntanglementMap ⟨a₁, a₂, 0, 0⟩ (embedState3 α β)) =
      4 * ‖α * β‖ * |a₁ * a₂| := by
  rw [realEntanglementMap_embedState3_re_imI α β hp]
  exact biquatConcurrence_of_det_eq (Or.inr (by dsimp; ring))

/-- For $q = (\alpha, 0, \beta, 0)$ (`embedState3 α β`) and unit rotation quaternion
$p = (0, 0, a_3, a_4) \in \mathbb{H}[\mathbb{R}]$ with $a_3^2 + a_4^2 = 1$,
$\Lambda_p(q) = (-\alpha, 0, -\beta a_3^2 + \beta a_4^2, -2\beta a_3 a_4)$. -/
theorem realEntanglementMap_embedState3_imJ_imK (α β : ℂ) {a₃ a₄ : ℝ}
    (hp : a₃ ^ 2 + a₄ ^ 2 = 1) :
    realEntanglementMap ⟨0, 0, a₃, a₄⟩ (embedState3 α β) =
      ⟨-α, 0, -β * (a₃ : ℂ) ^ 2 + β * (a₄ : ℂ) ^ 2, -2 * β * a₃ * a₄⟩ := by
  have hpC : (a₃ : ℂ) ^ 2 + (a₄ : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  rw [realEntanglementMap_eq_mk_mul]
  ext <;> simp only [embedState3_def, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero] <;>
    first | ring1 | linear_combination -α * hpC

/-- Whenever $\beta \ne 0$, $a_3 \ne 0$, and $a_4 \ne 0$, the fourth coordinate of
`realEntanglementMap ⟨0, 0, a₃, a₄⟩ (embedState3 α β)` equals $-2\beta a_3 a_4$ and is strictly
distinct from $+2\beta a_3 a_4$. -/
theorem imK_realEntanglementMap_embedState3_imJ_imK_ne (α : ℂ) {β : ℂ} {a₃ a₄ : ℝ}
    (hβ : β ≠ 0) (ha₃ : a₃ ≠ 0) (ha₄ : a₄ ≠ 0) :
    (realEntanglementMap ⟨0, 0, a₃, a₄⟩ (embedState3 α β)).imK ≠
      2 * β * (a₃ : ℂ) * (a₄ : ℂ) := by
  have himK : (realEntanglementMap ⟨0, 0, a₃, a₄⟩ (embedState3 α β)).imK =
      -2 * β * (a₃ : ℂ) * (a₄ : ℂ) := by
    rw [realEntanglementMap_eq_mk_mul]; simp [embedState3_def]; ring
  rw [himK]
  intro h
  exact mul_ne_zero (mul_ne_zero hβ (Complex.ofReal_ne_zero.mpr ha₃))
    (Complex.ofReal_ne_zero.mpr ha₄) (by linear_combination -(1 / 4 : ℂ) * h)

/-- Wootters concurrence of $\Lambda_p(\mathrm{embedState3}\;\alpha\;\beta)$ for unit
$p = (0, 0, a_3, a_4)$ equals $4\|\alpha\beta\| |a_3 a_4|$. -/
theorem biquatConcurrence_realEntanglementMap_embedState3_imJ_imK (α β : ℂ) {a₃ a₄ : ℝ}
    (hp : a₃ ^ 2 + a₄ ^ 2 = 1) :
    biquatConcurrence (realEntanglementMap ⟨0, 0, a₃, a₄⟩ (embedState3 α β)) =
      4 * ‖α * β‖ * |a₃ * a₄| := by
  rw [realEntanglementMap_embedState3_imJ_imK α β hp]
  exact biquatConcurrence_of_det_eq (Or.inl (by dsimp; ring))

/-- For $q = (0, \alpha, 0, \beta)$ (`embedState4 α β`) and unit rotation quaternion
$p = (a_1, a_2, 0, 0) \in \mathbb{H}[\mathbb{R}]$ with $a_1^2 + a_2^2 = 1$,
$\Lambda_p(q) = (-2\alpha a_1 a_2, \alpha a_1^2 - \alpha a_2^2, 0, \beta)$. -/
theorem realEntanglementMap_embedState4_re_imI (α β : ℂ) {a₁ a₂ : ℝ}
    (hp : a₁ ^ 2 + a₂ ^ 2 = 1) :
    realEntanglementMap ⟨a₁, a₂, 0, 0⟩ (embedState4 α β) =
      ⟨-2 * α * a₁ * a₂, α * (a₁ : ℂ) ^ 2 - α * (a₂ : ℂ) ^ 2, 0, β⟩ := by
  have hpC : (a₁ : ℂ) ^ 2 + (a₂ : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  rw [realEntanglementMap_eq_mk_mul]
  ext <;> simp only [embedState4_def, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero] <;>
    first | ring1 | linear_combination β * hpC

/-- Wootters concurrence of $\Lambda_p(\mathrm{embedState4}\;\alpha\;\beta)$ for unit
$p = (a_1, a_2, 0, 0)$ equals $4\|\alpha\beta\| |a_1 a_2|$. -/
theorem biquatConcurrence_realEntanglementMap_embedState4_re_imI (α β : ℂ) {a₁ a₂ : ℝ}
    (hp : a₁ ^ 2 + a₂ ^ 2 = 1) :
    biquatConcurrence (realEntanglementMap ⟨a₁, a₂, 0, 0⟩ (embedState4 α β)) =
      4 * ‖α * β‖ * |a₁ * a₂| := by
  rw [realEntanglementMap_embedState4_re_imI α β hp]
  exact biquatConcurrence_of_det_eq (Or.inr (by dsimp; ring))

/-- For $q = (0, \alpha, 0, \beta)$ (`embedState4 α β`) and unit rotation quaternion
$p = (0, 0, a_3, a_4) \in \mathbb{H}[\mathbb{R}]$ with $a_3^2 + a_4^2 = 1$,
$\Lambda_p(q) = (0, \alpha, -2\beta a_3 a_4, \beta a_3^2 - \beta a_4^2)$. -/
theorem realEntanglementMap_embedState4_imJ_imK (α β : ℂ) {a₃ a₄ : ℝ}
    (hp : a₃ ^ 2 + a₄ ^ 2 = 1) :
    realEntanglementMap ⟨0, 0, a₃, a₄⟩ (embedState4 α β) =
      ⟨0, α, -2 * β * a₃ * a₄, β * (a₃ : ℂ) ^ 2 - β * (a₄ : ℂ) ^ 2⟩ := by
  have hpC : (a₃ : ℂ) ^ 2 + (a₄ : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  rw [realEntanglementMap_eq_mk_mul]
  ext <;> simp only [embedState4_def, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero] <;>
    first | ring1 | linear_combination α * hpC

/-- Wootters concurrence of $\Lambda_p(\mathrm{embedState4}\;\alpha\;\beta)$ for unit
$p = (0, 0, a_3, a_4)$ equals $4\|\alpha\beta\| |a_3 a_4|$. -/
theorem biquatConcurrence_realEntanglementMap_embedState4_imJ_imK (α β : ℂ) {a₃ a₄ : ℝ}
    (hp : a₃ ^ 2 + a₄ ^ 2 = 1) :
    biquatConcurrence (realEntanglementMap ⟨0, 0, a₃, a₄⟩ (embedState4 α β)) =
      4 * ‖α * β‖ * |a₃ * a₄| := by
  rw [realEntanglementMap_embedState4_imJ_imK α β hp]
  exact biquatConcurrence_of_det_eq (Or.inl (by dsimp; ring))

end TheoremOneCases

/-! ### 2. Unified Theorem 1 and Superposition Sharpness (Section 3, lines 461–508) -/

section UnifiedTheoremAndSharpness

private lemma prod_real_pair_ne_zero {α β : ℂ} {a b : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    2 * α * β * (a : ℂ) * (b : ℂ) * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
  have hsq : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (add_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hα) hβ)
    (Complex.ofReal_ne_zero.mpr ha)) (Complex.ofReal_ne_zero.mpr hb)) hsq

/-- For every embedded single-particle superposition state $q \in \mathbb{H}[\mathbb{C}]$
(`hq : IsEmbeddedQubitState q α β` with $\alpha \ne 0$ and $\beta \ne 0$) and every real rotation
quaternion $p \in \mathbb{H}[\mathbb{R}]$ satisfying `SatisfiesEntanglementRestrictions p q`, the
transformed state $\Lambda_p(q) = p q p$ is bipartite entangled
(`IsBiquatEntangled (realEntanglementMap p q)`). -/
theorem realEntanglementMap_isBiquatEntangled {p : ℍ[ℝ]} {q : ℍ[ℂ]} {α β : ℂ}
    (hq : IsEmbeddedQubitState q α β) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hp : SatisfiesEntanglementRestrictions p q) :
    IsBiquatEntangled (realEntanglementMap p q) := by
  rw [isEmbeddedQubitState_iff] at hq
  rw [isBiquatEntangled_iff, realEntanglementMap_eq_mk_mul]
  rcases hq with rfl | rfl | rfl | rfl
  · rcases (satisfiesEntanglementRestrictions_embedState1_iff p hα hβ).mp hp with
      ⟨h2, h4, h1, h3⟩ | ⟨h1, h3, h2, h4⟩
    · simp only [embedState1_def, h2, h4, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero]
      exact fun hEq ↦ prod_real_pair_ne_zero hα hβ h1 h3 (by linear_combination -hEq)
    · simp only [embedState1_def, h1, h3, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero]
      exact fun hEq ↦ prod_real_pair_ne_zero hα hβ h2 h4 (by linear_combination hEq)
  · rcases (satisfiesEntanglementRestrictions_embedState2_iff p hα hβ).mp hp with
      ⟨h2, h4, h1, h3⟩ | ⟨h1, h3, h2, h4⟩
    · simp only [embedState2_def, h2, h4, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero]
      exact fun hEq ↦ prod_real_pair_ne_zero hα hβ h1 h3 (by linear_combination -hEq)
    · simp only [embedState2_def, h1, h3, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero]
      exact fun hEq ↦ prod_real_pair_ne_zero hα hβ h2 h4 (by linear_combination hEq)
  · rcases (satisfiesEntanglementRestrictions_embedState3_iff p hα hβ).mp hp with
      ⟨h3, h4, h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · simp only [embedState3_def, h3, h4, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero]
      exact fun hEq ↦ prod_real_pair_ne_zero hα hβ h1 h2 (by linear_combination -hEq)
    · simp only [embedState3_def, h1, h2, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero]
      exact fun hEq ↦ prod_real_pair_ne_zero hα hβ h3 h4 (by linear_combination hEq)
  · rcases (satisfiesEntanglementRestrictions_embedState4_iff p hα hβ).mp hp with
      ⟨h3, h4, h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · simp only [embedState4_def, h3, h4, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero]
      exact fun hEq ↦ prod_real_pair_ne_zero hα hβ h1 h2 (by linear_combination -hEq)
    · simp only [embedState4_def, h1, h2, re_mul, imI_mul, imJ_mul, imK_mul, Complex.ofReal_zero]
      exact fun hEq ↦ prod_real_pair_ne_zero hα hβ h3 h4 (by linear_combination hEq)

/-- Unit-norm specialization of `realEntanglementMap_isBiquatEntangled`: when `p.normSq = 1` and
`SatisfiesEntanglementRestrictions p q` holds for an embedded superposition state `q`
($\alpha \ne 0$, $\beta \ne 0$), $\Lambda_p(q) = p q p$ is bipartite entangled and preserves the
Hermitian state norm $N_{\Lambda_p(q)} = N_q$. -/
theorem realEntanglementMap_isBiquatEntangled_of_unit {p : ℍ[ℝ]} {q : ℍ[ℂ]} {α β : ℂ}
    (hq : IsEmbeddedQubitState q α β) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hp_norm : p.normSq = 1) (hp : SatisfiesEntanglementRestrictions p q) :
    IsBiquatEntangled (realEntanglementMap p q) ∧
      hermitianNormSq (realEntanglementMap p q) = hermitianNormSq q :=
  ⟨realEntanglementMap_isBiquatEntangled hq hα hβ hp,
    hermitianNormSq_realEntanglementMap_of_normSq_eq_one hp_norm q⟩

/-- Sharpness of the superposition hypothesis $\alpha \ne 0 \land \beta \ne 0$: for any embedded
state `hq : IsEmbeddedQubitState q α β` with $\alpha = 0 \lor \beta = 0$ and any rotation
quaternion $p \in \mathbb{H}[\mathbb{R}]$ belonging to one of the four admissible two-coordinate
patterns $(0, a_2, 0, a_4)$, $(a_1, 0, a_3, 0)$, $(a_1, a_2, 0, 0)$, or $(0, 0, a_3, a_4)$, the
output state `realEntanglementMap p q` remains separable. -/
theorem isBiquatSeparable_realEntanglementMap_of_mul_eq_zero {p : ℍ[ℝ]} {q : ℍ[ℂ]} {α β : ℂ}
    (hq : IsEmbeddedQubitState q α β) (hαβ : α = 0 ∨ β = 0)
    (hp : (p.re = 0 ∧ p.imJ = 0) ∨ (p.imI = 0 ∧ p.imK = 0) ∨
      (p.imJ = 0 ∧ p.imK = 0) ∨ (p.re = 0 ∧ p.imI = 0)) :
    IsBiquatSeparable (realEntanglementMap p q) := by
  rw [isEmbeddedQubitState_iff] at hq
  rw [isBiquatSeparable_iff, realEntanglementMap_eq_mk_mul]
  rcases hq with rfl | rfl | rfl | rfl <;>
    rcases hαβ with rfl | rfl <;>
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [embedState1_def, embedState2_def, embedState3_def, embedState4_def, h1, h2]

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem 1
(`realEntanglementMap_isBiquatEntangled_of_unit` and `rank_biquatAmplitudeMatrix_comparison`):
there exist `p : ℍ[ℝ]`, `q : ℍ[ℂ]`, and `α β : ℂ` simultaneously satisfying `p.normSq = 1`,
`IsNormalizedQubitPair α β`, `IsSuperpositionQubitPair α β`, `IsEmbeddedQubitState q α β`, and
`SatisfiesEntanglementRestrictions p q` (and producing a maximally entangled state of amplitude
rank `2`). -/
theorem entanglementTheorem_nonvacuity_witness :
    ∃ (p : ℍ[ℝ]) (q : ℍ[ℂ]) (α β : ℂ),
      p.normSq = 1 ∧
      IsNormalizedQubitPair α β ∧
      IsSuperpositionQubitPair α β ∧
      IsEmbeddedQubitState q α β ∧
      SatisfiesEntanglementRestrictions p q ∧
      IsBiquatEntangled (realEntanglementMap p q) ∧
      IsMaximallyEntangled (realEntanglementMap p q) := by
  have h1 : (Complex.I / (√(2 : ℝ) : ℂ)) ≠ 0 := div_ne_zero Complex.I_ne_zero
    (by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have h2 : (-Complex.I / (√(2 : ℝ) : ℂ)) ≠ 0 := by rw [neg_div]; exact neg_ne_zero.mpr h1
  have hsq : (1 / √(2 : ℝ)) ^ 2 + (1 / √(2 : ℝ)) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let p0 : ℍ[ℝ] := ⟨1 / √2, 0, 1 / √2, 0⟩
  have hp : p0.normSq = 1 := by
    simp only [p0, normSq_def']; linarith [sq (1 / √(2 : ℝ))]
  have hnorm : IsNormalizedQubitPair (Complex.I / √2) (-Complex.I / √2) := by
    rw [isNormalizedQubitPair_iff, norm_div, Complex.norm_I, norm_div, norm_neg, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsup : IsSuperpositionQubitPair (Complex.I / √2) (-Complex.I / √2) :=
    (isSuperpositionQubitPair_iff _ _).mpr ⟨h1, h2⟩
  have hemb : IsEmbeddedQubitState (embedState1 (Complex.I / √2) (-Complex.I / √2))
      (Complex.I / √2) (-Complex.I / √2) :=
    (isEmbeddedQubitState_iff _ _ _).mpr (Or.inl rfl)
  have hrest : SatisfiesEntanglementRestrictions ⟨1 / √2, 0, 1 / √2, 0⟩
      (embedState1 (Complex.I / √2) (-Complex.I / √2)) := by
    rw [satisfiesEntanglementRestrictions_embedState1_iff _ h1 h2]
    left; simp
  have hent : IsBiquatEntangled (realEntanglementMap ⟨1 / √2, 0, 1 / √2, 0⟩
      (embedState1 (Complex.I / √2) (-Complex.I / √2))) :=
    realEntanglementMap_isBiquatEntangled hemb h1 h2 hrest
  have hmax : IsMaximallyEntangled (realEntanglementMap ⟨1 / √2, 0, 1 / √2, 0⟩
      (embedState1 (Complex.I / √2) (-Complex.I / √2))) := by
    rw [isMaximallyEntangled_def,
      biquatConcurrence_realEntanglementMap_embedState1_re_imJ _ _ hsq]
    have hpos : 0 ≤ (1 / √(2 : ℝ)) * (1 / √(2 : ℝ)) := by positivity
    rw [norm_mul, norm_div, Complex.norm_I, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg hpos]
    have hr := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc
      4 * (1 / √(2 : ℝ) * (1 / √(2 : ℝ))) * (1 / √(2 : ℝ) * (1 / √(2 : ℝ))) =
          4 / ((√(2 : ℝ) * √(2 : ℝ)) * (√(2 : ℝ) * √(2 : ℝ))) := by ring
      _ = 1 := by rw [hr]; norm_num
  exact ⟨⟨1 / √2, 0, 1 / √2, 0⟩, embedState1 (Complex.I / √2) (-Complex.I / √2),
    Complex.I / √2, -Complex.I / √2, hp, hnorm, hsup, hemb, hrest, hent, hmax⟩

end UnifiedTheoremAndSharpness

/-! ### 3. Examples 1–3 (Section 3, lines 410–438) -/

section BenchmarkExamples

private lemma I_div_sqrt_two_ne_zero : (Complex.I / (√(2 : ℝ) : ℂ)) ≠ 0 := by
  refine div_ne_zero Complex.I_ne_zero ?_
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)

private lemma neg_I_div_sqrt_two_ne_zero : (-Complex.I / (√(2 : ℝ) : ℂ)) ≠ 0 := by
  rw [neg_div]; exact neg_ne_zero.mpr I_div_sqrt_two_ne_zero

private lemma inv_sqrt_two_sq_add : (1 / √(2 : ℝ)) ^ 2 + (1 / √(2 : ℝ)) ^ 2 = 1 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma norm_I_div_sqrt_two : ‖(Complex.I / (√(2 : ℝ) : ℂ))‖ = 1 / √(2 : ℝ) := by
  rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]

private lemma two_mul_inv_sqrt_two_sq : 2 * (1 / √(2 : ℝ) * (1 / √(2 : ℝ))) = 1 := by
  have h2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  calc
    2 * (1 / √(2 : ℝ) * (1 / √(2 : ℝ))) = 2 / (√(2 : ℝ) * √(2 : ℝ)) := by ring
    _ = 1 := by rw [h2]; norm_num

private lemma two_mul_inv_sqrt_two_mul_inv_sqrt_two_complex :
    (2 : ℂ) * ((1 / √(2 : ℝ) : ℝ) : ℂ) * ((1 / √(2 : ℝ) : ℝ) : ℂ) = 1 := by
  have h : (2 : ℝ) * (1 / √(2 : ℝ)) * (1 / √(2 : ℝ)) = 1 := by linarith [two_mul_inv_sqrt_two_sq]
  exact_mod_cast h

/-- First benchmark rotation quaternion $p = (1/\sqrt{2}, 0, 1/\sqrt{2}, 0)$ in `ℍ[ℝ]`. -/
noncomputable def example1P : ℍ[ℝ] := ⟨1 / √2, 0, 1 / √2, 0⟩
theorem example1P_def : example1P = ⟨1 / √2, 0, 1 / √2, 0⟩ := by rfl

/-- First benchmark initial state $q = (i/\sqrt{2}, -i/\sqrt{2}, 0, 0)$ in `ℍ[ℂ]`. -/
noncomputable def example1Q : ℍ[ℂ] := embedState1 (Complex.I / √2) (-Complex.I / √2)
theorem example1Q_def : example1Q = embedState1 (Complex.I / √2) (-Complex.I / √2) := by rfl

/-- `example1P` has unit norm $N_p = 1$ and satisfies `SatisfiesEntanglementRestrictions` for
`example1Q`, while the pure axes $\hat{q} = \mathbf{i}$, $\hat{v} = \mathbf{j}$, and
$\hat{w} = \hat{q}\hat{v} = \mathbf{k}$ form a right-handed pure frame. -/
theorem example1_setup :
    example1P.normSq = 1 ∧ SatisfiesEntanglementRestrictions example1P example1Q ∧
      IsRightHandedPureFrame (basisJ ℝ) (basisK ℝ) (basisI ℝ) ∧
      basisI ℝ * basisJ ℝ = basisK ℝ := by
  refine ⟨?_, ?_, isRightHandedPureFrame_basisJ_basisK_basisI, basisI_mul_basisJ⟩
  · simp only [example1P_def, normSq_def']; linarith [inv_sqrt_two_sq_add, sq (1 / √(2 : ℝ))]
  · rw [example1Q_def, satisfiesEntanglementRestrictions_embedState1_iff _ I_div_sqrt_two_ne_zero
      neg_I_div_sqrt_two_ne_zero]
    left; simp [example1P_def]

/-- Action of `realEntanglementMap` on `(example1P, example1Q)`:
$\Lambda_p(q) = (0, -i/\sqrt{2}, i/\sqrt{2}, 0)$, annihilating the scalar coordinate and yielding a
maximally entangled state. -/
theorem realEntanglementMap_example1 :
    realEntanglementMap example1P example1Q = ⟨0, -Complex.I / √2, Complex.I / √2, 0⟩ ∧
      (realEntanglementMap example1P example1Q).re = 0 ∧
      IsMaximallyEntangled (realEntanglementMap example1P example1Q) := by
  have hmap : realEntanglementMap example1P example1Q =
      ⟨0, -Complex.I / √2, Complex.I / √2, 0⟩ := by
    rw [example1P_def, example1Q_def,
      realEntanglementMap_embedState1_re_imJ _ _ inv_sqrt_two_sq_add]
    have hmul := two_mul_inv_sqrt_two_mul_inv_sqrt_two_complex
    ext <;> dsimp <;> first | ring1 | linear_combination (Complex.I / (√(2 : ℝ) : ℂ)) * hmul
  refine ⟨hmap, by rw [hmap], ?_⟩
  rw [isMaximallyEntangled_def, hmap, biquatConcurrence_def]
  simp only [zero_mul, zero_sub, norm_neg, norm_mul, neg_div, norm_I_div_sqrt_two,
    two_mul_inv_sqrt_two_sq]

/-- Second benchmark rotation quaternion $p = (0, 0, 1/\sqrt{2}, 1/\sqrt{2})$ in `ℍ[ℝ]`. -/
noncomputable def example2P : ℍ[ℝ] := ⟨0, 0, 1 / √2, 1 / √2⟩
theorem example2P_def : example2P = ⟨0, 0, 1 / √2, 1 / √2⟩ := by rfl

/-- Second benchmark initial state $q = (i/\sqrt{2}, 0, -i/\sqrt{2}, 0)$ in `ℍ[ℂ]`. -/
noncomputable def example2Q : ℍ[ℂ] := embedState3 (Complex.I / √2) (-Complex.I / √2)
theorem example2Q_def : example2Q = embedState3 (Complex.I / √2) (-Complex.I / √2) := by rfl

/-- `example2P` has unit norm $N_p = 1$ and satisfies `SatisfiesEntanglementRestrictions` for
`example2Q`, while for $\hat{q} = \mathbf{j}$ and $\hat{v} = (0, 0, 1/\sqrt{2}, 1/\sqrt{2})$ the
vector part of $\hat{q}\hat{v}$ equals $(1/\sqrt{2})\mathbf{i}$ (normalizing to $\hat{w} =
\mathbf{i}$). -/
theorem example2_setup :
    example2P.normSq = 1 ∧ SatisfiesEntanglementRestrictions example2P example2Q ∧
      (basisJ ℝ * ⟨0, 0, 1 / √2, 1 / √2⟩).im = (1 / √2 : ℝ) • basisI ℝ := by
  refine ⟨?_, ?_, by ext <;> simp⟩
  · simp only [example2P_def, normSq_def']; linarith [inv_sqrt_two_sq_add, sq (1 / √(2 : ℝ))]
  · rw [example2Q_def, satisfiesEntanglementRestrictions_embedState3_iff _ I_div_sqrt_two_ne_zero
      neg_I_div_sqrt_two_ne_zero]
    right; simp [example2P_def]

/-- Action of `realEntanglementMap` on `(example2P, example2Q)`:
$\Lambda_p(q) = (-i/\sqrt{2}, 0, 0, i/\sqrt{2})$, annihilating the $\mathbf{j}$-coordinate and
yielding a maximally entangled state. -/
theorem realEntanglementMap_example2 :
    realEntanglementMap example2P example2Q = ⟨-Complex.I / √2, 0, 0, Complex.I / √2⟩ ∧
      (realEntanglementMap example2P example2Q).imJ = 0 ∧
      IsMaximallyEntangled (realEntanglementMap example2P example2Q) := by
  have hmap : realEntanglementMap example2P example2Q =
      ⟨-Complex.I / √2, 0, 0, Complex.I / √2⟩ := by
    rw [example2P_def, example2Q_def,
      realEntanglementMap_embedState3_imJ_imK _ _ inv_sqrt_two_sq_add]
    have hmul := two_mul_inv_sqrt_two_mul_inv_sqrt_two_complex
    ext <;> dsimp <;> first | ring1 | linear_combination (Complex.I / (√(2 : ℝ) : ℂ)) * hmul
  refine ⟨hmap, by rw [hmap], ?_⟩
  rw [isMaximallyEntangled_def, hmap, biquatConcurrence_def]
  simp only [mul_zero, sub_zero, norm_mul, neg_div, norm_neg, norm_I_div_sqrt_two,
    two_mul_inv_sqrt_two_sq]

/-- The fourth coordinate of `realEntanglementMap example2P example2Q` is $+i/\sqrt{2}$ rather than
$-i/\sqrt{2}$, hence `realEntanglementMap example2P example2Q` is distinct from
`⟨-Complex.I / √2, 0, 0, -Complex.I / √2⟩`. -/
theorem realEntanglementMap_example2_ne :
    realEntanglementMap example2P example2Q ≠ ⟨-Complex.I / √2, 0, 0, -Complex.I / √2⟩ := by
  rw [realEntanglementMap_example2.1]
  intro h
  have himK := congrArg QuaternionAlgebra.imK h
  dsimp at himK
  exact I_div_sqrt_two_ne_zero (by linear_combination (1 / 2 : ℂ) * himK)

/-- Third benchmark rotation quaternion $p = (0, 0, 1/\sqrt{2}, 1/\sqrt{2})$ in `ℍ[ℝ]`, coinciding
with `example2P`. -/
noncomputable abbrev example3P : ℍ[ℝ] := example2P

/-- Third benchmark initial state $q = (0, i/\sqrt{2}, 0, i/\sqrt{2})$ in `ℍ[ℂ]`. -/
noncomputable def example3Q : ℍ[ℂ] := embedState4 (Complex.I / √2) (Complex.I / √2)
theorem example3Q_def : example3Q = embedState4 (Complex.I / √2) (Complex.I / √2) := by rfl

/-- `example3P` has unit norm $N_p = 1$ and satisfies `SatisfiesEntanglementRestrictions` for
`example3Q`, while for $\hat{q} = (0, 1/\sqrt{2}, 0, 1/\sqrt{2})$ and
$\hat{v} = (0, 0, 1/\sqrt{2}, 1/\sqrt{2})$ the vector part of $\hat{q}\hat{v}$ equals
$(0, -1/2, -1/2, 1/2) = \frac{\sqrt{3}}{2}(0, -1/\sqrt{3}, -1/\sqrt{3}, 1/\sqrt{3})$. -/
theorem example3_setup :
    example3P.normSq = 1 ∧ SatisfiesEntanglementRestrictions example3P example3Q ∧
      ((⟨0, 1 / √2, 0, 1 / √2⟩ : ℍ[ℝ]) * ⟨0, 0, 1 / √2, 1 / √2⟩).im =
        ⟨0, -1 / 2, -1 / 2, 1 / 2⟩ := by
  refine ⟨example2_setup.1, ?_, ?_⟩
  · rw [example3Q_def, satisfiesEntanglementRestrictions_embedState4_iff _ I_div_sqrt_two_ne_zero
      I_div_sqrt_two_ne_zero]
    right; simp [example2P_def]
  · have h2 : (√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    ext <;> simp [h2] <;> ring

/-- Action of `realEntanglementMap` on `(example3P, example3Q)`:
$\Lambda_p(q) = (0, i/\sqrt{2}, -i/\sqrt{2}, 0)$, annihilating the fourth coordinate and yielding a
maximally entangled state. -/
theorem realEntanglementMap_example3 :
    realEntanglementMap example3P example3Q = ⟨0, Complex.I / √2, -Complex.I / √2, 0⟩ ∧
      (realEntanglementMap example3P example3Q).imK = 0 ∧
      IsMaximallyEntangled (realEntanglementMap example3P example3Q) := by
  have hmap : realEntanglementMap example3P example3Q =
      ⟨0, Complex.I / √2, -Complex.I / √2, 0⟩ := by
    change realEntanglementMap example2P example3Q = _
    rw [example2P_def, example3Q_def,
      realEntanglementMap_embedState4_imJ_imK _ _ inv_sqrt_two_sq_add]
    have hmul := two_mul_inv_sqrt_two_mul_inv_sqrt_two_complex
    ext <;> dsimp <;> first | ring1 | linear_combination -(Complex.I / (√(2 : ℝ) : ℂ)) * hmul
  refine ⟨hmap, by rw [hmap], ?_⟩
  rw [isMaximallyEntangled_def, hmap, biquatConcurrence_def]
  simp only [zero_mul, zero_sub, norm_neg, norm_mul, neg_div, norm_I_div_sqrt_two,
    two_mul_inv_sqrt_two_sq]

end BenchmarkExamples

/-! ### 4. Kocher $\pi/4$ maximal entanglement and Section 4 rank analysis (lines 512–526) -/

section KocherAndRankAnalysis

/-- Maximal entanglement criterion for the uniform concurrence degree
$4\|\alpha\beta\| |a_i a_j|$: $4\|\alpha\beta\| |a_i a_j| = 1$ holds if and only if
$\|\alpha\beta\| |a_i a_j| = 1 / 4$. -/
theorem four_mul_norm_mul_abs_eq_one_iff (α β : ℂ) (a b : ℝ) :
    4 * ‖α * β‖ * |a * b| = 1 ↔ ‖α * β‖ * |a * b| = 1 / 4 := by
  constructor <;> intro h <;> linarith

/-- At the symmetric Kocher rotation parameters $\alpha = \beta = a_i = a_j = 1/\sqrt{2}$, the
qubit pair $(1/\sqrt{2}, 1/\sqrt{2})$ is normalized and all eight admissible embedding/operator
pairs produce maximally entangled states (`IsMaximallyEntangled`). -/
theorem isMaximallyEntangled_kocher_cases :
    let cR : ℝ := 1 / √2
    let cC : ℂ := (cR : ℂ)
    IsNormalizedQubitPair cC cC ∧
      IsMaximallyEntangled (realEntanglementMap ⟨cR, 0, cR, 0⟩ (embedState1 cC cC)) ∧
      IsMaximallyEntangled (realEntanglementMap ⟨0, cR, 0, cR⟩ (embedState1 cC cC)) ∧
      IsMaximallyEntangled (realEntanglementMap ⟨cR, 0, cR, 0⟩ (embedState2 cC cC)) ∧
      IsMaximallyEntangled (realEntanglementMap ⟨0, cR, 0, cR⟩ (embedState2 cC cC)) ∧
      IsMaximallyEntangled (realEntanglementMap ⟨cR, cR, 0, 0⟩ (embedState3 cC cC)) ∧
      IsMaximallyEntangled (realEntanglementMap ⟨0, 0, cR, cR⟩ (embedState3 cC cC)) ∧
      IsMaximallyEntangled (realEntanglementMap ⟨cR, cR, 0, 0⟩ (embedState4 cC cC)) ∧
      IsMaximallyEntangled (realEntanglementMap ⟨0, 0, cR, cR⟩ (embedState4 cC cC)) := by
  dsimp only
  have hsq : (1 / √(2 : ℝ)) ^ 2 + (1 / √(2 : ℝ)) ^ 2 = 1 := inv_sqrt_two_sq_add
  have hprod : 4 * ‖((1 / √(2 : ℝ) : ℝ) : ℂ) * ((1 / √(2 : ℝ) : ℝ) : ℂ)‖ *
      |(1 / √(2 : ℝ)) * (1 / √(2 : ℝ))| = 1 := by
    have hpos : 0 ≤ (1 / √(2 : ℝ) : ℝ) * (1 / √(2 : ℝ)) := by positivity
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hpos, abs_of_nonneg hpos]
    nlinarith [two_mul_inv_sqrt_two_sq]
  refine ⟨?_, by simp only [isMaximallyEntangled_def, hprod, and_self,
    biquatConcurrence_realEntanglementMap_embedState1_re_imJ _ _ hsq,
    biquatConcurrence_realEntanglementMap_embedState1_imI_imK _ _ hsq,
    biquatConcurrence_realEntanglementMap_embedState2_re_imJ _ _ hsq,
    biquatConcurrence_realEntanglementMap_embedState2_imI_imK _ _ hsq,
    biquatConcurrence_realEntanglementMap_embedState3_re_imI _ _ hsq,
    biquatConcurrence_realEntanglementMap_embedState3_imJ_imK _ _ hsq,
    biquatConcurrence_realEntanglementMap_embedState4_re_imI _ _ hsq,
    biquatConcurrence_realEntanglementMap_embedState4_imJ_imK _ _ hsq]⟩
  rw [isNormalizedQubitPair_iff, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1 / √(2 : ℝ) : ℝ))]
  exact hsq

/-- The Kocher rotation quaternion `example1P` ($p = (1/\sqrt{2}, 0, 1/\sqrt{2}, 0)$) represents a
rotation through the angle $\theta = \pi / 4$: `realRotCos example1P = Real.cos (Real.pi / 4)` and
`realRotSin example1P = Real.sin (Real.pi / 4)`. -/
theorem realRotCos_kocher_re_imJ :
    realRotCos example1P = Real.cos (Real.pi / 4) ∧
      realRotSin example1P = Real.sin (Real.pi / 4) := by
  have hnorm : example1P.normSq = 1 := example1_setup.1
  have him : ⟪example1P.im, example1P.im⟫ = (1 / √(2 : ℝ)) ^ 2 := by
    rw [inner_eq_re_mul_add]; simp [example1P_def, sq]
  have hcos : Real.cos (Real.pi / 4) = 1 / √2 := by
    rw [Real.cos_pi_div_four,
      div_eq_div_iff (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsin : Real.sin (Real.pi / 4) = 1 / √2 := by
    rw [Real.sin_pi_div_four, ← Real.cos_pi_div_four, hcos]
  constructor
  · rw [realRotCos_def, hnorm, Real.sqrt_one, div_one, hcos]; rfl
  · rw [realRotSin_def, hnorm, Real.sqrt_one, div_one, him,
      Real.sqrt_sq (by positivity : 0 ≤ (1 / √(2 : ℝ) : ℝ)), hsin]

/-- The $2 \times 2$ amplitude matrix `biquatAmplitudeMatrix q` has rank `0` if and only if
`q = 0`. -/
theorem rank_biquatAmplitudeMatrix_eq_zero_iff (q : ℍ[ℂ]) :
    (biquatAmplitudeMatrix q).rank = 0 ↔ q = 0 := by
  constructor
  · intro hr
    rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at hr
    have hc0 : (biquatAmplitudeMatrix q).col 0 = 0 := hr _ ⟨0, rfl⟩
    have hc1 : (biquatAmplitudeMatrix q).col 1 = 0 := hr _ ⟨1, rfl⟩
    have hre : q.re = 0 := by simpa [biquatAmplitudeMatrix_def] using congrFun hc0 0
    have himJ : q.imJ = 0 := by simpa [biquatAmplitudeMatrix_def] using congrFun hc0 1
    have himI : q.imI = 0 := by simpa [biquatAmplitudeMatrix_def] using congrFun hc1 0
    have himK : q.imK = 0 := by simpa [biquatAmplitudeMatrix_def] using congrFun hc1 1
    ext <;> simp [hre, himI, himJ, himK]
  · rintro rfl
    have h0 : biquatAmplitudeMatrix 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [biquatAmplitudeMatrix_def]
    rw [h0, Matrix.rank_zero]

/-- Every nonzero separable biquaternion `q : ℍ[ℂ]` has amplitude-matrix rank `1`
(`(biquatAmplitudeMatrix q).rank = 1`). -/
theorem rank_biquatAmplitudeMatrix_eq_one_of_isBiquatSeparable {q : ℍ[ℂ]}
    (hq0 : q ≠ 0) (hsep : IsBiquatSeparable q) :
    (biquatAmplitudeMatrix q).rank = 1 := by
  obtain ⟨u₀, u₁, v₀, v₁, hq⟩ := (isBiquatSeparable_iff_exists_tensor_mul q).mp hsep
  have hmat : biquatAmplitudeMatrix q = Matrix.vecMulVec ![u₀, u₁] ![v₀, v₁] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [biquatAmplitudeMatrix_def, hq, Matrix.vecMulVec_apply]
  have hle : (biquatAmplitudeMatrix q).rank ≤ 1 := by
    rw [hmat]; exact Matrix.rank_vecMulVec_le ![u₀, u₁] ![v₀, v₁]
  have hne0 : (biquatAmplitudeMatrix q).rank ≠ 0 :=
    mt (rank_biquatAmplitudeMatrix_eq_zero_iff q).mp hq0
  omega

/-- A biquaternion `q : ℍ[ℂ]` has amplitude-matrix rank `2` if and only if `q` is bipartite
entangled (`IsBiquatEntangled q`). -/
theorem rank_biquatAmplitudeMatrix_eq_two_iff (q : ℍ[ℂ]) :
    (biquatAmplitudeMatrix q).rank = 2 ↔ IsBiquatEntangled q := by
  constructor
  · intro hr
    by_contra hnot
    rw [isBiquatEntangled_iff_not_isBiquatSeparable, not_not] at hnot
    by_cases hq0 : q = 0
    · have h0 := (rank_biquatAmplitudeMatrix_eq_zero_iff q).mpr hq0
      omega
    · have h1 := rank_biquatAmplitudeMatrix_eq_one_of_isBiquatSeparable hq0 hnot
      omega
  · intro hent
    have hdet : (biquatAmplitudeMatrix q).det ≠ 0 := by
      rw [det_biquatAmplitudeMatrix, concurrenceDet_apply, sub_ne_zero]
      exact (isBiquatEntangled_iff q).mp hent
    simpa using Matrix.rank_of_det_ne_zero hdet

/-- Determinant comparison for the amplitude matrices of an embedded superposition state `q`, an
admissible rotation quaternion `p`, and the output state `realEntanglementMap p q`: both inputs
have determinant `0`, whereas the output has nonzero determinant. -/
theorem det_biquatAmplitudeMatrix_realEntanglementMap_ne_zero {p : ℍ[ℝ]} {q : ℍ[ℂ]} {α β : ℂ}
    (hq : IsEmbeddedQubitState q α β) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hp : SatisfiesEntanglementRestrictions p q) :
    (biquatAmplitudeMatrix q).det = 0 ∧
      (biquatAmplitudeMatrix (toComplex p)).det = 0 ∧
      (biquatAmplitudeMatrix (realEntanglementMap p q)).det ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hsep := hq.isBiquatSeparable
    rw [isBiquatSeparable_iff] at hsep
    rw [det_biquatAmplitudeMatrix, concurrenceDet_apply, sub_eq_zero]
    exact hsep
  · have hr1 := hp.satisfiesR1
    rw [satisfiesR1_def, isBiquatEntangled_iff, not_ne_iff] at hr1
    rw [det_biquatAmplitudeMatrix, concurrenceDet_apply, sub_eq_zero]
    exact hr1
  · have hent := realEntanglementMap_isBiquatEntangled hq hα hβ hp
    rw [isBiquatEntangled_iff] at hent
    rw [det_biquatAmplitudeMatrix, concurrenceDet_apply, sub_ne_zero]
    exact hent

/-- Schmidt / amplitude-matrix rank comparison: for any embedded superposition state `q`
(`hq : IsEmbeddedQubitState q α β`, $\alpha \ne 0$, $\beta \ne 0$) and any real rotation quaternion
`p` satisfying `SatisfiesEntanglementRestrictions p q`, both the initial state `q` and the operator
`toComplex p` have amplitude-matrix rank `1` (hence equal Schmidt rank `1`), whereas the output
state `realEntanglementMap p q` has full amplitude-matrix rank `2`. -/
theorem rank_biquatAmplitudeMatrix_comparison {p : ℍ[ℝ]} {q : ℍ[ℂ]} {α β : ℂ}
    (hq : IsEmbeddedQubitState q α β) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hp : SatisfiesEntanglementRestrictions p q) :
    (biquatAmplitudeMatrix q).rank = 1 ∧
      (biquatAmplitudeMatrix (toComplex p)).rank = 1 ∧
      (biquatAmplitudeMatrix (realEntanglementMap p q)).rank = 2 := by
  have hq0 : q ≠ 0 := by
    have hq' := (isEmbeddedQubitState_iff q α β).mp hq
    rintro rfl
    rcases hq' with h | h | h | h
    · exact hα (by simpa [embedState1_def] using (congrArg QuaternionAlgebra.re h).symm)
    · exact hα (by simpa [embedState2_def] using (congrArg QuaternionAlgebra.imJ h).symm)
    · exact hα (by simpa [embedState3_def] using (congrArg QuaternionAlgebra.re h).symm)
    · exact hα (by simpa [embedState4_def] using (congrArg QuaternionAlgebra.imI h).symm)
  have hp0 : toComplex p ≠ 0 := by
    intro h0
    have hr2 : 2 ≤ (quatSupport p).card := (satisfiesR2_iff p).mp hp.satisfiesR2
    rw [← biquatSupport_toComplex, h0] at hr2
    have hempty : biquatSupport 0 = ∅ := by ext i; fin_cases i <;> simp
    rw [hempty] at hr2
    exact absurd hr2 (by decide)
  have hp_sep : IsBiquatSeparable (toComplex p) := by
    have hr1 : ¬IsBiquatEntangled (toComplex p) := (satisfiesR1_def p).mp hp.satisfiesR1
    rwa [isBiquatEntangled_iff_not_isBiquatSeparable, not_not] at hr1
  exact ⟨rank_biquatAmplitudeMatrix_eq_one_of_isBiquatSeparable hq0 hq.isBiquatSeparable,
    rank_biquatAmplitudeMatrix_eq_one_of_isBiquatSeparable hp0 hp_sep,
    (rank_biquatAmplitudeMatrix_eq_two_iff _).mpr
      (realEntanglementMap_isBiquatEntangled hq hα hβ hp)⟩

end KocherAndRankAnalysis

end Papers.arxiv_2111_05640
