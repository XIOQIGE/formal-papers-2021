module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Alahmadi, Krishna Gopal Benerjee,
   Sourav Deb, Manish K Gupta, "DNA Codes over the Ring $\mathbb{Z}_4 + w\mathbb{Z}_4$",
   arXiv:2110.09089 (v1), https://arxiv.org/abs/2110.09089. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09089.Bounds
public import Papers.arxiv_2110_09089.DualSelfDual
public import Papers.arxiv_2110_09089.ReedMuller
public import TauCeti.InformationTheory.Coding.Elementary.Basic

import Mathlib.Tactic

/-!
# Source Discrepancies and Genuine-Carrier Counterexamples (`arXiv:2110.09089v1`)

Machine-checked counterexamples on genuine carriers for the mathematical discrepancies in
`arXiv:2110.09089v1` documented in `README.md` (`## Formalization Notes`). Each theorem uses the
exact ring, code, and DNA carriers from `RingStructure`, `GauMap`, `ReedMuller`, `DualSelfDual`,
and `Bounds`.

## Main declarations

* `Papers.arxiv_2110_09089.IsLiteralCondition3Tuple`,
  `Papers.arxiv_2110_09089.errata_condition3_literal_not_bijective`,
  `Papers.arxiv_2110_09089.table2GauPair`,
  `Papers.arxiv_2110_09089.errata_table2_complement_mismatch`: Section 3 Condition 3 and Table 2.
* `Papers.arxiv_2110_09089.errata_reedMuller_minDist_lt_m`: Section 3 Theorems 3–5 minimum
  Hamming distance for `r < m` and Family A cardinality at `z = 0`.
* `Papers.arxiv_2110_09089.literalDualStdGenMatrix4`,
  `Papers.arxiv_2110_09089.errata_dualStdGenMatrix_literal_C11_not_orthogonal`: Section 4(b, c)
  dual generator matrix block `C₁₁`.
* `Papers.arxiv_2110_09089.paperConstCodeZ`,
  `Papers.arxiv_2110_09089.paperConstCodeTwoTorsion`,
  `Papers.arxiv_2110_09089.errata_constant_code_not_selfDual_ge_two`: Section 4 constant-vector
  code construction for `n ≥ 2` (using `TauCeti.repetitionCode` for `A = R_θ`).
* `Papers.arxiv_2110_09089.errata_doubleCirculant_zeroDivisor_entry`: Section 4 Theorem 7 pure
  double-circulant zero-divisor witness for `n = 2`.
* `Papers.arxiv_2110_09089.errata_doubleCirculant_not_reversible_selfDual`: Section 4
  Theorems 8–9 and Remark 11 witness showing no self-dual pure double-circulant code is reversible
  or reverse-complement.
* `Papers.arxiv_2110_09089.errata_mgds_and_familyA_typo_remarks`: Section 5.3 Remarks 14–16 and
  Section 5.4 Remarks 17–19 (`¬ IsMGDS` for `(n, 4, 2n)` codes and `1 + 2w` parameter misprint).

## Source correspondence

* `main.tex` (Section 3 Condition 3, line 264; Table 2, lines 269–295; Theorems 3–5,
  lines 508–573; Section 4(b, c) Eqs. (7)–(8), lines 652–680; constant-vector construction,
  lines 687–696; Theorem 7, lines 833–881; Theorems 8–9 & Remark 11, lines 883–909; Section 5.3
  Remarks 14–16, lines 1186–1194; Section 5.4 Remarks 17–19, lines 1277–1285).
-/

public section

namespace Papers.arxiv_2110_09089

open Matrix TauCeti
open scoped QuadraticAlgebra

/-! ### Section 3 Condition 3 and Table 2 -/

/-- Predicate asserting the printed shift equality `3 • a₁₂ = a₁₂ + lam` and `3 • a₁₃ = a₁₃ + lam`
(in place of `3 • x ≠ x + lam`) alongside the remaining pair-matrix distinctness conditions. -/
@[expose] def IsLiteralCondition3Tuple (lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ : ZMod 4 × ZMod 4) : Prop :=
  2 • a₁₁ = 0 ∧ 2 • a₂₂ = 0 ∧ a₁₁ ≠ a₂₂ ∧ a₁₁ ≠ a₂₂ + lam ∧
  3 • a₁₄ = a₁₄ + lam ∧ 3 • a₂₃ = a₂₃ + lam ∧ a₁₄ ≠ a₂₃ ∧ a₁₄ ≠ a₂₃ + lam ∧
  a₁₂ ≠ 3 • a₁₂ ∧ 3 • a₁₂ = a₁₂ + lam ∧
  a₁₃ ≠ 3 • a₁₃ ∧ 3 • a₁₃ = a₁₃ + lam ∧
  a₁₂ ≠ a₁₃ ∧ a₁₂ ≠ a₁₃ + lam ∧ a₁₂ ≠ 3 • a₁₃ ∧ a₁₂ ≠ 3 • a₁₃ + lam

/-- For every shift parameter `lam`, no tuple satisfying `IsLiteralCondition3Tuple` yields a
bijective matrix `gauMatrixOfTuple`. -/
theorem errata_condition3_literal_not_bijective (lam : ZMod 4 × ZMod 4)
    (a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ : ZMod 4 × ZMod 4)
    (hlit : IsLiteralCondition3Tuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃) :
    ¬ Function.Bijective (fun p : Fin 4 × Fin 4 ↦
        gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ p.1 p.2) := by
  intro hbij
  have heq : gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ 1 0 =
      gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ 3 2 := hlit.2.2.2.2.2.2.2.2.2.1
  have hinj := hbij.1 (a₁ := (1, 0)) (a₂ := (3, 2)) heq
  revert hinj
  decide

/-- Literal lookup table exchanging `CT ↔ TC` on `{3+2w, 1+2w}` and `GT ↔ TG` on `{2+3w, 2+w}`
relative to `canonGauMatrix`. -/
@[expose] def table2GauPair (θ : ZMod 4 × ZMod 4) (x : RingTheta θ) : DnaBase × DnaBase :=
  match (x.re, x.im) with
  | (2, 2) => (.A, .A)
  | (0, 0) => (.T, .T)
  | (0, 2) => (.G, .G)
  | (2, 0) => (.C, .C)
  | (1, 0) => (.A, .G)
  | (3, 0) => (.G, .A)
  | (3, 2) => (.C, .T)
  | (1, 2) => (.T, .C)
  | (0, 1) => (.A, .C)
  | (0, 3) => (.C, .A)
  | (2, 3) => (.G, .T)
  | (2, 1) => (.T, .G)
  | (1, 1) => (.A, .T)
  | (3, 3) => (.T, .A)
  | (3, 1) => (.G, .C)
  | (1, 3) => (.C, .G)

/-- For every `θ`, `table2GauPair` maps `1 ↦ AG` and `1 + (2 + 2w) = 3 + 2w ↦ CT`, violating the
Watson–Crick complement identity `φ(x)^c = φ(x + 2 + 2w)`. -/
theorem errata_table2_complement_mismatch (θ : ZMod 4 × ZMod 4) :
    compDnaPair (table2GauPair θ 1) = (.T, .C) ∧
      table2GauPair θ (1 + (2 + 2 * wElem θ)) = (.C, .T) ∧
      compDnaPair (table2GauPair θ 1) ≠ table2GauPair θ (1 + (2 + 2 * wElem θ)) := by
  have h1 : ((1 : RingTheta θ).re, (1 : RingTheta θ).im) = (1, 0) := rfl
  have h2re : ((1 + (2 + 2 * wElem θ) : RingTheta θ)).re = 3 := by
    simp [wElem_def]
    rfl
  have h2im : ((1 + (2 + 2 * wElem θ) : RingTheta θ)).im = 2 := by
    simp [wElem_def]
  have h2 : (((1 + (2 + 2 * wElem θ) : RingTheta θ)).re,
      ((1 + (2 + 2 * wElem θ) : RingTheta θ)).im) = (3, 2) :=
    Prod.ext h2re h2im
  rw [table2GauPair, h1, table2GauPair, h2]
  decide

/-! ### Section 3 Reed–Muller Minimum Distance and Family A `z = 0` Cardinality -/

/-- For `0 ≤ r < m` (`(r, m) = (0, 1)` and `(1, 2)`), across all three chain-ring families,
`rmDnaCode θ z r m` has exact minimum Hamming distance `2 ^ (m - r) ≠ 2 ^ (m - r + 1)`, and at
`z = 0` in `chainFamilyA` with `r = m = 1`, `Nat.card (rmDnaCode θA 0 1 1) = 16 ≠ 4 ^ (2b - a)`. -/
theorem errata_reedMuller_minDist_lt_m :
    let θB : ZMod 4 × ZMod 4 := (2, 2)
    let θA : ZMod 4 × ZMod 4 := (1, 1)
    let θC : ZMod 4 × ZMod 4 := (3, 0)
    (θB ∈ chainFamilyB ∧ (2 * wElem θB) ∈ zeroDivisorSet θB ∧ (2 * wElem θB : RingTheta θB) ≠ 0 ∧
      (rmDnaCode θB (2 * wElem θB) 0 1).hammingMinDist = 2 ∧
      (rmDnaCode θB (2 * wElem θB) 0 1).hammingMinDist ≠ 2 ^ (1 - 0 + 1) ∧
      (rmDnaCode θB (2 * wElem θB) 1 2).hammingMinDist = 2 ∧
      (rmDnaCode θB (2 * wElem θB) 1 2).hammingMinDist ≠ 2 ^ (2 - 1 + 1)) ∧
    (θA ∈ chainFamilyA ∧ (2 : RingTheta θA) ∈ zeroDivisorSet θA ∧ (2 : RingTheta θA) ≠ 0 ∧
      (rmDnaCode θA 2 0 1).hammingMinDist = 2 ∧
      (rmDnaCode θA 2 0 1).hammingMinDist ≠ 2 ^ (1 - 0 + 1) ∧
      (0 : RingTheta θA) ∈ zeroDivisorSet θA ∧
      Nat.card (rmDnaCode θA 0 1 1) = 16 ∧
      Nat.card (rmDnaCode θA 0 1 1) ≠ 4 ^ (2 * rmRowCount 1 1 - rmZRowCount 1 1)) ∧
    (θC ∈ chainFamilyC ∧ (2 + 2 * wElem θC) ∈ zeroDivisorSet θC ∧
      (2 + 2 * wElem θC : RingTheta θC) ≠ 0 ∧
      (rmDnaCode θC (2 + 2 * wElem θC) 0 1).hammingMinDist = 2 ∧
      (rmDnaCode θC (2 + 2 * wElem θC) 0 1).hammingMinDist ≠ 2 ^ (1 - 0 + 1)) := by
  dsimp only
  have hc2B : ((2 * wElem (2, 2)).re, (2 * wElem (2, 2)).im) = (0, 2) := by simp [wElem_def]
  have hc2A : ((2 : RingTheta (1, 1)).re, (2 : RingTheta (1, 1)).im) = (2, 0) := by simp
  have hc2C : ((2 + 2 * wElem (3, 0)).re, (2 + 2 * wElem (3, 0)).im) = (2, 2) := by
    simp [wElem_def]
  have hzdB : (2 * wElem (2, 2)) ∈ zeroDivisorSet (2, 2) := by
    rw [zeroDivisorSet_chainFamilyB (by decide)]
    exact Or.inl (congrArg Prod.fst hc2B)
  have hzdA : (2 : RingTheta (1, 1)) ∈ zeroDivisorSet (1, 1) := by
    rw [zeroDivisorSet_chainFamilyA (by decide)]
    exact ⟨Or.inr (congrArg Prod.fst hc2A), Or.inl (congrArg Prod.snd hc2A)⟩
  have hzd0A : (0 : RingTheta (1, 1)) ∈ zeroDivisorSet (1, 1) := by
    rw [zeroDivisorSet_chainFamilyA (by decide)]
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hzdC : (2 + 2 * wElem (3, 0)) ∈ zeroDivisorSet (3, 0) := by
    rw [zeroDivisorSet_chainFamilyC (by decide)]
    exact Or.inl (by simp [wElem_def])
  have hnzB : (2 * wElem (2, 2) : RingTheta (2, 2)) ≠ 0 := by
    intro h
    have him : (2 : ZMod 4) = 0 := (congrArg Prod.snd hc2B).symm.trans (congrArg (·.im) h)
    revert him; decide
  have hnzA : (2 : RingTheta (1, 1)) ≠ 0 := by
    intro h
    have hre : (2 : ZMod 4) = 0 := (congrArg Prod.fst hc2A).symm.trans (congrArg (·.re) h)
    revert hre; decide
  have hnzC : (2 + 2 * wElem (3, 0) : RingTheta (3, 0)) ≠ 0 := by
    intro h
    have hre : (2 : ZMod 4) = 0 := (congrArg Prod.fst hc2C).symm.trans (congrArg (·.re) h)
    revert hre; decide
  have hcard0A : Nat.card (rmDnaCode (1, 1) 0 1 1) = 16 := by
    rw [natCard_rmDnaCode _ 0 le_rfl]
    have hspan0 : (Ideal.span ({(0 : RingTheta (1, 1))} : Set (RingTheta (1, 1))) :
        Set (RingTheta (1, 1))) = {0} := by
      rw [Ideal.span_singleton_eq_bot.mpr rfl, Submodule.bot_coe]
    have hcard_bot : Nat.card (Ideal.span ({(0 : RingTheta (1, 1))} : Set (RingTheta (1, 1)))) =
        1 := by
      change Nat.card (↥(Ideal.span ({(0 : RingTheta (1, 1))} : Set (RingTheta (1, 1))) :
        Set (RingTheta (1, 1)))) = 1
      rw [hspan0, Nat.card_coe_set_eq, Set.ncard_singleton]
    rw [hcard_bot]
    have hb : rmRowCount 1 1 = 2 := by simp
    have ha : rmZRowCount 1 1 = 1 := by simp
    rw [hb, ha]; norm_num
  have hneq0A : Nat.card (rmDnaCode (1, 1) 0 1 1) ≠ 4 ^ (2 * rmRowCount 1 1 - rmZRowCount 1 1) := by
    rw [hcard0A]
    have hb : rmRowCount 1 1 = 2 := by simp
    have ha : rmZRowCount 1 1 = 1 := by simp
    rw [hb, ha]; decide
  refine ⟨⟨by decide, hzdB, hnzB, ?_, ?_, ?_, ?_⟩,
    ⟨by decide, hzdA, hnzA, ?_, ?_, hzd0A, hcard0A, hneq0A⟩,
    ⟨by decide, hzdC, hnzC, ?_, ?_⟩⟩
  · simpa using hammingMinDist_rmDnaCode_of_lt (2, 2) (2 * wElem (2, 2)) (by omega : 0 < 1)
  · rw [hammingMinDist_rmDnaCode_of_lt (2, 2) (2 * wElem (2, 2)) (by omega : 0 < 1)]; decide
  · simpa using hammingMinDist_rmDnaCode_of_lt (2, 2) (2 * wElem (2, 2)) (by omega : 1 < 2)
  · rw [hammingMinDist_rmDnaCode_of_lt (2, 2) (2 * wElem (2, 2)) (by omega : 1 < 2)]; decide
  · simpa using hammingMinDist_rmDnaCode_of_lt (1, 1) 2 (by omega : 0 < 1)
  · rw [hammingMinDist_rmDnaCode_of_lt (1, 1) 2 (by omega : 0 < 1)]; decide
  · simpa using hammingMinDist_rmDnaCode_of_lt (3, 0) (2 + 2 * wElem (3, 0)) (by omega : 0 < 1)
  · rw [hammingMinDist_rmDnaCode_of_lt (3, 0) (2 + 2 * wElem (3, 0)) (by omega : 0 < 1)]; decide

/-! ### Section 4(b, c) Dual Generator Matrix Block `C₁₁` -/

/-- Dual generator matrix with block `C₁₁ = A₀₁ * (A₁₂ * A₂₃ - A₁₃) + A₀₂ * A₂₃ - A₀₃` placed into
`-s₁ * C₁₁ᵀ` in row tier 1. -/
@[expose] def literalDualStdGenMatrix4 {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Matrix (Fin g ⊕ Fin k₃ ⊕ Fin k₂ ⊕ Fin k₁)
      (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) (RingTheta θ) :=
  let C₀₃ := A₂₃ * A₃₄ - A₂₄
  let C₀₂ := -A₁₂ * C₀₃ + A₁₃ * A₃₄ - A₁₄
  let C₀₁ := A₀₁ * (-C₀₂) - A₀₂ * C₀₃ + A₀₃ * A₃₄ - A₀₄
  let C₁₁ := A₀₁ * (A₁₂ * A₂₃ - A₁₃) + A₀₂ * A₂₃ - A₀₃
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => C₀₁ᵀ i j
    | Sum.inl i, Sum.inr (Sum.inl j) => C₀₂ᵀ i j
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inl j)) => C₀₃ᵀ i j
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => (-A₃₄)ᵀ i j
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) =>
        (1 : Matrix (Fin g) (Fin g) (RingTheta θ)) i j
    | Sum.inr (Sum.inl i), Sum.inl j => s₁ * (-C₁₁)ᵀ i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => s₁ * (A₁₂ * A₂₃ - A₁₃)ᵀ i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl j)) => s₁ * (-A₂₃)ᵀ i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
        s₁ * (1 : Matrix (Fin k₃) (Fin k₃) (RingTheta θ)) i j
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl j => s₂ * (A₀₁ * A₁₂ - A₀₂)ᵀ i j
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl j) => s₂ * (-A₁₂)ᵀ i j
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j)) =>
        s₂ * (1 : Matrix (Fin k₂) (Fin k₂) (RingTheta θ)) i j
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inl j => s₃ * (-A₀₁)ᵀ i j
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inl j) =>
        s₃ * (1 : Matrix (Fin k₁) (Fin k₁) (RingTheta θ)) i j
    | _, _ => 0

private lemma literalDual_dot_witness {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ) :
    let G := stdGenMatrix4 s₁ s₂ s₃ (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0)
      0 0 1 0 0 0 0 0 0 0
    let H := literalDualStdGenMatrix4 s₁ s₂ s₃ (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0)
      0 0 1 0 0 0 0 0 0 0
    G.row (Sum.inl 0) ⬝ᵥ H.row (Sum.inr (Sum.inl 0)) = 2 * s₁ := by
  dsimp only
  let G := stdGenMatrix4 s₁ s₂ s₃ (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0)
    0 0 1 0 0 0 0 0 0 0
  let H := literalDualStdGenMatrix4 s₁ s₂ s₃ (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0)
    0 0 1 0 0 0 0 0 0 0
  have hsum : G.row (Sum.inl 0) ⬝ᵥ H.row (Sum.inr (Sum.inl 0)) =
      G (Sum.inl 0) (Sum.inl 0) * H (Sum.inr (Sum.inl 0)) (Sum.inl 0) +
      G (Sum.inl 0) (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) *
        H (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
      Matrix.row_apply, add_zero, zero_add]
  have hg1 : G (Sum.inl 0) (Sum.inl 0) = (1 : Matrix (Fin 1) (Fin 1) (RingTheta θ)) 0 0 :=
    stdGenMatrix4_inl_inl s₁ s₂ s₃ _ _ _ _ _ _ _ _ _ _ 0 0
  have hg2 : G (Sum.inl 0) (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) =
      (1 : Matrix (Fin 1) (Fin 1) (RingTheta θ)) 0 0 :=
    stdGenMatrix4_inl_inr_inr_inr_inl s₁ s₂ s₃ _ _ _ _ _ _ _ _ _ _ 0 0
  have hh1 : H (Sum.inr (Sum.inl 0)) (Sum.inl 0) =
      s₁ * (-((0 : Matrix (Fin 1) (Fin 0) (RingTheta θ)) *
        ((0 : Matrix (Fin 0) (Fin 0) _) * (0 : Matrix (Fin 0) (Fin 1) _) -
          (0 : Matrix (Fin 0) (Fin 1) _)) +
        (0 : Matrix (Fin 1) (Fin 0) _) * (0 : Matrix (Fin 0) (Fin 1) _) - 1))ᵀ 0 0 := by
    simp only [H, literalDualStdGenMatrix4, Matrix.of_apply]
  have hh2 : H (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) =
      s₁ * (1 : Matrix (Fin 1) (Fin 1) (RingTheta θ)) 0 0 := by
    simp only [H, literalDualStdGenMatrix4, Matrix.of_apply]
  rw [hsum, hg1, hg2, hh1, hh2]
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_zero, Matrix.one_apply, Matrix.zero_apply, ite_true]
  ring

/-- On `(k₀, k₁, k₂, k₃, g) = (1, 0, 0, 1, 0)` with `A₀₃ = 1`, the literal
`C₁₁ = A₀₁(A₁₂A₂₃ - A₁₃) + A₀₂A₂₃ - A₀₃` fails to be orthogonal to `G_θ` in both Family (b)
(`θ = (2, 2)`, inner product `2w ≠ 0`) and Family (c) (`θ = (3, 0)`, inner product `2 + 2w ≠ 0`). -/
theorem errata_dualStdGenMatrix_literal_C11_not_orthogonal :
    let θB : ZMod 4 × ZMod 4 := (2, 2)
    let θC : ZMod 4 × ZMod 4 := (3, 0)
    let GB := stdGenMatrixB (θ := θB) (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0)
      0 0 1 0 0 0 0 0 0 0
    let HB := literalDualStdGenMatrix4 (wElem θB) 2 (2 * wElem θB)
      (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0) 0 0 1 0 0 0 0 0 0 0
    let GC := stdGenMatrixC (θ := θC) (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0)
      0 0 1 0 0 0 0 0 0 0
    let HC := literalDualStdGenMatrix4 (1 + wElem θC) 2 (2 + 2 * wElem θC)
      (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0) 0 0 1 0 0 0 0 0 0 0
    (θB ∈ chainFamilyB ∧
      GB.row (Sum.inl 0) ⬝ᵥ HB.row (Sum.inr (Sum.inl 0)) = 2 * wElem θB ∧
      rowSpanCode HB ≠ (rowSpanCode GB).euclideanDual) ∧
    (θC ∈ chainFamilyC ∧
      GC.row (Sum.inl 0) ⬝ᵥ HC.row (Sum.inr (Sum.inl 0)) = 2 + 2 * wElem θC ∧
      rowSpanCode HC ≠ (rowSpanCode GC).euclideanDual) := by
  dsimp only
  let θB : ZMod 4 × ZMod 4 := (2, 2)
  let GB := stdGenMatrixB (θ := θB) (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0)
    0 0 1 0 0 0 0 0 0 0
  let HB := literalDualStdGenMatrix4 (wElem θB) 2 (2 * wElem θB)
    (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0) 0 0 1 0 0 0 0 0 0 0
  let θC : ZMod 4 × ZMod 4 := (3, 0)
  let GC := stdGenMatrixC (θ := θC) (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0)
    0 0 1 0 0 0 0 0 0 0
  let HC := literalDualStdGenMatrix4 (1 + wElem θC) 2 (2 + 2 * wElem θC)
    (k₀ := 1) (k₁ := 0) (k₂ := 0) (k₃ := 1) (g := 0) 0 0 1 0 0 0 0 0 0 0
  have hdotB : GB.row (Sum.inl 0) ⬝ᵥ HB.row (Sum.inr (Sum.inl 0)) = 2 * wElem θB :=
    literalDual_dot_witness (wElem θB) 2 (2 * wElem θB)
  have hdotC : GC.row (Sum.inl 0) ⬝ᵥ HC.row (Sum.inr (Sum.inl 0)) = 2 + 2 * wElem θC := by
    change (stdGenMatrix4 (1 + wElem θC) 2 (2 + 2 * wElem θC) _ _ _ _ _ _ _ _ _ _).row
        (Sum.inl 0) ⬝ᵥ HC.row (Sum.inr (Sum.inl 0)) = _
    rw [literalDual_dot_witness (1 + wElem θC) 2 (2 + 2 * wElem θC)]
    ring
  have hneqB : rowSpanCode HB ≠ (rowSpanCode GB).euclideanDual := by
    intro heq
    have hrG : GB.row (Sum.inl 0) ∈ rowSpanCode GB := by
      rw [rowSpanCode_eq_span_rows]; exact Submodule.subset_span ⟨Sum.inl 0, rfl⟩
    have hrH : HB.row (Sum.inr (Sum.inl 0)) ∈ (rowSpanCode GB).euclideanDual := by
      rw [← heq, rowSpanCode_eq_span_rows]; exact Submodule.subset_span ⟨Sum.inr (Sum.inl 0), rfl⟩
    have horth := Submodule.mem_euclideanDual.mp hrH (GB.row (Sum.inl 0)) hrG
    rw [hdotB] at horth
    have hc2B : (2 * wElem θB).im = 2 := by simp [wElem_def]
    have him : (2 : ZMod 4) = 0 := hc2B.symm.trans (congrArg (·.im) horth)
    revert him; decide
  have hneqC : rowSpanCode HC ≠ (rowSpanCode GC).euclideanDual := by
    intro heq
    have hrG : GC.row (Sum.inl 0) ∈ rowSpanCode GC := by
      rw [rowSpanCode_eq_span_rows]; exact Submodule.subset_span ⟨Sum.inl 0, rfl⟩
    have hrH : HC.row (Sum.inr (Sum.inl 0)) ∈ (rowSpanCode GC).euclideanDual := by
      rw [← heq, rowSpanCode_eq_span_rows]; exact Submodule.subset_span ⟨Sum.inr (Sum.inl 0), rfl⟩
    have horth := Submodule.mem_euclideanDual.mp hrH (GC.row (Sum.inl 0)) hrG
    rw [hdotC] at horth
    have hc2C : (2 + 2 * wElem θC).re = 2 := by simp [wElem_def]
    have hre : (2 : ZMod 4) = 0 := hc2C.symm.trans (congrArg (·.re) horth)
    revert hre; decide
  exact ⟨⟨by decide, hdotB, hneqB⟩, ⟨by decide, hdotC, hneqC⟩⟩

/-! ### Section 4 Constant-Vector Code Construction for `n ≥ 2` -/

/-- The constant-vector linear code spanned by `{constVec x | x ∈ zeroDivisorSet θ}` for the
case `2 ∣ n, 4 ∤ n`. -/
@[expose] def paperConstCodeZ (θ : ZMod 4 × ZMod 4) (n : ℕ) :
    LinearCode (RingTheta θ) (Fin n) :=
  Submodule.span (RingTheta θ) ((constVec (n := n)) '' zeroDivisorSet θ)

/-- The constant-vector linear code `{(x, …, x) : x ∈ {0, 2, 2w, 2+2w}}` for odd `n`. -/
@[expose] def paperConstCodeTwoTorsion (θ : ZMod 4 × ZMod 4) (n : ℕ) :
    LinearCode (RingTheta θ) (Fin n) :=
  Submodule.span (RingTheta θ) ((constVec (n := n)) '' (twoTorsionIdeal θ : Set (RingTheta θ)))

/-- In every one of the three parity cases of the displayed constant-vector construction (`n = 2`
with `2 ∣ n, 4 ∤ n`, `n = 3` odd, and `n = 4` with `4 ∣ n` via `TauCeti.repetitionCode`), the
constant-vector code has size `≤ 16 < 4 ^ n`, so none is self-dual for `n ≥ 2`. -/
theorem errata_constant_code_not_selfDual_ge_two (θ : ZMod 4 × ZMod 4) :
    ¬ (paperConstCodeZ θ 2).IsSelfDual ∧
    ¬ (paperConstCodeTwoTorsion θ 3).IsSelfDual ∧
    ¬ (TauCeti.repetitionCode (RingTheta θ) (Fin 4)).IsSelfDual := by
  have hsub_span : ∀ (S : Set (RingTheta θ)) (n : ℕ),
      (Submodule.span (RingTheta θ) ((constVec (n := n)) '' S) : Set (Fin n → RingTheta θ)) ⊆
        Set.range (constVec (n := n)) := by
    intro S n
    have hrange : Set.range (constVec : RingTheta θ → Fin n → RingTheta θ) =
        (TauCeti.repetitionCode (RingTheta θ) (Fin n) : Set (Fin n → RingTheta θ)) := by
      ext v
      simp only [Set.mem_range, SetLike.mem_coe, TauCeti.mem_repetitionCode]
      rfl
    rw [hrange, SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, _, rfl⟩
    rw [SetLike.mem_coe, TauCeti.mem_repetitionCode]
    exact ⟨x, rfl⟩
  have hrep4 : (TauCeti.repetitionCode (RingTheta θ) (Fin 4) : Set (Fin 4 → RingTheta θ)) ⊆
      Set.range (constVec (n := 4)) := fun v hv ↦ by
    rw [SetLike.mem_coe, TauCeti.mem_repetitionCode] at hv
    exact hv
  exact ⟨not_isSelfDual_of_subset_range_constVec θ (by omega) _ (hsub_span _ 2),
    not_isSelfDual_of_subset_range_constVec θ (by omega) _ (hsub_span _ 3),
    not_isSelfDual_of_subset_range_constVec θ (by omega) _ hrep4⟩

/-! ### Section 4 Pure Double-Circulant Self-Dual Codes and Reverse Obstruction -/

/-- Over `θ = (2, 2)`, the pure double-circulant matrix `(I_2 | B_2)` with `u = 1 ∈ unitSet θ`
and `a = ![2 * wElem θ, 1 + wElem θ]` generates a self-dual linear code even though
`a 0 = 2w` is a nonzero zero divisor. -/
theorem errata_doubleCirculant_zeroDivisor_entry :
    let θ : ZMod 4 × ZMod 4 := (2, 2)
    let a : Fin 2 → RingTheta θ := ![2 * wElem θ, 1 + wElem θ]
    θ ∈ chainFamilyB ∧ (1 : RingTheta θ) ∈ unitSet θ ∧
      (rowSpanCode (doubleCirculantGenMatrix (1 : RingTheta θ) a)).IsSelfDual ∧
      a 0 ≠ 0 ∧ a 0 ∈ zeroDivisorSet θ ∧ a 0 ∉ unitSet θ := by
  obtain ⟨hθ, hu, hsd, hnz, hzd⟩ := doubleCirculant_selfDual_zeroDivisor_n_eq_two
  refine ⟨hθ, hu, hsd, hnz, hzd, ?_⟩
  exact Set.disjoint_right.mp (unitSet_union_zeroDivisorSet (2, 2)).2 hzd

/-- Concrete inhabited self-dual pure double-circulant code (`θ = (2, 2)`, `n = 1`, `u = 1`,
`a = ![1 + wElem θ]`) whose DNA image is neither reversible nor reverse-complement. -/
theorem errata_doubleCirculant_not_reversible_selfDual :
    let θ : ZMod 4 × ZMod 4 := (2, 2)
    let a : Fin 1 → RingTheta θ := ![1 + wElem θ]
    let C := rowSpanCode (doubleCirculantGenMatrix (1 : RingTheta θ) a)
    θ ∈ chainFamilyB ∧ (1 : RingTheta θ) ∈ unitSet θ ∧
      (∀ i : Fin 1, a i ∈ unitSet θ) ∧
      (∀ i : Fin 1, ∃ v ∈ unitSet θ, a i = (3 : RingTheta θ) * v) ∧
      C.IsSelfDual ∧
      ¬ IsReversibleDnaCode (gauVec θ '' (C : Set (Fin (2 * 1) → RingTheta θ))) ∧
      ¬ IsReversibleComplementDnaCode (gauVec θ '' (C : Set (Fin (2 * 1) → RingTheta θ))) := by
  dsimp only
  let θ : ZMod 4 × ZMod 4 := (2, 2)
  let a : Fin 1 → RingTheta θ := ![1 + wElem θ]
  let G := doubleCirculantGenMatrix (1 : RingTheta θ) a
  have ha0 : a 0 = 1 + wElem θ := rfl
  have ha_unit : ∀ i : Fin 1, a i ∈ unitSet θ := by
    intro i; fin_cases i
    have hnotzd : a 0 ∉ zeroDivisorSet θ := by
      rw [zeroDivisorSet_chainFamilyB (by decide), ha0]
      have hre : (1 + wElem θ).re = 1 := by simp [wElem_def]
      rw [hre]; decide
    exact (unitSet_union_zeroDivisorSet θ).1.ge (Set.mem_univ (a 0)) |>.resolve_right hnotzd
  have ha_three : ∀ i : Fin 1, ∃ v ∈ unitSet θ, a i = (3 : RingTheta θ) * v := by
    intro i; fin_cases i
    refine ⟨3 + 3 * wElem θ, ?_, ?_⟩
    · have hnotzd : (3 + 3 * wElem θ) ∉ zeroDivisorSet θ := by
        rw [zeroDivisorSet_chainFamilyB (by decide)]
        have hre : (3 + 3 * wElem θ).re = 3 := by simp [wElem_def]
        rw [hre]; decide
      exact (unitSet_union_zeroDivisorSet θ).1.ge (Set.mem_univ _) |>.resolve_right hnotzd
    · change a 0 = 3 * (3 + 3 * wElem θ)
      rw [ha0]
      have hmul : (3 : RingTheta θ) * (3 + 3 * wElem θ) =
          (9 : RingTheta θ) + (9 : RingTheta θ) * wElem θ := by ring
      have h9 : (9 : RingTheta θ) = 1 := by
        ext
        · change (9 : ZMod 4) = 1; decide
        · rfl
      rw [hmul, h9, one_mul]
  have hG00 : G 0 0 = 1 := rfl
  have hG01 : G 0 1 = 1 + wElem θ := rfl
  have hrow_orth : G.row 0 ⬝ᵥ G.row 0 = 0 := by
    have hsum2 : G.row 0 ⬝ᵥ G.row 0 = G 0 0 * G 0 0 + G 0 1 * G 0 1 := by
      change ∑ j : Fin 2, G 0 j * G 0 j = _
      rw [Fin.sum_univ_two]
    rw [hsum2, hG00, hG01]
    have hsq : (wElem θ) ^ 2 = mkR θ 2 2 := wElem_sq θ
    have hexp : (1 : RingTheta θ) * 1 + (1 + wElem θ) * (1 + wElem θ) =
        (2 : RingTheta θ) + 2 * wElem θ + (wElem θ) ^ 2 := by ring
    rw [hexp, hsq]
    ext
    · change (2 : ZMod 4) + 0 + 2 = 0; decide
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_ofNat, wElem_def, QuadraticAlgebra.im_omega, mkR_im,
        QuadraticAlgebra.im_zero]
      decide
  have horth : (rowSpanCode G).IsSelfOrthogonal :=
    Submodule.isSelfOrthogonal_iff.mpr fun x hx y hy ↦ by
      obtain ⟨cx, rfl⟩ := mem_rowSpanCode_iff.mp hx
      obtain ⟨cy, rfl⟩ := mem_rowSpanCode_iff.mp hy
      have hvec : ∀ c : Fin 1 → RingTheta θ, c ᵥ* G = c 0 • G.row 0 := fun c ↦
        funext fun k ↦ by
          change ∑ i : Fin 1, c i * G i k = c 0 * G 0 k
          rw [Fin.sum_univ_one]
      rw [hvec cx, hvec cy, smul_dotProduct, dotProduct_smul, hrow_orth, smul_zero, smul_zero]
  have hcard : Nat.card (rowSpanCode G) = 4 ^ Fintype.card (Fin (2 * 1)) := by
    have hinjG : Function.Injective (fun v : Fin 1 → RingTheta θ ↦ v ᵥ* G) := fun v₁ v₂ h ↦
      funext fun i ↦ by
        fin_cases i
        have h0 : (v₁ ᵥ* G) 0 = (v₂ ᵥ* G) 0 := congrFun h 0
        change ∑ j : Fin 1, v₁ j * G j 0 = ∑ j : Fin 1, v₂ j * G j 0 at h0
        rw [Fin.sum_univ_one, Fin.sum_univ_one, hG00, mul_one, mul_one] at h0
        exact h0
    let e : (Fin 1 → RingTheta θ) ≃ rowSpanCode G :=
      Equiv.ofBijective (fun v ↦ ⟨v ᵥ* G, ⟨v, rfl⟩⟩)
        ⟨fun _ _ h ↦ hinjG (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦
          let ⟨v, hv⟩ := mem_rowSpanCode_iff.mp hy; ⟨v, Subtype.ext hv⟩⟩
    rw [← Nat.card_congr e, Nat.card_fun, natCard_ringTheta,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]; norm_num
  have hsd : (rowSpanCode G).IsSelfDual :=
    (isSelfDual_iff_isSelfOrthogonal_and_natCard _).mpr ⟨horth, hcard⟩
  have hu1 : (1 : RingTheta θ) ∈ unitSet θ := mem_unitSet_iff.mpr isUnit_one
  exact ⟨by decide, hu1, ha_unit, ha_three, hsd,
    not_isReversibleDnaCode_doubleCirculant θ (by omega) 1 hu1 a horth,
    not_isReversibleComplementDnaCode_doubleCirculant θ (by omega) 1 hu1 a horth⟩

/-! ### 7. Section 5.3 & 5.4 Remarks (Remarks 14–16 & 17–19): MGDS & `1 + 2w` Typo -/

/-- For every `n ≥ 1`:
1. The `(n, 4, 2n)` cyclic code `spanVecCode (constVec 2)` over `θ = (2, 2)` is Plotkin-optimal
   (`Nat.card = 4 = ⌊4n / n⌋`), **not** MGDS (`¬ IsMGDS`, since `4 < 16` for `n = 1` and
   `⌊(2n - 1)/2⌋ = n - 1` gives Singleton right-hand side `16 > 4` for all `n ≥ 1`).
2. At the parameter `θ = (1, 2)` ($\mathcal{R}_{1+2w} \in \mathrm{chainFamilyC}$, misprinted in
   the printed list `{1+w, 3+w, 1+2w, 3+3w}` in place of `1+3w`), the vector
   `a = constVec (2 + 2 * wElem θ) ∈ {2, 2w, 2+2w}^n` generates a code of size `2` rather than `4`
   because `Ideal.span {2 + 2w}` has cardinality `2` in `chainFamilyC`. -/
theorem errata_mgds_and_familyA_typo_remarks {n : ℕ} (hn : 1 ≤ n) :
    let θB : ZMod 4 × ZMod 4 := (2, 2)
    let CB : Set (Fin n → RingTheta θB) := spanVecCode (constVec (n := n) (2 : RingTheta θB))
    let θC : ZMod 4 × ZMod 4 := (1, 2)
    let CC : Set (Fin n → RingTheta θC) := spanVecCode (constVec (n := n) (2 + 2 * wElem θC))
    (θB ∈ chainFamilyB ∧ Nat.card CB = 4 ∧ gauMinDist θB CB = 2 * n ∧ ¬ IsMGDS θB CB ∧
      Nat.card CB = (2 * gauMinDist θB CB) / (2 * gauMinDist θB CB - 3 * n)) ∧
    (θC ∈ chainFamilyC ∧ θC ∉ chainFamilyA ∧
      Nat.card CC = 2 ∧ Nat.card CC ≠ 4) := by
  dsimp only
  have hB := plotkin_optimal_span_familyB (θ := (2, 2)) (by decide) hn
    (constVec (n := n) (2 : RingTheta (2, 2))) (fun _ ↦ Set.mem_insert _ _)
  let θC : ZMod 4 × ZMod 4 := (1, 2)
  let z : RingTheta θC := 2 + 2 * wElem θC
  have hcardC : Nat.card (spanVecCode (constVec (n := n) z) : Set (Fin n → RingTheta θC)) = 2 := by
    have hc22w : Nat.card (Ideal.span ({z} : Set (RingTheta θC))) = 2 :=
      (idealChain_chainFamilyC (θ := θC) (by decide)).2.2.2.2.2.2.1
    have hinj : Function.Injective
        (fun x : Ideal.span ({z} : Set (RingTheta θC)) ↦ constVec (n := n) x.1) :=
      fun x y hxy ↦ Subtype.ext (congrFun hxy ⟨0, hn⟩)
    have hmem : ∀ v : Fin n → RingTheta θC,
        v ∈ spanVecCode (constVec (n := n) z) ↔
          ∃ x : Ideal.span ({z} : Set (RingTheta θC)), constVec (n := n) x.1 = v := by
      intro v
      change v ∈ Submodule.span (RingTheta θC) {constVec (n := n) z} ↔ _
      rw [Submodule.mem_span_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩
        exact ⟨⟨z * r, Ideal.mem_span_singleton.mpr ⟨r, rfl⟩⟩, funext fun _ ↦ mul_comm z r⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
        exact ⟨r, funext fun _ ↦ mul_comm r z⟩
    let e : Ideal.span ({z} : Set (RingTheta θC)) ≃ spanVecCode (constVec (n := n) z) :=
      Equiv.ofBijective (fun x ↦ ⟨constVec x.1, (hmem _).mpr ⟨x, rfl⟩⟩)
        ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
          fun ⟨v, hv⟩ ↦ let ⟨x, hx⟩ := (hmem v).mp hv; ⟨x, Subtype.ext hx⟩⟩
    change Nat.card (spanVecCode (constVec (n := n) z)) = 2
    rw [← Nat.card_congr e, hc22w]
  exact ⟨⟨by decide, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2⟩,
    ⟨by decide, by decide, hcardC, by rw [hcardC]; decide⟩⟩

end Papers.arxiv_2110_09089
