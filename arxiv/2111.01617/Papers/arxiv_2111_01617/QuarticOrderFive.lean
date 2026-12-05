module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Marquette, C. Quesne, "Algebraic
   construction of associated functions of nondiagonalizable models with anharmonic oscillator
   complex interaction", arXiv:2111.01617 (v3), https://arxiv.org/abs/2111.01617. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01617.QuarticOrderFour
public import Papers.arxiv_2111_01617.QuarticOrderFiveDefs

/-!
# Quartic Anharmonic Oscillator: Order `n = 5` Biorthogonality, Eqs. (40)–(41), and Notes

This module completes Section 4 and Section 8.2 (Appendix) of I. Marquette and C. Quesne,
*Algebraic construction of associated functions of nondiagonalizable models with anharmonic
oscillator complex interaction* (`arXiv:2111.01617v3`):

1. Full intra-level (`0 ≤ m, m' ≤ 5`) and inter-level (`0 ≤ n, n' ≤ 5`) biorthogonality under both
   `polarBilinear` and `polarPairing` for `quarticPsi5`, and the unified `0 ≤ n ≤ 5` family
   `quarticAllPsi`.
2. Unified double-sum series representation and closed-form coefficient table `quarticAllND`,
   `quarticAllAlpha`, `quarticAllAnsatzSum` (Eqs. (40)–(41)) for `1 ≤ m ≤ n ≤ 5`, together with
   nonvanishing of all support coefficients at `(a, b, ω, c) = (1, 1, 1, 1)`.
3. Counterexamples refuting all three Section 8.2 printing discrepancies (`quarticPsi52Printed`,
   `quarticPsi54Printed`, `quarticPsi55Printed` at `main.tex:628, 640, 657–685`) under every
   standing and normalization hypothesis, plus joint non-vacuity of the full `0 ≤ n ≤ 5` system.

## Main declarations

- `polarBilinear_quarticPsi5_eq`, `polarBilinear_quarticPsi5_orthonormal`,
  `polarPairing_quarticPsi5_orthonormal`, `polarBilinear_quarticPsi5_quarticPsi_eq_zero`,
  `polarBilinear_quarticPsi5_quarticPsi4_eq_zero`: `n = 5` biorthogonality and orthogonality to
  levels `n' ≤ 4`.
- `quarticAllPsi`, `hamiltonianOp_sub_energyLevel_quarticAllPsi`,
  `polarBilinear_quartic_biorth`, `polarPairing_quartic_biorth`: unified `0 ≤ n, n' ≤ 5` system.
- `quarticAllND`, `quarticAllAlpha`, `quarticAllAnsatzSum`, `quarticAllPsiSupport`,
  `quarticAllPsi_eq_ansatzSum`, `quarticAllAlpha_ne_zero_at_unit`: Eqs. (40)–(41) (`1 ≤ n ≤ 5`).
- `quarticPsi55Printed_eq`, `erratum_psi52_literal_ne`, `polarBilinear_quarticPsi54Printed_eq`,
  `erratum_psi54_literal_ne`, `erratum_psi55_literal_ne`: Section 8.2 printing-discrepancy proofs.
- `quarticOrderFive_nonvacuous`: joint non-vacuity witness at `a = 1`, `b = 1`, `ω = 1`.

## Source correspondence

- `main.tex`, Section 4 (Eqs. (40)–(41)) and Section 8.2 (Appendix,
  `main.tex:619–686`, Eqs. (66)–(70)).

## Formalization Notes

- Section 8.2 Eq. (67) `Ψ_{5,2}` (`main.tex:628`): `(3ω - 2b)` vs `(3ω - 2b²)` in `(A⁺)⁷`.
- Section 8.2 Eq. (69) `Ψ_{5,4}` (`main.tex:640`): `1368 b⁴ ω² + 192 b⁶ ω` vs
  `396 b⁴ ω² + 48 b⁶ ω` in `(A⁺)⁵`.
- Section 8.2 Eq. (70) `Ψ_{5,5}` (`main.tex:657–685`): denominator `b⁴` vs `b⁸` in `(A⁺)⁴ B⁺`,
  `8 b⁴` vs `4 b⁴` in `(A⁺)⁸ B⁺`, and shifted numerators in `(A⁺)⁵`, `(A⁺)⁴ B⁺`, and `(A⁺)⁷`.
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial MeasureTheory
open scoped ComplexConjugate Topology Real

/-! ### Biorthogonality for `n = 5` and unified `0 ≤ n, n' ≤ 5` -/

private noncomputable def evalWordList5 (a b ω : ℂ) (ts : List (ℂ × ℕ × ℕ)) : SmoothPlane :=
  (ts.map fun t ↦ t.1 • quarticWord a b ω t.2.1 t.2.2).sum

private lemma isPolyGaussian_evalWordList5 (a b ω : ℂ) (ts : List (ℂ × ℕ × ℕ)) :
    IsPolyGaussian a (quarticF b ω) (evalWordList5 a b ω ts) := by
  induction ts with
  | nil => simpa [evalWordList5] using isPolyGaussian_zero a _
  | cons t ts ih =>
    simpa [evalWordList5] using
      isPolyGaussian_add (isPolyGaussian_smul t.1 (isPolyGaussian_quarticWord a b ω t.2.1 t.2.2)) ih

private lemma polarBilinear_evalWordList5_left {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    (ts : List (ℂ × ℕ × ℕ)) {g : SmoothPlane} (hg : IsPolyGaussian a (quarticF b ω) g) :
    polarBilinear (evalWordList5 a b ω ts) g =
      (ts.map fun t ↦ t.1 * polarBilinear (quarticWord a b ω t.2.1 t.2.2) g).sum := by
  induction ts with | nil => simp [evalWordList5] | cons t ts ih =>
    change polarBilinear (t.1 • quarticWord a b ω t.2.1 t.2.2 + evalWordList5 a b ω ts) g = _
    rw [polarBilinear_add_left ha (isPolyGaussian_smul _ (isPolyGaussian_quarticWord _ _ _ _ _))
      (isPolyGaussian_evalWordList5 a b ω ts) hg, polarBilinear_smul_left, ih]; rfl

private lemma polarBilinear_evalWordList5_right {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    {f : SmoothPlane} (hf : IsPolyGaussian a (quarticF b ω) f) (ts : List (ℂ × ℕ × ℕ)) :
    polarBilinear f (evalWordList5 a b ω ts) =
      (ts.map fun t ↦ t.1 * polarBilinear f (quarticWord a b ω t.2.1 t.2.2)).sum := by
  rw [polarBilinear_symm, polarBilinear_evalWordList5_left ha b ω ts hf]
  congr 1; exact List.map_congr_left fun t _ ↦ by rw [polarBilinear_symm]

private noncomputable def quarticPsi5Terms4 (a b ω : ℂ) : List (ℂ × ℕ × ℕ) :=
  [((ω * (3 * ω + 2 * b ^ 2)) / (1024 * a ^ 2 * b ^ 4), 3, 0),
   (-(ω / (512 * a * b ^ 3)), 2, 1),
   ((4131 * ω ^ 4 + 972 * b ^ 2 * ω ^ 3 + 396 * b ^ 4 * ω ^ 2 + 48 * b ^ 6 * ω - 16 * b ^ 8) /
     (196608 * a ^ 4 * b ^ 7), 5, 0),
   (-((81 * ω ^ 3 - 8 * b ^ 6) / (24576 * a ^ 3 * b ^ 6)), 4, 1),
   (-((9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4) / (8192 * a ^ 2 * b ^ 5)), 3, 2),
   ((3 * ω + 2 * b ^ 2) / (6144 * a * b ^ 4), 2, 3),
   (-(1 / (12288 * b ^ 3)), 1, 4),
   ((ω * (81 * ω ^ 3 - 8 * b ^ 6)) / (32768 * a ^ 6 * b ^ 6), 7, 0),
   ((3 * ω * (9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4)) / (16384 * a ^ 5 * b ^ 5), 6, 1),
   (-((3 * ω * (3 * ω + 2 * b ^ 2)) / (8192 * a ^ 4 * b ^ 4)), 5, 2),
   (ω / (4096 * a ^ 3 * b ^ 3), 4, 3),
   (-((9 * ω ^ 2 * (9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4)) / (131072 * a ^ 8 * b ^ 5)), 9, 0),
   ((9 * ω ^ 2 * (3 * ω + 2 * b ^ 2)) / (32768 * a ^ 7 * b ^ 4), 8, 1),
   (-((9 * ω ^ 2) / (32768 * a ^ 6 * b ^ 3)), 7, 2),
   (-((9 * ω ^ 3 * (3 * ω + 2 * b ^ 2)) / (131072 * a ^ 10 * b ^ 4)), 11, 0),
   ((9 * ω ^ 3) / (65536 * a ^ 9 * b ^ 3), 10, 1),
   (-((27 * ω ^ 4) / (1048576 * a ^ 12 * b ^ 3)), 13, 0)]

private noncomputable def quarticPsi5Terms5a (a b ω : ℂ) : List (ℂ × ℕ × ℕ) :=
  [(-((ω * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (32768 * a ^ 3 * b ^ 6)), 3, 0),
   ((ω * (3 * ω + b ^ 2)) / (4096 * a ^ 2 * b ^ 5), 2, 1),
   (-(ω / (8192 * a * b ^ 4)), 1, 2),
   (-((69255 * ω ^ 5 + 10935 * b ^ 2 * ω ^ 4 + 4320 * b ^ 4 * ω ^ 3 + 1260 * b ^ 6 * ω ^ 2 -
     16 * b ^ 10) / (7864320 * a ^ 5 * b ^ 9)), 5, 0),
   ((243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 - 36 * b ^ 4 * ω ^ 2 - 48 * b ^ 6 * ω - 16 * b ^ 8) /
     (1572864 * a ^ 4 * b ^ 8), 4, 1),
   ((162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6) /
     (196608 * a ^ 3 * b ^ 7), 3, 2),
   (-((45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4) / (196608 * a ^ 2 * b ^ 6)), 2, 3),
   ((3 * ω + b ^ 2) / (98304 * a * b ^ 5), 1, 4),
   (-(1 / (491520 * b ^ 4)), 0, 5)]

private noncomputable def quarticPsi5Terms5b (a b ω : ℂ) : List (ℂ × ℕ × ℕ) :=
  [(-((ω * (243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 - 180 * b ^ 4 * ω ^ 2 - 48 * b ^ 6 * ω -
     16 * b ^ 8)) / (2097152 * a ^ 7 * b ^ 8)), 7, 0),
   (-((ω * (162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6)) /
     (131072 * a ^ 6 * b ^ 7)), 6, 1),
   ((3 * ω * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (262144 * a ^ 5 * b ^ 6), 5, 2),
   (-((ω * (3 * ω + b ^ 2)) / (32768 * a ^ 4 * b ^ 5)), 4, 3),
   (ω / (131072 * a ^ 3 * b ^ 4), 3, 4),
   ((3 * ω ^ 2 * (162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6)) /
     (1048576 * a ^ 9 * b ^ 7), 9, 0),
   (-((9 * ω ^ 2 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (1048576 * a ^ 8 * b ^ 6)),
     8, 1)]

private noncomputable def quarticPsi5Terms5c (a b ω : ℂ) : List (ℂ × ℕ × ℕ) :=
  [((9 * ω ^ 2 * (3 * ω + b ^ 2)) / (262144 * a ^ 7 * b ^ 5), 7, 2),
   (-((3 * ω ^ 2) / (262144 * a ^ 6 * b ^ 4)), 6, 3),
   ((9 * ω ^ 3 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (4194304 * a ^ 11 * b ^ 6),
     11, 0),
   (-((9 * ω ^ 3 * (3 * ω + b ^ 2)) / (524288 * a ^ 10 * b ^ 5)), 10, 1),
   ((9 * ω ^ 3) / (1048576 * a ^ 9 * b ^ 4), 9, 2),
   ((27 * ω ^ 4 * (3 * ω + b ^ 2)) / (8388608 * a ^ 13 * b ^ 5), 13, 0),
   (-((27 * ω ^ 4) / (8388608 * a ^ 12 * b ^ 4)), 12, 1),
   ((81 * ω ^ 5) / (167772160 * a ^ 15 * b ^ 4), 15, 0)]

private noncomputable def quarticPsi5Terms (a b ω : ℂ) : ℕ → List (ℂ × ℕ × ℕ)
  | 1 =>
    [(-((3 * ω - b ^ 2) / (a * b)), 5, 0),
     (-1, 4, 1),
     ((3 * ω) / (4 * a ^ 3), 7, 0)]
  | 2 =>
    [((9 * ω ^ 2 + 18 * b ^ 2 * ω - 4 * b ^ 4) / (64 * a ^ 2 * b ^ 3), 5, 0),
     (-((3 * ω - 2 * b ^ 2) / (16 * a * b ^ 2)), 4, 1),
     (-(1 / (16 * b)), 3, 2),
     ((3 * ω * (3 * ω - 2 * b ^ 2)) / (64 * a ^ 4 * b ^ 2), 7, 0),
     ((3 * ω) / (32 * a ^ 3 * b), 6, 1),
     (-((9 * ω ^ 2) / (256 * a ^ 6 * b)), 9, 0)]
  | 3 =>
    [(-(ω / (64 * a * b ^ 2)), 3, 0),
     (-((81 * ω ^ 3 + 27 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω - 4 * b ^ 6) /
       (1536 * a ^ 3 * b ^ 5)), 5, 0),
     ((9 * ω ^ 2 + 6 * b ^ 2 * ω - 4 * b ^ 4) / (512 * a ^ 2 * b ^ 4), 4, 1),
     (1 / (128 * a * b), 3, 2),
     (-(1 / (384 * b ^ 2)), 2, 3),
     (-((3 * ω * (9 * ω ^ 2 + 6 * b ^ 2 * ω - 4 * b ^ 4)) / (2048 * a ^ 5 * b ^ 4)), 7, 0),
     (-((3 * ω) / (256 * a ^ 4 * b)), 6, 1),
     ((3 * ω) / (512 * a ^ 3 * b ^ 2), 5, 2),
     ((9 * ω ^ 2) / (2048 * a ^ 7 * b), 9, 0),
     (-((9 * ω ^ 2) / (2048 * a ^ 6 * b ^ 2)), 8, 1),
     ((9 * ω ^ 3) / (8192 * a ^ 9 * b ^ 2), 11, 0)]
  | 4 => quarticPsi5Terms4 a b ω
  | 5 => quarticPsi5Terms5a a b ω ++ quarticPsi5Terms5b a b ω ++ quarticPsi5Terms5c a b ω
  | _ => []

private lemma quarticPsi5_eq_evalWordList5 (a b ω c : ℂ) {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    quarticPsi5 a b ω c k =
      (c / (256 * a ^ 5 * b)) • evalWordList5 a b ω (quarticPsi5Terms a b ω k) := by
  rcases k with _ | _ | _ | _ | _ | _ | k
  · omega
  · rw [quarticPsi5_one, quarticPsi51_def]; dsimp only [quarticPsi5Terms, evalWordList5]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1; ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]; ring
  · rw [quarticPsi5_two, quarticPsi52_def]; dsimp only [quarticPsi5Terms, evalWordList5]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1; ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]; ring
  · rw [quarticPsi5_three, quarticPsi53_def]; dsimp only [quarticPsi5Terms, evalWordList5]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1; ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]; ring
  · rw [quarticPsi5_four, quarticPsi54_def]
    dsimp only [quarticPsi5Terms, quarticPsi5Terms4, evalWordList5]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1; ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]; ring
  · rw [quarticPsi5_five, quarticPsi55_def]
    dsimp only [quarticPsi5Terms, quarticPsi5Terms5a, quarticPsi5Terms5b, quarticPsi5Terms5c,
      evalWordList5]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    congr 1; ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]; ring
  · omega

private noncomputable def quarticWordPsi55 (a b ω c : ℂ) : ℕ → ℕ → ℂ
  | 5, 0 => -c / (32768 * b ^ 5)
  | 4, 1 => -(c * (b ^ 2 - 3 * ω)) / (32768 * a * b ^ 6)
  | 2, 1 => -(3 * c * ω) / (131072 * a ^ 3 * b ^ 5)
  | 3, 2 => -(c * (4 * b ^ 4 - 18 * b ^ 2 * ω + 45 * ω ^ 2)) / (131072 * a ^ 2 * b ^ 7)
  | 1, 2 => -(3 * c * ω * (b ^ 2 - 3 * ω)) / (65536 * a ^ 4 * b ^ 6)
  | 2, 3 => -(c * (4 * b ^ 6 - 18 * b ^ 4 * ω + 81 * b ^ 2 * ω ^ 2 - 162 * ω ^ 3)) /
      (131072 * a ^ 3 * b ^ 8)
  | 4, 3 => 3 * c * ω / (16384 * a * b ^ 5)
  | 1, 4 => -(c * (16 * b ^ 8 - 48 * b ^ 6 * ω + 36 * b ^ 4 * ω ^ 2 - 972 * b ^ 2 * ω ^ 3 -
      243 * ω ^ 4)) / (524288 * a ^ 4 * b ^ 9)
  | 3, 4 => 3 * c * ω * (b ^ 2 - 3 * ω) / (4096 * a ^ 2 * b ^ 6)
  | 0, 5 => -(c * (16 * b ^ 10 - 1260 * b ^ 6 * ω ^ 2 + 4320 * b ^ 4 * ω ^ 3 -
      10935 * b ^ 2 * ω ^ 4 + 69255 * ω ^ 5)) / (524288 * a ^ 5 * b ^ 10)
  | _, _ => 0

private lemma polarBilinear_quarticWord_table5 {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    (i j i' j' : ℕ) (hj : j ≤ 5) (hj' : j' ≤ 5) :
    polarBilinear (quarticWord a b ω i j) (quarticWord a b ω i' j') =
      (if i' ≤ j ∧ i ≤ j' then
        (2 * a) ^ (i + i') * (j.descFactorial i' : ℂ) * (j'.descFactorial i : ℂ) *
          quarticKernelTable b ω (j - i') (j' - i)
      else 0) * ((Real.pi : ℂ) / (2 * a)) := by
  split_ifs with h
  · exact polarBilinear_quarticWord_table ha b ω h.1 h.2 hj hj'
  · rw [polarBilinear_quarticWord_eq ha, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), zero_mul]

private lemma quarticKernelTable_simps5 (b ω : ℂ) (u v : ℕ) :
    quarticKernelTable b ω u v =
      if u = 0 ∧ v = 0 then 1
      else if u = 1 ∧ v = 1 then 4 * b
      else if u = 1 ∧ v = 3 then 24 * ω
      else if u = 3 ∧ v = 1 then 24 * ω
      else if u = 2 ∧ v = 2 then 8 * (4 * b ^ 2 + 3 * ω)
      else if u = 2 ∧ v = 4 then 768 * b * ω
      else if u = 4 ∧ v = 2 then 768 * b * ω
      else if u = 3 ∧ v = 3 then 96 * b * (4 * b ^ 2 + 9 * ω)
      else if u = 3 ∧ v = 5 then 5760 * ω * (4 * b ^ 2 + 3 * ω)
      else if u = 5 ∧ v = 3 then 5760 * ω * (4 * b ^ 2 + 3 * ω)
      else if u = 4 ∧ v = 4 then 384 * (16 * b ^ 4 + 72 * b ^ 2 * ω + 51 * ω ^ 2)
      else if u = 5 ∧ v = 5 then 7680 * b * (16 * b ^ 4 + 120 * b ^ 2 * ω + 255 * ω ^ 2)
      else 0 := by
  by_cases h : (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 2 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 3 ∧ v = 3) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨ (u = 4 ∧ v = 4) ∨ (u = 5 ∧ v = 5)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp
  · rw [quarticKernelTable_eq_zero b ω h]
    simp only [not_or] at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte]

private lemma polarBilinear_quarticWord_psi55 {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω c : ℂ)
    {i j : ℕ} (hij : 5 < i ∨ (i = 5 ∧ j = 0) ∨ (i = 4 ∧ j = 1) ∨ (i = 3 ∧ j = 0) ∨
      (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨
      (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨
      (i = 0 ∧ j = 5)) :
    polarBilinear (quarticWord a b ω i j) (quarticPsi55 a b ω c) =
      quarticWordPsi55 a b ω c i j * ((Real.pi : ℂ) / (2 * a)) := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  rw [← quarticPsi5_five, quarticPsi5_eq_evalWordList5 a b ω c (by decide) le_rfl,
    polarBilinear_smul_right,
    polarBilinear_evalWordList5_right ha b ω (isPolyGaussian_quarticWord _ _ _ _ _)]
  rcases hij with hi | hij
  · have hq : quarticWordPsi55 a b ω c i j = 0 := by
      rcases i with _ | _ | _ | _ | _ | _ | i <;> first | omega | rfl
    rw [hq, zero_mul]
    dsimp only [quarticPsi5Terms, quarticPsi5Terms5a, quarticPsi5Terms5b, quarticPsi5Terms5c]
    simp (disch := omega) only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, polarBilinear_quarticWord_eq_zero_of_lt_right ha b ω,
      mul_zero]
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;>
      (dsimp only [quarticPsi5Terms, quarticPsi5Terms5a, quarticPsi5Terms5b, quarticPsi5Terms5c]
       simp only [quarticWordPsi55, List.map_append, List.sum_append, List.map_cons, List.map_nil,
         List.sum_cons, List.sum_nil, add_zero]
       simp (disch := decide) only [polarBilinear_quarticWord_table5 ha b ω]
       simp only [Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceAdd, Nat.descFactorial_succ,
         Nat.descFactorial_zero, quarticKernelTable_simps5, Nat.reduceEqDiff, and_true, and_false,
         and_self, ite_true, ite_false]
       push_cast; field_simp [ha_ne, hb]; ring)

private lemma polarBilinear_quarticPsi5_right_edge {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    (ω c : ℂ) {k : ℕ} (hk : k ≤ 5) :
    polarBilinear (quarticPsi5 a b ω c k) (quarticPsi5 a b ω c 5) =
      if k = 0 then (c ^ 2 / (16 * a * b) ^ 5) * ((Real.pi : ℂ) / (2 * a)) else 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hpg : IsPolyGaussian a (quarticF b ω) (quarticPsi55 a b ω c) := by
    rw [← quarticPsi5_five a b ω c]; exact isPolyGaussian_quarticPsi5 a b ω c 5
  rcases k with _ | k
  · simp only [↓reduceIte, quarticPsi5_zero, quarticPsi5_five, quarticPsi50_eq_quarticWord ha_ne,
      polarBilinear_smul_left]
    simp (disch := decide) only [polarBilinear_quarticWord_psi55 ha hb ω c, quarticWordPsi55]
    field_simp [ha_ne, hb]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
    nth_rw 1 [quarticPsi5_eq_evalWordList5 a b ω c (Nat.succ_pos k) hk]
    rw [quarticPsi5_five, polarBilinear_smul_left, polarBilinear_evalWordList5_left ha b ω _ hpg]
    have hk4 : k ≤ 4 := by omega
    interval_cases k <;>
      (simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
       dsimp only [quarticPsi5Terms, quarticPsi5Terms4, quarticPsi5Terms5a, quarticPsi5Terms5b,
         quarticPsi5Terms5c]
       simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
         List.sum_nil, add_zero]
       simp (disch := decide) only [polarBilinear_quarticWord_psi55 ha hb ω c, quarticWordPsi55]
       field_simp [ha_ne, hb]; ring)

private lemma polarBilinear_quarticPsi5_left_edge {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    (ω c : ℂ) {k : ℕ} (hk : k < 5) :
    polarBilinear (quarticPsi5 a b ω c k) (quarticPsi5 a b ω c 0) = 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have h1 := isPolyGaussian_quarticPsi5 a b ω c (k + 1)
  have h0 := isPolyGaussian_quarticPsi5 a b ω c 0
  rw [← hamiltonianOp_sub_energyLevel_quarticPsi5 ha_ne hb ω c hk]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [polarBilinear_sub_left ha (isPolyGaussian_hamiltonianOp h1) (isPolyGaussian_smul _ h1) h0,
    polarBilinear_hamiltonianOp_left ha h1 h0, polarBilinear_smul_left, quarticPsi5_zero,
    hamiltonianOp_quarticPsi50, polarBilinear_smul_right, sub_self]

/-- Intra-level `polarBilinear` pairing of `quarticPsi5` (`0 ≤ m, m' ≤ 5`). -/
theorem polarBilinear_quarticPsi5_eq {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω c : ℂ)
    {m m' : ℕ} (hm : m ≤ 5) (hm' : m' ≤ 5) :
    polarBilinear (quarticPsi5 a b ω c m) (quarticPsi5 a b ω c m') =
      if m + m' = 5 then (c ^ 2 / (16 * a * b) ^ 5) * ((Real.pi : ℂ) / (2 * a)) else 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hpg (k : ℕ) (_ : k ≤ 5) := isPolyGaussian_quarticPsi5 a b ω c k
  have hJ (k : ℕ) (hk : k < 5) := hamiltonianOp_sub_energyLevel_quarticPsi5 ha_ne hb ω c hk
  have hshift {k k' r : ℕ} (hk' : k' ≤ 5) (hkr : k + r ≤ 5) (hr : r ≤ k') :=
    polarBilinear_jordanChain_shift ha (energyLevel a 5) _ _ hpg hpg hJ hJ hk' hkr hr
  by_cases hlt : m + m' < 5
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, hshift hm' (by omega) le_rfl, Nat.sub_self]
    exact polarBilinear_quarticPsi5_left_edge ha hb ω c hlt
  · have hs := hshift (k := m + m' - 5) (k' := 5) (r := 5 - m') le_rfl (by omega) (by omega)
    rw [show m + m' - 5 + (5 - m') = m by omega, show 5 - (5 - m') = m' by omega] at hs
    rw [← hs, polarBilinear_quarticPsi5_right_edge ha hb ω c (by omega)]
    by_cases heq : m + m' = 5 <;> simp [heq, show m + m' - 5 = 0 ↔ m + m' = 5 by omega]

/-- Orthonormal intra-level `polarBilinear` pairing for `quarticPsi5` (`0 ≤ m, m' ≤ 5`). -/
theorem polarBilinear_quarticPsi5_orthonormal {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω c : ℂ)
    (hc : c ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 5)
    {m m' : ℕ} (hm : m ≤ 5) (hm' : m' ≤ 5) :
    polarBilinear (quarticPsi5 a b ω c m) (quarticPsi5 a b ω c m') =
      if m + m' = 5 then 1 else 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  rw [polarBilinear_quarticPsi5_eq ha hb ω c hm hm']
  split_ifs with h
  · rw [div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero 5 (by simp [ha_ne, hb])), hc]
  · rfl

/-- Orthonormal intra-level `P₂T` pairing `polarPairing` for `quarticPsi5` (`0 ≤ m, m' ≤ 5`). -/
theorem polarPairing_quarticPsi5_orthonormal {a b : ℂ} (ha_pos : 0 < a.re) (ha_im : a.im = 0)
    (hb : b ≠ 0) (hb_im : b.im = 0) {ω c : ℂ} (hω_im : ω.im = 0) (hc_im : c.im = 0)
    (hc : c ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 5)
    {m m' : ℕ} (hm : m ≤ 5) (hm' : m' ≤ 5) :
    polarPairing (quarticPsi5 a b ω c m) (quarticPsi5 a b ω c m') =
      if m + m' = 5 then 1 else 0 := by
  rw [polarPairing_eq_polarBilinear_of_p2TOp (p2TOp_quarticPsi5 ha_im hb_im hω_im hc_im m)]
  exact polarBilinear_quarticPsi5_orthonormal ha_pos hb ω c hc hm hm'

private lemma energyLevel_ne_of_ne {a : ℂ} (ha : a ≠ 0) {n n' : ℕ} (h : n ≠ n') :
    energyLevel a n ≠ energyLevel a n' := fun he ↦ h <| Nat.cast_injective <|
  sub_eq_zero.mp <| (mul_eq_zero.mp <| show 4 * a * ((n : ℂ) - (n' : ℂ)) = 0 by
    simp only [energyLevel_def] at he; linear_combination he).resolve_left (by simp [ha])

/-- Inter-level orthogonality between `quarticPsi5` (`n = 5`) and `quarticPsi` (`n' ≤ 3`). -/
theorem polarBilinear_quarticPsi5_quarticPsi_eq_zero {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    (ω c₅ c' : ℂ) {n' m m' : ℕ} (hn' : n' ≤ 3) (hm : m ≤ 5) (hm' : m' ≤ n') :
    polarBilinear (quarticPsi5 a b ω c₅ m) (quarticPsi a b ω c' n' m') = 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  exact polarBilinear_jordanChain_eq_zero_of_ne ha (energyLevel_ne_of_ne ha_ne (by omega)) _ _
    (fun k _ ↦ isPolyGaussian_quarticPsi5 a b ω c₅ k)
    (fun k _ ↦ isPolyGaussian_quarticPsi a b ω c' n' k)
    (by simpa only [quarticPsi5_zero] using hamiltonianOp_quarticPsi50 a b ω c₅)
    (fun k hk ↦ hamiltonianOp_sub_energyLevel_quarticPsi5 ha_ne hb ω c₅ hk)
    (hamiltonianOp_quarticPsi_zero a b ω c' n')
    (fun k hk ↦ hamiltonianOp_sub_energyLevel_quarticPsi ha_ne hb ω c' hn' hk) m m' hm hm'

/-- Inter-level orthogonality between `quarticPsi5` (`n = 5`) and `quarticPsi4` (`n' = 4`). -/
theorem polarBilinear_quarticPsi5_quarticPsi4_eq_zero {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    (ω c₅ c₄ : ℂ) {m m' : ℕ} (hm : m ≤ 5) (hm' : m' ≤ 4) :
    polarBilinear (quarticPsi5 a b ω c₅ m) (quarticPsi4 a b ω c₄ m') = 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  exact polarBilinear_jordanChain_eq_zero_of_ne ha (energyLevel_ne_of_ne ha_ne (by decide)) _ _
    (fun k _ ↦ isPolyGaussian_quarticPsi5 a b ω c₅ k)
    (fun k _ ↦ isPolyGaussian_quarticPsi4 a b ω c₄ k)
    (by simpa only [quarticPsi5_zero] using hamiltonianOp_quarticPsi50 a b ω c₅)
    (fun k hk ↦ hamiltonianOp_sub_energyLevel_quarticPsi5 ha_ne hb ω c₅ hk)
    (by simpa only [quarticPsi4_zero] using hamiltonianOp_quarticPsi40 a b ω c₄)
    (fun k hk ↦ hamiltonianOp_sub_energyLevel_quarticPsi4 ha_ne hb ω c₄ hk) m m' hm hm'

/-- Unified quartic eigenstate and associated-function family `Ψ_{n, m}` for `0 ≤ n ≤ 5`. -/
noncomputable def quarticAllPsi (a b ω c : ℂ) : ℕ → ℕ → SmoothPlane
  | 4, m => quarticPsi4 a b ω c m
  | 5, m => quarticPsi5 a b ω c m
  | n, m => quarticPsi a b ω c n m

@[simp] lemma quarticAllPsi_four (a b ω c : ℂ) (m : ℕ) :
    quarticAllPsi a b ω c 4 m = quarticPsi4 a b ω c m := by rfl

@[simp] lemma quarticAllPsi_five (a b ω c : ℂ) (m : ℕ) :
    quarticAllPsi a b ω c 5 m = quarticPsi5 a b ω c m := by rfl

lemma quarticAllPsi_of_le_three (a b ω c : ℂ) {n : ℕ} (hn : n ≤ 3) (m : ℕ) :
    quarticAllPsi a b ω c n m = quarticPsi a b ω c n m := by
  rcases n with _ | _ | _ | _ | n <;> first | rfl | omega

lemma isPolyGaussian_quarticAllPsi (a b ω c : ℂ) (n m : ℕ) :
    IsPolyGaussian a (quarticF b ω) (quarticAllPsi a b ω c n m) := by
  rcases eq_or_ne n 4 with rfl | h4
  · exact isPolyGaussian_quarticPsi4 a b ω c m
  · rcases eq_or_ne n 5 with rfl | h5
    · exact isPolyGaussian_quarticPsi5 a b ω c m
    · rw [show quarticAllPsi a b ω c n m = quarticPsi a b ω c n m by
        rcases n with _ | _ | _ | _ | _ | _ | n <;> first | rfl | exact absurd rfl h4 |
          exact absurd rfl h5]
      exact isPolyGaussian_quarticPsi a b ω c n m

/-- `P₂T` invariance of `quarticAllPsi a b ω c n m` (`0 ≤ n ≤ 5`) for real parameters. -/
theorem p2TOp_quarticAllPsi {a b ω c : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hc : c.im = 0) (n m : ℕ) : p2TOp (quarticAllPsi a b ω c n m) = quarticAllPsi a b ω c n m := by
  rcases n with _ | _ | _ | _ | _ | _ | n
  · exact p2TOp_quarticPsi ha hb hω hc 0 m
  · exact p2TOp_quarticPsi ha hb hω hc 1 m
  · exact p2TOp_quarticPsi ha hb hω hc 2 m
  · exact p2TOp_quarticPsi ha hb hω hc 3 m
  · exact p2TOp_quarticPsi4 ha hb hω hc m
  · exact p2TOp_quarticPsi5 ha hb hω hc m
  · exact p2TOp_quarticPsi ha hb hω hc (n + 6) m

/-- Eigenvalue equations `H Ψ_{n,0} = E_n Ψ_{n,0}` for `0 ≤ n ≤ 5`. -/
theorem hamiltonianOp_quarticAllPsi_zero (a b ω c : ℂ) (n : ℕ) :
    hamiltonianOp a (quarticF b ω) (quarticAllPsi a b ω c n 0) =
      energyLevel a n • quarticAllPsi a b ω c n 0 := by
  match n with
  | 0 => exact hamiltonianOp_quarticPsi_zero a b ω c 0
  | 1 => exact hamiltonianOp_quarticPsi_zero a b ω c 1
  | 2 => exact hamiltonianOp_quarticPsi_zero a b ω c 2
  | 3 => exact hamiltonianOp_quarticPsi_zero a b ω c 3
  | 4 => rw [quarticAllPsi_four, quarticPsi4_zero]; exact hamiltonianOp_quarticPsi40 a b ω c
  | 5 => rw [quarticAllPsi_five, quarticPsi5_zero]; exact hamiltonianOp_quarticPsi50 a b ω c
  | n + 6 => exact hamiltonianOp_quarticPsi_zero a b ω c (n + 6)

/-- Unified Jordan-chain equations `(H - E_n) Ψ_{n, m+1} = Ψ_{n, m}` for all `n ≤ 5` and `m < n`.
-/
theorem hamiltonianOp_sub_energyLevel_quarticAllPsi {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ)
    {n m : ℕ} (hn : n ≤ 5) (hm : m < n) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • (1 : Module.End ℂ SmoothPlane))
        (quarticAllPsi a b ω c n (m + 1)) = quarticAllPsi a b ω c n m := by
  rcases lt_or_ge n 4 with hn3 | hn4
  · rw [quarticAllPsi_of_le_three a b ω c (by omega),
      quarticAllPsi_of_le_three a b ω c (by omega)]
    exact hamiltonianOp_sub_energyLevel_quarticPsi ha hb ω c (by omega) hm
  · interval_cases n
    · exact hamiltonianOp_sub_energyLevel_quarticPsi4 ha hb ω c hm
    · exact hamiltonianOp_sub_energyLevel_quarticPsi5 ha hb ω c hm

/-- Complete intra- and inter-level `polarBilinear` biorthogonality across all `0 ≤ n, n' ≤ 5`. -/
theorem polarBilinear_quartic_biorth {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω : ℂ)
    {c : ℕ → ℂ} (hc : ∀ n ≤ 5, c n ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ n)
    {n n' m m' : ℕ} (hn : n ≤ 5) (hn' : n' ≤ 5) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarBilinear (quarticAllPsi a b ω (c n) n m) (quarticAllPsi a b ω (c n') n' m') =
      if n = n' ∧ m + m' = n then 1 else 0 := by
  by_cases hn3 : n ≤ 3 <;> by_cases hn'3 : n' ≤ 3
  · rw [quarticAllPsi_of_le_three a b ω _ hn3, quarticAllPsi_of_le_three a b ω _ hn'3]
    exact polarBilinear_quarticPsi_orthonormal ha hb ω (fun k hk ↦ hc k (by omega))
      hn3 hn'3 hm hm'
  · have hn'45 : n' = 4 ∨ n' = 5 := by omega
    rw [quarticAllPsi_of_le_three a b ω _ hn3, ite_eq_right (by omega)]
    rcases hn'45 with rfl | rfl
    · rw [quarticAllPsi_four, polarBilinear_symm]
      exact polarBilinear_quarticPsi4_quarticPsi_eq_zero ha hb ω _ _ hn3 hm' hm
    · rw [quarticAllPsi_five, polarBilinear_symm]
      exact polarBilinear_quarticPsi5_quarticPsi_eq_zero ha hb ω _ _ hn3 hm' hm
  · have hn45 : n = 4 ∨ n = 5 := by omega
    rw [quarticAllPsi_of_le_three a b ω _ hn'3, ite_eq_right (by omega)]
    rcases hn45 with rfl | rfl
    · exact polarBilinear_quarticPsi4_quarticPsi_eq_zero ha hb ω _ _ hn'3 hm hm'
    · exact polarBilinear_quarticPsi5_quarticPsi_eq_zero ha hb ω _ _ hn'3 hm hm'
  · have hn45 : n = 4 ∨ n = 5 := by omega
    have hn'45 : n' = 4 ∨ n' = 5 := by omega
    rcases hn45 with rfl | rfl <;> rcases hn'45 with rfl | rfl
    · simpa using polarBilinear_quarticPsi4_orthonormal ha hb ω (c 4) (hc 4 (by decide)) hm hm'
    · rw [ite_eq_right (by simp), quarticAllPsi_four, quarticAllPsi_five, polarBilinear_symm]
      exact polarBilinear_quarticPsi5_quarticPsi4_eq_zero ha hb ω _ _ hm' hm
    · rw [ite_eq_right (by simp), quarticAllPsi_five, quarticAllPsi_four]
      exact polarBilinear_quarticPsi5_quarticPsi4_eq_zero ha hb ω _ _ hm hm'
    · simpa using polarBilinear_quarticPsi5_orthonormal ha hb ω (c 5) (hc 5 le_rfl) hm hm'

/-- Complete intra- and inter-level `P₂T` pairing `polarPairing` across all `0 ≤ n, n' ≤ 5`. -/
theorem polarPairing_quartic_biorth {a b : ℂ} (ha_pos : 0 < a.re) (ha_im : a.im = 0)
    (hb : b ≠ 0) (hb_im : b.im = 0) {ω : ℂ} (hω_im : ω.im = 0)
    {c : ℕ → ℂ} (hc_im : ∀ n ≤ 5, (c n).im = 0)
    (hc : ∀ n ≤ 5, c n ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ n)
    {n n' m m' : ℕ} (hn : n ≤ 5) (hn' : n' ≤ 5) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarPairing (quarticAllPsi a b ω (c n) n m) (quarticAllPsi a b ω (c n') n' m') =
      if n = n' ∧ m + m' = n then 1 else 0 := by
  rw [polarPairing_eq_polarBilinear_of_p2TOp
      (p2TOp_quarticAllPsi ha_im hb_im hω_im (hc_im n hn) n m)]
  exact polarBilinear_quartic_biorth ha_pos hb ω hc hn hn' hm hm'

/-! ### Series representation (Eqs. (40)–(41)) for `1 ≤ n ≤ 5` -/

private noncomputable def quarticND41 (a b ω : ℂ) : ℕ → ℕ → ℂ × ℂ
  | 4, 0 => (9 * ω - 4 * b ^ 2, 4 * a * b) | 3, 1 => (1, 1)
  | 6, 0 => (-(3 * ω), 4 * a ^ 3) | _, _ => (0, 1)

private noncomputable def quarticND42 (a b ω : ℂ) : ℕ → ℕ → ℂ × ℂ
  | 4, 0 => (-((3 * ω + 4 * b ^ 2) * (15 * ω - 4 * b ^ 2)), 256 * a ^ 2 * b ^ 3)
  | 3, 1 => (3 * ω - 4 * b ^ 2, 32 * a * b ^ 2) | 2, 2 => (1, 16 * b)
  | 6, 0 => (-(3 * ω * (3 * ω - 4 * b ^ 2)), 128 * a ^ 4 * b ^ 2)
  | 5, 1 => (-(3 * ω), 32 * a ^ 3 * b) | 8, 0 => (9 * ω ^ 2, 256 * a ^ 6 * b)
  | _, _ => (0, 1)

private noncomputable def quarticND43 (a b ω : ℂ) : ℕ → ℕ → ℂ × ℂ
  | 2, 0 => (ω, 64 * a * b ^ 2)
  | 4, 0 => (1215 * ω ^ 3 + 324 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω - 64 * b ^ 6,
      24576 * a ^ 3 * b ^ 5)
  | 3, 1 => (-((3 * ω + 4 * b ^ 2) * (3 * ω - 4 * b ^ 2)), 2048 * a ^ 2 * b ^ 4)
  | 2, 2 => (-(3 * ω + 4 * b ^ 2), 512 * a * b ^ 3) | 1, 3 => (1, 384 * b ^ 2)
  | 6, 0 => (3 * ω * (3 * ω + 4 * b ^ 2) * (3 * ω - 4 * b ^ 2), 8192 * a ^ 5 * b ^ 4)
  | 5, 1 => (3 * ω * (3 * ω + 4 * b ^ 2), 1024 * a ^ 4 * b ^ 3)
  | 4, 2 => (-(3 * ω), 512 * a ^ 3 * b ^ 2)
  | 8, 0 => (-(9 * ω ^ 2 * (3 * ω + 4 * b ^ 2)), 8192 * a ^ 7 * b ^ 3)
  | 7, 1 => (9 * ω ^ 2, 2048 * a ^ 6 * b ^ 2) | 10, 0 => (-(9 * ω ^ 3), 8192 * a ^ 9 * b ^ 2)
  | _, _ => (0, 1)

private noncomputable def quarticND44 (a b ω : ℂ) : ℕ → ℕ → ℂ × ℂ
  | 2, 0 => (-(ω * (9 * ω + 4 * b ^ 2)), 2048 * a ^ 2 * b ^ 4) | 1, 1 => (ω, 512 * a * b ^ 3)
  | 4, 0 => (-(49815 * ω ^ 4 + 5184 * b ^ 2 * ω ^ 3 + 3744 * b ^ 4 * ω ^ 2 - 256 * b ^ 8),
      3145728 * a ^ 4 * b ^ 7)
  | 3, 1 => (-(567 * ω ^ 3 + 540 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω + 64 * b ^ 6),
      196608 * a ^ 3 * b ^ 6)
  | 2, 2 => (99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4, 32768 * a ^ 2 * b ^ 5)
  | 1, 3 => (-(9 * ω + 4 * b ^ 2), 12288 * a * b ^ 4) | 0, 4 => (1, 12288 * b ^ 3)
  | 6, 0 => (ω * (567 * ω ^ 3 + 540 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω + 64 * b ^ 6),
      262144 * a ^ 6 * b ^ 6)
  | 5, 1 => (-(3 * ω * (99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4)), 65536 * a ^ 5 * b ^ 5)
  | 4, 2 => (3 * ω * (9 * ω + 4 * b ^ 2), 16384 * a ^ 4 * b ^ 4)
  | 3, 3 => (-ω, 4096 * a ^ 3 * b ^ 3)
  | 8, 0 => (9 * ω ^ 2 * (99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4), 524288 * a ^ 8 * b ^ 5)
  | 7, 1 => (-(9 * ω ^ 2 * (9 * ω + 4 * b ^ 2)), 65536 * a ^ 7 * b ^ 4)
  | 6, 2 => (9 * ω ^ 2, 32768 * a ^ 6 * b ^ 3)
  | 10, 0 => (9 * ω ^ 3 * (9 * ω + 4 * b ^ 2), 262144 * a ^ 10 * b ^ 4)
  | 9, 1 => (-(9 * ω ^ 3), 65536 * a ^ 9 * b ^ 3)
  | 12, 0 => (27 * ω ^ 4, 1048576 * a ^ 12 * b ^ 3) | _, _ => (0, 1)

private noncomputable def quarticND51 (a b ω : ℂ) : ℕ → ℕ → ℂ × ℂ
  | 5, 0 => (-(3 * ω - b ^ 2), a * b) | 4, 1 => (-1, 1)
  | 7, 0 => (3 * ω, 4 * a ^ 3) | _, _ => (0, 1)

private noncomputable def quarticND52 (a b ω : ℂ) : ℕ → ℕ → ℂ × ℂ
  | 5, 0 => (9 * ω ^ 2 + 18 * b ^ 2 * ω - 4 * b ^ 4, 64 * a ^ 2 * b ^ 3)
  | 4, 1 => (-(3 * ω - 2 * b ^ 2), 16 * a * b ^ 2) | 3, 2 => (-1, 16 * b)
  | 7, 0 => (3 * ω * (3 * ω - 2 * b ^ 2), 64 * a ^ 4 * b ^ 2)
  | 6, 1 => (3 * ω, 32 * a ^ 3 * b) | 9, 0 => (-(9 * ω ^ 2), 256 * a ^ 6 * b)
  | _, _ => (0, 1)

private noncomputable def quarticND53 (a b ω : ℂ) : ℕ → ℕ → ℂ × ℂ
  | 3, 0 => (-ω, 64 * a * b ^ 2)
  | 5, 0 => (-(81 * ω ^ 3 + 27 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω - 4 * b ^ 6),
      1536 * a ^ 3 * b ^ 5)
  | 4, 1 => (9 * ω ^ 2 + 6 * b ^ 2 * ω - 4 * b ^ 4, 512 * a ^ 2 * b ^ 4)
  | 3, 2 => (1, 128 * a * b) | 2, 3 => (-1, 384 * b ^ 2)
  | 7, 0 => (-(3 * ω * (9 * ω ^ 2 + 6 * b ^ 2 * ω - 4 * b ^ 4)), 2048 * a ^ 5 * b ^ 4)
  | 6, 1 => (-(3 * ω), 256 * a ^ 4 * b) | 5, 2 => (3 * ω, 512 * a ^ 3 * b ^ 2)
  | 9, 0 => (9 * ω ^ 2, 2048 * a ^ 7 * b) | 8, 1 => (-(9 * ω ^ 2), 2048 * a ^ 6 * b ^ 2)
  | 11, 0 => (9 * ω ^ 3, 8192 * a ^ 9 * b ^ 2) | _, _ => (0, 1)

private noncomputable def quarticND54 (a b ω : ℂ) : ℕ → ℕ → ℂ × ℂ
  | 3, 0 => (ω * (3 * ω + 2 * b ^ 2), 1024 * a ^ 2 * b ^ 4) | 2, 1 => (-ω, 512 * a * b ^ 3)
  | 5, 0 => (4131 * ω ^ 4 + 972 * b ^ 2 * ω ^ 3 + 396 * b ^ 4 * ω ^ 2 + 48 * b ^ 6 * ω -
      16 * b ^ 8, 196608 * a ^ 4 * b ^ 7)
  | 4, 1 => (-(81 * ω ^ 3 - 8 * b ^ 6), 24576 * a ^ 3 * b ^ 6)
  | 3, 2 => (-(9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4), 8192 * a ^ 2 * b ^ 5)
  | 2, 3 => (3 * ω + 2 * b ^ 2, 6144 * a * b ^ 4) | 1, 4 => (-1, 12288 * b ^ 3)
  | 7, 0 => (ω * (81 * ω ^ 3 - 8 * b ^ 6), 32768 * a ^ 6 * b ^ 6)
  | 6, 1 => (3 * ω * (9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4), 16384 * a ^ 5 * b ^ 5)
  | 5, 2 => (-(3 * ω * (3 * ω + 2 * b ^ 2)), 8192 * a ^ 4 * b ^ 4)
  | 4, 3 => (ω, 4096 * a ^ 3 * b ^ 3)
  | 9, 0 => (-(9 * ω ^ 2 * (9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4)), 131072 * a ^ 8 * b ^ 5)
  | 8, 1 => (9 * ω ^ 2 * (3 * ω + 2 * b ^ 2), 32768 * a ^ 7 * b ^ 4)
  | 7, 2 => (-(9 * ω ^ 2), 32768 * a ^ 6 * b ^ 3)
  | 11, 0 => (-(9 * ω ^ 3 * (3 * ω + 2 * b ^ 2)), 131072 * a ^ 10 * b ^ 4)
  | 10, 1 => (9 * ω ^ 3, 65536 * a ^ 9 * b ^ 3)
  | 13, 0 => (-(27 * ω ^ 4), 1048576 * a ^ 12 * b ^ 3) | _, _ => (0, 1)

private noncomputable def quarticND55 (a b ω : ℂ) : ℕ → ℕ → ℂ × ℂ
  | 3, 0 => (-(ω * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)), 32768 * a ^ 3 * b ^ 6)
  | 2, 1 => (ω * (3 * ω + b ^ 2), 4096 * a ^ 2 * b ^ 5) | 1, 2 => (-ω, 8192 * a * b ^ 4)
  | 5, 0 => (-(69255 * ω ^ 5 + 10935 * b ^ 2 * ω ^ 4 + 4320 * b ^ 4 * ω ^ 3 +
      1260 * b ^ 6 * ω ^ 2 - 16 * b ^ 10), 7864320 * a ^ 5 * b ^ 9)
  | 4, 1 => (243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 - 36 * b ^ 4 * ω ^ 2 - 48 * b ^ 6 * ω -
      16 * b ^ 8, 1572864 * a ^ 4 * b ^ 8)
  | 3, 2 => (162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6,
      196608 * a ^ 3 * b ^ 7)
  | 2, 3 => (-(45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4), 196608 * a ^ 2 * b ^ 6)
  | 1, 4 => (3 * ω + b ^ 2, 98304 * a * b ^ 5) | 0, 5 => (-1, 491520 * b ^ 4)
  | 7, 0 => (-(ω * (243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 - 180 * b ^ 4 * ω ^ 2 - 48 * b ^ 6 * ω -
      16 * b ^ 8)), 2097152 * a ^ 7 * b ^ 8)
  | 6, 1 => (-(ω * (162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6)),
      131072 * a ^ 6 * b ^ 7)
  | 5, 2 => (3 * ω * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4), 262144 * a ^ 5 * b ^ 6)
  | 4, 3 => (-(ω * (3 * ω + b ^ 2)), 32768 * a ^ 4 * b ^ 5) | 3, 4 => (ω, 131072 * a ^ 3 * b ^ 4)
  | 9, 0 => (3 * ω ^ 2 * (162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6),
      1048576 * a ^ 9 * b ^ 7)
  | 8, 1 => (-(9 * ω ^ 2 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)), 1048576 * a ^ 8 * b ^ 6)
  | 7, 2 => (9 * ω ^ 2 * (3 * ω + b ^ 2), 262144 * a ^ 7 * b ^ 5)
  | 6, 3 => (-(3 * ω ^ 2), 262144 * a ^ 6 * b ^ 4)
  | 11, 0 => (9 * ω ^ 3 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4), 4194304 * a ^ 11 * b ^ 6)
  | 10, 1 => (-(9 * ω ^ 3 * (3 * ω + b ^ 2)), 524288 * a ^ 10 * b ^ 5)
  | 9, 2 => (9 * ω ^ 3, 1048576 * a ^ 9 * b ^ 4)
  | 13, 0 => (27 * ω ^ 4 * (3 * ω + b ^ 2), 8388608 * a ^ 13 * b ^ 5)
  | 12, 1 => (-(27 * ω ^ 4), 8388608 * a ^ 12 * b ^ 4)
  | 15, 0 => (81 * ω ^ 5, 167772160 * a ^ 15 * b ^ 4) | _, _ => (0, 1)

/-- Numerator and denominator `(N^{(n,m)}_{i,j}, D^{(n,m)}_{i,j})` in Eq. (41) for all
`1 ≤ m ≤ n ≤ 5`, defaulting to `(0, 1)` outside the support of `Ψ_{n,m}`. -/
noncomputable def quarticAllND (a b ω : ℂ) (n m i j : ℕ) : ℂ × ℂ :=
  match n, m with
  | 4, 1 => quarticND41 a b ω i j
  | 4, 2 => quarticND42 a b ω i j
  | 4, 3 => quarticND43 a b ω i j
  | 4, 4 => quarticND44 a b ω i j
  | 5, 1 => quarticND51 a b ω i j
  | 5, 2 => quarticND52 a b ω i j
  | 5, 3 => quarticND53 a b ω i j
  | 5, 4 => quarticND54 a b ω i j
  | 5, 5 => quarticND55 a b ω i j
  | _, _ => quarticND a b ω n m i j

/-- Numerator `N^{(n,m)}_{i,j}` in Eq. (41) for `1 ≤ m ≤ n ≤ 5`. -/
noncomputable def quarticAllNum (a b ω : ℂ) (n m i j : ℕ) : ℂ :=
  (quarticAllND a b ω n m i j).1

/-- Denominator `D^{(n,m)}_{i,j}` in Eq. (41) for `1 ≤ m ≤ n ≤ 5`. -/
noncomputable def quarticAllDenom (a b ω : ℂ) (n m i j : ℕ) : ℂ :=
  (quarticAllND a b ω n m i j).2

/-- Coefficient `α^{(n,m)}_{i,j} = (c / (2^{n+3} a^n b)) (N / D)` in Eq. (41) for
`1 ≤ m ≤ n ≤ 5`. -/
noncomputable def quarticAllAlpha (a b ω c : ℂ) (n m i j : ℕ) : ℂ :=
  (c / (2 ^ (n + 3) * a ^ n * b)) *
    (quarticAllNum a b ω n m i j / quarticAllDenom a b ω n m i j)

/-- Double-sum expansion of `Ψ_{n, m}` matching Eq. (40) across all `1 ≤ m ≤ n ≤ 5`. -/
noncomputable def quarticAllAnsatzSum (a b ω c : ℂ) (n m : ℕ) : SmoothPlane :=
  (if 3 ≤ m then
      ∑ i ∈ Finset.Icc (n - m + 1) (n - 2),
        quarticAllAlpha a b ω c n m i (n - 2 - i) • quarticWord a b ω i (n - 2 - i)
    else 0) +
    ∑ k ∈ Finset.range (m + 1),
      ∑ i ∈ Finset.Icc (3 * k + n - m) (n + 2 * k),
        quarticAllAlpha a b ω c n m i (n + 2 * k - i) • quarticWord a b ω i (n + 2 * k - i)

/-- Support index pairs `(i, j)` appearing in `Ψ_{n, m}` for `1 ≤ m ≤ n ≤ 5`. -/
def quarticAllPsiSupport : ℕ → ℕ → List (ℕ × ℕ)
  | 4, 1 => [(3, 1), (4, 0), (6, 0)]
  | 4, 2 => [(2, 2), (3, 1), (4, 0), (5, 1), (6, 0), (8, 0)]
  | 4, 3 => [(2, 0), (1, 3), (2, 2), (3, 1), (4, 0), (4, 2), (5, 1), (6, 0), (7, 1),
      (8, 0), (10, 0)]
  | 4, 4 => [(1, 1), (2, 0), (0, 4), (1, 3), (2, 2), (3, 1), (4, 0), (3, 3), (4, 2),
      (5, 1), (6, 0), (6, 2), (7, 1), (8, 0), (9, 1), (10, 0), (12, 0)]
  | 5, 1 => [(4, 1), (5, 0), (7, 0)]
  | 5, 2 => [(3, 2), (4, 1), (5, 0), (6, 1), (7, 0), (9, 0)]
  | 5, 3 => [(3, 0), (2, 3), (3, 2), (4, 1), (5, 0), (5, 2), (6, 1), (7, 0), (8, 1),
      (9, 0), (11, 0)]
  | 5, 4 => [(2, 1), (3, 0), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0), (4, 3), (5, 2),
      (6, 1), (7, 0), (7, 2), (8, 1), (9, 0), (10, 1), (11, 0), (13, 0)]
  | 5, 5 => [(1, 2), (2, 1), (3, 0), (0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0),
      (3, 4), (4, 3), (5, 2), (6, 1), (7, 0), (6, 3), (7, 2), (8, 1), (9, 0), (9, 2),
      (10, 1), (11, 0), (12, 1), (13, 0), (15, 0)]
  | n, m => quarticPsiSupport n m

private lemma sum_Icc_eq_map5 {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc a b, f i = ((List.range (b + 1 - a)).map fun d ↦ f (a + d)).sum := by
  have himg : Finset.Icc a b = (Finset.range (b + 1 - a)).image (fun d ↦ a + d) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i - a, by omega, by omega⟩, fun ⟨d, h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
  induction (b + 1 - a) with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih,
      List.map_singleton, List.sum_singleton]

private lemma quarticAllND_of_le_three (a b ω : ℂ) {n : ℕ} (hn : n ≤ 3) (m i j : ℕ) :
    quarticAllND a b ω n m i j = quarticND a b ω n m i j := by
  interval_cases n <;> rfl

private lemma quarticAllPsi_eq_ansatzSum_4 (a b ω c : ℂ) {m : ℕ} (hm : 1 ≤ m) (hm4 : m ≤ 4) :
    quarticAllPsi a b ω c 4 m = quarticAllAnsatzSum a b ω c 4 m := by
  rcases m with _ | _ | _ | _ | _ | m
  · omega
  · rw [quarticAllPsi_four, quarticPsi4_one, quarticPsi41_def]
    simp only [quarticAllAnsatzSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sum_Icc_eq_map5, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, ↓reduceIte,
      quarticAllAlpha, quarticAllNum, quarticAllDenom, quarticAllND, quarticND41]
    ext z; simp only [div_one, SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    norm_num; ring
  · rw [quarticAllPsi_four, quarticPsi4_two, quarticPsi42_def]
    simp only [quarticAllAnsatzSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sum_Icc_eq_map5, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, ↓reduceIte,
      quarticAllAlpha, quarticAllNum, quarticAllDenom, quarticAllND, quarticND42]
    ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    norm_num; ring
  · rw [quarticAllPsi_four, quarticPsi4_three, quarticPsi43_def]
    simp only [quarticAllAnsatzSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sum_Icc_eq_map5, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, ↓reduceIte,
      quarticAllAlpha, quarticAllNum, quarticAllDenom, quarticAllND, quarticND43]
    ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    norm_num; ring
  · rw [quarticAllPsi_four, quarticPsi4_four, quarticPsi44_def]
    simp only [quarticAllAnsatzSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sum_Icc_eq_map5, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, ↓reduceIte,
      quarticAllAlpha, quarticAllNum, quarticAllDenom, quarticAllND, quarticND44]
    ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    norm_num; ring
  · omega

private lemma quarticAllPsi_eq_ansatzSum_5 (a b ω c : ℂ) {m : ℕ} (hm : 1 ≤ m) (hm5 : m ≤ 5) :
    quarticAllPsi a b ω c 5 m = quarticAllAnsatzSum a b ω c 5 m := by
  rcases m with _ | _ | _ | _ | _ | _ | m
  · omega
  · rw [quarticAllPsi_five, quarticPsi5_one, quarticPsi51_def]
    simp only [quarticAllAnsatzSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sum_Icc_eq_map5, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, ↓reduceIte,
      quarticAllAlpha, quarticAllNum, quarticAllDenom, quarticAllND, quarticND51]
    ext z; simp only [div_one, SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    norm_num; ring
  · rw [quarticAllPsi_five, quarticPsi5_two, quarticPsi52_def]
    simp only [quarticAllAnsatzSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sum_Icc_eq_map5, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, ↓reduceIte,
      quarticAllAlpha, quarticAllNum, quarticAllDenom, quarticAllND, quarticND52]
    ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    norm_num; ring
  · rw [quarticAllPsi_five, quarticPsi5_three, quarticPsi53_def]
    simp only [quarticAllAnsatzSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sum_Icc_eq_map5, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, ↓reduceIte,
      quarticAllAlpha, quarticAllNum, quarticAllDenom, quarticAllND, quarticND53]
    ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    norm_num; ring
  · rw [quarticAllPsi_five, quarticPsi5_four, quarticPsi54_def]
    simp only [quarticAllAnsatzSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sum_Icc_eq_map5, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, ↓reduceIte,
      quarticAllAlpha, quarticAllNum, quarticAllDenom, quarticAllND, quarticND54]
    ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    norm_num; ring
  · rw [quarticAllPsi_five, quarticPsi5_five, quarticPsi55_def]
    simp only [quarticAllAnsatzSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sum_Icc_eq_map5, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, ↓reduceIte,
      quarticAllAlpha, quarticAllNum, quarticAllDenom, quarticAllND, quarticND55]
    ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    norm_num; ring
  · omega

/-- Exact equivalence of the explicit associated states `Ψ_{n, m}` (`1 ≤ m ≤ n ≤ 5`) with the
double-sum series representation in Eqs. (40)–(41). -/
theorem quarticAllPsi_eq_ansatzSum (a b ω c : ℂ) {n m : ℕ}
    (hn : 1 ≤ n) (hn5 : n ≤ 5) (hm : 1 ≤ m) (hmn : m ≤ n) :
    quarticAllPsi a b ω c n m = quarticAllAnsatzSum a b ω c n m := by
  rcases lt_or_ge n 4 with hn3 | hn4
  · rw [quarticAllPsi_of_le_three a b ω c (by omega)]
    have hsum : quarticAllAnsatzSum a b ω c n m = quarticAnsatzSum a b ω c n m := by
      simp only [quarticAllAnsatzSum, quarticAnsatzSum_def, quarticAllAlpha, quarticAlpha_def,
        quarticAllNum, quarticAllDenom, quarticNum_def, quarticDenom_def,
        quarticAllND_of_le_three a b ω (by omega : n ≤ 3)]
    rw [hsum]
    exact quarticPsi_eq_ansatzSum a b ω c hn (by omega) hm hmn
  · interval_cases n
    · exact quarticAllPsi_eq_ansatzSum_4 a b ω c hm hmn
    · exact quarticAllPsi_eq_ansatzSum_5 a b ω c hm hmn

/-- Nonvanishing of all 130 support coefficients `N^{(n,m)}_{i,j}`, `D^{(n,m)}_{i,j}`, and
`α^{(n,m)}_{i,j}` across all `1 ≤ m ≤ n ≤ 5` at `(a, b, ω, c) = (1, 1, 1, 1)`. -/
theorem quarticAllAlpha_ne_zero_at_unit {n m i j : ℕ} (hn : 1 ≤ n) (hn5 : n ≤ 5)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hij : (i, j) ∈ quarticAllPsiSupport n m) :
    quarticAllNum 1 1 1 n m i j ≠ 0 ∧ quarticAllDenom 1 1 1 n m i j ≠ 0 ∧
      quarticAllAlpha 1 1 1 1 n m i j ≠ 0 := by
  rcases lt_or_ge n 4 with hn3 | hn4
  · have hsup : quarticAllPsiSupport n m = quarticPsiSupport n m := by
      interval_cases n <;> rfl
    rw [hsup] at hij
    simpa only [quarticAllAlpha, quarticAllNum, quarticAllDenom, quarticAlpha_def, quarticNum_def,
      quarticDenom_def, quarticAllND_of_le_three 1 1 1 (by omega : n ≤ 3)] using
      quarticAlpha_ne_zero_at_unit hn (by omega) hm hmn hij
  · have hall : ∀ p ∈ quarticAllPsiSupport n m, quarticAllNum 1 1 1 n m p.1 p.2 ≠ 0 ∧
        quarticAllDenom 1 1 1 n m p.1 p.2 ≠ 0 ∧ quarticAllAlpha 1 1 1 1 n m p.1 p.2 ≠ 0 := by
      interval_cases n <;> interval_cases m <;>
        (dsimp only [quarticAllPsiSupport]; simp only [List.forall_mem_cons]
         simp only [quarticAllAlpha, quarticAllNum, quarticAllDenom, quarticAllND,
           quarticND41, quarticND42, quarticND43, quarticND44, quarticND51, quarticND52,
           quarticND53, quarticND54, quarticND55]; norm_num)
    exact hall (i, j) hij

/-! ### Section 8.2 (Appendix) printed notes (`main.tex:628, 640, 657–685`) -/

private lemma hamiltonianOp_sub_energyLevel_quarticPsi52Printed {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • (1 : Module.End ℂ SmoothPlane))
        (quarticPsi52Printed a b ω c) =
      quarticPsi51 a b ω c +
        ((3 * c * ω * (b ^ 2 - b)) / (1024 * a ^ 8 * b ^ 3)) • quarticWord a b ω 7 0 := by
  rw [quarticPsi52Printed_eq ha hb ω c, map_add, map_smul,
    hamiltonianOp_sub_energyLevel_quarticPsi52 ha hb ω c,
    hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]
  push_cast; field_simp [ha, hb]; ring

/-- Counterexample showing literally printed `Ψ_{5,2}^{pr}` (`main.tex:628`, with `3ω - 2b` instead
of `3ω - 2b²` in `(A⁺)⁷`) fails `(H - E₅) Ψ_{5,2} = Ψ_{5,1}` under all standing and normalization
hypotheses. -/
theorem erratum_psi52_literal_ne :
    let a : ℂ := 1; let b : ℂ := 2; let ω : ℂ := 1
    let c : ℂ := ((Real.sqrt (2 * (32 : ℝ) ^ 5 / Real.pi) : ℝ) : ℂ)
    0 < a.re ∧ a.im = 0 ∧ b ≠ 0 ∧ b.im = 0 ∧ ω.im = 0 ∧ c.im = 0 ∧
      c ^ 2 * polarBilinear (psiZero a (quarticF b ω)) (psiZero a (quarticF b ω)) =
        (16 * a * b) ^ 5 ∧
      (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • 1) (quarticPsi52Printed a b ω c) ≠
        quarticPsi51 a b ω c := by
  intro a b ω c
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc_norm : c ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 5 := by
    have hsq : Real.sqrt (2 * (32 : ℝ) ^ 5 / Real.pi) ^ 2 = 2 * (32 : ℝ) ^ 5 / Real.pi :=
      Real.sq_sqrt (by positivity)
    dsimp only [c]; rw [← Complex.ofReal_pow, hsq]; push_cast; field_simp [hpi]
    simp [a, b]; norm_num
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hne : (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • 1)
      (quarticPsi52Printed a b ω c) ≠ quarticPsi51 a b ω c := by
    intro heq
    have hstep := hamiltonianOp_sub_energyLevel_quarticPsi52Printed (a := a) (b := b)
      (by simp [a]) (by simp [b]) ω c
    have hzero : ((3 * c * ω * (b ^ 2 - b)) / (1024 * a ^ 8 * b ^ 3)) •
        quarticWord a b ω 7 0 = 0 := by
      have hsub := congrArg (· - quarticPsi51 a b ω c) (hstep.symm.trans heq)
      simpa using hsub
    have hval := congrArg (· (1 : ℂ)) hzero
    simp only [quarticWord_def, pow_zero, mul_one, apOp_pow_psiZero, SmoothPlane.coe_smul,
      SmoothPlane.coe_mul, SmoothPlane.coe_pow, zBarCoord_apply, SmoothPlane.coe_zero,
      map_one, one_pow] at hval
    have hexp : psiZero a (quarticF b ω) 1 ≠ 0 := by simp [psiZero_apply, Complex.exp_ne_zero]
    have hcoeff : ((3 * c * ω * (b ^ 2 - b)) / (1024 * a ^ 8 * b ^ 3)) * (-2 * a) ^ 7 = 0 := by
      have hmul := (mul_eq_zero.mp (by linear_combination hval :
        (((3 * c * ω * (b ^ 2 - b)) / (1024 * a ^ 8 * b ^ 3)) * (-2 * a) ^ 7) *
          psiZero a (quarticF b ω) 1 = 0)).resolve_right hexp
      exact hmul
    apply hc_ne
    have : (-3 / 32 : ℂ) * c = 0 := by
      calc (-3 / 32 : ℂ) * c
          = ((3 * c * ω * (b ^ 2 - b)) / (1024 * a ^ 8 * b ^ 3)) * (-2 * a) ^ 7 := by
              dsimp only [a, b, ω]; ring
        _ = 0 := hcoeff
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  refine ⟨by simp [a], by simp [a], by simp [b], by simp [b], by simp [ω], Complex.ofReal_im _,
    ?_, hne⟩
  rw [polarBilinear_quartic_psiZero_self (by simp [a])]; exact hc_norm

/-- Exact `polarBilinear` pairing of `quarticPsi5 k` (`k ≤ 5`) with literally printed
`Ψ_{5,4}^{pr}` (`main.tex:640`). -/
theorem polarBilinear_quarticPsi54Printed_eq {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω c : ℂ)
    {k : ℕ} (hk : k ≤ 5) :
    polarBilinear (quarticPsi5 a b ω c k) (quarticPsi54Printed a b ω c) =
      (if k = 1 then (c ^ 2 / (16 * a * b) ^ 5) * ((Real.pi : ℂ) / (2 * a)) else 0) -
        (if k = 5 then
          ((3 * ω * (27 * ω + 4 * b ^ 2)) / (131072 * a ^ 4 * b ^ 4)) *
            (c ^ 2 / (16 * a * b) ^ 5) * ((Real.pi : ℂ) / (2 * a))
        else 0) := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have h50 : IsPolyGaussian a (quarticF b ω) (quarticPsi5 a b ω c 0) :=
    isPolyGaussian_quarticPsi5 a b ω c 0
  have h54 : IsPolyGaussian a (quarticF b ω) (quarticPsi5 a b ω c 4) :=
    isPolyGaussian_quarticPsi5 a b ω c 4
  rw [quarticPsi54Printed_eq ha_ne hb ω c, ← quarticPsi5_four a b ω c, ← quarticPsi5_zero a b ω c,
    polarBilinear_sub_right ha (isPolyGaussian_quarticPsi5 a b ω c k) h54
      (isPolyGaussian_smul _ h50),
    polarBilinear_smul_right, polarBilinear_quarticPsi5_eq ha hb ω c hk (by decide),
    polarBilinear_quarticPsi5_eq ha hb ω c hk (by decide)]
  simp only [show k + 4 = 5 ↔ k = 1 by omega, show k + 0 = 5 ↔ k = 5 by omega]
  split_ifs <;> ring

/-- Counterexample showing literally printed `Ψ_{5,4}^{pr}` (`main.tex:640`, with
`1368 b⁴ ω² + 192 b⁶ ω`) fails orthogonality `⟪Ψ_{5,5} | Ψ_{5,4}^{pr}⟫ = 0` (`= -93 / 131072`)
under all standing and normalization hypotheses, even though it satisfies `(H - E₅) Ψ_{5,4}^{pr} =
Ψ_{5,3}` and `⟪Ψ_{5,k} | Ψ_{5,4}^{pr}⟫ = δ_{k,1}` for `k ≤ 4`. -/
theorem erratum_psi54_literal_ne :
    let a : ℂ := 1; let b : ℂ := 1; let ω : ℂ := 1
    let c : ℂ := ((Real.sqrt (2 * (16 : ℝ) ^ 5 / Real.pi) : ℝ) : ℂ)
    0 < a.re ∧ a.im = 0 ∧ b ≠ 0 ∧ b.im = 0 ∧ ω.im = 0 ∧ c.im = 0 ∧
      c ^ 2 * polarBilinear (psiZero a (quarticF b ω)) (psiZero a (quarticF b ω)) =
        (16 * a * b) ^ 5 ∧
      (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • 1) (quarticPsi54Printed a b ω c) =
        quarticPsi53 a b ω c ∧
      (∀ k ≤ 4, polarPairing (quarticPsi5 a b ω c k) (quarticPsi54Printed a b ω c) =
        if k = 1 then 1 else 0) ∧
      polarPairing (quarticPsi5 a b ω c 5) (quarticPsi54Printed a b ω c) ≠ 0 := by
  intro a b ω c
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc_norm : c ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 5 := by
    have hsq : Real.sqrt (2 * (16 : ℝ) ^ 5 / Real.pi) ^ 2 = 2 * (16 : ℝ) ^ 5 / Real.pi :=
      Real.sq_sqrt (by positivity)
    dsimp only [c]; rw [← Complex.ofReal_pow, hsq]; push_cast; field_simp [hpi]; simp [a, b]
  have h_step := hamiltonianOp_sub_energyLevel_quarticPsi54Printed (a := a) (b := b)
    (by simp [a]) (by simp [b]) ω c
  have h_lower : ∀ k ≤ 4, polarPairing (quarticPsi5 a b ω c k) (quarticPsi54Printed a b ω c) =
      if k = 1 then 1 else 0 := fun k hk ↦ by
    rw [polarPairing_eq_polarBilinear_of_p2TOp
        (p2TOp_quarticPsi5 (c := c) (by simp [a]) (by simp [b]) (by simp [ω])
          (Complex.ofReal_im _) k),
      polarBilinear_quarticPsi54Printed_eq (by simp [a]) (by simp [b]) ω c (by omega),
      ite_eq_right (show k ≠ 5 by omega), sub_zero]
    split_ifs
    · rw [div_mul_eq_mul_div, hc_norm, div_self (by norm_num [a, b])]
    · rfl
  have h_five : polarPairing (quarticPsi5 a b ω c 5) (quarticPsi54Printed a b ω c) ≠ 0 := by
    rw [polarPairing_eq_polarBilinear_of_p2TOp
        (p2TOp_quarticPsi5 (c := c) (by simp [a]) (by simp [b]) (by simp [ω])
          (Complex.ofReal_im _) 5),
      polarBilinear_quarticPsi54Printed_eq (by simp [a]) (by simp [b]) ω c le_rfl]
    have hdiv : c ^ 2 / (16 * a * b) ^ 5 * ((Real.pi : ℂ) / (2 * a)) = 1 := by
      rw [div_mul_eq_mul_div, hc_norm, div_self (by norm_num [a, b])]
    simp only [Nat.reduceEqDiff, ↓reduceIte, zero_sub]
    rw [mul_assoc _ (c ^ 2 / (16 * a * b) ^ 5), hdiv, mul_one]
    norm_num [a, b, ω]
  refine ⟨by simp [a], by simp [a], by simp [b], by simp [b], by simp [ω], Complex.ofReal_im _,
    ?_, h_step, h_lower, h_five⟩
  rw [polarBilinear_quartic_psiZero_self (by simp [a])]; exact hc_norm

private lemma quarticWord_unit_zero_one (k : ℕ) :
    quarticWord 1 1 1 k 0 1 = (-2 : ℂ) ^ k * psiZero 1 (quarticF 1 1) 1 := by
  simp [quarticWord_def, apOp_pow_psiZero]

private lemma quarticWord_unit_one_one (k : ℕ) :
    quarticWord 1 1 1 k 1 1 =
      ((-2 : ℂ) ^ k * (-10 + (k : ℂ))) * psiZero 1 (quarticF 1 1) 1 := by
  have h01 : bpOp 1 (quarticF 1 1) (psiZero 1 (quarticF 1 1)) 1 =
      (-10 : ℂ) * psiZero 1 (quarticF 1 1) 1 := by
    simp only [bpOp_quartic_apply, dzBar_psiZero, quarticF_derivative, SmoothPlane.coe_mul,
      SmoothPlane.coe_sub, SmoothPlane.coe_neg, SmoothPlane.coe_smul, zCoord_apply,
      polyZBar_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, map_one]
    ring
  have hlie := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op (psiZero 1 (quarticF 1 1)))
    (lie_bpOp_mulOp_zBarCoord_pow 1 (quarticF 1 1) k)
  rw [Ring.lie_def] at hlie
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, mulOp_apply, LinearMap.smul_apply] at hlie
  have hbp := eq_add_of_sub_eq' hlie
  rw [← bpOp_quarticWord 1 1 1 k 0, quarticWord_def, pow_zero, mul_one, apOp_pow_psiZero,
    map_smul, hbp]
  simp only [SmoothPlane.coe_smul, SmoothPlane.coe_add, SmoothPlane.coe_mul, SmoothPlane.coe_pow,
    zBarCoord_apply, map_one, one_pow, one_mul, h01]
  ring

/-- Counterexample showing literally printed `Ψ_{5,5}^{pr}` (`main.tex:657–685`) fails the Jordan
chain equation `(H - E₅) Ψ_{5,5} = Ψ_{5,4}`, orthogonality `⟨⟨Ψ_{5,4} | Ψ_{5,5}⟩⟩ = 0`
(`= -93 / 131072`), and self-orthogonality `⟨⟨Ψ_{5,5} | Ψ_{5,5}⟩⟩ = 0` (`= -3 / 65536`) under all
standing and normalization hypotheses. -/
theorem erratum_psi55_literal_ne :
    let a : ℂ := 1; let b : ℂ := 1; let ω : ℂ := 1
    let c : ℂ := ((Real.sqrt (2 * (16 : ℝ) ^ 5 / Real.pi) : ℝ) : ℂ)
    0 < a.re ∧ a.im = 0 ∧ b ≠ 0 ∧ b.im = 0 ∧ ω.im = 0 ∧ c.im = 0 ∧
      c ^ 2 * polarBilinear (psiZero a (quarticF b ω)) (psiZero a (quarticF b ω)) =
        (16 * a * b) ^ 5 ∧
      (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • 1) (quarticPsi55Printed a b ω c) ≠
        quarticPsi54 a b ω c ∧
      polarPairing (quarticPsi5 a b ω c 4) (quarticPsi55Printed a b ω c) ≠ 0 ∧
      polarPairing (quarticPsi55Printed a b ω c) (quarticPsi55Printed a b ω c) ≠ 0 := by
  intro a b ω c
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc_norm : c ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 5 := by
    have hsq : Real.sqrt (2 * (16 : ℝ) ^ 5 / Real.pi) ^ 2 = 2 * (16 : ℝ) ^ 5 / Real.pi :=
      Real.sq_sqrt (by positivity)
    dsimp only [c]; rw [← Complex.ofReal_pow, hsq]; push_cast; field_simp [hpi]; simp [a, b]
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  let ts : List (ℂ × ℕ × ℕ) :=
    [(105 / 65536, 5, 0), (93 / 131072, 4, 1), (-279 / 524288, 7, 0), (-9 / 262144, 8, 1)]
  let D : SmoothPlane := (c / 256) • evalWordList5 1 1 1 ts
  have hdiff : quarticPsi55Printed a b ω c = quarticPsi55 a b ω c + D := by
    rw [quarticPsi55Printed_eq (a := a) (b := b) (by simp [a]) (by simp [b]) ω c]
    dsimp only [D, evalWordList5, ts, a, b, ω]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    ring
  have hpgD : IsPolyGaussian a (quarticF b ω) D := by
    dsimp only [D, a, b, ω]; exact isPolyGaussian_smul _ (isPolyGaussian_evalWordList5 1 1 1 ts)
  have h54_step : (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • 1)
      (quarticPsi55Printed a b ω c) ≠ quarticPsi54 a b ω c := by
    intro heq
    have h55 := hamiltonianOp_sub_energyLevel_quarticPsi55 (a := a) (b := b) (by simp [a])
      (by simp [b]) ω c
    rw [hdiff, map_add, h55] at heq
    have hD0 : (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • 1) D = 0 := by
      have hs := congrArg (· - quarticPsi54 a b ω c) heq
      simpa using hs
    have hval := congrArg (· (1 : ℂ)) hD0
    dsimp only [D, evalWordList5, ts, a, b, ω] at hval
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_add,
      map_smul, hamiltonianOp_sub_energyLevel_quarticWord (by norm_num : (1 : ℂ) ≠ 0),
      Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, mul_zero, zero_smul, SmoothPlane.coe_add,
      SmoothPlane.coe_smul, SmoothPlane.coe_zero, quarticWord_unit_zero_one,
      quarticWord_unit_one_one] at hval
    have hexp : psiZero 1 (quarticF 1 1) 1 ≠ 0 := by simp [psiZero_apply, Complex.exp_ne_zero]
    have hcoeff : ((339 / 131072 : ℂ) * c) * psiZero 1 (quarticF 1 1) 1 = 0 := by
      push_cast at hval; linear_combination hval
    have hc0 : (339 / 131072 : ℂ) * c = 0 := (mul_eq_zero.mp hcoeff).resolve_right hexp
    exact hc_ne ((mul_eq_zero.mp hc0).resolve_left (by norm_num))
  have h54_pair : polarPairing (quarticPsi5 a b ω c 4) (quarticPsi55Printed a b ω c) ≠ 0 := by
    rw [polarPairing_eq_polarBilinear_of_p2TOp
        (p2TOp_quarticPsi5 (c := c) (by simp [a]) (by simp [b]) (by simp [ω])
          (Complex.ofReal_im _) 4),
      hdiff, ← quarticPsi5_five a b ω c,
      polarBilinear_add_right (by simp [a]) (isPolyGaussian_quarticPsi5 a b ω c 4)
        (isPolyGaussian_quarticPsi5 a b ω c 5) hpgD,
      polarBilinear_quarticPsi5_eq (by simp [a]) (by simp [b]) ω c (by decide) le_rfl,
      ite_eq_right (by decide), zero_add]
    have h4D : polarBilinear (quarticPsi5 a b ω c 4) D = -(93 / 131072 : ℂ) := by
      dsimp only [D, a, b, ω]
      rw [quarticPsi5_eq_evalWordList5 1 1 1 c (by decide) (by decide), polarBilinear_smul_left,
        polarBilinear_smul_right,
        polarBilinear_evalWordList5_left (by norm_num) 1 1 _
          (isPolyGaussian_evalWordList5 1 1 1 ts)]
      dsimp only [quarticPsi5Terms, quarticPsi5Terms4]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        polarBilinear_evalWordList5_right (a := 1) (by norm_num) 1 1
          (isPolyGaussian_quarticWord 1 1 1 _ _), ts]
      simp (disch := decide) only
        [polarBilinear_quarticWord_eq_zero_of_lt_left (a := 1) (by norm_num) 1 1]
      simp (disch := decide) only [polarBilinear_quarticWord_table5 (a := 1) (by norm_num) 1 1]
      simp only [Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceAdd, Nat.descFactorial_succ,
        Nat.descFactorial_zero, quarticKernelTable_simps5, and_self, ↓reduceIte, mul_zero,
        add_zero, zero_add]
      have hc1 : c ^ 2 * ((Real.pi : ℂ) / 2) = 16 ^ 5 := by simpa [a, b] using hc_norm
      calc _ = (-93 / (131072 * 16 ^ 5) : ℂ) * (c ^ 2 * ((Real.pi : ℂ) / 2)) := by
            push_cast; ring
        _ = -(93 / 131072 : ℂ) := by rw [hc1]; norm_num
    rw [h4D]; norm_num
  have h55_self : polarPairing (quarticPsi55Printed a b ω c) (quarticPsi55Printed a b ω c) ≠ 0 := by
    rw [polarPairing_eq_polarBilinear_of_p2TOp
        (p2TOp_quarticPsi55Printed (by simp [a]) (by simp [b]) (by simp [ω])
          (Complex.ofReal_im _)),
      hdiff, ← quarticPsi5_five a b ω c,
      polarBilinear_add_left (by simp [a]) (isPolyGaussian_quarticPsi5 a b ω c 5) hpgD
        (isPolyGaussian_add (isPolyGaussian_quarticPsi5 a b ω c 5) hpgD),
      polarBilinear_add_right (by simp [a]) (isPolyGaussian_quarticPsi5 a b ω c 5)
        (isPolyGaussian_quarticPsi5 a b ω c 5) hpgD,
      polarBilinear_add_right (by simp [a]) hpgD (isPolyGaussian_quarticPsi5 a b ω c 5) hpgD]
    have h55_55 : polarBilinear (quarticPsi5 a b ω c 5) (quarticPsi5 a b ω c 5) = 0 := by
      rw [polarBilinear_quarticPsi5_eq (by simp [a]) (by simp [b]) ω c le_rfl le_rfl]
      exact ite_eq_right (by decide)
    have hDD : polarBilinear D D = 0 := by
      dsimp only [D, a, b, ω]
      rw [polarBilinear_smul_left, polarBilinear_smul_right,
        polarBilinear_evalWordList5_left (by norm_num) 1 1 _
          (isPolyGaussian_evalWordList5 1 1 1 ts)]
      simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        polarBilinear_evalWordList5_right (a := 1) (by norm_num) 1 1
          (isPolyGaussian_quarticWord 1 1 1 _ _)]
      simp (disch := decide) only
        [polarBilinear_quarticWord_eq_zero_of_lt_left (a := 1) (by norm_num) 1 1,
        mul_zero, add_zero]
    have hD55 : polarBilinear D (quarticPsi5 a b ω c 5) = -(3 / 131072 : ℂ) := by
      dsimp only [D, a, b, ω]
      rw [polarBilinear_smul_left,
        polarBilinear_evalWordList5_left (by norm_num) 1 1 _
          (isPolyGaussian_quarticPsi5 1 1 1 c 5),
        quarticPsi5_five]
      simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp (disch := decide) only
        [polarBilinear_quarticWord_psi55 (a := 1) (b := 1) (by norm_num) (by norm_num) 1 c,
        quarticWordPsi55, mul_zero, zero_mul, add_zero]
      have hc1 : c ^ 2 * ((Real.pi : ℂ) / 2) = 16 ^ 5 := by simpa [a, b] using hc_norm
      calc _ = (-3 / (131072 * 16 ^ 5) : ℂ) * (c ^ 2 * ((Real.pi : ℂ) / 2)) := by ring
        _ = -(3 / 131072 : ℂ) := by rw [hc1]; norm_num
    rw [polarBilinear_symm (quarticPsi5 a b ω c 5) D, h55_55, hDD, hD55]; norm_num
  refine ⟨by simp [a], by simp [a], by simp [b], by simp [b], by simp [ω], Complex.ofReal_im _,
    ?_, h54_step, h54_pair, h55_self⟩
  rw [polarBilinear_quartic_psiZero_self (by simp [a])]; exact hc_norm

/-- Joint non-vacuity of the complete `0 ≤ n ≤ 5` quartic oscillator system: real-parameter
standing hypotheses, Eq. (41) normalization, Jordan chains, full `P₂T` biorthogonality, and the
double-sum series representation Eqs. (40)–(41) hold simultaneously at `a = 1`, `b = 1`,
`ω = 1`. -/
theorem quarticOrderFive_nonvacuous :
    let a : ℂ := 1; let b : ℂ := 1; let ω : ℂ := 1
    let c : ℕ → ℂ := fun n ↦ ((Real.sqrt (2 * (16 : ℝ) ^ n / Real.pi) : ℝ) : ℂ)
    0 < a.re ∧ a.im = 0 ∧ b ≠ 0 ∧ b.im = 0 ∧ ω.im = 0 ∧ (∀ n ≤ 5, (c n).im = 0) ∧
      (∀ n ≤ 5, c n ^ 2 * polarBilinear (psiZero a (quarticF b ω))
        (psiZero a (quarticF b ω)) = (16 * a * b) ^ n) ∧
      (∀ n m, n ≤ 5 → m < n →
        (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1)
          (quarticAllPsi a b ω (c n) n (m + 1)) = quarticAllPsi a b ω (c n) n m) ∧
      (∀ n n' m m', n ≤ 5 → n' ≤ 5 → m ≤ n → m' ≤ n' →
        polarPairing (quarticAllPsi a b ω (c n) n m) (quarticAllPsi a b ω (c n') n' m') =
          if n = n' ∧ m + m' = n then 1 else 0) ∧
      (∀ n m, 1 ≤ n → n ≤ 5 → 1 ≤ m → m ≤ n →
        quarticAllPsi a b ω (c n) n m = quarticAllAnsatzSum a b ω (c n) n m) := by
  intro a b ω c
  have hc_norm : ∀ n ≤ 5, c n ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ n := fun n _ ↦ by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * (16 : ℝ) ^ n / Real.pi)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show c n ^ 2 = ((2 * (16 : ℝ) ^ n / Real.pi : ℝ) : ℂ) by
      simp only [c, ← Complex.ofReal_pow, hsq]]
    push_cast; field_simp [hpi]; simp [a, b]
  exact ⟨by simp [a], by simp [a], by simp [b], by simp [b], by simp [ω],
    fun _ _ ↦ Complex.ofReal_im _,
    fun n hn ↦ by rw [polarBilinear_quartic_psiZero_self (by simp [a])]; exact hc_norm n hn,
    fun n m hn hm ↦
      hamiltonianOp_sub_energyLevel_quarticAllPsi (by simp [a]) (by simp [b]) ω _ hn hm,
    fun n n' m m' hn hn' hm hm' ↦ polarPairing_quartic_biorth (by simp [a]) (by simp [a])
      (by simp [b]) (by simp [b]) (by simp [ω]) (fun _ _ ↦ Complex.ofReal_im _) hc_norm
      hn hn' hm hm',
    fun n m hn hn5 hm hmn ↦ quarticAllPsi_eq_ansatzSum a b ω (c n) hn hn5 hm hmn⟩

end Papers.arxiv_2111_01617
