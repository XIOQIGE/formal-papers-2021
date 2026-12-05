module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel,
   "Estimating and increasing the structural robustness of a network", arXiv:2103.00247,
   https://arxiv.org/abs/2103.00247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Papers.arxiv_2103_00247.NetworkRobustness
public import Papers.arxiv_2103_00247.NonsymmTridiagonal

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Concrete Network Spectral Impact Examples, Circulant Perturbations, and Tridiagonal Projections

This module formalizes the concrete tridiagonal Toeplitz and circulant network examples together
with the synthetic tridiagonal and Toeplitz projection structural theorems from Noschese and
Reichel, *Estimating and increasing the structural robustness of a network*, in Lean with standard
axioms:

1. **Collatz–Wielandt Perron-root enclosures**: two-sided positive-vector Collatz–Wielandt bounds
   (`perronRoot_mem_Icc_of_pos_mulVec`) and a non-dependent rowwise evaluation and enclosure API for
   `zeroDiagTridiag` (`zeroDiagTridiag_succ_succ_mulVec_apply`,
   `perronRoot_zeroDiagTridiag_mem_Icc`).
2. **Symmetric `25 × 25` tridiagonal Toeplitz network**: `ex21Matrix`, its Perron root
   `2 cos(π / 26)` and tight rational enclosure, middle-edge `(12, 13)` vs. boundary-edge `(0, 1)`
   undirected perturbations at `ε = 1 / 10`, exact first-order approximations `1 / 130` and
   `(1 - cos(π / 13)) / 130`, tight spectral-impact enclosures confirming `0.006214` (refuting the
   transposed digits `0.006241`), and global edge-sensitivity maximality at `(12, 13)`.
3. **Nonsymmetric `25 × 25` facial-mask tridiagonal Toeplitz network**: `ex23Matrix` with
   `t_{-1} = 3 / 2` and `t_1 = 1 / 2`, Perron root `2 √(3 / 4) cos(π / 26)` and rational enclosure,
   symmetrization identity `(1 / 2) • (ex23Matrix + ex23Matrixᵀ) = ex21Matrix`, global maximality of
   directed edge `(11, 12)` for `edgeSensitivityCoeff`, exact first-order approximation `1 / 260`,
   and tight perturbed Perron-root and spectral-impact enclosures.
4. **Nonsymmetric `10 × 10` tridiagonal Toeplitz vs. circulant perturbation**: `ex31Matrix` and
   `ex31Circulant`, rank-2 corner perturbation identity, real `±`-paired spectrum and Perron-root
   enclosure `(0.6068, 0.6069)` for `ex31Matrix`, exact Perron root `11 / 10` and full 10-point
   complex spectrum of `ex31Circulant` with 8 strictly non-real eigenvalues, and strict global
   maximality of the bottom-left entry `(9, 0)` of `Matrix.wilkinsonMatrix ex31Matrix`.
5. **Tridiagonal part extraction and Toeplitz projection**: `tridiagPart`, loop-free nonnegativity,
   Perron-root domination `perronRoot (tridiagPart A) ≤ perronRoot A`, irreducibility preservation
   and strict Perron-root decrease under partial off-diagonal weight reduction versus reducibility
   under complete edge removal, Toeplitz mean preservation, and a concrete `Fin 3` asymmetric
   synthetic network witness (`synthFin3Adj`).

## Main declarations

* `perronRoot_mem_Icc_of_pos_mulVec`, `zeroDiagTridiag_succ_succ_mulVec_apply`,
  `perronRoot_zeroDiagTridiag_mem_Icc`
* `ex21Matrix`, `perronRoot_ex21Matrix`, `perronRoot_ex21Matrix_mem_Ioo`,
  `perronRoot_ex21Matrix_mid_pert_mem_Ioo`, `ex21Matrix_mid_firstOrder_impact`,
  `symmSpectralImpact_ex21Matrix_mid_mem_Ioo`, `symmSpectralImpact_ex21Matrix_mid_lt_erratum`,
  `perronRoot_ex21Matrix_bdry_pert_mem_Ioo`, `symmSpectralImpact_ex21Matrix_bdry_mem_Ioo`,
  `ex21Matrix_bdry_firstOrder_impact`, `ex21Matrix_bdry_firstOrder_mem_Ioo`,
  `symmSpectralImpact_ex21Matrix_bdry_lt_mid`, `symmEdgeSensitivityCoeff_ex21Matrix_le_mid`
* `ex23Matrix`, `perronRoot_ex23Matrix`, `perronRoot_ex23Matrix_mem_Ioo`,
  `symmetrized_ex23Matrix_eq_ex21Matrix`, `edgeSensitivityCoeff_ex23Matrix_le_mid`,
  `ex23Matrix_firstOrder_impact`, `perronRoot_ex23Matrix_pert_mem_Ioo`,
  `spectralImpact_ex23Matrix_mem_Ioo`
* `ex31Matrix`, `ex31Circulant`, `ex31Circulant_eq_add_single`, `perronRoot_ex31Matrix_mem_Ioo`,
  `neg_perronRoot_mem_spectrum_ex31Matrix`, `perronRoot_ex31Circulant`, `ex31CirculantEigval`,
  `spectrum_complex_ex31Circulant`, `ex31CirculantEigval_im_ne_zero`,
  `wilkinsonMatrix_ex31Matrix_lt_bottomLeft`
* `tridiagPart`, `isNetworkAdjMatrix_tridiagPart`, `perronRoot_tridiagPart_le`,
  `tridiagPart_edge_reduce_isIrreducible_and_perronRoot_lt`,
  `not_isIrreducible_tridiagPart_edge_remove`, `synthFin3Adj`, `synthFin3Adj_properties`

## Source correspondence

Corresponds to `paper.tex`:
* Section 2, Example 2.1 (`\label{tridtoep}`, lines 317–348): `ex21Matrix` and its spectral impact,
  first-order sensitivity, and edge-comparison theorems.
* Section 2, Example 2.3 (lines 507–531): `ex23Matrix` and its symmetrization, global edge
  maximizer, exact first-order sensitivity, and perturbed spectral-impact enclosures.
* Section 3.1, Example 3.1 (`\label{circ}`, lines 642–656): `ex31Matrix`, `ex31Circulant`, complex
  spectra, and bottom-left Wilkinson maximizer `wilkinsonMatrix_ex31Matrix_lt_bottomLeft`.
* Section 4.2 (`\label{test_trid}`, `\label{test_tridtoep}`, lines 946–995): `tridiagPart`,
  off-diagonal edge reduction vs. edge removal, Toeplitz projection, and `synthFin3Adj`.

## Formalization notes

In `paper.tex` (`arXiv:2103.00247`, dated `2021-02-27`), Example 2.1
(`\label{tridtoep}`, line 329) reports the relative spectral impact of reducing the middle edge
weights `(13, 14)` and `(14, 13)` by `ε = 0.1` as `0.006241`, whereas from the paper's own rounded
values `ρ(A) = 1.985418` and `ρ(Ã) = 1.973080` (as well as from exact Perron roots) the 6-decimal
value is `(ρ(A) - ρ(Ã)) / ρ(A) ≈ 0.00621419`, i.e., `0.006214` with the last two digits transposed.
The theorems `symmSpectralImpact_ex21Matrix_mid_mem_Ioo` and
`symmSpectralImpact_ex21Matrix_mid_lt_erratum` verify `symmSpectralImpact ex21Matrix 12 13 (1 / 10)
∈ Set.Ioo (62140 / 10 ^ 7) (62145 / 10 ^ 7)` and `< 6241 / 10 ^ 6`.
-/

@[expose] public section

open Set
open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2103_00247

/-! ### 1. Collatz–Wielandt Perron-Root Enclosure and Tridiagonal Perturbation Helpers -/

section CollatzWielandtHelpers

/-- **Collatz–Wielandt two-sided Perron-root enclosure**: if `A` is entrywise nonnegative on a
nonempty finite index type `ι`, `0 ≤ lo`, and `w : ι → ℝ` has strictly positive entries satisfying
`lo * w i ≤ (A *ᵥ w) i` and `(A *ᵥ w) i ≤ hi * w i` for every `i`, then
`lo ≤ Matrix.perronRoot A ∧ Matrix.perronRoot A ≤ hi`. -/
theorem perronRoot_mem_Icc_of_pos_mulVec {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {lo hi : ℝ} (hlo : 0 ≤ lo) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hlow : ∀ i, lo * w i ≤ (A *ᵥ w) i)
    (hhi : ∀ i, (A *ᵥ w) i ≤ hi * w i) :
    lo ≤ Matrix.perronRoot A ∧ Matrix.perronRoot A ≤ hi := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨r, hr0, hspec, _⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hle_spec : ENNReal.ofReal lo ≤ spectralRadius ℂ (A.map Complex.ofReal) :=
    Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA (fun i ↦ (hw i).le)
      (fun h0 ↦ (hw i₀).ne' (congrFun h0 i₀)) hlow
  have hlo_le : lo ≤ Matrix.perronRoot A := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    rw [hspec] at hle_spec
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_spec
    rwa [ENNReal.toReal_ofReal hlo, ENNReal.toReal_ofReal hr0] at hmono
  exact ⟨hlo_le, (Matrix.perronRoot_le_collatzQuotient hA hw).trans
    (Finset.sup'_le _ _ fun i _ ↦ (div_le_iff₀ (hw i)).mpr (hhi i))⟩

/-- Non-dependent rowwise evaluation of `zeroDiagTridiag (m + 2) sub sup *ᵥ w` using `Fin.ofNat`,
avoiding dependent `dite` proof obligations in concrete numerical evaluations. -/
theorem zeroDiagTridiag_succ_succ_mulVec_apply (m : ℕ) (sub sup : Fin (m + 1) → ℝ)
    (w : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :
    (zeroDiagTridiag (m + 2) sub sup *ᵥ w) i =
      (if 0 < i.1 then sub (Fin.ofNat (m + 1) (i.1 - 1)) * w (Fin.ofNat (m + 2) (i.1 - 1))
       else 0) +
      (if i.1 + 1 < m + 2 then sup (Fin.ofNat (m + 1) i.1) * w (Fin.ofNat (m + 2) (i.1 + 1))
       else 0) := by
  rw [zeroDiagTridiag_mulVec_apply]; congr 1
  · by_cases h2 : 0 < i.1
    · rw [dite_eq_left h2, ite_eq_left_iff.mpr fun hc ↦ (hc h2).elim,
        (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm :
          (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) = Fin.ofNat (m + 1) (i.1 - 1)),
        (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm :
          (⟨i.1 - 1, by omega⟩ : Fin (m + 2)) = Fin.ofNat (m + 2) (i.1 - 1))]
    · simp [h2]
  · by_cases h1 : i.1 + 1 < m + 2
    · rw [dite_eq_left h1, ite_eq_left_iff.mpr fun hc ↦ (hc h1).elim,
        (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm :
          (⟨i.1, by omega⟩ : Fin (m + 1)) = Fin.ofNat (m + 1) i.1),
        (Fin.ext (Nat.mod_eq_of_lt h1).symm :
          (⟨i.1 + 1, h1⟩ : Fin (m + 2)) = Fin.ofNat (m + 2) (i.1 + 1))]
    · simp [h1]

/-- Rowwise Collatz–Wielandt enclosure for `zeroDiagTridiag (m + 2) sub sup` against a positive
weight vector `w : Fin (m + 2) → ℝ`. -/
theorem perronRoot_zeroDiagTridiag_mem_Icc {m : ℕ} {sub sup : Fin (m + 1) → ℝ}
    (hsub : ∀ i, 0 ≤ sub i) (hsup : ∀ i, 0 ≤ sup i) {lo hi : ℝ} (hlo : 0 ≤ lo)
    {w : Fin (m + 2) → ℝ} (hw : ∀ i, 0 < w i)
    (hlow : ∀ i : Fin (m + 2),
      lo * w i ≤
        (if 0 < i.1 then sub (Fin.ofNat (m + 1) (i.1 - 1)) * w (Fin.ofNat (m + 2) (i.1 - 1))
         else 0) +
        (if i.1 + 1 < m + 2 then sup (Fin.ofNat (m + 1) i.1) * w (Fin.ofNat (m + 2) (i.1 + 1))
         else 0))
    (hhi : ∀ i : Fin (m + 2),
      (if 0 < i.1 then sub (Fin.ofNat (m + 1) (i.1 - 1)) * w (Fin.ofNat (m + 2) (i.1 - 1))
       else 0) +
      (if i.1 + 1 < m + 2 then sup (Fin.ofNat (m + 1) i.1) * w (Fin.ofNat (m + 2) (i.1 + 1))
       else 0) ≤ hi * w i) :
    lo ≤ Matrix.perronRoot (zeroDiagTridiag (m + 2) sub sup) ∧
      Matrix.perronRoot (zeroDiagTridiag (m + 2) sub sup) ≤ hi :=
  perronRoot_mem_Icc_of_pos_mulVec (zeroDiagTridiag_nonneg hsub hsup) hlo hw
    (fun i ↦ by rw [zeroDiagTridiag_succ_succ_mulVec_apply]; exact hlow i)
    (fun i ↦ by rw [zeroDiagTridiag_succ_succ_mulVec_apply]; exact hhi i)

private lemma perturbedAdj_zeroDiagTridiag_superdiag {n : ℕ} (sub sup : Fin (n - 1) → ℝ)
    (m : Fin (n - 1)) (ε : ℝ) :
    perturbedAdj (zeroDiagTridiag n sub sup) ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ ε =
      zeroDiagTridiag n sub (fun p ↦ if p.1 = m.1 then (1 - ε) * sup m else sup p) := by
  ext i j
  rw [perturbedAdj_apply, zeroDiagTridiag_superdiag, zeroDiagTridiag_apply, zeroDiagTridiag_apply]
  by_cases h1 : i.1 + 1 = j.1
  · have hiff : (i = ⟨m.1, by omega⟩ ∧ j = ⟨m.1 + 1, by omega⟩) ↔ i.1 = m.1 :=
      ⟨fun h ↦ congrArg Fin.val h.1, fun hi ↦ ⟨Fin.ext hi, Fin.ext (by dsimp; omega)⟩⟩
    rw [dite_eq_left h1, dite_eq_left h1]; simp only [hiff]
  · have hn : ¬(i = ⟨m.1, by omega⟩ ∧ j = ⟨m.1 + 1, by omega⟩) := by
      rintro ⟨hi, hj⟩; have := congrArg Fin.val hi; have := congrArg Fin.val hj; dsimp at *; omega
    simp [h1, hn]

private lemma perturbedAdj_zeroDiagTridiag_subdiag {n : ℕ} (sub sup : Fin (n - 1) → ℝ)
    (m : Fin (n - 1)) (ε : ℝ) :
    perturbedAdj (zeroDiagTridiag n sub sup) ⟨m.1 + 1, by omega⟩ ⟨m.1, by omega⟩ ε =
      zeroDiagTridiag n (fun p ↦ if p.1 = m.1 then (1 - ε) * sub m else sub p) sup := by
  ext i j
  rw [perturbedAdj_apply, zeroDiagTridiag_subdiag, zeroDiagTridiag_apply, zeroDiagTridiag_apply]
  by_cases h1 : i.1 + 1 = j.1
  · have hn : ¬(i = ⟨m.1 + 1, by omega⟩ ∧ j = ⟨m.1, by omega⟩) := by
      rintro ⟨hi, hj⟩; have := congrArg Fin.val hi; have := congrArg Fin.val hj; dsimp at *; omega
    simp [h1, hn]
  · by_cases h2 : j.1 + 1 = i.1
    · have hiff : (i = ⟨m.1 + 1, by omega⟩ ∧ j = ⟨m.1, by omega⟩) ↔ j.1 = m.1 :=
        ⟨fun h ↦ congrArg Fin.val h.2, fun hj ↦ ⟨Fin.ext (by dsimp; omega), Fin.ext hj⟩⟩
      rw [dite_eq_right h1, dite_eq_right h1, dite_eq_left h2, dite_eq_left h2]; simp only [hiff]
    · have hn : ¬(i = ⟨m.1 + 1, by omega⟩ ∧ j = ⟨m.1, by omega⟩) := by
        rintro ⟨hi, hj⟩; have := congrArg Fin.val hi; have := congrArg Fin.val hj; dsimp at *; omega
      simp [h1, h2, hn]

private lemma symmPerturbedAdj_symmTridiagToeplitz_edge {n : ℕ} (σ : ℝ) (m : Fin (n - 1))
    (ε : ℝ) :
    symmPerturbedAdj (symmTridiagToeplitz n σ) ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ ε =
      zeroDiagTridiag n
        (fun p ↦ if p.1 = m.1 then (1 - ε) * σ else σ)
        (fun p ↦ if p.1 = m.1 then (1 - ε) * σ else σ) := by
  have h2step : symmPerturbedAdj (symmTridiagToeplitz n σ) ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ ε =
      perturbedAdj (perturbedAdj (symmTridiagToeplitz n σ) ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ ε)
        ⟨m.1 + 1, by omega⟩ ⟨m.1, by omega⟩ ε := by
    ext i j; simp only [symmPerturbedAdj_apply, perturbedAdj_apply]
    by_cases h1 : i = ⟨m.1 + 1, by omega⟩ ∧ j = ⟨m.1, by omega⟩
    · rcases h1 with ⟨hi, hj⟩; simp [hi, hj]; ring
    · by_cases h2 : i = ⟨m.1, by omega⟩ ∧ j = ⟨m.1 + 1, by omega⟩
      · rcases h2 with ⟨hi, hj⟩; simp [hi, hj]; ring
      · simp [h1, h2]
  rw [h2step, symmTridiagToeplitz_def, tridiagToeplitz_def, perturbedAdj_zeroDiagTridiag_superdiag,
    perturbedAdj_zeroDiagTridiag_subdiag]

end CollatzWielandtHelpers

/-! ### 2. Symmetric `25 × 25` Tridiagonal Toeplitz Network -/

section SymmetricToeplitzExample

/-- The `25 × 25` symmetric zero-diagonal tridiagonal Toeplitz adjacency matrix with unit edge
weights. -/
def ex21Matrix : Matrix (Fin 25) (Fin 25) ℝ := symmTridiagToeplitz 25 1

/-- Definitional expansion of `ex21Matrix`. -/
theorem ex21Matrix_def : ex21Matrix = symmTridiagToeplitz 25 1 := rfl

/-- `ex21Matrix` is a loop-free nonnegative network adjacency matrix. -/
theorem isNetworkAdjMatrix_ex21Matrix : IsNetworkAdjMatrix ex21Matrix :=
  ⟨symmTridiagToeplitz_nonneg zero_le_one, tridiagToeplitz_diag 25 1 1⟩

/-- `ex21Matrix` is symmetric. -/
theorem isSymm_ex21Matrix : ex21Matrix.IsSymm := isSymm_symmTridiagToeplitz 25 1

/-- `ex21Matrix` is irreducible. -/
theorem isIrreducible_ex21Matrix : ex21Matrix.IsIrreducible :=
  isIrreducible_symmTridiagToeplitz (by decide) zero_lt_one

/-- Exact trigonometric formula `Matrix.perronRoot ex21Matrix = 2 * Real.cos (Real.pi / 26)`. -/
theorem perronRoot_ex21Matrix :
    Matrix.perronRoot ex21Matrix = 2 * Real.cos (Real.pi / 26) := by
  rw [ex21Matrix_def, perronRoot_symmTridiagToeplitz (by decide) zero_le_one]; norm_num

private def ex21Weight (i : Fin 25) : ℝ :=
  match i.1 with
  | 0 => 12053668 | 1 => 23931566 | 2 => 35460489 | 3 => 46472317 | 4 => 56806475 | 5 => 66312266
  | 6 => 74851075 | 7 => 82298387 | 8 => 88545603 | 9 => 93501624 | 10 => 97094182
  | 11 => 99270887 | 12 => 100000000 | 13 => 99270887 | 14 => 97094182 | 15 => 93501624
  | 16 => 88545603 | 17 => 82298387 | 18 => 74851075 | 19 => 66312266 | 20 => 56806475
  | 21 => 46472317 | 22 => 35460489 | 23 => 23931566 | _ => 12053668

private lemma perronRoot_ex21Matrix_tight :
    19854177 / 10 ^ 7 ≤ Matrix.perronRoot ex21Matrix ∧
      Matrix.perronRoot ex21Matrix ≤ 19854178 / 10 ^ 7 := by
  change 19854177 / 10 ^ 7 ≤ Matrix.perronRoot (zeroDiagTridiag 25 (fun _ ↦ 1) (fun _ ↦ 1)) ∧
    Matrix.perronRoot (zeroDiagTridiag 25 (fun _ ↦ 1) (fun _ ↦ 1)) ≤ 19854178 / 10 ^ 7
  refine perronRoot_zeroDiagTridiag_mem_Icc (m := 23) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (by norm_num) (w := ex21Weight) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp [ex21Weight, Fin.ofNat] <;> norm_num
  · intro i; fin_cases i <;> dsimp [ex21Weight, Fin.ofNat] <;> norm_num
  · intro i; fin_cases i <;> dsimp [ex21Weight, Fin.ofNat] <;> norm_num

/-- Tight rational Collatz–Wielandt enclosure of `Matrix.perronRoot ex21Matrix` (`≈ 1.985418`). -/
theorem perronRoot_ex21Matrix_mem_Ioo :
    Matrix.perronRoot ex21Matrix ∈ Ioo (19854175 / 10 ^ 7) (19854180 / 10 ^ 7) :=
  ⟨by linarith [perronRoot_ex21Matrix_tight.1], by linarith [perronRoot_ex21Matrix_tight.2]⟩

/-- Zero-diagonal tridiagonal representation of the middle-edge undirected perturbation
`symmPerturbedAdj ex21Matrix 12 13 (1 / 10)` (1-indexed edge `(13, 14)`). -/
theorem symmPerturbedAdj_ex21Matrix_mid_eq :
    symmPerturbedAdj ex21Matrix 12 13 (1 / 10) =
      zeroDiagTridiag 25
        (fun p ↦ if p.1 = 12 then 9 / 10 else 1)
        (fun p ↦ if p.1 = 12 then 9 / 10 else 1) := by
  have h := symmPerturbedAdj_symmTridiagToeplitz_edge (n := 25) 1 ⟨12, by decide⟩ (1 / 10)
  norm_num at h; exact h

private def ex21MidWeight (i : Fin 25) : ℝ :=
  match i.1 with
  | 0 => 16394234 | 1 => 32347134 | 2 => 47429250 | 3 => 61234569 | 4 => 73391453 | 5 => 83572638
  | 6 => 91504047 | 7 => 96972166 | 8 => 99829793 | 9 => 100000000 | 10 => 97478206
  | 11 => 92332298 | 12 => 84700803 | 13 => 83099068 | 14 => 87730386 | 15 => 90000000
  | 16 => 89846813 | 17 => 87274949 | 18 => 82353642 | 19 => 75215375 | 20 => 66052308
  | 21 => 55111112 | 22 => 42686325 | 23 => 29112421 | _ => 14754810

private lemma perronRoot_ex21Matrix_mid_pert_tight :
    19730799 / 10 ^ 7 ≤ Matrix.perronRoot (symmPerturbedAdj ex21Matrix 12 13 (1 / 10)) ∧
      Matrix.perronRoot (symmPerturbedAdj ex21Matrix 12 13 (1 / 10)) ≤ 19730801 / 10 ^ 7 := by
  rw [symmPerturbedAdj_ex21Matrix_mid_eq]
  refine perronRoot_zeroDiagTridiag_mem_Icc (m := 23)
    (fun i ↦ by split_ifs <;> norm_num) (fun i ↦ by split_ifs <;> norm_num)
    (by norm_num) (w := ex21MidWeight) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp [ex21MidWeight, Fin.ofNat] <;> norm_num
  · intro i; fin_cases i <;> dsimp [ex21MidWeight, Fin.ofNat] <;> norm_num
  · intro i; fin_cases i <;> dsimp [ex21MidWeight, Fin.ofNat] <;> norm_num

/-- Tight rational Collatz–Wielandt enclosure of the middle-edge perturbed Perron root
`Matrix.perronRoot (symmPerturbedAdj ex21Matrix 12 13 (1 / 10))` (`≈ 1.973080`). -/
theorem perronRoot_ex21Matrix_mid_pert_mem_Ioo :
    Matrix.perronRoot (symmPerturbedAdj ex21Matrix 12 13 (1 / 10)) ∈
      Ioo (19730795 / 10 ^ 7) (19730805 / 10 ^ 7) :=
  ⟨by linarith [perronRoot_ex21Matrix_mid_pert_tight.1],
    by linarith [perronRoot_ex21Matrix_mid_pert_tight.2]⟩

private lemma symmTridiagEdgeProd_25_mid :
    symmTridiagEdgeProd 25 ⟨12, by decide⟩ = Real.cos (Real.pi / 26) := by
  have h2 := two_mul_symmTridiagEdgeProd 25 ⟨12, by decide⟩
  have harg : (2 * ((⟨12, by decide⟩ : Fin 24).1 : ℝ) + 3) * Real.pi / (((25 : ℕ) : ℝ) + 1) =
      Real.pi / 26 + Real.pi := by dsimp; norm_num; ring
  have h26 : ((25 : ℕ) : ℝ) + 1 = 26 := by norm_num
  rw [harg, Real.cos_add_pi, h26] at h2; linarith

private lemma symmTridiagEdgeProd_25_mid_left :
    symmTridiagEdgeProd 25 ⟨11, by decide⟩ = Real.cos (Real.pi / 26) := by
  have h2 := two_mul_symmTridiagEdgeProd 25 ⟨11, by decide⟩
  have harg : (2 * ((⟨11, by decide⟩ : Fin 24).1 : ℝ) + 3) * Real.pi / (((25 : ℕ) : ℝ) + 1) =
      Real.pi - Real.pi / 26 := by dsimp; norm_num; ring
  have h26 : ((25 : ℕ) : ℝ) + 1 = 26 := by norm_num
  rw [harg, Real.cos_pi_sub, h26] at h2; linarith

private lemma symmTridiagEdgeProd_25_le_mid (i : Fin 24) :
    symmTridiagEdgeProd 25 i ≤ symmTridiagEdgeProd 25 ⟨12, by decide⟩ := by
  rw [symmTridiagEdgeProd_25_mid]
  have h2 := two_mul_symmTridiagEdgeProd 25 i
  have h26 : ((25 : ℕ) : ℝ) + 1 = 26 := by norm_num
  rw [h26] at h2
  suffices hcos : -Real.cos (Real.pi / 26) ≤ Real.cos ((2 * (i.1 : ℝ) + 3) * Real.pi / 26) by
    linarith
  rw [show -Real.cos (Real.pi / 26) = Real.cos (25 * Real.pi / 26) by
    rw [show 25 * Real.pi / 26 = Real.pi - Real.pi / 26 by ring, Real.cos_pi_sub]]
  by_cases hi : i.1 ≤ 11
  · have hiR : (i.1 : ℝ) ≤ 11 := by exact_mod_cast hi
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
  · set j : ℕ := 23 - i.1
    have hj_le : (j : ℝ) ≤ 11 := by exact_mod_cast (by omega : j ≤ 11)
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hij : (i.1 : ℝ) = 23 - (j : ℝ) := by
      have hR : (i.1 : ℝ) + (j : ℝ) = 23 := by exact_mod_cast (by omega : i.1 + j = 23)
      linarith
    rw [show (2 * (i.1 : ℝ) + 3) * Real.pi / 26 =
        -((2 * (j : ℝ) + 3) * Real.pi / 26) + 2 * Real.pi by rw [hij]; ring,
      Real.cos_add_two_pi, Real.cos_neg]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])

/-- Exact rational value `1 / 130` of the first-order relative spectral impact approximation for the
middle undirected edge `(12, 13)` of `ex21Matrix` at `ε = 1 / 10`. -/
theorem ex21Matrix_mid_firstOrder_impact :
    symmEdgeSensitivityCoeff ex21Matrix 12 13 * (1 / 10) / Matrix.perronRoot ex21Matrix =
      1 / 130 := by
  have hcos_pos : 0 < Real.cos (Real.pi / 26) := by
    linarith [perronRoot_ex21Matrix_tight.1, perronRoot_ex21Matrix]
  have he12 : ex21Matrix 12 13 = 1 := by norm_num [ex21Matrix_def, symmTridiagToeplitz_apply]
  have hpv := perronVec_symmTridiagToeplitz (n := 25) (by decide) zero_lt_one
  have h26 : ((25 : ℕ) : ℝ) + 1 = 26 := by norm_num
  have hcoeff : symmEdgeSensitivityCoeff ex21Matrix 12 13 =
      (2 / 13 : ℝ) * Real.cos (Real.pi / 26) := by
    rw [symmEdgeSensitivityCoeff_def, he12, ex21Matrix_def, hpv, h26]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsq : Real.sqrt (2 / 26) * Real.sqrt (2 / 26) = 1 / 13 := by
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    have hprod : symmTridiagPerronVec 25 12 * symmTridiagPerronVec 25 13 =
        Real.cos (Real.pi / 26) := symmTridiagEdgeProd_25_mid
    calc 2 * 1 * (Real.sqrt (2 / 26) * symmTridiagPerronVec 25 12) *
            (Real.sqrt (2 / 26) * symmTridiagPerronVec 25 13)
        = 2 * (Real.sqrt (2 / 26) * Real.sqrt (2 / 26)) *
            (symmTridiagPerronVec 25 12 * symmTridiagPerronVec 25 13) := by ring
      _ = (2 / 13 : ℝ) * Real.cos (Real.pi / 26) := by rw [hsq, hprod]; ring
  rw [hcoeff, perronRoot_ex21Matrix]
  have hc_ne : Real.cos (Real.pi / 26) ≠ 0 := hcos_pos.ne'
  field_simp [hc_ne]; norm_num

/-- Decimal enclosure `(0.0076920, 0.0076924)` of the middle-edge first-order approximation
`1 / 130` (`≈ 0.007692`). -/
theorem ex21Matrix_mid_firstOrder_mem_Ioo :
    symmEdgeSensitivityCoeff ex21Matrix 12 13 * (1 / 10) / Matrix.perronRoot ex21Matrix ∈
      Ioo (76920 / 10 ^ 7) (76924 / 10 ^ 7) := by
  rw [ex21Matrix_mid_firstOrder_impact]; constructor <;> norm_num

/-- Tight enclosure `(0.0062140, 0.0062145)` of `symmSpectralImpact ex21Matrix 12 13 (1 / 10)`
establishing the 6-decimal value `0.006214`. -/
theorem symmSpectralImpact_ex21Matrix_mid_mem_Ioo :
    symmSpectralImpact ex21Matrix 12 13 (1 / 10) ∈ Ioo (62140 / 10 ^ 7) (62145 / 10 ^ 7) := by
  obtain ⟨hρ_lo, hρ_hi⟩ := perronRoot_ex21Matrix_tight
  obtain ⟨hp_lo, hp_hi⟩ := perronRoot_ex21Matrix_mid_pert_tight
  have hρ_pos : 0 < Matrix.perronRoot ex21Matrix := by linarith
  rw [symmSpectralImpact_def]
  exact ⟨(lt_div_iff₀ hρ_pos).mpr (by linarith), (div_lt_iff₀ hρ_pos).mpr (by linarith)⟩

/-- Upper bound `symmSpectralImpact ex21Matrix 12 13 (1 / 10) < 6241 / 10 ^ 6` refuting the
transposed decimal digits `0.006241`. -/
theorem symmSpectralImpact_ex21Matrix_mid_lt_erratum :
    symmSpectralImpact ex21Matrix 12 13 (1 / 10) < 6241 / 10 ^ 6 := by
  linarith [symmSpectralImpact_ex21Matrix_mid_mem_Ioo.2]

/-- Zero-diagonal tridiagonal representation of the boundary-edge undirected perturbation
`symmPerturbedAdj ex21Matrix 0 1 (1 / 10)` (1-indexed edge `(1, 2)`). -/
theorem symmPerturbedAdj_ex21Matrix_bdry_eq :
    symmPerturbedAdj ex21Matrix 0 1 (1 / 10) =
      zeroDiagTridiag 25
        (fun p ↦ if p.1 = 0 then 9 / 10 else 1)
        (fun p ↦ if p.1 = 0 then 9 / 10 else 1) := by
  have h := symmPerturbedAdj_symmTridiagToeplitz_edge (n := 25) 1 ⟨0, by decide⟩ (1 / 10)
  rw [show (1 - (1 / 10 : ℝ)) * 1 = 9 / 10 by norm_num] at h; exact h

private def ex21BdryWeight (i : Fin 25) : ℝ :=
  match i.1 with
  | 0 => 9267200 | 1 => 20439895 | 2 => 32233845 | 3 => 43546073 | 4 => 54207524 | 5 => 64058867
  | 6 => 72952876 | 7 => 80756636 | 8 => 87353522 | 9 => 92644947 | 10 => 96551832
  | 11 => 99015790 | 12 => 100000000 | 13 => 99489752 | 14 => 97492672 | 15 => 94038605
  | 16 => 89179170 | 17 => 82986991 | 18 => 75554607 | 19 => 66993090 | 20 => 57430391
  | 21 => 47009418 | 22 => 35885910 | 23 => 24226101 | _ => 12204244

private lemma perronRoot_ex21Matrix_bdry_pert_tight :
    19850552 / 10 ^ 7 ≤ Matrix.perronRoot (symmPerturbedAdj ex21Matrix 0 1 (1 / 10)) ∧
      Matrix.perronRoot (symmPerturbedAdj ex21Matrix 0 1 (1 / 10)) ≤ 19850557 / 10 ^ 7 := by
  rw [symmPerturbedAdj_ex21Matrix_bdry_eq]
  refine perronRoot_zeroDiagTridiag_mem_Icc (m := 23)
    (fun i ↦ by split_ifs <;> norm_num) (fun i ↦ by split_ifs <;> norm_num)
    (by norm_num) (w := ex21BdryWeight) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp [ex21BdryWeight, Fin.ofNat] <;> norm_num
  · intro i; fin_cases i <;> dsimp [ex21BdryWeight, Fin.ofNat] <;> norm_num
  · intro i; fin_cases i <;> dsimp [ex21BdryWeight, Fin.ofNat] <;> norm_num

/-- Tight rational Collatz–Wielandt enclosure of the boundary-edge perturbed Perron root
`Matrix.perronRoot (symmPerturbedAdj ex21Matrix 0 1 (1 / 10))` (`≈ 1.985055`). -/
theorem perronRoot_ex21Matrix_bdry_pert_mem_Ioo :
    Matrix.perronRoot (symmPerturbedAdj ex21Matrix 0 1 (1 / 10)) ∈
      Ioo (19850545 / 10 ^ 7) (19850565 / 10 ^ 7) :=
  ⟨by linarith [perronRoot_ex21Matrix_bdry_pert_tight.1],
    by linarith [perronRoot_ex21Matrix_bdry_pert_tight.2]⟩

/-- Tight enclosure `(0.0001815, 0.0001835)` of `symmSpectralImpact ex21Matrix 0 1 (1 / 10)`
(`≈ 0.000182`). -/
theorem symmSpectralImpact_ex21Matrix_bdry_mem_Ioo :
    symmSpectralImpact ex21Matrix 0 1 (1 / 10) ∈ Ioo (1815 / 10 ^ 7) (1835 / 10 ^ 7) := by
  obtain ⟨hρ_lo, hρ_hi⟩ := perronRoot_ex21Matrix_tight
  obtain ⟨hp_lo, hp_hi⟩ := perronRoot_ex21Matrix_bdry_pert_tight
  have hρ_pos : 0 < Matrix.perronRoot ex21Matrix := by linarith
  rw [symmSpectralImpact_def]
  exact ⟨(lt_div_iff₀ hρ_pos).mpr (by linarith), (div_lt_iff₀ hρ_pos).mpr (by linarith)⟩

/-- Exact closed-form value `(1 - Real.cos (Real.pi / 13)) / 130` of the first-order relative
spectral impact approximation for the boundary undirected edge `(0, 1)` of `ex21Matrix` at
`ε = 1 / 10`. -/
theorem ex21Matrix_bdry_firstOrder_impact :
    symmEdgeSensitivityCoeff ex21Matrix 0 1 * (1 / 10) / Matrix.perronRoot ex21Matrix =
      (1 - Real.cos (Real.pi / 13)) / 130 := by
  have hcos_pos : 0 < Real.cos (Real.pi / 26) := by
    linarith [perronRoot_ex21Matrix_tight.1, perronRoot_ex21Matrix]
  have he01 : ex21Matrix 0 1 = 1 := by norm_num [ex21Matrix_def, symmTridiagToeplitz_apply]
  have hpv := perronVec_symmTridiagToeplitz (n := 25) (by decide) zero_lt_one
  have h26 : ((25 : ℕ) : ℝ) + 1 = 26 := by norm_num
  have hu0 : symmTridiagPerronVec 25 0 = Real.sin (Real.pi / 26) := by
    rw [symmTridiagPerronVec_apply]; norm_num
  have hu1 : symmTridiagPerronVec 25 1 =
      2 * Real.sin (Real.pi / 26) * Real.cos (Real.pi / 26) := by
    have h1val : ((1 : Fin 25).1 : ℝ) = 1 := by norm_num
    have harg : (((1 : Fin 25).1 : ℝ) + 1) * Real.pi / (((25 : ℕ) : ℝ) + 1) =
        2 * (Real.pi / 26) := by rw [h1val, h26]; ring
    rw [symmTridiagPerronVec_apply, harg, Real.sin_two_mul]
  have h2sin : 2 * Real.sin (Real.pi / 26) ^ 2 = 1 - Real.cos (Real.pi / 13) := by
    have hc2 : Real.cos (Real.pi / 13) = 2 * Real.cos (Real.pi / 26) ^ 2 - 1 := by
      rw [show Real.pi / 13 = 2 * (Real.pi / 26) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 26), hc2]
  have hcoeff : symmEdgeSensitivityCoeff ex21Matrix 0 1 =
      (2 / 13 : ℝ) * (1 - Real.cos (Real.pi / 13)) * Real.cos (Real.pi / 26) := by
    rw [symmEdgeSensitivityCoeff_def, he01, ex21Matrix_def, hpv, h26]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsq : Real.sqrt (2 / 26) * Real.sqrt (2 / 26) = 1 / 13 := by
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hu0, hu1]
    calc 2 * 1 * (Real.sqrt (2 / 26) * Real.sin (Real.pi / 26)) *
            (Real.sqrt (2 / 26) * (2 * Real.sin (Real.pi / 26) * Real.cos (Real.pi / 26)))
        = 2 * (Real.sqrt (2 / 26) * Real.sqrt (2 / 26)) *
            (2 * Real.sin (Real.pi / 26) ^ 2) * Real.cos (Real.pi / 26) := by ring
      _ = (2 / 13 : ℝ) * (1 - Real.cos (Real.pi / 13)) * Real.cos (Real.pi / 26) := by
          rw [hsq, h2sin]; ring
  rw [hcoeff, perronRoot_ex21Matrix]
  have hc_ne : Real.cos (Real.pi / 26) ≠ 0 := hcos_pos.ne'
  field_simp [hc_ne]; ring

/-- Tight enclosure `(0.0002235, 0.0002245)` of the boundary-edge first-order approximation
`symmEdgeSensitivityCoeff ex21Matrix 0 1 * (1 / 10) / Matrix.perronRoot ex21Matrix`
(`≈ 0.000224`). -/
theorem ex21Matrix_bdry_firstOrder_mem_Ioo :
    symmEdgeSensitivityCoeff ex21Matrix 0 1 * (1 / 10) / Matrix.perronRoot ex21Matrix ∈
      Ioo (2235 / 10 ^ 7) (2245 / 10 ^ 7) := by
  rw [ex21Matrix_bdry_firstOrder_impact]
  obtain ⟨hρ_lo, hρ_hi⟩ := perronRoot_ex21Matrix_tight
  have hc13 : Real.cos (Real.pi / 13) = Matrix.perronRoot ex21Matrix ^ 2 / 2 - 1 := by
    rw [perronRoot_ex21Matrix, show Real.pi / 13 = 2 * (Real.pi / 26) by ring, Real.cos_two_mul]
    ring
  rw [hc13]; constructor <;> nlinarith

/-- Perturbing the central edge `(12, 13)` produces a strictly larger relative spectral impact than
perturbing the boundary edge `(0, 1)` by the same fraction `ε = 1 / 10`. -/
theorem symmSpectralImpact_ex21Matrix_bdry_lt_mid :
    symmSpectralImpact ex21Matrix 0 1 (1 / 10) <
      symmSpectralImpact ex21Matrix 12 13 (1 / 10) := by
  linarith [symmSpectralImpact_ex21Matrix_bdry_mem_Ioo.2,
    symmSpectralImpact_ex21Matrix_mid_mem_Ioo.1]

/-- Global maximality of the middle undirected edge `(12, 13)` for `symmEdgeSensitivityCoeff` on
`ex21Matrix`. -/
theorem symmEdgeSensitivityCoeff_ex21Matrix_le_mid (h k : Fin 25) :
    symmEdgeSensitivityCoeff ex21Matrix h k ≤ symmEdgeSensitivityCoeff ex21Matrix 12 13 := by
  have hpv := perronVec_symmTridiagToeplitz (n := 25) (by decide) zero_lt_one
  set c : ℝ := Real.sqrt (2 / (((25 : ℕ) : ℝ) + 1))
  have hc_nn : 0 ≤ 2 * (c * c) := by positivity
  have hmid_pos : 0 < symmEdgeSensitivityCoeff ex21Matrix 12 13 :=
    symmEdgeSensitivityCoeff_pos isIrreducible_ex21Matrix
      (by norm_num [ex21Matrix_def, symmTridiagToeplitz_apply])
  have hmid_val : symmEdgeSensitivityCoeff ex21Matrix 12 13 =
      2 * (c * c) * symmTridiagEdgeProd 25 ⟨12, by decide⟩ := by
    have he12 : ex21Matrix 12 13 = 1 := by norm_num [ex21Matrix_def, symmTridiagToeplitz_apply]
    rw [symmEdgeSensitivityCoeff_def, he12, ex21Matrix_def, hpv]
    change 2 * 1 * (c * symmTridiagPerronVec 25 ⟨12, by decide⟩) *
        (c * symmTridiagPerronVec 25 ⟨13, by decide⟩) =
      2 * (c * c) * (symmTridiagPerronVec 25 ⟨12, by decide⟩ *
        symmTridiagPerronVec 25 ⟨13, by decide⟩)
    ring
  by_cases h1 : h.1 + 1 = k.1
  · have hehk : ex21Matrix h k = 1 := by
      rw [ex21Matrix_def, symmTridiagToeplitz_apply,
        ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inl h1)).elim]
    rw [hmid_val, symmEdgeSensitivityCoeff_def, hehk, ex21Matrix_def, hpv,
      (Fin.ext h1.symm : k = ⟨h.1 + 1, by omega⟩)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show 2 * 1 * (c * symmTridiagPerronVec 25 h) *
        (c * symmTridiagPerronVec 25 ⟨h.1 + 1, by omega⟩) =
        2 * (c * c) * symmTridiagEdgeProd 25 ⟨h.1, by omega⟩ by
      rw [symmTridiagEdgeProd_apply]; ring]
    exact mul_le_mul_of_nonneg_left (symmTridiagEdgeProd_25_le_mid ⟨h.1, by omega⟩) hc_nn
  · by_cases h2 : k.1 + 1 = h.1
    · have hehk : ex21Matrix h k = 1 := by
        rw [ex21Matrix_def, symmTridiagToeplitz_apply,
          ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inr h2)).elim]
      rw [hmid_val, symmEdgeSensitivityCoeff_def, hehk, ex21Matrix_def, hpv,
        (Fin.ext h2.symm : h = ⟨k.1 + 1, by omega⟩)]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show 2 * 1 * (c * symmTridiagPerronVec 25 ⟨k.1 + 1, by omega⟩) *
          (c * symmTridiagPerronVec 25 k) =
          2 * (c * c) * symmTridiagEdgeProd 25 ⟨k.1, by omega⟩ by
        rw [symmTridiagEdgeProd_apply]; ring]
      exact mul_le_mul_of_nonneg_left (symmTridiagEdgeProd_25_le_mid ⟨k.1, by omega⟩) hc_nn
    · have hehk : ex21Matrix h k = 0 := by
        rw [ex21Matrix_def, symmTridiagToeplitz_apply]; simp [h1, h2]
      rw [symmEdgeSensitivityCoeff_def, hehk]; simp [hmid_pos.le]

end SymmetricToeplitzExample

/-! ### 3. Nonsymmetric `25 × 25` Facial-Mask Tridiagonal Toeplitz Network -/

section NonsymmetricToeplitzExample

/-- The `25 × 25` nonsymmetric zero-diagonal tridiagonal Toeplitz adjacency matrix with subdiagonal
weight `3 / 2` and superdiagonal weight `1 / 2`. -/
noncomputable def ex23Matrix : Matrix (Fin 25) (Fin 25) ℝ := tridiagToeplitz 25 (3 / 2) (1 / 2)

/-- Definitional expansion of `ex23Matrix`. -/
theorem ex23Matrix_def : ex23Matrix = tridiagToeplitz 25 (3 / 2) (1 / 2) := rfl

/-- `ex23Matrix` is a loop-free nonnegative network adjacency matrix. -/
theorem isNetworkAdjMatrix_ex23Matrix : IsNetworkAdjMatrix ex23Matrix :=
  ⟨tridiagToeplitz_nonneg (by norm_num) (by norm_num), tridiagToeplitz_diag 25 (3 / 2) (1 / 2)⟩

/-- `ex23Matrix` is not symmetric. -/
theorem not_isSymm_ex23Matrix : ¬ ex23Matrix.IsSymm := by
  intro hsymm
  have h01 := hsymm.apply (0 : Fin 25) 1
  norm_num [ex23Matrix_def, tridiagToeplitz_apply] at h01

/-- `ex23Matrix` is irreducible. -/
theorem isIrreducible_ex23Matrix : ex23Matrix.IsIrreducible :=
  isIrreducible_tridiagToeplitz (by decide) (by norm_num) (by norm_num)

/-- Exact Perron-root formula
`Matrix.perronRoot ex23Matrix = 2 * Real.sqrt (3 / 4) * Real.cos (Real.pi / 26)`. -/
theorem perronRoot_ex23Matrix :
    Matrix.perronRoot ex23Matrix = 2 * Real.sqrt (3 / 4) * Real.cos (Real.pi / 26) := by
  rw [ex23Matrix_def, perronRoot_tridiagToeplitz (by decide) (by norm_num) (by norm_num)]; norm_num

private lemma perronRoot_ex23Matrix_tight :
    17194221 / 10 ^ 7 ≤ Matrix.perronRoot ex23Matrix ∧
      Matrix.perronRoot ex23Matrix ≤ 17194223 / 10 ^ 7 := by
  obtain ⟨h21_lo, h21_hi⟩ := perronRoot_ex21Matrix_tight
  have hrel : Matrix.perronRoot ex23Matrix = Real.sqrt (3 / 4) * Matrix.perronRoot ex21Matrix := by
    rw [perronRoot_ex23Matrix, perronRoot_ex21Matrix]; ring
  have hsq : Matrix.perronRoot ex23Matrix ^ 2 = (3 / 4 : ℝ) * Matrix.perronRoot ex21Matrix ^ 2 := by
    rw [hrel, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnn : 0 ≤ Matrix.perronRoot ex23Matrix := Matrix.perronRoot_nonneg _
  constructor <;> nlinarith

/-- Tight rational enclosure `(1.719421, 1.719423)` of `Matrix.perronRoot ex23Matrix`
(`≈ 1.719422`). -/
theorem perronRoot_ex23Matrix_mem_Ioo :
    Matrix.perronRoot ex23Matrix ∈ Ioo (1719421 / 10 ^ 6) (1719423 / 10 ^ 6) :=
  ⟨by linarith [perronRoot_ex23Matrix_tight.1], by linarith [perronRoot_ex23Matrix_tight.2]⟩

/-- Symmetrizing `ex23Matrix` recovers `ex21Matrix`. -/
theorem symmetrized_ex23Matrix_eq_ex21Matrix :
    (1 / 2 : ℝ) • (ex23Matrix + ex23Matrixᵀ) = ex21Matrix := by
  rw [ex23Matrix_def, symmetrized_tridiagToeplitz, ex21Matrix_def]; congr 1; norm_num

private lemma tridiagToeplitz_raw_superdiag {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (i : Fin (n - 1)) :
    b * nonsymmTridiagLeftVec n a b ⟨i.1, by omega⟩ *
        nonsymmTridiagRightVec n a b ⟨i.1 + 1, by omega⟩ =
      Real.sqrt (a * b) * symmTridiagEdgeProd n i := by
  have ha_ne : a ≠ 0 := ha.ne'
  have hb_ne : b ≠ 0 := hb.ne'
  have ht : b * Real.sqrt (a / b) = Real.sqrt (a * b) := by
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    have hdiv : b / Real.sqrt b = Real.sqrt b :=
      (div_eq_iff (Real.sqrt_pos.mpr hb).ne').mpr (Real.mul_self_sqrt hb.le).symm
    calc b * (Real.sqrt a / Real.sqrt b) = (b / Real.sqrt b) * Real.sqrt a := by ring
      _ = Real.sqrt a * Real.sqrt b := by rw [hdiv, mul_comm]
  rw [nonsymmTridiagLeftVec_apply, nonsymmTridiagRightVec_apply, symmTridiagEdgeProd_apply,
    symmTridiagPerronVec_apply, symmTridiagPerronVec_apply]
  set p : ℝ := ((i.1 : ℝ) + 1) / 2
  have hcancel : (b / a) ^ p * (a / b) ^ p = 1 := by
    rw [← Real.mul_rpow (div_nonneg hb.le ha.le) (div_nonneg ha.le hb.le),
      show (b / a) * (a / b) = 1 by field_simp, Real.one_rpow]
  dsimp only
  rw [show (((i.1 + 1 : ℕ) : ℝ) + 1) / 2 = p + 1 / 2 by dsimp [p]; push_cast; ring,
    Real.rpow_add (div_pos ha hb), ← Real.sqrt_eq_rpow]
  calc b * ((b / a) ^ p * Real.sin (((i.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) *
          ((a / b) ^ p * Real.sqrt (a / b) *
            Real.sin ((((i.1 + 1 : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)))
      = ((b / a) ^ p * (a / b) ^ p) * (b * Real.sqrt (a / b)) *
          (Real.sin (((i.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) *
            Real.sin ((((i.1 + 1 : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by ring
    _ = _ := by rw [hcancel, one_mul, ht]

private lemma tridiagToeplitz_raw_edge_weight {n : ℕ} {tSub tSup : ℝ} (hSub : 0 < tSub)
    (hSup : 0 < tSup) (h k : Fin n) :
    tridiagToeplitz n tSub tSup h k * nonsymmTridiagLeftVec n tSub tSup h *
        nonsymmTridiagRightVec n tSub tSup k =
      if h₁ : h.1 + 1 = k.1 then
        Real.sqrt (tSub * tSup) * symmTridiagEdgeProd n ⟨h.1, by omega⟩
      else if h₂ : k.1 + 1 = h.1 then
        Real.sqrt (tSub * tSup) * symmTridiagEdgeProd n ⟨k.1, by omega⟩
      else 0 := by
  by_cases h1 : h.1 + 1 = k.1
  · rw [dite_eq_left h1, tridiagToeplitz_apply, ite_eq_left_iff.mpr fun hc ↦ (hc h1).elim,
      congrArg (nonsymmTridiagRightVec n tSub tSup) (Fin.ext h1.symm : k = ⟨h.1 + 1, by omega⟩),
      ← tridiagToeplitz_raw_superdiag hSub hSup ⟨h.1, by omega⟩]
  · rw [dite_eq_right h1]
    by_cases h2 : k.1 + 1 = h.1
    · rw [dite_eq_left h2, tridiagToeplitz_apply, ite_eq_right_iff.mpr fun hc ↦ (h1 hc).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc h2).elim,
        congrArg (nonsymmTridiagLeftVec n tSub tSup) (Fin.ext h2.symm : h = ⟨k.1 + 1, by omega⟩)]
      have hl : nonsymmTridiagLeftVec n tSub tSup ⟨k.1 + 1, by omega⟩ =
          nonsymmTridiagRightVec n tSup tSub ⟨k.1 + 1, by omega⟩ :=
        congrFun (nonsymmTridiagLeftVec_eq_rightVec_swap n tSub tSup) _
      have hr : nonsymmTridiagRightVec n tSub tSup k =
          nonsymmTridiagLeftVec n tSup tSub ⟨k.1, by omega⟩ :=
        (congrFun (nonsymmTridiagLeftVec_eq_rightVec_swap n tSup tSub) k).symm
      rw [hl, hr, show tSub * nonsymmTridiagRightVec n tSup tSub ⟨k.1 + 1, by omega⟩ *
          nonsymmTridiagLeftVec n tSup tSub ⟨k.1, by omega⟩ =
        tSub * nonsymmTridiagLeftVec n tSup tSub ⟨k.1, by omega⟩ *
          nonsymmTridiagRightVec n tSup tSub ⟨k.1 + 1, by omega⟩ by ring,
        tridiagToeplitz_raw_superdiag hSup hSub ⟨k.1, by omega⟩, mul_comm tSup tSub]
    · rw [dite_eq_right h2, tridiagToeplitz_apply, ite_eq_right_iff.mpr fun hc ↦ (h1 hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (h2 hc).elim, zero_mul, zero_mul]

/-- Global maximality of directed edge `(11, 12)` (1-indexed `(12, 13)`) for
`edgeSensitivityCoeff ex23Matrix`. -/
theorem edgeSensitivityCoeff_ex23Matrix_le_mid (h k : Fin 25) :
    edgeSensitivityCoeff ex23Matrix h k ≤ edgeSensitivityCoeff ex23Matrix 11 12 := by
  have hSub : (0 : ℝ) < 3 / 2 := by norm_num
  have hSup : (0 : ℝ) < 1 / 2 := by norm_num
  have hpu := perronVec_tridiagToeplitz (n := 25) (by decide) hSub hSup
  have hpv := perronVec_tridiagToeplitz_transpose (n := 25) (by decide) hSub hSup
  set cu := (Real.sqrt (nonsymmTridiagRightVec 25 (3 / 2) (1 / 2) ⬝ᵥ
      nonsymmTridiagRightVec 25 (3 / 2) (1 / 2)))⁻¹
  set cv := (Real.sqrt (nonsymmTridiagLeftVec 25 (3 / 2) (1 / 2) ⬝ᵥ
      nonsymmTridiagLeftVec 25 (3 / 2) (1 / 2)))⁻¹
  have hc_nn : 0 ≤ cv * cu := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hfactor (p q : Fin 25) : edgeSensitivityCoeff ex23Matrix p q =
      (cv * cu) * (tridiagToeplitz 25 (3 / 2) (1 / 2) p q *
        nonsymmTridiagLeftVec 25 (3 / 2) (1 / 2) p *
        nonsymmTridiagRightVec 25 (3 / 2) (1 / 2) q) := by
    rw [edgeSensitivityCoeff_def, ex23Matrix_def, hpu, hpv]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfactor h k, hfactor 11 12]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  rw [tridiagToeplitz_raw_edge_weight hSub hSup h k,
    tridiagToeplitz_raw_edge_weight hSub hSup 11 12,
    dite_eq_left (by decide : (11 : Fin 25).1 + 1 = (12 : Fin 25).1)]
  have h11_eq : (⟨(11 : Fin 25).1, by decide⟩ : Fin 24) = ⟨11, by decide⟩ := rfl
  rw [h11_eq, symmTridiagEdgeProd_25_mid_left, ← symmTridiagEdgeProd_25_mid]
  by_cases h1 : h.1 + 1 = k.1
  · rw [dite_eq_left h1]
    exact mul_le_mul_of_nonneg_left (symmTridiagEdgeProd_25_le_mid ⟨h.1, by omega⟩)
      (Real.sqrt_nonneg _)
  · rw [dite_eq_right h1]
    by_cases h2 : k.1 + 1 = h.1
    · rw [dite_eq_left h2]
      exact mul_le_mul_of_nonneg_left (symmTridiagEdgeProd_25_le_mid ⟨k.1, by omega⟩)
        (Real.sqrt_nonneg _)
    · rw [dite_eq_right h2]
      exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg
        (symmTridiagPerronVec_pos _).le (symmTridiagPerronVec_pos _).le)

/-- Exact rational value `1 / 260` of the first-order relative spectral impact approximation
`edgeSensitivityCoeff ex23Matrix 11 12 * perronCondNumber ex23Matrix * (1 / 10) /
Matrix.perronRoot ex23Matrix`. -/
theorem ex23Matrix_firstOrder_impact :
    edgeSensitivityCoeff ex23Matrix 11 12 * perronCondNumber ex23Matrix * (1 / 10) /
        Matrix.perronRoot ex23Matrix =
      1 / 260 := by
  have hSub : (0 : ℝ) < 3 / 2 := by norm_num
  have hSup : (0 : ℝ) < 1 / 2 := by norm_num
  have hpu := perronVec_tridiagToeplitz (n := 25) (by decide) hSub hSup
  have hpv := perronVec_tridiagToeplitz_transpose (n := 25) (by decide) hSub hSup
  set u := nonsymmTridiagRightVec 25 (3 / 2) (1 / 2)
  set v := nonsymmTridiagLeftVec 25 (3 / 2) (1 / 2)
  have hu_pos : 0 < u ⬝ᵥ u := Finset.sum_pos
    (fun k _ ↦ mul_pos (nonsymmTridiagRightVec_pos hSub hSup k)
      (nonsymmTridiagRightVec_pos hSub hSup k)) Finset.univ_nonempty
  have hv_pos : 0 < v ⬝ᵥ v := Finset.sum_pos
    (fun k _ ↦ mul_pos (nonsymmTridiagLeftVec_pos hSub hSup k)
      (nonsymmTridiagLeftVec_pos hSub hSup k)) Finset.univ_nonempty
  have hcvu_ne : (Real.sqrt (v ⬝ᵥ v))⁻¹ * (Real.sqrt (u ⬝ᵥ u))⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr hv_pos).ne')
      (inv_ne_zero (Real.sqrt_pos.mpr hu_pos).ne')
  have hvu_dot : v ⬝ᵥ u = 13 := by
    rw [dotProduct_nonsymmTridiagLeftVec_rightVec 25 hSub hSup,
      dotProduct_symmTridiagPerronVec_self, ite_eq_right_iff.mpr (by decide)]; norm_num
  have hprod_cond : edgeSensitivityCoeff ex23Matrix 11 12 * perronCondNumber ex23Matrix =
      (tridiagToeplitz 25 (3 / 2) (1 / 2) 11 12 * v 11 * u 12) / 13 := by
    rw [edgeSensitivityCoeff_def, perronCondNumber_def, ex23Matrix_def, hpu, hpv,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvu_dot]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show tridiagToeplitz 25 (3 / 2) (1 / 2) 11 12 * ((Real.sqrt (v ⬝ᵥ v))⁻¹ * v 11) *
        ((Real.sqrt (u ⬝ᵥ u))⁻¹ * u 12) *
        (1 / ((Real.sqrt (v ⬝ᵥ v))⁻¹ * ((Real.sqrt (u ⬝ᵥ u))⁻¹ * 13))) =
      (((Real.sqrt (v ⬝ᵥ v))⁻¹ * (Real.sqrt (u ⬝ᵥ u))⁻¹) *
        (tridiagToeplitz 25 (3 / 2) (1 / 2) 11 12 * v 11 * u 12)) /
        (((Real.sqrt (v ⬝ᵥ v))⁻¹ * (Real.sqrt (u ⬝ᵥ u))⁻¹) * 13) by ring]
    exact mul_div_mul_left _ _ hcvu_ne
  have hraw : tridiagToeplitz 25 (3 / 2) (1 / 2) 11 12 * v 11 * u 12 =
      Real.sqrt (3 / 4) * Real.cos (Real.pi / 26) := by
    change tridiagToeplitz 25 (3 / 2) (1 / 2) 11 12 *
        nonsymmTridiagLeftVec 25 (3 / 2) (1 / 2) 11 *
        nonsymmTridiagRightVec 25 (3 / 2) (1 / 2) 12 = _
    rw [tridiagToeplitz_raw_edge_weight hSub hSup 11 12,
      dite_eq_left (by decide : (11 : Fin 25).1 + 1 = (12 : Fin 25).1),
      show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 by norm_num]
    exact congrArg (Real.sqrt (3 / 4) * ·) symmTridiagEdgeProd_25_mid_left
  have hs_ne : Real.sqrt (3 / 4) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc_ne : Real.cos (Real.pi / 26) ≠ 0 :=
    (by linarith [perronRoot_ex21Matrix_tight.1, perronRoot_ex21Matrix] :
      0 < Real.cos (Real.pi / 26)).ne'
  rw [hprod_cond, hraw, perronRoot_ex23Matrix]; field_simp [hs_ne, hc_ne]; norm_num

/-- Decimal enclosure `(0.0038460, 0.0038463)` of the first-order approximation `1 / 260`
(`≈ 0.003846`) for `ex23Matrix`. -/
theorem ex23Matrix_firstOrder_mem_Ioo :
    edgeSensitivityCoeff ex23Matrix 11 12 * perronCondNumber ex23Matrix * (1 / 10) /
        Matrix.perronRoot ex23Matrix ∈
      Ioo (38460 / 10 ^ 7) (38463 / 10 ^ 7) := by
  rw [ex23Matrix_firstOrder_impact]; constructor <;> norm_num

private def ex23PertWeight (i : Fin 25) : ℝ :=
  match i.1 with
  | 0 => 1482631 | 1 => 5080526 | 2 => 12961531 | 3 => 29173659 | 4 => 61084691 | 5 => 121797741
  | 6 => 234109863 | 7 => 436830304 | 8 => 794555435 | 9 => 1412209688 | 10 => 2455548173
  | 11 => 4177790110 | 12 => 7721528509 | 13 => 13925967032 | 14 => 24555481734
  | 15 => 42366290629 | 16 => 71509989133 | 17 => 117944182089 | 18 => 189628988973
  | 19 => 295968511518 | 20 => 445307397019 | 21 => 638027916810 | 22 => 850406056987
  | 23 => 1000000000000 | _ => 875478671669

private lemma perronRoot_ex23Matrix_pert_tight :
    17133478 / 10 ^ 7 ≤ Matrix.perronRoot (perturbedAdj ex23Matrix 11 12 (1 / 10)) ∧
      Matrix.perronRoot (perturbedAdj ex23Matrix 11 12 (1 / 10)) ≤ 17133488 / 10 ^ 7 := by
  have heq : perturbedAdj ex23Matrix 11 12 (1 / 10) =
      zeroDiagTridiag 25 (fun _ ↦ 3 / 2) (fun p ↦ if p.1 = 11 then 9 / 20 else 1 / 2) := by
    have h := perturbedAdj_zeroDiagTridiag_superdiag (n := 25)
      (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 2) ⟨11, by decide⟩ (1 / 10)
    norm_num at h; exact h
  rw [heq]
  refine perronRoot_zeroDiagTridiag_mem_Icc (m := 23)
    (fun _ ↦ by norm_num) (fun _ ↦ by split_ifs <;> norm_num)
    (by norm_num) (w := ex23PertWeight) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp [ex23PertWeight, Fin.ofNat] <;> norm_num
  · intro i; fin_cases i <;> dsimp [ex23PertWeight, Fin.ofNat] <;> norm_num
  · intro i; fin_cases i <;> dsimp [ex23PertWeight, Fin.ofNat] <;> norm_num

/-- Tight rational Collatz–Wielandt enclosure of
`Matrix.perronRoot (perturbedAdj ex23Matrix 11 12 (1 / 10))` (`≈ 1.713348`). -/
theorem perronRoot_ex23Matrix_pert_mem_Ioo :
    Matrix.perronRoot (perturbedAdj ex23Matrix 11 12 (1 / 10)) ∈
      Ioo (17133475 / 10 ^ 7) (17133490 / 10 ^ 7) :=
  ⟨by linarith [perronRoot_ex23Matrix_pert_tight.1],
    by linarith [perronRoot_ex23Matrix_pert_tight.2]⟩

/-- Tight enclosure `(0.0035315, 0.0035335)` of `spectralImpact ex23Matrix 11 12 (1 / 10)`
(`≈ 0.003532`). -/
theorem spectralImpact_ex23Matrix_mem_Ioo :
    spectralImpact ex23Matrix 11 12 (1 / 10) ∈ Ioo (35315 / 10 ^ 7) (35335 / 10 ^ 7) := by
  obtain ⟨hρ_lo, hρ_hi⟩ := perronRoot_ex23Matrix_tight
  obtain ⟨hp_lo, hp_hi⟩ := perronRoot_ex23Matrix_pert_tight
  have hρ_pos : 0 < Matrix.perronRoot ex23Matrix := by linarith
  rw [spectralImpact_def]
  exact ⟨(lt_div_iff₀ hρ_pos).mpr (by linarith), (div_lt_iff₀ hρ_pos).mpr (by linarith)⟩

end NonsymmetricToeplitzExample

/-! ### 4. Nonsymmetric `10 × 10` Tridiagonal Toeplitz vs. Circulant Perturbation -/

section CirculantExample

/-- The `10 × 10` nonsymmetric tridiagonal Toeplitz matrix with subdiagonal weight `1 / 10` and
superdiagonal weight `1`. -/
noncomputable def ex31Matrix : Matrix (Fin 10) (Fin 10) ℝ := tridiagToeplitz 10 (1 / 10) 1

/-- Definitional expansion of `ex31Matrix`. -/
theorem ex31Matrix_def : ex31Matrix = tridiagToeplitz 10 (1 / 10) 1 := rfl

/-- The `10 × 10` row-circulant matrix obtained from `ex31Matrix` by adding corner entries `1` at
`(9, 0)` (1-indexed `(10, 1)`) and `1 / 10` at `(0, 9)` (1-indexed `(1, 10)`). -/
noncomputable def ex31Circulant : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.rowCirculant (fun j : Fin 10 ↦ if j.1 = 1 then (1 : ℝ) else if j.1 = 9 then (1 / 10 : ℝ)
    else 0)

/-- Definitional expansion of `ex31Circulant`. -/
theorem ex31Circulant_def :
    ex31Circulant =
      Matrix.rowCirculant (fun j : Fin 10 ↦
        if j.1 = 1 then (1 : ℝ) else if j.1 = 9 then (1 / 10 : ℝ) else 0) := rfl

/-- Exact corner-perturbation identity decomposing `ex31Circulant` as `ex31Matrix` plus `1` at
`(9, 0)` and `1 / 10` at `(0, 9)`. -/
theorem ex31Circulant_eq_add_single :
    ex31Circulant =
      ex31Matrix + Matrix.single 9 0 (1 : ℝ) + Matrix.single 0 9 (1 / 10 : ℝ) := by
  ext i j
  rw [ex31Circulant_def, Matrix.rowCirculant_apply, Matrix.add_apply, Matrix.add_apply,
    ex31Matrix_def, tridiagToeplitz_apply, Matrix.single_apply, Matrix.single_apply,
    congrArg Fin.val (Fin.sub_def j i)]
  have h90 : (9 = i ∧ 0 = j) ↔ (i.1 = 9 ∧ j.1 = 0) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by subst h1; rfl, by subst h2; rfl⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩⟩
  have h09 : (0 = i ∧ 9 = j) ↔ (i.1 = 0 ∧ j.1 = 9) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by subst h1; rfl, by subst h2; rfl⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩⟩
  simp only [h90, h09]
  split_ifs <;> norm_num <;> omega

/-- `ex31Matrix` is a loop-free nonnegative network adjacency matrix. -/
theorem isNetworkAdjMatrix_ex31Matrix : IsNetworkAdjMatrix ex31Matrix :=
  ⟨tridiagToeplitz_nonneg (by norm_num) zero_le_one, tridiagToeplitz_diag 10 (1 / 10) 1⟩

/-- `ex31Matrix` is irreducible. -/
theorem isIrreducible_ex31Matrix : ex31Matrix.IsIrreducible :=
  isIrreducible_tridiagToeplitz (by decide) (by norm_num) zero_lt_one

/-- Every complex eigenvalue of `ex31Matrix` is real and paired with its negation. -/
theorem ex31Matrix_spectrum_real_and_neg_paired {z : ℂ}
    (hz : z ∈ spectrum ℂ (ex31Matrix.map Complex.ofReal)) :
    z.im = 0 ∧ -z ∈ spectrum ℂ (ex31Matrix.map Complex.ofReal) :=
  spectrum_complex_tridiagToeplitz_real_and_neg_paired 10 (by norm_num) zero_le_one hz

/-- Exact Perron-root formula
`Matrix.perronRoot ex31Matrix = 2 * Real.sqrt (1 / 10) * Real.cos (Real.pi / 11)`. -/
theorem perronRoot_ex31Matrix :
    Matrix.perronRoot ex31Matrix = 2 * Real.sqrt (1 / 10) * Real.cos (Real.pi / 11) := by
  rw [ex31Matrix_def, perronRoot_tridiagToeplitz (by decide) (by norm_num) zero_le_one]; norm_num

private def ex31SymmWeight (i : Fin 10) : ℝ :=
  match i.1 with
  | 0 => 2846297 | 1 => 5462003 | 2 => 7635211 | 3 => 9189859 | 4 => 10000000
  | 5 => 10000000 | 6 => 9189859 | 7 => 7635211 | 8 => 5462003 | _ => 2846297

private lemma perronRoot_symm10_tight :
    1918985 / 10 ^ 6 ≤ Matrix.perronRoot (symmTridiagToeplitz 10 1) ∧
      Matrix.perronRoot (symmTridiagToeplitz 10 1) ≤ 1918987 / 10 ^ 6 := by
  change 1918985 / 10 ^ 6 ≤ Matrix.perronRoot (zeroDiagTridiag 10 (fun _ ↦ 1) (fun _ ↦ 1)) ∧
    Matrix.perronRoot (zeroDiagTridiag 10 (fun _ ↦ 1) (fun _ ↦ 1)) ≤ 1918987 / 10 ^ 6
  refine perronRoot_zeroDiagTridiag_mem_Icc (m := 8) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (by norm_num) (w := ex31SymmWeight) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp [ex31SymmWeight, Fin.ofNat] <;> norm_num
  · intro i; fin_cases i <;> dsimp [ex31SymmWeight, Fin.ofNat] <;> norm_num
  · intro i; fin_cases i <;> dsimp [ex31SymmWeight, Fin.ofNat] <;> norm_num

/-- Rational enclosure `(0.6068, 0.6069)` of `Matrix.perronRoot ex31Matrix` (`≈ 0.6`). -/
theorem perronRoot_ex31Matrix_mem_Ioo :
    Matrix.perronRoot ex31Matrix ∈ Ioo (6068 / 10000) (6069 / 10000) := by
  obtain ⟨hlo, hhi⟩ := perronRoot_symm10_tight
  have hs10 : Matrix.perronRoot (symmTridiagToeplitz 10 1) = 2 * Real.cos (Real.pi / 11) := by
    rw [perronRoot_symmTridiagToeplitz (by decide) zero_le_one]; norm_num
  have hrel : Matrix.perronRoot ex31Matrix =
      Real.sqrt (1 / 10) * Matrix.perronRoot (symmTridiagToeplitz 10 1) := by
    rw [perronRoot_ex31Matrix, hs10]; ring
  have hsq : Matrix.perronRoot ex31Matrix ^ 2 =
      (1 / 10 : ℝ) * Matrix.perronRoot (symmTridiagToeplitz 10 1) ^ 2 := by
    rw [hrel, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnn : 0 ≤ Matrix.perronRoot ex31Matrix := Matrix.perronRoot_nonneg _
  constructor <;> nlinarith

/-- `(Matrix.perronRoot ex31Matrix : ℂ)` belongs to the complex spectrum of `ex31Matrix`. -/
theorem perronRoot_mem_spectrum_ex31Matrix :
    (Matrix.perronRoot ex31Matrix : ℂ) ∈ spectrum ℂ (ex31Matrix.map Complex.ofReal) := by
  rw [perronRoot_ex31Matrix, ex31Matrix_def,
    spectrum_complex_tridiagToeplitz 10 (by norm_num) zero_le_one]
  exact ⟨0, by simp [show ((10 : ℝ) + 1) = 11 by norm_num]⟩

/-- `-(Matrix.perronRoot ex31Matrix : ℂ)` belongs to the complex spectrum of `ex31Matrix`, so
`ex31Matrix` has two real eigenvalues of largest magnitude `±perronRoot ex31Matrix`. -/
theorem neg_perronRoot_mem_spectrum_ex31Matrix :
    -(Matrix.perronRoot ex31Matrix : ℂ) ∈ spectrum ℂ (ex31Matrix.map Complex.ofReal) :=
  (ex31Matrix_spectrum_real_and_neg_paired perronRoot_mem_spectrum_ex31Matrix).2

/-- `ex31Circulant` is a loop-free nonnegative network adjacency matrix. -/
theorem isNetworkAdjMatrix_ex31Circulant : IsNetworkAdjMatrix ex31Circulant :=
  ⟨fun i j ↦ by rw [ex31Circulant_def, Matrix.rowCirculant_apply]; split_ifs <;> norm_num,
    fun i ↦ by rw [ex31Circulant_def, Matrix.rowCirculant_apply, sub_self]; norm_num⟩

/-- Exact Perron root `Matrix.perronRoot ex31Circulant = 11 / 10` (`1.1`), certified via the
constant all-ones vector `fun _ ↦ 1`. -/
theorem perronRoot_ex31Circulant : Matrix.perronRoot ex31Circulant = 11 / 10 := by
  have hrow : ex31Circulant *ᵥ (fun _ : Fin 10 ↦ (1 : ℝ)) =
      (11 / 10 : ℝ) • (fun _ : Fin 10 ↦ (1 : ℝ)) := by
    have heig := Matrix.rowCirculant_mulVec_pow (n := 10) (r := (1 : ℝ)) (one_pow 10)
      (fun j : Fin 10 ↦ if j.1 = 1 then (1 : ℝ) else if j.1 = 9 then (1 / 10 : ℝ) else 0)
    simp only [one_pow, Matrix.circulantPoly_eval_one] at heig
    have hsum : (∑ j : Fin 10,
        if j.1 = 1 then (1 : ℝ) else if j.1 = 9 then (1 / 10 : ℝ) else 0) = 11 / 10 := by
      rw [← Finset.sum_subset (s₁ := ({1, 9} : Finset (Fin 10))) (Finset.subset_univ _)
          (fun j _ hj ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [show j.1 ≠ 1 from fun h ↦ hj.1 (Fin.ext h),
              show j.1 ≠ 9 from fun h ↦ hj.2 (Fin.ext h)]),
        Finset.sum_pair (by decide)]
      norm_num
    rwa [hsum] at heig
  have hbds := perronRoot_mem_Icc_of_pos_mulVec isNetworkAdjMatrix_ex31Circulant.nonneg
    (lo := 11 / 10) (hi := 11 / 10) (by norm_num) (w := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (fun i ↦ by rw [congrFun hrow i]; simp) (fun i ↦ by rw [congrFun hrow i]; simp)
  exact le_antisymm hbds.2 hbds.1

/-- Closed-form `k`-th eigenvalue `(11 / 10) cos(2 π k / 10) + (9 / 10) sin(2 π k / 10) I` of
`ex31Circulant` (`k : Fin 10`). -/
noncomputable def ex31CirculantEigval (k : Fin 10) : ℂ :=
  ⟨(11 / 10 : ℝ) * Real.cos (2 * Real.pi * (k.1 : ℝ) / 10),
    (9 / 10 : ℝ) * Real.sin (2 * Real.pi * (k.1 : ℝ) / 10)⟩

/-- Definitional expansion of `ex31CirculantEigval`. -/
theorem ex31CirculantEigval_def (k : Fin 10) :
    ex31CirculantEigval k =
      ⟨(11 / 10 : ℝ) * Real.cos (2 * Real.pi * (k.1 : ℝ) / 10),
        (9 / 10 : ℝ) * Real.sin (2 * Real.pi * (k.1 : ℝ) / 10)⟩ := rfl

/-- Real part of `ex31CirculantEigval k`. -/
@[simp, grind =]
theorem ex31CirculantEigval_re (k : Fin 10) :
    (ex31CirculantEigval k).re = (11 / 10 : ℝ) * Real.cos (2 * Real.pi * (k.1 : ℝ) / 10) := rfl

/-- Imaginary part of `ex31CirculantEigval k`. -/
@[simp, grind =]
theorem ex31CirculantEigval_im (k : Fin 10) :
    (ex31CirculantEigval k).im = (9 / 10 : ℝ) * Real.sin (2 * Real.pi * (k.1 : ℝ) / 10) := rfl

private lemma eval_ex31CirculantPoly_exp (k : Fin 10) :
    (Matrix.circulantPoly (fun j : Fin 10 ↦
        ((if j.1 = 1 then (1 : ℝ) else if j.1 = 9 then (1 / 10 : ℝ) else 0 : ℝ) : ℂ))).eval
      (Complex.exp (2 * ↑Real.pi * Complex.I / 10) ^ (k : ℕ)) = ex31CirculantEigval k := by
  set ω : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / 10)
  have hω : IsPrimitiveRoot ω 10 := by simpa [ω] using Complex.isPrimitiveRoot_exp 10 (by decide)
  set θ : ℝ := 2 * Real.pi * (k.1 : ℝ) / 10
  have hr_eq : ω ^ (k : ℕ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul, show (k.1 : ℂ) * (2 * ↑Real.pi * Complex.I / 10) =
        (θ : ℂ) * Complex.I by dsimp [θ]; push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hr10 : (ω ^ (k : ℕ)) ^ 10 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hr9 : (ω ^ (k : ℕ)) ^ 9 = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    apply mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _) : ω ^ (k : ℕ) ≠ 0)
    rw [← pow_succ', hr10, hr_eq,
      show ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
          ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 * Complex.I ^ 2 by ring,
      Complex.I_sq, show (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 * (-1) =
        ((Real.sin θ ^ 2 + Real.cos θ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Real.sin_sq_add_cos_sq, Complex.ofReal_one]
  rw [Matrix.eval_circulantPoly]
  have hsum : (∑ j : Fin 10,
      ((if j.1 = 1 then (1 : ℝ) else if j.1 = 9 then (1 / 10 : ℝ) else 0 : ℝ) : ℂ) *
        (ω ^ (k : ℕ)) ^ (j : ℕ)) = ω ^ (k : ℕ) + ((1 / 10 : ℝ) : ℂ) * (ω ^ (k : ℕ)) ^ 9 := by
    rw [← Finset.sum_subset (s₁ := ({1, 9} : Finset (Fin 10))) (Finset.subset_univ _)
        (fun j _ hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [show j.1 ≠ 1 from fun h ↦ hj.1 (Fin.ext h),
            show j.1 ≠ 9 from fun h ↦ hj.2 (Fin.ext h)]),
      Finset.sum_pair (by decide)]
    norm_num
  rw [hsum, hr9, hr_eq]
  apply Complex.ext <;>
    simp only [ex31CirculantEigval_re, ex31CirculantEigval_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, θ] <;> ring

/-- Exact complex spectrum of `ex31Circulant` proved via `Matrix.det_rowCirculant_eq_prod_eval` at
the primitive 10th root of unity `Complex.exp (2 * Real.pi * Complex.I / 10)`. -/
theorem spectrum_complex_ex31Circulant :
    spectrum ℂ (ex31Circulant.map Complex.ofReal) = Set.range ex31CirculantEigval := by
  set ω : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / 10)
  have hω : IsPrimitiveRoot ω 10 := by simpa [ω] using Complex.isPrimitiveRoot_exp 10 (by decide)
  ext z
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, ex31Circulant_def, Matrix.map_rowCirculant,
    ← Matrix.rowCirculant_single_one, ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_sub,
    Matrix.det_rowCirculant_eq_prod_eval hω]
  have hprod : (∏ k : Fin 10,
      (Matrix.circulantPoly (z • Pi.single (0 : Fin 10) (1 : ℂ) - fun j : Fin 10 ↦
        ((if j.1 = 1 then (1 : ℝ) else if j.1 = 9 then (1 / 10 : ℝ) else 0 : ℝ) : ℂ))).eval
        (ω ^ (k : ℕ))) = ∏ k : Fin 10, (z - ex31CirculantEigval k) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Matrix.circulantPoly_sub, Polynomial.eval_sub, eval_ex31CirculantPoly_exp k]
    congr 1
    rw [Matrix.eval_circulantPoly, Finset.sum_eq_single 0]
    · simp [Pi.single_eq_same]
    · exact fun j _ hj0 ↦ by simp [Pi.single_eq_of_ne hj0]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  rw [hprod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

/-- `-(11 / 10 : ℂ)` (`-1.1`) belongs to the complex spectrum of `ex31Circulant` (attained at mode
`k = 5`). -/
theorem neg_eleven_tenths_mem_spectrum_ex31Circulant :
    -(11 / 10 : ℂ) ∈ spectrum ℂ (ex31Circulant.map Complex.ofReal) := by
  rw [spectrum_complex_ex31Circulant]
  refine ⟨5, ?_⟩
  apply Complex.ext
  · rw [ex31CirculantEigval_re,
      show 2 * Real.pi * ((5 : Fin 10).1 : ℝ) / 10 = Real.pi by dsimp; ring, Real.cos_pi]; norm_num
  · rw [ex31CirculantEigval_im,
      show 2 * Real.pi * ((5 : Fin 10).1 : ℝ) / 10 = Real.pi by dsimp; ring, Real.sin_pi]; norm_num

/-- The 8 remaining complex eigenvalues (`k ∈ {1, 2, 3, 4, 6, 7, 8, 9}`) of `ex31Circulant` are
strictly non-real: `(ex31CirculantEigval k).im = (9 / 10) * Real.sin (2 * π * k / 10) ≠ 0`. -/
theorem ex31CirculantEigval_im_ne_zero {k : Fin 10} (hk0 : k ≠ 0) (hk5 : k ≠ 5) :
    (ex31CirculantEigval k).im ≠ 0 ∧
      (9 / 10 : ℝ) * Real.sin (2 * Real.pi * (k.1 : ℝ) / 10) ≠ 0 := by
  have hk_ne0 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
  have hk_ne5 : k.1 ≠ 5 := fun h ↦ hk5 (Fin.ext h)
  have hsin_ne : Real.sin (2 * Real.pi * (k.1 : ℝ) / 10) ≠ 0 := by
    by_cases hlt : k.1 < 5
    · have hk_pos : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk_ne0
      have hk_lt5 : (k.1 : ℝ) < 5 := by exact_mod_cast hlt
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    · set m : ℕ := k.1 - 5
      have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm_lt5 : (m : ℝ) < 5 := by exact_mod_cast (by omega : m < 5)
      rw [show 2 * Real.pi * (k.1 : ℝ) / 10 = 2 * Real.pi * (m : ℝ) / 10 + Real.pi by
          rw [show (k.1 : ℝ) = (m : ℝ) + 5 by exact_mod_cast (by omega : k.1 = m + 5)]; ring,
        Real.sin_add_pi, neg_ne_zero]
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have him_ne : (9 / 10 : ℝ) * Real.sin (2 * Real.pi * (k.1 : ℝ) / 10) ≠ 0 :=
    mul_ne_zero (by norm_num) hsin_ne
  exact ⟨him_ne, him_ne⟩

private lemma symmTridiagPerronVec_10_ratio_bounds (k : Fin 9) :
    symmTridiagPerronVec 10 ⟨k.1 + 1, by omega⟩ < 2 * symmTridiagPerronVec 10 ⟨k.1, by omega⟩ ∧
      symmTridiagPerronVec 10 ⟨k.1, by omega⟩ <
        2 * symmTridiagPerronVec 10 ⟨k.1 + 1, by omega⟩ := by
  have hcos_lt : Real.cos (Real.pi / (((10 : ℕ) : ℝ) + 1)) < 1 := by
    rw [show ((10 : ℕ) : ℝ) + 1 = 11 by norm_num]
    calc Real.cos (Real.pi / 11)
        < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by positivity)
      _ = 1 := Real.cos_zero
  have heig := mulVec_symmTridiagPerronVec 10 1
  constructor
  · have hrow := congrFun heig ⟨k.1, by omega⟩
    rw [symmTridiagToeplitz_def, tridiagToeplitz_def, zeroDiagTridiag_mulVec_apply, Pi.smul_apply,
      smul_eq_mul, dite_eq_left (by dsimp; omega : (⟨k.1, by omega⟩ : Fin 10).1 + 1 < 10),
      one_mul] at hrow
    have hleft_nn : 0 ≤ (if h2 : 0 < (⟨k.1, by omega⟩ : Fin 10).1 then
        1 * symmTridiagPerronVec 10 ⟨(⟨k.1, by omega⟩ : Fin 10).1 - 1, by omega⟩ else 0) := by
      split_ifs; exacts [mul_nonneg zero_le_one (symmTridiagPerronVec_pos _).le, le_rfl]
    have hs_pos : 0 < symmTridiagPerronVec 10 ⟨k.1, by omega⟩ := symmTridiagPerronVec_pos _
    nlinarith
  · have hrow := congrFun heig ⟨k.1 + 1, by omega⟩
    rw [symmTridiagToeplitz_def, tridiagToeplitz_def, zeroDiagTridiag_mulVec_apply, Pi.smul_apply,
      smul_eq_mul, dite_eq_left (by dsimp; omega : 0 < (⟨k.1 + 1, by omega⟩ : Fin 10).1),
      one_mul] at hrow
    have hright_nn : 0 ≤ (if h1 : (⟨k.1 + 1, by omega⟩ : Fin 10).1 + 1 < 10 then
        1 * symmTridiagPerronVec 10 ⟨(⟨k.1 + 1, by omega⟩ : Fin 10).1 + 1, by omega⟩ else 0) := by
      split_ifs; exacts [mul_nonneg zero_le_one (symmTridiagPerronVec_pos _).le, le_rfl]
    have hs_pos : 0 < symmTridiagPerronVec 10 ⟨k.1 + 1, by omega⟩ := symmTridiagPerronVec_pos _
    rw [(Fin.ext rfl :
      (⟨(⟨k.1 + 1, by omega⟩ : Fin 10).1 - 1, by omega⟩ : Fin 10) = ⟨k.1, by omega⟩)] at hrow
    nlinarith

private lemma strictAnti_ex31_rightVec :
    StrictAnti (nonsymmTridiagRightVec 10 (1 / 10) 1) := by
  have hneg : StrictMono (fun i : Fin 10 ↦ -nonsymmTridiagRightVec 10 (1 / 10) 1 i) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ neg_lt_neg ?_
    have h2_lt : (2 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h1 := (symmTridiagPerronVec_10_ratio_bounds k).1
    rw [nonsymmTridiagRightVec_apply, nonsymmTridiagRightVec_apply, Fin.val_succ, Fin.val_castSucc]
    set p : ℝ := ((k.1 : ℝ) + 1) / 2
    rw [show ((1 / 10 : ℝ) / 1) ^ ((((k.1 + 1 : ℕ) : ℝ) + 1) / 2) =
        ((1 / 10 : ℝ) / 1) ^ p * (Real.sqrt 10)⁻¹ by
      rw [show (((k.1 + 1 : ℕ) : ℝ) + 1) / 2 = p + 1 / 2 by dsimp [p]; push_cast; ring,
        Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow,
        show (1 / 10 : ℝ) / 1 = 10⁻¹ by norm_num, Real.sqrt_inv]]
    have hp_pos : 0 < ((1 / 10 : ℝ) / 1) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have hsin_pos : 0 < symmTridiagPerronVec 10 ⟨k.1, by omega⟩ := symmTridiagPerronVec_pos _
    have hinv_lt : (Real.sqrt 10)⁻¹ * 2 < 1 :=
      (inv_mul_lt_iff₀ (by positivity)).mpr (by linarith)
    change ((1 / 10 : ℝ) / 1) ^ p * (Real.sqrt 10)⁻¹ *
        symmTridiagPerronVec 10 ⟨k.1 + 1, by omega⟩ <
      ((1 / 10 : ℝ) / 1) ^ p * symmTridiagPerronVec 10 ⟨k.1, by omega⟩
    nlinarith [mul_lt_mul_of_pos_left h1 (mul_pos hp_pos (inv_pos.mpr (by positivity))),
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hinv_lt hp_pos) hsin_pos]
  exact fun _ _ hab ↦ neg_lt_neg_iff.mp (hneg hab)

private lemma strictMono_ex31_leftVec :
    StrictMono (nonsymmTridiagLeftVec 10 (1 / 10) 1) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  have h2_lt : (2 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 := (symmTridiagPerronVec_10_ratio_bounds k).2
  rw [nonsymmTridiagLeftVec_apply, nonsymmTridiagLeftVec_apply, Fin.val_succ, Fin.val_castSucc]
  set p : ℝ := ((k.1 : ℝ) + 1) / 2
  rw [show (1 / (1 / 10 : ℝ)) ^ ((((k.1 + 1 : ℕ) : ℝ) + 1) / 2) =
      (1 / (1 / 10 : ℝ)) ^ p * Real.sqrt 10 by
    rw [show (((k.1 + 1 : ℕ) : ℝ) + 1) / 2 = p + 1 / 2 by dsimp [p]; push_cast; ring,
      Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow, show (1 : ℝ) / (1 / 10) = 10 by norm_num]]
  have hp_pos : 0 < (1 / (1 / 10 : ℝ)) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hsin_pos : 0 < symmTridiagPerronVec 10 ⟨k.1 + 1, by omega⟩ := symmTridiagPerronVec_pos _
  change (1 / (1 / 10 : ℝ)) ^ p * symmTridiagPerronVec 10 ⟨k.1, by omega⟩ <
    (1 / (1 / 10 : ℝ)) ^ p * Real.sqrt 10 * symmTridiagPerronVec 10 ⟨k.1 + 1, by omega⟩
  nlinarith [mul_lt_mul_of_pos_left h2 hp_pos,
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2_lt hp_pos) hsin_pos]

/-- The bottom-left corner `(9, 0)` (1-indexed `(10, 1)`) is the unique strict global maximizer of
the Wilkinson perturbation matrix `Matrix.wilkinsonMatrix ex31Matrix`. -/
theorem wilkinsonMatrix_ex31Matrix_lt_bottomLeft {i j : Fin 10} (hij : (i, j) ≠ (9, 0)) :
    Matrix.wilkinsonMatrix ex31Matrix i j < Matrix.wilkinsonMatrix ex31Matrix 9 0 := by
  have hSub : (0 : ℝ) < 1 / 10 := by norm_num
  have hpu := perronVec_tridiagToeplitz (n := 10) (by decide) hSub zero_lt_one
  have hpv := perronVec_tridiagToeplitz_transpose (n := 10) (by decide) hSub zero_lt_one
  set u := nonsymmTridiagRightVec 10 (1 / 10) 1
  set v := nonsymmTridiagLeftVec 10 (1 / 10) 1
  have hu_dot : 0 < u ⬝ᵥ u := Finset.sum_pos
    (fun k _ ↦ mul_pos (nonsymmTridiagRightVec_pos hSub zero_lt_one k)
      (nonsymmTridiagRightVec_pos hSub zero_lt_one k)) Finset.univ_nonempty
  have hv_dot : 0 < v ⬝ᵥ v := Finset.sum_pos
    (fun k _ ↦ mul_pos (nonsymmTridiagLeftVec_pos hSub zero_lt_one k)
      (nonsymmTridiagLeftVec_pos hSub zero_lt_one k)) Finset.univ_nonempty
  have hc_pos : 0 < (Real.sqrt (v ⬝ᵥ v))⁻¹ * (Real.sqrt (u ⬝ᵥ u))⁻¹ :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hv_dot)) (inv_pos.mpr (Real.sqrt_pos.mpr hu_dot))
  rw [Matrix.wilkinsonMatrix_apply, Matrix.wilkinsonMatrix_apply, ex31Matrix_def, hpu, hpv]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (Real.sqrt (v ⬝ᵥ v))⁻¹ * v i * ((Real.sqrt (u ⬝ᵥ u))⁻¹ * u j) =
      ((Real.sqrt (v ⬝ᵥ v))⁻¹ * (Real.sqrt (u ⬝ᵥ u))⁻¹) * (v i * u j) by ring,
    show (Real.sqrt (v ⬝ᵥ v))⁻¹ * v 9 * ((Real.sqrt (u ⬝ᵥ u))⁻¹ * u 0) =
      ((Real.sqrt (v ⬝ᵥ v))⁻¹ * (Real.sqrt (u ⬝ᵥ u))⁻¹) * (v 9 * u 0) by ring]
  refine mul_lt_mul_of_pos_left ?_ hc_pos
  have hv_pos : 0 < v i := nonsymmTridiagLeftVec_pos hSub zero_lt_one i
  have hu0_pos : 0 < u 0 := nonsymmTridiagRightVec_pos hSub zero_lt_one 0
  have hv9_pos : 0 < v 9 := nonsymmTridiagLeftVec_pos hSub zero_lt_one 9
  have huj_le : u j ≤ u 0 := strictAnti_ex31_rightVec.antitone (Fin.zero_le j)
  by_cases hi9 : i = 9
  · have hj0 : j ≠ 0 := fun hj ↦ hij (Prod.ext hi9 hj)
    subst hi9
    exact mul_lt_mul_of_pos_left (strictAnti_ex31_rightVec (Fin.pos_of_ne_zero hj0)) hv9_pos
  · calc v i * u j ≤ v i * u 0 := mul_le_mul_of_nonneg_left huj_le hv_pos.le
      _ < v 9 * u 0 := mul_lt_mul_of_pos_right
          (strictMono_ex31_leftVec (lt_of_le_of_ne (Fin.le_last i) hi9)) hu0_pos

end CirculantExample

/-! ### 5. Tridiagonal Part Extraction, Edge Reduction vs. Removal, and Synthetic Witness -/

section SyntheticTridiagonalProjection

/-- Zero-diagonal tridiagonal part of an `n × n` real matrix `A`, retaining only the first
subdiagonal and first superdiagonal entries of `A`. -/
def tridiagPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  zeroDiagTridiag n
    (fun i ↦ A ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩)
    (fun i ↦ A ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)

/-- Definitional expansion of `tridiagPart`. -/
theorem tridiagPart_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    tridiagPart A = zeroDiagTridiag n
      (fun i ↦ A ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩)
      (fun i ↦ A ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) := rfl

/-- Entrywise evaluation of `tridiagPart A`. -/
@[simp, grind =]
theorem tridiagPart_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    tridiagPart A i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then A i j else 0 := by
  rw [tridiagPart_def, zeroDiagTridiag_apply]
  by_cases h1 : i.1 + 1 = j.1
  · rw [dite_eq_left h1, ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inl h1)).elim]
    exact congrArg₂ A (Fin.ext rfl) (Fin.ext h1)
  · by_cases h2 : j.1 + 1 = i.1
    · rw [dite_eq_right h1, dite_eq_left h2, ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inr h2)).elim]
      exact congrArg₂ A (Fin.ext h2) (Fin.ext rfl)
    · simp [h1, h2]

/-- For any entrywise nonnegative matrix `A`, `tridiagPart A` is a loop-free nonnegative network
adjacency matrix. -/
theorem isNetworkAdjMatrix_tridiagPart {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : IsNetworkAdjMatrix (tridiagPart A) :=
  ⟨zeroDiagTridiag_nonneg (fun _ ↦ hA _ _) (fun _ ↦ hA _ _),
    fun i ↦ zeroDiagTridiag_diag _ _ i⟩

/-- Entrywise upper bound `tridiagPart A i j ≤ A i j` for any entrywise nonnegative matrix `A`. -/
theorem tridiagPart_le_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) : tridiagPart A i j ≤ A i j := by
  rw [tridiagPart_apply]; split_ifs; exacts [le_rfl, hA i j]

/-- Extracting the zero-diagonal tridiagonal part of an entrywise nonnegative matrix does not
increase its Perron root. -/
theorem perronRoot_tridiagPart_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : Matrix.perronRoot (tridiagPart A) ≤ Matrix.perronRoot A :=
  perronRoot_le_of_edgeWeight_le (isNetworkAdjMatrix_tridiagPart hA).nonneg
    (tridiagPart_le_of_nonneg hA)

/-- If `tridiagPart A` is irreducible (`2 ≤ n`), reducing the weight of any first-subdiagonal or
first-superdiagonal edge `(h, k)` by fraction `ε ∈ (0, 1)` (leaving a smaller positive weight)
preserves irreducibility and strictly decreases `Matrix.perronRoot`. -/
theorem tridiagPart_edge_reduce_isIrreducible_and_perronRoot_lt {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hirr : (tridiagPart A).IsIrreducible) {h k : Fin n}
    (hadj : h.1 + 1 = k.1 ∨ k.1 + 1 = h.1) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    (perturbedAdj (tridiagPart A) h k ε).IsIrreducible ∧
      Matrix.perronRoot (perturbedAdj (tridiagPart A) h k ε) <
        Matrix.perronRoot (tridiagPart A) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hedge_pos : 0 < tridiagPart A h k := by
    refine lt_of_le_of_ne (hirr.nonneg h k) fun h0 ↦ ?_
    have hzero : A h k = 0 := by
      have := h0.symm
      rwa [tridiagPart_apply, ite_eq_left_iff.mpr fun hc ↦ (hc hadj).elim] at this
    have hirr' := hirr; rw [tridiagPart_def] at hirr'
    rcases hadj with h1 | h2
    · exact not_isIrreducible_zeroDiagTridiag_of_zero_edge hn ⟨h.1, by omega⟩
        (Or.inr (by dsimp; rwa [← (Fin.ext h1 : (⟨h.1 + 1, by omega⟩ : Fin n) = k)] at hzero))
        hirr'
    · exact not_isIrreducible_zeroDiagTridiag_of_zero_edge hn ⟨k.1, by omega⟩
        (Or.inl (by dsimp; rwa [← (Fin.ext h2 : (⟨k.1 + 1, by omega⟩ : Fin n) = h)] at hzero))
        hirr'
  refine ⟨isIrreducible_perturbedAdj hirr h k hε.2,
    perronRoot_lt_of_edgeWeight_lt hirr
      (perturbedAdj_nonneg hirr.nonneg h k hε.2.le)
      (perturbedAdj_le h k hedge_pos.le hε.1.le) (h := h) (k := k) ?_⟩
  rw [perturbedAdj_apply, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨rfl, rfl⟩).elim]
  nlinarith [hε.1, hedge_pos]

/-- Setting any first-subdiagonal or first-superdiagonal edge weight of `tridiagPart A` to zero
(`ε = 1` in `perturbedAdj`) breaks irreducibility when `2 ≤ n`. -/
theorem not_isIrreducible_tridiagPart_edge_remove {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {h k : Fin n} (hadj : h.1 + 1 = k.1 ∨ k.1 + 1 = h.1) :
    ¬ (perturbedAdj (tridiagPart A) h k 1).IsIrreducible := by
  rcases hadj with h1 | h2
  · rw [(Fin.ext h1.symm : k = ⟨h.1 + 1, by omega⟩), tridiagPart_def,
      perturbedAdj_zeroDiagTridiag_superdiag (n := n) _ _ ⟨h.1, by omega⟩ 1]
    exact not_isIrreducible_zeroDiagTridiag_of_zero_edge hn ⟨h.1, by omega⟩ (Or.inr (by simp))
  · rw [(Fin.ext h2.symm : h = ⟨k.1 + 1, by omega⟩), tridiagPart_def,
      perturbedAdj_zeroDiagTridiag_subdiag (n := n) _ _ ⟨k.1, by omega⟩ 1]
    exact not_isIrreducible_zeroDiagTridiag_of_zero_edge hn ⟨k.1, by omega⟩ (Or.inl (by simp))

/-- `tridiagPart A` preserves both `subdiagMean` and `superdiagMean`, so projecting `tridiagPart A`
onto `zeroDiagTridiagToeplitzSubspace n` agrees with `tridiagToeplitzProj A`. -/
@[simp, grind =]
theorem tridiagToeplitzProj_tridiagPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    tridiagToeplitzProj (tridiagPart A) = tridiagToeplitzProj A := by
  have hsub : subdiagMean (tridiagPart A) = subdiagMean A := by
    rw [subdiagMean_def, subdiagMean_def]
    refine congrArg (· / _) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [tridiagPart_apply, ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inr rfl)).elim]
  have hsup : superdiagMean (tridiagPart A) = superdiagMean A := by
    rw [superdiagMean_def, superdiagMean_def]
    refine congrArg (· / _) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [tridiagPart_apply, ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inl rfl)).elim]
  rw [tridiagToeplitzProj_def, tridiagToeplitzProj_def, hsub, hsup]

/-- Concrete asymmetric `3 × 3` network adjacency matrix with positive off-tridiagonal entry
`(0, 2)` and distinct subdiagonal `(1, 3)` and superdiagonal `(2, 4)` weights. -/
def synthFin3Adj : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => 2 | 0, 2 => 1 | 1, 0 => 1 | 1, 2 => 4 | 2, 1 => 3 | _, _ => 0

/-- Definitional expansion of `synthFin3Adj`. -/
theorem synthFin3Adj_def :
    synthFin3Adj =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 1 => 2 | 0, 2 => 1 | 1, 0 => 1 | 1, 2 => 4 | 2, 1 => 3 | _, _ => 0 := rfl

/-- Complete structural witness on `Fin 3` for tridiagonal part extraction, edge removal vs.
halving, and tridiagonal Toeplitz orthogonal projection: `synthFin3Adj` is an asymmetric network
adjacency matrix with nonzero off-tridiagonal entry `synthFin3Adj 0 2 = 1` whose `tridiagPart` is
irreducible and nonsymmetric with strictly smaller Perron root, loses irreducibility when edge
`(0, 1)` is removed, remains irreducible with strictly smaller Perron root when edge `(0, 1)` is
halved, and projects via `tridiagToeplitzProj` to `tridiagToeplitz 3 2 3` with Perron root
`2 √3`. -/
theorem synthFin3Adj_properties :
    IsNetworkAdjMatrix synthFin3Adj ∧
    ¬ synthFin3Adj.IsSymm ∧
    synthFin3Adj 0 2 = 1 ∧
    (tridiagPart synthFin3Adj).IsIrreducible ∧
    ¬ (tridiagPart synthFin3Adj).IsSymm ∧
    Matrix.perronRoot (tridiagPart synthFin3Adj) < Matrix.perronRoot synthFin3Adj ∧
    ¬ (perturbedAdj (tridiagPart synthFin3Adj) 0 1 1).IsIrreducible ∧
    (perturbedAdj (tridiagPart synthFin3Adj) 0 1 (1 / 2)).IsIrreducible ∧
    Matrix.perronRoot (perturbedAdj (tridiagPart synthFin3Adj) 0 1 (1 / 2)) <
      Matrix.perronRoot (tridiagPart synthFin3Adj) ∧
    tridiagToeplitzProj (tridiagPart synthFin3Adj) =
      tridiagToeplitz 3 (subdiagMean (tridiagPart synthFin3Adj))
        (superdiagMean (tridiagPart synthFin3Adj)) ∧
    tridiagToeplitzProj (tridiagPart synthFin3Adj) = tridiagToeplitz 3 2 3 ∧
    (tridiagToeplitzProj (tridiagPart synthFin3Adj)).IsIrreducible ∧
    Matrix.perronRoot (tridiagToeplitzProj (tridiagPart synthFin3Adj)) = 2 * Real.sqrt 3 := by
  have hnet : IsNetworkAdjMatrix synthFin3Adj :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [synthFin3Adj],
      fun i ↦ by fin_cases i <;> rfl⟩
  have hnsymm : ¬ synthFin3Adj.IsSymm := fun hs ↦ by
    have h := hs.apply (0 : Fin 3) 1; norm_num [synthFin3Adj] at h
  have htri_irr : (tridiagPart synthFin3Adj).IsIrreducible := by
    rw [tridiagPart_def, isIrreducible_zeroDiagTridiag_iff (by decide)
      (fun i ↦ by fin_cases i <;> norm_num [synthFin3Adj])
      (fun i ↦ by fin_cases i <;> norm_num [synthFin3Adj])]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [synthFin3Adj],
      fun i ↦ by fin_cases i <;> norm_num [synthFin3Adj]⟩
  have htri_nsymm : ¬ (tridiagPart synthFin3Adj).IsSymm := fun hs ↦ by
    have h := hs.apply (0 : Fin 3) 1; norm_num [tridiagPart_apply, synthFin3Adj] at h
  have hA_irr : synthFin3Adj.IsIrreducible := by
    refine ⟨hnet.nonneg, fun u v ↦ ?_⟩
    obtain ⟨p, hp⟩ := htri_irr.connected u v
    have hmap : ∀ {w : Fin 3} (q : @Quiver.Path (Fin 3) (tridiagPart synthFin3Adj).toQuiver u w),
        ∃ q' : @Quiver.Path (Fin 3) synthFin3Adj.toQuiver u w,
          @Quiver.Path.length (Fin 3) synthFin3Adj.toQuiver u w q' =
            @Quiver.Path.length (Fin 3) (tridiagPart synthFin3Adj).toQuiver u w q := by
      intro w q
      induction q with
      | nil => exact ⟨@Quiver.Path.nil (Fin 3) synthFin3Adj.toQuiver u, rfl⟩
      | @cons b c q e ih =>
        obtain ⟨q', hq'⟩ := ih
        exact ⟨@Quiver.Path.cons (Fin 3) synthFin3Adj.toQuiver u b c q'
          ⟨lt_of_lt_of_le e.down (tridiagPart_le_of_nonneg hnet.nonneg b c)⟩,
          congrArg Nat.succ hq'⟩
    obtain ⟨p', hp'⟩ := hmap p
    exact ⟨p', hp'.symm ▸ hp⟩
  have hρ_tri_lt : Matrix.perronRoot (tridiagPart synthFin3Adj) < Matrix.perronRoot synthFin3Adj :=
    perronRoot_lt_of_edgeWeight_lt hA_irr (isNetworkAdjMatrix_tridiagPart hnet.nonneg).nonneg
      (tridiagPart_le_of_nonneg hnet.nonneg) (h := 0) (k := 2)
      (by norm_num [tridiagPart_apply, synthFin3Adj])
  have hrem := not_isIrreducible_tridiagPart_edge_remove (by decide) synthFin3Adj
    (h := 0) (k := 1) (Or.inl rfl)
  obtain ⟨hhalve_irr, hhalve_lt⟩ :=
    tridiagPart_edge_reduce_isIrreducible_and_perronRoot_lt (by decide) htri_irr
      (h := 0) (k := 1) (Or.inl rfl) (ε := 1 / 2) (by constructor <;> norm_num)
  have hproj_eq : tridiagToeplitzProj (tridiagPart synthFin3Adj) = tridiagToeplitz 3 2 3 := by
    rw [tridiagToeplitzProj_def, subdiagMean_def, superdiagMean_def, Fin.sum_univ_two,
      Fin.sum_univ_two]
    congr 1 <;> norm_num [tridiagPart_apply, synthFin3Adj]
  have hproj_irr : (tridiagToeplitzProj (tridiagPart synthFin3Adj)).IsIrreducible := by
    rw [hproj_eq]; exact isIrreducible_tridiagToeplitz (by decide) (by norm_num) (by norm_num)
  have hproj_root :
      Matrix.perronRoot (tridiagToeplitzProj (tridiagPart synthFin3Adj)) = 2 * Real.sqrt 3 := by
    rw [hproj_eq, perronRoot_tridiagToeplitz (by decide) (by norm_num) (by norm_num),
      show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, Real.cos_pi_div_four,
      show (2 : ℝ) * 3 = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    linear_combination Real.sqrt 3 * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨hnet, hnsymm, rfl, htri_irr, htri_nsymm, hρ_tri_lt, hrem, hhalve_irr, hhalve_lt,
    tridiagToeplitzProj_def _, hproj_eq, hproj_irr, hproj_root⟩

end SyntheticTridiagonalProjection

end Papers.arxiv_2103_00247
