module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edita Pelantová, Tomáš Vávra, "On
   positional representation of integer vectors", arXiv:2103.02599,
   https://arxiv.org/abs/2103.02599, DOI: https://doi.org/10.1016/j.laa.2021.10.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Jordan.RealJordan.NormalForm
public import Papers.arxiv_2103_02599.ContractiveExpansiveBlocks
public import Papers.arxiv_2103_02599.DenominatorCharacterization
public import Papers.arxiv_2103_02599.UnimodularBlocks

/-!
# Positional Representation of Integer Vectors: Main Results

Completion of Section 3.4 (Claims A and B, Proposition 4), Section 2
(Theorem 1 and the existence half of Corollary 2), and the finite-digit upgrade of
the Section 4 `2 × 2` nilpotent-mod-determinant example from Pelantová and Vávra, *On positional
representation of integer vectors* (`arXiv:2103.02599`):

1. **Combined real Jordan block stabilization (Section 3.4, Claim A)**: assembling the contractive,
   unimodular, and expansive block feedback policies along `Matrix.realBlockDiag blocks` produces a
   finite integer digit set `D̃` and feedback policy `dMap` stabilizing every perturbed orbit with
   `‖realBlockExpansiveProj blocks x‖ ≤ 1` into `{y | ‖y‖ < C}`
   (`exists_blockDiag_feedback_eventually_bounded`, `claimA_eventually_bounded`), together with the
   1D counterexample refuting the unguarded `∃ dSeq, ∀ εSeq` quantifier order
   (`not_claimA_exists_forall`).
2. **Close-lattice perturbation absorption (Section 3.4, Claim B)**: approximating each integer
   digit in `D̃` by a point in a close lattice `L` yields a deterministic unperturbed orbit over a
   finite digit set `D ⊆ L` (`|D| ≤ |D̃|`) whose norms are eventually `< C`
   (`realAffineOrbit`, `exists_closeLattice_orbit_eventually_bounded`).
3. **Finite prefix representation (Section 2, Proposition 4)**: telescoping the
   Claim B recurrence by negative powers of `J = Matrix.realBlockDiag blocks` yields
   `x = J⁻¹ d₁ + ⋯ + J⁻ᴺ d_N + J⁻ᴺ y` with `‖y‖ ≤ C` for all sufficiently large `N`
   (`realAffineOrbit_telescope`, `exists_closeLattice_finite_prefix_representation`).
4. **Main theorem and corollaries (Section 2, Theorem 1 & Corollary 2; Section 4)**:
   reducing any nonsingular integer matrix `M ∈ ℤ^{m × m}` via `Matrix.exists_realJordanForm` and
   scaling the similarity matrix `P` so `P *ᵥ ℤ^m` is close to `ℤ^m` yields a finite digit set
   `A : Finset (Fin m → ℤ)` covering `ℤ^m` (`exists_finiteDigitSet_intPosFinSet`,
   `exists_finiteDigitSet_repr`), realizing `intPosFinSet hM A = intZPowLattice M hM`
   (`exists_finiteDigitSet_intPosFinSet_eq_intZPowLattice`), collapsing to `ℤ^m` when `|det M| = 1`
   (`exists_finiteDigitSet_intPosFinSet_eq_intRange_of_abs_det_eq_one`), and witnessing the finite
   digit set in the Section 4 example `M₁ = [[2, 1], [2, 2]]`
   (`exists_finiteDigitSet_exampleNilpotentModDetMatrix_eq_ratDenomLattice`).

## Main declarations

* `realAffineOrbit`, `realAffineOrbit_def`, `realAffineOrbit_zero`, `realAffineOrbit_succ`,
  `realAffineOrbit_telescope`.
* `exists_blockDiag_feedback_eventually_bounded`, `claimA_eventually_bounded`,
  `not_claimA_exists_forall`.
* `exists_closeLattice_orbit_eventually_bounded`.
* `exists_closeLattice_finite_prefix_representation`.
* `exists_finiteDigitSet_intPosFinSet`, `exists_finiteDigitSet_repr`,
  `exists_finiteDigitSet_intPosFinSet_eq_intZPowLattice`,
  `exists_finiteDigitSet_intPosFinSet_eq_intRange_of_abs_det_eq_one`,
  `exists_finiteDigitSet_exampleNilpotentModDetMatrix_eq_ratDenomLattice`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.02599`):
* Section 3.4, Claim A (lines 690–696): `exists_blockDiag_feedback_eventually_bounded`,
  `claimA_eventually_bounded`, `not_claimA_exists_forall`.
* Section 3.4, Claim B (lines 700–708): `exists_closeLattice_orbit_eventually_bounded`.
* Section 2, Proposition 4 (lines 284–291, proof lines 665–721):
  `realAffineOrbit_telescope`, `exists_closeLattice_finite_prefix_representation`.
* Section 2, Theorem 1 (lines 207–211, proof lines 294–324):
  `exists_finiteDigitSet_intPosFinSet`, `exists_finiteDigitSet_repr`.
* Section 2, Corollary 2 (lines 215–219, second part):
  `exists_finiteDigitSet_intPosFinSet_eq_intZPowLattice`.
* Section 4, Theorem 16 (line 776) & Example 17 (lines 791–794):
  `exists_finiteDigitSet_intPosFinSet_eq_intRange_of_abs_det_eq_one`,
  `exists_finiteDigitSet_exampleNilpotentModDetMatrix_eq_ratDenomLattice`.

## Formalization notes

* Section 3.4, Claim A (`main.tex`, lines 691–696 of
  `arXiv:2103.02599`) inherits the `∃ (d̃_i), ∀ (ε_i)` quantifier order from Corollaries
  9 and 13, which fails on the `1 × 1` identity block
  (`not_claimA_exists_forall`). Using a uniform feedback selector (or `∀ (ε_i), ∃ (d̃_i)`)
  repairs Claim A (`exists_blockDiag_feedback_eventually_bounded`, `claimA_eventually_bounded`)
  and suffices for Claim B and Proposition 4 without modification.
-/

public section

namespace Papers.arxiv_2103_02599

open Filter Matrix PaperLib.Matrix

/-! ### 1. Deterministic real affine orbits and telescoping identity -/

section RealAffineOrbit

/-- Unperturbed real affine orbit `x_0 = x`, `x_{n+1} = A *ᵥ x_n - dSeq n` with real digits
`dSeq : ℕ → Fin d → ℝ`. -/
def realAffineOrbit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (dSeq : ℕ → Fin d → ℝ)
    (x : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => x
  | n + 1 => A *ᵥ realAffineOrbit A dSeq x n - dSeq n

theorem realAffineOrbit_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (dSeq : ℕ → Fin d → ℝ)
    (x : Fin d → ℝ) :
    realAffineOrbit A dSeq x =
      Nat.rec x (fun n cur ↦ A *ᵥ cur - dSeq n) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [realAffineOrbit, ih]

@[simp, grind =]
theorem realAffineOrbit_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (dSeq : ℕ → Fin d → ℝ)
    (x : Fin d → ℝ) : realAffineOrbit A dSeq x 0 = x := by rfl

@[simp, grind =]
theorem realAffineOrbit_succ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (dSeq : ℕ → Fin d → ℝ)
    (x : Fin d → ℝ) (n : ℕ) :
    realAffineOrbit A dSeq x (n + 1) = A *ᵥ realAffineOrbit A dSeq x n - dSeq n := by rfl

/-- Telescoping identity for `realAffineOrbit` under a nonsingular matrix `A`:
`x = ∑ k ∈ Icc 1 N, A⁻ᵏ d_{k-1} + A⁻ᴺ x_N`. -/
theorem realAffineOrbit_telescope {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (dSeq : ℕ → Fin d → ℝ) (x : Fin d → ℝ) (N : ℕ) :
    x = (∑ k ∈ Finset.Icc 1 N, realZPow hA (-(k : ℤ)) *ᵥ dSeq (k - 1)) +
      realZPow hA (-(N : ℤ)) *ᵥ realAffineOrbit A dSeq x N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmulA : realZPow hA (-((N + 1 : ℕ) : ℤ)) * A = realZPow hA (-(N : ℤ)) := by
      have hexp : -((N + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) := by omega
      calc realZPow hA (-((N + 1 : ℕ) : ℤ)) * A
          = realZPow hA (-((N + 1 : ℕ) : ℤ)) * realZPow hA 1 := by rw [realZPow_one]
        _ = realZPow hA (-((N + 1 : ℕ) : ℤ) + 1) := realZPow_mul_realZPow hA _ _
        _ = realZPow hA (-(N : ℤ)) := by rw [hexp]
    have hstep : realZPow hA (-(N : ℤ)) *ᵥ realAffineOrbit A dSeq x N =
        realZPow hA (-((N + 1 : ℕ) : ℤ)) *ᵥ dSeq N +
          realZPow hA (-((N + 1 : ℕ) : ℤ)) *ᵥ realAffineOrbit A dSeq x (N + 1) := by
      rw [realAffineOrbit_succ, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hmulA]
      abel
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : N + 1 ∉ Finset.Icc 1 N := by simp
    calc x
        = (∑ k ∈ Finset.Icc 1 N, realZPow hA (-(k : ℤ)) *ᵥ dSeq (k - 1)) +
            realZPow hA (-(N : ℤ)) *ᵥ realAffineOrbit A dSeq x N := ih
      _ = (∑ k ∈ Finset.Icc 1 N, realZPow hA (-(k : ℤ)) *ᵥ dSeq (k - 1)) +
            (realZPow hA (-((N + 1 : ℕ) : ℤ)) *ᵥ dSeq N +
              realZPow hA (-((N + 1 : ℕ) : ℤ)) *ᵥ realAffineOrbit A dSeq x (N + 1)) := by
          rw [hstep]
      _ = (∑ k ∈ Finset.Icc 1 (N + 1), realZPow hA (-(k : ℤ)) *ᵥ dSeq (k - 1)) +
            realZPow hA (-((N + 1 : ℕ) : ℤ)) *ᵥ realAffineOrbit A dSeq x (N + 1) := by
          rw [hIcc, Finset.sum_insert hnotMem, Nat.add_sub_cancel]; abel

end RealAffineOrbit

/-! ### 2. Single-block stabilization and Section 3.4 Claim A -/

section ClaimA

private lemma norm_realBlockSlice_le {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) :
    ‖realBlockSlice blocks x k‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
  rw [realBlockSlice_apply]
  exact norm_le_pi_norm x (finSigmaFinEquiv ⟨k, i⟩)

private lemma realBlockSlice_mem_perturbationSet {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    {ε : Fin (∑ k, (blocks k).dim) → ℝ} (hε : ε ∈ perturbationSet (∑ k, (blocks k).dim))
    (k : Fin s) :
    realBlockSlice blocks ε k ∈ perturbationSet (blocks k).dim :=
  (norm_realBlockSlice_le blocks ε k).trans_lt hε

private lemma exists_singleBlock_feedback (spec : RealJordanBlockSpec) :
    ∃ (D : Finset (Fin spec.dim → ℤ)) (C : ℝ) (dMap : (Fin spec.dim → ℝ) → Fin spec.dim → ℤ),
      0 < C ∧ (∀ u, dMap u ∈ D) ∧
      ∀ (x : Fin spec.dim → ℝ), (1 < spec.modulus → ‖x‖ ≤ 1) →
      ∀ (εSeq : ℕ → Fin spec.dim → ℝ), (∀ n, εSeq n ∈ perturbationSet spec.dim) →
        ∀ᶠ N in atTop, ‖feedbackOrbit spec.matrix dMap εSeq x N‖ < C := by
  rcases lt_trichotomy spec.modulus 1 with hlt | heq | hgt
  · obtain ⟨_, _, C, _, _, _, _, _, _, hCpos, _, hstep⟩ :=
      contractiveRealJordanBlock_eventually_lt_of_step hlt
    refine ⟨{0}, C, fun _ ↦ 0, hCpos, fun _ ↦ Finset.mem_singleton_self 0, fun x _ εSeq hε ↦ ?_⟩
    have hrec : ∀ n, feedbackOrbit spec.matrix (fun _ ↦ 0) εSeq x (n + 1) =
        spec.matrix *ᵥ feedbackOrbit spec.matrix (fun _ ↦ 0) εSeq x n + εSeq n := fun n ↦ by
      simp [feedbackOrbit_succ]
    exact (hstep (feedbackOrbit spec.matrix (fun _ ↦ 0) εSeq x) εSeq hε hrec).2
  · cases spec with
    | real lam n =>
      rw [RealJordanBlockSpec.modulus_real] at heq
      obtain ⟨D, _, C, dMap, _, hCpos, hdMem, hfb, _⟩ :=
        unimodularJordanOne_eventually_bounded (m := n) heq
      refine ⟨D, C, dMap, hCpos, hdMem, fun x _ εSeq hε ↦ ?_⟩
      rw [RealJordanBlockSpec.matrix_real]
      exact (hfb x εSeq hε).mono fun _ h ↦ h.2
    | complex a b l =>
      rw [RealJordanBlockSpec.modulus_complex] at heq
      have hab : a ^ 2 + b ^ 2 = 1 := by
        have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
        rw [Real.sq_sqrt (by positivity), one_pow] at hsq
        exact hsq
      obtain ⟨D, _, C, dMap, _, hCpos, hdMem, hfb, _⟩ :=
        unimodularJordanTwo_eventually_bounded (l := l) hab
      refine ⟨D, C, dMap, hCpos, hdMem, fun x _ εSeq hε ↦ ?_⟩
      rw [RealJordanBlockSpec.matrix_complex]
      exact (hfb x εSeq hε).mono fun _ h ↦ h.2
  · obtain ⟨dMap, hdMem, htrap⟩ := expansiveRealJordanBlock_eventually_lt spec hgt
    refine ⟨expansiveDigitSet spec, 1, dMap, zero_lt_one, hdMem, fun x hx εSeq hε ↦ ?_⟩
    have hfb_eq : feedbackOrbit spec.matrix dMap εSeq x =
        Nat.rec x (fun n cur ↦ spec.matrix *ᵥ cur - intCastVec (dMap cur) + εSeq n) := by
      funext n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [feedbackOrbit_succ, ih]
    rw [hfb_eq]
    exact (htrap x (hx hgt) εSeq hε).2

private def assembleBlockInt {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    (f : ∀ k : Fin s, Fin (blocks k).dim → ℤ) : Fin (∑ k, (blocks k).dim) → ℤ :=
  fun i ↦ f (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2

private lemma realBlockSlice_intCastVec_assembleBlockInt {s : ℕ}
    (blocks : Fin s → RealJordanBlockSpec) (f : ∀ k : Fin s, Fin (blocks k).dim → ℤ) (k : Fin s) :
    realBlockSlice blocks (intCastVec (assembleBlockInt blocks f)) k = intCastVec (f k) := by
  ext i
  simp only [realBlockSlice_apply, intCastVec_apply, assembleBlockInt]
  have h := finSigmaFinEquiv.symm_apply_apply (⟨k, i⟩ : Σ j : Fin s, Fin (blocks j).dim)
  exact congrArg (fun p : Σ j : Fin s, Fin (blocks j).dim ↦ (f p.1 p.2 : ℝ)) h

private lemma realBlockSlice_feedbackOrbit {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    (dMap : ∀ k : Fin s, (Fin (blocks k).dim → ℝ) → Fin (blocks k).dim → ℤ)
    (εSeq : ℕ → Fin (∑ k, (blocks k).dim) → ℝ) (x : Fin (∑ k, (blocks k).dim) → ℝ)
    (k : Fin s) (n : ℕ) :
    realBlockSlice blocks
        (feedbackOrbit (realBlockDiag blocks)
          (fun u ↦ assembleBlockInt blocks fun j ↦ dMap j (realBlockSlice blocks u j)) εSeq x n) k =
      feedbackOrbit (blocks k).matrix (dMap k)
        (fun t ↦ realBlockSlice blocks (εSeq t) k) (realBlockSlice blocks x k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext i
    simp only [feedbackOrbit_succ, realBlockSlice_apply, Pi.add_apply, Pi.sub_apply]
    have hmul := congrFun (realBlockDiag_mulVec blocks
      (feedbackOrbit (realBlockDiag blocks)
        (fun u ↦ assembleBlockInt blocks fun j ↦ dMap j (realBlockSlice blocks u j)) εSeq x n) k) i
    simp only [realBlockSlice_apply] at hmul
    rw [hmul, ih]
    have hdig := congrFun (realBlockSlice_intCastVec_assembleBlockInt blocks
      (fun j ↦ dMap j (realBlockSlice blocks
        (feedbackOrbit (realBlockDiag blocks)
          (fun u ↦ assembleBlockInt blocks fun j' ↦ dMap j' (realBlockSlice blocks u j'))
          εSeq x n) j)) k) i
    simp only [realBlockSlice_apply] at hdig
    rw [hdig, ih]

/-- Uniform feedback stabilization for a block-diagonal real Jordan matrix
`J = Matrix.realBlockDiag blocks`: there exist a finite integer digit set `D`, a positive constant
`C`, and a feedback selector `dMap` taking values in `D` such that for every `x` with
`‖realBlockExpansiveProj blocks x‖ ≤ 1` and every perturbation sequence `εSeq` in `perturbationSet`,
the feedback orbit eventually has supremum norm `< C`. -/
theorem exists_blockDiag_feedback_eventually_bounded {s : ℕ}
    (blocks : Fin s → RealJordanBlockSpec) :
    ∃ (D : Finset (Fin (∑ k, (blocks k).dim) → ℤ)) (C : ℝ)
      (dMap : (Fin (∑ k, (blocks k).dim) → ℝ) → Fin (∑ k, (blocks k).dim) → ℤ),
      0 < C ∧ (∀ u, dMap u ∈ D) ∧
      ∀ (x : Fin (∑ k, (blocks k).dim) → ℝ), ‖realBlockExpansiveProj blocks x‖ ≤ 1 →
      ∀ (εSeq : ℕ → Fin (∑ k, (blocks k).dim) → ℝ),
        (∀ n, εSeq n ∈ perturbationSet (∑ k, (blocks k).dim)) →
        ∀ᶠ N in atTop, ‖feedbackOrbit (realBlockDiag blocks) dMap εSeq x N‖ < C := by
  classical
  choose Dk Ck dMapk hCkPos hdMemk hfbk using fun k : Fin s ↦ exists_singleBlock_feedback (blocks k)
  let D : Finset (Fin (∑ k, (blocks k).dim) → ℤ) :=
    (Fintype.piFinset Dk).image (assembleBlockInt blocks)
  let C : ℝ := 1 + ∑ k : Fin s, Ck k
  let dMap : (Fin (∑ k, (blocks k).dim) → ℝ) → Fin (∑ k, (blocks k).dim) → ℤ :=
    fun u ↦ assembleBlockInt blocks fun k ↦ dMapk k (realBlockSlice blocks u k)
  have hCpos : 0 < C := by
    have hsum : 0 ≤ ∑ k : Fin s, Ck k := Finset.sum_nonneg fun k _ ↦ (hCkPos k).le
    dsimp only [C]; linarith
  have hCk_le : ∀ k : Fin s, Ck k ≤ C := fun k ↦ by
    have hle := Finset.single_le_sum (f := Ck) (fun j _ ↦ (hCkPos j).le) (Finset.mem_univ k)
    dsimp only [C]; linarith
  have hdMem : ∀ u, dMap u ∈ D := fun u ↦
    Finset.mem_image.mpr ⟨fun k ↦ dMapk k (realBlockSlice blocks u k),
      Fintype.mem_piFinset.mpr fun k ↦ hdMemk k _, rfl⟩
  refine ⟨D, C, dMap, hCpos, hdMem, fun x hx εSeq hε ↦ ?_⟩
  have hev_all : ∀ k : Fin s,
      ∀ᶠ N in atTop,
        ‖realBlockSlice blocks (feedbackOrbit (realBlockDiag blocks) dMap εSeq x N) k‖ < Ck k := by
    intro k
    have hx_k : 1 < (blocks k).modulus → ‖realBlockSlice blocks x k‖ ≤ 1 := fun hmod ↦
      (norm_realBlockSlice_le_realBlockExpansiveProj blocks hmod x).trans hx
    have hε_k : ∀ n, realBlockSlice blocks (εSeq n) k ∈ perturbationSet (blocks k).dim := fun n ↦
      realBlockSlice_mem_perturbationSet blocks (hε n) k
    refine (hfbk k (realBlockSlice blocks x k) hx_k (fun t ↦ realBlockSlice blocks (εSeq t) k)
      hε_k).mono fun N hN ↦ ?_
    rwa [realBlockSlice_feedbackOrbit blocks dMapk εSeq x k N]
  refine (Filter.eventually_all.mpr hev_all).mono fun N hN ↦ ?_
  refine (pi_norm_lt_iff hCpos).mpr fun i ↦ ?_
  let p := finSigmaFinEquiv.symm i
  have hi : i = finSigmaFinEquiv p := (finSigmaFinEquiv.apply_symm_apply i).symm
  have hcoord : ‖feedbackOrbit (realBlockDiag blocks) dMap εSeq x N i‖ ≤
      ‖realBlockSlice blocks (feedbackOrbit (realBlockDiag blocks) dMap εSeq x N) p.1‖ := by
    simpa [hi, realBlockSlice_apply] using
      norm_le_pi_norm (realBlockSlice blocks
        (feedbackOrbit (realBlockDiag blocks) dMap εSeq x N) p.1) p.2
  exact hcoord.trans_lt ((hN p.1).trans_le (hCk_le p.1))

/-- Eventual boundedness of perturbed orbits for any block-diagonal real Jordan matrix in
`∀ εSeq, ∃ dSeq` quantifier order when `‖realBlockExpansiveProj blocks x‖ ≤ 1`. -/
theorem claimA_eventually_bounded {s : ℕ} (blocks : Fin s → RealJordanBlockSpec) :
    ∃ (D : Finset (Fin (∑ k, (blocks k).dim) → ℤ)) (C : ℝ),
      0 < C ∧
      ∀ (x : Fin (∑ k, (blocks k).dim) → ℝ), ‖realBlockExpansiveProj blocks x‖ ≤ 1 →
      ∀ (εSeq : ℕ → Fin (∑ k, (blocks k).dim) → ℝ),
        (∀ n, εSeq n ∈ perturbationSet (∑ k, (blocks k).dim)) →
        ∃ dSeq : ℕ → Fin (∑ k, (blocks k).dim) → ℤ,
          (∀ n, dSeq n ∈ D) ∧
          ∀ᶠ N in atTop, ‖affineOrbit (realBlockDiag blocks) dSeq εSeq x N‖ < C := by
  obtain ⟨D, C, dMap, hCpos, hdMem, hfb⟩ := exists_blockDiag_feedback_eventually_bounded blocks
  refine ⟨D, C, hCpos, fun x hx εSeq hε ↦ ?_⟩
  refine ⟨fun n ↦ dMap (feedbackOrbit (realBlockDiag blocks) dMap εSeq x n),
    fun n ↦ hdMem _, ?_⟩
  rw [← feedbackOrbit_eq_affineOrbit]
  exact hfb x hx εSeq hε

/-- Failure of the `∃ dSeq, ∀ εSeq` quantifier order for perturbed block-diagonal real Jordan
orbits: for the single-block `1 × 1` matrix `J = [1]` at `x = 0` (`‖π_e(0)‖ = 0 ≤ 1`), no fixed
integer digit sequence and constant `C` keep `‖x^{(N)}‖ < C` uniformly across all perturbation
sequences in `perturbationSet 1`. -/
theorem not_claimA_exists_forall :
    let blocks : Fin 1 → RealJordanBlockSpec := ![RealJordanBlockSpec.real 1 1]
    (∀ k, (blocks k).IsWellFormed) ∧ (realBlockDiag blocks).det ≠ 0 ∧
      ‖realBlockExpansiveProj blocks 0‖ ≤ 1 ∧
      ∀ (D : Finset (Fin (∑ k, (blocks k).dim) → ℤ)) (C : ℝ),
        ¬ ∃ dSeq : ℕ → Fin (∑ k, (blocks k).dim) → ℤ,
          (∀ n, dSeq n ∈ D) ∧
          ∀ εSeq : ℕ → Fin (∑ k, (blocks k).dim) → ℝ,
            (∀ n, εSeq n ∈ perturbationSet (∑ k, (blocks k).dim)) →
            ∀ᶠ N in atTop, ‖affineOrbit (realBlockDiag blocks) dSeq εSeq 0 N‖ < C := by
  intro blocks
  have hdim : ∑ k : Fin 1, (blocks k).dim = 1 := by simp [blocks]
  have hwf : ∀ k, (blocks k).IsWellFormed := fun k ↦ by
    fin_cases k; simp [blocks, RealJordanBlockSpec.isWellFormed_real_iff]
  have hdet : (realBlockDiag blocks).det ≠ 0 := by
    rw [det_realBlockDiag, Fin.prod_univ_one, det_realJordanBlockSpec_matrix]
    simp [blocks]
  have hproj : ‖realBlockExpansiveProj blocks 0‖ ≤ 1 := by simp
  refine ⟨hwf, hdet, hproj, fun D C ↦ ?_⟩
  let e : Fin 1 ≃ Fin (∑ k, (blocks k).dim) := finCongr hdim.symm
  have hJ : ∀ i j : Fin 1,
      realBlockDiag blocks (e i) (e j) = realJordanBlockOne (1 : ℝ) 1 i j := by
    intro i j
    fin_cases i; fin_cases j
    change realBlockDiag blocks (e 0) (e 0) = realJordanBlockOne (1 : ℝ) 1 0 0
    have he0 : e 0 = finSigmaFinEquiv ⟨0, ⟨0, by simp [blocks]⟩⟩ := by
      apply Fin.ext; simp [e, finSigmaFinEquiv_apply, blocks]
    rw [he0, realBlockDiag_apply_equiv_self]
    simp [blocks, realJordanBlockOne_apply]
  rintro ⟨dSeq, hdMem, hforall⟩
  refine not_unitCoro_exists_forall_fin_one (D.image fun d i ↦ d (e i)) 0
    ⟨fun n i ↦ dSeq n (e i), C, fun n ↦ Finset.mem_image.mpr ⟨dSeq n, hdMem n, rfl⟩,
      fun εSeq hε ↦ ?_⟩
  have hε' : ∀ n, (fun i ↦ εSeq n (e.symm i)) ∈ perturbationSet (∑ k, (blocks k).dim) := fun n ↦ by
    rw [mem_perturbationSet_iff]
    refine (pi_norm_lt_iff (by norm_num)).mpr fun i ↦ ?_
    exact (norm_le_pi_norm (εSeq n) (e.symm i)).trans_lt (hε n)
  have horb : ∀ N i,
      affineOrbit (realBlockDiag blocks) dSeq (fun n j ↦ εSeq n (e.symm j)) 0 N (e i) =
        affineOrbit (realJordanBlockOne (1 : ℝ) 1) (fun n j ↦ dSeq n (e j)) εSeq 0 N i := by
    intro N
    induction N with
    | zero => intro i; rfl
    | succ N ih =>
      intro i
      rw [affineOrbit_succ, affineOrbit_succ]
      simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, intCastVec_apply,
        Equiv.symm_apply_apply]
      congr 2
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hJ i j, ih j]
  refine (hforall (fun n j ↦ εSeq n (e.symm j)) hε').mono fun N hN ↦ ?_
  have hCpos : 0 < C := (norm_nonneg _).trans_lt hN
  refine (pi_norm_lt_iff hCpos).mpr fun i ↦ ?_
  rw [← horb N i]
  exact (norm_le_pi_norm _ (e i)).trans_lt hN

end ClaimA

/-! ### 3. Section 3.4 Claim B and Section 2 Proposition 4 -/

section ClaimBAndProposition

/-- Eventual boundedness of unperturbed affine orbits with digits in a lattice `L ≤ (Fin m → ℝ)`
close to `ℤ^m`: there exist a finite digit set `D ⊆ L` and `C > 0` such that every `x` with
`‖realBlockExpansiveProj blocks x‖ ≤ 1` admits a digit sequence `dSeq` in `D` whose unperturbed
orbit `realAffineOrbit J dSeq x` eventually has supremum norm `< C`. -/
theorem exists_closeLattice_orbit_eventually_bounded {s : ℕ}
    (blocks : Fin s → RealJordanBlockSpec)
    {L : Submodule ℤ (Fin (∑ k, (blocks k).dim) → ℝ)}
    (hL : IsCloseToIntLattice (∑ k, (blocks k).dim) L) :
    ∃ (D : Finset (Fin (∑ k, (blocks k).dim) → ℝ)) (C : ℝ),
      (D : Set (Fin (∑ k, (blocks k).dim) → ℝ)) ⊆ L ∧ 0 < C ∧
      ∀ (x : Fin (∑ k, (blocks k).dim) → ℝ), ‖realBlockExpansiveProj blocks x‖ ≤ 1 →
        ∃ dSeq : ℕ → Fin (∑ k, (blocks k).dim) → ℝ,
          (∀ n, dSeq n ∈ D) ∧
          ∀ᶠ N in atTop, ‖realAffineOrbit (realBlockDiag blocks) dSeq x N‖ < C := by
  classical
  obtain ⟨Dtilde, C, dMap, hCpos, hdMem, hfb⟩ := exists_blockDiag_feedback_eventually_bounded blocks
  choose approx happroxMem happroxPert using (isCloseToIntLattice_iff_sub_mem.mp hL)
  let D : Finset (Fin (∑ k, (blocks k).dim) → ℝ) := Dtilde.image approx
  have hDsub : (D : Set (Fin (∑ k, (blocks k).dim) → ℝ)) ⊆ L := by
    rintro _ hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact happroxMem z
  refine ⟨D, C, hDsub, hCpos, fun x hx ↦ ?_⟩
  let xSeq : ℕ → Fin (∑ k, (blocks k).dim) → ℝ :=
    Nat.rec x (fun _ cur ↦ realBlockDiag blocks *ᵥ cur - approx (dMap cur))
  let dSeq : ℕ → Fin (∑ k, (blocks k).dim) → ℝ := fun n ↦ approx (dMap (xSeq n))
  let εSeq : ℕ → Fin (∑ k, (blocks k).dim) → ℝ :=
    fun n ↦ intCastVec (dMap (xSeq n)) - dSeq n
  have hdSeqMem : ∀ n, dSeq n ∈ D := fun n ↦
    Finset.mem_image.mpr ⟨dMap (xSeq n), hdMem (xSeq n), rfl⟩
  have hεMem : ∀ n, εSeq n ∈ perturbationSet (∑ k, (blocks k).dim) := fun n ↦
    happroxPert (dMap (xSeq n))
  have hx_real : ∀ n, realAffineOrbit (realBlockDiag blocks) dSeq x n = xSeq n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [realAffineOrbit_succ, ih]
  have hx_fb : ∀ n, feedbackOrbit (realBlockDiag blocks) dMap εSeq x n = xSeq n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [feedbackOrbit_succ, ih]
      change realBlockDiag blocks *ᵥ xSeq n - intCastVec (dMap (xSeq n)) +
          (intCastVec (dMap (xSeq n)) - approx (dMap (xSeq n))) =
        realBlockDiag blocks *ᵥ xSeq n - approx (dMap (xSeq n))
      abel
  refine ⟨dSeq, hdSeqMem, (hfb x hx εSeq hεMem).mono fun N hN ↦ ?_⟩
  rwa [hx_real N, ← hx_fb N]

/-- Finite-prefix representation with bounded remainder for any nonsingular real Jordan matrix
`J = Matrix.realBlockDiag blocks` and any lattice `L` close to `ℤ^m`: there exist a finite digit
set `D ⊆ L` and a constant `C > 0` such that every `x` with
`‖realBlockExpansiveProj blocks x‖ ≤ 1` admits, for every sufficiently large `N`, digits
`d₁, ..., d_N ∈ D` and a remainder `y` with `‖y‖ ≤ C` satisfying
`x = ∑ k ∈ Icc 1 N, J⁻ᵏ d_k + J⁻ᴺ y`. -/
theorem exists_closeLattice_finite_prefix_representation {s : ℕ}
    (blocks : Fin s → RealJordanBlockSpec)
    (hJ : (realBlockDiag blocks).det ≠ 0)
    {L : Submodule ℤ (Fin (∑ k, (blocks k).dim) → ℝ)}
    (hL : IsCloseToIntLattice (∑ k, (blocks k).dim) L) :
    ∃ (D : Finset (Fin (∑ k, (blocks k).dim) → ℝ)) (C : ℝ),
      (D : Set (Fin (∑ k, (blocks k).dim) → ℝ)) ⊆ L ∧ 0 < C ∧
      ∀ (x : Fin (∑ k, (blocks k).dim) → ℝ), ‖realBlockExpansiveProj blocks x‖ ≤ 1 →
        ∃ N₀ : ℕ, ∀ N ≥ N₀,
          ∃ (d : ℕ → Fin (∑ k, (blocks k).dim) → ℝ) (y : Fin (∑ k, (blocks k).dim) → ℝ),
            (∀ k ∈ Finset.Icc 1 N, d k ∈ D) ∧ ‖y‖ ≤ C ∧
            x = (∑ k ∈ Finset.Icc 1 N, realZPow hJ (-(k : ℤ)) *ᵥ d k) +
              realZPow hJ (-(N : ℤ)) *ᵥ y := by
  obtain ⟨D, C, hDsub, hCpos, hB⟩ := exists_closeLattice_orbit_eventually_bounded blocks hL
  refine ⟨D, C, hDsub, hCpos, fun x hx ↦ ?_⟩
  obtain ⟨dSeq, hdMem, hev⟩ := hB x hx
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN ↦ ⟨fun k ↦ dSeq (k - 1), realAffineOrbit (realBlockDiag blocks) dSeq x N,
    fun k _ ↦ hdMem (k - 1), (hN₀ N hN).le, realAffineOrbit_telescope hJ dSeq x N⟩⟩

end ClaimBAndProposition

/-! ### 4. Section 2 Theorem 1, Corollary 2, and Section 4 upgrade -/

section MainTheorem

private lemma norm_mulVec_le_entrySum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    ‖A *ᵥ v‖ ≤ (1 + ∑ i : Fin m, ∑ j : Fin m, |A i j|) * ‖v‖ := by
  have hKnn : 0 ≤ 1 + ∑ i : Fin m, ∑ j : Fin m, |A i j| := by
    have : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hKnn (norm_nonneg v))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  have hrow : |∑ j : Fin m, A i j * v j| ≤ (∑ j : Fin m, |A i j|) * ‖v‖ := by
    calc |∑ j : Fin m, A i j * v j|
        ≤ ∑ j : Fin m, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |A i j| * |v j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin m, |A i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
            (abs_nonneg _)
      _ = (∑ j : Fin m, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
  have hrow_le : ∑ j : Fin m, |A i j| ≤ 1 + ∑ r : Fin m, ∑ j : Fin m, |A r j| := by
    have hle := Finset.single_le_sum (f := fun r : Fin m ↦ ∑ j : Fin m, |A r j|)
      (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  exact hrow.trans (mul_le_mul_of_nonneg_right hrow_le (norm_nonneg v))

private lemma exists_scale_close_lattice {m : ℕ} (P₀ : Matrix (Fin m) (Fin m) ℝ)
    (hP₀ : P₀.det ≠ 0) :
    ∃ α : ℝ, 0 < α ∧
      IsCloseToIntLattice m
        ((intCastVecHom (ι := Fin m)).range.toIntSubmodule.map
          (((α • P₀).mulVecLin).restrictScalars ℤ)) := by
  let K : ℝ := 1 + ∑ i : Fin m, ∑ j : Fin m, |P₀ i j|
  have hKpos : 0 < K := by
    have : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, |P₀ i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [K]; linarith
  let α : ℝ := 1 / (2 * K)
  have hαpos : 0 < α := by dsimp only [α]; positivity
  refine ⟨α, hαpos, isCloseToIntLattice_iff_sub_mem.mpr fun z ↦ ?_⟩
  let v : Fin m → ℝ := P₀⁻¹ *ᵥ intCastVec z
  let u : Fin m → ℤ := fun i ↦ round (α⁻¹ * v i)
  refine ⟨(α • P₀) *ᵥ intCastVec u, ?_, ?_⟩
  · exact Submodule.mem_map.mpr ⟨intCastVec u, ⟨u, rfl⟩, rfl⟩
  · rw [mem_perturbationSet_iff]
    have hPv : P₀ *ᵥ v = intCastVec z := by
      simp only [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P₀ (isUnit_iff_ne_zero.mpr hP₀),
        Matrix.one_mulVec]
    have hdiff : intCastVec z - (α • P₀) *ᵥ intCastVec u =
        α • (P₀ *ᵥ (α⁻¹ • v - intCastVec u)) := by
      rw [← hPv, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul,
        mul_inv_cancel₀ hαpos.ne', one_smul, Matrix.smul_mulVec]
    have hround : ‖α⁻¹ • v - intCastVec u‖ ≤ 1 / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      simpa [Real.norm_eq_abs, u] using abs_sub_round (α⁻¹ * v i)
    rw [hdiff, norm_smul, Real.norm_of_nonneg hαpos.le]
    calc α * ‖P₀ *ᵥ (α⁻¹ • v - intCastVec u)‖
        ≤ α * (K * ‖α⁻¹ • v - intCastVec u‖) :=
          mul_le_mul_of_nonneg_left (norm_mulVec_le_entrySum P₀ _) hαpos.le
      _ ≤ α * (K * (1 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hround hKpos.le) hαpos.le
      _ = 1 / 4 := by dsimp only [α]; field_simp [hKpos.ne']; ring
      _ < 1 / 3 := by norm_num

private lemma realZPow_neg_natCast_eq_inv_pow {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.det ≠ 0) (n : ℕ) :
    realZPow hA (-(n : ℤ)) = (A⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hexp : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) + -1 := by omega
    rw [hexp, realZPow_add, ih, realZPow_neg_one, pow_succ]

/-- For every nonsingular integer matrix `M ∈ ℤ^{m × m}`, there exists a finite integer digit set
`A : Finset (Fin m → ℤ)` such that every integer vector `z ∈ ℤ^m` belongs to
`intPosFinSet hM A`. -/
theorem exists_finiteDigitSet_intPosFinSet {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : M.det ≠ 0) :
    ∃ A : Finset (Fin m → ℤ),
      Set.range (intCastVec (ι := Fin m)) ⊆ intPosFinSet hM (A : Set (Fin m → ℤ)) := by
  classical
  let MR : Matrix (Fin m) (Fin m) ℝ := M.map (Int.castRingHom ℝ)
  have hMR : MR.det ≠ 0 := intMap_det_ne_zero hM
  obtain ⟨s, blocks, hdim, P₀, _, hP₀, hconj₀⟩ := exists_realJordanForm MR
  subst hdim
  let n : ℕ := ∑ k : Fin s, (blocks k).dim
  have hconj₀' : P₀ * MR * P₀⁻¹ = realBlockDiag blocks := by
    simpa [finCongr_refl] using hconj₀
  obtain ⟨α, hαpos, hLclose⟩ := exists_scale_close_lattice P₀ hP₀
  let P : Matrix (Fin n) (Fin n) ℝ := α • P₀
  let L : Submodule ℤ (Fin n → ℝ) :=
    (intCastVecHom (ι := Fin n)).range.toIntSubmodule.map ((P.mulVecLin).restrictScalars ℤ)
  have hPdet : P.det ≠ 0 := by
    dsimp only [P]
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n hαpos.ne') hP₀
  have hPinv : P⁻¹ = α⁻¹ • P₀⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hαpos.ne', one_smul,
      Matrix.mul_nonsing_inv P₀ (isUnit_iff_ne_zero.mpr hP₀)]
  let J : Matrix (Fin n) (Fin n) ℝ := realBlockDiag blocks
  have hconj : J = P * MR * P⁻¹ := by
    dsimp only [J, P]
    rw [hPinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ hαpos.ne', one_smul]
    exact hconj₀'.symm
  have hJdet : J.det ≠ 0 := by
    rw [hconj]
    exact conj_det_ne_zero hPdet hMR
  have hJunit : ∀ k : Fin s, IsUnit (blocks k).matrix :=
    (isUnit_realBlockDiag_iff blocks).mp
      ((Matrix.isUnit_iff_isUnit_det J).mpr (isUnit_iff_ne_zero.mpr hJdet))
  have hmemL : ∀ w : Fin n → ℝ, w ∈ L ↔ ∃ z : Fin n → ℤ, P *ᵥ intCastVec z = w := fun w ↦ by
    simp only [L, Submodule.mem_map, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨intCastVec z, ⟨z, rfl⟩, rfl⟩
  have hJL : ∀ w ∈ L, J *ᵥ w ∈ L := by
    intro w hw
    obtain ⟨z, rfl⟩ := (hmemL w).mp hw
    refine (hmemL _).mpr ⟨M *ᵥ z, ?_⟩
    rw [hconj, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hPdet), Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    dsimp only [MR]
    rw [intMap_mulVec_intCastVec]
  have hJpowL : ∀ (k : ℕ) (w : Fin n → ℝ), w ∈ L → (J ^ k) *ᵥ w ∈ L := by
    intro k
    induction k with
    | zero => intro w hw; simpa using hw
    | succ k ih =>
      intro w hw
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hJL _ (ih w hw)
  obtain ⟨D, C, hDsub, hCpos, hprop⟩ :=
    exists_closeLattice_finite_prefix_representation blocks hJdet hLclose
  let Kinv : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |P⁻¹ i j|
  let boundInt : ℤ := (Nat.ceil (Kinv * C) : ℤ)
  let boxInt : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-boundInt) boundInt
  let B : Finset (Fin n → ℝ) := (boxInt.image fun z ↦ P *ᵥ intCastVec z).filter fun w ↦ ‖w‖ ≤ C
  have hmemB : ∀ w : Fin n → ℝ, w ∈ B ↔ w ∈ L ∧ ‖w‖ ≤ C := fun w ↦ by
    simp only [B, Finset.mem_filter, Finset.mem_image, boxInt, Fintype.mem_piFinset,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨z, _, rfl⟩, hwC⟩
      exact ⟨(hmemL _).mpr ⟨z, rfl⟩, hwC⟩
    · rintro ⟨hwL, hwC⟩
      obtain ⟨z, rfl⟩ := (hmemL w).mp hwL
      refine ⟨⟨z, fun i ↦ ?_, rfl⟩, hwC⟩
      have hKinv_nn : 0 ≤ Kinv := by
        have : 0 ≤ ∑ r : Fin n, ∑ j : Fin n, |P⁻¹ r j| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp only [Kinv]; linarith
      have hz_eq : intCastVec z = P⁻¹ *ᵥ (P *ᵥ intCastVec z) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hPdet),
          Matrix.one_mulVec]
      have hzi : |(z i : ℝ)| ≤ Kinv * C := by
        calc |(z i : ℝ)| = ‖intCastVec z i‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖intCastVec z‖ := norm_le_pi_norm (intCastVec z) i
          _ = ‖P⁻¹ *ᵥ (P *ᵥ intCastVec z)‖ := by conv_lhs => rw [hz_eq]
          _ ≤ Kinv * ‖P *ᵥ intCastVec z‖ := norm_mulVec_le_entrySum P⁻¹ _
          _ ≤ Kinv * C := mul_le_mul_of_nonneg_left hwC hKinv_nn
      have hceil : |(z i : ℝ)| ≤ (boundInt : ℝ) := by
        exact hzi.trans (by exact_mod_cast Nat.le_ceil (Kinv * C))
      have habs := abs_le.mp hceil
      exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  have hzeroB : (0 : Fin n → ℝ) ∈ B := (hmemB 0).mpr ⟨L.zero_mem, by simpa using hCpos.le⟩
  let A_L : Finset (Fin n → ℝ) := (D ×ˢ B).image fun p ↦ p.1 + p.2
  have hA_L_sub : ∀ a ∈ A_L, a ∈ L := by
    intro a ha
    obtain ⟨⟨d, b⟩, hdb, rfl⟩ := Finset.mem_image.mp ha
    exact L.add_mem (hDsub (Finset.mem_product.mp hdb).1)
      ((hmemB b).mp (Finset.mem_product.mp hdb).2).1
  have hD_sub_AL : ∀ d ∈ D, d ∈ A_L := fun d hd ↦
    Finset.mem_image.mpr ⟨⟨d, 0⟩, Finset.mem_product.mpr ⟨hd, hzeroB⟩, add_zero d⟩
  have hadd_mem_AL : ∀ d ∈ D, ∀ b ∈ B, d + b ∈ A_L := fun d hd b hb ↦
    Finset.mem_image.mpr ⟨⟨d, b⟩, Finset.mem_product.mpr ⟨hd, hb⟩, rfl⟩
  have hpull : ∀ a : Fin n → ℝ, ∃ z : Fin n → ℤ, a ∈ L → P *ᵥ intCastVec z = a := fun a ↦ by
    by_cases ha : a ∈ L
    · obtain ⟨z, hz⟩ := (hmemL a).mp ha; exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun ha' ↦ False.elim (ha ha')⟩
  choose pre hpre using hpull
  let A_int : Finset (Fin n → ℤ) := A_L.image pre
  have hA_eq : (fun d ↦ P *ᵥ d) '' (intCastVec '' (A_int : Set (Fin n → ℤ))) =
      (A_L : Set (Fin n → ℝ)) := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      dsimp only
      rw [hpre a (hA_L_sub a ha)]
      exact Finset.mem_coe.mpr ha
    · intro hw
      have hw' : w ∈ A_L := Finset.mem_coe.mp hw
      exact ⟨intCastVec (pre w), ⟨pre w, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hw', rfl⟩),
        rfl⟩, hpre w (hA_L_sub w hw')⟩
  refine ⟨A_int, ?_⟩
  rintro _ ⟨z₀, rfl⟩
  rw [intPosFinSet_def, ← mulVec_mem_posFinSet_conj_iff_of_eq hJdet hPdet hMR hconj, hA_eq]
  let z : Fin n → ℝ := P *ᵥ intCastVec z₀
  have hzL : z ∈ L := (hmemL z).mpr ⟨z₀, rfl⟩
  have htend := tendsto_norm_realBlockExpansiveProj_inv_pow blocks hJunit z
  obtain ⟨j, hj₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have hj : ‖realBlockExpansiveProj blocks ((J⁻¹ ^ j) *ᵥ z)‖ < 1 := by
    simpa [J, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hj₀ j le_rfl
  let x : Fin n → ℝ := realZPow hJdet (-(j : ℤ)) *ᵥ z
  have hx_norm : ‖realBlockExpansiveProj blocks x‖ ≤ 1 := by
    dsimp only [x]
    rw [realZPow_neg_natCast_eq_inv_pow hJdet j]
    exact hj.le
  obtain ⟨N₀, hN₀⟩ := hprop x hx_norm
  let N : ℕ := max (max j N₀) 1
  have hN_ge_N₀ : N₀ ≤ N := (le_max_right j N₀).trans (le_max_left _ 1)
  have hN_ge_j : j ≤ N := (le_max_left j N₀).trans (le_max_left _ 1)
  have hN_pos : 1 ≤ N := le_max_right _ 1
  obtain ⟨d, y, hdMem, hyC, hrep⟩ := hN₀ N hN_ge_N₀
  have hyL : y ∈ L := by
    have hmulN := congrArg (realZPow hJdet (N : ℤ) *ᵥ ·) hrep
    rw [Matrix.mulVec_add, Matrix.mulVec_sum, realZPow_mulVec_realZPow,
      realZPow_mulVec_realZPow, show (N : ℤ) + -(N : ℤ) = 0 by omega,
      realZPow_zero, Matrix.one_mulVec] at hmulN
    have hleft : realZPow hJdet ((N : ℤ) + -(j : ℤ)) *ᵥ z ∈ L := by
      rw [show (N : ℤ) + -(j : ℤ) = ((N - j : ℕ) : ℤ) by omega, realZPow_natCast]
      exact hJpowL (N - j) z hzL
    have hsumL : (∑ k ∈ Finset.Icc 1 N,
        realZPow hJdet (N : ℤ) *ᵥ (realZPow hJdet (-(k : ℤ)) *ᵥ d k)) ∈ L := by
      refine L.sum_mem fun k hk ↦ ?_
      have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
      rw [realZPow_mulVec_realZPow, show (N : ℤ) + -(k : ℤ) = ((N - k : ℕ) : ℤ) by omega,
        realZPow_natCast]
      exact hJpowL (N - k) (d k) (hDsub (hdMem k hk))
    have hy_eq : y = realZPow hJdet ((N : ℤ) + -(j : ℤ)) *ᵥ z -
        ∑ k ∈ Finset.Icc 1 N, realZPow hJdet (N : ℤ) *ᵥ (realZPow hJdet (-(k : ℤ)) *ᵥ d k) := by
      rw [hmulN]; abel
    rw [hy_eq]
    exact L.sub_mem hleft hsumL
  have hyB : y ∈ B := (hmemB y).mpr ⟨hyL, hyC⟩
  have hmulj := congrArg (realZPow hJdet (j : ℤ) *ᵥ ·) hrep
  dsimp only [x] at hmulj
  rw [realZPow_mulVec_realZPow, add_neg_cancel, realZPow_zero, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_sum, realZPow_mulVec_realZPow] at hmulj
  let d' : ℕ → Fin n → ℝ := fun k ↦ if k = N then d N + y else d k
  have hz_sum : z = ∑ k ∈ Finset.Icc 1 N, realZPow hJdet ((j : ℤ) - (k : ℤ)) *ᵥ d' k := by
    have hNmem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN_pos, le_rfl⟩
    rw [hmulj, ← Finset.add_sum_erase _ _ hNmem, ← Finset.add_sum_erase _ _ hNmem]
    have hhead : realZPow hJdet ((j : ℤ) - (N : ℤ)) *ᵥ d' N =
        realZPow hJdet (j : ℤ) *ᵥ (realZPow hJdet (-(N : ℤ)) *ᵥ d N) +
          realZPow hJdet ((j : ℤ) + -(N : ℤ)) *ᵥ y := by
      dsimp only [d']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Matrix.mulVec_add,
        realZPow_mulVec_realZPow, sub_eq_add_neg]
    have htail : ∑ k ∈ (Finset.Icc 1 N).erase N, realZPow hJdet ((j : ℤ) - (k : ℤ)) *ᵥ d' k =
        ∑ k ∈ (Finset.Icc 1 N).erase N,
          realZPow hJdet (j : ℤ) *ᵥ (realZPow hJdet (-(k : ℤ)) *ᵥ d k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k ≠ N := (Finset.mem_erase.mp hk).1
      dsimp only [d']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkne, realZPow_mulVec_realZPow, sub_eq_add_neg]
    rw [hhead, htail]
    abel
  let idxMap : ℕ → ℤ := fun k ↦ (j : ℤ) - (k : ℤ)
  have hidxInj : Set.InjOn idxMap (Finset.Icc 1 N : Set ℕ) := fun k₁ _ k₂ _ h ↦ by
    dsimp only [idxMap] at h; omega
  let I : Finset ℤ := (Finset.Icc 1 N).image idxMap
  have hI_nonempty : I.Nonempty := ⟨idxMap 1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,
    hN_pos⟩, rfl⟩⟩
  refine (mem_posFinSet_iff hJdet (A_L : Set (Fin n → ℝ)) z).mpr
    ⟨I, fun t ↦ d' ((j : ℤ) - t).toNat, hI_nonempty, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    have htoNat : ((j : ℤ) - idxMap k).toNat = k := by dsimp only [idxMap]; omega
    dsimp only
    rw [htoNat]
    dsimp only [d']
    split_ifs with hkN
    · exact Finset.mem_coe.mpr (hadd_mem_AL (d N) (hdMem N (Finset.mem_Icc.mpr ⟨hN_pos, le_rfl⟩))
        y hyB)
    · exact Finset.mem_coe.mpr (hD_sub_AL (d k) (hdMem k hk))
  · rw [Finset.sum_image hidxInj, hz_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [idxMap]
    rw [show ((j : ℤ) - ((j : ℤ) - (k : ℤ))).toNat = k by omega]

/-- Explicit positional-representation form of the main existence theorem: for any nonsingular
integer matrix `M ∈ ℤ^{m × m}`, there exists a finite digit set `A : Finset (Fin m → ℤ)` such that
every `z : Fin m → ℤ` can be written as a nonempty finite sum `∑ k ∈ I, M^k *ᵥ d k` with
`d k ∈ A`. -/
theorem exists_finiteDigitSet_repr {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (hM : M.det ≠ 0) :
    ∃ A : Finset (Fin m → ℤ),
      ∀ z : Fin m → ℤ,
        ∃ (I : Finset ℤ) (d : ℤ → Fin m → ℤ),
          I.Nonempty ∧ (∀ k ∈ I, d k ∈ A) ∧
          intCastVec z =
            ∑ k ∈ I, realZPow (intMap_det_ne_zero hM) k *ᵥ intCastVec (d k) := by
  obtain ⟨A, hA⟩ := exists_finiteDigitSet_intPosFinSet M hM
  refine ⟨A, fun z ↦ ?_⟩
  have hz : intCastVec z ∈ intPosFinSet hM (A : Set (Fin m → ℤ)) := hA ⟨z, rfl⟩
  simpa only [mem_intPosFinSet_iff, Finset.mem_coe] using hz

/-- For every nonsingular integer matrix `M ∈ ℤ^{m × m}`, there exists a finite digit set
`D : Finset (Fin m → ℤ)` such that `intPosFinSet hM D = intZPowLattice M hM`. -/
theorem exists_finiteDigitSet_intPosFinSet_eq_intZPowLattice {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℤ) (hM : M.det ≠ 0) :
    ∃ D : Finset (Fin m → ℤ),
      intPosFinSet hM (D : Set (Fin m → ℤ)) = intZPowLattice M hM := by
  obtain ⟨D, hD⟩ := exists_finiteDigitSet_intPosFinSet M hM
  exact ⟨D, (intZPowLattice_eq_intPosFinSet_of_subset hD).symm⟩

/-- For every unimodular integer matrix `M ∈ ℤ^{m × m}` (`|M.det| = 1`), there exists a finite
digit set `D : Finset (Fin m → ℤ)` such that `intPosFinSet hM D = Set.range intCastVec`. -/
theorem exists_finiteDigitSet_intPosFinSet_eq_intRange_of_abs_det_eq_one {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℤ) (hM : M.det ≠ 0) (hdet : |M.det| = 1) :
    ∃ D : Finset (Fin m → ℤ),
      intPosFinSet hM (D : Set (Fin m → ℤ)) = Set.range (intCastVec (ι := Fin m)) := by
  obtain ⟨D, hD⟩ := exists_finiteDigitSet_intPosFinSet M hM
  exact ⟨D, intPosFinSet_eq_intRange_of_abs_det_eq_one hdet hD⟩

/-- For `exampleNilpotentModDetMatrix` (`M₁ = [[2, 1], [2, 2]]`), there exists a finite integer
digit set `D : Finset (Fin 2 → ℤ)` such that
`intPosFinSet exampleNilpotentModDetMatrix_det_ne_zero D = ratDenomLattice 2 2`. -/
theorem exists_finiteDigitSet_exampleNilpotentModDetMatrix_eq_ratDenomLattice :
    ∃ D : Finset (Fin 2 → ℤ),
      intPosFinSet exampleNilpotentModDetMatrix_det_ne_zero (D : Set (Fin 2 → ℤ)) =
        ratDenomLattice 2 exampleNilpotentModDetMatrix.det := by
  obtain ⟨D, hD⟩ := exists_finiteDigitSet_intPosFinSet exampleNilpotentModDetMatrix
    exampleNilpotentModDetMatrix_det_ne_zero
  exact ⟨D, (intPosFinSet_eq_ratDenomLattice_iff_pow_dvd_finset hD).mpr
    ⟨2, exampleNilpotentModDetMatrix_sq_dvd⟩⟩

end MainTheorem

end Papers.arxiv_2103_02599
