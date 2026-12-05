module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "On
   foundational discretization barriers in STFT phase retrieval", arXiv:2111.02227,
   https://arxiv.org/abs/2111.02227, DOI: https://doi.org/10.1007/s00041-022-09935-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Symmetry
public import Papers.arxiv_2111_02227.SequenceSpaces

import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# STFT Uniqueness Pairs, Lattice Geometry, Parallel Lines, and Deficiency

Foundational uniqueness-pair predicates, planar lattice and parallel-line geometry, rational row
dependence reductions, and STFT phase-retrieval deficiency and open-problem predicates for
`arXiv:2111.02227`:

1. **STFT phase-retrieval uniqueness pairs and real-valued sign equivalence**:
   `IsStftUniquenessPair`, the quotient forward map `stftForwardMap` on `lpPhaseQuotient`, its
   injectivity characterization `isStftUniquenessPair_iff_quotient_injective`, unindexed-image
   non-uniqueness `not_isStftUniquenessPair_of_exists_same_spectrogram`, and sign equivalence
   `lpPhaseEquiv_iff_eq_or_eq_neg_of_isRealValuedLp` on `Gabor.IsRealValuedLp`.
2. **Planar lattices, shifted lattices, rectangular lattices, and shifted parallel lines**:
   `latticeSet`, `shiftedLattice`, `rectLattice`, `parallelLines`, `shiftedParallelLines`,
   together with `rectLattice_eq_latticeSet_diag`, `parallelLines_pi_div_two`, and
   `rectLattice_subset_parallelLines_pi_div_two`.
3. **2D lattice containment in parallel lines**:
   `exists_parallelLines_superset_latticeSet` for every `2 × 2` real matrix (invertible or
   singular) and `exists_shiftedParallelLines_superset_shiftedLattice` for shifted lattices.
4. **Rational row dependence reduction**:
   `linearDependent_rat_pair_iff`, `exists_rectLattice_superset_of_row_rat_dep`, specializations to
   `GL (Fin 2) ℚ` and diagonal `GL (Fin 2) ℝ` matrices, and the proof-step witness
   `not_exists_rat_mul_eq_of_identity_gl2`.
5. **Separation, deficiency, and open-problem predicates**:
   `isSeparatedPlaneSet_latticeSet`, `isSeparatedPlaneSet_shiftedLattice`,
   `IsSeparatedPlaneSet.union_finset`, `IsStftDeficiency`, `isStftDeficiency_zero_iff`,
   `IsStftDeficiency.not_isStftUniquenessPair_of_pos`, `IsRealValuedSignRetrievalPair`,
   `isRealValuedSignRetrievalPair_iff_lpPhaseEquiv`,
   `IsStftUniquenessPair.isRealValuedSignRetrievalPair`, `RealValuedSignRetrievalFor`,
   `RealValuedSignRetrievalProblem`, `not_forall_ne_zero_realValuedSignRetrievalFor`,
   `SeparatedStftPhaseRetrievalProblem`, `FiniteDeficiencyLatticeProblem`, and
   `separatedStftPhaseRetrievalProblem_of_finiteDeficiencyLatticeProblem`.

## Main declarations

- **Uniqueness pairs & sign equivalence (`Papers.arxiv_2111_02227`)**: `IsStftUniquenessPair`,
  `isStftUniquenessPair_def`, `isStftUniquenessPair_iff`, `IsStftUniquenessPair.mono`,
  `not_isStftUniquenessPair_zero`, `stftForwardMap`, `stftForwardMap_def`,
  `stftForwardMap_apply`, `isStftUniquenessPair_iff_quotient_injective`,
  `not_isStftUniquenessPair_of_same_spectrogram`,
  `not_isStftUniquenessPair_of_exists_same_spectrogram`,
  `lpPhaseEquiv_iff_eq_or_eq_neg_of_isRealValuedLp`.
- **Lattice & parallel-line sets (`Papers.arxiv_2111_02227`)**: `latticeSet`, `latticeSet_def`,
  `mem_latticeSet_iff`, `shiftedLattice`, `shiftedLattice_def`, `mem_shiftedLattice_iff`,
  `mem_shiftedLattice_iff_sub`, `rectLattice`, `rectLattice_def`, `mem_rectLattice_iff`,
  `parallelLines`, `parallelLines_def`, `mem_parallelLines_iff`, `shiftedParallelLines`,
  `shiftedParallelLines_def`, `mem_shiftedParallelLines_iff`, `mem_shiftedParallelLines_iff_sub`,
  `rectLattice_eq_latticeSet_diag`, `parallelLines_pi_div_two`,
  `rectLattice_subset_parallelLines_pi_div_two`.
- **Parallel-line containment (`Papers.arxiv_2111_02227`)**:
  `exists_parallelLines_superset_latticeSet`,
  `exists_shiftedParallelLines_superset_shiftedLattice`.
- **Rational row dependence (`Papers.arxiv_2111_02227`)**: `linearDependent_rat_pair_iff`,
  `exists_rectLattice_superset_of_row_rat_dep`, `not_linearIndependent_rat_pair_cast`,
  `row_rat_dep_of_gl2_rat`, `exists_rectLattice_superset_of_gl2_rat`,
  `not_linearIndependent_rat_diag_rows`, `exists_rectLattice_superset_of_diag_gl2`,
  `not_exists_rat_mul_eq_of_identity_gl2`.
- **Deficiency & open problems (`Papers.arxiv_2111_02227`)**: `isSeparatedPlaneSet_latticeSet`,
  `isSeparatedPlaneSet_shiftedLattice`, `IsSeparatedPlaneSet.union_finset`, `IsStftDeficiency`,
  `isStftDeficiency_def`, `isStftDeficiency_coe`, `isStftDeficiency_top`,
  `isStftDeficiency_zero_iff`, `IsStftDeficiency.not_isStftUniquenessPair_of_pos`,
  `not_isStftDeficiency_zero_of_not_isStftUniquenessPair`, `IsRealValuedSignRetrievalPair`,
  `isRealValuedSignRetrievalPair_def`, `isRealValuedSignRetrievalPair_iff`,
  `isRealValuedSignRetrievalPair_iff_lpPhaseEquiv`,
  `IsStftUniquenessPair.isRealValuedSignRetrievalPair`, `RealValuedSignRetrievalFor`,
  `realValuedSignRetrievalFor_def`, `realValuedSignRetrievalFor_iff`,
  `RealValuedSignRetrievalProblem`, `not_forall_ne_zero_realValuedSignRetrievalFor`,
  `SeparatedStftPhaseRetrievalProblem`, `FiniteDeficiencyLatticeProblem`,
  `separatedStftPhaseRetrievalProblem_of_finiteDeficiencyLatticeProblem`.

## Source correspondence

From `main.tex`:
- Section 1.1 (lines 202–215, `\label{definition:uniqueness_pair}`): `IsStftUniquenessPair`,
  `stftForwardMap`, `isStftUniquenessPair_iff_quotient_injective`, `latticeSet`, `shiftedLattice`.
- Section 1.1 & Section 3.2 (lines 217–221, 637–681, `\label{thm:main_lattice}`):
  `parallelLines`, `shiftedParallelLines`, `exists_parallelLines_superset_latticeSet`,
  `exists_shiftedParallelLines_superset_shiftedLattice`.
- Section 1.1 & Section 3.3 (lines 237–252, 733–781, `\label{thm:main_R_valued}`):
  `lpPhaseEquiv_iff_eq_or_eq_neg_of_isRealValuedLp`, `rectLattice`,
  `rectLattice_eq_latticeSet_diag`, `parallelLines_pi_div_two`,
  `rectLattice_subset_parallelLines_pi_div_two`, `linearDependent_rat_pair_iff`,
  `exists_rectLattice_superset_of_row_rat_dep`, `exists_rectLattice_superset_of_gl2_rat`,
  `exists_rectLattice_superset_of_diag_gl2`, `not_exists_rat_mul_eq_of_identity_gl2`.
- Section 4.3 (lines 815–846, `\label{problem1}`, `\label{problem2}`):
  `isSeparatedPlaneSet_latticeSet`, `IsSeparatedPlaneSet.union_finset`, `IsStftDeficiency`,
  `isStftDeficiency_zero_iff`, `IsStftDeficiency.not_isStftUniquenessPair_of_pos`,
  `RealValuedSignRetrievalProblem`, `SeparatedStftPhaseRetrievalProblem`,
  `FiniteDeficiencyLatticeProblem`,
  `separatedStftPhaseRetrievalProblem_of_finiteDeficiencyLatticeProblem`.

## Formalization notes

In `main.tex` (Section 4.3, lines 815–817), the real-valued
sign-retrieval problem is phrased for a given real-valued window `g \in L^2(\mathbb{R},
\mathbb{R})`; `RealValuedSignRetrievalFor g` captures the fixed-window question (which fails for
compactly supported windows such as `g = 1_{[0, 1)}`, as shown in
`not_forall_ne_zero_realValuedSignRetrievalFor`), while `RealValuedSignRetrievalProblem` asks for
existence of both `g` and `L` (parallel to `\label{problem1}` and `\label{problem2}`). Similarly,
in lines 840–841, `IsStftDeficiency g \Lambda N` formalizes existence of `N` adjoined points making
the union an STFT uniqueness pair, so non-uniqueness of `\Lambda` implies `0 < N`
(`IsStftDeficiency.not_isStftUniquenessPair_of_pos`).

In `main.tex` (Section 3.3, lines 761–773), Case 2 of the proof of
`\label{thm:main_R_valued}` writes `a = p b` and `c = q d` for `p, q \in \mathbb{Q}` from the
assumption that `(a, b)` and `(c, d)` are linearly dependent over `\mathbb{Q}`. As witnessed by
`not_exists_rat_mul_eq_of_identity_gl2`, for `L = I_2 \in \mathrm{GL}_2(\mathbb{R})` both rows
are `\mathbb{Q}`-linearly dependent (`a = 1`, `b = 0`), yet no `p \in \mathbb{Q}` satisfies
`a = p b`. The formal proof in `exists_rectLattice_superset_of_row_rat_dep` handles both `b = 0` and
`b \ne 0` symmetrically via integer relations `A x + B y = 0`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace Papers.arxiv_2111_02227

/-! ### 1. STFT phase-retrieval uniqueness pairs and real-valued sign equivalence -/

/-- A pair `(g, L)` consisting of a window `g ∈ L²(ℝ, ℂ)` and a sampling set `L ⊆ ℝ × ℝ` is a
uniqueness pair for the STFT phase retrieval problem if every `f, h ∈ L²(ℝ, ℂ)` whose STFT
magnitudes agree on `L` are globally phase-equivalent (`Gabor.LpPhaseEquiv f h`). -/
def IsStftUniquenessPair (g : Lp ℂ 2 (volume : Measure ℝ)) (L : Set (ℝ × ℝ)) : Prop :=
  ∀ f h : Lp ℂ 2 (volume : Measure ℝ),
    (∀ p ∈ L, ‖Gabor.stft g f p.1 p.2‖ = ‖Gabor.stft g h p.1 p.2‖) →
      Gabor.LpPhaseEquiv f h

/-- Definitional unfolding of `IsStftUniquenessPair`. -/
theorem isStftUniquenessPair_def (g : Lp ℂ 2 (volume : Measure ℝ)) (L : Set (ℝ × ℝ)) :
    IsStftUniquenessPair g L =
      (∀ f h : Lp ℂ 2 (volume : Measure ℝ),
        (∀ p ∈ L, ‖Gabor.stft g f p.1 p.2‖ = ‖Gabor.stft g h p.1 p.2‖) →
          Gabor.LpPhaseEquiv f h) := by rfl

/-- Characterization of `IsStftUniquenessPair`. -/
@[simp, grind =]
theorem isStftUniquenessPair_iff {g : Lp ℂ 2 (volume : Measure ℝ)} {L : Set (ℝ × ℝ)} :
    IsStftUniquenessPair g L ↔
      ∀ f h : Lp ℂ 2 (volume : Measure ℝ),
        (∀ p ∈ L, ‖Gabor.stft g f p.1 p.2‖ = ‖Gabor.stft g h p.1 p.2‖) →
          Gabor.LpPhaseEquiv f h := by rfl

/-- Enlarging the sampling set preserves the STFT uniqueness-pair property. -/
theorem IsStftUniquenessPair.mono {g : Lp ℂ 2 (volume : Measure ℝ)} {L₁ L₂ : Set (ℝ × ℝ)}
    (hsub : L₁ ⊆ L₂) (hL₁ : IsStftUniquenessPair g L₁) : IsStftUniquenessPair g L₂ :=
  fun f h heq ↦ hL₁ f h fun p hp ↦ heq p (hsub hp)

/-- The zero window never forms an STFT uniqueness pair with any sampling set `L ⊆ ℝ × ℝ`. -/
theorem not_isStftUniquenessPair_zero (L : Set (ℝ × ℝ)) :
    ¬ IsStftUniquenessPair (0 : Lp ℂ 2 (volume : Measure ℝ)) L := by
  intro huniq
  have heq : ∀ p ∈ L,
      ‖Gabor.stft (0 : Lp ℂ 2 (volume : Measure ℝ)) 0 p.1 p.2‖ =
        ‖Gabor.stft (0 : Lp ℂ 2 (volume : Measure ℝ)) Gabor.gaussianWindowLp p.1 p.2‖ := by
    intro p _
    rw [Gabor.stft_zero_left, Gabor.stft_zero_left]
  have hpe : Gabor.LpPhaseEquiv (0 : Lp ℂ 2 (volume : Measure ℝ)) Gabor.gaussianWindowLp :=
    huniq 0 Gabor.gaussianWindowLp heq
  rw [Gabor.lpPhaseEquiv_iff] at hpe
  obtain ⟨θ, hθ⟩ := hpe
  have hexp_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rcases smul_eq_zero.mp hθ.symm with h0 | hg0
  · exact hexp_ne h0
  · exact Gabor.gaussianWindowLp_ne_zero hg0

/-- The spectrogram forward map `L²(ℝ, ℂ) / ~ → (L → ℝ)` sending `lpPhaseMk f` to
`fun p ↦ ‖Gabor.stft g f p.1 p.2‖`. -/
def stftForwardMap (g : Lp ℂ 2 (volume : Measure ℝ)) (L : Set (ℝ × ℝ)) :
    lpPhaseQuotient → (L → ℝ) :=
  Quotient.lift (fun f (p : L) ↦ ‖Gabor.stft g f p.1.1 p.1.2‖) fun f h hfh ↦ by
    funext p
    exact Gabor.norm_stft_of_lpPhaseEquiv g (lpPhaseSetoid_r_iff.mp hfh) p.1.1 p.1.2

/-- Definitional unfolding of `stftForwardMap`. -/
theorem stftForwardMap_def (g : Lp ℂ 2 (volume : Measure ℝ)) (L : Set (ℝ × ℝ)) :
    stftForwardMap g L =
      Quotient.lift (fun f (p : L) ↦ ‖Gabor.stft g f p.1.1 p.1.2‖) fun _f _h hfh ↦
        funext fun p ↦ Gabor.norm_stft_of_lpPhaseEquiv g (lpPhaseSetoid_r_iff.mp hfh)
          p.1.1 p.1.2 := by rfl

/-- Evaluation of `stftForwardMap` on a quotient class `lpPhaseMk f`. -/
@[simp, grind =]
theorem stftForwardMap_apply (g : Lp ℂ 2 (volume : Measure ℝ)) (L : Set (ℝ × ℝ))
    (f : Lp ℂ 2 (volume : Measure ℝ)) (p : L) :
    stftForwardMap g L (lpPhaseMk f) p = ‖Gabor.stft g f p.1.1 p.1.2‖ := by
  rw [stftForwardMap_def, lpPhaseMk_def]
  rfl

/-- `(g, L)` is an STFT uniqueness pair if and only if the quotient forward operator
`stftForwardMap g L : lpPhaseQuotient → (L → ℝ)` is injective. -/
theorem isStftUniquenessPair_iff_quotient_injective
    (g : Lp ℂ 2 (volume : Measure ℝ)) (L : Set (ℝ × ℝ)) :
    IsStftUniquenessPair g L ↔ Function.Injective (stftForwardMap g L) := by
  constructor
  · intro huniq q₁ q₂ hq
    obtain ⟨f₁, rfl⟩ := lpPhaseMk_surjective q₁
    obtain ⟨f₂, rfl⟩ := lpPhaseMk_surjective q₂
    rw [lpPhaseMk_eq_iff]
    refine huniq f₁ f₂ fun p hp ↦ ?_
    have hp' := congrFun hq ⟨p, hp⟩
    simpa only [stftForwardMap_apply] using hp'
  · intro hinj f h heq
    rw [← lpPhaseMk_eq_iff]
    apply hinj
    funext p
    simp only [stftForwardMap_apply]
    exact heq p.1 p.2

/-- If two non-phase-equivalent signals have identical STFT magnitudes at every point of `L`, then
`(g, L)` is not a uniqueness pair and their unindexed spectrogram image sets over `L` agree. -/
theorem not_isStftUniquenessPair_of_same_spectrogram
    {g f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)} {L : Set (ℝ × ℝ)}
    (heq : ∀ p ∈ L, ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖)
    (hne : ¬ Gabor.LpPhaseEquiv f₁ f₂) :
    ¬ IsStftUniquenessPair g L ∧
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₁ p.1 p.2‖) '' L =
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₂ p.1 p.2‖) '' L :=
  ⟨fun huniq ↦ hne (huniq f₁ f₂ heq), Set.image_congr heq⟩

/-- Existence of two non-phase-equivalent signals with matching STFT magnitudes on `L` implies both
that `(g, L)` is not an STFT uniqueness pair and that the unindexed spectrogram image sets agree. -/
theorem not_isStftUniquenessPair_of_exists_same_spectrogram
    {g : Lp ℂ 2 (volume : Measure ℝ)} {L : Set (ℝ × ℝ)}
    (h : ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
      (∀ p ∈ L, ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) ∧
        ¬ Gabor.LpPhaseEquiv f₁ f₂) :
    ¬ IsStftUniquenessPair g L ∧
      ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₁ p.1 p.2‖) '' L =
          (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₂ p.1 p.2‖) '' L ∧
        ¬ Gabor.LpPhaseEquiv f₁ f₂ := by
  obtain ⟨f₁, f₂, heq, hne⟩ := h
  have hres := not_isStftUniquenessPair_of_same_spectrogram heq hne
  exact ⟨hres.1, f₁, f₂, hres.2, hne⟩

/-- Two almost everywhere real-valued `L²(ℝ, ℂ)` functions are globally phase-equivalent if and
only if they agree up to a sign (`f₁ = f₂ ∨ f₁ = -f₂`). -/
theorem lpPhaseEquiv_iff_eq_or_eq_neg_of_isRealValuedLp
    {f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hf₁ : Gabor.IsRealValuedLp f₁) (hf₂ : Gabor.IsRealValuedLp f₂) :
    Gabor.LpPhaseEquiv f₁ f₂ ↔ f₁ = f₂ ∨ f₁ = -f₂ := by
  constructor
  · intro hpe
    rw [Gabor.lpPhaseEquiv_iff] at hpe
    obtain ⟨θ, hθ⟩ := hpe
    by_cases hf₂0 : f₂ = 0
    · left
      rw [hθ, hf₂0, smul_zero]
    · have hs₁ : star f₁ = f₁ := (Gabor.isRealValuedLp_iff_star_eq_self f₁).mp hf₁
      have hs₂ : star f₂ = f₂ := (Gabor.isRealValuedLp_iff_star_eq_self f₂).mp hf₂
      let u : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hstar_eq : u • f₂ = star u • f₂ := by
        calc u • f₂ = f₁ := hθ.symm
          _ = star f₁ := hs₁.symm
          _ = star (u • f₂) := by rw [hθ]
          _ = star u • star f₂ := star_smul u f₂
          _ = star u • f₂ := by rw [hs₂]
      have hsub : (u - star u) • f₂ = 0 := by
        rw [sub_smul, hstar_eq, sub_self]
      have hu_star : u = star u := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hf₂0)
      have hu_im : u.im = 0 := by
        have him := congrArg Complex.im hu_star
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hu_abs : |u.re| = 1 := by
        have hu_re : u = (u.re : ℂ) := Complex.ext rfl (by simp [hu_im])
        rw [hu_re, Complex.norm_real, Real.norm_eq_abs] at hu_norm
        exact hu_norm
      rcases abs_eq zero_le_one |>.mp hu_abs with hre1 | hre_neg1
      · left
        have hu1 : u = 1 := Complex.ext hre1 hu_im
        rw [hθ, show Complex.exp (Complex.I * (θ : ℂ)) = u from rfl, hu1, one_smul]
      · right
        have hu_neg1 : u = -1 := Complex.ext (by simpa using hre_neg1) (by simpa using hu_im)
        rw [hθ, show Complex.exp (Complex.I * (θ : ℂ)) = u from rfl, hu_neg1, neg_one_smul]
  · rintro (rfl | rfl)
    · exact Gabor.lpPhaseEquiv_refl f₁
    · rw [Gabor.lpPhaseEquiv_iff]
      exact ⟨Real.pi, by rw [mul_comm, Complex.exp_pi_mul_I, neg_one_smul]⟩

/-! ### 2. Lattices, shifted lattices, rectangular lattices, and shifted parallel lines -/

/-- The lattice `L ℤ² ⊆ ℝ × ℝ` generated by a `2 × 2` real matrix `L`. -/
def latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ m n : ℤ, p = (L 0 0 * m + L 0 1 * n, L 1 0 * m + L 1 1 * n)}

/-- Definitional unfolding of `latticeSet`. -/
theorem latticeSet_def (L : Matrix (Fin 2) (Fin 2) ℝ) :
    latticeSet L = {p | ∃ m n : ℤ, p = (L 0 0 * m + L 0 1 * n, L 1 0 * m + L 1 1 * n)} := by rfl

/-- Membership characterization for `latticeSet`. -/
@[simp, grind =]
theorem mem_latticeSet_iff {L : Matrix (Fin 2) (Fin 2) ℝ} {p : ℝ × ℝ} :
    p ∈ latticeSet L ↔ ∃ m n : ℤ, p = (L 0 0 * m + L 0 1 * n, L 1 0 * m + L 1 1 * n) := by rfl

/-- The shifted lattice `z + L ℤ² ⊆ ℝ × ℝ`. -/
def shiftedLattice (z : ℝ × ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  {z + p | p ∈ latticeSet L}

/-- Definitional unfolding of `shiftedLattice`. -/
theorem shiftedLattice_def (z : ℝ × ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ) :
    shiftedLattice z L = {z + p | p ∈ latticeSet L} := by rfl

/-- Membership characterization for `shiftedLattice` as `q = z + p` with `p ∈ latticeSet L`. -/
theorem mem_shiftedLattice_iff {z : ℝ × ℝ} {L : Matrix (Fin 2) (Fin 2) ℝ} {q : ℝ × ℝ} :
    q ∈ shiftedLattice z L ↔ ∃ p ∈ latticeSet L, q = z + p := by
  simp only [shiftedLattice_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨p, hp, heq⟩ ↦ ⟨p, hp, heq.symm⟩, fun ⟨p, hp, heq⟩ ↦ ⟨p, hp, heq.symm⟩⟩

/-- Translation characterization of membership in `shiftedLattice`. -/
theorem mem_shiftedLattice_iff_sub {z : ℝ × ℝ} {L : Matrix (Fin 2) (Fin 2) ℝ} {q : ℝ × ℝ} :
    q ∈ shiftedLattice z L ↔ q - z ∈ latticeSet L := by
  rw [mem_shiftedLattice_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa only [add_sub_cancel_left] using hp
  · intro hsub
    exact ⟨q - z, hsub, (add_sub_cancel z q).symm⟩

/-- Shifting a lattice by `0` recovers the unshifted lattice. -/
@[simp, grind =]
theorem shiftedLattice_zero (L : Matrix (Fin 2) (Fin 2) ℝ) :
    shiftedLattice 0 L = latticeSet L := by
  ext p
  simp [mem_shiftedLattice_iff_sub]

/-- The rectangular lattice `α ℤ × β ℤ ⊆ ℝ × ℝ`. -/
def rectLattice (α β : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ m n : ℤ, p = (α * m, β * n)}

/-- Definitional unfolding of `rectLattice`. -/
theorem rectLattice_def (α β : ℝ) :
    rectLattice α β = {p | ∃ m n : ℤ, p = (α * m, β * n)} := by rfl

/-- Membership characterization for `rectLattice`. -/
@[simp, grind =]
theorem mem_rectLattice_iff {α β : ℝ} {p : ℝ × ℝ} :
    p ∈ rectLattice α β ↔ ∃ m n : ℤ, p = (α * m, β * n) := by rfl

/-- The rotated parallel-lines set `R_θ (ℝ × h ℤ) ⊆ ℝ × ℝ`. -/
def parallelLines (θ h : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ (x : ℝ) (n : ℤ),
    p = (x * Real.cos θ - (n * h) * Real.sin θ, x * Real.sin θ + (n * h) * Real.cos θ)}

/-- Definitional unfolding of `parallelLines`. -/
theorem parallelLines_def (θ h : ℝ) :
    parallelLines θ h =
      {p | ∃ (x : ℝ) (n : ℤ),
        p = (x * Real.cos θ - (n * h) * Real.sin θ,
          x * Real.sin θ + (n * h) * Real.cos θ)} := by rfl

/-- Membership characterization for `parallelLines`. -/
@[simp, grind =]
theorem mem_parallelLines_iff {θ h : ℝ} {p : ℝ × ℝ} :
    p ∈ parallelLines θ h ↔ ∃ (x : ℝ) (n : ℤ),
      p = (x * Real.cos θ - (n * h) * Real.sin θ,
        x * Real.sin θ + (n * h) * Real.cos θ) := by rfl

/-- The shifted rotated parallel-lines set `z + R_θ (ℝ × h ℤ) ⊆ ℝ × ℝ`. -/
def shiftedParallelLines (z : ℝ × ℝ) (θ h : ℝ) : Set (ℝ × ℝ) :=
  {z + p | p ∈ parallelLines θ h}

/-- Definitional unfolding of `shiftedParallelLines`. -/
theorem shiftedParallelLines_def (z : ℝ × ℝ) (θ h : ℝ) :
    shiftedParallelLines z θ h = {z + p | p ∈ parallelLines θ h} := by rfl

/-- Membership characterization for `shiftedParallelLines`. -/
theorem mem_shiftedParallelLines_iff {z : ℝ × ℝ} {θ h : ℝ} {q : ℝ × ℝ} :
    q ∈ shiftedParallelLines z θ h ↔ ∃ p ∈ parallelLines θ h, q = z + p := by
  simp only [shiftedParallelLines_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨p, hp, heq⟩ ↦ ⟨p, hp, heq.symm⟩, fun ⟨p, hp, heq⟩ ↦ ⟨p, hp, heq.symm⟩⟩

/-- Translation characterization of membership in `shiftedParallelLines`. -/
theorem mem_shiftedParallelLines_iff_sub {z : ℝ × ℝ} {θ h : ℝ} {q : ℝ × ℝ} :
    q ∈ shiftedParallelLines z θ h ↔ q - z ∈ parallelLines θ h := by
  rw [mem_shiftedParallelLines_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa only [add_sub_cancel_left] using hp
  · intro hsub
    exact ⟨q - z, hsub, (add_sub_cancel z q).symm⟩

/-- Shifting parallel lines by `0` recovers `parallelLines θ h`. -/
@[simp, grind =]
theorem shiftedParallelLines_zero (θ h : ℝ) :
    shiftedParallelLines 0 θ h = parallelLines θ h := by
  ext p
  simp [mem_shiftedParallelLines_iff_sub]

/-- A rectangular lattice `α ℤ × β ℤ` equals the lattice generated by the diagonal matrix
`Matrix.diagonal ![α, β]`. -/
theorem rectLattice_eq_latticeSet_diag (α β : ℝ) :
    rectLattice α β = latticeSet (Matrix.diagonal ![α, β]) := by
  ext p
  simp only [mem_rectLattice_iff, mem_latticeSet_iff, Matrix.diagonal_apply, Fin.isValue]
  refine ⟨fun ⟨m, n, hp⟩ ↦ ⟨m, n, ?_⟩, fun ⟨m, n, hp⟩ ↦ ⟨m, n, ?_⟩⟩ <;>
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hp

/-- At rotation angle `π / 2`, `parallelLines (Real.pi / 2) h` is the family of vertical lines
`{(-(n * h), x) : x ∈ ℝ, n ∈ ℤ}`. -/
theorem parallelLines_pi_div_two (h : ℝ) :
    parallelLines (Real.pi / 2) h = {p : ℝ × ℝ | ∃ (x : ℝ) (n : ℤ), p = (-(n * h), x)} := by
  ext p
  simp only [mem_parallelLines_iff, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero,
    zero_sub, mul_one, add_zero, Set.mem_ofPred_eq]

/-- Every rectangular lattice `α ℤ × β ℤ` is contained in the vertical parallel lines
`parallelLines (Real.pi / 2) |α|`. -/
theorem rectLattice_subset_parallelLines_pi_div_two (α β : ℝ) :
    rectLattice α β ⊆ parallelLines (Real.pi / 2) |α| := by
  rw [parallelLines_pi_div_two]
  rintro _ ⟨m, n, rfl⟩
  rcases le_total 0 α with hα | hα
  · refine ⟨β * n, -m, ?_⟩
    rw [abs_of_nonneg hα, Int.cast_neg]
    ring_nf
  · refine ⟨β * n, m, ?_⟩
    rw [abs_of_nonpos hα]
    ring_nf

/-! ### 3. 2D lattice containment in parallel lines -/

private lemma exists_orth_dir (u v : ℝ) :
    ∃ θ : ℝ, u * (-Real.sin θ) + v * Real.cos θ = 0 := by
  by_cases huv : u = 0 ∧ v = 0
  · exact ⟨0, by simp [huv.1, huv.2]⟩
  · let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    have hz : z ≠ 0 := by
      intro hz0
      apply huv
      refine ⟨?_, ?_⟩
      · simpa [z] using congrArg Complex.re hz0
      · simpa [z] using congrArg Complex.im hz0
    refine ⟨Complex.arg z, ?_⟩
    rw [Complex.cos_arg hz, Complex.sin_arg z]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add]
    ring

private lemma mem_parallelLines_of_dot_orth {θ h : ℝ} {p : ℝ × ℝ} {k : ℤ}
    (hk : p.1 * (-Real.sin θ) + p.2 * Real.cos θ = (k : ℝ) * h) :
    p ∈ parallelLines θ h := by
  rw [mem_parallelLines_iff]
  refine ⟨p.1 * Real.cos θ + p.2 * Real.sin θ, k, ?_⟩
  have h1 : (p.1 * Real.cos θ + p.2 * Real.sin θ) * Real.cos θ -
      ((k : ℝ) * h) * Real.sin θ = p.1 := by
    calc (p.1 * Real.cos θ + p.2 * Real.sin θ) * Real.cos θ - ((k : ℝ) * h) * Real.sin θ
        = (p.1 * Real.cos θ + p.2 * Real.sin θ) * Real.cos θ -
            (p.1 * (-Real.sin θ) + p.2 * Real.cos θ) * Real.sin θ := by rw [← hk]
      _ = p.1 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = p.1 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = p.1 := mul_one _
  have h2 : (p.1 * Real.cos θ + p.2 * Real.sin θ) * Real.sin θ +
      ((k : ℝ) * h) * Real.cos θ = p.2 := by
    calc (p.1 * Real.cos θ + p.2 * Real.sin θ) * Real.sin θ + ((k : ℝ) * h) * Real.cos θ
        = (p.1 * Real.cos θ + p.2 * Real.sin θ) * Real.sin θ +
            (p.1 * (-Real.sin θ) + p.2 * Real.cos θ) * Real.cos θ := by rw [← hk]
      _ = p.2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = p.2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = p.2 := mul_one _
  exact Prod.ext h1.symm h2.symm

/-- Every planar lattice `latticeSet L` generated by an arbitrary `2 × 2` real matrix `L` (whether
invertible or singular) is contained in some family of parallel lines `parallelLines θ h` with
`0 < h`. -/
theorem exists_parallelLines_superset_latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ θ h : ℝ, 0 < h ∧ latticeSet L ⊆ parallelLines θ h := by
  by_cases hc0 : L 0 0 = 0 ∧ L 1 0 = 0
  · obtain ⟨θ, hθ⟩ := exists_orth_dir (L 0 1) (L 1 1)
    refine ⟨θ, 1, one_pos, ?_⟩
    rintro _ ⟨m, n, rfl⟩
    refine mem_parallelLines_of_dot_orth (k := 0) ?_
    simp only [hc0.1, hc0.2, zero_mul, zero_add, Int.cast_zero]
    calc (L 0 1 * (n : ℝ)) * (-Real.sin θ) + (L 1 1 * (n : ℝ)) * Real.cos θ
        = (n : ℝ) * (L 0 1 * (-Real.sin θ) + L 1 1 * Real.cos θ) := by ring
      _ = 0 := by rw [hθ, mul_zero]
  · obtain ⟨θ, hθ⟩ := exists_orth_dir (L 0 0) (L 1 0)
    let δ : ℝ := L 0 1 * (-Real.sin θ) + L 1 1 * Real.cos θ
    let h : ℝ := if δ = 0 then 1 else |δ|
    have hh : 0 < h := by
      dsimp only [h]
      split_ifs with hδ
      · exact one_pos
      · exact abs_pos.mpr hδ
    refine ⟨θ, h, hh, ?_⟩
    rintro _ ⟨m, n, rfl⟩
    have hdot :
        (L 0 0 * (m : ℝ) + L 0 1 * (n : ℝ)) * (-Real.sin θ) +
          (L 1 0 * (m : ℝ) + L 1 1 * (n : ℝ)) * Real.cos θ = (n : ℝ) * δ := by
      calc (L 0 0 * (m : ℝ) + L 0 1 * (n : ℝ)) * (-Real.sin θ) +
              (L 1 0 * (m : ℝ) + L 1 1 * (n : ℝ)) * Real.cos θ
          = (m : ℝ) * (L 0 0 * (-Real.sin θ) + L 1 0 * Real.cos θ) +
              (n : ℝ) * (L 0 1 * (-Real.sin θ) + L 1 1 * Real.cos θ) := by ring
        _ = (n : ℝ) * δ := by rw [hθ, mul_zero, zero_add]
    by_cases hδ : δ = 0
    · refine mem_parallelLines_of_dot_orth (k := 0) ?_
      rw [hdot, hδ, mul_zero, Int.cast_zero, zero_mul]
    · rcases lt_or_gt_of_ne hδ with hneg | hpos
      · refine mem_parallelLines_of_dot_orth (k := -n) ?_
        have hval : h = -δ := by simp [h, hδ, abs_of_neg hneg]
        rw [hdot, hval, Int.cast_neg]
        ring
      · refine mem_parallelLines_of_dot_orth (k := n) ?_
        have hval : h = δ := by simp [h, hδ, abs_of_pos hpos]
        rw [hdot, hval]

/-- Every shifted planar lattice `shiftedLattice z L` is contained in some family of shifted
parallel lines `shiftedParallelLines z θ h` with `0 < h`. -/
theorem exists_shiftedParallelLines_superset_shiftedLattice
    (z : ℝ × ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ θ h : ℝ, 0 < h ∧ shiftedLattice z L ⊆ shiftedParallelLines z θ h := by
  obtain ⟨θ, h, hh, hsub⟩ := exists_parallelLines_superset_latticeSet L
  refine ⟨θ, h, hh, fun q hq ↦ ?_⟩
  rw [mem_shiftedLattice_iff] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  rw [mem_shiftedParallelLines_iff]
  exact ⟨p, hsub hp, rfl⟩

/-! ### 4. Rational row dependence reduction and proof-step witness -/

/-- A pair `(x, y) : ℝ × ℝ` is linearly dependent over `ℚ` if and only if there exist `r, s : ℚ`,
not both zero, with `(r : ℝ) * x + (s : ℝ) * y = 0`. -/
theorem linearDependent_rat_pair_iff (x y : ℝ) :
    ¬ LinearIndependent ℚ ![x, y] ↔
      ∃ r s : ℚ, (r ≠ 0 ∨ s ≠ 0) ∧ (r : ℝ) * x + (s : ℝ) * y = 0 := by
  rw [Fintype.linearIndependent_iff]
  push Not
  constructor
  · rintro ⟨g, hg, i, hi⟩
    refine ⟨g 0, g 1, ?_, ?_⟩
    · fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · simpa [Fin.sum_univ_two, Rat.smul_def, Matrix.cons_val_zero,
        Matrix.cons_val_one] using hg
  · rintro ⟨r, s, hrs, hsum⟩
    refine ⟨![r, s], ?_, ?_⟩
    · simpa [Fin.sum_univ_two, Rat.smul_def, Matrix.cons_val_zero,
        Matrix.cons_val_one] using hsum
    · rcases hrs with hr | hs
      · exact ⟨0, by simpa⟩
      · exact ⟨1, by simpa⟩

private lemma exists_common_step_of_rat_dep {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hdep : ¬ LinearIndependent ℚ ![x, y]) :
    ∃ α : ℝ, α ≠ 0 ∧ ∀ m n : ℤ, ∃ w : ℤ, x * m + y * n = α * w := by
  rw [linearDependent_rat_pair_iff] at hdep
  obtain ⟨r, s, hrs, hlin⟩ := hdep
  let A : ℤ := r.num * (s.den : ℤ)
  let B : ℤ := s.num * (r.den : ℤ)
  have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  have hs_eq : (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := Rat.cast_def s
  have hr_den : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hs_den : (s.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
  have hAB_lin : (A : ℝ) * x + (B : ℝ) * y = 0 := by
    have hmul := congrArg (fun t : ℝ ↦ ((r.den : ℝ) * (s.den : ℝ)) * t) hlin
    simp only [mul_zero] at hmul
    rw [← hmul, hr_eq, hs_eq]
    simp only [A, B, Int.cast_mul, Int.cast_natCast]
    field_simp [hr_den, hs_den]
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    rcases hrs with hr | hs
    · left
      exact mul_ne_zero (Rat.num_ne_zero.mpr hr) (Nat.cast_ne_zero.mpr s.den_nz)
    · right
      exact mul_ne_zero (Rat.num_ne_zero.mpr hs) (Nat.cast_ne_zero.mpr r.den_nz)
  rcases hAB_ne with hA | hB
  · have hy : y ≠ 0 := by
      intro hy0
      rw [hy0, mul_zero, add_zero] at hAB_lin
      have hx0 : x = 0 := (mul_eq_zero.mp hAB_lin).resolve_left (Int.cast_ne_zero.mpr hA)
      exact hxy.elim (· hx0) (· hy0)
    have hx_eq : x = -((B : ℝ) / (A : ℝ)) * y := by
      have hA_r : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
      have hAx : (A : ℝ) * x = -((B : ℝ) * y) := eq_neg_of_add_eq_zero_left hAB_lin
      field_simp [hA_r]
      linarith
    refine ⟨y / (A : ℝ), div_ne_zero hy (Int.cast_ne_zero.mpr hA), fun m n ↦ ?_⟩
    refine ⟨(A * n - B * m : ℤ), ?_⟩
    have hA_r : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
    rw [hx_eq]
    push_cast
    field_simp [hA_r]
    ring
  · have hx : x ≠ 0 := by
      intro hx0
      rw [hx0, mul_zero, zero_add] at hAB_lin
      have hy0 : y = 0 := (mul_eq_zero.mp hAB_lin).resolve_left (Int.cast_ne_zero.mpr hB)
      exact hxy.elim (· hx0) (· hy0)
    have hy_eq : y = -((A : ℝ) / (B : ℝ)) * x := by
      have hB_r : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
      have hBy : (B : ℝ) * y = -((A : ℝ) * x) := eq_neg_of_add_eq_zero_right hAB_lin
      field_simp [hB_r]
      linarith
    refine ⟨x / (B : ℝ), div_ne_zero hx (Int.cast_ne_zero.mpr hB), fun m n ↦ ?_⟩
    refine ⟨(B * m - A * n : ℤ), ?_⟩
    have hB_r : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
    rw [hy_eq]
    push_cast
    field_simp [hB_r]
    ring

private lemma gl2_row_ne_zero (L : GL (Fin 2) ℝ) (i : Fin 2) :
    (L : Matrix (Fin 2) (Fin 2) ℝ) i 0 ≠ 0 ∨ (L : Matrix (Fin 2) (Fin 2) ℝ) i 1 ≠ 0 := by
  have hdet : (L : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero L
  rw [Matrix.det_fin_two] at hdet
  match i with
  | 0 =>
      by_contra h
      push Not at h
      exact hdet (by simp [h.1, h.2])
  | 1 =>
      by_contra h
      push Not at h
      exact hdet (by simp [h.1, h.2])

/-- If both rows of `L : GL (Fin 2) ℝ` are linearly dependent over `ℚ`, then `latticeSet L` is
contained in a rectangular lattice `rectLattice α β` with `α ≠ 0` and `β ≠ 0`. -/
theorem exists_rectLattice_superset_of_row_rat_dep (L : GL (Fin 2) ℝ)
    (hrow0 : ¬ LinearIndependent ℚ
      ![(L : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 0 1])
    (hrow1 : ¬ LinearIndependent ℚ
      ![(L : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 1 1]) :
    ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧ latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) ⊆ rectLattice α β := by
  obtain ⟨α, hα, hw0⟩ := exists_common_step_of_rat_dep (gl2_row_ne_zero L 0) hrow0
  obtain ⟨β, hβ, hw1⟩ := exists_common_step_of_rat_dep (gl2_row_ne_zero L 1) hrow1
  refine ⟨α, β, hα, hβ, ?_⟩
  rintro _ ⟨m, n, rfl⟩
  obtain ⟨w₁, hw₁⟩ := hw0 m n
  obtain ⟨w₂, hw₂⟩ := hw1 m n
  exact ⟨w₁, w₂, Prod.ext hw₁ hw₂⟩

/-- Any pair of rational numbers cast into `ℝ` is `ℚ`-linearly dependent. -/
theorem not_linearIndependent_rat_pair_cast (q₀ q₁ : ℚ) :
    ¬ LinearIndependent ℚ ![(q₀ : ℝ), (q₁ : ℝ)] := by
  rw [linearDependent_rat_pair_iff]
  by_cases hq : q₀ = 0 ∧ q₁ = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp [hq.1, hq.2]
  · refine ⟨q₁, -q₀, ?_, ?_⟩
    · rw [not_and_or] at hq
      rcases hq with h0 | h1
      · exact Or.inr (neg_ne_zero.mpr h0)
      · exact Or.inl h1
    · push_cast
      ring

/-- Every rational invertible matrix `M : GL (Fin 2) ℚ` mapped into `GL (Fin 2) ℝ` has
`ℚ`-linearly dependent rows. -/
theorem row_rat_dep_of_gl2_rat (M : GL (Fin 2) ℚ) :
    let L : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) M
    ¬ LinearIndependent ℚ
        ![(L : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 0 1] ∧
      ¬ LinearIndependent ℚ
        ![(L : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 1 1] := by
  intro L
  have hmap : ∀ i j : Fin 2, (L : Matrix (Fin 2) (Fin 2) ℝ) i j = ((M i j : ℚ) : ℝ) :=
    fun i j ↦ by
      change Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) M i j = _
      rw [Matrix.GeneralLinearGroup.map_apply]
      rfl
  rw [hmap 0 0, hmap 0 1, hmap 1 0, hmap 1 1]
  exact ⟨not_linearIndependent_rat_pair_cast _ _, not_linearIndependent_rat_pair_cast _ _⟩

/-- Every lattice generated by a rational invertible matrix `M : GL (Fin 2) ℚ` is contained in a
rectangular lattice `rectLattice α β` with `α ≠ 0` and `β ≠ 0`. -/
theorem exists_rectLattice_superset_of_gl2_rat (M : GL (Fin 2) ℚ) :
    let L : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) M
    ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧ latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) ⊆ rectLattice α β := by
  intro L
  have hrows := row_rat_dep_of_gl2_rat M
  exact exists_rectLattice_superset_of_row_rat_dep L hrows.1 hrows.2

/-- Both rows `![α, 0]` and `![0, β]` of a diagonal `2 × 2` real matrix are `ℚ`-linearly
dependent. -/
theorem not_linearIndependent_rat_diag_rows (α β : ℝ) :
    ¬ LinearIndependent ℚ ![α, (0 : ℝ)] ∧ ¬ LinearIndependent ℚ ![(0 : ℝ), β] := by
  rw [linearDependent_rat_pair_iff, linearDependent_rat_pair_iff]
  exact ⟨⟨0, 1, Or.inr one_ne_zero, by simp⟩, ⟨1, 0, Or.inl one_ne_zero, by simp⟩⟩

/-- Every diagonal invertible matrix `diag(α, β)` (`α ≠ 0`, `β ≠ 0`) has `ℚ`-linearly dependent
rows and generates `rectLattice α β`. -/
theorem exists_rectLattice_superset_of_diag_gl2 {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    let L : GL (Fin 2) ℝ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![α, β])
        (by simpa [Matrix.det_fin_two] using mul_ne_zero hα hβ)
    ¬ LinearIndependent ℚ
        ![(L : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 0 1] ∧
      ¬ LinearIndependent ℚ
        ![(L : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 1 1] ∧
      latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) ⊆ rectLattice α β := by
  intro L
  have hL : (L : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![α, β] := rfl
  have hrows : ¬ LinearIndependent ℚ
        ![(L : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 0 1] ∧
      ¬ LinearIndependent ℚ
        ![(L : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 1 1] := by
    simpa [hL] using not_linearIndependent_rat_diag_rows α β
  refine ⟨hrows.1, hrows.2, ?_⟩
  rw [hL, ← rectLattice_eq_latticeSet_diag]

/-- Proof-step witness: for `L = (1 : GL (Fin 2) ℝ)`, both rows are `ℚ`-linearly dependent, yet
there is no `p : ℚ` satisfying `L 0 0 = p * L 0 1`. -/
theorem not_exists_rat_mul_eq_of_identity_gl2 :
    let L : GL (Fin 2) ℝ := 1
    ¬ LinearIndependent ℚ
        ![(L : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 0 1] ∧
      ¬ LinearIndependent ℚ
        ![(L : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 1 1] ∧
      ¬ ∃ p : ℚ, (L : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        (p : ℝ) * (L : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
  intro L
  have hL : (L : Matrix (Fin 2) (Fin 2) ℝ) = 1 := Matrix.GeneralLinearGroup.coe_one
  rw [hL]
  simp only [Matrix.one_apply_eq, Fin.isValue, Matrix.one_apply_ne, ne_eq, zero_ne_one,
    not_false_eq_true, one_ne_zero]
  refine ⟨(not_linearIndependent_rat_diag_rows 1 1).1,
    (not_linearIndependent_rat_diag_rows 1 1).2, ?_⟩
  rintro ⟨p, hp⟩
  rw [mul_zero] at hp
  exact one_ne_zero hp

/-! ### 5. Separation, STFT phase-retrieval deficiency, and open-problem predicates -/

private lemma planeToEuclidean_mem_image_union (L : Set (ℝ × ℝ)) (S : Finset (ℝ × ℝ)) :
    let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]
    let S' : Finset (EuclideanSpace ℝ (Fin 2)) := by
      classical
      exact S.image φ
    φ '' (L ∪ (S : Set (ℝ × ℝ))) = (φ '' L) ∪ (S' : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  intro φ S'
  rw [Set.image_union, Finset.coe_image]

/-- Adjoining finitely many points `S : Finset (ℝ × ℝ)` to a separated plane set preserves
separation. -/
theorem IsSeparatedPlaneSet.union_finset {L : Set (ℝ × ℝ)} (hL : IsSeparatedPlaneSet L)
    (S : Finset (ℝ × ℝ)) : IsSeparatedPlaneSet (L ∪ (S : Set (ℝ × ℝ))) := by
  classical
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]
  rw [isSeparatedPlaneSet_iff_isSeparatedSet] at hL ⊢
  rw [planeToEuclidean_mem_image_union L S]
  exact hL.union_finset (S.image φ)

/-- Every lattice generated by an invertible matrix `L : GL (Fin 2) ℝ` is separated in `ℝ × ℝ`. -/
theorem isSeparatedPlaneSet_latticeSet (L : GL (Fin 2) ℝ) :
    IsSeparatedPlaneSet (latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [isSeparatedPlaneSet_iff]
  let A : Matrix (Fin 2) (Fin 2) ℝ := L
  let B : Matrix (Fin 2) (Fin 2) ℝ := ((L⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  let C : ℝ := max (|B 0 0| + |B 0 1|) (|B 1 0| + |B 1 1|) + 1
  have hC : 0 < C := by
    have h0 : 0 ≤ |B 0 0| + |B 0 1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hle : |B 0 0| + |B 0 1| ≤ max (|B 0 0| + |B 0 1|) (|B 1 0| + |B 1 1|) := le_max_left _ _
    linarith
  have hBA : B * A = 1 := by
    dsimp only [B, A]
    rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have h00 : B 0 0 * A 0 0 + B 0 1 * A 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hBA 0) 0
  have h01 : B 0 0 * A 0 1 + B 0 1 * A 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hBA 0) 1
  have h10 : B 1 0 * A 0 0 + B 1 1 * A 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hBA 1) 0
  have h11 : B 1 0 * A 0 1 + B 1 1 * A 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hBA 1) 1
  refine ⟨1 / C, div_pos one_pos hC, ?_⟩
  rintro p hp q hq hpq
  rw [mem_latticeSet_iff] at hp hq
  obtain ⟨m₁, n₁, rfl⟩ := hp
  obtain ⟨m₂, n₂, rfl⟩ := hq
  let k₁ : ℤ := m₁ - m₂
  let k₂ : ℤ := n₁ - n₂
  have hk_ne : k₁ ≠ 0 ∨ k₂ ≠ 0 := by
    by_contra h
    push Not at h
    apply hpq
    have hm : m₁ = m₂ := sub_eq_zero.mp h.1
    have hn : n₁ = n₂ := sub_eq_zero.mp h.2
    rw [hm, hn]
  let u₁ : ℝ := (A 0 0 * m₁ + A 0 1 * n₁) - (A 0 0 * m₂ + A 0 1 * n₂)
  let u₂ : ℝ := (A 1 0 * m₁ + A 1 1 * n₁) - (A 1 0 * m₂ + A 1 1 * n₂)
  let r : ℝ := Real.sqrt (u₁ ^ 2 + u₂ ^ 2)
  change 1 / C ≤ r
  have hu1_le : |u₁| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg u₂))
  have hu2_le : |u₂| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg u₁))
  have hk1_eq : (k₁ : ℝ) = B 0 0 * u₁ + B 0 1 * u₂ := by
    dsimp only [k₁, u₁, u₂]
    push_cast
    calc (m₁ : ℝ) - (m₂ : ℝ)
        = (B 0 0 * A 0 0 + B 0 1 * A 1 0) * ((m₁ : ℝ) - (m₂ : ℝ)) +
            (B 0 0 * A 0 1 + B 0 1 * A 1 1) * ((n₁ : ℝ) - (n₂ : ℝ)) := by
          rw [h00, h01, one_mul, zero_mul, add_zero]
      _ = B 0 0 * ((A 0 0 * m₁ + A 0 1 * n₁) - (A 0 0 * m₂ + A 0 1 * n₂)) +
            B 0 1 * ((A 1 0 * m₁ + A 1 1 * n₁) - (A 1 0 * m₂ + A 1 1 * n₂)) := by ring
  have hk2_eq : (k₂ : ℝ) = B 1 0 * u₁ + B 1 1 * u₂ := by
    dsimp only [k₂, u₁, u₂]
    push_cast
    calc (n₁ : ℝ) - (n₂ : ℝ)
        = (B 1 0 * A 0 0 + B 1 1 * A 1 0) * ((m₁ : ℝ) - (m₂ : ℝ)) +
            (B 1 0 * A 0 1 + B 1 1 * A 1 1) * ((n₁ : ℝ) - (n₂ : ℝ)) := by
          rw [h10, h11, zero_mul, one_mul, zero_add]
      _ = B 1 0 * ((A 0 0 * m₁ + A 0 1 * n₁) - (A 0 0 * m₂ + A 0 1 * n₂)) +
            B 1 1 * ((A 1 0 * m₁ + A 1 1 * n₁) - (A 1 0 * m₂ + A 1 1 * n₂)) := by ring
  have h1_le_Cr : (1 : ℝ) ≤ C * r := by
    rcases hk_ne with hk1 | hk2
    · have hk1_abs : (1 : ℝ) ≤ |(k₁ : ℝ)| := by
        exact_mod_cast Int.one_le_abs hk1
      calc (1 : ℝ) ≤ |B 0 0 * u₁ + B 0 1 * u₂| := by rw [← hk1_eq]; exact hk1_abs
        _ ≤ |B 0 0 * u₁| + |B 0 1 * u₂| := abs_add_le _ _
        _ = |B 0 0| * |u₁| + |B 0 1| * |u₂| := by rw [abs_mul, abs_mul]
        _ ≤ |B 0 0| * r + |B 0 1| * r := by gcongr
        _ = (|B 0 0| + |B 0 1|) * r := by ring
        _ ≤ C * r := mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one))
          (Real.sqrt_nonneg _)
    · have hk2_abs : (1 : ℝ) ≤ |(k₂ : ℝ)| := by
        exact_mod_cast Int.one_le_abs hk2
      calc (1 : ℝ) ≤ |B 1 0 * u₁ + B 1 1 * u₂| := by rw [← hk2_eq]; exact hk2_abs
        _ ≤ |B 1 0 * u₁| + |B 1 1 * u₂| := abs_add_le _ _
        _ = |B 1 0| * |u₁| + |B 1 1| * |u₂| := by rw [abs_mul, abs_mul]
        _ ≤ |B 1 0| * r + |B 1 1| * r := by gcongr
        _ = (|B 1 0| + |B 1 1|) * r := by ring
        _ ≤ C * r := mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one))
          (Real.sqrt_nonneg _)
  exact (div_le_iff₀' hC).mpr h1_le_Cr

/-- Every shifted lattice generated by an invertible matrix `L : GL (Fin 2) ℝ` is separated in
`ℝ × ℝ`. -/
theorem isSeparatedPlaneSet_shiftedLattice (z : ℝ × ℝ) (L : GL (Fin 2) ℝ) :
    IsSeparatedPlaneSet (shiftedLattice z (L : Matrix (Fin 2) (Fin 2) ℝ)) := by
  obtain ⟨δ, hδ, hdist⟩ := (isSeparatedPlaneSet_iff).mp (isSeparatedPlaneSet_latticeSet L)
  refine (isSeparatedPlaneSet_iff).mpr ⟨δ, hδ, fun p hp q hq hpq ↦ ?_⟩
  rw [mem_shiftedLattice_iff] at hp hq
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  obtain ⟨q₀, hq₀, rfl⟩ := hq
  have hpq₀ : p₀ ≠ q₀ := fun h ↦ hpq (by rw [h])
  simpa only [Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub] using
    hdist p₀ hp₀ q₀ hq₀ hpq₀

/-- A sampling set `Λ ⊆ ℝ × ℝ` has STFT phase-retrieval deficiency `N : WithTop ℕ` with respect
to window `g` if either `N = (n : ℕ)` and adjoining some `n` new points `S` yields an STFT
uniqueness pair `(g, Λ ∪ S)`, or `N = ⊤` and no finite adjunction makes `(g, Λ ∪ S)` a
uniqueness pair. -/
def IsStftDeficiency (g : Lp ℂ 2 (volume : Measure ℝ)) (Λ : Set (ℝ × ℝ))
    (N : WithTop ℕ) : Prop :=
  match N with
  | (n : ℕ) =>
      ∃ S : Finset (ℝ × ℝ), Disjoint (S : Set (ℝ × ℝ)) Λ ∧ S.card = n ∧
        IsStftUniquenessPair g (Λ ∪ (S : Set (ℝ × ℝ)))
  | ⊤ =>
      ∀ S : Finset (ℝ × ℝ), ¬ IsStftUniquenessPair g (Λ ∪ (S : Set (ℝ × ℝ)))

/-- Definitional unfolding of `IsStftDeficiency`. -/
theorem isStftDeficiency_def (g : Lp ℂ 2 (volume : Measure ℝ)) (Λ : Set (ℝ × ℝ))
    (N : WithTop ℕ) :
    IsStftDeficiency g Λ N =
      match N with
      | (n : ℕ) =>
          ∃ S : Finset (ℝ × ℝ), Disjoint (S : Set (ℝ × ℝ)) Λ ∧ S.card = n ∧
            IsStftUniquenessPair g (Λ ∪ (S : Set (ℝ × ℝ)))
      | ⊤ =>
          ∀ S : Finset (ℝ × ℝ), ¬ IsStftUniquenessPair g (Λ ∪ (S : Set (ℝ × ℝ))) := by rfl

/-- Characterization of `IsStftDeficiency` at finite values `N = (n : WithTop ℕ)`. -/
@[simp, grind =]
theorem isStftDeficiency_coe {g : Lp ℂ 2 (volume : Measure ℝ)} {Λ : Set (ℝ × ℝ)} {n : ℕ} :
    IsStftDeficiency g Λ (n : WithTop ℕ) ↔
      ∃ S : Finset (ℝ × ℝ), Disjoint (S : Set (ℝ × ℝ)) Λ ∧ S.card = n ∧
        IsStftUniquenessPair g (Λ ∪ (S : Set (ℝ × ℝ))) := by rfl

/-- Characterization of `IsStftDeficiency` at `N = ⊤`. -/
@[simp, grind =]
theorem isStftDeficiency_top {g : Lp ℂ 2 (volume : Measure ℝ)} {Λ : Set (ℝ × ℝ)} :
    IsStftDeficiency g Λ ⊤ ↔
      ∀ S : Finset (ℝ × ℝ), ¬ IsStftUniquenessPair g (Λ ∪ (S : Set (ℝ × ℝ))) := by rfl

/-- A set `Λ ⊆ ℝ × ℝ` has STFT phase-retrieval deficiency `0` with respect to `g` if and only if
`(g, Λ)` is already an STFT uniqueness pair. -/
theorem isStftDeficiency_zero_iff {g : Lp ℂ 2 (volume : Measure ℝ)} {Λ : Set (ℝ × ℝ)} :
    IsStftDeficiency g Λ 0 ↔ IsStftUniquenessPair g Λ := by
  change IsStftDeficiency g Λ ((0 : ℕ) : WithTop ℕ) ↔ IsStftUniquenessPair g Λ
  rw [isStftDeficiency_coe]
  constructor
  · rintro ⟨S, _, hcard, huniq⟩
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    simpa only [Finset.coe_empty, Set.union_empty] using huniq
  · intro huniq
    exact ⟨∅, by simp, Finset.card_empty, by simpa using huniq⟩

/-- If `(g, Λ)` is not an STFT uniqueness pair, then `Λ` cannot have deficiency `0`. -/
theorem not_isStftDeficiency_zero_of_not_isStftUniquenessPair
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Λ : Set (ℝ × ℝ)}
    (hnot : ¬ IsStftUniquenessPair g Λ) : ¬ IsStftDeficiency g Λ 0 :=
  mt isStftDeficiency_zero_iff.mp hnot

/-- If `Λ` has STFT phase-retrieval deficiency `N` with respect to `g` and `(g, Λ)` is not an
STFT uniqueness pair, then `0 < N` (so `N ≠ 0`). -/
theorem IsStftDeficiency.not_isStftUniquenessPair_of_pos
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Λ : Set (ℝ × ℝ)} {N : WithTop ℕ}
    (hdef : IsStftDeficiency g Λ N) (hnot : ¬ IsStftUniquenessPair g Λ) : 0 < N := by
  cases N with
  | top => exact WithTop.top_pos
  | coe n =>
      by_cases hn : n = 0
      · subst hn
        exact False.elim (not_isStftDeficiency_zero_of_not_isStftUniquenessPair hnot hdef)
      · exact WithTop.coe_pos.mpr (Nat.pos_of_ne_zero hn)

/-- Predicate that `(g, L)` determines every almost everywhere real-valued `L²(ℝ, ℂ)` signal up
to a sign from its STFT magnitudes on `L`. -/
def IsRealValuedSignRetrievalPair (g : Lp ℂ 2 (volume : Measure ℝ)) (L : Set (ℝ × ℝ)) : Prop :=
  ∀ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
    Gabor.IsRealValuedLp f₁ → Gabor.IsRealValuedLp f₂ →
      (∀ p ∈ L, ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) →
        f₁ = f₂ ∨ f₁ = -f₂

/-- Definitional unfolding of `IsRealValuedSignRetrievalPair`. -/
theorem isRealValuedSignRetrievalPair_def (g : Lp ℂ 2 (volume : Measure ℝ)) (L : Set (ℝ × ℝ)) :
    IsRealValuedSignRetrievalPair g L =
      (∀ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
        Gabor.IsRealValuedLp f₁ → Gabor.IsRealValuedLp f₂ →
          (∀ p ∈ L, ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) →
            f₁ = f₂ ∨ f₁ = -f₂) := by rfl

/-- Characterization of `IsRealValuedSignRetrievalPair`. -/
@[simp, grind =]
theorem isRealValuedSignRetrievalPair_iff {g : Lp ℂ 2 (volume : Measure ℝ)} {L : Set (ℝ × ℝ)} :
    IsRealValuedSignRetrievalPair g L ↔
      ∀ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
        Gabor.IsRealValuedLp f₁ → Gabor.IsRealValuedLp f₂ →
          (∀ p ∈ L, ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) →
            f₁ = f₂ ∨ f₁ = -f₂ := by rfl

/-- Characterization of `IsRealValuedSignRetrievalPair` via global phase equivalence
`Gabor.LpPhaseEquiv`. -/
theorem isRealValuedSignRetrievalPair_iff_lpPhaseEquiv
    {g : Lp ℂ 2 (volume : Measure ℝ)} {L : Set (ℝ × ℝ)} :
    IsRealValuedSignRetrievalPair g L ↔
      ∀ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
        Gabor.IsRealValuedLp f₁ → Gabor.IsRealValuedLp f₂ →
          (∀ p ∈ L, ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) →
            Gabor.LpPhaseEquiv f₁ f₂ := by
  rw [isRealValuedSignRetrievalPair_iff]
  constructor
  · intro h f₁ f₂ hf₁ hf₂ heq
    exact (lpPhaseEquiv_iff_eq_or_eq_neg_of_isRealValuedLp hf₁ hf₂).mpr (h f₁ f₂ hf₁ hf₂ heq)
  · intro h f₁ f₂ hf₁ hf₂ heq
    exact (lpPhaseEquiv_iff_eq_or_eq_neg_of_isRealValuedLp hf₁ hf₂).mp (h f₁ f₂ hf₁ hf₂ heq)

/-- Every STFT uniqueness pair on all of `L²(ℝ, ℂ)` is in particular a real-valued
sign-retrieval pair. -/
theorem IsStftUniquenessPair.isRealValuedSignRetrievalPair
    {g : Lp ℂ 2 (volume : Measure ℝ)} {L : Set (ℝ × ℝ)}
    (h : IsStftUniquenessPair g L) : IsRealValuedSignRetrievalPair g L :=
  isRealValuedSignRetrievalPair_iff_lpPhaseEquiv.mpr fun f₁ f₂ _ _ heq ↦ h f₁ f₂ heq

/-- Fixed-window real-valued sign-retrieval problem: there exists a lattice `L : GL (Fin 2) ℝ`
such that `(g, latticeSet L)` determines all real-valued `L²(ℝ, ℂ)` signals up to a sign. -/
def RealValuedSignRetrievalFor (g : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∃ L : GL (Fin 2) ℝ,
    IsRealValuedSignRetrievalPair g (latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ))

/-- Definitional unfolding of `RealValuedSignRetrievalFor`. -/
theorem realValuedSignRetrievalFor_def (g : Lp ℂ 2 (volume : Measure ℝ)) :
    RealValuedSignRetrievalFor g =
      ∃ L : GL (Fin 2) ℝ,
        IsRealValuedSignRetrievalPair g (latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ)) := by rfl

/-- Characterization of `RealValuedSignRetrievalFor`. -/
@[simp, grind =]
theorem realValuedSignRetrievalFor_iff {g : Lp ℂ 2 (volume : Measure ℝ)} :
    RealValuedSignRetrievalFor g ↔
      ∃ L : GL (Fin 2) ℝ,
        IsRealValuedSignRetrievalPair g (latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ)) := by rfl

/-- Open problem (Section 4.3): does there exist a real-valued window `g ∈ L²(ℝ, ℝ)` and a
lattice `L : GL (Fin 2) ℝ` achieving sign retrieval on `L²(ℝ, ℝ)`? -/
def RealValuedSignRetrievalProblem : Prop :=
  ∃ g : Lp ℂ 2 (volume : Measure ℝ),
    Gabor.IsRealValuedLp g ∧ RealValuedSignRetrievalFor g

private def indicatorIcoLp (a b : ℝ) (_hab : a < b) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Ico a b) measurableSet_Ico
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

private lemma norm_indicatorIcoLp (a b : ℝ) (hab : a < b) :
    ‖indicatorIcoLp a b hab‖ = Real.sqrt (b - a) := by
  have hnorm :
      ‖indicatorConstLp (2 : ℝ≥0∞) (s := Set.Ico a b) measurableSet_Ico
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (1 : ℂ)‖ =
        ‖(1 : ℂ)‖ * (volume : Measure ℝ).real (Set.Ico a b) ^ (1 / (2 : ℝ≥0∞).toReal) :=
    norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top
  rw [indicatorIcoLp, hnorm]
  simp [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
    Real.sqrt_eq_rpow]

private lemma isRealValuedLp_indicatorIcoLp (a b : ℝ) (hab : a < b) :
    Gabor.IsRealValuedLp (indicatorIcoLp a b hab) := by
  rw [Gabor.isRealValuedLp_iff]
  have hcoe : (⇑(indicatorIcoLp a b hab) : ℝ → ℂ) =ᵐ[volume]
      Set.indicator (Set.Ico a b) (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  filter_upwards [hcoe] with t ht
  rw [ht]
  by_cases hmem : t ∈ Set.Ico a b <;> simp [Set.indicator, hmem]

private lemma stft_indicatorIcoLp_eq_zero_of_disjoint {a b : ℝ} (hab : a < b) {x ω : ℝ}
    (hdisj : ∀ t : ℝ, t ∈ Set.Ico a b → t - x ∉ Set.Ico 0 1) :
    Gabor.stft (indicatorIcoLp 0 1 zero_lt_one) (indicatorIcoLp a b hab) x ω = 0 := by
  rw [Gabor.stft_eq_integral]
  refine integral_eq_zero_of_ae ?_
  have hf_coe : (⇑(indicatorIcoLp a b hab) : ℝ → ℂ) =ᵐ[volume]
      Set.indicator (Set.Ico a b) (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hg_coe : (⇑(indicatorIcoLp 0 1 zero_lt_one) : ℝ → ℂ) =ᵐ[volume]
      Set.indicator (Set.Ico 0 1) (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) x).quasiMeasurePreserving
  filter_upwards [hf_coe, hqmp.ae_eq_comp hg_coe] with t hf hg
  have hg' : (indicatorIcoLp 0 1 zero_lt_one : ℝ → ℂ) (t - x) =
      Set.indicator (Set.Ico 0 1) (fun _ ↦ (1 : ℂ)) (t - x) := hg
  rw [hf, hg']
  by_cases hmem : t ∈ Set.Ico a b
  · have hnot : t - x ∉ Set.Ico 0 1 := hdisj t hmem
    simp [Set.indicator, hnot]
  · simp [Set.indicator, hmem]

/-- Disproof of the universal quantifier over nonzero real-valued windows in
`RealValuedSignRetrievalFor`: for `g = 1_{[0, 1)}`, there exist real-valued `f₁ ≠ ± f₂` whose
STFT magnitudes agree everywhere on `ℝ × ℝ` (hence on every lattice). -/
theorem not_forall_ne_zero_realValuedSignRetrievalFor :
    ¬ ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      Gabor.IsRealValuedLp g → g ≠ 0 → RealValuedSignRetrievalFor g := by
  intro hall
  let g : Lp ℂ 2 (volume : Measure ℝ) := indicatorIcoLp 0 1 zero_lt_one
  let h₂ : Lp ℂ 2 (volume : Measure ℝ) := indicatorIcoLp 10 11 (by norm_num)
  have hg_real : Gabor.IsRealValuedLp g := isRealValuedLp_indicatorIcoLp 0 1 zero_lt_one
  have hh₂_real : Gabor.IsRealValuedLp h₂ := isRealValuedLp_indicatorIcoLp 10 11 (by norm_num)
  have hg_norm : ‖g‖ = 1 := by
    rw [show g = indicatorIcoLp 0 1 zero_lt_one from rfl, norm_indicatorIcoLp]
    norm_num
  have hh₂_norm : ‖h₂‖ = 1 := by
    rw [show h₂ = indicatorIcoLp 10 11 (by norm_num) from rfl, norm_indicatorIcoLp]
    norm_num
  have hg_ne : g ≠ 0 := fun hg0 ↦ by rw [hg0, norm_zero] at hg_norm; exact zero_ne_one hg_norm
  have hh₂_ne : h₂ ≠ 0 := fun hh0 ↦ by rw [hh0, norm_zero] at hh₂_norm; exact zero_ne_one hh₂_norm
  obtain ⟨L, hL⟩ := hall g hg_real hg_ne
  let f₁ : Lp ℂ 2 (volume : Measure ℝ) := g + h₂
  let f₂ : Lp ℂ 2 (volume : Measure ℝ) := g - h₂
  have hf₁_real : Gabor.IsRealValuedLp f₁ := hg_real.add hh₂_real
  have hf₂_real : Gabor.IsRealValuedLp f₂ := hg_real.sub hh₂_real
  have heq : ∀ p : ℝ × ℝ, ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖ := by
    intro ⟨x, ω⟩
    rw [show f₁ = g + h₂ from rfl, show f₂ = g - h₂ from rfl,
      Gabor.stft_add_right, Gabor.stft_sub_right]
    by_cases hx : x < 5
    · have hstft2 : Gabor.stft g h₂ x ω = 0 :=
        stft_indicatorIcoLp_eq_zero_of_disjoint (by norm_num) fun t ht ⟨_, ht1⟩ ↦ by
          linarith [ht.1]
      rw [hstft2, add_zero, sub_zero]
    · have hx5 : 5 ≤ x := not_lt.mp hx
      have hstft1 : Gabor.stft g g x ω = 0 :=
        stft_indicatorIcoLp_eq_zero_of_disjoint zero_lt_one fun t ht ⟨ht0, _⟩ ↦ by
          linarith [ht.2]
      rw [hstft1, zero_add, zero_sub, norm_neg]
  rcases hL f₁ f₂ hf₁_real hf₂_real (fun p _ ↦ heq p) with hsame | hneg
  · have h2h₂ : (2 : ℂ) • h₂ = 0 := by
      calc (2 : ℂ) • h₂ = (g + h₂) - (g - h₂) := by rw [two_smul]; abel
        _ = 0 := sub_eq_zero.mpr hsame
    rcases smul_eq_zero.mp h2h₂ with h2 | hh0
    · exact two_ne_zero h2
    · exact hh₂_ne hh0
  · have h2g : (2 : ℂ) • g = 0 := by
      calc (2 : ℂ) • g = (g + h₂) + (g - h₂) := by rw [two_smul]; abel
        _ = f₁ + f₂ := rfl
        _ = -f₂ + f₂ := by rw [hneg]
        _ = 0 := neg_add_cancel f₂
    rcases smul_eq_zero.mp h2g with h2 | hg0
    · exact two_ne_zero h2
    · exact hg_ne hg0

/-- Open problem 1 (Section 4.3): does there exist a window `g ∈ L²(ℝ, ℂ)` and a separated plane
set `L ⊆ ℝ × ℝ` such that `(g, L)` is an STFT phase-retrieval uniqueness pair? -/
def SeparatedStftPhaseRetrievalProblem : Prop :=
  ∃ (g : Lp ℂ 2 (volume : Measure ℝ)) (L : Set (ℝ × ℝ)),
    IsSeparatedPlaneSet L ∧ IsStftUniquenessPair g L

/-- Open problem 2 (Section 4.3): does there exist a window `g ∈ L²(ℝ, ℂ)` and a lattice
`L : GL (Fin 2) ℝ` with finite STFT phase-retrieval deficiency `N < ⊤`? -/
def FiniteDeficiencyLatticeProblem : Prop :=
  ∃ (g : Lp ℂ 2 (volume : Measure ℝ)) (L : GL (Fin 2) ℝ) (N : WithTop ℕ),
    N < ⊤ ∧ IsStftDeficiency g (latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ)) N

/-- A positive answer to `FiniteDeficiencyLatticeProblem` implies a positive answer to
`SeparatedStftPhaseRetrievalProblem`. -/
theorem separatedStftPhaseRetrievalProblem_of_finiteDeficiencyLatticeProblem :
    FiniteDeficiencyLatticeProblem → SeparatedStftPhaseRetrievalProblem := by
  rintro ⟨g, L, N, hN_lt, hdef⟩
  cases N with
  | top => exact False.elim ((lt_irrefl (⊤ : WithTop ℕ)) hN_lt)
  | coe n =>
      change IsStftDeficiency g (latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ)) (n : WithTop ℕ) at hdef
      rw [isStftDeficiency_coe] at hdef
      obtain ⟨S, _, _, huniq⟩ := hdef
      refine ⟨g, latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) ∪ (S : Set (ℝ × ℝ)), ?_, huniq⟩
      exact (isSeparatedPlaneSet_latticeSet L).union_finset S

end Papers.arxiv_2111_02227
