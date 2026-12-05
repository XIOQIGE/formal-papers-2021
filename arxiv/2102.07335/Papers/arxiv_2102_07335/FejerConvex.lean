module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Shiva Sheybani, Hamid
   Reza Moradi, "Matrix Fej\'{e}r and Levin-Ste\v{c}kin Inequalities", arXiv:2102.07335v1,
   https://arxiv.org/abs/2102.07335. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
public import Papers.arxiv_2102_07335.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Matrix Fejér Inequalities for Convex Functions

This module formalizes Section 2 matrix Fejér weak submajorization inequalities for convex
functions (Theorem 2.1, ``) of Sababheh–Sheybani–Moradi (`arXiv:2102.07335v1`),
together with the valid operator-convex versions of the unproved Section 1 introductory preview
displays (`main.tex` lines 73–79):

1. **Continuity of `cfc` along matrix segments and operator-convex Fejér bounds**:
   midpoint algebraic/Rayleigh identities (`midpoint_eq_convex_combo`,
   `re_inner_toEuclideanLin_midpoint`), continuity and entrywise interval integrability of
   $t \mapsto p(t) f((1 - t)A + tB)$, and the valid Loewner/eigenvalue Fejér double inequalities
   under `ContinuousLinearMap.IsOperatorConvexOn` (`operatorConvex_fejer_lower_le`,
   `operatorConvex_fejer_upper_le`, `operatorConvex_fejer_lower_eigenvalueLE`,
   `operatorConvex_fejer_upper_eigenvalueLE`).
2. **Section 2: Fejér matrix inequalities for convex functions**: Rayleigh quotient Fejér bound
   `` (`fejer_rayleigh_quotient_le`), integrated Mond–Pečarić bound ``
   (`fejer_integrated_mond_pecaric_le`), combined midpoint Rayleigh bound ``
   (`fejer_midpoint_rayleigh_le_integrated_cfc`), Ky Fan / Schur–Horn prefix-sum bound
   (`sum_Iic_re_inner_le_sum_Iic_eigenvalues₀`), Theorem 2.1 ``
   (`matrix_fejer_weakMajorization`), and its Hermite–Hadamard specialization $p(t) = 1$
   (`matrix_hermiteHadamard_weakMajorization`).

## Main declarations

* `Papers.arxiv_2102_07335.isHermitian_cfc`,
  `Papers.arxiv_2102_07335.midpoint_eq_convex_combo`,
  `Papers.arxiv_2102_07335.isHermitian_midpoint`,
  `Papers.arxiv_2102_07335.spectrum_midpoint_subset`,
  `Papers.arxiv_2102_07335.re_inner_toEuclideanLin_midpoint`,
  `Papers.arxiv_2102_07335.isHermitian_cfc_comp`,
  `Papers.arxiv_2102_07335.re_inner_toEuclideanLin_cfc_eq_sum`
* `Papers.arxiv_2102_07335.continuousOn_cfc_convex_combo`,
  `Papers.arxiv_2102_07335.continuousOn_p_smul_cfc`,
  `Papers.arxiv_2102_07335.intervalIntegrable_cfc_convex_combo`,
  `Papers.arxiv_2102_07335.intervalIntegrable_p_smul_cfc`,
  `Papers.arxiv_2102_07335.isHermitian_fejer_rhs`,
  `Papers.arxiv_2102_07335.matrixIntervalIntegral_p_smul_cfc_swap`
* `Papers.arxiv_2102_07335.isOperatorConvexOn_matrix_cfc_le`,
  `Papers.arxiv_2102_07335.operatorConvex_fejer_lower_le`,
  `Papers.arxiv_2102_07335.operatorConvex_fejer_upper_le`,
  `Papers.arxiv_2102_07335.operatorConvex_fejer_lower_eigenvalueLE`,
  `Papers.arxiv_2102_07335.operatorConvex_fejer_upper_eigenvalueLE`
* `Papers.arxiv_2102_07335.fejer_rayleigh_quotient_le`,
  `Papers.arxiv_2102_07335.fejer_integrated_mond_pecaric_le`,
  `Papers.arxiv_2102_07335.fejer_midpoint_rayleigh_le_integrated_cfc`,
  `Papers.arxiv_2102_07335.sum_Iic_re_inner_le_sum_Iic_eigenvalues₀`,
  `Papers.arxiv_2102_07335.matrix_fejer_weakMajorization`,
  `Papers.arxiv_2102_07335.matrix_hermiteHadamard_weakMajorization`

## Source correspondence

Read against `main.tex` (`arXiv:2102.07335v1`):

* Section 1, lines 73–81 (`\cite{moslehian}`): unproved introductory preview remarks (lines 73–79,
  whose pointwise eigenvalue bounds fail under convexity/monotonicity alone; valid operator-convex
  versions proved in `isOperatorConvexOn_matrix_cfc_le`, `operatorConvex_fejer_lower_le`,
  `operatorConvex_fejer_upper_le`, `operatorConvex_fejer_lower_eigenvalueLE`,
  `operatorConvex_fejer_upper_eigenvalueLE`) and Hermite–Hadamard remark (line 81, proved in
  `matrix_hermiteHadamard_weakMajorization`).
* Section 2, Theorem 2.1 (``), lines 86–134 and equations ``–``:
  `fejer_rayleigh_quotient_le`, `fejer_integrated_mond_pecaric_le`,
  `fejer_midpoint_rayleigh_le_integrated_cfc`, `sum_Iic_re_inner_le_sum_Iic_eigenvalues₀`,
  `matrix_fejer_weakMajorization`.

## Formalization Notes

Theorem 2.1 (``) holds unconditionally as stated. The unproved introductory preview
displays in Section 1 (lines 73–79) state pointwise eigenvalue inequalities $\lambda(\cdot) \le
\lambda(\cdot)$ without operator convexity and do not hold in full generality under convexity or
convex monotonicity alone; `operatorConvex_fejer_lower_eigenvalueLE` and
`operatorConvex_fejer_upper_eigenvalueLE` establish the valid operator-convex versions.
-/

public section

namespace Papers.arxiv_2102_07335

open MeasureTheory Set Matrix PaperLib
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

private lemma toEuclideanLin_real_smul {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (c : ℝ) (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    toEuclideanLin (c • M) x = (c : 𝕜) • toEuclideanLin M x := by
  ext i
  simp [toLpLin_apply, smul_mulVec, RCLike.real_smul_eq_coe_mul]

/-! ### Continuity and Hermitian Properties of `cfc` along Matrix Segments -/

/-- For any real-valued function $f : \mathbb{R} \to \mathbb{R}$ and matrix $A$, `cfc f A` is
Hermitian. -/
theorem isHermitian_cfc {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (A : Matrix n n 𝕜) : (cfc f A).IsHermitian :=
  cfc_predicate f A

/-- The midpoint `(2⁻¹ : ℝ) • (A + B)` equals the symmetric convex combination
`(1 - 2⁻¹) • A + (2⁻¹ : ℝ) • B`. -/
theorem midpoint_eq_convex_combo {n 𝕜 : Type*} [RCLike 𝕜] (A B : Matrix n n 𝕜) :
    (2⁻¹ : ℝ) • (A + B) = (1 - (2⁻¹ : ℝ)) • A + (2⁻¹ : ℝ) • B := by
  rw [smul_add]; norm_num

/-- If $A$ and $B$ are Hermitian, then their midpoint $\frac{A + B}{2}$ is Hermitian. -/
theorem isHermitian_midpoint {n 𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((2⁻¹ : ℝ) • (A + B)).IsHermitian :=
  isHermitian_real_smul (hA.add hB) 2⁻¹

/-- If $A$ and $B$ are Hermitian with spectra in a convex set $J \subseteq \mathbb{R}$, then
$\sigma_{\mathbb{R}}\left(\frac{A + B}{2}\right) \subseteq J$. -/
theorem spectrum_midpoint_subset {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J) :
    spectrum ℝ ((2⁻¹ : ℝ) • (A + B)) ⊆ J := by
  rw [midpoint_eq_convex_combo]
  exact (isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ⟨by norm_num, by norm_num⟩).2

/-- The Rayleigh quotient of the midpoint $\frac{A + B}{2}$ is the arithmetic mean of the Rayleigh
quotients of $A$ and $B$. -/
theorem re_inner_toEuclideanLin_midpoint {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A B : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪toEuclideanLin ((2⁻¹ : ℝ) • (A + B)) x, x⟫_𝕜 =
      (RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 + RCLike.re ⟪toEuclideanLin B x, x⟫_𝕜) / 2 := by
  rw [midpoint_eq_convex_combo, re_inner_toEuclideanLin_convex_combo]; ring

/-- Functional calculus composition identity `cfc (g ∘ f) A = cfc g (cfc f A)` for any Hermitian
matrix $A$ and any functions $f, g : \mathbb{R} \to \mathbb{R}$. -/
theorem isHermitian_cfc_comp {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (g f : ℝ → ℝ) :
    cfc (g ∘ f) A = cfc g (cfc f A) := by
  apply toEuclideanLin.injective
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis]
  have h1 := toEuclideanLin_eigenvectorBasis hA i
  have h2 := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f h1
  have h3 := (isHermitian_cfc f A).toEuclideanLin_cfc_apply_of_apply_eq_smul g h2
  exact (hA.toEuclideanLin_cfc_apply_of_apply_eq_smul (g ∘ f) h1).trans h3.symm

/-- Spectral expansion of $\mathrm{re}\langle f(A) x, x \rangle$ for any Hermitian matrix $A$ and
any function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem re_inner_toEuclideanLin_cfc_eq_sum {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪toEuclideanLin (cfc f A) x, x⟫_𝕜 =
      ∑ i : n, ‖(hA.eigenvectorBasis.repr x) i‖ ^ 2 * f (hA.eigenvalues i) := by
  have key : ⟪toEuclideanLin (cfc f A) x, x⟫_𝕜 =
      ((∑ i : n, ‖(hA.eigenvectorBasis.repr x) i‖ ^ 2 * f (hA.eigenvalues i) : ℝ) : 𝕜) := by
    rw [← hA.eigenvectorBasis.repr.inner_map_map (toEuclideanLin (cfc f A) x) x, PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcfc_H : (cfc f A).IsHermitian := isHermitian_cfc f A
    have hrepr : hA.eigenvectorBasis.repr (toEuclideanLin (cfc f A) x) i =
        (f (hA.eigenvalues i) : 𝕜) * hA.eigenvectorBasis.repr x i := by
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
        ← (isSymmetric_toEuclideanLin_iff.mpr hcfc_H) (hA.eigenvectorBasis i) x,
        hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f (toEuclideanLin_eigenvectorBasis hA i),
        inner_smul_left, RCLike.conj_ofReal]
    rw [RCLike.inner_apply, hrepr, map_mul, RCLike.conj_ofReal,
      mul_comm (f (hA.eigenvalues i) : 𝕜), ← mul_assoc, RCLike.mul_conj]
  rw [key, RCLike.ofReal_re]

/-- If $A, B \in \mathcal{M}_n(\mathbb{K})$ are Hermitian with spectra in a convex set
$J \subseteq \mathbb{R}$ and $f : \mathbb{R} \to \mathbb{R}$ is continuous on $J$, then the
matrix curve $t \mapsto f((1 - t)A + tB)$ is continuous on $[0, 1]$. -/
theorem continuousOn_cfc_convex_combo {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) :
    ContinuousOn (fun t : ℝ ↦ cfc f ((1 - t) • A + t • B)) (Icc 0 1) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact (continuous_of_const fun _ _ ↦ Subsingleton.elim _ _).continuousOn
  · let S : Finset ℝ := Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues
    have hS_ne : S.Nonempty :=
      Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image hA.eigenvalues)
    have hS_sub : (S : Set ℝ) ⊆ J := by
      intro x hx
      simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hsA (hA.eigenvalues_mem_spectrum_real i)
      · exact hsB (hB.eigenvalues_mem_spectrum_real i)
    let m : ℝ := S.min' hS_ne
    let M : ℝ := S.max' hS_ne
    have hmM : m ≤ M := S.min'_le M (S.max'_mem hS_ne)
    have hIcc_sub : Icc m M ⊆ J :=
      hJ.ordConnected.out (hS_sub (S.min'_mem hS_ne)) (hS_sub (S.max'_mem hS_ne))
    have hsA_Icc : spectrum ℝ A ⊆ Icc m M := by
      rw [hA.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      have hiS : hA.eigenvalues i ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact ⟨S.min'_le _ hiS, S.le_max' _ hiS⟩
    have hsB_Icc : spectrum ℝ B ⊆ Icc m M := by
      rw [hB.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      have hiS : hB.eigenvalues i ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact ⟨S.min'_le _ hiS, S.le_max' _ hiS⟩
    let clamp : ℝ → ℝ := fun x ↦ max m (min M x)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc m M := fun x ↦
      ⟨le_max_left m (min M x), max_le hmM (min_le_left M x)⟩
    have hclamp_eq : ∀ x ∈ Icc m M, clamp x = x := fun x hx ↦ by
      dsimp only [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
    have hg_cont : Continuous (fun x ↦ f (clamp x)) :=
      hfc.comp_continuous hclamp_cont fun x ↦ hIcc_sub (hclamp_mem x)
    have hseg_cont : Continuous (fun t : ℝ ↦ (1 - t) • A + t • B) := by fun_prop
    have hseg_maps : MapsTo (fun t : ℝ ↦ (1 - t) • A + t • B) (Icc 0 1)
        {C : Matrix n n 𝕜 | C.IsHermitian} :=
      fun t ht ↦ (isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ht).1
    have hcfc_g : ContinuousOn (fun t : ℝ ↦ cfc (fun x ↦ f (clamp x)) ((1 - t) • A + t • B))
        (Icc 0 1) :=
      (TauCeti.continuousOn_matrix_cfc hg_cont).comp hseg_cont.continuousOn hseg_maps
    refine hcfc_g.congr fun t ht ↦ ?_
    have hspec_t : spectrum ℝ ((1 - t) • A + t • B) ⊆ Icc m M :=
      (isHermitian_and_spectrum_convex_combo_subset hA hB (convex_Icc m M) hsA_Icc hsB_Icc ht).2
    exact cfc_congr fun x hx ↦ congrArg f (hclamp_eq x (hspec_t hx)).symm

/-- Continuity of the weighted curve $t \mapsto p(t) f((1 - t)A + tB)$ on $[0, 1]$. -/
theorem continuousOn_p_smul_cfc {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) {p : ℝ → ℝ} (hpc : ContinuousOn p (Icc 0 1)) :
    ContinuousOn (fun t : ℝ ↦ p t • cfc f ((1 - t) • A + t • B)) (Icc 0 1) :=
  hpc.smul (continuousOn_cfc_convex_combo hA hB hJ hsA hsB hfc)

/-- Entrywise interval integrability of $t \mapsto f((1 - t)A + tB)$ on $[0, 1]$. -/
theorem intervalIntegrable_cfc_convex_combo {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) (i j : n) :
    IntervalIntegrable (fun t : ℝ ↦ cfc f ((1 - t) • A + t • B) i j) volume 0 1 := by
  have hcont_entry : Continuous (fun M : Matrix n n 𝕜 ↦ M i j) := by fun_prop
  exact (hcont_entry.comp_continuousOn
    (continuousOn_cfc_convex_combo hA hB hJ hsA hsB hfc)).intervalIntegrable_of_Icc zero_le_one

/-- Entrywise interval integrability of $t \mapsto p(t) f((1 - t)A + tB)$ on $[0, 1]$. -/
theorem intervalIntegrable_p_smul_cfc {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) {p : ℝ → ℝ} (hpc : ContinuousOn p (Icc 0 1))
    (i j : n) :
    IntervalIntegrable (fun t : ℝ ↦ (p t • cfc f ((1 - t) • A + t • B)) i j) volume 0 1 := by
  have hcont_entry : Continuous (fun M : Matrix n n 𝕜 ↦ M i j) := by fun_prop
  exact (hcont_entry.comp_continuousOn
    (continuousOn_p_smul_cfc hA hB hJ hsA hsB hfc hpc)).intervalIntegrable_of_Icc zero_le_one

/-- The weighted matrix integral $\int_0^1 p(t) f((1 - t)A + tB) \, dt$ is Hermitian. -/
theorem isHermitian_fejer_rhs {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) {p : ℝ → ℝ} (hpc : ContinuousOn p (Icc 0 1)) :
    (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1).IsHermitian :=
  isHermitian_matrixIntervalIntegral zero_le_one
    (fun t _ ↦ isHermitian_real_smul (isHermitian_cfc f ((1 - t) • A + t • B)) (p t))
    (intervalIntegrable_p_smul_cfc hA hB hJ hsA hsB hfc hpc)

/-- If $p$ is symmetric on $[0, 1]$, then
$\int_0^1 p(t) f((1 - t)B + tA) \, dt = \int_0^1 p(t) f((1 - t)A + tB) \, dt$. -/
theorem matrixIntervalIntegral_p_smul_cfc_swap {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A B : Matrix n n 𝕜) (f : ℝ → ℝ) {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) :
    matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • B + t • A)) 0 1 =
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 := by
  ext i j
  simp only [matrixIntervalIntegral_apply]
  have hswap : ∀ t : ℝ, (1 - (1 - t)) • A + (1 - t) • B = (1 - t) • B + t • A := fun t ↦ by
    rw [sub_sub_cancel, add_comm]
  have hcongr : EqOn
      (fun t : ℝ ↦ (p t • cfc f ((1 - t) • B + t • A)) i j)
      (fun t : ℝ ↦ (p (1 - t) • cfc f ((1 - (1 - t)) • A + (1 - t) • B)) i j)
      (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [isSymmetricOnUnit_iff.mp hp_symm t ht, hswap]
  rw [intervalIntegral.integral_congr hcongr]
  simpa [sub_zero] using
    (intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (p u • cfc f ((1 - u) • A + u • B)) i j)
      (1 : ℝ) (a := (0 : ℝ)) (b := 1))

/-! ### Section 1: Operator-Convex Matrix Fejér Double Inequality -/

universe u

private noncomputable def matrixToEuclideanCLMAlgHom (n : Type u) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →ₐ[ℝ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) where
  toFun M := (toEuclideanLin M).toContinuousLinearMap
  map_one' := by ext x i; simp
  map_mul' M₁ M₂ := by ext x i; simp [toLpLin_apply, mulVec_mulVec]
  map_zero' := by ext x i; simp
  map_add' M₁ M₂ := by ext x i; simp [toLpLin_apply]
  commutes' r := by ext x i; simp [Algebra.algebraMap_eq_smul_one, toLpLin_apply, smul_mulVec]

/-- Bridge from `ContinuousLinearMap.IsOperatorConvexOn` to Hermitian matrices over $\mathbb{C}$:
if $f$ is operator convex on a convex set $J \subseteq \mathbb{R}$, then
$f((1 - t)A + tB) \le (1 - t)f(A) + t f(B)$ in the Loewner partial order for all Hermitian matrices
$A, B \in \mathcal{M}_n(\mathbb{C})$ with spectra in $J$ and all $t \in [0, 1]$. -/
theorem isOperatorConvexOn_matrix_cfc_le {n : Type u} [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cfc f ((1 - t) • A + t • B) ≤ (1 - t) • cfc f A + t • cfc f B := by
  let φ := matrixToEuclideanCLMAlgHom n
  have hφ_sa : ∀ {M : Matrix n n ℂ}, M.IsHermitian → IsSelfAdjoint (φ M) := fun {M} hM ↦
    _root_.ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (isSymmetric_toEuclideanLin_iff.mpr hM)
  have hφ_spec : ∀ {M : Matrix n n ℂ}, spectrum ℝ M ⊆ J → spectrum ℝ (φ M) ⊆ J :=
    fun {M} hsM ↦ (AlgHom.spectrum_apply_subset φ M).trans hsM
  have hφ_cfc : ∀ {M : Matrix n n ℂ} (hM : M.IsHermitian), spectrum ℝ M ⊆ J →
      cfc f (φ M) = φ (cfc f M) := fun {M} hM hsM ↦ by
    apply _root_.ContinuousLinearMap.coe_inj.mp
    apply hM.eigenvectorBasis.toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis]
    have heig := toEuclideanLin_eigenvectorBasis hM i
    have h1 : φ M (hM.eigenvectorBasis i) = hM.eigenvalues i • hM.eigenvectorBasis i := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact heig
    have h2 := ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul (hφ_sa hM)
      (hf.continuousOn.mono (hφ_spec hsM)) h1
    have h3 : φ (cfc f M) (hM.eigenvectorBasis i) =
        f (hM.eigenvalues i) • hM.eigenvectorBasis i := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact hM.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
    exact h2.trans h3.symm
  have hC := isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ht
  have hop := hf.apply_le (hφ_sa hA) (hφ_sa hB) (hφ_spec hsA) (hφ_spec hsB) ht.1 ht.2
  have hmap_combo : (1 - t) • φ A + t • φ B = φ ((1 - t) • A + t • B) := by
    rw [map_add, map_smul, map_smul]
  rw [hmap_combo, hφ_cfc hC.1 hC.2, hφ_cfc hA hsA, hφ_cfc hB hsB, ← map_smul, ← map_smul,
    ← map_add] at hop
  have hRHS_H : ((1 - t) • cfc f A + t • cfc f B).IsHermitian :=
    (isHermitian_real_smul (isHermitian_cfc f A) (1 - t)).add
      (isHermitian_real_smul (isHermitian_cfc f B) t)
  have hLHS_H : (cfc f ((1 - t) • A + t • B)).IsHermitian :=
    isHermitian_cfc f ((1 - t) • A + t • B)
  have hinner := (ContinuousLinearMap.le_iff_re_inner_le (hφ_sa hLHS_H) (hφ_sa hRHS_H)).mp hop
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hRHS_H.sub hLHS_H, fun x ↦ ?_⟩
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · have hx := hinner (WithLp.toLp 2 x)
    change RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) (WithLp.toLp 2 x),
        WithLp.toLp 2 x⟫_ℂ ≤
      RCLike.re ⟪toEuclideanLin ((1 - t) • cfc f A + t • cfc f B) (WithLp.toLp 2 x),
        WithLp.toLp 2 x⟫_ℂ at hx
    rw [re_inner_toEuclideanLin_eq_re_dotProduct, re_inner_toEuclideanLin_eq_re_dotProduct] at hx
    rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg]
    exact hx
  · have hself : star (star x ⬝ᵥ (((1 - t) • cfc f A + t • cfc f B -
        cfc f ((1 - t) • A + t • B)) *ᵥ x)) =
      star x ⬝ᵥ (((1 - t) • cfc f A + t • cfc f B -
        cfc f ((1 - t) • A + t • B)) *ᵥ x) := by
      rw [← Matrix.star_dotProduct, Matrix.star_mulVec, (hRHS_H.sub hLHS_H).eq,
        Matrix.dotProduct_mulVec]
    exact RCLike.conj_eq_iff_im.mp hself

/-- Operator-convex lower Fejér inequality in the Loewner partial order (Section 1, motivating
line 74): if $f$ is operator convex on $J$, then
$\left(\int_0^1 p(t) \, dt\right) f\left(\frac{A + B}{2}\right) \le
\int_0^1 p(t) f((1 - t)A + tB) \, dt$. -/
theorem operatorConvex_fejer_lower_le {n : Type u} [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, p t) • cfc f ((2⁻¹ : ℝ) • (A + B)) ≤
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 := by
  have hfc : ContinuousOn f J := hf.continuousOn
  have hint₁ := intervalIntegrable_p_smul_cfc hA hB hJ hsA hsB hfc hpc
  have hint₂ := intervalIntegrable_p_smul_cfc hB hA hJ hsB hsA hfc hpc
  have hint_const : ∀ i j,
      IntervalIntegrable (fun t ↦ (p t • cfc f ((2⁻¹ : ℝ) • (A + B))) i j) volume 0 1 :=
    fun i j ↦ ((hpc.smul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
  have hmono : matrixIntervalIntegral (fun t ↦ p t • cfc f ((2⁻¹ : ℝ) • (A + B))) 0 1 ≤
      matrixIntervalIntegral
        (fun t ↦ (2⁻¹ : ℝ) • (p t • cfc f ((1 - t) • A + t • B) +
          p t • cfc f ((1 - t) • B + t • A))) 0 1 := by
    refine matrixIntervalIntegral_mono zero_le_one (fun t ht ↦ ?_) hint_const
      (fun i j ↦ ((hint₁ i j).add (hint₂ i j)).smul (2⁻¹ : ℝ))
    have hX₁ := isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ht
    have hX₂ := isHermitian_and_spectrum_convex_combo_subset hB hA hJ hsB hsA ht
    have hmid_eq : (1 - (2⁻¹ : ℝ)) • ((1 - t) • A + t • B) +
        (2⁻¹ : ℝ) • ((1 - t) • B + t • A) = (2⁻¹ : ℝ) • (A + B) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
      push_cast; ring
    have hop := isOperatorConvexOn_matrix_cfc_le hJ hf hX₁.1 hX₂.1 hX₁.2 hX₂.2
      (t := 2⁻¹) ⟨by norm_num, by norm_num⟩
    rw [hmid_eq] at hop
    refine (smul_le_smul_of_nonneg_left hop (hp_nonneg t ht)).trans_eq ?_
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    push_cast; ring
  rw [matrixIntervalIntegral_const_mul_smul, matrixIntervalIntegral_smul,
    matrixIntervalIntegral_add hint₁ hint₂,
    matrixIntervalIntegral_p_smul_cfc_swap A B f hp_symm] at hmono
  have htwo : (2⁻¹ : ℝ) • (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 +
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1) =
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 := by
    rw [← two_smul ℝ, smul_smul]; norm_num
  rwa [htwo] at hmono

/-- Operator-convex upper Fejér inequality in the Loewner partial order (Section 1, motivating
line 78): if $f$ is operator convex on $J$, then
$\int_0^1 p(t) f((1 - t)A + tB) \, dt \le
\left(\int_0^1 p(t) \, dt\right) \frac{f(A) + f(B)}{2}$. -/
theorem operatorConvex_fejer_upper_le {n : Type u} [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 ≤
      (∫ t in (0 : ℝ)..1, p t) • ((2⁻¹ : ℝ) • (cfc f A + cfc f B)) := by
  have hfc : ContinuousOn f J := hf.continuousOn
  have hint₁ := intervalIntegrable_p_smul_cfc hA hB hJ hsA hsB hfc hpc
  have hint₂ := intervalIntegrable_p_smul_cfc hB hA hJ hsB hsA hfc hpc
  have hint_const : ∀ i j,
      IntervalIntegrable (fun t ↦ (p t • ((2⁻¹ : ℝ) • (cfc f A + cfc f B))) i j) volume 0 1 :=
    fun i j ↦ ((hpc.smul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
  have hmono : matrixIntervalIntegral
        (fun t ↦ (2⁻¹ : ℝ) • (p t • cfc f ((1 - t) • A + t • B) +
          p t • cfc f ((1 - t) • B + t • A))) 0 1 ≤
      matrixIntervalIntegral (fun t ↦ p t • ((2⁻¹ : ℝ) • (cfc f A + cfc f B))) 0 1 := by
    refine matrixIntervalIntegral_mono zero_le_one (fun t ht ↦ ?_)
      (fun i j ↦ ((hint₁ i j).add (hint₂ i j)).smul (2⁻¹ : ℝ)) hint_const
    have hop₁ := isOperatorConvexOn_matrix_cfc_le hJ hf hA hB hsA hsB ht
    have hop₂ := isOperatorConvexOn_matrix_cfc_le hJ hf hB hA hsB hsA ht
    have hsum : cfc f ((1 - t) • A + t • B) + cfc f ((1 - t) • B + t • A) ≤
        cfc f A + cfc f B := by
      refine (add_le_add hop₁ hop₂).trans_eq ?_
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
      push_cast; ring
    have hhalf := smul_le_smul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2⁻¹)
    have hsmul := smul_le_smul_of_nonneg_left hhalf (hp_nonneg t ht)
    rwa [smul_comm (p t) (2⁻¹ : ℝ), smul_add] at hsmul
  rw [matrixIntervalIntegral_const_mul_smul, matrixIntervalIntegral_smul,
    matrixIntervalIntegral_add hint₁ hint₂,
    matrixIntervalIntegral_p_smul_cfc_swap A B f hp_symm] at hmono
  have htwo : (2⁻¹ : ℝ) • (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 +
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1) =
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 := by
    rw [← two_smul ℝ, smul_smul]; norm_num
  rwa [htwo] at hmono

/-- Operator-convex lower Fejér eigenvalue inequality (valid operator-convex version of the unproved
Section 1 introductory preview remark on line 74, which does not hold under convexity alone):
$\lambda\left(\int_0^1 p(t) \, dt \, f\left(\frac{A + B}{2}\right)\right) \le
\lambda\left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right)$. -/
theorem operatorConvex_fejer_lower_eigenvalueLE {n : Type u} [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    EigenvalueLE
      (isHermitian_real_smul (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B))) (∫ t in (0 : ℝ)..1, p t))
      (isHermitian_fejer_rhs hA hB hJ hsA hsB hf.continuousOn hpc) :=
  eigenvalueLE_of_le _ _
    (operatorConvex_fejer_lower_le hJ hf hA hB hsA hsB hp_symm hp_nonneg hpc)

/-- Operator-convex upper Fejér eigenvalue inequality (valid operator-convex version of the unproved
Section 1 introductory preview remark on line 78, which does not hold under convex monotonicity
alone):
$\lambda\left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right) \le
\lambda\left(\int_0^1 p(t) \, dt \, \frac{f(A) + f(B)}{2}\right)$. -/
theorem operatorConvex_fejer_upper_eigenvalueLE {n : Type u} [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    EigenvalueLE
      (isHermitian_fejer_rhs hA hB hJ hsA hsB hf.continuousOn hpc)
      (isHermitian_real_smul
        (isHermitian_real_smul ((isHermitian_cfc f A).add (isHermitian_cfc f B)) 2⁻¹)
        (∫ t in (0 : ℝ)..1, p t)) :=
  eigenvalueLE_of_le _ _
    (operatorConvex_fejer_upper_le hJ hf hA hB hsA hsB hp_symm hp_nonneg hpc)

/-! ### Section 2: Fejér Matrix Inequalities for Convex Functions -/

/-- Equation `` (Section 2, line 108): for a convex continuous function $f$ on $J$,
symmetric nonnegative continuous weight $p$ on $[0, 1]$, Hermitian matrices $A, B$ with spectra
in $J$, and any unit vector $x$,
$\left(\int_0^1 p(t) \, dt\right)
f\left(\frac{\mathrm{re}\langle Ax, x \rangle + \mathrm{re}\langle Bx, x \rangle}{2}\right) \le
\int_0^1 p(t) f((1 - t)\mathrm{re}\langle Ax, x \rangle +
  t\,\mathrm{re}\langle Bx, x \rangle) \, dt$. -/
theorem fejer_rayleigh_quotient_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    (∫ t in (0 : ℝ)..1, p t) *
        f ((RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 + RCLike.re ⟪toEuclideanLin B x, x⟫_𝕜) / 2) ≤
      ∫ t in (0 : ℝ)..1,
        p t * f ((1 - t) * RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 +
          t * RCLike.re ⟪toEuclideanLin B x, x⟫_𝕜) :=
  scalar_fejer_lower_le hf hfc
    (re_inner_mem_of_spectrum_subset hA hf.1 hsA hx)
    (re_inner_mem_of_spectrum_subset hB hf.1 hsB hx)
    hp_symm hp_nonneg hpc

/-- Equation `` (Section 2, line 116): integrated Mond–Pečarić operator Jensen inequality
along the matrix segment $(1 - t)A + tB$ weighted by $p(t) \ge 0$. -/
theorem fejer_integrated_mond_pecaric_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    (∫ t in (0 : ℝ)..1,
        p t * f (RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜)) ≤
      RCLike.re ⟪toEuclideanLin
        (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1) x, x⟫_𝕜 := by
  have hint_mat := intervalIntegrable_p_smul_cfc hA hB hf.1 hsA hsB hfc hpc
  rw [re_inner_toEuclideanLin_matrixIntervalIntegral hint_mat x]
  have hmaps : MapsTo (fun t : ℝ ↦ RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜)
      (Icc 0 1) J := fun t ht ↦ by
    have hC := isHermitian_and_spectrum_convex_combo_subset hA hB hf.1 hsA hsB ht
    exact re_inner_mem_of_spectrum_subset hC.1 hf.1 hC.2 hx
  have hcont_ray : Continuous (fun t : ℝ ↦
      RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜) := by
    simp_rw [re_inner_toEuclideanLin_convex_combo]; fun_prop
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ p t * f (RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜))
      volume 0 1 :=
    (hpc.mul (hfc.comp hcont_ray.continuousOn hmaps)).intervalIntegrable_of_Icc zero_le_one
  have hcont_rhs : ContinuousOn
      (fun t : ℝ ↦ RCLike.re ⟪toEuclideanLin (p t • cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜)
      (Icc 0 1) := by
    simp_rw [re_inner_toEuclideanLin_eq_re_dotProduct]
    have hcont_quad : Continuous (fun M : Matrix n n 𝕜 ↦
        RCLike.re (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp))) := by fun_prop
    exact hcont_quad.comp_continuousOn (continuousOn_p_smul_cfc hA hB hf.1 hsA hsB hfc hpc)
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ RCLike.re ⟪toEuclideanLin (p t • cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜)
      volume 0 1 :=
    hcont_rhs.intervalIntegrable_of_Icc zero_le_one
  refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun t ht ↦ ?_
  have hC := isHermitian_and_spectrum_convex_combo_subset hA hB hf.1 hsA hsB ht
  have hmp := apply_re_inner_le_re_inner_cfc hC.1 hC.2 hf hx
  have hsmul : RCLike.re ⟪toEuclideanLin (p t • cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜 =
      p t * RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜 := by
    rw [toEuclideanLin_real_smul, inner_smul_left, RCLike.conj_ofReal, RCLike.mul_re,
      RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
  rw [hsmul]
  exact mul_le_mul_of_nonneg_left hmp (hp_nonneg t ht)

/-- Equation `` (Section 2, line 120): for any unit vector $x$,
$\left(\int_0^1 p(t) \, dt\right)
f\left(\mathrm{re}\left\langle \frac{A+B}{2} x, x \right\rangle\right)
\le \mathrm{re}\left\langle \left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right) x, x \right\rangle$.
-/
theorem fejer_midpoint_rayleigh_le_integrated_cfc {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    (∫ t in (0 : ℝ)..1, p t) * f (RCLike.re ⟪toEuclideanLin ((2⁻¹ : ℝ) • (A + B)) x, x⟫_𝕜) ≤
      RCLike.re ⟪toEuclideanLin
        (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1) x, x⟫_𝕜 := by
  rw [re_inner_toEuclideanLin_midpoint]
  have h4 := fejer_rayleigh_quotient_le hf hfc hA hB hsA hsB hp_symm hp_nonneg hpc hx
  have h5 := fejer_integrated_mond_pecaric_le hf hfc hA hB hsA hsB hp_nonneg hpc hx
  simp_rw [re_inner_toEuclideanLin_convex_combo] at h5
  exact h4.trans h5

/-- Ky Fan / Schur–Horn prefix-sum bound: for any Hermitian $R \in \mathcal{M}_n(\mathbb{K})$,
any orthonormal basis $v$ of $\mathrm{EuclideanSpace}\, \mathbb{K}\, n$ indexed by
$\mathrm{Fin}\, (\mathrm{card}\, n)$, and any $k : \mathrm{Fin}\, (\mathrm{card}\, n)$,
$\sum_{j \le k} \mathrm{re}\langle R v_j, v_j \rangle \le \sum_{j \le k} \lambda_j(R)$. -/
theorem sum_Iic_re_inner_le_sum_Iic_eigenvalues₀ {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {R : Matrix n n 𝕜} (hR : R.IsHermitian)
    (v : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n))
    (k : Fin (Fintype.card n)) :
    ∑ j ∈ Finset.Iic k, RCLike.re ⟪toEuclideanLin R (v j), v j⟫_𝕜 ≤
      ∑ j ∈ Finset.Iic k, hR.eigenvalues₀ j := by
  let c : Fin (Fintype.card n) → ℝ := fun j ↦ if j ≤ k then 1 else 0
  have hc : Antitone c := fun i j hij ↦ by
    dsimp only [c]
    split_ifs with hjk hik
    · exact le_rfl
    · exact (hik (hij.trans hjk)).elim
    · exact zero_le_one
    · exact le_rfl
  have hschur :=
    (isSymmetric_toEuclideanLin_iff.mpr hR).sum_mul_re_inner_apply_self_le_sum_mul_eigenvalues
      finrank_euclideanSpace v hc
  have hsum_eq : ∀ g : Fin (Fintype.card n) → ℝ,
      (∑ j : Fin (Fintype.card n), c j * g j) = ∑ j ∈ Finset.Iic k, g j := fun g ↦ by
    simp only [c, ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j; simp
  rw [hsum_eq, hsum_eq] at hschur
  exact hschur

/-- **Theorem 2.1** (``, Section 2, lines 86–134):
Let $f : J \to \mathbb{R}$ be convex and continuous on a convex set $J \subseteq \mathbb{R}$, and
let $p : [0, 1] \to [0, \infty)$ be continuous and symmetric about $t = \frac{1}{2}$. If
$A, B \in \mathcal{M}_n(\mathbb{K})$ are Hermitian with spectra in $J$, then
$\lambda\left(\left(\int_0^1 p(t) \, dt\right) f\left(\frac{A + B}{2}\right)\right) \prec_w
\lambda\left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right)$. -/
theorem matrix_fejer_weakMajorization {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    MatrixWeaklySubmajorizedBy
      (isHermitian_real_smul (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B))) (∫ t in (0 : ℝ)..1, p t))
      (isHermitian_fejer_rhs hA hB hf.1 hsA hsB hfc hpc) := by
  let H : Matrix n n 𝕜 := (2⁻¹ : ℝ) • (A + B)
  have hH : H.IsHermitian := isHermitian_midpoint hA hB
  let c : ℝ := ∫ t in (0 : ℝ)..1, p t
  have hc : 0 ≤ c := intervalIntegral.integral_nonneg zero_le_one hp_nonneg
  let hL : (c • cfc f H).IsHermitian := isHermitian_real_smul (isHermitian_cfc f H) c
  let R : Matrix n n 𝕜 := matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1
  have hR : R.IsHermitian := isHermitian_fejer_rhs hA hB hf.1 hsA hsB hfc hpc
  let m : ℕ := Fintype.card n
  let e : n ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin m).symm
  let μ : Fin m → ℝ := fun i ↦ f (hH.eigenvalues (e.symm i))
  let σ : Equiv.Perm (Fin m) := Tuple.sortDesc μ
  have hμ_anti : Antitone (μ ∘ σ) := Tuple.antitone_sortDesc μ
  have hcμ_anti : Antitone (fun j : Fin m ↦ c * μ (σ j)) :=
    fun i j hij ↦ mul_le_mul_of_nonneg_left (hμ_anti hij) hc
  let v : OrthonormalBasis (Fin m) 𝕜 (EuclideanSpace 𝕜 n) :=
    hH.eigenvectorBasis.reindex (e.trans σ.symm)
  have hv_apply : ∀ j : Fin m, v j = hH.eigenvectorBasis (e.symm (σ j)) := fun j ↦ by simp [v]
  have hL_eig : ∀ j : Fin m,
      toEuclideanLin (c • cfc f H) (v j) = ((c * μ (σ j) : ℝ) : 𝕜) • v j := fun j ↦ by
    rw [hv_apply, toEuclideanLin_real_smul]
    have h1 := toEuclideanLin_eigenvectorBasis hH (e.symm (σ j))
    have h2 := hH.toEuclideanLin_cfc_apply_of_apply_eq_smul f h1
    rw [h2, smul_smul, ← RCLike.ofReal_mul]
  have hL_eigenvalues₀ : hL.eigenvalues₀ = fun j : Fin m ↦ c * μ (σ j) :=
    (isSymmetric_toEuclideanLin_iff.mpr hL).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace v hcμ_anti hL_eig
  have hv_rayleigh : ∀ j : Fin m,
      RCLike.re ⟪toEuclideanLin H (v j), v j⟫_𝕜 = hH.eigenvalues (e.symm (σ j)) := fun j ↦ by
    have hv_norm : ‖v j‖ = 1 := v.orthonormal.1 j
    have h1 : toEuclideanLin H (v j) = (hH.eigenvalues (e.symm (σ j)) : 𝕜) • v j := by
      rw [hv_apply]; exact toEuclideanLin_eigenvectorBasis hH (e.symm (σ j))
    rw [h1, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, hv_norm]; simp
  rw [matrixWeaklySubmajorizedBy_iff]
  intro k
  calc
    ∑ j ∈ Finset.Iic k, hL.eigenvalues₀ j
      = ∑ j ∈ Finset.Iic k, c * f (RCLike.re ⟪toEuclideanLin H (v j), v j⟫_𝕜) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [congr_fun hL_eigenvalues₀ j, hv_rayleigh j]
    _ ≤ ∑ j ∈ Finset.Iic k, RCLike.re ⟪toEuclideanLin R (v j), v j⟫_𝕜 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact fejer_midpoint_rayleigh_le_integrated_cfc hf hfc hA hB hsA hsB
            hp_symm hp_nonneg hpc (v.orthonormal.1 j)
    _ ≤ ∑ j ∈ Finset.Iic k, hR.eigenvalues₀ j :=
          sum_Iic_re_inner_le_sum_Iic_eigenvalues₀ hR v k

/-- Matrix Hermite–Hadamard weak submajorization inequality (Section 1, line 81 `\cite{moslehian}`,
specializing Theorem 2.1 to $p(t) = 1$):
$\lambda\left(f\left(\frac{A + B}{2}\right)\right) \prec_w
\lambda\left(\int_0^1 f((1 - t)A + tB) \, dt\right)$. -/
theorem matrix_hermiteHadamard_weakMajorization {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J) :
    MatrixWeaklySubmajorizedBy
      (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B)))
      (isHermitian_matrixIntervalIntegral zero_le_one
        (fun t _ ↦ isHermitian_cfc f ((1 - t) • A + t • B))
        (intervalIntegrable_cfc_convex_combo hA hB hf.1 hsA hsB hfc)) := by
  have h := matrix_fejer_weakMajorization hf hfc hA hB hsA hsB
    (isSymmetricOnUnit_const 1) (fun _ _ ↦ zero_le_one) continuousOn_const
  have hint_one : (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  rw [matrixWeaklySubmajorizedBy_iff] at h ⊢
  intro k
  have hk := h k
  have hL_eq : (isHermitian_real_smul (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B)))
      (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ))).eigenvalues₀ =
      (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B))).eigenvalues₀ := by
    congr 1; simp [hint_one]
  have hR_eq : (isHermitian_fejer_rhs hA hB hf.1 hsA hsB hfc
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1))).eigenvalues₀ =
      (isHermitian_matrixIntervalIntegral zero_le_one
        (fun t _ ↦ isHermitian_cfc f ((1 - t) • A + t • B))
        (intervalIntegrable_cfc_convex_combo hA hB hf.1 hsA hsB hfc)).eigenvalues₀ := by
    congr 1; ext i j; simp
  rwa [hL_eq, hR_eq] at hk

end Papers.arxiv_2102_07335
