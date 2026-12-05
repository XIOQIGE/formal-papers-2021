module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Continuous Eigenvalue Functions and Block-Toeplitz Matrices (`\label{def-multilevel}`)

Formalization of Lemma 3.1 (`\label{lemm:continuity_eig}`) and Definition 3.2
(`\label{def-multilevel}`) of Section 3.1 of Bolten, Donatelli, Ferrari, and Furci
(`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `continuous_hermitian_eigenvalues₀`, `spectrum_subset_range_ofReal_iff_im_eq_zero`,
  `exists_continuous_real_eigenvalue_functions`: continuity of ordered real eigenvalue functions for
  Hermitian and general real-spectrum continuous matrix families.
* `shiftMatrix`, `symbolFourierCoeff`, `symbolFourierCoeff_trigPoly`, `blockToeplitz`, `trigVec`:
  shift matrices $J_n^{(j)}$, matrix Fourier coefficients $\hat{\mathbf{f}}_j$, block-Toeplitz
  matrices $T_n(\mathbf{f})$, integral quadratic-form identity `dotProduct_blockToeplitz_mulVec`,
  positive semidefiniteness, strict positive definiteness `posDef_blockToeplitz`, and spectral norm
  bound `opNorm_blockToeplitz_le`.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), `\label{sec:proposal_block_circ}`
(lines 298–329):
* `\label{lemm:continuity_eig}`: `continuous_hermitian_eigenvalues₀`,
  `spectrum_subset_range_ofReal_iff_im_eq_zero`, `exists_continuous_real_eigenvalue_functions`.
* `\label{def-multilevel}`: `shiftMatrix`, `symbolFourierCoeff`, `symbolFourierCoeff_trigPoly`,
  `blockToeplitz`, `trigVec`, `isHermitian_blockToeplitz`, `dotProduct_blockToeplitz_mulVec`,
  `posSemidef_blockToeplitz`, `posDef_blockToeplitz`, `opNorm_blockToeplitz_le`.

## Formalization notes

* In `\label{def-multilevel}` (line 316), the prose parenthetically refers to "$d$ blocks of size
  $n$", whereas $T_n(\mathbf{f}) = \sum_{|j| < n} J_n^{(j)} \otimes \hat{\mathbf{f}}_j$ (line
  319) has $n \times n$ blocks of size $d \times d$ (`Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ`).
-/

public section

open scoped BigOperators ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### Continuous Real Eigenvalue Functions -/

section ContinuousEigenvalues

/-- Ordered decreasing real eigenvalue functions of a continuous Hermitian matrix family are
continuous. -/
theorem continuous_hermitian_eigenvalues₀ {Q ι 𝕜 : Type*} [TopologicalSpace Q]
    [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {f : Q → Matrix ι ι 𝕜}
    (hf : Continuous f) (hH : ∀ θ, (f θ).IsHermitian) :
    Continuous fun θ ↦ (hH θ).eigenvalues₀ :=
  continuous_eigenvalues₀.comp (hf.subtype_mk hH)

/-- The complex spectrum of `A : Matrix (Fin d) (Fin d) ℂ` lies in `ℝ` if and only if every root
of `A.charpoly` has zero imaginary part. -/
theorem spectrum_subset_range_ofReal_iff_im_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    spectrum ℂ A ⊆ Set.range Complex.ofReal ↔ ∀ z ∈ A.charpoly.roots, z.im = 0 := by
  have hne : A.charpoly ≠ 0 := (charpoly_monic A).ne_zero
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [Polynomial.mem_roots hne, ← charpoly_toLin' A,
      ← Module.End.mem_spectrum_iff_isRoot_charpoly, spectrum_toLin'] at hz
    rcases h hz with ⟨r, rfl⟩; exact Complex.ofReal_im r
  · rw [← spectrum_toLin', Module.End.mem_spectrum_iff_isRoot_charpoly, charpoly_toLin',
      ← Polynomial.mem_roots hne] at hz
    exact ⟨z.re, Complex.ext rfl (h z hz).symm⟩

private lemma multiset_map_get_univ : ∀ (L : List ℝ),
    Multiset.map L.get (Finset.univ : Finset (Fin L.length)).val = (L : Multiset ℝ)
  | [] => by simp
  | x :: xs => by
    change Multiset.map (x :: xs).get (Finset.univ : Finset (Fin (xs.length + 1))).val =
      x ::ₘ (xs : Multiset ℝ)
    rw [Fin.univ_succ, Finset.cons_val, Finset.map_val, Multiset.map_cons, Multiset.map_map]
    exact congrArg (x ::ₘ ·) (multiset_map_get_univ xs)

private noncomputable def sortedRealCharpolyRoots {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Fin d → ℝ :=
  have hcard : ((A.charpoly.roots.map Complex.re).sort (· ≤ ·)).length = d := by
    rw [Multiset.length_sort, Multiset.card_map,
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly),
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  fun i ↦ ((A.charpoly.roots.map Complex.re).sort (· ≤ ·)).get (i.cast hcard.symm)

private lemma monotone_sortedRealCharpolyRoots {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Monotone (sortedRealCharpolyRoots A) := fun _ _ hij ↦
  (Multiset.pairwise_sort (A.charpoly.roots.map Complex.re) (· ≤ ·)).rel_get_of_le
    (by rw [← Fin.val_fin_le, Fin.val_cast, Fin.val_cast]; exact hij)

private lemma multiset_map_sortedRealCharpolyRoots {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Multiset.map (sortedRealCharpolyRoots A) Finset.univ.val = A.charpoly.roots.map Complex.re := by
  set L := (A.charpoly.roots.map Complex.re).sort (· ≤ ·)
  have hcard : L.length = d := by
    rw [Multiset.length_sort, Multiset.card_map,
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly),
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  calc Multiset.map (sortedRealCharpolyRoots A) Finset.univ.val
      = Multiset.map L.get (Multiset.map (finCongr hcard.symm) Finset.univ.val) := by
          rw [Multiset.map_map]; rfl
    _ = (L : Multiset ℝ) := by rw [Multiset.map_univ_val_equiv, multiset_map_get_univ]
    _ = A.charpoly.roots.map Complex.re := Multiset.sort_eq _ _

private lemma roots_eq_map_sortedRealCharpolyRoots {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hreal : ∀ z ∈ A.charpoly.roots, z.im = 0) :
    A.charpoly.roots =
      Multiset.map (fun i ↦ ((sortedRealCharpolyRoots A i : ℝ) : ℂ)) Finset.univ.val := by
  have hcomp : Multiset.map (fun i ↦ ((sortedRealCharpolyRoots A i : ℝ) : ℂ)) Finset.univ.val =
      Multiset.map Complex.ofReal (Multiset.map (sortedRealCharpolyRoots A) Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [hcomp, multiset_map_sortedRealCharpolyRoots, Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id' A.charpoly.roots]
  refine Multiset.map_congr rfl fun z hz ↦ ?_
  dsimp only [id_eq, Function.comp_apply]; exact Complex.ext rfl (hreal z hz)

private lemma charpoly_eq_prod_sortedRealCharpolyRoots {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hreal : ∀ z ∈ A.charpoly.roots, z.im = 0) :
    A.charpoly =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C ((sortedRealCharpolyRoots A i : ℝ) : ℂ)) := by
  conv_lhs => rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots, (charpoly_monic A).leadingCoeff,
    map_one, one_mul, roots_eq_map_sortedRealCharpolyRoots hreal, Multiset.map_map]
  rfl

private lemma monotone_sub_lt_of_multiset_eq {d : ℕ} {u v a b : Fin d → ℝ}
    (hu : Monotone u) (hv : Monotone v)
    (hua : Multiset.map u Finset.univ.val = Multiset.map a Finset.univ.val)
    (hvb : Multiset.map v Finset.univ.val = Multiset.map b Finset.univ.val)
    {ε : ℝ} (hab : ∀ i, |a i - b i| < ε) (k : Fin d) : u k - v k < ε := by
  classical
  set A : Finset (Fin d) := Finset.univ.filter fun i ↦ u k ≤ a i
  set B : Finset (Fin d) := Finset.univ.filter fun i ↦ b i ≤ v k
  set U : Finset (Fin d) := Finset.univ.filter fun j ↦ k ≤ j
  set V : Finset (Fin d) := Finset.univ.filter fun j ↦ j ≤ k
  have hA_card : U.card ≤ A.card := by
    have h1 : U.card ≤ (Finset.univ.filter fun j ↦ u k ≤ u j).card := Finset.card_le_card
      fun j hj ↦ by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hu hj
    have hc := congrArg (Multiset.countP (fun x ↦ u k ≤ x)) hua
    rw [Multiset.countP_map, Multiset.countP_map, ← Finset.filter_val, ← Finset.filter_val] at hc
    exact h1.trans_eq hc
  have hB_card : V.card ≤ B.card := by
    have h1 : V.card ≤ (Finset.univ.filter fun j ↦ v j ≤ v k).card := Finset.card_le_card
      fun j hj ↦ by simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hv hj
    have hc := congrArg (Multiset.countP (fun x ↦ x ≤ v k)) hvb
    rw [Multiset.countP_map, Multiset.countP_map, ← Finset.filter_val, ← Finset.filter_val] at hc
    exact h1.trans_eq hc
  have hUV_union : U ∪ V = Finset.univ := by
    ext j; simp only [U, V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact le_total k j
  have hUV_sum : d < U.card + V.card := by
    have h1 := Finset.card_union_add_card_inter U V
    have h2 : 1 ≤ (U ∩ V).card := Finset.one_le_card.mpr ⟨k, by simp [U, V]⟩
    rw [hUV_union, Finset.card_fin] at h1; omega
  have hAB_inter : (A ∩ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h1 := Finset.card_union_add_card_inter A B
    have h2 : (A ∪ B).card ≤ d := (Finset.card_le_univ _).trans_eq (Finset.card_fin d)
    rw [hemp, Finset.card_empty] at h1; omega
  rcases hAB_inter with ⟨i₀, hi₀⟩
  simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
  linarith [(abs_lt.mp (hab i₀)).2, hi₀.1, hi₀.2]

private lemma continuous_sortedRealCharpolyRoots {Q : Type*} [TopologicalSpace Q] {d : ℕ}
    {f : Q → Matrix (Fin d) (Fin d) ℂ} (hf : Continuous f) (i : Fin d) :
    Continuous fun θ ↦ sortedRealCharpolyRoots (f θ) i := by
  rw [continuous_iff_continuousAt]; intro θ₀; rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨δ, hδ, hmatch⟩ := (charpoly_monic (f θ₀)).exists_prod_X_sub_C_norm_sub_lt hε
  have hdeg₀ : (f θ₀).charpoly.natDegree = d := by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hev : ∀ᶠ θ in 𝓝 θ₀, ∀ k : Fin d,
      ‖(f θ).charpoly.coeff k.val - (f θ₀).charpoly.coeff k.val‖ < δ :=
    Filter.eventually_all.mpr fun k ↦ by
      simpa only [Function.comp_apply, dist_eq_norm] using Metric.continuousAt_iff'.mp
        (((continuous_charpoly_coeff k.val).comp hf).continuousAt (x := θ₀)) δ hδ
  filter_upwards [hev] with θ hθ
  have hdegθ : (f θ).charpoly.natDegree = (f θ₀).charpoly.natDegree := by
    rw [hdeg₀, charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨a, b, ha, hb, hab⟩ := hmatch (f θ).charpoly (charpoly_monic (f θ)) hdegθ
    (fun k hk ↦ hθ ⟨k, hdeg₀ ▸ hk⟩)
  let e : Fin d ≃ Fin (f θ₀).charpoly.natDegree := finCongr hdeg₀.symm
  let aR : Fin d → ℝ := fun j ↦ (a (e j)).re
  let bR : Fin d → ℝ := fun j ↦ (b (e j)).re
  have ha_roots : Multiset.map (sortedRealCharpolyRoots (f θ₀)) Finset.univ.val =
      Multiset.map aR Finset.univ.val := by
    rw [multiset_map_sortedRealCharpolyRoots, ha, Polynomial.roots_prod_X_sub_C_map,
      show aR = (fun j ↦ (a j).re) ∘ e from rfl, ← Multiset.map_map,
      Multiset.map_univ_val_equiv, Multiset.map_map]; rfl
  have hb_roots : Multiset.map (sortedRealCharpolyRoots (f θ)) Finset.univ.val =
      Multiset.map bR Finset.univ.val := by
    rw [multiset_map_sortedRealCharpolyRoots, hb, Polynomial.roots_prod_X_sub_C_map,
      show bR = (fun j ↦ (b j).re) ∘ e from rfl, ← Multiset.map_map,
      Multiset.map_univ_val_equiv, Multiset.map_map]; rfl
  have habR : ∀ j : Fin d, |aR j - bR j| < ε := fun j ↦
    (by simpa only [aR, bR, ← Complex.sub_re] using
      Complex.abs_re_le_norm (a (e j) - b (e j)) : |aR j - bR j| ≤ _).trans_lt (hab (e j))
  have habR' : ∀ j : Fin d, |bR j - aR j| < ε := fun j ↦ by rw [abs_sub_comm]; exact habR j
  have h1 := monotone_sub_lt_of_multiset_eq (monotone_sortedRealCharpolyRoots (f θ₀))
    (monotone_sortedRealCharpolyRoots (f θ)) ha_roots hb_roots habR i
  have h2 := monotone_sub_lt_of_multiset_eq (monotone_sortedRealCharpolyRoots (f θ))
    (monotone_sortedRealCharpolyRoots (f θ₀)) hb_roots ha_roots habR' i
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, h2⟩

/-- Every continuous matrix family `f : Q → Matrix (Fin d) (Fin d) ℂ` whose characteristic roots
are real at every point admits `d` continuous real-valued functions ordered monotonically that
factor `(f θ).charpoly` and enumerate all eigenvalues of `f θ` with multiplicity. -/
theorem exists_continuous_real_eigenvalue_functions {Q : Type*} [TopologicalSpace Q] {d : ℕ}
    {f : Q → Matrix (Fin d) (Fin d) ℂ} (hf : Continuous f)
    (hreal : ∀ θ : Q, ∀ z ∈ (f θ).charpoly.roots, z.im = 0) :
    ∃ eig : Fin d → C(Q, ℝ),
      (∀ θ : Q, Monotone fun i ↦ eig i θ) ∧
      (∀ θ : Q, (f θ).charpoly =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C ((eig i θ : ℝ) : ℂ))) ∧
      (∀ θ : Q, (f θ).charpoly.roots =
        Multiset.map (fun i ↦ ((eig i θ : ℝ) : ℂ)) Finset.univ.val) ∧
      (∀ θ : Q, {z : ℂ | Module.End.HasEigenvalue (toLin' (f θ)) z} =
        Set.range fun i ↦ ((eig i θ : ℝ) : ℂ)) := by
  refine ⟨fun i ↦ ⟨fun θ ↦ sortedRealCharpolyRoots (f θ) i,
      continuous_sortedRealCharpolyRoots hf i⟩,
    fun θ ↦ monotone_sortedRealCharpolyRoots (f θ),
    fun θ ↦ charpoly_eq_prod_sortedRealCharpolyRoots (hreal θ),
    fun θ ↦ roots_eq_map_sortedRealCharpolyRoots (hreal θ), fun θ ↦ ?_⟩
  ext z; have hne : (f θ).charpoly ≠ 0 := (charpoly_monic (f θ)).ne_zero
  rw [Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin',
    ← Polynomial.mem_roots hne, roots_eq_map_sortedRealCharpolyRoots (hreal θ)]
  simp [Set.mem_range]

end ContinuousEigenvalues

/-! ### Shift Matrix, Matrix Fourier Coefficients, and Block-Toeplitz Matrices -/

section BlockToeplitz

/-- The $n \times n$ Toeplitz shift matrix $J_n^{(j)}$ with `1` on diagonal `i - k = j`. -/
def shiftMatrix (n : ℕ) (j : ℤ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  of fun i k ↦ if (i.val : ℤ) - (k.val : ℤ) = j then 1 else 0

/-- Unfolded definition of `shiftMatrix`. -/
theorem shiftMatrix_def (n : ℕ) (j : ℤ) (R : Type*) [Zero R] [One R] :
    shiftMatrix n j R = of fun i k ↦ if (i.val : ℤ) - (k.val : ℤ) = j then 1 else 0 := by rfl

/-- Entrywise formula for `shiftMatrix`. -/
@[simp, grind =]
theorem shiftMatrix_apply (n : ℕ) (j : ℤ) (R : Type*) [Zero R] [One R] (i k : Fin n) :
    shiftMatrix n j R i k = if (i.val : ℤ) - (k.val : ℤ) = j then 1 else 0 := by rfl

/-- At shift `j = 0`, `shiftMatrix n 0 R` is the identity matrix. -/
@[simp]
theorem shiftMatrix_zero (n : ℕ) (R : Type*) [Zero R] [One R] : shiftMatrix n 0 R = 1 := by
  ext i k; simp only [shiftMatrix_apply, sub_eq_zero, Nat.cast_inj, Fin.val_inj, Matrix.one_apply]

/-- Transposing `shiftMatrix n j R` negates the shift index `j`. -/
@[simp]
theorem shiftMatrix_transpose (n : ℕ) (j : ℤ) (R : Type*) [Zero R] [One R] :
    (shiftMatrix n j R)ᵀ = shiftMatrix n (-j) R := by
  ext i k; exact if_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩ rfl rfl

/-- Conjugate-transposing `shiftMatrix n j R` negates the shift index `j`. -/
@[simp]
theorem shiftMatrix_conjTranspose (n : ℕ) (j : ℤ) (R : Type*) [NonAssocSemiring R] [StarRing R] :
    (shiftMatrix n j R)ᴴ = shiftMatrix n (-j) R := by
  ext i k; by_cases h : (k.val : ℤ) - (i.val : ℤ) = j
  · simp [conjTranspose_apply, h, show (i.val : ℤ) - (k.val : ℤ) = -j by omega]
  · simp [conjTranspose_apply, h, show (i.val : ℤ) - (k.val : ℤ) ≠ -j by omega]

/-- When `n ≤ j.natAbs`, `shiftMatrix n j R` vanishes identically. -/
theorem shiftMatrix_eq_zero_of_natAbs_ge {n : ℕ} {j : ℤ} (hj : n ≤ j.natAbs)
    (R : Type*) [Zero R] [One R] : shiftMatrix n j R = 0 := by
  ext i k; simp only [shiftMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]
  intro h; exfalso; have := i.isLt; have := k.isLt; omega

/-- Matrix Fourier coefficient $\hat{\mathbf{f}}_j = \frac{1}{2\pi}\int_{-\pi}^{\pi}
\mathbf{f}(\theta) e^{-i j \theta}\,d\theta$. -/
noncomputable def symbolFourierCoeff {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (j : ℤ) :
    Matrix (Fin d) (Fin d) ℂ :=
  of fun α β ↦ ((2 * Real.pi)⁻¹ : ℂ) *
    ∫ θ in (-Real.pi)..Real.pi, f θ α β * Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ))

/-- Unfolded definition of `symbolFourierCoeff`. -/
theorem symbolFourierCoeff_def {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (j : ℤ) :
    symbolFourierCoeff f j = of fun α β ↦ ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ θ in (-Real.pi)..Real.pi, f θ α β * Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ)) := by rfl

/-- Entrywise integral formula for `symbolFourierCoeff`. -/
@[simp, grind =]
theorem symbolFourierCoeff_apply {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (j : ℤ) (α β : Fin d) :
    symbolFourierCoeff f j α β = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ θ in (-Real.pi)..Real.pi, f θ α β * Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ)) := by rfl

private lemma continuous_exp_int_phase (j : ℤ) :
    Continuous fun θ : ℝ ↦ Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ)) := by fun_prop

/-- Additivity of `symbolFourierCoeff` for interval-integrable matrix symbols on `(-π)..π`. -/
theorem symbolFourierCoeff_add {d : ℕ} {f g : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : ∀ α β, IntervalIntegrable (fun θ ↦ f θ α β) MeasureTheory.volume (-Real.pi) Real.pi)
    (hg : ∀ α β, IntervalIntegrable (fun θ ↦ g θ α β) MeasureTheory.volume (-Real.pi) Real.pi)
    (j : ℤ) : symbolFourierCoeff (f + g) j = symbolFourierCoeff f j + symbolFourierCoeff g j := by
  ext α β; have hce := (continuous_exp_int_phase j).continuousOn (s := Set.uIcc (-Real.pi) Real.pi)
  simp only [symbolFourierCoeff_apply, Pi.add_apply, Matrix.add_apply, add_mul]
  rw [intervalIntegral.integral_add ((hf α β).mul_continuousOn hce) ((hg α β).mul_continuousOn hce),
    mul_add]

/-- Complex scalar linearity of `symbolFourierCoeff`. -/
theorem symbolFourierCoeff_smul {d : ℕ} (c : ℂ) (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (j : ℤ) :
    symbolFourierCoeff (c • f) j = c • symbolFourierCoeff f j := by
  ext α β; simp only [symbolFourierCoeff_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    mul_assoc, intervalIntegral.integral_const_mul]; ring

/-- For a pointwise Hermitian symbol `f`,
$\hat{\mathbf{f}}_{-j} = \hat{\mathbf{f}}_j^{\mathrm{H}}$. -/
theorem symbolFourierCoeff_neg_of_isHermitian {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ θ, (f θ).IsHermitian) (j : ℤ) :
    symbolFourierCoeff f (-j) = (symbolFourierCoeff f j)ᴴ := by
  ext α β; rw [conjTranspose_apply, symbolFourierCoeff_apply, symbolFourierCoeff_apply, star_mul',
    Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
  have hpi : (starRingEnd ℂ) ((2 * Real.pi)⁻¹ : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) := by
    simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  rw [hpi]; congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hfθ : (starRingEnd ℂ) (f θ β α) = f θ α β := by
    simpa only [conjTranspose_apply, Complex.star_def] using congr_fun₂ (hH θ) α β
  rw [map_mul, hfθ, ← Complex.exp_conj]; congr 2
  simp only [map_mul, map_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_neg]; ring

private lemma integral_exp_int_mul_I (m : ℤ) :
    ((2 * Real.pi)⁻¹ : ℂ) *
      (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]; field_simp [hpi]
  · simp only [hm, ↓reduceIte]
    have hne : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let G : ℂ → ℂ := fun z ↦ (Complex.I * (m : ℂ))⁻¹ * Complex.exp (Complex.I * (m : ℂ) * z)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ ↦ G x) (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := fun θ _ ↦
      ((((hasDerivAt_id (θ : ℂ)).const_mul (Complex.I * (m : ℂ))).cexp).const_mul
        (Complex.I * (m : ℂ))⁻¹ |>.congr_deriv
          (by dsimp only [id_eq]; field_simp [hne])).comp_ofReal
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
        MeasureTheory.volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * ↑Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [G, hexp, sub_self, mul_zero]

/-- Exact recovery of matrix coefficients for a finite matrix-valued trigonometric polynomial. -/
theorem symbolFourierCoeff_trigPoly {d : ℕ} (S : Finset ℤ) (c : ℤ → Matrix (Fin d) (Fin d) ℂ)
    (j : ℤ) :
    symbolFourierCoeff (fun θ ↦ ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • c k) j =
      if j ∈ S then c j else 0 := by
  ext α β; rw [symbolFourierCoeff_apply]
  have hrew : (fun θ : ℝ ↦ (∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • c k) α β *
        Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ ∑ k ∈ S, c k α β * Complex.exp (Complex.I * (((k - j : ℤ) : ℂ)) * (θ : ℂ)) := by
    funext θ; rw [Matrix.sum_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * c k α β *
          Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ)) =
        c k α β * (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ))) by ring, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hrew, intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun θ : ℝ ↦
        c k α β * Complex.exp (Complex.I * ((k - j : ℤ) : ℂ) * (θ : ℂ))).intervalIntegrable _ _,
    Finset.mul_sum]
  have hterm : ∀ k ∈ S, ((2 * Real.pi)⁻¹ : ℂ) * (∫ θ in (-Real.pi)..Real.pi,
        c k α β * Complex.exp (Complex.I * ((k - j : ℤ) : ℂ) * (θ : ℂ))) =
      if k = j then c k α β else 0 := fun k _ ↦ by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm ((2 * Real.pi)⁻¹ : ℂ) (c k α β), mul_assoc, integral_exp_int_mul_I (k - j)]
    by_cases hkj : k = j <;> simp [hkj, sub_eq_zero]
  rw [Finset.sum_congr rfl hterm]; by_cases hj : j ∈ S <;> simp [hj]

private lemma sum_shiftMatrix_kronecker_apply (n : ℕ) {d : ℕ} (c : ℤ → Matrix (Fin d) (Fin d) ℂ)
    (r s : Fin n) (α β : Fin d) :
    (∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), shiftMatrix n j ℂ ⊗ₖ c j) (r, α) (s, β) =
      c ((r.val : ℤ) - (s.val : ℤ)) α β := by
  rw [Matrix.sum_apply]
  have hmem : (r.val : ℤ) - (s.val : ℤ) ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) := by
    rw [Finset.mem_Ioo]; have := r.isLt; have := s.isLt; omega
  rw [Finset.sum_eq_single ((r.val : ℤ) - (s.val : ℤ))]
  · simp [kroneckerMap_apply]
  · intro j _ hj; simp [kroneckerMap_apply, hj.symm]
  · intro habs; exact absurd hmem habs

/-- Block-Toeplitz matrix
$T_n(\mathbf{f}) = \sum_{|j| < n} J_n^{(j)} \otimes \hat{\mathbf{f}}_j$. -/
noncomputable def blockToeplitz (n : ℕ) {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ :=
  ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), shiftMatrix n j ℂ ⊗ₖ symbolFourierCoeff f j

/-- Unfolded definition of `blockToeplitz`. -/
theorem blockToeplitz_def (n : ℕ) {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    blockToeplitz n f =
      ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), shiftMatrix n j ℂ ⊗ₖ symbolFourierCoeff f j := by rfl

/-- Entrywise formula for `blockToeplitz`. -/
@[simp, grind =]
theorem blockToeplitz_apply (n : ℕ) {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (r s : Fin n) (α β : Fin d) :
    blockToeplitz n f (r, α) (s, β) = symbolFourierCoeff f ((r.val : ℤ) - (s.val : ℤ)) α β :=
  sum_shiftMatrix_kronecker_apply n (symbolFourierCoeff f) r s α β

/-- Block-Toeplitz matrix of a finite trigonometric polynomial symbol. -/
theorem blockToeplitz_trigPoly (n : ℕ) {d : ℕ} (S : Finset ℤ) (c : ℤ → Matrix (Fin d) (Fin d) ℂ) :
    blockToeplitz n (fun θ ↦ ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • c k) =
      ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), shiftMatrix n j ℂ ⊗ₖ (if j ∈ S then c j else 0) := by
  ext ⟨r, α⟩ ⟨s, β⟩
  rw [blockToeplitz_apply, sum_shiftMatrix_kronecker_apply, symbolFourierCoeff_trigPoly]

/-- Pointwise Hermitian symmetry of `f` implies Hermitian symmetry of `blockToeplitz n f`. -/
theorem isHermitian_blockToeplitz (n : ℕ) {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ θ, (f θ).IsHermitian) : (blockToeplitz n f).IsHermitian := by
  ext ⟨r, α⟩ ⟨s, β⟩; rw [conjTranspose_apply, blockToeplitz_apply, blockToeplitz_apply]
  have hneg := congr_fun₂ (symbolFourierCoeff_neg_of_isHermitian hH ((s.val : ℤ) - (r.val : ℤ))) α β
  rw [conjTranspose_apply] at hneg; simpa only [neg_sub] using hneg.symm

/-- Vector-valued trigonometric polynomial
$\theta \mapsto \sum_{r < n} e^{i r \theta} v_{r, \cdot}$. -/
noncomputable def trigVec {n d : ℕ} (v : Fin n × Fin d → ℂ) (θ : ℝ) : Fin d → ℂ :=
  fun α ↦ ∑ r : Fin n, Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ)) * v (r, α)

/-- Unfolded definition of `trigVec`. -/
theorem trigVec_def {n d : ℕ} (v : Fin n × Fin d → ℂ) (θ : ℝ) :
    trigVec v θ =
      fun α ↦ ∑ r : Fin n, Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ)) * v (r, α) := by rfl

/-- Componentwise formula for `trigVec`. -/
@[simp, grind =]
theorem trigVec_apply {n d : ℕ} (v : Fin n × Fin d → ℂ) (θ : ℝ) (α : Fin d) :
    trigVec v θ α =
      ∑ r : Fin n, Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ)) * v (r, α) := by rfl

/-- Exact integral quadratic-form representation of `blockToeplitz n f`. -/
theorem dotProduct_blockToeplitz_mulVec (n : ℕ) {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : ∀ α β, IntervalIntegrable (fun θ ↦ f θ α β) MeasureTheory.volume (-Real.pi) Real.pi)
    (v : Fin n × Fin d → ℂ) :
    star v ⬝ᵥ (blockToeplitz n f *ᵥ v) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ θ in (-Real.pi)..Real.pi, star (trigVec v θ) ⬝ᵥ (f θ *ᵥ trigVec v θ) := by
  let term : (Fin n × Fin d) → (Fin n × Fin d) → ℝ → ℂ := fun p q θ ↦ star (v p) * v q *
    (f θ p.2 q.2 * Complex.exp (-Complex.I * (((p.1.val : ℤ) - (q.1.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
  have hint_quad : ∀ p q, IntervalIntegrable (term p q) MeasureTheory.volume (-Real.pi) Real.pi :=
    fun p q ↦ ((hf p.2 q.2).mul_continuousOn
      (continuous_exp_int_phase ((p.1.val : ℤ) - (q.1.val : ℤ))).continuousOn).const_mul _
  have hint_inner : ∀ p, IntervalIntegrable (fun θ ↦ ∑ q, term p q θ)
      MeasureTheory.volume (-Real.pi) Real.pi := fun p ↦ by
    rw [show (fun θ ↦ ∑ q, term p q θ) = ∑ q, term p q by funext θ; simp]
    exact IntervalIntegrable.sum _ fun q _ ↦ hint_quad p q
  have hpoint : ∀ θ : ℝ, star (trigVec v θ) ⬝ᵥ (f θ *ᵥ trigVec v θ) = ∑ p, ∑ q, term p q θ := by
    intro θ
    have hconj : ∀ r : Fin n, star (Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ))) =
        Complex.exp (-Complex.I * (r.val : ℂ) * (θ : ℂ)) := fun r ↦ by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, map_natCast, Complex.conj_ofReal]
    simp only [dotProduct, mulVec, Pi.star_apply, trigVec_apply, star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
    calc (∑ α : Fin d, ∑ r : Fin n, ∑ β : Fin d, ∑ s : Fin n,
            star (Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ)) * v (r, α)) *
              (f θ α β * (Complex.exp (Complex.I * (s.val : ℂ) * (θ : ℂ)) * v (s, β))))
        = ∑ α : Fin d, ∑ r : Fin n, ∑ β : Fin d, ∑ s : Fin n, term (r, α) (s, β) θ :=
          Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun s _ ↦ by
              have hexp : Complex.exp (-Complex.I * (r.val : ℂ) * (θ : ℂ)) *
                  Complex.exp (Complex.I * (s.val : ℂ) * (θ : ℂ)) =
                  Complex.exp (-Complex.I * (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
                rw [← Complex.exp_add]; congr 1; push_cast; ring
              rw [star_mul, hconj r]; dsimp only [term]
              linear_combination star (v (r, α)) * v (s, β) * f θ α β * hexp
      _ = ∑ r : Fin n, ∑ α : Fin d, ∑ s : Fin n, ∑ β : Fin d, term (r, α) (s, β) θ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
      _ = ∑ p : Fin n × Fin d, ∑ q : Fin n × Fin d, term p q θ := by
          rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun α _ ↦ (Fintype.sum_prod_type fun q ↦ term (r, α) q θ).symm
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpoint θ,
    intervalIntegral.integral_finsetSum fun p _ ↦ hint_inner p]
  simp_rw [intervalIntegral.integral_finsetSum fun q _ ↦ hint_quad _ q]; dsimp only [term]
  simp_rw [intervalIntegral.integral_const_mul]; rw [Finset.mul_sum, dotProduct]
  refine Finset.sum_congr rfl fun ⟨r, α⟩ _ ↦ ?_
  rw [mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨s, β⟩ _ ↦ ?_
  rw [Pi.star_apply, blockToeplitz_apply, symbolFourierCoeff_apply]; ring

/-- A pointwise positive-semidefinite interval-integrable symbol generates a positive-semidefinite
block-Toeplitz matrix. -/
theorem posSemidef_blockToeplitz (n : ℕ) {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : ∀ α β, IntervalIntegrable (fun θ ↦ f θ α β) MeasureTheory.volume (-Real.pi) Real.pi)
    (hpsd : ∀ θ, (f θ).PosSemidef) : (blockToeplitz n f).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_blockToeplitz n fun θ ↦ (hpsd θ).isHermitian) fun v ↦ ?_
  rw [dotProduct_blockToeplitz_mulVec n hf v]
  let q : ℝ → ℝ := fun θ ↦ (star (trigVec v θ) ⬝ᵥ (f θ *ᵥ trigVec v θ)).re
  have hq_eq : ∀ θ : ℝ, star (trigVec v θ) ⬝ᵥ (f θ *ᵥ trigVec v θ) = (q θ : ℂ) := fun θ ↦
    Complex.ext rfl (by simpa only [RCLike.im_to_complex, Complex.ofReal_im] using
      (RCLike.nonneg_iff.mp ((hpsd θ).dotProduct_mulVec_nonneg (trigVec v θ))).2)
  rw [intervalIntegral.integral_congr fun θ _ ↦ hq_eq θ, intervalIntegral.integral_ofReal,
    show ((2 * Real.pi)⁻¹ : ℂ) * ↑(∫ θ in (-Real.pi)..Real.pi, q θ) =
      (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, q θ : ℝ) : ℂ) by push_cast; rfl]
  exact RCLike.nonneg_iff.mpr ⟨mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
      (hpsd θ).re_dotProduct_nonneg (trigVec v θ)), by simp⟩

/-- A continuous pointwise positive-semidefinite symbol that is positive definite at some point in
`(-π, π)` generates a strictly positive-definite block-Toeplitz matrix for every `n : ℕ`. -/
theorem posDef_blockToeplitz (n : ℕ) {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : Continuous f) (hpsd : ∀ θ, (f θ).PosSemidef)
    (hpd : ∃ θ₁ ∈ Set.Ioo (-Real.pi) Real.pi, (f θ₁).PosDef) : (blockToeplitz n f).PosDef := by
  have hf_int : ∀ α β,
      IntervalIntegrable (fun θ ↦ f θ α β) MeasureTheory.volume (-Real.pi) Real.pi := fun α β ↦
    ((continuous_apply β).comp ((continuous_apply α).comp hf)).intervalIntegrable _ _
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_blockToeplitz n fun θ ↦ (hpsd θ).isHermitian) fun v hv ↦ ?_
  obtain ⟨⟨r₀, α₀⟩, hv₀⟩ : ∃ p : Fin n × Fin d, v p ≠ 0 := Function.ne_iff.mp hv
  rcases hpd with ⟨θ₁, hθ₁_mem, hθ₁_pd⟩
  let U : Set ℝ := Set.Ioo (-Real.pi) Real.pi ∩
    {θ : ℝ | ∀ x : Fin d → ℂ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ f θ *ᵥ x)}
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioo.inter (TauCeti.isOpen_setOfPred_re_dotProduct_pos.preimage hf)) θ₁
    ⟨hθ₁_mem, fun x hx ↦ hθ₁_pd.re_dotProduct_pos hx⟩
  let P : Polynomial ℂ := ∑ r : Fin n, Polynomial.monomial r.val (v (r, α₀))
  have hP_ne : P ≠ 0 := fun h0 ↦ hv₀ <| by
    have hcoeff : P.coeff r₀.val = v (r₀, α₀) := by
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single r₀]
      · simp
      · intro r _ hr
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne (Fin.val_ne_of_ne hr.symm)
      · intro habs; exact absurd (Finset.mem_univ r₀) habs
    exact hcoeff.symm.trans (by simp [h0])
  let φ : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ))
  have hφ_inj : Set.InjOn φ (Set.Ioo (-Real.pi) Real.pi) := fun x hx y hy hxy ↦ by
    have hdiff : Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) = 1 := by
      have h1 : φ x * Complex.exp (-Complex.I * (y : ℂ)) = 1 := by
        rw [hxy]; dsimp only [φ]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
      dsimp only [φ] at h1; rw [← h1, ← Complex.exp_add]; congr 1; push_cast; ring
    have hcos : Real.cos (x - y) = 1 := by
      simpa only [Complex.exp_ofReal_mul_I_re, Complex.one_re] using congrArg Complex.re hdiff
    linarith [(Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.1])).mp hcos]
  have hI_sub_U : Set.Ioo (θ₁ - δ) (θ₁ + δ) ⊆ U := fun θ hθ ↦ hball_sub
    (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2]))
  have h_not_sub : ¬ (φ '' Set.Ioo (θ₁ - δ) (θ₁ + δ) ⊆ (P.roots.toFinset : Set ℂ)) := fun hsub ↦
    ((Set.Ioo_infinite (by linarith)).image (hφ_inj.mono fun x hx ↦ (hI_sub_U hx).1))
      ((Finset.finite_toSet _).subset hsub)
  obtain ⟨z, ⟨θ₂, hθ₂_I, rfl⟩, hz_not_root⟩ := Set.not_subset.mp h_not_sub
  have hθ₂_U : θ₂ ∈ U := hI_sub_U hθ₂_I
  have hP_eval : P.eval (φ θ₂) = trigVec v θ₂ α₀ := by
    simp only [P, trigVec_apply, Polynomial.eval_finsetSum, Polynomial.eval_monomial, φ,
      ← Complex.exp_nat_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring_nf
  have htrig_ne : trigVec v θ₂ ≠ 0 := fun h0 ↦ hz_not_root <| by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
      hP_eval, h0, Pi.zero_apply]
  let q : ℝ → ℝ := fun θ ↦ (star (trigVec v θ) ⬝ᵥ (f θ *ᵥ trigVec v θ)).re
  have htv : Continuous (trigVec v) := continuous_pi fun α ↦ by simp only [trigVec_apply]; fun_prop
  have hmul : Continuous fun θ ↦ f θ *ᵥ trigVec v θ := continuous_pi fun α ↦ by
    simp only [mulVec, dotProduct]; exact continuous_finsetSum _ fun β _ ↦
      (((continuous_apply β).comp ((continuous_apply α).comp hf)).mul
        ((continuous_apply β).comp htv))
  have hq_cont : Continuous q := Complex.continuous_re.comp (continuous_finsetSum _ fun α _ ↦
    ((continuous_star.comp ((continuous_apply α).comp htv)).mul ((continuous_apply α).comp hmul)))
  have hq_eq : ∀ θ : ℝ, star (trigVec v θ) ⬝ᵥ (f θ *ᵥ trigVec v θ) = (q θ : ℂ) := fun θ ↦
    Complex.ext rfl (by simpa only [RCLike.im_to_complex, Complex.ofReal_im] using
      (RCLike.nonneg_iff.mp ((hpsd θ).dotProduct_mulVec_nonneg (trigVec v θ))).2)
  have hint_pos : 0 < ∫ θ in (-Real.pi)..Real.pi, q θ :=
    intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hq_cont.continuousOn
      (fun θ _ ↦ (hpsd θ).re_dotProduct_nonneg (trigVec v θ))
      ⟨θ₂, Set.Ioo_subset_Icc_self hθ₂_U.1, hθ₂_U.2 (trigVec v θ₂) htrig_ne⟩
  rw [dotProduct_blockToeplitz_mulVec n hf_int v,
    intervalIntegral.integral_congr fun θ _ ↦ hq_eq θ, intervalIntegral.integral_ofReal,
    show ((2 * Real.pi)⁻¹ : ℂ) * ↑(∫ θ in (-Real.pi)..Real.pi, q θ) =
      (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, q θ : ℝ) : ℂ) by push_cast; rfl]
  exact RCLike.pos_iff.mpr ⟨mul_pos (by positivity) hint_pos, by simp⟩

private lemma star_dotProduct_self_re {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : ι, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma posSemidef_smul_one_sub_of_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {M : ℝ} (hnorm : ‖A‖ ≤ M) :
    ((M : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  have hH : ((M : ℂ) • (1 : Matrix ι ι ℂ) - A).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_one, hA.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  let xE : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have h1 : ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ ‖xE‖ * ‖WithLp.toLp 2 (A *ᵥ x)‖ := by
    rw [show star x ⬝ᵥ (A *ᵥ x) = @inner ℂ (EuclideanSpace ℂ ι) _ xE (WithLp.toLp 2 (A *ᵥ x)) by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, xE]; exact dotProduct_comm _ _]
    exact norm_inner_le_norm _ _
  have h2 : ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ M * ‖xE‖ :=
    (A.l2_opNorm_mulVec xE).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg xE))
  have hbound : (star x ⬝ᵥ (A *ᵥ x)).re ≤ M * ‖xE‖ ^ 2 := (Complex.re_le_norm _).trans
    ((h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg xE))).trans_eq (by ring))
  have hnorm_sq : (star x ⬝ᵥ x).re = ‖xE‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, star_dotProduct_self_re]
  rw [RCLike.nonneg_iff]
  refine ⟨?_, Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm x x)⟩
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hnorm_sq, RCLike.re_to_complex]; linarith

/-- Spectral norm bound `‖blockToeplitz n f‖ ≤ M` for a pointwise PSD interval-integrable symbol
satisfying `‖f θ‖ ≤ M` (`0 ≤ M`). -/
theorem opNorm_blockToeplitz_le (n : ℕ) {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hf : ∀ α β, IntervalIntegrable (fun θ ↦ f θ α β) MeasureTheory.volume (-Real.pi) Real.pi)
    (hpsd : ∀ θ, (f θ).PosSemidef) (hnorm : ∀ θ, ‖f θ‖ ≤ M) (hM : 0 ≤ M) :
    ‖blockToeplitz n f‖ ≤ M := by
  have hT_psd : (blockToeplitz n f).PosSemidef := posSemidef_blockToeplitz n hf hpsd
  let cOne : ℝ → Matrix (Fin d) (Fin d) ℂ := fun _ ↦ 1
  let g : ℝ → Matrix (Fin d) (Fin d) ℂ := (M : ℂ) • cOne + (-1 : ℂ) • f
  have hg_int : ∀ α β,
      IntervalIntegrable (fun θ ↦ g θ α β) MeasureTheory.volume (-Real.pi) Real.pi := fun α β ↦ by
    dsimp only [g, cOne, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; exact intervalIntegrable_const.add ((hf α β).const_mul _)
  have hg_psd : ∀ θ, (g θ).PosSemidef := fun θ ↦ by
    simpa only [g, cOne, Pi.add_apply, Pi.smul_apply, neg_one_smul, ← sub_eq_add_neg,
      Pi.sub_apply] using posSemidef_smul_one_sub_of_opNorm_le (hpsd θ).isHermitian (hnorm θ)
  have hBT_one : blockToeplitz n cOne = 1 := by
    have h1 : cOne = fun θ : ℝ ↦ ∑ k ∈ ({0} : Finset ℤ),
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      funext θ; simp [cOne]
    rw [h1, blockToeplitz_trigPoly]; ext ⟨r, α⟩ ⟨s, β⟩
    rw [sum_shiftMatrix_kronecker_apply]; simp only [Finset.mem_singleton, sub_eq_zero,
      Nat.cast_inj, Fin.val_inj, Matrix.one_apply, Prod.mk.injEq]
    by_cases hrs : r = s <;> simp [hrs, Matrix.one_apply]
  have hBT_g : blockToeplitz n g = (M : ℂ) • 1 - blockToeplitz n f := by
    ext ⟨r, α⟩ ⟨s, β⟩
    have hc := congr_fun₂ (symbolFourierCoeff_add (f := (M : ℂ) • cOne) (g := (-1 : ℂ) • f)
      (fun _ _ ↦ by
        dsimp only [cOne, Pi.smul_apply, Matrix.smul_apply]; exact intervalIntegrable_const)
      (fun α' β' ↦ (hf α' β').const_mul _) ((r.val : ℤ) - (s.val : ℤ))) α β
    rw [symbolFourierCoeff_smul, symbolFourierCoeff_smul] at hc
    simp only [blockToeplitz_apply, Matrix.sub_apply, Matrix.smul_apply, ← hBT_one,
      show g = (M : ℂ) • cOne + (-1 : ℂ) • f from rfl, hc, Matrix.add_apply, smul_eq_mul]; ring
  have hdiff_psd : ((M : ℂ) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ) -
      blockToeplitz n f).PosSemidef := hBT_g ▸ posSemidef_blockToeplitz n hg_int hg_psd
  rw [hT_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun p ↦ ?_
  rw [Real.norm_of_nonneg (hT_psd.eigenvalues_nonneg p)]
  let uE := hT_psd.isHermitian.eigenvectorBasis p
  let u : Fin n × Fin d → ℂ := uE.ofLp
  have hu_eig : blockToeplitz n f *ᵥ u = (hT_psd.isHermitian.eigenvalues p : ℂ) • u :=
    hT_psd.isHermitian.mulVec_eigenvectorBasis p
  have hu_dot_re : (star u ⬝ᵥ u).re = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq uE
    rw [hT_psd.isHermitian.eigenvectorBasis.norm_eq_one p, one_pow] at h1
    rw [star_dotProduct_self_re]; exact h1.symm
  have hu_dot : star u ⬝ᵥ u = 1 := Complex.ext hu_dot_re (by
    simpa only [one_mulVec, Complex.one_im] using Complex.conj_eq_iff_im.mp
      ((isHermitian_one (α := ℂ) (n := Fin n × Fin d)).star_dotProduct_mulVec_comm u u))
  have hle := hdiff_psd.re_dotProduct_nonneg u
  rw [sub_mulVec, smul_mulVec, one_mulVec, hu_eig, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, hu_dot, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hle
  simp only [RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re] at hle; linarith

end BlockToeplitz

end Papers.arxiv_2101_06434
