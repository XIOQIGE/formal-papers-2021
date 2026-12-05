module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Moczurad, Piotr Zgliczyński,
   "Central configurations on the plane with $N$ heavy and $k$ light bodies", arXiv:2109.09110
   (v1), https://arxiv.org/abs/2109.09110, DOI: https://doi.org/10.1016/j.cnsns.2022.106533.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2109_09110.AnisotropicBounds

/-!
# Analytical Collinear and Isosceles-Triangle Solutions in the Anisotropic Plane

This module formalizes the classification of collinear central configurations in the anisotropic
plane for $a \ne b$, the complete $k = 2$ classification, and the equal-mass $k = 3$ isosceles
triangle central configurations (existence, uniqueness, $b / a = 5 / 12$ Euler degeneration, and
four-orientation regime $5 / 12 < b / a < 12 / 5$) under standard Lean axioms, corresponding to
Sections 6.1–6.3 and Appendices A.4–A.5 of Moczurad and Zgliczyński (`arXiv:2109.09110v1`).

## Main declarations

- `consecDiff`, `collinearDiffMatrix`, `collinearDiffMatrix_mulVec_consecDiff_x`,
  `collinearDiffMatrix_mulVec_consecDiff_y`, `collinearDiffMatrix_fin_three_entries`,
  `counterexample_collinearDiffMatrix_sub_one_fin_three`.
- `axis_parallel_of_isAnisotropicCC_collinear`, `coord_eq_zero_of_isAnisotropicCC_collinear`,
  `collinearAnisotropicEquiv`, `card_collinear_isAnisotropicCC`,
  `counterexample_collinear_zero_one`, `counterexample_collinear_isotropic_one_one`.
- `collinear_range_fin_two`, `coord_eq_zero_of_isAnisotropicCC_fin_two`,
  `twoBodyAnisotropicEquiv`, `card_isAnisotropicCC_fin_two`.
- `isoscelesSide`, `isoscelesBase`, `isoscelesTriangleY`, `isoscelesTriangleX`,
  `isoscelesTriangleConfig`, `isAnisotropicCC_isoscelesTriangleConfig`, `isoscelesTriangle_main`,
  `eq_isoscelesTriangle_of_isAnisotropicCC`, `not_isAnisotropicCC_isoscelesAnsatz_of_le`,
  `isAnisotropicCC_isoscelesTriangleConfig_threshold`, `fourIsoscelesTriangles`,
  `fourIsoscelesTriangles_theorem`.

## Source correspondence

- ``, ``, ``,
  `` (Section 6.1, Appendix A.4): `consecDiff`–`card_collinear_isAnisotropicCC`.
- Section 6.2 ($k = 2$): `collinear_range_fin_two`–`card_isAnisotropicCC_fin_two`.
- ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``, ``, ``,
  `` (Section 6.3, Appendix A.5): `isoscelesSide`–`fourIsoscelesTriangles_theorem`.

## Formalization Notes

- Section 6.1 (``, line 1429 of `arXiv:2109.09110v1`): confinement
  to $x_i = 0$ or $y_i = 0$ requires $a \ne 0$ and $b \ne 0$ alongside $a \ne b$
  (`counterexample_collinear_zero_one` vs. `coord_eq_zero_of_isAnisotropicCC_collinear`).
- Appendix A.4 (line 2296 of `arXiv:2109.09110v1`): the display for $A_{ij}$ has an extraneous
  $-\delta_{ij}$ term absent from lines 2311–2314
  (`counterexample_collinearDiffMatrix_sub_one_fin_three` vs.
  `collinearDiffMatrix_fin_three_entries`).
-/

public section

namespace Papers.arxiv_2109_09110

open Dynamics
open scoped Matrix

/-! ### Consecutive-difference matrix formulation for collinearity -/

section CollinearDiffMatrix

variable {k : ℕ}

/-- Consecutive coordinate differences $(\Delta u)_i = u_i - u_{i+1}$ of a $(k+1)$-tuple. -/
def consecDiff (u : Fin (k + 1) → ℝ) : Fin k → ℝ := fun i ↦ u i.castSucc - u i.succ
lemma consecDiff_def (u : Fin (k + 1) → ℝ) :
    consecDiff u = fun i ↦ u i.castSucc - u i.succ := by rfl

@[simp, grind =]
lemma consecDiff_apply (u : Fin (k + 1) → ℝ) (i : Fin k) :
    consecDiff u i = u i.castSucc - u i.succ := by rfl

private lemma sub_zero_eq_sum_consecDiff (u : Fin (k + 1) → ℝ) (t : Fin (k + 1)) :
    u 0 - u t = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.castSucc < t), consecDiff u j := by
  induction t using Fin.induction with
  | zero => simp
  | succ r ih =>
    rw [show Finset.univ.filter (fun j : Fin k ↦ j.castSucc < r.succ) =
      insert r (Finset.univ.filter (fun j : Fin k ↦ j.castSucc < r.castSucc)) by
        ext j; simp [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff, le_iff_eq_or_lt],
      Finset.sum_insert (by simp), ← ih, consecDiff_apply]; ring

private noncomputable def forceRowCoeff (μ : Fin (k + 1) → ℝ)
    (p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (s : Fin (k + 1)) (j : Fin k) : ℝ :=
  if j.castSucc < s then -∑ t ∈ Finset.Iic j.castSucc, μ t / ‖p s - p t‖ ^ 3
  else ∑ t ∈ Finset.Ioi j.castSucc, μ t / ‖p s - p t‖ ^ 3

private lemma sum_forceRowCoeff_mul_consecDiff (μ : Fin (k + 1) → ℝ)
    (p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (u : Fin (k + 1) → ℝ) (s : Fin (k + 1)) :
    ∑ j : Fin k, forceRowCoeff μ p s j * consecDiff u j =
      ∑ t ∈ Finset.univ.erase s, μ t * (u s - u t) / ‖p s - p t‖ ^ 3 := by
  have herase : (∑ t ∈ Finset.univ.erase s, μ t * (u s - u t) / ‖p s - p t‖ ^ 3) =
      ∑ t : Fin (k + 1), (μ t / ‖p s - p t‖ ^ 3) * (u s - u t) := by
    rw [← Finset.add_sum_erase _ (fun t ↦ (μ t / ‖p s - p t‖ ^ 3) * (u s - u t))
      (Finset.mem_univ s)]; simp only [sub_self, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff : ∀ t : Fin (k + 1), u s - u t = ∑ j : Fin k,
      ((if j.castSucc < t then (1 : ℝ) else 0) - if j.castSucc < s then 1 else 0) *
        consecDiff u j := fun t ↦ by
    have hs := sub_zero_eq_sum_consecDiff u s; have ht := sub_zero_eq_sum_consecDiff u t
    rw [Finset.sum_filter] at hs ht
    rw [show u s - u t = (u 0 - u t) - (u 0 - u s) by ring, ht, hs, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [herase]; simp_rw [hdiff, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]; congr 1; dsimp only [forceRowCoeff]; split_ifs with hjs
  · rw [show Finset.Iic j.castSucc = Finset.univ.filter (· ≤ j.castSucc) by ext; simp,
      Finset.sum_filter, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hjt : j.castSucc < t
    · simp [hjt, not_le_of_gt hjt]
    · simp [hjt, le_of_not_gt hjt]
  · rw [show Finset.Ioi j.castSucc = Finset.univ.filter (j.castSucc < ·) by ext; simp,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ ↦ by by_cases hjt : j.castSucc < t <;> simp [hjt]

/-- Pairwise force-difference matrix $A \in \mathbb{R}^{k \times k}$ associated with $p$. -/
noncomputable def collinearDiffMatrix (μ : Fin (k + 1) → ℝ)
    (p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    -(if j < i then ∑ t ∈ Finset.Iic j.castSucc, μ t / ‖p i.castSucc - p t‖ ^ 3 else 0) +
    (if i ≤ j then ∑ t ∈ Finset.Ioi j.castSucc, μ t / ‖p i.castSucc - p t‖ ^ 3 else 0) +
    (if j ≤ i then ∑ t ∈ Finset.Iic j.castSucc, μ t / ‖p i.succ - p t‖ ^ 3 else 0) -
    (if i < j then ∑ t ∈ Finset.Ioi j.castSucc, μ t / ‖p i.succ - p t‖ ^ 3 else 0)

@[simp, grind =]
lemma collinearDiffMatrix_apply (μ : Fin (k + 1) → ℝ)
    (p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (i j : Fin k) :
    collinearDiffMatrix μ p i j =
      -(if j < i then ∑ t ∈ Finset.Iic j.castSucc, μ t / ‖p i.castSucc - p t‖ ^ 3 else 0) +
      (if i ≤ j then ∑ t ∈ Finset.Ioi j.castSucc, μ t / ‖p i.castSucc - p t‖ ^ 3 else 0) +
      (if j ≤ i then ∑ t ∈ Finset.Iic j.castSucc, μ t / ‖p i.succ - p t‖ ^ 3 else 0) -
      (if i < j then ∑ t ∈ Finset.Ioi j.castSucc, μ t / ‖p i.succ - p t‖ ^ 3 else 0) := by rfl

private lemma collinearDiffMatrix_eq_sub_forceRowCoeff (μ : Fin (k + 1) → ℝ)
    (p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (i j : Fin k) :
    collinearDiffMatrix μ p i j = forceRowCoeff μ p i.castSucc j - forceRowCoeff μ p i.succ j := by
  rw [collinearDiffMatrix_apply]; dsimp only [forceRowCoeff]
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff]
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · simp [hlt, hlt.le, not_le_of_gt hlt, not_lt_of_gt hlt]
  · simp
  · simp [hgt, hgt.le, not_lt_of_gt hgt, not_le_of_gt hgt]

/-- Algebraic force-difference identity for `collinearDiffMatrix μ p *ᵥ consecDiff u`. -/
theorem collinearDiffMatrix_mulVec_consecDiff (μ : Fin (k + 1) → ℝ)
    (p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (u : Fin (k + 1) → ℝ) (i : Fin k) :
    (collinearDiffMatrix μ p *ᵥ consecDiff u) i =
      (∑ t ∈ Finset.univ.erase i.castSucc, μ t * (u i.castSucc - u t) / ‖p i.castSucc - p t‖ ^ 3) -
        ∑ t ∈ Finset.univ.erase i.succ, μ t * (u i.succ - u t) / ‖p i.succ - p t‖ ^ 3 := by
  rw [Matrix.mulVec, dotProduct]; simp_rw [collinearDiffMatrix_eq_sub_forceRowCoeff, sub_mul]
  rw [Finset.sum_sub_distrib, sum_forceRowCoeff_mul_consecDiff, sum_forceRowCoeff_mul_consecDiff]

/-- **First-coordinate eigenvector equation**: $A \Delta x = a \Delta x$. -/
theorem collinearDiffMatrix_mulVec_consecDiff_x {μ : Fin (k + 1) → ℝ} (hμ : ∀ t, 0 < μ t)
    {a b : ℝ} {p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    collinearDiffMatrix μ p *ᵥ consecDiff (fun t ↦ p t 0) = a • consecDiff (fun t ↦ p t 0) := by
  ext i; rw [collinearDiffMatrix_mulVec_consecDiff, ← hp.x_eq_of_pos hμ i.castSucc,
    ← hp.x_eq_of_pos hμ i.succ, Pi.smul_apply, consecDiff_apply, smul_eq_mul, mul_sub]

/-- **Second-coordinate eigenvector equation**: $A \Delta y = b \Delta y$. -/
theorem collinearDiffMatrix_mulVec_consecDiff_y {μ : Fin (k + 1) → ℝ} (hμ : ∀ t, 0 < μ t)
    {a b : ℝ} {p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    collinearDiffMatrix μ p *ᵥ consecDiff (fun t ↦ p t 1) = b • consecDiff (fun t ↦ p t 1) := by
  ext i; rw [collinearDiffMatrix_mulVec_consecDiff, ← hp.y_eq_of_pos hμ i.castSucc,
    ← hp.y_eq_of_pos hμ i.succ, Pi.smul_apply, consecDiff_apply, smul_eq_mul, mul_sub]

/-- Explicit $2 \times 2$ entries of `collinearDiffMatrix` for three bodies ($k + 1 = 3$). -/
theorem collinearDiffMatrix_fin_three_entries (μ : Fin 3 → ℝ)
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    collinearDiffMatrix μ p 0 0 = (μ 0 + μ 1) / ‖p 0 - p 1‖ ^ 3 + μ 2 / ‖p 0 - p 2‖ ^ 3 ∧
      collinearDiffMatrix μ p 0 1 = μ 2 * (1 / ‖p 0 - p 2‖ ^ 3 - 1 / ‖p 1 - p 2‖ ^ 3) ∧
      collinearDiffMatrix μ p 1 0 = μ 0 * (1 / ‖p 0 - p 2‖ ^ 3 - 1 / ‖p 0 - p 1‖ ^ 3) ∧
      collinearDiffMatrix μ p 1 1 = (μ 1 + μ 2) / ‖p 1 - p 2‖ ^ 3 + μ 0 / ‖p 0 - p 2‖ ^ 3 := by
  have hI : Finset.Ioi ((0 : Fin 2).castSucc) = ({1, 2} : Finset (Fin 3)) ∧
      Finset.Iic ((0 : Fin 2).castSucc) = {0} ∧ Finset.Ioi ((1 : Fin 2).castSucc) = {2} ∧
      Finset.Iic ((1 : Fin 2).castSucc) = {0, 1} := by decide
  have h01 : (0 : Fin 2) < 1 ∧ (0 : Fin 2) ≤ 1 ∧ ¬ (1 : Fin 2) < 0 ∧ ¬ (1 : Fin 2) ≤ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [collinearDiffMatrix_apply, lt_irrefl, le_refl, h01.1,
    h01.2.1, h01.2.2.1, h01.2.2.2, ↓reduceIte, neg_zero, zero_add, add_zero, sub_zero, hI.1,
    hI.2.1, hI.2.2.1, hI.2.2.2, Finset.sum_singleton]
  · rw [Finset.sum_pair (by decide)]
    change μ 1 / ‖p 0 - p 1‖ ^ 3 + μ 2 / ‖p 0 - p 2‖ ^ 3 + μ 0 / ‖p 1 - p 0‖ ^ 3 = _
    rw [norm_sub_rev (p 1) (p 0)]; ring
  · change μ 2 / ‖p 0 - p 2‖ ^ 3 - μ 2 / ‖p 1 - p 2‖ ^ 3 = _; ring
  · change -(μ 0 / ‖p 1 - p 0‖ ^ 3) + μ 0 / ‖p 2 - p 0‖ ^ 3 = _
    rw [norm_sub_rev (p 1) (p 0), norm_sub_rev (p 2) (p 0)]; ring
  · rw [Finset.sum_pair (by decide)]
    change μ 2 / ‖p 1 - p 2‖ ^ 3 + (μ 0 / ‖p 2 - p 0‖ ^ 3 + μ 1 / ‖p 2 - p 1‖ ^ 3) = _
    rw [norm_sub_rev (p 2) (p 0), norm_sub_rev (p 2) (p 1)]; ring

/-- Subtracting the identity matrix (`-\delta_{ij}`) from `collinearDiffMatrix` on the equal-mass
three-body $x$-axis Moulton central configuration violates both the $(0, 0)$ entry of the $k = 3$
difference matrix and the eigenvector equation $(A - I)\Delta x = a \Delta x$. -/
theorem counterexample_collinearDiffMatrix_sub_one_fin_three :
    let μ : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let x : Fin 3 → ℝ := moultonConfig μ 1
    let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := xAxisEmbed ∘ x
    IsAnisotropicCC μ 1 1 p ∧
      (collinearDiffMatrix μ p - 1) 0 0 ≠ (μ 0 + μ 1) / ‖p 0 - p 1‖ ^ 3 + μ 2 / ‖p 0 - p 2‖ ^ 3 ∧
      (collinearDiffMatrix μ p - 1) *ᵥ consecDiff (fun t ↦ p t 0) ≠
        (1 : ℝ) • consecDiff (fun t ↦ p t 0) := by
  intro μ x p
  have hμ : ∀ t : Fin 3, 0 < μ t := fun _ ↦ by norm_num [μ]
  have hp : IsAnisotropicCC μ 1 1 p := (isAnisotropicCC_xAxisEmbed_iff hμ zero_lt_one 1).mpr
    ⟨barycenter_moultonConfig μ 1,
      isCentralConfigWith_moultonConfig (by decide) hμ zero_lt_one⟩
  refine ⟨hp, ?_, fun heq ↦ ?_⟩
  · rw [← (collinearDiffMatrix_fin_three_entries μ p).1, Matrix.sub_apply, Matrix.one_apply_eq]
    linarith
  · have hA := collinearDiffMatrix_mulVec_consecDiff_x hμ hp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hA, one_smul, sub_self] at heq
    have h0 : 0 = x 0 - x 1 := by simpa [p] using congr_arg (fun v : Fin 2 → ℝ ↦ v 0) heq
    have hlt : x 0 < x 1 := strictMono_moultonConfig (by decide) hμ zero_lt_one (by decide)
    linarith

end CollinearDiffMatrix

/-! ### Collinear anisotropic central configurations and boundary benchmarks -/

section CollinearClassification

variable {k : ℕ}

/-- Any planar configuration with constant first or second coordinate is collinear. -/
theorem collinear_of_forall_coord_eq {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (h : (∀ i j : Fin k, p i 0 = p j 0) ∨ (∀ i j : Fin k, p i 1 = p j 1)) :
    Collinear ℝ (Set.range p) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · convert collinear_empty ℝ (EuclideanSpace ℝ (Fin 2)); ext x; simp
  · let i₀ : Fin k := ⟨0, hk⟩; rw [collinear_iff_of_mem (Set.mem_range_self i₀)]
    rcases h with hx | hy
    · refine ⟨planarVec 0 1, ?_⟩; rintro _ ⟨i, rfl⟩; refine ⟨p i 1 - p i₀ 1, ?_⟩
      ext c; change p i c = ((p i 1 - p i₀ 1) • planarVec 0 1 + p i₀) c
      fin_cases c <;> simp [hx i i₀]
    · refine ⟨planarVec 1 0, ?_⟩; rintro _ ⟨i, rfl⟩; refine ⟨p i 0 - p i₀ 0, ?_⟩
      ext c; change p i c = ((p i 0 - p i₀ 0) • planarVec 1 0 + p i₀) c
      fin_cases c <;> simp [hy i i₀]

/-- **Unconditional axis-parallel collinearity theorem**: for positive masses $\mu$ and $a \ne b$,
every collinear solution of `IsAnisotropicCC μ a b p` lies on a vertical line with $a x_i = 0$ or
on a horizontal line with $b y_i = 0$. -/
theorem axis_parallel_of_isAnisotropicCC_collinear {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (hab : a ≠ b) {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsAnisotropicCC μ a b p) (hcol : Collinear ℝ (Set.range p)) :
    (∀ i : Fin k, a * p i 0 = 0 ∧ ∀ j : Fin k, p i 0 = p j 0) ∨
      (∀ i : Fin k, b * p i 1 = 0 ∧ ∀ j : Fin k, p i 1 = p j 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl fun i ↦ Fin.elim0 i
  · let i₀ : Fin k := ⟨0, hk⟩
    rw [collinear_iff_of_mem (Set.mem_range_self i₀)] at hcol; obtain ⟨v, hv⟩ := hcol
    choose r hr using fun i : Fin k ↦ show ∃ r : ℝ, p i = r • v + p i₀ by
      simpa [vadd_eq_add] using hv (p i) (Set.mem_range_self i)
    have hsub : ∀ (c : Fin 2) (i j : Fin k), p i c - p j c = (r i - r j) * v c := fun c i j ↦ by
      have hi := congr_arg (· c) (hr i); have hj := congr_arg (· c) (hr j)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi hj; linarith
    let S : Fin k → ℝ := fun i ↦ ∑ j ∈ Finset.univ.erase i, μ j * (r i - r j) / ‖p i - p j‖ ^ 3
    have hxS : ∀ i, a * p i 0 = S i * v 0 := fun i ↦ by
      rw [hp.x_eq_of_pos hμ i]; dsimp only [S]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsub 0 i j]; ring
    have hyS : ∀ i, b * p i 1 = S i * v 1 := fun i ↦ by
      rw [hp.y_eq_of_pos hμ i]; dsimp only [S]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsub 1 i j]; ring
    by_cases hv0 : v 0 = 0
    · exact Or.inl fun i ↦ ⟨by rw [hxS i, hv0, mul_zero],
        fun j ↦ sub_eq_zero.mp (by rw [hsub 0 i j, hv0, mul_zero])⟩
    · by_cases hv1 : v 1 = 0
      · exact Or.inr fun i ↦ ⟨by rw [hyS i, hv1, mul_zero],
          fun j ↦ sub_eq_zero.mp (by rw [hsub 1 i j, hv1, mul_zero])⟩
      · have hr_eq : ∀ i : Fin k, r i = r i₀ := fun i ↦ by
          have h1 : a * (r i - r i₀) * v 0 = (S i - S i₀) * v 0 := by
            linear_combination hxS i - hxS i₀ - a * hsub 0 i i₀
          have h2 : b * (r i - r i₀) * v 1 = (S i - S i₀) * v 1 := by
            linear_combination hyS i - hyS i₀ - b * hsub 1 i i₀
          have hab_r : (a - b) * (r i - r i₀) = 0 := by
            linear_combination (mul_right_cancel₀ hv0 h1).trans (mul_right_cancel₀ hv1 h2).symm
          exact sub_eq_zero.mp ((mul_eq_zero.mp hab_r).resolve_left (sub_ne_zero.mpr hab))
        exact Or.inl fun i ↦ ⟨by
          rw [hxS i]; convert zero_mul (v 0); exact Finset.sum_eq_zero fun j _ ↦ by
            rw [hr_eq i, hr_eq j, sub_self, mul_zero, zero_div],
          fun j ↦ by rw [hr i, hr j, hr_eq i, hr_eq j]⟩

theorem coord_const_of_isAnisotropicCC_collinear {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (hab : a ≠ b) {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsAnisotropicCC μ a b p) (hcol : Collinear ℝ (Set.range p)) :
    (∀ i j : Fin k, p i 0 = p j 0) ∨ (∀ i j : Fin k, p i 1 = p j 1) :=
  (axis_parallel_of_isAnisotropicCC_collinear hμ hab hp hcol).imp
    (fun h i j ↦ (h i).2 j) (fun h i j ↦ (h i).2 j)

/-- **Coordinate-axis theorem for collinear anisotropic central configurations**: when $a \ne 0$,
$b \ne 0$, $a \ne b$, and $\mu_i > 0$, every collinear solution lies on a coordinate axis. -/
theorem coord_eq_zero_of_isAnisotropicCC_collinear {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsAnisotropicCC μ a b p) (hcol : Collinear ℝ (Set.range p)) :
    (∀ i : Fin k, p i 0 = 0) ∨ (∀ i : Fin k, p i 1 = 0) :=
  (axis_parallel_of_isAnisotropicCC_collinear hμ hab hp hcol).imp
    (fun h i ↦ (mul_eq_zero.mp (h i).1).resolve_left ha)
    (fun h i ↦ (mul_eq_zero.mp (h i).1).resolve_left hb)

theorem coord_eq_zero_of_isAnisotropicCC_collinear_pos {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsAnisotropicCC μ a b p) (hcol : Collinear ℝ (Set.range p)) :
    (∀ i : Fin k, p i 0 = 0) ∨ (∀ i : Fin k, p i 1 = 0) :=
  coord_eq_zero_of_isAnisotropicCC_collinear hμ ha.ne' hb.ne' hab hp hcol

private lemma not_both_axes_of_isCollisionFree (hk : 2 ≤ k)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hcf : IsCollisionFree p)
    (hx : ∀ i : Fin k, p i 0 = 0) (hy : ∀ i : Fin k, p i 1 = 0) : False := by
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have hv := congr_arg Fin.val h; simp [i₀, i₁] at hv
  have hp0 : ∀ i : Fin k, p i = 0 := fun i ↦ by
    rw [← planarVec_eta (p i), hx i, hy i, planarVec_zero]
  exact hcf.ne hne (by rw [hp0 i₀, hp0 i₁])

/-- **Collinear Moulton equivalence for $0 < a$, $0 < b$, $a \ne b$** ($k \ge 2$). -/
noncomputable def collinearAnisotropicEquiv (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (Equiv.Perm (Fin k) ⊕ Equiv.Perm (Fin k)) ≃
      { p : Fin k → EuclideanSpace ℝ (Fin 2) //
          IsAnisotropicCC μ a b p ∧ Collinear ℝ (Set.range p) } := by
  classical
  let eX := xAxisAnisotropicEquiv hk hμ ha b; let eY := yAxisAnisotropicEquiv hk hμ a hb
  refine
    { toFun := fun s ↦ match s with
        | Sum.inl σ => ⟨(eX σ).1, (eX σ).2.2, collinear_of_forall_coord_eq
            (Or.inr fun i j ↦ by rw [(eX σ).2.1 i, (eX σ).2.1 j])⟩
        | Sum.inr σ => ⟨(eY σ).1, (eY σ).2.2, collinear_of_forall_coord_eq
            (Or.inl fun i j ↦ by rw [(eY σ).2.1 i, (eY σ).2.1 j])⟩
      invFun := fun p ↦ if hy : ∀ i : Fin k, p.1 i 1 = 0 then Sum.inl (eX.symm ⟨p.1, hy, p.2.1⟩)
        else Sum.inr (eY.symm ⟨p.1, (coord_eq_zero_of_isAnisotropicCC_collinear_pos hμ ha hb hab
          p.2.1 p.2.2).resolve_right hy, p.2.1⟩)
      left_inv := ?_, right_inv := ?_ }
  · rintro (σ | σ) <;> dsimp only <;> split_ifs with h
    · exact congr_arg Sum.inl (eX.symm_apply_apply σ)
    · exact absurd (eX σ).2.1 h
    · exact absurd h (not_both_axes_of_isCollisionFree hk (eY σ).2.2.isCollisionFree (eY σ).2.1)
    · exact congr_arg Sum.inr (eY.symm_apply_apply σ)
  · rintro ⟨p, hp, hcol⟩; dsimp only; split_ifs with hy <;> dsimp only <;> refine Subtype.ext ?_ <;>
      simp only [Equiv.apply_symm_apply]

theorem finite_collinear_isAnisotropicCC (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    { p : Fin k → EuclideanSpace ℝ (Fin 2) |
      IsAnisotropicCC μ a b p ∧ Collinear ℝ (Set.range p) }.Finite := by
  have := Finite.of_equiv _ (collinearAnisotropicEquiv hk hμ ha hb hab); exact Set.toFinite _

/-- **Exact $2 \cdot k!$ count of collinear solutions** for $k \ge 2$, $0 < a$, $0 < b$, $a \ne b$.
-/
theorem card_collinear_isAnisotropicCC (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Nat.card { p : Fin k → EuclideanSpace ℝ (Fin 2) |
      IsAnisotropicCC μ a b p ∧ Collinear ℝ (Set.range p) } = 2 * k.factorial :=
  (Nat.card_congr (collinearAnisotropicEquiv hk hμ ha hb hab)).symm.trans <| by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_perm, Fintype.card_fin, two_mul]

theorem collinear_verticalTranslatedTriple (c : ℝ) :
    Collinear ℝ (Set.range (verticalTranslatedTriple c)) :=
  collinear_of_forall_coord_eq (Or.inl fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)

/-- **Boundary counterexample at $a = 0, b = 1$**: `verticalTranslatedTriple 1` is a collinear
anisotropic central configuration with $0 \ne 1$ not contained in either coordinate axis. -/
theorem counterexample_collinear_zero_one :
    IsAnisotropicCC (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 0 1 (verticalTranslatedTriple 1) ∧
      (0 : ℝ) ≠ 1 ∧ Collinear ℝ (Set.range (verticalTranslatedTriple 1)) ∧
      ¬ ((∀ i : Fin 3, verticalTranslatedTriple 1 i 0 = 0) ∨
          (∀ i : Fin 3, verticalTranslatedTriple 1 i 1 = 0)) := by
  refine ⟨isAnisotropicCC_verticalTranslatedTriple 1, by norm_num,
    collinear_verticalTranslatedTriple 1, ?_⟩
  rintro (hx | hy)
  · have h0 := hx 0; simp at h0
  · have h2 := hy 2; simp only [verticalTranslatedTriple_two, planarVec_apply_one] at h2
    exact (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 5 / 12) ((1 : ℝ) / 3)).ne' h2

end CollinearClassification

/-! ### Complete classification for $k = 2$ and isotropic benchmark -/

section TwoBodyAnisotropic

/-- Every planar two-body configuration `p : Fin 2 → EuclideanSpace ℝ (Fin 2)` is collinear. -/
theorem collinear_range_fin_two (p : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ (Set.range p) :=
  Collinear.subset (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp) (collinear_pair ℝ (p 0) (p 1))

/-- **Isotropic negative benchmark at $a = b = 1$**: rotating `twoBodyPrimaryConfig` by $\pi / 4$
yields a collinear anisotropic central configuration at $a = b = 1$ off both coordinate axes. -/
theorem counterexample_collinear_isotropic_one_one :
    IsAnisotropicCC twoBodyEqualMass 1 1
        (fun i ↦ planarRot (Real.pi / 4) (twoBodyPrimaryConfig i)) ∧
      Collinear ℝ (Set.range fun i ↦ planarRot (Real.pi / 4) (twoBodyPrimaryConfig i)) ∧
      ¬ ((∀ i : Fin 2, (planarRot (Real.pi / 4) (twoBodyPrimaryConfig i)) 0 = 0) ∨
          (∀ i : Fin 2, (planarRot (Real.pi / 4) (twoBodyPrimaryConfig i)) 1 = 0)) := by
  refine ⟨(isAnisotropicCC_one_one_iff twoBodyEqualMass_pos).mpr
    ((isNormalizedCC_planarRot_iff _).mpr isNormalizedCC_twoBodyPrimaryConfig),
    collinear_range_fin_two _, ?_⟩
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  rintro (hx | hy) <;> have h1 := ‹∀ i : Fin 2, _› 1 <;>
    simp only [twoBodyPrimaryConfig_one, planarRot_apply_zero, planarRot_apply_one,
      planarVec_apply_zero, planarVec_apply_one, mul_zero, sub_zero, add_zero] at h1 <;> linarith

/-- **Two-body coordinate-axis confinement** ($a \ne 0$, $b \ne 0$, $a \ne b$). -/
theorem coord_eq_zero_of_isAnisotropicCC_fin_two {μ : Fin 2 → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    {p : Fin 2 → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    Collinear ℝ (Set.range p) ∧ ((∀ i : Fin 2, p i 0 = 0) ∨ (∀ i : Fin 2, p i 1 = 0)) :=
  ⟨collinear_range_fin_two p,
    coord_eq_zero_of_isAnisotropicCC_collinear hμ ha hb hab hp (collinear_range_fin_two p)⟩

/-- **Complete two-body bijection for $0 < a$, $0 < b$, $a \ne b$**. -/
noncomputable def twoBodyAnisotropicEquiv {μ : Fin 2 → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (Equiv.Perm (Fin 2) ⊕ Equiv.Perm (Fin 2)) ≃
      { p : Fin 2 → EuclideanSpace ℝ (Fin 2) // IsAnisotropicCC μ a b p } :=
  (collinearAnisotropicEquiv le_rfl hμ ha hb hab).trans
    (Equiv.subtypeEquivRight fun p ↦ and_iff_left (collinear_range_fin_two p))

theorem finite_isAnisotropicCC_fin_two {μ : Fin 2 → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    { p : Fin 2 → EuclideanSpace ℝ (Fin 2) | IsAnisotropicCC μ a b p }.Finite := by
  have := Finite.of_equiv _ (twoBodyAnisotropicEquiv hμ ha hb hab); exact Set.toFinite _

/-- **Exact 4-solution count for $k = 2$** ($0 < a$, $0 < b$, $a \ne b$). -/
theorem card_isAnisotropicCC_fin_two {μ : Fin 2 → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Nat.card { p : Fin 2 → EuclideanSpace ℝ (Fin 2) | IsAnisotropicCC μ a b p } = 4 :=
  (Nat.card_congr (twoBodyAnisotropicEquiv hμ ha hb hab)).symm.trans <| by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_perm, Fintype.card_fin]; norm_num

end TwoBodyAnisotropic

/-! ### Equal-mass $k = 3$ isosceles triangle central configurations -/

section IsoscelesTriangle

/-- Equal-side length $s = (3 \mu / a)^{1/3}$ of the equal-mass isosceles triangle CC. -/
noncomputable def isoscelesSide (a μ : ℝ) : ℝ := (3 * μ / a) ^ ((1 : ℝ) / 3)
lemma isoscelesSide_def (a μ : ℝ) : isoscelesSide a μ = (3 * μ / a) ^ ((1 : ℝ) / 3) := by rfl

/-- Base length $r = (2 \mu / (b - a / 3))^{1/3}$ of the equal-mass isosceles triangle CC. -/
noncomputable def isoscelesBase (a b μ : ℝ) : ℝ := (2 * μ / (b - a / 3)) ^ ((1 : ℝ) / 3)
lemma isoscelesBase_def (a b μ : ℝ) :
    isoscelesBase a b μ = (2 * μ / (b - a / 3)) ^ ((1 : ℝ) / 3) := by rfl

/-- Half-base coordinate $y = r / 2$ of the equal-mass isosceles triangle CC. -/
noncomputable def isoscelesTriangleY (a b μ : ℝ) : ℝ := isoscelesBase a b μ / 2
lemma isoscelesTriangleY_def (a b μ : ℝ) :
    isoscelesTriangleY a b μ = isoscelesBase a b μ / 2 := by rfl

/-- Apex coordinate $x = \frac{2}{3} \sqrt{s^2 - y^2}$ of the equal-mass isosceles triangle CC. -/
noncomputable def isoscelesTriangleX (a b μ : ℝ) : ℝ :=
  (2 / 3) * Real.sqrt (isoscelesSide a μ ^ 2 - isoscelesTriangleY a b μ ^ 2)
lemma isoscelesTriangleX_def (a b μ : ℝ) :
    isoscelesTriangleX a b μ =
      (2 / 3) * Real.sqrt (isoscelesSide a μ ^ 2 - isoscelesTriangleY a b μ ^ 2) := by rfl

/-- Canonical $x$-axis-symmetric equal-mass isosceles triangle configuration
$p = ((x, 0), (-x / 2, y), (-x / 2, -y))$. -/
noncomputable def isoscelesTriangleConfig (a b μ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![planarVec (isoscelesTriangleX a b μ) 0,
    planarVec (-isoscelesTriangleX a b μ / 2) (isoscelesTriangleY a b μ),
    planarVec (-isoscelesTriangleX a b μ / 2) (-isoscelesTriangleY a b μ)]
lemma isoscelesTriangleConfig_def (a b μ : ℝ) :
    isoscelesTriangleConfig a b μ =
      ![planarVec (isoscelesTriangleX a b μ) 0,
        planarVec (-isoscelesTriangleX a b μ / 2) (isoscelesTriangleY a b μ),
        planarVec (-isoscelesTriangleX a b μ / 2) (-isoscelesTriangleY a b μ)] := by rfl

@[simp, grind =]
lemma isoscelesTriangleConfig_zero (a b μ : ℝ) :
    isoscelesTriangleConfig a b μ 0 = planarVec (isoscelesTriangleX a b μ) 0 := by rfl
@[simp, grind =]
lemma isoscelesTriangleConfig_one (a b μ : ℝ) :
    isoscelesTriangleConfig a b μ 1 =
      planarVec (-isoscelesTriangleX a b μ / 2) (isoscelesTriangleY a b μ) := by rfl
@[simp, grind =]
lemma isoscelesTriangleConfig_two (a b μ : ℝ) :
    isoscelesTriangleConfig a b μ 2 =
      planarVec (-isoscelesTriangleX a b μ / 2) (-isoscelesTriangleY a b μ) := by rfl

private lemma eq_of_cube_eq_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 3 = v ^ 3) :
    u = v := by
  rcases mul_eq_zero.mp (show (u - v) * ((u - v) ^ 2 + 3 * u * v) = 0 by linear_combination h)
    with hsub | hquad
  · exact sub_eq_zero.mp hsub
  · have : 0 ≤ (u - v) ^ 2 := sq_nonneg _; have : 0 ≤ 3 * u * v := by positivity
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (u - v) ^ 2 = 0))

private lemma lt_of_cube_lt_nonneg {u v : ℝ} (hv : 0 ≤ v) (h : u ^ 3 < v ^ 3) : u < v := by
  by_contra hle; push Not at hle; exact not_le_of_gt h (pow_le_pow_left₀ hv hle 3)

private lemma not_collinear_ansatz {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ¬ Collinear ℝ (Set.range ![planarVec x 0, planarVec (-x / 2) y, planarVec (-x / 2) (-y)]) := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![planarVec x 0, planarVec (-x / 2) y, planarVec (-x / 2) (-y)]
  intro hcol; rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv (p 1) (Set.mem_range_self 1)
  obtain ⟨r₂, hr₂⟩ := hv (p 2) (Set.mem_range_self 2)
  have h10 : -x / 2 = r₁ * v 0 + x := by simpa [p, vadd_eq_add] using congr_arg (· 0) hr₁
  have h11 : y = r₁ * v 1 := by simpa [p, vadd_eq_add] using congr_arg (· 1) hr₁
  have h2 : p 2 = r₂ • v + planarVec x 0 := by simpa [vadd_eq_add] using hr₂
  change planarVec (-x / 2) (-y) = r₂ • v + planarVec x 0 at h2
  have h20 : -x / 2 = r₂ * v 0 + x := by simpa using congr_arg (· 0) h2
  have h21 : -y = r₂ * v 1 := by simpa using congr_arg (· 1) h2
  have hprod : 3 * x * y = 0 := by
    linear_combination (r₂ * v 1) * h10 - (r₁ * v 1) * h20 - (3 * x / 2) * h21 + (3 * x / 2) * h11
  exact mul_ne_zero (mul_ne_zero (by norm_num) hx) hy hprod

private lemma not_collinear_comp_linearIsometryEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)} (hnc : ¬ Collinear ℝ (Set.range p)) :
    ¬ Collinear ℝ (Set.range (fun i ↦ e (p i))) := by
  intro hcol; apply hnc
  rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin (n + 1)))] at hcol ⊢
  obtain ⟨v, hv⟩ := hcol; refine ⟨e.symm v, ?_⟩; rintro _ ⟨i, rfl⟩
  obtain ⟨r, hr⟩ := hv (e (p i)) (Set.mem_range_self i)
  exact ⟨r, by simpa [vadd_eq_add, map_add, map_smul] using congr_arg e.symm hr⟩

/-- **Ansatz reduction for equal-mass $x$-axis-symmetric configurations** ($\mu > 0$, $y > 0$). -/
theorem isAnisotropicCC_isoscelesAnsatz_iff {a b μ x y : ℝ} (hμ : 0 < μ) (hy : 0 < y) :
    IsAnisotropicCC (fun _ : Fin 3 ↦ μ) a b
        ![planarVec x 0, planarVec (-x / 2) y, planarVec (-x / 2) (-y)] ↔
      a * x = 3 * μ * x / Real.sqrt (9 * x ^ 2 / 4 + y ^ 2) ^ 3 ∧
        b * y = μ * y / Real.sqrt (9 * x ^ 2 / 4 + y ^ 2) ^ 3 + 2 * μ * y / (2 * y) ^ 3 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![planarVec x 0, planarVec (-x / 2) y, planarVec (-x / 2) (-y)]
  have hp : p 0 = planarVec x 0 ∧ p 1 = planarVec (-x / 2) y ∧ p 2 = planarVec (-x / 2) (-y) :=
    ⟨rfl, rfl, rfl⟩
  have hcf : IsCollisionFree p := isCollisionFree_iff.mpr fun i j hij h ↦ by
    have h1 := congr_arg (· 1) h; fin_cases i <;> fin_cases j <;> simp [p] at hij h1 <;> linarith
  have hs01 : ‖p 0 - p 1‖ = Real.sqrt (9 * x ^ 2 / 4 + y ^ 2) := by
    rw [hp.1, hp.2.1, planarVec_sub, norm_planarVec]; congr 1; ring
  have hs02 : ‖p 0 - p 2‖ = Real.sqrt (9 * x ^ 2 / 4 + y ^ 2) := by
    rw [hp.1, hp.2.2, planarVec_sub, norm_planarVec]; congr 1; ring
  have hr12 : ‖p 1 - p 2‖ = 2 * y := by
    rw [hp.2.1, hp.2.2, planarVec_sub, norm_planarVec, show (-x / 2 - -x / 2) ^ 2 + (y - -y) ^ 2 =
      (2 * y) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have he : Finset.univ.erase (0 : Fin 3) = {1, 2} ∧ Finset.univ.erase (1 : Fin 3) = {0, 2} ∧
      Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [show ![planarVec x 0, planarVec (-x / 2) y, planarVec (-x / 2) (-y)] = p from rfl,
    isAnisotropicCC_iff_of_pos (fun _ ↦ hμ), and_iff_right hcf]
  constructor
  · intro hall; have h0x := (hall 0).1; have h1y := (hall 1).2
    rw [he.1, Finset.sum_pair (by decide), hs01, hs02, hp.1, hp.2.1, hp.2.2] at h0x
    rw [he.2.1, Finset.sum_pair (by decide), norm_sub_rev (p 1) (p 0), hs01, hr12, hp.1, hp.2.1,
      hp.2.2] at h1y
    simp only [planarVec_apply_zero, planarVec_apply_one] at h0x h1y
    exact ⟨by linear_combination h0x, by linear_combination h1y⟩
  · rintro ⟨hx_eq, hy_eq⟩ i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [he.1, Finset.sum_pair (by decide), Finset.sum_pair (by decide), hs01, hs02, hp.1,
        hp.2.1, hp.2.2]; simp only [planarVec_apply_zero, planarVec_apply_one]
      exact ⟨by linear_combination hx_eq, by ring⟩
    · rw [he.2.1, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
        norm_sub_rev (p 1) (p 0), hs01, hr12, hp.1, hp.2.1, hp.2.2]
      simp only [planarVec_apply_zero, planarVec_apply_one]
      exact ⟨by linear_combination -(1 / 2) * hx_eq, by linear_combination hy_eq⟩
    · rw [he.2.2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
        norm_sub_rev (p 2) (p 0), norm_sub_rev (p 2) (p 1), hs02, hr12, hp.1, hp.2.1, hp.2.2]
      simp only [planarVec_apply_zero, planarVec_apply_one]
      exact ⟨by linear_combination -(1 / 2) * hx_eq, by linear_combination -hy_eq⟩

theorem div_three_lt_of_five_twelfths_lt {a b : ℝ} (ha : 0 < a) (hba : 5 / 12 < b / a) :
    a / 3 < b := by have := (lt_div_iff₀ ha).mp hba; linarith
theorem isoscelesSide_pos {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) : 0 < isoscelesSide a μ := by
  rw [isoscelesSide_def]; exact Real.rpow_pos_of_pos (by positivity) _
theorem isoscelesSide_cube {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    isoscelesSide a μ ^ 3 = 3 * μ / a := by
  rw [isoscelesSide_def]; exact rpow_one_third_cube (by positivity)
theorem isoscelesBase_pos {a b μ : ℝ} (hab : a / 3 < b) (hμ : 0 < μ) : 0 < isoscelesBase a b μ := by
  rw [isoscelesBase_def]; exact Real.rpow_pos_of_pos (div_pos (by positivity) (sub_pos.mpr hab)) _
theorem isoscelesBase_cube {a b μ : ℝ} (hab : a / 3 < b) (hμ : 0 < μ) :
    isoscelesBase a b μ ^ 3 = 2 * μ / (b - a / 3) := by
  rw [isoscelesBase_def]
  exact rpow_one_third_cube (div_nonneg (by positivity) (sub_nonneg.mpr hab.le))
theorem isoscelesTriangleY_pos {a b μ : ℝ} (hab : a / 3 < b) (hμ : 0 < μ) :
    0 < isoscelesTriangleY a b μ := by
  rw [isoscelesTriangleY_def]; exact half_pos (isoscelesBase_pos hab hμ)
theorem isoscelesTriangleY_cube {a b μ : ℝ} (hab : a / 3 < b) (hμ : 0 < μ) :
    isoscelesTriangleY a b μ ^ 3 = μ / (4 * (b - a / 3)) := by
  rw [isoscelesTriangleY_def, div_pow, isoscelesBase_cube hab hμ]
  field_simp [(sub_pos.mpr hab).ne']; ring

theorem isoscelesTriangleY_lt_isoscelesSide {a b μ : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hba : 5 / 12 < b / a) : isoscelesTriangleY a b μ < isoscelesSide a μ := by
  have hab := div_three_lt_of_five_twelfths_lt ha hba
  refine lt_of_cube_lt_nonneg (isoscelesSide_pos ha hμ).le ?_
  rw [isoscelesTriangleY_cube hab hμ, isoscelesSide_cube ha hμ,
    div_lt_div_iff₀ (mul_pos (by positivity) (sub_pos.mpr hab)) ha]
  have := (lt_div_iff₀ ha).mp hba; nlinarith

theorem isoscelesTriangleX_pos {a b μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hba : 5 / 12 < b / a) :
    0 < isoscelesTriangleX a b μ := by
  have hy := isoscelesTriangleY_pos (div_three_lt_of_five_twelfths_lt ha hba) hμ
  rw [isoscelesTriangleX_def]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr (sub_pos.mpr
    (pow_lt_pow_left₀ (isoscelesTriangleY_lt_isoscelesSide ha hμ hba) hy.le (by decide))))

private lemma sqrt_isoscelesTriangle_eq_side {a b μ : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hba : 5 / 12 < b / a) :
    Real.sqrt (9 * isoscelesTriangleX a b μ ^ 2 / 4 + isoscelesTriangleY a b μ ^ 2) =
      isoscelesSide a μ := by
  have hy := isoscelesTriangleY_pos (div_three_lt_of_five_twelfths_lt ha hba) hμ
  rw [isoscelesTriangleX_def, mul_pow, Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hy.le
      (isoscelesTriangleY_lt_isoscelesSide ha hμ hba).le 2)),
    show 9 * ((2 / 3) ^ 2 * (isoscelesSide a μ ^ 2 - isoscelesTriangleY a b μ ^ 2)) / 4 +
      isoscelesTriangleY a b μ ^ 2 = isoscelesSide a μ ^ 2 by ring,
    Real.sqrt_sq (isoscelesSide_pos ha hμ).le]

/-- Exact equal-side and base distances of `isoscelesTriangleConfig a b μ` for $5 / 12 < b / a$. -/
theorem norm_isoscelesTriangleConfig_sub {a b μ : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hba : 5 / 12 < b / a) :
    ‖isoscelesTriangleConfig a b μ 0 - isoscelesTriangleConfig a b μ 1‖ = isoscelesSide a μ ∧
      ‖isoscelesTriangleConfig a b μ 0 - isoscelesTriangleConfig a b μ 2‖ = isoscelesSide a μ ∧
      ‖isoscelesTriangleConfig a b μ 1 - isoscelesTriangleConfig a b μ 2‖ =
        isoscelesBase a b μ := by
  have hy := isoscelesTriangleY_pos (div_three_lt_of_five_twelfths_lt ha hba) hμ
  have hsqrt := sqrt_isoscelesTriangle_eq_side ha hμ hba
  refine ⟨?_, ?_, ?_⟩
  · rw [isoscelesTriangleConfig_zero, isoscelesTriangleConfig_one, planarVec_sub, norm_planarVec,
      ← hsqrt]; congr 1; ring
  · rw [isoscelesTriangleConfig_zero, isoscelesTriangleConfig_two, planarVec_sub, norm_planarVec,
      ← hsqrt]; congr 1; ring
  · rw [isoscelesTriangleConfig_one, isoscelesTriangleConfig_two, planarVec_sub, norm_planarVec,
      show (-isoscelesTriangleX a b μ / 2 - -isoscelesTriangleX a b μ / 2) ^ 2 +
        (isoscelesTriangleY a b μ - -isoscelesTriangleY a b μ) ^ 2 =
        (2 * isoscelesTriangleY a b μ) ^ 2 by ring,
      Real.sqrt_sq (by positivity), isoscelesTriangleY_def]; ring

/-- Side-to-base ratio $s / r = ((3 / 2)(b / a - 1 / 3))^{1/3}$ of the isosceles triangle. -/
theorem isoscelesSide_div_isoscelesBase {a b μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hab : a / 3 < b) :
    isoscelesSide a μ / isoscelesBase a b μ =
      ((3 / 2) * (b / a - 1 / 3)) ^ ((1 : ℝ) / 3) := by
  have hba_sub : 0 < (3 / 2) * (b / a - 1 / 3) := by
    have : 1 / 3 < b / a := by rw [lt_div_iff₀ ha]; linarith
    positivity
  refine eq_of_cube_eq_nonneg (div_nonneg (isoscelesSide_pos ha hμ).le
    (isoscelesBase_pos hab hμ).le) (Real.rpow_pos_of_pos hba_sub _).le ?_
  rw [div_pow, isoscelesSide_cube ha hμ, isoscelesBase_cube hab hμ,
    rpow_one_third_cube hba_sub.le]; field_simp [ha.ne', hμ.ne', (sub_pos.mpr hab).ne']

/-- **Isosceles triangle central configuration existence** ($a, \mu > 0$, $5 / 12 < b / a$). -/
theorem isAnisotropicCC_isoscelesTriangleConfig {a b μ : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hba : 5 / 12 < b / a) :
    IsAnisotropicCC (fun _ : Fin 3 ↦ μ) a b (isoscelesTriangleConfig a b μ) := by
  have hab := div_three_lt_of_five_twelfths_lt ha hba; have hy := isoscelesTriangleY_pos hab hμ
  rw [isoscelesTriangleConfig_def, isAnisotropicCC_isoscelesAnsatz_iff hμ hy,
    sqrt_isoscelesTriangle_eq_side ha hμ hba,
    show 2 * isoscelesTriangleY a b μ = isoscelesBase a b μ by rw [isoscelesTriangleY_def]; ring,
    isoscelesSide_cube ha hμ, isoscelesBase_cube hab hμ]
  have hsub := (sub_pos.mpr hab).ne'
  exact ⟨by field_simp [ha.ne', hμ.ne'], by field_simp [ha.ne', hμ.ne', hsub]; ring⟩

theorem not_collinear_isoscelesTriangleConfig {a b μ : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hba : 5 / 12 < b / a) : ¬ Collinear ℝ (Set.range (isoscelesTriangleConfig a b μ)) := by
  rw [isoscelesTriangleConfig_def]
  exact not_collinear_ansatz (isoscelesTriangleX_pos ha hμ hba).ne'
    (isoscelesTriangleY_pos (div_three_lt_of_five_twelfths_lt ha hba) hμ).ne'

/-- **Equal-mass $k = 3$ isosceles triangle theorem** ($a, b, \mu > 0$, $5 / 12 < b / a$). -/
theorem isoscelesTriangle_main {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ)
    (hba : 5 / 12 < b / a) :
    IsAnisotropicCC (fun _ : Fin 3 ↦ μ) a b (isoscelesTriangleConfig a b μ) ∧
      barycenter (fun _ : Fin 3 ↦ μ) (isoscelesTriangleConfig a b μ) = 0 ∧
      ¬ Collinear ℝ (Set.range (isoscelesTriangleConfig a b μ)) ∧
      (∀ i : Fin 3, planarReflectY (isoscelesTriangleConfig a b μ i) =
        isoscelesTriangleConfig a b μ (Equiv.swap 1 2 i)) ∧
      ‖isoscelesTriangleConfig a b μ 0 - isoscelesTriangleConfig a b μ 1‖ = isoscelesSide a μ ∧
      ‖isoscelesTriangleConfig a b μ 0 - isoscelesTriangleConfig a b μ 2‖ = isoscelesSide a μ ∧
      ‖isoscelesTriangleConfig a b μ 1 - isoscelesTriangleConfig a b μ 2‖ =
        isoscelesBase a b μ := by
  have hcc := isAnisotropicCC_isoscelesTriangleConfig ha hμ hba
  have hsw : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  refine ⟨hcc, barycenter_eq_zero_of_isAnisotropicCC hcc ha.ne' hb.ne',
    not_collinear_isoscelesTriangleConfig ha hμ hba, fun i ↦ ?_,
    norm_isoscelesTriangleConfig_sub ha hμ hba⟩
  fin_cases i <;> ext c <;> fin_cases c <;> simp [hsw.1, hsw.2.1, hsw.2.2]

/-- Reflected $x$-axis-symmetric triangle `planarReflectX ∘ isoscelesTriangleConfig a b μ`,
distinct from `isoscelesTriangleConfig a b μ` as an unordered vertex set. -/
theorem isAnisotropicCC_reflectX_isoscelesTriangleConfig {a b μ : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hba : 5 / 12 < b / a) :
    IsAnisotropicCC (fun _ : Fin 3 ↦ μ) a b
        (fun i ↦ planarReflectX (isoscelesTriangleConfig a b μ i)) ∧
      ¬ Collinear ℝ (Set.range (fun i ↦ planarReflectX (isoscelesTriangleConfig a b μ i))) ∧
      Set.range (fun i ↦ planarReflectX (isoscelesTriangleConfig a b μ i)) ≠
        Set.range (isoscelesTriangleConfig a b μ) := by
  have hx := isoscelesTriangleX_pos ha hμ hba
  refine ⟨isAnisotropicCC_planarReflectX_iff.mpr (isAnisotropicCC_isoscelesTriangleConfig ha hμ
    hba), not_collinear_comp_linearIsometryEquiv planarReflectX
      (not_collinear_isoscelesTriangleConfig ha hμ hba), fun heq ↦ ?_⟩
  rcases (heq ▸ Set.mem_range_self 0 : isoscelesTriangleConfig a b μ 0 ∈
      Set.range (fun i ↦ planarReflectX (isoscelesTriangleConfig a b μ i))) with ⟨i, hi⟩
  have h0 := congr_arg (· 0) hi; fin_cases i <;> simp at h0 <;> linarith

/-- **Converse uniqueness for $x$-axis-symmetric non-collinear solutions** ($x \ne 0$, $y > 0$). -/
theorem eq_isoscelesTriangle_of_isAnisotropicCC {a b μ x y : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hx : x ≠ 0) (hy : 0 < y)
    (hp : IsAnisotropicCC (fun _ : Fin 3 ↦ μ) a b
      ![planarVec x 0, planarVec (-x / 2) y, planarVec (-x / 2) (-y)]) :
    5 / 12 < b / a ∧ y = isoscelesTriangleY a b μ ∧ |x| = isoscelesTriangleX a b μ := by
  obtain ⟨hx_eq, hy_eq⟩ := (isAnisotropicCC_isoscelesAnsatz_iff hμ hy).mp hp
  let s := Real.sqrt (9 * x ^ 2 / 4 + y ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 9 * x ^ 2 / 4 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hs_cube : s ^ 3 = 3 * μ / a := by
    rw [mul_right_cancel₀ hx (by linear_combination hx_eq : a * x = 3 * μ / s ^ 3 * x)]
    field_simp [hμ.ne', pow_ne_zero 3 hs_pos.ne']
  have hs_eq : s = isoscelesSide a μ := eq_of_cube_eq_nonneg hs_pos.le (isoscelesSide_pos ha hμ).le
    (hs_cube.trans (isoscelesSide_cube ha hμ).symm)
  have hsub_eq : b - a / 3 = 2 * μ / (2 * y) ^ 3 := by
    have hb_eq : b = μ / s ^ 3 + 2 * μ / (2 * y) ^ 3 :=
      mul_right_cancel₀ hy.ne' (by linear_combination hy_eq)
    have : μ / s ^ 3 = a / 3 := by rw [hs_cube]; field_simp [ha.ne', hμ.ne']
    linarith
  have hab : a / 3 < b := sub_pos.mp (by rw [hsub_eq]; positivity)
  have hr_cube : (2 * y) ^ 3 = 2 * μ / (b - a / 3) := by
    rw [hsub_eq]; field_simp [hμ.ne', pow_ne_zero 3 (by positivity : (2 * y) ≠ 0)]
  have hr_eq : 2 * y = isoscelesBase a b μ := eq_of_cube_eq_nonneg (by positivity)
    (isoscelesBase_pos hab hμ).le (hr_cube.trans (isoscelesBase_cube hab hμ).symm)
  have hy_val : y = isoscelesTriangleY a b μ := by rw [isoscelesTriangleY_def, ← hr_eq]; ring
  have hy_lt_s : y < s := by
    by_contra hle; push Not at hle; have : 0 < 9 * x ^ 2 / 4 := by positivity
    linarith [pow_le_pow_left₀ hs_pos.le hle 2, hs_sq]
  have hy3 := pow_lt_pow_left₀ hy_lt_s hy.le (by decide : 3 ≠ 0)
  have hba : 5 / 12 < b / a := by
    rw [hy_val, hs_eq, isoscelesTriangleY_cube hab hμ, isoscelesSide_cube ha hμ,
      div_lt_div_iff₀ (mul_pos (by positivity) (sub_pos.mpr hab)) ha] at hy3
    rw [lt_div_iff₀ ha]; nlinarith
  have hnn : 0 ≤ isoscelesSide a μ ^ 2 - isoscelesTriangleY a b μ ^ 2 := by
    rw [← hs_eq, ← hy_val]; linarith [hs_sq, sq_nonneg x]
  have hsq_x : x ^ 2 = isoscelesTriangleX a b μ ^ 2 := by
    rw [isoscelesTriangleX_def, mul_pow, Real.sq_sqrt hnn, ← hs_eq, ← hy_val]; linarith [hs_sq]
  exact ⟨hba, hy_val, by
    rw [← Real.sqrt_sq_eq_abs, hsq_x, Real.sqrt_sq (isoscelesTriangleX_pos ha hμ hba).le]⟩

/-- Every $x$-axis-symmetric non-collinear solution ($y > 0$) equals `isoscelesTriangleConfig` or
its reflection across the $y$-axis. -/
theorem eq_or_eq_reflectX_isoscelesTriangleConfig {a b μ x y : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hx : x ≠ 0) (hy : 0 < y)
    (hp : IsAnisotropicCC (fun _ : Fin 3 ↦ μ) a b
      ![planarVec x 0, planarVec (-x / 2) y, planarVec (-x / 2) (-y)]) :
    ![planarVec x 0, planarVec (-x / 2) y, planarVec (-x / 2) (-y)] =
        isoscelesTriangleConfig a b μ ∨
      ![planarVec x 0, planarVec (-x / 2) y, planarVec (-x / 2) (-y)] =
        fun i ↦ planarReflectX (isoscelesTriangleConfig a b μ i) := by
  obtain ⟨_, rfl, hx_abs⟩ := eq_isoscelesTriangle_of_isAnisotropicCC ha hμ hx hy hp
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · right; obtain rfl : x = -isoscelesTriangleX a b μ := by rw [abs_of_neg hneg] at hx_abs; linarith
    ext i c; fin_cases i <;> fin_cases c <;> simp <;> ring
  · left; obtain rfl : x = isoscelesTriangleX a b μ := by rwa [abs_of_pos hpos] at hx_abs
    rw [isoscelesTriangleConfig_def]

/-- **Sharpness of $b / a > 5 / 12$**: for $b / a \le 5 / 12$ ($a, \mu > 0$), no non-collinear
$x$-axis-symmetric configuration ($x \ne 0$, $y \ne 0$) solves `IsAnisotropicCC (fun _ ↦ μ) a b`.
-/
theorem not_isAnisotropicCC_isoscelesAnsatz_of_le {a b μ x y : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hba : b / a ≤ 5 / 12) (hx : x ≠ 0) (hy : y ≠ 0) :
    ¬ IsAnisotropicCC (fun _ : Fin 3 ↦ μ) a b
      ![planarVec x 0, planarVec (-x / 2) y, planarVec (-x / 2) (-y)] := by
  intro hp; rcases lt_or_gt_of_ne hy with hneg | hpos
  · have hrefl := isAnisotropicCC_planarReflectY_iff.mpr hp
    rw [show (fun i : Fin 3 ↦
        planarReflectY (![planarVec x 0, planarVec (-x / 2) y, planarVec (-x / 2) (-y)] i)) =
        ![planarVec x 0, planarVec (-x / 2) (-y), planarVec (-x / 2) (-(-y))] by
      ext i c; fin_cases i <;> fin_cases c <;> simp] at hrefl
    exact not_lt_of_ge hba
      (eq_isoscelesTriangle_of_isAnisotropicCC ha hμ hx (neg_pos.mpr hneg) hrefl).1
  · exact not_lt_of_ge hba (eq_isoscelesTriangle_of_isAnisotropicCC ha hμ hx hpos hp).1

/-- At the critical ratio $b = (5 / 12) a$, `isoscelesTriangleX` vanishes. -/
theorem isoscelesTriangleX_threshold {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    isoscelesTriangleX a ((5 / 12) * a) μ = 0 := by
  have hab : a / 3 < (5 / 12) * a := by linarith
  have hy_eq_s : isoscelesTriangleY a ((5 / 12) * a) μ = isoscelesSide a μ := by
    refine eq_of_cube_eq_nonneg (isoscelesTriangleY_pos hab hμ).le (isoscelesSide_pos ha hμ).le ?_
    rw [isoscelesTriangleY_cube hab hμ, isoscelesSide_cube ha hμ]
    field_simp [ha.ne', (sub_pos.mpr hab).ne']; ring
  rw [isoscelesTriangleX_def, hy_eq_s, sub_self, Real.sqrt_zero, mul_zero]

/-- **Euler-axis degeneration at $b = (5 / 12) a$**: `isoscelesTriangleConfig a ((5 / 12) * a) μ`
collapses onto the $y$-axis collinear equal-mass Euler central configuration. -/
theorem isAnisotropicCC_isoscelesTriangleConfig_threshold {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    (∀ i : Fin 3, isoscelesTriangleConfig a ((5 / 12) * a) μ i 0 = 0) ∧
      Collinear ℝ (Set.range (isoscelesTriangleConfig a ((5 / 12) * a) μ)) ∧
      IsAnisotropicCC (fun _ : Fin 3 ↦ μ) a ((5 / 12) * a)
        (isoscelesTriangleConfig a ((5 / 12) * a) μ) := by
  have hab : a / 3 < (5 / 12) * a := by linarith
  have hy := isoscelesTriangleY_pos hab hμ; have hx0 := isoscelesTriangleX_threshold ha hμ
  have hx_axis : ∀ i : Fin 3, isoscelesTriangleConfig a ((5 / 12) * a) μ i 0 = 0 := fun i ↦ by
    fin_cases i <;> simp [hx0]
  refine ⟨hx_axis, collinear_of_forall_coord_eq (Or.inl fun i j ↦ by rw [hx_axis i, hx_axis j]), ?_⟩
  rw [isoscelesTriangleConfig_def, hx0, isAnisotropicCC_isoscelesAnsatz_iff hμ hy,
    show 9 * (0 : ℝ) ^ 2 / 4 + isoscelesTriangleY a ((5 / 12) * a) μ ^ 2 =
      isoscelesTriangleY a ((5 / 12) * a) μ ^ 2 by ring, Real.sqrt_sq hy.le, mul_pow,
    isoscelesTriangleY_cube hab hμ]
  exact ⟨by ring, by field_simp [hμ.ne', (sub_pos.mpr hab).ne']; ring⟩

/-- Family of four equal-mass isosceles triangle central configurations (two $x$-axis-symmetric and
two $y$-axis-symmetric). -/
noncomputable def fourIsoscelesTriangles (a b μ : ℝ) :
    Fin 4 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![isoscelesTriangleConfig a b μ, fun i ↦ planarReflectX (isoscelesTriangleConfig a b μ i),
    fun i ↦ planarSwap (isoscelesTriangleConfig b a μ i),
    fun i ↦ planarReflectY (planarSwap (isoscelesTriangleConfig b a μ i))]
@[simp, grind =]
lemma fourIsoscelesTriangles_zero (a b μ : ℝ) :
    fourIsoscelesTriangles a b μ 0 = isoscelesTriangleConfig a b μ := by rfl
@[simp, grind =]
lemma fourIsoscelesTriangles_one (a b μ : ℝ) :
    fourIsoscelesTriangles a b μ 1 =
      fun i ↦ planarReflectX (isoscelesTriangleConfig a b μ i) := by rfl
@[simp, grind =]
lemma fourIsoscelesTriangles_two (a b μ : ℝ) :
    fourIsoscelesTriangles a b μ 2 =
      fun i ↦ planarSwap (isoscelesTriangleConfig b a μ i) := by rfl
@[simp, grind =]
lemma fourIsoscelesTriangles_three (a b μ : ℝ) :
    fourIsoscelesTriangles a b μ 3 =
      fun i ↦ planarReflectY (planarSwap (isoscelesTriangleConfig b a μ i)) := by rfl

/-- **Four-triangle theorem for $5 / 12 < b / a < 12 / 5$**: `fourIsoscelesTriangles a b μ` gives
four non-collinear solutions of `IsAnisotropicCC (fun _ ↦ μ) a b` (two $x$-axis-symmetric and two
$y$-axis-symmetric) whose unordered three-vertex sets are pairwise distinct. -/
theorem fourIsoscelesTriangles_theorem {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ)
    (hlow : 5 / 12 < b / a) (hhigh : b / a < 12 / 5) :
    (∀ m : Fin 4, IsAnisotropicCC (fun _ : Fin 3 ↦ μ) a b (fourIsoscelesTriangles a b μ m)) ∧
      (∀ m : Fin 4, ¬ Collinear ℝ (Set.range (fourIsoscelesTriangles a b μ m))) ∧
      (∀ m ∈ ({0, 1} : Finset (Fin 4)), ∀ i : Fin 3,
        planarReflectY (fourIsoscelesTriangles a b μ m i) =
          fourIsoscelesTriangles a b μ m (Equiv.swap 1 2 i)) ∧
      (∀ m ∈ ({2, 3} : Finset (Fin 4)), ∀ i : Fin 3,
        planarReflectX (fourIsoscelesTriangles a b μ m i) =
          fourIsoscelesTriangles a b μ m (Equiv.swap 1 2 i)) ∧
      Function.Injective (fun m : Fin 4 ↦ Set.range (fourIsoscelesTriangles a b μ m)) := by
  have hab : 5 / 12 < a / b := by
    rw [lt_div_iff₀ hb]; have := (div_lt_iff₀ ha).mp hhigh; linarith
  have hx := isoscelesTriangleX_pos ha hμ hlow; have hx' := isoscelesTriangleX_pos hb hμ hab
  have hcc0 := isAnisotropicCC_isoscelesTriangleConfig ha hμ hlow
  have hcc2 : IsAnisotropicCC (fun _ : Fin 3 ↦ μ) a b (fourIsoscelesTriangles a b μ 2) :=
    isAnisotropicCC_planarSwap_iff.mpr (isAnisotropicCC_isoscelesTriangleConfig hb hμ hab)
  have hnc0 := not_collinear_isoscelesTriangleConfig ha hμ hlow
  have hnc2 : ¬ Collinear ℝ (Set.range (fourIsoscelesTriangles a b μ 2)) :=
    not_collinear_comp_linearIsometryEquiv planarSwap
      (not_collinear_isoscelesTriangleConfig hb hμ hab)
  have hsw : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m; fin_cases m
    · exact hcc0
    · exact isAnisotropicCC_planarReflectX_iff.mpr hcc0
    · exact hcc2
    · exact isAnisotropicCC_planarReflectY_iff.mpr hcc2
  · intro m; fin_cases m
    · exact hnc0
    · exact not_collinear_comp_linearIsometryEquiv planarReflectX hnc0
    · exact hnc2
    · exact not_collinear_comp_linearIsometryEquiv planarReflectY hnc2
  · intro m hm i; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> fin_cases i <;> ext c <;> fin_cases c <;>
      simp [hsw.1, hsw.2.1, hsw.2.2]
  · intro m hm i; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> fin_cases i <;> ext c <;> fin_cases c <;>
      simp [hsw.1, hsw.2.1, hsw.2.2]
  · have hno : ∀ m : Fin 4, m = 0 ∨ m = 1 →
        ∀ q ∈ Set.range (fourIsoscelesTriangles a b μ m), q 0 ≠ 0 := by
      rintro m (rfl | rfl) _ ⟨i, rfl⟩ <;> fin_cases i <;> simp <;> linarith
    have hne23 : Set.range (fourIsoscelesTriangles a b μ 2) ≠
        Set.range (fourIsoscelesTriangles a b μ 3) := fun heq ↦ by
      rcases (heq ▸ Set.mem_range_self 0 :
          fourIsoscelesTriangles a b μ 2 0 ∈ Set.range (fourIsoscelesTriangles a b μ 3))
        with ⟨i, hi⟩
      have h1 := congr_arg (· 1) hi; fin_cases i <;> simp at h1 <;> linarith
    have hlt : ∀ m₁ m₂ : Fin 4, m₁ < m₂ → Set.range (fourIsoscelesTriangles a b μ m₁) ≠
        Set.range (fourIsoscelesTriangles a b μ m₂) := by
      intro m₁ m₂ hlt heq; fin_cases m₁ <;> fin_cases m₂ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlt heq <;>
        try (exfalso; revert hlt; decide)
      · exact (isAnisotropicCC_reflectX_isoscelesTriangleConfig ha hμ hlow).2.2 heq.symm
      · exact hno 0 (Or.inl rfl) _ (by rw [heq]; exact Set.mem_range_self 0) (by simp)
      · exact hno 0 (Or.inl rfl) _ (by rw [heq]; exact Set.mem_range_self 0) (by simp)
      · exact hno 1 (Or.inr rfl) _ (by rw [heq]; exact Set.mem_range_self 0) (by simp)
      · exact hno 1 (Or.inr rfl) _ (by rw [heq]; exact Set.mem_range_self 0) (by simp)
      · exact hne23 heq
    intro m₁ m₂ heq; rcases lt_trichotomy m₁ m₂ with h | h | h
    · exact absurd heq (hlt m₁ m₂ h)
    · exact h
    · exact absurd heq.symm (hlt m₂ m₁ h)

end IsoscelesTriangle

end Papers.arxiv_2109_09110
