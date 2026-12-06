module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Kumar Tewari, "Fundamental Theorem of
   Projective Geometry over Semirings", arXiv:2108.01918, https://arxiv.org/abs/2108.01918.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.LinearAlgebra.Projectivization.CrossRatio
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cross-Ratios, Tropical Cross-Ratio Candidates, and Concluding Constructions

This module formalizes Section 5 of Ayush Kumar Tewari, *Fundamental Theorem of Projective
Geometry over Semirings* (`arXiv:2108.01918`):

1. **Classical cross-ratios and perspectivity invariance**:
   * `detFinTwo_eq_det_cols`, `classicalCrossRatio`, `crossRatio_mk_eq_classicalCrossRatio`:
     bracket cross-ratio on `Projectivization.detFinTwo`, bridged to `Projectivization.crossRatio`.
   * `classicalCrossRatio_scale_invariant`, `classicalCrossRatio_matrix_invariant`,
     `classicalCrossRatio_perspectivity_invariant`: invariance under vector rescalings,
     invertible `2 × 2` matrices, and planar perspectivities from a viewpoint `o ∉ l ∪ l'`.
2. **Tropical determinant and tropical cross-ratio candidate**:
   * `tropDet`, `finTropDet`, `IsTropicallySingular`: tropical determinant via `Matrix.permanent`
     over `MaxTropical (WithBot ℝ)`, its finite real supremum form, and tropical singularity.
   * `tropBracket`, `tropCrossRatio`, `tropCrossRatio_scale_invariant`: tropical `2 × 2` bracket,
     candidate tropical cross-ratio, and its tropical scale invariance.
   * `tropMulVec`, `tropBracket_tropMulVec`, `tropCrossRatio_not_matrix_invariant`: the explicit
     `2 × 2` tropical matrix-action identity with extra diagonal terms and a concrete tropically
     nonsingular counterexample showing non-invariance of `tropCrossRatio`.
3. **Concluding definitions**:
   * `OrderedSemiring`, `OrderedBlueprint`, `OrderedBluefield` (Baker–Lorscheid) with realizations
     on `MaxTropical (WithBot ℝ)`, fields such as `ℝ`, and `({-1, 0, 1}, ℤ, =)`.
   * `TropicalLatticePoint` (`ℤ^d / ℤ · 1`) and `IsValuationLattice`, `ValuationLatticeEquiv`,
     `ValuationLatticeAdjacent` over discrete valuation rings and their fraction fields.

All results are proved under standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.arxiv_2108_01918

open scoped LinearAlgebra.Projectivization

/-! ### 1. Classical Cross-Ratios and Perspectivity Invariance -/

section ClassicalCrossRatio

variable {K : Type*} [Field K]

/-- The planar bracket `Projectivization.detFinTwo a b` equals the determinant of the `2 × 2`
matrix with columns `a` and `b`. -/
theorem detFinTwo_eq_det_cols (a b : Fin 2 → K) :
    Projectivization.detFinTwo a b = (Matrix.of ![![a 0, b 0], ![a 1, b 1]]).det := by
  simp [Projectivization.detFinTwo_def, Matrix.det_fin_two]; ring

/-- Classical cross-ratio `(a, b; c, d) = ([a, c] [b, d]) / ([a, d] [b, c])` on `Fin 2 → K`,
using `Projectivization.detFinTwo` for the `2 × 2` column-determinant bracket `[·, ·]`. -/
def classicalCrossRatio (a b c d : Fin 2 → K) : K :=
  (Projectivization.detFinTwo a c * Projectivization.detFinTwo b d) /
    (Projectivization.detFinTwo a d * Projectivization.detFinTwo b c)

/-- Explicit defining formula for `classicalCrossRatio`. -/
theorem classicalCrossRatio_def (a b c d : Fin 2 → K) :
    classicalCrossRatio a b c d =
      (Projectivization.detFinTwo a c * Projectivization.detFinTwo b d) /
        (Projectivization.detFinTwo a d * Projectivization.detFinTwo b c) := by rfl

/-- Bridge linking `classicalCrossRatio` to `Projectivization.crossRatio` when the four vectors are
nonzero and the denominator product `[a, d] [b, c]` is nonzero. -/
theorem crossRatio_mk_eq_classicalCrossRatio {a b c d : Fin 2 → K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hden : Projectivization.detFinTwo a d * Projectivization.detFinTwo b c ≠ 0) :
    Projectivization.crossRatio (Projectivization.mk K a ha) (Projectivization.mk K b hb)
      (Projectivization.mk K c hc) (Projectivization.mk K d hd) =
        ((classicalCrossRatio a b c d : K) : OnePoint K) := by
  rw [Projectivization.crossRatio_mk_eq_coe_of_ne_zero ha hb hc hd hden, classicalCrossRatio_def]

/-- Scale invariance of `classicalCrossRatio` under nonzero scalar multiples of each vector. -/
theorem classicalCrossRatio_scale_invariant (a b c d : Fin 2 → K)
    {la lb lc ld : K} (ha : la ≠ 0) (hb : lb ≠ 0) (hc : lc ≠ 0) (hd : ld ≠ 0) :
    classicalCrossRatio (la • a) (lb • b) (lc • c) (ld • d) = classicalCrossRatio a b c d := by
  simp only [classicalCrossRatio_def, Projectivization.detFinTwo_smul_left,
    Projectivization.detFinTwo_smul_right]
  have hprod : la * lb * lc * ld ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  rw [show lc * (la * Projectivization.detFinTwo a c) *
        (ld * (lb * Projectivization.detFinTwo b d)) =
      (la * lb * lc * ld) * (Projectivization.detFinTwo a c * Projectivization.detFinTwo b d)
      by ring,
    show ld * (la * Projectivization.detFinTwo a d) *
        (lc * (lb * Projectivization.detFinTwo b c)) =
      (la * lb * lc * ld) * (Projectivization.detFinTwo a d * Projectivization.detFinTwo b c)
      by ring,
    mul_div_mul_left _ _ hprod]

/-- Invariance of `classicalCrossRatio` under any invertible `2 × 2` matrix. -/
theorem classicalCrossRatio_matrix_invariant {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0)
    (a b c d : Fin 2 → K) :
    classicalCrossRatio (M.mulVec a) (M.mulVec b) (M.mulVec c) (M.mulVec d) =
      classicalCrossRatio a b c d := by
  simp only [classicalCrossRatio_def, Projectivization.detFinTwo_mulVec]
  rw [show (M.det * Projectivization.detFinTwo a c) * (M.det * Projectivization.detFinTwo b d) =
      (M.det * M.det) * (Projectivization.detFinTwo a c * Projectivization.detFinTwo b d) by ring,
    show (M.det * Projectivization.detFinTwo a d) * (M.det * Projectivization.detFinTwo b c) =
      (M.det * M.det) * (Projectivization.detFinTwo a d * Projectivization.detFinTwo b c) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hM hM)]

private lemma isCompl_span_singleton_of_notMem {o : Fin 3 → K} (ho : o ≠ 0)
    {l : Submodule K (Fin 3 → K)} (hol : o ∉ l) (e : (Fin 2 → K) ≃ₗ[K] l) :
    IsCompl l (Submodule.span K {o}) := by
  have hdisj : Disjoint l (Submodule.span K {o}) := by
    rw [Submodule.disjoint_def]
    intro x hxl hxo
    rcases Submodule.mem_span_singleton.mp hxo with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hc] using l.smul_mem c⁻¹ hxl) hol
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq l (Submodule.span K {o})
  rw [hdisj.eq_bot, finrank_bot, add_zero, ← e.finrank_eq, finrank_span_singleton ho,
    Module.finrank_fin_fun] at hsum
  rw [hsum, Module.finrank_fin_fun]

private noncomputable def lineProj {o : Fin 3 → K} {l : Submodule K (Fin 3 → K)}
    (hcompl : IsCompl l (Submodule.span K {o})) : (Fin 3 → K) →ₗ[K] l :=
  LinearMap.linearProjOfIsCompl (Submodule.span K {o}) l.subtype Subtype.val_injective
    (by simpa [Submodule.range_subtype] using hcompl)

private lemma proj_comp_proj_eq_id {o : Fin 3 → K} {l l' : Submodule K (Fin 3 → K)}
    (hc : IsCompl l (Submodule.span K {o})) (hc' : IsCompl l' (Submodule.span K {o})) :
    ((lineProj hc').comp l.subtype).comp ((lineProj hc).comp l'.subtype) = LinearMap.id := by
  refine LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_subtype]
  have hker : LinearMap.ker (lineProj hc) = Submodule.span K {o} :=
    LinearMap.ker_linearProjOfIsCompl ..
  have hmem : (y : Fin 3 → K) - (lineProj hc (y : Fin 3 → K) : Fin 3 → K) ∈ Submodule.span K {o} :=
    by
      rw [← hker, LinearMap.mem_ker, map_sub]
      have hl : lineProj hc (l.subtype (lineProj hc (y : Fin 3 → K))) = lineProj hc (y : Fin 3 → K)
        := LinearMap.linearProjOfIsCompl_apply_left ..
      simpa using sub_eq_zero.mpr hl.symm
  have hz : lineProj hc' ((y : Fin 3 → K) - (lineProj hc (y : Fin 3 → K) : Fin 3 → K)) = 0 :=
    LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ hmem
  rw [map_sub, sub_eq_zero] at hz
  have hy : lineProj hc' (l'.subtype y) = y := LinearMap.linearProjOfIsCompl_apply_left ..
  exact hz.symm.trans hy

/-- Linear isomorphism between two projective lines `l, l' ⊆ K³` not containing the viewpoint `o`,
induced by projection along `K ∙ o`. -/
noncomputable def perspectivityLinearEquiv {o : Fin 3 → K} (ho : o ≠ 0)
    {l l' : Submodule K (Fin 3 → K)} (hol : o ∉ l) (hol' : o ∉ l')
    (e : (Fin 2 → K) ≃ₗ[K] l) (e' : (Fin 2 → K) ≃ₗ[K] l') : l ≃ₗ[K] l' :=
  let hc := isCompl_span_singleton_of_notMem ho hol e
  let hc' := isCompl_span_singleton_of_notMem ho hol' e'
  LinearEquiv.ofLinearMap ((lineProj hc').comp l.subtype) ((lineProj hc).comp l'.subtype)
    (proj_comp_proj_eq_id hc hc') (proj_comp_proj_eq_id hc' hc)

private lemma exists_nonzero_smul_perspectivity {o : Fin 3 → K} (ho : o ≠ 0)
    {l l' : Submodule K (Fin 3 → K)} (hol : o ∉ l) (hol' : o ∉ l')
    (e : (Fin 2 → K) ≃ₗ[K] l) (e' : (Fin 2 → K) ≃ₗ[K] l')
    {x x' : Fin 2 → K} (hx' : e' x' ≠ 0)
    (hspan : (e' x' : Fin 3 → K) ∈ Submodule.span K {o, (e x : Fin 3 → K)}) :
    ∃ c : K, c ≠ 0 ∧ x' = c • (e'.symm (perspectivityLinearEquiv ho hol hol' e e' (e x))) := by
  have hc' := isCompl_span_singleton_of_notMem ho hol' e'
  rcases Submodule.mem_span_pair.mp hspan with ⟨μ, c, hcomb⟩
  have hp' : lineProj hc' (e' x' : Fin 3 → K) =
      c • perspectivityLinearEquiv ho hol hol' e e' (e x) := by
    rw [← hcomb, map_add, map_smul, map_smul]
    have ho0 : lineProj hc' o = 0 :=
      LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ o (Submodule.subset_span rfl)
    rw [ho0, smul_zero, zero_add]; rfl
  have hl : lineProj hc' (e' x' : Fin 3 → K) = e' x' := LinearMap.linearProjOfIsCompl_apply_left ..
  have heq : e' x' = c • perspectivityLinearEquiv ho hol hol' e e' (e x) := hl.symm.trans hp'
  exact ⟨c, fun h0 ↦ hx' (by simpa [h0] using heq), by simpa using congrArg e'.symm heq⟩

/-- Classical perspectivity invariance of the cross-ratio (Corollary 4.1 of Richter-Gebert): if
four points on a projective line `l ⊆ K³` are projected from a viewpoint `o ∉ l ∪ l'` onto four
points on a projective line `l' ⊆ K³`, then their cross-ratios coincide. -/
theorem classicalCrossRatio_perspectivity_invariant {o : Fin 3 → K} (ho : o ≠ 0)
    {l l' : Submodule K (Fin 3 → K)} (hol : o ∉ l) (hol' : o ∉ l')
    (e : (Fin 2 → K) ≃ₗ[K] l) (e' : (Fin 2 → K) ≃ₗ[K] l')
    {a b c d a' b' c' d' : Fin 2 → K}
    (ha' : e' a' ≠ 0) (hb' : e' b' ≠ 0) (hc' : e' c' ≠ 0) (hd' : e' d' ≠ 0)
    (ha : (e' a' : Fin 3 → K) ∈ Submodule.span K {o, (e a : Fin 3 → K)})
    (hb : (e' b' : Fin 3 → K) ∈ Submodule.span K {o, (e b : Fin 3 → K)})
    (hc : (e' c' : Fin 3 → K) ∈ Submodule.span K {o, (e c : Fin 3 → K)})
    (hd : (e' d' : Fin 3 → K) ∈ Submodule.span K {o, (e d : Fin 3 → K)}) :
    classicalCrossRatio a b c d = classicalCrossRatio a' b' c' d' := by
  let φ : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
    e.trans ((perspectivityLinearEquiv ho hol hol' e e').trans e'.symm)
  let M : Matrix (Fin 2) (Fin 2) K := LinearMap.toMatrix' φ.toLinearMap
  have hM_mulVec : ∀ x : Fin 2 → K, M.mulVec x = φ x := LinearMap.toMatrix'_mulVec φ.toLinearMap
  have hM_det : M.det ≠ 0 := by
    let N : Matrix (Fin 2) (Fin 2) K := LinearMap.toMatrix' φ.symm.toLinearMap
    have hMN : M * N = 1 := by
      rw [← LinearMap.toMatrix'_comp,
        show φ.toLinearMap.comp φ.symm.toLinearMap = LinearMap.id from
          LinearMap.ext fun x ↦ by simp, LinearMap.toMatrix'_id]
    intro h0
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  obtain ⟨la, hla, ha_eq⟩ := exists_nonzero_smul_perspectivity ho hol hol' e e' ha' ha
  obtain ⟨lb, hlb, hb_eq⟩ := exists_nonzero_smul_perspectivity ho hol hol' e e' hb' hb
  obtain ⟨lc, hlc, hc_eq⟩ := exists_nonzero_smul_perspectivity ho hol hol' e e' hc' hc
  obtain ⟨ld, hld, hd_eq⟩ := exists_nonzero_smul_perspectivity ho hol hol' e e' hd' hd
  rw [show a' = la • M.mulVec a by simpa [φ, hM_mulVec] using ha_eq,
    show b' = lb • M.mulVec b by simpa [φ, hM_mulVec] using hb_eq,
    show c' = lc • M.mulVec c by simpa [φ, hM_mulVec] using hc_eq,
    show d' = ld • M.mulVec d by simpa [φ, hM_mulVec] using hd_eq,
    classicalCrossRatio_scale_invariant _ _ _ _ hla hlb hlc hld,
    classicalCrossRatio_matrix_invariant hM_det]

/-- Concrete real evaluation witnessing `classicalCrossRatio` on four vectors in `ℝ²`. -/
theorem classicalCrossRatio_example_real :
    classicalCrossRatio (![1, 0] : Fin 2 → ℝ) ![0, 1] ![1, 1] ![2, 1] = 2 := by
  simp [classicalCrossRatio_def, Projectivization.detFinTwo_def]

end ClassicalCrossRatio

/-! ### 2. Tropical Determinant and Tropical Cross-Ratio Candidate -/

section TropicalCrossRatio

/-- Tropical determinant of an `n × n` matrix over `MaxTropical (WithBot ℝ)`, realized as
`Matrix.permanent`. -/
noncomputable def tropDet {n : ℕ} (X : Matrix (Fin n) (Fin n) (MaxTropical (WithBot ℝ))) :
    MaxTropical (WithBot ℝ) :=
  Matrix.permanent X

/-- Explicit defining formula for `tropDet`. -/
theorem tropDet_def {n : ℕ} (X : Matrix (Fin n) (Fin n) (MaxTropical (WithBot ℝ))) :
    tropDet X = Matrix.permanent X := by rfl

/-- Row-indexed expansion `tropDet X = ∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)`. -/
theorem tropDet_eq_sum_row {n : ℕ} (X : Matrix (Fin n) (Fin n) (MaxTropical (WithBot ℝ))) :
    tropDet X = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, X i (σ i) := by
  rw [tropDet_def, ← Matrix.permanent_transpose, Matrix.permanent]; rfl

/-- Embed a real `n × n` matrix into `Matrix (Fin n) (Fin n) (MaxTropical (WithBot ℝ))`. -/
def ofRealMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (MaxTropical (WithBot ℝ)) :=
  X.map fun r ↦ MaxTropical.trop (r : WithBot ℝ)

/-- Entrywise evaluation of `ofRealMatrix`. -/
@[simp]
theorem ofRealMatrix_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ofRealMatrix X i j = MaxTropical.trop (X i j : WithBot ℝ) := by rfl

/-- Finite-entry tropical determinant of a real `n × n` matrix, equal to the maximum over
permutations `σ ∈ S_n` of `∑ i, X i (σ i)`. -/
noncomputable def finTropDet {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, X i (σ i)

/-- Explicit defining formula for `finTropDet`. -/
theorem finTropDet_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    finTropDet X =
      Finset.univ.sup' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, X i (σ i) :=
  by rfl

private lemma withBot_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : WithBot ℝ) = ∑ i ∈ s, (f i : WithBot ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WithBot.coe_add, ih]

private lemma withBot_coe_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    ((s.sup' hs f : ℝ) : WithBot ℝ) = s.sup fun i ↦ (f i : WithBot ℝ) := by
  rw [← Finset.sup'_eq_sup hs]
  exact Finset.apply_sup'_eq_sup'_comp hs (f := f) (g := fun r : ℝ ↦ (r : WithBot ℝ))
    (fun a b ↦ WithBot.coe_max a b)

/-- `tropDet` of a lifted real matrix equals `MaxTropical.trop` of `finTropDet`. -/
theorem tropDet_ofRealMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    tropDet (ofRealMatrix X) = MaxTropical.trop (finTropDet X : WithBot ℝ) := by
  rw [tropDet_eq_sum_row, finTropDet_def, withBot_coe_sup', MaxTropical.Finset.trop_sup]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [ofRealMatrix_apply]
  rw [← MaxTropical.trop_sum, ← withBot_coe_sum]

/-- Unwrapping `tropDet` of a lifted real matrix recovers `finTropDet X` in `WithBot ℝ`. -/
theorem untrop_tropDet_ofRealMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    MaxTropical.untrop (tropDet (ofRealMatrix X)) = (finTropDet X : WithBot ℝ) := by
  rw [tropDet_ofRealMatrix, MaxTropical.untrop_trop]

private lemma perm_fin_two_eq (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rcases h01 (σ 0) with h0 | h0
  · left
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · exact h0
    · rcases h01 (σ 1) with h1 | h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      · exact h1
  · right
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · simpa using h0
    · rcases h01 (σ 1) with h1 | h1
      · simpa using h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)

/-- Explicit `2 × 2` formula for `finTropDet`. -/
theorem finTropDet_fin_two (X : Matrix (Fin 2) (Fin 2) ℝ) :
    finTropDet X = max (X 0 0 + X 1 1) (X 0 1 + X 1 0) := by
  rw [finTropDet_def]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro σ _
    rcases perm_fin_two_eq σ with rfl | rfl <;> simp [Fin.sum_univ_two]
  · refine max_le ?_ ?_
    · exact le_trans (by simp [Fin.sum_univ_two])
        (Finset.le_sup' (f := fun σ : Equiv.Perm (Fin 2) ↦ ∑ i : Fin 2, X i (σ i))
          (Finset.mem_univ (1 : Equiv.Perm (Fin 2))))
    · exact le_trans (by simp [Fin.sum_univ_two])
        (Finset.le_sup' (f := fun σ : Equiv.Perm (Fin 2) ↦ ∑ i : Fin 2, X i (σ i))
          (Finset.mem_univ (Equiv.swap (0 : Fin 2) 1)))

/-- A square matrix over `MaxTropical (WithBot ℝ)` is *tropically singular* if `tropDet X = 0` or
at least two distinct permutations in `Equiv.Perm (Fin n)` attain the maximum `tropDet X`. -/
def IsTropicallySingular {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (MaxTropical (WithBot ℝ))) : Prop :=
  tropDet X = 0 ∨
    ∃ σ₁ σ₂ : Equiv.Perm (Fin n), σ₁ ≠ σ₂ ∧
      (∏ i : Fin n, X i (σ₁ i)) = tropDet X ∧
      (∏ i : Fin n, X i (σ₂ i)) = tropDet X

/-- Explicit defining characterization of `IsTropicallySingular`. -/
theorem isTropicallySingular_def {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (MaxTropical (WithBot ℝ))) :
    IsTropicallySingular X =
      (tropDet X = 0 ∨
        ∃ σ₁ σ₂ : Equiv.Perm (Fin n), σ₁ ≠ σ₂ ∧
          (∏ i : Fin n, X i (σ₁ i)) = tropDet X ∧
          (∏ i : Fin n, X i (σ₂ i)) = tropDet X) := by rfl

/-- A finite real `2 × 2` matrix is tropically singular iff its two diagonal sums coincide. -/
theorem isTropicallySingular_ofRealMatrix_fin_two_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsTropicallySingular (ofRealMatrix X) ↔ X 0 0 + X 1 1 = X 0 1 + X 1 0 := by
  have hne0 : tropDet (ofRealMatrix X) ≠ 0 := by
    rw [tropDet_ofRealMatrix]
    intro h
    exact WithBot.coe_ne_bot (congrArg MaxTropical.untrop h)
  have hprod : ∀ σ : Equiv.Perm (Fin 2),
      (∏ i : Fin 2, ofRealMatrix X i (σ i)) =
        MaxTropical.trop ((X 0 (σ 0) + X 1 (σ 1) : ℝ) : WithBot ℝ) := fun σ ↦ by
    simp only [Fin.prod_univ_two, ofRealMatrix_apply, ← MaxTropical.trop_add, ← WithBot.coe_add]
  constructor
  · rintro (h0 | ⟨σ₁, σ₂, hne, h1, h2⟩)
    · exact absurd h0 hne0
    · rw [hprod, tropDet_ofRealMatrix, finTropDet_fin_two, MaxTropical.trop_inj_iff,
        WithBot.coe_eq_coe] at h1 h2
      rcases perm_fin_two_eq σ₁ with rfl | rfl <;> rcases perm_fin_two_eq σ₂ with rfl | rfl
      · exact absurd rfl hne
      · simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
        exact h1.trans h2.symm
      · simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
        exact h2.trans h1.symm
      · exact absurd rfl hne
  · intro heq
    right
    refine ⟨1, Equiv.swap 0 1, fun h ↦ by simpa using congrArg (fun σ ↦ σ 0) h, ?_, ?_⟩
    · rw [hprod, tropDet_ofRealMatrix, finTropDet_fin_two]; simp [heq]
    · rw [hprod, tropDet_ofRealMatrix, finTropDet_fin_two]; simp [heq]

/-- Tropical `2 × 2` bracket `[a, b]^tr = max (a 0 + b 1) (a 1 + b 0)` for `a, b : Fin 2 → ℝ`. -/
noncomputable def tropBracket (a b : Fin 2 → ℝ) : ℝ :=
  max (a 0 + b 1) (a 1 + b 0)

/-- Explicit defining formula for `tropBracket`. -/
theorem tropBracket_def (a b : Fin 2 → ℝ) :
    tropBracket a b = max (a 0 + b 1) (a 1 + b 0) := by rfl

/-- `tropBracket a b` equals the finite tropical determinant of the matrix with columns `a, b`. -/
theorem tropBracket_eq_finTropDet (a b : Fin 2 → ℝ) :
    tropBracket a b = finTropDet (Matrix.of ![![a 0, b 0], ![a 1, b 1]]) := by
  rw [finTropDet_fin_two, tropBracket_def]; simp [add_comm]

/-- Tropical scalar multiplication on the left shifts `tropBracket` additively. -/
theorem tropBracket_add_left (c : ℝ) (a b : Fin 2 → ℝ) :
    tropBracket (fun i ↦ c + a i) b = c + tropBracket a b := by
  simp only [tropBracket_def, add_assoc, max_add_add_left]

/-- Tropical scalar multiplication on the right shifts `tropBracket` additively. -/
theorem tropBracket_add_right (c : ℝ) (a b : Fin 2 → ℝ) :
    tropBracket a (fun i ↦ c + b i) = c + tropBracket a b := by
  simp only [tropBracket_def]
  rw [show a 0 + (c + b 1) = c + (a 0 + b 1) by ring,
    show a 1 + (c + b 0) = c + (a 1 + b 0) by ring, max_add_add_left]

/-- Candidate tropical cross-ratio
`(a, b; c, d)^tr = ([a, c]^tr + [b, d]^tr) - ([a, d]^tr + [b, c]^tr)`. -/
noncomputable def tropCrossRatio (a b c d : Fin 2 → ℝ) : ℝ :=
  (tropBracket a c + tropBracket b d) - (tropBracket a d + tropBracket b c)

/-- Explicit defining formula for `tropCrossRatio`. -/
theorem tropCrossRatio_def (a b c d : Fin 2 → ℝ) :
    tropCrossRatio a b c d =
      (tropBracket a c + tropBracket b d) - (tropBracket a d + tropBracket b c) := by rfl

/-- Tropical scale invariance of `tropCrossRatio` under tropical scalar shifts `la, lb, lc, ld`. -/
theorem tropCrossRatio_scale_invariant (a b c d : Fin 2 → ℝ) (la lb lc ld : ℝ) :
    tropCrossRatio (fun i ↦ la + a i) (fun i ↦ lb + b i)
      (fun i ↦ lc + c i) (fun i ↦ ld + d i) =
      tropCrossRatio a b c d := by
  simp only [tropCrossRatio_def, tropBracket_add_left, tropBracket_add_right]; ring

/-- Tropical matrix-vector product `M ⊙ a` for `M : Matrix (Fin 2) (Fin 2) ℝ` and `a : Fin 2 → ℝ`.
-/
noncomputable def tropMulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![max (M 0 0 + a 0) (M 0 1 + a 1), max (M 1 0 + a 0) (M 1 1 + a 1)]

/-- Explicit defining formula for `tropMulVec`. -/
theorem tropMulVec_def (M : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) :
    tropMulVec M a = ![max (M 0 0 + a 0) (M 0 1 + a 1), max (M 1 0 + a 0) (M 1 1 + a 1)] := by rfl

/-- First coordinate of `tropMulVec M a`. -/
@[simp]
theorem tropMulVec_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) :
    tropMulVec M a 0 = max (M 0 0 + a 0) (M 0 1 + a 1) := by rfl

/-- Second coordinate of `tropMulVec M a`. -/
@[simp]
theorem tropMulVec_one (M : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) :
    tropMulVec M a 1 = max (M 1 0 + a 0) (M 1 1 + a 1) := by rfl

/-- `tropMulVec M a` agrees with `Matrix.mulVec` over `MaxTropical (WithBot ℝ)`. -/
theorem ofRealMatrix_mulVec_trop (M : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) (i : Fin 2) :
    (ofRealMatrix M).mulVec (fun j ↦ MaxTropical.trop (a j : WithBot ℝ)) i =
      MaxTropical.trop (tropMulVec M a i : WithBot ℝ) := by
  apply MaxTropical.untrop_injective
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ofRealMatrix_apply,
      tropMulVec_zero, tropMulVec_one, ← WithBot.coe_add]

/-- Explicit tropical bracket transformation identity under a `2 × 2` matrix `M`, exhibiting the
two extra diagonal terms arising from the absence of additive cancellation in the tropical
semiring. -/
theorem tropBracket_tropMulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) :
    tropBracket (tropMulVec M a) (tropMulVec M b) =
      max (finTropDet M + tropBracket a b)
        (max (M 0 0 + M 1 0 + a 0 + b 0) (M 0 1 + M 1 1 + a 1 + b 1)) := by
  simp only [tropBracket_def, tropMulVec_zero, tropMulVec_one, finTropDet_fin_two,
    add_max, max_add]
  apply le_antisymm
  · simp only [max_le_iff]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> simp only [le_max_iff]
    · right; left; linarith
    · left; right; right; linarith
    · left; left; left; linarith
    · right; right; linarith
    · right; left; linarith
    · left; right; left; linarith
    · left; left; right; linarith
    · right; right; linarith
  · simp only [max_le_iff]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;> simp only [le_max_iff]
    · left; right; left; linarith
    · right; right; left; linarith
    · right; left; right; linarith
    · left; left; right; linarith
    · left; left; left; linarith
    · left; right; right; linarith

/-- The tropical cross-ratio candidate `tropCrossRatio` is not invariant under tropically
nonsingular `2 × 2` matrices: concrete witness with `M = ![![1, 0], ![0, 1]]` and four nonzero
vectors in `ℝ²`. -/
theorem tropCrossRatio_not_matrix_invariant :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (a b c d : Fin 2 → ℝ),
      ¬ IsTropicallySingular (ofRealMatrix M) ∧
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      tropCrossRatio a b c d ≠
        tropCrossRatio (tropMulVec M a) (tropMulVec M b) (tropMulVec M c) (tropMulVec M d) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
  let a : Fin 2 → ℝ := ![1, 1]
  let b : Fin 2 → ℝ := ![2, 0]
  let c : Fin 2 → ℝ := ![0, 2]
  let d : Fin 2 → ℝ := ![4, 0]
  refine ⟨M, a, b, c, d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTropicallySingular_ofRealMatrix_fin_two_iff]; simp [M]
  · intro h; have h0 := congrFun h 0; norm_num [a] at h0
  · intro h; have h0 := congrFun h 0; norm_num [b] at h0
  · intro h; have h1 := congrFun h 1; norm_num [c] at h1
  · intro h; have h0 := congrFun h 0; norm_num [d] at h0
  · have h1 : tropCrossRatio a b c d = -2 := by
      simp [tropCrossRatio_def, tropBracket_def, a, b, c, d]; norm_num
    have h2 : tropCrossRatio (tropMulVec M a) (tropMulVec M b)
        (tropMulVec M c) (tropMulVec M d) = -1 := by
      simp [tropCrossRatio_def, tropBracket_def, tropMulVec_zero, tropMulVec_one, M, a, b, c, d]
      norm_num
    rw [h1, h2]; norm_num

end TropicalCrossRatio

/-! ### 3. Ordered Blueprints, Tropical Lattice Points, and Valuation Lattices -/

section OrderedBlueprints

/-- An ordered semiring `(R, +, *, ≤)` in the sense of Baker–Lorscheid: a semiring equipped with a
partial order compatible with both addition and multiplication. -/
structure OrderedSemiring (R : Type*) [Semiring R] where
  /-- The underlying partial order on `R`. -/
  order : PartialOrder R
  /-- Addition preserves the partial order in both arguments. -/
  add_le_add : ∀ {x y z t : R}, order.le x y → order.le z t → order.le (x + z) (y + t)
  /-- Multiplication preserves the partial order in both arguments. -/
  mul_le_mul : ∀ {x y z t : R}, order.le x y → order.le z t → order.le (x * z) (y * t)

/-- The discrete (equality) ordered semiring structure on any semiring `R`. -/
def OrderedSemiring.discrete (R : Type*) [Semiring R] : OrderedSemiring R where
  order := {
    le := Eq, lt := fun _ _ ↦ False, le_refl := fun _ ↦ rfl,
    le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂,
    lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun ⟨h, h'⟩ ↦ h' h.symm⟩,
    le_antisymm := fun _ _ h _ ↦ h
  }
  add_le_add := fun h₁ h₂ ↦ by subst h₁; subst h₂; rfl
  mul_le_mul := fun h₁ h₂ ↦ by subst h₁; subst h₂; rfl

/-- Over any ring `R` (with additive inverses), every `OrderedSemiring` partial order is
necessarily discrete. -/
theorem OrderedSemiring.eq_of_le_of_ring {R : Type*} [Ring R] (O : OrderedSemiring R)
    {x y : R} (h : O.order.le x y) : x = y := by
  have h0 : O.order.le 0 (y - x) := by
    simpa [sub_eq_add_neg] using O.add_le_add h (O.order.le_refl (-x))
  have hneg : O.order.le 0 (x - y) := by
    simpa [sub_eq_add_neg, add_comm] using O.mul_le_mul (O.order.le_refl (-1 : R)) h0
  have hyx : O.order.le y x := by
    simpa [sub_add_cancel] using O.add_le_add hneg (O.order.le_refl y)
  exact O.order.le_antisymm x y h hyx

/-- Nontrivial ordered semiring structure on `MaxTropical (WithBot ℝ)` with its standard order. -/
noncomputable def OrderedSemiring.ofMaxTropicalWithBot :
    OrderedSemiring (MaxTropical (WithBot ℝ)) where
  order := inferInstance
  add_le_add := fun h₁ h₂ ↦ max_le_max h₁ h₂
  mul_le_mul := fun h₁ h₂ ↦
    MaxTropical.untrop_le_iff.mp (_root_.add_le_add (MaxTropical.untrop_le_iff.mpr h₁)
      (MaxTropical.untrop_le_iff.mpr h₂))

/-- An ordered blueprint `B = (B^•, B^+, ≤)` in the sense of Baker–Lorscheid: an ordered semiring
`(B^+, ≤)` together with a multiplicative submonoid `B^• ⊆ B^+` containing `0` and `1` that
generates `B^+` as a semiring. -/
structure OrderedBlueprint (B_add : Type*) [Semiring B_add] where
  /-- The ordered semiring structure `(B^+, ≤)`. -/
  addSemiring : OrderedSemiring B_add
  /-- The multiplicative submonoid `B^• ⊆ B^+` (containing `1`). -/
  mulSet : Submonoid B_add
  /-- Zero belongs to `B^•`. -/
  zero_mem : (0 : B_add) ∈ mulSet
  /-- `B^•` generates `B^+` as a semiring. -/
  closure_eq_top : Subsemiring.closure (mulSet : Set B_add) = ⊤

/-- An ordered bluefield is an ordered blueprint with `B^• = (B^+)^× ∪ {0}`. -/
structure OrderedBluefield (B_add : Type*) [Semiring B_add] extends OrderedBlueprint B_add where
  /-- Characterization `B^• = (B^+)^× ∪ {0}`. -/
  mem_mulSet_iff : ∀ x : B_add, x ∈ mulSet ↔ IsUnit x ∨ x = 0

/-- Any semifield equipped with an `OrderedSemiring` structure forms an ordered bluefield with
`B^• = ⊤`. -/
def OrderedBluefield.ofSemifield {S : Type*} [Semifield S] (O : OrderedSemiring S) :
    OrderedBluefield S where
  addSemiring := O
  mulSet := ⊤
  zero_mem := trivial
  closure_eq_top := eq_top_iff.mpr fun x _ ↦ Subsemiring.subset_closure (Set.mem_univ x)
  mem_mulSet_iff x := by
    simp only [Submonoid.mem_top, true_iff]
    by_cases hx : x = 0
    · exact Or.inr hx
    · exact Or.inl (isUnit_iff_ne_zero.mpr hx)

/-- The tropical semifield `MaxTropical (WithBot ℝ)` with its standard order forms a nontrivial
ordered bluefield. -/
noncomputable def OrderedBluefield.ofMaxTropicalWithBot :
    OrderedBluefield (MaxTropical (WithBot ℝ)) :=
  OrderedBluefield.ofSemifield OrderedSemiring.ofMaxTropicalWithBot

/-- The real field `ℝ` with the discrete partial order forms an ordered bluefield. -/
noncomputable def OrderedBluefield.ofReal : OrderedBluefield ℝ :=
  OrderedBluefield.ofSemifield (OrderedSemiring.discrete ℝ)

/-- The signed ordered bluefield `({-1, 0, 1}, ℤ, =)`, witnessing an ordered bluefield with a
proper multiplicative subset `B^• ⊊ B^+`. -/
def OrderedBluefield.ofIntSign : OrderedBluefield ℤ where
  addSemiring := OrderedSemiring.discrete ℤ
  mulSet := {
    carrier := {x : ℤ | x = -1 ∨ x = 0 ∨ x = 1}
    one_mem' := Or.inr (Or.inr rfl)
    mul_mem' := by rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
  }
  zero_mem := Or.inr (Or.inl rfl)
  closure_eq_top := by
    refine eq_top_iff.mpr fun n hn ↦ ?_
    clear hn
    have h1 : (1 : ℤ) ∈ Subsemiring.closure {x : ℤ | x = -1 ∨ x = 0 ∨ x = 1} :=
      Subsemiring.subset_closure (Or.inr (Or.inr rfl))
    have hm1 : (-1 : ℤ) ∈ Subsemiring.closure {x : ℤ | x = -1 ∨ x = 0 ∨ x = 1} :=
      Subsemiring.subset_closure (Or.inl rfl)
    induction n using Int.induction_on with
    | zero => exact zero_mem _
    | succ k ih => exact add_mem ih h1
    | pred k ih => rw [show (-↑k - 1 : ℤ) = -↑k + (-1) by ring]; exact add_mem ih hm1
  mem_mulSet_iff x := by
    change (x = -1 ∨ x = 0 ∨ x = 1) ↔ IsUnit x ∨ x = 0
    rw [Int.isUnit_iff]; tauto

end OrderedBlueprints

section TropicalAndValuationLattices

/-- The diagonal integer subgroup `ℤ · (1, …, 1) ⊆ ℤ^d`. -/
def diagIntSubgroup (d : ℕ) : AddSubgroup (Fin d → ℤ) where
  carrier := {v | ∃ c : ℤ, ∀ i : Fin d, v i = c}
  add_mem' := by rintro u v ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨c₁ + c₂, fun i ↦ by simp [h₁ i, h₂ i]⟩
  zero_mem' := ⟨0, fun _ ↦ rfl⟩
  neg_mem' := by rintro u ⟨c, h⟩; exact ⟨-c, fun i ↦ by simp [h i]⟩

/-- Membership characterization for `diagIntSubgroup d`. -/
@[simp]
theorem mem_diagIntSubgroup_iff {d : ℕ} (v : Fin d → ℤ) :
    v ∈ diagIntSubgroup d ↔ ∃ c : ℤ, ∀ i : Fin d, v i = c := by rfl

/-- A tropical lattice point in `𝕋ℙ^{d-1}`, represented as a coset in `ℤ^d / ℤ · (1, …, 1)`. -/
def TropicalLatticePoint (d : ℕ) : Type :=
  (Fin d → ℤ) ⧸ diagIntSubgroup d

/-- Canonical projection `ℤ^d → TropicalLatticePoint d`. -/
def TropicalLatticePoint.mk {d : ℕ} (x : Fin d → ℤ) : TropicalLatticePoint d :=
  QuotientAddGroup.mk x

/-- Two integer vectors represent the same tropical lattice point iff they differ by a constant
integer shift. -/
theorem TropicalLatticePoint.mk_eq_mk_iff {d : ℕ} (x y : Fin d → ℤ) :
    TropicalLatticePoint.mk x = TropicalLatticePoint.mk y ↔
      ∃ c : ℤ, ∀ i : Fin d, y i = x i + c := by
  change QuotientAddGroup.mk x = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq, mem_diagIntSubgroup_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun i ↦ by have hi := hc i; simp only [Pi.add_apply, Pi.neg_apply] at hi; linarith⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun i ↦ by have hi := hc i; simp only [Pi.add_apply, Pi.neg_apply]; linarith⟩

/-- Adding a constant integer shift to every coordinate preserves the tropical lattice point. -/
@[simp]
theorem TropicalLatticePoint.mk_add_const {d : ℕ} (x : Fin d → ℤ) (c : ℤ) :
    TropicalLatticePoint.mk (fun i ↦ x i + c) = TropicalLatticePoint.mk x := by
  rw [TropicalLatticePoint.mk_eq_mk_iff]; exact ⟨-c, fun i ↦ by ring⟩

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

private def scaleLinearMap {d : ℕ} (c : K) : (Fin d → K) →ₗ[R] (Fin d → K) where
  toFun := fun v ↦ c • v
  map_add' := fun _ _ ↦ smul_add c _ _
  map_smul' := fun r v ↦ by ext i; simp [Algebra.smul_def]; ring

/-- Scale an `R`-submodule `Λ ⊆ K^d` by `c : K`. -/
def scaleLattice {d : ℕ} (c : K) (Λ : Submodule R (Fin d → K)) : Submodule R (Fin d → K) :=
  Λ.map (scaleLinearMap (R := R) c)

/-- Membership in `scaleLattice c Λ`. -/
@[simp]
theorem mem_scaleLattice_iff {d : ℕ} (c : K) (Λ : Submodule R (Fin d → K)) (v : Fin d → K) :
    v ∈ scaleLattice c Λ ↔ ∃ w ∈ Λ, c • w = v := by
  simp [scaleLattice, scaleLinearMap]

/-- Scaling a lattice by `1` is the identity. -/
@[simp]
theorem scaleLattice_one {d : ℕ} (Λ : Submodule R (Fin d → K)) : scaleLattice (1 : K) Λ = Λ := by
  ext v; simp

/-- Scaling a lattice respects multiplication in `K`. -/
theorem scaleLattice_mul {d : ℕ} (c₁ c₂ : K) (Λ : Submodule R (Fin d → K)) :
    scaleLattice (c₁ * c₂) Λ = scaleLattice c₁ (scaleLattice c₂ Λ) := by
  ext v; simp only [mem_scaleLattice_iff]
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨c₂ • w, ⟨w, hw, rfl⟩, by rw [← mul_smul, h]⟩,
    fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨w, hw, by rw [mul_smul, h]⟩⟩

/-- Scaling a lattice is monotone with respect to submodule inclusion. -/
theorem scaleLattice_mono {d : ℕ} (c : K) {Λ₁ Λ₂ : Submodule R (Fin d → K)} (h : Λ₁ ≤ Λ₂) :
    scaleLattice c Λ₁ ≤ scaleLattice c Λ₂ := by
  intro v hv; rw [mem_scaleLattice_iff] at hv ⊢
  rcases hv with ⟨w, hw, rfl⟩; exact ⟨w, h hw, rfl⟩

/-- An `R`-submodule `Λ ⊆ K^d` is a *valuation lattice* if it is generated over `R` by a `K`-basis
of `K^d`. -/
def IsValuationLattice {d : ℕ} (Λ : Submodule R (Fin d → K)) : Prop :=
  ∃ b : Module.Basis (Fin d) K (Fin d → K), Λ = Submodule.span R (Set.range b)

/-- Scaling a valuation lattice by a unit `c ∈ Kˣ` yields a valuation lattice. -/
theorem IsValuationLattice.scale {d : ℕ} {Λ : Submodule R (Fin d → K)}
    (hΛ : IsValuationLattice Λ) (c : Kˣ) : IsValuationLattice (scaleLattice (c : K) Λ) := by
  rcases hΛ with ⟨b, rfl⟩
  refine ⟨b.unitsSMul (fun _ ↦ c), ?_⟩
  rw [show scaleLattice (c : K) (Submodule.span R (Set.range b)) =
      Submodule.span R ((scaleLinearMap (R := R) (c : K)) '' Set.range b) from
    Submodule.map_span _ _]
  congr 1; ext u; simp [scaleLinearMap, Module.Basis.unitsSMul_apply, Units.smul_def]

/-- Two `R`-lattices in `K^d` are *equivalent* if one is a nonzero `K`-scalar multiple of the
other. -/
def ValuationLatticeEquiv {d : ℕ} (Λ₁ Λ₂ : Submodule R (Fin d → K)) : Prop :=
  ∃ c : Kˣ, scaleLattice (c : K) Λ₁ = Λ₂

/-- `ValuationLatticeEquiv` is an equivalence relation on `R`-submodules of `K^d`. -/
theorem valuationLatticeEquiv_equivalence (d : ℕ) :
    Equivalence (@ValuationLatticeEquiv R K _ _ _ d) where
  refl Λ := ⟨1, scaleLattice_one Λ⟩
  symm := by
    rintro Λ₁ Λ₂ ⟨c, rfl⟩
    exact ⟨c⁻¹, by rw [← scaleLattice_mul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero,
      scaleLattice_one]⟩
  trans := by
    rintro Λ₁ Λ₂ Λ₃ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₂ * c₁, by rw [Units.val_mul, scaleLattice_mul]⟩

/-- Two `R`-lattices `Λ₁, Λ₂ ⊆ K^d` are *adjacent* with respect to a uniformizer `t : R` if they
admit equivalent representatives `Λ₁', Λ₂'` satisfying `t • Λ₂' ≤ Λ₁' ≤ Λ₂'`. -/
def ValuationLatticeAdjacent {d : ℕ} (t : R) (Λ₁ Λ₂ : Submodule R (Fin d → K)) : Prop :=
  ∃ Λ₁' Λ₂' : Submodule R (Fin d → K),
    ValuationLatticeEquiv Λ₁ Λ₁' ∧ ValuationLatticeEquiv Λ₂ Λ₂' ∧
    scaleLattice (algebraMap R K t) Λ₂' ≤ Λ₁' ∧ Λ₁' ≤ Λ₂'

/-- `ValuationLatticeAdjacent` is invariant under lattice equivalence in both arguments. -/
theorem ValuationLatticeAdjacent.congr {d : ℕ} {t : R} {Λ₁ Λ₂ M₁ M₂ : Submodule R (Fin d → K)}
    (h1 : ValuationLatticeEquiv Λ₁ M₁) (h2 : ValuationLatticeEquiv Λ₂ M₂)
    (hadj : ValuationLatticeAdjacent t Λ₁ Λ₂) : ValuationLatticeAdjacent t M₁ M₂ := by
  rcases hadj with ⟨Λ₁', Λ₂', e1, e2, hle1, hle2⟩
  have eqv := valuationLatticeEquiv_equivalence (R := R) (K := K) d
  exact ⟨Λ₁', Λ₂', eqv.trans (eqv.symm h1) e1, eqv.trans (eqv.symm h2) e2, hle1, hle2⟩

/-- Adjacency of valuation lattices is symmetric whenever `algebraMap R K t ≠ 0`, defining an
undirected graph on lattice equivalence classes (the 1-skeleton of the Bruhat–Tits building). -/
theorem ValuationLatticeAdjacent.symm {d : ℕ} {t : R} (ht : algebraMap R K t ≠ 0)
    {Λ₁ Λ₂ : Submodule R (Fin d → K)} (hadj : ValuationLatticeAdjacent t Λ₁ Λ₂) :
    ValuationLatticeAdjacent t Λ₂ Λ₁ := by
  rcases hadj with ⟨Λ₁', Λ₂', e1, e2, hle1, hle2⟩
  have eqv := valuationLatticeEquiv_equivalence (R := R) (K := K) d
  exact ⟨scaleLattice (algebraMap R K t) Λ₂', Λ₁',
    eqv.trans e2 ⟨Units.mk0 (algebraMap R K t) ht, rfl⟩, e1,
    scaleLattice_mono (algebraMap R K t) hle2, hle1⟩

private lemma mem_span_diag_basis_fin_two (a₀ a₁ : Kˣ) (v : Fin 2 → K) :
    v ∈ Submodule.span R (Set.range ((Pi.basisFun K (Fin 2)).unitsSMul ![a₀, a₁])) ↔
      (∃ r₀ : R, algebraMap R K r₀ * (a₀ : K) = v 0) ∧
      (∃ r₁ : R, algebraMap R K r₁ * (a₁ : K) = v 1) := by
  set b := (Pi.basisFun K (Fin 2)).unitsSMul ![a₀, a₁]
  have hb00 : b 0 0 = (a₀ : K) := by simp [b, Module.Basis.unitsSMul_apply, Units.smul_def]
  have hb01 : b 0 1 = 0 := by simp [b, Module.Basis.unitsSMul_apply]
  have hb10 : b 1 0 = 0 := by simp [b, Module.Basis.unitsSMul_apply]
  have hb11 : b 1 1 = (a₁ : K) := by simp [b, Module.Basis.unitsSMul_apply, Units.smul_def]
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      fin_cases i
      · exact ⟨⟨1, by simp [hb00]⟩, ⟨0, by simp [hb01]⟩⟩
      · exact ⟨⟨0, by simp [hb10]⟩, ⟨1, by simp [hb11]⟩⟩
    | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩; rcases hy with ⟨⟨s₀, hs₀⟩, ⟨s₁, hs₁⟩⟩
      exact ⟨⟨r₀ + s₀, by simp [add_mul, hr₀, hs₀]⟩, ⟨r₁ + s₁, by simp [add_mul, hr₁, hs₁]⟩⟩
    | smul r x _ hx =>
      rcases hx with ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
      exact ⟨⟨r * r₀, by simp [mul_assoc, hr₀, Algebra.smul_def]⟩,
        ⟨r * r₁, by simp [mul_assoc, hr₁, Algebra.smul_def]⟩⟩
  · rintro ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
    have hv_eq : v = r₀ • b 0 + r₁ • b 1 := by
      ext i; fin_cases i
      · simp [hb00, hb10, Algebra.smul_def, hr₀]
      · simp [hb01, hb11, Algebra.smul_def, hr₁]
    rw [hv_eq]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Over any commutative ring `R` with fraction field `K` and irreducible element `t` (in
particular, any discrete valuation ring with uniformizer `t`), there exist two inequivalent
adjacent valuation lattices in `K²`. -/
theorem exists_adjacent_not_equiv_lattices
    [IsFractionRing R K] {t : R} (ht : Irreducible t) :
    ∃ Λ₁ Λ₂ : Submodule R (Fin 2 → K),
      IsValuationLattice Λ₁ ∧ IsValuationLattice Λ₂ ∧
      ValuationLatticeAdjacent t Λ₁ Λ₂ ∧ ¬ ValuationLatticeEquiv Λ₁ Λ₂ := by
  have htK : algebraMap R K t ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ht.ne_zero
  let tu : Kˣ := Units.mk0 (algebraMap R K t) htK
  let e₁ := (Pi.basisFun K (Fin 2)).unitsSMul ![tu, (1 : Kˣ)]
  let e₂ := (Pi.basisFun K (Fin 2)).unitsSMul ![(1 : Kˣ), (1 : Kˣ)]
  let Λ₁ : Submodule R (Fin 2 → K) := Submodule.span R (Set.range e₁)
  let Λ₂ : Submodule R (Fin 2 → K) := Submodule.span R (Set.range e₂)
  refine ⟨Λ₁, Λ₂, ⟨e₁, rfl⟩, ⟨e₂, rfl⟩, ?_, ?_⟩
  · have eqv := valuationLatticeEquiv_equivalence (R := R) (K := K) 2
    refine ⟨Λ₁, Λ₂, eqv.refl _, eqv.refl _, ?_, ?_⟩
    · intro v hv; rw [mem_scaleLattice_iff] at hv; rcases hv with ⟨w, hw, rfl⟩
      rw [mem_span_diag_basis_fin_two] at hw ⊢; rcases hw with ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
      exact ⟨⟨r₀, by simp [tu, ← hr₀, mul_comm]⟩, ⟨t * r₁, by simp [← hr₁]⟩⟩
    · intro v hv; rw [mem_span_diag_basis_fin_two] at hv ⊢; rcases hv with ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
      exact ⟨⟨r₀ * t, by simpa [tu] using hr₀⟩, ⟨r₁, hr₁⟩⟩
  · rintro ⟨c, hc⟩
    have hv1 : (![0, 1] : Fin 2 → K) ∈ Λ₁ :=
      (mem_span_diag_basis_fin_two tu 1 _).mpr ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
    have hc1 : (c : K) • (![0, 1] : Fin 2 → K) ∈ Λ₂ := by
      rw [← hc, mem_scaleLattice_iff]; exact ⟨![0, 1], hv1, rfl⟩
    obtain ⟨r, hr⟩ := ((mem_span_diag_basis_fin_two 1 1 _).mp hc1).2
    simp only [Units.val_one, mul_one, Pi.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul] at hr
    have he0 : (![1, 0] : Fin 2 → K) ∈ Λ₂ :=
      (mem_span_diag_basis_fin_two 1 1 _).mpr ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    rw [← hc, mem_scaleLattice_iff] at he0; rcases he0 with ⟨w, hw, hw_eq⟩
    obtain ⟨u0, hu0⟩ := ((mem_span_diag_basis_fin_two tu 1 _).mp hw).1
    have hcw0 : (c : K) * w 0 = 1 := by simpa using congrFun hw_eq 0
    have hrt : r * (u0 * t) = 1 := by
      apply IsFractionRing.injective R K
      rw [map_mul, map_mul, map_one, hr, ← hcw0, ← hu0]; simp [tu]
    exact ht.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r * u0, by linear_combination hrt⟩)

end TropicalAndValuationLattices

end Papers.arxiv_2108_01918
