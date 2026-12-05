module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Hakoniemi, "Monomial-size vs.
   Bit-complexity in Sums-of-Squares and Polynomial Calculus", arXiv:2105.07525,
   https://arxiv.org/abs/2105.07525. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Hyperplane Separation for Convex Cones and PSD Gram Factorization

This module provides two standard finite-dimensional convex/linear algebra tools used in
`arXiv:2105.07525` (Sections 3, 6, and 7):

1. **Hyperplane separation through the origin** (Section 3, p. 5): in any finite-dimensional real
   vector space `V`, given a convex cone `C` (containing `0`) and a nonempty convex set `D`
   disjoint from `C`, there exists a nonzero linear functional `L : V →ₗ[ℝ] ℝ` such that
   `L c ≥ 0` for all `c ∈ C` and `L d ≤ 0` for all `d ∈ D`. No closedness assumption on `C` is
   required.
2. **Real PSD Gram factorization** (Section 6, p. 8): every finite real positive semidefinite
   matrix `M` admits a factorization `M i j = ∑ u, U u i * U u j`.

## Main results

* `Papers.arxiv_2105_07525.exists_linearMap_separating_cone_convex`: hyperplane separation of a
  convex cone and a disjoint nonempty convex set in a finite-dimensional real vector space.
* `Papers.arxiv_2105_07525.posSemidef_exists_gram_sum`: Gram sum factorization of a real
  positive semidefinite matrix.
-/

public section

namespace Papers.arxiv_2105_07525

open Set
open scoped Pointwise

section Separation

/-- In a finite-dimensional real normed space `V`, if a nonempty convex set `K` does not contain
`0`, then there is a nonzero linear functional `L : V →ₗ[ℝ] ℝ` with `0 ≤ L x` for all `x ∈ K`. -/
private theorem exists_nonzero_linearMap_nonneg_of_zero_notMem_normed
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (hKconv : Convex ℝ K) (hKne : K.Nonempty) (h0 : (0 : V) ∉ K) :
    ∃ L : V →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∀ x ∈ K, 0 ≤ L x := by
  by_cases hspan : affineSpan ℝ K = ⊤
  · have hint : (interior K).Nonempty :=
      (hKconv.interior_nonempty_iff_affineSpan_eq_top).2 hspan
    have h0int : (0 : V) ∉ interior K := fun h => h0 (interior_subset h)
    obtain ⟨f, hfne, hfle⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hKconv h0int hint
    refine ⟨-f.toLinearMap, ?_, fun x hx => ?_⟩
    · intro hneg
      apply hfne
      ext x
      have h0x := LinearMap.congr_fun hneg x
      simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, LinearMap.zero_apply,
        neg_eq_zero] at h0x
      exact h0x
    · have := hfle x hx
      simp only [map_zero] at this
      simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe]
      linarith
  · obtain ⟨x₀, hx₀⟩ := hKne
    let W : Submodule ℝ V := (affineSpan ℝ K).direction
    have hWtop : W ≠ ⊤ := by
      intro hW
      apply hspan
      ext y
      simp only [AffineSubspace.mem_top, iff_true]
      have hsub : y - x₀ ∈ W := hW ▸ Submodule.mem_top
      have hmem : (y - x₀) +ᵥ x₀ ∈ affineSpan ℝ K :=
        AffineSubspace.vadd_mem_of_mem_direction hsub (subset_affineSpan ℝ K hx₀)
      simpa [vadd_eq_add] using hmem
    obtain ⟨L, hLne, hLW⟩ : ∃ L : V →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∀ w ∈ W, L w = 0 := by
      obtain ⟨v, hv⟩ : ∃ v : V, v ∉ W := by
        by_contra h
        push Not at h
        exact hWtop (Submodule.eq_top_iff'.2 h)
      have hv0 : Submodule.Quotient.mk (p := W) v ≠ 0 := by
        rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
      let b := Module.Basis.ofVectorSpace ℝ (V ⧸ W)
      have hrepr : b.repr (Submodule.Quotient.mk (p := W) v) ≠ 0 := by
        intro h0r
        exact hv0 (b.repr.injective (h0r.trans (map_zero b.repr).symm))
      obtain ⟨j, hj⟩ : ∃ j, b.repr (Submodule.Quotient.mk (p := W) v) j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hrepr (Finsupp.ext hall)
      let φ : (V ⧸ W) →ₗ[ℝ] ℝ := (Finsupp.lapply j).comp b.repr.toLinearMap
      refine ⟨φ.comp W.mkQ, ?_, fun w hw => by
        simp [LinearMap.comp_apply, (Submodule.Quotient.mk_eq_zero W).2 hw]⟩
      intro h0L
      have := LinearMap.congr_fun h0L v
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, φ, LinearEquiv.coe_coe,
        Finsupp.lapply_apply] at this
      exact hj this
    have hconst : ∀ x ∈ K, L x = L x₀ := fun x hx => by
      have hdiff : x - x₀ ∈ W :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hx) (subset_affineSpan ℝ K hx₀)
      have := hLW (x - x₀) hdiff
      rw [map_sub, sub_eq_zero] at this
      exact this
    rcases le_total 0 (L x₀) with hge | hle
    · exact ⟨L, hLne, fun x hx => by rw [hconst x hx]; exact hge⟩
    · refine ⟨-L, by simpa using hLne, fun x hx => ?_⟩
      simp only [LinearMap.neg_apply, hconst x hx]
      linarith

/-- **Hyperplane separation for a convex cone and a disjoint convex set** (Section 3, p. 5 of
`arXiv:2105.07525`): in a finite-dimensional real vector space `V`, if `C` is a convex cone
containing `0` (`c₁, c₂ ∈ C → c₁ + c₂ ∈ C` and `0 ≤ t → c ∈ C → t • c ∈ C`) and `D` is a
nonempty convex set disjoint from `C`, then there is a nonzero linear functional `L : V →ₗ[ℝ] ℝ`
with `0 ≤ L c` for all `c ∈ C` and `L d ≤ 0` for all `d ∈ D`. -/
theorem exists_linearMap_separating_cone_convex
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {C D : Set V} (hC0 : (0 : V) ∈ C)
    (hCadd : ∀ ⦃x y⦄, x ∈ C → y ∈ C → x + y ∈ C)
    (hCsmul : ∀ ⦃t : ℝ⦄ ⦃x⦄, 0 ≤ t → x ∈ C → t • x ∈ C)
    (hDconv : Convex ℝ D) (hDne : D.Nonempty) (hdisj : Disjoint C D) :
    ∃ L : V →ₗ[ℝ] ℝ, L ≠ 0 ∧ (∀ c ∈ C, 0 ≤ L c) ∧ (∀ d ∈ D, L d ≤ 0) := by
  let e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    (Module.finBasis ℝ V).equivFun
  let C' : Set (Fin (Module.finrank ℝ V) → ℝ) := e '' C
  let D' : Set (Fin (Module.finrank ℝ V) → ℝ) := e '' D
  have hCconv : Convex ℝ C := fun x hx y hy a b ha hb _ =>
    hCadd (hCsmul ha hx) (hCsmul hb hy)
  have hKconv : Convex ℝ (C' - D') :=
    (hCconv.linear_image e.toLinearMap).sub (hDconv.linear_image e.toLinearMap)
  have hKne : (C' - D').Nonempty := by
    obtain ⟨d, hd⟩ := hDne
    exact ⟨e 0 - e d, Set.sub_mem_sub ⟨0, hC0, rfl⟩ ⟨d, hd, rfl⟩⟩
  have h0not : (0 : Fin (Module.finrank ℝ V) → ℝ) ∉ C' - D' := by
    rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, heq⟩
    have hcd : c = d := e.injective (sub_eq_zero.1 heq)
    exact Set.disjoint_left.1 hdisj hc (hcd ▸ hd)
  obtain ⟨L', hL'ne, hL'nn⟩ :=
    exists_nonzero_linearMap_nonneg_of_zero_notMem_normed hKconv hKne h0not
  let L : V →ₗ[ℝ] ℝ := L'.comp e.toLinearMap
  have hLne : L ≠ 0 := by
    intro h0
    apply hL'ne
    apply LinearMap.ext
    intro y
    have := LinearMap.congr_fun h0 (e.symm y)
    simpa [L] using this
  have hLsub : ∀ c ∈ C, ∀ d ∈ D, L d ≤ L c := fun c hc d hd => by
    have hmem : e c - e d ∈ C' - D' := Set.sub_mem_sub ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    have hnn := hL'nn _ hmem
    rw [map_sub] at hnn
    change L c - L d ≥ 0 at hnn
    linarith
  have hLD : ∀ d ∈ D, L d ≤ 0 := fun d hd => by
    have := hLsub 0 hC0 d hd
    rwa [map_zero] at this
  have hLC : ∀ c ∈ C, 0 ≤ L c := fun c hc => by
    by_contra hlt
    push Not at hlt
    obtain ⟨d, hd⟩ := hDne
    let t : ℝ := max 1 ((|L d| + 1) / (-L c))
    have ht_pos : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
    have htc := hLsub (t • c) (hCsmul ht_pos hc) d hd
    rw [map_smul, smul_eq_mul] at htc
    have hneg : 0 < -L c := by linarith
    have ht_ge : (|L d| + 1) / (-L c) ≤ t := le_max_right _ _
    have hmul : |L d| + 1 ≤ t * (-L c) := (div_le_iff₀ hneg).1 ht_ge
    have hLd_le : -L d ≤ |L d| := neg_le_abs (L d)
    linarith
  exact ⟨L, hLne, hLC, hLD⟩

end Separation

section GramFactorization

/-- Every finite real positive semidefinite matrix admits a Gram sum factorization
`M i j = ∑ u, U u i * U u j`. -/
theorem posSemidef_exists_gram_sum {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    ∃ U : n → n → ℝ, ∀ i j, M i j = ∑ u : n, U u i * U u j := by
  classical
  let V : Matrix n n ℝ := hM.isHermitian.eigenvectorUnitary.1
  let d : n → ℝ := hM.isHermitian.eigenvalues
  refine ⟨fun u i => Real.sqrt (d u) * V i u, fun i j => ?_⟩
  have hspec := hM.isHermitian.spectral_theorem
  have hij := congrArg (fun A : Matrix n n ℝ => A i j) hspec
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hij
  rw [hij]
  have hinner (x : n) :
      (∑ k : n, V i k * if k = x then d k else 0) * V j x =
        Real.sqrt (d x) * V i x * (Real.sqrt (d x) * V j x) := by
    have hsum : (∑ k : n, V i k * if k = x then d k else 0) = V i x * d x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hbx; simp [hbx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    rw [hsum]
    have hsq : Real.sqrt (d x) * Real.sqrt (d x) = d x :=
      Real.mul_self_sqrt (hM.eigenvalues_nonneg x)
    calc V i x * d x * V j x
        = V i x * (Real.sqrt (d x) * Real.sqrt (d x)) * V j x := by rw [hsq]
      _ = Real.sqrt (d x) * V i x * (Real.sqrt (d x) * V j x) := by ring
  exact Finset.sum_congr rfl fun x _ => hinner x

end GramFactorization

end Papers.arxiv_2105_07525
