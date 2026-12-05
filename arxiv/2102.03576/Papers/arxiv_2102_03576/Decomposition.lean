module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cui Chen, Ya Wang, and Yu-Xia Liang, "On
   quasi-similarity of multiplication operator on the weighted Bergman space in the unit ball",
   arXiv:2102.03576, https://arxiv.org/abs/2102.03576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2102_03576.Defs
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Orthogonal Residue-Subspace Decomposition and Basis Action Formulas

This module formalizes Lemma 1 of Chen–Wang–Liang (`arXiv:2102.03576`), decomposing the weighted
Bergman space `Complex.WeightedBallBergmanSpace N α` as the finite orthogonal direct sum of
reducing subspaces `𝒜_j = cl span { e_{nk+j} : k ∈ ℕ^N }` for the multiplication operator
`M_{z^n}`, together with the explicit action of `M_{z^m}`, `M_z`, and `M_j = M_{z^n}|_{𝒜_j}` on
the canonical orthonormal bases.

## Main declarations

- `Papers.arxiv_2102_03576.residueSubspace`, `mem_residueSubspace_iff_inner_eq_zero`:
  closed residue subspaces `𝒜_j` and their orthogonality characterization.
- `Papers.arxiv_2102_03576.residueBasisVec`, `orthonormal_residueBasisVec`,
  `residueHilbertBasis`: Lemma 1(i), the orthonormal basis `{e_{nk+j} : k ∈ ℕ^N}` of `𝒜_j`.
- `Papers.arxiv_2102_03576.residueSubspace_orthogonal_ne`, `orthogonalFamily_residueSubspace`,
  `isInternal_residueSubspace`, `residueDirectSumEquiv`: Lemma 1(ii), the orthogonal direct-sum
  decomposition `A_α^2(𝔹_N) = ⨁_j 𝒜_j`.
- `Papers.arxiv_2102_03576.residueSubspace_isReducing`, `restrictedMulOp`,
  `residueDirectSumEquiv_mulMonomialOp`: Lemma 1(iii) and the operator decomposition
  `M_{z^n} = ⨁_j M_{z^n}|_{𝒜_j}`.
- `Papers.arxiv_2102_03576.mulMonomialOp_monomialBasisVec`, `mulZOp_monomialBasisVec`,
  `restrictedMulOp_residueBasisVec`: explicit basis-action formulas for `M_{z^m}`, `M_z`, and
  `M_j = M_{z^n}|_{𝒜_j}`.

## Source correspondence

- `similarity.tex:98-129` (`arXiv:2102.03576`): Lemma 1(i)–(iii) and its proof.
- `similarity.tex:131, 135, 139` (`arXiv:2102.03576`): direct-sum decomposition of `M_{z^n}` and
  basis-action formulas for `M_z` and `M_j`.

## Formalization Notes

None in this module (all claims proved here hold under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2102_03576

open Complex Filter
open PaperLib
open scoped BigOperators DirectSum InnerProductSpace Topology

/-! ### Residue Subspaces -/

section ResidueSubspace

/-- The closed residue subspace `𝒜_j = cl span { e_{nk + j} : k ∈ ℕ^N }` of
`Complex.WeightedBallBergmanSpace N α` (`similarity.tex:98`). -/
noncomputable def residueSubspace {N : ℕ} {α : ℝ} (hα : -1 < α) (n : Fin N → ℕ)
    (j : RemainderIndex n) : Submodule ℂ (Complex.WeightedBallBergmanSpace N α) :=
  (Submodule.span ℂ
    (Set.range (fun k : Fin N → ℕ ↦ monomialBasisVec hα (multiAddMul n k j.1)))).topologicalClosure

/-- Definitional unfolding of `residueSubspace`. -/
theorem residueSubspace_def {N : ℕ} {α : ℝ} (hα : -1 < α) (n : Fin N → ℕ)
    (j : RemainderIndex n) :
    residueSubspace hα n j =
      (Submodule.span ℂ
        (Set.range (fun k : Fin N → ℕ ↦
          monomialBasisVec hα (multiAddMul n k j.1)))).topologicalClosure := by
  rw [residueSubspace]

/-- Each residue subspace `𝒜_j` is closed in `Complex.WeightedBallBergmanSpace N α`. -/
theorem isClosed_residueSubspace {N : ℕ} {α : ℝ} (hα : -1 < α) (n : Fin N → ℕ)
    (j : RemainderIndex n) :
    IsClosed (residueSubspace hα n j : Set (Complex.WeightedBallBergmanSpace N α)) := by
  rw [residueSubspace_def]
  exact Submodule.isClosed_topologicalClosure _

/-- Every basis vector `e_{nk + j}` belongs to the residue subspace `𝒜_j`. -/
theorem monomialBasisVec_mem_residueSubspace {N : ℕ} {α : ℝ} (hα : -1 < α) (n : Fin N → ℕ)
    (j : RemainderIndex n) (k : Fin N → ℕ) :
    monomialBasisVec hα (multiAddMul n k j.1) ∈ residueSubspace hα n j := by
  rw [residueSubspace_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

/-- A Bergman function belongs to `𝒜_j` if and only if it is orthogonal to every monomial basis
vector `e_m` with `m` not of the form `nk + j`. -/
theorem mem_residueSubspace_iff_inner_eq_zero {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    (j : RemainderIndex n) (u : Complex.WeightedBallBergmanSpace N α) :
    u ∈ residueSubspace hα n j ↔
      ∀ m : Fin N → ℕ, (∀ k : Fin N → ℕ, multiAddMul n k j.1 ≠ m) →
        ⟪monomialBasisVec hα m, u⟫_ℂ = 0 := by
  constructor
  · intro hu m hm
    have hle : Submodule.span ℂ
        (Set.range (fun k : Fin N → ℕ ↦ monomialBasisVec hα (multiAddMul n k j.1))) ≤
        (Submodule.span ℂ ({monomialBasisVec hα m} :
          Set (Complex.WeightedBallBergmanSpace N α)))ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ rfl
        exact (orthonormal_monomialBasisVec hα).2 (Ne.symm (hm k))
      · exact inner_zero_left _
      · intro x y _ _ hx hy
        rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx
        rw [inner_smul_left, hx, mul_zero]
    have hcl_le : residueSubspace hα n j ≤
        (Submodule.span ℂ ({monomialBasisVec hα m} :
          Set (Complex.WeightedBallBergmanSpace N α)))ᗮ := by
      rw [residueSubspace_def]
      exact Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
    exact hcl_le hu (monomialBasisVec hα m) (Submodule.subset_span rfl)
  · intro horth
    have hcomplete : CompleteSpace (Complex.WeightedBallBergmanSpace N α) :=
      (Complex.isClosed_weightedBallBergmanSubmodule hα).completeSpace_coe
    have hsum : HasSum (fun m : Fin N → ℕ ↦
        ⟪monomialBasisVec hα m, u⟫_ℂ • monomialBasisVec hα m) u := by
      simpa only [HilbertBasis.repr_apply_apply, monomialHilbertBasis_apply] using
        (monomialHilbertBasis hα).hasSum_repr u
    have hterm : ∀ m : Fin N → ℕ,
        ⟪monomialBasisVec hα m, u⟫_ℂ • monomialBasisVec hα m ∈ residueSubspace hα n j := by
      intro m
      by_cases hex : ∃ k : Fin N → ℕ, multiAddMul n k j.1 = m
      · rcases hex with ⟨k, rfl⟩
        exact (residueSubspace hα n j).smul_mem _
          (monomialBasisVec_mem_residueSubspace hα n j k)
      · push Not at hex
        rw [horth m hex, zero_smul]
        exact (residueSubspace hα n j).zero_mem
    have hpartial : ∀ s : Finset (Fin N → ℕ),
        (∑ m ∈ s, ⟪monomialBasisVec hα m, u⟫_ℂ • monomialBasisVec hα m) ∈
          (residueSubspace hα n j : Set (Complex.WeightedBallBergmanSpace N α)) := fun s ↦
      (residueSubspace hα n j).sum_mem fun m _ ↦ hterm m
    exact (isClosed_residueSubspace hα n j).mem_of_tendsto hsum
      (Filter.Eventually.of_forall hpartial)

end ResidueSubspace

/-! ### Lemma 1(i): Orthonormal Basis of Each Residue Subspace -/

section Lemma1i

/-- The basis vector `e_{nk + j}` viewed as an element of `residueSubspace hα n j`
(`similarity.tex:100`). -/
noncomputable def residueBasisVec {N : ℕ} {α : ℝ} (hα : -1 < α) (n : Fin N → ℕ)
    (j : RemainderIndex n) (k : Fin N → ℕ) : residueSubspace hα n j :=
  ⟨monomialBasisVec hα (multiAddMul n k j.1), monomialBasisVec_mem_residueSubspace hα n j k⟩

@[simp]
theorem coe_residueBasisVec {N : ℕ} {α : ℝ} (hα : -1 < α) (n : Fin N → ℕ)
    (j : RemainderIndex n) (k : Fin N → ℕ) :
    (residueBasisVec hα n j k : Complex.WeightedBallBergmanSpace N α) =
      monomialBasisVec hα (multiAddMul n k j.1) := by
  rw [residueBasisVec]

/-- Lemma 1(i): the family `{e_{nk + j} : k ∈ ℕ^N}` is orthonormal in `𝒜_j`
(`similarity.tex:100, 106-119`). -/
theorem orthonormal_residueBasisVec {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    (hn : ∀ i, 1 ≤ n i) (j : RemainderIndex n) :
    Orthonormal ℂ (residueBasisVec hα n j) := by
  rw [orthonormal_iff_ite]
  intro k m
  change ⟪(residueBasisVec hα n j k : Complex.WeightedBallBergmanSpace N α),
    (residueBasisVec hα n j m : Complex.WeightedBallBergmanSpace N α)⟫_ℂ = if k = m then 1 else 0
  rw [coe_residueBasisVec, coe_residueBasisVec,
    orthonormal_iff_ite.mp (orthonormal_monomialBasisVec hα)]
  have hinj : multiAddMul n k j.1 = multiAddMul n m j.1 ↔ k = m := by
    constructor
    · intro h
      funext i
      have hi : n i * k i + j.1 i = n i * m i + j.1 i := by
        simpa [multiAddMul_apply] using congr_fun h i
      have hmul : n i * k i = n i * m i := Nat.add_right_cancel hi
      exact Nat.eq_of_mul_eq_mul_left (hn i) hmul
    · intro h
      rw [h]
  simp [hinj]

private lemma orthogonal_span_residueBasisVec_eq_bot {N : ℕ} {α : ℝ} (hα : -1 < α)
    (n : Fin N → ℕ) (j : RemainderIndex n) :
    (Submodule.span ℂ (Set.range (residueBasisVec hα n j)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have horth_all : (u : Complex.WeightedBallBergmanSpace N α) ∈
      (Submodule.span ℂ (Set.range (monomialBasisVec (N := N) hα)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨m, rfl⟩
      by_cases hex : ∃ k : Fin N → ℕ, multiAddMul n k j.1 = m
      · rcases hex with ⟨k, rfl⟩
        have h0 : ⟪residueBasisVec hα n j k, u⟫_ℂ = 0 :=
          hu (residueBasisVec hα n j k) (Submodule.subset_span ⟨k, rfl⟩)
        simpa [coe_residueBasisVec] using h0
      · push Not at hex
        exact (mem_residueSubspace_iff_inner_eq_zero hα j u.1).mp u.2 m hex
    · exact inner_zero_left _
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_left, hx, mul_zero]
  rw [orthogonal_span_monomialBasisVec_eq_bot hα, Submodule.mem_bot] at horth_all
  exact Subtype.ext horth_all

/-- Lemma 1(i): the canonical Hilbert basis `{e_{nk + j} : k ∈ ℕ^N}` of `residueSubspace hα n j`
(`similarity.tex:100`). -/
noncomputable def residueHilbertBasis {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    (hn : ∀ i, 1 ≤ n i) (j : RemainderIndex n) :
    HilbertBasis (Fin N → ℕ) ℂ (residueSubspace hα n j) := by
  have : CompleteSpace (Complex.WeightedBallBergmanSpace N α) :=
    (Complex.isClosed_weightedBallBergmanSubmodule hα).completeSpace_coe
  have : CompleteSpace (residueSubspace hα n j) :=
    (isClosed_residueSubspace hα n j).completeSpace_coe
  exact HilbertBasis.mkOfOrthogonalEqBot (orthonormal_residueBasisVec hα hn j)
    (orthogonal_span_residueBasisVec_eq_bot hα n j)

@[simp]
theorem residueHilbertBasis_apply {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    (hn : ∀ i, 1 ≤ n i) (j : RemainderIndex n) (k : Fin N → ℕ) :
    residueHilbertBasis hα hn j k = residueBasisVec hα n j k := by
  have : CompleteSpace (Complex.WeightedBallBergmanSpace N α) :=
    (Complex.isClosed_weightedBallBergmanSubmodule hα).completeSpace_coe
  have : CompleteSpace (residueSubspace hα n j) :=
    (isClosed_residueSubspace hα n j).completeSpace_coe
  rw [residueHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end Lemma1i

/-! ### Lemma 1(ii): Orthogonal Direct-Sum Decomposition -/

section Lemma1ii

/-- Lemma 1(ii): distinct residue subspaces `𝒜_j` and `𝒜_t` (`j ≠ t`) are mutually orthogonal
(`similarity.tex:121`). -/
theorem residueSubspace_orthogonal_ne {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    {j t : RemainderIndex n} (hjt : j ≠ t)
    {u v : Complex.WeightedBallBergmanSpace N α}
    (hu : u ∈ residueSubspace hα n j) (hv : v ∈ residueSubspace hα n t) :
    ⟪u, v⟫_ℂ = 0 := by
  rw [Complex.WeightedBallBergmanSpace.inner_eq_tsum hα]
  have hterm : ∀ m : Fin N → ℕ,
      (starRingEnd ℂ) (Complex.ballTaylorCoeff
        (Complex.WeightedBallBergmanSpace.representative u) m) *
      Complex.ballTaylorCoeff (Complex.WeightedBallBergmanSpace.representative v) m *
      (Complex.monomialWeight N α m : ℂ) = 0 := by
    intro m
    have hsqrt : ((Real.sqrt (Complex.monomialWeight N α m) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Complex.monomialWeight_pos hα m)).ne'
    by_cases hex : ∃ k : Fin N → ℕ, multiAddMul n k j.1 = m
    · rcases hex with ⟨k, rfl⟩
      have hnot : ∀ k' : Fin N → ℕ, multiAddMul n k' t.1 ≠ multiAddMul n k j.1 := by
        intro k' heq
        exact hjt (multiAddMul_inj heq).2.symm
      have hv0 := (mem_residueSubspace_iff_inner_eq_zero hα t v).mp hv _ hnot
      rw [inner_monomialBasisVec_left hα _ v] at hv0
      have hc0 := (mul_eq_zero.mp hv0).resolve_right hsqrt
      rw [hc0, mul_zero, zero_mul]
    · push Not at hex
      have hu0 := (mem_residueSubspace_iff_inner_eq_zero hα j u).mp hu m hex
      rw [inner_monomialBasisVec_left hα m u] at hu0
      have hc0 := (mul_eq_zero.mp hu0).resolve_right hsqrt
      rw [hc0, map_zero, zero_mul, zero_mul]
  simp [hterm]

/-- The residue subspaces `{𝒜_j}` form an `OrthogonalFamily` in
`Complex.WeightedBallBergmanSpace N α`. -/
theorem orthogonalFamily_residueSubspace {N : ℕ} {α : ℝ} (hα : -1 < α) (n : Fin N → ℕ) :
    OrthogonalFamily ℂ (fun j : RemainderIndex n ↦ residueSubspace hα n j)
      (fun j ↦ (residueSubspace hα n j).subtypeₗᵢ) := by
  intro j t hjt u v
  exact residueSubspace_orthogonal_ne hα hjt u.2 v.2

/-- Lemma 1(ii): `Complex.WeightedBallBergmanSpace N α` is the internal direct sum of the residue
subspaces `{𝒜_j}` (`similarity.tex:102, 121-127`). -/
theorem isInternal_residueSubspace {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    (hn : ∀ i, 1 ≤ n i) :
    DirectSum.IsInternal (residueSubspace hα n) := by
  have hcomplete : CompleteSpace (Complex.WeightedBallBergmanSpace N α) :=
    (Complex.isClosed_weightedBallBergmanSubmodule hα).completeSpace_coe
  have hcoe : ∀ x : ⨁ j : RemainderIndex n, residueSubspace hα n j,
      DirectSum.coeAddMonoidHom (residueSubspace hα n) x =
        ∑ j : RemainderIndex n, (x j : Complex.WeightedBallBergmanSpace N α) := by
    intro x
    have hsum : x = ∑ j : RemainderIndex n, DirectSum.of (fun t ↦ residueSubspace hα n t) j (x j) :=
      (DirectSum.sum_univ_of x).symm
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [DirectSum.coeAddMonoidHom_of]
  constructor
  · intro x y hxy
    have hdiff : DirectSum.coeAddMonoidHom (residueSubspace hα n) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    rw [hcoe] at hdiff
    have hzero : ∀ t : RemainderIndex n, (x - y) t = 0 := by
      intro t
      have hinner : ⟪((x - y) t : Complex.WeightedBallBergmanSpace N α),
          ∑ j : RemainderIndex n, ((x - y) j : Complex.WeightedBallBergmanSpace N α)⟫_ℂ = 0 := by
        rw [hdiff, inner_zero_right]
      rw [inner_sum] at hinner
      have hsingle : ∑ j : RemainderIndex n,
          ⟪((x - y) t : Complex.WeightedBallBergmanSpace N α),
            ((x - y) j : Complex.WeightedBallBergmanSpace N α)⟫_ℂ =
          ⟪((x - y) t : Complex.WeightedBallBergmanSpace N α),
            ((x - y) t : Complex.WeightedBallBergmanSpace N α)⟫_ℂ := by
        refine Finset.sum_eq_single t ?_ (fun ht ↦ (ht (Finset.mem_univ t)).elim)
        intro j _ hjt
        exact residueSubspace_orthogonal_ne hα (Ne.symm hjt) ((x - y) t).2 ((x - y) j).2
      rw [hsingle, inner_self_eq_zero] at hinner
      exact Subtype.ext hinner
    have hxy0 : x - y = 0 := DFinsupp.ext fun t ↦ hzero t
    exact sub_eq_zero.mp hxy0
  · intro u
    have : ∀ j : RemainderIndex n, CompleteSpace (residueSubspace hα n j) :=
      fun j ↦ (isClosed_residueSubspace hα n j).completeSpace_coe
    let x : ⨁ j : RemainderIndex n, residueSubspace hα n j :=
      ∑ j : RemainderIndex n,
        DirectSum.of (fun t ↦ residueSubspace hα n t) j
          ((residueSubspace hα n j).orthogonalProjectionOnto u)
    refine ⟨x, ?_⟩
    rw [hcoe]
    have hx_apply : ∀ j : RemainderIndex n,
        x j = (residueSubspace hα n j).orthogonalProjectionOnto u := by
      intro j
      simp only [x, DirectSum.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro t _ htj
        exact DirectSum.of_eq_of_ne t j _ (Ne.symm htj)
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    have hsum_eq : ∑ j : RemainderIndex n, (x j : Complex.WeightedBallBergmanSpace N α) =
        ∑ j : RemainderIndex n,
          ((residueSubspace hα n j).orthogonalProjectionOnto u :
            Complex.WeightedBallBergmanSpace N α) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hx_apply j]
    rw [hsum_eq]
    have horth : (u - ∑ j : RemainderIndex n,
        ((residueSubspace hα n j).orthogonalProjectionOnto u :
          Complex.WeightedBallBergmanSpace N α)) ∈
        (Submodule.span ℂ (Set.range (monomialBasisVec (N := N) hα)))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨m, rfl⟩
        rcases exists_multiAddMul hn m with ⟨k, j₀, rfl⟩
        rw [inner_sub_right, inner_sum]
        have hsum_j : ∑ j : RemainderIndex n,
            ⟪monomialBasisVec hα (multiAddMul n k j₀.1),
              ((residueSubspace hα n j).orthogonalProjectionOnto u :
                Complex.WeightedBallBergmanSpace N α)⟫_ℂ =
            ⟪monomialBasisVec hα (multiAddMul n k j₀.1),
              ((residueSubspace hα n j₀).orthogonalProjectionOnto u :
                Complex.WeightedBallBergmanSpace N α)⟫_ℂ := by
          refine Finset.sum_eq_single j₀ ?_ (fun hj ↦ (hj (Finset.mem_univ j₀)).elim)
          intro j _ hjj₀
          exact residueSubspace_orthogonal_ne hα (Ne.symm hjj₀)
            (monomialBasisVec_mem_residueSubspace hα n j₀ k)
            ((residueSubspace hα n j).orthogonalProjectionOnto u).2
        rw [hsum_j, ← inner_sub_right]
        exact Submodule.inner_right_of_mem_orthogonal
          (monomialBasisVec_mem_residueSubspace hα n j₀ k)
          ((residueSubspace hα n j₀).sub_starProjection_mem_orthogonal u)
      · exact inner_zero_left _
      · intro a b _ _ ha hb
        rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha
        rw [inner_smul_left, ha, mul_zero]
    rw [orthogonal_span_monomialBasisVec_eq_bot hα, Submodule.mem_bot] at horth
    exact (sub_eq_zero.mp horth).symm

/-- Lemma 1(ii): the unitary equivalence `A_α^2(𝔹_N) ≃ₗᵢ[ℂ] ⨁_j 𝒜_j` onto the `L²`-direct sum
of the residue subspaces (`similarity.tex:102`). -/
noncomputable def residueDirectSumEquiv {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    (hn : ∀ i, 1 ≤ n i) :
    Complex.WeightedBallBergmanSpace N α ≃ₗᵢ[ℂ]
      PiLp 2 (fun j : RemainderIndex n ↦ residueSubspace hα n j) :=
  (isInternal_residueSubspace hα hn).isometryL2OfOrthogonalFamily
    (orthogonalFamily_residueSubspace hα n)

/-- The inverse of `residueDirectSumEquiv` sums the components in
`Complex.WeightedBallBergmanSpace N α`. -/
theorem residueDirectSumEquiv_symm_apply {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    (hn : ∀ i, 1 ≤ n i)
    (w : PiLp 2 (fun j : RemainderIndex n ↦ residueSubspace hα n j)) :
    (residueDirectSumEquiv hα hn).symm w =
      ∑ j : RemainderIndex n, (WithLp.ofLp w j : Complex.WeightedBallBergmanSpace N α) := by
  rw [residueDirectSumEquiv]
  exact DirectSum.IsInternal.isometryL2OfOrthogonalFamily_symm_apply _ _ w

/-- Evaluating `residueDirectSumEquiv` on an element `u ∈ 𝒜_j` concentrates all weight in the
`j`-th coordinate. -/
theorem residueDirectSumEquiv_apply_mem {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    (hn : ∀ i, 1 ≤ n i) {j : RemainderIndex n}
    {u : Complex.WeightedBallBergmanSpace N α} (hu : u ∈ residueSubspace hα n j)
    (t : RemainderIndex n) :
    (WithLp.ofLp (residueDirectSumEquiv hα hn u) t : Complex.WeightedBallBergmanSpace N α) =
      if t = j then u else 0 := by
  let w : PiLp 2 (fun r : RemainderIndex n ↦ residueSubspace hα n r) :=
    WithLp.toLp 2 fun r ↦ if hr : r = j then ⟨u, hr ▸ hu⟩ else 0
  have hw : (residueDirectSumEquiv hα hn).symm w = u := by
    rw [residueDirectSumEquiv_symm_apply]
    rw [Finset.sum_eq_single j]
    · simp [w]
    · intro r _ hrj
      simp [w, hrj]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have heq : residueDirectSumEquiv hα hn u = w := by
    rw [← hw, LinearIsometryEquiv.apply_symm_apply]
  rw [heq]
  by_cases htj : t = j
  · subst htj
    simp [w]
  · simp [w, htj]

end Lemma1ii

/-! ### Basis Action Formulas and Lemma 1(iii) -/

section BasisActionAndLemma1iii

private lemma multiAddMul_add_self {N : ℕ} (n k j : Fin N → ℕ) :
    multiAddMul n k j + n = multiAddMul n (k + oneMultiIndex N) j := by
  funext i
  simp only [Pi.add_apply, multiAddMul_apply, oneMultiIndex_apply]
  ring

private lemma monomialWeight_div_eq {N : ℕ} {α : ℝ} (hα : -1 < α) (m₁ m₂ : Fin N → ℕ) :
    Complex.monomialWeight N α m₂ / Complex.monomialWeight N α m₁ =
      ((multiFact m₂ : ℝ) * Real.Gamma ((N : ℝ) + (multiAbs m₁ : ℕ) + α + 1)) /
      ((multiFact m₁ : ℝ) * Real.Gamma ((N : ℝ) + (multiAbs m₂ : ℕ) + α + 1)) := by
  rw [Complex.monomialWeight_def, Complex.monomialWeight_def,
    multiFact_def, multiFact_def, multiAbs_def, multiAbs_def]
  have hnf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hm10 : (0 : ℝ) ≤ ((∑ i : Fin N, m₁ i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm20 : (0 : ℝ) ≤ ((∑ i : Fin N, m₂ i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hGα : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG1 : Real.Gamma ((N : ℝ) + ((∑ i : Fin N, m₁ i : ℕ) : ℝ) + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((N : ℝ) + ((∑ i : Fin N, m₂ i : ℕ) : ℝ) + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hf1 : ((∏ i : Fin N, (m₁ i).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (m₁ i))
  rw [Nat.cast_prod, Nat.cast_prod]
  field_simp [hnf, hGα, hG1, hG2, hf1]

/-- Action of `mulMonomialOp m` on a normalized monomial basis vector `e_k`. -/
theorem mulMonomialOp_monomialBasisVec {N : ℕ} {α : ℝ} (hα : -1 < α) (m k : Fin N → ℕ) :
    mulMonomialOp m (monomialBasisVec hα k) =
      ((Real.sqrt (Complex.monomialWeight N α (k + m) / Complex.monomialWeight N α k) : ℝ) : ℂ) •
        monomialBasisVec hα (k + m) := by
  rw [monomialBasisVec_def hα k, map_smul, mulMonomialOp_monomialElement hα m k,
    monomialBasisVec_def hα (k + m), smul_smul]
  congr 1
  have hwk : 0 < Complex.monomialWeight N α k := Complex.monomialWeight_pos hα k
  have hwkm : 0 < Complex.monomialWeight N α (k + m) := Complex.monomialWeight_pos hα (k + m)
  have hsk : Real.sqrt (Complex.monomialWeight N α k) ≠ 0 := (Real.sqrt_pos.mpr hwk).ne'
  have hskm : Real.sqrt (Complex.monomialWeight N α (k + m)) ≠ 0 := (Real.sqrt_pos.mpr hwkm).ne'
  norm_cast
  rw [Real.sqrt_div hwkm.le]
  field_simp [hsk, hskm]

/-- Action of `mulZOp N α` on a normalized monomial basis vector `e_k` (`similarity.tex:135`). -/
theorem mulZOp_monomialBasisVec {N : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin N → ℕ) :
    mulZOp N α (monomialBasisVec hα k) =
      ((Real.sqrt (((∏ i : Fin N, (k i + 1) : ℕ) : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1) /
        Real.Gamma ((N : ℝ) + (multiAbs (k + oneMultiIndex N) : ℕ) + α + 1)) : ℝ) : ℂ) •
        monomialBasisVec hα (k + oneMultiIndex N) := by
  rw [mulZOp_def, mulMonomialOp_monomialBasisVec hα (oneMultiIndex N) k,
    monomialWeight_div_eq hα k (k + oneMultiIndex N)]
  have hfact : (multiFact (k + oneMultiIndex N) : ℝ) =
      ((∏ i : Fin N, (k i + 1) : ℕ) : ℝ) * (multiFact k : ℝ) := by
    rw [multiFact_def, multiFact_def, ← Nat.cast_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Pi.add_apply, oneMultiIndex_apply, Nat.factorial_succ]
  have hf : (multiFact k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos k).ne'
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hk10 : (0 : ℝ) ≤ ((multiAbs (k + oneMultiIndex N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hG2 : Real.Gamma ((N : ℝ) + (multiAbs (k + oneMultiIndex N) : ℕ) + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  congr 3
  rw [hfact]
  field_simp [hf, hG2]

/-- Lemma 1(iii): each residue subspace `𝒜_j` is invariant under `M_{z^n}`
(`similarity.tex:104, 129`). -/
theorem mulMonomialOp_mem_residueSubspace {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    (j : RemainderIndex n) {u : Complex.WeightedBallBergmanSpace N α}
    (hu : u ∈ residueSubspace hα n j) :
    mulMonomialOp n u ∈ residueSubspace hα n j := by
  have hsub : Submodule.span ℂ
      (Set.range (fun k : Fin N → ℕ ↦ monomialBasisVec hα (multiAddMul n k j.1))) ≤
      (residueSubspace hα n j).comap (mulMonomialOp (α := α) n).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change mulMonomialOp n (monomialBasisVec hα (multiAddMul n k j.1)) ∈ residueSubspace hα n j
    rw [mulMonomialOp_monomialBasisVec hα n (multiAddMul n k j.1), multiAddMul_add_self]
    exact (residueSubspace hα n j).smul_mem _
      (monomialBasisVec_mem_residueSubspace hα n j (k + oneMultiIndex N))
  have hclosed : IsClosed
      (((residueSubspace hα n j).comap (mulMonomialOp (α := α) n).toLinearMap :
        Submodule ℂ (Complex.WeightedBallBergmanSpace N α)) :
        Set (Complex.WeightedBallBergmanSpace N α)) :=
    (isClosed_residueSubspace hα n j).preimage (mulMonomialOp (α := α) n).continuous
  have hcl_le : residueSubspace hα n j ≤
      (residueSubspace hα n j).comap (mulMonomialOp (α := α) n).toLinearMap := by
    rw [residueSubspace_def]
    exact Submodule.topologicalClosure_minimal _ hsub hclosed
  exact hcl_le hu

/-- Lemma 1(iii): the orthogonal complement `𝒜_j^⊥` is invariant under `M_{z^n}`
(`similarity.tex:104, 129`). -/
theorem mulMonomialOp_mem_residueSubspace_orthogonal {N : ℕ} {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) (j : RemainderIndex n)
    {u : Complex.WeightedBallBergmanSpace N α} (hu : u ∈ (residueSubspace hα n j)ᗮ) :
    mulMonomialOp n u ∈ (residueSubspace hα n j)ᗮ := by
  let w := residueDirectSumEquiv hα hn u
  have hu_sum : u = ∑ t : RemainderIndex n,
      (WithLp.ofLp w t : Complex.WeightedBallBergmanSpace N α) := by
    rw [← residueDirectSumEquiv_symm_apply hα hn w]
    exact ((residueDirectSumEquiv hα hn).symm_apply_apply u).symm
  have hwj : WithLp.ofLp w j = 0 := by
    have h0 : ⟪(WithLp.ofLp w j : Complex.WeightedBallBergmanSpace N α), u⟫_ℂ = 0 :=
      hu _ (WithLp.ofLp w j).2
    rw [hu_sum, inner_sum] at h0
    have hsingle : ∑ t : RemainderIndex n,
        ⟪(WithLp.ofLp w j : Complex.WeightedBallBergmanSpace N α),
          (WithLp.ofLp w t : Complex.WeightedBallBergmanSpace N α)⟫_ℂ =
        ⟪(WithLp.ofLp w j : Complex.WeightedBallBergmanSpace N α),
          (WithLp.ofLp w j : Complex.WeightedBallBergmanSpace N α)⟫_ℂ := by
      refine Finset.sum_eq_single j ?_ (fun hj ↦ (hj (Finset.mem_univ j)).elim)
      intro t _ htj
      exact residueSubspace_orthogonal_ne hα (Ne.symm htj) (WithLp.ofLp w j).2 (WithLp.ofLp w t).2
    rw [hsingle, inner_self_eq_zero] at h0
    exact Subtype.ext h0
  rw [hu_sum, map_sum]
  refine (residueSubspace hα n j)ᗮ.sum_mem fun t _ ↦ ?_
  by_cases htj : t = j
  · subst htj
    simp [hwj]
  · rw [Submodule.mem_orthogonal]
    intro v hv
    exact residueSubspace_orthogonal_ne hα (Ne.symm htj) hv
      (mulMonomialOp_mem_residueSubspace hα t (WithLp.ofLp w t).2)

/-- Lemma 1(iii): each residue subspace `𝒜_j` is a reducing subspace for `M_{z^n}`
(`similarity.tex:104`). -/
theorem residueSubspace_isReducing {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    (hn : ∀ i, 1 ≤ n i) (j : RemainderIndex n) :
    (residueSubspace hα n j).IsReducing (mulMonomialOp (α := α) n).toLinearMap := by
  rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule, Module.End.mem_invtSubmodule]
  refine ⟨?_, ?_⟩
  · intro u hu
    exact mulMonomialOp_mem_residueSubspace hα j hu
  · intro u hu
    exact mulMonomialOp_mem_residueSubspace_orthogonal hα hn j hu

/-- The restriction `M_j = M_{z^n}|_{𝒜_j}` of `mulMonomialOp n` to the reducing subspace
`residueSubspace hα n j` (`similarity.tex:131, 136`). -/
noncomputable def restrictedMulOp {N : ℕ} {α : ℝ} (hα : -1 < α) (n : Fin N → ℕ)
    (j : RemainderIndex n) :
    residueSubspace hα n j →L[ℂ] residueSubspace hα n j :=
  (mulMonomialOp (α := α) n).restrict fun _ hu ↦ mulMonomialOp_mem_residueSubspace hα j hu

/-- Definitional unfolding of `restrictedMulOp`. -/
theorem restrictedMulOp_def {N : ℕ} {α : ℝ} (hα : -1 < α) (n : Fin N → ℕ)
    (j : RemainderIndex n) :
    restrictedMulOp hα n j =
      (mulMonomialOp (α := α) n).restrict
        (fun _ hu ↦ mulMonomialOp_mem_residueSubspace hα j hu) := by
  rw [restrictedMulOp]

@[simp]
theorem coe_restrictedMulOp_apply {N : ℕ} {α : ℝ} (hα : -1 < α) (n : Fin N → ℕ)
    (j : RemainderIndex n) (u : residueSubspace hα n j) :
    (restrictedMulOp hα n j u : Complex.WeightedBallBergmanSpace N α) =
      mulMonomialOp n (u : Complex.WeightedBallBergmanSpace N α) := by
  rw [restrictedMulOp_def]
  rfl

/-- Operator direct-sum decomposition `M_{z^n} = ⨁_j M_{z^n}|_{𝒜_j}` conjugated by
`residueDirectSumEquiv` (`similarity.tex:131`). -/
theorem residueDirectSumEquiv_mulMonomialOp {N : ℕ} {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ}
    (hn : ∀ i, 1 ≤ n i) (u : Complex.WeightedBallBergmanSpace N α) :
    residueDirectSumEquiv hα hn (mulMonomialOp n u) =
      piLpDirectSumOp (fun j ↦ restrictedMulOp hα n j) (residueDirectSumEquiv hα hn u) := by
  apply (residueDirectSumEquiv hα hn).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, residueDirectSumEquiv_symm_apply]
  calc
    mulMonomialOp n u
      = mulMonomialOp n ((residueDirectSumEquiv hα hn).symm (residueDirectSumEquiv hα hn u)) := by
        rw [LinearIsometryEquiv.symm_apply_apply]
    _ = mulMonomialOp n (∑ j : RemainderIndex n,
          (WithLp.ofLp (residueDirectSumEquiv hα hn u) j :
            Complex.WeightedBallBergmanSpace N α)) := by
        rw [residueDirectSumEquiv_symm_apply]
    _ = ∑ j : RemainderIndex n,
          mulMonomialOp n (WithLp.ofLp (residueDirectSumEquiv hα hn u) j :
            Complex.WeightedBallBergmanSpace N α) := by
        rw [map_sum]
    _ = ∑ j : RemainderIndex n,
          (WithLp.ofLp (piLpDirectSumOp (fun j ↦ restrictedMulOp hα n j)
            (residueDirectSumEquiv hα hn u)) j : Complex.WeightedBallBergmanSpace N α) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [piLpDirectSumOp_apply, coe_restrictedMulOp_apply]

/-- Action of `restrictedMulOp hα n j` (`M_j = M_{z^n}|_{𝒜_j}`) on the orthonormal basis
`{e_{nk + j}}` of `𝒜_j` (`similarity.tex:139`). -/
theorem restrictedMulOp_residueBasisVec {N : ℕ} {α : ℝ} (hα : -1 < α) (n : Fin N → ℕ)
    (j : RemainderIndex n) (k : Fin N → ℕ) :
    restrictedMulOp hα n j (residueBasisVec hα n j k) =
      ((Real.sqrt (((multiFact (multiAddMul n (k + oneMultiIndex N) j.1) : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j.1) : ℕ) + α + 1)) /
        ((multiFact (multiAddMul n k j.1) : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n (k + oneMultiIndex N) j.1) : ℕ) + α + 1)))
        : ℝ) : ℂ) •
        residueBasisVec hα n j (k + oneMultiIndex N) := by
  apply Subtype.ext
  rw [coe_restrictedMulOp_apply, SetLike.val_smul, coe_residueBasisVec, coe_residueBasisVec,
    mulMonomialOp_monomialBasisVec hα n (multiAddMul n k j.1), multiAddMul_add_self,
    monomialWeight_div_eq hα (multiAddMul n k j.1) (multiAddMul n (k + oneMultiIndex N) j.1)]

end BasisActionAndLemma1iii

end Papers.arxiv_2102_03576
