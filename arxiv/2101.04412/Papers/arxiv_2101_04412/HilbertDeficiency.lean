module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2101_04412.OperatorSchemes

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Hilbert-Space Dimension, Deficiency Indices, and Lemma 1 (Cardinal Sum)

This module defines the Hilbert-space dimension (cardinality of an orthonormal Hilbert basis) of
a complex Hilbert space, proves its basis-independence, unitary invariance, and additivity over
$\ell^2$ direct sums `lp G 2`, and proves the full cardinal-sum form of Lemma 1
(`Quantum_confinement.tex:393-395`) of Eugenio Pozzoli, *Quantum confinement
in $\alpha$-Grushin planes* (`arXiv:2101.04412v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04412».hilbertDim`, `hilbertDim_eq_mk_of_hilbertBasis`,
  `hilbertDim_eq_of_linearIsometryEquiv`, `hilbertDim_eq_zero_iff`,
  `hilbertDim_eq_rank_of_finiteDimensional`: Hilbert-space dimension and invariance properties.
* `Papers.«arxiv-2101.04412».hilbertBasisLpTwo`, `hilbertDim_lp_two`: orthonormal Hilbert basis
  of `lp G 2` and cardinal additivity `hilbertDim (lp G 2) = ∑_k hilbertDim (G k)`.
* `Papers.«arxiv-2101.04412».hilbertDeficiencyIndex`, `hilbertDeficiencyIndexPlus`,
  `hilbertDeficiencyIndexMinus`: Hilbert-space deficiency indices, unitary conjugation invariance,
  and closure invariance.
* `Papers.«arxiv-2101.04412».deficiencySubspace_equiv_lp`,
  `deficiencySubspace_algDirectSumOp_equiv`, `hilbertDeficiencyIndex_eq_sum`,
  `hilbertDeficiencyIndexPlus_algDirectSumOp`, `hilbertDeficiencyIndexMinus_algDirectSumOp`:
  Lemma 1 (`Quantum_confinement.tex:393-395`),
  $n_\pm(\bigoplus_k T_k) = \sum_k n_\pm(T_k)$.
-/

public section

open Complex Set
open scoped Cardinal InnerProductSpace LinearPMap ComplexConjugate

namespace Papers.arxiv_2101_04412

universe u

/-! ### Hilbert-Space Dimension -/

section HilbertDim

/-- The Hilbert-space dimension of a complex Hilbert space `E`, defined as the cardinality of an
orthonormal Hilbert basis of `E`. -/
noncomputable def hilbertDim (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] : Cardinal.{u} :=
  #(exists_hilbertBasis ℂ E).choose

theorem hilbertDim_def (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    hilbertDim E = #(exists_hilbertBasis ℂ E).choose := by rfl

section BasisInvariance

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma mk_eq_of_hilbertBasis_finite {ι₁ ι₂ : Type u} [Finite ι₁]
    (b₁ : HilbertBasis ι₁ ℂ E) (b₂ : HilbertBasis ι₂ ℂ E) : #ι₁ = #ι₂ := by
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  have hrank₁ : #ι₁ = Module.rank ℂ E := b₁.toOrthonormalBasis.toBasis.mk_eq_rank''
  have hle₂ : #ι₂ ≤ Module.rank ℂ E := b₂.orthonormal.linearIndependent.cardinal_le_rank
  have hlt₂ : #ι₂ < Cardinal.aleph0 := lt_of_le_of_lt hle₂ (hrank₁ ▸ Cardinal.mk_lt_aleph0)
  have _ : Finite ι₂ := Cardinal.lt_aleph0_iff_finite.mp hlt₂
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  exact hrank₁.trans b₂.toOrthonormalBasis.toBasis.mk_eq_rank''.symm

private lemma mk_le_of_hilbertBasis_infinite {ι₁ ι₂ : Type u} [Infinite ι₁]
    (b₁ : HilbertBasis ι₁ ℂ E) (b₂ : HilbertBasis ι₂ ℂ E) : #ι₂ ≤ #ι₁ := by
  let S : ι₁ → Set ι₂ := fun i ↦ {j : ι₂ | ⟪b₁ i, b₂ j⟫_ℂ ≠ 0}
  have hS_cnt : ∀ i : ι₁, (S i).Countable := by
    intro i
    have hsum : Summable (fun j : ι₂ ↦ ‖(b₂.repr (b₁ i)) j‖ ^ (2 : ℝ)) := by
      simpa using (b₂.repr (b₁ i)).2.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    have hsupp : Function.support (fun j : ι₂ ↦ ‖(b₂.repr (b₁ i)) j‖ ^ (2 : ℝ)) = S i := by
      ext j
      simp only [Function.mem_support, S, mem_ofPred_eq, ne_eq]
      rw [Real.rpow_eq_zero (norm_nonneg _) (by norm_num : (2 : ℝ) ≠ 0), norm_eq_zero,
        b₂.repr_apply_apply]
      constructor <;> intro h h0 <;> exact h (by rw [← inner_conj_symm, h0, map_zero])
    exact hsupp ▸ hsum.countable_support
  have hsurj : Function.Surjective (fun p : Σ i : ι₁, S i ↦ (p.2 : ι₂)) := by
    intro j
    by_contra h; push Not at h
    have hzero : ∀ i : ι₁, b₁.repr (b₂ j) i = 0 := fun i ↦ by
      rw [b₁.repr_apply_apply]; by_contra hne; exact h ⟨i, ⟨j, hne⟩⟩ rfl
    have hrepr0 : b₁.repr (b₂ j) = 0 := lp.ext (funext hzero)
    have hbj0 : b₂ j = 0 := b₁.repr.injective (by rw [hrepr0, map_zero])
    have h1 : ‖b₂ j‖ = 1 := b₂.orthonormal.1 j
    rw [hbj0, norm_zero] at h1; norm_num at h1
  calc #ι₂ ≤ #(Σ i : ι₁, S i) := Cardinal.mk_le_of_surjective hsurj
    _ = Cardinal.sum (fun i : ι₁ ↦ #(S i)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ι₁ ↦ Cardinal.aleph0) :=
      Cardinal.sum_le_sum _ _ fun i ↦ Cardinal.mk_le_aleph0_iff.mpr (hS_cnt i).to_subtype
    _ = #ι₁ * Cardinal.aleph0 := Cardinal.sum_const' _ _
    _ = #ι₁ := Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk ι₁)

private lemma mk_eq_of_hilbertBasis {ι₁ ι₂ : Type u}
    (b₁ : HilbertBasis ι₁ ℂ E) (b₂ : HilbertBasis ι₂ ℂ E) : #ι₁ = #ι₂ := by
  by_cases h₁ : Finite ι₁
  · exact mk_eq_of_hilbertBasis_finite b₁ b₂
  · by_cases h₂ : Finite ι₂
    · exact (mk_eq_of_hilbertBasis_finite b₂ b₁).symm
    · have _ : Infinite ι₁ := not_finite_iff_infinite.mp h₁
      have _ : Infinite ι₂ := not_finite_iff_infinite.mp h₂
      exact le_antisymm
        (mk_le_of_hilbertBasis_infinite b₂ b₁) (mk_le_of_hilbertBasis_infinite b₁ b₂)

/-- **Basis independence of Hilbert-space dimension**: every orthonormal Hilbert basis of `E`
has index cardinality equal to `hilbertDim E`. -/
theorem hilbertDim_eq_mk_of_hilbertBasis [CompleteSpace E] {ι : Type u}
    (b : HilbertBasis ι ℂ E) : hilbertDim E = #ι := by
  rw [hilbertDim_def]
  exact mk_eq_of_hilbertBasis (exists_hilbertBasis ℂ E).choose_spec.choose b

end BasisInvariance

/-- **Unitary invariance of Hilbert-space dimension**: linearly isometric complex Hilbert spaces
have equal Hilbert-space dimension. -/
theorem hilbertDim_eq_of_linearIsometryEquiv {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) : hilbertDim E = hilbertDim F := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ E
  let b' : HilbertBasis s ℂ F := HilbertBasis.ofRepr (e.symm.trans b.repr)
  rw [hilbertDim_eq_mk_of_hilbertBasis b, hilbertDim_eq_mk_of_hilbertBasis b']

/-- A complex Hilbert space has Hilbert-space dimension `0` iff it is trivial. -/
theorem hilbertDim_eq_zero_iff (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    hilbertDim E = 0 ↔ Subsingleton E := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ E
  rw [hilbertDim_eq_mk_of_hilbertBasis b, Cardinal.mk_eq_zero_iff]
  refine ⟨fun hempty ↦ ⟨fun _ _ ↦ b.repr.injective (lp.ext (funext fun i ↦ hempty.elim i))⟩,
    fun _ ↦ ⟨fun i ↦ ?_⟩⟩
  have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
  rw [Subsingleton.elim (b i) 0, norm_zero] at h1; norm_num at h1

/-- For a finite-dimensional complex Hilbert space `E`, `hilbertDim E = Module.rank ℂ E`. -/
theorem hilbertDim_eq_rank_of_finiteDimensional (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] : hilbertDim E = Module.rank ℂ E := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ E
  have hle : #s ≤ Module.rank ℂ E := b.orthonormal.linearIndependent.cardinal_le_rank
  have hlt : #s < Cardinal.aleph0 := lt_of_le_of_lt hle (Module.rank_lt_aleph0 ℂ E)
  have _ : Finite s := Cardinal.lt_aleph0_iff_finite.mp hlt
  let _ : Fintype s := Fintype.ofFinite s
  rw [hilbertDim_eq_mk_of_hilbertBasis b]
  exact b.toOrthonormalBasis.toBasis.mk_eq_rank''

end HilbertDim

/-! ### Hilbert Basis and Hilbert-Space Dimension of `lp G 2` -/

section LpTwo

section LpTwoBasis

variable {ι : Type*} [DecidableEq ι]
variable {G : ι → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)]

private lemma orthonormal_single_hilbertBasis {s : ι → Type*}
    (b : ∀ k : ι, HilbertBasis (s k) ℂ (G k)) :
    Orthonormal ℂ (fun p : Σ k : ι, s k ↦ (lp.single 2 p.1 (b p.1 p.2) : lp G 2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
  rw [lp.inner_single_right]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [lp.coeFn_single, Pi.single_eq_same, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    convert (orthonormal_iff_ite.mp (b k₁).orthonormal) j₁ j₂
  · have hne : (⟨k₁, j₁⟩ : Σ k : ι, s k) ≠ ⟨k₂, j₂⟩ := fun h ↦ hk (congrArg Sigma.fst h)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
    simp only [lp.coeFn_single, Pi.single_eq_of_ne (Ne.symm hk), inner_zero_left]

private lemma orthogonal_span_single_hilbertBasis_eq_bot {s : ι → Type*}
    (b : ∀ k : ι, HilbertBasis (s k) ℂ (G k)) :
    (Submodule.span ℂ
      (Set.range (fun p : Σ k : ι, s k ↦ (lp.single 2 p.1 (b p.1 p.2) : lp G 2))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  rw [Submodule.mem_orthogonal'] at hu
  apply lp.ext; funext k
  rw [lp.coeFn_zero, Pi.zero_apply]
  apply (b k).repr.injective
  rw [map_zero]; apply lp.ext; funext j
  rw [(b k).repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, ← inner_conj_symm,
    ← lp.inner_single_right k (b k j) u, hu _ (Submodule.subset_span ⟨⟨k, j⟩, rfl⟩), map_zero]

/-- The orthonormal Hilbert basis of `lp G 2` formed by embedding a family of fiberwise
orthonormal Hilbert bases `b k : HilbertBasis (s k) ℂ (G k)` via `lp.single 2 k`. -/
noncomputable def hilbertBasisLpTwo [∀ k, CompleteSpace (G k)] {s : ι → Type*}
    (b : ∀ k : ι, HilbertBasis (s k) ℂ (G k)) : HilbertBasis (Σ k : ι, s k) ℂ (lp G 2) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_single_hilbertBasis b) (orthogonal_span_single_hilbertBasis_eq_bot b)

@[simp]
theorem hilbertBasisLpTwo_apply [∀ k, CompleteSpace (G k)] {s : ι → Type*}
    (b : ∀ k : ι, HilbertBasis (s k) ℂ (G k)) (p : Σ k : ι, s k) :
    hilbertBasisLpTwo b p = lp.single 2 p.1 (b p.1 p.2) := by
  change (HilbertBasis.mkOfOrthogonalEqBot _ _) p = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

end LpTwoBasis

/-- **Additivity of Hilbert-space dimension over $\ell^2$ direct sums**:
`hilbertDim (lp G 2) = ∑_k hilbertDim (G k)`. -/
theorem hilbertDim_lp_two {ι : Type u} {G : ι → Type u}
    [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)] [∀ k, CompleteSpace (G k)] :
    hilbertDim (lp G 2) = Cardinal.sum (fun k : ι ↦ hilbertDim (G k)) := by
  classical
  let s : ι → Type u := fun k ↦ (exists_hilbertBasis ℂ (G k)).choose
  let b : ∀ k : ι, HilbertBasis (s k) ℂ (G k) :=
    fun k ↦ (exists_hilbertBasis ℂ (G k)).choose_spec.choose
  rw [hilbertDim_eq_mk_of_hilbertBasis (hilbertBasisLpTwo b), Cardinal.mk_sigma]
  exact congrArg Cardinal.sum (funext fun k ↦ (hilbertDim_eq_mk_of_hilbertBasis (b k)).symm)

end LpTwo

/-! ### Hilbert-Space Deficiency Indices -/

section HilbertDeficiencyIndex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert-space deficiency index $n_z(T)$ of `T : H →ₗ.[ℂ] H` at `z : ℂ`, defined as the
Hilbert-space dimension of the closure of `ker(T† - z I)` (which equals `T.deficiencySubspace z`
whenever `T` is densely defined). -/
noncomputable def hilbertDeficiencyIndex (T : H →ₗ.[ℂ] H) (z : ℂ) : Cardinal.{u} :=
  @hilbertDim (T.deficiencySubspace z).topologicalClosure _ _
    (T.deficiencySubspace z).isClosed_topologicalClosure.completeSpace_coe

theorem hilbertDeficiencyIndex_def (T : H →ₗ.[ℂ] H) (z : ℂ) :
    hilbertDeficiencyIndex T z =
      @hilbertDim (T.deficiencySubspace z).topologicalClosure _ _
        (T.deficiencySubspace z).isClosed_topologicalClosure.completeSpace_coe := by rfl

/-- The positive Hilbert-space deficiency index $n_+(T) = \dim_{\mathrm{Hilb}} \ker(T^* - iI)$. -/
noncomputable def hilbertDeficiencyIndexPlus (T : H →ₗ.[ℂ] H) : Cardinal.{u} :=
  hilbertDeficiencyIndex T I

theorem hilbertDeficiencyIndexPlus_def (T : H →ₗ.[ℂ] H) :
    hilbertDeficiencyIndexPlus T = hilbertDeficiencyIndex T I := by rfl

/-- The negative Hilbert-space deficiency index $n_-(T) = \dim_{\mathrm{Hilb}} \ker(T^* + iI)$. -/
noncomputable def hilbertDeficiencyIndexMinus (T : H →ₗ.[ℂ] H) : Cardinal.{u} :=
  hilbertDeficiencyIndex T (-I)

theorem hilbertDeficiencyIndexMinus_def (T : H →ₗ.[ℂ] H) :
    hilbertDeficiencyIndexMinus T = hilbertDeficiencyIndex T (-I) := by rfl

private noncomputable def submoduleEqLinearIsometryEquiv {S₁ S₂ : Submodule ℂ H}
    (h : S₁ = S₂) : S₁ ≃ₗᵢ[ℂ] S₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  norm_map' _ := rfl

/-- For densely defined `T`, `hilbertDeficiencyIndex T z` equals `hilbertDim` of
`T.deficiencySubspace z`. -/
theorem hilbertDeficiencyIndex_eq_hilbertDim {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (z : ℂ) :
    hilbertDeficiencyIndex T z =
      @hilbertDim (T.deficiencySubspace z) _ _
        (LinearPMap.isClosed_deficiencySubspace hd z).completeSpace_coe := by
  let _ := (T.deficiencySubspace z).isClosed_topologicalClosure.completeSpace_coe
  let _ := (LinearPMap.isClosed_deficiencySubspace hd z).completeSpace_coe
  have hcl : (T.deficiencySubspace z).topologicalClosure = T.deficiencySubspace z :=
    (LinearPMap.isClosed_deficiencySubspace hd z).submodule_topologicalClosure_eq
  rw [hilbertDeficiencyIndex_def]
  exact hilbertDim_eq_of_linearIsometryEquiv (submoduleEqLinearIsometryEquiv hcl)

/-- For densely defined `T`, `hilbertDeficiencyIndex T z = 0 ↔ T.deficiencySubspace z = ⊥`. -/
theorem hilbertDeficiencyIndex_eq_zero_iff {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (z : ℂ) :
    hilbertDeficiencyIndex T z = 0 ↔ T.deficiencySubspace z = ⊥ := by
  let _ := (LinearPMap.isClosed_deficiencySubspace hd z).completeSpace_coe
  rw [hilbertDeficiencyIndex_eq_hilbertDim hd z, hilbertDim_eq_zero_iff]
  exact Submodule.subsingleton_iff_eq_bot

/-- For densely defined `T`, `hilbertDeficiencyIndexPlus T = 0 ↔ T.deficiencyPlus = ⊥`. -/
theorem hilbertDeficiencyIndexPlus_eq_zero_iff {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) :
    hilbertDeficiencyIndexPlus T = 0 ↔ T.deficiencyPlus = ⊥ := by
  rw [hilbertDeficiencyIndexPlus_def, LinearPMap.deficiencyPlus_def]
  exact hilbertDeficiencyIndex_eq_zero_iff hd I

/-- For densely defined `T`, `hilbertDeficiencyIndexMinus T = 0 ↔ T.deficiencyMinus = ⊥`. -/
theorem hilbertDeficiencyIndexMinus_eq_zero_iff {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) :
    hilbertDeficiencyIndexMinus T = 0 ↔ T.deficiencyMinus = ⊥ := by
  rw [hilbertDeficiencyIndexMinus_def, LinearPMap.deficiencyMinus_def]
  exact hilbertDeficiencyIndex_eq_zero_iff hd (-I)

/-- When `T.deficiencySubspace z` is finite-dimensional, `hilbertDeficiencyIndex T z` agrees
with `Module.rank ℂ (T.deficiencySubspace z)`. -/
theorem hilbertDeficiencyIndex_eq_rank_of_finiteDimensional {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (z : ℂ) [FiniteDimensional ℂ (T.deficiencySubspace z)] :
    hilbertDeficiencyIndex T z = Module.rank ℂ (T.deficiencySubspace z) := by
  let _ := (LinearPMap.isClosed_deficiencySubspace hd z).completeSpace_coe
  rw [hilbertDeficiencyIndex_eq_hilbertDim hd z]
  exact hilbertDim_eq_rank_of_finiteDimensional (T.deficiencySubspace z)

/-- When `T.deficiencyPlus` is finite-dimensional, `hilbertDeficiencyIndexPlus T` agrees with
`T.deficiencyIndexPlus`. -/
theorem hilbertDeficiencyIndexPlus_eq_deficiencyIndexPlus_of_finiteDimensional {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) [FiniteDimensional ℂ T.deficiencyPlus] :
    hilbertDeficiencyIndexPlus T = T.deficiencyIndexPlus := by
  rw [hilbertDeficiencyIndexPlus_def, LinearPMap.deficiencyIndexPlus_def,
    LinearPMap.deficiencyPlus_def]
  have _ : FiniteDimensional ℂ (T.deficiencySubspace I) := by rwa [← LinearPMap.deficiencyPlus_def]
  exact hilbertDeficiencyIndex_eq_rank_of_finiteDimensional hd I

/-- When `T.deficiencyMinus` is finite-dimensional, `hilbertDeficiencyIndexMinus T` agrees with
`T.deficiencyIndexMinus`. -/
theorem hilbertDeficiencyIndexMinus_eq_deficiencyIndexMinus_of_finiteDimensional {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) [FiniteDimensional ℂ T.deficiencyMinus] :
    hilbertDeficiencyIndexMinus T = T.deficiencyIndexMinus := by
  rw [hilbertDeficiencyIndexMinus_def, LinearPMap.deficiencyIndexMinus_def,
    LinearPMap.deficiencyMinus_def]
  have _ : FiniteDimensional ℂ (T.deficiencySubspace (-I)) := by
    rwa [← LinearPMap.deficiencyMinus_def]
  exact hilbertDeficiencyIndex_eq_rank_of_finiteDimensional hd (-I)

end HilbertDeficiencyIndex

/-! ### Unitary Conjugation and Closure Invariance -/

section Invariance

variable {H H' : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Unitary conjugation transports deficiency subspaces:
`u ∈ (unitaryConj U T).deficiencySubspace z ↔ U.symm u ∈ T.deficiencySubspace z`. -/
theorem mem_deficiencySubspace_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] H') {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (z : ℂ) (u : H') :
    u ∈ (LinearPMap.unitaryConj U T).deficiencySubspace z ↔ U.symm u ∈ T.deficiencySubspace z := by
  have hdU : Dense ((LinearPMap.unitaryConj U T).domain : Set H') :=
    (LinearPMap.dense_unitaryConj_domain_iff U T).mpr hd
  rw [LinearPMap.deficiencySubspace_eq_range_orthogonal hdU z,
    LinearPMap.deficiencySubspace_eq_range_orthogonal hd z,
    Submodule.mem_orthogonal', Submodule.mem_orthogonal']
  constructor
  · intro hU y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    let w : (LinearPMap.unitaryConj U T).domain :=
      ⟨U (x : H), LinearPMap.map_mem_unitaryConj_domain U T x⟩
    have hw : (LinearPMap.unitaryConj U T).smulSub (conj z) w = U (T.smulSub (conj z) x) := by
      rw [LinearPMap.smulSub_apply, LinearPMap.smulSub_apply]
      change conj z • U (x : H) - LinearPMap.unitaryConj U T w = U (conj z • (x : H) - T x)
      rw [LinearPMap.unitaryConj_apply_map U T x, map_sub, map_smul]
    have h1 := hU _ (LinearMap.mem_range.mpr ⟨w, rfl⟩)
    rw [hw] at h1
    simpa only [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm] using h1
  · intro hT y hy
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hy
    let x : T.domain := ⟨U.symm (w : H'), LinearPMap.mem_unitaryConj_domain_iff.mp w.2⟩
    have hx : (LinearPMap.unitaryConj U T).smulSub (conj z) w = U (T.smulSub (conj z) x) := by
      rw [LinearPMap.smulSub_apply, LinearPMap.smulSub_apply]
      change conj z • (w : H') - LinearPMap.unitaryConj U T w = U (conj z • U.symm (w : H') - T x)
      rw [LinearPMap.unitaryConj_apply U T w, map_sub, map_smul, U.apply_symm_apply]
    have h1 := hT _ (LinearMap.mem_range.mpr ⟨x, rfl⟩)
    rw [hx]
    simpa only [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm] using h1

/-- Isometric equivalence between `T.deficiencySubspace z` and
`(LinearPMap.unitaryConj U T).deficiencySubspace z` induced by `U : H ≃ₗᵢ[ℂ] H'`. -/
noncomputable def deficiencySubspaceUnitaryConjEquiv (U : H ≃ₗᵢ[ℂ] H') {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (z : ℂ) :
    T.deficiencySubspace z ≃ₗᵢ[ℂ] (LinearPMap.unitaryConj U T).deficiencySubspace z where
  toFun x := ⟨U x.1, by
    rw [mem_deficiencySubspace_unitaryConj_iff U hd z, U.symm_apply_apply]; exact x.2⟩
  invFun y := ⟨U.symm y.1, (mem_deficiencySubspace_unitaryConj_iff U hd z y.1).mp y.2⟩
  left_inv x := Subtype.ext (U.symm_apply_apply x.1)
  right_inv y := Subtype.ext (U.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add U x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul U c x.1)
  norm_map' x := U.norm_map x.1

/-- Unitary conjugation preserves Hilbert-space deficiency indices at every `z : ℂ`. -/
theorem hilbertDeficiencyIndex_unitaryConj (U : H ≃ₗᵢ[ℂ] H') {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (z : ℂ) :
    hilbertDeficiencyIndex (LinearPMap.unitaryConj U T) z = hilbertDeficiencyIndex T z := by
  have hdU := (LinearPMap.dense_unitaryConj_domain_iff U T).mpr hd
  let _ := (LinearPMap.isClosed_deficiencySubspace hd z).completeSpace_coe
  let _ := (LinearPMap.isClosed_deficiencySubspace hdU z).completeSpace_coe
  rw [hilbertDeficiencyIndex_eq_hilbertDim hdU z, hilbertDeficiencyIndex_eq_hilbertDim hd z]
  exact (hilbertDim_eq_of_linearIsometryEquiv (deficiencySubspaceUnitaryConjEquiv U hd z)).symm

/-- Unitary conjugation preserves `hilbertDeficiencyIndexPlus`. -/
theorem hilbertDeficiencyIndexPlus_unitaryConj (U : H ≃ₗᵢ[ℂ] H') {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) :
    hilbertDeficiencyIndexPlus (LinearPMap.unitaryConj U T) = hilbertDeficiencyIndexPlus T :=
  hilbertDeficiencyIndex_unitaryConj U hd I

/-- Unitary conjugation preserves `hilbertDeficiencyIndexMinus`. -/
theorem hilbertDeficiencyIndexMinus_unitaryConj (U : H ≃ₗᵢ[ℂ] H') {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) :
    hilbertDeficiencyIndexMinus (LinearPMap.unitaryConj U T) = hilbertDeficiencyIndexMinus T :=
  hilbertDeficiencyIndex_unitaryConj U hd (-I)

/-- Taking the closure of a densely defined closable operator preserves every deficiency subspace
(since `T.closure† = T†`). -/
theorem deficiencySubspace_closure {T : H →ₗ.[ℂ] H}
    (hc : T.IsClosable) (hd : Dense (T.domain : Set H)) (z : ℂ) :
    T.closure.deficiencySubspace z = T.deficiencySubspace z := by
  ext u
  rw [LinearPMap.mem_deficiencySubspace_iff, LinearPMap.mem_deficiencySubspace_iff,
    hc.adjoint_closure hd]

/-- Taking the closure of a densely defined closable operator preserves Hilbert-space deficiency
indices at every `z : ℂ`. -/
theorem hilbertDeficiencyIndex_closure {T : H →ₗ.[ℂ] H}
    (hc : T.IsClosable) (hd : Dense (T.domain : Set H)) (z : ℂ) :
    hilbertDeficiencyIndex T.closure z = hilbertDeficiencyIndex T z := by
  have hdcl := LinearPMap.dense_closure_domain hd
  let _ := (LinearPMap.isClosed_deficiencySubspace hdcl z).completeSpace_coe
  let _ := (LinearPMap.isClosed_deficiencySubspace hd z).completeSpace_coe
  rw [hilbertDeficiencyIndex_eq_hilbertDim hdcl z, hilbertDeficiencyIndex_eq_hilbertDim hd z]
  exact hilbertDim_eq_of_linearIsometryEquiv
    (submoduleEqLinearIsometryEquiv (deficiencySubspace_closure hc hd z))

/-- Taking the closure of a densely defined closable operator preserves
`hilbertDeficiencyIndexPlus`. -/
theorem hilbertDeficiencyIndexPlus_closure {T : H →ₗ.[ℂ] H}
    (hc : T.IsClosable) (hd : Dense (T.domain : Set H)) :
    hilbertDeficiencyIndexPlus T.closure = hilbertDeficiencyIndexPlus T :=
  hilbertDeficiencyIndex_closure hc hd I

/-- Taking the closure of a densely defined closable operator preserves
`hilbertDeficiencyIndexMinus`. -/
theorem hilbertDeficiencyIndexMinus_closure {T : H →ₗ.[ℂ] H}
    (hc : T.IsClosable) (hd : Dense (T.domain : Set H)) :
    hilbertDeficiencyIndexMinus T.closure = hilbertDeficiencyIndexMinus T :=
  hilbertDeficiencyIndex_closure hc hd (-I)

end Invariance

/-! ### Lemma 1: Full Cardinal Sum Formula -/

section LemmaOneCardinalSum

variable {ι : Type u}
variable {G : ι → Type u}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)] [∀ k, CompleteSpace (G k)]

private lemma memℓp_two_of_norm_eq {E F : ι → Type u}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedAddCommGroup (F k)]
    {x : ∀ k, E k} {y : ∀ k, F k} (hx : Memℓp x 2) (h : ∀ k : ι, ‖x k‖ = ‖y k‖) :
    Memℓp y 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp] at hx ⊢
  simpa [h] using hx

private lemma lp_norm_eq_of_norm_coord_eq {E F : ι → Type u}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedAddCommGroup (F k)]
    (x : lp E 2) (y : lp F 2) (h : ∀ k : ι, ‖x k‖ = ‖y k‖) : ‖x‖ = ‖y‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp x, lp.norm_eq_tsum_rpow hp y]
  exact congrArg (· ^ _) (tsum_congr fun k ↦ by rw [h k])

/-- Isometric equivalence between `C.deficiencySubspace z` and
`lp (fun k : ι ↦ (T k).deficiencySubspace z) 2` (`Quantum_confinement.tex:393-395`). -/
noncomputable def deficiencySubspace_equiv_lp [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩) (z : ℂ) :
    C.deficiencySubspace z ≃ₗᵢ[ℂ] lp (fun k : ι ↦ (T k).deficiencySubspace z) 2 where
  toFun u :=
    ⟨fun k ↦ ⟨(u : lp G 2) k,
      (mem_deficiencySubspace_iff_coord_mem_deficiencySubspace hdT h_single h_comp z u.1).mp
        u.2 k⟩,
      memℓp_two_of_norm_eq u.1.2 fun _ ↦ rfl⟩
  invFun v :=
    ⟨⟨fun k ↦ ((v k : (T k).deficiencySubspace z) : G k), memℓp_two_of_norm_eq v.2 fun _ ↦ rfl⟩,
      (mem_deficiencySubspace_iff_coord_mem_deficiencySubspace hdT h_single h_comp z _).mpr
        fun k ↦ (v k).2⟩
  left_inv _ := Subtype.ext (lp.ext (funext fun _ ↦ rfl))
  right_inv _ := lp.ext (funext fun _ ↦ Subtype.ext rfl)
  map_add' _ _ := lp.ext (funext fun _ ↦ Subtype.ext rfl)
  map_smul' _ _ := lp.ext (funext fun _ ↦ Subtype.ext rfl)
  norm_map' u := lp_norm_eq_of_norm_coord_eq
    (⟨fun k ↦ ⟨(u : lp G 2) k, _⟩, _⟩ : lp (fun k : ι ↦ (T k).deficiencySubspace z) 2)
    (u : lp G 2) fun _ ↦ rfl

/-- Isometric equivalence between `(algDirectSumOp T).deficiencySubspace z` and
`lp (fun k : ι ↦ (T k).deficiencySubspace z) 2` (`Quantum_confinement.tex:393-395`). -/
noncomputable def deficiencySubspace_algDirectSumOp_equiv {T : ∀ k : ι, G k →ₗ.[ℂ] G k}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k))) (z : ℂ) :
    (algDirectSumOp T).deficiencySubspace z ≃ₗᵢ[ℂ]
      lp (fun k : ι ↦ (T k).deficiencySubspace z) 2 := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact deficiencySubspace_equiv_lp hdT (exists_algDirectSumOp_single T)
    (fun w k ↦ ⟨((mem_algDirectSumOp_domain_iff T (w : lp G 2)).mp w.2).2 k,
      algDirectSumOp_apply_coord T w k⟩) z

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`, general cardinal sum at
any `z : ℂ`): `hilbertDeficiencyIndex C z = ∑_k hilbertDeficiencyIndex (T k) z`. -/
theorem hilbertDeficiencyIndex_eq_sum [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩) (z : ℂ) :
    hilbertDeficiencyIndex C z = Cardinal.sum (fun k : ι ↦ hilbertDeficiencyIndex (T k) z) := by
  have hdC := dense_domain_of_single_mem hdT fun k x ↦ (h_single k x).1
  let _ := (LinearPMap.isClosed_deficiencySubspace hdC z).completeSpace_coe
  let _ : ∀ k : ι, CompleteSpace ((T k).deficiencySubspace z) :=
    fun k ↦ (LinearPMap.isClosed_deficiencySubspace (hdT k) z).completeSpace_coe
  rw [hilbertDeficiencyIndex_eq_hilbertDim hdC z,
    hilbertDim_eq_of_linearIsometryEquiv (deficiencySubspace_equiv_lp hdT h_single h_comp z),
    hilbertDim_lp_two]
  exact congrArg Cardinal.sum (funext fun k ↦ (hilbertDeficiencyIndex_eq_hilbertDim (hdT k) z).symm)

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`):
$n_+(C) = \sum_k n_+(T_k)$. -/
theorem hilbertDeficiencyIndexPlus_eq_sum [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩) :
    hilbertDeficiencyIndexPlus C = Cardinal.sum (fun k : ι ↦ hilbertDeficiencyIndexPlus (T k)) :=
  hilbertDeficiencyIndex_eq_sum hdT h_single h_comp I

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`):
$n_-(C) = \sum_k n_-(T_k)$. -/
theorem hilbertDeficiencyIndexMinus_eq_sum [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩) :
    hilbertDeficiencyIndexMinus C = Cardinal.sum (fun k : ι ↦ hilbertDeficiencyIndexMinus (T k)) :=
  hilbertDeficiencyIndex_eq_sum hdT h_single h_comp (-I)

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`) for `algDirectSumOp T` at
any `z : ℂ`: $n_z(\bigoplus_k T_k) = \sum_k n_z(T_k)$. -/
theorem hilbertDeficiencyIndex_algDirectSumOp {T : ∀ k : ι, G k →ₗ.[ℂ] G k}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k))) (z : ℂ) :
    hilbertDeficiencyIndex (algDirectSumOp T) z =
      Cardinal.sum (fun k : ι ↦ hilbertDeficiencyIndex (T k) z) := by
  classical
  exact hilbertDeficiencyIndex_eq_sum hdT (exists_algDirectSumOp_single T)
    (fun w k ↦ ⟨((mem_algDirectSumOp_domain_iff T (w : lp G 2)).mp w.2).2 k,
      algDirectSumOp_apply_coord T w k⟩) z

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`) for the algebraic direct
sum $\widetilde{C_\alpha} = \bigoplus_k T_k$: $n_+(\widetilde{C_\alpha}) = \sum_k n_+(T_k)$. -/
theorem hilbertDeficiencyIndexPlus_algDirectSumOp {T : ∀ k : ι, G k →ₗ.[ℂ] G k}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k))) :
    hilbertDeficiencyIndexPlus (algDirectSumOp T) =
      Cardinal.sum (fun k : ι ↦ hilbertDeficiencyIndexPlus (T k)) :=
  hilbertDeficiencyIndex_algDirectSumOp hdT I

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`) for the algebraic direct
sum $\widetilde{C_\alpha} = \bigoplus_k T_k$: $n_-(\widetilde{C_\alpha}) = \sum_k n_-(T_k)$. -/
theorem hilbertDeficiencyIndexMinus_algDirectSumOp {T : ∀ k : ι, G k →ₗ.[ℂ] G k}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k))) :
    hilbertDeficiencyIndexMinus (algDirectSumOp T) =
      Cardinal.sum (fun k : ι ↦ hilbertDeficiencyIndexMinus (T k)) :=
  hilbertDeficiencyIndex_algDirectSumOp hdT (-I)

end LemmaOneCardinalSum

end Papers.arxiv_2101_04412
