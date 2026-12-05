module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giordano Santilli, Daniele Taufer,
   "First-degree prime ideals of composite extensions", arXiv:2111.04660,
   https://arxiv.org/abs/2111.04660, DOI: https://doi.org/10.1515/jmc-2024-0036. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Minpoly.Resultant
public import Mathlib.FieldTheory.LinearDisjoint

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Linearly Disjoint Extensions and Compositum Primitive Elements

Formalization of the linear-disjointness criteria, compositum primitive-element theorem, and
resultant minimal-polynomial formulas (binary and iterated) of Giordano Santilli and Daniele
Taufer, *First-degree prime ideals of composite extensions* (`arXiv:2111.04660v3`,
`main.tex`, lines 245–318, 820–848, and 927–952).

1. **Subalgebra linear disjointness**: `injective_productMap_val_iff` identifies
   `Subalgebra.LinearDisjoint` with injectivity of `Algebra.TensorProduct.productMap A.val B.val`,
   and `linearDisjoint_tfae` proves the four-way equivalence with basis linear independence over
   `B`, over `A`, and of pairwise basis products over `k` for arbitrary field extensions `Ω / k`.
2. **Degree and normality criteria for number fields**: `linearDisjoint_iff_finrank_sup`
   characterizes linear disjointness of finite extensions `L₁, L₂` of `ℚ` inside a common
   characteristic-zero overfield `E` by `[L₁ ⊔ L₂ : ℚ] = [L₁ : ℚ] * [L₂ : ℚ]`, and
   `linearDisjoint_iff_inf_eq_bot_of_normal` characterizes it by `L₁ ⊓ L₂ = ⊥` when either
   `L₁ / ℚ` or `L₂ / ℚ` is normal.
3. **Additive primitive generation and resultant minimal polynomials**: for algebraic elements
   `α, β : E` over `ℚ` whose simple extensions `ℚ⟮α⟯` and `ℚ⟮β⟯` are linearly disjoint,
   `adjoin_sup_adjoin_eq_adjoin_add` and `adjoin_pair_eq_adjoin_add` prove
   `ℚ⟮α⟯ ⊔ ℚ⟮β⟯ = ℚ⟮α + β⟯` and `ℚ⟮α, β⟯ = ℚ⟮α + β⟯`, while
   `minpoly_add_eq_addResultant_of_linearDisjoint` and
   `minpoly_int_add_eq_addResultant_of_linearDisjoint` identify the rational and integral minimal
   polynomials of `α + β` with `(minpoly ℚ α).addResultant (minpoly ℚ β)` and
   `(minpoly ℤ α).addResultant (minpoly ℤ β)`. We also extend both results to finite families of
   mutually linearly disjoint extensions (`iSup_adjoin_eq_adjoin_sum_of_finrank_eq_prod` and
   `minpoly_int_sum_eq_iteratedAddResultant`).

## Main declarations

* `injective_productMap_val_iff`, `linearDisjoint_tfae`
* `linearDisjoint_iff_finrank_sup`, `linearDisjoint_iff_inf_eq_bot_of_normal`
* `adjoin_sup_adjoin_eq_adjoin_add`, `adjoin_pair_eq_adjoin_add`
* `minpoly_add_eq_addResultant_of_linearDisjoint`,
  `minpoly_int_add_eq_addResultant_of_linearDisjoint`
* `iteratedAddResultant`, `iSup_adjoin_eq_adjoin_sum_of_finrank_eq_prod`,
  `minpoly_int_sum_eq_iteratedAddResultant`

## Source correspondence

* `main.tex` (Section 2.2, lines 245–318; Section 5.1 & 5.3,
  lines 820–848, 927–952):
  * Proposition 2.8: `injective_productMap_val_iff`, `linearDisjoint_tfae` (omitting
    `[Algebra.IsAlgebraic k Ω]`, strictly generalizing Proposition 2.8).
  * Definition 2.9 (linearly disjoint number fields) and Lemma 2.10:
    `IntermediateField.LinearDisjoint`, `linearDisjoint_iff_finrank_sup`.
  * Proposition 2.11: `linearDisjoint_iff_inf_eq_bot_of_normal`.
  * Proposition 2.12: `adjoin_sup_adjoin_eq_adjoin_add`, `adjoin_pair_eq_adjoin_add`.
  * Corollary 2.13: `minpoly_add_eq_addResultant_of_linearDisjoint`,
    `minpoly_int_add_eq_addResultant_of_linearDisjoint`.
  * Iterated resultant and multi-field compositum (`main.tex:820, 847, 930–949`):
    `iteratedAddResultant`, `iSup_adjoin_eq_adjoin_sum_of_finrank_eq_prod`,
    `minpoly_int_sum_eq_iteratedAddResultant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_04660

open Polynomial
open scoped TensorProduct IntermediateField

/-! ### Subalgebra Linear Disjointness Characterizations -/

section SubalgebraLinearDisjoint

open Subalgebra

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Multiplication `Algebra.TensorProduct.productMap A.val B.val : A ⊗[R] B →ₐ[R] S` is injective
if and only if `A` and `B` are linearly disjoint `R`-subalgebras of `S`. -/
theorem injective_productMap_val_iff (A B : Subalgebra R S) :
    Function.Injective (Algebra.TensorProduct.productMap A.val B.val) ↔ A.LinearDisjoint B :=
  linearDisjoint_iff_injective.symm

end CommSemiring

section Field

universe u v

variable {k : Type u} {Ω : Type v} [Field k] [Field Ω] [Algebra k Ω]

/-- For `k`-subalgebras `A` and `B` of a field extension `Ω / k`, the following four conditions are
equivalent:
1. the multiplication map `A ⊗[k] B →ₐ[k] Ω` (`Algebra.TensorProduct.productMap A.val B.val`) is
   injective;
2. every `k`-basis of `A` is linearly independent over `B` in `Ω`;
3. every `k`-basis of `B` is linearly independent over `A` in `Ω`;
4. for every `k`-basis `u` of `A` and every `k`-basis `v` of `B`, the pairwise products
   `u p.1 * v p.2` in `Ω` are `k`-linearly independent. -/
theorem linearDisjoint_tfae (A B : Subalgebra k Ω) :
    List.TFAE
      [Function.Injective (Algebra.TensorProduct.productMap A.val B.val),
       ∀ (ι : Type v) (u : Module.Basis ι k A), LinearIndependent B (fun i ↦ (u i : Ω)),
       ∀ (κ : Type v) (v : Module.Basis κ k B), LinearIndependent A (fun j ↦ (v j : Ω)),
       ∀ (ι κ : Type v) (u : Module.Basis ι k A) (v : Module.Basis κ k B),
         LinearIndependent k (fun p : ι × κ ↦ (u p.1 : Ω) * (v p.2 : Ω))] := by
  tfae_have 1 ↔ 2 := by
    rw [injective_productMap_val_iff]
    refine ⟨fun h ι u ↦ h.linearIndependent_left_of_flat u.linearIndependent, fun h ↦ ?_⟩
    let u := Module.Basis.ofVectorSpace k A
    exact LinearDisjoint.of_basis_left A B u (h _ u)
  tfae_have 1 ↔ 3 := by
    rw [injective_productMap_val_iff]
    refine ⟨fun h κ v ↦ h.linearIndependent_right_of_flat v.linearIndependent, fun h ↦ ?_⟩
    let v := Module.Basis.ofVectorSpace k B
    exact LinearDisjoint.of_basis_right A B v (h _ v)
  tfae_have 1 ↔ 4 := by
    rw [injective_productMap_val_iff]
    refine ⟨fun h ι κ u v ↦
      h.linearIndependent_mul_of_flat_left u.linearIndependent v.linearIndependent, fun h ↦ ?_⟩
    let u := Module.Basis.ofVectorSpace k A
    let v := Module.Basis.ofVectorSpace k B
    exact LinearDisjoint.of_basis_mul A B u v (h _ _ u v)
  tfae_finish

end Field

end SubalgebraLinearDisjoint

/-! ### Linearly Disjoint Number Fields and Compositum Primitive Elements -/

section IntermediateFieldLinearDisjoint

open IntermediateField

section FiniteExtensions

variable {E : Type*} [Field E] [CharZero E]

/-- Two finite-dimensional intermediate fields `L₁, L₂` of `E / ℚ` are linearly disjoint over `ℚ`
if and only if `[L₁ ⊔ L₂ : ℚ] = [L₁ : ℚ] * [L₂ : ℚ]`. -/
theorem linearDisjoint_iff_finrank_sup (L₁ L₂ : IntermediateField ℚ E)
    [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂] :
    L₁.LinearDisjoint L₂ ↔
      Module.finrank ℚ ↥(L₁ ⊔ L₂) = Module.finrank ℚ L₁ * Module.finrank ℚ L₂ :=
  ⟨LinearDisjoint.finrank_sup, LinearDisjoint.of_finrank_sup⟩

/-- Two finite-dimensional intermediate fields `L₁, L₂` of `E / ℚ`, at least one of which is a
normal extension of `ℚ`, are linearly disjoint over `ℚ` if and only if `L₁ ⊓ L₂ = ⊥`. -/
theorem linearDisjoint_iff_inf_eq_bot_of_normal {L₁ L₂ : IntermediateField ℚ E}
    [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂]
    (hnorm : Normal ℚ L₁ ∨ Normal ℚ L₂) :
    L₁.LinearDisjoint L₂ ↔ L₁ ⊓ L₂ = ⊥ := by
  rcases hnorm with h₁ | h₂
  · have : IsGalois ℚ L₁ := isGalois_iff.mpr ⟨inferInstance, h₁⟩
    exact LinearDisjoint.iff_inf_eq_bot
  · have : IsGalois ℚ L₂ := isGalois_iff.mpr ⟨inferInstance, h₂⟩
    rw [linearDisjoint_comm, inf_comm]
    exact LinearDisjoint.iff_inf_eq_bot

end FiniteExtensions

section CompositumPrimitiveElement

private lemma exists_lexMax_complex {S : Finset ℂ} (hS : S.Nonempty) :
    ∃ z₀ ∈ S, ∀ z ∈ S, z.re ≤ z₀.re ∧ (z.re = z₀.re → z.im ≤ z₀.im) := by
  classical
  let hre_ne : (S.image Complex.re).Nonempty := hS.image Complex.re
  let rMax : ℝ := (S.image Complex.re).max' hre_ne
  obtain ⟨z₁, hz₁, hz₁re⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image Complex.re) hre_ne)
  let S₁ : Finset ℂ := S.filter fun z ↦ z.re = rMax
  have hS₁ : S₁.Nonempty := ⟨z₁, Finset.mem_filter.mpr ⟨hz₁, hz₁re⟩⟩
  let him_ne : (S₁.image Complex.im).Nonempty := hS₁.image Complex.im
  let iMax : ℝ := (S₁.image Complex.im).max' him_ne
  obtain ⟨z₀, hz₀S₁, hz₀im⟩ := Finset.mem_image.mp (Finset.max'_mem (S₁.image Complex.im) him_ne)
  obtain ⟨hz₀S, hz₀re⟩ := Finset.mem_filter.mp hz₀S₁
  refine ⟨z₀, hz₀S, fun z hz ↦ ⟨?_, fun hre ↦ ?_⟩⟩
  · rw [hz₀re]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem Complex.re hz)
  · rw [hz₀im]
    exact Finset.le_max' _ _
      (Finset.mem_image_of_mem Complex.im (Finset.mem_filter.mpr ⟨hz, hre.trans hz₀re⟩))

private lemma eq_of_add_eq_of_lexMax_complex {S T : Finset ℂ} {z₀ z w₀ w : ℂ}
    (hz₀ : ∀ u ∈ S, u.re ≤ z₀.re ∧ (u.re = z₀.re → u.im ≤ z₀.im))
    (hw₀ : ∀ v ∈ T, v.re ≤ w₀.re ∧ (v.re = w₀.re → v.im ≤ w₀.im))
    (hz : z ∈ S) (hw : w ∈ T) (hadd : z + w = z₀ + w₀) :
    z = z₀ ∧ w = w₀ := by
  have hre_sum : z.re + w.re = z₀.re + w₀.re := by simpa using congrArg Complex.re hadd
  have him_sum : z.im + w.im = z₀.im + w₀.im := by simpa using congrArg Complex.im hadd
  have hz_re_le : z.re ≤ z₀.re := (hz₀ z hz).1
  have hw_re_le : w.re ≤ w₀.re := (hw₀ w hw).1
  have hz_re : z.re = z₀.re := by linarith
  have hw_re : w.re = w₀.re := by linarith
  have hz_im_le : z.im ≤ z₀.im := (hz₀ z hz).2 hz_re
  have hw_im_le : w.im ≤ w₀.im := (hw₀ w hw).2 hw_re
  have hz_im : z.im = z₀.im := by linarith
  have hw_im : w.im = w₀.im := by linarith
  exact ⟨Complex.ext hz_re hz_im, Complex.ext hw_re hw_im⟩

variable {E : Type*} [Field E] [CharZero E]

/-- If `α, β : E` are algebraic over `ℚ` and `ℚ⟮α⟯` and `ℚ⟮β⟯` are linearly disjoint over `ℚ`,
then their compositum `ℚ⟮α⟯ ⊔ ℚ⟮β⟯` equals `ℚ⟮α + β⟯`. -/
theorem adjoin_sup_adjoin_eq_adjoin_add {α β : E} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) :
    ℚ⟮α⟯ ⊔ ℚ⟮β⟯ = ℚ⟮α + β⟯ := by
  classical
  have hαi : IsIntegral ℚ α := hα.isIntegral
  have hβi : IsIntegral ℚ β := hβ.isIntegral
  have hfdα : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hαi
  have hfdβ : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional hβi
  let K₁ : IntermediateField ℚ E := ℚ⟮α⟯ ⊔ ℚ⟮β⟯
  have hfdK₁ : FiniteDimensional ℚ K₁ := IntermediateField.finiteDimensional_sup ℚ⟮α⟯ ℚ⟮β⟯
  let α₁ : K₁ := ⟨α, (le_sup_left : ℚ⟮α⟯ ≤ K₁) (mem_adjoin_simple_self ℚ α)⟩
  let β₁ : K₁ := ⟨β, (le_sup_right : ℚ⟮β⟯ ≤ K₁) (mem_adjoin_simple_self ℚ β)⟩
  set f : ℚ[X] := minpoly ℚ α
  set g : ℚ[X] := minpoly ℚ β
  let Sf : Finset ℂ := (f.aroots ℂ).toFinset
  let Sg : Finset ℂ := (g.aroots ℂ).toFinset
  have haeval_α₁ : aeval α₁ f = 0 := by
    apply K₁.val.injective
    rw [map_zero]
    exact (aeval_algHom_apply K₁.val α₁ f).symm.trans (minpoly.aeval ℚ α)
  have haeval_β₁ : aeval β₁ g = 0 := by
    apply K₁.val.injective
    rw [map_zero]
    exact (aeval_algHom_apply K₁.val β₁ g).symm.trans (minpoly.aeval ℚ β)
  have hmem_Sf : ∀ σ : K₁ →ₐ[ℚ] ℂ, σ α₁ ∈ Sf := fun σ ↦ by
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨minpoly.ne_zero hαi, ?_⟩
    rw [aeval_algHom_apply, haeval_α₁, map_zero]
  have hmem_Sg : ∀ σ : K₁ →ₐ[ℚ] ℂ, σ β₁ ∈ Sg := fun σ ↦ by
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨minpoly.ne_zero hβi, ?_⟩
    rw [aeval_algHom_apply, haeval_β₁, map_zero]
  let Φ : (K₁ →ₐ[ℚ] ℂ) → ↥(Sf ×ˢ Sg) :=
    fun σ ↦ ⟨(σ α₁, σ β₁), Finset.mem_product.mpr ⟨hmem_Sf σ, hmem_Sg σ⟩⟩
  have hK₁_adjoin : K₁ = adjoin ℚ ({α, β} : Set E) := by
    rw [Set.insert_eq, adjoin_union]
  have hΦ_inj : Function.Injective Φ := by
    intro σ₁ σ₂ hΦ
    have h₁ : σ₁ α₁ = σ₂ α₁ := congrArg (Prod.fst ∘ Subtype.val) hΦ
    have h₂ : σ₁ β₁ = σ₂ β₁ := congrArg (Prod.snd ∘ Subtype.val) hΦ
    refine algHom_ext_of_eq_adjoin ℚ hK₁_adjoin fun x hx ↦ ?_
    rcases hx with rfl | rfl
    · exact h₁
    · exact h₂
  have hcard_hom : Fintype.card (K₁ →ₐ[ℚ] ℂ) = f.natDegree * g.natDegree := by
    rw [AlgHom.card ℚ K₁ ℂ]
    exact hdisj.finrank_sup.trans (by rw [adjoin.finrank hαi, adjoin.finrank hβi])
  have hSf_le : Sf.card ≤ f.natDegree :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  have hSg_le : Sg.card ≤ g.natDegree :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  have hcard_prod_le : Fintype.card ↥(Sf ×ˢ Sg) ≤ f.natDegree * g.natDegree := by
    rw [Fintype.card_coe, Finset.card_product]
    exact Nat.mul_le_mul hSf_le hSg_le
  have hcard_eq : Fintype.card (K₁ →ₐ[ℚ] ℂ) = Fintype.card ↥(Sf ×ˢ Sg) :=
    le_antisymm (Fintype.card_le_of_injective Φ hΦ_inj) (hcard_prod_le.trans_eq hcard_hom.symm)
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_eq⟩
  have hhom_pos : 0 < Fintype.card (K₁ →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card ℚ K₁ ℂ]
    exact Module.finrank_pos
  obtain ⟨σ_any⟩ := Fintype.card_pos_iff.mp hhom_pos
  obtain ⟨z₀, hz₀S, hz₀max⟩ := exists_lexMax_complex ⟨σ_any α₁, hmem_Sf σ_any⟩
  obtain ⟨w₀, hw₀S, hw₀max⟩ := exists_lexMax_complex ⟨σ_any β₁, hmem_Sg σ_any⟩
  obtain ⟨σ₀, hσ₀⟩ := hΦ_bij.2 ⟨(z₀, w₀), Finset.mem_product.mpr ⟨hz₀S, hw₀S⟩⟩
  have hσ₀α : σ₀ α₁ = z₀ := congrArg (Prod.fst ∘ Subtype.val) hσ₀
  have hσ₀β : σ₀ β₁ = w₀ := congrArg (Prod.snd ∘ Subtype.val) hσ₀
  have htop : (ℚ⟮α₁ + β₁⟯ : IntermediateField ℚ K₁) = ⊤ := by
    rw [Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ ↦ IsAlgClosed.splits _)
      (α₁ + β₁) σ₀]
    intro ψ hψ
    have hsum : ψ α₁ + ψ β₁ = z₀ + w₀ := by
      rw [← hσ₀α, ← hσ₀β, ← map_add, ← map_add, hψ]
    obtain ⟨hψα, hψβ⟩ :=
      eq_of_add_eq_of_lexMax_complex hz₀max hw₀max (hmem_Sf ψ) (hmem_Sg ψ) hsum
    refine (hΦ_inj ?_).symm
    ext1
    exact Prod.ext (hψα.trans hσ₀α.symm) (hψβ.trans hσ₀β.symm)
  have hmap := congrArg (IntermediateField.map K₁.val) htop
  rw [adjoin_map, Set.image_singleton] at hmap
  ext x
  have hx := SetLike.ext_iff.mp hmap x
  simpa [K₁] using hx.symm

/-- If `α, β : E` are algebraic over `ℚ` and `ℚ⟮α⟯` and `ℚ⟮β⟯` are linearly disjoint over `ℚ`,
then `ℚ⟮α, β⟯ = ℚ⟮α + β⟯`. -/
theorem adjoin_pair_eq_adjoin_add {α β : E} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) :
    ℚ⟮α, β⟯ = ℚ⟮α + β⟯ := by
  rw [Set.insert_eq, adjoin_union]
  exact adjoin_sup_adjoin_eq_adjoin_add hα hβ hdisj

/-- If `α, β : E` are algebraic over `ℚ` and `ℚ⟮α⟯` and `ℚ⟮β⟯` are linearly disjoint over `ℚ`,
then `ℚ⟮α⟯ ⊔ ℚ⟮β⟯ = ℚ⟮α + β⟯` and
`minpoly ℚ (α + β) = (minpoly ℚ α).addResultant (minpoly ℚ β)`. -/
theorem minpoly_add_eq_addResultant_of_linearDisjoint {α β : E} (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) :
    ℚ⟮α⟯ ⊔ ℚ⟮β⟯ = ℚ⟮α + β⟯ ∧ minpoly ℚ (α + β) = (minpoly ℚ α).addResultant (minpoly ℚ β) := by
  have hsup : ℚ⟮α⟯ ⊔ ℚ⟮β⟯ = ℚ⟮α + β⟯ := adjoin_sup_adjoin_eq_adjoin_add hα hβ hdisj
  refine ⟨hsup, (minpoly.eq_addResultant_iff_finrank_eq hα.isIntegral hβ.isIntegral).mpr ?_⟩
  rw [← hsup, hdisj.finrank_sup, adjoin.finrank hα.isIntegral, adjoin.finrank hβ.isIntegral]

/-- If `α, β : E` are integral over `ℤ` and `ℚ⟮α⟯` and `ℚ⟮β⟯` are linearly disjoint over `ℚ`,
then `minpoly ℤ (α + β) = (minpoly ℤ α).addResultant (minpoly ℤ β)`. -/
theorem minpoly_int_add_eq_addResultant_of_linearDisjoint {α β : E} (hα : IsIntegral ℤ α)
    (hβ : IsIntegral ℤ β) (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) :
    minpoly ℤ (α + β) = (minpoly ℤ α).addResultant (minpoly ℤ β) := by
  have hαQ : IsAlgebraic ℚ α := (hα.tower_top (A := ℚ)).isAlgebraic
  have hβQ : IsAlgebraic ℚ β := (hβ.tower_top (A := ℚ)).isAlgebraic
  have hrat := (minpoly_add_eq_addResultant_of_linearDisjoint hαQ hβQ hdisj).2
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα.add hβ),
    Polynomial.map_addResultant (minpoly.monic hα) (minpoly.monic hβ) (algebraMap ℤ ℚ),
    ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα,
    ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ]
  exact hrat

end CompositumPrimitiveElement

/-! ### Iterated Compositum and Iterated Additive Resultants -/

section IteratedCompositum

/-- Iterated additive resultant of a `Fin (k + 1)`-indexed family of polynomials over a
commutative ring `R`, defined by left-folding `Polynomial.addResultant` from `f 0`. -/
noncomputable def iteratedAddResultant {R : Type*} [CommRing R] :
    ∀ {k : ℕ}, (Fin (k + 1) → R[X]) → R[X]
  | 0, f => f 0
  | _ + 1, f => (iteratedAddResultant (fun i ↦ f i.castSucc)).addResultant (f (Fin.last _))

/-- Base step for `iteratedAddResultant` on a single polynomial. -/
@[simp, grind =]
theorem iteratedAddResultant_zero {R : Type*} [CommRing R] (f : Fin 1 → R[X]) :
    iteratedAddResultant f = f 0 := by
  rw [iteratedAddResultant]

/-- Successor step for `iteratedAddResultant`. -/
@[simp, grind =]
theorem iteratedAddResultant_succ {R : Type*} [CommRing R] {k : ℕ} (f : Fin (k + 2) → R[X]) :
    iteratedAddResultant f =
      (iteratedAddResultant (fun i ↦ f i.castSucc)).addResultant (f (Fin.last (k + 1))) := by
  rw [iteratedAddResultant]

/-- Monicity and product-degree formula for `iteratedAddResultant` of monic polynomials. -/
theorem monic_and_natDegree_iteratedAddResultant {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ {k : ℕ} {f : Fin (k + 1) → R[X]}, (∀ i, (f i).Monic) →
      (iteratedAddResultant f).Monic ∧
        (iteratedAddResultant f).natDegree = ∏ i : Fin (k + 1), (f i).natDegree
  | 0, f, hf => by
      rw [iteratedAddResultant_zero, Fin.prod_univ_one]
      exact ⟨hf 0, rfl⟩
  | k + 1, f, hf => by
      obtain ⟨hmon, hdeg⟩ :=
        monic_and_natDegree_iteratedAddResultant (f := fun i ↦ f i.castSucc) (fun i ↦ hf _)
      have hlast := hf (Fin.last (k + 1))
      refine ⟨iteratedAddResultant_succ f ▸ hmon.addResultant hlast, ?_⟩
      rw [iteratedAddResultant_succ, hmon.natDegree_addResultant hlast, hdeg]
      exact (Fin.prod_univ_castSucc (fun i : Fin (k + 2) ↦ (f i).natDegree)).symm

private lemma iSup_fin_one {L : Type*} [CompleteLattice L] (g : Fin 1 → L) :
    (⨆ i : Fin 1, g i) = g 0 :=
  le_antisymm (iSup_le fun i ↦ by rw [Fin.eq_zero i]) (le_iSup g 0)

private lemma iSup_fin_succ {L : Type*} [CompleteLattice L] {k : ℕ} (g : Fin (k + 2) → L) :
    (⨆ i : Fin (k + 2), g i) = (⨆ i : Fin (k + 1), g i.castSucc) ⊔ g (Fin.last (k + 1)) := by
  refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (iSup_le fun i ↦ le_iSup g i.castSucc)
    (le_iSup g (Fin.last (k + 1))))
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · exact le_sup_of_le_left (le_iSup (fun j : Fin (k + 1) ↦ g j.castSucc) j)
  · exact le_sup_right

private lemma finiteDimensional_and_finrank_iSup_le {E : Type*} [Field E] [CharZero E] :
    ∀ {k : ℕ} {α : Fin (k + 1) → E}, (∀ i, IsAlgebraic ℚ (α i)) →
      FiniteDimensional ℚ ↥(⨆ i : Fin (k + 1), ℚ⟮α i⟯) ∧
        Module.finrank ℚ ↥(⨆ i : Fin (k + 1), ℚ⟮α i⟯) ≤
          ∏ i : Fin (k + 1), Module.finrank ℚ ℚ⟮α i⟯
  | 0, α, hα => by
      rw [iSup_fin_one, Fin.prod_univ_one]
      exact ⟨adjoin.finiteDimensional (hα 0).isIntegral, le_rfl⟩
  | k + 1, α, hα => by
      obtain ⟨hfd₀, hle₀⟩ := finiteDimensional_and_finrank_iSup_le
        (α := fun i : Fin (k + 1) ↦ α i.castSucc) (fun i ↦ hα i.castSucc)
      let _ := hfd₀
      have _ : FiniteDimensional ℚ ℚ⟮α (Fin.last (k + 1))⟯ :=
        adjoin.finiteDimensional (hα (Fin.last (k + 1))).isIntegral
      rw [iSup_fin_succ, Fin.prod_univ_castSucc]
      exact ⟨IntermediateField.finiteDimensional_sup _ _,
        (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ hle₀)⟩

/-- For a nonempty finite family `α : Fin (k + 1) → E` of algebraic elements over `ℚ` whose
compositum `⨆ i, ℚ⟮α i⟯` has degree equal to `∏ i, [ℚ⟮α i⟯ : ℚ]`, the compositum equals the simple
extension `ℚ⟮∑ i, α i⟯` generated by their sum. -/
theorem iSup_adjoin_eq_adjoin_sum_of_finrank_eq_prod {E : Type*} [Field E] [CharZero E] :
    ∀ {k : ℕ} {α : Fin (k + 1) → E}, (∀ i, IsAlgebraic ℚ (α i)) →
      Module.finrank ℚ ↥(⨆ i : Fin (k + 1), ℚ⟮α i⟯) =
        ∏ i : Fin (k + 1), Module.finrank ℚ ℚ⟮α i⟯ →
      (⨆ i : Fin (k + 1), ℚ⟮α i⟯) = ℚ⟮∑ i : Fin (k + 1), α i⟯
  | 0, α, _, _ => by
      rw [iSup_fin_one, Fin.sum_univ_one]
  | k + 1, α, hα, hfin => by
      let K₀ : IntermediateField ℚ E := ⨆ i : Fin (k + 1), ℚ⟮α i.castSucc⟯
      let L₀ : IntermediateField ℚ E := ℚ⟮α (Fin.last (k + 1))⟯
      obtain ⟨hfdK₀, hK₀_le⟩ := finiteDimensional_and_finrank_iSup_le
        (α := fun i : Fin (k + 1) ↦ α i.castSucc) (fun i ↦ hα i.castSucc)
      let _ := hfdK₀
      have _ : FiniteDimensional ℚ L₀ :=
        adjoin.finiteDimensional (hα (Fin.last (k + 1))).isIntegral
      have hL₀_pos : 0 < Module.finrank ℚ L₀ := Module.finrank_pos
      have hsup_eq : (⨆ i : Fin (k + 2), ℚ⟮α i⟯) = K₀ ⊔ L₀ := iSup_fin_succ _
      have hsup_le : Module.finrank ℚ ↥(K₀ ⊔ L₀) ≤ Module.finrank ℚ K₀ * Module.finrank ℚ L₀ :=
        IntermediateField.finrank_sup_le K₀ L₀
      have hprod : Module.finrank ℚ ↥(K₀ ⊔ L₀) =
          (∏ i : Fin (k + 1), Module.finrank ℚ ℚ⟮α i.castSucc⟯) * Module.finrank ℚ L₀ := by
        rw [← hsup_eq, hfin, Fin.prod_univ_castSucc]
      have hK₀_eq : Module.finrank ℚ K₀ = ∏ i : Fin (k + 1), Module.finrank ℚ ℚ⟮α i.castSucc⟯ := by
        apply le_antisymm hK₀_le
        exact Nat.le_of_mul_le_mul_right (hprod ▸ hsup_le) hL₀_pos
      have hsup_mul : Module.finrank ℚ ↥(K₀ ⊔ L₀) =
          Module.finrank ℚ K₀ * Module.finrank ℚ L₀ := by
        rw [hprod, ← hK₀_eq]
      have hIH : K₀ = ℚ⟮∑ i : Fin (k + 1), α i.castSucc⟯ :=
        iSup_adjoin_eq_adjoin_sum_of_finrank_eq_prod (fun i ↦ hα i.castSucc) hK₀_eq
      have hsum_int : IsIntegral ℚ (∑ i : Fin (k + 1), α i.castSucc) :=
        IsIntegral.sum (fun i : Fin (k + 1) ↦ α i.castSucc) fun i _ ↦ (hα i.castSucc).isIntegral
      have hdisj : ℚ⟮∑ i : Fin (k + 1), α i.castSucc⟯.LinearDisjoint L₀ := by
        rw [← hIH]
        exact LinearDisjoint.of_finrank_sup hsup_mul
      rw [hsup_eq, Fin.sum_univ_castSucc, ← adjoin_sup_adjoin_eq_adjoin_add hsum_int.isAlgebraic
        (hα (Fin.last (k + 1))) hdisj, ← hIH]

/-- For a nonempty finite family `α : Fin (k + 1) → E` of algebraic integers whose compositum
`⨆ i, ℚ⟮α i⟯` has degree `∏ i, [ℚ⟮α i⟯ : ℚ]`, the integral minimal polynomial of `∑ i, α i` equals
the iterated additive resultant `iteratedAddResultant (fun i ↦ minpoly ℤ (α i))`. -/
theorem minpoly_int_sum_eq_iteratedAddResultant {E : Type*} [Field E] [CharZero E] :
    ∀ {k : ℕ} {α : Fin (k + 1) → E}, (∀ i, IsIntegral ℤ (α i)) →
      Module.finrank ℚ ↥(⨆ i : Fin (k + 1), ℚ⟮α i⟯) =
        ∏ i : Fin (k + 1), Module.finrank ℚ ℚ⟮α i⟯ →
      minpoly ℤ (∑ i : Fin (k + 1), α i) = iteratedAddResultant (fun i ↦ minpoly ℤ (α i))
  | 0, α, _, _ => by
      rw [Fin.sum_univ_one, iteratedAddResultant_zero]
  | k + 1, α, hα, hfin => by
      have hαQ : ∀ i, IsAlgebraic ℚ (α i) := fun i ↦ ((hα i).tower_top (A := ℚ)).isAlgebraic
      let K₀ : IntermediateField ℚ E := ⨆ i : Fin (k + 1), ℚ⟮α i.castSucc⟯
      let L₀ : IntermediateField ℚ E := ℚ⟮α (Fin.last (k + 1))⟯
      obtain ⟨hfdK₀, hK₀_le⟩ := finiteDimensional_and_finrank_iSup_le
        (α := fun i : Fin (k + 1) ↦ α i.castSucc) (fun i ↦ hαQ i.castSucc)
      let _ := hfdK₀
      have _ : FiniteDimensional ℚ L₀ :=
        adjoin.finiteDimensional (hαQ (Fin.last (k + 1))).isIntegral
      have hL₀_pos : 0 < Module.finrank ℚ L₀ := Module.finrank_pos
      have hsup_eq : (⨆ i : Fin (k + 2), ℚ⟮α i⟯) = K₀ ⊔ L₀ := iSup_fin_succ _
      have hsup_le : Module.finrank ℚ ↥(K₀ ⊔ L₀) ≤ Module.finrank ℚ K₀ * Module.finrank ℚ L₀ :=
        IntermediateField.finrank_sup_le K₀ L₀
      have hprod : Module.finrank ℚ ↥(K₀ ⊔ L₀) =
          (∏ i : Fin (k + 1), Module.finrank ℚ ℚ⟮α i.castSucc⟯) * Module.finrank ℚ L₀ := by
        rw [← hsup_eq, hfin, Fin.prod_univ_castSucc]
      have hK₀_eq : Module.finrank ℚ K₀ = ∏ i : Fin (k + 1), Module.finrank ℚ ℚ⟮α i.castSucc⟯ :=
        le_antisymm hK₀_le (Nat.le_of_mul_le_mul_right (hprod ▸ hsup_le) hL₀_pos)
      have hIH_field : K₀ = ℚ⟮∑ i : Fin (k + 1), α i.castSucc⟯ :=
        iSup_adjoin_eq_adjoin_sum_of_finrank_eq_prod (fun i ↦ hαQ i.castSucc) hK₀_eq
      have hdisj : ℚ⟮∑ i : Fin (k + 1), α i.castSucc⟯.LinearDisjoint L₀ := by
        rw [← hIH_field]
        exact LinearDisjoint.of_finrank_sup (by rw [hprod, ← hK₀_eq])
      have hsum_int : IsIntegral ℤ (∑ i : Fin (k + 1), α i.castSucc) :=
        IsIntegral.sum (fun i : Fin (k + 1) ↦ α i.castSucc) fun i _ ↦ hα i.castSucc
      rw [Fin.sum_univ_castSucc, iteratedAddResultant_succ,
        minpoly_int_add_eq_addResultant_of_linearDisjoint hsum_int (hα (Fin.last (k + 1))) hdisj,
        minpoly_int_sum_eq_iteratedAddResultant (fun i ↦ hα i.castSucc) hK₀_eq]

end IteratedCompositum

end IntermediateFieldLinearDisjoint

end Papers.arxiv_2111_04660

end
