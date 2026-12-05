module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Romeo, Arjun S N, "On category of Lie
   algebras", arXiv:2107.11753, https://arxiv.org/abs/2107.11753. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Plesken
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Lie Algebras of Group Algebras and Plesken Lie Algebras

This module formalizes Section 3 (`Lie algebras of group algebras and Plesken Lie algebras`,
lines 165–279) of Romeo and Arjun (`arXiv:2107.11753v1`), building directly on the canonical
Plesken Lie algebra API in `PaperLib.Algebra.Lie.Plesken`:

* **Group algebra as a Lie algebra `L_{𝔽G}`** and **Proposition 1**:
  Every group homomorphism `f : G →* H` induces a Lie algebra homomorphism
  `groupAlgebraLieHom F f : MonoidAlgebra F G →ₗ⁅F⁆ MonoidAlgebra F H`, verified explicitly on
  finite linear combinations `∑ i ∈ s, a i • single (g i) 1`.
* **Plesken Lie algebra `L(G)`** (`Definition 5`) and **Lemma 1**:
  `MonoidAlgebra.pleskenLieAlgebra F G` is a Lie subalgebra of `MonoidAlgebra F G` via the
  closed commutator identity `[ĝ, ĥ] = (gh)̂ - (gh⁻¹)̂ - (g⁻¹h)̂ + (g⁻¹h⁻¹)̂`.
* **Symmetric group `S₃` example** (`Example 4`):
  Over `ℂ`, every involution in `Equiv.Perm (Fin 3)` has zero Plesken generator, the two 3-cycles
  satisfy `(c⁻¹)̂ = -ĉ`, and `pleskenLieAlgebra ℂ (Equiv.Perm (Fin 3))` is the one-dimensional
  abelian Lie algebra spanned by `(1 2 3) - (1 3 2)`.
* **Proposition 2**:
  Every group homomorphism `f : G →* H` induces a Plesken Lie algebra homomorphism
  `pleskenLieHom F f : pleskenLieAlgebra F G →ₗ⁅F⁆ pleskenLieAlgebra F H` satisfying
  `f̂(∑ i ∈ s, a i • ĝᵢ) = ∑ i ∈ s, a i • (f(gᵢ))̂`.

## Source correspondence

  - `Category_of_Lie_algebras_24th_July.tex:166-199` (Prop 1):
    `groupAlgebraLieHom_sum`, `prop_one_groupAlgebraLieHom`, `prop_one_groupAlgebraLieHom_sum`.
  - `Category_of_Lie_algebras_24th_July.tex:201-231` (Def 5, Lemma 1):
    `pleskenGen_bracket_formula`, `lemma_one_plesken_subalgebra`,
    `mem_pleskenLieAlgebra_iff_exists_sum`.
  - `Category_of_Lie_algebras_24th_July.tex:232-246` (Ex 4):
    `s3ThreeCycle`, `s3_exhaustion`, `pleskenGen_s3_involution_eq_zero`,
    `pleskenLieAlgebra_s3_toSubmodule`, `pleskenGen_s3ThreeCycle_ne_zero`,
    `finrank_pleskenLieAlgebra_s3`, `isLieAbelian_pleskenLieAlgebra_s3`,
    `plesken_s3_bracket_eq_zero`.
  - `Category_of_Lie_algebras_24th_July.tex:249-278` (Prop 2):
    `prop_two_pleskenLieHom`, `pleskenLieHom_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_11753

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Proposition 1: Induced Homomorphism on Lie Algebras of Group Algebras -/

section PropOne

variable {F G H : Type*} [Field F] [Group G] [Group H]

/-- Evaluation of `MonoidAlgebra.groupAlgebraLieHom F f` on an explicit finite linear combination
`∑ i ∈ s, a i • single (g i) 1`. -/
theorem groupAlgebraLieHom_sum {ι : Type*} (f : G →* H) (s : Finset ι) (a : ι → F)
    (g : ι → G) :
    MonoidAlgebra.groupAlgebraLieHom F f (∑ i ∈ s, a i • MonoidAlgebra.single (g i) (1 : F)) =
      ∑ i ∈ s, a i • MonoidAlgebra.single (f (g i)) (1 : F) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, MonoidAlgebra.groupAlgebraLieHom_single]

/-- **Proposition 1**: Given a group homomorphism `f : G →* H`, the linear map extending
`g ↦ f g` is a Lie algebra homomorphism `L_{𝔽G} →ₗ⁅𝔽⁆ L_{𝔽H}`. -/
noncomputable def prop_one_groupAlgebraLieHom (f : G →* H) :
    MonoidAlgebra F G →ₗ⁅F⁆ MonoidAlgebra F H :=
  MonoidAlgebra.groupAlgebraLieHom F f

/-- **Proposition 1** evaluation property on sums `∑ i, a_i g_i`. -/
theorem prop_one_groupAlgebraLieHom_sum {ι : Type*} (f : G →* H) (s : Finset ι)
    (a : ι → F) (g : ι → G) :
    prop_one_groupAlgebraLieHom (F := F) f (∑ i ∈ s, a i • MonoidAlgebra.single (g i) (1 : F)) =
      ∑ i ∈ s, a i • MonoidAlgebra.single (f (g i)) (1 : F) :=
  groupAlgebraLieHom_sum f s a g

end PropOne

/-! ### Definition 5 and Lemma 1: Plesken Lie Algebra as a Lie Subalgebra -/

section LemmaOne

variable {F G : Type*} [Field F] [Group G]

/-- Closed commutator identity for Plesken generators in `MonoidAlgebra F G`:
`[ĝ, ĥ] = (gh)̂ - (gh⁻¹)̂ - (g⁻¹h)̂ + (g⁻¹h⁻¹)̂`. -/
theorem pleskenGen_bracket_formula (g h : G) :
    ⁅MonoidAlgebra.pleskenGen F G g, MonoidAlgebra.pleskenGen F G h⁆ =
      MonoidAlgebra.pleskenGen F G (g * h) - MonoidAlgebra.pleskenGen F G (g * h⁻¹) -
        MonoidAlgebra.pleskenGen F G (g⁻¹ * h) + MonoidAlgebra.pleskenGen F G (g⁻¹ * h⁻¹) :=
  MonoidAlgebra.lie_pleskenGen_pleskenGen g h

/-- **Lemma 1**: The Plesken Lie algebra `L(G)` is a Lie subalgebra of `L_{𝔽G}` whose underlying
submodule is the `F`-span of `{g - g⁻¹ | g : G}`. -/
theorem lemma_one_plesken_subalgebra :
    (MonoidAlgebra.pleskenLieAlgebra F G : Submodule F (MonoidAlgebra F G)) =
      Submodule.span F (Set.range (MonoidAlgebra.pleskenGen F G)) :=
  MonoidAlgebra.pleskenLieAlgebra_toSubmodule F G

/-- Explicit finite-sum characterization of elements of `MonoidAlgebra.pleskenLieAlgebra F G`. -/
theorem mem_pleskenLieAlgebra_iff_exists_sum {x : MonoidAlgebra F G} :
    x ∈ MonoidAlgebra.pleskenLieAlgebra F G ↔
      ∃ (s : Finset G) (a : G → F), x = ∑ g ∈ s, a g • MonoidAlgebra.pleskenGen F G g := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [MonoidAlgebra.mem_pleskenLieAlgebra_iff, Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨c, hc⟩
    refine ⟨c.support, c, ?_⟩
    rw [← hc, Finsupp.sum]
  · rintro ⟨s, a, rfl⟩
    exact Submodule.sum_mem _ fun g _ ↦
      Submodule.smul_mem _ _ (MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g)

end LemmaOne

/-! ### Example 4: Plesken Lie Algebra of the Symmetric Group `S₃` over `ℂ` -/

section SymmetricThree

/-- The 3-cycle `(0 1 2)` in `Equiv.Perm (Fin 3)` (representing `(1 2 3)` in 1-based notation). -/
def s3ThreeCycle : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2

/-- Every permutation in `S₃` is either `1`, one of the three transpositions (all involutions),
or one of the two 3-cycles `s3ThreeCycle` and `s3ThreeCycle⁻¹`. -/
theorem s3_exhaustion (σ : Equiv.Perm (Fin 3)) :
    σ * σ = 1 ∨ σ = s3ThreeCycle ∨ σ = s3ThreeCycle⁻¹ := by
  revert σ
  decide

/-- Every involution `σ` in `S₃` has zero Plesken generator `σ - σ⁻¹ = 0`. -/
theorem pleskenGen_s3_involution_eq_zero {σ : Equiv.Perm (Fin 3)} (hσ : σ * σ = 1) :
    MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) σ = 0 :=
  MonoidAlgebra.pleskenGen_eq_zero_of_mul_self_eq_one hσ

/-- In `S₃`, the Plesken Lie algebra over `ℂ` equals the complex line spanned by `s3ThreeCyclê`. -/
theorem pleskenLieAlgebra_s3_toSubmodule :
    (MonoidAlgebra.pleskenLieAlgebra ℂ (Equiv.Perm (Fin 3)) :
        Submodule ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) =
      ℂ ∙ MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) s3ThreeCycle := by
  rw [MonoidAlgebra.pleskenLieAlgebra_toSubmodule]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro x ⟨σ, rfl⟩
    rcases s3_exhaustion σ with hinv | rfl | rfl
    · rw [pleskenGen_s3_involution_eq_zero hinv]
      exact Submodule.zero_mem _
    · exact Submodule.mem_span_singleton_self _
    · rw [MonoidAlgebra.pleskenGen_inv]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  · rintro x rfl
    exact Submodule.subset_span ⟨s3ThreeCycle, rfl⟩

/-- The Plesken generator `s3ThreeCyclê` in `ℂ[S₃]` is nonzero. -/
theorem pleskenGen_s3ThreeCycle_ne_zero :
    MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) s3ThreeCycle ≠ 0 := by
  intro h
  rw [MonoidAlgebra.pleskenGen_eq_zero_iff] at h
  have hneq : s3ThreeCycle⁻¹ ≠ s3ThreeCycle := by decide
  exact hneq h

/-- **Example 4 (dimension)**: `L(S₃)` over `ℂ` has dimension `1`. -/
theorem finrank_pleskenLieAlgebra_s3 :
    Module.finrank ℂ (MonoidAlgebra.pleskenLieAlgebra ℂ (Equiv.Perm (Fin 3))) = 1 := by
  change Module.finrank ℂ
    (MonoidAlgebra.pleskenLieAlgebra ℂ (Equiv.Perm (Fin 3)) :
      Submodule ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) = 1
  rw [pleskenLieAlgebra_s3_toSubmodule]
  exact finrank_span_singleton pleskenGen_s3ThreeCycle_ne_zero

/-- **Example 4 (abelianness)**: `L(S₃)` over `ℂ` is an abelian Lie algebra. -/
theorem isLieAbelian_pleskenLieAlgebra_s3 :
    IsLieAbelian (MonoidAlgebra.pleskenLieAlgebra ℂ (Equiv.Perm (Fin 3))) where
  trivial x y := by
    apply Subtype.ext
    have hx : (x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∈
        ℂ ∙ MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) s3ThreeCycle := by
      rw [← pleskenLieAlgebra_s3_toSubmodule]
      exact x.2
    have hy : (y : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∈
        ℂ ∙ MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) s3ThreeCycle := by
      rw [← pleskenLieAlgebra_s3_toSubmodule]
      exact y.2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hy
    change ⁅(x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))),
      (y : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))⁆ = 0
    rw [← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- **Example 4 (bracket computation)**: `[a · ĉ, b · ĉ] = 0` in `L(S₃)`. -/
theorem plesken_s3_bracket_eq_zero (a b : ℂ) :
    ⁅a • (⟨MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) s3ThreeCycle,
        MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra s3ThreeCycle⟩ :
          MonoidAlgebra.pleskenLieAlgebra ℂ (Equiv.Perm (Fin 3))),
      b • (⟨MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) s3ThreeCycle,
        MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra s3ThreeCycle⟩ :
          MonoidAlgebra.pleskenLieAlgebra ℂ (Equiv.Perm (Fin 3)))⁆ = 0 :=
  isLieAbelian_pleskenLieAlgebra_s3.trivial _ _

end SymmetricThree

/-! ### Proposition 2: Induced Homomorphism on Plesken Lie Algebras -/

section PropTwo

variable {F G H : Type*} [Field F] [Group G] [Group H]

/-- **Proposition 2**: Given a group homomorphism `f : G →* H`, restricting `f̄` yields a
well-defined Plesken Lie algebra homomorphism `f̂ : L(G) →ₗ⁅F⁆ L(H)`. -/
noncomputable def prop_two_pleskenLieHom (f : G →* H) :
    MonoidAlgebra.pleskenLieAlgebra F G →ₗ⁅F⁆ MonoidAlgebra.pleskenLieAlgebra F H :=
  MonoidAlgebra.pleskenLieHom F f

/-- **Proposition 2** evaluation formula on finite sums of Plesken generators:
`f̂(∑ i ∈ s, a i • ĝᵢ) = ∑ i ∈ s, a i • (f(gᵢ))̂`. -/
theorem pleskenLieHom_sum {ι : Type*} (f : G →* H) (s : Finset ι) (a : ι → F) (g : ι → G) :
    prop_two_pleskenLieHom (F := F) f
        (∑ i ∈ s, a i • ⟨MonoidAlgebra.pleskenGen F G (g i),
          MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra (g i)⟩) =
      ∑ i ∈ s, a i • ⟨MonoidAlgebra.pleskenGen F H (f (g i)),
        MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra (f (g i))⟩ := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, prop_two_pleskenLieHom, MonoidAlgebra.pleskenLieHom_pleskenGen]

end PropTwo

end Papers.arxiv_2107_11753
