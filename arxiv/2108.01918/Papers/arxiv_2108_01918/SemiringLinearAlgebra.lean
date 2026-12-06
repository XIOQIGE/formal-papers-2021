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

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Tropical.Hypersurface.EdgeHyperplane
public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.LinearAlgebra.Projectivization.Semifield
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Linear Algebra over Semirings and Tropical Incidence

This module formalizes Section 2 of Ayush Kumar Tewari, *Fundamental Theorem of Projective
Geometry over Semirings* (`arXiv:2108.01918`):

* Semiring linear algebra notions (`IsSemidomain`, `IsSemimoduleLinIndep`, `IsSemimoduleBasis`,
  `IsFreeSet`, `IsFreeBasis`, `IsSemiLinearSemiring`, `IsPrincipalIdealSemidomain`,
  `IsLinearSemiring`) and bridges to `IsCancelMulZero` and `IsLocalRing`.
* Tan (2014) Theorem 4.3 (`thm_fingenbas_tfae`, `thm_fingenbas_card_eq`) on unique basis
  cardinality of finitely generated free semimodules over semi-linear commutative semirings,
  proved for both local rings and non-ring semirings via unitization of the ideal of additively
  invertible elements.
* Tropical semiring examples showing `MaxTropical (WithBot ℝ)` and `MinTropical (WithTop ℝ)` are
  semi-linear, principal ideal semidomains (with only ideals `⊥` and `⊤`), and linear semirings.
* Theorem `thm:rank`: the classical PID repair (`thm_rank_pid`, `thm_rank_pid_of_basis`) and two
  tropical counterexamples over `MaxTropical (WithBot ℝ)` (`counterexample_thm_rank_not_fg`,
  `counterexample_thm_rank_basis_four`).
* Tropical lines in `ℝ²` (`TropicalLine`), equivalences with the corner locus of
  `max (a + x) (b + y) c` and translates of `TropicalPolynomial.standardTropicalLine`, geometric
  and axiomatic coaxiality (`CoaxialPoints`, `CoaxialLines`), stable tropical lines
  (`IsStableTropicalLine`), and the tropical incidence dichotomy (`tropical_incidence_dichotomy`).
* Semiring semi-linear equivalences (`SemiringSemilinearEquiv`) and semiring collineations
  (`IsSemiringCollineation`), bridged to `SemifieldProjectivization.IsCollineation`.

All results are proved under standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.arxiv_2108_01918

open Projectivization (SemifieldProjectivization)

section Definitions

/-- A semiring `R` is a semidomain if left multiplication by every nonzero element is injective. -/
def IsSemidomain (R : Type*) [Semiring R] : Prop :=
  ∀ ⦃a b c : R⦄, a ≠ 0 → a * b = a * c → b = c

theorem isSemidomain_def (R : Type*) [Semiring R] :
    IsSemidomain R = ∀ ⦃a b c : R⦄, a ≠ 0 → a * b = a * c → b = c := by rfl

@[simp]
theorem isSemidomain_iff (R : Type*) [Semiring R] :
    IsSemidomain R ↔ ∀ ⦃a b c : R⦄, a ≠ 0 → a * b = a * c → b = c := by rfl

/-- Over a commutative semiring, being a semidomain is equivalent to `IsCancelMulZero`. -/
theorem isSemidomain_iff_isCancelMulZero (R : Type*) [CommSemiring R] :
    IsSemidomain R ↔ IsCancelMulZero R :=
  ⟨fun h ↦
    { mul_left_cancel_of_ne_zero := fun ha _ _ hab ↦ h ha hab
      mul_right_cancel_of_ne_zero := fun hb _ _ hab ↦ h hb (by simpa [mul_comm] using hab) },
    fun _ _ _ _ ha hab ↦ mul_left_cancel₀ ha hab⟩

variable (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A subset `S` of an `R`-semimodule `M` is linearly independent if no element of `S` lies in
the subsemimodule spanned by `S \ {α}`. -/
def IsSemimoduleLinIndep (S : Set M) : Prop :=
  ∀ α ∈ S, α ∉ Submodule.span R (S \ {α})

theorem isSemimoduleLinIndep_def (S : Set M) :
    IsSemimoduleLinIndep R S = ∀ α ∈ S, α ∉ Submodule.span R (S \ {α}) := by rfl

@[simp]
theorem isSemimoduleLinIndep_iff {S : Set M} :
    IsSemimoduleLinIndep R S ↔ ∀ α ∈ S, α ∉ Submodule.span R (S \ {α}) := by rfl

/-- A subset `S` of an `R`-semimodule `M` is a basis if it is linearly independent and spans `M`. -/
def IsSemimoduleBasis (S : Set M) : Prop :=
  IsSemimoduleLinIndep R S ∧ Submodule.span R S = ⊤

theorem isSemimoduleBasis_def (S : Set M) :
    IsSemimoduleBasis R S = (IsSemimoduleLinIndep R S ∧ Submodule.span R S = ⊤) := by rfl

@[simp]
theorem isSemimoduleBasis_iff {S : Set M} :
    IsSemimoduleBasis R S ↔ IsSemimoduleLinIndep R S ∧ Submodule.span R S = ⊤ := by rfl

/-- A subset `S` of an `R`-semimodule `M` is free if finite `R`-linear combinations of elements of
`S` are unique (`LinearIndependent R ((↑) : S → M)`). -/
def IsFreeSet (S : Set M) : Prop :=
  LinearIndependent R ((↑) : S → M)

theorem isFreeSet_def (S : Set M) :
    IsFreeSet R S = LinearIndependent R ((↑) : S → M) := by rfl

@[simp]
theorem isFreeSet_iff {S : Set M} :
    IsFreeSet R S ↔ LinearIndependent R ((↑) : S → M) := by rfl

/-- A subset `S` of an `R`-semimodule `M` is a free basis if it is a free generating set of `M`. -/
def IsFreeBasis (S : Set M) : Prop :=
  IsFreeSet R S ∧ Submodule.span R S = ⊤

theorem isFreeBasis_def (S : Set M) :
    IsFreeBasis R S = (IsFreeSet R S ∧ Submodule.span R S = ⊤) := by rfl

@[simp]
theorem isFreeBasis_iff {S : Set M} :
    IsFreeBasis R S ↔ IsFreeSet R S ∧ Submodule.span R S = ⊤ := by rfl

end Definitions

section DefinitionsExtra

/-- Every free subset of a semimodule over a nontrivial semiring is linearly independent. -/
theorem IsFreeSet.isSemimoduleLinIndep {R M : Type*} [Semiring R] [Nontrivial R] [AddCommMonoid M]
    [Module R M] {S : Set M} (hS : IsFreeSet R S) : IsSemimoduleLinIndep R S := by
  rw [isFreeSet_iff, linearIndependent_subtype_iff] at hS
  intro α hα; simpa using hS.notMem_span hα

/-- Every free basis of a semimodule over a nontrivial semiring is a semimodule basis. -/
theorem IsFreeBasis.isSemimoduleBasis {R M : Type*} [Semiring R] [Nontrivial R] [AddCommMonoid M]
    [Module R M] {S : Set M} (hS : IsFreeBasis R S) : IsSemimoduleBasis R S :=
  ⟨hS.1.isSemimoduleLinIndep, hS.2⟩

/-- In any semiring `R`, `{1}` is a free basis of `R` over `R`. -/
theorem isFreeBasis_singleton_one (R : Type*) [Semiring R] :
    IsFreeBasis R ({(1 : R)} : Set R) := by
  refine ⟨?_, eq_top_iff.mpr fun r _ ↦ Submodule.mem_span_singleton.mpr ⟨r, by simp⟩⟩
  rw [isFreeSet_iff, Fintype.linearIndependent_iffₛ]
  intro f g hfg ⟨x, hx⟩
  obtain rfl : x = 1 := Set.mem_singleton_iff.mp hx
  simpa using hfg

/-- In any nontrivial semiring `R`, `{1}` is a semimodule basis of `R` over `R`. -/
theorem isSemimoduleBasis_singleton_one (R : Type*) [Semiring R] [Nontrivial R] :
    IsSemimoduleBasis R ({(1 : R)} : Set R) :=
  (isFreeBasis_singleton_one R).isSemimoduleBasis

/-- A semiring `R` is semi-linear if whenever `u + v = 1`, at least one of `u` or `v` is a unit. -/
def IsSemiLinearSemiring (R : Type*) [Semiring R] : Prop :=
  ∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v

theorem isSemiLinearSemiring_def (R : Type*) [Semiring R] :
    IsSemiLinearSemiring R = ∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v := by rfl

@[simp]
theorem isSemiLinearSemiring_iff (R : Type*) [Semiring R] :
    IsSemiLinearSemiring R ↔ ∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v := by rfl

/-- For a nontrivial semiring `R`, being semi-linear is equivalent to `IsLocalRing R`. -/
theorem isSemiLinearSemiring_iff_isLocalRing (R : Type*) [Semiring R] [Nontrivial R] :
    IsSemiLinearSemiring R ↔ IsLocalRing R :=
  ⟨fun h ↦ IsLocalRing.of_is_unit_or_is_unit_of_add_one fun {a b} hab ↦ h a b hab,
    fun h _ _ huv ↦ h.isUnit_or_isUnit_of_add_one huv⟩

/-- A commutative semiring is a principal ideal semidomain if it is cancellative and every ideal is
principal. -/
def IsPrincipalIdealSemidomain (R : Type*) [CommSemiring R] : Prop :=
  IsCancelMulZero R ∧ IsPrincipalIdealRing R

theorem isPrincipalIdealSemidomain_def (R : Type*) [CommSemiring R] :
    IsPrincipalIdealSemidomain R = (IsCancelMulZero R ∧ IsPrincipalIdealRing R) := by rfl

@[simp]
theorem isPrincipalIdealSemidomain_iff (R : Type*) [CommSemiring R] :
    IsPrincipalIdealSemidomain R ↔ IsCancelMulZero R ∧ IsPrincipalIdealRing R := by rfl

/-- A commutative semiring is linear if it is both semi-linear and a principal ideal semidomain. -/
def IsLinearSemiring (R : Type*) [CommSemiring R] : Prop :=
  IsSemiLinearSemiring R ∧ IsPrincipalIdealSemidomain R

theorem isLinearSemiring_def (R : Type*) [CommSemiring R] :
    IsLinearSemiring R = (IsSemiLinearSemiring R ∧ IsPrincipalIdealSemidomain R) := by rfl

@[simp]
theorem isLinearSemiring_iff (R : Type*) [CommSemiring R] :
    IsLinearSemiring R ↔ IsSemiLinearSemiring R ∧ IsPrincipalIdealSemidomain R := by rfl

end DefinitionsExtra

section TanTheorem

open Matrix

private lemma exists_isUnit_of_sum_eq_one {R ι : Type*} [CommSemiring R] [Nontrivial R]
    (hSL : IsSemiLinearSemiring R) {s : Finset ι} {f : ι → R}
    (hs : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, IsUnit (f i) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp at hs
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs
    rcases hSL (f a) (∑ i ∈ s, f i) hs with hfa | ⟨u, hu⟩
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · rcases ih (f := fun i ↦ (↑u⁻¹ : R) * f i)
        (by rw [← Finset.mul_sum, ← hu, Units.inv_mul]) with ⟨i, hi, hui⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, (IsUnit.mul_iff.mp hui).2⟩

private lemma isSemimoduleBasis_image_equiv {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) {S : Set M}
    (hS : IsSemimoduleBasis R S) : IsSemimoduleBasis R (e '' S) := by
  refine ⟨fun β hβ hmem ↦ ?_, ?_⟩
  · rcases hβ with ⟨α, hα, rfl⟩
    apply hS.1 α hα
    have himg : e.toLinearMap '' (S \ {α}) = e '' S \ {e α} := by
      simpa using Set.image_sdiff e.injective S {α}
    rw [← himg, ← Submodule.map_span] at hmem
    rcases hmem with ⟨x, hx, hxe⟩
    exact e.injective hxe ▸ hx
  · change Submodule.span R (e.toLinearMap '' S) = ⊤
    rw [← Submodule.map_span, hS.2, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective

private lemma eq_of_subset_of_span_eq_top {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {T S : Finset M} (hTS : T ⊆ S) (hT : Submodule.span R (T : Set M) = ⊤)
    (hS : IsSemimoduleLinIndep R (S : Set M)) : T = S := by
  refine Finset.Subset.antisymm hTS fun x hxS ↦ by_contra fun hxT ↦ ?_
  have hsub : (T : Set M) ⊆ (S : Set M) \ {x} := fun y hy ↦ ⟨hTS hy, fun hxy ↦ hxT (hxy ▸ hy)⟩
  exact hS x hxS ((top_unique (hT ▸ Submodule.span_mono hsub)).symm ▸ Submodule.mem_top)

private lemma mem_span_finset_iff_exists_sum {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (S : Finset M) (x : M) :
    x ∈ Submodule.span R (S : Set M) ↔ ∃ c : M → R, ∑ v ∈ S, c v • v = x :=
  ⟨fun hx ↦ let ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hx; ⟨c, hc⟩,
    fun ⟨_, hc⟩ ↦ hc ▸ Submodule.sum_mem _ fun _ hv ↦
      Submodule.smul_mem _ _ (Submodule.subset_span hv)⟩

/-- Shared coordinate extraction for spanning sets of `Fin n → R` over a semi-linear semiring. -/
private lemma exists_coord_unit_of_span {R : Type*} [CommSemiring R] [Nontrivial R]
    (hSL : IsSemiLinearSemiring R) {n : ℕ} {S : Finset (Fin n → R)}
    (hspan : Submodule.span R (S : Set (Fin n → R)) = ⊤) (i : Fin n) :
    ∃ v ∈ S, IsUnit (v i) ∧ ∀ k : Fin n, k ≠ i → ∃ y : R, v k + y = 0 := by
  classical
  rcases (mem_span_finset_iff_exists_sum S (Pi.single i (1 : R))).mp
    (hspan.symm ▸ Submodule.mem_top) with ⟨c, hc⟩
  rcases exists_isUnit_of_sum_eq_one hSL
    (by simpa [Pi.single_apply] using congr_fun hc i : ∑ v ∈ S, c v * v i = 1) with ⟨v, hvS, hv⟩
  rcases (IsUnit.mul_iff.mp hv).1 with ⟨u, hu⟩
  refine ⟨v, hvS, (IsUnit.mul_iff.mp hv).2, fun k hki ↦ ?_⟩
  have hk : ∑ w ∈ S, c w * w k = 0 := by simpa [Pi.single_apply, hki] using congr_fun hc k
  rw [← Finset.add_sum_erase S _ hvS] at hk
  refine ⟨↑u⁻¹ * ∑ w ∈ S.erase v, c w * w k, ?_⟩
  calc v k + ↑u⁻¹ * ∑ w ∈ S.erase v, c w * w k
      = ↑u⁻¹ * (c v * v k + ∑ w ∈ S.erase v, c w * w k) := by
        rw [mul_add, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    _ = 0 := by rw [hk, mul_zero]

/-- Case 1 of Tan's theorem: over a commutative local ring, every finite basis of `Fin n → R`
has cardinality `n`. -/
private lemma card_eq_of_isSemimoduleBasis_localRing {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} {S : Finset (Fin n → R)} (hS : IsSemimoduleBasis R (S : Set (Fin n → R))) :
    S.card = n := by
  classical
  let k := IsLocalRing.ResidueField R
  let π : R →+* k := IsLocalRing.residue R
  let φ : (Fin n → R) → (Fin n → k) := fun v i ↦ π (v i)
  have hspan_k : Submodule.span k (φ '' (S : Set (Fin n → R))) = ⊤ := by
    rw [eq_top_iff]; intro w _
    choose v₀ hv₀ using fun i ↦ IsLocalRing.residue_surjective (w i)
    rcases (mem_span_finset_iff_exists_sum S v₀).mp (hS.2.symm ▸ Submodule.mem_top) with ⟨c, hc⟩
    have hsum : ∑ x ∈ S, π (c x) • φ x = w := by
      funext i; rw [← hv₀ i, ← hc]; simp [φ, π, map_sum, map_mul]
    exact hsum ▸ Submodule.sum_mem _ fun x hx ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  rcases exists_linearIndependent k (φ '' (S : Set (Fin n → R))) with ⟨U, hUsub, hUspan, hUli⟩
  rw [hspan_k] at hUspan
  let bU : Module.Basis U k (Fin n → k) :=
    Module.Basis.mk hUli (by rw [Subtype.range_coe_subtype]; exact le_of_eq hUspan.symm)
  let _ : Fintype U := ((S.finite_toSet.image φ).subset hUsub).fintype
  have hUcard : Fintype.card U = n := by
    have h1 := Module.finrank_eq_card_basis bU; rw [Module.finrank_fin_fun] at h1; exact h1.symm
  let eU : Fin n ≃ U := (Fintype.equivFinOfCardEq hUcard).symm
  let b : Module.Basis (Fin n) k (Fin n → k) := bU.reindex eU.symm
  choose g hgS hgφ using fun i : Fin n ↦ (hUsub (eU i).2 : ∃ x ∈ S, φ x = (eU i : Fin n → k))
  have hg_inj : Function.Injective g := fun i j hij ↦
    eU.injective (Subtype.ext (by rw [← hgφ i, ← hgφ j, hij]))
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ g i j
  have hM_map : M.map π = Matrix.of fun i j ↦ b i j := by
    ext i j; simp [M, b, bU, ← hgφ i, φ]
  have hdet_k : (M.map π).det ≠ 0 := by
    let eLin : (Fin n → k) ≃ₗ[k] (Fin n → k) := b.equivFun.symm
    let B : Matrix (Fin n) (Fin n) k := Matrix.toLin'.symm eLin.symm.toLinearMap
    have hmul : (M.map π)ᵀ * B = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      have hMT : Matrix.toLin' (M.map π)ᵀ = eLin.toLinearMap := by
        apply (Pi.basisFun k (Fin n)).ext; intro i; ext j
        simp [eLin, hM_map, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
          Finset.sum_apply, apply_ite (fun f : Fin n → k ↦ f j)]
      rw [hMT]; ext x; simp [B]
    simpa [Matrix.det_transpose] using Matrix.det_ne_zero_of_right_inverse hmul
  have hdet_unit : IsUnit M.det := by
    rw [← IsLocalRing.notMem_maximalIdeal]; intro hmem; apply hdet_k
    have hπ : π M.det = (M.map π).det := by simpa using RingHom.map_det π M
    rw [← hπ, IsLocalRing.residue_eq_zero_iff]; exact hmem
  let T : Finset (Fin n → R) := Finset.univ.image g
  have hTS : T ⊆ S := fun x hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ hgS i
  have hTspan : Submodule.span R (T : Set (Fin n → R)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet_unit
    have hv_eq : ∑ i : Fin n, (v ᵥ* M⁻¹) i • g i = v := funext fun j ↦ by
      calc (∑ i : Fin n, (v ᵥ* M⁻¹) i • g i) j
          = ((v ᵥ* M⁻¹) ᵥ* M) j := by simp [Matrix.vecMul, dotProduct, M]
        _ = (v ᵥ* (M⁻¹ * M)) j := by rw [Matrix.vecMul_vecMul]
        _ = v j := by rw [hinv, Matrix.vecMul_one]
    exact hv_eq ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ i))))
  rw [← eq_of_subset_of_span_eq_top hTS hTspan hS.1, Finset.card_image_of_injective _ hg_inj,
    Finset.card_fin]

/-- The ideal of additively invertible elements of a commutative semiring `R`. -/
private structure Negatable (R : Type*) [CommSemiring R] where
  val : R
  exists_add_eq_zero : ∃ y : R, val + y = 0

private lemma Negatable.ext {R : Type*} [CommSemiring R] {x y : Negatable R}
    (h : x.val = y.val) : x = y := by cases x; cases y; congr

private instance instZeroNegatable (R : Type*) [CommSemiring R] : Zero (Negatable R) :=
  ⟨⟨0, ⟨0, add_zero 0⟩⟩⟩

private instance instAddNegatable (R : Type*) [CommSemiring R] : Add (Negatable R) :=
  ⟨fun x y ↦ ⟨x.val + y.val,
    let ⟨x', hx'⟩ := x.exists_add_eq_zero; let ⟨y', hy'⟩ := y.exists_add_eq_zero
    ⟨x' + y', by rw [add_add_add_comm, hx', hy', add_zero]⟩⟩⟩

private noncomputable instance instNegNegatable (R : Type*) [CommSemiring R] :
    Neg (Negatable R) :=
  ⟨fun x ↦ ⟨Classical.choose x.exists_add_eq_zero,
    ⟨x.val, by rw [add_comm]; exact Classical.choose_spec x.exists_add_eq_zero⟩⟩⟩

private instance instMulNegatable (R : Type*) [CommSemiring R] : Mul (Negatable R) :=
  ⟨fun x y ↦ ⟨x.val * y.val,
    let ⟨x', hx'⟩ := x.exists_add_eq_zero
    ⟨x' * y.val, by rw [← add_mul, hx', zero_mul]⟩⟩⟩

private noncomputable instance instNonUnitalCommRingNegatable (R : Type*) [CommSemiring R] :
    NonUnitalCommRing (Negatable R) where
  add_assoc a b c := Negatable.ext (add_assoc a.val b.val c.val)
  zero_add a := Negatable.ext (zero_add a.val)
  add_zero a := Negatable.ext (add_zero a.val)
  add_comm a b := Negatable.ext (add_comm a.val b.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := Negatable.ext (by
    change Classical.choose a.exists_add_eq_zero + a.val = 0
    rw [add_comm]; exact Classical.choose_spec a.exists_add_eq_zero)
  mul_assoc a b c := Negatable.ext (mul_assoc a.val b.val c.val)
  mul_comm a b := Negatable.ext (mul_comm a.val b.val)
  zero_mul a := Negatable.ext (zero_mul a.val)
  mul_zero a := Negatable.ext (mul_zero a.val)
  left_distrib a b c := Negatable.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := Negatable.ext (right_distrib a.val b.val c.val)

private lemma negatable_zsmul_val_of_nonneg {R : Type*} [CommSemiring R]
    {z : ℤ} (hz : 0 ≤ z) (x : Negatable R) : (z • x).val = (z.toNat : R) * x.val := by
  have hnsmul : ∀ m : ℕ, (m • x).val = (m : R) * x.val := fun m ↦ by
    induction m with
    | zero => rw [zero_nsmul, Nat.cast_zero, zero_mul]; rfl
    | succ m ih => rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]; exact congrArg (· + x.val) ih
  rw [← Int.toNat_of_nonneg hz, natCast_zsmul]; exact hnsmul z.toNat

/-- Case 2 of Tan's theorem: over a non-ring semi-linear commutative semiring, every finite basis
of `Fin n → R` has cardinality `n`. -/
private lemma card_eq_of_isSemimoduleBasis_not_ring {R : Type*} [CommSemiring R] [Nontrivial R]
    (hSL : IsSemiLinearSemiring R) (hnotring : ∀ a : R, 1 + a ≠ 0) {n : ℕ}
    {S : Finset (Fin n → R)} (hS : IsSemimoduleBasis R (S : Set (Fin n → R))) :
    S.card = n := by
  classical
  have hneg_not_unit : ∀ x : R, (∃ y : R, x + y = 0) → ¬ IsUnit x := by
    rintro x ⟨y, hxy⟩ ⟨u, rfl⟩
    exact hnotring (↑u⁻¹ * y) (by rw [← Units.inv_mul u, ← mul_add, hxy, mul_zero])
  choose v hvS hvunit hvoff using fun i : Fin n ↦ exists_coord_unit_of_span hSL hS.2 i
  have hv_inj : Function.Injective v := fun i j hij ↦ by_contra fun hne ↦
    hneg_not_unit (v i i) (hij ▸ hvoff j i hne) (hvunit i)
  let udiag : Fin n → Rˣ := fun i ↦ (hvunit i).unit
  have hudiag : ∀ i, (udiag i : R) = v i i := fun i ↦ (hvunit i).unit_spec
  let D := Unitization ℤ (Negatable R)
  let Nval : Fin n → Fin n → Negatable R := fun i j ↦
    if hji : j = i then 0
    else ⟨(↑(udiag i)⁻¹ : R) * v i j,
      let ⟨y, hy⟩ := hvoff i j hji; ⟨(↑(udiag i)⁻¹ : R) * y, by rw [← mul_add, hy, mul_zero]⟩⟩
  let M : Matrix (Fin n) (Fin n) D :=
    Matrix.of fun i j ↦ Unitization.inl (if i = j then (1 : ℤ) else 0) + Unitization.inr (Nval i j)
  let fstHom : D →+* ℤ := (Unitization.fstHom ℤ (Negatable R)).toRingHom
  have hfst_eq : ∀ x : D, fstHom x = x.fst := fun _ ↦ rfl
  have hM_fst : fstHom.mapMatrix M = (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    change (M i j).fst = (1 : Matrix (Fin n) (Fin n) ℤ) i j
    by_cases hij : i = j
    · subst hij; simp [M, Nval]
    · simp [M, hij]
  have hdet_fst : M.det.fst = 1 := by
    have h1 := RingHom.map_det fstHom M
    rw [hM_fst, Matrix.det_one] at h1; exact h1
  have hadj_fst : ∀ i j : Fin n, (M.adjugate i j).fst = if i = j then 1 else 0 := fun i j ↦ by
    have h1 := RingHom.map_adjugate fstHom M
    rw [hM_fst, Matrix.adjugate_one] at h1
    have h2 := congr_fun (congr_fun h1 i) j
    simpa [hfst_eq, Matrix.one_apply] using h2
  let Dpos : Subsemiring D :=
    { carrier := {d : D | 0 ≤ d.fst}
      mul_mem' := fun {a b} ha hb ↦ by change 0 ≤ a.fst * b.fst; exact mul_nonneg ha hb
      one_mem' := by change (0 : ℤ) ≤ 1; omega
      add_mem' := fun {a b} ha hb ↦ by change 0 ≤ a.fst + b.fst; exact add_nonneg ha hb
      zero_mem' := by change (0 : ℤ) ≤ 0; omega }
  let ψ : Dpos →+* R :=
    { toFun := fun d ↦ (d.1.fst.toNat : R) + d.1.snd.val
      map_one' := by change ((1 : ℤ).toNat : R) + (0 : R) = 1; simp
      map_zero' := by change ((0 : ℤ).toNat : R) + (0 : R) = 0; simp
      map_add' := fun a b ↦ by
        change ((a.1.fst + b.1.fst).toNat : R) + (a.1.snd.val + b.1.snd.val) = _
        rw [Int.toNat_add a.2 b.2, Nat.cast_add, add_add_add_comm]
      map_mul' := fun a b ↦ by
        change ((a.1.fst * b.1.fst).toNat : R) +
          ((a.1.fst • b.1.snd).val + (b.1.fst • a.1.snd).val + a.1.snd.val * b.1.snd.val) = _
        rw [Int.toNat_mul a.2 b.2, Nat.cast_mul, negatable_zsmul_val_of_nonneg a.2 b.1.snd,
          negatable_zsmul_val_of_nonneg b.2 a.1.snd, add_mul, mul_add, mul_add,
          mul_comm a.1.snd.val (b.1.fst.toNat : R)]
        simp only [add_assoc] }
  let Mpos : Matrix (Fin n) (Fin n) Dpos :=
    Matrix.of fun i j ↦ ⟨M i j, by
      change 0 ≤ (M i j).fst
      by_cases hij : i = j
      · subst hij; simp [M, Nval]
      · simp [M, hij]⟩
  let Adjpos : Matrix (Fin n) (Fin n) Dpos :=
    Matrix.of fun i j ↦ ⟨M.adjugate i j, by
      change 0 ≤ (M.adjugate i j).fst; rw [hadj_fst i j]; split_ifs <;> omega⟩
  let detpos : Dpos := ⟨M.det, by change 0 ≤ M.det.fst; rw [hdet_fst]; omega⟩
  have hAdjM_pos : Adjpos * Mpos = detpos • (1 : Matrix (Fin n) (Fin n) Dpos) := by
    refine Matrix.ext fun i j ↦ Subtype.ext ?_
    have hL : ((Adjpos * Mpos) i j : D) = (M.adjugate * M) i j := by
      simp [Matrix.mul_apply, Adjpos, Mpos]
    have hR : (((detpos • (1 : Matrix (Fin n) (Fin n) Dpos)) i j) : D) =
        (M.det • (1 : Matrix (Fin n) (Fin n) D)) i j := by
      by_cases hij : i = j <;> simp [detpos, hij]
    rw [hL, hR, Matrix.adjugate_mul]
  let A : Matrix (Fin n) (Fin n) R := ψ.mapMatrix Mpos
  let AdjR : Matrix (Fin n) (Fin n) R := ψ.mapMatrix Adjpos
  have hAdjA : AdjR * A = (ψ detpos) • (1 : Matrix (Fin n) (Fin n) R) := by
    have h1 := congr_arg ψ.mapMatrix hAdjM_pos
    rw [map_mul ψ.mapMatrix] at h1
    ext i j; by_cases hij : i = j <;>
      simpa [AdjR, A, Matrix.one_apply, hij] using congr_fun (congr_fun h1 i) j
  have hA_eq : ∀ i j : Fin n, A i j = (↑(udiag i)⁻¹ : R) * v i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have h0 : (0 : Negatable R).val = 0 := rfl
      have h1 : A i i = (1 : R) + 0 := by simp [A, Mpos, M, ψ, Nval, h0]
      rw [h1, add_zero, ← hudiag i, Units.inv_mul]
    · have h1 : A i j = (0 : R) + (Nval i j).val := by simp [A, Mpos, M, ψ, hij]
      simp [h1, Nval, Ne.symm hij]
  have hdet_unit : IsUnit (ψ detpos) := by
    have hψdet : ψ detpos = 1 + M.det.snd.val := by
      change (M.det.fst.toNat : R) + M.det.snd.val = 1 + M.det.snd.val; rw [hdet_fst]; simp
    rw [hψdet]
    rcases M.det.snd.exists_add_eq_zero with ⟨y, hy⟩
    rcases hSL (1 + M.det.snd.val) y (by rw [add_assoc, hy, add_zero]) with hu | hyu
    · exact hu
    · exact absurd hyu (hneg_not_unit y ⟨M.det.snd.val, by rw [add_comm]; exact hy⟩)
  rcases hdet_unit with ⟨udet, hudet⟩
  let B : Matrix (Fin n) (Fin n) R := (↑udet⁻¹ : R) • AdjR
  have hBA : B * A = 1 := by
    rw [Matrix.smul_mul, hAdjA, smul_smul, ← hudet, Units.inv_mul, one_smul]
  let T : Finset (Fin n → R) := Finset.univ.image v
  have hTS : T ⊆ S := fun x hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ hvS i
  have hTspan : Submodule.span R (T : Set (Fin n → R)) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hw_eq : ∑ i : Fin n, ((w ᵥ* B) i * (↑(udiag i)⁻¹ : R)) • v i = w := funext fun j ↦ by
      calc (∑ i : Fin n, ((w ᵥ* B) i * (↑(udiag i)⁻¹ : R)) • v i) j
          = ((w ᵥ* B) ᵥ* A) j := by simp [Matrix.vecMul, dotProduct, hA_eq, mul_assoc]
        _ = (w ᵥ* (B * A)) j := by rw [Matrix.vecMul_vecMul]
        _ = w j := by rw [hBA, Matrix.vecMul_one]
    exact hw_eq ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ i))))
  rw [← eq_of_subset_of_span_eq_top hTS hTspan hS.1, Finset.card_image_of_injective _ hv_inj,
    Finset.card_fin]

/-- Tan (2014) Theorem 4.3 (`thm:fingenbas`): for any nontrivial commutative semiring `R`, the
following are equivalent:
1. Every finite basis of `R` as an `R`-semimodule has cardinality `1` (`κ(R) = 1`);
2. `R` is a semi-linear semiring (`u + v = 1 → IsUnit u ∨ IsUnit v`);
3. Every finite basis of `Fin n → R` has cardinality `n`. -/
theorem thm_fingenbas_tfae (R : Type*) [CommSemiring R] [Nontrivial R] :
    List.TFAE
      [ ∀ S : Finset R, IsSemimoduleBasis R (S : Set R) → S.card = 1,
        IsSemiLinearSemiring R,
        ∀ (n : ℕ) (S : Finset (Fin n → R)),
          IsSemimoduleBasis R (S : Set (Fin n → R)) → S.card = n ] := by
  classical
  tfae_have 1 → 2 := by
    intro h1 u v huv
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hnu, hnv⟩
    have huv_ne : u ≠ v := by
      rintro rfl
      exact hnu ⟨⟨u, 1 + 1, by rw [mul_add, mul_one, huv], by rw [add_mul, one_mul, huv]⟩, rfl⟩
    let S : Finset R := {u, v}
    have hS_span : Submodule.span R (S : Set R) = ⊤ := eq_top_iff.mpr fun r _ ↦ by
      have h1m : (1 : R) ∈ Submodule.span R (S : Set R) := huv ▸ Submodule.add_mem _
        (Submodule.subset_span (by simp [S])) (Submodule.subset_span (by simp [S]))
      simpa using Submodule.smul_mem _ r h1m
    have hS_li : IsSemimoduleLinIndep R (S : Set R) := by
      intro x hx hmem
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hmem
      rcases hx with rfl | rfl
      · have hdiff : ({x, v} : Set R) \ {x} = {v} := Set.ext fun y ↦
          ⟨fun ⟨hy, hne⟩ ↦ hy.resolve_left hne, fun hy ↦ ⟨Or.inr hy, hy ▸ huv_ne.symm⟩⟩
        rw [hdiff, Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨r, hr⟩; rw [smul_eq_mul] at hr
        have hmul : v * (r + 1) = 1 := by rw [mul_comm, add_mul, one_mul, hr, huv]
        exact hnv ⟨⟨v, r + 1, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
      · have hdiff : ({u, x} : Set R) \ {x} = {u} := Set.ext fun y ↦
          ⟨fun ⟨hy, hne⟩ ↦ hy.resolve_right hne, fun hy ↦ ⟨Or.inl hy, hy ▸ huv_ne⟩⟩
        rw [hdiff, Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨r, hr⟩; rw [smul_eq_mul] at hr
        have hmul : u * (1 + r) = 1 := by rw [mul_comm, add_mul, one_mul, hr, huv]
        exact hnu ⟨⟨u, 1 + r, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
    have hcard := h1 S ⟨hS_li, hS_span⟩
    have hcard2 : S.card = 2 := Finset.card_pair huv_ne
    omega
  tfae_have 2 → 3 := by
    intro hSL n S hS
    by_cases hring : ∃ a : R, 1 + a = 0
    · rcases hring with ⟨a, ha⟩
      let _ : Neg R := ⟨fun x ↦ a * x⟩
      let Rring : CommRing R :=
        { ‹CommSemiring R› with
          neg := fun x ↦ a * x
          zsmul := zsmulRec
          neg_add_cancel := fun x ↦ by
            change a * x + x = 0
            calc a * x + x = (1 + a) * x := by rw [add_mul, one_mul, add_comm]
              _ = 0 := by rw [ha, zero_mul] }
      have hLoc : @IsLocalRing R Rring.toSemiring :=
        (isSemiLinearSemiring_iff_isLocalRing R).mp hSL
      exact @card_eq_of_isSemimoduleBasis_localRing R Rring hLoc n S hS
    · push Not at hring
      exact card_eq_of_isSemimoduleBasis_not_ring hSL hring hS
  tfae_have 3 → 1 := by
    intro h3 S hS
    let e : R ≃ₗ[R] (Fin 1 → R) := (LinearEquiv.funUnique (Fin 1) R R).symm
    have hcard := h3 1 (S.image e)
      (by rw [Finset.coe_image]; exact isSemimoduleBasis_image_equiv e hS)
    rwa [Finset.card_image_of_injective _ e.injective] at hcard
  tfae_finish

/-- Over a nontrivial semi-linear commutative semiring `R`, every finite basis of `Fin n → R`
has cardinality `n`. -/
theorem card_eq_of_isSemimoduleBasis_fin {R : Type*} [CommSemiring R] [Nontrivial R]
    (hSL : IsSemiLinearSemiring R) {n : ℕ} {S : Finset (Fin n → R)}
    (hS : IsSemimoduleBasis R (S : Set (Fin n → R))) : S.card = n := by
  have h23 : IsSemiLinearSemiring R ↔
      ∀ (n : ℕ) (S : Finset (Fin n → R)),
        IsSemimoduleBasis R (S : Set (Fin n → R)) → S.card = n :=
    (thm_fingenbas_tfae R).out 2 3
  exact h23.mp hSL n S hS

/-- Corollary of Tan (2014) Theorem 4.3: over a nontrivial semi-linear commutative semiring `R`,
any two finite bases of a finitely generated free `R`-semimodule have the same cardinality. -/
theorem thm_fingenbas_card_eq {R M : Type*} [CommSemiring R] [Nontrivial R]
    [AddCommMonoid M] [Module R M] (hSL : IsSemiLinearSemiring R)
    {B : Finset M} (hB : IsFreeBasis R (B : Set M))
    {S₁ S₂ : Finset M} (hS₁ : IsSemimoduleBasis R (S₁ : Set M))
    (hS₂ : IsSemimoduleBasis R (S₂ : Set M)) : S₁.card = S₂.card := by
  classical
  let bB : Module.Basis (B : Set M) R M :=
    Module.Basis.mk hB.1 (by rw [Subtype.range_coe_subtype]; exact le_of_eq hB.2.symm)
  let e : M ≃ₗ[R] (Fin B.card → R) :=
    (bB.reindex (Fintype.equivFinOfCardEq (Fintype.card_coe B))).equivFun
  have h1 := card_eq_of_isSemimoduleBasis_fin hSL
    (S := S₁.image e) (by rw [Finset.coe_image]; exact isSemimoduleBasis_image_equiv e hS₁)
  have h2 := card_eq_of_isSemimoduleBasis_fin hSL
    (S := S₂.image e) (by rw [Finset.coe_image]; exact isSemimoduleBasis_image_equiv e hS₂)
  rw [Finset.card_image_of_injective _ e.injective] at h1 h2
  exact h1.trans h2.symm

/-- Over a nontrivial zero-sum-free semi-linear commutative semiring `R`, every finite semimodule
basis of `Fin n → R` is a free basis. -/
theorem isFreeBasis_of_isSemimoduleBasis_of_isZeroSumFree {R : Type*} [CommSemiring R]
    [Nontrivial R] [IsZeroSumFree R] (hSL : IsSemiLinearSemiring R) {n : ℕ}
    {S : Finset (Fin n → R)} (hS : IsSemimoduleBasis R (S : Set (Fin n → R))) :
    IsFreeBasis R (S : Set (Fin n → R)) := by
  classical
  choose v hvS hvunit hvoff0 using fun i : Fin n ↦ exists_coord_unit_of_span hSL hS.2 i
  have hvoff : ∀ (i k : Fin n), k ≠ i → v i k = 0 := fun i k hki ↦
    let ⟨_, hy⟩ := hvoff0 i k hki; (IsZeroSumFree.eq_zero_of_add_eq_zero hy).1
  let u : Fin n → Rˣ := fun i ↦ (hvunit i).unit
  have hu : ∀ i, (u i : R) = v i i := fun i ↦ (hvunit i).unit_spec
  let T : Finset (Fin n → R) := Finset.univ.image v
  have hTS : T ⊆ S := fun x hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ hvS i
  have hTspan : Submodule.span R (T : Set (Fin n → R)) = ⊤ := eq_top_iff.mpr fun w _ ↦ by
    have hw : ∑ i : Fin n, (w i * (↑(u i)⁻¹ : R)) • v i = w := funext fun k ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single k
        (fun i _ hik ↦ by simp [hvoff i k (Ne.symm hik)])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      change w k * (↑(u k)⁻¹ : R) * v k k = w k
      rw [mul_assoc, ← hu k, Units.inv_mul, mul_one]
    exact hw ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ i))))
  have hTeq : T = S := eq_of_subset_of_span_eq_top hTS hTspan hS.1
  have hv_inj : Function.Injective v := fun i j hij ↦ by_contra fun hne ↦
    (hvunit i).ne_zero (hij ▸ hvoff j i hne)
  have hv_li : LinearIndependent R v := Fintype.linearIndependent_iffₛ.mpr fun f g hfg i ↦ by
    have hcoord := congr_fun hfg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hvoff j i (Ne.symm hji)])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [hvoff j i (Ne.symm hji)])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), ← hu i] at hcoord
    calc f i = f i * ↑(u i) * ↑(u i)⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = g i * ↑(u i) * ↑(u i)⁻¹ := by rw [hcoord]
      _ = g i := by rw [mul_assoc, Units.mul_inv, mul_one]
  refine ⟨?_, hS.2⟩
  rw [isFreeSet_iff, linearIndependent_subtype_iff, ← hTeq, Finset.coe_image, Finset.coe_univ,
    Set.image_univ]
  exact (linearIndepOn_id_range_iff hv_inj).mpr hv_li

end TanTheorem

section TropicalSemiringExamples

/-- Every semifield is a semi-linear semiring. -/
theorem semifield_isSemiLinearSemiring (K : Type*) [Semifield K] :
    IsSemiLinearSemiring K := fun u v huv ↦ by
  by_cases hu : u = 0
  · right; rw [hu, zero_add] at huv; rw [huv]; exact isUnit_one
  · left; exact isUnit_iff_ne_zero.mpr hu

/-- Every ideal of a semifield is either `⊥` or `⊤`. -/
theorem semifield_ideal_eq_bot_or_top {K : Type*} [Semifield K] (I : Ideal K) :
    I = ⊥ ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right; rw [Ideal.eq_top_iff_one]
    have hne : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hI (Submodule.ext fun x ↦ ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ I.zero_mem⟩)
    rcases hne with ⟨x, hxI, hx0⟩
    simpa [inv_mul_cancel₀ hx0] using I.mul_mem_left x⁻¹ hxI

/-- Every semifield is a principal ideal semidomain. -/
theorem semifield_isPrincipalIdealSemidomain (K : Type*) [Semifield K] :
    IsPrincipalIdealSemidomain K := ⟨inferInstance, inferInstance⟩

/-- Every semifield is a linear semiring. -/
theorem semifield_isLinearSemiring (K : Type*) [Semifield K] :
    IsLinearSemiring K := ⟨semifield_isSemiLinearSemiring K, semifield_isPrincipalIdealSemidomain K⟩

theorem maxTropical_real_isSemiLinearSemiring : IsSemiLinearSemiring (MaxTropical (WithBot ℝ)) :=
  semifield_isSemiLinearSemiring _

theorem minTropical_real_isSemiLinearSemiring : IsSemiLinearSemiring (MinTropical (WithTop ℝ)) :=
  semifield_isSemiLinearSemiring _

theorem maxTropical_real_ideal_eq_bot_or_top (I : Ideal (MaxTropical (WithBot ℝ))) :
    I = ⊥ ∨ I = ⊤ := semifield_ideal_eq_bot_or_top I

theorem maxTropical_real_isPrincipalIdealSemidomain :
    IsPrincipalIdealSemidomain (MaxTropical (WithBot ℝ)) := semifield_isPrincipalIdealSemidomain _

theorem minTropical_real_isPrincipalIdealSemidomain :
    IsPrincipalIdealSemidomain (MinTropical (WithTop ℝ)) := semifield_isPrincipalIdealSemidomain _

theorem maxTropical_real_isLinearSemiring : IsLinearSemiring (MaxTropical (WithBot ℝ)) :=
  semifield_isLinearSemiring _

theorem minTropical_real_isLinearSemiring : IsLinearSemiring (MinTropical (WithTop ℝ)) :=
  semifield_isLinearSemiring _

end TropicalSemiringExamples

section RankTheoremAndCounterexamples

/-- Repair of `thm:rank` over a PID: every submodule `E` of a finitely generated free `R`-module
of rank `n` is free and finitely generated with a free basis of cardinality `m ≤ n`. -/
theorem thm_rank_pid_of_basis {R F : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup F] [Module R F] {n : ℕ} (b : Module.Basis (Fin n) R F)
    (E : Submodule R F) :
    E.FG ∧ ∃ (m : ℕ) (B : Finset E), m ≤ n ∧ IsFreeBasis R (B : Set E) ∧ B.card = m := by
  classical
  let snf := Submodule.smithNormalForm b E
  let bE : Module.Basis (Fin snf.1) R E := snf.2.bN
  have hmn : snf.1 ≤ n := by simpa using Fintype.card_le_of_injective snf.2.f snf.2.f.injective
  let B : Finset E := Finset.univ.image bE
  have hB_free : IsFreeBasis R (B : Set E) := by
    refine ⟨?_, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact bE.span_eq⟩
    rw [isFreeSet_iff, linearIndependent_subtype_iff, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
    exact (linearIndepOn_id_range_iff bE.injective).mpr bE.linearIndependent
  refine ⟨⟨B.image Subtype.val, Submodule.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩,
    snf.1, B, hmn, hB_free, by rw [Finset.card_image_of_injective _ bE.injective, Finset.card_fin]⟩
  · exact Submodule.span_le.mpr (fun y hy ↦
      let ⟨e, _, he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy); he ▸ e.2) hx
  · have hmap := Submodule.mem_map_of_mem (f := E.subtype) (hB_free.2.symm ▸ Submodule.mem_top :
      (⟨x, hx⟩ : E) ∈ Submodule.span R (B : Set E))
    rw [Submodule.map_span] at hmap; simpa [Finset.coe_image] using hmap

/-- Specialization of `thm_rank_pid_of_basis` to `Fin n → R` over a PID `R`. -/
theorem thm_rank_pid {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) (E : Submodule R (Fin n → R)) :
    E.FG ∧ ∃ (m : ℕ) (B : Finset E), m ≤ n ∧ IsFreeBasis R (B : Set E) ∧ B.card = m :=
  thm_rank_pid_of_basis (Pi.basisFun R (Fin n)) E

private abbrev TropReal := MaxTropical (WithBot ℝ)

private noncomputable def tropR (x : ℝ) : TropReal := MaxTropical.trop (x : WithBot ℝ)

private lemma tropR_le_iff {x y : ℝ} : tropR x ≤ tropR y ↔ x ≤ y := by
  rw [tropR, tropR, ← MaxTropical.tropOrderIso.le_iff_le]; exact WithBot.coe_le_coe

private lemma tropR_lt_iff {x y : ℝ} : tropR x < tropR y ↔ x < y := by
  rw [tropR, tropR, ← MaxTropical.tropOrderIso.lt_iff_lt]; exact WithBot.coe_lt_coe

private lemma zero_lt_tropR (x : ℝ) : (0 : TropReal) < tropR x := by
  change MaxTropical.tropOrderIso (⊥ : WithBot ℝ) < MaxTropical.tropOrderIso (x : WithBot ℝ)
  exact MaxTropical.tropOrderIso.lt_iff_lt.mpr (WithBot.bot_lt_coe x)

private lemma tropR_add (x y : ℝ) : tropR x + tropR y = tropR (max x y) :=
  MaxTropical.untrop_injective (by simp [tropR])

private lemma tropR_mul (x y : ℝ) : tropR x * tropR y = tropR (x + y) :=
  MaxTropical.untrop_injective (by simp [tropR, WithBot.coe_add])

private lemma tropReal_eq_zero_or_exists (t : TropReal) : t = 0 ∨ ∃ x : ℝ, t = tropR x := by
  cases h : MaxTropical.untrop t with
  | bot => exact Or.inl (MaxTropical.untrop_injective (by simpa using h))
  | coe x => exact Or.inr ⟨x, MaxTropical.untrop_injective (by simpa [tropR] using h)⟩

private lemma tropReal_add_eq_max (a b : TropReal) : a + b = max a b :=
  MaxTropical.untrop_injective (by simp)

/-- First counterexample to `thm:rank` over principal ideal semidomains: over the linear semiring
`MaxTropical (WithBot ℝ)`, the subsemimodule `E = {v | v = 0 ∨ v 1 < v 0}` of `Fin 2 → T` is not
finitely generated. -/
theorem counterexample_thm_rank_not_fg :
    IsLinearSemiring (MaxTropical (WithBot ℝ)) ∧
    ∃ E : Submodule (MaxTropical (WithBot ℝ)) (Fin 2 → MaxTropical (WithBot ℝ)), ¬ E.FG := by
  refine ⟨maxTropical_real_isLinearSemiring, ?_⟩
  let E : Submodule TropReal (Fin 2 → TropReal) :=
    { carrier := {v | (v 0 = 0 ∧ v 1 = 0) ∨ v 1 < v 0}
      zero_mem' := Or.inl ⟨rfl, rfl⟩
      add_mem' := fun {u v} hu hv ↦ by
        rcases hu with ⟨hu0, hu1⟩ | hu
        · rcases hv with ⟨hv0, hv1⟩ | hv
          · exact Or.inl ⟨by simp [hu0, hv0], by simp [hu1, hv1]⟩
          · exact Or.inr (by simpa [hu0, hu1] using hv)
        · rcases hv with ⟨hv0, hv1⟩ | hv
          · exact Or.inr (by simpa [hv0, hv1] using hu)
          · right; change u 1 + v 1 < u 0 + v 0
            rw [tropReal_add_eq_max, tropReal_add_eq_max]
            exact max_lt (lt_of_lt_of_le hu (le_max_left _ _))
              (lt_of_lt_of_le hv (le_max_right _ _))
      smul_mem' := fun r {v} hv ↦ by
        rcases tropReal_eq_zero_or_exists r with rfl | ⟨c, rfl⟩
        · exact Or.inl ⟨by simp, by simp⟩
        · rcases hv with ⟨hv0, hv1⟩ | hv
          · exact Or.inl ⟨by simp [hv0], by simp [hv1]⟩
          · right; change tropR c * v 1 < tropR c * v 0
            rcases tropReal_eq_zero_or_exists (v 0) with hv0 | ⟨x, hx⟩
            · exact absurd hv (not_lt_of_ge (hv0 ▸ (bot_le : (0 : TropReal) ≤ v 1)))
            · rcases tropReal_eq_zero_or_exists (v 1) with hv1 | ⟨y, hy⟩
              · rw [hv1, hx, mul_zero, tropR_mul]; exact zero_lt_tropR (c + x)
              · rw [hx, hy] at hv ⊢; rw [tropR_mul, tropR_mul, tropR_lt_iff]
                linarith [tropR_lt_iff.mp hv] }
  refine ⟨E, fun ⟨S, hS⟩ ↦ ?_⟩
  have hratio_lt : ∀ s ∈ S, s 1 / s 0 < 1 := fun s hs ↦ by
    rcases (hS ▸ Submodule.subset_span hs : s ∈ E) with ⟨hs0, hs1⟩ | hs_lt
    · rw [hs0, hs1, zero_div]; exact zero_lt_tropR 0
    · rcases tropReal_eq_zero_or_exists (s 0) with hs0 | ⟨x, hx⟩
      · exact absurd hs_lt (not_lt_of_ge (hs0 ▸ (bot_le : (0 : TropReal) ≤ s 1)))
      · rcases tropReal_eq_zero_or_exists (s 1) with hs1 | ⟨y, hy⟩
        · rw [hs1, zero_div]; exact zero_lt_tropR 0
        · rw [hx, hy] at hs_lt ⊢
          have hdiv : tropR y / tropR x = tropR (y - x) := MaxTropical.div_trop_coe y x
          rw [hdiv]; exact tropR_lt_iff.mpr (by linarith [tropR_lt_iff.mp hs_lt])
  let q : TropReal := S.sup fun s ↦ s 1 / s 0
  have hq_lt : q < 1 := (Finset.sup_lt_iff (zero_lt_tropR 0)).mpr hratio_lt
  have hbound : ∀ v ∈ E, v 1 ≤ q * v 0 := fun v hv ↦ by
    rw [← hS] at hv
    refine Submodule.span_induction (p := fun v _ ↦ v 1 ≤ q * v 0)
      (fun s hs ↦ ?_) (by simp) (fun u w _ _ hu hw ↦ ?_) (fun c u _ hu ↦ ?_) hv
    · rcases (hS ▸ Submodule.subset_span hs : s ∈ E) with ⟨hs0, hs1⟩ | hs_lt
      · simp [hs0, hs1]
      · have hs0_ne : s 0 ≠ 0 := fun h0 ↦
          not_lt_of_ge (h0 ▸ (bot_le : (0 : TropReal) ≤ s 1)) hs_lt
        calc s 1 = (s 1 / s 0) * s 0 := (div_mul_cancel₀ (s 1) hs0_ne).symm
          _ ≤ q * s 0 := by have := Finset.le_sup (f := fun s ↦ s 1 / s 0) hs; gcongr
    · change u 1 + w 1 ≤ q * (u 0 + w 0)
      rw [mul_add, tropReal_add_eq_max, tropReal_add_eq_max]; exact max_le_max hu hw
    · change c * u 1 ≤ q * (c * u 0)
      calc c * u 1 ≤ c * (q * u 0) := by gcongr
        _ = q * (c * u 0) := mul_left_comm _ _ _
  rcases tropReal_eq_zero_or_exists q with hq0 | ⟨a, ha⟩
  · have hle := hbound ![tropR 0, tropR (-1)] (Or.inr (tropR_lt_iff.mpr (by norm_num)))
    rw [hq0, zero_mul] at hle; exact not_lt_of_ge hle (zero_lt_tropR (-1))
  · have ha_neg : a < 0 := tropR_lt_iff.mp (ha ▸ hq_lt)
    have hle := hbound ![tropR 0, tropR (a / 2)] (Or.inr (tropR_lt_iff.mpr (by linarith)))
    rw [ha] at hle; change tropR (a / 2) ≤ tropR a * tropR 0 at hle
    rw [tropR_mul, add_zero, tropR_le_iff] at hle; linarith

private lemma trop_triple_span {u₁ u₂ u₃ w : Fin 3 → TropReal}
    (h : w ∈ Submodule.span TropReal ({u₁, u₂, u₃} : Set (Fin 3 → TropReal))) :
    ∃ c₁ c₂ c₃ : TropReal, c₁ • u₁ + c₂ • u₂ + c₃ • u₃ = w := by
  have h1 : w ∈ Submodule.span TropReal (({u₁, u₂, u₃} : Finset _) : Set _) := by simpa using h
  rcases (mem_span_finset_iff_exists_sum {u₁, u₂, u₃} w).mp h1 with ⟨c, hc⟩
  refine ⟨c u₁, if u₂ = u₁ then 0 else c u₂, if u₃ = u₁ ∨ u₃ = u₂ then 0 else c u₃, ?_⟩
  rw [← hc]
  by_cases h21 : u₂ = u₁
  · subst h21; by_cases h31 : u₃ = u₂
    · subst h31; simp
    · simp [Finset.sum_pair (Ne.symm h31), h31]
  · by_cases h31 : u₃ = u₁
    · subst h31; simp [h21, add_comm]
    · by_cases h32 : u₃ = u₂
      · subst h32; simp [Finset.sum_pair (Ne.symm h21), h21]
      · have hnot1 : u₁ ∉ ({u₂, u₃} : Finset _) := by simp [Ne.symm h21, Ne.symm h31]
        have hnot2 : u₂ ∉ ({u₃} : Finset _) := by simp [Ne.symm h32]
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
        simp [h21, h31, h32, add_assoc]

private lemma trop_sum3_le_iff {a b c d : TropReal} :
    a + b + c ≤ d ↔ a ≤ d ∧ b ≤ d ∧ c ≤ d := by
  rw [tropReal_add_eq_max, tropReal_add_eq_max, max_le_iff, max_le_iff, and_assoc]

private lemma trop_mul_le_of_mul_le {c : TropReal} {r s : ℝ}
    (h : c * tropR r ≤ tropR s) : c ≤ tropR (s - r) := by
  rcases tropReal_eq_zero_or_exists c with rfl | ⟨x, rfl⟩
  · exact bot_le
  · rw [tropR_mul, tropR_le_iff] at h; exact tropR_le_iff.mpr (by linarith)

/-- Second counterexample to `thm:rank` over principal ideal semidomains: over `MaxTropical
(WithBot ℝ)`, there is a finitely generated subsemimodule `E ≤ Fin 3 → T` admitting a linearly
independent generating set of cardinality `4 > 3` and admitting no free basis at all. -/
theorem counterexample_thm_rank_basis_four :
    IsLinearSemiring (MaxTropical (WithBot ℝ)) ∧
    ∃ E : Submodule (MaxTropical (WithBot ℝ)) (Fin 3 → MaxTropical (WithBot ℝ)),
      E.FG ∧
      (∃ S : Finset E, IsSemimoduleBasis (MaxTropical (WithBot ℝ)) (S : Set E) ∧ S.card = 4) ∧
      (∀ B : Set E, ¬ IsFreeBasis (MaxTropical (WithBot ℝ)) B) := by
  classical
  refine ⟨maxTropical_real_isLinearSemiring, ?_⟩
  let v₁ : Fin 3 → TropReal := ![tropR 0, tropR 0, tropR 2]
  let v₂ : Fin 3 → TropReal := ![tropR 0, tropR 2, tropR 0]
  let v₃ : Fin 3 → TropReal := ![tropR 0, tropR 1, tropR (-1)]
  let v₄ : Fin 3 → TropReal := ![tropR 0, tropR (-1), tropR 1]
  have ne1 : ∀ {u w : Fin 3 → TropReal} {a b : ℝ}, u 1 = tropR a → w 1 = tropR b → a ≠ b → u ≠ w :=
    fun hu hw hab h ↦ hab (le_antisymm (tropR_le_iff.mp (by rw [← hu, ← hw, h]))
      (tropR_le_iff.mp (by rw [← hu, ← hw, h])))
  have h12 : v₁ ≠ v₂ := ne1 rfl rfl (by norm_num)
  have h13 : v₁ ≠ v₃ := ne1 rfl rfl (by norm_num)
  have h14 : v₁ ≠ v₄ := ne1 rfl rfl (by norm_num)
  have h23 : v₂ ≠ v₃ := ne1 rfl rfl (by norm_num)
  have h24 : v₂ ≠ v₄ := ne1 rfl rfl (by norm_num)
  have h34 : v₃ ≠ v₄ := ne1 rfl rfl (by norm_num)
  have hcontra : ∀ {c₁ c₂ c₃ : TropReal} {r₁ r₂ r₃ b₁ b₂ b₃ t : ℝ},
      c₁ ≤ tropR b₁ → c₂ ≤ tropR b₂ → c₃ ≤ tropR b₃ →
      c₁ * tropR r₁ + c₂ * tropR r₂ + c₃ * tropR r₃ = tropR t →
      b₁ + r₁ < t → b₂ + r₂ < t → b₃ + r₃ < t → False := by
    intro c₁ c₂ c₃ r₁ r₂ r₃ b₁ b₂ b₃ t h1 h2 h3 heq lt1 lt2 lt3
    have hle : c₁ * tropR r₁ + c₂ * tropR r₂ + c₃ * tropR r₃ ≤
        tropR (max (max (b₁ + r₁) (b₂ + r₂)) (b₃ + r₃)) := by
      have m1 : c₁ * tropR r₁ ≤ tropR (b₁ + r₁) := by rw [← tropR_mul]; gcongr
      have m2 : c₂ * tropR r₂ ≤ tropR (b₂ + r₂) := by rw [← tropR_mul]; gcongr
      have m3 : c₃ * tropR r₃ ≤ tropR (b₃ + r₃) := by rw [← tropR_mul]; gcongr
      rw [trop_sum3_le_iff]
      refine ⟨le_trans m1 (tropR_le_iff.mpr (le_trans (le_max_left _ _) (le_max_left _ _))),
        le_trans m2 (tropR_le_iff.mpr (le_trans (le_max_right _ _) (le_max_left _ _))),
        le_trans m3 (tropR_le_iff.mpr (le_max_right _ _))⟩
    rw [heq, tropR_le_iff] at hle; exact not_lt_of_ge hle (max_lt (max_lt lt1 lt2) lt3)
  have sdiff4 : ∀ {a b c d : Fin 3 → TropReal}, a ≠ b → a ≠ c → a ≠ d →
      ({a, b, c, d} : Set _) \ {a} = {b, c, d} := fun hab hac had ↦ Set.ext fun x ↦ by
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, ?_⟩⟩
    rintro rfl; rcases hx with rfl | rfl | rfl <;> contradiction
  let S₀ : Finset (Fin 3 → TropReal) := {v₁, v₂, v₃, v₄}
  let E : Submodule TropReal (Fin 3 → TropReal) := Submodule.span TropReal (S₀ : Set _)
  have hS₀_li : IsSemimoduleLinIndep TropReal (S₀ : Set (Fin 3 → TropReal)) := by
    intro α hα hmem
    simp only [S₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hα hmem
    rcases hα with rfl | rfl | rfl | rfl
    · rw [sdiff4 h12 h13 h14] at hmem
      rcases trop_triple_span hmem with ⟨c₂, c₃, c₄, hc⟩
      rcases trop_sum3_le_iff.mp (le_of_eq (by simpa [v₁, v₂, v₃, v₄] using congr_fun hc 0) :
        c₂ * tropR 0 + c₃ * tropR 0 + c₄ * tropR 0 ≤ tropR 0) with ⟨h02, h03, h04⟩
      exact hcontra (trop_mul_le_of_mul_le h02) (trop_mul_le_of_mul_le h03)
        (trop_mul_le_of_mul_le h04) (by simpa [v₁, v₂, v₃, v₄] using congr_fun hc 2)
        (by norm_num) (by norm_num) (by norm_num)
    · have hs : ({v₁, v₂, v₃, v₄} : Set _) \ {v₂} = {v₁, v₃, v₄} := by
        rw [Set.insert_comm v₁ v₂]; exact sdiff4 h12.symm h23 h24
      rw [hs] at hmem
      rcases trop_triple_span hmem with ⟨c₁, c₃, c₄, hc⟩
      rcases trop_sum3_le_iff.mp (le_of_eq (by simpa [v₁, v₂, v₃, v₄] using congr_fun hc 0) :
        c₁ * tropR 0 + c₃ * tropR 0 + c₄ * tropR 0 ≤ tropR 0) with ⟨h01, h03, h04⟩
      exact hcontra (trop_mul_le_of_mul_le h01) (trop_mul_le_of_mul_le h03)
        (trop_mul_le_of_mul_le h04) (by simpa [v₁, v₂, v₃, v₄] using congr_fun hc 1)
        (by norm_num) (by norm_num) (by norm_num)
    · have hs : ({v₁, v₂, v₃, v₄} : Set _) \ {v₃} = {v₁, v₂, v₄} := by
        rw [show ({v₁, v₂, v₃, v₄} : Set _) = {v₃, v₁, v₂, v₄} by ext x; simp; tauto]
        exact sdiff4 h13.symm h23.symm h34
      rw [hs] at hmem
      rcases trop_triple_span hmem with ⟨c₁, c₂, c₄, hc⟩
      rcases trop_sum3_le_iff.mp (le_of_eq (by simpa [v₁, v₂, v₃, v₄] using congr_fun hc 2) :
        c₁ * tropR 2 + c₂ * tropR 0 + c₄ * tropR 1 ≤ tropR (-1)) with ⟨h21, h22, h24⟩
      exact hcontra (trop_mul_le_of_mul_le h21) (trop_mul_le_of_mul_le h22)
        (trop_mul_le_of_mul_le h24) (by simpa [v₁, v₂, v₃, v₄] using congr_fun hc 0)
        (by norm_num) (by norm_num) (by norm_num)
    · have hs : ({v₁, v₂, v₃, v₄} : Set _) \ {v₄} = {v₁, v₂, v₃} := by
        rw [show ({v₁, v₂, v₃, v₄} : Set _) = {v₄, v₁, v₂, v₃} by ext x; simp; tauto]
        exact sdiff4 h14.symm h24.symm h34.symm
      rw [hs] at hmem
      rcases trop_triple_span hmem with ⟨c₁, c₂, c₃, hc⟩
      rcases trop_sum3_le_iff.mp (le_of_eq (by simpa [v₁, v₂, v₃, v₄] using congr_fun hc 1) :
        c₁ * tropR 0 + c₂ * tropR 2 + c₃ * tropR 1 ≤ tropR (-1)) with ⟨h11, h12', h13'⟩
      exact hcontra (trop_mul_le_of_mul_le h11) (trop_mul_le_of_mul_le h12')
        (trop_mul_le_of_mul_le h13') (by simpa [v₁, v₂, v₃, v₄] using congr_fun hc 0)
        (by norm_num) (by norm_num) (by norm_num)
  let e₁ : E := ⟨v₁, Submodule.subset_span (by simp [S₀])⟩
  let e₂ : E := ⟨v₂, Submodule.subset_span (by simp [S₀])⟩
  let e₃ : E := ⟨v₃, Submodule.subset_span (by simp [S₀])⟩
  let e₄ : E := ⟨v₄, Submodule.subset_span (by simp [S₀])⟩
  let S : Finset E := {e₁, e₂, e₃, e₄}
  have he12 : e₁ ≠ e₂ := fun h ↦ h12 (congr_arg Subtype.val h)
  have he13 : e₁ ≠ e₃ := fun h ↦ h13 (congr_arg Subtype.val h)
  have he14 : e₁ ≠ e₄ := fun h ↦ h14 (congr_arg Subtype.val h)
  have he23 : e₂ ≠ e₃ := fun h ↦ h23 (congr_arg Subtype.val h)
  have he24 : e₂ ≠ e₄ := fun h ↦ h24 (congr_arg Subtype.val h)
  have he34 : e₃ ≠ e₄ := fun h ↦ h34 (congr_arg Subtype.val h)
  have hS_img : E.subtype '' (S : Set E) = (S₀ : Set (Fin 3 → TropReal)) := by
    ext x; simp [S, S₀, e₁, e₂, e₃, e₄]
  have hS_basis : IsSemimoduleBasis TropReal (S : Set E) := by
    refine ⟨fun α hα hmem ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · have hmap := Submodule.mem_map_of_mem (f := E.subtype) hmem
      rw [Submodule.map_span, Set.image_sdiff E.injective_subtype, hS_img, Set.image_singleton]
        at hmap
      exact hS₀_li α.1 (hS_img ▸ ⟨α, hα, rfl⟩) hmap
    · have hx : (x : Fin 3 → TropReal) ∈ Submodule.span TropReal (S₀ : Set _) := x.2
      rw [← hS_img, ← Submodule.map_span] at hx
      rcases hx with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy
  have hS_not_free : ¬ IsFreeSet TropReal (S : Set E) := fun hfree ↦ by
    rw [isFreeSet_iff, linearIndependent_subtype_iff, linearIndepOn_finset_iffₛ] at hfree
    have hrel : e₁ + e₂ = e₁ + e₂ + e₃ := Subtype.ext (funext fun i ↦ by
      fin_cases i
      · change tropR 0 + tropR 0 = tropR 0 + tropR 0 + tropR 0; simp
      · change tropR 0 + tropR 2 = tropR 0 + tropR 2 + tropR 1; simp only [tropR_add]; norm_num
      · change tropR 2 + tropR 0 = tropR 2 + tropR 0 + tropR (-1); simp only [tropR_add]; norm_num)
    let f : E → TropReal := fun x ↦ if x = e₁ ∨ x = e₂ then 1 else 0
    let g : E → TropReal := fun x ↦ if x = e₁ ∨ x = e₂ ∨ x = e₃ then 1 else 0
    have hsum : ∑ x ∈ S, f x • id x = ∑ x ∈ S, g x • id x := by
      have hfS : ∑ x ∈ S, f x • id x = e₁ + e₂ := by
        simp [S, f, he12, he13, he14, he23, he24, he34,
          he13.symm, he14.symm, he23.symm, he24.symm]
      have hgS : ∑ x ∈ S, g x • id x = e₁ + e₂ + e₃ := by
        simp [S, g, he12, he13, he14, he23, he24, he34,
          he14.symm, he24.symm, he34.symm, add_assoc]
      rw [hfS, hgS]; exact hrel
    exact (zero_ne_one : (0 : TropReal) ≠ 1)
      (by simpa [f, g, he13.symm, he23.symm] using hfree f g hsum e₃ (by simp [S]))
  refine ⟨E, ⟨S₀, rfl⟩, ⟨S, hS_basis, by simp [S, he12, he13, he14, he23, he24, he34]⟩, ?_⟩
  intro B hB
  have hB_fin : B.Finite := by
    choose F hFB hxF using fun x : S ↦
      Submodule.mem_span_finite_of_mem_span (hB.2.symm ▸ Submodule.mem_top :
        x.1 ∈ Submodule.span TropReal B)
    let U : Finset E := Finset.univ.biUnion F
    have hUB : (U : Set E) ⊆ B := fun b hb ↦
      let ⟨x, _, hbx⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hb); hFB x hbx
    have hUspan : Submodule.span TropReal (U : Set E) = ⊤ := by
      rw [eq_top_iff, ← hS_basis.2, Submodule.span_le]; intro x hx
      exact Submodule.span_mono (fun b hb ↦
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, hb⟩)) (hxF ⟨x, hx⟩)
    have hBeq : B = (U : Set E) := Set.Subset.antisymm (fun b hb ↦ by_contra fun hbU ↦ by
      have hsub : (U : Set E) ⊆ B \ {b} := fun y hy ↦ ⟨hUB hy, fun hyb ↦ hbU (hyb ▸ hy)⟩
      exact hB.1.isSemimoduleLinIndep b hb
        ((top_unique (hUspan ▸ Submodule.span_mono hsub)).symm ▸ Submodule.mem_top)) hUB
    exact hBeq ▸ U.finite_toSet
  let _ : Fintype B := hB_fin.fintype
  let bB : Module.Basis B TropReal E :=
    Module.Basis.mk hB.1 (by rw [Subtype.range_coe_subtype]; exact le_of_eq hB.2.symm)
  let e : E ≃ₗ[TropReal] (Fin (Fintype.card B) → TropReal) :=
    (bB.reindex (Fintype.equivFin B)).equivFun
  have _ : IsZeroSumFree TropReal := SemifieldProjectivization.isZeroSumFree_maxTropical_withBot ℝ
  have hS_img_free := isFreeBasis_of_isSemimoduleBasis_of_isZeroSumFree
    maxTropical_real_isSemiLinearSemiring
    (S := S.image e) (by rw [Finset.coe_image]; exact isSemimoduleBasis_image_equiv e hS_basis)
  apply hS_not_free
  rw [isFreeSet_iff, linearIndependent_subtype_iff]
  have hli := hS_img_free.1
  rw [isFreeSet_iff, linearIndependent_subtype_iff, Finset.coe_image] at hli
  exact ((linearIndepOn_iff_image e.injective.injOn).mpr hli).of_comp e.toLinearMap

end RankTheoremAndCounterexamples

section TropicalLines

/-- A tropical line in `ℝ²`, determined by its vertex `v = (v₁, v₂)`. -/
@[ext]
structure TropicalLine where
  /-- The vertex of the tropical line. -/
  vertex : ℝ × ℝ

/-- The tropical line defined by `p(x, y) = max (a + x) (b + y) c`, with vertex `(c - a, c - b)`. -/
def TropicalLine.ofCoeffs (a b c : ℝ) : TropicalLine := ⟨(c - a, c - b)⟩

theorem TropicalLine.ofCoeffs_def (a b c : ℝ) :
    TropicalLine.ofCoeffs a b c = ⟨(c - a, c - b)⟩ := by rfl

@[simp]
theorem TropicalLine.ofCoeffs_vertex (a b c : ℝ) :
    (TropicalLine.ofCoeffs a b c).vertex = (c - a, c - b) := by rfl

/-- The west ray `{p | p.1 ≤ v.1 ∧ p.2 = v.2}` of a tropical line (direction `(-1, 0)`). -/
def TropicalLine.westRay (L : TropicalLine) : Set (ℝ × ℝ) :=
  {p | p.1 ≤ L.vertex.1 ∧ p.2 = L.vertex.2}

/-- The south ray `{p | p.1 = v.1 ∧ p.2 ≤ v.2}` of a tropical line (direction `(0, -1)`). -/
def TropicalLine.southRay (L : TropicalLine) : Set (ℝ × ℝ) :=
  {p | p.1 = L.vertex.1 ∧ p.2 ≤ L.vertex.2}

/-- The northeast ray `{p | v.1 ≤ p.1 ∧ p.1 - v.1 = p.2 - v.2}` of a tropical line
(direction `(1, 1)`). -/
def TropicalLine.neRay (L : TropicalLine) : Set (ℝ × ℝ) :=
  {p | L.vertex.1 ≤ p.1 ∧ p.1 - L.vertex.1 = p.2 - L.vertex.2}

/-- The set of points on a tropical line: the union of its three rays. -/
def TropicalLine.points (L : TropicalLine) : Set (ℝ × ℝ) :=
  L.westRay ∪ (L.southRay ∪ L.neRay)

theorem TropicalLine.westRay_def (L : TropicalLine) :
    L.westRay = {p | p.1 ≤ L.vertex.1 ∧ p.2 = L.vertex.2} := by rfl

theorem TropicalLine.southRay_def (L : TropicalLine) :
    L.southRay = {p | p.1 = L.vertex.1 ∧ p.2 ≤ L.vertex.2} := by rfl

theorem TropicalLine.neRay_def (L : TropicalLine) :
    L.neRay = {p | L.vertex.1 ≤ p.1 ∧ p.1 - L.vertex.1 = p.2 - L.vertex.2} := by rfl

theorem TropicalLine.points_def (L : TropicalLine) :
    L.points = L.westRay ∪ (L.southRay ∪ L.neRay) := by rfl

@[simp]
theorem TropicalLine.mem_westRay {L : TropicalLine} {p : ℝ × ℝ} :
    p ∈ L.westRay ↔ p.1 ≤ L.vertex.1 ∧ p.2 = L.vertex.2 := by rfl

@[simp]
theorem TropicalLine.mem_southRay {L : TropicalLine} {p : ℝ × ℝ} :
    p ∈ L.southRay ↔ p.1 = L.vertex.1 ∧ p.2 ≤ L.vertex.2 := by rfl

@[simp]
theorem TropicalLine.mem_neRay {L : TropicalLine} {p : ℝ × ℝ} :
    p ∈ L.neRay ↔ L.vertex.1 ≤ p.1 ∧ p.1 - L.vertex.1 = p.2 - L.vertex.2 := by rfl

@[simp]
theorem TropicalLine.mem_points {L : TropicalLine} {p : ℝ × ℝ} :
    p ∈ L.points ↔ p ∈ L.westRay ∨ p ∈ L.southRay ∨ p ∈ L.neRay := by rfl

theorem TropicalLine.vertex_mem_points (L : TropicalLine) : L.vertex ∈ L.points :=
  Or.inl ⟨le_rfl, rfl⟩

/-- The corner locus of `max (a + x) (b + y) c`, where the maximum is attained at least twice. -/
def TropicalLine.cornerLocus (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p | (b + p.2 = c ∧ a + p.1 ≤ c) ∨ (a + p.1 = c ∧ b + p.2 ≤ c) ∨
    (a + p.1 = b + p.2 ∧ c ≤ a + p.1)}

theorem TropicalLine.cornerLocus_def (a b c : ℝ) :
    TropicalLine.cornerLocus a b c =
      {p | (b + p.2 = c ∧ a + p.1 ≤ c) ∨ (a + p.1 = c ∧ b + p.2 ≤ c) ∨
        (a + p.1 = b + p.2 ∧ c ≤ a + p.1)} := by rfl

/-- The points of `TropicalLine.ofCoeffs a b c` coincide with the corner locus of
`max (a + x) (b + y) c`. -/
theorem TropicalLine.points_ofCoeffs_eq_cornerLocus (a b c : ℝ) :
    (TropicalLine.ofCoeffs a b c).points = TropicalLine.cornerLocus a b c := by
  ext ⟨x, y⟩
  simp only [TropicalLine.mem_points, TropicalLine.mem_westRay, TropicalLine.mem_southRay,
    TropicalLine.mem_neRay, TropicalLine.ofCoeffs_vertex, TropicalLine.cornerLocus, Set.mem_ofPred]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- Every tropical line is the translate by `L.vertex` of
`TropicalPolynomial.standardTropicalLine.hypersurface`. -/
theorem TropicalLine.mem_points_iff_mem_standardTropicalLine (L : TropicalLine) (p : ℝ × ℝ) :
    p ∈ L.points ↔
      ![p.1 - L.vertex.1, p.2 - L.vertex.2] ∈
        TropicalPolynomial.standardTropicalLine.hypersurface := by
  rw [TropicalPolynomial.hypersurface_standardTropicalLine,
    TropicalPolynomial.mem_zeroTropConfigHypersurface_standardTropLineConfig2D_iff]
  simp only [TropicalLine.mem_points, TropicalLine.mem_westRay, TropicalLine.mem_southRay,
    TropicalLine.mem_neRay, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- Two points in `ℝ²` are coaxial if they share a horizontal, vertical, or slope-1 line. -/
def CoaxialPoints (p q : ℝ × ℝ) : Prop :=
  p.2 = q.2 ∨ p.1 = q.1 ∨ p.1 - p.2 = q.1 - q.2

theorem coaxialPoints_def (p q : ℝ × ℝ) :
    CoaxialPoints p q = (p.2 = q.2 ∨ p.1 = q.1 ∨ p.1 - p.2 = q.1 - q.2) := by rfl

@[simp]
theorem coaxialPoints_iff (p q : ℝ × ℝ) :
    CoaxialPoints p q ↔ p.2 = q.2 ∨ p.1 = q.1 ∨ p.1 - p.2 = q.1 - q.2 := by rfl

theorem coaxialPoints_refl (p : ℝ × ℝ) : CoaxialPoints p p := Or.inl rfl

theorem coaxialPoints_symm {p q : ℝ × ℝ} (h : CoaxialPoints p q) : CoaxialPoints q p := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)

/-- Geometric characterization of coaxiality: `p` and `q` are coaxial iff they lie on a common
ray of some tropical line. -/
theorem coaxialPoints_iff_exists_common_ray (p q : ℝ × ℝ) :
    CoaxialPoints p q ↔
      ∃ L : TropicalLine,
        (p ∈ L.westRay ∧ q ∈ L.westRay) ∨
        (p ∈ L.southRay ∧ q ∈ L.southRay) ∨
        (p ∈ L.neRay ∧ q ∈ L.neRay) := by
  constructor
  · rintro (h | h | h)
    · exact ⟨⟨(max p.1 q.1, p.2)⟩, Or.inl ⟨⟨le_max_left _ _, rfl⟩, ⟨le_max_right _ _, h.symm⟩⟩⟩
    · exact ⟨⟨(p.1, max p.2 q.2)⟩,
        Or.inr (Or.inl ⟨⟨rfl, le_max_left _ _⟩, ⟨h.symm, le_max_right _ _⟩⟩)⟩
    · refine ⟨⟨(min p.1 q.1, min p.2 q.2)⟩, Or.inr (Or.inr ⟨⟨min_le_left _ _, ?_⟩,
        ⟨min_le_right _ _, ?_⟩⟩)⟩ <;>
        (rcases le_total p.1 q.1 with hle | hle
         · rw [min_eq_left hle, min_eq_left (by linarith : p.2 ≤ q.2)]; linarith
         · rw [min_eq_right hle, min_eq_right (by linarith : q.2 ≤ p.2)]; linarith)
  · rintro ⟨L, (⟨⟨_, hp2⟩, ⟨_, hq2⟩⟩ | ⟨⟨hp1, _⟩, ⟨hq1, _⟩⟩ | ⟨⟨_, hp⟩, ⟨_, hq⟩⟩)⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

/-- Two tropical lines are coaxial if their vertices are coaxial. -/
def CoaxialLines (L₁ L₂ : TropicalLine) : Prop := CoaxialPoints L₁.vertex L₂.vertex

theorem coaxialLines_def (L₁ L₂ : TropicalLine) :
    CoaxialLines L₁ L₂ = CoaxialPoints L₁.vertex L₂.vertex := by rfl

@[simp]
theorem coaxialLines_iff (L₁ L₂ : TropicalLine) :
    CoaxialLines L₁ L₂ ↔ CoaxialPoints L₁.vertex L₂.vertex := by rfl

private lemma existsUnique_tropicalLine_of_lt {p q : ℝ × ℝ} (h1 : p.1 < q.1)
    (h2 : p.2 ≠ q.2) (hd : p.1 - p.2 ≠ q.1 - q.2) :
    ∃! L : TropicalLine, p ∈ L.points ∧ q ∈ L.points := by
  have huniq : ∀ L : TropicalLine, p ∈ L.points → q ∈ L.points →
      (q.2 < p.2 ∧ L.vertex = (q.1, p.2)) ∨
      (p.2 < q.2 ∧ p.1 - p.2 < q.1 - q.2 ∧ L.vertex = (q.1 - q.2 + p.2, p.2)) ∨
      (p.2 < q.2 ∧ q.1 - q.2 < p.1 - p.2 ∧ L.vertex = (p.1, q.2 - q.1 + p.1)) := by
    intro L hp hq
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
      rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · exact absurd (by linarith) h2
    · exact Or.inl ⟨lt_of_le_of_ne (by linarith) h2.symm, Prod.ext hq1.symm hp2.symm⟩
    · exact Or.inr (Or.inl ⟨lt_of_le_of_ne (by linarith) h2, lt_of_le_of_ne (by linarith) hd,
        Prod.ext (by linarith) hp2.symm⟩)
    · linarith
    · linarith
    · exact Or.inr (Or.inr ⟨lt_of_le_of_ne (by linarith) h2, lt_of_le_of_ne (by linarith) hd.symm,
        Prod.ext hp1.symm (by linarith)⟩)
    · linarith
    · linarith
    · exact absurd (by linarith) hd
  rcases lt_or_gt_of_ne h2 with h2lt | h2gt
  · rcases lt_or_gt_of_ne hd with hdlt | hdgt
    · refine ⟨⟨(q.1 - q.2 + p.2, p.2)⟩,
        ⟨Or.inl ⟨by linarith, rfl⟩, Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩,
        fun L ⟨hp, hq⟩ ↦ TropicalLine.ext ?_⟩
      rcases huniq L hp hq with h | h | h <;> first | exact h.2.2 | linarith
    · refine ⟨⟨(p.1, q.2 - q.1 + p.1)⟩,
        ⟨Or.inr (Or.inl ⟨rfl, by linarith⟩), Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩,
        fun L ⟨hp, hq⟩ ↦ TropicalLine.ext ?_⟩
      rcases huniq L hp hq with h | h | h <;> first | exact h.2.2 | linarith
  · refine ⟨⟨(q.1, p.2)⟩,
      ⟨Or.inl ⟨by linarith, rfl⟩, Or.inr (Or.inl ⟨rfl, by linarith⟩)⟩,
      fun L ⟨hp, hq⟩ ↦ TropicalLine.ext ?_⟩
    rcases huniq L hp hq with h | h | h <;> first | exact h.2 | linarith

/-- Through any two non-coaxial points in `ℝ²` there passes a unique tropical line. -/
theorem existsUnique_tropicalLine_of_not_coaxial {p q : ℝ × ℝ} (h : ¬ CoaxialPoints p q) :
    ∃! L : TropicalLine, p ∈ L.points ∧ q ∈ L.points := by
  have h2 : p.2 ≠ q.2 := fun heq ↦ h (Or.inl heq)
  have h1 : p.1 ≠ q.1 := fun heq ↦ h (Or.inr (Or.inl heq))
  have hd : p.1 - p.2 ≠ q.1 - q.2 := fun heq ↦ h (Or.inr (Or.inr heq))
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact existsUnique_tropicalLine_of_lt hlt h2 hd
  · rcases existsUnique_tropicalLine_of_lt hgt h2.symm hd.symm with ⟨L, ⟨hq, hp⟩, hu⟩
    exact ⟨L, ⟨hp, hq⟩, fun L' ⟨hp', hq'⟩ ↦ hu L' ⟨hq', hp'⟩⟩

/-- Through any two coaxial points in `ℝ²` there pass infinitely many tropical lines. -/
theorem infinite_tropicalLines_of_coaxial {p q : ℝ × ℝ} (h : CoaxialPoints p q) :
    Set.Infinite {L : TropicalLine | p ∈ L.points ∧ q ∈ L.points} := by
  rcases h with h | h | h
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ TropicalLine.mk (max p.1 q.1 + n, p.2))
      (fun m n hmn ↦ Nat.cast_injective (add_left_cancel
        (congr_arg (fun L : TropicalLine ↦ L.vertex.1) hmn)))
      fun n ↦ ⟨Or.inl ⟨by linarith [le_max_left p.1 q.1, Nat.cast_nonneg (α := ℝ) n], rfl⟩,
        Or.inl ⟨by linarith [le_max_right p.1 q.1, Nat.cast_nonneg (α := ℝ) n], h.symm⟩⟩
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ TropicalLine.mk (p.1, max p.2 q.2 + n))
      (fun m n hmn ↦ Nat.cast_injective (add_left_cancel
        (congr_arg (fun L : TropicalLine ↦ L.vertex.2) hmn)))
      fun n ↦ ⟨Or.inr (Or.inl ⟨rfl, by linarith [le_max_left p.2 q.2, Nat.cast_nonneg (α := ℝ) n]⟩),
        Or.inr (Or.inl ⟨h.symm, by linarith [le_max_right p.2 q.2, Nat.cast_nonneg (α := ℝ) n]⟩)⟩
  · have hmin : min p.1 q.1 - min p.2 q.2 = p.1 - p.2 := by
      rcases le_total p.1 q.1 with hle | hle
      · rw [min_eq_left hle, min_eq_left (by linarith : p.2 ≤ q.2)]
      · rw [min_eq_right hle, min_eq_right (by linarith : q.2 ≤ p.2)]; linarith
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ TropicalLine.mk (min p.1 q.1 - n, min p.2 q.2 - n))
      (fun m n hmn ↦ Nat.cast_injective (show (m : ℝ) = n by
        have := congr_arg (fun L : TropicalLine ↦ L.vertex.1) hmn; dsimp at this; linarith))
      fun n ↦ ⟨Or.inr (Or.inr ⟨by linarith [min_le_left p.1 q.1, Nat.cast_nonneg (α := ℝ) n],
          by linarith⟩),
        Or.inr (Or.inr ⟨by linarith [min_le_right p.1 q.1, Nat.cast_nonneg (α := ℝ) n],
          by linarith⟩)⟩

/-- Axiomatic characterization of coaxiality: two points are coaxial iff infinitely many tropical
lines pass through both of them. -/
theorem coaxialPoints_iff_infinite_lines (p q : ℝ × ℝ) :
    CoaxialPoints p q ↔ Set.Infinite {L : TropicalLine | p ∈ L.points ∧ q ∈ L.points} :=
  ⟨infinite_tropicalLines_of_coaxial, fun hinf ↦ by_contra fun hnc ↦
    let ⟨L₀, _, huniq⟩ := existsUnique_tropicalLine_of_not_coaxial hnc
    hinf ((Set.finite_singleton L₀).subset fun L hL ↦ huniq L hL)⟩

/-- Tropical incidence dichotomy (Axiom 2): for any two points `p, q ∈ ℝ²`, either there exists a
unique tropical line containing both `p` and `q` or there exist infinitely many such lines. -/
theorem tropical_incidence_dichotomy (p q : ℝ × ℝ) :
    (∃! L : TropicalLine, p ∈ L.points ∧ q ∈ L.points) ∨
      Set.Infinite {L : TropicalLine | p ∈ L.points ∧ q ∈ L.points} := by
  by_cases h : CoaxialPoints p q
  · exact Or.inr (infinite_tropicalLines_of_coaxial h)
  · exact Or.inl (existsUnique_tropicalLine_of_not_coaxial h)

/-- Any two tropical lines passing through the same pair of distinct points are coaxial. -/
theorem coaxialLines_of_mem_of_ne {p q : ℝ × ℝ} (hpq : p ≠ q) {L₁ L₂ : TropicalLine}
    (h₁p : p ∈ L₁.points) (h₁q : q ∈ L₁.points)
    (h₂p : p ∈ L₂.points) (h₂q : q ∈ L₂.points) :
    CoaxialLines L₁ L₂ := by
  by_cases hcoax : CoaxialPoints p q
  · have hcoord : ∀ L : TropicalLine, p ∈ L.points → q ∈ L.points →
        (p.2 = q.2 → L.vertex.2 = p.2) ∧ (p.1 = q.1 → L.vertex.1 = p.1) ∧
        (p.1 - p.2 = q.1 - q.2 → L.vertex.1 - L.vertex.2 = p.1 - p.2) := fun L hp hq ↦
      ⟨fun h2 ↦ by
          rcases hp with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hq with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
            first | linarith | exact absurd (Prod.ext (by linarith) (by linarith)) hpq,
        fun h1 ↦ by
          rcases hp with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hq with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
            first | linarith | exact absurd (Prod.ext (by linarith) (by linarith)) hpq,
        fun hd ↦ by
          rcases hp with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hq with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
            first | linarith | exact absurd (Prod.ext (by linarith) (by linarith)) hpq⟩
    rcases hcoax with h2 | h1 | hd
    · exact Or.inl (by rw [(hcoord L₁ h₁p h₁q).1 h2, (hcoord L₂ h₂p h₂q).1 h2])
    · exact Or.inr (Or.inl (by rw [(hcoord L₁ h₁p h₁q).2.1 h1, (hcoord L₂ h₂p h₂q).2.1 h1]))
    · exact Or.inr (Or.inr (by rw [(hcoord L₁ h₁p h₁q).2.2 hd, (hcoord L₂ h₂p h₂q).2.2 hd]))
  · rcases existsUnique_tropicalLine_of_not_coaxial hcoax with ⟨_, _, huniq⟩
    rw [huniq L₁ ⟨h₁p, h₁q⟩, huniq L₂ ⟨h₂p, h₂q⟩]; exact coaxialPoints_refl _

/-- A tropical line `L` together with a finite set of points `pts` is stable if `2 ≤ pts.card`,
all points of `pts` lie on `L`, and either `L` is the unique tropical line containing `pts` or
`L.vertex ∈ pts`. -/
def IsStableTropicalLine (L : TropicalLine) (pts : Finset (ℝ × ℝ)) : Prop :=
  2 ≤ pts.card ∧ (∀ p ∈ pts, p ∈ L.points) ∧
    ((∀ L' : TropicalLine, (∀ p ∈ pts, p ∈ L'.points) → L' = L) ∨ L.vertex ∈ pts)

theorem isStableTropicalLine_def (L : TropicalLine) (pts : Finset (ℝ × ℝ)) :
    IsStableTropicalLine L pts =
      (2 ≤ pts.card ∧ (∀ p ∈ pts, p ∈ L.points) ∧
        ((∀ L' : TropicalLine, (∀ p ∈ pts, p ∈ L'.points) → L' = L) ∨ L.vertex ∈ pts)) := by rfl

@[simp]
theorem isStableTropicalLine_iff (L : TropicalLine) (pts : Finset (ℝ × ℝ)) :
    IsStableTropicalLine L pts ↔
      2 ≤ pts.card ∧ (∀ p ∈ pts, p ∈ L.points) ∧
        ((∀ L' : TropicalLine, (∀ p ∈ pts, p ∈ L'.points) → L' = L) ∨ L.vertex ∈ pts) := by rfl

/-- Any two non-coaxial points determine a unique stable tropical line. -/
theorem isStableTropicalLine_of_not_coaxial {p q : ℝ × ℝ} (h : ¬ CoaxialPoints p q) :
    ∃! L : TropicalLine, IsStableTropicalLine L {p, q} := by
  have hpq : p ≠ q := fun heq ↦ h (heq ▸ coaxialPoints_refl p)
  rcases existsUnique_tropicalLine_of_not_coaxial h with ⟨L, ⟨hp, hq⟩, huniq⟩
  refine ⟨L, ⟨by rw [Finset.card_pair hpq], fun r hr ↦ ?_, Or.inl fun L' hL' ↦
    huniq L' ⟨hL' p (by simp), hL' q (by simp)⟩⟩,
    fun L' hL' ↦ huniq L' ⟨hL'.2.1 p (by simp), hL'.2.1 q (by simp)⟩⟩
  rcases Finset.mem_insert.mp hr with rfl | hr'
  · exact hp
  · exact Finset.mem_singleton.mp hr' ▸ hq

/-- Any two distinct coaxial points admit a stable tropical line whose vertex is one of them. -/
theorem exists_stableTropicalLine_of_coaxial {p q : ℝ × ℝ} (hpq : p ≠ q)
    (h : CoaxialPoints p q) :
    ∃ L : TropicalLine, IsStableTropicalLine L {p, q} ∧ L.vertex ∈ ({p, q} : Finset (ℝ × ℝ)) := by
  have mkS : ∀ v : ℝ × ℝ, v ∈ ({p, q} : Finset _) →
      p ∈ (TropicalLine.mk v).points → q ∈ (TropicalLine.mk v).points →
      ∃ L : TropicalLine, IsStableTropicalLine L {p, q} ∧ L.vertex ∈ ({p, q} : Finset _) :=
    fun v hv hp hq ↦ ⟨⟨v⟩, ⟨by rw [Finset.card_pair hpq], fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hp
      · exact Finset.mem_singleton.mp hr' ▸ hq, Or.inr hv⟩, hv⟩
  rcases h with h2 | h1 | hd
  · rcases le_total p.1 q.1 with hle | hle
    · exact mkS q (by simp) (Or.inl ⟨hle, h2⟩) (TropicalLine.vertex_mem_points ⟨q⟩)
    · exact mkS p (by simp) (TropicalLine.vertex_mem_points ⟨p⟩) (Or.inl ⟨hle, h2.symm⟩)
  · rcases le_total p.2 q.2 with hle | hle
    · exact mkS q (by simp) (Or.inr (Or.inl ⟨h1, hle⟩)) (TropicalLine.vertex_mem_points ⟨q⟩)
    · exact mkS p (by simp) (TropicalLine.vertex_mem_points ⟨p⟩) (Or.inr (Or.inl ⟨h1.symm, hle⟩))
  · rcases le_total p.1 q.1 with hle | hle
    · exact mkS p (by simp) (TropicalLine.vertex_mem_points ⟨p⟩)
        (Or.inr (Or.inr ⟨hle, by linarith⟩))
    · exact mkS q (by simp) (Or.inr (Or.inr ⟨hle, by linarith⟩))
        (TropicalLine.vertex_mem_points ⟨q⟩)

end TropicalLines

section SemiringSemilinearAndCollineations

/-- A semiring semi-linear equivalence `V ≃ₛₗ[μ] V'` with respect to a semiring isomorphism
`μ : R ≃+* R'`. -/
abbrev SemiringSemilinearEquiv {R R' : Type*} [Semiring R] [Semiring R'] (μ : R ≃+* R')
    (V V' : Type*) [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R' V'] :=
  @LinearEquiv R R' _ _ μ.toRingHom μ.symm.toRingHom
    (RingHomInvPair.of_ringEquiv μ) (RingHomInvPair.of_ringEquiv_symm μ) V V' _ _ _ _

section SemiringCollineations

universe uR uR' uV uV'

variable {R : Type uR} {R' : Type uR'} {V : Type uV} {V' : Type uV'}
variable [Semiring R] [Semiring R']
variable [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R' V']

/-- A bijection `σ : Submodule R V ≃ Submodule R' V'` between associated projective spaces
(lattices of subsemimodules) is a semiring collineation if `V` and `V'` have equal rank
(`dim V = dim V'`) and `σ` preserves inclusion. -/
def IsSemiringCollineation (σ : Submodule R V ≃ Submodule R' V') : Prop :=
  Cardinal.lift.{uV', uV} (Module.rank R V) = Cardinal.lift.{uV, uV'} (Module.rank R' V') ∧
    ∀ U₁ U₂ : Submodule R V, U₁ ≤ U₂ → σ U₁ ≤ σ U₂

theorem isSemiringCollineation_def (σ : Submodule R V ≃ Submodule R' V') :
    IsSemiringCollineation σ =
      (Cardinal.lift.{uV', uV} (Module.rank R V) = Cardinal.lift.{uV, uV'} (Module.rank R' V') ∧
        ∀ U₁ U₂ : Submodule R V, U₁ ≤ U₂ → σ U₁ ≤ σ U₂) := by rfl

@[simp]
theorem isSemiringCollineation_iff (σ : Submodule R V ≃ Submodule R' V') :
    IsSemiringCollineation σ ↔
      Cardinal.lift.{uV', uV} (Module.rank R V) = Cardinal.lift.{uV, uV'} (Module.rank R' V') ∧
        ∀ U₁ U₂ : Submodule R V, U₁ ≤ U₂ → σ U₁ ≤ σ U₂ := by rfl

/-- Every semiring semi-linear equivalence induces an order isomorphism of subsemimodule
lattices. -/
def SemiringSemilinearEquiv.submoduleOrderIso {μ : R ≃+* R'}
    (e : SemiringSemilinearEquiv μ V V') : Submodule R V ≃o Submodule R' V' :=
  let _ : RingHomInvPair μ.toRingHom μ.symm.toRingHom := RingHomInvPair.of_ringEquiv μ
  let _ : RingHomInvPair μ.symm.toRingHom μ.toRingHom := RingHomInvPair.of_ringEquiv_symm μ
  let _ : RingHomSurjective μ.toRingHom := ⟨μ.surjective⟩
  let _ : RingHomSurjective μ.symm.toRingHom := ⟨μ.symm.surjective⟩
  { toFun := fun U ↦ U.map e.toLinearMap
    invFun := fun U' ↦ U'.map e.symm.toLinearMap
    left_inv := fun U ↦ Submodule.ext fun x ↦
      ⟨fun ⟨_, ⟨z, hz, rfl⟩, hyx⟩ ↦ by
        have hzx : z = x := (e.symm_apply_apply z).symm.trans hyx
        exact hzx ▸ hz,
        fun hx ↦ ⟨e.toLinearMap x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
    right_inv := fun U' ↦ Submodule.ext fun y ↦
      ⟨fun ⟨_, ⟨z, hz, rfl⟩, hxy⟩ ↦ by
        have hzy : z = y := (e.apply_symm_apply z).symm.trans hxy
        exact hzy ▸ hz,
        fun hy ↦ ⟨e.symm.toLinearMap y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    map_rel_iff' := fun {U₁ U₂} ↦
      ⟨fun h x hx ↦ let ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩; e.injective hyx ▸ hy,
        fun h ↦ Submodule.map_mono h⟩ }

/-- Every semiring semi-linear equivalence induces a semiring collineation on the associated
projective spaces of subsemimodules. -/
theorem SemiringSemilinearEquiv.isSemiringCollineation {μ : R ≃+* R'}
    (e : SemiringSemilinearEquiv μ V V') :
    IsSemiringCollineation e.submoduleOrderIso.toEquiv :=
  let _ : RingHomInvPair μ.toRingHom μ.symm.toRingHom := RingHomInvPair.of_ringEquiv μ
  let _ : RingHomInvPair μ.symm.toRingHom μ.toRingHom := RingHomInvPair.of_ringEquiv_symm μ
  ⟨lift_rank_eq_of_equiv_equiv μ e.toAddEquiv μ.bijective fun r m ↦ e.map_smulₛₗ r m,
    fun _ _ h ↦ e.submoduleOrderIso.monotone h⟩

end SemiringCollineations

end SemiringSemilinearAndCollineations

section SemifieldCollineationBridge

/-- Over semifields, every semiring semi-linear equivalence induces a projective collineation on
`SemifieldProjectivization`. -/
theorem SemiringSemilinearEquiv.semifieldProjectivization_isCollineation
    {K K' V V' : Type*} [Semifield K] [Semifield K']
    [AddCommMonoid V] [Module K V] [AddCommMonoid V'] [Module K' V']
    {μ : K ≃+* K'} (e : SemiringSemilinearEquiv μ V V') :
    SemifieldProjectivization.IsCollineation
      (@SemifieldProjectivization.semilinearMapEquiv K K' V V' _ _ _ _ _ _
        μ.toRingHom μ.symm.toRingHom (RingHomInvPair.of_ringEquiv μ)
        (RingHomInvPair.of_ringEquiv_symm μ) e) :=
  @SemifieldProjectivization.semilinearMapEquiv_isCollineation K K' V V' _ _ _ _ _ _
    μ.toRingHom μ.symm.toRingHom (RingHomInvPair.of_ringEquiv μ)
    (RingHomInvPair.of_ringEquiv_symm μ) e

end SemifieldCollineationBridge

end Papers.arxiv_2108_01918
