module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, Waldemar Hołubowski,
   Bogdana Oliynyk, "Ideals of general linear Lie algebras of infinite-dimensional vector
   spaces", arXiv:2112.02431v1, https://arxiv.org/abs/2112.02431v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.SimpleRing.Primitive
public import Mathlib.LinearAlgebra.Trace

/-!
# Canonical Trace and Commutator Span on Finite-Rank Endomorphisms

This module constructs the canonical trace functional on finite-rank endomorphisms of an arbitrary
vector space `V` over a field `F`, proves its invariance under enlarging the finite-dimensional
ambient invariant subspace, establishes cyclic invariance (`tr([I_{ℵ₀}, gl(V)]) = 0`), characterizes
its kernel as the span of finite-rank commutators over fields of arbitrary characteristic, and
deduces that the kernel has codimension `1` in the space of finite-rank endomorphisms whenever `V`
is nontrivial.

## Main declarations

* `Module.End.finiteRankSubmodule`, `Module.End.finiteRankSubmodule_def`,
  `Module.End.mem_finiteRankSubmodule_iff`,
  `Module.End.mem_finiteRankSubmodule_iff_mem_finiteRankIdeal`: the `F`-submodule carrier of
  `Module.End.finiteRankIdeal F V`.
* `Module.End.finiteRankTrace`, `Module.End.finiteRankTrace_def`,
  `Module.End.finiteRankTrace_eq_trace_restrict`, `Module.End.rankOne_mem_finiteRankSubmodule`,
  `Module.End.finiteRankTrace_rankOne`, `Module.End.finiteRankTrace_surjective`: the canonical
  trace functional on finite-rank endomorphisms, independence of the ambient finite-dimensional
  subspace containing the range, evaluation on rank-one operators, and surjectivity for nontrivial
  `V`.
* `Module.End.finiteRankTrace_comp_comm`, `Module.End.finiteRankTrace_lie_eq_zero`: cyclic
  invariance `tr(φ ∘ ψ) = tr(ψ ∘ φ)` and vanishing of the trace on commutators `[φ, ψ]` for
  finite-rank `φ` and arbitrary `ψ ∈ End_F(V)`.
* `Module.End.mem_span_commutators_of_trace_eq_zero`,
  `Module.End.finiteRankTrace_eq_zero_iff_mem_span_commutators`,
  `Module.End.span_commutators_finiteRank_top_eq_span_commutators_finiteRank`: traceless
  endomorphisms of finite-dimensional spaces (and of `finiteRankSubmodule F V`) are linear
  combinations of commutators, and `[I_{ℵ₀}, gl(V)] = [I_{ℵ₀}, I_{ℵ₀}]`.
* `Module.End.finiteRankQuotientKerTraceEquiv`,
  `Module.End.finiteRankQuotientKerTraceEquiv_def`,
  `Module.End.finiteRankQuotientKerTraceEquiv_apply_mk`,
  `Module.End.finiteRankQuotientKerTraceEquiv_symm_apply`,
  `Module.End.finrank_quotient_ker_finiteRankTrace`,
  `Module.End.rank_quotient_ker_finiteRankTrace`: codimension `1` of `ker (finiteRankTrace F V)`
  inside `finiteRankSubmodule F V` when `V` is nontrivial.

## Source correspondence

* `main.tex` (Section 1, Lemma 6, part `(2)`, lines 249–292):
  * Properties `(i)`–`(ii)` (lines 252–255) — `Module.End.finiteRankTrace`,
    `Module.End.finiteRankTrace_eq_trace_restrict`, `Module.End.finiteRankTrace_rankOne`,
    `Module.End.finiteRankTrace_surjective`.
  * Property `(iii)` (line 256) — `Module.End.mem_span_commutators_of_trace_eq_zero`,
    `Module.End.finiteRankTrace_eq_zero_iff_mem_span_commutators`.
  * Cyclic invariance `tr([I_{ℵ₀}, gl(V)]) = 0` and `[I_{ℵ₀}, gl(V)] = [I_{ℵ₀}, I_{ℵ₀}]`
    (lines 260–292) — `Module.End.finiteRankTrace_comp_comm`,
    `Module.End.finiteRankTrace_lie_eq_zero`,
    `Module.End.span_commutators_finiteRank_top_eq_span_commutators_finiteRank`.
  * Codimension `1` of `[I_{ℵ₀}, I_{ℵ₀}]` in `I_{ℵ₀}` (line 258) —
    `Module.End.finiteRankQuotientKerTraceEquiv`,
    `Module.End.finrank_quotient_ker_finiteRankTrace`,
    `Module.End.rank_quotient_ker_finiteRankTrace`.
-/

public section

namespace Papers.arxiv_2112_02431

namespace Module.End

section FiniteRankSubmodule

/-- The finite-rank endomorphisms of an `F`-vector space `V`, bundled as an `F`-submodule of
`Module.End F V` with the same underlying carrier as `Module.End.finiteRankIdeal F V`. -/
@[expose] def finiteRankSubmodule (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Submodule F (Module.End F V) where
  carrier := (Module.End.finiteRankIdeal F V : Set (Module.End F V))
  zero_mem' := (Module.End.finiteRankIdeal F V).zero_mem
  add_mem' ha hb := (Module.End.finiteRankIdeal F V).add_mem ha hb
  smul_mem' c f hf := by
    have hc : c • f = (c • (1 : Module.End F V)) * f := by rw [smul_mul_assoc, one_mul]
    rw [SetLike.mem_coe, hc]
    exact (Module.End.finiteRankIdeal F V).mul_mem_left (c • 1) f hf

/-- Definitional carrier expansion of `Module.End.finiteRankSubmodule`. -/
theorem finiteRankSubmodule_def (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    (finiteRankSubmodule F V : Set (Module.End F V)) =
      (Module.End.finiteRankIdeal F V : Set (Module.End F V)) :=
  rfl

/-- Membership criterion for `Module.End.finiteRankSubmodule`: `f` belongs to
`finiteRankSubmodule F V` if and only if `LinearMap.range f` is finite-dimensional over `F`. -/
@[simp, grind =]
theorem mem_finiteRankSubmodule_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {f : Module.End F V} :
    f ∈ finiteRankSubmodule F V ↔ Module.Finite F (LinearMap.range f) :=
  Module.End.mem_finiteRankIdeal_iff

/-- Membership in `Module.End.finiteRankSubmodule F V` is equivalent to membership in the
two-sided ideal `Module.End.finiteRankIdeal F V`. -/
theorem mem_finiteRankSubmodule_iff_mem_finiteRankIdeal {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {f : Module.End F V} :
    f ∈ finiteRankSubmodule F V ↔ f ∈ Module.End.finiteRankIdeal F V :=
  Iff.rfl

end FiniteRankSubmodule

section FiniteRankTrace

private lemma trace_restrict_eq_trace_restrict_range {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (φ : Module.End F V) {W : Submodule F V} [Module.Finite F W]
    (hW : LinearMap.range φ ≤ W) (hmaps : ∀ x ∈ W, φ x ∈ W) :
    LinearMap.trace F W (φ.restrict hmaps) =
      LinearMap.trace F (LinearMap.range φ)
        (φ.restrict (fun x _ ↦ LinearMap.mem_range_self φ x)) := by
  have hRfin : Module.Finite F (LinearMap.range φ) :=
    Module.Finite.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)
  let ι : LinearMap.range φ →ₗ[F] W := Submodule.inclusion hW
  let φ' : W →ₗ[F] LinearMap.range φ := φ.rangeRestrict.comp W.subtype
  have h1 : φ.restrict hmaps = ι.comp φ' := by
    ext x
    rfl
  have h2 : φ.restrict (fun x _ ↦ LinearMap.mem_range_self φ x) = φ'.comp ι := by
    ext x
    rfl
  rw [h1, h2]
  exact LinearMap.trace_comp_comm' φ' ι

/-- The canonical trace linear functional on finite-rank endomorphisms of an `F`-vector space `V`,
defined as the trace of the restriction of `φ` to its finite-dimensional range
`LinearMap.range φ.1`. -/
noncomputable def finiteRankTrace (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    finiteRankSubmodule F V →ₗ[F] F where
  toFun φ :=
    LinearMap.trace F (LinearMap.range φ.1)
      (φ.1.restrict (fun x _ ↦ LinearMap.mem_range_self φ.1 x))
  map_add' φ ψ := by
    have hφfin : Module.Finite F (LinearMap.range φ.1) := mem_finiteRankSubmodule_iff.mp φ.2
    have hψfin : Module.Finite F (LinearMap.range ψ.1) := mem_finiteRankSubmodule_iff.mp ψ.2
    let W : Submodule F V := LinearMap.range φ.1 ⊔ LinearMap.range ψ.1
    have hφW : LinearMap.range φ.1 ≤ W := le_sup_left
    have hψW : LinearMap.range ψ.1 ≤ W := le_sup_right
    have hsumW : LinearMap.range (φ.1 + ψ.1) ≤ W := LinearMap.range_add_le φ.1 ψ.1
    have hφm : ∀ x ∈ W, φ.1 x ∈ W := fun x _ ↦ hφW (LinearMap.mem_range_self φ.1 x)
    have hψm : ∀ x ∈ W, ψ.1 x ∈ W := fun x _ ↦ hψW (LinearMap.mem_range_self ψ.1 x)
    have hsm : ∀ x ∈ W, (φ.1 + ψ.1) x ∈ W := fun x _ ↦ hsumW (LinearMap.mem_range_self _ x)
    have hadd : (φ.1 + ψ.1).restrict hsm = φ.1.restrict hφm + ψ.1.restrict hψm := by
      ext x
      rfl
    change LinearMap.trace F (LinearMap.range (φ.1 + ψ.1))
        ((φ.1 + ψ.1).restrict (fun x _ ↦ LinearMap.mem_range_self (φ.1 + ψ.1) x)) =
      LinearMap.trace F (LinearMap.range φ.1)
        (φ.1.restrict (fun x _ ↦ LinearMap.mem_range_self φ.1 x)) +
      LinearMap.trace F (LinearMap.range ψ.1)
        (ψ.1.restrict (fun x _ ↦ LinearMap.mem_range_self ψ.1 x))
    rw [← trace_restrict_eq_trace_restrict_range (φ.1 + ψ.1) hsumW hsm, hadd, map_add,
      trace_restrict_eq_trace_restrict_range φ.1 hφW hφm,
      trace_restrict_eq_trace_restrict_range ψ.1 hψW hψm]
  map_smul' c φ := by
    have hφfin : Module.Finite F (LinearMap.range φ.1) := mem_finiteRankSubmodule_iff.mp φ.2
    let W : Submodule F V := LinearMap.range φ.1
    have hcW : LinearMap.range (c • φ.1) ≤ W := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem W c (LinearMap.mem_range_self φ.1 x)
    have hcm : ∀ x ∈ W, (c • φ.1) x ∈ W := fun x _ ↦ hcW (LinearMap.mem_range_self _ x)
    have hφm : ∀ x ∈ W, φ.1 x ∈ W := fun x _ ↦ LinearMap.mem_range_self φ.1 x
    have hsmul : (c • φ.1).restrict hcm = c • φ.1.restrict hφm := by
      ext x
      rfl
    change LinearMap.trace F (LinearMap.range (c • φ.1))
        ((c • φ.1).restrict (fun x _ ↦ LinearMap.mem_range_self (c • φ.1) x)) =
      c • LinearMap.trace F (LinearMap.range φ.1)
        (φ.1.restrict (fun x _ ↦ LinearMap.mem_range_self φ.1 x))
    rw [← trace_restrict_eq_trace_restrict_range (c • φ.1) hcW hcm, hsmul, map_smul]

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Definitional expansion of `Module.End.finiteRankTrace`. -/
theorem finiteRankTrace_def (φ : finiteRankSubmodule F V) :
    finiteRankTrace F V φ =
      LinearMap.trace F (LinearMap.range φ.1)
        (φ.1.restrict (fun x _ ↦ LinearMap.mem_range_self φ.1 x)) := by
  rfl

/-- Independence of the ambient finite-dimensional subspace: for any finite-dimensional subspace
`W` of `V` containing `LinearMap.range φ.1`, `finiteRankTrace F V φ` equals the trace of the
restriction of `φ.1` to `W`. -/
theorem finiteRankTrace_eq_trace_restrict {φ : finiteRankSubmodule F V} {W : Submodule F V}
    [Module.Finite F W] (hW : LinearMap.range φ.1 ≤ W) (hmaps : ∀ x ∈ W, φ.1 x ∈ W) :
    finiteRankTrace F V φ = LinearMap.trace F W (φ.1.restrict hmaps) :=
  (trace_restrict_eq_trace_restrict_range φ.1 hW hmaps).symm

/-- Every rank-at-most-one endomorphism `v ↦ f v • w` lies in `Module.End.finiteRankSubmodule F V`.
-/
theorem rankOne_mem_finiteRankSubmodule (f : V →ₗ[F] F) (w : V) :
    (LinearMap.toSpanSingleton F V w).comp f ∈ finiteRankSubmodule F V := by
  rw [mem_finiteRankSubmodule_iff]
  have hle : LinearMap.range ((LinearMap.toSpanSingleton F V w).comp f) ≤ F ∙ w :=
    (LinearMap.range_comp_le_range f (LinearMap.toSpanSingleton F V w)).trans
      (by rw [LinearMap.span_singleton_eq_range])
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- The canonical trace of the rank-at-most-one endomorphism `v ↦ f v • w` equals `f w`. -/
@[simp, grind =]
theorem finiteRankTrace_rankOne (f : V →ₗ[F] F) (w : V) :
    finiteRankTrace F V
      ⟨(LinearMap.toSpanSingleton F V w).comp f, rankOne_mem_finiteRankSubmodule f w⟩ = f w := by
  let W : Submodule F V := F ∙ w
  let φ : Module.End F V := (LinearMap.toSpanSingleton F V w).comp f
  have hW : LinearMap.range φ ≤ W :=
    (LinearMap.range_comp_le_range f (LinearMap.toSpanSingleton F V w)).trans
      (le_of_eq (LinearMap.span_singleton_eq_range F V w).symm)
  have hmaps : ∀ x ∈ W, φ x ∈ W := fun x _ ↦ hW (LinearMap.mem_range_self φ x)
  rw [finiteRankTrace_eq_trace_restrict hW hmaps]
  have hrest : φ.restrict hmaps =
      (f.comp W.subtype).smulRight ⟨w, Submodule.mem_span_singleton_self w⟩ := by
    ext x
    rfl
  rw [hrest, LinearMap.trace_smulRight]
  rfl

/-- For any nontrivial `F`-vector space `V`, `Module.End.finiteRankTrace F V` is surjective onto
`F`. -/
theorem finiteRankTrace_surjective [Nontrivial V] :
    Function.Surjective (finiteRankTrace F V) := by
  intro c
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv_bot : v ∉ (⊥ : Submodule F V) := by simp [hv]
  obtain ⟨f, _, hfv⟩ :=
    LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule F V) →ₗ[F] F) hv_bot c
  refine ⟨⟨(LinearMap.toSpanSingleton F V v).comp f, rankOne_mem_finiteRankSubmodule f v⟩, ?_⟩
  rw [finiteRankTrace_rankOne, hfv]

/-- Cyclic invariance of the finite-rank trace: for every finite-rank endomorphism `φ` and every
endomorphism `ψ : Module.End F V`, `tr(φ * ψ) = tr(ψ * φ)`. -/
theorem finiteRankTrace_comp_comm (φ : finiteRankSubmodule F V) (ψ : Module.End F V) :
    finiteRankTrace F V ⟨φ.1 * ψ, (Module.End.finiteRankIdeal F V).mul_mem_right φ.1 ψ φ.2⟩ =
      finiteRankTrace F V ⟨ψ * φ.1, (Module.End.finiteRankIdeal F V).mul_mem_left ψ φ.1 φ.2⟩ := by
  let R : Submodule F V := LinearMap.range φ.1
  have hR : Module.Finite F R := mem_finiteRankSubmodule_iff.mp φ.2
  let S : Submodule F V := R.map ψ
  have hle₁ : LinearMap.range (φ.1 * ψ) ≤ R := LinearMap.range_comp_le_range ψ φ.1
  have hle₂ : LinearMap.range (ψ * φ.1) ≤ S := le_of_eq (LinearMap.range_comp φ.1 ψ)
  have hm₁ : ∀ x ∈ R, (φ.1 * ψ) x ∈ R := fun x _ ↦ hle₁ (LinearMap.mem_range_self _ x)
  have hm₂ : ∀ x ∈ S, (ψ * φ.1) x ∈ S := fun x _ ↦ hle₂ (LinearMap.mem_range_self _ x)
  rw [finiteRankTrace_eq_trace_restrict hle₁ hm₁, finiteRankTrace_eq_trace_restrict hle₂ hm₂]
  let g : R →ₗ[F] S := (ψ.comp R.subtype).codRestrict S fun x ↦ Submodule.mem_map_of_mem x.2
  let f : S →ₗ[F] R := φ.1.rangeRestrict.comp S.subtype
  have h1 : (φ.1 * ψ).restrict hm₁ = f.comp g := by
    ext x
    rfl
  have h2 : (ψ * φ.1).restrict hm₂ = g.comp f := by
    ext x
    rfl
  rw [h1, h2]
  exact LinearMap.trace_comp_comm' g f

/-- The finite-rank trace vanishes on every Lie bracket `⁅φ.1, ψ⁆` of a finite-rank endomorphism
`φ` with an arbitrary endomorphism `ψ : Module.End F V`. -/
theorem finiteRankTrace_lie_eq_zero (φ : finiteRankSubmodule F V) (ψ : Module.End F V) :
    finiteRankTrace F V
      ⟨⁅φ.1, ψ⁆, (Module.End.finiteRankIdeal F V).sub_mem
        ((Module.End.finiteRankIdeal F V).mul_mem_right φ.1 ψ φ.2)
        ((Module.End.finiteRankIdeal F V).mul_mem_left ψ φ.1 φ.2)⟩ = 0 := by
  have heq :
      (⟨⁅φ.1, ψ⁆, (Module.End.finiteRankIdeal F V).sub_mem
        ((Module.End.finiteRankIdeal F V).mul_mem_right φ.1 ψ φ.2)
        ((Module.End.finiteRankIdeal F V).mul_mem_left ψ φ.1 φ.2)⟩ : finiteRankSubmodule F V) =
      ⟨φ.1 * ψ, (Module.End.finiteRankIdeal F V).mul_mem_right φ.1 ψ φ.2⟩ -
      ⟨ψ * φ.1, (Module.End.finiteRankIdeal F V).mul_mem_left ψ φ.1 φ.2⟩ :=
    Subtype.ext (Ring.lie_def φ.1 ψ)
  rw [heq, map_sub, finiteRankTrace_comp_comm φ ψ, sub_self]

end FiniteRankTrace

section CommutatorSpan

variable {F : Type*} [Field F]

/-- Over any field `F` (of arbitrary characteristic), every traceless endomorphism `T` of a
finite-dimensional `F`-vector space `W` lies in the `F`-linear span of commutators `⁅A, B⁆` of
endomorphisms of `W`. -/
theorem mem_span_commutators_of_trace_eq_zero {W : Type*} [AddCommGroup W] [Module F W]
    [Module.Finite F W] {T : Module.End F W} (hT : LinearMap.trace F W T = 0) :
    T ∈ Submodule.span F {z : Module.End F W | ∃ A B : Module.End F W, ⁅A, B⁆ = z} := by
  classical
  let S : Submodule F (Module.End F W) :=
    Submodule.span F {z : Module.End F W | ∃ A B : Module.End F W, ⁅A, B⁆ = z}
  let b := Module.Free.chooseBasis F W
  let ι := Module.Free.ChooseBasisIndex F W
  let e : Matrix ι ι F ≃ₐ[F] Module.End F W := Matrix.toLinAlgEquiv b
  let M : Matrix ι ι F := e.symm T
  have hTe : e M = T := e.apply_symm_apply T
  have hMtr : M.trace = 0 := by
    have htr : LinearMap.trace F W (Matrix.toLin b b M) = M.trace := Matrix.trace_toLin_eq M b
    change LinearMap.trace F W (e M) = M.trace at htr
    rw [hTe, hT] at htr
    exact htr.symm
  have hlie_mem : ∀ A B : Matrix ι ι F, e ⁅A, B⁆ ∈ S := fun A B ↦ by
    have he_lie : e ⁅A, B⁆ = ⁅e A, e B⁆ := by
      simp only [Ring.lie_def, map_sub, map_mul]
    rw [he_lie]
    exact Submodule.subset_span ⟨e A, e B, rfl⟩
  rcases isEmpty_or_nonempty ι with hempty | ⟨⟨i₀⟩⟩
  · have hM0 : M = 0 := Subsingleton.elim M 0
    rw [← hTe, hM0, map_zero]
    exact Submodule.zero_mem S
  · have hoff : ∀ (i j : ι), j ≠ i →
        Matrix.single i j (1 : F) = ⁅Matrix.single i i (1 : F), Matrix.single i j (1 : F)⁆ :=
      fun i j hji ↦ by
        rw [Ring.lie_def, Matrix.single_mul_single_same, one_mul,
          Matrix.single_mul_single_of_ne _ _ _ _ hji, sub_zero]
    have hdiag : ∀ i : ι,
        Matrix.single i i (1 : F) - Matrix.single i₀ i₀ (1 : F) =
          ⁅Matrix.single i i₀ (1 : F), Matrix.single i₀ i (1 : F)⁆ := fun i ↦ by
      rw [Ring.lie_def, Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul]
    have hM_decomp :
        M = (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
              M i j • ⁅Matrix.single i i (1 : F), Matrix.single i j (1 : F)⁆) +
            (∑ i : ι, M i i • ⁅Matrix.single i i₀ (1 : F), Matrix.single i₀ i (1 : F)⁆) := by
      ext a c
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 :
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            M i j * (⁅Matrix.single i i (1 : F), Matrix.single i j (1 : F)⁆) a c =
          if c ≠ a then M a c else 0 := by
        calc
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
              M i j * (⁅Matrix.single i i (1 : F), Matrix.single i j (1 : F)⁆) a c
            = ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
                M i j * Matrix.single i j (1 : F) a c := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
              rw [← hoff i j (Finset.ne_of_mem_erase hj)]
          _ = ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
                if i = a ∧ j = c then M i j else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              simp [Matrix.single]
          _ = ∑ j ∈ Finset.univ.erase a, if j = c then M a j else 0 := by
              rw [Finset.sum_eq_single a]
              · refine Finset.sum_congr rfl fun j _ ↦ by simp
              · intro i _ hia
                refine Finset.sum_eq_zero fun j _ ↦ by simp [hia]
              · intro ha
                exact absurd (Finset.mem_univ a) ha
          _ = if c ≠ a then M a c else 0 := by
              by_cases hca : c ≠ a
              · rw [ite_eq_left hca, Finset.sum_eq_single c]
                · simp
                · intro j _ hjc
                  simp [hjc]
                · intro hc
                  exact absurd (Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩) hc
              · push Not at hca
                subst hca
                simp only [ne_eq, not_true_eq_false, ↓reduceIte]
                refine Finset.sum_eq_zero fun j hj ↦ ?_
                simp [Finset.ne_of_mem_erase hj]
      have h2 :
          ∑ i : ι, M i i * (⁅Matrix.single i i₀ (1 : F), Matrix.single i₀ i (1 : F)⁆) a c =
          if c = a then M a a else 0 := by
        have htr_sum : ∑ i : ι, M i i = 0 := hMtr
        calc
          ∑ i : ι, M i i * (⁅Matrix.single i i₀ (1 : F), Matrix.single i₀ i (1 : F)⁆) a c
            = ∑ i : ι, M i i * (Matrix.single i i (1 : F) a c -
                Matrix.single i₀ i₀ (1 : F) a c) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← hdiag i, Matrix.sub_apply]
          _ = (∑ i : ι, M i i * Matrix.single i i (1 : F) a c) -
              (∑ i : ι, M i i) * Matrix.single i₀ i₀ (1 : F) a c := by
              simp_rw [mul_sub]
              rw [Finset.sum_sub_distrib, Finset.sum_mul]
          _ = ∑ i : ι, M i i * Matrix.single i i (1 : F) a c := by
              rw [htr_sum, zero_mul, sub_zero]
          _ = if c = a then M a a else 0 := by
              rw [Finset.sum_eq_single a]
              · by_cases hca : c = a
                · subst hca; simp [Matrix.single]
                · simp [Matrix.single, Ne.symm hca, hca]
              · intro i _ hia
                simp [Matrix.single, hia]
              · intro ha
                exact absurd (Finset.mem_univ a) ha
      rw [h1, h2]
      by_cases hca : c = a
      · subst hca; simp
      · simp [hca]
    rw [← hTe, hM_decomp, map_add]
    refine Submodule.add_mem S ?_ ?_
    · rw [map_sum]
      refine Submodule.sum_mem S fun i _ ↦ ?_
      rw [map_sum]
      refine Submodule.sum_mem S fun j _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem S (M i j) (hlie_mem _ _)
    · rw [map_sum]
      refine Submodule.sum_mem S fun i _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem S (M i i) (hlie_mem _ _)

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- A finite-rank endomorphism `φ` has zero canonical trace if and only if `φ.1` lies in the
`F`-linear span of commutators `⁅a, b⁆` with `a, b ∈ Module.End.finiteRankIdeal F V`. -/
theorem finiteRankTrace_eq_zero_iff_mem_span_commutators (φ : finiteRankSubmodule F V) :
    finiteRankTrace F V φ = 0 ↔
      φ.1 ∈ Submodule.span F
        {z : Module.End F V |
          ∃ a ∈ Module.End.finiteRankIdeal F V,
          ∃ b ∈ Module.End.finiteRankIdeal F V, ⁅a, b⁆ = z} := by
  let S : Submodule F (Module.End F V) :=
    Submodule.span F
      {z : Module.End F V |
        ∃ a ∈ Module.End.finiteRankIdeal F V,
        ∃ b ∈ Module.End.finiteRankIdeal F V, ⁅a, b⁆ = z}
  refine ⟨fun hφ ↦ ?_, fun hmem ↦ ?_⟩
  · let W : Submodule F V := LinearMap.range φ.1
    have hWfin : Module.Finite F W := mem_finiteRankSubmodule_iff.mp φ.2
    obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
    let q : V →ₗ[F] W := W.projectionOnto U hWU
    let ι : W →ₗ[F] V := W.subtype
    let P : Module.End F V := ι.comp q
    have hqι : q.comp ι = LinearMap.id := Submodule.projectionOnto_comp_subtype hWU
    have hPP : P * P = P := by
      ext v
      change ι (q (ι (q v))) = ι (q v)
      have hqv := LinearMap.congr_fun hqι (q v)
      exact congrArg ι hqv
    have hPφ : P * φ.1 = φ.1 := by
      ext v
      change ι (q (ι ⟨φ.1 v, LinearMap.mem_range_self φ.1 v⟩)) = φ.1 v
      have hqv := LinearMap.congr_fun hqι ⟨φ.1 v, LinearMap.mem_range_self φ.1 v⟩
      exact congrArg ι hqv
    have hP_mem : P ∈ Module.End.finiteRankIdeal F V := by
      rw [Module.End.mem_finiteRankIdeal_iff]
      have hle : LinearMap.range P ≤ W :=
        (LinearMap.range_comp_le_range q ι).trans (le_of_eq (Submodule.range_subtype W))
      exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    let extMap : Module.End F W →ₗ[F] Module.End F V :=
      { toFun := fun A ↦ ι.comp (A.comp q)
        map_add' := fun A B ↦ by ext v; simp
        map_smul' := fun c A ↦ by ext v; simp }
    have hext_mem : ∀ A : Module.End F W, extMap A ∈ Module.End.finiteRankIdeal F V := fun A ↦ by
      rw [Module.End.mem_finiteRankIdeal_iff]
      have hle : LinearMap.range (extMap A) ≤ W :=
        (LinearMap.range_comp_le_range (A.comp q) ι).trans (le_of_eq (Submodule.range_subtype W))
      exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    have hext_mul : ∀ A B : Module.End F W, extMap (A * B) = extMap A * extMap B := fun A B ↦ by
      ext v
      change ι (A (B (q v))) = ι (A (q (ι (B (q v)))))
      have hqv := LinearMap.congr_fun hqι (B (q v))
      exact congrArg (fun x ↦ ι (A x)) hqv.symm
    have hext_lie : ∀ A B : Module.End F W, extMap ⁅A, B⁆ = ⁅extMap A, extMap B⁆ := fun A B ↦ by
      simp only [Ring.lie_def, map_sub, hext_mul]
    have hmaps : ∀ x ∈ W, φ.1 x ∈ W := fun x _ ↦ LinearMap.mem_range_self φ.1 x
    have hT_tr : LinearMap.trace F W (φ.1.restrict hmaps) = 0 := by
      rw [← finiteRankTrace_def φ]
      exact hφ
    have hT_mem : φ.1.restrict hmaps ∈
        Submodule.span F {z : Module.End F W | ∃ A B : Module.End F W, ⁅A, B⁆ = z} :=
      mem_span_commutators_of_trace_eq_zero hT_tr
    have hφ₁_mem : φ.1 * P ∈ S := by
      have heq₁ : extMap (φ.1.restrict hmaps) = φ.1 * P := by
        ext v
        rfl
      rw [← heq₁]
      have hmap_le :
          Submodule.map extMap
            (Submodule.span F {z : Module.End F W | ∃ A B : Module.End F W, ⁅A, B⁆ = z}) ≤ S := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨z, ⟨A, B, rfl⟩, rfl⟩
        rw [hext_lie]
        exact Submodule.subset_span ⟨extMap A, hext_mem A, extMap B, hext_mem B, rfl⟩
      exact hmap_le (Submodule.mem_map_of_mem hT_mem)
    let φ₂ : Module.End F V := φ.1 - φ.1 * P
    have hφ₂_mem_ideal : φ₂ ∈ Module.End.finiteRankIdeal F V :=
      (Module.End.finiteRankIdeal F V).sub_mem φ.2
        ((Module.End.finiteRankIdeal F V).mul_mem_right φ.1 P φ.2)
    have hφ₂_lie : ⁅P, φ₂⁆ = φ₂ := by
      dsimp only [φ₂]
      rw [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, hPφ, mul_assoc φ.1 P P, hPP, sub_self,
        sub_zero]
    have hφ₂_mem : φ₂ ∈ S := Submodule.subset_span ⟨P, hP_mem, φ₂, hφ₂_mem_ideal, hφ₂_lie⟩
    have hsplit : φ.1 = φ.1 * P + φ₂ := (add_sub_cancel (φ.1 * P) φ.1).symm
    rw [hsplit]
    exact Submodule.add_mem S hφ₁_mem hφ₂_mem
  · let K : Submodule F (Module.End F V) :=
      (LinearMap.ker (finiteRankTrace F V)).map (finiteRankSubmodule F V).subtype
    have hSK : S ≤ K := by
      rw [Submodule.span_le]
      rintro z ⟨a, ha, b, _, rfl⟩
      have hab : ⁅a, b⁆ ∈ finiteRankSubmodule F V :=
        (Module.End.finiteRankIdeal F V).sub_mem
          ((Module.End.finiteRankIdeal F V).mul_mem_right a b ha)
          ((Module.End.finiteRankIdeal F V).mul_mem_left b a ha)
      refine ⟨⟨⁅a, b⁆, hab⟩, finiteRankTrace_lie_eq_zero ⟨a, ha⟩ b, rfl⟩
    obtain ⟨ψ, hψ_ker, hψ_eq⟩ := hSK hmem
    have hφψ : φ = ψ := Subtype.ext hψ_eq.symm
    rw [hφψ]
    exact LinearMap.mem_ker.mp hψ_ker

/-- The `F`-linear span of commutators `[I_{ℵ₀}, gl(V)]` coincides with the `F`-linear span of
commutators `[I_{ℵ₀}, I_{ℵ₀}]`. -/
theorem span_commutators_finiteRank_top_eq_span_commutators_finiteRank :
    Submodule.span F
        {z : Module.End F V |
          ∃ a ∈ Module.End.finiteRankIdeal F V, ∃ b : Module.End F V, ⁅a, b⁆ = z} =
      Submodule.span F
        {z : Module.End F V |
          ∃ a ∈ Module.End.finiteRankIdeal F V,
          ∃ b ∈ Module.End.finiteRankIdeal F V, ⁅a, b⁆ = z} := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro z ⟨a, ha, b, rfl⟩
    have hab : ⁅a, b⁆ ∈ finiteRankSubmodule F V :=
      (Module.End.finiteRankIdeal F V).sub_mem
        ((Module.End.finiteRankIdeal F V).mul_mem_right a b ha)
        ((Module.End.finiteRankIdeal F V).mul_mem_left b a ha)
    exact (finiteRankTrace_eq_zero_iff_mem_span_commutators ⟨⁅a, b⁆, hab⟩).mp
      (finiteRankTrace_lie_eq_zero ⟨a, ha⟩ b)
  · refine Submodule.span_mono ?_
    rintro z ⟨a, ha, b, _, rfl⟩
    exact ⟨a, ha, b, rfl⟩

end CommutatorSpan

section CodimensionOne

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- For a nontrivial `F`-vector space `V`, the quotient of `Module.End.finiteRankSubmodule F V`
by `LinearMap.ker (Module.End.finiteRankTrace F V)` is linearly equivalent to `F`. -/
noncomputable def finiteRankQuotientKerTraceEquiv [Nontrivial V] :
    (finiteRankSubmodule F V ⧸ LinearMap.ker (finiteRankTrace F V)) ≃ₗ[F] F :=
  LinearMap.quotKerEquivOfSurjective (finiteRankTrace F V) finiteRankTrace_surjective

/-- Definitional expansion of `Module.End.finiteRankQuotientKerTraceEquiv`. -/
theorem finiteRankQuotientKerTraceEquiv_def [Nontrivial V] :
    (finiteRankQuotientKerTraceEquiv (F := F) (V := V)) =
      LinearMap.quotKerEquivOfSurjective (finiteRankTrace F V) finiteRankTrace_surjective := by
  rfl

/-- Evaluation of `Module.End.finiteRankQuotientKerTraceEquiv` on a quotient coset. -/
@[simp, grind =]
theorem finiteRankQuotientKerTraceEquiv_apply_mk [Nontrivial V] (φ : finiteRankSubmodule F V) :
    finiteRankQuotientKerTraceEquiv (Submodule.Quotient.mk φ) = finiteRankTrace F V φ := by
  rfl

/-- The inverse of `Module.End.finiteRankQuotientKerTraceEquiv` sends `finiteRankTrace F V φ` to
the quotient coset of `φ`. -/
@[simp, grind =]
theorem finiteRankQuotientKerTraceEquiv_symm_apply [Nontrivial V] (φ : finiteRankSubmodule F V) :
    finiteRankQuotientKerTraceEquiv.symm (finiteRankTrace F V φ) = Submodule.Quotient.mk φ := by
  rw [LinearEquiv.symm_apply_eq, finiteRankQuotientKerTraceEquiv_apply_mk]

/-- For a nontrivial `F`-vector space `V`, `LinearMap.ker (Module.End.finiteRankTrace F V)` has
finite codimension `1` in `Module.End.finiteRankSubmodule F V`. -/
theorem finrank_quotient_ker_finiteRankTrace [Nontrivial V] :
    Module.finrank F (finiteRankSubmodule F V ⧸ LinearMap.ker (finiteRankTrace F V)) = 1 :=
  (finiteRankQuotientKerTraceEquiv (F := F) (V := V)).finrank_eq.trans (Module.finrank_self F)

/-- For a nontrivial `F`-vector space `V`, `LinearMap.ker (Module.End.finiteRankTrace F V)` has
cardinal codimension `1` in `Module.End.finiteRankSubmodule F V`. -/
theorem rank_quotient_ker_finiteRankTrace [Nontrivial V] :
    Module.rank F (finiteRankSubmodule F V ⧸ LinearMap.ker (finiteRankTrace F V)) = 1 := by
  have h := (finiteRankQuotientKerTraceEquiv (F := F) (V := V)).lift_rank_eq
  rw [Module.rank_self, Cardinal.lift_one] at h
  exact Cardinal.lift_inj.mp (h.trans Cardinal.lift_one.symm)

end CodimensionOne

end Module.End

end Papers.arxiv_2112_02431
