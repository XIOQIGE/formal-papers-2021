module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2102_06898.ConeCharacterization
public import Papers.arxiv_2102_06898.EfficientEmbedding
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
public import Papers.arxiv_2102_06898.PositiveCone

/-!
# Strict Multi-Representations and Dimension Dichotomy

This module formalizes all results on strict mixture-preserving multi-representations (`SMR`) in
McCarthy, Mikkola, and Thomas (`arXiv:2102.06898v1`, Section 5.1 and Appendix C.6):
1. `hasStrictMultiRep_iff_hasMultiRep_and_exists_strictlyIncreasing`: `SMR` holds if and only if
   `MR` holds and there exists a strictly increasing mixture-preserving function `M → ℝ`
   (Proposition `\ref{p:strict1}`).
2. `exists_subset_isMultiRep_card_le`: every mixture-preserving multi-representation `U` contains
   a sub-representation `U' ⊆ U` of cardinality at most `max ℵ₀ (mixDim M)` (Lemma `\ref{l:card}`).
3. `noStrictPreorder`, `noStrict_isMultiRep`, `not_exists_strictMono_noStrict`: when
   `ℵ₀ < mixDim M`, explicit construction via an ordinal-indexed basis of `V` showing `MR`
   without any strictly increasing function `M → ℝ` (Example `\ref{ex:no strict}`).
4. `hasMultiRep_imp_hasStrictMultiRep_of_countable_mixDim` and
   `exists_hasMultiRep_not_hasStrictMultiRep_of_uncountable_mixDim`: sharp countable vs.
   uncountable dimension dichotomy for `MR → SMR` (Proposition `\ref{p:strict2}` (i)–(ii)).

## Main declarations

* `hasStrictMultiRep_iff_hasMultiRep_and_exists_strictlyIncreasing`: Proposition `\ref{p:strict1}`.
* `exists_subset_isMultiRep_card_le`: Lemma `\ref{l:card}`.
* `noStrictRepFunc`, `noStrictMultiRepSet`, `noStrictPreorder`, `noStrict_isMixturePreorder`,
  `noStrict_hasMultiRep`, `not_exists_strictMono_noStrict`: Example `\ref{ex:no strict}`.
* `hasMultiRep_imp_hasStrictMultiRep_of_countable_mixDim`: Proposition `\ref{p:strict2}` (i).
* `exists_hasMultiRep_not_hasStrictMultiRep_of_uncountable_mixDim`:
  Proposition `\ref{p:strict2}` (ii).

## Source correspondence

* `main.tex`:
  * Section 5.1 (lines 2030–2131): `SMR`, Proposition `\ref{p:strict1}`, Proposition
    `\ref{p:strict2}`, Lemma `\ref{l:card}`, Example `\ref{ex:no strict}`.
  * Appendix C.6 (lines 3379–3469): Proofs of Proposition `\ref{p:strict1}`, Lemma `\ref{l:card}`,
    and Proposition `\ref{p:strict2}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set

universe u

section PropositionStrict1

/-- Proposition `\ref{p:strict1}`: a preordered mixture space `(M, ≤)` satisfies `SMR` if and only
if it satisfies `MR` and there exists a strictly increasing mixture-preserving function `M → ℝ`. -/
theorem hasStrictMultiRep_iff_hasMultiRep_and_exists_strictlyIncreasing
    {M : Type*} [MixtureSpace M] [Preorder M] :
    HasStrictMultiRep M ↔
      HasMultiRep M ∧ ∃ u : MixtureHom M ℝ, IsStrictlyIncreasing (M := M) u := by
  constructor
  · rintro ⟨U, hUrep, hUstrict⟩
    obtain ⟨u, hu⟩ := hUrep.1
    exact ⟨⟨U, hUrep⟩, u, hUstrict u hu⟩
  · rintro ⟨⟨U, hU⟩, u', hu'⟩
    let U' : Set (MixtureHom M ℝ) :=
      {v : MixtureHom M ℝ | ∃ n : ℕ, ∃ u ∈ U, v = u' + (n : ℝ) • u}
    obtain ⟨u₀, hu₀⟩ := hU.1
    have hU'_ne : U'.Nonempty := ⟨u' + ((0 : ℕ) : ℝ) • u₀, 0, u₀, hu₀, rfl⟩
    have hU'_rep : IsMultiRep M U' := by
      refine ⟨hU'_ne, fun x y ↦ ?_⟩
      constructor
      · intro hxy v hv
        rcases hv with ⟨n, u, hu, rfl⟩
        have hu'xy : u' y ≤ u' x := hu'.1 hxy
        have huxy : u y ≤ u x := (hU.2 x y).mp hxy u hu
        change u' y + (n : ℝ) * u y ≤ u' x + (n : ℝ) * u x
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      · intro hv
        refine (hU.2 x y).mpr fun u hu ↦ ?_
        by_contra! hlt
        obtain ⟨n, hn⟩ := exists_nat_gt ((u' x - u' y) / (u y - u x))
        have hmem : u' + (n : ℝ) • u ∈ U' := ⟨n, u, hu, rfl⟩
        have hle := hv (u' + (n : ℝ) • u) hmem
        change u' y + (n : ℝ) * u y ≤ u' x + (n : ℝ) * u x at hle
        have hdiff : 0 < u y - u x := sub_pos.mpr hlt
        have hn' : (u' x - u' y) / (u y - u x) < (n : ℝ) := hn
        have hmul : u' x - u' y < (n : ℝ) * (u y - u x) := (div_lt_iff₀ hdiff).mp hn'
        linarith
    refine ⟨U', hU'_rep, fun v hv ↦ ?_⟩
    rcases hv with ⟨n, u, hu, rfl⟩
    refine ⟨fun x y hxy ↦ (hU'_rep.2 y x).mp hxy _ ⟨n, u, hu, rfl⟩, fun x y hxy ↦ ?_⟩
    have hu'lt : u' x < u' y := hu'.2 hxy
    have hule : u x ≤ u y := (hU.2 y x).mp (le_of_lt hxy) u hu
    change u' x + (n : ℝ) * u x < u' y + (n : ℝ) * u y
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

end PropositionStrict1

section LemmaCard

private theorem isMixturePreorder_of_isMultiRep
    {M : Type*} [MixtureSpace M] [Preorder M] {U : Set (MixtureHom M ℝ)}
    (hU : IsMultiRep M U) :
    IsMixturePreorder M where
  mix_le_mix_iff x y z α h0 _ := by
    rw [hU.2, hU.2]
    refine forall₂_congr fun u _ ↦ ?_
    rw [u.map_mix, u.map_mix, MixtureSpace.module_mix_eq, MixtureSpace.module_mix_eq]
    simp only [smul_eq_mul]
    have hα : (0 : ℝ) < α := h0
    constructor <;> intro h <;> nlinarith

private theorem exists_countable_subcover_on_finiteSubmodule
    {M V : Type u} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]
    (e : EfficientEmbedding M V) (U : Set (MixtureHom M ℝ))
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] :
    ∃ U₀ : Set (MixtureHom M ℝ), U₀ ⊆ U ∧ U₀.Countable ∧
      ∀ w ∈ W, (∃ u ∈ U, e.affineExtend u w < e.affineExtend u 0) →
        ∃ u ∈ U₀, e.affineExtend u w < e.affineExtend u 0 := by
  let n : ℕ := Module.finrank ℝ W
  let b : Module.Basis (Fin n) ℝ W := Module.finBasis ℝ W
  let φ : W → (Fin n → ℝ) := fun w ↦ b.equivFun w
  let tW : TopologicalSpace W := TopologicalSpace.induced φ inferInstance
  have htW_sc : @SecondCountableTopology W tW := by
    let hInd : @Topology.IsInducing W (Fin n → ℝ) tW inferInstance φ := ⟨rfl⟩
    exact hInd.secondCountableTopology
  let A : ↑U → Set W := fun u ↦ {w : W | e.affineExtend u.1 w.1 < e.affineExtend u.1 0}
  have hA_open : ∀ u : ↑U, @IsOpen W tW (A u) := by
    intro u
    let L : W →ₗ[ℝ] ℝ := (e.linearExtend u.1).comp W.subtype
    have hset : A u = L ⁻¹' Set.Iio (0 : ℝ) := by
      ext w
      have hsub : L w = e.affineExtend u.1 w.1 - e.affineExtend u.1 0 :=
        e.linearExtend_apply_eq_sub u.1 w.1
      change e.affineExtend u.1 w.1 < e.affineExtend u.1 0 ↔ L w < 0
      rw [hsub, sub_lt_zero]
    rw [hset]
    have hL_eq : (L : W → ℝ) = fun w ↦ ∑ i : Fin n, φ w i * L (b i) := by
      ext w
      have hw : ∑ i : Fin n, (b.equivFun w i) • b i = w := b.sum_equivFun w
      calc L w = L (∑ i : Fin n, (b.equivFun w i) • b i) := by rw [hw]
        _ = ∑ i : Fin n, φ w i * L (b i) := by
          simp only [map_sum, map_smul, smul_eq_mul, φ]
    have hsum_cont : ∀ s : Finset (Fin n),
        @Continuous W ℝ tW _ (fun w ↦ ∑ i ∈ s, φ w i * L (b i)) := by
      let _ : TopologicalSpace W := tW
      intro s
      induction s using Finset.induction with
      | empty => simpa using (continuous_const : Continuous (fun _ : W ↦ (0 : ℝ)))
      | @insert a s ha ih =>
        have hrew : (fun w : W ↦ ∑ i ∈ insert a s, φ w i * L (b i)) =
            fun w ↦ φ w a * L (b a) + ∑ i ∈ s, φ w i * L (b i) := by
          ext w
          exact Finset.sum_insert ha
        rw [hrew]
        have hcoord : Continuous (fun w : W ↦ φ w a) :=
          (continuous_apply a).comp continuous_induced_dom
        exact (hcoord.mul continuous_const).add ih
    have hL_cont : @Continuous W ℝ tW _ L := by
      rw [hL_eq]
      exact hsum_cont Finset.univ
    exact isOpen_Iio.preimage hL_cont
  obtain ⟨T, hT_count, hT_eq⟩ :=
    @TopologicalSpace.isOpen_iUnion_countable W tW htW_sc ↑U A hA_open
  let U₀ : Set (MixtureHom M ℝ) := Subtype.val '' T
  refine ⟨U₀, fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.2, hT_count.image Subtype.val, ?_⟩
  rintro w hw ⟨u, huU, hlt⟩
  have hmem : (⟨w, hw⟩ : W) ∈ ⋃ u' : ↑U, A u' :=
    Set.mem_iUnion.mpr ⟨⟨u, huU⟩, hlt⟩
  rw [← hT_eq] at hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨u', hu'T, hu'mem⟩
  exact ⟨u'.1, ⟨u', hu'T, rfl⟩, hu'mem⟩

/-- Lemma `\ref{l:card}`: if `U` is a mixture-preserving multi-representation of `(M, ≤)`, then
there exists `U' ⊆ U` that is also a mixture-preserving multi-representation of `(M, ≤)` with
`#U' ≤ max ℵ₀ (mixDim M)`. -/
theorem exists_subset_isMultiRep_card_le
    {M : Type u} [MixtureSpace M] [Preorder M] {U : Set (MixtureHom M ℝ)}
    (hU : IsMultiRep M U) :
    ∃ U' : Set (MixtureHom M ℝ), U' ⊆ U ∧ IsMultiRep M U' ∧
      Cardinal.mk.{u} U' ≤ max Cardinal.aleph0 (mixDim M) := by
  let _ : IsMixturePreorder M := isMixturePreorder_of_isMultiRep hU
  let e := EfficientEmbedding.canonicalEfficientEmbedding M
  let V := EfficientEmbedding.EfficientVectorSpace M
  have hdim_eq : mixDim M = Module.rank ℝ V := mixDim_eq_rank e
  obtain ⟨u₀, hu₀⟩ := hU.1
  have hU_cone := (isMultiRep_iff_positiveCone_eq_iInter e U).mp hU
  have hfrom_cover : ∀ U₀ : Set (MixtureHom M ℝ), U₀ ⊆ U →
      (∀ v : V, (∃ u ∈ U, e.affineExtend u v < e.affineExtend u 0) →
        ∃ u ∈ U₀, e.affineExtend u v < e.affineExtend u 0) →
      ∃ U' : Set (MixtureHom M ℝ), U' ⊆ U ∧ IsMultiRep M U' ∧ U' ⊆ insert u₀ U₀ := by
    intro U₀ hU₀sub hcov
    let U' : Set (MixtureHom M ℝ) := insert u₀ U₀
    have hU'sub : U' ⊆ U := Set.insert_subset hu₀ hU₀sub
    refine ⟨U', hU'sub,
      (isMultiRep_iff_positiveCone_eq_iInter e U').mpr ⟨⟨u₀, mem_insert _ _⟩, ?_⟩, Subset.rfl⟩
    apply Set.Subset.antisymm
    · rw [hU_cone.2]
      intro v hv
      simp only [mem_iInter, mem_ofPred_eq] at hv ⊢
      intro u hu
      exact hv u (hU'sub hu)
    · intro v hv
      by_contra hv_not
      rw [hU_cone.2] at hv_not
      simp only [mem_iInter, mem_ofPred_eq, not_forall, not_le] at hv_not
      rcases hv_not with ⟨u, huU, hlt⟩
      obtain ⟨u', hu'U₀, hlt'⟩ := hcov v ⟨u, huU, hlt⟩
      have hge := mem_iInter₂.mp hv u' (mem_insert_of_mem u₀ hu'U₀)
      change e.affineExtend u' 0 ≤ e.affineExtend u' v at hge
      linarith
  by_cases hfin : mixDim M < Cardinal.aleph0
  · let _ : FiniteDimensional ℝ V := Module.rank_lt_aleph0_iff.mp (hdim_eq ▸ hfin)
    obtain ⟨U₀, hU₀sub, hU₀count, hcov⟩ :=
      exists_countable_subcover_on_finiteSubmodule e U (⊤ : Submodule ℝ V)
    obtain ⟨U', hU'sub, hU'rep, hU'ins⟩ :=
      hfrom_cover U₀ hU₀sub (fun v hv ↦ hcov v Submodule.mem_top hv)
    refine ⟨U', hU'sub, hU'rep, ?_⟩
    have hU'count : U'.Countable := (hU₀count.insert u₀).mono hU'ins
    have hcard : Cardinal.mk.{u} U' ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hU'count
    exact hcard.trans (le_max_left _ _)
  · have hinf_dim : Cardinal.aleph0 ≤ mixDim M := le_of_not_gt hfin
    let b := Module.Basis.ofVectorSpace ℝ V
    let I := Module.Basis.ofVectorSpaceIndex ℝ V
    have hI_card : Cardinal.mk.{u} I = mixDim M := by
      rw [hdim_eq]
      exact b.mk_eq_rank''
    let _ : Infinite I := by
      rw [← Cardinal.aleph0_le_mk_iff, hI_card]
      exact hinf_dim
    let cover : Finset I → Set (MixtureHom M ℝ) := fun P ↦
      let _ : FiniteDimensional ℝ (Submodule.span ℝ (b '' (P : Set I))) :=
        FiniteDimensional.span_of_finite ℝ (P.finite_toSet.image b)
      Classical.choose (exists_countable_subcover_on_finiteSubmodule e U
        (Submodule.span ℝ (b '' (P : Set I))))
    have hcover_spec : ∀ P : Finset I,
        cover P ⊆ U ∧ (cover P).Countable ∧
          ∀ w ∈ Submodule.span ℝ (b '' (P : Set I)),
            (∃ u ∈ U, e.affineExtend u w < e.affineExtend u 0) →
            ∃ u ∈ cover P, e.affineExtend u w < e.affineExtend u 0 := fun P ↦
      let _ : FiniteDimensional ℝ (Submodule.span ℝ (b '' (P : Set I))) :=
        FiniteDimensional.span_of_finite ℝ (P.finite_toSet.image b)
      Classical.choose_spec (exists_countable_subcover_on_finiteSubmodule e U
        (Submodule.span ℝ (b '' (P : Set I))))
    let U₀ : Set (MixtureHom M ℝ) := ⋃ P : Finset I, cover P
    have hU₀sub : U₀ ⊆ U := by
      rintro u hu
      rcases Set.mem_iUnion.mp hu with ⟨P, hP⟩
      exact (hcover_spec P).1 hP
    have hcov : ∀ v : V, (∃ u ∈ U, e.affineExtend u v < e.affineExtend u 0) →
        ∃ u ∈ U₀, e.affineExtend u v < e.affineExtend u 0 := by
      intro v hv
      let P : Finset I := (b.repr v).support
      have hv_span : v ∈ Submodule.span ℝ (b '' (P : Set I)) := by
        have hsum : ∑ i ∈ P, b.repr v i • b i = v := by
          simpa [P, Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr v
        rw [← hsum]
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      obtain ⟨u, huP, hlt⟩ := (hcover_spec P).2.2 v hv_span hv
      exact ⟨u, Set.mem_iUnion.mpr ⟨P, huP⟩, hlt⟩
    obtain ⟨U', hU'sub, hU'rep, hU'ins⟩ := hfrom_cover U₀ hU₀sub hcov
    refine ⟨U', hU'sub, hU'rep, ?_⟩
    have hU'_le : Cardinal.mk.{u} U' ≤ Cardinal.mk.{u} (insert u₀ U₀ : Set (MixtureHom M ℝ)) :=
      Cardinal.mk_le_mk_of_subset hU'ins
    have hU₀_le : Cardinal.mk.{u} U₀ ≤ Cardinal.mk.{u} I := by
      have h1 : Cardinal.mk.{u} U₀ ≤
          Cardinal.mk.{u} (Finset I) * ⨆ P : Finset I, Cardinal.mk.{u} (cover P) :=
        Cardinal.mk_iUnion_le _
      have h2 : (⨆ P : Finset I, Cardinal.mk.{u} (cover P)) ≤ Cardinal.aleph0.{u} := by
        refine ciSup_le' fun P ↦ ?_
        exact Cardinal.le_aleph0_iff_set_countable.mpr (hcover_spec P).2.1
      have h3 : Cardinal.mk.{u} (Finset I) * (⨆ P : Finset I, Cardinal.mk.{u} (cover P)) ≤
          Cardinal.mk.{u} (Finset I) * Cardinal.aleph0.{u} :=
        mul_le_mul_of_nonneg_left h2 zero_le
      rw [Cardinal.mk_finset_of_infinite, hI_card] at h1 h3
      have hmul : mixDim M * Cardinal.aleph0.{u} = mixDim M :=
        Cardinal.mul_aleph0_eq hinf_dim
      rw [hI_card]
      exact h1.trans (h3.trans_eq hmul)
    have hins_le : Cardinal.mk.{u} (insert u₀ U₀ : Set (MixtureHom M ℝ)) ≤ Cardinal.mk.{u} I := by
      have h1 : Cardinal.mk.{u} (insert u₀ U₀ : Set (MixtureHom M ℝ)) ≤ Cardinal.mk.{u} U₀ + 1 :=
        Cardinal.mk_insert_le
      have h2 : Cardinal.mk.{u} U₀ + 1 ≤ Cardinal.mk.{u} I + 1 := add_le_add hU₀_le le_rfl
      have h3 : Cardinal.mk.{u} I + 1 = Cardinal.mk.{u} I :=
        Cardinal.add_one_eq (hI_card ▸ hinf_dim)
      exact h1.trans (h3 ▸ h2)
    exact hU'_le.trans (hins_le.trans (hI_card ▸ le_max_right _ _))

end LemmaCard

section ExampleNoStrict

private noncomputable def shiftedEmbedding (M : Type u) [MixtureSpace M] (x₀ : M) :
    EfficientEmbedding M (EfficientEmbedding.EfficientVectorSpace M) :=
  let e := EfficientEmbedding.canonicalEfficientEmbedding M
  { toFun := fun x ↦ e x - e x₀
    map_mix' := fun x y α ↦ by
      rw [e.map_mix x y α]
      module
    injective' := fun x y hxy ↦ e.injective (sub_left_inj.mp hxy)
    span_sub_eq_top' := by
      have hset :
          {v : EfficientEmbedding.EfficientVectorSpace M |
            ∃ x y : M, v = (e x - e x₀) - (e y - e x₀)} =
          {v : EfficientEmbedding.EfficientVectorSpace M | ∃ x y : M, v = e x - e y} := by
        ext v
        simp only [mem_ofPred_eq]
        constructor <;> rintro ⟨x, y, rfl⟩ <;> exact ⟨x, y, by abel⟩
      rw [hset]
      exact e.span_sub_eq_top }

theorem noStrictBasisData (M : Type u) [MixtureSpace M] :
    ∃ (e : EfficientEmbedding M (EfficientEmbedding.EfficientVectorSpace M))
      (b : Module.Basis (Ordinal.ToType (mixDim M).ord) ℝ
        (EfficientEmbedding.EfficientVectorSpace M))
      (m : Ordinal.ToType (mixDim M).ord → M),
      ∀ α, e (m α) = b α := by
  classical
  obtain ⟨x₀⟩ := MixtureSpace.nonempty (M := M)
  let e := shiftedEmbedding M x₀
  let V := EfficientEmbedding.EfficientVectorSpace M
  have hspan_range : Submodule.span ℝ (Set.range e) = ⊤ := by
    rw [eq_top_iff, ← e.span_sub_eq_top, Submodule.span_le]
    rintro v ⟨x, y, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, rfl⟩) (Submodule.subset_span ⟨y, rfl⟩)
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℝ (Set.range e)
  have hBtop : ⊤ ≤ Submodule.span ℝ B := by
    rw [hBspan, hspan_range]
  let b₀ : Module.Basis B ℝ V :=
    Module.Basis.mk hBli (by rw [Subtype.range_coe_subtype]; exact hBtop)
  have hrank_eq : Cardinal.mk.{u} B = mixDim M := by
    rw [b₀.mk_eq_rank'', mixDim_eq_rank e]
  have hκ_mk : Cardinal.mk.{u} (Ordinal.ToType (mixDim M).ord) = Cardinal.mk.{u} B := by
    rw [Cardinal.mk_toType, Cardinal.card_ord, hrank_eq]
  obtain ⟨eqv⟩ := Cardinal.eq.mp hκ_mk
  let b : Module.Basis (Ordinal.ToType (mixDim M).ord) ℝ V := b₀.reindex eqv.symm
  have hm_ex : ∀ α : Ordinal.ToType (mixDim M).ord, ∃ x : M, e x = b α := by
    intro α
    have hb_eq : b α = (eqv α).1 := by
      dsimp [b, b₀]
      rw [Module.Basis.reindex_apply, eqv.symm_symm, Module.Basis.mk_apply]
    have hmem : (eqv α).1 ∈ Set.range e := hBsub (eqv α).2
    simpa [hb_eq] using hmem
  refine ⟨e, b, fun α ↦ Classical.choose (hm_ex α), fun α ↦ Classical.choose_spec (hm_ex α)⟩

/-- Chosen efficient embedding for Example `\ref{ex:no strict}`. -/
noncomputable def noStrictEmb (M : Type u) [MixtureSpace M] :
    EfficientEmbedding M (EfficientEmbedding.EfficientVectorSpace M) :=
  Classical.choose (noStrictBasisData M)

/-- Chosen ordinal-indexed vector-space basis for Example `\ref{ex:no strict}`. -/
noncomputable def noStrictBasis (M : Type u) [MixtureSpace M] :
    Module.Basis (Ordinal.ToType (mixDim M).ord) ℝ
      (EfficientEmbedding.EfficientVectorSpace M) :=
  Classical.choose (Classical.choose_spec (noStrictBasisData M))

/-- Basis elements in `M` indexed by ordinals `< (mixDim M).ord` for
Example `\ref{ex:no strict}`. -/
noncomputable def noStrictBasisPt (M : Type u) [MixtureSpace M] :
    Ordinal.ToType (mixDim M).ord → M :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (noStrictBasisData M)))

theorem noStrictEmb_basisPt (M : Type u) [MixtureSpace M]
    (α : Ordinal.ToType (mixDim M).ord) :
    noStrictEmb M (noStrictBasisPt M α) = noStrictBasis M α :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (noStrictBasisData M))) α

/-- The mixture-preserving utility function `u_α(x) = ∑_{β ≤ α} π_β(x)` of
Example `\ref{ex:no strict}`. -/
noncomputable def noStrictRepFunc (M : Type u) [MixtureSpace M]
    (α : Ordinal.ToType (mixDim M).ord) : MixtureHom M ℝ :=
  let _ := Classical.dec
  let L : EfficientEmbedding.EfficientVectorSpace M →ₗ[ℝ] ℝ :=
    (Finsupp.linearCombination ℝ (fun β : Ordinal.ToType (mixDim M).ord ↦
      if β ≤ α then (1 : ℝ) else 0)).comp (noStrictBasis M).repr.toLinearMap
  { toFun := fun x ↦ L (noStrictEmb M x)
    map_mix' := fun x y t ↦ by
      rw [(noStrictEmb M).map_mix x y t, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        MixtureSpace.module_mix_eq, smul_eq_mul, smul_eq_mul] }

theorem noStrictRepFunc_basisPt (M : Type u) [MixtureSpace M]
    (α γ : Ordinal.ToType (mixDim M).ord) :
    noStrictRepFunc M γ (noStrictBasisPt M α) = if α ≤ γ then (1 : ℝ) else 0 := by
  classical
  change (Finsupp.linearCombination ℝ
      (fun β : Ordinal.ToType (mixDim M).ord ↦ if β ≤ γ then (1 : ℝ) else 0))
      ((noStrictBasis M).repr (noStrictEmb M (noStrictBasisPt M α))) =
    if α ≤ γ then (1 : ℝ) else 0
  rw [noStrictEmb_basisPt, Module.Basis.repr_self, Finsupp.linearCombination_single,
    smul_eq_mul, one_mul]

/-- The multi-representation set `{0} ∪ {u_α | α < κ}` of Example `\ref{ex:no strict}`. -/
noncomputable def noStrictMultiRepSet (M : Type u) [MixtureSpace M] :
    Set (MixtureHom M ℝ) :=
  insert (0 : MixtureHom M ℝ) (Set.range (noStrictRepFunc M))

/-- Mixture preorder on `M` represented by `noStrictMultiRepSet M`
(Example `\ref{ex:no strict}`). -/
@[instance_reducible]
noncomputable def noStrictPreorder (M : Type u) [MixtureSpace M] : Preorder M where
  le y x := ∀ u ∈ noStrictMultiRepSet M, u y ≤ u x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ u hu := (h₁ u hu).trans (h₂ u hu)

theorem noStrict_hasMultiRep (M : Type u) [MixtureSpace M] :
    @HasMultiRep M _ (noStrictPreorder M) :=
  ⟨noStrictMultiRepSet M, ⟨⟨0, mem_insert _ _⟩, fun _ _ ↦ Iff.rfl⟩⟩

theorem noStrict_isMixturePreorder (M : Type u) [MixtureSpace M] :
    @IsMixturePreorder M _ (noStrictPreorder M) :=
  @isMixturePreorder_of_isMultiRep M _ (noStrictPreorder M) (noStrictMultiRepSet M)
    ⟨⟨0, mem_insert _ _⟩, fun _ _ ↦ Iff.rfl⟩

theorem noStrict_basisPt_strictMono (M : Type u) [MixtureSpace M]
    {α β : Ordinal.ToType (mixDim M).ord} (hαβ : α < β) :
    @LT.lt M (noStrictPreorder M).toLT (noStrictBasisPt M β) (noStrictBasisPt M α) := by
  let _ : Preorder M := noStrictPreorder M
  rw [lt_iff_le_not_ge]
  constructor
  · rintro u (rfl | ⟨γ, rfl⟩)
    · exact le_rfl
    · rw [noStrictRepFunc_basisPt, noStrictRepFunc_basisPt]
      split_ifs with hβγ hαγ hαγ
      · exact le_rfl
      · exact False.elim (hαγ (hαβ.le.trans hβγ))
      · exact zero_le_one
      · exact le_rfl
  · intro hle
    have hα := hle (noStrictRepFunc M α) (mem_insert_of_mem 0 (Set.mem_range_self α))
    rw [noStrictRepFunc_basisPt, noStrictRepFunc_basisPt] at hα
    have h2 : ¬(β ≤ α) := not_le_of_gt hαβ
    simp [h2] at hα
    linarith

/-- Example `\ref{ex:no strict}`: when `ℵ₀ < mixDim M`, `noStrictPreorder M` admits no strictly
increasing function `M → ℝ` (`StrictMono`), mixture-preserving or otherwise. -/
theorem not_exists_strictMono_noStrict (M : Type u) [MixtureSpace M]
    (hdim : Cardinal.aleph0 < mixDim M) :
    ¬∃ u : M → ℝ, @StrictMono M ℝ (noStrictPreorder M) _ u := by
  rintro ⟨u, hu⟩
  let κ : Ordinal.{u} := (mixDim M).ord
  let f : Ordinal.ToType κ → ℝ := fun α ↦ -u (noStrictBasisPt M α)
  have hf : StrictMono f := fun α β hαβ ↦ neg_lt_neg (hu (noStrict_basisPt_strictMono M hαβ))
  have hnomax : NoMaxOrder (Ordinal.ToType κ) := by
    refine ⟨fun α ↦ ?_⟩
    let o : Ordinal.{u} := (Ordinal.ToType.toOrd α).1
    have ho_lt : o < κ := (Ordinal.ToType.toOrd α).2
    have hcard_lt : o.card < mixDim M := Cardinal.lt_ord.mp ho_lt
    have ho1_card : (o + 1).card < mixDim M := by
      have hcard_add : (o + 1).card = o.card + 1 := by simp
      rw [hcard_add]
      by_cases hfin : o.card < Cardinal.aleph0
      · have h1 : (1 : Cardinal.{u}) < Cardinal.aleph0 := Cardinal.one_lt_aleph0
        exact (Cardinal.add_lt_aleph0 hfin h1).trans hdim
      · have hinf : Cardinal.aleph0 ≤ o.card := le_of_not_gt hfin
        rwa [Cardinal.add_one_eq hinf]
    have ho1_lt : o + 1 < κ := Cardinal.lt_ord.mpr ho1_card
    refine ⟨Ordinal.ToType.mk ⟨o + 1, ho1_lt⟩, ?_⟩
    have hord_lt : Ordinal.ToType.toOrd α < ⟨o + 1, ho1_lt⟩ := by
      change o < o + 1
      exact Order.lt_succ o
    exact (Ordinal.ToType.mk.symm.lt_iff_lt).mp (by simpa using hord_lt)
  have hsucc_lt : ∀ α : Ordinal.ToType κ, α < Order.succ α := fun α ↦
    Order.lt_succ_of_not_isMax (not_isMax α)
  have hq_ex : ∀ α : Ordinal.ToType κ, ∃ q : ℚ, f α < (q : ℝ) ∧ (q : ℝ) < f (Order.succ α) :=
    fun α ↦ exists_rat_btwn (hf (hsucc_lt α))
  let q : Ordinal.ToType κ → ℚ := fun α ↦ Classical.choose (hq_ex α)
  have hq_inj : Function.Injective q := by
    intro α β hqeq
    by_contra hne
    rcases lt_trichotomy α β with hlt | heq | hgt
    · have hsle : Order.succ α ≤ β := Order.succ_le_of_lt hlt
      have h1 : (q α : ℝ) < f (Order.succ α) := (Classical.choose_spec (hq_ex α)).2
      have h2 : f (Order.succ α) ≤ f β := hf.monotone hsle
      have h3 : f β < (q β : ℝ) := (Classical.choose_spec (hq_ex β)).1
      rw [hqeq] at h1
      linarith
    · exact hne heq
    · have hsle : Order.succ β ≤ α := Order.succ_le_of_lt hgt
      have h1 : (q β : ℝ) < f (Order.succ β) := (Classical.choose_spec (hq_ex β)).2
      have h2 : f (Order.succ β) ≤ f α := hf.monotone hsle
      have h3 : f α < (q α : ℝ) := (Classical.choose_spec (hq_ex α)).1
      rw [← hqeq] at h1
      linarith
  have hle_rat :
      Cardinal.mk.{u} (Ordinal.ToType κ) ≤ Cardinal.lift.{u, 0} (Cardinal.mk ℚ) :=
    @Cardinal.mk_le_of_injective _ _ (fun α ↦ ULift.up.{u, 0} (q α))
      (fun α β h ↦ hq_inj (ULift.up_injective h))
  have hle_aleph0 : Cardinal.lift.{u, 0} (Cardinal.mk ℚ) ≤ Cardinal.aleph0.{u} := by
    simp [Cardinal.lift_aleph0]
  have hle : Cardinal.mk.{u} (Ordinal.ToType κ) ≤ Cardinal.aleph0.{u} := hle_rat.trans hle_aleph0
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hle
  exact absurd hle (not_le_of_gt hdim)

end ExampleNoStrict

section PropositionStrict2

/-- Proposition `\ref{p:strict2}` (i): if `mixDim M ≤ ℵ₀`, then every preorder on `M`
satisfying `MR` (in particular every mixture preorder) also satisfies `SMR`. -/
theorem hasMultiRep_imp_hasStrictMultiRep_of_countable_mixDim
    {M : Type u} [MixtureSpace M] [Preorder M]
    (hdim : mixDim M ≤ Cardinal.aleph0) (hMR : HasMultiRep M) :
    HasStrictMultiRep M := by
  rw [hasStrictMultiRep_iff_hasMultiRep_and_exists_strictlyIncreasing]
  refine ⟨hMR, ?_⟩
  let e := EfficientEmbedding.canonicalEfficientEmbedding M
  let V := EfficientEmbedding.EfficientVectorSpace M
  have hrank : Module.rank ℝ V ≤ Cardinal.aleph0 := by
    rw [← mixDim_eq_rank e]
    exact hdim
  by_cases hsub : Subsingleton M
  · refine ⟨0, fun x y _ ↦ le_rfl, fun x y hxy ↦ ?_⟩
    exact False.elim (ne_of_lt hxy (Subsingleton.elim x y))
  · let _ : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne M
    have hV_nontriv : Nontrivial V := ⟨⟨e x₀, e x₁, fun h ↦ hne (e.injective h)⟩⟩
    obtain ⟨U, hU⟩ := hMR
    obtain ⟨U', _, hU'rep, hU'card⟩ := exists_subset_isMultiRep_card_le hU
    have hU'count : U'.Countable :=
      Cardinal.le_aleph0_iff_set_countable.mp (hU'card.trans (max_le le_rfl hdim))
    let _ : Countable ↑U' := hU'count.to_subtype
    let _ : Nonempty ↑U' := hU'rep.1.coe_sort
    obtain ⟨u, hu_surj⟩ := exists_surjective_nat ↑U'
    let b := Module.Basis.ofVectorSpace ℝ V
    let I := Module.Basis.ofVectorSpaceIndex ℝ V
    have hI_card : Cardinal.mk.{u} I ≤ Cardinal.aleph0 := by
      rw [b.mk_eq_rank'']
      exact hrank
    let _ : Countable I := Cardinal.mk_le_aleph0_iff.mp hI_card
    let _ : Nonempty I := by
      by_contra hI_empty
      let _ := not_nonempty_iff.mp hI_empty
      let _ : Subsingleton V := b.repr.toEquiv.subsingleton
      exact false_of_nontrivial_of_subsingleton V
    obtain ⟨φ, hφ_surj⟩ := exists_surjective_nat I
    let v : ℕ → V := fun j ↦ b (φ j)
    let L : ℕ → (V →ₗ[ℝ] ℝ) := fun i ↦ e.linearExtend (u i).1
    let Mscale : ℕ → ℝ := fun i ↦ 1 + ∑ j ∈ Finset.range (i + 1), |L i (v j)|
    have hMscale_ge : ∀ i, 1 ≤ Mscale i := fun i ↦ by
      have hsum : 0 ≤ ∑ j ∈ Finset.range (i + 1), |L i (v j)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hMscale_pos : ∀ i, 0 < Mscale i := fun i ↦ lt_of_lt_of_le zero_lt_one (hMscale_ge i)
    let wscale : ℕ → ℝ := fun i ↦ ((2 : ℝ) ^ i * Mscale i)⁻¹
    have hwscale_pos : ∀ i, 0 < wscale i := fun i ↦
      inv_pos.mpr (mul_pos (by positivity) (hMscale_pos i))
    let term : ℕ → M → ℝ := fun i x ↦ wscale i * ((u i).1 x - (u i).1 x₀)
    have hterm_summable : ∀ x : M, Summable (fun i ↦ term i x) := by
      intro x
      have hmem_span : e x - e x₀ ∈ Submodule.span ℝ (Set.range v) := by
        have htop : Submodule.span ℝ (Set.range v) = ⊤ := by
          have hrng : Set.range v = Set.range b := by
            ext w
            constructor
            · rintro ⟨j, rfl⟩
              exact ⟨φ j, rfl⟩
            · rintro ⟨idx, rfl⟩
              obtain ⟨j, rfl⟩ := hφ_surj idx
              exact ⟨j, rfl⟩
          rw [hrng, b.span_eq]
        rw [htop]
        exact Submodule.mem_top
      have hbound : ∀ w ∈ Submodule.span ℝ (Set.range v),
          ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≥ N, |L i w| ≤ C * Mscale i := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨j, rfl⟩
          refine ⟨j, 1, zero_le_one, fun i hi ↦ ?_⟩
          have hj : j ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
          have hle_sum : |L i (v j)| ≤ ∑ k ∈ Finset.range (i + 1), |L i (v k)| :=
            Finset.single_le_sum (fun k _ ↦ abs_nonneg (L i (v k))) hj
          dsimp [Mscale]
          linarith
        | zero =>
          exact ⟨0, 0, le_rfl, fun i _ ↦ by simp⟩
        | add a₁ a₂ _ _ ih₁ ih₂ =>
          rcases ih₁ with ⟨N₁, C₁, hC₁, h₁⟩
          rcases ih₂ with ⟨N₂, C₂, hC₂, h₂⟩
          refine ⟨max N₁ N₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun i hi ↦ ?_⟩
          have hi1 : i ≥ N₁ := le_trans (le_max_left _ _) hi
          have hi2 : i ≥ N₂ := le_trans (le_max_right _ _) hi
          calc |L i (a₁ + a₂)| = |L i a₁ + L i a₂| := by rw [map_add]
            _ ≤ |L i a₁| + |L i a₂| := abs_add_le _ _
            _ ≤ C₁ * Mscale i + C₂ * Mscale i := add_le_add (h₁ i hi1) (h₂ i hi2)
            _ = (C₁ + C₂) * Mscale i := by ring
        | smul a z _ ih =>
          rcases ih with ⟨N, C, hC, h⟩
          refine ⟨N, |a| * C, mul_nonneg (abs_nonneg a) hC, fun i hi ↦ ?_⟩
          calc |L i (a • z)| = |a * L i z| := by rw [map_smul, smul_eq_mul]
            _ = |a| * |L i z| := abs_mul a _
            _ ≤ |a| * (C * Mscale i) := mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg a)
            _ = (|a| * C) * Mscale i := by ring
      obtain ⟨N, C, hC, hN⟩ := hbound (e x - e x₀) hmem_span
      have hgeom : Summable (fun i : ℕ ↦ C * (1 / 2 : ℝ) ^ i) :=
        summable_geometric_two.mul_left C
      refine Summable.of_norm_bounded_eventually_nat hgeom ?_
      rw [Filter.eventually_atTop]
      refine ⟨N, fun i hi ↦ ?_⟩
      have hdiff : (u i).1 x - (u i).1 x₀ = L i (e x - e x₀) :=
        (e.linearExtend_sub (u i).1 x x₀).symm
      rw [Real.norm_eq_abs]
      dsimp [term]
      rw [hdiff, abs_mul, abs_of_pos (hwscale_pos i)]
      have hle1 : wscale i * |L i (e x - e x₀)| ≤ wscale i * (C * Mscale i) :=
        mul_le_mul_of_nonneg_left (hN i hi) (hwscale_pos i).le
      have heq1 : wscale i * (C * Mscale i) = C * (1 / 2 : ℝ) ^ i := by
        have hM_ne : Mscale i ≠ 0 := (hMscale_pos i).ne'
        have h2_ne : (2 : ℝ) ^ i ≠ 0 := by positivity
        dsimp [wscale]
        rw [one_div, inv_pow]
        field_simp [hM_ne, h2_ne]
      exact heq1 ▸ hle1
    let uStrict : MixtureHom M ℝ :=
      { toFun := fun x ↦ ∑' i : ℕ, term i x
        map_mix' := fun x y α ↦ by
          have hadd : (fun i : ℕ ↦ term i (MixtureSpace.mix x y α)) =
              fun i ↦ (α : ℝ) * term i x + (1 - (α : ℝ)) * term i y := by
            ext i
            have huxy : (u i).1 (MixtureSpace.mix x y α) =
                (α : ℝ) * (u i).1 x + (1 - (α : ℝ)) * (u i).1 y := by
              rw [(u i).1.map_mix, MixtureSpace.module_mix_eq, smul_eq_mul, smul_eq_mul]
            have hx₀ : (u i).1 x₀ = (α : ℝ) * (u i).1 x₀ + (1 - (α : ℝ)) * (u i).1 x₀ := by
              ring
            dsimp [term]
            rw [huxy]
            nth_rw 2 [hx₀]
            ring
          rw [hadd]
          have hs1 : Summable (fun i : ℕ ↦ (α : ℝ) * term i x) := (hterm_summable x).mul_left _
          have hs2 : Summable (fun i : ℕ ↦ (1 - (α : ℝ)) * term i y) :=
            (hterm_summable y).mul_left _
          rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left]
          rfl }
    have hmono : Monotone uStrict := by
      intro x y hxy
      refine (hterm_summable x).tsum_le_tsum (fun i ↦ ?_) (hterm_summable y)
      have hle : (u i).1 x ≤ (u i).1 y := (hU'rep.2 y x).mp hxy (u i).1 (u i).2
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) (hwscale_pos i).le
    refine ⟨uStrict, hmono, fun x y hxy ↦ ?_⟩
    have hnot : ¬(y ≤ x) := not_le_of_gt hxy
    have hnot_all : ¬∀ w ∈ U', w y ≤ w x := mt (hU'rep.2 x y).mpr hnot
    push Not at hnot_all
    rcases hnot_all with ⟨w, hwU', hwlt⟩
    obtain ⟨i₀, hi₀⟩ := hu_surj ⟨w, hwU'⟩
    have hlt_i₀ : term i₀ x < term i₀ y := by
      have hi₀' : (u i₀).1 = w := congrArg Subtype.val hi₀
      dsimp [term]
      rw [hi₀']
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hwlt _) (hwscale_pos i₀)
    have hle_all : ∀ i : ℕ, term i x ≤ term i y := fun i ↦ by
      have hle : (u i).1 x ≤ (u i).1 y := (hU'rep.2 y x).mp hxy.le (u i).1 (u i).2
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) (hwscale_pos i).le
    exact (hterm_summable x).tsum_lt_tsum hle_all hlt_i₀ (hterm_summable y)

/-- Proposition `\ref{p:strict2}` (ii): if `ℵ₀ < mixDim M`, then `M` admits a mixture preorder
that satisfies `MR` but violates `SMR`. -/
theorem exists_hasMultiRep_not_hasStrictMultiRep_of_uncountable_mixDim
    {M : Type u} [MixtureSpace M] (hdim : Cardinal.aleph0 < mixDim M) :
    ∃ (P : Preorder M) (_ : @IsMixturePreorder M _ P),
      @HasMultiRep M _ P ∧ ¬@HasStrictMultiRep M _ P := by
  refine ⟨noStrictPreorder M, noStrict_isMixturePreorder M, noStrict_hasMultiRep M, ?_⟩
  rintro ⟨U, hUrep, hUstrict⟩
  obtain ⟨u, hu⟩ := hUrep.1
  exact not_exists_strictMono_noStrict M hdim ⟨u, (hUstrict u hu).2⟩

end PropositionStrict2

end Papers.arxiv_2102_06898
