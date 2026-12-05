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

public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Papers.arxiv_2102_06898.ConeCharacterization
public import Papers.arxiv_2102_06898.CountableDim
public import Papers.arxiv_2102_06898.CountableDomination
public import Papers.arxiv_2102_06898.EfficientEmbedding
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
public import Papers.arxiv_2102_06898.PositiveCone

/-!
# Mixture Weak Topology, Order Continuity, and Topological Implications

This module formalizes the weak topology on mixture spaces, `HasContinuousMultiRep` (`CMR`),
`IsOrderContinuous` (`Con`), `IsOrderClosed` (`Cl`), Remark `\ref{rem:weak}`, Lemma `\ref{l:top}`,
Lemma `\ref{l:MS}` (i)–(iv), the positive implications `MR → Cl → Con → MC` of Theorem
`\ref{t:top}`, and Remark `\ref{rem:klee}` in McCarthy, Mikkola, and Thomas (`arXiv:2102.06898v1`,
Section 2, Section 4.2.3, and Appendix C.5). Klee's second counterexample (`Example \ref{ex:klee2}`,
`Proposition \ref{p:klee2}`) and the irreversibility parts of Theorem `\ref{t:top}` live in
`KleeExample2` and `TheoremTop`.

## Main declarations

* `mixtureWeakTopology`, `HasContinuousMultiRep`, `IsOrderContinuous`, `IsOrderClosed`:
  mixture weak topology and topological order axioms (`CMR`, `Con`, `Cl`).
* `mixtureWeakTopology_eq_weakTopology_of_isModuleMixtureSpace`,
  `mixtureWeakTopology_eq_weakTopology`: Remark `\ref{rem:weak}`.
* `hasContinuousMultiRep_imp_isOrderClosed`, `isOrderClosed_imp_isOrderContinuous`,
  `isOrderContinuous_imp_isMixtureContinuous`: Lemma `\ref{l:top}`.
* `continuous_of_mixtureHom`, `mixtureWeakTopology_prod`, `mixtureWeakTopology_mixtureSubspace`,
  `isClosed_submodule_weakTopology`: Lemma `\ref{l:MS}` (i)–(iv).
* `hasMultiRep_imp_isOrderClosed_weak`, `isOrderClosed_imp_isOrderContinuous_weak`,
  `isOrderContinuous_imp_isMixtureContinuous_weak`: positive implications of Theorem
  `\ref{t:top}`.
* `isOrderContinuous_weak_imp_hasMultiRep_of_isLinearPreorder`,
  `hasMultiRep_iff_isOrderClosed_weak_of_isLinearPreorder`,
  `isOrderClosed_iff_isOrderContinuous_weak_of_isLinearPreorder`,
  `isOrderContinuous_weak_iff_isMixtureContinuous_of_hasCountableDomination`: Remark
  `\ref{rem:klee}`.

## Source correspondence

* `main.tex`:
  * Section 2 (lines 915–975): `IsOrderContinuous` (`Con`), `IsOrderClosed` (`Cl`),
    `mixtureWeakTopology`, Theorem `\ref{t:top}`, Remark `\ref{rem:weak}`.
  * Section 4.2.3 & Appendix C.5 (lines 1886–1984, 3179–3271): `HasContinuousMultiRep` (`CMR`),
    Lemma `\ref{l:top}`, Remark `\ref{rem:klee}`, Lemma `\ref{l:MS}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval Topology

/-! ### Mixture Weak Topology and Continuity Axioms -/

section WeakTopologyDefs

/-- The weak topology on a mixture space `M`: the coarsest topology making every
mixture-preserving functional `M → ℝ` continuous (`main.tex` lines 938–939). -/
@[instance_reducible]
def mixtureWeakTopology (M : Type*) [MixtureSpace M] : TopologicalSpace M :=
  ⨅ u : MixtureHom M ℝ, TopologicalSpace.induced u inferInstance

theorem mixtureWeakTopology_def (M : Type*) [MixtureSpace M] :
    mixtureWeakTopology M =
      ⨅ u : MixtureHom M ℝ, TopologicalSpace.induced u inferInstance :=
  rfl

theorem continuous_to_mixtureWeakTopology_iff {X M : Type*} [TopologicalSpace X] [MixtureSpace M]
    (f : X → M) :
    @Continuous X M _ (mixtureWeakTopology M) f ↔
      ∀ u : MixtureHom M ℝ, Continuous (fun x ↦ u (f x)) := by
  rw [mixtureWeakTopology_def, continuous_iInf_rng]
  simp only [continuous_induced_rng]
  rfl

theorem continuous_mixtureHom_mixtureWeakTopology {M : Type*} [MixtureSpace M]
    (u : MixtureHom M ℝ) :
    @Continuous M ℝ (mixtureWeakTopology M) _ u :=
  (@continuous_to_mixtureWeakTopology_iff M M (mixtureWeakTopology M) _ id).mp
    (@continuous_id M (mixtureWeakTopology M)) u

theorem continuous_mix_mixtureWeakTopology (M : Type*) [MixtureSpace M] (x y : M) :
    @Continuous unitInterval M _ (mixtureWeakTopology M)
      (fun α ↦ MixtureSpace.mix x y α) := by
  rw [continuous_to_mixtureWeakTopology_iff]
  intro u
  have heq : (fun α : unitInterval ↦ u (MixtureSpace.mix x y α)) =
      fun α : unitInterval ↦ (α : ℝ) * u x + (1 - (α : ℝ)) * u y := by
    ext α
    rw [u.map_mix, MixtureSpace.module_mix_eq, smul_eq_mul, smul_eq_mul]
  rw [heq]
  exact (continuous_subtype_val.mul continuous_const).add
    ((continuous_const.sub continuous_subtype_val).mul continuous_const)

/-- Existence of a continuous multi-representation (`CMR`, `main.tex` lines 1895–1905): there is
a nonempty set `U` of continuous functions `M → ℝ` representing `≤`. -/
def HasContinuousMultiRep (M : Type*) [TopologicalSpace M] [Preorder M] : Prop :=
  ∃ U : Set (M → ℝ), U.Nonempty ∧ (∀ u ∈ U, Continuous u) ∧
    ∀ x y : M, y ≤ x ↔ ∀ u ∈ U, u y ≤ u x

theorem hasContinuousMultiRep_iff (M : Type*) [TopologicalSpace M] [Preorder M] :
    HasContinuousMultiRep M ↔
      ∃ U : Set (M → ℝ), U.Nonempty ∧ (∀ u ∈ U, Continuous u) ∧
        ∀ x y : M, y ≤ x ↔ ∀ u ∈ U, u y ≤ u x :=
  Iff.rfl

/-- Order continuity (`Con`, `main.tex` lines 915, 924): for every `x ∈ M`, the upper and lower
contour sets `{y | x ≤ y}` and `{y | y ≤ x}` are closed. -/
def IsOrderContinuous (M : Type*) [TopologicalSpace M] [Preorder M] : Prop :=
  ∀ x : M, IsClosed {y : M | x ≤ y} ∧ IsClosed {y : M | y ≤ x}

theorem isOrderContinuous_iff (M : Type*) [TopologicalSpace M] [Preorder M] :
    IsOrderContinuous M ↔ ∀ x : M, IsClosed {y : M | x ≤ y} ∧ IsClosed {y : M | y ≤ x} :=
  Iff.rfl

/-- Order closedness (`Cl`, `main.tex` lines 915, 932): the preorder graph `PreorderGraph M` is
closed in the product topology on `M × M`. -/
def IsOrderClosed (M : Type*) [TopologicalSpace M] [Preorder M] : Prop :=
  IsClosed (PreorderGraph M)

theorem isOrderClosed_iff (M : Type*) [TopologicalSpace M] [Preorder M] :
    IsOrderClosed M ↔ IsClosed (PreorderGraph M) :=
  Iff.rfl

end WeakTopologyDefs

/-! ### Remark `\ref{rem:weak}` and Lemma `\ref{l:top}` -/

section RemarkWeakAndLemmaTop

/-- Remark `\ref{rem:weak}` (module-compatible version): on a real vector space with a
module-compatible mixture structure, `mixtureWeakTopology V = weakTopology V`. -/
theorem mixtureWeakTopology_eq_weakTopology_of_isModuleMixtureSpace
    (V : Type*) [AddCommGroup V] [Module ℝ V]
    [MixtureSpace V] [MixtureSpace.IsModuleMixtureSpace V] :
    mixtureWeakTopology V = weakTopology V := by
  apply le_antisymm
  · rw [← continuous_id_iff_le]
    let _ : TopologicalSpace V := mixtureWeakTopology V
    refine WeakBilin.continuous_of_continuous_eval (α := V) (B := dualEvalPairing V)
      (g := (id : V → WeakBilin (dualEvalPairing V))) fun L ↦ ?_
    let u : MixtureHom V ℝ :=
      { toFun := fun v ↦ dualEvalPairing V v L
        map_mix' := fun x y α ↦ by
          rw [MixtureSpace.module_mix_eq, dualEvalPairing_apply, map_add, map_smul, map_smul,
            dualEvalPairing_apply, dualEvalPairing_apply, smul_eq_mul, smul_eq_mul]
          rfl }
    exact continuous_mixtureHom_mixtureWeakTopology u
  · rw [← continuous_id_iff_le]
    let _ : TopologicalSpace V := weakTopology V
    rw [continuous_to_mixtureWeakTopology_iff]
    intro u
    let e := EfficientEmbedding.self V
    let L : V →ₗ[ℝ] ℝ := e.linearExtend u
    have heq : (u : V → ℝ) = fun v ↦ dualEvalPairing V v L + u 0 := by
      ext v
      have hv : L v = u v - u 0 := by
        have h1 := e.linearExtend_apply_eq_sub u v
        have h2 := e.affineExtend_apply u v
        have h3 := e.affineExtend_apply u 0
        rw [EfficientEmbedding.self_apply] at h2 h3
        change e.linearExtend u v = e.affineExtend u v - e.affineExtend u 0 at h1
        rw [h2, h3] at h1
        exact h1
      change u v = L v + u 0
      linarith
    rw [heq]
    have hcont : @Continuous V ℝ (weakTopology V) _ (fun v ↦ dualEvalPairing V v L) :=
      WeakBilin.eval_continuous (dualEvalPairing V) L
    exact hcont.add continuous_const

/-- Remark `\ref{rem:weak}`: on a real vector space `V` with `MixtureSpace.ofModule`, the mixture
weak topology coincides with `weakTopology V`. -/
theorem mixtureWeakTopology_eq_weakTopology (V : Type*) [AddCommGroup V] [Module ℝ V] :
    @mixtureWeakTopology V MixtureSpace.ofModule = weakTopology V :=
  @mixtureWeakTopology_eq_weakTopology_of_isModuleMixtureSpace V _ _ MixtureSpace.ofModule
    (MixtureSpace.isModuleMixtureSpace_ofModule V)

/-- Lemma `\ref{l:top}` (part 1): `CMR → Cl`. -/
theorem hasContinuousMultiRep_imp_isOrderClosed
    {M : Type*} [TopologicalSpace M] [Preorder M]
    (hCMR : HasContinuousMultiRep M) :
    IsOrderClosed M := by
  obtain ⟨U, _, hUcont, hUrep⟩ := hCMR
  rw [isOrderClosed_iff]
  have hgraph : PreorderGraph M =
      ⋂ u ∈ U, (fun p : M × M ↦ u p.1 - u p.2) ⁻¹' Set.Ici (0 : ℝ) := by
    ext p
    simp only [mem_preorderGraph_iff, mem_iInter, mem_preimage, mem_Ici, sub_nonneg]
    exact hUrep p.1 p.2
  rw [hgraph]
  refine isClosed_biInter fun u hu ↦ ?_
  have hcont : Continuous (fun p : M × M ↦ u p.1 - u p.2) :=
    ((hUcont u hu).comp continuous_fst).sub ((hUcont u hu).comp continuous_snd)
  exact isClosed_Ici.preimage hcont

/-- Lemma `\ref{l:top}` (part 2): `Cl → Con`. -/
theorem isOrderClosed_imp_isOrderContinuous
    {M : Type*} [TopologicalSpace M] [Preorder M]
    (hCl : IsOrderClosed M) :
    IsOrderContinuous M := by
  rw [isOrderClosed_iff] at hCl
  rw [isOrderContinuous_iff]
  intro x
  constructor
  · have hset : {y : M | x ≤ y} = (fun y : M ↦ (y, x)) ⁻¹' PreorderGraph M := rfl
    rw [hset]
    exact hCl.preimage (continuous_id.prodMk continuous_const)
  · have hset : {y : M | y ≤ x} = (fun y : M ↦ (x, y)) ⁻¹' PreorderGraph M := rfl
    rw [hset]
    exact hCl.preimage (continuous_const.prodMk continuous_id)

/-- Lemma `\ref{l:top}` (part 3): if `α ↦ mix x y α` is continuous for all `x, y`, then
`Con → MC`. -/
theorem isOrderContinuous_imp_isMixtureContinuous
    {M : Type*} [MixtureSpace M] [TopologicalSpace M] [Preorder M]
    (hmix : ∀ x y : M, Continuous (fun α : unitInterval ↦ MixtureSpace.mix x y α))
    (hCon : IsOrderContinuous M) :
    IsMixtureContinuous M := by
  rw [isMixtureContinuous_iff]
  intro x y z hlt
  have hcl : IsClosed ((fun α : unitInterval ↦ MixtureSpace.mix x y α) ⁻¹' {w : M | z ≤ w}) :=
    (hCon z).1.preimage (hmix x y)
  let u : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 1), by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hu_mem : ∀ n : ℕ,
      u n ∈ (fun α : unitInterval ↦ MixtureSpace.mix x y α) ⁻¹' {w : M | z ≤ w} := by
    intro n
    have hpos : 0 < u n := by
      change (0 : ℝ) < 1 / ((n : ℝ) + 1)
      positivity
    exact le_of_lt (hlt (u n) hpos)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 (0 : unitInterval)) := by
    rw [tendsto_subtype_rng]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h0_mem : (0 : unitInterval) ∈
      (fun α : unitInterval ↦ MixtureSpace.mix x y α) ⁻¹' {w : M | z ≤ w} :=
    hcl.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
  change z ≤ MixtureSpace.mix x y 0 at h0_mem
  simpa using h0_mem

end RemarkWeakAndLemmaTop

/-! ### Lemma `\ref{l:MS}`: Basic Properties of the Mixture Weak Topology -/

section LemmaMS

/-- Lemma `\ref{l:MS}` (i): every mixture homomorphism `M₁ → M₂` is continuous with respect to the
mixture weak topologies. -/
theorem continuous_of_mixtureHom {M₁ M₂ : Type*} [MixtureSpace M₁] [MixtureSpace M₂]
    (f : MixtureHom M₁ M₂) :
    @Continuous M₁ M₂ (mixtureWeakTopology M₁) (mixtureWeakTopology M₂) f := by
  let _ : TopologicalSpace M₁ := mixtureWeakTopology M₁
  rw [continuous_to_mixtureWeakTopology_iff]
  intro g
  exact continuous_mixtureHom_mixtureWeakTopology (g.comp f)

/-- Lemma `\ref{l:MS}` (ii): the mixture weak topology on `M₁ × M₂` equals the product of the
mixture weak topologies. -/
theorem mixtureWeakTopology_prod (M₁ M₂ : Type*) [MixtureSpace M₁] [MixtureSpace M₂] :
    mixtureWeakTopology (M₁ × M₂) =
      @instTopologicalSpaceProd M₁ M₂ (mixtureWeakTopology M₁) (mixtureWeakTopology M₂) := by
  apply le_antisymm
  · rw [← continuous_id_iff_le]
    let p₁ : MixtureHom (M₁ × M₂) M₁ :=
      { toFun := Prod.fst
        map_mix' := fun _ _ _ ↦ rfl }
    let p₂ : MixtureHom (M₁ × M₂) M₂ :=
      { toFun := Prod.snd
        map_mix' := fun _ _ _ ↦ rfl }
    exact @Continuous.prodMk M₁ M₂ (M₁ × M₂) (mixtureWeakTopology M₁) (mixtureWeakTopology M₂)
      (mixtureWeakTopology (M₁ × M₂)) p₁ p₂
      (continuous_of_mixtureHom p₁) (continuous_of_mixtureHom p₂)
  · rw [← continuous_id_iff_le]
    let _ : TopologicalSpace M₁ := mixtureWeakTopology M₁
    let _ : TopologicalSpace M₂ := mixtureWeakTopology M₂
    rw [continuous_to_mixtureWeakTopology_iff]
    intro f
    obtain ⟨z₁⟩ := MixtureSpace.nonempty (M := M₁)
    obtain ⟨z₂⟩ := MixtureSpace.nonempty (M := M₂)
    let f₁ : MixtureHom M₁ ℝ :=
      { toFun := fun x₁ ↦ f (x₁, z₂)
        map_mix' := fun x₁ y₁ α ↦ by
          have hm : (MixtureSpace.mix x₁ y₁ α, z₂) =
              MixtureSpace.mix (x₁, z₂) (y₁, z₂) α := by
            ext <;> simp [MixtureSpace.mix_self]
          rw [hm, f.map_mix] }
    let f₂ : MixtureHom M₂ ℝ :=
      { toFun := fun x₂ ↦ f (z₁, x₂) - f (z₁, z₂)
        map_mix' := fun x₂ y₂ α ↦ by
          have hm : (z₁, MixtureSpace.mix x₂ y₂ α) =
              MixtureSpace.mix (z₁, x₂) (z₁, y₂) α := by
            ext <;> simp [MixtureSpace.mix_self]
          rw [hm, f.map_mix]
          simp only [MixtureSpace.module_mix_eq, smul_eq_mul]
          ring }
    have hsplit : (f : M₁ × M₂ → ℝ) = fun p ↦ f₁ p.1 + f₂ p.2 := by
      ext ⟨x₁, x₂⟩
      let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      have hsymm : unitInterval.symm half = half := by
        ext
        norm_num [half]
      have hmix_eq :
          MixtureSpace.mix (x₁, z₂) (z₁, x₂) half =
            MixtureSpace.mix (z₁, z₂) (x₁, x₂) half := by
        ext
        · change MixtureSpace.mix x₁ z₁ half = MixtureSpace.mix z₁ x₁ half
          rw [MixtureSpace.mix_symm x₁ z₁ half, hsymm]
        · rfl
      have hfeq := congrArg f hmix_eq
      rw [f.map_mix, f.map_mix] at hfeq
      simp only [MixtureSpace.module_mix_eq, smul_eq_mul] at hfeq
      have hhalf : (half : ℝ) = 1 / 2 := rfl
      rw [hhalf] at hfeq
      change f (x₁, x₂) = f (x₁, z₂) + (f (z₁, x₂) - f (z₁, z₂))
      linarith
    rw [hsplit]
    exact ((continuous_mixtureHom_mixtureWeakTopology f₁).comp continuous_fst).add
      ((continuous_mixtureHom_mixtureWeakTopology f₂).comp continuous_snd)

/-- Lemma `\ref{l:MS}` (iii): for any mixture subspace `S` of `M₂`, the mixture weak topology on
`S` equals the subspace topology inherited from the mixture weak topology on `M₂`. -/
theorem mixtureWeakTopology_mixtureSubspace {M₂ : Type*} [MixtureSpace M₂]
    (S : MixtureSubspace M₂) :
    mixtureWeakTopology S =
      TopologicalSpace.induced (Subtype.val : S → M₂) (mixtureWeakTopology M₂) := by
  apply le_antisymm
  · rw [← continuous_id_iff_le]
    let _ : TopologicalSpace S := mixtureWeakTopology S
    change @Continuous S S (mixtureWeakTopology S)
      (TopologicalSpace.induced (Subtype.val : S → M₂) (mixtureWeakTopology M₂)) id
    rw [continuous_induced_rng]
    exact continuous_of_mixtureHom S.subtype
  · rw [← continuous_id_iff_le]
    let _ : TopologicalSpace S :=
      TopologicalSpace.induced (Subtype.val : S → M₂) (mixtureWeakTopology M₂)
    rw [continuous_to_mixtureWeakTopology_iff]
    intro u
    let e := EfficientEmbedding.canonicalEfficientEmbedding M₂
    let V := EfficientEmbedding.EfficientVectorSpace M₂
    let s₀ : S := Classical.arbitrary S
    let W : Submodule ℝ V := Submodule.span ℝ {v : V | ∃ x y : S, v = e x.1 - e y.1}
    let eS : EfficientEmbedding S W :=
      { toFun := fun x ↦ ⟨e x.1 - e s₀.1, Submodule.subset_span ⟨x, s₀, rfl⟩⟩
        map_mix' := fun x y α ↦ by
          ext
          change e (MixtureSpace.mix x.1 y.1 α) - e s₀.1 =
            (α : ℝ) • (e x.1 - e s₀.1) + (1 - (α : ℝ)) • (e y.1 - e s₀.1)
          rw [e.map_mix x.1 y.1 α]
          module
        injective' := fun x y hxy ↦ by
          have hv : e x.1 - e s₀.1 = e y.1 - e s₀.1 := congrArg Subtype.val hxy
          exact Subtype.ext (e.injective (sub_left_inj.mp hv))
        span_sub_eq_top' := by
          rw [eq_top_iff]
          rintro ⟨v, hv⟩ -
          have hv' : v ∈ Submodule.span ℝ {w : V | ∃ x y : S, w = e x.1 - e y.1} := hv
          induction hv' using Submodule.span_induction with
          | mem w hw =>
            rcases hw with ⟨x, y, rfl⟩
            refine Submodule.subset_span ⟨x, y, ?_⟩
            ext
            change e x.1 - e y.1 = (e x.1 - e s₀.1) - (e y.1 - e s₀.1)
            abel
          | zero => exact Submodule.zero_mem _
          | add a b ha hb iha ihb =>
            exact Submodule.add_mem _ (iha ha) (ihb hb)
          | smul c a ha iha =>
            exact Submodule.smul_mem _ c (iha ha) }
    obtain ⟨L, hL⟩ := LinearMap.exists_extend (eS.linearExtend u)
    let U : MixtureHom M₂ ℝ :=
      { toFun := fun z ↦ L (e z - e s₀.1) + u s₀
        map_mix' := fun z₁ z₂ α ↦ by
          have hm : e (MixtureSpace.mix z₁ z₂ α) - e s₀.1 =
              (α : ℝ) • (e z₁ - e s₀.1) + (1 - (α : ℝ)) • (e z₂ - e s₀.1) := by
            rw [e.map_mix z₁ z₂ α]
            module
          change L (e (MixtureSpace.mix z₁ z₂ α) - e s₀.1) + u s₀ =
            (α : ℝ) • (L (e z₁ - e s₀.1) + u s₀) + (1 - (α : ℝ)) • (L (e z₂ - e s₀.1) + u s₀)
          rw [hm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          ring }
    have hu_eq : (u : S → ℝ) = fun x ↦ U x.1 := by
      ext x
      have h0 : eS s₀ = 0 := Subtype.ext (sub_self _)
      have hx : L (e x.1 - e s₀.1) = u x - u s₀ := by
        have heq1 : L (W.subtype (eS x)) = eS.linearExtend u (eS x) :=
          DFunLike.congr_fun hL (eS x)
        have heq2 : eS.linearExtend u (eS x) = eS.linearExtend u (eS x - eS s₀) := by
          rw [h0, sub_zero]
        rw [heq2, eS.linearExtend_sub] at heq1
        exact heq1
      change u x = L (e x.1 - e s₀.1) + u s₀
      linarith
    rw [hu_eq]
    let _ : TopologicalSpace M₂ := mixtureWeakTopology M₂
    exact (continuous_mixtureHom_mixtureWeakTopology U).comp continuous_induced_dom

/-- Lemma `\ref{l:MS}` (iv): every linear subspace `W` of a real vector space `V` is closed in
`weakTopology V`. -/
theorem isClosed_submodule_weakTopology {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) :
    @IsClosed V (weakTopology V) (W : Set V) := by
  let _ : TopologicalSpace V := weakTopology V
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro v hv
  obtain ⟨g, hgW, hgv⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℝ] ℝ) hv (1 : ℝ)
  refine ⟨(fun x : V ↦ dualEvalPairing V x g) ⁻¹' Set.Ioi (0 : ℝ), ?_,
    isOpen_Ioi.preimage (WeakBilin.eval_continuous (dualEvalPairing V) g), ?_⟩
  · intro x hx hxW
    have hxg0 : g x = 0 := DFunLike.congr_fun hgW ⟨x, hxW⟩
    have hxpos : (0 : ℝ) < g x := hx
    linarith
  · change (0 : ℝ) < g v
    rw [hgv]
    norm_num

end LemmaMS

/-! ### Theorem `\ref{t:top}` (Positive Implications) and Remark `\ref{rem:klee}` -/

section TheoremTopAndRemarkKlee

/-- Under the mixture weak topology, `MR` implies `CMR`. -/
theorem hasMultiRep_imp_hasContinuousMultiRep_weak
    {M : Type*} [MixtureSpace M] [Preorder M]
    (hMR : HasMultiRep M) :
    @HasContinuousMultiRep M (mixtureWeakTopology M) _ := by
  let _ : TopologicalSpace M := mixtureWeakTopology M
  obtain ⟨U, ⟨u₀, hu₀⟩, hU⟩ := hMR
  refine ⟨(fun u : MixtureHom M ℝ ↦ (u : M → ℝ)) '' U, ⟨u₀, u₀, hu₀, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact continuous_mixtureHom_mixtureWeakTopology u
  · intro x y
    rw [hU x y]
    simp

/-- Theorem `\ref{t:top}` (first implication): under the mixture weak topology, `MR → Cl`. -/
theorem hasMultiRep_imp_isOrderClosed_weak
    {M : Type*} [MixtureSpace M] [Preorder M]
    (hMR : HasMultiRep M) :
    @IsOrderClosed M (mixtureWeakTopology M) _ :=
  @hasContinuousMultiRep_imp_isOrderClosed M (mixtureWeakTopology M) _
    (hasMultiRep_imp_hasContinuousMultiRep_weak hMR)

/-- Theorem `\ref{t:top}` (second implication): under the mixture weak topology, `Cl → Con`. -/
theorem isOrderClosed_imp_isOrderContinuous_weak
    {M : Type*} [MixtureSpace M] [Preorder M]
    (hCl : @IsOrderClosed M (mixtureWeakTopology M) _) :
    @IsOrderContinuous M (mixtureWeakTopology M) _ :=
  @isOrderClosed_imp_isOrderContinuous M (mixtureWeakTopology M) _ hCl

/-- Theorem `\ref{t:top}` (third implication): under the mixture weak topology, `Con → MC`. -/
theorem isOrderContinuous_imp_isMixtureContinuous_weak
    {M : Type*} [MixtureSpace M] [Preorder M]
    (hCon : @IsOrderContinuous M (mixtureWeakTopology M) _) :
    IsMixtureContinuous M :=
  @isOrderContinuous_imp_isMixtureContinuous M _ (mixtureWeakTopology M) _
    (continuous_mix_mixtureWeakTopology M) hCon

/-- Remark `\ref{rem:klee}` (vector-space case, `Con → MR`): on a real vector space `V` with a
linear preorder and the weak topology `weakTopology V`, order continuity implies `MR`. -/
theorem isOrderContinuous_weak_imp_hasMultiRep_of_isLinearPreorder
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Preorder V] [IsLinearPreorder V]
    (hCon : @IsOrderContinuous V (weakTopology V) _) :
    @HasMultiRep V MixtureSpace.ofModule _ := by
  let _ : MixtureSpace V := MixtureSpace.ofModule
  let _ : MixtureSpace.IsModuleMixtureSpace V := MixtureSpace.isModuleMixtureSpace_ofModule V
  let _ : IsMixturePreorder V := IsLinearPreorder.toIsMixturePreorder
  let e := EfficientEmbedding.self V
  have hcone : (positiveCone e : Set V) = {v : V | (0 : V) ≤ v} := by
    ext v
    have h := le_iff_sub_mem_positiveCone e v 0
    simpa [e] using h.symm
  have hclosed : @IsClosed V (weakTopology V) (positiveCone e : Set V) := by
    rw [hcone]
    exact (hCon 0).1
  exact (hasMultiRep_iff_isWeaklyClosed e).mpr hclosed

/-- Remark `\ref{rem:klee}`: on a real vector space `V` with `MixtureSpace.ofModule`, a linear
preorder, and `weakTopology V`, `MR ↔ Cl`. -/
theorem hasMultiRep_iff_isOrderClosed_weak_of_isLinearPreorder
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Preorder V] [IsLinearPreorder V] :
    @HasMultiRep V MixtureSpace.ofModule _ ↔ @IsOrderClosed V (weakTopology V) _ := by
  let _ : MixtureSpace V := MixtureSpace.ofModule
  constructor
  · intro hMR
    rw [← mixtureWeakTopology_eq_weakTopology V]
    exact hasMultiRep_imp_isOrderClosed_weak hMR
  · intro hCl
    exact isOrderContinuous_weak_imp_hasMultiRep_of_isLinearPreorder
      (@isOrderClosed_imp_isOrderContinuous V (weakTopology V) _ hCl)

/-- Remark `\ref{rem:klee}`: on a real vector space `V` with `MixtureSpace.ofModule`, a linear
preorder, and `weakTopology V`, `Cl ↔ Con`. -/
theorem isOrderClosed_iff_isOrderContinuous_weak_of_isLinearPreorder
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Preorder V] [IsLinearPreorder V] :
    @IsOrderClosed V (weakTopology V) _ ↔ @IsOrderContinuous V (weakTopology V) _ := by
  constructor
  · exact @isOrderClosed_imp_isOrderContinuous V (weakTopology V) _
  · intro hCon
    rw [← hasMultiRep_iff_isOrderClosed_weak_of_isLinearPreorder]
    exact isOrderContinuous_weak_imp_hasMultiRep_of_isLinearPreorder hCon

/-- Remark `\ref{rem:klee}` (countable-domination equivalence): when `CD` holds on `(M, ≤)`,
`MR`, `Cl`, `Con`, and `MC` are pairwise equivalent under `mixtureWeakTopology M`. -/
theorem isOrderContinuous_weak_iff_isMixtureContinuous_of_hasCountableDomination
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    (hCD : HasCountableDomination M) :
    @IsOrderContinuous M (mixtureWeakTopology M) _ ↔ IsMixtureContinuous M := by
  constructor
  · exact isOrderContinuous_imp_isMixtureContinuous_weak
  · intro hMC
    exact isOrderClosed_imp_isOrderContinuous_weak
      (hasMultiRep_imp_isOrderClosed_weak
        (isMixtureContinuous_and_hasCountableDomination_imp_hasMultiRep hMC hCD))

end TheoremTopAndRemarkKlee

end Papers.arxiv_2102_06898
