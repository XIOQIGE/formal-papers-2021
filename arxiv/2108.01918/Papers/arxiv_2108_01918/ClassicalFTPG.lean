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

public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice
public import PaperLib.LinearAlgebra.Projectivization.Collineation.FundamentalTheorem
public import PaperLib.LinearAlgebra.Projectivization.Collineation.Rigidity
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Classical Fundamental Theorem of Projective Geometry

This module formalizes the classical definitions and theorems of Artin recalled in Section 3 of
Ayush Kumar Tewari, *Fundamental Theorem of Projective Geometry over Semirings*
(`arXiv:2108.01918`):

* `one_way_collinear_isCollineation`: a bijection between equal-dimensional finite-dimensional
  projective spaces that preserves collinearity of distinct triples in one direction is a two-way
  collineation (`Projectivization.IsCollineation`).
* `thm_classfund`, `thm_classfund_unique`, and `thm_classfund_smul`: existence, uniqueness up to a
  nonzero scalar (matching Artin's conjugation formula `μ₂ x = μ₁ (α * x * α⁻¹)`), and scalar
  invariance of the representing semilinear isomorphism.
* `CollineationAut`, `SemilinearAut`, `scalarSubgroup`, and `ProjectiveSemilinearAut`: the
  automorphism group of projective space, the semilinear automorphism group `π(V)`, its normal
  scalar subgroup isomorphic to `kˣ`, and the quotient `Pπ(V)`.
* `thm_alternatefund`: the group isomorphism
  `CollineationAut k (Fin n → k) ≃* ProjectiveSemilinearAut k (Fin n → k)` for every field `k`
  and `3 ≤ n`.

All results are proved under standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.arxiv_2108_01918

open scoped LinearAlgebra.Projectivization Projectivization

section OneWayCollineation

variable {k k' V V' : Type*} [Field k] [Field k']
variable [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k' V']

private lemma rep_mem_submodule_iff {L : Projectivization.Subspace k V} {p : ℙ k V} :
    p.rep ∈ L.submodule ↔ p ∈ L := by
  rw [Projectivization.Subspace.mem_submodule_iff L p.rep_ne_zero, Projectivization.mk_rep]

private lemma one_way_collinear_all {σ : ℙ k V ≃ ℙ k' V'}
    (hσ : ∀ p₁ p₂ p₃ : ℙ k V, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      p₁ ∈ Projectivization.joinLine p₂ p₃ →
      σ p₁ ∈ Projectivization.joinLine (σ p₂) (σ p₃))
    (p q r : ℙ k V) (hr : r ∈ Projectivization.joinLine p q) :
    σ r ∈ Projectivization.joinLine (σ p) (σ q) := by
  by_cases hpq : p = q
  · subst hpq
    rw [Projectivization.mem_joinLine_self_iff] at hr
    rw [hr]
    exact Projectivization.mem_joinLine_left (σ p) (σ p)
  · by_cases hrp : r = p
    · rw [hrp]
      exact Projectivization.mem_joinLine_left (σ p) (σ q)
    · by_cases hrq : r = q
      · rw [hrq]
        exact Projectivization.mem_joinLine_right (σ p) (σ q)
      · exact hσ r p q hrp hrq hpq hr

private lemma image_span_finset_subset {σ : ℙ k V ≃ ℙ k' V'}
    (hσ : ∀ p q r : ℙ k V, r ∈ Projectivization.joinLine p q →
      σ r ∈ Projectivization.joinLine (σ p) (σ q)) :
    ∀ S : Finset (ℙ k V),
      σ '' (Projectivization.Subspace.span (S : Set (ℙ k V)) : Set (ℙ k V)) ⊆
        (Projectivization.Subspace.span (σ '' (S : Set (ℙ k V))) : Set (ℙ k' V')) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y hy
    rcases hy with ⟨p, hp, rfl⟩
    simp [Projectivization.Subspace.span_empty] at hp
  | @insert a S ha ih =>
    intro y hy
    rcases hy with ⟨p, hp, rfl⟩
    have hsub : p.rep ∈ (Projectivization.Subspace.span
        ((insert a S : Finset (ℙ k V)) : Set (ℙ k V))).submodule :=
      rep_mem_submodule_iff.mpr hp
    have hspan_eq :
        (Projectivization.Subspace.span
          ((insert a S : Finset (ℙ k V)) : Set (ℙ k V))).submodule =
        a.submodule ⊔ (Projectivization.Subspace.span (S : Set (ℙ k V))).submodule := by
      rw [Finset.coe_insert, Set.insert_eq, Projectivization.Subspace.span_union,
        map_sup Projectivization.Subspace.submodule,
        Projectivization.Subspace.submodule_span_singleton]
    rw [hspan_eq, Submodule.mem_sup] at hsub
    rcases hsub with ⟨u, hu, v, hv, huv⟩
    have hsub_le : Projectivization.Subspace.span (σ '' (S : Set (ℙ k V))) ≤
        Projectivization.Subspace.span (σ '' ((insert a S : Finset (ℙ k V)) : Set (ℙ k V))) :=
      Projectivization.Subspace.span_le_span
        (Set.image_mono (by simp [Finset.coe_insert]))
    have ha_mem : σ a ∈ Projectivization.Subspace.span
        (σ '' ((insert a S : Finset (ℙ k V)) : Set (ℙ k V))) :=
      Projectivization.Subspace.subset_span _
        ⟨a, by simp [Finset.coe_insert], rfl⟩
    by_cases hu0 : u = 0
    · rw [hu0, zero_add] at huv
      have hpS : p ∈ Projectivization.Subspace.span (S : Set (ℙ k V)) := by
        rw [← rep_mem_submodule_iff, ← huv]
        exact hv
      exact hsub_le (ih ⟨p, hpS, rfl⟩)
    · by_cases hv0 : v = 0
      · rw [hv0, add_zero] at huv
        have hpa : p = a := by
          rw [Projectivization.submodule_eq] at hu
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (huv ▸ hu)
          have hc0 : c ≠ 0 := by
            rintro rfl
            rw [zero_smul] at hc
            exact p.rep_ne_zero hc.symm
          rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep a]
          exact (Projectivization.mk_eq_mk_iff k p.rep a.rep p.rep_ne_zero a.rep_ne_zero).mpr
            ⟨Units.mk0 c hc0, hc⟩
        subst hpa
        exact ha_mem
      · let q : ℙ k V := Projectivization.mk k v hv0
        have hqS : q ∈ Projectivization.Subspace.span (S : Set (ℙ k V)) :=
          (Projectivization.Subspace.mem_submodule_iff _ hv0).mp hv
        have hp_join : p ∈ Projectivization.joinLine a q := by
          rw [← rep_mem_submodule_iff, Projectivization.submodule_joinLine, ← huv]
          refine Submodule.add_mem_sup hu ?_
          rw [Projectivization.submodule_mk]
          exact Submodule.mem_span_singleton_self v
        have hσp : σ p ∈ Projectivization.joinLine (σ a) (σ q) := hσ a q p hp_join
        have hσq : σ q ∈ Projectivization.Subspace.span
            (σ '' ((insert a S : Finset (ℙ k V)) : Set (ℙ k V))) :=
          hsub_le (ih ⟨q, hqS, rfl⟩)
        exact (Projectivization.joinLine_le_iff.mpr ⟨ha_mem, hσq⟩) hσp

private lemma linearIndepOn_rep_triple {p q r : ℙ k V}
    (hpq : p ≠ q) (hr : r ∉ Projectivization.joinLine p q) :
    LinearIndepOn k id ({p.rep, q.rep, r.rep} : Set V) := by
  have hp0 : p.rep ≠ 0 := p.rep_ne_zero
  have hq_not : q.rep ∉ Submodule.span k (id '' ({p.rep} : Set V)) := by
    intro hmem
    rw [Set.image_id] at hmem
    apply hpq
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact q.rep_ne_zero hc.symm
    rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]
    exact (Projectivization.mk_eq_mk_iff k q.rep p.rep q.rep_ne_zero p.rep_ne_zero).mpr
      ⟨Units.mk0 c hc0, hc⟩ |>.symm
  have hr_not : r.rep ∉ Submodule.span k (id '' ({q.rep, p.rep} : Set V)) := by
    intro hmem
    rw [Set.image_id] at hmem
    apply hr
    rw [← rep_mem_submodule_iff, Projectivization.submodule_joinLine,
      Projectivization.submodule_eq p, Projectivization.submodule_eq q,
      ← Submodule.span_union, Set.singleton_union, Set.pair_comm]
    exact hmem
  have h1 : LinearIndepOn k id ({p.rep} : Set V) :=
    (linearIndepOn_singleton_iff (R := k) (v := id) (i := p.rep)).mpr hp0
  have h2 : LinearIndepOn k id (insert q.rep ({p.rep} : Set V)) :=
    h1.insert hq_not
  have h3 : LinearIndepOn k id (insert r.rep ({q.rep, p.rep} : Set V)) :=
    h2.insert hr_not
  have hset : insert r.rep ({q.rep, p.rep} : Set V) = {p.rep, q.rep, r.rep} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [hset] at h3

/-- **One-Way Collinearity Implies Collineation**: A bijection `σ : ℙ k V ≃ ℙ k' V'` between
projective spaces over fields `k` and `k'` associated to finite-dimensional vector spaces of equal
dimension that maps every triple of distinct collinear points to collinear points is a full
two-way collineation (`Projectivization.IsCollineation σ`). -/
theorem one_way_collinear_isCollineation
    [FiniteDimensional k V]
    (hdim : Module.finrank k V = Module.finrank k' V')
    {σ : ℙ k V ≃ ℙ k' V'}
    (hσ : ∀ p₁ p₂ p₃ : ℙ k V, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      p₁ ∈ Projectivization.joinLine p₂ p₃ →
      σ p₁ ∈ Projectivization.joinLine (σ p₂) (σ p₃)) :
    Projectivization.IsCollineation σ := by
  classical
  have hfwd := one_way_collinear_all hσ
  rw [Projectivization.isCollineation_iff]
  intro p q r
  refine ⟨hfwd p q r, ?_⟩
  contrapose
  intro hr_not
  by_cases hpq : p = q
  · subst hpq
    rw [Projectivization.mem_joinLine_self_iff] at hr_not ⊢
    exact σ.injective.ne hr_not
  · let s : Set V := {p.rep, q.rep, r.rep}
    have hs_li : LinearIndepOn k id s := linearIndepOn_rep_triple hpq hr_not
    let t : Set V := hs_li.extend (Set.subset_univ s)
    have hst : s ⊆ t := hs_li.subset_extend (Set.subset_univ s)
    have ht_li : LinearIndependent k ((↑) : t → V) :=
      (hs_li.linearIndepOn_extend (Set.subset_univ s)).linearIndependent
    have ht_span : Submodule.span k t = ⊤ := by
      have hle : (⊤ : Submodule k V) ≤ Submodule.span k t := by
        rw [← Submodule.span_univ, Submodule.span_le]
        exact hs_li.subset_span_extend (Set.subset_univ s)
      exact top_le_iff.mp hle
    let b : Module.Basis t k V :=
      Module.Basis.mk ht_li (by rw [Subtype.range_coe]; exact le_of_eq ht_span.symm)
    have : Fintype t := FiniteDimensional.fintypeBasisIndex b
    have hcard : Fintype.card t = Module.finrank k V := (Module.finrank_eq_card_basis b).symm
    let pt : t → ℙ k V := fun i ↦ Projectivization.mk k i.1 (ht_li.ne_zero i)
    let P : Finset (ℙ k V) := Finset.univ.image pt
    have hP_coe : (P : Set (ℙ k V)) = Set.range pt := by
      ext x; simp [P]
    have hspanP : Projectivization.Subspace.span (P : Set (ℙ k V)) = ⊤ := by
      apply Projectivization.Subspace.submodule.injective
      rw [hP_coe, Projectivization.Subspace.submodule.map_top,
        Projectivization.Subspace.submodule_span_eq_span_image (Set.range pt)
          (fun x ↦ x.rep) (fun x _ ↦ (Projectivization.submodule_eq x).symm)]
      refine top_le_iff.mp ?_
      rw [← ht_span, Submodule.span_le]
      intro v hv
      have hmem : Projectivization.mk k v (ht_li.ne_zero ⟨v, hv⟩) ∈ Set.range pt :=
        ⟨⟨v, hv⟩, rfl⟩
      have hv_in : v ∈ (Projectivization.mk k v (ht_li.ne_zero ⟨v, hv⟩)).submodule := by
        rw [Projectivization.submodule_mk]
        exact Submodule.mem_span_singleton_self v
      rw [Projectivization.submodule_eq] at hv_in
      have hsub : {(Projectivization.mk k v (ht_li.ne_zero ⟨v, hv⟩)).rep} ⊆
          Projectivization.rep '' Set.range pt :=
        Set.singleton_subset_iff.mpr (Set.mem_image_of_mem Projectivization.rep hmem)
      exact Submodule.span_mono hsub hv_in
    have himg_top : Projectivization.Subspace.span (σ '' (P : Set (ℙ k V))) = ⊤ := by
      have hsub := image_span_finset_subset hfwd P
      rw [hspanP, Projectivization.Subspace.coe_top, Set.image_univ,
        Equiv.range_eq_univ] at hsub
      apply Projectivization.Subspace.submodule.injective
      rw [Projectivization.Subspace.submodule.map_top, eq_top_iff]
      intro v _
      by_cases hv : v = 0
      · subst hv; exact Submodule.zero_mem _
      · have hmem : Projectivization.mk k' v hv ∈
            Projectivization.Subspace.span (σ '' (P : Set (ℙ k V))) := hsub (Set.mem_univ _)
        exact (Projectivization.Subspace.mem_submodule_iff _ hv).mpr hmem
    let w : t → V' := fun i ↦ (σ (pt i)).rep
    have hw_span : Submodule.span k' (Set.range w) = ⊤ := by
      have h1 : σ '' (P : Set (ℙ k V)) = Set.range (fun i : t ↦ σ (pt i)) := by
        rw [hP_coe, ← Set.range_comp]; rfl
      have h2 := congrArg Projectivization.Subspace.submodule himg_top
      rw [h1, Projectivization.Subspace.submodule.map_top,
        Projectivization.Subspace.submodule_span_eq_span_rep, ← Set.range_comp] at h2
      exact h2
    have hw_li : LinearIndependent k' w :=
      linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hw_span.symm)
        (hcard.trans hdim)
    let ip : t := ⟨p.rep, hst (by simp [s])⟩
    let iq : t := ⟨q.rep, hst (by simp [s])⟩
    let ir : t := ⟨r.rep, hst (by simp [s])⟩
    have hpt_p : pt ip = p := Projectivization.mk_rep p
    have hpt_q : pt iq = q := Projectivization.mk_rep q
    have hpt_r : pt ir = r := Projectivization.mk_rep r
    have hir_ne_ip : ir ≠ ip := by
      intro heq
      have : r = p := by rw [← hpt_r, ← hpt_p, heq]
      exact hr_not (this ▸ Projectivization.mem_joinLine_left p q)
    have hir_ne_iq : ir ≠ iq := by
      intro heq
      have : r = q := by rw [← hpt_r, ← hpt_q, heq]
      exact hr_not (this ▸ Projectivization.mem_joinLine_right p q)
    intro hmem
    have hrep : w ir ∈ Submodule.span k' (w '' {ip, iq}) := by
      have hr_in : (σ r).rep ∈ (Projectivization.joinLine (σ p) (σ q)).submodule :=
        rep_mem_submodule_iff.mpr hmem
      rw [Projectivization.submodule_joinLine, Projectivization.submodule_eq (σ p),
        Projectivization.submodule_eq (σ q), ← Submodule.span_union, Set.singleton_union] at hr_in
      simpa only [w, hpt_p, hpt_q, hpt_r, Set.image_pair] using hr_in
    have hnot : ir ∉ ({ip, iq} : Set t) := by
      simp [hir_ne_ip, hir_ne_iq]
    exact (hw_li.notMem_span_image hnot) hrep

end OneWayCollineation

section ClassicalFundamentalTheorem

variable {k k' V V' : Type*} [Field k] [Field k']
variable [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k' V']

/-- Scaling a semilinear equivalence `f : V ≃ₛₗ[μ.toRingHom] V'` on the domain by a nonzero
scalar `α : k` produces another semilinear equivalence with respect to the same field
isomorphism `μ`. -/
def smulSemilinearEquiv (μ : k ≃+* k') (f : V ≃ₛₗ[μ.toRingHom] V') {α : k} (hα : α ≠ 0) :
    V ≃ₛₗ[μ.toRingHom] V' where
  toFun x := f (α • x)
  invFun y := α⁻¹ • f.symm y
  left_inv x := by dsimp only; rw [f.symm_apply_apply, inv_smul_smul₀ hα]
  right_inv y := by dsimp only; rw [smul_inv_smul₀ hα, f.apply_symm_apply]
  map_add' x y := by rw [smul_add, map_add]
  map_smul' c x := by rw [smul_comm α c x, f.map_smulₛₗ]

/-- Unfolding lemma for `smulSemilinearEquiv`. -/
@[simp] theorem smulSemilinearEquiv_apply (μ : k ≃+* k') (f : V ≃ₛₗ[μ.toRingHom] V')
    {α : k} (hα : α ≠ 0) (x : V) :
    smulSemilinearEquiv μ f hα x = f (α • x) := by rfl

/-- Unfolding lemma for the inverse of `smulSemilinearEquiv`. -/
@[simp] theorem smulSemilinearEquiv_symm_apply (μ : k ≃+* k') (f : V ≃ₛₗ[μ.toRingHom] V')
    {α : k} (hα : α ≠ 0) (y : V') :
    (smulSemilinearEquiv μ f hα).symm y = α⁻¹ • f.symm y := by rfl

/-- **Classical Fundamental Theorem of Projective Geometry — Existence**: Every bijection
`σ : ℙ k V ≃ ℙ k' V'` between equal-dimensional finite-dimensional projective spaces of
vector-space dimension `n ≥ 3` that preserves collinearity of distinct triples is induced by a
field isomorphism `μ : k ≃+* k'` and a semilinear equivalence `f : V ≃ₛₗ[μ.toRingHom] V'`. -/
theorem thm_classfund
    [FiniteDimensional k V]
    (hdim : Module.finrank k V = Module.finrank k' V')
    (h3 : 3 ≤ Module.finrank k V)
    {σ : ℙ k V ≃ ℙ k' V'}
    (hσ : ∀ p₁ p₂ p₃ : ℙ k V, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      p₁ ∈ Projectivization.joinLine p₂ p₃ →
      σ p₁ ∈ Projectivization.joinLine (σ p₂) (σ p₃)) :
    ∃ (μ : k ≃+* k') (f : V ≃ₛₗ[μ.toRingHom] V'),
      ∀ p : ℙ k V, σ p = Projectivization.semilinearMapEquiv f p := by
  have hcol : Projectivization.IsCollineation σ :=
    one_way_collinear_isCollineation hdim hσ
  have hrank : 3 ≤ Module.rank k V := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast h3
  exact hcol.exists_semilinearEquiv_apply hrank

/-- **Classical Fundamental Theorem of Projective Geometry — Uniqueness**: If two semilinear
equivalences `(μ₁, f₁)` and `(μ₂, f₂)` induce the same projective map `σ : ℙ k V ≃ ℙ k' V'` with
`3 ≤ Module.finrank k V`, then there exists a nonzero scalar `α : k` such that
`f₂ x = f₁ (α • x)` for all `x : V` and `μ₂ x = μ₁ (α * x * α⁻¹)` for all `x : k`. -/
theorem thm_classfund_unique
    [FiniteDimensional k V]
    (h3 : 3 ≤ Module.finrank k V)
    {σ : ℙ k V ≃ ℙ k' V'}
    {μ₁ μ₂ : k ≃+* k'}
    {f₁ : V ≃ₛₗ[μ₁.toRingHom] V'} {f₂ : V ≃ₛₗ[μ₂.toRingHom] V'}
    (h₁ : ∀ p : ℙ k V, σ p = Projectivization.semilinearMapEquiv f₁ p)
    (h₂ : ∀ p : ℙ k V, σ p = Projectivization.semilinearMapEquiv f₂ p) :
    ∃ α : k, α ≠ 0 ∧ (∀ x : V, f₂ x = f₁ (α • x)) ∧
      (∀ x : k, μ₂ x = μ₁ (α * x * α⁻¹)) := by
  have hrank : 2 ≤ Module.rank k V := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (le_trans (by decide : 2 ≤ 3) h3)
  have heq : ∀ p : ℙ k V,
      Projectivization.semilinearMapEquiv f₁ p = Projectivization.semilinearMapEquiv f₂ p :=
    fun p ↦ (h₁ p).symm.trans (h₂ p)
  obtain ⟨hμ, u, hu, _⟩ :=
    Projectivization.eq_units_smul_of_semilinearMapEquiv_eq hrank heq
  refine ⟨μ₁.symm (u : k'), ?_, ?_, ?_⟩
  · intro hz
    have h0 := congrArg μ₁ hz
    simp only [RingEquiv.apply_symm_apply, map_zero] at h0
    exact u.ne_zero h0
  · intro x
    rw [hu x, f₁.map_smulₛₗ]
    simp
  · intro x
    have hμ_app : μ₁ x = μ₂ x := congrArg (fun φ : k →+* k' ↦ φ x) hμ
    have hα0 : μ₁.symm (u : k') ≠ 0 := by
      intro hz
      have h0 := congrArg μ₁ hz
      simp only [RingEquiv.apply_symm_apply, map_zero] at h0
      exact u.ne_zero h0
    rw [mul_right_comm, mul_inv_cancel₀ hα0, one_mul, hμ_app]

/-- **Classical Fundamental Theorem of Projective Geometry — Scalar Invariance**: For any nonzero
`α : k`, scaling `f` by `α` on the domain yields a semilinear equivalence with respect to `μ` that
induces the exact same projective map as `f`. -/
theorem thm_classfund_smul (μ : k ≃+* k') (f : V ≃ₛₗ[μ.toRingHom] V') {α : k} (hα : α ≠ 0) :
    ∃ g : V ≃ₛₗ[μ.toRingHom] V',
      (∀ x : V, g x = f (α • x)) ∧
      (∀ p : ℙ k V, Projectivization.semilinearMapEquiv g p =
        Projectivization.semilinearMapEquiv f p) := by
  refine ⟨smulSemilinearEquiv μ f hα, fun _ ↦ rfl, fun p ↦ ?_⟩
  induction p using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.semilinearMapEquiv_mk, Projectivization.semilinearMapEquiv_mk]
    simp only [smulSemilinearEquiv_apply, f.map_smulₛₗ]
    have hμα : μ α ≠ 0 := fun h ↦ hα (μ.injective (h.trans (map_zero μ).symm))
    exact (Projectivization.mk_eq_mk_iff k' _ _ _ _).mpr ⟨Units.mk0 (μ α) hμα, rfl⟩

end ClassicalFundamentalTheorem

section ProjectiveGroups

variable (k V : Type*) [Field k] [AddCommGroup V] [Module k V]

/-- The group `Aut(ℙ k V)` of collineations of the projective space `ℙ k V`. -/
@[ext]
structure CollineationAut where
  /-- The underlying permutation of `ℙ k V`. -/
  toEquiv : Equiv.Perm (ℙ k V)
  /-- Proof that the permutation is a collineation. -/
  isCollineation : Projectivization.IsCollineation toEquiv

variable {k V}

instance CollineationAut.instGroup : Group (CollineationAut k V) where
  mul g₁ g₂ := ⟨g₁.toEquiv * g₂.toEquiv, g₂.isCollineation.trans g₁.isCollineation⟩
  one := ⟨1, Projectivization.IsCollineation.refl⟩
  inv g := ⟨g.toEquiv⁻¹, g.isCollineation.symm⟩
  mul_assoc _ _ _ := CollineationAut.ext (mul_assoc _ _ _)
  one_mul _ := CollineationAut.ext (one_mul _)
  mul_one _ := CollineationAut.ext (mul_one _)
  inv_mul_cancel _ := CollineationAut.ext (inv_mul_cancel _)

/-- Multiplication in `CollineationAut` acts on underlying permutations by multiplication. -/
@[simp] theorem CollineationAut.toEquiv_mul (g₁ g₂ : CollineationAut k V) :
    (g₁ * g₂).toEquiv = g₁.toEquiv * g₂.toEquiv := by rfl

/-- The identity of `CollineationAut` has underlying permutation `1`. -/
@[simp] theorem CollineationAut.toEquiv_one :
    (1 : CollineationAut k V).toEquiv = 1 := by rfl

/-- Inversion in `CollineationAut` is inversion of the underlying permutation. -/
@[simp] theorem CollineationAut.toEquiv_inv (g : CollineationAut k V) :
    g⁻¹.toEquiv = g.toEquiv⁻¹ := by rfl

variable (k V)

/-- The group `π(V)` of semilinear automorphisms of `V` over `k`, consisting of pairs `(μ, f)`
with `μ : k ≃+* k` and `f : V ≃ₛₗ[μ.toRingHom] V`. -/
structure SemilinearAut where
  /-- The underlying field automorphism `μ : k ≃+* k`. -/
  ringEquiv : k ≃+* k
  /-- The underlying semilinear automorphism `V ≃ₛₗ[μ.toRingHom] V`. -/
  linearEquiv : V ≃ₛₗ[ringEquiv.toRingHom] V

variable {k V}

/-- Extensionality for `SemilinearAut`: two semilinear automorphisms are equal if their field
automorphisms and underlying maps on `V` agree. -/
@[ext]
theorem SemilinearAut.ext {g₁ g₂ : SemilinearAut k V}
    (hμ : g₁.ringEquiv = g₂.ringEquiv)
    (hf : ∀ x : V, g₁.linearEquiv x = g₂.linearEquiv x) : g₁ = g₂ := by
  cases g₁; cases g₂
  dsimp only at hμ hf
  subst hμ
  congr
  exact LinearEquiv.ext hf

/-- Composition of semilinear automorphisms `(g₁, g₂) ↦ g₁ ∘ g₂`. -/
def SemilinearAut.comp (g₁ g₂ : SemilinearAut k V) : SemilinearAut k V :=
  ⟨g₂.ringEquiv.trans g₁.ringEquiv,
    { toFun := fun x ↦ g₁.linearEquiv (g₂.linearEquiv x)
      invFun := fun y ↦ g₂.linearEquiv.symm (g₁.linearEquiv.symm y)
      left_inv := fun x ↦ by
        dsimp only; rw [g₁.linearEquiv.symm_apply_apply, g₂.linearEquiv.symm_apply_apply]
      right_inv := fun y ↦ by
        dsimp only; rw [g₂.linearEquiv.apply_symm_apply, g₁.linearEquiv.apply_symm_apply]
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [g₂.linearEquiv.map_smulₛₗ, g₁.linearEquiv.map_smulₛₗ]; rfl }⟩

/-- The field automorphism of `SemilinearAut.comp g₁ g₂` is `g₂.ringEquiv.trans g₁.ringEquiv`. -/
@[simp] theorem SemilinearAut.comp_ringEquiv (g₁ g₂ : SemilinearAut k V) :
    (SemilinearAut.comp g₁ g₂).ringEquiv = g₂.ringEquiv.trans g₁.ringEquiv := by rfl

/-- The underlying map of `SemilinearAut.comp g₁ g₂` is function composition. -/
@[simp] theorem SemilinearAut.comp_linearEquiv_apply (g₁ g₂ : SemilinearAut k V) (x : V) :
    (SemilinearAut.comp g₁ g₂).linearEquiv x = g₁.linearEquiv (g₂.linearEquiv x) := by rfl

instance SemilinearAut.instGroup : Group (SemilinearAut k V) where
  mul := SemilinearAut.comp
  one := ⟨RingEquiv.refl k, LinearEquiv.refl k V⟩
  inv g := ⟨g.ringEquiv.symm, g.linearEquiv.symm⟩
  mul_assoc g₁ g₂ g₃ := SemilinearAut.ext
    (by
      change ((g₁.comp g₂).comp g₃).ringEquiv = (g₁.comp (g₂.comp g₃)).ringEquiv
      ext c; simp [SemilinearAut.comp_ringEquiv])
    (fun x ↦ by
      change ((g₁.comp g₂).comp g₃).linearEquiv x = (g₁.comp (g₂.comp g₃)).linearEquiv x
      repeat rw [SemilinearAut.comp_linearEquiv_apply])
  one_mul g := SemilinearAut.ext
    (by
      change (SemilinearAut.comp ⟨RingEquiv.refl k, LinearEquiv.refl k V⟩ g).ringEquiv = _
      ext c; simp [SemilinearAut.comp_ringEquiv])
    (fun x ↦ by
      change (SemilinearAut.comp ⟨RingEquiv.refl k, LinearEquiv.refl k V⟩ g).linearEquiv x = _
      rw [SemilinearAut.comp_linearEquiv_apply]; rfl)
  mul_one g := SemilinearAut.ext
    (by
      change (SemilinearAut.comp g ⟨RingEquiv.refl k, LinearEquiv.refl k V⟩).ringEquiv = _
      ext c; simp [SemilinearAut.comp_ringEquiv])
    (fun x ↦ by
      change (SemilinearAut.comp g ⟨RingEquiv.refl k, LinearEquiv.refl k V⟩).linearEquiv x = _
      rw [SemilinearAut.comp_linearEquiv_apply]; rfl)
  inv_mul_cancel g := SemilinearAut.ext
    (by
      change (SemilinearAut.comp ⟨g.ringEquiv.symm, g.linearEquiv.symm⟩ g).ringEquiv = _
      ext c; rw [SemilinearAut.comp_ringEquiv]; exact g.ringEquiv.symm_apply_apply c)
    (fun x ↦ by
      change (SemilinearAut.comp ⟨g.ringEquiv.symm, g.linearEquiv.symm⟩ g).linearEquiv x = _
      rw [SemilinearAut.comp_linearEquiv_apply]; exact g.linearEquiv.symm_apply_apply x)

/-- The field automorphism of a product in `SemilinearAut` is the reverse composition. -/
@[simp] theorem SemilinearAut.ringEquiv_mul (g₁ g₂ : SemilinearAut k V) :
    (g₁ * g₂).ringEquiv = g₂.ringEquiv.trans g₁.ringEquiv := by rfl

/-- The underlying map of a product in `SemilinearAut` is function composition. -/
@[simp] theorem SemilinearAut.linearEquiv_mul_apply (g₁ g₂ : SemilinearAut k V) (x : V) :
    (g₁ * g₂).linearEquiv x = g₁.linearEquiv (g₂.linearEquiv x) := by rfl

/-- The identity of `SemilinearAut` has trivial field automorphism. -/
@[simp] theorem SemilinearAut.ringEquiv_one :
    (1 : SemilinearAut k V).ringEquiv = RingEquiv.refl k := by rfl

/-- The identity of `SemilinearAut` acts as the identity on `V`. -/
@[simp] theorem SemilinearAut.linearEquiv_one_apply (x : V) :
    (1 : SemilinearAut k V).linearEquiv x = x := by rfl

/-- The inverse in `SemilinearAut` has the inverse field automorphism. -/
@[simp] theorem SemilinearAut.ringEquiv_inv (g : SemilinearAut k V) :
    g⁻¹.ringEquiv = g.ringEquiv.symm := by rfl

/-- The inverse in `SemilinearAut` acts as the inverse map on `V`. -/
@[simp] theorem SemilinearAut.linearEquiv_inv_apply (g : SemilinearAut k V) (x : V) :
    g⁻¹.linearEquiv x = g.linearEquiv.symm x := by rfl

variable (k V)

/-- The group homomorphism `kˣ →* SemilinearAut k V` sending a nonzero scalar `u` to the
homothety `x ↦ u • x`. -/
def scalarAut : kˣ →* SemilinearAut k V where
  toFun u := ⟨RingEquiv.refl k,
    { toFun := fun x ↦ (u : k) • x
      invFun := fun x ↦ (u⁻¹ : kˣ) • x
      left_inv := fun x ↦ by simp [Units.smul_def, smul_smul]
      right_inv := fun x ↦ by simp [Units.smul_def, smul_smul]
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun c x ↦ smul_comm (u : k) c x }⟩
  map_one' := SemilinearAut.ext (by simp) fun x ↦ by
    rw [SemilinearAut.linearEquiv_one_apply]; exact one_smul k x
  map_mul' u v := SemilinearAut.ext (by ext; simp) fun x ↦ by
    rw [SemilinearAut.linearEquiv_mul_apply]; exact mul_smul (u : k) (v : k) x

/-- The field automorphism of `scalarAut k V u` is `RingEquiv.refl k`. -/
@[simp] theorem scalarAut_ringEquiv (u : kˣ) :
    (scalarAut k V u).ringEquiv = RingEquiv.refl k := by rfl

/-- The linear map of `scalarAut k V u` scales every vector by `u`. -/
@[simp] theorem scalarAut_linearEquiv_apply (u : kˣ) (x : V) :
    (scalarAut k V u).linearEquiv x = (u : k) • x := by rfl

/-- The normal subgroup of `SemilinearAut k V` consisting of nonzero scalar homotheties. -/
def scalarSubgroup : Subgroup (SemilinearAut k V) := (scalarAut k V).range

/-- Unfolding lemma for `scalarSubgroup`. -/
theorem scalarSubgroup_def : scalarSubgroup k V = (scalarAut k V).range := by rfl

/-- Membership characterization for `scalarSubgroup k V`. -/
@[simp] theorem mem_scalarSubgroup_iff {g : SemilinearAut k V} :
    g ∈ scalarSubgroup k V ↔ ∃ u : kˣ, scalarAut k V u = g := by rfl

instance scalarSubgroup.instNormal : (scalarSubgroup k V).Normal where
  conj_mem h hh g := by
    rcases hh with ⟨u, rfl⟩
    refine ⟨Units.map g.ringEquiv.toMonoidHom u, SemilinearAut.ext (by ext c; simp) fun x ↦ ?_⟩
    simp only [scalarAut_linearEquiv_apply, SemilinearAut.linearEquiv_mul_apply,
      SemilinearAut.linearEquiv_inv_apply, Units.coe_map]
    rw [g.linearEquiv.map_smulₛₗ, g.linearEquiv.apply_symm_apply]
    rfl

/-- When `V` is nontrivial, `scalarAut k V` is injective and identifies `kˣ` with
`scalarSubgroup k V`. -/
noncomputable def scalarAutEquiv [Nontrivial V] : kˣ ≃* scalarSubgroup k V :=
  MulEquiv.ofBijective (scalarAut k V).rangeRestrict <| by
    refine ⟨?_, (scalarAut k V).rangeRestrict_surjective⟩
    intro u v huv
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hval := congrArg (fun g : scalarSubgroup k V ↦ g.1.linearEquiv x) huv
    change (scalarAut k V u).linearEquiv x = (scalarAut k V v).linearEquiv x at hval
    simp only [scalarAut_linearEquiv_apply] at hval
    exact Units.ext (smul_left_injective k hx hval)

/-- Underlying semilinear automorphism of `scalarAutEquiv k V u`. -/
@[simp] theorem scalarAutEquiv_coe [Nontrivial V] (u : kˣ) :
    ((scalarAutEquiv k V u : scalarSubgroup k V) : SemilinearAut k V) = scalarAut k V u := by rfl

/-- The projective semilinear automorphism group `Pπ(V) = π(V) ⧸ kˣ`. -/
abbrev ProjectiveSemilinearAut : Type _ :=
  SemilinearAut k V ⧸ scalarSubgroup k V

/-- The canonical group homomorphism `π(V) →* Aut(ℙ k V)` sending a semilinear automorphism
to the collineation it induces on projective space. -/
def toCollineationAut : SemilinearAut k V →* CollineationAut k V where
  toFun g := ⟨Projectivization.semilinearMapEquiv g.linearEquiv,
    Projectivization.IsCollineation.semilinearMapEquiv g.linearEquiv⟩
  map_one' := by
    apply CollineationAut.ext
    exact Projectivization.semilinearMapEquiv_refl (K := k) (V := V)
  map_mul' g₁ g₂ := by
    apply CollineationAut.ext
    ext p
    induction p using Projectivization.ind with
    | h v hv =>
      simp only [CollineationAut.toEquiv_mul, Equiv.Perm.mul_apply,
        Projectivization.semilinearMapEquiv_mk, SemilinearAut.linearEquiv_mul_apply]

/-- Action of `toCollineationAut` on the underlying equivalence. -/
@[simp] theorem toCollineationAut_toEquiv (g : SemilinearAut k V) :
    (toCollineationAut k V g).toEquiv = Projectivization.semilinearMapEquiv g.linearEquiv := by
  rfl

/-- For `2 ≤ Module.rank k V`, the kernel of `toCollineationAut k V` is `scalarSubgroup k V`. -/
theorem ker_toCollineationAut (h2 : 2 ≤ Module.rank k V) :
    (toCollineationAut k V).ker = scalarSubgroup k V := by
  ext g
  rw [MonoidHom.mem_ker, mem_scalarSubgroup_iff]
  constructor
  · intro hg
    have heq : ∀ p : ℙ k V,
        Projectivization.semilinearMapEquiv (LinearEquiv.refl k V) p =
        Projectivization.semilinearMapEquiv g.linearEquiv p := fun p ↦ by
      have h := congrArg (fun c : CollineationAut k V ↦ c.toEquiv p) hg
      simpa [Projectivization.semilinearMapEquiv_refl] using h.symm
    obtain ⟨hμ, u, hu, _⟩ :=
      Projectivization.eq_units_smul_of_semilinearMapEquiv_eq h2 heq
    refine ⟨u, SemilinearAut.ext ?_ ?_⟩
    · ext c
      rw [scalarAut_ringEquiv]
      exact congrArg (fun φ : k →+* k ↦ φ c) hμ
    · intro x
      rw [scalarAut_linearEquiv_apply]
      exact (hu x).symm
  · rintro ⟨u, rfl⟩
    apply CollineationAut.ext
    ext p
    induction p using Projectivization.ind with
    | h v hv =>
      simp only [toCollineationAut_toEquiv, Projectivization.semilinearMapEquiv_mk,
        scalarAut_linearEquiv_apply, CollineationAut.toEquiv_one, Equiv.Perm.one_apply]
      exact (Projectivization.mk_eq_mk_iff k _ _ _ _).mpr ⟨u, rfl⟩

/-- For `3 ≤ Module.rank k V`, `toCollineationAut k V` is surjective. -/
theorem surjective_toCollineationAut (h3 : 3 ≤ Module.rank k V) :
    Function.Surjective (toCollineationAut k V) := by
  intro σ
  obtain ⟨μ, f, hf⟩ := σ.isCollineation.exists_semilinearEquiv h3
  exact ⟨⟨μ, f⟩, CollineationAut.ext hf.symm⟩

/-- General version of the alternate Fundamental Theorem of Projective Geometry:
when `3 ≤ Module.rank k V`, the collineation group `Aut(ℙ k V)` is isomorphic to `Pπ(V)`. -/
noncomputable def collineationAutEquivProjectiveSemilinearAut (h3 : 3 ≤ Module.rank k V) :
    CollineationAut k V ≃* ProjectiveSemilinearAut k V :=
  ((QuotientGroup.quotientMulEquivOfEq
      (ker_toCollineationAut k V (le_trans (by norm_num) h3))).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective (toCollineationAut k V)
      (surjective_toCollineationAut k V h3))).symm

/-- The inverse of `collineationAutEquivProjectiveSemilinearAut` maps the coset of `g` to
`toCollineationAut k V g`. -/
@[simp] theorem collineationAutEquivProjectiveSemilinearAut_symm_mk (h3 : 3 ≤ Module.rank k V)
    (g : SemilinearAut k V) :
    (collineationAutEquivProjectiveSemilinearAut k V h3).symm
        (QuotientGroup.mk g) = toCollineationAut k V g := by
  rfl

end ProjectiveGroups

/-- **Alternate Fundamental Theorem of Projective Geometry**: For any field `k` and `n ≥ 3`, the
group of collineations `Aut(ℙ k (Fin n → k))` is isomorphic to the projective semilinear
automorphism group `Pπ(kⁿ)`. -/
noncomputable def thm_alternatefund (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    CollineationAut k (Fin n → k) ≃* ProjectiveSemilinearAut k (Fin n → k) :=
  collineationAutEquivProjectiveSemilinearAut k (Fin n → k) (by
    rw [rank_fun', Fintype.card_fin]
    exact_mod_cast hn)

/-- The inverse of `thm_alternatefund` maps the coset of `g` to
`toCollineationAut k (Fin n → k) g`. -/
@[simp] theorem thm_alternatefund_symm_mk (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n)
    (g : SemilinearAut k (Fin n → k)) :
    (thm_alternatefund k hn).symm (QuotientGroup.mk g) =
      toCollineationAut k (Fin n → k) g := by
  rfl

end Papers.arxiv_2108_01918
