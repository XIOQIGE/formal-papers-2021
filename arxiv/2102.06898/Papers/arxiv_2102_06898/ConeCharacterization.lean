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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Papers.arxiv_2102_06898.Barycenter
public import Papers.arxiv_2102_06898.EfficientEmbedding
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
public import Papers.arxiv_2102_06898.PositiveCone

/-!
# Algebraic Closure, Weak Topology, and Cone Characterizations

This module formalizes algebraic closure (`IsAlgebraicallyClosed`), the weak topology
`σ(V, V*)` (`weakTopology`), and Proposition `\ref{p:cone}` (i)–(iii) of McCarthy, Mikkola, and
Thomas (`arXiv:2102.06898v1`, Section 4.2.1 and Appendix C.1):
1. Equivalence between mixture independence and linear independence of differences, and equality
   between mixture dimension (`mixDim M`) and vector-space dimension (`Module.rank ℝ V`).
2. Equivalence between mixture continuity (`MC`) and algebraic closure of the positive cone `C`.
3. Equivalence between existence of a mixture-preserving multi-representation (`MR`) and weak
   closure of `C`.

## Main declarations

* `IsAlgebraicallyClosed`: algebraic closure of a subset `S ⊆ V`.
* `dualEvalPairing`, `weakTopology`: canonical evaluation pairing `V × V* → ℝ` and weak topology
  `σ(V, V*)`.
* `cardSubOne_eq_rank_of_maximal`, `lift_mixDim_eq_lift_rank`, `mixDim_eq_rank`,
  `cardSubOne_eq_mixDim_of_maximal`: Proposition `\ref{p:cone}` (i) and dimension independence.
* `isMixtureContinuous_iff_isAlgebraicallyClosed`: Proposition `\ref{p:cone}` (ii).
* `hasMultiRep_iff_isWeaklyClosed`: Proposition `\ref{p:cone}` (iii).

## Source correspondence

* `main.tex`:
  * Section 4.2.1 & Appendix C.1 (lines 1641–1667, 2855–2991): `IsAlgebraicallyClosed`,
    `weakTopology`, and Proposition `\ref{p:cone}` (`p:cone:dim`, `p:cone:MC`,
    `p:cone:MR`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval

universe u v

section ConeProps

/-- Algebraic closure of a subset `S` of a real vector space `V`: `v ∈ S` whenever
`(v, w] = {(1 - α) • v + α • w | α ∈ (0, 1]} ⊆ S`. -/
def IsAlgebraicallyClosed {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) : Prop :=
  ∀ v w : V, (∀ α : ℝ, 0 < α → α ≤ 1 → (1 - α) • v + α • w ∈ S) → v ∈ S

theorem isAlgebraicallyClosed_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) :
    IsAlgebraicallyClosed S ↔
      ∀ v w : V, (∀ α : ℝ, 0 < α → α ≤ 1 → (1 - α) • v + α • w ∈ S) → v ∈ S :=
  Iff.rfl

/-- Canonical evaluation bilinear pairing `V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ`. -/
def dualEvalPairing (V : Type*) [AddCommGroup V] [Module ℝ V] :
    V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.id (R := ℝ) (M := V →ₗ[ℝ] ℝ)).flip

@[simp]
theorem dualEvalPairing_apply (V : Type*) [AddCommGroup V] [Module ℝ V]
    (v : V) (L : V →ₗ[ℝ] ℝ) :
    dualEvalPairing V v L = L v :=
  rfl

/-- The weak topology `σ(V, V*)` on a real vector space `V`. -/
@[instance_reducible]
def weakTopology (V : Type*) [AddCommGroup V] [Module ℝ V] : TopologicalSpace V :=
  WeakBilin.instTopologicalSpace (dualEvalPairing V)

private theorem linearIndependent_sub_iff_mixtureIndependent
    {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]
    (e : EfficientEmbedding M V) (A : Set M) {a₀ : M} (ha₀ : a₀ ∈ A) :
    LinearIndependent ℝ (fun a : ↑(A \ {a₀}) ↦ e a.1 - e a₀) ↔ MixtureIndependent A := by
  classical
  let φ : ↑(A \ {a₀}) → V := fun a ↦ e a.1 - e a₀
  constructor
  · intro hli
    rw [mixtureIndependent_iff]
    intro A₁ A₂ h₁ h₂ h₁A h₂A hdisj
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨p₁, hp₁_sub, rfl⟩ := MixtureSpace.exists_stdSimplex_of_mem_mixtureSpan h₁ hz₁
    obtain ⟨p₂, hp₂_sub, hbar_eq⟩ := MixtureSpace.exists_stdSimplex_of_mem_mixtureSpan h₂ hz₂
    let _ := MixtureSpace.ofModule (V := V)
    let _ := MixtureSpace.isModuleMixtureSpace_ofModule V
    have he_val : e (MixtureSpace.barycenter p₁) = e (MixtureSpace.barycenter p₂) :=
      congrArg e hbar_eq.symm
    change e.toMixtureHom (MixtureSpace.barycenter p₁) =
      e.toMixtureHom (MixtureSpace.barycenter p₂) at he_val
    rw [MixtureSpace.map_barycenter e.toMixtureHom p₁,
      MixtureSpace.map_barycenter e.toMixtureHom p₂] at he_val
    simp only [EfficientEmbedding.toMixtureHom_apply] at he_val
    have hsum_sub : p₁.weights.sum (fun x r ↦ r • (e x - e a₀)) =
        p₂.weights.sum (fun x r ↦ r • (e x - e a₀)) := by
      simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hs1 : p₁.weights.sum (fun _ r ↦ r) = 1 := p₁.total
      have hs2 : p₂.weights.sum (fun _ r ↦ r) = 1 := p₂.total
      change (p₁.weights.sum fun x r ↦ r • e x) - (p₁.weights.sum fun _ r ↦ r) • e a₀ =
        (p₂.weights.sum fun x r ↦ r • e x) - (p₂.weights.sum fun _ r ↦ r) • e a₀
      rw [hs1, hs2]
      exact sub_left_inj.mpr he_val
    let s₁ : Finset ↑(A \ {a₀}) := p₁.weights.support.subtype (fun x ↦ x ∈ A \ {a₀})
    let s₂ : Finset ↑(A \ {a₀}) := p₂.weights.support.subtype (fun x ↦ x ∈ A \ {a₀})
    have hs₁ :
        ∑ i ∈ s₁, p₁.weights i.1 • φ i = p₁.weights.sum (fun x r ↦ r • (e x - e a₀)) := by
      have hsub : (∑ i ∈ s₁, p₁.weights i.1 • φ i) =
          ∑ x ∈ p₁.weights.support.filter (fun x ↦ x ∈ A \ {a₀}),
            p₁.weights x • (e x - e a₀) :=
        Finset.sum_subtype_eq_sum_filter (fun x ↦ p₁.weights x • (e x - e a₀))
      rw [hsub]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxf ↦ ?_
      rw [Finset.mem_filter, not_and] at hxf
      by_cases hxa₀ : x = a₀
      · subst hxa₀
        simp
      · exact False.elim (hxf hx ⟨h₁A (hp₁_sub hx), hxa₀⟩)
    have hs₂ :
        ∑ i ∈ s₂, p₂.weights i.1 • φ i = p₂.weights.sum (fun x r ↦ r • (e x - e a₀)) := by
      have hsub : (∑ i ∈ s₂, p₂.weights i.1 • φ i) =
          ∑ x ∈ p₂.weights.support.filter (fun x ↦ x ∈ A \ {a₀}),
            p₂.weights x • (e x - e a₀) :=
        Finset.sum_subtype_eq_sum_filter (fun x ↦ p₂.weights x • (e x - e a₀))
      rw [hsub]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxf ↦ ?_
      rw [Finset.mem_filter, not_and] at hxf
      by_cases hxa₀ : x = a₀
      · subst hxa₀
        simp
      · exact False.elim (hxf hx ⟨h₂A (hp₂_sub hx), hxa₀⟩)
    have hdisj_s : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_left]
      rintro ⟨x, hx⟩ hx1 hx2
      rw [Finset.mem_subtype, Finsupp.mem_support_iff] at hx1 hx2
      exact Set.disjoint_left.mp hdisj
        (hp₁_sub (Finsupp.mem_support_iff.mpr hx1))
        (hp₂_sub (Finsupp.mem_support_iff.mpr hx2))
    let g : ↑(A \ {a₀}) → ℝ :=
      fun i ↦ if i ∈ s₁ then p₁.weights i.1 else -p₂.weights i.1
    have hsum_zero : ∑ i ∈ s₁ ∪ s₂, g i • φ i = 0 := by
      rw [Finset.sum_union hdisj_s]
      have hg1 : ∑ i ∈ s₁, g i • φ i = ∑ i ∈ s₁, p₁.weights i.1 • φ i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [g, hi]
      have hg2 : ∑ i ∈ s₂, g i • φ i = - ∑ i ∈ s₂, p₂.weights i.1 • φ i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : i ∉ s₁ := Finset.disjoint_right.mp hdisj_s hi
        simp [g, hi1, neg_smul]
      have hadd :
          (∑ i ∈ s₁, p₁.weights i.1 • φ i) + (- ∑ i ∈ s₂, p₂.weights i.1 • φ i) = 0 := by
        rw [hs₁, hs₂, hsum_sub, add_neg_cancel]
      rw [hg1, hg2, hadd]
    have hg_zero := linearIndependent_iff'.mp hli (s₁ ∪ s₂) g hsum_zero
    by_cases ha1 : a₀ ∈ A₁
    · have ha2 : a₀ ∉ A₂ := Set.disjoint_left.mp hdisj ha1
      obtain ⟨y, hy⟩ := p₂.support_weights_nonempty
      have hyA2 : y ∈ A₂ := hp₂_sub hy
      have hya₀ : y ≠ a₀ := fun h ↦ ha2 (h ▸ hyA2)
      let j : ↑(A \ {a₀}) := ⟨y, h₂A hyA2, hya₀⟩
      have hj2 : j ∈ s₂ := Finset.mem_subtype.mpr hy
      have hj1 : j ∉ s₁ := Finset.disjoint_right.mp hdisj_s hj2
      have hgj : g j = 0 := hg_zero j (Finset.mem_union_right _ hj2)
      have hp2y : p₂.weights y = 0 := by
        dsimp [g] at hgj
        split_ifs at hgj
        exact neg_eq_zero.mp hgj
      exact (Finsupp.mem_support_iff.mp hy) hp2y
    · obtain ⟨x, hx⟩ := p₁.support_weights_nonempty
      have hxA1 : x ∈ A₁ := hp₁_sub hx
      have hxa₀ : x ≠ a₀ := fun h ↦ ha1 (h ▸ hxA1)
      let i : ↑(A \ {a₀}) := ⟨x, h₁A hxA1, hxa₀⟩
      have hi1 : i ∈ s₁ := Finset.mem_subtype.mpr hx
      have hgi : g i = 0 := hg_zero i (Finset.mem_union_left _ hi1)
      have hp1x : p₁.weights x = 0 := by
        dsimp [g] at hgi
        split_ifs at hgi
        exact hgi
      exact (Finsupp.mem_support_iff.mp hx) hp1x
  · intro hAind
    rw [linearIndependent_iff']
    intro s g hsum
    by_contra! hne_ex
    rcases hne_ex with ⟨i₀, hi₀, hgi₀⟩
    let sPos : Finset ↑(A \ {a₀}) := s.filter (fun i ↦ 0 < g i)
    let sNeg : Finset ↑(A \ {a₀}) := s.filter (fun i ↦ g i < 0)
    have hdisj_pn : Disjoint sPos sNeg := by
      rw [Finset.disjoint_left]
      intro i hp hn
      rw [Finset.mem_filter] at hp hn
      linarith
    have hsum_split : ∑ i ∈ sPos, g i • φ i = ∑ i ∈ sNeg, (-g i) • φ i := by
      have hunion : sPos ∪ sNeg = s.filter (fun i ↦ g i ≠ 0) := by
        ext i
        simp only [sPos, sNeg, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hi, hp⟩ | ⟨hi, hn⟩)
          · exact ⟨hi, hp.ne'⟩
          · exact ⟨hi, hn.ne⟩
        · rintro ⟨hi, hne⟩
          rcases lt_trichotomy (g i) 0 with hn | hz | hp
          · exact Or.inr ⟨hi, hn⟩
          · exact False.elim (hne hz)
          · exact Or.inl ⟨hi, hp⟩
      have hsf : ∑ i ∈ sPos ∪ sNeg, g i • φ i = 0 := by
        rw [hunion, Finset.sum_filter]
        trans ∑ i ∈ s, g i • φ i
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with h
          · rfl
          · have hgi0 : g i = 0 := not_not.mp h
            rw [hgi0, zero_smul]
        · exact hsum
      rw [Finset.sum_union hdisj_pn] at hsf
      have hneg : ∑ i ∈ sNeg, (-g i) • φ i = - ∑ i ∈ sNeg, g i • φ i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ neg_smul _ _
      rw [hneg]
      exact eq_neg_of_add_eq_zero_left hsf
    have haux : ∀ (t₁ t₂ : Finset ↑(A \ {a₀})) (w₁ w₂ : ↑(A \ {a₀}) → ℝ),
        Disjoint t₁ t₂ → (∀ i ∈ t₁, 0 < w₁ i) → (∀ i ∈ t₂, 0 < w₂ i) →
        t₁.Nonempty → ∑ i ∈ t₂, w₂ i ≤ ∑ i ∈ t₁, w₁ i →
        ∑ i ∈ t₁, w₁ i • φ i = ∑ i ∈ t₂, w₂ i • φ i → False := by
      intro t₁ t₂ w₁ w₂ hdisj hw₁ hw₂ ht₁_ne hle heq
      let L₁ : ℝ := ∑ i ∈ t₁, w₁ i
      let L₂ : ℝ := ∑ i ∈ t₂, w₂ i
      have hL₁_pos : 0 < L₁ := Finset.sum_pos hw₁ ht₁_ne
      let f₁ : M →₀ ℝ := ∑ i ∈ t₁, Finsupp.single (i : M) (w₁ i / L₁)
      have hf₁_sum : f₁.sum (fun _ r ↦ r) = 1 := by
        have h : ∀ t : Finset ↑(A \ {a₀}),
            (∑ i ∈ t, Finsupp.single (i : M) (w₁ i / L₁)).sum (fun _ r ↦ r) =
            ∑ i ∈ t, (w₁ i / L₁) := by
          intro t
          induction t using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha,
              Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl, ih, Finset.sum_insert ha]
        rw [h t₁, ← Finset.sum_div]
        exact div_self hL₁_pos.ne'
      let p₁ : Convexity.StdSimplex ℝ M :=
        { weights := f₁
          nonneg := fun x ↦ by
            simp only [f₁, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero,
              Pi.zero_apply, Finsupp.single_apply]
            exact Finset.sum_nonneg fun i hi ↦ by
              split_ifs
              · exact div_nonneg (hw₁ i hi).le hL₁_pos.le
              · exact le_rfl
          total := hf₁_sum }
      let f₂ : M →₀ ℝ := (∑ i ∈ t₂, Finsupp.single (i : M) (w₂ i / L₁)) +
        Finsupp.single a₀ ((L₁ - L₂) / L₁)
      have hf₂_sum : f₂.sum (fun _ r ↦ r) = 1 := by
        have h : ∀ t : Finset ↑(A \ {a₀}),
            (∑ i ∈ t, Finsupp.single (i : M) (w₂ i / L₁)).sum (fun _ r ↦ r) =
            ∑ i ∈ t, (w₂ i / L₁) := by
          intro t
          induction t using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha,
              Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl, ih, Finset.sum_insert ha]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h t₂,
          Finsupp.sum_single_index rfl, ← Finset.sum_div]
        change L₂ / L₁ + (L₁ - L₂) / L₁ = 1
        field_simp [hL₁_pos.ne']
        ring
      let p₂ : Convexity.StdSimplex ℝ M :=
        { weights := f₂
          nonneg := fun x ↦ by
            simp only [f₂, Finsupp.coe_add, Finsupp.coe_finsetSum, Pi.add_apply, Finset.sum_apply,
              Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
            refine add_nonneg (Finset.sum_nonneg fun i hi ↦ ?_) ?_
            · split_ifs
              · exact div_nonneg (hw₂ i hi).le hL₁_pos.le
              · exact le_rfl
            · split_ifs
              · exact div_nonneg (sub_nonneg.mpr hle) hL₁_pos.le
              · exact le_rfl
          total := hf₂_sum }
      have hp₁_sub : (p₁.weights.support : Set M) ⊆
          (t₁.image (fun i : ↑(A \ {a₀}) ↦ (i : M)) : Set M) := by
        intro x hx
        rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
        change f₁ x ≠ 0 at hx
        simp only [f₁, Finsupp.coe_finsetSum, Finset.sum_apply] at hx
        obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        have hix : (i : M) = x := by
          by_contra hne'
          simp [hne'] at hne
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨i, hi, hix⟩
      have hp₂_sub : (p₂.weights.support : Set M) ⊆
          (insert a₀ (t₂.image (fun i : ↑(A \ {a₀}) ↦ (i : M))) : Set M) := by
        intro x hx
        rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
        change f₂ x ≠ 0 at hx
        rw [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image]
        by_cases hxa : x = a₀
        · exact Or.inl hxa
        · right
          simp only [f₂, Finsupp.coe_add, Finsupp.coe_finsetSum, Pi.add_apply, Finset.sum_apply,
            Finsupp.single_apply] at hx
          have hzero : (if a₀ = x then (L₁ - L₂) / L₁ else 0) = 0 := by
            split_ifs with ha0x
            · exact False.elim (hxa ha0x.symm)
            · rfl
          rw [hzero, add_zero] at hx
          obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
          have hix : (i : M) = x := by
            by_contra hne'
            simp [hne'] at hne
          exact ⟨i, hi, hix⟩
      have hbar_eq : MixtureSpace.barycenter p₁ = MixtureSpace.barycenter p₂ := by
        apply e.injective
        let _ := MixtureSpace.ofModule (V := V)
        let _ := MixtureSpace.isModuleMixtureSpace_ofModule V
        change e.toMixtureHom (MixtureSpace.barycenter p₁) =
          e.toMixtureHom (MixtureSpace.barycenter p₂)
        rw [MixtureSpace.map_barycenter e.toMixtureHom p₁,
          MixtureSpace.map_barycenter e.toMixtureHom p₂]
        simp only [EfficientEmbedding.toMixtureHom_apply]
        have hf₁_ev : f₁.sum (fun x r ↦ r • e x) = ∑ i ∈ t₁, (w₁ i / L₁) • e (i : M) := by
          have h : ∀ t : Finset ↑(A \ {a₀}),
              (∑ i ∈ t, Finsupp.single (i : M) (w₁ i / L₁)).sum (fun x r ↦ r • e x) =
              ∑ i ∈ t, (w₁ i / L₁) • e (i : M) := by
            intro t
            induction t using Finset.induction with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha,
                Finsupp.sum_add_index' (fun x ↦ zero_smul ℝ (e x))
                  (fun x b₁ b₂ ↦ add_smul b₁ b₂ (e x))]
              have hsing : (Finsupp.single (a : M) (w₁ a / L₁)).sum (fun x r ↦ r • e x) =
                  (w₁ a / L₁) • e (a : M) := Finsupp.sum_single_index (zero_smul ℝ _)
              rw [hsing, ih, Finset.sum_insert ha]
          exact h t₁
        have hf₂_ev : f₂.sum (fun x r ↦ r • e x) =
            (∑ i ∈ t₂, (w₂ i / L₁) • e (i : M)) + ((L₁ - L₂) / L₁) • e a₀ := by
          have h : ∀ t : Finset ↑(A \ {a₀}),
              (∑ i ∈ t, Finsupp.single (i : M) (w₂ i / L₁)).sum (fun x r ↦ r • e x) =
              ∑ i ∈ t, (w₂ i / L₁) • e (i : M) := by
            intro t
            induction t using Finset.induction with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha,
                Finsupp.sum_add_index' (fun x ↦ zero_smul ℝ (e x))
                  (fun x b₁ b₂ ↦ add_smul b₁ b₂ (e x))]
              have hsing : (Finsupp.single (a : M) (w₂ a / L₁)).sum (fun x r ↦ r • e x) =
                  (w₂ a / L₁) • e (a : M) := Finsupp.sum_single_index (zero_smul ℝ _)
              rw [hsing, ih, Finset.sum_insert ha]
          change f₂.sum (fun x r ↦ r • e x) = _
          rw [Finsupp.sum_add_index' (fun x ↦ zero_smul ℝ (e x))
              (fun x b₁ b₂ ↦ add_smul b₁ b₂ (e x)), h t₂]
          have hsing : (Finsupp.single a₀ ((L₁ - L₂) / L₁)).sum (fun x r ↦ r • e x) =
              ((L₁ - L₂) / L₁) • e a₀ := Finsupp.sum_single_index (zero_smul ℝ _)
          rw [hsing]
        change f₁.sum (fun x r ↦ r • e x) = f₂.sum (fun x r ↦ r • e x)
        rw [hf₁_ev, hf₂_ev, ← sub_eq_zero]
        have hdiff : ((∑ i ∈ t₁, (w₁ i / L₁) • e (i : M)) -
            ((∑ i ∈ t₂, (w₂ i / L₁) • e (i : M)) + ((L₁ - L₂) / L₁) • e a₀)) =
            L₁⁻¹ • ((∑ i ∈ t₁, w₁ i • φ i) - (∑ i ∈ t₂, w₂ i • φ i)) := by
          simp only [φ, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul,
            ← Finset.sum_smul]
          have hL1 : ∑ i ∈ t₁, w₁ i = L₁ := rfl
          have hL2 : ∑ i ∈ t₂, w₂ i = L₂ := rfl
          have hdiv1 : ∀ i, L₁⁻¹ * w₁ i = w₁ i / L₁ := fun i ↦ by ring
          have hdiv2 : ∀ i, L₁⁻¹ * w₂ i = w₂ i / L₁ := fun i ↦ by ring
          simp_rw [hdiv1, hdiv2]
          rw [hL1, hL2]
          have hca : (L₁⁻¹ * L₁ - L₁⁻¹ * L₂) • e a₀ = ((L₁ - L₂) / L₁) • e a₀ := by
            congr 1
            ring
          rw [← hca]
          module
        rw [hdiff, heq, sub_self, smul_zero]
      let A₁ : Set M := (t₁.image (fun i : ↑(A \ {a₀}) ↦ (i : M)) : Set M)
      let A₂ : Set M := (insert a₀ (t₂.image (fun i : ↑(A \ {a₀}) ↦ (i : M))) : Set M)
      have hA₁_ne : A₁.Nonempty :=
        let ⟨i, hi⟩ := ht₁_ne
        ⟨(i : M), Finset.mem_image_of_mem _ hi⟩
      have hA₂_ne : A₂.Nonempty := ⟨a₀, by simp [A₂]⟩
      have hA₁_sub : A₁ ⊆ A := by
        rintro x hx
        dsimp [A₁] at hx
        rw [Finset.mem_coe, Finset.mem_image] at hx
        rcases hx with ⟨⟨x, hx, _⟩, _, rfl⟩
        exact hx
      have hA₂_sub : A₂ ⊆ A := by
        rintro x hx
        dsimp [A₂] at hx
        rw [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at hx
        rcases hx with rfl | ⟨⟨x, hx, _⟩, _, rfl⟩
        · exact ha₀
        · exact hx
      have hdisj_A : Disjoint A₁ A₂ := by
        rw [Set.disjoint_left]
        rintro x hx1 hx2
        dsimp [A₁] at hx1
        dsimp [A₂] at hx2
        rw [Finset.mem_coe, Finset.mem_image] at hx1
        rw [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at hx2
        rcases hx1 with ⟨⟨x', hxA, hxa₀⟩, hi1, hxeq⟩
        subst hxeq
        rcases hx2 with hxa₀' | ⟨⟨y, hyA, hya₀⟩, hj2, hyx⟩
        · exact hxa₀ hxa₀'
        · have hij : (⟨x', hxA, hxa₀⟩ : ↑(A \ {a₀})) = ⟨y, hyA, hya₀⟩ := Subtype.ext hyx.symm
          rw [← hij] at hj2
          exact Finset.disjoint_left.mp hdisj hi1 hj2
      exact Set.disjoint_left.mp (hAind A₁ A₂ hA₁_ne hA₂_ne hA₁_sub hA₂_sub hdisj_A)
        (MixtureSpace.barycenter_mem_mixtureSpan hA₁_ne hp₁_sub)
        (hbar_eq ▸ MixtureSpace.barycenter_mem_mixtureSpan hA₂_ne hp₂_sub)
    rcases le_total (∑ i ∈ sNeg, (-g i)) (∑ i ∈ sPos, g i) with hle | hle
    · have hsPos_ne : sPos.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hle
        have hneg_nonneg : 0 ≤ ∑ i ∈ sNeg, (-g i) :=
          Finset.sum_nonneg fun i hi ↦ neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le
        have hneg_zero : ∑ i ∈ sNeg, (-g i) = 0 := le_antisymm hle hneg_nonneg
        have hall : ∀ i ∈ sNeg, -g i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
            neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le).mp hneg_zero
        rcases lt_trichotomy (g i₀) 0 with hlt | heq | hgt
        · have hi₀_neg : i₀ ∈ sNeg := Finset.mem_filter.mpr ⟨hi₀, hlt⟩
          have := hall i₀ hi₀_neg
          linarith
        · exact hgi₀ heq
        · have hi₀_pos : i₀ ∈ sPos := Finset.mem_filter.mpr ⟨hi₀, hgt⟩
          rw [hempty] at hi₀_pos
          exact Finset.notMem_empty _ hi₀_pos
      exact haux sPos sNeg g (fun i ↦ -g i) hdisj_pn
        (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        (fun i hi ↦ neg_pos.mpr (Finset.mem_filter.mp hi).2)
        hsPos_ne hle hsum_split
    · have hsNeg_ne : sNeg.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hle
        have hpos_nonneg : 0 ≤ ∑ i ∈ sPos, g i :=
          Finset.sum_nonneg fun i hi ↦ (Finset.mem_filter.mp hi).2.le
        have hpos_zero : ∑ i ∈ sPos, g i = 0 := le_antisymm hle hpos_nonneg
        have hall : ∀ i ∈ sPos, g i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
            (Finset.mem_filter.mp hi).2.le).mp hpos_zero
        rcases lt_trichotomy (g i₀) 0 with hlt | heq | hgt
        · have hi₀_neg : i₀ ∈ sNeg := Finset.mem_filter.mpr ⟨hi₀, hlt⟩
          rw [hempty] at hi₀_neg
          exact Finset.notMem_empty _ hi₀_neg
        · exact hgi₀ heq
        · have hi₀_pos : i₀ ∈ sPos := Finset.mem_filter.mpr ⟨hi₀, hgt⟩
          exact hgi₀ (hall i₀ hi₀_pos)
      exact haux sNeg sPos (fun i ↦ -g i) g hdisj_pn.symm
        (fun i hi ↦ neg_pos.mpr (Finset.mem_filter.mp hi).2)
        (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        hsNeg_ne hle hsum_split.symm

/-- For any maximal mixture-independent subset `A ⊆ M`, `|A| - 1` equals the vector-space
dimension `Module.rank ℝ V` under an efficient embedding `e : EfficientEmbedding M V`
(and hence equals `mixDim M`). -/
theorem cardSubOne_eq_rank_of_maximal {M : Type u} {V : Type v}
    [MixtureSpace M] [AddCommGroup V] [Module ℝ V]
    (e : EfficientEmbedding M V) (A : Set M) (hAne : A.Nonempty) (hAind : MixtureIndependent A)
    (hAmax : ∀ B : Set M, A ⊆ B → MixtureIndependent B → B = A) :
    Cardinal.lift.{v, u} (cardSubOne.{u} (Cardinal.mk.{u} A)) =
      Cardinal.lift.{u, v} (Module.rank ℝ V) := by
  obtain ⟨a₀, ha₀⟩ := hAne
  let Bset : Set V := (fun a ↦ e a - e a₀) '' (A \ {a₀})
  have hli : LinearIndependent ℝ (Subtype.val : Bset → V) := by
    have hli0 := (linearIndependent_sub_iff_mixtureIndependent e A ha₀).mpr hAind
    let eqv : ↑(A \ {a₀}) ≃ Bset :=
      { toFun := fun a ↦ ⟨e a.1 - e a₀, ⟨a.1, a.2, rfl⟩⟩
        invFun := fun b ↦ ⟨Classical.choose b.2, (Classical.choose_spec b.2).1⟩
        left_inv := fun a ↦ Subtype.ext (e.injective (sub_left_inj.mp
          (Classical.choose_spec (⟨e a.1 - e a₀, ⟨a.1, a.2, rfl⟩⟩ : Bset).2).2))
        right_inv := fun b ↦ Subtype.ext (Classical.choose_spec b.2).2 }
    exact (linearIndependent_equiv eqv).mp hli0
  have hsp : ⊤ ≤ Submodule.span ℝ Bset := by
    intro v _
    rcases e.eq_pos_smul_sub v with ⟨l, _, x, y, rfl⟩
    have hmem : ∀ z : M, e z - e a₀ ∈ Submodule.span ℝ Bset := by
      intro z
      by_cases hzA : z ∈ A
      · by_cases hza₀ : z = a₀
        · subst hza₀
          simp
        · exact Submodule.subset_span ⟨z, ⟨hzA, hza₀⟩, rfl⟩
      · have hnotInd : ¬ MixtureIndependent (insert z A) := by
          intro hind
          have heq := hAmax (insert z A) (Set.subset_insert z A) hind
          have hz_in : z ∈ insert z A := Set.mem_insert z A
          rw [heq] at hz_in
          exact hzA hz_in
        have hnotLi := mt (linearIndependent_sub_iff_mixtureIndependent e (insert z A)
          (Set.mem_insert_of_mem z ha₀)).mp hnotInd
        by_contra hnot_mem
        have hli' :
            LinearIndependent ℝ (Subtype.val : (insert (e z - e a₀) Bset : Set V) → V) :=
          LinearIndepOn.id_insert hli hnot_mem
        let f' : ↑(insert z A \ {a₀}) → (insert (e z - e a₀) Bset : Set V) :=
          fun a ↦ ⟨e a.1 - e a₀, by
            rcases a.2 with ⟨ha_in, haa₀⟩
            rcases Set.mem_insert_iff.mp ha_in with hza | haA
            · rw [hza]
              exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ ⟨a.1, ⟨haA, haa₀⟩, rfl⟩⟩
        have hf'_inj : Function.Injective f' := fun a b hab ↦
          Subtype.ext (e.injective (sub_left_inj.mp (congrArg Subtype.val hab)))
        exact hnotLi (hli'.comp f' hf'_inj)
    have hxy : e x - e y = (e x - e a₀) - (e y - e a₀) := by abel
    rw [hxy]
    exact Submodule.smul_mem _ l (Submodule.sub_mem _ (hmem x) (hmem y))
  let b : Module.Basis Bset ℝ V :=
    Module.Basis.mk hli (by rw [Subtype.range_coe_subtype]; exact hsp)
  have hrank : Module.rank ℝ V = Cardinal.mk.{v} Bset := b.mk_eq_rank''.symm
  have hmk_eq : Cardinal.lift.{v, u} (Cardinal.mk.{u} ↑(A \ {a₀})) =
      Cardinal.lift.{u, v} (Cardinal.mk.{v} Bset) := by
    let f : ↑(A \ {a₀}) → Bset := fun a ↦ ⟨e a.1 - e a₀, ⟨a.1, a.2, rfl⟩⟩
    have hinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact e.injective (sub_left_inj.mp (congrArg Subtype.val hab))
    have hsurj : Function.Surjective f := by
      rintro ⟨w, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    exact Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩⟩
  have hcard_add : Cardinal.mk.{u} ↑(A \ {a₀}) + 1 = Cardinal.mk.{u} A := by
    classical
    have heqv : (↑(A \ {a₀}) ⊕ Unit) ≃ A :=
      { toFun := Sum.elim (fun a ↦ ⟨a.1, a.2.1⟩) (fun _ ↦ ⟨a₀, ha₀⟩)
        invFun := fun a ↦
          if h : a.1 = a₀ then Sum.inr () else Sum.inl ⟨a.1, ⟨a.2, h⟩⟩
        left_inv := by
          rintro (⟨a, haA, haa₀⟩ | u)
          · have hne : a ≠ a₀ := haa₀
            simp [hne]
          · cases u
            simp
        right_inv := by
          rintro ⟨a, haA⟩
          by_cases h : a = a₀
          · subst h; simp
          · simp [h] }
    have hmk := Cardinal.mk_congr heqv
    simpa [Cardinal.mk_sum, Cardinal.mk_punit] using hmk
  have hcard_sub : cardSubOne.{u} (Cardinal.mk.{u} A) = Cardinal.mk.{u} ↑(A \ {a₀}) := by
    rw [← hcard_add, cardSubOne_add_one]
  rw [hcard_sub, hrank, hmk_eq]

/-- Proposition `\ref{p:cone}` (i): for any efficient embedding `e : EfficientEmbedding M V`,
`mixDim M` equals `Module.rank ℝ V` (universe-polymorphic form). -/
theorem lift_mixDim_eq_lift_rank {M : Type u} {V : Type v}
    [MixtureSpace M] [AddCommGroup V] [Module ℝ V] (e : EfficientEmbedding M V) :
    Cardinal.lift.{v, u} (mixDim M) = Cardinal.lift.{u, v} (Module.rank ℝ V) := by
  rw [mixDim_def]
  have hspec := Classical.choose_spec (exists_maximal_mixtureIndependent M)
  exact cardSubOne_eq_rank_of_maximal e _ hspec.1 hspec.2.1 hspec.2.2

/-- Proposition `\ref{p:cone}` (i): `mixDim M` equals the vector-space dimension `Module.rank ℝ V`
for any efficient embedding `e : EfficientEmbedding M V` in the same universe. -/
theorem mixDim_eq_rank {M V : Type u}
    [MixtureSpace M] [AddCommGroup V] [Module ℝ V] (e : EfficientEmbedding M V) :
    mixDim M = Module.rank ℝ V := by
  have h := lift_mixDim_eq_lift_rank e
  simpa using h

/-- Independence of `mixDim M` from the choice of maximal mixture-independent subset:
for any maximal mixture-independent `A ⊆ M`, `cardSubOne (Cardinal.mk A) = mixDim M`. -/
theorem cardSubOne_eq_mixDim_of_maximal {M : Type u} [MixtureSpace M]
    (A : Set M) (hAne : A.Nonempty) (hAind : MixtureIndependent A)
    (hAmax : ∀ B : Set M, A ⊆ B → MixtureIndependent B → B = A) :
    cardSubOne.{u} (Cardinal.mk.{u} A) = mixDim M := by
  have h1 := cardSubOne_eq_rank_of_maximal
    (EfficientEmbedding.canonicalEfficientEmbedding M) A hAne hAind hAmax
  have h2 := lift_mixDim_eq_lift_rank (EfficientEmbedding.canonicalEfficientEmbedding M)
  simpa using h1.trans h2.symm

/-- Proposition `\ref{p:cone}` (ii): `≿` satisfies `MC` if and only if its positive cone `C` is
algebraically closed. -/
theorem isMixtureContinuous_iff_isAlgebraicallyClosed
    {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]
    (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M] :
    IsMixtureContinuous M ↔ IsAlgebraicallyClosed (positiveCone e : Set V) := by
  rw [isMixtureContinuous_iff, isAlgebraicallyClosed_iff]
  constructor
  · intro hMC v w hseg
    by_cases hneg :
        ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ -((1 - α₀) • v + α₀ • w) ∈ positiveCone e
    · rcases hneg with ⟨α₀, hα₀0, hα₀1, hneg_mem⟩
      have hz'_mem : (1 - α₀ / 2) • v + (α₀ / 2) • w ∈ positiveCone e :=
        hseg (α₀ / 2) (by linarith) (by linarith)
      have hv_eq : v = (2 : ℝ) • ((1 - α₀ / 2) • v + (α₀ / 2) • w) +
          (-((1 - α₀) • v + α₀ • w)) := by
        simp only [smul_add, smul_smul, neg_add, ← neg_smul]
        have h1 : (2 : ℝ) * (1 - α₀ / 2) + -(1 - α₀) = 1 := by ring
        have h2 : (2 : ℝ) * (α₀ / 2) + -α₀ = 0 := by ring
        calc v = (1 : ℝ) • v + (0 : ℝ) • w := by simp
          _ = ((2 : ℝ) * (1 - α₀ / 2) + -(1 - α₀)) • v +
                ((2 : ℝ) * (α₀ / 2) + -α₀) • w := by rw [h1, h2]
          _ = ((2 : ℝ) * (1 - α₀ / 2)) • v + (-(1 - α₀)) • v +
                (((2 : ℝ) * (α₀ / 2)) • w + (-α₀) • w) := by rw [add_smul, add_smul]
          _ = ((2 : ℝ) * (1 - α₀ / 2)) • v + ((2 : ℝ) * (α₀ / 2)) • w +
                ((-(1 - α₀)) • v + (-α₀) • w) := by abel
      rw [hv_eq]
      exact (positiveCone e).add_mem
        ((positiveCone e).smul_mem (by norm_num) hz'_mem) hneg_mem
    · push Not at hneg
      rcases e.eq_pos_smul_sub v with ⟨l, hl, x, y, rfl⟩
      rcases e.eq_pos_smul_sub w with ⟨m, hm, s, t, rfl⟩
      have hl0 : 0 < l + m := add_pos hl hm
      let β : unitInterval := ⟨l / (l + m),
        ⟨div_nonneg hl.le hl0.le, (div_le_one hl0).mpr (le_add_of_nonneg_right hm.le)⟩⟩
      let x₀ : M := MixtureSpace.mix y t β
      let x₁ : M := MixtureSpace.mix x t β
      let x₂ : M := MixtureSpace.mix y s β
      have h1β : 1 - (β : ℝ) = m / (l + m) := by
        change 1 - l / (l + m) = m / (l + m)
        field_simp [hl0.ne']
        ring
      have hv_eq : l • (e x - e y) = (l + m) • (e x₁ - e x₀) := by
        rw [e.map_mix x t β, e.map_mix y t β]
        have hmul : (l + m) * (β : ℝ) = l := by
          change (l + m) * (l / (l + m)) = l
          field_simp [hl0.ne']
        calc l • (e x - e y)
            = ((l + m) * (β : ℝ)) • (e x - e y) := by rw [hmul]
          _ = (l + m) • ((β : ℝ) • (e x - e y)) := by rw [smul_smul]
          _ = (l + m) • (((β : ℝ) • e x + (1 - (β : ℝ)) • e t) -
                ((β : ℝ) • e y + (1 - (β : ℝ)) • e t)) := by
              congr 1
              rw [smul_sub]
              abel
      have hw_eq : m • (e s - e t) = (l + m) • (e x₂ - e x₀) := by
        rw [e.map_mix y s β, e.map_mix y t β]
        have hmul : (l + m) * (1 - (β : ℝ)) = m := by
          rw [h1β]
          field_simp [hl0.ne']
        calc m • (e s - e t)
            = ((l + m) * (1 - (β : ℝ))) • (e s - e t) := by rw [hmul]
          _ = (l + m) • ((1 - (β : ℝ)) • (e s - e t)) := by rw [smul_smul]
          _ = (l + m) • (((β : ℝ) • e y + (1 - (β : ℝ)) • e s) -
                ((β : ℝ) • e y + (1 - (β : ℝ)) • e t)) := by
              congr 1
              rw [smul_sub]
              abel
      have hx01 : x₀ ≤ x₁ := by
        apply hMC x₂ x₁ x₀
        intro α hα0
        have hα0' : (0 : ℝ) < α := hα0
        have hα1' : (α : ℝ) ≤ 1 := α.2.2
        have hcomb_eq : (1 - (α : ℝ)) • (l • (e x - e y)) +
            (α : ℝ) • (m • (e s - e t)) =
            (l + m) • (e (MixtureSpace.mix x₂ x₁ α) - e x₀) := by
          rw [hv_eq, hw_eq, e.map_mix x₂ x₁ α]
          simp only [smul_smul]
          have h1 : (1 - (α : ℝ)) * (l + m) = (l + m) * (1 - (α : ℝ)) := by ring
          have h2 : (α : ℝ) * (l + m) = (l + m) * (α : ℝ) := by ring
          rw [h1, h2, ← smul_smul, ← smul_smul, ← smul_add]
          congr 1
          rw [smul_sub, smul_sub]
          have hsum : (1 - (α : ℝ)) • e x₀ + (α : ℝ) • e x₀ = e x₀ := by
            rw [← add_smul, sub_add_cancel, one_smul]
          nth_rw 3 [← hsum]
          abel
        have hpos_mem : e (MixtureSpace.mix x₂ x₁ α) - e x₀ ∈ positiveCone e := by
          have hmem := hseg (α : ℝ) hα0' hα1'
          rw [hcomb_eq] at hmem
          have hinv := (positiveCone e).smul_mem (inv_nonneg.mpr hl0.le) hmem
          rwa [smul_smul, inv_mul_cancel₀ hl0.ne', one_smul] at hinv
        have hneg_not_mem : e x₀ - e (MixtureSpace.mix x₂ x₁ α) ∉ positiveCone e := by
          intro hmem
          apply hneg (α : ℝ) hα0' hα1'
          rw [hcomb_eq, ← smul_neg, neg_sub]
          exact (positiveCone e).smul_mem hl0.le hmem
        exact (lt_iff_sub_mem_positiveCone e (MixtureSpace.mix x₂ x₁ α) x₀).mpr
          ⟨hpos_mem, hneg_not_mem⟩
      have hx01_cone : e x₁ - e x₀ ∈ positiveCone e :=
        (le_iff_sub_mem_positiveCone e x₁ x₀).mp hx01
      rw [hv_eq]
      exact (positiveCone e).smul_mem hl0.le hx01_cone
  · intro halg x y z hlt
    rw [le_iff_sub_mem_positiveCone e y z]
    apply halg (e y - e z) (e x - e z)
    intro α hα0 hα1
    let α' : unitInterval := ⟨α, hα0.le, hα1⟩
    have hα'0 : 0 < α' := hα0
    have hle : z ≤ MixtureSpace.mix x y α' := le_of_lt (hlt α' hα'0)
    have hcone := (le_iff_sub_mem_positiveCone e (MixtureSpace.mix x y α') z).mp hle
    have heq : (1 - α) • (e y - e z) + α • (e x - e z) =
        e (MixtureSpace.mix x y α') - e z := by
      rw [e.map_mix x y α']
      change (1 - α) • (e y - e z) + α • (e x - e z) =
        (α • e x + (1 - α) • e y) - e z
      have hsum : α • e z + (1 - α) • e z = e z := by
        rw [← add_smul, add_sub_cancel, one_smul]
      nth_rw 3 [← hsum]
      simp only [smul_sub]
      abel
    rwa [heq]

/-- Proposition `\ref{p:cone}` (iii): `≿` satisfies `MR` if and only if its positive cone `C` is
weakly closed in `V`. -/
theorem hasMultiRep_iff_isWeaklyClosed
    {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]
    (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M] :
    HasMultiRep M ↔ @IsClosed V (weakTopology V) (positiveCone e : Set V) := by
  rw [hasMultiRep_iff]
  constructor
  · rintro ⟨U, hU⟩
    rw [isMultiRep_iff_positiveCone_eq_iInter e U] at hU
    rw [hU.2]
    let _ : TopologicalSpace V := weakTopology V
    refine isClosed_biInter fun u _ ↦ ?_
    let g : V → ℝ := fun v ↦ dualEvalPairing V v (e.linearExtend u)
    have hg_cont : @Continuous V ℝ (weakTopology V) _ g :=
      WeakBilin.eval_continuous (dualEvalPairing V) (e.linearExtend u)
    have hset : {v : V | e.affineExtend u 0 ≤ e.affineExtend u v} = g ⁻¹' Set.Ici 0 := by
      ext v
      change e.affineExtend u 0 ≤ e.affineExtend u v ↔
        0 ≤ dualEvalPairing V v (e.linearExtend u)
      rw [dualEvalPairing_apply, e.linearExtend_apply_eq_sub, sub_nonneg]
    rw [hset]
    exact isClosed_Ici.preimage hg_cont
  · intro hclosed
    let U : Set (MixtureHom M ℝ) :=
      {u : MixtureHom M ℝ | ∀ v ∈ positiveCone e, 0 ≤ e.linearExtend u v}
    have hu0 : (0 : MixtureHom M ℝ) ∈ U := fun v _ ↦ by
      rcases e.eq_pos_smul_sub v with ⟨l, _, x, y, rfl⟩
      rw [map_smul, e.linearExtend_sub]
      simp
    refine ⟨U, (isMultiRep_iff_positiveCone_eq_iInter e U).mpr ⟨⟨0, hu0⟩, ?_⟩⟩
    apply Set.Subset.antisymm
    · intro v hv
      simp only [mem_iInter, Set.mem_ofPred_eq]
      intro u hu
      rw [← sub_nonneg, ← e.linearExtend_apply_eq_sub]
      exact hu v hv
    · intro v hv
      by_contra hv_not
      let W := WeakBilin (dualEvalPairing V)
      let CW : Set W := (positiveCone e : Set V)
      have hconv : Convex ℝ CW := (positiveCone e).convex
      have hcl : @IsClosed W inferInstance CW := hclosed
      obtain ⟨f, r, hfv, hfb⟩ := geometric_hahn_banach_point_closed hconv hcl hv_not
      obtain ⟨L, hL⟩ := LinearMap.dualEmbedding_surjective (dualEvalPairing V) f
      have hL_eq : ∀ w : V, f w = L w := fun w ↦ by
        rw [← hL]
        exact dualEvalPairing_apply V w L
      have hr_neg : r < 0 := by
        have h0 : r < f (0 : V) := hfb (0 : W) (positiveCone e).zero_mem
        rw [hL_eq 0, map_zero] at h0
        exact h0
      have hL_nonneg : ∀ b ∈ positiveCone e, 0 ≤ L b := by
        intro b hb
        by_contra! hb_neg
        let t : ℝ := (1 - r) / (-L b)
        have ht_pos : 0 < t := div_pos (by linarith) (neg_pos.mpr hb_neg)
        have htb_mem : t • b ∈ positiveCone e :=
          (positiveCone e).smul_mem ht_pos.le hb
        have htb := hfb (t • b) htb_mem
        rw [hL_eq (t • b), map_smul, smul_eq_mul] at htb
        have hmul : t * L b = r - 1 := by
          dsimp [t]
          field_simp [hb_neg.ne]
          ring
        linarith
      let u : MixtureHom M ℝ :=
        { toFun := fun x ↦ L (e x)
          map_mix' := fun x y α ↦ by
            rw [e.map_mix x y α, map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
            rfl }
      have hu_lin : e.linearExtend u = L := by
        ext w
        rcases e.eq_pos_smul_sub w with ⟨l, _, x, y, rfl⟩
        rw [map_smul, map_smul, e.linearExtend_sub, map_sub]
        rfl
      have hu_mem : u ∈ U := by
        intro w hw
        rw [hu_lin]
        exact hL_nonneg w hw
      have hvu := mem_iInter₂.mp hv u hu_mem
      have hLv_nonneg : 0 ≤ L v := by
        rw [← hu_lin, e.linearExtend_apply_eq_sub, sub_nonneg]
        exact hvu
      have hfv' : L v < r := hL_eq v ▸ hfv
      linarith

end ConeProps

end Papers.arxiv_2102_06898
