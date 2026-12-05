module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar, Felipe Ferreira Santos,
   "Separating LREC from LFP", arXiv:2107.05296, https://arxiv.org/abs/2107.05296. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05296.TreeClosure
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consistent Offset Functions and Free Elements on Complete Binary Trees

This module formalizes consistent offset functions and free elements from Section 4
(`extender.tex`, `arXiv:2107.05296`) of Dawar and Ferreira Santos,
*Separating LREC from LFP*: consistent `ZMod p`-valued offset functions on closed and arbitrary
vertex sets (Propositions `prop:consistent` and `prop:non-closed`), free elements (Definition
`def:free`), and minimal zero extensions (Proposition `prop:forced`).

## Main definitions

* `Papers.arxiv_2107_05296.IsClosedConsistent`, `ConsistentOn`, `leafSum`, `extendClosure`:
  consistent offset functions and unique closure extensions.
* `Papers.arxiv_2107_05296.IsFreeOver`: free vertices over a consistent offset function
  (Definition `def:free`).

## Main results

* `Papers.arxiv_2107_05296.isClosedConsistent_iff_encloses`: Proposition `prop:consistent`.
* `Papers.arxiv_2107_05296.consistentOn_iff_encloses`: Proposition `prop:non-closed`.
* `Papers.arxiv_2107_05296.consistentOn_union_free`: Proposition `prop:forced`.
* `Papers.arxiv_2107_05296.exists_mem_ne_zero_height_lt_of_extendClosure`: height-drop bound
  under closure extension.
-/

public section

namespace Papers.arxiv_2107_05296

open Cslib.Pebbling

/-! ### Consistent offset functions (`extender.tex:53-81`) -/

/-- A function `ρ : TreeNode n → ZMod p` is *closed-consistent* on a closed set `X` if
`ρ v = ρ (child v false) + ρ (child v true)` whenever `v` and both its children belong to `X`. -/
@[expose] def IsClosedConsistent {p n : ℕ} (X : Finset (TreeNode n))
    (ρ : TreeNode n → ZMod p) : Prop :=
  ∀ (v : TreeNode n) (hv : v.path.length < n),
    v ∈ X → child v hv false ∈ X → child v hv true ∈ X →
    ρ v = ρ (child v hv false) + ρ (child v hv true)

/-- A function `ρ : TreeNode n → ZMod p` is *consistent* on an arbitrary set `X` if it admits
a closed-consistent extension to `closure X`. -/
@[expose] def ConsistentOn {p n : ℕ} (X : Finset (TreeNode n)) (ρ : TreeNode n → ZMod p) : Prop :=
  ∃ ρ' : TreeNode n → ZMod p, IsClosedConsistent (closure X) ρ' ∧ Set.EqOn ρ' ρ X

/-- **Proposition 4.3 (`prop:consistent`, `extender.tex:54-56`)**: on a closed set `X`,
`IsClosedConsistent X ρ` holds iff `ρ x = ∑ y ∈ F, ρ y` for every `x ∈ X` and `F ⊆ X`
minimally enclosing `x`. -/
theorem isClosedConsistent_iff_encloses {p n : ℕ} {X : Finset (TreeNode n)} (hX : IsClosed X)
    {ρ : TreeNode n → ZMod p} :
    IsClosedConsistent X ρ ↔
      ∀ x ∈ X, ∀ F ⊆ X, MinimallyEncloses F x → ρ x = ∑ y ∈ F, ρ y := by
  constructor
  · intro hcons
    have hgen : ∀ k : ℕ, ∀ x ∈ X, height x = k → ∀ F ⊆ X, MinimallyEncloses F x →
        ρ x = ∑ y ∈ F, ρ y := by
      intro k
      induction k with
      | zero =>
        intro x _ hk F _ hF
        have hxF : x ∈ F := by
          obtain ⟨f, hf⟩ := minimallyEncloses_nonempty hF
          have hanc := (minimallyEncloses_iff_antichain.mp hF).2.1 f hf
          have hle := isAncestor_height_le hanc
          exact (isAncestor_eq_of_height_eq hanc (by omega)) ▸ hf
        rw [minimallyEncloses_eq_singleton_of_mem hF hxF, Finset.sum_singleton]
      | succ k ih =>
        intro x hx hk F hFX hF
        by_cases hxF : x ∈ F
        · rw [minimallyEncloses_eq_singleton_of_mem hF hxF, Finset.sum_singleton]
        · obtain ⟨hv, hdisj, hFeq, hF₀, hF₁⟩ := minimallyEncloses_split_children hF hxF
          have h0X : child x hv false ∈ X :=
            closure_minimal ((Finset.filter_subset _ F).trans hFX) hX
              (mem_closure_of_minimallyEncloses hF₀)
          have h1X : child x hv true ∈ X :=
            closure_minimal ((Finset.filter_subset _ F).trans hFX) hX
              (mem_closure_of_minimallyEncloses hF₁)
          rw [hcons x hv hx h0X h1X,
            ih _ h0X (by have := height_child_add_one x hv false; omega) _
              ((Finset.filter_subset _ F).trans hFX) hF₀,
            ih _ h1X (by have := height_child_add_one x hv true; omega) _
              ((Finset.filter_subset _ F).trans hFX) hF₁,
            ← Finset.sum_union hdisj, ← hFeq]
    exact fun x hx F hFX hF => hgen (height x) x hx rfl F hFX hF
  · intro hencl v hv hvX h0X h1X
    have hsub : {child v hv false, child v hv true} ⊆ X := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hsum := hencl v hvX _ hsub (minimallyEncloses_children v hv)
    rwa [Finset.sum_pair (child_ne_child v hv Bool.false_ne_true)] at hsum

/-- Uniqueness of closed-consistent extensions to `closure X`. -/
theorem eqOn_closure_of_isClosedConsistent {p n : ℕ} {X : Finset (TreeNode n)}
    {ρ₁ ρ₂ : TreeNode n → ZMod p}
    (h₁ : IsClosedConsistent (closure X) ρ₁) (h₂ : IsClosedConsistent (closure X) ρ₂)
    (heq : Set.EqOn ρ₁ ρ₂ X) : Set.EqOn ρ₁ ρ₂ (closure X) := by
  classical
  let S : Finset (TreeNode n) := (closure X).filter (fun v => ρ₁ v = ρ₂ v)
  have hXS : X ⊆ S := fun v hv => Finset.mem_filter.mpr ⟨subset_closure X hv, heq hv⟩
  have hS : IsClosed S := by
    intro v hv
    simp only [S, Finset.mem_filter]
    refine ⟨fun hc₀ hc₁ => ?_, fun hv' hc₀ => ?_, fun hv' hc₁ => ?_⟩
    · have hvcl := (isClosed_closure X v hv).1 hc₀.1 hc₁.1
      refine ⟨hvcl, ?_⟩
      rw [h₁ v hv hvcl hc₀.1 hc₁.1, h₂ v hv hvcl hc₀.1 hc₁.1, hc₀.2, hc₁.2]
    · have h1cl := (isClosed_closure X v hv).2.1 hv'.1 hc₀.1
      refine ⟨h1cl, ?_⟩
      have e1 := h₁ v hv hv'.1 hc₀.1 h1cl
      have e2 := h₂ v hv hv'.1 hc₀.1 h1cl
      rw [hv'.2, hc₀.2] at e1
      exact add_left_cancel (e1.symm.trans e2)
    · have h0cl := (isClosed_closure X v hv).2.2 hv'.1 hc₁.1
      refine ⟨h0cl, ?_⟩
      have e1 := h₁ v hv hv'.1 h0cl hc₁.1
      have e2 := h₂ v hv hv'.1 h0cl hc₁.1
      rw [hv'.2, hc₁.2] at e1
      exact add_right_cancel (e1.symm.trans e2)
  intro v hv
  exact (Finset.mem_filter.mp (closure_minimal hXS hS hv)).2

/-- Leaf-sum function induced by a leaf assignment `α : (Fin n → Bool) → ZMod p`. -/
@[expose] def leafSum {p n : ℕ} (α : (Fin n → Bool) → ZMod p) (v : TreeNode n) : ZMod p :=
  ∑ l ∈ leafBelow v, α l

theorem leafSum_eq_sum {p n : ℕ} (α : (Fin n → Bool) → ZMod p) (v : TreeNode n) :
    leafSum α v = ∑ l ∈ leafBelow v, α l := rfl

theorem leafSum_leafNode {p n : ℕ} (α : (Fin n → Bool) → ZMod p) (l : Fin n → Bool) :
    leafSum α (leafNode l) = α l := by
  rw [leafSum, leafBelow_leafNode, Finset.sum_singleton]

theorem isClosedConsistent_leafSum {p n : ℕ} (X : Finset (TreeNode n))
    (α : (Fin n → Bool) → ZMod p) : IsClosedConsistent X (leafSum α) := by
  intro v hv _ _ _
  simp only [leafSum]
  rw [leafBelow_eq_union_children v hv, Finset.sum_union (leafBelow_child_disjoint v hv)]

private theorem linearMap_leafIndicator_eq_leafSum {p n : ℕ} [Fact p.Prime]
    (fAll : ((Fin n → Bool) → ZMod p) →ₗ[ZMod p] ZMod p) (v : TreeNode n) :
    fAll (leafIndicator p v) = leafSum (fun l => fAll (Pi.single l 1)) v := by
  classical
  have hdecomp : leafIndicator p v = ∑ l ∈ leafBelow v, Pi.single l (1 : ZMod p) := by
    funext l'
    simp only [leafIndicator_apply, Finset.sum_apply, Pi.single_apply]
    by_cases hl' : l' ∈ leafBelow v
    · simp only [hl', ↓reduceIte]
      rw [Finset.sum_eq_single l']
      · simp
      · intro l _ hne; simp [hne.symm]
      · intro h; exact absurd hl' h
    · simp only [hl', ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun l hl => ?_
      have hne : l' ≠ l := fun h => hl' (h ▸ hl)
      simp [hne]
  rw [hdecomp, map_sum]
  rfl

/-- **Characterization via leaf sums**: over a prime `p`, `ConsistentOn X ρ` holds iff `ρ` agrees
on `X` with `leafSum α` for some leaf assignment `α`. -/
theorem consistentOn_iff_exists_leafSum {p n : ℕ} [Fact p.Prime] {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} :
    ConsistentOn X ρ ↔ ∃ α : (Fin n → Bool) → ZMod p, Set.EqOn (leafSum α) ρ X := by
  classical
  constructor
  · rintro ⟨ρ', hcons, heq⟩
    let M := frontier (closure X)
    have hli : LinearIndependent (ZMod p) (fun v : M => leafIndicator p v.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hsum
      let c : TreeNode n → ZMod p := fun v => if h : v ∈ M then g ⟨v, h⟩ else 0
      have hrel : ∑ v ∈ M, c v • leafIndicator p v = 0 := by
        rw [← Finset.sum_attach M]
        calc ∑ v ∈ M.attach, c v.1 • leafIndicator p v.1
            = ∑ v : M, g v • leafIndicator p v.1 :=
              Finset.sum_congr rfl fun v _ => by simp [c, v.2]
          _ = 0 := hsum
      intro v
      have h0 := frontier_linearRel_eq_zero (isClosed_closure X) hrel v.1 v.2
      simpa [c, v.2] using h0
    let S := Submodule.span (ZMod p) (Set.range (fun v : M => leafIndicator p v.1))
    let b := Module.Basis.span hli
    let fS : S →ₗ[ZMod p] ZMod p := b.constr (ZMod p) (fun v : M => ρ' v.1)
    obtain ⟨fAll, hfAll⟩ := fS.exists_extend
    let α : (Fin n → Bool) → ZMod p := fun l => fAll (Pi.single l 1)
    have heqM : Set.EqOn (leafSum α) ρ' M := by
      intro v hvM
      rw [← linearMap_leafIndicator_eq_leafSum fAll v]
      have hv_mem : leafIndicator p v ∈ S := Submodule.subset_span ⟨⟨v, hvM⟩, rfl⟩
      have hcomp := LinearMap.congr_fun hfAll ⟨leafIndicator p v, hv_mem⟩
      change fAll (leafIndicator p v) = fS ⟨leafIndicator p v, hv_mem⟩ at hcomp
      rw [hcomp]
      have hbrep : b ⟨v, hvM⟩ = ⟨leafIndicator p v, hv_mem⟩ := by
        simp [b, Module.Basis.span_apply]
      rw [← hbrep, Module.Basis.constr_basis]
    have heqCl : Set.EqOn (leafSum α) ρ' (closure X) := by
      have hclM : closure M = closure X := closure_frontier_eq_of_isClosed (isClosed_closure X)
      have := eqOn_closure_of_isClosedConsistent (X := M)
        (hclM ▸ isClosedConsistent_leafSum (closure X) α) (hclM ▸ hcons) heqM
      rwa [hclM] at this
    exact ⟨α, fun v hv => (heqCl (subset_closure X hv)).trans (heq hv)⟩
  · rintro ⟨α, hα⟩
    exact ⟨leafSum α, isClosedConsistent_leafSum (closure X) α, hα⟩

/-- **Proposition 4.4 (`prop:non-closed`, `extender.tex:64-66`)**: for any set `X`,
`ConsistentOn X ρ` holds iff for every `x ∈ X` and `F ⊆ X` minimally enclosing `x`,
`ρ x = ∑ y ∈ F, ρ y`. -/
theorem consistentOn_iff_encloses {p n : ℕ} [Fact p.Prime] {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} :
    ConsistentOn X ρ ↔
      ∀ x ∈ X, ∀ F ⊆ X, MinimallyEncloses F x → ρ x = ∑ y ∈ F, ρ y := by
  classical
  constructor
  · rintro ⟨ρ', hcons, heq⟩ x hx F hFX hF
    rw [← heq hx, (isClosedConsistent_iff_encloses (isClosed_closure X)).mp hcons x
      (subset_closure X hx) F (hFX.trans (subset_closure X)) hF]
    exact Finset.sum_congr rfl fun y hy => heq (hFX hy)
  · intro hencl
    have hwell : ∀ c : TreeNode n → ZMod p,
        ∑ v ∈ X, c v • leafIndicator p v = 0 → ∑ v ∈ X, c v * ρ v = 0 := by
      have hgen : ∀ m : ℕ, ∀ (S : Finset (TreeNode n)) (c : TreeNode n → ZMod p),
          S ⊆ X → S.card ≤ m → ∑ v ∈ S, c v • leafIndicator p v = 0 →
          ∑ v ∈ S, c v * ρ v = 0 := by
        intro m
        induction m with
        | zero =>
          intro S _ _ hcard _
          have hE : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
          subst hE; simp
        | succ m ih =>
          intro S c hSX hcard hrel
          by_cases hzero : ∀ v ∈ S, c v = 0
          · exact Finset.sum_eq_zero fun v hv => by simp [hzero v hv]
          · push Not at hzero
            obtain ⟨x, hxS, F, hFS, hFmin⟩ :=
              exists_minimallyEncloses_of_linearDependent hzero hrel
            have hx_val : ρ x = ∑ y ∈ F, ρ y :=
              hencl x (hSX hxS) F (hFS.trans ((Finset.erase_subset _ _).trans hSX)) hFmin
            have hind_x : leafIndicator p x = ∑ y ∈ F, leafIndicator p y :=
              leafIndicator_eq_sum_of_minimallyEncloses p hFmin
            let c' : TreeNode n → ZMod p := fun v => if v ∈ F then c v + c x else c v
            have hrel' : ∑ v ∈ S.erase x, c' v • leafIndicator p v = 0 := by
              rw [← Finset.add_sum_erase _ _ hxS, hind_x, Finset.smul_sum] at hrel
              have hsplit : ∑ v ∈ S.erase x, c' v • leafIndicator p v =
                  (∑ y ∈ F, c x • leafIndicator p y) +
                    ∑ v ∈ S.erase x, c v • leafIndicator p v := by
                have h1 : ∑ v ∈ S.erase x, c' v • leafIndicator p v =
                    ∑ v ∈ S.erase x, (c v • leafIndicator p v +
                      (if v ∈ F then c x • leafIndicator p v else 0)) :=
                  Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ F <;> simp [c', hv, add_smul]
                rw [h1, Finset.sum_add_distrib, add_comm]
                congr 1
                rw [← Finset.sum_subset hFS]
                · exact Finset.sum_congr rfl fun v hv => by simp [hv]
                · intro v _ hvF; simp [hvF]
              rw [hsplit]
              exact hrel
            have hsum' := ih (S.erase x) c' ((Finset.erase_subset _ _).trans hSX)
              (by have := Finset.card_erase_lt_of_mem hxS; omega) hrel'
            rw [← Finset.add_sum_erase _ _ hxS, hx_val, Finset.mul_sum]
            have hsplit2 : ∑ v ∈ S.erase x, c' v * ρ v =
                (∑ y ∈ F, c x * ρ y) + ∑ v ∈ S.erase x, c v * ρ v := by
              have h1 : ∑ v ∈ S.erase x, c' v * ρ v =
                  ∑ v ∈ S.erase x, (c v * ρ v + if v ∈ F then c x * ρ v else 0) :=
                Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ F <;> simp [c', hv, add_mul]
              rw [h1, Finset.sum_add_distrib, add_comm]
              congr 1
              rw [← Finset.sum_subset hFS]
              · exact Finset.sum_congr rfl fun v hv => by simp [hv]
              · intro v _ hvF; simp [hvF]
            rw [← hsplit2]
            exact hsum'
      exact fun c hc => hgen X.card X c Finset.Subset.rfl le_rfl hc
    rw [consistentOn_iff_exists_leafSum]
    let φ : (X →₀ ZMod p) →ₗ[ZMod p] ((Fin n → Bool) → ZMod p) :=
      Finsupp.linearCombination (ZMod p) (fun v : X => leafIndicator p v.1)
    let ψ : (X →₀ ZMod p) →ₗ[ZMod p] ZMod p :=
      Finsupp.linearCombination (ZMod p) (fun v : X => ρ v.1)
    have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := by
      intro f hf
      rw [LinearMap.mem_ker] at hf ⊢
      let c : TreeNode n → ZMod p := fun v => if h : v ∈ X then f ⟨v, h⟩ else 0
      have hrel : ∑ v ∈ X, c v • leafIndicator p v = 0 := by
        rw [← Finset.sum_attach X]
        calc ∑ v ∈ X.attach, c v.1 • leafIndicator p v.1
            = ∑ v : X, f v • leafIndicator p v.1 :=
              Finset.sum_congr rfl fun v _ => by simp [c, v.2]
          _ = φ f := by
              rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
              intro _; simp
          _ = 0 := hf
      have hres := hwell c hrel
      rw [← Finset.sum_attach X] at hres
      calc ψ f = ∑ v : X, f v * ρ v.1 := by
            rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
            · exact Finset.sum_congr rfl fun v _ => by simp [smul_eq_mul]
            · intro _; simp
        _ = ∑ v ∈ X.attach, c v.1 * ρ v.1 :=
            Finset.sum_congr rfl fun v _ => by simp [c, v.2]
        _ = 0 := hres
    let fRange : LinearMap.range φ →ₗ[ZMod p] ZMod p :=
      (Submodule.liftQ (LinearMap.ker φ) ψ hker).comp (φ.quotKerEquivRange.symm.toLinearMap)
    obtain ⟨fAll, hfAll⟩ := fRange.exists_extend
    refine ⟨fun l => fAll (Pi.single l 1), fun v hv => ?_⟩
    rw [← linearMap_leafIndicator_eq_leafSum fAll v]
    have hmem : leafIndicator p v ∈ LinearMap.range φ :=
      ⟨Finsupp.single ⟨v, hv⟩ 1, by simp [φ]⟩
    have hcomp := LinearMap.congr_fun hfAll ⟨leafIndicator p v, hmem⟩
    change fAll (leafIndicator p v) = fRange ⟨leafIndicator p v, hmem⟩ at hcomp
    rw [hcomp]
    have hq : φ.quotKerEquivRange.symm ⟨leafIndicator p v, hmem⟩ =
        Submodule.Quotient.mk (Finsupp.single ⟨v, hv⟩ 1) := by
      apply φ.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      ext
      simp [φ]
    simp only [fRange, LinearMap.comp_apply, LinearEquiv.coe_coe, hq, Submodule.liftQ_apply, ψ,
      Finsupp.linearCombination_single, one_smul]

theorem consistentOn_subset {p n : ℕ} [Fact p.Prime] {X Y : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} (hXY : X ⊆ Y) (hρ : ConsistentOn Y ρ) : ConsistentOn X ρ := by
  obtain ⟨α, hα⟩ := consistentOn_iff_exists_leafSum.mp hρ
  exact consistentOn_iff_exists_leafSum.mpr ⟨α, hα.mono hXY⟩

theorem consistentOn_congr {p n : ℕ} {X : Finset (TreeNode n)} {ρ₁ ρ₂ : TreeNode n → ZMod p}
    (h : Set.EqOn ρ₁ ρ₂ X) (hρ : ConsistentOn X ρ₁) : ConsistentOn X ρ₂ := by
  obtain ⟨ρ', hcons, heq⟩ := hρ
  exact ⟨ρ', hcons, heq.trans h⟩

theorem consistentOn_zero {p n : ℕ} (X : Finset (TreeNode n)) :
    ConsistentOn X (fun _ : TreeNode n => (0 : ZMod p)) :=
  ⟨fun _ => 0, fun _ _ _ _ _ => by simp, fun _ _ => rfl⟩

theorem consistentOn_add {p n : ℕ} [Fact p.Prime] {X : Finset (TreeNode n)}
    {ρ₁ ρ₂ : TreeNode n → ZMod p} (h₁ : ConsistentOn X ρ₁) (h₂ : ConsistentOn X ρ₂) :
    ConsistentOn X (ρ₁ + ρ₂) := by
  obtain ⟨α₁, hα₁⟩ := consistentOn_iff_exists_leafSum.mp h₁
  obtain ⟨α₂, hα₂⟩ := consistentOn_iff_exists_leafSum.mp h₂
  refine consistentOn_iff_exists_leafSum.mpr ⟨α₁ + α₂, fun v hv => ?_⟩
  have hsum : leafSum (α₁ + α₂) v = leafSum α₁ v + leafSum α₂ v := by
    simp only [leafSum, Pi.add_apply, Finset.sum_add_distrib]
  rw [hsum, hα₁ hv, hα₂ hv]
  rfl

theorem consistentOn_smul {p n : ℕ} [Fact p.Prime] {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} (d : ZMod p) (hρ : ConsistentOn X ρ) :
    ConsistentOn X (d • ρ) := by
  obtain ⟨α, hα⟩ := consistentOn_iff_exists_leafSum.mp hρ
  refine consistentOn_iff_exists_leafSum.mpr ⟨d • α, fun v hv => ?_⟩
  have hmul : leafSum (d • α) v = d * leafSum α v := by
    simp only [leafSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hmul, hα hv]
  rfl

theorem consistentOn_neg {p n : ℕ} [Fact p.Prime] {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} (hρ : ConsistentOn X ρ) :
    ConsistentOn X (-ρ) := by
  simpa using consistentOn_smul (-1 : ZMod p) hρ

/-- The unique consistent extension of a consistent function `ρ` from `X` to `closure X`. -/
noncomputable def extendClosure {p n : ℕ} (X : Finset (TreeNode n))
    (ρ : TreeNode n → ZMod p) : TreeNode n → ZMod p := by
  classical
  exact if h : ConsistentOn X ρ then Classical.choose h else ρ

theorem extendClosure_isClosedConsistent {p n : ℕ} {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} (hρ : ConsistentOn X ρ) :
    IsClosedConsistent (closure X) (extendClosure X ρ) := by
  classical
  simp only [extendClosure, hρ, ↓reduceDIte]
  exact (Classical.choose_spec hρ).1

theorem extendClosure_eqOn {p n : ℕ} {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} (hρ : ConsistentOn X ρ) :
    Set.EqOn (extendClosure X ρ) ρ X := by
  classical
  simp only [extendClosure, hρ, ↓reduceDIte]
  exact (Classical.choose_spec hρ).2

theorem extendClosure_consistentOn {p n : ℕ} {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} (hρ : ConsistentOn X ρ) :
    ConsistentOn (closure X) (extendClosure X ρ) :=
  ⟨extendClosure X ρ, by rw [closure_idem]; exact extendClosure_isClosedConsistent hρ,
    Set.eqOn_refl _ _⟩

/-- Every consistent function on `X` extends to a consistent function on `X ∪ Y`. -/
theorem exists_consistent_extension {p n : ℕ} [Fact p.Prime] {X Y : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} (hρ : ConsistentOn X ρ) :
    ∃ ρ' : TreeNode n → ZMod p, ConsistentOn (X ∪ Y) ρ' ∧ Set.EqOn ρ' ρ X := by
  obtain ⟨α, hα⟩ := consistentOn_iff_exists_leafSum.mp hρ
  exact ⟨leafSum α, consistentOn_iff_exists_leafSum.mpr ⟨α, Set.eqOn_refl _ _⟩, hα⟩

/-- Spike consistency: if `u ∉ closure (X.erase u)`, then the spike taking `u ↦ c` and `0` on
`X.erase u` is consistent on `insert u X`. -/
theorem consistentOn_spike_of_not_mem_closure {p n : ℕ} [Fact p.Prime]
    {X : Finset (TreeNode n)} {u : TreeNode n} (hu : u ∉ closure (X.erase u)) (c : ZMod p) :
    ConsistentOn (insert u X) (fun v => if v = u then c else 0) := by
  classical
  rw [consistentOn_iff_encloses]
  intro x hx F hFX hF
  have hx_or : x = u ∨ x ∈ X.erase u := by
    rcases Finset.mem_insert.mp hx with rfl | hxX
    · exact Or.inl rfl
    · by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr (Finset.mem_erase.mpr ⟨hxu, hxX⟩)
  by_cases huF : u ∈ F
  · rcases hx_or with rfl | hxX
    · rw [minimallyEncloses_eq_singleton_of_mem hF huF, Finset.sum_singleton]
    · exfalso
      -- `x ∈ X.erase u`, `u ∈ F`, and `F.erase u ⊆ X.erase u`, so `u ∈ closure (X.erase u)`!
      -- Show `u` belongs to `closure (insert x (F.erase u)) ⊆ closure (X.erase u)`.
      have hFsub : F.erase u ⊆ X.erase u := fun y hy => by
        have hyne : y ≠ u := (Finset.mem_erase.mp hy).1
        exact Finset.mem_erase.mpr ⟨hyne,
          (Finset.mem_insert.mp (hFX (Finset.mem_erase.mp hy).2)).resolve_left hyne⟩
      have hu_in_cl : u ∈ closure (X.erase u) := by
        have hxu : IsAncestor x u := (minimallyEncloses_iff_antichain.mp hF).2.1 u huF
        have hstep : ∀ d : ℕ, ∀ w : TreeNode n, w ∈ closure (X.erase u) → IsAncestor w u →
            u.path.length - w.path.length = d →
            (∀ l ∈ leafBelow w, l ∉ leafBelow u →
              ∃ f ∈ F.erase u, IsAncestor w f ∧ l ∈ leafBelow f) →
            u ∈ closure (X.erase u) := by
          intro d
          induction d with
          | zero =>
            intro w hw hwu hd _
            have hlen : w.path.length = u.path.length := by have := hwu.length_le; omega
            exact BinaryTreeVertex.ext (List.IsPrefix.eq_of_length hwu hlen) ▸ hw
          | succ d ih =>
            intro w hw hwu hd hcov
            have hne_wu : w ≠ u := by rintro rfl; omega
            have hlt_w : w.path.length < n := by
              have := hwu.length_le; have := u.length_le; omega
            have hbranch : ∀ b : Bool, IsAncestor (child w hlt_w b) u →
                u ∈ closure (X.erase u) := by
              intro b hcb
              have hsib_enc : Encloses ((F.erase u).filter (IsAncestor (child w hlt_w (!b))))
                  (child w hlt_w (!b)) := by
                intro l hl
                have hlw : l ∈ leafBelow w := by
                  rw [leafBelow_eq_union_children w hlt_w, Finset.mem_union]
                  cases b <;> [exact Or.inr hl; exact Or.inl hl]
                have hnotu : l ∉ leafBelow u := fun hlu => by
                  have hdisj := leafBelow_child_disjoint w hlt_w
                  cases b
                  · exact Finset.disjoint_left.mp hdisj (leafBelow_subset_iff.mpr hcb hlu) hl
                  · exact Finset.disjoint_left.mp hdisj hl (leafBelow_subset_iff.mpr hcb hlu)
                obtain ⟨f, hf, hwf, hlf⟩ := hcov l hlw hnotu
                have hne_wf : w ≠ f := by
                  rintro rfl
                  exact hne_wu ((minimallyEncloses_iff_antichain.mp hF).2.2
                    w (Finset.mem_erase.mp hf).2 u huF hwu)
                rcases child_isAncestor_iff hlt_w hwf hne_wf with hf₀ | hf₁
                · cases b
                  · exfalso
                    exact Finset.disjoint_left.mp (leafBelow_child_disjoint w hlt_w)
                      (leafBelow_subset_iff.mpr hf₀ hlf) hl
                  · exact ⟨f, Finset.mem_filter.mpr ⟨hf, hf₀⟩, hf₀, hlf⟩
                · cases b
                  · exact ⟨f, Finset.mem_filter.mpr ⟨hf, hf₁⟩, hf₁, hlf⟩
                  · exfalso
                    exact Finset.disjoint_left.mp (leafBelow_child_disjoint w hlt_w)
                      hl (leafBelow_subset_iff.mpr hf₁ hlf)
              have hP : ∃ k, ∃ G ⊆ (F.erase u).filter (IsAncestor (child w hlt_w (!b))),
                  G.card = k ∧ Encloses G (child w hlt_w (!b)) :=
                ⟨_, _, Finset.Subset.rfl, rfl, hsib_enc⟩
              obtain ⟨G, hGsub, hGcard, hGenc⟩ := Nat.find_spec hP
              have hGmin : MinimallyEncloses G (child w hlt_w (!b)) :=
                ⟨hGenc, fun G' hG' hG'enc =>
                  Nat.find_min hP (by rw [← hGcard]; exact Finset.card_lt_card hG')
                    ⟨G', hG'.1.trans hGsub, rfl, hG'enc⟩⟩
              have hsib_cl : child w hlt_w (!b) ∈ closure (X.erase u) :=
                closure_minimal (hGsub.trans ((Finset.filter_subset _ _).trans
                  (hFsub.trans (subset_closure _)))) (isClosed_closure _)
                  (mem_closure_of_minimallyEncloses hGmin)
              have hch_cl : child w hlt_w b ∈ closure (X.erase u) := by
                cases b
                · exact (isClosed_closure _ w hlt_w).2.2 hw hsib_cl
                · exact (isClosed_closure _ w hlt_w).2.1 hw hsib_cl
              refine ih (child w hlt_w b) hch_cl hcb (by simp [child_path]; omega)
                fun l hl hnotu => ?_
              have hlw : l ∈ leafBelow w := by
                rw [leafBelow_eq_union_children w hlt_w, Finset.mem_union]
                cases b <;> [exact Or.inl hl; exact Or.inr hl]
              obtain ⟨f, hf, hwf, hlf⟩ := hcov l hlw hnotu
              have hne_wf : w ≠ f := by
                rintro rfl
                exact hne_wu ((minimallyEncloses_iff_antichain.mp hF).2.2
                  w (Finset.mem_erase.mp hf).2 u huF hwu)
              rcases child_isAncestor_iff hlt_w hwf hne_wf with hf₀ | hf₁
              · cases b
                · exact ⟨f, hf, hf₀, hlf⟩
                · exfalso
                  exact Finset.disjoint_left.mp (leafBelow_child_disjoint w hlt_w)
                    (leafBelow_subset_iff.mpr hf₀ hlf) hl
              · cases b
                · exfalso
                  exact Finset.disjoint_left.mp (leafBelow_child_disjoint w hlt_w)
                    hl (leafBelow_subset_iff.mpr hf₁ hlf)
                · exact ⟨f, hf, hf₁, hlf⟩
            rcases child_isAncestor_iff hlt_w hwu hne_wu with h₀ | h₁
            · exact hbranch false h₀
            · exact hbranch true h₁
        exact hstep (u.path.length - x.path.length) x (subset_closure _ hxX) hxu rfl
          fun l hlx hnotu => by
            obtain ⟨f, hf, hxf, hlf⟩ := hF.1 l hlx
            exact ⟨f, Finset.mem_erase.mpr ⟨fun h => hnotu (h ▸ hlf), hf⟩, hxf, hlf⟩
      exact hu hu_in_cl
  · rcases hx_or with hxu | hxX
    · subst hxu
      exfalso
      have hFsub : F ⊆ X.erase x := fun y hy =>
        have hyne : y ≠ x := fun h => huF (h ▸ hy)
        Finset.mem_erase.mpr ⟨hyne, (Finset.mem_insert.mp (hFX hy)).resolve_left hyne⟩
      exact hu (closure_mono hFsub (mem_closure_of_minimallyEncloses hF))
    · have hne : x ≠ u := (Finset.mem_erase.mp hxX).1
      simp only [hne, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyne : y ≠ u := fun h => huF (h ▸ hy)
      simp [hyne]

/-- Null-height drop bound under closure: if `w ∈ closure X` has `extendClosure X ρ w ≠ 0`,
then some `x ∈ X` has `ρ x ≠ 0` and `height x < height w + X.card` and
`height w < height x + X.card`. -/
theorem exists_mem_ne_zero_height_lt_of_extendClosure {p n : ℕ} [Fact p.Prime]
    {X : Finset (TreeNode n)} {ρ : TreeNode n → ZMod p} (hρ : ConsistentOn X ρ)
    {w : TreeNode n} (hw : w ∈ closure X) (hwnz : extendClosure X ρ w ≠ 0) :
    ∃ x ∈ X, ρ x ≠ 0 ∧ height x < height w + X.card ∧ height w < height x + X.card := by
  classical
  have hP : ∃ k, ∃ S ⊆ X, S.card = k ∧ w ∈ closure S := ⟨X.card, X, Finset.Subset.rfl, rfl, hw⟩
  obtain ⟨S, hSX, _, hwS⟩ := Nat.find_spec hP
  by_cases hw_in_S : w ∈ S
  · refine ⟨w, hSX hw_in_S, ?_, ?_, ?_⟩
    · rwa [← extendClosure_eqOn hρ (hSX hw_in_S)]
    · have hpos : 0 < X.card := Finset.card_pos.mpr ⟨w, hSX hw_in_S⟩; omega
    · have hpos : 0 < X.card := Finset.card_pos.mpr ⟨w, hSX hw_in_S⟩; omega
  · obtain ⟨r, F, hFmin, hrnotF, hsub_wS, hw_in, hFcard⟩ :=
      exists_circuit_of_mem_closure hwS hw_in_S
    have hex : ∃ x ∈ (insert r F).erase w, ρ x ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub_clX : insert r F ⊆ closure X := fun y hy => by
        rcases Finset.mem_insert.mp (hsub_wS hy) with rfl | hyS
        · exact hw
        · exact subset_closure X (hSX hyS)
      have hcl_eq := (isClosedConsistent_iff_encloses (isClosed_closure X)).mp
        (extendClosure_isClosedConsistent hρ) r (hsub_clX (Finset.mem_insert_self r F))
        F (fun y hy => hsub_clX (Finset.mem_insert_of_mem hy)) hFmin
      have hval_zero : ∀ y ∈ (insert r F).erase w, extendClosure X ρ y = 0 := by
        intro y hy
        have hyne : y ≠ w := (Finset.mem_erase.mp hy).1
        have hyS : y ∈ S :=
          (Finset.mem_insert.mp (hsub_wS (Finset.mem_erase.mp hy).2)).resolve_left hyne
        rw [extendClosure_eqOn hρ (hSX hyS)]
        exact hall y hy
      rcases Finset.mem_insert.mp hw_in with rfl | hwF
      · have hsum0 : ∑ y ∈ F, extendClosure X ρ y = 0 :=
          Finset.sum_eq_zero fun y hy => hval_zero y (Finset.mem_erase.mpr
            ⟨fun h => hrnotF (h ▸ hy), Finset.mem_insert_of_mem hy⟩)
        rw [hsum0] at hcl_eq
        exact hwnz hcl_eq
      · have hr0 : extendClosure X ρ r = 0 :=
          hval_zero r (Finset.mem_erase.mpr
            ⟨fun h => hrnotF (h ▸ hwF), Finset.mem_insert_self r F⟩)
        rw [hr0, ← Finset.add_sum_erase _ _ hwF] at hcl_eq
        have hsum0 : ∑ y ∈ F.erase w, extendClosure X ρ y = 0 :=
          Finset.sum_eq_zero fun y hy => hval_zero y (Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hy).1, Finset.mem_insert_of_mem (Finset.mem_erase.mp hy).2⟩)
        rw [hsum0, add_zero] at hcl_eq
        exact hwnz hcl_eq.symm
    obtain ⟨x, hx_er, hx_nz⟩ := hex
    have hxne : x ≠ w := (Finset.mem_erase.mp hx_er).1
    have hx_in : x ∈ insert r F := (Finset.mem_erase.mp hx_er).2
    have hxS : x ∈ S := (Finset.mem_insert.mp (hsub_wS hx_in)).resolve_left hxne
    have hcl_mem : ∀ y ∈ insert r F, y ∈ closure F := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hyF
      · exact mem_closure_of_minimallyEncloses hFmin
      · exact subset_closure F hyF
    have h1 := height_lt_add_card_of_minimallyEncloses hFmin (hcl_mem x hx_in) (hcl_mem w hw_in)
    have h2 := height_lt_add_card_of_minimallyEncloses hFmin (hcl_mem w hw_in) (hcl_mem x hx_in)
    have hFX : F.card ≤ X.card := hFcard.trans (Finset.card_le_card hSX)
    exact ⟨x, hSX hxS, hx_nz, by omega, by omega⟩

/-! ### Free elements and Proposition `prop:forced` (`extender.tex:85-101`) -/

/-- **Definition `def:free`** (`extender.tex:85-87`): for `X ⊆ Y` and consistent `ρ` on `X`,
`y ∈ closure Y` is *free over `ρ`* (relative to `X, Y`) if for every nonempty closed connected
`S ⊆ closure Y` with root `x` and frontier `F` such that `y ∈ insert x F`, either `ρ z = 0` for
all `z ∈ X ∩ insert x F`, or there is `w ∈ S ∩ X` with `w ∉ insert x F`. -/
@[expose] def IsFreeOver {p n : ℕ} (X Y : Finset (TreeNode n)) (ρ : TreeNode n → ZMod p)
    (y : TreeNode n) : Prop :=
  y ∈ closure Y ∧
    ∀ S ⊆ closure Y, S.Nonempty → IsClosed S → IsConnected S →
      ∀ x ∈ S, (∀ u ∈ S, IsAncestor x u) → y ∈ insert x (frontier S) →
        (∀ z ∈ X, z ∈ insert x (frontier S) → ρ z = 0) ∨
        ∃ w ∈ S, w ∈ X ∧ w ∉ insert x (frontier S)

theorem eq_zero_of_isFreeOver_mem {p n : ℕ} {X Y : Finset (TreeNode n)} (hXY : X ⊆ Y)
    {ρ : TreeNode n → ZMod p} {z : TreeNode n} (hzX : z ∈ X) (hfree : IsFreeOver X Y ρ z) :
    ρ z = 0 := by
  have hS_sub : ({z} : Finset (TreeNode n)) ⊆ closure Y :=
    Finset.singleton_subset_iff.mpr (subset_closure Y (hXY hzX))
  have hS_closed : IsClosed ({z} : Finset (TreeNode n)) := by
    intro v hv
    simp only [Finset.mem_singleton]
    refine ⟨fun h₀ h₁ => absurd (h₀.trans h₁.symm) (child_ne_child v hv Bool.false_ne_true),
      fun hv' h₀ => by
        have := congrArg (fun u : TreeNode n => u.path.length) (hv'.trans h₀.symm)
        simp [child_path] at this,
      fun hv' h₁ => by
        have := congrArg (fun u : TreeNode n => u.path.length) (hv'.trans h₁.symm)
        simp [child_path] at this⟩
  have hS_conn : IsConnected ({z} : Finset (TreeNode n)) := by
    intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    rw [ha, hb]
    exact ⟨z, Finset.mem_singleton_self z, isAncestor_refl z, isAncestor_refl z,
      fun w h₁ h₂ => Finset.mem_singleton.mpr (isAncestor_antisymm h₂ h₁),
      fun w h₁ h₂ => Finset.mem_singleton.mpr (isAncestor_antisymm h₂ h₁)⟩
  rcases hfree.2 {z} hS_sub (Finset.singleton_nonempty z) hS_closed hS_conn z
      (Finset.mem_singleton_self z) (fun u hu => (Finset.mem_singleton.mp hu) ▸ isAncestor_refl z)
      (Finset.mem_insert_self z _) with hzero | ⟨w, hwS, _, hwnot⟩
  · exact hzero z hzX (Finset.mem_insert_self z _)
  · have hzw := Finset.mem_singleton.mp hwS
    subst hzw
    exact absurd (Finset.mem_insert_self w _) hwnot

/-- **Proposition 4.5 (`prop:forced`, `extender.tex:93-95`)**: extending a consistent function `ρ`
on `X ⊆ Y` by `0` on the set `Z ⊆ closure Y` of all elements free over `ρ` yields a consistent
function on `X ∪ Z`. -/
theorem consistentOn_union_free {p n : ℕ} [Fact p.Prime] {X Y : Finset (TreeNode n)}
    (hXY : X ⊆ Y) {ρ : TreeNode n → ZMod p} (hρ : ConsistentOn X ρ) :
    let Z := by classical exact (closure Y).filter (IsFreeOver X Y ρ)
    let ρ' : TreeNode n → ZMod p := by classical exact fun v => if v ∈ X then ρ v else 0
    ConsistentOn (X ∪ Z) ρ' ∧ Set.EqOn ρ' ρ X ∧ ∀ z ∈ Z, ρ' z = 0 := by
  classical
  dsimp only
  set Z : Finset (TreeNode n) := (closure Y).filter (IsFreeOver X Y ρ)
  set ρ' : TreeNode n → ZMod p := fun v => if v ∈ X then ρ v else 0
  have hEqX : Set.EqOn ρ' ρ X := fun v hv => by simp [ρ', Finset.mem_coe.mp hv]
  have hZeroZ : ∀ z ∈ Z, ρ' z = 0 := fun z hz => by
    by_cases hzX : z ∈ X
    · simp only [ρ', hzX, ↓reduceIte]
      exact eq_zero_of_isFreeOver_mem hXY hzX (Finset.mem_filter.mp hz).2
    · simp [ρ', hzX]
  refine ⟨?_, hEqX, hZeroZ⟩
  rw [consistentOn_iff_encloses]
  by_contra hbad
  push Not at hbad
  have hP : ∃ k, ∃ x ∈ X ∪ Z, ∃ F ⊆ X ∪ Z,
      MinimallyEncloses F x ∧ (closure F).card = k ∧ ρ' x ≠ ∑ y ∈ F, ρ' y := by
    obtain ⟨x, hx, F, hFsub, hFmin, hne⟩ := hbad
    exact ⟨(closure F).card, x, hx, F, hFsub, hFmin, rfl, hne⟩
  set k := Nat.find hP
  obtain ⟨x, hx, F, hFsub, hFmin, hcard, hne⟩ := Nat.find_spec hP
  have hmin : ∀ x' ∈ X ∪ Z, ∀ F' ⊆ X ∪ Z, MinimallyEncloses F' x' →
      (closure F').card < k → ρ' x' = ∑ y ∈ F', ρ' y := by
    intro x' hx' F' hF'sub hF'min hlt
    by_contra hne'
    exact Nat.find_min hP hlt ⟨x', hx', F', hF'sub, hF'min, rfl, hne'⟩
  obtain ⟨hSne, hScl, hSconn, hxS, hSroot, hSfr⟩ := closure_of_minimallyEncloses_props hFmin
  have hXZ_sub : X ∪ Z ⊆ closure Y :=
    Finset.union_subset (hXY.trans (subset_closure Y)) (Finset.filter_subset _ _)
  have hS_sub : closure F ⊆ closure Y :=
    closure_minimal (hFsub.trans hXZ_sub) (isClosed_closure Y)
  have hexZ : ∃ y ∈ insert x F, y ∈ Z := by
    by_contra hnoZ
    push Not at hnoZ
    have hxX : x ∈ X := (Finset.mem_union.mp hx).resolve_right (hnoZ x (Finset.mem_insert_self x F))
    have hFX : F ⊆ X := fun y hy =>
      (Finset.mem_union.mp (hFsub hy)).resolve_right (hnoZ y (Finset.mem_insert_of_mem hy))
    have hconsX := (consistentOn_iff_encloses.mp hρ) x hxX F hFX hFmin
    apply hne
    rw [hEqX hxX, hconsX]
    exact Finset.sum_congr rfl fun y hy => (hEqX (hFX hy)).symm
  obtain ⟨y, hyIF, hyZ⟩ := hexZ
  have hyFree : IsFreeOver X Y ρ y := (Finset.mem_filter.mp hyZ).2
  have hnot_i : ¬ (∀ z ∈ X, z ∈ insert x F → ρ z = 0) := by
    intro hall
    have hall' : ∀ z ∈ insert x F, ρ' z = 0 := fun z hz => by
      by_cases hzX : z ∈ X
      · simp only [ρ', hzX, ↓reduceIte]; exact hall z hzX hz
      · simp [ρ', hzX]
    apply hne
    rw [hall' x (Finset.mem_insert_self x F)]
    symm
    exact Finset.sum_eq_zero fun z hz => hall' z (Finset.mem_insert_of_mem hz)
  rcases hyFree.2 (closure F) hS_sub hSne hScl hSconn x hxS hSroot (hSfr.symm ▸ hyIF) with
      h_i | ⟨w, hwS, hwX, hwnotIF⟩
  · exact hnot_i (hSfr ▸ h_i)
  · rw [hSfr] at hwnotIF
    have hwx_ne : w ≠ x := fun h => hwnotIF (h ▸ Finset.mem_insert_self x F)
    have hwnotF : w ∉ F := fun h => hwnotIF (Finset.mem_insert_of_mem h)
    have hx_anc_w : IsAncestor x w := hSroot w hwS
    -- Helper: no frontier element `f ∈ F` can be an ancestor of `w` (since `w ∈ closure F \ F`).
    have hnot_anc_w : ∀ f ∈ F, ¬ IsAncestor f w := by
      intro f hf hfw
      have hne_fw : f ≠ w := fun h => hwnotF (h ▸ hf)
      have hlt_f : f.path.length < n := by
        have h1 := hfw.length_le; have h2 := w.length_le
        have hne_len : f.path.length ≠ w.path.length := fun heq =>
          hne_fw (BinaryTreeVertex.ext (List.IsPrefix.eq_of_length hfw heq))
        omega
      rcases child_isAncestor_iff hlt_f hfw hne_fw with hc | hc
      · obtain ⟨_, _, haf, _, _, hpw⟩ := hSconn f (subset_closure F hf) w hwS
        exact (mem_frontier_iff.mp (hSfr.symm ▸ hf)).2 hlt_f false
          (hpw _ (isAncestor_trans haf ⟨[false], rfl⟩) hc)
      · obtain ⟨_, _, haf, _, _, hpw⟩ := hSconn f (subset_closure F hf) w hwS
        exact (mem_frontier_iff.mp (hSfr.symm ▸ hf)).2 hlt_f true
          (hpw _ (isAncestor_trans haf ⟨[true], rfl⟩) hc)
    let F₁ := F.filter (IsAncestor w)
    let F₂ := insert w (F.filter (fun u => ¬ IsAncestor w u))
    have hF₁_min : MinimallyEncloses F₁ w := by
      obtain ⟨hEnc, _, hAnti⟩ := minimallyEncloses_iff_antichain.mp hFmin
      rw [minimallyEncloses_iff_antichain]
      refine ⟨fun l hl => ?_, fun f hf => (Finset.mem_filter.mp hf).2,
        fun f₁ hf₁ f₂ hf₂ h => hAnti f₁ (Finset.mem_filter.mp hf₁).1
          f₂ (Finset.mem_filter.mp hf₂).1 h⟩
      obtain ⟨f, hf, -, hlf⟩ := hEnc l (leafBelow_subset_iff.mpr hx_anc_w hl)
      rcases List.prefix_or_prefix_of_prefix (mem_leafBelow_iff.mp hl)
          (mem_leafBelow_iff.mp hlf) with hwf | hfw
      · exact ⟨f, Finset.mem_filter.mpr ⟨hf, hwf⟩, hwf, hlf⟩
      · exact absurd hfw (hnot_anc_w f hf)
    have hF₂_min : MinimallyEncloses F₂ x := by
      obtain ⟨hEnc, hAnc, hAnti⟩ := minimallyEncloses_iff_antichain.mp hFmin
      rw [minimallyEncloses_iff_antichain]
      refine ⟨fun l hl => ?_, fun f hf => ?_, fun f₁ hf₁ f₂ hf₂ h => ?_⟩
      · by_cases hlw : l ∈ leafBelow w
        · exact ⟨w, Finset.mem_insert_self w _, hx_anc_w, hlw⟩
        · obtain ⟨f, hf, hxf, hlf⟩ := hEnc l hl
          have hnot_wf : ¬ IsAncestor w f := fun hwf => hlw (leafBelow_subset_iff.mpr hwf hlf)
          exact ⟨f, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hf, hnot_wf⟩), hxf, hlf⟩
      · rcases Finset.mem_insert.mp hf with rfl | hf'
        · exact hx_anc_w
        · exact hAnc f (Finset.mem_filter.mp hf').1
      · rcases Finset.mem_insert.mp hf₁ with rfl | hf₁' <;>
          rcases Finset.mem_insert.mp hf₂ with rfl | hf₂'
        · rfl
        · exact absurd h (Finset.mem_filter.mp hf₂').2
        · exact absurd h (hnot_anc_w f₁ (Finset.mem_filter.mp hf₁').1)
        · exact hAnti f₁ (Finset.mem_filter.mp hf₁').1 f₂ (Finset.mem_filter.mp hf₂').1 h
    have hcl₁_lt : (closure F₁).card < k := by
      dsimp only [k]
      rw [← hcard]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨closure_mono (Finset.filter_subset _ F), fun heq => ?_⟩)
      have hw_anc_x : IsAncestor w x :=
        (closure_of_minimallyEncloses_props hF₁_min).2.2.2.2.1 x (heq.symm ▸ hxS)
      exact hwx_ne (isAncestor_antisymm hw_anc_x hx_anc_w)
    have hcl₂_lt : (closure F₂).card < k := by
      dsimp only [k]
      rw [← hcard]
      have hsub₂ : closure F₂ ⊆ closure F :=
        closure_minimal (Finset.insert_subset hwS
          ((Finset.filter_subset _ F).trans (subset_closure F))) (isClosed_closure F)
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub₂, fun heq => ?_⟩)
      obtain ⟨f₁, hf₁⟩ := minimallyEncloses_nonempty hF₁_min
      have hf₁F : f₁ ∈ F := (Finset.mem_filter.mp hf₁).1
      have hwf₁ : IsAncestor w f₁ := (Finset.mem_filter.mp hf₁).2
      have hf₁_in₂ : f₁ ∈ closure F₂ := heq.symm ▸ subset_closure F hf₁F
      obtain ⟨_, _, hconn₂, _, _, hfr₂⟩ := closure_of_minimallyEncloses_props hF₂_min
      have hne_wf₁ : w ≠ f₁ := fun h => hwnotF (h ▸ hf₁F)
      have hlt_w : w.path.length < n := by
        have h1 := hwf₁.length_le; have h2 := f₁.length_le
        have hne_len : w.path.length ≠ f₁.path.length := fun heq =>
          hne_wf₁ (BinaryTreeVertex.ext (List.IsPrefix.eq_of_length hwf₁ heq))
        omega
      rcases child_isAncestor_iff hlt_w hwf₁ hne_wf₁ with hc | hc
      · obtain ⟨_, _, haw, _, _, hpf₁⟩ :=
          hconn₂ w (subset_closure F₂ (Finset.mem_insert_self w _)) f₁ hf₁_in₂
        exact (mem_frontier_iff.mp (hfr₂.symm ▸ Finset.mem_insert_self w _)).2 hlt_w false
          (hpf₁ _ (isAncestor_trans haw ⟨[false], rfl⟩) hc)
      · obtain ⟨_, _, haw, _, _, hpf₁⟩ :=
          hconn₂ w (subset_closure F₂ (Finset.mem_insert_self w _)) f₁ hf₁_in₂
        exact (mem_frontier_iff.mp (hfr₂.symm ▸ Finset.mem_insert_self w _)).2 hlt_w true
          (hpf₁ _ (isAncestor_trans haw ⟨[true], rfl⟩) hc)
    have heq₁ : ρ' w = ∑ u ∈ F₁, ρ' u :=
      hmin w (Finset.mem_union_left Z hwX) F₁ ((Finset.filter_subset _ F).trans hFsub)
        hF₁_min hcl₁_lt
    have heq₂ : ρ' x = ∑ u ∈ F₂, ρ' u :=
      hmin x hx F₂ (Finset.insert_subset (Finset.mem_union_left Z hwX)
        ((Finset.filter_subset _ F).trans hFsub)) hF₂_min hcl₂_lt
    have hwnot_rest : w ∉ F.filter (fun u => ¬ IsAncestor w u) := fun h =>
      (Finset.mem_filter.mp h).2 (isAncestor_refl w)
    rw [Finset.sum_insert hwnot_rest, heq₁,
      Finset.sum_filter_add_sum_filter_not F (IsAncestor w)] at heq₂
    exact hne heq₂

end Papers.arxiv_2107_05296
