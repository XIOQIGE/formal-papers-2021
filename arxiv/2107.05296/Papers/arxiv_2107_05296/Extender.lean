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

public import Papers.arxiv_2107_05296.ConsistentOffset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Extender Sequences on Complete Binary Trees

This module formalizes Proposition `prop:sequence` (`extender.tex:107-168`, `arXiv:2107.05296`) of
Dawar and Ferreira Santos, *Separating LREC from LFP*: given a consistent offset function `ρ` on
`X` and a sequence of vertex sets `Y 0, ..., Y (r - 1)` of size at most `s`, there exists a
sequence of consistent offset extensions with bounded height drop.

## Main definitions

* `Papers.arxiv_2107_05296.IsGrandchild`: grandchild relation in the complete binary tree.

## Main results

* `Papers.arxiv_2107_05296.exists_consistent_sequence`: Proposition `prop:sequence`.
-/

public section

namespace Papers.arxiv_2107_05296

open Cslib.Pebbling

/-! ### Extender sequences and Proposition `prop:sequence` (`extender.tex:107-168`) -/

/-- `u` is a grandchild of `v` in the binary tree (`u.path = v.path ++ [b₁, b₂]`). -/
@[expose] def IsGrandchild {n : ℕ} (v u : TreeNode n) : Prop :=
  ∃ b₁ b₂ : Bool, u.path = v.path ++ [b₁, b₂]

private theorem isGrandchild_unique_grandparent {n : ℕ} {v₁ v₂ u : TreeNode n}
    (h₁ : IsGrandchild v₁ u) (h₂ : IsGrandchild v₂ u) : v₁ = v₂ := by
  rcases h₁ with ⟨_, _, hp₁⟩
  rcases h₂ with ⟨_, _, hp₂⟩
  have hlen : v₁.path.length = v₂.path.length := by
    have := congrArg List.length (hp₁.symm.trans hp₂)
    simp at this
    omega
  exact BinaryTreeVertex.ext (List.append_inj (hp₁.symm.trans hp₂) hlen).1

private theorem isGrandchild_parent_eq {n : ℕ} {v u : TreeNode n} (h : IsGrandchild v u) :
    ∃ (hu : u.path ≠ []) (hp : (parent u hu).path ≠ []),
      parent (parent u hu) hp = v ∧ IsChild v (parent u hu) ∧ IsChild (parent u hu) u := by
  rcases h with ⟨b₁, b₂, hp⟩
  have hu : u.path ≠ [] := by simp [hp]
  have hp_path : (parent u hu).path = v.path ++ [b₁] := by
    simp [parent_path, hp, List.dropLast_append_of_ne_nil]
  have hpn : (parent u hu).path ≠ [] := by simp [hp_path]
  refine ⟨hu, hpn, BinaryTreeVertex.ext (by
      change (parent u hu).path.dropLast = v.path
      rw [hp_path]
      simp),
    ⟨b₁, hp_path⟩, ⟨b₂, by rw [hp, hp_path, List.append_assoc]; rfl⟩⟩

private theorem isGrandchild_disjoint_subtrees {n : ℕ} {v u₁ u₂ : TreeNode n}
    (h₁ : IsGrandchild v u₁) (h₂ : IsGrandchild v u₂) (hne : u₁ ≠ u₂) :
    ∀ z, IsAncestor u₁ z → ¬ IsAncestor u₂ z := by
  intro z hz₁ hz₂
  rcases h₁ with ⟨_, _, hp₁⟩
  rcases h₂ with ⟨_, _, hp₂⟩
  have hlen : u₁.path.length = u₂.path.length := by simp [hp₁, hp₂]
  rcases isAncestor_total_of_common_desc hz₁ hz₂ with h | h
  · exact hne (BinaryTreeVertex.ext (List.IsPrefix.eq_of_length h hlen))
  · exact hne (BinaryTreeVertex.ext (List.IsPrefix.eq_of_length h hlen.symm)).symm

private theorem minimallyEncloses_eq_singleton_of_no_siblings {n : ℕ}
    {A F : Finset (TreeNode n)} {x : TreeNode n}
    (hno : ∀ (v : TreeNode n) (hv : v.path.length < n),
      ¬ (child v hv false ∈ A ∧ child v hv true ∈ A))
    (hFA : F ⊆ A) (hF : MinimallyEncloses F x) : F = {x} := by
  by_contra hne
  have hxnotF : x ∉ F := fun hx => hne (minimallyEncloses_eq_singleton_of_mem hF hx)
  obtain ⟨u, huF, humin⟩ := Finset.exists_min_image F height (minimallyEncloses_nonempty hF)
  have hux_ne : u ≠ x := fun h => hxnotF (h ▸ huF)
  have hxu : IsAncestor x u := (minimallyEncloses_iff_antichain.mp hF).2.1 u huF
  have hu_nil : u.path ≠ [] := by
    intro hnil
    have hlen := hxu.length_le
    rw [hnil, List.length_nil, Nat.le_zero] at hlen
    exact hux_ne (BinaryTreeVertex.ext (hnil.trans (List.eq_nil_of_length_eq_zero hlen).symm))
  let p := parent u hu_nil
  let u' := sibling u hu_nil
  have hxp : IsAncestor x p := isAncestor_parent_of_strict hxu hux_ne.symm hu_nil
  have hxu' : IsAncestor x u' :=
    isAncestor_trans hxp ⟨[!(u.path.getLast hu_nil)], rfl⟩
  obtain ⟨l, hl⟩ := leafBelow_nonempty u'
  obtain ⟨f, hfF, -, hlf⟩ := hF.1 l (leafBelow_subset_iff.mpr hxu' hl)
  have hboth_contra : u' ∈ A → False := fun hu'A => by
    have hlt := parent_path_lt u hu_nil
    have hch1 : child p hlt (u.path.getLast hu_nil) = u := child_parent_getLast u hu_nil
    have hch2 : child p hlt (!(u.path.getLast hu_nil)) = u' := rfl
    cases hb : u.path.getLast hu_nil
    · rw [hb] at hch1 hch2; exact hno p hlt ⟨hch1 ▸ hFA huF, hch2 ▸ hu'A⟩
    · rw [hb] at hch1 hch2; exact hno p hlt ⟨hch2 ▸ hu'A, hch1 ▸ hFA huF⟩
  rcases List.prefix_or_prefix_of_prefix (mem_leafBelow_iff.mp hl)
      (mem_leafBelow_iff.mp hlf) with hu'f | hfu'
  · have hle1 : height f ≤ height u' := isAncestor_height_le hu'f
    have hle2 : height u' = height u := height_sibling u hu_nil
    have hle3 : height u ≤ height f := humin f hfF
    have heq : u' = f := isAncestor_eq_of_height_eq hu'f (by omega)
    exact hboth_contra (heq ▸ hFA hfF)
  · by_cases hfeq : f = u'
    · exact hboth_contra (hfeq ▸ hFA hfF)
    · have hfp : IsAncestor f p := by
        have hp' := isAncestor_parent_of_strict hfu' hfeq (sibling_ne_nil u hu_nil)
        rwa [parent_sibling u hu_nil] at hp'
      have hfu : IsAncestor f u :=
        isAncestor_trans hfp ⟨[u.path.getLast hu_nil], List.dropLast_append_getLast hu_nil⟩
      have heq_fu := (minimallyEncloses_iff_antichain.mp hF).2.2 f hfF u huF hfu
      rw [heq_fu] at hfu' hfeq
      exact hfeq (isAncestor_eq_of_height_eq hfu' (height_sibling u hu_nil).symm)

/-- **Proposition 4.6 (`prop:sequence`, `extender.tex:107-113`)**: given `X`, a consistent
`ρ : X → ZMod p`, and sets `Y 0, ..., Y (r - 1)` of size at most `s`, there exists a sequence of
functions `σ : Fin r → TreeNode n → ZMod p` such that:
1. each `σ i` agrees with `ρ` on `X` and is consistent on `X ∪ Y i`;
2. consecutive `σ i` and `σ (i + 1)` agree on `Y i` and `σ (i + 1)` is consistent on
   `X ∪ Y i ∪ Y (i + 1)`; and
3. for every `i` and `y ∈ Y i`, if `σ i y ≠ 0`, then there is `x ∈ X` with `ρ x ≠ 0` and
   `height x < height y + 2 * (X.card + s)` (in particular `height x ≤
     height y + 2 * (X.card + s)`). -/
theorem exists_consistent_sequence {p n r s : ℕ} [Fact p.Prime]
    (X : Finset (TreeNode n)) (ρ : TreeNode n → ZMod p) (hρ : ConsistentOn X ρ)
    (Y : Fin r → Finset (TreeNode n)) (hY : ∀ i, (Y i).card ≤ s) :
    ∃ σ : Fin r → TreeNode n → ZMod p,
      (∀ i, Set.EqOn (σ i) ρ X ∧ ConsistentOn (X ∪ Y i) (σ i)) ∧
      (∀ (i : Fin r) (hi : i.val + 1 < r),
        Set.EqOn (σ ⟨i.val + 1, hi⟩) (σ i) (Y i) ∧
        ConsistentOn (X ∪ Y i ∪ Y ⟨i.val + 1, hi⟩) (σ ⟨i.val + 1, hi⟩)) ∧
      (∀ i, ∀ y ∈ Y i, σ i y ≠ 0 →
        ∃ x ∈ X, ρ x ≠ 0 ∧ height x < height y + 2 * (X.card + s)) := by
  classical
  by_cases hρ0 : ∀ x ∈ X, ρ x = 0
  · refine ⟨fun _ _ => 0, fun i => ⟨fun x hx => (hρ0 x hx).symm, consistentOn_zero _⟩,
      fun i hi => ⟨fun _ _ => rfl, consistentOn_zero _⟩, fun _ _ _ h => absurd rfl h⟩
  push Not at hρ0
  obtain ⟨x_init, hx_init_X, hx_init_nz⟩ := hρ0
  let captures (v u : TreeNode n) (j : Fin r) : Prop :=
    ((Y j ∪ X).filter (IsAncestor v)).Nonempty ∧
    ∀ z ∈ Y j ∪ X, IsAncestor v z → IsAncestor u z
  let H (i : ℕ) : Finset (TreeNode n) := (allVertices n).filter (fun u =>
    Even (height u) ∧
    ∃ v : TreeNode n, IsGrandchild v u ∧
      (∀ x ∈ X, IsAncestor v x → ρ x = 0) ∧
      ∃ j : Fin r, i ≤ j.val ∧ captures v u j ∧
        ∀ j' : Fin r, i ≤ j'.val → j'.val < j.val →
          ∀ w : TreeNode n, IsGrandchild v w → ¬ captures v w j')
  have mem_H_iff : ∀ i u, u ∈ H i ↔
      Even (height u) ∧
      ∃ v : TreeNode n, IsGrandchild v u ∧
        (∀ x ∈ X, IsAncestor v x → ρ x = 0) ∧
        ∃ j : Fin r, i ≤ j.val ∧ captures v u j ∧
          ∀ j' : Fin r, i ≤ j'.val → j'.val < j.val →
            ∀ w : TreeNode n, IsGrandchild v w → ¬ captures v w j' := by
    intro i u; simp [H, mem_allVertices]
  have hH_unique_gc : ∀ i v u₁ u₂, u₁ ∈ H i → u₂ ∈ H i →
      IsGrandchild v u₁ → IsGrandchild v u₂ → u₁ = u₂ := by
    intro i v u₁ u₂ hu₁ hu₂ hgc₁ hgc₂
    obtain ⟨_, v₁, hgv₁, _, j₁, hj₁, hcap₁, hmin₁⟩ := (mem_H_iff i u₁).mp hu₁
    obtain ⟨_, v₂, hgv₂, _, j₂, hj₂, hcap₂, hmin₂⟩ := (mem_H_iff i u₂).mp hu₂
    have hv₁ : v₁ = v := isGrandchild_unique_grandparent hgv₁ hgc₁
    have hv₂ : v₂ = v := isGrandchild_unique_grandparent hgv₂ hgc₂
    subst hv₁ hv₂
    have hj_eq : j₁ = j₂ := by
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · exact absurd hcap₁ (hmin₂ j₁ hj₁ hlt u₁ hgc₁)
      · exact Fin.ext heq
      · exact absurd hcap₂ (hmin₁ j₂ hj₂ hgt u₂ hgc₂)
    subst hj_eq
    by_contra hne
    obtain ⟨z, hz⟩ := hcap₁.1
    rw [Finset.mem_filter] at hz
    exact isGrandchild_disjoint_subtrees hgc₁ hgc₂ hne z (hcap₁.2 z hz.1 hz.2) (hcap₂.2 z hz.1 hz.2)
  have hH_no_sib : ∀ i (v : TreeNode n) (hv : v.path.length < n),
      ¬ (child v hv false ∈ H i ∧ child v hv true ∈ H i) := by
    rintro i v hv ⟨h₀, h₁⟩
    obtain ⟨_, g₀, hgc₀, _⟩ := (mem_H_iff i _).mp h₀
    obtain ⟨_, g₁, hgc₁, _⟩ := (mem_H_iff i _).mp h₁
    obtain ⟨h0_nil, hp0_nil, hgp0, _, _⟩ := isGrandchild_parent_eq hgc₀
    obtain ⟨h1_nil, hp1_nil, hgp1, _, _⟩ := isGrandchild_parent_eq hgc₁
    have hp0_eq : parent (child v hv false) h0_nil = v :=
      BinaryTreeVertex.ext (by simp [parent_path, child_path])
    have hp1_eq : parent (child v hv true) h1_nil = v :=
      BinaryTreeVertex.ext (by simp [parent_path, child_path])
    have hg_eq : g₀ = g₁ := by
      rw [← hgp0, ← hgp1]
      exact BinaryTreeVertex.ext (by
        change (parent (child v hv false) h0_nil).path.dropLast =
          (parent (child v hv true) h1_nil).path.dropLast
        rw [hp0_eq, hp1_eq])
    subst hg_eq
    exact child_ne_child v hv Bool.false_ne_true (hH_unique_gc i g₀ _ _ h₀ h₁ hgc₀ hgc₁)
  have hH_step_miss : ∀ (i : Fin r) (h : TreeNode n), h ∈ H (i.val + 1) → h ∉ H i.val →
      ∃ v w : TreeNode n, IsGrandchild v h ∧ IsGrandchild v w ∧ w ≠ h ∧ captures v w i := by
    intro i h hh_next hh_not
    obtain ⟨heven, v, hgc, hX0, j, hj, hcap, hmin⟩ := (mem_H_iff (i.val + 1) h).mp hh_next
    by_contra hnone
    push Not at hnone
    apply hh_not
    rw [mem_H_iff]
    refine ⟨heven, v, hgc, hX0, ?_⟩
    by_cases hself : captures v h i
    · exact ⟨i, le_rfl, hself, fun j' h1 h2 => absurd h2 (by omega)⟩
    · refine ⟨j, by omega, hcap, fun j' h1 h2 w hgcw hcapw => ?_⟩
      by_cases hj'i : j' = i
      · subst hj'i
        by_cases hwh : w = h
        · exact hself (hwh ▸ hcapw)
        · exact hnone v w hgc hgcw hwh hcapw
      · exact hmin j' (by have : j'.val ≠ i.val := fun e => hj'i (Fin.ext e); omega) h2 w hgcw hcapw
  have hstep_construct : ∀ (i_cur : Fin r) (Y_prev H_prev : Finset (TreeNode n))
      (τ_prev : TreeNode n → ZMod p),
      ConsistentOn (X ∪ H_prev ∪ Y_prev) τ_prev →
      Set.EqOn τ_prev ρ X →
      (∀ h ∈ H_prev, τ_prev h = 0) →
      (∀ h ∈ H_prev, ∀ y ∈ Y_prev, IsAncestor h y → τ_prev y = 0) →
      (∀ h ∈ H i_cur.val, h ∉ H_prev →
        ∃ v : TreeNode n, IsGrandchild v h ∧
          ((∀ z ∈ Y_prev ∪ X, IsAncestor v z → IsAncestor h z) ∨
           ∃ w : TreeNode n, IsGrandchild v w ∧ w ≠ h ∧
             ∀ z ∈ Y_prev ∪ X, IsAncestor v z → IsAncestor w z)) →
      (∀ h ∈ H i_cur.val, ∀ z ∈ Y_prev, IsAncestor h z → h ∈ H_prev) →
      ∃ τ_cur : TreeNode n → ZMod p,
        ConsistentOn (X ∪ H i_cur.val ∪ Y i_cur) τ_cur ∧
        ConsistentOn (X ∪ Y_prev ∪ Y i_cur) τ_cur ∧
        Set.EqOn τ_cur τ_prev (X ∪ Y_prev) ∧
        (∀ h ∈ H i_cur.val, τ_cur h = 0) ∧
        (∀ h ∈ H i_cur.val, ∀ y ∈ Y i_cur, IsAncestor h y → τ_cur y = 0) := by
    intro i_cur Y_prev H_prev τ_prev hcons_prev hEqX hH0_prev hHY0_prev hmiss hback
    let η : TreeNode n → ZMod p := fun v => if v ∈ X ∪ Y_prev then τ_prev v else 0
    have hη_H : ∀ h ∈ H i_cur.val, η h = 0 := by
      intro h hh
      by_cases hmem : h ∈ X ∪ Y_prev
      · simp only [η, hmem, ↓reduceIte]
        rcases Finset.mem_union.mp hmem with hX | hY
        · obtain ⟨_, v, hgc, hX0, _⟩ := (mem_H_iff i_cur.val h).mp hh
          obtain ⟨b₁, b₂, hp⟩ := hgc
          rw [hEqX hX]
          exact hX0 h hX ⟨[b₁, b₂], hp.symm⟩
        · exact hH0_prev h (hback h hh h hY (isAncestor_refl h))
      · simp only [η, hmem, ↓reduceIte]
    have hη_cons : ConsistentOn (X ∪ Y_prev ∪ H i_cur.val) η := by
      rw [consistentOn_iff_encloses]
      intro x hx F hFsub hFmin
      by_contra hne_sum
      by_cases hall : ∀ u ∈ insert x F, u ∈ H i_cur.val → u ∈ H_prev ∨ u ∈ X ∪ Y_prev
      · have hsub_prev : insert x F ⊆ X ∪ H_prev ∪ Y_prev := by
          intro u hu
          have huD : u ∈ X ∪ Y_prev ∪ H i_cur.val := by
            rcases Finset.mem_insert.mp hu with rfl | huF
            · exact hx
            · exact hFsub huF
          rcases Finset.mem_union.mp huD with hXY | hH
          · rcases Finset.mem_union.mp hXY with hX | hY
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hX)
            · exact Finset.mem_union_right _ hY
          · rcases hall u hu hH with hHp | hXY
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hHp)
            · rcases Finset.mem_union.mp hXY with hX | hY
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hX)
              · exact Finset.mem_union_right _ hY
        have hEq_prev : ∀ u ∈ insert x F, η u = τ_prev u := by
          intro u hu
          by_cases huXY : u ∈ X ∪ Y_prev
          · simp only [η, huXY, ↓reduceIte]
          · simp only [η, huXY, ↓reduceIte]
            have huD : u ∈ X ∪ Y_prev ∪ H i_cur.val := by
              rcases Finset.mem_insert.mp hu with rfl | huF
              · exact hx
              · exact hFsub huF
            have huH : u ∈ H i_cur.val := (Finset.mem_union.mp huD).resolve_left huXY
            have huHp : u ∈ H_prev := (hall u hu huH).resolve_right huXY
            exact (hH0_prev u huHp).symm
        apply hne_sum
        rw [hEq_prev x (Finset.mem_insert_self x F),
          (consistentOn_iff_encloses.mp hcons_prev) x (hsub_prev (Finset.mem_insert_self x F))
            F (fun y hy => hsub_prev (Finset.mem_insert_of_mem hy)) hFmin]
        exact Finset.sum_congr rfl fun y hy => (hEq_prev y (Finset.mem_insert_of_mem hy)).symm
      · push Not at hall
        obtain ⟨h, hhIF, hhH, hhNotHp, _⟩ := hall
        obtain ⟨v, hgc, hdisj_or⟩ := hmiss h hhH hhNotHp
        obtain ⟨hh_nil, hp_nil, hgp_eq, hch_vp, hch_ph⟩ := isGrandchild_parent_eq hgc
        let p := parent h hh_nil
        let h' := sibling h hh_nil
        let p' := sibling p hp_nil
        have hh_even : Even (height h) := ((mem_H_iff i_cur.val h).mp hhH).1
        have hp_odd : ¬ Even (height p) := by
          rw [show height p = height h + 1 from height_parent h hh_nil]
          simpa [Nat.even_add_one] using hh_even
        have hp'_odd : ¬ Even (height p') := by
          rw [height_sibling p hp_nil]; exact hp_odd
        have hX_zero_v : ∀ z ∈ X, IsAncestor v z → ρ z = 0 := by
          obtain ⟨_, v', hgc', hX0, _⟩ := (mem_H_iff i_cur.val h).mp hhH
          exact (isGrandchild_unique_grandparent hgc' hgc) ▸ hX0
        have hvp : IsAncestor v p := by
          rcases hch_vp with ⟨b, hb⟩; exact ⟨[b], hb.symm⟩
        have hp_not_XY : p ∉ X ∪ Y_prev := by
          intro hpXY
          have hpXY' : p ∈ Y_prev ∪ X := by simpa [Finset.union_comm] using hpXY
          rcases hdisj_or with hleft | ⟨w, hgcw, _, hright⟩
          · have hle := (hleft p hpXY' hvp).length_le
            rcases hch_ph with ⟨b, hb⟩
            have : h.path.length = p.path.length + 1 := by simp [p, hb]
            omega
          · have hle := (hright p hpXY' hvp).length_le
            rcases hgcw with ⟨b₁, b₂, hpw⟩
            rcases hch_vp with ⟨b, hpp⟩
            have : w.path.length = v.path.length + 2 := by simp [hpw]
            have : p.path.length = v.path.length + 1 := by simp [p, hpp]
            omega
        have hp_not_H : p ∉ H i_cur.val := fun hpH => hp_odd ((mem_H_iff i_cur.val p).mp hpH).1
        have hp'_not_H : p' ∉ H i_cur.val :=
          fun hp'H => hp'_odd ((mem_H_iff i_cur.val p').mp hp'H).1
        have hh'_not_H : h' ∉ H i_cur.val := by
          intro hh'H
          have hlt := parent_path_lt h hh_nil
          have h1 : child p hlt (h.path.getLast hh_nil) = h := child_parent_getLast h hh_nil
          have h2 : child p hlt (!(h.path.getLast hh_nil)) = h' := rfl
          cases hb : h.path.getLast hh_nil
          · rw [hb] at h1 h2; exact hH_no_sib i_cur.val p hlt ⟨h1 ▸ hhH, h2 ▸ hh'H⟩
          · rw [hb] at h1 h2; exact hH_no_sib i_cur.val p hlt ⟨h2 ▸ hh'H, h1 ▸ hhH⟩
        have hencl_H : ∀ z : TreeNode n, IsAncestor x z →
            (∀ y ∈ F, IsAncestor z y → y ∈ H i_cur.val) →
            (∀ f ∈ F, ¬ IsAncestor f z ∨ f = z) → z ∈ H i_cur.val := by
          intro z hxz hFH hnoanc
          let Fz := F.filter (IsAncestor z)
          have hFz_min : MinimallyEncloses Fz z := by
            obtain ⟨hEnc, _, hAnti⟩ := minimallyEncloses_iff_antichain.mp hFmin
            rw [minimallyEncloses_iff_antichain]
            refine ⟨fun l hl => ?_, fun f hf => (Finset.mem_filter.mp hf).2,
              fun f₁ hf₁ f₂ hf₂ h => hAnti f₁ (Finset.mem_filter.mp hf₁).1
                f₂ (Finset.mem_filter.mp hf₂).1 h⟩
            obtain ⟨f, hf, -, hlf⟩ := hEnc l (leafBelow_subset_iff.mpr hxz hl)
            rcases List.prefix_or_prefix_of_prefix (mem_leafBelow_iff.mp hl)
                (mem_leafBelow_iff.mp hlf) with hzf | hfz
            · exact ⟨f, Finset.mem_filter.mpr ⟨hf, hzf⟩, hzf, hlf⟩
            · have heq : f = z := (hnoanc f hf).resolve_left (not_not.mpr hfz)
              subst heq
              exact ⟨f, Finset.mem_filter.mpr ⟨hf, isAncestor_refl f⟩, isAncestor_refl f, hl⟩
          have hFz_sub : Fz ⊆ H i_cur.val := fun y hy =>
            hFH y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
          have hFz_sing := minimallyEncloses_eq_singleton_of_no_siblings (hH_no_sib i_cur.val)
            hFz_sub hFz_min
          exact hFz_sub (hFz_sing.symm ▸ Finset.mem_singleton_self z)
        rcases Finset.mem_insert.mp hhIF with rfl | hhF
        · apply hne_sum
          rw [hη_H h hhH]
          symm
          refine Finset.sum_eq_zero fun y hy => ?_
          have hhy : IsAncestor h y := (minimallyEncloses_iff_antichain.mp hFmin).2.1 y hy
          have hvy : IsAncestor v y := by
            rcases hgc with ⟨b₁, b₂, hp⟩
            exact isAncestor_trans ⟨[b₁, b₂], hp.symm⟩ hhy
          by_cases hyX : y ∈ X
          · have hmem : y ∈ X ∪ Y_prev := Finset.mem_union_left _ hyX
            simp only [η, hmem, ↓reduceIte, hEqX hyX]
            exact hX_zero_v y hyX hvy
          · by_cases hyY : y ∈ Y_prev
            · exact absurd (hback h hhH y hyY hhy) hhNotHp
            · have hnot : y ∉ X ∪ Y_prev := fun hm =>
                (Finset.mem_union.mp hm).elim hyX hyY
              simp only [η, hnot, ↓reduceIte]
        · have hxh : IsAncestor x h := (minimallyEncloses_iff_antichain.mp hFmin).2.1 h hhF
          by_cases hxh_eq : x = h
          · subst hxh_eq
            rw [minimallyEncloses_eq_singleton_of_mem hFmin hhF, Finset.sum_singleton] at hne_sum
            exact hne_sum rfl
          · have hxp : IsAncestor x p := isAncestor_parent_of_strict hxh hxh_eq hh_nil
            by_cases hxp_eq : x = p
            · subst hxp_eq
              exact (Finset.mem_union.mp hx).elim hp_not_XY hp_not_H
            · have hxv : IsAncestor x v := by
                have hp2 := isAncestor_parent_of_strict hxp hxp_eq hp_nil
                rwa [hgp_eq] at hp2
              have hvh' : IsAncestor v h' :=
                isAncestor_trans hvp ⟨[!(h.path.getLast hh_nil)], rfl⟩
              have hvp' : IsAncestor v p' := by
                have : IsAncestor (parent p hp_nil) p' := ⟨[!(p.path.getLast hp_nil)], rfl⟩
                rwa [hgp_eq] at this
              have hxh' : IsAncestor x h' := isAncestor_trans hxv hvh'
              have hxp' : IsAncestor x p' := isAncestor_trans hxv hvp'
              have hnoanc_h' : ∀ f ∈ F, ¬ IsAncestor f h' ∨ f = h' := fun f hf => by
                by_cases hfh' : IsAncestor f h'
                · right
                  by_contra hne_fh'
                  have hfp : IsAncestor f p := by
                    have hp' := isAncestor_parent_of_strict hfh' hne_fh' (sibling_ne_nil h hh_nil)
                    rwa [parent_sibling h hh_nil] at hp'
                  have hfh : IsAncestor f h :=
                    isAncestor_trans hfp ⟨[h.path.getLast hh_nil],
                      List.dropLast_append_getLast hh_nil⟩
                  have heq := (minimallyEncloses_iff_antichain.mp hFmin).2.2 f hf h hhF hfh
                  rw [heq] at hfh'
                  exact sibling_ne_self h hh_nil
                    (isAncestor_eq_of_height_eq hfh' (height_sibling h hh_nil).symm).symm
                · exact Or.inl hfh'
              have hnoanc_p' : ∀ f ∈ F, ¬ IsAncestor f p' ∨ f = p' := fun f hf => by
                by_cases hfp' : IsAncestor f p'
                · right
                  by_contra hne_fp'
                  have hfv : IsAncestor f v := by
                    have hp' := isAncestor_parent_of_strict hfp' hne_fp' (sibling_ne_nil p hp_nil)
                    rwa [parent_sibling p hp_nil, hgp_eq] at hp'
                  have hfh : IsAncestor f h := by
                    rcases hgc with ⟨b₁, b₂, hp⟩
                    exact isAncestor_trans hfv ⟨[b₁, b₂], hp.symm⟩
                  have heq := (minimallyEncloses_iff_antichain.mp hFmin).2.2 f hf h hhF hfh
                  rw [heq] at hfp'
                  have hlen1 := hfp'.length_le
                  have hlen2 : h.path.length = p'.path.length + 1 := by
                    have h1 := height_parent h hh_nil
                    have h2 := height_sibling p hp_nil
                    have h3 := h.length_le; have h4 := p'.length_le
                    simp only [height_eq_sub_length, p, p'] at h1 h2 h3 h4 ⊢
                    omega
                  omega
                · exact Or.inl hfp'
              have hgc_h' : IsGrandchild v h' := by
                rcases hch_vp with ⟨b₁, hp1⟩
                refine ⟨b₁, !(h.path.getLast hh_nil), ?_⟩
                change (parent h hh_nil).path ++ [!(h.path.getLast hh_nil)] = _
                rw [hp1, List.append_assoc]; rfl
              rcases hdisj_or with hleft | ⟨w, hgcw, hwh, hright⟩
              · apply hh'_not_H
                refine hencl_H h' hxh' (fun y hy hyh' => ?_) hnoanc_h'
                rcases Finset.mem_union.mp (hFsub hy) with hyXY | hyH
                · exfalso
                  have hyXY' : y ∈ Y_prev ∪ X := by simpa [Finset.union_comm] using hyXY
                  exact isGrandchild_disjoint_subtrees hgc hgc_h'
                    (sibling_ne_self h hh_nil).symm y
                    (hleft y hyXY' (isAncestor_trans hvh' hyh')) hyh'
                · exact hyH
              · by_cases hwh' : w = h'
                · subst hwh'
                  apply hp'_not_H
                  refine hencl_H p' hxp' (fun y hy hyp' => ?_) hnoanc_p'
                  rcases Finset.mem_union.mp (hFsub hy) with hyXY | hyH
                  · exfalso
                    have hyXY' : y ∈ Y_prev ∪ X := by simpa [Finset.union_comm] using hyXY
                    have hyh' : IsAncestor h' y := hright y hyXY' (isAncestor_trans hvp' hyp')
                    have hpy : IsAncestor p y :=
                      isAncestor_trans ⟨[!(h.path.getLast hh_nil)], rfl⟩ hyh'
                    have hlt_v : v.path.length < n := by
                      rw [← hgp_eq]; exact parent_path_lt p hp_nil
                    have h1 : child v hlt_v (p.path.getLast hp_nil) = p := by
                      have := child_parent_getLast p hp_nil
                      exact BinaryTreeVertex.ext (by
                        have hpv : v.path = (parent p hp_nil).path :=
                          congrArg BinaryTreeVertex.path hgp_eq.symm
                        simpa [child_path, hpv] using congrArg BinaryTreeVertex.path this)
                    have h2 : child v hlt_v (!(p.path.getLast hp_nil)) = p' := by
                      have hpv : v.path = (parent p hp_nil).path :=
                        congrArg BinaryTreeVertex.path hgp_eq.symm
                      exact BinaryTreeVertex.ext (by
                        simp [child_path, p', sibling_path, parent_path, hpv])
                    obtain ⟨l, hl⟩ := leafBelow_nonempty y
                    cases hb : p.path.getLast hp_nil
                    · rw [hb] at h1 h2
                      exact Finset.disjoint_left.mp (leafBelow_child_disjoint v hlt_v)
                        (leafBelow_subset_iff.mpr (h1.symm ▸ hpy) hl)
                        (leafBelow_subset_iff.mpr (h2.symm ▸ hyp') hl)
                    · rw [hb] at h1 h2
                      exact Finset.disjoint_left.mp (leafBelow_child_disjoint v hlt_v)
                        (leafBelow_subset_iff.mpr (h2.symm ▸ hyp') hl)
                        (leafBelow_subset_iff.mpr (h1.symm ▸ hpy) hl)
                  · exact hyH
                · apply hh'_not_H
                  refine hencl_H h' hxh' (fun y hy hyh' => ?_) hnoanc_h'
                  rcases Finset.mem_union.mp (hFsub hy) with hyXY | hyH
                  · exfalso
                    have hyXY' : y ∈ Y_prev ∪ X := by simpa [Finset.union_comm] using hyXY
                    exact isGrandchild_disjoint_subtrees hgcw hgc_h' hwh' y
                      (hright y hyXY' (isAncestor_trans hvh' hyh')) hyh'
                  · exact hyH
    let D := X ∪ Y_prev ∪ H i_cur.val
    let E := D ∪ Y i_cur
    obtain ⟨hη'_cons, hη'_eqD, hη'_zeroZ⟩ :=
      consistentOn_union_free (X := D) (Y := E) Finset.subset_union_left hη_cons
    let Z := (closure E).filter (IsFreeOver D E η)
    obtain ⟨τ_cur, hτ_cons, hτ_eqDZ⟩ := exists_consistent_extension (Y := Y i_cur) hη'_cons
    refine ⟨τ_cur, ?_, ?_, ?_, ?_, ?_⟩
    · refine consistentOn_subset (fun v hv => ?_) hτ_cons
      simp only [Finset.mem_union] at hv ⊢
      rcases hv with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h1)))
      · exact Or.inl (Or.inl (Finset.mem_union_right _ h2))
      · exact Or.inr h3
    · refine consistentOn_subset (fun v hv => ?_) hτ_cons
      simp only [Finset.mem_union] at hv ⊢
      rcases hv with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h1)))
      · exact Or.inl (Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h2)))
      · exact Or.inr h3
    · intro v hv
      have hv' : v ∈ X ∪ Y_prev := by simpa using hv
      have hvD : v ∈ D := Finset.mem_union_left _ hv'
      rw [hτ_eqDZ (Finset.mem_union_left _ hvD), hη'_eqD hvD]
      simp only [η, hv', ↓reduceIte]
    · intro h hh
      have hhD : h ∈ D := Finset.mem_union_right _ hh
      rw [hτ_eqDZ (Finset.mem_union_left _ hhD), hη'_eqD hhD]
      exact hη_H h hh
    · intro h hh y hy hhy
      by_cases hyh : y = h
      · subst hyh
        have hhD : y ∈ D := Finset.mem_union_right _ hh
        rw [hτ_eqDZ (Finset.mem_union_left _ hhD), hη'_eqD hhD]
        exact hη_H y hh
      · have hyZ : y ∈ Z := by
          refine Finset.mem_filter.mpr ⟨subset_closure E (Finset.mem_union_right _ hy),
            subset_closure E (Finset.mem_union_right _ hy),
            fun S _ _ _ hSconn x hxS hSroot hyIF => ?_⟩
          by_cases hhx : IsAncestor h x
          · left
            intro z hzD hzIF
            have hhz : IsAncestor h z := by
              have hzS : z ∈ S := by
                rcases Finset.mem_insert.mp hzIF with rfl | hzF
                · exact hxS
                · exact frontier_subset S hzF
              exact isAncestor_trans hhx (hSroot z hzS)
            rcases Finset.mem_union.mp hzD with hzXY | hzH
            · rcases Finset.mem_union.mp hzXY with hzX | hzY
              · obtain ⟨_, v, hgc, hX0, _⟩ := (mem_H_iff i_cur.val h).mp hh
                obtain ⟨b₁, b₂, hp⟩ := hgc
                simp only [η, hzXY, ↓reduceIte, hEqX hzX]
                exact hX0 z hzX (isAncestor_trans ⟨[b₁, b₂], hp.symm⟩ hhz)
              · simp only [η, hzXY, ↓reduceIte]
                exact hHY0_prev h (hback h hh z hzY hhz) z hzY hhz
            · exact hη_H z hzH
          · right
            have hyS : y ∈ S := by
              rcases Finset.mem_insert.mp hyIF with rfl | hyF
              · exact hxS
              · exact frontier_subset S hyF
            have hxy : IsAncestor x y := hSroot y hyS
            have hxh : IsAncestor x h :=
              (isAncestor_total_of_common_desc hxy hhy).resolve_right hhx
            have hxne_h : x ≠ h := fun e => hhx (e ▸ isAncestor_refl h)
            have hhS : h ∈ S := by
              obtain ⟨a, ha, hax, _, _, hpy⟩ := hSconn x hxS y hyS
              have ha_eq : a = x := isAncestor_antisymm hax (hSroot a ha)
              subst ha_eq
              exact hpy h hxh hhy
            refine ⟨h, hhS, Finset.mem_union_right _ hh, fun hhIF => ?_⟩
            rcases Finset.mem_insert.mp hhIF with hxh_eq | hhF
            · exact hxne_h hxh_eq.symm
            · have hlt_h : h.path.length < n := by
                have h1 := hhy.length_le; have h2 := y.length_le
                have hne_len : h.path.length ≠ y.path.length := fun heq =>
                  hyh (BinaryTreeVertex.ext (List.IsPrefix.eq_of_length hhy heq)).symm
                omega
              rcases child_isAncestor_iff hlt_h hhy (Ne.symm hyh) with hc | hc
              · obtain ⟨_, _, hah, _, _, hpy⟩ := hSconn h hhS y hyS
                exact (mem_frontier_iff.mp hhF).2 hlt_h false
                  (hpy _ (isAncestor_trans hah ⟨[false], rfl⟩) hc)
              · obtain ⟨_, _, hah, _, _, hpy⟩ := hSconn h hhS y hyS
                exact (mem_frontier_iff.mp hhF).2 hlt_h true
                  (hpy _ (isAncestor_trans hah ⟨[true], rfl⟩) hc)
        rw [hτ_eqDZ (Finset.mem_union_right _ hyZ)]
        exact hη'_zeroZ y hyZ
  have hbuild : ∀ (m : ℕ) (hmr : m ≤ r),
      ∃ τ : (i : Fin r) → i.val < m → (TreeNode n → ZMod p),
        (∀ (i : Fin r) (hi : i.val < m),
          ConsistentOn (X ∪ H i.val ∪ Y i) (τ i hi) ∧
          Set.EqOn (τ i hi) ρ X ∧
          (∀ h ∈ H i.val, τ i hi h = 0) ∧
          (∀ h ∈ H i.val, ∀ y ∈ Y i, IsAncestor h y → τ i hi y = 0)) ∧
        (∀ (i : Fin r) (hi : i.val + 1 < m),
          let i' : Fin r := ⟨i.val + 1, lt_of_lt_of_le hi hmr⟩
          Set.EqOn (τ i' hi) (τ i (by omega)) (Y i) ∧
          ConsistentOn (X ∪ Y i ∪ Y i') (τ i' hi)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hmr
      obtain ⟨τ_old, hinv_old, hconsec_old⟩ := ih (Nat.le_of_succ_le hmr)
      let i_cur : Fin r := ⟨m, hmr⟩
      have hnew : ∃ τ_cur : TreeNode n → ZMod p,
          ConsistentOn (X ∪ H m ∪ Y i_cur) τ_cur ∧
          Set.EqOn τ_cur ρ X ∧
          (∀ h ∈ H m, τ_cur h = 0) ∧
          (∀ h ∈ H m, ∀ y ∈ Y i_cur, IsAncestor h y → τ_cur y = 0) ∧
          (∀ (hm : 0 < m),
            let i_prev : Fin r := ⟨m - 1, by omega⟩
            Set.EqOn τ_cur (τ_old i_prev (by dsimp only [i_prev]; omega)) (Y i_prev) ∧
            ConsistentOn (X ∪ Y i_prev ∪ Y i_cur) τ_cur) := by
        cases m with
        | zero =>
          obtain ⟨τ_cur, h1, _, h3, h4, h5⟩ := hstep_construct i_cur ∅ ∅ ρ
            (by simpa using hρ) (Set.eqOn_refl _ _)
            (fun _ h => absurd h (Finset.notMem_empty _))
            (fun _ h => absurd h (Finset.notMem_empty _))
            (fun h hh _ => by
              obtain ⟨_, v, hgc, _, j, _, hcap, _⟩ := (mem_H_iff 0 h).mp hh
              exact ⟨v, hgc, Or.inl fun z hz hzv =>
                hcap.2 z (Finset.mem_union_right _ (by simpa using hz)) hzv⟩)
            (fun _ _ _ hz => absurd hz (Finset.notMem_empty _))
          exact ⟨τ_cur, h1, fun v hv => h3 (Or.inl hv), h4, h5,
            fun hm => absurd hm (Nat.lt_irrefl 0)⟩
        | succ m' =>
          let i_prev : Fin r := ⟨m', by omega⟩
          obtain ⟨hc_p, heqX_p, hH0_p, hHY0_p⟩ := hinv_old i_prev (by dsimp only [i_prev]; omega)
          obtain ⟨τ_cur, h1, h2, h3, h4, h5⟩ := hstep_construct i_cur (Y i_prev) (H m')
            (τ_old i_prev (by dsimp only [i_prev]; omega)) hc_p heqX_p hH0_p hHY0_p
            (fun h hh hhNot => by
              obtain ⟨v, w, hgc, hgcw, hwh, hcapw⟩ := hH_step_miss i_prev h hh hhNot
              exact ⟨v, hgc, Or.inr ⟨w, hgcw, hwh, hcapw.2⟩⟩)
            (fun h hh z hz hhz => by
              by_contra hhNot
              obtain ⟨v, w, hgc, hgcw, hwh, hcapw⟩ := hH_step_miss i_prev h hh hhNot
              have hzv : IsAncestor v z := by
                rcases hgc with ⟨b₁, b₂, hp⟩
                exact isAncestor_trans ⟨[b₁, b₂], hp.symm⟩ hhz
              exact isGrandchild_disjoint_subtrees hgc hgcw (Ne.symm hwh) z hhz
                (hcapw.2 z (Finset.mem_union_left _ hz) hzv))
          refine ⟨τ_cur, h1, fun v hv => (h3 (Or.inl hv)).trans (heqX_p hv),
            h4, h5, fun _ => ⟨fun v hv => h3 (Or.inr hv), h2⟩⟩
      obtain ⟨τ_cur, hc_cur, heqX_cur, hH0_cur, hHY0_cur, hprev_cur⟩ := hnew
      refine ⟨fun i hi => if h : i.val < m then τ_old i h else τ_cur, ?_, ?_⟩
      · intro i hi
        by_cases hlt : i.val < m
        · simp only [hlt, ↓reduceDIte]; exact hinv_old i hlt
        · have heq : i = i_cur := Fin.ext (by dsimp only [i_cur]; omega)
          subst heq
          have hnot : ¬ i_cur.val < m := by dsimp only [i_cur]; omega
          simp only [hnot, ↓reduceDIte]
          exact ⟨hc_cur, heqX_cur, hH0_cur, hHY0_cur⟩
      · intro i hi
        by_cases hlt : i.val + 1 < m
        · have hlt' : i.val < m := by omega
          simp only [hlt, hlt', ↓reduceDIte]
          exact hconsec_old i hlt
        · have hmpos : 0 < m := by omega
          have hi_val : i.val = m - 1 := by omega
          have hm_sub : m - 1 < r := lt_of_le_of_lt (Nat.sub_le m 1) hmr
          have hi_eq : i = ⟨m - 1, hm_sub⟩ := Fin.ext hi_val
          subst hi_eq
          have hlt' : (⟨m - 1, hm_sub⟩ : Fin r).val < m := by simp; omega
          simp only [hlt, hlt', ↓reduceDIte]
          have hprev := hprev_cur hmpos
          have hnext_eq : (⟨(⟨m - 1, hm_sub⟩ : Fin r).val + 1, lt_of_lt_of_le hi hmr⟩ : Fin r) =
              i_cur := Fin.ext (by dsimp only [i_cur]; omega)
          rw [hnext_eq]
          exact hprev
  obtain ⟨τ, hinv, hconsec⟩ := hbuild r le_rfl
  refine ⟨fun i => τ i i.isLt, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hc, heqX, _, _⟩ := hinv i i.isLt
    refine ⟨heqX, consistentOn_subset (fun v hv => ?_) hc⟩
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · exact Finset.mem_union_right _ h2
  · intro i hi
    exact hconsec i hi
  · intro i y hy hy_nz
    obtain ⟨_, _, _, hHY0⟩ := hinv i i.isLt
    let anc (k : ℕ) : TreeNode n := ⟨y.path.take (y.path.length - k),
      (List.length_take_le _ _).trans ((Nat.sub_le _ _).trans y.length_le)⟩
    have hanc_len : ∀ k ≤ y.path.length, (anc k).path.length = y.path.length - k := fun k hk => by
      simp [anc]
    have hanc_height : ∀ k ≤ y.path.length, height (anc k) = height y + k := fun k hk => by
      have hyl := y.length_le
      simp only [height_eq_sub_length, hanc_len k hk]
      omega
    have hanc_mono : ∀ k₁ k₂, k₁ ≤ k₂ → IsAncestor (anc k₂) (anc k₁) := fun k₁ k₂ hle => by
      change y.path.take (y.path.length - k₂) <+: y.path.take (y.path.length - k₁)
      have hsub : y.path.length - k₂ ≤ y.path.length - k₁ := Nat.sub_le_sub_left hle _
      rw [← Nat.min_eq_left hsub, ← List.take_take]
      exact List.take_prefix _ _
    have hanc_zero : anc 0 = y := BinaryTreeVertex.ext (by simp [anc])
    have hanc_gc : ∀ k, k + 2 ≤ y.path.length → IsGrandchild (anc (k + 2)) (anc k) := by
      intro k hk
      have hlen2 : y.path.length - (k + 2) + 2 = y.path.length - k := by omega
      have hlt1 : y.path.length - (k + 2) < y.path.length := by omega
      have hlt2 : y.path.length - (k + 2) + 1 < y.path.length := by omega
      refine ⟨y.path[y.path.length - (k + 2)]'hlt1, y.path[y.path.length - (k + 2) + 1]'hlt2, ?_⟩
      simp only [anc]
      rw [← hlen2, List.take_succ_eq_append_getElem hlt2, List.take_succ_eq_append_getElem hlt1,
        List.append_assoc]
      rfl
    have hex_root : ∃ k, k ≤ y.path.length ∧ ∃ x ∈ X, ρ x ≠ 0 ∧ IsAncestor (anc k) x := by
      refine ⟨y.path.length, le_rfl, x_init, hx_init_X, hx_init_nz, ?_⟩
      change y.path.take (y.path.length - y.path.length) <+: x_init.path
      simp
    let m := Nat.find hex_root
    have hm_spec := Nat.find_spec hex_root
    have hm_le : m ≤ y.path.length := hm_spec.1
    obtain ⟨x_star, hx_star_X, hx_star_nz, hx_star_anc⟩ := hm_spec.2
    have hm_min : ∀ k < m, ∀ x ∈ X, IsAncestor (anc k) x → ρ x = 0 := by
      intro k hkm x hx hanc
      by_contra hnz
      exact Nat.find_min hex_root hkm ⟨le_of_lt (lt_of_lt_of_le hkm hm_le), x, hx, hnz, hanc⟩
    have hm_lt : m < 2 * (X.card + s) := by
      by_contra hge
      push Not at hge
      let B := X.card + s
      have hXpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨x_star, hx_star_X⟩
      have hspos : 1 ≤ s := le_trans (Finset.card_pos.mpr ⟨y, hy⟩) (hY i)
      let A (k : ℕ) : Finset (TreeNode n) := (Y i ∪ X).filter (IsAncestor (anc k))
      have hA_mono : ∀ k₁ k₂, k₁ ≤ k₂ → A k₁ ⊆ A k₂ := fun k₁ k₂ hle z hz => by
        simp only [A, Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, isAncestor_trans (hanc_mono k₁ k₂ hle) hz.2⟩
      have hA0_pos : 1 ≤ (A 0).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ hy, hanc_zero ▸ isAncestor_refl y⟩⟩
      have hAm_le : (A (m - 1)).card ≤ B - 1 := by
        have hnot_in : x_star ∉ A (m - 1) := fun hmem =>
          hx_star_nz (hm_min (m - 1) (by omega) x_star hx_star_X (Finset.mem_filter.mp hmem).2)
        have hsub : A (m - 1) ⊆ (Y i ∪ X).erase x_star := fun z hz =>
          Finset.mem_erase.mpr ⟨fun h => hnot_in (h ▸ hz), (Finset.mem_filter.mp hz).1⟩
        have hcard1 : (A (m - 1)).card ≤ ((Y i ∪ X).erase x_star).card := Finset.card_le_card hsub
        have hcard2 : ((Y i ∪ X).erase x_star).card = (Y i ∪ X).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_union_right _ hx_star_X)
        have hcard3 : (Y i ∪ X).card ≤ (Y i).card + X.card := Finset.card_union_le _ _
        have hcard4 : (Y i).card ≤ s := hY i
        omega
      let t₀ : ℕ := if Even (height y) then 0 else 1
      have ht₀_even : Even (height y + t₀) := by
        by_cases he : Even (height y)
        · simp [t₀, he]
        · simp only [t₀, he, ↓reduceIte]
          rwa [Nat.even_add_one]
      have hex_eq : ∃ q < B - 1, A (t₀ + 2 * q) = A (t₀ + 2 * (q + 1)) := by
        by_contra hall_ne
        push Not at hall_ne
        have hgrow : ∀ d ≤ B - 1, 1 + d ≤ (A (t₀ + 2 * d)).card := by
          intro d
          induction d with
          | zero =>
            intro _
            calc 1 + 0 = 1 := rfl
              _ ≤ (A 0).card := hA0_pos
              _ ≤ (A (t₀ + 2 * 0)).card := Finset.card_le_card (hA_mono 0 _ (Nat.zero_le _))
          | succ d ih =>
            intro hd
            have hssub : A (t₀ + 2 * d) ⊂ A (t₀ + 2 * (d + 1)) :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨hA_mono _ _ (by omega), hall_ne d (by omega)⟩
            have hlt := Finset.card_lt_card hssub
            have hih := ih (by omega)
            omega
        have hlast := hgrow (B - 1) le_rfl
        have htop : t₀ + 2 * (B - 1) ≤ m - 1 := by
          have : t₀ ≤ 1 := by dsimp only [t₀]; split_ifs <;> omega
          omega
        have hle := Finset.card_le_card (hA_mono _ _ htop)
        omega
      obtain ⟨q, hqB, hAeq⟩ := hex_eq
      let k := t₀ + 2 * q
      have hk2_lt_m : k + 2 < m := by
        have : t₀ ≤ 1 := by dsimp only [t₀]; split_ifs <;> omega
        omega
      have hk2_le_yl : k + 2 ≤ y.path.length := le_of_lt (lt_of_lt_of_le hk2_lt_m hm_le)
      have hu_in_H : anc k ∈ H i.val := by
        rw [mem_H_iff]
        refine ⟨?_, anc (k + 2), hanc_gc k hk2_le_yl, hm_min (k + 2) hk2_lt_m,
          i, le_rfl, ⟨?_, ?_⟩, fun j' _ h2 => absurd h2 (by omega)⟩
        · rw [hanc_height k (by omega)]
          have : height y + k = (height y + t₀) + 2 * q := by omega
          rw [this]
          exact ht₀_even.add (even_two_mul q)
        · refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hy, ?_⟩⟩
          exact hanc_zero ▸ hanc_mono 0 (k + 2) (Nat.zero_le _)
        · intro z hz hzv
          have hz_in : z ∈ A (t₀ + 2 * (q + 1)) := Finset.mem_filter.mpr ⟨hz, by
            have : t₀ + 2 * (q + 1) = k + 2 := by omega
            rwa [this]⟩
          rw [← hAeq] at hz_in
          exact (Finset.mem_filter.mp hz_in).2
      exact hy_nz (hHY0 (anc k) hu_in_H y hy (hanc_zero ▸ hanc_mono 0 k (Nat.zero_le _)))
    refine ⟨x_star, hx_star_X, hx_star_nz, ?_⟩
    have hle := isAncestor_height_le hx_star_anc
    rw [hanc_height m hm_le] at hle
    omega

end Papers.arxiv_2107_05296
