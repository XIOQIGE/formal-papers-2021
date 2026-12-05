module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Bravo, Florencia Cubría, Marcelo
   Fiori, Vilmar Trevisan, "Characterization of digraphs with three complementarity
   eigenvalues", arXiv:2112.04097 (v2), https://arxiv.org/abs/2112.04097, DOI:
   https://doi.org/10.1007/s10801-023-01218-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04097.Preliminaries
public import Papers.arxiv_2112_04097.InftyDigraph
public import Papers.arxiv_2112_04097.FamiliesDefs

import Mathlib.Data.Set.Card

/-!
# Characterization of the `∞`-Family (Section 4.1)

Formalization of Section 4.1 (Theorem 4.1 and its vertex-count Corollary 4.2) of Diego Bravo,
Florencia Cubría, Marcelo Fiori, and Vilmar Trevisan, *Characterization of digraphs with three
complementarity eigenvalues* (`arXiv:2112.04097v2`).

## Main declarations

- `Papers.arxiv_2112_04097.cor_infty_subdigraph_card`: any finite loopless strongly connected
  digraph `D` with `#Π(D) = 3` containing a copy of `inftyDigraph r s` (`2 ≤ r`, `2 ≤ s`) has
  exactly `r + s - 1` vertices.
- `Papers.arxiv_2112_04097.thm_infty_family_characterization`: any finite loopless strongly
  connected digraph `D` with `#Π(D) = 3` containing an `∞`-subdigraph belongs to the `∞`-Family
  (`IsInInftyFamily D`).

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 4.1):
  - Theorem 4.1 (`\label{subdigrafoocho}`): `thm_infty_family_characterization`.
  - Corollary 4.2: `cor_infty_subdigraph_card`.
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

section InftyCharacterization

private lemma reflTransGen_induce_range_of_copy {U V : Type*} {G : Digraph U} {D : Digraph V}
    (f : G.Copy D) {a b : U} (hab : ReflTransGen G.Adj a b) :
    ReflTransGen (D.induce (Set.range f)).Adj ⟨f a, ⟨a, rfl⟩⟩ ⟨f b, ⟨b, rfl⟩⟩ := by
  induction hab with
  | refl => exact ReflTransGen.refl
  | @tail p q _ hpq ih => exact ih.tail (induce_adj.mpr (f.map_adj hpq))

private lemma walk_inc_left {r s : ℕ} (hs : 2 ≤ s) {D' : Digraph (Fin (r + s - 1))}
    (hle : inftyDigraph r s ≤ D') {S : Set (Fin (r + s - 1))}
    {a b : ℕ} (ha_le : a ≤ b) (hb_lt : b < r)
    (hall : ∀ (k : ℕ) (hk : k < r + s - 1), a ≤ k → k ≤ b → (⟨k, hk⟩ : Fin (r + s - 1)) ∈ S) :
    ReflTransGen (D'.induce S).Adj
      ⟨⟨a, by omega⟩, hall a (by omega) le_rfl ha_le⟩
      ⟨⟨b, by omega⟩, hall b (by omega) ha_le le_rfl⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha_le
  induction d with
  | zero =>
    exact (Subtype.ext (Fin.ext (by simp)) :
      (⟨⟨a + 0, by omega⟩, hall (a + 0) (by omega) ha_le le_rfl⟩ : S) =
        ⟨⟨a, by omega⟩, hall a (by omega) le_rfl ha_le⟩) ▸ ReflTransGen.refl
  | succ d ih =>
    have ih' := ih (by omega) (by omega) fun k hk h1 h2 ↦ hall k hk h1 (by omega)
    have hadj0 : (inftyDigraph r s).Adj ⟨a + d, by omega⟩ ⟨a + (d + 1), by omega⟩ := by
      rw [inftyDigraph_adj]
      exact Or.inl (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
    exact ih'.tail (induce_adj.mpr (hle hadj0))

private lemma walk_inc_right {r s : ℕ} {D' : Digraph (Fin (r + s - 1))}
    (hle : inftyDigraph r s ≤ D') {S : Set (Fin (r + s - 1))}
    {a b : ℕ} (hra : r ≤ a) (ha_le : a ≤ b) (hb_lt : b < r + s - 1)
    (hall : ∀ (k : ℕ) (hk : k < r + s - 1), a ≤ k → k ≤ b → (⟨k, hk⟩ : Fin (r + s - 1)) ∈ S) :
    ReflTransGen (D'.induce S).Adj
      ⟨⟨a, by omega⟩, hall a (by omega) le_rfl ha_le⟩
      ⟨⟨b, hb_lt⟩, hall b hb_lt ha_le le_rfl⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha_le
  induction d with
  | zero =>
    exact (Subtype.ext (Fin.ext (by simp)) :
      (⟨⟨a + 0, hb_lt⟩, hall (a + 0) hb_lt ha_le le_rfl⟩ : S) =
        ⟨⟨a, by omega⟩, hall a (by omega) le_rfl ha_le⟩) ▸ ReflTransGen.refl
  | succ d ih =>
    have ih' := ih (by omega) (by omega) fun k hk h1 h2 ↦ hall k hk h1 (by omega)
    have hadj0 : (inftyDigraph r s).Adj ⟨a + d, by omega⟩ ⟨a + (d + 1), hb_lt⟩ := by
      rw [inftyDigraph_adj]
      exact Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩))
    exact ih'.tail (induce_adj.mpr (hle hadj0))

/-- Corollary (Section 4.1, lines 456–458): if a finite loopless strongly connected digraph `D`
has three complementarity eigenvalues and contains an `∞(r, s)`-subdigraph (`2 ≤ r`, `2 ≤ s`),
then `Fintype.card V = r + s - 1`. -/
theorem cor_infty_subdigraph_card {V : Type*} [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) (hcard : D.complSpectrum.ncard = 3)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hcopy : (inftyDigraph r s).ContainsCopy D) :
    Fintype.card V = r + s - 1 := by
  obtain ⟨f⟩ := hcopy
  let S : Set V := Set.range f
  have h0_mem : f ⟨0, by omega⟩ ∈ S := ⟨⟨0, by omega⟩, rfl⟩
  have h1_mem : f ⟨1, by omega⟩ ∈ S := ⟨⟨1, by omega⟩, rfl⟩
  have hr_mem : f ⟨r, by omega⟩ ∈ S := ⟨⟨r, by omega⟩, rfl⟩
  have hSne : S.Nonempty := ⟨f ⟨0, by omega⟩, h0_mem⟩
  have hSsc : (D.induce S).IsStronglyConnected := by
    rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩
    exact reflTransGen_induce_range_of_copy f (inftyDigraph_isStronglyConnected hr hs a b)
  have hadj1 : D.Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) :=
    f.map_adj (by rw [inftyDigraph_adj]; left; left; exact ⟨by dsimp; omega, rfl⟩)
  have hadjr : D.Adj (f ⟨0, by omega⟩) (f ⟨r, by omega⟩) :=
    f.map_adj (by rw [inftyDigraph_adj]; right; left; exact ⟨rfl, hs, rfl⟩)
  have hne1r : (⟨f ⟨1, by omega⟩, h1_mem⟩ : S) ≠ ⟨f ⟨r, by omega⟩, hr_mem⟩ := by
    intro heq
    have hfin := f.injective (congrArg Subtype.val heq)
    exact absurd (congrArg Fin.val hfin) (by dsimp; omega)
  have hSU : S = Set.univ := by
    by_contra hproper
    exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD hSne hproper hSsc
      (u := ⟨f ⟨0, by omega⟩, h0_mem⟩) hne1r hadj1 hadjr hcard
  have hbij : Bijective f := ⟨f.injective, Set.range_eq_univ.mp hSU⟩
  simpa [Fintype.card_fin] using (Fintype.card_of_bijective hbij).symm

private lemma no_extra_arc_in_left_cycle {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {D' : Digraph (Fin (r + s - 1))} (hL : D'.IsLoopless) (hD' : D'.IsStronglyConnected)
    (hcard : D'.complSpectrum.ncard = 3) (hle : inftyDigraph r s ≤ D')
    {x y : Fin (r + s - 1)} (hx : x.val < r) (hy : y.val < r) (hxy : D'.Adj x y) :
    (inftyDigraph r s).Adj x y := by
  by_contra hnot
  let S : Set (Fin (r + s - 1)) := {u | u.val < r}
  have h0S : (⟨0, by omega⟩ : Fin (r + s - 1)) ∈ S := by change 0 < r; omega
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩, h0S⟩
  have hSU : S ≠ Set.univ := fun hU ↦ by
    have hm : (⟨r, by omega⟩ : Fin (r + s - 1)) ∈ S := hU ▸ Set.mem_univ _
    change r < r at hm; omega
  have hleS : (inftyDigraph r s).induce S ≤ D'.induce S := fun _ _ h ↦
    induce_adj.mpr (hle (induce_adj.mp h))
  have hcycS : ((inftyDigraph r s).induce S).IsCycleDigraph :=
    isCycleDigraph_iff.mpr ⟨r, hr, inftyDigraph_cycleL_iso hr hs⟩
  have hSsc : (D'.induce S).IsStronglyConnected := hcycS.isStronglyConnected.mono hleS
  let succX : Fin (r + s - 1) := if x.val + 1 < r then ⟨x.val + 1, by omega⟩ else ⟨0, by omega⟩
  have hsucc_mem : succX ∈ S := by
    change succX.val < r
    dsimp [succX]
    split_ifs with h1
    · exact h1
    · dsimp; omega
  have hsucc_adj0 : (inftyDigraph r s).Adj x succX := by
    rw [inftyDigraph_adj]
    left
    dsimp [succX]
    split_ifs with h1
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr ⟨hr, by omega, rfl⟩
  have hne : (⟨succX, hsucc_mem⟩ : S) ≠ ⟨y, hy⟩ := by
    intro heq
    have hval : succX = y := congrArg Subtype.val heq
    exact hnot (hval ▸ hsucc_adj0)
  exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD' hSne hSU hSsc
    (u := ⟨x, hx⟩) hne (hle hsucc_adj0) hxy hcard

private lemma cross_arc_left_to_right {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {D' : Digraph (Fin (r + s - 1))} (hL : D'.IsLoopless) (hD' : D'.IsStronglyConnected)
    (hcard : D'.complSpectrum.ncard = 3) (hle : inftyDigraph r s ≤ D')
    {x y : Fin (r + s - 1)} (hx1 : 1 ≤ x.val) (hxr : x.val < r) (hyr : r ≤ y.val)
    (hxy : D'.Adj x y) : x.val = r - 1 ∧ y.val = r := by
  have hylt := y.isLt
  have hx_eq : x.val = r - 1 := by
    by_contra hx_ne
    have hx_lt : x.val < r - 1 := by omega
    let S : Set (Fin (r + s - 1)) := {u | u.val ≤ x.val ∨ r ≤ u.val}
    have h0S : (⟨0, by omega⟩ : Fin (r + s - 1)) ∈ S := Or.inl (Nat.zero_le _)
    have h1S : (⟨1, by omega⟩ : Fin (r + s - 1)) ∈ S := Or.inl hx1
    have hrS : (⟨r, by omega⟩ : Fin (r + s - 1)) ∈ S := Or.inr le_rfl
    have hxS : x ∈ S := Or.inl le_rfl
    have hyS : y ∈ S := Or.inr hyr
    have hs2S : (⟨r + s - 2, by omega⟩ : Fin (r + s - 1)) ∈ S :=
      Or.inr (show r ≤ r + s - 2 by omega)
    have hSne : S.Nonempty := ⟨⟨0, by omega⟩, h0S⟩
    have hSU : S ≠ Set.univ := fun hU ↦ by
      have hm : (⟨r - 1, by omega⟩ : Fin (r + s - 1)) ∈ S := hU ▸ Set.mem_univ _
      change r - 1 ≤ x.val ∨ r ≤ r - 1 at hm; omega
    have hfrom0 : ∀ z : S, ReflTransGen (D'.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z := fun z ↦ by
      rcases z.2 with hzx | hzr
      · have hw := walk_inc_left hs hle (S := S)
          (Nat.zero_le z.1.val) (by omega) fun k _ _ hkb ↦ Or.inl (hkb.trans hzx)
        have heq : (⟨⟨z.1.val, by omega⟩, _⟩ : S) = z := Subtype.ext (Fin.ext rfl)
        rwa [heq] at hw
      · have h0r : (D'.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ ⟨⟨r, by omega⟩, hrS⟩ :=
          induce_adj.mpr (hle (by rw [inftyDigraph_adj]; right; left; exact ⟨rfl, hs, rfl⟩))
        have hw := walk_inc_right hle (S := S) le_rfl hzr z.1.isLt
          fun k _ h1 _ ↦ Or.inr h1
        have heq : (⟨⟨z.1.val, z.1.isLt⟩, _⟩ : S) = z := Subtype.ext (Fin.ext rfl)
        rw [heq] at hw
        exact (ReflTransGen.single h0r).trans hw
    have hto0 : ∀ z : S, ReflTransGen (D'.induce S).Adj z ⟨⟨0, by omega⟩, h0S⟩ := fun z ↦ by
      have hy_to_end := walk_inc_right hle (S := S) hyr (by omega : y.val ≤ r + s - 2) (by omega)
        fun k _ h1 _ ↦ Or.inr (hyr.trans h1)
      have heq_y : (⟨⟨y.val, by omega⟩, _⟩ : S) = ⟨y, hyS⟩ := Subtype.ext (Fin.ext rfl)
      rw [heq_y] at hy_to_end
      have hend0 : (D'.induce S).Adj ⟨⟨r + s - 2, by omega⟩, hs2S⟩ ⟨⟨0, by omega⟩, h0S⟩ :=
        induce_adj.mpr (hle (by rw [inftyDigraph_adj]; right; right; right; exact ⟨hs, rfl, rfl⟩))
      have hy0 : ReflTransGen (D'.induce S).Adj ⟨y, hyS⟩ ⟨⟨0, by omega⟩, h0S⟩ :=
        hy_to_end.tail hend0
      rcases z.2 with hzx | hzr
      · have hw := walk_inc_left hs hle (S := S) hzx hxr fun k _ _ hkb ↦ Or.inl hkb
        have heq1 : (⟨⟨z.1.val, by omega⟩, _⟩ : S) = z := Subtype.ext (Fin.ext rfl)
        have heq2 : (⟨⟨x.val, by omega⟩, _⟩ : S) = ⟨x, hxS⟩ := Subtype.ext (Fin.ext rfl)
        rw [heq1, heq2] at hw
        exact (hw.tail (induce_adj.mpr hxy)).trans hy0
      · have hw := walk_inc_right hle (S := S) hzr (by omega : z.1.val ≤ r + s - 2) (by omega)
          fun k _ h1 _ ↦ Or.inr (hzr.trans h1)
        have heq1 : (⟨⟨z.1.val, by omega⟩, _⟩ : S) = z := Subtype.ext (Fin.ext rfl)
        rw [heq1] at hw
        exact hw.tail hend0
    have hSsc : (D'.induce S).IsStronglyConnected := fun a b ↦ (hto0 a).trans (hfrom0 b)
    have h1_adj : D'.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      hle (by rw [inftyDigraph_adj]; left; left; exact ⟨by dsimp; omega, rfl⟩)
    have hr_adj : D'.Adj ⟨0, by omega⟩ ⟨r, by omega⟩ :=
      hle (by rw [inftyDigraph_adj]; right; left; exact ⟨rfl, hs, rfl⟩)
    have hne : (⟨⟨1, by omega⟩, h1S⟩ : S) ≠ ⟨⟨r, by omega⟩, hrS⟩ :=
      fun h ↦ by have := congrArg (fun w : S ↦ w.1.val) h; dsimp at this; omega
    exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD' hSne hSU hSsc
      (u := ⟨⟨0, by omega⟩, h0S⟩) hne h1_adj hr_adj hcard
  refine ⟨hx_eq, ?_⟩
  by_contra hy_ne
  have hy_gt : r < y.val := by omega
  let S : Set (Fin (r + s - 1)) := {u | u.val < r ∨ y.val ≤ u.val}
  have h0S : (⟨0, by omega⟩ : Fin (r + s - 1)) ∈ S := Or.inl (show 0 < r by omega)
  have hr1S : (⟨r - 1, by omega⟩ : Fin (r + s - 1)) ∈ S := Or.inl (show r - 1 < r by omega)
  have hxS : x ∈ S := Or.inl hxr
  have hyS : y ∈ S := Or.inr le_rfl
  have hs2S : (⟨r + s - 2, by omega⟩ : Fin (r + s - 1)) ∈ S :=
    Or.inr (show y.val ≤ r + s - 2 by omega)
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩, h0S⟩
  have hSU : S ≠ Set.univ := fun hU ↦ by
    have hm : (⟨r, by omega⟩ : Fin (r + s - 1)) ∈ S := hU ▸ Set.mem_univ _
    change r < r ∨ y.val ≤ r at hm; omega
  have hr1_eq_x : (⟨⟨r - 1, by omega⟩, hr1S⟩ : S) = ⟨x, hxS⟩ :=
    Subtype.ext (Fin.ext hx_eq.symm)
  have hfrom0 : ∀ z : S, ReflTransGen (D'.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z := fun z ↦ by
    have h0_to_r1 := walk_inc_left hs hle (S := S)
      (Nat.zero_le (r - 1)) (by omega) fun k _ _ hkb ↦ Or.inl (show k < r by omega)
    rcases z.2 with hzr | hyz
    · have hw := walk_inc_left hs hle (S := S)
        (Nat.zero_le z.1.val) hzr fun k _ _ hkb ↦ Or.inl (show k < r by omega)
      have heq : (⟨⟨z.1.val, by omega⟩, _⟩ : S) = z := Subtype.ext (Fin.ext rfl)
      rwa [heq] at hw
    · have hw := walk_inc_right hle (S := S) (by omega : r ≤ y.val) hyz z.1.isLt
        fun k _ h1 _ ↦ Or.inr h1
      have heq_y : (⟨⟨y.val, by omega⟩, _⟩ : S) = ⟨y, hyS⟩ := Subtype.ext (Fin.ext rfl)
      have heq_z : (⟨⟨z.1.val, z.1.isLt⟩, _⟩ : S) = z := Subtype.ext (Fin.ext rfl)
      rw [heq_y, heq_z] at hw
      rw [hr1_eq_x] at h0_to_r1
      exact (h0_to_r1.tail (induce_adj.mpr hxy)).trans hw
  have hto0 : ∀ z : S, ReflTransGen (D'.induce S).Adj z ⟨⟨0, by omega⟩, h0S⟩ := fun z ↦ by
    have hr1_0 : (D'.induce S).Adj ⟨⟨r - 1, by omega⟩, hr1S⟩ ⟨⟨0, by omega⟩, h0S⟩ :=
      induce_adj.mpr (hle (by rw [inftyDigraph_adj]; left; right; exact ⟨hr, rfl, rfl⟩))
    have hs2_0 : (D'.induce S).Adj ⟨⟨r + s - 2, by omega⟩, hs2S⟩ ⟨⟨0, by omega⟩, h0S⟩ :=
      induce_adj.mpr (hle (by rw [inftyDigraph_adj]; right; right; right; exact ⟨hs, rfl, rfl⟩))
    rcases z.2 with hzr | hyz
    · have hw := walk_inc_left hs hle (S := S)
        (by omega : z.1.val ≤ r - 1) (by omega) fun k _ _ hkb ↦ Or.inl (show k < r by omega)
      have heq : (⟨⟨z.1.val, by omega⟩, _⟩ : S) = z := Subtype.ext (Fin.ext rfl)
      rw [heq] at hw
      exact hw.tail hr1_0
    · have hw := walk_inc_right hle (S := S) (by omega : r ≤ z.1.val)
        (by omega : z.1.val ≤ r + s - 2) (by omega) fun k _ h1 _ ↦ Or.inr (hyz.trans h1)
      have heq : (⟨⟨z.1.val, by omega⟩, _⟩ : S) = z := Subtype.ext (Fin.ext rfl)
      rw [heq] at hw
      exact hw.tail hs2_0
  have hSsc : (D'.induce S).IsStronglyConnected := fun a b ↦ (hto0 a).trans (hfrom0 b)
  have hr1_adj : D'.Adj ⟨r - 1, by omega⟩ ⟨0, by omega⟩ :=
    hle (by rw [inftyDigraph_adj]; left; right; exact ⟨hr, rfl, rfl⟩)
  have hs2_adj : D'.Adj ⟨r + s - 2, by omega⟩ ⟨0, by omega⟩ :=
    hle (by rw [inftyDigraph_adj]; right; right; right; exact ⟨hs, rfl, rfl⟩)
  have hne : (⟨⟨r - 1, by omega⟩, hr1S⟩ : S) ≠ ⟨⟨r + s - 2, by omega⟩, hs2S⟩ :=
    fun h ↦ by have := congrArg (fun w : S ↦ w.1.val) h; dsimp at this; omega
  exact not_ncard_complSpectrum_eq_three_of_induce_two_in_adj hL hD' hSne hSU hSsc
    (u := ⟨⟨0, by omega⟩, h0S⟩) hne hr1_adj hs2_adj hcard

private lemma swapFun_infty_adj_iff {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (u v : Fin (r + s - 1)) :
    (inftyDigraph s r).Adj (inftySwapFun hr hs u) (inftySwapFun hr hs v) ↔
      (inftyDigraph r s).Adj u v := by
  have hfwd : ∀ {r' s' : ℕ} (hr' : 2 ≤ r') (hs' : 2 ≤ s') {a b : Fin (r' + s' - 1)},
      (inftyDigraph r' s').Adj a b →
      (inftyDigraph s' r').Adj (inftySwapFun hr' hs' a) (inftySwapFun hr' hs' b) := by
    intro r' s' hr' hs' a b hab
    rw [inftyDigraph_adj] at hab ⊢
    have ha := a.isLt; have hb := b.isLt
    rcases hab with ((⟨h1, h2⟩ | ⟨_, h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩))
    · by_cases ha0 : a.val = 0
      · exact Or.inr (Or.inl ⟨inftySwapFun_val_zero hr' hs' ha0, hr',
          by rw [inftySwapFun_val_lt hr' hs' (by omega) (by omega)]; omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [inftySwapFun_val_lt hr' hs' ha0 (by omega)]; omega,
          by rw [inftySwapFun_val_lt hr' hs' ha0 (by omega)]; omega,
          by rw [inftySwapFun_val_lt hr' hs' ha0 (by omega),
               inftySwapFun_val_lt hr' hs' (by omega) (by omega)]; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hr',
        by rw [inftySwapFun_val_lt hr' hs' (by omega) (by omega)]; omega,
        inftySwapFun_val_zero hr' hs' h2⟩))
    · exact Or.inl (Or.inl ⟨by rw [inftySwapFun_val_zero hr' hs' h1]; omega,
        by rw [inftySwapFun_val_zero hr' hs' h1, inftySwapFun_val_ge hr' hs' (by omega)]; omega⟩)
    · exact Or.inl (Or.inl ⟨by rw [inftySwapFun_val_ge hr' hs' (by omega)]; omega,
        by rw [inftySwapFun_val_ge hr' hs' (by omega),
             inftySwapFun_val_ge hr' hs' (by omega)]; omega⟩)
    · exact Or.inl (Or.inr ⟨hs', by rw [inftySwapFun_val_ge hr' hs' (by omega)]; omega,
        inftySwapFun_val_zero hr' hs' h2⟩)
  refine ⟨fun h ↦ ?_, hfwd hr hs⟩
  have h1 := hfwd hs hr h
  rwa [inftySwapFun_invol hr hs u, inftySwapFun_invol hr hs v] at h1

/-- Theorem `\label{subdigrafoocho}` (Section 4.1): if a finite loopless strongly connected
digraph `D` has three complementarity eigenvalues and contains an `∞`-subdigraph, then `D` belongs
to the `∞`-Family (`IsInInftyFamily D`). -/
theorem thm_infty_family_characterization {V : Type*} [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) (hcard : D.complSpectrum.ncard = 3)
    (hinf : HasInftySubdigraph D) : IsInInftyFamily D := by
  obtain ⟨r, s, hr, hs, hcopy⟩ := hasInftySubdigraph_iff.mp hinf
  have hcardV : Fintype.card V = r + s - 1 :=
    cor_infty_subdigraph_card hL hD hcard hr hs hcopy
  obtain ⟨f⟩ := hcopy
  have hsurj : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, by rw [Fintype.card_fin, hcardV]⟩).2
  let e : Fin (r + s - 1) ≃ V := Equiv.ofBijective f ⟨f.injective, hsurj⟩
  let D' : Digraph (Fin (r + s - 1)) := D.mapEquiv e.symm
  have φ : D'.Iso D := (D.isoMapEquiv e.symm).symm
  have hL' : D'.IsLoopless := φ.isLoopless_iff.mpr hL
  have hD' : D'.IsStronglyConnected := (isStronglyConnected_mapEquiv_iff).mpr hD
  have hcard' : D'.complSpectrum.ncard = 3 := by rw [φ.complSpectrum_eq, hcard]
  have hle : inftyDigraph r s ≤ D' := fun u v huv ↦ by
    rw [mapEquiv_adj, Equiv.symm_symm]
    exact f.map_adj huv
  -- Dualize to swapped petals via `inftySwapFun`.
  let esw : Fin (r + s - 1) ≃ Fin (s + r - 1) :=
    ⟨inftySwapFun hr hs, inftySwapFun hs hr, inftySwapFun_invol hr hs, inftySwapFun_invol hs hr⟩
  let Dswap : Digraph (Fin (s + r - 1)) := D'.mapEquiv esw
  have ψswap : D'.Iso Dswap := D'.isoMapEquiv esw
  have hL_sw : Dswap.IsLoopless := ψswap.isLoopless_iff.mp hL'
  have hD_sw : Dswap.IsStronglyConnected := (isStronglyConnected_mapEquiv_iff).mpr hD'
  have hcard_sw : Dswap.complSpectrum.ncard = 3 := by rw [← ψswap.complSpectrum_eq, hcard']
  have hle_sw : inftyDigraph s r ≤ Dswap := fun u v huv ↦ by
    rw [mapEquiv_adj]
    exact hle ((swapFun_infty_adj_iff hs hr u v).mpr huv)
  have hno_right : ∀ {x y : Fin (r + s - 1)}, (x.val = 0 ∨ r ≤ x.val) →
      (y.val = 0 ∨ r ≤ y.val) → D'.Adj x y → (inftyDigraph r s).Adj x y := by
    intro x y hx hy hxy
    have hx_sw : (inftySwapFun hr hs x).val < s := by
      have := x.isLt
      rcases hx with hx0 | hxr
      · rw [inftySwapFun_val_zero hr hs hx0]; omega
      · rw [inftySwapFun_val_ge hr hs (by omega)]; omega
    have hy_sw : (inftySwapFun hr hs y).val < s := by
      have := y.isLt
      rcases hy with hy0 | hyr
      · rw [inftySwapFun_val_zero hr hs hy0]; omega
      · rw [inftySwapFun_val_ge hr hs (by omega)]; omega
    have hxy_sw : Dswap.Adj (inftySwapFun hr hs x) (inftySwapFun hr hs y) := by
      rw [mapEquiv_adj]
      change D'.Adj (inftySwapFun hs hr (inftySwapFun hr hs x))
        (inftySwapFun hs hr (inftySwapFun hr hs y))
      rwa [inftySwapFun_invol hr hs x, inftySwapFun_invol hr hs y]
    have hinf_sw := no_extra_arc_in_left_cycle hs hr hL_sw hD_sw hcard_sw hle_sw hx_sw hy_sw hxy_sw
    exact (swapFun_infty_adj_iff hr hs x y).mp hinf_sw
  have hcross_RL : ∀ {x y : Fin (r + s - 1)}, r ≤ x.val → 1 ≤ y.val → y.val < r →
      D'.Adj x y → x.val = r + s - 2 ∧ y.val = 1 := by
    intro x y hxr hy1 hyr hxy
    have hxlt := x.isLt
    have hx_sw1 : 1 ≤ (inftySwapFun hr hs x).val := by
      rw [inftySwapFun_val_ge hr hs (by omega)]; omega
    have hx_sws : (inftySwapFun hr hs x).val < s := by
      rw [inftySwapFun_val_ge hr hs (by omega)]; omega
    have hy_sws : s ≤ (inftySwapFun hr hs y).val := by
      rw [inftySwapFun_val_lt hr hs (by omega) hyr]; omega
    have hxy_sw : Dswap.Adj (inftySwapFun hr hs x) (inftySwapFun hr hs y) := by
      rw [mapEquiv_adj]
      change D'.Adj (inftySwapFun hs hr (inftySwapFun hr hs x))
        (inftySwapFun hs hr (inftySwapFun hr hs y))
      rwa [inftySwapFun_invol hr hs x, inftySwapFun_invol hr hs y]
    obtain ⟨h1, h2⟩ := cross_arc_left_to_right hs hr hL_sw hD_sw hcard_sw hle_sw
      hx_sw1 hx_sws hy_sws hxy_sw
    rw [inftySwapFun_val_ge hr hs (by omega)] at h1
    rw [inftySwapFun_val_lt hr hs (by omega) hyr] at h2
    exact ⟨by omega, by omega⟩
  have hadj_iff : ∀ u v : Fin (r + s - 1), D'.Adj u v ↔
      (inftyDigraph r s).Adj u v ∨
        (u.val = r - 1 ∧ v.val = r ∧ D'.Adj ⟨r - 1, by omega⟩ ⟨r, by omega⟩) ∨
        (u.val = r + s - 2 ∧ v.val = 1 ∧ D'.Adj ⟨r + s - 2, by omega⟩ ⟨1, by omega⟩) := by
    intro u v
    refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
    · by_cases hu0 : u.val = 0
      · by_cases hvr : v.val < r
        · exact Or.inl (no_extra_arc_in_left_cycle hr hs hL' hD' hcard' hle
            (by omega) hvr huv)
        · exact Or.inl (hno_right (Or.inl hu0) (Or.inr (by omega)) huv)
      · by_cases hv0 : v.val = 0
        · by_cases hur : u.val < r
          · exact Or.inl (no_extra_arc_in_left_cycle hr hs hL' hD' hcard' hle
              hur (by omega) huv)
          · exact Or.inl (hno_right (Or.inr (by omega)) (Or.inl hv0) huv)
        · by_cases hur : u.val < r <;> by_cases hvr : v.val < r
          · exact Or.inl (no_extra_arc_in_left_cycle hr hs hL' hD' hcard' hle hur hvr huv)
          · obtain ⟨hu_eq, hv_eq⟩ := cross_arc_left_to_right hr hs hL' hD' hcard' hle
              (by omega) hur (by omega) huv
            have hu' : u = ⟨r - 1, by omega⟩ := Fin.ext hu_eq
            have hv' : v = ⟨r, by omega⟩ := Fin.ext hv_eq
            exact Or.inr (Or.inl ⟨hu_eq, hv_eq, hu' ▸ hv' ▸ huv⟩)
          · obtain ⟨hu_eq, hv_eq⟩ := hcross_RL (by omega) (by omega) hvr huv
            have hu' : u = ⟨r + s - 2, by omega⟩ := Fin.ext hu_eq
            have hv' : v = ⟨1, by omega⟩ := Fin.ext hv_eq
            exact Or.inr (Or.inr ⟨hu_eq, hv_eq, hu' ▸ hv' ▸ huv⟩)
          · exact Or.inl (hno_right (Or.inr (by omega)) (Or.inr (by omega)) huv)
    · rcases h with hinf | ⟨hu, hv, hadj⟩ | ⟨hu, hv, hadj⟩
      · exact hle hinf
      · exact (Fin.ext hu : u = ⟨r - 1, by omega⟩).symm ▸
          (Fin.ext hv : v = ⟨r, by omega⟩).symm ▸ hadj
      · exact (Fin.ext hu : u = ⟨r + s - 2, by omega⟩).symm ▸
          (Fin.ext hv : v = ⟨1, by omega⟩).symm ▸ hadj
  rw [← Iso_isInInftyFamily_iff φ, isInInftyFamily_iff, isInftyDigraph_iff,
    isType1Digraph_iff, isType2Digraph_iff]
  by_cases he1 : D'.Adj ⟨r - 1, by omega⟩ ⟨r, by omega⟩ <;>
    by_cases he2 : D'.Adj ⟨r + s - 2, by omega⟩ ⟨1, by omega⟩
  · -- Both extra arcs present: `D' = type2Digraph r s`.
    have heq : D' = type2Digraph r s := by
      ext u v
      rw [hadj_iff u v, type2Digraph_adj]
      simp [he1, he2, hr, hs]
    exact Or.inr (Or.inr ⟨r, s, hr, hs, ⟨heq ▸ RelIso.refl _⟩⟩)
  · -- Only `(r - 1, r)` present: `D' = type1Digraph r s`.
    have heq : D' = type1Digraph r s := by
      ext u v
      rw [hadj_iff u v, type1Digraph_adj]
      simp [he1, he2, hr, hs]
    exact Or.inr (Or.inl ⟨r, s, hr, hs, ⟨heq ▸ RelIso.refl _⟩⟩)
  · -- Only `(r + s - 2, 1)` present: `Dswap = type1Digraph s r`.
    have heq : Dswap = type1Digraph s r := by
      ext u v
      rw [mapEquiv_adj]
      change D'.Adj (inftySwapFun hs hr u) (inftySwapFun hs hr v) ↔ (type1Digraph s r).Adj u v
      rw [hadj_iff, type1Digraph_adj]
      simp only [he1, he2, and_false, and_true, false_or]
      refine or_congr (swapFun_infty_adj_iff hs hr u v)
        ⟨fun ⟨hu, hv⟩ ↦ ⟨hs, hr, ?_, ?_⟩, fun ⟨_, _, hu, hv⟩ ↦ ⟨?_, ?_⟩⟩
      · have h1 := congrArg (inftySwapFun hr hs) (Fin.ext hu :
            inftySwapFun hs hr u = ⟨r + s - 2, by omega⟩)
        rw [inftySwapFun_invol hs hr u] at h1
        rw [h1, inftySwapFun_val_ge hr hs (by dsimp; omega)]
        dsimp; omega
      · have h1 := congrArg (inftySwapFun hr hs) (Fin.ext hv :
            inftySwapFun hs hr v = ⟨1, by omega⟩)
        rw [inftySwapFun_invol hs hr v] at h1
        rw [h1, inftySwapFun_val_lt hr hs (by dsimp; omega) (by dsimp; omega)]
        dsimp
      · have hu' : u = ⟨s - 1, by omega⟩ := Fin.ext hu
        rw [hu', inftySwapFun_val_lt hs hr (by dsimp; omega) (by dsimp; omega)]
        dsimp; omega
      · have hv' : v = ⟨s, by omega⟩ := Fin.ext hv
        rw [hv', inftySwapFun_val_ge hs hr (by dsimp; omega)]
        dsimp; omega
    exact Or.inr (Or.inl ⟨s, r, hs, hr, ⟨heq ▸ ψswap⟩⟩)
  · -- Neither extra arc present: `D' = inftyDigraph r s`.
    have heq : D' = inftyDigraph r s := by
      ext u v
      rw [hadj_iff u v]
      simp [he1, he2]
    exact Or.inl ⟨r, s, hr, hs, ⟨heq ▸ RelIso.refl _⟩⟩

end InftyCharacterization

end Papers.arxiv_2112_04097
