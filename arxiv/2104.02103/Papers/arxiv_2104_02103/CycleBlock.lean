module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghazaleh Parvini, David Fernández-Baca,
   "Exact Algorithms for No-Rainbow Coloring and Phylogenetic Decisiveness", arXiv:2104.02103,
   https://arxiv.org/abs/2104.02103. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02103.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Cyclic-Block Uniform Hypergraph Family

This module constructs the `r`-uniform hypergraph family `cycleBlockHypergraph r s` on
`Fin s × Fin r` (`n = r * s` vertices) used in `Refutation.lean` to refute the success-probability
bounds of Lemma 4 (`lem:localSearch`, `main.tex:348–350`) and Theorem 2 (`main.tex:376–379`) of
Parvini and Fernández-Baca (`arXiv:2104.02103`).

## Main definitions

- `cycleAdj`, `cycleNext`, `cycleRot`: cycle adjacency, clockwise successor, and vertex rotation
  on `Fin s`.
- `IsCycleBlockEdge`, `cycleBlockHypergraph`, `canonBlockColoring`: the `r`-uniform cyclic-block
  hypergraph `H_cyc^+(r, s)` on `Fin s × Fin r` and its canonical block coloring `v ↦ v.2`.
- `CoversAllParts`, `MatchesTargetOn`, `badSet`: transversal coverage, target-matching invariant,
  and unfrozen bad vertex set.

## Main results

- `exists_cycleAdj_boundary`, `cycleAdj_rot`, `cycleAdj_interior_bounds`: connectedness and
  interval-isolation properties of the cycle `C_s`.
- `isNoRainbowColoring_canonBlockColoring`, `unique_noRainbowColoring_cycleBlockHypergraph`:
  exact classification showing every no-rainbow `r`-coloring of `cycleBlockHypergraph r s`
  (`r ≥ 3`, `s ≥ 2`) is a color permutation of `canonBlockColoring`.
- `exists_edge_card_inter_eq_sub_one_of_ne_univ`, `rainbow_inter_edge_spec`,
  `inducesRainbowEdgeIn_of_wrong_recolor`: structural invariants governing `RandLocalSearch` steps
  on `cycleBlockHypergraph r s`.
-/

public section

open Finset

namespace Papers.arxiv_2104_02103

section CycleGraph

/-- Adjacency in the `s`-cycle `C_s` on `Fin s`. -/
def cycleAdj (s : ℕ) (a b : Fin s) : Prop :=
  (a.val + 1) % s = b.val ∨ (b.val + 1) % s = a.val

instance instDecidableCycleAdj (s : ℕ) (a b : Fin s) : Decidable (cycleAdj s a b) :=
  decidable_of_iff ((a.val + 1) % s = b.val ∨ (b.val + 1) % s = a.val) (by rfl)

/-- Symmetry of `cycleAdj`. -/
theorem cycleAdj_symm {s : ℕ} {a b : Fin s} (h : cycleAdj s a b) : cycleAdj s b a :=
  h.symm

/-- Clockwise step on `Fin s` for `1 ≤ s`. -/
def cycleNext (s : ℕ) (hs : 1 ≤ s) (a : Fin s) : Fin s :=
  ⟨(a.val + 1) % s, Nat.mod_lt _ (by omega)⟩

/-- Every vertex is adjacent in `C_s` to its clockwise successor. -/
theorem cycleAdj_cycleNext (s : ℕ) (hs : 1 ≤ s) (a : Fin s) :
    cycleAdj s a (cycleNext s hs a) :=
  Or.inl rfl

/-- Connectedness of `C_s`: any proper nonempty subset `S ⊂ Fin s` has an edge crossing its
boundary. -/
theorem exists_cycleAdj_boundary {s : ℕ} (hs : 1 ≤ s) {S : Finset (Fin s)}
    (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∃ a ∈ S, ∃ b : Fin s, b ∉ S ∧ cycleAdj s a b := by
  by_contra hno
  push Not at hno
  have hstep : ∀ a ∈ S, cycleNext s hs a ∈ S := by
    intro a ha
    by_contra hnot
    exact hno a ha (cycleNext s hs a) hnot (cycleAdj_cycleNext s hs a)
  obtain ⟨a₀, ha₀⟩ := hne
  have hiter : ∀ k : ℕ, (⟨(a₀.val + k) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) ∈ S := by
    intro k
    induction k with
    | zero =>
      have : (⟨(a₀.val + 0) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = a₀ := by
        ext
        simp [Nat.mod_eq_of_lt a₀.isLt]
      rw [this]
      exact ha₀
    | succ k ih =>
      have hnext := hstep _ ih
      have heq : cycleNext s hs ⟨(a₀.val + k) % s, Nat.mod_lt _ (by omega)⟩ =
          ⟨(a₀.val + (k + 1)) % s, Nat.mod_lt _ (by omega)⟩ := by
        ext
        simp only [cycleNext]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [← heq]
      exact hnext
  apply hproper
  ext x
  simp only [mem_univ, iff_true]
  let k := (x.val + s - a₀.val) % s
  have hmod : (a₀.val + k) % s = x.val := by
    have haLt : a₀.val < s := a₀.isLt
    have hxLt : x.val < s := x.isLt
    have h1 : a₀.val + (x.val + s - a₀.val) = x.val + s := by omega
    calc (a₀.val + (x.val + s - a₀.val) % s) % s
        = (a₀.val + (x.val + s - a₀.val)) % s := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (x.val + s) % s := by rw [h1]
      _ = x.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hxLt]
  have hx : (⟨(a₀.val + k) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = x := by
    ext
    exact hmod
  rw [← hx]
  exact hiter k

/-- Rotation of `Fin s` sending `k₀` to `0`. -/
def cycleRot (s : ℕ) (hs : 1 ≤ s) (k₀ : Fin s) : Fin s ≃ Fin s where
  toFun a := ⟨(a.val + s - k₀.val) % s, Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(x.val + k₀.val) % s, Nat.mod_lt _ (by omega)⟩
  left_inv a := by
    ext
    have ha : a.val < s := a.isLt
    have hk : k₀.val < s := k₀.isLt
    have h1 : a.val + s - k₀.val + k₀.val = a.val + s := by omega
    calc ((a.val + s - k₀.val) % s + k₀.val) % s
        = (a.val + s - k₀.val + k₀.val) % s := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (a.val + s) % s := by rw [h1]
      _ = a.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  right_inv x := by
    ext
    dsimp only
    have hx : x.val < s := x.isLt
    have hk : k₀.val < s := k₀.isLt
    have h1 : x.val + k₀.val + s - k₀.val = x.val + s := by omega
    by_cases hlt : x.val + k₀.val < s
    · have hmod : (x.val + k₀.val) % s = x.val + k₀.val := Nat.mod_eq_of_lt hlt
      rw [hmod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have hmod : (x.val + k₀.val) % s = x.val + k₀.val - s := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      have h2 : x.val + k₀.val - s + s - k₀.val = x.val := by omega
      rw [hmod, h2, Nat.mod_eq_of_lt hx]

/-- `cycleRot s hs k₀` maps `k₀` to `0`. -/
@[simp]
theorem cycleRot_self (s : ℕ) (hs : 1 ≤ s) (k₀ : Fin s) :
    (cycleRot s hs k₀ k₀).val = 0 := by
  have hk : k₀.val < s := k₀.isLt
  have h1 : k₀.val + s - k₀.val = s := by omega
  simp [cycleRot, h1]

/-- `cycleRot` preserves clockwise steps modulo `s`. -/
private theorem cycleRot_succ_mod {s : ℕ} (hs : 1 ≤ s) (k₀ a b : Fin s)
    (h : (a.val + 1) % s = b.val) :
    ((cycleRot s hs k₀ a).val + 1) % s = (cycleRot s hs k₀ b).val := by
  have ha : a.val < s := a.isLt
  have hk : k₀.val < s := k₀.isLt
  simp only [cycleRot, Equiv.coe_fn_mk]
  have h1 : a.val + s - k₀.val + 1 = (a.val + 1) + (s - k₀.val) := by omega
  have h2 : b.val + s - k₀.val = b.val + (s - k₀.val) := by omega
  calc ((a.val + s - k₀.val) % s + 1) % s
      = (a.val + s - k₀.val + 1) % s := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = ((a.val + 1) + (s - k₀.val)) % s := by rw [h1]
    _ = ((a.val + 1) % s + (s - k₀.val) % s) % s := Nat.add_mod ..
    _ = (b.val + (s - k₀.val) % s) % s := by rw [h]
    _ = (b.val + (s - k₀.val)) % s := by rw [Nat.add_mod b.val, Nat.mod_mod, ← Nat.add_mod]
    _ = (b.val + s - k₀.val) % s := by rw [← h2]

/-- `cycleRot` preserves cycle adjacency. -/
theorem cycleAdj_rot {s : ℕ} (hs : 1 ≤ s) (k₀ a b : Fin s) (h : cycleAdj s a b) :
    cycleAdj s (cycleRot s hs k₀ a) (cycleRot s hs k₀ b) := by
  rcases h with h | h
  · exact Or.inl (cycleRot_succ_mod hs k₀ a b h)
  · exact Or.inr (cycleRot_succ_mod hs k₀ b a h)

/-- An interior vertex of a strict interval `(g₁, g₂) ⊂ {1, ..., s - 1}` has all cycle neighbors
inside `[g₁, g₂]`. -/
theorem cycleAdj_interior_bounds {s : ℕ} {g₁ g₂ x y : Fin s}
    (hg1 : 1 ≤ g₁.val) (h1 : g₁.val < y.val) (h2 : y.val < g₂.val)
    (hadj : cycleAdj s x y) : g₁.val ≤ x.val ∧ x.val ≤ g₂.val := by
  have hx : x.val < s := x.isLt
  have hg2 : g₂.val < s := g₂.isLt
  rcases hadj with h | h
  · by_cases hx1 : x.val + 1 < s
    · rw [Nat.mod_eq_of_lt hx1] at h
      omega
    · have hxeq : x.val + 1 = s := by omega
      rw [hxeq, Nat.mod_self] at h
      omega
  · have hy1 : y.val + 1 < s := by omega
    rw [Nat.mod_eq_of_lt hy1] at h
    omega

end CycleGraph

section CycleBlockHypergraph

/-- Edge predicate for `cycleBlockHypergraph r s`: an `r`-subset of `Fin s × Fin r` either touches
at most `r - 2` blocks, or touches `r - 1` blocks with the unique repeated-block pair adjacent in
`C_s`. -/
def IsCycleBlockEdge (r s : ℕ) (e : Finset (Fin s × Fin r)) : Prop :=
  (e.image Prod.snd).card ≤ r - 2 ∨
    ((e.image Prod.snd).card = r - 1 ∧
      ∀ u ∈ e, ∀ v ∈ e, u ≠ v → u.2 = v.2 → cycleAdj s u.1 v.1)

/-- Characterization of `IsCycleBlockEdge`. -/
theorem isCycleBlockEdge_iff {r s : ℕ} {e : Finset (Fin s × Fin r)} :
    IsCycleBlockEdge r s e ↔
      (e.image Prod.snd).card ≤ r - 2 ∨
        ((e.image Prod.snd).card = r - 1 ∧
          ∀ u ∈ e, ∀ v ∈ e, u ≠ v → u.2 = v.2 → cycleAdj s u.1 v.1) := by
  rfl

instance instDecidableIsCycleBlockEdge (r s : ℕ) (e : Finset (Fin s × Fin r)) :
    Decidable (IsCycleBlockEdge r s e) :=
  decidable_of_iff ((e.image Prod.snd).card ≤ r - 2 ∨
    ((e.image Prod.snd).card = r - 1 ∧
      ∀ u ∈ e, ∀ v ∈ e, u ≠ v → u.2 = v.2 → cycleAdj s u.1 v.1)) (by rfl)

/-- The cyclic-block `r`-uniform hypergraph `H_cyc^+(r, s)` on `Fin s × Fin r` (`n = r * s`). -/
def cycleBlockHypergraph (r s : ℕ) : TauCeti.UniformHypergraph r (Fin s × Fin r) where
  edges := (Finset.univ.powersetCard r).filter (fun e ↦ IsCycleBlockEdge r s e)
  edge_card := fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Membership characterization for `(cycleBlockHypergraph r s).edges`. -/
theorem mem_cycleBlockHypergraph_edges {r s : ℕ} {e : Finset (Fin s × Fin r)} :
    e ∈ (cycleBlockHypergraph r s).edges ↔ e.card = r ∧ IsCycleBlockEdge r s e := by
  simp [cycleBlockHypergraph, mem_filter, mem_powersetCard]

/-- Canonical block coloring `v ↦ v.2` of `cycleBlockHypergraph r s`. -/
def canonBlockColoring (r s : ℕ) : Fin s × Fin r → Fin r := Prod.snd

/-- Evaluation lemma for `canonBlockColoring`. -/
@[simp]
theorem canonBlockColoring_apply (r s : ℕ) (v : Fin s × Fin r) :
    canonBlockColoring r s v = v.2 := by
  rfl

/-- The canonical block coloring `v ↦ v.2` is a no-rainbow `r`-coloring of
`cycleBlockHypergraph r s` whenever `1 ≤ r` and `1 ≤ s`. -/
theorem isNoRainbowColoring_canonBlockColoring {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    IsNoRainbowColoring (cycleBlockHypergraph r s) (canonBlockColoring r s) := by
  rw [isNoRainbowColoring_iff, inducesRainbowEdge_iff]
  refine ⟨fun i ↦ ⟨(⟨0, by omega⟩, i), rfl⟩, ?_⟩
  rintro ⟨e, he, hrb⟩
  have hcb := (mem_cycleBlockHypergraph_edges.mp he).2
  have himg : (e.image Prod.snd).card = r := by
    have hfn : canonBlockColoring r s = Prod.snd := funext (canonBlockColoring_apply r s)
    rw [← hfn]
    exact (isRainbowEdge_iff_card_image _ e).mp hrb
  rcases hcb with hle | ⟨heq, -⟩ <;> omega

/-- `cycleBlockHypergraph r s` admits a no-rainbow `r`-coloring for `1 ≤ r` and `1 ≤ s`. -/
theorem hasNoRainbowColoring_cycleBlockHypergraph {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    HasNoRainbowColoring (cycleBlockHypergraph r s) :=
  hasNoRainbowColoring_iff.mpr
    ⟨canonBlockColoring r s, isNoRainbowColoring_canonBlockColoring hr hs⟩

/-- **Uniqueness of no-rainbow colorings:** for `3 ≤ r` and `2 ≤ s`, every no-rainbow
`r`-coloring of `cycleBlockHypergraph r s` is a color permutation `v ↦ σ v.2` of the canonical
block coloring. -/
theorem unique_noRainbowColoring_cycleBlockHypergraph {r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s)
    {c : Fin s × Fin r → Fin r} (hc : IsNoRainbowColoring (cycleBlockHypergraph r s) c) :
    ∃ σ : Equiv.Perm (Fin r), ∀ v : Fin s × Fin r, c v = σ v.2 := by
  classical
  have hmono : ∀ (i : Fin r) (a b : Fin s), c (a, i) = c (b, i) := by
    intro i
    let a₀ : Fin s := ⟨0, by omega⟩
    let S : Finset (Fin s) := Finset.univ.filter fun a ↦ c (a, i) = c (a₀, i)
    have hSuniv : S = Finset.univ := by
      by_contra hne
      have hSne : S.Nonempty := ⟨a₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      obtain ⟨a, ha, b, hb, hadj⟩ := exists_cycleAdj_boundary (by omega) hSne hne
      have hab_col : c (a, i) ≠ c (b, i) := by
        intro hEq
        have ha' : c (a, i) = c (a₀, i) := (mem_filter.mp ha).2
        exact hb (mem_filter.mpr ⟨mem_univ _, hEq.symm.trans ha'⟩)
      let u : Fin s × Fin r := (a, i)
      let v : Fin s × Fin r := (b, i)
      have huv : u ≠ v := fun h ↦ hab_col (congrArg c h)
      choose w hw using hc.surjective
      let rem : Finset (Fin r) := (Finset.univ : Finset (Fin r)) \ {c u, c v}
      let e : Finset (Fin s × Fin r) := {u, v} ∪ rem.image w
      have hrb : IsRainbowEdge c e := by
        rw [isRainbowEdge_iff]
        intro d
        by_cases hdu : d = c u
        · exact ⟨u, mem_union_left _ (mem_insert_self ..), hdu.symm⟩
        · by_cases hdv : d = c v
          · exact ⟨v, mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)), hdv.symm⟩
          · have hdrem : d ∈ rem := by simp [rem, hdu, hdv]
            exact ⟨w d, mem_union_right _ (mem_image_of_mem w hdrem), hw d⟩
      have hrem_card : rem.card = r - 2 := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_pair hab_col]
      have he_le : e.card ≤ r := by
        calc e.card ≤ ({u, v} : Finset _).card + (rem.image w).card := card_union_le ..
          _ ≤ 2 + rem.card := Nat.add_le_add (by rw [card_pair huv]) card_image_le
          _ = r := by omega
      have he_ge : r ≤ e.card :=
        ((isRainbowEdge_iff_card_image c e).mp hrb).symm.trans_le card_image_le
      have he_card : e.card = r := le_antisymm he_le he_ge
      have hu_mem : u ∈ e := mem_union_left _ (mem_insert_self ..)
      have hv_mem : v ∈ e := mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
      have himg_eq : (e.erase v).image Prod.snd = e.image Prod.snd := by
        ext j
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨x, ⟨-, hx⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          by_cases hxv : x = v
          · subst hxv
            exact ⟨u, ⟨huv, hu_mem⟩, rfl⟩
          · exact ⟨x, ⟨hxv, hx⟩, rfl⟩
      have himg_le : (e.image Prod.snd).card ≤ r - 1 := by
        rw [← himg_eq]
        calc ((e.erase v).image Prod.snd).card ≤ (e.erase v).card := card_image_le
          _ = r - 1 := by rw [card_erase_of_mem hv_mem, he_card]
      have hcb : IsCycleBlockEdge r s e := by
        by_cases hle2 : (e.image Prod.snd).card ≤ r - 2
        · exact Or.inl hle2
        · right
          have hcard_eq : (e.image Prod.snd).card = r - 1 := by omega
          refine ⟨hcard_eq, ?_⟩
          have hinj_erase : Set.InjOn Prod.snd (e.erase v : Set (Fin s × Fin r)) := by
            rw [← card_image_iff, himg_eq, hcard_eq, card_erase_of_mem hv_mem, he_card]
          intro x hx y hy hxy h2
          by_cases hxv : x = v
          · subst hxv
            have hy_erase : y ∈ e.erase v := mem_erase.mpr ⟨hxy.symm, hy⟩
            have hu_erase : u ∈ e.erase v := mem_erase.mpr ⟨huv, hu_mem⟩
            have hyu : y = u := hinj_erase hy_erase hu_erase h2.symm
            subst hyu
            exact cycleAdj_symm hadj
          · by_cases hyv : y = v
            · subst hyv
              have hx_erase : x ∈ e.erase v := mem_erase.mpr ⟨hxv, hx⟩
              have hu_erase : u ∈ e.erase v := mem_erase.mpr ⟨huv, hu_mem⟩
              have hxu : x = u := hinj_erase hx_erase hu_erase h2
              subst hxu
              exact hadj
            · exact absurd (hinj_erase (mem_erase.mpr ⟨hxv, hx⟩) (mem_erase.mpr ⟨hyv, hy⟩) h2) hxy
      exact hc.not_inducesRainbowEdge
        (inducesRainbowEdge_iff.mpr ⟨e, mem_cycleBlockHypergraph_edges.mpr ⟨he_card, hcb⟩, hrb⟩)
    intro a b
    have ha : a ∈ S := hSuniv ▸ mem_univ a
    have hb : b ∈ S := hSuniv ▸ mem_univ b
    exact ((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm
  let f : Fin r → Fin r := fun i ↦ c (⟨0, by omega⟩, i)
  have hf_surj : Function.Surjective f := by
    intro j
    obtain ⟨⟨a, i⟩, hci⟩ := hc.surjective j
    exact ⟨i, (hmono i ⟨0, by omega⟩ a).trans hci⟩
  have hf_bij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
  refine ⟨Equiv.ofBijective f hf_bij, ?_⟩
  rintro ⟨a, i⟩
  exact hmono i a ⟨0, by omega⟩

end CycleBlockHypergraph

section StructuralInvariants

variable {r s : ℕ}

/-- A subset `F ⊆ Fin s × Fin r` *covers all parts* if it contains at least one vertex in each
block `Fin s × {i}`. -/
def CoversAllParts (F : Finset (Fin s × Fin r)) : Prop :=
  ∀ i : Fin r, ∃ a : Fin s, (a, i) ∈ F

/-- Characterization of `CoversAllParts`. -/
theorem coversAllParts_iff {F : Finset (Fin s × Fin r)} :
    CoversAllParts F ↔ ∀ i : Fin r, ∃ a : Fin s, (a, i) ∈ F := by
  rfl

instance instDecidableCoversAllParts (F : Finset (Fin s × Fin r)) :
    Decidable (CoversAllParts F) :=
  decidable_of_iff (∀ i : Fin r, ∃ a : Fin s, (a, i) ∈ F) (by rfl)

/-- A coloring `c` *matches target `σ` on `F`* if `c v = σ v.2` for all `v ∈ F`. -/
def MatchesTargetOn (σ : Equiv.Perm (Fin r)) (c : Fin s × Fin r → Fin r)
    (F : Finset (Fin s × Fin r)) : Prop :=
  ∀ v ∈ F, c v = σ v.2

/-- Characterization of `MatchesTargetOn`. -/
theorem matchesTargetOn_iff {σ : Equiv.Perm (Fin r)} {c : Fin s × Fin r → Fin r}
    {F : Finset (Fin s × Fin r)} :
    MatchesTargetOn σ c F ↔ ∀ v ∈ F, c v = σ v.2 := by
  rfl

/-- The set of unfrozen vertices outside `F` whose color disagrees with target `v ↦ σ v.2`. -/
def badSet (σ : Equiv.Perm (Fin r)) (c : Fin s × Fin r → Fin r)
    (F : Finset (Fin s × Fin r)) : Finset (Fin s × Fin r) :=
  Finset.univ.filter fun v ↦ v ∉ F ∧ c v ≠ σ v.2

/-- Membership characterization for `badSet`. -/
theorem mem_badSet_iff {σ : Equiv.Perm (Fin r)} {c : Fin s × Fin r → Fin r}
    {F : Finset (Fin s × Fin r)} {v : Fin s × Fin r} :
    v ∈ badSet σ c F ↔ v ∉ F ∧ c v ≠ σ v.2 := by
  simp [badSet]

/-- Helper constructing a cycle-block edge `{(a, i), (b, i)} ∪ {(q p, p) | p ∈ otherParts}`. -/
private theorem mk_cycleBlock_edge {hr : 3 ≤ r}
    {i : Fin r} {a b : Fin s} (hadj : cycleAdj s a b) (hab : a ≠ b)
    {otherParts : Finset (Fin r)} (hcard_other : otherParts.card = r - 2)
    (hi_not : i ∉ otherParts) (q : Fin r → Fin s) :
    let e : Finset (Fin s × Fin r) :=
      {(a, i), (b, i)} ∪ otherParts.image (fun p ↦ (q p, p))
    e ∈ (cycleBlockHypergraph r s).edges ∧ e.card = r := by
  intro e
  have hdisj : Disjoint ({(a, i), (b, i)} : Finset (Fin s × Fin r))
      (otherParts.image (fun p ↦ (q p, p))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    rcases mem_insert.mp hx with h | h
    · exact hi_not ((Prod.mk.inj h).2 ▸ hp)
    · exact hi_not ((Prod.mk.inj (mem_singleton.mp h)).2 ▸ hp)
  have hinj_q : Set.InjOn (fun p ↦ (q p, p)) (otherParts : Set (Fin r)) :=
    fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  have he_card : e.card = r := by
    rw [card_union_of_disjoint hdisj, card_pair (fun h ↦ hab (Prod.mk.inj h).1),
      card_image_of_injOn hinj_q, hcard_other]
    omega
  have himg : e.image Prod.snd = insert i otherParts := by
    ext p
    simp only [e, image_union, mem_union, mem_image, mem_insert, mem_singleton]
    constructor
    · rintro (⟨x, rfl | rfl, rfl⟩ | ⟨x, ⟨p', hp', rfl⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr hp'
    · rintro (rfl | hp)
      · exact Or.inl ⟨(a, p), Or.inl rfl, rfl⟩
      · exact Or.inr ⟨(q p, p), ⟨p, hp, rfl⟩, rfl⟩
  have himg_card : (e.image Prod.snd).card = r - 1 := by
    rw [himg, card_insert_of_notMem hi_not, hcard_other]
    omega
  have hcb : IsCycleBlockEdge r s e := by
    refine Or.inr ⟨himg_card, ?_⟩
    intro u hu v hv huv h2
    rcases mem_union.mp hu with hu1 | hu2 <;> rcases mem_union.mp hv with hv1 | hv2
    · rcases mem_insert.mp hu1 with rfl | hu1' <;> rcases mem_insert.mp hv1 with rfl | hv1'
      · exact absurd rfl huv
      · rw [mem_singleton.mp hv1']; exact hadj
      · rw [mem_singleton.mp hu1']; exact cycleAdj_symm hadj
      · rw [mem_singleton.mp hu1', mem_singleton.mp hv1'] at huv; exact absurd rfl huv
    · rw [mem_image] at hv2
      obtain ⟨p, hp, rfl⟩ := hv2
      rcases mem_insert.mp hu1 with hu_eq | hu1'
      · rw [hu_eq] at h2; dsimp only at h2; exact absurd (h2 ▸ hp) hi_not
      · rw [mem_singleton.mp hu1'] at h2; dsimp only at h2; exact absurd (h2 ▸ hp) hi_not
    · rw [mem_image] at hu2
      obtain ⟨p, hp, rfl⟩ := hu2
      rcases mem_insert.mp hv1 with hv_eq | hv1'
      · rw [hv_eq] at h2; dsimp only at h2; exact absurd (h2.symm ▸ hp) hi_not
      · rw [mem_singleton.mp hv1'] at h2; dsimp only at h2; exact absurd (h2.symm ▸ hp) hi_not
    · rw [mem_image] at hu2 hv2
      obtain ⟨p₁, -, rfl⟩ := hu2
      obtain ⟨p₂, -, rfl⟩ := hv2
      dsimp only at h2
      subst h2
      exact absurd rfl huv
  exact ⟨mem_cycleBlockHypergraph_edges.mpr ⟨he_card, hcb⟩, he_card⟩

/-- As long as `F` covers all parts and `F ≠ Finset.univ`, there exists an edge in
`cycleBlockHypergraph r s` meeting `F` in `r - 1` vertices (so Line 321 never triggers early). -/
theorem exists_edge_card_inter_eq_sub_one_of_ne_univ {hr : 3 ≤ r} {hs : 2 ≤ s}
    {F : Finset (Fin s × Fin r)} (hcov : CoversAllParts F) (hne : F ≠ Finset.univ) :
    ∃ e ∈ (cycleBlockHypergraph r s).edges, (e ∩ F).card = r - 1 := by
  classical
  have hex_out : ∃ v : Fin s × Fin r, v ∉ F := by
    by_contra hall
    push Not at hall
    exact hne (eq_univ_iff_forall.mpr hall)
  obtain ⟨⟨a', i₀⟩, hv_out⟩ := hex_out
  let S : Finset (Fin s) := Finset.univ.filter fun a ↦ (a, i₀) ∈ F
  have hSne : S.Nonempty := let ⟨a, ha⟩ := hcov i₀; ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have hSprop : S ≠ Finset.univ := by
    intro h
    have ha' : a' ∈ S := by rw [h]; exact mem_univ a'
    exact hv_out (mem_filter.mp ha').2
  obtain ⟨a, haS, b, hbS, hadj⟩ := exists_cycleAdj_boundary (by omega) hSne hSprop
  have haF : (a, i₀) ∈ F := (mem_filter.mp haS).2
  have hbF : (b, i₀) ∉ F := fun h ↦ hbS (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hab : a ≠ b := fun h ↦ hbF (h ▸ haF)
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin r, i₁ ≠ i₀ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin r) = i₀
    · exact ⟨⟨1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val (h.trans h0.symm)
        simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  let otherParts : Finset (Fin r) := (Finset.univ.erase i₀).erase i₁
  have hcard_other : otherParts.card = r - 2 := by
    have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := mem_erase.mpr ⟨hi₁, mem_univ _⟩
    rw [card_erase_of_mem hi₁_mem, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    omega
  have hi₀_not : i₀ ∉ otherParts := fun h ↦ (mem_erase.mp (mem_erase.mp h).2).1 rfl
  choose q hq using hcov
  obtain ⟨he_mem, he_card⟩ := mk_cycleBlock_edge (hr := hr) hadj hab hcard_other
    hi₀_not q
  set e : Finset (Fin s × Fin r) := {(a, i₀), (b, i₀)} ∪ otherParts.image (fun p ↦ (q p, p))
  have hsdiff : e \ F = {(b, i₀)} := by
    ext x
    simp only [Finset.mem_sdiff, mem_singleton, e, mem_union, mem_insert, mem_image]
    constructor
    · rintro ⟨(rfl | rfl) | ⟨p, -, rfl⟩, hxF⟩
      · exact absurd haF hxF
      · rfl
      · exact absurd (hq p) hxF
    · rintro rfl
      exact ⟨Or.inl (Or.inr rfl), hbF⟩
  have hinter : (e ∩ F).card = r - 1 := by
    have hadd := card_sdiff_add_card_inter e F
    rw [hsdiff, card_singleton, he_card] at hadd
    omega
  exact ⟨e, he_mem, hinter⟩

/-- Under `MatchesTargetOn σ c F`, any rainbow edge `e ∈ (cycleBlockHypergraph r s).edges` with
`|e ∩ F| = r - 1` has its unique unfrozen vertex `v` satisfying `c v ≠ σ v.2` and adjacent in `C_s`
to some frozen vertex `(a, v.2) ∈ F`. -/
theorem rainbow_inter_edge_spec {hr : 3 ≤ r}
    {σ : Equiv.Perm (Fin r)} {c : Fin s × Fin r → Fin r} {F e : Finset (Fin s × Fin r)}
    (hmatch : MatchesTargetOn σ c F)
    (he : e ∈ (cycleBlockHypergraph r s).edges)
    (hrb : IsRainbowEdge c e)
    (hinter : (e ∩ F).card = r - 1) :
    let h1 := card_sdiff_eq_one_of_card_inter_eq_sub_one (by omega)
      ((cycleBlockHypergraph r s).edge_card e he) hinter
    let v := uniqueUnfrozen e F h1
    c v ≠ σ v.2 ∧ ∃ a : Fin s, (a, v.2) ∈ F ∧ cycleAdj s a v.1 := by
  intro h1 v
  have he_card : e.card = r := (cycleBlockHypergraph r s).edge_card e he
  have hcb : IsCycleBlockEdge r s e := (mem_cycleBlockHypergraph_edges.mp he).2
  have hinj_c : Set.InjOn c e := (isRainbowEdge_iff_injOn he_card).mp hrb
  have hinj_snd :
      Set.InjOn Prod.snd (((e ∩ F : Finset (Fin s × Fin r)) : Set (Fin s × Fin r))) := by
    intro x hx y hy h2
    have hx' := mem_inter.mp (Finset.mem_coe.mp hx)
    have hy' := mem_inter.mp (Finset.mem_coe.mp hy)
    have hcx : c x = c y := by rw [hmatch x hx'.2, hmatch y hy'.2, h2]
    exact hinj_c hx'.1 hy'.1 hcx
  have hcard_img_inter : ((e ∩ F).image Prod.snd).card = r - 1 := by
    rw [card_image_of_injOn hinj_snd, hinter]
  have hsub_img : (e ∩ F).image Prod.snd ⊆ e.image Prod.snd := image_subset_image inter_subset_left
  have hle_img : (e.image Prod.snd).card ≤ r - 1 := by
    rcases hcb with hle | ⟨heq, -⟩ <;> omega
  have heq_img : (e ∩ F).image Prod.snd = e.image Prod.snd :=
    eq_of_subset_of_card_le hsub_img (by omega)
  have heq_img_card : (e.image Prod.snd).card = r - 1 := by
    rw [← heq_img, hcard_img_inter]
  have hv_mem_e : v ∈ e := uniqueUnfrozen_mem_edge e F h1
  have hv_not_F : v ∉ F := uniqueUnfrozen_notMem e F h1
  have hv2_mem : v.2 ∈ (e ∩ F).image Prod.snd := by
    rw [heq_img]
    exact mem_image_of_mem Prod.snd hv_mem_e
  obtain ⟨u, hu_inter, hu2⟩ := mem_image.mp hv2_mem
  have hu_e : u ∈ e := (mem_inter.mp hu_inter).1
  have hu_F : u ∈ F := (mem_inter.mp hu_inter).2
  have huv : u ≠ v := fun h ↦ hv_not_F (h ▸ hu_F)
  have hcv_ne : c v ≠ σ v.2 := by
    intro hEq
    have hcu : c u = c v := by rw [hmatch u hu_F, hu2, hEq]
    exact huv (hinj_c hu_e hv_mem_e hcu)
  have hadj : cycleAdj s u.1 v.1 := by
    rcases hcb with hle2 | ⟨-, hcond⟩
    · omega
    · exact hcond u hu_e v hv_mem_e huv hu2
  exact ⟨hcv_ne, u.1, hu2 ▸ hu_F, hadj⟩

/-- If an unfrozen vertex `(b, i)` adjacent in `C_s` to `(a, i) ∈ F` is recolored to any color
`j ≠ σ i` and added to `F`, then the updated coloring immediately induces a rainbow edge contained
in `insert (b, i) F`. -/
theorem inducesRainbowEdgeIn_of_wrong_recolor {hr : 3 ≤ r}
    {σ : Equiv.Perm (Fin r)} {c : Fin s × Fin r → Fin r} {F : Finset (Fin s × Fin r)}
    (hcov : CoversAllParts F) (hmatch : MatchesTargetOn σ c F)
    {a b : Fin s} {i : Fin r} (haF : (a, i) ∈ F) (hbF : (b, i) ∉ F) (hadj : cycleAdj s a b)
    {j : Fin r} (hj : j ≠ σ i) :
    InducesRainbowEdgeIn (cycleBlockHypergraph r s)
      (Function.update c (b, i) j) (insert (b, i) F) := by
  classical
  have hab : a ≠ b := fun h ↦ hbF (h ▸ haF)
  let i' : Fin r := σ.symm j
  have hi'_ne : i' ≠ i := fun h ↦ hj (by rw [← σ.apply_symm_apply j, ← h])
  let otherParts : Finset (Fin r) := (Finset.univ.erase i).erase i'
  have hcard_other : otherParts.card = r - 2 := by
    have hi'_mem : i' ∈ Finset.univ.erase i := mem_erase.mpr ⟨hi'_ne, mem_univ _⟩
    rw [card_erase_of_mem hi'_mem, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  have hi_not : i ∉ otherParts := fun h ↦ (mem_erase.mp (mem_erase.mp h).2).1 rfl
  choose q hq using hcov
  obtain ⟨he_mem, -⟩ := mk_cycleBlock_edge (hr := hr) hadj hab hcard_other hi_not q
  set e : Finset (Fin s × Fin r) := {(a, i), (b, i)} ∪ otherParts.image (fun p ↦ (q p, p))
  have hsub : e ⊆ insert (b, i) F := by
    intro x hx
    rcases mem_union.mp hx with hx1 | hx2
    · rcases mem_insert.mp hx1 with rfl | hx1'
      · exact mem_insert_of_mem haF
      · rw [mem_singleton.mp hx1']; exact mem_insert_self ..
    · rw [mem_image] at hx2
      obtain ⟨p, -, rfl⟩ := hx2
      exact mem_insert_of_mem (hq p)
  have hrb : IsRainbowEdge (Function.update c (b, i) j) e := by
    rw [isRainbowEdge_iff]
    intro d
    let p : Fin r := σ.symm d
    by_cases hpi : p = i
    · refine ⟨(a, i), mem_union_left _ (mem_insert_self ..), ?_⟩
      rw [Function.update_of_ne (fun h ↦ hab (Prod.mk.inj h).1), hmatch (a, i) haF, ← hpi]
      exact σ.apply_symm_apply d
    · by_cases hpi' : p = i'
      · refine ⟨(b, i), mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)), ?_⟩
        rw [Function.update_self]
        have : σ i' = d := by rw [← hpi']; exact σ.apply_symm_apply d
        simpa [i'] using this
      · have hp_mem : p ∈ otherParts :=
          mem_erase.mpr ⟨hpi', mem_erase.mpr ⟨hpi, mem_univ p⟩⟩
        refine ⟨(q p, p), mem_union_right _ (mem_image_of_mem _ hp_mem), ?_⟩
        have hne_bi : (q p, p) ≠ (b, i) := fun h ↦ hpi (Prod.mk.inj h).2
        rw [Function.update_of_ne hne_bi, hmatch (q p, p) (hq p)]
        exact σ.apply_symm_apply d
  exact inducesRainbowEdgeIn_iff.mpr ⟨e, he_mem, hrb, hsub⟩

end StructuralInvariants

end Papers.arxiv_2104_02103
