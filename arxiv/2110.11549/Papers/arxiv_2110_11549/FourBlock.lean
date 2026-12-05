module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil J. Y. Fan, Yao Li, "On the Ehrhart
   Polynomial of Schubert Matroids", arXiv:2110.11549, https://arxiv.org/abs/2110.11549, DOI:
   https://doi.org/10.1007/s00454-023-00495-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_11549.MinimalMatroid

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-Block Formulas, Schubert Matroid Duality, Erratum 3, and Open Problems

Formalization of Schubert matroid duality (`main.tex:342`), the four-block Ehrhart formulas
`\eqref{generalf}`, `Theorem \ref{m2sp}` (`Theorem 4.2`, `\eqref{abcd}`), `Corollary \ref{xfa}`
(`Corollary 4.3`, `\eqref{11ab}`), `Corollary \ref{spcia}` (`Corollary 1.5`), the recursive
example `\eqref{1137}`, the rank-2/rank-3 formulas `\eqref{a1b1}` and repaired Eq. `(959)`
(with a concrete counterexample to the original lower limit `j = -i`), and Open Problems 4.4–4.5
for Neil J. Y. Fan and Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*
(`arXiv:2110.11549`).

## Main declarations

- **Schubert matroid duality**: `schubertDualSet`, `schubertMatroidDualIso`,
  `blocksSet_rev_swap`, `blocksSchubertDualIso`, `ehrhartCount_dual_eq`,
  `ehrhartCount_dual_schubertMatroid`, `ehrhartCount_blocksSchubert_rev_swap`,
  `schubertEhrhartPoly_rev_swap`.
- **Four-block formulas**: `ehrhartCount_fourBlock_symm`, `ehrhartCount_fourBlock`,
  `ehrhartCount_fourBlock_fFabct`, `ehrhartCount_fourBlock_add`,
  `ehrhartCount_fourBlock_add_fFabct`, `schubertEhrhartPoly_fourBlock_add`,
  `ehrhartCount_one_one_add`, `schubertEhrhartPoly_one_one_add`.
- **Corollary 1.5 (`Corollary \ref{spcia}`)**: `schubertEhrhartPoly_abab`,
  `schubertEhrhartPoly_aabb`, `schubertEhrhartPoly_one_one_a_succ`, `isEhrhartPositive_abab`,
  `isEhrhartPositive_aabb`, `isEhrhartPositive_one_one_a_succ`.
- **Examples, Erratum 3, and Open Problems 4.4–4.5**: `schubertEhrhartPoly_1137`,
  `ehrhartCount_a1b1`, `ehrhartCount_a1b1c1`, `eq959_counterexample`, `Problem44`,
  `problem44_def`, `Problem45`, `problem45_def`, `problem45_implies_twoBlock_cases`.

## Source correspondence

In `main.tex`:
- Section 1 (`main.tex:206-217`): `Corollary \ref{spcia}`.
- Section 2 (`main.tex:342`): duality of Schubert matroids.
- Section 4 (`main.tex:807-871, 927-974`): `\eqref{generalf}`, `Theorem \ref{m2sp}`,
  `Corollary \ref{xfa}`, `\eqref{1137}`, `\eqref{a1b1}`, Eq. `(959)`, and Problems 4.4–4.5.

## Formalization Notes

- In Eq. `(959)` (`main.tex:958-960`), the inner sum over `j` is displayed as
  `∑_{j=-i}^{t+i} F(a, 1, j, t) F(b, 1, i - j, t)`. The lower bound `j = -i` violates the
  partial-sum condition `c₁ + c₂ ≥ 0` when `j < 0`, so `j` must range over `0 ≤ j ≤ t + i`
  (`ehrhartCount_a1b1c1`). At `(a, b, c, t) = (1, 2, 1, 1)`, the actual count is `23` while the
  displayed Eq. `(959)` yields `24` (`eq959_counterexample`).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2110_11549

/-! ### 1. Schubert Matroid Duality (`main.tex:342`) -/

section Duality

/-- Dual defining set `(Finset.univ \ S).map Fin.revPerm.toEmbedding` of `SM_n(S)^*`
(`main.tex:342`). -/
def schubertDualSet {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ \ S).map Fin.revPerm.toEmbedding

theorem schubertDualSet_def {n : ℕ} (S : Finset (Fin n)) :
    schubertDualSet S = (Finset.univ \ S).map Fin.revPerm.toEmbedding := by
  simp only [schubertDualSet]

@[simp, grind =]
theorem mem_schubertDualSet_iff {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    i ∈ schubertDualSet S ↔ i.rev ∉ S := by
  rw [schubertDualSet_def, Finset.mem_map]
  refine ⟨fun ⟨j, hj, hji⟩ ↦ by simpa [← hji] using (Finset.mem_sdiff.mp hj).2,
    fun h ↦ ⟨i.rev, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩⟩

private lemma galeLe_sdiff_iff {n : ℕ} (A B : Finset (Fin n)) :
    (Finset.univ \ A).GaleLe (Finset.univ \ B) ↔ B.GaleLe A := by
  rw [Finset.galeLe_iff_card_filter_le, Finset.galeLe_iff_card_filter_ge]
  have hpart (C : Finset (Fin n)) (x : Fin n) :
      ((Finset.univ \ C).filter (· ≤ x)).card + (C.filter (· ≤ x)).card =
        (Finset.univ.filter (· ≤ x)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (· ≤ x)) (· ∉ C)
    rwa [show (Finset.univ.filter (· ≤ x)).filter (· ∉ C) = (Finset.univ \ C).filter (· ≤ x) by
        ext; simp; tauto,
      show (Finset.univ.filter (· ≤ x)).filter (fun y ↦ ¬ y ∉ C) = C.filter (· ≤ x) by
        ext; simp; tauto] at h
  have hcard : (Finset.univ \ A).card = (Finset.univ \ B).card ↔ B.card = A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have := Finset.card_le_univ A; have := Finset.card_le_univ B; simp_all; omega
  have hsplit (C : Finset (Fin n)) (x : Fin n) :
      (C.filter (· < x)).card + (C.filter (x ≤ ·)).card = C.card := by
    simpa [not_lt] using Finset.card_filter_add_card_filter_not (s := C) (· < x)
  rw [hcard]; refine and_congr_right fun hBA ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rcases eq_or_ne x.1 0 with hx0 | hx0
    · rw [Finset.filter_eq_self.mpr fun y _ ↦ Fin.le_iff_val_le_val.mpr (by omega),
        Finset.filter_eq_self.mpr fun y _ ↦ Fin.le_iff_val_le_val.mpr (by omega)]; omega
    · let x' : Fin n := ⟨x.1 - 1, by omega⟩
      have hle (y : Fin n) : y < x ↔ y ≤ x' := by
        rw [Fin.lt_def, Fin.le_iff_val_le_val]; dsimp [x']; omega
      have := hpart A x'; have := hpart B x'; have := h x'
      have hsA := hsplit A x; have hsB := hsplit B x; simp only [hle] at hsA hsB; omega
  · by_cases hx : x.1 + 1 = n
    · rw [Finset.filter_eq_self.mpr fun y _ ↦ Fin.le_iff_val_le_val.mpr (by omega),
        Finset.filter_eq_self.mpr fun y _ ↦ Fin.le_iff_val_le_val.mpr (by omega)]; omega
    · let x' : Fin n := ⟨x.1 + 1, by omega⟩
      have hle (y : Fin n) : y < x' ↔ y ≤ x := by
        rw [Fin.lt_def, Fin.le_iff_val_le_val]; dsimp [x']; omega
      have := hpart A x; have := hpart B x; have := h x'
      have hsA := hsplit A x'; have hsB := hsplit B x'; simp only [hle] at hsA hsB; omega

/-- Duality of Schubert matroids (`main.tex:342`): `(schubertMatroid S)✶` is isomorphic to
`schubertMatroid (schubertDualSet S)` via `Fin.revPerm`. -/
def schubertMatroidDualIso {n : ℕ} (S : Finset (Fin n)) :
    (schubertMatroid S)✶.Iso (schubertMatroid (schubertDualSet S)) := by
  refine Matroid.Iso.ofEquiv (f := Fin.revPerm) (Matroid.ext_isBase ?_ fun B _ ↦ ?_)
  · simp [Matroid.mapEquiv_ground_eq, schubertMatroid_E]
  · obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
    rw [Matroid.mapEquiv_isBase_iff, Matroid.dual_isBase_iff (by simp [schubertMatroid_E]),
      show (schubertMatroid S).E \ (Fin.revPerm.symm '' (Bf : Set (Fin n))) =
        ((Finset.univ \ Bf.image Fin.rev : Finset (Fin n)) : Set (Fin n)) by
          ext; simp [schubertMatroid_E, Fin.revPerm_apply],
      schubertMatroid_isBase_iff, schubertMatroid_isBase_iff, schubertDualSet_def,
      show (Finset.univ \ S).map Fin.revPerm.toEmbedding = (Finset.univ \ S).image Fin.rev by
        ext i; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, Fin.revPerm_apply, Finset.mem_image]]
    have hgrev := Finset.galeLe_image_rev_iff Bf ((Finset.univ \ S).image Fin.rev)
    rw [show ((Finset.univ \ S).image Fin.rev).image Fin.rev = Finset.univ \ S by
      ext i; simp [Fin.rev_eq_iff]] at hgrev
    have hdu := galeLe_sdiff_iff S (Finset.univ \ Bf.image Fin.rev)
    rw [show Finset.univ \ (Finset.univ \ Bf.image Fin.rev) = Bf.image Fin.rev by ext; simp] at hdu
    rw [← hgrev, hdu]

theorem blocksLen_rev_swap (L : List (ℕ × ℕ)) :
    blocksLen (L.reverse.map Prod.swap) = blocksLen L := by
  induction L with
  | nil => simp
  | cons p L ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        blocksLen_append, blocksLen_cons, blocksLen_nil, Nat.add_zero, Prod.swap, ih]; omega

private lemma blocksMembership_append (L₁ L₂ : List (ℕ × ℕ)) (k : ℕ) :
    blocksMembership (L₁ ++ L₂) k =
      if k < blocksLen L₁ then blocksMembership L₁ k
      else blocksMembership L₂ (k - blocksLen L₁) := by
  induction L₁ generalizing k with
  | nil => simp
  | cons p L₁ ih =>
      simp only [List.cons_append, blocksMembership_cons, blocksLen_cons]
      split_ifs with h1 h2 h3 h4 h5 <;> simp_all [Nat.sub_sub] <;> omega

private lemma blocksMembership_rev_swap (L : List (ℕ × ℕ)) {k : ℕ} (hk : k < blocksLen L) :
    blocksMembership (L.reverse.map Prod.swap) k = !(blocksMembership L (blocksLen L - 1 - k)) := by
  induction L generalizing k with
  | nil => simp at hk
  | cons p L ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        blocksMembership_append, blocksLen_rev_swap, blocksLen_cons] at hk ⊢
      by_cases hL : k < blocksLen L
      · rw [ite_eq_left_iff.mpr (by omega), ih hL, blocksMembership_cons,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; congr 2; omega
      · rw [ite_eq_right_iff.mpr (by omega), blocksMembership_cons, blocksMembership_nil,
          blocksMembership_cons]
        change (if k - blocksLen L < p.2 then false
          else if k - blocksLen L < p.2 + p.1 then true else false) = _
        split_ifs with h1 h2 h3 <;> simp_all <;> omega

theorem blocksSet_rev_swap (L : List (ℕ × ℕ)) :
    (blocksSet (L.reverse.map Prod.swap)).map
        (Fin.castOrderIso (blocksLen_rev_swap L)).toEmbedding =
      schubertDualSet (blocksSet L) := by
  ext i; simp only [Finset.mem_map, RelIso.coe_toEmbedding, mem_blocksSet_iff,
    mem_schubertDualSet_iff, Fin.val_rev]
  refine ⟨?_, fun hi ↦ ⟨⟨i.1, (blocksLen_rev_swap L).symm ▸ i.isLt⟩, ?_, Fin.ext rfl⟩⟩
  · rintro ⟨j, hj, rfl⟩
    rw [blocksMembership_rev_swap L (j.isLt.trans_eq (blocksLen_rev_swap L)),
      show blocksLen L - 1 - j.1 = blocksLen L - (j.1 + 1) by omega] at hj; simp_all
  · rw [blocksMembership_rev_swap L i.isLt,
      show blocksLen L - 1 - i.1 = blocksLen L - (i.1 + 1) by omega]
    simp [Bool.eq_false_iff.mpr hi]

/-- Dual of a block-encoded Schubert matroid (`main.tex:342`):
`(blocksSchubert L)✶` is isomorphic to `blocksSchubert (L.reverse.map Prod.swap)`. -/
def blocksSchubertDualIso (L : List (ℕ × ℕ)) :
    (blocksSchubert L)✶.Iso (blocksSchubert (L.reverse.map Prod.swap)) := by
  let iso := Fin.castOrderIso (blocksLen_rev_swap L)
  have h2 : (blocksSchubert (L.reverse.map Prod.swap)).Iso
      (schubertMatroid (schubertDualSet (blocksSet L))) := by
    refine Matroid.Iso.ofEquiv (f := iso.toEquiv) (Matroid.ext_isBase ?_ fun B _ ↦ ?_)
    · simp [Matroid.mapEquiv_ground_eq, schubertMatroid_E]
    · obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
      rw [Matroid.mapEquiv_isBase_iff, blocksSchubert_def,
        show iso.toEquiv.symm '' (Bf : Set (Fin (blocksLen L))) =
          ((Bf.map iso.symm.toEmbedding : Finset _) : Set _) by ext; simp,
        schubertMatroid_isBase_iff, schubertMatroid_isBase_iff,
        ← Finset.galeLe_map_orderEmbedding_iff iso.toOrderEmbedding,
        show (Bf.map iso.symm.toEmbedding).map iso.toOrderEmbedding.toEmbedding = Bf by
          ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelEmbedding.coe_toEmbedding,
            OrderIso.coe_toOrderEmbedding, RelIso.coe_fn_toEquiv]
          exact ⟨fun ⟨_, ⟨w, hw, hzw⟩, hzy⟩ ↦ by
              rw [← hzy, ← hzw, iso.apply_symm_apply]; exact hw,
            fun hy ↦ ⟨iso.symm y, ⟨y, hy, rfl⟩, iso.apply_symm_apply y⟩⟩]
      change Bf.GaleLe ((blocksSet (L.reverse.map Prod.swap)).map iso.toEmbedding) ↔ _
      rw [blocksSet_rev_swap]
  rw [blocksSchubert_def]; exact (schubertMatroidDualIso (blocksSet L)).trans h2.symm

/-- Dual matroids over a finite ground type have identical Ehrhart counts (via
`z ↦ (fun _ ↦ (t : ℤ)) - z` on `Matroid.ehrhartCount_eq_card_rankIneq`). -/
theorem ehrhartCount_dual_eq {α : Type*} [Finite α] (M : Matroid α) [M.Finite]
    (hE : M.E = Set.univ) (t : ℕ) :
    M✶.ehrhartCount t = M.ehrhartCount t := by
  classical
  let _ := Fintype.ofFinite α
  rw [Matroid.ehrhartCount_eq_card_rankIneq, Matroid.ehrhartCount_eq_card_rankIneq]
  have hdual {N : Matroid α} [N.Finite] (hNE : N.E = Set.univ) (S : Finset α) :
      N✶.rk (S : Set α) + N.rank = N.rk ((Finset.univ \ S : Finset α) : Set α) + S.card := by
    have hrk := N.dual_rk_add_rank (X := (S : Set α)) (by rw [hNE]; exact Set.subset_univ _)
    rwa [show N.E \ (S : Set α) = ((Finset.univ \ S : Finset α) : Set α) by rw [hNE]; ext; simp,
      Set.ncard_coe_finset] at hrk
  have hrank : M✶.rank + M.rank = Fintype.card α := by
    have hr := M.dual_rk_add_rank (X := M.E) subset_rfl
    rwa [Set.sdiff_self, Matroid.rk_empty, zero_add, ← M.dual_ground, Matroid.rk_ground,
      Matroid.dual_ground, hE, Set.ncard_univ, Nat.card_eq_fintype_card] at hr
  let φ : (α → ℤ) → (α → ℤ) := fun z i ↦ (t : ℤ) - z i
  have hvalid {M₁ M₂ : Matroid α} [M₁.Finite] (hrk : M₁.rank + M₂.rank = Fintype.card α)
      (hd : ∀ S : Finset α, M₁.rk (S : Set α) + M₂.rank =
        M₂.rk ((Finset.univ \ S : Finset α) : Set α) + S.card) {z : α → ℤ}
      (hz : (∀ i, 0 ≤ z i) ∧ (∑ i, z i = (t * M₁.rank : ℤ)) ∧
        ∀ S : Finset α, ∑ i ∈ S, z i ≤ (t * M₁.rk (S : Set α) : ℤ)) :
      (∀ i, 0 ≤ φ z i) ∧ (∑ i, φ z i = (t * M₂.rank : ℤ)) ∧
        ∀ S : Finset α, ∑ i ∈ S, φ z i ≤ (t * M₂.rk (S : Set α) : ℤ) := by
    obtain ⟨_, hzsum, hzrk⟩ := hz
    have hrZ : (M₁.rank : ℤ) + (M₂.rank : ℤ) = Fintype.card α := by exact_mod_cast hrk
    refine ⟨fun i ↦ ?_, ?_, fun S ↦ ?_⟩
    · have h1 := hzrk {i}
      have hle : (t : ℤ) * (M₁.rk ({i} : Set α) : ℤ) ≤ t := by
        exact_mod_cast (Nat.mul_le_mul_left t (by
          simpa using M₁.rk_le_ncard (Set.finite_singleton i))).trans_eq (mul_one t)
      simp only [Finset.sum_singleton, Finset.coe_singleton] at h1; dsimp [φ]; linarith
    · rw [show ∑ i : α, φ z i = (Fintype.card α : ℤ) * t - ∑ i : α, z i by
          simp [φ, Finset.sum_sub_distrib, Finset.sum_const, mul_comm],
        show ∑ i : α, z i = (t : ℤ) * M₁.rank by simpa using hzsum]
      linear_combination -(t : ℤ) * hrZ
    · have hsub := hzrk (Finset.univ \ S); have := Finset.card_le_univ S
      have hsc : ∑ i ∈ Finset.univ \ S, z i = ∑ i : α, z i - ∑ i ∈ S, z i := by
        linarith [Finset.sum_sdiff (Finset.subset_univ S) (f := z)]
      have hds := hd (Finset.univ \ S)
      rw [show Finset.univ \ (Finset.univ \ S) = S by ext; simp,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hds
      have hrkZ : (M₁.rk ((Finset.univ \ S : Finset α) : Set α) : ℤ) + (M₂.rank : ℤ) =
          (M₂.rk (S : Set α) : ℤ) + ((Fintype.card α : ℤ) - (S.card : ℤ)) := by exact_mod_cast hds
      rw [show ∑ i ∈ S, φ z i = (S.card : ℤ) * t - ∑ i ∈ S, z i by
        simp [φ, Finset.sum_sub_distrib, Finset.sum_const]]; nlinarith [hzsum]
  refine Set.ncard_congr (fun z _ ↦ φ z) (fun z hz ↦ hvalid hrank (hdual hE) hz)
    (fun _ _ _ _ h ↦ funext fun i ↦ by have hi := congrFun h i; dsimp [φ] at hi; linarith)
    (fun w hw ↦ ⟨φ w, hvalid (by omega) (fun S ↦ by
      simpa [Matroid.dual_dual] using hdual (Matroid.dual_ground.trans hE) S) hw,
      funext fun i ↦ by dsimp [φ]; ring⟩)

theorem ehrhartCount_dual_schubertMatroid {n : ℕ} (S : Finset (Fin n)) (t : ℕ) :
    (schubertMatroid (schubertDualSet S)).ehrhartCount t = (schubertMatroid S).ehrhartCount t :=
  ((schubertMatroidDualIso S).ehrhartCount_eq t).symm.trans
    (ehrhartCount_dual_eq (schubertMatroid S) (schubertMatroid_E S) t)

theorem ehrhartCount_blocksSchubert_rev_swap (L : List (ℕ × ℕ)) (t : ℕ) :
    (blocksSchubert (L.reverse.map Prod.swap)).ehrhartCount t =
      (blocksSchubert L).ehrhartCount t :=
  ((blocksSchubertDualIso L).ehrhartCount_eq t).symm.trans
    (ehrhartCount_dual_eq (blocksSchubert L) (by rw [blocksSchubert_def, schubertMatroid_E]) t)

theorem schubertEhrhartPoly_rev_swap (L : List (ℕ × ℕ)) :
    schubertEhrhartPoly (L.reverse.map Prod.swap) = schubertEhrhartPoly L := by
  rw [schubertEhrhartPoly_eq_iff]; intro t
  rw [← ehrhartCount_blocksSchubert_rev_swap L t]
  exact isEhrhartPoly_schubertEhrhartPoly (L.reverse.map Prod.swap) t

end Duality

/-! ### 2. Four-Block Formulas (`\eqref{generalf}`, Theorem 4.2, Corollary 4.3, Corollary 1.5) -/

section FourBlockFormulas

theorem ehrhartCount_fourBlock_symm (a b c d t : ℕ) :
    (blocksSchubert [(a, b), (c, d)]).ehrhartCount t =
      (blocksSchubert [(d, c), (b, a)]).ehrhartCount t := by
  rw [← show [(a, b), (c, d)].reverse.map Prod.swap = [(d, c), (b, a)] from rfl,
    ehrhartCount_blocksSchubert_rev_swap]

/-- Four-block weighted sum formula `\eqref{generalf}` (`main.tex:809-812`). -/
theorem ehrhartCount_fourBlock (a b c d t : ℕ) :
    (blocksSchubert [(a, b), (c, d)]).ehrhartCount t =
      ∑ j ∈ Finset.range (t * min a d + 1), fCount a b (j : ℤ) t * fCount c d (-(j : ℤ)) t := by
  rw [ehrhartCount_blocksSchubert]
  let L : List (ℕ × ℕ) := [(a, b), (c, d)]
  have hf0 : Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 0) = {0} := by decide
  have hf1 : Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 1) = {0, 1} := by decide
  let φ : ℕ → Fin L.length → ℤ := fun j i ↦ if i.1 = 0 then (j : ℤ) else -(j : ℤ)
  have hLset : latticePathSet L t = (Finset.range (t * min a d + 1)).image φ := by
    ext x; rw [mem_latticePathSet_iff, Finset.mem_image]; constructor
    · rintro ⟨hsum, hbd⟩
      have h0 := hbd 0
      change -(t : ℤ) * (vSeq L 0 : ℤ) ≤ x 0 ∧ x 0 ≤ (t : ℤ) * (uSeq L 0 : ℤ) ∧
        0 ≤ ∑ k ∈ Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 0), x k at h0
      rw [show vSeq L 0 = 0 by simp [L, vSeq_def], show uSeq L 0 = min a d by simp [L, uSeq_def],
        hf0, Finset.sum_singleton] at h0
      have hs : (∑ i : Fin L.length, x i) = 0 := hsum
      have hsum' : x 0 + x 1 = 0 := by simpa [L, Fin.sum_univ_two] using hs
      refine ⟨(x 0).toNat, Finset.mem_range.mpr (by
        have : x 0 ≤ ((t * min a d : ℕ) : ℤ) := by simpa [Nat.cast_mul] using h0.2.1
        have := h0.2.2; omega), ?_⟩
      funext i; fin_cases i <;> simp [φ] <;> have := h0.2.2 <;> omega
    · rintro ⟨j, hj, rfl⟩
      have hj_le : (j : ℤ) ≤ (t : ℤ) * (min a d : ℕ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine ⟨by change ∑ i : Fin 2, φ j i = 0; rw [Fin.sum_univ_two]; simp [φ], fun i ↦ ?_⟩
      fin_cases i
      · change -(t : ℤ) * (vSeq L 0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (t : ℤ) * (uSeq L 0 : ℤ) ∧
          0 ≤ ∑ k ∈ Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 0), φ j k
        rw [show vSeq L 0 = 0 by simp [L, vSeq_def], show uSeq L 0 = min a d by simp [L, uSeq_def],
          hf0, Finset.sum_singleton]; exact ⟨by simp, hj_le, Int.natCast_nonneg j⟩
      · change -(t : ℤ) * (vSeq L 1 : ℤ) ≤ -(j : ℤ) ∧ -(j : ℤ) ≤ (t : ℤ) * (uSeq L 1 : ℤ) ∧
          0 ≤ ∑ k ∈ Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 1), φ j k
        rw [show vSeq L 1 = min d a by simp [L, vSeq_def], show uSeq L 1 = 0 by simp [L, uSeq_def],
          hf1, Finset.sum_pair (by decide), min_comm]; exact ⟨by linarith, by simp, by simp [φ]⟩
  rw [hLset, Finset.sum_image fun _ _ _ _ h ↦ Int.ofNat.inj (by
    have h0 := congrFun h 0; simp only [φ, Fin.val_zero, ↓reduceIte] at h0; exact h0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pathWeightCount_def]; change ∏ i : Fin 2, fCount L[i.1].1 L[i.1].2 (φ j i) t = _
  rw [Fin.prod_univ_two]; rfl

theorem ehrhartCount_fourBlock_fFabct {a b c d : ℕ} (hab : 1 ≤ a + b) (hcd : 1 ≤ c + d) (t : ℕ) :
    ((blocksSchubert [(a, b), (c, d)]).ehrhartCount t : ℝ) =
      ∑ j ∈ Finset.range (t * min a d + 1), fFabct a b (j : ℤ) t * fFabct c d (-(j : ℤ)) t := by
  rw [ehrhartCount_fourBlock, Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Nat.cast_mul, fFabct_eq_fCount hab, fFabct_eq_fCount hcd]

private lemma fCount_eq_zero_of_gt {a b : ℕ} {c : ℤ} {t : ℕ} (hc : (a : ℤ) * t < c) :
    fCount a b c t = 0 := by
  rw [fCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _ hx
  have hle : ∑ i : Fin (a + b), (x i : ℤ) ≤ ∑ _i : Fin (a + b), (t : ℤ) :=
    Finset.sum_le_sum fun i _ ↦ by exact_mod_cast Nat.lt_succ_iff.mp (x i).isLt
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add] at hle; linarith

private lemma fCount_add_eq_sum_Icc (a b c d t : ℕ) :
    fCount (a + c) (b + d) 0 t =
      ∑ j ∈ Finset.Icc (-((t * min b c : ℕ) : ℤ)) ((t * min a d : ℕ) : ℤ),
        fCount a b j t * fCount c d (-j) t := by
  rw [fCount_def]
  let eDisj : (Fin (a + b) ⊕ Fin (c + d)) ≃ Fin ((a + c) + (b + d)) :=
    finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv
  let eSplit : (Fin ((a + c) + (b + d)) → Fin (t + 1)) ≃
      (Fin (a + b) → Fin (t + 1)) × (Fin (c + d) → Fin (t + 1)) :=
    (Equiv.piCongrLeft' (fun _ ↦ Fin (t + 1)) eDisj.symm).trans
      (Equiv.sumArrowEquivProdArrow (Fin (a + b)) (Fin (c + d)) (Fin (t + 1)))
  let jOf : (Fin ((a + c) + (b + d)) → Fin (t + 1)) → ℤ := fun x ↦
    (∑ i : Fin (a + b), ((eSplit x).1 i : ℤ)) - (b : ℤ) * t
  have hsum_eq (x : Fin ((a + c) + (b + d)) → Fin (t + 1)) :
      ∑ k : Fin ((a + c) + (b + d)), (x k : ℤ) =
        (∑ i : Fin (a + b), ((eSplit x).1 i : ℤ)) + ∑ i : Fin (c + d), ((eSplit x).2 i : ℤ) := by
    rw [← eDisj.sum_comp, Fintype.sum_sum_type]; rfl
  have hbound (m : ℕ) (y : Fin m → Fin (t + 1)) :
      0 ≤ ∑ i : Fin m, (y i : ℤ) ∧ ∑ i : Fin m, (y i : ℤ) ≤ (m : ℤ) * t :=
    ⟨Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _,
      (Finset.sum_le_sum fun i _ ↦ by exact_mod_cast Nat.lt_succ_iff.mp (y i).isLt :
        ∑ i, (y i : ℤ) ≤ ∑ _i : Fin m, (t : ℤ)).trans_eq (by simp)⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := jOf)
    (t := Finset.Icc (-((t * min b c : ℕ) : ℤ)) ((t * min a d : ℕ) : ℤ)) fun x hx ↦ by
      have hsum := (Finset.mem_filter.mp hx).2; rw [hsum_eq x] at hsum
      obtain ⟨_, h1_le⟩ := hbound (a + b) (eSplit x).1
      obtain ⟨_, h2_le⟩ := hbound (c + d) (eSplit x).2
      rw [Finset.mem_coe, Finset.mem_Icc,
        show ((t * min b c : ℕ) : ℤ) = (t : ℤ) * min (b : ℤ) (c : ℤ) by push_cast; rfl,
        show ((t * min a d : ℕ) : ℤ) = (t : ℤ) * min (a : ℤ) (d : ℤ) by push_cast; rfl]
      rcases min_cases (b : ℤ) (c : ℤ) with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
        rcases min_cases (a : ℤ) (d : ℤ) with ⟨hm2, _⟩ | ⟨hm2, _⟩ <;>
        rw [hm1, hm2] <;> dsimp [jOf] <;> constructor <;>
        push_cast at hsum h1_le h2_le ⊢ <;> linarith]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fCount_def, fCount_def, ← Finset.card_product]; refine Finset.card_equiv eSplit fun x ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, jOf, hsum_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by push_cast at h1; linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2]; push_cast; ring, by linarith⟩⟩

/-- **Theorem 4.2** (`Theorem \ref{m2sp}`, `\eqref{abcd}`, `main.tex:816-821`). -/
theorem ehrhartCount_fourBlock_add (a b c d t : ℕ) :
    (blocksSchubert [(a, b), (c, d)]).ehrhartCount t +
        (blocksSchubert [(b, a), (d, c)]).ehrhartCount t =
      fCount (a + c) (b + d) 0 t + fCount a b 0 t * fCount c d 0 t := by
  rw [fCount_add_eq_sum_Icc, ehrhartCount_fourBlock, ehrhartCount_fourBlock]
  let A : ℕ := t * min a d; let B : ℕ := t * min b c
  have hadd := Finset.sum_union_inter (f := fun j ↦ fCount a b j t * fCount c d (-j) t)
    (s₁ := Finset.Icc (0 : ℤ) (A : ℤ)) (s₂ := Finset.Icc (-(B : ℤ)) (0 : ℤ))
  rw [show Finset.Icc (0 : ℤ) (A : ℤ) ∪ Finset.Icc (-(B : ℤ)) (0 : ℤ) =
      Finset.Icc (-(B : ℤ)) (A : ℤ) by ext; simp; omega,
    show Finset.Icc (0 : ℤ) (A : ℤ) ∩ Finset.Icc (-(B : ℤ)) (0 : ℤ) = {0} by ext; simp; omega,
    Finset.sum_singleton, neg_zero] at hadd
  have hpos_eq :
      ∑ j ∈ Finset.Icc (0 : ℤ) (A : ℤ), fCount a b j t * fCount c d (-j) t =
        ∑ j ∈ Finset.range (A + 1), fCount a b (j : ℤ) t * fCount c d (-(j : ℤ)) t :=
    Finset.sum_bij (fun (j : ℤ) _ ↦ j.toNat)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun n hn ↦ ⟨n, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hn; omega⟩,
        Int.toNat_natCast n⟩)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Int.toNat_of_nonneg hj.1])
  have hneg_eq :
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (0 : ℤ), fCount a b j t * fCount c d (-j) t =
        ∑ j ∈ Finset.range (B + 1), fCount b a (j : ℤ) t * fCount d c (-(j : ℤ)) t :=
    Finset.sum_bij (fun (j : ℤ) _ ↦ (-j).toNat)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun n hn ↦ ⟨-n, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hn; omega, by omega⟩,
        by simp⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        rw [Int.toNat_of_nonneg (by omega), fCount_swap a b j t, fCount_swap c d (-j) t, neg_neg])
  change (∑ j ∈ Finset.range (A + 1), _) + (∑ j ∈ Finset.range (B + 1), _) = _
  rw [← hpos_eq, ← hneg_eq, ← hadd, Nat.add_right_cancel_iff]

theorem ehrhartCount_fourBlock_add_fFabct {a b c d : ℕ} (hab : 1 ≤ a + b) (hcd : 1 ≤ c + d)
    (t : ℕ) :
    ((blocksSchubert [(a, b), (c, d)]).ehrhartCount t : ℝ) +
        ((blocksSchubert [(b, a), (d, c)]).ehrhartCount t : ℝ) =
      fFabct (a + c) (b + d) 0 t + fFabct a b 0 t * fFabct c d 0 t := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (ehrhartCount_fourBlock_add a b c d t)
  push_cast at hnat
  rwa [← fFabct_eq_fCount (by omega : 1 ≤ (a + c) + (b + d)), ← fFabct_eq_fCount hab,
    ← fFabct_eq_fCount hcd] at hnat

/-- Polynomial form of **Theorem 4.2** (`Theorem \ref{m2sp}`, `\eqref{abcd}`). -/
theorem schubertEhrhartPoly_fourBlock_add (a b c d : ℕ) :
    schubertEhrhartPoly [(a, b), (c, d)] + schubertEhrhartPoly [(b, a), (d, c)] =
      fPoly (a + c) (b + d) 0 + fPoly a b 0 * fPoly c d 0 := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_mul]
  rw [(isEhrhartPoly_schubertEhrhartPoly [(a, b), (c, d)]) t,
    (isEhrhartPoly_schubertEhrhartPoly [(b, a), (d, c)]) t,
    fPoly_eval_eq_fCount (a + c) (b + d) (by omega) (by omega),
    fPoly_eval_eq_fCount a b (by omega) (by omega),
    fPoly_eval_eq_fCount c d (by omega) (by omega)]
  exact_mod_cast ehrhartCount_fourBlock_add a b c d t

private lemma fCount_one_one_of_le {i t : ℕ} (hi : i ≤ t) : fCount 1 1 (i : ℤ) t = t + 1 - i :=
  Nat.cast_injective <| by
    rw [← fPoly_eval_eq_fCount 1 1 (by omega) (by omega), fPoly_one_one, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, abs_of_nonneg (Nat.cast_nonneg i),
      Nat.cast_sub (by omega)]
    push_cast; ring

/-- **Corollary 4.3** (`Corollary \ref{xfa}`, `\eqref{11ab}`, `main.tex:848-853`). -/
theorem ehrhartCount_one_one_add (a : ℕ) {b : ℕ} (hb : 1 ≤ b) (t : ℕ) :
    (blocksSchubert [(1, 1), (a, b)]).ehrhartCount t +
        (blocksSchubert [(1, 1), (b - 1, a + 1)]).ehrhartCount t =
      (t + 2) * fCount (a + 1) b 0 t := by
  rw [ehrhartCount_fourBlock, ehrhartCount_fourBlock, min_eq_left hb,
    min_eq_left (by omega : 1 ≤ a + 1), mul_one]
  have h1 : ∑ i ∈ Finset.range (t + 1), fCount 1 1 (i : ℤ) t * fCount a b (-(i : ℤ)) t =
      ∑ i ∈ Finset.range (t + 1), (t + 1 - i) * fCount a b (-(i : ℤ)) t :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [fCount_one_one_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have h2 :
      ∑ i ∈ Finset.range (t + 1), fCount 1 1 (i : ℤ) t * fCount (b - 1) (a + 1) (-(i : ℤ)) t =
        ∑ i ∈ Finset.range (t + 1), (i + 1) * fCount a b (-(i : ℤ)) t := by
    have hcongr :
        ∑ i ∈ Finset.range (t + 1), fCount 1 1 (i : ℤ) t * fCount (b - 1) (a + 1) (-(i : ℤ)) t =
          ∑ i ∈ Finset.range (t + 1), (t + 1 - i) * fCount a b ((i : ℤ) - t) t :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [fCount_one_one_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), fCount_swap]
        have hsub := fCount_shift a (b - 1) ((i : ℤ) - t) t
        rw [show b - 1 + 1 = b by omega, show (i : ℤ) - t + t = (i : ℤ) by ring] at hsub
        rw [neg_neg, ← hsub]
    rw [hcongr]; refine Finset.sum_bij (fun i _ ↦ t - i)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
      (fun k hk ↦ ⟨t - k, Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega),
        by rw [Finset.mem_range] at hk; omega⟩)
      (fun i hi ↦ by
        have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show t - i + 1 = t + 1 - i by omega, show -((t - i : ℕ) : ℤ) = (i : ℤ) - t by omega])
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i hi ↦ by
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Nat.add_mul, show t + 1 - i + (i + 1) = t + 2 by omega],
    ← Finset.mul_sum, fCount_sum_zero_left]

/-- Polynomial form of **Corollary 4.3** (`Corollary \ref{xfa}`, `\eqref{11ab}`). -/
theorem schubertEhrhartPoly_one_one_add (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    schubertEhrhartPoly [(1, 1), (a, b)] + schubertEhrhartPoly [(1, 1), (b - 1, a + 1)] =
      (X + C 2) * fPoly (a + 1) b 0 := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [(isEhrhartPoly_schubertEhrhartPoly [(1, 1), (a, b)]) t,
    (isEhrhartPoly_schubertEhrhartPoly [(1, 1), (b - 1, a + 1)]) t,
    fPoly_eval_eq_fCount (a + 1) b (by omega) (by omega)]
  exact_mod_cast ehrhartCount_one_one_add a hb t

private lemma half_cancel (p q : ℝ[X]) (h : p + p = q) : p = C (1 / 2 : ℝ) * q := by
  have h2 : C (2 : ℝ) * p = q := by rw [Polynomial.C_ofNat, two_mul]; exact h
  have hhalf := congrArg (fun r : ℝ[X] ↦ C (1 / 2 : ℝ) * r) h2
  rwa [← mul_assoc, ← map_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, map_one, one_mul] at hhalf

/-- **Corollary 1.5** (`Corollary \ref{spcia}`, `\eqref{ababs}`, `main.tex:209`). -/
theorem schubertEhrhartPoly_abab (a b : ℕ) :
    schubertEhrhartPoly [(a, b), (a, b)] =
      C (1 / 2 : ℝ) * fPoly (2 * a) (2 * b) 0 + C (1 / 2 : ℝ) * fPoly a b 0 ^ 2 := by
  have hsym : schubertEhrhartPoly [(b, a), (b, a)] = schubertEhrhartPoly [(a, b), (a, b)] := by
    simpa [List.reverse_cons, List.map_append] using schubertEhrhartPoly_rev_swap [(a, b), (a, b)]
  have hadd := schubertEhrhartPoly_fourBlock_add a b a b
  rw [hsym, show a + a = 2 * a by omega, show b + b = 2 * b by omega, ← sq] at hadd
  simpa [mul_add] using half_cancel _ _ hadd

/-- **Corollary 1.5** (`Corollary \ref{spcia}`, `\eqref{aabb}`, `main.tex:212`). -/
theorem schubertEhrhartPoly_aabb (a b : ℕ) :
    schubertEhrhartPoly [(a, a), (b, b)] =
      C (1 / 2 : ℝ) * fPoly (a + b) (a + b) 0 + C (1 / 2 : ℝ) * (fPoly a a 0 * fPoly b b 0) := by
  simpa [mul_add] using half_cancel _ _ (schubertEhrhartPoly_fourBlock_add a a b b)

/-- **Corollary 1.5** (`Corollary \ref{spcia}`, `\eqref{11aa1}`, `main.tex:214`). -/
theorem schubertEhrhartPoly_one_one_a_succ (a : ℕ) :
    schubertEhrhartPoly [(1, 1), (a, a + 1)] =
      C (1 / 2 : ℝ) * (X + C 2) * fPoly (a + 1) (a + 1) 0 := by
  have hadd := schubertEhrhartPoly_one_one_add a (b := a + 1) (by omega)
  rw [show a + 1 - 1 = a by omega] at hadd
  simpa [mul_assoc] using half_cancel _ _ hadd

private lemma isEhrhartPositive_of_poly_formula {a b c d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hpos : ∀ m ≤ a + b + c + d - 1, 0 < (schubertEhrhartPoly [(a, b), (c, d)]).coeff m) :
    (blocksSchubert [(a, b), (c, d)]).IsEhrhartPositive := by
  let L : List (ℕ × ℕ) := [(a, b), (c, d)]
  have hlen : blocksLen L = a + b + c + d := by simp [L, blocksLen_cons]; omega
  have hpoly := isEhrhartPoly_schubertEhrhartPoly L
  have hdim : (blocksSchubert L).basePolytopeDim = blocksLen L - 1 := by
    rw [blocksSchubert_def]
    exact basePolytopeDim_schubertMatroid_of_zero_notMem_of_last_mem (by omega)
      (blocksSet_head_zero_notMem ha) (blocksSet_last_mem (p := (a, b)) (L := [(c, d)])
        (fun q hq ↦ by
          simp only [List.getLast?_singleton, Option.some.injEq] at hq; subst hq; exact hd)
        (fun h ↦ absurd h (List.cons_ne_nil _ _)))
  have hdeg : (schubertEhrhartPoly L).natDegree = (blocksSchubert L).basePolytopeDim := by
    rw [blocksSchubert_def] at hpoly ⊢; exact (isEhrhartPoly_natDegree_and_coeff_pos hpoly).1
  exact ⟨schubertEhrhartPoly L, hpoly, hdeg, fun m hm ↦ hpos m (by rwa [hdim, hlen] at hm)⟩

private lemma coeff_fPoly_zero_pos {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : m < a + b) :
    0 < (fPoly a b 0).coeff m := by
  rw [fPoly_zero_eq_unifEhrhartPoly ha hb]; exact Matroid.coeff_unifEhrhartPoly_pos hb (by omega) hm

private lemma coeff_fPoly_zero_nonneg {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 ≤ (fPoly a b 0).coeff m :=
  isPolyCoeffNonneg_iff.mp (isPolyCoeffNonneg_fPoly_zero ha hb) m

private lemma coeff_mul_nonneg {p q : ℝ[X]} (hp : ∀ m, 0 ≤ p.coeff m)
    (hq : ∀ m, 0 ≤ q.coeff m) (m : ℕ) : 0 ≤ (p * q).coeff m := by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

/-- **Corollary 1.5** (`Corollary \ref{spcia}`, `main.tex:216`): `SM_n(a, b, a, b)` is Ehrhart
positive for `a, b ≥ 1`. -/
theorem isEhrhartPositive_abab {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (blocksSchubert [(a, b), (a, b)]).IsEhrhartPositive := by
  refine isEhrhartPositive_of_poly_formula ha hb fun m hm ↦ ?_
  rw [schubertEhrhartPoly_abab, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, sq]
  linarith [mul_pos (by positivity : (0 : ℝ) < 1 / 2)
    (coeff_fPoly_zero_pos (by omega) (by omega) (by omega : m < 2 * a + 2 * b)),
    mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (coeff_mul_nonneg
      (fun _ ↦ coeff_fPoly_zero_nonneg ha hb) (fun _ ↦ coeff_fPoly_zero_nonneg ha hb) m)]

/-- **Corollary 1.5** (`Corollary \ref{spcia}`, `main.tex:216`): `SM_n(a, a, b, b)` is Ehrhart
positive for `a, b ≥ 1`. -/
theorem isEhrhartPositive_aabb {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (blocksSchubert [(a, a), (b, b)]).IsEhrhartPositive := by
  refine isEhrhartPositive_of_poly_formula ha hb fun m hm ↦ ?_
  rw [schubertEhrhartPoly_aabb, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul]
  linarith [mul_pos (by positivity : (0 : ℝ) < 1 / 2)
    (coeff_fPoly_zero_pos (by omega) (by omega) (by omega : m < a + b + (a + b))),
    mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (coeff_mul_nonneg
      (fun _ ↦ coeff_fPoly_zero_nonneg ha ha) (fun _ ↦ coeff_fPoly_zero_nonneg hb hb) m)]

/-- **Corollary 1.5** (`Corollary \ref{spcia}`, `main.tex:216`): `SM_n(1, 1, a, a + 1)` is Ehrhart
positive for `a ≥ 1`. -/
theorem isEhrhartPositive_one_one_a_succ {a : ℕ} (ha : 1 ≤ a) :
    (blocksSchubert [(1, 1), (a, a + 1)]).IsEhrhartPositive := by
  refine isEhrhartPositive_of_poly_formula Nat.one_pos (by omega) fun m hm ↦ ?_
  rw [schubertEhrhartPoly_one_one_a_succ, mul_assoc, Polynomial.coeff_C_mul]
  refine mul_pos (by positivity) ?_
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  rcases m with _ | m
  · simp only [Polynomial.coeff_X_mul_zero, zero_add]
    exact mul_pos (by positivity) (coeff_fPoly_zero_pos (by omega) (by omega) (by omega))
  · rw [Polynomial.coeff_X_mul]
    linarith [coeff_fPoly_zero_pos (m := m) (a := a + 1) (b := a + 1) (by omega) (by omega)
      (by omega), mul_nonneg (by positivity : (0 : ℝ) ≤ 2)
        (coeff_fPoly_zero_nonneg (m := m + 1) (a := a + 1) (b := a + 1) (by omega) (by omega))]

end FourBlockFormulas

/-! ### 3. Section 4 Examples, Erratum 3, and Open Problems 4.4–4.5 -/

section ExamplesErratumAndOpenProblems

/-- Recursive example `\eqref{1137}` (`main.tex:927-946`): closed formula for
`schubertEhrhartPoly [(1, 1), (3, 7)]`. -/
theorem schubertEhrhartPoly_1137 :
    schubertEhrhartPoly [(1, 1), (3, 7)] =
      (X + C 2) * (fPoly 4 7 0 + fPoly 5 6 0) - fPoly 7 5 0 - (X + C 1) * fPoly 4 6 0 -
        C (1 / 2 : ℝ) * (fPoly 6 6 0 + (X + C 1) * fPoly 5 5 0) := by
  have h1 := schubertEhrhartPoly_one_one_add 3 (b := 7) (by omega)
  have h2 := schubertEhrhartPoly_fourBlock_add 1 1 4 6
  have h3 := schubertEhrhartPoly_one_one_add 4 (b := 6) (by omega)
  have ha := schubertEhrhartPoly_fourBlock_add 1 1 5 5
  have h11 : fPoly 1 1 0 = X + C 1 := by simpa using fPoly_one_one 0
  rw [show (7 - 1 : ℕ) = 6 by rfl, show (3 + 1 : ℕ) = 4 by rfl] at h1
  rw [show (1 + 4 : ℕ) = 5 by rfl, show (1 + 6 : ℕ) = 7 by rfl, h11, fPoly_swap 5 7 0,
    neg_zero] at h2
  rw [show (6 - 1 : ℕ) = 5 by rfl, show (4 + 1 : ℕ) = 5 by rfl] at h3
  rw [show 1 + 5 = 6 by rfl, h11] at ha
  rw [eq_sub_of_add_eq h1, eq_sub_of_add_eq' h2, eq_sub_of_add_eq h3, half_cancel _ _ ha]; ring

/-- Rank-2 four-block formula `\eqref{a1b1}` (`main.tex:951-955`). -/
theorem ehrhartCount_a1b1 (a b t : ℕ) :
    (blocksSchubert [(a, 1), (b, 1)]).ehrhartCount t =
        (blocksSchubert [(1, b), (1, a)]).ehrhartCount t ∧
      (blocksSchubert [(a, 1), (b, 1)]).ehrhartCount t =
        ∑ j ∈ Finset.range (t + 1), fCount a 1 (j : ℤ) t * (b + t - j).choose b := by
  refine ⟨ehrhartCount_fourBlock_symm a 1 b 1 t, ?_⟩
  rw [ehrhartCount_fourBlock, min_comm a 1]
  have hle : t * min 1 a + 1 ≤ t + 1 :=
    Nat.succ_le_succ (by simpa using Nat.mul_le_mul_left t (min_le_left 1 a))
  rw [Finset.sum_subset (Finset.range_mono hle) fun j hj1 hj2 ↦ by
    simp only [Finset.mem_range] at hj1 hj2
    obtain rfl : a = 0 := by
      by_contra ha1; rw [min_eq_left (Nat.pos_of_ne_zero ha1), mul_one] at hj2; exact hj2 hj1
    rw [fCount_eq_zero_of_gt (a := 0) (b := 1) (by simp at hj2 ⊢; omega), zero_mul]]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hj0 : j = 0
  · subst hj0; simp [fCount_one_middle]
  · rw [fCount_one_middle_neg b (by omega) t, paperChoose_def,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨Int.natCast_nonneg b, by omega⟩ h,
      Int.toNat_natCast, show ((t : ℤ) + b + -(j : ℤ)).toNat = b + t - j by omega]

private lemma mem_latticePathSet_three_iff (a b c t : ℕ)
    (x : Fin ([(a, 1), (b, 1), (c, 1)] : List (ℕ × ℕ)).length → ℤ) :
    x ∈ latticePathSet [(a, 1), (b, 1), (c, 1)] t ↔
      x 0 + x 1 + x 2 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ t * (min a 2 : ℕ) ∧
        -(t : ℤ) * (min 1 a : ℕ) ≤ x 1 ∧ x 1 ≤ t * (min b 1 : ℕ) ∧
        -(t : ℤ) * (min 1 (a + b) : ℕ) ≤ x 2 ∧ x 2 ≤ 0 := by
  let L : List (ℕ × ℕ) := [(a, 1), (b, 1), (c, 1)]
  rw [mem_latticePathSet_iff]
  have hf0 : Finset.univ.filter (fun m : Fin 3 ↦ m ≤ 0) = {0} := by decide
  have hf1 : Finset.univ.filter (fun m : Fin 3 ↦ m ≤ 1) = {0, 1} := by decide
  have hf2 : Finset.univ.filter (fun m : Fin 3 ↦ m ≤ 2) = Finset.univ := by decide
  have hv0 : vSeq L 0 = 0 := by simp [L, vSeq_def]
  have hu0 : uSeq L 0 = min a 2 := by simp [L, uSeq_def]
  have hv1 : vSeq L 1 = min 1 a := by simp [L, vSeq_def]
  have hu1 : uSeq L 1 = min b 1 := by simp [L, uSeq_def]
  have hv2 : vSeq L 2 = min 1 (a + b) := by simp [L, vSeq_def]
  have hu2 : uSeq L 2 = 0 := by simp [L, uSeq_def]
  constructor
  · rintro ⟨hsum, hbd⟩
    have hs : (∑ k : Fin L.length, x k) = 0 := hsum
    have hsum' : x 0 + x 1 + x 2 = 0 := by simpa [L, Fin.sum_univ_three] using hs
    have h0 := hbd 0; have h1 := hbd 1; have h2 := hbd 2
    change -(t : ℤ) * (vSeq L 0 : ℤ) ≤ x 0 ∧ x 0 ≤ (t : ℤ) * (uSeq L 0 : ℤ) ∧
      0 ≤ ∑ k ∈ Finset.univ.filter (fun m : Fin 3 ↦ m ≤ 0), x k at h0
    change -(t : ℤ) * (vSeq L 1 : ℤ) ≤ x 1 ∧ x 1 ≤ (t : ℤ) * (uSeq L 1 : ℤ) ∧
      0 ≤ ∑ k ∈ Finset.univ.filter (fun m : Fin 3 ↦ m ≤ 1), x k at h1
    change -(t : ℤ) * (vSeq L 2 : ℤ) ≤ x 2 ∧ x 2 ≤ (t : ℤ) * (uSeq L 2 : ℤ) ∧
      0 ≤ ∑ k ∈ Finset.univ.filter (fun m : Fin 3 ↦ m ≤ 2), x k at h2
    rw [hv0, hu0, hf0, Finset.sum_singleton] at h0
    rw [hv1, hu1, hf1, Finset.sum_pair (by decide)] at h1
    rw [hv2, hu2, hf2, Fin.sum_univ_three] at h2
    exact ⟨hsum', h0.2.2, h0.2.1, h1.1, h1.2.1, h2.1, by simpa using h2.2.1⟩
  · rintro ⟨hsum', hx0, hx0u, hx1l, hx1u, hx2l, hx2u⟩
    refine ⟨by change ∑ k : Fin 3, x k = 0; rw [Fin.sum_univ_three]; exact hsum', fun k ↦ ?_⟩
    rcases k with ⟨_ | _ | _ | k', hk⟩
    · change -(t : ℤ) * (vSeq L 0 : ℤ) ≤ x 0 ∧ x 0 ≤ (t : ℤ) * (uSeq L 0 : ℤ) ∧
        0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin 3 ↦ m ≤ 0), x m
      rw [hv0, hu0, hf0, Finset.sum_singleton]; exact ⟨by simp [hx0], hx0u, hx0⟩
    · change -(t : ℤ) * (vSeq L 1 : ℤ) ≤ x 1 ∧ x 1 ≤ (t : ℤ) * (uSeq L 1 : ℤ) ∧
        0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin 3 ↦ m ≤ 1), x m
      rw [hv1, hu1, hf1, Finset.sum_pair (by decide)]; exact ⟨hx1l, hx1u, by linarith⟩
    · change -(t : ℤ) * (vSeq L 2 : ℤ) ≤ x 2 ∧ x 2 ≤ (t : ℤ) * (uSeq L 2 : ℤ) ∧
        0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin 3 ↦ m ≤ 2), x m
      rw [hv2, hu2, hf2, Fin.sum_univ_three]; exact ⟨hx2l, by simpa using hx2u, by linarith⟩
    · exact absurd hk (by simp)

/-- Repaired three-block rank-3 formula (Eq. `(959)`, `main.tex:958-960`): the inner index `j`
ranges over `0 ≤ j ≤ t + i` (not `-i ≤ j ≤ t + i`, which violates `c₁ + c₂ ≥ 0` for `j < 0`). -/
theorem ehrhartCount_a1b1c1 (a b c t : ℕ) :
    (blocksSchubert [(a, 1), (b, 1), (c, 1)]).ehrhartCount t =
      ∑ i ∈ Finset.range (t + 1),
        (t + c - i).choose c *
          ∑ j ∈ Finset.range (t + i + 1), fCount a 1 (j : ℤ) t * fCount b 1 ((i : ℤ) - j) t := by
  rw [ehrhartCount_blocksSchubert]
  let L : List (ℕ × ℕ) := [(a, 1), (b, 1), (c, 1)]
  let P : Finset (Σ _ : ℕ, ℕ) := (Finset.range (t + 1)).sigma fun i ↦ Finset.range (t + i + 1)
  let φ : (Σ _ : ℕ, ℕ) → Fin L.length → ℤ := fun p k ↦
    if k.1 = 0 then (p.2 : ℤ) else if k.1 = 1 then (p.1 : ℤ) - (p.2 : ℤ) else -(p.1 : ℤ)
  have hsub : latticePathSet L t ⊆ P.image φ := by
    intro x hx; rw [mem_latticePathSet_three_iff] at hx
    rcases hx with ⟨hsum', hx0, _, hx1l, _, hx2l, hx2u⟩
    have h_x2_lb : -(t : ℤ) ≤ x 2 := by
      have : ((min 1 (a + b) : ℕ) : ℤ) ≤ 1 := by exact_mod_cast min_le_left 1 (a + b)
      nlinarith [Int.natCast_nonneg t]
    have h_x1_lb : -(t : ℤ) ≤ x 1 := by
      have : ((min 1 a : ℕ) : ℤ) ≤ 1 := by exact_mod_cast min_le_left 1 a
      nlinarith [Int.natCast_nonneg t]
    let i := (-x 2).toNat; let j := (x 0).toNat
    have hi : (i : ℤ) = -x 2 := Int.toNat_of_nonneg (by linarith)
    have hj : (j : ℤ) = x 0 := Int.toNat_of_nonneg hx0
    refine Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by exact_mod_cast (by linarith : (i : ℤ) ≤ t))),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have hj_le : (j : ℤ) ≤ (t + i : ℕ) := by push_cast; linarith
        exact_mod_cast hj_le))⟩, ?_⟩
    funext k; fin_cases k
    · change (j : ℤ) = x 0; exact hj
    · change (i : ℤ) - j = x 1; linarith
    · change -(i : ℤ) = x 2; linarith
  have hsum_eq :
      ∑ x ∈ latticePathSet L t, pathWeightCount L t x =
        ∑ x ∈ P.image φ, pathWeightCount L t x := by
    refine Finset.sum_subset hsub fun x hx1 hx2 ↦ ?_
    rcases Finset.mem_image.mp hx1 with ⟨⟨i, j⟩, hij, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hij
    have hi_le : i ≤ t := Nat.lt_succ_iff.mp hij.1
    have hj_le : j ≤ t + i := Nat.lt_succ_iff.mp hij.2
    rw [pathWeightCount_def]; change ∏ m : Fin 3, fCount L[m.1].1 L[m.1].2 (φ ⟨i, j⟩ m) t = 0
    rw [Fin.prod_univ_three]
    change fCount a 1 (j : ℤ) t * fCount b 1 ((i : ℤ) - j) t * fCount c 1 (-(i : ℤ)) t = 0
    by_cases h0 : (j : ℤ) ≤ t * (min a 2 : ℕ)
    · by_cases h1l : -(t : ℤ) * (min 1 a : ℕ) ≤ (i : ℤ) - j
      · by_cases h1u : (i : ℤ) - j ≤ t * (min b 1 : ℕ)
        · have h2l : -(i : ℤ) < -(t : ℤ) * (min 1 (a + b) : ℕ) := lt_of_not_ge fun h ↦ hx2 <|
            (mem_latticePathSet_three_iff a b c t _).mpr ⟨by
              change (j : ℤ) + ((i : ℤ) - j) + (-(i : ℤ)) = 0; ring, Int.natCast_nonneg j,
              h0, h1l, h1u, h, by change -(i : ℤ) ≤ 0; omega⟩
          rcases eq_or_ne (a + b) 0 with hab | hab
          · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
            simp only [Nat.add_zero, Nat.min_zero, Nat.cast_zero, mul_zero, neg_lt_zero,
              Int.natCast_pos] at h2l
            rcases eq_or_ne j 0 with rfl | hj0
            · rw [fCount_eq_zero_of_gt (a := 0) (b := 1) (c := (i : ℤ) - (0 : ℕ))
                (by simp; omega), mul_zero, zero_mul]
            · rw [fCount_eq_zero_of_gt (a := 0) (b := 1) (c := (j : ℤ)) (by simp; omega),
                zero_mul, zero_mul]
          · rw [Nat.min_eq_left (Nat.pos_of_ne_zero hab), Nat.cast_one, mul_one] at h2l; omega
        · rcases eq_or_ne b 0 with rfl | hb
          · simp only [Nat.zero_min, Nat.cast_zero, mul_zero, not_le] at h1u
            rw [fCount_eq_zero_of_gt (a := 0) (b := 1) (c := (i : ℤ) - j) (by simp; omega),
              mul_zero, zero_mul]
          · rw [Nat.min_eq_right (Nat.pos_of_ne_zero hb), Nat.cast_one, mul_one] at h1u; omega
      · rcases eq_or_ne a 0 with rfl | ha
        · simp only [Nat.min_zero, Nat.cast_zero, mul_zero, not_le] at h1l
          rw [fCount_eq_zero_of_gt (a := 0) (b := 1) (c := (j : ℤ)) (by simp; omega),
            zero_mul, zero_mul]
        · rw [Nat.min_eq_left (Nat.pos_of_ne_zero ha), Nat.cast_one, mul_one] at h1l; omega
    · have ha_lt : (a : ℤ) * t < j := by
        rcases lt_or_ge a 2 with ha2 | ha2
        · rw [Nat.min_eq_left ha2.le] at h0; nlinarith
        · rw [Nat.min_eq_right ha2] at h0; exfalso; apply h0; push_cast; omega
      rw [fCount_eq_zero_of_gt (a := a) (b := 1) ha_lt, zero_mul, zero_mul]
  rw [hsum_eq, Finset.sum_image fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ by
    have h0 := congrFun h 0; have h2 := congrFun h 2
    simp only [φ, Fin.val_zero, ↓reduceIte, show (2 : Fin 3).1 = 2 from rfl,
      show ¬(2 = 0) by decide, show ¬(2 = 1) by decide] at h0 h2
    obtain ⟨rfl, rfl⟩ : i₁ = i₂ ∧ j₁ = j₂ := ⟨by omega, by omega⟩; rfl, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pathWeightCount_def]; change ∏ k : Fin 3, fCount L[k.1].1 L[k.1].2 (φ ⟨i, j⟩ k) t = _
  rw [Fin.prod_univ_three]
  have hlast : fCount c 1 (-(i : ℤ)) t = (t + c - i).choose c := by
    by_cases hi0 : i = 0
    · subst hi0; simp [fCount_one_middle, Nat.add_comm]
    · rw [fCount_one_middle_neg c (by omega) t, paperChoose_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨Int.natCast_nonneg c, by omega⟩ h,
        Int.toNat_natCast, show ((t : ℤ) + c + -(i : ℤ)).toNat = t + c - i by omega]
  change fCount a 1 (j : ℤ) t * fCount b 1 ((i : ℤ) - j) t * fCount c 1 (-(i : ℤ)) t = _
  rw [hlast]; ring

/-- Counterexample to displayed Eq. `(959)` (`main.tex:958-960`): at `(a, b, c, t) = (1, 2, 1, 1)`,
the true Ehrhart count is `23`, whereas summing `j` down to `-i` yields `24`. -/
theorem eq959_counterexample :
    (blocksSchubert [(1, 1), (2, 1), (1, 1)]).ehrhartCount 1 = 23 ∧
      (∑ i ∈ Finset.range (1 + 1), (1 + 1 - i).choose 1 *
          ∑ j ∈ Finset.Icc (-(i : ℤ)) (1 + (i : ℤ)),
            fCount 1 1 j 1 * fCount 2 1 ((i : ℤ) - j) 1) = 24 ∧
      (blocksSchubert [(1, 1), (2, 1), (1, 1)]).ehrhartCount 1 ≠
        ∑ i ∈ Finset.range (1 + 1), (1 + 1 - i).choose 1 *
          ∑ j ∈ Finset.Icc (-(i : ℤ)) (1 + (i : ℤ)),
            fCount 1 1 j 1 * fCount 2 1 ((i : ℤ) - j) 1 := by
  have h1 : (blocksSchubert [(1, 1), (2, 1), (1, 1)]).ehrhartCount 1 = 23 := by
    rw [ehrhartCount_a1b1c1]; simp only [fCount_t_one, paperChoose_def]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have h2 :
      (∑ i ∈ Finset.range (1 + 1), (1 + 1 - i).choose 1 *
          ∑ j ∈ Finset.Icc (-(i : ℤ)) (1 + (i : ℤ)),
            fCount 1 1 j 1 * fCount 2 1 ((i : ℤ) - j) 1) = 24 := by
    simp only [fCount_t_one, paperChoose_def, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    change (1 + 1 - 0).choose 1 * (∑ j ∈ Finset.Icc (-(0 : ℕ) : ℤ) (1 + (0 : ℕ)), _) +
      (1 + 1 - 1).choose 1 * (∑ j ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 + (1 : ℕ)), _) = 24
    rw [show (Finset.Icc (-(0 : ℕ) : ℤ) (1 + (0 : ℕ)) : Finset ℤ) = {0, 1} by decide,
      show (Finset.Icc (-(1 : ℕ) : ℤ) (1 + (1 : ℕ)) : Finset ℤ) = {-1, 0, 1, 2} by decide]
    norm_num [Nat.choose]
  exact ⟨h1, h2, by omega⟩

/-- **Open Problem 4.4** (`main.tex:965-967`): Ehrhart positivity of `SM_n(1, 1, a, b)`,
`SM_n(a, 1, b, 1)`, `SM_n(a, b, b, a)`, and `SM_n(a, 1, b, 1, c, 1)` for all `a, b, c ≥ 1`. -/
def Problem44 : Prop :=
  ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
    (blocksSchubert [(1, 1), (a, b)]).IsEhrhartPositive ∧
    (blocksSchubert [(a, 1), (b, 1)]).IsEhrhartPositive ∧
    (blocksSchubert [(a, b), (b, a)]).IsEhrhartPositive ∧
    (blocksSchubert [(a, 1), (b, 1), (c, 1)]).IsEhrhartPositive

theorem problem44_def :
    Problem44 ↔
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
        (blocksSchubert [(1, 1), (a, b)]).IsEhrhartPositive ∧
        (blocksSchubert [(a, 1), (b, 1)]).IsEhrhartPositive ∧
        (blocksSchubert [(a, b), (b, a)]).IsEhrhartPositive ∧
        (blocksSchubert [(a, 1), (b, 1), (c, 1)]).IsEhrhartPositive := Iff.rfl

/-- **Open Problem 4.5** (`main.tex:971-973`): Ehrhart positivity of `SM_n(a, b, c, d)` for all
`a, b, c, d ≥ 1`. -/
def Problem45 : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
    (blocksSchubert [(a, b), (c, d)]).IsEhrhartPositive

theorem problem45_def :
    Problem45 ↔
      ∀ a b c d : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
        (blocksSchubert [(a, b), (c, d)]).IsEhrhartPositive := Iff.rfl

/-- `Problem45` immediately implies the three four-block cases of `Problem44`. -/
theorem problem45_implies_twoBlock_cases (h : Problem45) :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (blocksSchubert [(1, 1), (a, b)]).IsEhrhartPositive ∧
      (blocksSchubert [(a, 1), (b, 1)]).IsEhrhartPositive ∧
      (blocksSchubert [(a, b), (b, a)]).IsEhrhartPositive := fun a b ha hb ↦
  ⟨h 1 1 a b le_rfl le_rfl ha hb, h a 1 b 1 ha le_rfl hb le_rfl, h a b b a ha hb hb ha⟩

end ExamplesErratumAndOpenProblems

end Papers.arxiv_2110_11549
