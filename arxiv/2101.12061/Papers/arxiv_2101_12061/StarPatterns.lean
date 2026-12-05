module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Ting Keshia Yap, David Wehlau, Imed
   Zaguia, "Permutations Avoiding Certain Partially-ordered Patterns", arXiv:2101.12061 (v1),
   https://arxiv.org/abs/2101.12061, DOI: https://doi.org/10.37236/10206.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.PartiallyOrderedPattern
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.Combinatorics.PermutationPattern.Simple
import Mathlib.GroupTheory.Perm.Fin

/-!
# Star Partially Ordered Patterns, Matrix Permanents, Juggling Sequences, and Shrub Forests

Formalization of Section 3 (`\label{chap:Q}`) of Yap, Wehlau, and Zaguia, *Permutations Avoiding
Certain Partially-ordered Patterns* (`arXiv:2101.12061v1`), developed under standard Lean axioms:
- **Star partially ordered patterns $Q_k$ and $Q_{k,j}$**: `popQ`, `popQkj`, avoidance index
  characterizations (`avoidsPOP_popQ_iff`, `avoidsPOP_popQ_iff_large_values`), and recursive
  maximum-removal decomposition (`avoidsPOP_popQkj_eraseMaxPerm_iff`).
- **Subsection 3.1**: inductive enumeration (`card_avoidsPOPOfSize_popQ_inductive`), permanent
  invariance (`permanent_transpose_and_permMatrix`), Percus's restriction-matrix lemma
  (`restrictionMatrix`, `card_perm_restriction_eq_permanent`), and permanent enumeration of
  $Av_n(Q_k)$ (`qRestrictionMatrix`, `permanent_qRestrictionMatrix`, `card_avoidsPOPOfSize_popQ`).
- **Subsection 3.2**: state-transition juggling model (`jugglingStateAt`, `IsStateJugglingSeq`,
  `IsGroundStateJugglingSeq`), modular-prose counterexample
  (`erratum_juggling_literal_prose_empty`), Chung--Graham characterization
  (`isGroundStateJugglingSeq_iff`), permanent enumeration (`card_groundStateJugglingSeq`), and
  explicit bijection $\theta$ (`jugglingEquivAvoidsPopQ`).
- **Subsection 3.3**: 2-ary shrub forests (`shrubForests`), heap-zero omission counterexample
  (`erratum_shrubForests_omit_zero`), recursive characterization and enumeration (`shrubRecursive`,
  `shrubRecursive_eq_shrubForests`, `card_shrubForests`), explicit recursive bijection
  (`avoidsPopQ4ToShrub`, `avoidsPopQ4EquivShrub`), and generalized star bijections
  (`avoidsPopQkjEquivAvoidsPopQ`, `avoidsPopQ4jEquivShrub`, `erratum_popQkj_swap_not_preserving`).
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm
open scoped Matrix

/-! ### Star partially ordered patterns $Q_k$ and $Q_{k,j}$ -/

/-- Star partially ordered pattern $Q_k$ of size $k \ge 1$ with `0` dominating `1, ..., k - 1`. -/
def popQ (k : ℕ) (hk : 1 ≤ k) : PartiallyOrderedPattern :=
  { size := k, size_pos := hk, lt := (fun i j ↦ j.val = 0 ∧ 0 < i.val),
    irrefl := ⟨fun _ ⟨h0, hp⟩ ↦ absurd h0 (Nat.ne_of_gt hp)⟩,
    trans := ⟨fun _ _ _ ⟨h0, _⟩ ⟨_, hp⟩ ↦ absurd h0 (Nat.ne_of_gt hp)⟩ }
theorem popQ_def (k : ℕ) (hk : 1 ≤ k) :
    popQ k hk =
      { size := k, size_pos := hk, lt := (fun i j ↦ j.val = 0 ∧ 0 < i.val),
        irrefl := ⟨fun _ ⟨h0, hp⟩ ↦ absurd h0 (Nat.ne_of_gt hp)⟩,
        trans := ⟨fun _ _ _ ⟨h0, _⟩ ⟨_, hp⟩ ↦ absurd h0 (Nat.ne_of_gt hp)⟩ } := by rfl
@[simp, grind =] theorem size_popQ (k : ℕ) (hk : 1 ≤ k) : (popQ k hk).size = k := by rfl
@[simp, grind =] theorem lt_popQ_iff (k : ℕ) (hk : 1 ≤ k) (i j : Fin (popQ k hk).size) :
    (popQ k hk).lt i j ↔ j.val = 0 ∧ 0 < i.val := by rfl
/-- Generalized star POP $Q_{k,j}$ of size $k \ge 1$ in which `j` dominates every `a ≠ j`. -/
def popQkj (k : ℕ) (hk : 1 ≤ k) (j : Fin k) : PartiallyOrderedPattern :=
  { size := k, size_pos := hk, lt := (fun a b ↦ b.val = j.val ∧ a.val ≠ j.val),
    irrefl := ⟨fun _ ⟨hb, ha⟩ ↦ ha hb⟩,
    trans := ⟨fun _ _ _ ⟨hb, _⟩ ⟨_, hne⟩ ↦ absurd hb hne⟩ }
theorem popQkj_def (k : ℕ) (hk : 1 ≤ k) (j : Fin k) :
    popQkj k hk j =
      { size := k, size_pos := hk, lt := (fun a b ↦ b.val = j.val ∧ a.val ≠ j.val),
        irrefl := ⟨fun _ ⟨hb, ha⟩ ↦ ha hb⟩,
        trans := ⟨fun _ _ _ ⟨hb, _⟩ ⟨_, hne⟩ ↦ absurd hb hne⟩ } := by rfl
@[simp, grind =] theorem size_popQkj (k : ℕ) (hk : 1 ≤ k) (j : Fin k) :
    (popQkj k hk j).size = k := by rfl
@[simp, grind =] theorem lt_popQkj_iff (k : ℕ) (hk : 1 ≤ k) (j : Fin k)
    (a b : Fin (popQkj k hk j).size) :
    (popQkj k hk j).lt a b ↔ b.val = j.val ∧ a.val ≠ j.val := by rfl
/-- On `Fin k` positions, `(popQkj k hk j).lt` holds iff `b = j ∧ a ≠ j`. -/
theorem lt_popQkj_cast_iff (k : ℕ) (hk : 1 ≤ k) (j a b : Fin k) :
    (popQkj k hk j).lt (a.cast (size_popQkj k hk j).symm)
      (b.cast (size_popQkj k hk j).symm) ↔ b = j ∧ a ≠ j := by simp [Fin.ext_iff]
/-- The star pattern $Q_k$ coincides with $Q_{k,1}$ (0-indexed `j = ⟨0, hk⟩`). -/
theorem popQ_eq_popQkj_zero (k : ℕ) (hk : 1 ≤ k) : popQ k hk = popQkj k hk ⟨0, hk⟩ :=
  PartiallyOrderedPattern.ext (by simp) fun _ _ ↦ by
    simp only [lt_popQ_iff, lt_popQkj_iff, Fin.val_cast]; omega
/-- A permutation `ω : Equiv.Perm (Fin n)` avoids `popQ k hk` iff `(ω i).val + 2 ≤ i.val + k`. -/
theorem avoidsPOP_popQ_iff_perm {n k : ℕ} (hk : 1 ≤ k) (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPOP (popQ k hk) ↔ ∀ i : Fin n, (ω i).val + 2 ≤ i.val + k := by
  rw [Equiv.Perm.avoidsPOP_iff, Equiv.Perm.containsPOP_iff]
  refine ⟨fun hnot i ↦ ?_, fun hall ⟨f, hf⟩ ↦ ?_⟩
  · by_contra hgt
    let L : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ ω x < ω i
    have hL_card : L.card = (ω i).val := by
      have hmap : L.map ω.toEmbedding = Finset.Iio (ω i) := by
        ext y; simp only [L, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, Finset.mem_Iio]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨ω.symm y, by simpa using hy, by simp⟩⟩
      simpa [Fin.card_Iio] using congrArg Finset.card hmap
    let L1 : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x < i ∧ ω x < ω i
    let R : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ i < x ∧ ω x < ω i
    have hLR_union : L1 ∪ R = L := by
      ext x; simp only [L1, R, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim And.right And.right, fun hx ↦ ?_⟩
      rcases lt_trichotomy x i with hlt | rfl | hgt'
      exacts [Or.inl ⟨hlt, hx⟩, absurd hx (lt_irrefl _), Or.inr ⟨hgt', hx⟩]
    have hLR_disj : Disjoint L1 R := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      lt_asymm (Finset.mem_filter.mp hx1).2.1 (Finset.mem_filter.mp hx2).2.1
    have hL1_le : L1.card ≤ i.val :=
      (Finset.card_le_card fun _ hx ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2.1).trans_eq
        (Fin.card_Iio i)
    have hR_ge : k - 1 ≤ R.card := by
      have := Finset.card_union_of_disjoint hLR_disj; rw [hLR_union, hL_card] at this; omega
    obtain ⟨S, hSR, hScard⟩ := Finset.exists_subset_card_eq hR_ge
    have hiS : i ∉ S := fun hi ↦ lt_irrefl i (Finset.mem_filter.mp (hSR hi)).2.1
    let T : Finset (Fin n) := insert i S
    have hTcard : T.card = (popQ k hk).size := by
      dsimp only [T]; rw [Finset.card_insert_of_notMem hiS, hScard, size_popQ]; omega
    let emb : Fin (popQ k hk).size ↪o Fin n :=
      (Fin.castOrderIso hTcard.symm).toOrderEmbedding.trans (enumFinset T)
    have hemb0 : emb ⟨0, by rw [size_popQ]; exact hk⟩ = i := by
      have h0lt : 0 < T.card := by rw [hTcard, size_popQ]; exact hk
      change enumFinset T ⟨0, h0lt⟩ = i
      rcases Finset.mem_insert.mp (enumFinset_mem T ⟨0, h0lt⟩) with heq | hS
      · exact heq
      · have hilt : i < enumFinset T ⟨0, h0lt⟩ := (Finset.mem_filter.mp (hSR hS)).2.1
        have hi_img : i ∈ Finset.univ.map (enumFinset T).toEmbedding := by
          rw [map_univ_enumFinset]; exact Finset.mem_insert_self i S
        obtain ⟨idx, _, hidx⟩ := Finset.mem_map.mp hi_img; rw [← hidx] at hilt
        exact absurd hilt (not_lt.mpr ((enumFinset T).monotone (Fin.le_def.mpr (Nat.zero_le _))))
    refine hnot ⟨emb, fun a b hab ↦ ?_⟩; rw [lt_popQ_iff] at hab
    rw [show b = ⟨0, by rw [size_popQ]; exact hk⟩ from Fin.ext hab.1, hemb0]
    have hne : emb a ≠ i :=
      hemb0 ▸ emb.injective.ne fun h ↦ by simp [Fin.ext_iff] at h; omega
    exact (Finset.mem_filter.mp
      (hSR ((Finset.mem_insert.mp (enumFinset_mem T _)).resolve_left hne))).2.2
  · let z0 : Fin (popQ k hk).size := ⟨0, by rw [size_popQ]; exact hk⟩
    let i₀ : Fin n := f z0; let U : Finset (Fin n) := Finset.Iic i₀
    have hUne : U.Nonempty := ⟨i₀, Finset.mem_Iic.mpr (le_refl i₀)⟩
    obtain ⟨m, hmU, hm_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (U.image ω) (hUne.image ω))
    have hm_max : ∀ x ∈ U, ω x ≤ ω m := fun x hx ↦
      hm_eq ▸ Finset.le_max' (U.image ω) (ω x) (Finset.mem_image_of_mem ω hx)
    have hi₀_le : ω i₀ ≤ ω m := hm_max i₀ (Finset.mem_Iic.mpr (le_refl i₀))
    let W : Finset (Fin n) := (Finset.univ.erase z0).map f.toEmbedding
    have hW_card : W.card = k - 1 := by
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, size_popQ]
    have hUW_disj : Disjoint U W := Finset.disjoint_left.mpr fun z hzU hzW ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hzW
      exact not_lt_of_ge (Finset.mem_Iic.mp hzU) (f.strictMono (Fin.lt_def.mpr
        (Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h0))))
    have hsub : (U ∪ W).map ω.toEmbedding ⊆ Finset.Iic (ω m) := fun y hy ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy; rw [Finset.mem_Iic]
      rcases Finset.mem_union.mp hz with hzU | hzW
      · exact hm_max z hzU
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hzW
        have ha_pos := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h0)
        exact (hf a z0 (by rw [lt_popQ_iff]; exact ⟨rfl, ha_pos⟩)).le.trans hi₀_le
    have hcard_le := (Finset.card_le_card hsub).trans_eq (Fin.card_Iic (ω m))
    rw [Finset.card_map, Finset.card_union_of_disjoint hUW_disj, Fin.card_Iic, hW_card] at hcard_le
    have := hall m; have : m.val ≤ i₀.val := Fin.le_def.mp (Finset.mem_Iic.mp hmU); omega
/-- A permutation `π : PatternPerm` avoids `popQ k hk` iff `(π.perm i).val + 2 ≤ i.val + k`. -/
theorem avoidsPOP_popQ_iff (k : ℕ) (hk : 1 ≤ k) (π : PatternPerm) :
    π.AvoidsPOP (popQ k hk) ↔ ∀ i : Fin π.size, (π.perm i).val + 2 ≤ i.val + k := by
  rw [avoidsPOP_iff_perm, avoidsPOP_popQ_iff_perm]
/-- Equivalent 1-indexed large-value threshold characterization of avoiding `popQ k hk`. -/
theorem avoidsPOP_popQ_iff_large_values (k : ℕ) (hk : 1 ≤ k) (π : PatternPerm) :
    π.AvoidsPOP (popQ k hk) ↔
      ∀ i : Fin π.size, k ≤ (π.perm i).val + 1 → (π.perm i).val + 2 ≤ i.val + k := by
  rw [avoidsPOP_popQ_iff]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  exact if hlarge : k ≤ (π.perm i).val + 1 then h i hlarge else by omega

/-! ### Maximum-removal decomposition for permutations and star patterns -/

private def predIdx {m : ℕ} (p x : Fin (m + 1)) (hx : x ≠ p) : Fin m :=
  if _ : x.val < p.val then ⟨x.val, by have := p.isLt; omega⟩
  else ⟨x.val - 1, by have := x.isLt; have := Fin.val_ne_of_ne hx; omega⟩
private lemma val_predIdx {m : ℕ} (p x : Fin (m + 1)) (hx : x ≠ p) :
    (predIdx p x hx).val = if x.val < p.val then x.val else x.val - 1 := by
  dsimp [predIdx]; split_ifs <;> rfl
private lemma succAbove_predIdx {m : ℕ} (p x : Fin (m + 1)) (hx : x ≠ p) :
    p.succAbove (predIdx p x hx) = x := by
  have := Fin.val_ne_of_ne hx; ext; by_cases hxp : x.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt p _ (by simp [Fin.lt_def, val_predIdx, hxp]),
      Fin.val_castSucc, val_predIdx]; simp [hxp]
  · rw [Fin.succAbove_of_le_castSucc p _ (by simp [Fin.le_def, val_predIdx, hxp]; omega),
      Fin.val_succ, val_predIdx]; simp [hxp]; omega
private lemma predIdx_succAbove {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    predIdx p (p.succAbove i) (p.succAbove_ne i) = i := by
  ext; rw [val_predIdx]; by_cases hi : i.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt p i hi, Fin.val_castSucc]; simp [hi]
  · rw [Fin.succAbove_of_le_castSucc p i (Fin.le_def.mpr (by simpa using le_of_not_gt hi)),
      Fin.val_succ]; simp [show ¬ i.val + 1 < p.val by omega]
/-- Insert a new maximum value `Fin.last m` at position `p` into `τ : Equiv.Perm (Fin m)`. -/
def insertMaxPerm {m : ℕ} (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun x := if hx : x = p then Fin.last m else Fin.castSucc (τ (predIdx p x hx))
  invFun y := if hy : y = Fin.last m then p
    else p.succAbove (τ.symm ⟨y.val, by
      have := y.isLt; have := Fin.val_ne_of_ne hy; simp [Fin.val_last] at this; omega⟩)
  left_inv x := by
    if hx : x = p then subst hx; simp else
      simp only [hx, ↓reduceDIte, Fin.castSucc_ne_last _, Fin.val_castSucc, Fin.eta,
        Equiv.symm_apply_apply]; exact succAbove_predIdx p x hx
  right_inv y := by
    if hy : y = Fin.last m then subst hy; simp else
      simp only [hy, ↓reduceDIte, p.succAbove_ne _, predIdx_succAbove, Equiv.apply_symm_apply]
      ext; rfl
@[simp, grind =] theorem insertMaxPerm_self {m : ℕ} (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    insertMaxPerm p τ p = Fin.last m := by simp [insertMaxPerm]
@[simp, grind =] theorem insertMaxPerm_succAbove {m : ℕ} (p : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    insertMaxPerm p τ (p.succAbove i) = Fin.castSucc (τ i) := by
  simp [insertMaxPerm, p.succAbove_ne i, predIdx_succAbove]
/-- Remove the maximum value `Fin.last m` from `ω : Equiv.Perm (Fin (m + 1))`. -/
def eraseMaxPerm {m : ℕ} (ω : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) where
  toFun i := ⟨(ω ((ω.symm (Fin.last m)).succAbove i)).val, by
    have hne : ω ((ω.symm (Fin.last m)).succAbove i) ≠ Fin.last m := fun h ↦
      (ω.symm (Fin.last m)).succAbove_ne i (ω.injective (h.trans (ω.apply_symm_apply _).symm))
    have := (ω ((ω.symm (Fin.last m)).succAbove i)).isLt
    have := Fin.val_ne_of_ne hne; simp [Fin.val_last] at this; omega⟩
  invFun j := predIdx (ω.symm (Fin.last m)) (ω.symm (Fin.castSucc j))
    (fun h ↦ Fin.castSucc_ne_last j (ω.symm.injective h))
  left_inv i := by simp only [Fin.castSucc_mk, Fin.eta, Equiv.symm_apply_apply, predIdx_succAbove]
  right_inv j := by ext; simp only [succAbove_predIdx, Equiv.apply_symm_apply, Fin.val_castSucc]
@[simp, grind =] theorem castSucc_eraseMaxPerm_apply {m : ℕ} (ω : Equiv.Perm (Fin (m + 1)))
    (i : Fin m) :
    Fin.castSucc (eraseMaxPerm ω i) = ω ((ω.symm (Fin.last m)).succAbove i) := by ext; rfl
/-- Equivalence decomposing `ω : Equiv.Perm (Fin (m + 1))` into `ω.symm (Fin.last m)` and
`eraseMaxPerm ω`. -/
def maxPosDecomposeEquiv (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) ≃ Fin (m + 1) × Equiv.Perm (Fin m) where
  toFun ω := (ω.symm (Fin.last m), eraseMaxPerm ω)
  invFun q := insertMaxPerm q.1 q.2
  left_inv ω := by
    ext x; if hx : x = ω.symm (Fin.last m) then subst hx; simp [insertMaxPerm_self] else
      have h := succAbove_predIdx (ω.symm (Fin.last m)) x hx
      conv_lhs => rw [← h]
      rw [insertMaxPerm_succAbove, castSucc_eraseMaxPerm_apply, h]
  right_inv := fun ⟨p, τ⟩ ↦ by
    have hp : (insertMaxPerm p τ).symm (Fin.last m) = p := (insertMaxPerm p τ).injective (by simp)
    refine Prod.ext hp (Equiv.ext fun i ↦ Fin.ext ?_)
    have hval := congrArg Fin.val (castSucc_eraseMaxPerm_apply (insertMaxPerm p τ) i)
    rwa [hp, insertMaxPerm_succAbove] at hval
/-- Recursive maximum-removal characterization for $Q_{k,j}$ on `Equiv.Perm (Fin (m + 1))`. -/
theorem avoidsPOP_popQkj_eraseMaxPerm_iff {m k : ℕ} (hk : 1 ≤ k) (j : Fin k)
    (ω : Equiv.Perm (Fin (m + 1))) :
    ω.AvoidsPOP (popQkj k hk j) ↔
      ((ω.symm (Fin.last m)).val < j.val ∨ m + 2 + j.val ≤ (ω.symm (Fin.last m)).val + k) ∧
        (eraseMaxPerm ω).AvoidsPOP (popQkj k hk j) := by
  set p : Fin (m + 1) := ω.symm (Fin.last m); have hωp : ω p = Fin.last m := ω.apply_symm_apply _
  let j' : Fin (popQkj k hk j).size := j.cast (size_popQkj k hk j).symm
  rw [Equiv.Perm.avoidsPOP_iff, Equiv.Perm.containsPOP_iff,
    Equiv.Perm.avoidsPOP_iff, Equiv.Perm.containsPOP_iff]
  refine ⟨fun hnot ↦ ⟨?_, ?_⟩, fun ⟨hp_cond, hnot'⟩ ⟨f, hf⟩ ↦ ?_⟩
  · by_contra hbad; push Not at hbad; rcases hbad with ⟨hj_le, hp_lt⟩
    let g : Fin (popQkj k hk j).size → Fin (m + 1) := fun a ↦
      if _ : a.val < j.val then ⟨a.val, by have := p.isLt; omega⟩
      else ⟨p.val + (a.val - j.val), by have := a.isLt; simp only [size_popQkj] at this; omega⟩
    have hg_mono : StrictMono g := fun a b hab ↦ by
      rw [Fin.lt_def] at hab ⊢; simp only [g]; split_ifs <;> simp <;> omega
    refine hnot ⟨OrderEmbedding.ofStrictMono g hg_mono, fun a b hab ↦ ?_⟩
    rw [lt_popQkj_iff] at hab; rcases hab with ⟨hbj, hane⟩
    have hb : b = j' := Fin.ext (hbj.trans (Fin.val_cast _ _).symm)
    have hgj : g j' = p := by ext; simp [g, j']
    have hga_ne : g a ≠ p :=
      hgj ▸ hg_mono.injective.ne fun h ↦ hane (by simpa [j'] using congrArg Fin.val h)
    have hω_ne : ω (g a) ≠ Fin.last m := fun h ↦ hga_ne (ω.injective (h.trans hωp.symm))
    simp only [OrderEmbedding.coe_ofStrictMono, hb, hgj, hωp]; refine Fin.lt_def.mpr ?_
    have := (ω (g a)).isLt; have hv := Fin.val_ne_of_ne hω_ne; simp [Fin.val_last] at hv ⊢; omega
  · rintro ⟨f', hf'⟩; refine hnot ⟨f'.trans p.succAboveOrderEmb, fun a b hab ↦ ?_⟩
    change ω (p.succAbove (f' a)) < ω (p.succAbove (f' b))
    rw [← castSucc_eraseMaxPerm_apply, ← castSucc_eraseMaxPerm_apply]
    exact Fin.castSucc_lt_castSucc_iff.mpr (hf' a b hab)
  · by_cases hex : ∃ a : Fin (popQkj k hk j).size, f a = p
    · rcases hex with ⟨a, hfa⟩
      have haj : a = j' := by
        by_contra hne
        have hlt := hf a j' (by
          rw [lt_popQkj_iff]; exact ⟨by simp [j'], fun h ↦ hne (Fin.ext (by simpa [j'] using h))⟩)
        rw [hfa, hωp] at hlt; exact not_lt_of_ge (Fin.le_last _) hlt
      let fv : Fin k → ℕ := fun x ↦ (f (x.cast (size_popQkj k hk j).symm)).val
      have hfv_mono : StrictMono fv := fun x y hxy ↦ f.strictMono (by simpa using hxy)
      have hfv_j : fv j = p.val := by change (f j').val = p.val; rw [← haj, hfa]
      have hgap : ∀ x d : ℕ, (hxd : x + d < k) → fv ⟨x, by omega⟩ + d ≤ fv ⟨x + d, hxd⟩ := by
        intro x d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hxd; have := ih (by omega)
          have := hfv_mono (show (⟨x + d, by omega⟩ : Fin k) < ⟨x + (d + 1), hxd⟩ by
            simp [Fin.lt_def]); omega
      have h0 := hgap 0 j.val (by simp); simp only [zero_add, Fin.eta] at h0
      have h2 := hgap j.val (k - 1 - j.val) (by have := j.isLt; omega); simp only [Fin.eta] at h2
      have hlt_top : fv ⟨j.val + (k - 1 - j.val), by have := j.isLt; omega⟩ < m + 1 := (f _).isLt
      have hjlt := j.isLt; omega
    · push Not at hex
      let g : Fin (popQkj k hk j).size → Fin m := fun a ↦ predIdx p (f a) (hex a)
      have hg_mono : StrictMono g := fun a b hab ↦ not_le.mp fun hge ↦ by
        have hsucc : p.succAbove (g b) ≤ p.succAbove (g a) := p.succAboveOrderEmb.monotone hge
        dsimp only [g] at hsucc; rw [succAbove_predIdx, succAbove_predIdx] at hsucc
        exact not_lt_of_ge hsucc (f.strictMono hab)
      refine hnot' ⟨OrderEmbedding.ofStrictMono g hg_mono, fun a b hab ↦ ?_⟩
      rw [← Fin.castSucc_lt_castSucc_iff]; dsimp only [OrderEmbedding.coe_ofStrictMono, g]
      rw [castSucc_eraseMaxPerm_apply, castSucc_eraseMaxPerm_apply, succAbove_predIdx,
        succAbove_predIdx]; exact hf a b hab

/-! ### Subsection 3.1: Enumeration of $Av_n(Q_k)$ and Matrix Permanents -/

private lemma card_valid_maxPos_popQ {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    (Finset.univ.filter fun p : Fin (m + 1) ↦ m + 2 ≤ p.val + k).card = k - 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · convert Finset.card_empty; rw [Finset.filter_eq_empty_iff]; intro p _; have := p.isLt; omega
  · rw [show (Finset.univ.filter fun p : Fin (m + 1) ↦ m + 2 ≤ p.val + k) =
        Finset.Ici ⟨m + 2 - k, by omega⟩ by ext p; simp [Finset.mem_Ici, Fin.le_def],
      Fin.card_Ici]; dsimp; omega
/-- Inductive recurrence for $Av_n(Q_k)$ obtained by removing the maximum element $n$. -/
theorem card_avoidsPOPOfSize_popQ_succ {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    (avoidsPOPOfSize (m + 1) (popQ k hk)).card =
      (k - 1) * (avoidsPOPOfSize m (popQ k hk)).card := by
  rw [card_avoidsPOPOfSize_eq_card_filter (by omega : 0 < m + 1),
    card_avoidsPOPOfSize_eq_card_filter (by omega : 0 < m), popQ_eq_popQkj_zero]
  let S := Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦ ω.AvoidsPOP (popQkj k hk ⟨0, hk⟩)
  let Pset := Finset.univ.filter fun p : Fin (m + 1) ↦ m + 2 ≤ p.val + k
  let Tset := Finset.univ.filter fun τ : Equiv.Perm (Fin m) ↦ τ.AvoidsPOP (popQkj k hk ⟨0, hk⟩)
  have hbij : S.card = (Pset ×ˢ Tset).card := by
    refine Finset.card_bij (fun ω _ ↦ maxPosDecomposeEquiv m ω) (fun ω hω ↦ ?_)
      (fun _ _ _ _ h ↦ (maxPosDecomposeEquiv m).injective h) (fun q hq ↦ ?_)
    · have h1 := (avoidsPOP_popQkj_eraseMaxPerm_iff hk ⟨0, hk⟩ ω).mp (Finset.mem_filter.mp hω).2
      simp only [Nat.not_lt_zero, false_or, add_zero] at h1
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩⟩
    · rcases Finset.mem_product.mp hq with ⟨hp, hτ⟩
      refine ⟨(maxPosDecomposeEquiv m).symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (maxPosDecomposeEquiv m).apply_symm_apply q⟩
      have hs := (maxPosDecomposeEquiv m).apply_symm_apply q
      have hp' : ((maxPosDecomposeEquiv m).symm q).symm (Fin.last m) = q.1 :=
        congrArg Prod.fst hs
      have hτ' : eraseMaxPerm ((maxPosDecomposeEquiv m).symm q) = q.2 := congrArg Prod.snd hs
      rw [avoidsPOP_popQkj_eraseMaxPerm_iff, hp', hτ']
      exact ⟨Or.inr (by simpa using (Finset.mem_filter.mp hp).2), (Finset.mem_filter.mp hτ).2⟩
  rw [show (Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
      ω.AvoidsPOP (popQkj k hk ⟨0, hk⟩)) = S from rfl,
    hbij, Finset.card_product, card_valid_maxPos_popQ hk hkm]
/-- Inductive proof of Gao--Kitaev's enumeration of $Av_n(Q_k)$ for $1 \le k \le n$. -/
theorem card_avoidsPOPOfSize_popQ_inductive {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (avoidsPOPOfSize n (popQ k hk)).card = (k - 1).factorial * (k - 1) ^ (n - k + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [card_avoidsPOPOfSize_eq_card_filter (by omega : 0 < n), show (Finset.univ.filter
        fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPOP (popQ 1 (le_refl 1))) = ∅ by
      rw [Finset.filter_eq_empty_iff]; intro ω _ hω
      have := (avoidsPOP_popQ_iff_perm (le_refl 1) ω).mp hω ⟨0, hkn⟩; simp at this,
      Finset.card_empty]; simp [Nat.zero_pow (by omega : 0 < n - 1 + 1)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn; clear hkn
    rw [show k + d - k + 1 = d + 1 by omega]; induction d with
    | zero =>
      have hbase := card_avoidsPOPOfSize_of_lt (P := popQ k hk) (n := k - 1) (by omega)
        (by rw [size_popQ]; omega)
      have hstep := card_avoidsPOPOfSize_popQ_succ (m := k - 1) (by omega) hk (by omega)
      rw [show k - 1 + 1 = k + 0 by omega] at hstep; rw [hstep, hbase, pow_one, mul_comm]
    | succ d ih =>
      have hstep := card_avoidsPOPOfSize_popQ_succ (m := k + d) (by omega) hk (by omega)
      rw [show k + (d + 1) = k + d + 1 by omega, hstep, ih]; ring
/-- Matrix permanent invariance under transposition and permutation-matrix multiplication. -/
theorem permanent_transpose_and_permMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (M : Matrix ι ι R) (P Q : Equiv.Perm ι) :
    Mᵀ.permanent = M.permanent ∧
      (P.permMatrix R * M * Q.permMatrix R).permanent = M.permanent := by
  refine ⟨Matrix.permanent_transpose M, ?_⟩
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.permMatrix,
    PEquiv.mul_toMatrix_toPEquiv, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]
/-- Binary $n \times n$ matrix representing a position-to-value restriction relation `R`. -/
def restrictionMatrix {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j ↦ if R i j then 1 else 0
theorem restrictionMatrix_def {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    restrictionMatrix R = Matrix.of fun i j ↦ if R i j then 1 else 0 := by rfl
@[simp, grind =] theorem restrictionMatrix_apply {n : ℕ} (R : Fin n → Fin n → Prop)
    [DecidableRel R] (i j : Fin n) :
    restrictionMatrix R i j = if R i j then 1 else 0 := by rfl
/-- Percus's lemma: `#{σ | ∀ i, R i (σ i)} = (restrictionMatrix R).permanent`. -/
theorem card_perm_restriction_eq_permanent {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, R i (σ i)).card =
      (restrictionMatrix R).permanent := by
  rw [← Matrix.permanent_transpose, Matrix.permanent, Finset.card_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  if h : ∀ i : Fin n, R i (σ i) then simp [h] else
    simp only [h, ↓reduceIte]; push Not at h; rcases h with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
/-- Binary restriction relation representing avoidance of $Q_k$ (`j.val + 2 ≤ i.val + k`). -/
def qRestrictionRel (n k : ℕ) (i j : Fin n) : Prop := j.val + 2 ≤ i.val + k
@[simp, grind =] theorem qRestrictionRel_iff (n k : ℕ) (i j : Fin n) :
    qRestrictionRel n k i j ↔ j.val + 2 ≤ i.val + k := by rfl
instance instDecidableRelQRestrictionRel (n k : ℕ) : DecidableRel (qRestrictionRel n k) :=
  fun i j ↦ decidable_of_iff (j.val + 2 ≤ i.val + k) (qRestrictionRel_iff n k i j).symm
/-- Binary $n \times n$ matrix representing avoidance of $Q_k$. -/
def qRestrictionMatrix (n k : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  restrictionMatrix (qRestrictionRel n k)
theorem qRestrictionMatrix_def (n k : ℕ) :
    qRestrictionMatrix n k = restrictionMatrix (qRestrictionRel n k) := by rfl
@[simp, grind =] theorem qRestrictionMatrix_apply (n k : ℕ) (i j : Fin n) :
    qRestrictionMatrix n k i j = if j.val + 2 ≤ i.val + k then 1 else 0 := by
  rw [qRestrictionMatrix_def, restrictionMatrix_apply]
  exact ite_congr (propext (qRestrictionRel_iff n k i j)) (fun _ ↦ rfl) (fun _ ↦ rfl)
/-- Avoidance of $Q_k$ in `Equiv.Perm (Fin n)` is represented by `qRestrictionMatrix n k`. -/
theorem avoidsPOP_popQ_iff_qRestrictionMatrix {n k : ℕ} (hk : 1 ≤ k) (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPOP (popQ k hk) ↔ ∀ i : Fin n, qRestrictionMatrix n k i (ω i) = 1 := by
  rw [avoidsPOP_popQ_iff_perm]; exact forall_congr' fun _ ↦ by simp
/-- For `1 ≤ n, k`, `(avoidsPOPOfSize n (popQ k hk)).card = (qRestrictionMatrix n k).permanent`. -/
theorem card_avoidsPOPOfSize_popQ_eq_permanent {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (avoidsPOPOfSize n (popQ k hk)).card = (qRestrictionMatrix n k).permanent := by
  rw [card_avoidsPOPOfSize_eq_card_filter hn, qRestrictionMatrix_def,
    ← card_perm_restriction_eq_permanent]; congr 1; ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, qRestrictionRel_iff]
  exact avoidsPOP_popQ_iff_perm hk ω
private lemma permanent_qRestrictionMatrix_step (d k : ℕ) :
    (qRestrictionMatrix (d + 2) k).permanent =
      min (d + 2) (k - 1) * (qRestrictionMatrix (d + 1) k).permanent := by
  rw [← Matrix.permanent_transpose (qRestrictionMatrix (d + 2) k),
    ← Matrix.permanent_transpose (qRestrictionMatrix (d + 1) k), Matrix.permanent,
    Matrix.permanent, ← Equiv.sum_comp (Equiv.Perm.decomposeFin' (n := d)).symm,
    Fintype.sum_prod_type]
  have hterm : ∀ j₀ : Fin (d + 2), ∀ τ : Equiv.Perm (Fin (d + 1)),
      (∏ i : Fin (d + 2),
          (qRestrictionMatrix (d + 2) k)ᵀ (Equiv.Perm.decomposeFin'.symm (j₀, τ) i) i) =
        (if j₀.val + 2 ≤ k then 1 else 0) *
          ∏ i : Fin (d + 1), (qRestrictionMatrix (d + 1) k)ᵀ (τ i) i := fun j₀ τ ↦ by
    rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin'_symm, Equiv.Perm.decomposeFin'Symm_zero]
    simp only [Matrix.transpose_apply, qRestrictionMatrix_apply, Fin.val_zero, zero_add]
    if hj₀ : j₀.val + 2 ≤ k then
      simp only [hj₀, ↓reduceIte, one_mul]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Equiv.Perm.decomposeFin'Symm_succ]; simp only [Fin.val_succ, Fin.succAbove]
      split_ifs with hlt h1 h2 <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;>
        omega
    else simp [hj₀]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]; congr 1; rw [← Finset.card_filter]
  by_cases hlt' : k - 1 < d + 2
  · rw [Nat.min_eq_right (by omega)]; rcases k with _ | _ | k'
    · convert Finset.card_empty; rw [Finset.filter_eq_empty_iff]; intro _ _; omega
    · convert Finset.card_empty; rw [Finset.filter_eq_empty_iff]; intro _ _; omega
    · rw [show (Finset.univ.filter fun j₀ : Fin (d + 2) ↦ j₀.val + 2 ≤ k' + 2) =
          Finset.Iio ⟨k' + 1, by omega⟩ by ext j₀; simp [Fin.lt_def], Fin.card_Iio]; rfl
  · rw [Nat.min_eq_left (by omega), show (Finset.univ.filter fun j₀ : Fin (d + 2) ↦
        j₀.val + 2 ≤ k) = Finset.univ by ext j₀; simp; have := j₀.isLt; omega, Finset.card_fin]
/-- Exact evaluation of `(qRestrictionMatrix n k).permanent` for all `n` and `1 ≤ k`. -/
theorem permanent_qRestrictionMatrix (n k : ℕ) (hk : 1 ≤ k) :
    (qRestrictionMatrix n k).permanent =
      if k ≤ n then (k - 1).factorial * (k - 1) ^ (n - k + 1) else n.factorial := by
  have hall_lt : ∀ m : ℕ, m < k → (qRestrictionMatrix m k).permanent = m.factorial := by
    intro m; induction m with
    | zero => intro _; simp [Matrix.permanent_isEmpty]
    | succ m ih =>
      intro hmk; rcases m with _ | d
      · rw [Matrix.permanent_eq_elem_of_card_eq_one (by simp) 0]
        simp only [qRestrictionMatrix_apply, Fin.val_zero, zero_add, Nat.factorial_one]
        split_ifs <;> omega
      · rw [permanent_qRestrictionMatrix_step, ih (by omega), Nat.min_eq_left (by omega),
          Nat.factorial_succ (d + 1)]
  split_ifs with hkn
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · rcases n with _ | _ | d'
      · omega
      · rw [Matrix.permanent_eq_elem_of_card_eq_one (by simp) 0]; simp
      · rw [permanent_qRestrictionMatrix_step]; simp [Nat.zero_pow (by omega : 0 < d' + 2)]
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkn; rw [show k + c - k + 1 = c + 1 by omega]
      induction c with
      | zero =>
        rcases k with _ | _ | k'
        exacts [by omega, by omega, by
          rw [Nat.add_zero, permanent_qRestrictionMatrix_step, hall_lt (k' + 1) (by omega),
            Nat.min_eq_right (by omega), pow_one, mul_comm]; rfl]
      | succ c ih =>
        have hstep := permanent_qRestrictionMatrix_step (k + c - 1) k
        rw [show k + c - 1 + 2 = k + (c + 1) by omega,
          show k + c - 1 + 1 = k + c by omega] at hstep
        rw [hstep, ih (by omega), Nat.min_eq_right (by omega)]; ring
  · exact hall_lt n (by omega)
/-- Permanent-based enumeration of $Av_n(Q_k)$ for all `1 ≤ n` and `1 ≤ k`. -/
theorem card_avoidsPOPOfSize_popQ {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (avoidsPOPOfSize n (popQ k hk)).card =
      if k ≤ n then (k - 1).factorial * (k - 1) ^ (n - k + 1) else n.factorial := by
  rw [card_avoidsPOPOfSize_popQ_eq_permanent hn hk, permanent_qRestrictionMatrix n k hk]

/-! ### Subsection 3.2: Juggling Sequences -/

/-- Occupied future landing beats after `k` steps of period-`n` throw tuple `t` from `state`. -/
def jugglingStateAt (n : ℕ) (state : Finset ℕ) (t : Fin n → ℕ) : ℕ → Finset ℕ
  | 0 => state
  | k + 1 =>
    let S := jugglingStateAt n state t k
    if hk : k < n then if k ∈ S then insert (k + t ⟨k, hk⟩) (S.erase k) else S else S
@[simp, grind =] theorem jugglingStateAt_zero (n : ℕ) (state : Finset ℕ) (t : Fin n → ℕ) :
    jugglingStateAt n state t 0 = state := by rfl
@[simp, grind =] theorem jugglingStateAt_succ_of_lt (n : ℕ) (state : Finset ℕ) (t : Fin n → ℕ)
    {k : ℕ} (hk : k < n) :
    jugglingStateAt n state t (k + 1) =
      if k ∈ jugglingStateAt n state t k then
        insert (k + t ⟨k, hk⟩) ((jugglingStateAt n state t k).erase k)
      else jugglingStateAt n state t k := by simp [jugglingStateAt, hk]
/-- A period-`n` throw sequence `t : Fin n → ℕ` is a valid juggling sequence for landing-beat
state `state` when each occupied beat `i` throws with `t i > 0` to an unoccupied future beat
`i + t i`, each unoccupied beat sets `t i = 0`, and beat `n` reaches `state + n`. -/
def IsStateJugglingSeq (n : ℕ) (state : Finset ℕ) (t : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, if i.val ∈ jugglingStateAt n state t i.val then
      0 < t i ∧ i.val + t i ∉ jugglingStateAt n state t i.val else t i = 0) ∧
    jugglingStateAt n state t n = state.map (addLeftEmbedding n)
theorem isStateJugglingSeq_def (n : ℕ) (state : Finset ℕ) (t : Fin n → ℕ) :
    IsStateJugglingSeq n state t ↔
      (∀ i : Fin n, if i.val ∈ jugglingStateAt n state t i.val then
          0 < t i ∧ i.val + t i ∉ jugglingStateAt n state t i.val else t i = 0) ∧
        jugglingStateAt n state t n = state.map (addLeftEmbedding n) := by rfl
/-- The `b`-ball ground state `{0, 1, ..., b - 1}`. -/
def groundState (b : ℕ) : Finset ℕ := Finset.Ico 0 b
theorem groundState_def (b : ℕ) : groundState b = Finset.Ico 0 b := by rfl
@[simp, grind =] theorem mem_groundState {b x : ℕ} : x ∈ groundState b ↔ x < b := by
  simp [groundState]
/-- A period-`n` ground-state `b`-ball juggling sequence. -/
def IsGroundStateJugglingSeq (n b : ℕ) (t : Fin n → ℕ) : Prop :=
  IsStateJugglingSeq n (groundState b) t
theorem isGroundStateJugglingSeq_def (n b : ℕ) (t : Fin n → ℕ) :
    IsGroundStateJugglingSeq n b t ↔ IsStateJugglingSeq n (groundState b) t := by rfl
/-- Literal modular prose conditions on a binary vector `σ : Fin n → Fin 2` and `t : Fin n → ℕ`. -/
def IsLiteralProseJugglingSeq (n : ℕ) (σ : Fin n → Fin 2) (t : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, σ i = 1 ↔ 0 < t i) ∧ Function.Injective (fun i : Fin n ↦ (i.val + t i) % n) ∧
    (∀ i : Fin n, σ i = 1 ↔ ∃ j : Fin n, i.val % n = (j.val + t j) % n)
/-- Counterexample to the literal modular prose conditions at `n = 2, b = 1` (`σ = ![1, 0]`). -/
theorem erratum_juggling_literal_prose_empty :
    ¬ ∃ t : Fin 2 → ℕ, IsLiteralProseJugglingSeq 2 ![1, 0] t := by
  rintro ⟨t, _, hinj, hland⟩
  let g : Fin 2 → Fin 2 := fun j ↦ ⟨(j.val + t j) % 2, Nat.mod_lt _ (by decide)⟩
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (fun a b h ↦ hinj (congrArg Fin.val h) :
    Function.Injective g) 1
  have h1 : (![1, 0] : Fin 2 → Fin 2) 1 = 1 := (hland 1).mpr ⟨j, (congrArg Fin.val hj).symm⟩
  revert h1; decide
private lemma jugglingStateAt_invariant {n : ℕ} {state : Finset ℕ} {t : Fin n → ℕ}
    (hstep : ∀ i : Fin n, if i.val ∈ jugglingStateAt n state t i.val then
      0 < t i ∧ i.val + t i ∉ jugglingStateAt n state t i.val else t i = 0) :
    ∀ k : ℕ, k ≤ n → Disjoint (Finset.Ico 0 k) (jugglingStateAt n state t k) ∧
      Finset.Ico 0 k ∪ jugglingStateAt n state t k =
        state ∪ (Finset.univ.filter fun i : Fin n ↦ i.val < k).image (fun i ↦ i.val + t i) ∧
      Disjoint state
        ((Finset.univ.filter fun i : Fin n ↦ i.val < k).image (fun i ↦ i.val + t i)) := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hkn; have hk : k < n := by omega
    obtain ⟨hdisj, hunion, hdisj_st⟩ := ih (by omega)
    have hS_ge : ∀ x ∈ jugglingStateAt n state t k, k ≤ x := fun x hx ↦ not_lt.mp fun hlt ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_Ico.mpr ⟨Nat.zero_le x, hlt⟩) hx
    have hstep_k : if k ∈ jugglingStateAt n state t k then
        0 < t ⟨k, hk⟩ ∧ k + t ⟨k, hk⟩ ∉ jugglingStateAt n state t k
      else t ⟨k, hk⟩ = 0 := hstep ⟨k, hk⟩
    have hfilter_succ : (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n ↦ i.val < k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hIco_succ : Finset.Ico 0 (k + 1) = insert k (Finset.Ico 0 k) := by
      ext x; simp only [Finset.mem_Ico, zero_le, true_and, Finset.mem_insert]; omega
    rw [jugglingStateAt_succ_of_lt n state t hk, hfilter_succ, Finset.image_insert]
    split_ifs at hstep_k ⊢ with hmem
    · rcases hstep_k with ⟨ht_pos, hnot_mem⟩
      have hdisj' : Disjoint (Finset.Ico 0 (k + 1))
          (insert (k + t ⟨k, hk⟩) ((jugglingStateAt n state t k).erase k)) :=
        Finset.disjoint_left.mpr fun x hx hxS ↦ by
          have hxk := (Finset.mem_Ico.mp hx).2
          rcases Finset.mem_insert.mp hxS with rfl | hxE
          · omega
          · have := hS_ge x (Finset.mem_of_mem_erase hxE)
            have := (Finset.mem_erase.mp hxE).1; omega
      have hunion' : Finset.Ico 0 (k + 1) ∪
            insert (k + t ⟨k, hk⟩) ((jugglingStateAt n state t k).erase k) =
          insert (k + t ⟨k, hk⟩) (Finset.Ico 0 k ∪ jugglingStateAt n state t k) := by
        ext x; simp only [hIco_succ, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        if hxk : x = k then subst hxk; simp [hmem] else tauto
      have hnot_st : k + t ⟨k, hk⟩ ∉ state := fun hst ↦
        (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_union_left _ hst)).elim
          (fun hI ↦ by have := (Finset.mem_Ico.mp hI).2; omega) hnot_mem
      exact ⟨hdisj', by rw [hunion', hunion, Finset.union_insert],
        Finset.disjoint_insert_right.mpr ⟨hnot_st, hdisj_st⟩⟩
    · have hdisj' : Disjoint (Finset.Ico 0 (k + 1)) (jugglingStateAt n state t k) :=
        Finset.disjoint_left.mpr fun x hx hxS ↦ by
          have := (Finset.mem_Ico.mp hx).2; have := hS_ge x hxS
          have : x ≠ k := fun h ↦ hmem (h ▸ hxS); omega
      have hnot_st : k + t ⟨k, hk⟩ ∉ state := fun hst ↦ by
        rw [hstep_k, add_zero] at hst
        exact (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_union_left _ hst)).elim
          (fun hI ↦ lt_irrefl k (Finset.mem_Ico.mp hI).2) hmem
      refine ⟨hdisj', ?_, Finset.disjoint_insert_right.mpr ⟨hnot_st, hdisj_st⟩⟩
      dsimp only
      rw [hIco_succ, Finset.insert_union, hunion, hstep_k, add_zero, Finset.union_insert]
private lemma juggling_step_of_sdiff_formula {n b k : ℕ} {t : Fin n → ℕ} (hk : k < n)
    (himg : Finset.univ.image (fun i : Fin n ↦ i.val + t i) = Finset.Ico b (b + n))
    (hinj : Function.Injective (fun i : Fin n ↦ i.val + t i)) (hge_b : ∀ i : Fin n, b ≤ i.val + t i)
    (hSk : jugglingStateAt n (groundState b) t k =
      (groundState b ∪
        (Finset.univ.filter fun i : Fin n ↦ i.val < k).image (fun i ↦ i.val + t i)) \
      Finset.Ico 0 k) :
    if k ∈ jugglingStateAt n (groundState b) t k then
      0 < t ⟨k, hk⟩ ∧ k + t ⟨k, hk⟩ ∉ jugglingStateAt n (groundState b) t k
    else t ⟨k, hk⟩ = 0 := by
  rw [hSk]; split_ifs with hmem
  · have ht_pos : 0 < t ⟨k, hk⟩ := by
      by_contra hle0; have ht0 : t ⟨k, hk⟩ = 0 := by omega
      have hval : (⟨k, hk⟩ : Fin n).val + t ⟨k, hk⟩ = k := by simp [ht0]
      have hge := hge_b ⟨k, hk⟩; rw [hval] at hge
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hmem).1 with hgs | hF
      · rw [mem_groundState] at hgs; omega
      · obtain ⟨j, hjF, hj_eq⟩ := Finset.mem_image.mp hF
        have hjlt := (Finset.mem_filter.mp hjF).2
        rw [hinj (hj_eq.trans hval.symm)] at hjlt; simp at hjlt
    refine ⟨ht_pos, fun hland ↦ ?_⟩
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hland).1 with hgs | hF
    · have : b ≤ k + t ⟨k, hk⟩ := hge_b ⟨k, hk⟩; rw [mem_groundState] at hgs; omega
    · obtain ⟨j, hjF, hj_eq⟩ := Finset.mem_image.mp hF
      have hjlt := (Finset.mem_filter.mp hjF).2
      rw [hinj (show j.val + t j = (⟨k, hk⟩ : Fin n).val + t ⟨k, hk⟩ from hj_eq)] at hjlt
      simp at hjlt
  · by_contra hne0; have ht_pos : 0 < t ⟨k, hk⟩ := Nat.pos_of_ne_zero hne0
    refine hmem (Finset.mem_sdiff.mpr ⟨?_, by simp⟩)
    if hlt_b : k < b then exact Finset.mem_union_left _ (mem_groundState.mpr hlt_b) else
      have hmem_Ico : k ∈ Finset.Ico b (b + n) := by simp only [Finset.mem_Ico]; omega
      rw [← himg] at hmem_Ico; obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hmem_Ico
      refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hj_eq⟩)
      have hj_ne : j.val ≠ k := fun h ↦ by
        have hjeq : j = ⟨k, hk⟩ := Fin.ext h; subst hjeq
        have hj_eq' : k + t ⟨k, hk⟩ = k := hj_eq; omega
      omega
/-- Chung--Graham characterization of ground-state juggling sequences: `t` is valid iff the landing
beats `{i + t i}` equal `Finset.Ico b (b + n)`. -/
theorem isGroundStateJugglingSeq_iff (n b : ℕ) (t : Fin n → ℕ) :
    IsGroundStateJugglingSeq n b t ↔
      Finset.univ.image (fun i : Fin n ↦ i.val + t i) = Finset.Ico b (b + n) := by
  have hmap_gs : (groundState b).map (addLeftEmbedding n) = Finset.Ico n (n + b) := by
    ext x; simp only [groundState, Finset.mem_map, Finset.mem_Ico, zero_le, true_and,
      addLeftEmbedding_apply]
    exact ⟨fun ⟨y, _, hyx⟩ ↦ by omega, fun ⟨hnx, hlt⟩ ↦ ⟨x - n, by omega, by omega⟩⟩
  have hfilt_univ : (Finset.univ.filter fun i : Fin n ↦ i.val < n) = Finset.univ := by ext i; simp
  refine ⟨fun ⟨hstep, hend⟩ ↦ ?_, fun himg ↦ ?_⟩
  · obtain ⟨_, hunion, hdisj_st⟩ := jugglingStateAt_invariant hstep n (le_refl n)
    rw [hend, hmap_gs, hfilt_univ] at hunion; rw [hfilt_univ] at hdisj_st
    rw [show Finset.Ico 0 n ∪ Finset.Ico n (n + b) = Finset.Ico 0 (b + n) by
      ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega] at hunion
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hx_all : x ∈ Finset.Ico 0 (b + n) := hunion ▸ Finset.mem_union_right _ hx
      have hx_not_gs : x ∉ groundState b := Finset.disjoint_right.mp hdisj_st hx
      simp only [Finset.mem_Ico, mem_groundState] at hx_all hx_not_gs ⊢; omega
    · have hx_all : x ∈ Finset.Ico 0 (b + n) := by simp only [Finset.mem_Ico] at hx ⊢; omega
      exact (Finset.mem_union.mp (hunion ▸ hx_all)).resolve_left
        (by simp only [Finset.mem_Ico, mem_groundState] at hx ⊢; omega)
  · have hinj : Function.Injective (fun i : Fin n ↦ i.val + t i) := by
      have hcard : (Finset.univ.image (fun i : Fin n ↦ i.val + t i)).card =
          (Finset.univ : Finset (Fin n)).card := by
        rw [himg, Nat.card_Ico, add_tsub_cancel_left, Finset.card_fin]
      exact fun i j hij ↦ Finset.injOn_of_card_image_eq hcard (Finset.mem_univ i)
        (Finset.mem_univ j) hij
    have hge_b : ∀ i : Fin n, b ≤ i.val + t i := fun i ↦
      (Finset.mem_Ico.mp (himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))).1
    have hstate_eq : ∀ k : ℕ, k ≤ n → jugglingStateAt n (groundState b) t k =
        (groundState b ∪
          (Finset.univ.filter fun i : Fin n ↦ i.val < k).image (fun i ↦ i.val + t i)) \
          Finset.Ico 0 k := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hkn; have hk : k < n := by omega
        have hSk := ih (by omega)
        have hstep_ok := juggling_step_of_sdiff_formula hk himg hinj hge_b hSk
        rw [jugglingStateAt_succ_of_lt n (groundState b) t hk, show (Finset.univ.filter
            fun i : Fin n ↦ i.val < k + 1) = insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n ↦
              i.val < k) by ext i; simp [Fin.ext_iff]; omega, Finset.image_insert]
        split_ifs at hstep_ok ⊢ with hmem
        · ext x; simp only [hSk, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
            Finset.mem_union, Finset.mem_Ico, zero_le, true_and]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases h with rfl | ⟨hxk, hxU, hxI⟩
            exacts [⟨Or.inr (Or.inl rfl), by omega⟩, ⟨hxU.imp id Or.inr, by omega⟩]
          · rcases h with ⟨hxU | (rfl | hxF), hxI⟩
            exacts [Or.inr ⟨by omega, Or.inl hxU, by omega⟩, Or.inl rfl,
              Or.inr ⟨by omega, Or.inr hxF, by omega⟩]
        · ext x; have hmem' := hmem; rw [hSk] at hmem' ⊢; rw [hstep_ok, add_zero]
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico,
            zero_le, true_and] at hmem' ⊢
          refine ⟨fun ⟨hxU, hxI⟩ ↦ ⟨hxU.imp id Or.inr, ?_⟩, fun ⟨h, hxI⟩ ↦ ?_⟩
          · have : x ≠ k := fun h ↦ by subst h; exact hmem' ⟨hxU, hxI⟩
            omega
          · rcases h with hxU | rfl | hxF
            exacts [⟨Or.inl hxU, by omega⟩, by omega, ⟨Or.inr hxF, by omega⟩]
    refine ⟨fun i ↦ juggling_step_of_sdiff_formula i.isLt himg hinj hge_b
      (hstate_eq i.val i.isLt.le), ?_⟩
    rw [hstate_eq n (le_refl n), hmap_gs, hfilt_univ, himg]; ext x
    simp only [groundState, Finset.mem_sdiff, Finset.mem_union, Finset.mem_Ico, zero_le, true_and]
    omega
/-- Equivalence between ground-state `b`-ball juggling sequences of period `n` and permutations
`ω : Equiv.Perm (Fin n)` satisfying `i.val ≤ b + (ω i).val` via `i + t i = b + ω i`. -/
noncomputable def jugglingEquivRestrictedPerm (n b : ℕ) :
    {t : Fin n → ℕ // IsGroundStateJugglingSeq n b t} ≃
      {ω : Equiv.Perm (Fin n) // ∀ i : Fin n, i.val ≤ b + (ω i).val} where
  toFun := fun ⟨t, ht⟩ ↦
    let himg := (isGroundStateJugglingSeq_iff n b t).mp ht
    have hmem : ∀ i : Fin n, b ≤ i.val + t i ∧ i.val + t i - b < n := fun i ↦ by
      have := Finset.mem_Ico.mp (himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)); omega
    let f : Fin n → Fin n := fun i ↦ ⟨i.val + t i - b, (hmem i).2⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hcard : (Finset.univ.image (fun x : Fin n ↦ x.val + t x)).card =
          (Finset.univ : Finset (Fin n)).card := by
        rw [himg, Nat.card_Ico, add_tsub_cancel_left, Finset.card_fin]
      have hval : i.val + t i - b = j.val + t j - b := congrArg Fin.val hij
      have heq : i.val + t i = j.val + t j := by have := (hmem i).1; have := (hmem j).1; omega
      exact Finset.injOn_of_card_image_eq hcard (Finset.mem_univ i) (Finset.mem_univ j) heq
    ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun i ↦ by
      change i.val ≤ b + (i.val + t i - b); have := (hmem i).1; omega⟩
  invFun := fun ⟨ω, hω⟩ ↦
    ⟨fun i ↦ b + (ω i).val - i.val, by
      rw [isGroundStateJugglingSeq_iff]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ico]
      refine ⟨fun ⟨i, hi⟩ ↦ by have := hω i; have := (ω i).isLt; omega, fun ⟨hbx, hlt⟩ ↦ ?_⟩
      refine ⟨ω.symm ⟨x - b, by omega⟩, by
        have h := hω (ω.symm ⟨x - b, by omega⟩); simp only [Equiv.apply_symm_apply] at h ⊢; omega⟩⟩
  left_inv := fun ⟨t, ht⟩ ↦ by
    ext i; have himg := (isGroundStateJugglingSeq_iff n b t).mp ht
    have := (Finset.mem_Ico.mp (himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))).1
    change b + (i.val + t i - b) - i.val = t i; omega
  right_inv := fun ⟨ω, hω⟩ ↦ by
    ext i; change i.val + (b + (ω i).val - i.val) - b = (ω i).val; have := hω i; omega
/-- Permutation characterization of ground-state juggling sequences (`i + t i = b + ω i`). -/
theorem isGroundStateJugglingSeq_iff_exists_perm (n b : ℕ) (t : Fin n → ℕ) :
    IsGroundStateJugglingSeq n b t ↔
      ∃ ω : Equiv.Perm (Fin n), ∀ i : Fin n, i.val + t i = b + (ω i).val := by
  refine ⟨fun ht ↦ ⟨(jugglingEquivRestrictedPerm n b ⟨t, ht⟩).1, fun i ↦ ?_⟩, fun ⟨ω, hω⟩ ↦ ?_⟩
  · have himg := (isGroundStateJugglingSeq_iff n b t).mp ht
    have := (Finset.mem_Ico.mp (himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))).1
    change i.val + t i = b + (i.val + t i - b); omega
  · rw [isGroundStateJugglingSeq_iff]; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ico]
    refine ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, hω i]; have := (ω i).isLt; omega, fun ⟨hbx, hlt⟩ ↦ ?_⟩
    exact ⟨ω.symm ⟨x - b, by omega⟩, by rw [hω]; simp; omega⟩
/-- Finite-type instance on ground-state `b`-ball juggling sequences of period `n`. -/
noncomputable instance instFintypeGroundStateJugglingSeq (n b : ℕ) :
    Fintype {t : Fin n → ℕ // IsGroundStateJugglingSeq n b t} :=
  Fintype.ofEquiv _ (jugglingEquivRestrictedPerm n b).symm
/-- Binary $n \times n$ restriction matrix for ground-state `b`-ball juggling (`i ≤ b + j`). -/
def jugglingRestrictionMatrix (n b : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  restrictionMatrix fun i j ↦ i.val ≤ b + j.val
/-- The Chung--Graham juggling restriction matrix is `(qRestrictionMatrix n (b + 2))ᵀ`. -/
theorem jugglingRestrictionMatrix_eq_transpose (n b : ℕ) :
    jugglingRestrictionMatrix n b = (qRestrictionMatrix n (b + 2))ᵀ := by
  ext i j; simp only [jugglingRestrictionMatrix, restrictionMatrix_apply, Matrix.transpose_apply,
    qRestrictionMatrix_apply]; split_ifs <;> omega
/-- Permanent enumeration of period-`n` ground-state `b`-ball juggling sequences. -/
theorem card_groundStateJugglingSeq (n b : ℕ) :
    Fintype.card {t : Fin n → ℕ // IsGroundStateJugglingSeq n b t} =
      if b ≤ n then (b + 1) ^ (n - b) * b.factorial else n.factorial := by
  have hperm_card : Fintype.card {ω : Equiv.Perm (Fin n) // ∀ i : Fin n, i.val ≤ b + (ω i).val} =
      (jugglingRestrictionMatrix n b).permanent := by
    rw [Fintype.card_of_subtype (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ∀ i : Fin n, i.val ≤ b + (ω i).val) (fun _ ↦ by simp), jugglingRestrictionMatrix]
    convert card_perm_restriction_eq_permanent (fun i j : Fin n ↦ i.val ≤ b + j.val)
  rw [Fintype.card_congr (jugglingEquivRestrictedPerm n b), hperm_card,
    jugglingRestrictionMatrix_eq_transpose, Matrix.permanent_transpose,
    permanent_qRestrictionMatrix n (b + 2) (by omega)]
  split_ifs with hb2n hbn hbn
  · have hpow : (b + 1) ^ (n - b) = (b + 1) * (b + 1) ^ (n - b - 1) := by
      conv_lhs => rw [show n - b = (n - b - 1) + 1 by omega, pow_succ']
    rw [show b + 2 - 1 = b + 1 by omega, show n - (b + 2) + 1 = n - b - 1 by omega,
      Nat.factorial_succ, hpow]; ring
  · omega
  · rcases (show n = b ∨ n = b + 1 by omega) with rfl | rfl <;> simp [Nat.factorial_succ]
  · rfl
private def restrictedPermEquivAvoidsPopQ (n b : ℕ) :
    {ω : Equiv.Perm (Fin n) // ∀ i : Fin n, i.val ≤ b + (ω i).val} ≃
      {π : Equiv.Perm (Fin n) // π.AvoidsPOP (popQ (b + 2) (by omega))} where
  toFun := fun ⟨ω, hω⟩ ↦ ⟨ω.symm, (avoidsPOP_popQ_iff_perm _ _).mpr fun j ↦ by
    have h := hω (ω.symm j); rw [ω.apply_symm_apply] at h; omega⟩
  invFun := fun ⟨π, hπ⟩ ↦ ⟨π.symm, fun i ↦ by
    have h := (avoidsPOP_popQ_iff_perm (by omega) π).mp hπ (π.symm i)
    rw [π.apply_symm_apply] at h; omega⟩
  left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (Equiv.symm_symm ω)
  right_inv := fun ⟨π, _⟩ ↦ Subtype.ext (Equiv.symm_symm π)
/-- Explicit bijection $\theta$ from period-`n` `b`-ball ground-state juggling sequences to
`avoidsPOPOfSize n (popQ (b + 2) _)` sending `t` to the inverse of `i ↦ t i + i - b`. -/
noncomputable def jugglingEquivAvoidsPopQ (n b : ℕ) (hn : 1 ≤ n) :
    {t : Fin n → ℕ // IsGroundStateJugglingSeq n b t} ≃
      avoidsPOPOfSize n (popQ (b + 2) (by omega)) :=
  (jugglingEquivRestrictedPerm n b).trans <| (restrictedPermEquivAvoidsPopQ n b).trans
    (avoidsPOPOfSizeEquivPerm hn (popQ (b + 2) (by omega))).symm
/-- For every ground-state juggling sequence `t`, `t i + i.val - b < n`. -/
theorem landingShift_lt (n b : ℕ) (t : {t : Fin n → ℕ // IsGroundStateJugglingSeq n b t})
    (i : Fin n) : t.1 i + i.val - b < n := by
  have himg := (isGroundStateJugglingSeq_iff n b t.1).mp t.2
  have := Finset.mem_Ico.mp (himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)); omega
/-- Defining pointwise identity of $\theta$: `(θ t).perm ⟨t i + i - b, _⟩ = i` on `Fin n`. -/
@[simp, grind =] theorem perm_jugglingEquivAvoidsPopQ_landing (n b : ℕ) (hn : 1 ≤ n)
    (t : {t : Fin n → ℕ // IsGroundStateJugglingSeq n b t}) (i : Fin n) :
    (jugglingEquivAvoidsPopQ n b hn t).1.perm
        ⟨t.1 i + i.val - b, by
          rw [(mem_avoidsPOPOfSize.mp (jugglingEquivAvoidsPopQ n b hn t).2).1]
          exact landingShift_lt n b t i⟩ =
      i.cast (mem_avoidsPOPOfSize.mp (jugglingEquivAvoidsPopQ n b hn t).2).1.symm := by
  let ω := (jugglingEquivRestrictedPerm n b t).1
  have hπ : (jugglingEquivAvoidsPopQ n b hn t).1 = ofPerm hn ω.symm := by
    simp [jugglingEquivAvoidsPopQ, restrictedPermEquivAvoidsPopQ, ω]
  have hωi : ω i = ⟨t.1 i + i.val - b, landingShift_lt n b t i⟩ := by
    ext; change i.val + t.1 i - b = t.1 i + i.val - b; omega
  have hsz := (mem_avoidsPOPOfSize.mp (jugglingEquivAvoidsPopQ n b hn t).2).1
  have hval := (PatternPerm.ext_iff.mp hπ).2
    ⟨t.1 i + i.val - b, by rw [hsz]; exact landingShift_lt n b t i⟩
  ext; rw [hval]; change (ω.symm ⟨t.1 i + i.val - b, landingShift_lt n b t i⟩).val = i.val
  rw [← hωi, Equiv.symm_apply_apply]

/-! ### Subsection 3.3: Shrub Forests of $n$ Heaps and $Q_{k,j}$ -/

/-- Forbidden classical pattern basis `{231, 312, 321}` for shrub forests. -/
def shrubBasis : Finset PatternPerm := {perm231, perm312, perm321}
/-- The three size-3 permutations `{123, 132, 213}` avoiding `shrubBasis`. -/
def shrubTriples : Finset PatternPerm := {perm123, perm132, perm213}
/-- Heap-order condition on consecutive 3-element blocks `3i, 3i + 1, 3i + 2`. -/
def IsShrubHeapOrdered (π : PatternPerm) : Prop :=
  ∀ i : Fin π.size, (hi : 3 * i.val + 2 < π.size) →
    π.perm ⟨3 * i.val, by omega⟩ < π.perm ⟨3 * i.val + 1, by omega⟩ ∧
    π.perm ⟨3 * i.val, by omega⟩ < π.perm ⟨3 * i.val + 2, hi⟩
theorem isShrubHeapOrdered_def (π : PatternPerm) :
    IsShrubHeapOrdered π ↔ ∀ i : Fin π.size, (hi : 3 * i.val + 2 < π.size) →
      π.perm ⟨3 * i.val, by omega⟩ < π.perm ⟨3 * i.val + 1, by omega⟩ ∧
      π.perm ⟨3 * i.val, by omega⟩ < π.perm ⟨3 * i.val + 2, hi⟩ := by rfl
instance instDecidableIsShrubHeapOrdered (π : PatternPerm) : Decidable (IsShrubHeapOrdered π) :=
  decidable_of_iff _ (isShrubHeapOrdered_def π).symm
@[simp, grind =] theorem isShrubHeapOrdered_iff (π : PatternPerm) :
    IsShrubHeapOrdered π ↔ ∀ i : ℕ, (hi : 3 * i + 2 < π.size) →
      π.perm ⟨3 * i, by omega⟩ < π.perm ⟨3 * i + 1, by omega⟩ ∧
      π.perm ⟨3 * i, by omega⟩ < π.perm ⟨3 * i + 2, hi⟩ := by
  rw [isShrubHeapOrdered_def]; exact ⟨fun h i hi ↦ h ⟨i, by omega⟩ hi, fun h i hi ↦ h i.val hi⟩
/-- Finset $\mathcal{P}_{3n}$ of 2-ary shrub forests of `n` heaps avoiding `231`, `312`, `321`. -/
def shrubForests (n : ℕ) (_hn : 1 ≤ n) : Finset PatternPerm :=
  (avoidsFinsetOfSize (3 * n) shrubBasis).filter IsShrubHeapOrdered
theorem shrubForests_def (n : ℕ) (hn : 1 ≤ n) :
    shrubForests n hn = (avoidsFinsetOfSize (3 * n) shrubBasis).filter IsShrubHeapOrdered := by rfl
@[simp, grind =] theorem mem_shrubForests {n : ℕ} (hn : 1 ≤ n) {π : PatternPerm} :
    π ∈ shrubForests n hn ↔
      π.size = 3 * n ∧ π.AvoidsFinset shrubBasis ∧ IsShrubHeapOrdered π := by
  rw [shrubForests_def, Finset.mem_filter, mem_avoidsFinsetOfSize, and_assoc]
/-- Literal unamended shrub-forest set omitting heap `i = 0` (`1 ≤ i ≤ n - 1`). -/
def shrubForestsLiteralOmitZero (n : ℕ) (_hn : 1 ≤ n) : Finset PatternPerm :=
  (avoidsFinsetOfSize (3 * n) shrubBasis).filter fun π ↦
    ∀ i : Fin π.size, (hi : 3 * i.val + 2 < π.size) → 1 ≤ i.val →
      π.perm ⟨3 * i.val, by omega⟩ < π.perm ⟨3 * i.val + 1, by omega⟩ ∧
      π.perm ⟨3 * i.val, by omega⟩ < π.perm ⟨3 * i.val + 2, hi⟩
private lemma avoidsFinsetOfSize_three_shrubBasis :
    avoidsFinsetOfSize 3 shrubBasis = shrubTriples := by
  ext π; simp only [mem_avoidsFinsetOfSize, avoidsFinset_iff, shrubBasis, shrubTriples,
    Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨hsz, h1, h2, h3⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_of_size_eq_three hsz with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
      absurd le_rfl h1, absurd le_rfl h2, absurd le_rfl h3]
  · rcases h with rfl | rfl | rfl <;> exact ⟨rfl, by decide, by decide, by decide⟩
/-- Omitting heap `i = 0` at `n = 1` yields `{123, 132, 213}` of cardinality `3 ≠ 2`. -/
theorem erratum_shrubForests_omit_zero :
    shrubForestsLiteralOmitZero 1 (by omega) = {perm123, perm132, perm213} ∧
    (shrubForestsLiteralOmitZero 1 (by omega)).card = 3 ∧
    shrubForests 1 (by omega) = {perm123, perm132} ∧
    shrubForestsLiteralOmitZero 1 (by omega) ≠ shrubForests 1 (by omega) := by
  have h1 : shrubForestsLiteralOmitZero 1 (by omega) = {perm123, perm132, perm213} := by
    rw [shrubForestsLiteralOmitZero, Nat.mul_one, avoidsFinsetOfSize_three_shrubBasis]; decide
  have h2 : shrubForests 1 (by omega) = {perm123, perm132} := by
    rw [shrubForests_def, Nat.mul_one, avoidsFinsetOfSize_three_shrubBasis]; decide
  exact ⟨h1, by rw [h1]; decide, h2, by rw [h1, h2]; decide⟩
/-- Tail subpermutation `π_{[2, |π|]}` obtained by erasing position `0`. -/
def tailSubperm (π : PatternPerm) (h2 : 2 ≤ π.size) : PatternPerm :=
  π.subperm (Finset.univ.erase ⟨0, by omega⟩) ⟨⟨1, by omega⟩, by simp⟩
/-- Recursive step `1 ⊕ τ ⊕ π_{[2, |π|]}` building shrub forests of `n` heaps from `n - 1` heaps. -/
def shrubStep (τ π : PatternPerm) (h2 : 2 ≤ π.size) : PatternPerm :=
  perm1.directSum (τ.directSum (tailSubperm π h2))
/-- Recursive shrub-forest finset built by prepending `1 ⊕ τ` for `τ ∈ shrubTriples`. -/
def shrubRecursive (n : ℕ) (hn : 1 ≤ n) : Finset PatternPerm :=
  if hn1 : n = 1 then {perm123, perm132}
  else (shrubTriples ×ˢ (shrubForests (n - 1) (by omega)).attach).image fun q ↦
    shrubStep q.1 q.2.1 (by have := ((mem_shrubForests (by omega)).mp q.2.2).1; omega)
private lemma avoidsFinset_shrubBasis_directSum (α β : PatternPerm) :
    (α.directSum β).AvoidsFinset shrubBasis ↔
      α.AvoidsFinset shrubBasis ∧ β.AvoidsFinset shrubBasis := by
  refine avoidsFinset_directSum_iff (fun σ hσ r hr0 hrl ↦ ?_) α β
  simp only [shrubBasis, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl <;>
    rcases (show r = 1 ∨ r = 2 by change r < 3 at hrl; omega) with rfl | rfl
  exacts [⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩,
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩, ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩,
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩, ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩,
    ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩]
private lemma exists_directSum_of_cut_lt {π : PatternPerm} {k : ℕ} (hk0 : 0 < k)
    (hkn : k < π.size) (hlt : ∀ i j : Fin π.size, i.val < k → k ≤ j.val → π.perm i < π.perm j) :
    ∃ α β : PatternPerm, α.size = k ∧ β.size = π.size - k ∧ α.directSum β = π := by
  have hge : ∀ j : Fin π.size, k ≤ j.val → k ≤ (π.perm j).val := fun j hj ↦ by
    by_contra hlt_k
    have hsub : (Finset.Iio ⟨k, hkn⟩).map π.perm.toEmbedding ⊆ Finset.Iio (π.perm j) := fun y hy ↦
      let ⟨i, hi, heq⟩ := Finset.mem_map.mp hy
      heq ▸ Finset.mem_Iio.mpr (hlt i j (Fin.lt_def.mp (Finset.mem_Iio.mp hi)) hj)
    have hc := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio (π.perm j))
    rw [Finset.card_map, Fin.card_Iio] at hc; dsimp at hc; omega
  have hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k := fun i hi ↦ by
    by_contra hge_k; let B : Finset (Fin π.size) := insert i (Finset.Ici ⟨k, hkn⟩)
    have hsub : B.map π.perm.toEmbedding ⊆ Finset.Ici ⟨k, hkn⟩ := fun y hy ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      rw [Finset.mem_Ici, Fin.le_def, Equiv.toEmbedding_apply]; dsimp only
      rcases Finset.mem_insert.mp hz with rfl | hzk
      exacts [by omega, hge z (Fin.le_def.mp (Finset.mem_Ici.mp hzk))]
    have hc := (Finset.card_le_card hsub).trans_eq (Fin.card_Ici ⟨k, hkn⟩)
    rw [Finset.card_map, Finset.card_insert_of_notMem (by simp [Fin.le_def, hi]),
      Fin.card_Ici] at hc; dsimp at hc; omega
  let fL : Fin k → Fin k := fun i ↦ ⟨(π.perm ⟨i.val, by omega⟩).val, hcut _ i.isLt⟩
  have hfL : Function.Injective fL := fun i j hij ↦ Fin.ext <| by
    have hv : (fL i).val = (fL j).val := congrArg Fin.val hij; dsimp only [fL] at hv
    exact congrArg (Fin.val : Fin π.size → ℕ) (π.perm.injective (Fin.ext hv))
  let fR : Fin (π.size - k) → Fin (π.size - k) := fun i ↦
    ⟨(π.perm ⟨k + i.val, by omega⟩).val - k, by have := (π.perm ⟨k + i.val, by omega⟩).isLt; omega⟩
  have hfR : Function.Injective fR := fun i j hij ↦ Fin.ext <| by
    have h1 := hge ⟨k + i.val, by omega⟩ (show k ≤ k + i.val by omega)
    have h2 := hge ⟨k + j.val, by omega⟩ (show k ≤ k + j.val by omega)
    have hv : (fR i).val = (fR j).val := congrArg Fin.val hij; dsimp only [fR] at hv
    have hij' := π.perm.injective (Fin.ext (by omega :
      (π.perm ⟨k + i.val, by omega⟩).val = (π.perm ⟨k + j.val, by omega⟩).val))
    have := congrArg Fin.val hij'; dsimp at this; omega
  let α := ofPerm hk0 (Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hfL))
  let β := ofPerm (by omega) (Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR))
  refine ⟨α, β, size_ofPerm _ _, size_ofPerm _ _,
    eq_of_size_eq (by simp [α, β, size_directSum]; omega) fun x ↦ ?_⟩
  rw [val_perm_directSum]
  have hx_sz : x.val < π.size := by have := x.isLt; simp [α, β, size_directSum] at this; omega
  if hx : x.val < α.size then rw [dite_eq_left_of_eq_true (eq_true hx)]; rfl else
    rw [dite_eq_right_of_eq_false (eq_false hx)]
    have hx_ge : k ≤ x.val := by simp only [α, size_ofPerm] at hx; omega
    have hge_x := hge ⟨x.val, hx_sz⟩ hx_ge
    simp only [α, β, size_ofPerm]
    change k + (fR ⟨x.val - k, _⟩).val = (π.perm ⟨x.val, hx_sz⟩).val; dsimp only [fR]
    have hex : (⟨k + (x.val - k), by omega⟩ : Fin π.size) = ⟨x.val, hx_sz⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hex]; omega
private lemma tailSubperm_perm1_directSum (ρ : PatternPerm) :
    tailSubperm (perm1.directSum ρ) (by have := ρ.size_pos; simp [size_directSum]; omega) = ρ := by
  let f : PatternEmbedding ρ (perm1.directSum ρ) :=
    { toOrderEmbedding := Fin.natAddOrderEmb perm1.size,
      orderIso_values := fun i j ↦ by
        change (perm1.directSum ρ).perm (Fin.natAdd perm1.size i) <
          (perm1.directSum ρ).perm (Fin.natAdd perm1.size j) ↔ ρ.perm i < ρ.perm j
        rw [perm_directSum_natAdd, perm_directSum_natAdd]; exact Fin.natAdd_lt_natAdd_iff _ }
  have himg : f.img = Finset.univ.erase ⟨0, (perm1.directSum ρ).size_pos⟩ := by
    ext x; rw [PatternEmbedding.mem_img, Finset.mem_erase]; simp only [Finset.mem_univ, and_true]
    refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; exact Fin.ne_of_val_ne (by change 1 + i.val ≠ 0; omega),
      fun hx0 ↦ ?_⟩
    have hxlt : x.val < 1 + ρ.size := by simpa [size_directSum, size_perm1] using x.isLt
    have hxne : x.val ≠ 0 := Fin.val_ne_of_ne hx0
    exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by change 1 + (x.val - 1) = x.val; omega)⟩
  have hsub := subperm_img_eq f; dsimp only [tailSubperm]; simp only [himg] at hsub; exact hsub
private lemma perm1_directSum_tailSubperm {π : PatternPerm} (h2 : 2 ≤ π.size)
    (h0 : (π.perm ⟨0, by omega⟩).val = 0) : perm1.directSum (tailSubperm π h2) = π := by
  obtain ⟨α, ρ, hα_sz, _, hπ_eq⟩ := exists_directSum_of_cut_lt (π := π) (k := 1)
    (by omega) (by omega) fun i j hi hj ↦ by
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
      rw [hi0, Fin.lt_def, h0]
      exact Nat.pos_of_ne_zero fun h ↦ by
        have hjv : j.val = (⟨0, by omega⟩ : Fin π.size).val :=
          congrArg Fin.val (π.perm.injective (Fin.ext (h.trans h0.symm)))
        dsimp at hjv; omega
  rw [eq_perm1_of_size_eq_one hα_sz] at hπ_eq
  subst hπ_eq; exact congrArg (perm1.directSum ·) (tailSubperm_perm1_directSum ρ)
private lemma perm_zero_of_mem_shrubForests {m : ℕ} (hm : 1 ≤ m) {π : PatternPerm}
    (hπ : π ∈ shrubForests m hm) :
    (π.perm ⟨0, by have := (mem_shrubForests hm).mp hπ |>.1; omega⟩).val = 0 := by
  obtain ⟨hsz, hav, hheap⟩ := (mem_shrubForests hm).mp hπ; by_contra hne0
  let z0 : Fin π.size := ⟨3 * 0, by omega⟩; let z1 : Fin π.size := ⟨3 * 0 + 1, by omega⟩
  let z2 : Fin π.size := ⟨3 * 0 + 2, by omega⟩; let r : Fin π.size := π.perm.symm z0
  have hpr : π.perm r = z0 := π.perm.apply_symm_apply z0
  have hh0 := (isShrubHeapOrdered_iff π).mp hheap 0 (by omega)
  have hr0 : r ≠ z0 := fun h ↦ hne0 (congrArg Fin.val (h ▸ hpr))
  have hr1 : r ≠ z1 := fun h ↦ by
    have := Fin.lt_def.mp hh0.1; change (π.perm z0).val < (π.perm z1).val at this
    rw [← h, hpr] at this; exact Nat.not_lt_zero _ this
  have hr2 : r ≠ z2 := fun h ↦ by
    have := Fin.lt_def.mp hh0.2; change (π.perm z0).val < (π.perm z2).val at this
    rw [← h, hpr] at this; exact Nat.not_lt_zero _ this
  have h1r : z1 < r := Fin.lt_def.mpr (by
    have := Fin.val_ne_of_ne hr0; have := Fin.val_ne_of_ne hr1; have := Fin.val_ne_of_ne hr2
    dsimp [z0, z1, z2] at *; omega)
  exact (avoidsFinset_iff π shrubBasis).mp hav perm231 (by simp [shrubBasis])
    ((perm231_le_iff π).mpr ⟨z0, z1, r, Fin.lt_def.mpr (show (0 : ℕ) < 1 by decide), h1r,
      Fin.lt_def.mpr (by rw [hpr]; exact Nat.pos_of_ne_zero hne0), hh0.1⟩)
private lemma shrubStep_injective {m : ℕ} (hm : 1 ≤ m) {τ₁ τ₂ π₁ π₂ : PatternPerm}
    (hτ₁ : τ₁ ∈ shrubTriples) (hτ₂ : τ₂ ∈ shrubTriples)
    (hπ₁ : π₁ ∈ shrubForests m hm) (hπ₂ : π₂ ∈ shrubForests m hm)
    (h2₁ : 2 ≤ π₁.size) (h2₂ : 2 ≤ π₂.size)
    (heq : shrubStep τ₁ π₁ h2₁ = shrubStep τ₂ π₂ h2₂) : τ₁ = τ₂ ∧ π₁ = π₂ := by
  have hsz : ∀ {τ}, τ ∈ shrubTriples → τ.size = 3 := by
    rintro τ hτ; simp only [shrubTriples, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl | rfl <;> rfl
  obtain ⟨_, hrest⟩ := directSum_inj_of_size_eq rfl heq
  obtain ⟨hτ_eq, hρ_eq⟩ := directSum_inj_of_size_eq ((hsz hτ₁).trans (hsz hτ₂).symm) hrest
  exact ⟨hτ_eq, by rw [← perm1_directSum_tailSubperm h2₁ (perm_zero_of_mem_shrubForests hm hπ₁),
    ← perm1_directSum_tailSubperm h2₂ (perm_zero_of_mem_shrubForests hm hπ₂), hρ_eq]⟩
private lemma val_perm_directSum_lt {α β : PatternPerm} {x : ℕ} (hx1 : x < α.size)
    (hx2 : x < (α.directSum β).size) :
    ((α.directSum β).perm ⟨x, hx2⟩).val = (α.perm ⟨x, hx1⟩).val := by
  rw [val_perm_directSum, dite_eq_left_of_eq_true (eq_true hx1)]
private lemma val_perm_directSum_ge {α β : PatternPerm} {x : ℕ} (hx1 : α.size ≤ x)
    (hx2 : x < (α.directSum β).size) :
    ((α.directSum β).perm ⟨x, hx2⟩).val =
      α.size + (β.perm ⟨x - α.size, by rw [size_directSum] at hx2; omega⟩).val := by
  rw [val_perm_directSum, dite_eq_right_of_eq_false (eq_false (by dsimp; omega))]
private lemma heap0_perm1_directSum (β : PatternPerm) (h2 : 3 * 0 + 2 < (perm1.directSum β).size) :
    (perm1.directSum β).perm ⟨3 * 0, by omega⟩ < (perm1.directSum β).perm ⟨3 * 0 + 1, by omega⟩ ∧
      (perm1.directSum β).perm ⟨3 * 0, by omega⟩ < (perm1.directSum β).perm ⟨3 * 0 + 2, h2⟩ := by
  have h0 : ((perm1.directSum β).perm ⟨3 * 0, by omega⟩).val = 0 := by
    rw [val_perm_directSum_lt (by simp [size_perm1])]
    exact Nat.lt_one_iff.mp (by simpa only [size_perm1] using
      (perm1.perm ⟨3 * 0, by simp [size_perm1]⟩).isLt)
  have h1 := val_perm_directSum_ge (α := perm1) (β := β) (x := 1) (by simp [size_perm1]) (by omega)
  have h2' := val_perm_directSum_ge (α := perm1) (β := β) (x := 2) (by simp [size_perm1]) h2
  simp only [Fin.lt_def, h0, Nat.mul_zero, zero_add, h1, h2', size_perm1]; omega
private lemma val_perm_shrub_shift {τ ρ : PatternPerm} (hτ : τ.size = 3) {z : ℕ} (hz1 : 1 ≤ z)
    (hz2 : z < (perm1.directSum ρ).size) :
    ((perm1.directSum (τ.directSum ρ)).perm
        ⟨z + 3, by simp only [size_directSum, size_perm1, hτ] at hz2 ⊢; omega⟩).val =
      3 + ((perm1.directSum ρ).perm ⟨z, hz2⟩).val := by
  rw [val_perm_directSum_ge (by simp only [size_perm1]; omega),
    val_perm_directSum_ge (by simp only [size_perm1, hτ]; omega),
    val_perm_directSum_ge (by simp only [size_perm1]; omega)]
  let idx : Fin ρ.size := ⟨z - 1, by simp only [size_directSum, size_perm1] at hz2; omega⟩
  rw [show (⟨z + 3 - perm1.size - τ.size,
      by simp only [size_directSum, size_perm1, hτ] at hz2 ⊢; omega⟩ : Fin ρ.size) = idx from
    Fin.ext (by simp only [idx, size_perm1, hτ]; omega),
    show (⟨z - perm1.size, by simp only [size_directSum, size_perm1] at hz2 ⊢; omega⟩ :
      Fin ρ.size) = idx from Fin.ext (by simp only [idx, size_perm1])]
  simp only [size_perm1, hτ]; omega
private lemma heap_succ_succ_perm1_directSum {τ ρ : PatternPerm} (hτ : τ.size = 3) (j : ℕ)
    (hj : 3 * (j + 1) + 2 < (perm1.directSum ρ).size)
    (hj' : 3 * (j + 2) + 2 < (perm1.directSum (τ.directSum ρ)).size) :
    ((perm1.directSum (τ.directSum ρ)).perm ⟨3 * (j + 2), by omega⟩ <
        (perm1.directSum (τ.directSum ρ)).perm ⟨3 * (j + 2) + 1, by omega⟩ ∧
      (perm1.directSum (τ.directSum ρ)).perm ⟨3 * (j + 2), by omega⟩ <
        (perm1.directSum (τ.directSum ρ)).perm ⟨3 * (j + 2) + 2, hj'⟩) ↔
    ((perm1.directSum ρ).perm ⟨3 * (j + 1), by omega⟩ <
        (perm1.directSum ρ).perm ⟨3 * (j + 1) + 1, by omega⟩ ∧
      (perm1.directSum ρ).perm ⟨3 * (j + 1), by omega⟩ <
        (perm1.directSum ρ).perm ⟨3 * (j + 1) + 2, hj⟩) := by
  let N := (perm1.directSum (τ.directSum ρ)).size
  have s0 := val_perm_shrub_shift hτ (ρ := ρ) (z := 3 * (j + 1)) (by omega) (by omega)
  have s1 := val_perm_shrub_shift hτ (ρ := ρ) (z := 3 * (j + 1) + 1) (by omega) (by omega)
  have s2 := val_perm_shrub_shift hτ (ρ := ρ) (z := 3 * (j + 1) + 2) (by omega) hj
  have e0 : (⟨3 * (j + 2), by omega⟩ : Fin N) = ⟨3 * (j + 1) + 3, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have e1 : (⟨3 * (j + 2) + 1, by omega⟩ : Fin N) = ⟨3 * (j + 1) + 1 + 3, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have e2 : (⟨3 * (j + 2) + 2, hj'⟩ : Fin N) = ⟨3 * (j + 1) + 2 + 3, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simp only [Fin.lt_def]; rw [e0, s0, e1, s1, e2, s2]; omega
private lemma shrubStep_mem_shrubForests {m : ℕ} (hm : 1 ≤ m) {τ π : PatternPerm}
    (hτ : τ ∈ shrubTriples) (hπ : π ∈ shrubForests m hm) (h2 : 2 ≤ π.size) :
    shrubStep τ π h2 ∈ shrubForests (m + 1) (by omega) := by
  obtain ⟨_, hπ_av, _⟩ := (mem_shrubForests hm).mp hπ
  have hτ_sz : τ.size = 3 := by
    simp only [shrubTriples, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl | rfl <;> rfl
  have hτ_av : τ.AvoidsFinset shrubBasis :=
    (mem_avoidsFinsetOfSize.mp (avoidsFinsetOfSize_three_shrubBasis ▸ hτ)).2
  let ρ := tailSubperm π h2
  have hpr_mem : perm1.directSum ρ ∈ shrubForests m hm := by
    rwa [perm1_directSum_tailSubperm h2 (perm_zero_of_mem_shrubForests hm hπ)]
  obtain ⟨hpr_sz, _, hpr_heap⟩ := (mem_shrubForests hm).mp hpr_mem
  have hsz_step : (shrubStep τ π h2).size = 3 * (m + 1) := by
    change (perm1.directSum (τ.directSum ρ)).size = _
    simp only [size_directSum, size_perm1, hτ_sz] at hpr_sz ⊢; omega
  rw [mem_shrubForests]
  refine ⟨hsz_step, ?_, (isShrubHeapOrdered_iff _).mpr fun i hi ↦ ?_⟩
  · rw [shrubStep, avoidsFinset_shrubBasis_directSum, avoidsFinset_shrubBasis_directSum]
    exact ⟨by decide, hτ_av, hπ_av.anti_left (subperm_le _ _ _)⟩
  · have hi_raw := hi; rw [hsz_step] at hi; rcases i with _ | _ | j
    · exact heap0_perm1_directSum (τ.directSum ρ) hi_raw
    · dsimp only [shrubStep]
      have h3m : 3 * 1 + 2 < (perm1.directSum (τ.directSum ρ)).size := by
        rw [← show (shrubStep τ π h2).size = (perm1.directSum (τ.directSum ρ)).size from rfl,
          hsz_step]; omega
      have v3 : ((perm1.directSum (τ.directSum ρ)).perm ⟨3 * 1, by omega⟩).val < 4 := by
        rw [val_perm_directSum_ge (by simp [size_perm1]),
          val_perm_directSum_lt (by simp [size_perm1, hτ_sz])]
        have := (τ.perm ⟨3 * 1 - perm1.size, by simp [size_perm1, hτ_sz]⟩).isLt
        simp only [size_perm1, hτ_sz] at this ⊢; omega
      have v4 := val_perm_shrub_shift hτ_sz (ρ := ρ) (z := 1) (by omega) (by omega)
      have v5 := val_perm_shrub_shift hτ_sz (ρ := ρ) (z := 2) (by omega) (by omega)
      have p1 := val_perm_directSum_ge (α := perm1) (β := ρ) (x := 1)
        (by simp [size_perm1]) (by omega)
      have p2 := val_perm_directSum_ge (α := perm1) (β := ρ) (x := 2)
        (by simp [size_perm1]) (by omega)
      change ((perm1.directSum (τ.directSum ρ)).perm ⟨3 * 1, by omega⟩).val <
          ((perm1.directSum (τ.directSum ρ)).perm ⟨1 + 3, by omega⟩).val ∧
        ((perm1.directSum (τ.directSum ρ)).perm ⟨3 * 1, by omega⟩).val <
          ((perm1.directSum (τ.directSum ρ)).perm ⟨2 + 3, by omega⟩).val
      rw [v4, v5, p1, p2]; simp only [size_perm1]; omega
    · exact (heap_succ_succ_perm1_directSum hτ_sz j (by rw [hpr_sz]; omega) hi_raw).mpr
        ((isShrubHeapOrdered_iff _).mp hpr_heap (j + 1) (by rw [hpr_sz]; omega))
/-- Recursive characterization of 2-ary shrub forests: `shrubRecursive n hn = shrubForests n hn`
for all `1 ≤ n`. -/
theorem shrubRecursive_eq_shrubForests (n : ℕ) (hn : 1 ≤ n) :
    shrubRecursive n hn = shrubForests n hn := by
  by_cases hn1 : n = 1
  · subst hn1; simp only [shrubRecursive, ↓reduceDIte]
    exact erratum_shrubForests_omit_zero.2.2.1.symm
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    refine Finset.Subset.antisymm (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
    · simp only [shrubRecursive, hn1, ↓reduceDIte, Finset.mem_image, Finset.mem_product,
        Finset.mem_attach, and_true] at hσ
      rcases hσ with ⟨⟨τ, π, hπ⟩, hτ, rfl⟩
      exact shrubStep_mem_shrubForests hm hτ hπ (by have := ((mem_shrubForests hm).mp hπ).1; omega)
    · obtain ⟨hsz, hav, hheap⟩ := (mem_shrubForests hn).mp hσ
      have h0 : (σ.perm ⟨0, by omega⟩).val = 0 := perm_zero_of_mem_shrubForests hn hσ
      have hav231 := (avoidsFinset_iff σ shrubBasis).mp hav perm231 (by simp [shrubBasis])
      have hav312 := (avoidsFinset_iff σ shrubBasis).mp hav perm312 (by simp [shrubBasis])
      have h3_lt : ∀ r : Fin σ.size, 4 ≤ r.val → σ.perm ⟨3, by omega⟩ < σ.perm r := fun r hr4 ↦ by
        have hh1 := (isShrubHeapOrdered_iff σ).mp hheap 1 (by omega)
        if hr6 : r.val < 6 then
          rcases (show r.val = 4 ∨ r.val = 5 by omega) with hr | hr
          · rw [show r = ⟨3 * 1 + 1, by omega⟩ from Fin.ext hr]; exact hh1.1
          · rw [show r = ⟨3 * 1 + 2, by omega⟩ from Fin.ext hr]; exact hh1.2
        else
          by_contra hge
          have hlt : σ.perm r < σ.perm ⟨3, by omega⟩ := lt_of_le_of_ne (le_of_not_gt hge) fun h ↦
            by have := congrArg Fin.val (σ.perm.injective h); dsimp at this; omega
          exact hav231 ((perm231_le_iff σ).mpr ⟨⟨3, by omega⟩, ⟨4, by omega⟩, r,
            Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega), hlt, hh1.1⟩)
      have ha_lt : ∀ a r : Fin σ.size, a.val < 4 → 4 ≤ r.val → σ.perm a < σ.perm r :=
          fun a r ha4 hr4 ↦ by
        rcases (show a.val = 0 ∨ (1 ≤ a.val ∧ a.val ≤ 2) ∨ a.val = 3 by omega) with
          ha0 | ⟨ha1, ha2⟩ | ha3
        · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, Fin.lt_def, h0]
          exact Nat.pos_of_ne_zero fun h ↦ by
            have hrv := congrArg Fin.val (σ.perm.injective (Fin.ext (h.trans h0.symm)))
            simp only at hrv; omega
        · by_contra hge
          have hlt_ra : σ.perm r < σ.perm a := lt_of_le_of_ne (le_of_not_gt hge) fun h ↦ by
            have := congrArg Fin.val (σ.perm.injective h); omega
          rcases lt_trichotomy (σ.perm a) (σ.perm ⟨3, by omega⟩) with ha3 | ha3 | h3a
          · exact hav231 ((perm231_le_iff σ).mpr ⟨a, ⟨3, by omega⟩, r,
              Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega), hlt_ra, ha3⟩)
          · have := congrArg Fin.val (σ.perm.injective ha3); dsimp at this; omega
          · exact hav312 ((perm312_le_iff σ).mpr ⟨a, ⟨3, by omega⟩, r,
              Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega),
              h3_lt r hr4, hlt_ra⟩)
        · rw [show a = ⟨3, by omega⟩ from Fin.ext ha3]; exact h3_lt r hr4
      obtain ⟨α, ρ, hα_sz, hρ_sz, hσ_eq⟩ :=
        exists_directSum_of_cut_lt (π := σ) (k := 4) (by omega) (by omega) ha_lt
      have hα0 : (α.perm ⟨0, by omega⟩).val = 0 := by
        have hv := (PatternPerm.ext_iff.mp hσ_eq).2 ⟨0, by simp only [size_directSum, hα_sz]; omega⟩
        simp only [Fin.cast_mk] at hv
        rw [val_perm_directSum_lt (by omega)] at hv; exact hv.trans h0
      let τ : PatternPerm := tailSubperm α (by omega)
      have hα_eq : perm1.directSum τ = α := perm1_directSum_tailSubperm (by omega) hα0
      have hτ3 : τ.size = 3 := by
        have := congrArg size hα_eq; simp only [size_directSum, size_perm1, hα_sz] at this; omega
      have hσ_decomp : perm1.directSum (τ.directSum ρ) = σ := by
        rw [← directSum_assoc, hα_eq, hσ_eq]
      have hτ_av : τ.AvoidsFinset shrubBasis :=
        hav.anti_left ((le_directSum_left τ ρ).trans (hσ_decomp ▸ le_directSum_right perm1 _))
      have hρ_av : ρ.AvoidsFinset shrubBasis :=
        hav.anti_left ((le_directSum_right τ ρ).trans (hσ_decomp ▸ le_directSum_right perm1 _))
      have hτ_mem : τ ∈ shrubTriples :=
        avoidsFinsetOfSize_three_shrubBasis ▸ mem_avoidsFinsetOfSize.mpr ⟨hτ3, hτ_av⟩
      let π : PatternPerm := perm1.directSum ρ
      have hπ_sz : π.size = 3 * m := by simp only [π, size_directSum, size_perm1]; omega
      have hπ_mem : π ∈ shrubForests m hm := by
        rw [mem_shrubForests]
        refine ⟨hπ_sz, (avoidsFinset_shrubBasis_directSum perm1 ρ).mpr ⟨by decide, hρ_av⟩,
          (isShrubHeapOrdered_iff π).mpr fun j hj ↦ ?_⟩
        rcases j with _ | j'
        · exact heap0_perm1_directSum ρ hj
        · have hdecomp_mem : perm1.directSum (τ.directSum ρ) ∈ shrubForests (m + 1) hn := by
            rwa [hσ_decomp]
          exact (heap_succ_succ_perm1_directSum hτ3 j' hj
            (by rw [congrArg size hσ_decomp, hsz]; omega)).mp
            ((isShrubHeapOrdered_iff _).mp ((mem_shrubForests hn).mp hdecomp_mem).2.2 (j' + 2)
              (by rw [congrArg size hσ_decomp, hsz]; omega))
      simp only [shrubRecursive, hn1, ↓reduceDIte, Finset.mem_image, Finset.mem_product,
        Finset.mem_attach, and_true]
      refine ⟨(τ, ⟨π, hπ_mem⟩), hτ_mem, ?_⟩
      dsimp only [shrubStep, π]; rw [tailSubperm_perm1_directSum, hσ_decomp]
/-- Exact enumeration of 2-ary shrub forests of `n` heaps: `|𝒫_{3n}| = 2 * 3 ^ (n - 1)`. -/
theorem card_shrubForests (n : ℕ) (hn : 1 ≤ n) :
    (shrubForests n hn).card = 2 * 3 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rw [erratum_shrubForests_omit_zero.2.2.1]; decide
    · have hm : 1 ≤ m + 1 := by omega
      rw [← shrubRecursive_eq_shrubForests (m + 2) hn]
      simp only [shrubRecursive, show m + 2 ≠ 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_product, Finset.card_attach]
        change shrubTriples.card * (shrubForests (m + 1) hm).card = 2 * 3 ^ (m + 1)
        rw [ih hm, show shrubTriples.card = 3 by decide, Nat.add_sub_cancel, pow_succ]; ring
      · intro q₁ hq₁ q₂ hq₂ heq
        obtain ⟨hτ_eq, hπ_eq⟩ := shrubStep_injective hm (Finset.mem_product.mp hq₁).1
          (Finset.mem_product.mp hq₂).1 q₁.2.2 q₂.2.2 _ _ heq
        exact Prod.ext hτ_eq (Subtype.ext hπ_eq)
/-- Subpermutation obtained by erasing the position of the maximum value `|π| - 1` from `π`. -/
def eraseMaxPatternPerm (π : PatternPerm) (h2 : 2 ≤ π.size) : PatternPerm :=
  let p : Fin π.size := π.perm.symm ⟨π.size - 1, by omega⟩
  have hne : (Finset.univ.erase p).Nonempty := if hp0 : p = ⟨0, by omega⟩ then
      ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [hp0], Finset.mem_univ _⟩⟩
    else ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨Ne.symm hp0, Finset.mem_univ _⟩⟩
  π.subperm (Finset.univ.erase p) hne
private lemma eraseMaxPatternPerm_ofPerm {m : ℕ} (hm : 1 ≤ m) (ω : Equiv.Perm (Fin (m + 1))) :
    eraseMaxPatternPerm (ofPerm (by omega) ω) (by simp; omega) = ofPerm hm (eraseMaxPerm ω) := by
  let π₀ := ofPerm (by omega : 0 < m + 1) ω
  let p : Fin π₀.size := π₀.perm.symm ⟨π₀.size - 1, by simp [π₀]⟩
  let p' : Fin (m + 1) := ω.symm (Fin.last m)
  let f : PatternEmbedding (ofPerm hm (eraseMaxPerm ω)) π₀ :=
    { toOrderEmbedding := p'.succAboveOrderEmb,
      orderIso_values := fun i j ↦ by
        let i' : Fin m := i; let j' : Fin m := j
        change ω (p'.succAbove i') < ω (p'.succAbove j') ↔ eraseMaxPerm ω i' < eraseMaxPerm ω j'
        rw [← castSucc_eraseMaxPerm_apply, ← castSucc_eraseMaxPerm_apply]
        exact Fin.castSucc_lt_castSucc_iff }
  have himg : f.img = Finset.univ.erase p := by
    ext x; rw [PatternEmbedding.mem_img, Finset.mem_erase]; simp only [Finset.mem_univ, and_true]
    let x' : Fin (m + 1) := x
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ p'.succAbove_ne i,
      fun hx ↦ ⟨predIdx p' x' hx, succAbove_predIdx p' x' hx⟩⟩
  have hsub := subperm_img_eq f
  dsimp only [eraseMaxPatternPerm]; simp only [himg] at hsub; exact hsub
/-- Maximum-position avoidance characterization for `popQkj` on `PatternPerm` (`2 ≤ n`, `k ≤ n`). -/
theorem avoidsPOP_popQkj_iff_max_pos {n k : ℕ} (hn2 : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (j : Fin k) (π : PatternPerm) (hsz : π.size = n) :
    π.AvoidsPOP (popQkj k hk j) ↔
      ((π.perm.symm ⟨π.size - 1, by omega⟩).val < j.val ∨
          n - (k - 1 - j.val) ≤ (π.perm.symm ⟨π.size - 1, by omega⟩).val) ∧
        (eraseMaxPatternPerm π (by omega)).AvoidsPOP (popQkj k hk j) := by
  cases π with
  | mk s hs ω =>
    dsimp at hsz; subst hsz; obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    change (ofPerm hs ω).AvoidsPOP (popQkj k hk j) ↔
      ((ω.symm (Fin.last m)).val < j.val ∨ (m + 1) - (k - 1 - j.val) ≤ (ω.symm (Fin.last m)).val) ∧
        (eraseMaxPatternPerm (ofPerm hs ω) (by simp; omega)).AvoidsPOP (popQkj k hk j)
    rw [eraseMaxPatternPerm_ofPerm hm ω, avoidsPOP_iff_perm, avoidsPOP_iff_perm]
    change ω.AvoidsPOP (popQkj k hk j) ↔
      ((ω.symm (Fin.last m)).val < j.val ∨ (m + 1) - (k - 1 - j.val) ≤ (ω.symm (Fin.last m)).val) ∧
        (eraseMaxPerm ω).AvoidsPOP (popQkj k hk j)
    rw [avoidsPOP_popQkj_eraseMaxPerm_iff]
    have := j.isLt; exact and_congr_left fun _ ↦ or_congr_right (by omega)
/-- Explicit recursive map $\theta : Av_n(Q_4) \to \mathcal{P}_{3n-3}$ (`12 ↦ 123`, `21 ↦ 132`,
and branching on whether the maximum `n - 1` sits at `n - 1`, `n - 2`, or `n - 3`). -/
def avoidsPopQ4ToShrub :
    (n : ℕ) → (hn : 2 ≤ n) →
      avoidsPOPOfSize n (popQ 4 (by omega)) → shrubForests (n - 1) (by omega)
  | 0, hn, _ => absurd hn (by omega)
  | 1, hn, _ => absurd hn (by omega)
  | 2, _, π =>
    if π.1 = perm12 then ⟨perm123, by rw [erratum_shrubForests_omit_zero.2.2.1]; simp⟩
    else ⟨perm132, by rw [erratum_shrubForests_omit_zero.2.2.1]; simp⟩
  | m + 3, _, π =>
    have hsz : π.1.size = m + 3 := (mem_avoidsPOPOfSize.mp π.2).1
    have hav : π.1.AvoidsPOP (popQ 4 (by omega)) := (mem_avoidsPOPOfSize.mp π.2).2
    let p := π.1.perm.symm ⟨π.1.size - 1, by omega⟩
    let π' := eraseMaxPatternPerm π.1 (by omega)
    have hπ'_mem : π' ∈ avoidsPOPOfSize (m + 2) (popQ 4 (by omega)) := mem_avoidsPOPOfSize.mpr
      ⟨by simp only [π', eraseMaxPatternPerm, size_subperm, Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_fin, hsz]; omega,
        hav.anti_left (by dsimp only [π', eraseMaxPatternPerm]; exact subperm_le _ _ _)⟩
    let recVal := avoidsPopQ4ToShrub (m + 2) (by omega) ⟨π', hπ'_mem⟩
    let τ := if p.val = m + 2 then perm132 else if p.val = m + 1 then perm123 else perm213
    have hτ_mem : τ ∈ shrubTriples := by dsimp only [τ]; split_ifs <;> simp [shrubTriples]
    have hrec_sz : 2 ≤ recVal.1.size := by
      have := ((mem_shrubForests (by omega)).mp recVal.2).1; omega
    ⟨shrubStep τ recVal.1 hrec_sz,
      shrubStep_mem_shrubForests (m := m + 1) (by omega) hτ_mem recVal.2 hrec_sz⟩
private lemma avoidsPopQ4ToShrub_injective (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (avoidsPopQ4ToShrub n hn) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | _ | d
    · omega
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hset : avoidsPOPOfSize 2 (popQ 4 (by omega)) = {perm12, perm21} := by
        rw [avoidsPOPOfSize_eq_permsOfSize_of_lt (by rw [size_popQ]; omega), permsOfSize_two_eq]
      rw [hset] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> try rfl
      all_goals
        have hv := congrArg Subtype.val hab
        simp only [avoidsPopQ4ToShrub, apply_ite Subtype.val] at hv
        exact absurd hv (by decide)
    · intro a b hab
      have hsa_sz : a.1.size = d + 3 := (mem_avoidsPOPOfSize.mp a.2).1
      have hsb_sz : b.1.size = d + 3 := (mem_avoidsPOPOfSize.mp b.2).1
      have heq := congrArg Subtype.val hab; dsimp only [avoidsPopQ4ToShrub] at heq
      have hτm : ∀ x : avoidsPOPOfSize (d + 3) (popQ 4 (by omega)),
          (let p := x.1.perm.symm ⟨x.1.size - 1, by have := (mem_avoidsPOPOfSize.mp x.2).1; omega⟩
            if p.val = d + 2 then perm132 else if p.val = d + 1 then perm123 else perm213) ∈
            shrubTriples := fun _ ↦ by dsimp; split_ifs <;> simp [shrubTriples]
      obtain ⟨hτ_eq, hrec_eq⟩ := shrubStep_injective (m := d + 1) (by omega) (hτm a) (hτm b)
        (avoidsPopQ4ToShrub (d + 2) (by omega) _).2
        (avoidsPopQ4ToShrub (d + 2) (by omega) _).2 _ _ heq
      have herase_eq : eraseMaxPatternPerm a.1 (by omega) = eraseMaxPatternPerm b.1 (by omega) :=
        congrArg Subtype.val (ih (by omega) (Subtype.ext hrec_eq))
      have hp_ge : ∀ x : avoidsPOPOfSize (d + 3) (popQ 4 (by omega)),
          d ≤ (x.1.perm.symm ⟨x.1.size - 1,
            by have := (mem_avoidsPOPOfSize.mp x.2).1; omega⟩).val := fun x ↦ by
        have hx_sz := (mem_avoidsPOPOfSize.mp x.2).1
        have hx_av := (avoidsPOP_popQ_iff 4 (by omega) x.1).mp (mem_avoidsPOPOfSize.mp x.2).2
          (x.1.perm.symm ⟨x.1.size - 1, by omega⟩)
        rw [x.1.perm.apply_symm_apply] at hx_av; dsimp at hx_av; omega
      have hp_val_eq : (a.1.perm.symm ⟨a.1.size - 1, by omega⟩).val =
          (b.1.perm.symm ⟨b.1.size - 1, by omega⟩).val := by
        have := hp_ge a; have := hp_ge b
        have := (a.1.perm.symm ⟨a.1.size - 1, by omega⟩).isLt
        have := (b.1.perm.symm ⟨b.1.size - 1, by omega⟩).isLt
        dsimp at hτ_eq; split_ifs at hτ_eq <;> first | omega | (exfalso; revert hτ_eq; decide)
      rcases a with ⟨⟨sa, hsa, ωa⟩, ha_mem⟩; rcases b with ⟨⟨sb, hsb, ωb⟩, hb_mem⟩
      dsimp at hsa_sz hsb_sz; subst hsa_sz; subst hsb_sz
      refine Subtype.ext (congrArg (ofPerm hsa) ((maxPosDecomposeEquiv (d + 2)).injective ?_))
      refine Prod.ext (Fin.ext hp_val_eq) (ofPerm_injective (by omega) ?_)
      exact (eraseMaxPatternPerm_ofPerm (m := d + 2) (by omega) ωa).symm.trans
        (herase_eq.trans (eraseMaxPatternPerm_ofPerm (m := d + 2) (by omega) ωb))
/-- Explicit recursive equivalence $\theta : Av_n(Q_4) \simeq \mathcal{P}_{3n-3}$ for `2 ≤ n`. -/
noncomputable def avoidsPopQ4EquivShrub (n : ℕ) (hn : 2 ≤ n) :
    avoidsPOPOfSize n (popQ 4 (by omega)) ≃ shrubForests (n - 1) (by omega) :=
  Equiv.ofBijective (avoidsPopQ4ToShrub n hn) <|
    (Fintype.bijective_iff_injective_and_card (avoidsPopQ4ToShrub n hn)).mpr
      ⟨avoidsPopQ4ToShrub_injective n hn, by
        rw [Fintype.card_coe, Fintype.card_coe, card_avoidsPOPOfSize_popQ (by omega) (by omega),
          card_shrubForests (n - 1) (by omega), show n - 1 - 1 = n - 2 by omega]
        split_ifs with h4n
        · change 6 * 3 ^ (n - 4 + 1) = 2 * 3 ^ (n - 2)
          rw [show n - 2 = (n - 4 + 1) + 1 by omega, pow_succ']; ring
        · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> decide⟩
@[simp, grind =] theorem avoidsPopQ4EquivShrub_apply (n : ℕ) (hn : 2 ≤ n)
    (π : avoidsPOPOfSize n (popQ 4 (by omega))) :
    avoidsPopQ4EquivShrub n hn π = avoidsPopQ4ToShrub n hn π := by rfl
private def shiftMaxPosEquiv {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1) (j : Fin k) :
    {p : Fin (m + 1) // p.val < j.val ∨ m + 2 + j.val ≤ p.val + k} ≃
      {q : Fin (m + 1) // q.val < (⟨0, hk⟩ : Fin k).val ∨
        m + 2 + (⟨0, hk⟩ : Fin k).val ≤ q.val + k} where
  toFun := fun ⟨p, hp⟩ ↦
    if hlt : p.val < j.val then
      ⟨⟨m + 2 - k + p.val, by have := j.isLt; omega⟩, Or.inr (by dsimp; omega)⟩
    else ⟨p, Or.inr (by have := j.isLt; dsimp; omega)⟩
  invFun := fun ⟨q, hq⟩ ↦
    if hlt : q.val < m + 2 - k + j.val then
      ⟨⟨q.val - (m + 2 - k), by have := j.isLt; omega⟩, Or.inl (by dsimp at hq ⊢; omega)⟩
    else ⟨q, Or.inr (by omega)⟩
  left_inv := fun ⟨p, _⟩ ↦ by
    have := j.isLt; ext
    if hp1 : p.val < j.val then simp [hp1, show m + 2 - k + p.val < m + 2 - k + j.val by omega]
    else simp [hp1, show ¬ p.val < m + 2 - k + j.val by omega]
  right_inv := fun ⟨q, hq⟩ ↦ by
    have := j.isLt; have : m + 2 ≤ q.val + k := by dsimp at hq; omega
    ext; if hq1 : q.val < m + 2 - k + j.val then
      simp [hq1, show q.val - (m + 2 - k) < j.val by omega]; omega
    else simp [hq1, show ¬ q.val < j.val by omega]

private def maxPosAvoidsPopQkjEquiv (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    {ω : Equiv.Perm (Fin (m + 1)) // ω.AvoidsPOP (popQkj k hk j)} ≃
      {p : Fin (m + 1) // p.val < j.val ∨ m + 2 + j.val ≤ p.val + k} ×
        {τ : Equiv.Perm (Fin m) // τ.AvoidsPOP (popQkj k hk j)} where
  toFun := fun ⟨ω, hω⟩ ↦
    let h := (avoidsPOP_popQkj_eraseMaxPerm_iff hk j ω).mp hω
    (⟨ω.symm (Fin.last m), h.1⟩, ⟨eraseMaxPerm ω, h.2⟩)
  invFun := fun ⟨p, τ⟩ ↦
    ⟨insertMaxPerm p.1 τ.1, by
      have hs := (maxPosDecomposeEquiv m).apply_symm_apply (p.1, τ.1)
      have hp' : (insertMaxPerm p.1 τ.1).symm (Fin.last m) = p.1 := congrArg Prod.fst hs
      have hτ' : eraseMaxPerm (insertMaxPerm p.1 τ.1) = τ.1 := congrArg Prod.snd hs
      rw [avoidsPOP_popQkj_eraseMaxPerm_iff, hp', hτ']; exact ⟨p.2, τ.2⟩⟩
  left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext ((maxPosDecomposeEquiv m).left_inv ω)
  right_inv := fun ⟨p, τ⟩ ↦ let hs := (maxPosDecomposeEquiv m).apply_symm_apply (p.1, τ.1);
    Prod.ext (Subtype.ext (congrArg Prod.fst hs)) (Subtype.ext (congrArg Prod.snd hs))

private lemma not_avoidsPOP_popQkj_of_eq_one {m k : ℕ} (hk : 1 ≤ k) (hk1 : k = 1) (j : Fin k)
    (ω : Equiv.Perm (Fin (m + 1))) : ¬ ω.AvoidsPOP (popQkj k hk j) := by
  subst hk1; intro hω
  rw [show j = ⟨0, hk⟩ from Fin.ext (by have := j.isLt; omega), ← popQ_eq_popQkj_zero] at hω
  have h0 := (avoidsPOP_popQ_iff_perm hk ω).mp hω ⟨0, by omega⟩
  change (ω ⟨0, _⟩).val + 2 ≤ 0 + 1 at h0; omega

private def permAvoidsPopQkjEquivZero :
    (n k : ℕ) → (hk : 1 ≤ k) → (j : Fin k) →
      {ω : Equiv.Perm (Fin n) // ω.AvoidsPOP (popQkj k hk j)} ≃
        {ω : Equiv.Perm (Fin n) // ω.AvoidsPOP (popQkj k hk ⟨0, hk⟩)}
  | 0, _, _, _ =>
    { toFun := fun ⟨ω, _⟩ ↦ ⟨ω, ω.avoidsPOP_zero _⟩,
      invFun := fun ⟨ω, _⟩ ↦ ⟨ω, ω.avoidsPOP_zero _⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  | m + 1, k, hk, j =>
    if hlt : m + 1 < k then
      { toFun := fun ⟨ω, _⟩ ↦ ⟨ω, ω.avoidsPOP_of_lt (by rw [size_popQkj]; exact hlt)⟩,
        invFun := fun ⟨ω, _⟩ ↦ ⟨ω, ω.avoidsPOP_of_lt (by rw [size_popQkj]; exact hlt)⟩,
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    else if hk1 : k = 1 then
      { toFun := fun ⟨ω, hω⟩ ↦ (not_avoidsPOP_popQkj_of_eq_one hk hk1 j ω hω).elim,
        invFun := fun ⟨ω, hω⟩ ↦ (not_avoidsPOP_popQkj_of_eq_one hk hk1 ⟨0, hk⟩ ω hω).elim,
        left_inv := fun ⟨ω, hω⟩ ↦ (not_avoidsPOP_popQkj_of_eq_one hk hk1 j ω hω).elim,
        right_inv := fun ⟨ω, hω⟩ ↦ (not_avoidsPOP_popQkj_of_eq_one hk hk1 ⟨0, hk⟩ ω hω).elim }
    else
      (maxPosAvoidsPopQkjEquiv m hk j).trans <|
        (Equiv.prodCongr (shiftMaxPosEquiv hk (by omega) j)
          (permAvoidsPopQkjEquivZero m k hk j)).trans (maxPosAvoidsPopQkjEquiv m hk ⟨0, hk⟩).symm

/-- Explicit recursive bijection between `avoidsPOPOfSize n (popQkj k hk j)` and
`avoidsPOPOfSize n (popQ k hk)` for all `n`, `1 ≤ k`, and `j : Fin k`. -/
def avoidsPopQkjEquivAvoidsPopQ (n k : ℕ) (hk : 1 ≤ k) (j : Fin k) :
    avoidsPOPOfSize n (popQkj k hk j) ≃ avoidsPOPOfSize n (popQ k hk) :=
  match n with
  | 0 =>
    have hemp : ∀ P : PartiallyOrderedPattern, avoidsPOPOfSize 0 P → False := fun P x ↦
      Finset.notMem_empty x.1 (avoidsPOPOfSize_zero P ▸ x.2)
    { toFun := fun x ↦ (hemp _ x).elim, invFun := fun x ↦ (hemp _ x).elim,
      left_inv := fun x ↦ (hemp _ x).elim, right_inv := fun x ↦ (hemp _ x).elim }
  | m + 1 =>
    (avoidsPOPOfSizeEquivPerm (Nat.succ_pos m) (popQkj k hk j)).trans <|
      (permAvoidsPopQkjEquivZero (m + 1) k hk j).trans <|
        (avoidsPOPOfSizeEquivPerm (Nat.succ_pos m) (popQkj k hk ⟨0, hk⟩)).symm.trans
          (popQ_eq_popQkj_zero k hk ▸ Equiv.refl _)

/-- Explicit bijection between `avoidsPOPOfSize n (popQkj 4 _ j)` and `shrubForests (n - 1) _`. -/
noncomputable def avoidsPopQ4jEquivShrub (n : ℕ) (hn : 2 ≤ n) (j : Fin 4) :
    avoidsPOPOfSize n (popQkj 4 (by omega) j) ≃ shrubForests (n - 1) (by omega) :=
  (avoidsPopQkjEquivAvoidsPopQ n 4 (by omega) j).trans (avoidsPopQ4EquivShrub n hn)

/-- Counterexamples showing that swapping positions `1` and `j` does not preserve avoidance between
$Q_4$ and $Q_{4,j}$ at `n = 5` (`24513 ↦ 42513`, `23451 ↦ 43251`, `31245 ↦ 41235`). -/
theorem erratum_popQkj_swap_not_preserving :
    let q4 := popQ 4 (by decide)
    (ofList [2, 4, 5, 1, 3] (by decide) (by decide) (by decide)).AvoidsPOP q4 ∧
    ¬ (ofList [4, 2, 5, 1, 3] (by decide) (by decide) (by decide)).AvoidsPOP
        (popQkj 4 (by decide) ⟨1, by decide⟩) ∧
    (ofList [2, 3, 4, 5, 1] (by decide) (by decide) (by decide)).AvoidsPOP q4 ∧
    ¬ (ofList [4, 3, 2, 5, 1] (by decide) (by decide) (by decide)).AvoidsPOP
        (popQkj 4 (by decide) ⟨2, by decide⟩) ∧
    (ofList [3, 1, 2, 4, 5] (by decide) (by decide) (by decide)).AvoidsPOP q4 ∧
    ¬ (ofList [4, 1, 2, 3, 5] (by decide) (by decide) (by decide)).AvoidsPOP
        (popQkj 4 (by decide) ⟨3, by decide⟩) :=
  ⟨(avoidsPOP_popQ_iff 4 _ _).mpr (by decide), by decide,
    (avoidsPOP_popQ_iff 4 _ _).mpr (by decide), by decide,
    (avoidsPOP_popQ_iff 4 _ _).mpr (by decide), by decide⟩

end Papers.arxiv_2101_12061
