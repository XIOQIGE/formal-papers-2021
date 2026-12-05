module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10388.DaleRankSet

/-!
# Enumeration of Cyclic Orderings Containing a Prescribed Dale Subset

Exact product formula counting cyclic pinnacle-index orderings `τ : CyclicPerm (d + 1)` whose dale
rank set `D_[τ]` contains a prescribed subset `B ⊆ D` with `|B| ≤ d` under standard Lean axioms
(re-exporting `CyclicPerm` and `DaleRankSet`).

## Main declarations

- `Papers.arxiv_2105_10388.card_cyclicPerm_daleRankSet_superset`: for any `B ⊆ DaleElem d` with
  `B.card ≤ d`, the number of `τ : CyclicPerm (d + 1)` satisfying `B ⊆ daleRankSet τ` equals
  `(d - |B|)! * ∏_{i = 0}^{|B| - 1} (d + 1 - i - r_{|B| - i})`.

## Source correspondence

`main.tex` (``):
- `` (Section 4, lines 1214–1235): `card_cyclicPerm_daleRankSet_superset`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

section OrderingEnumeration

private def daleShiftEmb (d' : ℕ) : DaleElem d' ↪ DaleElem (d' + 1) where
  toFun x := ⟨x.rank.succ, x.side⟩
  inj' _ _ h :=
    DaleElem.ext (Fin.succ_injective _ (congrArg DaleElem.rank h))
      (congrArg (DaleElem.side (d := d' + 1)) h)

@[simp]
private lemma daleShiftEmb_apply (d' : ℕ) (x : DaleElem d') :
    daleShiftEmb d' x = ⟨x.rank.succ, x.side⟩ := rfl

private lemma daleShiftEmb_strictMono (d' : ℕ) : StrictMono (daleShiftEmb d') := by
  intro x y hxy
  rw [DaleElem.lt_iff_toIndex] at hxy ⊢
  change 2 * (x.rank.val + 1) + x.side.toBit < 2 * (y.rank.val + 1) + y.side.toBit
  omega

private noncomputable def insertZeroPermEquiv (m : ℕ) :
    Fin (m + 2) × Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 2)) where
  toFun := fun ⟨p, σ'⟩ ↦ (Equiv.Perm.decomposeFin'Symm p σ'.symm).symm
  invFun := fun σ ↦
    let q := Equiv.Perm.decomposeFin' σ.symm
    (q.1, q.2.symm)
  left_inv := fun ⟨p, σ'⟩ ↦ by
    have h := Equiv.Perm.decomposeFin'.apply_symm_apply (p, σ'.symm)
    simp [Equiv.Perm.decomposeFin'_symm] at h; simp [h]
  right_inv := fun σ ↦ Equiv.symm_bijective.injective
    (Equiv.Perm.decomposeFin'.symm_apply_apply σ.symm)

private lemma insertZeroPermEquiv_apply_succAbove {m : ℕ} (p : Fin (m + 2))
    (σ' : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    insertZeroPermEquiv m (p, σ') (p.succAbove j) = (σ' j).succ := by
  have h := Equiv.Perm.decomposeFin'Symm_symm_succAbove p σ'.symm (σ' j)
  rwa [σ'.symm_apply_apply] at h

private lemma extend_insertZero_of_lt {m : ℕ} (p : Fin (m + 2)) (σ' : Equiv.Perm (Fin (m + 1)))
    {a : ℕ} (ha : a < p.val) :
    extendPermLast (insertZeroPermEquiv m (p, σ')) ⟨a, by have := p.isLt; omega⟩ =
      (extendPermLast σ' ⟨a, by have := p.isLt; omega⟩).succ := by
  let j : Fin (m + 1) := ⟨a, by have := p.isLt; omega⟩
  have hsa : p.succAbove j = ⟨a, by omega⟩ := Fin.succAbove_of_castSucc_lt p j ha
  have h1 : (⟨a, by omega⟩ : Fin (m + 3)) = (p.succAbove j).castSucc := by ext; simp [hsa]
  have h2 : (⟨a, by omega⟩ : Fin (m + 2)) = j.castSucc := rfl
  rw [h1, h2, extendPermLast_castSucc, extendPermLast_castSucc,
    insertZeroPermEquiv_apply_succAbove, Fin.succ_castSucc]

private lemma extend_insertZero_of_gt {m : ℕ} (p : Fin (m + 2)) (σ' : Equiv.Perm (Fin (m + 1)))
    {b : ℕ} (hb₁ : p.val ≤ b) (hb₂ : b < m + 2) :
    extendPermLast (insertZeroPermEquiv m (p, σ')) ⟨b + 1, by omega⟩ =
      (extendPermLast σ' ⟨b, hb₂⟩).succ := by
  by_cases hlast : b = m + 1
  · subst hlast
    change extendPermLast _ (Fin.last (m + 2)) = (extendPermLast σ' (Fin.last (m + 1))).succ
    rw [extendPermLast_last, extendPermLast_last]; rfl
  · let j : Fin (m + 1) := ⟨b, by omega⟩
    have hsa : p.succAbove j = ⟨b + 1, by omega⟩ := Fin.succAbove_of_le_castSucc p j hb₁
    have h1 : (⟨b + 1, by omega⟩ : Fin (m + 3)) = (p.succAbove j).castSucc := by ext; simp [hsa]
    have h2 : (⟨b, hb₂⟩ : Fin (m + 2)) = j.castSucc := rfl
    rw [h1, h2, extendPermLast_castSucc, extendPermLast_castSucc,
      insertZeroPermEquiv_apply_succAbove, Fin.succ_castSucc]

private lemma daleRankSet_insertZero {m : ℕ} (p : Fin (m + 2)) (σ' : Equiv.Perm (Fin (m + 1))) :
    let hd : 1 ≤ m + 2 := by omega
    let hd' : 1 ≤ m + 1 := by omega
    let τ := (CyclicPerm.equivPermInit (m + 2)).symm (insertZeroPermEquiv m (p, σ'))
    let τ' := (CyclicPerm.equivPermInit (m + 1)).symm σ'
    let e := permDaleGap hd' (extendPermLast σ') (cyclicPrev p)
    daleRankSet τ =
      {⟨⟨0, hd⟩, .left⟩, ⟨⟨0, hd⟩, .right⟩} ∪
        ((daleRankSet τ').erase e).map (daleShiftEmb (m + 1)) := by
  intro hd hd' τ τ' e
  let π := extendPermLast (insertZeroPermEquiv m (p, σ'))
  let π' := extendPermLast σ'
  let S₁ : Finset (DaleElem (m + 2)) := {⟨⟨0, hd⟩, .left⟩, ⟨⟨0, hd⟩, .right⟩}
  let S₂ : Finset (DaleElem (m + 2)) := ((daleRankSet τ').erase e).map (daleShiftEmb (m + 1))
  have hsub : S₁ ∪ S₂ ⊆ daleRankSet τ := by
    rw [Finset.union_subset_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact one_left_mem_daleRankSet hd τ
      · exact one_right_mem_daleRankSet hd τ
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hy_ne, hy_mem⟩ := Finset.mem_erase.mp hy
      dsimp only [τ'] at hy_mem
      rw [CyclicPerm.equivPermInit_symm_apply, daleRankSet_mk_of_pos hd', Finset.mem_image]
        at hy_mem
      obtain ⟨k, _, rfl⟩ := hy_mem
      have hk_ne : k ≠ cyclicPrev p := fun h ↦ hy_ne (congrArg (permDaleGap hd' π') h)
      dsimp only [τ]
      rw [CyclicPerm.equivPermInit_symm_apply, daleRankSet_mk_of_pos hd, Finset.mem_image]
      suffices hex : ∃ k' : Fin (m + 3),
          π k' = (π' k).succ ∧ π (cyclicNext k') = (π' (cyclicNext k)).succ by
        rcases hex with ⟨k', hk₁, hk₂⟩
        refine ⟨k', Finset.mem_univ k', ?_⟩
        by_cases hlt : π' k < π' (cyclicNext k)
        · have hlt' : π k' < π (cyclicNext k') := by
            rw [hk₁, hk₂]; exact Fin.succ_lt_succ_iff.mpr hlt
          rw [permDaleGap_of_lt hd π k' hlt', permDaleGap_of_lt hd' π' k hlt]
          ext <;> simp [hk₁]
        · have hne : π' k ≠ π' (cyclicNext k) := fun heq ↦
            cyclicNext_ne_self (by omega) k (π'.injective heq).symm
          have hgt : π' (cyclicNext k) < π' k := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
          have hgt' : π (cyclicNext k') < π k' := by
            rw [hk₁, hk₂]; exact Fin.succ_lt_succ_iff.mpr hgt
          rw [permDaleGap_of_gt hd π k' hgt', permDaleGap_of_gt hd' π' k hgt]
          ext <;> simp [hk₂]
      by_cases hkp : k.val < p.val
      · have hkp1 : k.val + 1 < p.val := by
          by_contra hc
          have heq : k.val = p.val - 1 := by omega
          apply hk_ne; ext; simp only [val_cyclicPrev]
          have hsub' : p.val + (m + 2) - 1 = p.val - 1 + (m + 2) := by omega
          have hlt' : p.val - 1 < m + 2 := by have := p.isLt; omega
          rw [hsub', Nat.add_mod_right, Nat.mod_eq_of_lt hlt', heq]
        refine ⟨⟨k.val, by have := p.isLt; omega⟩, extend_insertZero_of_lt p σ' hkp, ?_⟩
        have hn1 : cyclicNext (⟨k.val, by have := p.isLt; omega⟩ : Fin (m + 3)) =
            ⟨k.val + 1, by have := p.isLt; omega⟩ := by
          ext; simp [Nat.mod_eq_of_lt (by have := p.isLt; omega : k.val + 1 < m + 3)]
        have hn2 : cyclicNext k = ⟨k.val + 1, by have := p.isLt; omega⟩ := by
          ext; simp [Nat.mod_eq_of_lt (by have := p.isLt; omega : k.val + 1 < m + 2)]
        rw [hn1, hn2]; exact extend_insertZero_of_lt p σ' hkp1
      · have hp_le : p.val ≤ k.val := Nat.le_of_not_lt hkp
        by_cases hklast : k.val + 1 < m + 2
        · refine ⟨⟨k.val + 1, by omega⟩, extend_insertZero_of_gt p σ' hp_le k.isLt, ?_⟩
          have hn1 : cyclicNext (⟨k.val + 1, by omega⟩ : Fin (m + 3)) =
              ⟨(k.val + 1) + 1, by omega⟩ := by
            ext; simp [Nat.mod_eq_of_lt (by omega : k.val + 1 + 1 < m + 3)]
          have hn2 : cyclicNext k = ⟨k.val + 1, hklast⟩ := by ext; simp [Nat.mod_eq_of_lt hklast]
          rw [hn1, hn2]; exact extend_insertZero_of_gt p σ' (by omega) hklast
        · have hk_eq : k.val = m + 1 := by have := k.isLt; omega
          have hp_pos : 0 < p.val := by
            by_contra hp0
            have hpz : p.val = 0 := by omega
            exact hk_ne (Fin.ext (by
              simp [val_cyclicPrev, hpz, hk_eq, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2)]))
          refine ⟨⟨m + 1 + 1, by omega⟩, ?_, ?_⟩
          · rw [(Fin.ext hk_eq : k = ⟨m + 1, by omega⟩)]
            exact extend_insertZero_of_gt p σ' (by omega) (by omega)
          · have hn1 : cyclicNext (⟨m + 1 + 1, by omega⟩ : Fin (m + 3)) = ⟨0, by omega⟩ := by
              ext; simp
            have hn2 : cyclicNext k = ⟨0, by omega⟩ := by ext; simp [hk_eq]
            rw [hn1, hn2]; exact extend_insertZero_of_lt p σ' hp_pos
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx₁
    obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp hx₂
    have hr0 : x.rank.val = 0 := by rcases hx₁ with rfl | rfl <;> rfl
    have hr1 : x.rank.val = y.rank.val + 1 := by rw [← hyx]; rfl
    omega
  have hS₁ : S₁.card = 2 :=
    Finset.card_pair fun h ↦ absurd (congrArg DaleElem.side h) (by simp)
  have he_mem : e ∈ daleRankSet τ' := by
    dsimp only [τ']
    rw [CyclicPerm.equivPermInit_symm_apply, daleRankSet_mk_of_pos hd']
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hS₂ : S₂.card = m + 1 := by
    rw [Finset.card_map, Finset.card_erase_of_mem he_mem, card_daleRankSet hd' τ']; omega
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_union_of_disjoint hdisj, hS₁, hS₂, card_daleRankSet hd τ]; omega

private lemma exists_zero_of_step_ge_pred {n : ℕ} (hn : 1 ≤ n) {g : ℕ → ℤ}
    (h0 : 1 ≤ g 0) (hend : g (n - 1) ≤ 0)
    (hstep : ∀ i, i + 1 < n → g i - 1 ≤ g (i + 1)) :
    ∃ i ∈ Finset.range n, g i = 0 := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ k : ℕ, k < n → 1 ≤ g k := by
    intro k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hk1 : 1 ≤ g k := ih (Nat.lt_of_succ_lt hk)
      have hge : 0 ≤ g (k + 1) := by have := hstep k hk; omega
      have hne : g (k + 1) ≠ 0 := hnone (k + 1) (Finset.mem_range.mpr hk)
      omega
  have := hall (n - 1) (by omega); omega

private def daleLowerSet (m : ℕ) (B : Finset (DaleElem (m + 2))) : Finset (DaleElem (m + 2)) :=
  B.filter (fun x ↦ x.rank.val = 0)

private def dalePredSet (m : ℕ) (B : Finset (DaleElem (m + 2))) : Finset (DaleElem (m + 1)) :=
  Finset.univ.filter (fun y ↦ daleShiftEmb (m + 1) y ∈ B)

private lemma daleDecomp_eq (m : ℕ) (B : Finset (DaleElem (m + 2))) :
    B = daleLowerSet m B ∪ (dalePredSet m B).map (daleShiftEmb (m + 1)) := by
  ext x
  simp only [daleLowerSet, dalePredSet, Finset.mem_union, Finset.mem_filter, Finset.mem_map,
    Finset.mem_univ, true_and]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases eq_or_ne x.rank.val 0 with hr | hr
    · exact Or.inl ⟨hx, hr⟩
    · right
      have hxeq : daleShiftEmb (m + 1) ⟨⟨x.rank.val - 1, by have := x.rank.isLt; omega⟩, x.side⟩ =
          x := by ext <;> simp; omega
      exact ⟨_, hxeq.symm ▸ hx, hxeq⟩
  · rintro (⟨hx, _⟩ | ⟨_, hy, rfl⟩) <;> assumption

private lemma daleDecomp_lt (m : ℕ) (B : Finset (DaleElem (m + 2))) :
    ∀ x ∈ daleLowerSet m B, ∀ z ∈ (dalePredSet m B).map (daleShiftEmb (m + 1)), x < z := by
  intro x hx z hz
  simp only [daleLowerSet, Finset.mem_filter] at hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hz
  exact DaleElem.lt_of_rank_lt (by rw [Fin.lt_def, hx.2]; exact Nat.succ_pos _)

private lemma daleDecomp_card (m : ℕ) (B : Finset (DaleElem (m + 2))) :
    B.card = (daleLowerSet m B).card + (dalePredSet m B).card := by
  have hdisj : Disjoint (daleLowerSet m B) ((dalePredSet m B).map (daleShiftEmb (m + 1))) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ lt_irrefl x (daleDecomp_lt m B x hx₁ x hx₂)
  conv_lhs => rw [daleDecomp_eq m B]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]

private lemma daleLowerSet_subset (m : ℕ) (B : Finset (DaleElem (m + 2))) :
    daleLowerSet m B ⊆ {⟨⟨0, by omega⟩, .left⟩, ⟨⟨0, by omega⟩, .right⟩} := by
  intro x hx
  simp only [daleLowerSet, Finset.mem_filter] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  cases hs : x.side
  · left; exact DaleElem.ext (Fin.ext hx.2) hs
  · right; exact DaleElem.ext (Fin.ext hx.2) hs

private lemma daleDecomp_subRank (m : ℕ) (B : Finset (DaleElem (m + 2))) :
    (∀ j : ℕ, 1 ≤ j → j ≤ (daleLowerSet m B).card → daleSubRank B j = 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ (dalePredSet m B).card →
        daleSubRank B ((daleLowerSet m B).card + j) = daleSubRank (dalePredSet m B) j + 1) := by
  set B₁ := daleLowerSet m B
  set B' := dalePredSet m B
  let f : Fin (B₁.card + B'.card) → DaleElem (m + 2) :=
    Fin.addCases (B₁.orderEmbOfFin rfl) (fun k ↦ daleShiftEmb (m + 1) (B'.orderEmbOfFin rfl k))
  have hmem : ∀ i, f i ∈ B := fun i ↦ Fin.addCases
    (fun i₁ ↦ by
      simp only [f, Fin.addCases_left]
      exact Finset.filter_subset _ B (Finset.orderEmbOfFin_mem B₁ rfl i₁))
    (fun i₂ ↦ by
      simp only [f, Fin.addCases_right]
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem B' rfl i₂)).2) i
  have hmono : StrictMono f := by
    intro i j
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;>
      intro hij <;> simp only [f, Fin.addCases_left, Fin.addCases_right]
    · rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hij
      exact (B₁.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr hij)
    · exact daleDecomp_lt m B _ (Finset.orderEmbOfFin_mem B₁ rfl i₁)
        _ (Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem B' rfl j₂))
    · rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij; have := j₁.isLt; omega
    · rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hij
      exact daleShiftEmb_strictMono (m + 1)
        ((B'.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by omega)))
  have hord := daleSubRank_of_strictMono (daleDecomp_card m B) hmem hmono
  refine ⟨fun j hj₁ hj₂ ↦ ?_, fun j hj₁ hj₂ ↦ ?_⟩
  · let i₁ : Fin B₁.card := ⟨j - 1, by omega⟩
    have hj_eq : (Fin.castAdd B'.card i₁).val + 1 = j := by simp [i₁]; omega
    rw [← hj_eq, hord (Fin.castAdd B'.card i₁)]
    simp only [f, Fin.addCases_left]
    have hr := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem B₁ rfl i₁)).2
    omega
  · let i₂ : Fin B'.card := ⟨j - 1, by omega⟩
    have hj_eq : (Fin.natAdd B₁.card i₂).val + 1 = B₁.card + j := by simp [i₂]; omega
    have hj'_eq : i₂.val + 1 = j := by simp [i₂]; omega
    have hord' := daleSubRank_of_strictMono rfl (fun k ↦ Finset.orderEmbOfFin_mem B' rfl k)
      (B'.orderEmbOfFin rfl).strictMono i₂
    rw [← hj_eq, hord (Fin.natAdd B₁.card i₂), ← hj'_eq, hord']
    simp [f]

private lemma card_cyclicPerm_daleRankSet_superset_step (m : ℕ)
    (B : Finset (DaleElem (m + 2))) :
    #{τ : CyclicPerm (m + 3) | B ⊆ daleRankSet τ} =
      (m + 2 - (dalePredSet m B).card) *
        #{τ' : CyclicPerm (m + 2) | dalePredSet m B ⊆ daleRankSet τ'} := by
  let hd : 1 ≤ m + 2 := by omega
  let hd' : 1 ≤ m + 1 := by omega
  set B' := dalePredSet m B
  let equivStep : Fin (m + 2) × CyclicPerm (m + 2) ≃ CyclicPerm (m + 3) :=
    ((Equiv.refl (Fin (m + 2))).prodCongr (CyclicPerm.equivPermInit (m + 1))).trans
      ((insertZeroPermEquiv m).trans (CyclicPerm.equivPermInit (m + 2)).symm)
  let gapOf (τ' : CyclicPerm (m + 2)) (p : Fin (m + 2)) : DaleElem (m + 1) :=
    permDaleGap hd' (extendPermLast (CyclicPerm.equivPermInit (m + 1) τ')) (cyclicPrev p)
  have hset (p : Fin (m + 2)) (τ' : CyclicPerm (m + 2)) :
      daleRankSet (equivStep (p, τ')) =
        {⟨⟨0, hd⟩, .left⟩, ⟨⟨0, hd⟩, .right⟩} ∪
          ((daleRankSet τ').erase (gapOf τ' p)).map (daleShiftEmb (m + 1)) := by
    have h := daleRankSet_insertZero p (CyclicPerm.equivPermInit (m + 1) τ')
    dsimp only at h; rwa [(CyclicPerm.equivPermInit (m + 1)).symm_apply_apply] at h
  have hsub_iff (p : Fin (m + 2)) (τ' : CyclicPerm (m + 2)) :
      B ⊆ daleRankSet (equivStep (p, τ')) ↔ B' ⊆ daleRankSet τ' ∧ gapOf τ' p ∉ B' := by
    rw [hset]
    refine ⟨fun hsub ↦ ?_, fun ⟨hB', he⟩ ↦ ?_⟩
    · have hmem' : ∀ y ∈ B', y ∈ (daleRankSet τ').erase (gapOf τ' p) := fun y hy ↦ by
        rcases Finset.mem_union.mp (hsub (Finset.mem_filter.mp hy).2) with h0 | hmap
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h0
          have hr : (daleShiftEmb (m + 1) y).rank.val = 0 := by
            rcases h0 with h0 | h0 <;> exact congrArg (fun z ↦ z.rank.val) h0
          simp at hr
        · exact (Finset.mem_map' (daleShiftEmb (m + 1))).mp hmap
      exact ⟨fun y hy ↦ Finset.mem_of_mem_erase (hmem' y hy),
        fun he ↦ (Finset.mem_erase.mp (hmem' _ he)).1 rfl⟩
    · rw [daleDecomp_eq m B]
      exact Finset.union_subset_union (daleLowerSet_subset m B)
        (Finset.map_subset_map.mpr fun y hy ↦
          Finset.mem_erase.mpr ⟨fun hye ↦ he (hye ▸ hy), hB' hy⟩)
  have hbij : #{τ : CyclicPerm (m + 3) | B ⊆ daleRankSet τ} =
      #{q : Fin (m + 2) × CyclicPerm (m + 2) |
        B' ⊆ daleRankSet q.2 ∧ gapOf q.2 q.1 ∉ B'} := by
    symm
    refine Finset.card_bij (fun q _ ↦ equivStep q) (fun q hq ↦ ?_)
      (fun _ _ _ _ h ↦ equivStep.injective h) (fun τ hτ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact (hsub_iff q.1 q.2).mpr hq
    · let q := equivStep.symm τ
      refine ⟨q, ?_, equivStep.apply_symm_apply τ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      have hq_eq : equivStep (q.1, q.2) = τ := by simp [q]
      rw [← hq_eq] at hτ; exact (hsub_iff q.1 q.2).mp hτ
  have hfiber (τ' : CyclicPerm (m + 2)) (hτ' : B' ⊆ daleRankSet τ') :
      #{p : Fin (m + 2) | gapOf τ' p ∉ B'} = m + 2 - B'.card := by
    have hinj : Function.Injective (gapOf τ') :=
      (permDaleGap_injective hd' _).comp cyclicPrev_injective
    have himg : Finset.univ.image (gapOf τ') = daleRankSet τ' := by
      conv_rhs => rw [← (CyclicPerm.equivPermInit (m + 1)).symm_apply_apply τ',
        CyclicPerm.equivPermInit_symm_apply, daleRankSet_mk_of_pos hd']
      ext y; simp only [gapOf, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨cyclicPrev p, hp⟩,
        fun ⟨k, hk⟩ ↦ ⟨cyclicNext k, by simpa [cyclicPrev_cyclicNext] using hk⟩⟩
    have hflt : (Finset.univ.filter (fun p ↦ gapOf τ' p ∉ B')).image (gapOf τ') =
        daleRankSet τ' \ B' := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        ← himg]
      exact ⟨fun ⟨p, hp, hpy⟩ ↦ ⟨⟨p, hpy⟩, hpy ▸ hp⟩,
        fun ⟨⟨p, hpy⟩, hy⟩ ↦ ⟨p, hpy.symm ▸ hy, hpy⟩⟩
    rw [← Finset.card_image_of_injective _ hinj, hflt, Finset.card_sdiff_of_subset hτ',
      card_daleRankSet hd' τ']
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type_right]
  have hsum : (∑ τ' : CyclicPerm (m + 2), ∑ p : Fin (m + 2),
      if B' ⊆ daleRankSet τ' ∧ gapOf τ' p ∉ B' then 1 else 0) =
      ∑ τ' : CyclicPerm (m + 2), if B' ⊆ daleRankSet τ' then m + 2 - B'.card else 0 := by
    refine Fintype.sum_congr _ _ fun τ' ↦ ?_
    by_cases hτ' : B' ⊆ daleRankSet τ'
    · simp only [hτ', true_and, ↓reduceIte, ← Finset.card_filter]; exact hfiber τ' hτ'
    · simp [hτ']
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact count of cyclic orderings `τ ∈ CyclicPerm (d + 1)` whose dale rank set `D_[τ]` contains
a given subset `B ⊆ D` with `|B| ≤ d`. -/
theorem card_cyclicPerm_daleRankSet_superset {d : ℕ} {B : Finset (DaleElem d)}
    (hB : B.card ≤ d) :
    (#{τ : CyclicPerm (d + 1) | B ⊆ daleRankSet τ} : ℤ) =
      ((d - B.card).factorial : ℤ) *
        ∏ i ∈ Finset.range B.card,
          ((d : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ)) := by
  induction d with
  | zero =>
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)
    subst hB0
    have hcard : #{τ : CyclicPerm 1 | ∅ ⊆ daleRankSet τ} = Fintype.card (CyclicPerm 1) := by simp
    rw [hcard, card_cyclicPerm 0]; simp
  | succ d' ih =>
    rcases d' with _ | m
    · -- Base case d = 1
      have huniv : ∀ τ : CyclicPerm 2, daleRankSet τ = Finset.univ := fun τ ↦
        Finset.eq_univ_of_card _ ((card_daleRankSet (by decide) τ).trans (by simp))
      have hcard : #{τ : CyclicPerm 2 | B ⊆ daleRankSet τ} = Fintype.card (CyclicPerm 2) := by
        rw [Finset.filter_true_of_mem (fun τ _ ↦ (huniv τ).symm ▸ Finset.subset_univ B),
          Finset.card_univ]
      rw [hcard, card_cyclicPerm 1]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB with hc | hc
      · simp [hc]
      · rw [hc]
        have hr1 : daleSubRank B 1 = 1 := by
          have hb := daleSubRank_bounds B (j := 1) le_rfl (by omega); omega
        simp [hr1]
    · -- Inductive step d = m + 2, d' = m + 1 ≥ 1
      obtain ⟨hsubrank_low, hsubrank_high⟩ := daleDecomp_subRank m B
      have hcard_B : B.card = (daleLowerSet m B).card + (dalePredSet m B).card :=
        daleDecomp_card m B
      have hc_le : (daleLowerSet m B).card ≤ 2 :=
        le_trans (Finset.card_le_card (daleLowerSet_subset m B)) (Finset.card_insert_le _ _)
      rw [card_cyclicPerm_daleRankSet_superset_step m B, Nat.cast_mul]
      set B₁ := daleLowerSet m B
      set B' := dalePredSet m B
      by_cases hB'_le : B'.card ≤ m + 1
      · -- Subcase A: B'.card ≤ m + 1
        rw [ih hB'_le]
        have hcard_comm : B.card = B'.card + B₁.card := by omega
        have hprod_split :
            (∏ i ∈ Finset.range B.card,
              (((m + 2 : ℕ) : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ))) =
            (∏ i ∈ Finset.range B'.card,
              (((m + 1 : ℕ) : ℤ) + 1 - (i : ℤ) - (daleSubRank B' (B'.card - i) : ℤ))) *
            (∏ k ∈ Finset.range B₁.card,
              ((m + 2 : ℤ) - (B'.card : ℤ) - (k : ℤ))) := by
          rw [Finset.prod_congr (congrArg Finset.range hcard_comm) (fun _ _ ↦ rfl),
            Finset.prod_range_add]
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hi' : i < B'.card := Finset.mem_range.mp hi
            have hidx : B.card - i = B₁.card + (B'.card - i) := by omega
            rw [hidx, hsubrank_high (B'.card - i) (by omega) (by omega)]
            push_cast; ring
          · refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hk' : k < B₁.card := Finset.mem_range.mp hk
            have hidx : B.card - (B'.card + k) = B₁.card - k := by omega
            rw [hidx, hsubrank_low (B₁.card - k) (by omega) (by omega)]
            push_cast; ring
        rw [hprod_split]
        have hc_cases : B₁.card = 0 ∨ B₁.card = 1 ∨ B₁.card = 2 := by omega
        rcases hc_cases with hc0 | hc1 | hc2
        · have hsub_succ : m + 2 - B.card = (m + 1 - B'.card) + 1 := by omega
          have hcast : ((m + 2 - B'.card : ℕ) : ℤ) = ((m + 1 - B'.card + 1 : ℕ) : ℤ) := by
            congr 1; omega
          rw [hc0, Finset.prod_range_zero, mul_one, hsub_succ, Nat.factorial_succ, hcast]
          push_cast; ring
        · have hsub_eq : m + 2 - B.card = m + 1 - B'.card := by omega
          have hcast : ((m + 2 - B'.card : ℕ) : ℤ) = (m + 2 : ℤ) - (B'.card : ℤ) := by omega
          rw [hc1, Finset.prod_range_one, hsub_eq, hcast]; ring
        · have hsub_eq : m + 2 - B.card = m - B'.card := by omega
          have hsub_succ : m + 1 - B'.card = (m - B'.card) + 1 := by omega
          have hcast1 : ((m + 2 - B'.card : ℕ) : ℤ) = (m + 2 : ℤ) - (B'.card : ℤ) := by omega
          have hcast2 : ((m - B'.card + 1 : ℕ) : ℤ) = (m + 1 : ℤ) - (B'.card : ℤ) := by omega
          rw [hc2, Finset.prod_range_succ, Finset.prod_range_one, hsub_eq, hsub_succ,
            Nat.factorial_succ, Nat.cast_mul, hcast1, hcast2]
          push_cast; ring
      · -- Subcase B: B'.card = m + 2, B₁.card = 0, B.card = m + 2
        have hB'_eq : B'.card = m + 2 := by omega
        have hc0 : B₁.card = 0 := by omega
        have hB_eq : B.card = m + 2 := by omega
        have hlhs : ((m + 2 - B'.card : ℕ) : ℤ) = 0 := by omega
        rw [hlhs, zero_mul, hB_eq]
        obtain ⟨i, hi, hgi⟩ := exists_zero_of_step_ge_pred (n := m + 2) (by omega)
          (g := fun i ↦ ((m + 2 : ℕ) : ℤ) + 1 - (i : ℤ) - (daleSubRank B (m + 2 - i) : ℤ))
          (by
            simp only [Nat.sub_zero]
            have hb := daleSubRank_bounds B (j := m + 2) (by omega) (by omega)
            omega)
          (by
            have h1 : daleSubRank B (0 + 1) = daleSubRank B' 1 + 1 :=
              hc0 ▸ hsubrank_high 1 le_rfl (by omega)
            rw [Nat.zero_add] at h1
            have hb' := daleSubRank_bounds B' (j := 1) le_rfl (by omega)
            have hidx1 : m + 2 - (m + 2 - 1) = 1 := by omega
            rw [hidx1]; omega)
          (fun i hi_lt ↦ by
            have hmono := daleSubRank_mono B (j₁ := m + 2 - (i + 1)) (j₂ := m + 2 - i)
              (by omega) (by omega) (by omega)
            omega)
        rw [Finset.prod_eq_zero hi hgi, mul_zero]

end OrderingEnumeration

end Papers.arxiv_2105_10388
