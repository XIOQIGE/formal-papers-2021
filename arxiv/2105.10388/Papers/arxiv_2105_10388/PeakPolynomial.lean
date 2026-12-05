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

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2105_10388.PeakSets

import Mathlib.Tactic.Positivity

/-!
# Peak Permutation Counts and the Billey–Burdzy–Sagan Peak Polynomial

Peak permutation counts and the Billey–Burdzy–Sagan peak polynomial formula on `Equiv.Perm (Fin n)`
under standard Lean axioms:

- Peak permutation counts (`Papers.arxiv_2105_10388.peakPermCount`), peakless count `2 ^ (n - 1)`
  (`Papers.arxiv_2105_10388.peakPermCount_empty`), and the three-term splitting identity
  (`Papers.arxiv_2105_10388.peakPermCount_split`).
- The rational peak polynomial `Papers.arxiv_2105_10388.peakPoly S : Polynomial ℚ` depending
  solely on `S`, satisfying
  `#{π : Equiv.Perm (Fin n) | peakSet π = S} = (peakPoly S).eval n * 2 ^ (n - #S - 1)` for all
  `1 ≤ n` and `S ⊆ [2, n]` (`Papers.arxiv_2105_10388.card_perm_peakSet_eq_peakPoly`,
  `Papers.arxiv_2105_10388.exists_peakPoly`), concrete values (`peakPoly ∅ = 1`,
  `peakPoly {2} = X - 2`), positivity (`Papers.arxiv_2105_10388.peakPoly_eval_pos`), and
  non-vanishing (`Papers.arxiv_2105_10388.peakPoly_ne_zero`).

## Main declarations

- `Papers.arxiv_2105_10388.peakPermCount`,
  `Papers.arxiv_2105_10388.peakPermCount_empty`,
  `Papers.arxiv_2105_10388.peakPermCount_split`.
- `Papers.arxiv_2105_10388.peakPoly`,
  `Papers.arxiv_2105_10388.peakPoly_empty`,
  `Papers.arxiv_2105_10388.peakPoly_singleton_two`,
  `Papers.arxiv_2105_10388.card_perm_peakSet_eq_peakPoly`,
  `Papers.arxiv_2105_10388.exists_peakPoly`,
  `Papers.arxiv_2105_10388.peakPoly_eval_pos`,
  `Papers.arxiv_2105_10388.peakPoly_ne_zero`,
  `Papers.arxiv_2105_10388.peakPoly_two_four_benchmark`.

## Source correspondence

`main.tex`:
- Section 1 (``, lines 621–628): `peakPermCount`, `peakPoly`,
  `card_perm_peakSet_eq_peakPoly`, `exists_peakPoly`, `peakPoly_empty`, `peakPoly_singleton_two`,
  `peakPoly_eval_pos`, `peakPoly_ne_zero`, and `peakPoly_two_four_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10388

open scoped Finset

/-! ### Peak permutation counts and the three-term splitting identity -/

section PeakPermCount

/-- The number `#{π : Equiv.Perm (Fin n) | peakSet π = S}` of permutations in `Equiv.Perm (Fin n)`
having 1-based peak set `S`. -/
def peakPermCount (S : Finset ℕ) (n : ℕ) : ℕ :=
  #{π : Equiv.Perm (Fin n) | peakSet π = S}

theorem peakPermCount_def (S : Finset ℕ) (n : ℕ) :
    peakPermCount S n = #{π : Equiv.Perm (Fin n) | peakSet π = S} := rfl

/-- If `S` is not contained in `[2, n - 1]`, no permutation in `Equiv.Perm (Fin n)` has peak set
`S`. -/
theorem peakPermCount_eq_zero_of_not_subset {S : Finset ℕ} {n : ℕ}
    (h : ¬ S ⊆ Finset.Icc 2 (n - 1)) :
    peakPermCount S n = 0 := by
  rw [peakPermCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun π _ hπ ↦ h (hπ ▸ peakSet_subset_Icc π)

/-- If `S` contains consecutive integers `k` and `k + 1`, then `peakPermCount S n = 0` for all
`n`. -/
theorem peakPermCount_eq_zero_of_consec {S : Finset ℕ} {n k : ℕ}
    (hk : k ∈ S) (hk1 : k + 1 ∈ S) :
    peakPermCount S n = 0 := by
  rw [peakPermCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun π _ hπ ↦ not_mem_peakSet_add_one π (hπ.symm ▸ hk) (hπ.symm ▸ hk1)

private lemma peakSet_eq_empty_iff_pinnacleSet_eq_empty {n : ℕ} (π : Equiv.Perm (Fin n)) :
    peakSet π = ∅ ↔ pinnacleSet π = ∅ := by
  rw [← Finset.card_eq_zero, ← Finset.card_eq_zero, card_pinnacleSet_eq_card_peakSet π]

private lemma prependMaxPerm_injective {m : ℕ} :
    Function.Injective (prependMaxPerm (n := m)) := fun ρ₁ ρ₂ heq ↦
  Equiv.ext fun i ↦ Fin.castSucc_injective m <| by
    simpa only [prependMaxPerm_succ] using congrArg (fun σ ↦ σ i.succ) heq

private lemma mul_revPerm_mul_revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π * Fin.revPerm * Fin.revPerm = π :=
  Equiv.ext fun i ↦ by simp [Equiv.Perm.mul_apply]

/-- For every `1 ≤ n`, the number of peakless permutations in `Equiv.Perm (Fin n)` equals
`2 ^ (n - 1)`. -/
theorem peakPermCount_empty {n : ℕ} (hn : 1 ≤ n) :
    peakPermCount ∅ n = 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    rw [peakPermCount_def]
    have hfilt : (Finset.univ.filter (fun π : Equiv.Perm (Fin 1) ↦ peakSet π = ∅)) =
        Finset.univ := Finset.filter_true_of_mem fun π _ ↦ peakSet_one π
    rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
  | succ k ih =>
    set m := k + 1
    let E : ∀ r, Finset (Equiv.Perm (Fin r)) :=
      fun r ↦ Finset.univ.filter (fun π : Equiv.Perm (Fin r) ↦ peakSet π = ∅)
    let f₁ : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) := prependMaxPerm
    let f₂ : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) :=
      fun ρ ↦ prependMaxPerm ρ * Fin.revPerm
    have hf₁_inj : Function.Injective f₁ := prependMaxPerm_injective
    have hf₂_inj : Function.Injective f₂ := fun ρ₁ ρ₂ heq ↦
      prependMaxPerm_injective <| by
        simpa only [f₂, mul_revPerm_mul_revPerm] using congrArg (fun σ ↦ σ * Fin.revPerm) heq
    have hdisj : Disjoint ((E m).image f₁) ((E m).image f₂) := Finset.disjoint_left.mpr
      fun _ h₁ h₂ ↦ by
        obtain ⟨ρ₁, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨ρ₂, _, heq⟩ := Finset.mem_image.mp h₂
        have hz0 : f₁ ρ₁ 0 = Fin.last m := prependMaxPerm_zero ρ₁
        have hzl : f₂ ρ₂ (Fin.last m) = Fin.last m := by
          simp [f₂, Equiv.Perm.mul_apply, Fin.rev_last]
        have hv := congrArg Fin.val ((f₁ ρ₁).injective (hz0.trans (heq ▸ hzl.symm)))
        rw [Fin.val_zero, Fin.val_last] at hv; omega
    have hdrop_zero : ∀ ω : Equiv.Perm (Fin (m + 1)), ω 0 = Fin.last m →
        ∃ ρ : Equiv.Perm (Fin m), prependMaxPerm ρ = ω := fun ω hω0 ↦ by
      have hne : ∀ i : Fin m, ω i.succ ≠ Fin.last m := fun i h ↦
        Fin.succ_ne_zero i (ω.injective (h.trans hω0.symm))
      have hback : ∀ u : Fin m, ω.symm u.castSucc ≠ 0 := fun u h ↦ Fin.castSucc_ne_last u
        ((ω.apply_symm_apply u.castSucc).symm.trans ((congrArg ω h).trans hω0))
      exact ⟨⟨fun i ↦ (ω i.succ).castPred (hne i), fun u ↦ (ω.symm u.castSucc).pred (hback u),
        fun _ ↦ by simp, fun _ ↦ by simp⟩, Equiv.ext (Fin.cases hω0.symm fun _ ↦ by simp)⟩
    have hunion : E (m + 1) = (E m).image f₁ ∪ (E m).image f₂ := by
      ext π; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      refine ⟨fun hπ ↦ ?_, ?_⟩
      · let p : Fin (m + 1) := π.symm (Fin.last m)
        have hπp : π p = Fin.last m := π.apply_symm_apply (Fin.last m)
        have hedge : p = 0 ∨ p = Fin.last m := by
          by_contra hnot; push Not at hnot; obtain ⟨hp0, hplast⟩ := hnot
          have hpos : 0 < p.val := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
          have h2 : p.val + 1 < m + 1 := Nat.succ_lt_succ
            (lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) fun h ↦ hplast (Fin.ext h))
          have hlt1 : π ⟨p.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩ < π p :=
            lt_of_le_of_ne (hπp ▸ Fin.le_last _) fun h ↦ by
              have hv : p.val - 1 = p.val := congrArg Fin.val (π.injective h); omega
          have hlt2 : π ⟨p.val + 1, h2⟩ < π p :=
            lt_of_le_of_ne (hπp ▸ Fin.le_last _) fun h ↦ by
              have hv : p.val + 1 = p.val := congrArg Fin.val (π.injective h); omega
          have hmem := (mem_peakSet_iff π).mpr ⟨p, ⟨hpos, h2, hlt1, hlt2⟩, rfl⟩
          rw [hπ] at hmem; exact Finset.notMem_empty _ hmem
        rcases hedge with hp0 | hplast
        · rw [hp0] at hπp; obtain ⟨ρ, hρ⟩ := hdrop_zero π hπp
          exact Or.inl ⟨ρ, by rwa [peakSet_eq_empty_iff_pinnacleSet_eq_empty,
            ← pinnacleSet_prependMaxPerm ρ, hρ, ← peakSet_eq_empty_iff_pinnacleSet_eq_empty], hρ⟩
        · obtain ⟨ρ, hρ⟩ := hdrop_zero (π * Fin.revPerm)
            ((congrArg π (Fin.rev_zero m)).trans (hplast ▸ hπp))
          exact Or.inr ⟨ρ, by rwa [peakSet_eq_empty_iff_pinnacleSet_eq_empty,
            ← pinnacleSet_prependMaxPerm ρ, hρ, pinnacleSet_mul_revPerm,
            ← peakSet_eq_empty_iff_pinnacleSet_eq_empty],
            by dsimp only [f₂]; rw [hρ]; exact mul_revPerm_mul_revPerm π⟩
      · rintro (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩)
        · dsimp only [f₁]
          rwa [peakSet_eq_empty_iff_pinnacleSet_eq_empty, pinnacleSet_prependMaxPerm,
            ← peakSet_eq_empty_iff_pinnacleSet_eq_empty]
        · dsimp only [f₂]
          rwa [peakSet_eq_empty_iff_pinnacleSet_eq_empty, pinnacleSet_mul_revPerm,
            pinnacleSet_prependMaxPerm, ← peakSet_eq_empty_iff_pinnacleSet_eq_empty]
    change (E (m + 1)).card = 2 ^ (m + 1 - 1)
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₁_inj,
      Finset.card_image_of_injective _ hf₂_inj]
    have ih' : (E m).card = 2 ^ k := ih
    rw [ih']; dsimp [m]; ring

private def domSplitEquiv {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    Fin n ≃ Fin (m - 1) ⊕ Fin (n - m + 1) where
  toFun k := if hk : k.val < m - 1 then Sum.inl ⟨k.val, hk⟩
    else Sum.inr ⟨k.val - (m - 1), by omega⟩
  invFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨(m - 1) + j.val, by omega⟩)
  left_inv k := by
    dsimp only; split_ifs with hk
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp [Sum.elim_inr]; omega)
  right_inv := by
    rintro (i | j) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · split_ifs with hk
      · rfl
      · exact absurd i.isLt hk
    · split_ifs with hk
      · omega
      · congr 1; exact Fin.ext (by dsimp; omega)

private lemma card_subtype_finset_card (n k : ℕ) :
    Fintype.card {A : Finset (Fin n) // A.card = k} = n.choose k := by
  have himg : (Finset.univ : Finset {A : Finset (Fin n) // A.card = k}).image Subtype.val =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, Subtype.exists]
    exact ⟨fun ⟨_, hcard, heq⟩ ↦ heq ▸ hcard, fun hcard ↦ ⟨B, hcard, rfl⟩⟩
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ Subtype.val_injective, himg,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def splitAssemblePerm {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (t : {A : Finset (Fin n) // A.card = m - 1} ×
      Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - m + 1))) :
    Equiv.Perm (Fin n) :=
  let hAc : t.1.1ᶜ.card = n - m + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, t.1.2]; omega
  (domSplitEquiv hm hmn).trans
    ((Equiv.sumCongr t.2.1 t.2.2).trans (finsetSplitEquiv t.1.1 t.1.2 hAc))

private lemma splitAssemblePerm_apply_of_lt {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (t : {A : Finset (Fin n) // A.card = m - 1} ×
      Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - m + 1)))
    (k : Fin n) (hk : k.val < m - 1) :
    splitAssemblePerm hm hmn t k =
      t.1.1.orderEmbOfFin t.1.2 (t.2.1 ⟨k.val, hk⟩) := by
  have hdom : domSplitEquiv hm hmn k = Sum.inl ⟨k.val, hk⟩ := by simp [domSplitEquiv, hk]
  simp only [splitAssemblePerm, Equiv.trans_apply, hdom, Equiv.sumCongr_apply, Sum.map_inl,
    finsetSplitEquiv_inl]

private lemma splitAssemblePerm_apply_of_ge {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (t : {A : Finset (Fin n) // A.card = m - 1} ×
      Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - m + 1)))
    (k : Fin n) (hk : m - 1 ≤ k.val) (hAc : t.1.1ᶜ.card = n - m + 1) :
    splitAssemblePerm hm hmn t k =
      t.1.1ᶜ.orderEmbOfFin hAc (t.2.2 ⟨k.val - (m - 1), by omega⟩) := by
  have hnot : ¬ k.val < m - 1 := not_lt_of_ge hk
  have hdom : domSplitEquiv hm hmn k = Sum.inr ⟨k.val - (m - 1), by omega⟩ := by
    simp [domSplitEquiv, hnot]
  simp only [splitAssemblePerm, Equiv.trans_apply, hdom, Equiv.sumCongr_apply, Sum.map_inr,
    finsetSplitEquiv_inr]

private lemma splitAssemblePerm_bijective {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    Function.Bijective (splitAssemblePerm hm hmn) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨A₁, u₁, v₁⟩ ⟨A₂, u₂, v₂⟩ heq
    have hmem_iff : ∀ (t : {A : Finset (Fin n) // A.card = m - 1} ×
        Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - m + 1))) (x : Fin n),
        x ∈ t.1.1 ↔ ∃ i : Fin (m - 1), splitAssemblePerm hm hmn t ⟨i.val, by omega⟩ = x :=
      fun t x ↦ by
        refine ⟨fun hx ↦ ?_, ?_⟩
        · obtain ⟨k, rfl⟩ : x ∈ Set.range (t.1.1.orderEmbOfFin t.1.2) := by
            rwa [Finset.range_orderEmbOfFin]
          exact ⟨t.2.1.symm k, by rw [splitAssemblePerm_apply_of_lt hm hmn t
            ⟨(t.2.1.symm k).val, by omega⟩ (t.2.1.symm k).isLt, Fin.eta, t.2.1.apply_symm_apply]⟩
        · rintro ⟨i, rfl⟩
          rw [splitAssemblePerm_apply_of_lt hm hmn t ⟨i.val, by omega⟩ i.isLt]
          exact Finset.orderEmbOfFin_mem _ _ _
    have hA_eq : A₁ = A₂ := Subtype.ext <| Finset.ext fun x ↦ by
      rw [hmem_iff (A₁, u₁, v₁), hmem_iff (A₂, u₂, v₂), heq]
    subst hA_eq
    have hu_eq : u₁ = u₂ := Equiv.ext fun i ↦ (A₁.1.orderEmbOfFin A₁.2).injective <| by
      simpa only [splitAssemblePerm_apply_of_lt hm hmn _ ⟨i.val, by omega⟩ i.isLt, Fin.eta] using
        congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ ⟨i.val, by omega⟩) heq
    have hv_eq : v₁ = v₂ := Equiv.ext fun j ↦ by
      have hAc : A₁.1ᶜ.card = n - m + 1 := by rw [Finset.card_compl, Fintype.card_fin, A₁.2]; omega
      have h := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ ⟨(m - 1) + j.val, by omega⟩) heq
      have hge : m - 1 ≤ (⟨(m - 1) + j.val, by omega⟩ : Fin n).val := by dsimp; omega
      rw [splitAssemblePerm_apply_of_ge hm hmn _ _ hge hAc,
        splitAssemblePerm_apply_of_ge hm hmn _ _ hge hAc] at h
      simpa only [show (⟨(m - 1) + j.val - (m - 1), by omega⟩ : Fin (n - m + 1)) = j from
        Fin.ext (by dsimp; omega)] using (A₁.1ᶜ.orderEmbOfFin hAc).injective h
    rw [hu_eq, hv_eq]
  · rw [Fintype.card_prod, Fintype.card_prod, card_subtype_finset_card, Fintype.card_perm,
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      ← mul_assoc, ← (by omega : n - (m - 1) = n - m + 1)]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)

private lemma peakSet_left_eq_filter {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (t : {A : Finset (Fin n) // A.card = m - 1} ×
      Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - m + 1))) :
    peakSet t.2.1 = (peakSet (splitAssemblePerm hm hmn t)).filter (· ≤ m - 2) := by
  ext k; rw [mem_peakSet_iff, Finset.mem_filter, mem_peakSet_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨h1, h2, hlt1, hlt2⟩ := (Equiv.Perm.isPeakAt_iff t.2.1 i).mp hi
    have h2n : (⟨i.val, by omega⟩ : Fin n).val + 1 < n := by change i.val + 1 < n; omega
    refine ⟨⟨⟨i.val, by omega⟩, (Equiv.Perm.isPeakAt_iff _ _).mpr ⟨h1, h2n, ?_, ?_⟩, rfl⟩,
      by omega⟩
    · rw [splitAssemblePerm_apply_of_lt hm hmn t _ (by change i.val - 1 < m - 1; omega),
        splitAssemblePerm_apply_of_lt hm hmn t _ i.isLt, (t.1.1.orderEmbOfFin t.1.2).lt_iff_lt]
      exact hlt1
    · rw [splitAssemblePerm_apply_of_lt hm hmn t _ h2,
        splitAssemblePerm_apply_of_lt hm hmn t _ i.isLt, (t.1.1.orderEmbOfFin t.1.2).lt_iff_lt]
      exact hlt2
  · rintro ⟨⟨i', hi', rfl⟩, hle⟩
    obtain ⟨h1, _, hlt1, hlt2⟩ := (Equiv.Perm.isPeakAt_iff _ i').mp hi'
    have h2 : i'.val + 1 < m - 1 := by omega
    have hi_lt : i'.val < m - 1 := by omega
    rw [splitAssemblePerm_apply_of_lt hm hmn t _ (by change i'.val - 1 < m - 1; omega),
      splitAssemblePerm_apply_of_lt hm hmn t i' hi_lt,
      (t.1.1.orderEmbOfFin t.1.2).lt_iff_lt] at hlt1
    rw [splitAssemblePerm_apply_of_lt hm hmn t _ h2,
      splitAssemblePerm_apply_of_lt hm hmn t i' hi_lt,
      (t.1.1.orderEmbOfFin t.1.2).lt_iff_lt] at hlt2
    exact ⟨⟨i'.val, hi_lt⟩, (Equiv.Perm.isPeakAt_iff t.2.1 _).mpr ⟨h1, h2, hlt1, hlt2⟩, rfl⟩

private lemma peakSet_right_eq_empty_iff {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (t : {A : Finset (Fin n) // A.card = m - 1} ×
      Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - m + 1))) :
    peakSet t.2.2 = ∅ ↔ ∀ k ∈ peakSet (splitAssemblePerm hm hmn t), k ≤ m := by
  have hAc : t.1.1ᶜ.card = n - m + 1 := by rw [Finset.card_compl, Fintype.card_fin, t.1.2]; omega
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hv k hk
    by_contra hgt
    obtain ⟨i', hi', rfl⟩ := (mem_peakSet_iff _).mp hk
    obtain ⟨_, _, hlt1, hlt2⟩ := (Equiv.Perm.isPeakAt_iff _ i').mp hi'
    have hj2 : i'.val - (m - 1) + 1 < n - m + 1 := by omega
    rw [splitAssemblePerm_apply_of_ge hm hmn t _ (by change m - 1 ≤ i'.val - 1; omega) hAc,
      splitAssemblePerm_apply_of_ge hm hmn t i' (by omega) hAc,
      (t.1.1ᶜ.orderEmbOfFin hAc).lt_iff_lt] at hlt1
    rw [splitAssemblePerm_apply_of_ge hm hmn t _ (by change m - 1 ≤ i'.val + 1; omega) hAc,
      splitAssemblePerm_apply_of_ge hm hmn t i' (by omega) hAc,
      (t.1.1ᶜ.orderEmbOfFin hAc).lt_iff_lt] at hlt2
    let j : Fin (n - m + 1) := ⟨i'.val - (m - 1), by omega⟩
    have hjl : (⟨i'.val - 1 - (m - 1), by omega⟩ : Fin (n - m + 1)) =
        ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := Fin.ext (by dsimp [j]; omega)
    have hjr : (⟨i'.val + 1 - (m - 1), by omega⟩ : Fin (n - m + 1)) = ⟨j.val + 1, hj2⟩ :=
      Fin.ext (by dsimp [j]; omega)
    rw [hjl] at hlt1; rw [hjr] at hlt2
    exact hv (j.val + 1)
      ((mem_peakSet_iff t.2.2).mpr ⟨j, ⟨by dsimp [j]; omega, hj2, hlt1, hlt2⟩, rfl⟩)
  · intro hle r hr
    obtain ⟨j, hj, rfl⟩ := (mem_peakSet_iff t.2.2).mp hr
    obtain ⟨hj1, hj2, hlt1, hlt2⟩ := (Equiv.Perm.isPeakAt_iff t.2.2 j).mp hj
    have hi1 : 0 < (⟨(m - 1) + j.val, by omega⟩ : Fin n).val := by change 0 < (m - 1) + j.val; omega
    have hi2 : (⟨(m - 1) + j.val, by omega⟩ : Fin n).val + 1 < n := by
      change (m - 1) + j.val + 1 < n; omega
    have hp : (splitAssemblePerm hm hmn t).IsPeakAt ⟨(m - 1) + j.val, by omega⟩ := by
      have hjm : (⟨(m - 1) + j.val - (m - 1), by omega⟩ : Fin (n - m + 1)) = j :=
        Fin.ext (by dsimp; omega)
      refine (Equiv.Perm.isPeakAt_iff _ _).mpr ⟨hi1, hi2, ?_, ?_⟩
      · rw [splitAssemblePerm_apply_of_ge hm hmn t _ (by change m - 1 ≤ (m - 1) + j.val - 1; omega)
            hAc,
          splitAssemblePerm_apply_of_ge hm hmn t _ (by change m - 1 ≤ (m - 1) + j.val; omega) hAc,
          (t.1.1ᶜ.orderEmbOfFin hAc).lt_iff_lt,
          show (⟨(m - 1) + j.val - 1 - (m - 1), by omega⟩ : Fin (n - m + 1)) =
            ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ from Fin.ext (by dsimp; omega),
          hjm]
        exact hlt1
      · rw [splitAssemblePerm_apply_of_ge hm hmn t _ (by change m - 1 ≤ (m - 1) + j.val + 1; omega)
            hAc,
          splitAssemblePerm_apply_of_ge hm hmn t _ (by change m - 1 ≤ (m - 1) + j.val; omega) hAc,
          (t.1.1ᶜ.orderEmbOfFin hAc).lt_iff_lt,
          show (⟨(m - 1) + j.val + 1 - (m - 1), by omega⟩ : Fin (n - m + 1)) = ⟨j.val + 1, hj2⟩
            from Fin.ext (by dsimp; omega), hjm]
        exact hlt2
    have hk_le := hle ((m - 1) + j.val + 1) ((mem_peakSet_iff _).mpr ⟨_, hp, rfl⟩)
    omega

private lemma peakSet_splitAssemblePerm_iff {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {S' : Finset ℕ} (hS' : S' ⊆ Finset.Icc 2 (m - 2))
    (t : {A : Finset (Fin n) // A.card = m - 1} ×
      Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - m + 1))) :
    (peakSet t.2.1 = S' ∧ peakSet t.2.2 = ∅) ↔
      (peakSet (splitAssemblePerm hm hmn t) = S' ∨
        peakSet (splitAssemblePerm hm hmn t) = insert (m - 1) S' ∨
        peakSet (splitAssemblePerm hm hmn t) = insert m S') := by
  rw [peakSet_left_eq_filter hm hmn t, peakSet_right_eq_empty_iff hm hmn t]
  set pk := peakSet (splitAssemblePerm hm hmn t)
  have hno_consec : ∀ k ∈ pk, k + 1 ∉ pk := fun _ hk ↦
    not_mem_peakSet_add_one (splitAssemblePerm hm hmn t) hk
  constructor
  · rintro ⟨hfilt, hle⟩
    by_cases hm1 : m - 1 ∈ pk
    · have hm_not : m ∉ pk := by
        have heq : (m - 1) + 1 = m := by omega
        rw [← heq]; exact hno_consec (m - 1) hm1
      refine Or.inr (Or.inl (Finset.ext fun x ↦ ?_))
      rw [Finset.mem_insert, ← hfilt, Finset.mem_filter]
      exact ⟨fun hx ↦ if hx1 : x = m - 1 then Or.inl hx1 else
        Or.inr ⟨hx, by have := hle x hx; have : x ≠ m := fun h ↦ hm_not (h ▸ hx); omega⟩,
        fun h ↦ h.elim (· ▸ hm1) And.left⟩
    · by_cases hm0 : m ∈ pk
      · refine Or.inr (Or.inr (Finset.ext fun x ↦ ?_))
        rw [Finset.mem_insert, ← hfilt, Finset.mem_filter]
        exact ⟨fun hx ↦ if hxm : x = m then Or.inl hxm else
          Or.inr ⟨hx, by have := hle x hx; have : x ≠ m - 1 := fun h ↦ hm1 (h ▸ hx); omega⟩,
          fun h ↦ h.elim (· ▸ hm0) And.left⟩
      · refine Or.inl (Finset.ext fun x ↦ ?_)
        rw [← hfilt, Finset.mem_filter]
        refine ⟨fun hx ↦ ⟨hx, ?_⟩, And.left⟩
        have := hle x hx
        have : x ≠ m - 1 := fun h ↦ hm1 (h ▸ hx)
        have : x ≠ m := fun h ↦ hm0 (h ▸ hx)
        omega
  · have hS'_filt : S'.filter (· ≤ m - 2) = S' :=
      Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_Icc.mp (hS' hx)).2
    have hS'_le : ∀ k ∈ S', k ≤ m := fun k hk ↦ by have := (Finset.mem_Icc.mp (hS' hk)).2; omega
    have hnot1 : ¬ (m - 1 ≤ m - 2) := by omega
    have hnot2 : ¬ (m ≤ m - 2) := by omega
    rintro (h | h | h) <;> rw [h]
    · exact ⟨hS'_filt, hS'_le⟩
    · exact ⟨by simp only [Finset.filter_insert, hnot1, ↓reduceIte, hS'_filt], fun k hk ↦
        (Finset.mem_insert.mp hk).elim (fun h ↦ by omega) (hS'_le k)⟩
    · exact ⟨by simp only [Finset.filter_insert, hnot2, ↓reduceIte, hS'_filt], fun k hk ↦
        (Finset.mem_insert.mp hk).elim (fun h ↦ by omega) (hS'_le k)⟩

/-- Three-term Billey–Burdzy–Sagan splitting identity: for `2 ≤ m ≤ n` and `S' ⊆ [2, m - 2]`,
`n.choose (m - 1) * peakPermCount S' (m - 1) * 2 ^ (n - m)` equals the sum of `peakPermCount T n`
over `T ∈ {S', insert (m - 1) S', insert m S'}`. -/
theorem peakPermCount_split {m n : ℕ} {S' : Finset ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hS' : S' ⊆ Finset.Icc 2 (m - 2)) :
    n.choose (m - 1) * peakPermCount S' (m - 1) * 2 ^ (n - m) =
      peakPermCount S' n + peakPermCount (insert (m - 1) S') n + peakPermCount (insert m S') n := by
  let e := Equiv.ofBijective (splitAssemblePerm hm hmn) (splitAssemblePerm_bijective hm hmn)
  let Aset : Finset {A : Finset (Fin n) // A.card = m - 1} := Finset.univ
  let Uset : Finset (Equiv.Perm (Fin (m - 1))) := Finset.univ.filter (fun u ↦ peakSet u = S')
  let Vset : Finset (Equiv.Perm (Fin (n - m + 1))) := Finset.univ.filter (fun v ↦ peakSet v = ∅)
  let P₁ : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun π ↦ peakSet π = S')
  let P₂ : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun π ↦ peakSet π = insert (m - 1) S')
  let P₃ : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun π ↦ peakSet π = insert m S')
  have hm1_not : m - 1 ∉ S' := fun h ↦ by have := (Finset.mem_Icc.mp (hS' h)).2; omega
  have hm_not : m ∉ S' := fun h ↦ by have := (Finset.mem_Icc.mp (hS' h)).2; omega
  have hne12 : S' ≠ insert (m - 1) S' := fun h ↦ hm1_not (h.symm ▸ Finset.mem_insert_self _ _)
  have hne13 : S' ≠ insert m S' := fun h ↦ hm_not (h.symm ▸ Finset.mem_insert_self _ _)
  have hne23 : insert (m - 1) S' ≠ insert m S' := fun h ↦
    (Finset.mem_insert.mp (h.symm ▸ Finset.mem_insert_self m S')).elim (by omega) hm_not
  have hd12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne12 ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hd13 : Disjoint P₁ P₃ := Finset.disjoint_left.mpr fun _ h₁ h₃ ↦
    hne13 ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₃).2)
  have hd23 : Disjoint P₂ P₃ := Finset.disjoint_left.mpr fun _ h₂ h₃ ↦
    hne23 ((Finset.mem_filter.mp h₂).2.symm.trans (Finset.mem_filter.mp h₃).2)
  have himg : (Aset ×ˢ (Uset ×ˢ Vset)).map e.toEmbedding = (P₁ ∪ P₂) ∪ P₃ := by
    ext π; rw [Finset.mem_map_equiv]
    simp only [Aset, Uset, Vset, P₁, P₂, P₃, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter, Finset.mem_union]
    have hiff := peakSet_splitAssemblePerm_iff hm hmn hS' (e.symm π)
    have happ : splitAssemblePerm hm hmn (e.symm π) = π := e.apply_symm_apply π
    rw [happ] at hiff; tauto
  have hcard_map : ((Aset ×ˢ (Uset ×ˢ Vset)).map e.toEmbedding).card =
      P₁.card + P₂.card + P₃.card := by
    rw [himg, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12]
  rw [Finset.card_map, Finset.card_product, Finset.card_product, Finset.card_univ,
    card_subtype_finset_card] at hcard_map
  have hv := peakPermCount_empty (by omega : 1 ≤ n - m + 1)
  rw [peakPermCount_def, (by omega : n - m + 1 - 1 = n - m)] at hv
  rw [hv, ← mul_assoc] at hcard_map
  exact hcard_map

end PeakPermCount

/-! ### The Billey–Burdzy–Sagan peak polynomial -/

section PeakPolynomial

private lemma peakPoly_shift_card {S : Finset ℕ} (hne : S.Nonempty)
    (hadm : (∀ x ∈ S, 2 ≤ x) ∧ (∀ k ∈ S, k + 1 ∉ S)) :
    (insert (S.max' hne - 1) (S.erase (S.max' hne))).card = S.card := by
  have hm_mem : S.max' hne ∈ S := Finset.max'_mem S hne
  have hm2 : 2 ≤ S.max' hne := hadm.1 _ hm_mem
  have hnot_mem : S.max' hne - 1 ∉ S.erase (S.max' hne) := fun h ↦
    hadm.2 _ (Finset.mem_of_mem_erase h) (by rwa [Nat.sub_add_cancel (by omega)])
  rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_erase_of_mem hm_mem,
    Nat.sub_add_cancel hne.card_pos]

private lemma peakPoly_shift_sup_lt {S : Finset ℕ} (hne : S.Nonempty)
    (hadm : (∀ x ∈ S, 2 ≤ x) ∧ (∀ k ∈ S, k + 1 ∉ S)) :
    (insert (S.max' hne - 1) (S.erase (S.max' hne))).sup id < S.sup id := by
  have hm_mem : S.max' hne ∈ S := Finset.max'_mem S hne
  have hm2 : 2 ≤ S.max' hne := hadm.1 _ hm_mem
  have hle : (insert (S.max' hne - 1) (S.erase (S.max' hne))).sup id ≤ S.max' hne - 1 := by
    refine Finset.sup_le fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · have hxle : x ≤ S.max' hne := Finset.le_max' S x (Finset.mem_of_mem_erase hx')
      have hxne : x ≠ S.max' hne := Finset.ne_of_mem_erase hx'
      change x ≤ S.max' hne - 1; omega
  have hsup : S.max' hne ≤ S.sup id := Finset.le_sup (f := id) hm_mem
  omega

/-- The Billey–Burdzy–Sagan peak polynomial `p(S; X) : Polynomial ℚ` associated to a finite set
`S : Finset ℕ` (depending solely on `S`), defined recursively via descending Pochhammer
polynomials. -/
noncomputable def peakPoly (S : Finset ℕ) : Polynomial ℚ :=
  if hne : S.Nonempty then
    if (∀ x ∈ S, 2 ≤ x) ∧ (∀ k ∈ S, k + 1 ∉ S) then
      Polynomial.C ((((S.max' hne - 1).factorial : ℚ)⁻¹ *
          (peakPermCount (S.erase (S.max' hne)) (S.max' hne - 1) : ℚ) *
          ((2 : ℚ)⁻¹) ^ (S.max' hne - S.card - 1))) * descPochhammer ℚ (S.max' hne - 1) -
        2 * peakPoly (S.erase (S.max' hne)) -
        peakPoly (insert (S.max' hne - 1) (S.erase (S.max' hne)))
    else 0
  else 1
termination_by (S.card, S.sup id)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem (Finset.max'_mem S hne))
  · rename_i hadm
    rw [peakPoly_shift_card hne hadm]
    exact Prod.Lex.right _ (peakPoly_shift_sup_lt hne hadm)

theorem peakPoly_def (S : Finset ℕ) :
    peakPoly S =
      if hne : S.Nonempty then
        if (∀ x ∈ S, 2 ≤ x) ∧ (∀ k ∈ S, k + 1 ∉ S) then
          Polynomial.C ((((S.max' hne - 1).factorial : ℚ)⁻¹ *
              (peakPermCount (S.erase (S.max' hne)) (S.max' hne - 1) : ℚ) *
              ((2 : ℚ)⁻¹) ^ (S.max' hne - S.card - 1))) * descPochhammer ℚ (S.max' hne - 1) -
            2 * peakPoly (S.erase (S.max' hne)) -
            peakPoly (insert (S.max' hne - 1) (S.erase (S.max' hne)))
        else 0
      else 1 := by
  rw [peakPoly]

/-- The peak polynomial of the empty set is `1`. -/
@[simp, grind =] theorem peakPoly_empty : peakPoly ∅ = 1 := by rw [peakPoly_def]; simp

/-- When `S` is nonempty and either contains an element `< 2` or two consecutive integers, its
peak polynomial is `0`. -/
theorem peakPoly_eq_zero_of_not_admissible {S : Finset ℕ} (hne : S.Nonempty)
    (h : ¬ ((∀ x ∈ S, 2 ≤ x) ∧ (∀ k ∈ S, k + 1 ∉ S))) : peakPoly S = 0 := by
  rw [peakPoly_def]; split_ifs; rfl

/-- Recursive unfolding of `peakPoly S` for a nonempty finset `S` in `[2, ∞)` without consecutive
elements. -/
theorem peakPoly_of_admissible {S : Finset ℕ} (hne : S.Nonempty)
    (hadm : (∀ x ∈ S, 2 ≤ x) ∧ (∀ k ∈ S, k + 1 ∉ S)) :
    peakPoly S =
      Polynomial.C ((((S.max' hne - 1).factorial : ℚ)⁻¹ *
          (peakPermCount (S.erase (S.max' hne)) (S.max' hne - 1) : ℚ) *
          ((2 : ℚ)⁻¹) ^ (S.max' hne - S.card - 1))) * descPochhammer ℚ (S.max' hne - 1) -
        2 * peakPoly (S.erase (S.max' hne)) -
        peakPoly (insert (S.max' hne - 1) (S.erase (S.max' hne))) := by
  rw [peakPoly_def]; split_ifs; rfl

/-- Concrete evaluation `peakPoly {2} = X - 2`. -/
theorem peakPoly_singleton_two : peakPoly {2} = Polynomial.X - 2 := by
  have hne : ({2} : Finset ℕ).Nonempty := Finset.singleton_nonempty 2
  rw [peakPoly_of_admissible hne (by decide)]
  simp only [Finset.max'_singleton 2, Finset.erase_singleton 2, Finset.card_singleton,
    Nat.reduceSub, Nat.factorial_one, Nat.cast_one, inv_one, peakPermCount_empty le_rfl, one_mul,
    pow_zero, map_one, descPochhammer_one, peakPoly_empty, mul_one]
  change Polynomial.X - 2 - peakPoly {1} = Polynomial.X - 2
  rw [peakPoly_eq_zero_of_not_admissible (Finset.singleton_nonempty 1) (by decide), sub_zero]

private lemma card_add_one_le_max'_of_admissible {S : Finset ℕ} (hne : S.Nonempty)
    (h2 : ∀ x ∈ S, 2 ≤ x) : S.card + 1 ≤ S.max' hne := by
  have hle := Finset.card_le_card (s := S) (t := Finset.Icc 2 (S.max' hne)) fun x hx ↦
    Finset.mem_Icc.mpr ⟨h2 x hx, Finset.le_max' S x hx⟩
  have hm2 : 2 ≤ S.max' hne := h2 _ (Finset.max'_mem S hne)
  rw [Nat.card_Icc] at hle; omega

private lemma peakPermCount_eq_peakPoly_aux :
    ∀ (c u : ℕ) {S : Finset ℕ}, S.card = c → S.sup id = u →
      ∀ {n : ℕ}, 1 ≤ n → S ⊆ Finset.Icc 2 n →
        (peakPermCount S n : ℚ) = (peakPoly S).eval (n : ℚ) * (2 : ℚ) ^ (n - S.card - 1) := by
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih_card =>
    intro u; induction u using Nat.strong_induction_on with
    | ind u ih_sup =>
      intro S hcard hsup n hn hS
      by_cases hne : S.Nonempty
      · have h2 : ∀ x ∈ S, 2 ≤ x := fun x hx ↦ (Finset.mem_Icc.mp (hS hx)).1
        by_cases hno : ∀ k ∈ S, k + 1 ∉ S
        · have hadm : (∀ x ∈ S, 2 ≤ x) ∧ (∀ k ∈ S, k + 1 ∉ S) := ⟨h2, hno⟩
          set m := S.max' hne; set S' := S.erase m
          have hm_mem : m ∈ S := Finset.max'_mem S hne
          have hm2 : 2 ≤ m := h2 m hm_mem
          have hmn : m ≤ n := (Finset.mem_Icc.mp (hS hm_mem)).2
          have hcm : S.card + 1 ≤ m := card_add_one_le_max'_of_admissible hne h2
          have hS'_sub_m : S' ⊆ Finset.Icc 2 (m - 2) := fun x hx ↦ by
            have hxS := Finset.mem_of_mem_erase hx
            have hxne : x ≠ m := Finset.ne_of_mem_erase hx
            have hxne1 : x ≠ m - 1 := fun heq ↦
              hno (m - 1) (heq ▸ hxS) (by rwa [Nat.sub_add_cancel (by omega)])
            have hxle := Finset.le_max' S x hxS
            exact Finset.mem_Icc.mpr ⟨h2 x hxS, by omega⟩
          have hS'_sub_n : S' ⊆ Finset.Icc 2 n :=
            hS'_sub_m.trans (Finset.Icc_subset_Icc_right (by omega))
          have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hm_mem
          have ihS' : (peakPermCount S' n : ℚ) =
              (2 * (peakPoly S').eval (n : ℚ)) * (2 : ℚ) ^ (n - S.card - 1) := by
            rw [ih_card S'.card (hcard ▸ Finset.card_erase_lt_of_mem hm_mem) (S'.sup id) rfl rfl hn
              hS'_sub_n, (by have := hne.card_pos; omega : n - S'.card - 1 = (n - S.card - 1) + 1),
              pow_succ]
            ring
          set T := insert (m - 1) S'
          have hT_eq : (peakPermCount T n : ℚ) =
              (peakPoly T).eval (n : ℚ) * (2 : ℚ) ^ (n - S.card - 1) := by
            by_cases hm_eq2 : m = 2
            · have hS'_empty : S' = ∅ :=
                Finset.subset_empty.mp (hS'_sub_m.trans (by rw [hm_eq2]; decide))
              have hT1 : T = {1} := by dsimp [T]; rw [hm_eq2, hS'_empty]; rfl
              have hcnt0 : peakPermCount {1} n = 0 := peakPermCount_eq_zero_of_not_subset fun hsub ↦
                by have := (Finset.mem_Icc.mp (hsub (Finset.mem_singleton_self 1))).1; omega
              rw [hT1, hcnt0, peakPoly_eq_zero_of_not_admissible (Finset.singleton_nonempty 1)
                (by decide), Polynomial.eval_zero, zero_mul, Nat.cast_zero]
            · have hT_card : T.card = S.card := peakPoly_shift_card hne hadm
              have hT_sub : T ⊆ Finset.Icc 2 n := fun x hx ↦
                (Finset.mem_insert.mp hx).elim (fun h ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                  (fun hx' ↦ hS'_sub_n hx')
              rw [ih_sup (T.sup id) (hsup ▸ peakPoly_shift_sup_lt hne hadm) (hT_card.trans hcard)
                rfl hn hT_sub, hT_card]
          have hsplit : (n.choose (m - 1) : ℚ) * (peakPermCount S' (m - 1) : ℚ) *
              (2 : ℚ) ^ (n - m) =
              (peakPermCount S' n : ℚ) + (peakPermCount T n : ℚ) + (peakPermCount S n : ℚ) := by
            have hs := peakPermCount_split hm2 hmn hS'_sub_m
            rw [Finset.insert_erase hm_mem] at hs; exact_mod_cast hs
          have hpoch : (((m - 1).factorial : ℚ)⁻¹ * (descPochhammer ℚ (m - 1)).eval (n : ℚ)) =
              (n.choose (m - 1) : ℚ) := by
            rw [Nat.cast_choose_eq_descPochhammer_div ℚ n (m - 1), div_eq_inv_mul]
          have hpow : ((2 : ℚ)⁻¹) ^ (m - S.card - 1) * (2 : ℚ) ^ (n - S.card - 1) =
              (2 : ℚ) ^ (n - m) := by
            rw [(by have := hne.card_pos; omega : n - S.card - 1 = (m - S.card - 1) + (n - m)),
              pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
          rw [peakPoly_of_admissible hne hadm]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_ofNat]
          have hterm1 : ((m - 1).factorial : ℚ)⁻¹ * (peakPermCount S' (m - 1) : ℚ) *
              ((2 : ℚ)⁻¹) ^ (m - S.card - 1) * (descPochhammer ℚ (m - 1)).eval (n : ℚ) *
              (2 : ℚ) ^ (n - S.card - 1) =
              (n.choose (m - 1) : ℚ) * (peakPermCount S' (m - 1) : ℚ) * (2 : ℚ) ^ (n - m) := by
            rw [show ((m - 1).factorial : ℚ)⁻¹ * (peakPermCount S' (m - 1) : ℚ) *
                ((2 : ℚ)⁻¹) ^ (m - S.card - 1) * (descPochhammer ℚ (m - 1)).eval (n : ℚ) *
                (2 : ℚ) ^ (n - S.card - 1) =
                (((m - 1).factorial : ℚ)⁻¹ * (descPochhammer ℚ (m - 1)).eval (n : ℚ)) *
                (peakPermCount S' (m - 1) : ℚ) *
                (((2 : ℚ)⁻¹) ^ (m - S.card - 1) * (2 : ℚ) ^ (n - S.card - 1)) by ring, hpoch, hpow]
          linarith [hsplit, hterm1, ihS', hT_eq]
        · push Not at hno; obtain ⟨k, hk, hk1⟩ := hno
          rw [peakPermCount_eq_zero_of_consec (n := n) hk hk1,
            peakPoly_eq_zero_of_not_admissible hne fun ⟨_, h⟩ ↦ h k hk hk1,
            Polynomial.eval_zero, zero_mul, Nat.cast_zero]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, peakPermCount_empty hn, peakPoly_empty,
          Polynomial.eval_one, one_mul, Finset.card_empty, Nat.sub_zero, Nat.cast_pow,
          Nat.cast_ofNat]

/-- Billey–Burdzy–Sagan peak polynomial formula: for every `1 ≤ n` and `S ⊆ [2, n]`,
`#{π : Equiv.Perm (Fin n) | peakSet π = S} = (peakPoly S).eval n * 2 ^ (n - #S - 1)`. -/
theorem card_perm_peakSet_eq_peakPoly {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ⊆ Finset.Icc 2 n) :
    (#{π : Equiv.Perm (Fin n) | peakSet π = S} : ℚ) =
      (peakPoly S).eval (n : ℚ) * (2 : ℚ) ^ (n - S.card - 1) :=
  peakPermCount_eq_peakPoly_aux S.card (S.sup id) rfl rfl hn hS

/-- Existential form of the Billey–Burdzy–Sagan peak polynomial theorem: for every `S : Finset ℕ`,
there exists a polynomial `p : Polynomial ℚ` depending only on `S` such that
`#{π : Equiv.Perm (Fin n) | peakSet π = S} = p.eval n * 2 ^ (n - #S - 1)` whenever `1 ≤ n` and
`S ⊆ [2, n]`. -/
theorem exists_peakPoly (S : Finset ℕ) :
    ∃ p : Polynomial ℚ, ∀ n : ℕ, 1 ≤ n → S ⊆ Finset.Icc 2 n →
      (#{π : Equiv.Perm (Fin n) | peakSet π = S} : ℚ) =
        p.eval (n : ℚ) * (2 : ℚ) ^ (n - S.card - 1) :=
  ⟨peakPoly S, fun _ hn hS ↦ card_perm_peakSet_eq_peakPoly hn hS⟩

/-- Whenever `1 ≤ n`, `S ⊆ [2, n - 1]`, and `S` has no consecutive elements, `(peakPoly S).eval n`
is strictly positive. -/
theorem peakPoly_eval_pos {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ⊆ Finset.Icc 2 (n - 1)) (hno : ∀ k ∈ S, k + 1 ∉ S) :
    0 < (peakPoly S).eval (n : ℚ) := by
  obtain ⟨π, hπ⟩ := (exists_perm_peakSet_iff hS).mpr hno
  have hmem : π ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ peakSet σ = S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ⟩
  have hcard_pos : (0 : ℚ) < (#{σ : Equiv.Perm (Fin n) | peakSet σ = S} : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨π, hmem⟩)
  rw [card_perm_peakSet_eq_peakPoly hn (hS.trans (Finset.Icc_subset_Icc_right (Nat.sub_le n 1)))]
    at hcard_pos
  exact pos_of_mul_pos_left hcard_pos (by positivity)

/-- Every finset `S ⊆ [2, ∞)` without consecutive elements has a nonzero peak polynomial
`peakPoly S ≠ 0`. -/
theorem peakPoly_ne_zero {S : Finset ℕ}
    (h2 : ∀ x ∈ S, 2 ≤ x) (hno : ∀ k ∈ S, k + 1 ∉ S) :
    peakPoly S ≠ 0 := fun hzero ↦ by
  let n : ℕ := S.sup id + 2
  have hS : S ⊆ Finset.Icc 2 (n - 1) := fun x hx ↦ Finset.mem_Icc.mpr
    ⟨h2 x hx, by have : x ≤ S.sup id := Finset.le_sup (f := id) hx; dsimp [n]; omega⟩
  have hpos := peakPoly_eval_pos (by dsimp [n]; omega) hS hno
  rw [hzero, Polynomial.eval_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Multi-peak non-vacuity benchmark on `S = {2, 4}` and `n = 5` (alternating permutations in
`Equiv.Perm (Fin 5)` with Euler zigzag count `16 = 4 * 2 ^ 2`). -/
theorem peakPoly_two_four_benchmark :
    #{π : Equiv.Perm (Fin 5) | peakSet π = {2, 4}} = 16 ∧
      (peakPoly {2, 4}).eval (5 : ℚ) = 4 := by
  have hcnt : #{π : Equiv.Perm (Fin 5) | peakSet π = {2, 4}} = 16 := by decide
  have heq := card_perm_peakSet_eq_peakPoly (n := 5) (S := {2, 4}) (by decide) (by decide)
  have hcard : ({2, 4} : Finset ℕ).card = 2 := by decide
  rw [hcnt, hcard] at heq; norm_num at heq
  exact ⟨hcnt, by linarith⟩

end PeakPolynomial

end Papers.arxiv_2105_10388
