module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01060.TwoQueryErrorDist
public import Papers.arxiv_2111_01060.TwoQueryGap

/-!
# Two-Query Deletion Pair Anti-Concentration (Section 3.1, Lemma 3 Item 2)

This module re-exports the 2-query deletion distribution (`TwoQueryErrorDist`) and gap
concentration bound (`TwoQueryGap`) and proves Lemma 3 Item 2 (pair anti-concentration) from
Section 3.1 of Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu, *Exponential Lower Bounds for
Locally Decodable and Correctable Codes for Insertions and Deletions* (`arXiv:2111.01060`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01060.twoQueryAntiConcConst`: Pair anti-concentration constant
  `c'(δ) = 64 / δ ^ 2`.
* `Papers.arxiv_2111_01060.twoQueryDelPMF_prob_delPreimage_pair_eq_le`:
  For `0 < δ ≤ 1`, `k₁ < k₂ < m`, and any `p₁, p₂ : Fin (2 * m)`,
  `Pr[|D| ≤ m ∧ delPreimage D k₁ = p₁ ∧ delPreimage D k₂ = p₂] ≤ c'(δ) / (m * (k₂ - k₁))`.

## Source correspondence

* Lemma 3, Item 2 (`\label{lem:distribution}`, `2querylb.tex:47, 63-80`) ↔
  `twoQueryAntiConcConst`, `twoQueryDelPMF_prob_delPreimage_pair_eq_le`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

private theorem card_inter_add_compl_inter {α : Type*} [DecidableEq α] [Fintype α]
    (D S : Finset α) :
    (D ∩ S).card + (Dᶜ ∩ S).card = S.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto

private theorem card_fin_filter_eq {N : ℕ} {P : ℕ → Prop} [DecidablePred P] {s : Finset ℕ}
    (hs : ∀ x ∈ s, x < N) (hiff : ∀ x, x ∈ s ↔ P x) :
    (Finset.univ.filter fun j : Fin N ↦ P j.1).card = s.card := by
  refine Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ (hiff j.1).mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun x hx ↦ ⟨⟨x, hs x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff x).mp hx⟩, rfl⟩)

private theorem card_Ioo_fin_eq {N : ℕ} (a b : Fin N) :
    (Finset.Ioo a b).card = b.1 - a.1 - 1 := by
  calc
    (Finset.Ioo a b).card = (Finset.Ioo a.1 b.1).card := by
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun _ hj ↦ Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hj).1, (Finset.mem_Ioo.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, lt_trans (Finset.mem_Ioo.mp hx).2 b.2⟩,
          Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hx).1, (Finset.mem_Ioo.mp hx).2⟩, rfl⟩)
    _ = b.1 - a.1 - 1 := Nat.card_Ioo a.1 b.1

private theorem indepDelWeight_eq_prod {N : ℕ} (p : Fin N → ℝ) (D : Finset (Fin N)) :
    indepDelWeight p D = ∏ j : Fin N, if j ∈ D then p j else 1 - p j := by
  classical
  let w (j : Fin N) (b : Bool) : ℝ := if decide (j ∈ D) = b then 1 else 0
  have hprod : ∀ D' : Finset (Fin N),
      (∏ j : Fin N, w j (decide (j ∈ D'))) = if D' = D then 1 else 0 := fun D' ↦ by
    by_cases hD : D' = D
    · subst hD; simp [w]
    · simp only [hD, ↓reduceIte]
      have hex : ∃ j : Fin N, decide (j ∈ D) ≠ decide (j ∈ D') := by
        by_contra hall; push Not at hall; apply hD; ext j
        simpa using congrArg (· = true) (hall j).symm
      rcases hex with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [w, hj₀])
  have hs := sum_indepDelWeight_mul_prod p w
  simp only [hprod, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    at hs
  rw [hs]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ D <;> simp [w, hj]

private theorem continuous_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_finset_prod_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_indepDelWeight_const (N : ℕ) (D : Finset (Fin N)) :
    Continuous (fun β : ℝ ↦ indepDelWeight (fun _ ↦ β) D) := by
  simp_rw [indepDelWeight_eq_prod]
  exact continuous_finset_prod_local Finset.univ fun j _ ↦ by
    by_cases hj : j ∈ D <;> simp only [hj, ↓reduceIte]
    · exact continuous_id
    · exact continuous_const.sub continuous_id

private theorem indepDelWeight_const_map {N : ℕ} (τ : Equiv.Perm (Fin N)) (β : ℝ)
    (D : Finset (Fin N)) :
    indepDelWeight (fun _ ↦ β) (D.map τ.toEmbedding) = indepDelWeight (fun _ ↦ β) D := by
  simp_rw [indepDelWeight_eq_prod]
  rw [← Equiv.prod_comp τ]
  refine Finset.prod_congr rfl fun j _ ↦ by simp

private theorem card_stop_filter_le_one {M N : ℕ} (f : Fin M ↪o Fin N) (D : Finset (Fin N))
    (k : ℕ) {P : Fin M → Prop} [DecidablePred P]
    (hP : ∀ m, P m → f m ∉ D ∧ (Dᶜ ∩ Finset.Iio (f m)).card = k) :
    (Finset.univ.filter P).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  obtain ⟨hm1_not, hcard1⟩ := hP m₁ (Finset.mem_filter.mp hm₁).2
  obtain ⟨hm2_not, hcard2⟩ := hP m₂ (Finset.mem_filter.mp hm₂).2
  by_contra hne
  have hlt_sub : ∀ {a b : Fin N}, a < b → a ∉ D →
      (Dᶜ ∩ Finset.Iio a).card < (Dᶜ ∩ Finset.Iio b).card := fun hab ha_not ↦
    Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun x hx ↦
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
            Finset.mem_Iio.mpr ((Finset.mem_Iio.mp (Finset.mem_inter.mp hx).2).trans hab)⟩).mpr
        ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr ha_not, Finset.mem_Iio.mpr hab⟩,
          fun h ↦ (Finset.mem_Iio.mp (Finset.mem_inter.mp h).2).ne rfl⟩)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hlt_sub (f.strictMono hlt) hm1_not; omega
  · have := hlt_sub (f.strictMono hlt) hm2_not; omega

/-! ### Lemma 3, Item 2: pair anti-concentration -/

/-- Pair anti-concentration constant `c'(δ) = 64 / δ^2`. -/
noncomputable def twoQueryAntiConcConst (δ : ℝ) : ℝ :=
  64 / δ ^ 2

theorem twoQueryAntiConcConst_def (δ : ℝ) :
    twoQueryAntiConcConst δ = 64 / δ ^ 2 := by
  rfl

theorem twoQueryAntiConcConst_pos {δ : ℝ} (hδ0 : 0 < δ) :
    0 < twoQueryAntiConcConst δ := by
  dsimp only [twoQueryAntiConcConst]; positivity

private theorem expect_indepDel_notMem_and {N : ℕ} (x : Fin N) (S : Finset (Fin N))
    (hx : x ∉ S) (k : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∑ D₁ : Finset (Fin N),
      (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
        if x ∉ D₁ ∧ (D₁ᶜ ∩ S).card = k then 1 else 0) =
      (1 - β) * ∑ D₁ : Finset (Fin N),
        (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
          if (D₁ᶜ ∩ S).card = k then 1 else 0 := by
  classical
  let g₁ (A : Finset (Fin N)) : ℝ := if x ∉ A then 1 else 0
  let g₂ (B : Finset (Fin N)) : ℝ := if (S \ B).card = k then 1 else 0
  have hsub : ∀ D₁ : Finset (Fin N), D₁ᶜ ∩ S = S \ (D₁ ∩ ({x} : Finset (Fin N))ᶜ) := fun D₁ ↦ by
    ext j; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun h ↦ h1 h.1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 ⟨h, fun he ↦ hx (he ▸ h1)⟩, h1⟩⟩
  have hsep : ∀ D₁ : Finset (Fin N),
      (if x ∉ D₁ ∧ (D₁ᶜ ∩ S).card = k then (1 : ℝ) else 0) =
        g₁ (D₁ ∩ {x}) * g₂ (D₁ ∩ ({x} : Finset (Fin N))ᶜ) := fun D₁ ↦ by
    dsimp only [g₁, g₂]; rw [← hsub D₁]
    by_cases h1 : x ∉ D₁ <;> by_cases h2 : (D₁ᶜ ∩ S).card = k <;> simp [h1, h2]
  simp_rw [hsep]
  rw [expect_indepDelPMF_inter_compl_mul (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) {x} g₁ g₂]
  have hf1 : (∑ D₁ : Finset (Fin N),
      (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal * g₁ (D₁ ∩ {x})) =
      1 - β := by
    let w (j : Fin N) (b : Bool) : ℝ := if j = x then (if b then 0 else 1) else 1
    have hw : ∀ D₁ : Finset (Fin N),
        g₁ (D₁ ∩ {x}) = ∏ j : Fin N, w j (decide (j ∈ D₁)) := fun D₁ ↦ by
      by_cases hp : x ∈ D₁
      · rw [show g₁ (D₁ ∩ {x}) = 0 by simp [g₁, hp]]
        exact (Finset.prod_eq_zero (Finset.mem_univ x) (by simp [w, hp])).symm
      · rw [show g₁ (D₁ ∩ {x}) = 1 by simp [g₁, hp]]
        exact (Finset.prod_eq_one fun j _ ↦ by by_cases hj : j = x <;> simp [w, hj, hp]).symm
    simp_rw [indepDelPMF_toReal, hw, sum_indepDelWeight_mul_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      Finset.prod_eq_one fun j hj ↦ by simp [w, (Finset.mem_erase.mp hj).1]]
    simp [w]
  have hf2 : (∑ D₁ : Finset (Fin N),
      (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
        g₂ (D₁ ∩ ({x} : Finset (Fin N))ᶜ)) =
      ∑ D₁ : Finset (Fin N), (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
        if (D₁ᶜ ∩ S).card = k then 1 else 0 :=
    Finset.sum_congr rfl fun D₁ _ ↦ by dsimp only [g₂]; rw [← hsub D₁]
  rw [hf1, hf2]

private theorem expect_indepDel_const_Ico_eq_Iio {N : ℕ} (p₁ : Fin N) (k₁ : ℕ) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (e₂ : ℕ) (he₂ : e₂ ≤ p₁.1) :
    (∑ D₁ : Finset (Fin N),
      (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
        if p₁ ∉ D₁ ∧
            (D₁ᶜ ∩ (Finset.univ.filter fun j : Fin N ↦ e₂ ≤ j.1 ∧ j.1 < p₁.1)).card = k₁ then
          1 else 0) =
      (1 - β) * ∑ D₁ : Finset (Fin N),
        (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
          if (D₁ᶜ ∩ Finset.Iio ⟨p₁.1 - e₂, by omega⟩).card = k₁ then 1 else 0 := by
  classical
  let S_ico := Finset.univ.filter fun j : Fin N ↦ e₂ ≤ j.1 ∧ j.1 < p₁.1
  rw [expect_indepDel_notMem_and p₁ S_ico (by simp [S_ico]) k₁ β hβ0 hβ1]
  congr 1
  let τ : Equiv.Perm (Fin N) :=
    { toFun := fun j ↦ if hj : j.1 < p₁.1 then ⟨p₁.1 - 1 - j.1, by omega⟩ else j
      invFun := fun j ↦ if hj : j.1 < p₁.1 then ⟨p₁.1 - 1 - j.1, by omega⟩ else j
      left_inv := fun j ↦ by
        dsimp only; split_ifs with h1 h2
        · dsimp only at h1 h2; ext; dsimp only; omega
        · dsimp only at h1 h2; exfalso; omega
        · rfl
      right_inv := fun j ↦ by
        dsimp only; split_ifs with h1 h2
        · dsimp only at h1 h2; ext; dsimp only; omega
        · dsimp only at h1 h2; exfalso; omega
        · rfl }
  let ePerm : Finset (Fin N) ≃ Finset (Fin N) :=
    { toFun := fun D₁ ↦ D₁.map τ.toEmbedding
      invFun := fun D₁ ↦ D₁.map τ.symm.toEmbedding
      left_inv := fun D₁ ↦ by ext j; simp
      right_inv := fun D₁ ↦ by ext j; simp }
  rw [← Equiv.sum_comp ePerm]
  refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
  have hwt : (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) (ePerm D₁)).toReal =
      (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal := by
    simp only [indepDelPMF_toReal, ePerm]
    exact indepDelWeight_const_map τ β D₁
  have hset_eq : (ePerm D₁)ᶜ ∩ S_ico =
      (D₁ᶜ ∩ Finset.Iio ⟨p₁.1 - e₂, by omega⟩).map τ.toEmbedding := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_Iio, S_ico, ePerm]
    constructor
    · rintro ⟨hy, hy1, hy2⟩
      have hval : (τ.symm y).1 = p₁.1 - 1 - y.1 := by
        change (if h : y.1 < p₁.1 then (⟨p₁.1 - 1 - y.1, by omega⟩ : Fin N) else y).1 = _
        split_ifs; rfl
      refine ⟨τ.symm y, ⟨fun hmem ↦ hy (Finset.mem_map.mpr ⟨τ.symm y, hmem, by simp⟩), ?_⟩,
        by simp⟩
      rw [Fin.lt_def, hval]; dsimp only; omega
    · rintro ⟨x, ⟨hxD, hxlt⟩, rfl⟩
      have hle : x.1 < p₁.1 - e₂ := hxlt
      have hx2 : x.1 < p₁.1 := by omega
      have hτ : (τ x).1 = p₁.1 - 1 - x.1 := by
        change (if h : x.1 < p₁.1 then (⟨p₁.1 - 1 - x.1, by omega⟩ : Fin N) else x).1 = _
        split_ifs; rfl
      refine ⟨fun hmap ↦ by
        rcases Finset.mem_map.mp hmap with ⟨z, hz, hzx⟩
        exact hxD ((τ.injective hzx) ▸ hz), by rw [hτ]; omega, by rw [hτ]; omega⟩
  rw [hwt, hset_eq, Finset.card_map]

private theorem sum_indepDel_const_stop_le {N : ℕ} (p₁ : Fin N) (k₁ : ℕ) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∑ e₂ : Fin (p₁.1 + 1), (1 - β) *
      ∑ D₁ : Finset (Fin N), (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
        if (D₁ᶜ ∩ Finset.Iio ⟨p₁.1 - e₂.1, by have := e₂.2; omega⟩).card = k₁ then 1 else 0) ≤
      1 := by
  classical
  let rev : Equiv.Perm (Fin (p₁.1 + 1)) :=
    { toFun := fun e₂ ↦ ⟨p₁.1 - e₂.1, by have := e₂.2; omega⟩
      invFun := fun m' ↦ ⟨p₁.1 - m'.1, by have := m'.2; omega⟩
      left_inv := fun e₂ ↦ Fin.ext (by have := e₂.2; dsimp only; omega)
      right_inv := fun m' ↦ Fin.ext (by have := m'.2; dsimp only; omega) }
  have hbij : (∑ e₂ : Fin (p₁.1 + 1), (1 - β) *
      ∑ D₁ : Finset (Fin N), (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
        if (D₁ᶜ ∩ Finset.Iio ⟨p₁.1 - e₂.1, by have := e₂.2; omega⟩).card = k₁ then 1 else 0) =
      ∑ m' : Fin (p₁.1 + 1), (1 - β) *
        ∑ D₁ : Finset (Fin N), (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
          if (D₁ᶜ ∩ Finset.Iio ⟨m'.1, by have := m'.2; omega⟩).card = k₁ then 1 else 0 := by
    rw [← Equiv.sum_comp rev]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    have hval : p₁.1 - (rev m').1 = m'.1 := by
      change p₁.1 - (p₁.1 - m'.1) = m'.1; have := m'.2; omega
    simp_rw [hval]
  let ι : Fin (p₁.1 + 1) ↪o Fin N := Fin.castLEOrderEmb (by omega)
  have hterm : ∀ m' : Fin (p₁.1 + 1), (1 - β) *
      (∑ D₁ : Finset (Fin N), (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
        if (D₁ᶜ ∩ Finset.Iio (ι m')).card = k₁ then 1 else 0) =
      ∑ D₁ : Finset (Fin N), (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
        if ι m' ∉ D₁ ∧ (D₁ᶜ ∩ Finset.Iio (ι m')).card = k₁ then 1 else 0 := fun m' ↦
    (expect_indepDel_notMem_and (ι m') _ (by simp) k₁ β hβ0 hβ1).symm
  rw [hbij]
  simp_rw [show ∀ m' : Fin (p₁.1 + 1),
    (⟨m'.1, by have := m'.2; omega⟩ : Fin N) = ι m' from fun _ ↦ rfl, hterm]
  rw [Finset.sum_comm]
  calc
    (∑ D₁ : Finset (Fin N), ∑ m' : Fin (p₁.1 + 1),
        (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
          if ι m' ∉ D₁ ∧ (D₁ᶜ ∩ Finset.Iio (ι m')).card = k₁ then 1 else 0)
      = ∑ D₁ : Finset (Fin N), (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
          ∑ m' : Fin (p₁.1 + 1),
            if ι m' ∉ D₁ ∧ (D₁ᶜ ∩ Finset.Iio (ι m')).card = k₁ then 1 else 0 :=
        Finset.sum_congr rfl fun D₁ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ D₁ : Finset (Fin N),
          (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal * 1 := by
        refine Finset.sum_le_sum fun D₁ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hle1 := card_stop_filter_le_one ι D₁ k₁
          (P := fun m' ↦ ι m' ∉ D₁ ∧ (D₁ᶜ ∩ Finset.Iio (ι m')).card = k₁) (fun _ h ↦ h)
        calc
          (∑ m' : Fin (p₁.1 + 1),
              if ι m' ∉ D₁ ∧ (D₁ᶜ ∩ Finset.Iio (ι m')).card = k₁ then (1 : ℝ) else 0)
            = ((Finset.univ.filter fun m' : Fin (p₁.1 + 1) ↦
                ι m' ∉ D₁ ∧ (D₁ᶜ ∩ Finset.Iio (ι m')).card = k₁).card : ℝ) := by
              rw [Finset.card_filter]; push_cast; rfl
          _ ≤ 1 := by exact_mod_cast hle1
    _ = 1 := by simp [indepDelPMF_toReal, sum_indepDelWeight]

private theorem prob_delPreimage_eq_implies_prefix {m : ℕ} (D₁ : Finset (Fin (2 * m)))
    (e₂ : ℕ) (hD : (D₁ ∪ twoQueryPrefixSet m e₂).card ≤ m) {k₁ k₂ : Fin m}
    (hk : k₁ < k₂) (p₁ p₂ : Fin (2 * m))
    (hp1 : delPreimage (D₁ ∪ twoQueryPrefixSet m e₂) ⟨k₁.1, by omega⟩ = p₁)
    (hp2 : delPreimage (D₁ ∪ twoQueryPrefixSet m e₂) ⟨k₂.1, by omega⟩ = p₂) :
    e₂ ≤ p₁.1 ∧ p₁ < p₂ ∧ p₁ ∉ D₁ ∧ p₂ ∉ D₁ ∧
      (D₁ᶜ ∩ (Finset.univ.filter fun j : Fin (2 * m) ↦ e₂ ≤ j.1 ∧ j.1 < p₁.1)).card = k₁.1 ∧
      (D₁ ∩ Finset.Ioo p₁ p₂).card = (p₂.1 - p₁.1) - (k₂.1 - k₁.1) := by
  let D := D₁ ∪ twoQueryPrefixSet m e₂
  have hD' : D.card ≤ m := hD
  have hk1 : k₁.1 < m := k₁.2
  have hk2 : k₂.1 < m := k₂.2
  have hp1_eq := (delPreimage_eq_iff D ⟨k₁.1, by omega⟩ p₁).mp hp1
  have hp2_not := delPreimage_notMem D ⟨k₂.1, by omega⟩
  rw [hp2] at hp2_not
  have hlt : p₁ < p₂ := by rw [← hp1, ← hp2]; exact delPreimage_strictMono D (Fin.mk_lt_mk.mpr hk)
  have he₂_le : e₂ ≤ p₁.1 := by
    by_contra hlt_e
    exact hp1_eq.1 (Finset.mem_union_right D₁ (mem_twoQueryPrefixSet_iff.mpr (by omega)))
  let S_ico := Finset.univ.filter fun j : Fin (2 * m) ↦ e₂ ≤ j.1 ∧ j.1 < p₁.1
  have hIio_eq : D ∩ Finset.Iio p₁ = twoQueryPrefixSet m e₂ ∪ (D₁ ∩ S_ico) := by
    ext j; simp only [D, S_ico, Finset.mem_inter, Finset.mem_union, Finset.mem_Iio,
      mem_twoQueryPrefixSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hjD | hjP, hjp⟩
      · by_cases hje : j.1 < e₂ <;> [exact Or.inl hje; exact Or.inr ⟨hjD, by omega, hjp⟩]
      · exact Or.inl hjP
    · rintro (hje | ⟨hjD, _, hjp⟩)
      · exact ⟨Or.inr hje, Fin.lt_def.mpr (lt_of_lt_of_le hje he₂_le)⟩
      · exact ⟨Or.inl hjD, hjp⟩
  have hdisj : Disjoint (twoQueryPrefixSet m e₂) (D₁ ∩ S_ico) :=
    Finset.disjoint_left.mpr fun j hjP hjI ↦ by
      rw [mem_twoQueryPrefixSet_iff] at hjP; rw [Finset.mem_inter, Finset.mem_filter] at hjI; omega
  have hp1_lt : p₁.1 < 2 * m := p₁.2
  have hpref_card : (twoQueryPrefixSet m e₂).card = e₂ := by
    conv_rhs => rw [← Finset.card_range e₂]
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (mem_twoQueryPrefixSet_iff.mp hj))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun x hx ↦ ⟨⟨x, by rw [Finset.mem_range] at hx; omega⟩,
        mem_twoQueryPrefixSet_iff.mpr (Finset.mem_range.mp hx), rfl⟩)
  have hS_ico_card : S_ico.card = p₁.1 - e₂ :=
    (card_fin_filter_eq (fun x hx ↦ by rw [Finset.mem_Ico] at hx; omega)
      (fun _ ↦ Finset.mem_Ico)).trans (Nat.card_Ico e₂ p₁.1)
  have hpart := card_inter_add_compl_inter D₁ S_ico
  rw [hS_ico_card] at hpart
  have hD1_card : (D ∩ Finset.Iio p₁).card = e₂ + (D₁ ∩ S_ico).card := by
    rw [hIio_eq, Finset.card_union_of_disjoint hdisj, hpref_card]
  have hsub := delPreimage_sub_eq_add_card_inter_Ioo D
    (k₁ := (⟨k₁.1, by omega⟩ : Fin (2 * m - D.card)))
    (k₂ := (⟨k₂.1, by omega⟩ : Fin (2 * m - D.card))) (Fin.mk_lt_mk.mpr hk)
  rw [hp1, hp2] at hsub
  have hIoo_eq : D ∩ Finset.Ioo p₁ p₂ = D₁ ∩ Finset.Ioo p₁ p₂ := by
    ext j; simp only [D, Finset.mem_inter, Finset.mem_union, Finset.mem_Ioo,
      mem_twoQueryPrefixSet_iff]
    exact ⟨fun ⟨h, h1, h2⟩ ↦ h.elim (fun hd ↦ ⟨hd, h1, h2⟩) (fun he ↦ by
      have : p₁.1 < j.1 := h1; omega), fun ⟨hd, h1, h2⟩ ↦ ⟨Or.inl hd, h1, h2⟩⟩
  rw [hIoo_eq] at hsub
  have h1 := hp1_eq.2; dsimp only at h1; dsimp only at hsub
  exact ⟨he₂_le, hlt, fun h ↦ hp1_eq.1 (Finset.mem_union_left _ h),
    fun h ↦ hp2_not (Finset.mem_union_left _ h),
    by change (D₁ᶜ ∩ S_ico).card = k₁.1; omega, by omega⟩

private theorem prob_delPreimage_pair_eq_fixed_beta {m N₂ : ℕ} {k₁ k₂ : Fin m} (hk : k₁ < k₂)
    (p₁ p₂ : Fin (2 * m)) (hvalid : p₁ < p₂ ∧ k₂.1 - k₁.1 ≤ p₂.1 - p₁.1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∑ e₂ : Fin N₂, ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
      if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
        if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
            delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂ then 1 else 0
      else 0) ≤
      ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
        if (D₁ ∩ Finset.Ioo p₁ p₂).card = (p₂.1 - p₁.1) - (k₂.1 - k₁.1) then 1 else 0 := by
  classical
  let d : ℕ := k₂.1 - k₁.1
  let d' : ℕ := p₂.1 - p₁.1
  let S_mid : Finset (Fin (2 * m)) := Finset.Ioo p₁ p₂
  have hfact_e₂ : ∀ e₂ : Fin N₂,
      (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
        if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
          if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
              delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂ then 1 else 0
        else 0) ≤
      (if he₂ : e₂.1 ≤ p₁.1 then
        (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
          if p₁ ∉ D₁ ∧ (D₁ᶜ ∩ (Finset.univ.filter fun j : Fin (2 * m) ↦
              e₂.1 ≤ j.1 ∧ j.1 < p₁.1)).card = k₁.1 then 1 else 0) *
        (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
          if (D₁ ∩ S_mid).card = d' - d then 1 else 0) else 0) := fun e₂ ↦ by
    by_cases he₂ : e₂.1 ≤ p₁.1
    · simp only [he₂, ↓reduceDIte]
      let g₁ (A : Finset (Fin (2 * m))) : ℝ := if p₁ ∉ A ∧
        ((Finset.univ.filter fun j : Fin (2 * m) ↦ e₂.1 ≤ j.1 ∧ j.1 < p₁.1) \ A).card = k₁.1
        then 1 else 0
      let g₂ (B : Finset (Fin (2 * m))) : ℝ := if (B ∩ S_mid).card = d' - d then 1 else 0
      have hg1 : ∀ D₁ : Finset (Fin (2 * m)), g₁ (D₁ ∩ Finset.Iic p₁) =
          if p₁ ∉ D₁ ∧ (D₁ᶜ ∩ (Finset.univ.filter fun j : Fin (2 * m) ↦
              e₂.1 ≤ j.1 ∧ j.1 < p₁.1)).card = k₁.1 then 1 else 0 := fun D₁ ↦ by
        have hset : (Finset.univ.filter fun j : Fin (2 * m) ↦ e₂.1 ≤ j.1 ∧ j.1 < p₁.1) \
            (D₁ ∩ Finset.Iic p₁) =
            D₁ᶜ ∩ (Finset.univ.filter fun j : Fin (2 * m) ↦ e₂.1 ≤ j.1 ∧ j.1 < p₁.1) := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_inter, Finset.mem_Iic, Finset.mem_compl]
          exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨fun hd ↦ hn ⟨hd, h2.le⟩, h1, h2⟩,
            fun ⟨hn, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, fun h ↦ hn h.1⟩⟩
        dsimp only [g₁]; simp only [Finset.mem_inter, Finset.mem_Iic, le_rfl, and_true]; rw [hset]
      have hg2 : ∀ D₁ : Finset (Fin (2 * m)),
          g₂ (D₁ ∩ (Finset.Iic p₁)ᶜ) = if (D₁ ∩ S_mid).card = d' - d then 1 else 0 := fun D₁ ↦ by
        have hset : (D₁ ∩ (Finset.Iic p₁)ᶜ) ∩ S_mid = D₁ ∩ S_mid := by
          ext j
          simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_Iic, Finset.mem_Ioo, S_mid]
          exact ⟨fun ⟨⟨hd, _⟩, h1, h2⟩ ↦ ⟨hd, h1, h2⟩,
            fun ⟨hd, h1, h2⟩ ↦ ⟨⟨hd, not_le.mpr h1⟩, h1, h2⟩⟩
        dsimp only [g₂]; rw [hset]
      have hdom : ∀ D₁ : Finset (Fin (2 * m)),
          (if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
            if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
                delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂
            then (1 : ℝ) else 0 else 0) ≤ g₁ (D₁ ∩ Finset.Iic p₁) * g₂ (D₁ ∩ (Finset.Iic p₁)ᶜ) :=
          fun D₁ ↦ by
        rw [hg1, hg2]
        by_cases hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m
        · by_cases hpair : delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
              delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂
          · obtain ⟨_, _, hp1_not, _, hcard1, hmid⟩ :=
              prob_delPreimage_eq_implies_prefix D₁ e₂.1 hD hk p₁ p₂ hpair.1 hpair.2
            simp only [hD, ↓reduceDIte, hpair, ↓reduceIte, hp1_not, hcard1, S_mid, d', d, hmid,
              not_false_eq_true, and_self, one_mul, le_refl]
          · simp only [hD, ↓reduceDIte, hpair, ↓reduceIte]
            exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
        · simp only [hD, ↓reduceDIte]
          exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      calc
        (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
            if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
              if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
                  delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂
              then 1 else 0 else 0)
          ≤ ∑ D₁ : Finset (Fin (2 * m)),
              (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
                (g₁ (D₁ ∩ Finset.Iic p₁) * g₂ (D₁ ∩ (Finset.Iic p₁)ᶜ)) :=
            Finset.sum_le_sum fun D₁ _ ↦ by
              rw [indepDelPMF_toReal]
              exact mul_le_mul_of_nonneg_left (hdom D₁)
                (indepDelWeight_nonneg (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁)
        _ = _ := by rw [expect_indepDelPMF_inter_compl_mul]; simp_rw [indepDelPMF_toReal, hg1, hg2]
    · simp only [he₂, ↓reduceDIte]
      refine Finset.sum_nonpos fun D₁ _ ↦ ?_
      have h0 : (if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
          if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
              delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂
          then (1 : ℝ) else 0 else 0) = 0 := by
        split_ifs with hD hpair
        · exfalso
          exact he₂ (prob_delPreimage_eq_implies_prefix D₁ e₂.1 hD hk p₁ p₂ hpair.1 hpair.2).1
        · rfl
        · rfl
      rw [h0, mul_zero]
  have hsum_e₂_le : (∑ e₂ : Fin N₂, if he₂ : e₂.1 ≤ p₁.1 then
      (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
        if p₁ ∉ D₁ ∧ (D₁ᶜ ∩ (Finset.univ.filter fun j : Fin (2 * m) ↦
            e₂.1 ≤ j.1 ∧ j.1 < p₁.1)).card = k₁.1 then 1 else 0) else 0) ≤ 1 := by
    let f (e₂ : ℕ) : ℝ := if he₂ : e₂ ≤ p₁.1 then (1 - β) * ∑ D₁ : Finset (Fin (2 * m)),
      (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
        if (D₁ᶜ ∩ Finset.Iio ⟨p₁.1 - e₂, by omega⟩).card = k₁.1 then 1 else 0 else 0
    have h1 : (∑ e₂ : Fin N₂, if he₂ : e₂.1 ≤ p₁.1 then
        (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
          if p₁ ∉ D₁ ∧ (D₁ᶜ ∩ (Finset.univ.filter fun j : Fin (2 * m) ↦
              e₂.1 ≤ j.1 ∧ j.1 < p₁.1)).card = k₁.1 then 1 else 0) else 0) =
        ∑ e₂ : Fin N₂, f e₂.1 := Finset.sum_congr rfl fun e₂ _ ↦ by
      dsimp only [f]; split_ifs with he₂
      · rw [← expect_indepDel_const_Ico_eq_Iio p₁ k₁.1 β hβ0 hβ1 e₂.1 he₂]
        simp_rw [indepDelPMF_toReal]
      · rfl
    have hle_Iic : (∑ e₂ : Fin N₂, f e₂.1) ≤ ∑ e₂ : Fin (p₁.1 + 1), (1 - β) *
        ∑ D₁ : Finset (Fin (2 * m)),
          (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁).toReal *
            if (D₁ᶜ ∩ Finset.Iio ⟨p₁.1 - e₂.1, by have := e₂.2; omega⟩).card = k₁.1
            then 1 else 0 := by
      calc
        (∑ e₂ : Fin N₂, f e₂.1) = ∑ x ∈ (Finset.univ : Finset (Fin N₂)).image Fin.val, f x :=
          (Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)).symm
        _ ≤ ∑ x ∈ Finset.range (p₁.1 + 1) ∪ (Finset.univ : Finset (Fin N₂)).image Fin.val, f x :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun x _ _ ↦ by
            dsimp only [f]; split_ifs
            · exact mul_nonneg (sub_nonneg.mpr hβ1) (Finset.sum_nonneg fun _ _ ↦
                mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
            · exact le_rfl
        _ = ∑ x ∈ Finset.range (p₁.1 + 1), f x :=
          (Finset.sum_subset Finset.subset_union_left fun x _ hn ↦ by
            have hn1 : ¬ x ≤ p₁.1 := fun h ↦ hn (Finset.mem_range.mpr (by omega))
            simp [f, hn1]).symm
        _ = ∑ e₂ : Fin (p₁.1 + 1), f e₂.1 := (Fin.sum_univ_eq_sum_range _ _).symm
        _ = _ := Finset.sum_congr rfl fun e₂ _ ↦ by
            have hle : e₂.1 ≤ p₁.1 := Nat.lt_succ_iff.mp e₂.2; simp [f, hle]
    rw [h1]; exact hle_Iic.trans (sum_indepDel_const_stop_le p₁ k₁.1 β hβ0 hβ1)
  calc
    (∑ e₂ : Fin N₂, ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
        if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
          if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
              delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂ then 1 else 0
        else 0)
      ≤ ∑ e₂ : Fin N₂, if he₂ : e₂.1 ≤ p₁.1 then
          (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
            if p₁ ∉ D₁ ∧ (D₁ᶜ ∩ (Finset.univ.filter fun j : Fin (2 * m) ↦
                e₂.1 ≤ j.1 ∧ j.1 < p₁.1)).card = k₁.1 then 1 else 0) *
          (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
            if (D₁ ∩ S_mid).card = d' - d then 1 else 0) else 0 :=
        Finset.sum_le_sum fun e₂ _ ↦ hfact_e₂ e₂
    _ = (∑ e₂ : Fin N₂, if he₂ : e₂.1 ≤ p₁.1 then
          (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
            if p₁ ∉ D₁ ∧ (D₁ᶜ ∩ (Finset.univ.filter fun j : Fin (2 * m) ↦
                e₂.1 ≤ j.1 ∧ j.1 < p₁.1)).card = k₁.1 then 1 else 0) else 0) *
        (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
          if (D₁ ∩ S_mid).card = d' - d then 1 else 0) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e₂ _ ↦ by split_ifs <;> ring
    _ ≤ 1 * (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
          if (D₁ ∩ S_mid).card = d' - d then 1 else 0) :=
        mul_le_mul_of_nonneg_right hsum_e₂_le (Finset.sum_nonneg fun D₁ _ ↦
          mul_nonneg (indepDelWeight_nonneg (fun _ ↦ hβ0) (fun _ ↦ hβ1) D₁)
            (by split_ifs <;> norm_num))
    _ = _ := one_mul _

/-- **Lemma 3, Item 2** (`lem:distribution`, `2querylb.tex:47, 63-80`):
With `c'(δ) = 64 / δ^2`, for `0 < δ ≤ 1`, `k₁ < k₂ < m`, and any `p₁, p₂ : Fin (2 * m)`, the
probability that `|D| ≤ m` and `delPreimage D` maps `(k₁, k₂)` to `(p₁, p₂)` is at most
`c'(δ) / (m * (k₂ - k₁))`. -/
theorem twoQueryDelPMF_prob_delPreimage_pair_eq_le {m : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {k₁ k₂ : Fin m} (hk : k₁ < k₂) (p₁ p₂ : Fin (2 * m)) :
    (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if delPreimage D ⟨k₁.1, by omega⟩ = p₁ ∧
            delPreimage D ⟨k₂.1, by omega⟩ = p₂ then
          (twoQueryDelPMF m hδ0.le hδ1 D).toReal else 0 else 0) ≤
      twoQueryAntiConcConst δ / ((m : ℝ) * ((k₂.1 - k₁.1 : ℕ) : ℝ)) := by
  classical
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le k₁.1) k₁.2
  let d : ℕ := k₂.1 - k₁.1
  have hd_pos : 1 ≤ d := by dsimp only [d]; omega
  by_cases hvalid : p₁ < p₂ ∧ d ≤ p₂.1 - p₁.1
  · let d' : ℕ := p₂.1 - p₁.1
    have hd'_pos : 1 ≤ d' := by dsimp only [d']; omega
    have hrew : (∑ D : Finset (Fin (2 * m)), if hD : D.card ≤ m then
          if delPreimage D ⟨k₁.1, by omega⟩ = p₁ ∧
              delPreimage D ⟨k₂.1, by omega⟩ = p₂ then
            (twoQueryDelPMF m hδ0.le hδ1 D).toReal else 0 else 0) =
        ∑ D : Finset (Fin (2 * m)), (twoQueryDelPMF m hδ0.le hδ1 D).toReal *
          if hD : D.card ≤ m then if delPreimage D ⟨k₁.1, by omega⟩ = p₁ ∧
              delPreimage D ⟨k₂.1, by omega⟩ = p₂ then 1 else 0 else 0 :=
      Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
    rw [hrew, expect_twoQueryDelPMF]
    let N₂ := Nat.floor (δ * (m : ℝ) / 4) + 1
    have hN₂_lt : δ * (m : ℝ) / 4 < (N₂ : ℝ) := by
      change δ * (m : ℝ) / 4 < ((Nat.floor (δ * (m : ℝ) / 4) + 1 : ℕ) : ℝ)
      push_cast; exact Nat.lt_floor_add_one _
    have hN₂_inv : ((N₂ : ℝ))⁻¹ ≤ 8 / (δ * (m : ℝ)) := by
      have h1 : ((N₂ : ℝ))⁻¹ < 4 / (δ * (m : ℝ)) := by
        rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show 0 < δ * (m : ℝ) by positivity]
      exact h1.le.trans (by gcongr; norm_num)
    let S_sum := ∑ e₂ : Fin N₂, ∑ D₁ : Finset (Fin (2 * m)),
      (twoQueryStep1PMF m hδ0.le hδ1 D₁).toReal *
        if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
          if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
              delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂ then 1 else 0
        else 0
    have hsum_step1 : S_sum ≤ 8 / (δ * (d : ℝ)) := by
      have hab : δ / 8 < δ / 4 := by linarith
      have hswap : S_sum = ∑ D₁ : Finset (Fin (2 * m)), (twoQueryStep1PMF m hδ0.le hδ1 D₁).toReal *
          ∑ e₂ : Fin N₂, if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
            if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
                delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂
            then 1 else 0 else 0 := by
        dsimp only [S_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun D₁ _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hswap]; simp_rw [twoQueryStep1PMF_toReal]
      rw [expect_uniformRateDelWeight_eq_integral Finset.univ hab]
      simp only [Finset.mem_univ, ↓reduceIte]
      let S_mid : Finset (Fin (2 * m)) := Finset.Ioo p₁ p₂
      have hS_mid_card : S_mid.card = d' - 1 := card_Ioo_fin_eq p₁ p₂
      have hpt_β : ∀ β ∈ Set.Icc (δ / 8) (δ / 4),
          (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
            ∑ e₂ : Fin N₂, if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
              if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
                  delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂
              then 1 else 0 else 0) ≤
            ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
              if (D₁ ∩ S_mid).card = d' - d then 1 else 0 := fun β hβ ↦ by
        have hswap_β : (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
            ∑ e₂ : Fin N₂, if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
              if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
                  delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂
              then 1 else 0 else 0) =
            ∑ e₂ : Fin N₂, ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
              if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
                if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
                    delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂
                then 1 else 0 else 0 := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [hswap_β]
        exact prob_delPreimage_pair_eq_fixed_beta hk p₁ p₂ hvalid
          (by linarith [hβ.1]) (by linarith [hβ.2])
      have hint1 : IntervalIntegrable (fun β : ℝ ↦
          ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
            ∑ e₂ : Fin N₂, (if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
              if delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩ = p₁ ∧
                  delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩ = p₂
              then 1 else 0 else 0)) MeasureTheory.volume (δ / 8) (δ / 4) :=
        Continuous.intervalIntegrable (continuous_finset_sum_local Finset.univ fun D₁ _ ↦
          (continuous_indepDelWeight_const _ D₁).mul continuous_const) _ _
      have hint2 : IntervalIntegrable (fun β : ℝ ↦
          ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
            (if (D₁ ∩ S_mid).card = d' - d then 1 else 0))
          MeasureTheory.volume (δ / 8) (δ / 4) :=
        Continuous.intervalIntegrable (continuous_finset_sum_local Finset.univ fun D₁ _ ↦
          (continuous_indepDelWeight_const _ D₁).mul continuous_const) _ _
      have hint_le := intervalIntegral.integral_mono_on hab.le hint1 hint2 hpt_β
      have hback : (δ / 4 - δ / 8)⁻¹ * ∫ β in (δ / 8)..(δ / 4),
          (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
            (if (D₁ ∩ S_mid).card = d' - d then 1 else 0)) =
          ∑ D₁ : Finset (Fin (2 * m)), if (D₁ ∩ S_mid).card = d' - d then
            (uniformRateDelPMF Finset.univ (by linarith) hab.le (by linarith) D₁).toReal
            else 0 := by
        have heq_int : (δ / 4 - δ / 8)⁻¹ * ∫ β in (δ / 8)..(δ / 4),
            (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
              (if (D₁ ∩ S_mid).card = d' - d then 1 else 0)) =
            ∑ D₁ : Finset (Fin (2 * m)), uniformRateDelWeight Finset.univ (δ / 8) (δ / 4) D₁ *
              (if (D₁ ∩ S_mid).card = d' - d then 1 else 0) := by
          rw [expect_uniformRateDelWeight_eq_integral Finset.univ hab]
          simp only [Finset.mem_univ, ↓reduceIte]
        rw [heq_int]
        exact Finset.sum_congr rfl fun D₁ _ ↦ by rw [uniformRateDelPMF_toReal]; split_ifs <;> ring
      have hcomp := uniformRateDelPMF_card_inter_eq_le Finset.univ (by linarith) hab
        (by linarith) (Finset.subset_univ S_mid) (k := d' - d) (by rw [hS_mid_card]; omega)
      have hcomp_eq : 1 / ((δ / 4 - δ / 8) * ((S_mid.card : ℝ) + 1)) = 8 / (δ * (d' : ℝ)) := by
        rw [hS_mid_card, Nat.cast_sub hd'_pos, Nat.cast_one]
        have hδ_ne : δ ≠ 0 := hδ0.ne'; have hd'_ne : (d' : ℝ) ≠ 0 := by positivity
        field_simp [hδ_ne, hd'_ne]; ring
      have hd_le_d' : 8 / (δ * (d' : ℝ)) ≤ 8 / (δ * (d : ℝ)) := by
        gcongr; exact_mod_cast hvalid.2
      calc
        (δ / 4 - δ / 8)⁻¹ * ∫ β in (δ / 8)..(δ / 4), _
          ≤ (δ / 4 - δ / 8)⁻¹ * ∫ β in (δ / 8)..(δ / 4),
              (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
                (if (D₁ ∩ S_mid).card = d' - d then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (sub_pos.mpr hab).le)
        _ = _ := hback
        _ ≤ 1 / ((δ / 4 - δ / 8) * ((S_mid.card : ℝ) + 1)) := hcomp
        _ = 8 / (δ * (d' : ℝ)) := hcomp_eq
        _ ≤ 8 / (δ * (d : ℝ)) := hd_le_d'
    change ((N₂ : ℝ))⁻¹ * S_sum ≤ twoQueryAntiConcConst δ / ((m : ℝ) * (d : ℝ))
    calc
      ((N₂ : ℝ))⁻¹ * S_sum ≤ (8 / (δ * (m : ℝ))) * (8 / (δ * (d : ℝ))) :=
        mul_le_mul hN₂_inv hsum_step1 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) (by positivity)
      _ = twoQueryAntiConcConst δ / ((m : ℝ) * (d : ℝ)) := by
          dsimp only [twoQueryAntiConcConst]; ring
  · have hzero : ∀ D : Finset (Fin (2 * m)), (if hD : D.card ≤ m then
        if delPreimage D ⟨k₁.1, by omega⟩ = p₁ ∧ delPreimage D ⟨k₂.1, by omega⟩ = p₂ then
          (twoQueryDelPMF m hδ0.le hδ1 D).toReal else 0 else 0) = 0 := by
      intro D
      split_ifs with hD hpair
      · exfalso; apply hvalid
        have hlt : p₁ < p₂ := by
          rw [← hpair.1, ← hpair.2]; exact delPreimage_strictMono D (Fin.mk_lt_mk.mpr hk)
        have hsub := delPreimage_sub_eq_add_card_inter_Ioo D
          (k₁ := (⟨k₁.1, by omega⟩ : Fin (2 * m - D.card)))
          (k₂ := (⟨k₂.1, by omega⟩ : Fin (2 * m - D.card))) (Fin.mk_lt_mk.mpr hk)
        have hk1 : k₁.1 < m := k₁.2; have hk2 : k₂.1 < m := k₂.2
        rw [hpair.1, hpair.2] at hsub; dsimp only at hsub; exact ⟨hlt, by omega⟩
      · rfl
      · rfl
    simp_rw [hzero, Finset.sum_const_zero]
    dsimp only [twoQueryAntiConcConst]; positivity

end Papers.arxiv_2111_01060
