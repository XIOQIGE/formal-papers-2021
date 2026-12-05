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

public import Papers.arxiv_2111_01060.Defs
public import Papers.arxiv_2111_01060.Preliminaries

/-!
# Deletion Index Preimage and Hitting Lemma for $\mathsf{Good}_i$

This module formalizes the deletion preimage map $\phi_D$, the deleted-and-truncated string $y^D$,
the insdel distance bound $\mathrm{ED}(y, y^D) \le 2 |D \cap [m]|$, and the hitting lemma for
$\mathsf{Good}_i$ (Lemma 1 in `prelim.tex`) across worst-case, oblivious-channel, and private-key
settings from Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu, *Exponential Lower Bounds for Locally
Decodable and Correctable Codes for Insertions and Deletions* (`arXiv:2111.01060`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01060.delPreimage`: Strictly increasing deletion preimage map
  $\phi_D : \mathrm{Fin}\,(M - |D|) \to \mathrm{Fin}\,M$.
* `Papers.arxiv_2111_01060.delPreimage_eq_iff`,
  `Papers.arxiv_2111_01060.delPreimage_sub_eq_add_card_inter_Ioo`: Exact characterization of the
  preimage coordinates and inter-query gap shifts in terms of deleted intervals.
* `Papers.arxiv_2111_01060.applyDelTrunc`, `Papers.arxiv_2111_01060.applyDelLenM`:
  Deletion-and-truncation operators $y^D$ and length-$m$ channel outputs.
* `Papers.arxiv_2111_01060.insdelDist_applyDelTrunc_le`: Insdel distance bound
  $\mathrm{ED}(y, y^D) \le 2 |D \cap [m]|$.
* `Papers.arxiv_2111_01060.liftQuerySet`, `Papers.arxiv_2111_01060.liftRuleQueries`:
  Preimage query tuple $Q^D$.
* `Papers.arxiv_2111_01060.prob_hit_goodSet_of_isNonAdaptiveInsdelLDC`,
  `Papers.arxiv_2111_01060.exists_key_hit_goodSet_of_privKey`,
  `Papers.arxiv_2111_01060.prob_hit_goodSet_of_channel`: Hitting lemma for $\mathsf{Good}_i$ in
  worst-case, private-key, and channel-on-average settings.

## Source correspondence

* Deletion preimage $\phi_D$ and $Q^D$ (`prelim.tex:99-101`) ↔ `delPreimage`, `liftQuerySet`,
  `liftRuleQueries`.
* Truncated deleted word $y^D$ and $\mathrm{ED}(y, y^D) \le 2 \delta m$ (`prelim.tex:107, 111`) ↔
  `applyDelTrunc`, `insdelDist_applyDelTrunc_le`.
* Lemma 1 (`\label{lem:hitting}`, `prelim.tex:103-118`) ↔
  `prob_hit_goodSet_of_isNonAdaptiveInsdelLDC`, `exists_key_hit_goodSet_of_privKey`,
  `prob_hit_goodSet_of_channel`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset
open scoped List

/-! ### Deletion preimage map $\phi_D$ and coordinate characterizations -/

/-- Strictly increasing deletion index preimage
$\phi_D : \mathrm{Fin}\,(M - |D|) \to \mathrm{Fin}\,M$ enumerating `Dᶜ` in increasing order. -/
def delPreimage {M : ℕ} (D : Finset (Fin M)) (k : Fin (M - D.card)) : Fin M :=
  ((Dᶜ : Finset (Fin M)).orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) k

theorem delPreimage_strictMono {M : ℕ} (D : Finset (Fin M)) : StrictMono (delPreimage D) :=
  ((Dᶜ : Finset (Fin M)).orderEmbOfFin _).strictMono

theorem delPreimage_injective {M : ℕ} (D : Finset (Fin M)) :
    Function.Injective (delPreimage D) :=
  (delPreimage_strictMono D).injective

theorem delPreimage_notMem {M : ℕ} (D : Finset (Fin M)) (k : Fin (M - D.card)) :
    delPreimage D k ∉ D := by
  have hm := Finset.orderEmbOfFin_mem (Dᶜ : Finset (Fin M))
    (by rw [Finset.card_compl, Fintype.card_fin]) k
  exact Finset.mem_compl.mp hm

theorem exists_delPreimage_of_notMem {M : ℕ} (D : Finset (Fin M)) {k' : Fin M} (hk' : k' ∉ D) :
    ∃ k : Fin (M - D.card), delPreimage D k = k' := by
  have hmem : k' ∈ Set.range
      ((Dᶜ : Finset (Fin M)).orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_compl.mpr hk'
  exact hmem

theorem card_compl_Iio_delPreimage {M : ℕ} (D : Finset (Fin M)) (k : Fin (M - D.card)) :
    (Dᶜ ∩ Finset.Iio (delPreimage D k)).card = k.1 := by
  have himg : Dᶜ ∩ Finset.Iio (delPreimage D k) =
      (Finset.Iio k).map ⟨delPreimage D, delPreimage_injective D⟩ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_Iio, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hxD, hxk⟩
      obtain ⟨r, rfl⟩ := exists_delPreimage_of_notMem D hxD
      exact ⟨r, (delPreimage_strictMono D).lt_iff_lt.mp hxk, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨delPreimage_notMem D r, (delPreimage_strictMono D) hr⟩
  rw [himg, Finset.card_map, Fin.card_Iio]

theorem self_le_delPreimage {M : ℕ} (D : Finset (Fin M)) (k : Fin (M - D.card)) :
    k.1 ≤ (delPreimage D k).1 := by
  have hc := card_compl_Iio_delPreimage D k
  have hle := Finset.card_le_card (Finset.inter_subset_right :
    Dᶜ ∩ Finset.Iio (delPreimage D k) ⊆ Finset.Iio (delPreimage D k))
  rw [hc, Fin.card_Iio] at hle
  exact hle

theorem delPreimage_eq_iff {M : ℕ} (D : Finset (Fin M)) (k : Fin (M - D.card)) (k' : Fin M) :
    delPreimage D k = k' ↔ k' ∉ D ∧ k.1 + (D ∩ Finset.Iio k').card = k'.1 := by
  have hpart : (D ∩ Finset.Iio k').card + (Dᶜ ∩ Finset.Iio k').card = k'.1 := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : (D ∩ Finset.Iio k') ∪ (Dᶜ ∩ Finset.Iio k') = Finset.Iio k' := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, Finset.mem_Iio]
        tauto
      rw [hun, Fin.card_Iio]
    · exact Finset.disjoint_left.mpr fun x h1 h2 ↦
        (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1
  constructor
  · rintro rfl
    have hc := card_compl_Iio_delPreimage D k
    refine ⟨delPreimage_notMem D k, ?_⟩
    omega
  · rintro ⟨hk', hcard⟩
    obtain ⟨r, rfl⟩ := exists_delPreimage_of_notMem D hk'
    have hcr := card_compl_Iio_delPreimage D r
    have hrk : k.1 = r.1 := by omega
    exact congrArg (delPreimage D) (Fin.ext hrk)

theorem delPreimage_sub_eq_add_card_inter_Ioo {M : ℕ} (D : Finset (Fin M))
    {k₁ k₂ : Fin (M - D.card)} (hk : k₁ < k₂) :
    (delPreimage D k₂).1 - (delPreimage D k₁).1 =
      (k₂.1 - k₁.1) +
        (D ∩ Finset.Ioo (delPreimage D k₁) (delPreimage D k₂)).card := by
  have hlt' : delPreimage D k₁ < delPreimage D k₂ := delPreimage_strictMono D hk
  have himg : Dᶜ ∩ Finset.Ioo (delPreimage D k₁) (delPreimage D k₂) =
      (Finset.Ioo k₁ k₂).map ⟨delPreimage D, delPreimage_injective D⟩ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_Ioo, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hxD, h1, h2⟩
      obtain ⟨r, rfl⟩ := exists_delPreimage_of_notMem D hxD
      exact ⟨r, ⟨(delPreimage_strictMono D).lt_iff_lt.mp h1,
        (delPreimage_strictMono D).lt_iff_lt.mp h2⟩, rfl⟩
    · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
      exact ⟨delPreimage_notMem D r, delPreimage_strictMono D h1, delPreimage_strictMono D h2⟩
  have hcomp_card : (Dᶜ ∩ Finset.Ioo (delPreimage D k₁) (delPreimage D k₂)).card =
      k₂.1 - k₁.1 - 1 := by
    rw [himg, Finset.card_map]
    have hbij : (Finset.Ioo k₁ k₂).card = (Finset.Ioo k₁.1 k₂.1).card := by
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ by rw [Finset.mem_Ioo] at hj ⊢; exact hj)
        (fun j₁ _ j₂ _ h ↦ Fin.ext h)
        (fun a ha ↦ by
          rw [Finset.mem_Ioo] at ha
          exact ⟨⟨a, lt_trans ha.2 k₂.2⟩, Finset.mem_Ioo.mpr ha, rfl⟩)
    rw [hbij, Nat.card_Ioo]
  have hpart : (D ∩ Finset.Ioo (delPreimage D k₁) (delPreimage D k₂)).card +
      (Dᶜ ∩ Finset.Ioo (delPreimage D k₁) (delPreimage D k₂)).card =
      (Finset.Ioo (delPreimage D k₁) (delPreimage D k₂)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, Finset.mem_Ioo]
      tauto
    · exact Finset.disjoint_left.mpr fun x h1 h2 ↦
        (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1
  have hIoo_card : (Finset.Ioo (delPreimage D k₁) (delPreimage D k₂)).card =
      (delPreimage D k₂).1 - (delPreimage D k₁).1 - 1 := by
    have hbij : (Finset.Ioo (delPreimage D k₁) (delPreimage D k₂)).card =
        (Finset.Ioo (delPreimage D k₁).1 (delPreimage D k₂).1).card := by
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ by rw [Finset.mem_Ioo] at hj ⊢; exact hj)
        (fun j₁ _ j₂ _ h ↦ Fin.ext h)
        (fun a ha ↦ by
          rw [Finset.mem_Ioo] at ha
          exact ⟨⟨a, lt_trans ha.2 (delPreimage D k₂).2⟩, Finset.mem_Ioo.mpr ha, rfl⟩)
    rw [hbij, Nat.card_Ioo]
  have hk_val : k₁.1 < k₂.1 := hk
  have hlt'_val : (delPreimage D k₁).1 < (delPreimage D k₂).1 := hlt'
  omega

/-! ### Deleted-and-truncated string $y^D$ and insdel distance bound -/

/-- String obtained by deleting the indices `D ⊆ Fin (2 * m)` from `y' : Fin (2 * m) → α` and
truncating to the first `m` surviving coordinates when `D.card ≤ m`. -/
def applyDelTrunc {m : ℕ} {α : Type*} (y' : Fin (2 * m) → α) (D : Finset (Fin (2 * m)))
    (hD : D.card ≤ m) : Fin m → α :=
  fun k ↦ y' (delPreimage D ⟨k.1, by omega⟩)

theorem applyDelTrunc_apply {m : ℕ} {α : Type*} (y' : Fin (2 * m) → α)
    (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) (k : Fin m) :
    applyDelTrunc y' D hD k = y' (delPreimage D ⟨k.1, by omega⟩) := by
  rfl

/-- Length-`m` output of deleting `D` from `augmentWord s pad`: equals `applyDelTrunc` when
`D.card ≤ m`, and pads remaining positions with `pad` when `D.card > m`. -/
def applyDelLenM {m : ℕ} {α : Type*} (s pad : Fin m → α) (D : Finset (Fin (2 * m))) :
    Fin m → α :=
  fun k ↦
    if h : k.1 < 2 * m - D.card then
      augmentWord s pad (delPreimage D ⟨k.1, h⟩)
    else
      pad k

theorem applyDelLenM_eq_applyDelTrunc {m : ℕ} {α : Type*} (s pad : Fin m → α)
    (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) :
    applyDelLenM s pad D = applyDelTrunc (augmentWord s pad) D hD := by
  ext k
  have hk : k.1 < 2 * m - D.card := by omega
  simp [applyDelLenM, hk, applyDelTrunc]

private theorem sublist_ofFn_comp_strictMono {a b : ℕ} {α : Type*} (f : Fin a → α)
    (e : Fin b → Fin a) (he : StrictMono e) :
    List.ofFn (fun j : Fin b ↦ f (e j)) <+ List.ofFn f := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨(Fin.castOrderIso
    (List.length_ofFn (f := fun j : Fin b ↦ f (e j)))).toOrderEmbedding.trans
    ((OrderEmbedding.ofStrictMono e he).trans
      (Fin.castOrderIso (List.length_ofFn (f := f)).symm).toOrderEmbedding), fun i ↦ ?_⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, List.getElem_ofFn]
  rfl

/-- Insdel distance bound $\mathrm{ED}(y, y^D) \le 2 |D \cap [m]|$ whenever `D.card ≤ m`. -/
theorem insdelDist_applyDelTrunc_le {m : ℕ} {α : Type*} [DecidableEq α]
    (y pad : Fin m → α) (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) :
    insdelDist (List.ofFn y) (List.ofFn (applyDelTrunc (augmentWord y pad) D hD)) ≤
      2 * (D.filter fun j : Fin (2 * m) ↦ j.1 < m).card := by
  classical
  let D1 : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (⟨j.1, by omega⟩ : Fin (2 * m)) ∈ D
  have hD1_eq : D1.card = (D.filter fun j : Fin (2 * m) ↦ j.1 < m).card := by
    refine Finset.card_bij (fun (j : Fin m) _ ↦ (⟨j.1, by omega⟩ : Fin (2 * m)))
      (fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.2, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ by
        rw [Finset.mem_filter] at hj
        exact ⟨⟨j.1, hj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, Fin.ext rfl⟩)
  let S1 : Finset (Fin m) := D1ᶜ
  have hS1_card : S1.card = m - D1.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  let e1 : Fin S1.card ↪o Fin m := S1.orderEmbOfFin rfl
  let w : List α := List.ofFn (fun r : Fin S1.card ↦ y (e1 r))
  have hw_sub_y : w <+ List.ofFn y :=
    sublist_ofFn_comp_strictMono y e1 e1.strictMono
  have he2_ex : ∀ r : Fin S1.card, ∃ idx : Fin m,
      delPreimage D ⟨idx.1, by omega⟩ = ⟨(e1 r).1, by omega⟩ := by
    intro r
    have hmem : e1 r ∈ S1 := Finset.orderEmbOfFin_mem S1 rfl r
    have hnotD : (⟨(e1 r).1, by omega⟩ : Fin (2 * m)) ∉ D := by
      simpa [S1, D1] using hmem
    obtain ⟨idx, hidx⟩ := exists_delPreimage_of_notMem D hnotD
    have hidx_lt : idx.1 < m := by
      have hle := self_le_delPreimage D idx
      rw [hidx] at hle
      exact lt_of_le_of_lt hle (e1 r).2
    exact ⟨⟨idx.1, hidx_lt⟩, hidx⟩
  let e2 : Fin S1.card → Fin m := fun r ↦ Classical.choose (he2_ex r)
  have he2_spec : ∀ r, delPreimage D ⟨(e2 r).1, by omega⟩ = ⟨(e1 r).1, by omega⟩ :=
    fun r ↦ Classical.choose_spec (he2_ex r)
  have he2_strict : StrictMono e2 := by
    intro r₁ r₂ hr
    have h1 : (⟨(e1 r₁).1, by omega⟩ : Fin (2 * m)) < ⟨(e1 r₂).1, by omega⟩ := by
      exact Fin.lt_def.mpr (Fin.lt_def.mp (e1.strictMono hr))
    rw [← he2_spec r₁, ← he2_spec r₂] at h1
    have h2 := (delPreimage_strictMono D).lt_iff_lt.mp h1
    exact Fin.lt_def.mpr h2
  have hw_eq_del : w = List.ofFn (fun r : Fin S1.card ↦
      applyDelTrunc (augmentWord y pad) D hD (e2 r)) := by
    dsimp only [w]
    congr 1
    funext r
    rw [applyDelTrunc_apply, he2_spec r]
    simp [augmentWord_left]
  have hw_sub_del : w <+ List.ofFn (applyDelTrunc (augmentWord y pad) D hD) := by
    rw [hw_eq_del]
    exact sublist_ofFn_comp_strictMono (applyDelTrunc (augmentWord y pad) D hD) e2 he2_strict
  have hlcs_le : S1.card ≤ lcsLength (List.ofFn y)
      (List.ofFn (applyDelTrunc (augmentWord y pad) D hD)) := by
    have h := length_le_lcsLength_of_sublist hw_sub_y hw_sub_del
    simpa [w] using h
  have hins := insdelDist_add_two_mul_lcsLength (List.ofFn y)
    (List.ofFn (applyDelTrunc (augmentWord y pad) D hD))
  rw [List.length_ofFn, List.length_ofFn] at hins
  have hD1_le : D1.card ≤ m := Finset.card_le_univ D1 |>.trans_eq (Fintype.card_fin m)
  rw [← hD1_eq]
  omega

theorem insdelDist_applyDelTrunc_real_le {m : ℕ} {α : Type*} [DecidableEq α]
    (y pad : Fin m → α) (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) {δ : ℝ}
    (hD1 : ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) ≤ δ * (m : ℝ)) :
    (insdelDist (List.ofFn y) (List.ofFn (applyDelTrunc (augmentWord y pad) D hD)) : ℝ) ≤
      δ * (2 * (m : ℝ)) := by
  have hnat : (insdelDist (List.ofFn y)
      (List.ofFn (applyDelTrunc (augmentWord y pad) D hD)) : ℝ) ≤
      2 * ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) := by
    exact_mod_cast insdelDist_applyDelTrunc_le y pad D hD
  linarith

theorem insdelDist_applyDelLenM_real_le {m : ℕ} {α : Type*} [DecidableEq α]
    (y pad : Fin m → α) (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) {δ : ℝ}
    (hD1 : ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) ≤ δ * (m : ℝ)) :
    (insdelDist (List.ofFn y) (List.ofFn (applyDelLenM y pad D)) : ℝ) ≤
      δ * (2 * (m : ℝ)) := by
  rw [applyDelLenM_eq_applyDelTrunc y pad D hD]
  exact insdelDist_applyDelTrunc_real_le y pad D hD hD1

/-! ### Lifting query tuples $Q^D$ and rule evaluation equivalence -/

/-- Lift a query subset `Q ⊆ Fin m` through `delPreimage D` to `Fin (2 * m)` when `D.card ≤ m`. -/
def liftQuerySet {m : ℕ} (D : Finset (Fin (2 * m))) (hD : D.card ≤ m)
    (Q : Finset (Fin m)) : Finset (Fin (2 * m)) :=
  Q.image fun j ↦ delPreimage D ⟨j.1, by omega⟩

@[simp]
theorem mem_liftQuerySet_iff {m : ℕ} (D : Finset (Fin (2 * m))) (hD : D.card ≤ m)
    (Q : Finset (Fin m)) (k : Fin (2 * m)) :
    k ∈ liftQuerySet D hD Q ↔ ∃ j ∈ Q, delPreimage D ⟨j.1, by omega⟩ = k := by
  simp [liftQuerySet]

theorem liftQuerySet_injOn {m : ℕ} (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) :
    Function.Injective (fun j : Fin m ↦ delPreimage D ⟨j.1, by omega⟩) := by
  intro j₁ j₂ h
  have h1 := delPreimage_injective D h
  exact Fin.ext (by simpa using congrArg Fin.val h1)

@[simp]
theorem card_liftQuerySet {m : ℕ} (D : Finset (Fin (2 * m))) (hD : D.card ≤ m)
    (Q : Finset (Fin m)) :
    (liftQuerySet D hD Q).card = Q.card :=
  Finset.card_image_of_injective Q (liftQuerySet_injOn D hD)

/-- Lift a `NonAdaptiveRule` on `Fin m` (padded to exact size `q` when `q ≤ m`) to a
`q`-element subset $Q^D \subseteq \mathrm{Fin}\,(2 m)$. -/
noncomputable def liftRuleQueries {α β : Type*} {m q : ℕ} (hqm : q ≤ m)
    (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) (r : NonAdaptiveRule α β m q) :
    {Q : Finset (Fin (2 * m)) // Q.card = q} :=
  let rq := r.toExactQueryRule hqm
  ⟨liftQuerySet D hD rq.queries, (card_liftQuerySet D hD rq.queries).trans rq.card_eq⟩

private noncomputable def liftedRuleCombiner {α β : Type*} {m q : ℕ} (hqm : q ≤ m)
    (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) (r : NonAdaptiveRule α β m q) :
    ((liftRuleQueries hqm D hD r).1 → α) → β :=
  let rq := r.toExactQueryRule hqm
  fun v ↦ rq.combine fun j ↦
    v ⟨delPreimage D ⟨j.1.1, by omega⟩, by
      change delPreimage D ⟨j.1.1, by omega⟩ ∈ liftQuerySet D hD rq.queries
      rw [mem_liftQuerySet_iff]
      exact ⟨j.1, j.2, rfl⟩⟩

private theorem liftedRuleCombiner_apply {α β : Type*} {m q : ℕ} (hqm : q ≤ m)
    (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) (r : NonAdaptiveRule α β m q)
    (y' : Fin (2 * m) → α) :
    liftedRuleCombiner hqm D hD r (fun k ↦ y' k.1) = r.eval (applyDelTrunc y' D hD) := by
  have h1 : liftedRuleCombiner hqm D hD r (fun k ↦ y' k.1) =
      (r.toExactQueryRule hqm).eval (applyDelTrunc y' D hD) := by
    rw [ExactQueryRule.eval_def]
    dsimp only [liftedRuleCombiner, applyDelTrunc]
  rw [h1, NonAdaptiveRule.eval_toExactQueryRule]

private theorem nonAdaptiveRule_finite {m q : ℕ} :
    Finite (NonAdaptiveRule Bool Bool m q) :=
  Finite.of_injective
    (fun r : NonAdaptiveRule Bool Bool m q ↦
      (r.queries, fun f : Fin m → Bool ↦ r.combine (fun j ↦ f j.1)))
    (fun r₁ r₂ h ↦ by
      have hq : r₁.queries = r₂.queries := congrArg Prod.fst h
      cases r₁ with
      | mk Q₁ c₁ g₁ =>
        cases r₂ with
        | mk Q₂ c₂ g₂ =>
          dsimp only at hq h
          subst hq
          congr
          funext v
          let f : Fin m → Bool := fun j ↦ if hj : j ∈ Q₁ then v ⟨j, hj⟩ else false
          have hf := congrArg (fun p ↦ p.2 f) h
          dsimp only at hf
          have h1 : (fun j : Q₁ ↦ f j.1) = v := by
            ext j
            simp [f, j.2]
          rwa [h1] at hf)

/-! ### Hitting Lemma for $\mathsf{Good}_i$ (Lemma 1) -/

/-- Good deletion-set predicate: at most `m` deletions in `[2 m]` and `≤ δ m` in `[m]`. -/
def IsGoodDelSet (m : ℕ) (δ : ℝ) (D : Finset (Fin (2 * m))) : Prop :=
  D.card ≤ m ∧ ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) ≤ δ * (m : ℝ)

/-- Probability mass assigned by `Ddist` to good deletion sets `IsGoodDelSet m δ`. -/
noncomputable def goodDelProb (m : ℕ) (δ : ℝ) (Ddist : PMF (Finset (Fin (2 * m)))) : ℝ := by
  classical
  exact ∑ D : Finset (Fin (2 * m)), if IsGoodDelSet m δ D then (Ddist D).toReal else 0

/-- Probability mass assigned by `Ddist` to bad deletion sets `¬ IsGoodDelSet m δ`. -/
noncomputable def badDelProb (m : ℕ) (δ : ℝ) (Ddist : PMF (Finset (Fin (2 * m)))) : ℝ := by
  classical
  exact ∑ D : Finset (Fin (2 * m)), if IsGoodDelSet m δ D then 0 else (Ddist D).toReal

theorem goodDelProb_add_badDelProb (m : ℕ) (δ : ℝ) (Ddist : PMF (Finset (Fin (2 * m)))) :
    goodDelProb m δ Ddist + badDelProb m δ Ddist = 1 := by
  classical
  dsimp only [goodDelProb, badDelProb]
  rw [← Finset.sum_add_distrib]
  have h1 : (∑ D : Finset (Fin (2 * m)),
      ((if IsGoodDelSet m δ D then (Ddist D).toReal else 0) +
        (if IsGoodDelSet m δ D then 0 else (Ddist D).toReal))) =
      ∑ D : Finset (Fin (2 * m)), (Ddist D).toReal := by
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    split_ifs <;> ring
  rw [h1]
  have hts := Ddist.tsum_coe
  rw [tsum_fintype] at hts
  rw [← ENNReal.toReal_sum (fun D _ ↦ Ddist.apply_ne_top D), hts, ENNReal.toReal_one]

theorem one_sub_badDelProb_eq_goodDelProb (m : ℕ) (δ : ℝ)
    (Ddist : PMF (Finset (Fin (2 * m)))) :
    1 - badDelProb m δ Ddist = goodDelProb m δ Ddist := by
  linarith [goodDelProb_add_badDelProb m δ Ddist]

/-- Hitting probability for a fixed deletion set `D`: probability over `r ~ μDec` that
`D.card ≤ m` and `Q^D ∈ stdGoodSet C q ε i`. -/
noncomputable def hitProbGivenDel {n m q : ℕ} (C : (Fin n → Bool) → (Fin m → Bool))
    (hqm : q ≤ m) (ε : ℝ) (i : Fin n) (μDec : PMF (NonAdaptiveRule Bool Bool m q))
    (D : Finset (Fin (2 * m))) : ℝ := by
  classical
  exact if hD : D.card ≤ m then
    (((μDec.map fun r ↦
      decide (liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i)) true)).toReal
  else 0

theorem hitProbGivenDel_nonneg {n m q : ℕ} (C : (Fin n → Bool) → (Fin m → Bool))
    (hqm : q ≤ m) (ε : ℝ) (i : Fin n) (μDec : PMF (NonAdaptiveRule Bool Bool m q))
    (D : Finset (Fin (2 * m))) :
    0 ≤ hitProbGivenDel C hqm ε i μDec D := by
  classical
  dsimp only [hitProbGivenDel]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem hitProbGivenDel_eq_zero_of_gt {n m q : ℕ}
    (C : (Fin n → Bool) → (Fin m → Bool)) (hqm : q ≤ m) (ε : ℝ) (i : Fin n)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) {D : Finset (Fin (2 * m))} (hD : ¬ D.card ≤ m) :
    hitProbGivenDel C hqm ε i μDec D = 0 := by
  classical
  simp [hitProbGivenDel, hD]

theorem hitProbGivenDel_eq_tsum {n m q : ℕ} (C : (Fin n → Bool) → (Fin m → Bool))
    (hqm : q ≤ m) (ε : ℝ) (i : Fin n) (μDec : PMF (NonAdaptiveRule Bool Bool m q))
    {D : Finset (Fin (2 * m))} (hD : D.card ≤ m) :
    hitProbGivenDel C hqm ε i μDec D =
      ∑' r : NonAdaptiveRule Bool Bool m q,
        if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (μDec r).toReal else 0 := by
  classical
  let inst : Fintype (NonAdaptiveRule Bool Bool m q) := @Fintype.ofFinite _ nonAdaptiveRule_finite
  rw [hitProbGivenDel]
  simp only [hD, ↓reduceDIte]
  rw [PMF.map_apply, tsum_fintype, tsum_fintype]
  rw [ENNReal.toReal_sum (fun r _ ↦ by split_ifs <;> simp [μDec.apply_ne_top r])]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i <;> simp [hr]

/-- Upper bound on average decoding success over uniform `(x, pad)` for a fixed deletion set `D`
with `D.card ≤ m` in terms of `hitProbGivenDel`. -/
private theorem avg_decProb_le_hitProb {n m q : ℕ} (C : (Fin n → Bool) → (Fin m → Bool))
    (hqm : q ≤ m) (ε : ℝ) (i : Fin n)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) {D : Finset (Fin (2 * m))} (hD : D.card ≤ m) :
    ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
      ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
        nonAdaptiveDecProb μDec (applyDelTrunc (augmentWord (C x) pad) D hD) (x i) ≤
      hitProbGivenDel C hqm ε i μDec D +
        (1 / 2 + ε / 4) * (1 - hitProbGivenDel C hqm ε i μDec D) := by
  classical
  let inst : Fintype (NonAdaptiveRule Bool Bool m q) := @Fintype.ofFinite _ nonAdaptiveRule_finite
  let μPad : PMF (Fin m → Bool) := uniformFintype (Fin m → Bool)
  have hLHS : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
      ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
        nonAdaptiveDecProb μDec (applyDelTrunc (augmentWord (C x) pad) D hD) (x i) =
      ∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal *
        ∑ ω : (Fin n → Bool) × (Fin m → Bool),
          if r.eval (applyDelTrunc (augmentWord (C ω.1) ω.2) D hD) = ω.1 i then
            (msgPadPMF n μPad ω).toReal
          else 0 := by
    have hdec : ∀ (x : Fin n → Bool) (pad : Fin m → Bool),
        nonAdaptiveDecProb μDec (applyDelTrunc (augmentWord (C x) pad) D hD) (x i) =
          ∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal *
            if r.eval (applyDelTrunc (augmentWord (C x) pad) D hD) = x i then 1 else 0 := by
      intro x pad
      rw [nonAdaptiveDecProb_def, pmfEventProb_eq_toReal_tsum, tsum_fintype,
        ENNReal.toReal_sum (fun r _ ↦ by split_ifs <;> simp [μDec.apply_ne_top r])]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hdec]
    have hswap1 : ∀ x : Fin n → Bool,
        (∑ pad : Fin m → Bool, ∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal *
          if r.eval (applyDelTrunc (augmentWord (C x) pad) D hD) = x i then 1 else 0) =
        ∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal *
          ∑ pad : Fin m → Bool,
            if r.eval (applyDelTrunc (augmentWord (C x) pad) D hD) = x i then 1 else 0 := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hswap1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have hmsg : ∀ (x : Fin n → Bool) (pad : Fin m → Bool),
        (msgPadPMF n μPad (x, pad)).toReal = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by
      intro x pad
      rw [msgPadPMF_toReal]
      simp [μPad, Fintype.card_fin, Fintype.card_bool]
    have h2 : (∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
        if r.eval (applyDelTrunc (augmentWord (C x) pad) D hD) = x i then
          (msgPadPMF n μPad (x, pad)).toReal
        else 0) =
        ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
          if r.eval (applyDelTrunc (augmentWord (C x) pad) D hD) = x i then 1 else 0 := by
      simp_rw [hmsg]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun pad _ ↦ by split_ifs <;> ring
    rw [h2]
    ring
  rw [hLHS, hitProbGivenDel_eq_tsum C hqm ε i μDec hD, tsum_fintype]
  have hsum_mu : (∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal) = 1 := by
    have hts := μDec.tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun r _ ↦ μDec.apply_ne_top r), hts, ENNReal.toReal_one]
  have hterm : ∀ r : NonAdaptiveRule Bool Bool m q,
      (μDec r).toReal * ∑ ω : (Fin n → Bool) × (Fin m → Bool),
          (if r.eval (applyDelTrunc (augmentWord (C ω.1) ω.2) D hD) = ω.1 i then
            (msgPadPMF n μPad ω).toReal
          else 0) ≤
        (if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (μDec r).toReal else 0) +
          (1 / 2 + ε / 4) *
            ((μDec r).toReal -
              if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (μDec r).toReal else 0) := by
    intro r
    have hmu_nn : 0 ≤ (μDec r).toReal := ENNReal.toReal_nonneg
    by_cases hr : liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i
    · simp only [hr, ↓reduceIte, sub_self, mul_zero, add_zero]
      refine mul_le_of_le_one_right hmu_nn ?_
      calc
        (∑ ω : (Fin n → Bool) × (Fin m → Bool),
            if r.eval (applyDelTrunc (augmentWord (C ω.1) ω.2) D hD) = ω.1 i then
              (msgPadPMF n μPad ω).toReal
            else 0)
          ≤ ∑ ω : (Fin n → Bool) × (Fin m → Bool), (msgPadPMF n μPad ω).toReal :=
            Finset.sum_le_sum fun ω _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        _ = 1 := by
            have hts := (msgPadPMF n μPad).tsum_coe
            rw [tsum_fintype] at hts
            rw [← ENNReal.toReal_sum (fun ω _ ↦ (msgPadPMF n μPad).apply_ne_top ω),
              hts, ENNReal.toReal_one]
    · simp only [hr, ↓reduceIte, zero_add, sub_zero]
      rw [mem_goodSet_iff, isGoodQuery_def] at hr
      push Not at hr
      have hbad := hr (liftedRuleCombiner hqm D hD r)
      have heq_comb : ∀ ω : (Fin n → Bool) × (Fin m → Bool),
          r.eval (applyDelTrunc (augmentWord (C ω.1) ω.2) D hD) =
            liftedRuleCombiner hqm D hD r (fun j ↦ augmentWord (C ω.1) ω.2 j.1) := by
        intro ω
        exact (liftedRuleCombiner_apply hqm D hD r (augmentWord (C ω.1) ω.2)).symm
      simp_rw [heq_comb]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hbad.le hmu_nn
  calc
    (∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal *
        ∑ ω : (Fin n → Bool) × (Fin m → Bool),
          if r.eval (applyDelTrunc (augmentWord (C ω.1) ω.2) D hD) = ω.1 i then
            (msgPadPMF n μPad ω).toReal
          else 0)
      ≤ ∑ r : NonAdaptiveRule Bool Bool m q,
          ((if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (μDec r).toReal else 0) +
            (1 / 2 + ε / 4) *
              ((μDec r).toReal -
                if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then
                  (μDec r).toReal
                else 0)) :=
        Finset.sum_le_sum fun r _ ↦ hterm r
    _ = (∑ r : NonAdaptiveRule Bool Bool m q,
            if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (μDec r).toReal else 0) +
          (1 / 2 + ε / 4) *
            (1 - ∑ r : NonAdaptiveRule Bool Bool m q,
              if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (μDec r).toReal else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_mu]

/-- Hitting probability under a deletion-set distribution `Ddist`: probability over `D ~ Ddist` and
`r ~ μDec` that `D.card ≤ m` and `Q^D ∈ stdGoodSet C q ε i`. -/
noncomputable def delHitProb {n m q : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (hqm : q ≤ m)
    (ε : ℝ) (i : Fin n) (Ddist : PMF (Finset (Fin (2 * m))))
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) : ℝ :=
  ∑ D : Finset (Fin (2 * m)), (Ddist D).toReal * hitProbGivenDel C hqm ε i μDec D

theorem delHitProb_eq_sum_rule {n m q : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (hqm : q ≤ m)
    (ε : ℝ) (i : Fin n) (Ddist : PMF (Finset (Fin (2 * m))))
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) :
    delHitProb C hqm ε i Ddist μDec =
      ∑ D : Finset (Fin (2 * m)), (Ddist D).toReal *
        if hD : D.card ≤ m then
          ∑' r : NonAdaptiveRule Bool Bool m q,
            if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (μDec r).toReal else 0
        else 0 := by
  dsimp only [delHitProb]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  by_cases hD : D.card ≤ m
  · rw [hitProbGivenDel_eq_tsum C hqm ε i μDec hD]
    simp only [hD, ↓reduceDIte]
  · simp [hitProbGivenDel_eq_zero_of_gt C hqm ε i μDec hD, hD]

/-- **Lemma 1 (single-deletion-set form)**: for any non-adaptive `(q, δ, ε)`-insdel LDC `C` with
decoder `Dec` and any fixed good deletion set `D` (`|D| ≤ m` and `|D ∩ [m]| ≤ δ m`), `Dec` hits
`Good_i` with probability at least `3 * ε / 2`. -/
theorem hitProbGivenDel_ge_of_isNonAdaptiveInsdelLDC {q n m : ℕ} {δ ε : ℝ}
    {C : (Fin n → Bool) → (Fin m → Bool)}
    {Dec : NonAdaptiveDecoder Bool Bool n q}
    (hDec : ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → Bool),
      (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin n, nonAdaptiveDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε)
    (hqm : q ≤ m) (hε0 : 0 < ε)
    {D : Finset (Fin (2 * m))} (hD : IsGoodDelSet m δ D) (i : Fin n) :
    3 * ε / 2 ≤ hitProbGivenDel C hqm ε i (Dec m i) D := by
  have hlow : 1 / 2 + ε ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
      ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
        nonAdaptiveDecProb (Dec m i) (applyDelTrunc (augmentWord (C x) pad) D hD.1) (x i) := by
    have hpt : ∀ (x : Fin n → Bool) (pad : Fin m → Bool),
        1 / 2 + ε ≤ nonAdaptiveDecProb (Dec m i)
          (applyDelTrunc (augmentWord (C x) pad) D hD.1) (x i) := fun x pad ↦
      hDec x _ (insdelDist_applyDelTrunc_real_le (C x) pad D hD.1 hD.2) i
    calc
      1 / 2 + ε = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
          ∑ _x : Fin n → Bool, ∑ _pad : Fin m → Bool, (1 / 2 + ε) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
        field_simp [h2n, h2m]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
          Finset.sum_le_sum fun pad _ ↦ hpt x pad) (by positivity)
  have hup := avg_decProb_le_hitProb C hqm ε i (Dec m i) hD.1
  have hcomb : 1 / 2 + ε ≤ hitProbGivenDel C hqm ε i (Dec m i) D +
      (1 / 2 + ε / 4) * (1 - hitProbGivenDel C hqm ε i (Dec m i) D) := hlow.trans hup
  have hfac : (1 / 2 - ε / 4) * hitProbGivenDel C hqm ε i (Dec m i) D ≥ 3 * ε / 4 := by
    linarith
  have hmul : (3 * ε / 4) * 2 ≤ (hitProbGivenDel C hqm ε i (Dec m i) D) := by
    have hcoeff : 1 / 2 - ε / 4 ≤ 1 / 2 := by linarith
    have hnn := hitProbGivenDel_nonneg C hqm ε i (Dec m i) D
    nlinarith
  linarith

/-- **Lemma 1 (`lem:hitting`, `prelim.tex:103-118`)** over a deletion distribution `Ddist` putting
probability at least `1 - p_bad` on `IsGoodDelSet m δ`:
`delHitProb C hqm ε i Ddist (Dec m i) ≥ (3 * ε / 2) * (1 - p_bad)`. -/
theorem prob_hit_goodSet_of_isNonAdaptiveInsdelLDC {q n m : ℕ} {δ ε p_bad : ℝ}
    {C : (Fin n → Bool) → (Fin m → Bool)}
    {Dec : NonAdaptiveDecoder Bool Bool n q}
    (hDec : ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → Bool),
      (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin n, nonAdaptiveDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε)
    (hqm : q ≤ m) (hε0 : 0 < ε)
    (Ddist : PMF (Finset (Fin (2 * m))))
    (hgood : 1 - p_bad ≤ goodDelProb m δ Ddist)
    (i : Fin n) :
    (3 * ε / 2) * (1 - p_bad) ≤ delHitProb C hqm ε i Ddist (Dec m i) := by
  classical
  have hterm : ∀ D : Finset (Fin (2 * m)),
      (if IsGoodDelSet m δ D then (3 * ε / 2) * (Ddist D).toReal else 0) ≤
        (Ddist D).toReal * hitProbGivenDel C hqm ε i (Dec m i) D := by
    intro D
    by_cases hD : IsGoodDelSet m δ D
    · simp only [hD, ↓reduceIte]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (hitProbGivenDel_ge_of_isNonAdaptiveInsdelLDC hDec hqm hε0 hD i)
        ENNReal.toReal_nonneg
    · simp only [hD, ↓reduceIte]
      exact mul_nonneg ENNReal.toReal_nonneg (hitProbGivenDel_nonneg C hqm ε i (Dec m i) D)
  calc
    (3 * ε / 2) * (1 - p_bad)
      ≤ (3 * ε / 2) * goodDelProb m δ Ddist := mul_le_mul_of_nonneg_left hgood (by linarith)
    _ = ∑ D : Finset (Fin (2 * m)),
          if IsGoodDelSet m δ D then (3 * ε / 2) * (Ddist D).toReal else 0 := by
        dsimp only [goodDelProb]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
    _ ≤ delHitProb C hqm ε i Ddist (Dec m i) := Finset.sum_le_sum fun D _ ↦ hterm D

/-- Oblivious deletion channel derived from a deletion-set distribution `Ddist`: appends `m` uniform
random bits, applies `D ~ Ddist`, and truncates/pads back to length `m`. -/
noncomputable def obliviousDelChannel {m : ℕ} (Ddist : PMF (Finset (Fin (2 * m)))) :
    BoolChannel m :=
  fun s ↦ (uniformFintype (Fin m → Bool)).bind fun pad ↦
    Ddist.map fun D ↦ applyDelLenM s pad D

private noncomputable def obliviousDelPrivKeyAdversary {n m : ℕ}
    (Ddist : PMF (Finset (Fin (2 * m)))) : PrivKeyAdversary Bool n m :=
  fun _ s ↦ (obliviousDelChannel Ddist s).map fun y ↦ ⟨m, y⟩

private theorem exists_le_of_tsum_pmf_mul_le {Key : Type*} (μ : PMF Key) {f : Key → ℝ}
    {c : ℝ} (hsum : ∑' R : Key, (μ R).toReal * f R ≤ c)
    (hsumm : Summable fun R : Key ↦ (μ R).toReal * f R) :
    ∃ R : Key, μ R ≠ 0 ∧ f R ≤ c := by
  by_contra hnot
  push Not at hnot
  have hts_eq : (∑' R : Key, (μ R).toReal) = 1 := by
    have hts := μ.tsum_coe
    rw [← ENNReal.tsum_toReal_eq (fun R ↦ μ.apply_ne_top R), hts, ENNReal.toReal_one]
  have hsumm_mu : Summable fun R : Key ↦ (μ R).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumm_c : Summable fun R : Key ↦ (μ R).toReal * c := hsumm_mu.mul_right c
  obtain ⟨R₀, hR₀⟩ := μ.support_nonempty
  have hR₀_ne : μ R₀ ≠ 0 := hR₀
  have hR₀_pos : 0 < (μ R₀).toReal := ENNReal.toReal_pos hR₀_ne (μ.apply_ne_top R₀)
  have hle : (fun R : Key ↦ (μ R).toReal * c) ≤ fun R : Key ↦ (μ R).toReal * f R := by
    intro R
    by_cases hμ : μ R = 0
    · simp [hμ]
    · have hcR := hnot R hμ
      exact mul_le_mul_of_nonneg_left hcR.le ENNReal.toReal_nonneg
  have hlt_R₀ : (μ R₀).toReal * c < (μ R₀).toReal * f R₀ :=
    mul_lt_mul_of_pos_left (hnot R₀ hR₀_ne) hR₀_pos
  have hstrict := hsumm_c.tsum_lt_tsum hle hlt_R₀ hsumm
  rw [tsum_mul_right, hts_eq, one_mul] at hstrict
  linarith

private theorem obliviousDelChannel_expect {m : ℕ} (s : Fin m → Bool)
    (Ddist : PMF (Finset (Fin (2 * m)))) (φ : (Fin m → Bool) → ℝ) :
    ∑ y : Fin m → Bool, (obliviousDelChannel Ddist s y).toReal * φ y =
      ((2 : ℝ) ^ m)⁻¹ * ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
        (Ddist D).toReal * φ (applyDelLenM s pad D) := by
  classical
  have hpt : ∀ y : Fin m → Bool, (obliviousDelChannel Ddist s y).toReal =
      ((2 : ℝ) ^ m)⁻¹ * ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
        if applyDelLenM s pad D = y then (Ddist D).toReal else 0 := by
    intro y
    dsimp only [obliviousDelChannel]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun pad _ ↦
      ENNReal.mul_ne_top ((uniformFintype _).apply_ne_top pad) ((Ddist.map _).apply_ne_top y))]
    have hunif : ∀ pad : Fin m → Bool,
        ((uniformFintype (Fin m → Bool) pad) *
          (Ddist.map (fun D ↦ applyDelLenM s pad D)) y).toReal =
          ((2 : ℝ) ^ m)⁻¹ * ∑ D : Finset (Fin (2 * m)),
            if applyDelLenM s pad D = y then (Ddist D).toReal else 0 := by
      intro pad
      rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum
        (fun D _ ↦ by split_ifs <;> simp [Ddist.apply_ne_top D])]
      congr 1
      · simp [Fintype.card_fin, Fintype.card_bool]
      · refine Finset.sum_congr rfl fun D _ ↦ ?_
        by_cases h : applyDelLenM s pad D = y
        · simp [h]
        · have h' : y ≠ applyDelLenM s pad D := Ne.symm h
          simp [h, h']
    simp_rw [hunif, ← Finset.mul_sum]
  simp_rw [hpt]
  have hpull : (∑ y : Fin m → Bool, (((2 : ℝ) ^ m)⁻¹ * ∑ pad : Fin m → Bool,
      ∑ D : Finset (Fin (2 * m)), if applyDelLenM s pad D = y then (Ddist D).toReal else 0) * φ y) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ y : Fin m → Bool, ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
        (if applyDelLenM s pad D = y then (Ddist D).toReal else 0) * φ y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun pad _ ↦ Finset.sum_mul _ _ _
  rw [hpull]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pad _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  simp

/-- Distance tail bound for `obliviousDelChannel`: for every input string `s : Fin m → Bool`,
the probability that `insdelDist s s' > 2 δ m` is at most `badDelProb m δ Ddist`. -/
theorem obliviousDelChannel_insdelDist_gt_le {m : ℕ} (δ : ℝ)
    (Ddist : PMF (Finset (Fin (2 * m)))) (s : Fin m → Bool) :
    (∑ s' : Fin m → Bool,
      if δ * (2 * (m : ℝ)) < (insdelDist (List.ofFn s) (List.ofFn s') : ℝ)
        then (obliviousDelChannel Ddist s s').toReal else 0) ≤
      badDelProb m δ Ddist := by
  classical
  let φ (y : Fin m → Bool) : ℝ :=
    if δ * (2 * (m : ℝ)) < (insdelDist (List.ofFn s) (List.ofFn y) : ℝ) then 1 else 0
  have hLHS : (∑ s' : Fin m → Bool,
      if δ * (2 * (m : ℝ)) < (insdelDist (List.ofFn s) (List.ofFn s') : ℝ)
        then (obliviousDelChannel Ddist s s').toReal else 0) =
      ∑ s' : Fin m → Bool, (obliviousDelChannel Ddist s s').toReal * φ s' :=
    Finset.sum_congr rfl fun s' _ ↦ by dsimp only [φ]; split_ifs <;> ring
  rw [hLHS, obliviousDelChannel_expect s Ddist φ]
  have hpad : ∀ pad : Fin m → Bool,
      (∑ D : Finset (Fin (2 * m)), (Ddist D).toReal * φ (applyDelLenM s pad D)) ≤
        badDelProb m δ Ddist := by
    intro pad
    dsimp only [badDelProb]
    refine Finset.sum_le_sum fun D _ ↦ ?_
    by_cases hD : IsGoodDelSet m δ D
    · have hle := insdelDist_applyDelLenM_real_le s pad D hD.1 hD.2
      have hnot : ¬ (δ * (2 * (m : ℝ)) <
          (insdelDist (List.ofFn s) (List.ofFn (applyDelLenM s pad D)) : ℝ)) :=
        not_lt.mpr hle
      simp [φ, hD, hnot]
    · simp only [hD, ↓reduceIte, φ]
      split_ifs <;> simp [ENNReal.toReal_nonneg]
  calc
    ((2 : ℝ) ^ m)⁻¹ * ∑ pad : Fin m → Bool,
        ∑ D : Finset (Fin (2 * m)), (Ddist D).toReal * φ (applyDelLenM s pad D)
      ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ _pad : Fin m → Bool, badDelProb m δ Ddist :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pad _ ↦ hpad pad) (by positivity)
    _ = badDelProb m δ Ddist := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
        field_simp [h2m]

private theorem avg_decProb_applyDelLenM_le_delHitProb {n m q : ℕ}
    (C : (Fin n → Bool) → (Fin m → Bool)) (hqm : q ≤ m) {δ ε p_bad : ℝ}
    (hε : 0 ≤ ε) (i : Fin n)
    (Ddist : PMF (Finset (Fin (2 * m))))
    (hbad : badDelProb m δ Ddist ≤ p_bad)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) :
    ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
      ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
        (Ddist D).toReal * nonAdaptiveDecProb μDec (applyDelLenM (C x) pad D) (x i) ≤
      delHitProb C hqm ε i Ddist μDec +
        (1 / 2 + ε / 4) * (1 - delHitProb C hqm ε i Ddist μDec) + p_bad := by
  classical
  have hsum_D : (∑ D : Finset (Fin (2 * m)), (Ddist D).toReal) = 1 := by
    have hts := Ddist.tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun D _ ↦ Ddist.apply_ne_top D), hts, ENNReal.toReal_one]
  have hswap : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
      ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
        (Ddist D).toReal * nonAdaptiveDecProb μDec (applyDelLenM (C x) pad D) (x i) =
      ∑ D : Finset (Fin (2 * m)), (Ddist D).toReal *
        (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
          ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
            nonAdaptiveDecProb μDec (applyDelLenM (C x) pad D) (x i)) := by
    have hinner : ∀ x : Fin n → Bool,
        (∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
          (Ddist D).toReal * nonAdaptiveDecProb μDec (applyDelLenM (C x) pad D) (x i)) =
        ∑ D : Finset (Fin (2 * m)), (Ddist D).toReal *
          ∑ pad : Fin m → Bool, nonAdaptiveDecProb μDec (applyDelLenM (C x) pad D) (x i) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [← Finset.mul_sum]
    ring
  rw [hswap]
  have hpt : ∀ D : Finset (Fin (2 * m)),
      (Ddist D).toReal *
        (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
          ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
            nonAdaptiveDecProb μDec (applyDelLenM (C x) pad D) (x i)) ≤
      (Ddist D).toReal * hitProbGivenDel C hqm ε i μDec D +
        (1 / 2 + ε / 4) * ((Ddist D).toReal - (Ddist D).toReal * hitProbGivenDel C hqm ε i μDec D) +
        (if IsGoodDelSet m δ D then 0 else (Ddist D).toReal) := by
    intro D
    have hD_nn : 0 ≤ (Ddist D).toReal := ENNReal.toReal_nonneg
    by_cases hD : D.card ≤ m
    · have heq : (∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
          nonAdaptiveDecProb μDec (applyDelLenM (C x) pad D) (x i)) =
          ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
            nonAdaptiveDecProb μDec (applyDelTrunc (augmentWord (C x) pad) D hD) (x i) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun pad _ ↦ ?_
        rw [applyDelLenM_eq_applyDelTrunc (C x) pad D hD]
      rw [heq]
      have hle := mul_le_mul_of_nonneg_left
        (avg_decProb_le_hitProb C hqm ε i μDec hD) hD_nn
      have hbad_nn : 0 ≤ if IsGoodDelSet m δ D then (0 : ℝ) else (Ddist D).toReal := by
        split_ifs <;> [exact le_rfl; exact hD_nn]
      linarith
    · have hnotGood : ¬ IsGoodDelSet m δ D := fun h ↦ hD h.1
      have hhit0 : hitProbGivenDel C hqm ε i μDec D = 0 :=
        hitProbGivenDel_eq_zero_of_gt C hqm ε i μDec hD
      simp only [hnotGood, ↓reduceIte, hhit0, mul_zero, zero_add, sub_zero]
      have havg_le1 : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
          ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
            nonAdaptiveDecProb μDec (applyDelLenM (C x) pad D) (x i) ≤ 1 := by
        calc
          ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
              ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
                nonAdaptiveDecProb μDec (applyDelLenM (C x) pad D) (x i)
            ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
                ∑ _x : Fin n → Bool, ∑ _pad : Fin m → Bool, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
                Finset.sum_le_sum fun pad _ ↦ nonAdaptiveDecProb_le_one _ _ _) (by positivity)
          _ = 1 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
              have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
              have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
              field_simp [h2n, h2m]
      have h1 : (Ddist D).toReal *
          (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
            ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
              nonAdaptiveDecProb μDec (applyDelLenM (C x) pad D) (x i)) ≤ (Ddist D).toReal :=
        mul_le_of_le_one_right hD_nn havg_le1
      have hpos : 0 ≤ (1 / 2 + ε / 4) * (Ddist D).toReal :=
        mul_nonneg (by linarith) hD_nn
      linarith
  calc
    ∑ D : Finset (Fin (2 * m)), (Ddist D).toReal *
        (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
          ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool,
            nonAdaptiveDecProb μDec (applyDelLenM (C x) pad D) (x i))
      ≤ ∑ D : Finset (Fin (2 * m)),
          ((Ddist D).toReal * hitProbGivenDel C hqm ε i μDec D +
            (1 / 2 + ε / 4) *
              ((Ddist D).toReal - (Ddist D).toReal * hitProbGivenDel C hqm ε i μDec D) +
            (if IsGoodDelSet m δ D then 0 else (Ddist D).toReal)) :=
        Finset.sum_le_sum fun D _ ↦ hpt D
    _ = delHitProb C hqm ε i Ddist μDec +
          (1 / 2 + ε / 4) * (1 - delHitProb C hqm ε i Ddist μDec) + badDelProb m δ Ddist := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hsum_D]
        rfl
    _ ≤ delHitProb C hqm ε i Ddist μDec +
          (1 / 2 + ε / 4) * (1 - delHitProb C hqm ε i Ddist μDec) + p_bad := by
        linarith

/-- **Channel-on-average Hitting Lemma**: if `C` is non-adaptively `(q, ε)`-locally decodable on
average for `obliviousDelChannel Ddist` and `Ddist` fails `IsGoodDelSet m δ` with probability at
most `p_bad`, then `delHitProb C hqm ε i Ddist (Dec m i) ≥ 3 * ε / 2 - 2 * p_bad`. -/
theorem prob_hit_goodSet_of_channel {q n m : ℕ} {δ ε p_bad : ℝ}
    {C : (Fin n → Bool) → (Fin m → Bool)}
    {Dec : NonAdaptiveDecoder Bool Bool n q}
    (Ddist : PMF (Finset (Fin (2 * m))))
    (hDec : ∀ i : Fin n,
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
        (obliviousDelChannel Ddist (C x) y).toReal * nonAdaptiveDecProb (Dec m i) y (x i) ≥
        1 / 2 + ε)
    (hqm : q ≤ m) (hε0 : 0 < ε)
    (hbad : badDelProb m δ Ddist ≤ p_bad)
    (i : Fin n) :
    3 * ε / 2 - 2 * p_bad ≤ delHitProb C hqm ε i Ddist (Dec m i) := by
  have hlow : 1 / 2 + ε ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
      ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
        (Ddist D).toReal *
          nonAdaptiveDecProb (Dec m i) (applyDelLenM (C x) pad D) (x i) := by
    have h := hDec i
    have hexp : ∀ x : Fin n → Bool,
        (∑ y : Fin m → Bool,
          (obliviousDelChannel Ddist (C x) y).toReal * nonAdaptiveDecProb (Dec m i) y (x i)) =
        ((2 : ℝ) ^ m)⁻¹ * ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
          (Ddist D).toReal * nonAdaptiveDecProb (Dec m i) (applyDelLenM (C x) pad D) (x i) :=
      fun x ↦ obliviousDelChannel_expect (C x) Ddist (fun y ↦ nonAdaptiveDecProb (Dec m i) y (x i))
    simp_rw [hexp] at h
    simpa only [Finset.mul_sum, mul_assoc] using h
  have hup := avg_decProb_applyDelLenM_le_delHitProb C hqm hε0.le i Ddist hbad (Dec m i)
  have hhit_nn : 0 ≤ delHitProb C hqm ε i Ddist (Dec m i) :=
    Finset.sum_nonneg fun D _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (hitProbGivenDel_nonneg C hqm ε i (Dec m i) D)
  have hcomb : 3 * ε / 4 - p_bad ≤ (1 / 2 - ε / 4) * delHitProb C hqm ε i Ddist (Dec m i) := by
    linarith
  have hhalf : (1 / 2 - ε / 4) * delHitProb C hqm ε i Ddist (Dec m i) ≤
      (1 / 2) * delHitProb C hqm ε i Ddist (Dec m i) :=
    mul_le_mul_of_nonneg_right (by linarith) hhit_nn
  linarith

/-- **Private-key Hitting Lemma**: for any non-adaptive `(q, δ, ε)`-private-key insdel LDC `S`
with fooling probability at most `μ_err` and any key-oblivious deletion distribution `Ddist` having
failure probability `≤ p_bad`, there exists a fixed secret key `R` for which `S.dec R` hits
`stdGoodSet (S.enc R) q ε i` with probability at least `3 * ε / 2 - 2 * μ_err - 4 * p_bad`
simultaneously for all `i : Fin n`. -/
theorem exists_key_hit_goodSet_of_privKey {Key : Type*} {q n m : ℕ}
    {δ ε μ_err p_bad : ℝ} {S : NonAdaptivePrivKeyScheme Key Bool n m q}
    (hS : IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err)
    (hqm : q ≤ m) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (Ddist : PMF (Finset (Fin (2 * m))))
    (hbad : badDelProb m δ Ddist ≤ p_bad) :
    ∃ R : Key, ∀ i : Fin n,
      3 * ε / 2 - 2 * μ_err - 4 * p_bad ≤
        delHitProb (S.enc R) hqm ε i Ddist (S.dec R m i) := by
  classical
  let A : PrivKeyAdversary Bool n m := obliviousDelPrivKeyAdversary Ddist
  let foolFn (x : Fin n → Bool) (R : Key) : ℝ :=
    ((A x (S.enc R x)).map fun w ↦ decide (IsFoolingWord S.toPrivKeyScheme δ ε x R w)
      ) true |>.toReal
  let avgFool (R : Key) : ℝ :=
    ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, foolFn x R
  have hfool_bnd : ∀ x R, 0 ≤ foolFn x R ∧ foolFn x R ≤ 1 := fun x R ↦
    ⟨ENNReal.toReal_nonneg, by
      dsimp only [foolFn]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)⟩
  have havg_bnd : ∀ R, 0 ≤ avgFool R ∧ avgFool R ≤ 1 := fun R ↦ by
    constructor
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ (hfool_bnd x R).1)
    · calc
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, foolFn x R
          ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _x : Fin n → Bool, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ (hfool_bnd x R).2)
              (by positivity)
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
            exact inv_mul_cancel₀ (by positivity)
  have hts_x : ∀ x : Fin n → Bool,
      ∑' R : Key, (S.keyDist R).toReal * foolFn x R ≤ μ_err := by
    intro x
    have hx := (isPrivKeyInsdelLDCAtError_def _ _ _ _).mp
      ((isNonAdaptivePrivKeyInsdelLDCAtError_def _ _ _ _).mp hS) A x
    rw [privKeyFoolProb_def] at hx
    simp only [NonAdaptivePrivKeyScheme.toPrivKeyScheme_keyDist,
      NonAdaptivePrivKeyScheme.toPrivKeyScheme_enc] at hx
    have hrew : (((S.keyDist.bind fun R ↦
        (A x (S.enc R x)).map fun w ↦ decide (IsFoolingWord S.toPrivKeyScheme δ ε x R w))
        ) true).toReal = ∑' R : Key, (S.keyDist R).toReal * foolFn x R := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun R ↦
        ENNReal.mul_ne_top (S.keyDist.apply_ne_top R) ((PMF.map _ _).apply_ne_top true))]
      refine tsum_congr fun R ↦ ENNReal.toReal_mul
    rwa [hrew] at hx
  have hsumm_x : ∀ x : Fin n → Bool,
      Summable fun R : Key ↦ (S.keyDist R).toReal * foolFn x R := by
    intro x
    have hmu : Summable fun R : Key ↦ (S.keyDist R).toReal :=
      ENNReal.summable_toReal (by rw [S.keyDist.tsum_coe]; exact ENNReal.one_ne_top)
    exact hmu.of_nonneg_of_le (fun R ↦ mul_nonneg ENNReal.toReal_nonneg (hfool_bnd x R).1)
      (fun R ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hfool_bnd x R).2)
  have hts_avg : ∑' R : Key, (S.keyDist R).toReal * avgFool R ≤ μ_err := by
    have h1 : (fun R : Key ↦ (S.keyDist R).toReal * avgFool R) =
        fun R ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (S.keyDist R).toReal * foolFn x R := by
      ext R
      dsimp only [avgFool]
      rw [mul_left_comm, Finset.mul_sum]
    rw [h1, tsum_mul_left, Summable.tsum_finsetSum (fun x _ ↦ hsumm_x x)]
    calc
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑' R : Key, (S.keyDist R).toReal * foolFn x R
        ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _x : Fin n → Bool, μ_err :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hts_x x) (by positivity)
      _ = μ_err := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
          field_simp [h2n]
  have hsumm_avg : Summable fun R : Key ↦ (S.keyDist R).toReal * avgFool R := by
    have hmu : Summable fun R : Key ↦ (S.keyDist R).toReal :=
      ENNReal.summable_toReal (by rw [S.keyDist.tsum_coe]; exact ENNReal.one_ne_top)
    exact hmu.of_nonneg_of_le (fun R ↦ mul_nonneg ENNReal.toReal_nonneg (havg_bnd R).1)
      (fun R ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (havg_bnd R).2)
  obtain ⟨R, _, hR⟩ := exists_le_of_tsum_pmf_mul_le S.keyDist hts_avg hsumm_avg
  refine ⟨R, fun i ↦ ?_⟩
  have hfool_eval : ∀ x : Fin n → Bool,
      foolFn x R = ((2 : ℝ) ^ m)⁻¹ * ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
        (Ddist D).toReal *
          if IsFoolingWord S.toPrivKeyScheme δ ε x R ⟨m, applyDelLenM (S.enc R x) pad D⟩
            then 1 else 0 := by
    intro x
    dsimp only [foolFn, A, obliviousDelPrivKeyAdversary]
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum
      (fun y _ ↦ by split_ifs <;> simp [(obliviousDelChannel Ddist (S.enc R x)).apply_ne_top y])]
    trans ∑ y : Fin m → Bool, (obliviousDelChannel Ddist (S.enc R x) y).toReal *
        if IsFoolingWord S.toPrivKeyScheme δ ε x R ⟨m, y⟩ then (1 : ℝ) else 0
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [Function.comp_def]
      by_cases hy : IsFoolingWord S.toPrivKeyScheme δ ε x R ⟨m, y⟩ <;> simp [hy]
    · exact obliviousDelChannel_expect (S.enc R x) Ddist
        (fun y ↦ if IsFoolingWord S.toPrivKeyScheme δ ε x R ⟨m, y⟩ then (1 : ℝ) else 0)
  have hsum_D : (∑ D : Finset (Fin (2 * m)), (Ddist D).toReal) = 1 := by
    have hts := Ddist.tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun D _ ↦ Ddist.apply_ne_top D), hts, ENNReal.toReal_one]
  have hpt_low : ∀ (x : Fin n → Bool) (pad : Fin m → Bool) (D : Finset (Fin (2 * m))),
      1 / 2 + ε -
        (if IsFoolingWord S.toPrivKeyScheme δ ε x R ⟨m, applyDelLenM (S.enc R x) pad D⟩
          then (1 : ℝ) else 0) -
        (if IsGoodDelSet m δ D then (0 : ℝ) else 1) ≤
      nonAdaptiveDecProb (S.dec R m i) (applyDelLenM (S.enc R x) pad D) (x i) := by
    intro x pad D
    have hnn := nonAdaptiveDecProb_nonneg (S.dec R m i) (applyDelLenM (S.enc R x) pad D) (x i)
    by_cases hD : IsGoodDelSet m δ D
    · by_cases hfool :
          IsFoolingWord S.toPrivKeyScheme δ ε x R ⟨m, applyDelLenM (S.enc R x) pad D⟩
      · simp only [hD, hfool, ↓reduceIte]
        linarith
      · simp only [hD, hfool, ↓reduceIte, sub_zero]
        have hins := insdelDist_applyDelLenM_real_le (S.enc R x) pad D hD.1 hD.2
        rw [isFoolingWord_def, NonAdaptivePrivKeyScheme.toPrivKeyScheme_enc,
          NonAdaptivePrivKeyScheme.toPrivKeyScheme_dec] at hfool
        push Not at hfool
        have hi := hfool hins i
        rwa [treeDecProb_toAdaptive] at hi
    · by_cases hfool :
          IsFoolingWord S.toPrivKeyScheme δ ε x R ⟨m, applyDelLenM (S.enc R x) pad D⟩
      · simp only [hD, hfool, ↓reduceIte]
        linarith
      · simp only [hD, hfool, ↓reduceIte]
        linarith
  have hlow : 1 / 2 + ε - μ_err - p_bad ≤
      ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
        ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
          (Ddist D).toReal *
            nonAdaptiveDecProb (S.dec R m i) (applyDelLenM (S.enc R x) pad D) (x i) := by
    have hsum_pt :
        ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
          ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
            (Ddist D).toReal *
              (1 / 2 + ε -
                (if IsFoolingWord S.toPrivKeyScheme δ ε x R ⟨m, applyDelLenM (S.enc R x) pad D⟩
                  then (1 : ℝ) else 0) -
                (if IsGoodDelSet m δ D then (0 : ℝ) else 1)) ≤
        ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
          ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
            (Ddist D).toReal *
              nonAdaptiveDecProb (S.dec R m i) (applyDelLenM (S.enc R x) pad D) (x i) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun pad _ ↦ Finset.sum_le_sum fun D _ ↦
          mul_le_mul_of_nonneg_left (hpt_low x pad D)
            (ENNReal.toReal_nonneg : 0 ≤ (Ddist D).toReal))
        (by positivity : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹)
    have hrew_const : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
        ∑ _x : Fin n → Bool, ∑ _pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
          (Ddist D).toReal * (1 / 2 + ε) = 1 / 2 + ε := by
      have hD_const : (∑ D : Finset (Fin (2 * m)), (Ddist D).toReal * (1 / 2 + ε)) =
          1 / 2 + ε := by
        rw [← Finset.sum_mul, hsum_D, one_mul]
      simp_rw [hD_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
      have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
      field_simp [h2n, h2m]
    have hrew_fool : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
        ∑ x : Fin n → Bool, ∑ pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
          (Ddist D).toReal *
            (if IsFoolingWord S.toPrivKeyScheme δ ε x R ⟨m, applyDelLenM (S.enc R x) pad D⟩
              then (1 : ℝ) else 0) = avgFool R := by
      dsimp only [avgFool]
      simp_rw [hfool_eval]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_assoc]
    have hrew_bad : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
        ∑ _x : Fin n → Bool, ∑ _pad : Fin m → Bool, ∑ D : Finset (Fin (2 * m)),
          (Ddist D).toReal * (if IsGoodDelSet m δ D then (0 : ℝ) else 1) =
        badDelProb m δ Ddist := by
      have h1 : (∑ D : Finset (Fin (2 * m)),
          (Ddist D).toReal * (if IsGoodDelSet m δ D then (0 : ℝ) else 1)) =
          badDelProb m δ Ddist := by
        dsimp only [badDelProb]
        refine Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
      have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
      field_simp [h2n, h2m]
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hsum_pt
    rw [mul_sub, mul_sub, hrew_const, hrew_fool, hrew_bad] at hsum_pt
    linarith
  have hup := avg_decProb_applyDelLenM_le_delHitProb (S.enc R) hqm hε0.le i Ddist
    hbad (S.dec R m i)
  have hhit_nn : 0 ≤ delHitProb (S.enc R) hqm ε i Ddist (S.dec R m i) :=
    Finset.sum_nonneg fun D _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (hitProbGivenDel_nonneg (S.enc R) hqm ε i (S.dec R m i) D)
  have hcomb : 3 * ε / 4 - μ_err - 2 * p_bad ≤
      (1 / 2 - ε / 4) * delHitProb (S.enc R) hqm ε i Ddist (S.dec R m i) := by
    linarith
  have hhalf : (1 / 2 - ε / 4) * delHitProb (S.enc R) hqm ε i Ddist (S.dec R m i) ≤
      (1 / 2) * delHitProb (S.enc R) hqm ε i Ddist (S.dec R m i) :=
    mul_le_mul_of_nonneg_right (by linarith) hhit_nn
  linarith

end Papers.arxiv_2111_01060

