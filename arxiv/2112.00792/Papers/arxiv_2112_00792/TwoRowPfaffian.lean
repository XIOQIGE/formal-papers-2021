module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.TwoRowPfaffianRHS

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Row Pfaffian Straightening (De Concini–Procesi Lemmas 6.1–6.2)

Specializes the universal two-row shuffle identity `twoRow_pfaffian_universal_identity` to any
alternating matrix `A` and strictly increasing even-length rows `I, J` with a column violation
`J[k] < I[k]`, yielding the universal two-row Pfaffian straightening relation
`twoRow_pfaffian_straightening` over every commutative ring `R`.
-/

public section

namespace Papers.arxiv_2112_00792

open Matrix MvPolynomial

/-- Helper: `pfaffList` on a submatrix `A.submatrix idx idx` equals `pfaffList A` on the mapped
list `r.map idx`. -/
theorem pfaffList_submatrix {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (idx : Fin n → Fin m) (r : List (Fin n)) :
    pfaffList (A.submatrix idx idx) r = pfaffList A (r.map idx) := by
  by_cases hev : r.length % 2 = 0
  · obtain ⟨h, hh⟩ : ∃ h, r.length = 2 * h := ⟨r.length / 2, by omega⟩
    rw [pfaffList_of_even (k := h) _ r hh, pfaffList_of_even (k := h) A (r.map idx) (by simp [hh])]
    congr 1; ext u v; simp [Matrix.submatrix_apply]
  · simp [pfaffList_def, hev]

/-- Helper: if `I` is strictly increasing of length `L`, `k < L`, `I'` is strictly increasing of
length `L`, every element of `I.take k` lies in `I'`, and there is `y ∈ I'` with `y < I[k]` and
`y ∉ I.take k`, then `List.Lex (· < ·) I' I`. -/
private theorem lex_lt_of_take_subset_and_small {m L k : ℕ} {I I' : List (Fin m)}
    (hI_len : I.length = L) (hI'_len : I'.length = L) (hk : k < L)
    (hI_inc : I.Pairwise (· < ·)) (hI'_inc : I'.Pairwise (· < ·))
    (hsub : ∀ x ∈ I.take k, x ∈ I')
    {y : Fin m} (hy_mem : y ∈ I') (hy_lt : y < I[k]'(by omega)) (hy_not : y ∉ I.take k) :
    List.Lex (· < ·) I' I := by
  have hI_mono : ∀ i j (hi : i < I.length) (hj : j < I.length), i < j → I[i]'hi < I[j]'hj :=
    fun i j hi hj h => List.pairwise_iff_getElem.1 hI_inc i j hi hj h
  have hI'_mono : ∀ i j (hi : i < I'.length) (hj : j < I'.length), i < j → I'[i]'hi < I'[j]'hj :=
    fun i j hi hj h => List.pairwise_iff_getElem.1 hI'_inc i j hi hj h
  have hle : ∀ t (ht : t < k), I'[t]'(by omega) ≤ I[t]'(by omega) := by
    intro t ht
    by_contra hgt
    push Not at hgt
    have hmap : ∀ s : Fin (t + 1), ∃ j : Fin t, I'[j.1]'(by omega) = I[s.1]'(by omega) := by
      intro s
      have hmem : I[s.1]'(by omega) ∈ I' := by
        apply hsub
        rw [List.mem_take_iff_getElem]
        exact ⟨s.1, by omega, rfl⟩
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hmem
      have hjlt : j < t := by
        by_contra hge
        have h1 : I'[t]'(by omega) ≤ I'[j]'hj := by
          rcases lt_or_eq_of_le (not_lt.1 hge) with hlt | heq
          · exact le_of_lt (hI'_mono t j (by omega) hj hlt)
          · subst heq; exact le_rfl
        have h2 : I[s.1]'(by omega) ≤ I[t]'(by omega) := by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ s.2) with hlt | heq
          · exact le_of_lt (hI_mono s.1 t (by omega) (by omega) hlt)
          · simp [heq]
        exact not_lt_of_ge (le_trans h1 (hget.symm ▸ h2)) hgt
      exact ⟨⟨j, hjlt⟩, hget⟩
    let f : Fin (t + 1) → Fin t := fun s => Classical.choose (hmap s)
    have hf : ∀ s, I'[(f s).1]'(by omega) = I[s.1]'(by omega) := fun s =>
      Classical.choose_spec (hmap s)
    have hfinj : Function.Injective f := by
      intro s₁ s₂ h
      have h1 : I[(⟨s₁.1, by omega⟩ : Fin I.length)] = I[(⟨s₂.1, by omega⟩ : Fin I.length)] := by
        have hv : (f s₁).1 = (f s₂).1 := congrArg Fin.val h
        have hstep : I'[(f s₁).1]'(by omega) = I'[(f s₂).1]'(by omega) := by
          congr 1
        simpa [Fin.getElem_fin] using (hf s₁).symm.trans (hstep.trans (hf s₂))
      have h2 := List.nodup_iff_injective_getElem.1 (hI_inc.imp ne_of_lt) h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    have hcard := Fintype.card_le_of_injective f hfinj
    simp at hcard
  have hlt_k : I'[k]'(by omega) < I[k]'(by omega) := by
    by_contra hge
    push Not at hge
    let S : Finset (Fin m) := insert y ((I.take k).toFinset)
    have hScard : S.card = k + 1 := by
      rw [Finset.card_insert_of_notMem (by simpa using hy_not)]
      have hnd : (I.take k).Nodup := (hI_inc.imp ne_of_lt).take
      rw [List.toFinset_card_of_nodup hnd, List.length_take, Nat.min_eq_left (by omega)]
    have hmap : ∀ x ∈ S, ∃ j : Fin k, I'[j.1]'(by omega) = x := by
      intro x hx
      have hx_mem : x ∈ I' := by
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact hy_mem
        · exact hsub x (List.mem_toFinset.1 hx')
      have hx_lt : x < I[k]'(by omega) := by
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact hy_lt
        · obtain ⟨s, hs, rfl⟩ := List.mem_take_iff_getElem.1 (List.mem_toFinset.1 hx')
          exact hI_mono s k (by omega) (by omega) (by omega)
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hx_mem
      have hjlt : j < k := by
        by_contra hge'
        have h1 : I'[k]'(by omega) ≤ I'[j]'hj := by
          rcases lt_or_eq_of_le (not_lt.1 hge') with hlt | heq
          · exact le_of_lt (hI'_mono k j (by omega) hj hlt)
          · subst heq; exact le_rfl
        exact not_lt_of_ge (le_trans hge (le_trans h1 (hget ▸ le_rfl))) hx_lt
      exact ⟨⟨j, hjlt⟩, hget⟩
    have hsub_img : S ⊆ Finset.univ.image (fun j : Fin k => I'[j.1]'(by omega)) := by
      intro x hx
      obtain ⟨j, hj⟩ := hmap x hx
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
    have hcard := Finset.card_le_card hsub_img
    have hcard2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
      (f := fun j : Fin k => I'[j.1]'(by omega))
    simp only [Finset.card_fin] at hcard2
    omega
  have hlex : ∀ (d : ℕ) (a b : List (Fin m)) (hlen : a.length = b.length)
      (hd : d < a.length), (∀ t (ht : t < d), a[t]'(by omega) ≤ b[t]'(by omega)) →
      a[d]'(by omega) < b[d]'(by omega) → List.Lex (· < ·) a b := by
    intro d
    induction d with
    | zero =>
      intro a b hlen hd _ hlt
      cases a with
      | nil => simp at hd
      | cons x xs =>
        cases b with
        | nil => simp at hlen
        | cons y ys => exact List.Lex.rel hlt
    | succ d ih =>
      intro a b hlen hd hle' hlt
      cases a with
      | nil => simp at hd
      | cons x xs =>
        cases b with
        | nil => simp at hlen
        | cons y ys =>
          have h0 : x ≤ y := hle' 0 (Nat.succ_pos d)
          rcases lt_or_eq_of_le h0 with hxy | rfl
          · exact List.Lex.rel hxy
          · exact List.Lex.cons (ih xs ys (by simpa using hlen) (by simpa using hd)
              (fun t ht => hle' (t + 1) (Nat.succ_lt_succ ht)) (by simpa using hlt))
  exact hlex k I' I (by omega) (by omega) hle hlt_k

/-- **Two-row Pfaffian straightening relation (De Concini–Procesi 1976, Lemma 6.1–6.2)**:
Over EVERY commutative ring `R` (including characteristic `2`), for any alternating matrix `A`,
strictly increasing even-length rows `I` (length `2p`) and `J` (length `2q ≤ 2p`) with a column
violation `J[k] < I[k]` (`k < 2q`), `pfaffList A I * pfaffList A J` is an integer linear
combination of:
1. `pfaffList A I' * pfaffList A J'` where `I'` is strictly increasing of length `2p` with
   `List.Lex (· < ·) I' I`, and `J'` has length `2q`;
2. products `(rows.map (pfaffList A)).prod` where every row in `rows` has even length, the first
   row has length `≥ 2p + 2`, and the sum of row lengths equals `2p + 2q`. -/
theorem twoRow_pfaffian_straightening.{u} {m p q k : ℕ}
    (I J : List (Fin m))
    (hI_len : I.length = 2 * p) (hJ_len : J.length = 2 * q)
    (hq_le_p : q ≤ p) (hk : k < 2 * q)
    (hI_inc : I.Pairwise (· < ·)) (hJ_inc : J.Pairwise (· < ·))
    (hviol : J[k]'(by omega) < I[k]'(by omega)) :
    ∃ (L₁ : List (ℤ × List (Fin m) × List (Fin m)))
      (L₂ : List (ℤ × List (List (Fin m)))),
      (∀ t ∈ L₁, t.2.1.length = 2 * p ∧ t.2.2.length = 2 * q ∧
        t.2.1.Pairwise (· < ·) ∧ List.Lex (· < ·) t.2.1 I) ∧
      (∀ t ∈ L₂,
        (∀ r ∈ t.2, r.length % 2 = 0) ∧
        2 * p + 2 ≤ (t.2.headD []).length ∧
        (t.2.map List.length).sum = 2 * p + 2 * q) ∧
      ∀ {R : Type u} [CommRing R] (A : Matrix (Fin m) (Fin m) R), IsAlternating A →
        pfaffList A I * pfaffList A J =
          (L₁.map fun t => (t.1 : R) * pfaffList A t.2.1 * pfaffList A t.2.2).sum +
          (L₂.map fun t => (t.1 : R) * (t.2.map (pfaffList A)).prod).sum := by
  classical
  let N := p + q
  let Pset := shufflePset p q k
  let Uset := shuffleUset p q k
  let Qset := shuffleQset p q k
  let Splits := shuffleSplits p q k
  have hP_card : Pset.card = k := shufflePset_card hq_le_p hk
  have hU_card : Uset.card = 2 * p + 1 := shuffleUset_card hq_le_p hk
  have hQ_card : Qset.card = 2 * q - k - 1 := shuffleQset_card hq_le_p hk
  obtain ⟨Lrhs, hLrhs_inv, hLrhs_eq⟩ := twoRow_pfaffian_universal_identity.{u} hq_le_p hk
  let idxList : List (Fin m) :=
    I.take k ++ J.take (k + 1) ++ I.drop k ++ J.drop (k + 1)
  have hidx_len : idxList.length = 2 * N := by
    simp only [idxList, List.length_append, List.length_take, List.length_drop, hI_len, hJ_len]
    omega
  let idx : Fin (2 * N) → Fin m := fun x => idxList[x.1]'(by omega)
  let Atop : Finset (Fin (2 * N)) :=
    Finset.univ.filter fun x => k + (k + 1) ≤ x.1 ∧ x.1 ≤ k + 2 * p
  have hAtop_mem : Atop ∈ Splits := by
    refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
    · have := (Finset.mem_filter.1 hx).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    · have := Finset.card_bij (fun x hx =>
          (⟨x.1 - (k + (k + 1)), by have := (Finset.mem_filter.1 hx).2; omega⟩ : Fin (2 * p - k)))
        (s := Atop) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h => by
          have h1 := (Finset.mem_filter.1 hx₁).2; have h2 := (Finset.mem_filter.1 hx₂).2
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
        (fun z _ => ⟨⟨k + (k + 1) + z.1, by omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      rw [this, Finset.card_fin]
  have hidx_P : (Pset.sort (· ≤ ·)).map idx = I.take k := by
    have hPsort : Pset.sort (· ≤ ·) =
        (List.finRange k).map fun i => (⟨i.1, by omega⟩ : Fin (2 * N)) := by
      refine List.Perm.eq_of_sortedLE
        (List.sortedLE_iff_pairwise.2 (Finset.pairwise_sort Pset (· ≤ ·)))
        (List.sortedLE_iff_pairwise.2 ?_) ?_
      · rw [List.pairwise_map]
        exact (List.pairwise_lt_finRange k).imp fun h => le_of_lt (Fin.mk_lt_mk.2 h)
      · rw [List.perm_iff_count]
        intro x
        rw [List.Nodup.count (Finset.sort_nodup _ _),
          List.Nodup.count ((List.nodup_finRange k).map
            (f := fun i : Fin k => (⟨i.1, by omega⟩ : Fin (2 * N)))
            (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)))]
        simp only [Finset.mem_sort, Pset, shufflePset_def, Finset.mem_filter, Finset.mem_univ,
          true_and, List.mem_map, List.mem_finRange]
        by_cases hx : x.1 < k
        · have he : ∃ a : Fin k, (⟨a.1, by omega⟩ : Fin (2 * N)) = x := ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
          simp [hx, he]
        · have hne : ¬∃ a : Fin k, (⟨a.1, by omega⟩ : Fin (2 * N)) = x := by
            rintro ⟨y, h⟩; have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [hx, hne]
    rw [hPsort, List.map_map]
    refine List.ext_getElem (by simp [hI_len]; omega) fun i hi1 hi2 => ?_
    have hi : i < k := by simp [hI_len] at hi2; omega
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, idx, idxList]
    rw [List.getElem_append_left (by simp [hI_len, hJ_len]; omega),
      List.getElem_append_left (by simp [hI_len, hJ_len]; omega),
      List.getElem_append_left (by simp [hI_len]; omega)]
    simp
  have hidx_Atop : (Atop.sort (· ≤ ·)).map idx = I.drop k := by
    have hAsort : Atop.sort (· ≤ ·) =
        (List.finRange (2 * p - k)).map fun i =>
          (⟨k + (k + 1) + i.1, by omega⟩ : Fin (2 * N)) := by
      refine List.Perm.eq_of_sortedLE
        (List.sortedLE_iff_pairwise.2 (Finset.pairwise_sort Atop (· ≤ ·)))
        (List.sortedLE_iff_pairwise.2 ?_) ?_
      · rw [List.pairwise_map]
        exact (List.pairwise_lt_finRange _).imp fun h => le_of_lt (Fin.mk_lt_mk.2 (by
          have := Fin.lt_def.1 h; omega))
      · rw [List.perm_iff_count]
        intro x
        rw [List.Nodup.count (Finset.sort_nodup _ _),
          List.Nodup.count ((List.nodup_finRange _).map (fun _ _ h => by
            have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)))]
        simp only [Finset.mem_sort, Atop, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, List.mem_finRange]
        by_cases hx : k + (k + 1) ≤ x.1 ∧ x.1 ≤ k + 2 * p
        · have he : ∃ a : Fin (2 * p - k),
              (⟨k + (k + 1) + a.1, by omega⟩ : Fin (2 * N)) = x :=
            ⟨⟨x.1 - (k + (k + 1)), by omega⟩, Fin.ext (by dsimp; omega)⟩
          simp [hx, he]
        · have hne : ¬∃ a : Fin (2 * p - k),
              (⟨k + (k + 1) + a.1, by omega⟩ : Fin (2 * N)) = x := by
            rintro ⟨y, h⟩; subst h; dsimp at hx; omega
          simp [hx, hne]
    rw [hAsort, List.map_map]
    refine List.ext_getElem (by simp [hI_len]) fun i hi1 hi2 => ?_
    have hi : i < 2 * p - k := by simp [hI_len] at hi2; omega
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, idx, idxList]
    rw [List.getElem_append_left (by simp [hI_len, hJ_len]; omega),
      List.getElem_append_right (by simp [hI_len, hJ_len]; omega)]
    congr 1; simp [hI_len, hJ_len]; omega
  have hidx_Btop : ((Uset \ Atop).sort (· ≤ ·)).map idx = J.take (k + 1) := by
    have hBsort : (Uset \ Atop).sort (· ≤ ·) =
        (List.finRange (k + 1)).map fun i => (⟨k + i.1, by omega⟩ : Fin (2 * N)) := by
      refine List.Perm.eq_of_sortedLE
        (List.sortedLE_iff_pairwise.2 (Finset.pairwise_sort _ (· ≤ ·)))
        (List.sortedLE_iff_pairwise.2 ?_) ?_
      · rw [List.pairwise_map]
        exact (List.pairwise_lt_finRange _).imp fun h => le_of_lt (Fin.mk_lt_mk.2 (by
          have := Fin.lt_def.1 h; omega))
      · rw [List.perm_iff_count]
        intro x
        rw [List.Nodup.count (Finset.sort_nodup _ _),
          List.Nodup.count ((List.nodup_finRange _).map (fun _ _ h => by
            have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)))]
        simp only [Finset.mem_sort, Finset.mem_sdiff, Uset, shuffleUset_def, Atop,
          Finset.mem_filter,
          Finset.mem_univ, true_and, List.mem_map, List.mem_finRange]
        have hcond : ((k ≤ x.1 ∧ x.1 ≤ k + 2 * p) ∧
            ¬(k + (k + 1) ≤ x.1 ∧ x.1 ≤ k + 2 * p)) ↔ (k ≤ x.1 ∧ x.1 ≤ k + k) := by omega
        simp only [hcond]
        by_cases hx : k ≤ x.1 ∧ x.1 ≤ k + k
        · have he : ∃ a : Fin (k + 1), (⟨k + a.1, by omega⟩ : Fin (2 * N)) = x :=
            ⟨⟨x.1 - k, by omega⟩, Fin.ext (by dsimp; omega)⟩
          simp [hx, he]
        · have hne : ¬∃ a : Fin (k + 1), (⟨k + a.1, by omega⟩ : Fin (2 * N)) = x := by
            rintro ⟨y, h⟩; subst h; dsimp at hx; omega
          simp [hx, hne]
    rw [hBsort, List.map_map]
    refine List.ext_getElem (by simp [hJ_len]; omega) fun i hi1 hi2 => ?_
    have hi : i < k + 1 := by simp [hJ_len] at hi2; omega
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, idx, idxList]
    rw [List.getElem_append_left (by simp [hI_len, hJ_len]; omega),
      List.getElem_append_left (by simp [hI_len, hJ_len]; omega),
      List.getElem_append_right (by simp [hI_len])]
    congr 1; simp [hI_len]; omega
  have hidx_Q : (Qset.sort (· ≤ ·)).map idx = J.drop (k + 1) := by
    have hQsort : Qset.sort (· ≤ ·) =
        (List.finRange (2 * q - k - 1)).map fun i =>
          (⟨k + 2 * p + 1 + i.1, by omega⟩ : Fin (2 * N)) := by
      refine List.Perm.eq_of_sortedLE
        (List.sortedLE_iff_pairwise.2 (Finset.pairwise_sort _ (· ≤ ·)))
        (List.sortedLE_iff_pairwise.2 ?_) ?_
      · rw [List.pairwise_map]
        exact (List.pairwise_lt_finRange _).imp fun h => le_of_lt (Fin.mk_lt_mk.2 (by
          have := Fin.lt_def.1 h; omega))
      · rw [List.perm_iff_count]
        intro x
        rw [List.Nodup.count (Finset.sort_nodup _ _),
          List.Nodup.count ((List.nodup_finRange _).map (fun _ _ h => by
            have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)))]
        simp only [Finset.mem_sort, Qset, shuffleQset_def, Finset.mem_filter, Finset.mem_univ,
          true_and, List.mem_map, List.mem_finRange]
        by_cases hx : k + 2 * p < x.1
        · have he : ∃ a : Fin (2 * q - k - 1),
              (⟨k + 2 * p + 1 + a.1, by omega⟩ : Fin (2 * N)) = x :=
            ⟨⟨x.1 - (k + 2 * p + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
          simp [hx, he]
        · have hne : ¬∃ a : Fin (2 * q - k - 1),
              (⟨k + 2 * p + 1 + a.1, by omega⟩ : Fin (2 * N)) = x := by
            rintro ⟨y, h⟩; have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [hx, hne]
    rw [hQsort, List.map_map]
    refine List.ext_getElem (by simp [hJ_len]; omega) fun i hi1 hi2 => ?_
    have hi : i < 2 * q - k - 1 := by simp [hJ_len] at hi2; omega
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, idx, idxList]
    rw [List.getElem_append_right (by simp [hI_len, hJ_len]; omega)]
    congr 1; simp [hI_len, hJ_len]; omega
  have hsplit_eval : ∀ (S : Finset (Fin (2 * N))) (hS : S ∈ Splits)
      {R : Type u} [CommRing R] (A : Matrix (Fin m) (Fin m) R),
      pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S hS) (A.submatrix idx idx) =
        pfaffList A (I.take k ++ (S.sort (· ≤ ·)).map idx) *
        pfaffList A (((Uset \ S).sort (· ≤ ·)).map idx ++ J.drop (k + 1)) := by
    intro S hS R _ A
    have hSub : S ⊆ Uset := (Finset.mem_powersetCard.1 hS).1
    have hScard : S.card = 2 * p - k := (Finset.mem_powersetCard.1 hS).2
    have hTcard : (Uset \ S).card = k + 1 := by
      rw [Finset.card_sdiff_of_subset hSub, hU_card, hScard]; omega
    rw [pfaffBlockProd_two,
      pfaffList_of_even (k := p) A _ (by simp [hI_len, hScard]; omega),
      pfaffList_of_even (k := q) A _ (by simp [hJ_len, hTcard]; omega)]
    congr 1
    · congr 1; ext u v
      simp only [Matrix.submatrix_apply, mkSplitPerm_apply]
      have hlen1 : (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·)).length = 2 * p := by
        simp [hP_card, hScard]; omega
      have hu : ((Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
          Qset.sort (· ≤ ·))[u.1]'(by simp [hP_card, hScard, hTcard, hQ_card]; omega)) =
          (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·))[u.1]'(by omega) := by
        rw [List.getElem_append_left (by simp [hP_card, hScard, hTcard]; omega),
          List.getElem_append_left (by omega)]
      have hv : ((Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
          Qset.sort (· ≤ ·))[v.1]'(by simp [hP_card, hScard, hTcard, hQ_card]; omega)) =
          (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·))[v.1]'(by omega) := by
        rw [List.getElem_append_left (by simp [hP_card, hScard, hTcard]; omega),
          List.getElem_append_left (by omega)]
      rw [hu, hv]
      simp only [← hidx_P, ← List.map_append, List.getElem_map]
    · congr 1; ext u v
      simp only [Matrix.submatrix_apply, mkSplitPerm_apply]
      have hlen1 : (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·)).length = 2 * p := by
        simp [hP_card, hScard]; omega
      have hget_r : ∀ (i : Fin (2 * q)),
          ((Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
            Qset.sort (· ≤ ·))[2 * p + i.1]'(by simp [hP_card, hScard, hTcard, hQ_card]; omega)) =
          ((Uset \ S).sort (· ≤ ·) ++ Qset.sort (· ≤ ·))[i.1]'(by
            simp [hTcard, hQ_card]; omega) := by
        intro i
        have h1 : (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
            Qset.sort (· ≤ ·)) =
            (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·)) ++
              ((Uset \ S).sort (· ≤ ·) ++ Qset.sort (· ≤ ·)) :=
          List.append_assoc _ _ _
        calc ((Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
                Qset.sort (· ≤ ·))[2 * p + i.1]'_)
            = ((Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·)) ++
                ((Uset \ S).sort (· ≤ ·) ++ Qset.sort (· ≤ ·)))[2 * p + i.1]'(by
                simp [hP_card, hScard, hTcard, hQ_card]; omega) := by
                simp only [h1]
          _ = ((Uset \ S).sort (· ≤ ·) ++ Qset.sort (· ≤ ·))[i.1]'(by
                simp [hTcard, hQ_card]; omega) := by
                rw [List.getElem_append_right (by omega)]; congr 1; omega
      rw [hget_r u, hget_r v]
      simp only [← hidx_Q, ← List.map_append, List.getElem_map]
  let sTop : ℤˣ := Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk Atop hAtop_mem)
  let mkL1Item : { S // S ∈ Splits } → Option (ℤ × List (Fin m) × List (Fin m)) := fun S =>
    if hne : S.1 = Atop then none
    else
      let Iraw := I.take k ++ (S.1.sort (· ≤ ·)).map idx
      let Jraw := ((Uset \ S.1).sort (· ≤ ·)).map idx ++ J.drop (k + 1)
      if hnd : Iraw.Nodup then
        let Isort := Iraw.mergeSort (· ≤ ·)
        let hIraw_len : Iraw.length = 2 * p := by
          simp [Iraw, hI_len, (Finset.mem_powersetCard.1 S.2).2]; omega
        let hIsort_len : Isort.length = 2 * p := by simp [Isort, hIraw_len]
        let σsort := Classical.choose (exists_perm_of_list_perm
          (List.mergeSort_perm Iraw (· ≤ ·)).symm hIraw_len hIsort_len)
        let c : ℤ := -((sTop * Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) *
          Equiv.Perm.sign σsort : ℤˣ) : ℤ)
        some (c, Isort, Jraw)
      else none
  let L₁ : List (ℤ × List (Fin m) × List (Fin m)) :=
    Splits.attach.toList.filterMap mkL1Item
  let L₂ : List (ℤ × List (List (Fin m))) :=
    Lrhs.map fun t => ((sTop : ℤ) * t.1, t.2.map (List.map idx))
  refine ⟨L₁, L₂, ?_, ?_, ?_⟩
  · intro item hitem
    simp only [L₁, List.mem_filterMap, Finset.mem_toList] at hitem
    obtain ⟨S, _, hS_some⟩ := hitem
    simp only [mkL1Item] at hS_some
    split_ifs at hS_some with hne hnd
    have hitem_eq := Option.some.inj hS_some
    subst hitem_eq
    have hSub : S.1 ⊆ Uset := (Finset.mem_powersetCard.1 S.2).1
    have hScard : S.1.card = 2 * p - k := (Finset.mem_powersetCard.1 S.2).2
    have hTcard : (Uset \ S.1).card = k + 1 := by
      rw [Finset.card_sdiff_of_subset hSub, hU_card, hScard]; omega
    let Iraw := I.take k ++ (S.1.sort (· ≤ ·)).map idx
    let Isort := Iraw.mergeSort (· ≤ ·)
    have hIraw_len : Iraw.length = 2 * p := by simp [Iraw, hI_len, hScard]; omega
    have hIsort_len : Isort.length = 2 * p := by simp [Isort, hIraw_len]
    have hIsort_nd : Isort.Nodup := (List.mergeSort_perm Iraw (· ≤ ·)).nodup_iff.2 hnd
    have hIsort_inc : Isort.Pairwise (· < ·) := by
      have hle : Isort.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) Iraw
      exact List.Pairwise.and hle hIsort_nd |>.imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
    have hex_small : ∃ x ∈ S.1, x ∉ Atop := by
      by_contra hall
      push Not at hall
      have hAtop_card : Atop.card = 2 * p - k := (Finset.mem_powersetCard.1 hAtop_mem).2
      exact hne (Finset.eq_of_subset_of_card_le hall (by omega))
    obtain ⟨x₀, hx₀S, hx₀notA⟩ := hex_small
    have hx₀B : x₀ ∈ Uset \ Atop := Finset.mem_sdiff.2 ⟨hSub hx₀S, hx₀notA⟩
    have hidx_mem_J : idx x₀ ∈ J.take (k + 1) := by
      rw [← hidx_Btop]
      exact List.mem_map_of_mem ((Finset.mem_sort _).2 hx₀B)
    have hidx_lt : idx x₀ < I[k]'(by omega) := by
      obtain ⟨r, hr, hJr⟩ := List.mem_take_iff_getElem.1 hidx_mem_J
      have hJ_le : J[r]'(by omega) ≤ J[k]'(by omega) := by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : r < k + 1)) with hlt | heq
        · exact le_of_lt (List.pairwise_iff_getElem.1 hJ_inc r k (by omega) (by omega) hlt)
        · simp [heq]
      rw [← hJr]
      exact lt_of_le_of_lt hJ_le hviol
    have hidx_in_S : idx x₀ ∈ (S.1.sort (· ≤ ·)).map idx :=
      List.mem_map_of_mem ((Finset.mem_sort _).2 hx₀S)
    have hidx_not_take : idx x₀ ∉ I.take k := by
      have hdisj := (List.nodup_append.1 hnd).2.2
      exact fun h => hdisj _ h _ hidx_in_S rfl
    have hidx_in_Isort : idx x₀ ∈ Isort :=
      (List.mergeSort_perm Iraw (· ≤ ·)).mem_iff.2 (List.mem_append_right _ hidx_in_S)
    have hsub_Isort : ∀ x ∈ I.take k, x ∈ Isort := fun x hx =>
      (List.mergeSort_perm Iraw (· ≤ ·)).mem_iff.2 (List.mem_append_left _ hx)
    refine ⟨hIsort_len, by simp [hJ_len, hTcard]; omega, hIsort_inc,
      lex_lt_of_take_subset_and_small hI_len hIsort_len (by omega) hI_inc hIsort_inc
        hsub_Isort hidx_in_Isort hidx_lt hidx_not_take⟩
  · intro item hitem
    simp only [L₂, List.mem_map] at hitem
    obtain ⟨t, ht, rfl⟩ := hitem
    obtain ⟨heven, hhead, hsum⟩ := hLrhs_inv t ht
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
      simpa using heven r₀ hr₀
    · cases hrows : t.2 with
      | nil => simp [hrows] at hhead
      | cons r0 rs =>
        simp only [hrows, List.map_cons, List.headD_cons, List.length_map] at hhead ⊢
        omega
    · rw [List.map_map]
      have : ((List.length ∘ List.map idx) : List (Fin (2 * N)) → ℕ) = List.length := by
        ext r; simp
      rw [this, hsum]; omega
  · intro R _ A hA
    have hM_alt : IsAlternating (A.submatrix idx idx) := isAlternating_submatrix hA idx
    have hEq := hLrhs_eq (A.submatrix idx idx) hM_alt
    have hsTop_sq : ((sTop : ℤ) : R) * ((sTop : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or sTop with h | h <;> simp [h]
    have hAtop_val : pfaffBlockProd [p, q] (by simp)
        (mkSplitPerm p q k hq_le_p hk Atop hAtop_mem) (A.submatrix idx idx) =
        pfaffList A I * pfaffList A J := by
      rw [hsplit_eval Atop hAtop_mem A, hidx_Atop, hidx_Btop, List.take_append_drop,
        List.take_append_drop]
    have hL_split : (∑ S ∈ Splits.attach,
        ((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
          pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S.1 S.2)
            (A.submatrix idx idx)) =
        ((sTop : ℤ) : R) * (pfaffList A I * pfaffList A J) +
        ∑ S ∈ Splits.attach.filter (fun S => S.1 ≠ Atop),
          ((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
            pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S.1 S.2)
              (A.submatrix idx idx) := by
      rw [← Finset.add_sum_erase Splits.attach _ (Finset.mem_attach Splits ⟨Atop, hAtop_mem⟩),
        hAtop_val]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp [Finset.mem_erase, Finset.mem_filter, Subtype.ext_iff]
    rw [hL_split] at hEq
    have hsolve : pfaffList A I * pfaffList A J =
        -(∑ S ∈ Splits.attach.filter (fun S => S.1 ≠ Atop),
          ((sTop : ℤ) : R) *
            ((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
            pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S.1 S.2)
              (A.submatrix idx idx)) +
        ((sTop : ℤ) : R) *
          (Lrhs.map fun t => (t.1 : R) * (t.2.map (pfaffList (A.submatrix idx idx))).prod).sum := by
      have hmul := congrArg (fun z => ((sTop : ℤ) : R) * z) hEq
      rw [mul_add, ← mul_assoc, hsTop_sq, one_mul, Finset.mul_sum] at hmul
      have h1 : ∀ S : { S // S ∈ Splits },
          ((sTop : ℤ) : R) * (((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
            pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S.1 S.2)
              (A.submatrix idx idx)) =
          ((sTop : ℤ) : R) * ((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
            pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S.1 S.2)
              (A.submatrix idx idx) := fun _ => by ring
      simp_rw [h1] at hmul
      exact eq_neg_add_of_add_eq ((add_comm _ _).trans hmul)
    rw [hsolve]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      have hfm_sum : ∀ {α β : Type} (l : List α) (g : α → Option β) (f : β → R) (h : α → R),
          (∀ a ∈ l, match g a with | none => h a = 0 | some b => h a = f b) →
          (l.map h).sum = ((l.filterMap g).map f).sum := by
        intro α β l g f h hmatch
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
          have ha := hmatch a (List.mem_cons_self ..)
          cases hg : g a with
          | none =>
            rw [hg] at ha; rw [ha, zero_add]
            exact ih fun x hx => hmatch x (List.mem_cons_of_mem _ hx)
          | some b =>
            rw [hg] at ha; simp only [List.map_cons, List.sum_cons, ha]
            congr 1; exact ih fun x hx => hmatch x (List.mem_cons_of_mem _ hx)
      have hsum_toList : ∀ {α : Type} (s : Finset α) (f : α → R),
          ∑ x ∈ s, f x = (s.toList.map f).sum := fun s f => by
        rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
      rw [Finset.sum_filter, hsum_toList]
      refine hfm_sum Splits.attach.toList mkL1Item
        (fun t => (t.1 : R) * pfaffList A t.2.1 * pfaffList A t.2.2)
        (fun S => if S.1 ≠ Atop then -(((sTop : ℤ) : R) *
          ((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
          pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S.1 S.2)
            (A.submatrix idx idx)) else 0) ?_
      intro S _
      dsimp only [mkL1Item]
      by_cases hne : S.1 = Atop
      · simp [hne]
      · simp only [hne, ↓reduceDIte, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [hsplit_eval S.1 S.2 A]
        by_cases hnd : (I.take k ++ (S.1.sort (· ≤ ·)).map idx).Nodup
        · simp only [hnd, ↓reduceDIte]
          let Iraw := I.take k ++ (S.1.sort (· ≤ ·)).map idx
          let Isort := Iraw.mergeSort (· ≤ ·)
          have hIraw_len : Iraw.length = 2 * p := by
            simp [Iraw, hI_len, (Finset.mem_powersetCard.1 S.2).2]; omega
          have hIsort_len : Isort.length = 2 * p := by simp [Isort, hIraw_len]
          let σsort := Classical.choose (exists_perm_of_list_perm
            (List.mergeSort_perm Iraw (· ≤ ·)).symm hIraw_len hIsort_len)
          have hσsort := Classical.choose_spec (exists_perm_of_list_perm
            (List.mergeSort_perm Iraw (· ≤ ·)).symm hIraw_len hIsort_len)
          have hpf_eq : pfaffList A Iraw =
              ((Equiv.Perm.sign σsort : ℤ) : R) * pfaffList A Isort := by
            rw [pfaffList_of_even A Iraw hIraw_len, pfaffList_of_even A Isort hIsort_len]
            have hmat' : A.submatrix (fun i : Fin (2 * p) => Iraw[i.1]'(by omega))
                (fun i : Fin (2 * p) => Iraw[i.1]'(by omega)) =
                (A.submatrix (fun i : Fin (2 * p) => Isort[i.1]'(by omega))
                  (fun i : Fin (2 * p) => Isort[i.1]'(by omega))).submatrix σsort σsort := by
              ext u v
              simp only [Matrix.submatrix_apply]
              exact congrArg₂ A (hσsort u) (hσsort v)
            rw [hmat', pfaffian_submatrix_perm (isAlternating_submatrix hA _)]
          change -(((sTop : ℤ) : R) *
              ((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
              (pfaffList A Iraw *
                pfaffList A (((Uset \ S.1).sort (· ≤ ·)).map idx ++ J.drop (k + 1)))) = _
          rw [hpf_eq]
          push_cast; ring
        · simp only [hnd, ↓reduceDIte]
          rw [pfaffList_eq_zero_of_not_nodup hA hnd, zero_mul, mul_zero, neg_zero]
    · have hmul_sum : ∀ (c : R) (l : List R), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l with | nil => simp | cons a tl ih => simp [mul_add, ih]
      rw [hmul_sum, List.map_map]
      simp only [L₂, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, List.map_map]
      have hprod : (t.2.map (pfaffList (A.submatrix idx idx))).prod =
          (t.2.map (pfaffList A ∘ List.map idx)).prod := by
        congr 1
        refine List.map_congr_left fun r _ => pfaffList_submatrix A idx r
      rw [hprod]
      push_cast; ring

end Papers.arxiv_2112_00792
