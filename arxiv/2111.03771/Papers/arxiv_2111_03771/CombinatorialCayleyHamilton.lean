module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On the Jacobian Conjecture
   and ideal membership for degree $d$-linear maps", arXiv:2111.03771,
   https://arxiv.org/abs/2111.03771. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03771.WalkPermConfigurations

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Combinatorial Proof of the Cayley–Hamilton Theorem via Straubing–DeFranco Involution

This module formalizes Section 4 of Mario DeFranco's paper *On the Jacobian Conjecture and ideal
membership for degree $d$-linear maps* (`arXiv:2111.03771`), proving the Cayley–Hamilton
identities for the reversed characteristic polynomial `det (1 - X • A)` in Lean with standard
axioms via the Straubing–DeFranco sign-reversing involution on `WalkPermTriple`.

## Main declarations

* `Papers.arxiv_2111_03771.straubingInvolution`,
  `Papers.arxiv_2111_03771.straubingInvolution_involutive`,
  `Papers.arxiv_2111_03771.straubingInvolution_sign`,
  `Papers.arxiv_2111_03771.straubingInvolution_weight`,
  `Papers.arxiv_2111_03771.sum_tripleSign_mul_tripleWeight_eq_zero`:
  fixed-point-free sign-reversing, weight-preserving Straubing–DeFranco involution on
  `WalkPermTriple n r u`.
* `Papers.arxiv_2111_03771.cayleyHamilton_diag`,
  `Papers.arxiv_2111_03771.cayleyHamilton_offDiag`:
  diagonal and off-diagonal Cayley–Hamilton identities for `det (1 - X • A)`.

## Source correspondence

* `main.tex` (`arXiv:2111.03771`, Section 4 ``):
  - Theorem 2 (``, ``) -> `cayleyHamilton_diag`
  - Theorem 2 (``, ``) -> `cayleyHamilton_offDiag`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_03771

/-! ### Straubing–DeFranco sign-reversing involution -/

section Involution

private lemma lam_length_of_lt {n : ℕ} {r u : Fin n} (x : WalkPermTriple n r u) (hx : x.i < n) :
    x.lam.length = n - x.i + 1 := by
  rcases x.lam_spec with ⟨heq, _⟩ | ⟨_, hl, _⟩
  · exact absurd heq hx.ne
  · exact hl

private lemma lam_head_of_lt {n : ℕ} {r u : Fin n} (x : WalkPermTriple n r u) (hx : x.i < n) :
    x.lam[0]'(by rw [lam_length_of_lt x hx]; omega) = r := by
  have hne : x.lam ≠ [] := List.length_pos_iff_ne_nil.mp (by rw [lam_length_of_lt x hx]; omega)
  rcases x.lam_spec with ⟨heq, _⟩ | ⟨_, _, hh, _⟩
  · exact absurd heq hx.ne
  · rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem] at hh; exact hh

private lemma lam_last_of_lt {n : ℕ} {r u : Fin n} (x : WalkPermTriple n r u) (hx : x.i < n) :
    x.lam[n - x.i]'(by rw [lam_length_of_lt x hx]; omega) = u := by
  have hlen := lam_length_of_lt x hx
  have hne : x.lam ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  rcases x.lam_spec with ⟨heq, _⟩ | ⟨_, _, _, hl⟩
  · exact absurd heq hx.ne
  · rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hl
    simpa [show x.lam.length - 1 = n - x.i by omega] using hl

private def walkFun {n : ℕ} {r u : Fin n} (x : WalkPermTriple n r u) (hx : x.i < n) :
    Fin (n - x.i + 1) → Fin n :=
  fun t => x.lam[t.1]'(by rw [lam_length_of_lt x hx]; exact t.2)

private def lastMemIndex {n : ℕ} (lam : List (Fin n)) (S : Finset (Fin n)) :
    Option (Fin lam.length) :=
  let idxs := (Finset.univ : Finset (Fin lam.length)).filter fun idx => lam[idx.1] ∈ S
  if h : idxs.Nonempty then some (idxs.max' h) else none

private lemma lastMemIndex_eq_none_iff {n : ℕ} (lam : List (Fin n)) (S : Finset (Fin n)) :
    lastMemIndex lam S = none ↔ ∀ idx : Fin lam.length, lam[idx.1] ∉ S := by
  unfold lastMemIndex; dsimp only; split_ifs with hne
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨idx, hidx⟩ := hne; exact ⟨idx, (Finset.mem_filter.mp hidx).2⟩
  · simp only [true_iff]
    exact fun idx hmem => hne ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hmem⟩⟩

private lemma lastMemIndex_eq_some_iff {n : ℕ} (lam : List (Fin n)) (S : Finset (Fin n))
    (h : Fin lam.length) :
    lastMemIndex lam S = some h ↔
      lam[h.1] ∈ S ∧ ∀ idx : Fin lam.length, h < idx → lam[idx.1] ∉ S := by
  unfold lastMemIndex; dsimp only; split_ifs with hne
  · refine ⟨fun heq => ?_, fun ⟨hh, hmax⟩ => ?_⟩
    · have hmax := Option.some.inj heq; subst hmax
      refine ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hne)).2, fun idx hlt hmem => ?_⟩
      exact absurd (Finset.le_max' _ idx (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hmem⟩))
        hlt.not_ge
    · congr 1; exact le_antisymm
        (Finset.max'_le _ hne h fun idx hidx =>
          by_contra fun hlt => hmax idx (lt_of_not_ge hlt) (Finset.mem_filter.mp hidx).2)
        (Finset.le_max' _ h (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩))
  · simp only [false_iff, not_and]
    exact fun hh => absurd ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩⟩ hne

private lemma walkWeight_insert_cycle {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (P c Q : List (Fin n))
    (hP : P ≠ []) (hc : c ≠ []) (hlast : P.getLast hP = c.getLast hc) :
    walkWeight A (P ++ c ++ Q) =
      walkWeight A (P ++ Q) * (walkWeight A c * A (c.getLast hc) (c.head hc)) := by
  have hPc : P ++ c ≠ [] := List.append_ne_nil_of_left_ne_nil hP c
  have hPc_last : (P ++ c).getLast hPc = c.getLast hc := List.getLast_append_of_ne_nil hPc hc
  rcases Q with - | ⟨q, Qs⟩
  · simp only [List.append_nil]; rw [walkWeight_append A P c hP hc, ← hlast]; ring
  · have hQ : q :: Qs ≠ [] := List.cons_ne_nil q Qs
    rw [walkWeight_append A (P ++ c) (q :: Qs) hPc hQ, walkWeight_append A P c hP hc,
      walkWeight_append A P (q :: Qs) hP hQ, hPc_last, ← hlast]; ring

private lemma tripleWeight_eq_ofSubtype {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {r u : Fin n} (x : WalkPermTriple n r u) :
    tripleWeight A x =
      (∏ s ∈ x.S, A s (Equiv.Perm.ofSubtype x.sigma s)) * walkWeight A x.lam := by
  rw [tripleWeight_def]; congr 1; rw [← Finset.prod_coe_sort x.S]
  exact Finset.prod_congr rfl fun s _ => by simp [Equiv.Perm.ofSubtype_apply_of_mem, s.2]

private lemma prod_sdiff_union_cycle {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n)) (c : List (Fin n))
    (hc_nodup : c.Nodup) (hc_ne : c ≠ []) (hc_sub : c.toFinset ⊆ S)
    (τ : Equiv.Perm (Fin n)) (hτ : ∀ y ∈ c, τ y = y) :
    (∏ s ∈ S, A s ((c.formPerm * τ) s)) =
      (∏ s ∈ S \ c.toFinset, A s (τ s)) *
        (walkWeight A c * A (c.getLast hc_ne) (c.head hc_ne)) := by
  rw [← Finset.prod_sdiff hc_sub (f := fun s => A s ((c.formPerm * τ) s))]; congr 1
  · refine Finset.prod_congr rfl fun s hs => ?_
    have hs_not : s ∉ c := by simpa [List.mem_toFinset] using (Finset.mem_sdiff.mp hs).2
    have hτs_not : τ s ∉ c := fun hm => hs_not (τ.injective (hτ (τ s) hm) ▸ hm)
    rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hτs_not]
  · rw [← prod_formPerm_eq_cycleWeight A c hc_nodup hc_ne]
    exact Finset.prod_congr rfl fun s hs => by
      rw [Equiv.Perm.mul_apply, hτ s (List.mem_toFinset.mp hs)]

private lemma repSubstring_disjoint {n : ℕ} {r u : Fin n} (x : WalkPermTriple n r u) (hx : x.i < n)
    {l₁ l₂ : Fin (n - x.i + 1)} (hfirst : firstRepIndices (walkFun x hx) = some (l₁, l₂))
    (hdisj : ∀ t : Fin (n - x.i + 1), l₁ < t → t ≤ l₂ → walkFun x hx t ∉ x.S) :
    Disjoint x.S (repSubstring (walkFun x hx)).toFinset := by
  have hc_len := repSubstring_length hfirst
  have hlt : l₁.1 < l₂.1 := (firstRepIndices_eq_some_iff.mp hfirst).1
  rw [Finset.disjoint_left]; intro y hyx hyc
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hyc)
  rw [repSubstring_getElem hfirst t ht] at hyx
  have ht_lt : t < l₂.1 - l₁.1 := by rw [← hc_len]; exact ht
  exact hdisj ⟨l₁.1 + 1 + t, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    (Fin.mk_le_mk.mpr (by omega)) hyx

private lemma orbitList_toFinset_subset {n : ℕ} (S : Finset (Fin n)) (sigma : Equiv.Perm S)
    {v : Fin n} (hv : v ∈ S) : (orbitList (Equiv.Perm.ofSubtype sigma) v).toFinset ⊆ S :=
  fun y hy => orbitList_subset_of_invariant (Equiv.Perm.ofSubtype sigma) v S hv
    (fun z hz => by simp [Equiv.Perm.ofSubtype_apply_of_mem, hz]) y (List.mem_toFinset.mp hy)

private lemma extractRootCycle_hfix {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i = n) :
    let sigma0 := Equiv.Perm.ofSubtype x.sigma; let c := orbitList sigma0 r
    ∀ a, a ∉ x.S \ c.toFinset → (c.formPerm⁻¹ * sigma0) a = a := by
  intro sigma0 c a ha
  have hS_univ : x.S = Finset.univ :=
    Finset.eq_univ_of_card x.S (by rw [x.card_eq, hx, Fintype.card_fin])
  have ha_c : a ∈ c := by
    rw [hS_univ, Finset.mem_sdiff] at ha; push Not at ha
    exact List.mem_toFinset.mp (ha (Finset.mem_univ a))
  rw [Equiv.Perm.mul_apply, ← orbitList_formPerm_apply_of_mem sigma0 r a ha_c]
  exact Equiv.symm_apply_apply c.formPerm a

private noncomputable def extractRootCycle {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i = n) : WalkPermTriple n r u :=
  let sigma0 := Equiv.Perm.ofSubtype x.sigma
  let c := orbitList sigma0 r
  let S' := x.S \ c.toFinset
  have hS_univ : x.S = Finset.univ :=
    Finset.eq_univ_of_card x.S (by rw [x.card_eq, hx, Fintype.card_fin])
  have hc_ne : c ≠ [] := orbitList_ne_nil sigma0 r
  have hc_nodup : c.Nodup := orbitList_nodup sigma0 r
  have hc_sub : c.toFinset ⊆ x.S := by rw [hS_univ]; exact Finset.subset_univ _
  have hcard' : S'.card = n - c.length := by
    rw [Finset.card_sdiff_of_subset hc_sub, x.card_eq, hx, List.toFinset_card_of_nodup hc_nodup]
  have hlt' : S'.card < n := by
    have hpos : 0 < c.length := List.length_pos_iff_ne_nil.mpr hc_ne
    have hn : 0 < n := r.pos; omega
  have hru : r = u := by
    rcases x.lam_spec with ⟨_, hru, _⟩ | ⟨hlt, _⟩
    · exact hru
    · exact absurd hx hlt.ne
  have hlen' : (c ++ [r]).length = n - S'.card + 1 := by
    have hle : c.length ≤ n := by
      rw [← List.toFinset_card_of_nodup hc_nodup]; simpa using Finset.card_le_univ c.toFinset
    simp [hcard']; omega
  have hhead' : (c ++ [r]).head? = some r := by
    have hne : c ++ [r] ≠ [] := List.append_ne_nil_of_left_ne_nil hc_ne [r]
    rw [List.head?_eq_some_head hne, List.head_append_of_ne_nil hc_ne, List.head_eq_getElem,
      orbitList_getElem_zero]
  ⟨S'.card, S', rfl, restrictPerm S' (c.formPerm⁻¹ * sigma0) (extractRootCycle_hfix x hx),
    c ++ [r], Or.inr ⟨hlt', hlen', hhead', by simp [hru]⟩⟩

private lemma extractRootCycle_ofSubtype_sigma {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i = n) :
    Equiv.Perm.ofSubtype (extractRootCycle x hx).sigma =
      (orbitList (Equiv.Perm.ofSubtype x.sigma) r).formPerm⁻¹ * Equiv.Perm.ofSubtype x.sigma := by
  unfold extractRootCycle; exact ofSubtype_restrictPerm _ _ (extractRootCycle_hfix x hx)

private lemma lam_decomp_rep {n : ℕ} {r u : Fin n} (x : WalkPermTriple n r u) (hx : x.i < n)
    {l₁ l₂ : Fin (n - x.i + 1)} (hfirst : firstRepIndices (walkFun x hx) = some (l₁, l₂)) :
    x.lam.take (l₁.1 + 1) ++ repSubstring (walkFun x hx) ++ x.lam.drop (l₂.1 + 1) = x.lam := by
  have hlt : l₁.1 < l₂.1 := (firstRepIndices_eq_some_iff.mp hfirst).1
  have hlen := lam_length_of_lt x hx; have hclen := repSubstring_length hfirst
  have hpre_len : (x.lam.take (l₁.1 + 1)).length = l₁.1 + 1 := List.length_take_of_le (by omega)
  have hdrop_len : (x.lam.drop (l₂.1 + 1)).length = n - x.i + 1 - (l₂.1 + 1) := by
    rw [List.length_drop, hlen]
  have hmid_len : (x.lam.take (l₁.1 + 1) ++ repSubstring (walkFun x hx)).length = l₂.1 + 1 := by
    rw [List.length_append, hpre_len, hclen]; omega
  refine List.ext_getElem (by rw [List.length_append, hmid_len, hdrop_len, hlen]; omega)
    fun t ht1 ht2 => ?_
  rw [List.length_append, hmid_len, hdrop_len] at ht1
  by_cases ht_pre : t < l₁.1 + 1
  · rw [List.getElem_append_left (by rw [hmid_len]; omega),
      List.getElem_append_left (by rw [hpre_len]; exact ht_pre), List.getElem_take]
  · by_cases ht_mid : t < l₂.1 + 1
    · rw [List.getElem_append_left (by rw [hmid_len]; exact ht_mid),
        List.getElem_append_right (by rw [hpre_len]; omega), repSubstring_getElem hfirst]
      simp only [walkFun, hpre_len]; congr 1; omega
    · rw [List.getElem_append_right (by rw [hmid_len]; omega), List.getElem_drop]
      simp only [hmid_len]; congr 1; omega

private lemma adjoinRepCycle_hfix {n : ℕ} {r u : Fin n} (x : WalkPermTriple n r u) (hx : x.i < n) :
    let c := repSubstring (walkFun x hx)
    ∀ a, a ∉ x.S ∪ c.toFinset → (c.formPerm * Equiv.Perm.ofSubtype x.sigma) a = a := by
  intro c a ha; rw [Finset.mem_union, List.mem_toFinset] at ha; push Not at ha
  rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem x.sigma ha.1,
    List.formPerm_apply_of_notMem ha.2]

private noncomputable def adjoinRepCycle {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n) (l₁ l₂ : Fin (n - x.i + 1))
    (hfirst : firstRepIndices (walkFun x hx) = some (l₁, l₂))
    (hdisj : ∀ t : Fin (n - x.i + 1), l₁ < t → t ≤ l₂ → walkFun x hx t ∉ x.S) :
    WalkPermTriple n r u :=
  let fx := walkFun x hx; let c := repSubstring fx; let S' := x.S ∪ c.toFinset
  have hc_nodup : c.Nodup := repSubstring_nodup fx
  have hc_len : c.length = l₂.1 - l₁.1 := repSubstring_length hfirst
  have hrep : IsFirstRepPair fx l₁ l₂ := firstRepIndices_eq_some_iff.mp hfirst
  have hlt : l₁.1 < l₂.1 := hrep.1
  have hS_disj : Disjoint x.S c.toFinset := repSubstring_disjoint x hx hfirst hdisj
  have hcard' : S'.card = x.i + c.length := by
    rw [Finset.card_union_of_disjoint hS_disj, x.card_eq, List.toFinset_card_of_nodup hc_nodup]
  let sigma' :=
    restrictPerm S' (c.formPerm * Equiv.Perm.ofSubtype x.sigma) (adjoinRepCycle_hfix x hx)
  let lam' : List (Fin n) :=
    if heq : S'.card = n then [] else x.lam.take (l₁.1 + 1) ++ x.lam.drop (l₂.1 + 1)
  have hspec' :
      (S'.card = n ∧ r = u ∧ lam' = []) ∨
        (S'.card < n ∧ lam'.length = n - S'.card + 1 ∧
          lam'.head? = some r ∧ lam'.getLast? = some u) := by
    by_cases heq : S'.card = n
    · have hl0 : l₁.1 = 0 ∧ l₂.1 = n - x.i := by
        have hcard_eq : x.i + (l₂.1 - l₁.1) = n := by rw [← hc_len, ← hcard', heq]
        omega
      have hru : r = u := by
        have hl₁_eq : l₁ = 0 := Fin.ext hl0.1
        have hl₂_eq : l₂ = ⟨n - x.i, Nat.lt_succ_self _⟩ := Fin.ext hl0.2
        have hstep : fx 0 = fx ⟨n - x.i, Nat.lt_succ_self _⟩ := by
          rw [← hl₁_eq, hrep.2.1, hl₂_eq]
        exact (lam_head_of_lt x hx).symm.trans (hstep.trans (lam_last_of_lt x hx))
      exact Or.inl ⟨heq, hru, dite_eq_left heq⟩
    · have hlt' : S'.card < n := lt_of_le_of_ne (by simpa using S'.card_le_univ) heq
      have hlam'_def : lam' = x.lam.take (l₁.1 + 1) ++ x.lam.drop (l₂.1 + 1) := dite_eq_right heq
      have hlen_x := lam_length_of_lt x hx
      have hpre_len : (x.lam.take (l₁.1 + 1)).length = l₁.1 + 1 := List.length_take_of_le (by omega)
      have hdrop_len : (x.lam.drop (l₂.1 + 1)).length = n - x.i + 1 - (l₂.1 + 1) := by
        rw [List.length_drop, hlen_x]
      have hlen' : lam'.length = n - S'.card + 1 := by
        rw [hlam'_def, List.length_append, hpre_len, hdrop_len, hcard', hc_len]; omega
      have hpre_ne : x.lam.take (l₁.1 + 1) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, hpre_len]; omega
      have hhead' : lam'.head? = some r := by
        have hne : lam' ≠ [] := List.length_pos_iff_ne_nil.mp (by rw [hlen']; omega)
        rw [hlam'_def] at hne ⊢
        rw [List.head?_eq_some_head hne, List.head_append_of_ne_nil hpre_ne, List.head_eq_getElem,
          List.getElem_take]
        exact congrArg some (lam_head_of_lt x hx)
      have hlast' : lam'.getLast? = some u := by
        rw [hlam'_def]
        by_cases hdrop : x.lam.drop (l₂.1 + 1) = []
        · have hdrop_zero : (x.lam.drop (l₂.1 + 1)).length = 0 := by simp [hdrop]
          have hl₂_eq : l₂.1 = n - x.i := by rw [hdrop_len] at hdrop_zero; omega
          have hlam'_eq :
              x.lam.take (l₁.1 + 1) ++ x.lam.drop (l₂.1 + 1) = x.lam.take (l₁.1 + 1) := by
            simp [hdrop]
          rw [hlam'_eq, List.getLast?_eq_some_getLast hpre_ne, List.getLast_eq_getElem,
            List.getElem_take]
          congr 1; simp only [hpre_len, Nat.add_sub_cancel]
          have heq12 : fx l₁ = fx l₂ := hrep.2.1
          rw [(Fin.ext hl₂_eq : l₂ = ⟨n - x.i, Nat.lt_succ_self _⟩)] at heq12
          exact heq12.trans (lam_last_of_lt x hx)
        · rw [List.getLast?_append_of_ne_nil _ hdrop, List.getLast?_eq_some_getLast hdrop,
            List.getLast_eq_getElem, List.getElem_drop]
          congr 1
          have hdrop_pos : 0 < (x.lam.drop (l₂.1 + 1)).length :=
            List.length_pos_iff_ne_nil.mpr hdrop
          simp only [show l₂.1 + 1 + ((x.lam.drop (l₂.1 + 1)).length - 1) = n - x.i by
            rw [hdrop_len] at hdrop_pos ⊢; omega]
          exact lam_last_of_lt x hx
      exact Or.inr ⟨hlt', hlen', hhead', hlast'⟩
  ⟨S'.card, S', rfl, sigma', lam', hspec'⟩

private lemma adjoinRepCycle_ofSubtype_sigma {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n) (l₁ l₂ : Fin (n - x.i + 1))
    (hfirst : firstRepIndices (walkFun x hx) = some (l₁, l₂))
    (hdisj : ∀ t : Fin (n - x.i + 1), l₁ < t → t ≤ l₂ → walkFun x hx t ∉ x.S) :
    Equiv.Perm.ofSubtype (adjoinRepCycle x hx l₁ l₂ hfirst hdisj).sigma =
      (repSubstring (walkFun x hx)).formPerm * Equiv.Perm.ofSubtype x.sigma := by
  unfold adjoinRepCycle; exact ofSubtype_restrictPerm _ _ (adjoinRepCycle_hfix x hx)

private lemma spliceCycleAt_hfix {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (h : Fin x.lam.length) (hh : x.lam[h.1] ∈ x.S) :
    let sigma0 := Equiv.Perm.ofSubtype x.sigma; let c := orbitList sigma0 x.lam[h.1]
    ∀ a, a ∉ x.S \ c.toFinset → (c.formPerm⁻¹ * sigma0) a = a := by
  intro sigma0 c a ha; rw [Finset.mem_sdiff, List.mem_toFinset] at ha
  by_cases haS : a ∈ x.S
  · have hac : a ∈ c := by by_contra hna; exact ha ⟨haS, hna⟩
    rw [Equiv.Perm.mul_apply, ← orbitList_formPerm_apply_of_mem sigma0 x.lam[h.1] a hac]
    exact Equiv.symm_apply_apply c.formPerm a
  · have hac : a ∉ c := fun hm =>
      haS (orbitList_toFinset_subset x.S x.sigma hh (List.mem_toFinset.mpr hm))
    rw [Equiv.Perm.mul_apply]
    simp only [sigma0, Equiv.Perm.ofSubtype_apply_of_not_mem x.sigma haS,
      Equiv.Perm.inv_eq_iff_eq, List.formPerm_apply_of_notMem hac]

private noncomputable def spliceCycleAt {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n)
    (h : Fin x.lam.length) (hh : x.lam[h.1] ∈ x.S) : WalkPermTriple n r u :=
  let v := x.lam[h.1]; let sigma0 := Equiv.Perm.ofSubtype x.sigma
  let c := orbitList sigma0 v; let c₁ := c.rotate 1; let S' := x.S \ c.toFinset
  have hc_ne : c ≠ [] := orbitList_ne_nil sigma0 v
  have hc_nodup : c.Nodup := orbitList_nodup sigma0 v
  have hc_sub : c.toFinset ⊆ x.S := orbitList_toFinset_subset x.S x.sigma hh
  let sigma' := restrictPerm S' (c.formPerm⁻¹ * sigma0) (spliceCycleAt_hfix x h hh)
  let lam' := x.lam.take (h.1 + 1) ++ c₁ ++ x.lam.drop (h.1 + 1)
  have hlen_x := lam_length_of_lt x hx
  have hcard' : S'.card = x.i - c.length := by
    rw [Finset.card_sdiff_of_subset hc_sub, x.card_eq, List.toFinset_card_of_nodup hc_nodup]
  have hc_le : c.length ≤ x.i := by
    rw [← List.toFinset_card_of_nodup hc_nodup, ← x.card_eq]; exact Finset.card_le_card hc_sub
  have hlt' : S'.card < n := by
    have hpos : 0 < c.length := List.length_pos_iff_ne_nil.mpr hc_ne; omega
  have hpre_len : (x.lam.take (h.1 + 1)).length = h.1 + 1 := List.length_take_of_le (by omega)
  have hdrop_len : (x.lam.drop (h.1 + 1)).length = n - x.i + 1 - (h.1 + 1) := by
    rw [List.length_drop]; omega
  have hlen' : lam'.length = n - S'.card + 1 := by
    rw [List.length_append, List.length_append, hpre_len, List.length_rotate, hdrop_len, hcard']
    omega
  have hhead' : lam'.head? = some r := by
    have hne : lam' ≠ [] := List.length_pos_iff_ne_nil.mp (by rw [hlen']; omega)
    rw [List.head?_eq_some_head hne, List.head_eq_getElem]; congr 1; dsimp only [lam']
    rw [List.getElem_append_left (by rw [List.length_append, hpre_len]; omega),
      List.getElem_append_left (by rw [hpre_len]; omega), List.getElem_take]
    exact lam_head_of_lt x hx
  have hlast' : lam'.getLast? = some u := by
    by_cases hdrop : x.lam.drop (h.1 + 1) = []
    · have hdrop_zero : (x.lam.drop (h.1 + 1)).length = 0 := by simp [hdrop]
      have hh_eq : h.1 = n - x.i := by rw [hdrop_len] at hdrop_zero; omega
      have hne : lam' ≠ [] := List.length_pos_iff_ne_nil.mp (by rw [hlen']; omega)
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]; congr 1; dsimp only [lam']
      simp only [hdrop, List.append_nil, List.length_append, hpre_len, c₁, List.length_rotate]
      have hpos : 0 < c.length := List.length_pos_iff_ne_nil.mpr hc_ne
      rw [List.getElem_append_right (by omega)]; simp only [List.getElem_rotate, hpre_len]
      have hidx0 : (h.1 + 1 + c.length - 1 - (h.1 + 1) + 1) % c.length = 0 := by
        rw [show h.1 + 1 + c.length - 1 - (h.1 + 1) + 1 = c.length by omega, Nat.mod_self]
      have hce :
          c[(h.1 + 1 + c.length - 1 - (h.1 + 1) + 1) % c.length]'(Nat.mod_lt _ hpos) =
            c[0]'hpos := by
        simp only [hidx0]
      rw [hce]; dsimp only [c]; rw [orbitList_getElem_zero]; simp only [v, hh_eq]
      exact lam_last_of_lt x hx
    · rw [List.getLast?_append_of_ne_nil _ hdrop, List.getLast?_eq_some_getLast hdrop,
        List.getLast_eq_getElem, List.getElem_drop]; congr 1
      have hdrop_pos : 0 < (x.lam.drop (h.1 + 1)).length := List.length_pos_iff_ne_nil.mpr hdrop
      simp only [show h.1 + 1 + ((x.lam.drop (h.1 + 1)).length - 1) = n - x.i by
        rw [hdrop_len] at hdrop_pos ⊢; omega]
      exact lam_last_of_lt x hx
  ⟨S'.card, S', rfl, sigma', lam', Or.inr ⟨hlt', hlen', hhead', hlast'⟩⟩

private lemma spliceCycleAt_ofSubtype_sigma {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n) (h : Fin x.lam.length) (hh : x.lam[h.1] ∈ x.S) :
    Equiv.Perm.ofSubtype (spliceCycleAt x hx h hh).sigma =
      (orbitList (Equiv.Perm.ofSubtype x.sigma) x.lam[h.1]).formPerm⁻¹ *
        Equiv.Perm.ofSubtype x.sigma := by
  unfold spliceCycleAt; exact ofSubtype_restrictPerm _ _ (spliceCycleAt_hfix x h hh)

private lemma sign_remove_cycle {n i : ℕ} (S : Finset (Fin n)) (hcard : S.card = i)
    (sigma : Equiv.Perm S) (c : List (Fin n)) (hc_nodup : c.Nodup) (hc_ne : c ≠ [])
    (hc_sub : c.toFinset ⊆ S)
    (hfix : ∀ a, a ∉ S \ c.toFinset → (c.formPerm⁻¹ * Equiv.Perm.ofSubtype sigma) a = a) :
    (-1 : ℤˣ) ^ (S \ c.toFinset).card *
        Equiv.Perm.sign (restrictPerm (S \ c.toFinset)
          (c.formPerm⁻¹ * Equiv.Perm.ofSubtype sigma) hfix) =
      - ((-1 : ℤˣ) ^ i * Equiv.Perm.sign sigma) := by
  have hpos : 0 < c.length := List.length_pos_iff_ne_nil.mpr hc_ne
  have hle : c.length ≤ i := by
    rw [← List.toFinset_card_of_nodup hc_nodup, ← hcard]; exact Finset.card_le_card hc_sub
  rw [Finset.card_sdiff_of_subset hc_sub, hcard, List.toFinset_card_of_nodup hc_nodup,
    sign_restrictPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
    sign_formPerm_of_nodup c hc_nodup, Equiv.Perm.sign_ofSubtype, ← mul_assoc]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [← pow_add, show i - c.length + (c.length - 1) = i - 1 by omega, hk]
  simp [pow_succ, neg_mul]

private lemma sign_add_cycle {n i : ℕ} (S : Finset (Fin n)) (hcard : S.card = i)
    (sigma : Equiv.Perm S) (c : List (Fin n)) (hc_nodup : c.Nodup) (hc_ne : c ≠ [])
    (hdisj : Disjoint S c.toFinset)
    (hfix : ∀ a, a ∉ S ∪ c.toFinset → (c.formPerm * Equiv.Perm.ofSubtype sigma) a = a) :
    (-1 : ℤˣ) ^ (S ∪ c.toFinset).card *
        Equiv.Perm.sign (restrictPerm (S ∪ c.toFinset)
          (c.formPerm * Equiv.Perm.ofSubtype sigma) hfix) =
      - ((-1 : ℤˣ) ^ i * Equiv.Perm.sign sigma) := by
  have hpos : 0 < c.length := List.length_pos_iff_ne_nil.mpr hc_ne
  rw [Finset.card_union_of_disjoint hdisj, hcard, List.toFinset_card_of_nodup hc_nodup,
    sign_restrictPerm, Equiv.Perm.sign_mul, sign_formPerm_of_nodup c hc_nodup,
    Equiv.Perm.sign_ofSubtype, ← mul_assoc, ← pow_add,
    show i + c.length + (c.length - 1) = i + 2 * (c.length - 1) + 1 by omega,
    pow_add, pow_add, pow_mul]
  simp [mul_comm, neg_mul]

private lemma prod_remove_cycle {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n)) (sigma : Equiv.Perm S)
    (c : List (Fin n)) (hc_nodup : c.Nodup) (hc_ne : c ≠ []) (hc_sub : c.toFinset ⊆ S)
    (hfix : ∀ a, a ∉ S \ c.toFinset → (c.formPerm⁻¹ * Equiv.Perm.ofSubtype sigma) a = a)
    (hact : ∀ y ∈ c, c.formPerm y = Equiv.Perm.ofSubtype sigma y) :
    (∏ s ∈ S, A s (Equiv.Perm.ofSubtype sigma s)) =
      (∏ s ∈ S \ c.toFinset,
          A s (Equiv.Perm.ofSubtype (restrictPerm (S \ c.toFinset)
            (c.formPerm⁻¹ * Equiv.Perm.ofSubtype sigma) hfix) s)) *
        (walkWeight A c * A (c.getLast hc_ne) (c.head hc_ne)) := by
  set τ := c.formPerm⁻¹ * Equiv.Perm.ofSubtype sigma
  have hτ : ∀ y ∈ c, τ y = y := fun y hy => by
    rw [Equiv.Perm.mul_apply, ← hact y hy]; exact Equiv.symm_apply_apply c.formPerm y
  rw [ofSubtype_restrictPerm]
  conv_lhs => rw [show Equiv.Perm.ofSubtype sigma = c.formPerm * τ by
    rw [← mul_assoc, mul_inv_cancel, one_mul]]
  exact prod_sdiff_union_cycle A S c hc_nodup hc_ne hc_sub τ hτ

private lemma prod_add_cycle {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n)) (sigma : Equiv.Perm S)
    (c : List (Fin n)) (hc_nodup : c.Nodup) (hc_ne : c ≠ [])
    (hdisj : Disjoint S c.toFinset)
    (hfix : ∀ a, a ∉ S ∪ c.toFinset → (c.formPerm * Equiv.Perm.ofSubtype sigma) a = a) :
    (∏ s ∈ S ∪ c.toFinset,
        A s (Equiv.Perm.ofSubtype (restrictPerm (S ∪ c.toFinset)
          (c.formPerm * Equiv.Perm.ofSubtype sigma) hfix) s)) =
      (∏ s ∈ S, A s (Equiv.Perm.ofSubtype sigma s)) *
        (walkWeight A c * A (c.getLast hc_ne) (c.head hc_ne)) := by
  rw [ofSubtype_restrictPerm]
  have hτ : ∀ y ∈ c, Equiv.Perm.ofSubtype sigma y = y := fun y hy =>
    Equiv.Perm.ofSubtype_apply_of_not_mem sigma
      (Finset.disjoint_right.mp hdisj (List.mem_toFinset.mpr hy))
  have h := prod_sdiff_union_cycle A (S ∪ c.toFinset) c hc_nodup hc_ne
    Finset.subset_union_right (Equiv.Perm.ofSubtype sigma) hτ
  rwa [Finset.union_sdiff_cancel_right hdisj] at h

private lemma tripleSign_extractRootCycle {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i = n) :
    tripleSign (extractRootCycle x hx) = - tripleSign x := by
  rw [tripleSign_def, tripleSign_def]; unfold extractRootCycle; dsimp only
  have hS_univ : x.S = Finset.univ :=
    Finset.eq_univ_of_card x.S (by rw [x.card_eq, hx, Fintype.card_fin])
  exact sign_remove_cycle x.S x.card_eq x.sigma _ (orbitList_nodup _ r) (orbitList_ne_nil _ r)
    (fun y _ => by rw [hS_univ]; exact Finset.mem_univ y) _

private lemma tripleWeight_extractRootCycle {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i = n) :
    tripleWeight A (extractRootCycle x hx) = tripleWeight A x := by
  rw [tripleWeight_eq_ofSubtype, tripleWeight_eq_ofSubtype]
  have hlam_x : x.lam = [] := by
    rcases x.lam_spec with ⟨_, _, hl⟩ | ⟨hlt, _⟩
    · exact hl
    · exact absurd hx hlt.ne
  rw [hlam_x, walkWeight_nil, mul_one]; unfold extractRootCycle; dsimp only
  set sigma0 := Equiv.Perm.ofSubtype x.sigma; set c := orbitList sigma0 r
  have hc_ne : c ≠ [] := orbitList_ne_nil sigma0 r
  have hS_univ : x.S = Finset.univ :=
    Finset.eq_univ_of_card x.S (by rw [x.card_eq, hx, Fintype.card_fin])
  have hwalk :
      walkWeight A (c ++ [r]) = walkWeight A c * A (c.getLast hc_ne) (c.head hc_ne) := by
    rw [walkWeight_append A c [r] hc_ne (List.cons_ne_nil r []), walkWeight_singleton, mul_one,
      List.head_cons, List.head_eq_getElem]
    congr 2
    exact (orbitList_getElem_zero sigma0 r).symm
  rw [hwalk]
  exact (prod_remove_cycle A x.S x.sigma c (orbitList_nodup sigma0 r) hc_ne
    (fun y _ => by rw [hS_univ]; exact Finset.mem_univ y) (extractRootCycle_hfix x hx)
    (fun y hy => orbitList_formPerm_apply_of_mem sigma0 r y hy)).symm

private lemma tripleSign_adjoinRepCycle {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n) (l₁ l₂ : Fin (n - x.i + 1))
    (hfirst : firstRepIndices (walkFun x hx) = some (l₁, l₂))
    (hdisj : ∀ t : Fin (n - x.i + 1), l₁ < t → t ≤ l₂ → walkFun x hx t ∉ x.S) :
    tripleSign (adjoinRepCycle x hx l₁ l₂ hfirst hdisj) = - tripleSign x := by
  rw [tripleSign_def, tripleSign_def]; unfold adjoinRepCycle; dsimp only
  have hc_len := repSubstring_length hfirst
  have hlt : l₁.1 < l₂.1 := (firstRepIndices_eq_some_iff.mp hfirst).1
  exact sign_add_cycle x.S x.card_eq x.sigma (repSubstring (walkFun x hx))
    (repSubstring_nodup _) (List.length_pos_iff_ne_nil.mp (by omega))
    (repSubstring_disjoint x hx hfirst hdisj) _

private lemma tripleWeight_adjoinRepCycle {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n) (l₁ l₂ : Fin (n - x.i + 1))
    (hfirst : firstRepIndices (walkFun x hx) = some (l₁, l₂))
    (hdisj : ∀ t : Fin (n - x.i + 1), l₁ < t → t ≤ l₂ → walkFun x hx t ∉ x.S) :
    tripleWeight A (adjoinRepCycle x hx l₁ l₂ hfirst hdisj) = tripleWeight A x := by
  rw [tripleWeight_eq_ofSubtype, tripleWeight_eq_ofSubtype]
  set fx := walkFun x hx; set c := repSubstring fx
  have hc_nodup : c.Nodup := repSubstring_nodup fx
  have hc_len : c.length = l₂.1 - l₁.1 := repSubstring_length hfirst
  have hrep : IsFirstRepPair fx l₁ l₂ := firstRepIndices_eq_some_iff.mp hfirst
  have hlt : l₁.1 < l₂.1 := hrep.1; have hc_ne : c ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  have hS_disj : Disjoint x.S c.toFinset := repSubstring_disjoint x hx hfirst hdisj
  have hlen_x := lam_length_of_lt x hx
  have hpre_ne : x.lam.take (l₁.1 + 1) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_take_of_le (by omega)]; omega
  have hlast_eq : (x.lam.take (l₁.1 + 1)).getLast hpre_ne = c.getLast hc_ne := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_take]
    have hpre_len : (x.lam.take (l₁.1 + 1)).length = l₁.1 + 1 :=
      List.length_take_of_le (by omega)
    simp only [hpre_len, Nat.add_sub_cancel]
    rw [repSubstring_getElem hfirst (c.length - 1) (Nat.sub_lt (by omega) Nat.one_pos)]
    have hidx_val : l₁.1 + 1 + (c.length - 1) = l₂.1 := by omega
    exact hrep.2.1.trans (congrArg fx (Fin.ext hidx_val.symm))
  have hwalk_x : walkWeight A x.lam =
      walkWeight A (x.lam.take (l₁.1 + 1) ++ x.lam.drop (l₂.1 + 1)) *
        (walkWeight A c * A (c.getLast hc_ne) (c.head hc_ne)) := by
    conv_lhs => rw [← lam_decomp_rep x hx hfirst]
    exact walkWeight_insert_cycle A (x.lam.take (l₁.1 + 1)) c (x.lam.drop (l₂.1 + 1))
      hpre_ne hc_ne hlast_eq
  unfold adjoinRepCycle; dsimp only
  rw [prod_add_cycle A x.S x.sigma c hc_nodup hc_ne hS_disj, hwalk_x]
  split_ifs with heq
  · rw [walkWeight_nil, mul_one]
    have hcard_eq : x.i + (l₂.1 - l₁.1) = n := by
      rw [← hc_len, ← List.toFinset_card_of_nodup hc_nodup, ← x.card_eq,
        ← Finset.card_union_of_disjoint hS_disj, heq]
    have hl0 : l₁.1 = 0 ∧ l₂.1 = n - x.i := by omega
    have hlen_pos : 1 ≤ x.lam.length := by omega
    have htake1 : x.lam.take (l₁.1 + 1) = [x.lam[0]'(by omega)] := by
      refine List.ext_getElem (by simp [List.length_take_of_le hlen_pos, hl0.1])
        fun t ht1 ht2 => ?_
      have ht0 : t = 0 := by simp at ht2; omega
      subst ht0; simp [hl0.1]
    have hdrop0 : x.lam.drop (l₂.1 + 1) = [] := by rw [List.drop_eq_nil_iff, hlen_x]; omega
    rw [htake1, hdrop0, List.append_nil, walkWeight_singleton, one_mul]
  · ring

private lemma tripleSign_spliceCycleAt {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n)
    (h : Fin x.lam.length) (hh : x.lam[h.1] ∈ x.S) :
    tripleSign (spliceCycleAt x hx h hh) = - tripleSign x := by
  rw [tripleSign_def, tripleSign_def]; unfold spliceCycleAt; dsimp only
  exact sign_remove_cycle x.S x.card_eq x.sigma _ (orbitList_nodup _ _)
    (orbitList_ne_nil _ _) (orbitList_toFinset_subset x.S x.sigma hh) _

private lemma tripleWeight_spliceCycleAt {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n)
    (h : Fin x.lam.length) (hh : x.lam[h.1] ∈ x.S) :
    tripleWeight A (spliceCycleAt x hx h hh) = tripleWeight A x := by
  rw [tripleWeight_eq_ofSubtype, tripleWeight_eq_ofSubtype]
  unfold spliceCycleAt; dsimp only
  set v := x.lam[h.1]; set sigma0 := Equiv.Perm.ofSubtype x.sigma
  set c := orbitList sigma0 v; set c₁ := c.rotate 1
  have hc_ne : c ≠ [] := orbitList_ne_nil sigma0 v
  have hc_nodup : c.Nodup := orbitList_nodup sigma0 v
  have hc₁_ne : c₁ ≠ [] := by simp [c₁, hc_ne]
  have hc₁_nodup : c₁.Nodup := List.nodup_rotate.mpr hc_nodup
  rw [prod_remove_cycle A x.S x.sigma c hc_nodup hc_ne (orbitList_toFinset_subset x.S x.sigma hh)
    (spliceCycleAt_hfix x h hh) (fun y hy => orbitList_formPerm_apply_of_mem sigma0 v y hy)]
  have hlen_x := lam_length_of_lt x hx
  have hpre_ne : x.lam.take (h.1 + 1) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_take_of_le (by omega)]; omega
  have hlast_eq : (x.lam.take (h.1 + 1)).getLast hpre_ne = c₁.getLast hc₁_ne := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_take]
    have hpre_len : (x.lam.take (h.1 + 1)).length = h.1 + 1 := List.length_take_of_le (by omega)
    simp only [hpre_len, Nat.add_sub_cancel, c₁, List.length_rotate, List.getElem_rotate]
    have hpos : 0 < c.length := List.length_pos_iff_ne_nil.mpr hc_ne
    have hmod0 : (c.length - 1 + 1) % c.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    have hce : c[(c.length - 1 + 1) % c.length]'(Nat.mod_lt _ hpos) = c[0]'hpos := by
      simp only [hmod0]
    exact (orbitList_getElem_zero sigma0 v).symm.trans hce.symm
  have hwalk_ins := walkWeight_insert_cycle A (x.lam.take (h.1 + 1)) c₁
    (x.lam.drop (h.1 + 1)) hpre_ne hc₁_ne hlast_eq
  rw [List.take_append_drop] at hwalk_ins; rw [hwalk_ins]
  have hcyc_eq :
      walkWeight A c₁ * A (c₁.getLast hc₁_ne) (c₁.head hc₁_ne) =
        walkWeight A c * A (c.getLast hc_ne) (c.head hc_ne) := by
    rw [← prod_formPerm_eq_cycleWeight A c₁ hc₁_nodup hc₁_ne,
      ← prod_formPerm_eq_cycleWeight A c hc_nodup hc_ne,
      toFinset_rotate c 1, List.formPerm_rotate c hc_nodup 1]
  rw [hcyc_eq]; ring

private lemma not_injective_of_lastMemIndex_none {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n)
    (hlast : lastMemIndex x.lam x.S = none) : ¬ Function.Injective (walkFun x hx) := by
  intro hinj
  have hmap : ∀ t : Fin (n - x.i + 1), walkFun x hx t ∈ Finset.univ \ x.S := fun t =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (lastMemIndex_eq_none_iff x.lam x.S).mp hlast
      ⟨t.1, by rw [lam_length_of_lt x hx]; exact t.2⟩⟩
  have hcard_le := Fintype.card_le_of_injective
    (fun t : Fin (n - x.i + 1) => (⟨walkFun x hx t, hmap t⟩ : ↥(Finset.univ \ x.S)))
    (fun a b hab => hinj (congrArg Subtype.val hab))
  have hsdiff_card : (Finset.univ \ x.S).card = n - x.i := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, x.card_eq]
  simp only [Fintype.card_coe, hsdiff_card, Fintype.card_fin] at hcard_le; omega

private lemma disj_of_lastMemIndex_none {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n)
    (hlast : lastMemIndex x.lam x.S = none) (l₁ l₂ : Fin (n - x.i + 1)) :
    ∀ t : Fin (n - x.i + 1), l₁ < t → t ≤ l₂ → walkFun x hx t ∉ x.S := fun t _ _ =>
  (lastMemIndex_eq_none_iff x.lam x.S).mp hlast
    ⟨t.1, by rw [lam_length_of_lt x hx]; exact t.2⟩

private lemma disj_of_lastMemIndex_some {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n) {h : Fin x.lam.length}
    (hlast : lastMemIndex x.lam x.S = some h) {l₁ l₂ : Fin (n - x.i + 1)} (hlt : h.1 < l₁.1) :
    ∀ t : Fin (n - x.i + 1), l₁ < t → t ≤ l₂ → walkFun x hx t ∉ x.S := by
  intro t ht1 _; have hlen := lam_length_of_lt x hx; have ht1' : l₁.1 < t.1 := ht1
  exact ((lastMemIndex_eq_some_iff x.lam x.S h).mp hlast).2
    ⟨t.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))

private noncomputable def straubingStep {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hxlt : x.i < n) :
    (hlast : Option (Fin x.lam.length)) → lastMemIndex x.lam x.S = hlast →
    (hfirst : Option (Fin (n - x.i + 1) × Fin (n - x.i + 1))) →
    firstRepIndices (walkFun x hxlt) = hfirst →
    WalkPermTriple n r u
  | none, hlast, none, hfirst =>
    absurd (firstRepIndices_eq_none_iff.mp hfirst)
      (not_injective_of_lastMemIndex_none x hxlt hlast)
  | none, hlast, some (l₁, l₂), hfirst =>
    adjoinRepCycle x hxlt l₁ l₂ hfirst (disj_of_lastMemIndex_none x hxlt hlast l₁ l₂)
  | some h, hlast, none, _ =>
    spliceCycleAt x hxlt h ((lastMemIndex_eq_some_iff x.lam x.S h).mp hlast).1
  | some h, hlast, some (l₁, l₂), hfirst =>
    if hlt : h.1 < l₁.1 then
      adjoinRepCycle x hxlt l₁ l₂ hfirst (disj_of_lastMemIndex_some x hxlt hlast hlt)
    else
      spliceCycleAt x hxlt h ((lastMemIndex_eq_some_iff x.lam x.S h).mp hlast).1

private lemma straubingStep_none_some {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hxlt : x.i < n)
    {o1} (h1 : lastMemIndex x.lam x.S = o1) (ho1 : o1 = none)
    {o2} (h2 : firstRepIndices (walkFun x hxlt) = o2) {l₁ l₂} (ho2 : o2 = some (l₁, l₂)) :
    straubingStep x hxlt o1 h1 o2 h2 =
      adjoinRepCycle x hxlt l₁ l₂ (h2.trans ho2)
        (disj_of_lastMemIndex_none x hxlt (h1.trans ho1) l₁ l₂) := by
  subst ho1 ho2; rfl

private lemma straubingStep_some_none {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hxlt : x.i < n)
    {o1} (h1 : lastMemIndex x.lam x.S = o1) {h} (ho1 : o1 = some h)
    {o2} (h2 : firstRepIndices (walkFun x hxlt) = o2) (ho2 : o2 = none) :
    straubingStep x hxlt o1 h1 o2 h2 =
      spliceCycleAt x hxlt h ((lastMemIndex_eq_some_iff x.lam x.S h).mp (h1.trans ho1)).1 := by
  subst ho1 ho2; rfl

private lemma straubingStep_some_some_pos {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hxlt : x.i < n)
    {o1} (h1 : lastMemIndex x.lam x.S = o1) {h} (ho1 : o1 = some h)
    {o2} (h2 : firstRepIndices (walkFun x hxlt) = o2) {l₁ l₂} (ho2 : o2 = some (l₁, l₂))
    (hlt : h.1 < l₁.1) :
    straubingStep x hxlt o1 h1 o2 h2 =
      adjoinRepCycle x hxlt l₁ l₂ (h2.trans ho2)
        (disj_of_lastMemIndex_some x hxlt (h1.trans ho1) hlt) := by
  subst ho1 ho2; exact dite_eq_left hlt

private lemma straubingStep_some_some_neg {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hxlt : x.i < n)
    {o1} (h1 : lastMemIndex x.lam x.S = o1) {h} (ho1 : o1 = some h)
    {o2} (h2 : firstRepIndices (walkFun x hxlt) = o2) {l₁ l₂} (ho2 : o2 = some (l₁, l₂))
    (hlt : ¬ h.1 < l₁.1) :
    straubingStep x hxlt o1 h1 o2 h2 =
      spliceCycleAt x hxlt h ((lastMemIndex_eq_some_iff x.lam x.S h).mp (h1.trans ho1)).1 := by
  subst ho1 ho2; exact dite_eq_right hlt

/-- The Straubing–DeFranco sign-reversing, weight-preserving involution on
`WalkPermTriple n r u`. -/
noncomputable def straubingInvolution (n : ℕ) (r u : Fin n) :
    WalkPermTriple n r u → WalkPermTriple n r u :=
  fun x =>
    if hx : x.i = n then extractRootCycle x hx
    else
      let hxlt : x.i < n :=
        lt_of_le_of_ne (by rw [← x.card_eq]; simpa using x.S.card_le_univ) hx
      straubingStep x hxlt (lastMemIndex x.lam x.S) rfl
        (firstRepIndices (walkFun x hxlt)) rfl

private lemma straubingInvolution_cases {n : ℕ} {r u : Fin n} (x : WalkPermTriple n r u) :
    (∃ hx : x.i = n, straubingInvolution n r u x = extractRootCycle x hx) ∨
      (∃ (hx : x.i < n) (l₁ l₂ : Fin (n - x.i + 1))
          (hfirst : firstRepIndices (walkFun x hx) = some (l₁, l₂))
          (hdisj : ∀ t : Fin (n - x.i + 1), l₁ < t → t ≤ l₂ → walkFun x hx t ∉ x.S),
        straubingInvolution n r u x = adjoinRepCycle x hx l₁ l₂ hfirst hdisj ∧
          (∀ idx : Fin x.lam.length, x.lam[idx.1] ∈ x.S → idx.1 < l₁.1)) ∨
      (∃ (hx : x.i < n) (h : Fin x.lam.length) (hh : x.lam[h.1] ∈ x.S),
        lastMemIndex x.lam x.S = some h ∧
          (∀ l₁ l₂, firstRepIndices (walkFun x hx) = some (l₁, l₂) → l₁.1 ≤ h.1) ∧
          straubingInvolution n r u x = spliceCycleAt x hx h hh) := by
  unfold straubingInvolution
  by_cases hx : x.i = n
  · exact Or.inl ⟨hx, dite_eq_left hx⟩
  · have hxlt : x.i < n :=
      lt_of_le_of_ne (by rw [← x.card_eq]; simpa using x.S.card_le_univ) hx
    rw [dite_eq_right hx]
    rcases Option.eq_none_or_eq_some (lastMemIndex x.lam x.S) with hlast | ⟨h, hlast⟩
    · have hnot_inj := not_injective_of_lastMemIndex_none x hxlt hlast
      rcases Option.eq_none_or_eq_some (firstRepIndices (walkFun x hxlt)) with
        hfirst | ⟨⟨l₁, l₂⟩, hfirst⟩
      · exact absurd (firstRepIndices_eq_none_iff.mp hfirst) hnot_inj
      · exact Or.inr (Or.inl ⟨hxlt, l₁, l₂, hfirst,
          disj_of_lastMemIndex_none x hxlt hlast l₁ l₂,
          straubingStep_none_some x hxlt rfl hlast rfl hfirst,
          fun idx hmem => absurd hmem ((lastMemIndex_eq_none_iff x.lam x.S).mp hlast idx)⟩)
    · have hh : x.lam[h.1] ∈ x.S := ((lastMemIndex_eq_some_iff x.lam x.S h).mp hlast).1
      rcases Option.eq_none_or_eq_some (firstRepIndices (walkFun x hxlt)) with
        hfirst | ⟨⟨l₁, l₂⟩, hfirst⟩
      · have hnone : ∀ l₁ l₂, firstRepIndices (walkFun x hxlt) = some (l₁, l₂) → l₁.1 ≤ h.1 :=
          fun l₁ l₂ h' => by rw [hfirst] at h'; cases h'
        exact Or.inr (Or.inr ⟨hxlt, h, hh, hlast, hnone,
          straubingStep_some_none x hxlt rfl hlast rfl hfirst⟩)
      · by_cases hlt : h.1 < l₁.1
        · refine Or.inr (Or.inl ⟨hxlt, l₁, l₂, hfirst,
            disj_of_lastMemIndex_some x hxlt hlast hlt,
            straubingStep_some_some_pos x hxlt rfl hlast rfl hfirst hlt,
            fun idx hmem => ?_⟩)
          by_contra hge; push Not at hge
          by_cases hlt_idx : h < idx
          · exact ((lastMemIndex_eq_some_iff x.lam x.S h).mp hlast).2 idx hlt_idx hmem
          · have hle_idx : idx.1 ≤ h.1 := Fin.le_def.mp (le_of_not_gt hlt_idx); omega
        · refine Or.inr (Or.inr ⟨hxlt, h, hh, hlast, fun l'₁ l'₂ h' => ?_,
            straubingStep_some_some_neg x hxlt rfl hlast rfl hfirst hlt⟩)
          rw [hfirst] at h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
          exact le_of_not_gt hlt

/-- `straubingInvolution` reverses configuration signs. -/
theorem straubingInvolution_sign (n : ℕ) (r u : Fin n) (x : WalkPermTriple n r u) :
    tripleSign (straubingInvolution n r u x) = - tripleSign x := by
  rcases straubingInvolution_cases x with
    ⟨hx, heq⟩ | ⟨hx, l₁, l₂, hfirst, hdisj, heq, _⟩ | ⟨hx, h, hh, _, _, heq⟩
  · rw [heq]; exact tripleSign_extractRootCycle x hx
  · rw [heq]; exact tripleSign_adjoinRepCycle x hx l₁ l₂ hfirst hdisj
  · rw [heq]; exact tripleSign_spliceCycleAt x hx h hh

/-- `straubingInvolution` preserves configuration weights. -/
theorem straubingInvolution_weight {K : Type*} [CommRing K] (n : ℕ) (r u : Fin n)
    (A : Matrix (Fin n) (Fin n) K) (x : WalkPermTriple n r u) :
    tripleWeight A (straubingInvolution n r u x) = tripleWeight A x := by
  rcases straubingInvolution_cases x with
    ⟨hx, heq⟩ | ⟨hx, l₁, l₂, hfirst, hdisj, heq, _⟩ | ⟨hx, h, hh, _, _, heq⟩
  · rw [heq]; exact tripleWeight_extractRootCycle A x hx
  · rw [heq]; exact tripleWeight_adjoinRepCycle A x hx l₁ l₂ hfirst hdisj
  · rw [heq]; exact tripleWeight_spliceCycleAt A x hx h hh

private lemma extractRootCycle_i_lt {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i = n) : (extractRootCycle x hx).i < n := by
  unfold extractRootCycle; dsimp only
  have hc_ne := orbitList_ne_nil (Equiv.Perm.ofSubtype x.sigma) r
  have hpos : 0 < (orbitList (Equiv.Perm.ofSubtype x.sigma) r).length :=
    List.length_pos_iff_ne_nil.mpr hc_ne
  have hS_univ : x.S = Finset.univ :=
    Finset.eq_univ_of_card x.S (by rw [x.card_eq, hx, Fintype.card_fin])
  have hc_sub : (orbitList (Equiv.Perm.ofSubtype x.sigma) r).toFinset ⊆ x.S :=
    fun z _ => hS_univ ▸ Finset.mem_univ z
  rw [Finset.card_sdiff_of_subset hc_sub, x.card_eq, hx,
    List.toFinset_card_of_nodup (orbitList_nodup _ r)]
  have hn : 0 < n := r.pos; omega

private lemma spliceCycleAt_i_lt {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n)
    (h : Fin x.lam.length) (hh : x.lam[h.1] ∈ x.S) : (spliceCycleAt x hx h hh).i < x.i := by
  unfold spliceCycleAt; dsimp only
  set sigma0 := Equiv.Perm.ofSubtype x.sigma; set c := orbitList sigma0 x.lam[h.1]
  have hc_ne := orbitList_ne_nil sigma0 x.lam[h.1]
  have hc_nodup := orbitList_nodup sigma0 x.lam[h.1]
  have hc_sub := orbitList_toFinset_subset x.S x.sigma hh
  have hc_le : c.length ≤ x.i := by
    rw [← List.toFinset_card_of_nodup hc_nodup, ← x.card_eq]; exact Finset.card_le_card hc_sub
  rw [Finset.card_sdiff_of_subset hc_sub, x.card_eq, List.toFinset_card_of_nodup hc_nodup]
  change x.i - c.length < x.i
  have hpos : 0 < c.length := List.length_pos_iff_ne_nil.mpr hc_ne; omega

private lemma straubingInvolution_ne (n : ℕ) (r u : Fin n) (x : WalkPermTriple n r u) :
    straubingInvolution n r u x ≠ x := by
  intro heq_x; have hi : (straubingInvolution n r u x).i = x.i := congrArg WalkPermTriple.i heq_x
  rcases straubingInvolution_cases x with
    ⟨hx, heq⟩ | ⟨hx, l₁, l₂, hfirst, hdisj, heq, _⟩ | ⟨hx, h, hh, _, _, heq⟩
  · rw [heq] at hi; have := extractRootCycle_i_lt x hx; omega
  · rw [heq] at hi
    have hgt : x.i < (adjoinRepCycle x hx l₁ l₂ hfirst hdisj).i := by
      unfold adjoinRepCycle; dsimp only
      have hc_len := repSubstring_length hfirst
      have hlt : l₁.1 < l₂.1 := (firstRepIndices_eq_some_iff.mp hfirst).1
      rw [Finset.card_union_of_disjoint (repSubstring_disjoint x hx hfirst hdisj), x.card_eq,
        List.toFinset_card_of_nodup (repSubstring_nodup _)]; omega
    omega
  · rw [heq] at hi; have := spliceCycleAt_i_lt x hx h hh; omega

private lemma take_append_drop_getElem_le {α : Type*} (lam : List α) {l₁ l₂ : ℕ}
    (h12 : l₁ < l₂) (h2 : l₂ < lam.length) (t : ℕ) (ht : t ≤ l₁) :
    (lam.take (l₁ + 1) ++ lam.drop (l₂ + 1))[t]'(by
      rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega) =
      lam[t]'(by omega) := by
  have hpre : (lam.take (l₁ + 1)).length = l₁ + 1 := List.length_take_of_le (by omega)
  rw [List.getElem_append_left (by omega), List.getElem_take]

private lemma take_append_drop_getElem_gt {α : Type*} (lam : List α) {l₁ l₂ : ℕ}
    (h12 : l₁ < l₂) (h2 : l₂ < lam.length) (t : ℕ) (ht1 : l₁ < t)
    (ht2 : t < (lam.take (l₁ + 1) ++ lam.drop (l₂ + 1)).length) :
    (lam.take (l₁ + 1) ++ lam.drop (l₂ + 1))[t] = lam[t + (l₂ - l₁)]'(by
      rw [List.length_append, List.length_take_of_le (by omega), List.length_drop] at ht2
      omega) := by
  have hpre : (lam.take (l₁ + 1)).length = l₁ + 1 := List.length_take_of_le (by omega)
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  congr 1; omega

private lemma insert_list_getElem_le {α : Type*} (lam c₁ : List α) {h : ℕ}
    (hh : h < lam.length) (t : ℕ) (ht : t ≤ h) :
    (lam.take (h + 1) ++ c₁ ++ lam.drop (h + 1))[t]'(by
      rw [List.length_append, List.length_append, List.length_take_of_le (by omega),
        List.length_drop]; omega) = lam[t]'(by omega) := by
  have hpre : (lam.take (h + 1)).length = h + 1 := List.length_take_of_le (by omega)
  rw [List.getElem_append_left (by rw [List.length_append, hpre]; omega),
    List.getElem_append_left (by omega), List.getElem_take]

private lemma insert_list_getElem_mid {α : Type*} (lam c₁ : List α) {h : ℕ}
    (hh : h < lam.length) (t : ℕ) (ht1 : h < t) (ht2 : t ≤ h + c₁.length) :
    (lam.take (h + 1) ++ c₁ ++ lam.drop (h + 1))[t]'(by
      rw [List.length_append, List.length_append, List.length_take_of_le (by omega),
        List.length_drop]; omega) = c₁[t - (h + 1)]'(by omega) := by
  have hpre : (lam.take (h + 1)).length = h + 1 := List.length_take_of_le (by omega)
  rw [List.getElem_append_left (by rw [List.length_append, hpre]; omega),
    List.getElem_append_right (by omega)]
  congr 1; omega

private lemma insert_list_getElem_gt {α : Type*} (lam c₁ : List α) {h : ℕ}
    (hh : h < lam.length) (t : ℕ) (ht1 : h + c₁.length < t)
    (ht2 : t < (lam.take (h + 1) ++ c₁ ++ lam.drop (h + 1)).length) :
    (lam.take (h + 1) ++ c₁ ++ lam.drop (h + 1))[t] = lam[t - c₁.length]'(by
      rw [List.length_append, List.length_append, List.length_take_of_le (by omega),
        List.length_drop] at ht2; omega) := by
  have hpre : (lam.take (h + 1)).length = h + 1 := List.length_take_of_le (by omega)
  have happ : (lam.take (h + 1) ++ c₁).length = h + 1 + c₁.length := by
    rw [List.length_append, hpre]
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  congr 1; omega

private lemma straubingInvolution_extractRootCycle {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i = n) :
    straubingInvolution n r u (extractRootCycle x hx) = x := by
  set y := extractRootCycle x hx
  have hS_univ : x.S = Finset.univ :=
    Finset.eq_univ_of_card x.S (by rw [x.card_eq, hx, Fintype.card_fin])
  obtain ⟨sigma0, hsigma0_def⟩ : ∃ σ, Equiv.Perm.ofSubtype x.sigma = σ := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c, orbitList sigma0 r = c := ⟨_, rfl⟩
  have hc_ne : c ≠ [] := hc_def ▸ orbitList_ne_nil sigma0 r
  have hc_nodup : c.Nodup := hc_def ▸ orbitList_nodup sigma0 r
  have hpos : 0 < c.length := List.length_pos_iff_ne_nil.mpr hc_ne
  have hc0 : c[0]'hpos = r := by
    have h1 : (orbitList sigma0 r)[0]'(by rw [hc_def]; exact hpos) = c[0]'hpos := by simp [hc_def]
    exact h1.symm.trans (orbitList_getElem_zero sigma0 r)
  have hc_sub : c.toFinset ⊆ x.S := by rw [hS_univ]; exact Finset.subset_univ _
  have hy_lt : y.i < n := extractRootCycle_i_lt x hx; have hy_le : y.i ≤ n := hy_lt.le
  have hy_S : y.S = x.S \ c.toFinset := by simp [y, extractRootCycle, hsigma0_def, hc_def]
  have hy_lam : y.lam = c ++ [r] := by simp [y, extractRootCycle, hsigma0_def, hc_def]
  have hy_sigma : Equiv.Perm.ofSubtype y.sigma = c.formPerm⁻¹ * sigma0 := by
    rw [← hc_def, ← hsigma0_def]; exact extractRootCycle_ofSubtype_sigma x hx
  have hlast_y : lastMemIndex y.lam y.S = none := by
    rw [lastMemIndex_eq_none_iff]; intro idx
    rw [hy_S, Finset.mem_sdiff, List.mem_toFinset, not_and_or]; right; rw [not_not]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa [hy_lam] using idx.2)) with hlt | heq
    · rw [show y.lam[idx.1] = c[idx.1] by simp [hy_lam, hlt]]; exact List.getElem_mem hlt
    · rw [show y.lam[idx.1] = r by simp [hy_lam, heq], ← hc0]; exact List.getElem_mem hpos
  have hlen_y := lam_length_of_lt y hy_lt
  have hcy_len : c.length = n - y.i := by
    have := congrArg List.length hy_lam
    rw [hlen_y, List.length_append, List.length_singleton] at this; omega
  let l'₁ : Fin (n - y.i + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let l'₂ : Fin (n - y.i + 1) := ⟨n - y.i, Nat.lt_succ_self _⟩
  have hfirst_y : firstRepIndices (walkFun y hy_lt) = some (l'₁, l'₂) := by
    rw [firstRepIndices_eq_some_iff]
    refine ⟨Fin.mk_lt_mk.mpr (by omega), ?_, fun a b ha hab => ?_⟩
    · simp only [walkFun, l'₁, l'₂, hy_lam]
      rw [List.getElem_append_left hpos, hc0, List.getElem_append_right (by omega)]
      simp [hcy_len]
    · simp only [walkFun, hy_lam]
      have ha_pos : 0 < a.1 := ha; have hb_le : b.1 ≤ n - y.i := by omega
      have hab_val : a.1 < b.1 := hab
      rw [List.getElem_append_left (by omega)]
      rcases Nat.lt_or_eq_of_le hb_le with hb | hb
      · rw [List.getElem_append_left (by omega), ne_eq, hc_nodup.getElem_inj_iff]; omega
      · rw [List.getElem_append_right (by omega)]
        simp only [hb, hcy_len, Nat.sub_self, List.getElem_singleton]
        intro hmem_eq
        have hidx_eq : a.1 = 0 := (hc_nodup.getElem_inj_iff).mp (hmem_eq.trans hc0.symm)
        omega
  have hstep : straubingInvolution n r u y =
      adjoinRepCycle y hy_lt l'₁ l'₂ hfirst_y
        (disj_of_lastMemIndex_none y hy_lt hlast_y l'₁ l'₂) := by
    unfold straubingInvolution; rw [dite_eq_right hy_lt.ne]
    exact straubingStep_none_some y hy_lt rfl hlast_y rfl hfirst_y
  rw [hstep]
  have hc'_eq : repSubstring (walkFun y hy_lt) = c.rotate 1 := by
    have hc'_len : (repSubstring (walkFun y hy_lt)).length = c.length := by
      rw [repSubstring_length hfirst_y]; simp [l'₁, l'₂, hcy_len]
    refine List.ext_getElem (by rw [hc'_len, List.length_rotate]) fun t ht1 ht2 => ?_
    rw [repSubstring_getElem hfirst_y t ht1, List.getElem_rotate]
    simp only [walkFun, l'₁, zero_add, hy_lam]
    have ht_lt : t < c.length := by omega
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ht_lt) with ht1_lt | ht1_eq
    · have ht1_lt' : 1 + t < c.length := by omega
      rw [List.getElem_append_left ht1_lt']
      congr 1; rw [Nat.mod_eq_of_lt ht1_lt, Nat.add_comm]
    · rw [List.getElem_append_right (by omega)]
      simp only [show 1 + t - c.length = 0 by omega, List.getElem_singleton,
        show (t + 1) % c.length = 0 by rw [show t + 1 = c.length by omega, Nat.mod_self], hc0]
  refine WalkPermTriple.ext' ?_ ?_ ?_
  · simp only [adjoinRepCycle, hc'_eq, hy_S]; exact sdiff_union_rotate x.S c hc_sub 1
  · have hlam_x : x.lam = [] := by
      rcases x.lam_spec with ⟨_, _, hl⟩ | ⟨hlt, _⟩
      · exact hl
      · exact absurd hx hlt.ne
    rw [hlam_x]; unfold adjoinRepCycle; dsimp only
    have hcard_eq : (y.S ∪ (repSubstring (walkFun y hy_lt)).toFinset).card = n := by
      rw [hy_S, hc'_eq, sdiff_union_rotate x.S c hc_sub 1, x.card_eq, hx]
    exact dite_eq_left hcard_eq
  · rw [adjoinRepCycle_ofSubtype_sigma, hc'_eq, List.formPerm_rotate c hc_nodup 1,
      hy_sigma, mul_inv_cancel_left, hsigma0_def]

private lemma straubingInvolution_adjoinRepCycle {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n) (l₁ l₂ : Fin (n - x.i + 1))
    (hfirst : firstRepIndices (walkFun x hx) = some (l₁, l₂))
    (hdisj : ∀ t : Fin (n - x.i + 1), l₁ < t → t ≤ l₂ → walkFun x hx t ∉ x.S)
    (hbefore : ∀ idx : Fin x.lam.length, x.lam[idx.1] ∈ x.S → idx.1 < l₁.1) :
    straubingInvolution n r u (adjoinRepCycle x hx l₁ l₂ hfirst hdisj) = x := by
  set y := adjoinRepCycle x hx l₁ l₂ hfirst hdisj; set fx := walkFun x hx
  have hx_le : x.i ≤ n := hx.le
  obtain ⟨c, hc_def⟩ : ∃ c, repSubstring fx = c := ⟨_, rfl⟩
  have hc_nodup : c.Nodup := hc_def ▸ repSubstring_nodup fx
  have hc_len : c.length = l₂.1 - l₁.1 := hc_def ▸ repSubstring_length hfirst
  have hrep : IsFirstRepPair fx l₁ l₂ := firstRepIndices_eq_some_iff.mp hfirst
  have hlt : l₁.1 < l₂.1 := hrep.1
  have hc_ne : c ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  have hpos_c : 0 < c.length := List.length_pos_iff_ne_nil.mpr hc_ne
  have hS_disj : Disjoint x.S c.toFinset := hc_def ▸ repSubstring_disjoint x hx hfirst hdisj
  have hy_S : y.S = x.S ∪ c.toFinset := by rw [← hc_def]; rfl
  have hy_i : y.i = x.i + c.length := by
    rw [← y.card_eq, hy_S, Finset.card_union_of_disjoint hS_disj, x.card_eq,
      List.toFinset_card_of_nodup hc_nodup]
  have hy_sigma : Equiv.Perm.ofSubtype y.sigma = c.formPerm * Equiv.Perm.ofSubtype x.sigma := by
    rw [← hc_def]; exact adjoinRepCycle_ofSubtype_sigma x hx l₁ l₂ hfirst hdisj
  have hlen_x := lam_length_of_lt x hx
  have hc_sub_lt : c.length - 1 < c.length := Nat.sub_lt hpos_c Nat.one_pos
  have hc_get : ∀ s (hs : s < c.length), c[s] = x.lam[l₁.1 + 1 + s]'(by omega) := fun s hs => by
    have h1 : (repSubstring fx)[s]'(by rw [hc_def]; exact hs) = c[s] := by simp [hc_def]
    exact h1.symm.trans (repSubstring_getElem hfirst s (by rw [hc_def]; exact hs))
  have hc_last : c[c.length - 1]'hc_sub_lt = x.lam[l₂.1]'(by omega) := by
    rw [hc_get (c.length - 1) hc_sub_lt]; congr 1; omega
  have hfix_c : ∀ w ∈ c, Equiv.Perm.ofSubtype x.sigma w = w := fun w hw =>
    Equiv.Perm.ofSubtype_apply_of_not_mem x.sigma
      (Finset.disjoint_right.mp hS_disj (List.mem_toFinset.mpr hw))
  by_cases hy_eq : y.i = n
  · have hstep : straubingInvolution n r u y = extractRootCycle y hy_eq := by
      unfold straubingInvolution; exact dite_eq_left hy_eq
    rw [hstep]
    have hl0 : l₁.1 = 0 ∧ l₂.1 = n - x.i := by omega
    have hr_eq : r = c[c.length - 1]'hc_sub_lt := by
      have h12 : fx l₁ = fx l₂ := hrep.2.1; simp only [fx, walkFun] at h12
      rw [hc_last, ← h12]; have hl₁_0 : l₁.1 = 0 := hl0.1
      simpa [hl₁_0] using (lam_head_of_lt x hx).symm
    have horb : orbitList (c.formPerm * Equiv.Perm.ofSubtype x.sigma) r =
        orbitList (c.formPerm * Equiv.Perm.ofSubtype x.sigma) (c[c.length - 1]'hc_sub_lt) := by
      congr 1
    have hc'_eq : orbitList (Equiv.Perm.ofSubtype y.sigma) r = c.rotate (c.length - 1) := by
      rw [hy_sigma, horb]
      exact orbitList_formPerm_mul c hc_nodup (Equiv.Perm.ofSubtype x.sigma) hfix_c
        (c.length - 1) hc_sub_lt
    refine WalkPermTriple.ext' ?_ ?_ ?_
    · simp only [extractRootCycle]
      rw [hc'_eq, hy_S]; exact union_sdiff_rotate x.S c hS_disj (c.length - 1)
    · simp only [extractRootCycle, hc'_eq]
      refine List.ext_getElem (by simp [hlen_x]; omega) fun t ht1 ht2 => ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using ht1)) with ht_lt | _
      · rw [List.getElem_append_left (by simpa using ht_lt), List.getElem_rotate]
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · simp only [zero_add, Nat.mod_eq_of_lt hc_sub_lt, ← hr_eq]
          exact (lam_head_of_lt x hx).symm
        · simp only [show (t + (c.length - 1)) % c.length = t - 1 by
            rw [show t + (c.length - 1) = c.length + (t - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)], hc_get (t - 1) (by omega)]
          congr 1; omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [show t - (c.rotate (c.length - 1)).length = 0 by simp; omega,
          List.getElem_singleton, hr_eq, hc_last]
        congr 1; omega
    · rw [extractRootCycle_ofSubtype_sigma, hc'_eq,
        List.formPerm_rotate c hc_nodup (c.length - 1), hy_sigma, inv_mul_cancel_left]
  · have hy_lt : y.i < n :=
      lt_of_le_of_ne (by rw [← y.card_eq]; simpa using y.S.card_le_univ) hy_eq
    have hy_le : y.i ≤ n := hy_lt.le
    have hy_lam : y.lam = x.lam.take (l₁.1 + 1) ++ x.lam.drop (l₂.1 + 1) := by
      simp only [y, adjoinRepCycle]; exact dite_eq_right hy_eq
    have hlen_y := lam_length_of_lt y hy_lt
    let h' : Fin y.lam.length := ⟨l₁.1, by omega⟩
    have hh'_val : h'.1 = l₁.1 := rfl
    have hy_h' : y.lam[h'.1] = c[c.length - 1]'hc_sub_lt := by
      simp only [hh'_val, hy_lam]
      rw [take_append_drop_getElem_le x.lam hlt (by omega) l₁.1 (le_refl _), hc_last]
      exact hrep.2.1
    have hlast_y : lastMemIndex y.lam y.S = some h' := by
      rw [lastMemIndex_eq_some_iff]; refine ⟨?_, fun idx hidx => ?_⟩
      · rw [hy_h', hy_S]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hc_sub_lt))
      · have hidx_lt : idx.1 < n - y.i + 1 := hlen_y ▸ idx.2
        have hidx_gt : l₁.1 < idx.1 := hidx
        have hsum_lt : idx.1 + (l₂.1 - l₁.1) < x.lam.length := by omega
        have hy_idx : y.lam[idx.1] = x.lam[idx.1 + (l₂.1 - l₁.1)]'hsum_lt := by
          simp only [hy_lam]
          exact take_append_drop_getElem_gt x.lam hlt (by omega) idx.1 hidx_gt
            (by simpa [hy_lam] using idx.2)
        rw [hy_idx, hy_S, Finset.mem_union, List.mem_toFinset]; push Not
        refine ⟨fun hmem => absurd
            (by simpa using hbefore ⟨idx.1 + (l₂.1 - l₁.1), hsum_lt⟩ hmem) (by omega),
          fun hmem => ?_⟩
        obtain ⟨s, hs, heq_s⟩ := List.mem_iff_getElem.mp hmem; rw [hc_get s hs] at heq_s
        exact hrep.2.2 ⟨l₁.1 + 1 + s, by omega⟩ ⟨idx.1 + (l₂.1 - l₁.1), by omega⟩
          (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) heq_s
    have hh' : y.lam[h'.1] ∈ y.S := ((lastMemIndex_eq_some_iff y.lam y.S h').mp hlast_y).1
    have hnot_lt_y : ∀ l'₁ l'₂, firstRepIndices (walkFun y hy_lt) = some (l'₁, l'₂) →
        ¬ (h'.1 < l'₁.1) := by
      intro l'₁ l'₂ hfirst' hlt'; have hrep' := firstRepIndices_eq_some_iff.mp hfirst'
      have hl'12 : l'₁.1 < l'₂.1 := hrep'.1
      have hl'1_gt : l₁.1 < l'₁.1 := hh'_val ▸ hlt'
      have hl'1_lt : l'₁.1 < n - y.i + 1 := l'₁.2; have hl'2_lt : l'₂.1 < n - y.i + 1 := l'₂.2
      have h1_lt : l'₁.1 + (l₂.1 - l₁.1) < n - x.i + 1 := by omega
      have h2_lt : l'₂.1 + (l₂.1 - l₁.1) < n - x.i + 1 := by omega
      have hy_1 : walkFun y hy_lt l'₁ = fx ⟨l'₁.1 + (l₂.1 - l₁.1), h1_lt⟩ := by
        simp only [fx, walkFun, hy_lam]
        exact take_append_drop_getElem_gt x.lam hlt (by omega) l'₁.1 hl'1_gt
          (by rw [← hy_lam, hlen_y]; exact l'₁.2)
      have hy_2 : walkFun y hy_lt l'₂ = fx ⟨l'₂.1 + (l₂.1 - l₁.1), h2_lt⟩ := by
        simp only [fx, walkFun, hy_lam]
        exact take_append_drop_getElem_gt x.lam hlt (by omega) l'₂.1 (by omega)
          (by rw [← hy_lam, hlen_y]; exact l'₂.2)
      exact hrep.2.2 ⟨l'₁.1 + (l₂.1 - l₁.1), h1_lt⟩ ⟨l'₂.1 + (l₂.1 - l₁.1), h2_lt⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
        (hy_1.symm.trans (hrep'.2.1.trans hy_2))
    rcases straubingInvolution_cases y with
      ⟨hy_eq', _⟩ | ⟨hy_lt', l'₁, l'₂, hfirst', _, _, hbefore'⟩ |
        ⟨hy_lt', h₂, hh₂, hlast_y', _, heq_splice⟩
    · exact absurd hy_eq' hy_eq
    · exact absurd (hbefore' h' hh') (hnot_lt_y l'₁ l'₂ hfirst')
    · obtain rfl : h₂ = h' := Option.some.inj (hlast_y'.symm.trans hlast_y)
      rw [heq_splice]
      have hc'_eq :
          orbitList (Equiv.Perm.ofSubtype y.sigma) y.lam[h'.1] = c.rotate (c.length - 1) := by
        rw [hy_sigma, hy_h']
        exact orbitList_formPerm_mul c hc_nodup (Equiv.Perm.ofSubtype x.sigma) hfix_c
          (c.length - 1) hc_sub_lt
      have hc'1_eq : (orbitList (Equiv.Perm.ofSubtype y.sigma) y.lam[h'.1]).rotate 1 = c := by
        rw [hc'_eq, List.rotate_rotate, show c.length - 1 + 1 = c.length by omega,
          List.rotate_length]
      refine WalkPermTriple.ext' ?_ ?_ ?_
      · simp only [spliceCycleAt]
        change y.S \ (orbitList (Equiv.Perm.ofSubtype y.sigma) y.lam[h'.1]).toFinset = x.S
        rw [hc'_eq, hy_S]; exact union_sdiff_rotate x.S c hS_disj (c.length - 1)
      · simp only [spliceCycleAt]
        change y.lam.take (h'.1 + 1) ++
          (orbitList (Equiv.Perm.ofSubtype y.sigma) y.lam[h'.1]).rotate 1 ++
          y.lam.drop (h'.1 + 1) = x.lam
        rw [hc'1_eq]
        have hpre_len : (x.lam.take (l₁.1 + 1)).length = l₁.1 + 1 :=
          List.length_take_of_le (by omega)
        have htake_y : y.lam.take (h'.1 + 1) = x.lam.take (l₁.1 + 1) := by
          simp only [hh'_val, hy_lam]
          rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
        have hdrop_y : y.lam.drop (h'.1 + 1) = x.lam.drop (l₂.1 + 1) := by
          simp only [hh'_val, hy_lam]
          rw [List.drop_append, List.drop_eq_nil_of_le hpre_len.le, List.nil_append,
            hpre_len, Nat.sub_self, List.drop_zero]
        rw [htake_y, hdrop_y, ← hc_def]; exact lam_decomp_rep x hx hfirst
      · rw [spliceCycleAt_ofSubtype_sigma, hc'_eq,
          List.formPerm_rotate c hc_nodup (c.length - 1), hy_sigma, inv_mul_cancel_left]

private lemma straubingInvolution_spliceCycleAt {n : ℕ} {r u : Fin n}
    (x : WalkPermTriple n r u) (hx : x.i < n)
    (h : Fin x.lam.length) (hh : x.lam[h.1] ∈ x.S)
    (hlast : lastMemIndex x.lam x.S = some h)
    (hnot_lt : ∀ l₁ l₂, firstRepIndices (walkFun x hx) = some (l₁, l₂) → l₁.1 ≤ h.1) :
    straubingInvolution n r u (spliceCycleAt x hx h hh) = x := by
  set y := spliceCycleAt x hx h hh; have hx_le : x.i ≤ n := hx.le
  obtain ⟨sigma0, hsigma0_def⟩ : ∃ σ, Equiv.Perm.ofSubtype x.sigma = σ := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c, orbitList sigma0 x.lam[h.1] = c := ⟨_, rfl⟩
  set c₁ := c.rotate 1
  have hc_ne : c ≠ [] := hc_def ▸ orbitList_ne_nil sigma0 x.lam[h.1]
  have hc_nodup : c.Nodup := hc_def ▸ orbitList_nodup sigma0 x.lam[h.1]
  have hc₁_nodup : c₁.Nodup := List.nodup_rotate.mpr hc_nodup
  have hpos : 0 < c.length := List.length_pos_iff_ne_nil.mpr hc_ne
  have hc0 : c[0]'hpos = x.lam[h.1] := by
    have h1 : (orbitList sigma0 x.lam[h.1])[0]'(by rw [hc_def]; exact hpos) = c[0]'hpos := by
      simp [hc_def]
    exact h1.symm.trans (orbitList_getElem_zero sigma0 _)
  have hc_sub : c.toFinset ⊆ x.S := by
    rw [← hc_def, ← hsigma0_def]; exact orbitList_toFinset_subset x.S x.sigma hh
  have hy_S : y.S = x.S \ c.toFinset := by simp [y, spliceCycleAt, hsigma0_def, hc_def]
  have hy_lam : y.lam = x.lam.take (h.1 + 1) ++ c₁ ++ x.lam.drop (h.1 + 1) := by
    simp [y, spliceCycleAt, c₁, hsigma0_def, hc_def]
  have hy_sigma : Equiv.Perm.ofSubtype y.sigma = c.formPerm⁻¹ * sigma0 := by
    rw [← hc_def, ← hsigma0_def]; exact spliceCycleAt_ofSubtype_sigma x hx h hh
  have hy_lt : y.i < n := lt_trans (spliceCycleAt_i_lt x hx h hh) hx
  have hy_le : y.i ≤ n := hy_lt.le
  have hlen_x := lam_length_of_lt x hx; have hlen_y := lam_length_of_lt y hy_lt
  have hcard_y : y.i = x.i - c.length := by
    simp only [y, spliceCycleAt, hsigma0_def, hc_def]
    rw [Finset.card_sdiff_of_subset hc_sub, x.card_eq, List.toFinset_card_of_nodup hc_nodup]
  have hc_le : c.length ≤ x.i := by
    rw [← List.toFinset_card_of_nodup hc_nodup, ← x.card_eq]; exact Finset.card_le_card hc_sub
  have hc₁_len : c₁.length = c.length := List.length_rotate c 1
  have hh_lt : h.1 < x.lam.length := h.2
  let l'₁ : Fin (n - y.i + 1) := ⟨h.1, by omega⟩
  let l'₂ : Fin (n - y.i + 1) := ⟨h.1 + c.length, by omega⟩
  have hl'1_val : l'₁.1 = h.1 := rfl
  have hfirst_y : firstRepIndices (walkFun y hy_lt) = some (l'₁, l'₂) := by
    rw [firstRepIndices_eq_some_iff]
    refine ⟨Fin.mk_lt_mk.mpr (by omega), ?_, fun a b ha hab => ?_⟩
    · simp only [walkFun, l'₁, l'₂, hy_lam]
      rw [insert_list_getElem_le x.lam c₁ h.2 h.1 (le_refl _),
        insert_list_getElem_mid x.lam c₁ h.2 (h.1 + c.length) (by omega) (by rw [hc₁_len])]
      simp only [c₁, List.getElem_rotate]
      have hidx0 : (h.1 + c.length - (h.1 + 1) + 1) % c.length = 0 := by
        rw [show h.1 + c.length - (h.1 + 1) + 1 = c.length by omega, Nat.mod_self]
      have hce :
          c[(h.1 + c.length - (h.1 + 1) + 1) % c.length]'(Nat.mod_lt _ hpos) = c[0]'hpos := by
        simp only [hidx0]
      exact hc0.symm.trans hce.symm
    · simp only [walkFun, hy_lam]
      have ha_gt : h.1 < a.1 := ha; have hab_val : a.1 < b.1 := hab
      have ha_le : a.1 ≤ n - y.i := by omega
      have hb_le : b.1 ≤ n - y.i := by omega
      by_cases hb_mid : b.1 ≤ h.1 + c.length
      · rw [insert_list_getElem_mid x.lam c₁ h.2 a.1 ha_gt (by rw [hc₁_len]; omega),
          insert_list_getElem_mid x.lam c₁ h.2 b.1 (by omega) (by rw [hc₁_len]; exact hb_mid),
          ne_eq, hc₁_nodup.getElem_inj_iff]; omega
      · rw [insert_list_getElem_gt x.lam c₁ h.2 b.1 (by rw [hc₁_len]; omega)
          (by rw [← hy_lam, hlen_y]; exact b.2)]
        by_cases ha_mid : a.1 ≤ h.1 + c.length
        · rw [insert_list_getElem_mid x.lam c₁ h.2 a.1 ha_gt (by rw [hc₁_len]; exact ha_mid)]
          intro heq
          have hb_sub : b.1 - c.length < x.lam.length := by omega
          have hb_c₁ : b.1 - c₁.length < x.lam.length := by rw [hc₁_len]; exact hb_sub
          have hb_idx_eq :
              x.lam[b.1 - c.length]'hb_sub = x.lam[b.1 - c₁.length]'hb_c₁ := by
            congr 1; rw [hc₁_len]
          have hb_in_S : x.lam[b.1 - c.length]'hb_sub ∈ x.S := by
            rw [hb_idx_eq, heq.symm]
            refine hc_sub (List.mem_toFinset.mpr ?_); rw [← List.mem_rotate]
            exact List.getElem_mem _
          exact ((lastMemIndex_eq_some_iff x.lam x.S h).mp hlast).2
            ⟨b.1 - c.length, hb_sub⟩ (Fin.mk_lt_mk.mpr (by omega)) hb_in_S
        · rw [insert_list_getElem_gt x.lam c₁ h.2 a.1 (by rw [hc₁_len]; omega)
            (by rw [← hy_lam, hlen_y]; exact a.2)]
          have ha_lt_x : a.1 - c.length < n - x.i + 1 := by omega
          have hb_lt_x : b.1 - c.length < n - x.i + 1 := by omega
          have ha_c₁ : a.1 - c₁.length < x.lam.length := by rw [hc₁_len]; omega
          have hb_c₁ : b.1 - c₁.length < x.lam.length := by rw [hc₁_len]; omega
          have ha_eq :
              x.lam[a.1 - c₁.length]'ha_c₁ = walkFun x hx ⟨a.1 - c.length, ha_lt_x⟩ := by
            simp only [walkFun]; congr 1; rw [hc₁_len]
          have hb_eq :
              x.lam[b.1 - c₁.length]'hb_c₁ = walkFun x hx ⟨b.1 - c.length, hb_lt_x⟩ := by
            simp only [walkFun]; congr 1; rw [hc₁_len]
          rw [ha_eq, hb_eq]
          cases hfirst_x : firstRepIndices (walkFun x hx) with
          | none =>
            intro heq
            exact absurd (Fin.mk.inj (firstRepIndices_eq_none_iff.mp hfirst_x heq)) (by omega)
          | some p =>
            rcases p with ⟨l₁, l₂⟩; have hle_h := hnot_lt l₁ l₂ hfirst_x
            exact (firstRepIndices_eq_some_iff.mp hfirst_x).2.2
              ⟨a.1 - c.length, ha_lt_x⟩ ⟨b.1 - c.length, hb_lt_x⟩
              (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
  have hbefore_y : ∀ idx : Fin y.lam.length, y.lam[idx.1] ∈ y.S → idx.1 < h.1 := by
    intro idx hmem; by_contra hge; push Not at hge
    have hidx_le : idx.1 ≤ n - y.i := by have := idx.2; omega
    rw [hy_S, Finset.mem_sdiff, List.mem_toFinset] at hmem
    by_cases hmid : idx.1 ≤ h.1 + c.length
    · rcases eq_or_lt_of_le hge with heq_h | hgt_h
      · have h0 : y.lam[idx.1] = x.lam[h.1] := by
          simp only [hy_lam]
          exact (insert_list_getElem_le x.lam c₁ h.2 idx.1 (by omega)).trans (by congr 1; omega)
        apply hmem.2; rw [h0, ← hc0]; exact List.getElem_mem hpos
      · have hmid_get :
            y.lam[idx.1] = c₁[idx.1 - (h.1 + 1)]'(by rw [hc₁_len]; omega) := by
          simp only [hy_lam]
          exact insert_list_getElem_mid x.lam c₁ h.2 idx.1 hgt_h (by rw [hc₁_len]; exact hmid)
        apply hmem.2; rw [hmid_get, ← List.mem_rotate]; exact List.getElem_mem _
    · have hidx_sub : idx.1 - c.length < x.lam.length := by omega
      have hgt_get : y.lam[idx.1] = x.lam[idx.1 - c.length]'hidx_sub := by
        simp only [hy_lam]
        have hlt_ins : idx.1 < (x.lam.take (h.1 + 1) ++ c₁ ++ x.lam.drop (h.1 + 1)).length := by
          rw [← hy_lam]; exact idx.2
        exact (insert_list_getElem_gt x.lam c₁ h.2 idx.1 (by rw [hc₁_len]; omega) hlt_ins).trans
          (by congr 1; rw [hc₁_len])
      exact ((lastMemIndex_eq_some_iff x.lam x.S h).mp hlast).2
        ⟨idx.1 - c.length, hidx_sub⟩ (Fin.mk_lt_mk.mpr (by omega)) (hgt_get ▸ hmem.1)
  rcases straubingInvolution_cases y with
    ⟨hy_eq, _⟩ | ⟨hy_lt', m₁, m₂, hfirst_y', hdisj_y, heq_adjoin, _⟩ |
      ⟨hy_lt', h', hh', hlast_y, hnot_lt_y, _⟩
  · exact absurd hy_eq hy_lt.ne
  · have hfirst_eq : firstRepIndices (walkFun y hy_lt') = some (l'₁, l'₂) := hfirst_y
    rw [hfirst_eq] at hfirst_y'; obtain ⟨hm1, hm2⟩ := Prod.mk.inj (Option.some.inj hfirst_y')
    have hm1_val : m₁.1 = h.1 := (congrArg Fin.val hm1).symm
    have hm2_val : m₂.1 = h.1 + c.length := (congrArg Fin.val hm2).symm
    rw [heq_adjoin]
    have hc'_eq : repSubstring (walkFun y hy_lt') = c₁ := by
      refine List.ext_getElem (by rw [repSubstring_length hfirst_eq, hc₁_len]; omega)
        fun t ht1 ht2 => ?_
      rw [repSubstring_getElem hfirst_eq t ht1]
      simp only [walkFun, l'₁, hy_lam]
      have ht_lt : t < c.length := by rw [← hc₁_len]; exact ht2
      rw [insert_list_getElem_mid x.lam c₁ h.2 (h.1 + 1 + t) (by omega)
        (by rw [hc₁_len]; omega)]
      congr 1; omega
    refine WalkPermTriple.ext' ?_ ?_ ?_
    · simp only [adjoinRepCycle, hc'_eq, hy_S]; exact sdiff_union_rotate x.S c hc_sub 1
    · unfold adjoinRepCycle; dsimp only
      have hlt_x : (y.S ∪ (repSubstring (walkFun y hy_lt')).toFinset).card ≠ n := by
        rw [hy_S, hc'_eq, sdiff_union_rotate x.S c hc_sub 1, x.card_eq]; exact hx.ne
      rw [dite_eq_right hlt_x]
      have hpre_len : (x.lam.take (h.1 + 1)).length = h.1 + 1 := List.length_take_of_le (by omega)
      have hP_len : (x.lam.take (h.1 + 1) ++ c₁).length = h.1 + 1 + c.length := by
        rw [List.length_append, hpre_len, hc₁_len]
      have htake_y : y.lam.take (m₁.1 + 1) = x.lam.take (h.1 + 1) := by
        simp only [hm1_val, hy_lam, List.append_assoc]
        rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
      have hdrop_y : y.lam.drop (m₂.1 + 1) = x.lam.drop (h.1 + 1) := by
        simp only [hm2_val, hy_lam]
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show h.1 + c.length + 1 - (x.lam.take (h.1 + 1) ++ c₁).length = 0 by omega,
          List.drop_zero]
      rw [htake_y, hdrop_y, List.take_append_drop]
    · rw [adjoinRepCycle_ofSubtype_sigma, hc'_eq, List.formPerm_rotate c hc_nodup 1,
        hy_sigma, mul_inv_cancel_left, hsigma0_def]
  · have hlt' : h'.1 < h.1 := hbefore_y h' hh'
    have hle' : l'₁.1 ≤ h'.1 := hnot_lt_y l'₁ l'₂ hfirst_y
    rw [hl'1_val] at hle'; omega

/-- `straubingInvolution` is an involution (`straubingInvolution (straubingInvolution x) = x`). -/
theorem straubingInvolution_involutive (n : ℕ) (r u : Fin n) :
    Function.Involutive (straubingInvolution n r u) := by
  intro x
  rcases straubingInvolution_cases x with
    ⟨hx, heq⟩ | ⟨hx, l₁, l₂, hfirst, hdisj, heq, hbefore⟩ |
      ⟨hx, h, hh, hlast, hnot_lt, heq⟩
  · rw [heq]; exact straubingInvolution_extractRootCycle x hx
  · rw [heq]; exact straubingInvolution_adjoinRepCycle x hx l₁ l₂ hfirst hdisj hbefore
  · rw [heq]; exact straubingInvolution_spliceCycleAt x hx h hh hlast hnot_lt

end Involution

/-! ### Combinatorial Cayley–Hamilton identities -/

section CayleyHamilton

/-- Total signed walk-permutation weight vanishes for every start-end vertex pair `(r, u)`. -/
theorem sum_tripleSign_mul_tripleWeight_eq_zero {K : Type*} [CommRing K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (r u : Fin n) :
    (∑ x : WalkPermTriple n r u, (tripleSign x : K) * tripleWeight A x) = 0 := by
  refine Finset.sum_involution (fun x _ => straubingInvolution n r u x) ?_ ?_ ?_ ?_
  · intro x _; rw [straubingInvolution_sign, straubingInvolution_weight]; simp [Units.val_neg]
  · intro x _ _; exact straubingInvolution_ne n r u x
  · intro x _; exact Finset.mem_univ _
  · intro x _; exact straubingInvolution_involutive n r u x

private def walkFunSuccEquiv {n m : ℕ} (r u : Fin n) :
    { f : Fin (m + 2) → Fin n // f 0 = r ∧ f ⟨m + 1, Nat.lt_succ_self _⟩ = u } ≃
      Σ v : Fin n,
        { g : Fin (m + 1) → Fin n // g 0 = v ∧ g ⟨m, Nat.lt_succ_self _⟩ = u } where
  toFun f := ⟨f.1 1, ⟨f.1 ∘ Fin.succ, rfl, f.2.2⟩⟩
  invFun p := ⟨Fin.cons r p.2.1, rfl, p.2.2.2⟩
  left_inv f := Subtype.ext (funext fun i => by cases i using Fin.cases <;> simp [f.2.1])
  right_inv
    | ⟨_, g, rfl, hgu⟩ =>
      Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => by
        cases i using Fin.cases <;> rfl)))

private lemma sum_walkWeight_ofFn {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (m : ℕ) (r u : Fin n) :
    (∑ f : { f : Fin (m + 2) → Fin n // f 0 = r ∧ f ⟨m + 1, Nat.lt_succ_self _⟩ = u },
        walkWeight A (List.ofFn f.1)) =
      (A ^ (m + 1)) r u := by
  induction m generalizing r with
  | zero =>
    let e : { f : Fin 2 → Fin n // f 0 = r ∧ f ⟨1, Nat.lt_succ_self _⟩ = u } ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨![r, u], rfl, rfl⟩,
        left_inv := fun f => Subtype.ext (funext fun i => by
          fin_cases i
          · exact f.2.1.symm
          · exact f.2.2.symm),
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun _ => A r u) (fun f => ?_)]
    · simp
    · have hf : List.ofFn f.1 = [r, u] := by
        simp only [List.ofFn_succ, List.ofFn_zero]; rw [f.2.1]; congr 2; exact f.2.2
      rw [hf, walkWeight_cons_cons, walkWeight_singleton, mul_one]
  | succ m ih =>
    rw [Fintype.sum_equiv (walkFunSuccEquiv r u) _
      (fun p => A r p.1 * walkWeight A (List.ofFn p.2.1)) (fun f => ?_)]
    · rw [Fintype.sum_sigma]
      simp_rw [← Finset.mul_sum, ih]
      rw [← Matrix.mul_apply (M := A) (N := A ^ (m + 1)), ← pow_succ']
    · dsimp only [walkFunSuccEquiv]
      have hf1 : List.ofFn f.1 = r :: List.ofFn (f.1 ∘ Fin.succ) := by
        rw [List.ofFn_succ, f.2.1]; rfl
      have hf2 : List.ofFn (f.1 ∘ Fin.succ) =
          f.1 1 :: List.ofFn ((f.1 ∘ Fin.succ) ∘ Fin.succ) := by rw [List.ofFn_succ]; rfl
      rw [hf1, hf2, walkWeight_cons_cons, ← hf2]; rfl

private lemma sum_perm_sign_mul_prod_eq_principalMinor {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n)) :
    (∑ sigma : Equiv.Perm S, (Equiv.Perm.sign sigma : K) * (∏ s : S, A s.1 (sigma s).1)) =
      A.principalMinor S := by
  rw [Matrix.principalMinor_def, Matrix.det_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm S)) _ _ fun sigma => ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
  congr 1; exact Fintype.prod_equiv sigma _ _ fun s => by simp

private lemma units_neg_one_pow_cast {K : Type*} [Ring K] (m : ℕ) :
    (((-1 : ℤˣ) ^ m : ℤˣ) : K) = (-1 : K) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Units.val_mul, Int.cast_mul, ih, pow_succ]; simp

private lemma sum_walkPermTriple_eq {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (r u : Fin n) :
    (∑ x : WalkPermTriple n r u, (tripleSign x : K) * tripleWeight A x) =
      ∑ i ∈ Finset.range (n + 1), charpolyRevCoeff A i * (A ^ (n - i)) r u := by
  have htriple :
      (∑ x : WalkPermTriple n r u, (tripleSign x : K) * tripleWeight A x) =
        ∑ S : Finset (Fin n),
          (-1 : K) ^ S.card * A.principalMinor S * (A ^ (n - S.card)) r u := by
    refine (Fintype.sum_equiv (tripleEquivSigma n r u) _
      (fun y => (-1 : K) ^ y.1.card * (Equiv.Perm.sign y.2.1 : K) *
        (∏ s : y.1, A s.1 (y.2.1 s).1) *
        Sum.elim (fun _ => (1 : K)) (fun f => walkWeight A (List.ofFn f.1)) y.2.2)
      (fun x => ?_)).trans ?_
    · rcases x with ⟨i, S, hcard, sigma, lam, hspec⟩; subst hcard
      change (((-1 : ℤˣ) ^ S.card * Equiv.Perm.sign sigma : ℤˣ) : K) *
          ((∏ s : S, A s.1 (sigma s).1) * walkWeight A lam) = _
      rw [Units.val_mul, Int.cast_mul, units_neg_one_pow_cast]
      rcases hspec with ⟨hcard, hru, rfl⟩ | ⟨hlt, hlen, hh, hl⟩
      · rw [tripleEquivSigma_apply_inl S hcard sigma hru]; simp [walkWeight_nil]
      · rw [tripleEquivSigma_apply_inr S hlt sigma lam hlen hh hl]
        dsimp only [Sum.elim_inr]
        rw [show (List.ofFn fun t : Fin (n - S.card + 1) => lam[t.1]'(by omega)) = lam from
          List.ext_getElem (by simp [hlen]) fun t ht1 ht2 => by simp only [List.getElem_ofFn]]
        ring
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Fintype.sum_prod_type]
      have hsum_sigma :
          (∑ x_1 : Equiv.Perm S,
              ∑ x_2 : ({ _u : Unit // S.card = n ∧ r = u } ⊕
                { f : Fin (n - S.card + 1) → Fin n //
                  S.card < n ∧ f 0 = r ∧ f ⟨n - S.card, Nat.lt_succ_self _⟩ = u }),
                (-1 : K) ^ S.card * (Equiv.Perm.sign x_1 : K) *
                  (∏ s : S, A s.1 (x_1 s).1) *
                  Sum.elim (fun _ => (1 : K))
                    (fun f => walkWeight A (List.ofFn f.1)) x_2) =
            ((-1 : K) ^ S.card * ∑ sigma : Equiv.Perm S,
              (Equiv.Perm.sign sigma : K) * (∏ s : S, A s.1 (sigma s).1)) *
            ((∑ _u : { _u : Unit // S.card = n ∧ r = u }, (1 : K)) +
             (∑ f : { f : Fin (n - S.card + 1) → Fin n //
                S.card < n ∧ f 0 = r ∧ f ⟨n - S.card, Nat.lt_succ_self _⟩ = u },
              walkWeight A (List.ofFn f.1))) := by
        simp_rw [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun sigma _ => ?_
        have h1 : (∑ _u : { _u : Unit // S.card = n ∧ r = u },
            (-1 : K) ^ S.card * (Equiv.Perm.sign sigma : K) * (∏ s : S, A s.1 (sigma s).1) *
              (1 : K)) =
            ((-1 : K) ^ S.card * (Equiv.Perm.sign sigma : K) * (∏ s : S, A s.1 (sigma s).1)) *
              ∑ _u : { _u : Unit // S.card = n ∧ r = u }, (1 : K) := by
          rw [Finset.mul_sum]
        have h2 : (∑ f : { f : Fin (n - S.card + 1) → Fin n //
              S.card < n ∧ f 0 = r ∧ f ⟨n - S.card, Nat.lt_succ_self _⟩ = u },
            (-1 : K) ^ S.card * (Equiv.Perm.sign sigma : K) * (∏ s : S, A s.1 (sigma s).1) *
              walkWeight A (List.ofFn f.1)) =
            ((-1 : K) ^ S.card * (Equiv.Perm.sign sigma : K) * (∏ s : S, A s.1 (sigma s).1)) *
              ∑ f : { f : Fin (n - S.card + 1) → Fin n //
                S.card < n ∧ f 0 = r ∧ f ⟨n - S.card, Nat.lt_succ_self _⟩ = u },
              walkWeight A (List.ofFn f.1) := by
          rw [Finset.mul_sum]
        rw [h1, h2, ← mul_add, mul_assoc ((-1 : K) ^ S.card)]
      rw [hsum_sigma, sum_perm_sign_mul_prod_eq_principalMinor A S]
      congr 1
      by_cases hcard : S.card = n
      · have hrhs0 : (∑ f : { f : Fin (n - S.card + 1) → Fin n //
            S.card < n ∧ f 0 = r ∧ f ⟨n - S.card, Nat.lt_succ_self _⟩ = u },
            walkWeight A (List.ofFn f.1)) = 0 :=
          Fintype.sum_eq_zero _ fun f => False.elim (f.2.1.ne hcard)
        rw [hrhs0, add_zero, show n - S.card = 0 by omega, pow_zero, Matrix.one_apply]
        by_cases hru : r = u
        · simp [hcard, hru]
        · rw [Fintype.sum_eq_zero _ fun p => False.elim (hru p.2.2)]; simp [hru]
      · have hlt : S.card < n := lt_of_le_of_ne (by simpa using S.card_le_univ) hcard
        rw [Fintype.sum_eq_zero _ fun p => False.elim (hcard p.2.1), zero_add]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - S.card ≠ 0)
        have hm' : n - S.card = m + 1 := hm
        let e : { f : Fin (n - S.card + 1) → Fin n //
            S.card < n ∧ f 0 = r ∧ f ⟨n - S.card, Nat.lt_succ_self _⟩ = u } ≃
            { f : Fin (m + 2) → Fin n // f 0 = r ∧ f ⟨m + 1, Nat.lt_succ_self _⟩ = u } :=
          { toFun := fun f => ⟨fun t => f.1 ⟨t.1, by omega⟩, by simpa using f.2.2.1,
              (congrArg f.1 (Fin.ext hm'.symm)).trans f.2.2.2⟩
            invFun := fun f => ⟨fun t => f.1 ⟨t.1, by omega⟩, hlt, by simpa using f.2.1,
              (congrArg f.1 (Fin.ext hm')).trans f.2.2⟩
            left_inv := fun f => Subtype.ext (funext fun t => Fin.ext rfl)
            right_inv := fun f => Subtype.ext (funext fun t => Fin.ext rfl) }
        rw [Fintype.sum_equiv e _ (fun f => walkWeight A (List.ofFn f.1)) (fun f => congrArg
          (walkWeight A) (List.ext_getElem (by simp [hm']) fun _ _ _ => by
            simp only [List.getElem_ofFn]; rfl))]
        rw [sum_walkWeight_ofFn A m r u, ← hm']
  rw [htriple]
  have hfib :
      (∑ S : Finset (Fin n), (-1 : K) ^ S.card * A.principalMinor S * (A ^ (n - S.card)) r u) =
        ∑ i ∈ Finset.range (n + 1),
          ∑ S ∈ Finset.univ.powersetCard i,
            (-1 : K) ^ S.card * A.principalMinor S * (A ^ (n - S.card)) r u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
    refine Finset.sum_congr rfl fun i _ => ?_; congr 1; ext S; simp
  rw [hfib]; refine Finset.sum_congr rfl fun i _ => ?_
  have hcongr :
      (∑ S ∈ Finset.univ.powersetCard i,
          (-1 : K) ^ S.card * A.principalMinor S * (A ^ (n - S.card)) r u) =
        (-1 : K) ^ i * (∑ S ∈ Finset.univ.powersetCard i, A.principalMinor S) *
          (A ^ (n - i)) r u := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_; rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hcongr, charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum]; rfl

/-- Diagonal Cayley–Hamilton identity (``): for every `r : Fin n`,
`∑ i ∈ Finset.range (n + 1), charpolyRevCoeff A i * (A ^ (n - i)) r r = 0`. -/
theorem cayleyHamilton_diag {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (r : Fin n) :
    (∑ i ∈ Finset.range (n + 1), charpolyRevCoeff A i * (A ^ (n - i)) r r) = 0 := by
  rw [← sum_walkPermTriple_eq A r r]; exact sum_tripleSign_mul_tripleWeight_eq_zero A r r

/-- Off-diagonal Cayley–Hamilton identity (``): for distinct `r u : Fin n`,
`∑ i ∈ Finset.range n, charpolyRevCoeff A i * (A ^ (n - i)) r u = 0`. -/
theorem cayleyHamilton_offDiag {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {r u : Fin n} (hru : r ≠ u) :
    (∑ i ∈ Finset.range n, charpolyRevCoeff A i * (A ^ (n - i)) r u) = 0 := by
  have h := (sum_walkPermTriple_eq A r u).symm.trans (sum_tripleSign_mul_tripleWeight_eq_zero A r u)
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.one_apply_ne hru, mul_zero,
    add_zero] at h
  exact h

end CayleyHamilton

end Papers.arxiv_2111_03771

end
