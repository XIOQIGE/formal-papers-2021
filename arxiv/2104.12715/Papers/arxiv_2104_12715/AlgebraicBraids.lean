module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold, Christian Kondor,
   "Topological invariants of sorting networks", arXiv:2104.12715,
   https://arxiv.org/abs/2104.12715, DOI: https://doi.org/10.2140/involve.2022.15.39. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12715.TripleTrackingWord
public import Papers.arxiv_2104_12715.CommutationWords

/-!
# Algebraic Sorting Braids (`arXiv:2104.12715`, Section 5.1)

This module formalizes Section 5.1 of Arnold and Kondor
(*Topological invariants of sorting networks*, `arXiv:2104.12715`):

1. `asbPureBraid`: the pure braid lift `A(S, σ) : pureSubgroup n` of an algebraic sorting braid.
2. **Lemma 3 (`isUnlinked_asbPureBraid`)**: every algebraic sorting braid `A(S, σ)` is pairwise
   unlinked (`IsUnlinked`).
3. `transitiveSignature`, `asbWord_transitiveSignature_eq_one`, and `milnorThree_asbPureBraid`:
   the `n!` transitive signatures arising from `inversionSignVec p` give trivial algebraic sorting
   braids, and for every triple `i < j < k`, `μ_3(A(S, σ))(i, j, k) = -1` iff the signs on
   `(i, j), (i, k), (j, k)` alternate (`(+-+)` or `(-+-)`), and `0` otherwise.
4. **Theorem 4 (`asbWord_eq_one_iff_mem_range_transitiveSignature`,
   `card_trivial_asbWord_signatures`)**:
   out of all `2^N` signatures of `S`, there are **exactly `n!`** signatures providing a trivial
   algebraic sorting braid.
5. **Expected magnitude (`expected_abs_milnorThree_asb`)**: over all `2^N` signatures on `S`,
   `𝔼 |μ_3(A(S))| = (1 / 4) * Nat.choose n 3`.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section CrossingOrderAndMapRev

/-- In a sorting network `S`, at every crossing step `k`, the particle at `strand S[k]` is
strictly smaller than the particle at `strandSucc S[k]`. -/
theorem config_strand_lt_config_strandSucc {n : ℕ} {S : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (k : Fin S.length) :
    config S k.1 (strand S[k]) < config S k.1 (strandSucc S[k]) := by
  by_contra hnot
  have hne : config S k.1 (strand S[k]) ≠ config S k.1 (strandSucc S[k]) := by
    intro h
    have hval := congrArg Fin.val ((config S k.1).injective h)
    rw [val_strand, val_strandSucc] at hval
    omega
  have hgt : config S k.1 (strandSucc S[k]) < config S k.1 (strand S[k]) :=
    lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
  have hcard_full : (invPairs (config S S.length)⁻¹).card = S.length := by
    have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := by
      ext x; simp [Fin.revPerm]
    rw [config_def, List.take_length, hS.2, hrev_inv, hS.1, ← card_invPairs_revPerm]
  have hstep : ∀ (m : ℕ) (hm : m ≤ S.length),
      (invPairs (config S m)⁻¹).card ≤
        m - (if k.1 < m then 1 else 0) := by
    intro m hm
    induction m with
    | zero =>
      have hempty : invPairs (config S 0)⁻¹ = ∅ := by
        ext ⟨p, q⟩
        simp only [invPairs_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hpq
        exact not_lt_of_gt hpq
      rw [hempty, Finset.card_empty]
      omega
    | succ m ih =>
      have hm' : m < S.length := hm
      have hsub : invPairs (config S (m + 1))⁻¹ ⊆
          insert (crossingPair S ⟨m, hm'⟩) (invPairs (config S m)⁻¹) := by
        intro ⟨p, q⟩ hpq
        simp only [invPairs_def, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
        rcases hpq with ⟨hpq_lt, hinv⟩
        rw [Finset.mem_insert]
        have hcs : config S (m + 1) = config S m * transposition S[m] :=
          config_succ S ⟨m, hm'⟩
        rw [hcs, mul_inv_rev, transposition_inv, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply] at hinv
        set x := (config S m)⁻¹ p
        set y := (config S m)⁻¹ q
        have hxy_ne : x ≠ y := fun h ↦ absurd ((config S m).symm.injective h) (ne_of_lt hpq_lt)
        rcases lt_trichotomy x y with hxy | hxy | hyx
        · left
          obtain ⟨hx, hy⟩ := eq_strand_of_transposition_lt hxy hinv
          have hp : config S m (strand S[m]) = p := by rw [← hx]; simp [x]
          have hq : config S m (strandSucc S[m]) = q := by rw [← hy]; simp [y]
          symm
          rw [crossingPair_eq_iff S ⟨m, hm'⟩ hpq_lt]
          dsimp only
          rw [Fin.getElem_fin, hp, hq]
        · exact absurd hxy hxy_ne
        · right
          simp only [invPairs_def, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hpq_lt, hyx⟩
      by_cases hmk : m = k.1
      · subst hmk
        have hmem : crossingPair S k ∈ invPairs (config S k.1)⁻¹ := by
          have hcp : crossingPair S k =
              (config S k.1 (strandSucc S[k]), config S k.1 (strand S[k])) := by
            rw [crossingPair_def]
            dsimp only
            split_ifs with hlt
            · exact absurd hlt (not_lt_of_gt hgt)
            · rfl
          rw [hcp]
          simp only [invPairs_def, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hgt, ?_⟩
          have h1 : (config S k.1)⁻¹ (config S k.1 (strand S[k])) = strand S[k] :=
            (config S k.1).symm_apply_apply _
          have h2 : (config S k.1)⁻¹ (config S k.1 (strandSucc S[k])) = strandSucc S[k] :=
            (config S k.1).symm_apply_apply _
          rw [h1, h2, Fin.lt_def, val_strand, val_strandSucc]
          omega
        have hins : insert (crossingPair S k) (invPairs (config S k.1)⁻¹) =
            invPairs (config S k.1)⁻¹ := Finset.insert_eq_of_mem hmem
        rw [hins] at hsub
        have hle := Finset.card_le_card hsub
        have ih' := ih (Nat.le_of_lt hm')
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_zero] at ih'
        simp only [Nat.lt_add_one, ↓reduceIte, Nat.add_sub_cancel]
        omega
      · have hle1 : (invPairs (config S (m + 1))⁻¹).card ≤ (invPairs (config S m)⁻¹).card + 1 :=
          (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have ih' := ih (Nat.le_of_lt hm')
        by_cases hlt : k.1 < m
        · have hlt' : k.1 < m + 1 := by omega
          simp only [hlt, hlt', ↓reduceIte] at ih' ⊢
          omega
        · have hlt' : ¬ (k.1 < m + 1) := by omega
          simp only [hlt, hlt', ↓reduceIte, Nat.sub_zero] at ih' ⊢
          omega
  have hfinal := hstep S.length le_rfl
  have hk_lt : k.1 < S.length := k.2
  simp only [hk_lt, ↓reduceIte] at hfinal
  omega

theorem crossingPair_eq_of_isSortingNetwork {n : ℕ} {S : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (k : Fin S.length) :
    crossingPair S k = (config S k.1 (strand S[k]), config S k.1 (strandSucc S[k])) := by
  rw [crossingPair_def]
  dsimp only
  split_ifs with hlt
  · rfl
  · exact absurd (config_strand_lt_config_strandSucc hS k) hlt

lemma transposition_map_rev {n : ℕ} (i : Fin (n - 1)) :
    transposition (Fin.rev i) = Fin.revPerm * transposition i * Fin.revPerm := by
  have hi_lt : (i : ℕ) + 1 < n := by omega
  have hrev_i : ((Fin.rev i : Fin (n - 1)) : ℕ) = n - 2 - i := by
    rw [Fin.val_rev]; omega
  have hs_rev : ((strand (Fin.rev i) : Fin n) : ℕ) = n - 2 - i := by
    rw [val_strand, hrev_i]
  have hss_rev : ((strandSucc (Fin.rev i) : Fin n) : ℕ) = n - 1 - i := by
    rw [val_strandSucc, hrev_i]; omega
  ext x
  have hx_lt : (x : ℕ) < n := x.2
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, transposition_eq_swap]
  by_cases h1 : (x : ℕ) = n - 2 - i
  · have hx_eq : x = strand (Fin.rev i) := Fin.ext (h1.trans hs_rev.symm)
    have hrx : ((Fin.rev x : Fin n) : ℕ) = i + 1 := by rw [Fin.val_rev]; omega
    have hrx_eq : Fin.rev x = strandSucc i := Fin.ext (hrx.trans (val_strandSucc i).symm)
    rw [hrx_eq, hx_eq, Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [Fin.val_rev, hss_rev, val_strand]
    omega
  · by_cases h2 : (x : ℕ) = n - 1 - i
    · have hx_eq : x = strandSucc (Fin.rev i) := Fin.ext (h2.trans hss_rev.symm)
      have hrx : ((Fin.rev x : Fin n) : ℕ) = i := by rw [Fin.val_rev]; omega
      have hrx_eq : Fin.rev x = strand i := Fin.ext (hrx.trans (val_strand i).symm)
      rw [hrx_eq, hx_eq, Equiv.swap_apply_right, Equiv.swap_apply_left]
      simp only [Fin.val_rev, hs_rev, val_strandSucc]
      omega
    · have hx_ne1 : x ≠ strand (Fin.rev i) := by
        intro h; have := congrArg Fin.val h; omega
      have hx_ne2 : x ≠ strandSucc (Fin.rev i) := by
        intro h; have := congrArg Fin.val h; omega
      have hrx_ne1 : Fin.rev x ≠ strand i := by
        intro h; have := congrArg Fin.val h; rw [val_strand, Fin.val_rev] at this; omega
      have hrx_ne2 : Fin.rev x ≠ strandSucc i := by
        intro h; have := congrArg Fin.val h; rw [val_strandSucc, Fin.val_rev] at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hx_ne1 hx_ne2,
        Equiv.swap_apply_of_ne_of_ne hrx_ne1 hrx_ne2, Fin.rev_rev]

lemma wordPerm_map_rev {n : ℕ} (w : List (Fin (n - 1))) :
    wordPerm (w.map Fin.rev) = Fin.revPerm * wordPerm w * Fin.revPerm := by
  induction w with
  | nil =>
    ext x
    simp [Fin.revPerm]
  | cons a t ih =>
    simp only [List.map_cons, wordPerm_cons, transposition_map_rev, ih]
    have hrev2 : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
      ext x; simp [Fin.revPerm]
    calc (Fin.revPerm * transposition a * Fin.revPerm) * (Fin.revPerm * wordPerm t * Fin.revPerm)
        = Fin.revPerm * transposition a * (Fin.revPerm * Fin.revPerm) *
            wordPerm t * Fin.revPerm := by
          group
      _ = Fin.revPerm * (transposition a * wordPerm t) * Fin.revPerm := by
          rw [hrev2]; group

theorem isSortingNetwork_map_rev {n : ℕ} {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S) :
    IsSortingNetwork n (S.map Fin.rev) := by
  refine ⟨by simpa using hS.1, ?_⟩
  rw [wordPerm_map_rev, hS.2]
  ext x
  simp [Fin.revPerm]

/-- Crossing-step symmetry under reflection `i ↦ n - 1 - i` (Section 5.1): in `S.map Fin.rev`,
the pair `(n - 1 - q, n - 1 - p)` crosses at the exact same step `f_S(p, q)` as `(p, q)` in `S`. -/
theorem firstCrossing_map_rev {n : ℕ} {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S)
    (p q : Fin n) (hpq : p < q) :
    firstCrossing (isSortingNetwork_map_rev hS) (Fin.rev q) (Fin.rev p)
      (Fin.rev_lt_rev.mpr hpq) =
      ⟨(firstCrossing hS p q hpq).1, by simp⟩ := by
  rw [firstCrossing_eq_iff, crossingPair_eq_iff _ _ (Fin.rev_lt_rev.mpr hpq)]
  have hcfg : config (S.map Fin.rev) (firstCrossing hS p q hpq).1 =
      Fin.revPerm * config S (firstCrossing hS p q hpq).1 * Fin.revPerm := by
    rw [config_def, config_def, ← List.map_take, wordPerm_map_rev]
  have hget : (S.map Fin.rev)[(firstCrossing hS p q hpq).1]'(by simp) =
      Fin.rev S[firstCrossing hS p q hpq] := by
    simp
  have hrev_s : Fin.rev (strand (Fin.rev S[firstCrossing hS p q hpq])) =
      strandSucc S[firstCrossing hS p q hpq] := by
    ext; simp [val_strand, val_strandSucc, Fin.val_rev]; omega
  have hrev_ss : Fin.rev (strandSucc (Fin.rev S[firstCrossing hS p q hpq])) =
      strand S[firstCrossing hS p q hpq] := by
    ext; simp [val_strand, val_strandSucc, Fin.val_rev]; omega
  have hcp := crossingPair_firstCrossing hS p q hpq
  rw [crossingPair_eq_of_isSortingNetwork hS] at hcp
  rcases Prod.mk.inj hcp with ⟨hp_eq, hq_eq⟩
  simp only [Fin.getElem_fin] at hrev_s hrev_ss hp_eq hq_eq
  simp only [hcfg, Fin.getElem_fin, hget, Equiv.Perm.mul_apply, Fin.revPerm_apply, hrev_s, hrev_ss,
    hp_eq, hq_eq]

end CrossingOrderAndMapRev

section AlgebraicSortingBraids

/-- The pure braid `A(S, σ) : pureSubgroup n` associated to an algebraic sorting braid
(Definition 5). -/
def asbPureBraid {n : ℕ} (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (σ : Fin S.length → Sign) : pureSubgroup n :=
  ⟨asbWord S σ, by
    rw [mem_pureSubgroup, asbWord_def, map_mul, permHom_signedBraidWord, permHom_signedBraidWord,
      wordPerm_map_rev, hS.2]
    ext x
    simp [Fin.revPerm]⟩

@[simp]
theorem coe_asbPureBraid {n : ℕ} (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (σ : Fin S.length → Sign) :
    (asbPureBraid S hS σ : BraidGroup n) = asbWord S σ := rfl

/-- **Lemma 3** (Section 5.1): every algebraic sorting braid `A(S, σ)` is pairwise unlinked
(`IsUnlinked`). -/
theorem isUnlinked_asbPureBraid {n : ℕ} (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (σ : Fin S.length → Sign) : IsUnlinked (asbPureBraid S hS σ) := by
  let σ_loop : Fin (S ++ S.map Fin.rev).length → Sign := fun m ↦
    if h : m.1 < S.length then σ ⟨m.1, h⟩
    else -(σ ⟨m.1 - S.length, by have hm := m.2; simp at hm; omega⟩)
  have heq : asbPureBraid S hS σ =
      sortingLoopBraid S hS (S.map Fin.rev) (isSortingNetwork_map_rev hS) σ_loop := by
    ext
    change signedBraidWord S σ *
        signedBraidWord (S.map Fin.rev) (fun k ↦ -(σ ⟨k.1, by simpa using k.2⟩)) =
      signedBraidWord (S ++ S.map Fin.rev) σ_loop
    rw [signedBraidWord_append]
    congr 1
    · congr 1
      ext k
      simp [σ_loop, k.2]
    · congr 1
      ext k
      have hnot : ¬ (S.length + k.1 < S.length) := by omega
      simp only [σ_loop, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [heq]
  intro p q hpq
  rw [linkingNumber_sortingLoopBraid_eq_zero_iff]
  have hfc := firstCrossing_map_rev hS p q hpq
  have hfc_val : (firstCrossing (isSortingNetwork_map_rev hS) (Fin.rev q) (Fin.rev p)
      (Fin.rev_lt_rev.mpr hpq)).1 = (firstCrossing hS p q hpq).1 :=
    congrArg Fin.val hfc
  have hnot2 : ¬ (S.length + (firstCrossing (isSortingNetwork_map_rev hS) (Fin.rev q) (Fin.rev p)
      (Fin.rev_lt_rev.mpr hpq)).1 < S.length) := by omega
  simp only [σ_loop, hnot2, (firstCrossing hS p q hpq).2, ↓reduceDIte,
    Nat.add_sub_cancel_left]
  congr 2
  exact Fin.ext hfc_val

private lemma prod_map_eq_three_factors {M : Type*} [Monoid M] {m : ℕ}
    (f : Fin m → M) (k₁ k₂ k₃ : Fin m) (h12 : k₁ < k₂) (h23 : k₂ < k₃)
    (h_other : ∀ k : Fin m, k ≠ k₁ → k ≠ k₂ → k ≠ k₃ → f k = 1) :
    ((List.finRange m).map f).prod = f k₁ * f k₂ * f k₃ := by
  have haux : ∀ (l : List (Fin m)), l.Nodup → l.Pairwise (· < ·) →
      (∀ k ∈ l, k ≠ k₁ → k ≠ k₂ → k ≠ k₃ → f k = 1) →
      (k₁ ∈ l) → (k₂ ∈ l) → (k₃ ∈ l) →
      (l.map f).prod = f k₁ * f k₂ * f k₃ := by
    intro l hnd hp hoth hk1 hk2 hk3
    induction l with
    | nil => simp at hk1
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hp
      simp only [List.mem_cons] at hk1 hk2 hk3
      by_cases ha1 : a = k₁
      · subst ha1
        have hk2_t : k₂ ∈ t := hk2.resolve_left (ne_of_gt h12)
        have hk3_t : k₃ ∈ t := hk3.resolve_left (ne_of_gt (h12.trans h23))
        have haux2 : ∀ (l' : List (Fin m)), l'.Nodup → l'.Pairwise (· < ·) →
            (∀ k ∈ l', k ≠ k₂ → k ≠ k₃ → f k = 1) →
            k₂ ∈ l' → k₃ ∈ l' → (l'.map f).prod = f k₂ * f k₃ := by
          intro l' hnd' hp' hoth' hk2' hk3'
          induction l' with
          | nil => simp at hk2'
          | cons b s ih' =>
            simp only [List.map_cons, List.prod_cons]
            rw [List.nodup_cons] at hnd'
            rw [List.pairwise_cons] at hp'
            simp only [List.mem_cons] at hk2' hk3'
            by_cases hb2 : b = k₂
            · subst hb2
              have hk3_s : k₃ ∈ s := hk3'.resolve_left (ne_of_gt h23)
              have haux3 : ∀ (l'' : List (Fin m)), l''.Pairwise (· < ·) →
                  (∀ k ∈ l'', k ≠ k₃ → f k = 1) → k₃ ∈ l'' → (l''.map f).prod = f k₃ := by
                intro l'' hp'' hoth'' hk3''
                induction l'' with
                | nil => simp at hk3''
                | cons c r ih'' =>
                  simp only [List.map_cons, List.prod_cons]
                  rw [List.pairwise_cons] at hp''
                  simp only [List.mem_cons] at hk3''
                  by_cases hc3 : c = k₃
                  · subst hc3
                    have hr1 : (r.map f).prod = 1 := by
                      apply List.prod_eq_one
                      intro y hy
                      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
                      exact hoth'' z (List.mem_cons_of_mem _ hz) (ne_of_gt (hp''.1 z hz))
                    rw [hr1, mul_one]
                  · rw [hoth'' c List.mem_cons_self hc3, one_mul]
                    exact ih'' hp''.2 (fun z hz hne ↦ hoth'' z (List.mem_cons_of_mem _ hz) hne)
                      (hk3''.resolve_left (Ne.symm hc3))
              rw [haux3 s hp'.2 (fun z hz hne ↦ hoth' z (List.mem_cons_of_mem _ hz)
                (ne_of_gt (hp'.1 z hz)) hne) hk3_s]
            · rw [hoth' b List.mem_cons_self hb2
                (fun h ↦ absurd (h ▸ hp'.1 k₂ (hk2'.resolve_left (Ne.symm hb2))) (lt_asymm h23)),
                one_mul]
              exact ih' hnd'.2 hp'.2
                (fun z hz h2 h3 ↦ hoth' z (List.mem_cons_of_mem _ hz) h2 h3)
                (hk2'.resolve_left (Ne.symm hb2))
                (hk3'.resolve_left (fun h ↦
                  absurd (h ▸ hp'.1 k₂ (hk2'.resolve_left (Ne.symm hb2))) (lt_asymm h23)))
        rw [haux2 t hnd.2 hp.2
          (fun z hz h2 h3 ↦ hoth z (List.mem_cons_of_mem _ hz) (ne_of_gt (hp.1 z hz)) h2 h3)
          hk2_t hk3_t, mul_assoc]
      · have hk1_t : k₁ ∈ t := hk1.resolve_left (Ne.symm ha1)
        have ha2 : a ≠ k₂ := fun h ↦ absurd (h ▸ hp.1 k₁ hk1_t) (lt_asymm h12)
        have ha3 : a ≠ k₃ := fun h ↦ absurd (h ▸ hp.1 k₁ hk1_t) (lt_asymm (h12.trans h23))
        rw [hoth a List.mem_cons_self ha1 ha2 ha3, one_mul]
        exact ih hnd.2 hp.2 (fun z hz h1 h2 h3 ↦ hoth z (List.mem_cons_of_mem _ hz) h1 h2 h3)
          hk1_t (hk2.resolve_left (Ne.symm ha2)) (hk3.resolve_left (Ne.symm ha3))
  exact haux (List.finRange m) (List.nodup_finRange m) (List.pairwise_lt_finRange m)
    (fun k _ ↦ h_other k) (List.mem_finRange k₁) (List.mem_finRange k₂) (List.mem_finRange k₃)

private lemma inv_lt_iff_firstCrossing_lt {n : ℕ} {S : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (p q : Fin n) (hpq : p < q) (m : ℕ) (hm : m ≤ S.length) :
    ((config S m)⁻¹ q < (config S m)⁻¹ p) ↔ (firstCrossing hS p q hpq).1 < m := by
  induction m with
  | zero =>
    simp [hpq.asymm]
  | succ m ih =>
    have hm' : m < S.length := hm
    have hstep : (config S (m + 1))⁻¹ = transposition S[m] * (config S m)⁻¹ := by
      rw [config_succ S ⟨m, hm'⟩, mul_inv_rev, transposition_inv]
      rfl
    rw [hstep, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    set a := (config S m)⁻¹ p
    set b := (config S m)⁻¹ q
    have hab_ne : a ≠ b := fun h ↦ absurd ((config S m).symm.injective h) (ne_of_lt hpq)
    by_cases hfc : m = (firstCrossing hS p q hpq).1
    · have hcp := crossingPair_firstCrossing hS p q hpq
      rw [crossingPair_eq_of_isSortingNetwork hS] at hcp
      rcases Prod.mk.inj hcp with ⟨hp_eq, hq_eq⟩
      have hfc' : (firstCrossing hS p q hpq).1 = m := hfc.symm
      simp only [Fin.getElem_fin, hfc'] at hp_eq hq_eq
      have ha_eq : a = strand S[m] := by
        dsimp [a]
        rw [Equiv.symm_apply_eq]
        exact hp_eq.symm
      have hb_eq : b = strandSucc S[m] := by
        dsimp [b]
        rw [Equiv.symm_apply_eq]
        exact hq_eq.symm
      rw [ha_eq, hb_eq, transposition_apply_strand, transposition_apply_strandSucc, hfc']
      constructor
      · intro _; exact Nat.lt_succ_self m
      · intro _; rw [Fin.lt_def, val_strand, val_strandSucc]; omega
    · have hnot_pair : ¬ ({a, b} : Set (Fin n)) = {strand S[m], strandSucc S[m]} := by
        intro hset
        have hcp_eq : crossingPair S ⟨m, hm'⟩ = (p, q) := by
          rw [crossingPair_eq_iff S ⟨m, hm'⟩ hpq]
          have h1 : config S m '' ({a, b} : Set (Fin n)) =
              config S m '' {strand S[m], strandSucc S[m]} := congrArg (config S m '' ·) hset
          simp only [Set.image_insert_eq, Set.image_singleton, a, b] at h1
          have ha_inv : config S m ((config S m)⁻¹ p) = p := (config S m).apply_symm_apply p
          have hb_inv : config S m ((config S m)⁻¹ q) = q := (config S m).apply_symm_apply q
          rw [ha_inv, hb_inv] at h1
          exact h1.symm
        exact hfc (congrArg Fin.val ((firstCrossing_eq_iff hS p q hpq ⟨m, hm'⟩).mpr hcp_eq)).symm
      have horder : transposition S[m] b < transposition S[m] a ↔ b < a := by
        simp only [transposition_eq_swap]
        by_cases ha1 : a = strand S[m]
        · have hb1 : b ≠ strandSucc S[m] := by
            intro hb1; apply hnot_pair; rw [ha1, hb1]
          have hb2 : b ≠ strand S[m] := by rw [← ha1]; exact hab_ne.symm
          rw [ha1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb2 hb1]
          have hb1_v : b.1 ≠ (strandSucc S[m]).1 := fun h ↦ hb1 (Fin.ext h)
          rw [val_strandSucc] at hb1_v
          have hb2_v : b.1 ≠ (strand S[m]).1 := fun h ↦ hb2 (Fin.ext h)
          rw [val_strand] at hb2_v
          simp only [Fin.lt_def, val_strand, val_strandSucc]; omega
        · by_cases ha2 : a = strandSucc S[m]
          · have hb1 : b ≠ strand S[m] := by
              intro hb1; apply hnot_pair; rw [ha2, hb1, Set.pair_comm]
            have hb2 : b ≠ strandSucc S[m] := by rw [← ha2]; exact hab_ne.symm
            rw [ha2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
            have hb1_v : b.1 ≠ (strand S[m]).1 := fun h ↦ hb1 (Fin.ext h)
            rw [val_strand] at hb1_v
            have hb2_v : b.1 ≠ (strandSucc S[m]).1 := fun h ↦ hb2 (Fin.ext h)
            rw [val_strandSucc] at hb2_v
            simp only [Fin.lt_def, val_strand, val_strandSucc]; omega
          · by_cases hb1 : b = strand S[m]
            · rw [hb1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
              have ha_v1 : a.1 ≠ (strand S[m]).1 := fun h ↦ ha1 (Fin.ext h)
              rw [val_strand] at ha_v1
              have ha_v2 : a.1 ≠ (strandSucc S[m]).1 := fun h ↦ ha2 (Fin.ext h)
              rw [val_strandSucc] at ha_v2
              simp only [Fin.lt_def, val_strand, val_strandSucc]; omega
            · by_cases hb2 : b = strandSucc S[m]
              · rw [hb2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
                have ha_v1 : a.1 ≠ (strand S[m]).1 := fun h ↦ ha1 (Fin.ext h)
                rw [val_strand] at ha_v1
                have ha_v2 : a.1 ≠ (strandSucc S[m]).1 := fun h ↦ ha2 (Fin.ext h)
                rw [val_strandSucc] at ha_v2
                simp only [Fin.lt_def, val_strand, val_strandSucc]; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
      rw [horder, ih (Nat.le_of_lt hm')]
      omega

private noncomputable def braidSwap01 : BraidGroup 3 →* BraidGroup 3 :=
  BraidGroup.lift (n := 3) (fun r : Fin (3 - 1) ↦ sigma (n := 3) (Fin.rev r))
    (fun {i j} hfar ↦ by
      have hi2 : i.1 < 2 := i.2
      have hj2 : j.1 < 2 := j.2
      omega)
    (fun {i j} hadj ↦ by
      rcases hadj with h | h
      · exact sigma_braid (n := 3) (i := Fin.rev i) (j := Fin.rev j)
          (Or.inr (by simp [Fin.val_rev]; omega))
      · exact sigma_braid (n := 3) (i := Fin.rev i) (j := Fin.rev j)
          (Or.inl (by simp [Fin.val_rev]; omega)))

@[simp]
private lemma braidSwap01_sigma_zero :
    braidSwap01 (sigma (n := 3) (0 : Fin 2)) = sigma (n := 3) (1 : Fin 2) := by
  simp [braidSwap01]

@[simp]
private lemma braidSwap01_sigma_one :
    braidSwap01 (sigma (n := 3) (1 : Fin 2)) = sigma (n := 3) (0 : Fin 2) := by
  simp [braidSwap01]

private lemma milnorThree_eq_milnorTopInvariant_three (g : pureSubgroup 3) :
    milnorThree g 0 1 2 (by decide) (by decide) = milnorTopInvariant g := by
  have hemb : tripleOrderEmb (n := 3) 0 1 2 (by decide) (by decide) =
      RelEmbedding.refl (· ≤ ·) := by
    ext x; fin_cases x <;> rfl
  rw [milnorThree_def, milnorInvariant_def, hemb, forgetStrandsHom_refl, MonoidHom.id_apply]

private lemma milnorTopInvariant_borromeanBraid :
    milnorTopInvariant borromeanBraid = -1 := by
  rw [← milnorThree_eq_milnorTopInvariant_three, milnorThree_borromeanBraid]

private lemma milnorTopInvariant_inv_borromeanBraid :
    milnorTopInvariant (borromeanBraid⁻¹ : pureSubgroup 3) = 1 := by
  rw [← milnorThree_eq_milnorTopInvariant_three]
  have hmul := milnorThree_mul_of_isUnlinked
    isUnlinked_borromeanBraid isUnlinked_borromeanBraid.inv
  rw [mul_inv_cancel, milnorThree_one, milnorThree_borromeanBraid] at hmul
  omega

private lemma stepVal3_rev {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (π : Equiv.Perm (Fin n)) (g : Fin (n - 1)) :
    stepVal3 (Fin.rev i) (Fin.rev j) (Fin.rev k) (Fin.revPerm * π * Fin.revPerm) (Fin.rev g) =
      braidSwap01 (stepVal3 i j k π g) := by
  have hik : i < k := hij.trans hjk
  have hrev_s : Fin.rev (strand (Fin.rev g)) = strandSucc g := by
    ext; simp [val_strand, val_strandSucc, Fin.val_rev]; omega
  have hrev_ss : Fin.rev (strandSucc (Fin.rev g)) = strand g := by
    ext; simp [val_strand, val_strandSucc, Fin.val_rev]; omega
  have hrev_perm_inv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := by
    ext x; simp [Fin.revPerm]
  have hrev_inv : (Fin.revPerm * π * Fin.revPerm)⁻¹ = Fin.revPerm * π⁻¹ * Fin.revPerm := by
    simp [mul_inv_rev, hrev_perm_inv, mul_assoc]
  have hrefl_lt : ∀ z : Fin n,
      (Fin.rev (π⁻¹ (Fin.rev (Fin.rev z))) < strand (Fin.rev g)) ↔ strandSucc g < π⁻¹ z := by
    intro z
    simp only [Fin.rev_rev, Fin.lt_def, Fin.val_rev, val_strand, val_strandSucc]
    omega
  have hnot_eq : ∀ z : Fin n,
      z ≠ π (strand g) → z ≠ π (strandSucc g) →
      (strandSucc g < π⁻¹ z ↔ ¬ (π⁻¹ z < strand g)) := by
    intro z hz1 hz2
    have h1 : π⁻¹ z ≠ strand g := fun h ↦ hz1 ((Equiv.symm_apply_eq _).mp h)
    have h2 : π⁻¹ z ≠ strandSucc g := fun h ↦ hz2 ((Equiv.symm_apply_eq _).mp h)
    have h1' : (π⁻¹ z).1 ≠ (strand g).1 := fun h ↦ h1 (Fin.ext h)
    have h2' : (π⁻¹ z).1 ≠ (strandSucc g).1 := fun h ↦ h2 (Fin.ext h)
    simp only [Fin.lt_def, val_strand, val_strandSucc] at h1' h2' ⊢
    omega
  rw [stepVal3_def, stepVal3_def]
  dsimp only
  rw [hrev_inv]
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, hrev_s, hrev_ss, Fin.rev_inj]
  set u₀ := π (strand g)
  set v₀ := π (strandSucc g)
  have hij_ne : i ≠ j := ne_of_lt hij
  have hik_ne : i ≠ k := ne_of_lt hik
  have hjk_ne : j ≠ k := ne_of_lt hjk
  by_cases h1 : u₀ = i ∧ v₀ = j ∨ u₀ = j ∧ v₀ = i
  · have h1' : v₀ = i ∧ u₀ = j ∨ v₀ = j ∧ u₀ = i := by
      rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
    have hk_ne : k ≠ u₀ ∧ k ≠ v₀ := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hik_ne.symm, hjk_ne.symm⟩
      · exact ⟨hjk_ne.symm, hik_ne.symm⟩
    simp only [h1, h1', ↓reduceIte, hrefl_lt k, hnot_eq k hk_ne.1 hk_ne.2]
    split_ifs <;> simp
  · by_cases h2 : u₀ = i ∧ v₀ = k ∨ u₀ = k ∧ v₀ = i
    · have h2' : v₀ = i ∧ u₀ = k ∨ v₀ = k ∧ u₀ = i := by
        rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
      have hnot_1' : ¬ (v₀ = i ∧ u₀ = j ∨ v₀ = j ∧ u₀ = i) := by
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      have hj_ne : j ≠ u₀ ∧ j ≠ v₀ := by
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hij_ne.symm, hjk_ne⟩
        · exact ⟨hjk_ne, hij_ne.symm⟩
      simp only [h1, h2, hnot_1', h2', ↓reduceIte, hrefl_lt j, hnot_eq j hj_ne.1 hj_ne.2]
      split_ifs <;> simp
    · by_cases h3 : u₀ = j ∧ v₀ = k ∨ u₀ = k ∧ v₀ = j
      · have h3' : v₀ = j ∧ u₀ = k ∨ v₀ = k ∧ u₀ = j := by
          rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
        have hnot_1' : ¬ (v₀ = i ∧ u₀ = j ∨ v₀ = j ∧ u₀ = i) := by
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        have hnot_2' : ¬ (v₀ = i ∧ u₀ = k ∨ v₀ = k ∧ u₀ = i) := by
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        have hi_ne : i ≠ u₀ ∧ i ≠ v₀ := by
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hij_ne, hik_ne⟩
          · exact ⟨hik_ne, hij_ne⟩
        simp only [h1, h2, h3, hnot_1', hnot_2', h3', ↓reduceIte, hrefl_lt i,
          hnot_eq i hi_ne.1 hi_ne.2]
        split_ifs <;> simp
      · have h1' : ¬ (v₀ = i ∧ u₀ = j ∨ v₀ = j ∧ u₀ = i) :=
          fun h ↦ h1 (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b])
        have h2' : ¬ (v₀ = i ∧ u₀ = k ∨ v₀ = k ∧ u₀ = i) :=
          fun h ↦ h2 (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b])
        have h3' : ¬ (v₀ = j ∧ u₀ = k ∨ v₀ = k ∧ u₀ = j) :=
          fun h ↦ h3 (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b])
        simp only [h1, h2, h3, h1', h2', h3', ↓reduceIte, map_one]

/-- **Third-order Milnor invariant of an algebraic sorting braid (Section 5.1)**: for any
sorting network `S`, signature `σ`, and triple `i < j < k`, `μ_3(A(S, σ))(i, j, k)` has magnitude
`1` (`-1` if `(i, j)` crosses before `(i, k)` in `S`, and `+1` otherwise) when the signs of
`(i, j), (i, k), (j, k)` alternate (`(+-+)` or `(-+-)`), and `0` otherwise. -/
theorem milnorThree_asbPureBraid {n : ℕ} (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (σ : Fin S.length → Sign) (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    let s_ij := σ (firstCrossing hS i j hij)
    let s_ik := σ (firstCrossing hS i k (hij.trans hjk))
    let s_jk := σ (firstCrossing hS j k hjk)
    milnorThree (asbPureBraid S hS σ) i j k hij hjk =
      if (s_ij = .pos ∧ s_ik = .neg ∧ s_jk = .pos) ∨
        (s_ij = .neg ∧ s_ik = .pos ∧ s_jk = .neg) then
        if firstCrossing hS i j hij < firstCrossing hS i k (hij.trans hjk) then -1 else 1
      else 0 := by
  intro s_ij s_ik s_jk
  have hik : i < k := hij.trans hjk
  let k_ij := firstCrossing hS i j hij
  let k_ik := firstCrossing hS i k hik
  let k_jk := firstCrossing hS j k hjk
  have hstep_S : ∀ m : Fin S.length,
      stepVal3 i j k (config S m.1) S[m] =
        if m = k_ij then
          if (config S m.1)⁻¹ k < strand S[m] then sigma (1 : Fin 2) else sigma (0 : Fin 2)
        else if m = k_ik then
          if (config S m.1)⁻¹ j < strand S[m] then sigma (1 : Fin 2) else sigma (0 : Fin 2)
        else if m = k_jk then
          if (config S m.1)⁻¹ i < strand S[m] then sigma (1 : Fin 2) else sigma (0 : Fin 2)
        else 1 := by
    intro m
    have hcp := crossingPair_eq_of_isSortingNetwork hS m
    have hlt := config_strand_lt_config_strandSucc hS m
    rw [stepVal3_def]
    dsimp only
    simp only [Fin.getElem_fin] at hcp hlt ⊢
    by_cases hm1 : m = k_ij
    · subst hm1
      have hcp1 := crossingPair_firstCrossing hS i j hij
      rw [hcp] at hcp1
      rcases Prod.mk.inj hcp1 with ⟨hu, hv⟩
      simp [hu, hv]
    · have hne1 : ¬ (config S m.1 (strand S[m.1]) = i ∧ config S m.1 (strandSucc S[m.1]) = j ∨
          config S m.1 (strand S[m.1]) = j ∧ config S m.1 (strandSucc S[m.1]) = i) := by
        rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · exact hm1 ((firstCrossing_eq_iff hS i j hij m).mpr (by rw [hcp, hu, hv])).symm
        · omega
      by_cases hm2 : m = k_ik
      · subst hm2
        have hcp2 := crossingPair_firstCrossing hS i k hik
        rw [hcp] at hcp2
        rcases Prod.mk.inj hcp2 with ⟨hu, hv⟩
        simp [hm1, hu, hv, hij.ne, hik.ne, hjk.ne.symm]
      · have hne2 : ¬ (config S m.1 (strand S[m.1]) = i ∧ config S m.1 (strandSucc S[m.1]) = k ∨
            config S m.1 (strand S[m.1]) = k ∧ config S m.1 (strandSucc S[m.1]) = i) := by
          rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
          · exact hm2 ((firstCrossing_eq_iff hS i k hik m).mpr (by rw [hcp, hu, hv])).symm
          · omega
        by_cases hm3 : m = k_jk
        · subst hm3
          have hcp3 := crossingPair_firstCrossing hS j k hjk
          rw [hcp] at hcp3
          rcases Prod.mk.inj hcp3 with ⟨hu, hv⟩
          simp [hm1, hm2, hu, hv, hij.ne.symm, hik.ne.symm, hjk.ne]
        · have hne3 : ¬ (config S m.1 (strand S[m.1]) = j ∧ config S m.1 (strandSucc S[m.1]) = k ∨
              config S m.1 (strand S[m.1]) = k ∧ config S m.1 (strandSucc S[m.1]) = j) := by
            rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
            · exact hm3 ((firstCrossing_eq_iff hS j k hjk m).mpr (by rw [hcp, hu, hv])).symm
            · omega
          simp only [hm1, hm2, hm3, hne1, hne2, hne3, ↓reduceIte]
  have hfg : (forgetStrandsHom (tripleOrderEmb i j k hij hjk) (asbPureBraid S hS σ) :
      BraidGroup 3) =
      ((List.finRange S.length).map fun m : Fin S.length ↦
        (stepVal3 i j k (config S m.1) S[m]) ^ (σ m).toInt).prod *
      ((List.finRange S.length).map fun m : Fin S.length ↦
        (braidSwap01 (stepVal3 i j k (config S m.1) S[m])) ^ (-(σ m)).toInt).prod := by
    rw [forgetStrandsHom_tripleOrderEmb_eq_trackThreeHom]
    change (trackThreeHom _ _ _ (asbWord S σ)).val 1 = _
    rw [asbWord_def, map_mul]
    change (trackThreeHom _ _ _ (signedBraidWord S σ)).val 1 *
      (trackThreeHom _ _ _ (signedBraidWord (S.map Fin.rev) _)).val
        (1 * (trackThreeHom _ _ _ (signedBraidWord S σ)).perm) = _
    have hp_S : (trackThreeHom (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk)
        (signedBraidWord S σ)).perm = Fin.revPerm := by
      rw [trackThreeHom_perm, permHom_signedBraidWord, hS.2]
    rw [hp_S, one_mul, trackThreeHom_signedBraidWord hij hjk,
      trackThreeHom_val_shift (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk)
        (signedBraidWord (S.map Fin.rev) fun m ↦ -(σ ⟨m.1, by simpa using m.2⟩)) Fin.revPerm]
    congr 1
    have hrev_app : ∀ x : Fin n, (Fin.revPerm⁻¹ : Equiv.Perm (Fin n)) x = Fin.rev x := by
      intro x
      have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := by
        ext y; simp [Fin.revPerm]
      rw [hinv]
      rfl
    have hcongr_triple : ∀ (i₁ j₁ k₁ i₂ j₂ k₂ : Fin n)
        (h1 : i₁ ≠ j₁) (h2 : i₁ ≠ k₁) (h3 : j₁ ≠ k₁)
        (h1' : i₂ ≠ j₂) (h2' : i₂ ≠ k₂) (h3' : j₂ ≠ k₂),
        i₁ = i₂ → j₁ = j₂ → k₁ = k₂ → ∀ g,
        (trackThreeHom h1 h2 h3 g).val 1 = (trackThreeHom h1' h2' h3' g).val 1 := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl _; rfl
    rw [hcongr_triple _ _ _ (Fin.rev i) (Fin.rev j) (Fin.rev k)
      _ _ _ (Fin.rev_inj.ne.mpr (ne_of_lt hij))
      (Fin.rev_inj.ne.mpr (ne_of_lt hik))
      (Fin.rev_inj.ne.mpr (ne_of_lt hjk))
      (hrev_app i) (hrev_app j) (hrev_app k)]
    refine (trackThreeHom_signedBraidWord_ne (Fin.rev_inj.ne.mpr (ne_of_lt hij))
      (Fin.rev_inj.ne.mpr (ne_of_lt hik)) (Fin.rev_inj.ne.mpr (ne_of_lt hjk))
      (S.map Fin.rev) (fun m ↦ -(σ ⟨m.1, by simpa using m.2⟩))).trans ?_
    have hrev_len : (S.map Fin.rev).length = S.length := List.length_map _
    have hfin_rev : List.finRange (S.map Fin.rev).length =
        (List.finRange S.length).map fun m : Fin S.length ↦ ⟨m.1, hrev_len.symm ▸ m.2⟩ := by
      apply List.ext_getElem <;> simp
    rw [hfin_rev, List.map_map]
    congr 1
    apply List.ext_getElem
    · simp
    · intro idx hidx1 hidx2
      simp only [List.length_map, List.length_finRange] at hidx1 hidx2
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_def, Fin.val_cast]
      congr 1
      have hcfg : config (S.map Fin.rev) idx = Fin.revPerm * config S idx * Fin.revPerm := by
        rw [config_def, config_def, ← List.map_take, wordPerm_map_rev]
      have hget : (S.map Fin.rev)[idx]'(by simp [hidx1]) = Fin.rev S[idx] := by simp
      simp only [Fin.getElem_fin] at hget ⊢
      rw [hcfg, hget]
      exact stepVal3_rev hij hjk (config S idx) S[idx]
  have hdistinct : k_ij ≠ k_ik ∧ k_ij ≠ k_jk ∧ k_ik ≠ k_jk := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := congrArg (crossingPair S) h
      simp [k_ij, k_ik, hjk.ne] at this
    · intro h; have := congrArg (crossingPair S) h
      simp [k_ij, k_jk, hij.ne] at this
    · intro h; have := congrArg (crossingPair S) h
      simp [k_ik, k_jk, hij.ne] at this
  have hcp_ij : (config S k_ij.1)⁻¹ i = strand S[k_ij.1] := by
    have h1 := crossingPair_firstCrossing hS i j hij
    rw [crossingPair_eq_of_isSortingNetwork hS] at h1
    exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h1).1.symm
  have hcp_ik : (config S k_ik.1)⁻¹ i = strand S[k_ik.1] := by
    have h1 := crossingPair_firstCrossing hS i k hik
    rw [crossingPair_eq_of_isSortingNetwork hS] at h1
    exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h1).1.symm
  have hcp_jk : (config S k_jk.1)⁻¹ j = strand S[k_jk.1] := by
    have h1 := crossingPair_firstCrossing hS j k hjk
    rw [crossingPair_eq_of_isSortingNetwork hS] at h1
    exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h1).1.symm
  have h_ij_k : ((config S k_ij.1)⁻¹ k < strand S[k_ij.1]) ↔ k_ik < k_ij := by
    rw [← hcp_ij]; exact inv_lt_iff_firstCrossing_lt hS i k hik k_ij.1 (Nat.le_of_lt k_ij.2)
  have h_ik_j : ((config S k_ik.1)⁻¹ j < strand S[k_ik.1]) ↔ k_ij < k_ik := by
    rw [← hcp_ik]; exact inv_lt_iff_firstCrossing_lt hS i j hij k_ik.1 (Nat.le_of_lt k_ik.2)
  have h_jk_i : ((config S k_jk.1)⁻¹ i < strand S[k_jk.1]) ↔ ¬ (k_ij < k_jk) := by
    have h1 := inv_lt_iff_firstCrossing_lt hS i j hij k_jk.1 (Nat.le_of_lt k_jk.2)
    rw [hcp_jk] at h1
    have hne_i : (config S k_jk.1)⁻¹ i ≠ strand S[k_jk.1] := by
      rw [← hcp_jk]; exact (config S k_jk.1)⁻¹.injective.ne (ne_of_lt hij)
    constructor
    · intro hlt hk_lt
      exact lt_asymm hlt (h1.mpr hk_lt)
    · intro hnot
      exact lt_of_le_of_ne (not_lt.mp (fun hgt ↦ hnot (h1.mp hgt))) hne_i
  by_cases horder12 : k_ij < k_ik
  · have horder23 : k_ik < k_jk := by
      have hj_lt : (config S k_ik.1)⁻¹ j < strand S[k_ik.1] := h_ik_j.mpr horder12
      have hnot_jk : ¬ (k_jk < k_ik) := by
        intro hlt
        have hk_lt_j :=
          (inv_lt_iff_firstCrossing_lt hS j k hjk k_ik.1 (Nat.le_of_lt k_ik.2)).mpr hlt
        have hk_eq : (config S k_ik.1)⁻¹ k = strandSucc S[k_ik.1] := by
          have h1 := crossingPair_firstCrossing hS i k hik
          rw [crossingPair_eq_of_isSortingNetwork hS] at h1
          exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h1).2.symm
        rw [hk_eq, Fin.lt_def, val_strandSucc] at hk_lt_j
        rw [Fin.lt_def, val_strand] at hj_lt
        omega
      exact lt_of_le_of_ne (not_lt.mp hnot_jk) hdistinct.2.2
    have hv_ij : stepVal3 i j k (config S k_ij.1) S[k_ij] = sigma (0 : Fin 2) := by
      have hcond : ¬ ((config S k_ij.1)⁻¹ k < strand S[k_ij.1]) := by
        rw [h_ij_k]; exact not_lt_of_gt horder12
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]
      simp only [↓reduceIte, hcond]
    have hv_ik : stepVal3 i j k (config S k_ik.1) S[k_ik] = sigma (1 : Fin 2) := by
      have hcond : (config S k_ik.1)⁻¹ j < strand S[k_ik.1] := h_ik_j.mpr horder12
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]
      simp only [hdistinct.1.symm, ↓reduceIte, hcond]
    have hv_jk : stepVal3 i j k (config S k_jk.1) S[k_jk] = sigma (0 : Fin 2) := by
      have hcond : ¬ ((config S k_jk.1)⁻¹ i < strand S[k_jk.1]) := by
        rw [h_jk_i, not_not]; exact horder12.trans horder23
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]
      simp only [hdistinct.2.1.symm, hdistinct.2.2.symm, ↓reduceIte, hcond]
    have hprod1 := prod_map_eq_three_factors
      (fun m : Fin S.length ↦ (stepVal3 i j k (config S m.1) S[m]) ^ (σ m).toInt)
      k_ij k_ik k_jk horder12 horder23
      (fun m hm1 hm2 hm3 ↦ by
        simp only [Fin.getElem_fin] at hstep_S ⊢
        simp only [hstep_S, hm1, hm2, hm3, ↓reduceIte, one_zpow])
    have hprod2 := prod_map_eq_three_factors
      (fun m : Fin S.length ↦ (braidSwap01 (stepVal3 i j k (config S m.1) S[m])) ^ (-(σ m)).toInt)
      k_ij k_ik k_jk horder12 horder23
      (fun m hm1 hm2 hm3 ↦ by
        simp only [Fin.getElem_fin] at hstep_S ⊢
        simp only [hstep_S, hm1, hm2, hm3, ↓reduceIte, map_one, one_zpow])
    rw [hprod1, hprod2, hv_ij, hv_ik, hv_jk] at hfg
    simp only [braidSwap01_sigma_zero, braidSwap01_sigma_one] at hfg
    let τ : Fin 3 → Sign := ![s_ij, s_ik, s_jk]
    have hasb3 : (forgetStrandsHom (tripleOrderEmb i j k hij hjk) (asbPureBraid S hS σ) :
        BraidGroup 3) = asbWord (n := 3) net121 τ := by
      rw [hfg]
      have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
      have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
      simp only [asbWord_def, net121_def, signedBraidWord_def, List.length_cons, List.length_nil,
        List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Sign.toInt_neg_sign, zpow_neg, hrev0, hrev1,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
        Fin.val_two, List.getElem_cons_succ, List.getElem_cons_zero, τ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hfin3 : List.finRange (List.map Fin.rev ([0, 1, 0] : List (Fin 2))).length =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
      rw [hfin3]
      simp [s_ij, s_ik, s_jk, k_ij, k_ik, k_jk, mul_assoc]
    have hsub3 : forgetStrandsHom (tripleOrderEmb i j k hij hjk) (asbPureBraid S hS σ) =
        ⟨asbWord (n := 3) net121 τ, by
          rw [← hasb3]; exact (forgetStrandsHom _ _).2⟩ := Subtype.ext hasb3
    have hnet3 := milnorThree_asbWord_net121 τ
    rw [milnorThree_def, milnorInvariant_def, hsub3,
      ← milnorThree_eq_milnorTopInvariant_three, hnet3]
    have halt_iff : (τ = ![Sign.pos, Sign.neg, Sign.pos] ∨ τ = ![Sign.neg, Sign.pos, Sign.neg]) ↔
        ((s_ij = .pos ∧ s_ik = .neg ∧ s_jk = .pos) ∨
          (s_ij = .neg ∧ s_ik = .pos ∧ s_jk = .neg)) := by
      constructor
      · rintro (h | h)
        · left; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
        · right; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · left; ext x; fin_cases x <;> simp [τ, h1, h2, h3]
        · right; ext x; fin_cases x <;> simp [τ, h1, h2, h3]
    simp [halt_iff, k_ij, k_ik, horder12]
  · have horder21 : k_ik < k_ij := lt_of_le_of_ne (not_lt.mp horder12) hdistinct.1.symm
    have horder32 : k_jk < k_ik := by
      have hnot_j : ¬ ((config S k_ik.1)⁻¹ j < strand S[k_ik.1]) := by
        rw [h_ik_j]; exact horder12
      have hk_eq : (config S k_ik.1)⁻¹ k = strandSucc S[k_ik.1] := by
        have h1 := crossingPair_firstCrossing hS i k hik
        rw [crossingPair_eq_of_isSortingNetwork hS] at h1
        exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h1).2.symm
      have hj_ne_s : (config S k_ik.1)⁻¹ j ≠ strand S[k_ik.1] :=
        fun h ↦ ne_of_gt hij ((config S k_ik.1)⁻¹.injective (h.trans hcp_ik.symm))
      have hj_ne_ss : (config S k_ik.1)⁻¹ j ≠ strandSucc S[k_ik.1] :=
        fun h ↦ ne_of_lt hjk ((config S k_ik.1)⁻¹.injective (h.trans hk_eq.symm))
      have hk_lt_j : (config S k_ik.1)⁻¹ k < (config S k_ik.1)⁻¹ j := by
        rw [hk_eq]
        have h1 : ((config S k_ik.1)⁻¹ j).1 ≠ (strand S[k_ik.1]).1 :=
          fun h ↦ hj_ne_s (Fin.ext h)
        have h2 : ((config S k_ik.1)⁻¹ j).1 ≠ (strandSucc S[k_ik.1]).1 :=
          fun h ↦ hj_ne_ss (Fin.ext h)
        simp only [Fin.lt_def, val_strand, val_strandSucc] at hnot_j h1 h2 ⊢
        omega
      exact (inv_lt_iff_firstCrossing_lt hS j k hjk k_ik.1 (Nat.le_of_lt k_ik.2)).mp hk_lt_j
    have hv_jk : stepVal3 i j k (config S k_jk.1) S[k_jk] = sigma (1 : Fin 2) := by
      have hcond : (config S k_jk.1)⁻¹ i < strand S[k_jk.1] :=
        h_jk_i.mpr (not_lt_of_gt (horder32.trans horder21))
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]
      simp only [hdistinct.2.1.symm, hdistinct.2.2.symm, ↓reduceIte, hcond]
    have hv_ik : stepVal3 i j k (config S k_ik.1) S[k_ik] = sigma (0 : Fin 2) := by
      have hcond : ¬ ((config S k_ik.1)⁻¹ j < strand S[k_ik.1]) := by
        rw [h_ik_j]; exact horder12
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]
      simp only [hdistinct.1.symm, ↓reduceIte, hcond]
    have hv_ij : stepVal3 i j k (config S k_ij.1) S[k_ij] = sigma (1 : Fin 2) := by
      have hcond : (config S k_ij.1)⁻¹ k < strand S[k_ij.1] := h_ij_k.mpr horder21
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]
      simp only [↓reduceIte, hcond]
    have hprod1 := prod_map_eq_three_factors
      (fun m : Fin S.length ↦ (stepVal3 i j k (config S m.1) S[m]) ^ (σ m).toInt)
      k_jk k_ik k_ij horder32 horder21
      (fun m hm1 hm2 hm3 ↦ by
        simp only [Fin.getElem_fin] at hstep_S ⊢
        simp only [hstep_S, hm1, hm2, hm3, ↓reduceIte, one_zpow])
    have hprod2 := prod_map_eq_three_factors
      (fun m : Fin S.length ↦ (braidSwap01 (stepVal3 i j k (config S m.1) S[m])) ^ (-(σ m)).toInt)
      k_jk k_ik k_ij horder32 horder21
      (fun m hm1 hm2 hm3 ↦ by
        simp only [Fin.getElem_fin] at hstep_S ⊢
        simp only [hstep_S, hm1, hm2, hm3, ↓reduceIte, map_one, one_zpow])
    rw [hprod1, hprod2, hv_jk, hv_ik, hv_ij] at hfg
    simp only [braidSwap01_sigma_zero, braidSwap01_sigma_one] at hfg
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h horder12)]
    split_ifs with halt
    · rcases halt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hfg_bor : forgetStrandsHom (tripleOrderEmb i j k hij hjk) (asbPureBraid S hS σ) =
            borromeanBraid⁻¹ := by
          ext
          rw [hfg]
          dsimp [s_ij, s_ik, s_jk, k_ij, k_ik, k_jk] at h1 h2 h3
          rw [h1, h2, h3]
          simp only [Sign.toInt_pos, Sign.toInt_neg, Sign.neg_pos, Sign.neg_neg,
            zpow_one, zpow_neg_one, Subgroup.coe_inv, coe_borromeanBraid_def, pow_three,
            mul_inv_rev, inv_inv, mul_assoc]
        rw [milnorThree_def, milnorInvariant_def, hfg_bor, milnorTopInvariant_inv_borromeanBraid]
      · have hfg_conj : forgetStrandsHom (tripleOrderEmb i j k hij hjk) (asbPureBraid S hS σ) =
            pureConjAut (sigma (n := 3) (0 : Fin 2))⁻¹ borromeanBraid := by
          ext
          rw [hfg]
          dsimp [s_ij, s_ik, s_jk, k_ij, k_ik, k_jk] at h1 h2 h3
          rw [h1, h2, h3]
          simp only [Sign.toInt_pos, Sign.toInt_neg, Sign.neg_pos, Sign.neg_neg,
            zpow_one, zpow_neg_one, coe_pureConjAut_apply, coe_borromeanBraid_def,
            pow_three, inv_inv, mul_assoc]
          group
        rw [milnorThree_def, milnorInvariant_def, hfg_conj,
          ← milnorThree_eq_milnorTopInvariant_three,
          milnorThree_conj_of_isUnlinked
            (sigma (n := 3) (0 : Fin 2))⁻¹ isUnlinked_borromeanBraid]
        have hsign : (Equiv.Perm.sign (permHom 3 (sigma (n := 3) (0 : Fin 2))⁻¹) : ℤ) = -1 := by
          rw [map_inv, Equiv.Perm.sign_inv, permHom_sigma, transposition_eq_swap,
            Equiv.Perm.sign_swap (by
              have hs0 : strand (0 : Fin 2) = (0 : Fin 3) := Fin.ext (val_strand _)
              have hs1 : strandSucc (0 : Fin 2) = (1 : Fin 3) := Fin.ext (val_strandSucc _)
              rw [hs0, hs1]; decide)]
          simp
        rw [hsign, milnorThree_borromeanBraid]
        omega
    · have hfg_one : forgetStrandsHom (tripleOrderEmb i j k hij hjk) (asbPureBraid S hS σ) = 1 := by
        ext
        rw [hfg]
        rw [not_or] at halt
        have h1' : ¬ (s_jk = .pos ∧ s_ik = .neg ∧ s_ij = .pos) :=
          fun ⟨a, b, c⟩ ↦ halt.1 ⟨c, b, a⟩
        have h2' : ¬ (s_jk = .neg ∧ s_ik = .pos ∧ s_ij = .neg) :=
          fun ⟨a, b, c⟩ ↦ halt.2 ⟨c, b, a⟩
        have hyb := sigma_signed_braid_of_not_alt (n := 3) (i := 1) (j := 0) (Or.inr rfl)
          s_jk s_ik s_ij h1' h2'
        simp only [Sign.toInt_neg_sign, zpow_neg, Subgroup.coe_one]
        set a0 : BraidGroup 3 := sigma (0 : Fin 2)
        set a1 : BraidGroup 3 := sigma (1 : Fin 2)
        calc (a1 ^ s_jk.toInt * a0 ^ s_ik.toInt * a1 ^ s_ij.toInt) *
              ((a0 ^ s_jk.toInt)⁻¹ * (a1 ^ s_ik.toInt)⁻¹ * (a0 ^ s_ij.toInt)⁻¹)
            = (a0 ^ s_ij.toInt * a1 ^ s_ik.toInt * a0 ^ s_jk.toInt) *
                ((a0 ^ s_jk.toInt)⁻¹ * (a1 ^ s_ik.toInt)⁻¹ * (a0 ^ s_ij.toInt)⁻¹) := by rw [hyb]
          _ = 1 := by group
      rw [milnorThree_def, milnorInvariant_def, hfg_one,
        ← milnorThree_eq_milnorTopInvariant_three, milnorThree_one]

/-- Magnitude `|μ_3(A(S, σ))(i, j, k)|` of the third-order Milnor invariant on an algebraic
sorting braid equals `1` if the triple signs alternate (`(+-+)` or `(-+-)`) and `0` otherwise. -/
theorem natAbs_milnorThree_asbPureBraid {n : ℕ} (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (σ : Fin S.length → Sign) (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    let s_ij := σ (firstCrossing hS i j hij)
    let s_ik := σ (firstCrossing hS i k (hij.trans hjk))
    let s_jk := σ (firstCrossing hS j k hjk)
    (milnorThree (asbPureBraid S hS σ) i j k hij hjk).natAbs =
      if (s_ij = .pos ∧ s_ik = .neg ∧ s_jk = .pos) ∨
        (s_ij = .neg ∧ s_ik = .pos ∧ s_jk = .neg) then 1 else 0 := by
  intro s_ij s_ik s_jk
  rw [milnorThree_asbPureBraid S hS σ i j k hij hjk]
  split_ifs <;> rfl

end AlgebraicSortingBraids

end Papers.arxiv_2104_12715
