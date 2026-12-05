module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.Automaton

import Mathlib.Data.Finset.Sort

/-!
# Necessity and Full Characterization of Sofic `β`-Shifts

Necessity direction (`IsAlternate.not_isSofic_of_exists_not_isEventuallyPeriodic`) and full
soficity characterization (`IsAlternate.isSofic_betaSubshift_iff` and
`IsAlternate.isSofic_betaShiftNat_iff`) for `β`-shifts in alternate bases, completing Section 7.3
of Émilie Charlier and Célia Cisternino, *Expansions in Cantor real bases* (`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase.shift_ne_of_not_isEventuallyPeriodic`,
  `CantorRealBase.exists_first_diff_of_not_isEventuallyPeriodic`: distinct shifts of a
  non-ultimately-periodic sequence differ at a first index.
* `CantorRealBase.IsAlternate.not_isSofic_of_exists_not_isEventuallyPeriodic`: necessity direction
  of Theorem (L1186–1188).
* `CantorRealBase.IsAlternate.isSofic_betaSubshift_iff`,
  `CantorRealBase.IsAlternate.isSofic_betaShiftNat_iff`: full characterization of when `Σ_β` is
  sofic for an alternate base `β`.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`),
Section 7.3 (Theorem L1186–1188 and necessity proof L1204–1312).

## Formalization Notes

None.
-/

public section

open Filter Finset

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

/-! ### Non-periodicity separation and finite-word lifting helpers -/

/-- Distinct shifts of a sequence that is not eventually periodic are distinct. -/
theorem shift_ne_of_not_isEventuallyPeriodic {A : Type*} {a : ℕ → A}
    (ha : ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic a) {m n : ℕ} (hmn : m ≠ n) :
    SymbolicDynamics.FullShift.shift m a ≠ SymbolicDynamics.FullShift.shift n a := by
  intro heq
  wlog hlt : m < n generalizing m n
  · exact this hmn.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)
  apply ha
  refine SymbolicDynamics.FullShift.isEventuallyPeriodic_iff.2 ⟨n - m, by omega, m, fun k hk ↦ ?_⟩
  have hcon := congrFun heq (k - m)
  simp only [SymbolicDynamics.FullShift.shift_apply] at hcon
  rw [show m + (k - m) = k by omega, show n + (k - m) = k + (n - m) by omega] at hcon
  exact hcon.symm

/-- For distinct positions `m ≠ n` in a non-eventually-periodic sequence `a`, there exists a first
offset `r` where `a (m + r) ≠ a (n + r)`. -/
theorem exists_first_diff_of_not_isEventuallyPeriodic {A : Type*} {a : ℕ → A}
    (ha : ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic a) {m n : ℕ} (hmn : m ≠ n) :
    ∃ r : ℕ, (∀ k < r, a (m + k) = a (n + k)) ∧ a (m + r) ≠ a (n + r) := by
  classical
  have hne := shift_ne_of_not_isEventuallyPeriodic ha hmn
  have hex : ∃ r : ℕ, a (m + r) ≠ a (n + r) := by
    simpa only [SymbolicDynamics.FullShift.shift_apply] using Function.ne_iff.1 hne
  exact ⟨Nat.find hex, fun k hk ↦ not_not.1 (Nat.find_min hex hk), Nat.find_spec hex⟩

private lemma infSlice_quasiGreedyOne_mem_alphabet {β : CantorRealBase} (i k ℓ : ℕ) :
    ∀ d ∈ InfiniteWord.infSlice ((β.shift i).quasiGreedyOne) k ℓ, d ∈ β.alphabet := by
  intro d hd
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hd
  rw [InfiniteWord.getElem_infSlice]
  exact β.shift_alphabet_subset i ((β.shift i).quasiGreedyOne_mem_alphabet (k + j))

private def liftWord (β : CantorRealBase) (u : List ℕ) (hu : ∀ d ∈ u, d ∈ β.alphabet) :
    List β.Alphabet :=
  u.pmap (fun d hd ↦ ⟨d, hd⟩) hu

private lemma map_val_liftWord (β : CantorRealBase) (u : List ℕ)
    (hu : ∀ d ∈ u, d ∈ β.alphabet) :
    (liftWord β u hu).map Subtype.val = u := by
  refine List.ext_getElem (by simp [liftWord]) fun i hi _ ↦ ?_
  simp [liftWord]

private lemma getElem_of_prefixWord_eq {w : ℕ → ℕ} {l : List ℕ}
    (hw : SymbolicDynamics.FullShift.prefixWord w l.length = l) (k : ℕ) (hk : k < l.length) :
    w k = l[k] :=
  (SymbolicDynamics.FullShift.prefixWord_eq_iff.1 hw).2 k hk

private lemma not_isSofic_of_directed_words {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) (j₀ : Fin p)
    (hj₀_nper : ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic
      ((β.shift j₀.1).quasiGreedyOne))
    (w : ℕ → List ℕ) (hw_alph : ∀ m : ℕ, ∀ d ∈ w m, d ∈ β.alphabet)
    (hw_pref : ∀ m : ℕ,
      w m ∈ ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions))
    (hdir : ∀ m n r : ℕ,
      (∀ k < r, (β.shift j₀.1).quasiGreedyOne (m + k) =
        (β.shift j₀.1).quasiGreedyOne (n + k)) →
      (β.shift j₀.1).quasiGreedyOne (n + r) < (β.shift j₀.1).quasiGreedyOne (m + r) →
      w m ++ InfiniteWord.infSlice ((β.shift j₀.1).quasiGreedyOne) m (r + 1) ∈
          ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions) ∧
        w n ++ InfiniteWord.infSlice ((β.shift j₀.1).quasiGreedyOne) m (r + 1) ∉
          ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions)) :
    ¬ β.betaSubshift.IsSofic := by
  have hmem_lang : ∀ {l : List β.Alphabet},
      l ∈ SymbolicDynamics.FullShift.prefixLanguage (β.betaSubshift : Set (ℕ → β.Alphabet)) ↔
        l.map Subtype.val ∈
          ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions) :=
    fun {_} ↦ by rw [hβ.prefixLanguage_betaSubshift_eq]; rfl
  let f : ℕ → Set (List β.Alphabet) := fun m ↦
    SymbolicDynamics.FullShift.followerSet (β.betaSubshift : Set (ℕ → β.Alphabet))
      (liftWord β (w m) (hw_alph m))
  have hdiff : ∀ {m n : ℕ} {z : List ℕ} (hz : ∀ d ∈ z, d ∈ β.alphabet),
      w m ++ z ∈
        ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions) →
      w n ++ z ∉
        ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions) →
      f m ≠ f n := by
    intro m n z hz hmz hnz heq
    have h1 : liftWord β z hz ∈ f m := by
      rw [SymbolicDynamics.FullShift.mem_followerSet_iff, hmem_lang, List.map_append,
        map_val_liftWord, map_val_liftWord]
      exact hmz
    have h2 : liftWord β z hz ∉ f n := by
      rw [SymbolicDynamics.FullShift.mem_followerSet_iff, hmem_lang, List.map_append,
        map_val_liftWord, map_val_liftWord]
      exact hnz
    exact h2 (heq ▸ h1)
  have hf_inj : Function.Injective f := by
    intro m n hfeq
    by_contra hmn
    obtain ⟨r, hmatch, hne_r⟩ := exists_first_diff_of_not_isEventuallyPeriodic hj₀_nper hmn
    rcases lt_or_gt_of_ne hne_r with hlt | hgt
    · obtain ⟨hnz, hmz⟩ := hdir n m r (fun k hk ↦ (hmatch k hk).symm) hlt
      exact hdiff (infSlice_quasiGreedyOne_mem_alphabet j₀.1 n (r + 1)) hnz hmz hfeq.symm
    · obtain ⟨hmz, hnz⟩ := hdir m n r hmatch hgt
      exact hdiff (infSlice_quasiGreedyOne_mem_alphabet j₀.1 m (r + 1)) hmz hnz hfeq
  have hsub : Set.range f ⊆
      SymbolicDynamics.FullShift.followerSetFamily (β.betaSubshift : Set (ℕ → β.Alphabet)) := by
    rintro _ ⟨m, rfl⟩
    exact SymbolicDynamics.FullShift.followerSet_mem_followerSetFamily
      (hmem_lang.2 (by rw [map_val_liftWord]; exact hw_pref m))
  rw [@SymbolicDynamics.FullShift.Subshift.isSofic_iff_finite_followerSetFamily
    β.Alphabet _ _ hβ.finite_alphabet_type β.betaSubshift]
  exact (Set.infinite_range_of_injective hf_inj).mono hsub

/-! ### Lexicographic sandwich and slice contradiction helpers -/

private lemma eq_prefix_of_toLex_le_of_le {a b c : ℕ → ℕ} {g : ℕ}
    (hab : toLex a ≤ toLex b) (hbc : toLex b ≤ toLex c) (hpre : ∀ j < g, a j = c j) :
    ∀ j < g, b j = c j := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hagree_ab : ∀ k < j, a k = b k := fun k hk ↦
      (hpre k (hk.trans hj)).trans (ih k hk (hk.trans hj)).symm
    have hagree_bc : ∀ k < j, b k = c k := fun k hk ↦ ih k hk (hk.trans hj)
    have h1 : a j ≤ b j := by
      by_contra hlt
      exact (toLex_lt_iff.2 ⟨j, fun k hk ↦ (hagree_ab k hk).symm, by omega⟩).not_ge hab
    have h2 : b j ≤ c j := by
      by_contra hlt
      exact (toLex_lt_iff.2 ⟨j, fun k hk ↦ (hagree_bc k hk).symm, by omega⟩).not_ge hbc
    rw [hpre j hj] at h1
    exact le_antisymm h2 h1

private lemma false_of_mem_greedyExpansions_of_pref_slice {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) {i_nat : ℕ} {j₀ : Fin p}
    {a : ℕ → ℕ} (ha : a ∈ (β.shift i_nat).greedyExpansions) (pref : List ℕ) {m n r : ℕ}
    (hmatch : ∀ k < r, (β.shift j₀.1).quasiGreedyOne (m + k) =
      (β.shift j₀.1).quasiGreedyOne (n + k))
    (hlt_r : (β.shift j₀.1).quasiGreedyOne (n + r) <
      (β.shift j₀.1).quasiGreedyOne (m + r))
    (ha_slice : SymbolicDynamics.FullShift.prefixWord a
      ((pref ++ InfiniteWord.infSlice ((β.shift j₀.1).quasiGreedyOne) 0 n) ++
        InfiniteWord.infSlice ((β.shift j₀.1).quasiGreedyOne) m (r + 1)).length =
      (pref ++ InfiniteWord.infSlice ((β.shift j₀.1).quasiGreedyOne) 0 n) ++
        InfiniteWord.infSlice ((β.shift j₀.1).quasiGreedyOne) m (r + 1))
    (hle_sh : toLex ((β.shift ((i_nat + pref.length) % p)).quasiGreedyOne) ≤
      toLex ((β.shift j₀.1).quasiGreedyOne)) :
    False := by
  let t : ℕ → ℕ := (β.shift j₀.1).quasiGreedyOne
  have ha_lt :=
    (β.shift i_nat).mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.1 ha pref.length
  rw [shift_shift, hβ.shift_mod (i_nat + pref.length)] at ha_lt
  have ha_val : ∀ k < n + (r + 1), a (pref.length + k) =
      if k < n then t k else t (m + (k - n)) := fun k hk ↦ by
    have hk_len : pref.length + k <
        ((pref ++ InfiniteWord.infSlice t 0 n) ++
          InfiniteWord.infSlice t m (r + 1)).length := by
      simp only [List.length_append, InfiniteWord.length_infSlice]; omega
    have h1 := getElem_of_prefixWord_eq ha_slice (pref.length + k) hk_len
    split_ifs with hkn
    · rw [List.getElem_append_left
          (by simp only [List.length_append, InfiniteWord.length_infSlice]; omega),
        List.getElem_append_right (Nat.le_add_right _ _)] at h1
      simpa [InfiniteWord.getElem_infSlice] using h1
    · rw [List.getElem_append_right
          (by simp only [List.length_append, InfiniteWord.length_infSlice]; omega)] at h1
      rw [InfiniteWord.getElem_infSlice] at h1
      simp only [List.length_append, InfiniteWord.length_infSlice] at h1
      rwa [show pref.length + k - (pref.length + n) = k - n by omega] at h1
  have hlt_a : toLex t < toLex (SymbolicDynamics.FullShift.shift pref.length a) := by
    refine toLex_lt_iff.2 ⟨n + r, fun k hk ↦ ?_, ?_⟩
    · rw [SymbolicDynamics.FullShift.shift_apply, ha_val k (by omega)]
      split_ifs with hkn
      · rfl
      · exact ((hmatch (k - n) (by omega)).trans (by rw [show n + (k - n) = k by omega])).symm
    · rw [SymbolicDynamics.FullShift.shift_apply, ha_val (n + r) (by omega)]
      split_ifs with hnr
      · omega
      · simpa [Nat.add_sub_cancel_left] using hlt_r
  exact not_lt_of_ge hle_sh (hlt_a.trans ha_lt)

/-! ### Case `q' = 0`: `d_{β^{(j₀)}}^*(1)` is lexicographically maximal among shifts -/

private lemma not_isSofic_case_zero {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p)
    (j₀ : Fin p)
    (hj₀_nper : ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic
      ((β.shift j₀.1).quasiGreedyOne))
    (hle : ∀ i : Fin p, toLex ((β.shift i.1).quasiGreedyOne) ≤
      toLex ((β.shift j₀.1).quasiGreedyOne)) :
    ¬ β.betaSubshift.IsSofic := by
  let t : ℕ → ℕ := (β.shift j₀.1).quasiGreedyOne
  let w : ℕ → List ℕ := fun m ↦ InfiniteWord.infSlice t 0 m
  have hw_pref : ∀ m : ℕ,
      w m ∈ ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions) :=
    fun m ↦ Set.mem_iUnion.2 ⟨j₀.1, Set.mem_iUnion.2 ⟨j₀.2,
      (β.shift j₀.1).infSlice_quasiGreedyOne_mem_prefixLanguage_greedyExpansions m⟩⟩
  refine not_isSofic_of_directed_words hβ j₀ hj₀_nper w
    (fun m ↦ infSlice_quasiGreedyOne_mem_alphabet j₀.1 0 m) hw_pref fun m n r hmatch hlt_r ↦ ?_
  refine ⟨?_, ?_⟩
  · refine Set.mem_iUnion.2 ⟨j₀.1, Set.mem_iUnion.2 ⟨j₀.2, ?_⟩⟩
    have hadd := (InfiniteWord.infSlice_add t 0 m (r + 1)).symm
    rw [Nat.zero_add] at hadd
    dsimp only [w]; rw [hadd]
    exact (β.shift j₀.1).infSlice_quasiGreedyOne_mem_prefixLanguage_greedyExpansions (m + (r + 1))
  · intro hmem
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨i, hi_lt, ha_mem⟩ := hmem
    obtain ⟨a, ha, ha_slice⟩ := SymbolicDynamics.FullShift.mem_prefixLanguage_iff.1 ha_mem
    have hle_sh : toLex ((β.shift ((i + ([] : List ℕ).length) % p)).quasiGreedyOne) ≤ toLex t := by
      rw [List.length_nil, Nat.add_zero, Nat.mod_eq_of_lt hi_lt]
      exact hle ⟨i, hi_lt⟩
    exact false_of_mem_greedyExpansions_of_pref_slice hβ ha [] hmatch hlt_r
      (by simpa [w] using ha_slice) hle_sh

/-! ### Case `q' ≥ 1`: block construction and permutation argument -/

private lemma prependWord_XWords_append_zeros_mem_greedyExpansions {β : CantorRealBase}
    {e L d : ℕ} {u : List ℕ} {b : ℕ → ℕ} (hL : 1 ≤ L)
    (hu : u ∈ (β.shift e).XWords L) (hb : b ∈ (β.shift (e + L + d)).greedyExpansions) :
    PiNat.prependWord (u ++ List.replicate d 0) b ∈ (β.shift e).greedyExpansions := by
  rw [PiNat.prependWord_append]
  refine (β.shift e).mem_greedyExpansions_iff_XWords_cons.2 ⟨L, hL, u, hu, _, ?_, rfl⟩
  rw [shift_shift]
  rw [← shift_shift] at hb
  exact (β.shift (e + L)).prepend_zeros_mem_greedyExpansions hb

private lemma infSlice_append_replicate_zero_mem_XWords {β : CantorRealBase}
    {e g c : ℕ} (hg : 1 ≤ g) (hc : 1 ≤ c)
    (hmin : ∀ k : ℕ, g ≤ k → k < g - 1 + c → (β.shift e).quasiGreedyOne k = 0)
    (hpos : 0 < (β.shift e).quasiGreedyOne (g - 1 + c)) :
    InfiniteWord.infSlice ((β.shift e).quasiGreedyOne) 0 g ++ List.replicate c 0 ∈
      (β.shift e).XWords (g + c) := by
  refine mem_XWords_iff.2 ⟨0, by omega, ?_, ?_⟩
  · simpa [show g + c - 1 = g - 1 + c by omega] using hpos
  · rw [show c = (c - 1) + 1 by omega, List.replicate_add (c - 1) 1 0, ← List.append_assoc]
    congr 1
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    have hj' : j < g + (c - 1) := by simpa using hj
    rw [InfiniteWord.getElem_infSlice, Nat.zero_add]
    rcases lt_or_ge j g with hjg | hgj
    · rw [List.getElem_append_left (by simp [hjg]), InfiniteWord.getElem_infSlice, Nat.zero_add]
    · rw [List.getElem_append_right (by simp [hgj]), List.getElem_replicate]
      exact (hmin j hgj (by omega)).symm

private def blockWord (p g N : ℕ) (seq : ℕ → ℕ) (x y : Fin p) : List ℕ :=
  InfiniteWord.infSlice seq 0 g ++ List.replicate (p * (2 * N + 1) + y.1 - (g + x.1)) 0

private lemma blockWord_mem_alphabet {β : CantorRealBase} {p g N : ℕ} {seq : ℕ → ℕ}
    (hseq : ∀ k, seq k ∈ β.alphabet) (x y : Fin p) :
    ∀ d ∈ blockWord p g N seq x y, d ∈ β.alphabet := by
  intro d hd
  rcases List.mem_append.1 hd with hd1 | hd2
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hd1
    rw [InfiniteWord.getElem_infSlice]
    exact hseq (0 + k)
  · rw [List.mem_replicate.1 hd2 |>.2]
    exact β.zero_mem_alphabet

private lemma le_block_bound {p g N : ℕ} (hgN : g ≤ p * N) (x y : Fin p) :
    g + x.1 ≤ p * (2 * N + 1) + y.1 := by
  have hx := x.2
  have hmul : p * N + p ≤ p * (2 * N + 1) := by rw [Nat.mul_add, Nat.mul_one]; nlinarith
  omega

private lemma length_blockWord {p g N : ℕ} {seq : ℕ → ℕ} (hgN : g ≤ p * N) (x y : Fin p) :
    (blockWord p g N seq x y).length = p * (2 * N + 1) + y.1 - x.1 ∧
      x.1 + (blockWord p g N seq x y).length = p * (2 * N + 1) + y.1 := by
  have hle := le_block_bound hgN x y
  have hlen : (blockWord p g N seq x y).length = g + (p * (2 * N + 1) + y.1 - (g + x.1)) := by
    simp [blockWord]
  omega

private lemma blockWord_getElem?_lt {p g N : ℕ} {seq : ℕ → ℕ}
    (x y : Fin p) {k : ℕ} (hk : k < g) :
    (blockWord p g N seq x y)[k]? = some (seq k) := by
  have hk_len : k < (InfiniteWord.infSlice seq 0 g).length := by simpa using hk
  dsimp only [blockWord]
  rw [List.getElem?_append_left hk_len, List.getElem?_eq_getElem hk_len,
    InfiniteWord.getElem_infSlice, Nat.zero_add]

private lemma prependWord_blockWord_mem_greedyExpansions {β : CantorRealBase} {p g N c : ℕ}
    (hβ : β.IsAlternate p) (hg : 1 ≤ g) (hc : 1 ≤ c) (hgN : g ≤ p * N) (hcN : c ≤ p * N)
    {seq : ℕ → ℕ} {x y : Fin p} (hx_eq : (β.shift x.1).quasiGreedyOne = seq)
    (hmin : ∀ k : ℕ, g ≤ k → k < g - 1 + c → seq k = 0)
    (hpos : 0 < seq (g - 1 + c))
    {b : ℕ → ℕ} (hb : b ∈ (β.shift y.1).greedyExpansions) :
    PiNat.prependWord (blockWord p g N seq x y) b ∈ (β.shift x.1).greedyExpansions := by
  have hbound : g + c + x.1 ≤ p * (2 * N + 1) + y.1 := by
    have hx := x.2
    have hmul : p * N + p * N + p = p * (2 * N + 1) := by ring
    omega
  let d := p * (2 * N + 1) + y.1 - (g + x.1) - c
  have hd_eq : c + d = p * (2 * N + 1) + y.1 - (g + x.1) := by dsimp only [d]; omega
  have hsplit : blockWord p g N seq x y =
      (InfiniteWord.infSlice ((β.shift x.1).quasiGreedyOne) 0 g ++ List.replicate c 0) ++
        List.replicate d 0 := by
    dsimp only [blockWord]
    rw [hx_eq, List.append_assoc, ← List.replicate_add, hd_eq]
  have hX : InfiniteWord.infSlice ((β.shift x.1).quasiGreedyOne) 0 g ++ List.replicate c 0 ∈
      (β.shift x.1).XWords (g + c) := by
    refine infSlice_append_replicate_zero_mem_XWords hg hc ?_ ?_
    · intro k hgk hklt; rw [hx_eq]; exact hmin k hgk hklt
    · rw [hx_eq]; exact hpos
  have hmod : (x.1 + (g + c) + d) % p = y.1 % p := by
    have heq : x.1 + (g + c) + d = p * (2 * N + 1) + y.1 := by dsimp only [d]; omega
    rw [heq, Nat.mul_add_mod]
  have hb' : b ∈ (β.shift (x.1 + (g + c) + d)).greedyExpansions := by
    rwa [hβ.shift_eq_of_mod_eq hmod]
  rw [hsplit]
  exact prependWord_XWords_append_zeros_mem_greedyExpansions (by omega) hX hb'

private def buildPrefix {p q' : ℕ} (g N : ℕ) (u : Fin q' → (ℕ → ℕ)) (tgt : Fin p) :
    List (Fin q' × Fin p) → List ℕ
  | [] => []
  | [(s, x)] => blockWord p g N (u s) x tgt
  | (s, x) :: (s', x') :: rest =>
    blockWord p g N (u s) x x' ++ buildPrefix g N u tgt ((s', x') :: rest)

private lemma buildPrefix_mem_alphabet {β : CantorRealBase} {p q' : ℕ} (g N : ℕ)
    {u : Fin q' → (ℕ → ℕ)} (hu_alph : ∀ s k, u s k ∈ β.alphabet) (tgt : Fin p)
    (L : List (Fin q' × Fin p)) :
    ∀ d ∈ buildPrefix g N u tgt L, d ∈ β.alphabet := by
  match L with
  | [] => intro d hd; simp [buildPrefix] at hd
  | [(s, x)] => exact blockWord_mem_alphabet (hu_alph s) x tgt
  | (s, x) :: (s', x') :: rest =>
    intro d hd
    rw [buildPrefix] at hd
    rcases List.mem_append.1 hd with hd1 | hd2
    · exact blockWord_mem_alphabet (hu_alph s) x x' d hd1
    · exact buildPrefix_mem_alphabet g N hu_alph tgt ((s', x') :: rest) d hd2

private lemma mod_length_buildPrefix {p q' : ℕ} (g N : ℕ) (hgN : g ≤ p * N)
    (u : Fin q' → (ℕ → ℕ)) (tgt : Fin p) (s₀ : Fin q') (x₀ : Fin p)
    (rest : List (Fin q' × Fin p)) :
    (x₀.1 + (buildPrefix g N u tgt ((s₀, x₀) :: rest)).length) % p = tgt.1 := by
  match rest with
  | [] =>
    rw [buildPrefix, (length_blockWord (seq := u s₀) hgN x₀ tgt).2, Nat.mul_add_mod,
      Nat.mod_eq_of_lt tgt.2]
  | (s₁, x₁) :: rest' =>
    rw [buildPrefix, List.length_append, ← Nat.add_assoc,
      (length_blockWord (seq := u s₀) hgN x₀ x₁).2, Nat.add_assoc, Nat.mul_add_mod]
    exact mod_length_buildPrefix g N hgN u tgt s₁ x₁ rest'

private lemma prependWord_buildPrefix_mem_greedyExpansions {β : CantorRealBase} {p q' : ℕ}
    (hβ : β.IsAlternate p) (g N : ℕ) (hg : 1 ≤ g) (hgN : g ≤ p * N)
    (u : Fin q' → (ℕ → ℕ)) (C : Fin q' → ℕ)
    (hC_pos : ∀ s, 1 ≤ C s) (hC_N : ∀ s, C s ≤ p * N)
    (hmin : ∀ s k, g ≤ k → k < g - 1 + C s → u s k = 0)
    (hpos : ∀ s, 0 < u s (g - 1 + C s))
    (tgt : Fin p) (s₀ : Fin q') (x₀ : Fin p) (rest : List (Fin q' × Fin p))
    (hmatch : ∀ pair ∈ (s₀, x₀) :: rest, (β.shift pair.2.1).quasiGreedyOne = u pair.1)
    {b : ℕ → ℕ} (hb : b ∈ (β.shift tgt.1).greedyExpansions) :
    PiNat.prependWord (buildPrefix g N u tgt ((s₀, x₀) :: rest)) b ∈
      (β.shift x₀.1).greedyExpansions := by
  match rest with
  | [] =>
    rw [buildPrefix]
    exact prependWord_blockWord_mem_greedyExpansions hβ hg (hC_pos s₀) hgN (hC_N s₀)
      (hmatch (s₀, x₀) (List.mem_cons_self)) (hmin s₀) (hpos s₀) hb
  | (s₁, x₁) :: rest' =>
    rw [buildPrefix, PiNat.prependWord_append]
    have hih := prependWord_buildPrefix_mem_greedyExpansions hβ g N hg hgN u C hC_pos hC_N hmin
      hpos tgt s₁ x₁ rest' (fun pair hp ↦ hmatch pair (List.mem_cons_of_mem _ hp)) hb
    exact prependWord_blockWord_mem_greedyExpansions hβ hg (hC_pos s₀) hgN (hC_N s₀)
      (hmatch (s₀, x₀) (List.mem_cons_self)) (hmin s₀) (hpos s₀) hih

private lemma exists_occurrence_in_buildPrefix {p q' : ℕ} (g N : ℕ) (hgN : g ≤ p * N)
    (u : Fin q' → (ℕ → ℕ)) (tgt : Fin p) (s₀ : Fin q') (x₀ : Fin p)
    (rest : List (Fin q' × Fin p)) :
    ∀ pair ∈ (s₀, x₀) :: rest, ∃ pos : ℕ,
      pos + g ≤ (buildPrefix g N u tgt ((s₀, x₀) :: rest)).length ∧
      (x₀.1 + pos) % p = pair.2.1 ∧
      ∀ k : ℕ, k < g →
        (buildPrefix g N u tgt ((s₀, x₀) :: rest))[pos + k]? = some (u pair.1 k) := by
  match rest with
  | [] =>
    intro pair hp
    rw [List.mem_singleton] at hp
    subst hp
    have hlen := (length_blockWord (seq := u s₀) hgN x₀ tgt).1
    have hle := le_block_bound hgN x₀ tgt
    refine ⟨0, ?_, by simp [Nat.mod_eq_of_lt x₀.2], fun k hk ↦ ?_⟩
    · rw [buildPrefix]; omega
    · rw [buildPrefix, Nat.zero_add]
      exact blockWord_getElem?_lt x₀ tgt hk
  | (s₁, x₁) :: rest' =>
    intro pair hp
    have hlen₀ := (length_blockWord (seq := u s₀) hgN x₀ x₁).1
    have hle₀ := le_block_bound hgN x₀ x₁
    rcases List.mem_cons.1 hp with rfl | hp_tail
    · refine ⟨0, ?_, by simp [Nat.mod_eq_of_lt x₀.2], fun k hk ↦ ?_⟩
      · rw [buildPrefix, List.length_append]; omega
      · rw [buildPrefix, Nat.zero_add, List.getElem?_append_left (by omega)]
        exact blockWord_getElem?_lt x₀ x₁ hk
    · obtain ⟨pos₁, hpos₁_le, hpos₁_mod, hpos₁_get⟩ :=
        exists_occurrence_in_buildPrefix g N hgN u tgt s₁ x₁ rest' pair hp_tail
      let len₀ := (blockWord p g N (u s₀) x₀ x₁).length
      refine ⟨len₀ + pos₁, ?_, ?_, fun k hk ↦ ?_⟩
      · rw [buildPrefix, List.length_append]; dsimp only [len₀]; omega
      · rw [← Nat.add_assoc, (length_blockWord (seq := u s₀) hgN x₀ x₁).2, Nat.add_assoc,
          Nat.mul_add_mod]
        exact hpos₁_mod
      · rw [buildPrefix, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right len₀ _),
          Nat.add_sub_cancel_left]
        exact hpos₁_get k hk

private lemma not_isSofic_case_pos {β : CantorRealBase} {p q' : ℕ} (hβ : β.IsAlternate p)
    (hq' : 0 < q') (j₀ : Fin p)
    (hj₀_nper : ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic
      ((β.shift j₀.1).quasiGreedyOne))
    (u : Fin q' → (ℕ → ℕ))
    (hu_anti : StrictAnti (fun s : Fin q' ↦ toLex (u s)))
    (hu_gt : ∀ s : Fin q', toLex ((β.shift j₀.1).quasiGreedyOne) < toLex (u s))
    (hu_hit : ∀ s : Fin q', ∃ i : Fin p, (β.shift i.1).quasiGreedyOne = u s)
    (hu_cover : ∀ i : Fin p,
      toLex ((β.shift j₀.1).quasiGreedyOne) < toLex ((β.shift i.1).quasiGreedyOne) →
      ∃ s : Fin q', (β.shift i.1).quasiGreedyOne = u s) :
    ¬ β.betaSubshift.IsSofic := by
  classical
  let t : Fin p → (ℕ → ℕ) := fun i ↦ (β.shift i.1).quasiGreedyOne
  let G_fin : Fin q' → Finset (Fin p) := fun s ↦ Finset.univ.filter (fun i ↦ t i = u s)
  have hG_mem : ∀ s i, i ∈ G_fin s ↔ t i = u s := fun s i ↦ by simp [G_fin]
  let sepLen : Fin p × Fin p → ℕ := fun x ↦
    if h : t x.1 ≠ t x.2 then Nat.find (Function.ne_iff.1 h) + 1 else 1
  let g : ℕ := max 1 (Finset.univ.sup sepLen)
  have hg_pos : 1 ≤ g := le_max_left 1 _
  have hg_sep : ∀ i₁ i₂ : Fin p, (∀ k < g, t i₁ k = t i₂ k) → t i₁ = t i₂ := by
    intro i₁ i₂ hpre
    by_contra hne
    let k := Nat.find (Function.ne_iff.1 hne)
    have hk_lt : k < g := by
      have hk1 : k < sepLen (i₁, i₂) := by
        dsimp only [sepLen]
        split_ifs with h
        · exact Nat.lt_succ_self _
        · exact absurd hne h
      exact lt_of_lt_of_le hk1 (le_trans (Finset.le_sup (Finset.mem_univ (i₁, i₂)))
        (le_max_right 1 _))
    exact Nat.find_spec (Function.ne_iff.1 hne) (hpre k hk_lt)
  have hC_ex : ∀ s : Fin q', ∃ c : ℕ, 1 ≤ c ∧ 0 < u s (g - 1 + c) := by
    intro s
    obtain ⟨rep, hrep⟩ := hu_hit s
    have hinf :=
      isInfiniteWord_iff_forall_exists_pos.1 (β.shift rep.1).isInfiniteWord_quasiGreedyOne
    obtain ⟨n, hn_ge, hn_pos⟩ := hinf g
    refine ⟨n - (g - 1), by omega, ?_⟩
    rw [← hrep, show g - 1 + (n - (g - 1)) = n by omega]
    exact hn_pos
  let C : Fin q' → ℕ := fun s ↦ Nat.find (hC_ex s)
  have hC_pos : ∀ s, 1 ≤ C s := fun s ↦ (Nat.find_spec (hC_ex s)).1
  have hC_gt : ∀ s, 0 < u s (g - 1 + C s) := fun s ↦ (Nat.find_spec (hC_ex s)).2
  have hC_min : ∀ s k, g ≤ k → k < g - 1 + C s → u s k = 0 := by
    intro s k hgk hk_lt
    have hk1 : 1 ≤ k - (g - 1) := by omega
    have hk2 : k - (g - 1) < C s := by omega
    have hnot := Nat.find_min (hC_ex s) hk2
    push Not at hnot
    have hle0 := hnot hk1
    rw [show g - 1 + (k - (g - 1)) = k by omega] at hle0
    omega
  let N : ℕ := max 1 (max g (Finset.univ.sup C) + 1)
  have hle_pN : ∀ x, x ≤ max g (Finset.univ.sup C) → x ≤ p * N := fun x hx ↦
    ((hx.trans (Nat.le_succ _)).trans (le_max_right _ _)).trans (Nat.le_mul_of_pos_left N hβ.pos)
  have hgN : g ≤ p * N := hle_pN g (le_max_left _ _)
  have hCN : ∀ s, C s ≤ p * N := fun s ↦
    hle_pN (C s) ((Finset.le_sup (Finset.mem_univ s)).trans (le_max_right _ _))
  let seqPairs : List (Fin q' × Fin p) :=
    (List.finRange q').flatMap fun s ↦ ((G_fin s).sort (· ≤ ·)).map fun x ↦ (s, x)
  have hseq_mem : ∀ s : Fin q', ∀ x : Fin p, x ∈ G_fin s → (s, x) ∈ seqPairs := by
    intro s x hx
    refine List.mem_flatMap.2 ⟨s, List.mem_finRange s, List.mem_map.2 ⟨x, ?_, rfl⟩⟩
    exact (Finset.mem_sort (· ≤ ·)).2 hx
  have hseq_match : ∀ pair ∈ seqPairs, t pair.2 = u pair.1 := by
    rintro ⟨s, x⟩ hmem
    obtain ⟨s', _, hmem'⟩ := List.mem_flatMap.1 hmem
    obtain ⟨x', hx', heq⟩ := List.mem_map.1 hmem'
    have hxG : x' ∈ G_fin s' := (Finset.mem_sort (· ≤ ·)).1 hx'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact (hG_mem s' x').1 hxG
  have hseq_ne : seqPairs ≠ [] := by
    obtain ⟨x0, hx0⟩ := hu_hit ⟨0, hq'⟩
    exact List.ne_nil_of_mem (hseq_mem ⟨0, hq'⟩ x0 ((hG_mem ⟨0, hq'⟩ x0).2 hx0))
  obtain ⟨⟨s₀, x₀⟩, rest, hseq_cons⟩ := List.exists_cons_of_ne_nil hseq_ne
  let pref : List ℕ := buildPrefix g N u j₀ seqPairs
  have hpref_eq : pref = buildPrefix g N u j₀ ((s₀, x₀) :: rest) := by
    simp only [pref, hseq_cons]
  have hpref_alph : ∀ d ∈ pref, d ∈ β.alphabet := by
    refine buildPrefix_mem_alphabet g N (fun s k ↦ ?_) j₀ seqPairs
    obtain ⟨rep, hrep⟩ := hu_hit s
    rw [← hrep]
    exact β.shift_alphabet_subset rep.1 ((β.shift rep.1).quasiGreedyOne_mem_alphabet k)
  have hpref_mod : (x₀.1 + pref.length) % p = j₀.1 := by
    rw [hpref_eq]
    exact mod_length_buildPrefix g N hgN u j₀ s₀ x₀ rest
  have hpref_ext : ∀ k : ℕ,
      pref ++ InfiniteWord.infSlice (t j₀) 0 k ∈
        ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions) := by
    intro k
    refine Set.mem_iUnion.2 ⟨x₀.1, Set.mem_iUnion.2 ⟨x₀.2, ?_⟩⟩
    obtain ⟨a, ha, ha_slice⟩ := SymbolicDynamics.FullShift.mem_prefixLanguage_iff.1
      ((β.shift j₀.1).infSlice_quasiGreedyOne_mem_prefixLanguage_greedyExpansions k)
    let b := PiNat.prependWord pref a
    have hb_mem : b ∈ (β.shift x₀.1).greedyExpansions := by
      dsimp only [b]; rw [hpref_eq]
      exact prependWord_buildPrefix_mem_greedyExpansions hβ g N hg_pos hgN u C hC_pos hCN
        hC_min hC_gt j₀ s₀ x₀ rest (fun pair hp ↦ hseq_match pair (hseq_cons ▸ hp)) ha
    refine SymbolicDynamics.FullShift.mem_prefixLanguage_iff.2
      ⟨b, hb_mem, List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
    have hj' : j < pref.length + k := by simpa using hj
    rw [SymbolicDynamics.FullShift.getElem_prefixWord _ _ _ hj]
    rcases lt_or_ge j pref.length with hjp | hpj
    · dsimp only [b]; rw [PiNat.prependWord_apply_of_lt hjp, List.getElem_append_left hjp]
    · dsimp only [b]; rw [PiNat.prependWord_apply_of_le hpj, List.getElem_append_right hpj]
      have hjk : j - pref.length <
          (InfiniteWord.infSlice ((β.shift j₀.1).quasiGreedyOne) 0 k).length := by
        simp; omega
      simpa using getElem_of_prefixWord_eq ha_slice (j - pref.length) hjk
  let w : ℕ → List ℕ := fun m ↦ pref ++ InfiniteWord.infSlice (t j₀) 0 m
  have hw_alph : ∀ m : ℕ, ∀ d ∈ w m, d ∈ β.alphabet := fun m d hd ↦ by
    rcases List.mem_append.1 hd with hd1 | hd2
    · exact hpref_alph d hd1
    · exact infSlice_quasiGreedyOne_mem_alphabet j₀.1 0 m d hd2
  have hdir : ∀ m n r : ℕ,
      (∀ k < r, t j₀ (m + k) = t j₀ (n + k)) → t j₀ (n + r) < t j₀ (m + r) →
      w m ++ InfiniteWord.infSlice (t j₀) m (r + 1) ∈
          ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions) ∧
        w n ++ InfiniteWord.infSlice (t j₀) m (r + 1) ∉
          ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions) := by
    intro m n r hmatch hlt_r
    refine ⟨?_, ?_⟩
    · have hadd := (InfiniteWord.infSlice_add (t j₀) 0 m (r + 1)).symm
      rw [Nat.zero_add] at hadd
      dsimp only [w]; rw [List.append_assoc, hadd]
      exact hpref_ext (m + (r + 1))
    · intro hmem
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨i, hi_lt, ha_mem⟩ := hmem
      obtain ⟨a, ha, ha_slice⟩ := SymbolicDynamics.FullShift.mem_prefixLanguage_iff.1 ha_mem
      let ψ : Fin p → Fin p := fun x ↦ ⟨(i + (p - x₀.1) + x.1) % p, Nat.mod_lt _ hβ.pos⟩
      have hψ_inj : Function.Injective ψ := by
        intro x y hxy
        have hmod : (i + (p - x₀.1) + x.1) % p = (i + (p - x₀.1) + y.1) % p :=
          congrArg Fin.val hxy
        let c := i + (p - x₀.1)
        have hsum : (p - c % p + c) % p = 0 := by
          have := Nat.div_add_mod c p
          have := Nat.mod_lt c hβ.pos
          rw [show p - c % p + c = p * (c / p) + p by omega, Nat.mul_add_mod, Nat.mod_self]
        have hstep : ∀ z : Fin p, (p - c % p + (c + z.1)) % p = z.1 := fun z ↦ by
          rw [← Nat.add_assoc, Nat.add_mod, hsum, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt z.2]
        exact Fin.ext (by rw [← hstep x, ← hstep y]; simp [c, Nat.add_mod, hmod])
      have hψ_pos : ∀ {pos : ℕ} {x : Fin p}, (x₀.1 + pos) % p = x.1 →
          (i + pos) % p = (ψ x).1 := by
        intro pos x hpos
        dsimp only [ψ]
        have hx0 : x₀.1 < p := x₀.2
        calc (i + pos) % p = (i + p + pos) % p := by rw [Nat.add_right_comm, Nat.add_mod_right]
          _ = (i + (p - x₀.1) + (x₀.1 + pos)) % p := by congr 1; omega
          _ = ((i + (p - x₀.1)) % p + (x₀.1 + pos) % p) % p := Nat.add_mod _ _ p
          _ = ((i + (p - x₀.1)) % p + x.1 % p) % p := by rw [hpos, Nat.mod_eq_of_lt x.2]
          _ = (i + (p - x₀.1) + x.1) % p := (Nat.add_mod _ _ p).symm
      have hocc_le : ∀ {s : Fin q'} {pos : ℕ}, pos + g ≤ pref.length →
          (∀ k < g, pref[pos + k]? = some (u s k)) →
          ∃ s' ≤ s, ⟨(i + pos) % p, Nat.mod_lt _ hβ.pos⟩ ∈ G_fin s' := by
        intro s pos hpos_le hpos_get
        let i' : Fin p := ⟨(i + pos) % p, Nat.mod_lt _ hβ.pos⟩
        have ha_lt := (β.shift i).mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.1 ha pos
        have hsh_eq : (β.shift i).shift pos = β.shift i'.1 := by
          rw [shift_shift, hβ.shift_mod (i + pos)]
        rw [hsh_eq] at ha_lt
        have ha_pre : ∀ k < g, SymbolicDynamics.FullShift.shift pos a k = u s k := fun k hk ↦ by
          rw [SymbolicDynamics.FullShift.shift_apply]
          have hlen_lt : pos + k < (w n ++ InfiniteWord.infSlice (t j₀) m (r + 1)).length := by
            simp only [w, List.length_append, InfiniteWord.length_infSlice]; omega
          have h1 := getElem_of_prefixWord_eq ha_slice (pos + k) hlen_lt
          have hpk : pos + k < pref.length := by omega
          rw [List.getElem_append_left (by simp only [w, List.length_append]; omega),
            List.getElem_append_left hpk] at h1
          have h2 := hpos_get k hk
          rw [List.getElem?_eq_getElem hpk] at h2
          exact h1.trans (Option.some.inj h2)
        have hle_u : toLex (u s) ≤ toLex (t i') := by
          by_contra hlt_u
          rw [not_le] at hlt_u
          have hpre_i' : ∀ k < g, t i' k = u s k :=
            eq_prefix_of_toLex_le_of_le (ha_lt.le) (hlt_u.le) ha_pre
          obtain ⟨rep, hrep⟩ := hu_hit s
          have hrep' : t rep = u s := hrep
          have hti : t i' = u s := (hg_sep i' rep fun k hk ↦ by
            rw [hpre_i' k hk, hrep']).trans hrep'
          rw [hti] at hlt_u
          exact lt_irrefl _ hlt_u
        have hlt_j : toLex (t j₀) < toLex (t i') := (hu_gt s).trans_le hle_u
        obtain ⟨s', hs'⟩ := hu_cover i' hlt_j
        have hs'' : t i' = u s' := hs'
        have hs'_le : s' ≤ s := by
          by_contra hlt_s
          rw [not_le] at hlt_s
          exact not_lt_of_ge hle_u (by rw [hs'']; exact hu_anti hlt_s)
        exact ⟨s', hs'_le, (hG_mem s' i').2 hs'⟩
      have hG_inv : ∀ s_nat : ℕ, (hs : s_nat < q') →
          (G_fin ⟨s_nat, hs⟩).image ψ = G_fin ⟨s_nat, hs⟩ := by
        intro s_nat
        induction s_nat using Nat.strong_induction_on with
        | ind s_nat ih =>
          intro hs
          let s : Fin q' := ⟨s_nat, hs⟩
          have hsub : (G_fin s).image ψ ⊆ G_fin s := by
            intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
            have hx_seq : (s, x) ∈ seqPairs := hseq_mem s x hx
            rw [hseq_cons] at hx_seq
            obtain ⟨pos, hpos_le, hpos_mod, hpos_get⟩ :=
              exists_occurrence_in_buildPrefix g N hgN u j₀ s₀ x₀ rest (s, x) hx_seq
            rw [← hpref_eq] at hpos_le hpos_get
            obtain ⟨s', hs'_le, hmem'⟩ := hocc_le hpos_le hpos_get
            have hψ_eq : ⟨(i + pos) % p, Nat.mod_lt _ hβ.pos⟩ = ψ x :=
              Fin.ext (hψ_pos hpos_mod)
            rw [hψ_eq] at hmem'
            rcases eq_or_lt_of_le hs'_le with rfl | hs'_lt
            · exact hmem'
            · exfalso
              have hinv' := ih s'.1 hs'_lt s'.2
              have hmem'' : ψ x ∈ (G_fin s').image ψ := by
                simpa only [Fin.eta] using hinv'.symm ▸ hmem'
              obtain ⟨z, hz, hz_eq⟩ := Finset.mem_image.1 hmem''
              have hzx : z = x := hψ_inj hz_eq
              rw [hzx] at hz
              have h1 : t x = u s := (hG_mem s x).1 hx
              have h2 : t x = u s' := (hG_mem s' x).1 hz
              exact (hu_anti hs'_lt).ne (congrArg toLex (h1.symm.trans h2))
          exact Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_image_of_injective _ hψ_inj])
      have hnot_gt : ¬ toLex (t j₀) < toLex (t (ψ j₀)) := by
        intro hgt
        obtain ⟨s, hs⟩ := hu_cover (ψ j₀) hgt
        have hmem : ψ j₀ ∈ G_fin s := (hG_mem s (ψ j₀)).2 hs
        have hinv := hG_inv s.1 s.2
        have hmem' : ψ j₀ ∈ (G_fin s).image ψ := by
          simpa only [Fin.eta] using hinv.symm ▸ hmem
        obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.1 hmem'
        have hyj : y = j₀ := hψ_inj hy_eq
        rw [hyj] at hy
        exact (hu_gt s).ne ((hG_mem s j₀).1 hy)
      have hle_ψ : toLex (t (ψ j₀)) ≤ toLex (t j₀) := not_lt.1 hnot_gt
      have hle_sh : toLex ((β.shift ((i + pref.length) % p)).quasiGreedyOne) ≤ toLex (t j₀) := by
        rwa [hψ_pos hpref_mod]
      exact false_of_mem_greedyExpansions_of_pref_slice hβ ha pref hmatch hlt_r ha_slice hle_sh
  exact not_isSofic_of_directed_words hβ j₀ hj₀_nper w hw_alph hpref_ext hdir

/-! ### Necessity direction and full soficity theorem (Theorem L1186–1188) -/

/-- Necessity half of Theorem (L1186–1188): if some shifted quasi-greedy expansion
`d_{β^{(j₀)}}^*(1)` (`j₀ < p`) is not ultimately periodic, then `β.betaSubshift` is not sofic. -/
theorem IsAlternate.not_isSofic_of_exists_not_isEventuallyPeriodic {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p)
    (hnper : ∃ j₀ < p, ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic
      ((β.shift j₀).quasiGreedyOne)) :
    ¬ β.betaSubshift.IsSofic := by
  classical
  obtain ⟨j₀_nat, hj₀_lt, hj₀_nper⟩ := hnper
  let j₀ : Fin p := ⟨j₀_nat, hj₀_lt⟩
  let t : Fin p → (ℕ → ℕ) := fun i ↦ (β.shift i.1).quasiGreedyOne
  let A : Finset (Lex (ℕ → ℕ)) :=
    ((Finset.univ : Finset (Fin p)).image (fun i ↦ toLex (t i))).filter
      (fun a ↦ toLex (t j₀) < a)
  let L : List (Lex (ℕ → ℕ)) := A.sort (· ≥ ·)
  rcases Nat.eq_zero_or_pos L.length with hL0 | hLpos
  · have hA_empty : A = ∅ := by
      rwa [Finset.length_sort, Finset.card_eq_zero] at hL0
    have hle : ∀ i : Fin p, toLex (t i) ≤ toLex (t j₀) := by
      intro i
      by_contra hgt
      rw [not_le] at hgt
      have hmem : toLex (t i) ∈ A := Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩, hgt⟩
      rw [hA_empty] at hmem
      exact Finset.notMem_empty _ hmem
    exact not_isSofic_case_zero hβ j₀ hj₀_nper hle
  · let q' := L.length
    let u : Fin q' → (ℕ → ℕ) := fun s ↦ ofLex L[s.1]
    have hu_anti : StrictAnti (fun s : Fin q' ↦ toLex (u s)) := by
      intro s₁ s₂ hs
      exact (Finset.sortedGT_sort A).getElem_gt_getElem_of_lt hs
    have hu_memA : ∀ s : Fin q', toLex (u s) ∈ A := fun s ↦
      (Finset.mem_sort (· ≥ ·)).1 (List.getElem_mem s.2)
    have hu_gt : ∀ s : Fin q', toLex (t j₀) < toLex (u s) := fun s ↦
      (Finset.mem_filter.1 (hu_memA s)).2
    have hu_hit : ∀ s : Fin q', ∃ i : Fin p, t i = u s := by
      intro s
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hu_memA s)).1
      exact ⟨i, toLex_inj.1 hi⟩
    have hu_cover : ∀ i : Fin p, toLex (t j₀) < toLex (t i) → ∃ s : Fin q', t i = u s := by
      intro i hlt
      have hmemA : toLex (t i) ∈ A := Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩, hlt⟩
      obtain ⟨s_nat, hs_lt, hs_eq⟩ :=
        List.mem_iff_getElem.1 ((Finset.mem_sort (· ≥ ·)).2 hmemA)
      exact ⟨⟨s_nat, hs_lt⟩, (toLex_inj.1 hs_eq).symm⟩
    exact not_isSofic_case_pos hβ hLpos j₀ hj₀_nper u hu_anti hu_gt hu_hit hu_cover

/-- Main Theorem (L1186–1188): for an alternate base `β` of length `p`, the `β`-shift
`β.betaSubshift` is sofic iff `d_{β^{(i)}}^*(1)` is eventually periodic for every `i < p`. -/
theorem IsAlternate.isSofic_betaSubshift_iff {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) :
    β.betaSubshift.IsSofic ↔
      ∀ i < p, SymbolicDynamics.FullShift.IsEventuallyPeriodic ((β.shift i).quasiGreedyOne) := by
  constructor
  · intro hsof i hi
    by_contra hnot
    exact hβ.not_isSofic_of_exists_not_isEventuallyPeriodic ⟨i, hi, hnot⟩ hsof
  · exact hβ.isSofic_of_forall_isEventuallyPeriodic

/-- Main Theorem (L1186–1188) on `β.betaShiftNat`: `β.betaShiftNat` is sofic iff
`d_{β^{(i)}}^*(1)` is eventually periodic for every `i < p`. -/
theorem IsAlternate.isSofic_betaShiftNat_iff {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) :
    β.betaShiftNat.IsSofic ↔
      ∀ i < p, SymbolicDynamics.FullShift.IsEventuallyPeriodic ((β.shift i).quasiGreedyOne) :=
  (SymbolicDynamics.FullShift.Subshift.isSofic_congr β.subshiftEquivBetaSubshift).symm.trans
    hβ.isSofic_betaSubshift_iff

end CantorRealBase

end Papers.arxiv_2102_07722
