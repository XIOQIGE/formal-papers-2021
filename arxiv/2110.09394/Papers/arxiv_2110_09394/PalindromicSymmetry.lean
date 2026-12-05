module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Papers.arxiv_2110_09394.ExclusionClusterDefs
public import Papers.arxiv_2110_09394.ExclusionCluster

import Mathlib.Tactic.Ring

/-!
# Palindromic and Mirror-Pair Folding Symmetry for Exclusion Cluster Sums

Formalization of the palindromic mirror-folding symmetry for the spectral single sums in
`` and `` of Ouvry--Polychronakos, *Signed area enumeration for lattice
walks* (`arXiv:2110.09394v3`, `OuvryPolychronakos.tex:330-334, 451-458, 646`; cf. the symmetry
remark at `OuvryPolychronakos.tex:646`), proved under standard Lean axioms:

* `reverse_mem_gCompositions` and `reverse_mem_posCompositions`: reversal closure of
  `gCompositions g n` and `Combinatorics.posCompositions n`.
* `sum_singleSum_reverse_eq_of_palindromic`: invariance of the single-sum spectral product
  `∑ k ∈ Icc 1 (q + 1 - l.length), ∏ r < l.length, s (k + r) ^ l.getD r 0` under `List.reverse`
  whenever `s` vanishes on `[M + 1, q]` and satisfies `s (M + 1 - k) = s k` on `[1, M]`
  (covering `M = q - 1` for the square lattice and `M = q - 2` for the triangular lattice).
* `sum_eq_palindromic_add_two_mul_of_invol`, `sum_gCompositions_eq_folded_of_reverse_invariant`,
  `sum_posCompositions_eq_folded_of_reverse_invariant`, `clusterCoeffB_eq_folded_of_palindromic`,
  and `clusterCoeffB_two_eq_folded_of_palindromic`: reduction of composition sums and cluster
  coefficients to palindromic compositions (`l.reverse = l`) plus twice the lexicographically
  canonical mirror representatives (`l < l.reverse`).
-/

public section

namespace Papers.arxiv_2110_09394

open Finset

/-! ### Reversal closure and palindromic single-sum invariance -/

/-- Reversal preserves membership in `gCompositions g n` (`g ≥ 2`, `n ≥ 1`). -/
theorem reverse_mem_gCompositions {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) {l : List ℕ}
    (hl : l ∈ gCompositions g n) : l.reverse ∈ gCompositions g n := by
  rw [mem_gCompositions_iff hg hn] at hl ⊢
  exact isGComposition_reverse hl

/-- Reversal preserves membership in `Combinatorics.posCompositions n`. -/
theorem reverse_mem_posCompositions {n : ℕ} {l : List ℕ}
    (hl : l ∈ Combinatorics.posCompositions n) :
    l.reverse ∈ Combinatorics.posCompositions n := by
  rw [Combinatorics.mem_posCompositions_iff] at hl ⊢
  exact ⟨fun x hx ↦ hl.1 x (List.mem_reverse.mp hx), by simpa [List.sum_reverse] using hl.2⟩

private theorem getD_last_ne_zero {u : List ℕ} (hne : u ≠ []) (hlast : u.getLast? ≠ some 0) :
    u.getD (u.length - 1) 0 ≠ 0 := by
  rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?]
  cases h : u.getLast? with
  | none => exact (hne (List.getLast?_eq_none_iff.mp h)).elim
  | some x =>
    simp only [Option.getD_some]
    intro hx
    exact hlast (h.trans (congrArg some hx))

private theorem getD_reverse_eq' {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ (by omega),
    List.getElem_reverse]

private theorem sum_singleSum_restrict_of_vanish {A : Type*} [CommSemiring A]
    (s : ℕ → A) {q M L : ℕ} (hMq : M ≤ q) (hL : 1 ≤ L)
    (hzero : ∀ k ∈ Finset.Icc (M + 1) q, s k = 0)
    (u : List ℕ) (hlen : u.length = L) (hu_last : u.getD (L - 1) 0 ≠ 0) :
    ∑ k ∈ Finset.Icc 1 (q + 1 - L), ∏ r ∈ Finset.range L, s (k + r) ^ (u.getD r 0) =
      ∑ k ∈ Finset.Icc 1 (M + 1 - L), ∏ r ∈ Finset.range L, s (k + r) ^ (u.getD r 0) := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun k hk hnot ↦ ?_
  rw [Finset.mem_Icc] at hk hnot
  have hgt : M + 1 - L < k := by omega
  have hk_idx : k + (L - 1) ∈ Finset.Icc (M + 1) q := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : L - 1 < L)) ?_
  rw [hzero (k + (L - 1)) hk_idx, zero_pow hu_last]

/-- **Palindromic invariance of spectral single sums (``, ``,
`OuvryPolychronakos.tex:330-334, 451-458, 646`)**: if `s k = 0` for `M + 1 ≤ k ≤ q` and
`s (M + 1 - k) = s k` for `1 ≤ k ≤ M`, then for every nonempty list `l` with positive first and
last entries (`l.head? ≠ some 0`, `l.getLast? ≠ some 0`), reversing `l` preserves the spectral
single sum `∑_{k=1}^{q + 1 - l.length} ∏_{r < l.length} s(k + r)^{l_r}` (mirror-folding
symmetry; cf. the symmetry remark at `OuvryPolychronakos.tex:646`). -/
theorem sum_singleSum_reverse_eq_of_palindromic {A : Type*} [CommSemiring A]
    (s : ℕ → A) {q M : ℕ} (hMq : M ≤ q)
    (hzero : ∀ k ∈ Finset.Icc (M + 1) q, s k = 0)
    (hsym : ∀ k ∈ Finset.Icc 1 M, s (M + 1 - k) = s k)
    {l : List ℕ} (hne : l ≠ []) (hhead : l.head? ≠ some 0) (hlast : l.getLast? ≠ some 0) :
    ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
        ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0) =
      ∑ k ∈ Finset.Icc 1 (q + 1 - l.reverse.length),
        ∏ r ∈ Finset.range l.reverse.length, s (k + r) ^ (l.reverse.getD r 0) := by
  have hL : 1 ≤ l.length := List.length_pos_of_ne_nil hne
  have hl_last : l.getD (l.length - 1) 0 ≠ 0 := getD_last_ne_zero hne hlast
  have hrev_last : l.reverse.getD (l.reverse.length - 1) 0 ≠ 0 :=
    getD_last_ne_zero (by simpa using hne) (by rw [List.getLast?_reverse]; exact hhead)
  rw [List.length_reverse] at hrev_last
  rw [List.length_reverse]
  rw [sum_singleSum_restrict_of_vanish s hMq hL hzero l rfl hl_last,
    sum_singleSum_restrict_of_vanish s hMq hL hzero l.reverse (List.length_reverse) hrev_last]
  by_cases hML : l.length ≤ M
  · refine Finset.sum_bij (fun k _ ↦ M + 2 - l.length - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro k' hk'
      rw [Finset.mem_Icc] at hk'
      exact ⟨M + 2 - l.length - k', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine Finset.prod_bij (fun r _ ↦ l.length - 1 - r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr ⊢
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_range] at hr₁ hr₂
        omega
      · intro r' hr'
        rw [Finset.mem_range] at hr'
        exact ⟨l.length - 1 - r', Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [getD_reverse_eq' (by omega), show l.length - 1 - (l.length - 1 - r) = r by omega]
        have hidx : (M + 2 - l.length - k) + (l.length - 1 - r) = M + 1 - (k + r) := by omega
        rw [hidx, hsym (k + r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  · have hsub : M + 1 - l.length = 0 := by omega
    rw [hsub]
    simp

/-! ### Involution folding and cluster coefficient reduction -/

/-- General involution folding identity: if `rev` is an involution preserving `S` and `f`,
then `∑ a ∈ S, f a = (∑ a ∈ S.filter (rev a = a), f a) + 2 * ∑ a ∈ S.filter (a < rev a), f a`.
-/
theorem sum_eq_palindromic_add_two_mul_of_invol {α A : Type*} [LinearOrder α] [CommSemiring A]
    (S : Finset α) (rev : α → α) (hrev : Function.Involutive rev)
    (hmem : ∀ a ∈ S, rev a ∈ S) (f : α → A) (hf : ∀ a ∈ S, f (rev a) = f a) :
    ∑ a ∈ S, f a =
      (∑ a ∈ S.filter (fun a ↦ rev a = a), f a) +
        2 * ∑ a ∈ S.filter (fun a ↦ a < rev a), f a := by
  classical
  let P := S.filter fun a ↦ rev a = a
  let L := S.filter fun a ↦ a < rev a
  let R := S.filter fun a ↦ rev a < a
  have hPL : Disjoint P L := by
    rw [Finset.disjoint_left]
    intro a haP haL
    simp only [P, L, Finset.mem_filter] at haP haL
    exact (ne_of_lt haL.2) haP.2.symm
  have hPR : Disjoint P R := by
    rw [Finset.disjoint_left]
    intro a haP haR
    simp only [P, R, Finset.mem_filter] at haP haR
    exact (ne_of_lt haR.2) haP.2
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro a haL haR
    simp only [L, R, Finset.mem_filter] at haL haR
    exact lt_asymm haL.2 haR.2
  have hPL_R : Disjoint (P ∪ L) R := Finset.disjoint_union_left.mpr ⟨hPR, hLR⟩
  have hpart : S = P ∪ L ∪ R := by
    ext a
    simp only [P, L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      rcases lt_trichotomy a (rev a) with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨ha, hlt⟩)
      · exact Or.inl (Or.inl ⟨ha, heq.symm⟩)
      · exact Or.inr ⟨ha, hgt⟩
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
  have hLR_eq : ∑ a ∈ R, f a = ∑ a ∈ L, f a := by
    refine Finset.sum_bij (fun a _ ↦ rev a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [R, L, Finset.mem_filter] at ha ⊢
      exact ⟨hmem a ha.1, by simpa [hrev a] using ha.2⟩
    · intro a₁ _ a₂ _ heq
      exact hrev.injective heq
    · intro b hb
      simp only [L, R, Finset.mem_filter] at hb ⊢
      exact ⟨rev b, ⟨hmem b hb.1, by simpa [hrev b] using hb.2⟩, hrev b⟩
    · intro a ha
      simp only [R, Finset.mem_filter] at ha
      exact (hf a ha.1).symm
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hPL_R, Finset.sum_union hPL, hLR_eq, add_assoc, ← two_mul]

/-- Folding any reverse-invariant sum over `gCompositions g n` (`g ≥ 2`, `n ≥ 1`) into
palindromic compositions (`l.reverse = l`) plus doubled mirror-pair representatives
(`l < l.reverse`). -/
theorem sum_gCompositions_eq_folded_of_reverse_invariant {A : Type*} [CommSemiring A]
    {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) (f : List ℕ → A)
    (hf : ∀ l ∈ gCompositions g n, f l.reverse = f l) :
    ∑ l ∈ gCompositions g n, f l =
      (∑ l ∈ (gCompositions g n).filter (fun l ↦ l.reverse = l), f l) +
        2 * ∑ l ∈ (gCompositions g n).filter (fun l ↦ l < l.reverse), f l := by
  convert sum_eq_palindromic_add_two_mul_of_invol (gCompositions g n) List.reverse
    List.reverse_involutive (fun _ hl ↦ reverse_mem_gCompositions hg hn hl) f hf

/-- Folding any reverse-invariant sum over `Combinatorics.posCompositions n` into palindromic
compositions plus doubled mirror-pair representatives. -/
theorem sum_posCompositions_eq_folded_of_reverse_invariant {A : Type*} [CommSemiring A]
    (n : ℕ) (f : List ℕ → A)
    (hf : ∀ l ∈ Combinatorics.posCompositions n, f l.reverse = f l) :
    ∑ l ∈ Combinatorics.posCompositions n, f l =
      (∑ l ∈ (Combinatorics.posCompositions n).filter (fun l ↦ l.reverse = l), f l) +
        2 * ∑ l ∈ (Combinatorics.posCompositions n).filter (fun l ↦ l < l.reverse), f l := by
  convert sum_eq_palindromic_add_two_mul_of_invol (Combinatorics.posCompositions n) List.reverse
    List.reverse_involutive (fun _ hl ↦ reverse_mem_posCompositions hl) f hf

/-- **Palindromic cluster-coefficient reduction (``,
`OuvryPolychronakos.tex:451-458, 646`)**: whenever `s` satisfies `s k = 0` on `[M + 1, q]` and
`s (M + 1 - k) = s k` on `[1, M]` (`M ≤ q`), the `g`-exclusion cluster coefficient
`clusterCoeffB g s q n` reduces via mirror-folding symmetry of the spectral single sums to
palindromic `g`-compositions weighted once plus canonical mirror representatives (`l < l.reverse`)
weighted twice. -/
theorem clusterCoeffB_eq_folded_of_palindromic {A : Type*} [CommRing A] [Algebra ℚ A]
    {g : ℕ} (hg : 2 ≤ g) (s : ℕ → A) {q M : ℕ} (hMq : M ≤ q)
    (hzero : ∀ k ∈ Finset.Icc (M + 1) q, s k = 0)
    (hsym : ∀ k ∈ Finset.Icc 1 M, s (M + 1 - k) = s k)
    {n : ℕ} (hn : 1 ≤ n) :
    clusterCoeffB g s q n =
      (∑ l ∈ (gCompositions g n).filter (fun l ↦ l.reverse = l),
          algebraMap ℚ A (clusterCoeffC g l) *
            ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
              ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0)) +
        2 *
          ∑ l ∈ (gCompositions g n).filter (fun l ↦ l < l.reverse),
            algebraMap ℚ A (clusterCoeffC g l) *
              ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
                ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0) := by
  rw [clusterCoeffB_eq hg s q hn]
  refine sum_gCompositions_eq_folded_of_reverse_invariant hg hn _ fun l hl ↦ ?_
  have hcomp := (mem_gCompositions_iff hg hn).mp hl
  obtain ⟨hne, hhead, hlast, _, _⟩ := (IsGComposition_def g n l).mp hcomp
  rw [clusterCoeffC_reverse hg hcomp,
    (sum_singleSum_reverse_eq_of_palindromic s hMq hzero hsym hne hhead hlast).symm]

/-- Specialization of `clusterCoeffB_eq_folded_of_palindromic` to `g = 2` summed over
`Combinatorics.posCompositions n` (``, `OuvryPolychronakos.tex:330-334, 646`). -/
theorem clusterCoeffB_two_eq_folded_of_palindromic {A : Type*} [CommRing A] [Algebra ℚ A]
    (s : ℕ → A) {q M : ℕ} (hMq : M ≤ q)
    (hzero : ∀ k ∈ Finset.Icc (M + 1) q, s k = 0)
    (hsym : ∀ k ∈ Finset.Icc 1 M, s (M + 1 - k) = s k)
    {n : ℕ} (hn : 1 ≤ n) :
    clusterCoeffB 2 s q n =
      (∑ l ∈ (Combinatorics.posCompositions n).filter (fun l ↦ l.reverse = l),
          algebraMap ℚ A (clusterCoeffC 2 l) *
            ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
              ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0)) +
        2 *
          ∑ l ∈ (Combinatorics.posCompositions n).filter (fun l ↦ l < l.reverse),
            algebraMap ℚ A (clusterCoeffC 2 l) *
              ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
                ∏ r ∈ Finset.range l.length, s (k + r) ^ (l.getD r 0) := by
  rw [clusterCoeffB_eq_folded_of_palindromic (by omega) s hMq hzero hsym hn,
    gCompositions_two_eq_posCompositions n hn]

end Papers.arxiv_2110_09394
