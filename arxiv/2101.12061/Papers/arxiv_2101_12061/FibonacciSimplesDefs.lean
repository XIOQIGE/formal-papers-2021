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
public import PaperLib.Combinatorics.PermutationPattern.Simple

/-!
# Simple Permutations Avoiding 2413, 3412, and 3421: Definitions and Structure

Foundational definitions and Subsection 6.1 structural partition results from Section 6
(`\label{chap:fib}`) of Yap, Wehlau, and Zaguia, *Permutations Avoiding Certain
Partially-ordered Patterns* (`arXiv:2101.12061v1`), developed under standard Lean axioms:

- **Simple avoidance sets and Fibonacci basis**: `simpleAvoidsOfSize`, `simpleAvoidsFinsetOfSize`,
  `simpleAvoidsPOPOfSize`, `fibBasis` (`{2413, 3412, 3421}`), and `fibSimples`.
- **Coordinate and interval helpers**: `permValAt` and interval-exclusion lemmas shared with
  the recursive bijection and enumeration modules.
- **Subsection 6.1 (`\label{lemma:fib_structure}`, `\label{lemma:fib_structure2}`)**:
  boundary pinning $\pi_{n-1} = n$ and $\pi_1 = n - 1$ for $n \ge 4$
  (`fibSimples_val_perm_sub_two_and_zero`), the mutually exclusive three-case classification for
  $n \ge 5$ (`fibSimples_three_cases`), and the disjoint partition
  $Av_n^S(P) = A_n \cup B_n \cup C_n$ for $n \ge 4$ (`fibSetA`, `fibSetB`, `fibSetC`,
  `fibSimples_eq_union_fibSet`, `card_fibSimples_eq_add_cards`).
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### Simple avoidance sets and the basis $\{2413, 3412, 3421\}$ -/

/-- The finite set $Av_n^S(\sigma)$ of simple permutations of size `n` avoiding `σ`. -/
def simpleAvoidsOfSize (n : ℕ) (σ : PatternPerm) : Finset PatternPerm :=
  (avoidsOfSize n σ).filter PatternPerm.IsSimplePerm

theorem simpleAvoidsOfSize_def (n : ℕ) (σ : PatternPerm) :
    simpleAvoidsOfSize n σ = (avoidsOfSize n σ).filter PatternPerm.IsSimplePerm := by rfl

@[simp, grind =] theorem mem_simpleAvoidsOfSize {n : ℕ} {σ π : PatternPerm} :
    π ∈ simpleAvoidsOfSize n σ ↔ π.size = n ∧ π.Avoids σ ∧ π.IsSimplePerm := by
  rw [simpleAvoidsOfSize_def, Finset.mem_filter, mem_avoidsOfSize, and_assoc]

/-- The finite set $Av_n^S(B)$ of simple permutations of size `n` avoiding `B`. -/
def simpleAvoidsFinsetOfSize (n : ℕ) (B : Finset PatternPerm) : Finset PatternPerm :=
  (avoidsFinsetOfSize n B).filter PatternPerm.IsSimplePerm

theorem simpleAvoidsFinsetOfSize_def (n : ℕ) (B : Finset PatternPerm) :
    simpleAvoidsFinsetOfSize n B =
      (avoidsFinsetOfSize n B).filter PatternPerm.IsSimplePerm := by rfl

@[simp, grind =] theorem mem_simpleAvoidsFinsetOfSize {n : ℕ} {B : Finset PatternPerm}
    {π : PatternPerm} :
    π ∈ simpleAvoidsFinsetOfSize n B ↔ π.size = n ∧ π.AvoidsFinset B ∧ π.IsSimplePerm := by
  rw [simpleAvoidsFinsetOfSize_def, Finset.mem_filter, mem_avoidsFinsetOfSize, and_assoc]

/-- The finite set $Av_n^S(P)$ of simple permutations of size `n` avoiding a POP `P`. -/
def simpleAvoidsPOPOfSize (n : ℕ) (P : PartiallyOrderedPattern) : Finset PatternPerm :=
  (avoidsPOPOfSize n P).filter PatternPerm.IsSimplePerm

theorem simpleAvoidsPOPOfSize_def (n : ℕ) (P : PartiallyOrderedPattern) :
    simpleAvoidsPOPOfSize n P =
      (avoidsPOPOfSize n P).filter PatternPerm.IsSimplePerm := by rfl

@[simp, grind =] theorem mem_simpleAvoidsPOPOfSize {n : ℕ} {P : PartiallyOrderedPattern}
    {π : PatternPerm} :
    π ∈ simpleAvoidsPOPOfSize n P ↔ π.size = n ∧ π.AvoidsPOP P ∧ π.IsSimplePerm := by
  rw [simpleAvoidsPOPOfSize_def, Finset.mem_filter, mem_avoidsPOPOfSize, and_assoc]

/-- Avoiding a POP among simple permutations of size `n` coincides with avoiding its linear
extensions. -/
theorem simpleAvoidsPOPOfSize_eq_linearExtensions (n : ℕ) (P : PartiallyOrderedPattern) :
    simpleAvoidsPOPOfSize n P = simpleAvoidsFinsetOfSize n P.linearExtensions := by
  rw [simpleAvoidsPOPOfSize_def, simpleAvoidsFinsetOfSize_def,
    avoidsPOPOfSize_eq_avoidsFinsetOfSize_linearExtensions]

/-- The pattern basis $P = \{2413, 3412, 3421\}$. -/
def fibBasis : Finset PatternPerm := {perm2413, perm3412, perm3421}

theorem fibBasis_def : fibBasis = {perm2413, perm3412, perm3421} := by rfl

@[simp, grind =] theorem mem_fibBasis {σ : PatternPerm} :
    σ ∈ fibBasis ↔ σ = perm2413 ∨ σ = perm3412 ∨ σ = perm3421 := by simp [fibBasis_def]

/-- Avoiding `fibBasis` is equivalent to avoiding `2413`, `3412`, and `3421`. -/
theorem avoidsFinset_fibBasis_iff (π : PatternPerm) :
    π.AvoidsFinset fibBasis ↔ π.Avoids perm2413 ∧ π.Avoids perm3412 ∧ π.Avoids perm3421 := by
  simp [avoidsFinset_iff]

/-- The set $Av_n^S(\{2413, 3412, 3421\})$ of simple permutations of size `n` avoiding
`{2413, 3412, 3421}`. -/
def fibSimples (n : ℕ) : Finset PatternPerm := simpleAvoidsFinsetOfSize n fibBasis

theorem fibSimples_def (n : ℕ) : fibSimples n = simpleAvoidsFinsetOfSize n fibBasis := by rfl

@[simp, grind =] theorem mem_fibSimples {n : ℕ} {π : PatternPerm} :
    π ∈ fibSimples n ↔ π.size = n ∧ π.AvoidsFinset fibBasis ∧ π.IsSimplePerm :=
  mem_simpleAvoidsFinsetOfSize

/-! ### Four-index avoidance, coordinate helpers, and interval criteria -/

lemma avoidsFinset_fibBasis_iff_quad (π : PatternPerm) :
    π.AvoidsFinset fibBasis ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (π.perm k < π.perm i ∧ π.perm i < π.perm j ∧ π.perm l < π.perm j) := by
  rw [avoidsFinset_fibBasis_iff, avoids_perm2413_iff, avoids_perm3412_and_perm3421_iff]
  constructor
  · rintro ⟨h2413, h34⟩ i j k l hij hjk hkl ⟨hki, hij_v, hlj⟩
    rcases lt_trichotomy (π.perm l) (π.perm i) with hli | hli | hil
    · exact h34 i j k l hij hjk hkl ⟨hij_v, hki, hli⟩
    · exact absurd (π.perm.injective hli) (by omega)
    · exact h2413 i j k l hij hjk hkl ⟨hki, hil, hlj⟩
  · intro h
    exact ⟨fun i j k l hij hjk hkl ⟨hki, hil, hlj⟩ ↦
        h i j k l hij hjk hkl ⟨hki, hil.trans hlj, hlj⟩,
      fun i j k l hij hjk hkl ⟨hij_v, hki, hli⟩ ↦
        h i j k l hij hjk hkl ⟨hki, hij_v, hli.trans hij_v⟩⟩

/-- Totalized 0-indexed value `(π.perm ⟨k, hk⟩).val` of `π` at position `k` (`0` if `k ≥ π.size`).
-/
def permValAt (π : PatternPerm) (k : ℕ) : ℕ :=
  if hk : k < π.size then (π.perm ⟨k, hk⟩).val else 0

theorem permValAt_def (π : PatternPerm) (k : ℕ) :
    permValAt π k = if hk : k < π.size then (π.perm ⟨k, hk⟩).val else 0 := by rfl

lemma val_perm_eq_permValAt {π : PatternPerm} (i : Fin π.size) :
    (π.perm i).val = permValAt π i.val := by simp [permValAt]

lemma permValAt_eq_val_perm {π : PatternPerm} {k : ℕ} (hk : k < π.size) :
    permValAt π k = (π.perm ⟨k, hk⟩).val := by simp [permValAt, hk]

lemma permValAt_eq_of_sz {π : PatternPerm} {n k : ℕ} (hsz : π.size = n) (hk : k < n) :
    permValAt π k = (π.perm ⟨k, hsz ▸ hk⟩).val := permValAt_eq_val_perm (hsz ▸ hk)

private lemma permValAt_lt {π : PatternPerm} {k : ℕ} (hk : k < π.size) :
    permValAt π k < π.size := by rw [permValAt_eq_val_perm hk]; exact (π.perm ⟨k, hk⟩).isLt

lemma permValAt_lt_of_sz {π : PatternPerm} {n k : ℕ} (hsz : π.size = n) (hk : k < n) :
    permValAt π k < n := hsz ▸ permValAt_lt (hsz ▸ hk)

private lemma permValAt_ne_of_ne {π : PatternPerm} {i k : ℕ} (hi : i < π.size) (hk : k < π.size)
    (hik : i ≠ k) : permValAt π i ≠ permValAt π k := fun h ↦ by
  rw [permValAt_eq_val_perm hi, permValAt_eq_val_perm hk] at h
  exact hik (congrArg Fin.val (π.perm.injective (Fin.ext h)))

lemma permValAt_ne_of_sz {π : PatternPerm} {n i k : ℕ} (hsz : π.size = n)
    (hi : i < n) (hk : k < n) (hik : i ≠ k) : permValAt π i ≠ permValAt π k :=
  permValAt_ne_of_ne (hsz ▸ hi) (hsz ▸ hk) hik

private lemma permValAt_injOn {π : PatternPerm} {i k : ℕ} (hi : i < π.size) (hk : k < π.size)
    (h : permValAt π i = permValAt π k) : i = k :=
  by_contra fun hik ↦ permValAt_ne_of_ne hi hk hik h

lemma permValAt_injOn_of_sz {π : PatternPerm} {n i k : ℕ} (hsz : π.size = n)
    (hi : i < n) (hk : k < n) (h : permValAt π i = permValAt π k) : i = k :=
  permValAt_injOn (hsz ▸ hi) (hsz ▸ hk) h

lemma eq_of_permValAt_eq {α β : PatternPerm} (hsz : α.size = β.size)
    (h : ∀ k < α.size, permValAt α k = permValAt β k) : α = β :=
  eq_of_size_eq hsz fun i ↦ (val_perm_eq_permValAt i).trans <|
    (h i.val i.isLt).trans (val_perm_eq_permValAt (i.cast hsz)).symm

lemma exists_permValAt_eq {π : PatternPerm} {n v : ℕ} (hsz : π.size = n) (hv : v < n) :
    ∃ k < n, permValAt π k = v := by
  let p := π.perm.symm ⟨v, hsz ▸ hv⟩
  refine ⟨p.val, hsz ▸ p.isLt, ?_⟩
  rw [permValAt_eq_val_perm p.isLt]; simp [p]

lemma permValAt_congr {π : PatternPerm} {i j : ℕ} (h : i = j) :
    permValAt π i = permValAt π j := by subst h; rfl

private lemma permValAt_lt_of_avoid_quad {π : PatternPerm} {n : ℕ} (hsz : π.size = n)
    (hav : π.AvoidsFinset fibBasis) {a q b l : ℕ}
    (haq : a < q) (hqb : q < b) (hbl : b < l) (hl_n : l < n)
    (ha : permValAt π a < permValAt π q) (hl : permValAt π l < permValAt π q) :
    permValAt π a < permValAt π b := by
  have hq := (avoidsFinset_fibBasis_iff_quad π).mp hav
    ⟨a, hsz ▸ by omega⟩ ⟨q, hsz ▸ by omega⟩ ⟨b, hsz ▸ by omega⟩ ⟨l, hsz ▸ hl_n⟩
    (Fin.lt_def.mpr haq) (Fin.lt_def.mpr hqb) (Fin.lt_def.mpr hbl)
  simp only [Fin.lt_def, val_perm_eq_permValAt] at hq
  have hne := permValAt_ne_of_sz hsz (by omega : a < n) (by omega : b < n) (by omega)
  omega

private lemma not_sum_cut_lt_valAt {π : PatternPerm} {n : ℕ} (hsz : π.size = n)
    (hsimp : π.IsSimplePerm) (hn : 3 ≤ n) {k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (hcut : ∀ u v : ℕ, u < k → k ≤ v → v < n → permValAt π u < permValAt π v) : False :=
  (isSumIrreducible_iff π).mp (hsimp.isSumIrreducible (hsz ▸ hn))
    ((isSumReducible_iff π).mpr ⟨k, hk0, hsz ▸ hkn, fun u v hu hv ↦ by
      rw [Fin.lt_def, val_perm_eq_permValAt, val_perm_eq_permValAt]
      exact hcut u.val v.val hu hv (hsz ▸ v.isLt)⟩)

private lemma not_sum_cut_valAt {π : PatternPerm} {n : ℕ} (hsz : π.size = n)
    (hsimp : π.IsSimplePerm) (hn : 3 ≤ n) {k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (hcut : ∀ i < k, permValAt π i < k) : False :=
  (isSumIrreducible_iff π).mp (hsimp.isSumIrreducible (hsz ▸ hn))
    ((isSumReducible_iff_exists_cut π).mpr ⟨k, hk0, hsz ▸ hkn, fun i hi ↦ by
      rw [val_perm_eq_permValAt]; exact hcut i.val hi⟩)

private lemma not_skew_cut_valAt {π : PatternPerm} {n : ℕ} (hsz : π.size = n)
    (hsimp : π.IsSimplePerm) (hn : 3 ≤ n) {k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (hcut : ∀ i < k, n - k ≤ permValAt π i) : False :=
  (isSkewIrreducible_iff π).mp (hsimp.isSkewIrreducible (hsz ▸ hn))
    ((isSkewReducible_iff_exists_cut π).mpr ⟨k, hk0, hsz ▸ hkn, fun i hi ↦ by
      rw [val_perm_eq_permValAt]; exact hsz ▸ hcut i.val hi⟩)

private lemma isInterval_of_iff_val_Icc {π : PatternPerm} {a b : Fin π.size} (hab : a ≤ b)
    (lo hi : ℕ)
    (h : ∀ i : Fin π.size, (a ≤ i ∧ i ≤ b) ↔ (lo ≤ (π.perm i).val ∧ (π.perm i).val ≤ hi)) :
    π.IsInterval a b := by
  let hi' := min hi (π.size - 1)
  have ha_in := (h a).mp ⟨le_rfl, hab⟩; have ha_lt := (π.perm a).isLt
  have hlo_le : lo ≤ hi' := le_min (ha_in.1.trans ha_in.2) (by omega)
  have hhi'_lt : hi' < π.size := by have := π.size_pos; omega
  rw [isInterval_iff]
  refine ⟨hab, ⟨lo, lt_of_le_of_lt hlo_le hhi'_lt⟩, ⟨hi', hhi'_lt⟩, Fin.le_def.mpr hlo_le, ?_⟩
  ext v; simp only [Finset.mem_image, Finset.mem_Icc, Fin.le_def]
  constructor
  · rintro ⟨i, hi_ab, rfl⟩
    have hv := (h i).mp hi_ab; have := (π.perm i).isLt; exact ⟨hv.1, le_min hv.2 (by omega)⟩
  · rintro ⟨hlo_v, hv_hi'⟩
    refine ⟨π.perm.symm v, (h _).mpr ?_, π.perm.apply_symm_apply v⟩
    simpa only [Equiv.apply_symm_apply] using ⟨hlo_v, hv_hi'.trans (min_le_left _ _)⟩

private lemma isInterval_of_outside_lt_or_gt {π : PatternPerm} {a b : Fin π.size} (hab : a ≤ b)
    (hout : ∀ u : Fin π.size, u < a ∨ b < u →
      (∀ v : Fin π.size, a ≤ v → v ≤ b → π.perm u < π.perm v) ∨
      (∀ v : Fin π.size, a ≤ v → v ≤ b → π.perm v < π.perm u)) :
    π.IsInterval a b := by
  let S := (Finset.Icc a b).image π.perm
  have hS : S.Nonempty := ⟨π.perm a, Finset.mem_image_of_mem _ (Finset.left_mem_Icc.mpr hab)⟩
  rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨vmin, hvmin, hmin_eq⟩
  rcases Finset.mem_image.mp (Finset.max'_mem S hS) with ⟨vmax, hvmax, hmax_eq⟩
  rw [Finset.mem_Icc] at hvmin hvmax
  refine isInterval_of_iff_val_Icc hab (S.min' hS).val (S.max' hS).val
    fun i ↦ ⟨fun hi ↦ ?_, fun hv ↦ ?_⟩
  · have hm : π.perm i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr hi)
    exact ⟨Fin.le_def.mp (Finset.min'_le S _ hm), Fin.le_def.mp (Finset.le_max' S _ hm)⟩
  · by_contra hnot
    have hout_i : i < a ∨ b < i := by simp only [Fin.lt_def, Fin.le_def] at hnot ⊢; omega
    rcases hout i hout_i with hlt | hgt
    · have := Fin.lt_def.mp (hlt vmin hvmin.1 hvmin.2); have := congrArg Fin.val hmin_eq; omega
    · have := Fin.lt_def.mp (hgt vmax hvmax.1 hvmax.2); have := congrArg Fin.val hmax_eq; omega

lemma isInterval_of_nat_bounds {π : PatternPerm} {a b : Fin π.size} (hab : a ≤ b) (c : ℕ)
    (h : ∀ i : Fin π.size, a ≤ i → i ≤ b →
      c ≤ (π.perm i).val ∧ (π.perm i).val ≤ c + (b.val - a.val)) :
    π.IsInterval a b := by
  rw [isInterval_iff_max'_sub_min' π hab]
  let S := (Finset.Icc a b).image π.perm
  have hS : S.Nonempty := ⟨π.perm a, Finset.mem_image_of_mem _ (Finset.left_mem_Icc.mpr hab)⟩
  change (S.max' hS).val - (S.min' hS).val = b.val - a.val
  have hcard : S.card = b.val + 1 - a.val := by
    rw [Finset.card_image_of_injective _ π.perm.injective]
    have hmap : (Finset.Icc a b).map Fin.valEmbedding = Finset.Icc a.val b.val := by
      ext m; simp only [Finset.mem_map, Finset.mem_Icc, Fin.valEmbedding_apply, Fin.le_def]
      exact ⟨fun ⟨x, hx, hxm⟩ ↦ ⟨hxm ▸ hx.1, hxm ▸ hx.2⟩,
        fun hm ↦ ⟨⟨m, lt_of_le_of_lt hm.2 b.isLt⟩, hm, rfl⟩⟩
    have hc := congrArg Finset.card hmap; rwa [Finset.card_map, Nat.card_Icc] at hc
  have hsub : S.map Fin.valEmbedding ⊆ Finset.Icc (S.min' hS).val (S.max' hS).val := by
    intro m hm; rcases Finset.mem_map.mp hm with ⟨v, hv, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Fin.le_def.mp (Finset.min'_le S v hv),
      Fin.le_def.mp (Finset.le_max' S v hv)⟩
  have hcard_le := Finset.card_le_card hsub; rw [Finset.card_map, Nat.card_Icc, hcard] at hcard_le
  rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨imin, himin, hmin_eq⟩
  rcases Finset.mem_image.mp (Finset.max'_mem S hS) with ⟨imax, himax, hmax_eq⟩
  rw [Finset.mem_Icc] at himin himax
  have := h imin himin.1 himin.2; have := h imax himax.1 himax.2
  have := congrArg Fin.val hmin_eq; have := congrArg Fin.val hmax_eq
  have : a.val ≤ b.val := hab; omega

lemma not_nontrivial_interval {π : PatternPerm} (hsimp : π.IsSimplePerm)
    {a b : Fin π.size} (hint : π.IsInterval a b) (hlt : a < b)
    (hne : ¬ (a.val = 0 ∧ b.val + 1 = π.size)) : False := by
  rcases (isSimplePerm_iff π).mp hsimp a b hint with rfl | hfull
  · exact lt_irrefl a hlt
  · exact hne hfull

lemma not_nontrivial_interval_nat {π : PatternPerm} (hsimp : π.IsSimplePerm)
    {a b : ℕ} (hab : a < b) (hb : b < π.size) (hne : ¬ (a = 0 ∧ b + 1 = π.size)) (c : ℕ)
    (h : ∀ i : ℕ, a ≤ i → i ≤ b → c ≤ permValAt π i ∧ permValAt π i ≤ c + (b - a)) :
    False := by
  have ha' : (⟨a, hab.trans hb⟩ : Fin π.size) < ⟨b, hb⟩ := Fin.lt_def.mpr hab
  refine not_nontrivial_interval hsimp (isInterval_of_nat_bounds ha'.le c fun i hi1 hi2 ↦ ?_)
    ha' hne
  rw [val_perm_eq_permValAt]; exact h i.val hi1 hi2

private lemma not_nontrivial_interval_outside_valAt {π : PatternPerm} {n : ℕ} (hsz : π.size = n)
    (hsimp : π.IsSimplePerm) {a b : ℕ} (hab : a < b) (hb : b < n) (hne : ¬ (a = 0 ∧ b + 1 = n))
    (hout : ∀ u < n, (u < a ∨ b < u) →
      (∀ v, a ≤ v → v ≤ b → permValAt π u < permValAt π v) ∨
      (∀ v, a ≤ v → v ≤ b → permValAt π v < permValAt π u)) : False := by
  refine not_nontrivial_interval hsimp (isInterval_of_outside_lt_or_gt
    (a := ⟨a, hsz ▸ hab.trans hb⟩) (b := ⟨b, hsz ▸ hb⟩) (Fin.le_def.mpr hab.le) fun u hu ↦ ?_)
    (Fin.lt_def.mpr hab) (by simpa [hsz] using hne)
  rcases hout u.val (hsz ▸ u.isLt) hu with hlt | hgt
  · exact Or.inl fun v h1 h2 ↦ by
      simp only [Fin.lt_def, val_perm_eq_permValAt]; exact hlt v.val h1 h2
  · exact Or.inr fun v h1 h2 ↦ by
      simp only [Fin.lt_def, val_perm_eq_permValAt]; exact hgt v.val h1 h2

lemma not_adj_interval_valAt {π : PatternPerm} {n : ℕ} (hsz : π.size = n)
    (hsimp : π.IsSimplePerm) {a : ℕ} (ha : a + 1 < n) (hne : ¬ (a = 0 ∧ a + 2 = n)) (c : ℕ)
    (hva : permValAt π a = c ∨ permValAt π a = c + 1)
    (hvb : permValAt π (a + 1) = c ∨ permValAt π (a + 1) = c + 1) : False :=
  not_nontrivial_interval_nat hsimp (a := a) (b := a + 1) (by omega) (hsz ▸ ha)
    (by simpa [hsz] using hne) c fun i h1 h2 ↦ by
      rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
      · omega
      · have : i = a + 1 := by omega
        subst this; omega

private lemma val_perm_ofTuple_fin_aux {m : ℕ} (hm : 0 < m) {f : Fin m → Fin m}
    (hf : Function.Injective f) (i : Fin m) : ((ofTuple hm f hf).perm i).val = (f i).val := by
  have hp :
      (ofTuple hm f hf).perm = Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩ :=
    IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun u v ↦
      isOrderIsomorphic_ofTuple hm f hf u v
  exact congrArg Fin.val (congrFun (congrArg DFunLike.coe hp) i)

lemma val_perm_ofTuple_fin {m : ℕ} (hm : 0 < m) {f : Fin m → Fin m}
    (hf : Function.Injective f) (i : Fin (ofTuple hm f hf).size) :
    ((ofTuple hm f hf).perm i).val = (f ⟨i.val, i.isLt.trans_eq (size_ofTuple hm f hf)⟩).val :=
  val_perm_ofTuple_fin_aux hm hf ⟨i.val, i.isLt.trans_eq (size_ofTuple hm f hf)⟩

lemma val_perm_congr {α β : PatternPerm} (h : α = β) {r : ℕ}
    (hα : r < α.size) (hβ : r < β.size) : (α.perm ⟨r, hα⟩).val = (β.perm ⟨r, hβ⟩).val := by
  subst h; rfl

lemma span_mem_valAt {π : PatternPerm} {a b : Fin π.size} {c : ℕ}
    (hspan : ∀ i : Fin π.size, a ≤ i ∧ i ≤ b ↔
      c ≤ (π.perm i).val ∧ (π.perm i).val ≤ c + (b.val - a.val))
    (k : ℕ) (hk : k < π.size) (hka : a.val ≤ k) (hkb : k ≤ b.val) :
    c ≤ permValAt π k ∧ permValAt π k ≤ c + (b.val - a.val) := by
  rw [permValAt_eq_val_perm hk]; exact (hspan ⟨k, hk⟩).mp ⟨Fin.le_def.mpr hka, Fin.le_def.mpr hkb⟩

lemma span_idx_valAt {π : PatternPerm} {a b : Fin π.size} {c : ℕ}
    (hspan : ∀ i : Fin π.size, a ≤ i ∧ i ≤ b ↔
      c ≤ (π.perm i).val ∧ (π.perm i).val ≤ c + (b.val - a.val))
    (k : ℕ) (hk : k < π.size) (hlo : c ≤ permValAt π k)
    (hhi : permValAt π k ≤ c + (b.val - a.val)) : a.val ≤ k ∧ k ≤ b.val := by
  rw [permValAt_eq_val_perm hk] at hlo hhi
  have h := (hspan ⟨k, hk⟩).mpr ⟨hlo, hhi⟩; exact ⟨h.1, h.2⟩

/-! ### Subsection 6.1: Structural lemmas and partition into $A_n, B_n, C_n$ -/

lemma fibSimples_valAt_sub_two {n : ℕ} (hn : 4 ≤ n) {π : PatternPerm}
    (hπ : π ∈ fibSimples n) : permValAt π (n - 2) = n - 1 := by
  rcases mem_fibSimples.mp hπ with ⟨hsz, hav, hsimp⟩
  obtain ⟨k, hk_lt, hk_val⟩ := exists_permValAt_eq hsz (by omega : n - 1 < n)
  have hk0 : k ≠ 0 := fun h ↦ not_skew_cut_valAt hsz hsimp (by omega) (k := 1) (by omega)
    (by omega) fun i hi ↦ by rw [show i = k by omega, hk_val]
  have hkl : k ≠ n - 1 := fun h ↦ not_sum_cut_valAt hsz hsimp (by omega) (k := n - 1)
    (by omega) (by omega) fun i hi ↦ by
      have := permValAt_ne_of_sz hsz (by omega) hk_lt (show i ≠ k by omega)
      have := permValAt_lt_of_sz hsz (by omega : i < n); omega
  suffices h : k = n - 2 by rwa [← h]
  by_contra hk_ne; have hk_lt2 : k < n - 2 := by omega
  have hS : ((Finset.range k).image (permValAt π)).Nonempty :=
    ⟨permValAt π 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
  rcases Finset.mem_image.mp (Finset.max'_mem _ hS) with ⟨j, hj_mem, hj_max⟩
  have hj_lt : j < k := Finset.mem_range.mp hj_mem
  have hj_le : ∀ i < k, permValAt π i ≤ permValAt π j := fun i hi ↦
    hj_max ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
  have hjk_v : permValAt π j < permValAt π k := by
    have := permValAt_ne_of_sz hsz (by omega) hk_lt (by omega : j ≠ k)
    have := permValAt_lt_of_sz hsz (by omega : j < n); omega
  have hlk_v : permValAt π (n - 1) < permValAt π k := by
    have := permValAt_ne_of_sz hsz (by omega) hk_lt (by omega : n - 1 ≠ k)
    have := permValAt_lt_of_sz hsz (by omega : n - 1 < n); omega
  have hmid : ∀ i, k < i → i < n - 1 → permValAt π j < permValAt π i := fun i h1 h2 ↦
    permValAt_lt_of_avoid_quad hsz hav hj_lt h1 h2 (by omega) hjk_v hlk_v
  rcases lt_trichotomy (permValAt π (n - 1)) (permValAt π j) with hlj | hlj | hjl
  · refine not_nontrivial_interval_outside_valAt hsz hsimp hk_lt2 (by omega) (by omega)
      fun u hu houts ↦ Or.inl fun v h1 h2 ↦ ?_
    have hjv : permValAt π j < permValAt π v := by
      rcases Nat.eq_or_lt_of_le h1 with rfl | hk_v
      · exact hjk_v
      · exact hmid v hk_v (by omega)
    rcases houts with huk | hbu
    · exact (hj_le u huk).trans_lt hjv
    · have : u = n - 1 := by omega
      rw [this]; exact hlj.trans hjv
  · exact absurd (permValAt_injOn_of_sz hsz (by omega) (by omega) hlj) (by omega)
  · refine not_sum_cut_lt_valAt hsz hsimp (by omega) (by omega) hk_lt fun u v hu h1 h2 ↦
      (hj_le u hu).trans_lt ?_
    rcases Nat.eq_or_lt_of_le h1 with rfl | hk_v; · exact hjk_v
    rcases Nat.eq_or_lt_of_le (show v ≤ n - 1 by omega) with rfl | hv_lt
    · exact hjl
    · exact hmid v hk_v hv_lt

lemma fibSimples_valAt_zero {n : ℕ} (hn : 4 ≤ n) {π : PatternPerm}
    (hπ : π ∈ fibSimples n) : permValAt π 0 = n - 2 := by
  have hk := fibSimples_valAt_sub_two hn hπ
  rcases mem_fibSimples.mp hπ with ⟨hsz, hav, hsimp⟩
  obtain ⟨p, hp_lt, hp_val⟩ := exists_permValAt_eq hsz (by omega : n - 2 < n)
  have hp_neN : p ≠ n - 2 := fun h ↦ by rw [h] at hp_val; omega
  have hp_nel : p ≠ n - 1 := fun h ↦ not_adj_interval_valAt hsz hsimp (a := n - 2) (by omega)
    (by omega) (n - 2) (Or.inr (by omega)) (Or.inl (by rw [show n - 2 + 1 = p by omega, hp_val]))
  have hp_ne3 : p ≠ n - 3 := fun h ↦ not_adj_interval_valAt hsz hsimp (a := n - 3) (by omega)
    (by omega) (n - 2) (Or.inl (h ▸ hp_val))
    (Or.inr (by rw [show n - 3 + 1 = n - 2 by omega]; omega))
  have hp_lt3 : p < n - 3 := by omega
  suffices h : p = 0 by rwa [← h]
  by_contra hp0
  have hlt : ∀ x < n, x ≠ n - 2 → x ≠ p → permValAt π x < n - 2 := fun x hx hxN hxp ↦ by
    have := permValAt_ne_of_sz hsz hx (by omega) hxN
    have := permValAt_ne_of_sz hsz hx hp_lt hxp
    have := permValAt_lt_of_sz hsz hx; omega
  have hab : ∀ a b, a < p → p < b → b < n - 2 → permValAt π a < permValAt π b :=
    fun a b h1 h2 h3 ↦ permValAt_lt_of_avoid_quad hsz hav h1 h2 (l := n - 1) (by omega) (by omega)
      (by have := hlt a (by omega) (by omega) (by omega); omega)
      (by have := hlt (n - 1) (by omega) (by omega) hp_nel.symm; omega)
  by_cases hall : ∀ a < p, permValAt π a < permValAt π (n - 1)
  · refine not_sum_cut_lt_valAt hsz hsimp (by omega) (by omega) hp_lt fun a j ha hj1 hj2 ↦ ?_
    have ha_lt := hlt a (by omega) (by omega) (by omega)
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hpj; · omega
    by_cases hjN : j < n - 2; · exact hab a j ha hpj hjN
    rcases Nat.eq_or_lt_of_le (show n - 2 ≤ j by omega) with rfl | hj_gt; · omega
    have : j = n - 1 := by omega
    exact this ▸ hall a ha
  · push Not at hall; rcases hall with ⟨a₀, ha₀p, hle⟩
    have hlt_a₀ : permValAt π (n - 1) < permValAt π a₀ := lt_of_le_of_ne hle fun h ↦ by
      have := permValAt_injOn_of_sz hsz (by omega) (by omega) h; omega
    have := hlt a₀ (by omega) (by omega) (by omega)
    refine not_nontrivial_interval_outside_valAt hsz hsimp (by omega : p < n - 2) (by omega)
      (by omega) fun u hu houts ↦ Or.inl fun v h1 h2 ↦ ?_
    have hv_gt : permValAt π a₀ < permValAt π v := by
      rcases Nat.eq_or_lt_of_le h1 with rfl | hpv
      · omega
      · rcases Nat.eq_or_lt_of_le h2 with rfl | hvN
        · omega
        · exact hab a₀ v ha₀p hpv hvN
    rcases houts with hup | hNu
    · have := hlt u hu (by omega) (by omega)
      rcases Nat.eq_or_lt_of_le h1 with rfl | hpv
      · omega
      · rcases Nat.eq_or_lt_of_le h2 with rfl | hvN
        · omega
        · exact hab u v hup hpv hvN
    · have : u = n - 1 := by omega
      rw [this]; exact hlt_a₀.trans hv_gt

/-- Every simple permutation of size $n \ge 4$ avoiding `{2413, 3412, 3421}` has 0-indexed
penultimate value `n - 1` and initial value `n - 2` (1-indexed $\pi_{n-1} = n$ and
$\pi_1 = n - 1$). -/
theorem fibSimples_val_perm_sub_two_and_zero {n : ℕ} (hn : 4 ≤ n) {π : PatternPerm}
    (hπ : π ∈ fibSimples n) :
    (π.perm ⟨n - 2, by rw [(mem_fibSimples.mp hπ).1]; omega⟩).val = n - 1 ∧
      (π.perm ⟨0, (mem_fibSimples.mp hπ).1 ▸ by omega⟩).val = n - 2 :=
  ⟨(val_perm_eq_permValAt _).trans (fibSimples_valAt_sub_two hn hπ),
    (val_perm_eq_permValAt _).trans (fibSimples_valAt_zero hn hπ)⟩

lemma valAt_last_bounds_of_mem_fibSimples {n : ℕ} (hn : 4 ≤ n) {π : PatternPerm}
    (hπ : π ∈ fibSimples n) : 1 ≤ permValAt π (n - 1) ∧ permValAt π (n - 1) ≤ n - 3 := by
  have hk := fibSimples_valAt_sub_two hn hπ; have h0 := fibSimples_valAt_zero hn hπ
  rcases mem_fibSimples.mp hπ with ⟨hsz, _, hsimp⟩
  have := permValAt_ne_of_sz hsz (by omega) (by omega) (show n - 1 ≠ n - 2 by omega)
  have := permValAt_ne_of_sz hsz (by omega) (by omega) (show n - 1 ≠ 0 by omega)
  have hv0 : permValAt π (n - 1) ≠ 0 := fun h ↦
    not_skew_cut_valAt hsz hsimp (by omega) (k := n - 1) (by omega) (by omega) fun i hi ↦ by
      have := permValAt_ne_of_sz hsz (by omega) (by omega) (show i ≠ n - 1 by omega); omega
  have := permValAt_lt_of_sz hsz (by omega : n - 1 < n); omega

private lemma gamma_prefix_pin {π : PatternPerm} {n : ℕ} (hsz : π.size = n) (hn : 6 ≤ n)
    (hsimp : π.IsSimplePerm) (h0 : permValAt π 0 = n - 2) (hk : permValAt π (n - 2) = n - 1)
    {q : ℕ} (hq_ge : 2 ≤ q) (hq_lt : q < n - 3)
    (hmid_gt : ∀ i j, 1 ≤ i → i < q → q ≤ j → j ≤ n - 3 → permValAt π i < permValAt π j)
    (hright_lt_0 : ∀ j, q ≤ j → j ≤ n - 3 → permValAt π j < n - 2) :
    q = 2 ∧ permValAt π 1 = 0 := by
  by_cases hall : ∀ i, 1 ≤ i → i < q → permValAt π i < permValAt π (n - 1)
  · rcases Nat.eq_or_lt_of_le hq_ge with rfl | hq2
    · refine ⟨rfl, ?_⟩; by_contra h1_pos
      obtain ⟨z, hz_lt, hz_val⟩ := exists_permValAt_eq hsz (by omega : 0 < n)
      have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz_val; omega
      have hz1 : z ≠ 1 := fun h ↦ by rw [h] at hz_val; omega
      have hzn2 : z ≠ n - 2 := fun h ↦ by rw [h] at hz_val; omega
      have hzn1 : z ≠ n - 1 := fun h ↦ by
        have := hall 1 le_rfl (by omega); rw [← h] at this; omega
      have := hmid_gt 1 z le_rfl (by omega) (by omega) (by omega); omega
    · exfalso
      refine not_nontrivial_interval_outside_valAt hsz hsimp (a := 1) (b := q - 1)
        (by omega) (by omega) (by omega) fun u hu houts ↦ Or.inr fun v h1 h2 ↦ ?_
      have hvq : v < q := by omega
      have := hmid_gt v q h1 hvq le_rfl (by omega)
      have := hright_lt_0 q le_rfl (by omega)
      rcases houts with hua | hbu
      · have : u = 0 := by omega
        rw [this]; omega
      · by_cases hu_le : u ≤ n - 3
        · exact hmid_gt v u h1 hvq (by omega) hu_le
        · rcases Nat.eq_or_lt_of_le (show n - 2 ≤ u by omega) with rfl | hu_gt
          · omega
          · have : u = n - 1 := by omega
            rw [this]; exact hall v h1 hvq
  · push Not at hall; rcases hall with ⟨i₀, hi₀1, hi₀q, hle⟩
    have hl_lt_i₀ : permValAt π (n - 1) < permValAt π i₀ := lt_of_le_of_ne hle fun h ↦ by
      have := permValAt_injOn_of_sz hsz (by omega) (by omega) h; omega
    exfalso
    refine not_nontrivial_interval_outside_valAt hsz hsimp hq_lt (by omega) (by omega)
      fun u hu houts ↦ ?_
    rcases houts with huq | hbu
    · by_cases hu0 : u = 0
      · exact Or.inr fun v hqv hvb ↦ by have := hright_lt_0 v hqv hvb; rw [hu0]; omega
      · exact Or.inl fun v hqv hvb ↦ hmid_gt u v (by omega) huq hqv hvb
    · rcases Nat.eq_or_lt_of_le (show n - 2 ≤ u by omega) with rfl | hu_gt
      · exact Or.inr fun v hqv hvb ↦ by have := hright_lt_0 v hqv hvb; omega
      · have : u = n - 1 := by omega
        exact Or.inl fun v hqv hvb ↦ this ▸ hl_lt_i₀.trans (hmid_gt i₀ v hi₀1 hi₀q hqv hvb)

/-- Every simple permutation of size $n \ge 5$ avoiding `{2413, 3412, 3421}` satisfies a unique
one of three structural cases for its initial and antepenultimate entries:
1. $\pi_2 = 1$ and $\pi_3 = n - 2$ (`(0, n - 3)` in 0-indexed values),
2. $\pi_2 = n - 3$ and $\pi_{n-2} = n - 2$ (`(n - 4, n - 3)`), or
3. $\pi_2 = 1$, $\pi_3 = n - 3$, and $\pi_{n-2} = n - 2$ (`(0, n - 4, n - 3)`). -/
theorem fibSimples_three_cases {n : ℕ} (hn : 5 ≤ n) {π : PatternPerm} (hπ : π ∈ fibSimples n) :
    let hsz := (mem_fibSimples.mp hπ).1
    let v1 := (π.perm ⟨1, hsz ▸ by omega⟩).val
    let v2 := (π.perm ⟨2, hsz ▸ by omega⟩).val
    let vn3 := (π.perm ⟨n - 3, hsz ▸ by omega⟩).val
    ((v1 = 0 ∧ v2 = n - 3) ∨ (v1 = n - 4 ∧ vn3 = n - 3) ∨
      (v1 = 0 ∧ v2 = n - 4 ∧ vn3 = n - 3)) ∧
    ¬ ((v1 = 0 ∧ v2 = n - 3) ∧ (v1 = n - 4 ∧ vn3 = n - 3)) ∧
    ¬ ((v1 = 0 ∧ v2 = n - 3) ∧ (v1 = 0 ∧ v2 = n - 4 ∧ vn3 = n - 3)) ∧
    ¬ ((v1 = n - 4 ∧ vn3 = n - 3) ∧ (v1 = 0 ∧ v2 = n - 4 ∧ vn3 = n - 3)) := by
  dsimp only; simp only [val_perm_eq_permValAt]
  have hk := fibSimples_valAt_sub_two (by omega) hπ
  have h0 := fibSimples_valAt_zero (by omega) hπ
  have ⟨hlast_lo, hlast_hi⟩ := valAt_last_bounds_of_mem_fibSimples (by omega) hπ
  rcases mem_fibSimples.mp hπ with ⟨hsz, hav, hsimp⟩
  refine ⟨?_, by omega, by omega, by omega⟩
  have hmid_lt : ∀ j, 1 ≤ j → j ≤ n - 3 → permValAt π j < n - 2 := fun j hj1 hj2 ↦ by
    have := permValAt_ne_of_sz hsz (by omega) (by omega) (show j ≠ 0 by omega)
    have := permValAt_ne_of_sz hsz (by omega) (by omega) (show j ≠ n - 2 by omega)
    have := permValAt_lt_of_sz hsz (by omega : j < n); omega
  have hlast_ne_n3 : permValAt π (n - 1) ≠ n - 3 := fun hl ↦
    not_nontrivial_interval_nat hsimp (a := 1) (b := n - 3) (by omega) (hsz ▸ by omega)
      (by rw [hsz]; omega) 0 fun v hv1 hv2 ↦ by
        have := hmid_lt v hv1 hv2
        have := permValAt_ne_of_sz hsz (by omega) (by omega) (show v ≠ n - 1 by omega); omega
  have hlast_lt_n3 : permValAt π (n - 1) < n - 3 := by omega
  obtain ⟨p, hp_lt, hp_val⟩ := exists_permValAt_eq hsz (by omega : n - 3 < n)
  have hp_ge1 : 1 ≤ p := by by_contra hp0; rw [show p = 0 by omega] at hp_val; omega
  have hp_le_n3 : p ≤ n - 3 := by
    have : p ≠ n - 2 := fun h ↦ by rw [h] at hp_val; omega
    have : p ≠ n - 1 := fun h ↦ by rw [h] at hp_val; omega
    omega
  rcases Nat.lt_or_eq_of_le hp_le_n3 with hp_lt3 | hp_eq
  · have hp_ne1 : p ≠ 1 := fun h ↦ not_adj_interval_valAt hsz hsimp (a := 0) (by omega)
      (by omega) (n - 3) (Or.inr (by omega)) (Or.inl (by rw [show 0 + 1 = p by omega, hp_val]))
    have hpin := gamma_prefix_pin hsz (by omega) hsimp h0 hk (q := p) (by omega) hp_lt3
      (fun i j hi1 hiq hqj hj_le ↦ by
        have hi_lt_p : permValAt π i < permValAt π p := by
          have := permValAt_ne_of_sz hsz (by omega) hp_lt (show i ≠ p by omega)
          have := hmid_lt i hi1 (by omega); omega
        rcases Nat.eq_or_lt_of_le hqj with rfl | hpj
        · exact hi_lt_p
        · exact permValAt_lt_of_avoid_quad hsz hav hiq hpj (by omega) (by omega) hi_lt_p
            (l := n - 1) (by rw [hp_val]; exact hlast_lt_n3))
      (fun j hqj hj_le ↦ hmid_lt j (by omega) hj_le)
    exact Or.inl ⟨hpin.2, by rw [← hpin.1, hp_val]⟩
  · have hn3_val : permValAt π (n - 3) = n - 3 := by rw [hp_eq] at hp_val; exact hp_val
    rcases Nat.eq_or_lt_of_le hn with rfl | hn6
    · have := hmid_lt 1 le_rfl (by omega)
      have := permValAt_ne_of_sz hsz (by omega) (by omega) (show (1 : ℕ) ≠ 5 - 3 by omega)
      have := permValAt_ne_of_sz hsz (by omega) (by omega) (show (1 : ℕ) ≠ 5 - 1 by omega)
      exact Or.inl ⟨by omega, by simpa using hn3_val⟩
    · have hlast_ne_n4 : permValAt π (n - 1) ≠ n - 4 := fun hl ↦
        not_nontrivial_interval_nat hsimp (a := 1) (b := n - 4) (by omega) (hsz ▸ by omega)
          (by rw [hsz]; omega) 0 fun v hv1 hv2 ↦ by
            have := hmid_lt v hv1 (by omega)
            have := permValAt_ne_of_sz hsz (by omega) (by omega) (show v ≠ n - 3 by omega)
            have := permValAt_ne_of_sz hsz (by omega) (by omega) (show v ≠ n - 1 by omega); omega
      have hlast_lt_n4 : permValAt π (n - 1) < n - 4 := by omega
      obtain ⟨m, hm_lt, hm_val⟩ := exists_permValAt_eq hsz (by omega : n - 4 < n)
      have hm_ge1 : 1 ≤ m := by by_contra hm0; rw [show m = 0 by omega] at hm_val; omega
      have hm_le_n4 : m ≤ n - 4 := by
        have : m ≠ n - 3 := fun h ↦ by rw [h] at hm_val; omega
        have : m ≠ n - 2 := fun h ↦ by rw [h] at hm_val; omega
        have : m ≠ n - 1 := fun h ↦ by rw [h] at hm_val; omega
        omega
      rcases Nat.eq_or_lt_of_le hm_ge1 with hm1 | hm_gt1
      · exact Or.inr (Or.inl ⟨by rw [hm1, hm_val], hn3_val⟩)
      · have hm_ne4 : m ≠ n - 4 := fun h ↦ not_adj_interval_valAt hsz hsimp (a := n - 4)
          (by omega) (by omega) (n - 4) (Or.inl (h ▸ hm_val))
          (Or.inr (by rw [show n - 4 + 1 = n - 3 by omega, hn3_val]))
        have hpin := gamma_prefix_pin hsz hn6 hsimp h0 hk (q := m) hm_gt1 (by omega)
          (fun i j hi1 him hmj hj_le ↦ by
            have hi_lt_m : permValAt π i < permValAt π m := by
              have := permValAt_ne_of_sz hsz (by omega) hm_lt (show i ≠ m by omega)
              have := permValAt_ne_of_sz hsz (by omega) (by omega) (show i ≠ n - 3 by omega)
              have := hmid_lt i hi1 (by omega); omega
            rcases Nat.eq_or_lt_of_le hmj with rfl | hmj'
            · exact hi_lt_m
            · rcases Nat.eq_or_lt_of_le hj_le with rfl | hj_lt3
              · omega
              · exact permValAt_lt_of_avoid_quad hsz hav him hmj' (by omega) (by omega) hi_lt_m
                  (l := n - 1) (by rw [hm_val]; exact hlast_lt_n4))
          (fun j hmj hj_le ↦ hmid_lt j (by omega) hj_le)
        exact Or.inr (Or.inr ⟨hpin.2, by rw [← hpin.1, hm_val], hn3_val⟩)

/-- The subset $A_n \subseteq Av_n^S(\{2413, 3412, 3421\})$ of permutations of size $n \ge 4$
beginning with $(n - 1, 1, n - 2)$ in 1-indexed notation (`(n - 2, 0, n - 3)` in 0-indexed
values). -/
def fibSetA (n : ℕ) : Finset PatternPerm :=
  (fibSimples n).filter fun π ↦ ∃ _ : 4 ≤ π.size,
    (π.perm ⟨0, by omega⟩).val = π.size - 2 ∧ (π.perm ⟨1, by omega⟩).val = 0 ∧
    (π.perm ⟨2, by omega⟩).val = π.size - 3

theorem fibSetA_def (n : ℕ) : fibSetA n = (fibSimples n).filter fun π ↦ ∃ _ : 4 ≤ π.size,
    (π.perm ⟨0, by omega⟩).val = π.size - 2 ∧ (π.perm ⟨1, by omega⟩).val = 0 ∧
    (π.perm ⟨2, by omega⟩).val = π.size - 3 := by rfl

@[simp, grind =] theorem mem_fibSetA {n : ℕ} {π : PatternPerm} :
    π ∈ fibSetA n ↔ π ∈ fibSimples n ∧ ∃ _ : 4 ≤ π.size,
      (π.perm ⟨0, by omega⟩).val = π.size - 2 ∧ (π.perm ⟨1, by omega⟩).val = 0 ∧
      (π.perm ⟨2, by omega⟩).val = π.size - 3 := Finset.mem_filter

/-- The subset $B_n \subseteq Av_n^S(\{2413, 3412, 3421\})$ of permutations of size $n \ge 4$
beginning with $(n - 1, n - 3)$ in 1-indexed notation (`(n - 2, n - 4)` in 0-indexed values). -/
def fibSetB (n : ℕ) : Finset PatternPerm :=
  (fibSimples n).filter fun π ↦ ∃ _ : 4 ≤ π.size,
    (π.perm ⟨0, by omega⟩).val = π.size - 2 ∧ (π.perm ⟨1, by omega⟩).val = π.size - 4

theorem fibSetB_def (n : ℕ) : fibSetB n = (fibSimples n).filter fun π ↦ ∃ _ : 4 ≤ π.size,
    (π.perm ⟨0, by omega⟩).val = π.size - 2 ∧ (π.perm ⟨1, by omega⟩).val = π.size - 4 := by rfl

@[simp, grind =] theorem mem_fibSetB {n : ℕ} {π : PatternPerm} :
    π ∈ fibSetB n ↔ π ∈ fibSimples n ∧ ∃ _ : 4 ≤ π.size,
      (π.perm ⟨0, by omega⟩).val = π.size - 2 ∧
      (π.perm ⟨1, by omega⟩).val = π.size - 4 := Finset.mem_filter

/-- The subset $C_n \subseteq Av_n^S(\{2413, 3412, 3421\})$ of permutations of size $n \ge 4$
beginning with $(n - 1, 1, n - 3)$ in 1-indexed notation (`(n - 2, 0, n - 4)` in 0-indexed
values). -/
def fibSetC (n : ℕ) : Finset PatternPerm :=
  (fibSimples n).filter fun π ↦ ∃ _ : 4 ≤ π.size,
    (π.perm ⟨0, by omega⟩).val = π.size - 2 ∧ (π.perm ⟨1, by omega⟩).val = 0 ∧
    (π.perm ⟨2, by omega⟩).val = π.size - 4

theorem fibSetC_def (n : ℕ) : fibSetC n = (fibSimples n).filter fun π ↦ ∃ _ : 4 ≤ π.size,
    (π.perm ⟨0, by omega⟩).val = π.size - 2 ∧ (π.perm ⟨1, by omega⟩).val = 0 ∧
    (π.perm ⟨2, by omega⟩).val = π.size - 4 := by rfl

@[simp, grind =] theorem mem_fibSetC {n : ℕ} {π : PatternPerm} :
    π ∈ fibSetC n ↔ π ∈ fibSimples n ∧ ∃ _ : 4 ≤ π.size,
      (π.perm ⟨0, by omega⟩).val = π.size - 2 ∧ (π.perm ⟨1, by omega⟩).val = 0 ∧
      (π.perm ⟨2, by omega⟩).val = π.size - 4 := Finset.mem_filter

theorem fibSetA_subset_fibSimples (n : ℕ) : fibSetA n ⊆ fibSimples n := Finset.filter_subset _ _
theorem fibSetB_subset_fibSimples (n : ℕ) : fibSetB n ⊆ fibSimples n := Finset.filter_subset _ _
theorem fibSetC_subset_fibSimples (n : ℕ) : fibSetC n ⊆ fibSimples n := Finset.filter_subset _ _

/-- The sets $A_n$ and $B_n$ are disjoint for every $n$. -/
theorem disjoint_fibSetA_fibSetB (n : ℕ) : Disjoint (fibSetA n) (fibSetB n) := by
  rw [Finset.disjoint_left]; intro π hA hB
  rcases mem_fibSetA.mp hA with ⟨hπ, h4, _, h1A, h2A⟩
  rcases mem_fibSetB.mp hB with ⟨_, _, _, h1B⟩
  rcases Nat.eq_or_lt_of_le h4 with hsz4 | hsz5
  · rcases (isSimplePerm_iff_of_size_eq_four hsz4.symm).mp (mem_fibSimples.mp hπ).2.2 with
      rfl | rfl
    · have hv : (perm2413.perm ⟨2, _⟩).val = 0 := val_perm_perm2413 ⟨2, by decide⟩
      rw [hv, size_perm2413] at h2A; omega
    · have hv : (perm3142.perm ⟨2, _⟩).val = 3 := val_perm_perm3142 ⟨2, by decide⟩
      rw [hv, size_perm3142] at h2A; omega
  · omega

/-- The sets $A_n$ and $C_n$ are disjoint for every $n$. -/
theorem disjoint_fibSetA_fibSetC (n : ℕ) : Disjoint (fibSetA n) (fibSetC n) := by
  rw [Finset.disjoint_left]; intro π hA hC
  rcases mem_fibSetA.mp hA with ⟨_, h4, _, _, h2A⟩
  rcases mem_fibSetC.mp hC with ⟨_, _, _, _, h2C⟩; omega

/-- The sets $B_n$ and $C_n$ are disjoint for every $n$. -/
theorem disjoint_fibSetB_fibSetC (n : ℕ) : Disjoint (fibSetB n) (fibSetC n) := by
  rw [Finset.disjoint_left]; intro π hB hC
  rcases mem_fibSetB.mp hB with ⟨_, h4, _, h1B⟩
  rcases mem_fibSetC.mp hC with ⟨_, _, _, h1C, h2C⟩
  rcases Nat.eq_or_lt_of_le h4 with hsz4 | hsz5
  · have hidx := congrArg Fin.val (π.perm.injective (Fin.ext (by omega) :
      π.perm ⟨1, by omega⟩ = π.perm ⟨2, by omega⟩))
    dsimp at hidx; omega
  · omega

/-- For every $n \ge 4$, $Av_n^S(\{2413, 3412, 3421\})$ is the union $A_n \cup B_n \cup C_n$. -/
theorem fibSimples_eq_union_fibSet {n : ℕ} (hn : 4 ≤ n) :
    fibSimples n = fibSetA n ∪ fibSetB n ∪ fibSetC n := by
  ext π; simp only [Finset.mem_union]; refine ⟨fun hπ ↦ ?_, ?_⟩
  · have hsz := (mem_fibSimples.mp hπ).1
    have ⟨_, h0⟩ := fibSimples_val_perm_sub_two_and_zero hn hπ
    rcases Nat.eq_or_lt_of_le hn with rfl | hn5
    · rcases (isSimplePerm_iff_of_size_eq_four hsz).mp (mem_fibSimples.mp hπ).2.2 with
        rfl | rfl
      · exfalso
        exact (avoids_iff.mp ((avoidsFinset_fibBasis_iff _).mp (mem_fibSimples.mp hπ).2.1).1)
          le_rfl
      · exact Or.inl (Or.inr (mem_fibSetB.mpr ⟨hπ, by decide, by decide, by decide⟩))
    · rcases (fibSimples_three_cases hn5 hπ).1 with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2, _⟩
      · exact Or.inl (Or.inl (mem_fibSetA.mpr ⟨hπ, by omega, by simpa [hsz] using h0, h1,
          by simpa [hsz] using h2⟩))
      · exact Or.inl (Or.inr (mem_fibSetB.mpr ⟨hπ, by omega, by simpa [hsz] using h0,
          by simpa [hsz] using h1⟩))
      · exact Or.inr (mem_fibSetC.mpr ⟨hπ, by omega, by simpa [hsz] using h0, h1,
          by simpa [hsz] using h2⟩)
  · rintro ((h | h) | h)
    · exact fibSetA_subset_fibSimples n h
    · exact fibSetB_subset_fibSimples n h
    · exact fibSetC_subset_fibSimples n h

/-- For every $n \ge 4$, $|Av_n^S(P)| = |A_n| + |B_n| + |C_n|$. -/
theorem card_fibSimples_eq_add_cards {n : ℕ} (hn : 4 ≤ n) :
    (fibSimples n).card = (fibSetA n).card + (fibSetB n).card + (fibSetC n).card := by
  rw [fibSimples_eq_union_fibSet hn, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint (disjoint_fibSetA_fibSetB n)]
  exact Finset.disjoint_union_left.mpr ⟨disjoint_fibSetA_fibSetC n, disjoint_fibSetB_fibSetC n⟩

lemma val_perm_sub_three_of_mem_fibSetB {n : ℕ} (hn : 5 ≤ n) {π : PatternPerm}
    (hπ : π ∈ fibSetB n) :
    (π.perm ⟨n - 3, by rw [(mem_fibSimples.mp (mem_fibSetB.mp hπ).1).1]; omega⟩).val = n - 3 := by
  rcases mem_fibSetB.mp hπ with ⟨hπS, _, _, h1B⟩
  have hsz := (mem_fibSimples.mp hπS).1
  rcases (fibSimples_three_cases hn hπS).1 with _ | ⟨_, hn3⟩ | _ <;> first | exact hn3 | omega

lemma val_perm_sub_three_of_mem_fibSetC {n : ℕ} (hn : 5 ≤ n) {π : PatternPerm}
    (hπ : π ∈ fibSetC n) :
    (π.perm ⟨n - 3, by rw [(mem_fibSimples.mp (mem_fibSetC.mp hπ).1).1]; omega⟩).val = n - 3 := by
  rcases mem_fibSetC.mp hπ with ⟨hπS, _, _, _, h2C⟩
  have hsz := (mem_fibSimples.mp hπS).1
  rcases (fibSimples_three_cases hn hπS).1 with _ | ⟨_, hn3⟩ | ⟨_, _, hn3⟩ <;>
    first | exact hn3 | omega

end Papers.arxiv_2101_12061
