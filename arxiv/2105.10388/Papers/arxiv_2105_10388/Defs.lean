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

public import Papers.arxiv_2105_10388.AdmissibleSets

/-!
# Pinnacle Counting Families, Boundary Gaps, and Admissible Orderings

Counting families, fibers, boundary values, and gap parameters for pinnacle sets on the symmetric
group `Equiv.Perm (Fin n)` under standard Lean axioms (re-exporting `PermStats` and
`AdmissibleSets`):

- Counting families and fibers: `Papers.arxiv_2105_10388.admissiblePinnacleSets`
  (`\mathcal{A}_n`), `Papers.arxiv_2105_10388.pinnacleMaxCardSets` (`\mathfrak{P}(m, d)`),
  `Papers.arxiv_2105_10388.pinnacleMaxCardCount` (`\mathfrak{p}(m, d)`),
  `Papers.arxiv_2105_10388.pinnaclePermCount` (`p_S(n)`),
  `Papers.arxiv_2105_10388.isAdmissibleValePair`,
  `Papers.arxiv_2105_10388.admissibleValeSets` (`\mathcal{V}_n(S)`), and
  `Papers.arxiv_2105_10388.admissibleOrderings` (`\mathcal{O}(S)`).
- Boundary values `s_0 = 0`, `s_1 < ⋯ < s_d`, `s_{d+1} = n + 1`
  (`Papers.arxiv_2105_10388.pinnacleBoundary`) and gap sizes `n_i = s_{i+1} - s_i - 1`
  (`Papers.arxiv_2105_10388.pinnacleGap`).
- Concrete benchmarks (`18524376` and `S = {3, 5, 7}`).

## Main declarations

- `Papers.arxiv_2105_10388.admissiblePinnacleSets`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardSets`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardCount`,
  `Papers.arxiv_2105_10388.pinnaclePermCount`,
  `Papers.arxiv_2105_10388.isAdmissibleValePair`,
  `Papers.arxiv_2105_10388.admissibleValeSets`,
  `Papers.arxiv_2105_10388.admissibleOrderings`.
- `Papers.arxiv_2105_10388.pinnacleBoundary`, `Papers.arxiv_2105_10388.pinnacleGap`,
  `Papers.arxiv_2105_10388.pinnacleGap_eq_of_lt_card`,
  `Papers.arxiv_2105_10388.pinnacleBoundary_strictMono`,
  `Papers.arxiv_2105_10388.sum_pinnacleGap`,
  `Papers.arxiv_2105_10388.sum_pinnacleGap_prefix`.
- `Papers.arxiv_2105_10388.perm18524376`,
  `Papers.arxiv_2105_10388.peakSet_and_pinnacleSet_perm18524376`,
  `Papers.arxiv_2105_10388.perm4513276`,
  `Papers.arxiv_2105_10388.admissibleOrderings_357_witnesses`.

## Source correspondence

`main.tex`:
- Section 1 (lines 648–675): `admissiblePinnacleSets` (`\mathcal{A}_n`), `pinnacleMaxCardCount`
  (`\mathfrak{p}(m, d)`), `card_admissiblePinnacleSets_max_eq_pinnacleMaxCardCount` (invariance of
  `\mathfrak{p}(m, d)` for `n ≥ m`, lines 657–660), `pinnaclePermCount` (`p_S(n)`),
  `admissibleOrderings` (`\mathcal{O}(S)`), and Section 1 benchmark witnesses (`18524376` and
  `S = {3, 5, 7}`).
- Section 3 (lines 972–975): `pinnacleMaxCardSets` (`\mathfrak{P}(m, d)`).
- Section 4 (lines 1014–1016, 1350–1356): `pinnacleBoundary` (`s_i`), `pinnacleGap` (`n_i`),
  `isAdmissibleValePair`, and `admissibleValeSets` (`\mathcal{V}_n(S)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10388

section FamiliesAndOrderings

/-- The finset `\mathcal{A}_n` of all pinnacle sets realized by permutations in
`Equiv.Perm (Fin n)`. -/
def admissiblePinnacleSets (n : ℕ) : Finset (Finset ℕ) :=
  Finset.univ.image (pinnacleSet (n := n))

theorem admissiblePinnacleSets_def (n : ℕ) :
    admissiblePinnacleSets n = Finset.univ.image (pinnacleSet (n := n)) := rfl

@[simp, grind =] theorem mem_admissiblePinnacleSets_iff {n : ℕ} {S : Finset ℕ} :
    S ∈ admissiblePinnacleSets n ↔ ∃ π : Equiv.Perm (Fin n), pinnacleSet π = S := by
  simp [admissiblePinnacleSets_def]

/-- For `1 ≤ n`, a finset `S` belongs to `admissiblePinnacleSets n` if and only if `S` is an
admissible pinnacle set and `S ⊆ [1, n]`. -/
theorem mem_admissiblePinnacleSets_iff_admissible {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} :
    S ∈ admissiblePinnacleSets n ↔ IsAdmissiblePinnacleSet S ∧ S ⊆ Finset.Icc 1 n := by
  rw [mem_admissiblePinnacleSets_iff]
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨⟨n, π, hn, rfl⟩, (pinnacleSet_subset_Icc π).trans fun x hx ↦ ?_⟩
    rw [Finset.mem_Icc] at hx ⊢; omega
  · rintro ⟨⟨n', π', _, rfl⟩, hsub⟩
    rcases le_total n' n with hle | hge
    · exact ⟨extendPerm hle π', pinnacleSet_extendPerm hle π'⟩
    · obtain ⟨π, _, hs⟩ := exists_perm_pinnacleWord_eq_of_subset hge π' hsub
      exact ⟨π, hs⟩

/-- Every admissible pinnacle set `S ∈ admissiblePinnacleSets n` (`1 ≤ n`) satisfies
`2 * |S| + 1 ≤ n`. -/
theorem two_mul_card_add_one_le_of_mem_admissiblePinnacleSets {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n) :
    2 * S.card + 1 ≤ n := by
  obtain ⟨hadm, hsub⟩ := (mem_admissiblePinnacleSets_iff_admissible hn).mp hS
  by_cases hne : S.Nonempty
  · let i_last : Fin S.card := ⟨S.card - 1, Nat.sub_lt hne.card_pos Nat.one_pos⟩
    have hgt := (isAdmissiblePinnacleSet_iff S).mp hadm i_last
    have hle_n := (Finset.mem_Icc.mp (hsub (Finset.orderEmbOfFin_mem S rfl i_last))).2
    have hval : i_last.val + 1 = S.card := Nat.sub_add_cancel hne.card_pos
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simpa using hn

/-- The finset `\mathfrak{P}(m, d)` of admissible pinnacle sets `S` with maximum `m` and
cardinality `d`. -/
def pinnacleMaxCardSets (m d : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 m).powerset.filter fun S ↦
    IsAdmissiblePinnacleSet S ∧ (∃ h : S.Nonempty, S.max' h = m) ∧ S.card = d

theorem pinnacleMaxCardSets_def (m d : ℕ) :
    pinnacleMaxCardSets m d =
      (Finset.Icc 1 m).powerset.filter fun S ↦
        IsAdmissiblePinnacleSet S ∧ (∃ h : S.Nonempty, S.max' h = m) ∧ S.card = d := rfl

@[simp, grind =] theorem mem_pinnacleMaxCardSets_iff {m d : ℕ} {S : Finset ℕ} :
    S ∈ pinnacleMaxCardSets m d ↔
      IsAdmissiblePinnacleSet S ∧ (∃ h : S.Nonempty, S.max' h = m) ∧ S.card = d := by
  rw [pinnacleMaxCardSets_def, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun s hs ↦ ?_, h⟩⟩
  obtain ⟨hadm, ⟨hne, hmax⟩, _⟩ := h
  have h3 := three_le_of_mem_of_isAdmissiblePinnacleSet hadm s hs
  have hle : s ≤ m := hmax ▸ Finset.le_max' S s hs
  rw [Finset.mem_Icc]; omega

/-- The count `\mathfrak{p}(m, d) = |\mathfrak{P}(m, d)|` of admissible pinnacle sets with maximum
`m` and cardinality `d`. -/
def pinnacleMaxCardCount (m d : ℕ) : ℕ := (pinnacleMaxCardSets m d).card

theorem pinnacleMaxCardCount_def (m d : ℕ) :
    pinnacleMaxCardCount m d = (pinnacleMaxCardSets m d).card := rfl

/-- For every `n ≥ m` with `1 ≤ n`, the number of `S ∈ admissiblePinnacleSets n` having maximum `m`
and cardinality `d` equals `pinnacleMaxCardCount m d`, independent of `n`. -/
theorem card_admissiblePinnacleSets_max_eq_pinnacleMaxCardCount {n m d : ℕ}
    (hn : 1 ≤ n) (hmn : m ≤ n) :
    ((admissiblePinnacleSets n).filter
        (fun S ↦ (∃ h : S.Nonempty, S.max' h = m) ∧ S.card = d)).card =
      pinnacleMaxCardCount m d := by
  rw [pinnacleMaxCardCount_def]; congr 1; ext S
  rw [Finset.mem_filter, mem_admissiblePinnacleSets_iff_admissible hn, mem_pinnacleMaxCardSets_iff]
  refine ⟨fun ⟨⟨hadm, _⟩, hrest⟩ ↦ ⟨hadm, hrest⟩,
    fun ⟨hadm, hrest⟩ ↦ ⟨⟨hadm, fun s hs ↦ ?_⟩, hrest⟩⟩
  obtain ⟨⟨hne, hmax⟩, _⟩ := hrest
  have h3 := three_le_of_mem_of_isAdmissiblePinnacleSet hadm s hs
  have hle : s ≤ m := hmax ▸ Finset.le_max' S s hs
  rw [Finset.mem_Icc]; omega

/-- The number `p_S(n)` of permutations `π : Equiv.Perm (Fin n)` having pinnacle set `S`. -/
def pinnaclePermCount (S : Finset ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ pinnacleSet π = S)).card

theorem pinnaclePermCount_def (S : Finset ℕ) (n : ℕ) :
    pinnaclePermCount S n =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ pinnacleSet π = S)).card := rfl

/-- A pair `(S, T)` of finsets is `n`-admissible if `pinnacleSet π = S` and `valeSet π = T` for
some `π : Equiv.Perm (Fin n)`. -/
def isAdmissibleValePair (n : ℕ) (S T : Finset ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), pinnacleSet π = S ∧ valeSet π = T

theorem isAdmissibleValePair_def (n : ℕ) (S T : Finset ℕ) :
    isAdmissibleValePair n S T ↔
      ∃ π : Equiv.Perm (Fin n), pinnacleSet π = S ∧ valeSet π = T := Iff.rfl

/-- Computable decidability of `isAdmissibleValePair`. -/
instance instDecidableIsAdmissibleValePair (n : ℕ) (S T : Finset ℕ) :
    Decidable (isAdmissibleValePair n S T) :=
  inferInstanceAs (Decidable (∃ π : Equiv.Perm (Fin n), pinnacleSet π = S ∧ valeSet π = T))

/-- The finset `\mathcal{V}_n(S)` of all vale sets `T` such that `(S, T)` is `n`-admissible. -/
def admissibleValeSets (n : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ pinnacleSet π = S)).image valeSet

theorem admissibleValeSets_def (n : ℕ) (S : Finset ℕ) :
    admissibleValeSets n S =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ pinnacleSet π = S)).image valeSet := rfl

@[simp, grind =] theorem mem_admissibleValeSets_iff {n : ℕ} {S T : Finset ℕ} :
    T ∈ admissibleValeSets n S ↔ isAdmissibleValePair n S T := by
  simp [admissibleValeSets_def, isAdmissibleValePair_def]

/-- The finset `\mathcal{O}(S)` of admissible pinnacle orderings of `S`, consisting of all words
`σ` realized as `pinnacleWord π` for some permutation `π` with `pinnacleSet π = S`. -/
def admissibleOrderings (S : Finset ℕ) : Finset (List ℕ) :=
  let n₀ := max 1 (S.sup id)
  (S.sort (· ≤ ·)).permutations.toFinset.filter fun σ ↦
    ∃ π : Equiv.Perm (Fin n₀), pinnacleSet π = S ∧ pinnacleWord π = σ

theorem admissibleOrderings_def (S : Finset ℕ) :
    admissibleOrderings S =
      (S.sort (· ≤ ·)).permutations.toFinset.filter fun σ ↦
        ∃ π : Equiv.Perm (Fin (max 1 (S.sup id))), pinnacleSet π = S ∧ pinnacleWord π = σ := rfl

@[simp, grind =] theorem mem_admissibleOrderings_iff {S : Finset ℕ} {σ : List ℕ} :
    σ ∈ admissibleOrderings S ↔
      ∃ (n : ℕ) (π : Equiv.Perm (Fin n)),
        1 ≤ n ∧ pinnacleSet π = S ∧ pinnacleWord π = σ := by
  rw [admissibleOrderings_def, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  set n₀ := max 1 (S.sup id)
  constructor
  · rintro ⟨_, π, hs, hw⟩; exact ⟨n₀, π, le_max_left 1 _, hs, hw⟩
  · rintro ⟨n, π, _, rfl, rfl⟩
    refine ⟨perm_pinnacleWord_sort π, ?_⟩
    have hsub : pinnacleSet π ⊆ Finset.Icc 1 n₀ := fun s hs ↦ by
      have h3 := (Finset.mem_Icc.mp (pinnacleSet_subset_Icc π hs)).1
      have hsup : s ≤ (pinnacleSet π).sup id := Finset.le_sup (f := id) hs
      have hmax : (pinnacleSet π).sup id ≤ n₀ := le_max_right 1 _
      rw [Finset.mem_Icc]; omega
    rcases le_total n n₀ with hle | hge
    · exact ⟨extendPerm hle π, pinnacleSet_extendPerm hle π, pinnacleWord_extendPerm hle π⟩
    · obtain ⟨π₀, hw, hs⟩ := exists_perm_pinnacleWord_eq_of_subset hge π hsub
      exact ⟨π₀, hs, hw⟩

/-- When `1 ≤ n` and `S ⊆ [1, n]`, a word `σ` is an admissible pinnacle ordering of `S` if and only
if `σ = pinnacleWord π` for some `π : Equiv.Perm (Fin n)` with `pinnacleSet π = S`. -/
theorem mem_admissibleOrderings_iff_of_subset {S : Finset ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hS : S ⊆ Finset.Icc 1 n) {σ : List ℕ} :
    σ ∈ admissibleOrderings S ↔
      ∃ π : Equiv.Perm (Fin n), pinnacleSet π = S ∧ pinnacleWord π = σ := by
  rw [mem_admissibleOrderings_iff]
  constructor
  · rintro ⟨n', π', _, rfl, rfl⟩
    rcases le_total n' n with hle | hge
    · exact ⟨extendPerm hle π', pinnacleSet_extendPerm hle π', pinnacleWord_extendPerm hle π'⟩
    · obtain ⟨π, hw, hs⟩ := exists_perm_pinnacleWord_eq_of_subset hge π' hS
      exact ⟨π, hs, hw⟩
  · rintro ⟨π, hs, hw⟩; exact ⟨n, π, hn, hs, hw⟩

end FamiliesAndOrderings

/-! ### Boundary values `s_i` and gap parameters `n_i = s_{i+1} - s_i - 1` -/

section PinnacleBoundariesAndGaps

/-- The augmented pinnacle boundary sequence `s_0 = 0`, `s_i` (`1 ≤ i ≤ |S|`) given by the `i`-th
smallest element of `S`, and `s_i = n + 1` for `i > |S|`. -/
def pinnacleBoundary (S : Finset ℕ) (n i : ℕ) : ℕ :=
  if i = 0 then 0
  else if h : i - 1 < S.card then S.orderEmbOfFin rfl ⟨i - 1, h⟩
  else n + 1

theorem pinnacleBoundary_def (S : Finset ℕ) (n i : ℕ) :
    pinnacleBoundary S n i =
      if i = 0 then 0
      else if h : i - 1 < S.card then S.orderEmbOfFin rfl ⟨i - 1, h⟩
      else n + 1 := rfl

@[simp, grind =] theorem pinnacleBoundary_zero (S : Finset ℕ) (n : ℕ) :
    pinnacleBoundary S n 0 = 0 := rfl

@[simp, grind =] theorem pinnacleBoundary_of_lt (S : Finset ℕ) (n : ℕ) {i : ℕ}
    (hi0 : 0 < i) (hi : i - 1 < S.card) :
    pinnacleBoundary S n i = S.orderEmbOfFin rfl ⟨i - 1, hi⟩ := by
  simp [pinnacleBoundary_def, Nat.ne_of_gt hi0, hi]

@[simp, grind =] theorem pinnacleBoundary_card_add_one (S : Finset ℕ) (n : ℕ) :
    pinnacleBoundary S n (S.card + 1) = n + 1 := by simp [pinnacleBoundary_def]

/-- When `S ⊆ [1, n]`, `pinnacleBoundary S n` is strictly increasing on `0, 1, …, |S| + 1`. -/
theorem pinnacleBoundary_strictMono {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n)
    {i j : ℕ} (hij : i < j) (hj : j ≤ S.card + 1) :
    pinnacleBoundary S n i < pinnacleBoundary S n j := by
  by_cases hi0 : i = 0
  · subst hi0; rw [pinnacleBoundary_zero]
    by_cases hjc : j - 1 < S.card
    · rw [pinnacleBoundary_of_lt S n hij hjc]
      exact (Finset.mem_Icc.mp (hS (Finset.orderEmbOfFin_mem S rfl ⟨j - 1, hjc⟩))).1
    · have hj_eq : j = S.card + 1 := by omega
      rw [hj_eq, pinnacleBoundary_card_add_one]; omega
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    have hic : i - 1 < S.card := by omega
    rw [pinnacleBoundary_of_lt S n hi_pos hic]
    by_cases hjc : j - 1 < S.card
    · rw [pinnacleBoundary_of_lt S n (lt_trans hi_pos hij) hjc]
      exact (S.orderEmbOfFin rfl).lt_iff_lt.mpr (by simp; omega)
    · have hj_eq : j = S.card + 1 := by omega
      rw [hj_eq, pinnacleBoundary_card_add_one]
      have hle_n := (Finset.mem_Icc.mp (hS (Finset.orderEmbOfFin_mem S rfl ⟨i - 1, hic⟩))).2
      omega

/-- The `i`-th pinnacle gap `n_i = s_{i+1} - s_i - 1` counting non-pinnacle values strictly between
`s_i` and `s_{i+1}`. -/
def pinnacleGap (S : Finset ℕ) (n i : ℕ) : ℕ :=
  pinnacleBoundary S n (i + 1) - pinnacleBoundary S n i - 1

theorem pinnacleGap_def (S : Finset ℕ) (n i : ℕ) :
    pinnacleGap S n i = pinnacleBoundary S n (i + 1) - pinnacleBoundary S n i - 1 := rfl

/-- For `i < |S|`, the `i`-th pinnacle gap `n_i = s_{i+1} - s_i - 1` depends only on `S` and `i`,
and is independent of the ambient symmetric group size `n`. -/
theorem pinnacleGap_eq_of_lt_card {S : Finset ℕ} (n₁ n₂ : ℕ) {i : ℕ} (hi : i < S.card) :
    pinnacleGap S n₁ i = pinnacleGap S n₂ i := by
  have hb1 : pinnacleBoundary S n₁ (i + 1) = pinnacleBoundary S n₂ (i + 1) := by
    rw [pinnacleBoundary_of_lt S n₁ (Nat.succ_pos i) (by simpa using hi),
      pinnacleBoundary_of_lt S n₂ (Nat.succ_pos i) (by simpa using hi)]
  have hb0 : pinnacleBoundary S n₁ i = pinnacleBoundary S n₂ i := by
    by_cases hi0 : i = 0
    · subst hi0; rfl
    · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
      have hic : i - 1 < S.card := by omega
      rw [pinnacleBoundary_of_lt S n₁ hipos hic, pinnacleBoundary_of_lt S n₂ hipos hic]
  rw [pinnacleGap_def, pinnacleGap_def, hb1, hb0]

private lemma sum_pinnacleGap_of_strictMono {S : Finset ℕ} {n k : ℕ}
    (hmono : ∀ i < k, pinnacleBoundary S n i < pinnacleBoundary S n (i + 1)) :
    k ≤ pinnacleBoundary S n k ∧
      ∑ i ∈ Finset.range k, pinnacleGap S n i = pinnacleBoundary S n k - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hle, hsum⟩ := ih fun i hi ↦ hmono i (Nat.lt_succ_of_lt hi)
    have hlt := hmono k (Nat.lt_succ_self k)
    refine ⟨by omega, ?_⟩
    rw [Finset.sum_range_succ, hsum, pinnacleGap_def]; omega

/-- For `k ≤ |S|` and `S` consisting of positive integers, the prefix sum of the first `k` pinnacle
gaps equals `s_k - k`. -/
theorem sum_pinnacleGap_prefix {S : Finset ℕ} {n k : ℕ}
    (hk : k ≤ S.card) (hpos : ∀ s ∈ S, 0 < s) :
    ∑ i ∈ Finset.range k, pinnacleGap S n i = pinnacleBoundary S n k - k :=
  (sum_pinnacleGap_of_strictMono fun i hi ↦ by
    have hic : i < S.card := lt_of_lt_of_le hi hk
    by_cases hi0 : i = 0
    · subst hi0
      rw [pinnacleBoundary_zero, pinnacleBoundary_of_lt S n Nat.one_pos (by simpa using hic)]
      exact hpos _ (Finset.orderEmbOfFin_mem S rfl _)
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      rw [pinnacleBoundary_of_lt S n hi_pos (by omega),
        pinnacleBoundary_of_lt S n (Nat.succ_pos i) (by simpa using hic)]
      exact (S.orderEmbOfFin rfl).lt_iff_lt.mpr (by simp; omega)).2

/-- When `S ⊆ [1, n]`, the sum of all `|S| + 1` pinnacle gaps `n_0 + n_1 + ⋯ + n_{|S|}` equals
`n - |S|`. -/
theorem sum_pinnacleGap {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n) :
    ∑ i ∈ Finset.range (S.card + 1), pinnacleGap S n i = n - S.card := by
  have h := (sum_pinnacleGap_of_strictMono (S := S) (n := n) (k := S.card + 1) fun i hi ↦
    pinnacleBoundary_strictMono hS (Nat.lt_succ_self i) (Nat.succ_le_of_lt hi)).2
  rw [h, pinnacleBoundary_card_add_one]; omega

end PinnacleBoundariesAndGaps

/-! ### Concrete Section 1 benchmark witnesses -/

section BenchmarkWitnesses

/-- The benchmark permutation `π = 18524376` in `Equiv.Perm (Fin 8)` (0-based word
`[0, 7, 4, 1, 3, 2, 6, 5]`). -/
def perm18524376 : Equiv.Perm (Fin 8) :=
  Equiv.Perm.ofWord [0, 7, 4, 1, 3, 2, 6, 5] (by decide)

/-- On `π = 18524376`, `peakSet = {2, 5, 7}`, `pinnacleSet = {4, 7, 8}`,
`pinnacleWord = [8, 4, 7]`, and `valeSet = {1, 2, 3, 6}`. -/
theorem peakSet_and_pinnacleSet_perm18524376 :
    peakSet perm18524376 = {2, 5, 7} ∧
      pinnacleSet perm18524376 = {4, 7, 8} ∧
      pinnacleWord perm18524376 = [8, 4, 7] ∧
      valeSet perm18524376 = {1, 2, 3, 6} := by decide

/-- The benchmark permutation `π = 4513276` in `Equiv.Perm (Fin 7)` (0-based word
`[3, 4, 0, 2, 1, 6, 5]`) realizing the ordering `537` of `{3, 5, 7}`. -/
def perm4513276 : Equiv.Perm (Fin 7) :=
  Equiv.Perm.ofWord [3, 4, 0, 2, 1, 6, 5] (by decide)

/-- Positive and negative admissibility witnesses: `{3, 5, 7}` is admissible while `{2, 5, 7}` is
not; `[5, 3, 7] ∈ admissibleOrderings {3, 5, 7}` (witnessed by `4513276`), whereas
`[3, 7, 5] ∉ admissibleOrderings {3, 5, 7}`. -/
theorem admissibleOrderings_357_witnesses :
    IsAdmissiblePinnacleSet {3, 5, 7} ∧
      ¬ IsAdmissiblePinnacleSet {2, 5, 7} ∧
      [5, 3, 7] ∈ admissibleOrderings {3, 5, 7} ∧
      [3, 7, 5] ∉ admissibleOrderings {3, 5, 7} := by
  have hsub : ({3, 5, 7} : Finset ℕ) ⊆ Finset.Icc 1 7 := by decide
  refine ⟨by decide, by decide,
    (mem_admissibleOrderings_iff_of_subset (by decide) hsub).mpr
      ⟨perm4513276, by decide, by decide⟩,
    fun hmem ↦ ?_⟩
  obtain ⟨π, hpin, hword⟩ := (mem_admissibleOrderings_iff_of_subset (by decide) hsub).mp hmem
  have hcard_pk : (peakSet π).card = 3 := by
    rw [← card_pinnacleSet_eq_card_peakSet π, hpin]; decide
  have hpk_sub : peakSet π ⊆ {2, 3, 4, 5, 6} := fun k hk ↦ by
    have hIcc := Finset.mem_Icc.mp (peakSet_subset_Icc π hk)
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]; omega
  have hfin : ∀ A ∈ ({2, 3, 4, 5, 6} : Finset ℕ).powerset,
      A.card = 3 → (∀ k ∈ A, k + 1 ∉ A) → A = {2, 4, 6} := by decide
  have hpk_eq : peakSet π = {2, 4, 6} :=
    hfin (peakSet π) (Finset.mem_powerset.mpr hpk_sub) hcard_pk
      (fun k hk ↦ not_mem_peakSet_add_one π hk)
  have hp_iff : ∀ i : Fin 7, π.IsPeakAt i ↔ i = 1 ∨ i = 3 ∨ i = 5 := fun i ↦ by
    have hm : i.val + 1 ∈ peakSet π ↔ π.IsPeakAt i := by
      rw [mem_peakSet_iff]
      exact ⟨fun ⟨j, hj, heq⟩ ↦ Fin.ext (Nat.add_right_cancel heq) ▸ hj, fun h ↦ ⟨i, h, rfl⟩⟩
    rw [← hm, hpk_eq]; fin_cases i <;> decide
  have hfilt : (List.finRange 7).filter (fun i ↦ decide (π.IsPeakAt i)) = [1, 3, 5] := by
    have hcongr :
        (List.finRange 7).filter (fun i : Fin 7 ↦ decide (π.IsPeakAt i)) =
          (List.finRange 7).filter (fun i : Fin 7 ↦ decide (i = 1 ∨ i = 3 ∨ i = 5)) :=
      List.filter_congr fun i _ ↦ decide_eq_decide.mpr (hp_iff i)
    rw [hcongr]; decide
  rw [pinnacleWord_def, Equiv.Perm.peakWord_def, hfilt] at hword
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hword
  obtain ⟨hv1, hv3, hv5⟩ := hword
  obtain ⟨_, _, h01, h21⟩ := (Equiv.Perm.isPeakAt_iff π 1).mp ((hp_iff 1).mpr (Or.inl rfl))
  obtain ⟨_, _, h45, h65⟩ :=
    (Equiv.Perm.isPeakAt_iff π 5).mp ((hp_iff 5).mpr (Or.inr (Or.inr rfl)))
  have h01' : (π 0).val < (π 1).val := h01
  have h21' : (π 2).val < (π 1).val := h21
  have h45' : (π 4).val < (π 5).val := h45
  have h65' : (π 6).val < (π 5).val := h65
  have hne5 : ∀ j : Fin 7, (π j).val ≠ 5 := fun j ↦ by
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
      fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact hne5 (π.symm 5) (by simp)

end BenchmarkWitnesses

end Papers.arxiv_2105_10388
