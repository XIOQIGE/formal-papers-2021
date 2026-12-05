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

public import Papers.arxiv_2105_10388.Defs

/-!
# Prefix Vale-Pinnacle Excess, Word Statistics, and Vale Errata

Interior-only vale statistics, prefix vale-pinnacle excess `N_{ST}(i) = |T_i| - |S_i|`, Catalan
weak compositions `K(d)`, word-level peak and boundary-inclusive vale decomposition lemmas, and
4-point errata counterexamples under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_10388.IsInteriorValeAt`, `Papers.arxiv_2105_10388.interiorValeSet`.
- `Papers.arxiv_2105_10388.valeExcess`, `Papers.arxiv_2105_10388.valeExcess_def`,
  `Papers.arxiv_2105_10388.catalanWeakCompositions`,
  `Papers.arxiv_2105_10388.catalanWeakCompositions_def`,
  `Papers.arxiv_2105_10388.mem_catalanWeakCompositions_iff`.
- `Papers.arxiv_2105_10388.pinnaclePermCount_ne_paper_vale_formula_three`,
  `Papers.arxiv_2105_10388.interiorValeSets_counterexamples_three`.
- `Papers.arxiv_2105_10388.wordPeaks`, `Papers.arxiv_2105_10388.wordVales`,
  `Papers.arxiv_2105_10388.wordPeaks_split`, `Papers.arxiv_2105_10388.wordVales_split`,
  `Papers.arxiv_2105_10388.permToNatWord`,
  `Papers.arxiv_2105_10388.wordPeaks_permToNatWord`,
  `Papers.arxiv_2105_10388.wordVales_permToNatWord`.

## Source correspondence

`main.tex` (Section 4, lines 1349–1383):
- Interior-only vs. boundary-inclusive vales (line 1351): `IsInteriorValeAt`, `interiorValeSet`,
  `interiorValeSets_counterexamples_three`.
- Prefix excess `N_{ST}(i)` and `` counterexample (lines 1357–1367): `valeExcess`,
  `pinnaclePermCount_ne_paper_vale_formula_three`, word-level peak/vale splitting helpers.
- Catalan weak compositions `K(d)` (``, lines 1368–1374): `catalanWeakCompositions`,
  `mem_catalanWeakCompositions_iff`.

## Formalization Notes

1. `main.tex`, Section 4, `` (line 1361): the stated
   prefactor `2^{n - 2d - 1}` omits `2^d` relative to `[DLHHIN21]`. At `n = 3, S = {3}`,
   `p_S(3) = 2`, whereas `2^{n - 2d - 1}` gives `1 ≠ 2`
   (`Papers.arxiv_2105_10388.pinnaclePermCount_ne_paper_vale_formula_three`).
2. `main.tex`, Section 4 (line 1351): `\mathrm{Val}\,\pi` omits
   `[DLHHIN21]`'s boundary convention `\pi_0 = \pi_{n+1} = \infty`
   (`Papers.arxiv_2105_10388.valeSet`). Under interior-only vales, both `` at
   `n = 3, S = {3}` (`0 ≠ 2`) and `` at `n = 3, S = ∅` (`2 ≠ 1`) fail
   (`Papers.arxiv_2105_10388.interiorValeSets_counterexamples_three`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

section InteriorVales

variable {n : ℕ}

/-- Position `i : Fin n` is a strict interior vale of `π : Equiv.Perm (Fin n)` when `0 < i.val`,
`i.val + 1 < n`, `π i < π (i - 1)`, and `π i < π (i + 1)` (excluding boundary positions). -/
def IsInteriorValeAt (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  0 < i.val ∧ ∃ h2 : i.val + 1 < n,
    π i < π ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ∧ π i < π ⟨i.val + 1, h2⟩

@[simp, grind =]
theorem isInteriorValeAt_iff (π : Equiv.Perm (Fin n)) (i : Fin n) :
    IsInteriorValeAt π i ↔ 0 < i.val ∧ ∃ h2 : i.val + 1 < n,
      π i < π ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ∧
        π i < π ⟨i.val + 1, h2⟩ := Iff.rfl

/-- Computable decidability of `IsInteriorValeAt`. -/
instance instDecidablePredIsInteriorValeAt (π : Equiv.Perm (Fin n)) (i : Fin n) :
    Decidable (IsInteriorValeAt π i) := if h1 : 0 < i.val then
  if h2 : i.val + 1 < n then decidable_of_iff
    (π i < π ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ∧ π i < π ⟨i.val + 1, h2⟩)
    ⟨fun h ↦ ⟨h1, h2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  else isFalse fun ⟨_, h2', _⟩ ↦ h2 h2'
  else isFalse fun ⟨h1', _⟩ ↦ h1 h1'

/-- The 1-based interior-only vale set of `π : Equiv.Perm (Fin n)` (omitting boundary positions). -/
def interiorValeSet (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.univ.filter (IsInteriorValeAt π)).image (fun i ↦ (π i).val + 1)

theorem interiorValeSet_def (π : Equiv.Perm (Fin n)) :
    interiorValeSet π = (Finset.univ.filter (IsInteriorValeAt π)).image (fun i ↦ (π i).val + 1) :=
  rfl

@[simp, grind =]
theorem mem_interiorValeSet_iff (π : Equiv.Perm (Fin n)) {x : ℕ} :
    x ∈ interiorValeSet π ↔ ∃ i : Fin n, IsInteriorValeAt π i ∧ (π i).val + 1 = x := by
  simp [interiorValeSet_def]

end InteriorVales

section DefinitionsAndErrata

/-- The prefix vale-pinnacle excess `N_{ST}(i) = |{t ∈ T | t < i}| - |{s ∈ S | s < i}|` comparing
the number of vales in `T` strictly below `i` to the number of pinnacles in `S` strictly below
`i`. -/
def valeExcess (S T : Finset ℕ) (i : ℕ) : ℕ := (T.filter (· < i)).card - (S.filter (· < i)).card

theorem valeExcess_def (S T : Finset ℕ) (i : ℕ) :
    valeExcess S T i = (T.filter (· < i)).card - (S.filter (· < i)).card := rfl

@[simp, grind =]
theorem valeExcess_zero (S T : Finset ℕ) : valeExcess S T 0 = 0 := by simp [valeExcess_def]

/-- The finset `K(d)` of Catalan (Dyck-ballot) weak compositions `α : Fin d → ℕ` summing to `d`
whose prefix sums satisfy `k ≤ ∑_{j < k} α_j` for every `1 ≤ k ≤ d`. -/
def catalanWeakCompositions (d : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (d + 1)).filter fun α ↦ ∑ i : Fin d, α i = d ∧
    ∀ k : Fin d, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val ≤ k.val), α i

theorem catalanWeakCompositions_def (d : ℕ) : catalanWeakCompositions d =
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (d + 1)).filter fun α ↦ ∑ i : Fin d, α i = d ∧
      ∀ k : Fin d, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val ≤ k.val), α i := rfl

@[simp, grind =]
theorem mem_catalanWeakCompositions_iff {d : ℕ} {α : Fin d → ℕ} :
    α ∈ catalanWeakCompositions d ↔ ∑ i : Fin d, α i = d ∧
      ∀ k ∈ Finset.Icc 1 d, k ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), α i := by
  rw [catalanWeakCompositions_def, Finset.mem_filter, Fintype.mem_piFinset]
  have hpref_iff :
      (∀ k : Fin d, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val ≤ k.val), α i) ↔
        ∀ k ∈ Finset.Icc 1 d, k ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), α i := by
    refine ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩
    · obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
      have hj := h ⟨k - 1, by omega⟩
      have hf : Finset.univ.filter (fun i : Fin d ↦ i.val ≤ k - 1) =
          Finset.univ.filter (fun i : Fin d ↦ i.val < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hf] at hj; dsimp only at hj; omega
    · have hj := h (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hf : Finset.univ.filter (fun i : Fin d ↦ i.val < k.val + 1) =
          Finset.univ.filter (fun i : Fin d ↦ i.val ≤ k.val) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rwa [hf] at hj
  rw [hpref_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hsum, hpref⟩ ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, hsum, hpref⟩⟩
  have hle : α j ≤ ∑ i : Fin d, α i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

@[simp, grind =]
theorem catalanWeakCompositions_zero : catalanWeakCompositions 0 = {Fin.elim0} := by
  ext α; rw [mem_catalanWeakCompositions_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ ↦ ⟨by simp, fun k hk ↦ by simp at hk⟩⟩

/-- There is a unique Catalan weak composition of `0`. -/
theorem card_catalanWeakCompositions_zero : (catalanWeakCompositions 0).card = 1 := by simp

/-- Counterexample at `n = 3` and `S = {3}` (`1 ≤ 3`, `IsAdmissiblePinnacleSet {3}`,
`{3} ∈ admissiblePinnacleSets 3`, `|S| = 1`): `pinnaclePermCount {3} 3 = 2` (witnessed by `132` and
`231`), whereas the `2 ^ (n - 2 * d - 1)` prefactor evaluates to `1 ≠ 2` in both `ℕ` and `ℚ`. -/
theorem pinnaclePermCount_ne_paper_vale_formula_three : let S : Finset ℕ := {3}
    1 ≤ 3 ∧ IsAdmissiblePinnacleSet S ∧ S ∈ admissiblePinnacleSets 3 ∧ pinnaclePermCount S 3 = 2 ∧
      pinnaclePermCount S 3 ≠ 2 ^ (3 - 2 * S.card - 1) *
        ∑ T ∈ admissibleValeSets 3 S, (∏ s ∈ S, (valeExcess S T s).choose 2) *
          ∏ t ∈ Finset.Icc 1 3 \ (S ∪ T), valeExcess S T t ∧
      (pinnaclePermCount S 3 : ℚ) ≠ (2 : ℚ) ^ ((3 : ℤ) - 2 * (S.card : ℤ) - 1) *
        ∑ T ∈ admissibleValeSets 3 S, ((∏ s ∈ S, (valeExcess S T s).choose 2 : ℕ) : ℚ) *
          ((∏ t ∈ Finset.Icc 1 3 \ (S ∪ T), valeExcess S T t : ℕ) : ℚ) := by
  dsimp only; have hc : pinnaclePermCount ({3} : Finset ℕ) 3 = 2 := by decide
  have hs : (∑ T ∈ admissibleValeSets 3 ({3} : Finset ℕ),
      (∏ s ∈ ({3} : Finset ℕ), (valeExcess {3} T s).choose 2) *
        ∏ t ∈ Finset.Icc 1 3 \ (({3} : Finset ℕ) ∪ T), valeExcess {3} T t) = 1 := by decide
  refine ⟨by decide, by decide, by decide, hc, by decide, ?_⟩
  have hs_rat : (∑ T ∈ admissibleValeSets 3 ({3} : Finset ℕ),
      ((∏ s ∈ ({3} : Finset ℕ), (valeExcess {3} T s).choose 2 : ℕ) : ℚ) *
        ((∏ t ∈ Finset.Icc 1 3 \ (({3} : Finset ℕ) ∪ T), valeExcess {3} T t : ℕ) : ℚ)) = 1 := by
    exact_mod_cast hs
  rw [hc, hs_rat]; norm_num

/-- Counterexamples for interior-only vales: if `interiorValeSet` is used in place of
boundary-inclusive `valeSet`, then (1) at `n = 3, S = {3}`, the vale-enumeration sum vanishes
(`0 ≠ 2 = pinnaclePermCount {3} 3`), and (2) at `n = 3, S = ∅`, the realized interior-vale family
is `{∅, {1}}` of cardinality `2 ≠ 1`. -/
theorem interiorValeSets_counterexamples_three :
    let V3 : Finset (Finset ℕ) :=
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 3) ↦ pinnacleSet π = {3})).image
        interiorValeSet
    let V0 : Finset (Finset ℕ) :=
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 3) ↦ pinnacleSet π = ∅)).image
        interiorValeSet
    pinnaclePermCount {3} 3 = 2 ∧
      (∑ T ∈ V3, (∏ s ∈ ({3} : Finset ℕ), (valeExcess {3} T s).choose 2) *
        ∏ t ∈ Finset.Icc 1 3 \ (({3} : Finset ℕ) ∪ T), valeExcess {3} T t) = 0 ∧ V0.card = 2 ∧
      (∑ α ∈ catalanWeakCompositions (∅ : Finset ℕ).card,
        (if h : 0 < (∅ : Finset ℕ).card then (pinnacleGap ∅ 3 0 - 1).choose (α ⟨0, h⟩) else 1) *
          ∏ i ∈ (Finset.univ : Finset (Fin (∅ : Finset ℕ).card)).filter (fun i ↦ 0 < i.val),
            (pinnacleGap ∅ 3 i.val).choose (α i)) = 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩; simp

end DefinitionsAndErrata

/-! ### Word-level peaks and boundary-inclusive vales -/

section WordStatistics

/-- Finset of strict interior peak values `b` (`a < b > c`) occurring in a word `w : List ℕ`. -/
def wordPeaks : List ℕ → Finset ℕ
  | a :: b :: c :: rest => (if a < b ∧ c < b then {b} else ∅) ∪ wordPeaks (b :: c :: rest)
  | _ => ∅

/-- Auxiliary accumulator for boundary-inclusive vales of a word, tracking whether the preceding
entry was strictly larger (`prevGt = true` at the left boundary `∞`). -/
def wordValesAux : Bool → List ℕ → Finset ℕ
  | _, [] => ∅
  | prevGt, [a] => if prevGt then {a} else ∅
  | prevGt, a :: b :: rest =>
      (if prevGt = true ∧ a < b then {a} else ∅) ∪ wordValesAux (decide (b < a)) (b :: rest)

/-- Finset of boundary-inclusive vale values of `w : List ℕ` under boundary convention `∞` on both
ends. -/
def wordVales (w : List ℕ) : Finset ℕ := wordValesAux true w

/-- The empty word has no peak values. -/
@[simp] theorem wordPeaks_nil : wordPeaks [] = ∅ := rfl

/-- The empty word has no vale values. -/
@[simp] theorem wordVales_nil : wordVales [] = ∅ := rfl

private lemma wordPeaks_cons_gt {k : ℕ} {u : List ℕ} (hu : ∀ x ∈ u, x < k) :
    wordPeaks (k :: u) = wordPeaks u := by match u with
  | [] | [_] => rfl
  | b :: c :: _ =>
    simp [wordPeaks, show ¬ (k < b ∧ c < b) from fun ⟨h, _⟩ ↦ lt_asymm (hu b (by simp)) h]

/-- Splitting `wordPeaks` across a strict maximum element `k` separating `u₁` and `u₂`: `k` is a
peak if and only if both `u₁` and `u₂` are nonempty. -/
theorem wordPeaks_split {k : ℕ} : ∀ (u₁ u₂ : List ℕ), (∀ x ∈ u₁, x < k) → (∀ x ∈ u₂, x < k) →
    wordPeaks (u₁ ++ [k] ++ u₂) =
      (if u₁ ≠ [] ∧ u₂ ≠ [] then {k} else ∅) ∪ (wordPeaks u₁ ∪ wordPeaks u₂)
  | [], u₂, _, hlt₂ => by simp [wordPeaks_cons_gt hlt₂, wordPeaks_nil]
  | [a], [], _, _ => by simp [wordPeaks]
  | [a], b :: rest, hlt₁, hlt₂ => by
    have hcons := wordPeaks_cons_gt (k := k) (u := b :: rest) hlt₂
    simp only [List.cons_append, List.nil_append, ne_eq, reduceCtorEq, not_false_eq_true, and_self,
      ↓reduceIte]
    change (if a < k ∧ b < k then {k} else ∅) ∪ wordPeaks (k :: b :: rest) = _
    rw [ite_eq_left ⟨hlt₁ a (by simp), hlt₂ b (by simp)⟩, hcons]; simp [wordPeaks]
  | a :: a' :: [], u₂, hlt₁, hlt₂ => by
    have ih := wordPeaks_split [a'] u₂ (fun x hx ↦ hlt₁ x (List.mem_cons_of_mem a hx)) hlt₂
    simp only [List.cons_append, List.nil_append] at ih ⊢
    change (if a < a' ∧ k < a' then {a'} else ∅) ∪ wordPeaks (a' :: k :: u₂) = _
    rw [ite_eq_right (fun ⟨_, h⟩ ↦ lt_asymm (hlt₁ a' (by simp)) h), Finset.empty_union, ih]
    simp [wordPeaks]
  | a :: a' :: r :: rs, u₂, hlt₁, hlt₂ => by
    have ih := wordPeaks_split (a' :: r :: rs) u₂
      (fun x hx ↦ hlt₁ x (List.mem_cons_of_mem a hx)) hlt₂
    simp only [List.cons_append, ne_eq, reduceCtorEq, not_false_eq_true, true_and] at ih ⊢
    change (if a < a' ∧ r < a' then {a'} else ∅) ∪ wordPeaks (a' :: r :: (rs ++ [k] ++ u₂)) =
      (if ¬u₂ = [] then {k} else ∅) ∪
        (((if a < a' ∧ r < a' then {a'} else ∅) ∪ wordPeaks (a' :: r :: rs)) ∪ wordPeaks u₂)
    rw [ih]; ext x; simp only [Finset.mem_union]; tauto

private lemma wordValesAux_cons_gt {k : ℕ} (prevGt : Bool) {u : List ℕ} (hne : u ≠ [])
    (hu : ∀ x ∈ u, x < k) : wordValesAux prevGt (k :: u) = wordVales u := by match u with
  | [] => exact absurd rfl hne
  | b :: _ =>
    have hbk : b < k := hu b (by simp)
    simp [wordValesAux, show ¬ (prevGt = true ∧ k < b) from fun ⟨_, h⟩ ↦ lt_asymm hbk h,
      decide_eq_true hbk, wordVales]

private lemma wordValesAux_split {k : ℕ} :
    ∀ (prevGt : Bool) (u₁ u₂ : List ℕ), (∀ x ∈ u₁, x < k) → (∀ x ∈ u₂, x < k) →
      wordValesAux prevGt (u₁ ++ [k] ++ u₂) =
        if u₁ = [] then (if u₂ = [] then (if prevGt then {k} else ∅) else wordVales u₂)
        else wordValesAux prevGt u₁ ∪ wordVales u₂
  | prevGt, [], [], _, _ => by simp [wordValesAux]
  | prevGt, [], b :: rest, _, hlt₂ => by
    simpa using wordValesAux_cons_gt prevGt (List.cons_ne_nil b rest) hlt₂
  | prevGt, [a], [], hlt₁, _ => by
    have hak : a < k := hlt₁ a (by simp)
    simp [wordValesAux, hak, decide_eq_false (not_lt_of_gt hak), wordVales_nil]
  | prevGt, [a], b :: rest, hlt₁, hlt₂ => by
    have hak : a < k := hlt₁ a (by simp)
    have hcons := wordValesAux_cons_gt false (List.cons_ne_nil b rest) hlt₂
    simp only [List.cons_append, List.nil_append, reduceCtorEq, ↓reduceIte]
    change (if prevGt = true ∧ a < k then {a} else ∅) ∪
        wordValesAux (decide (k < a)) (k :: b :: rest) =
      wordValesAux prevGt [a] ∪ wordVales (b :: rest)
    rw [decide_eq_false (not_lt_of_gt hak), hcons]; simp [wordValesAux, hak]
  | prevGt, a :: a' :: rest, u₂, hlt₁, hlt₂ => by
    have ih := wordValesAux_split (decide (a' < a)) (a' :: rest) u₂
      (fun x hx ↦ hlt₁ x (List.mem_cons_of_mem a hx)) hlt₂
    simp only [List.cons_append, reduceCtorEq, ↓reduceIte] at ih ⊢
    change (if prevGt = true ∧ a < a' then {a} else ∅) ∪
        wordValesAux (decide (a' < a)) (a' :: (rest ++ [k] ++ u₂)) =
      ((if prevGt = true ∧ a < a' then {a} else ∅) ∪
        wordValesAux (decide (a' < a)) (a' :: rest)) ∪ wordVales u₂
    rw [ih, Finset.union_assoc]

/-- Splitting `wordVales` across a strict maximum element `k` separating `u₁` and `u₂`: `k` is a
boundary-inclusive vale if and only if both `u₁` and `u₂` are empty. -/
theorem wordVales_split {k : ℕ} (u₁ u₂ : List ℕ) (hlt₁ : ∀ x ∈ u₁, x < k)
    (hlt₂ : ∀ x ∈ u₂, x < k) : wordVales (u₁ ++ [k] ++ u₂) =
      (if u₁ = [] ∧ u₂ = [] then {k} else ∅) ∪ (wordVales u₁ ∪ wordVales u₂) := by
  rw [wordVales, wordValesAux_split true u₁ u₂ hlt₁ hlt₂]
  by_cases h1 : u₁ = [] <;> by_cases h2 : u₂ = [] <;> simp [h1, h2, wordVales, wordValesAux]

private lemma mem_wordPeaks_iff {w : List ℕ} {x : ℕ} :
    x ∈ wordPeaks w ↔ ∃ (i : ℕ) (_ : 0 < i) (_ : i + 1 < w.length),
      w[i - 1] < w[i] ∧ w[i + 1] < w[i] ∧ w[i] = x := by induction w with
  | nil => simp [wordPeaks]
  | cons a tail ih =>
    rcases tail with _ | ⟨b, _ | ⟨c, rest⟩⟩
    · simp [wordPeaks]
    · simp only [wordPeaks, Finset.notMem_empty, List.length_cons, List.length_nil, false_iff,
        not_exists, not_and]; intro i h1 h2; omega
    · simp only [wordPeaks, Finset.mem_union, ih]; refine ⟨?_, ?_⟩
      · rintro (hhead | ⟨j, hj1, hj2, hl, hr, rfl⟩)
        · split_ifs at hhead with hcond
          · exact ⟨1, Nat.one_pos, by simp, by simpa using hcond.1, by simpa using hcond.2,
              (Finset.mem_singleton.mp hhead).symm⟩
          · exact absurd hhead (Finset.notMem_empty _)
        · refine ⟨j + 1, by omega, by simp at hj2 ⊢; omega, ?_, by simpa using hr, by simp⟩
          simpa [show j + 1 - 1 = (j - 1) + 1 by omega] using hl
      · rintro ⟨i, h1, h2, hl, hr, rfl⟩
        by_cases hi1 : i = 1
        · subst hi1; exact Or.inl (by simp [show a < b ∧ c < b from
            ⟨by simpa using hl, by simpa using hr⟩])
        · right; let j := i - 1; have hi_eq : i = j + 1 := by omega
          have hj1 : 0 < j := by omega
          have hj2 : j + 1 < (b :: c :: rest).length := by simp at h2 ⊢; omega
          have h1' : i - 1 = (j - 1) + 1 := by omega
          have hget : (a :: b :: c :: rest)[i - 1] = (b :: c :: rest)[j - 1] := by simp [h1']
          have hget0 : (a :: b :: c :: rest)[i] = (b :: c :: rest)[j] := by simp [hi_eq]
          refine ⟨j, hj1, hj2, ?_, by simpa [hi_eq] using hr, hget0.symm⟩; rwa [hget, hget0] at hl

private lemma mem_wordValesAux_iff {x : ℕ} :
    ∀ (prevGt : Bool) (w : List ℕ), x ∈ wordValesAux prevGt w ↔
      ∃ (i : ℕ) (hi : i < w.length), ((i = 0 → prevGt = true) ∧ (0 < i → w[i] < w[i - 1]) ∧
        (∀ h2 : i + 1 < w.length, w[i] < w[i + 1])) ∧ w[i] = x
  | _, [] => by simp [wordValesAux]
  | prevGt, [a] => by
    simp only [wordValesAux, List.length_singleton]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi, ⟨hp, _, _⟩, h⟩ ↦ ?_⟩
    · split_ifs at hx with hp
      · exact ⟨0, Nat.one_pos, ⟨fun _ ↦ hp, fun h ↦ absurd h (Nat.lt_irrefl 0),
          fun h2 ↦ absurd h2 (by decide)⟩, (Finset.mem_singleton.mp hx).symm⟩
      · exact absurd hx (Finset.notMem_empty _)
    · have hi0 : i = 0 := by omega
      subst hi0; subst h; simp [hp rfl]
  | prevGt, a :: b :: rest => by
    simp only [wordValesAux, Finset.mem_union, mem_wordValesAux_iff (decide (b < a)) (b :: rest)]
    refine ⟨?_, ?_⟩
    · rintro (hhead | ⟨j, hj, ⟨hp0, hv1, hv2⟩, rfl⟩)
      · split_ifs at hhead with hcond
        · exact ⟨0, by simp, ⟨fun _ ↦ hcond.1, fun h ↦ absurd h (Nat.lt_irrefl 0),
            fun _ ↦ by simpa using hcond.2⟩, (Finset.mem_singleton.mp hhead).symm⟩
        · exact absurd hhead (Finset.notMem_empty _)
      · have hj' : j < rest.length + 1 := by simpa using hj
        refine ⟨j + 1, by simp; omega, ⟨fun h ↦ absurd h (Nat.succ_ne_zero j), fun _ ↦ ?_,
          fun h2 ↦ ?_⟩, by simp⟩
        · by_cases hj0 : j = 0
          · subst hj0; simpa using of_decide_eq_true (hp0 rfl)
          · simpa [show j + 1 - 1 = (j - 1) + 1 by omega] using hv1 (Nat.pos_of_ne_zero hj0)
        · have hj2 : j + 1 < (b :: rest).length := by simp at h2 ⊢; omega
          simpa using hv2 hj2
    · rintro ⟨i, hi, ⟨hp0, hv1, hv2⟩, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0; exact Or.inl (by simp [show prevGt = true ∧ a < b from
          ⟨hp0 rfl, by simpa using hv2 (by simp)⟩])
      · right; let j := i - 1; have hi_eq : i = j + 1 := by omega
        have hj : j < (b :: rest).length := by simp at hi ⊢; omega
        refine ⟨j, hj, ⟨fun hj0 ↦ ?_, fun _ ↦ ?_, fun hj2 ↦ ?_⟩, by simp [hi_eq]⟩
        · have hba : b < a := by simpa [hi_eq, hj0] using hv1 (Nat.pos_of_ne_zero hi0)
          exact decide_eq_true hba
        · have h1' : i - 1 = (j - 1) + 1 := by omega
          have hget : (a :: b :: rest)[i - 1] = (b :: rest)[j - 1] := by simp [h1']
          have hget0 : (a :: b :: rest)[i] = (b :: rest)[j] := by simp [hi_eq]
          have hv := hv1 (Nat.pos_of_ne_zero hi0); rwa [hget, hget0] at hv
        · have hi2 : i + 1 < (a :: b :: rest).length := by simp at hj2 ⊢; omega
          simpa [hi_eq] using hv2 hi2

private lemma mem_wordVales_iff {w : List ℕ} {x : ℕ} :
    x ∈ wordVales w ↔ ∃ (i : ℕ) (hi : i < w.length),
      ((0 < i → w[i] < w[i - 1]) ∧ (∀ h2 : i + 1 < w.length, w[i] < w[i + 1])) ∧ w[i] = x := by
  rw [wordVales, mem_wordValesAux_iff]
  exact exists_congr fun i ↦ exists_congr fun _ ↦ and_congr_left fun _ ↦
    ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ rfl, h1, h2⟩⟩

/-- Every peak value of `w` is an entry of `w`. -/
theorem wordPeaks_subset_toFinset (w : List ℕ) : wordPeaks w ⊆ w.toFinset := fun _ hx ↦ by
  obtain ⟨i, _, h2, _, _, rfl⟩ := mem_wordPeaks_iff.mp hx
  exact List.mem_toFinset.mpr (List.getElem_mem (by omega))

/-- Every vale value of `w` is an entry of `w`. -/
theorem wordVales_subset_toFinset (w : List ℕ) : wordVales w ⊆ w.toFinset := fun _ hx ↦ by
  obtain ⟨i, hi, _, rfl⟩ := mem_wordVales_iff.mp hx
  exact List.mem_toFinset.mpr (List.getElem_mem hi)

/-- The 1-based natural-number one-line word `[π(0) + 1, …, π(n - 1) + 1]` of `π`. -/
def permToNatWord {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  π.toWord.map (fun v ↦ v.val + 1)

/-- `permToNatWord π` has length `n`. -/
@[simp] theorem length_permToNatWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permToNatWord π).length = n := by simp [permToNatWord]

/-- Indexing into `permToNatWord π` yields `(π i).val + 1`. -/
theorem getElem_permToNatWord {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : i < (permToNatWord π).length) :
    (permToNatWord π)[i] = (π ⟨i, by simpa [length_permToNatWord] using hi⟩).val + 1 := by
  simp [permToNatWord]

/-- `permToNatWord π` is duplicate-free. -/
theorem nodup_permToNatWord {n : ℕ} (π : Equiv.Perm (Fin n)) : (permToNatWord π).Nodup :=
  π.nodup_toWord.map fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)

/-- The underlying finset of `permToNatWord π` is `Finset.Icc 1 n`. -/
@[simp] theorem toFinset_permToNatWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permToNatWord π).toFinset = Finset.Icc 1 n := by
  ext x; simp only [permToNatWord, List.mem_toFinset, List.mem_map, Equiv.Perm.mem_toWord,
    true_and, Finset.mem_Icc]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ ⟨by omega, by have := v.isLt; omega⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨x - 1, by omega⟩, by dsimp; omega⟩⟩

/-- `wordPeaks (permToNatWord π)` equals `pinnacleSet π`. -/
@[simp] theorem wordPeaks_permToNatWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wordPeaks (permToNatWord π) = pinnacleSet π := by
  ext x; rw [mem_wordPeaks_iff, mem_pinnacleSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨i, h1, h2, hlt1, hlt2, rfl⟩
    have h2' : i + 1 < n := by simpa [length_permToNatWord] using h2
    have hi_lt : i < n := by omega
    rw [getElem_permToNatWord, getElem_permToNatWord] at hlt1 hlt2
    exact ⟨⟨i, hi_lt⟩, (Equiv.Perm.isPeakAt_iff π ⟨i, hi_lt⟩).mpr
      ⟨h1, h2', Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩,
      (getElem_permToNatWord π i (by simpa [length_permToNatWord] using hi_lt)).symm⟩
  · rintro ⟨i, hp, rfl⟩
    obtain ⟨h1, h2, hlt1, hlt2⟩ := (Equiv.Perm.isPeakAt_iff π i).mp hp
    have hi_w : i.val < (permToNatWord π).length := by simp [length_permToNatWord]
    refine ⟨i.val, h1, by simpa [length_permToNatWord] using h2, ?_, ?_,
      getElem_permToNatWord π i.val hi_w⟩ <;> rw [getElem_permToNatWord, getElem_permToNatWord]
    · exact Nat.add_lt_add_right hlt1 1
    · exact Nat.add_lt_add_right hlt2 1

/-- `wordVales (permToNatWord π)` equals `valeSet π`. -/
@[simp] theorem wordVales_permToNatWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wordVales (permToNatWord π) = valeSet π := by
  ext x; rw [mem_wordVales_iff, mem_valeSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, ⟨hv1, hv2⟩, rfl⟩
    have hi_lt : i < n := by simpa [length_permToNatWord] using hi
    refine ⟨⟨i, hi_lt⟩, (isValeAt_iff π ⟨i, hi_lt⟩).mpr ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩,
      (getElem_permToNatWord π i hi).symm⟩
    · have h := hv1 h1; rw [getElem_permToNatWord, getElem_permToNatWord] at h
      exact Fin.lt_def.mpr (by dsimp; omega)
    · have h := hv2 (by simpa [length_permToNatWord] using h2)
      rw [getElem_permToNatWord, getElem_permToNatWord] at h; exact Fin.lt_def.mpr (by dsimp; omega)
  · rintro ⟨i, hv, rfl⟩
    obtain ⟨hv1, hv2⟩ := (isValeAt_iff π i).mp hv
    have hi_w : i.val < (permToNatWord π).length := by simp [length_permToNatWord]
    refine ⟨i.val, hi_w, ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩, getElem_permToNatWord π i.val hi_w⟩ <;>
      rw [getElem_permToNatWord, getElem_permToNatWord]
    · exact Nat.add_lt_add_right (hv1 h1) 1
    · exact Nat.add_lt_add_right (hv2 (by simpa [length_permToNatWord] using h2)) 1

end WordStatistics

end Papers.arxiv_2105_10388
