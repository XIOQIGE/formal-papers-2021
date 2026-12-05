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
# Interleaved Permutations and Subset Enumeration

Interleaved permutations `\mathcal{I}_n` on `Equiv.Perm (Fin n)` and their binomial-coefficient
enumeration under standard Lean axioms:

- Construction of interleaved permutations (`Papers.arxiv_2105_10388.interleavedEntry`,
  `Papers.arxiv_2105_10388.interleavedPerm`, `Papers.arxiv_2105_10388.IsInterleavedPerm`,
  `Papers.arxiv_2105_10388.interleavedSubset`) placing a `(n - 1) / 2`-element subset
  `A ⊆ [2, n]` in the first `(n - 1) / 2` even 1-based positions and `[1, n] \ A` in the remaining
  positions in increasing order.
- Monotonicity and pinnacle characterizations
  (`Papers.arxiv_2105_10388.isInterleavedPerm_iff_strictMono`,
  `Papers.arxiv_2105_10388.interleaved_peak_iff`,
  `Papers.arxiv_2105_10388.isInterleavedPerm_iff_of_odd`).
- Subset equivalence and unconditional count (`Papers.arxiv_2105_10388.interleavedPerms`,
  `Papers.arxiv_2105_10388.interleavedSubsetsEquiv`,
  `Papers.arxiv_2105_10388.card_interleavedPerms`):
  `(interleavedPerms n).card = (n - 1).choose ((n - 1) / 2)` for every `n : ℕ`.

## Main declarations

- `Papers.arxiv_2105_10388.interleavedEntry`,
  `Papers.arxiv_2105_10388.interleavedPerm`,
  `Papers.arxiv_2105_10388.IsInterleavedPerm`,
  `Papers.arxiv_2105_10388.interleavedSubset`,
  `Papers.arxiv_2105_10388.interleavedPerm_eq_of_subset_eq`.
- `Papers.arxiv_2105_10388.isInterleavedPerm_iff_strictMono`,
  `Papers.arxiv_2105_10388.interleaved_peak_iff`,
  `Papers.arxiv_2105_10388.isInterleavedPerm_iff_of_odd`,
  `Papers.arxiv_2105_10388.instDecidableIsInterleavedPerm`.
- `Papers.arxiv_2105_10388.interleavedPerms`,
  `Papers.arxiv_2105_10388.interleavedSubsetsEquiv`,
  `Papers.arxiv_2105_10388.card_interleavedPerms`.

## Source correspondence

`main.tex`:
- Section 2 (``, lines 685–707): rules `I1`–`I2` (`interleavedEntry`,
  `interleavedPerm`, `IsInterleavedPerm`, `interleavedSubset`, `isInterleavedPerm_iff_strictMono`,
  `interleaved_peak_iff`, `isInterleavedPerm_iff_of_odd`) and `` (`interleavedPerms`,
  `interleavedSubsetsEquiv`, `card_interleavedPerms`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10388

section InterleavedPermutations

private lemma perm_map_finRange_of_inj {n : ℕ} {g : Fin n → Fin n} (hg : Function.Injective g) :
    ((List.finRange n).map g).Perm (List.finRange n) :=
  (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map hg) (List.nodup_finRange n)).mpr
    fun v ↦ by simp [(Finite.injective_iff_bijective.mp hg).2 v]

private lemma le_on_of_strictMono_image_sub {α β : Type*} [LinearOrder α] [LinearOrder β]
    {U : Finset α} {g₁ g₂ : α → β} (hm₁ : ∀ a ∈ U, ∀ b ∈ U, a < b → g₁ a < g₁ b)
    (hm₂ : ∀ a ∈ U, ∀ b ∈ U, a < b → g₂ a < g₂ b) (hsub : U.image g₁ ⊆ U.image g₂) :
    ∀ u ∈ U, g₂ u ≤ g₁ u := by
  by_contra hnot; push Not at hnot
  have hne : (U.filter fun u ↦ g₁ u < g₂ u).Nonempty :=
    let ⟨u, hu, h⟩ := hnot; ⟨u, Finset.mem_filter.mpr ⟨hu, h⟩⟩
  let u₀ := (U.filter fun u ↦ g₁ u < g₂ u).min' hne
  obtain ⟨hu₀U, hlt⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  obtain ⟨v, hvU, hv_eq⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem g₁ hu₀U))
  have hv_lt : v < u₀ := by
    by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · exact ne_of_lt hlt hv_eq.symm
    · exact lt_asymm hlt (hv_eq ▸ hm₂ u₀ hu₀U v hvU hgt)
  have hge_v : g₂ v ≤ g₁ v := not_lt.mp fun h ↦
    not_lt_of_ge (Finset.min'_le _ v (Finset.mem_filter.mpr ⟨hvU, h⟩)) hv_lt
  exact not_lt_of_ge hge_v (hv_eq ▸ hm₁ v hvU u₀ hu₀U hv_lt)

private lemma eq_on_of_strictMono_image_eq {α β : Type*} [LinearOrder α] [LinearOrder β]
    {U : Finset α} {g₁ g₂ : α → β} (hm₁ : ∀ a ∈ U, ∀ b ∈ U, a < b → g₁ a < g₁ b)
    (hm₂ : ∀ a ∈ U, ∀ b ∈ U, a < b → g₂ a < g₂ b) (himg : U.image g₁ = U.image g₂) :
    ∀ u ∈ U, g₁ u = g₂ u := fun u hu ↦
  le_antisymm (le_on_of_strictMono_image_sub hm₂ hm₁ himg.symm.subset u hu)
    (le_on_of_strictMono_image_sub hm₁ hm₂ himg.subset u hu)

private lemma min_sdiff_eq_one {n : ℕ} (hn : 1 ≤ n) {F : Finset ℕ} (h1 : 1 ∉ F) :
    ∃ hpos : 0 < (Finset.Icc 1 n \ F).card,
      (Finset.Icc 1 n \ F).orderEmbOfFin rfl ⟨0, hpos⟩ = 1 := by
  have hm : 1 ∈ Finset.Icc 1 n \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, h1⟩
  refine ⟨Finset.card_pos.mpr ⟨1, hm⟩, ?_⟩
  rw [Finset.orderEmbOfFin_zero rfl (Finset.card_pos.mpr ⟨1, hm⟩)]
  exact le_antisymm (Finset.min'_le _ 1 hm)
    (Finset.mem_Icc.mp (Finset.sdiff_subset (Finset.min'_mem _ ⟨1, hm⟩))).1

/-- The 1-based entry placed at 0-based position `j : Fin n` by the interleaving construction. -/
def interleavedEntry (n : ℕ) (A : Finset ℕ) (j : Fin n) : ℕ :=
  if hj : j.val < 2 * A.card ∧ j.val % 2 = 1 then A.orderEmbOfFin rfl ⟨j.val / 2, by omega⟩
  else if hk : (if j.val < 2 * A.card then j.val / 2 else j.val - A.card) <
      (Finset.Icc 1 n \ A).card then
    (Finset.Icc 1 n \ A).orderEmbOfFin rfl
      ⟨if j.val < 2 * A.card then j.val / 2 else j.val - A.card, hk⟩
  else 0

private lemma interleavedCompIdx_lt {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 2 n) (hA_card : A.card = (n - 1) / 2) (j : Fin n) :
    (if j.val < 2 * A.card then j.val / 2 else j.val - A.card) < (Finset.Icc 1 n \ A).card := by
  rw [Finset.card_sdiff_of_subset (hA_sub.trans (Finset.Icc_subset_Icc_left (by decide))),
    Nat.card_Icc]; have := j.isLt; split_ifs <;> omega

private lemma interleavedEntry_props {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 2 n) (hA_card : A.card = (n - 1) / 2) :
    (∀ j : Fin n, 1 ≤ interleavedEntry n A j ∧ interleavedEntry n A j ≤ n) ∧
    (∀ j : Fin n, interleavedEntry n A j ∈ A ↔ j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1) ∧
    (∀ i j : Fin n, i < j → (i.val < 2 * ((n - 1) / 2) ∧ i.val % 2 = 1) →
      (j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1) →
      interleavedEntry n A i < interleavedEntry n A j) ∧
    (∀ i j : Fin n, i < j → ¬ (i.val < 2 * ((n - 1) / 2) ∧ i.val % 2 = 1) →
      ¬ (j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1) →
      interleavedEntry n A i < interleavedEntry n A j) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij hi hj ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · dsimp only [interleavedEntry]; by_cases hj : j.val < 2 * A.card ∧ j.val % 2 = 1
    · simp only [hj, and_self, ↓reduceDIte]
      have hm := Finset.mem_Icc.mp (hA_sub (Finset.orderEmbOfFin_mem A rfl ⟨j.val / 2, by omega⟩))
      omega
    · have hk := interleavedCompIdx_lt hn hA_sub hA_card j; simp only [hj, ↓reduceDIte, hk]
      exact Finset.mem_Icc.mp (Finset.sdiff_subset (Finset.orderEmbOfFin_mem _ rfl ⟨_, hk⟩))
  · dsimp only [interleavedEntry]; rw [← hA_card]; by_cases hj : j.val < 2 * A.card ∧ j.val % 2 = 1
    · simp only [hj, and_self, ↓reduceDIte, iff_true]
      exact Finset.orderEmbOfFin_mem A rfl ⟨j.val / 2, by omega⟩
    · have hk := interleavedCompIdx_lt hn hA_sub hA_card j
      simp only [hj, ↓reduceDIte, hk, iff_false]
      exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ rfl ⟨_, hk⟩)).2
  · dsimp only [interleavedEntry]; rw [← hA_card] at hi hj
    simp only [hi, hj, and_self, ↓reduceDIte, (A.orderEmbOfFin rfl).lt_iff_lt, Fin.lt_def]
    have : i.val < j.val := hij; omega
  · dsimp only [interleavedEntry]; rw [← hA_card] at hi hj
    have hki := interleavedCompIdx_lt hn hA_sub hA_card i
    have hkj := interleavedCompIdx_lt hn hA_sub hA_card j
    simp only [hi, hj, ↓reduceDIte, hki, hkj, ((Finset.Icc 1 n \ A).orderEmbOfFin rfl).lt_iff_lt,
      Fin.lt_def]
    have : i.val < j.val := hij
    by_cases c1 : i.val < 2 * A.card <;> by_cases c2 : j.val < 2 * A.card <;>
      simp only [c1, c2, ↓reduceIte] <;> omega

/-- Construct the interleaved permutation `π : Equiv.Perm (Fin n)` for `A ⊆ [2, n]` of size
`(n - 1) / 2` (`1 ≤ n`), placing `A` in the first `(n - 1) / 2` even 1-based positions in
increasing order and `[1, n] \ A` in the remaining positions in increasing order. -/
def interleavedPerm {n : ℕ} (hn : 1 ≤ n) (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 2 n)
    (hA_card : A.card = (n - 1) / 2) : Equiv.Perm (Fin n) :=
  Equiv.Perm.ofWord
    ((List.finRange n).map fun j ↦
      ⟨interleavedEntry n A j - 1, by
        have hb := (interleavedEntry_props hn hA_sub hA_card).1 j; omega⟩)
    (by
      obtain ⟨hb, hmem, hm1, hm2⟩ := interleavedEntry_props hn hA_sub hA_card
      refine perm_map_finRange_of_inj fun j₁ j₂ h ↦ ?_
      have hv := congrArg Fin.val h; dsimp only at hv
      have hb1 := (hb j₁).1; have hb2 := (hb j₂).1
      have heq : interleavedEntry n A j₁ = interleavedEntry n A j₂ := by omega
      by_contra hne
      by_cases c1 : j₁.val < 2 * ((n - 1) / 2) ∧ j₁.val % 2 = 1 <;>
        by_cases c2 : j₂.val < 2 * ((n - 1) / 2) ∧ j₂.val % 2 = 1
      · exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ ne_of_lt (hm1 j₁ j₂ hlt c1 c2) heq)
          fun hgt ↦ ne_of_gt (hm1 j₂ j₁ hgt c2 c1) heq
      · exact c2 ((hmem j₂).mp (heq ▸ (hmem j₁).mpr c1))
      · exact c1 ((hmem j₁).mp (heq.symm ▸ (hmem j₂).mpr c2))
      · exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ ne_of_lt (hm2 j₁ j₂ hlt c1 c2) heq)
          fun hgt ↦ ne_of_gt (hm2 j₂ j₁ hgt c2 c1) heq)

theorem interleavedPerm_def {n : ℕ} (hn : 1 ≤ n) (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 2 n)
    (hA_card : A.card = (n - 1) / 2) (j : Fin n) :
    ((interleavedPerm hn A hA_sub hA_card) j).val + 1 = interleavedEntry n A j := by
  simp only [interleavedPerm, Equiv.Perm.ofWord_apply, List.getElem_map, List.getElem_finRange]
  have hcast : (Fin.cast List.length_finRange ⟨j.val, by simp⟩ : Fin n) = j := Fin.ext rfl
  rw [hcast]; have hb := ((interleavedEntry_props hn hA_sub hA_card).1 j).1; omega

/-- Evaluation of `interleavedPerm` on the first `(n - 1) / 2` odd 0-based indices. -/
theorem val_interleavedPerm_odd {n : ℕ} (hn : 1 ≤ n) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Icc 2 n) (hA_card : A.card = (n - 1) / 2) (j : Fin n)
    (hj : j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1) :
    ((interleavedPerm hn A hA_sub hA_card) j).val + 1 =
      A.orderEmbOfFin hA_card ⟨j.val / 2, by omega⟩ := by
  rw [interleavedPerm_def]; dsimp only [interleavedEntry]
  have hj' : j.val < 2 * A.card ∧ j.val % 2 = 1 := by omega
  simp [hj', Finset.orderEmbOfFin_apply]

/-- Evaluation of `interleavedPerm` outside the first `(n - 1) / 2` odd 0-based indices. -/
theorem val_interleavedPerm_compl {n : ℕ} (hn : 1 ≤ n) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Icc 2 n) (hA_card : A.card = (n - 1) / 2) (j : Fin n)
    (hj : ¬ (j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1)) :
    ∃ hk : (if j.val < 2 * ((n - 1) / 2) then j.val / 2 else j.val - (n - 1) / 2) <
        (Finset.Icc 1 n \ A).card,
      ((interleavedPerm hn A hA_sub hA_card) j).val + 1 =
        (Finset.Icc 1 n \ A).orderEmbOfFin rfl
          ⟨if j.val < 2 * ((n - 1) / 2) then j.val / 2 else j.val - (n - 1) / 2, hk⟩ := by
  have hk0 := interleavedCompIdx_lt hn hA_sub hA_card j
  have hidx_eq : (if j.val < 2 * ((n - 1) / 2) then j.val / 2 else j.val - (n - 1) / 2) =
      (if j.val < 2 * A.card then j.val / 2 else j.val - A.card) := by simp [hA_card]
  refine ⟨hidx_eq ▸ hk0, ?_⟩; rw [interleavedPerm_def]; dsimp only [interleavedEntry]
  have hj' : ¬ (j.val < 2 * A.card ∧ j.val % 2 = 1) := by omega
  simp only [hj', ↓reduceDIte, hk0, Finset.orderEmbOfFin_apply, hidx_eq]

@[simp, grind =] theorem val_interleavedPerm_zero {n : ℕ} (hn : 1 ≤ n) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Icc 2 n) (hA_card : A.card = (n - 1) / 2) :
    ((interleavedPerm hn A hA_sub hA_card) ⟨0, hn⟩).val = 0 := by
  obtain ⟨hk, hval⟩ := val_interleavedPerm_compl hn A hA_sub hA_card ⟨0, hn⟩ (by simp)
  obtain ⟨hpos, hmin⟩ := min_sdiff_eq_one hn fun h1 ↦ by
    have := (Finset.mem_Icc.mp (hA_sub h1)).1; omega
  have heq : (Finset.Icc 1 n \ A).orderEmbOfFin rfl ⟨_, hk⟩ =
      (Finset.Icc 1 n \ A).orderEmbOfFin rfl ⟨0, hpos⟩ :=
    congrArg _ (Fin.ext (by split_ifs <;> simp))
  have hv := (hval.trans heq).trans hmin; omega

/-- A permutation `π : Equiv.Perm (Fin n)` is interleaved if `n = 0` or `π` arises from some
`A ⊆ [2, n]` of cardinality `(n - 1) / 2` via `interleavedPerm`. -/
def IsInterleavedPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  n = 0 ∨ ∃ (hn : 1 ≤ n) (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 2 n)
    (hA_card : A.card = (n - 1) / 2), interleavedPerm hn A hA_sub hA_card = π

theorem isInterleavedPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsInterleavedPerm π ↔ n = 0 ∨ ∃ (hn : 1 ≤ n) (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 2 n)
      (hA_card : A.card = (n - 1) / 2), interleavedPerm hn A hA_sub hA_card = π := Iff.rfl

/-- For `1 ≤ n`, `IsInterleavedPerm π` holds iff `π = interleavedPerm hn A hA_sub hA_card` for some
`A ⊆ [2, n]` of cardinality `(n - 1) / 2`. -/
theorem isInterleavedPerm_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    IsInterleavedPerm π ↔ ∃ (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 2 n)
      (hA_card : A.card = (n - 1) / 2), interleavedPerm hn A hA_sub hA_card = π :=
  ⟨fun h ↦ h.elim (fun _ ↦ by omega) fun ⟨_, A, hs, hc, hp⟩ ↦ ⟨A, hs, hc, hp⟩,
    fun ⟨A, hs, hc, hp⟩ ↦ Or.inr ⟨hn, A, hs, hc, hp⟩⟩

/-- Extract the 1-based subset `A` occupying the first `(n - 1) / 2` odd 0-based indices of `π`. -/
def interleavedSubset {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦ j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1)).image
    (fun j ↦ (π j).val + 1)

theorem interleavedSubset_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    interleavedSubset π =
      (Finset.univ.filter (fun j : Fin n ↦ j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1)).image
        (fun j ↦ (π j).val + 1) := rfl

@[simp, grind =] theorem card_interleavedSubset {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    (interleavedSubset π).card = (n - 1) / 2 := by
  rw [interleavedSubset_def, Finset.card_image_of_injective _
    (fun i j h ↦ π.injective (Fin.ext (Nat.add_right_cancel h)))]
  have himg : Finset.univ.filter (fun j : Fin n ↦ j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1) =
      Finset.univ.image (fun k : Fin ((n - 1) / 2) ↦ (⟨2 * k.val + 1, by omega⟩ : Fin n)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨⟨j.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨k, hk⟩ ↦ hk ▸ ⟨by dsimp; omega, by dsimp; omega⟩⟩
  rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp at hv; omega)), Finset.card_fin]

@[simp, grind =] theorem interleavedSubset_interleavedPerm {n : ℕ} (hn : 1 ≤ n) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Icc 2 n) (hA_card : A.card = (n - 1) / 2) :
    interleavedSubset (interleavedPerm hn A hA_sub hA_card) = A := by
  ext x; simp only [interleavedSubset_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ hx ▸ (val_interleavedPerm_odd hn A hA_sub hA_card j hj).symm ▸
    Finset.orderEmbOfFin_mem A hA_card _, fun hx ↦ ?_⟩
  obtain ⟨k, rfl⟩ : x ∈ Set.range (A.orderEmbOfFin hA_card) := by rwa [Finset.range_orderEmbOfFin]
  have hk_lt : k.val < (n - 1) / 2 := by omega
  refine ⟨⟨2 * k.val + 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
  rw [val_interleavedPerm_odd hn A hA_sub hA_card _ ⟨by dsimp; omega, by dsimp; omega⟩]
  congr 1; exact Fin.ext (by dsimp; omega)

/-- Structural characterization of interleaved permutations via initial value `0` and strict
monotonicity on the first `(n - 1) / 2` odd 0-based indices and on their complement. -/
theorem isInterleavedPerm_iff_strictMono {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsInterleavedPerm π ↔
      (∀ h0 : 0 < n, (π ⟨0, h0⟩).val = 0) ∧
        (∀ i j : Fin n, i < j → (i.val < 2 * ((n - 1) / 2) ∧ i.val % 2 = 1) →
          (j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1) → π i < π j) ∧
        (∀ i j : Fin n, i < j → ¬ (i.val < 2 * ((n - 1) / 2) ∧ i.val % 2 = 1) →
          ¬ (j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1) → π i < π j) := by
  have hfwd : ∀ (hn : 1 ≤ n) (A : Finset ℕ) (hs : A ⊆ Finset.Icc 2 n) (hc : A.card = (n - 1) / 2),
      let ω := interleavedPerm hn A hs hc
      (∀ h0 : 0 < n, (ω ⟨0, h0⟩).val = 0) ∧
        (∀ i j : Fin n, i < j → (i.val < 2 * ((n - 1) / 2) ∧ i.val % 2 = 1) →
          (j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1) → ω i < ω j) ∧
        (∀ i j : Fin n, i < j → ¬ (i.val < 2 * ((n - 1) / 2) ∧ i.val % 2 = 1) →
          ¬ (j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1) → ω i < ω j) := fun hn A hs hc ↦ by
    obtain ⟨_, _, hm1, hm2⟩ := interleavedEntry_props hn hs hc
    refine ⟨fun _ ↦ val_interleavedPerm_zero hn A hs hc, fun i j hij hi hj ↦ ?_,
      fun i j hij hi hj ↦ ?_⟩ <;>
      rw [Fin.lt_def, ← Nat.add_lt_add_iff_right (k := 1), interleavedPerm_def, interleavedPerm_def]
    exacts [hm1 i j hij hi hj, hm2 i j hij hi hj]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [isInterleavedPerm_def]
  · rw [isInterleavedPerm_iff_of_one_le hn]
    refine ⟨fun ⟨A, hs, hc, hπ⟩ ↦ hπ ▸ hfwd hn A hs hc, fun ⟨h0, hm1, hm2⟩ ↦ ?_⟩
    let A := interleavedSubset π
    have hA_card : A.card = (n - 1) / 2 := card_interleavedSubset hn π
    have hA_sub : A ⊆ Finset.Icc 2 n := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hjf := (Finset.mem_filter.mp hj).2
      have hne0 : (π j).val ≠ 0 := fun hv0 ↦ by
        have hj0 := congrArg Fin.val (π.injective (Fin.ext (hv0.trans (h0 hn).symm)))
        dsimp only at hj0; omega
      have := (π j).isLt; rw [Finset.mem_Icc]; omega
    let ω := interleavedPerm hn A hA_sub hA_card
    obtain ⟨_, hω1, hω2⟩ := hfwd hn A hA_sub hA_card
    let U₁ := Finset.univ.filter (fun j : Fin n ↦ j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1)
    let U₂ := Finset.univ.filter (fun j : Fin n ↦ ¬ (j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1))
    have himg₁ : U₁.image ω = U₁.image π := by
      have heqA : U₁.image (fun j ↦ (ω j).val + 1) = U₁.image (fun j ↦ (π j).val + 1) :=
        interleavedSubset_interleavedPerm hn A hA_sub hA_card
      ext v; constructor <;> (intro hv; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv)
      · obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp
          (heqA ▸ Finset.mem_image_of_mem (fun q ↦ (ω q).val + 1) hj)
        exact Finset.mem_image.mpr ⟨i, hi, Fin.ext (Nat.add_right_cancel hiv)⟩
      · obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp
          (heqA.symm ▸ Finset.mem_image_of_mem (fun q ↦ (π q).val + 1) hj)
        exact Finset.mem_image.mpr ⟨i, hi, Fin.ext (Nat.add_right_cancel hiv)⟩
    have himg₂ : U₂.image ω = U₂.image π := by
      have hcomp : ∀ τ : Equiv.Perm (Fin n), U₂.image τ = Finset.univ \ U₁.image τ := fun τ ↦ by
        ext v; simp only [U₁, U₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff]
        exact ⟨fun ⟨j, hj, hv⟩ ⟨i, hi, hiv⟩ ↦ hj (τ.injective (hiv.trans hv.symm) ▸ hi),
          fun hnot ↦ ⟨τ.symm v, fun h ↦ hnot ⟨τ.symm v, h, τ.apply_symm_apply v⟩,
            τ.apply_symm_apply v⟩⟩
      rw [hcomp ω, hcomp π, himg₁]
    have heq₁ := eq_on_of_strictMono_image_eq
      (fun a ha b hb hab ↦ hω1 a b hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      (fun a ha b hb hab ↦ hm1 a b hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      himg₁
    have heq₂ := eq_on_of_strictMono_image_eq
      (fun a ha b hb hab ↦ hω2 a b hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      (fun a ha b hb hab ↦ hm2 a b hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      himg₂
    exact ⟨A, hA_sub, hA_card, Equiv.ext fun j ↦
      if hj : j.val < 2 * ((n - 1) / 2) ∧ j.val % 2 = 1 then
        heq₁ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      else heq₂ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩

/-- Characterization of pinnacles of an interleaved permutation `π : Equiv.Perm (Fin n)` (`1 ≤ n`):
no index `j ≥ 2 * ((n - 1) / 2)` yields a pinnacle, and for `j < 2 * ((n - 1) / 2)` the value
`(π j).val + 1` belongs to `pinnacleSet π` if and only if `π ⟨j + 1, _⟩ < π j`. -/
theorem interleaved_peak_iff {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)}
    (hπ : IsInterleavedPerm π) :
    (∀ j : Fin n, 2 * ((n - 1) / 2) ≤ j.val → (π j).val + 1 ∉ pinnacleSet π) ∧
    (∀ j : Fin n, (hj : j.val < 2 * ((n - 1) / 2)) →
      ((π j).val + 1 ∈ pinnacleSet π ↔ π ⟨j.val + 1, by omega⟩ < π j)) := by
  obtain ⟨h0_val, hm1, hm2⟩ := (isInterleavedPerm_iff_strictMono π).mp hπ
  have hmem_S : ∀ j : Fin n, (π j).val + 1 ∈ pinnacleSet π ↔ π.IsPeakAt j := fun j ↦ by
    rw [mem_pinnacleSet_iff π]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ π.injective (Fin.ext (Nat.add_right_cancel heq)) ▸ hi,
      fun hj ↦ ⟨j, hj, rfl⟩⟩
  have hstep2 : ∀ (k : ℕ) (hk : k + 2 ≤ 2 * ((n - 1) / 2)),
      π ⟨k, by omega⟩ < π ⟨k + 2, by omega⟩ := fun k hk ↦
    if hp : k % 2 = 1 then
      hm1 ⟨k, by omega⟩ ⟨k + 2, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
        ⟨by dsimp; omega, hp⟩ ⟨by dsimp; omega, by dsimp; omega⟩
    else hm2 ⟨k, by omega⟩ ⟨k + 2, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
  refine ⟨fun j hj hm ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨_, hr, _, hlt2⟩ := (Equiv.Perm.isPeakAt_iff π j).mp ((hmem_S j).mp hm)
    have hev : n % 2 = 0 ∧ j.val = n - 2 := ⟨by omega, by omega⟩
    have e1 : π ⟨j.val + 1, hr⟩ = π ⟨n - 1, by omega⟩ := congrArg π (Fin.ext (by dsimp; omega))
    have e2 : π j = π ⟨n - 2, by omega⟩ := congrArg π (Fin.ext hev.2)
    rw [e1, e2] at hlt2
    exact lt_asymm hlt2 (hm2 ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
      (by rw [Fin.lt_def]; dsimp; omega) (by dsimp; omega) (by dsimp; omega))
  · rw [hmem_S, Equiv.Perm.isPeakAt_iff]
    refine ⟨fun ⟨_, _, _, hr⟩ ↦ hr, fun hr ↦ ?_⟩
    have hj_pos : 0 < j.val := by_contra fun hj0 ↦ by
      have e0 : π j = π ⟨0, hn⟩ := congrArg π (Fin.ext (by dsimp; omega))
      rw [e0, Fin.lt_def, h0_val hn] at hr; simp at hr
    have hl : π ⟨j.val - 1, by omega⟩ < π ⟨j.val + 1, by omega⟩ := by
      have hs := hstep2 (j.val - 1) (by omega)
      rwa [show (⟨j.val - 1 + 2, by omega⟩ : Fin n) = ⟨j.val + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)] at hs
    exact ⟨hj_pos, by omega, lt_trans hl hr, hr⟩

/-- For odd `n`, `π : Equiv.Perm (Fin n)` is interleaved iff `(π 0).val = 0` (`π_1 = 1`) and
`π ⟨k, _⟩ < π ⟨k + 2, _⟩` for all `k + 2 < n`. -/
theorem isInterleavedPerm_iff_of_odd {n : ℕ} (hodd : n % 2 = 1) (π : Equiv.Perm (Fin n)) :
    IsInterleavedPerm π ↔
      (π ⟨0, by omega⟩).val = 0 ∧ ∀ (k : ℕ) (hk : k + 2 < n), π ⟨k, by omega⟩ < π ⟨k + 2, hk⟩ := by
  rw [isInterleavedPerm_iff_strictMono]
  refine ⟨fun ⟨h0, hm1, hm2⟩ ↦ ⟨h0 (by omega), fun k hk ↦ ?_⟩, fun ⟨h0, hstep⟩ ↦ ?_⟩
  · exact if hp : k % 2 = 1 then
      hm1 ⟨k, by omega⟩ ⟨k + 2, hk⟩ (by rw [Fin.lt_def]; dsimp; omega)
        ⟨by dsimp; omega, hp⟩ ⟨by dsimp; omega, by dsimp; omega⟩
    else hm2 ⟨k, by omega⟩ ⟨k + 2, hk⟩ (by rw [Fin.lt_def]; dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
  · have hle : ∀ d k : ℕ, (hk : k + 2 * (d + 1) < n) →
        π ⟨k, by omega⟩ < π ⟨k + 2 * (d + 1), hk⟩ := fun d ↦ by
      induction d with
      | zero => exact hstep
      | succ d ih => exact fun k hk ↦ lt_trans (ih k (by omega)) (hstep _ (by omega))
    refine ⟨fun _ ↦ h0, fun i j hij hi hj ↦ ?_, fun i j hij hi hj ↦ ?_⟩ <;>
      (have : i.val < j.val := hij; let d := (j.val - i.val) / 2 - 1
       rw [show j = ⟨i.val + 2 * (d + 1), by omega⟩ from Fin.ext (by dsimp [d]; omega)]
       exact hle d i.val (by omega))

/-- Computable decidability of `IsInterleavedPerm`. -/
instance instDecidableIsInterleavedPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (IsInterleavedPerm π) :=
  decidable_of_iff _ (isInterleavedPerm_iff_strictMono π).symm

/-- The finset `\mathcal{I}_n` of interleaved permutations in `Equiv.Perm (Fin n)`. -/
def interleavedPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter IsInterleavedPerm

theorem interleavedPerms_def (n : ℕ) :
    interleavedPerms n = Finset.univ.filter IsInterleavedPerm := rfl

@[simp, grind =] theorem mem_interleavedPerms_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ interleavedPerms n ↔ IsInterleavedPerm π := by simp [interleavedPerms_def]

/-- An interleaved permutation `π` (`1 ≤ n`) with `interleavedSubset π = A` equals
`interleavedPerm hn A hA_sub hA_card`. -/
theorem interleavedPerm_eq_of_subset_eq {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)}
    (hπ : IsInterleavedPerm π) {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 2 n)
    (hA_card : A.card = (n - 1) / 2) (hsub : interleavedSubset π = A) :
    interleavedPerm hn A hA_sub hA_card = π := by
  obtain ⟨A', hs', hc', rfl⟩ := (isInterleavedPerm_iff_of_one_le hn π).mp hπ
  rw [interleavedSubset_interleavedPerm] at hsub; subst hsub; rfl

/-- Canonical equivalence between `(n - 1) / 2`-element subsets of `[2, n]` and `\mathcal{I}_n`
for `1 ≤ n`. -/
def interleavedSubsetsEquiv {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 2 n).powersetCard ((n - 1) / 2) ≃ interleavedPerms n where
  toFun A :=
    ⟨interleavedPerm hn A.1 (Finset.mem_powersetCard.mp A.2).1 (Finset.mem_powersetCard.mp A.2).2,
      mem_interleavedPerms_iff.mpr (Or.inr ⟨hn, A.1, (Finset.mem_powersetCard.mp A.2).1,
        (Finset.mem_powersetCard.mp A.2).2, rfl⟩)⟩
  invFun π :=
    ⟨interleavedSubset π.1, by
      obtain ⟨A, hs, hc, hπ⟩ :=
        (isInterleavedPerm_iff_of_one_le hn π.1).mp (mem_interleavedPerms_iff.mp π.2)
      rw [← hπ, interleavedSubset_interleavedPerm]; exact Finset.mem_powersetCard.mpr ⟨hs, hc⟩⟩
  left_inv A := Subtype.ext (interleavedSubset_interleavedPerm hn A.1
    (Finset.mem_powersetCard.mp A.2).1 (Finset.mem_powersetCard.mp A.2).2)
  right_inv π := by
    apply Subtype.ext; dsimp only
    exact interleavedPerm_eq_of_subset_eq hn (mem_interleavedPerms_iff.mp π.2) _ _ rfl

@[simp, grind =] theorem val_interleavedSubsetsEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (A : (Finset.Icc 2 n).powersetCard ((n - 1) / 2)) :
    (interleavedSubsetsEquiv hn A).1 = interleavedPerm hn A.1 (Finset.mem_powersetCard.mp A.2).1
      (Finset.mem_powersetCard.mp A.2).2 := rfl

@[simp, grind =] theorem val_interleavedSubsetsEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (π : interleavedPerms n) :
    ((interleavedSubsetsEquiv hn).symm π).1 = interleavedSubset π.1 := rfl

/-- For every `n : ℕ`, `|\mathcal{I}_n| = \binom{n - 1}{\lfloor (n - 1) / 2 \rfloor}`. -/
theorem card_interleavedPerms (n : ℕ) :
    (interleavedPerms n).card = (n - 1).choose ((n - 1) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hi0 : interleavedPerms 0 = {1} := by
      ext π; simp [isInterleavedPerm_def, Subsingleton.elim π 1]
    simp [hi0]
  · have hcard : ((Finset.Icc 2 n).powersetCard ((n - 1) / 2)).card =
        (interleavedPerms n).card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr (interleavedSubsetsEquiv hn)
    rw [← hcard, Finset.card_powersetCard, Nat.card_Icc, show n + 1 - 2 = n - 1 by omega]

end InterleavedPermutations

end Papers.arxiv_2105_10388
