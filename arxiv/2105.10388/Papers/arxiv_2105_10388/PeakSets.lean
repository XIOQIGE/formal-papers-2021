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

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2105_10388.Defs

/-!
# Admissible Peak Sets and Fibonacci Enumeration

Characterization and Fibonacci enumeration of 1-based peak sets `\mathrm{Pk}\,\pi` of permutations
in `Equiv.Perm (Fin n)` under standard Lean axioms:

- Non-consecutive subset characterization (`Papers.arxiv_2105_10388.exists_perm_peakSet_iff`,
  `Papers.arxiv_2105_10388.mem_admissiblePeakSets_iff_subset`): `S ⊆ [2, n - 1]` is realized as
  `peakSet π` for some `π : Equiv.Perm (Fin n)` if and only if no two elements of `S` are
  consecutive integers.
- Fibonacci enumeration (`Papers.arxiv_2105_10388.admissiblePeakSets`,
  `Papers.arxiv_2105_10388.card_admissiblePeakSets`): `(admissiblePeakSets n).card = Nat.fib n`
  for every `1 ≤ n`, together with small-`n` benchmarks
  (`Papers.arxiv_2105_10388.admissiblePeakSets_small_benchmarks`).

## Main declarations

- `Papers.arxiv_2105_10388.finsetSplitEquiv`,
  `Papers.arxiv_2105_10388.exists_perm_peakSet_iff`,
  `Papers.arxiv_2105_10388.admissiblePeakSets`,
  `Papers.arxiv_2105_10388.mem_admissiblePeakSets_iff`,
  `Papers.arxiv_2105_10388.mem_admissiblePeakSets_iff_subset`,
  `Papers.arxiv_2105_10388.card_admissiblePeakSets`,
  `Papers.arxiv_2105_10388.admissiblePeakSets_small_benchmarks`.

## Source correspondence

`main.tex`:
- Section 1 (line 620, peak-set analogue preceding ``):
  `exists_perm_peakSet_iff`, `admissiblePeakSets`, `mem_admissiblePeakSets_iff_subset`,
  `card_admissiblePeakSets`, and `admissiblePeakSets_small_benchmarks`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10388

section PeakSetCharacterization

/-- Order-preserving equivalence splitting `Fin n` into `Fin a ⊕ Fin b` along a subset
`A : Finset (Fin n)` of cardinality `a` and its complement `Aᶜ` of cardinality `b`. -/
noncomputable def finsetSplitEquiv {n a b : ℕ} (A : Finset (Fin n))
    (hA : A.card = a) (hAc : Aᶜ.card = b) : Fin a ⊕ Fin b ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (A.orderEmbOfFin hA) (Aᶜ.orderEmbOfFin hAc)) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro (i₁ | j₁) (i₂ | j₂) heq <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
      · exact congrArg Sum.inl ((A.orderEmbOfFin hA).injective heq)
      · exact absurd (heq ▸ Finset.orderEmbOfFin_mem A hA i₁)
          (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Aᶜ hAc j₂))
      · exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem A hA i₂)
          (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Aᶜ hAc j₁))
      · exact congrArg Sum.inr ((Aᶜ.orderEmbOfFin hAc).injective heq),
      by
        have hsum : a + b = n := by
          rw [← hA, ← hAc, Finset.card_add_card_compl, Fintype.card_fin]
        simp [hsum]⟩

@[simp, grind =] theorem finsetSplitEquiv_inl {n a b : ℕ} (A : Finset (Fin n))
    (hA : A.card = a) (hAc : Aᶜ.card = b) (i : Fin a) :
    finsetSplitEquiv A hA hAc (Sum.inl i) = A.orderEmbOfFin hA i := rfl

@[simp, grind =] theorem finsetSplitEquiv_inr {n a b : ℕ} (A : Finset (Fin n))
    (hA : A.card = a) (hAc : Aᶜ.card = b) (j : Fin b) :
    finsetSplitEquiv A hA hAc (Sum.inr j) = Aᶜ.orderEmbOfFin hAc j := rfl

private lemma exists_perm_peakSet_of_no_consec {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 2 (n - 1)) (hno : ∀ k ∈ S, k + 1 ∉ S) :
    ∃ π : Equiv.Perm (Fin n), peakSet π = S := by
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val + 1 ∈ S)
  let c : ℕ := Pᶜ.card
  let d : ℕ := P.card
  have hcd : c + d = n := by dsimp [c, d]; rw [Finset.card_compl_add_card, Fintype.card_fin]
  let domEquiv : Fin c ⊕ Fin d ≃ Fin n :=
    (Equiv.sumComm (Fin c) (Fin d)).trans (finsetSplitEquiv P rfl rfl)
  let valEquiv : Fin c ⊕ Fin d ≃ Fin n := finSumFinEquiv.trans (finCongr hcd)
  let π : Equiv.Perm (Fin n) := domEquiv.symm.trans valEquiv
  have hπ_inl : ∀ a : Fin c, (π (Pᶜ.orderEmbOfFin rfl a)).val = a.val := fun a ↦ by
    have hdom : domEquiv (Sum.inl a) = Pᶜ.orderEmbOfFin rfl a := rfl
    rw [← hdom]; change (valEquiv (domEquiv.symm (domEquiv (Sum.inl a)))).val = a.val
    rw [domEquiv.symm_apply_apply]; simp [valEquiv]
  have hπ_inr : ∀ b : Fin d, (π (P.orderEmbOfFin rfl b)).val = c + b.val := fun b ↦ by
    have hdom : domEquiv (Sum.inr b) = P.orderEmbOfFin rfl b := rfl
    rw [← hdom]; change (valEquiv (domEquiv.symm (domEquiv (Sum.inr b)))).val = c + b.val
    rw [domEquiv.symm_apply_apply]; simp [valEquiv]
  have hlow : ∀ x ∈ Pᶜ, (π x).val < c := fun x hx ↦ by
    obtain ⟨a, rfl⟩ : x ∈ Set.range (Pᶜ.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    rw [hπ_inl a]; exact a.isLt
  have hhigh : ∀ x ∈ P, c ≤ (π x).val := fun x hx ↦ by
    obtain ⟨b, rfl⟩ : x ∈ Set.range (P.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    rw [hπ_inr b]; omega
  have hmono : ∀ x₁ ∈ Pᶜ, ∀ x₂ ∈ Pᶜ, x₁ < x₂ → π x₁ < π x₂ := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    obtain ⟨a₁, rfl⟩ : x₁ ∈ Set.range (Pᶜ.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨a₂, rfl⟩ : x₂ ∈ Set.range (Pᶜ.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    rw [Fin.lt_def, hπ_inl a₁, hπ_inl a₂]
    exact (Pᶜ.orderEmbOfFin rfl).lt_iff_lt.mp hlt
  have hpeak_iff : ∀ i : Fin n, π.IsPeakAt i ↔ i ∈ P := fun i ↦ by
    refine ⟨fun hp ↦ ?_, fun hiP ↦ ?_⟩
    · by_contra hiP
      have hiPc : i ∈ Pᶜ := Finset.mem_compl.mpr hiP
      obtain ⟨_, h2, _, hlt2⟩ := (Equiv.Perm.isPeakAt_iff π i).mp hp
      by_cases hnext : (⟨i.val + 1, h2⟩ : Fin n) ∈ P
      · have h1 := hlow i hiPc; have h3 := hhigh ⟨i.val + 1, h2⟩ hnext
        rw [Fin.lt_def] at hlt2; omega
      · exact lt_asymm hlt2 (hmono i hiPc ⟨i.val + 1, h2⟩ (Finset.mem_compl.mpr hnext)
          (by rw [Fin.lt_def]; dsimp; omega))
    · have hiS : i.val + 1 ∈ S := (Finset.mem_filter.mp hiP).2
      have hbnd := Finset.mem_Icc.mp (hS hiS)
      have h2 : i.val + 1 < n := by omega
      have hprevPc : (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n) ∈ Pᶜ :=
        Finset.mem_compl.mpr fun hm ↦ by
          have hmS : i.val - 1 + 1 ∈ S := (Finset.mem_filter.mp hm).2
          have heq : i.val - 1 + 1 + 1 = i.val + 1 := by omega
          exact hno _ hmS (heq ▸ hiS)
      have hnextPc : (⟨i.val + 1, h2⟩ : Fin n) ∈ Pᶜ := Finset.mem_compl.mpr fun hm ↦
        hno (i.val + 1) hiS (Finset.mem_filter.mp hm).2
      exact (Equiv.Perm.isPeakAt_iff π i).mpr ⟨by omega, h2,
        Fin.lt_def.mpr (lt_of_lt_of_le (hlow _ hprevPc) (hhigh i hiP)),
        Fin.lt_def.mpr (lt_of_lt_of_le (hlow _ hnextPc) (hhigh i hiP))⟩
  refine ⟨π, Finset.ext fun k ↦ ?_⟩
  rw [mem_peakSet_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp ((hpeak_iff i).mp hi)).2
  · intro hkS
    obtain ⟨hk2, hkn⟩ := Finset.mem_Icc.mp (hS hkS)
    have hlt_n : k - 1 < n := by omega
    have hk_eq : k - 1 + 1 = k := by omega
    exact ⟨⟨k - 1, hlt_n⟩, (hpeak_iff _).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; rwa [hk_eq]⟩), hk_eq⟩

/-- A subset `S ⊆ [2, n - 1]` is the 1-based peak set of some permutation `π : Equiv.Perm (Fin n)`
if and only if no two elements of `S` are consecutive integers. -/
theorem exists_perm_peakSet_iff {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 2 (n - 1)) :
    (∃ π : Equiv.Perm (Fin n), peakSet π = S) ↔ ∀ k ∈ S, k + 1 ∉ S :=
  ⟨fun ⟨π, hπ⟩ _ hk ↦ hπ ▸ not_mem_peakSet_add_one π (hπ.symm ▸ hk),
    exists_perm_peakSet_of_no_consec hS⟩

/-- The finset of all 1-based peak sets realized by permutations in `Equiv.Perm (Fin n)`. -/
def admissiblePeakSets (n : ℕ) : Finset (Finset ℕ) :=
  Finset.univ.image (peakSet (n := n))

theorem admissiblePeakSets_def (n : ℕ) :
    admissiblePeakSets n = Finset.univ.image (peakSet (n := n)) := rfl

@[simp, grind =] theorem mem_admissiblePeakSets_iff {n : ℕ} {S : Finset ℕ} :
    S ∈ admissiblePeakSets n ↔ ∃ π : Equiv.Perm (Fin n), peakSet π = S := by
  simp [admissiblePeakSets_def]

/-- A finset `S` belongs to `admissiblePeakSets n` if and only if `S ⊆ [2, n - 1]` and no two
elements of `S` are consecutive. -/
theorem mem_admissiblePeakSets_iff_subset {n : ℕ} {S : Finset ℕ} :
    S ∈ admissiblePeakSets n ↔ S ⊆ Finset.Icc 2 (n - 1) ∧ ∀ k ∈ S, k + 1 ∉ S := by
  rw [mem_admissiblePeakSets_iff]
  exact ⟨fun ⟨π, hπ⟩ ↦ ⟨hπ ▸ peakSet_subset_Icc π,
      fun _ hk ↦ hπ ▸ not_mem_peakSet_add_one π (hπ.symm ▸ hk)⟩,
    fun ⟨hsub, hno⟩ ↦ (exists_perm_peakSet_iff hsub).mpr hno⟩

/-- For every `1 ≤ n`, the number of admissible peak sets of `Equiv.Perm (Fin n)` equals the
Fibonacci number `Nat.fib n`. -/
theorem card_admissiblePeakSets {n : ℕ} (hn : 1 ≤ n) :
    (admissiblePeakSets n).card = Nat.fib n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · have heq : admissiblePeakSets 1 = {∅} := Finset.ext fun S ↦ by
        rw [mem_admissiblePeakSets_iff_subset, Finset.mem_singleton]
        exact ⟨fun ⟨h, _⟩ ↦ Finset.subset_empty.mp (h.trans (by decide)),
          fun h ↦ h ▸ ⟨Finset.empty_subset _, by simp⟩⟩
      rw [heq]; rfl
    · have heq : admissiblePeakSets 2 = {∅} := Finset.ext fun S ↦ by
        rw [mem_admissiblePeakSets_iff_subset, Finset.mem_singleton]
        exact ⟨fun ⟨h, _⟩ ↦ Finset.subset_empty.mp (h.trans (by decide)),
          fun h ↦ h ▸ ⟨Finset.empty_subset _, by simp⟩⟩
      rw [heq]; rfl
    · let Apos := (admissiblePeakSets (k + 3)).filter (fun S ↦ k + 2 ∈ S)
      let Aneg := (admissiblePeakSets (k + 3)).filter (fun S ↦ k + 2 ∉ S)
      have hunion : admissiblePeakSets (k + 3) = Apos ∪ Aneg := by
        ext S; simp only [Apos, Aneg, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint Apos Aneg := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
      have hneg : Aneg = admissiblePeakSets (k + 2) := Finset.ext fun S ↦ by
        rw [Finset.mem_filter, mem_admissiblePeakSets_iff_subset, mem_admissiblePeakSets_iff_subset]
        refine ⟨fun ⟨⟨hsub, hno⟩, hnot⟩ ↦ ⟨fun x hx ↦ ?_, hno⟩,
          fun ⟨hsub, hno⟩ ↦ ⟨⟨hsub.trans (Finset.Icc_subset_Icc_right (by omega)), hno⟩,
            fun hm ↦ by have := (Finset.mem_Icc.mp (hsub hm)).2; omega⟩⟩
        have hb := Finset.mem_Icc.mp (hsub hx)
        have : x ≠ k + 2 := fun heq ↦ hnot (heq ▸ hx)
        exact Finset.mem_Icc.mpr ⟨hb.1, by omega⟩
      have hpos : Apos = (admissiblePeakSets (k + 1)).image (insert (k + 2)) := by
        ext S; rw [Finset.mem_filter, mem_admissiblePeakSets_iff_subset, Finset.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨hsub, hno⟩, hmem⟩
          refine ⟨S.erase (k + 2), mem_admissiblePeakSets_iff_subset.mpr ⟨fun x hx ↦ ?_,
            fun x hx hx1 ↦ hno x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hx1)⟩,
            Finset.insert_erase hmem⟩
          have hxS := Finset.mem_of_mem_erase hx
          have : x ≠ k + 2 := Finset.ne_of_mem_erase hx
          have : x ≠ k + 1 := fun heq ↦ hno (k + 1) (heq ▸ hxS) hmem
          have hb := Finset.mem_Icc.mp (hsub hxS)
          exact Finset.mem_Icc.mpr ⟨hb.1, by omega⟩
        · rintro ⟨T, hT, rfl⟩
          obtain ⟨hTsub, hTno⟩ := mem_admissiblePeakSets_iff_subset.mp hT
          refine ⟨⟨fun x hx ↦ (Finset.mem_insert.mp hx).elim
            (fun h ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun hxT ↦ Finset.Icc_subset_Icc_right (by omega) (hTsub hxT)),
            fun x hx hx1 ↦ ?_⟩, Finset.mem_insert_self _ _⟩
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact (Finset.mem_insert.mp hx1).elim (by omega) fun hx1T ↦ by
              have := (Finset.mem_Icc.mp (hTsub hx1T)).2; omega
          · have hb := (Finset.mem_Icc.mp (hTsub hxT)).2
            exact (Finset.mem_insert.mp hx1).elim (by omega) (hTno x hxT)
      have hinj : Set.InjOn (insert (k + 2) : Finset ℕ → Finset ℕ)
          (admissiblePeakSets (k + 1) : Set (Finset ℕ)) :=
        fun T₁ hT₁ T₂ hT₂ heq ↦ by
          rw [Finset.mem_coe, mem_admissiblePeakSets_iff_subset] at hT₁ hT₂
          have hnot₁ : k + 2 ∉ T₁ := fun hm ↦ by have := (Finset.mem_Icc.mp (hT₁.1 hm)).2; omega
          have hnot₂ : k + 2 ∉ T₂ := fun hm ↦ by have := (Finset.mem_Icc.mp (hT₂.1 hm)).2; omega
          have her := congrArg (fun A : Finset ℕ ↦ A.erase (k + 2)) heq
          rwa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at her
      rw [hunion, Finset.card_union_of_disjoint hdisj, hpos, Finset.card_image_of_injOn hinj, hneg,
        ih k (by omega), ih (k + 1) (by omega)]
      exact (Nat.fib_add_two (n := k + 1)).symm

/-- Concrete benchmark values of `admissiblePeakSets n` and Fibonacci cardinalities for
`1 ≤ n ≤ 5`. -/
theorem admissiblePeakSets_small_benchmarks :
    admissiblePeakSets 1 = {∅} ∧
      admissiblePeakSets 2 = {∅} ∧
      admissiblePeakSets 3 = {∅, {2}} ∧
      admissiblePeakSets 4 = {∅, {2}, {3}} ∧
      admissiblePeakSets 5 = {∅, {2}, {3}, {4}, {2, 4}} := by
  have heq : ∀ n : ℕ, admissiblePeakSets n =
      (Finset.Icc 2 (n - 1)).powerset.filter (fun S ↦ ∀ k ∈ S, k + 1 ∉ S) := fun n ↦ by
    ext S; rw [mem_admissiblePeakSets_iff_subset, Finset.mem_filter, Finset.mem_powerset]
  rw [heq 1, heq 2, heq 3, heq 4, heq 5]
  decide

end PeakSetCharacterization

end Papers.arxiv_2105_10388
