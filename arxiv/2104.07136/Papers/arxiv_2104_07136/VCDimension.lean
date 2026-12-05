module

/- Source paper attribution (adapted work):
   Adapted from: Alirio Gómez Gómez and Pedro L. Kaufmann,
   "On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$",
   arXiv:2104.07136 (2021-04-14), https://arxiv.org/abs/2104.07136.
   Copyright (c) 2021 Alirio Gómez Gómez and Pedro L. Kaufmann, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Vapnik–Chervonenkis Dimension of Arbitrary Set Families

This module defines and develops the extended-natural-number Vapnik–Chervonenkis dimension
$\mathrm{VC}(\mathcal{C}) \in \mathbb{N} \cup \{\infty\}$ of an arbitrary set family
$\mathcal{C} \subseteq \mathcal{P}(\alpha)$ over `ProbabilityTheory.ShattersSet` and
`ProbabilityTheory.HasVCDimLe` from `PaperLib.Probability.EmpiricalProcess.Shattering`,
for Alirio Gómez Gómez and Pedro L. Kaufmann,
*On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$*
(`arxiv.tex`, arXiv:2104.07136).

## Main declarations

- `Papers.arxiv_2104_07136.vcDim`, `Papers.arxiv_2104_07136.vcDim_def`: the VC dimension
  `vcDim 𝒞 : ℕ∞` defined as the supremum of cardinalities of finite subsets shattered by `𝒞`
  (`0` when `𝒞 = ∅`).
- `Papers.arxiv_2104_07136.card_le_vcDim_of_shattersSet`,
  `Papers.arxiv_2104_07136.encard_le_vcDim_of_shattersSet`,
  `Papers.arxiv_2104_07136.vcDim_le_iff_hasVCDimLe`,
  `Papers.arxiv_2104_07136.vcDim_le_of_hasVCDimLe`,
  `Papers.arxiv_2104_07136.vcDim_le_nat_iff`,
  `Papers.arxiv_2104_07136.le_vcDim_iff_exists_shattersSet`,
  `Papers.arxiv_2104_07136.le_vcDim_iff_exists_shattersSet_of_nonempty`,
  `Papers.arxiv_2104_07136.vcDim_eq_nat_iff`,
  `Papers.arxiv_2104_07136.exists_shattersSet_card_eq_vcDim`,
  `Papers.arxiv_2104_07136.vcDim_eq_top_iff`,
  `Papers.arxiv_2104_07136.vcDim_eq_top_iff_forall_not_hasVCDimLe`,
  `Papers.arxiv_2104_07136.vcDim_lt_top_iff_exists_hasVCDimLe`,
  `Papers.arxiv_2104_07136.vcDim_ne_top_iff_exists_hasVCDimLe`,
  `Papers.arxiv_2104_07136.hasVCDimLe_toNat_of_ne_top`,
  `Papers.arxiv_2104_07136.vcDim_mono`,
  `Papers.arxiv_2104_07136.vcDim_empty`,
  `Papers.arxiv_2104_07136.vcDim_singleton`,
  `Papers.arxiv_2104_07136.vcDim_eq_zero_iff_hasVCDimLe`,
  `Papers.arxiv_2104_07136.zero_lt_vcDim_iff`,
  `Papers.arxiv_2104_07136.vcDim_eq_zero_iff`,
  `Papers.arxiv_2104_07136.vcDim_le_card`,
  `Papers.arxiv_2104_07136.vcDim_univ`,
  `Papers.arxiv_2104_07136.vcDim_univ_of_infinite`: order-theoretic, attainment, finiteness,
  monotonicity, and boundary characterizations of `vcDim`.
- `Papers.arxiv_2104_07136.vcDim_le_of_preimage`,
  `Papers.arxiv_2104_07136.vcDim_le_of_image_injOn`,
  `Papers.arxiv_2104_07136.shattersSet_image_iff_of_injective`,
  `Papers.arxiv_2104_07136.vcDim_image_of_injective`,
  `Papers.arxiv_2104_07136.vcDim_image_equiv`,
  `Papers.arxiv_2104_07136.vcDim_preimage_equiv`: transfer of shattering and VC dimension under
  preimages, images, injections, and equivalences.
- `Papers.arxiv_2104_07136.finsetVCDim_eq_vcDim`: bridge between Mathlib's `Finset.vcDim` and
  `vcDim`.

## Source correspondence

Corresponds to `arxiv.tex` (arXiv:2104.07136, 2021-04-14):
- Section 1 (Introduction, lines 130–133): definition of $\mathrm{VC}\text{-}\mathrm{dim}$
  (`vcDim`, `vcDim_def`) and characterization via finite shattered subsets.
- Section 2 (Proof of main results): attainment of finite VC dimension
  (`exists_shattersSet_card_eq_vcDim`), preimage and injective-image transfer
  (`vcDim_le_of_preimage`, `vcDim_le_of_image_injOn`), and coordinate-permutation transfer
  (`shattersSet_image_iff_of_injective`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_07136

open ProbabilityTheory

/-! ### 1. Definition, Order Characterizations, and Attainment -/

section Basic

variable {α : Type*}

/-- Vapnik–Chervonenkis dimension $\mathrm{VC}(\mathcal{C}) \in \mathbb{N} \cup \{\infty\}$ of a
set family $\mathcal{C} \subseteq \mathcal{P}(\alpha)$, defined as the supremum of cardinalities of
finite subsets shattered by $\mathcal{C}$ (evaluating to $0$ when $\mathcal{C} = \emptyset$). -/
noncomputable def vcDim (𝒞 : Set (Set α)) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) ''
    {n : ℕ | ∃ S : Finset α, S.card = n ∧ ShattersSet 𝒞 (S : Set α)})

/-- Definitional expansion of `vcDim`. -/
lemma vcDim_def (𝒞 : Set (Set α)) :
    vcDim 𝒞 = sSup ((Nat.cast : ℕ → ℕ∞) ''
      {n : ℕ | ∃ S : Finset α, S.card = n ∧ ShattersSet 𝒞 (S : Set α)}) :=
  rfl

/-- Every finite subset $S$ shattered by $\mathcal{C}$ satisfies
$|S| \le \mathrm{VC}(\mathcal{C})$. -/
theorem card_le_vcDim_of_shattersSet {𝒞 : Set (Set α)} {S : Finset α}
    (h : ShattersSet 𝒞 (S : Set α)) : (S.card : ℕ∞) ≤ vcDim 𝒞 :=
  le_sSup ⟨S.card, ⟨S, rfl, h⟩, rfl⟩

/-- Every subset $S \subseteq \alpha$ shattered by $\mathcal{C}$ satisfies
`S.encard ≤ vcDim 𝒞`. -/
theorem encard_le_vcDim_of_shattersSet {𝒞 : Set (Set α)} {S : Set α} (h : ShattersSet 𝒞 S) :
    S.encard ≤ vcDim 𝒞 := by
  by_cases hfin : S.Finite
  · rw [hfin.encard_eq_coe_toFinset_card]
    refine card_le_vcDim_of_shattersSet ?_
    simpa [hfin.coe_toFinset] using h
  · rw [Set.Infinite.encard_eq hfin, top_le_iff, eq_top_iff]
    refine le_sSup_iff.mpr fun b hb ↦ ?_
    cases b with
    | top => exact le_rfl
    | coe n =>
      obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hfin (n + 1)
      have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
        simpa [hFcard] using hb ⟨F.card, ⟨F, rfl, h.mono_right hFS⟩, rfl⟩
      have hlt : n + 1 ≤ n := Nat.cast_le.mp hle
      omega

/-- Equivalence between `vcDim 𝒞 ≤ d` and `HasVCDimLe 𝒞 d` for all $d \in \mathbb{N}$. -/
theorem vcDim_le_iff_hasVCDimLe {𝒞 : Set (Set α)} {d : ℕ} :
    vcDim 𝒞 ≤ (d : ℕ∞) ↔ HasVCDimLe 𝒞 d := by
  refine ⟨fun hle S hcard hshat ↦ ?_, fun hvc ↦ ?_⟩
  · have hle' : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) :=
      (hcard ▸ card_le_vcDim_of_shattersSet hshat).trans hle
    have hnat : d + 1 ≤ d := Nat.cast_le.mp hle'
    omega
  · rw [vcDim_def]
    refine sSup_le ?_
    rintro _ ⟨n, ⟨S, rfl, hshat⟩, rfl⟩
    by_contra! hgt
    have hnat : d < S.card := Nat.cast_lt.mp hgt
    exact hasVCDimLe_iff_forall_card_gt.mp hvc S hnat hshat

/-- `HasVCDimLe 𝒞 d` implies `vcDim 𝒞 ≤ (d : ℕ∞)`. -/
theorem vcDim_le_of_hasVCDimLe {𝒞 : Set (Set α)} {d : ℕ} (h : HasVCDimLe 𝒞 d) :
    vcDim 𝒞 ≤ (d : ℕ∞) :=
  vcDim_le_iff_hasVCDimLe.mpr h

/-- `vcDim 𝒞 ≤ d` iff every finite subset shattered by $\mathcal{C}$ has cardinality at most $d$. -/
theorem vcDim_le_nat_iff {𝒞 : Set (Set α)} {d : ℕ} :
    vcDim 𝒞 ≤ (d : ℕ∞) ↔ ∀ S : Finset α, ShattersSet 𝒞 (S : Set α) → S.card ≤ d := by
  rw [vcDim_le_iff_hasVCDimLe, hasVCDimLe_iff_forall_card_gt]
  exact ⟨fun h S hS ↦ not_lt.mp fun hgt ↦ h S hgt hS, fun h S hgt hS ↦ (not_le_of_gt hgt) (h S hS)⟩

/-- For every positive $d \in \mathbb{N}$, `d ≤ vcDim 𝒞` iff $\mathcal{C}$ shatters some finite
subset of cardinality $d$. -/
theorem le_vcDim_iff_exists_shattersSet {𝒞 : Set (Set α)} {d : ℕ} (hd : 0 < d) :
    (d : ℕ∞) ≤ vcDim 𝒞 ↔ ∃ S : Finset α, S.card = d ∧ ShattersSet 𝒞 (S : Set α) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hiff : ((k + 1 : ℕ) : ℕ∞) ≤ vcDim 𝒞 ↔ (k : ℕ∞) < vcDim 𝒞 := by
    cases h : vcDim 𝒞 with
    | top => simp
    | coe m => norm_cast
  rw [hiff, ← not_le, vcDim_le_iff_hasVCDimLe, hasVCDimLe_iff]
  push Not
  rfl

/-- For every nonempty set family $\mathcal{C}$ and every $d \in \mathbb{N}$, `d ≤ vcDim 𝒞` iff
$\mathcal{C}$ shatters some finite subset of cardinality $d$. -/
theorem le_vcDim_iff_exists_shattersSet_of_nonempty {𝒞 : Set (Set α)} (h𝒞 : 𝒞.Nonempty) (d : ℕ) :
    (d : ℕ∞) ≤ vcDim 𝒞 ↔ ∃ S : Finset α, S.card = d ∧ ShattersSet 𝒞 (S : Set α) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, zero_le, Finset.card_eq_zero, exists_eq_left,
      Finset.coe_empty, shattersSet_empty_iff, h𝒞]
  · exact le_vcDim_iff_exists_shattersSet hd

/-- Exact natural-number characterization of `vcDim 𝒞 = d` for nonempty families $\mathcal{C}$. -/
theorem vcDim_eq_nat_iff {𝒞 : Set (Set α)} (h𝒞 : 𝒞.Nonempty) {d : ℕ} :
    vcDim 𝒞 = (d : ℕ∞) ↔
      HasVCDimLe 𝒞 d ∧ ∃ S : Finset α, S.card = d ∧ ShattersSet 𝒞 (S : Set α) := by
  rw [le_antisymm_iff, vcDim_le_iff_hasVCDimLe, le_vcDim_iff_exists_shattersSet_of_nonempty h𝒞 d]

/-- Attainment: every nonempty set family $\mathcal{C}$ with finite `vcDim 𝒞` shatters a finite
subset of exact cardinality `vcDim 𝒞`. -/
theorem exists_shattersSet_card_eq_vcDim {𝒞 : Set (Set α)} (h𝒞 : 𝒞.Nonempty)
    (hne : vcDim 𝒞 ≠ ⊤) :
    ∃ S : Finset α, (S.card : ℕ∞) = vcDim 𝒞 ∧ ShattersSet 𝒞 (S : Set α) := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
  obtain ⟨S, hScard, hSshat⟩ := (vcDim_eq_nat_iff h𝒞).mp hd.symm |>.2
  exact ⟨S, by rw [hScard, hd], hSshat⟩

/-- Infinite VC dimension characterization: `vcDim 𝒞 = ⊤` iff $\mathcal{C}$ shatters finite
subsets of every cardinality $n \in \mathbb{N}$. -/
theorem vcDim_eq_top_iff {𝒞 : Set (Set α)} :
    vcDim 𝒞 = ⊤ ↔ ∀ n : ℕ, ∃ S : Finset α, S.card = n ∧ ShattersSet 𝒞 (S : Set α) := by
  refine ⟨fun htop n ↦ ?_, fun h ↦ ?_⟩
  · have hsucc : ((n + 1 : ℕ) : ℕ∞) ≤ vcDim 𝒞 := htop.symm ▸ le_top
    obtain ⟨S', hS'card, hS'shat⟩ :=
      (le_vcDim_iff_exists_shattersSet (Nat.succ_pos n)).mp hsucc
    obtain ⟨S, hSS', hScard⟩ := Finset.exists_subset_card_eq (hS'card ▸ Nat.le_succ n)
    exact ⟨S, hScard, hS'shat.mono_right (Finset.coe_subset.mpr hSS')⟩
  · rw [eq_top_iff]
    refine le_sSup_iff.mpr fun b hb ↦ ?_
    cases b with
    | top => exact le_rfl
    | coe m =>
      obtain ⟨S, hcard, hshat⟩ := h (m + 1)
      have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by
        simpa [hcard] using hb ⟨S.card, ⟨S, rfl, hshat⟩, rfl⟩
      have hnat : m + 1 ≤ m := Nat.cast_le.mp hle
      omega

/-- `vcDim 𝒞 = ⊤` iff $\mathcal{C}$ fails `HasVCDimLe 𝒞 d` for every $d \in \mathbb{N}$. -/
theorem vcDim_eq_top_iff_forall_not_hasVCDimLe {𝒞 : Set (Set α)} :
    vcDim 𝒞 = ⊤ ↔ ∀ d : ℕ, ¬ HasVCDimLe 𝒞 d := by
  simp_rw [← vcDim_le_iff_hasVCDimLe, not_le]
  refine ⟨fun h d ↦ h.symm ▸ ENat.natCast_lt_top d, fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
  exact (h d).ne' hd.symm

/-- `vcDim 𝒞 < ⊤` iff $\mathcal{C}$ has bounded VC dimension `HasVCDimLe 𝒞 d` for some
$d \in \mathbb{N}$. -/
theorem vcDim_lt_top_iff_exists_hasVCDimLe {𝒞 : Set (Set α)} :
    vcDim 𝒞 < ⊤ ↔ ∃ d : ℕ, HasVCDimLe 𝒞 d := by
  rw [lt_top_iff_ne_top, ne_eq, vcDim_eq_top_iff_forall_not_hasVCDimLe]
  push Not
  rfl

/-- `vcDim 𝒞 ≠ ⊤` iff $\mathcal{C}$ has bounded VC dimension `HasVCDimLe 𝒞 d` for some
$d \in \mathbb{N}$. -/
theorem vcDim_ne_top_iff_exists_hasVCDimLe {𝒞 : Set (Set α)} :
    vcDim 𝒞 ≠ ⊤ ↔ ∃ d : ℕ, HasVCDimLe 𝒞 d :=
  lt_top_iff_ne_top.symm.trans vcDim_lt_top_iff_exists_hasVCDimLe

/-- Whenever `vcDim 𝒞 ≠ ⊤`, $\mathcal{C}$ satisfies `HasVCDimLe 𝒞 (vcDim 𝒞).toNat`. -/
theorem hasVCDimLe_toNat_of_ne_top {𝒞 : Set (Set α)} (hne : vcDim 𝒞 ≠ ⊤) :
    HasVCDimLe 𝒞 (vcDim 𝒞).toNat :=
  vcDim_le_iff_hasVCDimLe.mp (ENat.natCast_toNat hne).ge

/-- Monotonicity of `vcDim` under set-family inclusion $\mathcal{C} \subseteq \mathcal{D}$. -/
@[gcongr]
theorem vcDim_mono {𝒞 𝒟 : Set (Set α)} (hsub : 𝒞 ⊆ 𝒟) : vcDim 𝒞 ≤ vcDim 𝒟 := by
  rw [vcDim_def, vcDim_def]
  refine sSup_le_sSup (Set.image_mono fun n ⟨S, hcard, hshat⟩ ↦ ?_)
  exact ⟨S, hcard, hshat.mono_left hsub⟩

/-- The VC dimension of the empty set family is $0$. -/
@[simp, grind =]
theorem vcDim_empty : vcDim (∅ : Set (Set α)) = 0 :=
  le_antisymm (vcDim_le_of_hasVCDimLe (hasVCDimLe_empty (α := α) 0)) bot_le

/-- The VC dimension of any singleton set family $\{C\}$ is $0$. -/
@[simp, grind =]
theorem vcDim_singleton (C : Set α) : vcDim ({C} : Set (Set α)) = 0 :=
  le_antisymm (vcDim_le_of_hasVCDimLe (hasVCDimLe_singleton C 0)) bot_le

/-- `vcDim 𝒞 = 0` iff `HasVCDimLe 𝒞 0`. -/
theorem vcDim_eq_zero_iff_hasVCDimLe {𝒞 : Set (Set α)} :
    vcDim 𝒞 = 0 ↔ HasVCDimLe 𝒞 0 := by
  rw [← nonpos_iff_eq_zero, ← ENat.natCast_zero, vcDim_le_iff_hasVCDimLe]

/-- `0 < vcDim 𝒞` iff $\mathcal{C}$ shatters at least one singleton $\{a\} \subseteq \alpha$. -/
theorem zero_lt_vcDim_iff {𝒞 : Set (Set α)} :
    0 < vcDim 𝒞 ↔ ∃ a : α, ShattersSet 𝒞 {a} := by
  rw [← Order.one_le_iff_pos, ← Nat.cast_one,
    le_vcDim_iff_exists_shattersSet zero_lt_one]
  refine ⟨fun ⟨S, hcard, hshat⟩ ↦ ?_, fun ⟨a, hshat⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨a, by simpa using hshat⟩
  · exact ⟨{a}, Finset.card_singleton a, by simpa using hshat⟩

/-- `vcDim 𝒞 = 0` iff $\mathcal{C}$ shatters no singleton $\{a\} \subseteq \alpha$. -/
theorem vcDim_eq_zero_iff {𝒞 : Set (Set α)} :
    vcDim 𝒞 = 0 ↔ ∀ a : α, ¬ ShattersSet 𝒞 {a} := by
  rw [← pos_iff_ne_zero.not_left, zero_lt_vcDim_iff]
  push Not
  rfl

/-- On a finite ground type `α`, every set family has `vcDim 𝒞 ≤ Fintype.card α`. -/
theorem vcDim_le_card [Fintype α] (𝒞 : Set (Set α)) : vcDim 𝒞 ≤ Fintype.card α :=
  vcDim_le_nat_iff.mpr fun S _ ↦ Finset.card_le_univ S

/-- On a finite ground type `α`, the full powerset has `vcDim Set.univ = Fintype.card α`. -/
theorem vcDim_univ [Fintype α] : vcDim (Set.univ : Set (Set α)) = Fintype.card α :=
  le_antisymm (vcDim_le_card _)
    (by simpa using
      card_le_vcDim_of_shattersSet (shattersSet_univ ((Finset.univ : Finset α) : Set α)))

/-- On an infinite ground type `α`, the full powerset has `vcDim Set.univ = ⊤`. -/
theorem vcDim_univ_of_infinite [Infinite α] : vcDim (Set.univ : Set (Set α)) = ⊤ :=
  vcDim_eq_top_iff.mpr fun n ↦
    let ⟨S, hcard⟩ := Infinite.exists_subset_card_eq α n
    ⟨S, hcard, shattersSet_univ (S : Set α)⟩

end Basic

/-! ### 2. Map Transfer and Equivalence Invariance -/

section Transfer

variable {α β : Type*}

private lemma shattersSet_of_preimage_image_injOn {f : α → β} {𝒟 : Set (Set β)} {𝒞 : Set (Set α)}
    {T : Set α} (hS : ShattersSet 𝒟 (f '' T)) (hpre : ∀ D ∈ 𝒟, f ⁻¹' D ∈ 𝒞)
    (hinj : Set.InjOn f T) : ShattersSet 𝒞 T := by
  intro U hU
  obtain ⟨D, hD, hSD⟩ := hS (Set.image_mono hU)
  refine ⟨f ⁻¹' D, hpre D hD, Set.Subset.antisymm ?_ ?_⟩
  · rintro a ⟨haT, haD⟩
    have hfa : f a ∈ (f '' T) ∩ D := ⟨⟨a, haT, rfl⟩, haD⟩
    rw [hSD] at hfa
    obtain ⟨a', ha'U, ha'eq⟩ := hfa
    exact (hinj (hU ha'U) haT ha'eq).symm ▸ ha'U
  · intro a haU
    refine ⟨hU haU, ?_⟩
    have hfa : f a ∈ f '' U := ⟨a, haU, rfl⟩
    rw [← hSD] at hfa
    exact hfa.2

private lemma shattersSet_of_preimage_mem {f : α → β} {𝒟 : Set (Set β)} {𝒞 : Set (Set α)}
    {S : Finset β} (hS : ShattersSet 𝒟 (S : Set β)) (hpre : ∀ D ∈ 𝒟, f ⁻¹' D ∈ 𝒞)
    (hsub : (S : Set β) ⊆ Set.range f) :
    ∃ T : Finset α, T.card = S.card ∧ ShattersSet 𝒞 (T : Set α) := by
  classical
  have hchoose : ∀ b : S, ∃ a : α, f a = b.1 := fun b ↦ hsub b.2
  let g : S → α := fun b ↦ Classical.choose (hchoose b)
  have hg : ∀ b : S, f (g b) = b.1 := fun b ↦ Classical.choose_spec (hchoose b)
  have hg_inj : Function.Injective g := fun b₁ b₂ heq ↦
    Subtype.ext (by rw [← hg b₁, ← hg b₂, heq])
  let T : Finset α := S.attach.map ⟨g, hg_inj⟩
  have hTcard : T.card = S.card := by simp [T]
  have him : f '' (T : Set α) = (S : Set β) := by
    ext b
    simp only [Set.mem_image, Finset.mem_coe, T, Finset.mem_map, Finset.mem_attach,
      Function.Embedding.coeFn_mk, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      simpa [hg ⟨b, hb⟩] using hb
    · intro hb
      exact ⟨g ⟨b, hb⟩, ⟨b, hb, rfl⟩, hg ⟨b, hb⟩⟩
  have hinj : Set.InjOn f (T : Set α) := by
    rintro _ ha₁ _ ha₂ hfeq
    simp only [Finset.mem_coe, T, Finset.mem_map, Finset.mem_attach,
      Function.Embedding.coeFn_mk, true_and, Subtype.exists] at ha₁ ha₂
    obtain ⟨b₁, hb₁, rfl⟩ := ha₁
    obtain ⟨b₂, hb₂, rfl⟩ := ha₂
    have hbeq : b₁ = b₂ := by simpa [hg ⟨b₁, hb₁⟩, hg ⟨b₂, hb₂⟩] using hfeq
    subst hbeq
    rfl
  exact ⟨T, hTcard, shattersSet_of_preimage_image_injOn (him.symm ▸ hS) hpre hinj⟩

/-- Surjective preimage monotonicity: if $f : \alpha \to \beta$ is surjective and
$f^{-1}(D) \in \mathcal{C}$ for every $D \in \mathcal{D}$, then
$\mathrm{VC}(\mathcal{D}) \le \mathrm{VC}(\mathcal{C})$. -/
theorem vcDim_le_of_preimage {f : α → β} (hf : Function.Surjective f)
    {𝒟 : Set (Set β)} {𝒞 : Set (Set α)} (hpre : ∀ D ∈ 𝒟, f ⁻¹' D ∈ 𝒞) :
    vcDim 𝒟 ≤ vcDim 𝒞 := by
  rw [vcDim_def]
  refine sSup_le ?_
  rintro _ ⟨n, ⟨S, rfl, hS⟩, rfl⟩
  have hsub : (S : Set β) ⊆ Set.range f := hf.range_eq.symm ▸ Set.subset_univ _
  obtain ⟨T, hTcard, hTshat⟩ := shattersSet_of_preimage_mem hS hpre hsub
  exact hTcard ▸ card_le_vcDim_of_shattersSet hTshat

private lemma shattersSet_image {f : α → β} {𝒞 : Set (Set α)} {𝒟 : Set (Set β)} {S : Set α}
    (hS : ShattersSet 𝒞 S) (him : ∀ C ∈ 𝒞, f '' C ∈ 𝒟)
    (hmem : ∀ C ∈ 𝒞, ∀ x ∈ S, f x ∈ f '' C → x ∈ C) :
    ShattersSet 𝒟 (f '' S) := by
  intro T' hT'
  obtain ⟨C, hC, hSC⟩ := hS (Set.inter_subset_left (s := S) (t := f ⁻¹' T'))
  refine ⟨f '' C, him C hC, Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨⟨x, hxS, rfl⟩, hyC⟩
    have hxC : x ∈ C := hmem C hC x hxS hyC
    have hxT : x ∈ S ∩ f ⁻¹' T' := hSC ▸ ⟨hxS, hxC⟩
    exact hxT.2
  · intro y hyT'
    obtain ⟨x, hxS, rfl⟩ := hT' hyT'
    have hxSC : x ∈ S ∩ C := hSC.symm ▸ ⟨hxS, hyT'⟩
    exact ⟨⟨x, hxS, rfl⟩, ⟨x, hxSC.2, rfl⟩⟩

private lemma shattersSet_image_of_injOn [DecidableEq β] {f : α → β} {𝒞 : Set (Set α)}
    {𝒟 : Set (Set β)} {S : Finset α} (hS : ShattersSet 𝒞 (S : Set α))
    (him : ∀ C ∈ 𝒞, f '' C ∈ 𝒟) (hinj : Set.InjOn f (S : Set α))
    (hmem : ∀ C ∈ 𝒞, ∀ x ∈ S, f x ∈ f '' C → x ∈ C) :
    ShattersSet 𝒟 ((S.image f : Finset β) : Set β) ∧ (S.image f).card = S.card :=
  ⟨by simpa only [Finset.coe_image] using shattersSet_image hS him hmem,
    Finset.card_image_of_injOn hinj⟩

/-- Image-based VC dimension upper bound: if every $C \in \mathcal{C}$ maps to
$f(C) \in \mathcal{D}$ and on every shattered finite set $S$ the map $f$ is injective and
separates $S$ from $C \setminus S$, then $\mathrm{VC}(\mathcal{C}) \le \mathrm{VC}(\mathcal{D})$. -/
theorem vcDim_le_of_image_injOn {f : α → β} {𝒞 : Set (Set α)} {𝒟 : Set (Set β)}
    (him : ∀ C ∈ 𝒞, f '' C ∈ 𝒟)
    (hinj : ∀ S : Finset α, ShattersSet 𝒞 (S : Set α) → Set.InjOn f (S : Set α))
    (hmem : ∀ S : Finset α, ShattersSet 𝒞 (S : Set α) →
      ∀ C ∈ 𝒞, ∀ x ∈ S, f x ∈ f '' C → x ∈ C) :
    vcDim 𝒞 ≤ vcDim 𝒟 := by
  classical
  rw [vcDim_def]
  refine sSup_le ?_
  rintro _ ⟨n, ⟨S, rfl, hS⟩, rfl⟩
  obtain ⟨hS', hcard⟩ :=
    shattersSet_image_of_injOn hS him (hinj S hS) (hmem S hS)
  exact hcard ▸ card_le_vcDim_of_shattersSet hS'

/-- Shattering is invariant under taking the image of both the family and the target set along an
injective map `f : α → β`. -/
theorem shattersSet_image_iff_of_injective {f : α → β} (hf : Function.Injective f)
    (𝒞 : Set (Set α)) (S : Set α) :
    ShattersSet ((Set.image f) '' 𝒞) (f '' S) ↔ ShattersSet 𝒞 S := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine shattersSet_of_preimage_image_injOn h ?_ hf.injOn
    rintro _ ⟨C, hC, rfl⟩
    simpa [hf.preimage_image] using hC
  · exact shattersSet_image h (fun C hC ↦ ⟨C, hC, rfl⟩) fun C _ x _ hx ↦ hf.mem_set_image.mp hx

/-- VC dimension is invariant under taking setwise images along an injective map `f : α → β`. -/
theorem vcDim_image_of_injective {f : α → β} (hf : Function.Injective f)
    (𝒞 : Set (Set α)) :
    vcDim ((Set.image f) '' 𝒞) = vcDim 𝒞 := by
  refine le_antisymm ?_ ?_
  · rw [vcDim_def]
    refine sSup_le ?_
    rintro _ ⟨n, ⟨S, rfl, hS⟩, rfl⟩
    have hpre : ∀ D ∈ (Set.image f) '' 𝒞, f ⁻¹' D ∈ 𝒞 := by
      rintro _ ⟨C, hC, rfl⟩
      simpa [hf.preimage_image] using hC
    have hsub : (S : Set β) ⊆ Set.range f := by
      obtain ⟨D, hD, hSD⟩ := hS Set.Subset.rfl
      obtain ⟨C, _, rfl⟩ := hD
      have hSC : (S : Set β) ⊆ f '' C := Set.inter_eq_left.mp hSD
      exact hSC.trans (Set.image_subset_range f C)
    obtain ⟨T, hTcard, hTshat⟩ := shattersSet_of_preimage_mem hS hpre hsub
    exact hTcard ▸ card_le_vcDim_of_shattersSet hTshat
  · exact vcDim_le_of_image_injOn (fun C hC ↦ ⟨C, hC, rfl⟩) (fun _ _ ↦ hf.injOn)
      fun _ _ C _ x _ hx ↦ hf.mem_set_image.mp hx

/-- VC dimension is invariant under taking setwise images along an equivalence `e : α ≃ β`. -/
@[simp]
theorem vcDim_image_equiv (e : α ≃ β) (𝒞 : Set (Set α)) :
    vcDim ((Set.image e) '' 𝒞) = vcDim 𝒞 :=
  vcDim_image_of_injective e.injective 𝒞

/-- VC dimension is invariant under taking setwise preimages along an equivalence `e : α ≃ β`. -/
@[simp]
theorem vcDim_preimage_equiv (e : α ≃ β) (𝒟 : Set (Set β)) :
    vcDim ((Set.preimage e) '' 𝒟) = vcDim 𝒟 := by
  have him : (Set.preimage e) '' 𝒟 = (Set.image e.symm) '' 𝒟 := by
    ext C
    simp [Equiv.image_symm_eq_preimage]
  rw [him, vcDim_image_equiv]

end Transfer

/-! ### 3. Bridge to Mathlib's `Finset.vcDim` -/

section FinsetBridge

variable {α : Type*}

private lemma shatters_iff_shattersSet [DecidableEq α] {𝒜 : Finset (Finset α)} {S : Finset α} :
    𝒜.Shatters S ↔ ShattersSet (((↑) : Finset α → Set α) '' (𝒜 : Set (Finset α))) (S : Set α) := by
  rw [shattersSet_iff]
  refine ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · let T' : Finset α := let _ := Classical.propDecidable; S.filter fun a ↦ a ∈ T
    have hT'S : T' ⊆ S := by
      let _ := Classical.propDecidable
      exact Finset.filter_subset (fun a ↦ a ∈ T) S
    obtain ⟨A, hA, hSA⟩ := h hT'S
    refine ⟨(A : Set α), ⟨A, Finset.mem_coe.mpr hA, rfl⟩, ?_⟩
    rw [← Finset.coe_inter, hSA]
    ext a
    let _ := Classical.propDecidable
    simp only [Finset.mem_coe, Finset.mem_filter, T']
    exact ⟨fun ha ↦ ha.2, fun ha ↦ ⟨hT ha, ha⟩⟩
  · obtain ⟨C, ⟨A, hA, rfl⟩, hSA⟩ := h (Finset.coe_subset.mpr hT)
    refine ⟨A, Finset.mem_coe.mp hA, Finset.coe_injective ?_⟩
    simpa [Finset.coe_inter] using hSA

/-- Exact coincidence between Mathlib's `Finset.vcDim` and `vcDim` for every
finite set family `𝒜 : Finset (Finset α)`. -/
theorem finsetVCDim_eq_vcDim [DecidableEq α] (𝒜 : Finset (Finset α)) :
    (𝒜.vcDim : ℕ∞) = vcDim (((↑) : Finset α → Set α) '' (𝒜 : Set (Finset α))) := by
  let 𝒞 : Set (Set α) := ((↑) : Finset α → Set α) '' (𝒜 : Set (Finset α))
  refine le_antisymm ?_ ?_
  · rcases 𝒜.shatterer.eq_empty_or_nonempty with hemp | hne
    · have h0 : 𝒜.vcDim = 0 := by rw [Finset.vcDim, hemp, Finset.sup_empty, Nat.bot_eq_zero]
      rw [h0, Nat.cast_zero]
      exact bot_le
    · obtain ⟨S, hS, hsup⟩ := Finset.exists_mem_eq_sup 𝒜.shatterer hne Finset.card
      have hSshat : ShattersSet 𝒞 (S : Set α) :=
        shatters_iff_shattersSet.mp (Finset.mem_shatterer.mp hS)
      rw [Finset.vcDim, hsup]
      exact card_le_vcDim_of_shattersSet hSshat
  · exact vcDim_le_nat_iff.mpr fun S hS ↦ (shatters_iff_shattersSet.mpr hS).card_le_vcDim

end FinsetBridge

end Papers.arxiv_2104_07136
