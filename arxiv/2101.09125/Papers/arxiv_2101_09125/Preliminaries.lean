module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frether Getachew Kebede, Fanja
   Rakotondrajao, "Parity alternating permutations starting with an odd integer",
   arXiv:2101.09125, https://arxiv.org/abs/2101.09125, DOI:
   https://doi.org/10.54550/ECA2021V1S2R16. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.DerangementPolynomial
public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Derangements.Rencontre
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Parity Alternating Permutations, Splitting Isomorphisms, and Derangement Sets

This module formalizes the first half of Section 1 ("Introduction and preliminaries") of
Frether Getachew Kebede and Fanja Rakotondrajao, *Parity alternating permutations starting with an
odd integer* (`arXiv:2101.09125v1`), under standard Lean axioms.

The $1$-based set $[n] = \{1, 2, \dots, n\}$ is modeled canonically on `Fin n`, where `i : Fin n`
represents `i.val + 1`, with odd $1$-based positions embedded via `oddPosEmb n` (`2 * i`) and even
$1$-based positions embedded via `evenPosEmb n` (`2 * i + 1`).

## Main declarations

- **Parity alternating permutations and PAPs**: `IsParityAlternating`, `IsPap`, `isPap_iff_mod_two`,
  `isPap_iff_oneBased_mod_two`, `isParityAlternating_iff_mod_two_eq_or_flip`,
  `isParityAlternating_iff_isPap_of_odd`, `not_exists_isParityAlternating_even_first_of_odd`,
  `parityAltSubgroup` ($\mathcal{P}_n$), `papSubgroup` ($P_n$), `papFinset`, `evenPapFinset`,
  `oddPapFinset`, `papCount` ($p_n$), `evenPapCount` ($p_n^e$), `oddPapCount` ($p_n^o$), and
  `papCount_eq_evenPapCount_add_oddPapCount`.
- **Splitting isomorphism $\phi_n$ and PAD bijection $\Phi_n$**: `oddPosEmb`, `evenPosEmb`,
  `papSplitMulEquiv` ($\phi_n$), `papSplitEquiv`, `val_papSplitMulEquiv_fst_oneBased`,
  `val_papSplitMulEquiv_snd_oneBased`, `sign_papSplitMulEquiv_symm`, `sign_of_isPap`,
  `excedanceCount_papSplitMulEquiv_symm`, `derangementFinset` ($D_n$), `evenDerangementFinset`,
  `oddDerangementFinset`, `evenDerangementCount` ($d_n^e$), `oddDerangementCount` ($d_n^o$),
  `numDerangements_eq_even_add_odd`, `padFinset` ($\mathfrak{D}_n$), `evenPadFinset`,
  `oddPadFinset`, `padCount` ($\mathfrak{d}_n$), `evenPadCount` ($\mathfrak{d}_n^e$), `oddPadCount`
  ($\mathfrak{d}_n^o$), and `padSplitEquiv` ($\Phi_n$).

## Source correspondence

- `main.tex`, Section 1 (lines 72--104, 128--153):
  - Lines 82--88 and ``: `IsParityAlternating`, `IsPap`, `parityAltSubgroup`,
    `papSubgroup`, `papSplitMulEquiv`, `papSplitEquiv`, `papCount_eq_evenPapCount_add_oddPapCount`.
  - Lines 129--152 and ``: `padFinset`, `padSplitEquiv`,
    `excedanceCount_papSplitMulEquiv_symm`, `excedanceCount_padSplitEquiv_symm`,
    `sign_papSplitMulEquiv_symm`, `sign_padSplitEquiv_symm`.

## Formalization Notes

None (see `Papers/arxiv_2101_09125/DerangementBijections.lean` for `` initial value
$d_0 = 0$).
-/

@[expose] public section

namespace Papers.arxiv_2101_09125

/-! ### 1. Parity alternating permutations and PAPs -/

/-- A permutation $\sigma \in \mathfrak{S}_n$ (modeling $[n] = \{1, \dots, n\}$ on `Fin n` via
$i \mapsto i.\mathrm{val} + 1$) is *parity alternating* if consecutive entries in one-line notation
have opposite parities. -/
def IsParityAlternating {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : Fin n) (hi : i.val + 1 < n),
    ((σ i).val + 1) % 2 ≠ ((σ ⟨i.val + 1, hi⟩).val + 1) % 2

theorem isParityAlternating_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsParityAlternating σ =
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        ((σ i).val + 1) % 2 ≠ ((σ ⟨i.val + 1, hi⟩).val + 1) % 2 := rfl

@[grind =] theorem isParityAlternating_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsParityAlternating σ ↔
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        ((σ i).val + 1) % 2 ≠ ((σ ⟨i.val + 1, hi⟩).val + 1) % 2 := Iff.rfl

/-- Zero-based residue characterization of `IsParityAlternating`. -/
theorem isParityAlternating_iff_val_mod_two_ne {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsParityAlternating σ ↔
      ∀ (i : Fin n) (hi : i.val + 1 < n), (σ i).val % 2 ≠ (σ ⟨i.val + 1, hi⟩).val % 2 := by
  rw [isParityAlternating_iff]; exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by omega

private lemma val_mod_two_of_isParityAlternating {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsParityAlternating σ) (h0 : 0 < n) :
    ∀ (k : ℕ) (hk : k < n), (σ ⟨k, hk⟩).val % 2 = ((σ ⟨0, h0⟩).val + k) % 2
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := val_mod_two_of_isParityAlternating hσ h0 k (by omega)
    have hstep : (σ ⟨k, by omega⟩).val % 2 ≠ (σ ⟨k + 1, hk⟩).val % 2 :=
      isParityAlternating_iff_val_mod_two_ne.mp hσ ⟨k, by omega⟩ hk
    omega

/-- A permutation $\sigma \in \mathfrak{S}_n$ is parity alternating iff it either preserves parity
at every index or flips parity at every index. -/
theorem isParityAlternating_iff_mod_two_eq_or_flip {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsParityAlternating σ ↔
      (∀ i : Fin n, (σ i).val % 2 = i.val % 2) ∨
        (∀ i : Fin n, (σ i).val % 2 = (i.val + 1) % 2) := by
  refine ⟨fun hσ ↦ ?_, fun h ↦ isParityAlternating_iff_val_mod_two_ne.mpr fun i hi ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | h0
    · exact Or.inl fun i ↦ i.elim0
    · have hall : ∀ i : Fin n, (σ i).val % 2 = ((σ ⟨0, h0⟩).val + i.val) % 2 := fun i ↦ by
        simpa using val_mod_two_of_isParityAlternating hσ h0 i.val i.isLt
      rcases (by omega : (σ ⟨0, h0⟩).val % 2 = 0 ∨ (σ ⟨0, h0⟩).val % 2 = 1) with he | ho
      · exact Or.inl fun i ↦ by have hi := hall i; omega
      · exact Or.inr fun i ↦ by have hi := hall i; omega
  · rcases h with hsame | hflip
    · have h1 := hsame i
      have h2 : (σ ⟨i.val + 1, hi⟩).val % 2 = (i.val + 1) % 2 := hsame ⟨i.val + 1, hi⟩
      omega
    · have h1 := hflip i
      have h2 : (σ ⟨i.val + 1, hi⟩).val % 2 = (i.val + 1 + 1) % 2 := hflip ⟨i.val + 1, hi⟩
      omega

/-- A permutation $\sigma \in \mathfrak{S}_n$ is a *PAP* (parity alternating permutation starting
with an odd integer) if it is parity alternating and, whenever $n > 0$, $\sigma(1)$ is odd. -/
def IsPap {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  IsParityAlternating σ ∧ ∀ h : 0 < n, Odd ((σ ⟨0, h⟩).val + 1)

theorem isPap_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsPap σ = (IsParityAlternating σ ∧ ∀ h : 0 < n, Odd ((σ ⟨0, h⟩).val + 1)) := rfl

/-- Every PAP is parity alternating. -/
theorem IsPap.isParityAlternating {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : IsPap σ) :
    IsParityAlternating σ := hσ.1

/-- Zero-based residue characterization of PAPs: $(\sigma(i)).\mathrm{val} \bmod 2 =
i.\mathrm{val} \bmod 2$ for every $i \in \mathrm{Fin}\ n$. -/
theorem isPap_iff_mod_two {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsPap σ ↔ ∀ i : Fin n, (σ i).val % 2 = i.val % 2 := by
  rw [isPap_def, isParityAlternating_iff_mod_two_eq_or_flip]
  refine ⟨fun ⟨halt, hfirst⟩ ↦ ?_, fun h ↦ ⟨Or.inl h, fun h0 ↦ ?_⟩⟩
  · rcases halt with hsame | hflip
    · exact hsame
    · rcases Nat.eq_zero_or_pos n with rfl | h0
      · exact fun i ↦ i.elim0
      · have h0odd : ((σ ⟨0, h0⟩).val + 1) % 2 = 1 := Nat.odd_iff.mp (hfirst h0)
        have h0flip : (σ ⟨0, h0⟩).val % 2 = 1 := by simpa using hflip ⟨0, h0⟩
        omega
  · rw [Nat.odd_iff]
    have h0eq : (σ ⟨0, h0⟩).val % 2 = 0 := by simpa using h ⟨0, h0⟩
    omega

/-- One-based residue characterization of PAPs. -/
theorem isPap_iff_oneBased_mod_two {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsPap σ ↔ ∀ i : Fin n, ((σ i).val + 1) % 2 = (i.val + 1) % 2 := by
  rw [isPap_iff_mod_two]; exact forall_congr' fun i ↦ by omega

private lemma not_forall_val_mod_two_flip_of_odd {n : ℕ} (hn : Odd n)
    (σ : Equiv.Perm (Fin n)) (hflip : ∀ i : Fin n, (σ i).val % 2 = (i.val + 1) % 2) : False := by
  have hpoint : ∀ i : Fin n, (σ i).val % 2 + i.val % 2 = 1 := fun i ↦ by have := hflip i; omega
  have hsum1 : ∑ i : Fin n, ((σ i).val % 2 + i.val % 2) = n := by simp [hpoint]
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun x : Fin n ↦ x.val % 2)] at hsum1
  obtain ⟨m, rfl⟩ := hn; omega

/-- For odd $n$, every parity alternating permutation of $\mathrm{Fin}\ n$ is a PAP. -/
theorem isParityAlternating_iff_isPap_of_odd {n : ℕ} (hn : Odd n) {σ : Equiv.Perm (Fin n)} :
    IsParityAlternating σ ↔ IsPap σ := by
  rw [isParityAlternating_iff_mod_two_eq_or_flip, isPap_iff_mod_two]
  exact ⟨fun h ↦ h.resolve_right (not_forall_val_mod_two_flip_of_odd hn σ), Or.inl⟩

/-- For odd $n > 0$, no parity alternating permutation of $[n]$ starts with an even integer. -/
theorem not_exists_isParityAlternating_even_first_of_odd {n : ℕ} (hn : Odd n) (h0 : 0 < n) :
    ¬ ∃ σ : Equiv.Perm (Fin n), IsParityAlternating σ ∧ Even ((σ ⟨0, h0⟩).val + 1) := by
  rintro ⟨σ, halt, heven⟩
  have hodd := Nat.odd_iff.mp (((isParityAlternating_iff_isPap_of_odd hn).mp halt).2 h0)
  have hev := Nat.even_iff.mp heven; omega

/-- Decidability of `IsParityAlternating` on `Equiv.Perm (Fin n)`. -/
@[instance_reducible] def instDecidablePredIsParityAlternating {n : ℕ} :
    DecidablePred (IsParityAlternating (n := n)) := fun σ ↦
  decidable_of_iff
    ((∀ i : Fin n, (σ i).val % 2 = i.val % 2) ∨ (∀ i : Fin n, (σ i).val % 2 = (i.val + 1) % 2))
    isParityAlternating_iff_mod_two_eq_or_flip.symm

/-- Decidability of `IsPap` on `Equiv.Perm (Fin n)`. -/
@[instance_reducible] def instDecidablePredIsPap {n : ℕ} : DecidablePred (IsPap (n := n)) :=
  fun σ ↦ decidable_of_iff (∀ i : Fin n, (σ i).val % 2 = i.val % 2) isPap_iff_mod_two.symm

attribute [instance] instDecidablePredIsParityAlternating instDecidablePredIsPap

theorem isParityAlternating_one (n : ℕ) :
    IsParityAlternating (1 : Equiv.Perm (Fin n)) :=
  isParityAlternating_iff_mod_two_eq_or_flip.mpr (Or.inl fun _ ↦ rfl)

/-- Closure of `IsParityAlternating` under permutation multiplication. -/
theorem IsParityAlternating.mul {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : IsParityAlternating σ) (hτ : IsParityAlternating τ) :
    IsParityAlternating (σ * τ) := by
  rw [isParityAlternating_iff_mod_two_eq_or_flip] at hσ hτ ⊢
  rcases hσ with hσ0 | hσ1 <;> rcases hτ with hτ0 | hτ1
  · exact Or.inl fun i ↦ (hσ0 (τ i)).trans (hτ0 i)
  · exact Or.inr fun i ↦ (hσ0 (τ i)).trans (hτ1 i)
  · refine Or.inr fun i ↦ ?_
    have h1 := hσ1 (τ i); have h2 := hτ0 i
    change (σ (τ i)).val % 2 = (i.val + 1) % 2; omega
  · refine Or.inl fun i ↦ ?_
    have h1 := hσ1 (τ i); have h2 := hτ1 i
    change (σ (τ i)).val % 2 = i.val % 2; omega

/-- Closure of `IsParityAlternating` under group inversion. -/
theorem IsParityAlternating.inv {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : IsParityAlternating σ) :
    IsParityAlternating σ⁻¹ := by
  rw [isParityAlternating_iff_mod_two_eq_or_flip] at hσ ⊢
  rcases hσ with hσ0 | hσ1
  · refine Or.inl fun i ↦ ?_
    have h : (σ (σ⁻¹ i)).val % 2 = (σ⁻¹ i).val % 2 := hσ0 (σ⁻¹ i)
    have happ : σ (σ⁻¹ i) = i := by simp
    rw [happ] at h; exact h.symm
  · refine Or.inr fun i ↦ ?_
    have h : (σ (σ⁻¹ i)).val % 2 = ((σ⁻¹ i).val + 1) % 2 := hσ1 (σ⁻¹ i)
    have happ : σ (σ⁻¹ i) = i := by simp
    rw [happ] at h; omega

@[simp, grind =] theorem isParityAlternating_inv_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsParityAlternating σ⁻¹ ↔ IsParityAlternating σ :=
  ⟨fun h ↦ inv_inv σ ▸ h.inv, IsParityAlternating.inv⟩

@[simp] theorem isPap_one (n : ℕ) : IsPap (1 : Equiv.Perm (Fin n)) :=
  isPap_iff_mod_two.mpr fun _ ↦ rfl

/-- Closure of `IsPap` under permutation multiplication. -/
theorem IsPap.mul {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (hσ : IsPap σ) (hτ : IsPap τ) :
    IsPap (σ * τ) := by
  rw [isPap_iff_mod_two] at hσ hτ ⊢; exact fun i ↦ (hσ (τ i)).trans (hτ i)

/-- Closure of `IsPap` under group inversion. -/
theorem IsPap.inv {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : IsPap σ) : IsPap σ⁻¹ := by
  rw [isPap_iff_mod_two] at hσ ⊢
  intro i; have h := hσ (σ⁻¹ i); simp at h; exact h.symm

@[simp, grind =] theorem isPap_inv_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} : IsPap σ⁻¹ ↔ IsPap σ :=
  ⟨fun h ↦ inv_inv σ ▸ h.inv, IsPap.inv⟩

/-- The subgroup $\mathcal{P}_n \le \mathfrak{S}_n$ of parity alternating permutations. -/
def parityAltSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | IsParityAlternating σ}
  mul_mem' := by intro _ _ hσ hτ; exact hσ.mul hτ
  one_mem' := by exact isParityAlternating_one n
  inv_mem' := by intro _ hσ; exact hσ.inv

theorem parityAltSubgroup_def (n : ℕ) :
    (parityAltSubgroup n : Set (Equiv.Perm (Fin n))) = {σ | IsParityAlternating σ} := rfl

@[simp, grind =] theorem mem_parityAltSubgroup_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ parityAltSubgroup n ↔ IsParityAlternating σ := Iff.rfl

/-- The subgroup $P_n \le \mathfrak{S}_n$ of PAPs. -/
def papSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | IsPap σ}
  mul_mem' := by intro _ _ hσ hτ; exact hσ.mul hτ
  one_mem' := by exact isPap_one n
  inv_mem' := by intro _ hσ; exact hσ.inv

theorem papSubgroup_def (n : ℕ) :
    (papSubgroup n : Set (Equiv.Perm (Fin n))) = {σ | IsPap σ} := rfl

@[simp, grind =] theorem mem_papSubgroup_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ papSubgroup n ↔ IsPap σ := Iff.rfl

/-- $P_n$ is a subgroup of $\mathcal{P}_n$. -/
theorem papSubgroup_le_parityAltSubgroup (n : ℕ) :
    papSubgroup n ≤ parityAltSubgroup n := fun _ hσ ↦ hσ.isParityAlternating

/-- For odd $n$, $\mathcal{P}_n = P_n$. -/
theorem parityAltSubgroup_eq_papSubgroup_of_odd {n : ℕ} (hn : Odd n) :
    parityAltSubgroup n = papSubgroup n := by
  ext σ; exact isParityAlternating_iff_isPap_of_odd hn

/-- The finite set $P_n$ of all PAPs in `Equiv.Perm (Fin n)`. -/
def papFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter IsPap
theorem papFinset_def (n : ℕ) : papFinset n = Finset.univ.filter IsPap := rfl
@[simp, grind =] theorem mem_papFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ papFinset n ↔ IsPap σ := by simp [papFinset_def]

/-- The finite set $P_n^e$ of all even PAPs in `Equiv.Perm (Fin n)`. -/
def evenPapFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (papFinset n).filter fun σ ↦ Equiv.Perm.sign σ = 1
theorem evenPapFinset_def (n : ℕ) :
    evenPapFinset n = (papFinset n).filter fun σ ↦ Equiv.Perm.sign σ = 1 := rfl
@[simp, grind =] theorem mem_evenPapFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ evenPapFinset n ↔ IsPap σ ∧ Equiv.Perm.sign σ = 1 := by simp [evenPapFinset_def]

/-- The finite set $P_n^o$ of all odd PAPs in `Equiv.Perm (Fin n)`. -/
def oddPapFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (papFinset n).filter fun σ ↦ Equiv.Perm.sign σ = -1
theorem oddPapFinset_def (n : ℕ) :
    oddPapFinset n = (papFinset n).filter fun σ ↦ Equiv.Perm.sign σ = -1 := rfl
@[simp, grind =] theorem mem_oddPapFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ oddPapFinset n ↔ IsPap σ ∧ Equiv.Perm.sign σ = -1 := by simp [oddPapFinset_def]

/-- The number $p_n = |P_n|$ of PAPs of length $n$. -/
def papCount (n : ℕ) : ℕ := (papFinset n).card
theorem papCount_def (n : ℕ) : papCount n = (papFinset n).card := rfl

/-- The number $p_n^e = |P_n^e|$ of even PAPs of length $n$. -/
def evenPapCount (n : ℕ) : ℕ := (evenPapFinset n).card
theorem evenPapCount_def (n : ℕ) : evenPapCount n = (evenPapFinset n).card := rfl

/-- The number $p_n^o = |P_n^o|$ of odd PAPs of length $n$. -/
def oddPapCount (n : ℕ) : ℕ := (oddPapFinset n).card
theorem oddPapCount_def (n : ℕ) : oddPapCount n = (oddPapFinset n).card := rfl

/-- Disjointness of $P_n^e$ and $P_n^o$. -/
theorem disjoint_evenPapFinset_oddPapFinset (n : ℕ) :
    Disjoint (evenPapFinset n) (oddPapFinset n) :=
  Finset.disjoint_left.mpr fun _ he ho ↦ absurd
    ((mem_evenPapFinset_iff.mp he).2.symm.trans (mem_oddPapFinset_iff.mp ho).2) (by decide)

/-- Partition $P_n^e \cup P_n^o = P_n$. -/
theorem evenPapFinset_union_oddPapFinset (n : ℕ) :
    evenPapFinset n ∪ oddPapFinset n = papFinset n := by
  ext σ
  simp only [Finset.mem_union, mem_evenPapFinset_iff, mem_oddPapFinset_iff, mem_papFinset_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hσ ↦
    (Int.units_eq_one_or (Equiv.Perm.sign σ)).imp (⟨hσ, ·⟩) (⟨hσ, ·⟩)⟩

/-- Parity partition of PAP counts: $p_n = p_n^e + p_n^o$. -/
theorem papCount_eq_evenPapCount_add_oddPapCount (n : ℕ) :
    papCount n = evenPapCount n + oddPapCount n := by
  rw [papCount_def, ← evenPapFinset_union_oddPapFinset,
    Finset.card_union_of_disjoint (disjoint_evenPapFinset_oddPapFinset n),
    ← evenPapCount_def, ← oddPapCount_def]

@[simp, grind =] theorem papCount_zero : papCount 0 = 1 := by decide
@[simp, grind =] theorem papCount_one : papCount 1 = 1 := by decide
@[simp, grind =] theorem papCount_two : papCount 2 = 1 := by decide
@[simp, grind =] theorem evenPapCount_zero : evenPapCount 0 = 1 := by decide
@[simp, grind =] theorem evenPapCount_one : evenPapCount 1 = 1 := by decide
@[simp, grind =] theorem evenPapCount_two : evenPapCount 2 = 1 := by decide
@[simp, grind =] theorem oddPapCount_zero : oddPapCount 0 = 0 := by decide
@[simp, grind =] theorem oddPapCount_one : oddPapCount 1 = 0 := by decide
@[simp, grind =] theorem oddPapCount_two : oddPapCount 2 = 0 := by decide

/-! ### 2. The splitting isomorphism $\phi_n$, sign factorization, excedances, and PADs $\Phi_n$ -/

/-- Strictly monotone embedding of $\mathrm{Fin}(\lceil n/2 \rceil)$ into `Fin n` via `2 * i`. -/
def oddPosEmb (n : ℕ) : Fin ((n + 1) / 2) ↪ Fin n where
  toFun i := ⟨2 * i.val, by omega⟩
  inj' := by intro i j hij; apply Fin.ext; have := congrArg Fin.val hij; dsimp at this; omega

theorem oddPosEmb_def (n : ℕ) (i : Fin ((n + 1) / 2)) :
    oddPosEmb n i = ⟨2 * i.val, by omega⟩ := rfl

@[simp, grind =] theorem val_oddPosEmb (n : ℕ) (i : Fin ((n + 1) / 2)) :
    (oddPosEmb n i).val = 2 * i.val := rfl

@[simp, grind =] theorem oddPosEmb_lt_iff {n : ℕ} {i j : Fin ((n + 1) / 2)} :
    oddPosEmb n i < oddPosEmb n j ↔ i < j := by simp only [Fin.lt_def, val_oddPosEmb]; omega

/-- Strictly monotone embedding of $\mathrm{Fin}(\lfloor n/2 \rfloor)$ into `Fin n` via
`2 * i + 1`. -/
def evenPosEmb (n : ℕ) : Fin (n / 2) ↪ Fin n where
  toFun i := ⟨2 * i.val + 1, by omega⟩
  inj' := by intro i j hij; apply Fin.ext; have := congrArg Fin.val hij; dsimp at this; omega

theorem evenPosEmb_def (n : ℕ) (i : Fin (n / 2)) :
    evenPosEmb n i = ⟨2 * i.val + 1, by omega⟩ := rfl

@[simp, grind =] theorem val_evenPosEmb (n : ℕ) (i : Fin (n / 2)) :
    (evenPosEmb n i).val = 2 * i.val + 1 := rfl

@[simp, grind =] theorem evenPosEmb_lt_iff {n : ℕ} {i j : Fin (n / 2)} :
    evenPosEmb n i < evenPosEmb n j ↔ i < j := by simp only [Fin.lt_def, val_evenPosEmb]; omega

/-- `oddPosEmb n` and `evenPosEmb n` never collide. -/
theorem oddPosEmb_ne_evenPosEmb {n : ℕ} (i : Fin ((n + 1) / 2)) (j : Fin (n / 2)) :
    oddPosEmb n i ≠ evenPosEmb n j := fun h ↦ by
  have hval := congrArg Fin.val h; simp only [val_oddPosEmb, val_evenPosEmb] at hval; omega

/-- Sum decomposition `Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n`. -/
def posParitySumEquiv (n : ℕ) : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n where
  toFun
    | Sum.inl i => oddPosEmb n i
    | Sum.inr i => evenPosEmb n i
  invFun k :=
    if hk : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩ else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv := by
    rintro (i | i) <;> dsimp only <;> split_ifs with hk
    · congr 1; apply Fin.ext; dsimp only; simp only [val_oddPosEmb]; omega
    · rw [val_oddPosEmb] at hk; omega
    · rw [val_evenPosEmb] at hk; omega
    · congr 1; apply Fin.ext; dsimp only; simp only [val_evenPosEmb]; omega
  right_inv := by
    intro k; dsimp only; split_ifs with hk
    · apply Fin.ext; rw [val_oddPosEmb]; dsimp only; omega
    · apply Fin.ext; rw [val_evenPosEmb]; dsimp only; omega

private lemma val_image_even_of_isPap {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : IsPap σ)
    (i : Fin ((n + 1) / 2)) : (σ (oddPosEmb n i)).val % 2 = 0 := by
  have h := isPap_iff_mod_two.mp hσ (oddPosEmb n i); rw [val_oddPosEmb] at h; omega

private lemma val_image_odd_of_isPap {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : IsPap σ)
    (i : Fin (n / 2)) : (σ (evenPosEmb n i)).val % 2 = 1 := by
  have h := isPap_iff_mod_two.mp hσ (evenPosEmb n i); rw [val_evenPosEmb] at h; omega

private lemma oddPosEmb_div_two_eq {n : ℕ} {k : Fin n} (hk : k.val % 2 = 0) :
    oddPosEmb n ⟨k.val / 2, by omega⟩ = k := by
  apply Fin.ext; rw [val_oddPosEmb]; dsimp only; omega

private lemma evenPosEmb_div_two_eq {n : ℕ} {k : Fin n} (hk : k.val % 2 ≠ 0) :
    evenPosEmb n ⟨k.val / 2, by omega⟩ = k := by
  apply Fin.ext; rw [val_evenPosEmb]; dsimp only; omega

/-- Action of $\sigma \in P_n$ on odd $1$-based entries, viewed in
$\mathfrak{S}_{\lceil n/2 \rceil}$. -/
def papSplitFst (n : ℕ) (σ : papSubgroup n) : Equiv.Perm (Fin ((n + 1) / 2)) where
  toFun i := ⟨(σ.1 (oddPosEmb n i)).val / 2, by have := (σ.1 (oddPosEmb n i)).isLt; omega⟩
  invFun i := ⟨(σ⁻¹.1 (oddPosEmb n i)).val / 2, by have := (σ⁻¹.1 (oddPosEmb n i)).isLt; omega⟩
  left_inv := by
    intro i; have heq := oddPosEmb_div_two_eq (val_image_even_of_isPap σ.2 i)
    apply Fin.ext; change (σ.1⁻¹ (oddPosEmb n ⟨(σ.1 (oddPosEmb n i)).val / 2, _⟩)).val / 2 = i.val
    rw [heq]; simp [val_oddPosEmb]
  right_inv := by
    intro i; have heq := oddPosEmb_div_two_eq (val_image_even_of_isPap σ⁻¹.2 i)
    apply Fin.ext; change (σ.1 (oddPosEmb n ⟨(σ⁻¹.1 (oddPosEmb n i)).val / 2, _⟩)).val / 2 = i.val
    rw [heq]; change (σ.1 (σ.1⁻¹ (oddPosEmb n i))).val / 2 = i.val
    simp [val_oddPosEmb]

/-- Action of $\sigma \in P_n$ on even $1$-based entries, viewed in
$\mathfrak{S}_{\lfloor n/2 \rfloor}$. -/
def papSplitSnd (n : ℕ) (σ : papSubgroup n) : Equiv.Perm (Fin (n / 2)) where
  toFun i := ⟨(σ.1 (evenPosEmb n i)).val / 2, by
    have := (σ.1 (evenPosEmb n i)).isLt; have := val_image_odd_of_isPap σ.2 i; omega⟩
  invFun i := ⟨(σ⁻¹.1 (evenPosEmb n i)).val / 2, by
    have := (σ⁻¹.1 (evenPosEmb n i)).isLt; have := val_image_odd_of_isPap σ⁻¹.2 i; omega⟩
  left_inv := by
    intro i
    have hmod : (σ.1 (evenPosEmb n i)).val % 2 ≠ 0 := by
      have := val_image_odd_of_isPap σ.2 i; omega
    have heq := evenPosEmb_div_two_eq hmod
    apply Fin.ext; change (σ.1⁻¹ (evenPosEmb n ⟨(σ.1 (evenPosEmb n i)).val / 2, _⟩)).val / 2 = i.val
    rw [heq]; simp [val_evenPosEmb]; omega
  right_inv := by
    intro i
    have hmod : (σ⁻¹.1 (evenPosEmb n i)).val % 2 ≠ 0 := by
      have := val_image_odd_of_isPap σ⁻¹.2 i; omega
    have heq := evenPosEmb_div_two_eq hmod
    apply Fin.ext; change (σ.1 (evenPosEmb n ⟨(σ⁻¹.1 (evenPosEmb n i)).val / 2, _⟩)).val / 2 = i.val
    rw [heq]; change (σ.1 (σ.1⁻¹ (evenPosEmb n i))).val / 2 = i.val
    simp [val_evenPosEmb]; omega

/-- Recombination of $(\sigma_1, \sigma_2)$ into a permutation of `Fin n`. -/
def papMergePerm (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2))) :
    Equiv.Perm (Fin n) :=
  (posParitySumEquiv n).permCongr (Equiv.Perm.sumCongr σ₁ σ₂)

private lemma val_papMergePerm_apply (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2))) (k : Fin n) :
    (papMergePerm n σ₁ σ₂ k).val =
      if hk : k.val % 2 = 0 then 2 * (σ₁ ⟨k.val / 2, by omega⟩).val
      else 2 * (σ₂ ⟨k.val / 2, by omega⟩).val + 1 := by
  dsimp [papMergePerm, posParitySumEquiv]; split_ifs with hk <;> rfl

private lemma papMergePerm_apply_oddPosEmb (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2)))
    (i : Fin ((n + 1) / 2)) :
    papMergePerm n σ₁ σ₂ (oddPosEmb n i) = oddPosEmb n (σ₁ i) := by
  change (posParitySumEquiv n)
    (Equiv.Perm.sumCongr σ₁ σ₂ ((posParitySumEquiv n).symm (posParitySumEquiv n (Sum.inl i)))) = _
  rw [Equiv.symm_apply_apply]; rfl

private lemma papMergePerm_apply_evenPosEmb (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2))) (i : Fin (n / 2)) :
    papMergePerm n σ₁ σ₂ (evenPosEmb n i) = evenPosEmb n (σ₂ i) := by
  change (posParitySumEquiv n)
    (Equiv.Perm.sumCongr σ₁ σ₂ ((posParitySumEquiv n).symm (posParitySumEquiv n (Sum.inr i)))) = _
  rw [Equiv.symm_apply_apply]; rfl

private lemma isPap_papMergePerm (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2))) :
    IsPap (papMergePerm n σ₁ σ₂) := by
  rw [isPap_iff_mod_two]; intro k; rw [val_papMergePerm_apply]; split_ifs with hk <;> omega

/-- The multiplicative group isomorphism
$\phi_n : P_n \simeq^* \mathfrak{S}_{\lceil n/2 \rceil} \times \mathfrak{S}_{\lfloor n/2 \rfloor}$
splitting each PAP into its actions on odd and even $1$-based entries. -/
def papSplitMulEquiv (n : ℕ) :
    papSubgroup n ≃* Equiv.Perm (Fin ((n + 1) / 2)) × Equiv.Perm (Fin (n / 2)) where
  toFun σ := (papSplitFst n σ, papSplitSnd n σ)
  invFun p := ⟨papMergePerm n p.1 p.2, by exact isPap_papMergePerm n p.1 p.2⟩
  left_inv := by
    intro σ; ext k
    change (papMergePerm n (papSplitFst n σ) (papSplitSnd n σ) k).val = (σ.1 k).val
    rw [val_papMergePerm_apply]; have hσ := isPap_iff_mod_two.mp σ.2 k
    split_ifs with hk
    · dsimp [papSplitFst]; rw [oddPosEmb_div_two_eq hk]; omega
    · dsimp [papSplitSnd]; rw [evenPosEmb_div_two_eq hk]; omega
  right_inv := by
    rintro ⟨σ₁, σ₂⟩; ext i
    · dsimp [papSplitFst]; rw [papMergePerm_apply_oddPosEmb, val_oddPosEmb]; omega
    · dsimp [papSplitSnd]; rw [papMergePerm_apply_evenPosEmb, val_evenPosEmb]; omega
  map_mul' := by
    intro σ τ; ext i
    · dsimp [papSplitFst]; rw [oddPosEmb_div_two_eq (val_image_even_of_isPap τ.2 i)]; rfl
    · dsimp [papSplitSnd]
      have hmod : (τ.1 (evenPosEmb n i)).val % 2 ≠ 0 := by
        have := val_image_odd_of_isPap τ.2 i; omega
      rw [evenPosEmb_div_two_eq hmod]; rfl

@[simp, grind =] theorem val_papSplitMulEquiv_fst (n : ℕ) (σ : papSubgroup n)
    (i : Fin ((n + 1) / 2)) :
    ((papSplitMulEquiv n σ).1 i).val = (σ.1 ⟨2 * i.val, by omega⟩).val / 2 := rfl

/-- Zero-based doubling identity `2 * ((papSplitMulEquiv n σ).1 i).val = (σ.1 ⟨2 * i, _⟩).val`. -/
theorem two_mul_val_papSplitMulEquiv_fst (n : ℕ) (σ : papSubgroup n) (i : Fin ((n + 1) / 2)) :
    2 * ((papSplitMulEquiv n σ).1 i).val = (σ.1 ⟨2 * i.val, by omega⟩).val := by
  rw [val_papSplitMulEquiv_fst]
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (val_image_even_of_isPap σ.2 i))

/-- Exact $1$-based entry formula $\sigma_1(i) = (\sigma(2i - 1) + 1) / 2$ for the first component
of $\phi_n(\sigma)$. -/
theorem val_papSplitMulEquiv_fst_oneBased (n : ℕ) (σ : papSubgroup n) (i : Fin ((n + 1) / 2)) :
    ((papSplitMulEquiv n σ).1 i).val + 1 = (((σ.1 ⟨2 * i.val, by omega⟩).val + 1) + 1) / 2 := by
  have := two_mul_val_papSplitMulEquiv_fst n σ i; omega

@[simp, grind =] theorem val_papSplitMulEquiv_snd (n : ℕ) (σ : papSubgroup n) (i : Fin (n / 2)) :
    ((papSplitMulEquiv n σ).2 i).val = (σ.1 ⟨2 * i.val + 1, by omega⟩).val / 2 := rfl

/-- Zero-based doubling identity
`2 * ((papSplitMulEquiv n σ).2 i).val + 1 = (σ.1 ⟨2 * i + 1, _⟩).val`. -/
theorem two_mul_val_papSplitMulEquiv_snd_add_one (n : ℕ) (σ : papSubgroup n) (i : Fin (n / 2)) :
    2 * ((papSplitMulEquiv n σ).2 i).val + 1 = (σ.1 ⟨2 * i.val + 1, by omega⟩).val := by
  have := val_image_odd_of_isPap σ.2 i; rw [val_papSplitMulEquiv_snd]
  change 2 * ((σ.1 (evenPosEmb n i)).val / 2) + 1 = (σ.1 (evenPosEmb n i)).val; omega

/-- Exact $1$-based entry formula $\sigma_2(i) = \sigma(2i) / 2$ for the second component of
$\phi_n(\sigma)$. -/
theorem val_papSplitMulEquiv_snd_oneBased (n : ℕ) (σ : papSubgroup n) (i : Fin (n / 2)) :
    ((papSplitMulEquiv n σ).2 i).val + 1 = ((σ.1 ⟨2 * i.val + 1, by omega⟩).val + 1) / 2 := by
  have := two_mul_val_papSplitMulEquiv_snd_add_one n σ i; omega

@[simp, grind =] theorem papSplitMulEquiv_symm_apply_oddPosEmb (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2)))
    (i : Fin ((n + 1) / 2)) :
    ((papSplitMulEquiv n).symm (σ₁, σ₂)).1 (oddPosEmb n i) = oddPosEmb n (σ₁ i) :=
  papMergePerm_apply_oddPosEmb n σ₁ σ₂ i

@[simp, grind =] theorem papSplitMulEquiv_symm_apply_evenPosEmb (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2))) (i : Fin (n / 2)) :
    ((papSplitMulEquiv n).symm (σ₁, σ₂)).1 (evenPosEmb n i) = evenPosEmb n (σ₂ i) :=
  papMergePerm_apply_evenPosEmb n σ₁ σ₂ i

/-- Piecewise index formula for `(papSplitMulEquiv n).symm (σ₁, σ₂)`. -/
theorem val_papSplitMulEquiv_symm_apply (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2))) (k : Fin n) :
    (((papSplitMulEquiv n).symm (σ₁, σ₂)).1 k).val =
      if hk : k.val % 2 = 0 then 2 * (σ₁ ⟨k.val / 2, by omega⟩).val
      else 2 * (σ₂ ⟨k.val / 2, by omega⟩).val + 1 :=
  val_papMergePerm_apply n σ₁ σ₂ k

/-- Bijection $\phi_n : P_n \simeq \mathfrak{S}_{\lceil n/2 \rceil} \times
\mathfrak{S}_{\lfloor n/2 \rfloor}$ on `papFinset n`. -/
def papSplitEquiv (n : ℕ) :
    papFinset n ≃ Equiv.Perm (Fin ((n + 1) / 2)) × Equiv.Perm (Fin (n / 2)) :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_papFinset_iff.trans mem_papSubgroup_iff.symm).trans
    (papSplitMulEquiv n).toEquiv

@[simp, grind =] theorem papSplitEquiv_apply (n : ℕ) (σ : papFinset n) :
    papSplitEquiv n σ = papSplitMulEquiv n ⟨σ.1, mem_papFinset_iff.mp σ.2⟩ := rfl

@[simp, grind =] theorem coe_papSplitEquiv_symm_apply (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2))) :
    (((papSplitEquiv n).symm (σ₁, σ₂) : papFinset n) : Equiv.Perm (Fin n)) =
      ((papSplitMulEquiv n).symm (σ₁, σ₂)).1 := rfl

/-- Sign multiplicativity under $\phi_n^{-1}$. -/
@[simp, grind =] theorem sign_papSplitMulEquiv_symm (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2))) :
    Equiv.Perm.sign ((papSplitMulEquiv n).symm (σ₁, σ₂)).1 =
      Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
  change Equiv.Perm.sign ((posParitySumEquiv n).permCongr (Equiv.Perm.sumCongr σ₁ σ₂)) = _
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

/-- Sign factorization for elements of `papSubgroup n`. -/
theorem sign_of_mem_papSubgroup {n : ℕ} (σ : papSubgroup n) :
    Equiv.Perm.sign σ.1 =
      Equiv.Perm.sign (papSplitMulEquiv n σ).1 * Equiv.Perm.sign (papSplitMulEquiv n σ).2 := by
  conv_lhs => rw [← (papSplitMulEquiv n).symm_apply_apply σ]
  exact sign_papSplitMulEquiv_symm n (papSplitMulEquiv n σ).1 (papSplitMulEquiv n σ).2

/-- Sign factorization for any PAP $\sigma \in \mathfrak{S}_n$ under $\phi_n$. -/
theorem sign_of_isPap {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : IsPap σ) :
    Equiv.Perm.sign σ =
      Equiv.Perm.sign (papSplitMulEquiv n ⟨σ, hσ⟩).1 *
        Equiv.Perm.sign (papSplitMulEquiv n ⟨σ, hσ⟩).2 :=
  sign_of_mem_papSubgroup ⟨σ, hσ⟩

/-- Decomposition of the strict excedance finset of $\phi_n^{-1}(\sigma_1, \sigma_2)$. -/
theorem excedanceSet_papSplitMulEquiv_symm (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2))) :
    (((papSplitMulEquiv n).symm (σ₁, σ₂)).1).excedanceSet =
      σ₁.excedanceSet.map (oddPosEmb n) ∪ σ₂.excedanceSet.map (evenPosEmb n) := by
  ext k
  rw [Equiv.Perm.mem_excedanceSet_iff, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  by_cases hk : k.val % 2 = 0
  · rw [← oddPosEmb_div_two_eq hk, papSplitMulEquiv_symm_apply_oddPosEmb, oddPosEmb_lt_iff]
    refine ⟨fun hi ↦ Or.inl ⟨_, (Equiv.Perm.mem_excedanceSet_iff _ _).mpr hi, rfl⟩, ?_⟩
    rintro (⟨j, hj, hj_eq⟩ | ⟨j, _, hj_eq⟩)
    · cases (oddPosEmb n).injective hj_eq; exact (Equiv.Perm.mem_excedanceSet_iff _ _).mp hj
    · exact absurd hj_eq.symm (oddPosEmb_ne_evenPosEmb _ j)
  · rw [← evenPosEmb_div_two_eq hk, papSplitMulEquiv_symm_apply_evenPosEmb, evenPosEmb_lt_iff]
    refine ⟨fun hj ↦ Or.inr ⟨_, (Equiv.Perm.mem_excedanceSet_iff _ _).mpr hj, rfl⟩, ?_⟩
    rintro (⟨i, _, hi_eq⟩ | ⟨j', hj', hj_eq⟩)
    · exact absurd hi_eq (oddPosEmb_ne_evenPosEmb i _)
    · cases (evenPosEmb n).injective hj_eq; exact (Equiv.Perm.mem_excedanceSet_iff _ _).mp hj'

/-- Excedance additivity under $\phi_n^{-1}$. -/
@[simp, grind =] theorem excedanceCount_papSplitMulEquiv_symm (n : ℕ)
    (σ₁ : Equiv.Perm (Fin ((n + 1) / 2))) (σ₂ : Equiv.Perm (Fin (n / 2))) :
    (((papSplitMulEquiv n).symm (σ₁, σ₂)).1).excedanceCount =
      σ₁.excedanceCount + σ₂.excedanceCount := by
  have hdisj : Disjoint (σ₁.excedanceSet.map (oddPosEmb n)) (σ₂.excedanceSet.map (evenPosEmb n)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨j, _, hj⟩
      exact oddPosEmb_ne_evenPosEmb i j hj.symm
  rw [Equiv.Perm.excedanceCount_def, excedanceSet_papSplitMulEquiv_symm,
    Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    ← Equiv.Perm.excedanceCount_def, ← Equiv.Perm.excedanceCount_def]

/-- Excedance additivity for any element $\sigma \in P_n$. -/
theorem excedanceCount_of_mem_papSubgroup {n : ℕ} (σ : papSubgroup n) :
    σ.1.excedanceCount =
      (papSplitMulEquiv n σ).1.excedanceCount + (papSplitMulEquiv n σ).2.excedanceCount := by
  conv_lhs => rw [← (papSplitMulEquiv n).symm_apply_apply σ]
  exact excedanceCount_papSplitMulEquiv_symm n (papSplitMulEquiv n σ).1 (papSplitMulEquiv n σ).2

/-- Excedance additivity for any PAP $\sigma \in \mathfrak{S}_n$. -/
theorem excedanceCount_of_isPap {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : IsPap σ) :
    σ.excedanceCount =
      (papSplitMulEquiv n ⟨σ, hσ⟩).1.excedanceCount +
        (papSplitMulEquiv n ⟨σ, hσ⟩).2.excedanceCount :=
  excedanceCount_of_mem_papSubgroup ⟨σ, hσ⟩

/-- The finite set $D_n$ of all derangements of `Fin n`. -/
def derangementFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) := (derangements (Fin n)).toFinset
theorem derangementFinset_def (n : ℕ) : derangementFinset n = (derangements (Fin n)).toFinset := rfl
@[simp, grind =] theorem mem_derangementFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ derangementFinset n ↔ σ ∈ derangements (Fin n) := Set.mem_toFinset
@[simp, grind =] theorem card_derangementFinset (n : ℕ) :
    (derangementFinset n).card = numDerangements n :=
  Equiv.Perm.card_toFinset_derangements_fin n

/-- The finite set $D_n^e$ of all even derangements of `Fin n`. -/
def evenDerangementFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (derangementFinset n).filter fun σ ↦ Equiv.Perm.sign σ = 1
theorem evenDerangementFinset_def (n : ℕ) :
    evenDerangementFinset n = (derangementFinset n).filter fun σ ↦ Equiv.Perm.sign σ = 1 := rfl
@[simp, grind =] theorem mem_evenDerangementFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ evenDerangementFinset n ↔ σ ∈ derangements (Fin n) ∧ Equiv.Perm.sign σ = 1 := by
  simp [evenDerangementFinset_def]

/-- The finite set $D_n^o$ of all odd derangements of `Fin n`. -/
def oddDerangementFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (derangementFinset n).filter fun σ ↦ Equiv.Perm.sign σ = -1
theorem oddDerangementFinset_def (n : ℕ) :
    oddDerangementFinset n = (derangementFinset n).filter fun σ ↦ Equiv.Perm.sign σ = -1 := rfl
@[simp, grind =] theorem mem_oddDerangementFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ oddDerangementFinset n ↔ σ ∈ derangements (Fin n) ∧ Equiv.Perm.sign σ = -1 := by
  simp [oddDerangementFinset_def]

/-- Disjointness of $D_n^e$ and $D_n^o$. -/
theorem disjoint_evenDerangementFinset_oddDerangementFinset (n : ℕ) :
    Disjoint (evenDerangementFinset n) (oddDerangementFinset n) :=
  Finset.disjoint_left.mpr fun _ he ho ↦ absurd
    ((mem_evenDerangementFinset_iff.mp he).2.symm.trans (mem_oddDerangementFinset_iff.mp ho).2)
    (by decide)

/-- Partition $D_n^e \cup D_n^o = D_n$. -/
theorem evenDerangementFinset_union_oddDerangementFinset (n : ℕ) :
    evenDerangementFinset n ∪ oddDerangementFinset n = derangementFinset n := by
  ext σ
  simp only [Finset.mem_union, mem_evenDerangementFinset_iff, mem_oddDerangementFinset_iff,
    mem_derangementFinset_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hσ ↦
    (Int.units_eq_one_or (Equiv.Perm.sign σ)).imp (⟨hσ, ·⟩) (⟨hσ, ·⟩)⟩

/-- The number $d_n^e = |D_n^e|$ of even derangements of `Fin n`. -/
def evenDerangementCount (n : ℕ) : ℕ := (evenDerangementFinset n).card
theorem evenDerangementCount_def (n : ℕ) :
    evenDerangementCount n = (evenDerangementFinset n).card := rfl

/-- The number $d_n^o = |D_n^o|$ of odd derangements of `Fin n`. -/
def oddDerangementCount (n : ℕ) : ℕ := (oddDerangementFinset n).card
theorem oddDerangementCount_def (n : ℕ) :
    oddDerangementCount n = (oddDerangementFinset n).card := rfl

/-- Parity partition of derangements: $d_n = d_n^e + d_n^o$. -/
theorem numDerangements_eq_even_add_odd (n : ℕ) :
    numDerangements n = evenDerangementCount n + oddDerangementCount n := by
  rw [← card_derangementFinset, ← evenDerangementFinset_union_oddDerangementFinset,
    Finset.card_union_of_disjoint (disjoint_evenDerangementFinset_oddDerangementFinset n),
    ← evenDerangementCount_def, ← oddDerangementCount_def]

/-- Under $\phi_n^{-1}$, fixed-point-freeness factors componentwise. -/
@[simp, grind =] theorem mem_derangements_papSplitMulEquiv_symm_iff {n : ℕ}
    {σ₁ : Equiv.Perm (Fin ((n + 1) / 2))} {σ₂ : Equiv.Perm (Fin (n / 2))} :
    ((papSplitMulEquiv n).symm (σ₁, σ₂)).1 ∈ derangements (Fin n) ↔
      σ₁ ∈ derangements (Fin ((n + 1) / 2)) ∧ σ₂ ∈ derangements (Fin (n / 2)) := by
  simp only [Equiv.Perm.mem_derangements]
  refine ⟨fun h ↦ ⟨fun i hi ↦ h (oddPosEmb n i) (by simp [hi]),
      fun j hj ↦ h (evenPosEmb n j) (by simp [hj])⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  by_cases hk : k.val % 2 = 0
  · rw [← oddPosEmb_div_two_eq hk, papSplitMulEquiv_symm_apply_oddPosEmb]
    exact fun heq ↦ h₁ _ ((oddPosEmb n).injective heq)
  · rw [← evenPosEmb_div_two_eq hk, papSplitMulEquiv_symm_apply_evenPosEmb]
    exact fun heq ↦ h₂ _ ((evenPosEmb n).injective heq)

/-- Forward derangement factorization for any $\sigma \in P_n$. -/
theorem mem_derangements_papSplitMulEquiv_iff {n : ℕ} (σ : papSubgroup n) :
    σ.1 ∈ derangements (Fin n) ↔
      (papSplitMulEquiv n σ).1 ∈ derangements (Fin ((n + 1) / 2)) ∧
        (papSplitMulEquiv n σ).2 ∈ derangements (Fin (n / 2)) := by
  conv_lhs => rw [← (papSplitMulEquiv n).symm_apply_apply σ]
  exact mem_derangements_papSplitMulEquiv_symm_iff

/-- The finite set $\mathfrak{D}_n = P_n \cap D_n$ of Parity Alternating Derangements (PADs). -/
def padFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) := papFinset n ∩ derangementFinset n
theorem padFinset_def (n : ℕ) : padFinset n = papFinset n ∩ derangementFinset n := rfl
@[simp, grind =] theorem mem_padFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ padFinset n ↔ IsPap σ ∧ σ ∈ derangements (Fin n) := by simp [padFinset_def]
@[grind =] theorem inv_mem_padFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ⁻¹ ∈ padFinset n ↔ σ ∈ padFinset n := by simp

/-- The finite set $\mathfrak{D}_n^e$ of even PADs of length $n$. -/
def evenPadFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (padFinset n).filter fun σ ↦ Equiv.Perm.sign σ = 1
theorem evenPadFinset_def (n : ℕ) :
    evenPadFinset n = (padFinset n).filter fun σ ↦ Equiv.Perm.sign σ = 1 := rfl
@[simp, grind =] theorem mem_evenPadFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ evenPadFinset n ↔ (IsPap σ ∧ σ ∈ derangements (Fin n)) ∧ Equiv.Perm.sign σ = 1 := by
  simp [evenPadFinset_def]
@[grind =] theorem inv_mem_evenPadFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ⁻¹ ∈ evenPadFinset n ↔ σ ∈ evenPadFinset n := by simp

/-- The finite set $\mathfrak{D}_n^o$ of odd PADs of length $n$. -/
def oddPadFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (padFinset n).filter fun σ ↦ Equiv.Perm.sign σ = -1
theorem oddPadFinset_def (n : ℕ) :
    oddPadFinset n = (padFinset n).filter fun σ ↦ Equiv.Perm.sign σ = -1 := rfl
@[simp, grind =] theorem mem_oddPadFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ oddPadFinset n ↔ (IsPap σ ∧ σ ∈ derangements (Fin n)) ∧ Equiv.Perm.sign σ = -1 := by
  simp [oddPadFinset_def]
@[grind =] theorem inv_mem_oddPadFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ⁻¹ ∈ oddPadFinset n ↔ σ ∈ oddPadFinset n := by simp

/-- Disjointness of $\mathfrak{D}_n^e$ and $\mathfrak{D}_n^o$. -/
theorem disjoint_evenPadFinset_oddPadFinset (n : ℕ) :
    Disjoint (evenPadFinset n) (oddPadFinset n) :=
  Finset.disjoint_left.mpr fun _ he ho ↦ absurd
    ((mem_evenPadFinset_iff.mp he).2.symm.trans (mem_oddPadFinset_iff.mp ho).2) (by decide)

/-- Partition $\mathfrak{D}_n^e \cup \mathfrak{D}_n^o = \mathfrak{D}_n$. -/
theorem evenPadFinset_union_oddPadFinset (n : ℕ) :
    evenPadFinset n ∪ oddPadFinset n = padFinset n := by
  ext σ
  simp only [Finset.mem_union, mem_evenPadFinset_iff, mem_oddPadFinset_iff, mem_padFinset_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hσ ↦
    (Int.units_eq_one_or (Equiv.Perm.sign σ)).imp (⟨hσ, ·⟩) (⟨hσ, ·⟩)⟩

/-- The number $\mathfrak{d}_n = |\mathfrak{D}_n|$ of PADs of length $n$. -/
def padCount (n : ℕ) : ℕ := (padFinset n).card
theorem padCount_def (n : ℕ) : padCount n = (padFinset n).card := rfl

/-- The number $\mathfrak{d}_n^e = |\mathfrak{D}_n^e|$ of even PADs of length $n$. -/
def evenPadCount (n : ℕ) : ℕ := (evenPadFinset n).card
theorem evenPadCount_def (n : ℕ) : evenPadCount n = (evenPadFinset n).card := rfl

/-- The number $\mathfrak{d}_n^o = |\mathfrak{D}_n^o|$ of odd PADs of length $n$. -/
def oddPadCount (n : ℕ) : ℕ := (oddPadFinset n).card
theorem oddPadCount_def (n : ℕ) : oddPadCount n = (oddPadFinset n).card := rfl

/-- Parity partition of PAD counts: $\mathfrak{d}_n = \mathfrak{d}_n^e + \mathfrak{d}_n^o$. -/
theorem padCount_eq_evenPadCount_add_oddPadCount (n : ℕ) :
    padCount n = evenPadCount n + oddPadCount n := by
  rw [padCount_def, ← evenPadFinset_union_oddPadFinset,
    Finset.card_union_of_disjoint (disjoint_evenPadFinset_oddPadFinset n),
    ← evenPadCount_def, ← oddPadCount_def]

/-- The restricted splitting bijection
$\Phi_n : \mathfrak{D}_n \simeq D_{\lceil n/2 \rceil} \times D_{\lfloor n/2 \rfloor}$. -/
def padSplitEquiv (n : ℕ) :
    padFinset n ≃ derangementFinset ((n + 1) / 2) × derangementFinset (n / 2) where
  toFun δ :=
    (⟨(papSplitMulEquiv n ⟨δ.1, (mem_padFinset_iff.mp δ.2).1⟩).1, by
        exact mem_derangementFinset_iff.mpr
          ((mem_derangements_papSplitMulEquiv_iff ⟨δ.1, (mem_padFinset_iff.mp δ.2).1⟩).mp
            (mem_padFinset_iff.mp δ.2).2).1⟩,
      ⟨(papSplitMulEquiv n ⟨δ.1, (mem_padFinset_iff.mp δ.2).1⟩).2, by
        exact mem_derangementFinset_iff.mpr
          ((mem_derangements_papSplitMulEquiv_iff ⟨δ.1, (mem_padFinset_iff.mp δ.2).1⟩).mp
            (mem_padFinset_iff.mp δ.2).2).2⟩)
  invFun p :=
    ⟨((papSplitMulEquiv n).symm (p.1.1, p.2.1)).1, by
      exact mem_padFinset_iff.mpr ⟨((papSplitMulEquiv n).symm (p.1.1, p.2.1)).2,
        mem_derangements_papSplitMulEquiv_symm_iff.mpr
          ⟨mem_derangementFinset_iff.mp p.1.2, mem_derangementFinset_iff.mp p.2.2⟩⟩⟩
  left_inv := by
    intro δ; apply Subtype.ext; dsimp only
    exact congrArg Subtype.val
      ((papSplitMulEquiv n).symm_apply_apply ⟨δ.1, (mem_padFinset_iff.mp δ.2).1⟩)
  right_inv := by
    rintro ⟨δ₁, δ₂⟩; dsimp only
    have h := (papSplitMulEquiv n).apply_symm_apply (δ₁.1, δ₂.1)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

@[simp, grind =] theorem coe_fst_padSplitEquiv_apply (n : ℕ) (δ : padFinset n) :
    ((padSplitEquiv n δ).1 : Equiv.Perm (Fin ((n + 1) / 2))) =
      (papSplitMulEquiv n ⟨δ.1, (mem_padFinset_iff.mp δ.2).1⟩).1 := rfl

@[simp, grind =] theorem coe_snd_padSplitEquiv_apply (n : ℕ) (δ : padFinset n) :
    ((padSplitEquiv n δ).2 : Equiv.Perm (Fin (n / 2))) =
      (papSplitMulEquiv n ⟨δ.1, (mem_padFinset_iff.mp δ.2).1⟩).2 := rfl

@[simp, grind =] theorem coe_padSplitEquiv_symm_apply (n : ℕ)
    (δ₁ : derangementFinset ((n + 1) / 2)) (δ₂ : derangementFinset (n / 2)) :
    (((padSplitEquiv n).symm (δ₁, δ₂) : padFinset n) : Equiv.Perm (Fin n)) =
      ((papSplitMulEquiv n).symm (δ₁.1, δ₂.1)).1 := rfl

/-- Sign multiplicativity under $\Phi_n^{-1}$. -/
@[grind =] theorem sign_padSplitEquiv_symm (n : ℕ)
    (δ₁ : derangementFinset ((n + 1) / 2)) (δ₂ : derangementFinset (n / 2)) :
    Equiv.Perm.sign (((padSplitEquiv n).symm (δ₁, δ₂) : padFinset n) : Equiv.Perm (Fin n)) =
      Equiv.Perm.sign δ₁.1 * Equiv.Perm.sign δ₂.1 :=
  sign_papSplitMulEquiv_symm n δ₁.1 δ₂.1

/-- Excedance additivity under $\Phi_n^{-1}$. -/
@[grind =] theorem excedanceCount_padSplitEquiv_symm (n : ℕ)
    (δ₁ : derangementFinset ((n + 1) / 2)) (δ₂ : derangementFinset (n / 2)) :
    (((padSplitEquiv n).symm (δ₁, δ₂) : padFinset n) : Equiv.Perm (Fin n)).excedanceCount =
      δ₁.1.excedanceCount + δ₂.1.excedanceCount :=
  excedanceCount_papSplitMulEquiv_symm n δ₁.1 δ₂.1

@[simp, grind =] theorem padCount_zero : padCount 0 = 1 := by decide
@[simp, grind =] theorem padCount_one : padCount 1 = 0 := by decide
@[simp, grind =] theorem padCount_two : padCount 2 = 0 := by decide
@[simp, grind =] theorem padCount_three : padCount 3 = 0 := by decide
@[simp, grind =] theorem evenPadCount_zero : evenPadCount 0 = 1 := by decide
@[simp, grind =] theorem evenPadCount_one : evenPadCount 1 = 0 := by decide
@[simp, grind =] theorem evenPadCount_two : evenPadCount 2 = 0 := by decide
@[simp, grind =] theorem evenPadCount_three : evenPadCount 3 = 0 := by decide
@[simp, grind =] theorem oddPadCount_zero : oddPadCount 0 = 0 := by decide
@[simp, grind =] theorem oddPadCount_one : oddPadCount 1 = 0 := by decide
@[simp, grind =] theorem oddPadCount_two : oddPadCount 2 = 0 := by decide
@[simp, grind =] theorem oddPadCount_three : oddPadCount 3 = 0 := by decide

end Papers.arxiv_2101_09125
