module

/- Source paper attribution (adapted work):
   Title: Dynamical IP*-sets in weak rings
   Authors: Pintu Debnath, Sayan Goswami
   Source: arXiv:2110.08052v1 (2021-10-14 LaTeX source), https://arxiv.org/abs/2110.08052v1
   Copyright: Copyright © 2021 Pintu Debnath and Sayan Goswami (retained under CC BY 4.0)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: Adapted from the source preprint as an AI-generated Lean 4 formalization.
   Non-endorsement: No endorsement by the original authors or arXiv is implied. -/

public import Papers.arxiv_2110_08052.SemigroupIP

/-!
# Weak Rings, Zigzag Configurations, and Finite-Step Decompositions

Formalization of weak rings, zigzag finite-product, finite-sum, and all-product configurations,
the open zigzag sum-product question over additive IP*-sets in `ℕ+`, small-parameter expansions,
and finiteness and one-step decomposition APIs:

1. **Weak rings**: `Papers.arxiv_2110_08052.IsLeftWeakRing`,
   `Papers.arxiv_2110_08052.IsRightWeakRing`, and `Papers.arxiv_2110_08052.IsWeakRing` over
   `[AddSemigroup S] [Semigroup S]`, bridging to `LeftDistribClass` and `RightDistribClass`
   without `[Distrib S]`.
2. **Zigzag finite products/sums and Question 1.4**: `Papers.arxiv_2110_08052.zfpSet`,
   `Papers.arxiv_2110_08052.zfsSet`, `Papers.arxiv_2110_08052.zfpFinSet`,
   `Papers.arxiv_2110_08052.zfsFinSet`, `Papers.arxiv_2110_08052.mem_zfsSet_iff_subtype`, and
   `Papers.arxiv_2110_08052.ZigzagSumProdQuestion`.
3. **Zigzag all-products and step APIs**: `Papers.arxiv_2110_08052.zapSet`,
   `Papers.arxiv_2110_08052.zapFinSet`, containments, zero/one boundaries, monotonicity, `iUnion`
   exhaustion, finiteness, prefix congruence, `Papers.arxiv_2110_08052.zfsFinSet_succ_decomp`, and
   `Papers.arxiv_2110_08052.zapFinSet_succ_decomp`.
4. **Small expansions**: `Papers.arxiv_2110_08052.apFinSet_three_eq` and
   `Papers.arxiv_2110_08052.zapFinSet_two_two_eq`.

## Main declarations

- `Papers.arxiv_2110_08052.IsLeftWeakRing`, `Papers.arxiv_2110_08052.IsRightWeakRing`,
  `Papers.arxiv_2110_08052.IsWeakRing`,
  `Papers.arxiv_2110_08052.isLeftWeakRing_iff_leftDistribClass`,
  `Papers.arxiv_2110_08052.isRightWeakRing_iff_rightDistribClass`,
  `Papers.arxiv_2110_08052.isWeakRing_iff_distribClass`, `Papers.arxiv_2110_08052.isWeakRing_pnat`.
- `Papers.arxiv_2110_08052.zfpSet`, `Papers.arxiv_2110_08052.zfsSet`,
  `Papers.arxiv_2110_08052.zfpFinSet`, `Papers.arxiv_2110_08052.zfsFinSet`,
  `Papers.arxiv_2110_08052.mem_zfpSet_iff_subtype`,
  `Papers.arxiv_2110_08052.mem_zfsSet_iff_subtype`,
  `Papers.arxiv_2110_08052.ZigzagSumProdQuestion`.
- `Papers.arxiv_2110_08052.zapSet`, `Papers.arxiv_2110_08052.zapFinSet`,
  `Papers.arxiv_2110_08052.zfpFinSet_subset_zapFinSet`,
  `Papers.arxiv_2110_08052.zfpSet_subset_zapSet`,
  `Papers.arxiv_2110_08052.zfpFinSet_subset_zfpSet`,
  `Papers.arxiv_2110_08052.zfsFinSet_subset_zfsSet`,
  `Papers.arxiv_2110_08052.zapFinSet_subset_zapSet`, `Papers.arxiv_2110_08052.zfsFinSet_zero`,
  `Papers.arxiv_2110_08052.zapFinSet_zero`, `Papers.arxiv_2110_08052.zfpFinSet_zero`,
  `Papers.arxiv_2110_08052.zfsFinSet_one_eq`, `Papers.arxiv_2110_08052.zapFinSet_one_eq`,
  `Papers.arxiv_2110_08052.zfsFinSet_mono`, `Papers.arxiv_2110_08052.zapFinSet_mono`,
  `Papers.arxiv_2110_08052.zfpFinSet_mono`, `Papers.arxiv_2110_08052.zfsSet_eq_iUnion_zfsFinSet`,
  `Papers.arxiv_2110_08052.zapSet_eq_iUnion_zapFinSet`,
  `Papers.arxiv_2110_08052.zfpSet_eq_iUnion_zfpFinSet`, `Papers.arxiv_2110_08052.zfsFinSet_finite`,
  `Papers.arxiv_2110_08052.zapFinSet_finite`, `Papers.arxiv_2110_08052.zfsFinSet_congr`,
  `Papers.arxiv_2110_08052.zapFinSet_congr`, `Papers.arxiv_2110_08052.zfsFinSet_succ_decomp`,
  `Papers.arxiv_2110_08052.zapFinSet_succ_decomp`, `Papers.arxiv_2110_08052.apFinSet_three_eq`,
  `Papers.arxiv_2110_08052.zapFinSet_two_two_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.08052v1`, 2021-10-14):
- Def. 1.3 (`main.tex:149-170`): `zfpSet`, `zfpFinSet` (nonemptiness guarded in bounded case).
- Qn. 1.4 (`main.tex:175-184`): `ZigzagSumProdQuestion`.
- Def. 2.3 (`main.tex:308-320`): `IsLeftWeakRing`, `IsRightWeakRing`, `IsWeakRing`.
- Unnumbered `AP` example (`main.tex:334-341`): `apFinSet_three_eq`.
- Def. 2.6 (`main.tex:355-366`): `zapSet`, `zapFinSet`, `zfsSet`, `zfsFinSet`,
  `mem_zfsSet_iff_subtype`.
- Ex. 2.7 (`main.tex:369-377`): `zapFinSet_two_two_eq`.
- Sec. 2 APIs: `zfsFinSet_finite`, `zapFinSet_finite`, `zfsFinSet_congr`, `zapFinSet_congr`,
  `zfsFinSet_succ_decomp`, `zapFinSet_succ_decomp`.

## Formalization notes

Question 1.4 at `main.tex:182` prints `ZFP ∪ ZFP` where `ZFS ∪ ZFP` is intended, and
Definition 1.3(2) at `main.tex:165` omits `H ≠ ∅`, which is guarded by `H.Nonempty`; see
`README.md#formalization-notes`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2110_08052

/-! ### 1. Weak Rings -/

section WeakRings

/-- `S` is a *left weak ring* if `x * (y + z) = x * y + x * z` for all `x, y, z : S`. -/
def IsLeftWeakRing (S : Type*) [AddSemigroup S] [Semigroup S] : Prop :=
  ∀ x y z : S, x * (y + z) = x * y + x * z

/-- Definitional expansion of `Combinatorics.IsLeftWeakRing`. -/
theorem isLeftWeakRing_def (S : Type*) [AddSemigroup S] [Semigroup S] :
    IsLeftWeakRing S = (∀ x y z : S, x * (y + z) = x * y + x * z) := rfl

@[simp, grind =] theorem isLeftWeakRing_iff {S : Type*} [AddSemigroup S] [Semigroup S] :
    IsLeftWeakRing S ↔ ∀ x y z : S, x * (y + z) = x * y + x * z := Iff.rfl

/-- `Combinatorics.IsLeftWeakRing S` is equivalent to `LeftDistribClass S`. -/
theorem isLeftWeakRing_iff_leftDistribClass {S : Type*} [AddSemigroup S] [Semigroup S] :
    IsLeftWeakRing S ↔ LeftDistribClass S := ⟨fun h ↦ ⟨h⟩, fun h ↦ h.left_distrib⟩

/-- `S` is a *right weak ring* if `(x + y) * z = x * z + y * z` for all `x, y, z : S`. -/
def IsRightWeakRing (S : Type*) [AddSemigroup S] [Semigroup S] : Prop :=
  ∀ x y z : S, (x + y) * z = x * z + y * z

/-- Definitional expansion of `Combinatorics.IsRightWeakRing`. -/
theorem isRightWeakRing_def (S : Type*) [AddSemigroup S] [Semigroup S] :
    IsRightWeakRing S = (∀ x y z : S, (x + y) * z = x * z + y * z) := rfl

@[simp, grind =] theorem isRightWeakRing_iff {S : Type*} [AddSemigroup S] [Semigroup S] :
    IsRightWeakRing S ↔ ∀ x y z : S, (x + y) * z = x * z + y * z := Iff.rfl

/-- `Combinatorics.IsRightWeakRing S` is equivalent to `RightDistribClass S`. -/
theorem isRightWeakRing_iff_rightDistribClass {S : Type*} [AddSemigroup S] [Semigroup S] :
    IsRightWeakRing S ↔ RightDistribClass S := ⟨fun h ↦ ⟨h⟩, fun h ↦ h.right_distrib⟩

/-- `S` is a *weak ring* if it is both a left weak ring and a right weak ring. -/
def IsWeakRing (S : Type*) [AddSemigroup S] [Semigroup S] : Prop :=
  IsLeftWeakRing S ∧ IsRightWeakRing S

/-- Definitional expansion of `Combinatorics.IsWeakRing`. -/
theorem isWeakRing_def (S : Type*) [AddSemigroup S] [Semigroup S] :
    IsWeakRing S = (IsLeftWeakRing S ∧ IsRightWeakRing S) := rfl

@[simp, grind =] theorem isWeakRing_iff {S : Type*} [AddSemigroup S] [Semigroup S] :
    IsWeakRing S ↔ IsLeftWeakRing S ∧ IsRightWeakRing S := Iff.rfl

/-- `Combinatorics.IsWeakRing S` is equivalent to `LeftDistribClass S ∧ RightDistribClass S`. -/
theorem isWeakRing_iff_distribClass {S : Type*} [AddSemigroup S] [Semigroup S] :
    IsWeakRing S ↔ LeftDistribClass S ∧ RightDistribClass S :=
  and_congr isLeftWeakRing_iff_leftDistribClass isRightWeakRing_iff_rightDistribClass

/-- The positive integers `ℕ+` form a two-sided weak ring. -/
theorem isWeakRing_pnat : IsWeakRing ℕ+ :=
  isWeakRing_iff_distribClass.mpr ⟨inferInstance, inferInstance⟩

end WeakRings

/-! ### 2. Zigzag Finite Products, Finite Sums, and Question 1.4 -/

section ZigzagFPAndFS

@[to_additive]
private lemma orderedProd_eq_of_eq {ι S : Type*} [LinearOrder ι] [Semigroup S]
    {F₁ F₂ : Finset ι} (h : F₁ = F₂) (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty) (f : ι → S) :
    orderedProd F₁ h₁ f = orderedProd F₂ h₂ f := by subst h; rfl

private lemma succPNat_natPred (n : ℕ+) : n.natPred.succPNat = n := PNat.eq n.natPred_add_one

@[to_additive]
private lemma orderedProd_attach {ι S : Type*} [LinearOrder ι] [Semigroup S]
    (H : Finset ι) (hH : H.Nonempty) (f : ι → S) :
    orderedProd H.attach hH.attach (fun t ↦ f t.1) = orderedProd H hH f := by
  let e : ↥H ↪o ι := OrderEmbedding.subtype (· ∈ H)
  have he : H.attach.map e.toEmbedding = H := Finset.attach_map_val
  rw [← orderedProd_eq_of_eq he hH.attach.map hH f, orderedProd_map H.attach hH.attach e f]
  rfl

/-- Zigzag finite-product set `ZFP(x)` of `x : Fin l → ℕ+ → S` in a semigroup. -/
@[to_additive zfsSet
/-- Zigzag finite-sum set `ZFS(x)` of `x : Fin l → ℕ+ → S` in an additive semigroup. -/]
def zfpSet {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) : Set S :=
  {z | ∃ (H : Finset ℕ+) (hH : H.Nonempty) (γ : ℕ+ → Fin l),
    orderedProd H hH (fun t ↦ x (γ t) t) = z}

/-- Definitional expansion of `Combinatorics.zfpSet`. -/
@[to_additive zfsSet_def /-- Definitional expansion of `Combinatorics.zfsSet`. -/]
theorem zfpSet_def {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) :
    zfpSet x = {z | ∃ (H : Finset ℕ+) (hH : H.Nonempty) (γ : ℕ+ → Fin l),
      orderedProd H hH (fun t ↦ x (γ t) t) = z} := rfl

@[to_additive (attr := simp, grind =) mem_zfsSet_iff]
theorem mem_zfpSet_iff {S : Type*} [Semigroup S] {l : ℕ} {x : Fin l → ℕ+ → S} {z : S} :
    z ∈ zfpSet x ↔ ∃ (H : Finset ℕ+) (hH : H.Nonempty) (γ : ℕ+ → Fin l),
      orderedProd H hH (fun t ↦ x (γ t) t) = z := Iff.rfl

/-- Membership in `Combinatorics.zfpSet` via choice maps `γ : H → Fin l` supported on `H`. -/
@[to_additive mem_zfsSet_iff_subtype
/-- Membership in `Combinatorics.zfsSet` via choice maps `γ : F → Fin l` supported on `F`. -/]
theorem mem_zfpSet_iff_subtype {S : Type*} [Semigroup S] {l : ℕ} {x : Fin l → ℕ+ → S} {z : S} :
    z ∈ zfpSet x ↔ ∃ (H : Finset ℕ+) (hH : H.Nonempty) (γ : H → Fin l),
      orderedProd H.attach hH.attach (fun t ↦ x (γ t) t.1) = z := by
  constructor
  · rintro ⟨H, hH, γ, rfl⟩
    exact ⟨H, hH, fun t ↦ γ t.1, orderedProd_attach H hH (fun t ↦ x (γ t) t)⟩
  · rintro ⟨H, hH, γ, rfl⟩
    let γ' : ℕ+ → Fin l := fun t ↦ if ht : t ∈ H then γ ⟨t, ht⟩ else γ ⟨hH.choose, hH.choose_spec⟩
    refine ⟨H, hH, γ', ?_⟩
    rw [← orderedProd_attach H hH (fun t ↦ x (γ' t) t)]
    exact orderedProd_congr hH.attach fun t _ ↦ by simp [γ', t.2]

/-- Bounded zigzag finite-product set `ZFP_m(x)` over nonempty subsets `H ⊆ {1, ..., m}`. -/
@[to_additive zfsFinSet
/-- Bounded zigzag finite-sum set `ZFS_k(x)` over nonempty subsets `F ⊆ {1, ..., k}`. -/]
def zfpFinSet {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) (m : ℕ) : Set S :=
  {z | ∃ (H : Finset ℕ+) (hH : H.Nonempty) (γ : ℕ+ → Fin l),
    (∀ t ∈ H, (t : ℕ) ≤ m) ∧ orderedProd H hH (fun t ↦ x (γ t) t) = z}

/-- Definitional expansion of `Combinatorics.zfpFinSet`. -/
@[to_additive zfsFinSet_def /-- Definitional expansion of `Combinatorics.zfsFinSet`. -/]
theorem zfpFinSet_def {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) (m : ℕ) :
    zfpFinSet x m = {z | ∃ (H : Finset ℕ+) (hH : H.Nonempty) (γ : ℕ+ → Fin l),
      (∀ t ∈ H, (t : ℕ) ≤ m) ∧ orderedProd H hH (fun t ↦ x (γ t) t) = z} := rfl

@[to_additive (attr := simp, grind =) mem_zfsFinSet_iff]
theorem mem_zfpFinSet_iff {S : Type*} [Semigroup S] {l : ℕ} {x : Fin l → ℕ+ → S} {m : ℕ}
    {z : S} :
    z ∈ zfpFinSet x m ↔ ∃ (H : Finset ℕ+) (hH : H.Nonempty) (γ : ℕ+ → Fin l),
      (∀ t ∈ H, (t : ℕ) ≤ m) ∧ orderedProd H hH (fun t ↦ x (γ t) t) = z := Iff.rfl

/-- Open question whether every additive IP*-set `A ⊆ ℕ+` and any `l ≥ 1` sequences in `ℕ+`
admit sum subsystems `y i` of `x i` (`i : Fin l`) such that `zfsSet y ∪ zfpSet y ⊆ A`. -/
def ZigzagSumProdQuestion : Prop :=
  ∀ (l : ℕ), 1 ≤ l → ∀ (A : Set ℕ+), IsAddIPStarSet A → ∀ (x : Fin l → ℕ+ → ℕ+),
    ∃ y : Fin l → ℕ+ → ℕ+, (∀ i : Fin l, IsSumSubsystem (y i) (x i)) ∧
      zfsSet y ∪ zfpSet y ⊆ A

/-- Definitional expansion of `Combinatorics.ZigzagSumProdQuestion`. -/
theorem zigzagSumProdQuestion_def :
    ZigzagSumProdQuestion =
      (∀ (l : ℕ), 1 ≤ l → ∀ (A : Set ℕ+), IsAddIPStarSet A → ∀ (x : Fin l → ℕ+ → ℕ+),
        ∃ y : Fin l → ℕ+ → ℕ+, (∀ i : Fin l, IsSumSubsystem (y i) (x i)) ∧
          zfsSet y ∪ zfpSet y ⊆ A) := rfl

end ZigzagFPAndFS

/-! ### 3. Zigzag All-Products (`zapSet`, `zapFinSet`) -/

section ZigzagAllProducts

/-- Unbounded zigzag all-products set `ZAP(x)` of `x : Fin l → ℕ+ → S` over nonempty injective
index tuples `τ : Fin r → ℕ+` and sequence choices `γ : Fin r → Fin l`. -/
def zapSet {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) : Set S :=
  {z | ∃ (r : ℕ) (hr : 0 < r) (τ : Fin r → ℕ+) (γ : Fin r → Fin l), Function.Injective τ ∧
    orderedProd (Finset.univ : Finset (Fin r))
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) (fun t ↦ x (γ t) (τ t)) = z}

/-- Definitional expansion of `Combinatorics.zapSet`. -/
theorem zapSet_def {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) :
    zapSet x = {z | ∃ (r : ℕ) (hr : 0 < r) (τ : Fin r → ℕ+) (γ : Fin r → Fin l),
      Function.Injective τ ∧ orderedProd (Finset.univ : Finset (Fin r))
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
        (fun t ↦ x (γ t) (τ t)) = z} := rfl

@[simp, grind =] theorem mem_zapSet_iff {S : Type*} [Semigroup S] {l : ℕ} {x : Fin l → ℕ+ → S}
    {z : S} :
    z ∈ zapSet x ↔ ∃ (r : ℕ) (hr : 0 < r) (τ : Fin r → ℕ+) (γ : Fin r → Fin l),
      Function.Injective τ ∧ orderedProd (Finset.univ : Finset (Fin r))
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
        (fun t ↦ x (γ t) (τ t)) = z := Iff.rfl

/-- Bounded zigzag all-products set `ZAP_k(x)` of `x : Fin l → ℕ+ → S` over injective tuples
valued in `{1, ..., k}` and sequence choices `γ : Fin r → Fin l`. -/
def zapFinSet {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) (k : ℕ) : Set S :=
  {z | ∃ (r : ℕ) (hr : 0 < r), r ≤ k ∧ ∃ (τ : Fin r → ℕ+) (γ : Fin r → Fin l),
    Function.Injective τ ∧ (∀ t, (τ t : ℕ) ≤ k) ∧
    orderedProd (Finset.univ : Finset (Fin r))
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) (fun t ↦ x (γ t) (τ t)) = z}

/-- Definitional expansion of `Combinatorics.zapFinSet`. -/
theorem zapFinSet_def {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) (k : ℕ) :
    zapFinSet x k = {z | ∃ (r : ℕ) (hr : 0 < r), r ≤ k ∧ ∃ (τ : Fin r → ℕ+) (γ : Fin r → Fin l),
      Function.Injective τ ∧ (∀ t, (τ t : ℕ) ≤ k) ∧
      orderedProd (Finset.univ : Finset (Fin r))
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
        (fun t ↦ x (γ t) (τ t)) = z} := rfl

@[simp, grind =] theorem mem_zapFinSet_iff {S : Type*} [Semigroup S] {l : ℕ} {x : Fin l → ℕ+ → S}
    {k : ℕ} {z : S} :
    z ∈ zapFinSet x k ↔ ∃ (r : ℕ) (hr : 0 < r), r ≤ k ∧ ∃ (τ : Fin r → ℕ+) (γ : Fin r → Fin l),
      Function.Injective τ ∧ (∀ t, (τ t : ℕ) ≤ k) ∧
      orderedProd (Finset.univ : Finset (Fin r))
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
        (fun t ↦ x (γ t) (τ t)) = z := Iff.rfl

end ZigzagAllProducts

/-! ### 4. Structural, Finiteness, and Inductive Step APIs -/

section StructuralAPIs

private lemma card_fin_le_of_inj_le {r k : ℕ} {τ : Fin r → ℕ+}
    (hτ_inj : Function.Injective τ) (hτ_le : ∀ t, (τ t : ℕ) ≤ k) : r ≤ k := by
  let f' : Fin r → Fin k := fun t ↦ ⟨(τ t).natPred, by
    have := (τ t).pos; have := hτ_le t; dsimp [PNat.natPred]; omega⟩
  have hf'_inj : Function.Injective f' := fun a b h ↦ hτ_inj (PNat.eq (by
    have hv := congrArg Fin.val h; dsimp [f', PNat.natPred] at hv
    have := (τ a).pos; have := (τ b).pos; omega))
  simpa using Fintype.card_le_of_injective f' hf'_inj

private lemma pnat_eq_one_of_le_one {a : ℕ+} (ha : (a : ℕ) ≤ 1) : a = 1 :=
  PNat.eq (by have := a.pos; rw [PNat.one_coe]; omega)

/-- Bounded zigzag finite products are contained in unbounded zigzag finite products. -/
@[to_additive zfsFinSet_subset_zfsSet
/-- Bounded zigzag finite sums are contained in unbounded zigzag finite sums. -/]
theorem zfpFinSet_subset_zfpSet {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) (k : ℕ) :
    zfpFinSet x k ⊆ zfpSet x :=
  fun _ ⟨H, hH, γ, _, hz⟩ ↦ ⟨H, hH, γ, hz⟩

/-- Bounded zigzag all-products are contained in unbounded zigzag all-products. -/
theorem zapFinSet_subset_zapSet {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) (k : ℕ) :
    zapFinSet x k ⊆ zapSet x :=
  fun _ ⟨r, hr, _, τ, γ, hτ_inj, _, hz⟩ ↦ ⟨r, hr, τ, γ, hτ_inj, hz⟩

/-- Bounded zigzag finite products are contained in bounded zigzag all-products. -/
theorem zfpFinSet_subset_zapFinSet {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S)
    (k : ℕ) : zfpFinSet x k ⊆ zapFinSet x k := by
  rintro z ⟨H, hH, γ, hH_le, rfl⟩
  let e := H.orderEmbOfFin rfl
  have he_le : ∀ t : Fin H.card, (e t : ℕ) ≤ k :=
    fun t ↦ hH_le (e t) (Finset.orderEmbOfFin_mem H rfl t)
  refine ⟨H.card, hH.card_pos, card_fin_le_of_inj_le e.injective he_le,
    e, fun t ↦ γ (e t), e.injective, he_le, ?_⟩
  have hne : (Finset.univ : Finset (Fin H.card)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hH.card_pos)
  rw [orderedProd_eq_of_eq (Finset.map_orderEmbOfFin_univ H rfl).symm hH hne.map,
    orderedProd_map Finset.univ hne e (fun t ↦ x (γ t) t)]
  rfl

/-- Unbounded zigzag finite products are contained in unbounded zigzag all-products. -/
theorem zfpSet_subset_zapSet {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) :
    zfpSet x ⊆ zapSet x := by
  rintro z ⟨H, hH, γ, rfl⟩
  exact zapFinSet_subset_zapSet x (H.max' hH : ℕ)
    (zfpFinSet_subset_zapFinSet x _ ⟨H, hH, γ, fun t ht ↦ Finset.le_max' H t ht, rfl⟩)

/-- At `k = 0`, `Combinatorics.zfpFinSet x 0` is empty. -/
@[to_additive (attr := simp) zfsFinSet_zero
/-- At `k = 0`, `Combinatorics.zfsFinSet x 0` is empty. -/]
theorem zfpFinSet_zero {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) :
    zfpFinSet x 0 = ∅ := by
  ext z; simp only [mem_zfpFinSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨H, ⟨t, ht⟩, _, hle, _⟩; have := hle t ht; have := t.pos; omega

/-- At `k = 0`, `Combinatorics.zapFinSet x 0` is empty. -/
@[simp] theorem zapFinSet_zero {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) :
    zapFinSet x 0 = ∅ := by
  ext z; simp only [mem_zapFinSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨r, hr, hr0, _⟩; omega

/-- At `k = 1`, `Combinatorics.zfpFinSet x 1` is `{x i 1 | i : Fin l}`. -/
@[to_additive zfsFinSet_one_eq
/-- At `k = 1`, `Combinatorics.zfsFinSet x 1` is `{x i 1 | i : Fin l}`. -/]
theorem zfpFinSet_one_eq {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) :
    zfpFinSet x 1 = Set.range (fun i : Fin l ↦ x i 1) := by
  ext z; simp only [mem_zfpFinSet_iff, Set.mem_range]
  constructor
  · rintro ⟨H, hH, γ, hH_le, rfl⟩
    have hHeq : H = {1} := by
      ext t; simp only [Finset.mem_singleton]
      exact ⟨fun ht ↦ pnat_eq_one_of_le_one (hH_le t ht), by
        rintro rfl; obtain ⟨t, ht⟩ := hH; exact pnat_eq_one_of_le_one (hH_le t ht) ▸ ht⟩
    exact ⟨γ 1, by rw [orderedProd_eq_of_eq hHeq hH (Finset.singleton_nonempty 1),
      orderedProd_singleton]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨{1}, Finset.singleton_nonempty 1, fun _ ↦ i,
      fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; rfl, orderedProd_singleton 1 _ _⟩

/-- At `k = 1`, `Combinatorics.zapFinSet x 1` is `{x i 1 | i : Fin l}`. -/
theorem zapFinSet_one_eq {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) :
    zapFinSet x 1 = Set.range (fun i : Fin l ↦ x i 1) := by
  ext z; simp only [mem_zapFinSet_iff, Set.mem_range]
  constructor
  · rintro ⟨r, hr, hr1, τ, γ, _, hτ_le, rfl⟩
    obtain rfl : r = 1 := by omega
    exact ⟨γ 0, by rw [orderedProd_univ_fin_one, pnat_eq_one_of_le_one (hτ_le 0)]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨1, zero_lt_one, le_rfl, fun _ ↦ 1, fun _ ↦ i,
      fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ le_rfl, orderedProd_univ_fin_one _⟩

/-- Monotonicity of `Combinatorics.zfpFinSet` in the index bound. -/
@[to_additive zfsFinSet_mono /-- Monotonicity of `Combinatorics.zfsFinSet` in the index bound. -/]
theorem zfpFinSet_mono {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : zfpFinSet x k₁ ⊆ zfpFinSet x k₂ :=
  fun _ ⟨H, hH, γ, hle, hz⟩ ↦ ⟨H, hH, γ, fun t ht ↦ le_trans (hle t ht) hk, hz⟩

/-- Monotonicity of `Combinatorics.zapFinSet` in the index bound. -/
theorem zapFinSet_mono {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : zapFinSet x k₁ ⊆ zapFinSet x k₂ :=
  fun _ ⟨r, hr, hrk, τ, γ, hτ_inj, hτ_le, hz⟩ ↦
    ⟨r, hr, le_trans hrk hk, τ, γ, hτ_inj, fun t ↦ le_trans (hτ_le t) hk, hz⟩

/-- Exhaustion of `Combinatorics.zfpSet` as the union of `Combinatorics.zfpFinSet x k`. -/
@[to_additive zfsSet_eq_iUnion_zfsFinSet
/-- Exhaustion of `Combinatorics.zfsSet` as the union of `Combinatorics.zfsFinSet x k`. -/]
theorem zfpSet_eq_iUnion_zfpFinSet {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) :
    zfpSet x = ⋃ k : ℕ, zfpFinSet x k := by
  ext z; simp only [mem_zfpSet_iff, Set.mem_iUnion, mem_zfpFinSet_iff]
  exact ⟨fun ⟨H, hH, γ, hz⟩ ↦ ⟨(H.max' hH : ℕ), H, hH, γ, fun t ht ↦ Finset.le_max' H t ht, hz⟩,
    fun ⟨_, H, hH, γ, _, hz⟩ ↦ ⟨H, hH, γ, hz⟩⟩

/-- Exhaustion of `Combinatorics.zapSet` as the union of `Combinatorics.zapFinSet x k`. -/
theorem zapSet_eq_iUnion_zapFinSet {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) :
    zapSet x = ⋃ k : ℕ, zapFinSet x k := by
  ext z; simp only [mem_zapSet_iff, Set.mem_iUnion, mem_zapFinSet_iff]
  constructor
  · rintro ⟨r, hr, τ, γ, hτ_inj, hz⟩
    let k := Finset.univ.sup fun t : Fin r ↦ (τ t : ℕ)
    have hτ_le : ∀ t : Fin r, (τ t : ℕ) ≤ k :=
      fun t ↦ Finset.le_sup (f := fun t : Fin r ↦ (τ t : ℕ)) (Finset.mem_univ t)
    exact ⟨k, r, hr, card_fin_le_of_inj_le hτ_inj hτ_le, τ, γ, hτ_inj, hτ_le, hz⟩
  · rintro ⟨_, r, hr, _, τ, γ, hτ_inj, _, hz⟩; exact ⟨r, hr, τ, γ, hτ_inj, hz⟩

/-- Every bounded zigzag finite-product set `Combinatorics.zfpFinSet x k` is finite. -/
@[to_additive zfsFinSet_finite
/-- Every bounded zigzag finite-sum set `Combinatorics.zfsFinSet x k` is finite. -/]
theorem zfpFinSet_finite {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) (k : ℕ) :
    (zfpFinSet x k).Finite := by
  let e : Fin k ↪o ℕ+ :=
    ⟨⟨fun i ↦ i.1.succPNat, fun _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg PNat.val h))⟩,
      fun {a b} ↦ Nat.succ_le_succ_iff⟩
  refine Set.Finite.subset (Set.finite_range fun p : {K : Finset (Fin k) // K.Nonempty} ×
      (Fin k → Fin l) ↦ orderedProd p.1.1 p.1.2 (fun i ↦ x (p.2 i) i.1.succPNat)) ?_
  rintro z ⟨H, hH, γ, hH_le, rfl⟩
  let K : Finset (Fin k) := Finset.univ.filter fun i ↦ i.1.succPNat ∈ H
  have hK : K.Nonempty := by
    obtain ⟨t, ht⟩ := hH; have := hH_le t ht; have := t.pos
    exact ⟨⟨t.natPred, by dsimp [PNat.natPred]; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (succPNat_natPred t).symm ▸ ht⟩⟩
  have hKH : K.map e.toEmbedding = H := by
    ext t; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, K, e]
    refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun ht ↦ ?_⟩
    have := hH_le t ht; have := t.pos
    exact ⟨⟨t.natPred, by dsimp [PNat.natPred]; omega⟩,
      (succPNat_natPred t).symm ▸ ht, succPNat_natPred t⟩
  exact ⟨⟨⟨K, hK⟩, fun i ↦ γ i.1.succPNat⟩, by
    rw [← orderedProd_eq_of_eq hKH hK.map hH (fun t ↦ x (γ t) t),
      orderedProd_map K hK e (fun t ↦ x (γ t) t)]; rfl⟩

/-- Every bounded zigzag all-products set `Combinatorics.zapFinSet x k` is finite. -/
theorem zapFinSet_finite {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) (k : ℕ) :
    (zapFinSet x k).Finite := by
  have hfin : (⋃ (r : Fin (k + 1)), if hr : 0 < r.1 then Set.range fun p : (Fin r.1 → Fin k) ×
      (Fin r.1 → Fin l) ↦ orderedProd (Finset.univ : Finset (Fin r.1))
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
        (fun t ↦ x (p.2 t) (p.1 t).1.succPNat) else ∅).Finite :=
    Set.finite_iUnion fun r ↦ by split_ifs <;> [exact Set.finite_range _; exact Set.finite_empty]
  refine hfin.subset fun z ⟨r, hr, hrk, τ, γ, _, hτ_le, hz⟩ ↦
    Set.mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_le hrk⟩, ?_⟩
  simp only [hr, ↓reduceDIte]
  refine ⟨(fun t ↦ ⟨(τ t).natPred, by
      have := (τ t).pos; have := hτ_le t; dsimp [PNat.natPred]; omega⟩, γ), ?_⟩
  rw [← hz]
  exact orderedProd_congr _ fun t _ ↦ by dsimp only; rw [succPNat_natPred (τ t)]

/-- Prefix congruence for `Combinatorics.zfpFinSet` on sequences agreeing up to index `k`. -/
@[to_additive zfsFinSet_congr
/-- Prefix congruence for `Combinatorics.zfsFinSet` on sequences agreeing up to index `k`. -/]
theorem zfpFinSet_congr {S : Type*} [Semigroup S] {l : ℕ} {x y : Fin l → ℕ+ → S} {k : ℕ}
    (hxy : ∀ (i : Fin l) (n : ℕ+), (n : ℕ) ≤ k → x i n = y i n) :
    zfpFinSet x k = zfpFinSet y k := by
  ext z; simp only [mem_zfpFinSet_iff]
  refine exists_congr fun H ↦ exists_congr fun hH ↦ exists_congr fun γ ↦
    and_congr_right fun hH_le ↦ ?_
  rw [orderedProd_congr hH fun t ht ↦ hxy (γ t) t (hH_le t ht)]

/-- Prefix congruence for `Combinatorics.zapFinSet` on sequences agreeing up to index `k`. -/
theorem zapFinSet_congr {S : Type*} [Semigroup S] {l : ℕ} {x y : Fin l → ℕ+ → S} {k : ℕ}
    (hxy : ∀ (i : Fin l) (n : ℕ+), (n : ℕ) ≤ k → x i n = y i n) :
    zapFinSet x k = zapFinSet y k := by
  ext z; simp only [mem_zapFinSet_iff]
  refine exists_congr fun r ↦ exists_congr fun hr ↦ and_congr_right fun _ ↦
    exists_congr fun τ ↦ exists_congr fun γ ↦ and_congr_right fun _ ↦
      and_congr_right fun hτ_le ↦ ?_
  rw [orderedProd_congr _ fun t _ ↦ hxy (γ t) (τ t) (hτ_le t)]

/-- One-step decomposition of `Combinatorics.zfpFinSet y (n + 1)` by membership of `n + 1`. -/
@[to_additive zfsFinSet_succ_decomp
/-- One-step decomposition of `Combinatorics.zfsFinSet y (n + 1)` by membership of `n + 1`. -/]
theorem zfpFinSet_succ_decomp {S : Type*} [Semigroup S] {l : ℕ} (y : Fin l → ℕ+ → S) (n : ℕ)
    {z : S} (hz : z ∈ zfpFinSet y (n + 1)) :
    z ∈ zfpFinSet y n ∨ (∃ i : Fin l, z = y i n.succPNat) ∨
      (∃ s ∈ zfpFinSet y n, ∃ i : Fin l, z = s * y i n.succPNat) := by
  obtain ⟨H, hH, γ, hH_le, rfl⟩ := hz
  by_cases hmem : n.succPNat ∈ H
  · let H' := H.erase n.succPNat
    rcases H'.eq_empty_or_nonempty with hemp | hH'
    · have hHeq : H = {n.succPNat} := by
        ext t; simp only [Finset.mem_singleton]
        refine ⟨fun ht ↦ ?_, by rintro rfl; exact hmem⟩
        by_contra hne
        exact Finset.notMem_empty t (hemp ▸ Finset.mem_erase.mpr ⟨hne, ht⟩)
      exact Or.inr <| Or.inl ⟨γ n.succPNat, by
        rw [orderedProd_eq_of_eq hHeq hH (Finset.singleton_nonempty _), orderedProd_singleton]⟩
    · have hH'_lt : ∀ t ∈ H', t < n.succPNat := fun t ht ↦ by
        have h1 := hH_le t (Finset.mem_of_mem_erase ht)
        have h3 : (t : ℕ) ≠ n + 1 := fun h ↦ Finset.ne_of_mem_erase ht
          (PNat.eq (show (t : ℕ) = (n.succPNat : ℕ) from h))
        change (t : ℕ) < n + 1; omega
      refine Or.inr <| Or.inr ⟨orderedProd H' hH' (fun t ↦ y (γ t) t),
        ⟨H', hH', γ, fun t ht ↦ by have := hH'_lt t ht; change (t : ℕ) < n + 1 at this; omega, rfl⟩,
        γ n.succPNat, ?_⟩
      rw [orderedProd_eq_of_eq (Finset.insert_erase hmem).symm hH (Finset.insert_nonempty _ H'),
        orderedProd_insert_of_gt hH' hH'_lt]
  · exact Or.inl ⟨H, hH, γ, fun t ht ↦ by
      have h1 := hH_le t ht
      have h2 : (t : ℕ) ≠ n + 1 :=
        fun h ↦ hmem (PNat.eq (show (t : ℕ) = (n.succPNat : ℕ) from h) ▸ ht)
      omega, rfl⟩

/-- One-step decomposition of `Combinatorics.zapFinSet y (n + 1)` by position of index `n + 1`. -/
theorem zapFinSet_succ_decomp {S : Type*} [Semigroup S] {l : ℕ} (y : Fin l → ℕ+ → S) (n : ℕ)
    {z : S} (hz : z ∈ zapFinSet y (n + 1)) :
    z ∈ zapFinSet y n ∨ (∃ i : Fin l, z = y i n.succPNat) ∨
      (∃ q ∈ zapFinSet y n, ∃ i : Fin l, z = y i n.succPNat * q) ∨
      (∃ p ∈ zapFinSet y n, ∃ i : Fin l, z = p * y i n.succPNat) ∨
      (∃ p ∈ zapFinSet y n, ∃ q ∈ zapFinSet y n, ∃ i : Fin l, z = p * y i n.succPNat * q) := by
  obtain ⟨r, hr, _, τ, γ, hτ_inj, hτ_le, rfl⟩ := hz
  by_cases hhit : ∃ m : Fin r, τ m = n.succPNat
  · obtain ⟨m, hm⟩ := hhit
    have hne_le : ∀ t : Fin r, t ≠ m → (τ t : ℕ) ≤ n := fun t htm ↦ by
      have h1 := hτ_le t
      have hne : (τ t : ℕ) ≠ n + 1 :=
        fun h ↦ htm (hτ_inj (hm ▸ PNat.eq (show (τ t : ℕ) = (n.succPNat : ℕ) from h)))
      omega
    by_cases hr1 : r = 1
    · subst hr1; right; left
      exact ⟨γ 0, by rw [orderedProd_univ_fin_one, ← Subsingleton.elim m 0, hm]⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 2 := ⟨r - 2, by omega⟩
      by_cases hm0 : m.1 = 0
      · right; right; left
        have hm_eq : m = 0 := Fin.ext hm0
        let τ' : Fin (k + 1) → ℕ+ := fun j ↦ τ j.succ
        have hτ'_inj : Function.Injective τ' := fun i j h ↦ Fin.succ_injective _ (hτ_inj h)
        have hτ'_le : ∀ j, (τ' j : ℕ) ≤ n := fun j ↦ hne_le j.succ (hm_eq ▸ Fin.succ_ne_zero j)
        exact ⟨orderedProd Finset.univ Finset.univ_nonempty (fun j ↦ y (γ j.succ) (τ' j)),
          ⟨k + 1, Nat.succ_pos k, card_fin_le_of_inj_le hτ'_inj hτ'_le,
            τ', fun j ↦ γ j.succ, hτ'_inj, hτ'_le, rfl⟩,
          γ 0, by rw [orderedProd_univ_fin_succ_left, ← hm_eq, hm]⟩
      · by_cases hmlast : m.1 + 1 = k + 2
        · right; right; right; left
          have hm_eq : m = Fin.last (k + 1) :=
            Fin.ext (by have := m.2; rw [Fin.val_last]; omega)
          let τ' : Fin (k + 1) → ℕ+ := fun j ↦ τ j.castSucc
          have hτ'_inj : Function.Injective τ' :=
            fun i j h ↦ Fin.castSucc_injective _ (hτ_inj h)
          have hτ'_le : ∀ j, (τ' j : ℕ) ≤ n :=
            fun j ↦ hne_le j.castSucc (hm_eq ▸ (Fin.castSucc_lt_last j).ne)
          exact ⟨orderedProd Finset.univ Finset.univ_nonempty (fun j ↦ y (γ j.castSucc) (τ' j)),
            ⟨k + 1, Nat.succ_pos k, card_fin_le_of_inj_le hτ'_inj hτ'_le,
              τ', fun j ↦ γ j.castSucc, hτ'_inj, hτ'_le, rfl⟩,
            γ (Fin.last (k + 1)), by rw [orderedProd_univ_fin_succ_right, ← hm_eq, hm]⟩
        · right; right; right; right
          have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero hm0
          have hm_lt : m.1 + 1 < k + 2 := by have := m.2; omega
          let τ₁ : Fin m.1 → ℕ+ := fun j ↦ τ ⟨j.1, lt_trans j.2 m.2⟩
          let τ₂ : Fin (k + 2 - (m.1 + 1)) → ℕ+ := fun j ↦ τ ⟨m.1 + 1 + j.1, by omega⟩
          have hτ₁_inj : Function.Injective τ₁ :=
            fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val (hτ_inj h))
          have hτ₂_inj : Function.Injective τ₂ := fun i j h ↦ Fin.ext (by
            have hv := congrArg Fin.val (hτ_inj h); dsimp at hv; omega)
          have hτ₁_le : ∀ j, (τ₁ j : ℕ) ≤ n := fun j ↦ hne_le ⟨j.1, lt_trans j.2 m.2⟩
            (Fin.ne_of_lt (show (⟨j.1, _⟩ : Fin (k + 2)) < m from j.2))
          have hτ₂_le : ∀ j, (τ₂ j : ℕ) ≤ n := fun j ↦
            hne_le ⟨m.1 + 1 + j.1, by omega⟩ (Fin.ne_of_gt (by simp [Fin.lt_def]; omega))
          exact ⟨orderedProd Finset.univ
              (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm_pos))
              (fun j ↦ y (γ ⟨j.1, lt_trans j.2 m.2⟩) (τ₁ j)),
            ⟨m.1, hm_pos, card_fin_le_of_inj_le hτ₁_inj hτ₁_le,
              τ₁, fun j ↦ γ ⟨j.1, lt_trans j.2 m.2⟩, hτ₁_inj, hτ₁_le, rfl⟩,
            orderedProd Finset.univ
              (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.sub_pos_of_lt hm_lt)))
              (fun j ↦ y (γ ⟨m.1 + 1 + j.1, by omega⟩) (τ₂ j)),
            ⟨k + 2 - (m.1 + 1), Nat.sub_pos_of_lt hm_lt,
              card_fin_le_of_inj_le hτ₂_inj hτ₂_le,
              τ₂, fun j ↦ γ ⟨m.1 + 1 + j.1, by omega⟩, hτ₂_inj, hτ₂_le, rfl⟩,
            γ m, by rw [orderedProd_univ_fin_split (fun t ↦ y (γ t) (τ t)) m hm_pos hm_lt, hm]⟩
  · left; push Not at hhit
    have hτ_le' : ∀ t, (τ t : ℕ) ≤ n := fun t ↦ by
      have h1 := hτ_le t
      have hne : (τ t : ℕ) ≠ n + 1 :=
        fun h ↦ hhit t (PNat.eq (show (τ t : ℕ) = (n.succPNat : ℕ) from h))
      omega
    exact ⟨r, hr, card_fin_le_of_inj_le hτ_inj hτ_le', τ, γ, hτ_inj, hτ_le', rfl⟩

end StructuralAPIs

/-! ### 5. Explicit Small Expansions -/

section SmallExamples

private lemma orderedProd_fin_two {S : Type*} [Semigroup S] (f : Fin 2 → S)
    {h : (Finset.univ : Finset (Fin 2)).Nonempty} :
    orderedProd (Finset.univ : Finset (Fin 2)) h f = f 0 * f 1 := by
  rw [orderedProd_univ_fin_succ_left 0 f, orderedProd_univ_fin_one]; rfl

private lemma orderedProd_fin_three {S : Type*} [Semigroup S] (f : Fin 3 → S)
    {h : (Finset.univ : Finset (Fin 3)).Nonempty} :
    orderedProd (Finset.univ : Finset (Fin 3)) h f = f 0 * f 1 * f 2 := by
  rw [orderedProd_univ_fin_succ_right 1 f, orderedProd_fin_two]; rfl

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨n, hn⟩; rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨n, hn⟩; rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp

private lemma mem_apFinSet_one {S : Type*} [Semigroup S] (x : ℕ+ → S) {k : ℕ}
    (hk : 1 ≤ k) (a : ℕ+) (ha : (a : ℕ) ≤ k) : x a ∈ apFinSet x k :=
  ⟨1, zero_lt_one, hk, fun _ ↦ a, fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ha,
    orderedProd_univ_fin_one _⟩

private lemma mem_apFinSet_two {S : Type*} [Semigroup S] (x : ℕ+ → S) {k : ℕ}
    (hk : 2 ≤ k) {a b : ℕ+} (hab : a ≠ b) (ha : (a : ℕ) ≤ k) (hb : (b : ℕ) ≤ k) :
    x a * x b ∈ apFinSet x k := by
  let τ : Fin 2 → ℕ+ := fun t ↦ if t = 0 then a else b
  refine ⟨2, by omega, hk, τ, fun i j h ↦ ?_, fun t ↦ ?_, by rw [orderedProd_fin_two]; rfl⟩
  · rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;> simp_all [τ]
  · rcases fin_two_cases t with rfl | rfl <;> simp [τ, ha, hb]

private lemma mem_apFinSet_three {S : Type*} [Semigroup S] (x : ℕ+ → S) {k : ℕ}
    (hk : 3 ≤ k) {a b c : ℕ+} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (a : ℕ) ≤ k) (hb : (b : ℕ) ≤ k) (hc : (c : ℕ) ≤ k) :
    x a * x b * x c ∈ apFinSet x k := by
  let τ : Fin 3 → ℕ+ := ![a, b, c]
  refine ⟨3, by omega, hk, τ, fun i j h ↦ ?_, fun t ↦ ?_, by rw [orderedProd_fin_three]; rfl⟩
  · rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl <;>
      simp_all [τ, hab.symm, hac.symm, hbc.symm]
  · rcases fin_three_cases t with rfl | rfl | rfl <;> simp [τ, ha, hb, hc]

private lemma pnat_le_two_cases {a : ℕ+} (ha : (a : ℕ) ≤ 2) : a = 1 ∨ a = 2 := by
  have := a.pos; simp only [← PNat.coe_inj]; change (a : ℕ) = 1 ∨ (a : ℕ) = 2; omega

private lemma pnat_le_three_cases {a : ℕ+} (ha : (a : ℕ) ≤ 3) : a = 1 ∨ a = 2 ∨ a = 3 := by
  have := a.pos; simp only [← PNat.coe_inj]
  change (a : ℕ) = 1 ∨ (a : ℕ) = 2 ∨ (a : ℕ) = 3; omega

/-- Exact 15-element expansion of `Combinatorics.apFinSet x 3` in an arbitrary semigroup. -/
theorem apFinSet_three_eq {S : Type*} [Semigroup S] (x : ℕ+ → S) :
    apFinSet x 3 =
      {x 1, x 2, x 3, x 1 * x 2, x 2 * x 1, x 1 * x 3, x 3 * x 1, x 2 * x 3, x 3 * x 2,
        x 1 * x 2 * x 3, x 1 * x 3 * x 2, x 2 * x 1 * x 3, x 2 * x 3 * x 1, x 3 * x 1 * x 2,
        x 3 * x 2 * x 1} := by
  ext z; refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, hr3, τ, hτ_inj, hτ_le, rfl⟩
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl
    · rw [orderedProd_univ_fin_one]
      rcases pnat_le_three_cases (hτ_le 0) with h | h | h <;> simp [h]
    · rw [orderedProd_fin_two]; have h01 : τ 0 ≠ τ 1 := hτ_inj.ne (by decide)
      rcases pnat_le_three_cases (hτ_le 0) with h0 | h0 | h0 <;>
        rcases pnat_le_three_cases (hτ_le 1) with h1 | h1 | h1 <;> simp_all
    · rw [orderedProd_fin_three]; have h01 : τ 0 ≠ τ 1 := hτ_inj.ne (by decide)
      have h02 : τ 0 ≠ τ 2 := hτ_inj.ne (by decide)
      have h12 : τ 1 ≠ τ 2 := hτ_inj.ne (by decide)
      rcases pnat_le_three_cases (hτ_le 0) with h0 | h0 | h0 <;>
        rcases pnat_le_three_cases (hτ_le 1) with h1 | h1 | h1 <;>
        rcases pnat_le_three_cases (hτ_le 2) with h2 | h2 | h2 <;> simp_all
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl) <;> first
      | exact mem_apFinSet_one x (by decide) _ (by decide)
      | exact mem_apFinSet_two x (by decide) (by decide) (by decide) (by decide)
      | exact mem_apFinSet_three x (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)

private lemma mem_zapFinSet_one {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) {k : ℕ}
    (hk : 1 ≤ k) (i : Fin l) (a : ℕ+) (ha : (a : ℕ) ≤ k) : x i a ∈ zapFinSet x k :=
  ⟨1, zero_lt_one, hk, fun _ ↦ a, fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ha,
    orderedProd_univ_fin_one _⟩

private lemma mem_zapFinSet_two {S : Type*} [Semigroup S] {l : ℕ} (x : Fin l → ℕ+ → S) {k : ℕ}
    (hk : 2 ≤ k) (i j : Fin l) {a b : ℕ+} (hab : a ≠ b) (ha : (a : ℕ) ≤ k)
    (hb : (b : ℕ) ≤ k) : x i a * x j b ∈ zapFinSet x k := by
  let τ : Fin 2 → ℕ+ := fun t ↦ if t = 0 then a else b
  let γ : Fin 2 → Fin l := fun t ↦ if t = 0 then i else j
  refine ⟨2, by omega, hk, τ, γ, fun t₁ t₂ h ↦ ?_, fun t ↦ ?_, by rw [orderedProd_fin_two]; rfl⟩
  · rcases fin_two_cases t₁ with rfl | rfl <;>
      rcases fin_two_cases t₂ with rfl | rfl <;> simp_all [τ]
  · rcases fin_two_cases t with rfl | rfl <;> simp [τ, ha, hb]

/-- Exact 12-element expansion of `Combinatorics.zapFinSet x 2` for `l = 2` sequences in an
arbitrary semigroup. -/
theorem zapFinSet_two_two_eq {S : Type*} [Semigroup S] (x : Fin 2 → ℕ+ → S) :
    zapFinSet x 2 =
      {x 0 1, x 1 1, x 0 2, x 1 2,
        x 0 1 * x 0 2, x 0 2 * x 0 1, x 0 1 * x 1 2, x 1 2 * x 0 1,
        x 1 1 * x 0 2, x 0 2 * x 1 1, x 1 1 * x 1 2, x 1 2 * x 1 1} := by
  ext z; refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, hr2, τ, γ, hτ_inj, hτ_le, rfl⟩
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
    · rw [orderedProd_univ_fin_one]
      rcases fin_two_cases (γ 0) with hγ | hγ <;>
        rcases pnat_le_two_cases (hτ_le 0) with hτ | hτ <;> simp [hγ, hτ]
    · rw [orderedProd_fin_two]; have h01 : τ 0 ≠ τ 1 := hτ_inj.ne (by decide)
      rcases fin_two_cases (γ 0) with hγ0 | hγ0 <;>
        rcases fin_two_cases (γ 1) with hγ1 | hγ1 <;>
        rcases pnat_le_two_cases (hτ_le 0) with h0 | h0 <;>
        rcases pnat_le_two_cases (hτ_le 1) with h1 | h1 <;> simp_all
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first
      | exact mem_zapFinSet_one x (by decide) _ _ (by decide)
      | exact mem_zapFinSet_two x (by decide) _ _ (by decide) (by decide) (by decide)

end SmallExamples

end Papers.arxiv_2110_08052

end
