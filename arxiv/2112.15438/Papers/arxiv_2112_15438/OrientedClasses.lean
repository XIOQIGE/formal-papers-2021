module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "HS-integral and Eisenstein integral mixed Cayley graphs over abelian groups",
   arXiv:2112.15438, https://arxiv.org/abs/2112.15438, DOI:
   https://doi.org/10.1016/j.laa.2022.03.008. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.EisensteinSplitting
public import Papers.arxiv_2112_15438.CayleySpectra

import TauCeti.NumberTheory.Cyclotomic.Adjoin

/-!
# Elements of Order Divisible by Three, Oriented Cyclic Classes, and Cyclotomic Splitting

Formalizes the second half of Section 2 (`main.tex` L197–285) of Monu Kadyan and Bikash
Bhattacharjya, *HS-integral and Eisenstein integral mixed Cayley graphs over abelian groups*
(`arXiv:2112.15438`), under standard Lean axioms.

## Main declarations

- **Elements of order divisible by `3` and mod-`3` multiples `M_r(x)`**:
  `gammaThree`, `modThreeMultiplesFinset`, `modThreeMultiples`, `iUnion_modThreeMultiples`,
  `neg_modThreeMultiples_one`, `neg_modThreeMultiples_two`, `image_add_modThreeMultiples_one`,
  `image_add_modThreeMultiples_two`.
- **Mod-`3` divisor sets and oriented cyclic classes `⟨⟨x⟩⟩` (`\label{lemanecc}`,
  `\label{imcgoa4}`)**: `divisorsNotModThree`, `divisorsModThree`, `orientedCyclicRel`,
  `orientedCyclicClass`, `cyclicClass_eq_orientedCyclicClass_union_neg`,
  `modThreeMultiples_one_eq_biUnion`, `modThreeMultiples_two_eq_biUnion`,
  `modThreeMultiples_one_union_two`, `sum_modThreeMultiplesFinset_one`,
  `sum_modThreeMultiplesFinset_two`.
- **Cyclotomic irreducibility and half-cyclotomic splitting over `ℚ(ω₃)`**:
  `instIsCyclotomicExtensionAdjoinOmegaThree`, `omegaSix_mem_adjoin_omegaThree`,
  `I_mul_sqrt_three_mem_adjoin_omegaThree`, `cyclotomic_split_adjoin_omegaThree`,
  `irreducible_cyclotomic_adjoin_omegaThree_iff`,
  `aeval_pow_eq_zero_of_mem_coprimeModThree_one_omegaThree`,
  `aeval_inv_eq_zero_of_not_three_dvd_omegaThree`.

## Source correspondence

- `main.tex` (`arXiv:2112.15438`): definitions of `Γ(3)` and
  `M_r(x)` (L197–199), unlabelled `M_r(x)` lemma parts (i), (iii), (iv) (L201–216), definitions of
  `G_{m,3}^r(1)`, `D_{g,3}`, `D_{g,3}^r`, and `≈` (L218–224), `\label{lemanecc}` (L226),
  `\label{imcgoa4}` (L247), and cyclotomic irreducibility/splitting over `ℚ(ω₃)` (L268–284).
-/

public section

namespace Papers.arxiv_2112_15438

open scoped BigOperators Matrix Polynomial Pointwise

/-! ### 5. Elements of Order Divisible by 3 and Mod-3 Multiples `M_r(x)` -/

section OpenAddCommGroup_1
open AddCommGroup

section ModThreeMultiples

/-- The set `Γ(3) = {x : Γ | 3 ∣ addOrderOf x}`. -/
def gammaThree (Γ : Type*) [AddCommGroup Γ] : Set Γ := {x : Γ | 3 ∣ addOrderOf x}

/-- Definitional expansion of `gammaThree`. -/
lemma gammaThree_def (Γ : Type*) [AddCommGroup Γ] :
    gammaThree Γ = {x : Γ | 3 ∣ addOrderOf x} := by rfl

/-- Membership characterization for `gammaThree`. -/
@[simp, grind =] theorem mem_gammaThree {Γ : Type*} [AddCommGroup Γ] {x : Γ} :
    x ∈ gammaThree Γ ↔ 3 ∣ addOrderOf x := by rfl

/-- Negation preserves `gammaThree`. -/
theorem neg_mem_gammaThree_iff {Γ : Type*} [AddCommGroup Γ] {x : Γ} :
    -x ∈ gammaThree Γ ↔ x ∈ gammaThree Γ := by simp [mem_gammaThree, addOrderOf_neg]

/-- `0 ∉ gammaThree Γ`. -/
theorem zero_notMem_gammaThree (Γ : Type*) [AddCommGroup Γ] : (0 : Γ) ∉ gammaThree Γ := by
  simp

/-- In a finite group, `x ∈ gammaThree Γ` implies `3 ≤ addOrderOf x`. -/
theorem three_le_addOrderOf_of_mem_gammaThree {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {x : Γ} (hx : x ∈ gammaThree Γ) : 3 ≤ addOrderOf x :=
  Nat.le_of_dvd (addOrderOf_pos x) (mem_gammaThree.mp hx)

variable {G : Type*} [AddCommGroup G]

/-- The Finset `M_r(x) = {k • x : 1 ≤ k ≤ addOrderOf x, k % 3 = r}`. -/
noncomputable def modThreeMultiplesFinset [DecidableEq G] (r : ℕ) (x : G) : Finset G :=
  ((Finset.Icc 1 (addOrderOf x)).filter (fun k ↦ k % 3 = r)).image (· • x)

/-- Definitional expansion of `modThreeMultiplesFinset`. -/
lemma modThreeMultiplesFinset_def [DecidableEq G] (r : ℕ) (x : G) :
    modThreeMultiplesFinset r x =
      ((Finset.Icc 1 (addOrderOf x)).filter (fun k ↦ k % 3 = r)).image (· • x) := by rfl

/-- Membership characterization for `modThreeMultiplesFinset`. -/
@[simp, grind =] theorem mem_modThreeMultiplesFinset [DecidableEq G] {r : ℕ} {x y : G} :
    y ∈ modThreeMultiplesFinset r x ↔
      ∃ k ∈ Finset.Icc 1 (addOrderOf x), k % 3 = r ∧ k • x = y := by
  simp [modThreeMultiplesFinset_def, and_assoc]

/-- The Set `M_r(x) = {k • x : 1 ≤ k ≤ addOrderOf x, k % 3 = r}`. -/
def modThreeMultiples (r : ℕ) (x : G) : Set G :=
  {y : G | ∃ k ∈ Finset.Icc 1 (addOrderOf x), k % 3 = r ∧ k • x = y}

/-- Definitional expansion of `modThreeMultiples`. -/
lemma modThreeMultiples_def (r : ℕ) (x : G) :
    modThreeMultiples r x =
      {y : G | ∃ k ∈ Finset.Icc 1 (addOrderOf x), k % 3 = r ∧ k • x = y} := by rfl

/-- Membership characterization for `modThreeMultiples`. -/
@[simp, grind =] theorem mem_modThreeMultiples {r : ℕ} {x y : G} :
    y ∈ modThreeMultiples r x ↔ ∃ k ∈ Finset.Icc 1 (addOrderOf x), k % 3 = r ∧ k • x = y := by rfl

/-- Coercion from `modThreeMultiplesFinset` to `Set G` equals `modThreeMultiples`. -/
@[simp] theorem coe_modThreeMultiplesFinset [DecidableEq G] (r : ℕ) (x : G) :
    (modThreeMultiplesFinset r x : Set G) = modThreeMultiples r x := by ext y; simp

/-- Distinct residues `r₁ ≠ r₂` yield disjoint `modThreeMultiplesFinset`s. -/
theorem disjoint_modThreeMultiplesFinset [DecidableEq G] {r₁ r₂ : ℕ} (hr : r₁ ≠ r₂) (x : G) :
    Disjoint (modThreeMultiplesFinset r₁ x) (modThreeMultiplesFinset r₂ x) := by
  rw [Finset.disjoint_left]; intro y hy₁ hy₂
  obtain ⟨k₁, hk₁, hk₁r, rfl⟩ := mem_modThreeMultiplesFinset.mp hy₁
  obtain ⟨k₂, hk₂, hk₂r, hk_eq⟩ := mem_modThreeMultiplesFinset.mp hy₂
  have hk_same := nsmul_injOn_Icc_addOrderOf x
    (Set.mem_Icc.mpr (Finset.mem_Icc.mp hk₂)) (Set.mem_Icc.mpr (Finset.mem_Icc.mp hk₁)) hk_eq
  exact hr (hk₁r.symm.trans (hk_same ▸ hk₂r))

/-- Distinct residues `r₁ ≠ r₂` yield disjoint `modThreeMultiples` sets. -/
theorem disjoint_modThreeMultiples {r₁ r₂ : ℕ} (hr : r₁ ≠ r₂) (x : G) :
    Disjoint (modThreeMultiples r₁ x) (modThreeMultiples r₂ x) := by
  classical
  simpa only [← coe_modThreeMultiplesFinset, Finset.disjoint_coe] using
    disjoint_modThreeMultiplesFinset hr x

private lemma card_filter_Icc_three_mul (g r : ℕ) (hr : r < 3) :
    ((Finset.Icc 1 (3 * g)).filter (fun k ↦ k % 3 = r)).card = g := by
  have heq : (Finset.Icc 1 (3 * g)).filter (fun k ↦ k % 3 = r) =
      (Finset.range g).image (fun q ↦ if r = 0 then 3 * (q + 1) else 3 * q + r) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    split_ifs with hr0
    · subst hr0; exact ⟨fun ⟨_, _⟩ ↦ ⟨k / 3 - 1, by omega, by omega⟩,
        fun ⟨q, _, hq⟩ ↦ by subst hq; exact ⟨⟨by omega, by omega⟩, by omega⟩⟩
    · exact ⟨fun ⟨_, _⟩ ↦ ⟨k / 3, by omega, by omega⟩,
        fun ⟨q, _, hq⟩ ↦ by subst hq; exact ⟨⟨by omega, by omega⟩, by omega⟩⟩
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro q₁ _ q₂ _ h; dsimp only at h; split_ifs at h <;> omega

/-- `(modThreeMultiplesFinset r x).card = addOrderOf x / 3` for `x ∈ Γ(3)` and `r < 3`. -/
theorem card_modThreeMultiplesFinset [DecidableEq G] {x : G} (hx : x ∈ gammaThree G)
    {r : ℕ} (hr : r < 3) : (modThreeMultiplesFinset r x).card = addOrderOf x / 3 := by
  rw [modThreeMultiplesFinset_def, Finset.card_image_of_injOn]
  · obtain ⟨g, hg⟩ := mem_gammaThree.mp hx
    rw [hg, Nat.mul_div_cancel_left g (by decide)]; exact card_filter_Icc_three_mul g r hr
  · intro a ha b hb hab
    exact nsmul_injOn_Icc_addOrderOf x
      (Set.mem_Icc.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1))
      (Set.mem_Icc.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1)) hab

/-- `M_0(x) ∪ M_1(x) ∪ M_2(x) = ⟨x⟩` for `[Finite G]`. -/
theorem iUnion_modThreeMultiples [Finite G] (x : G) :
    modThreeMultiples 0 x ∪ modThreeMultiples 1 x ∪ modThreeMultiples 2 x =
      (AddSubgroup.zmultiples x : Set G) := by
  classical
  ext y; rw [SetLike.mem_coe, mem_zmultiples_iff_mem_range_addOrderOf]
  simp only [Set.mem_union, mem_modThreeMultiples, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ((⟨k, _, _, rfl⟩ | ⟨k, _, _, rfl⟩) | ⟨k, _, _, rfl⟩) <;>
      exact ⟨k % addOrderOf x, Nat.mod_lt _ (addOrderOf_pos x), mod_addOrderOf_nsmul x k⟩
  · rintro ⟨k, hkm, rfl⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · have h0 : (0 : ℕ) • x = (addOrderOf x) • x := by simp
      rcases (show addOrderOf x % 3 = 0 ∨ addOrderOf x % 3 = 1 ∨ addOrderOf x % 3 = 2 by omega)
          with hm | hm | hm
      · exact Or.inl (Or.inl ⟨addOrderOf x, ⟨addOrderOf_pos x, le_rfl⟩, hm, h0.symm⟩)
      · exact Or.inl (Or.inr ⟨addOrderOf x, ⟨addOrderOf_pos x, le_rfl⟩, hm, h0.symm⟩)
      · exact Or.inr ⟨addOrderOf x, ⟨addOrderOf_pos x, le_rfl⟩, hm, h0.symm⟩
    · rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with hk | hk | hk
      · exact Or.inl (Or.inl ⟨k, ⟨Nat.pos_of_ne_zero hk0, hkm.le⟩, hk, rfl⟩)
      · exact Or.inl (Or.inr ⟨k, ⟨Nat.pos_of_ne_zero hk0, hkm.le⟩, hk, rfl⟩)
      · exact Or.inr ⟨k, ⟨Nat.pos_of_ne_zero hk0, hkm.le⟩, hk, rfl⟩

/-- `0 ∈ M_0(x)` for `x ∈ gammaThree G`. -/
theorem zero_mem_modThreeMultiples_zero [Finite G] {x : G} (hx : x ∈ gammaThree G) :
    (0 : G) ∈ modThreeMultiples 0 x :=
  ⟨addOrderOf x, Finset.mem_Icc.mpr ⟨addOrderOf_pos x, le_rfl⟩,
    Nat.mod_eq_zero_of_dvd (mem_gammaThree.mp hx), addOrderOf_nsmul_eq_zero x⟩

private lemma zero_notMem_modThreeMultiples_of_ne_zero {x : G} (hx : x ∈ gammaThree G)
    {r : ℕ} (hr : r % 3 ≠ 0) : (0 : G) ∉ modThreeMultiples r x := by
  rintro ⟨k, hk, hkr, hkx⟩
  have hk_eq := Nat.le_antisymm (Finset.mem_Icc.mp hk).2
    (Nat.le_of_dvd (Finset.mem_Icc.mp hk).1 (addOrderOf_dvd_of_nsmul_eq_zero hkx))
  rw [hk_eq, Nat.mod_eq_zero_of_dvd (mem_gammaThree.mp hx)] at hkr; exact hr (by omega)

/-- `0 ∉ M_1(x)` for `x ∈ gammaThree G`. -/
theorem zero_notMem_modThreeMultiples_one {x : G} (hx : x ∈ gammaThree G) :
    (0 : G) ∉ modThreeMultiples 1 x := zero_notMem_modThreeMultiples_of_ne_zero hx (by decide)

/-- `0 ∉ M_2(x)` for `x ∈ gammaThree G`. -/
theorem zero_notMem_modThreeMultiples_two {x : G} (hx : x ∈ gammaThree G) :
    (0 : G) ∉ modThreeMultiples 2 x := zero_notMem_modThreeMultiples_of_ne_zero hx (by decide)

private lemma neg_modThreeMultiples_aux {x : G} (hx : x ∈ gammaThree G) {r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hrs : r₁ + r₂ = 3) :
    -modThreeMultiples r₁ x = modThreeMultiples r₂ x := by
  have hsub : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → a + b = 3 →
      -modThreeMultiples a x ⊆ modThreeMultiples b x := by
    intro a b ha hb hab y hy; obtain ⟨k, hk, hka, hkx⟩ := mem_modThreeMultiples.mp hy
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk; obtain ⟨g, hg⟩ := mem_gammaThree.mp hx
    have hkm_lt : k < addOrderOf x :=
      lt_of_le_of_ne hkm fun heq ↦ by rw [heq, hg, Nat.mul_mod_right] at hka; omega
    refine ⟨addOrderOf x - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
    have hsum : k • x + (addOrderOf x - k) • x = 0 := by
      rw [← add_nsmul, Nat.add_sub_cancel' hkm, addOrderOf_nsmul_eq_zero]
    rw [← neg_eq_of_add_eq_zero_right hsum, hkx, neg_neg]
  exact subset_antisymm (hsub hr₁ hr₂ hrs) fun y hy ↦ by
    simpa using hsub hr₂ hr₁ (by omega) (by simpa using hy)

/-- `-M_1(x) = M_2(x)` for `x ∈ gammaThree G`. -/
theorem neg_modThreeMultiples_one {x : G} (hx : x ∈ gammaThree G) :
    -modThreeMultiples 1 x = modThreeMultiples 2 x :=
  neg_modThreeMultiples_aux hx le_rfl (by decide) rfl

/-- `-M_2(x) = M_1(x)` for `x ∈ gammaThree G`. -/
theorem neg_modThreeMultiples_two {x : G} (hx : x ∈ gammaThree G) :
    -modThreeMultiples 2 x = modThreeMultiples 1 x :=
  neg_modThreeMultiples_aux hx (by decide) le_rfl rfl

/-- Finset version of `-M_1(x) = M_2(x)`. -/
theorem image_neg_modThreeMultiplesFinset_one [DecidableEq G] {x : G} (hx : x ∈ gammaThree G) :
    (modThreeMultiplesFinset 1 x).image Neg.neg = modThreeMultiplesFinset 2 x := by
  simp only [← Finset.coe_inj, Finset.coe_image, coe_modThreeMultiplesFinset, Set.image_neg_eq_neg]
  exact neg_modThreeMultiples_one hx

/-- Finset version of `-M_2(x) = M_1(x)`. -/
theorem image_neg_modThreeMultiplesFinset_two [DecidableEq G] {x : G} (hx : x ∈ gammaThree G) :
    (modThreeMultiplesFinset 2 x).image Neg.neg = modThreeMultiplesFinset 1 x := by
  simp only [← Finset.coe_inj, Finset.coe_image, coe_modThreeMultiplesFinset, Set.image_neg_eq_neg]
  exact neg_modThreeMultiples_two hx

private lemma image_add_modThreeMultiples_aux [Finite G] {x a : G} (hx : x ∈ gammaThree G)
    (ha : a ∈ modThreeMultiples 0 x) {r : ℕ} (hr : r = 1 ∨ r = 2) :
    (a + ·) '' modThreeMultiples r x = modThreeMultiples r x := by
  classical
  have hsub : (modThreeMultiplesFinset r x).image (a + ·) ⊆ modThreeMultiplesFinset r x := by
    intro y hy; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k₁, _, hk₁0, rfl⟩ := mem_modThreeMultiples.mp ha
    obtain ⟨k₂, _, hk₂r, rfl⟩ := mem_modThreeMultiplesFinset.mp hs
    obtain ⟨g, hg⟩ := mem_gammaThree.mp hx
    let j := (k₁ + k₂) % addOrderOf x
    have hj_mod : j % 3 = r := by
      have hdiv := Nat.div_add_mod (k₁ + k₂) (addOrderOf x)
      change addOrderOf x * ((k₁ + k₂) / addOrderOf x) + j = k₁ + k₂ at hdiv
      rw [hg, mul_assoc] at hdiv
      have h3m := congrArg (· % 3) hdiv; rw [Nat.mul_add_mod] at h3m
      rw [h3m, Nat.add_mod, hk₁0, hk₂r, zero_add,
        Nat.mod_eq_of_lt (by rcases hr with rfl | rfl <;> decide)]
    have hj_ne : j ≠ 0 := fun hj0 ↦ by rw [hj0] at hj_mod; rcases hr with rfl | rfl <;> omega
    refine mem_modThreeMultiplesFinset.mpr ⟨j, Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero hj_ne, (Nat.mod_lt _ (addOrderOf_pos x)).le⟩, hj_mod, ?_⟩
    rw [← add_nsmul, mod_addOrderOf_nsmul x (k₁ + k₂)]
  have heq : (modThreeMultiplesFinset r x).image (a + ·) = modThreeMultiplesFinset r x :=
    Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_of_injective _ fun _ _ h ↦ add_left_cancel h).ge
  simpa only [← Finset.coe_inj, Finset.coe_image, coe_modThreeMultiplesFinset] using heq

/-- `(a + ·) '' M_1(x) = M_1(x)` for `a ∈ M_0(x)`. -/
theorem image_add_modThreeMultiples_one [Finite G] {x a : G} (hx : x ∈ gammaThree G)
    (ha : a ∈ modThreeMultiples 0 x) : (a + ·) '' modThreeMultiples 1 x = modThreeMultiples 1 x :=
  image_add_modThreeMultiples_aux hx ha (Or.inl rfl)

/-- `(a + ·) '' M_2(x) = M_2(x)` for `a ∈ M_0(x)`. -/
theorem image_add_modThreeMultiples_two [Finite G] {x a : G} (hx : x ∈ gammaThree G)
    (ha : a ∈ modThreeMultiples 0 x) : (a + ·) '' modThreeMultiples 2 x = modThreeMultiples 2 x :=
  image_add_modThreeMultiples_aux hx ha (Or.inr rfl)

/-- Finset version of `(a + ·) '' M_1(x) = M_1(x)`. -/
theorem image_add_modThreeMultiplesFinset_one [Finite G] [DecidableEq G] {x a : G}
    (hx : x ∈ gammaThree G) (ha : a ∈ modThreeMultiples 0 x) :
    (modThreeMultiplesFinset 1 x).image (a + ·) = modThreeMultiplesFinset 1 x := by
  simp only [← Finset.coe_inj, Finset.coe_image, coe_modThreeMultiplesFinset]
  exact image_add_modThreeMultiples_one hx ha

/-- Finset version of `(a + ·) '' M_2(x) = M_2(x)`. -/
theorem image_add_modThreeMultiplesFinset_two [Finite G] [DecidableEq G] {x a : G}
    (hx : x ∈ gammaThree G) (ha : a ∈ modThreeMultiples 0 x) :
    (modThreeMultiplesFinset 2 x).image (a + ·) = modThreeMultiplesFinset 2 x := by
  simp only [← Finset.coe_inj, Finset.coe_image, coe_modThreeMultiplesFinset]
  exact image_add_modThreeMultiples_two hx ha

end ModThreeMultiples

end OpenAddCommGroup_1

/-! ### 6. Divisors Mod 3, Oriented Cyclic Classes `⟨⟨x⟩⟩`, and Partitions -/

section OpenNat_2
open Nat

section DivisorsModThree

/-- Positive divisors of `g` not divisible by `3`: `D_{g,3} = {k ∣ g | 3 ∤ k}`. -/
def divisorsNotModThree (g : ℕ) : Finset ℕ := g.divisors.filter (fun k ↦ ¬ 3 ∣ k)

/-- Definitional expansion of `divisorsNotModThree`. -/
lemma divisorsNotModThree_def (g : ℕ) :
    divisorsNotModThree g = g.divisors.filter (fun k ↦ ¬ 3 ∣ k) := by rfl

/-- Membership characterization for `divisorsNotModThree`. -/
@[simp, grind =] theorem mem_divisorsNotModThree {g k : ℕ} :
    k ∈ divisorsNotModThree g ↔ k ∈ g.divisors ∧ ¬ 3 ∣ k := by simp [divisorsNotModThree_def]

/-- Positive divisors of `g` congruent to `r` mod `3`: `D_{g,3}^r = {k ∣ g | k % 3 = r}`. -/
def divisorsModThree (r g : ℕ) : Finset ℕ := g.divisors.filter (fun k ↦ k % 3 = r)

/-- Definitional expansion of `divisorsModThree`. -/
lemma divisorsModThree_def (r g : ℕ) :
    divisorsModThree r g = g.divisors.filter (fun k ↦ k % 3 = r) := by rfl

/-- Membership characterization for `divisorsModThree`. -/
@[simp, grind =] theorem mem_divisorsModThree {r g k : ℕ} :
    k ∈ divisorsModThree r g ↔ k ∈ g.divisors ∧ k % 3 = r := by simp [divisorsModThree_def]

/-- Distinct residues `r₁ ≠ r₂` give disjoint `divisorsModThree`. -/
theorem disjoint_divisorsModThree {r₁ r₂ : ℕ} (hr : r₁ ≠ r₂) (g : ℕ) :
    Disjoint (divisorsModThree r₁ g) (divisorsModThree r₂ g) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hr ((mem_divisorsModThree.mp h₁).2.symm.trans (mem_divisorsModThree.mp h₂).2)

/-- `Disjoint (divisorsModThree 1 g) (divisorsModThree 2 g)`. -/
theorem disjoint_divisorsModThree_one_two (g : ℕ) :
    Disjoint (divisorsModThree 1 g) (divisorsModThree 2 g) :=
  disjoint_divisorsModThree (by decide) g

/-- `D_{g,3} = D_{g,3}^1 ∪ D_{g,3}^2`. -/
theorem divisorsNotModThree_eq_union (g : ℕ) :
    divisorsNotModThree g = divisorsModThree 1 g ∪ divisorsModThree 2 g := by
  ext k; simp only [mem_divisorsNotModThree, Finset.mem_union, mem_divisorsModThree,
    Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun ⟨hd, hk⟩ ↦ (show k % 3 = 1 ∨ k % 3 = 2 by omega).imp (⟨hd, ·⟩) (⟨hd, ·⟩),
    fun h ↦ h.elim (fun ⟨hd, _⟩ ↦ ⟨hd, by omega⟩) (fun ⟨hd, _⟩ ↦ ⟨hd, by omega⟩)⟩

/-- For `0 < g`, `1 ∈ divisorsModThree 1 g`. -/
theorem one_mem_divisorsModThree_one {g : ℕ} (hg : 0 < g) : 1 ∈ divisorsModThree 1 g := by
  simp [mem_divisorsModThree, Nat.mem_divisors, hg.ne']

/-- Elements of `(divisorsModThree 1 g).erase 1` exceed `1`. -/
theorem one_lt_of_mem_divisorsModThree_one_erase {g h : ℕ}
    (hh : h ∈ (divisorsModThree 1 g).erase 1) : 1 < h := by
  obtain ⟨_, hmem⟩ := Finset.mem_erase.mp hh
  have hd := Nat.mem_divisors.mp (mem_divisorsModThree.mp hmem).1
  have := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hd.2); omega

/-- Elements of `divisorsModThree 2 g` exceed `1`. -/
theorem one_lt_of_mem_divisorsModThree_two {g h : ℕ} (hh : h ∈ divisorsModThree 2 g) : 1 < h := by
  have := (mem_divisorsModThree.mp hh).2; omega

end DivisorsModThree

end OpenNat_2

section OpenAddCommGroup_3
open AddCommGroup

section OrientedCyclicClasses

variable {G : Type*} [AddCommGroup G]

/-- The oriented cyclic relation `x ≈ y` on `Γ(3)`. -/
def orientedCyclicRel (x y : G) : Prop :=
  x ∈ gammaThree G ∧ ∃ k ∈ Nat.coprimeModThree (addOrderOf x) 1, y = k • x

/-- Definitional expansion of `orientedCyclicRel`. -/
lemma orientedCyclicRel_def (x y : G) :
    orientedCyclicRel x y ↔
      x ∈ gammaThree G ∧ ∃ k ∈ Nat.coprimeModThree (addOrderOf x) 1, y = k • x := by rfl

/-- Characterization of `orientedCyclicRel`. -/
@[simp, grind =] theorem orientedCyclicRel_iff {x y : G} :
    orientedCyclicRel x y ↔
      x ∈ gammaThree G ∧ ∃ k ∈ Nat.coprimeModThree (addOrderOf x) 1, y = k • x := by rfl

/-- The oriented cyclic class `⟨⟨x⟩⟩ = {y : G | x ≈ y}`. -/
def orientedCyclicClass (x : G) : Set G := {y : G | orientedCyclicRel x y}

/-- Definitional expansion of `orientedCyclicClass`. -/
lemma orientedCyclicClass_def (x : G) :
    orientedCyclicClass x = {y : G | orientedCyclicRel x y} := by rfl

/-- Membership characterization for `orientedCyclicClass`. -/
@[simp, grind =] theorem mem_orientedCyclicClass {x y : G} :
    y ∈ orientedCyclicClass x ↔ orientedCyclicRel x y := by rfl

/-- `x ∈ orientedCyclicClass x` for `x ∈ gammaThree G`. -/
theorem self_mem_orientedCyclicClass [Finite G] {x : G} (hx : x ∈ gammaThree G) :
    x ∈ orientedCyclicClass x :=
  ⟨hx, 1, Nat.one_mem_coprimeModThree_one (addOrderOf_pos x) (mem_gammaThree.mp hx),
    (one_nsmul x).symm⟩

/-- `orientedCyclicClass x ⊆ cyclicClass x`. -/
theorem orientedCyclicClass_subset_cyclicClass (x : G) :
    orientedCyclicClass x ⊆ cyclicClass x := by
  rintro y ⟨_, k, hk, rfl⟩; rw [mem_cyclicClass_iff, zmultiples_nsmul_eq_iff_coprime]
  exact (Nat.mem_coprimeModThree.mp hk).2.2.1

/-- Elements in `orientedCyclicClass x` have the same additive order as `x`. -/
theorem addOrderOf_eq_of_mem_orientedCyclicClass {x y : G}
    (hy : y ∈ orientedCyclicClass x) : addOrderOf y = addOrderOf x :=
  addOrderOf_eq_of_mem_cyclicClass (orientedCyclicClass_subset_cyclicClass x hy)

/-- `orientedCyclicClass x ⊆ gammaThree G`. -/
theorem orientedCyclicClass_subset_gammaThree (x : G) :
    orientedCyclicClass x ⊆ gammaThree G := fun _ hy ↦
  mem_gammaThree.mpr (addOrderOf_eq_of_mem_orientedCyclicClass hy ▸ mem_gammaThree.mp hy.1)

/-- Symmetry of `orientedCyclicRel`. -/
theorem orientedCyclicRel_symm [Finite G] {x y : G} (h : orientedCyclicRel x y) :
    orientedCyclicRel y x := by
  rcases h with ⟨hx, k, hk, rfl⟩
  have hord := addOrderOf_eq_of_mem_orientedCyclicClass ⟨hx, k, hk, rfl⟩
  have hm1 : 1 < addOrderOf x := (three_le_addOrderOf_of_mem_gammaThree hx).trans_lt' (by decide)
  have hk_cop := (Nat.mem_coprimeModThree.mp hk).2.2.1
  have hk_mod := (Nat.mem_coprimeModThree.mp hk).2.2.2
  have : NeZero (addOrderOf x) := ⟨(addOrderOf_pos x).ne'⟩
  let u : (ZMod (addOrderOf x))ˣ := ZMod.unitOfCoprime k hk_cop
  let c : ℕ := (u⁻¹ : (ZMod (addOrderOf x))ˣ).val.val
  have hc_cop : c.Coprime (addOrderOf x) := ZMod.val_coe_unit_coprime u⁻¹
  have hkc_mod : (k * c) % addOrderOf x = 1 := by
    have hval := congrArg ZMod.val (show (k : ZMod (addOrderOf x)) * c = 1 by simp [u, c])
    rwa [← Nat.cast_one (R := ZMod (addOrderOf x)), ZMod.val_natCast_of_lt hm1, ← Nat.cast_mul,
      ZMod.val_natCast] at hval
  have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun hc0 ↦ by
    rw [hc0, Nat.coprime_zero_left] at hc_cop; omega
  have hc_mod : c % 3 = 1 := by
    obtain ⟨q, hq⟩ := mem_gammaThree.mp hx
    have hdiv := Nat.div_add_mod (k * c) (addOrderOf x); rw [hkc_mod, hq, mul_assoc] at hdiv
    have hmod : (k * c) % 3 = 1 := by rw [← hdiv, Nat.mul_add_mod]
    rw [Nat.mul_mod, hk_mod, one_mul, Nat.mod_mod] at hmod; exact hmod
  refine ⟨by rwa [mem_gammaThree, hord], c,
    hord ▸ Nat.mem_coprimeModThree.mpr ⟨hc_pos, ZMod.val_lt _, hc_cop, hc_mod⟩, ?_⟩
  rw [← mul_nsmul', mul_comm c k, ← mod_addOrderOf_nsmul x (k * c), hkc_mod, one_nsmul]

/-- Transitivity of `orientedCyclicRel`. -/
theorem orientedCyclicRel_trans [Finite G] {x y z : G} (hxy : orientedCyclicRel x y)
    (hyz : orientedCyclicRel y z) : orientedCyclicRel x z := by
  have hord := addOrderOf_eq_of_mem_orientedCyclicClass hxy
  rcases hxy with ⟨hx, k₁, hk₁, rfl⟩; rcases hyz with ⟨_, k₂, hk₂, rfl⟩; rw [hord] at hk₂
  obtain ⟨_, _, hk₁_cop, hk₁_mod⟩ := Nat.mem_coprimeModThree.mp hk₁
  obtain ⟨_, _, hk₂_cop, hk₂_mod⟩ := Nat.mem_coprimeModThree.mp hk₂
  let c := (k₂ * k₁) % addOrderOf x
  have hc_cop : c.Coprime (addOrderOf x) := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact (hk₂_cop.mul_left hk₁_cop).gcd_eq_one
  have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun hc0 ↦ by
    rw [hc0, Nat.coprime_zero_left] at hc_cop
    have := three_le_addOrderOf_of_mem_gammaThree hx; omega
  have hc_mod : c % 3 = 1 := by
    obtain ⟨q, hq⟩ := mem_gammaThree.mp hx
    have hdiv := Nat.div_add_mod (k₂ * k₁) (addOrderOf x)
    change addOrderOf x * (k₂ * k₁ / addOrderOf x) + c = k₂ * k₁ at hdiv; rw [hq, mul_assoc] at hdiv
    have h3m := congrArg (· % 3) hdiv; rw [Nat.mul_add_mod] at h3m
    rw [h3m, Nat.mul_mod, hk₂_mod, hk₁_mod]
  refine ⟨hx, c, Nat.mem_coprimeModThree.mpr
    ⟨hc_pos, Nat.mod_lt _ (addOrderOf_pos x), hc_cop, hc_mod⟩, ?_⟩
  rw [← mul_nsmul', ← mod_addOrderOf_nsmul x (k₂ * k₁)]

/-- `orientedCyclicClass x = orientedCyclicClass y ↔ orientedCyclicRel x y` for `x ∈ Γ(3)`. -/
theorem orientedCyclicClass_eq_iff [Finite G] {x : G} (hx : x ∈ gammaThree G) (y : G) :
    orientedCyclicClass x = orientedCyclicClass y ↔ orientedCyclicRel x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ Set.ext fun _ ↦
    ⟨fun hxz ↦ orientedCyclicRel_trans (orientedCyclicRel_symm h) hxz, orientedCyclicRel_trans h⟩⟩
  have hmem : x ∈ orientedCyclicClass y := h ▸ self_mem_orientedCyclicClass hx
  exact orientedCyclicRel_symm hmem

/-- Any two oriented cyclic classes are equal or disjoint. -/
theorem orientedCyclicClass_eq_or_disjoint [Finite G] (x y : G) :
    orientedCyclicClass x = orientedCyclicClass y ∨
      Disjoint (orientedCyclicClass x) (orientedCyclicClass y) := by
  by_cases hx : x ∈ gammaThree G
  · by_cases hrel : orientedCyclicRel x y
    · exact Or.inl ((orientedCyclicClass_eq_iff hx y).mpr hrel)
    · exact Or.inr (Set.disjoint_left.mpr fun _ hxz hyz ↦
        hrel (orientedCyclicRel_trans hxz (orientedCyclicRel_symm hyz)))
  · by_cases hy : y ∈ gammaThree G
    · exact Or.inr (Set.disjoint_left.mpr fun _ hxz _ ↦ hx hxz.1)
    · exact Or.inl (by ext z; simp [orientedCyclicClass_def, orientedCyclicRel_iff, hx, hy])

/-- `-orientedCyclicClass x = orientedCyclicClass (-x)`. -/
@[simp] theorem neg_orientedCyclicClass (x : G) :
    -orientedCyclicClass x = orientedCyclicClass (-x) := by
  ext y; simp only [Set.mem_neg, mem_orientedCyclicClass, orientedCyclicRel_iff,
    neg_mem_gammaThree_iff, addOrderOf_neg]
  refine and_congr_right fun _ ↦ exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [smul_neg, neg_eq_iff_eq_neg, eq_comm]

/-- For `x ∈ gammaThree G`, `orientedCyclicClass x = {k • x : k ∈ G_{m,3}^1(1)}` where
`m = addOrderOf x`. -/
theorem orientedCyclicClass_eq_setOf_coprimeModThree_one {x : G} (hx : x ∈ gammaThree G) :
    orientedCyclicClass x = {y : G | ∃ k ∈ Nat.coprimeModThree (addOrderOf x) 1, y = k • x} := by
  ext y; simp [mem_orientedCyclicClass, orientedCyclicRel_iff, hx]

/-- For `x ∈ gammaThree G`, `orientedCyclicClass (-x) = {k • x : k ∈ G_{m,3}^2(1)}` where
`m = addOrderOf x`. -/
theorem orientedCyclicClass_neg_eq_setOf_coprimeModThree_two {x : G} (hx : x ∈ gammaThree G) :
    orientedCyclicClass (-x) =
      {y : G | ∃ k ∈ Nat.coprimeModThree (addOrderOf x) 2, y = k • x} := by
  rw [← neg_orientedCyclicClass]; ext y
  simp only [Set.mem_neg, mem_orientedCyclicClass, orientedCyclicRel_iff, hx, true_and,
    Set.mem_ofPred_eq]
  have hm3 := mem_gammaThree.mp hx
  have hneg : ∀ k ≤ addOrderOf x, -(k • x) = (addOrderOf x - k) • x := fun k hkm ↦
    neg_eq_of_add_eq_zero_right (by rw [← add_nsmul, Nat.add_sub_cancel' hkm,
      addOrderOf_nsmul_eq_zero])
  exact ⟨fun ⟨k, hk, hy⟩ ↦ ⟨addOrderOf x - k, Nat.sub_mem_coprimeModThree_two hm3 hk, by
      rw [← neg_neg y, hy, hneg k (Nat.mem_coprimeModThree.mp hk).2.1.le]⟩,
    fun ⟨k, hk, hy⟩ ↦ ⟨addOrderOf x - k, Nat.sub_mem_coprimeModThree_one hm3 hk, by
      rw [hy, hneg k (Nat.mem_coprimeModThree.mp hk).2.1.le]⟩⟩

/-- The oriented cyclic classes `orientedCyclicClass x` and `orientedCyclicClass (-x)` are
disjoint. -/
theorem disjoint_orientedCyclicClass_neg (x : G) :
    Disjoint (orientedCyclicClass x) (orientedCyclicClass (-x)) := by
  by_cases hx : x ∈ gammaThree G
  · rw [orientedCyclicClass_eq_setOf_coprimeModThree_one hx,
      orientedCyclicClass_neg_eq_setOf_coprimeModThree_two hx, Set.disjoint_left]
    rintro _ ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, hk_eq⟩
    have h₁ := Nat.mem_coprimeModThree.mp hk₁; have h₂ := Nat.mem_coprimeModThree.mp hk₂
    have hkeq := nsmul_injOn_Icc_addOrderOf x
      (Set.mem_Icc.mpr ⟨h₁.1, h₁.2.1.le⟩) (Set.mem_Icc.mpr ⟨h₂.1, h₂.2.1.le⟩) hk_eq
    exact Finset.disjoint_left.mp (Nat.coprimeModThree_disjoint (addOrderOf x)) hk₁ (hkeq ▸ hk₂)
  · exact Set.disjoint_left.mpr fun _ hy _ ↦ hx hy.1

/-- Decomposition `cyclicClass x = orientedCyclicClass x ∪ orientedCyclicClass (-x)` for
`x ∈ gammaThree G`. -/
theorem cyclicClass_eq_orientedCyclicClass_union_neg [Finite G] {x : G} (hx : x ∈ gammaThree G) :
    cyclicClass x = orientedCyclicClass x ∪ orientedCyclicClass (-x) := by
  have hx0 : x ≠ 0 := by rintro rfl; exact zero_notMem_gammaThree G hx
  have hico : Nat.gcdResidues (addOrderOf x) 1 =
      (Finset.Ico 1 (addOrderOf x)).filter (·.Coprime (addOrderOf x)) := by
    ext k; simp only [Nat.mem_gcdResidues, Finset.mem_filter, Finset.mem_Ico,
      Nat.coprime_iff_gcd_eq_one, and_assoc]
  rw [cyclicClass_eq_setOf_gcdResidues hx0, hico,
    ← Nat.coprimeModThree_union_of_three_dvd (mem_gammaThree.mp hx),
    orientedCyclicClass_eq_setOf_coprimeModThree_one hx,
    orientedCyclicClass_neg_eq_setOf_coprimeModThree_two hx]
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_union]
  exact ⟨fun ⟨k, hk, hy⟩ ↦ hk.elim (fun h ↦ Or.inl ⟨k, h, hy⟩) (fun h ↦ Or.inr ⟨k, h, hy⟩),
    fun h ↦ h.elim (fun ⟨k, hk, hy⟩ ↦ ⟨k, Or.inl hk, hy⟩) (fun ⟨k, hk, hy⟩ ↦ ⟨k, Or.inr hk, hy⟩)⟩

/-- Cardinality of `(orientedCyclicClass x).toFinset` equals `(addOrderOf x).totient / 2`. -/
theorem card_toFinset_orientedCyclicClass [Finite G] {x : G} (hx : x ∈ gammaThree G)
    [Fintype (orientedCyclicClass x)] :
    (orientedCyclicClass x).toFinset.card = (addOrderOf x).totient / 2 := by
  classical
  have hto : (orientedCyclicClass x).toFinset =
      (Nat.coprimeModThree (addOrderOf x) 1).image (· • x) := by
    ext y; simp only [Set.mem_toFinset, Finset.mem_image,
      orientedCyclicClass_eq_setOf_coprimeModThree_one hx, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk, hy⟩ ↦ ⟨k, hk, hy.symm⟩, fun ⟨k, hk, hy⟩ ↦ ⟨k, hk, hy.symm⟩⟩
  rw [hto, Finset.card_image_of_injOn,
    Nat.card_coprimeModThree_one (addOrderOf_pos x) (mem_gammaThree.mp hx)]
  intro a ha b hb hab
  have ha' := Nat.mem_coprimeModThree.mp ha; have hb' := Nat.mem_coprimeModThree.mp hb
  exact nsmul_injOn_Icc_addOrderOf x (Set.mem_Icc.mpr ⟨ha'.1, ha'.2.1.le⟩)
    (Set.mem_Icc.mpr ⟨hb'.1, hb'.2.1.le⟩) hab

private lemma addOrderOf_nsmul_eq_div_of_dvd [Finite G] {x : G} {h : ℕ} (hh : h ∣ addOrderOf x) :
    addOrderOf (h • x) = addOrderOf x / h := by
  rw [addOrderOf_nsmul x (n := h), Nat.gcd_eq_right hh]

/-- For `x ∈ gammaThree G` and `h ∈ divisorsNotModThree (addOrderOf x / 3)`,
`h • x ∈ gammaThree G`. -/
theorem nsmul_mem_gammaThree_of_mem_divisorsNotModThree [Finite G] {x : G}
    (hx : x ∈ gammaThree G) {h : ℕ} (hh : h ∈ divisorsNotModThree (addOrderOf x / 3)) :
    h • x ∈ gammaThree G := by
  obtain ⟨g, hg⟩ := mem_gammaThree.mp hx
  have hd := Nat.mem_divisors.mp (mem_divisorsNotModThree.mp hh).1
  rw [hg, Nat.mul_div_cancel_left g (by decide)] at hd; obtain ⟨q, rfl⟩ := hd.1
  have hh0 : 0 < h := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd
  rw [mem_gammaThree, addOrderOf_nsmul_eq_div_of_dvd (hg ▸ ⟨q * 3, by ring⟩), hg,
    show 3 * (h * q) = h * (3 * q) by ring, Nat.mul_div_cancel_left _ hh0]
  exact dvd_mul_right 3 q

/-- For `x ∈ gammaThree G` and `1 < h` in `divisorsNotModThree (addOrderOf x / 3)`,
`addOrderOf (h • x) < addOrderOf x`. -/
theorem addOrderOf_nsmul_lt_of_mem_divisorsNotModThree [Finite G] {x : G}
    (hx : x ∈ gammaThree G) {h : ℕ} (hh : h ∈ divisorsNotModThree (addOrderOf x / 3))
    (h1 : 1 < h) : addOrderOf (h • x) < addOrderOf x := by
  have hdiv_g := (Nat.mem_divisors.mp (mem_divisorsNotModThree.mp hh).1).1
  rw [addOrderOf_nsmul_eq_div_of_dvd (hdiv_g.trans (Nat.div_dvd_of_dvd (mem_gammaThree.mp hx)))]
  exact Nat.div_lt_self (addOrderOf_pos x) h1

private lemma mem_modThreeMultiples_of_mem_oriented [Finite G] {x y : G}
    (hx : x ∈ gammaThree G) {h r : ℕ} (hh : h ∈ divisorsNotModThree (addOrderOf x / 3))
    {d : ℕ} (hd : d ∈ Nat.coprimeModThree (addOrderOf (h • x)) 1 ∪
      Nat.coprimeModThree (addOrderOf (h • x)) 2) (hy : y = d • (h • x))
    (hr : (h * d) % 3 = r) : y ∈ modThreeMultiples r x := by
  obtain ⟨g, hg⟩ := mem_gammaThree.mp hx
  have hg0 : 0 < g := by have := addOrderOf_pos x; omega
  have hdiv_g : h ∣ g := by
    have hdvd := (Nat.mem_divisors.mp (mem_divisorsNotModThree.mp hh).1).1
    rwa [hg, Nat.mul_div_cancel_left g (by decide)] at hdvd
  have hdiv_m : h ∣ addOrderOf x := hg ▸ dvd_mul_of_dvd_right hdiv_g 3
  have hh0 : 0 < h := Nat.pos_of_dvd_of_pos hdiv_g hg0
  have hord := addOrderOf_nsmul_eq_div_of_dvd hdiv_m
  have hd_mem : 1 ≤ d ∧ d < addOrderOf x / h := by
    rcases Finset.mem_union.mp hd with h1 | h2 <;>
      [have hp := Nat.mem_coprimeModThree.mp h1; have hp := Nat.mem_coprimeModThree.mp h2] <;>
      exact ⟨hp.1, hord ▸ hp.2.1⟩
  have hlt : h * d < addOrderOf x :=
    (Nat.mul_lt_mul_of_pos_left hd_mem.2 hh0).trans_eq (Nat.mul_div_cancel' hdiv_m)
  exact mem_modThreeMultiples.mpr
    ⟨h * d, Finset.mem_Icc.mpr ⟨Nat.mul_pos hh0 hd_mem.1, hlt.le⟩, hr, by rw [hy, mul_nsmul]⟩

private lemma mem_oriented_of_mem_modThreeMultiples [Finite G] {x y : G}
    (hx : x ∈ gammaThree G) (hy : y ∈ modThreeMultiples 1 x) :
    (∃ h ∈ divisorsModThree 1 (addOrderOf x / 3), y ∈ orientedCyclicClass (h • x)) ∨
      (∃ h ∈ divisorsModThree 2 (addOrderOf x / 3), y ∈ orientedCyclicClass (-(h • x))) := by
  obtain ⟨k, hk, hkr, rfl⟩ := mem_modThreeMultiples.mp hy
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk; obtain ⟨g, hg⟩ := mem_gammaThree.mp hx
  have hg0 : 0 < g := by have := addOrderOf_pos x; omega
  have hkm_lt : k < addOrderOf x :=
    lt_of_le_of_ne hkm fun heq ↦ by rw [heq, hg, Nat.mul_mod_right] at hkr; omega
  let h := k.gcd (addOrderOf x); have hh_k := Nat.gcd_dvd_left k (addOrderOf x)
  have hh_m := Nat.gcd_dvd_right k (addOrderOf x); have hh0 := Nat.pos_of_dvd_of_pos hh_k hk1
  have hndvd3_h : ¬ 3 ∣ h := fun hd ↦ (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 3 ∣ k)
    (hd.trans hh_k)
  have hh_g : h ∣ g := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr hndvd3_h).symm
    |>.dvd_of_dvd_mul_right (by rw [mul_comm]; exact hg ▸ hh_m)
  have hh_mem : h ∈ divisorsNotModThree (addOrderOf x / 3) := by
    rw [mem_divisorsNotModThree, Nat.mem_divisors, hg, Nat.mul_div_cancel_left g (by decide)]
    exact ⟨⟨hh_g, hg0.ne'⟩, hndvd3_h⟩
  have hdiv_g := (mem_divisorsNotModThree.mp hh_mem).1
  have hx3 := nsmul_mem_gammaThree_of_mem_divisorsNotModThree hx hh_mem
  have hord := addOrderOf_nsmul_eq_div_of_dvd hh_m
  let d := k / h; have hhd : h * d = k := Nat.mul_div_cancel' hh_k
  have hd_pos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hk1 hh_k) hh0
  have hd_lt : d < addOrderOf x / h := by
    rw [← hhd, ← Nat.mul_div_cancel' hh_m] at hkm_lt; exact Nat.lt_of_mul_lt_mul_left hkm_lt
  have hd_cop : d.Coprime (addOrderOf x / h) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_div hh_k hh_m, Nat.div_self hh0]
  have hmod_prod : ((h % 3) * (d % 3)) % 3 = 1 := by rw [← Nat.mul_mod, hhd, hkr]
  rcases (by rw [Nat.dvd_iff_mod_eq_zero] at hndvd3_h; omega : h % 3 = 1 ∨ h % 3 = 2) with h1 | h2
  · have hd1 : d % 3 = 1 := by rw [h1, one_mul, Nat.mod_mod] at hmod_prod; exact hmod_prod
    refine Or.inl ⟨h, mem_divisorsModThree.mpr ⟨hdiv_g, h1⟩, ?_⟩
    rw [orientedCyclicClass_eq_setOf_coprimeModThree_one hx3]
    exact ⟨d, Nat.mem_coprimeModThree.mpr ⟨hd_pos, hord ▸ hd_lt, hord ▸ hd_cop, hd1⟩,
      by rw [← hhd, mul_nsmul]⟩
  · have hd2 : d % 3 = 2 := by rw [h2] at hmod_prod; omega
    refine Or.inr ⟨h, mem_divisorsModThree.mpr ⟨hdiv_g, h2⟩, ?_⟩
    rw [orientedCyclicClass_neg_eq_setOf_coprimeModThree_two hx3]
    exact ⟨d, Nat.mem_coprimeModThree.mpr ⟨hd_pos, hord ▸ hd_lt, hord ▸ hd_cop, hd2⟩,
      by rw [← hhd, mul_nsmul]⟩

/-- Decomposition of `modThreeMultiples 1 x` into oriented cyclic classes indexed by positive
divisors of `addOrderOf x / 3` congruent to `1` and `2` modulo `3`. -/
theorem modThreeMultiples_one_eq_biUnion [Finite G] {x : G} (hx : x ∈ gammaThree G) :
    modThreeMultiples 1 x =
      (⋃ h ∈ divisorsModThree 1 (addOrderOf x / 3), orientedCyclicClass (h • x)) ∪
        (⋃ h ∈ divisorsModThree 2 (addOrderOf x / 3), orientedCyclicClass (-(h • x))) := by
  ext y; simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  refine ⟨mem_oriented_of_mem_modThreeMultiples hx, ?_⟩
  rintro (⟨h, hh, hy⟩ | ⟨h, hh, hy⟩) <;>
    have hh_not : h ∈ divisorsNotModThree (addOrderOf x / 3) := by
      rw [divisorsNotModThree_eq_union]; simp [hh]
  · rw [orientedCyclicClass_eq_setOf_coprimeModThree_one
      (nsmul_mem_gammaThree_of_mem_divisorsNotModThree hx hh_not)] at hy
    obtain ⟨d, hd, hyd⟩ := hy
    exact mem_modThreeMultiples_of_mem_oriented hx hh_not (Finset.mem_union_left _ hd) hyd
      (by rw [Nat.mul_mod, (mem_divisorsModThree.mp hh).2,
        (Nat.mem_coprimeModThree.mp hd).2.2.2])
  · rw [orientedCyclicClass_neg_eq_setOf_coprimeModThree_two
      (nsmul_mem_gammaThree_of_mem_divisorsNotModThree hx hh_not)] at hy
    obtain ⟨d, hd, hyd⟩ := hy
    exact mem_modThreeMultiples_of_mem_oriented hx hh_not (Finset.mem_union_right _ hd) hyd
      (by rw [Nat.mul_mod, (mem_divisorsModThree.mp hh).2,
        (Nat.mem_coprimeModThree.mp hd).2.2.2])

/-- Decomposition of `modThreeMultiples 2 x` into oriented cyclic classes indexed by positive
divisors of `addOrderOf x / 3` congruent to `1` and `2` modulo `3`. -/
theorem modThreeMultiples_two_eq_biUnion [Finite G] {x : G} (hx : x ∈ gammaThree G) :
    modThreeMultiples 2 x =
      (⋃ h ∈ divisorsModThree 1 (addOrderOf x / 3), orientedCyclicClass (-(h • x))) ∪
        (⋃ h ∈ divisorsModThree 2 (addOrderOf x / 3), orientedCyclicClass (h • x)) := by
  rw [← neg_modThreeMultiples_one hx, modThreeMultiples_one_eq_biUnion hx]
  ext y; simp only [Set.mem_neg, Set.mem_union, Set.mem_iUnion, exists_prop,
    ← neg_orientedCyclicClass, neg_neg]

/-- Decomposition `modThreeMultiples 1 x ∪ modThreeMultiples 2 x = ⋃ h ∈ D_{g,3}, [h • x]`. -/
theorem modThreeMultiples_one_union_two [Finite G] {x : G} (hx : x ∈ gammaThree G) :
    modThreeMultiples 1 x ∪ modThreeMultiples 2 x =
      ⋃ h ∈ divisorsNotModThree (addOrderOf x / 3), cyclicClass (h • x) := by
  rw [modThreeMultiples_one_eq_biUnion hx, modThreeMultiples_two_eq_biUnion hx]
  ext y; simp only [Set.mem_union, Set.mem_iUnion, exists_prop, divisorsNotModThree_eq_union,
    Finset.mem_union]
  have hcyc : ∀ {h : ℕ}, h ∈ divisorsModThree 1 (addOrderOf x / 3) ∨
      h ∈ divisorsModThree 2 (addOrderOf x / 3) →
      cyclicClass (h • x) = orientedCyclicClass (h • x) ∪ orientedCyclicClass (-(h • x)) :=
    fun hh ↦ cyclicClass_eq_orientedCyclicClass_union_neg
      (nsmul_mem_gammaThree_of_mem_divisorsNotModThree hx
        (by rw [divisorsNotModThree_eq_union, Finset.mem_union]; exact hh))
  refine ⟨?_, ?_⟩
  · rintro ((⟨h, hh, hy⟩ | ⟨h, hh, hy⟩) | (⟨h, hh, hy⟩ | ⟨h, hh, hy⟩)) <;>
      first | exact ⟨h, Or.inl hh, (hcyc (Or.inl hh)).symm ▸ Or.inl hy⟩
            | exact ⟨h, Or.inl hh, (hcyc (Or.inl hh)).symm ▸ Or.inr hy⟩
            | exact ⟨h, Or.inr hh, (hcyc (Or.inr hh)).symm ▸ Or.inl hy⟩
            | exact ⟨h, Or.inr hh, (hcyc (Or.inr hh)).symm ▸ Or.inr hy⟩
  · rintro ⟨h, hh | hh, hy⟩
    · rw [hcyc (Or.inl hh)] at hy
      exact hy.elim (fun h1 ↦ Or.inl (Or.inl ⟨h, hh, h1⟩)) (fun h2 ↦ Or.inr (Or.inl ⟨h, hh, h2⟩))
    · rw [hcyc (Or.inr hh)] at hy
      exact hy.elim (fun h1 ↦ Or.inr (Or.inr ⟨h, hh, h1⟩)) (fun h2 ↦ Or.inl (Or.inr ⟨h, hh, h2⟩))

private lemma disjoint_orientedCyclicClass_of_ne_divisors [Finite G] {x : G} (hx : x ∈ gammaThree G)
    {h₁ h₂ : ℕ} (hh₁ : h₁ ∈ (addOrderOf x / 3).divisors) (hh₂ : h₂ ∈ (addOrderOf x / 3).divisors)
    (hne : h₁ ≠ h₂) (s₁ s₂ : G) (hs₁ : s₁ = h₁ • x ∨ s₁ = -(h₁ • x))
    (hs₂ : s₂ = h₂ • x ∨ s₂ = -(h₂ • x))
    [Fintype (orientedCyclicClass s₁)] [Fintype (orientedCyclicClass s₂)] :
    Disjoint (orientedCyclicClass s₁).toFinset (orientedCyclicClass s₂).toFinset := by
  classical
  rw [Finset.disjoint_left]; intro y hy₁ hy₂; have hm3 := mem_gammaThree.mp hx
  have hdvd₁ := (Nat.mem_divisors.mp hh₁).1.trans (Nat.div_dvd_of_dvd hm3)
  have hdvd₂ := (Nat.mem_divisors.mp hh₂).1.trans (Nat.div_dvd_of_dvd hm3)
  have hord₁ : addOrderOf s₁ = addOrderOf x / h₁ := by
    rcases hs₁ with rfl | rfl <;> [skip; rw [addOrderOf_neg]] <;>
      exact addOrderOf_nsmul_eq_div_of_dvd hdvd₁
  have hord₂ : addOrderOf s₂ = addOrderOf x / h₂ := by
    rcases hs₂ with rfl | rfl <;> [skip; rw [addOrderOf_neg]] <;>
      exact addOrderOf_nsmul_eq_div_of_dvd hdvd₂
  have heq_ord : addOrderOf x / h₁ = addOrderOf x / h₂ := by
    rw [← hord₁, ← hord₂, ← addOrderOf_eq_of_mem_orientedCyclicClass (Set.mem_toFinset.mp hy₁),
      ← addOrderOf_eq_of_mem_orientedCyclicClass (Set.mem_toFinset.mp hy₂)]
  have hdiv_pos := Nat.div_pos (Nat.le_of_dvd (addOrderOf_pos x) hdvd₁)
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hh₁).1
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hh₁).2))
  have hmul : (addOrderOf x / h₁) * h₁ = (addOrderOf x / h₂) * h₂ := by
    rw [mul_comm _ h₁, mul_comm _ h₂, Nat.mul_div_cancel' hdvd₁, Nat.mul_div_cancel' hdvd₂]
  rw [heq_ord] at hmul; exact hne (Nat.eq_of_mul_eq_mul_left (heq_ord ▸ hdiv_pos) hmul)

private lemma disjoint_biUnion_divisorsModThree_aux [Finite G] [DecidableEq G] {x : G}
    (hx : x ∈ gammaThree G) [∀ y : G, Fintype (orientedCyclicClass y)] {f₁ f₂ : ℕ → G}
    (hf₁ : ∀ h, f₁ h = h • x ∨ f₁ h = -(h • x)) (hf₂ : ∀ h, f₂ h = h • x ∨ f₂ h = -(h • x)) :
    Disjoint ((divisorsModThree 1 (addOrderOf x / 3)).biUnion
        (fun h ↦ (orientedCyclicClass (f₁ h)).toFinset))
      ((divisorsModThree 2 (addOrderOf x / 3)).biUnion
        (fun h ↦ (orientedCyclicClass (f₂ h)).toFinset)) := by
  rw [Finset.disjoint_biUnion_left]; intro h₁ hh₁
  rw [Finset.disjoint_biUnion_right]; intro h₂ hh₂
  have hne : h₁ ≠ h₂ := fun h ↦ Finset.disjoint_left.mp
    (disjoint_divisorsModThree_one_two (addOrderOf x / 3)) hh₁ (h ▸ hh₂)
  exact disjoint_orientedCyclicClass_of_ne_divisors hx (mem_divisorsModThree.mp hh₁).1
    (mem_divisorsModThree.mp hh₂).1 hne (f₁ h₁) (f₂ h₂) (hf₁ h₁) (hf₂ h₂)

private lemma pairwiseDisjoint_orientedCyclicClass_aux [Finite G] {x : G}
    (hx : x ∈ gammaThree G) (r : ℕ) [∀ y : G, Fintype (orientedCyclicClass y)]
    {f : ℕ → G} (hf : ∀ h, f h = h • x ∨ f h = -(h • x)) :
    (divisorsModThree r (addOrderOf x / 3) : Set ℕ).PairwiseDisjoint
      (fun h ↦ (orientedCyclicClass (f h)).toFinset) := fun h₁ hh₁ h₂ hh₂ hne ↦
  disjoint_orientedCyclicClass_of_ne_divisors hx
    (mem_divisorsModThree.mp (Finset.mem_coe.mp hh₁)).1
    (mem_divisorsModThree.mp (Finset.mem_coe.mp hh₂)).1 hne (f h₁) (f h₂) (hf h₁) (hf h₂)

private lemma sum_modThreeMultiplesFinset_aux {M : Type*} [AddCommMonoid M] [Finite G]
    [DecidableEq G] {x : G} (hx : x ∈ gammaThree G) [∀ y : G, Fintype (orientedCyclicClass y)]
    (f : G → M) {r : ℕ} (s₀ : G) (f₁ f₂ : ℕ → G)
    (hpart : modThreeMultiplesFinset r x =
      (divisorsModThree 1 (addOrderOf x / 3)).biUnion
          (fun h ↦ (orientedCyclicClass (f₁ h)).toFinset) ∪
        (divisorsModThree 2 (addOrderOf x / 3)).biUnion
          (fun h ↦ (orientedCyclicClass (f₂ h)).toFinset))
    (hf₁ : ∀ h, f₁ h = h • x ∨ f₁ h = -(h • x)) (hf₂ : ∀ h, f₂ h = h • x ∨ f₂ h = -(h • x))
    (hs₀ : f₁ 1 = s₀) :
    ∑ s ∈ modThreeMultiplesFinset r x, f s =
      (∑ s ∈ (orientedCyclicClass s₀).toFinset, f s) +
        (∑ h ∈ (divisorsModThree 1 (addOrderOf x / 3)).erase 1,
          ∑ s ∈ (orientedCyclicClass (f₁ h)).toFinset, f s) +
        ∑ h ∈ divisorsModThree 2 (addOrderOf x / 3),
          ∑ s ∈ (orientedCyclicClass (f₂ h)).toFinset, f s := by
  have hg0 : 0 < addOrderOf x / 3 := by have := three_le_addOrderOf_of_mem_gammaThree hx; omega
  rw [hpart, Finset.sum_union (disjoint_biUnion_divisorsModThree_aux hx hf₁ hf₂),
    Finset.sum_biUnion (pairwiseDisjoint_orientedCyclicClass_aux hx 1 hf₁),
    Finset.sum_biUnion (pairwiseDisjoint_orientedCyclicClass_aux hx 2 hf₂),
    ← Finset.add_sum_erase _ _ (one_mem_divisorsModThree_one hg0), hs₀]

/-- Summation decomposition over `modThreeMultiplesFinset 1 x` for induction on `addOrderOf x`. -/
theorem sum_modThreeMultiplesFinset_one {M : Type*} [AddCommMonoid M] [Finite G] [DecidableEq G]
    {x : G} (hx : x ∈ gammaThree G) [∀ y : G, Fintype (orientedCyclicClass y)] (f : G → M) :
    ∑ s ∈ modThreeMultiplesFinset 1 x, f s =
      (∑ s ∈ (orientedCyclicClass x).toFinset, f s) +
        (∑ h ∈ (divisorsModThree 1 (addOrderOf x / 3)).erase 1,
          ∑ s ∈ (orientedCyclicClass (h • x)).toFinset, f s) +
        ∑ h ∈ divisorsModThree 2 (addOrderOf x / 3),
          ∑ s ∈ (orientedCyclicClass (-(h • x))).toFinset, f s :=
  sum_modThreeMultiplesFinset_aux hx f x (· • x) (fun h ↦ -(h • x)) (by
    simp only [← Finset.coe_inj, coe_modThreeMultiplesFinset, Finset.coe_union, Finset.coe_biUnion,
      Finset.mem_coe, Set.coe_toFinset]; exact modThreeMultiples_one_eq_biUnion hx)
    (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inr rfl) (one_nsmul x)

/-- Summation decomposition over `modThreeMultiplesFinset 2 x` for induction on `addOrderOf x`. -/
theorem sum_modThreeMultiplesFinset_two {M : Type*} [AddCommMonoid M] [Finite G] [DecidableEq G]
    {x : G} (hx : x ∈ gammaThree G) [∀ y : G, Fintype (orientedCyclicClass y)] (f : G → M) :
    ∑ s ∈ modThreeMultiplesFinset 2 x, f s =
      (∑ s ∈ (orientedCyclicClass (-x)).toFinset, f s) +
        (∑ h ∈ (divisorsModThree 1 (addOrderOf x / 3)).erase 1,
          ∑ s ∈ (orientedCyclicClass (-(h • x))).toFinset, f s) +
        ∑ h ∈ divisorsModThree 2 (addOrderOf x / 3),
          ∑ s ∈ (orientedCyclicClass (h • x)).toFinset, f s :=
  sum_modThreeMultiplesFinset_aux hx f (-x) (fun h ↦ -(h • x)) (· • x) (by
    simp only [← Finset.coe_inj, coe_modThreeMultiplesFinset, Finset.coe_union, Finset.coe_biUnion,
      Finset.mem_coe, Set.coe_toFinset]; exact modThreeMultiples_two_eq_biUnion hx)
    (fun _ ↦ Or.inr rfl) (fun _ ↦ Or.inl rfl) (by simp)

end OrientedCyclicClasses

end OpenAddCommGroup_3

/-! ### 7. Cyclotomic Splitting over `ℚ(ω₃)` -/

section OpenComplex_4
open Complex

section EisensteinAdjoin

/-- `IntermediateField.adjoin ℚ {Complex.omegaThree}` is a level-3 cyclotomic extension. -/
scoped instance instIsCyclotomicExtensionAdjoinOmegaThree :
    IsCyclotomicExtension {3} ℚ (IntermediateField.adjoin ℚ {Complex.omegaThree}) :=
  Complex.isPrimitiveRoot_omegaThree.isCyclotomicExtension_adjoin_singleton

/-- `Complex.omegaSix ∈ ℚ(ω₃)`. -/
theorem omegaSix_mem_adjoin_omegaThree :
    Complex.omegaSix ∈ IntermediateField.adjoin ℚ {Complex.omegaThree} :=
  (show Complex.omegaSix = 1 + Complex.omegaThree from Complex.ext (by simp; ring) (by simp)) ▸
    add_mem (one_mem _) (IntermediateField.mem_adjoin_simple_self ℚ Complex.omegaThree)

/-- `Complex.I * Real.sqrt 3 ∈ ℚ(ω₃)`. -/
theorem I_mul_sqrt_three_mem_adjoin_omegaThree :
    Complex.I * Real.sqrt 3 ∈ IntermediateField.adjoin ℚ {Complex.omegaThree} :=
  (show Complex.I * Real.sqrt 3 = 2 * Complex.omegaThree + 1 from
    Complex.ext (by simp [Complex.omegaThree_def]; ring) (by simp [Complex.omegaThree_def]; ring)) ▸
    add_mem (mul_mem (ofNat_mem _ 2) (IntermediateField.mem_adjoin_simple_self _ _)) (one_mem _)

/-- Half-cyclotomic splitting of `Φ_m(X)` over `ℚ(ω₃)` for `m > 0` with `3 ∣ m`. -/
theorem cyclotomic_split_adjoin_omegaThree {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) :
    ∃ F₁ F₂ : (IntermediateField.adjoin ℚ {Complex.omegaThree})[X],
      F₁.Monic ∧ F₂.Monic ∧ Irreducible F₁ ∧ Irreducible F₂ ∧
      F₁.natDegree = m.totient / 2 ∧ F₂.natDegree = m.totient / 2 ∧
      F₁ * F₂ = Polynomial.cyclotomic m (IntermediateField.adjoin ℚ {Complex.omegaThree}) ∧
      F₁.map (algebraMap (IntermediateField.adjoin ℚ {Complex.omegaThree}) ℂ) =
        Polynomial.halfCyclotomicModThree ζ m 1 ∧
      F₂.map (algebraMap (IntermediateField.adjoin ℚ {Complex.omegaThree}) ℂ) =
        Polynomial.halfCyclotomicModThree ζ m 2 :=
  IsCyclotomicExtension.exists_cyclotomic_split_eisenstein hm0 hm3 hζ

/-- Over `ℚ(ω₃)`, `Φ_m(X)` is irreducible iff `¬ 3 ∣ m`. -/
theorem irreducible_cyclotomic_adjoin_omegaThree_iff (m : ℕ) :
    Irreducible (Polynomial.cyclotomic m (IntermediateField.adjoin ℚ {Complex.omegaThree})) ↔
      ¬ 3 ∣ m := IsCyclotomicExtension.irreducible_cyclotomic_iff_not_three_dvd m

/-- Conjugates over `ℚ(ω₃)` when `3 ∣ m`. -/
theorem aeval_pow_eq_zero_of_mem_coprimeModThree_one_omegaThree {m : ℕ} (hm0 : 0 < m)
    (hm3 : 3 ∣ m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    {P : (IntermediateField.adjoin ℚ {Complex.omegaThree})[X]} (hP : Polynomial.aeval ζ P = 0)
    {k : ℕ} (hk : k ∈ Nat.coprimeModThree m 1) : Polynomial.aeval (ζ ^ k) P = 0 :=
  IsCyclotomicExtension.aeval_pow_eq_zero_of_mem_coprimeModThree_one hm0 hm3 hζ hP hk

/-- Conjugates over `ℚ(ω₃)` when `¬ 3 ∣ m`. -/
theorem aeval_inv_eq_zero_of_not_three_dvd_omegaThree {m : ℕ} (hm : ¬ 3 ∣ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {P : (IntermediateField.adjoin ℚ {Complex.omegaThree})[X]}
    (hP : Polynomial.aeval ζ P = 0) : Polynomial.aeval ζ⁻¹ P = 0 :=
  IsCyclotomicExtension.aeval_inv_eq_zero_of_not_three_dvd hm hζ hP

end EisensteinAdjoin

end OpenComplex_4

end Papers.arxiv_2112_15438
