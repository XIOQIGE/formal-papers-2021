module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinmei Huang, Qin Yue, Yansheng Wu,
   Xiaoping Shi, "Ternary primitive LCD BCH codes", arXiv:2104.04193 (v1),
   https://arxiv.org/abs/2104.04193. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04193.Preliminaries
public import Papers.arxiv_2104_04193.AbsoluteCosetLeaders
public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import PaperLib.InformationTheory.LocallyRepairableCode.CyclicBCH
public import TauCeti.InformationTheory.Coding.Weight.Enumerator
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# BCH Defining Sets, Generator Polynomials, and Trace-Code Bridges

This module sets up the Section 1 BCH code definitions (`\mathcal{C}_{(q,n,\delta,b)}`),
coset-closed defining set generator polynomials, dual/trace-evaluation code identifications,
ternary character-sum Hamming weight formulas, and primitive-root finite-field witnesses needed in
Section 4 of Huang, Yue, Wu, and Shi, *Ternary primitive LCD BCH codes* (`arXiv:2104.04193v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_04193.cosetUnion`, `Papers.arxiv_2104_04193.bchDefiningSet`,
  `Papers.arxiv_2104_04193.IsCosetClosed`:
  $q$-cyclotomic coset unions, BCH defining sets $Z = \bigcup_{i=b+1}^{b+\delta-1} C_i$, and
  closure under multiplication by $q$.
- `Papers.arxiv_2104_04193.genPolyOfDefiningSet`, `Papers.arxiv_2104_04193.bchCode`:
  generator polynomial $g(x) = \prod_{i \in Z} (x - \alpha^i)$ over the base field $F$ and the
  associated cyclic/BCH code `TauCeti.cyclicCodeOfGenPoly`.
- `Papers.arxiv_2104_04193.map_genPolyOfDefiningSet`,
  `Papers.arxiv_2104_04193.natDegree_genPolyOfDefiningSet`,
  `Papers.arxiv_2104_04193.aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff`,
  `Papers.arxiv_2104_04193.genPolyOfDefiningSet_mul_compl`,
  `Papers.arxiv_2104_04193.reciprocalPoly_genPolyOfDefiningSet`,
  `Papers.arxiv_2104_04193.isLCD_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff`:
  splitting, degree, root characterization, complementary divisor factorization, reciprocal
  action, and Yang–Massey LCD criterion for defining-set cyclic codes.
- `Papers.arxiv_2104_04193.cyclicEvalCode_trace_eq_genPolyOfDefiningSet_compl`,
  `Papers.arxiv_2104_04193.cyclicEvalCode_trace_sup_eq_genPolyOfDefiningSet_compl`:
  Delsarte/trace-evaluation representation of one- and two-irreducible-factor cyclic codes.
- `Papers.arxiv_2104_04193.three_mul_hammingNorm_ternary`:
  character-sum identity $3 w_H(v) = 2n - \sum_{y \in \mathbb{F}_3^*} \sum_i \omega^{y v_i}$.
- `Papers.arxiv_2104_04193.exists_field_card_three_pow_and_primitiveRoot`,
  `Papers.arxiv_2104_04193.primitiveRootEquivUnits`,
  `Papers.arxiv_2104_04193.sum_fin_pow_eq_sum_units`,
  `Papers.arxiv_2104_04193.sum_fin_pow_mul_eq_sum_units`,
  `Papers.arxiv_2104_04193.sum_fin_pow_two_mul_eq_sum_units_sq`,
  `Papers.arxiv_2104_04193.sum_units_eq_sum_sub_zero`:
  primitive $(3^m - 1)$-th root field witness and reindexing sums over $\mathbb{F}_{3^m}^\times$.
- `Papers.arxiv_2104_04193.coprime_three_pow_add_one_div_four_ternaryLen`,
  `Papers.arxiv_2104_04193.three_pow_add_one_div_four_mem_cyclotomicCoset_neg_delta2Odd`,
  `Papers.arxiv_2104_04193.coprime_delta2Odd_ternaryLen`:
  shared odd-$m$ coprimality and coset identities relating $\delta_2$ and $(3^m + 1)/4$.

## Source correspondence

- `Ternary_LCD_AMC.tex`:
  - Section 1 (lines 126–130): `cosetUnion`, `bchDefiningSet`, `genPolyOfDefiningSet`, `bchCode`,
    `finrank_bchCode`, `finrank_cyclicCodeOfGenPoly_genPolyOfDefiningSet`.
  - Section 4 (lines 480–775): shared defining-set / trace-code / weight-sum / LCD bridges.

## Formalization Notes

- None for these general definitions and bridges (see `TraceWeightBCH.lean` and `LCDBCH.lean`
  for Section 4 statement discrepancies).
-/

public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2104_04193

section DefiningSets

/-- The union $\bigcup_{s \in S} C_s \subseteq \mathbb{Z}/n\mathbb{Z}$ of $q$-cyclotomic cosets
modulo $n$. -/
def cosetUnion (n q : ℕ) (S : Finset (ZMod n)) : Finset (ZMod n) :=
  S.biUnion (ZMod.cyclotomicCoset n q)

/-- Definitional unfolding of `cosetUnion`. -/
lemma cosetUnion_def (n q : ℕ) (S : Finset (ZMod n)) :
    cosetUnion n q S = S.biUnion (ZMod.cyclotomicCoset n q) := by
  rfl

/-- Membership characterization for `cosetUnion`. -/
@[simp, grind =]
lemma mem_cosetUnion {n q : ℕ} {S : Finset (ZMod n)} {x : ZMod n} :
    x ∈ cosetUnion n q S ↔ ∃ s ∈ S, x ∈ ZMod.cyclotomicCoset n q s := by
  simp [cosetUnion_def]

/-- The **BCH defining set** $Z = \bigcup_{i = b + 1}^{b + \delta - 1} C_i \subseteq
\mathbb{Z}/n\mathbb{Z}$ of designed distance $\delta$ and offset $b$, defined directly via
`Coding.bchDefiningSet`. -/
def bchDefiningSet (n q δ : ℕ) (b : ℤ) : Finset (ZMod n) :=
  Coding.bchDefiningSet q n δ (b + 1)

/-- Definitional unfolding of `bchDefiningSet`. -/
lemma bchDefiningSet_def (n q δ : ℕ) (b : ℤ) :
    bchDefiningSet n q δ b = Coding.bchDefiningSet q n δ (b + 1) := by
  rfl

/-- Membership characterization for `bchDefiningSet`. -/
lemma mem_bchDefiningSet {n q δ : ℕ} {b : ℤ} {x : ZMod n} :
    x ∈ bchDefiningSet n q δ b ↔
      ∃ i : ℤ, b + 1 ≤ i ∧ i < b + (δ : ℤ) ∧ x ∈ ZMod.cyclotomicCoset n q (i : ZMod n) := by
  rw [bchDefiningSet_def, Coding.mem_bchDefiningSet]
  constructor
  · rintro ⟨k, hk, hxk⟩
    exact ⟨b + 1 + (k : ℤ), by omega, by omega, hxk⟩
  · rintro ⟨i, hi1, hi2, hxi⟩
    refine ⟨(i - (b + 1)).toNat, by omega, ?_⟩
    have hi_eq : b + 1 + (((i - (b + 1)).toNat : ℕ) : ℤ) = i := by omega
    rwa [hi_eq]

/-- Every $q$-cyclotomic coset generated by an integer $s \in [b + 1, b + \delta - 1]$ is contained
in `bchDefiningSet n q δ b`. -/
theorem cyclotomicCoset_subset_bchDefiningSet {n q δ : ℕ} {b s : ℤ}
    (hs1 : b + 1 ≤ s) (hs2 : s < b + (δ : ℤ)) :
    ZMod.cyclotomicCoset n q (s : ZMod n) ⊆ bchDefiningSet n q δ b := fun _ hx ↦
  mem_bchDefiningSet.mpr ⟨s, hs1, hs2, hx⟩

/-- A subset $Z \subseteq \mathbb{Z}/n\mathbb{Z}$ is **coset-closed** (under multiplication by $q$)
if $s \in Z$ implies $C_s \subseteq Z$. -/
def IsCosetClosed (n q : ℕ) (Z : Finset (ZMod n)) : Prop :=
  ∀ s ∈ Z, ZMod.cyclotomicCoset n q s ⊆ Z

/-- Definitional unfolding of `IsCosetClosed`. -/
lemma isCosetClosed_def (n q : ℕ) (Z : Finset (ZMod n)) :
    IsCosetClosed n q Z = ∀ s ∈ Z, ZMod.cyclotomicCoset n q s ⊆ Z := by
  rfl

/-- Every single $q$-cyclotomic coset is coset-closed. -/
theorem isCosetClosed_cyclotomicCoset {n q : ℕ} [NeZero n] (s : ZMod n) :
    IsCosetClosed n q (ZMod.cyclotomicCoset n q s) := fun _ hx ↦
  ZMod.cyclotomicCoset_subset_of_mem hx

/-- Every `cosetUnion` is coset-closed. -/
theorem isCosetClosed_cosetUnion {n q : ℕ} [NeZero n] (S : Finset (ZMod n)) :
    IsCosetClosed n q (cosetUnion n q S) := by
  intro x hx y hy
  rcases mem_cosetUnion.mp hx with ⟨s, hs, hxs⟩
  exact mem_cosetUnion.mpr ⟨s, hs, ZMod.cyclotomicCoset_subset_of_mem hxs hy⟩

/-- Every `bchDefiningSet` is coset-closed. -/
theorem isCosetClosed_bchDefiningSet {n q δ : ℕ} [NeZero n] (b : ℤ) :
    IsCosetClosed n q (bchDefiningSet n q δ b) :=
  isCosetClosed_cosetUnion _

/-- Union of two coset-closed sets is coset-closed. -/
theorem IsCosetClosed.union {n q : ℕ} {Z₁ Z₂ : Finset (ZMod n)}
    (h1 : IsCosetClosed n q Z₁) (h2 : IsCosetClosed n q Z₂) : IsCosetClosed n q (Z₁ ∪ Z₂) := by
  intro s hs x hx
  rcases Finset.mem_union.mp hs with hs1 | hs2
  · exact Finset.mem_union_left _ (h1 s hs1 hx)
  · exact Finset.mem_union_right _ (h2 s hs2 hx)

/-- `Finset.univ` is coset-closed. -/
theorem isCosetClosed_univ (n q : ℕ) [NeZero n] :
    IsCosetClosed n q (Finset.univ : Finset (ZMod n)) :=
  fun _ _ _ _ ↦ Finset.mem_univ _

/-- Set difference of coset-closed sets is coset-closed when $\gcd(q, n) = 1$. -/
theorem IsCosetClosed.sdiff {n q : ℕ} [NeZero n] (hcop : q.Coprime n)
    {Z₁ Z₂ : Finset (ZMod n)} (h1 : IsCosetClosed n q Z₁) (h2 : IsCosetClosed n q Z₂) :
    IsCosetClosed n q (Z₁ \ Z₂) := by
  intro s hs x hx
  rw [Finset.mem_sdiff] at hs ⊢
  refine ⟨h1 s hs.1 hx, fun hx2 ↦ hs.2 ?_⟩
  have hsx : s ∈ ZMod.cyclotomicCoset n q x := (ZMod.mem_cyclotomicCoset_comm hcop).mp hx
  exact h2 x hx2 hsx

/-- Negation image `Z.image (-·)` of a coset-closed set is coset-closed. -/
theorem IsCosetClosed.image_neg {n q : ℕ} [NeZero n] {Z : Finset (ZMod n)}
    (hZ : IsCosetClosed n q Z) : IsCosetClosed n q (Z.image (-·)) := by
  intro s hs x hx
  rw [Finset.mem_image] at hs ⊢
  rcases hs with ⟨t, ht, rfl⟩
  rw [ZMod.cyclotomicCoset_neg, Finset.mem_image] at hx
  rcases hx with ⟨y, hy, rfl⟩
  exact ⟨y, hZ t ht hy, rfl⟩

end DefiningSets

section GeneratorPolynomialAndBCH

/-- The **generator polynomial** over $F$ associated to a defining set
$Z \subseteq \mathbb{Z}/n\mathbb{Z}$ and a primitive $n$-th root of unity $\alpha \in E$, defined
as the product of distinct minimal polynomials $\mathrm{minpoly}_F(\alpha^{\widetilde{\gamma}})$
over $\gamma \in Z$. -/
def genPolyOfDefiningSet (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} (α : E) (Z : Finset (ZMod n)) : F[X] := by
  classical
  exact ∏ p ∈ Z.image (fun γ : ZMod n ↦ minpoly F (α ^ γ.val)), p

/-- Definitional unfolding of `genPolyOfDefiningSet`. -/
lemma genPolyOfDefiningSet_def (F : Type*) [Field F] [DecidableEq F[X]]
    {E : Type*} [Field E] [Algebra F E] {n : ℕ} (α : E) (Z : Finset (ZMod n)) :
    genPolyOfDefiningSet F α Z = ∏ p ∈ Z.image (fun γ : ZMod n ↦ minpoly F (α ^ γ.val)), p := by
  unfold genPolyOfDefiningSet
  convert rfl

/-- The **BCH code** $\mathcal{C}_{(q, n, \delta, b)} \le \mathbb{F}_q^n$ with designed distance
$\delta$ and offset $b$ attached to a primitive $n$-th root of unity $\alpha \in E$, defined
directly via `Coding.bchCode` for $n \neq 0$ (and `⊥` at $n = 0$). -/
def bchCode (F : Type*) [Field F] [Fintype F] (n : ℕ) {E : Type*} [Field E] [Algebra F E]
    (α : E) (δ : ℕ) (b : ℤ) : TauCeti.LinearCode F (Fin n) :=
  if h : n = 0 then ⊥
  else
    let _ : NeZero n := ⟨h⟩
    Coding.bchCode F n α δ (b + 1)

/-- Definitional unfolding of `bchCode`. -/
lemma bchCode_def (F : Type*) [Field F] [Fintype F] (n : ℕ) {E : Type*} [Field E] [Algebra F E]
    (α : E) (δ : ℕ) (b : ℤ) :
    bchCode F n α δ b =
      if h : n = 0 then ⊥
      else
        let _ : NeZero n := ⟨h⟩
        Coding.bchCode F n α δ (b + 1) := by
  rfl

/-- For `n ≠ 0`, `bchCode F n α δ b` equals `Coding.bchCode F n α δ (b + 1)`. -/
theorem bchCode_eq_coding_bchCode (F : Type*) [Field F] [Fintype F] (n : ℕ) [NeZero n]
    {E : Type*} [Field E] [Algebra F E] (α : E) (δ : ℕ) (b : ℤ) :
    bchCode F n α δ b = Coding.bchCode F n α δ (b + 1) := by
  simp [bchCode_def, NeZero.ne n]

/-- `genPolyOfDefiningSet F α Z` is always monic. -/
theorem monic_genPolyOfDefiningSet (F : Type*) [Field F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} (α : E) (Z : Finset (ZMod n)) :
    (genPolyOfDefiningSet F α Z).Monic := by
  classical
  unfold genPolyOfDefiningSet
  refine Polynomial.monic_prod_of_monic _ _ fun p hp ↦ ?_
  rw [Finset.mem_image] at hp
  rcases hp with ⟨γ, _, rfl⟩
  exact minpoly.monic (Algebra.IsAlgebraic.isAlgebraic _).isIntegral

/-- `genPolyOfDefiningSet F α ∅ = 1`. -/
@[simp]
theorem genPolyOfDefiningSet_empty (F : Type*) [Field F] {E : Type*} [Field E]
    [Algebra F E] {n : ℕ} (α : E) :
    genPolyOfDefiningSet F α (∅ : Finset (ZMod n)) = 1 := by
  classical
  unfold genPolyOfDefiningSet
  simp

/-- When $Z$ is coset-closed, `(genPolyOfDefiningSet F α Z).map (algebraMap F E)` splits as
$\prod_{i \in Z} (X - \alpha^{\widetilde{i}})$. -/
theorem map_genPolyOfDefiningSet (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {Z : Finset (ZMod n)}
    (hZ : IsCosetClosed n (Fintype.card F) Z) :
    (genPolyOfDefiningSet F α Z).map (algebraMap F E) =
      ∏ i ∈ Z, (Polynomial.X - Polynomial.C (α ^ i.val)) := by
  classical
  let φ : ZMod n → F[X] := fun γ ↦ minpoly F (α ^ γ.val)
  have hfib : ∏ i ∈ Z, (Polynomial.X - Polynomial.C (α ^ i.val)) =
      ∏ p ∈ Z.image φ, ∏ i ∈ Z with φ i = p, (Polynomial.X - Polynomial.C (α ^ i.val)) :=
    (Finset.prod_fiberwise_of_maps_to (fun _ hx ↦ Finset.mem_image_of_mem φ hx)
      (fun i ↦ Polynomial.X - Polynomial.C (α ^ i.val))).symm
  rw [hfib]
  unfold genPolyOfDefiningSet
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_image] at hp
  rcases hp with ⟨γ, hγZ, rfl⟩
  have hfiber_eq : (Z.filter (fun i ↦ φ i = φ γ)) = ZMod.cyclotomicCoset n (Fintype.card F) γ := by
    ext i
    rw [Finset.mem_filter]
    refine ⟨fun ⟨_, hi⟩ ↦ (ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset F hα).mp hi,
      fun hi ↦ ⟨hZ γ hγZ hi, (ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset F hα).mpr hi⟩⟩
  rw [hfiber_eq]
  exact ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset F hα γ

/-- For a coset-closed defining set $Z$, $\deg(\mathrm{genPolyOfDefiningSet}(Z)) = |Z|$. -/
theorem natDegree_genPolyOfDefiningSet (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {Z : Finset (ZMod n)}
    (hZ : IsCosetClosed n (Fintype.card F) Z) :
    (genPolyOfDefiningSet F α Z).natDegree = Z.card := by
  have hinj : Function.Injective (algebraMap F E) := RingHom.injective _
  rw [← Polynomial.natDegree_map_eq_of_injective hinj, map_genPolyOfDefiningSet F hα hZ,
    Polynomial.natDegree_prod_of_monic (s := Z) (f := fun i : ZMod n ↦ X - C (α ^ i.val))
      fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

/-- Root characterization in $E$ for `genPolyOfDefiningSet`: for a coset-closed defining set $Z$
and $i \in \mathbb{Z}/n\mathbb{Z}$, $\alpha^{\widetilde{i}}$ is a root of
`genPolyOfDefiningSet F α Z` if and only if $i \in Z$. -/
theorem aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {Z : Finset (ZMod n)}
    (hZ : IsCosetClosed n (Fintype.card F) Z) (i : ZMod n) :
    aeval (α ^ i.val) (genPolyOfDefiningSet F α Z) = 0 ↔ i ∈ Z := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, map_genPolyOfDefiningSet F hα hZ,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  constructor
  · rintro ⟨j, hj, hij⟩
    rwa [ZMod.pow_val_injective hα hij]
  · intro hi
    exact ⟨i, hi, rfl⟩

/-- Consecutive-exponent root criterion for `genPolyOfDefiningSet`: for integer exponent
$t \in \mathbb{Z}$, `aeval (α ^ t) (genPolyOfDefiningSet F α Z) = 0 ↔ (t : ZMod n) ∈ Z`. -/
theorem aeval_zpow_genPolyOfDefiningSet_eq_zero_iff (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {Z : Finset (ZMod n)}
    (hZ : IsCosetClosed n (Fintype.card F) Z) (t : ℤ) :
    aeval (α ^ t) (genPolyOfDefiningSet F α Z) = 0 ↔ (t : ZMod n) ∈ Z := by
  have hpow : α ^ t = α ^ ((t : ZMod n).val) := by
    have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
    have hdvd : (n : ℤ) ∣ t - ((t : ZMod n).val : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp (by simp)
    rcases hdvd with ⟨k, hk⟩
    have hz : t = ((t : ZMod n).val : ℤ) + (n : ℤ) * k := by omega
    conv_lhs => rw [hz, zpow_add₀ hα0, zpow_mul, zpow_natCast, zpow_natCast, hα.pow_eq_one,
      one_zpow, mul_one]
  rw [hpow]
  exact aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hα hZ (t : ZMod n)

/-- Over `Finset.univ`, `genPolyOfDefiningSet F α Finset.univ = X ^ n - 1`. -/
@[simp]
theorem genPolyOfDefiningSet_univ (F : Type*) [Field F] [Finite F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) :
    genPolyOfDefiningSet F α (Finset.univ : Finset (ZMod n)) = X ^ n - 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  apply Polynomial.map_injective (algebraMap F E) (RingHom.injective _)
  rw [map_genPolyOfDefiningSet F hα (isCosetClosed_univ n _), Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hdvd : (∏ i : ZMod n, (X - C (α ^ i.val))) ∣ (X ^ n - 1 : E[X]) := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ ↦ ?_
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C (fun x y h ↦ ZMod.pow_val_injective hα h) hij
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
        ← pow_mul, mul_comm i.val n, pow_mul, hα.pow_eq_one, one_pow, sub_self]
  have hmon1 : (∏ i : ZMod n, (X - C (α ^ i.val))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hmon2 : (X ^ n - 1 : E[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : E) (NeZero.ne n)
  have hdeg1 : (∏ i : ZMod n, (X - C (α ^ i.val))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ)
      (f := fun i : ZMod n ↦ X - C (α ^ i.val)) fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul, mul_one]
  have hdeg2 : (X ^ n - 1 : E[X]).natDegree = n := by
    rw [← C_1, natDegree_X_pow_sub_C]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon1 hmon2 hdvd (by omega)).symm

/-- Product factorization of `genPolyOfDefiningSet` on disjoint coset-closed sets. -/
theorem genPolyOfDefiningSet_mul_of_disjoint (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {Z₁ Z₂ : Finset (ZMod n)}
    (h1 : IsCosetClosed n (Fintype.card F) Z₁) (h2 : IsCosetClosed n (Fintype.card F) Z₂)
    (hdisj : Disjoint Z₁ Z₂) :
    genPolyOfDefiningSet F α Z₁ * genPolyOfDefiningSet F α Z₂ =
      genPolyOfDefiningSet F α (Z₁ ∪ Z₂) := by
  apply Polynomial.map_injective (algebraMap F E) (RingHom.injective _)
  rw [Polynomial.map_mul, map_genPolyOfDefiningSet F hα h1, map_genPolyOfDefiningSet F hα h2,
    map_genPolyOfDefiningSet F hα (h1.union h2), Finset.prod_union hdisj]

/-- Complementary factorization: for a coset-closed defining set $Z$ with $\gcd(|F|, n) = 1$,
`genPolyOfDefiningSet F α Z * genPolyOfDefiningSet F α (Finset.univ \ Z) = X ^ n - 1`. -/
theorem genPolyOfDefiningSet_mul_compl (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {Z : Finset (ZMod n)} (hZ : IsCosetClosed n (Fintype.card F) Z) :
    genPolyOfDefiningSet F α Z * genPolyOfDefiningSet F α (Finset.univ \ Z) = X ^ n - 1 := by
  have hcompl := (isCosetClosed_univ n (Fintype.card F)).sdiff hcop hZ
  rw [genPolyOfDefiningSet_mul_of_disjoint F hα hZ hcompl disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ Z), genPolyOfDefiningSet_univ F hα]

/-- For a coset-closed defining set $Z$ with $\gcd(|F|, n) = 1$,
`genPolyOfDefiningSet F α Z ∣ X ^ n - 1`. -/
theorem genPolyOfDefiningSet_dvd_X_pow_sub_one (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {Z : Finset (ZMod n)} (hZ : IsCosetClosed n (Fintype.card F) Z) :
    genPolyOfDefiningSet F α Z ∣ X ^ n - 1 :=
  ⟨genPolyOfDefiningSet F α (Finset.univ \ Z), (genPolyOfDefiningSet_mul_compl F hcop hα hZ).symm⟩

/-- Dimension of the cyclic code generated by `genPolyOfDefiningSet F α Z`:
$\dim(\langle g \rangle) = n - |Z|$. -/
theorem finrank_cyclicCodeOfGenPoly_genPolyOfDefiningSet (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {Z : Finset (ZMod n)} (hZ : IsCosetClosed n (Fintype.card F) Z) :
    Module.finrank F (TauCeti.cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α Z)) = n - Z.card := by
  rw [TauCeti.finrank_cyclicCodeOfGenPoly (genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα hZ),
    natDegree_genPolyOfDefiningSet F hα hZ]

/-- On a BCH defining set, `genPolyOfDefiningSet` agrees with `Coding.bchGenPoly`. -/
theorem genPolyOfDefiningSet_bchDefiningSet_eq_bchGenPoly (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (δ : ℕ) (b : ℤ) :
    genPolyOfDefiningSet F α (bchDefiningSet n (Fintype.card F) δ b) =
      Coding.bchGenPoly F n α δ (b + 1) := by
  apply Polynomial.map_injective (algebraMap F E) (RingHom.injective _)
  rw [map_genPolyOfDefiningSet F hα (isCosetClosed_bchDefiningSet b),
    Coding.map_bchGenPoly_eq_prod F hα δ (b + 1), bchDefiningSet_def]

/-- For a primitive $n$-th root of unity $\alpha$ in an algebraic extension $E / F$, `bchCode`
equals `TauCeti.cyclicCodeOfGenPoly` of `genPolyOfDefiningSet` on `bchDefiningSet`. -/
theorem bchCode_eq_cyclicCodeOfGenPoly (F : Type*) [Field F] [Fintype F] (n : ℕ) [NeZero n]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {α : E}
    (hα : IsPrimitiveRoot α n) (δ : ℕ) (b : ℤ) :
    bchCode F n α δ b =
      TauCeti.cyclicCodeOfGenPoly n
        (genPolyOfDefiningSet F α (bchDefiningSet n (Fintype.card F) δ b)) := by
  rw [bchCode_eq_coding_bchCode, Coding.bchCode_def,
    genPolyOfDefiningSet_bchDefiningSet_eq_bchGenPoly F hα]

/-- Dimension of the BCH code `bchCode F n α δ b` for a primitive $n$-th root of unity $\alpha$. -/
theorem finrank_bchCode (F : Type*) [Field F] [Fintype F] (n : ℕ) [NeZero n] {E : Type*} [Field E]
    [Algebra F E] {α : E} (hα : IsPrimitiveRoot α n) (δ : ℕ) (b : ℤ) :
    Module.finrank F (bchCode F n α δ b) = n - (bchDefiningSet n (Fintype.card F) δ b).card := by
  rw [bchCode_eq_coding_bchCode, bchDefiningSet_def]
  exact Coding.finrank_bchCode F hα δ (b + 1)

/-- BCH bound for `TauCeti.cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α Z)` whenever $Z$ contains
$b + 1, \dots, b + \delta - 1$ modulo $n$ and the code is nonzero. -/
theorem bch_le_hammingMinDist_genPolyOfDefiningSet (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {Z : Finset (ZMod n)} (hZ : IsCosetClosed n (Fintype.card F) Z)
    (hne_bot : TauCeti.cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α Z) ≠ ⊥)
    (b : ℤ) {δ : ℕ} (hδ : 1 ≤ δ)
    (hroots : ∀ j : ℕ, j < δ - 1 → ((b + 1 + (j : ℤ) : ℤ) : ZMod n) ∈ Z) :
    δ ≤ (TauCeti.cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α Z) :
      Set (Fin n → F)).hammingMinDist := by
  refine TauCeti.bch_le_hammingMinDist_cyclicCodeOfGenPoly hne_bot hα (b + 1) hδ ?_
  intro j hj
  rw [aeval_zpow_genPolyOfDefiningSet_eq_zero_iff F hα hZ]
  exact hroots j hj

/-- Reciprocal polynomial of `genPolyOfDefiningSet F α Z` equals `genPolyOfDefiningSet F α (-Z)`.
-/
theorem reciprocalPoly_genPolyOfDefiningSet (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {Z : Finset (ZMod n)} (hZ : IsCosetClosed n (Fintype.card F) Z) :
    reciprocalPoly (genPolyOfDefiningSet F α Z) =
      genPolyOfDefiningSet F α (Z.image (-·)) := by
  set g := genPolyOfDefiningSet F α Z
  set gneg := genPolyOfDefiningSet F α (Z.image (-·))
  have hg_dvd := genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα hZ
  have hrec_monic : (reciprocalPoly g).Monic := monic_reciprocalPoly_of_dvd_X_pow_sub_one hg_dvd
  have hgneg_monic : gneg.Monic := monic_genPolyOfDefiningSet F α _
  have hdeg_rec : (reciprocalPoly g).natDegree = Z.card := by
    rw [natDegree_reciprocalPoly_of_dvd_X_pow_sub_one hg_dvd,
      natDegree_genPolyOfDefiningSet F hα hZ]
  have hdeg_neg : gneg.natDegree = Z.card := by
    rw [natDegree_genPolyOfDefiningSet F hα hZ.image_neg,
      Finset.card_image_of_injective _ neg_injective]
  apply Polynomial.map_injective (algebraMap F E) (RingHom.injective _)
  rw [map_genPolyOfDefiningSet F hα hZ.image_neg]
  have hdvd : (∏ i ∈ Z.image (-·), (X - C (α ^ i.val))) ∣
      (reciprocalPoly g).map (algebraMap F E) := by
    refine Finset.prod_dvd_of_coprime ?_ fun i hi ↦ ?_
    · intro x _ y _ hxy
      exact Polynomial.pairwise_coprime_X_sub_C (fun a b h ↦ ZMod.pow_val_injective hα h) hxy
    · rw [Finset.mem_image] at hi
      rcases hi with ⟨k, hkZ, rfl⟩
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def,
        aeval_reciprocalPoly g (pow_ne_zero _ (hα.ne_zero (NeZero.ne n)))]
      have hinv : (α ^ (-k).val)⁻¹ = α ^ k.val := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_add]
        have hdvd_sum : n ∣ (-k).val + k.val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val, neg_add_cancel]
        rcases hdvd_sum with ⟨c, hc⟩
        rw [hc, pow_mul, hα.pow_eq_one, one_pow]
      rw [hinv, (aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hα hZ k).mpr hkZ, mul_zero]
  have hmon_prod : (∏ i ∈ Z.image (-·), (X - C (α ^ i.val))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hmon_rec_map : ((reciprocalPoly g).map (algebraMap F E)).Monic := hrec_monic.map _
  have hdeg_prod : (∏ i ∈ Z.image (-·), (X - C (α ^ i.val))).natDegree = Z.card := by
    rw [Polynomial.natDegree_prod_of_monic (s := Z.image (-·))
      (f := fun i : ZMod n ↦ X - C (α ^ i.val)) fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const,
      Finset.card_image_of_injective _ neg_injective, smul_eq_mul, mul_one]
  have hdeg_rec_map : ((reciprocalPoly g).map (algebraMap F E)).natDegree = Z.card := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _), hdeg_rec]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_prod hmon_rec_map hdvd (by omega)

/-- `genPolyOfDefiningSet F α Z` is self-reciprocal if and only if $Z$ is negation-invariant. -/
theorem isSelfReciprocal_genPolyOfDefiningSet_iff (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {Z : Finset (ZMod n)} (hZ : IsCosetClosed n (Fintype.card F) Z) :
    IsSelfReciprocal (genPolyOfDefiningSet F α Z) ↔ ∀ i ∈ Z, -i ∈ Z := by
  rw [isSelfReciprocal_iff, reciprocalPoly_genPolyOfDefiningSet F hcop hα hZ]
  constructor
  · intro heq i hi
    have hzero : aeval (α ^ (-i).val) (genPolyOfDefiningSet F α Z) = 0 := by
      rw [heq, aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hα hZ.image_neg]
      exact Finset.mem_image_of_mem _ hi
    exact (aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hα hZ (-i)).mp hzero
  · intro hneg
    have himg : Z.image (-·) = Z := Finset.eq_of_subset_of_card_le
      (fun _ hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩; exact hneg t ht)
      (by rw [Finset.card_image_of_injective _ neg_injective])
    rw [himg]

/-- **LCD criterion for defining-set cyclic codes**: when $\gcd(|F|, n) = 1$ and `IsUnit (n : F)`,
`(cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α Z)).IsLCD ↔ ∀ i ∈ Z, -i ∈ Z`. -/
theorem isLCD_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hn : IsUnit (n : F)) (hcop : (Fintype.card F).Coprime n)
    {α : E} (hα : IsPrimitiveRoot α n) {Z : Finset (ZMod n)}
    (hZ : IsCosetClosed n (Fintype.card F) Z) :
    (TauCeti.cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α Z)).IsLCD ↔ ∀ i ∈ Z, -i ∈ Z := by
  rw [isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocal hn
    (monic_genPolyOfDefiningSet F α Z) (genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα hZ)]
  exact isSelfReciprocal_genPolyOfDefiningSet_iff F hcop hα hZ

end GeneratorPolynomialAndBCH

section TraceCodeBridges

private lemma genPolyOfDefiningSet_eq_minpoly (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) (γ : ZMod n) :
    genPolyOfDefiningSet F α (ZMod.cyclotomicCoset n (Fintype.card F) γ) =
      minpoly F (α ^ γ.val) := by
  apply Polynomial.map_injective (algebraMap F E) (RingHom.injective _)
  rw [map_genPolyOfDefiningSet F hα (isCosetClosed_cyclotomicCoset γ),
    ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset F hα γ]

/-- A cyclic code with defining set $\mathbb{Z}/n\mathbb{Z} \setminus C_{-\gamma}$ coincides with
the single-generator trace evaluation code
`TauCeti.cyclicEvalCode n (α ^ γ.val) (Algebra.trace F E)`. -/
theorem cyclicEvalCode_trace_eq_genPolyOfDefiningSet_compl (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    {n : ℕ} [NeZero n] (hcop : (Fintype.card F).Coprime n) {α : E}
    (hα : IsPrimitiveRoot α n) (γ : ZMod n) :
    TauCeti.cyclicEvalCode n (α ^ γ.val) (Algebra.trace F E) =
      TauCeti.cyclicCodeOfGenPoly n
        (genPolyOfDefiningSet F α
          (Finset.univ \ ZMod.cyclotomicCoset n (Fintype.card F) (-γ))) := by
  have heval_dual :
      Submodule.euclideanDual (TauCeti.cyclicEvalCode n (α ^ γ.val) (Algebra.trace F E)) =
        TauCeti.cyclicCodeOfGenPoly n (minpoly F (α ^ γ.val)) :=
    TauCeti.euclideanDual_cyclicEvalCode (Algebra.trace_ne_zero F E)
  have hcoset_dual :
      Submodule.euclideanDual (TauCeti.cyclicCodeOfGenPoly n
          (genPolyOfDefiningSet F α
            (Finset.univ \ ZMod.cyclotomicCoset n (Fintype.card F) (-γ)))) =
        TauCeti.cyclicCodeOfGenPoly n (minpoly F (α ^ γ.val)) := by
    have hclosed : IsCosetClosed n (Fintype.card F)
        (Finset.univ \ ZMod.cyclotomicCoset n (Fintype.card F) (-γ)) :=
      (isCosetClosed_univ n _).sdiff hcop (isCosetClosed_cyclotomicCoset (-γ))
    have hmul := genPolyOfDefiningSet_mul_compl F hcop hα hclosed
    have hcompl_eq :
        Finset.univ \ (Finset.univ \ ZMod.cyclotomicCoset n (Fintype.card F) (-γ)) =
          ZMod.cyclotomicCoset n (Fintype.card F) (-γ) := by
      ext x; simp
    rw [hcompl_eq, mul_comm] at hmul
    rw [TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hmul,
      genPolyOfDefiningSet_eq_minpoly F hα (-γ)]
    have hmin_dvd : minpoly F (α ^ (-γ).val) ∣ X ^ n - 1 := by
      rw [← genPolyOfDefiningSet_eq_minpoly F hα (-γ)]
      exact genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα (isCosetClosed_cyclotomicCoset _)
    have hc0 : (minpoly F (α ^ (-γ).val)).coeff 0 ≠ 0 := by
      simpa only [coeff_zero_eq_eval_zero] using
        TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hmin_dvd
    have hrev_eq : (minpoly F (α ^ (-γ).val)).reverse =
        C ((minpoly F (α ^ (-γ).val)).coeff 0) * reciprocalPoly (minpoly F (α ^ (-γ).val)) := by
      rw [reciprocalPoly_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
    have hunit : C ((minpoly F (α ^ (-γ).val)).coeff 0) = C ((Units.mk0 _ hc0 : Fˣ) : F) := rfl
    rw [hrev_eq, hunit, TauCeti.cyclicCodeOfGenPoly_C_mul_unit n (Units.mk0 _ hc0),
      ← genPolyOfDefiningSet_eq_minpoly F hα (-γ),
      reciprocalPoly_genPolyOfDefiningSet F hcop hα (isCosetClosed_cyclotomicCoset (-γ))]
    have himg : (ZMod.cyclotomicCoset n (Fintype.card F) (-γ)).image (-·) =
        ZMod.cyclotomicCoset n (Fintype.card F) γ := by
      have := ZMod.cyclotomicCoset_neg n (Fintype.card F) (-γ)
      rw [neg_neg] at this; exact this.symm
    rw [himg, genPolyOfDefiningSet_eq_minpoly F hα γ]
  exact Submodule.euclideanDual_injective (heval_dual.trans hcoset_dual.symm)

/-- A cyclic code with defining set $\mathbb{Z}/n\mathbb{Z} \setminus (C_{-\gamma_1} \cup
C_{-\gamma_2})$ (for disjoint cosets $C_{\gamma_1}, C_{\gamma_2}$) coincides with the sum of
the two trace evaluation codes. -/
theorem cyclicEvalCode_trace_sup_eq_genPolyOfDefiningSet_compl (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    {n : ℕ} [NeZero n] (hcop : (Fintype.card F).Coprime n) {α : E}
    (hα : IsPrimitiveRoot α n) {γ₁ γ₂ : ZMod n}
    (hdisj : Disjoint (ZMod.cyclotomicCoset n (Fintype.card F) γ₁)
      (ZMod.cyclotomicCoset n (Fintype.card F) γ₂)) :
    TauCeti.cyclicEvalCode n (α ^ γ₁.val) (Algebra.trace F E) ⊔
        TauCeti.cyclicEvalCode n (α ^ γ₂.val) (Algebra.trace F E) =
      TauCeti.cyclicCodeOfGenPoly n
        (genPolyOfDefiningSet F α
          (Finset.univ \ (ZMod.cyclotomicCoset n (Fintype.card F) (-γ₁) ∪
            ZMod.cyclotomicCoset n (Fintype.card F) (-γ₂)))) := by
  have h1 := cyclicEvalCode_trace_eq_genPolyOfDefiningSet_compl F hcop hα γ₁
  have h2 := cyclicEvalCode_trace_eq_genPolyOfDefiningSet_compl F hcop hα γ₂
  apply Submodule.euclideanDual_injective
  rw [Submodule.euclideanDual_sup, h1, h2]
  have hdual_of_coset : ∀ S : Finset (ZMod n), IsCosetClosed n (Fintype.card F) S →
      Submodule.euclideanDual (TauCeti.cyclicCodeOfGenPoly n
          (genPolyOfDefiningSet F α (Finset.univ \ S))) =
        TauCeti.cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (S.image (-·))) := by
    intro S hS
    have hmul := genPolyOfDefiningSet_mul_compl F hcop hα ((isCosetClosed_univ n _).sdiff hcop hS)
    have hss : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
    rw [hss, mul_comm] at hmul
    rw [TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hmul]
    have hSdvd := genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα hS
    have hc0 : (genPolyOfDefiningSet F α S).coeff 0 ≠ 0 := by
      simpa only [coeff_zero_eq_eval_zero] using
        TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hSdvd
    have hrev_eq : (genPolyOfDefiningSet F α S).reverse =
        C ((genPolyOfDefiningSet F α S).coeff 0) *
          reciprocalPoly (genPolyOfDefiningSet F α S) := by
      rw [reciprocalPoly_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
    have hunit : C ((genPolyOfDefiningSet F α S).coeff 0) = C ((Units.mk0 _ hc0 : Fˣ) : F) := rfl
    rw [hrev_eq, hunit, TauCeti.cyclicCodeOfGenPoly_C_mul_unit n (Units.mk0 _ hc0),
      reciprocalPoly_genPolyOfDefiningSet F hcop hα hS]
  rw [hdual_of_coset _ (isCosetClosed_cyclotomicCoset (-γ₁)),
    hdual_of_coset _ (isCosetClosed_cyclotomicCoset (-γ₂)),
    hdual_of_coset _ ((isCosetClosed_cyclotomicCoset (-γ₁)).union
      (isCosetClosed_cyclotomicCoset (-γ₂)))]
  have himg1 : (ZMod.cyclotomicCoset n (Fintype.card F) (-γ₁)).image (-·) =
      ZMod.cyclotomicCoset n (Fintype.card F) γ₁ := by
    have := ZMod.cyclotomicCoset_neg n (Fintype.card F) (-γ₁)
    rw [neg_neg] at this; exact this.symm
  have himg2 : (ZMod.cyclotomicCoset n (Fintype.card F) (-γ₂)).image (-·) =
      ZMod.cyclotomicCoset n (Fintype.card F) γ₂ := by
    have := ZMod.cyclotomicCoset_neg n (Fintype.card F) (-γ₂)
    rw [neg_neg] at this; exact this.symm
  have himg12 : ((ZMod.cyclotomicCoset n (Fintype.card F) (-γ₁) ∪
      ZMod.cyclotomicCoset n (Fintype.card F) (-γ₂)).image (-·)) =
      ZMod.cyclotomicCoset n (Fintype.card F) γ₁ ∪ ZMod.cyclotomicCoset n (Fintype.card F) γ₂ := by
    rw [Finset.image_union, himg1, himg2]
  rw [himg1, himg2, himg12,
    ← genPolyOfDefiningSet_mul_of_disjoint F hα
      (isCosetClosed_cyclotomicCoset γ₁) (isCosetClosed_cyclotomicCoset γ₂) hdisj]
  have hcop_poly : IsCoprime
      (genPolyOfDefiningSet F α (ZMod.cyclotomicCoset n (Fintype.card F) γ₁))
      (genPolyOfDefiningSet F α (ZMod.cyclotomicCoset n (Fintype.card F) γ₂)) := by
    rw [genPolyOfDefiningSet_eq_minpoly F hα γ₁, genPolyOfDefiningSet_eq_minpoly F hα γ₂]
    have hir1 : Irreducible (minpoly F (α ^ γ₁.val)) :=
      minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    have hir2 : Irreducible (minpoly F (α ^ γ₂.val)) :=
      minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    have hne : minpoly F (α ^ γ₁.val) ≠ minpoly F (α ^ γ₂.val) := by
      intro heq
      have hmem := (ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset F hα).mp heq
      exact Finset.disjoint_left.mp hdisj (ZMod.self_mem_cyclotomicCoset _ _ _) hmem
    exact (hir1.isCoprime_or_dvd (minpoly F (α ^ γ₂.val))).resolve_right fun hdvd ↦ hne
      (Polynomial.eq_of_monic_of_associated
        (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic _).isIntegral)
        (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic _).isIntegral)
        ((hir2.dvd_iff.mp hdvd).resolve_left hir1.not_isUnit).symm)
  ext v
  simp only [Submodule.mem_inf, TauCeti.mem_cyclicCodeOfGenPoly]
  exact ⟨fun ⟨h1d, h2d⟩ ↦ hcop_poly.mul_dvd h1d h2d,
    fun hmul ↦ ⟨dvd_trans (dvd_mul_right _ _) hmul, dvd_trans (dvd_mul_left _ _) hmul⟩⟩

end TraceCodeBridges

section WeightSumsAndFieldWitness

private lemma sum_stdAddChar_mul_zmod_three (x : ZMod 3) :
    ∑ y : ZMod 3, ZMod.stdAddChar (y * x) = if x = 0 then (3 : ℂ) else 0 := by
  have hchar1 : (ZMod.stdAddChar (N := 3)) ≠ 1 := by
    simpa [AddChar.mulShift_one] using
      ZMod.isPrimitive_stdAddChar 3 (by decide : (1 : ZMod 3) ≠ 0)
  have hsum1 : ∑ y : ZMod 3, ZMod.stdAddChar y = 0 :=
    AddChar.sum_eq_zero_of_ne_one hchar1
  by_cases hx : x = 0
  · subst hx
    simp [ZMod.card]
  · have hswap : ∑ y : ZMod 3, ZMod.stdAddChar (y * x) = ∑ y : ZMod 3, ZMod.stdAddChar y :=
      Fintype.sum_equiv (Equiv.mulRight₀ x hx) _ _ fun _ ↦ rfl
    rw [hswap, hsum1, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Ternary Hamming weight character-sum formula: for any vector
$v : \mathrm{Fin}\,n \to \mathbb{F}_3$,
$3\, w_H(v) = 2n - \sum_{y \in \{1, 2\}} \sum_{i = 0}^{n - 1} \chi_3(y\, v_i)$. -/
theorem three_mul_hammingNorm_ternary {n : ℕ} (v : Fin n → ZMod 3) :
    (3 : ℂ) * (hammingNorm v : ℂ) =
      2 * (n : ℂ) - ∑ y ∈ ({1, 2} : Finset (ZMod 3)), ∑ i : Fin n, ZMod.stdAddChar (y * v i) := by
  have hzero : #{i : Fin n | v i = 0} + hammingNorm v = n := by
    classical
    dsimp [hammingNorm]
    have hpart := Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ v i = 0)
      (s := Finset.univ)
    simpa [Finset.card_univ, Fintype.card_fin] using hpart
  have hsum_zero : ∑ i : Fin n, (if v i = 0 then (3 : ℂ) else 0) =
      (3 : ℂ) * (#{i : Fin n | v i = 0} : ℂ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdouble :
      ∑ y : ZMod 3, ∑ i : Fin n, ZMod.stdAddChar (y * v i) =
        (n : ℂ) + ∑ y ∈ ({1, 2} : Finset (ZMod 3)), ∑ i : Fin n, ZMod.stdAddChar (y * v i) := by
    have huniv3 : (Finset.univ : Finset (ZMod 3)) = insert 0 ({1, 2} : Finset (ZMod 3)) := by
      decide
    rw [huniv3, Finset.sum_insert (by decide)]
    congr 1
    simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hswap :
      ∑ y : ZMod 3, ∑ i : Fin n, ZMod.stdAddChar (y * v i) =
        ∑ i : Fin n, (if v i = 0 then (3 : ℂ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ sum_stdAddChar_mul_zmod_three (v i)
  rw [hswap, hsum_zero] at hdouble
  have hn_eq : (#{i : Fin n | v i = 0} : ℂ) = (n : ℂ) - (hammingNorm v : ℂ) := by
    have := congrArg (Nat.cast (R := ℂ)) hzero
    push_cast at this
    linear_combination this
  rw [hn_eq] at hdouble
  linear_combination -hdouble

/-- For any finite extension $E / \mathbb{F}_3$, $y \in \mathbb{F}_3$, and $z \in E$,
`ZMod.stdAddChar (y * Algebra.trace (ZMod 3) E z) =
FiniteField.traceAddChar 3 E (algebraMap (ZMod 3) E y * z)`. -/
theorem stdAddChar_mul_trace_eq_traceAddChar (E : Type*) [Field E] [CharP E 3]
    [inst : Algebra (ZMod 3) E] (y : ZMod 3) (z : E) :
    ZMod.stdAddChar (y * Algebra.trace (ZMod 3) E z) =
      FiniteField.traceAddChar 3 E (algebraMap (ZMod 3) E y * z) := by
  have halg : inst = ZMod.algebra E 3 := by
    apply Algebra.algebra_ext
    intro r
    rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast]
  subst halg
  let _ : Algebra (ZMod 3) E := ZMod.algebra E 3
  rw [FiniteField.traceAddChar_apply]
  congr 1
  rw [← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def]

/-- Existence of a finite field $\mathbb{F}_{3^m}$ and a primitive $(3^m - 1)$-th root of unity
for every $m \ge 1$. -/
theorem exists_field_card_three_pow_and_primitiveRoot (m : ℕ) (hm : 0 < m) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 3)
      (_ : Algebra (ZMod 3) E),
      Fintype.card E = 3 ^ m ∧ ∃ α : E, IsPrimitiveRoot α (ternaryLen m) := by
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let E := GaloisField 3 m
  let _ : DecidableEq E := Classical.decEq E
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 3 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 m hm.ne']
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = ternaryLen m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard, ternaryLen_def]
  have hprim : IsPrimitiveRoot (g : E) (ternaryLen m) := by
    rw [← hord, IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    · rw [← Units.val_pow_eq_pow_val, ← Units.val_one, Units.val_inj] at hl
      exact orderOf_dvd_of_pow_eq_one hl
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hcard, (g : E), hprim⟩

/-- Equivalence `Fin n ≃ Eˣ` given by $i \mapsto \alpha^i$ when $\alpha \in E$ is a primitive
$n$-th root of unity and $|E| = n + 1$. -/
def primitiveRootEquivUnits {E : Type*} [Field E] [Fintype E] [DecidableEq E] {n : ℕ} [NeZero n]
    (hcard : Fintype.card E = n + 1) {α : E} (hα : IsPrimitiveRoot α n) : Fin n ≃ Eˣ :=
  Equiv.ofBijective (fun i : Fin n ↦ Units.mk0 α (hα.ne_zero (NeZero.ne n)) ^ i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ Fin.ext (hα.pow_inj i.isLt j.isLt (by
          simpa only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0] using hij)),
        by rw [Fintype.card_fin, Fintype.card_units, hcard, Nat.add_sub_cancel]⟩)

/-- Application formula for `primitiveRootEquivUnits`. -/
@[simp, grind =]
lemma primitiveRootEquivUnits_apply {E : Type*} [Field E] [Fintype E] [DecidableEq E] {n : ℕ}
    [NeZero n] (hcard : Fintype.card E = n + 1) {α : E} (hα : IsPrimitiveRoot α n) (i : Fin n) :
    (primitiveRootEquivUnits hcard hα i : E) = α ^ i.val := by
  rfl

/-- Sum over $i \in \mathrm{Fin}\,n$ of $f(\alpha^i)$ equals $\sum_{u \in E^\times} f(u)$ when
$\alpha$ is a primitive $n$-th root of unity in $E$ with $|E| = n + 1$. -/
theorem sum_fin_pow_eq_sum_units {E M : Type*} [Field E] [Fintype E] [DecidableEq E]
    [AddCommMonoid M] {n : ℕ} [NeZero n] (hcard : Fintype.card E = n + 1)
    {α : E} (hα : IsPrimitiveRoot α n) (f : E → M) :
    ∑ i : Fin n, f (α ^ i.val) = ∑ u : Eˣ, f (u : E) :=
  Fintype.sum_equiv (primitiveRootEquivUnits hcard hα) _ _ fun i ↦ by
    rw [primitiveRootEquivUnits_apply]

/-- When $\gcd(k, n) = 1$, $\sum_{i \in \mathrm{Fin}\,n} f((\alpha^k)^i) =
\sum_{u \in E^\times} f(u)$. -/
theorem sum_fin_pow_mul_eq_sum_units {E M : Type*} [Field E] [Fintype E] [DecidableEq E]
    [AddCommMonoid M] {n k : ℕ} [NeZero n] (hcard : Fintype.card E = n + 1)
    {α : E} (hα : IsPrimitiveRoot α n) (hk : k.Coprime n) (f : E → M) :
    ∑ i : Fin n, f ((α ^ k) ^ i.val) = ∑ u : Eˣ, f (u : E) := by
  have hk' : k.Coprime (Fintype.card E - 1) := by rwa [hcard, Nat.add_sub_cancel]
  calc ∑ i : Fin n, f ((α ^ k) ^ i.val)
      = ∑ i : Fin n, f ((α ^ i.val) ^ k) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm k i.val, pow_mul]
    _ = ∑ u : Eˣ, f ((u : E) ^ k) := sum_fin_pow_eq_sum_units hcard hα fun x ↦ f (x ^ k)
    _ = ∑ u : Eˣ, f (u : E) :=
        Fintype.sum_equiv (FiniteField.unitsPowEquiv hk') _ _ fun u ↦ by
          simp [FiniteField.unitsPowEquiv_apply]

/-- When $k = 2 r$ with $\gcd(r, n) = 1$, $\sum_{i \in \mathrm{Fin}\,n} f((\alpha^k)^i) =
\sum_{u \in E^\times} f(u^2)$. -/
theorem sum_fin_pow_two_mul_eq_sum_units_sq {E M : Type*} [Field E] [Fintype E] [DecidableEq E]
    [AddCommMonoid M] {n r : ℕ} [NeZero n] (hcard : Fintype.card E = n + 1)
    {α : E} (hα : IsPrimitiveRoot α n) (hr : r.Coprime n) (f : E → M) :
    ∑ i : Fin n, f ((α ^ (2 * r)) ^ i.val) = ∑ u : Eˣ, f ((u : E) ^ 2) := by
  have hr' : r.Coprime (Fintype.card E - 1) := by rwa [hcard, Nat.add_sub_cancel]
  calc ∑ i : Fin n, f ((α ^ (2 * r)) ^ i.val)
      = ∑ i : Fin n, f (((α ^ i.val) ^ r) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← pow_mul, ← pow_mul, ← pow_mul]
          congr 2; ring
    _ = ∑ u : Eˣ, f (((u : E) ^ r) ^ 2) :=
        sum_fin_pow_eq_sum_units hcard hα fun x ↦ f ((x ^ r) ^ 2)
    _ = ∑ u : Eˣ, f ((u : E) ^ 2) :=
        Fintype.sum_equiv (FiniteField.unitsPowEquiv hr') _ _ fun u ↦ by
          simp [FiniteField.unitsPowEquiv_apply]

/-- Splitting a sum over `E` into `f 0` and the sum over `Eˣ`:
`∑ u : Eˣ, f (u : E) = (∑ x : E, f x) - f 0`. -/
theorem sum_units_eq_sum_sub_zero {E M : Type*} [Field E] [Fintype E] [DecidableEq E]
    [AddCommGroup M] (f : E → M) :
    ∑ u : Eˣ, f (u : E) = (∑ x : E, f x) - f 0 := by
  have hsplit : ∑ x : E, f x = f 0 + ∑ u : Eˣ, f (u : E) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset E) f (Finset.mem_univ 0)]
    congr 1
    exact (Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.mem_erase.mp hx).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun u _ ↦ ⟨(u : E), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
      (fun _ _ ↦ rfl))
  rw [hsplit, add_sub_cancel_left]

end WeightSumsAndFieldWitness

section OddTernaryDelta2Arithmetic

private lemma three_pow_mod_eight_of_odd {m : ℕ} (hmo : Odd m) : 3 ^ m % 8 = 3 := by
  rcases hmo with ⟨k, rfl⟩
  have h9 : ∀ r : ℕ, 9 ^ r % 8 = 1 := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [pow_add, pow_one, pow_mul, show (3 : ℕ) ^ 2 = 9 from rfl, Nat.mul_mod, h9]

/-- For odd $m$, $4 \cdot \frac{3^m + 1}{4} = (3^m - 1) + 2$. -/
theorem four_mul_three_pow_add_one_div_four {m : ℕ} (hmo : Odd m) :
    4 * ((3 ^ m + 1) / 4) = ternaryLen m + 2 := by
  have h8 := three_pow_mod_eight_of_odd hmo
  have hpow := Nat.one_le_pow m 3 (by decide)
  rw [ternaryLen_def]
  omega

/-- For odd $m$, $\frac{3^m + 1}{4}$ is odd. -/
theorem odd_three_pow_add_one_div_four {m : ℕ} (hmo : Odd m) :
    Odd ((3 ^ m + 1) / 4) := by
  have h8 := three_pow_mod_eight_of_odd hmo
  rw [Nat.odd_iff]
  omega

/-- For odd $m$, $\gcd\left(\frac{3^m + 1}{4}, 3^m - 1\right) = 1$. -/
theorem coprime_three_pow_add_one_div_four_ternaryLen {m : ℕ} (hmo : Odd m) :
    Nat.Coprime ((3 ^ m + 1) / 4) (ternaryLen m) := by
  have h4 := four_mul_three_pow_add_one_div_four hmo
  have hodd := odd_three_pow_add_one_div_four hmo
  refine Nat.coprime_of_dvd' fun p hp hpd1 hpd2 ↦ ?_
  have hdvd2 : p ∣ 2 := by
    have hsub : 4 * ((3 ^ m + 1) / 4) - ternaryLen m = 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hpd1 4) hpd2
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd2).resolve_left hp.ne_one
  subst hp2
  exact absurd (even_iff_two_dvd.mpr hpd1) (Nat.not_even_iff_odd.mpr hodd)

/-- For odd $m \ge 3$, $9 \delta_2 + \frac{3^m + 1}{4} = 2 (3^m - 1)$. -/
theorem nine_mul_delta2Odd_add {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    9 * delta2Odd m + (3 ^ m + 1) / 4 = 2 * ternaryLen m := by
  have h4d := four_mul_delta2Odd_add hm3 hmo
  have h4k := four_mul_three_pow_add_one_div_four hmo
  have hm_eq : 9 * 3 ^ (m - 2) = 3 ^ m := by
    have hme : m = (m - 2) + 2 := by omega
    calc 9 * 3 ^ (m - 2) = 3 ^ (m - 2) * 3 ^ 2 := by ring
      _ = 3 ^ ((m - 2) + 2) := (pow_add 3 (m - 2) 2).symm
      _ = 3 ^ m := by rw [← hme]
  have hn := ternaryLen_add_one m
  omega

/-- For odd $m \ge 3$, $1 \le \frac{3^m + 1}{4} \le \delta_1$. -/
theorem one_le_three_pow_add_one_div_four_le_delta1 {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    1 ≤ (3 ^ m + 1) / 4 ∧ (3 ^ m + 1) / 4 ≤ delta1 m := by
  have h4 := four_mul_three_pow_add_one_div_four hmo
  have h2 := two_mul_delta1 m
  have hpow : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm3
  rw [ternaryLen_def] at h4 h2
  omega

/-- For odd $m \ge 3$, $\frac{3^m + 1}{4} \in C_{-\delta_2}$ modulo $n = 3^m - 1$. -/
theorem three_pow_add_one_div_four_mem_cyclotomicCoset_neg_delta2Odd {m : ℕ} (hm3 : 3 ≤ m)
    (hmo : Odd m) :
    (((3 ^ m + 1) / 4 : ℕ) : ZMod (ternaryLen m)) ∈
      ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m))) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [ZMod.mem_cyclotomicCoset]
  refine ⟨2, ?_⟩
  have hsum : ((((3 ^ m + 1) / 4 : ℕ) : ZMod (ternaryLen m)) +
      (delta2Odd m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ 2) = 0 := by
    calc ((((3 ^ m + 1) / 4 : ℕ) : ZMod (ternaryLen m)) +
          (delta2Odd m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ 2)
        = ((9 * delta2Odd m + (3 ^ m + 1) / 4 : ℕ) : ZMod (ternaryLen m)) := by push_cast; ring
      _ = ((2 * ternaryLen m : ℕ) : ZMod (ternaryLen m)) := by
          rw [nine_mul_delta2Odd_add hm3 hmo]
      _ = 0 := by push_cast; simp
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left hsum

/-- For odd $m \ge 3$, $\gcd(\delta_2, 3^m - 1) = 1$. -/
theorem coprime_delta2Odd_ternaryLen {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    Nat.Coprime (delta2Odd m) (ternaryLen m) := by
  have h9 := nine_mul_delta2Odd_add hm3 hmo
  have hcop := coprime_three_pow_add_one_div_four_ternaryLen hmo
  refine Nat.coprime_of_dvd' fun p _ hpd hpn ↦ ?_
  have hpk : p ∣ (3 ^ m + 1) / 4 := by
    have hsub : 2 * ternaryLen m - 9 * delta2Odd m = (3 ^ m + 1) / 4 :=
      Nat.sub_eq_of_eq_add' h9.symm
    rw [← hsub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hpn 2) (dvd_mul_of_dvd_right hpd 9)
  rw [← hcop.gcd_eq_one]
  exact Nat.dvd_gcd hpk hpn

end OddTernaryDelta2Arithmetic

end Papers.arxiv_2104_04193
