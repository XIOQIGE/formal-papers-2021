module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Yan, Junling Zhou, "Infinite
   Families of Linear Codes Supporting More t-Designs", arXiv:2106.10903,
   https://arxiv.org/abs/2106.10903, DOI: https://doi.org/10.1109/tit.2022.3156072. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Design.Supplementary
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2106_10903.PglStabilizer

/-!
# Shared Definitions and Elementary Symmetric Polynomial Block Families (`arXiv:2106.10903`)

This module defines the shared finite-field, unit-circle ($U_{q+1}$), and elementary symmetric
polynomial (ESP) block-set carriers and foundational algebraic APIs used across Sections 2–5 of
Qianqian Yan and Junling Zhou, *"Infinite Families of Linear Codes Supporting More $t$-Designs"*
(`arXiv:2106.10903`):

1. **Finite-field and unit-circle ($U_{q+1}$) infrastructure**:
   `instFintypeRootsOfUnity`, `one_le_of_card_eq_two_pow`, `charP_two_of_card_eq_two_pow`,
   `charP_two_ext_of_card_eq_two_pow`, `add_pow_two_pow`, `sum_pow_two_pow`, `unitVal_ne_zero`,
   `unitVal_injective`, `card_rootsOfUnity_card_add_one`, `unitVal_pow_eq_one`,
   `unitVal_pow_card_eq_inv`, `exists_rootsOfUnity_iff`, `exists_isPrimitiveRoot_card_add_one`,
   and `bchCoordEquiv`.
2. **Elementary symmetric polynomials (ESPs) and variant block families** (`Section 2`, Eqs.
   ``–``, ``, `Lemma 3.2`, and `Theorem 3.11`):
   `espEval`, `espShiftEval`, `symmPolyBlocks`, `espBlocks`, `espUBlocks`, `espBBlocks`,
   `espBarBBlocks`, `espZeroSixBlocks`, and `espZeroSevenBlocks`, together with Vieta's expansion,
   the shift expansion `espShiftEval_eq_sum` (Eq. ``), unit-circle reciprocal duality
   `espEval_card_sub_eq_mul_pow`, and `esymm_three_cons_eq_zero_of_espEval_two_eq_zero` /
   `espEval_three_insert_eq_zero_of_espEval_two_eq_zero` (`Lemma 3.2`).

## Source correspondence

* `main.tex`, Section 2 (lines 150–193, 288) and Section 3 (lines
  334–340, 554).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2106_10903

open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise
open Polynomial

/-! ### 1. Finite-Field Characteristic-2 and Unit-Circle $U_{q+1}$ API -/

/-- Scoped `Fintype` structure on `rootsOfUnity n E` over a finite field `E`. -/
noncomputable scoped instance instFintypeRootsOfUnity (n : ℕ) (E : Type*) [Field E] [Fintype E] :
    Fintype (rootsOfUnity n E) :=
  Fintype.ofFinite (rootsOfUnity n E)

/-- If $|K| = 2^k$ for a finite field $K$, then $1 \le k$. -/
theorem one_le_of_card_eq_two_pow {K : Type*} [Field K] [Fintype K] {k : ℕ}
    (hK : Fintype.card K = 2 ^ k) : 1 ≤ k := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  by_contra hk; obtain rfl : k = 0 := by omega
  simp at hK; omega

/-- If $|K| = 2^k$ for a finite field $K$, then $\mathrm{char}(K) = 2$. -/
theorem charP_two_of_card_eq_two_pow {K : Type*} [Field K] [Fintype K] {k : ℕ}
    (hK : Fintype.card K = 2 ^ k) : CharP K 2 := by
  let p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card K p
  have hdvd : p ∣ 2 ^ k := hK ▸ hn ▸ dvd_pow_self p n.ne_zero
  have hp2 : p = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp (Nat.Prime.dvd_of_dvd_pow hp hdvd)).resolve_left hp.ne_one
  exact hp2 ▸ inferInstance

/-- If $|F| = 2^m$ and $E$ is an $F$-algebra field, then $\mathrm{char}(E) = 2$. -/
theorem charP_two_ext_of_card_eq_two_pow {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m) : CharP E 2 := by
  have _ : CharP F 2 := charP_two_of_card_eq_two_pow hF
  exact (RingHom.charP_iff_charP (algebraMap F E) 2).mp inferInstance

/-- Freshman's dream $(a + b)^{2^k} = a^{2^k} + b^{2^k}$ in characteristic $2$. -/
theorem add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) (a b : R) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_sq', ← pow_mul, ← pow_mul, two_mul,
      CharTwo.add_self_eq_zero, zero_mul, add_zero]

/-- Finset-sum freshman's dream $(\sum_{i \in s} f(i))^{2^k} = \sum_{i \in s} f(i)^{2^k}$ in
characteristic $2$. -/
theorem sum_pow_two_pow {ι R : Type*} [CommRing R] [CharP R 2] (k : ℕ) (s : Finset ι)
    (f : ι → R) : (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, f i ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0))]
  | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_two_pow, ih, Finset.sum_insert ha]

/-- For $u \in U_n(E)$, its underlying field element is nonzero. -/
theorem unitVal_ne_zero {n : ℕ} {E : Type*} [Field E] (u : rootsOfUnity n E) :
    ((u : Eˣ) : E) ≠ 0 :=
  Units.ne_zero (u : Eˣ)

/-- For $u \in U_n(E)$, $u^n = 1$ in $E$. -/
@[simp]
theorem unitVal_pow_eq_one {n : ℕ} {E : Type*} [CommMonoid E] (u : rootsOfUnity n E) :
    (((u : Eˣ) : E)) ^ n = 1 := by
  exact_mod_cast (mem_rootsOfUnity n u.1).mp u.2

/-- Injectivity of coercion $U_n(E) \to E$. -/
theorem unitVal_injective {n : ℕ} {E : Type*} [CommMonoid E] :
    Function.Injective (fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E)) :=
  fun _ _ h ↦ Subtype.ext (Units.ext h)

@[simp]
theorem unitVal_eq_iff {n : ℕ} {E : Type*} [CommMonoid E] {u₁ u₂ : rootsOfUnity n E} :
    ((u₁ : Eˣ) : E) = ((u₂ : Eˣ) : E) ↔ u₁ = u₂ :=
  unitVal_injective.eq_iff

/-- For $u \in U_{q+1}(E)$, $u^q = u^{-1}$ in $E$. -/
theorem unitVal_pow_card_eq_inv {F E : Type*} [Fintype F] [Field E]
    (u : rootsOfUnity (Fintype.card F + 1) E) :
    (((u : Eˣ) : E)) ^ Fintype.card F = (((u : Eˣ) : E))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ, unitVal_pow_eq_one])

/-- An element $x \in E$ is the underlying field value of some $u \in U_n(E)$ iff $x \neq 0$ and
$x^n = 1$. -/
theorem exists_rootsOfUnity_iff {n : ℕ} {E : Type*} [Field E] {x : E} :
    (∃ u : rootsOfUnity n E, ((u : Eˣ) : E) = x) ↔ x ≠ 0 ∧ x ^ n = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨unitVal_ne_zero u, unitVal_pow_eq_one u⟩, fun ⟨hx0, hxn⟩ ↦ ?_⟩
  exact ⟨⟨Units.mk0 x hx0, (mem_rootsOfUnity n _).mpr (Units.ext (by simp [hxn]))⟩, rfl⟩

/-- For $|F| = 2^m$ and $|E| = (2^m)^2$, the unit circle $U_{|F|+1}(E)$ has cardinality $|F| + 1$.
-/
theorem card_rootsOfUnity_card_add_one {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    Fintype.card (rootsOfUnity (Fintype.card F + 1) E) = Fintype.card F + 1 := by
  classical
  have hq2 : 2 ≤ Fintype.card F := calc
    2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (one_le_of_card_eq_two_pow hF)
    _ = Fintype.card F := hF.symm
  have hq1 : 1 ≤ Fintype.card F := by omega
  have hsq1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  let _ : NeZero (Fintype.card F + 1) := ⟨Nat.succ_ne_zero _⟩
  let _ : NeZero (Fintype.card F - 1) := ⟨by omega⟩
  let φ : Eˣ →* Eˣ := powMonoidHom (Fintype.card F + 1)
  have hker : φ.ker = rootsOfUnity (Fintype.card F + 1) E :=
    (rootsOfUnity_eq_ker (M := E) (k := Fintype.card F + 1)).symm
  have hrange_le : φ.range ≤ rootsOfUnity (Fintype.card F - 1) E := by
    rintro _ ⟨u, rfl⟩
    rw [mem_rootsOfUnity, powMonoidHom_apply, ← pow_mul]
    have hmul : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card Eˣ := by
      rw [Fintype.card_units, hE, ← hF]; zify [hq1, hsq1]; ring
    rw [hmul, pow_card_eq_one]
  have hle₁ : Nat.card (rootsOfUnity (Fintype.card F + 1) E) ≤ Fintype.card F + 1 :=
    card_rootsOfUnity _ _
  have hle₂ : Nat.card φ.range ≤ Fintype.card F - 1 :=
    (Subgroup.card_le_of_le hrange_le).trans (card_rootsOfUnity _ _)
  have hprod : Nat.card (rootsOfUnity (Fintype.card F + 1) E) * Nat.card φ.range =
      (Fintype.card F + 1) * (Fintype.card F - 1) := by
    have h1 := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hker,
      Nat.card_eq_fintype_card (α := Eˣ), Fintype.card_units, hE, ← hF] at h1
    exact h1.trans (by zify [hq1, hsq1]; ring)
  rw [← Nat.card_eq_fintype_card]
  by_contra hne
  have hlt : Nat.card (rootsOfUnity (Fintype.card F + 1) E) ≤ Fintype.card F := by omega
  have hmul_le := Nat.mul_le_mul hlt hle₂
  have hsub_pos : 1 ≤ Fintype.card F - 1 := by omega
  nlinarith

/-- For $|F| = 2^m$ and $|E| = (2^m)^2$, there exists a primitive $(|F| + 1)$-st root of unity
$\beta \in U_{|F|+1}(E)$. -/
theorem exists_isPrimitiveRoot_card_add_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    ∃ β : rootsOfUnity (Fintype.card F + 1) E,
      IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1) := by
  let _ : NeZero (Fintype.card F + 1) := ⟨Nat.succ_ne_zero _⟩
  have hcyc : IsCyclic (rootsOfUnity (Fintype.card F + 1) E) := inferInstance
  obtain ⟨β, hβ_gen⟩ := hcyc.exists_generator
  have hord : orderOf β = Fintype.card F + 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hβ_gen, Nat.card_eq_fintype_card,
      card_rootsOfUnity_card_add_one hF hE]
  refine ⟨β, (IsPrimitiveRoot.iff_def (((β : Eˣ) : E)) (Fintype.card F + 1)).mpr
    ⟨unitVal_pow_eq_one β, ?_⟩⟩
  intro l hl
  have hβl : β ^ l = 1 := unitVal_injective (by simpa using hl)
  exact hord ▸ orderOf_dvd_of_pow_eq_one hβl

/-- Cyclic coordinate bijection $\mathrm{Fin}(|F| + 1) \simeq U_{|F|+1}(E)$ sending $i \mapsto
\beta^i$ for any primitive $(|F| + 1)$-st root of unity $\beta \in U_{|F|+1}(E)$. -/
noncomputable def bchCoordEquiv {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {β : rootsOfUnity (Fintype.card F + 1) E}
    (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1)) :
    Fin (Fintype.card F + 1) ≃ rootsOfUnity (Fintype.card F + 1) E :=
  Equiv.ofBijective (fun i : Fin (Fintype.card F + 1) ↦ β ^ (i : ℕ)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ Fin.ext (hβ.pow_inj i.isLt j.isLt ?_), ?_⟩
    · simpa using congrArg (fun u : rootsOfUnity (Fintype.card F + 1) E ↦ ((u : Eˣ) : E)) hij
    · rw [Fintype.card_fin, card_rootsOfUnity_card_add_one hF hE]

@[simp]
theorem bchCoordEquiv_apply {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {β : rootsOfUnity (Fintype.card F + 1) E}
    (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1))
    (i : Fin (Fintype.card F + 1)) :
    bchCoordEquiv hF hE hβ i = β ^ (i : ℕ) := by rfl

/-! ### 2. Elementary Symmetric Polynomials and Variant Block Families -/

/-- Evaluation $\sigma_{|B|, l}(B)$ of the degree-$l$ elementary symmetric polynomial on a finite
subset $B \subseteq U_n(E)$, defined via `Multiset.esymm`. -/
def espEval {n : ℕ} {E : Type*} [CommSemiring E] (l : ℕ)
    (B : Finset (rootsOfUnity n E)) : E :=
  (B.val.map fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E)).esymm l

theorem espEval_def {n : ℕ} {E : Type*} [CommSemiring E] (l : ℕ)
    (B : Finset (rootsOfUnity n E)) :
    espEval l B = (B.val.map fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E)).esymm l := by rfl

/-- Explicit subset-sum formula $\sigma_{|B|, l}(B) = \sum_{I \in \binom{B}{l}} \prod_{u \in I} u$
(`main.tex`, Section 2, line 151). -/
theorem espEval_eq_sum_powersetCard {n : ℕ} {E : Type*} [CommSemiring E] (l : ℕ)
    (B : Finset (rootsOfUnity n E)) :
    espEval l B = ∑ I ∈ B.powersetCard l, ∏ u ∈ I, ((u : Eˣ) : E) := by
  rw [espEval_def, Finset.esymm_map_val]

@[simp]
theorem espEval_zero {n : ℕ} {E : Type*} [CommSemiring E] (B : Finset (rootsOfUnity n E)) :
    espEval 0 B = 1 := by simp [espEval_def]

theorem espEval_of_card_lt {n : ℕ} {E : Type*} [CommSemiring E] {l : ℕ}
    {B : Finset (rootsOfUnity n E)} (h : B.card < l) : espEval l B = 0 := by
  rw [espEval_def, Multiset.esymm_of_card_lt]
  simpa using h

@[simp]
theorem espEval_card {n : ℕ} {E : Type*} [CommSemiring E] (B : Finset (rootsOfUnity n E)) :
    espEval B.card B = ∏ u ∈ B, ((u : Eˣ) : E) := by
  rw [espEval_eq_sum_powersetCard, Finset.powersetCard_self, Finset.sum_singleton]

theorem espEval_card_ne_zero {n : ℕ} {E : Type*} [Field E] (B : Finset (rootsOfUnity n E)) :
    espEval B.card B ≠ 0 := by
  rw [espEval_card]; exact Finset.prod_ne_zero_iff.mpr fun u _ ↦ unitVal_ne_zero u

theorem espEval_card_pow_eq_one {n : ℕ} {E : Type*} [CommSemiring E]
    (B : Finset (rootsOfUnity n E)) : (espEval B.card B) ^ n = 1 := by
  rw [espEval_card, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun u _ ↦ unitVal_pow_eq_one u

/-- Recursive insertion identity $\sigma_{k+1, l+1}(B \cup \{u\}) = \sigma_{k, l+1}(B) + u
\sigma_{k, l}(B)$ for $u \notin B$. -/
theorem espEval_insert {n : ℕ} {E : Type*} [CommSemiring E] [DecidableEq (rootsOfUnity n E)]
    (l : ℕ) {u : rootsOfUnity n E} {B : Finset (rootsOfUnity n E)} (hu : u ∉ B) :
    espEval (l + 1) (insert u B) =
      espEval (l + 1) B + ((u : Eˣ) : E) * espEval l B := by
  simp only [espEval_eq_sum_powersetCard, Finset.powersetCard_succ_insert hu]
  rw [Finset.sum_union (Finset.disjoint_iff_ne.mpr ?_)]
  · congr 1
    have hinj : Set.InjOn (insert u) (B.powersetCard l : Set (Finset (rootsOfUnity n E))) :=
      fun I₁ h₁ I₂ h₂ hEq ↦ by
        have hu₁ : u ∉ I₁ := fun hm ↦ hu ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp h₁)).1 hm)
        have hu₂ : u ∉ I₂ := fun hm ↦ hu ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp h₂)).1 hm)
        rw [← Finset.erase_insert hu₁, hEq, Finset.erase_insert hu₂]
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have huI : u ∉ I := fun hm ↦ hu ((Finset.mem_powersetCard.mp hI).1 hm)
    simp [Finset.prod_insert huI]
  · intro I₁ hI₁ I₂ hI₂ hEq
    have hu₁ : u ∉ I₁ := fun hm ↦ hu ((Finset.mem_powersetCard.mp hI₁).1 hm)
    rcases Finset.mem_image.mp hI₂ with ⟨J, _, rfl⟩
    exact hu₁ (hEq ▸ Finset.mem_insert_self u J)

/-- Erase-decomposition $\sigma_{k, l+1}(B) = \sigma_{k-1, l+1}(B \setminus \{u\}) + u \sigma_{k-1,
l}(B \setminus \{u\})$ for $u \in B$. -/
theorem espEval_eq_erase_add_mul {n : ℕ} {E : Type*} [CommSemiring E]
    [DecidableEq (rootsOfUnity n E)] (l : ℕ) {u : rootsOfUnity n E}
    {B : Finset (rootsOfUnity n E)} (hu : u ∈ B) :
    espEval (l + 1) B =
      espEval (l + 1) (B.erase u) + ((u : Eˣ) : E) * espEval l (B.erase u) := by
  conv_lhs => rw [← Finset.insert_erase hu]
  exact espEval_insert l (Finset.notMem_erase u B)

/-- Vieta's expansion $\prod_{u \in B} (x + u) = \sum_{l=0}^{|B|} x^{|B| - l} \sigma_{|B|, l}(B)$.
-/
theorem prod_add_eq_sum_espEval {n : ℕ} {E : Type*} [CommSemiring E] (x : E)
    (B : Finset (rootsOfUnity n E)) :
    ∏ u ∈ B, (x + ((u : Eˣ) : E)) =
      ∑ l ∈ Finset.range (B.card + 1), x ^ (B.card - l) * espEval l B := by
  let s : Multiset E := B.val.map fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E)
  have hpoly := congrArg (Polynomial.evalRingHom x) (Multiset.prod_X_add_C_eq_sum_esymm s)
  have hlhs : Polynomial.evalRingHom x (s.map fun r ↦ X + C r).prod =
      ∏ u ∈ B, (x + ((u : Eˣ) : E)) := by
    rw [Finset.prod_eq_multiset_prod]
    simp [s, Multiset.map_map]
  have hcard : s.card = B.card := by simp [s]
  rw [← hlhs, hpoly, map_sum, hcard]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, s, espEval_def, mul_comm]

/-- Unit-circle reciprocal identity $\sigma_{k, k - l}(B) = \sigma_{k, k}(B) \cdot
\sigma_{k, l}(B)^q$ for $B \subseteq U_{q+1}(E)$ with $|F| = 2^m$. -/
theorem espEval_card_sub_eq_mul_pow {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} {l : ℕ} (hl : l ≤ B.card) :
    espEval (B.card - l) B = espEval B.card B * (espEval l B) ^ Fintype.card F := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hpow : (espEval l B) ^ Fintype.card F =
      ∑ J ∈ B.powersetCard l, (∏ u ∈ J, ((u : Eˣ) : E)) ^ Fintype.card F := by
    have h2 := sum_pow_two_pow m (B.powersetCard l) (fun J ↦ ∏ u ∈ J, ((u : Eˣ) : E))
    rw [← hF] at h2
    rw [espEval_eq_sum_powersetCard, h2]
  rw [espEval_eq_sum_powersetCard, hpow, Finset.mul_sum]
  refine Finset.sum_bij (fun I _ ↦ B \ I) ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨hIB, hIc⟩ := Finset.mem_powersetCard.mp hI
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hIB, hIc]; omega⟩
  · intro I₁ hI₁ I₂ hI₂ hEq
    rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hI₁).1, hEq,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hI₂).1]
  · intro J hJ
    obtain ⟨hJB, hJc⟩ := Finset.mem_powersetCard.mp hJ
    exact ⟨B \ J, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,
      by rw [Finset.card_sdiff_of_subset hJB, hJc]⟩, Finset.sdiff_sdiff_eq_self hJB⟩
  · intro I hI
    have hIB := (Finset.mem_powersetCard.mp hI).1
    rw [espEval_card, ← Finset.prod_sdiff hIB, ← Finset.prod_pow]
    have hinv : ∏ u ∈ B \ I, (((u : Eˣ) : E)) ^ Fintype.card F =
        (∏ u ∈ B \ I, ((u : Eˣ) : E))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun u _ ↦ unitVal_pow_card_eq_inv u
    have hne : ∏ u ∈ B \ I, ((u : Eˣ) : E) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ unitVal_ne_zero u
    rw [hinv]
    calc ∏ u ∈ I, ((u : Eˣ) : E)
      _ = (∏ u ∈ I, ((u : Eˣ) : E)) *
            ((∏ u ∈ B \ I, ((u : Eˣ) : E)) * (∏ u ∈ B \ I, ((u : Eˣ) : E))⁻¹) := by
          rw [mul_inv_cancel₀ hne, mul_one]
      _ = ((∏ x ∈ B \ I, ((x : Eˣ) : E)) * ∏ x ∈ I, ((x : Eˣ) : E)) *
            (∏ u ∈ B \ I, ((u : Eˣ) : E))⁻¹ := by ring

/-- Lemma 3.2 (``, `main.tex`, lines 334–340): for $|F| = 2^m$ and
$B \in \binom{U_{q+1}}{5}$ with $\sigma_{5,2}(B) = 0$, one has $\sigma_{6,3}(B \uplus \{u\}) = 0$
for every $u \in U_{q+1}$. -/
theorem esymm_three_cons_eq_zero_of_espEval_two_eq_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB5 : B.card = 5)
    (hB2 : espEval 2 B = 0) (u : rootsOfUnity (Fintype.card F + 1) E) :
    ((u ::ₘ B.val).map fun x : rootsOfUnity (Fintype.card F + 1) E ↦ ((x : Eˣ) : E)).esymm 3 =
      0 := by
  have hcons :
      ((u ::ₘ B.val).map fun x : rootsOfUnity (Fintype.card F + 1) E ↦ ((x : Eˣ) : E)).esymm 3 =
        espEval 3 B + ((u : Eˣ) : E) * espEval 2 B := by
    classical
    simp only [Multiset.map_cons, espEval_def, Multiset.esymm, Multiset.powersetCard_cons,
      Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
      Multiset.prod_cons, Multiset.sum_map_mul_left]
  have hB3 : espEval 3 B = 0 := by
    have hrec := espEval_card_sub_eq_mul_pow hF (B := B) (l := 2) (by omega)
    have hq0 : Fintype.card F ≠ 0 := Fintype.card_ne_zero
    rw [hB5] at hrec
    simpa [hB2, zero_pow hq0] using hrec
  rw [hcons, hB3, hB2, mul_zero, add_zero]

/-- Set-union form of Lemma 3.2 (``): for $|F| = 2^m$, $B \in \binom{U_{q+1}}{5}$ with
$\sigma_{5,2}(B) = 0$, and $u \notin B$, $\sigma_{6,3}(B \cup \{u\}) = 0$. -/
theorem espEval_three_insert_eq_zero_of_espEval_two_eq_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB5 : B.card = 5)
    (hB2 : espEval 2 B = 0) {u : rootsOfUnity (Fintype.card F + 1) E} (hu : u ∉ B) :
    espEval 3 (insert u B) = 0 := by
  rw [espEval_def, Finset.insert_val_of_notMem hu]
  exact esymm_three_cons_eq_zero_of_espEval_two_eq_zero hF hB5 hB2 u

/-- Shifted elementary symmetric evaluation $\sigma_{|B|, l}(B - a)$ for $B \subseteq U_n(E)$ and
$a \in E$ (`main.tex`, Section 2, lines 172–174). -/
def espShiftEval {n : ℕ} {E : Type*} [CommRing E] (l : ℕ)
    (B : Finset (rootsOfUnity n E)) (a : E) : E :=
  (B.val.map fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E) - a).esymm l

theorem espShiftEval_def {n : ℕ} {E : Type*} [CommRing E] (l : ℕ)
    (B : Finset (rootsOfUnity n E)) (a : E) :
    espShiftEval l B a =
      (B.val.map fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E) - a).esymm l := by rfl

@[simp]
theorem espShiftEval_zero_shift {n : ℕ} {E : Type*} [CommRing E] (l : ℕ)
    (B : Finset (rootsOfUnity n E)) : espShiftEval l B 0 = espEval l B := by
  simp [espShiftEval_def, espEval_def]

/-- Equivalence between `espShiftEval` and `esymm` of the shifted `Finset` image
$\{b - a : b \in B\}$. -/
theorem espShiftEval_eq_esymm_image {n : ℕ} {E : Type*} [CommRing E] [DecidableEq E] (l : ℕ)
    (B : Finset (rootsOfUnity n E)) (a : E) :
    espShiftEval l B a =
      (B.image fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E) - a).val.esymm l := by
  have hinj : Function.Injective (fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E) - a) :=
    sub_left_injective.comp unitVal_injective
  rw [espShiftEval_def, ← Finset.image_val_of_injOn hinj.injOn]

private lemma multiset_esymm_sub_eq_sum {R : Type*} [CommRing R] (s : Multiset R) (a : R) :
    ∀ l : ℕ, (s.map (· - a)).esymm l =
      ∑ i ∈ Finset.range (l + 1),
        (-a) ^ (l - i) * ((s.card - i).choose (l - i) : R) * s.esymm i := by
  induction s using Multiset.induction_on with
  | empty =>
    intro l; cases l with
    | zero => simp
    | succ l =>
      rw [Multiset.map_zero, Multiset.esymm_of_card_lt (by simp)]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      cases i with
      | zero => simp [Nat.choose_zero_succ]
      | succ i => rw [Multiset.esymm_of_card_lt (s := (0 : Multiset R)) (by simp), mul_zero]
  | cons x t ih =>
    intro l; cases l with
    | zero => simp
    | succ l =>
      have hcons (m : Multiset R) (y : R) (k : ℕ) :
          (y ::ₘ m).esymm (k + 1) = m.esymm (k + 1) + y * m.esymm k := by
        classical
        simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
          Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]
      rw [Multiset.map_cons, hcons, ih (l + 1), ih l,
        Finset.sum_range_succ' _ (l + 1), Multiset.esymm_zero, mul_one, Multiset.card_cons]
      have hsplit :
          (x - a) * ∑ i ∈ Finset.range (l + 1),
              (-a) ^ (l - i) * ((t.card - i).choose (l - i) : R) * t.esymm i =
            (∑ i ∈ Finset.range (l + 1),
              (-a) ^ (l - i) * ((t.card - i).choose (l - i) : R) * (x * t.esymm i)) +
            (∑ i ∈ Finset.range (l + 1),
              (-a) ^ (l + 1 - i) * ((t.card - i).choose (l - i) : R) * t.esymm i) := by
        rw [sub_eq_add_neg, add_mul, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub : l + 1 - i = (l - i) + 1 := by omega
          rw [hsub, pow_succ]; ring
      have hsub_term :
          ∑ i ∈ Finset.range (l + 1),
              (-a) ^ (l + 1 - i) * ((t.card - i).choose (l - i) : R) * t.esymm i =
            (∑ k ∈ Finset.range l,
              (-a) ^ (l + 1 - (k + 1)) * ((t.card - (k + 1)).choose (l - (k + 1)) : R) *
                t.esymm (k + 1)) +
              (-a) ^ (l + 1) * (t.card.choose l : R) := by
        rw [Finset.sum_range_succ' _ l, Multiset.esymm_zero, mul_one]
        simp only [Nat.sub_zero]
      have hrhs :
          ∑ i ∈ Finset.range (l + 1 + 1),
              (-a) ^ (l + 1 - i) * (((t.card + 1) - i).choose (l + 1 - i) : R) *
                (x ::ₘ t).esymm i =
            (∑ k ∈ Finset.range (l + 1),
              (-a) ^ (l - k) * (((t.card + 1) - (k + 1)).choose (l - k) : R) *
                (x ::ₘ t).esymm (k + 1)) +
              (-a) ^ (l + 1) * ((t.card + 1).choose (l + 1) : R) := by
        rw [Finset.sum_range_succ' _ (l + 1), Multiset.esymm_zero, mul_one]
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [hsplit, hsub_term, hrhs]
      simp only [Nat.sub_zero]
      have hpad :
          ∑ k ∈ Finset.range l,
              (-a) ^ (l + 1 - (k + 1)) * ((t.card - (k + 1)).choose (l - (k + 1)) : R) *
                t.esymm (k + 1) =
          ∑ k ∈ Finset.range (l + 1),
              (if k < l then
                (-a) ^ (l - k) * ((t.card - (k + 1)).choose (l - (k + 1)) : R) * t.esymm (k + 1)
              else 0) := by
        rw [Finset.sum_range_succ]
        simp only [lt_irrefl, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkl : k < l := Finset.mem_range.mp hk
        simp only [hkl, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
      rw [hpad, Nat.choose_succ_succ t.card l, Nat.cast_add]
      have hsum_eq :
          (∑ k ∈ Finset.range (l + 1),
              (-a) ^ (l + 1 - (k + 1)) * ((t.card - (k + 1)).choose (l + 1 - (k + 1)) : R) *
                t.esymm (k + 1)) +
            (∑ i ∈ Finset.range (l + 1),
              (-a) ^ (l - i) * ((t.card - i).choose (l - i) : R) * (x * t.esymm i)) +
            (∑ k ∈ Finset.range (l + 1),
              if k < l then
                (-a) ^ (l - k) * ((t.card - (k + 1)).choose (l - (k + 1)) : R) * t.esymm (k + 1)
              else 0) =
          ∑ k ∈ Finset.range (l + 1),
            (-a) ^ (l - k) * (((t.card + 1) - (k + 1)).choose (l - k) : R) *
              (x ::ₘ t).esymm (k + 1) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, hcons t x k]
        by_cases hkt : k + 1 ≤ t.card
        · have hsub_card : t.card - k = (t.card - (k + 1)) + 1 := by omega
          by_cases hlt : k < l
          · have hsub_l : l - k = (l - (k + 1)) + 1 := by omega
            simp only [hlt, ↓reduceIte, hsub_card, hsub_l, Nat.choose_succ_succ, Nat.cast_add]
            ring
          · obtain rfl : k = l := by omega
            simp [hsub_card]
        · have hgt : t.card < k + 1 := by omega
          rw [Multiset.esymm_of_card_lt hgt]; simp
      linear_combination hsum_eq

/-- Eq. `` (`main.tex`, line 190): for any $B \subseteq U_n(E)$, $a \in E$, and $l \in
\mathbb{N}$,
$$\sigma_{|B|, l}(B - a) = \sum_{i = 0}^{l} (-a)^{l - i} \binom{|B| - i}{l - i} \sigma_{|B|,
i}(B).$$ -/
theorem espShiftEval_eq_sum {n : ℕ} {E : Type*} [CommRing E] (l : ℕ)
    (B : Finset (rootsOfUnity n E)) (a : E) :
    espShiftEval l B a =
      ∑ i ∈ Finset.range (l + 1),
        (-a) ^ (l - i) * ((B.card - i).choose (l - i) : E) * espEval i B := by
  have hcard : (B.val.map fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E)).card = B.card := by simp
  simpa [espShiftEval_def, espEval_def, Multiset.map_map, Function.comp_def, hcard] using
    multiset_esymm_sub_eq_sum (B.val.map fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E)) a l

/-- Block set $\mathcal{B}_{f, q+1}$ generated by a $k$-variable polynomial $f \in E[X_0, \dots,
X_{k-1}]$ (`main.tex`, Eq. ``, line 161). -/
noncomputable def symmPolyBlocks (F : Type*) [Fintype F] {E : Type*} [Field E] [Fintype E]
    (k : ℕ) (f : MvPolynomial (Fin k) E) :
    Finset (Finset (rootsOfUnity (Fintype.card F + 1) E)) := by
  classical
  exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard k).filter
    fun B ↦ ∀ emb : Fin k ↪ B,
      MvPolynomial.eval
        (fun i ↦ ((((emb i).1 : rootsOfUnity (Fintype.card F + 1) E) : Eˣ) : E)) f = 0

theorem symmPolyBlocks_def (F : Type*) [Fintype F] {E : Type*} [Field E] [Fintype E]
    (k : ℕ) (f : MvPolynomial (Fin k) E) :
    symmPolyBlocks F k f = by
      classical
      exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard k).filter
        fun B ↦ ∀ emb : Fin k ↪ B,
          MvPolynomial.eval
            (fun i ↦ ((((emb i).1 : rootsOfUnity (Fintype.card F + 1) E) : Eˣ) : E)) f = 0 := by
  rfl

/-- For a symmetric polynomial $f \in E[X_0, \dots, X_{k-1}]$, any two enumerations of a $k$-subset
$B$ evaluate $f$ to the same value. -/
theorem mvPolynomial_eval_emb_eq_of_isSymmetric {n k : ℕ} {E : Type*} [CommSemiring E]
    {f : MvPolynomial (Fin k) E} (hf : f.IsSymmetric)
    {B : Finset (rootsOfUnity n E)} (hB : B.card = k) (emb₁ emb₂ : Fin k ↪ B) :
    MvPolynomial.eval (fun i ↦ ((((emb₁ i).1 : rootsOfUnity n E) : Eˣ) : E)) f =
      MvPolynomial.eval (fun i ↦ ((((emb₂ i).1 : rootsOfUnity n E) : Eˣ) : E)) f := by
  classical
  have hcardB : Fintype.card B = k := by simp [hB]
  let e₁ : Fin k ≃ B := Equiv.ofBijective emb₁
    ((Fintype.bijective_iff_injective_and_card emb₁).mpr ⟨emb₁.injective, by simp [hcardB]⟩)
  let e₂ : Fin k ≃ B := Equiv.ofBijective emb₂
    ((Fintype.bijective_iff_injective_and_card emb₂).mpr ⟨emb₂.injective, by simp [hcardB]⟩)
  let σ : Equiv.Perm (Fin k) := e₁.trans e₂.symm
  have hcomp : (fun i ↦ ((((emb₁ i).1 : rootsOfUnity n E) : Eˣ) : E)) =
      (fun i ↦ ((((emb₂ i).1 : rootsOfUnity n E) : Eˣ) : E)) ∘ σ := by
    ext i
    have heq : emb₂ (σ i) = emb₁ i := by
      change e₂ (e₂.symm (e₁ i)) = e₁ i
      exact e₂.apply_symm_apply (e₁ i)
    simp [Function.comp_apply, heq]
  rw [hcomp, ← MvPolynomial.eval_rename, hf σ]

@[simp]
theorem mem_symmPolyBlocks_iff {F E : Type*} [Fintype F] [Field E] [Fintype E]
    {k : ℕ} {f : MvPolynomial (Fin k) E}
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ symmPolyBlocks F k f ↔
      B.card = k ∧ ∀ emb : Fin k ↪ B,
        MvPolynomial.eval
          (fun i ↦ ((((emb i).1 : rootsOfUnity (Fintype.card F + 1) E) : Eˣ) : E)) f = 0 := by
  classical
  simp [symmPolyBlocks_def]

/-- Block set $\mathcal{B}_{\sigma_{k,l}, q+1}$ produced by the ESP $\sigma_{k,l}$ (`main.tex`, Eq.
``, line 165). -/
noncomputable def espBlocks (F : Type*) [Fintype F] {E : Type*} [Field E] [Fintype E]
    (k l : ℕ) : Finset (Finset (rootsOfUnity (Fintype.card F + 1) E)) := by
  classical
  exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard k).filter
    fun B ↦ espEval l B = 0

theorem espBlocks_def (F : Type*) [Fintype F] {E : Type*} [Field E] [Fintype E] (k l : ℕ) :
    espBlocks F (E := E) k l = by
      classical
      exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard k).filter
        fun B ↦ espEval l B = 0 := by rfl

@[simp]
theorem mem_espBlocks_iff {F E : Type*} [Fintype F] [Field E] [Fintype E] {k l : ℕ}
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ espBlocks F k l ↔ B.card = k ∧ espEval l B = 0 := by
  classical
  simp [espBlocks_def]

/-- Evaluation of `MvPolynomial.esymm (Fin k) E l` along any enumeration of a $k$-subset $B$ equals
`espEval l B`. -/
theorem mvPolynomial_eval_esymm_emb {n k : ℕ} {E : Type*} [CommSemiring E] (l : ℕ)
    {B : Finset (rootsOfUnity n E)} (hBk : B.card = k) (emb : Fin k ↪ B) :
    MvPolynomial.eval
      (fun i ↦ ((((emb i).1 : rootsOfUnity n E) : Eˣ) : E))
      (MvPolynomial.esymm (Fin k) E l) = espEval l B := by
  classical
  have hcardB : Fintype.card B = k := by simp [hBk]
  let e : Fin k ≃ B := Equiv.ofBijective emb
    ((Fintype.bijective_iff_injective_and_card emb).mpr ⟨emb.injective, by simp [hcardB]⟩)
  rw [MvPolynomial.esymm_eq_multiset_esymm]
  have hmap : MvPolynomial.eval
      (fun i ↦ ((((emb i).1 : rootsOfUnity n E) : Eˣ) : E))
      (((Finset.univ : Finset (Fin k)).val.map MvPolynomial.X).esymm l) =
      ((Finset.univ : Finset (Fin k)).val.map
        (fun i ↦ ((((emb i).1 : rootsOfUnity n E) : Eˣ) : E))).esymm l := by
    simp only [Multiset.esymm, map_multiset_sum, Multiset.map_map, Function.comp_def,
      map_multiset_prod, Multiset.powersetCard_map, MvPolynomial.eval_X]
  rw [hmap, Finset.esymm_map_val, espEval_eq_sum_powersetCard]
  refine Finset.sum_bij
    (fun t _ ↦ t.map (e.toEmbedding.trans (Function.Embedding.subtype _))) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powersetCard] at ht ⊢
    refine ⟨fun u hu ↦ ?_, by simp [ht.2]⟩
    rcases Finset.mem_map.mp hu with ⟨i, _, rfl⟩
    exact (e i).2
  · intro _ _ _ _ hEq; exact Finset.map_injective _ hEq
  · intro I hI
    obtain ⟨hIB, hIl⟩ := Finset.mem_powersetCard.mp hI
    let t : Finset (Fin k) := Finset.univ.filter fun i ↦ (e i).1 ∈ I
    have hmapI : t.map (e.toEmbedding.trans (Function.Embedding.subtype _)) = I := by
      ext u
      simp only [t, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun hu ↦ ⟨e.symm ⟨u, hIB hu⟩, by simpa using hu, by simp⟩⟩
    exact ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by simpa using (congrArg Finset.card hmapI).trans hIl⟩, hmapI⟩
  · intro t _
    rw [Finset.prod_map]
    rfl

/-- Consistency between `symmPolyBlocks` at `MvPolynomial.esymm` and `espBlocks`. -/
theorem symmPolyBlocks_esymm_eq_espBlocks (F : Type*) [Fintype F] {E : Type*} [Field E]
    [Fintype E] (k l : ℕ) :
    symmPolyBlocks F k (MvPolynomial.esymm (Fin k) E l) = espBlocks F (E := E) k l := by
  classical
  ext B
  rw [mem_symmPolyBlocks_iff, mem_espBlocks_iff]
  refine and_congr_right fun hBk ↦ ?_
  have hcardB : Fintype.card B = k := by simp [hBk]
  obtain ⟨e₀⟩ := Fintype.truncEquivFinOfCardEq hcardB
  exact ⟨fun h ↦ mvPolynomial_eval_esymm_emb l hBk e₀.symm.toEmbedding ▸ h e₀.symm.toEmbedding,
    fun h emb ↦ (mvPolynomial_eval_esymm_emb l hBk emb).trans h⟩

/-- Block set $\mathcal{B}^u_{\sigma_{k,l}, q+1}$ produced by the $u$-variant of $\sigma_{k,l}$
(`main.tex`, Eq. ``, line 172). -/
noncomputable def espUBlocks (F : Type*) [Fintype F] {E : Type*} [Field E] [Fintype E]
    (k l : ℕ) : Finset (Finset (rootsOfUnity (Fintype.card F + 1) E)) := by
  classical
  exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard k).filter
    fun B ↦ ∃ a : rootsOfUnity (Fintype.card F + 1) E, espShiftEval l B (((a : Eˣ) : E)) = 0

theorem espUBlocks_def (F : Type*) [Fintype F] {E : Type*} [Field E] [Fintype E] (k l : ℕ) :
    espUBlocks F (E := E) k l = by
      classical
      exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard k).filter
        fun B ↦ ∃ a : rootsOfUnity (Fintype.card F + 1) E,
          espShiftEval l B (((a : Eˣ) : E)) = 0 := by rfl

@[simp]
theorem mem_espUBlocks_iff {F E : Type*} [Fintype F] [Field E] [Fintype E] {k l : ℕ}
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ espUBlocks F k l ↔
      B.card = k ∧
        ∃ a : rootsOfUnity (Fintype.card F + 1) E, espShiftEval l B (((a : Eˣ) : E)) = 0 := by
  classical
  simp [espUBlocks_def]

/-- Block set $\mathcal{B}^b_{\sigma_{k,l}, q+1}$ produced by the $b$-variant of $\sigma_{k,l}$
(`main.tex`, Eq. ``, line 179). -/
noncomputable def espBBlocks (F : Type*) [Fintype F] {E : Type*} [Field E] [Fintype E]
    (k l : ℕ) : Finset (Finset (rootsOfUnity (Fintype.card F + 1) E)) := by
  classical
  exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard k).filter
    fun B ↦ ∃ a ∈ B, espShiftEval l B (((a : Eˣ) : E)) = 0

theorem espBBlocks_def (F : Type*) [Fintype F] {E : Type*} [Field E] [Fintype E] (k l : ℕ) :
    espBBlocks F (E := E) k l = by
      classical
      exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard k).filter
        fun B ↦ ∃ a ∈ B, espShiftEval l B (((a : Eˣ) : E)) = 0 := by rfl

@[simp]
theorem mem_espBBlocks_iff {F E : Type*} [Fintype F] [Field E] [Fintype E] {k l : ℕ}
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ espBBlocks F k l ↔
      B.card = k ∧ ∃ a ∈ B, espShiftEval l B (((a : Eˣ) : E)) = 0 := by
  classical
  simp [espBBlocks_def]

theorem espBBlocks_subset_espUBlocks (F : Type*) [Fintype F] {E : Type*} [Field E] [Fintype E]
    (k l : ℕ) : espBBlocks F (E := E) k l ⊆ espUBlocks F (E := E) k l :=
  fun _ hB ↦ mem_espUBlocks_iff.mpr
    (let ⟨hk, a, _, ha⟩ := mem_espBBlocks_iff.mp hB; ⟨hk, a, ha⟩)

/-- Block set $\mathcal{B}^{\overline{b}}_{\sigma_{k,l}, q+1} = \mathcal{B}^u_{\sigma_{k,l}, q+1}
\setminus \mathcal{B}^b_{\sigma_{k,l}, q+1}$ (`main.tex`, Eq. ``, line 183). -/
noncomputable def espBarBBlocks (F : Type*) [Fintype F] {E : Type*} [Field E] [Fintype E]
    (k l : ℕ) : Finset (Finset (rootsOfUnity (Fintype.card F + 1) E)) := by
  classical
  exact espUBlocks F (E := E) k l \ espBBlocks F (E := E) k l

@[simp]
theorem mem_espBarBBlocks_iff {F E : Type*} [Fintype F] [Field E] [Fintype E] {k l : ℕ}
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ espBarBBlocks F k l ↔ B ∈ espUBlocks F k l ∧ B ∉ espBBlocks F k l := by
  classical
  change B ∈ espUBlocks F k l \ espBBlocks F k l ↔ _
  exact Finset.mem_sdiff

theorem espBarBBlocks_def (F : Type*) [Fintype F] {E : Type*} [Field E] [Fintype E]
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] (k l : ℕ) :
    espBarBBlocks F (E := E) k l = espUBlocks F (E := E) k l \ espBBlocks F (E := E) k l := by
  ext B; simp [mem_espBarBBlocks_iff]

/-- Block set $\mathcal{B}^0_{\sigma_{6,3}, q+1}$ (`main.tex`, Lemma 2.8, Eq. ``, line
289). -/
noncomputable def espZeroSixBlocks (F : Type*) [Fintype F] (E : Type*) [Field E] [Fintype E] :
    Finset (Finset (rootsOfUnity (Fintype.card F + 1) E)) := by
  classical
  exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard 6).filter
    fun B ↦ ∃ u ∈ B, espEval 2 (B.erase u) = 0

theorem espZeroSixBlocks_def (F : Type*) [Fintype F] (E : Type*) [Field E] [Fintype E] :
    espZeroSixBlocks F E = by
      classical
      exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard 6).filter
        fun B ↦ ∃ u ∈ B, espEval 2 (B.erase u) = 0 := by rfl

@[simp]
theorem mem_espZeroSixBlocks_iff {F E : Type*} [Fintype F] [Field E] [Fintype E]
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ espZeroSixBlocks F E ↔ B.card = 6 ∧ ∃ u ∈ B, espEval 2 (B.erase u) = 0 := by
  rw [espZeroSixBlocks_def]
  convert Finset.mem_filter.trans (and_congr_left' Finset.mem_powersetCard_univ)

/-- Block set $\mathcal{B}^0_{\sigma_{7,3}, q+1}$ (`main.tex`, Theorem 3.11, line 554). -/
noncomputable def espZeroSevenBlocks (F : Type*) [Fintype F] (E : Type*) [Field E] [Fintype E] :
    Finset (Finset (rootsOfUnity (Fintype.card F + 1) E)) := by
  classical
  exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard 7).filter
    fun B ↦ ∃ u₁ ∈ B, ∃ u₂ ∈ B, u₁ ≠ u₂ ∧ espEval 2 ((B.erase u₁).erase u₂) = 0

theorem espZeroSevenBlocks_def (F : Type*) [Fintype F] (E : Type*) [Field E] [Fintype E] :
    espZeroSevenBlocks F E = by
      classical
      exact ((Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).powersetCard 7).filter
        fun B ↦ ∃ u₁ ∈ B, ∃ u₂ ∈ B, u₁ ≠ u₂ ∧ espEval 2 ((B.erase u₁).erase u₂) = 0 := by rfl

@[simp]
theorem mem_espZeroSevenBlocks_iff {F E : Type*} [Fintype F] [Field E] [Fintype E]
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} :
    B ∈ espZeroSevenBlocks F E ↔
      B.card = 7 ∧ ∃ u₁ ∈ B, ∃ u₂ ∈ B, u₁ ≠ u₂ ∧ espEval 2 ((B.erase u₁).erase u₂) = 0 := by
  rw [espZeroSevenBlocks_def]
  convert Finset.mem_filter.trans (and_congr_left' Finset.mem_powersetCard_univ)

end Papers.arxiv_2106_10903
