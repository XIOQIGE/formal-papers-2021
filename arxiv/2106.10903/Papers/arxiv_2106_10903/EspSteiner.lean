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

public import Papers.arxiv_2106_10903.Defs

/-!
# Excluded-Set Geometry and the Steiner System $S(3, 5, q + 1)$ (`arXiv:2106.10903`, §2)

This module formalizes `charTwoSqrt`, denominator nonvanishing and excluded sets
$S_1(E_4), S(E_4) \subseteq U_{q+1}$, odd-$m$ nonvanishing of $\sigma_{5,2}$, and the even-$m$
Steiner system $S(3, 5, q + 1)$ for $|F| = 2^m$ and $|E| = (2^m)^2$.

## Source correspondence
* `main.tex`, Section 2, lines 200–226 (Eqs. ``–``
  and Lemmas ``, ``, ``).

## Formalization Notes
None in this module.
-/

public section

namespace Papers.arxiv_2106_10903

private abbrev USet (F E : Type*) [Fintype F] [CommMonoid E] :=
  rootsOfUnity (Fintype.card F + 1) E

/-! ### 1. Characteristic-2 Square Root on $E$ -/

/-- Inverse Frobenius square root $x \mapsto x^{2^{2m - 1}}$ on a monoid $E$. -/
def charTwoSqrt {E : Type*} [Monoid E] (m : ℕ) (x : E) : E := x ^ (2 ^ (2 * m - 1))
theorem charTwoSqrt_def {E : Type*} [Monoid E] (m : ℕ) (x : E) :
    charTwoSqrt m x = x ^ (2 ^ (2 * m - 1)) := by rfl

private lemma card_eq_two_pow_two_mul {E : Type*} [Fintype E] {m : ℕ}
    (hE : Fintype.card E = (2 ^ m) ^ 2) : Fintype.card E = 2 ^ (2 * m) := by
  rw [hE, ← pow_mul, mul_comm]
private lemma sq_inj_charTwo {E : Type*} [Field E] [CharP E 2] {x y : E} (h : x ^ 2 = y ^ 2) :
    x = y := by
  have hp := add_pow_two_pow 1 x y; simp only [pow_one] at hp
  exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero
    (by rw [hp, h, CharTwo.add_self_eq_zero] : (x + y) ^ 2 = 0))

/-- Over a finite field $E$ of cardinality $(2^m)^2$, `(charTwoSqrt m x) ^ 2 = x` for all $x$. -/
@[simp] theorem charTwoSqrt_sq {E : Type*} [Field E] [Fintype E] {m : ℕ}
    (hE : Fintype.card E = (2 ^ m) ^ 2) (x : E) : (charTwoSqrt m x) ^ 2 = x := by
  have hm : 1 ≤ 2 * m := one_le_of_card_eq_two_pow (card_eq_two_pow_two_mul hE)
  rw [charTwoSqrt_def, ← pow_mul, ← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega,
    ← card_eq_two_pow_two_mul hE, FiniteField.pow_card]

/-- Over a finite field $E$ of cardinality $(2^m)^2$, $y^2 = x \leftrightarrow y = \sqrt{x}$. -/
theorem sq_eq_iff_eq_charTwoSqrt {E : Type*} [Field E] [Fintype E] {m : ℕ}
    (hE : Fintype.card E = (2 ^ m) ^ 2) {x y : E} : y ^ 2 = x ↔ y = charTwoSqrt m x := by
  have _ : CharP E 2 := charP_two_of_card_eq_two_pow (card_eq_two_pow_two_mul hE)
  exact ⟨fun hy ↦ sq_inj_charTwo (hy.trans (charTwoSqrt_sq hE x).symm),
    fun hy ↦ hy ▸ charTwoSqrt_sq hE x⟩

/-- If $x \in E$ is a nonzero $n$-th root of unity, so is `charTwoSqrt m x`. -/
theorem charTwoSqrt_ne_zero_and_pow_eq_one {E : Type*} [Field E] (m : ℕ) {n : ℕ} {x : E}
    (hx0 : x ≠ 0) (hxn : x ^ n = 1) : charTwoSqrt m x ≠ 0 ∧ (charTwoSqrt m x) ^ n = 1 := by
  rw [charTwoSqrt_def]; exact ⟨pow_ne_zero _ hx0, by rw [pow_right_comm, hxn, one_pow]⟩

/-! ### 2. Denominator Nonvanishing and Excluded Sets $S_1(E_4)$ and $S(E_4)$ -/

private lemma mul_pow_card_div_mem_unitCircle {F E : Type*} [Fintype F] [Field E] [Fintype E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {c d : E} (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) = 1) (hd0 : d ≠ 0) :
    c * d ^ Fintype.card F / d ≠ 0 ∧ (c * d ^ Fintype.card F / d) ^ (Fintype.card F + 1) = 1 := by
  refine ⟨div_ne_zero (mul_ne_zero hc0 (pow_ne_zero _ hd0)) hd0, ?_⟩
  have hd_sq : d ^ (Fintype.card F ^ 2) = d := by
    rw [show Fintype.card F ^ 2 = Fintype.card E by rw [hF, hE], FiniteField.pow_card]
  rw [div_pow, mul_pow, hc1, one_mul, show (d ^ Fintype.card F) ^ (Fintype.card F + 1) =
    d ^ (Fintype.card F + 1) by rw [pow_add, pow_one, ← pow_mul, ← sq, hd_sq, mul_comm, ← pow_succ],
    div_self (pow_ne_zero _ hd0)]
private lemma prod_add_ne_zero_of_notMem {n : ℕ} {E : Type*} [Field E] [CharP E 2]
    {B : Finset (rootsOfUnity n E)} {u : rootsOfUnity n E} (hu : u ∉ B) :
    ∏ v ∈ B, ((u.1 : E) + (v.1 : E)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hv hsum ↦
    hu (unitVal_injective (CharTwo.add_eq_zero.mp hsum) ▸ hv)
private lemma espEval_one_singleton {n : ℕ} {E : Type*} [CommSemiring E]
    (u : rootsOfUnity n E) : espEval 1 ({u} : Finset (rootsOfUnity n E)) = (u.1 : E) := by
  rw [← Finset.card_singleton u, espEval_card, Finset.prod_singleton]

section FourSetNonvanishing
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] {m : ℕ}
private lemma espEval_three_add_mul_espEval_two_eq (hF : Fintype.card F = 2 ^ m)
    {E₄ : Finset (USet F E)} (hE₄ : E₄.card = 4) (u : USet F E) :
    espEval 3 E₄ + (u.1 : E) * espEval 2 E₄ =
      ((u.1 : E) * espEval 4 E₄) * (espEval 2 E₄ + (u.1 : E) * espEval 1 E₄) ^ Fintype.card F := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hrec3 : espEval 3 E₄ = espEval 4 E₄ * (espEval 1 E₄) ^ Fintype.card F := by
    simpa [hE₄] using espEval_card_sub_eq_mul_pow hF (B := E₄) (l := 1) (by omega)
  have hrec2 : espEval 2 E₄ = espEval 4 E₄ * (espEval 2 E₄) ^ Fintype.card F := by
    simpa [hE₄] using espEval_card_sub_eq_mul_pow hF (B := E₄) (l := 2) (by omega)
  have hpow := add_pow_two_pow m (espEval 2 E₄) ((u.1 : E) * espEval 1 E₄)
  rw [← hF, mul_pow, unitVal_pow_card_eq_inv u] at hpow; conv_lhs => rw [hrec3, hrec2]
  rw [hpow, show espEval 4 E₄ * espEval 1 E₄ ^ Fintype.card F =
    ((u.1 : E) * (u.1 : E)⁻¹) * (espEval 4 E₄ * espEval 1 E₄ ^ Fintype.card F) by
      rw [mul_inv_cancel₀ (unitVal_ne_zero u), one_mul]]; ring
private lemma espEval_three_add_sq_mul_espEval_one_ne_zero (hF : Fintype.card F = 2 ^ m)
    {E₄ : Finset (USet F E)} (hE₄ : E₄.card = 4) {u : USet F E} (hu : u ∈ E₄) :
    espEval 3 E₄ + (u.1 : E) ^ 2 * espEval 1 E₄ ≠ 0 := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hprod := prod_add_eq_sum_espEval (u.1 : E) (E₄.erase u)
  rw [Finset.card_erase_of_mem hu, hE₄] at hprod
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, espEval_zero,
    mul_one, Nat.reduceSub, pow_zero, pow_one, one_mul] at hprod
  rw [show espEval 3 E₄ + (u.1 : E) ^ 2 * espEval 1 E₄ =
      ∏ v ∈ E₄.erase u, ((u.1 : E) + (v.1 : E)) by
    rw [hprod, espEval_eq_erase_add_mul 0 hu, espEval_eq_erase_add_mul 2 hu, espEval_zero]; ring]
  exact prod_add_ne_zero_of_notMem (Finset.notMem_erase u E₄)

/-- For $|F| = 2^m$ and any $4$-subset $E_4 \subseteq U_{|F|+1}(E)$, $\sigma_{4,1}(E_4) \neq 0$. -/
theorem espEval_one_ne_zero_of_card_four (hF : Fintype.card F = 2 ^ m)
    {E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hE₄ : E₄.card = 4) :
    espEval 1 E₄ ≠ 0 := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < E₄.card); intro h1
  have hrec := espEval_card_sub_eq_mul_pow hF (B := E₄) (l := 1) (by omega)
  rw [hE₄, h1, zero_pow Fintype.card_ne_zero, mul_zero] at hrec
  exact espEval_three_add_sq_mul_espEval_one_ne_zero hF hE₄ hu
    (by rw [h1, hrec, mul_zero, add_zero])

/-- For $|F| = 2^m$, any $4$-subset $E_4 \subseteq U_{|F|+1}(E)$, and $u \in E_4$,
$\sigma_{4,2}(E_4) + u \sigma_{4,1}(E_4) \neq 0$. -/
theorem espEval_two_add_mul_espEval_one_ne_zero_of_mem (hF : Fintype.card F = 2 ^ m)
    {E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hE₄ : E₄.card = 4)
    {u : rootsOfUnity (Fintype.card F + 1) E} (hu : u ∈ E₄) :
    espEval 2 E₄ + ((u : Eˣ) : E) * espEval 1 E₄ ≠ 0 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF; intro h0
  have h32 := espEval_three_add_mul_espEval_two_eq hF hE₄ u
  rw [h0, zero_pow Fintype.card_ne_zero, mul_zero] at h32
  exact espEval_three_add_sq_mul_espEval_one_ne_zero hF hE₄ hu
    (by linear_combination h32 + (u.1 : E) * h0 - ((u.1 : E) * espEval 2 E₄) *
      (CharTwo.two_eq_zero : (2 : E) = 0))
end FourSetNonvanishing

/-- Field-element excluded set $S_1(E_4) \subseteq E$ (`main.tex`, Eq. ``). -/
noncomputable def espExcludedS1Field {n : ℕ} {E : Type*} [Field E] (m : ℕ)
    (E₄ : Finset (rootsOfUnity n E)) : Finset E := by
  classical
  exact insert (charTwoSqrt m (espEval 3 E₄ / espEval 1 E₄))
    (E₄.image fun u : rootsOfUnity n E ↦ (espEval 3 E₄ + ((u : Eˣ) : E) * espEval 2 E₄) /
      (espEval 2 E₄ + ((u : Eˣ) : E) * espEval 1 E₄))
theorem espExcludedS1Field_def {n : ℕ} {E : Type*} [Field E] [DecidableEq E] (m : ℕ)
    (E₄ : Finset (rootsOfUnity n E)) :
    espExcludedS1Field m E₄ = insert (charTwoSqrt m (espEval 3 E₄ / espEval 1 E₄))
      (E₄.image fun u : rootsOfUnity n E ↦ (espEval 3 E₄ + ((u : Eˣ) : E) * espEval 2 E₄) /
        (espEval 2 E₄ + ((u : Eˣ) : E) * espEval 1 E₄)) := by unfold espExcludedS1Field; congr!

/-- Unit-circle excluded set $S_1(E_4) \subseteq U_{|F|+1}(E)$ (`main.tex`, Eq. ``). -/
noncomputable def espExcludedS1 {F E : Type*} [Fintype F] [Field E] [Fintype E] (m : ℕ)
    (E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)) :
    Finset (rootsOfUnity (Fintype.card F + 1) E) := by
  classical exact Finset.univ.filter fun v ↦ ((v : Eˣ) : E) ∈ espExcludedS1Field m E₄
theorem espExcludedS1_def {F E : Type*} [Fintype F] [Field E] [Fintype E] (m : ℕ)
    (E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)) : espExcludedS1 m E₄ = by
  classical exact Finset.univ.filter fun v ↦ ((v : Eˣ) : E) ∈ espExcludedS1Field m E₄ := by rfl
@[simp] theorem mem_espExcludedS1_iff {F E : Type*} [Fintype F] [Field E] [Fintype E] {m : ℕ}
    {E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)}
    {v : rootsOfUnity (Fintype.card F + 1) E} :
    v ∈ espExcludedS1 m E₄ ↔ ((v : Eˣ) : E) ∈ espExcludedS1Field m E₄ := by
  classical simp [espExcludedS1_def]

/-- Total excluded set $S(E_4) = S_1(E_4) \cup E_4$ (`main.tex`, Eq. ``). -/
noncomputable def espExcludedS {F E : Type*} [Fintype F] [Field E] [Fintype E] (m : ℕ)
    (E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)) :
    Finset (rootsOfUnity (Fintype.card F + 1) E) := by classical exact espExcludedS1 m E₄ ∪ E₄
theorem espExcludedS_def {F E : Type*} [Fintype F] [Field E] [Fintype E]
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] (m : ℕ)
    (E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)) :
    espExcludedS m E₄ = espExcludedS1 m E₄ ∪ E₄ := by unfold espExcludedS; congr!
@[simp] theorem mem_espExcludedS_iff {F E : Type*} [Fintype F] [Field E] [Fintype E] {m : ℕ}
    {E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)}
    {v : rootsOfUnity (Fintype.card F + 1) E} :
    v ∈ espExcludedS m E₄ ↔ v ∈ espExcludedS1 m E₄ ∨ v ∈ E₄ := by
  classical change v ∈ espExcludedS1 m E₄ ∪ E₄ ↔ _; exact Finset.mem_union

section ExcludedSetAPI
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}

/-- Lemma 2.1(1a) (``): every element of $S_1(E_4)$ lies in $U_{|F|+1}(E)$. -/
theorem espExcludedS1Field_mem_unitCircle (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2)
    {E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hE₄ : E₄.card = 4)
    {x : E} (hx : x ∈ espExcludedS1Field m E₄) : x ≠ 0 ∧ x ^ (Fintype.card F + 1) = 1 := by
  classical
  have hs4_0 : espEval 4 E₄ ≠ 0 := hE₄ ▸ espEval_card_ne_zero E₄
  have hs4_1 : (espEval 4 E₄) ^ (Fintype.card F + 1) = 1 := hE₄ ▸ espEval_card_pow_eq_one E₄
  rw [espExcludedS1Field_def] at hx; rcases Finset.mem_insert.mp hx with rfl | hx_img
  · have hrec3 : espEval 3 E₄ = espEval 4 E₄ * (espEval 1 E₄) ^ Fintype.card F := by
      simpa [hE₄] using espEval_card_sub_eq_mul_pow hF (B := E₄) (l := 1) (by omega)
    have hdiv := mul_pow_card_div_mem_unitCircle hF hE hs4_0 hs4_1
      (espEval_one_ne_zero_of_card_four hF hE₄)
    rw [← hrec3] at hdiv; exact charTwoSqrt_ne_zero_and_pow_eq_one m hdiv.1 hdiv.2
  · rcases Finset.mem_image.mp hx_img with ⟨u, hu, rfl⟩
    rw [espEval_three_add_mul_espEval_two_eq hF hE₄ u]
    exact mul_pow_card_div_mem_unitCircle hF hE (mul_ne_zero (unitVal_ne_zero u) hs4_0)
      (by rw [mul_pow, unitVal_pow_eq_one u, hs4_1, one_mul])
      (espEval_two_add_mul_espEval_one_ne_zero_of_mem hF hE₄ hu)
private lemma espExcluded_disc_ne_zero [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) {E₄ : Finset (USet F E)} (hE₄ : E₄.card = 4)
    (hno : ∀ u₅ ∉ E₄, espEval 2 (insert u₅ E₄) ≠ 0) :
    (espEval 2 E₄) ^ 2 + espEval 1 E₄ * espEval 3 E₄ ≠ 0 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hs1_0 : espEval 1 E₄ ≠ 0 := espEval_one_ne_zero_of_card_four hF hE₄; intro hdisc
  have hsq : espEval 2 E₄ / espEval 1 E₄ = charTwoSqrt m (espEval 3 E₄ / espEval 1 E₄) :=
    (sq_eq_iff_eq_charTwoSqrt hE).mp <| by
      rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hs1_0) hs1_0]
      linear_combination espEval 1 E₄ * hdisc -
        (espEval 1 E₄ ^ 2 * espEval 3 E₄) * (CharTwo.two_eq_zero : (2 : E) = 0)
  have hmem_s1 : charTwoSqrt m (espEval 3 E₄ / espEval 1 E₄) ∈ espExcludedS1Field m E₄ := by
    classical rw [espExcludedS1Field_def]; exact Finset.mem_insert_self _ _
  obtain ⟨u₅, hu₅_val⟩ :=
    exists_rootsOfUnity_iff.mpr (hsq ▸ espExcludedS1Field_mem_unitCircle hF hE hE₄ hmem_s1)
  have hlin : espEval 2 E₄ + (u₅.1 : E) * espEval 1 E₄ = 0 := by
    rw [hu₅_val, div_mul_cancel₀ _ hs1_0, CharTwo.add_self_eq_zero]
  have hu₅ : u₅ ∉ E₄ := fun hm ↦ espEval_two_add_mul_espEval_one_ne_zero_of_mem hF hE₄ hm hlin
  exact hno u₅ hu₅ (by rw [espEval_insert 1 hu₅, hlin])

/-- Image of `espExcludedS1 m E₄` under coercion into $E$ equals `espExcludedS1Field m E₄`. -/
theorem image_espExcludedS1_eq [DecidableEq E] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2)
    {E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hE₄ : E₄.card = 4) :
    (espExcludedS1 m E₄).image (fun v : rootsOfUnity (Fintype.card F + 1) E ↦ ((v : Eˣ) : E)) =
      espExcludedS1Field m E₄ := by
  ext x; simp only [Finset.mem_image, mem_espExcludedS1_iff]
  refine ⟨fun ⟨_, hv, h⟩ ↦ h ▸ hv, fun hx ↦ ?_⟩
  obtain ⟨v, rfl⟩ := exists_rootsOfUnity_iff.mpr (espExcludedS1Field_mem_unitCircle hF hE hE₄ hx)
  exact ⟨v, hx, rfl⟩

/-- Lemma 2.1(1b) (``): under $\forall u_5 \notin E_4, \sigma_{5,2}(E_4 \cup \{u_5\})
\neq 0$, $|S_1(E_4)| = 5$. -/
theorem card_espExcludedS1 [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hE₄ : E₄.card = 4)
    (hno : ∀ u₅ ∉ E₄, espEval 2 (insert u₅ E₄) ≠ 0) : (espExcludedS1 m E₄).card = 5 := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have h20 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hdisc := espExcluded_disc_ne_zero hF hE hE₄ hno
  set s₁ := espEval 1 E₄; set s₂ := espEval 2 E₄; set s₃ := espEval 3 E₄
  let f : USet F E → E := fun u ↦ (s₃ + (u.1 : E) * s₂) / (s₂ + (u.1 : E) * s₁)
  have hf_inj : Set.InjOn f (E₄ : Set (USet F E)) := fun u hu v hv h ↦ by
    have hcr := (div_eq_div_iff (espEval_two_add_mul_espEval_one_ne_zero_of_mem hF hE₄ hu)
      (espEval_two_add_mul_espEval_one_ne_zero_of_mem hF hE₄ hv)).mp h
    have hm : ((u.1 : E) + (v.1 : E)) * (s₂ ^ 2 + s₁ * s₃) = 0 := by
      linear_combination hcr + ((v.1 : E) * s₂ ^ 2 + (u.1 : E) * s₁ * s₃) * h20
    exact unitVal_injective (CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hdisc))
  have hs0_notMem : charTwoSqrt m (s₃ / s₁) ∉ E₄.image f := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨u, hu, hfu⟩
    have hsq := congrArg (· ^ 2)
      ((div_eq_iff (espEval_two_add_mul_espEval_one_ne_zero_of_mem hF hE₄ hu)).mp hfu)
    have hp1 := add_pow_two_pow 1 s₃ ((u.1 : E) * s₂)
    have hp2 := add_pow_two_pow 1 s₂ ((u.1 : E) * s₁); simp only [pow_one, mul_pow] at hp1 hp2
    rw [mul_pow, charTwoSqrt_sq hE, hp1, hp2, div_mul_eq_mul_div,
      eq_div_iff (espEval_one_ne_zero_of_card_four hF hE₄)] at hsq
    have hp0 : (s₃ + (u.1 : E) ^ 2 * s₁) * (s₂ ^ 2 + s₁ * s₃) = 0 := by
      linear_combination -hsq + (s₁ * s₃ ^ 2 + (u.1 : E) ^ 2 * s₁ * s₂ ^ 2) * h20
    exact espEval_three_add_sq_mul_espEval_one_ne_zero hF hE₄ hu
      ((mul_eq_zero.mp hp0).resolve_right hdisc)
  rw [← Finset.card_image_of_injective (espExcludedS1 m E₄) unitVal_injective,
    image_espExcludedS1_eq hF hE hE₄, espExcludedS1Field_def,
    Finset.card_insert_of_notMem hs0_notMem, Finset.card_image_of_injOn hf_inj, hE₄]
/-- For any $4$-subset $E_4 \subseteq U_{|F|+1}(E)$, $S_1(E_4)$ and $E_4$ are disjoint. -/
theorem disjoint_espExcludedS1 (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hE₄ : E₄.card = 4) :
    Disjoint (espExcludedS1 m E₄) E₄ := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have h20 : (2 : E) = 0 := CharTwo.two_eq_zero; rw [Finset.disjoint_left]; intro v hv1 hv4
  rw [mem_espExcludedS1_iff, espExcludedS1Field_def] at hv1
  rcases Finset.mem_insert.mp hv1 with hv_sqrt | hv_img
  · have hsq : espEval 3 E₄ = (v.1 : E) ^ 2 * espEval 1 E₄ := (div_eq_iff
      (espEval_one_ne_zero_of_card_four hF hE₄)).mp ((sq_eq_iff_eq_charTwoSqrt hE).mpr hv_sqrt).symm
    exact espEval_three_add_sq_mul_espEval_one_ne_zero hF hE₄ hv4
      (by rw [hsq, CharTwo.add_self_eq_zero])
  · rcases Finset.mem_image.mp hv_img with ⟨u, hu, huv⟩
    have hlin := (div_eq_iff (espEval_two_add_mul_espEval_one_ne_zero_of_mem hF hE₄ hu)).mp huv
    by_cases heq : u = v
    · subst heq; exact espEval_three_add_sq_mul_espEval_one_ne_zero hF hE₄ hu
        (by linear_combination hlin + ((u.1 : E) ^ 2 * espEval 1 E₄) * h20)
    · let E₂ := (E₄.erase u).erase v
      have hv_er : v ∈ E₄.erase u := Finset.mem_erase.mpr ⟨Ne.symm heq, hv4⟩
      have hcard2 : E₂.card = 2 := by
        rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem hu, hE₄]
      rw [espEval_eq_erase_add_mul 2 hu, espEval_eq_erase_add_mul 1 hu,
        espEval_eq_erase_add_mul 0 hu, espEval_eq_erase_add_mul 2 hv_er,
        espEval_eq_erase_add_mul 1 hv_er, espEval_eq_erase_add_mul 0 hv_er,
        espEval_of_card_lt (by omega : E₂.card < 3)] at hlin; simp only [espEval_zero] at hlin
      have hprod0 : ((u.1 : E) + (v.1 : E)) ^ 2 * espEval 1 E₂ = 0 := by
        dsimp only [E₂] at hlin ⊢; linear_combination hlin + (-(u.1 : E) * espEval 2 E₂ +
          (u.1 : E) * (v.1 : E) * espEval 1 E₂ + (v.1 : E) ^ 2 * espEval 1 E₂ +
          (u.1 : E) * (v.1 : E) ^ 2) * h20
      obtain ⟨w, z, hwz, hE₂_eq⟩ := Finset.card_eq_two.mp hcard2
      have hr1_ne : espEval 1 E₂ ≠ 0 := by
        rw [hE₂_eq, espEval_insert 0 (Finset.notMem_singleton.mpr hwz),
          espEval_one_singleton, espEval_zero]
        exact fun h0 ↦ hwz (unitVal_injective (CharTwo.add_eq_zero.mp (by linear_combination h0)))
      exact heq (unitVal_injective (CharTwo.add_eq_zero.mp
        (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hprod0).resolve_right hr1_ne))))
/-- Lemma 2.1(1c) (``): under $\forall u_5 \notin E_4, \sigma_{5,2}(E_4 \cup \{u_5\})
\neq 0$, $|S(E_4)| = 9$. -/
theorem card_espExcludedS [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hE₄ : E₄.card = 4)
    (hno : ∀ u₅ ∉ E₄, espEval 2 (insert u₅ E₄) ≠ 0) : (espExcludedS m E₄).card = 9 := by
  rw [espExcludedS_def, Finset.card_union_of_disjoint (disjoint_espExcludedS1 hF hE hE₄),
    card_espExcludedS1 hF hE hE₄ hno, hE₄]
/-- For $B \subseteq U_{|F|+1}(E)$ of size $5$ with $\sigma_{5,2}(B) \neq 0$, the ratio
$\sigma_{5,3}(B) / \sigma_{5,2}(B)$ is a nonzero $(|F| + 1)$-st root of unity in $E$. -/
theorem div_espEval_three_two_mem_unitCircle (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB : B.card = 5)
    (hB2 : espEval 2 B ≠ 0) :
    espEval 3 B / espEval 2 B ≠ 0 ∧ (espEval 3 B / espEval 2 B) ^ (Fintype.card F + 1) = 1 := by
  have hrec := espEval_card_sub_eq_mul_pow hF (B := B) (l := 2) (by omega)
  rw [hB] at hrec; rw [hrec]
  exact mul_pow_card_div_mem_unitCircle hF hE (hB ▸ espEval_card_ne_zero B)
    (hB ▸ espEval_card_pow_eq_one B) hB2
/-- Lemma 2.1(3) (``): for $u_5 \in U_{|F|+1}(E) \setminus E_4$,
$\sigma_{5,3}(E_4 \cup \{u_5\}) / \sigma_{5,2}(E_4 \cup \{u_5\}) \in E_4 \cup \{u_5\}$ iff
$u_5 \in S_1(E_4)$. -/
theorem div_espEval_three_two_mem_insert_iff_mem_espExcludedS1
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] [DecidableEq E]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hE₄ : E₄.card = 4)
    (hno : ∀ v ∉ E₄, espEval 2 (insert v E₄) ≠ 0)
    {u₅ : rootsOfUnity (Fintype.card F + 1) E} (hu₅ : u₅ ∉ E₄) :
    espEval 3 (insert u₅ E₄) / espEval 2 (insert u₅ E₄) ∈
        (insert u₅ E₄).image (fun v : rootsOfUnity (Fintype.card F + 1) E ↦ ((v : Eˣ) : E)) ↔
      u₅ ∈ espExcludedS1 m E₄ := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have h20 : (2 : E) = 0 := CharTwo.two_eq_zero
  rw [Finset.image_insert, Finset.mem_insert, mem_espExcludedS1_iff, espExcludedS1Field_def,
    Finset.mem_insert]; refine or_congr ?_ ?_
  · rw [div_eq_iff (hno u₅ hu₅), espEval_insert 2 hu₅, espEval_insert 1 hu₅,
      ← sq_eq_iff_eq_charTwoSqrt hE, eq_div_iff (espEval_one_ne_zero_of_card_four hF hE₄)]
    simp only [Nat.reduceAdd]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  · simp only [Finset.mem_image]; refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
    rw [eq_comm, div_eq_iff (hno u₅ hu₅),
      div_eq_iff (espEval_two_add_mul_espEval_one_ne_zero_of_mem hF hE₄ hu),
      espEval_insert 2 hu₅, espEval_insert 1 hu₅]; simp only [Nat.reduceAdd]
    exact ⟨fun h ↦ by linear_combination h + ((u.1 : E) - (u₅.1 : E)) * espEval 2 E₄ * h20,
      fun h ↦ by linear_combination h - ((u.1 : E) - (u₅.1 : E)) * espEval 2 E₄ * h20⟩

private lemma notMem_espExcludedS_aux [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) {E₃ E₄ : Finset (USet F E)} (hsub : E₃ ⊆ E₄)
    (hE₃ : E₃.card = 3) (hE₄ : E₄.card = 4) (hno : ∀ u₅ ∉ E₄, espEval 2 (insert u₅ E₄) ≠ 0)
    {α β : USet F E} (hα : α ∉ E₃) (hβ : β ∉ E₃) (hαβ : α ≠ β)
    (h52 : espEval 2 (insert α (insert β E₃)) = 0) : α ∉ espExcludedS m E₄ := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF; let A := insert α (insert β E₃)
  have hA5 : A.card = 5 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_insert.not.mpr (not_or.mpr ⟨hαβ, hα⟩)),
      Finset.card_insert_of_notMem hβ, hE₃]
  obtain ⟨u₄, hu₄_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hE₄, hE₃] : (E₄ \ E₃).card = 1)
  have hE₄_eq : E₄ = insert u₄ E₃ := by
    rw [← Finset.sdiff_union_of_subset hsub, hu₄_eq, Finset.singleton_union]
  have hu₄A : u₄ ∉ A := fun hm ↦ by
    have hsub4 : E₄ ⊆ A := hE₄_eq ▸ Finset.insert_subset hm
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hsub4, hA5, hE₄] : (A \ E₄).card = 1)
    have hxE₄ : x ∉ E₄ := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).2
    exact hno x hxE₄ ((by rw [← Finset.sdiff_union_of_subset hsub4, hx_eq,
      Finset.singleton_union] : A = insert x E₄) ▸ h52)
  have hαE₄ : α ∉ E₄ := hE₄_eq ▸ Finset.mem_insert.not.mpr
    (not_or.mpr ⟨fun h ↦ hu₄A (h ▸ Finset.mem_insert_self _ _), hα⟩)
  have hβE₄ : β ∉ E₄ := hE₄_eq ▸ Finset.mem_insert.not.mpr
    (not_or.mpr ⟨fun h ↦ hu₄A (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hβ⟩)
  have h63 := espEval_three_insert_eq_zero_of_espEval_two_eq_zero hF hA5 h52 hu₄A
  have hβ_ins : β ∉ insert α E₄ := Finset.mem_insert.not.mpr (not_or.mpr ⟨hαβ.symm, hβE₄⟩)
  rw [show insert u₄ A = insert β (insert α E₄) by rw [hE₄_eq]; ext x; simp [A, or_left_comm],
    espEval_insert 2 hβ_ins] at h63
  have hβ_eq : espEval 3 (insert α E₄) / espEval 2 (insert α E₄) = (β.1 : E) :=
    (div_eq_iff (hno α hαE₄)).mpr (CharTwo.add_eq_zero.mp h63)
  have hα_s1 : α ∉ espExcludedS1 m E₄ := by
    classical rw [← div_espEval_three_two_mem_insert_iff_mem_espExcludedS1 hF hE hE₄ hno hαE₄,
      hβ_eq, Finset.mem_image]
    rintro ⟨v, hv, hv_eq⟩; exact hβ_ins (unitVal_injective hv_eq ▸ hv)
  exact mem_espExcludedS_iff.not.mpr (not_or.mpr ⟨hα_s1, hαE₄⟩)

/-- Lemma 2.1(2) (``): if $E_3 \subseteq E_4$ has size $3$ and $\alpha \neq \beta
\in U_{|F|+1}(E) \setminus E_3$ satisfy $\sigma_{5,2}(E_3 \cup \{\alpha, \beta\}) = 0$, then
$\alpha, \beta \notin S(E_4)$. -/
theorem notMem_espExcludedS_of_espEval_two_eq_zero
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {E₃ E₄ : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hsub : E₃ ⊆ E₄)
    (hE₃ : E₃.card = 3) (hE₄ : E₄.card = 4) (hno : ∀ u₅ ∉ E₄, espEval 2 (insert u₅ E₄) ≠ 0)
    {α β : rootsOfUnity (Fintype.card F + 1) E} (hα : α ∉ E₃) (hβ : β ∉ E₃) (hαβ : α ≠ β)
    (h52 : espEval 2 (insert α (insert β E₃)) = 0) :
    α ∉ espExcludedS m E₄ ∧ β ∉ espExcludedS m E₄ := by
  have hc : insert β (insert α E₃) = insert α (insert β E₃) := by ext x; simp [or_left_comm]
  exact ⟨notMem_espExcludedS_aux hF hE hsub hE₃ hE₄ hno hα hβ hαβ h52,
    notMem_espExcludedS_aux hF hE hsub hE₃ hE₄ hno hβ hα hαβ.symm (hc ▸ h52)⟩

end ExcludedSetAPI

/-! ### 3. Odd-$m$ Nonvanishing and the Even-$m$ Steiner System $S(3, 5, q + 1)$ -/

private def halfTrace {E : Type*} [CommRing E] (m : ℕ) (x : E) : E :=
  ∑ j ∈ Finset.range m, x ^ (2 ^ j)
private lemma halfTrace_add {E : Type*} [CommRing E] [CharP E 2] (m : ℕ) (x y : E) :
    halfTrace m (x + y) = halfTrace m x + halfTrace m y := by
  simp only [halfTrace, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ add_pow_two_pow j x y
private lemma halfTrace_sq_add_self {E : Type*} [CommRing E] [CharP E 2] (m : ℕ) (x : E) :
    halfTrace m (x ^ 2 + x) = x ^ (2 ^ m) + x := by
  induction m with
  | zero => simp [halfTrace, CharTwo.add_self_eq_zero]
  | succ m ih =>
    rw [halfTrace, Finset.sum_range_succ, ← halfTrace, ih, add_pow_two_pow m, ← pow_mul,
      mul_comm 2 (2 ^ m), ← pow_succ]
    linear_combination (x ^ (2 ^ m)) * (CharTwo.two_eq_zero : (2 : E) = 0)

private def triW {E : Type*} [Field E] (a₁ a₂ a₃ : E) : E :=
  a₁ / (a₁ + a₂) + a₂ / (a₂ + a₃) + a₃ / (a₃ + a₁)
private def triP {n : ℕ} {E : Type*} [CommSemiring E] (E₃ : Finset (rootsOfUnity n E)) : E :=
  espEval 1 E₃ * espEval 2 E₃ + espEval 3 E₃
private def triD {n : ℕ} {E : Type*} [CommSemiring E] (E₃ : Finset (rootsOfUnity n E)) : E :=
  espEval 1 E₃ ^ 2 + espEval 2 E₃
private def triX {n : ℕ} {E : Type*} [Field E] (E₃ : Finset (rootsOfUnity n E)) : E :=
  triP E₃ / triD E₃
private def triY {n : ℕ} {E : Type*} [Field E] (E₃ : Finset (rootsOfUnity n E)) : E :=
  (espEval 2 E₃ ^ 2 + espEval 1 E₃ * espEval 3 E₃) / triD E₃
private lemma espEval_triple {n : ℕ} {E : Type*} [CommSemiring E]
    [DecidableEq (rootsOfUnity n E)] {u₁ u₂ u₃ : rootsOfUnity n E}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    espEval 1 ({u₁, u₂, u₃} : Finset (rootsOfUnity n E)) = (u₁.1 : E) + (u₂.1 : E) + (u₃.1 : E) ∧
      espEval 2 ({u₁, u₂, u₃} : Finset (rootsOfUnity n E)) =
        (u₁.1 : E) * (u₂.1 : E) + (u₁.1 : E) * (u₃.1 : E) + (u₂.1 : E) * (u₃.1 : E) ∧
      espEval 3 ({u₁, u₂, u₃} : Finset (rootsOfUnity n E)) =
        (u₁.1 : E) * (u₂.1 : E) * (u₃.1 : E) := by
  have hu₁ : u₁ ∉ ({u₂, u₃} : Finset (rootsOfUnity n E)) := by simp [h12, h13]
  have hu₂ : u₂ ∉ ({u₃} : Finset (rootsOfUnity n E)) := by simp [h23]
  have hc3 : ({u₁, u₂, u₃} : Finset (rootsOfUnity n E)).card = 3 := by
    rw [Finset.card_insert_of_notMem hu₁, Finset.card_insert_of_notMem hu₂, Finset.card_singleton]
  exact ⟨by rw [espEval_insert 0 hu₁, espEval_insert 0 hu₂, espEval_one_singleton,
      espEval_zero, espEval_zero]; ring,
    by rw [espEval_insert 1 hu₁, espEval_insert 1 hu₂, espEval_insert 0 hu₂,
      espEval_one_singleton, espEval_of_card_lt (by simp), espEval_zero]; ring,
    by rw [← hc3, espEval_card, Finset.prod_insert hu₁, Finset.prod_insert hu₂,
      Finset.prod_singleton]; ring⟩
private lemma triple_esp_w_identity {E : Type*} [Field E] [CharP E 2]
    {a₁ a₂ a₃ : E} (h12 : a₁ + a₂ ≠ 0) (h23 : a₂ + a₃ ≠ 0) (h31 : a₃ + a₁ ≠ 0) :
    ((a₁ * a₂ + a₁ * a₃ + a₂ * a₃) ^ 2 + (a₁ + a₂ + a₃) * (a₁ * a₂ * a₃)) *
        ((a₁ + a₂ + a₃) ^ 2 + (a₁ * a₂ + a₁ * a₃ + a₂ * a₃)) =
      ((a₁ + a₂) * (a₂ + a₃) * (a₃ + a₁)) ^ 2 * (triW a₁ a₂ a₃ ^ 2 + triW a₁ a₂ a₃ + 1) := by
  have h20 : (2 : E) = 0 := CharTwo.two_eq_zero
  let P := (a₁ + a₂ + a₃) * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) + a₁ * a₂ * a₃
  let Q := a₁ ^ 2 * a₃ + a₁ * a₂ ^ 2 + a₂ * a₃ ^ 2 + a₁ * a₂ * a₃
  have hP : (a₁ + a₂) * (a₂ + a₃) * (a₃ + a₁) = P := by
    dsimp only [P]; linear_combination -(a₁ * a₂ * a₃) * h20
  have hPW : (a₁ + a₂) * (a₂ + a₃) * (a₃ + a₁) * triW a₁ a₂ a₃ = Q := by
    have hexp : (a₁ + a₂) * (a₂ + a₃) * (a₃ + a₁) * triW a₁ a₂ a₃ =
        a₁ * (a₂ + a₃) * (a₃ + a₁) + a₂ * (a₁ + a₂) * (a₃ + a₁) +
          a₃ * (a₁ + a₂) * (a₂ + a₃) := by
      simp only [triW, mul_add]; congr 1; · (congr 1 <;> field_simp)
      · field_simp
    rw [hexp]; dsimp only [Q]
    linear_combination (a₁ ^ 2 * a₂ + a₁ * a₃ ^ 2 + a₂ ^ 2 * a₃ + a₁ * a₂ * a₃) * h20
  rw [show ((a₁ + a₂) * (a₂ + a₃) * (a₃ + a₁)) ^ 2 * (triW a₁ a₂ a₃ ^ 2 + triW a₁ a₂ a₃ + 1) =
      Q ^ 2 + Q * P + P ^ 2 by rw [← hPW, ← hP]; ring]; dsimp only [P, Q]
  linear_combination -(a₁ ^ 4 * a₃ ^ 2 + a₁ ^ 3 * a₂ * a₃ ^ 2 + a₁ ^ 2 * a₂ ^ 4 +
    a₁ ^ 2 * a₂ ^ 3 * a₃ + a₁ * a₂ ^ 2 * a₃ ^ 3 + a₂ ^ 2 * a₃ ^ 4) * h20
private lemma add_unitVal_ne_zero {n : ℕ} {E : Type*} [Field E] [CharP E 2]
    {x y : rootsOfUnity n E} (h : x ≠ y) : (x.1 : E) + (y.1 : E) ≠ 0 :=
  fun h0 ↦ h (unitVal_injective (CharTwo.add_eq_zero.mp h0))

section FiveTwoAlgebra
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] {m : ℕ}
private lemma triple_w_pow_card (hF : Fintype.card F = 2 ^ m) {u₁ u₂ u₃ : USet F E}
    (h12 : u₁ ≠ u₂) (h23 : u₂ ≠ u₃) (h31 : u₃ ≠ u₁) :
    (triW (u₁.1 : E) (u₂.1 : E) (u₃.1 : E)) ^ Fintype.card F =
      triW (u₁.1 : E) (u₂.1 : E) (u₃.1 : E) + 1 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have h20 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hterm (x y : USet F E) (hne : x ≠ y) :
      ((x.1 : E) / ((x.1 : E) + (y.1 : E))) ^ Fintype.card F =
        (x.1 : E) / ((x.1 : E) + (y.1 : E)) + 1 := by
    have hxy0 := add_unitVal_ne_zero hne; have hx0 := unitVal_ne_zero x
    have hy0 := unitVal_ne_zero y
    have hmul := congrArg (· ^ Fintype.card F) (div_mul_cancel₀ (x.1 : E) hxy0)
    have hpow := add_pow_two_pow m (x.1 : E) (y.1 : E); rw [← hF] at hpow
    rw [mul_pow, hpow, unitVal_pow_card_eq_inv x, unitVal_pow_card_eq_inv y] at hmul
    have hcl : ((x.1 : E) / ((x.1 : E) + (y.1 : E))) ^ Fintype.card F *
        ((x.1 : E) + (y.1 : E)) = (y.1 : E) := calc
      _ = ((x.1 : E) / ((x.1 : E) + (y.1 : E))) ^ Fintype.card F *
            (((x.1 : E)⁻¹ + (y.1 : E)⁻¹) * ((x.1 : E) * (y.1 : E))) := by congr 1; field_simp; ring
      _ = (y.1 : E) := by rw [← mul_assoc, hmul, inv_mul_cancel_left₀ hx0]
    rw [div_add_one hxy0, eq_div_iff hxy0]; linear_combination hcl - (x.1 : E) * h20
  let t12 := (u₁.1 : E) / ((u₁.1 : E) + (u₂.1 : E))
  let t23 := (u₂.1 : E) / ((u₂.1 : E) + (u₃.1 : E))
  let t31 := (u₃.1 : E) / ((u₃.1 : E) + (u₁.1 : E))
  have hs1 := add_pow_two_pow m (t12 + t23) t31; have hs2 := add_pow_two_pow m t12 t23
  rw [← hF] at hs1 hs2; change (t12 + t23 + t31) ^ Fintype.card F = t12 + t23 + t31 + 1
  rw [hs1, hs2, hterm u₁ u₂ h12, hterm u₂ u₃ h23, hterm u₃ u₁ h31]; linear_combination h20
private lemma espEval_insert_pair_eq_zero_iff [DecidableEq (USet F E)] (hF : Fintype.card F = 2 ^ m)
    {E₃ : Finset (USet F E)} (hE₃ : E₃.card = 3) {α β : USet F E}
    (hα : α ∉ E₃) (hβ : β ∉ E₃) (hαβ : α ≠ β) :
    espEval 2 (insert α (insert β E₃)) = 0 ↔
      espEval 1 E₃ * ((α.1 : E) + (β.1 : E)) + (α.1 : E) * (β.1 : E) = espEval 2 E₃ ∧
        espEval 2 E₃ * ((α.1 : E) + (β.1 : E)) +
          espEval 1 E₃ * ((α.1 : E) * (β.1 : E)) = espEval 3 E₃ := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hα_ins : α ∉ insert β E₃ := Finset.mem_insert.not.mpr (not_or.mpr ⟨hαβ, hα⟩)
  let B := insert α (insert β E₃)
  have hB5 : B.card = 5 := by
    rw [Finset.card_insert_of_notMem hα_ins, Finset.card_insert_of_notMem hβ, hE₃]
  have hrec := espEval_card_sub_eq_mul_pow hF (B := B) (l := 2) (by omega); rw [hB5] at hrec
  have h23 : espEval 2 B = 0 ↔ espEval 2 B = 0 ∧ espEval 3 B = 0 :=
    ⟨fun h2 ↦ ⟨h2, by simpa [h2, zero_pow Fintype.card_ne_zero] using hrec⟩, fun h ↦ h.1⟩
  rw [h23, show espEval 2 B = espEval 2 E₃ +
      (espEval 1 E₃ * ((α.1 : E) + (β.1 : E)) + (α.1 : E) * (β.1 : E)) by
      simp only [B, espEval_insert 1 hα_ins, espEval_insert 1 hβ, espEval_insert 0 hβ,
        espEval_zero]; ring,
    show espEval 3 B = espEval 3 E₃ +
      (espEval 2 E₃ * ((α.1 : E) + (β.1 : E)) + espEval 1 E₃ * ((α.1 : E) * (β.1 : E))) by
      simp only [B, espEval_insert 2 hα_ins, espEval_insert 2 hβ, espEval_insert 1 hβ]; ring,
    CharTwo.add_eq_zero, CharTwo.add_eq_zero, eq_comm (a := espEval 2 E₃),
    eq_comm (a := espEval 3 E₃)]
private lemma triple_w_exists (hF : Fintype.card F = 2 ^ m) {E₃ : Finset (USet F E)}
    (hE₃ : E₃.card = 3) : triP E₃ ≠ 0 ∧ ∃ W : E, W ^ Fintype.card F = W + 1 ∧
      (espEval 2 E₃ ^ 2 + espEval 1 E₃ * espEval 3 E₃) * triD E₃ =
        (triP E₃) ^ 2 * (W ^ 2 + W + 1) := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, hEq⟩ := Finset.card_eq_three.mp hE₃
  obtain ⟨he1, he2, he3⟩ := espEval_triple h12 h13 h23
  have ha12 := add_unitVal_ne_zero h12; have ha23 := add_unitVal_ne_zero h23
  have ha31 := add_unitVal_ne_zero h13.symm
  have hP : triP E₃ = ((u₁.1 : E) + (u₂.1 : E)) * ((u₂.1 : E) + (u₃.1 : E)) *
      ((u₃.1 : E) + (u₁.1 : E)) := by
    simp only [triP, hEq, he1, he2, he3]
    linear_combination ((u₁.1 : E) * (u₂.1 : E) * (u₃.1 : E)) * (CharTwo.two_eq_zero : (2 : E) = 0)
  refine ⟨hP ▸ mul_ne_zero (mul_ne_zero ha12 ha23) ha31, triW (u₁.1 : E) (u₂.1 : E) (u₃.1 : E),
    triple_w_pow_card hF h12 h23 h13.symm, ?_⟩
  rw [hP]; unfold triD; rw [hEq, he1, he2, he3]; exact triple_esp_w_identity ha12 ha23 ha31
private lemma exists_pair_of_espEval_two_eq_zero [DecidableEq (USet F E)]
    (hF : Fintype.card F = 2 ^ m) {E₃ B : Finset (USet F E)} (hsub : E₃ ⊆ B)
    (hE₃ : E₃.card = 3) (hB5 : B.card = 5) (hB2 : espEval 2 B = 0) :
    triD E₃ ≠ 0 ∧ ∃ α β : USet F E, α ≠ β ∧ B = insert α (insert β E₃) ∧
      (α.1 : E) + (β.1 : E) = triX E₃ ∧ (α.1 : E) * (β.1 : E) = triY E₃ := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have h20 : (2 : E) = 0 := CharTwo.two_eq_zero; obtain ⟨hP0, _⟩ := triple_w_exists hF hE₃
  obtain ⟨α, β, hαβ, hdiff_eq⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hB5, hE₃] : (B \ E₃).card = 2)
  have hαE₃ : α ∉ E₃ := (Finset.mem_sdiff.mp (hdiff_eq ▸ Finset.mem_insert_self α {β})).2
  have hβE₃ : β ∉ E₃ := (Finset.mem_sdiff.mp
    (hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self β))).2
  have hB_eq : B = insert α (insert β E₃) := by
    rw [← Finset.sdiff_union_of_subset hsub, hdiff_eq, Finset.insert_union, Finset.singleton_union]
  obtain ⟨heq1, heq2⟩ := (espEval_insert_pair_eq_zero_iff hF hE₃ hαE₃ hβE₃ hαβ).mp (hB_eq ▸ hB2)
  have hDX : triD E₃ * ((α.1 : E) + (β.1 : E)) = triP E₃ := by
    unfold triD triP
    linear_combination espEval 1 E₃ * heq1 + heq2 - espEval 1 E₃ * ((α.1 : E) * (β.1 : E)) * h20
  have hD0 : triD E₃ ≠ 0 := fun h0 ↦ hP0 (by rw [← hDX, h0, zero_mul])
  refine ⟨hD0, α, β, hαβ, hB_eq, (eq_div_iff hD0).mpr (by linear_combination hDX), ?_⟩
  unfold triY; rw [eq_div_iff hD0]; unfold triD
  linear_combination -espEval 2 E₃ * heq1 + espEval 1 E₃ * heq2 +
    (espEval 2 E₃ * ((α.1 : E) * (β.1 : E)) - espEval 2 E₃ ^ 2) * h20
private lemma exists_omega_of_even (hF : Fintype.card F = 2 ^ m) (hm : Even m) :
    ∃ ω : E, ω ^ 2 + ω + 1 = 0 ∧ ω ^ Fintype.card F = ω := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hm1 := one_le_of_card_eq_two_pow hF; obtain ⟨k, rfl⟩ := hm
  have hdvd3 : 3 ∣ 2 ^ (k + k) - 1 := by
    have h4 : 4 ^ k % 3 = 1 := by
      simpa [Nat.ModEq] using Nat.ModEq.pow k (by decide : 4 ≡ 1 [MOD 3])
    rw [show 2 ^ (k + k) = 4 ^ k by rw [← two_mul, pow_mul]; rfl]; omega
  obtain ⟨g, hg⟩ := (inferInstance : IsCyclic Fˣ).exists_generator
  have hord : orderOf g = 2 ^ (k + k) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hF]
  have hge4 : 4 ≤ 2 ^ (k + k) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k + k)
  let u : Fˣ := g ^ ((2 ^ (k + k) - 1) / 3)
  have hu_ne : u ≠ 1 := fun hu1 ↦
    absurd (Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one hu1)) (by omega)
  have hu_cub : u ^ 3 = 1 := by
    dsimp only [u]; rw [← pow_mul, Nat.div_mul_cancel hdvd3, ← hord, pow_orderOf_eq_one]
  let ω : E := algebraMap F E (u : F)
  have hω_ne : ω ≠ 1 := fun h1 ↦
    hu_ne (Units.ext ((algebraMap F E).injective (by simpa [ω] using h1)))
  have hω_cub : ω ^ 3 = 1 := by
    dsimp only [ω]; rw [← map_pow, show (u : F) ^ 3 = ((u ^ 3 : Fˣ) : F) by simp, hu_cub]; simp
  refine ⟨ω, ?_, by dsimp only [ω]; rw [← map_pow, FiniteField.pow_card]⟩
  have hfac : (ω + 1) * (ω ^ 2 + ω + 1) = 0 := by
    linear_combination hω_cub + (ω ^ 2 + ω + 1) * (CharTwo.two_eq_zero : (2 : E) = 0)
  exact (mul_eq_zero.mp hfac).resolve_left (fun h0 ↦ hω_ne (CharTwo.add_eq_zero.mp h0))
private lemma notMem_triple_of_quadratic (hF : Fintype.card F = 2 ^ m) {E₃ : Finset (USet F E)}
    (hE₃ : E₃.card = 3) (hP0 : triP E₃ ≠ 0) {α β : USet F E} (hαβ : α ≠ β)
    (heq1 : espEval 1 E₃ * ((α.1 : E) + (β.1 : E)) + (α.1 : E) * (β.1 : E) = espEval 2 E₃)
    (heq2 : espEval 2 E₃ * ((α.1 : E) + (β.1 : E)) +
      espEval 1 E₃ * ((α.1 : E) * (β.1 : E)) = espEval 3 E₃) : α ∉ E₃ := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  intro hα; have hpr := prod_add_eq_sum_espEval (α.1 : E) E₃
  rw [Finset.prod_eq_zero hα (CharTwo.add_self_eq_zero _), hE₃] at hpr
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, espEval_zero,
    mul_one, Nat.reduceSub, pow_zero, pow_one, one_mul] at hpr
  have hmul : ((α.1 : E) ^ 2 + espEval 2 E₃) * ((α.1 : E) + (β.1 : E)) = 0 := by
    linear_combination -hpr + (α.1 : E) * heq1 + heq2 - ((α.1 : E) ^ 2 * espEval 1 E₃ +
      (α.1 : E) * (β.1 : E) * espEval 1 E₃) * (CharTwo.two_eq_zero : (2 : E) = 0)
  have hs2 : espEval 2 E₃ = (α.1 : E) ^ 2 :=
    (CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (add_unitVal_ne_zero hαβ))).symm
  have hrec := espEval_card_sub_eq_mul_pow hF (B := E₃) (l := 2) (by omega)
  rw [hE₃, hs2, pow_right_comm, unitVal_pow_card_eq_inv α, inv_pow] at hrec
  refine hP0 ?_; unfold triP; rw [hrec, hs2, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 (unitVal_ne_zero α)), mul_one, CharTwo.add_self_eq_zero]
private lemma halfTrace_w_quad (hF : Fintype.card F = 2 ^ m) {W : E}
    (hWq : W ^ Fintype.card F = W + 1) : halfTrace m (W ^ 2 + W + 1) = 1 + (m : E) := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hW_pow : W ^ (2 ^ m) + W = 1 := by
    rw [← hF, hWq]; linear_combination W * (CharTwo.two_eq_zero : (2 : E) = 0)
  rw [halfTrace_add, halfTrace_sq_add_self, hW_pow]; simp [halfTrace]
end FiveTwoAlgebra
section FiveTwoSteiner
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
private lemma triple_xy_props (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {E₃ : Finset (USet F E)} (hE₃ : E₃.card = 3) (hP0 : triP E₃ ≠ 0) {W : E}
    (hid_W : (espEval 2 E₃ ^ 2 + espEval 1 E₃ * espEval 3 E₃) * triD E₃ =
      (triP E₃) ^ 2 * (W ^ 2 + W + 1)) (hD0 : triD E₃ ≠ 0) :
    triX E₃ ≠ 0 ∧ triY E₃ ≠ 0 ∧ (triY E₃) ^ (Fintype.card F + 1) = 1 ∧
      (triX E₃) ^ (Fintype.card F + 1) = (triX E₃) ^ 2 / triY E₃ ∧
      triY E₃ / (triX E₃) ^ 2 = W ^ 2 + W + 1 ∧
      espEval 1 E₃ * triX E₃ + triY E₃ = espEval 2 E₃ ∧
      espEval 2 E₃ * triX E₃ + espEval 1 E₃ * triY E₃ = espEval 3 E₃ := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have h20 : (2 : E) = 0 := CharTwo.two_eq_zero; have hX0 : triX E₃ ≠ 0 := div_ne_zero hP0 hD0
  have hs3_0 : espEval 3 E₃ ≠ 0 := hE₃ ▸ espEval_card_ne_zero E₃
  have hs3_1 : (espEval 3 E₃) ^ (Fintype.card F + 1) = 1 := hE₃ ▸ espEval_card_pow_eq_one E₃
  have hrec2 : espEval 2 E₃ = espEval 3 E₃ * (espEval 1 E₃) ^ Fintype.card F := by
    simpa [hE₃] using espEval_card_sub_eq_mul_pow hF (B := E₃) (l := 1) (by omega)
  have hrec1 : espEval 1 E₃ = espEval 3 E₃ * (espEval 2 E₃) ^ Fintype.card F := by
    simpa [hE₃] using espEval_card_sub_eq_mul_pow hF (B := E₃) (l := 2) (by omega)
  set q := Fintype.card F; set s₁ := espEval 1 E₃; set s₂ := espEval 2 E₃; set s₃ := espEval 3 E₃
  have hDq : s₃ ^ 2 * (triD E₃) ^ q = s₂ ^ 2 + s₁ * s₃ := by
    have hp := add_pow_two_pow m (s₁ ^ 2) s₂; rw [← hF, pow_right_comm] at hp
    unfold triD; rw [hp, show s₃ ^ 2 * ((s₁ ^ q) ^ 2 + s₂ ^ q) =
      (s₃ * s₁ ^ q) ^ 2 + (s₃ * s₂ ^ q) * s₃ by ring, ← hrec2, ← hrec1]
  have hPq : s₃ ^ 2 * (triP E₃) ^ q = triP E₃ := by
    have hp := add_pow_two_pow m (s₁ * s₂) s₃; rw [← hF, mul_pow] at hp
    unfold triP; rw [hp, show s₃ ^ 2 * (s₁ ^ q * s₂ ^ q + s₃ ^ q) =
      (s₃ * s₂ ^ q) * (s₃ * s₁ ^ q) + s₃ * s₃ ^ (q + 1) by rw [pow_succ']; ring,
      ← hrec1, ← hrec2, hs3_1, mul_one]
  have hY_unit : triY E₃ ≠ 0 ∧ (triY E₃) ^ (q + 1) = 1 := by
    rw [show triY E₃ = s₃ ^ 2 * (triD E₃) ^ q / triD E₃ by unfold triY; rw [← hDq]]
    exact mul_pow_card_div_mem_unitCircle hF hE (pow_ne_zero 2 hs3_0)
      (by rw [pow_right_comm, hs3_1, one_pow]) hD0
  have hX_pow : (triX E₃) ^ (q + 1) = (triX E₃) ^ 2 / triY E₃ := by
    rw [pow_succ, eq_div_iff hY_unit.1]
    have h1 : (triP E₃) ^ q * (s₂ ^ 2 + s₁ * s₃) = triP E₃ * (triD E₃) ^ q :=
      mul_left_cancel₀ (pow_ne_zero 2 hs3_0) (by
        calc s₃ ^ 2 * ((triP E₃) ^ q * (s₂ ^ 2 + s₁ * s₃))
          _ = (s₃ ^ 2 * (triP E₃) ^ q) * (s₂ ^ 2 + s₁ * s₃) := by ring
          _ = s₃ ^ 2 * (triP E₃ * (triD E₃) ^ q) := by rw [hPq, ← hDq]; ring)
    unfold triX triY; rw [div_pow, div_mul_div_comm, div_mul_div_comm, div_pow,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hD0) hD0) hD0) (pow_ne_zero 2 hD0)]
    linear_combination triP E₃ * (triD E₃) ^ 2 * h1
  refine ⟨hX0, hY_unit.1, hY_unit.2, hX_pow, ?_, ?_, ?_⟩
  · rw [div_eq_iff (pow_ne_zero 2 hX0)]; unfold triX triY
    rw [div_pow, mul_div_assoc', div_eq_div_iff hD0 (pow_ne_zero 2 hD0)]
    linear_combination triD E₃ * hid_W
  · unfold triX triY; rw [mul_div_assoc', ← add_div, div_eq_iff hD0]; unfold triP triD
    linear_combination (s₁ * s₃) * h20
  · unfold triX triY; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD0]
    unfold triP triD; linear_combination (s₁ * s₂ ^ 2) * h20

/-- Lemma 2.2 (``): for $|F| = 2^m$ and $|E| = (2^m)^2$ with $m$ odd, every
$5$-subset $B \subseteq U_{|F|+1}(E)$ satisfies $\sigma_{5,2}(B) \neq 0$. -/
theorem espEval_two_ne_zero_of_odd (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    (hm : Odd m) {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB : B.card = 5) :
    espEval 2 B ≠ 0 := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have h20 : (2 : E) = 0 := CharTwo.two_eq_zero; intro h52
  obtain ⟨E₃, hsub, hE₃⟩ := Finset.exists_subset_card_eq (s := B) (by omega : 3 ≤ B.card)
  obtain ⟨hD0, α, β, _, _, hsum, hprod⟩ := exists_pair_of_espEval_two_eq_zero hF hsub hE₃ hB h52
  obtain ⟨hP0, W, hWq, hid_W⟩ := triple_w_exists hF hE₃
  obtain ⟨hX0, hY0, _, hX_pow, hYX_W, _, _⟩ := triple_xy_props hF hE hE₃ hP0 hid_W hD0
  let Z := (α.1 : E) / triX E₃; have hZ0 : Z ≠ 0 := div_ne_zero (unitVal_ne_zero α) hX0
  have hα_eq : (α.1 : E) = triX E₃ * Z := (mul_div_cancel₀ _ hX0).symm
  have hZZ : Z ^ 2 + Z = triY E₃ / (triX E₃) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hX0), show (Z ^ 2 + Z) * (triX E₃) ^ 2 =
      (triX E₃ * Z) ^ 2 + (triX E₃ * Z) * triX E₃ by ring, ← hα_eq, ← hsum, ← hprod]
    linear_combination (α.1 : E) ^ 2 * h20
  have h1 : (triX E₃ * Z) ^ (Fintype.card F + 1) = 1 := hα_eq ▸ unitVal_pow_eq_one α
  rw [mul_pow, hX_pow, pow_succ Z, div_mul_eq_mul_div, div_eq_one_iff_eq hY0] at h1
  have hdiv : Z ^ Fintype.card F * Z = Z ^ 2 + Z := by
    rw [hZZ, eq_div_iff (pow_ne_zero 2 hX0)]; linear_combination h1
  have hZqZ : Z ^ Fintype.card F + Z = 1 := by
    have heq : Z * (Z ^ Fintype.card F + (Z + 1)) = 0 := by
      linear_combination hdiv + (Z ^ 2 + Z) * h20
    rw [CharTwo.add_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hZ0)]; linear_combination Z * h20
  have htr : (1 : E) = 1 + (m : E) := by
    conv_lhs => rw [← hZqZ, hF, ← halfTrace_sq_add_self, hZZ, hYX_W, halfTrace_w_quad hF hWq]
  obtain ⟨k, rfl⟩ := hm
  rw [show ((2 * k + 1 : ℕ) : E) = 1 by push_cast; rw [h20, zero_mul, zero_add],
    CharTwo.add_self_eq_zero] at htr; exact zero_ne_one htr.symm

/-- Corollary of Lemma 2.2 (``): when $m$ is odd,
$\mathcal{B}_{\sigma_{5,2}, q+1} = \emptyset$. -/
theorem espBlocks_five_two_eq_empty_of_odd (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Odd m) : espBlocks F (E := E) 5 2 = ∅ := by
  ext B; simp only [mem_espBlocks_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun hB5 ↦ espEval_two_ne_zero_of_odd hF hE hm hB5

/-- Lemma 2.3 (``): for $|F| = 2^m$ and $|E| = (2^m)^2$ with $m$ even,
$(U_{|F|+1}(E), \mathcal{B}_{\sigma_{5,2}, |F|+1})$ forms a Steiner system $S(3, 5, |F| + 1)$. -/
theorem isSteinerSystem_espBlocks_five_two (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Even m) :
    (espBlocks F (E := E) 5 2).IsSteinerDesign 3 5 (Fintype.card F + 1) := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have h20 : (2 : E) = 0 := CharTwo.two_eq_zero
  obtain ⟨ω, hω_quad, hω_pow⟩ := exists_omega_of_even (E := E) hF hm
  rw [Finset.isSteinerDesign_iff]; refine ⟨by decide, card_rootsOfUnity_card_add_one hF hE,
    fun B hB ↦ (mem_espBlocks_iff.mp hB).1, fun E₃ hE₃ ↦ ?_⟩
  obtain ⟨hP0, W, hWq, hid_W⟩ := triple_w_exists hF hE₃
  have hD0 : triD E₃ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hid_W
    have hW0 := (mul_eq_zero.mp hid_W.symm).resolve_left (pow_ne_zero 2 hP0)
    have htr := halfTrace_w_quad hF hWq; obtain ⟨k, rfl⟩ := hm
    have htr0 : halfTrace (k + k) (0 : E) = 0 := Finset.sum_eq_zero fun j _ ↦
      zero_pow (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0))
    rw [hW0, htr0, show ((k + k : ℕ) : E) = 0 by push_cast; exact CharTwo.add_self_eq_zero _,
      add_zero] at htr; exact zero_ne_one htr
  obtain ⟨hX0, hY0, hY1, hX_pow, hYX_W, hlin1, hlin2⟩ := triple_xy_props hF hE hE₃ hP0 hid_W hD0
  let Z₁ := W + ω; let Z₂ := Z₁ + 1
  have hZ_prod : Z₁ * Z₂ = triY E₃ / (triX E₃) ^ 2 := by
    have hp := add_pow_two_pow 1 W ω; simp only [pow_one] at hp
    rw [hYX_W, show Z₁ * Z₂ = (W + ω) ^ 2 + W + ω by dsimp only [Z₁, Z₂]; ring, hp,
      show W ^ 2 + ω ^ 2 + W + ω = W ^ 2 + W + (ω ^ 2 + ω + 1) + 1 by linear_combination -h20,
      hω_quad, add_zero]
  have hZ1_pow : Z₁ ^ Fintype.card F = Z₂ := by
    have hp := add_pow_two_pow m W ω; rw [← hF] at hp
    dsimp only [Z₁, Z₂]; rw [hp, hWq, hω_pow]; ring
  have hx_prod : (triX E₃ * Z₁) * (triX E₃ * Z₂) = triY E₃ := by
    rw [show (triX E₃ * Z₁) * (triX E₃ * Z₂) = (triX E₃) ^ 2 * (Z₁ * Z₂) by ring,
      hZ_prod, mul_div_cancel₀ _ (pow_ne_zero 2 hX0)]
  have hx1_1 : (triX E₃ * Z₁) ^ (Fintype.card F + 1) = 1 := by
    rw [mul_pow, hX_pow, pow_succ Z₁, hZ1_pow, mul_comm Z₂ Z₁, hZ_prod, div_mul_div_comm,
      mul_comm (triY E₃) ((triX E₃) ^ 2), div_self (mul_ne_zero (pow_ne_zero 2 hX0) hY0)]
  have hx2_1 : (triX E₃ * Z₂) ^ (Fintype.card F + 1) = 1 := by
    have hm1 : (triX E₃ * Z₁) ^ (Fintype.card F + 1) * (triX E₃ * Z₂) ^ (Fintype.card F + 1) = 1 :=
      by rw [← mul_pow, hx_prod, hY1]
    rwa [hx1_1, one_mul] at hm1
  obtain ⟨α, hα_val⟩ := exists_rootsOfUnity_iff.mpr
    ⟨fun h0 ↦ hY0 (by rw [← hx_prod, h0, zero_mul]), hx1_1⟩
  obtain ⟨β, hβ_val⟩ := exists_rootsOfUnity_iff.mpr
    ⟨fun h0 ↦ hY0 (by rw [← hx_prod, h0, mul_zero]), hx2_1⟩
  have hsum_αβ : (α.1 : E) + (β.1 : E) = triX E₃ := by
    rw [hα_val, hβ_val]; dsimp only [Z₂]; linear_combination (triX E₃ * Z₁) * h20
  have hprod_αβ : (α.1 : E) * (β.1 : E) = triY E₃ := by rw [hα_val, hβ_val, hx_prod]
  have hαβ : α ≠ β := fun h ↦ hX0 (by rw [← hsum_αβ, h, CharTwo.add_self_eq_zero])
  have heq1 := hsum_αβ.symm ▸ hprod_αβ.symm ▸ hlin1
  have heq2 := hsum_αβ.symm ▸ hprod_αβ.symm ▸ hlin2
  have hαE₃ : α ∉ E₃ := notMem_triple_of_quadratic hF hE₃ hP0 hαβ heq1 heq2
  have hβE₃ : β ∉ E₃ := notMem_triple_of_quadratic hF hE₃ hP0 hαβ.symm
    (by rwa [add_comm (β.1 : E), mul_comm (β.1 : E)])
    (by rwa [add_comm (β.1 : E), mul_comm (β.1 : E)])
  let A := insert α (insert β E₃)
  have hA_mem : A ∈ (espBlocks F (E := E) 5 2).filter (E₃ ⊆ ·) := by
    rw [Finset.mem_filter, mem_espBlocks_iff]
    refine ⟨⟨?_, (espEval_insert_pair_eq_zero_iff hF hE₃ hαE₃ hβE₃ hαβ).mpr ⟨heq1, heq2⟩⟩,
      (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)⟩
    rw [Finset.card_insert_of_notMem (Finset.mem_insert.not.mpr (not_or.mpr ⟨hαβ, hαE₃⟩)),
      Finset.card_insert_of_notMem hβE₃, hE₃]
  suffices huniq : (espBlocks F (E := E) 5 2).filter (E₃ ⊆ ·) = {A} by
    rw [huniq, Finset.card_singleton]
  ext B; rw [Finset.mem_singleton]; refine ⟨fun hB ↦ ?_, fun hEq ↦ hEq ▸ hA_mem⟩
  obtain ⟨hB_esp, hsub⟩ := Finset.mem_filter.mp hB; obtain ⟨hB5, hB2⟩ := mem_espBlocks_iff.mp hB_esp
  obtain ⟨_, α', β', _, hB_eq, hsum', hprod'⟩ :=
    exists_pair_of_espEval_two_eq_zero hF hsub hE₃ hB5 hB2
  have h1 := hsum_αβ.trans hsum'.symm; have h2 := hprod_αβ.trans hprod'.symm
  have hquad : ((α'.1 : E) + (α.1 : E)) * ((α'.1 : E) + (β.1 : E)) = 0 := by
    linear_combination (α'.1 : E) * h1 + h2 + ((α'.1 : E) ^ 2 + (α'.1 : E) * (β'.1 : E)) * h20
  rcases mul_eq_zero.mp hquad with hq1 | hq2
  · obtain rfl : α' = α := unitVal_injective (CharTwo.add_eq_zero.mp hq1)
    obtain rfl : β' = β := unitVal_injective (add_left_cancel h1.symm); exact hB_eq
  · obtain rfl : α' = β := unitVal_injective (CharTwo.add_eq_zero.mp hq2)
    obtain rfl : β' = α :=
      unitVal_injective (add_left_cancel (by rw [add_comm] at h1; exact h1.symm))
    rw [hB_eq]; ext x; simp [A, or_left_comm]

end FiveTwoSteiner
end Papers.arxiv_2106_10903
