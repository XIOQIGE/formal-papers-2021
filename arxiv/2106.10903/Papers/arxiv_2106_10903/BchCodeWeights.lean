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

public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2106_10903.EspPreliminaries
public import Papers.arxiv_2106_10903.TraceCodeCore

/-!
# Minimum Distances and Weight-4/5/6 Supports of Narrow-Sense BCH Codes (`arXiv:2106.10903`)

Formalizes Lemma 4.1 (``) and Lemma 4.2(i)–(ii) (``) of Qianqian Yan and
Junling Zhou, *"Infinite Families of Linear Codes Supporting More $t$-Designs"*
(`arXiv:2106.10903`, Section 4, lines 568–599) for $\mathcal{C}_{(q, q+1, 4, 1)}$ over
$\mathrm{GF}(q)$ with $q = 2^m$ and $m \ge 4$.

## Source correspondence
* `main.tex`, Section 4, lines 568–587 (Lemmas `` and
  ``(i)–(ii)).

## Formalization Notes
None in this module.
-/

public section

namespace Papers.arxiv_2106_10903

open Finset InformationTheory PaperLib.InformationTheory Polynomial TauCeti

private abbrev USet (F E : Type*) [Fintype F] [CommMonoid E] :=
  rootsOfUnity (Fintype.card F + 1) E

/-! ### 1. Lagrange Interpolation Helpers and Denominators on $U_{q+1}$ -/

section LagrangeHelpers

/-- In characteristic $2$, evaluating $P$ of degree $< |B| - 1$ on $B \subseteq U_n(E)$ and
dividing by $\prod_{w \in B \setminus \{u\}} (u + w)$ sums to $0$. -/
theorem sum_eval_div_prod_add_eq_zero {n : ℕ} {E : Type*} [Field E] [CharP E 2]
    [DecidableEq (rootsOfUnity n E)] (B : Finset (rootsOfUnity n E)) {P : E[X]}
    (hP : P.degree < ((B.card - 1 : ℕ) : WithBot ℕ)) :
    ∑ u ∈ B, P.eval (((u : Eˣ) : E)) /
      ∏ w ∈ B.erase u, (((u : Eˣ) : E) + ((w : Eˣ) : E)) = 0 := by
  have hsum := Lagrange.coeff_eq_sum (s := B) (v := fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E))
    unitVal_injective.injOn (lt_of_lt_of_le hP (WithBot.coe_le_coe.mpr (Nat.sub_le _ _)))
  rw [Polynomial.coeff_eq_zero_of_degree_lt hP] at hsum
  simpa only [CharTwo.sub_eq_add] using hsum.symm

/-- If $\sum_{u \in B} y(u) u^j = 0$ for all $j < |B|$ on $B \subseteq U_n(E)$, then $y = 0$ on
$B$. -/
theorem eq_zero_of_sum_mul_pow_eq_zero {n : ℕ} {E : Type*} [Field E]
    (B : Finset (rootsOfUnity n E)) (y : rootsOfUnity n E → E)
    (hy : ∀ j < B.card, ∑ u ∈ B, y u * (((u : Eˣ) : E)) ^ j = 0) : ∀ u ∈ B, y u = 0 := by
  classical
  let v : rootsOfUnity n E → E := fun u ↦ ((u : Eˣ) : E)
  intro u₀ hu₀; let L : E[X] := Lagrange.basis B v u₀
  have hdeg : L.natDegree < B.card := (Lagrange.natDegree_basis unitVal_injective.injOn hu₀) ▸
    Nat.sub_lt (Finset.card_pos.mpr ⟨u₀, hu₀⟩) zero_lt_one
  have hL : ∀ u, L.eval (v u) = ∑ j ∈ Finset.range B.card, L.coeff j * v u ^ j := fun u ↦ by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' L hdeg]; simp [eval_finsetSum]
  calc y u₀ = ∑ u ∈ B, y u * L.eval (v u) := by
        rw [Finset.sum_eq_single_of_mem u₀ hu₀ (fun _ hu hne ↦ by
            rw [Lagrange.eval_basis_of_ne hne.symm hu, mul_zero]),
          Lagrange.eval_basis_self unitVal_injective.injOn hu₀, mul_one]
    _ = ∑ j ∈ Finset.range B.card, L.coeff j * ∑ u ∈ B, y u * v u ^ j := by
        simp_rw [hL, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := Finset.sum_eq_zero fun j hj ↦ by rw [hy j (Finset.mem_range.mp hj), mul_zero]

/-- In characteristic $2$, $\prod_{w \in B \setminus \{u\}} (u + w) \neq 0$. -/
theorem prod_erase_add_ne_zero {n : ℕ} {E : Type*} [Field E] [CharP E 2]
    [DecidableEq (rootsOfUnity n E)] (B : Finset (rootsOfUnity n E)) (u : rootsOfUnity n E) :
    ∏ w ∈ B.erase u, (((u : Eˣ) : E) + ((w : Eˣ) : E)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hw hsum ↦
    (Finset.mem_erase.mp hw).1.symm (unitVal_injective (CharTwo.add_eq_zero.mp hsum))

/-- Frobenius action on Lagrange denominators for $B \subseteq U_{|F|+1}(E)$ of size $k \ge 2$. -/
theorem prod_erase_add_pow_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} {k : ℕ} (hk : 2 ≤ k) (hB : B.card = k)
    {u : rootsOfUnity (Fintype.card F + 1) E} (hu : u ∈ B) :
    (∏ w ∈ B.erase u, (((u : Eˣ) : E) + ((w : Eˣ) : E))) ^ Fintype.card F =
      (∏ w ∈ B.erase u, (((u : Eˣ) : E) + ((w : Eˣ) : E))) /
        ((((u : Eˣ) : E)) ^ (k - 2) * espEval k B) := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hterm : ∀ w ∈ B.erase u, (((u : Eˣ) : E) + ((w : Eˣ) : E)) ^ Fintype.card F =
      (((u : Eˣ) : E) + ((w : Eˣ) : E)) / (((u : Eˣ) : E) * ((w : Eˣ) : E)) := fun w _ ↦ by
    have hpow := add_pow_two_pow m ((u : Eˣ) : E) ((w : Eˣ) : E); rw [← hF] at hpow
    rw [hpow, unitVal_pow_card_eq_inv u, unitVal_pow_card_eq_inv w,
      eq_div_iff (mul_ne_zero (unitVal_ne_zero u) (unitVal_ne_zero w))]
    field_simp [unitVal_ne_zero u, unitVal_ne_zero w]; ring
  rw [← Finset.prod_pow, Finset.prod_congr rfl hterm, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hu, hB,
    show k - 1 = (k - 2) + 1 by omega, pow_succ, mul_assoc,
    Finset.mul_prod_erase B (fun w : USet F E ↦ ((w : Eˣ) : E)) hu, ← hB, espEval_card]

private lemma pow_mul_inv_pow_of_le {E : Type*} [Field E] {a : E} (ha : a ≠ 0) {k n : ℕ}
    (h : n ≤ k) : a ^ k * a⁻¹ ^ n = a ^ (k - n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow, mul_one, Nat.add_sub_cancel]

private lemma exists_algebraMap_eq_of_pow_card_eq {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {y : E} (hy : y ^ Fintype.card F = y) : ∃ c : F, algebraMap F E c = y := by
  classical
  let q := Fintype.card F; let P : E[X] := X ^ q - X
  have hdeg : P.natDegree = q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using Fintype.one_lt_card), natDegree_X_pow]
  have hP0 : P ≠ 0 :=
    fun h0 ↦ Fintype.card_ne_zero (hdeg.symm.trans (by rw [h0, natDegree_zero]))
  have himg : Finset.univ.image (algebraMap F E) = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr
        (by simp [IsRoot, P, q, ← map_pow, FiniteField.pow_card]))) (by
      rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans_eq hdeg))
  have hyS : y ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr
    (by simp only [IsRoot, P, eval_sub, eval_pow, eval_X, sub_eq_zero]; exact hy))
  rw [← himg, Finset.mem_image] at hyS; exact let ⟨c, _, hc⟩ := hyS; ⟨c, hc⟩

end LagrangeHelpers

/-! ### 2. Weight-4, Weight-5, and Weight-6 Supports in `unitCircleBCHCode` -/

section SupportUAPI
variable {F E : Type*} [Fintype F] [Zero F] [Field E] [Fintype E]
  (c : rootsOfUnity (Fintype.card F + 1) E → F)

/-- Support of a codeword $c : U_{|F|+1}(E) \to F$ as a finite subset of $U_{|F|+1}(E)$. -/
noncomputable def supportU : Finset (rootsOfUnity (Fintype.card F + 1) E) := by
  classical exact Finset.univ.filter fun u ↦ c u ≠ 0
theorem supportU_def :
    supportU c = by classical exact Finset.univ.filter fun u ↦ c u ≠ 0 := by rfl
@[simp] theorem mem_supportU_iff {c : rootsOfUnity (Fintype.card F + 1) E → F}
    {u : rootsOfUnity (Fintype.card F + 1) E} : u ∈ supportU c ↔ c u ≠ 0 := by
  classical rw [supportU_def, Finset.mem_filter]; exact ⟨(·.2), fun h ↦ ⟨Finset.mem_univ u, h⟩⟩
theorem supportU_eq_filter [DecidableEq F] :
    supportU c = Finset.univ.filter (fun u ↦ c u ≠ 0) := by ext; simp [mem_supportU_iff]
theorem card_supportU_eq_hammingNorm [DecidableEq F] :
    (supportU c).card = hammingNorm c := by rw [supportU_eq_filter, hammingNorm]
end SupportUAPI

section WeightSupports

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
  (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
  {β : rootsOfUnity (Fintype.card F + 1) E}
  (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1))

private lemma sum_algebraMap_mul_pow_eq_zero_of_mem {c : USet F E → F}
    (hc : c ∈ unitCircleBCHCode hF hE hβ 4) {s : ℕ} (hs1 : 1 ≤ s) (hs4 : s < 4) :
    ∑ u ∈ supportU c, algebraMap F E (c u) * (((u : Eˣ) : E)) ^ s = 0 := by
  rw [← (mem_unitCircleBCHCode_iff_sum_eq_zero hF hE hβ).mp hc s hs1 hs4]
  exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ by
    simp [show c u = 0 from by_contra fun hne ↦ hu (mem_supportU_iff.mpr hne)]

private lemma sum_algebraMap_mul_inv_pow_eq_zero_of_mem {c : USet F E → F}
    (hc : c ∈ unitCircleBCHCode hF hE hβ 4) {s : ℕ} (hs1 : 1 ≤ s) (hs4 : s < 4) :
    ∑ u ∈ supportU c, algebraMap F E (c u) * (((u : Eˣ) : E))⁻¹ ^ s = 0 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have h := sum_pow_two_pow m (supportU c) fun u ↦ algebraMap F E (c u) * (((u : Eˣ) : E)) ^ s
  rw [← hF, sum_algebraMap_mul_pow_eq_zero_of_mem hF hE hβ hc hs1 hs4,
    zero_pow Fintype.card_ne_zero] at h
  rw [h]; exact Finset.sum_congr rfl fun u _ ↦ by
    rw [mul_pow, ← map_pow, FiniteField.pow_card, pow_right_comm, unitVal_pow_card_eq_inv]

private lemma sum_shift_mul_pow_eq {c : USet F E → F} (hc : c ∈ unitCircleBCHCode hF hE hβ 4)
    {j : ℕ} (hj : j ≤ 6) :
    ∑ u ∈ supportU c, (algebraMap F E (c u) * (((u : Eˣ) : E))⁻¹ ^ 3) * (((u : Eˣ) : E)) ^ j =
      if j = 3 then ∑ u ∈ supportU c, algebraMap F E (c u) else 0 := by
  by_cases h3 : j = 3
  · subst h3; simp only [↓reduceIte]; exact Finset.sum_congr rfl fun u _ ↦ by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (unitVal_ne_zero u), one_pow, mul_one]
  · simp only [h3, ↓reduceIte]; by_cases hlt : j < 3
    · rw [← sum_algebraMap_mul_inv_pow_eq_zero_of_mem hF hE hβ hc (s := 3 - j)
        (by omega) (by omega)]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [mul_assoc]
        simpa [inv_inv] using congrArg (algebraMap F E (c u) * ·)
          (pow_mul_inv_pow_of_le (inv_ne_zero (unitVal_ne_zero u)) (by omega : j ≤ 3))
    · rw [← sum_algebraMap_mul_pow_eq_zero_of_mem hF hE hβ hc (s := j - 3) (by omega) (by omega)]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [mul_assoc, mul_comm ((((u : Eˣ) : E))⁻¹ ^ 3)]
        exact congrArg (algebraMap F E (c u) * ·)
          (pow_mul_inv_pow_of_le (unitVal_ne_zero u) (by omega : 3 ≤ j))

/-- If $c \in \mathcal{C}_{(q, q+1, 4, 1)}$ is nonzero of weight $\le 7$, then
$\sum_{u \in \mathrm{Supp}(c)} c_u \neq 0$. -/
theorem sum_algebraMap_supportU_ne_zero_of_mem_unitCircleBCHCode_four [DecidableEq F]
    {c : rootsOfUnity (Fintype.card F + 1) E → F} (hc : c ∈ unitCircleBCHCode hF hE hβ 4)
    (hc0 : c ≠ 0) (hw : hammingNorm c ≤ 7) :
    ∑ u ∈ supportU c, algebraMap F E (c u) ≠ 0 := fun hsum0 ↦ by
  have hy := eq_zero_of_sum_mul_pow_eq_zero (supportU c)
    (fun u ↦ algebraMap F E (c u) * (((u : Eˣ) : E))⁻¹ ^ 3) fun j hj ↦ by
      rw [sum_shift_mul_pow_eq hF hE hβ hc (by rw [card_supportU_eq_hammingNorm] at hj; omega),
        hsum0, ite_self]
  obtain ⟨u₀, hu₀c⟩ := Function.ne_iff.mp hc0
  exact mul_ne_zero (by simpa using (algebraMap F E).injective.ne hu₀c)
    (pow_ne_zero 3 (inv_ne_zero (unitVal_ne_zero u₀))) (hy u₀ (mem_supportU_iff.mpr hu₀c))

/-- For nonzero $c \in \mathcal{C}_{(q, q+1, 4, 1)}$ of weight $3 \le k \le 6$,
$\sigma_{k, k - 3}(\mathrm{Supp}(c)) = 0$. -/
theorem espEval_card_sub_three_eq_zero_of_mem_unitCircleBCHCode_four [DecidableEq F]
    {c : rootsOfUnity (Fintype.card F + 1) E → F} (hc : c ∈ unitCircleBCHCode hF hE hβ 4)
    (hc0 : c ≠ 0) (hw3 : 3 ≤ hammingNorm c) (hw6 : hammingNorm c ≤ 6) :
    espEval (hammingNorm c - 3) (supportU c) = 0 := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  let B := supportU c; let y : USet F E → E := fun u ↦ algebraMap F E (c u) * (((u : Eˣ) : E))⁻¹ ^ 3
  have hB : B.card = hammingNorm c := card_supportU_eq_hammingNorm c
  have htot : ∑ l ∈ Finset.range (B.card + 1),
      espEval l B * ∑ u ∈ B, y u * (((u : Eˣ) : E)) ^ (B.card - l) = 0 := by
    trans ∑ u ∈ B, y u * ∑ l ∈ Finset.range (B.card + 1),
        (((u : Eˣ) : E)) ^ (B.card - l) * espEval l B
    · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_eq_zero fun u hu ↦ by rw [← prod_add_eq_sum_espEval ((u : Eˣ) : E) B,
        Finset.prod_eq_zero hu (CharTwo.add_self_eq_zero _), mul_zero]
  rw [Finset.sum_eq_single (B.card - 3) (fun l hl _ ↦ by
      have hl_le : l ≤ B.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [sum_shift_mul_pow_eq hF hE hβ hc (by omega)]; simp [show B.card - l ≠ 3 by omega])
    (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
    show B.card - (B.card - 3) = 3 by omega, sum_shift_mul_pow_eq hF hE hβ hc (by decide)] at htot
  simp only [↓reduceIte, mul_eq_zero] at htot; simpa [B, hB] using htot.resolve_right
    (sum_algebraMap_supportU_ne_zero_of_mem_unitCircleBCHCode_four hF hE hβ hc hc0 (by omega))

/-- No codeword in `unitCircleBCHCode hF hE hβ 4` has Hamming weight $4$. -/
theorem hammingNorm_ne_four_of_mem_unitCircleBCHCode_four [DecidableEq F]
    {c : rootsOfUnity (Fintype.card F + 1) E → F} (hc : c ∈ unitCircleBCHCode hF hE hβ 4) :
    hammingNorm c ≠ 4 := fun hw ↦ by
  have h1 := espEval_card_sub_three_eq_zero_of_mem_unitCircleBCHCode_four hF hE hβ hc
    (hammingNorm_ne_zero_iff.mp (by omega)) (by omega) (by omega)
  rw [hw] at h1
  exact espEval_one_ne_zero_of_card_four hF (by rw [card_supportU_eq_hammingNorm, hw]) h1

/-- `unitCircleBCHCode hF hE hβ 4` has no weight-$4$ support blocks. -/
theorem weightSupportBlocks_unitCircleBCHCode_four_four_eq_empty :
    weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)) 4 = ∅ := by
  classical
  ext B; simp only [mem_weightSupportBlocks, Finset.notMem_empty, iff_false, not_exists, not_and]
  exact fun c hc hwt _ ↦ hammingNorm_ne_four_of_mem_unitCircleBCHCode_four hF hE hβ hc hwt

private lemma exists_mem_unitCircleBCHCode_of_poly {k : ℕ} (hk5 : 5 ≤ k) (hk8 : k ≤ 8)
    {B : Finset (USet F E)} (hB : B.card = k) (f : USet F E → E) (Q : E[X])
    (hf_ne : ∀ u ∈ B, f u ≠ 0)
    (hfq : ∀ u ∈ B, f u ^ Fintype.card F = ((u : Eˣ) : E) ^ (8 - k) * f u / espEval k B)
    (hQ_deg : Q.natDegree + 4 ≤ B.card) (hQ_eval : ∀ u ∈ B, Q.eval ((u : Eˣ) : E) = f u) :
    B.card = k ∧ ∃ c ∈ unitCircleBCHCode hF hE hβ 4, ∀ i : USet F E, i ∈ B ↔ c i ≠ 0 := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  let cE : USet F E → E := fun u ↦ (((u : Eˣ) : E) ^ 3 * f u) /
    ∏ w ∈ B.erase u, (((u : Eˣ) : E) + ((w : Eˣ) : E))
  have hcE_ne : ∀ u ∈ B, cE u ≠ 0 := fun u hu ↦ div_ne_zero
    (mul_ne_zero (pow_ne_zero 3 (unitVal_ne_zero u)) (hf_ne u hu)) (prod_erase_add_ne_zero B u)
  have hcE_pow : ∀ u ∈ B, cE u ^ Fintype.card F = cE u := fun u hu ↦ by
    have hu0 := unitVal_ne_zero u; have hsk0 : espEval k B ≠ 0 := hB ▸ espEval_card_ne_zero B
    have hnum : (((u : Eˣ) : E) ^ 3 * f u) ^ Fintype.card F =
        (((u : Eˣ) : E) ^ 3 * f u) / (((u : Eˣ) : E) ^ (k - 2) * espEval k B) := by
      rw [mul_pow, pow_right_comm, unitVal_pow_card_eq_inv, hfq u hu,
        eq_div_iff (mul_ne_zero (pow_ne_zero _ hu0) hsk0)]
      have hexp : ((u : Eˣ) : E) ^ (8 - k) * ((u : Eˣ) : E) ^ (k - 2) = ((u : Eˣ) : E) ^ 6 := by
        rw [← pow_add, show (8 - k) + (k - 2) = 6 by omega]
      field_simp [hu0, hsk0]; rw [mul_right_comm _ (f u), hexp]
    rw [div_pow, hnum, prod_erase_add_pow_card hF (by omega : 2 ≤ k) hB hu]
    exact div_div_div_cancel_right₀ (mul_ne_zero (pow_ne_zero _ hu0) hsk0) _ _
  have hcE_sum : ∀ s : ℕ, 1 ≤ s → s < 4 → ∑ u ∈ B, cE u * (((u : Eˣ) : E))⁻¹ ^ s = 0 := by
    intro s hs1 hs4; let P : E[X] := X ^ (3 - s) * Q
    have hP_nat : P.natDegree ≤ (3 - s) + Q.natDegree :=
      (natDegree_mul_le).trans (add_le_add (natDegree_X_pow_le _) le_rfl)
    rw [← sum_eval_div_prod_add_eq_zero B (Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (by omega : P.natDegree < B.card - 1)))]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [div_mul_eq_mul_div, mul_right_comm _ (f u),
      pow_mul_inv_pow_of_le (unitVal_ne_zero u) (by omega : s ≤ 3), ← hQ_eval u hu]
    simp [P, eval_mul, eval_pow, eval_X]
  let c : USet F E → F :=
    fun u ↦ if hu : u ∈ B then (exists_algebraMap_eq_of_pow_card_eq (hcE_pow u hu)).choose else 0
  have hc_alg : ∀ u ∈ B, algebraMap F E (c u) = cE u := fun u hu ↦ by
    simpa [c, hu] using (exists_algebraMap_eq_of_pow_card_eq (hcE_pow u hu)).choose_spec
  have hc_supp : ∀ u : USet F E, c u ≠ 0 ↔ u ∈ B := fun u ↦ by
    by_cases hu : u ∈ B
    · exact ⟨fun _ ↦ hu, fun _ h0 ↦ hcE_ne u hu (hc_alg u hu ▸ by rw [h0, map_zero])⟩
    · simp [c, hu]
  refine ⟨hB, c, (mem_unitCircleBCHCode_iff_sum_eq_zero hF hE hβ).mpr fun s hs1 hs4 ↦ ?_,
    fun u ↦ (hc_supp u).symm⟩
  have hpow : ∑ u ∈ B, (algebraMap F E (c u) * (((u : Eˣ) : E))⁻¹ ^ s) ^ Fintype.card F = 0 := by
    have h := sum_pow_two_pow m B fun u ↦ cE u * (((u : Eˣ) : E))⁻¹ ^ s
    rw [hcE_sum s hs1 hs4, zero_pow (pow_ne_zero m two_ne_zero)] at h
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [hc_alg u hu], hF, ← h]
  symm; rw [← hpow]
  calc ∑ u ∈ B, (algebraMap F E (c u) * (((u : Eˣ) : E))⁻¹ ^ s) ^ Fintype.card F
      = ∑ u ∈ B, algebraMap F E (c u) * (((u : Eˣ) : E)) ^ s := Finset.sum_congr rfl fun u _ ↦ by
        simp only [mul_pow, ← map_pow, FiniteField.pow_card, inv_pow, pow_right_comm _ s,
          unitVal_pow_card_eq_inv, inv_inv]
    _ = ∑ u : USet F E, algebraMap F E (c u) * (((u : Eˣ) : E)) ^ s :=
        Finset.sum_subset (Finset.subset_univ B) fun u _ hu ↦ by
          simp [show c u = 0 from by_contra fun hne ↦ hu ((hc_supp u).mp hne)]

private lemma weightSupport_forward [DecidableEq F] {k : ℕ} (hk3 : 3 ≤ k) (hk6 : k ≤ 6)
    {B : Finset (USet F E)} (hB : B.card = k) {c : USet F E → F}
    (hc : c ∈ unitCircleBCHCode hF hE hβ 4) (hsupp : ∀ u, u ∈ B ↔ c u ≠ 0) :
    supportU c = B ∧ hammingNorm c = k ∧ espEval (k - 3) B = 0 := by
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have hB0 : B = ∅ := by ext u; simpa [h0] using hsupp u
    simp [hB0] at hB; omega
  have hsupp_eq : supportU c = B := by ext u; rw [mem_supportU_iff, hsupp u]
  have hwt : hammingNorm c = k := by rw [← card_supportU_eq_hammingNorm, hsupp_eq, hB]
  have h3 := espEval_card_sub_three_eq_zero_of_mem_unitCircleBCHCode_four hF hE hβ hc hc0
    (by omega) (by omega)
  rw [hwt, hsupp_eq] at h3; exact ⟨hsupp_eq, hwt, h3⟩

/-- **Lemma 4.2(ii), part 1** (``, `main.tex` line 581):
$\mathcal{B}_5(\mathcal{C}^u) = \mathcal{B}_{\sigma_{5,2}, q+1}$. -/
theorem weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks :
    weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)) 5 = espBlocks F (E := E) 5 2 := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  ext B; rw [mem_weightSupportBlocks_iff, mem_espBlocks_iff]; constructor
  · rintro ⟨hB5, c, hc, hsupp⟩
    exact ⟨hB5, (weightSupport_forward hF hE hβ (by omega) (by omega) hB5 hc hsupp).2.2⟩
  · rintro ⟨hB5, hB2⟩
    have hB3 : espEval 3 B = 0 := by
      simpa [hB5, hB2, zero_pow Fintype.card_ne_zero] using
        espEval_card_sub_eq_mul_pow hF (B := B) (l := 2) (by omega)
    have hB4 : espEval 4 B = espEval 5 B * (espEval 1 B) ^ Fintype.card F := by
      simpa [hB5] using espEval_card_sub_eq_mul_pow hF (B := B) (l := 1) (by omega)
    let f : USet F E → E := fun u ↦ ((u : Eˣ) : E) + espEval 1 B
    refine exists_mem_unitCircleBCHCode_of_poly hF hE hβ (by decide) (by decide) hB5 f
      (X + C (espEval 1 B)) (fun u hu ↦ ?_) (fun u hu ↦ ?_) ?_ (fun u _ ↦ by simp [f])
    · have h1_er : espEval 1 B = espEval 1 (B.erase u) + ((u : Eˣ) : E) := by
        simpa [espEval_zero] using espEval_eq_erase_add_mul 0 hu
      dsimp only [f]; rw [h1_er, add_comm (espEval 1 (B.erase u)), ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
      exact espEval_one_ne_zero_of_card_four hF (by rw [Finset.card_erase_of_mem hu, hB5])
    · have hu0 := unitVal_ne_zero u; have hs5_0 : espEval 5 B ≠ 0 := hB5 ▸ espEval_card_ne_zero B
      have hprod0 := prod_add_eq_sum_espEval ((u : Eˣ) : E) B
      rw [Finset.prod_eq_zero hu (CharTwo.add_self_eq_zero _), hB5] at hprod0
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.reduceSub, espEval_zero, hB2, hB3, hB4, mul_zero, add_zero, mul_one, one_mul,
        pow_one, pow_zero] at hprod0
      have hrel : ((u : Eˣ) : E) ^ 4 * f u =
          espEval 5 B * (1 + (espEval 1 B) ^ Fintype.card F * ((u : Eˣ) : E)) :=
        CharTwo.add_eq_zero.mp <| (by dsimp only [f]; ring : ((u : Eˣ) : E) ^ 4 * f u +
          espEval 5 B * (1 + (espEval 1 B) ^ Fintype.card F * ((u : Eˣ) : E)) =
          ((u : Eˣ) : E) ^ 5 + ((u : Eˣ) : E) ^ 4 * espEval 1 B + ((u : Eˣ) : E) *
            (espEval 5 B * (espEval 1 B) ^ Fintype.card F) + espEval 5 B).trans hprod0.symm
      have hp := add_pow_two_pow m ((u : Eˣ) : E) (espEval 1 B)
      rw [← hF, unitVal_pow_card_eq_inv] at hp; rw [eq_div_iff hs5_0, show 8 - 5 = 3 from rfl]
      calc f u ^ Fintype.card F * espEval 5 B = ((u : Eˣ) : E)⁻¹ *
            (espEval 5 B * (1 + (espEval 1 B) ^ Fintype.card F * ((u : Eˣ) : E))) := by
              dsimp only [f]; rw [hp]; field_simp [hu0]
        _ = ((u : Eˣ) : E) ^ 3 * f u := by rw [← hrel]; field_simp [hu0]
    · have h1 : (X + C (espEval 1 B) : E[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (by simp); omega

/-- For odd $m$, `unitCircleBCHCode hF hE hβ 4` has no weight-$5$ support blocks. -/
theorem weightSupportBlocks_unitCircleBCHCode_four_five_eq_empty_of_odd (hm : Odd m) :
    weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)) 5 = ∅ := by
  rw [weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks,
    espBlocks_five_two_eq_empty_of_odd hF hE hm]

/-- For odd $m$, no codeword in `unitCircleBCHCode hF hE hβ 4` has Hamming weight $5$. -/
theorem hammingNorm_ne_five_of_mem_unitCircleBCHCode_four_of_odd [DecidableEq F] (hm : Odd m)
    {c : rootsOfUnity (Fintype.card F + 1) E → F} (hc : c ∈ unitCircleBCHCode hF hE hβ 4) :
    hammingNorm c ≠ 5 := fun hw ↦ by
  have hmem : supportU c ∈ weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)) 5 :=
    mem_weightSupportBlocks.mpr ⟨c, hc, hw, (supportU_eq_filter c).symm⟩
  rw [weightSupportBlocks_unitCircleBCHCode_four_five_eq_empty_of_odd hF hE hβ hm] at hmem
  exact Finset.notMem_empty _ hmem

/-- **Lemma 4.2(ii), part 2** (``, `main.tex` line 581):
$\mathcal{B}_6(\mathcal{C}^u) = \mathcal{B}_{\sigma_{6,3}, q+1} \setminus
\mathcal{B}^0_{\sigma_{6,3}, q+1}$ (holding for all $m$, and in particular for even $m$). -/
theorem weightSupportBlocks_unitCircleBCHCode_four_six_eq_sdiff
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] :
    weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)) 6 =
      espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E := by
  classical
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  ext B; rw [mem_weightSupportBlocks_iff, Finset.mem_sdiff, mem_espBlocks_iff,
    mem_espZeroSixBlocks_iff]; constructor
  · rintro ⟨hB6, c, hc, hsupp⟩
    obtain ⟨hsupp_eq, _, h3⟩ := weightSupport_forward hF hE hβ (by omega) (by omega) hB6 hc hsupp
    refine ⟨⟨hB6, h3⟩, fun ⟨_, u₀, hu₀B, hu₀2⟩ ↦ ?_⟩
    let y : USet F E → E := fun u ↦ algebraMap F E (c u) * (((u : Eˣ) : E))⁻¹ ^ 3
    let Q : E[X] := ∏ w ∈ B.erase u₀, (X + C ((w : Eˣ) : E))
    have hLHS : ∑ u ∈ B, y u * Q.eval ((u : Eˣ) : E) =
        y u₀ * ∏ w ∈ B.erase u₀, (((u₀ : Eˣ) : E) + ((w : Eˣ) : E)) := by
      have hQ : ∀ u ∈ B, Q.eval ((u : Eˣ) : E) = if u = u₀ then
          ∏ w ∈ B.erase u₀, (((u₀ : Eˣ) : E) + ((w : Eˣ) : E)) else 0 := fun u hu ↦ by
        simp only [Q, eval_prod, eval_add, eval_X, eval_C]; split_ifs with heq
        · subst heq; rfl
        · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨heq, hu⟩) (CharTwo.add_self_eq_zero _)
      rw [Finset.sum_congr rfl fun u hu ↦ congrArg (y u * ·) (hQ u hu),
        Finset.sum_eq_single u₀ (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hu₀B h)]; simp
    have hRHS : ∑ u ∈ B, y u * Q.eval ((u : Eˣ) : E) =
        espEval 2 (B.erase u₀) * ∑ u ∈ B, algebraMap F E (c u) := by
      have hQ_exp : ∀ u : USet F E, Q.eval ((u : Eˣ) : E) =
          ∑ l ∈ Finset.range 6, (((u : Eˣ) : E)) ^ (5 - l) * espEval l (B.erase u₀) := fun u ↦ by
        have hp := prod_add_eq_sum_espEval ((u : Eˣ) : E) (B.erase u₀)
        rw [Finset.card_erase_of_mem hu₀B, hB6] at hp; simpa [Q, eval_prod] using hp
      calc ∑ u ∈ B, y u * Q.eval ((u : Eˣ) : E)
          = ∑ l ∈ Finset.range 6, espEval l (B.erase u₀) *
              ∑ u ∈ B, y u * (((u : Eˣ) : E)) ^ (5 - l) := by
            simp_rw [hQ_exp, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = espEval 2 (B.erase u₀) * ∑ u ∈ B, algebraMap F E (c u) := by
            rw [Finset.sum_eq_single 2 (fun l hl _ ↦ by
                have hl5 : l < 6 := Finset.mem_range.mp hl
                rw [← hsupp_eq, sum_shift_mul_pow_eq hF hE hβ hc (by omega)]
                simp [show 5 - l ≠ 3 by omega]) (fun h ↦ absurd (by decide) h),
              show (5 - 2 : ℕ) = 3 from rfl, ← hsupp_eq, sum_shift_mul_pow_eq hF hE hβ hc
                (by decide)]
            simp [hsupp_eq]
    have hy0 : y u₀ ≠ 0 := mul_ne_zero
      (by simpa using (algebraMap F E).injective.ne ((hsupp u₀).mp hu₀B))
      (pow_ne_zero 3 (inv_ne_zero (unitVal_ne_zero u₀)))
    exact mul_ne_zero hy0 (prod_erase_add_ne_zero B u₀)
      (hLHS.symm.trans (hRHS.trans (by rw [hu₀2, zero_mul])))
  · rintro ⟨⟨hB6, hB3⟩, hnot0⟩
    let Q : E[X] := X ^ 2 + C (espEval 1 B) * X + C (espEval 2 B)
    refine exists_mem_unitCircleBCHCode_of_poly hF hE hβ (by decide) (by decide) hB6
      (fun u ↦ espEval 2 (B.erase u)) Q (fun u hu h0 ↦ hnot0 ⟨hB6, u, hu, h0⟩)
      (fun u hu ↦ ?_) ?_ fun u hu ↦ ?_
    · have hs6_0 : espEval 6 B ≠ 0 := hB6 ▸ espEval_card_ne_zero B
      have hcard5 : (B.erase u).card = 5 := by rw [Finset.card_erase_of_mem hu, hB6]
      have h3_er : espEval 3 (B.erase u) = ((u : Eˣ) : E) * espEval 2 (B.erase u) :=
        CharTwo.add_eq_zero.mp (by simpa [hB3] using (espEval_eq_erase_add_mul 2 hu).symm)
      have hrec := espEval_card_sub_eq_mul_pow hF (B := B.erase u) (l := 2) (by omega)
      simp only [hcard5, Nat.reduceSub] at hrec
      have h5_er : ((u : Eˣ) : E) * espEval 5 (B.erase u) = espEval 6 B := by
        rw [← hcard5, espEval_card, Finset.mul_prod_erase B (fun w : USet F E ↦ ((w : Eˣ) : E)) hu,
          ← hB6, espEval_card]
      rw [eq_div_iff hs6_0, ← h5_er]
      calc (espEval 2 (B.erase u)) ^ Fintype.card F * (((u : Eˣ) : E) * espEval 5 (B.erase u))
          = (espEval 5 (B.erase u) * (espEval 2 (B.erase u)) ^ Fintype.card F) *
              ((u : Eˣ) : E) := by ring
        _ = ((u : Eˣ) : E) ^ (8 - 6) * espEval 2 (B.erase u) := by rw [← hrec, h3_er]; ring
    · have h1 : Q.natDegree ≤ 2 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
          (max_le (natDegree_X_pow_le 2) ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
      omega
    · have h1 := espEval_eq_erase_add_mul 0 hu; have h2 := espEval_eq_erase_add_mul 1 hu
      simp only [Nat.reduceAdd, espEval_zero, mul_one, Q, eval_add, eval_pow, eval_X, eval_mul,
        eval_C] at h1 h2 ⊢; rw [h1, h2]
      calc _ = espEval 2 (B.erase u) + (((u : Eˣ) : E) ^ 2 + ((u : Eˣ) : E) ^ 2) +
              (((u : Eˣ) : E) * espEval 1 (B.erase u) +
                ((u : Eˣ) : E) * espEval 1 (B.erase u)) := by ring
        _ = espEval 2 (B.erase u) := by simp [CharTwo.add_self_eq_zero]

/-- **Lemma 4.2(i)** (``, `main.tex` line 580): for odd $m$,
$\mathcal{B}_6(\mathcal{C}^u) = \mathcal{B}_{\sigma_{6,3}, q+1}$. -/
theorem weightSupportBlocks_unitCircleBCHCode_four_six_of_odd (hm : Odd m) :
    weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)) 6 = espBlocks F (E := E) 6 3 := by
  classical
  rw [weightSupportBlocks_unitCircleBCHCode_four_six_eq_sdiff hF hE hβ]
  refine Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_right.mpr fun B hBz _ ↦ ?_)
  obtain ⟨hB6, u, hu, hu2⟩ := mem_espZeroSixBlocks_iff.mp hBz
  exact espEval_two_ne_zero_of_odd hF hE hm (by rw [Finset.card_erase_of_mem hu, hB6]) hu2

/-- Coordinate-reindexed isomorphism $\mathcal{B}_5(\mathcal{C}_{(q, q+1, 4, 1)}) \simeq
\mathcal{B}_{\sigma_{5,2}, q+1}$. -/
noncomputable def iso_weightSupportBlocks_bchCode_four_five :
    SteinerTriple.Iso (weightSupportBlocks (narrowSenseCyclicBCHCode F (Fintype.card F + 1)
      (((β : Eˣ) : E)) 4 : Set (Fin (Fintype.card F + 1) → F)) 5) (espBlocks F (E := E) 5 2) :=
  (weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks hF hE hβ) ▸
    narrowSenseBCHSupportIso hF hE hβ 4 5

/-- Coordinate-reindexed isomorphism for Lemma 4.2(i) (odd $m$):
$\mathcal{B}_6(\mathcal{C}_{(q, q+1, 4, 1)}) \simeq \mathcal{B}_{\sigma_{6,3}, q+1}$. -/
noncomputable def iso_weightSupportBlocks_bchCode_four_six_of_odd (hm : Odd m) :
    SteinerTriple.Iso (weightSupportBlocks (narrowSenseCyclicBCHCode F (Fintype.card F + 1)
      (((β : Eˣ) : E)) 4 : Set (Fin (Fintype.card F + 1) → F)) 6) (espBlocks F (E := E) 6 3) :=
  (weightSupportBlocks_unitCircleBCHCode_four_six_of_odd hF hE hβ hm) ▸
    narrowSenseBCHSupportIso hF hE hβ 4 6

/-- Coordinate-reindexed isomorphism for Lemma 4.2(ii):
$\mathcal{B}_6(\mathcal{C}_{(q, q+1, 4, 1)}) \simeq
\mathcal{B}_{\sigma_{6,3}, q+1} \setminus \mathcal{B}^0_{\sigma_{6,3}, q+1}$. -/
noncomputable def iso_weightSupportBlocks_bchCode_four_six_eq_sdiff
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)] :
    SteinerTriple.Iso (weightSupportBlocks (narrowSenseCyclicBCHCode F (Fintype.card F + 1)
      (((β : Eˣ) : E)) 4 : Set (Fin (Fintype.card F + 1) → F)) 6)
      (espBlocks F (E := E) 6 3 \ espZeroSixBlocks F E) :=
  (weightSupportBlocks_unitCircleBCHCode_four_six_eq_sdiff hF hE hβ) ▸
    narrowSenseBCHSupportIso hF hE hβ 4 6

end WeightSupports

/-! ### 3. Lemma 4.1 (``): Parameters, Minimum Distances, and NMDS / A²MDS Properties -/

section LemmaFourOne

private lemma card_ge_sixteen_of_le {F : Type*} [Fintype F] {m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hm : 4 ≤ m) : 16 ≤ Fintype.card F := by
  simpa using hF ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hm

private lemma isPermutationEquivalent_euclideanDual_of_map_funCongrLeft
    {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] (e : ι ≃ κ) (C : LinearCode F ι) :
    IsPermutationEquivalent C.euclideanDual
      ((C.map (LinearEquiv.funCongrLeft F F e.symm).toLinearMap).euclideanDual) := by
  refine isPermutationEquivalent_iff.mpr ⟨e, ?_⟩
  ext y; rw [Submodule.mem_map, Submodule.mem_euclideanDual]
  have hdot : ∀ x : ι → F, ((LinearEquiv.funCongrLeft F F e.symm : (ι → F) →ₗ[F] (κ → F)) x) ⬝ᵥ
      y = x ⬝ᵥ (y ∘ e) := fun x ↦ by
    simp only [dotProduct, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
    rw [← Equiv.sum_comp e.symm (fun i ↦ x i * (y ∘ e) i)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  constructor
  · rintro ⟨x, hx, rfl⟩ z hz; rcases Submodule.mem_map.mp hz with ⟨w, hw, rfl⟩
    rw [hdot]; simpa [Function.comp_def] using Submodule.mem_euclideanDual.mp hx w hw
  · intro hy; refine ⟨y ∘ e, Submodule.mem_euclideanDual.mpr fun w hw ↦ ?_, by ext k; simp⟩
    rw [← hdot w]; exact hy _ (Submodule.mem_map_of_mem hw)

section CodeEquivAndDualDim

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
  (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
  {β : rootsOfUnity (Fintype.card F + 1) E}
  (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1))
include hF hE hβ

theorem isPermutationEquivalent_bchCode_four_unitCircleBCHCode :
    IsPermutationEquivalent (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4)
      (unitCircleBCHCode hF hE hβ 4) :=
  isPermutationEquivalent_iff.mpr ⟨bchCoordEquiv hF hE hβ, (unitCircleBCHCode_def hF hE hβ 4).symm⟩

theorem isPermutationEquivalent_euclideanDual_bchCode_four_unitCircleBCHCode :
    IsPermutationEquivalent
      (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4).euclideanDual
      (unitCircleBCHCode hF hE hβ 4).euclideanDual := by
  rw [unitCircleBCHCode_def]
  exact isPermutationEquivalent_euclideanDual_of_map_funCongrLeft (bchCoordEquiv hF hE hβ) _

theorem finrank_euclideanDual_unitCircleBCHCode_four (hm : 4 ≤ m) :
    Module.finrank F (unitCircleBCHCode hF hE hβ 4).euclideanDual = 6 := by
  rw [euclideanDual_unitCircleBCHCode_four_eq_traceCode, finrank_traceCode_cyclicCode123 hF hE hm]

theorem finrank_euclideanDual_narrowSenseBCHCode_four (hm : 4 ≤ m) :
    Module.finrank F
      (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4).euclideanDual = 6 := by
  rw [(isPermutationEquivalent_euclideanDual_bchCode_four_unitCircleBCHCode hF hE hβ).finrank_eq,
    finrank_euclideanDual_unitCircleBCHCode_four hF hE hβ hm]

private lemma unitCircleBCHCode_four_ne_bot (hm : 4 ≤ m) : unitCircleBCHCode hF hE hβ 4 ≠ ⊥ := by
  have _ := card_ge_sixteen_of_le hF hm; have hdim := finrank_unitCircleBCHCode_four hF hE hm hβ
  intro hbot; rw [hbot, finrank_bot] at hdim; omega
private lemma narrowSenseBCHCode_four_ne_bot (hm : 4 ≤ m) :
    narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 ≠ ⊥ := by
  have _ := card_ge_sixteen_of_le hF hm; have hdim := finrank_narrowSenseBCHCode_four hF hE hm hβ
  intro hbot; rw [hbot, finrank_bot] at hdim; omega

section WithDecidableAndFourLeM
variable [DecidableEq F] (hm : 4 ≤ m)
include hm

private lemma four_le_hammingMinDist_unitCircleBCHCode_four :
    4 ≤ (unitCircleBCHCode hF hE hβ 4 : Set (USet F E → F)).hammingMinDist := by
  have _ := card_ge_sixteen_of_le hF hm
  have hle := le_hammingMinDist_narrowSenseCyclicBCHCode (F := F) (n := Fintype.card F + 1) (δ := 4)
    hβ (by decide : 2 ≤ 4) (by omega) (narrowSenseBCHCode_four_ne_bot hF hE hβ hm)
  rwa [(isPermutationEquivalent_bchCode_four_unitCircleBCHCode hF hE hβ).hammingMinDist_eq] at hle
private lemma five_le_hammingNorm_of_mem_unitCircleBCHCode_four {c : USet F E → F}
    (hc : c ∈ unitCircleBCHCode hF hE hβ 4) (hc0 : c ≠ 0) : 5 ≤ hammingNorm c := by
  have hw4 := (four_le_hammingMinDist_unitCircleBCHCode_four hF hE hβ hm).trans
    (Set.hammingMinDist_le_hammingNorm (unitCircleBCHCode hF hE hβ 4).zero_mem hc hc0)
  have hne4 := hammingNorm_ne_four_of_mem_unitCircleBCHCode_four hF hE hβ hc; omega
private lemma hammingMinDist_unitCircleBCHCode_four_eq_of_bounds {k : ℕ} (hk0 : 0 < k)
    {B : Finset (USet F E)}
    (hB : B ∈ weightSupportBlocks (unitCircleBCHCode hF hE hβ 4 : Set (USet F E → F)) k)
    (hlb : ∀ c ∈ unitCircleBCHCode hF hE hβ 4, c ≠ 0 → k ≤ hammingNorm c) :
    (unitCircleBCHCode hF hE hβ 4 : Set (USet F E → F)).hammingMinDist = k := by
  have hCu_ne : (unitCircleBCHCode hF hE hβ 4).toAddSubgroup ≠ ⊥ := fun h ↦
    unitCircleBCHCode_four_ne_bot hF hE hβ hm (Submodule.toAddSubgroup_injective h)
  have hlo : k ≤ (unitCircleBCHCode hF hE hβ 4 : Set (USet F E → F)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hCu_ne]; exact hlb
  obtain ⟨c, hc, hwt, _⟩ := mem_weightSupportBlocks.mp hB
  have hhi := (Set.hammingMinDist_le_hammingNorm (unitCircleBCHCode hF hE hβ 4).zero_mem hc
    (hammingNorm_ne_zero_iff.mp (by omega))).trans_eq hwt; omega

/-- **Lemma 4.1 (odd $m$ minimum distance)**: for $m \ge 4$ odd, `unitCircleBCHCode hF hE hβ 4`
has minimum distance $6$. -/
theorem hammingMinDist_unitCircleBCHCode_four_of_odd (hm_odd : Odd m) :
    (unitCircleBCHCode hF hE hβ 4 :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)).hammingMinDist = 6 := by
  have _ := card_ge_sixteen_of_le hF hm; have hm5 : 5 ≤ m := by rcases hm_odd with ⟨k, rfl⟩; omega
  obtain ⟨B, hB⟩ := (isTDesign_espBlocks_six_three_of_odd hF hE hm_odd hm5).nonempty (by omega)
  rw [← weightSupportBlocks_unitCircleBCHCode_four_six_of_odd hF hE hβ hm_odd] at hB
  exact hammingMinDist_unitCircleBCHCode_four_eq_of_bounds hF hE hβ hm (by decide) hB
    fun _ hc hc0 ↦ by
      have hw5 := five_le_hammingNorm_of_mem_unitCircleBCHCode_four hF hE hβ hm hc hc0
      have hne5 := hammingNorm_ne_five_of_mem_unitCircleBCHCode_four_of_odd hF hE hβ hm_odd hc
      omega

/-- **Lemma 4.1 (even $m$ minimum distance)**: for $m \ge 4$ even, `unitCircleBCHCode hF hE hβ 4`
has minimum distance $5$. -/
theorem hammingMinDist_unitCircleBCHCode_four_of_even (hm_even : Even m) :
    (unitCircleBCHCode hF hE hβ 4 :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)).hammingMinDist = 5 := by
  have _ := card_ge_sixteen_of_le hF hm
  obtain ⟨B, hB⟩ := (isSteinerSystem_espBlocks_five_two hF hE hm_even).isTDesign.nonempty (by omega)
  rw [← weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks hF hE hβ] at hB
  exact hammingMinDist_unitCircleBCHCode_four_eq_of_bounds hF hE hβ hm (by decide) hB
    fun _ hc hc0 ↦ five_le_hammingNorm_of_mem_unitCircleBCHCode_four hF hE hβ hm hc hc0

theorem hammingMinDist_unitCircleBCHCode_four :
    (unitCircleBCHCode hF hE hβ 4 :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)).hammingMinDist = if Odd m then 6 else 5 := by
  split_ifs with h
  · exact hammingMinDist_unitCircleBCHCode_four_of_odd hF hE hβ hm h
  · exact hammingMinDist_unitCircleBCHCode_four_of_even hF hE hβ hm (Nat.not_odd_iff_even.mp h)

theorem hammingMinDist_narrowSenseBCHCode_four_of_odd (hm_odd : Odd m) :
    (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 :
      Set (Fin (Fintype.card F + 1) → F)).hammingMinDist = 6 :=
  (isPermutationEquivalent_bchCode_four_unitCircleBCHCode hF hE hβ).hammingMinDist_eq.trans
    (hammingMinDist_unitCircleBCHCode_four_of_odd hF hE hβ hm hm_odd)
theorem hammingMinDist_narrowSenseBCHCode_four_of_even (hm_even : Even m) :
    (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 :
      Set (Fin (Fintype.card F + 1) → F)).hammingMinDist = 5 :=
  (isPermutationEquivalent_bchCode_four_unitCircleBCHCode hF hE hβ).hammingMinDist_eq.trans
    (hammingMinDist_unitCircleBCHCode_four_of_even hF hE hβ hm hm_even)
theorem hammingMinDist_narrowSenseBCHCode_four :
    (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4 :
      Set (Fin (Fintype.card F + 1) → F)).hammingMinDist = if Odd m then 6 else 5 :=
  (isPermutationEquivalent_bchCode_four_unitCircleBCHCode hF hE hβ).hammingMinDist_eq.trans
    (hammingMinDist_unitCircleBCHCode_four hF hE hβ hm)

/-- **Lemma 4.1 (dual minimum distance)**: for $m \ge 4$, the Euclidean dual of
`unitCircleBCHCode hF hE hβ 4` has minimum distance $|F| - 5$. -/
theorem hammingMinDist_euclideanDual_unitCircleBCHCode_four :
    ((unitCircleBCHCode hF hE hβ 4).euclideanDual :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)).hammingMinDist = Fintype.card F - 5 := by
  have _ := card_ge_sixteen_of_le hF hm
  have hdual_ne : ((unitCircleBCHCode hF hE hβ 4).euclideanDual).toAddSubgroup ≠ ⊥ := fun h ↦ by
    have hbot : (unitCircleBCHCode hF hE hβ 4).euclideanDual = ⊥ :=
      Submodule.toAddSubgroup_injective h
    have hdim := finrank_euclideanDual_unitCircleBCHCode_four hF hE hβ hm
    rw [hbot, finrank_bot] at hdim; omega
  have hlb : Fintype.card F - 5 ≤ ((unitCircleBCHCode hF hE hβ 4).euclideanDual :
      Set (USet F E → F)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hdual_ne]
    rintro x hx hx0
    rw [Submodule.mem_toAddSubgroup, euclideanDual_unitCircleBCHCode_four_eq_traceCode,
      mem_traceCode_cyclicCode123_iff hF hE] at hx
    obtain ⟨a, b, d, rfl⟩ := hx
    exact card_sub_five_le_hammingNorm_traceWord123 hF hE fun h0 ↦ by
      rcases Prod.ext_iff.mp h0 with ⟨rfl, h0'⟩; rcases Prod.ext_iff.mp h0' with ⟨rfl, rfl⟩
      exact hx0 (funext fun _ ↦ by simp)
  obtain ⟨B, hB⟩ : (espBlocks F (E := E) 6 3).Nonempty := by
    rcases Nat.even_or_odd m with h | h
    · exact (isTDesign_espBlocks_six_three_of_even hF hE h hm).nonempty (by omega)
    · have hm5 : 5 ≤ m := by rcases h with ⟨k, rfl⟩; omega
      exact (isTDesign_espBlocks_six_three_of_odd hF hE h hm5).nonempty (by omega)
  let s := charTwoSqrt123 (espEval 6 B)
  let x := traceWord123 F (algebraMap F E 1 * espEval 2 B / s)
    (algebraMap F E 1 * espEval 1 B / s) (algebraMap F E 1 / s)
  have hx_mem : x ∈ (unitCircleBCHCode hF hE hβ 4).euclideanDual := by
    rw [euclideanDual_unitCircleBCHCode_four_eq_traceCode, mem_traceCode_cyclicCode123_iff hF hE]
    exact ⟨_, _, _, rfl⟩
  have hwt : hammingNorm x = Fintype.card F - 5 := by
    have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (USet F E)))
      (fun u ↦ x u ≠ 0)
    rw [show (Finset.univ.filter fun u ↦ ¬ x u ≠ 0) = zeroSet x by ext u; simp [mem_zeroSet_iff],
      zeroSet_traceWord123_eq_of_mem_espBlocks_six hF hE hB one_ne_zero,
      (mem_espBlocks_iff.mp hB).1, Finset.card_univ, card_rootsOfUnity_card_add_one hF hE] at hp
    change hammingNorm x + 6 = Fintype.card F + 1 at hp; omega
  exact le_antisymm ((Set.hammingMinDist_le_hammingNorm
    (unitCircleBCHCode hF hE hβ 4).euclideanDual.zero_mem hx_mem
    (hammingNorm_ne_zero_iff.mp (by omega))).trans_eq hwt) hlb

/-- **Lemma 4.1 (dual minimum distance)**: for $m \ge 4$, the Euclidean dual of
`narrowSenseCyclicBCHCode F (Fintype.card F + 1) β 4` has minimum distance $|F| - 5$. -/
theorem hammingMinDist_euclideanDual_narrowSenseBCHCode_four :
    ((narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4).euclideanDual :
      Set (Fin (Fintype.card F + 1) → F)).hammingMinDist = Fintype.card F - 5 :=
  (isPermutationEquivalent_euclideanDual_bchCode_four_unitCircleBCHCode
    hF hE hβ).hammingMinDist_eq.trans
    (hammingMinDist_euclideanDual_unitCircleBCHCode_four hF hE hβ hm)

/-- For odd $m \ge 5$, `unitCircleBCHCode hF hE hβ 4` is Near MDS (`IsNearMDS`). -/
theorem isNearMDS_unitCircleBCHCode_four (hm_odd : Odd m) :
    IsNearMDS (unitCircleBCHCode hF hE hβ 4) := by
  have _ := card_ge_sixteen_of_le hF hm
  rw [isNearMDS_iff, card_rootsOfUnity_card_add_one hF hE,
    finrank_unitCircleBCHCode_four hF hE hm hβ,
    hammingMinDist_unitCircleBCHCode_four_of_odd hF hE hβ hm hm_odd,
    hammingMinDist_euclideanDual_unitCircleBCHCode_four hF hE hβ hm]
  exact ⟨by omega, by omega, by omega, rfl⟩

/-- **Lemma 4.1 (NMDS for odd $m$)**: for odd $m \ge 5$,
`narrowSenseCyclicBCHCode F (|F| + 1) β 4` is Near MDS (`IsNearMDS`). -/
theorem isNearMDS_narrowSenseBCHCode_four (hm_odd : Odd m) :
    IsNearMDS (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4) :=
  (isNearMDS_iff_of_isPermutationEquivalent
    (isPermutationEquivalent_bchCode_four_unitCircleBCHCode hF hE hβ)).mpr
    (isNearMDS_unitCircleBCHCode_four hF hE hβ hm hm_odd)

/-- For even $m \ge 4$, `unitCircleBCHCode hF hE hβ 4` is $\mathrm{A}^2\mathrm{MDS}$
(`HasSingletonDefect _ 2`). -/
theorem hasSingletonDefect_unitCircleBCHCode_four_of_even (hm_even : Even m) :
    HasSingletonDefect (unitCircleBCHCode hF hE hβ 4) 2 := by
  have _ := card_ge_sixteen_of_le hF hm
  rw [hasSingletonDefect_iff, card_rootsOfUnity_card_add_one hF hE,
    finrank_unitCircleBCHCode_four hF hE hm hβ,
    hammingMinDist_unitCircleBCHCode_four_of_even hF hE hβ hm hm_even]
  exact ⟨unitCircleBCHCode_four_ne_bot hF hE hβ hm, by omega⟩

/-- **Lemma 4.1 ($\mathrm{A}^2\mathrm{MDS}$ for even $m$)**: for even $m \ge 4$,
`narrowSenseCyclicBCHCode F (|F| + 1) β 4` has Singleton defect $2$ (`HasSingletonDefect _ 2`). -/
theorem hasSingletonDefect_narrowSenseBCHCode_four_of_even (hm_even : Even m) :
    HasSingletonDefect (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4) 2 :=
  (hasSingletonDefect_iff_of_isMonomialEquivalent
    (isPermutationEquivalent_bchCode_four_unitCircleBCHCode hF hE hβ).isMonomialEquivalent 2).mpr
    (hasSingletonDefect_unitCircleBCHCode_four_of_even hF hE hβ hm hm_even)

/-- **Lemma 4.1 complete parameter summary** (``, `main.tex` lines 571–573). -/
theorem bchCode_four_parameters :
    let C := narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4
    Fintype.card (Fin (Fintype.card F + 1)) = Fintype.card F + 1 ∧
      Module.finrank F C = Fintype.card F - 5 ∧
      (C : Set (Fin (Fintype.card F + 1) → F)).hammingMinDist = (if Odd m then 6 else 5) ∧
      Module.finrank F C.euclideanDual = 6 ∧
      (C.euclideanDual : Set (Fin (Fintype.card F + 1) → F)).hammingMinDist = Fintype.card F - 5 ∧
      (Odd m → IsNearMDS C) ∧ (Even m → HasSingletonDefect C 2) ∧ IsAlmostMDS C.euclideanDual := by
  have _ := card_ge_sixteen_of_le hF hm
  have hdual_ne :
      (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4).euclideanDual ≠ ⊥ :=
    fun h ↦ by
      have hdim := finrank_euclideanDual_narrowSenseBCHCode_four hF hE hβ hm
      rw [h, finrank_bot] at hdim; omega
  refine ⟨Fintype.card_fin _, finrank_narrowSenseBCHCode_four hF hE hm hβ,
    hammingMinDist_narrowSenseBCHCode_four hF hE hβ hm,
    finrank_euclideanDual_narrowSenseBCHCode_four hF hE hβ hm,
    hammingMinDist_euclideanDual_narrowSenseBCHCode_four hF hE hβ hm,
    isNearMDS_narrowSenseBCHCode_four hF hE hβ hm,
    hasSingletonDefect_narrowSenseBCHCode_four_of_even hF hE hβ hm,
    isAlmostMDS_iff.mpr ⟨hdual_ne, by
      rw [finrank_euclideanDual_narrowSenseBCHCode_four hF hE hβ hm,
        hammingMinDist_euclideanDual_narrowSenseBCHCode_four hF hE hβ hm, Fintype.card_fin]; omega⟩⟩

end WithDecidableAndFourLeM
end CodeEquivAndDualDim
end LemmaFourOne
end Papers.arxiv_2106_10903
