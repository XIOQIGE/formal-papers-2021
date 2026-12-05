module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Brunat, Rishi Nath, "A crank-based
   approach to the theory of 3-core partitions", arXiv:2101.01512,
   https://arxiv.org/abs/2101.01512, DOI: https://doi.org/10.1090/proc/15748. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01512.EisensteinCores

/-!
# Generalized Hirschhorn–Sellers Formula and the Multiplicative Identity for $3$-Cores

Formalizes Subsections 5.1 and 5.2 of Brunat–Nath (`arXiv:2101.01512v1`) under standard Lean axioms:

1. **Generalization of the Hirschhorn–Sellers formula**: `piOnePart`, `piTwoPart`,
   `isSquare_piTwoPart_iff_even_padicValNat`, `three_dvd_sub_one_of_isSquare_piTwoPart`,
   `three_mul_hirschhorn_shift_add_one`, and the rational `finprod`, finite-product,
   even-valuation, and cleared-denominator `ℕ` forms (`threeCoreCount_hirschhorn_sellers`,
   `threeCoreCount_hirschhorn_sellers_prod`, `threeCoreCount_hirschhorn_sellers_of_even`,
   `threeCoreCount_hirschhorn_sellers_nat`), plus `threeCoreCount_eq_of_isSquare_no_prime_mod_one`,
   `existsUnique_mod_three_decomp`, `scaleCharVecMap_injective`, `scaleCharVecEquiv`, and
   `scaleThreeCoreEquiv`.
2. **Multiplicative identity and explicit crank bijection $\alpha$**: coprime multiplicativity
   `threeCoreCount_three_mul_mul_add`, `coprime_three_mul_add_one_shift_pow_three`,
   `threeCoreCount_amazing_equality`, factorization concatenation (`qNat_three_mul_mul_add`,
   `exponentBoxProdEquiv`, `xElem_exponentBoxProdEquiv`, `associated_yElem_exponentBoxProdEquiv`),
   and the explicit polynomial bijection $\alpha$ (`alphaCharVecEquiv`, `amazingCharVecEquiv`,
   `amazingThreeCoreEquiv`).

## Source correspondence (`3cores-brunat-nath.tex`, `arXiv:2101.01512v1`)

- Section 1 (, lines 452–467) and Subsection 5.1 (,
  Remark 5.1, lines 1230–1274): `piTwoPart`, `threeCoreCount_hirschhorn_sellers`,
  `threeCoreCount_eq_of_isSquare_no_prime_mod_one`, `scaleCharVecEquiv`, `scaleThreeCoreEquiv`.
- Subsection 5.2 (lines 1276–1332): `threeCoreCount_three_mul_mul_add`,
  `threeCoreCount_amazing_equality`, `qNat_three_mul_mul_add`, `exponentBoxProdEquiv`,
  `xElem_exponentBoxProdEquiv`, `alphaRaw`, `oneAddOmega_mul_rhoMap_alphaMap`,
  `alphaCharVecEquiv`, `amazingCharVecEquiv`, `amazingThreeCoreEquiv`.
  (In line 1300, $x_{\underline{j}}^{(N)} = x_{\underline{j}_1}^{(n)} x_{\underline{j}_2}^{(m)}$ is
  intended rather than $x_{\underline{j}_1}^{(n)} y_{\underline{j}_2}^{(m)}$; in line 1318,
  $(2X, 2Y) \equiv (2, 1) \pmod 3$ is the coordinate residue while $\mathfrak{c}(2X, 2Y) = (1, 0)$;
  see `xElem_exponentBoxProdEquiv`, `mod_three_prodTwo`, `crankMap_prodTwo`, and
  `stepR_iter_five_prodTwo`.)
-/

public section

namespace Papers.arxiv_2101_01512

open EisensteinInt Finset Function
open scoped BigOperators

/-! ### Valuation helpers and $\Pi_1$/$\Pi_2$ prime-power parts -/

private theorem prime_of_modOne (p : primesModThreeOne) : p.1.Prime :=
  (mem_primesModThreeOne_iff.mp p.2).1
private theorem mod_of_modOne (p : primesModThreeOne) : p.1 % 3 = 1 :=
  (mem_primesModThreeOne_iff.mp p.2).2
private theorem prime_of_modTwo (p : primesModThreeTwo) : p.1.Prime :=
  (mem_primesModThreeTwo_iff.mp p.2).1
private theorem mod_of_modTwo (p : primesModThreeTwo) : p.1 % 3 = 2 :=
  (mem_primesModThreeTwo_iff.mp p.2).2
private theorem padicValNat_eq_factorization {p : ℕ} (hp : p.Prime) (m : ℕ) :
    padicValNat p m = m.factorization p := by rw [Nat.padicValNat_def, ← Nat.factorization_def m hp]
private theorem padicValNat_eq_zero_of_not_dvd_of_prime {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) :
    padicValNat p m = 0 := by
  rw [padicValNat_eq_factorization hp, Nat.factorization_eq_zero_of_not_dvd h]
private theorem padicValNat_mul_of_prime {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [padicValNat_eq_factorization hp, padicValNat_eq_factorization hp,
    padicValNat_eq_factorization hp, Nat.factorization_mul ha hb, Finsupp.add_apply]

private theorem mulSupport_subset_split {M : Type*} [One M] (m : ℕ) (hm : m ≠ 0)
    {f : primesModThreeOne → M} (hf : ∀ p : primesModThreeOne, padicValNat p.1 m = 0 → f p = 1) :
    mulSupport f ⊆ (splitFactorFinset m : Set primesModThreeOne) := fun p hp ↦ by
  rw [mem_coe, mem_splitFactorFinset_iff]; by_contra hnot
  exact hp (hf p (padicValNat_eq_zero_of_not_dvd_of_prime (prime_of_modOne p) fun hd ↦
    hnot (mem_primeFactorsModOne_iff.mpr ⟨prime_of_modOne p, hd, hm, mod_of_modOne p⟩)))
private theorem hasFiniteMulSupport_of_modOne {M : Type*} [One M] (m : ℕ) (hm : m ≠ 0)
    {f : primesModThreeOne → M} (hf : ∀ p : primesModThreeOne, padicValNat p.1 m = 0 → f p = 1) :
    HasFiniteMulSupport f :=
  Set.Finite.subset (Finset.finite_toSet _) (mulSupport_subset_split m hm hf)
private theorem hasFiniteMulSupport_of_modTwo {M : Type*} [One M] (m : ℕ) (hm : m ≠ 0)
    {f : primesModThreeTwo → M} (hf : ∀ p : primesModThreeTwo, padicValNat p.1 m = 0 → f p = 1) :
    HasFiniteMulSupport f :=
  Set.Finite.subset (Finset.finite_toSet (inertFactorFinset m)) fun p hp ↦ by
    rw [mem_coe, mem_inertFactorFinset_iff]; by_contra hnot
    exact hp (hf p (padicValNat_eq_zero_of_not_dvd_of_prime (prime_of_modTwo p) fun hd ↦
      hnot (mem_primeFactorsModTwo_iff.mpr ⟨prime_of_modTwo p, hd, hm, mod_of_modTwo p⟩)))

/-- The $\Pi_1$-part of $k$ (with multiplicity): $\prod_{p \in \Pi_1, p \mid k} p^{\nu_p(k)}$. -/
def piOnePart (k : ℕ) : ℕ := ∏ p ∈ primeFactorsModOne k, p ^ padicValNat p k
theorem piOnePart_def (k : ℕ) :
    piOnePart k = ∏ p ∈ primeFactorsModOne k, p ^ padicValNat p k := (rfl)
/-- The $\Pi_2$-part of $k$ (with multiplicity): $\prod_{p \in \Pi_2, p \mid k} p^{\nu_p(k)}$. -/
def piTwoPart (k : ℕ) : ℕ := ∏ p ∈ primeFactorsModTwo k, p ^ padicValNat p k
theorem piTwoPart_def (k : ℕ) :
    piTwoPart k = ∏ p ∈ primeFactorsModTwo k, p ^ padicValNat p k := (rfl)

/-- When $k > 0$ is not divisible by $3$, $k$ factors as `piOnePart k * piTwoPart k`. -/
theorem piOnePart_mul_piTwoPart {k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k) :
    piOnePart k * piTwoPart k = k := by
  have hdisj : Disjoint (primeFactorsModOne k) (primeFactorsModTwo k) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (mem_primeFactorsModOne_iff.mp h1).2.2.2
      have := (mem_primeFactorsModTwo_iff.mp h2).2.2.2; omega
  have hunion : primeFactorsModOne k ∪ primeFactorsModTwo k = k.primeFactors := by
    ext p; simp only [mem_union, mem_primeFactorsModOne_iff, mem_primeFactorsModTwo_iff,
      Nat.mem_primeFactors]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩),
      fun ⟨hp, hd, hk0⟩ ↦ (prime_mem_one_or_two_of_ne_three hp fun heq ↦ h3 (heq ▸ hd)).imp
        (fun h1 ↦ ⟨hp, hd, hk0, (mem_primesModThreeOne_iff.mp h1).2⟩)
        (fun h2 ↦ ⟨hp, hd, hk0, (mem_primesModThreeTwo_iff.mp h2).2⟩)⟩
  rw [piOnePart_def, piTwoPart_def, ← Finset.prod_union hdisj, hunion]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hk.ne']
  rw [Finsupp.prod, Nat.support_factorization]
  exact Finset.prod_congr rfl fun p hp ↦ by
    rw [padicValNat_eq_factorization (Nat.prime_of_mem_primeFactors hp)]

private theorem factorization_piTwoPart (k p : ℕ) :
    (piTwoPart k).factorization p =
      if p ∈ primeFactorsModTwo k then padicValNat p k else 0 := by
  rw [piTwoPart_def, Nat.factorization_prod (fun q hq ↦
    pow_ne_zero _ (mem_primeFactorsModTwo_iff.mp hq).1.ne_zero),
    show (∑ q ∈ primeFactorsModTwo k, (q ^ padicValNat q k).factorization) p =
      ∑ q ∈ primeFactorsModTwo k, (q ^ padicValNat q k).factorization p by simp]
  have hsum : ∀ q ∈ primeFactorsModTwo k,
      (q ^ padicValNat q k).factorization p = if q = p then padicValNat q k else 0 := fun q hq ↦ by
    rw [(mem_primeFactorsModTwo_iff.mp hq).1.factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hsum]; split_ifs with hp
  · rw [Finset.sum_ite_eq' _ _ _]; simp [hp]
  · exact Finset.sum_eq_zero fun q hq ↦ ite_eq_right_iff.mpr fun hqp ↦ absurd (hqp ▸ hq) hp

/-- For $k > 0$, `piTwoPart k` is a square iff $\nu_p(k)$ is even for every $p \in \Pi_2$. -/
theorem isSquare_piTwoPart_iff_even_padicValNat {k : ℕ} (hk : 0 < k) :
    IsSquare (piTwoPart k) ↔ ∀ p : primesModThreeTwo, Even (padicValNat p.1 k) := by
  rw [Nat.isSquare_iff_even_factorization]; refine ⟨fun h p ↦ ?_, fun h p hp ↦ ?_⟩
  · have hp2 := h p.1 (prime_of_modTwo p); rw [factorization_piTwoPart] at hp2
    split_ifs at hp2 with hmem
    · exact hp2
    · rw [padicValNat_eq_zero_of_not_dvd_of_prime (prime_of_modTwo p) fun hd ↦
        hmem (mem_primeFactorsModTwo_iff.mpr ⟨prime_of_modTwo p, hd, hk.ne', mod_of_modTwo p⟩)]
      exact Even.zero
  · rw [factorization_piTwoPart]; split_ifs with hmem
    · exact h ⟨p, mem_primesModThreeTwo_iff.mpr ⟨hp, (mem_primeFactorsModTwo_iff.mp hmem).2.2.2⟩⟩
    · exact Even.zero

/-- If $k > 0$, $3 \nmid k$, and `piTwoPart k` is a square, then $3 \mid k - 1$. -/
theorem three_dvd_sub_one_of_isSquare_piTwoPart {k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    (hm : IsSquare (piTwoPart k)) : 3 ∣ k - 1 := by
  have hprod := piOnePart_mul_piTwoPart hk h3
  have h1 : (piOnePart k : ZMod 3) = 1 := by
    rw [piOnePart_def, Nat.cast_prod]; refine Finset.prod_eq_one fun p hp ↦ ?_
    have hp1 : (p : ZMod 3) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact (mem_primeFactorsModOne_iff.mp hp).2.2.2
    rw [Nat.cast_pow, hp1, one_pow]
  obtain ⟨r, hr⟩ := hm
  have hr0 : (r : ZMod 3) ≠ 0 := fun hz ↦ h3 <| (ZMod.natCast_eq_zero_iff k 3).mp <| by
    rw [← hprod, hr, Nat.cast_mul, Nat.cast_mul, hz, mul_zero, mul_zero]
  have hr_sq : (r : ZMod 3) * (r : ZMod 3) = 1 := by
    generalize (r : ZMod 3) = x at hr0 ⊢; revert x; decide
  have hk1 : (k : ZMod 3) = 1 := by
    rw [← hprod, hr, Nat.cast_mul, Nat.cast_mul, h1, hr_sq, mul_one]
  have hmod : k % 3 = 1 := (ZMod.natCast_eq_natCast_iff k 1 3).mp (by simpa using hk1)
  omega

/-- Arithmetic shift identity $3(kn + (k - 1)/3) + 1 = k(3n + 1)$ when $k > 0$, $3 \nmid k$, and
`piTwoPart k` is a square. -/
theorem three_mul_hirschhorn_shift_add_one {n k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    (hm : IsSquare (piTwoPart k)) :
    3 * (k * n + (k - 1) / 3) + 1 = k * (3 * n + 1) := by
  have hdvd := three_dvd_sub_one_of_isSquare_piTwoPart hk h3 hm
  calc 3 * (k * n + (k - 1) / 3) + 1
    _ = 3 * (k * n) + 3 * ((k - 1) / 3) + 1 := by ring
    _ = 3 * (k * n) + (k - 1) + 1 := by rw [Nat.mul_div_cancel' hdvd]
    _ = k * (3 * n + 1) := by have := Nat.succ_le_of_lt hk; zify [this]; ring

/-! ### Generalized Hirschhorn–Sellers formula and square-shift bijection -/

/-- Under $k > 0$, $3 \nmid k$, and `IsSquare (piTwoPart k)`, $a_3(kn + (k - 1)/3) = 0 \iff
a_3(n) = 0$. -/
theorem threeCoreCount_hirschhorn_eq_zero_iff {n k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    (hm : IsSquare (piTwoPart k)) :
    threeCoreCount (k * n + (k - 1) / 3) = 0 ↔ threeCoreCount n = 0 := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, threeCoreCount_ne_zero_iff, threeCoreCount_ne_zero_iff,
    three_mul_hirschhorn_shift_add_one hk h3 hm]
  have hEvK := (isSquare_piTwoPart_iff_even_padicValNat hk).mp hm
  refine forall_congr' fun p ↦ ?_
  rw [padicValNat_mul_of_prime (prime_of_modTwo p) hk.ne' (by omega), Nat.even_add]
  exact ⟨fun h ↦ h.mp (hEvK p), fun h ↦ ⟨fun _ ↦ h, fun _ ↦ hEvK p⟩⟩

private theorem padicValNat_three_mul_add_one_denom_pos (n p : ℕ) :
    (0 : ℚ) < (padicValNat p (3 * n + 1) + 1 : ℚ) := by positivity

/-- Cleared-denominator natural-number form of the generalized Hirschhorn–Sellers identity. -/
theorem threeCoreCount_hirschhorn_sellers_nat {n k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    (hm : IsSquare (piTwoPart k)) :
    threeCoreCount (k * n + (k - 1) / 3) *
        ∏ p ∈ primeFactorsModOne k, (padicValNat p (3 * n + 1) + 1) =
      threeCoreCount n *
        ∏ p ∈ primeFactorsModOne k, (padicValNat p k + padicValNat p (3 * n + 1) + 1) := by
  by_cases h0 : threeCoreCount n = 0
  · rw [(threeCoreCount_hirschhorn_eq_zero_iff hk h3 hm).mpr h0, h0, zero_mul, zero_mul]
  have h0N := mt (threeCoreCount_hirschhorn_eq_zero_iff hk h3 hm).mp h0
  rw [threeCoreCount_eq_prod_of_even ((threeCoreCount_ne_zero_iff _).mp h0N),
    threeCoreCount_eq_prod_of_even ((threeCoreCount_ne_zero_iff n).mp h0),
    three_mul_hirschhorn_shift_add_one hk h3 hm]
  set A := primeFactorsModOne k; set B := primeFactorsModOne (3 * n + 1)
  have hAB : primeFactorsModOne (k * (3 * n + 1)) = A ∪ B := by
    rw [primeFactorsModOne_def, Nat.primeFactors_mul hk.ne' (by omega), Finset.filter_union,
      ← primeFactorsModOne_def, ← primeFactorsModOne_def]
  have hv_mul : ∀ p ∈ A ∪ B, padicValNat p (k * (3 * n + 1)) + 1 =
      padicValNat p k + padicValNat p (3 * n + 1) + 1 := fun p hp ↦ by
    have hpr := (Finset.mem_union.mp hp).elim
      (fun h ↦ (mem_primeFactorsModOne_iff.mp h).1) (fun h ↦ (mem_primeFactorsModOne_iff.mp h).1)
    rw [padicValNat_mul_of_prime hpr hk.ne' (by omega)]
  rw [hAB, Finset.prod_congr rfl hv_mul, ← Finset.prod_sdiff (Finset.subset_union_left (s₁ := A))]
  have hsdiff : ∏ p ∈ (A ∪ B) \ A, (padicValNat p k + padicValNat p (3 * n + 1) + 1) =
      ∏ p ∈ (A ∪ B) \ A, (padicValNat p (3 * n + 1) + 1) :=
    Finset.prod_congr rfl fun p hp ↦ by
      obtain ⟨hpU, hpA⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpr, -, -, hp3⟩ := mem_primeFactorsModOne_iff.mp
        ((Finset.mem_union.mp hpU).resolve_left hpA)
      rw [padicValNat_eq_zero_of_not_dvd_of_prime hpr fun hd ↦
        hpA (mem_primeFactorsModOne_iff.mpr ⟨hpr, hd, hk.ne', hp3⟩), zero_add]
  have hB_eq : ∏ p ∈ B, (padicValNat p (3 * n + 1) + 1) =
      ∏ p ∈ A ∪ B, (padicValNat p (3 * n + 1) + 1) :=
    Finset.prod_subset Finset.subset_union_right fun p hpU hpB ↦ by
      obtain ⟨hpr, -, -, hp3⟩ := mem_primeFactorsModOne_iff.mp
        ((Finset.mem_union.mp hpU).resolve_right hpB)
      rw [padicValNat_eq_zero_of_not_dvd_of_prime hpr fun hd ↦
        hpB (mem_primeFactorsModOne_iff.mpr ⟨hpr, hd, by omega, hp3⟩), zero_add]
  rw [hsdiff, mul_right_comm, Finset.prod_sdiff Finset.subset_union_left, ← hB_eq]

/-- Finite-product form of the generalized Hirschhorn–Sellers formula over
`primeFactorsModOne k`. -/
theorem threeCoreCount_hirschhorn_sellers_prod {n k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    (hm : IsSquare (piTwoPart k)) :
    (threeCoreCount (k * n + (k - 1) / 3) : ℚ) =
      (threeCoreCount n : ℚ) * ∏ p ∈ primeFactorsModOne k,
        ((padicValNat p k + padicValNat p (3 * n + 1) + 1 : ℚ) /
          (padicValNat p (3 * n + 1) + 1 : ℚ)) := by
  have hden_pos : (0 : ℚ) < ∏ p ∈ primeFactorsModOne k, (padicValNat p (3 * n + 1) + 1 : ℚ) :=
    Finset.prod_pos fun p _ ↦ padicValNat_three_mul_add_one_denom_pos n p
  rw [Finset.prod_div_distrib, ← mul_div_assoc, eq_div_iff hden_pos.ne']
  exact_mod_cast threeCoreCount_hirschhorn_sellers_nat hk h3 hm

/-- Generalized Hirschhorn–Sellers formula over $\Pi_1$: for $k > 0$ not divisible by $3$ whose
$\Pi_2$-part is a square, $a_3(kn + (k - 1)/3) = a_3(n) \prod_{p \in \Pi_1}
\frac{\nu_p(k) + \nu_p(3n + 1) + 1}{\nu_p(3n + 1) + 1}$. -/
theorem threeCoreCount_hirschhorn_sellers {n k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    (hm : IsSquare (piTwoPart k)) :
    (threeCoreCount (k * n + (k - 1) / 3) : ℚ) =
      (threeCoreCount n : ℚ) * ∏ᶠ p : primesModThreeOne,
        ((padicValNat p.1 k + padicValNat p.1 (3 * n + 1) + 1 : ℚ) /
          (padicValNat p.1 (3 * n + 1) + 1 : ℚ)) := by
  rw [threeCoreCount_hirschhorn_sellers_prod hk h3 hm]; congr 1
  rw [finprod_eq_prod_of_mulSupport_subset _ (mulSupport_subset_split k hk.ne' fun p h0 ↦ by
    rw [h0, Nat.cast_zero, zero_add]
    exact div_self (padicValNat_three_mul_add_one_denom_pos n p.1).ne')]
  refine (Finset.prod_bij (fun (p : primesModThreeOne) _ ↦ p.1)
    (fun p hp ↦ mem_splitFactorFinset_iff.mp hp) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun q hq ↦ ?_) (fun _ _ ↦ rfl)).symm
  obtain ⟨hpr, -, -, hq3⟩ := mem_primeFactorsModOne_iff.mp hq
  exact ⟨⟨q, mem_primesModThreeOne_iff.mpr ⟨hpr, hq3⟩⟩, mem_splitFactorFinset_iff.mpr hq, rfl⟩

/-- Generalized Hirschhorn–Sellers formula phrased directly under even $\Pi_2$-valuations of $k$. -/
theorem threeCoreCount_hirschhorn_sellers_of_even {n k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 k)) :
    (threeCoreCount (k * n + (k - 1) / 3) : ℚ) =
      (threeCoreCount n : ℚ) * ∏ᶠ p : primesModThreeOne,
        ((padicValNat p.1 k + padicValNat p.1 (3 * n + 1) + 1 : ℚ) /
          (padicValNat p.1 (3 * n + 1) + 1 : ℚ)) :=
  threeCoreCount_hirschhorn_sellers hk h3 ((isSquare_piTwoPart_iff_even_padicValNat hk).mpr hEven)

/-- When $k > 0$ is a square not divisible by $3$ with no prime factor in $\Pi_1$,
$a_3(kn + (k - 1)/3) = a_3(n)$ for every $n \in \mathbb{N}$. -/
theorem threeCoreCount_eq_of_isSquare_no_prime_mod_one {n k : ℕ} (hk : 0 < k) (hsq : IsSquare k)
    (h3 : ¬ 3 ∣ k) (hno1 : ∀ p : primesModThreeOne, ¬ p.1 ∣ k) :
    threeCoreCount (k * n + (k - 1) / 3) = threeCoreCount n := by
  have hm : IsSquare (piTwoPart k) := (isSquare_piTwoPart_iff_even_padicValNat hk).mpr fun p ↦ by
    rw [padicValNat_eq_factorization (prime_of_modTwo p)]
    exact Nat.isSquare_iff_even_factorization.mp hsq p.1 (prime_of_modTwo p)
  have hempty : primeFactorsModOne k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    obtain ⟨hpr, hd, -, hp3⟩ := mem_primeFactorsModOne_iff.mp hp
    exact hno1 ⟨p, mem_primesModThreeOne_iff.mpr ⟨hpr, hp3⟩⟩ hd
  simpa [hempty] using threeCoreCount_hirschhorn_sellers_nat (n := n) hk h3 hm

/-- For any $k \in \mathbb{N}$ not divisible by $3$, $1 \le k^2$ and $3 \mid k^2 - 1$. -/
theorem three_dvd_sq_sub_one_of_not_dvd_three {k : ℕ} (h3 : ¬ 3 ∣ k) :
    1 ≤ k ^ 2 ∧ 3 ∣ k ^ 2 - 1 := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 : k = 0 ↦ h3 (h0 ▸ dvd_zero 3)
  refine ⟨by nlinarith, ?_⟩
  obtain ⟨q, rfl | rfl⟩ : ∃ q : ℕ, k = 3 * q + 1 ∨ k = 3 * q + 2 := ⟨k / 3, by omega⟩
  · exact ⟨3 * q ^ 2 + 2 * q,
      by rw [show (3 * q + 1) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 by ring]; simp⟩
  · exact ⟨3 * q ^ 2 + 4 * q + 1,
      by rw [show (3 * q + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 by ring]; simp⟩

/-- Every positive integer $k$ not divisible by $3$ has a unique representation $k = 3q +
\varepsilon$ with $q \in \mathbb{N}$ and $\varepsilon \in \{1, -1\}$. -/
theorem existsUnique_mod_three_decomp {k : ℕ} (_hk : 0 < k) (h3 : ¬ 3 ∣ k) :
    ∃! qε : ℕ × ℤ, (qε.2 = 1 ∨ qε.2 = -1) ∧ (k : ℤ) = 3 * (qε.1 : ℤ) + qε.2 := by
  rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with h1 | h2
  · refine ⟨(k / 3, 1), ⟨Or.inl rfl, by omega⟩, fun ⟨q', ε'⟩ ⟨hε', hkq'⟩ ↦ ?_⟩
    rcases hε' with rfl | rfl <;> [exact Prod.ext (by omega) rfl; omega]
  · refine ⟨(k / 3 + 1, -1), ⟨Or.inr rfl, by push_cast; omega⟩, fun ⟨q', ε'⟩ ⟨hε', hkq'⟩ ↦ ?_⟩
    rcases hε' with rfl | rfl <;> [omega; exact Prod.ext (by push_cast at hkq'; omega) rfl]

/-- Raw characteristic-vector scaling $(x, y) \mapsto (\varepsilon k x, \varepsilon(k y + q))$. -/
def scaleCharVecRaw (k q : ℕ) (ε : ℤ) (xy : ℤ × ℤ) : ℤ × ℤ :=
  (ε * (k : ℤ) * xy.1, ε * ((k : ℤ) * xy.2 + (q : ℤ)))
theorem scaleCharVecRaw_def (k q : ℕ) (ε : ℤ) (xy : ℤ × ℤ) :
    scaleCharVecRaw k q ε xy = (ε * (k : ℤ) * xy.1, ε * ((k : ℤ) * xy.2 + (q : ℤ))) := (rfl)
/-- Under $k = 3q + \varepsilon$ ($\varepsilon \in \{1, -1\}$), `thetaRaw` intertwines
`scaleCharVecRaw k q ε` with scalar multiplication by $\varepsilon k$. -/
theorem thetaRaw_scaleCharVecRaw {k q : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hkq : (k : ℤ) = 3 * (q : ℤ) + ε) (xy : ℤ × ℤ) :
    thetaRaw (scaleCharVecRaw k q ε xy) =
      (ε * (k : ℤ) * (thetaRaw xy).1, ε * (k : ℤ) * (thetaRaw xy).2) := by
  rcases hε with rfl | rfl <;> (ext <;> simp only [thetaRaw_def, scaleCharVecRaw, hkq] <;> ring)

/-- `scaleCharVecRaw k q ε` maps $\mathcal{C}_n$ into $\mathcal{C}_{k^2 n + (k^2 - 1)/3}$ whenever
$3 \nmid k$ and $k = 3q + \varepsilon$ ($\varepsilon \in \{1, -1\}$). -/
theorem scaleCharVecRaw_mem_charVecSet {n k q : ℕ} {ε : ℤ} (h3 : ¬ 3 ∣ k)
    (hε : ε = 1 ∨ ε = -1) (hkq : (k : ℤ) = 3 * (q : ℤ) + ε) {xy : ℤ × ℤ} (hxy : xy ∈ charVecSet n) :
    scaleCharVecRaw k q ε xy ∈ charVecSet (k ^ 2 * n + (k ^ 2 - 1) / 3) := by
  rw [← thetaRaw_mem_intSolSet_iff, mem_intSolSet_iff, thetaRaw_scaleCharVecRaw hε hkq]
  have huv := mem_intSolSet_iff.mp (thetaRaw_mem_intSolSet_iff.mpr hxy)
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨hk1, hdvd⟩ := three_dvd_sq_sub_one_of_not_dvd_three h3
  have hshift_nat : 12 * (k ^ 2 * n + (k ^ 2 - 1) / 3) + 4 = k ^ 2 * (12 * n + 4) := by
    calc 12 * (k ^ 2 * n + (k ^ 2 - 1) / 3) + 4
      _ = 12 * (k ^ 2 * n) + 4 * (3 * ((k ^ 2 - 1) / 3)) + 4 := by ring
      _ = 12 * (k ^ 2 * n) + 4 * (k ^ 2 - 1) + 4 := by rw [Nat.mul_div_cancel' hdvd]
      _ = k ^ 2 * (12 * n + 4) := by zify [hk1]; ring
  calc (ε * (k : ℤ) * (thetaRaw xy).1) ^ 2 + 3 * (ε * (k : ℤ) * (thetaRaw xy).2) ^ 2
    _ = ε ^ 2 * (k : ℤ) ^ 2 * ((thetaRaw xy).1 ^ 2 + 3 * (thetaRaw xy).2 ^ 2) := by ring
    _ = (k : ℤ) ^ 2 * (12 * (n : ℤ) + 4) := by rw [hε2, one_mul, huv]; push_cast; rfl
    _ = ((12 * (k ^ 2 * n + (k ^ 2 - 1) / 3) + 4 : ℕ) : ℤ) := by exact_mod_cast hshift_nat.symm

/-- Characteristic-vector map $\mathcal{C}_n \to \mathcal{C}_{k^2 n + (k^2 - 1)/3}$ sending
$(x, y) \mapsto (\varepsilon k x, \varepsilon(k y + q))$. -/
def scaleCharVecMap (n : ℕ) {k q : ℕ} {ε : ℤ} (h3 : ¬ 3 ∣ k) (hε : ε = 1 ∨ ε = -1)
    (hkq : (k : ℤ) = 3 * (q : ℤ) + ε) (xy : charVecSet n) :
    charVecSet (k ^ 2 * n + (k ^ 2 - 1) / 3) :=
  ⟨scaleCharVecRaw k q ε xy.1, scaleCharVecRaw_mem_charVecSet h3 hε hkq xy.2⟩
@[simp, grind =] theorem coe_scaleCharVecMap_apply (n : ℕ) {k q : ℕ} {ε : ℤ} (h3 : ¬ 3 ∣ k)
    (hε : ε = 1 ∨ ε = -1) (hkq : (k : ℤ) = 3 * (q : ℤ) + ε) (xy : charVecSet n) :
    (scaleCharVecMap n h3 hε hkq xy : ℤ × ℤ) = scaleCharVecRaw k q ε xy.1 := (rfl)
/-- For every $k$ not divisible by $3$ with $k = 3q + \varepsilon$ ($\varepsilon \in \{1, -1\}$),
`scaleCharVecMap` is injective. -/
theorem scaleCharVecMap_injective (n : ℕ) {k q : ℕ} {ε : ℤ} (h3 : ¬ 3 ∣ k) (hε : ε = 1 ∨ ε = -1)
    (hkq : (k : ℤ) = 3 * (q : ℤ) + ε) :
    Injective (scaleCharVecMap n h3 hε hkq) := fun xy₁ xy₂ h ↦ by
  have hk_ne : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 : k = 0 ↦ h3 (h0 ▸ dvd_zero 3)
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  have h1 := congrArg (fun z : charVecSet _ ↦ z.1.1) h
  have h2 := congrArg (fun z : charVecSet _ ↦ z.1.2) h
  dsimp only [scaleCharVecMap, scaleCharVecRaw] at h1 h2
  exact Subtype.ext (Prod.ext (mul_left_cancel₀ (mul_ne_zero hε_ne hk_ne) h1)
    (mul_left_cancel₀ hk_ne (add_right_cancel (mul_left_cancel₀ hε_ne h2))))

/-- When $3 \nmid k$ and no prime in $\Pi_1$ divides $k$, `scaleCharVecMap` is bijective. -/
theorem scaleCharVecMap_bijective (n : ℕ) {k q : ℕ} {ε : ℤ} (h3 : ¬ 3 ∣ k) (hε : ε = 1 ∨ ε = -1)
    (hkq : (k : ℤ) = 3 * (q : ℤ) + ε) (hno1 : ∀ p : primesModThreeOne, ¬ p.1 ∣ k) :
    Bijective (scaleCharVecMap n h3 hε hkq) := by
  classical
  let _ : Fintype (charVecSet n) := Fintype.ofFinite _
  let _ : Fintype (charVecSet (k ^ 2 * n + (k ^ 2 - 1) / 3)) := Fintype.ofFinite _
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨scaleCharVecMap_injective n h3 hε hkq, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_charVecSet,
    natCard_charVecSet]
  have hk2_pos : 0 < k ^ 2 := pow_pos (Nat.pos_of_ne_zero fun h0 : k = 0 ↦ h3 (h0 ▸ dvd_zero 3)) 2
  exact (threeCoreCount_eq_of_isSquare_no_prime_mod_one hk2_pos ⟨k, sq k⟩
    (mt Nat.prime_three.dvd_of_dvd_pow h3)
    (fun p hd ↦ hno1 p ((prime_of_modOne p).dvd_of_dvd_pow hd))).symm

/-- Explicit bijection $\mathcal{C}_n \simeq \mathcal{C}_{k^2 n + (k^2 - 1)/3}$ when $3 \nmid k$ and
$k$ has no prime factors in $\Pi_1$. -/
noncomputable def scaleCharVecEquiv (n : ℕ) {k q : ℕ} {ε : ℤ} (h3 : ¬ 3 ∣ k)
    (hε : ε = 1 ∨ ε = -1) (hkq : (k : ℤ) = 3 * (q : ℤ) + ε)
    (hno1 : ∀ p : primesModThreeOne, ¬ p.1 ∣ k) :
    charVecSet n ≃ charVecSet (k ^ 2 * n + (k ^ 2 - 1) / 3) :=
  Equiv.ofBijective (scaleCharVecMap n h3 hε hkq) (scaleCharVecMap_bijective n h3 hε hkq hno1)
@[simp, grind =] theorem coe_scaleCharVecEquiv_apply (n : ℕ) {k q : ℕ} {ε : ℤ} (h3 : ¬ 3 ∣ k)
    (hε : ε = 1 ∨ ε = -1) (hkq : (k : ℤ) = 3 * (q : ℤ) + ε)
    (hno1 : ∀ p : primesModThreeOne, ¬ p.1 ∣ k) (xy : charVecSet n) :
    (scaleCharVecEquiv n h3 hε hkq hno1 xy : ℤ × ℤ) = scaleCharVecRaw k q ε xy.1 := (rfl)
/-- Explicit bijection $\mathcal{E}_n \simeq \mathcal{E}_{k^2 n + (k^2 - 1)/3}$ on $3$-core
partitions when $3 \nmid k$ and $k$ has no prime factors in $\Pi_1$. -/
noncomputable def scaleThreeCoreEquiv (n : ℕ) {k q : ℕ} {ε : ℤ} (h3 : ¬ 3 ∣ k)
    (hε : ε = 1 ∨ ε = -1) (hkq : (k : ℤ) = 3 * (q : ℤ) + ε)
    (hno1 : ∀ p : primesModThreeOne, ¬ p.1 ∣ k) :
    threeCorePartitions n ≃ threeCorePartitions (k ^ 2 * n + (k ^ 2 - 1) / 3) :=
  (threeCoreEquivCharVec n).trans <|
    (scaleCharVecEquiv n h3 hε hkq hno1).trans (threeCoreEquivCharVec _).symm

/-! ### Multiplicative identity $a_3(3n^2 + (3^{k+1} + 2)n + 3^k) = a_3(n)a_3(n + 3^k)$ -/

private theorem padicValNat_eq_zero_or_eq_zero_of_coprime {p a b : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime a b) : padicValNat p a = 0 ∨ padicValNat p b = 0 := by
  by_cases hda : p ∣ a
  · exact Or.inr (padicValNat_eq_zero_of_not_dvd_of_prime hp fun hdb ↦
      hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb)))
  · exact Or.inl (padicValNat_eq_zero_of_not_dvd_of_prime hp hda)
private theorem three_mul_three_mul_mul_add_one (n m : ℕ) :
    3 * (3 * m * n + m + n) + 1 = (3 * n + 1) * (3 * m + 1) := by ring

/-- When $\gcd(3n + 1, 3m + 1) = 1$, all $\Pi_2$-valuations of $3(3mn + m + n) + 1$ are even iff all
$\Pi_2$-valuations of $3n + 1$ and of $3m + 1$ are even. -/
theorem even_primesModThreeTwo_three_mul_mul_add_iff {n m : ℕ}
    (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1)) :
    (∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * (3 * m * n + m + n) + 1))) ↔
      (∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) ∧
        (∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * m + 1))) := by
  rw [three_mul_three_mul_mul_add_one, ← forall_and]; refine forall_congr' fun p ↦ ?_
  rw [padicValNat_mul_of_prime (prime_of_modTwo p) (by omega) (by omega)]
  rcases padicValNat_eq_zero_or_eq_zero_of_coprime (prime_of_modTwo p) hcop with h0 | h0 <;>
    simp [h0]

/-- Multiplicativity of $a_3$ on coprime norms: whenever $\gcd(3n + 1, 3m + 1) = 1$,
$a_3(3mn + m + n) = a_3(n) a_3(m)$. -/
theorem threeCoreCount_three_mul_mul_add {n m : ℕ}
    (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1)) :
    threeCoreCount (3 * m * n + m + n) = threeCoreCount n * threeCoreCount m := by
  by_cases hEvN : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * (3 * m * n + m + n) + 1))
  · obtain ⟨hEv_n, hEv_m⟩ := (even_primesModThreeTwo_three_mul_mul_add_iff hcop).mp hEvN
    rw [threeCoreCount_eq_finprod_of_even hEvN, threeCoreCount_eq_finprod_of_even hEv_n,
      threeCoreCount_eq_finprod_of_even hEv_m]
    refine (finprod_congr fun p ↦ ?_).trans (finprod_mul_distrib
      (hasFiniteMulSupport_of_modOne (3 * n + 1) (by omega) fun p h0 ↦ by rw [h0, zero_add])
      (hasFiniteMulSupport_of_modOne (3 * m + 1) (by omega) fun p h0 ↦ by rw [h0, zero_add]))
    rw [three_mul_three_mul_mul_add_one,
      padicValNat_mul_of_prime (prime_of_modOne p) (by omega) (by omega)]
    rcases padicValNat_eq_zero_or_eq_zero_of_coprime (prime_of_modOne p) hcop with h0 | h0 <;>
      simp [h0]
  · rw [threeCoreCount_eq_zero_of_not_even hEvN]
    rw [even_primesModThreeTwo_three_mul_mul_add_iff hcop, not_and_or] at hEvN
    rcases hEvN with hn | hm <;> [rw [threeCoreCount_eq_zero_of_not_even hn, zero_mul];
      rw [threeCoreCount_eq_zero_of_not_even hm, mul_zero]]

/-- For all $n, k \in \mathbb{N}$, $3n + 1$ and $3(n + 3^k) + 1$ are coprime. -/
theorem coprime_three_mul_add_one_shift_pow_three (n k : ℕ) :
    Nat.Coprime (3 * n + 1) (3 * (n + 3 ^ k) + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (3 * n + 1) (3 * (n + 3 ^ k) + 1)
  have hd1 : d ∣ 3 * n + 1 := Nat.gcd_dvd_left _ _
  have hsum : 3 * (n + 3 ^ k) + 1 = (3 * n + 1) + 3 ^ (k + 1) := by rw [pow_succ']; ring
  have hd_pow : d ∣ 3 ^ (k + 1) := (Nat.dvd_add_right hd1).mp (hsum ▸ Nat.gcd_dvd_right _ _)
  by_contra hd_ne1; have hp : d.minFac.Prime := Nat.minFac_prime hd_ne1
  have hp3 : d.minFac = 3 := ((Nat.dvd_prime Nat.prime_three).mp
    (hp.dvd_of_dvd_pow ((Nat.minFac_dvd d).trans hd_pow))).resolve_left hp.ne_one
  have : 3 ∣ 3 * n + 1 := (hp3 ▸ Nat.minFac_dvd d).trans hd1; omega

private theorem shift_pow_three_index_eq (n k : ℕ) :
    3 * (n + 3 ^ k) * n + (n + 3 ^ k) + n = 3 * n ^ 2 + (3 ^ (k + 1) + 2) * n + 3 ^ k := by
  rw [pow_succ]; ring
/-- Multiplicative identity for $3$-core partition counts, valid for all $n, k \in \mathbb{N}$:
$a_3(3n^2 + (3^{k+1} + 2)n + 3^k) = a_3(n)\, a_3(n + 3^k)$. -/
theorem threeCoreCount_amazing_equality (n k : ℕ) :
    threeCoreCount (3 * n ^ 2 + (3 ^ (k + 1) + 2) * n + 3 ^ k) =
      threeCoreCount n * threeCoreCount (n + 3 ^ k) := by
  rw [← shift_pow_three_index_eq]
  exact threeCoreCount_three_mul_mul_add (coprime_three_mul_add_one_shift_pow_three n k)

/-! ### Factorization concatenation for coprime $3n + 1$ and $3m + 1$ -/

/-- When $\gcd(3n + 1, 3m + 1) = 1$, the inert factor satisfies $q_{3mn + m + n} = q_n q_m$. -/
theorem qNat_three_mul_mul_add {n m : ℕ} (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1)) :
    qNat (3 * m * n + m + n) = qNat n * qNat m := by
  change qNatOf _ = qNatOf _ * qNatOf _; rw [qNatOf_def, qNatOf_def, qNatOf_def]
  refine (finprod_congr fun p ↦ ?_).trans (finprod_mul_distrib
    (hasFiniteMulSupport_of_modTwo (3 * n + 1) (by omega) fun p h0 ↦ by rw [h0]; simp)
    (hasFiniteMulSupport_of_modTwo (3 * m + 1) (by omega) fun p h0 ↦ by rw [h0]; simp))
  rw [three_mul_three_mul_mul_add_one,
    padicValNat_mul_of_prime (prime_of_modTwo p) (by omega) (by omega), ← pow_add]
  rcases padicValNat_eq_zero_or_eq_zero_of_coprime (prime_of_modTwo p) hcop with h0 | h0 <;>
    simp [h0]

private def exponentBoxAdd {n m : ℕ} (jj : exponentBox n × exponentBox m) :
    exponentBox (3 * m * n + m + n) :=
  ⟨fun p ↦ jj.1.1 p + jj.2.1 p, mem_exponentBoxOf_iff.mpr fun p ↦ by
    rw [three_mul_three_mul_mul_add_one,
      padicValNat_mul_of_prime (prime_of_modOne p) (by omega) (by omega)]
    exact Nat.add_le_add (mem_exponentBoxOf_iff.mp jj.1.2 p) (mem_exponentBoxOf_iff.mp jj.2.2 p)⟩
private def exponentBoxProj {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b)
    (f : primesModThreeOne → ℕ) (hf : ∀ p, f p ≤ padicValNat p.1 (a * b)) : exponentBoxOf a :=
  ⟨fun p ↦ if p.1 ∣ a then f p else 0, mem_exponentBoxOf_iff.mpr fun p ↦ by
    split_ifs with hda
    · have hndb : ¬ p.1 ∣ b := fun hdb ↦
        (prime_of_modOne p).ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb))
      have hp := hf p
      rwa [padicValNat_mul_of_prime (prime_of_modOne p) ha hb,
        padicValNat_eq_zero_of_not_dvd_of_prime (prime_of_modOne p) hndb, add_zero] at hp
    · exact Nat.zero_le _⟩
private theorem exponentBoxProj_add_eq {a b : ℕ} (hcop : Nat.Coprime a b) (ja : exponentBoxOf a)
    (jb : exponentBoxOf b) (p : primesModThreeOne) :
    (if p.1 ∣ a then ja.1 p + jb.1 p else 0) = ja.1 p := by
  split_ifs with hda
  · have hndb : ¬ p.1 ∣ b := fun hdb ↦
      (prime_of_modOne p).ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb))
    have h0 := padicValNat_eq_zero_of_not_dvd_of_prime (prime_of_modOne p) hndb
    have := mem_exponentBoxOf_iff.mp jb.2 p; omega
  · have h0 := padicValNat_eq_zero_of_not_dvd_of_prime (prime_of_modOne p) hda
    have := mem_exponentBoxOf_iff.mp ja.2 p; omega
private def exponentBoxSplit {n m : ℕ} (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1))
    (j : exponentBox (3 * m * n + m + n)) : exponentBox n × exponentBox m :=
  (exponentBoxProj (by omega) (by omega) hcop j.1 (fun p ↦ by
      rw [← three_mul_three_mul_mul_add_one]; exact mem_exponentBoxOf_iff.mp j.2 p),
   exponentBoxProj (by omega) (by omega) hcop.symm j.1 (fun p ↦ by
      rw [Nat.mul_comm (3 * m + 1) (3 * n + 1), ← three_mul_three_mul_mul_add_one]
      exact mem_exponentBoxOf_iff.mp j.2 p))

/-- Canonical decomposition $\mathcal{V}_n \times \mathcal{V}_m \simeq \mathcal{V}_{3mn + m + n}$
sending $(\underline{j}_1, \underline{j}_2) \mapsto \underline{j}_1 + \underline{j}_2$ when
$\gcd(3n + 1, 3m + 1) = 1$. -/
def exponentBoxProdEquiv {n m : ℕ} (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1)) :
    exponentBox n × exponentBox m ≃ exponentBox (3 * m * n + m + n) where
  toFun := exponentBoxAdd
  invFun := exponentBoxSplit hcop
  left_inv jj := Prod.ext
    (Subtype.ext <| funext fun p ↦ exponentBoxProj_add_eq hcop jj.1 jj.2 p)
    (Subtype.ext <| funext fun p ↦ by
      dsimp only [exponentBoxAdd, exponentBoxSplit, exponentBoxProj]
      rw [Nat.add_comm (jj.1.1 p) (jj.2.1 p)]; exact exponentBoxProj_add_eq hcop.symm jj.2 jj.1 p)
  right_inv j := Subtype.ext <| funext fun p ↦ by
    dsimp only [exponentBoxAdd, exponentBoxSplit, exponentBoxProj]
    by_cases hdn : p.1 ∣ 3 * n + 1 <;> by_cases hdm : p.1 ∣ 3 * m + 1 <;>
      simp only [hdn, hdm, ↓reduceIte, add_zero, zero_add]
    · exact absurd (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdn hdm))
        (prime_of_modOne p).ne_one
    · have hj := mem_exponentBoxOf_iff.mp j.2 p
      rw [three_mul_three_mul_mul_add_one,
        padicValNat_mul_of_prime (prime_of_modOne p) (by omega) (by omega),
        padicValNat_eq_zero_of_not_dvd_of_prime (prime_of_modOne p) hdn,
        padicValNat_eq_zero_of_not_dvd_of_prime (prime_of_modOne p) hdm] at hj; omega
@[simp, grind =] theorem coe_exponentBoxProdEquiv_apply {n m : ℕ}
    (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1)) (jj : exponentBox n × exponentBox m)
    (p : primesModThreeOne) :
    (exponentBoxProdEquiv hcop jj).1 p = jj.1.1 p + jj.2.1 p := (rfl)

/-- Under $\gcd(3n + 1, 3m + 1) = 1$, `exponentBoxProdEquiv` multiplies the split-prime factors:
$x_{\underline{j}_1 + \underline{j}_2}^{(3mn + m + n)} = x_{\underline{j}_1}^{(n)}
x_{\underline{j}_2}^{(m)}$. -/
theorem xElem_exponentBoxProdEquiv {n m : ℕ} (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1))
    (j₁ : exponentBox n) (j₂ : exponentBox m) :
    xElem (3 * m * n + m + n) (exponentBoxProdEquiv hcop (j₁, j₂)) =
      xElem n j₁ * xElem m j₂ := by
  change xElemOf _ _ = xElemOf _ _ * xElemOf _ _; rw [xElemOf_def, xElemOf_def, xElemOf_def]
  refine (finprod_congr fun p ↦ ?_).trans (finprod_mul_distrib
    (hasFiniteMulSupport_of_modOne (3 * n + 1) (by omega) fun p h0 ↦ by
      have := mem_exponentBoxOf_iff.mp j₁.2 p; rw [h0, show j₁.1 p = 0 by omega]; simp)
    (hasFiniteMulSupport_of_modOne (3 * m + 1) (by omega) fun p h0 ↦ by
      have := mem_exponentBoxOf_iff.mp j₂.2 p; rw [h0, show j₂.1 p = 0 by omega]; simp))
  have hj₁ := mem_exponentBoxOf_iff.mp j₁.2 p; have hj₂ := mem_exponentBoxOf_iff.mp j₂.2 p
  rw [coe_exponentBoxProdEquiv_apply, three_mul_three_mul_mul_add_one,
    padicValNat_mul_of_prime (prime_of_modOne p) (by omega) (by omega),
    show padicValNat p.1 (3 * n + 1) + padicValNat p.1 (3 * m + 1) - (j₁.1 p + j₂.1 p) =
      (padicValNat p.1 (3 * n + 1) - j₁.1 p) + (padicValNat p.1 (3 * m + 1) - j₂.1 p) by omega,
    pow_add, pow_add]; ring

/-- Up to an Eisenstein unit, $y_{\underline{j}_1 + \underline{j}_2}^{(3mn + m + n)} \sim
y_{\underline{j}_1}^{(n)} y_{\underline{j}_2}^{(m)}$. -/
theorem associated_yElem_exponentBoxProdEquiv {n m : ℕ}
    (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1))
    (hEv_n : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1)))
    (hEv_m : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * m + 1)))
    (j₁ : exponentBox n) (j₂ : exponentBox m) :
    Associated (yElem (3 * m * n + m + n)
        ((even_primesModThreeTwo_three_mul_mul_add_iff hcop).mpr ⟨hEv_n, hEv_m⟩)
        (exponentBoxProdEquiv hcop (j₁, j₂)))
      (yElem n hEv_n j₁ * yElem m hEv_m j₂) := by
  set hEvN := (even_primesModThreeTwo_three_mul_mul_add_iff hcop).mpr ⟨hEv_n, hEv_m⟩
  set uN := yUnit (3 * m * n + m + n) hEvN (exponentBoxProdEquiv hcop (j₁, j₂))
  refine ⟨uN⁻¹ * yUnit n hEv_n j₁ * yUnit m hEv_m j₂, ?_⟩
  rw [yElem_def, yElem_def, yElem_def, xElem_exponentBoxProdEquiv, qNat_three_mul_mul_add hcop,
    Nat.cast_mul, Units.val_mul, Units.val_mul]
  have hu : (uN : EisensteinInt) * ((uN⁻¹ : EisensteinIntˣ) : EisensteinInt) = 1 := uN.val_inv
  linear_combination ((yUnit n hEv_n j₁ : EisensteinInt) * xElem n j₁ * qNat n *
    (yUnit m hEv_m j₂ : EisensteinInt) * xElem m j₂ * qNat m) * hu

/-! ### Explicit crank bijection $\alpha : \mathcal{C}_n \times \mathcal{C}_m \simeq
\mathcal{C}_{3mn + m + n}$ -/

/-- Explicit polynomial composition $\alpha((x, y), (x', y')) = (x + x' + 3xx' + 3xy' + 3yx',
y + y' - 3xx' + 3yy')$. -/
def alphaRaw (xy xy' : ℤ × ℤ) : ℤ × ℤ :=
  (xy.1 + xy'.1 + 3 * xy.1 * xy'.1 + 3 * xy.1 * xy'.2 + 3 * xy.2 * xy'.1,
   xy.2 + xy'.2 - 3 * xy.1 * xy'.1 + 3 * xy.2 * xy'.2)
theorem alphaRaw_def (xy xy' : ℤ × ℤ) : alphaRaw xy xy' =
    (xy.1 + xy'.1 + 3 * xy.1 * xy'.1 + 3 * xy.1 * xy'.2 + 3 * xy.2 * xy'.1,
     xy.2 + xy'.2 - 3 * xy.1 * xy'.1 + 3 * xy.2 * xy'.2) := (rfl)
/-- First half-lattice coordinate $2X$ of $\rho(\vartheta(x, y)) \cdot \rho(\vartheta(x', y'))$. -/
def prodTwoX (xy xy' : ℤ × ℤ) : ℤ :=
  -1 + 3 * xy.1 - 3 * xy.2 + 3 * xy'.1 - 3 * xy'.2 +
    18 * xy.1 * xy'.1 + 9 * xy.1 * xy'.2 + 9 * xy.2 * xy'.1 - 9 * xy.2 * xy'.2
/-- Second half-lattice coordinate $2Y$ of $\rho(\vartheta(x, y)) \cdot \rho(\vartheta(x', y'))$. -/
def prodTwoY (xy xy' : ℤ × ℤ) : ℤ :=
  9 * xy.2 * xy'.2 + 1 + 9 * xy.2 * xy'.1 + 3 * xy'.2 +
    3 * xy.1 + 9 * xy.1 * xy'.2 + 3 * xy'.1 + 3 * xy.2

/-- Exact half-lattice composition identity expressing `(prodTwoX xy xy', prodTwoY xy xy')` from
`thetaRaw xy` and `thetaRaw xy'`. -/
theorem prodTwo_eq_halfLattice_mul_coords (xy xy' : ℤ × ℤ) :
    (prodTwoX xy xy', prodTwoY xy xy') =
      (((thetaRaw xy).1 * (thetaRaw xy').1 - 3 * (thetaRaw xy).2 * (thetaRaw xy').2) / 2,
       ((thetaRaw xy).1 * (thetaRaw xy').2 + (thetaRaw xy).2 * (thetaRaw xy').1) / 2) := by
  ext <;> dsimp only
  · rw [show (thetaRaw xy).1 * (thetaRaw xy').1 - 3 * (thetaRaw xy).2 * (thetaRaw xy').2 =
      2 * prodTwoX xy xy' by simp only [thetaRaw_def, prodTwoX]; ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  · rw [show (thetaRaw xy).1 * (thetaRaw xy').2 + (thetaRaw xy).2 * (thetaRaw xy').1 =
      2 * prodTwoY xy xy' by simp only [thetaRaw_def, prodTwoY]; ring,
      Int.mul_ediv_cancel_left _ (by decide)]
/-- `prodTwoX xy xy' + prodTwoY xy xy'` is always even. -/
theorem even_prodTwo_add (xy xy' : ℤ × ℤ) : Even (prodTwoX xy xy' + prodTwoY xy xy') :=
  ⟨3 * xy.1 + 3 * xy'.1 + 9 * xy.1 * xy'.1 + 9 * xy.1 * xy'.2 + 9 * xy.2 * xy'.1,
    by simp only [prodTwoX, prodTwoY]; ring⟩
/-- Half-lattice product $\rho(\vartheta(x, y)) \cdot \rho(\vartheta(x', y')) =
\mathrm{halfLattice}(2X, 2Y)$. -/
theorem rhoMap_thetaMap_mul {n m : ℕ} (xy : charVecSet n) (xy' : charVecSet m) :
    rhoMap n (thetaMap n xy) * rhoMap m (thetaMap m xy') =
      halfLattice (prodTwoX xy.1 xy'.1) (prodTwoY xy.1 xy'.1) (even_prodTwo_add xy.1 xy'.1) := by
  rw [rhoMap_def, rhoMap_def, halfLattice_mul_halfLattice]
  obtain ⟨h1, h2⟩ := Prod.mk.inj (prodTwo_eq_halfLattice_mul_coords xy.1 xy'.1)
  rw [halfLattice_def, halfLattice_def, coe_thetaMap, coe_thetaMap, ← h1, ← h2]

/-- Modulo $3$, `(prodTwoX xy xy', prodTwoY xy xy')` has coordinate residue
`(2, 1) = crankCycle 1`. -/
theorem mod_three_prodTwo (xy xy' : ℤ × ℤ) :
    ((prodTwoX xy xy' : ZMod 3), (prodTwoY xy xy' : ZMod 3)) = crankCycle 1 := by
  have hx : prodTwoX xy xy' = 3 * (xy.1 - xy.2 + xy'.1 - xy'.2 + 6 * xy.1 * xy'.1 +
      3 * xy.1 * xy'.2 + 3 * xy.2 * xy'.1 - 3 * xy.2 * xy'.2 - 1) + 2 := by
    simp only [prodTwoX]; ring
  have hy : prodTwoY xy xy' = 3 * (3 * xy.2 * xy'.2 + 3 * xy.2 * xy'.1 + xy'.2 + xy.1 +
      3 * xy.1 * xy'.2 + xy'.1 + xy.2) + 1 := by simp only [prodTwoY]; ring
  rw [hx, hy, crankCycle_one]; ext <;> push_cast <;> simp [show (3 : ZMod 3) = 0 by decide]
/-- Under `crankMap`, `(prodTwoX xy xy', prodTwoY xy xy')` maps to `(1, 0) = crankCycle 2`. -/
theorem crankMap_prodTwo (xy xy' : ℤ × ℤ) :
    crankMap (prodTwoX xy xy', prodTwoY xy xy') = crankCycle 2 := by
  have h := mod_three_prodTwo xy xy'; rw [crankCycle_one] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [crankMap_def, crankCycle_two, h1, h2]; decide
/-- Applying $R^{-1} = R^5$ (`stepR^[5]`) to `(prodTwoX xy xy', prodTwoY xy xy')` yields
`thetaRaw (alphaRaw xy xy')`. -/
theorem stepR_iter_five_prodTwo (xy xy' : ℤ × ℤ) :
    stepR^[5] (prodTwoX xy xy', prodTwoY xy xy') = thetaRaw (alphaRaw xy xy') := by
  have hpar : 2 ∣ prodTwoX xy xy' + prodTwoY xy xy' := by
    obtain ⟨t, ht⟩ := even_prodTwo_add xy xy'; exact ⟨t, by linarith⟩
  rw [stepR_iter_five hpar]; ext <;> dsimp only
  · rw [show prodTwoX xy xy' + 3 * prodTwoY xy xy' = 2 * (thetaRaw (alphaRaw xy xy')).1 by
      simp only [prodTwoX, prodTwoY, thetaRaw_def, alphaRaw_def]; ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  · rw [show -prodTwoX xy xy' + prodTwoY xy xy' = 2 * (thetaRaw (alphaRaw xy xy')).2 by
      simp only [prodTwoX, prodTwoY, thetaRaw_def, alphaRaw_def]; ring,
      Int.mul_ediv_cancel_left _ (by decide)]

/-- `alphaRaw` maps $\mathcal{C}_n \times \mathcal{C}_m$ into $\mathcal{C}_{3mn + m + n}$. -/
theorem alphaRaw_mem_charVecSet {n m : ℕ} {xy xy' : ℤ × ℤ} (hxy : xy ∈ charVecSet n)
    (hxy' : xy' ∈ charVecSet m) : alphaRaw xy xy' ∈ charVecSet (3 * m * n + m + n) := by
  rw [mem_charVecSet_iff] at hxy hxy' ⊢
  push_cast; rw [← hxy, ← hxy']; simp only [alphaRaw_def]; ring
/-- Composition map $\alpha : \mathcal{C}_n \times \mathcal{C}_m \to \mathcal{C}_{3mn + m + n}$. -/
def alphaMap {n m : ℕ} (p : charVecSet n × charVecSet m) : charVecSet (3 * m * n + m + n) :=
  ⟨alphaRaw p.1.1 p.2.1, alphaRaw_mem_charVecSet p.1.2 p.2.2⟩
@[simp, grind =] theorem coe_alphaMap_apply {n m : ℕ} (p : charVecSet n × charVecSet m) :
    (alphaMap p : ℤ × ℤ) = alphaRaw p.1.1 p.2.1 := (rfl)

/-- Intertwining $(1 + \omega)\, \rho(\vartheta(\alpha((x, y), (x', y')))) =
\rho(\vartheta(x, y))\, \rho(\vartheta(x', y'))$. -/
theorem oneAddOmega_mul_rhoMap_alphaMap {n m : ℕ} (xy : charVecSet n) (xy' : charVecSet m) :
    oneAddOmega * rhoMap (3 * m * n + m + n) (thetaMap _ (alphaMap (xy, xy'))) =
      rhoMap n (thetaMap n xy) * rhoMap m (thetaMap m xy') := by
  have hstep : stepR (thetaRaw (alphaRaw xy.1 xy'.1)) =
      (prodTwoX xy.1 xy'.1, prodTwoY xy.1 xy'.1) := by
    have hpar : 2 ∣ prodTwoX xy.1 xy'.1 + prodTwoY xy.1 xy'.1 := by
      obtain ⟨t, ht⟩ := even_prodTwo_add xy.1 xy'.1; exact ⟨t, by linarith⟩
    rw [← stepR_iter_five_prodTwo, ← Function.iterate_succ_apply' stepR 5, stepR_iter_six hpar]
  rw [← rhoMap_stepR, rhoMap_thetaMap_mul, rhoMap_def]
  have htheta : (thetaMap (3 * m * n + m + n) (alphaMap (xy, xy'))).1 =
      thetaRaw (alphaRaw xy.1 xy'.1) := by rw [coe_thetaMap, coe_alphaMap_apply]
  rw [halfLattice_def, halfLattice_def]; dsimp only; rw [htheta, hstep]

/-- Whenever $\gcd(3n + 1, 3m + 1) = 1$, `alphaMap` is injective. -/
theorem alphaMap_injective {n m : ℕ} (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1)) :
    Injective (alphaMap (n := n) (m := m)) := by
  rintro ⟨xy₁, xy₁'⟩ ⟨xy₂, xy₂'⟩ hα
  set z₁ := rhoMap n (thetaMap n xy₁); set w₁ := rhoMap m (thetaMap m xy₁')
  set z₂ := rhoMap n (thetaMap n xy₂); set w₂ := rhoMap m (thetaMap m xy₂')
  have hmul : z₁ * w₁ = z₂ * w₂ := by
    rw [← oneAddOmega_mul_rhoMap_alphaMap xy₁ xy₁', ← oneAddOmega_mul_rhoMap_alphaMap xy₂ xy₂', hα]
  have hz₁ : z₁.eisensteinNorm = 3 * (n : ℤ) + 1 := eisensteinNorm_rhoMap n _
  have hz₂ : z₂.eisensteinNorm = 3 * (n : ℤ) + 1 := eisensteinNorm_rhoMap n _
  have hw₂ : w₂.eisensteinNorm = 3 * (m : ℤ) + 1 := eisensteinNorm_rhoMap m _
  have hrel : IsRelPrime z₁ w₂ := isRelPrime_of_coprime_eisensteinNorm (by
    rw [show z₁.eisensteinNorm.natAbs = 3 * n + 1 by omega,
      show w₂.eisensteinNorm.natAbs = 3 * m + 1 by omega]; exact hcop)
  obtain ⟨c, hc⟩ := hrel.dvd_of_dvd_mul_right ⟨w₁, hmul.symm⟩
  obtain ⟨ξ, rfl⟩ := (isUnit_iff_eisensteinNorm_eq_one c).mpr <| by
    have hn := congrArg eisensteinNorm hc; rw [eisensteinNorm_mul, hz₁, hz₂] at hn; nlinarith
  obtain ⟨_, -, huniq⟩ := existsUnique_unit_mul_eq_rhoMap_repSet hz₁
  have hpair : ((1 : EisensteinIntˣ), (⟨thetaMap n xy₁, thetaMap_mem_repSet n xy₁⟩ : repSet n)) =
      (ξ, ⟨thetaMap n xy₂, thetaMap_mem_repSet n xy₂⟩) :=
    (huniq _ (by dsimp only; rw [Units.val_one, one_mul])).trans
      (huniq _ (by dsimp only; rw [mul_comm, ← hc])).symm
  have hxy : xy₁ = xy₂ := thetaMap_injective n (congrArg (fun p ↦ p.2.1) hpair); subst hxy
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by rw [h0, eisensteinNorm_zero] at hz₁; omega
  exact Prod.ext rfl (thetaMap_injective m (rhoMap_injective m (mul_left_cancel₀ hz₁_ne hmul)))

/-- Whenever $\gcd(3n + 1, 3m + 1) = 1$, `alphaMap` is bijective. -/
theorem alphaMap_bijective {n m : ℕ} (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1)) :
    Bijective (alphaMap (n := n) (m := m)) := by
  classical
  let _ : Fintype (charVecSet n × charVecSet m) := Fintype.ofFinite _
  let _ : Fintype (charVecSet (3 * m * n + m + n)) := Fintype.ofFinite _
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨alphaMap_injective hcop, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, natCard_charVecSet,
    natCard_charVecSet, natCard_charVecSet, threeCoreCount_three_mul_mul_add hcop]

/-- Explicit bijection $\alpha : \mathcal{C}_n \times \mathcal{C}_m \simeq
\mathcal{C}_{3mn + m + n}$ for coprime $3n + 1$ and $3m + 1$. -/
noncomputable def alphaCharVecEquiv {n m : ℕ} (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1)) :
    charVecSet n × charVecSet m ≃ charVecSet (3 * m * n + m + n) :=
  Equiv.ofBijective alphaMap (alphaMap_bijective hcop)
@[simp, grind =] theorem coe_alphaCharVecEquiv_apply {n m : ℕ}
    (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1)) (p : charVecSet n × charVecSet m) :
    (alphaCharVecEquiv hcop p : ℤ × ℤ) = alphaRaw p.1.1 p.2.1 := (rfl)
/-- Bijection $\mathcal{E}_n \times \mathcal{E}_m \simeq \mathcal{E}_{3mn + m + n}$ for coprime
$3n + 1$ and $3m + 1$. -/
noncomputable def alphaThreeCoreEquiv {n m : ℕ} (hcop : Nat.Coprime (3 * n + 1) (3 * m + 1)) :
    threeCorePartitions n × threeCorePartitions m ≃ threeCorePartitions (3 * m * n + m + n) :=
  ((threeCoreEquivCharVec n).prodCongr (threeCoreEquivCharVec m)).trans <|
    (alphaCharVecEquiv hcop).trans (threeCoreEquivCharVec _).symm

/-- Explicit bijection $\alpha : \mathcal{C}_n \times \mathcal{C}_{n + 3^k} \simeq
\mathcal{C}_{3n^2 + (3^{k+1} + 2)n + 3^k}$ for all $n, k \in \mathbb{N}$. -/
noncomputable def amazingCharVecEquiv (n k : ℕ) :
    charVecSet n × charVecSet (n + 3 ^ k) ≃
      charVecSet (3 * n ^ 2 + (3 ^ (k + 1) + 2) * n + 3 ^ k) :=
  (alphaCharVecEquiv (coprime_three_mul_add_one_shift_pow_three n k)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [shift_pow_three_index_eq])
@[simp, grind =] theorem coe_amazingCharVecEquiv_apply (n k : ℕ)
    (p : charVecSet n × charVecSet (n + 3 ^ k)) :
    (amazingCharVecEquiv n k p : ℤ × ℤ) = alphaRaw p.1.1 p.2.1 := (rfl)
/-- Bijection $\mathcal{E}_n \times \mathcal{E}_{n + 3^k} \simeq
\mathcal{E}_{3n^2 + (3^{k+1} + 2)n + 3^k}$ on $3$-core partitions for all $n, k \in \mathbb{N}$. -/
noncomputable def amazingThreeCoreEquiv (n k : ℕ) :
    threeCorePartitions n × threeCorePartitions (n + 3 ^ k) ≃
      threeCorePartitions (3 * n ^ 2 + (3 ^ (k + 1) + 2) * n + 3 ^ k) :=
  ((threeCoreEquivCharVec n).prodCongr (threeCoreEquivCharVec (n + 3 ^ k))).trans <|
    (amazingCharVecEquiv n k).trans (threeCoreEquivCharVec _).symm

/-- Concrete evaluation of `alphaRaw` at $(n, k) = (2, 1)$ ($n + 3^1 = 5$,
$3n^2 + 11n + 3 = 37$), recovering $(-4, 1), (4, -3) \in \mathcal{C}_{37}$. -/
theorem alphaRaw_two_one_example :
    ((-1, 0) : ℤ × ℤ) ∈ charVecSet 2 ∧ ((1, -1) : ℤ × ℤ) ∈ charVecSet 2 ∧
      ((0, 1) : ℤ × ℤ) ∈ charVecSet 5 ∧
      alphaRaw (-1, 0) (0, 1) = (-4, 1) ∧ alphaRaw (1, -1) (0, 1) = (4, -3) ∧
      ((-4, 1) : ℤ × ℤ) ∈ charVecSet 37 ∧ ((4, -3) : ℤ × ℤ) ∈ charVecSet 37 := by
  simp [mem_charVecSet_iff, alphaRaw_def]

end Papers.arxiv_2101_01512

end
