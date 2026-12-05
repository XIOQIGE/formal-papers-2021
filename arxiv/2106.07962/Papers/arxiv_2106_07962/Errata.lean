module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Habibul Islam, Edgar Martínez-Moro, and Om Prakash, "Cyclic codes over a non-chain ring
R_{e,q} and their application to LCD codes", arXiv:2106.07962 (v1),
https://arxiv.org/abs/2106.07962. Original paper copyright (c) 2021 Habibul Islam, Edgar
Martínez-Moro, and Om Prakash, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2106_07962.CodeParameters

/-!
# Compiled Errata and Genuine-Carrier Counterexamples (`arXiv:2106.07962v1`)

Explicit genuine-carrier counterexamples (satisfying all standing assumptions of Islam,
Martínez-Moro, and Prakash, `arXiv:2106.07962v1`, `main.tex`)
refuting every mathematically false printed claim in `main.tex`, verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `erratum_theorem_1_part_1_dim`: Theorem 1(1) (``, `main.tex:235, 237`)
   claims $|\mathcal{C}| = q^{ek}$ gives $\varphi(\mathcal{C})$ of parameters $[en, k, d_H]$; at
   $e = 2, q = 5, n = 1, \mathcal{C} = R_{2,5}^1, k = 1$, $|\mathcal{C}| = 5^{2\cdot 1}$ yet
   $\dim_{\mathbb{F}_5} \varphi(\mathcal{C}) = 2 \neq 1$.
2. `erratum_tableA_row6_s2`: Table A, Row 6 (``, `main.tex:584`, $e = 4, q = 17$)
   prints $s_2 = a_0 + 13a_1 + 16a_2 + 4a_2$ instead of $a_0 + 13a_1 + 16a_2 + 4a_3$; at
   $r = u^3$ ($a = (0, 0, 0, 1)$), the true second CRT component is $4 \neq 0$.
3. `erratum_example6_factorization`: Example 6 (`main.tex:510`, $e = 3, q = 7, n = 3$) prints
   $(x + 2)(x + 3) = x^2 + x + 1$ (and $\gcd(4, 7) = 1$), whereas in $\mathbb{F}_7[x]$ we have
   $(x + 2)(x + 3) = x^2 + 5x + 6 \neq x^2 + x + 1$, $(x + 2)(x + 3) \nmid x^3 - 1$, and the
   true factorization is $(x + 3)(x + 5) = x^2 + x + 1 \mid x^3 - 1$.
4. `erratum_table1_row13_dim`: Table 1, Row 13 (`main.tex:635`, $q = 7, n = 14$,
   $g_1 = x^4 + 5x^3 + 2x + 6$, $g_2 = x + 6$) claims $[28, 24, 4]$, whereas both
   $g_1, g_2 \mid x^{14} - 1$ and $\dim_{\mathbb{F}_7} \varphi(\mathcal{C}) = 23 \neq 24$
   (with true parameters $[28, 23, 4]$).
5. `erratum_table1_row14_length_and_div`: Table 1, Row 14 (`main.tex:637`, $q = 7, n = 14$,
   $g_1 = x + 6$, $g_2 = x^4 + 3x^3 + 5x^2 + 4x + 1$) claims $[32, 27, 4]$, whereas
   $2n = 28 \neq 32$, $g_2 \nmid x^{14} - 1$, and the direct-sum code gives dimension
   $23 \neq 27$ (while $n = 16$ gives $2n = 32$, $g_1, g_2 \mid x^{16} - 1$, and $[32, 27, 4]$).
6. `erratum_table2_row6_dim`: Table 2, Row 6 (`main.tex:689`, $q = 19, n = 9$,
   $g_1 = x + 3$, $g_2 = x + 8$) claims MDS parameters $[18, 6, 3]$, whereas
   $g_1, g_2 \mid x^9 - 1$ and $\dim_{\mathbb{F}_{19}} \varphi(\mathcal{C}) = 16 \neq 6$
   (with $[18, 16, 3]$ attaining the Singleton bound $18 - 16 + 1 = 3$).
7. `erratum_table3_row6_length_and_div`: Table 3, Row 6 (`main.tex:730`, $q = 7, n = 4$,
   $g_1 = x^3 + 5x^2 + 2x + 6$, $g_2 = x + 1$) claims $[12, 8, 4]$, whereas $2n = 8 \neq 12$,
   $g_1 \nmid x^4 - 1$, and dimension is $4 \neq 8$ (while $n = 6$ gives $2n = 12$,
   $g_1, g_2 \mid x^6 - 1$, LCD image, and $[12, 8, 4]$).
8. `erratum_remark1_part2_gaps`: Remark 1(2) (`main.tex:535`) lists `46,21,4]` (missing `[`)
   as satisfying $n - k + 1 - d = 2$ (a typo for Table 3 Row 9 $[26, 21, 4]$) and asserts
   all remaining codes in Tables 1 and 3 satisfy $n - k + 1 - d = 1$, whereas
   $46 - 21 + 1 - 4 = 22 \neq 2$, Table 3 Row 9 $[26, 21, 4]$ has gap $2 \neq 1$, Table 3
   Row 4 $[48, 42, 4]$ has gap $3 \neq 1$, Table 3 Rows 1 and 5 $[6, 3, 4]$ are MDS with
   gap $0 \neq 1$, and repaired Table 1 Row 13 $[28, 23, 4]$ has gap $2 \neq 1$.
-/

public section

namespace Papers.arxiv_2106_07962

open Finset Matrix Polynomial

local instance instFactPrimeFiveErrata : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSevenErrata : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeSeventeenErrata : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance instFactPrimeNineteenErrata : Fact (Nat.Prime 19) := ⟨by decide⟩

/-! ### Private Helpers for Concrete Counterexamples -/

private lemma zmod7_seven_eq_zero : (7 : (ZMod 7)[X]) = 0 := by
  rw [← map_ofNat Polynomial.C 7, (by decide : (7 : ZMod 7) = 0), map_zero]

private lemma finrank_cyclicCodeOfGenPoly_of_natDegree_le {F : Type*} [Field F] {n : ℕ}
    {g : F[X]} (hg0 : g ≠ 0) (hgn : g.natDegree ≤ n) :
    Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) = n - g.natDegree := by
  have hdeg_mul : ∀ q : Polynomial.degreeLT F (n - g.natDegree),
      (q.1 * g).degree < (n : WithBot ℕ) := fun q ↦ by
    by_cases hq0 : q.1 = 0
    · rw [hq0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · have hqdeg :=
        (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (Polynomial.mem_degreeLT.mp q.2)
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq0 hg0), Polynomial.natDegree_mul hq0 hg0]
      exact Nat.cast_lt.mpr (by omega)
  let φ : Polynomial.degreeLT F (n - g.natDegree) →ₗ[F] TauCeti.cyclicCodeOfGenPoly n g :=
    { toFun := fun q ↦ ⟨TauCeti.polyToCodeword n (q.1 * g),
        TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt (hdeg_mul q)
          (dvd_mul_left g q.1)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ hq ↦ Subtype.ext (mul_right_cancel₀ hg0 ?_), fun ⟨v, hv⟩ ↦ ?_⟩
    · rw [← TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₁),
        ← TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₂)]
      exact congrArg TauCeti.codewordToPoly (congrArg Subtype.val hq)
    · obtain ⟨q, hq⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hv
      have hq_mem : q ∈ Polynomial.degreeLT F (n - g.natDegree) := by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : q = 0
        · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hvdeg := TauCeti.degree_codewordToPoly_lt v
          rw [hq, Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hq0),
            Polynomial.natDegree_mul hg0 hq0, Nat.cast_lt] at hvdeg
          rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; omega
      refine ⟨⟨q, hq_mem⟩, Subtype.ext ?_⟩
      change TauCeti.polyToCodeword n (q * g) = v
      rw [mul_comm, ← hq, TauCeti.polyToCodeword_codewordToPoly]
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq,
    (Polynomial.degreeLTEquiv F (n - g.natDegree)).finrank_eq, Module.finrank_fin_fun]

private lemma finrank_grayImage_directSum_polyFromDesc_e2 {F : Type*} [Field F] [Finite F]
    {n : ℕ} (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M) (L₁ L₂ : List F)
    (h1 : L₁.length ≤ n) (h2 : L₂.length ≤ n) :
    Module.finrank F (grayImage α hα hroots M (directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : F) :: L₁)),
        TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : F) :: L₂))])) =
      (n - L₁.length) + (n - L₂.length) := by
  classical
  let _ := Fintype.ofFinite F
  rw [(theorem_1_grayImage_parameters α hα hroots hM _).1, Fin.sum_univ_two,
    componentCode_directSumRingCode, componentCode_directSumRingCode]
  exact congrArg₂ (· + ·)
    ((finrank_cyclicCodeOfGenPoly_of_natDegree_le (monic_polyFromDesc_cons_one L₁).ne_zero
      (by rwa [natDegree_polyFromDesc_cons one_ne_zero L₁])).trans
      (by rw [natDegree_polyFromDesc_cons one_ne_zero L₁]))
    ((finrank_cyclicCodeOfGenPoly_of_natDegree_le (monic_polyFromDesc_cons_one L₂).ne_zero
      (by rwa [natDegree_polyFromDesc_cons one_ne_zero L₂])).trans
      (by rw [natDegree_polyFromDesc_cons one_ne_zero L₂]))

private lemma dvd_X_pow_sub_one_of_root {F : Type*} [Field F] (n : ℕ) (a : F)
    (hroot : (-a) ^ n = 1) : (X + C a : F[X]) ∣ X ^ n - 1 := by
  have hsub : (X + C a : F[X]) = X - C (-a) := by rw [map_neg, sub_neg_eq_add]
  rw [hsub, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, hroot, sub_self]

private lemma not_dvd_X_pow_sub_one_of_root_ne_one {F : Type*} [Field F] {n : ℕ} {g : F[X]}
    {a : F} (hroot : g.eval a = 0) (han : a ^ n ≠ 1) : ¬ (g ∣ X ^ n - 1) := by
  rintro ⟨q, hq⟩
  have hev := congrArg (eval a) hq
  rw [eval_sub, eval_pow, eval_X, eval_one, eval_mul, hroot, zero_mul, sub_eq_zero] at hev
  exact han hev

private lemma isSelfReciprocalPoly_X_add_C_of_sq_eq_one {R : Type*} [CommRing R] [Nontrivial R]
    {c : R} (hc0 : c ≠ 0) (hcsq : c * c = 1) : (X + C c).IsSelfReciprocalPoly := by
  have hmon : (X + C c).Monic := monic_X_add_C c
  have h0 : (X + C c).coeff 0 = c := by simp
  have hdeg : (X + C c).natDegree = 1 := natDegree_X_add_C c
  rw [Polynomial.isSelfReciprocalPoly_iff_reverse_eq_of_monic hmon, h0]
  refine ⟨hc0, ?_⟩
  change Polynomial.reflect (X + C c).natDegree (X + C c) = C c * (X + C c)
  rw [hdeg, reflect_add, show (X : R[X]) = X ^ 1 from (pow_one X).symm, reflect_monomial,
    reflect_C]
  simp only [revAt_le le_rfl, Nat.sub_self, pow_zero, pow_one]
  calc
    1 + C c * X = C c * X + C (c * c) := by rw [hcsq, map_one, add_comm]
    _ = C c * (X + C c) := by rw [map_mul, mul_add]

/-! ### Counterexamples to Compiled Claims in `arXiv:2106.07962v1` -/

/-- **Erratum 1 — Theorem 1(1) (``, `main.tex:235, 237`)**:
the source claims that if $|\mathcal{C}| = q^{ek}$, then $\varphi(\mathcal{C})$ has parameters
$[en, k, d_H]$. At $e = 2$, $q = 5$ ($\mathbb{F}_5$), $n = 1$, $k = 1$,
$M = \begin{psmallmatrix} 1 & 4 \\ 1 & 1 \end{psmallmatrix}$ ($M M^T = 2 I_2$, $2^2 = 4 = 2^2$),
and $\mathcal{C} = R_{2,5}^1$, all standing assumptions hold and $|\mathcal{C}| = 5^{2\cdot 1}$,
yet $\dim_{\mathbb{F}_5} \varphi(\mathcal{C}) = 2 \neq 1$. -/
theorem erratum_theorem_1_part_1_dim :
    let α : Fin 2 → ZMod 5 := ![1, -1]
    have hα : Function.Injective α := by decide
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := by decide
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, 4], ![1, 1]]
    let C₀ : TauCeti.LinearCode (RingR (ZMod 5) 2) (Fin 1) := ⊤
    Nat.Prime 5 ∧ (5 ≠ 2) ∧ (2 ≤ 2) ∧ (2 ∣ Fintype.card (ZMod 5) - 1) ∧ (1 ≤ 1) ∧
      IsUnit M ∧ M * Mᵀ = (2 : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) ∧
      ((2 : ZMod 5) ≠ 0) ∧ (∃ c : ZMod 5, c ≠ 0 ∧ (2 : ZMod 5) ^ 2 = c ^ 2) ∧
      Nat.card C₀ = Fintype.card (ZMod 5) ^ (2 * 1) ∧
      Module.finrank (ZMod 5) (grayImage α hα hroots M C₀) = 2 ∧
      Module.finrank (ZMod 5) (grayImage α hα hroots M C₀) ≠ 1 := by
  intro α hα hroots M C₀
  have hMMT : M * Mᵀ = (2 : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul (by decide : (2 : ZMod 5) ≠ 0) hMMT
  have hcardC : Nat.card C₀ = Fintype.card (ZMod 5) ^ (2 * 1) := by
    have htop : C₀ = directSumRingCode α hα hroots (fun _ ↦ ⊤) := by
      ext v
      simp [C₀]
    rw [htop, card_eq_prod_card_componentCode α hα hroots]
    simp_rw [componentCode_directSumRingCode]
    have hcard_top : Nat.card (⊤ : TauCeti.LinearCode (ZMod 5) (Fin 1)) = 5 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 5), finrank_top, Module.finrank_fin_fun,
        Nat.card_eq_fintype_card, ZMod.card, pow_one]
    rw [Fin.prod_univ_two, hcard_top, ZMod.card]
    decide
  have hdim : Module.finrank (ZMod 5) (grayImage α hα hroots M C₀) = 2 :=
    (theorem_1_grayImage_parameters α hα hroots hunit C₀).2.2.2 1 hcardC
  refine ⟨by decide, by decide, le_rfl, by decide, le_rfl, hunit, hMMT, by decide,
    ⟨2, by decide, by decide⟩, hcardC, hdim, by omega⟩

/-- **Erratum 2 — Table A, Row 6 (``, `main.tex:584`)**:
for $e = 4$, $q = 17$, the source prints $s_2 = a_0 + 13a_1 + 16a_2 + 4a_2$ instead of
$a_0 + 13a_1 + 16a_2 + 4a_3$. At $r = u^3$ ($a = (0, 0, 0, 1)$), the true second CRT component
is $4$, whereas the printed formula evaluates to $0 \neq 4$. -/
theorem erratum_tableA_row6_s2 :
    let α : Fin 4 → ZMod 17 := ![16, 13, 4, 1]
    have hα : Function.Injective α := by decide
    have hroots : ∀ i : Fin 4, α i ^ 4 = 1 := by decide
    let a : Fin 4 → ZMod 17 := ![0, 0, 0, 1]
    let r : RingR (ZMod 17) 4 := ringRVar (ZMod 17) 4 ^ 3
    Nat.Prime 17 ∧ (17 ≠ 2) ∧ (4 ≤ 4) ∧ (4 ∣ Fintype.card (ZMod 17) - 1) ∧
      (r = ∑ k : Fin 4, algebraMap (ZMod 17) (RingR (ZMod 17) 4) (a k) *
        ringRVar (ZMod 17) 4 ^ (k : ℕ)) ∧
      ringRCrtEquiv α hα hroots r 1 = 4 ∧
      a 0 + 13 * a 1 + 16 * a 2 + 4 * a 2 = 0 ∧
      ringRCrtEquiv α hα hroots r 1 ≠ a 0 + 13 * a 1 + 16 * a 2 + 4 * a 2 ∧
      a 0 + 13 * a 1 + 16 * a 2 + 4 * a 3 = 4 := by
  intro α hα hroots a r
  have hr : r = ∑ k : Fin 4, algebraMap (ZMod 17) (RingR (ZMod 17) 4) (a k) *
      ringRVar (ZMod 17) 4 ^ (k : ℕ) := by
    rw [Fin.sum_univ_four]
    have ha0 : a 0 = 0 := rfl
    have ha1 : a 1 = 0 := rfl
    have ha2 : a 2 = 0 := rfl
    have ha3 : a 3 = 1 := rfl
    simp [r, ha0, ha1, ha2, ha3]
  have hs2 : ringRCrtEquiv α hα hroots r 1 = 4 := by
    change ringRCrtEquiv α hα hroots (ringRVar (ZMod 17) 4 ^ 3) 1 = 4
    rw [map_pow, Pi.pow_apply, ringRCrtEquiv_ringRVar]
    decide
  refine ⟨by decide, by decide, le_rfl, by decide, hr, hs2, by decide, ?_, by decide⟩
  rw [hs2]
  decide

/-- **Erratum 3 — Example 6 (`main.tex:505-519`)**:
for $e = 3$, $q = 7$, $n = 3$, the source writes $g_3(x) = (x + 2)(x + 3) = x^2 + x + 1$ and
$\gcd(4, 7) = 1$. In $\mathbb{F}_7[x]$, $(x + 2)(x + 3) = x^2 + 5x + 6 \neq x^2 + x + 1$ does
not divide $x^3 - 1$ and is not self-reciprocal; the true factorization is
$(x + 3)(x + 5) = x^2 + x + 1 \mid x^3 - 1$ (self-reciprocal), with $\gcd(3, 7) = 1$,
giving a cyclic LCD code of length $9$ and dimension $6$. -/
theorem erratum_example6_factorization :
    let α : Fin 3 → ZMod 7 := ![4, 2, 1]
    have hα : Function.Injective α := by decide
    have hroots : ∀ i : Fin 3, α i ^ 3 = 1 := by decide
    let M : Matrix (Fin 3) (Fin 3) (ZMod 7) := Matrix.of ![![2, 1, 2], ![5, 2, 1], ![1, 2, 5]]
    let g₁ : (ZMod 7)[X] := X + 6
    let g₂ : (ZMod 7)[X] := 1
    let g₃ : (ZMod 7)[X] := X ^ 2 + X + 1
    let code : TauCeti.LinearCode (RingR (ZMod 7) 3) (Fin 3) :=
      directSumRingCode α hα hroots (fun i ↦ TauCeti.cyclicCodeOfGenPoly 3 (![g₁, g₂, g₃] i))
    Nat.Prime 7 ∧ (7 ≠ 2) ∧ (3 ≤ 3) ∧ (3 ∣ Fintype.card (ZMod 7) - 1) ∧ Nat.Coprime 3 7 ∧
      ((X + 2) * (X + 3) : (ZMod 7)[X]) = X ^ 2 + 5 * X + 6 ∧
      ((X + 2) * (X + 3) : (ZMod 7)[X]) ≠ g₃ ∧
      ¬ (((X + 2) * (X + 3) : (ZMod 7)[X]) ∣ X ^ 3 - 1) ∧
      ¬ ((X + 2) * (X + 3) : (ZMod 7)[X]).IsSelfReciprocalPoly ∧
      ((X + 3) * (X + 5) : (ZMod 7)[X]) = g₃ ∧
      g₃ ∣ X ^ 3 - 1 ∧ g₃.IsSelfReciprocalPoly ∧
      IsUnit M ∧ M * Mᵀ = (2 : ZMod 7) • (1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) ∧
      ((2 : ZMod 7) ≠ 0) ∧ (∃ c : ZMod 7, c ≠ 0 ∧ (2 : ZMod 7) ^ 3 = c ^ 2) ∧
      TauCeti.IsCyclicCode code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 6 := by
  intro α hα hroots M g₁ g₂ g₃ code
  have hbad : ((X + 2) * (X + 3) : (ZMod 7)[X]) = X ^ 2 + 5 * X + 6 := by
    have hsub : ((X + 2) * (X + 3) : (ZMod 7)[X]) - (X ^ 2 + 5 * X + 6) = 0 := by ring
    exact sub_eq_zero.mp hsub
  have hne : ((X + 2) * (X + 3) : (ZMod 7)[X]) ≠ g₃ := by
    intro h
    have hev : eval (0 : ZMod 7) ((X + 2) * (X + 3) : (ZMod 7)[X]) = eval (0 : ZMod 7) g₃ :=
      congrArg (eval (0 : ZMod 7)) h
    have hevL : eval (0 : ZMod 7) ((X + 2) * (X + 3) : (ZMod 7)[X]) = 6 := by
      simp only [eval_mul, eval_add, eval_X, eval_ofNat]; decide
    have hevR : eval (0 : ZMod 7) g₃ = 1 := by simp [g₃]
    rw [hevL, hevR] at hev
    exact (by decide : (6 : ZMod 7) ≠ 1) hev
  have hndvd : ¬ (((X + 2) * (X + 3) : (ZMod 7)[X]) ∣ X ^ 3 - 1) :=
    not_dvd_X_pow_sub_one_of_root_ne_one (a := 5)
      (by simp only [eval_mul, eval_add, eval_X, eval_ofNat]; decide) (by decide)
  have hnot_sr : ¬ ((X + 2) * (X + 3) : (ZMod 7)[X]).IsSelfReciprocalPoly := by
    rw [Polynomial.isSelfReciprocalPoly_iff]
    rintro ⟨_, heq⟩
    have hmon : ((X + 2) * (X + 3) : (ZMod 7)[X]).Monic := by
      simpa only [map_ofNat] using (monic_X_add_C (2 : ZMod 7)).mul (monic_X_add_C (3 : ZMod 7))
    have hdeg : ((X + 2) * (X + 3) : (ZMod 7)[X]).natDegree = 2 := by
      rw [hbad]
      compute_degree!
    have h0 : ((X + 2) * (X + 3) : (ZMod 7)[X]).coeff 0 = 6 := by rw [hbad]; simp
    have h1 : ((X + 2) * (X + 3) : (ZMod 7)[X]).coeff 1 = 5 := by rw [hbad]; simp
    rw [hmon.leadingCoeff, h0, map_one, one_mul] at heq
    have hc1 := congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 1) heq
    rw [Polynomial.coeff_reverse, hdeg, revAt_le (by omega : 1 ≤ 2), show 2 - 1 = 1 from rfl,
      coeff_C_mul, h1] at hc1
    exact (by decide : (5 : ZMod 7) ≠ 6 * 5) hc1
  have hgood : ((X + 3) * (X + 5) : (ZMod 7)[X]) = g₃ := by
    have hsub : ((X + 3) * (X + 5) : (ZMod 7)[X]) - g₃ = 7 * (X + 2) := by
      dsimp [g₃]
      ring
    rw [zmod7_seven_eq_zero, zero_mul] at hsub
    exact sub_eq_zero.mp hsub
  have hX3 : (X ^ 3 - 1 : (ZMod 7)[X]) = g₃ * g₁ := by
    have hsub : g₃ * g₁ - (X ^ 3 - 1 : (ZMod 7)[X]) = 7 * (X ^ 2 + X + 1) := by
      dsimp [g₁, g₃]
      ring
    rw [zmod7_seven_eq_zero, zero_mul] at hsub
    exact (sub_eq_zero.mp hsub).symm
  have hd1 : g₁ ∣ X ^ 3 - 1 := ⟨g₃, by rw [hX3, mul_comm]⟩
  have hd2 : g₂ ∣ X ^ 3 - 1 := one_dvd _
  have hd3 : g₃ ∣ X ^ 3 - 1 := ⟨g₁, hX3⟩
  have hsr1 : g₁.IsSelfReciprocalPoly := by
    simpa only [g₁, map_ofNat] using
      isSelfReciprocalPoly_X_add_C_of_sq_eq_one (by decide : (6 : ZMod 7) ≠ 0)
        (by decide : (6 : ZMod 7) * 6 = 1)
  have hsr2 : g₂.IsSelfReciprocalPoly := Polynomial.isSelfReciprocalPoly_one
  have hsr3 : g₃.IsSelfReciprocalPoly :=
    Polynomial.IsSelfReciprocalPoly.div_of_mul_eq (n := 3) hX3.symm hsr1
  have hMMT : M * Mᵀ = (2 : ZMod 7) • (1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul (by decide : (2 : ZMod 7) ≠ 0) hMMT
  have hdvd_all : ∀ i : Fin 3, (![g₁, g₂, g₃] : Fin 3 → (ZMod 7)[X]) i ∣ X ^ 3 - 1 := fun i ↦ by
    fin_cases i
    · exact hd1
    · exact hd2
    · exact hd3
  have hcyc : TauCeti.IsCyclicCode code :=
    isCyclicCode_directSum_cyclic α hα hroots ![g₁, g₂, g₃] hdvd_all
  have hlcd : Submodule.IsLCD (grayImage α hα hroots M code) :=
    isLCD_directSum_cyclic_of_coprime (by decide : Nat.Coprime 3 (Fintype.card (ZMod 7)))
      α hα hroots (by decide : (2 : ZMod 7) ≠ 0) hMMT ![g₁, g₂, g₃] fun i ↦ by
      fin_cases i
      · exact ⟨hd1, hsr1⟩
      · exact ⟨hd2, hsr2⟩
      · exact ⟨hd3, hsr3⟩
  have hdeg1 : g₁.natDegree = 1 := by dsimp [g₁]; compute_degree!
  have hdeg2 : g₂.natDegree = 0 := by dsimp [g₂]; simp
  have hdeg3 : g₃.natDegree = 2 := by dsimp [g₃]; compute_degree!
  have hdim : Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 6 := by
    rw [finrank_grayImage_directSum_cyclic α hα hroots hunit ![g₁, g₂, g₃] hdvd_all,
      Fin.sum_univ_three]
    change (3 - g₁.natDegree) + (3 - g₂.natDegree) + (3 - g₃.natDegree) = 6
    rw [hdeg1, hdeg2, hdeg3]
  refine ⟨by decide, by decide, le_rfl, by decide, by decide, hbad, hne, hndvd, hnot_sr, hgood,
    hd3, hsr3, hunit, hMMT, by decide, ⟨1, by decide, by decide⟩, hcyc, hlcd, hdim⟩

/-! ### Private Helpers for Tables 1–3 and Remark 1(2) Errata -/

private def shiftStepMirror {R : Type*} [Ring R] {d : ℕ} (t r : Fin d → R) : Fin d → R :=
  fun l ↦
    if hd : 0 < d then
      let top := r ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
      (if l.1 = 0 then 0 else r ⟨l.1 - 1, by omega⟩) - top * t l
    else 0

private def remCoeffMirror {R : Type*} [Ring R] {d : ℕ} (t : Fin d → R) : ℕ → (Fin d → R)
  | 0 => fun l ↦ if l.1 = 0 then 1 else 0
  | k + 1 => shiftStepMirror t (remCoeffMirror t k)

private lemma polyRemCoeff_eq_mirror {R : Type*} [Ring R] {d : ℕ} (t : Fin d → R) (k : ℕ) :
    polyRemCoeff t k = remCoeffMirror t k := by
  induction k with
  | zero => ext l; simp [remCoeffMirror]
  | succ k ih =>
    ext l
    rw [polyRemCoeff_succ, polyShiftStep_apply, ih]
    simp [remCoeffMirror, shiftStepMirror, Fin.pos l]

private def noBinCheckMirror {R : Type*} [Ring R] [DecidableEq R] (n : ℕ) {d : ℕ}
    (t : Fin d → R) : Bool :=
  (List.range n).all fun k ↦
    if k = 0 then true
    else (List.finRange d).any fun l : Fin d ↦ (l.1 != 0) && (remCoeffMirror t k l != 0)

private lemma noBinomialDvdCheck_eq_mirror {R : Type*} [Ring R] [DecidableEq R] (n : ℕ) {d : ℕ}
    (t : Fin d → R) : noBinomialDvdCheck n t = noBinCheckMirror n t := by
  rw [noBinomialDvdCheck_def]; simp only [noBinCheckMirror, polyRemCoeff_eq_mirror]

private def noTriPairMirror {R : Type*} [Ring R] [DecidableEq R] {d : ℕ} (t : Fin d → R)
    (i j : ℕ) : Bool :=
  let r₁ := remCoeffMirror t i
  let r₂ := remCoeffMirror t j
  ((List.finRange d).filter fun m : Fin d ↦ (m.1 != 0) && (r₁ m != 0)).all fun m : Fin d ↦
    ((List.finRange d).any fun k : Fin d ↦ (k.1 != 0) && (r₁ m * r₂ k != r₂ m * r₁ k)) ||
    (r₁ m * r₂ ⟨0, Fin.pos m⟩ == r₂ m * r₁ ⟨0, Fin.pos m⟩)

private def noTriRangeMirror {R : Type*} [Ring R] [DecidableEq R] (n lo hi : ℕ) {d : ℕ}
    (t : Fin d → R) : Bool :=
  (List.range (hi - lo)).all fun δ ↦
    let i := lo + δ
    if i = 0 then true
    else (List.range (n - (i + 1))).all fun ε ↦ noTriPairMirror t i (i + 1 + ε)

private lemma noTrinomialRangeCheck_eq_mirror {R : Type*} [Ring R] [DecidableEq R]
    (n lo hi : ℕ) {d : ℕ} (t : Fin d → R) :
    noTrinomialRangeCheck n lo hi t = noTriRangeMirror n lo hi t := by
  rw [noTrinomialRangeCheck_def]
  simp only [noTriRangeMirror, noTriPairMirror, noTrinomialPairAt_def, polyRemCoeff_eq_mirror]

private lemma dvd_X_pow_sub_one_iff_mirror {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {L : List F} [NeZero L.length] (t : Fin L.length → F)
    (ht : ∀ l : Fin L.length, t l = (polyFromDesc ((1 : F) :: L)).coeff l) :
    polyFromDesc ((1 : F) :: L) ∣ X ^ n - 1 ↔
      ((List.finRange L.length).all fun l : Fin L.length ↦
        remCoeffMirror t n l == if l.1 = 0 then (1 : F) else 0) = true := by
  set g := polyFromDesc ((1 : F) :: L)
  have hmon : g.Monic := monic_polyFromDesc_cons_one L
  have hdeg : g.natDegree = L.length := natDegree_polyFromDesc_cons one_ne_zero L
  have hsum_iff : (∑ l : Fin L.length, C (polyRemCoeff t n l) * X ^ (l : ℕ) = 1) ↔
      ((List.finRange L.length).all fun l : Fin L.length ↦
        remCoeffMirror t n l == if l.1 = 0 then (1 : F) else 0) = true := by
    rw [List.all_eq_true]
    constructor
    · intro heq l _
      have hcl := congrArg (fun p : F[X] ↦ p.coeff (l : ℕ)) heq
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l] at hcl
      · simp only [coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_one,
          polyRemCoeff_eq_mirror] at hcl
        simp [hcl]
      · intro m _ hml; rw [coeff_C_mul_X_pow, ite_eq_right_iff]
        exact fun h ↦ absurd (Fin.ext h.symm) hml
      · exact fun h ↦ absurd (Finset.mem_univ l) h
    · intro hall
      have hcoord : ∀ l : Fin L.length, polyRemCoeff t n l = if l.1 = 0 then 1 else 0 :=
        fun l ↦ by simpa [polyRemCoeff_eq_mirror] using hall l (List.mem_finRange l)
      rw [Finset.sum_eq_single ⟨0, NeZero.pos L.length⟩]
      · simp [hcoord 0]
      · intro l _ hl0; simp [hcoord l, show (l : ℕ) ≠ 0 from fun h ↦ hl0 (Fin.ext h)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
  constructor
  · rintro ⟨q, hq⟩
    rw [← hsum_iff, ← modByMonic_X_pow_eq_sum_polyRemCoeff hmon hdeg t ht n]
    have hdeg1 : (1 : F[X]).degree < g.degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
      exact WithBot.coe_lt_coe.mpr (NeZero.pos L.length)
    exact (Polynomial.div_modByMonic_unique q 1 hmon ⟨by linear_combination -hq, hdeg1⟩).2
  · intro hcheck
    have hdvd := dvd_X_pow_sub_sum_polyRemCoeff hmon hdeg t ht n
    rwa [hsum_iff.mpr hcheck] at hdvd

private lemma not_dvd_X_pow_sub_one_of_mirror_eq_false {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {L : List F} [NeZero L.length] (t : Fin L.length → F)
    (ht : ∀ l : Fin L.length, t l = (polyFromDesc ((1 : F) :: L)).coeff l)
    (h : ((List.finRange L.length).all fun l : Fin L.length ↦
      remCoeffMirror t n l == if l.1 = 0 then (1 : F) else 0) = false) :
    ¬ (polyFromDesc ((1 : F) :: L) ∣ X ^ n - 1) := by
  rw [dvd_X_pow_sub_one_iff_mirror t ht, h]; exact Bool.false_ne_true

private lemma isSelfReciprocalPoly_polyFromDesc_cons_one {F : Type*} [Field F] [DecidableEq F]
    (L : List F) (hc0 : (((1 : F) :: L).reverse[0]?).getD 0 ≠ 0)
    (hcheck : ((List.range (L.length + 1)).all fun m ↦
      (((1 : F) :: L).reverse[L.length - m]?).getD 0 ==
        (((1 : F) :: L).reverse[0]?).getD 0 *
          (((1 : F) :: L).reverse[m]?).getD 0) = true) :
    (polyFromDesc ((1 : F) :: L)).IsSelfReciprocalPoly := by
  set g : F[X] := polyFromDesc ((1 : F) :: L)
  have hmon : g.Monic := monic_polyFromDesc_cons_one L
  have hdeg : g.natDegree = L.length := natDegree_polyFromDesc_cons one_ne_zero L
  have hg0 : g.coeff 0 = (((1 : F) :: L).reverse[0]?).getD 0 := coeff_polyFromDesc _ 0
  rw [Polynomial.isSelfReciprocalPoly_iff_reverse_eq_of_monic hmon]
  refine ⟨hg0 ▸ hc0, ?_⟩
  rw [List.all_eq_true] at hcheck; ext m
  by_cases hm : m ≤ L.length
  · have hm_mem := hcheck m (List.mem_range.mpr (Nat.lt_succ_of_le hm))
    simp only [beq_iff_eq] at hm_mem
    rw [Polynomial.coeff_reverse, hdeg, revAt_le hm, coeff_C_mul, hg0,
      coeff_polyFromDesc, coeff_polyFromDesc, hm_mem]
  · have hrev_deg : g.reverse.natDegree ≤ g.natDegree := by
      rw [Polynomial.reverse_natDegree]; exact Nat.sub_le _ _
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.reverse.natDegree < m),
      coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < m),
      mul_zero]

private lemma noBinomialDvdCheck_of_mirror {R : Type*} [Ring R] [DecidableEq R] (n : ℕ) {d : ℕ}
    (t : Fin d → R) (h : noBinCheckMirror n t = true) : noBinomialDvdCheck n t = true := by
  rwa [noBinomialDvdCheck_eq_mirror]

private lemma noTrinomialRangeCheck_append {R : Type*} [Ring R] [DecidableEq R]
    {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {d : ℕ} (t : Fin d → R)
    (h1 : noTrinomialRangeCheck n a b t = true)
    (h2 : noTrinomialRangeCheck n b c t = true) :
    noTrinomialRangeCheck n a c t = true := by
  rw [noTrinomialRangeCheck_def] at h1 h2 ⊢; rw [List.all_eq_true] at h1 h2 ⊢
  intro δ hδ; rw [List.mem_range] at hδ
  by_cases hlt : a + δ < b
  · exact h1 δ (List.mem_range.mpr (by omega))
  · have h := h2 (a + δ - b) (List.mem_range.mpr (by omega))
    rwa [show b + (a + δ - b) = a + δ by omega] at h

private lemma noTrinomialDvdCheck_of_mirror2 {R : Type*} [Ring R] [DecidableEq R] {n : ℕ}
    (mid : ℕ) (h1 : 1 ≤ mid) (h2 : mid ≤ n) {d : ℕ} (t : Fin d → R)
    (hlo : noTriRangeMirror n 1 mid t = true) (hhi : noTriRangeMirror n mid n t = true) :
    noTrinomialDvdCheck n t = true :=
  noTrinomialDvdCheck_of_split mid h1 h2 t
    (by rw [noTrinomialRangeCheck_eq_mirror]; exact hlo)
    (by rw [noTrinomialRangeCheck_eq_mirror]; exact hhi)

private lemma noTrinomialDvdCheck_of_mirror4 {R : Type*} [Ring R] [DecidableEq R] {n : ℕ}
    (m₁ m₂ m₃ : ℕ) (h1 : 1 ≤ m₁) (h2 : m₁ ≤ m₂) (h3 : m₂ ≤ m₃) (h4 : m₃ ≤ n)
    {d : ℕ} (t : Fin d → R)
    (hr1 : noTriRangeMirror n 1 m₁ t = true) (hr2 : noTriRangeMirror n m₁ m₂ t = true)
    (hr3 : noTriRangeMirror n m₂ m₃ t = true) (hr4 : noTriRangeMirror n m₃ n t = true) :
    noTrinomialDvdCheck n t = true := by
  rw [noTrinomialDvdCheck_def]
  simp only [← noTrinomialRangeCheck_eq_mirror] at hr1 hr2 hr3 hr4
  exact noTrinomialRangeCheck_append h1 (le_trans h2 (le_trans h3 h4)) t hr1
    (noTrinomialRangeCheck_append h2 (le_trans h3 h4) t hr2
      (noTrinomialRangeCheck_append h3 h4 t hr3 hr4))

private lemma isCyclicCode_directSum_cyclic_e2 {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    TauCeti.IsCyclicCode (directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂]) := by
  rw [show ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂] =
      (fun i : Fin 2 ↦ TauCeti.cyclicCodeOfGenPoly n (![g₁, g₂] i)) from
    funext fun i ↦ by fin_cases i <;> rfl]
  exact isCyclicCode_directSum_cyclic α hα hroots ![g₁, g₂] fun i ↦ by fin_cases i <;> assumption

private lemma isLCD_directSum_cyclic_e2_of_coprime {F : Type*} [Field F] [Fintype F]
    {n : ℕ} [NeZero n] (hnq : Nat.Coprime n (Fintype.card F)) (α : Fin 2 → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F)) {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hsr₁ : g₁.IsSelfReciprocalPoly)
    (hg₂ : g₂ ∣ X ^ n - 1) (hsr₂ : g₂.IsSelfReciprocalPoly) :
    Submodule.IsLCD (grayImage α hα hroots M (directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂])) := by
  rw [show ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂] =
      (fun i : Fin 2 ↦ TauCeti.cyclicCodeOfGenPoly n (![g₁, g₂] i)) from
    funext fun i ↦ by fin_cases i <;> rfl]
  exact isLCD_directSum_cyclic_of_coprime hnq α hα hroots hγ hM ![g₁, g₂] fun i ↦ by
    fin_cases i <;> exact ⟨‹_›, ‹_›⟩

private lemma crtPair_mem_and_ne_zero {F : Type*} [Field F] {n : ℕ}
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M)
    (C₀ C₁ : TauCeti.LinearCode F (Fin n)) (s₀ s₁ : Fin n → F)
    (hs₀ : s₀ ∈ C₀) (hs₁ : s₁ ∈ C₁) (hne : s₀ ≠ 0 ∨ s₁ ≠ 0) :
    let v : Fin n → RingR F 2 := fun j ↦
      algebraMap F (RingR F 2) (s₀ j) * crtIdempotent α 0 +
        algebraMap F (RingR F 2) (s₁ j) * crtIdempotent α 1
    v ∈ directSumRingCode α hα hroots ![C₀, C₁] ∧ grayMap α hα hroots M n v ≠ 0 := by
  intro v
  refine ⟨(mem_directSumRingCode_iff_exists _ _ _ _ _).mpr ⟨![s₀, s₁],
    fun i ↦ by fin_cases i <;> assumption, funext fun j ↦ by simp [v, Fin.sum_univ_two]⟩,
    fun h0 ↦ ?_⟩
  have hv0 : v = 0 := (grayMap_bijective α hα hroots hM n).injective (h0.trans (map_zero _).symm)
  rcases hne with h | h <;> apply h <;> ext j
  · simpa [v] using congrArg (fun r ↦ ringRCrtEquiv α hα hroots r 0) (congrFun hv0 j)
  · simpa [v] using congrArg (fun r ↦ ringRCrtEquiv α hα hroots r 1) (congrFun hv0 j)

private lemma hammingNorm_polyToCodeword_X_add_C {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) {a : F} (ha : a ≠ 0) :
    TauCeti.polyToCodeword n (X + C a) ∈ TauCeti.cyclicCodeOfGenPoly n (X + C a) ∧
      TauCeti.polyToCodeword n (X + C a) ≠ 0 ∧
      hammingNorm (TauCeti.polyToCodeword n (X + C a)) = 2 := by
  set s := TauCeti.polyToCodeword n (X + C a)
  have hdeg : (X + C a : F[X]).degree < (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.X_add_C_ne_zero a), natDegree_X_add_C a]
    exact Nat.cast_lt.mpr (by omega)
  have hs1 : s ⟨1, by omega⟩ = 1 := by simp [s, TauCeti.polyToCodeword_apply]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ s j ≠ 0) =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, s, TauCeti.polyToCodeword_apply, Fin.ext_iff]
    by_cases hj0 : (j : ℕ) = 0
    · simp [hj0, ha]
    · by_cases hj1 : (j : ℕ) = 1
      · simp [hj1]
      · simp [coeff_X, coeff_C, hj0, hj1, Ne.symm hj1]
  have hnorm : hammingNorm s = 2 := by
    change (Finset.univ.filter fun j : Fin n ↦ s j ≠ 0).card = 2
    rw [hfilt, Finset.card_pair (fun h ↦ by simp [Fin.ext_iff] at h)]
  exact ⟨TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg dvd_rfl,
    fun h ↦ one_ne_zero (hs1 ▸ congrFun h ⟨1, by omega⟩), hnorm⟩

private lemma hammingMinDist_le_four_of_X_add_C_comp1 {F : Type*} [Field F] [DecidableEq F]
    (n : ℕ) (hn : 2 ≤ n) (α : Fin 2 → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin 2, α i ^ 2 = 1) {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M)
    (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) (h10 : M 1 0 ≠ 0) (h11 : M 1 1 ≠ 0)
    (g₁ : F[X]) (a : F) (ha : a ≠ 0) :
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n (X + C a)]
    grayImage α hα hroots M code ≠ ⊥ ∧
      (grayImage α hα hroots M code : Set (Fin (2 * n) → F)).hammingMinDist ≤ 4 := by
  intro code
  obtain ⟨hmem, hne0, hnorm⟩ := hammingNorm_polyToCodeword_X_add_C (n := n) hn ha
  set s := TauCeti.polyToCodeword n (X + C a)
  obtain ⟨hv_mem, hgv0⟩ := crtPair_mem_and_ne_zero α hα hroots hM _ _ 0 s
    (Submodule.zero_mem _) hmem (Or.inr hne0)
  have hbd := (hammingNorm_grayMap_e2_bounds α hα hroots hM h00 h01 h10 h11 0 s).2.2.1 rfl
  exact hammingMinDist_le_of_mem_ne_zero
    ((mem_grayImage α hα hroots M code _).mpr ⟨_, hv_mem, rfl⟩) hgv0 (by rw [hbd, hnorm])

private lemma hammingMinDist_eq_four_of_comp0 {F : Type*} [Field F] [DecidableEq F]
    (n : ℕ) (hn : 2 ≤ n) (α : Fin 2 → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin 2, α i ^ 2 = 1) {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M)
    (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) (h10 : M 1 0 ≠ 0) (h11 : M 1 1 ≠ 0)
    (L : List F) [NeZero L.length] (hc0 : (polyFromDesc ((1 : F) :: L)).coeff 0 ≠ 0)
    (t : Fin L.length → F)
    (ht : ∀ l : Fin L.length, t l = (polyFromDesc ((1 : F) :: L)).coeff l)
    (hbin : noBinomialDvdCheck n t = true) (htri : noTrinomialDvdCheck n t = true)
    (a : F) (ha : a ≠ 0) :
    (grayImage α hα hroots M
      (directSumRingCode α hα hroots
        ![TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : F) :: L)),
          TauCeti.cyclicCodeOfGenPoly n (polyFromDesc [(1 : F), a])]) :
      Set (Fin (2 * n) → F)).hammingMinDist = 4 := by
  rw [show polyFromDesc [(1 : F), a] = X + C a by simp]
  obtain ⟨hne_bot, hle4⟩ := hammingMinDist_le_four_of_X_add_C_comp1 n hn α hα hroots hM
    h00 h01 h10 h11 (polyFromDesc ((1 : F) :: L)) a ha
  have hge4 := four_le_hammingMinDist_grayImage_e2_of_comp α hα hroots hM h00 h01 h10 h11
    hne_bot (Or.inl ⟨fun v hv hv0 ↦ four_le_hammingNorm_of_dvd (monic_polyFromDesc_cons_one L)
      (natDegree_polyFromDesc_cons one_ne_zero L) hc0 t ht hbin htri hv hv0,
    fun v hv hv0 ↦ two_le_hammingNorm_of_mem_cyclicCodeOfGenPoly
      (by rw [natDegree_X_add_C]) (by simpa using ha) hv hv0⟩)
  exact Nat.le_antisymm hle4 hge4

private lemma hammingMinDist_eq_four_of_comp1 {F : Type*} [Field F] [DecidableEq F]
    (n : ℕ) (hn : 2 ≤ n) (α : Fin 2 → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin 2, α i ^ 2 = 1) {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M)
    (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) (h10 : M 1 0 ≠ 0) (h11 : M 1 1 ≠ 0)
    (a : F) (ha : a ≠ 0) (L : List F) [NeZero L.length]
    (hc0 : (polyFromDesc ((1 : F) :: L)).coeff 0 ≠ 0) (t : Fin L.length → F)
    (ht : ∀ l : Fin L.length, t l = (polyFromDesc ((1 : F) :: L)).coeff l)
    (hbin : noBinomialDvdCheck n t = true) (htri : noTrinomialDvdCheck n t = true) :
    (grayImage α hα hroots M
      (directSumRingCode α hα hroots
        ![TauCeti.cyclicCodeOfGenPoly n (polyFromDesc [(1 : F), a]),
          TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : F) :: L))]) :
      Set (Fin (2 * n) → F)).hammingMinDist = 4 := by
  rw [show polyFromDesc [(1 : F), a] = X + C a by simp]
  obtain ⟨hmem, hne0, hnorm⟩ := hammingNorm_polyToCodeword_X_add_C (n := n) hn ha
  obtain ⟨hv_mem, hgv0⟩ := crtPair_mem_and_ne_zero α hα hroots hM _
    (TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : F) :: L)))
    (TauCeti.polyToCodeword n (X + C a)) 0 hmem (Submodule.zero_mem _) (Or.inl hne0)
  have hbd := (hammingNorm_grayMap_e2_bounds α hα hroots hM h00 h01 h10 h11
    (TauCeti.polyToCodeword n (X + C a)) 0).2.2.2 rfl
  obtain ⟨hne_bot, hle4⟩ := hammingMinDist_le_of_mem_ne_zero
    ((mem_grayImage α hα hroots M _ _).mpr ⟨_, hv_mem, rfl⟩) hgv0 (by rw [hbd, hnorm])
  exact Nat.le_antisymm hle4 (four_le_hammingMinDist_grayImage_e2_of_comp α hα hroots hM
    h00 h01 h10 h11 hne_bot (Or.inr ⟨fun v hv hv0 ↦ two_le_hammingNorm_of_mem_cyclicCodeOfGenPoly
      (by rw [natDegree_X_add_C]) (by simpa using ha) hv hv0,
    fun v hv hv0 ↦ four_le_hammingNorm_of_dvd (monic_polyFromDesc_cons_one L)
      (natDegree_polyFromDesc_cons one_ne_zero L) hc0 t ht hbin htri hv hv0⟩))

private lemma four_le_hammingMinDist_table3_row1_zmod5
    (α : Fin 2 → ZMod 5) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    (hunit : IsUnit (Matrix.of ![![1, -1], ![1, 1]] : Matrix (Fin 2) (Fin 2) (ZMod 5))) :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 5)[X] := polyFromDesc ([1, 1, 1] : List (ZMod 5))
    let g₂ : (ZMod 5)[X] := polyFromDesc ([1, 4] : List (ZMod 5))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 3 g₁, TauCeti.cyclicCodeOfGenPoly 3 g₂]
    grayImage α hα hroots M code ≠ ⊥ →
      4 ≤ (grayImage α hα hroots M code : Set (Fin (2 * 3) → ZMod 5)).hammingMinDist := by
  intro M g₁ g₂ code hne_bot
  refine (Set.le_hammingMinDist_iff_hammingNorm
    (E := (grayImage α hα hroots M code).toAddSubgroup)
    (fun h ↦ hne_bot (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp h x))).mpr ?_
  rintro w ⟨v, hv, rfl⟩ hw0
  obtain ⟨a, ha, rfl⟩ := (mem_directSumRingCode_iff_exists _ _ _ _ _).mp hv
  have hv_eq : (fun j ↦ ∑ i : Fin 2,
      algebraMap (ZMod 5) (RingR (ZMod 5) 2) (a i j) * crtIdempotent α i) =
      fun j ↦ algebraMap (ZMod 5) (RingR (ZMod 5) 2) (a 0 j) * crtIdempotent α 0 +
        algebraMap (ZMod 5) (RingR (ZMod 5) 2) (a 1 j) * crtIdempotent α 1 :=
    funext fun j ↦ Fin.sum_univ_two _
  rw [hv_eq]
  by_cases ha0 : a 0 = 0
  · have ha1 : a 1 ≠ 0 := fun h1 ↦ hw0 (by
      rw [hv_eq]; simp [ha0, h1, show (fun _ : Fin 3 ↦ (0 : RingR (ZMod 5) 2)) = 0 from rfl])
    have h2 : 2 ≤ hammingNorm (a 1) := two_le_hammingNorm_of_mem_cyclicCodeOfGenPoly
      (by dsimp [g₂]; rw [natDegree_polyFromDesc_cons one_ne_zero]; simp)
      (by dsimp [g₂]; rw [coeff_polyFromDesc]; decide) (ha 1) ha1
    have hbd := (hammingNorm_grayMap_e2_bounds α hα hroots hunit
      (by decide) (by decide) (by decide) (by decide) (a 0) (a 1)).2.2.1 ha0
    rw [hbd]; omega
  · obtain ⟨q, hq⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp (ha 0)
    have hq0 : q ≠ 0 := fun h ↦ ha0 (TauCeti.codewordToPoly_injective
      (by rw [hq, h, mul_zero, map_zero]))
    have hdeg_lt := TauCeti.natDegree_codewordToPoly_lt (a 0)
    have hdeg_q : q.natDegree = 0 := by
      rw [hq, Polynomial.natDegree_mul (monic_polyFromDesc_cons_one [1, 1]).ne_zero hq0,
        natDegree_polyFromDesc_cons one_ne_zero [1, 1]] at hdeg_lt
      simp at hdeg_lt; omega
    have hq_eq : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_q
    set c : ZMod 5 := q.coeff 0
    have hc0 : c ≠ 0 := fun h ↦ hq0 (by rw [hq_eq, h, map_zero])
    have ha0_const : ∀ j : Fin 3, a 0 j = c := fun j ↦ by
      rw [← TauCeti.coeff_codewordToPoly (a 0) j, hq, hq_eq, mul_comm, coeff_C_mul]
      rw [show g₁.coeff (j : ℕ) = 1 by fin_cases j <;> rw [coeff_polyFromDesc] <;> decide,
        mul_one]
    have ha1_sum : a 1 0 + a 1 1 + a 1 2 = 0 := by
      have hg2_ev : g₂.eval (1 : ZMod 5) = 0 := by
        simp only [g₂, polyFromDesc_pair, eval_add, eval_mul, eval_C, eval_X]; decide
      obtain ⟨r, hr⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp (ha 1)
      have hev := congrArg (eval (1 : ZMod 5)) hr
      rw [eval_mul, hg2_ev, zero_mul, TauCeti.eval_codewordToPoly, Fin.sum_univ_three] at hev
      simpa using hev
    have hgw : ∀ j : Fin 3,
        grayWeight α hα hroots M
          (algebraMap (ZMod 5) (RingR (ZMod 5) 2) (a 0 j) * crtIdempotent α 0 +
            algebraMap (ZMod 5) (RingR (ZMod 5) 2) (a 1 j) * crtIdempotent α 1) =
          hammingNorm ![c + a 1 j, -c + a 1 j] := fun j ↦ by
      rw [grayWeight_def, grayMapSingle_def,
        show ringRCrtEquiv α hα hroots _ = ![c, a 1 j] from by
          ext i; fin_cases i <;> simp [ha0_const j],
        show ![c, a 1 j] ᵥ* M = ![c + a 1 j, -c + a 1 j] from by
          ext i; fin_cases i <;> simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_two]]
    have hge1 : ∀ j : Fin 3, 1 ≤ hammingNorm ![c + a 1 j, -c + a 1 j] := fun j ↦
      Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr fun h0 ↦
        (mul_ne_zero (by decide : (2 : ZMod 5) ≠ 0) hc0) (by
          have h0' := congrFun h0 0; have h1' := congrFun h0 1
          simp at h0' h1'; linear_combination h0' - h1'))
    have heq2 : ∀ j : Fin 3, a 1 j ≠ c → a 1 j ≠ -c →
        hammingNorm ![c + a 1 j, -c + a 1 j] = 2 := fun j h1 h2 ↦ by
      have hx0 : c + a 1 j ≠ 0 := fun h ↦ h2 (eq_neg_of_add_eq_zero_right h)
      have hx1 : -c + a 1 j ≠ 0 := fun h ↦ h1 (by linear_combination h)
      change (Finset.univ.filter fun i : Fin 2 ↦
        (![c + a 1 j, -c + a 1 j] : Fin 2 → ZMod 5) i ≠ 0).card = 2
      rw [Finset.card_filter, Fin.sum_univ_two]; simp [hx0, hx1]
    by_contra hlt4
    rw [hammingNorm_grayMap, grayWordWeight_def, Fin.sum_univ_three, hgw, hgw, hgw] at hlt4
    have hw0_ge := hge1 0; have hw1_ge := hge1 1; have hw2_ge := hge1 2
    have hunit_j : ∀ j : Fin 3, a 1 j * c⁻¹ = 1 ∨ a 1 j * c⁻¹ = -1 := fun j ↦ by
      have hc : a 1 j = c ∨ a 1 j = -c := by
        fin_cases j <;> by_contra hn <;> push Not at hn
        · exact absurd (heq2 0 hn.1 hn.2) (by omega)
        · exact absurd (heq2 1 hn.1 hn.2) (by omega)
        · exact absurd (heq2 2 hn.1 hn.2) (by omega)
      rcases hc with h | h <;> simp [h, mul_inv_cancel₀ hc0]
    exact (by decide : ∀ x y z : ZMod 5,
      (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) → x + y + z ≠ 0)
      _ _ _ (hunit_j 0) (hunit_j 1) (hunit_j 2) (by linear_combination c⁻¹ * ha1_sum)

private lemma zmod5_table3_row_lcd_d4 (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (hn5 : Nat.Coprime n (Fintype.card (ZMod 5)))
    (α : Fin 2 → ZMod 5) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    (hMMT : (Matrix.of ![![1, -1], ![1, 1]] : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
      (Matrix.of ![![1, -1], ![1, 1]] : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ = (2 : ZMod 5) • 1)
    (hunit : IsUnit (Matrix.of ![![1, -1], ![1, 1]] : Matrix (Fin 2) (Fin 2) (ZMod 5)))
    (L : List (ZMod 5)) [NeZero L.length] (t : Fin L.length → ZMod 5)
    (ht : ∀ l : Fin L.length, t l = (polyFromDesc ((1 : ZMod 5) :: L)).coeff l)
    (hdvd1 : ((List.finRange L.length).all fun l : Fin L.length ↦
      remCoeffMirror t n l == if l.1 = 0 then (1 : ZMod 5) else 0) = true)
    (hdvd2 : (-(4 : ZMod 5)) ^ n = 1) (hc0 : (polyFromDesc ((1 : ZMod 5) :: L)).coeff 0 ≠ 0)
    (hsr1 : (((1 : ZMod 5) :: L).reverse[0]?).getD 0 ≠ 0)
    (hsr2 : ((List.range (L.length + 1)).all fun m ↦
      (((1 : ZMod 5) :: L).reverse[L.length - m]?).getD 0 ==
        (((1 : ZMod 5) :: L).reverse[0]?).getD 0 *
          (((1 : ZMod 5) :: L).reverse[m]?).getD 0) = true)
    (hbin : noBinCheckMirror n t = true) (htri : noTrinomialDvdCheck n t = true) :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, -1], ![1, 1]]
    let img := grayImage α hα hroots M (directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod 5) :: L)),
        TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ([1, 4] : List (ZMod 5)))])
    Submodule.IsLCD img ∧ Module.finrank (ZMod 5) img = (n - L.length) + (n - 1) ∧
      (img : Set (Fin (2 * n) → ZMod 5)).hammingMinDist = 4 := by
  have hd1 : polyFromDesc ((1 : ZMod 5) :: L) ∣ X ^ n - 1 :=
    (dvd_X_pow_sub_one_iff_mirror t ht).mpr hdvd1
  have hd2 : polyFromDesc ([1, 4] : List (ZMod 5)) ∣ X ^ n - 1 := by
    rw [show polyFromDesc ([1, 4] : List (ZMod 5)) = X + C 4 by simp]
    exact dvd_X_pow_sub_one_of_root n 4 hdvd2
  refine ⟨isLCD_directSum_cyclic_e2_of_coprime hn5 α hα hroots (by decide) hMMT hd1
    (isSelfReciprocalPoly_polyFromDesc_cons_one L hsr1 hsr2) hd2
    (isSelfReciprocalPoly_polyFromDesc_cons_one [4] (by decide) (by decide)), ?_, ?_⟩
  · rw [finrank_grayImage_directSum_cyclic_e2 α hα hroots hunit hd1 hd2,
      natDegree_polyFromDesc_cons one_ne_zero L,
      natDegree_polyFromDesc_cons one_ne_zero [4]]; rfl
  · exact hammingMinDist_eq_four_of_comp0 n hn α hα hroots hunit (by decide) (by decide)
      (by decide) (by decide) L hc0 t ht (noBinomialDvdCheck_of_mirror n t hbin) htri
      4 (by decide)

/-- **Erratum 4 — Table 1, Row 13 (`main.tex:635`)**:
for $q = 7$, $n = 14$, $g_1 = x^4 + 5x^3 + 2x + 6$, $g_2 = x + 6$, and
$M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$, the source claims $[28, 24, 4]$.
Both $g_1$ and $g_2$ divide $x^{14} - 1$ and produce a cyclic Gray image of length $28$ and
minimum distance $4$, yet $\dim_{\mathbb{F}_7} \varphi(\mathcal{C}) =
(14 - 4) + (14 - 1) = 23 \neq 24$ (true parameters $[28, 23, 4]$). -/
theorem erratum_table1_row13_dim :
    let α : Fin 2 → ZMod 7 := twoRoots (ZMod 7)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc ([1, 5, 0, 2, 6] : List (ZMod 7))
    let g₂ : (ZMod 7)[X] := polyFromDesc ([1, 6] : List (ZMod 7))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 14 g₁, TauCeti.cyclicCodeOfGenPoly 14 g₂]
    Nat.Prime 7 ∧ (7 ≠ 2) ∧ (2 ≤ 2) ∧ (2 ∣ Fintype.card (ZMod 7) - 1) ∧ (1 ≤ 14) ∧
      IsUnit M ∧ M * Mᵀ = (8 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∧
      ((8 : ZMod 7) ≠ 0) ∧ (∃ c : ZMod 7, c ≠ 0 ∧ (8 : ZMod 7) ^ 2 = c ^ 2) ∧
      2 * 14 = 28 ∧ g₁ ∣ X ^ 14 - 1 ∧ g₂ ∣ X ^ 14 - 1 ∧ TauCeti.IsCyclicCode code ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 23 ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) ≠ 24 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 14) → ZMod 7)).hammingMinDist = 4 := by
  intro α hα hroots M g₁ g₂ code
  have hMMT : M * Mᵀ = (8 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul (by decide : (8 : ZMod 7) ≠ 0) hMMT
  let L : List (ZMod 7) := [5, 0, 2, 6]
  let t : Fin L.length → ZMod 7 := ![6, 2, 0, 5]
  have ht : ∀ l : Fin L.length, t l = g₁.coeff l :=
    fun l ↦ by fin_cases l <;> rw [coeff_polyFromDesc] <;> decide
  have hd1 : g₁ ∣ X ^ 14 - 1 := (dvd_X_pow_sub_one_iff_mirror t ht).mpr (by decide)
  have hd2 : g₂ ∣ X ^ 14 - 1 :=
    (by simp [g₂] : g₂ = X + C 6) ▸ dvd_X_pow_sub_one_of_root 14 6 (by decide)
  have hdim : Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 23 :=
    finrank_grayImage_directSum_polyFromDesc_e2 α hα hroots hunit L [6] (by decide) (by decide)
  have hdist := hammingMinDist_eq_four_of_comp0 14 (by omega) α hα hroots hunit
    (by decide) (by decide) (by decide) (by decide) L (by rw [coeff_polyFromDesc]; decide) t ht
    (noBinomialDvdCheck_of_mirror 14 t (by decide))
    (noTrinomialDvdCheck_of_mirror2 7 (by omega) (by omega) t (by decide) (by decide))
    6 (by decide)
  exact ⟨by decide, by decide, le_rfl, by decide, by omega, hunit, hMMT, by decide,
    ⟨1, by decide, by decide⟩, rfl, hd1, hd2,
    isCyclicCode_directSum_cyclic_e2 α hα hroots hd1 hd2, hdim, by omega, hdist⟩

/-- **Erratum 5 — Table 1, Row 14 (`main.tex:637`)**:
for $q = 7$, $g_1 = x + 6$, $g_2 = x^4 + 3x^3 + 5x^2 + 4x + 1$, and
$M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$, the source prints length $n = 14$
with $[32, 27, 4]$, whereas $2 \cdot 14 = 28 \neq 32$, $g_2 \nmid x^{14} - 1$, and the direct-sum
code has Gray-image dimension $23 \neq 27$; at $n = 16$, $2n = 32$, $g_1, g_2 \mid x^{16} - 1$,
and the cyclic Gray image has true parameters $[32, 27, 4]$. -/
theorem erratum_table1_row14_length_and_div :
    let α : Fin 2 → ZMod 7 := twoRoots (ZMod 7)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc ([1, 6] : List (ZMod 7))
    let g₂ : (ZMod 7)[X] := polyFromDesc ([1, 3, 5, 4, 1] : List (ZMod 7))
    let code14 := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 14 g₁, TauCeti.cyclicCodeOfGenPoly 14 g₂]
    let code16 := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 16 g₁, TauCeti.cyclicCodeOfGenPoly 16 g₂]
    Nat.Prime 7 ∧ (7 ≠ 2) ∧ (2 ≤ 2) ∧ (2 ∣ Fintype.card (ZMod 7) - 1) ∧
      IsUnit M ∧ M * Mᵀ = (8 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∧
      ((8 : ZMod 7) ≠ 0) ∧ (∃ c : ZMod 7, c ≠ 0 ∧ (8 : ZMod 7) ^ 2 = c ^ 2) ∧
      2 * 14 ≠ 32 ∧ g₁ ∣ X ^ 14 - 1 ∧ ¬ (g₂ ∣ X ^ 14 - 1) ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code14) = 23 ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code14) ≠ 27 ∧
      2 * 16 = 32 ∧ g₁ ∣ X ^ 16 - 1 ∧ g₂ ∣ X ^ 16 - 1 ∧ TauCeti.IsCyclicCode code16 ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code16) = 27 ∧
      (grayImage α hα hroots M code16 : Set (Fin (2 * 16) → ZMod 7)).hammingMinDist = 4 := by
  intro α hα hroots M g₁ g₂ code14 code16
  have hMMT : M * Mᵀ = (8 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul (by decide : (8 : ZMod 7) ≠ 0) hMMT
  let L : List (ZMod 7) := [3, 5, 4, 1]
  let t : Fin L.length → ZMod 7 := ![1, 4, 5, 3]
  have ht : ∀ l : Fin L.length, t l = g₂.coeff l :=
    fun l ↦ by fin_cases l <;> rw [coeff_polyFromDesc] <;> decide
  have hg1 : g₁ = X + C 6 := by simp [g₁]
  have hd14_1 : g₁ ∣ X ^ 14 - 1 := hg1 ▸ dvd_X_pow_sub_one_of_root 14 6 (by decide)
  have hnd14_2 : ¬ (g₂ ∣ X ^ 14 - 1) :=
    not_dvd_X_pow_sub_one_of_mirror_eq_false t ht (by decide)
  have hdim14 : Module.finrank (ZMod 7) (grayImage α hα hroots M code14) = 23 :=
    finrank_grayImage_directSum_polyFromDesc_e2 α hα hroots hunit [6] L (by decide) (by decide)
  have hd16_1 : g₁ ∣ X ^ 16 - 1 := hg1 ▸ dvd_X_pow_sub_one_of_root 16 6 (by decide)
  have hd16_2 : g₂ ∣ X ^ 16 - 1 := (dvd_X_pow_sub_one_iff_mirror t ht).mpr (by decide)
  have hdim16 : Module.finrank (ZMod 7) (grayImage α hα hroots M code16) = 27 :=
    finrank_grayImage_directSum_polyFromDesc_e2 α hα hroots hunit [6] L (by decide) (by decide)
  have hdist16 := hammingMinDist_eq_four_of_comp1 16 (by omega) α hα hroots hunit (by decide)
    (by decide) (by decide) (by decide) 6 (by decide) L (by rw [coeff_polyFromDesc]; decide) t ht
    (noBinomialDvdCheck_of_mirror 16 t (by decide))
    (noTrinomialDvdCheck_of_mirror2 8 (by omega) (by omega) t (by decide) (by decide))
  exact ⟨by decide, by decide, le_rfl, by decide, hunit, hMMT, by decide,
    ⟨1, by decide, by decide⟩, by omega, hd14_1, hnd14_2, hdim14, by omega, rfl, hd16_1,
    hd16_2, isCyclicCode_directSum_cyclic_e2 α hα hroots hd16_1 hd16_2, hdim16, hdist16⟩

/-- **Erratum 6 — Table 2, Row 6 (`main.tex:689`)**:
for $q = 19$, $n = 9$, $g_1 = x + 3$, $g_2 = x + 8$, and
$M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$, the source prints MDS parameters
$[18, 6, 3]$, whereas $g_1, g_2 \mid x^9 - 1$, $\dim_{\mathbb{F}_{19}} \varphi(\mathcal{C}) =
(9 - 1) + (9 - 1) = 16 \neq 6$, $18 - 6 + 1 \neq 3$, and $18 - 16 + 1 = 3$ with an explicit
weight-$3$ codeword in $\varphi(\mathcal{C})$ (giving true MDS parameters $[18, 16, 3]$). -/
theorem erratum_table2_row6_dim :
    let α : Fin 2 → ZMod 19 := twoRoots (ZMod 19)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 19) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 19)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 19) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 19)[X] := polyFromDesc ([1, 3] : List (ZMod 19))
    let g₂ : (ZMod 19)[X] := polyFromDesc ([1, 8] : List (ZMod 19))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 9 g₁, TauCeti.cyclicCodeOfGenPoly 9 g₂]
    Nat.Prime 19 ∧ (19 ≠ 2) ∧ (2 ≤ 2) ∧ (2 ∣ Fintype.card (ZMod 19) - 1) ∧
      IsUnit M ∧ M * Mᵀ = (8 : ZMod 19) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 19)) ∧
      ((8 : ZMod 19) ≠ 0) ∧ (∃ c : ZMod 19, c ≠ 0 ∧ (8 : ZMod 19) ^ 2 = c ^ 2) ∧
      2 * 9 = 18 ∧ g₁ ∣ X ^ 9 - 1 ∧ g₂ ∣ X ^ 9 - 1 ∧ TauCeti.IsCyclicCode code ∧
      Module.finrank (ZMod 19) (grayImage α hα hroots M code) = 16 ∧
      Module.finrank (ZMod 19) (grayImage α hα hroots M code) ≠ 6 ∧
      (18 - 6 + 1 ≠ 3) ∧
      (18 - Module.finrank (ZMod 19) (grayImage α hα hroots M code) + 1 = 3) ∧
      grayImage α hα hroots M code ≠ ⊥ ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 9) → ZMod 19)).hammingMinDist ≤ 3 := by
  intro α hα hroots M g₁ g₂ code
  have hMMT : M * Mᵀ = (8 : ZMod 19) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 19)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul (by decide : (8 : ZMod 19) ≠ 0) hMMT
  have hg1 : g₁ = X + C 3 := by simp [g₁]
  have hg2 : g₂ = X + C 8 := by simp [g₂]
  have hd1 : g₁ ∣ X ^ 9 - 1 := hg1 ▸ dvd_X_pow_sub_one_of_root 9 3 (by decide)
  have hd2 : g₂ ∣ X ^ 9 - 1 := hg2 ▸ dvd_X_pow_sub_one_of_root 9 8 (by decide)
  have hdim : Module.finrank (ZMod 19) (grayImage α hα hroots M code) = 16 :=
    finrank_grayImage_directSum_polyFromDesc_e2 α hα hroots hunit [3] [8]
      (by decide) (by decide)
  set s₁ := TauCeti.polyToCodeword 9 g₁
  set s₂ := TauCeti.polyToCodeword 9 g₂
  have hdeg : ∀ a : ZMod 19, (X + C a).degree < (9 : WithBot ℕ) := fun a ↦ by
    rw [Polynomial.degree_eq_natDegree (Polynomial.X_add_C_ne_zero a), natDegree_X_add_C]; decide
  let v : Fin 9 → RingR (ZMod 19) 2 := fun j ↦
    algebraMap (ZMod 19) (RingR (ZMod 19) 2) (s₁ j) * crtIdempotent α 0 +
      algebraMap (ZMod 19) (RingR (ZMod 19) 2) (s₂ j) * crtIdempotent α 1
  obtain ⟨hv_mem, hgv0⟩ := crtPair_mem_and_ne_zero α hα hroots hunit _ _ s₁ s₂
    (hg1 ▸ TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt (hdeg 3) dvd_rfl)
    (hg2 ▸ TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt (hdeg 8) dvd_rfl)
    (Or.inl fun h0 ↦ (by decide : (1 : ZMod 19) ≠ 0) (by
      have h1 := congrFun h0 1
      simp [s₁, TauCeti.polyToCodeword_apply, hg1] at h1))
  have hwt3 : hammingNorm (grayMap α hα hroots M 9 v) ≤ 3 := by
    have hgw0 : grayWeight α hα hroots M (v 0) = 2 := by
      rw [grayWeight_def, grayMapSingle_def, show ringRCrtEquiv α hα hroots (v 0) = ![3, 8] from
        by ext i; fin_cases i <;> simp [v, s₁, s₂, TauCeti.polyToCodeword_apply, hg1, hg2]]
      decide
    have hgw1 : grayWeight α hα hroots M (v 1) = 1 := by
      rw [grayWeight_def, grayMapSingle_def, show ringRCrtEquiv α hα hroots (v 1) = ![1, 1] from
        by ext i; fin_cases i <;> simp [v, s₁, s₂, TauCeti.polyToCodeword_apply, hg1, hg2]]
      decide
    have hrest : ∀ j : Fin 7, grayWeight α hα hroots M (v j.succ.succ) = 0 := fun j ↦ by
      have h0 : ∀ a : ZMod 19, TauCeti.polyToCodeword 9 (X + C a) j.succ.succ = 0 := fun a ↦ by
        rw [TauCeti.polyToCodeword_apply, coeff_add, coeff_X, coeff_C,
          ite_eq_right_iff.mpr (by simp), ite_eq_right_iff.mpr (by simp), add_zero]
      dsimp only [v, s₁, s₂]; rw [hg1, hg2, h0 3, h0 8]; simp [grayWeight_zero]
    rw [hammingNorm_grayMap, grayWordWeight_def, Fin.sum_univ_succ, Fin.sum_univ_succ,
      show (Fin.succ 0 : Fin 9) = 1 from rfl, Finset.sum_eq_zero (fun j _ ↦ hrest j),
      hgw0, hgw1]; decide
  obtain ⟨hne_bot, hle3⟩ := hammingMinDist_le_of_mem_ne_zero
    ((mem_grayImage α hα hroots M code _).mpr ⟨v, hv_mem, rfl⟩) hgv0 hwt3
  exact ⟨by decide, by decide, le_rfl, by decide, hunit, hMMT, by decide,
    ⟨8, by decide, by decide⟩, rfl, hd1, hd2,
    isCyclicCode_directSum_cyclic_e2 α hα hroots hd1 hd2, hdim, by omega, by omega,
    by omega, hne_bot, hle3⟩

/-- **Erratum 7 — Table 3, Row 6 (`main.tex:730`)**:
for $q = 7$, $g_1 = x^3 + 5x^2 + 2x + 6$, $g_2 = x + 1$, and
$M = \begin{psmallmatrix} 1 & -1 \\ 1 & 1 \end{psmallmatrix}$, the source prints $n = 4$ with
$[12, 8, 4]$, whereas $2 \cdot 4 = 8 \neq 12$, $g_1 \nmid x^4 - 1$, and dimension is $4 \neq 8$;
at $n = 6$, $\gcd(6, 7) = 1$, $g_1, g_2 \mid x^6 - 1$ are self-reciprocal of distinct degrees,
and the LCD Gray image has true parameters $[12, 8, 4]$. -/
theorem erratum_table3_row6_length_and_div :
    let α : Fin 2 → ZMod 7 := twoRoots (ZMod 7)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 7)[X] := polyFromDesc ([1, 5, 2, 6] : List (ZMod 7))
    let g₂ : (ZMod 7)[X] := polyFromDesc ([1, 1] : List (ZMod 7))
    let code4 := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 4 g₁, TauCeti.cyclicCodeOfGenPoly 4 g₂]
    let code6 := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 6 g₁, TauCeti.cyclicCodeOfGenPoly 6 g₂]
    Nat.Prime 7 ∧ (7 ≠ 2) ∧ (2 ≤ 2) ∧ (2 ∣ Fintype.card (ZMod 7) - 1) ∧
      IsUnit M ∧ M * Mᵀ = (2 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∧
      ((2 : ZMod 7) ≠ 0) ∧ (∃ c : ZMod 7, c ≠ 0 ∧ (2 : ZMod 7) ^ 2 = c ^ 2) ∧
      2 * 4 ≠ 12 ∧ ¬ (g₁ ∣ X ^ 4 - 1) ∧ g₂ ∣ X ^ 4 - 1 ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code4) = 4 ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code4) ≠ 8 ∧
      2 * 6 = 12 ∧ Nat.Coprime 6 (Fintype.card (ZMod 7)) ∧
      g₁ ∣ X ^ 6 - 1 ∧ g₂ ∣ X ^ 6 - 1 ∧
      g₁.IsSelfReciprocalPoly ∧ g₂.IsSelfReciprocalPoly ∧ g₁.natDegree ≠ g₂.natDegree ∧
      TauCeti.IsCyclicCode code6 ∧ Submodule.IsLCD (grayImage α hα hroots M code6) ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code6) = 8 ∧
      (grayImage α hα hroots M code6 : Set (Fin (2 * 6) → ZMod 7)).hammingMinDist = 4 := by
  intro α hα hroots M g₁ g₂ code4 code6
  have hMMT : M * Mᵀ = (2 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul (by decide : (2 : ZMod 7) ≠ 0) hMMT
  let L : List (ZMod 7) := [5, 2, 6]
  let t : Fin L.length → ZMod 7 := ![6, 2, 5]
  have ht : ∀ l : Fin L.length, t l = g₁.coeff l :=
    fun l ↦ by fin_cases l <;> rw [coeff_polyFromDesc] <;> decide
  have hg2 : g₂ = X + C 1 := by simp [g₂]
  have hnd4_1 : ¬ (g₁ ∣ X ^ 4 - 1) :=
    not_dvd_X_pow_sub_one_of_mirror_eq_false t ht (by decide)
  have hd4_2 : g₂ ∣ X ^ 4 - 1 := hg2 ▸ dvd_X_pow_sub_one_of_root 4 1 (by decide)
  have hdim4 : Module.finrank (ZMod 7) (grayImage α hα hroots M code4) = 4 :=
    finrank_grayImage_directSum_polyFromDesc_e2 α hα hroots hunit L [1] (by decide) (by decide)
  have hd6_1 : g₁ ∣ X ^ 6 - 1 := (dvd_X_pow_sub_one_iff_mirror t ht).mpr (by decide)
  have hd6_2 : g₂ ∣ X ^ 6 - 1 := hg2 ▸ dvd_X_pow_sub_one_of_root 6 1 (by decide)
  have hsr1 : g₁.IsSelfReciprocalPoly :=
    isSelfReciprocalPoly_polyFromDesc_cons_one L (by decide) (by decide)
  have hsr2 : g₂.IsSelfReciprocalPoly :=
    isSelfReciprocalPoly_polyFromDesc_cons_one [1] (by decide) (by decide)
  have hdeg_ne : g₁.natDegree ≠ g₂.natDegree := by
    rw [natDegree_polyFromDesc_cons one_ne_zero L, natDegree_polyFromDesc_cons one_ne_zero [1]]
    decide
  have hdim6 : Module.finrank (ZMod 7) (grayImage α hα hroots M code6) = 8 :=
    finrank_grayImage_directSum_polyFromDesc_e2 α hα hroots hunit L [1] (by decide) (by decide)
  have hdist6 := hammingMinDist_eq_four_of_comp0 6 (by omega) α hα hroots hunit (by decide)
    (by decide) (by decide) (by decide) L (by rw [coeff_polyFromDesc]; decide) t ht
    (noBinomialDvdCheck_of_mirror 6 t (by decide))
    (noTrinomialDvdCheck_of_mirror2 3 (by omega) (by omega) t (by decide) (by decide))
    1 (by decide)
  exact ⟨by decide, by decide, le_rfl, by decide, hunit, hMMT, by decide,
    ⟨2, by decide, by decide⟩, by omega, hnd4_1, hd4_2, hdim4, by omega, rfl, by decide, hd6_1,
    hd6_2, hsr1, hsr2, hdeg_ne, isCyclicCode_directSum_cyclic_e2 α hα hroots hd6_1 hd6_2,
    isLCD_directSum_cyclic_e2_of_coprime (by decide) α hα hroots (by decide) hMMT hd6_1 hsr1
      hd6_2 hsr2, hdim6, hdist6⟩

/-- **Erratum 8 — Remark 1(2) (`main.tex:535`)**:
Remark 1(2) lists `46,21,4]` among the codes satisfying $n - k + 1 - d = 2$ and asserts that all
remaining codes in Tables 1 and 3 satisfy $n - k + 1 - d = 1$. In fact, $(46, 21, 4)$ gives
$46 - 21 + 1 - 4 = 22 \neq 2$; repaired Table 1 Row 13 $[28, 23, 4]$ has gap $2 \neq 1$; Table 3
Row 9 $[26, 21, 4]$ ($q = 5, n = 13$) has gap $2 \neq 1$; Table 3 Row 4 $[48, 42, 4]$
($q = 5, n = 24$) has gap $3 \neq 1$; and Table 3 Rows 1 and 5 $[6, 3, 4]$ (witnessed by Row 1 at
$q = 5, n = 3$) are MDS with gap $0 \neq 1$. -/
theorem erratum_remark1_part2_gaps :
    let α : Fin 2 → ZMod 5 := twoRoots (ZMod 5)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, -1], ![1, 1]]
    let g₉₁ : (ZMod 5)[X] := polyFromDesc ([1, 1, 4, 1, 1] : List (ZMod 5))
    let g₉₂ : (ZMod 5)[X] := polyFromDesc ([1, 4] : List (ZMod 5))
    let code9 := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 13 g₉₁, TauCeti.cyclicCodeOfGenPoly 13 g₉₂]
    let img9 := grayImage α hα hroots M code9
    let g₄₁ : (ZMod 5)[X] := polyFromDesc ([1, 2, 4, 4, 2, 1] : List (ZMod 5))
    let g₄₂ : (ZMod 5)[X] := polyFromDesc ([1, 4] : List (ZMod 5))
    let code4 := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 24 g₄₁, TauCeti.cyclicCodeOfGenPoly 24 g₄₂]
    let img4 := grayImage α hα hroots M code4
    let g₁₁ : (ZMod 5)[X] := polyFromDesc ([1, 1, 1] : List (ZMod 5))
    let g₁₂ : (ZMod 5)[X] := polyFromDesc ([1, 4] : List (ZMod 5))
    let code1 := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 3 g₁₁, TauCeti.cyclicCodeOfGenPoly 3 g₁₂]
    let img1 := grayImage α hα hroots M code1
    ((46 : ℤ) - 21 + 1 - 4 = 22 ∧ (46 : ℤ) - 21 + 1 - 4 ≠ 2) ∧
    ((28 : ℤ) - 23 + 1 - 4 = 2 ∧ (28 : ℤ) - 23 + 1 - 4 ≠ 1) ∧
    (Submodule.IsLCD img9 ∧ Module.finrank (ZMod 5) img9 = 21 ∧
      (img9 : Set (Fin (2 * 13) → ZMod 5)).hammingMinDist = 4 ∧
      (26 : ℤ) - Module.finrank (ZMod 5) img9 + 1 -
        (img9 : Set (Fin (2 * 13) → ZMod 5)).hammingMinDist = 2 ∧
      (26 : ℤ) - Module.finrank (ZMod 5) img9 + 1 -
        (img9 : Set (Fin (2 * 13) → ZMod 5)).hammingMinDist ≠ 1) ∧
    (Submodule.IsLCD img4 ∧ Module.finrank (ZMod 5) img4 = 42 ∧
      (img4 : Set (Fin (2 * 24) → ZMod 5)).hammingMinDist = 4 ∧
      (48 : ℤ) - Module.finrank (ZMod 5) img4 + 1 -
        (img4 : Set (Fin (2 * 24) → ZMod 5)).hammingMinDist = 3 ∧
      (48 : ℤ) - Module.finrank (ZMod 5) img4 + 1 -
        (img4 : Set (Fin (2 * 24) → ZMod 5)).hammingMinDist ≠ 1) ∧
    (Submodule.IsLCD img1 ∧ Module.finrank (ZMod 5) img1 = 3 ∧
      (img1 : Set (Fin (2 * 3) → ZMod 5)).hammingMinDist = 4 ∧ TauCeti.IsMDS img1 ∧
      (6 : ℤ) - Module.finrank (ZMod 5) img1 + 1 -
        (img1 : Set (Fin (2 * 3) → ZMod 5)).hammingMinDist = 0 ∧
      (6 : ℤ) - Module.finrank (ZMod 5) img1 + 1 -
        (img1 : Set (Fin (2 * 3) → ZMod 5)).hammingMinDist ≠ 1) := by
  intro α hα hroots M g₉₁ g₉₂ code9 img9 g₄₁ g₄₂ code4 img4 g₁₁ g₁₂ code1 img1
  have hMMT : M * Mᵀ = (2 : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul (by decide : (2 : ZMod 5) ≠ 0) hMMT
  have h9 := zmod5_table3_row_lcd_d4 13 (by omega) (by decide) α hα hroots hMMT hunit
    [1, 4, 1, 1] ![1, 1, 4, 1]
    (fun l ↦ by fin_cases l <;> rw [coeff_polyFromDesc] <;> decide)
    (by decide) (by decide) (by rw [coeff_polyFromDesc]; decide) (by decide) (by decide)
    (by decide)
    (noTrinomialDvdCheck_of_mirror2 7 (by omega) (by omega) _ (by decide) (by decide))
  have hdim9 : Module.finrank (ZMod 5) img9 = 21 := h9.2.1
  have hdist9 : (img9 : Set (Fin (2 * 13) → ZMod 5)).hammingMinDist = 4 := h9.2.2
  have h4 := zmod5_table3_row_lcd_d4 24 (by omega) (by decide) α hα hroots hMMT hunit
    [2, 4, 4, 2, 1] ![1, 2, 4, 4, 2]
    (fun l ↦ by fin_cases l <;> rw [coeff_polyFromDesc] <;> decide)
    (by decide) (by decide) (by rw [coeff_polyFromDesc]; decide) (by decide) (by decide)
    (by decide)
    (noTrinomialDvdCheck_of_mirror4 7 13 19 (by omega) (by omega) (by omega) (by omega)
      _ (by decide) (by decide) (by decide) (by decide))
  have hdim4 : Module.finrank (ZMod 5) img4 = 42 := h4.2.1
  have hdist4 : (img4 : Set (Fin (2 * 24) → ZMod 5)).hammingMinDist = 4 := h4.2.2
  have hgpair : g₁₂ = X + C 4 := by simp [g₁₂]
  have hd1_1 : g₁₁ ∣ X ^ 3 - 1 := (dvd_X_pow_sub_one_iff_mirror (![1, 1] : Fin 2 → ZMod 5)
    (fun l ↦ by fin_cases l <;> rw [coeff_polyFromDesc] <;> decide)).mpr (by decide)
  have hd1_2 : g₁₂ ∣ X ^ 3 - 1 := hgpair ▸ dvd_X_pow_sub_one_of_root 3 4 (by decide)
  have hlcd1 := isLCD_directSum_cyclic_e2_of_coprime (by decide) α hα hroots (by decide) hMMT
    hd1_1 (isSelfReciprocalPoly_polyFromDesc_cons_one [1, 1] (by decide) (by decide)) hd1_2
    (isSelfReciprocalPoly_polyFromDesc_cons_one [4] (by decide) (by decide))
  have hdim1 : Module.finrank (ZMod 5) img1 = 3 :=
    finrank_grayImage_directSum_polyFromDesc_e2 α hα hroots hunit [1, 1] [4]
      (by decide) (by decide)
  obtain ⟨hne_bot1, hle1⟩ := show grayImage α hα hroots M code1 ≠ ⊥ ∧
      (grayImage α hα hroots M code1 : Set (Fin (2 * 3) → ZMod 5)).hammingMinDist ≤ 4 from by
    have h := hammingMinDist_le_four_of_X_add_C_comp1 3 (by omega) α hα hroots hunit
      (by decide) (by decide) (by decide) (by decide) g₁₁ 4 (by decide)
    rwa [← hgpair] at h
  have hdist1 : (img1 : Set (Fin (2 * 3) → ZMod 5)).hammingMinDist = 4 :=
    Nat.le_antisymm hle1 (four_le_hammingMinDist_table3_row1_zmod5 α hα hroots hunit hne_bot1)
  have hmds1 : TauCeti.IsMDS img1 :=
    (TauCeti.isMDS_def img1).mpr ⟨hne_bot1, by simp [hdim1, hdist1]⟩
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨h9.1, hdim9, hdist9, by rw [hdim9, hdist9]; omega, by rw [hdim9, hdist9]; omega⟩,
    ⟨h4.1, hdim4, hdist4, by rw [hdim4, hdist4]; omega, by rw [hdim4, hdist4]; omega⟩,
    ⟨hlcd1, hdim1, hdist1, hmds1, by rw [hdim1, hdist1]; omega, by rw [hdim1, hdist1]; omega⟩⟩

end Papers.arxiv_2106_07962
