module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aline Jaqueline de Oliveira Andrade,
   Gabriela C. Moraes, Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira, "Nonlinear
   $*$-Jordan-type derivations on alternative $*$-algebras", arXiv:2105.00955,
   https://arxiv.org/abs/2105.00955, DOI: https://doi.org/10.33048/semi.2022.19.012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00955.Basic

/-!
# Jordan $*$-Derivation and $*$-Preservation Properties (`arXiv:2105.00955`, Claims 9–13)

This module formalizes Claims 9 through 13 of Section 2 of Andrade–Moraes–Ferreira–Ferreira
(`arXiv:2105.00955`). Given an additive map $\Phi : A \to A$ satisfying the two-sided unit
specialization of the nonlinear $*$-Jordan $n$-derivation identity ($n \ge 2$) on a unital
complex alternative $*$-algebra $A$ with a symmetric idempotent $e$ satisfying $(\spadesuit)$
and $(\clubsuit)$, we establish:
1. `claim9_map_one_jordanStarProd`: $\Phi(1_A) \bullet a = 0$ for all $a \in A$.
2. `claim10_star_map_idemp`: $\Phi(e_i)^* = \Phi(e_i)$ for $i \in \{0, 1\}$.
3. `claim11_map_idemp_and_one`:
   $\Phi(e_i) = e_0 \Phi(e_i) e_1 + e_1 \Phi(e_i) e_0$ for $i \in \{0, 1\}$ and $\Phi(1_A) = 0$.
4. `claim12_jordanStarProd`: $\Phi$ is a nonlinear $*$-Jordan derivation.
5. `claim13_map_star`: $\Phi(a^*) = \Phi(a)^*$ for all $a \in A$.
-/

namespace Papers.arxiv_2105_00955

public section

section PrefixAndClaim9

variable {A : Type*} [NonAssocRing A] [StarRing A]

omit [StarRing A] in
private lemma map_nsmul_of_add {Φ : A → A} (hAdd : ∀ x y : A, Φ (x + y) = Φ x + Φ y)
    (m : ℕ) (x : A) : Φ (m • x) = m • Φ x := by
  induction m with
  | zero =>
    have h0 : Φ 0 + Φ 0 = Φ 0 + 0 := by simpa using (hAdd 0 0).symm
    simp only [zero_smul]
    exact add_left_cancel h0
  | succ m ih =>
    rw [succ_nsmul, hAdd, ih, succ_nsmul]

private lemma star_jordanStarProd_one_self (x : A) :
    star (jordanStarProd x 1) = jordanStarProd x 1 := by
  simp only [jordanStarProd_one, star_add, star_star, add_comm]

private lemma jordanStarProd_selfAdjoint_one {z : A} (hz : star z = z) :
    jordanStarProd z 1 = 2 • z := by
  simp only [jordanStarProd_apply, mul_one, one_mul, hz, two_nsmul]

omit [StarRing A] in
private lemma eq_zero_of_add_eq_self {x y : A} (h : x = x + y) : y = 0 := by
  have h' : x + 0 = x + y := by simpa using h
  exact (add_left_cancel h').symm

omit [StarRing A] in
private lemma eq_zero_of_add_self_left {x y : A} (h : x + y = y) : x = 0 := by
  have h' : x + y = 0 + y := by simpa using h
  exact add_right_cancel h'

section ComplexPrefix

variable [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]

omit [StarRing A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma pow_two_complex_smul_eq_nsmul (m : ℕ) (x : A) :
    ((2 : ℂ) ^ m) • x = (2 ^ m) • x := by
  rw [← Nat.cast_ofNat, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [StarRing A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma map_pow_two_nsmul_complex {Φ : A → A} (hAdd : ∀ x y : A, Φ (x + y) = Φ x + Φ y)
    (m : ℕ) (x : A) : Φ (((2 : ℂ) ^ m) • x) = ((2 : ℂ) ^ m) • Φ x := by
  rw [pow_two_complex_smul_eq_nsmul m x, map_nsmul_of_add hAdd,
    pow_two_complex_smul_eq_nsmul m (Φ x)]

private lemma star_pow_two_complex (m : ℕ) : star ((2 : ℂ) ^ m) = (2 : ℂ) ^ m := by
  rw [star_pow, Complex.star_def, Complex.conj_ofNat]

private lemma pow_two_smul_jordanStarProd (m : ℕ) (a b : A) :
    jordanStarProd (((2 : ℂ) ^ m) • a) b = ((2 : ℂ) ^ m) • jordanStarProd a b := by
  rw [smul_jordanStarProd_complex, star_pow_two_complex, ← smul_add, jordanStarProd_apply]

omit [StarRing A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma two_smul_pow_two_complex (m : ℕ) (x : A) :
    ((2 : ℂ) ^ m) • ((2 : ℕ) • x) = ((2 : ℂ) ^ (m + 1)) • x := by
  rw [two_nsmul, ← two_smul ℂ x, smul_smul, mul_comm ((2 : ℂ) ^ m) (2 : ℂ), ← pow_succ']

private lemma jordanStarMonomial_ones (m : ℕ) :
    jordanStarMonomial (m + 1) (fun _ : Fin (m + 1) ↦ (1 : A)) = ((2 : ℂ) ^ m) • (1 : A) := by
  induction m with
  | zero =>
    change jordanStarMonomial 1 (fun _ : Fin 1 ↦ (1 : A)) = ((2 : ℂ) ^ 0) • (1 : A)
    rw [jordanStarMonomial_one]
    simp
  | succ r ihr =>
    rw [jordanStarMonomial_succ_succ]
    have hinit : Fin.init (fun _ : Fin (r + 2) ↦ (1 : A)) =
        fun _ : Fin (r + 1) ↦ (1 : A) := rfl
    rw [hinit, ihr, pow_two_smul_jordanStarProd, one_jordanStarProd, two_smul_pow_two_complex]

private lemma prefixMonomial_last (m : ℕ) (u : A) :
    jordanStarMonomial (m + 1) (Function.update (fun _ : Fin (m + 1) ↦ (1 : A)) (Fin.last m) u) =
      ((2 : ℂ) ^ m) • u := by
  induction m with
  | zero =>
    change u = ((2 : ℂ) ^ 0) • u
    simp
  | succ m _ =>
    rw [jordanStarMonomial_succ_succ, Function.update_self]
    have hinit : Fin.init (Function.update (fun _ : Fin (m + 2) ↦ (1 : A))
        (Fin.last (m + 1)) u) = fun _ : Fin (m + 1) ↦ (1 : A) := by
      ext j
      simp [Fin.init, Function.update, Fin.ne_of_lt (Fin.castSucc_lt_last j)]
    rw [hinit, jordanStarMonomial_ones, pow_two_smul_jordanStarProd, one_jordanStarProd,
      two_smul_pow_two_complex]

private lemma prefixMonomial_castSucc (m : ℕ) (j : Fin (m + 1)) (u : A) :
    jordanStarMonomial (m + 2)
        (Function.update (fun _ : Fin (m + 2) ↦ (1 : A)) (Fin.castSucc j) u) =
      ((2 : ℂ) ^ m) • jordanStarProd u 1 := by
  induction m with
  | zero =>
    fin_cases j
    change jordanStarProd u 1 = ((2 : ℂ) ^ 0) • jordanStarProd u 1
    simp
  | succ m ih =>
    rw [jordanStarMonomial_succ_succ]
    have hinit : Fin.init (Function.update (fun _ : Fin (m + 3) ↦ (1 : A)) (Fin.castSucc j) u) =
        Function.update (fun _ : Fin (m + 2) ↦ (1 : A)) j u := by
      ext r
      simp [Fin.init, Function.update]
    have hlast : Function.update (fun _ : Fin (m + 3) ↦ (1 : A))
        (Fin.castSucc j) u (Fin.last (m + 2)) = 1 := by
      simp [Function.update, Fin.ne_of_gt (Fin.castSucc_lt_last j)]
    rw [hinit, hlast]
    refine Fin.lastCases ?_ ?_ j
    · rw [prefixMonomial_last, pow_two_smul_jordanStarProd]
    · intro j'
      rw [ih j', pow_two_smul_jordanStarProd,
        jordanStarProd_selfAdjoint_one (star_jordanStarProd_one_self u),
        two_smul_pow_two_complex]

private lemma prefixSum_eq (k : ℕ) (u : A) :
    (∑ i : Fin (k + 1),
      jordanStarMonomial (k + 1) (Function.update (fun _ : Fin (k + 1) ↦ (1 : A)) i u)) =
    ((2 : ℂ) ^ k) • u + k • (((2 : ℂ) ^ (k - 1)) • jordanStarProd u 1) := by
  cases k with
  | zero =>
    rw [Fin.sum_univ_one]
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0, prefixMonomial_last]
    simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, prefixMonomial_last]
    have hcast : ∀ j : Fin (m + 1),
        jordanStarMonomial (m + 2)
          (Function.update (fun _ : Fin (m + 2) ↦ (1 : A)) (Fin.castSucc j) u) =
        ((2 : ℂ) ^ m) • jordanStarProd u 1 := fun j ↦ prefixMonomial_castSucc m j u
    simp_rw [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [add_comm]
    rfl

private lemma unitPrefixLeibnizSum_formula (k : ℕ) (Φ : A → A) (a b : A) :
    unitPrefixLeibnizSum (k + 3) Φ a b =
      jordanStarProd
        (jordanStarProd
          (((2 : ℂ) ^ k) • Φ 1 + k • (((2 : ℂ) ^ (k - 1)) • jordanStarProd (Φ 1) 1)) a) b := by
  change (∑ i : Fin (k + 1),
      jordanStarMonomial (k + 3)
        (Function.update (twoSidedUnitTuple (k + 3) a b)
          (Fin.castSucc (Fin.castSucc i)) (Φ 1))) = _
  have hterm : ∀ i : Fin (k + 1),
      jordanStarMonomial (k + 3)
        (Function.update (twoSidedUnitTuple (k + 3) a b)
          (Fin.castSucc (Fin.castSucc i)) (Φ 1)) =
      jordanStarProd
        (jordanStarProd
          (jordanStarMonomial (k + 1)
            (Function.update (fun _ : Fin (k + 1) ↦ (1 : A)) i (Φ 1))) a) b := by
    intro i
    have step1 : ∀ (m : ℕ) (f : Fin (m + 2) → A) (j : Fin (m + 1)) (v : A),
        jordanStarMonomial (m + 2) (Function.update f (Fin.castSucc j) v) =
          jordanStarProd
            (jordanStarMonomial (m + 1) (Function.update (Fin.init f) j v))
            (f (Fin.last (m + 1))) := by
      intro m f j v
      rw [jordanStarMonomial_succ_succ]
      have hi : Fin.init (Function.update f (Fin.castSucc j) v) =
          Function.update (Fin.init f) j v := by
        ext r; simp [Fin.init, Function.update]
      have hl : Function.update f (Fin.castSucc j) v (Fin.last (m + 1)) =
          f (Fin.last (m + 1)) := by
        simp [Function.update, Fin.ne_of_gt (Fin.castSucc_lt_last j)]
      rw [hi, hl]
    rw [step1, step1]
    have hinit : Fin.init (Fin.init (twoSidedUnitTuple (k + 3) a b)) =
        fun _ : Fin (k + 1) ↦ (1 : A) := by
      ext r
      change Fin.snoc (α := fun _ ↦ A)
        (Fin.snoc (α := fun _ ↦ A) (fun _ : Fin (k + 1) ↦ (1 : A)) a) b
        (Fin.castSucc (Fin.castSucc r)) = 1
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hpenult : Fin.init (twoSidedUnitTuple (k + 3) a b) (Fin.last (k + 1)) = a := by
      change Fin.snoc (α := fun _ ↦ A)
        (Fin.snoc (α := fun _ ↦ A) (fun _ : Fin (k + 1) ↦ (1 : A)) a) b
        (Fin.castSucc (Fin.last (k + 1))) = a
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    have hlast : twoSidedUnitTuple (k + 3) a b (Fin.last (k + 2)) = b := by
      change Fin.snoc (α := fun _ ↦ A)
        (Fin.snoc (α := fun _ ↦ A) (fun _ : Fin (k + 1) ↦ (1 : A)) a) b
        (Fin.last (k + 2)) = b
      rw [Fin.snoc_last]
    rw [hinit, hpenult, hlast]
  simp_rw [hterm]
  have hsum_left : ∀ (s : Finset (Fin (k + 1))) (f : Fin (k + 1) → A) (x : A),
      (∑ i ∈ s, jordanStarProd (f i) x) = jordanStarProd (∑ i ∈ s, f i) x := by
    classical
    intro s f x
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_jordanStarProd, ih]
  rw [hsum_left, hsum_left, prefixSum_eq]

/-- If $\Phi(1_A) \bullet a = 0$ for all $a \in A$, then the unit-prefix Leibniz sum vanishes
identically for all $n \in \mathbb{N}$ and $x, y \in A$. -/
theorem unitPrefixLeibnizSum_eq_zero_of_map_one_jordanStarProd (n : ℕ) {Φ : A → A}
    (h1 : ∀ a : A, jordanStarProd (Φ 1) a = 0) (x y : A) :
    unitPrefixLeibnizSum n Φ x y = 0 := by
  rcases n with _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rw [unitPrefixLeibnizSum_formula, h1 1, smul_zero, nsmul_zero, add_zero,
      pow_two_smul_jordanStarProd, h1 x, smul_zero, zero_jordanStarProd]

/-- **Claim 9** (`main.tex`): $\Phi(1_A) \bullet a = 0$ for all $a \in A$. -/
theorem claim9_map_one_jordanStarProd {n : ℕ} {Φ : A → A}
    (hΦ : IsTwoSidedUnitStarJordanNDerivation n Φ)
    (hAdd : ∀ x y : A, Φ (x + y) = Φ x + Φ y) :
    ∀ a : A, jordanStarProd (Φ 1) a = 0 := by
  have h11 : jordanStarProd (Φ 1) 1 = 0 := by
    rcases n with _ | _ | _ | k
    · have := hΦ.1; omega
    · have := hΦ.1; omega
    · have h := hΦ.2 1 1
      have h21 : xiJordanStar 2 1 (1 : A) 1 = (2 : ℕ) • (1 : A) := by
        rw [xiJordanStar_two, one_jordanStarProd]
      have h2r : xiJordanStar 2 1 (1 : A) (Φ 1) = (2 : ℕ) • Φ 1 := by
        rw [xiJordanStar_two, one_jordanStarProd]
      have hpref2 : unitPrefixLeibnizSum 2 Φ (1 : A) 1 = 0 := rfl
      rw [h21, map_nsmul_of_add hAdd, hpref2, zero_add,
        xiJordanStar_two, h2r] at h
      exact eq_zero_of_add_self_left h.symm
    · have h := hΦ.2 1 1
      have hLHS : Φ (xiJordanStar (k + 3) 1 (1 : A) 1) = ((2 : ℂ) ^ (k + 2)) • Φ 1 := by
        rw [xiJordanStar_one_eq_pow_smul (k + 3) hΦ.1, one_jordanStarProd,
          two_smul_pow_two_complex]
        have hexp : k + 3 - 2 + 1 = k + 2 := by omega
        rw [hexp, map_pow_two_nsmul_complex hAdd]
      have hR3 : xiJordanStar (k + 3) 1 (1 : A) (Φ 1) = ((2 : ℂ) ^ (k + 2)) • Φ 1 := by
        rw [xiJordanStar_one_eq_pow_smul (k + 3) hΦ.1, one_jordanStarProd,
          two_smul_pow_two_complex]
        have hexp : k + 3 - 2 + 1 = k + 2 := by omega
        rw [hexp]
      have hR2 : xiJordanStar (k + 3) 1 (Φ 1) 1 =
          ((2 : ℂ) ^ (k + 1)) • jordanStarProd (Φ 1) 1 := by
        rw [xiJordanStar_one_eq_pow_smul (k + 3) hΦ.1]
        rfl
      have hR1 : unitPrefixLeibnizSum (k + 3) Φ 1 1 =
          (((k : ℂ) + 1) * (2 : ℂ) ^ (k + 1)) • jordanStarProd (Φ 1) 1 := by
        rw [unitPrefixLeibnizSum_formula, add_jordanStarProd, add_jordanStarProd,
          pow_two_smul_jordanStarProd, pow_two_smul_jordanStarProd,
          jordanStarProd_selfAdjoint_one (star_jordanStarProd_one_self (Φ 1)),
          two_smul_pow_two_complex]
        have hkterm :
            jordanStarProd
              (jordanStarProd (k • (((2 : ℂ) ^ (k - 1)) • jordanStarProd (Φ 1) 1)) 1) 1 =
            ((k : ℂ) * (2 : ℂ) ^ (k + 1)) • jordanStarProd (Φ 1) 1 := by
          cases k with
          | zero => simp
          | succ m =>
            have hk_smul : (m + 1) • (((2 : ℂ) ^ (m + 1 - 1)) • jordanStarProd (Φ 1) 1) =
                ((2 : ℂ) ^ m) • ((m + 1) • jordanStarProd (Φ 1) 1) := by
              rw [← Nat.cast_smul_eq_nsmul ℂ (m + 1), smul_smul,
                mul_comm (↑(m + 1) : ℂ), ← smul_smul, Nat.cast_smul_eq_nsmul]
              rfl
            rw [hk_smul, pow_two_smul_jordanStarProd, pow_two_smul_jordanStarProd]
            have hns : jordanStarProd
                (jordanStarProd ((m + 1) • jordanStarProd (Φ 1) 1) 1) 1 =
                (m + 1) • ((4 : ℕ) • jordanStarProd (Φ 1) 1) := by
              have h4 : ∀ w : A, star w = w →
                  jordanStarProd (jordanStarProd ((m + 1) • w) 1) 1 =
                    (m + 1) • ((4 : ℕ) • w) := by
                intro w hw
                have hw' : star ((m + 1) • w) = (m + 1) • w := by
                  rw [star_nsmul, hw]
                rw [jordanStarProd_selfAdjoint_one hw',
                  jordanStarProd_selfAdjoint_one (by rw [star_nsmul, hw']),
                  ← mul_nsmul]
                exact nsmul_left_comm w (m + 1) 4
              exact h4 (jordanStarProd (Φ 1) 1) (star_jordanStarProd_one_self (Φ 1))
            rw [hns, ← Nat.cast_smul_eq_nsmul ℂ (m + 1), ← Nat.cast_smul_eq_nsmul ℂ 4,
              smul_smul, smul_smul]
            congr 1
            push_cast
            ring
        rw [hkterm, ← add_smul]
        congr 1
        ring
      rw [hLHS, hR1, hR2, hR3, ← add_smul] at h
      have hzero :
          ((((k : ℂ) + 1) * (2 : ℂ) ^ (k + 1) + (2 : ℂ) ^ (k + 1)) •
            jordanStarProd (Φ 1) 1) = 0 :=
        eq_zero_of_add_self_left h.symm
      have hcoeff : ((k : ℂ) + 1) * (2 : ℂ) ^ (k + 1) + (2 : ℂ) ^ (k + 1) ≠ 0 := by
        have hfac : ((k : ℂ) + 1) * (2 : ℂ) ^ (k + 1) + (2 : ℂ) ^ (k + 1) =
            ((k : ℂ) + 2) * (2 : ℂ) ^ (k + 1) := by ring
        rw [hfac]
        refine mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))
        exact_mod_cast Nat.succ_ne_zero (k + 1)
      have h' := congrArg
        (fun w : A ↦ ((((k : ℂ) + 1) * (2 : ℂ) ^ (k + 1) + (2 : ℂ) ^ (k + 1))⁻¹) • w) hzero
      simpa [smul_smul, hcoeff] using h'
  intro a
  rcases n with _ | _ | _ | k
  · have := hΦ.1; omega
  · have := hΦ.1; omega
  · have h := hΦ.2 1 a
    have h2l : xiJordanStar 2 1 (1 : A) a = (2 : ℕ) • a := by
      rw [xiJordanStar_two, one_jordanStarProd]
    have h2r : xiJordanStar 2 1 (1 : A) (Φ a) = (2 : ℕ) • Φ a := by
      rw [xiJordanStar_two, one_jordanStarProd]
    have hpref2 : unitPrefixLeibnizSum 2 Φ (1 : A) a = 0 := rfl
    rw [h2l, map_nsmul_of_add hAdd, hpref2, zero_add,
      xiJordanStar_two, h2r] at h
    exact eq_zero_of_add_self_left h.symm
  · have h := hΦ.2 1 a
    have hLHS : Φ (xiJordanStar (k + 3) 1 (1 : A) a) = ((2 : ℂ) ^ (k + 2)) • Φ a := by
      rw [xiJordanStar_one_eq_pow_smul (k + 3) hΦ.1, one_jordanStarProd,
        two_smul_pow_two_complex]
      have hexp : k + 3 - 2 + 1 = k + 2 := by omega
      rw [hexp, map_pow_two_nsmul_complex hAdd]
    have hR3 : xiJordanStar (k + 3) 1 (1 : A) (Φ a) = ((2 : ℂ) ^ (k + 2)) • Φ a := by
      rw [xiJordanStar_one_eq_pow_smul (k + 3) hΦ.1, one_jordanStarProd,
        two_smul_pow_two_complex]
      have hexp : k + 3 - 2 + 1 = k + 2 := by omega
      rw [hexp]
    have hR2 : xiJordanStar (k + 3) 1 (Φ 1) a =
        ((2 : ℂ) ^ (k + 1)) • jordanStarProd (Φ 1) a := by
      rw [xiJordanStar_one_eq_pow_smul (k + 3) hΦ.1]
      rfl
    have hR1 : unitPrefixLeibnizSum (k + 3) Φ 1 a = 0 := by
      rw [unitPrefixLeibnizSum_formula, h11, smul_zero, nsmul_zero, add_zero,
        pow_two_smul_jordanStarProd, h11, smul_zero, zero_jordanStarProd]
    rw [hLHS, hR1, zero_add, hR2, hR3] at h
    have hzero : ((2 : ℂ) ^ (k + 1)) • jordanStarProd (Φ 1) a = 0 :=
      eq_zero_of_add_self_left h.symm
    have hcoeff : ((2 : ℂ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h' := congrArg (fun w : A ↦ (((2 : ℂ) ^ (k + 1))⁻¹) • w) hzero
    simpa [smul_smul, hcoeff] using h'

end ComplexPrefix

end PrefixAndClaim9

section StarAndJordanClaims

open NonAssocRing

variable {A : Type*} [NonAssocRing A] [IsAlternative A] [StarRing A] [Module ℂ A]
  [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
  {e : A} (he : IsIdempotentElem e) (hstar : star e = e) (hann : HasIdempAnnihilatorProp A e)
  {n : ℕ} {Φ : A → A} (hΦ : IsTwoSidedUnitStarJordanNDerivation n Φ)
  (hAdd : ∀ x y : A, Φ (x + y) = Φ x + Φ y)

omit [StarRing A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
include he in
private lemma altIdemp_mul_altIdemp_mul {i j : Fin 2} (hij : i ≠ j) (x : A) :
    altIdemp e i * (altIdemp e j * x) = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change altIdemp e 0 * (altIdemp e 1 * x) = 0
    have hl := IsLeftAlternative.left_alt e x
    rw [he.eq] at hl
    rw [altIdemp_zero, altIdemp_one, sub_mul, one_mul, mul_sub, ← hl, sub_self]
  · change altIdemp e 1 * (altIdemp e 0 * x) = 0
    have hl := IsLeftAlternative.left_alt e x
    rw [he.eq] at hl
    rw [altIdemp_one, altIdemp_zero, sub_mul, one_mul, ← hl, sub_self]
  · exact absurd rfl hij

omit [IsAlternative A] in
include hstar hΦ hAdd in
private lemma selfAdjoint_commutator_idemp {a : A} (ha : star a = a) (i : Fin 2) :
    a * (Φ (altIdemp e i) - star (Φ (altIdemp e i))) =
      altIdemp e i * (Φ a - star (Φ a)) := by
  have hc9 := claim9_map_one_jordanStarProd hΦ hAdd
  have heq_in : xiJordanStar n 1 a (altIdemp e i) = xiJordanStar n 1 (altIdemp e i) a := by
    rw [xiJordanStar_one_eq_pow_smul n hΦ.1, xiJordanStar_one_eq_pow_smul n hΦ.1]
    congr 1
    simp only [jordanStarProd_apply, ha, star_altIdemp hstar i, add_comm]
  have hphi := congrArg Φ heq_in
  rw [hΦ.2, hΦ.2,
    unitPrefixLeibnizSum_eq_zero_of_map_one_jordanStarProd n hc9,
    unitPrefixLeibnizSum_eq_zero_of_map_one_jordanStarProd n hc9,
    zero_add, zero_add,
    xiJordanStar_one_eq_pow_smul n hΦ.1, xiJordanStar_one_eq_pow_smul n hΦ.1,
    xiJordanStar_one_eq_pow_smul n hΦ.1, xiJordanStar_one_eq_pow_smul n hΦ.1,
    ← smul_add, ← smul_add] at hphi
  have hcoeff : ((2 : ℂ) ^ (n - 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hj := congrArg (fun w : A ↦ (((2 : ℂ) ^ (n - 2))⁻¹) • w) hphi
  simp only [smul_smul, inv_mul_cancel₀ hcoeff, one_smul, jordanStarProd_apply, ha,
    star_altIdemp hstar i] at hj
  rw [mul_sub, mul_sub]
  calc
    a * Φ (altIdemp e i) - a * star (Φ (altIdemp e i))
      = (Φ a * altIdemp e i + altIdemp e i * star (Φ a) +
          (a * Φ (altIdemp e i) + Φ (altIdemp e i) * a)) -
        (Φ a * altIdemp e i + Φ (altIdemp e i) * a +
          altIdemp e i * star (Φ a) + a * star (Φ (altIdemp e i))) := by abel
    _ = (Φ (altIdemp e i) * a + a * star (Φ (altIdemp e i)) +
          (altIdemp e i * Φ a + Φ a * altIdemp e i)) -
        (Φ a * altIdemp e i + Φ (altIdemp e i) * a +
          altIdemp e i * star (Φ a) + a * star (Φ (altIdemp e i))) := by rw [hj]
    _ = altIdemp e i * Φ a - altIdemp e i * star (Φ a) := by abel

include he hstar hann hΦ hAdd in
/-- **Claim 10** (`main.tex`): $\Phi(e_i)^* = \Phi(e_i)$ for $i \in \{0, 1\}$. -/
theorem claim10_star_map_idemp :
    ∀ i : Fin 2, star (Φ (altIdemp e i)) = Φ (altIdemp e i) := by
  intro i
  set d := Φ (altIdemp e i) - star (Φ (altIdemp e i))
  have h_selfAdj : ∀ j : Fin 2, j ≠ i → ∀ a : A, star a = a → altIdemp e j * (a * d) = 0 := by
    intro j hji a ha
    rw [selfAdjoint_commutator_idemp hstar hΦ hAdd ha i, altIdemp_mul_altIdemp_mul he hji]
  have h_all : ∀ j : Fin 2, j ≠ i → ∀ b : A, altIdemp e j * (b * d) = 0 := by
    intro j hji b
    set b₁ : A := ((2 : ℂ)⁻¹) • (b + star b)
    set b₂ : A := ((2 * Complex.I)⁻¹) • (b - star b)
    have hb₁ : star b₁ = b₁ := by
      simp only [b₁, star_smul, star_add, star_star, add_comm]
      congr 1
      norm_num
    have hb₂ : star b₂ = b₂ := by
      simp only [b₂, star_smul, star_sub, star_star]
      have hconj : star ((2 * Complex.I)⁻¹) = -((2 * Complex.I)⁻¹) := by
        rw [star_inv₀, star_mul, Complex.star_def, Complex.conj_ofNat, Complex.conj_I]
        ring
      rw [hconj, neg_smul, ← smul_neg, neg_sub]
    have hb_decomp : b = b₁ + Complex.I • b₂ := by
      simp only [b₁, b₂, smul_smul]
      have hI : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
        have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI0]
      rw [hI, ← smul_add, add_add_sub_cancel, ← two_smul ℂ b, smul_smul]
      norm_num
    have hz1 : altIdemp e j * (b₁ * d) = 0 := h_selfAdj j hji b₁ hb₁
    have hz2 : altIdemp e j * ((Complex.I • b₂) * d) = 0 := by
      rw [smul_mul_assoc, mul_smul_comm, h_selfAdj j hji b₂ hb₂, smul_zero]
    calc
      altIdemp e j * (b * d) = altIdemp e j * ((b₁ + Complex.I • b₂) * d) := by rw [← hb_decomp]
      _ = altIdemp e j * (b₁ * d) + altIdemp e j * ((Complex.I • b₂) * d) := by
        rw [add_mul, mul_add]
      _ = 0 := by rw [hz1, hz2, add_zero]
  have h_right : ∀ j : Fin 2, j ≠ i → ∀ b : A,
      ((star (Φ (altIdemp e i)) - Φ (altIdemp e i)) * b) * altIdemp e j = 0 := by
    intro j hji b
    have h0 := congrArg star (h_all j hji (star b))
    simp only [star_zero, star_mul, star_star, star_altIdemp hstar j] at h0
    have hd : star d = star (Φ (altIdemp e i)) - Φ (altIdemp e i) := by
      simp [d, star_sub]
    rwa [hd] at h0
  have hd_zero : star (Φ (altIdemp e i)) - Φ (altIdemp e i) = 0 := by
    fin_cases i
    · exact hann.2 _ (fun b ↦ by
        simpa [altIdemp_one] using h_right 1 (by decide) b)
    · exact hann.1 _ (fun b ↦ by
        simpa [altIdemp_zero] using h_right 0 (by decide) b)
  exact sub_eq_zero.mp hd_zero

include he hstar hann hΦ hAdd in
/-- **Claim 11** (`main.tex`):
$\Phi(e_i) = e_0 \Phi(e_i) e_1 + e_1 \Phi(e_i) e_0$ for $i \in \{0, 1\}$ and $\Phi(1_A) = 0$. -/
theorem claim11_map_idemp_and_one :
    (∀ i : Fin 2,
      Φ (altIdemp e i) =
        altIdemp e 0 * Φ (altIdemp e i) * altIdemp e 1 +
          altIdemp e 1 * Φ (altIdemp e i) * altIdemp e 0) ∧
      Φ 1 = 0 := by
  have hc9 := claim9_map_one_jordanStarProd hΦ hAdd
  have hc10 := claim10_star_map_idemp he hstar hann hΦ hAdd
  have hcoeff : ((2 : ℂ) ^ (n - 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h_peirce : ∀ i : Fin 2,
      Φ (altIdemp e i) =
        altIdemp e 0 * Φ (altIdemp e i) * altIdemp e 1 +
          altIdemp e 1 * Φ (altIdemp e i) * altIdemp e 0 := by
    intro i
    have h := hΦ.2 (altIdemp e i) (altIdemp e i)
    rw [unitPrefixLeibnizSum_eq_zero_of_map_one_jordanStarProd n hc9, zero_add,
      xiJordanStar_one_eq_pow_smul n hΦ.1, xiJordanStar_one_eq_pow_smul n hΦ.1,
      xiJordanStar_one_eq_pow_smul n hΦ.1, ← smul_add] at h
    have h1 := congrArg (fun w : A ↦ (((2 : ℂ) ^ (n - 2))⁻¹) • w) h
    simp only [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at h1
    have hpow2 : ∀ u : A,
        (((2 : ℂ) ^ (n - 2))⁻¹) • Φ (((2 : ℂ) ^ (n - 2)) • u) = Φ u := by
      intro u
      rw [map_pow_two_nsmul_complex hAdd, smul_smul, inv_mul_cancel₀ hcoeff, one_smul]
    have hlhs :
        (((2 : ℂ) ^ (n - 2))⁻¹) • Φ (((2 : ℂ) ^ (n - 2)) •
            jordanStarProd (altIdemp e i) (altIdemp e i)) =
          (2 : ℕ) • Φ (altIdemp e i) := by
      rw [hpow2]
      have hid : jordanStarProd (altIdemp e i) (altIdemp e i) = (2 : ℕ) • altIdemp e i := by
        simp only [jordanStarProd_apply, altIdemp_mul_self he i, star_altIdemp hstar i, two_nsmul]
      rw [hid, map_nsmul_of_add hAdd]
    have hrhs : jordanStarProd (Φ (altIdemp e i)) (altIdemp e i) +
        jordanStarProd (altIdemp e i) (Φ (altIdemp e i)) =
        (2 : ℕ) • (Φ (altIdemp e i) * altIdemp e i + altIdemp e i * Φ (altIdemp e i)) := by
      simp only [jordanStarProd_apply, hc10 i, star_altIdemp hstar i, two_nsmul]
      abel
    rw [hlhs, hrhs] at h1
    have hsplit : Φ (altIdemp e i) =
        Φ (altIdemp e i) * altIdemp e i + altIdemp e i * Φ (altIdemp e i) := by
      apply sub_eq_zero.mp
      apply two_mul_eq_zero_imp
      rw [two_mul]
      have hdiff : (Φ (altIdemp e i) -
          (Φ (altIdemp e i) * altIdemp e i + altIdemp e i * Φ (altIdemp e i))) +
          (Φ (altIdemp e i) -
          (Φ (altIdemp e i) * altIdemp e i + altIdemp e i * Φ (altIdemp e i))) =
          ((2 : ℕ) • Φ (altIdemp e i)) -
          ((2 : ℕ) • (Φ (altIdemp e i) * altIdemp e i + altIdemp e i * Φ (altIdemp e i))) := by
        simp only [two_nsmul]
        abel
      rw [hdiff, h1, sub_self]
    have hdiag_same : altPeirceProj e i i (Φ (altIdemp e i)) = 0 := by
      have hmul := congrArg (fun w : A ↦ altIdemp e i * (w * altIdemp e i)) hsplit
      rw [← altIdemp_mul_mul_eq_mul_mul e i i, ← altPeirceProj_apply] at hmul
      simp only [add_mul, mul_add] at hmul
      have hterm1 : altIdemp e i * ((Φ (altIdemp e i) * altIdemp e i) * altIdemp e i) =
          altPeirceProj e i i (Φ (altIdemp e i)) := by
        rw [IsRightAlternative.right_alt, altIdemp_mul_self he i,
          ← altIdemp_mul_mul_eq_mul_mul e i i, altPeirceProj_apply]
      have hterm2 : altIdemp e i * ((altIdemp e i * Φ (altIdemp e i)) * altIdemp e i) =
          altPeirceProj e i i (Φ (altIdemp e i)) := by
        rw [altIdemp_mul_mul_eq_mul_mul e i i, ← IsLeftAlternative.left_alt,
          altIdemp_mul_self he i, ← altIdemp_mul_mul_eq_mul_mul e i i, altPeirceProj_apply]
      rw [hterm1, hterm2] at hmul
      exact eq_zero_of_add_eq_self hmul
    have hdiag_opp : ∀ k : Fin 2, k ≠ i → altPeirceProj e k k (Φ (altIdemp e i)) = 0 := by
      intro k hki
      have hmul := congrArg (fun w : A ↦ altIdemp e k * (w * altIdemp e k)) hsplit
      rw [← altIdemp_mul_mul_eq_mul_mul e k k, ← altPeirceProj_apply] at hmul
      simp only [add_mul, mul_add] at hmul
      have hterm1 : altIdemp e k * ((Φ (altIdemp e i) * altIdemp e i) * altIdemp e k) = 0 := by
        have hm1 : altPeirceProj e k i (Φ (altIdemp e i)) ∈ altPeirceAddSubgroup e k i :=
          altPeirceProj_mem_altPeirceAddSubgroup he k i (Φ (altIdemp e i))
        have hz := mul_altIdemp_eq_zero_of_ne hki hm1
        rw [altPeirceProj_apply, altIdemp_mul_mul_eq_mul_mul e k i,
          altIdemp_mul_mul_eq_mul_mul e k k] at hz
        exact hz
      have hterm2 : altIdemp e k * ((altIdemp e i * Φ (altIdemp e i)) * altIdemp e k) = 0 := by
        have hzero : altIdemp e k * (altIdemp e i * Φ (altIdemp e i)) = 0 :=
          altIdemp_mul_altIdemp_mul he hki (Φ (altIdemp e i))
        rw [← altIdemp_mul_mul_eq_mul_mul e k k, hzero, zero_mul]
      rw [hterm1, hterm2, add_zero] at hmul
      exact hmul
    have hsum := eq_sum_altPeirceProj e (Φ (altIdemp e i))
    fin_cases i
    · have h00 : altPeirceProj e 0 0 (Φ (altIdemp e 0)) = 0 := hdiag_same
      have h11 : altPeirceProj e 1 1 (Φ (altIdemp e 0)) = 0 := hdiag_opp 1 (by decide)
      change Φ (altIdemp e 0) =
        altPeirceProj e 0 0 (Φ (altIdemp e 0)) + altPeirceProj e 0 1 (Φ (altIdemp e 0)) +
          altPeirceProj e 1 0 (Φ (altIdemp e 0)) + altPeirceProj e 1 1 (Φ (altIdemp e 0)) at hsum
      rw [h00, h11, zero_add, add_zero] at hsum
      simpa [altPeirceProj_apply] using hsum
    · have h00 : altPeirceProj e 0 0 (Φ (altIdemp e 1)) = 0 := hdiag_opp 0 (by decide)
      have h11 : altPeirceProj e 1 1 (Φ (altIdemp e 1)) = 0 := hdiag_same
      change Φ (altIdemp e 1) =
        altPeirceProj e 0 0 (Φ (altIdemp e 1)) + altPeirceProj e 0 1 (Φ (altIdemp e 1)) +
          altPeirceProj e 1 0 (Φ (altIdemp e 1)) + altPeirceProj e 1 1 (Φ (altIdemp e 1)) at hsum
      rw [h00, h11, zero_add, add_zero] at hsum
      simpa [altPeirceProj_apply] using hsum
  refine ⟨h_peirce, ?_⟩
  have horth := hΦ.2 (altIdemp e 0) (altIdemp e 1)
  have hj01 : jordanStarProd (altIdemp e 0) (altIdemp e 1) = 0 := by
    simp only [jordanStarProd_apply, star_altIdemp hstar 0,
      altIdemp_mul_of_ne he (by decide : (0 : Fin 2) ≠ 1),
      altIdemp_mul_of_ne he (by decide : (1 : Fin 2) ≠ 0), add_zero]
  have hphi0 : Φ 0 = 0 := by
    have h0 := hAdd 0 0
    simp only [add_zero] at h0
    exact eq_zero_of_add_eq_self h0
  rw [unitPrefixLeibnizSum_eq_zero_of_map_one_jordanStarProd n hc9, zero_add,
    xiJordanStar_one_eq_pow_smul n hΦ.1, xiJordanStar_one_eq_pow_smul n hΦ.1,
    xiJordanStar_one_eq_pow_smul n hΦ.1, hj01, smul_zero, hphi0, ← smul_add] at horth
  have hsum_j := congrArg (fun w : A ↦ (((2 : ℂ) ^ (n - 2))⁻¹) • w) horth
  simp only [smul_zero, smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hsum_j
  have hj_first : jordanStarProd (Φ (altIdemp e 0)) (altIdemp e 1) = Φ (altIdemp e 0) := by
    rw [jordanStarProd_apply, hc10 0]
    conv_lhs => rw [h_peirce 0]
    simp only [add_mul, mul_add]
    have p01 := mem_altPeirceAddSubgroup_iff.mp
      (altPeirceProj_mem_altPeirceAddSubgroup he 0 1 (Φ (altIdemp e 0)))
    have p10 := mem_altPeirceAddSubgroup_iff.mp
      (altPeirceProj_mem_altPeirceAddSubgroup he 1 0 (Φ (altIdemp e 0)))
    have m1 : (altIdemp e 0 * Φ (altIdemp e 0) * altIdemp e 1) * altIdemp e 1 =
        altIdemp e 0 * Φ (altIdemp e 0) * altIdemp e 1 := by
      simpa [altPeirceProj_apply] using p01.2
    have m2 : (altIdemp e 1 * Φ (altIdemp e 0) * altIdemp e 0) * altIdemp e 1 = 0 := by
      have hm := mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0)
        (altPeirceProj_mem_altPeirceAddSubgroup he 1 0 (Φ (altIdemp e 0)))
      simpa [altPeirceProj_apply] using hm
    have m3 : altIdemp e 1 * (altIdemp e 0 * Φ (altIdemp e 0) * altIdemp e 1) = 0 := by
      have hm := altIdemp_mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0)
        (altPeirceProj_mem_altPeirceAddSubgroup he 0 1 (Φ (altIdemp e 0)))
      simpa [altPeirceProj_apply] using hm
    have m4 : altIdemp e 1 * (altIdemp e 1 * Φ (altIdemp e 0) * altIdemp e 0) =
        altIdemp e 1 * Φ (altIdemp e 0) * altIdemp e 0 := by
      simpa [altPeirceProj_apply] using p10.1
    rw [m1, m2, m3, m4, add_zero, zero_add, ← h_peirce 0]
  have hj_second : jordanStarProd (altIdemp e 0) (Φ (altIdemp e 1)) = Φ (altIdemp e 1) := by
    rw [jordanStarProd_apply, star_altIdemp hstar 0]
    conv_lhs => rw [h_peirce 1]
    simp only [mul_add, add_mul]
    have p01 := mem_altPeirceAddSubgroup_iff.mp
      (altPeirceProj_mem_altPeirceAddSubgroup he 0 1 (Φ (altIdemp e 1)))
    have p10 := mem_altPeirceAddSubgroup_iff.mp
      (altPeirceProj_mem_altPeirceAddSubgroup he 1 0 (Φ (altIdemp e 1)))
    have m1 : altIdemp e 0 * (altIdemp e 0 * Φ (altIdemp e 1) * altIdemp e 1) =
        altIdemp e 0 * Φ (altIdemp e 1) * altIdemp e 1 := by
      simpa [altPeirceProj_apply] using p01.1
    have m2 : altIdemp e 0 * (altIdemp e 1 * Φ (altIdemp e 1) * altIdemp e 0) = 0 := by
      have hm := altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1)
        (altPeirceProj_mem_altPeirceAddSubgroup he 1 0 (Φ (altIdemp e 1)))
      simpa [altPeirceProj_apply] using hm
    have m3 : (altIdemp e 0 * Φ (altIdemp e 1) * altIdemp e 1) * altIdemp e 0 = 0 := by
      have hm := mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1)
        (altPeirceProj_mem_altPeirceAddSubgroup he 0 1 (Φ (altIdemp e 1)))
      simpa [altPeirceProj_apply] using hm
    have m4 : (altIdemp e 1 * Φ (altIdemp e 1) * altIdemp e 0) * altIdemp e 0 =
        altIdemp e 1 * Φ (altIdemp e 1) * altIdemp e 0 := by
      simpa [altPeirceProj_apply] using p10.2
    rw [m1, m2, m3, m4, add_zero, zero_add, ← h_peirce 1]
  rw [hj_first, hj_second] at hsum_j
  rw [← altIdemp_zero_add_one e, hAdd, hsum_j.symm]

include he hstar hann hΦ hAdd in
/-- **Claim 12** (`main.tex`): $\Phi$ is a nonlinear $*$-Jordan derivation,
$\Phi(a \bullet b) = \Phi(a) \bullet b + a \bullet \Phi(b)$ for all $a, b \in A$. -/
theorem claim12_jordanStarProd : IsNonlinearStarJordanDerivation Φ := by
  intro a b
  have h1 := (claim11_map_idemp_and_one he hstar hann hΦ hAdd).2
  have h := hΦ.2 a b
  have hpref : unitPrefixLeibnizSum n Φ a b = 0 := by
    apply unitPrefixLeibnizSum_eq_zero_of_map_one_jordanStarProd
    intro x
    rw [h1, zero_jordanStarProd]
  rw [hpref, zero_add,
    xiJordanStar_one_eq_pow_smul n hΦ.1, xiJordanStar_one_eq_pow_smul n hΦ.1,
    xiJordanStar_one_eq_pow_smul n hΦ.1, ← smul_add, map_pow_two_nsmul_complex hAdd] at h
  have hcoeff : ((2 : ℂ) ^ (n - 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h' := congrArg (fun w : A ↦ (((2 : ℂ) ^ (n - 2))⁻¹) • w) h
  simpa [smul_smul, hcoeff] using h'

include he hstar hann hΦ hAdd in
/-- **Claim 13** (`main.tex`): $\Phi(a^*) = \Phi(a)^*$ for all $a \in A$. -/
theorem claim13_map_star : ∀ a : A, Φ (star a) = star (Φ a) := by
  intro a
  have hc12 := claim12_jordanStarProd he hstar hann hΦ hAdd a 1
  have h1 := (claim11_map_idemp_and_one he hstar hann hΦ hAdd).2
  rw [jordanStarProd_one, hAdd, jordanStarProd_one, h1, jordanStarProd_zero, add_zero] at hc12
  exact add_left_cancel hc12

end StarAndJordanClaims

end

end Papers.arxiv_2105_00955
