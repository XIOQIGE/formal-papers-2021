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

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Algebra.NonAssociative.AlternativePeirce

/-!
# Basic Definitions and Peirce Evaluation Lemmas for `arXiv:2105.00955`

This module defines the Jordan $*$-product $a \bullet b = a b + b a^*$, the left-nested
$n$-ary Jordan $*$-product, the reduced monomial $\xi_a(x, y)$, and the derivation and ring
predicates from Section 1 and Section 2 of Andrade–Moraes–Ferreira–Ferreira (`arXiv:2105.00955`),
together with Peirce-decomposition algebraic identities used throughout the proof of the main
theorem.
-/

namespace Papers.arxiv_2105_00955

public section

/-! ### 1. Jordan $*$-product, $n$-ary monomials, and $\xi_a(x, y)$ -/

/-- The Jordan $*$-product $a \bullet b = a b + b a^*$ on a non-associative $*$-ring. -/
@[expose]
def jordanStarProd {A : Type*} [NonUnitalNonAssocRing A] [Star A] (a b : A) : A :=
  a * b + b * star a

/-- Defining formula for `jordanStarProd`. -/
@[simp]
theorem jordanStarProd_apply {A : Type*} [NonUnitalNonAssocRing A] [Star A] (a b : A) :
    jordanStarProd a b = a * b + b * star a := rfl

section JordanStarAlgebra

variable {A : Type*} [NonAssocRing A] [StarRing A]

theorem zero_jordanStarProd (b : A) : jordanStarProd 0 b = 0 := by
  simp [jordanStarProd]

theorem jordanStarProd_zero (a : A) : jordanStarProd a 0 = 0 := by
  simp [jordanStarProd]

theorem add_jordanStarProd (a₁ a₂ b : A) :
    jordanStarProd (a₁ + a₂) b = jordanStarProd a₁ b + jordanStarProd a₂ b := by
  simp only [jordanStarProd, add_mul, mul_add, star_add]
  abel

theorem jordanStarProd_add (a b₁ b₂ : A) :
    jordanStarProd a (b₁ + b₂) = jordanStarProd a b₁ + jordanStarProd a b₂ := by
  simp only [jordanStarProd, mul_add, add_mul]
  abel

theorem sub_jordanStarProd (a₁ a₂ b : A) :
    jordanStarProd (a₁ - a₂) b = jordanStarProd a₁ b - jordanStarProd a₂ b := by
  simp only [jordanStarProd, sub_mul, mul_sub, star_sub]
  abel

theorem jordanStarProd_sub (a b₁ b₂ : A) :
    jordanStarProd a (b₁ - b₂) = jordanStarProd a b₁ - jordanStarProd a b₂ := by
  simp only [jordanStarProd, mul_sub, sub_mul]
  abel

theorem neg_jordanStarProd (a b : A) :
    jordanStarProd (-a) b = -jordanStarProd a b := by
  simp only [jordanStarProd, neg_mul, mul_neg, star_neg]
  abel

theorem jordanStarProd_neg (a b : A) :
    jordanStarProd a (-b) = -jordanStarProd a b := by
  simp only [jordanStarProd, mul_neg, neg_mul]
  abel

theorem jordanStarProd_one (a : A) : jordanStarProd a 1 = a + star a := by
  simp [jordanStarProd]

theorem one_jordanStarProd (b : A) : jordanStarProd 1 b = 2 • b := by
  simp only [jordanStarProd, one_mul, star_one, mul_one, two_nsmul]

theorem smul_jordanStarProd_complex [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
    [StarModule ℂ A] (c : ℂ) (a b : A) :
    jordanStarProd (c • a) b = c • (a * b) + star c • (b * star a) := by
  simp only [jordanStarProd, smul_mul_assoc, mul_smul_comm, star_smul]

theorem smul_jordanStarProd_real [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
    [StarModule ℂ A] (r : ℝ) (a b : A) :
    jordanStarProd ((r : ℂ) • a) b = (r : ℂ) • jordanStarProd a b := by
  rw [smul_jordanStarProd_complex, Complex.star_def, Complex.conj_ofReal, ← smul_add,
    jordanStarProd]

theorem jordanStarProd_smul_complex [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
    (c : ℂ) (a b : A) :
    jordanStarProd a (c • b) = c • jordanStarProd a b := by
  simp only [jordanStarProd, mul_smul_comm, smul_mul_assoc, smul_add]

/-- Left-nested $k$-fold Jordan $*$-product $a \bullet a \bullet \cdots \bullet a$. -/
@[expose]
def jordanStarLeftIter : ℕ → A → A
  | 0, _ => 1
  | 1, a => a
  | k + 2, a => jordanStarProd (jordanStarLeftIter (k + 1) a) a

@[simp]
theorem jordanStarLeftIter_zero (a : A) : jordanStarLeftIter 0 a = 1 := rfl

@[simp]
theorem jordanStarLeftIter_one (a : A) : jordanStarLeftIter 1 a = a := rfl

@[simp]
theorem jordanStarLeftIter_succ_succ (k : ℕ) (a : A) :
    jordanStarLeftIter (k + 2) a = jordanStarProd (jordanStarLeftIter (k + 1) a) a := rfl

theorem jordanStarLeftIter_one_elem [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
    [StarModule ℂ A] (k : ℕ) :
    jordanStarLeftIter (k + 1) (1 : A) = ((2 : ℂ) ^ k) • (1 : A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [jordanStarLeftIter_succ_succ, ih, smul_jordanStarProd_complex]
    have h2 : star ((2 : ℂ) ^ k) = (2 : ℂ) ^ k := by
      rw [star_pow, Complex.star_def, Complex.conj_ofNat]
    rw [h2, mul_one, star_one, mul_one, ← add_smul, ← two_mul, pow_succ', mul_comm]

/-- Left-nested $n$-ary Jordan $*$-product $x_0 \bullet x_1 \bullet \cdots \bullet x_{n-1}$. -/
@[expose]
def jordanStarMonomial : (n : ℕ) → (Fin n → A) → A
  | 0, _ => 1
  | 1, x => x 0
  | n + 2, x =>
    jordanStarProd (jordanStarMonomial (n + 1) (Fin.init x)) (x (Fin.last (n + 1)))

@[simp]
theorem jordanStarMonomial_zero (x : Fin 0 → A) : jordanStarMonomial 0 x = 1 := rfl

@[simp]
theorem jordanStarMonomial_one (x : Fin 1 → A) : jordanStarMonomial 1 x = x 0 := rfl

@[simp]
theorem jordanStarMonomial_succ_succ (n : ℕ) (x : Fin (n + 2) → A) :
    jordanStarMonomial (n + 2) x =
      jordanStarProd (jordanStarMonomial (n + 1) (Fin.init x)) (x (Fin.last (n + 1))) := rfl

/-- Reduced monomial $\xi_a(x, y) = m(a, \ldots, a, x, y)$ with $n - 2$ copies of $a$
($n \ge 2$). -/
@[expose]
def xiJordanStar : ℕ → A → A → A → A
  | 0, _, x, y => jordanStarProd x y
  | 1, _, x, y => jordanStarProd x y
  | 2, _, x, y => jordanStarProd x y
  | k + 3, a, x, y => jordanStarProd (jordanStarProd (jordanStarLeftIter (k + 1) a) x) y

@[simp]
theorem xiJordanStar_two (a x y : A) : xiJordanStar 2 a x y = jordanStarProd x y := rfl

@[simp]
theorem xiJordanStar_succ_succ_succ (k : ℕ) (a x y : A) :
    xiJordanStar (k + 3) a x y =
      jordanStarProd (jordanStarProd (jordanStarLeftIter (k + 1) a) x) y := rfl

/-- Universal identity $\xi_{1_A}(x, y) = 2^{n-2} (x \bullet y)$ for all $n \ge 2$ in a complex
unital $*$-algebra. -/
theorem xiJordanStar_one_eq_pow_smul [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
    [StarModule ℂ A] (n : ℕ) (hn : 2 ≤ n) (x y : A) :
    xiJordanStar n 1 x y = ((2 : ℂ) ^ (n - 2)) • jordanStarProd x y := by
  rcases n with _ | _ | _ | k
  · omega
  · omega
  · simp
  · rw [xiJordanStar_succ_succ_succ, jordanStarLeftIter_one_elem, smul_jordanStarProd_complex]
    have h2 : star ((2 : ℂ) ^ k) = (2 : ℂ) ^ k := by
      rw [star_pow, Complex.star_def, Complex.conj_ofNat]
    have h2' : star ((2 : ℂ) ^ k * 2) = (2 : ℂ) ^ k * 2 := by
      rw [star_mul, h2, Complex.star_def, Complex.conj_ofNat, mul_comm]
    rw [h2, one_mul, star_one, mul_one, ← smul_add, ← two_smul ℂ x, smul_smul,
      smul_jordanStarProd_complex, h2', ← smul_add]
    rfl

theorem xiJordanStar_add_left (n : ℕ) (a x₁ x₂ y : A) :
    xiJordanStar n a (x₁ + x₂) y = xiJordanStar n a x₁ y + xiJordanStar n a x₂ y := by
  rcases n with _ | _ | _ | k
  · exact add_jordanStarProd x₁ x₂ y
  · exact add_jordanStarProd x₁ x₂ y
  · exact add_jordanStarProd x₁ x₂ y
  · dsimp only [xiJordanStar]
    rw [jordanStarProd_add, add_jordanStarProd]

theorem xiJordanStar_add_right (n : ℕ) (a x y₁ y₂ : A) :
    xiJordanStar n a x (y₁ + y₂) = xiJordanStar n a x y₁ + xiJordanStar n a x y₂ := by
  rcases n with _ | _ | _ | k
  · exact jordanStarProd_add x y₁ y₂
  · exact jordanStarProd_add x y₁ y₂
  · exact jordanStarProd_add x y₁ y₂
  · dsimp only [xiJordanStar]
    rw [jordanStarProd_add]

theorem xiJordanStar_sub_left (n : ℕ) (a x₁ x₂ y : A) :
    xiJordanStar n a (x₁ - x₂) y = xiJordanStar n a x₁ y - xiJordanStar n a x₂ y := by
  rcases n with _ | _ | _ | k
  · exact sub_jordanStarProd x₁ x₂ y
  · exact sub_jordanStarProd x₁ x₂ y
  · exact sub_jordanStarProd x₁ x₂ y
  · dsimp only [xiJordanStar]
    rw [jordanStarProd_sub, sub_jordanStarProd]

theorem xiJordanStar_sub_right (n : ℕ) (a x y₁ y₂ : A) :
    xiJordanStar n a x (y₁ - y₂) = xiJordanStar n a x y₁ - xiJordanStar n a x y₂ := by
  rcases n with _ | _ | _ | k
  · exact jordanStarProd_sub x y₁ y₂
  · exact jordanStarProd_sub x y₁ y₂
  · exact jordanStarProd_sub x y₁ y₂
  · dsimp only [xiJordanStar]
    rw [jordanStarProd_sub]

theorem xiJordanStar_zero_left (n : ℕ) (a y : A) :
    xiJordanStar n a 0 y = 0 := by
  rcases n with _ | _ | _ | k
  · exact zero_jordanStarProd y
  · exact zero_jordanStarProd y
  · exact zero_jordanStarProd y
  · dsimp only [xiJordanStar]
    rw [jordanStarProd_zero, zero_jordanStarProd]

theorem xiJordanStar_zero_right (n : ℕ) (a x : A) :
    xiJordanStar n a x 0 = 0 := by
  rcases n with _ | _ | _ | k
  · exact jordanStarProd_zero x
  · exact jordanStarProd_zero x
  · exact jordanStarProd_zero x
  · dsimp only [xiJordanStar]
    rw [jordanStarProd_zero]

end JordanStarAlgebra

/-! ### 2. Paper definitions: prime rings, derivations, and $*$-Jordan-type derivations -/

/-- A non-associative ring $A$ is prime if $a A b = 0$ implies $a = 0$ or $b = 0$. -/
@[expose]
def IsPrimeNonAssocRing (A : Type*) [NonUnitalNonAssocRing A] : Prop :=
  ∀ a b : A, (∀ x : A, (a * x) * b = 0) → a = 0 ∨ b = 0

/-- Standing annihilator hypotheses $(\spadesuit)$ and $(\clubsuit)$ of Theorem 2.1:
$x A \cdot e = 0 \implies x = 0$ and $x A \cdot (1_A - e) = 0 \implies x = 0$. -/
@[expose]
def HasIdempAnnihilatorProp (A : Type*) [NonAssocRing A] (e : A) : Prop :=
  (∀ x : A, (∀ a : A, (x * a) * e = 0) → x = 0) ∧
    (∀ x : A, (∀ a : A, (x * a) * (1 - e) = 0) → x = 0)

/-- Every prime unital ring with a nontrivial idempotent $e$ satisfies $(\spadesuit)$ and
$(\clubsuit)$ (`main.tex`, Corollary 2). -/
theorem HasIdempAnnihilatorProp.of_isPrime {A : Type*} [NonAssocRing A]
    (hprime : IsPrimeNonAssocRing A) {e : A} (he0 : e ≠ 0) (he1 : e ≠ 1) :
    HasIdempAnnihilatorProp A e := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hprime x e hx).resolve_right he0
  · refine (hprime x (1 - e) hx).resolve_right ?_
    intro h0
    exact he1 (sub_eq_zero.mp h0).symm

/-- An additive derivation $\Phi : A \to A$. -/
@[expose]
def IsAdditiveDerivation {A : Type*} [NonUnitalNonAssocRing A] (Φ : A → A) : Prop :=
  (∀ a b : A, Φ (a + b) = Φ a + Φ b) ∧
    (∀ a b : A, Φ (a * b) = Φ a * b + a * Φ b)

/-- An additive $*$-derivation $\Phi : A \to A$. -/
@[expose]
def IsAdditiveStarDerivation {A : Type*} [NonUnitalNonAssocRing A] [Star A] (Φ : A → A) : Prop :=
  IsAdditiveDerivation Φ ∧ (∀ a : A, Φ (star a) = star (Φ a))

/-- An additive $*$-inner derivation $\Xi_{y,z} = [L_y, L_z] + [L_y, R_z] + [R_y, R_z]$
commuting with `star` (`main.tex`, Section 1). -/
@[expose]
def IsAdditiveStarInnerDeriv {A : Type*} [NonUnitalNonAssocRing A] [Star A] (Ξ : A → A) : Prop :=
  ∃ y z : A, (∀ a : A, Ξ a = NonAssocRing.altInnerDeriv y z a) ∧
    (∀ a : A, Ξ (star a) = star (Ξ a))

/-- A nonlinear $*$-Jordan derivation
$\Phi(a \bullet b) = \Phi(a) \bullet b + a \bullet \Phi(b)$. -/
@[expose]
def IsNonlinearStarJordanDerivation {A : Type*} [NonUnitalNonAssocRing A] [Star A]
    (Φ : A → A) : Prop :=
  ∀ a b : A, Φ (jordanStarProd a b) = jordanStarProd (Φ a) b + jordanStarProd a (Φ b)

/-- A nonlinear $*$-Jordan triple derivation
$\Phi((a \bullet b) \bullet c) = (\Phi(a) \bullet b) \bullet c + (a \bullet \Phi(b)) \bullet c
+ (a \bullet b) \bullet \Phi(c)$. -/
@[expose]
def IsNonlinearStarJordanTripleDerivation {A : Type*} [NonUnitalNonAssocRing A] [Star A]
    (Φ : A → A) : Prop :=
  ∀ a b c : A,
    Φ (jordanStarProd (jordanStarProd a b) c) =
      jordanStarProd (jordanStarProd (Φ a) b) c +
        jordanStarProd (jordanStarProd a (Φ b)) c +
        jordanStarProd (jordanStarProd a b) (Φ c)

/-- A nonlinear $*$-Jordan $n$-derivation (`main.tex`, equation `(1)`). -/
@[expose]
def IsNonlinearStarJordanNDerivation {A : Type*} [NonAssocRing A] [StarRing A]
    (n : ℕ) (Φ : A → A) : Prop :=
  ∀ x : Fin n → A,
    Φ (jordanStarMonomial n x) =
      ∑ k : Fin n, jordanStarMonomial n (Function.update x k (Φ (x k)))

/-- A nonlinear $*$-Jordan-type derivation (`IsNonlinearStarJordanNDerivation n Φ` for some
$n \ge 2$). -/
@[expose]
def IsNonlinearStarJordanTypeDerivation {A : Type*} [NonAssocRing A] [StarRing A]
    (Φ : A → A) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ IsNonlinearStarJordanNDerivation n Φ

/-- A two-argument input tuple $(1_A, \ldots, 1_A, x, y)$ of length $n \ge 2$. -/
@[expose]
def twoSidedUnitTuple {A : Type*} [One A] : (n : ℕ) → A → A → (Fin n → A)
  | 0, _, _ => fun i ↦ Fin.elim0 i
  | 1, x, _ => fun _ ↦ x
  | 2, x, y => ![x, y]
  | k + 3, x, y => Fin.snoc (Fin.snoc (fun _ : Fin (k + 1) ↦ (1 : A)) x) y

/-- Sum of the first $n - 2$ Leibniz terms
$\sum_{k=1}^{n-2} 1_A \bullet \cdots \bullet \Phi(1_A) \bullet \cdots \bullet x \bullet y$
for $n \ge 2$. -/
@[expose]
def unitPrefixLeibnizSum {A : Type*} [NonAssocRing A] [StarRing A] :
    (n : ℕ) → (A → A) → A → A → A
  | 0, _, _, _ => 0
  | 1, _, _, _ => 0
  | 2, _, _, _ => 0
  | k + 3, Φ, x, y =>
    ∑ i : Fin (k + 1),
      jordanStarMonomial (k + 3)
        (Function.update (twoSidedUnitTuple (k + 3) x y) (Fin.castSucc (Fin.castSucc i)) (Φ 1))

/-- The two-sided unit specialization of equation `(1)` used in the Main Theorem
(`main.tex`, Theorem 2.1): $\Phi(a_1 \bullet \cdots \bullet a_n)$ expands as the Leibniz sum
whenever $a_1 = \cdots = a_{n-2} = 1_A$ and $a_{n-1}, a_n \in A$. -/
@[expose]
def IsTwoSidedUnitStarJordanNDerivation {A : Type*} [NonAssocRing A] [StarRing A]
    (n : ℕ) (Φ : A → A) : Prop :=
  2 ≤ n ∧ ∀ x y : A,
    Φ (xiJordanStar n 1 x y) =
      unitPrefixLeibnizSum n Φ x y + xiJordanStar n 1 (Φ x) y + xiJordanStar n 1 x (Φ y)

/-! ### 3. Connecting `IsNonlinearStarJordanNDerivation` to `IsTwoSidedUnitStarJordanNDerivation` -/

private lemma jordanStarLeftIter_eq_monomial_const {A : Type*} [NonAssocRing A] [StarRing A]
    (m : ℕ) (a : A) :
    jordanStarLeftIter (m + 1) a = jordanStarMonomial (m + 1) (fun _ ↦ a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [jordanStarLeftIter_succ_succ, jordanStarMonomial_succ_succ]
    congr 1

private lemma init_update_last {α : Type*} {m : ℕ} (f : Fin (m + 2) → α) (u : α) :
    Fin.init (Function.update f (Fin.last (m + 1)) u) = Fin.init f := by
  ext i
  simp [Fin.init, Function.update, Fin.ne_of_lt (Fin.castSucc_lt_last i)]

private lemma init_update_castSucc {α : Type*} {m : ℕ} (f : Fin (m + 2) → α)
    (i : Fin (m + 1)) (u : α) :
    Fin.init (Function.update f (Fin.castSucc i) u) = Function.update (Fin.init f) i u := by
  ext j
  simp [Fin.init, Function.update]

private lemma update_castSucc_apply_last {α : Type*} {m : ℕ} (f : Fin (m + 2) → α)
    (i : Fin (m + 1)) (u : α) :
    Function.update f (Fin.castSucc i) u (Fin.last (m + 1)) = f (Fin.last (m + 1)) := by
  simp [Function.update, Fin.ne_of_gt (Fin.castSucc_lt_last i)]

theorem jordanStarMonomial_twoSidedUnitTuple {A : Type*} [NonAssocRing A] [StarRing A]
    (n : ℕ) (hn : 2 ≤ n) (x y : A) :
    jordanStarMonomial n (twoSidedUnitTuple n x y) = xiJordanStar n 1 x y := by
  rcases n with _ | _ | _ | k
  · omega
  · omega
  · rfl
  · simp only [twoSidedUnitTuple, jordanStarMonomial_succ_succ, Fin.init_snoc, Fin.snoc_last,
      xiJordanStar_succ_succ_succ, jordanStarLeftIter_eq_monomial_const]

theorem unitPrefixLeibnizSum_eq_xi {A : Type*} [NonAssocRing A] [StarRing A]
    (k : ℕ) (Φ : A → A) :
    ∃ w : A, ∀ a b : A,
      unitPrefixLeibnizSum (k + 3) Φ a b = jordanStarProd (jordanStarProd w a) b := by
  refine ⟨∑ i : Fin (k + 1),
    jordanStarMonomial (k + 1)
      (Function.update (fun _ : Fin (k + 1) ↦ (1 : A)) i (Φ 1)), fun a b ↦ ?_⟩
  dsimp only [unitPrefixLeibnizSum]
  have hterm : ∀ i : Fin (k + 1),
      jordanStarMonomial (k + 3)
        (Function.update (twoSidedUnitTuple (k + 3) a b)
          (Fin.castSucc (Fin.castSucc i)) (Φ 1)) =
      jordanStarProd
        (jordanStarProd
          (jordanStarMonomial (k + 1)
            (Function.update (fun _ : Fin (k + 1) ↦ (1 : A)) i (Φ 1))) a) b := by
    intro i
    rw [jordanStarMonomial_succ_succ, init_update_castSucc, update_castSucc_apply_last,
      jordanStarMonomial_succ_succ, init_update_castSucc, update_castSucc_apply_last]
    simp only [twoSidedUnitTuple, Fin.init_snoc, Fin.snoc_last]
  simp_rw [hterm]
  induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_jordanStarProd, add_jordanStarProd, ih]

theorem unitPrefixLeibnizSum_add_left {A : Type*} [NonAssocRing A] [StarRing A]
    (n : ℕ) (Φ : A → A) (x₁ x₂ y : A) :
    unitPrefixLeibnizSum n Φ (x₁ + x₂) y =
      unitPrefixLeibnizSum n Φ x₁ y + unitPrefixLeibnizSum n Φ x₂ y := by
  rcases n with _ | _ | _ | k
  · simp [unitPrefixLeibnizSum]
  · simp [unitPrefixLeibnizSum]
  · simp [unitPrefixLeibnizSum]
  · obtain ⟨w, hw⟩ := unitPrefixLeibnizSum_eq_xi k Φ
    rw [hw (x₁ + x₂) y, hw x₁ y, hw x₂ y, jordanStarProd_add, add_jordanStarProd]

theorem unitPrefixLeibnizSum_add_right {A : Type*} [NonAssocRing A] [StarRing A]
    (n : ℕ) (Φ : A → A) (x y₁ y₂ : A) :
    unitPrefixLeibnizSum n Φ x (y₁ + y₂) =
      unitPrefixLeibnizSum n Φ x y₁ + unitPrefixLeibnizSum n Φ x y₂ := by
  rcases n with _ | _ | _ | k
  · simp [unitPrefixLeibnizSum]
  · simp [unitPrefixLeibnizSum]
  · simp [unitPrefixLeibnizSum]
  · obtain ⟨w, hw⟩ := unitPrefixLeibnizSum_eq_xi k Φ
    rw [hw x (y₁ + y₂), hw x y₁, hw x y₂, jordanStarProd_add]

theorem unitPrefixLeibnizSum_zero_left {A : Type*} [NonAssocRing A] [StarRing A]
    (n : ℕ) (Φ : A → A) (y : A) :
    unitPrefixLeibnizSum n Φ 0 y = 0 := by
  rcases n with _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · obtain ⟨w, hw⟩ := unitPrefixLeibnizSum_eq_xi k Φ
    rw [hw 0 y, jordanStarProd_zero, zero_jordanStarProd]

theorem unitPrefixLeibnizSum_zero_right {A : Type*} [NonAssocRing A] [StarRing A]
    (n : ℕ) (Φ : A → A) (x : A) :
    unitPrefixLeibnizSum n Φ x 0 = 0 := by
  rcases n with _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · obtain ⟨w, hw⟩ := unitPrefixLeibnizSum_eq_xi k Φ
    rw [hw x 0, jordanStarProd_zero]

/-- Every nonlinear $*$-Jordan $n$-derivation ($n \ge 2$) satisfies
`IsTwoSidedUnitStarJordanNDerivation n Φ`. -/
theorem IsNonlinearStarJordanNDerivation.toTwoSidedUnit {A : Type*} [NonAssocRing A] [StarRing A]
    {n : ℕ} (hn : 2 ≤ n) {Φ : A → A} (hΦ : IsNonlinearStarJordanNDerivation n Φ) :
    IsTwoSidedUnitStarJordanNDerivation n Φ := by
  refine ⟨hn, fun x y ↦ ?_⟩
  rcases n with _ | _ | _ | k
  · omega
  · omega
  · have h := hΦ ![x, y]
    simpa [unitPrefixLeibnizSum, jordanStarMonomial, Fin.sum_univ_two, Fin.init, Function.update,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
  · have h := hΦ (twoSidedUnitTuple (k + 3) x y)
    rw [jordanStarMonomial_twoSidedUnitTuple (k + 3) (by omega),
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    have hlast :
        jordanStarMonomial (k + 3)
            (Function.update (twoSidedUnitTuple (k + 3) x y) (Fin.last (k + 2))
              (Φ (twoSidedUnitTuple (k + 3) x y (Fin.last (k + 2))))) =
          xiJordanStar (k + 3) 1 x (Φ y) := by
      rw [jordanStarMonomial_succ_succ, init_update_last, Function.update_self]
      have hinit : Fin.init (twoSidedUnitTuple (k + 3) x y) =
          Fin.snoc (fun _ : Fin (k + 1) ↦ (1 : A)) x := by
        simp [twoSidedUnitTuple, Fin.init_snoc]
      rw [hinit]
      simp [twoSidedUnitTuple, Fin.snoc_last, xiJordanStar_succ_succ_succ,
        jordanStarLeftIter_eq_monomial_const]
    have hpenult :
        jordanStarMonomial (k + 3)
            (Function.update (twoSidedUnitTuple (k + 3) x y) (Fin.castSucc (Fin.last (k + 1)))
              (Φ (twoSidedUnitTuple (k + 3) x y (Fin.castSucc (Fin.last (k + 1)))))) =
          xiJordanStar (k + 3) 1 (Φ x) y := by
      rw [jordanStarMonomial_succ_succ, init_update_castSucc, update_castSucc_apply_last,
        jordanStarMonomial_succ_succ, init_update_last, Function.update_self]
      have hinit : Fin.init (Fin.init (twoSidedUnitTuple (k + 3) x y)) =
          fun _ : Fin (k + 1) ↦ (1 : A) := by
        simp [twoSidedUnitTuple, Fin.init_snoc]
      rw [hinit]
      simp [twoSidedUnitTuple, Fin.snoc_last, xiJordanStar_succ_succ_succ,
        jordanStarLeftIter_eq_monomial_const]
    have hprefix :
        ∑ i : Fin (k + 1),
          jordanStarMonomial (k + 3)
            (Function.update (twoSidedUnitTuple (k + 3) x y)
              (Fin.castSucc (Fin.castSucc i))
              (Φ (twoSidedUnitTuple (k + 3) x y (Fin.castSucc (Fin.castSucc i))))) =
          unitPrefixLeibnizSum (k + 3) Φ x y := by
      dsimp only [unitPrefixLeibnizSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hval : twoSidedUnitTuple (k + 3) x y (Fin.castSucc (Fin.castSucc i)) = 1 := by
        simp [twoSidedUnitTuple, Fin.snoc_castSucc]
      rw [hval]
    rw [hlast, hpenult, hprefix] at h
    exact h

private lemma sum_jordanStarProd_left {ι : Type*} {A : Type*} [NonAssocRing A] [StarRing A]
    (s : Finset ι) (f : ι → A) (b : A) :
    jordanStarProd (∑ i ∈ s, f i) b = ∑ i ∈ s, jordanStarProd (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_jordanStarProd]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_jordanStarProd, ih]

/-- Every nonlinear $*$-Jordan derivation is a nonlinear $*$-Jordan $n$-derivation for every
$n \ge 1$ (`main.tex`, Section 1). -/
theorem IsNonlinearStarJordanDerivation.toNDerivation {A : Type*} [NonAssocRing A] [StarRing A]
    {Φ : A → A} (hΦ : IsNonlinearStarJordanDerivation Φ) (n : ℕ) (hn : 1 ≤ n) :
    IsNonlinearStarJordanNDerivation n Φ := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro x
    rw [Fin.sum_univ_one]
    have hupd : Function.update x 0 (Φ (x 0)) 0 = Φ (x 0) := Function.update_self 0 (Φ (x 0)) x
    exact congrArg Φ (rfl : jordanStarMonomial 1 x = x 0) |>.trans hupd.symm
  | succ m hm ih =>
    rcases m with _ | m
    · omega
    · intro x
      rw [jordanStarMonomial_succ_succ, hΦ, ih (Fin.init x),
        Fin.sum_univ_castSucc (n := m + 1)]
      have hinit : ∀ i : Fin (m + 1),
          jordanStarProd
            (jordanStarMonomial (m + 1) (Function.update (Fin.init x) i (Φ (Fin.init x i))))
            (x (Fin.last (m + 1))) =
          jordanStarMonomial (m + 2)
            (Function.update x (Fin.castSucc i) (Φ (x (Fin.castSucc i)))) := by
        intro i
        rw [jordanStarMonomial_succ_succ, init_update_castSucc, update_castSucc_apply_last]
        rfl
      have hlast :
          jordanStarProd (jordanStarMonomial (m + 1) (Fin.init x)) (Φ (x (Fin.last (m + 1)))) =
          jordanStarMonomial (m + 2)
            (Function.update x (Fin.last (m + 1)) (Φ (x (Fin.last (m + 1))))) := by
        rw [jordanStarMonomial_succ_succ, init_update_last, Function.update_self]
      rw [sum_jordanStarProd_left, hlast]
      simp_rw [hinit]

/-! ### 4. Peirce decomposition helpers and annihilator criteria -/

section PeirceHelpers

open NonAssocRing

variable {A : Type*} [NonAssocRing A] [IsAlternative A] [StarRing A]

omit [IsAlternative A] [StarRing A] in
/-- In a complex algebra, $2 \cdot z = 0$ implies $z = 0$. -/
theorem two_mul_eq_zero_imp [Module ℂ A] {z : A} (hz : 2 * z = 0) : z = 0 := by
  have h1 : ((2 : ℂ) • z) = 0 := by
    rw [two_smul, ← two_mul]
    exact hz
  have h2 := congrArg (fun w : A ↦ ((2 : ℂ)⁻¹) • w) h1
  simpa [smul_smul] using h2

omit [IsAlternative A] in
/-- If $e$ is a symmetric idempotent (`star e = e`), then `star` swaps $A_{ij}$ and $A_{ji}$. -/
theorem star_mem_altPeirceAddSubgroup {e : A} (hstar : star e = e) {i j : Fin 2} {x : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) : star x ∈ altPeirceAddSubgroup e j i := by
  rw [mem_altPeirceAddSubgroup_iff] at hx ⊢
  have hstar_idemp : ∀ k : Fin 2, star (altIdemp e k) = altIdemp e k := by
    intro k
    fin_cases k
    · change star (altIdemp e 0) = altIdemp e 0
      simp only [altIdemp_zero, hstar]
    · change star (altIdemp e 1) = altIdemp e 1
      simp only [altIdemp_one, star_sub, star_one, hstar]
  refine ⟨?_, ?_⟩
  · have h := congrArg star hx.2
    simpa [star_mul, hstar_idemp] using h
  · have h := congrArg star hx.1
    simpa [star_mul, hstar_idemp] using h

omit [StarRing A] in
/-- In a complex alternative algebra, $A_{ij} A_{kl} = 0$ whenever $j \ne k$ and
$(i, j) \ne (k, l)$. -/
theorem altPeirce_mul_eq_zero_of_ne [Module ℂ A] {e : A} (he : IsIdempotentElem e)
    {i j k l : Fin 2} (hjk : j ≠ k) (hij_kl : (i, j) ≠ (k, l))
    {x y : A} (hx : x ∈ altPeirceAddSubgroup e i j) (hy : y ∈ altPeirceAddSubgroup e k l) :
    x * y = 0 :=
  mul_eq_zero_of_altPeirceAddSubgroup he (fun _ hz ↦ two_mul_eq_zero_imp hz) hjk hij_kl hx hy

omit [StarRing A] in
/-- If $t_{00} \in A_{00}$ satisfies $t_{00} c_{01} = 0$ for all $c_{01} \in A_{01}$, then
under $(\clubsuit)$ ($x A \cdot (1_A - e) = 0 \implies x = 0$) we have $t_{00} = 0$. -/
theorem eq_zero_of_mul_altPeirce_zero_one [Module ℂ A] {e : A} (he : IsIdempotentElem e)
    (hann : HasIdempAnnihilatorProp A e) {t00 : A} (ht : t00 ∈ altPeirceAddSubgroup e 0 0)
    (hmul : ∀ c01 : A, c01 ∈ altPeirceAddSubgroup e 0 1 → t00 * c01 = 0) :
    t00 = 0 := by
  apply hann.2
  intro a
  have ha := eq_sum_altPeirceProj e a
  have h1 : (t00 * a) * altIdemp e 1 =
      (t00 * altPeirceProj e 0 0 a) * altIdemp e 1 +
      (t00 * altPeirceProj e 0 1 a) * altIdemp e 1 +
      (t00 * altPeirceProj e 1 0 a) * altIdemp e 1 +
      (t00 * altPeirceProj e 1 1 a) * altIdemp e 1 := by
    conv_lhs => rw [ha]
    simp only [mul_add, add_mul]
  have hp00 := mul_mem_altPeirceAddSubgroup_of_eq ht
    (altPeirceProj_mem_altPeirceAddSubgroup he 0 0 a)
  have hz00 : (t00 * altPeirceProj e 0 0 a) * altIdemp e 1 = 0 :=
    mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) hp00
  have hz01 : (t00 * altPeirceProj e 0 1 a) * altIdemp e 1 = 0 := by
    rw [hmul _ (altPeirceProj_mem_altPeirceAddSubgroup he 0 1 a), zero_mul]
  have hz10 : (t00 * altPeirceProj e 1 0 a) * altIdemp e 1 = 0 := by
    rw [altPeirce_mul_eq_zero_of_ne he (by decide : (0 : Fin 2) ≠ 1)
      (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ ((1 : Fin 2), (0 : Fin 2))) ht
      (altPeirceProj_mem_altPeirceAddSubgroup he 1 0 a), zero_mul]
  have hz11 : (t00 * altPeirceProj e 1 1 a) * altIdemp e 1 = 0 := by
    rw [altPeirce_mul_eq_zero_of_ne he (by decide : (0 : Fin 2) ≠ 1)
      (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ ((1 : Fin 2), (1 : Fin 2))) ht
      (altPeirceProj_mem_altPeirceAddSubgroup he 1 1 a), zero_mul]
  rw [altIdemp_one] at h1 hz00 hz01 hz10 hz11
  rw [h1, hz00, hz01, hz10, hz11, add_zero, add_zero, add_zero]

omit [StarRing A] in
/-- Symmetric dual: if $t_{11} \in A_{11}$ satisfies $t_{11} c_{10} = 0$ for all
$c_{10} \in A_{10}$, then under $(\spadesuit)$ ($x A \cdot e = 0 \implies x = 0$) we have
$t_{11} = 0$. -/
theorem eq_zero_of_mul_altPeirce_one_zero [Module ℂ A] {e : A} (he : IsIdempotentElem e)
    (hann : HasIdempAnnihilatorProp A e) {t11 : A} (ht : t11 ∈ altPeirceAddSubgroup e 1 1)
    (hmul : ∀ c10 : A, c10 ∈ altPeirceAddSubgroup e 1 0 → t11 * c10 = 0) :
    t11 = 0 := by
  apply hann.1
  intro a
  have ha := eq_sum_altPeirceProj e a
  have h1 : (t11 * a) * altIdemp e 0 =
      (t11 * altPeirceProj e 0 0 a) * altIdemp e 0 +
      (t11 * altPeirceProj e 0 1 a) * altIdemp e 0 +
      (t11 * altPeirceProj e 1 0 a) * altIdemp e 0 +
      (t11 * altPeirceProj e 1 1 a) * altIdemp e 0 := by
    conv_lhs => rw [ha]
    simp only [mul_add, add_mul]
  have hz00 : (t11 * altPeirceProj e 0 0 a) * altIdemp e 0 = 0 := by
    rw [altPeirce_mul_eq_zero_of_ne he (by decide : (1 : Fin 2) ≠ 0)
      (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ ((0 : Fin 2), (0 : Fin 2))) ht
      (altPeirceProj_mem_altPeirceAddSubgroup he 0 0 a), zero_mul]
  have hz01 : (t11 * altPeirceProj e 0 1 a) * altIdemp e 0 = 0 := by
    rw [altPeirce_mul_eq_zero_of_ne he (by decide : (1 : Fin 2) ≠ 0)
      (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ ((0 : Fin 2), (1 : Fin 2))) ht
      (altPeirceProj_mem_altPeirceAddSubgroup he 0 1 a), zero_mul]
  have hz10 : (t11 * altPeirceProj e 1 0 a) * altIdemp e 0 = 0 := by
    rw [hmul _ (altPeirceProj_mem_altPeirceAddSubgroup he 1 0 a), zero_mul]
  have hp11 := mul_mem_altPeirceAddSubgroup_of_eq ht
    (altPeirceProj_mem_altPeirceAddSubgroup he 1 1 a)
  have hz11 : (t11 * altPeirceProj e 1 1 a) * altIdemp e 0 = 0 :=
    mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) hp11
  rw [altIdemp_zero] at h1 hz00 hz01 hz10 hz11
  rw [h1, hz00, hz01, hz10, hz11, add_zero, add_zero, add_zero]

omit [StarRing A] in
/-- Right-annihilator criterion on $A_{01}$: if $t_{01} \in A_{01}$ annihilates both
$A_{01}$ and $A_{10}$ on the right, then under $(\spadesuit)$ we have $t_{01} = 0$. -/
theorem eq_zero_of_mul_altPeirce_offDiag_zero_one [Module ℂ A] {e : A} (he : IsIdempotentElem e)
    (hann : HasIdempAnnihilatorProp A e) {t01 : A} (ht : t01 ∈ altPeirceAddSubgroup e 0 1)
    (hmul01 : ∀ c01 : A, c01 ∈ altPeirceAddSubgroup e 0 1 → t01 * c01 = 0)
    (hmul10 : ∀ c10 : A, c10 ∈ altPeirceAddSubgroup e 1 0 → t01 * c10 = 0) :
    t01 = 0 := by
  apply hann.1
  intro a
  have ha := eq_sum_altPeirceProj e a
  have h1 : (t01 * a) * altIdemp e 0 =
      (t01 * altPeirceProj e 0 0 a) * altIdemp e 0 +
      (t01 * altPeirceProj e 0 1 a) * altIdemp e 0 +
      (t01 * altPeirceProj e 1 0 a) * altIdemp e 0 +
      (t01 * altPeirceProj e 1 1 a) * altIdemp e 0 := by
    conv_lhs => rw [ha]
    simp only [mul_add, add_mul]
  have hz00 : (t01 * altPeirceProj e 0 0 a) * altIdemp e 0 = 0 := by
    rw [altPeirce_mul_eq_zero_of_ne he (by decide : (1 : Fin 2) ≠ 0)
      (by decide : ((0 : Fin 2), (1 : Fin 2)) ≠ ((0 : Fin 2), (0 : Fin 2))) ht
      (altPeirceProj_mem_altPeirceAddSubgroup he 0 0 a), zero_mul]
  have hz01 : (t01 * altPeirceProj e 0 1 a) * altIdemp e 0 = 0 := by
    rw [hmul01 _ (altPeirceProj_mem_altPeirceAddSubgroup he 0 1 a), zero_mul]
  have hz10 : (t01 * altPeirceProj e 1 0 a) * altIdemp e 0 = 0 := by
    rw [hmul10 _ (altPeirceProj_mem_altPeirceAddSubgroup he 1 0 a), zero_mul]
  have hp11 := mul_mem_altPeirceAddSubgroup_of_eq ht
    (altPeirceProj_mem_altPeirceAddSubgroup he 1 1 a)
  have hz11 : (t01 * altPeirceProj e 1 1 a) * altIdemp e 0 = 0 :=
    mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) hp11
  rw [altIdemp_zero] at h1 hz00 hz01 hz10 hz11
  rw [h1, hz00, hz01, hz10, hz11, add_zero, add_zero, add_zero]

omit [StarRing A] in
/-- Symmetric dual: if $t_{10} \in A_{10}$ annihilates both $A_{01}$ and $A_{10}$ on the right,
then under $(\clubsuit)$ we have $t_{10} = 0$. -/
theorem eq_zero_of_mul_altPeirce_offDiag_one_zero [Module ℂ A] {e : A} (he : IsIdempotentElem e)
    (hann : HasIdempAnnihilatorProp A e) {t10 : A} (ht : t10 ∈ altPeirceAddSubgroup e 1 0)
    (hmul01 : ∀ c01 : A, c01 ∈ altPeirceAddSubgroup e 0 1 → t10 * c01 = 0)
    (hmul10 : ∀ c10 : A, c10 ∈ altPeirceAddSubgroup e 1 0 → t10 * c10 = 0) :
    t10 = 0 := by
  apply hann.2
  intro a
  have ha := eq_sum_altPeirceProj e a
  have h1 : (t10 * a) * altIdemp e 1 =
      (t10 * altPeirceProj e 0 0 a) * altIdemp e 1 +
      (t10 * altPeirceProj e 0 1 a) * altIdemp e 1 +
      (t10 * altPeirceProj e 1 0 a) * altIdemp e 1 +
      (t10 * altPeirceProj e 1 1 a) * altIdemp e 1 := by
    conv_lhs => rw [ha]
    simp only [mul_add, add_mul]
  have hp00 := mul_mem_altPeirceAddSubgroup_of_eq ht
    (altPeirceProj_mem_altPeirceAddSubgroup he 0 0 a)
  have hz00 : (t10 * altPeirceProj e 0 0 a) * altIdemp e 1 = 0 :=
    mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) hp00
  have hz01 : (t10 * altPeirceProj e 0 1 a) * altIdemp e 1 = 0 := by
    rw [hmul01 _ (altPeirceProj_mem_altPeirceAddSubgroup he 0 1 a), zero_mul]
  have hz10 : (t10 * altPeirceProj e 1 0 a) * altIdemp e 1 = 0 := by
    rw [hmul10 _ (altPeirceProj_mem_altPeirceAddSubgroup he 1 0 a), zero_mul]
  have hz11 : (t10 * altPeirceProj e 1 1 a) * altIdemp e 1 = 0 := by
    rw [altPeirce_mul_eq_zero_of_ne he (by decide : (0 : Fin 2) ≠ 1)
      (by decide : ((1 : Fin 2), (0 : Fin 2)) ≠ ((1 : Fin 2), (1 : Fin 2))) ht
      (altPeirceProj_mem_altPeirceAddSubgroup he 1 1 a), zero_mul]
  rw [altIdemp_one] at h1 hz00 hz01 hz10 hz11
  rw [h1, hz00, hz01, hz10, hz11, add_zero, add_zero, add_zero]

end PeirceHelpers

end

end Papers.arxiv_2105_00955
