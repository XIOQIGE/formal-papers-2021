module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/
public import PaperLib.Statistics.TimeSeries.ARMAFilter

/-!
# Time-Varying Backshift Operators and Skew Formal Power Series

Formalizes the noncommutative time-domain operator algebra for time-varying ARMA processes: skew
power series `TimeVaryingLagOp R` with product
$(A \circ C)_t(B) = \sum_{n=0}^{\infty} (\sum_{i=0}^n a_i(t)\, c_{n-i}(t-i)) B^n$, skew
polynomial subring `skewPolySubring`, monic two-sided inversion, sequence actions bridging to
`ProbabilityTheory.backShift`, and $\ell^1$-summable Banach-space Fubini associativity.

## Main declarations (in `Papers.arxiv_2110_06168`)

- `TimeVaryingLagOp`, `TimeVaryingLagOp.instSemiring`, `TimeVaryingLagOp.instRing`: formal
  time-varying skew power series ring.
- `ofTimeFun`, `ofTimeFunRingHom`, `lagB`, `lagMonomial`, `lagB_pow_mul_lagB_pow`,
  `lagB_pow_mul_ofTimeFun`, `exists_mul_ne_mul_comm`: time-function embedding, backshift generator
  $B$, skew commutation, and noncommutativity.
- `TimeVaryingLagOp.truncOp`, `TimeVaryingLagOp.HasLagOrderBound`,
  `TimeVaryingLagOp.IsFiniteLagOp`, `skewPolySubring`, `arLagOp`, `maLagOp`,
  `ofPowerSeriesRingHom`: truncation, finite-order skew polynomials, AR/MA operators $\Phi_t(B)$
  and $\Theta_t(B)$, and time-invariant power-series embedding.
- `TimeVaryingLagOp.monicInv`, `TimeVaryingLagOp.mul_monicInv`, `TimeVaryingLagOp.monicInv_mul`,
  `TimeVaryingLagOp.monicUnit`, `TimeVaryingLagOp.isUnit_iff_forall_isUnit_coeff_zero`,
  `TimeVaryingLagOp.coeff_monicInv_arLagOp_eq_of_green_rec`,
  `TimeVaryingLagOp.coeff_truncOp_monicInv_arLagOp_mul_arLagOp`,
  `TimeVaryingLagOp.coeff_truncOp_monicInv_arLagOp_mul_maLagOp`: unit characterization, monic
  inverse, Green-recurrence uniqueness, and truncation factorizations.
- `TimeVaryingLagOp.evalUpTo`, `TimeVaryingLagOp.applySeq`, `TimeVaryingLagOp.applySeq_mul`,
  `TimeVaryingLagOp.applySeq_tvarma_eq_iff`: finite-order sequence actions and TV-ARMA equation.
- `TimeVaryingLagOp.applySeries`, `TimeVaryingLagOp.applySummable`,
  `TimeVaryingLagOp.tsum_coeff_mul_ofTimeFun_eq_applySummable`,
  `TimeVaryingLagOp.summable_abs_coeff_mul_of_dominated`,
  `TimeVaryingLagOp.applySeries_mul_of_summable_of_dominated`,
  `TimeVaryingLagOp.applySummable_mul_of_summable_of_bdd`,
  `TimeVaryingLagOp.applySeries_mul_of_lagBound_left`,
  `TimeVaryingLagOp.eq_applySeries_woldCramer_of_bounded`: $\ell^1$ closure, Fubini associativity,
  and bounded Wold–Cramér solution uniqueness.
- `TimeVaryingLagOp.coeff_monicInv_ar1`, `TimeVaryingLagOp.coeff_monicInv_ar2_two`,
  `TimeVaryingLagOp.summable_abs_coeff_monicInv_ar1_of_bound`,
  `TimeVaryingLagOp.ofPowerSeries_armaTransferSeries_arma11`: concrete AR/ARMA witnesses.

## Source correspondence
Corresponds to `TimeVarying_Sept21.tex`, Section 8, eqs. `\label{operators}`, and
`\label{TheoremWoldPolynomials}`.
## Formalization Notes
None.
-/

@[expose] public section
open Finset ProbabilityTheory
open scoped ProbabilityTheory

namespace Papers.arxiv_2110_06168

/-! ### 1. Formal time-varying skew power series ring -/
/-- Formal time-varying lag operator $A_t(B) = \sum_{r=0}^{\infty} a_r(t) B^r$. -/
@[ext]
structure TimeVaryingLagOp (R : Type*) where
  /-- Coefficient $a_r(t)$ of $B^r$ at time $t \in \mathbb{Z}$. -/
  coeff : ℤ → ℕ → R

namespace TimeVaryingLagOp

section BasicOps
variable {R S : Type*}
/-- Zero lag operator. -/
instance [Zero R] : Zero (TimeVaryingLagOp R) where zero := ⟨fun _ _ ↦ 0⟩
/-- Coefficientwise addition. -/
instance [Add R] : Add (TimeVaryingLagOp R) where
  add A C := ⟨fun t r ↦ A.coeff t r + C.coeff t r⟩
/-- Coefficientwise negation. -/
instance [Neg R] : Neg (TimeVaryingLagOp R) where neg A := ⟨fun t r ↦ -A.coeff t r⟩
/-- Coefficientwise subtraction. -/
instance [Sub R] : Sub (TimeVaryingLagOp R) where
  sub A C := ⟨fun t r ↦ A.coeff t r - C.coeff t r⟩
/-- Coefficientwise scalar multiplication. -/
instance [SMul S R] : SMul S (TimeVaryingLagOp R) where
  smul s A := ⟨fun t r ↦ s • A.coeff t r⟩
/-- Multiplicative identity `1` (lag `0` coefficient `1`, higher lags `0`). -/
instance [Zero R] [One R] : One (TimeVaryingLagOp R) where
  one := ⟨fun _ r ↦ if r = 0 then 1 else 0⟩
/-- Skew Cauchy product $(A \circ C)_t(B)$. -/
instance [AddCommMonoid R] [Mul R] : Mul (TimeVaryingLagOp R) where
  mul A C :=
    ⟨fun t n ↦ ∑ i ∈ Finset.range (n + 1), A.coeff t i * C.coeff (t - (i : ℤ)) (n - i)⟩
@[simp, grind =] lemma coeff_zero [Zero R] (t : ℤ) (r : ℕ) :
    (0 : TimeVaryingLagOp R).coeff t r = 0 := rfl
@[simp, grind =] lemma coeff_add [Add R] (A C : TimeVaryingLagOp R) (t : ℤ) (r : ℕ) :
    (A + C).coeff t r = A.coeff t r + C.coeff t r := rfl
@[simp, grind =] lemma coeff_neg [Neg R] (A : TimeVaryingLagOp R) (t : ℤ) (r : ℕ) :
    (-A).coeff t r = -A.coeff t r := rfl
@[simp, grind =] lemma coeff_sub [Sub R] (A C : TimeVaryingLagOp R) (t : ℤ) (r : ℕ) :
    (A - C).coeff t r = A.coeff t r - C.coeff t r := rfl
@[simp, grind =] lemma coeff_smul [SMul S R] (s : S) (A : TimeVaryingLagOp R) (t : ℤ) (r : ℕ) :
    (s • A).coeff t r = s • A.coeff t r := rfl
@[simp, grind =] lemma coeff_one [Zero R] [One R] (t : ℤ) (r : ℕ) :
    (1 : TimeVaryingLagOp R).coeff t r = if r = 0 then 1 else 0 := rfl
lemma coeff_mul [AddCommMonoid R] [Mul R] (A C : TimeVaryingLagOp R) (t : ℤ) (n : ℕ) :
    (A * C).coeff t n =
      ∑ i ∈ Finset.range (n + 1), A.coeff t i * C.coeff (t - (i : ℤ)) (n - i) := rfl
/-- Additive commutative monoid structure on `TimeVaryingLagOp R`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (TimeVaryingLagOp R) :=
  Function.Injective.addCommMonoid coeff (fun _ _ h ↦ TimeVaryingLagOp.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Additive commutative group structure on `TimeVaryingLagOp R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (TimeVaryingLagOp R) :=
  Function.Injective.addCommGroup coeff (fun _ _ h ↦ TimeVaryingLagOp.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Left `S`-module structure on `TimeVaryingLagOp R`. -/
instance instModule [Semiring S] [AddCommMonoid R] [Module S R] : Module S (TimeVaryingLagOp R) :=
  Function.Injective.module S ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ TimeVaryingLagOp.ext h) fun _ _ ↦ rfl
@[simp, grind =]
lemma coeff_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι) (F : ι → TimeVaryingLagOp R)
    (t : ℤ) (r : ℕ) : (∑ i ∈ s, F i).coeff t r = ∑ i ∈ s, (F i).coeff t r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
/-- Nontriviality transfers from `R` to `TimeVaryingLagOp R`. -/
instance [Nontrivial R] : Nontrivial (TimeVaryingLagOp R) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  exact ⟨⟨⟨fun _ _ ↦ a⟩, ⟨fun _ _ ↦ b⟩, fun h ↦ hab (congrArg (fun X ↦ X.coeff 0 0) h)⟩⟩
end BasicOps

section RingInstances
variable {R : Type*}
/-- Noncommutative semiring structure on formal time-varying lag power series. -/
instance instSemiring [Semiring R] : Semiring (TimeVaryingLagOp R) where
  __ := instAddCommMonoid
  mul_assoc A C D := by
    ext t n; simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩)
      (fun p hp ↦ by rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩; simp only [Finset.mem_sigma,
        Finset.mem_range] at h1 h2 ⊢; omega)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        rcases Finset.mem_sigma.mp hp₁ with ⟨h₁a, h₁b⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨h₂a, h₂b⟩
        simp only [Finset.mem_range] at h₁a h₁b h₂a h₂b
        have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
        have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
          simpa only [Sigma.ext_iff, h1, heq_eq_eq, true_and] using h
        exact Sigma.ext (by omega) (heq_of_eq (by omega)))
      (fun q hq ↦ by
        rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩; simp only [Finset.mem_range] at h1 h2
        exact ⟨⟨q.1 + q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp⟩)
      (fun p hp ↦ by
        rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩; simp only [Finset.mem_range] at h1 h2
        dsimp only; rw [mul_assoc]
        rw [show t - (p.1 : ℤ) = t - (p.2 : ℤ) - ((p.1 - p.2 : ℕ) : ℤ) by
              push_cast [show p.2 ≤ p.1 by omega]; ring,
            show n - p.1 = n - p.2 - (p.1 - p.2) by omega])
  zero_mul _ := by ext; simp [coeff_mul]
  mul_zero _ := by ext; simp [coeff_mul]
  one_mul _ := by ext t n; rw [coeff_mul, Finset.sum_eq_single 0] <;> simp +contextual
  mul_one _ := by
    ext t n; rw [coeff_mul, Finset.sum_eq_single n]
    · simp
    · intro i hi hne; simp [Nat.sub_ne_zero_iff_lt.mpr
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne)]
    · simp
  left_distrib _ _ _ := by ext; simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]
  right_distrib _ _ _ := by ext; simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]
  natCast n := ⟨fun _ r ↦ if r = 0 then (n : R) else 0⟩
  natCast_zero := by ext; simp
  natCast_succ n := by
    ext t r; change (if r = 0 then ((n + 1 : ℕ) : R) else 0) =
      (if r = 0 then (n : R) else 0) + (if r = 0 then (1 : R) else 0); split_ifs <;> simp
/-- Noncommutative ring structure on formal time-varying lag power series. -/
instance instRing [Ring R] : Ring (TimeVaryingLagOp R) where
  __ := instSemiring
  __ := instAddCommGroup
  intCast z := ⟨fun _ r ↦ if r = 0 then (z : R) else 0⟩
  intCast_ofNat n := by ext t r; change (if r = 0 then ((n : ℤ) : R) else 0) = _; simp; rfl
  intCast_negSucc n := by
    ext t r; change (if r = 0 then (Int.negSucc n : R) else 0) =
      -((if r = 0 then ((n + 1 : ℕ) : R) else 0) : R); split_ifs <;> simp [Int.cast_negSucc]
@[simp, grind =] lemma coeff_natCast [Semiring R] (n : ℕ) (t : ℤ) (r : ℕ) :
    (Nat.cast n : TimeVaryingLagOp R).coeff t r = if r = 0 then (n : R) else 0 := rfl
@[simp, grind =] lemma coeff_intCast [Ring R] (z : ℤ) (t : ℤ) (r : ℕ) :
    (Int.cast z : TimeVaryingLagOp R).coeff t r = if r = 0 then (z : R) else 0 := rfl
lemma smul_mul_op [Semiring R] {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (s : S) (A C : TimeVaryingLagOp R) : (s • A) * C = s • (A * C) := by
  ext; simp only [coeff_mul, coeff_smul, Finset.smul_sum, smul_mul_assoc]
lemma mul_smul_op [Semiring R] {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (s : S) (A C : TimeVaryingLagOp R) : A * (s • C) = s • (A * C) := by
  ext; simp only [coeff_mul, coeff_smul, Finset.smul_sum, mul_smul_comm]
end RingInstances

end TimeVaryingLagOp

/-! ### 2. Time-varying scalar embedding, backshift generator, and skew commutation -/

section SkewGenerators
variable {R : Type*}

/-- Embed `f : ℤ → R` as a lag-order-zero operator in `TimeVaryingLagOp R`. -/
def ofTimeFun [Zero R] (f : ℤ → R) : TimeVaryingLagOp R := ⟨fun t r ↦ if r = 0 then f t else 0⟩
@[simp, grind =] lemma coeff_ofTimeFun [Zero R] (f : ℤ → R) (t : ℤ) (r : ℕ) :
    (ofTimeFun f).coeff t r = if r = 0 then f t else 0 := rfl
lemma ofTimeFun_injective [Zero R] :
    Function.Injective (ofTimeFun : (ℤ → R) → TimeVaryingLagOp R) :=
  fun _ _ h ↦ funext fun t ↦ by simpa using congrArg (fun A ↦ A.coeff t 0) h
@[simp] lemma ofTimeFun_zero [Zero R] : ofTimeFun (0 : ℤ → R) = 0 := by ext; simp
@[simp] lemma ofTimeFun_one [Zero R] [One R] : ofTimeFun (1 : ℤ → R) = 1 := by ext; simp
@[simp] lemma ofTimeFun_add [AddZeroClass R] (f g : ℤ → R) :
    ofTimeFun (f + g) = ofTimeFun f + ofTimeFun g := by
  ext t r; simp only [coeff_ofTimeFun, TimeVaryingLagOp.coeff_add, Pi.add_apply]; split_ifs <;> simp
@[simp] lemma ofTimeFun_neg [AddGroup R] (f : ℤ → R) : ofTimeFun (-f) = -ofTimeFun f := by
  ext t r; simp only [coeff_ofTimeFun, TimeVaryingLagOp.coeff_neg, Pi.neg_apply]; split_ifs <;> simp
@[simp] lemma ofTimeFun_sub [AddGroup R] (f g : ℤ → R) :
    ofTimeFun (f - g) = ofTimeFun f - ofTimeFun g := by
  ext t r; simp only [coeff_ofTimeFun, TimeVaryingLagOp.coeff_sub, Pi.sub_apply]; split_ifs <;> simp
@[simp] lemma ofTimeFun_smul {S : Type*} [Zero R] [SMulZeroClass S R] (s : S) (f : ℤ → R) :
    ofTimeFun (s • f) = s • ofTimeFun f := by
  ext t r; simp only [coeff_ofTimeFun, TimeVaryingLagOp.coeff_smul, Pi.smul_apply]
  split_ifs <;> simp
lemma ofTimeFun_mul [Semiring R] (f g : ℤ → R) :
    ofTimeFun (f * g) = ofTimeFun f * ofTimeFun g := by
  ext t n; rw [TimeVaryingLagOp.coeff_mul]
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_ofTimeFun, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    by_cases h1 : i = 0 <;> simp [h1]

/-- Embedding of `ℤ → R` as a subring of lag-order-zero operators. -/
def ofTimeFunRingHom [Semiring R] : (ℤ → R) →+* TimeVaryingLagOp R where
  toFun := ofTimeFun; map_one' := ofTimeFun_one; map_mul' := ofTimeFun_mul
  map_zero' := ofTimeFun_zero; map_add' := ofTimeFun_add
@[simp] lemma ofTimeFunRingHom_apply [Semiring R] (f : ℤ → R) :
    ofTimeFunRingHom f = ofTimeFun f := rfl
lemma coeff_mul_ofTimeFun [Semiring R] (A : TimeVaryingLagOp R) (f : ℤ → R) (t : ℤ) (r : ℕ) :
    (A * ofTimeFun f).coeff t r = A.coeff t r * f (t - (r : ℤ)) := by
  rw [TimeVaryingLagOp.coeff_mul, Finset.sum_eq_single r]
  · simp
  · intro i hi hne
    simp [Nat.sub_ne_zero_iff_lt.mpr
      (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne)]
  · simp
lemma coeff_ofTimeFun_mul [Semiring R] (f : ℤ → R) (A : TimeVaryingLagOp R) (t : ℤ) (r : ℕ) :
    (ofTimeFun f * A).coeff t r = f t * A.coeff t r := by
  rw [TimeVaryingLagOp.coeff_mul, Finset.sum_eq_single 0] <;> simp +contextual

/-- The formal backshift generator $B$ in `TimeVaryingLagOp R`. -/
def lagB [Zero R] [One R] : TimeVaryingLagOp R := ⟨fun _ r ↦ if r = 1 then 1 else 0⟩
@[simp, grind =] lemma coeff_lagB [Zero R] [One R] (t : ℤ) (r : ℕ) :
    (lagB : TimeVaryingLagOp R).coeff t r = if r = 1 then 1 else 0 := rfl
@[simp, grind =] lemma coeff_lagB_pow [Semiring R] (k : ℕ) (t : ℤ) (r : ℕ) :
    ((lagB : TimeVaryingLagOp R) ^ k).coeff t r = if r = k then 1 else 0 := by
  induction k generalizing r t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', TimeVaryingLagOp.coeff_mul]
    by_cases hr : r = k + 1
    · subst hr; rw [Finset.sum_eq_single 1] <;> simp +contextual [ih]
    · rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun i hi_mem ↦ ?_
      by_cases hi : i = 1
      · subst hi
        have h1r : 1 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
        simp [ih, show r - 1 ≠ k by omega]
      · simp [hi]

/-- Skew multiplication rule $B^i \circ B^j = B^{i+j}$. -/
theorem lagB_pow_mul_lagB_pow [Semiring R] (i j : ℕ) :
    (lagB : TimeVaryingLagOp R) ^ i * lagB ^ j = lagB ^ (i + j) :=
  (pow_add (lagB : TimeVaryingLagOp R) i j).symm

/-- Skew commutation identity $B^i \circ f(t) = f(t - i) B^i$. -/
theorem lagB_pow_mul_ofTimeFun [Semiring R] (i : ℕ) (f : ℤ → R) :
    (lagB : TimeVaryingLagOp R) ^ i * ofTimeFun f =
      ofTimeFun (fun t ↦ f (t - (i : ℤ))) * lagB ^ i := by
  ext t r; rw [coeff_mul_ofTimeFun, coeff_ofTimeFun_mul, coeff_lagB_pow]
  by_cases hr : r = i <;> simp [hr]

/-- Skew commutation identity $B \circ f(t) = f(t - 1) B$. -/
theorem lagB_mul_ofTimeFun [Semiring R] (f : ℤ → R) :
    (lagB : TimeVaryingLagOp R) * ofTimeFun f = ofTimeFun (fun t ↦ f (t - 1)) * lagB := by
  simpa only [pow_one, Nat.cast_one] using lagB_pow_mul_ofTimeFun 1 f

/-- Left-coefficient lag monomial $f(t) B^r$. -/
def lagMonomial [Zero R] (r : ℕ) (f : ℤ → R) : TimeVaryingLagOp R :=
  ⟨fun t k ↦ if k = r then f t else 0⟩
@[simp, grind =] lemma coeff_lagMonomial [Zero R] (r : ℕ) (f : ℤ → R) (t : ℤ) (k : ℕ) :
    (lagMonomial r f).coeff t k = if k = r then f t else 0 := rfl
lemma ofTimeFun_mul_lagB_pow [Semiring R] (r : ℕ) (f : ℤ → R) :
    ofTimeFun f * (lagB : TimeVaryingLagOp R) ^ r = lagMonomial r f := by
  ext t k; rw [coeff_ofTimeFun_mul, coeff_lagB_pow, coeff_lagMonomial]; split_ifs <;> simp
lemma lagMonomial_mul_lagMonomial [Semiring R] (i j : ℕ) (f g : ℤ → R) :
    lagMonomial i f * lagMonomial j g = lagMonomial (i + j) (fun t ↦ f t * g (t - (i : ℤ))) := by
  rw [← ofTimeFun_mul_lagB_pow, ← ofTimeFun_mul_lagB_pow, ← ofTimeFun_mul_lagB_pow,
    mul_assoc, ← mul_assoc (lagB ^ i), lagB_pow_mul_ofTimeFun, mul_assoc,
    lagB_pow_mul_lagB_pow, ← mul_assoc, ← ofTimeFun_mul]; rfl
lemma coeff_sum_range_ofTimeFun_mul_lagB_pow [Semiring R] (N : ℕ) (a : ℤ → ℕ → R)
    (t : ℤ) (r : ℕ) :
    (∑ k ∈ Finset.range N, ofTimeFun (fun s ↦ a s k) * (lagB : TimeVaryingLagOp R) ^ k).coeff t r =
      if r < N then a t r else 0 := by
  simp only [TimeVaryingLagOp.coeff_sum, coeff_ofTimeFun_mul, coeff_lagB_pow, mul_ite, mul_one,
    mul_zero]
  by_cases hr : r < N
  · rw [ite_eq_left hr, Finset.sum_eq_single r] <;> simp +contextual [ne_comm, hr]
  · rw [ite_eq_right hr]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun h ↦ by
      subst h; exact hr (Finset.mem_range.mp hk)

/-- Noncommutativity witness in `TimeVaryingLagOp R` for any nontrivial semiring `R`. -/
theorem exists_mul_ne_mul_comm [Semiring R] [Nontrivial R] :
    ∃ A C : TimeVaryingLagOp R, A * C ≠ C * A := by
  let δ : ℤ → R := fun t ↦ if t = 0 then 1 else 0
  refine ⟨lagB, ofTimeFun δ, fun h ↦ ?_⟩
  have h1 := congrArg (fun X : TimeVaryingLagOp R ↦ X.coeff 1 1) h
  rw [coeff_mul_ofTimeFun, coeff_ofTimeFun_mul, coeff_lagB] at h1
  simp only [↓reduceIte, one_mul, mul_one, δ, one_ne_zero] at h1
  exact zero_ne_one h1.symm
end SkewGenerators

/-! ### 3. Lag truncation, finite-order skew polynomial subring, and AR/MA operators -/

namespace TimeVaryingLagOp

section TruncationAndFiniteLag
variable {R : Type*}

/-- Truncate a formal lag operator to lags `< N`. -/
def truncOp [Zero R] (N : ℕ) (A : TimeVaryingLagOp R) : TimeVaryingLagOp R :=
  ⟨fun t r ↦ if r < N then A.coeff t r else 0⟩
@[simp, grind =] lemma coeff_truncOp [Zero R] (N : ℕ) (A : TimeVaryingLagOp R) (t : ℤ) (r : ℕ) :
    (A.truncOp N).coeff t r = if r < N then A.coeff t r else 0 := rfl
@[simp] lemma truncOp_zero [Zero R] (A : TimeVaryingLagOp R) : A.truncOp 0 = 0 := by ext; simp
lemma coeff_mul_eq_of_eq_on_left [AddCommMonoid R] [Mul R] {A₁ A₂ C : TimeVaryingLagOp R}
    {t : ℤ} {n : ℕ} (h : ∀ i ≤ n, A₁.coeff t i = A₂.coeff t i) :
    (A₁ * C).coeff t n = (A₂ * C).coeff t n := by
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
lemma coeff_truncOp_mul_of_lt [AddCommMonoid R] [Mul R] (A C : TimeVaryingLagOp R)
    (t : ℤ) {k n : ℕ} (hn : n < k) : (A.truncOp k * C).coeff t n = (A * C).coeff t n :=
  coeff_mul_eq_of_eq_on_left fun i hi ↦ by simp [Nat.lt_of_le_of_lt hi hn]

/-- `HasLagOrderBound A N` means `A.coeff t r = 0` for all `t : ℤ` and `r ≥ N`. -/
def HasLagOrderBound [Zero R] (A : TimeVaryingLagOp R) (N : ℕ) : Prop :=
  ∀ t : ℤ, ∀ r : ℕ, N ≤ r → A.coeff t r = 0
lemma hasLagOrderBound_truncOp [Zero R] (N : ℕ) (A : TimeVaryingLagOp R) :
    (A.truncOp N).HasLagOrderBound N := fun _ r hr ↦ by simp [Nat.not_lt.mpr hr]
lemma HasLagOrderBound.mul [Semiring R] {A C : TimeVaryingLagOp R} {Na Nc : ℕ}
    (hA : A.HasLagOrderBound Na) (hC : C.HasLagOrderBound Nc) :
    (A * C).HasLagOrderBound (Na + Nc) := fun t n hn ↦ by
  rw [coeff_mul]
  exact Finset.sum_eq_zero fun i _ ↦ by
    by_cases hi : i < Na
    · rw [hC (t - (i : ℤ)) (n - i) (by omega), mul_zero]
    · rw [hA t i (Nat.not_lt.mp hi), zero_mul]

/-- Mixin asserting that `A` has finite lag support at every time `t : ℤ`. -/
class IsFiniteLagOp [Zero R] (A : TimeVaryingLagOp R) : Prop where
  /-- Pointwise-in-time lag bound. -/
  finite_lag : ∀ t : ℤ, ∃ N : ℕ, ∀ r : ℕ, N ≤ r → A.coeff t r = 0
lemma HasLagOrderBound.isFiniteLagOp [Zero R] {A : TimeVaryingLagOp R} {N : ℕ}
    (h : A.HasLagOrderBound N) : A.IsFiniteLagOp := ⟨fun t ↦ ⟨N, h t⟩⟩
/-- Finite lag order for `0`. -/
instance instIsFiniteLagOpZero [Zero R] : (0 : TimeVaryingLagOp R).IsFiniteLagOp :=
  ⟨fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩⟩
/-- Finite lag order for `1`. -/
instance instIsFiniteLagOpOne [Zero R] [One R] : (1 : TimeVaryingLagOp R).IsFiniteLagOp :=
  ⟨fun _ ↦ ⟨1, fun r hr ↦ by simp [show r ≠ 0 by omega]⟩⟩
/-- Finite lag order for `ofTimeFun`. -/
instance instIsFiniteLagOpOfTimeFun [Zero R] (f : ℤ → R) : (ofTimeFun f).IsFiniteLagOp :=
  ⟨fun _ ↦ ⟨1, fun r hr ↦ by simp [show r ≠ 0 by omega]⟩⟩
/-- Finite lag order for `lagMonomial`. -/
instance instIsFiniteLagOpLagMonomial [Zero R] (r : ℕ) (f : ℤ → R) :
    (lagMonomial r f).IsFiniteLagOp :=
  ⟨fun _ ↦ ⟨r + 1, fun k hk ↦ by simp [show k ≠ r by omega]⟩⟩
/-- Finite lag order for `lagB`. -/
instance instIsFiniteLagOpLagB [Zero R] [One R] : (lagB : TimeVaryingLagOp R).IsFiniteLagOp :=
  ⟨fun _ ↦ ⟨2, fun k hk ↦ by simp [show k ≠ 1 by omega]⟩⟩
/-- Finite lag order for `lagB ^ k`. -/
instance instIsFiniteLagOpLagBPow [Semiring R] (k : ℕ) :
    ((lagB : TimeVaryingLagOp R) ^ k).IsFiniteLagOp :=
  ⟨fun _ ↦ ⟨k + 1, fun r hr ↦ by simp [show r ≠ k by omega]⟩⟩
/-- Finite lag order for `truncOp`. -/
instance instIsFiniteLagOpTruncOp [Zero R] (N : ℕ) (A : TimeVaryingLagOp R) :
    (A.truncOp N).IsFiniteLagOp := (hasLagOrderBound_truncOp N A).isFiniteLagOp
/-- Finite lag order is closed under addition. -/
instance instIsFiniteLagOpAdd [AddZeroClass R] (A C : TimeVaryingLagOp R)
    [hA : A.IsFiniteLagOp] [hC : C.IsFiniteLagOp] : (A + C).IsFiniteLagOp :=
  ⟨fun t ↦ by
    obtain ⟨Na, ha⟩ := hA.finite_lag t; obtain ⟨Nc, hc⟩ := hC.finite_lag t
    exact ⟨max Na Nc, fun r hr ↦ by
      rw [coeff_add, ha r ((le_max_left _ _).trans hr), hc r ((le_max_right _ _).trans hr),
        add_zero]⟩⟩
/-- Finite lag order is closed under negation. -/
instance instIsFiniteLagOpNeg [AddGroup R] (A : TimeVaryingLagOp R)
    [hA : A.IsFiniteLagOp] : (-A).IsFiniteLagOp :=
  ⟨fun t ↦ let ⟨N, h⟩ := hA.finite_lag t; ⟨N, fun r hr ↦ by rw [coeff_neg, h r hr, neg_zero]⟩⟩
/-- Finite lag order is closed under subtraction. -/
instance instIsFiniteLagOpSub [AddGroup R] (A C : TimeVaryingLagOp R)
    [hA : A.IsFiniteLagOp] [hC : C.IsFiniteLagOp] : (A - C).IsFiniteLagOp :=
  ⟨fun t ↦ by
    obtain ⟨Na, ha⟩ := hA.finite_lag t; obtain ⟨Nc, hc⟩ := hC.finite_lag t
    exact ⟨max Na Nc, fun r hr ↦ by
      rw [coeff_sub, ha r ((le_max_left _ _).trans hr), hc r ((le_max_right _ _).trans hr),
        sub_zero]⟩⟩
/-- Finite lag order is closed under scalar multiplication. -/
instance instIsFiniteLagOpSMul {S : Type*} [Zero R] [SMulZeroClass S R]
    (s : S) (A : TimeVaryingLagOp R) [hA : A.IsFiniteLagOp] : (s • A).IsFiniteLagOp :=
  ⟨fun t ↦ let ⟨N, h⟩ := hA.finite_lag t; ⟨N, fun r hr ↦ by rw [coeff_smul, h r hr, smul_zero]⟩⟩
/-- Finite lag order is closed under skew multiplication. -/
instance instIsFiniteLagOpMul [Semiring R] (A C : TimeVaryingLagOp R)
    [hA : A.IsFiniteLagOp] [hC : C.IsFiniteLagOp] : (A * C).IsFiniteLagOp := by
  refine ⟨fun t ↦ ?_⟩
  obtain ⟨Na, hNa⟩ := hA.finite_lag t
  choose Nc hNc using fun i : ℕ ↦ hC.finite_lag (t - (i : ℤ))
  refine ⟨(Finset.range Na).sup (fun i ↦ i + Nc i), fun n hn ↦ ?_⟩
  rw [coeff_mul]
  exact Finset.sum_eq_zero fun i _ ↦ by
    by_cases hlt : i < Na
    · have hle := le_trans (Finset.le_sup (f := fun i ↦ i + Nc i) (Finset.mem_range.mpr hlt)) hn
      rw [hNc i (n - i) (by omega), mul_zero]
    · rw [hNa i (Nat.not_lt.mp hlt), zero_mul]
end TruncationAndFiniteLag

end TimeVaryingLagOp

section SkewPolyAndARMAOps
open TimeVaryingLagOp

/-- The subring of time-varying skew polynomials inside `TimeVaryingLagOp R`. -/
def skewPolySubring (R : Type*) [Ring R] : Subring (TimeVaryingLagOp R) where
  carrier := { A : TimeVaryingLagOp R | A.IsFiniteLagOp }
  mul_mem' {a b} ha hb := by change (a * b).IsFiniteLagOp; exact @instIsFiniteLagOpMul R _ a b ha hb
  one_mem' := by change (1 : TimeVaryingLagOp R).IsFiniteLagOp; exact instIsFiniteLagOpOne
  add_mem' {a b} ha hb := by change (a + b).IsFiniteLagOp; exact @instIsFiniteLagOpAdd R _ a b ha hb
  zero_mem' := by change (0 : TimeVaryingLagOp R).IsFiniteLagOp; exact instIsFiniteLagOpZero
  neg_mem' {a} ha := by change (-a).IsFiniteLagOp; exact @instIsFiniteLagOpNeg R _ a ha
lemma mem_skewPolySubring_iff {R : Type*} [Ring R] (A : TimeVaryingLagOp R) :
    A ∈ skewPolySubring R ↔ A.IsFiniteLagOp := Iff.rfl
private lemma coeff_sum_Icc_ofTimeFun_mul_lagB_pow {R : Type*} [Semiring R] (p : ℕ)
    (a : ℕ → ℤ → R) (t : ℤ) (r : ℕ) :
    (∑ m ∈ Finset.Icc 1 p, ofTimeFun (a m) * (lagB : TimeVaryingLagOp R) ^ m).coeff t r =
      if 1 ≤ r ∧ r ≤ p then a r t else 0 := by
  rw [coeff_sum]; simp only [coeff_ofTimeFun_mul, coeff_lagB_pow, mul_ite, mul_one, mul_zero]
  by_cases hr : 1 ≤ r ∧ r ≤ p
  · rw [ite_eq_left hr, Finset.sum_eq_single r] <;> simp +contextual [ne_comm, hr]
  · rw [ite_eq_right hr]
    exact Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ by
      subst h; exact hr (Finset.mem_Icc.mp hm)

/-- Time-varying autoregressive lag polynomial $\Phi_t(B) = 1 - \sum_{m=1}^{p} \phi_m(t) B^m$. -/
def arLagOp {R : Type*} [Ring R] (p : ℕ) (φ : ℕ → ℤ → R) : TimeVaryingLagOp R :=
  1 - ∑ m ∈ Finset.Icc 1 p, ofTimeFun (φ m) * lagB ^ m
lemma arLagOp_def {R : Type*} [Ring R] (p : ℕ) (φ : ℕ → ℤ → R) :
    arLagOp p φ = 1 - ∑ m ∈ Finset.Icc 1 p, ofTimeFun (φ m) * lagB ^ m := rfl
@[simp, grind =] lemma coeff_arLagOp {R : Type*} [Ring R] (p : ℕ) (φ : ℕ → ℤ → R)
    (t : ℤ) (r : ℕ) :
    (arLagOp p φ).coeff t r = if r = 0 then 1 else if r ≤ p then -φ r t else 0 := by
  rw [arLagOp_def, coeff_sub, coeff_one, coeff_sum_Icc_ofTimeFun_mul_lagB_pow]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have h1 : 1 ≤ r := Nat.pos_of_ne_zero hr0; by_cases hrp : r ≤ p <;> simp [hr0, h1, hrp]
lemma coeff_arLagOp_of_mem_Icc {R : Type*} [Ring R] {p : ℕ} (φ : ℕ → ℤ → R) (t : ℤ)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 p) : (arLagOp p φ).coeff t m = -φ m t := by
  obtain ⟨h1, hp⟩ := Finset.mem_Icc.mp hm; simp [show m ≠ 0 by omega, hp]
lemma coeff_arLagOp_of_gt {R : Type*} [Ring R] {p : ℕ} (φ : ℕ → ℤ → R) (t : ℤ)
    {r : ℕ} (hr : p < r) : (arLagOp p φ).coeff t r = 0 := by
  simp [show r ≠ 0 by omega, Nat.not_le.mpr hr]
@[simp] lemma arLagOp_zero {R : Type*} [Ring R] (φ : ℕ → ℤ → R) : arLagOp 0 φ = 1 := by
  ext t r; rcases eq_or_ne r 0 with rfl | hr0 <;> simp [*]
lemma hasLagOrderBound_arLagOp {R : Type*} [Ring R] (p : ℕ) (φ : ℕ → ℤ → R) :
    (arLagOp p φ).HasLagOrderBound (p + 1) :=
  fun t _r hr ↦ coeff_arLagOp_of_gt φ t (Nat.lt_of_succ_le hr)
/-- Every time-varying AR operator `arLagOp p φ` has finite lag order. -/
instance instIsFiniteLagOpArLagOp {R : Type*} [Ring R] (p : ℕ) (φ : ℕ → ℤ → R) :
    (arLagOp p φ).IsFiniteLagOp := (hasLagOrderBound_arLagOp p φ).isFiniteLagOp

/-- Time-varying moving-average lag polynomial
$\Theta_t(B) = 1 + \sum_{l=1}^{q} \theta_l(t) B^l$. -/
def maLagOp {R : Type*} [Semiring R] (q : ℕ) (θ : ℕ → ℤ → R) : TimeVaryingLagOp R :=
  1 + ∑ l ∈ Finset.Icc 1 q, ofTimeFun (θ l) * lagB ^ l
lemma maLagOp_def {R : Type*} [Semiring R] (q : ℕ) (θ : ℕ → ℤ → R) :
    maLagOp q θ = 1 + ∑ l ∈ Finset.Icc 1 q, ofTimeFun (θ l) * lagB ^ l := rfl
@[simp, grind =] lemma coeff_maLagOp {R : Type*} [Semiring R] (q : ℕ) (θ : ℕ → ℤ → R)
    (t : ℤ) (r : ℕ) :
    (maLagOp q θ).coeff t r = if r = 0 then 1 else if r ≤ q then θ r t else 0 := by
  rw [maLagOp_def, coeff_add, coeff_one, coeff_sum_Icc_ofTimeFun_mul_lagB_pow]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have h1 : 1 ≤ r := Nat.pos_of_ne_zero hr0; by_cases hrq : r ≤ q <;> simp [hr0, h1, hrq]
lemma coeff_maLagOp_of_mem_Icc {R : Type*} [Semiring R] {q : ℕ} (θ : ℕ → ℤ → R) (t : ℤ)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 q) : (maLagOp q θ).coeff t l = θ l t := by
  obtain ⟨h1, hq⟩ := Finset.mem_Icc.mp hl; simp [show l ≠ 0 by omega, hq]
lemma coeff_maLagOp_of_gt {R : Type*} [Semiring R] {q : ℕ} (θ : ℕ → ℤ → R) (t : ℤ)
    {r : ℕ} (hr : q < r) : (maLagOp q θ).coeff t r = 0 := by
  simp [show r ≠ 0 by omega, Nat.not_le.mpr hr]
@[simp] lemma maLagOp_zero {R : Type*} [Semiring R] (θ : ℕ → ℤ → R) :
    maLagOp 0 θ = 1 := by ext t r; rcases eq_or_ne r 0 with rfl | hr0 <;> simp [*]
lemma hasLagOrderBound_maLagOp {R : Type*} [Semiring R] (q : ℕ) (θ : ℕ → ℤ → R) :
    (maLagOp q θ).HasLagOrderBound (q + 1) :=
  fun t _r hr ↦ coeff_maLagOp_of_gt θ t (Nat.lt_of_succ_le hr)
/-- Every time-varying MA operator `maLagOp q θ` has finite lag order. -/
instance instIsFiniteLagOpMaLagOp {R : Type*} [Semiring R] (q : ℕ) (θ : ℕ → ℤ → R) :
    (maLagOp q θ).IsFiniteLagOp := (hasLagOrderBound_maLagOp q θ).isFiniteLagOp
end SkewPolyAndARMAOps

/-! ### 4. Embedding of time-invariant formal power series -/

section PowerSeriesEmbedding
open TimeVaryingLagOp

/-- Embed $F \in R\llbracket B \rrbracket$ as a constant-coefficient operator in
`TimeVaryingLagOp R`. -/
noncomputable def ofPowerSeries {R : Type*} [Semiring R] (F : PowerSeries R) :
    TimeVaryingLagOp R := ⟨fun _ r ↦ PowerSeries.coeff r F⟩
@[simp, grind =] lemma coeff_ofPowerSeries {R : Type*} [Semiring R] (F : PowerSeries R)
    (t : ℤ) (r : ℕ) : (ofPowerSeries F).coeff t r = PowerSeries.coeff r F := rfl

/-- Injective ring homomorphism embedding `PowerSeries R` into `TimeVaryingLagOp R`. -/
noncomputable def ofPowerSeriesRingHom (R : Type*) [Semiring R] :
    PowerSeries R →+* TimeVaryingLagOp R where
  toFun := ofPowerSeries
  map_one' := by ext t r; simp [PowerSeries.coeff_one]
  map_mul' F G := by
    ext t n; rw [coeff_ofPowerSeries, PowerSeries.coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i F * PowerSeries.coeff j G)]
    simp only [coeff_ofPowerSeries]
  map_zero' := by ext; simp
  map_add' F G := by ext; simp
@[simp] lemma ofPowerSeriesRingHom_apply {R : Type*} [Semiring R] (F : PowerSeries R) :
    ofPowerSeriesRingHom R F = ofPowerSeries F := rfl

theorem ofPowerSeriesRingHom_injective {R : Type*} [Semiring R] :
    Function.Injective (ofPowerSeriesRingHom R) := by
  intro F G h; ext n; simpa using congrArg (fun X : TimeVaryingLagOp R ↦ X.coeff 0 n) h
private lemma coeff_poly_sum_Icc {R : Type*} [Semiring R] (p : ℕ) (a : ℕ → R) (r : ℕ) :
    (∑ m ∈ Finset.Icc 1 p, Polynomial.C (a m) * Polynomial.X ^ m).coeff r =
      if 1 ≤ r ∧ r ≤ p then a r else 0 := by
  rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hr : 1 ≤ r ∧ r ≤ p
  · rw [ite_eq_left hr, Finset.sum_eq_single r] <;> simp +contextual [ne_comm, hr]
  · rw [ite_eq_right hr]
    exact Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ by
      subst h; exact hr (Finset.mem_Icc.mp hm)
lemma ofPowerSeries_arPoly {R : Type*} [Ring R] (p : ℕ) (φ₀ : ℕ → R) :
    ofPowerSeries ((1 - ∑ m ∈ Finset.Icc 1 p, Polynomial.C (φ₀ m) * Polynomial.X ^ m :
      Polynomial R) : PowerSeries R) = arLagOp p (fun m _ ↦ φ₀ m) := by
  ext t r; rw [coeff_ofPowerSeries, Polynomial.coeff_coe, Polynomial.coeff_sub,
    Polynomial.coeff_one, coeff_poly_sum_Icc, coeff_arLagOp]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have h1 : 1 ≤ r := Nat.pos_of_ne_zero hr0; by_cases hrp : r ≤ p <;> simp [hr0, h1, hrp]
lemma ofPowerSeries_maPoly {R : Type*} [Ring R] (q : ℕ) (θ₀ : ℕ → R) :
    ofPowerSeries ((1 + ∑ l ∈ Finset.Icc 1 q, Polynomial.C (θ₀ l) * Polynomial.X ^ l :
      Polynomial R) : PowerSeries R) = maLagOp q (fun l _ ↦ θ₀ l) := by
  ext t r; rw [coeff_ofPowerSeries, Polynomial.coeff_coe, Polynomial.coeff_add,
    Polynomial.coeff_one, coeff_poly_sum_Icc, coeff_maLagOp]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have h1 : 1 ≤ r := Nat.pos_of_ne_zero hr0; by_cases hrq : r ≤ q <;> simp [hr0, h1, hrq]
end PowerSeriesEmbedding

/-! ### 5. Monic two-sided inversion, unit characterization, and AR/MA recurrences -/

namespace TimeVaryingLagOp

section MonicInverse
variable {R : Type*} [Ring R]
private def monicRightInvCoeff (A : TimeVaryingLagOp R) : ℕ → ℤ → R
  | 0 => fun _ ↦ 1
  | n + 1 => fun t ↦ -∑ i ∈ (Finset.Icc 1 (n + 1)).attach,
      A.coeff t i.1 * monicRightInvCoeff A (n + 1 - i.1) (t - (i.1 : ℤ))
termination_by n => n
decreasing_by have hi := (Finset.mem_Icc.mp i.2).1; omega
private def monicLeftInvCoeff (A : TimeVaryingLagOp R) : ℕ → ℤ → R
  | 0 => fun _ ↦ 1
  | n + 1 => fun t ↦ -∑ i ∈ (Finset.range (n + 1)).attach,
      monicLeftInvCoeff A i.1 t * A.coeff (t - (i.1 : ℤ)) (n + 1 - i.1)
termination_by n => n
decreasing_by have hi := Finset.mem_range.mp i.2; omega

/-- Canonical formal inverse of a monic operator `A : TimeVaryingLagOp R`. -/
@[no_expose] def monicInv (A : TimeVaryingLagOp R) : TimeVaryingLagOp R :=
  ⟨fun t n ↦ monicRightInvCoeff A n t⟩
private def monicLeftInv (A : TimeVaryingLagOp R) : TimeVaryingLagOp R :=
  ⟨fun t n ↦ monicLeftInvCoeff A n t⟩
@[simp] lemma coeff_monicInv_zero (A : TimeVaryingLagOp R) (t : ℤ) :
    A.monicInv.coeff t 0 = 1 := by
  change monicRightInvCoeff A 0 t = 1; rw [monicRightInvCoeff.eq_1]
lemma coeff_monicInv_succ (A : TimeVaryingLagOp R) (t : ℤ) (n : ℕ) :
    A.monicInv.coeff t (n + 1) =
      -∑ i ∈ Finset.Icc 1 (n + 1), A.coeff t i * A.monicInv.coeff (t - (i : ℤ)) (n + 1 - i) := by
  change monicRightInvCoeff A (n + 1) t = _; rw [monicRightInvCoeff.eq_2]
  exact congrArg (-·) (Finset.sum_attach (Finset.Icc 1 (n + 1))
    fun i ↦ A.coeff t i * monicRightInvCoeff A (n + 1 - i) (t - (i : ℤ)))
private lemma coeff_monicLeftInv_succ (A : TimeVaryingLagOp R) (t : ℤ) (n : ℕ) :
    (monicLeftInv A).coeff t (n + 1) =
      -∑ i ∈ Finset.range (n + 1),
        (monicLeftInv A).coeff t i * A.coeff (t - (i : ℤ)) (n + 1 - i) := by
  change monicLeftInvCoeff A (n + 1) t = _; rw [monicLeftInvCoeff.eq_2]
  exact congrArg (-·) (Finset.sum_attach (Finset.range (n + 1))
    fun i ↦ monicLeftInvCoeff A i t * A.coeff (t - (i : ℤ)) (n + 1 - i))

/-- Every monic `A` satisfies `A * A.monicInv = 1`. -/
theorem mul_monicInv {A : TimeVaryingLagOp R} (hA : ∀ t : ℤ, A.coeff t 0 = 1) :
    A * A.monicInv = 1 := by
  ext t n; rw [coeff_mul, coeff_one]
  cases n with
  | zero => simp [hA t]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ (n + 1)), Nat.sub_zero, Nat.cast_zero,
      sub_zero, hA t, one_mul, coeff_monicInv_succ,
      show Finset.Ico 1 (n + 2) = Finset.Icc 1 (n + 1) by ext; simp; omega, neg_add_cancel]
private lemma monicLeftInv_mul {A : TimeVaryingLagOp R} (hA : ∀ t : ℤ, A.coeff t 0 = 1) :
    monicLeftInv A * A = 1 := by
  ext t n; rw [coeff_mul, coeff_one]
  cases n with
  | zero =>
    rw [ite_eq_left rfl, Finset.sum_range_one, Nat.sub_zero, Nat.cast_zero, sub_zero, hA t,
      mul_one]
    change monicLeftInvCoeff A 0 t = 1; rw [monicLeftInvCoeff.eq_1]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), Finset.sum_range_succ, Nat.sub_self,
      hA (t - ((n + 1 : ℕ) : ℤ)), mul_one, coeff_monicLeftInv_succ, add_neg_cancel]

/-- Every monic `A` satisfies `A.monicInv * A = 1`. -/
theorem monicInv_mul {A : TimeVaryingLagOp R} (hA : ∀ t : ℤ, A.coeff t 0 = 1) :
    A.monicInv * A = 1 := by
  have hEq : monicLeftInv A = A.monicInv := calc
    monicLeftInv A = monicLeftInv A * 1 := (mul_one _).symm
    _ = monicLeftInv A * (A * A.monicInv) := by rw [mul_monicInv hA]
    _ = (monicLeftInv A * A) * A.monicInv := (mul_assoc _ _ _).symm
    _ = 1 * A.monicInv := by rw [monicLeftInv_mul hA]
    _ = A.monicInv := one_mul _
  rw [← hEq]; exact monicLeftInv_mul hA

/-- Uniqueness of right inverses to a monic operator `A`. -/
theorem eq_monicInv_of_mul_eq_one {A B : TimeVaryingLagOp R} (hA : ∀ t : ℤ, A.coeff t 0 = 1)
    (hAB : A * B = 1) : B = A.monicInv := by
  rw [← one_mul B, ← monicInv_mul hA, mul_assoc, hAB, mul_one]

/-- Uniqueness of left inverses to a monic operator `A`. -/
theorem eq_monicInv_of_mul_eq_one_left {A B : TimeVaryingLagOp R} (hA : ∀ t : ℤ, A.coeff t 0 = 1)
    (hBA : B * A = 1) : B = A.monicInv := by
  rw [← mul_one B, ← mul_monicInv hA, ← mul_assoc, hBA, one_mul]

/-- Bundle a monic operator `A` and its two-sided inverse `A.monicInv` as a unit. -/
def monicUnit (A : TimeVaryingLagOp R) (hA : ∀ t : ℤ, A.coeff t 0 = 1) :
    (TimeVaryingLagOp R)ˣ where
  val := A; inv := A.monicInv; val_inv := mul_monicInv hA; inv_val := monicInv_mul hA
@[simp] lemma monicUnit_val (A : TimeVaryingLagOp R) (hA : ∀ t : ℤ, A.coeff t 0 = 1) :
    ((monicUnit A hA : (TimeVaryingLagOp R)ˣ) : TimeVaryingLagOp R) = A := rfl
@[simp] lemma monicUnit_inv_val (A : TimeVaryingLagOp R) (hA : ∀ t : ℤ, A.coeff t 0 = 1) :
    (((monicUnit A hA)⁻¹ : (TimeVaryingLagOp R)ˣ) : TimeVaryingLagOp R) = A.monicInv := rfl

/-- Every monic lag operator (`∀ t, A.coeff t 0 = 1`) is a two-sided unit. -/
theorem isUnit_of_forall_coeff_zero_eq_one {A : TimeVaryingLagOp R}
    (hA : ∀ t : ℤ, A.coeff t 0 = 1) : IsUnit A := ⟨monicUnit A hA, rfl⟩

/-- `A : TimeVaryingLagOp R` is a two-sided unit iff `A.coeff t 0` is a unit in `R` for all `t`. -/
theorem isUnit_iff_forall_isUnit_coeff_zero (A : TimeVaryingLagOp R) :
    IsUnit A ↔ ∀ t : ℤ, IsUnit (A.coeff t 0) := by
  constructor
  · rintro ⟨u, rfl⟩ t
    refine ⟨⟨(u : TimeVaryingLagOp R).coeff t 0,
      ((u⁻¹ : (TimeVaryingLagOp R)ˣ) : TimeVaryingLagOp R).coeff t 0, ?_, ?_⟩, rfl⟩
    · have h1 := congrArg (fun X : TimeVaryingLagOp R ↦ X.coeff t 0) u.val_inv
      rw [coeff_mul, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.cast_zero, sub_zero,
        coeff_one] at h1
      exact h1
    · have h2 := congrArg (fun X : TimeVaryingLagOp R ↦ X.coeff t 0) u.inv_val
      rw [coeff_mul, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.cast_zero, sub_zero,
        coeff_one] at h2
      exact h2
  · intro hA
    let u : ℤ → Rˣ := fun t ↦ (hA t).unit
    let U : (TimeVaryingLagOp R)ˣ :=
      { val := ofTimeFun fun t ↦ (u t : R)
        inv := ofTimeFun fun t ↦ ((u t)⁻¹ : Rˣ).val
        val_inv := by rw [← ofTimeFun_mul]; convert ofTimeFun_one (R := R) using 2; ext t; simp
        inv_val := by rw [← ofTimeFun_mul]; convert ofTimeFun_one (R := R) using 2; ext t; simp }
    let M : TimeVaryingLagOp R := ((U⁻¹ : (TimeVaryingLagOp R)ˣ) : TimeVaryingLagOp R) * A
    have hM : ∀ t : ℤ, M.coeff t 0 = 1 := fun t ↦ by
      change (ofTimeFun (fun s ↦ ((u s)⁻¹ : Rˣ).val) * A).coeff t 0 = 1
      rw [coeff_ofTimeFun_mul]; simp [u]
    have hA_eq : A = (U : TimeVaryingLagOp R) * M := by simp [M]
    rw [hA_eq]; exact U.isUnit.mul (isUnit_of_forall_coeff_zero_eq_one hM)
end MonicInverse

section ARMAInverseIdentities
variable {R : Type*} [Ring R]
private lemma sum_range_mul_ite_Icc (f : ℕ → R) (g : ℕ → ℤ → R) (t : ℤ)
    (k q n : ℕ) (hk : k ≤ n) :
    ∑ i ∈ Finset.range k,
        f i * (if n - i = 0 then 1 else if n - i ≤ q then g (n - i) (t - (i : ℤ)) else 0) =
      ∑ l ∈ Finset.Icc (n + 1 - k) (min q n), f (n - l) * g l (t - ((n - l : ℕ) : ℤ)) := by
  calc ∑ i ∈ Finset.range k,
          f i * (if n - i = 0 then 1 else if n - i ≤ q then g (n - i) (t - (i : ℤ)) else 0)
      = ∑ l ∈ Finset.Icc (n + 1 - k) n,
          f (n - l) * (if l ≤ q then g l (t - ((n - l : ℕ) : ℤ)) else 0) := by
          refine Finset.sum_bij (fun i _ ↦ n - i)
            (fun i hi ↦ by
              have := Finset.mem_range.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun i₁ hi₁ i₂ hi₂ heq ↦ by
              have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
            (fun l hl ↦ by
              have := Finset.mem_Icc.mp hl
              exact ⟨n - l, Finset.mem_range.mpr (by omega), by omega⟩)
            (fun i hi ↦ by
              have hi' := Finset.mem_range.mp hi
              have hne0 : n - i ≠ 0 := by omega
              rw [ite_eq_right hne0, Nat.sub_sub_self (by omega)])
    _ = ∑ l ∈ Finset.Icc (n + 1 - k) (min q n), f (n - l) * g l (t - ((n - l : ℕ) : ℤ)) := by
          rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right q n))]
          · refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [ite_eq_left (le_trans (Finset.mem_Icc.mp hl).2 (min_le_left _ _))]
          · intro l hl hnot; rw [Finset.mem_Icc] at hl hnot
            rw [ite_eq_right (fun h ↦ hnot ⟨hl.1, le_min h hl.2⟩), mul_zero]
private lemma sum_range_succ_trunc_ite_Icc (f : ℤ → ℕ → R) (g : ℕ → ℤ → R) (q k n : ℕ)
    (t : ℤ) (hk : k ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (if i < k then f t i else 0) *
        (if n - i = 0 then 1 else if n - i ≤ q then g (n - i) (t - (i : ℤ)) else 0) =
      ∑ l ∈ Finset.Icc (n + 1 - k) (min q n), f t (n - l) * g l (t - ((n - l : ℕ) : ℤ)) := by
  rw [← Finset.sum_subset (Finset.range_mono (by omega : k ≤ n + 1))]
  · have hcongr :
        (∑ i ∈ Finset.range k, (if i < k then f t i else 0) *
            (if n - i = 0 then 1 else if n - i ≤ q then g (n - i) (t - (i : ℤ)) else 0)) =
          ∑ i ∈ Finset.range k, f t i *
            (if n - i = 0 then 1 else if n - i ≤ q then g (n - i) (t - (i : ℤ)) else 0) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left (Finset.mem_range.mp hi)]
    rw [hcongr, sum_range_mul_ite_Icc (f t) g t k q n hk]
  · intro i _ hnot; rw [ite_eq_right (by simpa [Finset.mem_range] using hnot), zero_mul]

/-- Every time-varying AR operator `arLagOp p φ` is a two-sided unit. -/
theorem isUnit_arLagOp (p : ℕ) (φ : ℕ → ℤ → R) : IsUnit (arLagOp p φ) :=
  isUnit_of_forall_coeff_zero_eq_one fun _ ↦ by simp
/-- Every time-varying MA operator `maLagOp q θ` is a two-sided unit. -/
theorem isUnit_maLagOp (q : ℕ) (θ : ℕ → ℤ → R) : IsUnit (maLagOp q θ) :=
  isUnit_of_forall_coeff_zero_eq_one fun _ ↦ by simp
theorem arLagOp_mul_monicInv (p : ℕ) (φ : ℕ → ℤ → R) :
    arLagOp p φ * (arLagOp p φ).monicInv = 1 := mul_monicInv fun _ ↦ by simp
theorem monicInv_arLagOp_mul (p : ℕ) (φ : ℕ → ℤ → R) :
    (arLagOp p φ).monicInv * arLagOp p φ = 1 := monicInv_mul fun _ ↦ by simp

/-- Forward recurrence satisfied by the coefficients of `Φ_t(B)⁻¹`. -/
theorem coeff_monicInv_arLagOp_succ (p : ℕ) (φ : ℕ → ℤ → R) (t : ℤ) (n : ℕ) :
    (arLagOp p φ).monicInv.coeff t (n + 1) =
      ∑ m ∈ Finset.Icc 1 (min p (n + 1)),
        φ m t * (arLagOp p φ).monicInv.coeff (t - (m : ℤ)) (n + 1 - m) := by
  rw [coeff_monicInv_succ, ← Finset.sum_neg_distrib,
    ← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right p (n + 1)))]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_Icc.mp hm
    rw [coeff_arLagOp_of_mem_Icc φ t
      (Finset.mem_Icc.mpr ⟨hm'.1, le_trans hm'.2 (min_le_left _ _)⟩), neg_mul, neg_neg]
  · intro m hm hnot; rw [Finset.mem_Icc] at hm hnot
    rw [coeff_arLagOp_of_gt φ t (by omega), zero_mul, neg_zero]

/-- Backward (adjoint) recurrence satisfied by the coefficients of `Φ_t(B)⁻¹`. -/
theorem coeff_monicInv_arLagOp_succ_backward (p : ℕ) (φ : ℕ → ℤ → R) (t : ℤ) (n : ℕ) :
    (arLagOp p φ).monicInv.coeff t (n + 1) =
      ∑ m ∈ Finset.Icc 1 (min p (n + 1)),
        (arLagOp p φ).monicInv.coeff t (n + 1 - m) * φ m (t - ((n + 1 - m : ℕ) : ℤ)) := by
  have hmul := congrArg (fun X : TimeVaryingLagOp R ↦ X.coeff t (n + 1))
    (monicInv_arLagOp_mul p φ)
  rw [coeff_mul, coeff_one, ite_eq_right (Nat.succ_ne_zero n), Finset.sum_range_succ,
    Nat.sub_self, coeff_arLagOp, ite_eq_left rfl, mul_one] at hmul
  rw [eq_neg_of_add_eq_zero_right hmul, ← Finset.sum_neg_distrib]
  have hrewrite :
      (∑ i ∈ Finset.range (n + 1),
          -((arLagOp p φ).monicInv.coeff t i * (arLagOp p φ).coeff (t - (i : ℤ)) (n + 1 - i))) =
        ∑ i ∈ Finset.range (n + 1), (arLagOp p φ).monicInv.coeff t i *
          (if n + 1 - i = 0 then 1
           else if n + 1 - i ≤ p then φ (n + 1 - i) (t - (i : ℤ)) else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi
      have hne0 : n + 1 - i ≠ 0 := by omega
      rw [coeff_arLagOp, ite_eq_right hne0, ite_eq_right hne0]
      by_cases hle : n + 1 - i ≤ p <;> simp [hle]
  rw [hrewrite, sum_range_mul_ite_Icc _ φ t (n + 1) p (n + 1) le_rfl]; simp

/-- Uniqueness of `(arLagOp p φ).monicInv` under initial value `1` and forward AR recurrence. -/
theorem eq_monicInv_arLagOp_of_forward_rec (p : ℕ) (φ : ℕ → ℤ → R) {Ξ : TimeVaryingLagOp R}
    (h0 : ∀ t : ℤ, Ξ.coeff t 0 = 1)
    (hrec : ∀ t : ℤ, ∀ n : ℕ,
      Ξ.coeff t (n + 1) =
        ∑ m ∈ Finset.Icc 1 (min p (n + 1)), φ m t * Ξ.coeff (t - (m : ℤ)) (n + 1 - m)) :
    Ξ = (arLagOp p φ).monicInv := by
  refine eq_monicInv_of_mul_eq_one (fun _ ↦ by simp) ?_
  ext t n; rw [coeff_mul, coeff_one]
  cases n with
  | zero => simp [h0 t]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ (n + 1)), Nat.sub_zero, Nat.cast_zero,
      sub_zero, coeff_arLagOp, ite_eq_left rfl, one_mul, hrec t n,
      show Finset.Ico 1 (n + 2) = Finset.Icc 1 (n + 1) by ext; simp; omega,
      ← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right p (n + 1)))]
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun m hm ↦ by
        have hm' := Finset.mem_Icc.mp hm
        rw [coeff_arLagOp_of_mem_Icc φ t
          (Finset.mem_Icc.mpr ⟨hm'.1, le_trans hm'.2 (min_le_left _ _)⟩), neg_mul, add_neg_cancel]
    · intro m hm hnot; rw [Finset.mem_Icc] at hm hnot
      rw [coeff_arLagOp_of_gt φ t (by omega), zero_mul]

/-- Green-function forward-recurrence identification with `(arLagOp p φ).monicInv`. -/
theorem coeff_monicInv_arLagOp_eq_of_green_rec (p : ℕ) (φ : ℕ → ℤ → R) {ξ : ℤ → ℤ → R}
    (hdiag : ∀ t : ℤ, ξ t t = 1) (hlt : ∀ t r : ℤ, t < r → ξ t r = 0)
    (hrec : ∀ t s : ℤ, s < t → ξ t s = ∑ m ∈ Finset.Icc 1 p, φ m t * ξ (t - (m : ℤ)) s)
    (t : ℤ) (n : ℕ) :
    (arLagOp p φ).monicInv.coeff t n = ξ t (t - (n : ℤ)) := by
  let Ξ : TimeVaryingLagOp R := ⟨fun s r ↦ ξ s (s - (r : ℤ))⟩
  have hΞ : Ξ = (arLagOp p φ).monicInv := by
    refine eq_monicInv_arLagOp_of_forward_rec p φ (fun s ↦ by simpa [Ξ] using hdiag s)
      (fun s k ↦ ?_)
    dsimp only [Ξ]
    rw [hrec s (s - ((k + 1 : ℕ) : ℤ)) (by push_cast; omega),
      ← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left p (k + 1)))]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k + 1 := le_trans (Finset.mem_Icc.mp hm).2 (min_le_right _ _)
      congr 2; push_cast [hmk]; ring
    · intro m hm hnot; rw [Finset.mem_Icc] at hm hnot
      rw [hlt (s - (m : ℤ)) (s - ((k + 1 : ℕ) : ℤ)) (by push_cast; omega), mul_zero]
  simpa [Ξ] using congrArg (fun X : TimeVaryingLagOp R ↦ X.coeff t n) hΞ.symm

/-- Explicit coefficients of `(arLagOp p φ).monicInv * maLagOp q θ`. -/
theorem coeff_monicInv_arLagOp_mul_maLagOp (p q : ℕ) (φ θ : ℕ → ℤ → R) (t : ℤ) (n : ℕ) :
    ((arLagOp p φ).monicInv * maLagOp q θ).coeff t n =
      (arLagOp p φ).monicInv.coeff t n +
        ∑ l ∈ Finset.Icc 1 (min q n),
          (arLagOp p φ).monicInv.coeff t (n - l) * θ l (t - ((n - l : ℕ) : ℤ)) := by
  rw [coeff_mul, Finset.sum_range_succ, Nat.sub_self, coeff_maLagOp, ite_eq_left rfl,
    mul_one, add_comm]
  congr 1; simpa [coeff_maLagOp] using
    sum_range_mul_ite_Icc ((arLagOp p φ).monicInv.coeff t) θ t n q n le_rfl

/-- Finite-horizon skew remainder identity for
`((arLagOp p φ).monicInv.truncOp k) * arLagOp p φ`. -/
theorem coeff_truncOp_monicInv_arLagOp_mul_arLagOp (p : ℕ) (φ : ℕ → ℤ → R) (t : ℤ)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((arLagOp p φ).monicInv.truncOp k * arLagOp p φ).coeff t n =
      if n = 0 then 1 else if n < k then 0 else if n < k + p then
        -∑ r ∈ Finset.Icc 1 (min k (p + k - n)),
          (arLagOp p φ).monicInv.coeff t (k - r) * φ (n - k + r) (t - (k : ℤ) + (r : ℤ))
      else 0 := by
  by_cases hn0 : n = 0
  · subst hn0; rw [ite_eq_left rfl, coeff_truncOp_mul_of_lt _ _ _ (by omega : 0 < k),
      monicInv_arLagOp_mul, coeff_one]; simp
  · rw [ite_eq_right hn0]
    by_cases hnk : n < k
    · rw [ite_eq_left hnk, coeff_truncOp_mul_of_lt _ _ _ hnk, monicInv_arLagOp_mul, coeff_one]
      simp [hn0]
    · rw [ite_eq_right hnk]
      by_cases hnkp : n < k + p
      · rw [ite_eq_left hnkp, coeff_mul]
        have hrew :
            (∑ i ∈ Finset.range (n + 1), ((arLagOp p φ).monicInv.truncOp k).coeff t i *
                (arLagOp p φ).coeff (t - (i : ℤ)) (n - i)) =
              -(∑ i ∈ Finset.range (n + 1),
                (if i < k then (arLagOp p φ).monicInv.coeff t i else 0) *
                (if n - i = 0 then 1 else if n - i ≤ p then φ (n - i) (t - (i : ℤ)) else 0)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [coeff_truncOp, coeff_arLagOp]
          by_cases hik : i < k
          · have hne0 : n - i ≠ 0 := by omega
            rw [ite_eq_left hik, ite_eq_right hne0, ite_eq_right hne0]
            by_cases hlep : n - i ≤ p <;> simp [hlep]
          · simp [hik]
        rw [hrew, sum_range_succ_trunc_ite_Icc _ φ p k n t (by omega)]
        refine congrArg (-·) (Finset.sum_bij (fun l _ ↦ l - (n - k))
          (fun l hl ↦ by
            have hl' := Finset.mem_Icc.mp hl
            have hln : l ≤ n := le_trans hl'.2 (min_le_right _ _)
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun l₁ hl₁ l₂ hl₂ heq ↦ by
            have hl1 := Finset.mem_Icc.mp hl₁; have hl2 := Finset.mem_Icc.mp hl₂; omega)
          (fun r hr ↦ by
            have hr' := Finset.mem_Icc.mp hr
            have hrk : r ≤ k := le_trans hr'.2 (min_le_left _ _)
            have hrp : r ≤ p + k - n := le_trans hr'.2 (min_le_right _ _)
            exact ⟨r + (n - k), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun l hl ↦ by
            have hl' := Finset.mem_Icc.mp hl
            have hln : l ≤ n := le_trans hl'.2 (min_le_right _ _)
            have hnlk : n - k ≤ l := by omega
            have hkn : k ≤ n := by omega
            have hlk : l - (n - k) ≤ k := by omega
            exact congrArg₂ (· * ·) (congrArg _ (by omega))
              (congrArg₂ φ (by omega) (by push_cast [hln, hnlk, hkn]; ring))))
      · rw [ite_eq_right hnkp, coeff_mul]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [coeff_truncOp]; split_ifs with hik
          · rw [coeff_arLagOp_of_gt φ _ (by omega : p < n - i), mul_zero]
          · rw [zero_mul]

/-- Finite-horizon MA decomposition identity for
`((arLagOp p φ).monicInv.truncOp k) * maLagOp q θ`. -/
theorem coeff_truncOp_monicInv_arLagOp_mul_maLagOp (p q : ℕ) (φ θ : ℕ → ℤ → R) (t : ℤ)
    (k n : ℕ) :
    ((arLagOp p φ).monicInv.truncOp k * maLagOp q θ).coeff t n =
      if n < k then ((arLagOp p φ).monicInv * maLagOp q θ).coeff t n
      else if n < k + q then
        ∑ l ∈ Finset.Icc (n + 1 - k) (min q n),
          (arLagOp p φ).monicInv.coeff t (n - l) * θ l (t - ((n - l : ℕ) : ℤ))
      else 0 := by
  by_cases hnk : n < k
  · rw [ite_eq_left hnk, coeff_truncOp_mul_of_lt _ _ _ hnk]
  · rw [ite_eq_right hnk]
    by_cases hnkq : n < k + q
    · rw [ite_eq_left hnkq, coeff_mul]
      simpa only [coeff_truncOp, coeff_maLagOp] using
        sum_range_succ_trunc_ite_Icc (arLagOp p φ).monicInv.coeff θ q k n t (by omega)
    · rw [ite_eq_right hnkq, coeff_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [coeff_truncOp]; split_ifs with hik
        · rw [coeff_maLagOp_of_gt θ _ (by omega : q < n - i), mul_zero]
        · rw [zero_mul]
end ARMAInverseIdentities

/-! ### 6. Finite-order action on sequences and `backShift` bridge -/

section FiniteAction
variable {R M : Type*}

/-- Truncated evaluation of a lag operator up to lag `< N` on `x : ℤ → M`. -/
def evalUpTo [AddCommMonoid M] [SMul R M] (N : ℕ) (A : TimeVaryingLagOp R)
    (x : ℤ → M) (t : ℤ) : M :=
  ∑ r ∈ Finset.range N, A.coeff t r • x (t - (r : ℤ))
lemma evalUpTo_apply [AddCommMonoid M] [SMul R M] (N : ℕ) (A : TimeVaryingLagOp R)
    (x : ℤ → M) (t : ℤ) :
    A.evalUpTo N x t = ∑ r ∈ Finset.range N, A.coeff t r • x (t - (r : ℤ)) := rfl

/-- Localized composition associativity for `evalUpTo`. -/
theorem evalUpTo_mul_of_lagBound_at [Semiring R] [AddCommMonoid M] [Module R M]
    (A C : TimeVaryingLagOp R) (x : ℤ → M) (t : ℤ) {Na Nc : ℕ}
    (hA : ∀ r : ℕ, Na ≤ r → A.coeff t r = 0)
    (hC : ∀ i < Na, ∀ j : ℕ, Nc ≤ j → C.coeff (t - (i : ℤ)) j = 0) :
    (A * C).evalUpTo (Na + Nc) x t = A.evalUpTo Na (C.evalUpTo Nc x) t := by
  simp only [evalUpTo_apply, coeff_mul, Finset.sum_smul, Finset.smul_sum, ← smul_smul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ ⟨p.2, p.1 - p.2⟩)
    (fun p hp hne ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩; simp only [Finset.mem_range] at h1 h2
      have hi : p.2 < Na := by by_contra hge; simp [hA p.2 (Nat.not_lt.mp hge)] at hne
      have hj : p.1 - p.2 < Nc := by
        by_contra hge; simp [hC p.2 hi (p.1 - p.2) (Nat.not_lt.mp hge)] at hne
      simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨hi, hj⟩)
    (fun p₁ hp₁ _ p₂ hp₂ _ h ↦ by
      rcases Finset.mem_sigma.mp hp₁ with ⟨h₁a, h₁b⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨h₂a, h₂b⟩
      simp only [Finset.mem_range] at h₁a h₁b h₂a h₂b
      have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
      have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
        simpa only [Sigma.ext_iff, h1, heq_eq_eq, true_and] using h
      exact Sigma.ext (by omega) (heq_of_eq (by omega)))
    (fun q hq hne ↦ by
      rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩; simp only [Finset.mem_range] at h1 h2
      refine ⟨⟨q.1 + q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
        ?_, by simp⟩
      simpa only [Nat.add_sub_cancel_left, Nat.cast_add, sub_add_eq_sub_sub] using hne)
    (fun p hp _ ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩; simp only [Finset.mem_range] at h1 h2
      dsimp only
      rw [show t - (p.1 : ℤ) = t - (p.2 : ℤ) - ((p.1 - p.2 : ℕ) : ℤ) by
        push_cast [show p.2 ≤ p.1 by omega]; ring])

/-- Global composition associativity for `evalUpTo` under uniform lag bounds. -/
theorem evalUpTo_mul_of_hasLagOrderBound [Semiring R] [AddCommMonoid M] [Module R M]
    {A C : TimeVaryingLagOp R} {Na Nc : ℕ} (hA : A.HasLagOrderBound Na)
    (hC : C.HasLagOrderBound Nc) (x : ℤ → M) :
    (A * C).evalUpTo (Na + Nc) x = A.evalUpTo Na (C.evalUpTo Nc x) :=
  funext fun t ↦ evalUpTo_mul_of_lagBound_at A C x t (hA t) fun i _ ↦ hC (t - (i : ℤ))
lemma evalUpTo_arLagOp [Ring R] [AddCommGroup M] [Module R M] (p : ℕ) (φ : ℕ → ℤ → R)
    (y : ℤ → M) (t : ℤ) :
    (arLagOp p φ).evalUpTo (p + 1) y t =
      y t - ∑ m ∈ Finset.Icc 1 p, φ m t • y (t - (m : ℤ)) := by
  rw [evalUpTo_apply, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ p),
    Nat.cast_zero, sub_zero, coeff_arLagOp, ite_eq_left rfl, one_smul,
    show Finset.Ico 1 (p + 1) = Finset.Icc 1 p by ext; simp,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg (y t + ·) (Finset.sum_congr rfl fun m hm ↦ by
    rw [coeff_arLagOp_of_mem_Icc φ t hm, neg_smul])
lemma evalUpTo_maLagOp [Semiring R] [AddCommMonoid M] [Module R M] (q : ℕ) (θ : ℕ → ℤ → R)
    (ε : ℤ → M) (t : ℤ) :
    (maLagOp q θ).evalUpTo (q + 1) ε t =
      ε t + ∑ l ∈ Finset.Icc 1 q, θ l t • ε (t - (l : ℤ)) := by
  rw [evalUpTo_apply, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ q),
    Nat.cast_zero, sub_zero, coeff_maLagOp, ite_eq_left rfl, one_smul,
    show Finset.Ico 1 (q + 1) = Finset.Icc 1 q by ext; simp]
  exact congrArg (ε t + ·) (Finset.sum_congr rfl fun l hl ↦ by
    rw [coeff_maLagOp_of_mem_Icc θ t hl])

/-- Finite-support action of a lag operator on `x : ℤ → M` via `finsum`, guarded by
`IsFiniteLagOp A`. -/
noncomputable def applySeq [AddCommMonoid M] [SMul R M] (A : TimeVaryingLagOp R)
    (x : ℤ → M) (t : ℤ) : M :=
  ∑ᶠ r : ℕ, A.coeff t r • x (t - (r : ℤ))
lemma applySeq_apply [AddCommMonoid M] [SMul R M] (A : TimeVaryingLagOp R) (x : ℤ → M) (t : ℤ) :
    A.applySeq x t = ∑ᶠ r : ℕ, A.coeff t r • x (t - (r : ℤ)) := rfl
lemma applySeq_eq_evalUpTo [Zero R] [AddCommMonoid M] [SMulWithZero R M]
    {A : TimeVaryingLagOp R} {N : ℕ} {t : ℤ}
    (hA : ∀ r : ℕ, N ≤ r → A.coeff t r = 0) (x : ℤ → M) :
    A.applySeq x t = A.evalUpTo N x t := by
  classical
  rw [applySeq_apply, evalUpTo_apply]
  exact finsum_eq_sum_of_support_subset _ fun r hr ↦ Finset.mem_coe.mpr
    (Finset.mem_range.mpr (by
      by_contra hge; apply Function.mem_support.mp hr
      rw [hA r (Nat.not_lt.mp hge), zero_smul]))
private lemma hasFiniteSupport_applySeq_term [Zero R] [AddCommMonoid M] [SMulWithZero R M]
    (A : TimeVaryingLagOp R) [hA : A.IsFiniteLagOp] (x : ℤ → M) (t : ℤ) :
    (fun r : ℕ ↦ A.coeff t r • x (t - (r : ℤ))).HasFiniteSupport := by
  obtain ⟨N, hN⟩ := hA.finite_lag t
  exact Set.Finite.subset (Finset.finite_toSet (Finset.range N)) fun r hr ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge; apply Function.mem_support.mp hr
    rw [hN r (Nat.not_lt.mp hge), zero_smul]
@[simp] lemma applySeq_zero_op [Zero R] [AddCommMonoid M] [SMulWithZero R M]
    (x : ℤ → M) (t : ℤ) : (0 : TimeVaryingLagOp R).applySeq x t = 0 := by
  rw [applySeq_eq_evalUpTo (N := 0) (fun _ _ ↦ rfl), evalUpTo_apply, Finset.range_zero,
    Finset.sum_empty]
@[simp] lemma applySeq_one [Semiring R] [AddCommMonoid M] [Module R M]
    (x : ℤ → M) (t : ℤ) : (1 : TimeVaryingLagOp R).applySeq x t = x t := by
  rw [applySeq_eq_evalUpTo (N := 1) (fun r hr ↦ by simp [show r ≠ 0 by omega]),
    evalUpTo_apply, Finset.sum_eq_single 0] <;> simp
@[simp] lemma applySeq_ofTimeFun [Semiring R] [AddCommMonoid M] [Module R M]
    (f : ℤ → R) (x : ℤ → M) (t : ℤ) : (ofTimeFun f).applySeq x t = f t • x t := by
  rw [applySeq_eq_evalUpTo (N := 1) (fun r hr ↦ by simp [show r ≠ 0 by omega]),
    evalUpTo_apply, Finset.sum_eq_single 0] <;> simp
@[simp] lemma applySeq_lagB_pow [Semiring R] [AddCommMonoid M] [Module R M]
    (k : ℕ) (x : ℤ → M) (t : ℤ) :
    ((lagB : TimeVaryingLagOp R) ^ k).applySeq x t = backShift^[k] x t := by
  rw [applySeq_eq_evalUpTo (N := k + 1) (fun r hr ↦ by simp [show r ≠ k by omega]),
    evalUpTo_apply, Finset.sum_eq_single k]
  · rw [backShift_iterate, coeff_lagB_pow, ite_eq_left rfl, one_smul]
  · intro r _ hr; simp [hr]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
@[simp] lemma applySeq_lagB [Semiring R] [AddCommMonoid M] [Module R M] (x : ℤ → M) :
    (lagB : TimeVaryingLagOp R).applySeq x = backShift x := by
  ext t; simpa only [pow_one, Function.iterate_one] using applySeq_lagB_pow (R := R) 1 x t
lemma applySeq_add [Semiring R] [AddCommMonoid M] [Module R M]
    (A C : TimeVaryingLagOp R) [A.IsFiniteLagOp] [C.IsFiniteLagOp] (x : ℤ → M) :
    (A + C).applySeq x = A.applySeq x + C.applySeq x := by
  ext t; simp only [applySeq_apply, Pi.add_apply, coeff_add, add_smul]
  exact finsum_add_distrib (hasFiniteSupport_applySeq_term A x t)
    (hasFiniteSupport_applySeq_term C x t)
lemma applySeq_neg [Ring R] [AddCommGroup M] [Module R M]
    (A : TimeVaryingLagOp R) [hA : A.IsFiniteLagOp] (x : ℤ → M) :
    (-A).applySeq x = -A.applySeq x := by
  ext t; obtain ⟨N, hN⟩ := hA.finite_lag t
  rw [Pi.neg_apply, applySeq_eq_evalUpTo (N := N) (fun r hr ↦ by simp [hN r hr]),
    applySeq_eq_evalUpTo hN, evalUpTo_apply, evalUpTo_apply]
  simp [coeff_neg, neg_smul, Finset.sum_neg_distrib]
lemma applySeq_sub [Ring R] [AddCommGroup M] [Module R M]
    (A C : TimeVaryingLagOp R) [A.IsFiniteLagOp] [C.IsFiniteLagOp] (x : ℤ → M) :
    (A - C).applySeq x = A.applySeq x - C.applySeq x := by
  rw [sub_eq_add_neg, applySeq_add, applySeq_neg, ← sub_eq_add_neg]
lemma applySeq_smul {S : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [SMulZeroClass S R] [DistribSMul S M] [IsScalarTower S R M]
    (s : S) (A : TimeVaryingLagOp R) [hA : A.IsFiniteLagOp] (x : ℤ → M) :
    (s • A).applySeq x = s • A.applySeq x := by
  ext t; obtain ⟨N, hN⟩ := hA.finite_lag t
  rw [Pi.smul_apply, applySeq_eq_evalUpTo (N := N) (fun r hr ↦ by simp [hN r hr]),
    applySeq_eq_evalUpTo hN, evalUpTo_apply, evalUpTo_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [coeff_smul, smul_assoc]

/-- Action associativity for finite-order skew operators:
`(A * C).applySeq x = A.applySeq (C.applySeq x)`. -/
theorem applySeq_mul [Semiring R] [AddCommMonoid M] [Module R M]
    (A C : TimeVaryingLagOp R) [hA : A.IsFiniteLagOp] [hC : C.IsFiniteLagOp] (x : ℤ → M) :
    (A * C).applySeq x = A.applySeq (C.applySeq x) := by
  ext t; obtain ⟨Na, hNa⟩ := hA.finite_lag t
  choose Nc hNc using fun i : ℕ ↦ hC.finite_lag (t - (i : ℤ))
  let Mc : ℕ := (Finset.range Na).sup Nc
  have hC_unif : ∀ i < Na, ∀ j : ℕ, Mc ≤ j → C.coeff (t - (i : ℤ)) j = 0 := fun i hi j hj ↦
    hNc i j (le_trans (Finset.le_sup (f := Nc) (Finset.mem_range.mpr hi)) hj)
  have hAC_bound : ∀ n : ℕ, Na + Mc ≤ n → (A * C).coeff t n = 0 := fun n hn ↦ by
    rw [coeff_mul]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hlt : i < Na
      · rw [hC_unif i hlt (n - i) (by omega), mul_zero]
      · rw [hNa i (Nat.not_lt.mp hlt), zero_mul]
  rw [applySeq_eq_evalUpTo hAC_bound, applySeq_eq_evalUpTo hNa,
    evalUpTo_mul_of_lagBound_at A C x t hNa hC_unif, evalUpTo_apply, evalUpTo_apply]
  exact Finset.sum_congr rfl fun i hi ↦ congrArg (A.coeff t i • ·)
    (applySeq_eq_evalUpTo (fun j hj ↦ hC_unif i (Finset.mem_range.mp hi) j hj) x).symm
lemma applySeq_arLagOp [Ring R] [AddCommGroup M] [Module R M] (p : ℕ) (φ : ℕ → ℤ → R)
    (y : ℤ → M) (t : ℤ) :
    (arLagOp p φ).applySeq y t = y t - ∑ m ∈ Finset.Icc 1 p, φ m t • y (t - (m : ℤ)) := by
  rw [applySeq_eq_evalUpTo (hasLagOrderBound_arLagOp p φ t), evalUpTo_arLagOp]
lemma applySeq_maLagOp [Semiring R] [AddCommMonoid M] [Module R M] (q : ℕ) (θ : ℕ → ℤ → R)
    (ε : ℤ → M) (t : ℤ) :
    (maLagOp q θ).applySeq ε t = ε t + ∑ l ∈ Finset.Icc 1 q, θ l t • ε (t - (l : ℤ)) := by
  rw [applySeq_eq_evalUpTo (hasLagOrderBound_maLagOp q θ t), evalUpTo_maLagOp]

/-- Condensed TV-ARMA($p, q$) difference equation in terms of `applySeq`. -/
theorem applySeq_tvarma_eq_iff [Ring R] [AddCommGroup M] [Module R M] (p q : ℕ)
    (φ θ : ℕ → ℤ → R) (y drift ε : ℤ → M) (t : ℤ) :
    (arLagOp p φ).applySeq y t = drift t + (maLagOp q θ).applySeq ε t ↔
      y t = drift t + (∑ m ∈ Finset.Icc 1 p, φ m t • y (t - (m : ℤ))) +
        (ε t + ∑ l ∈ Finset.Icc 1 q, θ l t • ε (t - (l : ℤ))) := by
  rw [applySeq_arLagOp, applySeq_maLagOp]
  constructor <;> intro h
  · exact (sub_eq_iff_eq_add.mp h).trans (by abel)
  · rw [sub_eq_iff_eq_add, h]; abel
end FiniteAction

/-! ### 7. Analytic series action, $\ell^1$ closure, and Fubini associativity -/

section AnalyticAction

/-- Infinite-series evaluation of `A : TimeVaryingLagOp ℝ` on `x : ℤ → E`. -/
noncomputable def applySeries {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E]
    (A : TimeVaryingLagOp ℝ) (x : ℤ → E) (t : ℤ) : E :=
  ∑' r : ℕ, A.coeff t r • x (t - (r : ℤ))
lemma applySeries_apply {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E]
    (A : TimeVaryingLagOp ℝ) (x : ℤ → E) (t : ℤ) :
    A.applySeries x t = ∑' r : ℕ, A.coeff t r • x (t - (r : ℤ)) := rfl

/-- Infinite-series evaluation of `A : TimeVaryingLagOp ℝ` on `x : ℤ → ℝ`. -/
noncomputable def applySummable (A : TimeVaryingLagOp ℝ) (x : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑' r : ℕ, A.coeff t r * x (t - (r : ℤ))
lemma applySummable_apply (A : TimeVaryingLagOp ℝ) (x : ℤ → ℝ) (t : ℤ) :
    A.applySummable x t = ∑' r : ℕ, A.coeff t r * x (t - (r : ℤ)) := rfl
lemma applySummable_eq_applySeries (A : TimeVaryingLagOp ℝ) (x : ℤ → ℝ) (t : ℤ) :
    A.applySummable x t = A.applySeries x t := rfl
lemma applySeries_eq_evalUpTo {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {A : TimeVaryingLagOp ℝ} {N : ℕ} {t : ℤ}
    (hA : ∀ r : ℕ, N ≤ r → A.coeff t r = 0) (x : ℤ → E) :
    A.applySeries x t = A.evalUpTo N x t := by
  rw [applySeries_apply, evalUpTo_apply]
  exact tsum_eq_sum fun r hr ↦ by rw [hA r (by rw [Finset.mem_range] at hr; omega), zero_smul]
lemma applySeries_eq_applySeq {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (A : TimeVaryingLagOp ℝ) [hA : A.IsFiniteLagOp] (x : ℤ → E) (t : ℤ) :
    A.applySeries x t = A.applySeq x t := by
  obtain ⟨N, hN⟩ := hA.finite_lag t
  rw [applySeries_eq_evalUpTo hN, applySeq_eq_evalUpTo hN]
@[simp] lemma applySeries_one {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (x : ℤ → E) (t : ℤ) : (1 : TimeVaryingLagOp ℝ).applySeries x t = x t := by
  rw [applySeries_eq_applySeq, applySeq_one]

/-- The formal skew product `A * ofTimeFun φ` sums to `A.applySummable φ t` at time `t`. -/
theorem tsum_coeff_mul_ofTimeFun_eq_applySummable (A : TimeVaryingLagOp ℝ) (φ : ℤ → ℝ) (t : ℤ) :
    (∑' r : ℕ, (A * ofTimeFun φ).coeff t r) = A.applySummable φ t := by
  simp_rw [coeff_mul_ofTimeFun]; rfl
private lemma exists_summable_dom_of_lagBound {C : TimeVaryingLagOp ℝ} {Nc : ℕ}
    (hNc : C.HasLagOrderBound Nc) (hbdd : ∀ r < Nc, ∃ M : ℝ, ∀ s : ℤ, |C.coeff s r| ≤ M) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ s : ℤ, ∀ r : ℕ, |C.coeff s r| ≤ g r := by
  classical
  choose M hM using fun r : ℕ ↦
    if hr : r < Nc then hbdd r hr else ⟨0, fun s ↦ by rw [hNc s r (Nat.not_lt.mp hr), abs_zero]⟩
  refine ⟨fun r ↦ if r < Nc then M r else 0,
    summable_of_ne_finset_zero (s := Finset.range Nc) fun r hr ↦ by
      simp [show ¬ r < Nc by simpa [Finset.mem_range] using hr],
    fun s r ↦ ?_⟩
  by_cases hr : r < Nc
  · simpa only [hr, ↓reduceIte, dite_eq_left hr] using hM r s
  · simpa only [hr, ↓reduceIte] using by rw [hNc s r (Nat.not_lt.mp hr), abs_zero]
private lemma summable_norm_smul_of_l1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {w : ℕ → ℝ} {v : ℕ → E} (hw : Summable fun r ↦ |w r|)
    (hv : ∃ K : ℝ, ∀ r : ℕ, ‖v r‖ ≤ K) : Summable fun r : ℕ ↦ w r • v r := by
  obtain ⟨K, hK⟩ := hv
  refine Summable.of_norm_bounded (hw.mul_right (max K 0)) fun r ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (le_trans (hK r) (le_max_left _ _)) (abs_nonneg _)

/-- Closure of pointwise $\ell^1$ summability under skew multiplication by any operator
uniformly dominated in time by an $\ell^1$ sequence `g`. -/
theorem summable_abs_coeff_mul_of_dominated {A C : TimeVaryingLagOp ℝ} {g : ℕ → ℝ} {t : ℤ}
    (hA : Summable fun i : ℕ ↦ |A.coeff t i|) (hg : Summable g)
    (hC : ∀ s : ℤ, ∀ j : ℕ, |C.coeff s j| ≤ g j) :
    Summable fun n : ℕ ↦ |(A * C).coeff t n| := by
  have hg0 : ∀ j, 0 ≤ g j := fun j ↦ (abs_nonneg _).trans (hC t j)
  have hAnorm : Summable fun i : ℕ ↦ ‖|A.coeff t i|‖ := by
    simp only [Real.norm_eq_abs, abs_abs]; exact hA
  have hgnorm : Summable fun j : ℕ ↦ ‖g j‖ := by
    simp_rw [fun j ↦ Real.norm_of_nonneg (hg0 j)]; exact hg
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (summable_sum_mul_range_of_summable_mul (summable_mul_of_summable_norm hAnorm hgnorm))
  rw [coeff_mul]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _))

/-- Closure of pointwise $\ell^1$ summability under right skew multiplication by a finite-order
operator with uniformly bounded coefficients. -/
theorem summable_abs_coeff_mul_of_lagBound {A C : TimeVaryingLagOp ℝ} {Nc : ℕ} {t : ℤ}
    (hA : Summable fun i : ℕ ↦ |A.coeff t i|) (hNc : C.HasLagOrderBound Nc)
    (hbdd : ∀ r < Nc, ∃ M : ℝ, ∀ s : ℤ, |C.coeff s r| ≤ M) :
    Summable fun n : ℕ ↦ |(A * C).coeff t n| :=
  let ⟨_, hg, hC⟩ := exists_summable_dom_of_lagBound hNc hbdd
  summable_abs_coeff_mul_of_dominated hA hg hC

/-- Absolute summability of `A * maLagOp q θ` whenever `A` is $\ell^1$-summable at `t` and
`θ l` (`1 ≤ l ≤ q`) are uniformly bounded in time. -/
theorem summable_abs_coeff_mul_maLagOp {A : TimeVaryingLagOp ℝ} {q : ℕ} {θ : ℕ → ℤ → ℝ} {t : ℤ}
    (hA : Summable fun i : ℕ ↦ |A.coeff t i|)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∃ M : ℝ, ∀ s : ℤ, |θ l s| ≤ M) :
    Summable fun n : ℕ ↦ |(A * maLagOp q θ).coeff t n| := by
  refine summable_abs_coeff_mul_of_lagBound hA (hasLagOrderBound_maLagOp q θ) fun r hr ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0; exact ⟨1, fun s ↦ by simp⟩
  · have hm : r ∈ Finset.Icc 1 q :=
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, Nat.lt_succ_iff.mp hr⟩
    obtain ⟨M, hM⟩ := hθ r hm
    exact ⟨M, fun s ↦ by rw [coeff_maLagOp_of_mem_Icc θ s hm]; exact hM s⟩

/-- Fubini action associativity in any Banach space `E`. -/
theorem applySeries_mul_of_summable_of_dominated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A C : TimeVaryingLagOp ℝ} {g : ℕ → ℝ} {x : ℤ → E} {t : ℤ}
    (hA : Summable fun i : ℕ ↦ |A.coeff t i|) (hg : Summable g)
    (hC : ∀ s : ℤ, ∀ j : ℕ, |C.coeff s j| ≤ g j) (hx : ∃ K : ℝ, ∀ s : ℤ, ‖x s‖ ≤ K) :
    (Summable fun n : ℕ ↦ (A * C).coeff t n • x (t - (n : ℤ))) ∧
    (∀ i : ℕ, Summable fun j : ℕ ↦ C.coeff (t - (i : ℤ)) j • x ((t - (i : ℤ)) - (j : ℤ))) ∧
    (Summable fun i : ℕ ↦ A.coeff t i • C.applySeries x (t - (i : ℤ))) ∧
    (A * C).applySeries x t = A.applySeries (C.applySeries x) t := by
  obtain ⟨K, hK⟩ := hx
  have hg0 : ∀ j, 0 ≤ g j := fun j ↦ (abs_nonneg _).trans (hC t j)
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  let F : ℕ × ℕ → E := fun p ↦
    A.coeff t p.1 • (C.coeff (t - (p.1 : ℤ)) p.2 • x (t - ((p.1 + p.2 : ℕ) : ℤ)))
  have hAnorm : Summable fun i : ℕ ↦ ‖|A.coeff t i|‖ := by
    simpa only [Real.norm_eq_abs, abs_abs] using hA
  have hgnorm : Summable fun j : ℕ ↦ ‖g j * max K 0‖ := by
    simp_rw [fun j ↦ Real.norm_of_nonneg (mul_nonneg (hg0 j) hK0)]; exact hg.mul_right (max K 0)
  have hF : Summable F :=
    Summable.of_norm_bounded (summable_mul_of_summable_norm hAnorm hgnorm) fun p ↦ by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hC _ _) (le_trans (hK _) (le_max_left _ _)) (norm_nonneg _) (hg0 _))
        (abs_nonneg _)
  have hC_sum : ∀ i : ℕ,
      Summable fun j : ℕ ↦ C.coeff (t - (i : ℤ)) j • x ((t - (i : ℤ)) - (j : ℤ)) := fun i ↦
    Summable.of_norm_bounded (hg.mul_right (max K 0)) fun j ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hC _ _) (le_trans (hK _) (le_max_left _ _)) (norm_nonneg _) (hg0 _)
  have hF_sigma : Summable fun p : Σ n : ℕ, Finset.antidiagonal n ↦ F (p.2 : ℕ × ℕ) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.mpr hF
  have hrow : ∀ n : ℕ, (A * C).coeff t n • x (t - (n : ℤ)) =
      ∑' p : Finset.antidiagonal n, F (p : ℕ × ℕ) := fun n ↦ by
    rw [tsum_fintype (L := .unconditional _),
      Finset.sum_coe_sort (Finset.antidiagonal n) (fun p ↦ F p),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ F (i, j)), coeff_mul,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi ↦ by
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [F, ← smul_smul, Nat.add_sub_cancel' hle]
  have hterm : ∀ i : ℕ, A.coeff t i • C.applySeries x (t - (i : ℤ)) = ∑' j : ℕ, F (i, j) :=
    fun i ↦ by
      rw [applySeries_apply, ← (hC_sum i).tsum_const_smul]
      exact tsum_congr fun j ↦ by dsimp only [F]; congr 3; push_cast; ring
  refine ⟨by simpa only [hrow] using hF_sigma.sigma' fun _ ↦ (hasSum_fintype _).summable,
    hC_sum, by simpa only [hterm] using hF.prod, ?_⟩
  have htsum_diag : (∑' p : ℕ × ℕ, F p) = (A * C).applySeries x t := by
    rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq F]
    change (∑' c : Σ n : ℕ, Finset.antidiagonal n, F (c.2 : ℕ × ℕ)) = _
    rw [hF_sigma.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable, applySeries_apply]
    exact tsum_congr fun n ↦ (hrow n).symm
  have htsum_iter : (∑' p : ℕ × ℕ, F p) = A.applySeries (C.applySeries x) t := by
    rw [hF.tsum_prod' hF.prod_factor, applySeries_apply]
    exact tsum_congr fun i ↦ (hterm i).symm
  exact htsum_diag.symm.trans htsum_iter

/-- Fubini action associativity on bounded real sequences `x : ℤ → ℝ` when `A` is
$\ell^1$-summable at `t` and `C` is finite-order with uniformly bounded coefficients. -/
theorem applySummable_mul_of_summable_of_bdd {A C : TimeVaryingLagOp ℝ} {Nc : ℕ}
    {x : ℤ → ℝ} {t : ℤ} (hA : Summable fun i : ℕ ↦ |A.coeff t i|)
    (hNc : C.HasLagOrderBound Nc) (hbdd : ∀ r : ℕ, ∃ M : ℝ, ∀ s : ℤ, |C.coeff s r| ≤ M)
    (hx : ∃ K : ℝ, ∀ s : ℤ, |x s| ≤ K) :
    (A * C).applySummable x t = A.applySummable (C.applySummable x) t := by
  obtain ⟨_, hg, hC⟩ := exists_summable_dom_of_lagBound hNc fun r _ ↦ hbdd r
  have hC_fun : C.applySummable x = C.applySeries x := rfl
  rw [applySummable_eq_applySeries, applySummable_eq_applySeries, hC_fun]
  exact (applySeries_mul_of_summable_of_dominated hA hg hC
    (by simpa [Real.norm_eq_abs] using hx)).2.2.2

/-- Left-multiplication of an arbitrary summable series `C.applySeries x` by a finite-order
operator `A`. -/
theorem applySeries_mul_of_lagBound_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A C : TimeVaryingLagOp ℝ} {x : ℤ → E} {t : ℤ} {Na : ℕ}
    (hA : ∀ r : ℕ, Na ≤ r → A.coeff t r = 0)
    (hxC : ∀ i < Na, Summable fun j : ℕ ↦ C.coeff (t - (i : ℤ)) j • x ((t - (i : ℤ)) - (j : ℤ))) :
    (Summable fun n : ℕ ↦ (A * C).coeff t n • x (t - (n : ℤ))) ∧
    (A * C).applySeries x t = A.evalUpTo Na (C.applySeries x) t := by
  let g : ℕ → ℕ → E := fun i n ↦
    if i ≤ n then A.coeff t i • (C.coeff (t - (i : ℤ)) (n - i) • x (t - (n : ℤ))) else 0
  have hg_shift : ∀ i j : ℕ,
      g i (j + i) = A.coeff t i • (C.coeff (t - (i : ℤ)) j • x ((t - (i : ℤ)) - (j : ℤ))) :=
    fun i j ↦ by
      simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]; congr 3; push_cast; ring
  have hg_sum : ∀ i ∈ Finset.range Na, Summable (g i) := fun i hi ↦ by
    rw [← summable_nat_add_iff i]
    simpa only [hg_shift] using (hxC i (Finset.mem_range.mp hi)).const_smul (A.coeff t i)
  have hg_tsum : ∀ i ∈ Finset.range Na,
      (∑' n : ℕ, g i n) = A.coeff t i • C.applySeries x (t - (i : ℤ)) := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    have hsplit := ((summable_nat_add_iff i).mpr (hg_sum i hi)).hasSum.sum_range_add.tsum_eq
    have hzero : ∑ n ∈ Finset.range i, g i n = 0 := Finset.sum_eq_zero fun n hn ↦ by
      simp only [g, show ¬ i ≤ n by rw [Finset.mem_range] at hn; omega, ↓reduceIte]
    rw [hsplit, hzero, zero_add, applySeries_apply, ← (hxC i hi').tsum_const_smul]
    exact tsum_congr (hg_shift i)
  have hinner : ∀ n : ℕ,
      (∑ i ∈ Finset.range Na, g i n) = (A * C).coeff t n • x (t - (n : ℤ)) := fun n ↦ by
    rw [coeff_mul, Finset.sum_smul]
    have hflt : (∑ i ∈ Finset.range Na, g i n) =
        ∑ i ∈ (Finset.range Na).filter (· ∈ Finset.range (n + 1)),
          (A.coeff t i * C.coeff (t - (i : ℤ)) (n - i)) • x (t - (n : ℤ)) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [g, Finset.mem_range, Nat.lt_succ_iff, smul_smul]
    rw [hflt]
    exact Finset.sum_subset (fun i hi ↦ (Finset.mem_filter.mp hi).2) fun i hi hnot ↦ by
      have hge : Na ≤ i := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.not_le.mp hlt), hi⟩)
      rw [hA i hge, zero_mul, zero_smul]
  refine ⟨by simpa only [hinner] using summable_sum hg_sum, ?_⟩
  rw [applySeries_apply, evalUpTo_apply, tsum_congr fun n ↦ (hinner n).symm,
    Summable.tsum_finsetSum hg_sum]
  exact Finset.sum_congr rfl hg_tsum
/-- Real-valued specialization of `applySeries_mul_of_lagBound_left`. -/
theorem applySummable_mul_of_lagBound_left {A C : TimeVaryingLagOp ℝ} {x : ℤ → ℝ} {t : ℤ}
    {Na : ℕ} (hA : ∀ r : ℕ, Na ≤ r → A.coeff t r = 0)
    (hxC : ∀ i < Na, Summable fun j : ℕ ↦ C.coeff (t - (i : ℤ)) j * x ((t - (i : ℤ)) - (j : ℤ))) :
    (Summable fun n : ℕ ↦ (A * C).coeff t n * x (t - (n : ℤ))) ∧
    (A * C).applySummable x t = A.evalUpTo Na (C.applySummable x) t :=
  applySeries_mul_of_lagBound_left hA hxC
/-- Existence of a Wold–Cramér solution to
`(arLagOp p φ).applySeq y t = drift t + (maLagOp q θ).applySeq ε t`
under pointwise $\ell^1$ summability of `(arLagOp p φ).monicInv`. -/
theorem applySeq_arLagOp_woldCramer {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) {drift ε : ℤ → E}
    (hΞ : ∀ t : ℤ, Summable fun r : ℕ ↦ |(arLagOp p φ).monicInv.coeff t r|)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∃ M : ℝ, ∀ s : ℤ, |θ l s| ≤ M)
    (hdrift : ∃ Kd : ℝ, ∀ s : ℤ, ‖drift s‖ ≤ Kd)
    (hε : ∃ Kε : ℝ, ∀ s : ℤ, ‖ε s‖ ≤ Kε) (t : ℤ) :
    let Ξ := (arLagOp p φ).monicInv
    let y : ℤ → E := fun s ↦ Ξ.applySeries drift s + (Ξ * maLagOp q θ).applySeries ε s
    (arLagOp p φ).applySeq y t = drift t + (maLagOp q θ).applySeq ε t := by
  intro Ξ y
  have h1 := (applySeries_mul_of_lagBound_left (hasLagOrderBound_arLagOp p φ t) fun i _ ↦
    summable_norm_smul_of_l1 (hΞ (t - (i : ℤ)))
      (let ⟨Kd, hKd⟩ := hdrift; ⟨Kd, fun r ↦ hKd _⟩)).2
  have h2 := (applySeries_mul_of_lagBound_left (hasLagOrderBound_arLagOp p φ t) fun i _ ↦
    summable_norm_smul_of_l1 (summable_abs_coeff_mul_maLagOp (hΞ (t - (i : ℤ))) hθ)
      (let ⟨Kε, hKε⟩ := hε; ⟨Kε, fun r ↦ hKε _⟩)).2
  rw [arLagOp_mul_monicInv] at h1
  rw [← mul_assoc, arLagOp_mul_monicInv, one_mul] at h2
  rw [applySeq_eq_evalUpTo (hasLagOrderBound_arLagOp p φ t)]
  simp only [y, evalUpTo_apply, smul_add, Finset.sum_add_distrib]
  rw [← evalUpTo_apply, ← evalUpTo_apply, ← h1, ← h2, applySeries_one,
    applySeries_eq_applySeq (maLagOp q θ) ε t]
private lemma exists_summable_dom_of_Icc {A : TimeVaryingLagOp ℝ} {p : ℕ}
    (hA : A.HasLagOrderBound (p + 1)) (h0 : ∀ s : ℤ, |A.coeff s 0| ≤ 1)
    (hIcc : ∀ m ∈ Finset.Icc 1 p, ∃ M : ℝ, ∀ s : ℤ, |A.coeff s m| ≤ M) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ s : ℤ, ∀ r : ℕ, |A.coeff s r| ≤ g r := by
  refine exists_summable_dom_of_lagBound hA fun r hr ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0; exact ⟨1, h0⟩
  · exact hIcc r (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, Nat.lt_succ_iff.mp hr⟩)
/-- Uniqueness of norm-bounded solutions to the condensed TV-ARMA equation under pointwise
$\ell^1$ summability of `(arLagOp p φ).monicInv` and bounded AR/MA coefficients. -/
theorem eq_applySeries_woldCramer_of_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) {y drift ε : ℤ → E}
    (hΞ : ∀ t : ℤ, Summable fun r : ℕ ↦ |(arLagOp p φ).monicInv.coeff t r|)
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∃ M : ℝ, ∀ s : ℤ, |φ m s| ≤ M)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∃ M : ℝ, ∀ s : ℤ, |θ l s| ≤ M)
    (hy : ∃ Ky : ℝ, ∀ s : ℤ, ‖y s‖ ≤ Ky) (hdrift : ∃ Kd : ℝ, ∀ s : ℤ, ‖drift s‖ ≤ Kd)
    (hε : ∃ Kε : ℝ, ∀ s : ℤ, ‖ε s‖ ≤ Kε)
    (hsol : ∀ s : ℤ, (arLagOp p φ).applySeq y s = drift s + (maLagOp q θ).applySeq ε s)
    (t : ℤ) :
    let Ξ := (arLagOp p φ).monicInv
    y t = Ξ.applySeries drift t + (Ξ * maLagOp q θ).applySeries ε t := by
  intro Ξ
  obtain ⟨gΦ, hgΦ, hΦ_le⟩ := exists_summable_dom_of_Icc (hasLagOrderBound_arLagOp p φ)
    (fun s ↦ by simp) fun m hm ↦ let ⟨M, hM⟩ := hφ m hm
      ⟨M, fun s ↦ by rw [coeff_arLagOp_of_mem_Icc φ s hm, abs_neg]; exact hM s⟩
  obtain ⟨gΘ, hgΘ, hΘ_le⟩ := exists_summable_dom_of_Icc (hasLagOrderBound_maLagOp q θ)
    (fun s ↦ by simp) fun l hl ↦
      let ⟨M, hM⟩ := hθ l hl; ⟨M, fun s ↦ by rw [coeff_maLagOp_of_mem_Icc θ s hl]; exact hM s⟩
  have hΦ_assoc := applySeries_mul_of_summable_of_dominated (hΞ t) hgΦ hΦ_le hy
  have hΘ_assoc := applySeries_mul_of_summable_of_dominated (hΞ t) hgΘ hΘ_le hε
  have hdrift_sum : Summable fun r : ℕ ↦ Ξ.coeff t r • drift (t - (r : ℤ)) :=
    summable_norm_smul_of_l1 (hΞ t) (let ⟨Kd, hKd⟩ := hdrift; ⟨Kd, fun r ↦ hKd _⟩)
  have hΘ_seq_sum :
      Summable fun r : ℕ ↦ Ξ.coeff t r • (maLagOp q θ).applySeq ε (t - (r : ℤ)) := by
    simpa only [applySeries_eq_applySeq (maLagOp q θ) ε] using hΘ_assoc.2.2.1
  have hΦ_fun : (arLagOp p φ).applySeries y = (arLagOp p φ).applySeq y :=
    funext fun s ↦ applySeries_eq_applySeq (arLagOp p φ) y s
  have hΘ_fun : (maLagOp q θ).applySeq ε = (maLagOp q θ).applySeries ε :=
    funext fun s ↦ (applySeries_eq_applySeq (maLagOp q θ) ε s).symm
  calc y t = (1 : TimeVaryingLagOp ℝ).applySeries y t := (applySeries_one y t).symm
    _ = (Ξ * arLagOp p φ).applySeries y t := by rw [monicInv_arLagOp_mul]
    _ = Ξ.applySeries ((arLagOp p φ).applySeries y) t := hΦ_assoc.2.2.2
    _ = Ξ.applySeries ((arLagOp p φ).applySeq y) t := by rw [hΦ_fun]
    _ = Ξ.applySeries (fun s ↦ drift s + (maLagOp q θ).applySeq ε s) t := by
          simp_rw [applySeries_apply, hsol]
    _ = Ξ.applySeries drift t + Ξ.applySeries ((maLagOp q θ).applySeq ε) t := by
          simp only [applySeries_apply, smul_add]; exact hdrift_sum.tsum_add hΘ_seq_sum
    _ = Ξ.applySeries drift t + (Ξ * maLagOp q θ).applySeries ε t := by
          rw [hΘ_fun, ← hΘ_assoc.2.2.2]
end AnalyticAction

/-! ### 8. Concrete nontrivial TV-AR(1), TV-AR(2), and ARMA(1,1) witnesses -/

section Witnesses
/-- Closed-form inverse coefficients of a time-varying AR(1) operator `arLagOp 1 (fun _ ↦ a)`. -/
theorem coeff_monicInv_ar1 {R : Type*} [CommRing R] (a : ℤ → R) (t : ℤ) (n : ℕ) :
    (arLagOp 1 (fun _ ↦ a)).monicInv.coeff t n = ∏ k ∈ Finset.range n, a (t - (k : ℤ)) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [coeff_monicInv_arLagOp_succ, show min 1 (n + 1) = 1 by omega,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, Nat.add_sub_cancel,
      Nat.cast_one, ih (t - 1), Finset.prod_range_succ', mul_comm (a t)]
    simp only [Nat.cast_zero, sub_zero]
    exact congrArg (· * a t) (Finset.prod_congr rfl fun k _ ↦ congrArg a (by push_cast; ring))
/-- Geometric absolute summability witness for a uniformly contractive TV-AR(1) operator. -/
theorem summable_abs_coeff_monicInv_ar1_of_bound {a : ℤ → ℝ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : ∀ s : ℤ, |a s| ≤ ρ) (t : ℤ) :
    Summable fun n : ℕ ↦ |(arLagOp 1 (fun _ ↦ a)).monicInv.coeff t n| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one hρ0 hρ1)
  rw [coeff_monicInv_ar1, Finset.abs_prod]
  exact le_trans (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ha (t - (k : ℤ)))
    (by simp [Finset.prod_const, Finset.card_range])
/-- Exact lag-2 coefficient of a time-varying AR(2) inverse. -/
theorem coeff_monicInv_ar2_two {R : Type*} [Ring R] (φ : ℕ → ℤ → R) (t : ℤ) :
    (arLagOp 2 φ).monicInv.coeff t 2 = φ 1 t * φ 1 (t - 1) + φ 2 t := by
  have h1 : (arLagOp 2 φ).monicInv.coeff (t - 1) 1 = φ 1 (t - 1) := by
    rw [coeff_monicInv_arLagOp_succ, show min 2 1 = 1 by omega,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, Nat.sub_self,
      coeff_monicInv_zero, mul_one]
  rw [coeff_monicInv_arLagOp_succ, show min 2 2 = 2 by omega,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    show (2 : ℕ) - 1 = 1 by rfl, Nat.cast_one, h1, Nat.sub_self,
    coeff_monicInv_zero, mul_one]
/-- Exact agreement between `TimeVaryingLagOp` rational skew inversion and `armaTransferSeries`
on a 1D ARMA(1,1) model. -/
theorem ofPowerSeries_armaTransferSeries_arma11 (a b : ℝ) :
    ofPowerSeries (armaTransferSeries (1 - Polynomial.C a * Polynomial.X)
      (1 - Polynomial.C b * Polynomial.X)) =
      (arLagOp 1 (fun _ _ ↦ a)).monicInv * maLagOp 1 (fun _ _ ↦ -b) := by
  let C : Polynomial ℝ := 1 - Polynomial.C a * Polynomial.X
  let D : Polynomial ℝ := 1 - Polynomial.C b * Polynomial.X
  have hC0 : C.coeff 0 ≠ 0 := by simp [C]
  have hC_op : ofPowerSeries (C : PowerSeries ℝ) = arLagOp 1 (fun _ _ ↦ a) := by
    simpa [C] using ofPowerSeries_arPoly 1 (fun _ ↦ a)
  have hD_op : ofPowerSeries (D : PowerSeries ℝ) = maLagOp 1 (fun _ _ ↦ -b) := by
    simpa [D, sub_eq_add_neg, Polynomial.C_neg] using ofPowerSeries_maPoly 1 (fun _ ↦ -b)
  have hmul : arLagOp 1 (fun _ _ ↦ a) * ofPowerSeries (armaTransferSeries C D) =
      maLagOp 1 (fun _ _ ↦ -b) := by
    rw [← hC_op, ← hD_op, ← ofPowerSeriesRingHom_apply, ← ofPowerSeriesRingHom_apply,
      ← ofPowerSeriesRingHom_apply, ← map_mul, coe_mul_armaTransferSeries hC0 D]
  calc ofPowerSeries (armaTransferSeries C D)
      = 1 * ofPowerSeries (armaTransferSeries C D) := (one_mul _).symm
    _ = ((arLagOp 1 (fun _ _ ↦ a)).monicInv * arLagOp 1 (fun _ _ ↦ a)) *
          ofPowerSeries (armaTransferSeries C D) := by rw [monicInv_arLagOp_mul]
    _ = (arLagOp 1 (fun _ _ ↦ a)).monicInv *
          (arLagOp 1 (fun _ _ ↦ a) * ofPowerSeries (armaTransferSeries C D)) := mul_assoc _ _ _
    _ = (arLagOp 1 (fun _ _ ↦ a)).monicInv * maLagOp 1 (fun _ _ ↦ -b) := by rw [hmul]
end Witnesses

end TimeVaryingLagOp

end Papers.arxiv_2110_06168
