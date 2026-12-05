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
public import TauCeti.Algebra.Octonion.Basic

/-!
# Split Complex Octonion Witnesses for `arXiv:2105.00955`

This module equips Zorn's split octonion algebra `TauCeti.Octonion ℂ` with the conjugate-transpose
involution `⟨a, b, v, w⟩* = ⟨star a, star b, star w, star v⟩`, establishes its `StarRing` and
`StarModule ℂ` structures, proves primeness (`IsPrimeNonAssocRing`) and the standing idempotent
annihilator conditions (`HasIdempAnnihilatorProp`) for `octonionIdemp = ⟨1, 0, 0, 0⟩`, and
exhibits concrete non-associativity, nonzero additive $*$-derivation, and non-derivation
separation witnesses.
-/

namespace Papers.arxiv_2105_00955

public section

open Matrix

/-! ### 1. Conjugate-transpose $*$-algebra structure on `TauCeti.Octonion ℂ` -/

/-- Conjugate-transpose involution `⟨a, b, v, w⟩* = ⟨star a, star b, star w, star v⟩` on Zorn's
split complex octonions. -/
scoped instance instStarOctonionComplex : Star (TauCeti.Octonion ℂ) where
  star x := ⟨star x.a, star x.b, star x.w, star x.v⟩

/-- Top-left scalar entry of `star x` in `TauCeti.Octonion ℂ`. -/
theorem star_octonion_a (x : TauCeti.Octonion ℂ) : (star x).a = star x.a := rfl

/-- Bottom-right scalar entry of `star x` in `TauCeti.Octonion ℂ`. -/
theorem star_octonion_b (x : TauCeti.Octonion ℂ) : (star x).b = star x.b := rfl

/-- Top-right vector entry of `star x` in `TauCeti.Octonion ℂ`. -/
theorem star_octonion_v (x : TauCeti.Octonion ℂ) : (star x).v = star x.w := rfl

/-- Bottom-left vector entry of `star x` in `TauCeti.Octonion ℂ`. -/
theorem star_octonion_w (x : TauCeti.Octonion ℂ) : (star x).w = star x.v := rfl

attribute [local simp] star_octonion_a star_octonion_b star_octonion_v star_octonion_w

private lemma star_crossProduct (v w : Fin 3 → ℂ) :
    star (v ⨯₃ w) = star v ⨯₃ star w := by
  ext i
  fin_cases i <;> simp [cross_apply]

private lemma star_dotProduct_comm (v w : Fin 3 → ℂ) :
    star (v ⬝ᵥ w) = star w ⬝ᵥ star v := by
  simp [dotProduct, star_sum, mul_comm]

/-- Involutivity of the conjugate-transpose operation on `TauCeti.Octonion ℂ`. -/
scoped instance instInvolutiveStarOctonionComplex : InvolutiveStar (TauCeti.Octonion ℂ) where
  star_involutive x := by
    ext <;> simp

/-- Additivity of the conjugate-transpose involution on `TauCeti.Octonion ℂ`. -/
scoped instance instStarAddMonoidOctonionComplex : StarAddMonoid (TauCeti.Octonion ℂ) where
  star_add x y := by
    ext <;> simp

/-- Conjugate-transpose `StarRing` instance on `TauCeti.Octonion ℂ`. -/
scoped instance instStarRingOctonionComplex : StarRing (TauCeti.Octonion ℂ) where
  star_add x y := by
    refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp
  star_mul x y := by
    refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
    · simp [star_dotProduct_comm, mul_comm]
    · simp [star_dotProduct_comm, mul_comm]
    · simp [star_crossProduct, sub_eq_add_neg]
    · simp [star_crossProduct, sub_eq_add_neg]

/-- Conjugate-linearity of `star` over `ℂ` on `TauCeti.Octonion ℂ`. -/
scoped instance instStarModuleOctonionComplex : StarModule ℂ (TauCeti.Octonion ℂ) where
  star_smul c x := by
    refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp

/-! ### 2. Symmetric nontrivial idempotent `octonionIdemp` -/

/-- The diagonal Peirce idempotent `e = ⟨1, 0, 0, 0⟩` in `TauCeti.Octonion ℂ`. -/
@[expose]
def octonionIdemp : TauCeti.Octonion ℂ := ⟨1, 0, 0, 0⟩

/-- Definitional formula for `octonionIdemp`. -/
theorem octonionIdemp_def : octonionIdemp = ⟨1, 0, 0, 0⟩ := rfl

/-- `octonionIdemp` is idempotent: `e * e = e`. -/
theorem isIdempotentElem_octonionIdemp : IsIdempotentElem octonionIdemp := by
  rw [IsIdempotentElem]
  refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [octonionIdemp]

/-- `octonionIdemp` is self-adjoint under the conjugate-transpose involution. -/
theorem star_octonionIdemp : star octonionIdemp = octonionIdemp := by
  refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [octonionIdemp]

/-- `octonionIdemp` is nonzero. -/
theorem octonionIdemp_ne_zero : octonionIdemp ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TauCeti.Octonion.a h)

/-- `octonionIdemp` is distinct from the identity `1`. -/
theorem octonionIdemp_ne_one : octonionIdemp ≠ 1 := by
  intro h
  exact zero_ne_one (congrArg TauCeti.Octonion.b h)

/-! ### 3. Primeness and idempotent annihilator properties of `TauCeti.Octonion ℂ` -/

private lemma vec3_eq_zero_of_dot_single {v : Fin 3 → ℂ}
    (h : ∀ i : Fin 3, (Pi.single i (1 : ℂ) : Fin 3 → ℂ) ⬝ᵥ v = 0) : v = 0 := by
  ext i
  simpa using h i

private lemma vec3_eq_zero_of_dot_forall {v : Fin 3 → ℂ}
    (h : ∀ u : Fin 3 → ℂ, u ⬝ᵥ v = 0) : v = 0 :=
  vec3_eq_zero_of_dot_single (fun i ↦ h (Pi.single i 1))

private lemma prime_case_a_ne_zero {p q : TauCeti.Octonion ℂ}
    (h : ∀ x : TauCeti.Octonion ℂ, (p * x) * q = 0) (hpa : p.a ≠ 0) : q = 0 := by
  have hqa : q.a = 0 := by
    have h1 := congrArg TauCeti.Octonion.a (h ⟨1, 0, 0, 0⟩)
    simp at h1
    exact h1.resolve_left hpa
  have hqw : q.w = 0 := by
    ext i
    have h1 := congrArg TauCeti.Octonion.a (h ⟨0, 0, Pi.single i 1, 0⟩)
    simp [smul_dotProduct] at h1
    exact h1.resolve_left hpa
  have hqv : q.v = 0 := by
    have h1 := congrArg TauCeti.Octonion.v (h ⟨1, 0, 0, 0⟩)
    simp [hqw] at h1
    exact h1.resolve_left hpa
  have hqb : q.b = 0 := by
    have h1 := congrArg TauCeti.Octonion.v (h ⟨0, 0, Pi.single 0 1, 0⟩)
    simp [hqv, hqw] at h1
    exact h1.resolve_right hpa
  exact TauCeti.Octonion.ext hqa hqb hqv hqw

private lemma prime_case_b_ne_zero {p q : TauCeti.Octonion ℂ}
    (h : ∀ x : TauCeti.Octonion ℂ, (p * x) * q = 0) (hpb : p.b ≠ 0) : q = 0 := by
  have hqb : q.b = 0 := by
    have h1 := congrArg TauCeti.Octonion.b (h ⟨0, 1, 0, 0⟩)
    simp at h1
    exact h1.resolve_left hpb
  have hqv : q.v = 0 := by
    ext i
    have h1 := congrArg TauCeti.Octonion.b (h ⟨0, 0, 0, Pi.single i 1⟩)
    simp [smul_dotProduct] at h1
    exact h1.resolve_left hpb
  have hqw : q.w = 0 := by
    have h1 := congrArg TauCeti.Octonion.w (h ⟨0, 1, 0, 0⟩)
    simp [hqv] at h1
    exact h1.resolve_left hpb
  have hqa : q.a = 0 := by
    have h1 := congrArg TauCeti.Octonion.w (h ⟨0, 0, 0, Pi.single 0 1⟩)
    simp [hqv, hqw] at h1
    exact h1.resolve_right hpb
  exact TauCeti.Octonion.ext hqa hqb hqv hqw

private lemma prime_case_v_ne_zero {p q : TauCeti.Octonion ℂ}
    (h : ∀ x : TauCeti.Octonion ℂ, (p * x) * q = 0)
    (hpa : p.a = 0) (hpb : p.b = 0) (hpv : p.v ≠ 0) : q = 0 := by
  have hqb : q.b = 0 := by
    have h1 := congrArg TauCeti.Octonion.v (h ⟨0, 1, 0, 0⟩)
    simp [hpb] at h1
    exact h1.resolve_right hpv
  have hqv : q.v = 0 := by
    by_contra hqv0
    have hdot : ∀ u : Fin 3 → ℂ, u ⬝ᵥ p.v = 0 := by
      intro u
      have h1 := congrArg TauCeti.Octonion.v (h ⟨0, 0, 0, u⟩)
      simp [hpa, hpb, hqb, dotProduct_comm p.v u] at h1
      exact h1.resolve_right hqv0
    exact hpv (vec3_eq_zero_of_dot_forall hdot)
  have hpv_dot_qw : p.v ⬝ᵥ q.w = 0 := by
    have h1 := congrArg TauCeti.Octonion.a (h ⟨0, 1, 0, 0⟩)
    simpa using h1
  have hqw : q.w = 0 := by
    refine vec3_eq_zero_of_dot_forall fun u ↦ ?_
    have h1 := congrArg TauCeti.Octonion.v (h ⟨0, 0, u, 0⟩)
    simp [hpa, hqb, cross_cross_eq_smul_sub_smul, hpv_dot_qw] at h1
    exact h1.resolve_right hpv
  have hqa : q.a = 0 := by
    by_contra hqa0
    have hdot : ∀ u : Fin 3 → ℂ, u ⬝ᵥ p.v = 0 := by
      intro u
      have h1 := congrArg TauCeti.Octonion.a (h ⟨0, 0, 0, u⟩)
      simp [hpa, hqw, dotProduct_comm p.v u] at h1
      exact h1.resolve_right hqa0
    exact hpv (vec3_eq_zero_of_dot_forall hdot)
  exact TauCeti.Octonion.ext hqa hqb hqv hqw

private lemma prime_case_w_ne_zero {p q : TauCeti.Octonion ℂ}
    (h : ∀ x : TauCeti.Octonion ℂ, (p * x) * q = 0)
    (hpa : p.a = 0) (hpb : p.b = 0) (hpw : p.w ≠ 0) : q = 0 := by
  have hqa : q.a = 0 := by
    have h1 := congrArg TauCeti.Octonion.w (h ⟨1, 0, 0, 0⟩)
    simp [hpa] at h1
    exact h1.resolve_right hpw
  have hqw : q.w = 0 := by
    by_contra hqw0
    have hdot : ∀ u : Fin 3 → ℂ, u ⬝ᵥ p.w = 0 := by
      intro u
      have h1 := congrArg TauCeti.Octonion.w (h ⟨0, 0, u, 0⟩)
      simp [hpa, hpb, hqa, dotProduct_comm p.w u] at h1
      exact h1.resolve_right hqw0
    exact hpw (vec3_eq_zero_of_dot_forall hdot)
  have hpw_dot_qv : p.w ⬝ᵥ q.v = 0 := by
    have h1 := congrArg TauCeti.Octonion.b (h ⟨1, 0, 0, 0⟩)
    simpa using h1
  have hqv : q.v = 0 := by
    refine vec3_eq_zero_of_dot_forall fun u ↦ ?_
    have h1 := congrArg TauCeti.Octonion.w (h ⟨0, 0, 0, u⟩)
    simp [hpb, hqa, cross_cross_eq_smul_sub_smul, hpw_dot_qv] at h1
    exact h1.resolve_right hpw
  have hqb : q.b = 0 := by
    by_contra hqb0
    have hdot : ∀ u : Fin 3 → ℂ, u ⬝ᵥ p.w = 0 := by
      intro u
      have h1 := congrArg TauCeti.Octonion.b (h ⟨0, 0, u, 0⟩)
      simp [hpb, hqv, dotProduct_comm p.w u] at h1
      exact h1.resolve_right hqb0
    exact hpw (vec3_eq_zero_of_dot_forall hdot)
  exact TauCeti.Octonion.ext hqa hqb hqv hqw

/-- Zorn's split complex octonion algebra `TauCeti.Octonion ℂ` is prime (`p A q = 0` implies
`p = 0` or `q = 0`). -/
theorem isPrimeNonAssocRing_octonionComplex : IsPrimeNonAssocRing (TauCeti.Octonion ℂ) := by
  intro p q h
  by_cases hp : p = 0
  · exact Or.inl hp
  · refine Or.inr ?_
    by_cases hpa : p.a ≠ 0
    · exact prime_case_a_ne_zero h hpa
    · push Not at hpa
      by_cases hpb : p.b ≠ 0
      · exact prime_case_b_ne_zero h hpb
      · push Not at hpb
        by_cases hpv : p.v ≠ 0
        · exact prime_case_v_ne_zero h hpa hpb hpv
        · push Not at hpv
          have hpw : p.w ≠ 0 := by
            intro hpw0
            exact hp (TauCeti.Octonion.ext hpa hpb hpv hpw0)
          exact prime_case_w_ne_zero h hpa hpb hpw

/-- `TauCeti.Octonion ℂ` with `octonionIdemp` satisfies the standing annihilator hypotheses
$(\spadesuit)$ and $(\clubsuit)$. -/
theorem hasIdempAnnihilatorProp_octonionIdemp :
    HasIdempAnnihilatorProp (TauCeti.Octonion ℂ) octonionIdemp :=
  HasIdempAnnihilatorProp.of_isPrime isPrimeNonAssocRing_octonionComplex
    octonionIdemp_ne_zero octonionIdemp_ne_one

/-! ### 4. Non-associativity, nonzero additive $*$-derivation, and separation witnesses -/

/-- `TauCeti.Octonion ℂ` is non-associative: there exist `a, b, c` with
`(a * b) * c ≠ a * (b * c)`. -/
theorem exists_not_mul_assoc_octonionComplex :
    ∃ a b c : TauCeti.Octonion ℂ, (a * b) * c ≠ a * (b * c) := by
  refine ⟨⟨0, 0, ![1, 0, 0], 0⟩, ⟨0, 0, 0, ![1, 0, 0]⟩, ⟨0, 0, ![0, 1, 0], 0⟩, fun h ↦ ?_⟩
  have h1 := congrArg (fun w : TauCeti.Octonion ℂ ↦ w.v 1) h
  simp only [TauCeti.Octonion.mul_v, TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b,
    TauCeti.Octonion.mul_w, mul_zero, Matrix.dotProduct_cons, Matrix.head_cons,
    Matrix.tail_cons, Matrix.dotProduct_of_isEmpty, mul_one, add_zero, zero_add,
    one_smul, zero_smul, smul_zero, Pi.zero_apply, LinearMap.zero_apply, map_zero,
    sub_zero, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  exact one_ne_zero h1

/-- Self-adjoint off-diagonal parameter `z₀ + z₀*` with `z₀ = ⟨0, 0, ![1, 0, 0], ![0, 1, 0]⟩`. -/
@[expose]
def octonionWitnessParam : TauCeti.Octonion ℂ :=
  (⟨0, 0, ![1, 0, 0], ![0, 1, 0]⟩ : TauCeti.Octonion ℂ) +
    star (⟨0, 0, ![1, 0, 0], ![0, 1, 0]⟩ : TauCeti.Octonion ℂ)

/-- Definitional formula for `octonionWitnessParam`. -/
theorem octonionWitnessParam_def :
    octonionWitnessParam =
      (⟨0, 0, ![1, 0, 0], ![0, 1, 0]⟩ : TauCeti.Octonion ℂ) +
        star (⟨0, 0, ![1, 0, 0], ![0, 1, 0]⟩ : TauCeti.Octonion ℂ) := rfl

private lemma star_octonionWitnessParam : star octonionWitnessParam = octonionWitnessParam := by
  simp only [octonionWitnessParam, star_add, star_star, add_comm]

/-- Schafer's inner derivation `altInnerDeriv octonionIdemp octonionWitnessParam` on
`TauCeti.Octonion ℂ`. -/
@[expose]
def octonionWitnessDeriv : TauCeti.Octonion ℂ → TauCeti.Octonion ℂ :=
  NonAssocRing.altInnerDeriv octonionIdemp octonionWitnessParam

/-- Definitional formula for `octonionWitnessDeriv`. -/
theorem octonionWitnessDeriv_def (a : TauCeti.Octonion ℂ) :
    octonionWitnessDeriv a =
      NonAssocRing.altInnerDeriv octonionIdemp octonionWitnessParam a := rfl

/-- `octonionWitnessDeriv` is nonzero (`octonionWitnessDeriv octonionIdemp ≠ 0`). -/
theorem octonionWitnessDeriv_ne_zero : octonionWitnessDeriv ≠ 0 := by
  intro h
  have hw := congrArg (fun x : TauCeti.Octonion ℂ ↦ x.w 0)
    (congrFun h octonionIdemp)
  simp [octonionWitnessDeriv, NonAssocRing.altInnerDeriv_apply, octonionIdemp,
    octonionWitnessParam, cross_apply, Matrix.vecHead] at hw

/-- `octonionWitnessDeriv` is an additive $*$-derivation on `TauCeti.Octonion ℂ`. -/
theorem isAdditiveStarDerivation_octonionWitnessDeriv :
    IsAdditiveStarDerivation octonionWitnessDeriv := by
  refine ⟨⟨fun a b ↦ map_add _ a b, fun a b ↦ NonAssocRing.altInnerDeriv_mul _ _ a b⟩, fun a ↦ ?_⟩
  exact (NonAssocRing.star_altInnerDeriv_of_isSelfAdjoint
    star_octonionIdemp star_octonionWitnessParam a).symm

/-- Every additive $*$-derivation on a non-associative $*$-ring is a nonlinear $*$-Jordan
derivation. -/
theorem IsAdditiveStarDerivation.toNonlinearStarJordanDerivation {A : Type*}
    [NonUnitalNonAssocRing A] [Star A] {Φ : A → A} (hΦ : IsAdditiveStarDerivation Φ) :
    IsNonlinearStarJordanDerivation Φ := by
  intro a b
  simp only [jordanStarProd_apply, hΦ.1.1, hΦ.1.2, hΦ.2]
  abel

/-- `octonionWitnessDeriv` is a nonlinear $*$-Jordan $n$-derivation for every $n \ge 2$. -/
theorem isNonlinearStarJordanNDerivation_octonionWitnessDeriv (n : ℕ) (hn : 2 ≤ n) :
    IsNonlinearStarJordanNDerivation n octonionWitnessDeriv :=
  isAdditiveStarDerivation_octonionWitnessDeriv.toNonlinearStarJordanDerivation.toNDerivation
    n (by omega)

/-- The identity map on `TauCeti.Octonion ℂ` is NOT a nonlinear $*$-Jordan derivation. -/
theorem not_isNonlinearStarJordanDerivation_id_octonionComplex :
    ¬ IsNonlinearStarJordanDerivation (id : TauCeti.Octonion ℂ → TauCeti.Octonion ℂ) := by
  intro h
  have h1 := congrArg TauCeti.Octonion.a (h 1 1)
  simp only [id_eq, jordanStarProd_apply, mul_one, star_one,
    TauCeti.Octonion.add_a, TauCeti.Octonion.one_a] at h1
  norm_num at h1

/-- Joint satisfiability and separation witness on Zorn's split complex octonion algebra
`TauCeti.Octonion ℂ`:
1. `octonionIdemp` is a nontrivial self-adjoint idempotent satisfying $(\spadesuit)$ and
   $(\clubsuit)$ in the prime non-associative alternative $*$-algebra `TauCeti.Octonion ℂ`;
2. `octonionWitnessDeriv` is a nonzero additive $*$-derivation satisfying
   `IsNonlinearStarJordanNDerivation n` for every $n \ge 2$;
3. `id` is not a nonlinear $*$-Jordan derivation. -/
theorem octonion_joint_witness :
    IsAlternative (TauCeti.Octonion ℂ) ∧
      (∃ a b c : TauCeti.Octonion ℂ, (a * b) * c ≠ a * (b * c)) ∧
      IsPrimeNonAssocRing (TauCeti.Octonion ℂ) ∧
      IsIdempotentElem octonionIdemp ∧
      star octonionIdemp = octonionIdemp ∧
      octonionIdemp ≠ 0 ∧
      octonionIdemp ≠ 1 ∧
      HasIdempAnnihilatorProp (TauCeti.Octonion ℂ) octonionIdemp ∧
      octonionWitnessDeriv ≠ 0 ∧
      IsAdditiveStarDerivation octonionWitnessDeriv ∧
      (∀ n : ℕ, 2 ≤ n → IsNonlinearStarJordanNDerivation n octonionWitnessDeriv) ∧
      ¬ IsNonlinearStarJordanDerivation (id : TauCeti.Octonion ℂ → TauCeti.Octonion ℂ) :=
  ⟨inferInstance,
    exists_not_mul_assoc_octonionComplex,
    isPrimeNonAssocRing_octonionComplex,
    isIdempotentElem_octonionIdemp,
    star_octonionIdemp,
    octonionIdemp_ne_zero,
    octonionIdemp_ne_one,
    hasIdempAnnihilatorProp_octonionIdemp,
    octonionWitnessDeriv_ne_zero,
    isAdditiveStarDerivation_octonionWitnessDeriv,
    isNonlinearStarJordanNDerivation_octonionWitnessDeriv,
    not_isNonlinearStarJordanDerivation_id_octonionComplex⟩

end

end Papers.arxiv_2105_00955
