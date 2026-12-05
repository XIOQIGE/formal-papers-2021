module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Chase, Petr Lisonek, "Construction
   of APN permutations via Walsh zero spaces", arXiv:2110.15582 (v1),
   https://arxiv.org/abs/2110.15582. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15582.DegreeFourAPN

/-!
# Exact Algebraic Degree 4 and Section 6.2 Application on `𝔽_{2^9}`

Using the higher-order derivative criterion from `AlgebraicDegree.lean` and the explicit APN
permutation `degFourPerm ξ` from `DegreeFourAPN.lean`, we prove:

- `four_le_algebraicDegree_degFourPerm` & `algebraicDegree_degFourPerm_eq_four`: for every finite
  field `F` of characteristic `2` with odd dimension `n ≥ 9` divisible by `3` and
  `ξ ∈ 𝔽_{2^3} ⊆ F` satisfying `ξ^3 + ξ + 1 = 0`, the permutation `degFourPerm ξ` has exact
  algebraic degree `4`.
- `section6_2_apn_degrees_two_four_five`: Section 6.2 main application over any field `F` with
  `[F : 𝔽_2] = 9`, exhibiting APN permutations of algebraic degrees `2` (`f(x) = x^3`), `5`
  (`g(x) = x^{341}`), and `4` (`degFourPerm ξ`), all in the same CCZ-class, with the degree-`4`
  permutation EA-inequivalent to both `f` and `g`.
- `section6_2_apn_degrees_two_four_five_galoisField_nine`: concrete instantiation on
  `GaloisField 2 9`.
-/

public section

namespace Papers.arxiv_2110_15582

section DegreeFourLowerBound

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

private lemma pfaffian_zmod_two (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ZMod 2)
    (α₀₁ α₀₂ α₀₃ α₁₂ α₁₃ α₂₃ β₀₁ β₀₂ β₀₃ β₁₂ β₁₃ β₂₃ : ZMod 2) :
    let valA : Bool → Bool → Bool → Bool → ZMod 2 := fun c₀ c₁ c₂ c₃ ↦
      (if c₀ then a₀ else 0) + (if c₁ then a₁ else 0) + (if c₂ then a₂ else 0) +
        (if c₃ then a₃ else 0) +
      (if c₀ && c₁ then α₀₁ else 0) + (if c₀ && c₂ then α₀₂ else 0) +
        (if c₀ && c₃ then α₀₃ else 0) + (if c₁ && c₂ then α₁₂ else 0) +
        (if c₁ && c₃ then α₁₃ else 0) + (if c₂ && c₃ then α₂₃ else 0)
    let valB : Bool → Bool → Bool → Bool → ZMod 2 := fun c₀ c₁ c₂ c₃ ↦
      (if c₀ then b₀ else 0) + (if c₁ then b₁ else 0) + (if c₂ then b₂ else 0) +
        (if c₃ then b₃ else 0) +
      (if c₀ && c₁ then β₀₁ else 0) + (if c₀ && c₂ then β₀₂ else 0) +
        (if c₀ && c₃ then β₀₃ else 0) + (if c₁ && c₂ then β₁₂ else 0) +
        (if c₁ && c₃ then β₁₃ else 0) + (if c₂ && c₃ then β₂₃ else 0)
    (∑ c₀ : Bool, ∑ c₁ : Bool, ∑ c₂ : Bool, ∑ c₃ : Bool,
        valA c₀ c₁ c₂ c₃ * valB c₀ c₁ c₂ c₃) =
      α₀₁ * β₂₃ + α₀₂ * β₁₃ + α₀₃ * β₁₂ + α₂₃ * β₀₁ + α₁₃ * β₀₂ + α₁₂ * β₀₃ := by
  dsimp only
  have hstep : ∀ p q r s : ZMod 2,
      (∑ c : Bool, (p + if c then q else 0) * (r + if c then s else 0)) =
        p * s + q * r + q * s := by
    intro p q r s
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    calc (p + q) * (r + s) + p * r = p * s + q * r + q * s + (p * r + p * r) := by ring
      _ = p * s + q * r + q * s := by rw [CharTwo.add_self_eq_zero, add_zero]
  have h2_const : ∀ p₀ p₁ p₂ p₃ : ZMod 2,
      (∑ c₀ : Bool, ∑ c₁ : Bool,
        (p₀ + (if c₀ then p₁ else 0) + (if c₁ then p₂ else 0) +
          (if c₀ && c₁ then p₃ else 0))) = p₃ := by
    intro p₀ p₁ p₂ p₃
    simp only [Fintype.sum_bool, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte, add_zero]
    calc (p₀ + p₁ + p₂ + p₃ + (p₀ + p₁)) + (p₀ + p₂ + p₀)
        = p₃ + (p₀ + p₀) + (p₀ + p₀) + (p₁ + p₁) + (p₂ + p₂) := by ring
      _ = p₃ := by simp
  have h2_lin_mul : ∀ a b c d e f : ZMod 2,
      (∑ c₀ : Bool, ∑ c₁ : Bool,
        (a + (if c₀ then b else 0) + (if c₁ then c else 0)) *
        (d + (if c₀ then e else 0) + (if c₁ then f else 0))) = b * f + c * e := by
    intro a b c d e f
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, add_zero]
    calc (a + b + c) * (d + e + f) + (a + b) * (d + e) + ((a + c) * (d + f) + a * d)
        = b * f + c * e + (a * d + a * d) + (a * d + a * d) + (a * e + a * e) +
            (a * f + a * f) + (b * d + b * d) + (b * e + b * e) + (c * d + c * d) +
            (c * f + c * f) := by ring
      _ = b * f + c * e := by simp
  have hdeg2_lin3 : ∀ (k u₀ u₁ u₂ q₀₁ q₀₂ q₁₂ d d₀ d₁ d₂ : ZMod 2),
      (∑ c₀ : Bool, ∑ c₁ : Bool, ∑ c₂ : Bool,
        (k + (if c₀ then u₀ else 0) + (if c₁ then u₁ else 0) + (if c₂ then u₂ else 0) +
          (if c₀ && c₁ then q₀₁ else 0) + (if c₀ && c₂ then q₀₂ else 0) +
          (if c₁ && c₂ then q₁₂ else 0)) *
        (d + (if c₀ then d₀ else 0) + (if c₁ then d₁ else 0) + (if c₂ then d₂ else 0))) =
      q₀₁ * d₂ + q₀₂ * d₁ + q₁₂ * d₀ := by
    intro k u₀ u₁ u₂ q₀₁ q₀₂ q₁₂ d d₀ d₁ d₂
    have hsplit : ∀ (c₀ c₁ c₂ : Bool),
        (k + (if c₀ then u₀ else 0) + (if c₁ then u₁ else 0) + (if c₂ then u₂ else 0) +
          (if c₀ && c₁ then q₀₁ else 0) + (if c₀ && c₂ then q₀₂ else 0) +
          (if c₁ && c₂ then q₁₂ else 0)) *
        (d + (if c₀ then d₀ else 0) + (if c₁ then d₁ else 0) + (if c₂ then d₂ else 0)) =
        ((k + (if c₀ then u₀ else 0) + (if c₁ then u₁ else 0) + (if c₀ && c₁ then q₀₁ else 0)) +
          if c₂ then (u₂ + (if c₀ then q₀₂ else 0) + (if c₁ then q₁₂ else 0)) else 0) *
        ((d + (if c₀ then d₀ else 0) + (if c₁ then d₁ else 0)) + if c₂ then d₂ else 0) := by
      intro c₀ c₁ c₂
      cases c₂
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      · simp only [Bool.and_true, ↓reduceIte]
        ring
    simp_rw [hsplit, hstep, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [h2_const, h2_lin_mul]
    have hzero : (∑ c₀ : Bool, ∑ c₁ : Bool,
        (u₂ + (if c₀ then q₀₂ else 0) + (if c₁ then q₁₂ else 0))) = 0 := by
      simpa using h2_const u₂ q₀₂ q₁₂ 0
    rw [hzero, zero_mul, add_zero]
    ring
  have hsplit4 : ∀ (c₀ c₁ c₂ c₃ : Bool),
      ((if c₀ then a₀ else 0) + (if c₁ then a₁ else 0) + (if c₂ then a₂ else 0) +
        (if c₃ then a₃ else 0) + (if c₀ && c₁ then α₀₁ else 0) + (if c₀ && c₂ then α₀₂ else 0) +
        (if c₀ && c₃ then α₀₃ else 0) + (if c₁ && c₂ then α₁₂ else 0) +
        (if c₁ && c₃ then α₁₃ else 0) + (if c₂ && c₃ then α₂₃ else 0)) *
      ((if c₀ then b₀ else 0) + (if c₁ then b₁ else 0) + (if c₂ then b₂ else 0) +
        (if c₃ then b₃ else 0) + (if c₀ && c₁ then β₀₁ else 0) + (if c₀ && c₂ then β₀₂ else 0) +
        (if c₀ && c₃ then β₀₃ else 0) + (if c₁ && c₂ then β₁₂ else 0) +
        (if c₁ && c₃ then β₁₃ else 0) + (if c₂ && c₃ then β₂₃ else 0)) =
      ((0 + (if c₀ then a₀ else 0) + (if c₁ then a₁ else 0) + (if c₂ then a₂ else 0) +
        (if c₀ && c₁ then α₀₁ else 0) + (if c₀ && c₂ then α₀₂ else 0) +
        (if c₁ && c₂ then α₁₂ else 0)) +
        if c₃ then (a₃ + (if c₀ then α₀₃ else 0) + (if c₁ then α₁₃ else 0) +
          (if c₂ then α₂₃ else 0)) else 0) *
      ((0 + (if c₀ then b₀ else 0) + (if c₁ then b₁ else 0) + (if c₂ then b₂ else 0) +
        (if c₀ && c₁ then β₀₁ else 0) + (if c₀ && c₂ then β₀₂ else 0) +
        (if c₁ && c₂ then β₁₂ else 0)) +
        if c₃ then (b₃ + (if c₀ then β₀₃ else 0) + (if c₁ then β₁₃ else 0) +
          (if c₂ then β₂₃ else 0)) else 0) := by
    intro c₀ c₁ c₂ c₃
    cases c₃
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
    · simp only [Bool.and_true, ↓reduceIte, zero_add]
      ring
  simp_rw [hsplit4, hstep, Finset.sum_add_distrib]
  have ht1 := hdeg2_lin3 0 a₀ a₁ a₂ α₀₁ α₀₂ α₁₂ b₃ β₀₃ β₁₃ β₂₃
  have ht2 : (∑ c₀ : Bool, ∑ c₁ : Bool, ∑ c₂ : Bool,
      (a₃ + (if c₀ then α₀₃ else 0) + (if c₁ then α₁₃ else 0) + (if c₂ then α₂₃ else 0)) *
      (0 + (if c₀ then b₀ else 0) + (if c₁ then b₁ else 0) + (if c₂ then b₂ else 0) +
        (if c₀ && c₁ then β₀₁ else 0) + (if c₀ && c₂ then β₀₂ else 0) +
        (if c₁ && c₂ then β₁₂ else 0))) = β₀₁ * α₂₃ + β₀₂ * α₁₃ + β₁₂ * α₀₃ := by
    refine Eq.trans (Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦
      Finset.sum_congr rfl fun c₂ _ ↦ mul_comm _ _)
      (hdeg2_lin3 0 b₀ b₁ b₂ β₀₁ β₀₂ β₁₂ a₃ α₀₃ α₁₃ α₂₃)
  have ht3 : (∑ c₀ : Bool, ∑ c₁ : Bool, ∑ c₂ : Bool,
      (a₃ + (if c₀ then α₀₃ else 0) + (if c₁ then α₁₃ else 0) + (if c₂ then α₂₃ else 0)) *
      (b₃ + (if c₀ then β₀₃ else 0) + (if c₁ then β₁₃ else 0) + (if c₂ then β₂₃ else 0))) = 0 := by
    have h := hdeg2_lin3 a₃ α₀₃ α₁₃ α₂₃ 0 0 0 b₃ β₀₃ β₁₃ β₂₃
    simpa only [ite_self, add_zero, zero_mul] using h
  rw [ht1, ht2, ht3]
  ring

omit [Finite F] in
private lemma quad_trace_sum_fin4 (c : F) (v : Fin 4 → F) (s : Finset (Fin 4)) :
    let q (x : F) : ZMod 2 := Algebra.trace (ZMod 2) F (c * x ^ 3)
    let β (x y : F) : ZMod 2 := Algebra.trace (ZMod 2) F (c * (x ^ 2 * y + x * y ^ 2))
    q (∑ j ∈ s, v j) =
      (if (0 : Fin 4) ∈ s then q (v 0) else 0) +
      (if (1 : Fin 4) ∈ s then q (v 1) else 0) +
      (if (2 : Fin 4) ∈ s then q (v 2) else 0) +
      (if (3 : Fin 4) ∈ s then q (v 3) else 0) +
      (if (0 : Fin 4) ∈ s ∧ (1 : Fin 4) ∈ s then β (v 0) (v 1) else 0) +
      (if (0 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s then β (v 0) (v 2) else 0) +
      (if (0 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s then β (v 0) (v 3) else 0) +
      (if (1 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s then β (v 1) (v 2) else 0) +
      (if (1 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s then β (v 1) (v 3) else 0) +
      (if (2 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s then β (v 2) (v 3) else 0) := by
  have : CharP F 2 := charP_two_of_algebra F
  have hadd : ∀ x y : F,
      Algebra.trace (ZMod 2) F (c * (x + y) ^ 3) =
        Algebra.trace (ZMod 2) F (c * x ^ 3) + Algebra.trace (ZMod 2) F (c * y ^ 3) +
          Algebra.trace (ZMod 2) F (c * (x ^ 2 * y + x * y ^ 2)) := by
    intro x y
    have hcube : (x + y) ^ 3 = x ^ 3 + y ^ 3 + (x ^ 2 * y + x * y ^ 2) := by
      calc (x + y) ^ 3 = (x + y) ^ 2 * (x + y) := by ring
        _ = (x ^ 2 + y ^ 2) * (x + y) := by rw [CharTwo.add_sq]
        _ = x ^ 3 + y ^ 3 + (x ^ 2 * y + x * y ^ 2) := by ring
    rw [hcube, mul_add, mul_add, map_add, map_add]
  have hβ_add_left : ∀ x₁ x₂ y : F,
      Algebra.trace (ZMod 2) F (c * ((x₁ + x₂) ^ 2 * y + (x₁ + x₂) * y ^ 2)) =
        Algebra.trace (ZMod 2) F (c * (x₁ ^ 2 * y + x₁ * y ^ 2)) +
          Algebra.trace (ZMod 2) F (c * (x₂ ^ 2 * y + x₂ * y ^ 2)) := by
    intro x₁ x₂ y
    rw [CharTwo.add_sq]
    have hrew : c * ((x₁ ^ 2 + x₂ ^ 2) * y + (x₁ + x₂) * y ^ 2) =
        c * (x₁ ^ 2 * y + x₁ * y ^ 2) + c * (x₂ ^ 2 * y + x₂ * y ^ 2) := by ring
    rw [hrew, map_add]
  have hsum : ∑ j ∈ s, v j =
      (if (0 : Fin 4) ∈ s then v 0 else 0) + (if (1 : Fin 4) ∈ s then v 1 else 0) +
        (if (2 : Fin 4) ∈ s then v 2 else 0) + (if (3 : Fin 4) ∈ s then v 3 else 0) := by
    rw [← Finset.univ_inter s, ← Finset.sum_ite_mem Finset.univ s, Fin.sum_univ_four]
    simp [add_assoc]
  rw [hsum]
  dsimp only
  set x₀ := if (0 : Fin 4) ∈ s then v 0 else 0
  set x₁ := if (1 : Fin 4) ∈ s then v 1 else 0
  set x₂ := if (2 : Fin 4) ∈ s then v 2 else 0
  set x₃ := if (3 : Fin 4) ∈ s then v 3 else 0
  rw [hadd, hadd, hadd, hβ_add_left, hβ_add_left, hβ_add_left]
  have hq_ite : ∀ (j : Fin 4),
      Algebra.trace (ZMod 2) F (c * (if j ∈ s then v j else 0) ^ 3) =
        if j ∈ s then Algebra.trace (ZMod 2) F (c * v j ^ 3) else 0 := fun j ↦ by
    split_ifs <;> simp
  have hβ_ite : ∀ (j k : Fin 4),
      Algebra.trace (ZMod 2) F
          (c * ((if j ∈ s then v j else 0) ^ 2 * (if k ∈ s then v k else 0) +
            (if j ∈ s then v j else 0) * (if k ∈ s then v k else 0) ^ 2)) =
        if j ∈ s ∧ k ∈ s then
          Algebra.trace (ZMod 2) F (c * (v j ^ 2 * v k + v j * v k ^ 2))
        else 0 := fun j k ↦ by
    by_cases hj : j ∈ s <;> by_cases hk : k ∈ s <;> simp [hj, hk]
  simp only [x₀, x₁, x₂, x₃, hq_ite, hβ_ite]
  ring

omit [Finite F] in
private lemma f8_poly_powers {ξ : F} (hpoly : ξ ^ 3 + ξ + 1 = 0) :
    ξ ^ 3 = ξ + 1 ∧ ξ ^ 4 = ξ ^ 2 + ξ ∧ ξ ^ 5 = ξ ^ 2 + ξ + 1 ∧
      ξ ^ 6 = ξ ^ 2 + 1 ∧ ξ ^ 7 = 1 := by
  have h3eq : ξ ^ 3 = ξ + 1 := by
    calc ξ ^ 3 = ξ ^ 3 + (ξ + ξ) + (1 + 1) := by
          rw [add_self_eq_zero_of_algebra, add_self_eq_zero_of_algebra, add_zero, add_zero]
      _ = (ξ ^ 3 + ξ + 1) + (ξ + 1) := by ring
      _ = ξ + 1 := by rw [hpoly, zero_add]
  have h4eq : ξ ^ 4 = ξ ^ 2 + ξ := by
    calc ξ ^ 4 = ξ * ξ ^ 3 := by ring
      _ = ξ * (ξ + 1) := by rw [h3eq]
      _ = ξ ^ 2 + ξ := by ring
  have h5eq : ξ ^ 5 = ξ ^ 2 + ξ + 1 := by
    calc ξ ^ 5 = ξ * ξ ^ 4 := by ring
      _ = ξ * (ξ ^ 2 + ξ) := by rw [h4eq]
      _ = ξ ^ 3 + ξ ^ 2 := by ring
      _ = ξ ^ 2 + ξ + 1 := by rw [h3eq]; ring
  have h6eq : ξ ^ 6 = ξ ^ 2 + 1 := by
    calc ξ ^ 6 = ξ * ξ ^ 5 := by ring
      _ = ξ * (ξ ^ 2 + ξ + 1) := by rw [h5eq]
      _ = ξ ^ 3 + ξ ^ 2 + ξ := by ring
      _ = (ξ + 1) + ξ ^ 2 + ξ := by rw [h3eq]
      _ = ξ ^ 2 + 1 + (ξ + ξ) := by ring
      _ = ξ ^ 2 + 1 := by rw [add_self_eq_zero_of_algebra, add_zero]
  have h7eq : ξ ^ 7 = 1 := by
    calc ξ ^ 7 = ξ * ξ ^ 6 := by ring
      _ = ξ * (ξ ^ 2 + 1) := by rw [h6eq]
      _ = ξ ^ 3 + ξ := by ring
      _ = (ξ + 1) + ξ := by rw [h3eq]
      _ = 1 + (ξ + ξ) := by ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra, add_zero]
  exact ⟨h3eq, h4eq, h5eq, h6eq, h7eq⟩

private lemma linear_indep_betaA_betaB
    (hn : Odd (Module.finrank (ZMod 2) F))
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    (hpoly : ξ ^ 3 + ξ + 1 = 0)
    {v₀ : F} (hv₀E : v₀ ∉ IntermediateField.frobeniusPow (ZMod 2) F 3) :
    let W := LinearMap.ker
      (LinearMap.comp (Algebra.trace (ZMod 2) F) (LinearMap.mulLeft (ZMod 2) (ξ ^ 2)))
    let βA : F → F → ZMod 2 :=
      fun x y ↦ Algebra.trace (ZMod 2) F (ξ * (x ^ 2 * y + x * y ^ 2))
    let βB : F → F → ZMod 2 :=
      fun x y ↦ Algebra.trace (ZMod 2) F (x ^ 2 * y + x * y ^ 2)
    ∃ v₁ ∈ W, βA v₀ v₁ = 1 ∧ βB v₀ v₁ = 0 := by
  have : CharP F 2 := charP_two_of_algebra F
  let E := IntermediateField.frobeniusPow (ZMod 2) F 3
  obtain ⟨h3eq, h4eq, _, h6eq, h7eq⟩ := f8_poly_powers hpoly
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp at hpoly
  have hcop2 : Nat.Coprime 2 (Module.finrank (ZMod 2) F) := by
    rcases hn with ⟨m, hm⟩
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hker_pow4 : ∀ t : F, t ^ 4 + t = 0 → t = 0 ∨ t = 1 := by
    intro t ht
    rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra] at ht
    have hmem : t ∈ IntermediateField.frobeniusPow (ZMod 2) F 2 := by
      rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
      simpa using ht
    rw [IntermediateField.frobeniusPow_eq_gcd, hcop2.gcd_eq_one,
      IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hmem
    rcases hmem with ⟨c, rfl⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exact Or.inl (map_zero _)
    · exact Or.inr (map_one _)
  have hpow4_mem_f8 : ∀ t c : F, c ∈ E → (∃ t₀ ∈ E, t₀ ^ 4 + t₀ = c) →
      t ^ 4 + t = c → t ∈ E := by
    intro t c _ ⟨t₀, ht₀, ht₀eq⟩ ht
    have hdiff : (t + t₀) ^ 4 + (t + t₀) = 0 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, add_pow_two_pow_of_algebra]
      calc t ^ 4 + t₀ ^ 4 + (t + t₀) = (t ^ 4 + t) + (t₀ ^ 4 + t₀) := by ring
        _ = c + c := by rw [ht, ht₀eq]
        _ = 0 := add_self_eq_zero_of_algebra c
    rcases hker_pow4 (t + t₀) hdiff with h0 | h1
    · rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra] at h0
      rwa [h0]
    · have ht_eq : t = t₀ + 1 := by
        calc t = (t + t₀) + t₀ := by rw [add_assoc, add_self_eq_zero_of_algebra, add_zero]
          _ = 1 + t₀ := by rw [h1]
          _ = t₀ + 1 := add_comm 1 t₀
      rw [ht_eq]
      exact E.add_mem ht₀ E.one_mem
  dsimp only
  let βA : F → F → ZMod 2 :=
    fun x y ↦ Algebra.trace (ZMod 2) F (ξ * (x ^ 2 * y + x * y ^ 2))
  let βB : F → F → ZMod 2 :=
    fun x y ↦ Algebra.trace (ZMod 2) F (x ^ 2 * y + x * y ^ 2)
  have hβA_eq : ∀ y : F, βA v₀ y =
      Algebra.trace (ZMod 2) F ((ξ * v₀ ^ 2 + frobPow F (-1) (ξ * v₀)) * y) := by
    intro y
    change Algebra.trace (ZMod 2) F (ξ * (v₀ ^ 2 * y + v₀ * y ^ 2)) = _
    rw [mul_add, map_add, add_mul, map_add, mul_assoc ξ (v₀ ^ 2) y]
    congr 1
    rw [← trace_frobPow (-1) (ξ * (v₀ * y ^ 2)), ← mul_assoc, map_mul (frobPow F (-1)),
      ← frobPow_one y, frobPow_neg_apply]
  have hβB_eq : ∀ y : F, βB v₀ y =
      Algebra.trace (ZMod 2) F ((v₀ ^ 2 + frobPow F (-1) v₀) * y) := by
    intro y
    change Algebra.trace (ZMod 2) F (v₀ ^ 2 * y + v₀ * y ^ 2) = _
    rw [map_add, add_mul, map_add]
    congr 1
    rw [← trace_frobPow (-1) (v₀ * y ^ 2), map_mul (frobPow F (-1)), ← frobPow_one y,
      frobPow_neg_apply]
  let aA : F := ξ * v₀ ^ 2 + frobPow F (-1) (ξ * v₀)
  let aB : F := v₀ ^ 2 + frobPow F (-1) v₀
  have hlin_indep : ∀ c₀ c₁ c₂ : ZMod 2,
      c₀ • (ξ ^ 2) + c₁ • aA + c₂ • aB = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro c₀ c₁ c₂ hsum
    have hsq0 : (c₀ • (ξ ^ 2) + c₁ • aA + c₂ • aB) ^ 2 = 0 := by
      rw [hsum, zero_pow two_ne_zero]
    have haA_sq : aA ^ 2 = ξ ^ 2 * v₀ ^ 4 + ξ * v₀ := by
      dsimp only [aA]
      rw [CharTwo.add_sq, mul_pow, ← pow_mul, ← frobPow_one (frobPow F (-1) (ξ * v₀)),
        frobPow_apply_neg]
    have haB_sq : aB ^ 2 = v₀ ^ 4 + v₀ := by
      dsimp only [aB]
      rw [CharTwo.add_sq, ← pow_mul, ← frobPow_one (frobPow F (-1) v₀), frobPow_apply_neg]
    rcases zmod_two_eq_zero_or_one c₁ with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one c₂ with rfl | rfl
    · rcases zmod_two_eq_zero_or_one c₀ with rfl | rfl
      · exact ⟨rfl, rfl, rfl⟩
      · simp only [one_smul, zero_smul, add_zero] at hsum
        exact absurd hsum (pow_ne_zero 2 hξ0)
    · exfalso
      apply hv₀E
      rcases zmod_two_eq_zero_or_one c₀ with rfl | rfl
      · simp only [zero_smul, one_smul, zero_add] at hsq0
        rw [haB_sq] at hsq0
        exact hpow4_mem_f8 v₀ 0 E.zero_mem ⟨0, E.zero_mem, by simp⟩ hsq0
      · simp only [one_smul, zero_smul, add_zero, CharTwo.add_sq, haB_sq] at hsq0
        rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra, show (ξ ^ 2) ^ 2 = ξ ^ 4 by ring]
          at hsq0
        have hwit : (ξ ^ 2) ^ 4 + ξ ^ 2 = ξ ^ 4 := by
          rw [show (ξ ^ 2) ^ 4 = ξ ^ 7 * ξ by ring, h7eq, one_mul, h4eq, add_comm]
        exact hpow4_mem_f8 v₀ (ξ ^ 4) (pow_mem hξ 4) ⟨ξ ^ 2, pow_mem hξ 2, hwit⟩ hsq0.symm
    · exfalso
      apply hv₀E
      rcases zmod_two_eq_zero_or_one c₀ with rfl | rfl
      · simp only [zero_smul, one_smul, zero_add, add_zero] at hsq0
        rw [haA_sq] at hsq0
        have h5 : (ξ ^ 5 * v₀) ^ 4 + ξ ^ 5 * v₀ = 0 := by
          calc (ξ ^ 5 * v₀) ^ 4 + ξ ^ 5 * v₀
              = ξ ^ 4 * (ξ ^ 7) ^ 2 * (ξ ^ 2 * v₀ ^ 4) + ξ ^ 4 * (ξ * v₀) := by ring
            _ = ξ ^ 4 * (ξ ^ 2 * v₀ ^ 4 + ξ * v₀) := by rw [h7eq, one_pow, mul_one]; ring
            _ = 0 := by rw [hsq0, mul_zero]
        have h5mem : ξ ^ 5 * v₀ ∈ E :=
          hpow4_mem_f8 (ξ ^ 5 * v₀) 0 E.zero_mem ⟨0, E.zero_mem, by simp⟩ h5
        have := E.mul_mem (E.inv_mem (pow_mem hξ 5)) h5mem
        rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 5 hξ0), one_mul] at this
      · simp only [one_smul, zero_smul, add_zero, CharTwo.add_sq, haA_sq] at hsq0
        rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra, show (ξ ^ 2) ^ 2 = ξ ^ 4 by ring]
          at hsq0
        have h5 : (ξ ^ 5 * v₀) ^ 4 + ξ ^ 5 * v₀ = ξ := by
          calc (ξ ^ 5 * v₀) ^ 4 + ξ ^ 5 * v₀
              = ξ ^ 4 * (ξ ^ 7) ^ 2 * (ξ ^ 2 * v₀ ^ 4) + ξ ^ 4 * (ξ * v₀) := by ring
            _ = ξ ^ 4 * (ξ ^ 2 * v₀ ^ 4 + ξ * v₀) := by rw [h7eq, one_pow, mul_one]; ring
            _ = ξ ^ 4 * ξ ^ 4 := by rw [← hsq0]
            _ = ξ ^ 7 * ξ := by ring
            _ = ξ := by rw [h7eq, one_mul]
        have hwit : (ξ ^ 4) ^ 4 + ξ ^ 4 = ξ := by
          rw [show (ξ ^ 4) ^ 4 = (ξ ^ 7) ^ 2 * ξ ^ 2 by ring, h7eq, one_pow, one_mul, h4eq]
          calc ξ ^ 2 + (ξ ^ 2 + ξ) = (ξ ^ 2 + ξ ^ 2) + ξ := by ring
            _ = ξ := by rw [add_self_eq_zero_of_algebra, zero_add]
        have h5mem : ξ ^ 5 * v₀ ∈ E :=
          hpow4_mem_f8 (ξ ^ 5 * v₀) ξ hξ ⟨ξ ^ 4, pow_mem hξ 4, hwit⟩ h5
        have := E.mul_mem (E.inv_mem (pow_mem hξ 5)) h5mem
        rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 5 hξ0), one_mul] at this
    · exfalso
      apply hv₀E
      have hsum_sq : (ξ ^ 6 * v₀ ^ 4 + ξ ^ 3 * v₀) =
          if c₀ = 0 then 0 else ξ ^ 4 := by
        rcases zmod_two_eq_zero_or_one c₀ with rfl | rfl
        · simp only [zero_smul, one_smul, zero_add, CharTwo.add_sq, haA_sq, haB_sq] at hsq0
          simp only [↓reduceIte]
          calc ξ ^ 6 * v₀ ^ 4 + ξ ^ 3 * v₀
              = (ξ ^ 2 + 1) * v₀ ^ 4 + (ξ + 1) * v₀ := by rw [h6eq, h3eq]
            _ = (ξ ^ 2 * v₀ ^ 4 + ξ * v₀) + (v₀ ^ 4 + v₀) := by ring
            _ = 0 := hsq0
        · simp only [one_smul, CharTwo.add_sq, haA_sq, haB_sq] at hsq0
          simp only [one_ne_zero, ↓reduceIte]
          rw [add_assoc, add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra,
            show (ξ ^ 2) ^ 2 = ξ ^ 4 by ring] at hsq0
          calc ξ ^ 6 * v₀ ^ 4 + ξ ^ 3 * v₀
              = (ξ ^ 2 + 1) * v₀ ^ 4 + (ξ + 1) * v₀ := by rw [h6eq, h3eq]
            _ = (ξ ^ 2 * v₀ ^ 4 + ξ * v₀) + (v₀ ^ 4 + v₀) := by ring
            _ = ξ ^ 4 := hsq0.symm
      have hξv_eq : (ξ * v₀) ^ 4 + ξ * v₀ = if c₀ = 0 then 0 else ξ ^ 2 := by
        have hmul : (ξ * v₀) ^ 4 + ξ * v₀ = ξ ^ 5 * (ξ ^ 6 * v₀ ^ 4 + ξ ^ 3 * v₀) := by
          calc (ξ * v₀) ^ 4 + ξ * v₀
              = ξ ^ 7 * ξ ^ 4 * v₀ ^ 4 + ξ ^ 7 * ξ * v₀ := by rw [h7eq, one_mul, one_mul]; ring
            _ = ξ ^ 5 * (ξ ^ 6 * v₀ ^ 4 + ξ ^ 3 * v₀) := by ring
        rw [hmul, hsum_sq]
        split_ifs
        · rw [mul_zero]
        · calc ξ ^ 5 * ξ ^ 4 = ξ ^ 7 * ξ ^ 2 := by ring
            _ = ξ ^ 2 := by rw [h7eq, one_mul]
      have hξv_mem : ξ * v₀ ∈ E := by
        split_ifs at hξv_eq with hc0
        · exact hpow4_mem_f8 (ξ * v₀) 0 E.zero_mem ⟨0, E.zero_mem, by simp⟩ hξv_eq
        · have hwit : ξ ^ 4 + ξ = ξ ^ 2 := by
            rw [h4eq]
            calc ξ ^ 2 + ξ + ξ = ξ ^ 2 + (ξ + ξ) := by ring
              _ = ξ ^ 2 := by rw [add_self_eq_zero_of_algebra, add_zero]
          exact hpow4_mem_f8 (ξ * v₀) (ξ ^ 2) (pow_mem hξ 2) ⟨ξ, hξ, hwit⟩ hξv_eq
      have := E.mul_mem (E.inv_mem hξ) hξv_mem
      rwa [← mul_assoc, inv_mul_cancel₀ hξ0, one_mul] at this
  let Ψ : F →ₗ[ZMod 2] (ZMod 2 × ZMod 2 × ZMod 2) :=
    { toFun := fun y ↦
        (Algebra.trace (ZMod 2) F (ξ ^ 2 * y),
          Algebra.trace (ZMod 2) F (aA * y),
          Algebra.trace (ZMod 2) F (aB * y))
      map_add' := fun x y ↦ by simp [mul_add, map_add]
      map_smul' := fun c x ↦ by simp [map_smul] }
  have hΨ_surj : Function.Surjective Ψ := by
    have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
    have hdual_inj : Function.Injective Ψ.dualMap := by
      rw [injective_iff_map_eq_zero]
      intro φ hφ
      let c₀ := φ (1, 0, 0)
      let c₁ := φ (0, 1, 0)
      let c₂ := φ (0, 0, 1)
      have hφ_eq : ∀ t : ZMod 2 × ZMod 2 × ZMod 2,
          φ t = c₀ * t.1 + c₁ * t.2.1 + c₂ * t.2.2 := by
        rintro ⟨t₀, t₁, t₂⟩
        have hdecomp : (t₀, t₁, t₂) = t₀ • (1, 0, 0) + t₁ • (0, 1, 0) + t₂ • (0, 0, 1) := by
          ext <;> simp
        rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul]
        simp [c₀, c₁, c₂, smul_eq_mul, mul_comm]
      have htr0 : ∀ y : F,
          Algebra.trace (ZMod 2) F ((c₀ • ξ ^ 2 + c₁ • aA + c₂ • aB) * y) = 0 := by
        intro y
        have h0 : (Ψ.dualMap φ) y = 0 := by rw [hφ]; rfl
        change φ (Ψ y) = 0 at h0
        rw [hφ_eq] at h0
        simpa only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, add_mul, smul_mul_assoc, map_add,
          LinearMap.map_smul, smul_eq_mul] using h0
      have hsum0 : c₀ • ξ ^ 2 + c₁ • aA + c₂ • aB = 0 := by
        by_contra hne
        obtain ⟨y, hy⟩ := exists_trace_mul_ne_zero hne
        exact hy (htr0 y)
      obtain ⟨hc₀, hc₁, hc₂⟩ := hlin_indep c₀ c₁ c₂ hsum0
      apply LinearMap.ext
      intro t
      rw [hφ_eq t, hc₀, hc₁, hc₂]
      simp
    have hsurj_range : LinearMap.range Ψ = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ_ker, hφ_ne⟩ : ∃ φ : Module.Dual (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2),
          (∀ y : F, φ (Ψ y) = 0) ∧ φ ≠ 0 := by
        have hfin_lt : Module.finrank (ZMod 2) (LinearMap.range Ψ) <
            Module.finrank (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2) :=
          Submodule.finrank_lt hne
        have hker_pos : 0 < Module.finrank (ZMod 2)
            (LinearMap.ker (LinearMap.range Ψ).subtype.dualMap) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.range Ψ).subtype.dualMap
          have hle : Module.finrank (ZMod 2)
              (LinearMap.range (LinearMap.range Ψ).subtype.dualMap) ≤
              Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (LinearMap.range Ψ)) :=
            Submodule.finrank_le _
          rw [Subspace.dual_finrank_eq] at hle hrn
          omega
        have hker_ne : LinearMap.ker (LinearMap.range Ψ).subtype.dualMap ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
        obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        refine ⟨φ, fun y ↦ ?_, hφ_ne⟩
        have h0 : (LinearMap.range Ψ).subtype.dualMap φ ⟨Ψ y, ⟨y, rfl⟩⟩ = 0 := by
          rw [LinearMap.mem_ker.mp hφ_mem]; rfl
        exact h0
      have hdual0 : Ψ.dualMap φ = 0 := LinearMap.ext fun y ↦ hφ_ker y
      exact hφ_ne (hdual_inj (by rw [hdual0, map_zero]))
    exact LinearMap.range_eq_top.mp hsurj_range
  obtain ⟨v₁, hv₁⟩ := hΨ_surj (0, 1, 0)
  have hL1 : Algebra.trace (ZMod 2) F (ξ ^ 2 * v₁) = 0 := congrArg Prod.fst hv₁
  have hA1 : Algebra.trace (ZMod 2) F (aA * v₁) = 1 := congrArg (fun p ↦ p.2.1) hv₁
  have hB1 : Algebra.trace (ZMod 2) F (aB * v₁) = 0 := congrArg (fun p ↦ p.2.2) hv₁
  refine ⟨v₁, hL1, ?_, ?_⟩
  · change βA v₀ v₁ = 1; rw [hβA_eq]; exact hA1
  · change βB v₀ v₁ = 0; rw [hβB_eq]; exact hB1

/-- Lower bound `4 ≤ algebraicDegree (degFourPerm ξ)` for every odd dimension `n ≥ 9`
divisible by `3`. -/
theorem four_le_algebraicDegree_degFourPerm
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (h9 : 9 ≤ Module.finrank (ZMod 2) F)
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    (hpoly : ξ ^ 3 + ξ + 1 = 0) :
    4 ≤ FiniteField.algebraicDegree (degFourPerm ξ) := by
  have : CharP F 2 := charP_two_of_algebra F
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  obtain ⟨_, h4eq, _, _, _⟩ := f8_poly_powers hpoly
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hpoly
  let E := IntermediateField.frobeniusPow (ZMod 2) F 3
  let Lmap : F →ₗ[ZMod 2] ZMod 2 :=
    (Algebra.trace (ZMod 2) F).comp (LinearMap.mulLeft (ZMod 2) (ξ ^ 2))
  let W : Submodule (ZMod 2) F := LinearMap.ker Lmap
  have hLmap_surj : Function.Surjective Lmap := by
    intro r
    obtain ⟨x, hx⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := F) r
    refine ⟨(ξ ^ 2)⁻¹ * x, ?_⟩
    change Algebra.trace (ZMod 2) F (ξ ^ 2 * ((ξ ^ 2)⁻¹ * x)) = r
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hξ0), one_mul, hx]
  have hdimW : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) F - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Lmap
    rw [LinearMap.range_eq_top.mpr hLmap_surj, finrank_top, Module.finrank_self] at hrn
    change 1 + Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) F at hrn
    omega
  have hdimE : Module.finrank (ZMod 2) E = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd h3
  have hex_v0 : ∃ v₀ ∈ W, v₀ ∉ E := by
    by_contra hall
    push Not at hall
    have hle : W ≤ E.toSubmodule := hall
    have hfin_le := Submodule.finrank_mono hle
    have hdimE' : Module.finrank (ZMod 2) E.toSubmodule = 3 := hdimE
    omega
  obtain ⟨v₀, hv₀W, hv₀E⟩ := hex_v0
  let βA : F → F → ZMod 2 :=
    fun x y ↦ Algebra.trace (ZMod 2) F (ξ * (x ^ 2 * y + x * y ^ 2))
  let βB : F → F → ZMod 2 :=
    fun x y ↦ Algebra.trace (ZMod 2) F (x ^ 2 * y + x * y ^ 2)
  obtain ⟨v₁, hv₁W, hA01, hB01⟩ := linear_indep_betaA_betaB hn hξ hpoly hv₀E
  let Kmap : W →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun u ↦ (βB v₀ (u : F), βB v₁ (u : F))
      map_add' := fun u₁ u₂ ↦ by
        ext <;> simp only [βB, Submodule.coe_add, Prod.fst_add, Prod.snd_add, CharTwo.add_sq] <;>
          rw [← map_add] <;> congr 1 <;> ring
      map_smul' := fun c u ↦ by
        ext <;> rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp [βB] }
  let H : Submodule (ZMod 2) F := (LinearMap.ker Kmap).map W.subtype
  have hdimH_ge : Module.finrank (ZMod 2) F - 3 ≤ Module.finrank (ZMod 2) H := by
    have hinj : Function.Injective W.subtype := Subtype.val_injective
    rw [(Submodule.equivMapOfInjective W.subtype hinj (LinearMap.ker Kmap)).symm.finrank_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker Kmap
    have hle : Module.finrank (ZMod 2) (LinearMap.range Kmap) ≤
        Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) := Submodule.finrank_le _
    have h2 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    omega
  have hex_v23 : ∃ v₂ ∈ H, ∃ v₃ ∈ H, βB v₂ v₃ = 1 := by
    by_contra hall
    push Not at hall
    have hβ0 : ∀ x ∈ H, ∀ y ∈ H, βB x y = 0 := by
      intro x hx y hy
      exact (zmod_two_eq_zero_or_one _).resolve_right (hall x hx y hy)
    have hker1 : Module.finrank (ZMod 2) (LinearMap.ker (goldLinearMap F 1)) = 1 := by
      have hker : LinearMap.ker (goldLinearMap F 1) = Submodule.span (ZMod 2) {(1 : F)} := by
        ext x
        rw [LinearMap.mem_ker, ker_goldLinearMap_eq hn (Nat.coprime_one_left _),
          Submodule.mem_span_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, zero_smul _ _⟩
          · exact ⟨1, one_smul _ _⟩
        · rintro ⟨c, rfl⟩
          rcases zmod_two_eq_zero_or_one c with rfl | rfl
          · exact Or.inl (zero_smul _ _)
          · exact Or.inr (one_smul _ _)
      rw [hker]
      exact finrank_span_singleton (one_ne_zero : (1 : F) ≠ 0)
    let T_H : H →ₗ[ZMod 2] F := (goldLinearMap F 1).comp H.subtype
    have hkerTH_le : Module.finrank (ZMod 2) (LinearMap.ker T_H) ≤ 1 := by
      have hsub : (LinearMap.ker T_H).map H.subtype ≤ LinearMap.ker (goldLinearMap F 1) := by
        rintro _ ⟨u, hu, rfl⟩
        exact hu
      have hinj : Function.Injective H.subtype := Subtype.val_injective
      rw [← (Submodule.equivMapOfInjective H.subtype hinj (LinearMap.ker T_H)).symm.finrank_eq,
        ← hker1]
      exact Submodule.finrank_mono hsub
    have hdimTH :
        Module.finrank (ZMod 2) H - 1 ≤ Module.finrank (ZMod 2) (LinearMap.range T_H) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker T_H
      omega
    let resH : F →ₗ[ZMod 2] Module.Dual (ZMod 2) H :=
      { toFun := fun x ↦
          { toFun := fun u ↦ Algebra.trace (ZMod 2) F (x * (u : F))
            map_add' := fun u₁ u₂ ↦ by simp [mul_add, map_add]
            map_smul' := fun c u ↦ by simp [map_smul] }
        map_add' := fun x₁ x₂ ↦ by
          apply LinearMap.ext; intro u; simp [add_mul, map_add]
        map_smul' := fun c x ↦ by
          apply LinearMap.ext; intro u; simp [map_smul] }
    have hTH_le_ker : LinearMap.range T_H ≤ LinearMap.ker resH := by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      rintro ⟨y, hy⟩
      change Algebra.trace (ZMod 2) F (goldLinearMap F 1 x * y) = 0
      have heq : Algebra.trace (ZMod 2) F (goldLinearMap F 1 x * y) = βB x y := by
        rw [goldLinearMap_apply, frobPow_natCast, show (2 ^ 1 : ℕ) = 2 by decide, add_mul, map_add]
        change Algebra.trace (ZMod 2) F (x ^ 2 * y) +
            Algebra.trace (ZMod 2) F (frobPow F (-1) x * y) =
          Algebra.trace (ZMod 2) F (x ^ 2 * y + x * y ^ 2)
        rw [map_add]
        congr 1
        rw [← trace_sq (frobPow F (-1) x * y), mul_pow, ← frobPow_one, frobPow_apply_neg]
      rw [heq, hβ0 x hx y hy]
    have hresH_surj : Function.Surjective resH := by
      let toDualF : F →ₗ[ZMod 2] Module.Dual (ZMod 2) F :=
        { toFun := fun x ↦
            { toFun := fun y ↦ Algebra.trace (ZMod 2) F (x * y)
              map_add' := fun y₁ y₂ ↦ by simp [mul_add, map_add]
              map_smul' := fun c y ↦ by simp [map_smul] }
          map_add' := fun x₁ x₂ ↦ by
            apply LinearMap.ext; intro y; simp [add_mul, map_add]
          map_smul' := fun c x ↦ by
            apply LinearMap.ext; intro y; simp [map_smul] }
      have htoDualF_inj : Function.Injective toDualF := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        by_contra hx0
        obtain ⟨y, hy⟩ := exists_trace_mul_ne_zero hx0
        exact hy (LinearMap.congr_fun hx y)
      have htoDualF_surj : Function.Surjective toDualF :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (Subspace.dual_finrank_eq (K := ZMod 2) (V := F)).symm).mp htoDualF_inj
      intro φ
      obtain ⟨p, hp⟩ := H.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype H)
      obtain ⟨x, hx⟩ := htoDualF_surj (φ.comp p)
      refine ⟨x, ?_⟩
      apply LinearMap.ext
      intro u
      have h1 : Algebra.trace (ZMod 2) F (x * (u : F)) = φ (p (H.subtype u)) :=
        LinearMap.congr_fun hx (u : F)
      change Algebra.trace (ZMod 2) F (x * (u : F)) = φ u
      rw [h1]
      exact congrArg φ (LinearMap.congr_fun hp u)
    have hdim_ker_resH :
        Module.finrank (ZMod 2) (LinearMap.ker resH) =
          Module.finrank (ZMod 2) F - Module.finrank (ZMod 2) H := by
      have hrn := LinearMap.finrank_range_add_finrank_ker resH
      rw [LinearMap.range_eq_top.mpr hresH_surj, finrank_top, Subspace.dual_finrank_eq] at hrn
      omega
    have hfin_le := Submodule.finrank_mono hTH_le_ker
    omega
  obtain ⟨v₂, hv₂H, v₃, hv₃H, hB23⟩ := hex_v23
  rcases hv₂H with ⟨⟨v₂', hv₂W⟩, hv₂K, rfl⟩
  rcases hv₃H with ⟨⟨v₃', hv₃W⟩, hv₃K, rfl⟩
  have hB02 : βB v₀ v₂' = 0 := congrArg Prod.fst hv₂K
  have hB12 : βB v₁ v₂' = 0 := congrArg Prod.snd hv₂K
  have hB03 : βB v₀ v₃' = 0 := congrArg Prod.fst hv₃K
  have hB13 : βB v₁ v₃' = 0 := congrArg Prod.snd hv₃K
  let v : Fin 4 → F := ![v₀, v₁, v₂', v₃']
  have hvW : ∀ j : Fin 4, Algebra.trace (ZMod 2) F (ξ ^ 2 * v j) = 0 := by
    intro j
    fin_cases j
    · exact hv₀W
    · exact hv₁W
    · exact hv₂W
    · exact hv₃W
  by_contra hlt
  push Not at hlt
  have hzero : ∑ s : Finset (Fin 4), degFourPerm ξ (∑ j ∈ s, v j) = 0 :=
    sum_powerset_eq_zero_of_algebraicDegree_lt hlt v
  let fA : F → F := fun w ↦ algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ξ * w ^ 3))
  let fB : F → F := fun w ↦ algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (1 * w ^ 3))
  let rest : F → F := fun w ↦
    w ^ 3 + w ^ 2 * fB w + ξ ^ 2 * (w ^ 2 * (fA w + fB w)) +
      w * fB w + ξ ^ 4 * (w * (fA w + fB w)) +
      (1 + ξ ^ 2 + ξ ^ 4) * fB w + ξ ^ 6 * (fA w + fB w)
  have hdeg_rest : FiniteField.algebraicDegree rest < 4 := by
    have hfA_deg : FiniteField.algebraicDegree fA ≤ 2 := algebraicDegree_trace_mul_cube_le_two ξ
    have hfB_deg : FiniteField.algebraicDegree fB ≤ 2 := algebraicDegree_trace_mul_cube_le_two 1
    have hdeg_x1 : FiniteField.algebraicDegree (fun w : F ↦ w) ≤ 1 := by
      have h := algebraicDegree_pow_le (F := F) 1
      simpa [FiniteField.binaryWeight_one] using h
    have hdeg_x2 : FiniteField.algebraicDegree (fun w : F ↦ w ^ 2) ≤ 1 := by
      have h := algebraicDegree_pow_le (F := F) 2
      have hbw2 : FiniteField.binaryWeight 2 = 1 := by
        rw [show (2 : ℕ) = 2 ^ 1 by decide, FiniteField.binaryWeight_two_pow]
      omega
    have hdeg_x3 : FiniteField.algebraicDegree (fun w : F ↦ w ^ 3) ≤ 2 := by
      have h := algebraicDegree_pow_le (F := F) 3
      have hbw3 : FiniteField.binaryWeight 3 = 2 := by
        rw [show (3 : ℕ) = 2 ^ 1 + 1 by decide,
          FiniteField.binaryWeight_two_pow_add_one (by decide)]
      omega
    have hAB : FiniteField.algebraicDegree (fun w ↦ fA w + fB w) ≤ 2 :=
      (FiniteField.algebraicDegree_add_le fA fB).trans (max_le hfA_deg hfB_deg)
    have hadd3 : ∀ {p q : F → F},
        FiniteField.algebraicDegree p ≤ 3 → FiniteField.algebraicDegree q ≤ 3 →
          FiniteField.algebraicDegree (fun w ↦ p w + q w) ≤ 3 := fun {p q} hp hq ↦
      (FiniteField.algebraicDegree_add_le p q).trans (max_le hp hq)
    have hle3 : FiniteField.algebraicDegree rest ≤ 3 := by
      refine hadd3 (hadd3 (hadd3 (hadd3 (hadd3
        (hadd3 (hdeg_x3.trans (by decide)) ?_) ?_) ?_) ?_) ?_) ?_
      · exact (algebraicDegree_mul_le _ _).trans (by omega)
      · exact (FiniteField.algebraicDegree_smul_le _ _).trans
          ((algebraicDegree_mul_le _ _).trans (by omega))
      · exact (algebraicDegree_mul_le _ _).trans (by omega)
      · exact (FiniteField.algebraicDegree_smul_le _ _).trans
          ((algebraicDegree_mul_le _ _).trans (by omega))
      · exact (FiniteField.algebraicDegree_smul_le _ _).trans (by omega)
      · exact (FiniteField.algebraicDegree_smul_le _ _).trans (by omega)
    omega
  have hval_on_W : ∀ s : Finset (Fin 4),
      degFourPerm ξ (∑ j ∈ s, v j) =
        rest (∑ j ∈ s, v j) + (ξ ^ 2 + ξ ^ 4) * (fA (∑ j ∈ s, v j) * fB (∑ j ∈ s, v j)) := by
    intro s
    set w := ∑ j ∈ s, v j
    have hLw : Algebra.trace (ZMod 2) F (ξ ^ 2 * w) = 0 := by
      rw [Finset.mul_sum, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ hvW j
    rw [degFourPerm_def, degFourPhi_two_eq hn h3 hξ hpoly w, hLw]
    simp only [zero_mul, add_zero]
    have hzmod_sq : ∀ t : ZMod 2, t * t = t := fun t ↦ by
      rcases zmod_two_eq_zero_or_one t with rfl | rfl <;> decide
    have hfA_sq : fA w ^ 2 = fA w := by
      dsimp only [fA]; rw [sq, ← map_mul, hzmod_sq]
    have hfB_sq : fB w ^ 2 = fB w := by
      dsimp only [fB]; rw [sq, ← map_mul, hzmod_sq]
    set u : F := fB w + ξ ^ 2 * (fA w + fB w)
    have hphi_u : w + algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (w ^ 3)) +
        ξ ^ 2 * algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ξ * w ^ 3) +
          Algebra.trace (ZMod 2) F (w ^ 3)) = w + u := by
      simp only [u, fA, fB, one_mul, map_add]; ring
    rw [hphi_u]
    have hu2 : u ^ 2 = fB w + ξ ^ 4 * (fA w + fB w) := by
      dsimp only [u]
      rw [CharTwo.add_sq, mul_pow, CharTwo.add_sq, hfA_sq, hfB_sq]
      ring
    have hcd : fB w * (fA w + fB w) = fB w + fA w * fB w := by
      rw [mul_add, ← sq, hfB_sq, mul_comm (fB w) (fA w), add_comm]
    have hu3 : u ^ 3 = (1 + ξ ^ 2 + ξ ^ 4) * fB w + (ξ ^ 2 + ξ ^ 4) * (fA w * fB w) +
        ξ ^ 6 * (fA w + fB w) := by
      calc
        u ^ 3 = u ^ 2 * u := by ring
        _ = (fB w + ξ ^ 4 * (fA w + fB w)) * (fB w + ξ ^ 2 * (fA w + fB w)) := by rw [hu2]
        _ = fB w ^ 2 + (ξ ^ 2 + ξ ^ 4) * (fB w * (fA w + fB w)) +
              ξ ^ 6 * ((fA w + fB w) ^ 2) := by ring
        _ = fB w + (ξ ^ 2 + ξ ^ 4) * (fB w + fA w * fB w) +
              ξ ^ 6 * (fA w + fB w) := by
            rw [hfB_sq, hcd, CharTwo.add_sq, hfA_sq, hfB_sq]
        _ = (1 + ξ ^ 2 + ξ ^ 4) * fB w + (ξ ^ 2 + ξ ^ 4) * (fA w * fB w) +
              ξ ^ 6 * (fA w + fB w) := by ring
    have hcube : (w + u) ^ 3 = w ^ 3 + w ^ 2 * u + w * u ^ 2 + u ^ 3 := by
      calc (w + u) ^ 3 = (w + u) ^ 2 * (w + u) := by ring
        _ = (w ^ 2 + u ^ 2) * (w + u) := by rw [CharTwo.add_sq]
        _ = w ^ 3 + w ^ 2 * u + w * u ^ 2 + u ^ 3 := by ring
    rw [hcube, hu2, hu3]
    dsimp only [rest, u]
    ring
  simp_rw [hval_on_W] at hzero
  rw [Finset.sum_add_distrib, sum_powerset_eq_zero_of_algebraicDegree_lt hdeg_rest v, zero_add,
    ← Finset.mul_sum] at hzero
  have hsum_AB :
      ∑ s : Finset (Fin 4), fA (∑ j ∈ s, v j) * fB (∑ j ∈ s, v j) =
        algebraMap (ZMod 2) F
          (βA v₀ v₁ * βB v₂' v₃' + βA v₀ v₂' * βB v₁ v₃' + βA v₀ v₃' * βB v₁ v₂' +
            βA v₂' v₃' * βB v₀ v₁ + βA v₁ v₃' * βB v₀ v₂' + βA v₁ v₂' * βB v₀ v₃') := by
    have hmap :
        ∑ s : Finset (Fin 4), fA (∑ j ∈ s, v j) * fB (∑ j ∈ s, v j) =
          algebraMap (ZMod 2) F
            (∑ s : Finset (Fin 4),
              Algebra.trace (ZMod 2) F (ξ * (∑ j ∈ s, v j) ^ 3) *
                Algebra.trace (ZMod 2) F (1 * (∑ j ∈ s, v j) ^ 3)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ (map_mul _ _ _).symm
    rw [hmap]
    apply congrArg (algebraMap (ZMod 2) F)
    let toSet : (Bool × Bool × Bool × Bool) → Finset (Fin 4) := fun b ↦
      Finset.univ.filter fun j : Fin 4 ↦
        (match j with
        | ⟨0, _⟩ => b.1
        | ⟨1, _⟩ => b.2.1
        | ⟨2, _⟩ => b.2.2.1
        | ⟨3, _⟩ => b.2.2.2) = true
    have htoSet_mem : ∀ (b : Bool × Bool × Bool × Bool),
        ((0 : Fin 4) ∈ toSet b ↔ b.1 = true) ∧
        ((1 : Fin 4) ∈ toSet b ↔ b.2.1 = true) ∧
        ((2 : Fin 4) ∈ toSet b ↔ b.2.2.1 = true) ∧
        ((3 : Fin 4) ∈ toSet b ↔ b.2.2.2 = true) := fun b ↦ by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [toSet]
    let eBool : (Bool × Bool × Bool × Bool) ≃ Finset (Fin 4) :=
      { toFun := toSet
        invFun := fun s ↦ (decide ((0 : Fin 4) ∈ s), decide ((1 : Fin 4) ∈ s),
          decide ((2 : Fin 4) ∈ s), decide ((3 : Fin 4) ∈ s))
        left_inv := fun ⟨c₀, c₁, c₂, c₃⟩ ↦ by
          obtain ⟨h0, h1, h2, h3⟩ := htoSet_mem (c₀, c₁, c₂, c₃)
          simp only [h0, h1, h2, h3]
          cases c₀ <;> cases c₁ <;> cases c₂ <;> cases c₃ <;> rfl
        right_inv := fun s ↦ by
          ext j
          fin_cases j <;> simp [toSet] }
    rw [← Fintype.sum_equiv eBool _ _ (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type]
    have hqA := fun s ↦ quad_trace_sum_fin4 (F := F) ξ v s
    have hqB := fun s ↦ quad_trace_sum_fin4 (F := F) 1 v s
    simp_rw [hqA, hqB]
    have hpf := pfaffian_zmod_two
      (Algebra.trace (ZMod 2) F (ξ * v 0 ^ 3)) (Algebra.trace (ZMod 2) F (ξ * v 1 ^ 3))
      (Algebra.trace (ZMod 2) F (ξ * v 2 ^ 3)) (Algebra.trace (ZMod 2) F (ξ * v 3 ^ 3))
      (Algebra.trace (ZMod 2) F (1 * v 0 ^ 3)) (Algebra.trace (ZMod 2) F (1 * v 1 ^ 3))
      (Algebra.trace (ZMod 2) F (1 * v 2 ^ 3)) (Algebra.trace (ZMod 2) F (1 * v 3 ^ 3))
      (βA v₀ v₁) (βA v₀ v₂') (βA v₀ v₃') (βA v₁ v₂') (βA v₁ v₃') (βA v₂' v₃')
      (βB v₀ v₁) (βB v₀ v₂') (βB v₀ v₃') (βB v₁ v₂') (βB v₁ v₃') (βB v₂' v₃')
    dsimp only at hpf
    rw [← hpf]
    refine Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦
      Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun c₃ _ ↦ ?_
    obtain ⟨hm0, hm1, hm2, hm3⟩ := htoSet_mem (c₀, c₁, c₂, c₃)
    simp only [eBool, Equiv.coe_fn_mk, hm0, hm1, hm2, hm3, Bool.and_eq_true, v, βA, βB, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change βA v₀ v₁ = 1 at hA01
  change βB v₀ v₁ = 0 at hB01
  change βB v₂' v₃' = 1 at hB23
  rw [hsum_AB, hA01, hB23, hB01, hB02, hB03, hB12, hB13] at hzero
  simp only [mul_one, mul_zero, add_zero, map_one] at hzero
  have hξ24 : ξ ^ 2 + ξ ^ 4 = ξ := by
    rw [h4eq]
    calc ξ ^ 2 + (ξ ^ 2 + ξ) = (ξ ^ 2 + ξ ^ 2) + ξ := by ring
      _ = ξ := by rw [add_self_eq_zero_of_algebra, zero_add]
  rw [hξ24] at hzero
  exact hξ0 hzero

/-- Exact algebraic degree `4`: for any finite field `F` of characteristic `2` with odd dimension
`n ≥ 9` divisible by `3` and `ξ ∈ 𝔽_{2^3} ⊆ F` satisfying `ξ^3 + ξ + 1 = 0`, the APN permutation
`degFourPerm ξ` has `algebraicDegree = 4`. -/
theorem algebraicDegree_degFourPerm_eq_four
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (h9 : 9 ≤ Module.finrank (ZMod 2) F)
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    (hpoly : ξ ^ 3 + ξ + 1 = 0) :
    FiniteField.algebraicDegree (degFourPerm ξ) = 4 :=
  le_antisymm (algebraicDegree_degFourPerm_le hn h3 hξ hpoly)
    (four_le_algebraicDegree_degFourPerm hn h3 h9 hξ hpoly)

end DegreeFourLowerBound

section Section62

/-- **Section 6.2 main application**: over any field `F` with `[F : 𝔽_2] = 9`,
`f(x) = x^3` has algebraic degree `2`, its compositional inverse `g(x) = x^{341}` is an APN
permutation of algebraic degree `5`, and the Proposition 5.1 / Proposition 2.2 construction yields
an explicit APN permutation `h` CCZ-equivalent to `f` of algebraic degree `4`, which is
EA-inequivalent to both `f` and `g`. -/
theorem section6_2_apn_degrees_two_four_five {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hfin : Module.finrank (ZMod 2) F = 9) :
    let f : F → F := FiniteField.goldFunction (F := F) 1
    let g : F → F := fun x ↦ x ^ 341
    (Function.IsAPN f ∧ Function.Bijective f ∧ FiniteField.algebraicDegree f = 2) ∧
    (Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      Function.IsAPN g ∧ Function.Bijective g ∧ Function.IsCCZEquiv f g ∧
      FiniteField.algebraicDegree g = 5) ∧
    (∃ h : F → F,
      Function.IsAPN h ∧ Function.Bijective h ∧ Function.IsCCZEquiv f h ∧
      FiniteField.algebraicDegree h = 4 ∧
      ¬ Function.IsEAEquiv h f ∧ ¬ Function.IsEAEquiv h g) := by
  dsimp only
  let f : F → F := FiniteField.goldFunction (F := F) 1
  let g : F → F := fun x ↦ x ^ 341
  have hn : Odd (Module.finrank (ZMod 2) F) := by rw [hfin]; exact ⟨4, rfl⟩
  have h3 : 3 ∣ Module.finrank (ZMod 2) F := by rw [hfin]; decide
  have h9 : 9 ≤ Module.finrank (ZMod 2) F := by omega
  have hi : Nat.Coprime 1 (Module.finrank (ZMod 2) F) := Nat.coprime_one_left _
  have hcard : Nat.card F = 512 := by
    rw [natCard_eq_two_pow_finrank F, hfin]
    norm_num
  have hf_apn : Function.IsAPN f := isAPN_goldFunction_of_odd_coprime hn hi
  have hf_bij : Function.Bijective f := bijective_goldFunction_of_odd hn 1
  have hf_deg : FiniteField.algebraicDegree f = 2 := by
    have hfun : f = fun x : F ↦ (1 : F) * x ^ 3 := funext fun x ↦ by
      simp [f, FiniteField.goldFunction_apply]
    have h := FiniteField.algebraicDegree_monomial_eq (one_ne_zero : (1 : F) ≠ 0) (i := 3)
      (by omega)
    have hbw3 : FiniteField.binaryWeight 3 = 2 := by
      rw [show (3 : ℕ) = 2 ^ 1 + 1 by decide, FiniteField.binaryWeight_two_pow_add_one (by decide)]
    rw [hfun, h, hbw3]
  have hpow512 : ∀ x : F, x ^ 512 = x := fun x ↦ by
    have h := pow_two_pow_finrank x
    rw [hfin] at h
    simpa using h
  have hpow1023 : ∀ x : F, x ^ 1023 = x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have h511 : x ^ 511 = 1 := by
        apply mul_right_cancel₀ hx
        rw [one_mul, ← pow_succ, hpow512 x]
      calc x ^ 1023 = (x ^ 511) ^ 2 * x := by ring
        _ = 1 ^ 2 * x := by rw [h511]
        _ = x := by simp
  have hgf : Function.LeftInverse g f := fun x ↦ by
    change (x ^ 3) ^ 341 = x
    rw [← pow_mul, hpow1023 x]
  have hfg : Function.RightInverse g f := fun x ↦ by
    change (x ^ 341) ^ 3 = x
    rw [← pow_mul, hpow1023 x]
  have hg_bij : Function.Bijective g := Function.bijective_iff_has_inverse.mpr ⟨f, hfg, hgf⟩
  have hg_ccz : Function.IsCCZEquiv f g := by
    let sw : (F × F) ≃ₗ[ZMod 2] (F × F) := LinearEquiv.prodComm (ZMod 2) F F
    refine ⟨sw.toAffineEquiv, ?_⟩
    ext ⟨u, v⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, LinearEquiv.coe_toAffineEquiv, sw,
      LinearEquiv.prodComm_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, h⟩
      have h1 : f x = u := congrArg Prod.fst h
      have h2 : x = v := congrArg Prod.snd h
      refine ⟨u, Prod.ext rfl ?_⟩
      rw [← h1, hgf x, h2]
    · rintro ⟨w, h⟩
      have h1 : w = u := congrArg Prod.fst h
      have h2 : g w = v := congrArg Prod.snd h
      refine ⟨(g w, f (g w)), ⟨g w, rfl⟩, ?_⟩
      rw [Prod.swap_prod_mk, hfg w, h2, h1]
  have hg_apn : Function.IsAPN g := hg_ccz.isAPN_iff.mp hf_apn
  have hg_deg : FiniteField.algebraicDegree g = 5 := by
    have hfun : g = fun x : F ↦ (1 : F) * x ^ 341 := funext fun x ↦ by simp [g]
    have h := FiniteField.algebraicDegree_monomial_eq (one_ne_zero : (1 : F) ≠ 0) (i := 341)
      (by omega)
    have hbw341 : FiniteField.binaryWeight 341 = 5 := by
      rw [show (341 : ℕ) = 2 * 170 + 1 by decide, FiniteField.binaryWeight_two_mul_add_one,
        show (170 : ℕ) = 2 * 85 by decide, FiniteField.binaryWeight_two_mul,
        show (85 : ℕ) = 2 * 42 + 1 by decide, FiniteField.binaryWeight_two_mul_add_one,
        show (42 : ℕ) = 2 * 21 by decide, FiniteField.binaryWeight_two_mul,
        show (21 : ℕ) = 2 * 10 + 1 by decide, FiniteField.binaryWeight_two_mul_add_one,
        show (10 : ℕ) = 2 * 5 by decide, FiniteField.binaryWeight_two_mul,
        show (5 : ℕ) = 2 * 2 + 1 by decide, FiniteField.binaryWeight_two_mul_add_one,
        show (2 : ℕ) = 2 * 1 by decide, FiniteField.binaryWeight_two_mul,
        FiniteField.binaryWeight_one]
    rw [hfun, h, hbw341]
  obtain ⟨ξ, hξ, _, _, hpoly⟩ := exists_mem_f8_cube_add_add_one (F := F) h3
  have hh_apn : Function.IsAPN (degFourPerm ξ) := isAPN_degFourPerm hn h3 hξ hpoly
  have hh_bij : Function.Bijective (degFourPerm ξ) := bijective_degFourPerm hn h3 hξ hpoly
  have hh_ccz : Function.IsCCZEquiv f (degFourPerm ξ) := isCCZEquiv_degFourPerm hn h3 hξ hpoly
  have hh_deg : FiniteField.algebraicDegree (degFourPerm ξ) = 4 :=
    algebraicDegree_degFourPerm_eq_four hn h3 h9 hξ hpoly
  have hh_not_ea_f : ¬ Function.IsEAEquiv (degFourPerm ξ) f := by
    intro hea
    have heq := algebraicDegree_eq_of_isEAEquiv hea (by omega)
    omega
  have hh_not_ea_g : ¬ Function.IsEAEquiv (degFourPerm ξ) g := by
    intro hea
    have heq := algebraicDegree_eq_of_isEAEquiv hea (by omega)
    omega
  exact ⟨⟨hf_apn, hf_bij, hf_deg⟩, ⟨hgf, hfg, hg_apn, hg_bij, hg_ccz, hg_deg⟩,
    ⟨degFourPerm ξ, hh_apn, hh_bij, hh_ccz, hh_deg, hh_not_ea_f, hh_not_ea_g⟩⟩

/-- Concrete instantiation of Section 6.2 on `GaloisField 2 9`: APN permutations of algebraic
degrees `2`, `4`, and `5` in the CCZ-class of `f(x) = x^3`, with the degree-`4` permutation
EA-inequivalent to both `x^3` and `x^{341}`. -/
theorem section6_2_apn_degrees_two_four_five_galoisField_nine :
    let F := GaloisField 2 9
    let f : F → F := FiniteField.goldFunction (F := F) 1
    let g : F → F := fun x ↦ x ^ 341
    (Function.IsAPN f ∧ Function.Bijective f ∧ FiniteField.algebraicDegree f = 2) ∧
    (Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      Function.IsAPN g ∧ Function.Bijective g ∧ Function.IsCCZEquiv f g ∧
      FiniteField.algebraicDegree g = 5) ∧
    (∃ h : F → F,
      Function.IsAPN h ∧ Function.Bijective h ∧ Function.IsCCZEquiv f h ∧
      FiniteField.algebraicDegree h = 4 ∧
      ¬ Function.IsEAEquiv h f ∧ ¬ Function.IsEAEquiv h g) :=
  section6_2_apn_degrees_two_four_five (finrank_galoisField_two 9 (by decide))

end Section62

end Papers.arxiv_2110_15582
