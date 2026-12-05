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

public import Papers.arxiv_2110_15582.AlgebraicDegree
public import Papers.arxiv_2110_15582.TrivialIntersections

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum

/-!
# Explicit Degree-4 APN Permutation from Proposition 5.1 (Section 6.2)

For a finite field `F` of characteristic `2` with odd dimension `n` divisible by `3` and an element
`ξ ∈ 𝔽_{2^3} ⊆ F` satisfying `ξ^3 + ξ + 1 = 0`, we construct the explicit permutation
`degFourPerm ξ` arising from Proposition 5.1 and Proposition 2.2 applied to the Gold function
`f(x) = x^3` and the trivially intersecting WZ space pair `(xiWZSpace 1 ξ 1, Z_{0b})`.

We prove:
- `trace_mul_xiWZAdjoint`: `xiWZAdjoint ξ` is the trace-adjoint of `xiWZMap 1 ξ 1`.
- `degFourPhi_two_eq` & `degFourPhi_comp_three`: explicit closed form for `φ₁ ∘ φ₁` and `φ₁^3 = id`.
- `bijective_degFourPerm`, `isCCZEquiv_degFourPerm`, `isAPN_degFourPerm`: `degFourPerm ξ` is an
  APN permutation CCZ-equivalent to `x ↦ x^3`.
- `algebraicDegree_degFourPerm_le`: its algebraic degree is at most `4`.
-/

public section

namespace Papers.arxiv_2110_15582

section DegreeFourDefs

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The trace-adjoint `F →ₗ[ZMod 2] F` of `xiWZMap 1 ξ 1`:
`xiWZAdjoint ξ y = Tr(ξ y) + ξ^2 Tr(y)`. -/
noncomputable def xiWZAdjoint (ξ : F) : F →ₗ[ZMod 2] F where
  toFun y :=
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ξ * y)) +
      ξ ^ 2 * algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F y)
  map_add' y₁ y₂ := by
    simp only [mul_add, map_add]
    ring
  map_smul' c y := by
    rw [mul_smul_comm, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
      RingHom.map_mul, RingHom.map_mul, RingHom.id_apply, Algebra.smul_def]
    ring

/-- Evaluation of `xiWZAdjoint`. -/
@[simp]
theorem xiWZAdjoint_apply (ξ y : F) :
    xiWZAdjoint ξ y =
      algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ξ * y)) +
        ξ ^ 2 * algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F y) := by rfl

/-- The first-coordinate map `φ₁(x) = x + g*(x^3)` arising from Proposition 2.2 applied
to the trivially intersecting WZ space pair `(xiWZSpace 1 ξ 1, Z_{0b})` of Proposition 5.1. -/
noncomputable def degFourPhi (ξ x : F) : F :=
  x + xiWZAdjoint ξ (x ^ 3)

/-- Definitional unfolding of `degFourPhi`. -/
theorem degFourPhi_def (ξ x : F) :
    degFourPhi ξ x = x + xiWZAdjoint ξ (x ^ 3) := by rfl

/-- The explicit permutation `h(w) = (φ₁(φ₁(w)))^3` CCZ-equivalent to `f(x) = x^3`
obtained from Proposition 5.1 and Proposition 2.2. -/
noncomputable def degFourPerm (ξ w : F) : F :=
  (degFourPhi ξ (degFourPhi ξ w)) ^ 3

/-- Definitional unfolding of `degFourPerm`. -/
theorem degFourPerm_def (ξ w : F) :
    degFourPerm ξ w = (degFourPhi ξ (degFourPhi ξ w)) ^ 3 := by rfl

end DegreeFourDefs

section DegreeFourConstruction

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

omit [Finite F] in
/-- `xiWZAdjoint ξ` is the trace-adjoint of `xiWZMap 1 ξ 1`, connecting the explicit CCZ
equivalence directly to the WZ space `xiWZSpace 1 ξ 1` of Proposition 5.1. -/
theorem trace_mul_xiWZAdjoint (ξ x y : F) :
    Algebra.trace (ZMod 2) F (x * xiWZAdjoint ξ y) =
      Algebra.trace (ZMod 2) F (xiWZMap 1 ξ 1 x * y) := by
  rw [xiWZAdjoint_apply, xiWZMap_apply]
  simp only [one_pow, inv_one, one_mul, mul_one, mul_add, add_mul, map_add]
  have h1 : ∀ (a : F) (t : ZMod 2),
      Algebra.trace (ZMod 2) F (a * algebraMap (ZMod 2) F t) =
        t * Algebra.trace (ZMod 2) F a := by
    intro a t
    rw [mul_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  have h2 :
      Algebra.trace (ZMod 2) F
          (x * (ξ ^ 2 * algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F y))) =
        Algebra.trace (ZMod 2) F y * Algebra.trace (ZMod 2) F (ξ ^ 2 * x) := by
    rw [← mul_assoc, h1, mul_comm x (ξ ^ 2)]
  have h3 :
      Algebra.trace (ZMod 2) F (ξ * algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F x) * y) =
        Algebra.trace (ZMod 2) F x * Algebra.trace (ZMod 2) F (ξ * y) := by
    rw [show ξ * algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F x) * y =
        (ξ * y) * algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F x) by ring, h1]
  have h4 :
      Algebra.trace (ZMod 2) F
          (algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ξ ^ 2 * x)) * y) =
        Algebra.trace (ZMod 2) F (ξ ^ 2 * x) * Algebra.trace (ZMod 2) F y := by
    rw [mul_comm, h1]
  have hpow : ξ ^ 2 ^ 1 = ξ ^ 2 := by norm_num
  rw [hpow, h1, h2, h3, h4, mul_comm (Algebra.trace (ZMod 2) F (ξ * y)),
    mul_comm (Algebra.trace (ZMod 2) F y)]

private lemma trace_eq_sum_f8_of_odd_dvd_three
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    {e : F} (he : e ∈ IntermediateField.frobeniusPow (ZMod 2) F 3) :
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F e) = e + e ^ 2 + e ^ 4 := by
  have : CharP F 2 := charP_two_of_algebra F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h8 : e ^ 8 = e := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at he
    simpa using he
  have hpow3 : ∀ t : ℕ, e ^ 2 ^ (3 * t) = e := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [mul_add, mul_one, pow_add, pow_mul, ih]
      simpa using h8
  have htr_sum : algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F e) =
      ∑ j ∈ Finset.range (Module.finrank (ZMod 2) F), e ^ 2 ^ j := by
    have hsum : ∀ (alg : Algebra (ZMod 2) F),
        @algebraMap (ZMod 2) F _ _ alg (@Algebra.trace (ZMod 2) F _ _ alg e) =
          ∑ j ∈ Finset.range (@Module.finrank (ZMod 2) F _ _ (@Algebra.toModule _ _ _ _ alg)),
            e ^ 2 ^ j := by
      intro alg
      have halg : alg = ZMod.algebra F 2 := by
        refine Algebra.algebra_ext alg (ZMod.algebra F 2) fun c ↦ ?_
        rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp
      subst halg
      exact FiniteField.algebraMap_trace_zmod_eq_sum_pow 2 e
    exact hsum ‹Algebra (ZMod 2) F›
  rcases h3 with ⟨k, hk⟩
  have hk_odd : Odd k := by
    rcases hn with ⟨m, hm⟩
    exact Nat.odd_iff.mpr (by omega)
  have hblock : ∀ t : ℕ,
      ∑ j ∈ Finset.range (3 * t), e ^ 2 ^ j = t • (e + e ^ 2 + e ^ 4) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, succ_nsmul]
      have h0 : e ^ 2 ^ (3 * t) = e := hpow3 t
      have h1 : e ^ 2 ^ (3 * t + 1) = e ^ 2 := by
        rw [pow_succ, pow_mul, h0]
      have h2 : e ^ 2 ^ (3 * t + 2) = e ^ 4 := by
        rw [pow_add, pow_mul, h0]
        norm_num
      rw [h0, h1, h2]
      ring
  rw [htr_sum, hk, hblock]
  rcases hk_odd with ⟨m, rfl⟩
  rw [add_nsmul, one_nsmul, mul_nsmul, two_nsmul, CharTwo.add_self_eq_zero, smul_zero, zero_add]

private lemma trace_one_eq_one (hn : Odd (Module.finrank (ZMod 2) F)) :
    Algebra.trace (ZMod 2) F (1 : F) = 1 := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  have h1 : (1 : F) = algebraMap (ZMod 2) F 1 := (map_one _).symm
  rw [h1, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  rcases hn with ⟨m, hm⟩
  rw [hm]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul, zero_add]

private lemma f8_trace_values
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    (hpoly : ξ ^ 3 + ξ + 1 = 0) :
    ξ ^ 3 = ξ + 1 ∧ ξ ^ 4 = ξ ^ 2 + ξ ∧ ξ ^ 5 = ξ ^ 2 + ξ + 1 ∧ ξ ^ 6 = ξ ^ 2 + 1 ∧
      Algebra.trace (ZMod 2) F ξ = 0 ∧ Algebra.trace (ZMod 2) F (ξ ^ 2) = 0 ∧
      Algebra.trace (ZMod 2) F (ξ ^ 3) = 1 ∧ Algebra.trace (ZMod 2) F (ξ ^ 4) = 0 ∧
      Algebra.trace (ZMod 2) F (ξ ^ 5) = 1 ∧ Algebra.trace (ZMod 2) F (ξ ^ 6) = 1 := by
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
  have htr1 : Algebra.trace (ZMod 2) F (1 : F) = 1 := trace_one_eq_one hn
  have htrξ : Algebra.trace (ZMod 2) F ξ = 0 := by
    apply (algebraMap (ZMod 2) F).injective
    rw [trace_eq_sum_f8_of_odd_dvd_three hn h3 hξ, map_zero, h4eq]
    calc ξ + ξ ^ 2 + (ξ ^ 2 + ξ) = (ξ + ξ) + (ξ ^ 2 + ξ ^ 2) := by ring
      _ = 0 := by rw [add_self_eq_zero_of_algebra, add_self_eq_zero_of_algebra, add_zero]
  have htrξ2 : Algebra.trace (ZMod 2) F (ξ ^ 2) = 0 := by rw [trace_sq, htrξ]
  have htrξ3 : Algebra.trace (ZMod 2) F (ξ ^ 3) = 1 := by
    rw [h3eq, map_add, htrξ, htr1, zero_add]
  have htrξ4 : Algebra.trace (ZMod 2) F (ξ ^ 4) = 0 := by
    rw [show ξ ^ 4 = (ξ ^ 2) ^ 2 by ring, trace_sq, htrξ2]
  have htrξ5 : Algebra.trace (ZMod 2) F (ξ ^ 5) = 1 := by
    rw [h5eq, map_add, map_add, htrξ2, htrξ, htr1, zero_add, zero_add]
  have htrξ6 : Algebra.trace (ZMod 2) F (ξ ^ 6) = 1 := by
    rw [h6eq, map_add, htrξ2, htr1, zero_add]
  exact ⟨h3eq, h4eq, h5eq, h6eq, htrξ, htrξ2, htrξ3, htrξ4, htrξ5, htrξ6⟩

private lemma trace_step_degFourPhi
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    (hpoly : ξ ^ 3 + ξ + 1 = 0) (w : F) :
    let a := Algebra.trace (ZMod 2) F (ξ * w ^ 3)
    let b := Algebra.trace (ZMod 2) F (w ^ 3)
    let l := Algebra.trace (ZMod 2) F (ξ ^ 2 * w)
    Algebra.trace (ZMod 2) F (ξ ^ 2 * degFourPhi ξ w) = l ∧
    Algebra.trace (ZMod 2) F ((degFourPhi ξ w) ^ 3) = a + l * b ∧
    Algebra.trace (ZMod 2) F (ξ * (degFourPhi ξ w) ^ 3) = a + b + l * a := by
  have : CharP F 2 := charP_two_of_algebra F
  let E := IntermediateField.frobeniusPow (ZMod 2) F 3
  obtain ⟨h3eq, h4eq, h5eq, h6eq, htrξ, htrξ2, htrξ3, htrξ4, htrξ5, htrξ6⟩ :=
    f8_trace_values hn h3 hξ hpoly
  have h7eq : ξ ^ 7 = 1 := by
    calc ξ ^ 7 = ξ * ξ ^ 6 := by ring
      _ = ξ * (ξ ^ 2 + 1) := by rw [h6eq]
      _ = ξ ^ 3 + ξ := by ring
      _ = (ξ + 1) + ξ := by rw [h3eq]
      _ = 1 + (ξ + ξ) := by ring
      _ = 1 := by rw [add_self_eq_zero_of_algebra, add_zero]
  dsimp only
  set a := Algebra.trace (ZMod 2) F (ξ * w ^ 3)
  set b := Algebra.trace (ZMod 2) F (w ^ 3)
  set l := Algebra.trace (ZMod 2) F (ξ ^ 2 * w)
  set u : F := algebraMap (ZMod 2) F a + ξ ^ 2 * algebraMap (ZMod 2) F b
  have hphi : degFourPhi ξ w = w + u := rfl
  have hcube : (w + u) ^ 3 = w ^ 3 + w ^ 2 * u + w * u ^ 2 + u ^ 3 := by
    calc (w + u) ^ 3 = (w + u) ^ 2 * (w + u) := by ring
      _ = (w ^ 2 + u ^ 2) * (w + u) := by rw [CharTwo.add_sq]
      _ = w ^ 3 + w ^ 2 * u + w * u ^ 2 + u ^ 3 := by ring
  have htr_sq_f8 : ∀ c : F, c ∈ E →
      Algebra.trace (ZMod 2) F (c * w ^ 2) = Algebra.trace (ZMod 2) F (c ^ 4 * w) := by
    intro c hc
    have h8c : c ^ 8 = c := by
      rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hc
      simpa using hc
    rw [← trace_sq (c ^ 4 * w), mul_pow, ← pow_mul, h8c]
  have htr1 : Algebra.trace (ZMod 2) F (1 : F) = 1 := trace_one_eq_one hn
  have hL : Algebra.trace (ZMod 2) F (ξ ^ 2 * (w + u)) = l := by
    rw [mul_add, map_add]
    have huL : Algebra.trace (ZMod 2) F (ξ ^ 2 * u) = 0 := by
      simp only [u, mul_add, map_add]
      rcases zmod_two_eq_zero_or_one a with ha | ha <;>
        rcases zmod_two_eq_zero_or_one b with hb | hb <;>
        simp [ha, hb, ← pow_add, htrξ2, htrξ4]
    rw [huL, add_zero]
  refine ⟨hL, ?_, ?_⟩
  · rw [hphi, hcube, map_add, map_add, map_add]
    have h1 : Algebra.trace (ZMod 2) F (w ^ 2 * u + w * u ^ 2) = l * b := by
      rcases zmod_two_eq_zero_or_one a with ha | ha <;>
        rcases zmod_two_eq_zero_or_one b with hb | hb
      · simp [u, ha, hb]
      · have hu1 : u = ξ ^ 2 := by simp [u, ha, hb]
        rw [hu1, map_add, mul_comm (w ^ 2), htr_sq_f8 (ξ ^ 2) (pow_mem hξ 2),
          show (ξ ^ 2) ^ 4 = ξ ^ 8 by ring,
          show ξ ^ 8 = ξ by rw [show ξ ^ 8 = ξ ^ 7 * ξ by ring, h7eq, one_mul],
          show w * (ξ ^ 2) ^ 2 = ξ ^ 4 * w by ring, ← map_add, ← add_mul, h4eq,
          show ξ + (ξ ^ 2 + ξ) = ξ ^ 2 + (ξ + ξ) by ring, add_self_eq_zero_of_algebra, add_zero]
        simp [hb, l]
      · have hu1 : u = 1 := by simp [u, ha, hb]
        rw [hu1, mul_one, one_pow, mul_one, map_add, trace_sq, CharTwo.add_self_eq_zero]
        simp [hb]
      · have hu1 : u = 1 + ξ ^ 2 := by simp [u, ha, hb]
        have hu1_mem : 1 + ξ ^ 2 ∈ E := E.add_mem E.one_mem (pow_mem hξ 2)
        have hsq : (1 + ξ ^ 2) ^ 2 = 1 + ξ ^ 4 := by
          rw [CharTwo.add_sq, one_pow]; ring
        have h4u : (1 + ξ ^ 2) ^ 4 = 1 + ξ := by
          rw [show (1 + ξ ^ 2) ^ 4 = ((1 + ξ ^ 2) ^ 2) ^ 2 by ring, hsq, CharTwo.add_sq,
            one_pow, show (ξ ^ 4) ^ 2 = ξ ^ 7 * ξ by ring, h7eq, one_mul]
        rw [hu1, map_add, mul_comm (w ^ 2), htr_sq_f8 _ hu1_mem, h4u, hsq,
          mul_comm w (1 + ξ ^ 4), ← map_add, ← add_mul, h4eq]
        have hsimp : 1 + ξ + (1 + (ξ ^ 2 + ξ)) = ξ ^ 2 := by
          calc 1 + ξ + (1 + (ξ ^ 2 + ξ)) = ξ ^ 2 + (1 + 1) + (ξ + ξ) := by ring
            _ = ξ ^ 2 := by
                rw [add_self_eq_zero_of_algebra, add_self_eq_zero_of_algebra, add_zero, add_zero]
        rw [hsimp]
        simp [hb, l]
    have h2 : Algebra.trace (ZMod 2) F (u ^ 3) = a + b := by
      rcases zmod_two_eq_zero_or_one a with ha | ha <;>
        rcases zmod_two_eq_zero_or_one b with hb | hb
      · simp [u, ha, hb]
      · have hu1 : u = ξ ^ 2 := by simp [u, ha, hb]
        rw [hu1, show (ξ ^ 2) ^ 3 = ξ ^ 6 by ring, htrξ6, ha, hb]; decide
      · have hu1 : u = 1 := by simp [u, ha, hb]
        rw [hu1, one_pow, htr1, ha, hb]; decide
      · have hu1 : u = 1 + ξ ^ 2 := by simp [u, ha, hb]
        have hcu : (1 + ξ ^ 2) ^ 3 = 1 + ξ ^ 2 + ξ ^ 4 + ξ ^ 6 := by
          calc (1 + ξ ^ 2) ^ 3 = (1 + ξ ^ 2) ^ 2 * (1 + ξ ^ 2) := by ring
            _ = (1 + ξ ^ 4) * (1 + ξ ^ 2) := by rw [CharTwo.add_sq, one_pow]; ring
            _ = 1 + ξ ^ 2 + ξ ^ 4 + ξ ^ 6 := by ring
        rw [hu1, hcu, map_add, map_add, map_add, htr1, htrξ2, htrξ4, htrξ6, ha, hb]; decide
    rw [add_assoc (Algebra.trace (ZMod 2) F (w ^ 3)), ← map_add, h1, h2]
    change b + l * b + (a + b) = a + l * b
    calc b + l * b + (a + b) = a + l * b + (b + b) := by ring
      _ = a + l * b := by rw [CharTwo.add_self_eq_zero, add_zero]
  · rw [hphi, hcube, mul_add, mul_add, mul_add, map_add, map_add, map_add]
    have h1 : Algebra.trace (ZMod 2) F (ξ * (w ^ 2 * u) + ξ * (w * u ^ 2)) = l * a := by
      rcases zmod_two_eq_zero_or_one a with ha | ha <;>
        rcases zmod_two_eq_zero_or_one b with hb | hb
      · simp [u, ha, hb]
      · have hu1 : u = ξ ^ 2 := by simp [u, ha, hb]
        rw [hu1, show ξ * (w ^ 2 * ξ ^ 2) = ξ ^ 3 * w ^ 2 by ring,
          show ξ * (w * (ξ ^ 2) ^ 2) = ξ ^ 5 * w by ring, map_add,
          htr_sq_f8 (ξ ^ 3) (pow_mem hξ 3),
          show (ξ ^ 3) ^ 4 = ξ ^ 7 * ξ ^ 5 by ring, h7eq, one_mul,
          CharTwo.add_self_eq_zero, ha, mul_zero]
      · have hu1 : u = 1 := by simp [u, ha, hb]
        rw [hu1, mul_one, one_pow, mul_one, map_add, htr_sq_f8 ξ hξ, ← map_add, ← add_mul, h4eq,
          show (ξ ^ 2 + ξ) + ξ = ξ ^ 2 + (ξ + ξ) by ring, add_self_eq_zero_of_algebra, add_zero]
        simp [ha, l]
      · have hu1 : u = 1 + ξ ^ 2 := by simp [u, ha, hb]
        have hsq : (1 + ξ ^ 2) ^ 2 = 1 + ξ ^ 4 := by
          rw [CharTwo.add_sq, one_pow]; ring
        have hmem : ξ * (1 + ξ ^ 2) ∈ E :=
          E.mul_mem hξ (E.add_mem E.one_mem (pow_mem hξ 2))
        have h4e : (ξ * (1 + ξ ^ 2)) ^ 4 = ξ ^ 4 + ξ ^ 5 := by
          rw [mul_pow, show (1 + ξ ^ 2) ^ 4 = ((1 + ξ ^ 2) ^ 2) ^ 2 by ring, hsq,
            CharTwo.add_sq, one_pow, show (ξ ^ 4) ^ 2 = ξ ^ 7 * ξ by ring, h7eq, one_mul,
            mul_add, mul_one, ← pow_succ]
        rw [hu1, show ξ * (w ^ 2 * (1 + ξ ^ 2)) = (ξ * (1 + ξ ^ 2)) * w ^ 2 by ring,
          show ξ * (w * (1 + ξ ^ 2) ^ 2) = (ξ + ξ ^ 5) * w by rw [hsq]; ring,
          map_add, htr_sq_f8 _ hmem, h4e, ← map_add, ← add_mul, h4eq]
        have hsimp : (ξ ^ 2 + ξ + ξ ^ 5) + (ξ + ξ ^ 5) = ξ ^ 2 := by
          calc (ξ ^ 2 + ξ + ξ ^ 5) + (ξ + ξ ^ 5) = ξ ^ 2 + (ξ + ξ) + (ξ ^ 5 + ξ ^ 5) := by ring
            _ = ξ ^ 2 := by
                rw [add_self_eq_zero_of_algebra, add_self_eq_zero_of_algebra, add_zero, add_zero]
        rw [hsimp]
        simp [ha, l]
    have h2 : Algebra.trace (ZMod 2) F (ξ * u ^ 3) = b := by
      rcases zmod_two_eq_zero_or_one a with ha | ha <;>
        rcases zmod_two_eq_zero_or_one b with hb | hb
      · simp [u, ha, hb]
      · have hu1 : u = ξ ^ 2 := by simp [u, ha, hb]
        rw [hu1, show ξ * (ξ ^ 2) ^ 3 = ξ ^ 7 by ring, h7eq, htr1, hb]
      · have hu1 : u = 1 := by simp [u, ha, hb]
        rw [hu1, one_pow, mul_one, htrξ, hb]
      · have hu1 : u = 1 + ξ ^ 2 := by simp [u, ha, hb]
        have hcu : ξ * (1 + ξ ^ 2) ^ 3 = ξ + ξ ^ 3 + ξ ^ 5 + ξ ^ 7 := by
          calc ξ * (1 + ξ ^ 2) ^ 3 = ξ * ((1 + ξ ^ 2) ^ 2 * (1 + ξ ^ 2)) := by ring
            _ = ξ * ((1 + ξ ^ 4) * (1 + ξ ^ 2)) := by rw [CharTwo.add_sq, one_pow]; ring
            _ = ξ + ξ ^ 3 + ξ ^ 5 + ξ ^ 7 := by ring
        rw [hu1, hcu, h7eq, map_add, map_add, map_add, htrξ, htrξ3, htrξ5, htr1, hb]; decide
    rw [add_assoc (Algebra.trace (ZMod 2) F (ξ * w ^ 3)), ← map_add, h1, h2]
    change a + l * a + b = a + b + l * a
    ring

/-- Explicit formula for `degFourPhi ξ (degFourPhi ξ w)`:
`φ₁(φ₁(w)) = w + (B + L A) + ξ^2 (A + B + L B)`. -/
theorem degFourPhi_two_eq
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    (hpoly : ξ ^ 3 + ξ + 1 = 0) (w : F) :
    let a := Algebra.trace (ZMod 2) F (ξ * w ^ 3)
    let b := Algebra.trace (ZMod 2) F (w ^ 3)
    let l := Algebra.trace (ZMod 2) F (ξ ^ 2 * w)
    degFourPhi ξ (degFourPhi ξ w) =
      w + algebraMap (ZMod 2) F (b + l * a) +
        ξ ^ 2 * algebraMap (ZMod 2) F (a + b + l * b) := by
  obtain ⟨_, hB, hA⟩ := trace_step_degFourPhi hn h3 hξ hpoly w
  dsimp only
  rw [degFourPhi_def, xiWZAdjoint_apply, hB, hA, degFourPhi_def, xiWZAdjoint_apply]
  set a := Algebra.trace (ZMod 2) F (ξ * w ^ 3)
  set b := Algebra.trace (ZMod 2) F (w ^ 3)
  set l := Algebra.trace (ZMod 2) F (ξ ^ 2 * w)
  have h1 : algebraMap (ZMod 2) F a + algebraMap (ZMod 2) F (a + b + l * a) =
      algebraMap (ZMod 2) F (b + l * a) := by
    rw [← map_add]
    congr 1
    calc a + (a + b + l * a) = (a + a) + (b + l * a) := by ring
      _ = b + l * a := by rw [CharTwo.add_self_eq_zero, zero_add]
  have h2 : algebraMap (ZMod 2) F b + algebraMap (ZMod 2) F (a + l * b) =
      algebraMap (ZMod 2) F (a + b + l * b) := by
    rw [← map_add]
    congr 1
    ring
  calc
    w + (algebraMap (ZMod 2) F a + ξ ^ 2 * algebraMap (ZMod 2) F b) +
        (algebraMap (ZMod 2) F (a + b + l * a) + ξ ^ 2 * algebraMap (ZMod 2) F (a + l * b))
        = w + (algebraMap (ZMod 2) F a + algebraMap (ZMod 2) F (a + b + l * a)) +
            ξ ^ 2 * (algebraMap (ZMod 2) F b + algebraMap (ZMod 2) F (a + l * b)) := by ring
    _ = w + algebraMap (ZMod 2) F (b + l * a) +
          ξ ^ 2 * algebraMap (ZMod 2) F (a + b + l * b) := by rw [h1, h2]

/-- `φ₁` has order `3`: `degFourPhi ξ (degFourPhi ξ (degFourPhi ξ w)) = w`. -/
theorem degFourPhi_comp_three
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    (hpoly : ξ ^ 3 + ξ + 1 = 0) (w : F) :
    degFourPhi ξ (degFourPhi ξ (degFourPhi ξ w)) = w := by
  obtain ⟨hL1, hB1, hA1⟩ := trace_step_degFourPhi hn h3 hξ hpoly w
  obtain ⟨_, hB2, hA2⟩ := trace_step_degFourPhi hn h3 hξ hpoly (degFourPhi ξ w)
  rw [hL1, hB1, hA1] at hB2 hA2
  rw [degFourPhi_def, xiWZAdjoint_apply, hB2, hA2, degFourPhi_two_eq hn h3 hξ hpoly w]
  set a := Algebra.trace (ZMod 2) F (ξ * w ^ 3)
  set b := Algebra.trace (ZMod 2) F (w ^ 3)
  set l := Algebra.trace (ZMod 2) F (ξ ^ 2 * w)
  have h1 : b + l * a + (a + b + l * a + (a + l * b) + l * (a + b + l * a)) = 0 := by
    rcases zmod_two_eq_zero_or_one a with ha | ha <;>
      rcases zmod_two_eq_zero_or_one b with hb | hb <;>
      rcases zmod_two_eq_zero_or_one l with hl | hl <;> simp [ha, hb, hl]
  have h2 : a + b + l * b + (a + b + l * a + l * (a + l * b)) = 0 := by
    rcases zmod_two_eq_zero_or_one a with ha | ha <;>
      rcases zmod_two_eq_zero_or_one b with hb | hb <;>
      rcases zmod_two_eq_zero_or_one l with hl | hl <;> simp [ha, hb, hl]
  have hsum1 : algebraMap (ZMod 2) F (b + l * a) +
      algebraMap (ZMod 2) F (a + b + l * a + (a + l * b) + l * (a + b + l * a)) = 0 := by
    rw [← map_add, h1, map_zero]
  have hsum2 : algebraMap (ZMod 2) F (a + b + l * b) +
      algebraMap (ZMod 2) F (a + b + l * a + l * (a + l * b)) = 0 := by
    rw [← map_add, h2, map_zero]
  calc
    w + algebraMap (ZMod 2) F (b + l * a) + ξ ^ 2 * algebraMap (ZMod 2) F (a + b + l * b) +
        (algebraMap (ZMod 2) F (a + b + l * a + (a + l * b) + l * (a + b + l * a)) +
          ξ ^ 2 * algebraMap (ZMod 2) F (a + b + l * a + l * (a + l * b)))
        = w + (algebraMap (ZMod 2) F (b + l * a) +
              algebraMap (ZMod 2) F (a + b + l * a + (a + l * b) + l * (a + b + l * a))) +
            ξ ^ 2 * (algebraMap (ZMod 2) F (a + b + l * b) +
              algebraMap (ZMod 2) F (a + b + l * a + l * (a + l * b))) := by ring
    _ = w := by rw [hsum1, hsum2, mul_zero, add_zero, add_zero]

/-- `degFourPerm ξ` is a bijection on `F`. -/
theorem bijective_degFourPerm
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    (hpoly : ξ ^ 3 + ξ + 1 = 0) :
    Function.Bijective (degFourPerm ξ) := by
  have hphi_bij : Function.Bijective (degFourPhi ξ) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun w ↦ degFourPhi ξ (degFourPhi ξ w),
        fun w ↦ degFourPhi_comp_three hn h3 hξ hpoly w,
        fun w ↦ degFourPhi_comp_three hn h3 hξ hpoly w⟩
  have hcube_bij : Function.Bijective (FiniteField.goldFunction (F := F) 1) :=
    bijective_goldFunction_of_odd hn 1
  exact hcube_bij.comp (hphi_bij.comp hphi_bij)

/-- `degFourPerm ξ` is CCZ-equivalent to the Gold function `f(x) = x^3`. -/
theorem isCCZEquiv_degFourPerm
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    (hpoly : ξ ^ 3 + ξ + 1 = 0) :
    Function.IsCCZEquiv (FiniteField.goldFunction (F := F) 1) (degFourPerm ξ) := by
  let M : (F × F) ≃ₗ[ZMod 2] (F × F) :=
    { toFun := fun p ↦ (p.1 + xiWZAdjoint ξ p.2, p.2)
      invFun := fun p ↦ (p.1 + xiWZAdjoint ξ p.2, p.2)
      left_inv := fun p ↦ Prod.ext (by simp [add_assoc]) rfl
      right_inv := fun p ↦ Prod.ext (by simp [add_assoc]) rfl
      map_add' := fun p q ↦ Prod.ext (by simp [map_add]; abel) rfl
      map_smul' := fun c p ↦ Prod.ext (by simp [map_smul]) rfl }
  refine ⟨M.toAffineEquiv, ?_⟩
  ext ⟨u, v⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearEquiv.coe_toAffineEquiv]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, h⟩
    refine ⟨degFourPhi ξ x, ?_⟩
    have h1 : degFourPhi ξ x = u := congrArg Prod.fst h
    have h2 : x ^ 3 = v := congrArg Prod.snd h
    have hx : degFourPhi ξ (degFourPhi ξ (degFourPhi ξ x)) = x :=
      degFourPhi_comp_three hn h3 hξ hpoly x
    exact Prod.ext h1 (by rw [degFourPerm_def, hx, h2])
  · rintro ⟨w, h⟩
    have h1 : w = u := congrArg Prod.fst h
    have h2 : degFourPerm ξ w = v := congrArg Prod.snd h
    let x := degFourPhi ξ (degFourPhi ξ w)
    refine ⟨(x, FiniteField.goldFunction 1 x), ⟨x, rfl⟩, ?_⟩
    have hxw : degFourPhi ξ x = w := degFourPhi_comp_three hn h3 hξ hpoly w
    exact Prod.ext (hxw.trans h1) h2

/-- `degFourPerm ξ` is an APN function on `F`. -/
theorem isAPN_degFourPerm
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    (hpoly : ξ ^ 3 + ξ + 1 = 0) :
    Function.IsAPN (degFourPerm ξ) :=
  (isCCZEquiv_degFourPerm hn h3 hξ hpoly).isAPN_iff.mp
    (isAPN_goldFunction_of_odd_coprime hn (Nat.coprime_one_left _))

/-- Algebraic degree of `x ↦ Tr(a * x)` is at most `1`. -/
theorem algebraicDegree_trace_mul_le_one (a : F) :
    FiniteField.algebraicDegree
      (fun x : F ↦ algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (a * x))) ≤ 1 := by
  let L : F →ₗ[ZMod 2] F :=
    { toFun := fun x ↦ algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (a * x))
      map_add' := fun x y ↦ by rw [mul_add, map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, RingHom.map_mul,
          RingHom.id_apply, Algebra.smul_def] }
  exact algebraicDegree_affine_le_one L.toAffineMap

/-- Algebraic degree of `x ↦ Tr(a * x^3)` is at most `2`. -/
theorem algebraicDegree_trace_mul_cube_le_two (a : F) :
    FiniteField.algebraicDegree
      (fun x : F ↦ algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (a * x ^ 3))) ≤ 2 := by
  let L : F →ₗ[ZMod 2] F :=
    { toFun := fun y ↦ algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (a * y))
      map_add' := fun x y ↦ by rw [mul_add, map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, RingHom.map_mul,
          RingHom.id_apply, Algebra.smul_def] }
  have h1 := algebraicDegree_affine_comp_le L.toAffineMap (fun x : F ↦ x ^ 3)
  have h2 := algebraicDegree_pow_le (F := F) 3
  have hbw3 : FiniteField.binaryWeight 3 = 2 := by
    rw [show (3 : ℕ) = 2 ^ 1 + 1 by decide, FiniteField.binaryWeight_two_pow_add_one (by decide)]
  rw [hbw3] at h2
  exact h1.trans h2

/-- Upper bound `algebraicDegree (degFourPerm ξ) ≤ 4`. -/
theorem algebraicDegree_degFourPerm_le
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    (hpoly : ξ ^ 3 + ξ + 1 = 0) :
    FiniteField.algebraicDegree (degFourPerm ξ) ≤ 4 := by
  have : CharP F 2 := charP_two_of_algebra F
  let fA : F → F := fun w ↦ algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ξ * w ^ 3))
  let fB : F → F := fun w ↦ algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (1 * w ^ 3))
  let fL : F → F := fun w ↦ algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ξ ^ 2 * w))
  let fc : F → F := fun w ↦ fB w + fL w * fA w
  let fd : F → F := fun w ↦ fA w + fB w + fL w * fB w
  have hfA_deg : FiniteField.algebraicDegree fA ≤ 2 := algebraicDegree_trace_mul_cube_le_two ξ
  have hfB_deg : FiniteField.algebraicDegree fB ≤ 2 := algebraicDegree_trace_mul_cube_le_two 1
  have hfL_deg : FiniteField.algebraicDegree fL ≤ 1 := algebraicDegree_trace_mul_le_one (ξ ^ 2)
  have hzmod_sq : ∀ t : ZMod 2, t * t = t := fun t ↦ by
    rcases zmod_two_eq_zero_or_one t with rfl | rfl <;> decide
  have hfA_sq : ∀ w : F, fA w * fA w = fA w := fun w ↦ by
    dsimp only [fA]; rw [← map_mul, hzmod_sq]
  have hfB_sq : ∀ w : F, fB w * fB w = fB w := fun w ↦ by
    dsimp only [fB]; rw [← map_mul, hzmod_sq]
  have hfL_sq : ∀ w : F, fL w * fL w = fL w := fun w ↦ by
    dsimp only [fL]; rw [← map_mul, hzmod_sq]
  have hfc_sq : ∀ w : F, fc w ^ 2 = fc w := fun w ↦ by
    dsimp only [fc]
    rw [CharTwo.add_sq, mul_pow, sq, sq, sq, hfB_sq, hfL_sq, hfA_sq]
  have hfd_sq : ∀ w : F, fd w ^ 2 = fd w := fun w ↦ by
    dsimp only [fd]
    rw [CharTwo.add_sq, CharTwo.add_sq, mul_pow, sq, sq, sq, hfA_sq, hfB_sq, hfL_sq]
  have hcd : ∀ w : F, fc w * fd w = fB w + fL w * fB w + fL w * fA w + fA w * fB w := fun w ↦ by
    dsimp only [fc, fd]
    calc
      (fB w + fL w * fA w) * (fA w + fB w + fL w * fB w)
          = fA w * fB w + (fB w * fB w) + fL w * (fB w * fB w) +
              fL w * (fA w * fA w) + fL w * fA w * fB w +
              (fL w * fL w) * fA w * fB w := by ring
      _ = fA w * fB w + fB w + fL w * fB w + fL w * fA w +
            (fL w * fA w * fB w + fL w * fA w * fB w) := by
          rw [hfB_sq, hfA_sq, hfL_sq]; ring
      _ = fB w + fL w * fB w + fL w * fA w + fA w * fB w := by
          rw [add_self_eq_zero_of_algebra, add_zero]; ring
  have hdeg_fc : FiniteField.algebraicDegree fc ≤ 3 := by
    have h1 := algebraicDegree_mul_le fL fA
    have h2 := FiniteField.algebraicDegree_add_le fB (fun w ↦ fL w * fA w)
    exact h2.trans (max_le (hfB_deg.trans (by decide)) (h1.trans (by omega)))
  have hdeg_fd : FiniteField.algebraicDegree fd ≤ 3 := by
    have h1 := algebraicDegree_mul_le fL fB
    have h2 := FiniteField.algebraicDegree_add_le fA fB
    have h3 := FiniteField.algebraicDegree_add_le (fun w ↦ fA w + fB w) (fun w ↦ fL w * fB w)
    exact h3.trans (max_le (h2.trans (max_le (hfA_deg.trans (by decide))
      (hfB_deg.trans (by decide)))) (h1.trans (by omega)))
  have hdeg_cd : FiniteField.algebraicDegree (fun w ↦ fc w * fd w) ≤ 4 := by
    have hfun : (fun w ↦ fc w * fd w) =
        (fun w ↦ (fB w + fL w * fB w) + (fL w * fA w + fA w * fB w)) := by
      funext w; rw [hcd w]; ring
    rw [hfun]
    have h1 := algebraicDegree_mul_le fL fB
    have h2 := algebraicDegree_mul_le fL fA
    have h3 := algebraicDegree_mul_le fA fB
    have ha := FiniteField.algebraicDegree_add_le fB (fun w ↦ fL w * fB w)
    have hb := FiniteField.algebraicDegree_add_le (fun w ↦ fL w * fA w) (fun w ↦ fA w * fB w)
    have hc := FiniteField.algebraicDegree_add_le (fun w ↦ fB w + fL w * fB w)
      (fun w ↦ fL w * fA w + fA w * fB w)
    exact hc.trans (max_le (ha.trans (max_le (by omega) (by omega)))
      (hb.trans (max_le (by omega) (by omega))))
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
      rw [show (3 : ℕ) = 2 ^ 1 + 1 by decide, FiniteField.binaryWeight_two_pow_add_one (by decide)]
    omega
  have hexpand : degFourPerm ξ =
      (fun w : F ↦
        (w ^ 3 + w ^ 2 * fc w + ξ ^ 2 * (w ^ 2 * fd w) + w * fc w) +
          (ξ ^ 4 * (w * fd w) + fc w + (ξ ^ 2 + ξ ^ 4) * (fc w * fd w) + ξ ^ 6 * fd w)) := by
    funext w
    rw [degFourPerm_def, degFourPhi_two_eq hn h3 hξ hpoly w]
    have hphi_u : w + algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (w ^ 3) +
        Algebra.trace (ZMod 2) F (ξ ^ 2 * w) * Algebra.trace (ZMod 2) F (ξ * w ^ 3)) +
        ξ ^ 2 * algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ξ * w ^ 3) +
          Algebra.trace (ZMod 2) F (w ^ 3) +
          Algebra.trace (ZMod 2) F (ξ ^ 2 * w) * Algebra.trace (ZMod 2) F (w ^ 3)) =
        w + (fc w + ξ ^ 2 * fd w) := by
      simp only [fc, fd, fA, fB, fL, one_mul, map_add, map_mul]
      ring
    rw [hphi_u]
    set u : F := fc w + ξ ^ 2 * fd w
    have hu2 : u ^ 2 = fc w + ξ ^ 4 * fd w := by
      dsimp only [u]
      rw [CharTwo.add_sq, mul_pow, hfc_sq, hfd_sq]
      ring
    have hu3 : u ^ 3 = fc w + (ξ ^ 2 + ξ ^ 4) * (fc w * fd w) + ξ ^ 6 * fd w := by
      calc
        u ^ 3 = u ^ 2 * u := by ring
        _ = (fc w + ξ ^ 4 * fd w) * (fc w + ξ ^ 2 * fd w) := by rw [hu2]
        _ = (fc w ^ 2) + (ξ ^ 2 + ξ ^ 4) * (fc w * fd w) + ξ ^ 6 * (fd w ^ 2) := by ring
        _ = fc w + (ξ ^ 2 + ξ ^ 4) * (fc w * fd w) + ξ ^ 6 * fd w := by rw [hfc_sq, hfd_sq]
    calc
      (w + u) ^ 3 = (w + u) ^ 2 * (w + u) := by ring
      _ = (w ^ 2 + u ^ 2) * (w + u) := by rw [CharTwo.add_sq]
      _ = w ^ 3 + w ^ 2 * u + w * u ^ 2 + u ^ 3 := by ring
      _ = w ^ 3 + w ^ 2 * (fc w + ξ ^ 2 * fd w) + w * (fc w + ξ ^ 4 * fd w) +
            (fc w + (ξ ^ 2 + ξ ^ 4) * (fc w * fd w) + ξ ^ 6 * fd w) := by rw [hu2, hu3]
      _ = (w ^ 3 + w ^ 2 * fc w + ξ ^ 2 * (w ^ 2 * fd w) + w * fc w) +
            (ξ ^ 4 * (w * fd w) + fc w + (ξ ^ 2 + ξ ^ 4) * (fc w * fd w) + ξ ^ 6 * fd w) := by
          ring
  rw [hexpand]
  have h_w2c : FiniteField.algebraicDegree (fun w ↦ w ^ 2 * fc w) ≤ 4 :=
    (algebraicDegree_mul_le _ _).trans (by omega)
  have h_w2d : FiniteField.algebraicDegree (fun w ↦ ξ ^ 2 * (w ^ 2 * fd w)) ≤ 4 :=
    (FiniteField.algebraicDegree_smul_le _ _).trans ((algebraicDegree_mul_le _ _).trans (by omega))
  have h_wc : FiniteField.algebraicDegree (fun w ↦ w * fc w) ≤ 4 :=
    (algebraicDegree_mul_le _ _).trans (by omega)
  have h_wd : FiniteField.algebraicDegree (fun w ↦ ξ ^ 4 * (w * fd w)) ≤ 4 :=
    (FiniteField.algebraicDegree_smul_le _ _).trans ((algebraicDegree_mul_le _ _).trans (by omega))
  have h_scd : FiniteField.algebraicDegree (fun w ↦ (ξ ^ 2 + ξ ^ 4) * (fc w * fd w)) ≤ 4 :=
    (FiniteField.algebraicDegree_smul_le _ _).trans hdeg_cd
  have h_sfd : FiniteField.algebraicDegree (fun w ↦ ξ ^ 6 * fd w) ≤ 4 :=
    (FiniteField.algebraicDegree_smul_le _ _).trans (by omega)
  have hadd_le : ∀ {p q : F → F},
      FiniteField.algebraicDegree p ≤ 4 → FiniteField.algebraicDegree q ≤ 4 →
        FiniteField.algebraicDegree (fun w ↦ p w + q w) ≤ 4 := fun {p q} hp hq ↦
    (FiniteField.algebraicDegree_add_le p q).trans (max_le hp hq)
  exact hadd_le (hadd_le (hadd_le (hadd_le (hdeg_x3.trans (by decide)) h_w2c) h_w2d) h_wc)
    (hadd_le (hadd_le (hadd_le h_wd (hdeg_fc.trans (by decide))) h_scd) h_sfd)

end DegreeFourConstruction

end Papers.arxiv_2110_15582
