module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Marquette, C. Quesne, "Algebraic
   construction of associated functions of nondiagonalizable models with anharmonic oscillator
   complex interaction", arXiv:2111.01617 (v3), https://arxiv.org/abs/2111.01617. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01617.PolarInnerProduct

/-!
# Complex Quadratic Harmonic Oscillator: Associated Functions and Resolution of Identity

This module formalizes Sections 3.1–3.2 of I. Marquette and C. Quesne (`arXiv:2111.01617v3`) for
the complex two-dimensional quadratic harmonic oscillator `F(\bar z) = b \bar z²`:

1. Commutation relations, exact `B⁻, B⁺` ladder pairings, and `(A⁺)^i (B⁺)^j Ψ₀` pairings and
   Hamiltonian action for `quadF b`.
2. Explicit derivation and uniqueness for the `n = 1` associated function `Ψ_{1,1}` (Eqs.
   (26)–(31)).
3. General `(n, m)` associated functions in sum form `hoAssocSum` (Eq. (32)) and closed form
   `hoAssoc` (Eq. (34)), their equivalence for `m ≤ n`, the Jordan-chain step
   `(H - E_n) Ψ_{n,m+1} = Ψ_{n,m}` (Eq. (21)), exact biorthogonality under `polarBilinear` and
   `polarPairing` (Eq. (23)), and a counterexample to literal
   `\langle \tilde{Ψ}_{n,m} | Ψ_{n',m'} \rangle` in Eq. (23).
4. Completeness on the polynomial-Gaussian space `IsPolyGaussian a (quadF b)`, yielding the
   finite-support resolution of identity (Eq. (24)) and Jordan-block decomposition of `H`
   (Eq. (25)).

## Source correspondence

- `main.tex`, Section 3.1 (`\label{eq:cond1}`,
  `\label{eq:cond2}`, Eqs. (21)–(25)) and Section 3.2 (`\label{eq:wf-1}`–`\label{eq:assoc-ho-2}`,
  Eqs. (26)–(34)).
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial MeasureTheory
open scoped ComplexConjugate Topology Real

/-! ### Quadratic potential `quadF`, commutators, and exact ladder pairings -/

/-- Quadratic potential `F(\bar z) = b \bar z²` for the complex harmonic oscillator. -/
noncomputable def quadF (b : ℂ) : Polynomial ℂ := Polynomial.C b * Polynomial.X ^ 2

lemma quadF_def (b : ℂ) : quadF b = Polynomial.C b * Polynomial.X ^ 2 := by rfl

lemma quadF_eval (b z : ℂ) : (quadF b).eval z = b * z ^ 2 := by simp [quadF]

@[simp]
lemma quadF_eval_zero (b : ℂ) : (quadF b).eval 0 = 0 := by simp [quadF]

@[simp]
lemma quadF_derivative (b : ℂ) :
    Polynomial.derivative (quadF b) = Polynomial.C (2 * b) * Polynomial.X := by
  simp only [quadF, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.C_mul, Polynomial.C_ofNat]
  ring

lemma quadF_second_derivative (b : ℂ) :
    (Polynomial.derivative (quadF b)).derivative = Polynomial.C (2 * b) := by simp

lemma quadF_coeff_im_zero {b : ℂ} (hb : b.im = 0) (k : ℕ) :
    ((quadF b).coeff k).im = 0 := by
  rw [quadF, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp [hb]

/-- Specialization of `[H, B⁺]` to `F(\bar z) = b \bar z²`: `[H, B⁺] = 4a B⁺ + 8b A⁺`. -/
theorem lie_hamiltonianOp_quad_bpOp (a b : ℂ) :
    ⁅hamiltonianOp a (quadF b), bpOp a (quadF b)⁆ =
      (4 * a) • bpOp a (quadF b) + (8 * b) • apOp a := by
  rw [lie_hamiltonianOp_bpOp, quadF_second_derivative]; ext f z
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, mulOp_apply,
    polyZBar_C, Algebra.algebraMap_eq_smul_one, SmoothPlane.coe_add, SmoothPlane.coe_smul,
    SmoothPlane.coe_mul, SmoothPlane.coe_one]
  ring

/-- Specialization of `[H, B⁻]` to `F(\bar z) = b \bar z²`: `[H, B⁻] = -4a B⁻ - 8b A⁻`. -/
theorem lie_hamiltonianOp_quad_bmOp (a b : ℂ) :
    ⁅hamiltonianOp a (quadF b), bmOp a (quadF b)⁆ =
      -(4 * a) • bmOp a (quadF b) - (8 * b) • amOp a := by
  rw [lie_hamiltonianOp_bmOp, quadF_second_derivative]; ext f z
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, mulOp_apply,
    polyZBar_C, Algebra.algebraMap_eq_smul_one, SmoothPlane.coe_sub, SmoothPlane.coe_smul,
    SmoothPlane.coe_mul, SmoothPlane.coe_one]
  ring

/-- Heisenberg-like commutator `[B⁻, B⁺] = -4b` for the quadratic potential `quadF b`. -/
theorem lie_bmOp_bpOp_quad (a b : ℂ) :
    ⁅bmOp a (quadF b), bpOp a (quadF b)⁆ = (-4 * b) • (1 : Module.End ℂ SmoothPlane) := by
  rw [lie_bmOp_bpOp, quadF_second_derivative]; ext f z
  simp only [LinearMap.smul_apply, mulOp_apply, polyZBar_C, Algebra.algebraMap_eq_smul_one,
    one_apply_eq_self, SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_one]
  ring

private lemma endOp_ladder_step {op L : Module.End ℂ SmoothPlane} {v : SmoothPlane} {α : ℂ}
    (hcomm : op * L = L * op + α • (1 : Module.End ℂ SmoothPlane)) (hv : op v = 0) (j : ℕ) :
    op ((L ^ j) v) = (α * (j : ℂ)) • ((L ^ (j - 1)) v) := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp op L, hcomm]
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, ih,
      map_smul, Nat.add_sub_cancel]
    cases j with
    | zero => simp only [pow_zero, CharP.cast_eq_zero, mul_zero, zero_smul, zero_add]; ext z; simp
    | succ k =>
      rw [Nat.add_sub_cancel, ← mul_apply_eq_comp L (L ^ k), ← pow_succ' L k]
      ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma endOp_pow_ladder_down {op L : Module.End ℂ SmoothPlane} {v : SmoothPlane} {α : ℂ}
    (hcomm : op * L = L * op + α • (1 : Module.End ℂ SmoothPlane)) (hv : op v = 0) (k j : ℕ) :
    (op ^ k) ((L ^ j) v) =
      if k ≤ j then (α ^ k * (j.descFactorial k : ℂ)) • ((L ^ (j - k)) v) else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih j]
    by_cases hkj : k + 1 ≤ j
    · have hk : k ≤ j := Nat.le_of_succ_le hkj
      simp only [hkj, hk, ↓reduceIte, map_smul, endOp_ladder_step hcomm hv]
      rw [show j - k - 1 = j - (k + 1) by omega, smul_smul, Nat.descFactorial_succ, pow_succ]
      congr 1; push_cast; ring
    · simp only [hkj, ↓reduceIte]
      by_cases hk : k ≤ j
      · have hjk : j = k := by omega
        subst hjk
        simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_apply_eq_self, map_smul,
          hv, smul_zero]
      · simp only [hk, ↓reduceIte, map_zero]

/-- Lowering action of `B⁻` on `(B⁺)^j Ψ₀` for the quadratic potential `quadF b`. -/
theorem bmOp_quad_bpOp_pow_psiZero (a b : ℂ) (j : ℕ) :
    bmOp a (quadF b) ((bpOp a (quadF b) ^ j) (psiZero a (quadF b))) =
      (-4 * b * (j : ℂ)) • ((bpOp a (quadF b) ^ (j - 1)) (psiZero a (quadF b))) := by
  have h := lie_bmOp_bpOp_quad a b; rw [Ring.lie_def] at h
  exact endOp_ladder_step (eq_add_of_sub_eq' h) (bmOp_psiZero a (quadF b)) j

private lemma bmOp_pow_quad_bpOp_pow_psiZero (a b : ℂ) (k j : ℕ) :
    (bmOp a (quadF b) ^ k) ((bpOp a (quadF b) ^ j) (psiZero a (quadF b))) =
      if k ≤ j then
        ((-4 * b) ^ k * (j.descFactorial k : ℂ)) •
          ((bpOp a (quadF b) ^ (j - k)) (psiZero a (quadF b)))
      else 0 := by
  have h := lie_bmOp_bpOp_quad a b; rw [Ring.lie_def] at h
  exact endOp_pow_ladder_down (eq_add_of_sub_eq' h) (bmOp_psiZero a (quadF b)) k j

/-- Ground-state polar norm `polarBilinear Ψ₀ Ψ₀ = π / (2a)` for `quadF b` when `0 < a.re`. -/
theorem polarBilinear_quad_psiZero_self {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) = (Real.pi : ℂ) / (2 * a) := by
  simpa [psiEig_zero] using polarBilinear_psiEig_self ha (quadF b) 1 0

private lemma polarBilinear_quad_psiZero_self_ne_zero {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) ≠ 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  rw [polarBilinear_quad_psiZero_self ha b]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_ne_zero (by norm_num) ha_ne)

/-- Exact pairing of `(B⁺)^j Ψ₀` and `(B⁺)^{j'} Ψ₀` under `polarBilinear` for `quadF b`. -/
theorem polarBilinear_quad_bpOp_pow {a : ℂ} (ha : 0 < a.re) (b : ℂ) (j j' : ℕ) :
    polarBilinear ((bpOp a (quadF b) ^ j) (psiZero a (quadF b)))
        ((bpOp a (quadF b) ^ j') (psiZero a (quadF b))) =
      if j = j' then
        (4 * b) ^ j * (Nat.factorial j : ℂ) *
          polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b))
      else 0 := by
  rw [polarBilinear_bpOp_pow_left ha j (isPolyGaussian_psiZero a (quadF b))
      (isPolyGaussian_bpOp_pow j' (isPolyGaussian_psiZero a (quadF b))),
    bmOp_pow_quad_bpOp_pow_psiZero]
  by_cases hjj' : j = j'
  · subst hjj'
    simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_apply_eq_self,
      polarBilinear_smul_right, Nat.descFactorial_self]
    rw [← mul_assoc, ← mul_assoc, ← mul_pow]; congr 2; ring
  · simp only [hjj', ↓reduceIte]
    by_cases hle : j ≤ j'
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne hle hjj')
      have hsub : j' - j = k + 1 := by omega
      simp only [hle, ↓reduceIte, polarBilinear_smul_right, hsub]
      rw [polarBilinear_symm, polarBilinear_bpOp_pow_psiZero_zero ha (quadF b) k, mul_zero,
        mul_zero]
    · simp only [hle, ↓reduceIte, polarBilinear_zero_right, mul_zero]

/-- Exact combined pairing of `(A⁺)^i (B⁺)^j Ψ₀` and `(A⁺)^{i'} (B⁺)^{j'} Ψ₀` under
`polarBilinear` for `quadF b`. -/
theorem polarBilinear_quad_apOp_pow_bpOp_pow {a : ℂ} (ha : 0 < a.re) (b : ℂ) (i j i' j' : ℕ) :
    polarBilinear (((apOp a ^ i) * (bpOp a (quadF b) ^ j)) (psiZero a (quadF b)))
        (((apOp a ^ i') * (bpOp a (quadF b) ^ j')) (psiZero a (quadF b))) =
      if i ≤ j' ∧ i' ≤ j ∧ j - i' = j' - i then
        (2 * a) ^ (i + i') * (j.descFactorial i' : ℂ) * (j'.descFactorial i : ℂ) *
          (4 * b) ^ (j - i') * (Nat.factorial (j - i') : ℂ) *
          polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b))
      else 0 := by
  rw [polarBilinear_apOp_pow_bpOp_pow ha (quadF b) i j i' j', polarBilinear_quad_bpOp_pow ha b]
  by_cases h1 : i' ≤ j ∧ i ≤ j'
  · by_cases h2 : j - i' = j' - i
    · have h3 : i ≤ j' ∧ i' ≤ j ∧ j - i' = j' - i := ⟨h1.2, h1.1, h2⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]
      ring
    · have h3 : ¬ (i ≤ j' ∧ i' ≤ j ∧ j - i' = j' - i) := fun h ↦ h2 h.2.2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3), mul_zero]
  · have h3 : ¬ (i ≤ j' ∧ i' ≤ j ∧ j - i' = j' - i) := fun h ↦ h1 ⟨h.2.1, h.1⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]

private lemma hamiltonianOp_mul_apOp_pow (a : ℂ) (F : Polynomial ℂ) (i : ℕ) :
    hamiltonianOp a F * apOp a ^ i =
      apOp a ^ i * (hamiltonianOp a F + (4 * a * (i : ℂ)) • (1 : Module.End ℂ SmoothPlane)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← mul_assoc, hamiltonianOp_mul_apOp, mul_assoc, add_mul, smul_mul_assoc,
      one_mul, ih]
    ext f z
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      map_add, map_smul, SmoothPlane.coe_add, SmoothPlane.coe_smul]
    push_cast; ring

private lemma hamiltonianOp_mul_bpOp_pow (a b : ℂ) (j : ℕ) :
    hamiltonianOp a (quadF b) * bpOp a (quadF b) ^ j =
      bpOp a (quadF b) ^ j *
          (hamiltonianOp a (quadF b) + (4 * a * (j : ℂ)) • (1 : Module.End ℂ SmoothPlane)) +
        (8 * b * (j : ℂ)) • (apOp a * bpOp a (quadF b) ^ (j - 1)) := by
  have hcomm_ap : Commute (apOp a) (bpOp a (quadF b)) := commute_apOp_bpOp a (quadF b)
  have h1 : hamiltonianOp a (quadF b) * bpOp a (quadF b) =
      bpOp a (quadF b) * hamiltonianOp a (quadF b) + (4 * a) • bpOp a (quadF b) +
        (8 * b) • apOp a := by
    have h := eq_add_of_sub_eq' (by simpa [Ring.lie_def] using lie_hamiltonianOp_quad_bpOp a b)
    rw [h]; ext f z
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, SmoothPlane.coe_add,
      SmoothPlane.coe_smul]
    ring
  induction j with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero =>
      rw [Nat.zero_add, pow_one, h1]
      ext f z
      simp only [Nat.cast_one, mul_one, Nat.sub_self, pow_zero, LinearMap.add_apply,
        mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, map_add, map_smul,
        SmoothPlane.coe_add, SmoothPlane.coe_smul]
    | succ k =>
      rw [pow_succ, ← mul_assoc, ih]
      have hcomm_pow : bpOp a (quadF b) ^ (k + 1) * apOp a = apOp a * bpOp a (quadF b) ^ (k + 1) :=
        ((hcomm_ap.pow_right (k + 1)).eq).symm
      rw [Nat.add_sub_cancel, add_mul, mul_assoc (bpOp a (quadF b) ^ (k + 1)), add_mul, h1,
        smul_mul_assoc, smul_mul_assoc, one_mul, mul_assoc (apOp a),
        ← pow_succ (bpOp a (quadF b)) k]
      ext f z
      have hc := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f z) hcomm_pow
      simp only [mul_apply_eq_comp] at hc
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
        map_add, map_smul, SmoothPlane.coe_add, SmoothPlane.coe_smul, hc]
      push_cast; ring

/-- Action of `(H - 4a(i + j + 1))` on `(A⁺)^i (B⁺)^j Ψ₀` for `quadF b`. -/
theorem hamiltonianOp_quad_apOp_pow_bpOp_pow (a b : ℂ) (i j : ℕ) :
    (hamiltonianOp a (quadF b) -
        (4 * a * ((i + j + 1 : ℕ) : ℂ)) • (1 : Module.End ℂ SmoothPlane))
        ((apOp a ^ i) ((bpOp a (quadF b) ^ j) (psiZero a (quadF b)))) =
      (8 * b * (j : ℂ)) • ((apOp a ^ (i + 1)) ((bpOp a (quadF b) ^ (j - 1))
        (psiZero a (quadF b)))) := by
  have hH0 : hamiltonianOp a (quadF b) (psiZero a (quadF b)) =
      (4 * a) • psiZero a (quadF b) := hamiltonianOp_psiZero a (quadF b)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [← mul_apply_eq_comp (hamiltonianOp a (quadF b)) (apOp a ^ i), hamiltonianOp_mul_apOp_pow,
    mul_apply_eq_comp (apOp a ^ i), LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    ← mul_apply_eq_comp (hamiltonianOp a (quadF b)) (bpOp a (quadF b) ^ j),
    hamiltonianOp_mul_bpOp_pow]
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, hH0,
    map_add, map_smul, pow_succ (apOp a) i]
  ext z; simp only [SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

/-! ### Section 3.2 `n = 1` algebraic construction (Eqs. (26)–(31)) -/

/-- Ansatz `Ψ_{1,1} = (μ A⁺ + ν B⁺) Ψ₀` for the first excited associated state (Eq. (27)). -/
noncomputable def hoPsi11 (a b μ ν : ℂ) : SmoothPlane :=
  (μ • apOp a + ν • bpOp a (quadF b)) (psiZero a (quadF b))

lemma hoPsi11_def (a b μ ν : ℂ) :
    hoPsi11 a b μ ν = (μ • apOp a + ν • bpOp a (quadF b)) (psiZero a (quadF b)) := by rfl

@[simp]
lemma hoPsi11_apply (a b μ ν : ℂ) (z : ℂ) :
    hoPsi11 a b μ ν z = μ * apOp a (psiZero a (quadF b)) z +
      ν * bpOp a (quadF b) (psiZero a (quadF b)) z := by
  simp [hoPsi11]

lemma isPolyGaussian_hoPsi11 (a b μ ν : ℂ) : IsPolyGaussian a (quadF b) (hoPsi11 a b μ ν) := by
  rw [hoPsi11_def]; simp only [LinearMap.add_apply, LinearMap.smul_apply]
  exact isPolyGaussian_add
    (isPolyGaussian_smul μ (isPolyGaussian_apOp (isPolyGaussian_psiZero a (quadF b))))
    (isPolyGaussian_smul ν (isPolyGaussian_bpOp (isPolyGaussian_psiZero a (quadF b))))

private lemma psiEig_one_eq_apOp {a : ℂ} (ha : a ≠ 0) (F : Polynomial ℂ) (c : ℂ) :
    psiEig a F c 1 = -(c / (2 * a)) • apOp a (psiZero a F) := by
  ext z
  simp only [psiEig_apply, pow_one, apOp_psiZero, SmoothPlane.coe_smul, SmoothPlane.coe_mul,
    zBarCoord_apply]
  field_simp [ha]

private lemma apOp_psiZero_ne_zero {a : ℂ} (ha : a ≠ 0) (F : Polynomial ℂ) :
    apOp a (psiZero a F) ≠ 0 := by
  intro h; have h1 := congrArg (fun f : SmoothPlane ↦ f (1 : ℂ)) h
  simp only [apOp_psiZero, SmoothPlane.coe_smul, SmoothPlane.coe_mul, zBarCoord_apply,
    psiZero_apply, map_one, mul_one, one_mul, SmoothPlane.coe_zero] at h1
  exact mul_ne_zero (mul_ne_zero (by norm_num) ha) (Complex.exp_ne_zero _) h1

private lemma polarBilinear_quad_ap_ap {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    polarBilinear (apOp a (psiZero a (quadF b))) (apOp a (psiZero a (quadF b))) = 0 := by
  have h := polarBilinear_quad_apOp_pow_bpOp_pow ha b 1 0 1 0
  have hc : ¬ (1 ≤ 0 ∧ 1 ≤ 0 ∧ 0 - 1 = 0 - 1) := by decide
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hc)] at h; simpa using h

private lemma polarBilinear_quad_ap_bp {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    polarBilinear (apOp a (psiZero a (quadF b))) (bpOp a (quadF b) (psiZero a (quadF b))) =
      2 * a * polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) := by
  have h := polarBilinear_quad_apOp_pow_bpOp_pow ha b 1 0 0 1
  have hc : 1 ≤ 1 ∧ 0 ≤ 0 ∧ 0 - 0 = 1 - 1 := by decide
  rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hc h0)] at h
  simp only [pow_one, pow_zero, mul_one, one_mul, Nat.descFactorial_zero, Nat.descFactorial_one,
    Nat.cast_one, Nat.sub_zero, Nat.factorial_zero] at h
  exact h.trans (by ring)

private lemma polarBilinear_quad_bp_bp {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    polarBilinear (bpOp a (quadF b) (psiZero a (quadF b)))
        (bpOp a (quadF b) (psiZero a (quadF b))) =
      4 * b * polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) := by
  have h := polarBilinear_quad_apOp_pow_bpOp_pow ha b 0 1 0 1
  have hc : 0 ≤ 1 ∧ 0 ≤ 1 ∧ 1 - 0 = 1 - 0 := by decide
  rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hc h0)] at h
  simp only [pow_zero, pow_one, one_mul, Nat.descFactorial_zero, Nat.cast_one, Nat.sub_zero,
    Nat.factorial_one] at h
  exact h.trans (by ring)

private lemma hamiltonianOp_sub_energyLevel_hoPsi11 (a b μ ν : ℂ) :
    (hamiltonianOp a (quadF b) - energyLevel a 1 • (1 : Module.End ℂ SmoothPlane))
        (hoPsi11 a b μ ν) =
      (8 * b * ν) • apOp a (psiZero a (quadF b)) := by
  rw [hoPsi11_def, energyLevel_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Nat.cast_one]
  have h1 := hamiltonianOp_quad_apOp_pow_bpOp_pow a b 1 0
  have h2 := hamiltonianOp_quad_apOp_pow_bpOp_pow a b 0 1
  simp only [pow_zero, pow_one, one_apply_eq_self, Nat.add_zero, Nat.zero_add,
    CharP.cast_eq_zero, mul_zero, zero_smul, Nat.sub_self, Nat.cast_one, mul_one] at h1 h2
  have hE : (4 * a * ((1 : ℂ) + 1) : ℂ) = 4 * a * ((1 + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hE, h1, h2, smul_zero, zero_add, smul_smul]; congr 1; ring

private lemma polarBilinear_psiEig_one_hoPsi11 {a : ℂ} (ha : 0 < a.re) (b c10 μ ν : ℂ) :
    polarBilinear (psiEig a (quadF b) c10 1) (hoPsi11 a b μ ν) =
      -(c10 * ν) * polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  rw [psiEig_one_eq_apOp ha_ne, hoPsi11_def]; simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [polarBilinear_smul_left,
    polarBilinear_add_right ha (isPolyGaussian_apOp (isPolyGaussian_psiZero a (quadF b)))
      (isPolyGaussian_smul μ (isPolyGaussian_apOp (isPolyGaussian_psiZero a (quadF b))))
      (isPolyGaussian_smul ν (isPolyGaussian_bpOp (isPolyGaussian_psiZero a (quadF b)))),
    polarBilinear_smul_right, polarBilinear_smul_right,
    polarBilinear_quad_ap_ap ha b, polarBilinear_quad_ap_bp ha b]
  field_simp [ha_ne]; ring

private lemma polarBilinear_hoPsi11_self {a : ℂ} (ha : 0 < a.re) (b μ ν : ℂ) :
    polarBilinear (hoPsi11 a b μ ν) (hoPsi11 a b μ ν) =
      4 * ν * (a * μ + b * ν) * polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) := by
  rw [hoPsi11_def]; simp only [LinearMap.add_apply, LinearMap.smul_apply]
  have ha_pg := isPolyGaussian_smul μ (isPolyGaussian_apOp (isPolyGaussian_psiZero a (quadF b)))
  have hb_pg := isPolyGaussian_smul ν (isPolyGaussian_bpOp (isPolyGaussian_psiZero a (quadF b)))
  rw [polarBilinear_add_left ha ha_pg hb_pg (isPolyGaussian_add ha_pg hb_pg),
    polarBilinear_add_right ha ha_pg ha_pg hb_pg,
    polarBilinear_add_right ha hb_pg ha_pg hb_pg,
    polarBilinear_smul_left, polarBilinear_smul_right, polarBilinear_smul_left,
    polarBilinear_smul_right, polarBilinear_smul_left, polarBilinear_smul_right,
    polarBilinear_smul_left, polarBilinear_smul_right,
    polarBilinear_quad_ap_ap ha b, polarBilinear_quad_ap_bp ha b,
    polarBilinear_symm (bpOp a (quadF b) (psiZero a (quadF b))),
    polarBilinear_quad_ap_bp ha b, polarBilinear_quad_bp_bp ha b]
  ring

/-- Algebraic uniqueness of `(c_{1,0}, μ, ν)` from Eqs. (21) and (23) for `n = 1`
(Section 3.2, Eqs. (26)–(31)). -/
theorem ho_n1_uniqueness {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) {c10 μ ν : ℂ}
    (hstep : (hamiltonianOp a (quadF b) - energyLevel a 1 • (1 : Module.End ℂ SmoothPlane))
      (hoPsi11 a b μ ν) = psiEig a (quadF b) c10 1)
    (h01 : polarBilinear (psiEig a (quadF b) c10 1) (hoPsi11 a b μ ν) = 1)
    (h11 : polarBilinear (hoPsi11 a b μ ν) (hoPsi11 a b μ ν) = 0) :
    ν = -c10 / (16 * a * b) ∧
      c10 ^ 2 = (16 * a * b) / polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) ∧
      μ = -(b / a) * ν ∧ μ = c10 / (16 * a ^ 2) := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hpsi_ne := polarBilinear_quad_psiZero_self_ne_zero ha b
  rw [hamiltonianOp_sub_energyLevel_hoPsi11, psiEig_one_eq_apOp ha_ne] at hstep
  have hdiff : (8 * b * ν - -(c10 / (2 * a))) • apOp a (psiZero a (quadF b)) = 0 := by
    rw [sub_smul, hstep, sub_self]
  have hcoeff : 8 * b * ν = -(c10 / (2 * a)) :=
    (smul_eq_zero.mp hdiff).elim sub_eq_zero.mp (fun h ↦ absurd h (apOp_psiZero_ne_zero ha_ne _))
  have hnu : ν = -c10 / (16 * a * b) := by
    apply eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero (by norm_num) ha_ne) hb)
    calc ν * (16 * a * b) = (2 * a) * (8 * b * ν) := by ring
      _ = (2 * a) * -(c10 / (2 * a)) := by rw [hcoeff]
      _ = -c10 := by field_simp [ha_ne]
  rw [polarBilinear_psiEig_one_hoPsi11 ha b c10 μ ν] at h01
  have hnu_ne : ν ≠ 0 := fun h0 ↦ by simp [h0] at h01
  have hc10 : c10 ^ 2 =
      (16 * a * b) / polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) := by
    rw [hnu] at h01; apply eq_div_of_mul_eq hpsi_ne
    have hmul : c10 ^ 2 * polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) /
        (16 * a * b) = 1 := by
      calc c10 ^ 2 * polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) / (16 * a * b)
          = -(c10 * (-c10 / (16 * a * b))) *
              polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) := by ring
        _ = 1 := h01
    exact (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (by norm_num) ha_ne) hb)).mp hmul
  rw [polarBilinear_hoPsi11_self ha b μ ν] at h11
  have hlin : a * μ + b * ν = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h11).resolve_right hpsi_ne)).resolve_left
      (mul_ne_zero (by norm_num) hnu_ne)
  have hmu1 : μ = -(b / a) * ν := by
    apply mul_left_cancel₀ ha_ne
    calc a * μ = -(b * ν) := eq_neg_of_add_eq_zero_left hlin
      _ = a * (-(b / a) * ν) := by field_simp [ha_ne]
  exact ⟨hnu, hc10, hmu1, by rw [hmu1, hnu]; field_simp [ha_ne, hb]⟩

/-- Full Section 3.2 `n = 1` solution (Eqs. (26)–(31)): closed-form state
`Ψ_{1,1} = (c₁₀ / (16 a² b)) (b A⁺ - a B⁺) Ψ₀`, verification of Eqs. (21) and (23), and
uniqueness of `(μ, ν, c₁₀)`. -/
theorem ho_n1_solve {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) {c10 : ℂ}
    (hc10 : c10 ^ 2 = (16 * a * b) / polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b))) :
    let ν : ℂ := -c10 / (16 * a * b)
    let μ : ℂ := -(b / a) * ν
    let Ψ11 : SmoothPlane :=
      (c10 / (16 * a ^ 2 * b)) • (b • apOp a - a • bpOp a (quadF b)) (psiZero a (quadF b))
    μ = c10 / (16 * a ^ 2) ∧
      hoPsi11 a b μ ν = Ψ11 ∧
      (hamiltonianOp a (quadF b) - energyLevel a 1 • (1 : Module.End ℂ SmoothPlane)) Ψ11 =
        psiEig a (quadF b) c10 1 ∧
      polarBilinear (psiEig a (quadF b) c10 1) Ψ11 = 1 ∧
      polarBilinear Ψ11 Ψ11 = 0 ∧
      (∀ μ' ν' : ℂ,
        (hamiltonianOp a (quadF b) - energyLevel a 1 • (1 : Module.End ℂ SmoothPlane))
            (hoPsi11 a b μ' ν') = psiEig a (quadF b) c10 1 →
        polarBilinear (psiEig a (quadF b) c10 1) (hoPsi11 a b μ' ν') = 1 →
        polarBilinear (hoPsi11 a b μ' ν') (hoPsi11 a b μ' ν') = 0 →
        μ' = μ ∧ ν' = ν) := by
  intro ν μ Ψ11
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hpsi_ne := polarBilinear_quad_psiZero_self_ne_zero ha b
  have hmu_eq : μ = c10 / (16 * a ^ 2) := by dsimp only [μ, ν]; field_simp [ha_ne, hb]
  have hPsi_eq : hoPsi11 a b μ ν = Ψ11 := by
    rw [hoPsi11_def, hmu_eq]; dsimp only [ν, Ψ11]; ext z
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    field_simp [ha_ne, hb]; ring
  have hstep : (hamiltonianOp a (quadF b) - energyLevel a 1 • (1 : Module.End ℂ SmoothPlane))
      Ψ11 = psiEig a (quadF b) c10 1 := by
    rw [← hPsi_eq, hamiltonianOp_sub_energyLevel_hoPsi11, psiEig_one_eq_apOp ha_ne]
    congr 1; dsimp only [ν]; field_simp [ha_ne, hb]; ring
  have h01 : polarBilinear (psiEig a (quadF b) c10 1) Ψ11 = 1 := by
    rw [← hPsi_eq, polarBilinear_psiEig_one_hoPsi11 ha b c10 μ ν]; dsimp only [ν]
    calc -(c10 * (-c10 / (16 * a * b))) *
          polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b))
        = (c10 ^ 2 * polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b))) /
            (16 * a * b) := by ring
      _ = 1 := by rw [hc10]; field_simp [ha_ne, hb, hpsi_ne]
  have h11 : polarBilinear Ψ11 Ψ11 = 0 := by
    rw [← hPsi_eq, polarBilinear_hoPsi11_self ha b μ ν]; dsimp only [μ]
    rw [show a * (-(b / a) * ν) + b * ν = 0 by field_simp [ha_ne]; ring, mul_zero, zero_mul]
  refine ⟨hmu_eq, hPsi_eq, hstep, h01, h11, fun μ' ν' hs' h01' h11' ↦ ?_⟩
  obtain ⟨hnu', _, _, hmu'⟩ := ho_n1_uniqueness ha hb hs' h01' h11'
  exact ⟨hmu'.trans hmu_eq.symm, hnu'⟩

/-! ### General `(n, m)` associated functions (Eqs. (32)–(34)) and biorthogonality -/

/-- Binomial sum form of the `(n, m)` associated function `Ψ_{n,m}` (Eq. (32)).
Uses integer exponents `((m : ℤ) - (q : ℤ))` since `q > m` occurs whenever `n > m ≥ 1`. -/
noncomputable def hoAssocSum (a b c : ℂ) (n m : ℕ) : SmoothPlane :=
  (c / ((2 * b) ^ n * (8 * a ^ 2) ^ m * (Nat.factorial m : ℂ))) •
    ∑ q ∈ Finset.Icc (n - m) n,
      ((-1 : ℂ) ^ ((m : ℤ) - (q : ℤ)) * (Nat.choose m (n - q) : ℂ) * b ^ q *
        a ^ ((m : ℤ) - (q : ℤ))) •
        (((apOp a ^ q) * (bpOp a (quadF b) ^ (n - q))) (psiZero a (quadF b)))

lemma hoAssocSum_def (a b c : ℂ) (n m : ℕ) :
    hoAssocSum a b c n m =
      (c / ((2 * b) ^ n * (8 * a ^ 2) ^ m * (Nat.factorial m : ℂ))) •
        ∑ q ∈ Finset.Icc (n - m) n,
          ((-1 : ℂ) ^ ((m : ℤ) - (q : ℤ)) * (Nat.choose m (n - q) : ℂ) * b ^ q *
            a ^ ((m : ℤ) - (q : ℤ))) •
            (((apOp a ^ q) * (bpOp a (quadF b) ^ (n - q))) (psiZero a (quadF b))) := by rfl

lemma isPolyGaussian_hoAssocSum (a b c : ℂ) (n m : ℕ) :
    IsPolyGaussian a (quadF b) (hoAssocSum a b c n m) := by
  rw [hoAssocSum_def]
  refine isPolyGaussian_smul _ (isPolyGaussian_sum _ a (quadF b) _ fun q _ ↦ ?_)
  exact isPolyGaussian_smul _ (isPolyGaussian_apOp_pow q
    (isPolyGaussian_bpOp_pow (n - q) (isPolyGaussian_psiZero a (quadF b))))

/-- Closed-form harmonic oscillator associated function `Ψ_{n,m}` (Eq. (34)):
`c / (2^{n+3m} a^{n+m} b^m m!) (-A^+)^{n-m} (b A^+ - a B^+)^m Ψ₀`. -/
noncomputable def hoAssoc (a b c : ℂ) (n m : ℕ) : SmoothPlane :=
  (c / (2 ^ (n + 3 * m) * a ^ (n + m) * b ^ m * (Nat.factorial m : ℂ))) •
    (((-apOp a) ^ (n - m) * (b • apOp a - a • bpOp a (quadF b)) ^ m) (psiZero a (quadF b)))

lemma hoAssoc_def (a b c : ℂ) (n m : ℕ) :
    hoAssoc a b c n m =
      (c / (2 ^ (n + 3 * m) * a ^ (n + m) * b ^ m * (Nat.factorial m : ℂ))) •
        (((-apOp a) ^ (n - m) * (b • apOp a - a • bpOp a (quadF b)) ^ m)
          (psiZero a (quadF b))) := by rfl

private lemma neg_apOp_pow (a : ℂ) (k : ℕ) :
    (-apOp a) ^ k = (-1 : ℂ) ^ k • (apOp a ^ k) := by
  rw [show -apOp a = (-1 : ℂ) • apOp a by ext f z; simp, smul_pow]

private lemma isPolyGaussian_hoD_pow (a b : ℂ) (k : ℕ) {f : SmoothPlane}
    (hf : IsPolyGaussian a (quadF b) f) :
    IsPolyGaussian a (quadF b) (((b • apOp a - a • bpOp a (quadF b)) ^ k) f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    simpa [LinearMap.sub_apply, LinearMap.smul_apply] using
      isPolyGaussian_sub (isPolyGaussian_smul b (isPolyGaussian_apOp ih))
        (isPolyGaussian_smul a (isPolyGaussian_bpOp ih))

lemma isPolyGaussian_hoAssoc (a b c : ℂ) (n m : ℕ) :
    IsPolyGaussian a (quadF b) (hoAssoc a b c n m) := by
  rw [hoAssoc_def, mul_apply_eq_comp, neg_apOp_pow, LinearMap.smul_apply]
  exact isPolyGaussian_smul _ (isPolyGaussian_smul _
    (isPolyGaussian_apOp_pow (n - m)
      (isPolyGaussian_hoD_pow a b m (isPolyGaussian_psiZero a (quadF b)))))

/-- Equivalence of the binomial sum `hoAssocSum` (Eq. (32)) and closed form `hoAssoc`
(Eq. (34)) whenever `a ≠ 0`, `b ≠ 0`, and `m ≤ n`. -/
theorem hoAssocSum_eq_hoAssoc {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ) {n m : ℕ}
    (hm : m ≤ n) : hoAssocSum a b c n m = hoAssoc a b c n m := by
  let x : Module.End ℂ SmoothPlane := -(a • bpOp a (quadF b))
  let y : Module.End ℂ SmoothPlane := b • apOp a
  have hcomm_ab : Commute (apOp a) (bpOp a (quadF b)) := commute_apOp_bpOp a (quadF b)
  have hcomm_xy : Commute x y := (hcomm_ab.symm.smul_left a).neg_left.smul_right b
  have hbin : (b • apOp a - a • bpOp a (quadF b)) ^ m =
      ∑ k ∈ Finset.range (m + 1), x ^ k * y ^ (m - k) * ((m.choose k : ℕ) :
        Module.End ℂ SmoothPlane) := by
    rw [show b • apOp a - a • bpOp a (quadF b) = x + y by dsimp only [x, y]; abel]
    exact hcomm_xy.add_pow m
  have hterm (k : ℕ) (hk : k ≤ m) :
      ((-apOp a) ^ (n - m) * (x ^ k * y ^ (m - k) * ((m.choose k : ℕ) :
          Module.End ℂ SmoothPlane))) (psiZero a (quadF b)) =
        ((-1 : ℂ) ^ (n - m) * (-a) ^ k * b ^ (m - k) * (m.choose k : ℂ)) •
          (((apOp a ^ (n - k)) * (bpOp a (quadF b) ^ k)) (psiZero a (quadF b))) := by
    have hx : x ^ k = (-a) ^ k • (bpOp a (quadF b) ^ k) := by
      rw [show x = (-a) • bpOp a (quadF b) by ext f z; simp [x], smul_pow]
    have hy : y ^ (m - k) = b ^ (m - k) • (apOp a ^ (m - k)) := by
      dsimp only [y]; rw [smul_pow]
    have hcomm_pow : bpOp a (quadF b) ^ k * apOp a ^ (m - k) =
        apOp a ^ (m - k) * bpOp a (quadF b) ^ k :=
      ((hcomm_ab.symm.pow_left k).pow_right (m - k)).eq
    have hexp : n - m + (m - k) = n - k := by omega
    have hnat : (((m.choose k : ℕ) : Module.End ℂ SmoothPlane) (psiZero a (quadF b))) =
        (m.choose k : ℂ) • psiZero a (quadF b) := by ext z; simp
    rw [neg_apOp_pow, hx, hy]
    simp only [smul_mul_assoc, mul_smul_comm, LinearMap.smul_apply, smul_smul]
    rw [mul_apply_eq_comp (apOp a ^ (n - m)),
      mul_apply_eq_comp (bpOp a (quadF b) ^ k * apOp a ^ (m - k)), hnat, map_smul, map_smul,
      hcomm_pow, ← mul_apply_eq_comp (apOp a ^ (n - m)), ← mul_assoc, ← pow_add, hexp, smul_smul]
    congr 1; ring
  rw [hoAssoc_def, hoAssocSum_def, hbin, Finset.mul_sum]
  simp only [LinearMap.sum_apply, Finset.smul_sum]
  have hsum_R :
      ∑ k ∈ Finset.range (m + 1),
        (c / (2 ^ (n + 3 * m) * a ^ (n + m) * b ^ m * (Nat.factorial m : ℂ))) •
          ((-apOp a) ^ (n - m) * (x ^ k * y ^ (m - k) * ((m.choose k : ℕ) :
            Module.End ℂ SmoothPlane))) (psiZero a (quadF b)) =
      ∑ k ∈ Finset.range (m + 1),
        (c / (2 ^ (n + 3 * m) * a ^ (n + m) * b ^ m * (Nat.factorial m : ℂ)) *
          ((-1 : ℂ) ^ (n - m) * (-a) ^ k * b ^ (m - k) * (m.choose k : ℂ))) •
          (((apOp a ^ (n - k)) * (bpOp a (quadF b) ^ k)) (psiZero a (quadF b))) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [hterm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_smul]
  rw [hsum_R]
  refine Finset.sum_bij (fun q _ ↦ n - q) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
    (fun k hk ↦ ?_) (fun q hq ↦ ?_)
  · rw [Finset.mem_Icc] at hq; rw [Finset.mem_range]; omega
  · rw [Finset.mem_Icc] at hq₁ hq₂; omega
  · rw [Finset.mem_range] at hk
    exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n k⟩, by omega⟩
  · rw [Finset.mem_Icc] at hq
    rw [show n - (n - q) = q by omega, smul_smul]; congr 1
    have hsub : (m : ℤ) - (q : ℤ) = ((n - q : ℕ) : ℤ) - ((n - m : ℕ) : ℤ) := by omega
    have hexp_1 : (-1 : ℂ) ^ ((m : ℤ) - (q : ℤ)) =
        (-1 : ℂ) ^ (n - m) * (-1 : ℂ) ^ (n - q) := by
      rw [hsub, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_natCast, div_eq_mul_inv,
        show ((-1 : ℂ) ^ (n - m))⁻¹ = (-1 : ℂ) ^ (n - m) by rw [← inv_pow]; norm_num]
      ring
    have hexp_a : a ^ ((m : ℤ) - (q : ℤ)) = a ^ (n - q) / a ^ (n - m) := by
      rw [hsub, zpow_sub₀ ha, zpow_natCast, zpow_natCast]
    have hpow_a2 : (a ^ 2) ^ m * a ^ (n - m) = a ^ (n + m) := by
      rw [← pow_mul, ← pow_add, show 2 * m + (n - m) = n + m by omega]
    have hpow_b_rel : b ^ q / b ^ n = b ^ (m - (n - q)) / b ^ m := by
      rw [div_eq_div_iff (pow_ne_zero n hb) (pow_ne_zero m hb), ← pow_add, ← pow_add]
      congr 1; omega
    have hpow_neg_a : (-a) ^ (n - q) = (-1 : ℂ) ^ (n - q) * a ^ (n - q) := by
      rw [show -a = (-1 : ℂ) * a by ring, mul_pow]
    have hpow_28 : (2 : ℂ) ^ n * (8 : ℂ) ^ m = 2 ^ (n + 3 * m) := by
      rw [show (8 : ℂ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]
    have hfact_ne : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hexp_1, hexp_a, hpow_neg_a, mul_pow (2 : ℂ) b n, mul_pow (8 : ℂ) (a ^ 2) m,
      show (2 : ℂ) ^ n * b ^ n * ((8 : ℂ) ^ m * (a ^ 2) ^ m) * (Nat.factorial m : ℂ) =
        2 ^ (n + 3 * m) * (a ^ 2) ^ m * b ^ n * (Nat.factorial m : ℂ) by rw [← hpow_28]; ring]
    calc (c / (2 ^ (n + 3 * m) * (a ^ 2) ^ m * b ^ n * (Nat.factorial m : ℂ))) *
          ((-1 : ℂ) ^ (n - m) * (-1 : ℂ) ^ (n - q) * (Nat.choose m (n - q) : ℂ) * b ^ q *
            (a ^ (n - q) / a ^ (n - m)))
        = (c / (2 ^ (n + 3 * m) * ((a ^ 2) ^ m * a ^ (n - m)) * (Nat.factorial m : ℂ))) *
            (b ^ q / b ^ n) *
            ((-1 : ℂ) ^ (n - m) * ((-1 : ℂ) ^ (n - q) * a ^ (n - q)) *
              (Nat.choose m (n - q) : ℂ)) := by field_simp [ha, hb, hfact_ne]
      _ = (c / (2 ^ (n + 3 * m) * a ^ (n + m) * b ^ m * (Nat.factorial m : ℂ))) *
            ((-1 : ℂ) ^ (n - m) * ((-1 : ℂ) ^ (n - q) * a ^ (n - q)) * b ^ (m - (n - q)) *
              (Nat.choose m (n - q) : ℂ)) := by
          rw [hpow_a2, hpow_b_rel]; field_simp [ha, hb, hfact_ne]

/-- Base associated state `Ψ_{n,0}` equals the eigenfunction `psiEig a (quadF b) c n`. -/
theorem hoAssoc_zero {a : ℂ} (ha : a ≠ 0) (b c : ℂ) (n : ℕ) :
    hoAssoc a b c n 0 = psiEig a (quadF b) c n := by
  rw [hoAssoc_def, neg_apOp_pow]
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_zero, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, LinearMap.smul_apply, apOp_pow_psiZero, smul_smul]
  ext z
  simp only [psiEig_apply, SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_pow,
    zBarCoord_apply]
  have hpow : (-1 : ℂ) ^ n * (-2 * a) ^ n = 2 ^ n * a ^ n := by
    rw [← mul_pow, show (-1 : ℂ) * (-2 * a) = 2 * a by ring, mul_pow]
  rw [mul_assoc (c / (2 ^ n * a ^ n)), hpow]; field_simp [ha]

private lemma hamiltonianOp_mul_hoD_pow (a b : ℂ) (k : ℕ) :
    hamiltonianOp a (quadF b) * (b • apOp a - a • bpOp a (quadF b)) ^ k =
      (b • apOp a - a • bpOp a (quadF b)) ^ k *
          (hamiltonianOp a (quadF b) + (4 * a * (k : ℂ)) • (1 : Module.End ℂ SmoothPlane)) -
        (8 * a * b * (k : ℂ)) • (apOp a * (b • apOp a - a • bpOp a (quadF b)) ^ (k - 1)) := by
  set D : Module.End ℂ SmoothPlane := b • apOp a - a • bpOp a (quadF b)
  have hcomm_ap_D : Commute (apOp a) D :=
    ((Commute.refl _).smul_right b).sub_right ((commute_apOp_bpOp a (quadF b)).smul_right a)
  have h1 : hamiltonianOp a (quadF b) * D =
      D * hamiltonianOp a (quadF b) + (4 * a) • D - (8 * a * b) • apOp a := by
    have hA := eq_add_of_sub_eq' (by simpa [Ring.lie_def] using lie_hamiltonianOp_apOp a (quadF b))
    have hB := eq_add_of_sub_eq' (by simpa [Ring.lie_def] using lie_hamiltonianOp_quad_bpOp a b)
    ext f z
    have hAf := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f z) hA
    have hBf := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f z) hB
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hAf hBf
    simp only [D, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, LinearMap.sub_apply,
      LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, SmoothPlane.coe_sub,
      SmoothPlane.coe_add, SmoothPlane.coe_smul, hAf, hBf]
    ring
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add, pow_one, h1]
      ext f z
      simp only [Nat.cast_one, mul_one, Nat.sub_self, pow_zero, LinearMap.sub_apply,
        LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
        map_add, map_smul, SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul]
    | succ k' =>
      rw [pow_succ, ← mul_assoc, ih]
      have hD_ap : D ^ (k' + 1) * apOp a = apOp a * D ^ (k' + 1) :=
        ((hcomm_ap_D.pow_right (k' + 1)).eq).symm
      rw [Nat.add_sub_cancel, sub_mul, mul_assoc (D ^ (k' + 1)), add_mul, h1, smul_mul_assoc,
        smul_mul_assoc, one_mul, mul_assoc (apOp a), ← pow_succ D k']
      ext f z
      have hc := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f z) hD_ap
      simp only [mul_apply_eq_comp] at hc
      simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        one_apply_eq_self, map_add, map_sub, map_smul, SmoothPlane.coe_sub, SmoothPlane.coe_add,
        SmoothPlane.coe_smul, hc]
      push_cast; ring

/-- Jordan-chain step `(H - E_n) Ψ_{n,m+1} = Ψ_{n,m}` (Eq. (21)) for `hoAssoc` when
`a ≠ 0`, `b ≠ 0`, and `m < n`. -/
theorem hoAssoc_jordan_step {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ) {n m : ℕ}
    (hm : m < n) :
    (hamiltonianOp a (quadF b) - energyLevel a n • (1 : Module.End ℂ SmoothPlane))
        (hoAssoc a b c n (m + 1)) =
      hoAssoc a b c n m := by
  set D : Module.End ℂ SmoothPlane := b • apOp a - a • bpOp a (quadF b)
  have hstep_raw :
      (hamiltonianOp a (quadF b) - energyLevel a n • (1 : Module.End ℂ SmoothPlane))
          (((-apOp a) ^ (n - (m + 1)) * D ^ (m + 1)) (psiZero a (quadF b))) =
        (8 * a * b * ((m + 1 : ℕ) : ℂ)) •
          (((-apOp a) ^ (n - m) * D ^ m) (psiZero a (quadF b))) := by
    have hmul_neg : hamiltonianOp a (quadF b) * (-apOp a) ^ (n - (m + 1)) =
        (-apOp a) ^ (n - (m + 1)) *
          (hamiltonianOp a (quadF b) + (4 * a * ((n - (m + 1) : ℕ) : ℂ)) •
            (1 : Module.End ℂ SmoothPlane)) := by
      rw [neg_apOp_pow, mul_smul_comm, smul_mul_assoc, hamiltonianOp_mul_apOp_pow]
    have hH0 : hamiltonianOp a (quadF b) (psiZero a (quadF b)) =
        (4 * a) • psiZero a (quadF b) := hamiltonianOp_psiZero a (quadF b)
    have hpow_ap : (-apOp a) ^ (n - (m + 1)) * apOp a = -((-apOp a) ^ (n - m)) := by
      rw [show n - m = n - (m + 1) + 1 by omega, pow_succ]
      ext f z; simp [mul_apply_eq_comp]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    rw [← mul_apply_eq_comp (hamiltonianOp a (quadF b)), ← mul_assoc, hmul_neg, mul_assoc,
      add_mul, smul_mul_assoc, one_mul, mul_apply_eq_comp, LinearMap.add_apply,
      LinearMap.smul_apply, hamiltonianOp_mul_hoD_pow, Nat.add_sub_cancel]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self, hH0, map_add, map_sub, map_smul, energyLevel_def]
    rw [← mul_apply_eq_comp ((-apOp a) ^ (n - (m + 1))) (apOp a), hpow_ap]
    ext z
    simp only [LinearMap.neg_apply, SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_neg,
      SmoothPlane.coe_smul]
    have hcast : ((n - (m + 1) : ℕ) : ℂ) + ((m + 1 : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast show n - (m + 1) + (m + 1) = n by omega
    rw [show ((n - (m + 1) : ℕ) : ℂ) = (n : ℂ) - ((m : ℂ) + 1) by
      push_cast at hcast; linear_combination hcast]
    push_cast; ring
  rw [hoAssoc_def, hoAssoc_def, map_smul, hstep_raw, smul_smul]; congr 1
  have hfact_m : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.factorial_succ,
    show (2 : ℂ) ^ (n + 3 * (m + 1)) = 8 * (2 : ℂ) ^ (n + 3 * m) by
      rw [show n + 3 * (m + 1) = (n + 3 * m) + 3 by ring, pow_add]; norm_num; ring,
    show a ^ (n + (m + 1)) = a * a ^ (n + m) by
      rw [show n + (m + 1) = (n + m) + 1 by ring, pow_succ'],
    pow_succ' b m]
  push_cast; field_simp [ha, hb, hfact_m]

private lemma polarBilinear_hoD_pow_self_zero {a : ℂ} (ha : 0 < a.re) (b : ℂ) {k : ℕ}
    (hk : 1 ≤ k) :
    polarBilinear (((b • apOp a - a • bpOp a (quadF b)) ^ k) (psiZero a (quadF b)))
      (((b • apOp a - a • bpOp a (quadF b)) ^ k) (psiZero a (quadF b))) = 0 := by
  set D : Module.End ℂ SmoothPlane := b • apOp a - a • bpOp a (quadF b)
  set Dm : Module.End ℂ SmoothPlane := b • amOp a - a • bmOp a (quadF b)
  have hcomm : Commute Dm D := by
    rw [commute_iff_lie_eq, Ring.lie_def]
    have h1 := lie_amOp_apOp a; have h2 := lie_amOp_bpOp a (quadF b)
    have h3 := lie_apOp_bmOp a (quadF b); have h4 := lie_bmOp_bpOp_quad a b
    rw [Ring.lie_def] at h1 h2 h3 h4; ext f z
    have e1 := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f z) h1
    have e2 := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f z) h2
    have e3 := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f z) h3
    have e4 := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f z) h4
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply, LinearMap.smul_apply,
      one_apply_eq_self, SmoothPlane.coe_sub, SmoothPlane.coe_zero, SmoothPlane.coe_smul]
      at e1 e2 e3 e4
    simp only [Dm, D, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.zero_apply, SmoothPlane.coe_sub, SmoothPlane.coe_smul, SmoothPlane.coe_zero,
      map_sub, map_smul]
    linear_combination b ^ 2 * e1 - a * b * e2 + a * b * e3 + a ^ 2 * e4
  have hstep : ∀ {u v : SmoothPlane}, IsPolyGaussian a (quadF b) u →
      IsPolyGaussian a (quadF b) v → polarBilinear (D u) v = -polarBilinear u (Dm v) := by
    intro u v hu hv; simp only [D, Dm, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [polarBilinear_sub_left ha (isPolyGaussian_smul b (isPolyGaussian_apOp hu))
        (isPolyGaussian_smul a (isPolyGaussian_bpOp hu)) hv,
      polarBilinear_sub_right ha hu (isPolyGaussian_smul b (isPolyGaussian_amOp hv))
        (isPolyGaussian_smul a (isPolyGaussian_bmOp hv)),
      polarBilinear_smul_left, polarBilinear_smul_left, polarBilinear_smul_right,
      polarBilinear_smul_right, polarBilinear_apOp_left ha hu hv,
      polarBilinear_bpOp_left ha hu hv]; ring
  have hDm_pg : ∀ {v : SmoothPlane}, IsPolyGaussian a (quadF b) v →
      IsPolyGaussian a (quadF b) (Dm v) := fun hv ↦ by
    simpa [Dm, LinearMap.sub_apply, LinearMap.smul_apply] using
      isPolyGaussian_sub (isPolyGaussian_smul b (isPolyGaussian_amOp hv))
        (isPolyGaussian_smul a (isPolyGaussian_bmOp hv))
  have hpow : ∀ m : ℕ, ∀ {u v : SmoothPlane}, IsPolyGaussian a (quadF b) u →
      IsPolyGaussian a (quadF b) v →
      polarBilinear ((D ^ m) u) v = (-1 : ℂ) ^ m * polarBilinear u ((Dm ^ m) v) := by
    intro m; induction m with
    | zero => intro u v _ _; simp
    | succ m ih =>
      intro u v hu hv
      rw [pow_succ', mul_apply_eq_comp, hstep (isPolyGaussian_hoD_pow a b m hu) hv,
        ih hu (hDm_pg hv), pow_succ, ← mul_apply_eq_comp, ← pow_succ]; ring
  have hDm0 : Dm (psiZero a (quadF b)) = 0 := by
    simp only [Dm, LinearMap.sub_apply, LinearMap.smul_apply, amOp_psiZero, bmOp_psiZero,
      smul_zero, sub_self]
  have hkill : (Dm ^ k) ((D ^ k) (psiZero a (quadF b))) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ, mul_apply_eq_comp (Dm ^ m) Dm, ← mul_apply_eq_comp Dm (D ^ (m + 1)),
      (hcomm.pow_right (m + 1)).eq, mul_apply_eq_comp (D ^ (m + 1)) Dm, hDm0, map_zero, map_zero]
  rw [hpow k (isPolyGaussian_psiZero a (quadF b))
      (isPolyGaussian_hoD_pow a b k (isPolyGaussian_psiZero a (quadF b))),
    hkill, polarBilinear_zero_right, mul_zero]

private lemma amOp_pow_hoD_pow_psiZero (a b : ℂ) (r n : ℕ) :
    (amOp a ^ r) (((b • apOp a - a • bpOp a (quadF b)) ^ n) (psiZero a (quadF b))) =
      if r ≤ n then
        ((2 * a ^ 2) ^ r * (n.descFactorial r : ℂ)) •
          (((b • apOp a - a • bpOp a (quadF b)) ^ (n - r)) (psiZero a (quadF b)))
      else 0 := by
  set D : Module.End ℂ SmoothPlane := b • apOp a - a • bpOp a (quadF b)
  have hcomm : amOp a * D = D * amOp a + (2 * a ^ 2) • (1 : Module.End ℂ SmoothPlane) := by
    have h1 := lie_amOp_apOp a; have h2 := lie_amOp_bpOp a (quadF b)
    rw [Ring.lie_def] at h1 h2; ext f z
    have e1 := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f z) h1
    have e2 := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f z) h2
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply, LinearMap.smul_apply,
      one_apply_eq_self, SmoothPlane.coe_sub, SmoothPlane.coe_zero, SmoothPlane.coe_smul] at e1 e2
    simp only [D, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self,
      SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    linear_combination b * e1 - a * e2
  exact endOp_pow_ladder_down hcomm (amOp_psiZero a (quadF b)) r n

private lemma polarBilinear_hoAssoc_right_edge {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    {c : ℕ → ℂ}
    (hc : ∀ k, c k ^ 2 = (16 * a * b) ^ k /
      polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)))
    {n k : ℕ} (hk : k ≤ n) :
    polarBilinear (hoAssoc a b (c n) n k) (hoAssoc a b (c n) n n) = if k = 0 then 1 else 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hpsi_ne := polarBilinear_quad_psiZero_self_ne_zero ha b
  rw [hoAssoc_def, hoAssoc_def]
  simp only [Nat.sub_self, pow_zero, one_mul, mul_apply_eq_comp]
  rw [neg_apOp_pow, LinearMap.smul_apply, smul_smul, polarBilinear_smul_left,
    polarBilinear_smul_right,
    polarBilinear_apOp_pow_left ha (n - k)
      (isPolyGaussian_hoD_pow a b k (isPolyGaussian_psiZero a (quadF b)))
      (isPolyGaussian_hoD_pow a b n (isPolyGaussian_psiZero a (quadF b))),
    amOp_pow_hoD_pow_psiZero]
  have hle : n - k ≤ n := Nat.sub_le n k
  have hsub : n - (n - k) = k := by omega
  simp only [hle, ↓reduceIte, hsub, polarBilinear_smul_right]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.sub_zero, pow_zero, one_apply_eq_self, Nat.descFactorial_self, ↓reduceIte,
      Nat.mul_zero, Nat.add_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    have hneg_sq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; simp
    have hfact_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h16 : (16 * a * b) ^ n = (2 : ℂ) ^ (4 * n) * a ^ n * b ^ n := by
      rw [show (16 * a * b : ℂ) = 2 ^ 4 * a * b by norm_num, mul_pow, mul_pow, ← pow_mul]
    rw [show n + 3 * n = 4 * n by ring, show n + n = 2 * n by ring]
    have hval : c n / (2 ^ n * a ^ n) * (-1 : ℂ) ^ n * (c n / (2 ^ (4 * n) * a ^ (2 * n) *
          b ^ n * (Nat.factorial n : ℂ)) * ((-1 : ℂ) ^ n * ((2 * a ^ 2) ^ n *
            (Nat.factorial n : ℂ) * polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b))))) =
        c n ^ 2 * polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) *
          (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (2 * a ^ 2) ^ n * (Nat.factorial n : ℂ)) /
          (2 ^ n * a ^ n * (2 ^ (4 * n) * a ^ (2 * n) * b ^ n * (Nat.factorial n : ℂ))) := by
      ring
    rw [hval, hc n, hneg_sq, h16, mul_pow (2 : ℂ) (a ^ 2) n, ← pow_mul,
      show (2 : ℂ) ^ (4 * n) = 2 ^ (3 * n) * 2 ^ n by rw [← pow_add]; congr 1; omega,
      show a ^ (2 * n) = a ^ n * a ^ n by rw [← pow_add]; congr 1; omega]
    field_simp [ha_ne, hb, hpsi_ne, hfact_ne]
  · simp [hk0, polarBilinear_hoD_pow_self_zero ha b (Nat.one_le_iff_ne_zero.mpr hk0)]

private lemma polarBilinear_hoAssoc_left_edge {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (c : ℂ)
    {n k : ℕ} (hk : k < n) :
    polarBilinear (hoAssoc a b c n k) (hoAssoc a b c n 0) = 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  rw [← hoAssoc_jordan_step ha_ne hb c hk, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, polarBilinear_sub_left ha
      (isPolyGaussian_hamiltonianOp (isPolyGaussian_hoAssoc a b c n (k + 1)))
      (isPolyGaussian_smul _ (isPolyGaussian_hoAssoc a b c n (k + 1)))
      (isPolyGaussian_hoAssoc a b c n 0),
    polarBilinear_hamiltonianOp_left ha (isPolyGaussian_hoAssoc a b c n (k + 1))
      (isPolyGaussian_hoAssoc a b c n 0),
    polarBilinear_smul_left, hoAssoc_zero ha_ne, hamiltonianOp_psiEig,
    polarBilinear_smul_right, sub_self]

/-- Exact biorthogonality relation (Eq. (23)) under `polarBilinear` for all `(n, m)` and
`(n', m')` with `m ≤ n` and `m' ≤ n'`:
`polarBilinear (Ψ_{n,m}) (Ψ_{n',m'}) = δ_{n,n'} δ_{m, n-m'}`. -/
theorem hoAssoc_polarBilinear_biorth {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) {c : ℕ → ℂ}
    (hc : ∀ k, c k ^ 2 = (16 * a * b) ^ k /
      polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)))
    {n m n' m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n') :
    polarBilinear (hoAssoc a b (c n) n m) (hoAssoc a b (c n') n' m') =
      if n = n' ∧ m = n - m' then 1 else 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  by_cases hnn' : n = n'
  · subst hnn'
    have hshift : ∀ {k k' r : ℕ}, k' ≤ n → k + r ≤ n → r ≤ k' →
        polarBilinear (hoAssoc a b (c n) n k) (hoAssoc a b (c n) n k') =
          polarBilinear (hoAssoc a b (c n) n (k + r)) (hoAssoc a b (c n) n (k' - r)) :=
      fun hk' hkr hr ↦ polarBilinear_jordanChain_shift ha (energyLevel a n)
        (hoAssoc a b (c n) n) (hoAssoc a b (c n) n)
        (fun k _ ↦ isPolyGaussian_hoAssoc a b (c n) n k)
        (fun k _ ↦ isPolyGaussian_hoAssoc a b (c n) n k)
        (fun k hk ↦ hoAssoc_jordan_step ha_ne hb (c n) hk)
        (fun k hk ↦ hoAssoc_jordan_step ha_ne hb (c n) hk) hk' hkr hr
    rcases lt_trichotomy (m + m') n with hlt | heq | hgt
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
        hshift (k := m) (k' := m') (r := m') hm' (by omega) (le_refl m'), Nat.sub_self]
      exact polarBilinear_hoAssoc_left_edge ha hb (c n) hlt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, by omega⟩ h),
        hshift (k := m) (k' := m') (r := m') hm' (by omega) (le_refl m'), heq, Nat.sub_self,
        polarBilinear_symm]
      simpa using polarBilinear_hoAssoc_right_edge ha hb hc (Nat.zero_le n)
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
        hshift (k := m) (k' := m') (r := n - m) hm' (by omega) (by omega),
        show m + (n - m) = n by omega, polarBilinear_symm]
      have hres := polarBilinear_hoAssoc_right_edge ha hb hc (n := n) (k := m' - (n - m)) (by omega)
      have hpos : m' - (n - m) ≠ 0 := by omega
      simpa [hpos] using hres
  · simp only [hnn', false_and, ↓reduceIte]
    have hE : energyLevel a n ≠ energyLevel a n' := by
      intro h; rw [energyLevel_def, energyLevel_def] at h
      have hmul : 4 * a * (n : ℂ) = 4 * a * (n' : ℂ) := by linear_combination h
      exact hnn' (Nat.cast_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) ha_ne) hmul))
    exact polarBilinear_jordanChain_eq_zero_of_ne ha hE
      (hoAssoc a b (c n) n) (hoAssoc a b (c n') n')
      (fun k _ ↦ isPolyGaussian_hoAssoc a b (c n) n k)
      (fun k _ ↦ isPolyGaussian_hoAssoc a b (c n') n' k)
      (by rw [hoAssoc_zero ha_ne]; exact hamiltonianOp_psiEig a (quadF b) (c n) n)
      (fun k hk ↦ hoAssoc_jordan_step ha_ne hb (c n) hk)
      (by rw [hoAssoc_zero ha_ne]; exact hamiltonianOp_psiEig a (quadF b) (c n') n')
      (fun k hk ↦ hoAssoc_jordan_step ha_ne hb (c n') hk) m m' hm hm'

/-- Counterexample showing literal `\langle \tilde{\Psi}_{n,m} | \Psi_{n',m'} \rangle` in
Eq. (23) (`main.tex:252-256`) disagrees with
`\langle\langle \Psi_{n,m} | \Psi_{n',m'} \rangle\rangle`
at `n = n' = 1, m = m' = 0`: `polarBilinear Ψ_{1,1} Ψ_{1,0} = 1` whereas
`polarBilinear Ψ_{1,0} Ψ_{1,0} = 0 ≠ δ_{0,0}`. -/
theorem erratum_eq3_5_literal_ne :
    let a : ℂ := 1
    let b : ℂ := 1
    let c1 : ℂ := (4 / Real.sqrt (Real.pi / 2) : ℝ)
    c1 ^ 2 = (16 * a * b) ^ 1 /
        polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) ∧
      polarBilinear (hoAssoc a b c1 1 1) (hoAssoc a b c1 1 0) = 1 ∧
      polarBilinear (hoAssoc a b c1 1 0) (hoAssoc a b c1 1 0) = 0 ∧
      polarBilinear (hoAssoc a b c1 1 0) (hoAssoc a b c1 1 0) ≠
        (if (1 : ℕ) = 1 ∧ (0 : ℕ) = 0 then (1 : ℂ) else 0) := by
  intro a b c1
  let c : ℕ → ℂ := fun k ↦ if k = 1 then c1 else ((Real.sqrt (2 * (16 : ℝ) ^ k / Real.pi) : ℝ) : ℂ)
  have hc1 : c1 ^ 2 = (16 * a * b) ^ 1 /
      polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) := by
    rw [polarBilinear_quad_psiZero_self (by norm_num : (0 : ℝ) < a.re) b]
    have hsq : Real.sqrt (Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
    dsimp only [c1, a, b]; rw [← Complex.ofReal_pow, div_pow, hsq]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
  have hc : ∀ k, c k ^ 2 = (16 * a * b) ^ k /
      polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)) := fun k ↦ by
    by_cases hk : k = 1
    · subst hk; simpa [c] using hc1
    · simp only [c, hk, ↓reduceIte]
      rw [polarBilinear_quad_psiZero_self (by norm_num : (0 : ℝ) < a.re) b]
      have hsq : Real.sqrt (2 * (16 : ℝ) ^ k / Real.pi) ^ 2 = 2 * (16 : ℝ) ^ k / Real.pi :=
        Real.sq_sqrt (by positivity)
      rw [← Complex.ofReal_pow, hsq]; dsimp only [a, b]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have h10 : polarBilinear (hoAssoc a b c1 1 1) (hoAssoc a b c1 1 0) = 1 := by
    have h := hoAssoc_polarBilinear_biorth (by norm_num : (0 : ℝ) < a.re) (by norm_num : b ≠ 0) hc
      (n := 1) (m := 1) (n' := 1) (m' := 0) (by decide) (by decide)
    simpa [c] using h
  have h00 : polarBilinear (hoAssoc a b c1 1 0) (hoAssoc a b c1 1 0) = 0 := by
    rw [hoAssoc_zero (by norm_num : a ≠ 0),
      polarBilinear_psiEig_self (by norm_num : (0 : ℝ) < a.re) (quadF b) c1 1]
    simp
  have hne : polarBilinear (hoAssoc a b c1 1 0) (hoAssoc a b c1 1 0) ≠
      (if (1 : ℕ) = 1 ∧ (0 : ℕ) = 0 then (1 : ℂ) else 0) := by
    rw [h00]; simp
  exact ⟨hc1, h10, h00, hne⟩

/-- `P₂T` invariance (`P₂T Ψ_{n,m} = Ψ_{n,m}`) when `a`, `b`, and `c` are real. -/
theorem p2TOp_hoAssoc {a b c : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hc : c.im = 0)
    (n m : ℕ) : p2TOp (hoAssoc a b c n m) = hoAssoc a b c n m := by
  have ha_conj : conj a = a := Complex.conj_eq_iff_im.mpr ha
  have hb_conj : conj b = b := Complex.conj_eq_iff_im.mpr hb
  have hc_conj : conj c = c := Complex.conj_eq_iff_im.mpr hc
  have hF_conj : ∀ k, ((quadF b).coeff k).im = 0 := quadF_coeff_im_zero hb
  have h_ap : ∀ f : SmoothPlane, p2TOp (apOp a f) = apOp a (p2TOp f) := fun f ↦ by
    ext z; have hdz := congrArg (fun g : SmoothPlane ↦ g z) (dz_p2TOp f)
    simp only [apOp_apply, p2TOp_apply, SmoothPlane.coe_sub, SmoothPlane.coe_smul,
      SmoothPlane.coe_mul, zBarCoord_apply, dz_apply] at hdz ⊢
    rw [map_sub, map_mul, map_mul, ha_conj, conj_conj, hdz]
  have h_bp : ∀ f : SmoothPlane, p2TOp (bpOp a (quadF b) f) = bpOp a (quadF b) (p2TOp f) := by
    intro f; ext z; have hdzb := congrArg (fun g : SmoothPlane ↦ g z) (dzBar_p2TOp f)
    have hp := congrArg (fun g : SmoothPlane ↦ g z) (p2TOp_polyZBar
      (P := Polynomial.derivative (quadF b)) fun k ↦ by
        rw [Polynomial.coeff_derivative]; simp [hF_conj (k + 1)])
    simp only [bpOp_apply, p2TOp_apply, SmoothPlane.coe_sub, SmoothPlane.coe_smul,
      SmoothPlane.coe_mul, zCoord_apply, polyZBar_apply, dzBar_apply] at hdzb hp ⊢
    simp only [conj_conj] at hp
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, ha_conj, conj_conj, hdzb, hp]
  have h_D_pow : ∀ k : ℕ, ∀ f : SmoothPlane,
      p2TOp (((b • apOp a - a • bpOp a (quadF b)) ^ k) f) =
        ((b • apOp a - a • bpOp a (quadF b)) ^ k) (p2TOp f) := by
    intro k f; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply]
      have hsub : ∀ u v : SmoothPlane, p2TOp (u - v) = p2TOp u - p2TOp v := fun u v ↦ by
        ext z; simp
      rw [hsub, p2TOp_smul, p2TOp_smul, hb_conj, ha_conj, h_ap, h_bp, ih, mul_apply_eq_comp]; rfl
  have h_negAp_pow : ∀ k : ℕ, ∀ f : SmoothPlane,
      p2TOp (((-apOp a) ^ k) f) = ((-apOp a) ^ k) (p2TOp f) := by
    intro k f; rw [neg_apOp_pow, LinearMap.smul_apply, p2TOp_smul,
      show conj ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k by simp]
    congr 1; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, h_ap, ih, ← mul_apply_eq_comp, ← pow_succ']
  have hpsi : p2TOp (psiZero a (quadF b)) = psiZero a (quadF b) := by
    simpa [psiEig_zero] using p2TOp_psiEig ha hF_conj (by simp : (1 : ℂ).im = 0) 0
  have hscal_conj :
      conj (c / (2 ^ (n + 3 * m) * a ^ (n + m) * b ^ m * (Nat.factorial m : ℂ))) =
        c / (2 ^ (n + 3 * m) * a ^ (n + m) * b ^ m * (Nat.factorial m : ℂ)) := by
    simp only [map_div₀, map_mul, map_pow, map_ofNat, map_natCast, ha_conj, hb_conj, hc_conj]
  rw [hoAssoc_def, p2TOp_smul, hscal_conj, mul_apply_eq_comp, h_negAp_pow, h_D_pow, hpsi]

/-- Biorthogonality of `hoAssoc` under the `P₂T` pairing `polarPairing` when `a`, `b`, and `c k`
are real (`0 < a.re`, `b ≠ 0`). -/
theorem hoAssoc_polarPairing_biorth {a b : ℂ} (ha_pos : 0 < a.re) (ha_im : a.im = 0)
    (hb_ne : b ≠ 0) (hb_im : b.im = 0) {c : ℕ → ℂ} (hc_im : ∀ k, (c k).im = 0)
    (hc : ∀ k, c k ^ 2 = (16 * a * b) ^ k /
      polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)))
    {n m n' m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n') :
    polarPairing (hoAssoc a b (c n) n m) (hoAssoc a b (c n') n' m') =
      if n = n' ∧ m = n - m' then 1 else 0 := by
  rw [polarPairing_eq_polarBilinear_of_p2TOp (p2TOp_hoAssoc ha_im hb_im (hc_im n) n m)]
  exact hoAssoc_polarBilinear_biorth ha_pos hb_ne hc hm hm'

/-! ### Section 3.1 Eqs. (24)–(25): Span, resolution of identity, and Jordan-block action -/

private lemma dz_zCoord_pow (q : ℕ) : dz (zCoord ^ q) = (q : ℂ) • (zCoord ^ (q - 1)) := by
  induction q with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ q ih =>
    rw [pow_succ, Derivation.leibniz, dz_zCoord, ih]; simp only [smul_eq_mul, mul_one]; ext z
    cases q with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, SmoothPlane.coe_add, SmoothPlane.coe_mul,
        SmoothPlane.coe_smul, SmoothPlane.coe_pow, zCoord_apply, pow_succ]
      push_cast; ring

private lemma dz_zBarCoord_pow (p : ℕ) : dz (zBarCoord ^ p) = 0 := by
  induction p with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ p ih => rw [pow_succ, Derivation.leibniz, dz_zBarCoord, ih, smul_zero, zero_add, smul_zero]

private lemma dzBar_zCoord_pow (q : ℕ) : dzBar (zCoord ^ q) = 0 := by
  induction q with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ q ih => rw [pow_succ, Derivation.leibniz, dzBar_zCoord, ih, smul_zero, zero_add, smul_zero]

private lemma dzBar_zBarCoord_pow (p : ℕ) :
    dzBar (zBarCoord ^ p) = (p : ℂ) • (zBarCoord ^ (p - 1)) := by
  induction p with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ p ih =>
    rw [pow_succ, Derivation.leibniz, dzBar_zBarCoord, ih]; simp only [smul_eq_mul, mul_one]; ext z
    cases p with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, SmoothPlane.coe_add, SmoothPlane.coe_mul,
        SmoothPlane.coe_smul, SmoothPlane.coe_pow, zBarCoord_apply, pow_succ]
      push_cast; ring

private lemma apOp_monomial_psiZero (a b : ℂ) (q p : ℕ) :
    apOp a (zCoord ^ q * zBarCoord ^ p * psiZero a (quadF b)) =
      (q : ℂ) • (zCoord ^ (q - 1) * zBarCoord ^ p * psiZero a (quadF b)) -
        (2 * a) • (zCoord ^ q * zBarCoord ^ (p + 1) * psiZero a (quadF b)) := by
  rw [apOp_apply, Derivation.leibniz, dz_psiZero, Derivation.leibniz, dz_zCoord_pow,
    dz_zBarCoord_pow]; ext z
  simp only [smul_eq_mul, mul_zero, zero_add, SmoothPlane.coe_sub, SmoothPlane.coe_add,
    SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_neg, SmoothPlane.coe_pow,
    zCoord_apply, zBarCoord_apply, pow_succ]
  ring

private lemma bpOp_monomial_psiZero (a b : ℂ) (q p : ℕ) :
    bpOp a (quadF b) (zCoord ^ q * zBarCoord ^ p * psiZero a (quadF b)) =
      (p : ℂ) • (zCoord ^ q * zBarCoord ^ (p - 1) * psiZero a (quadF b)) -
        (2 * a) • (zCoord ^ (q + 1) * zBarCoord ^ p * psiZero a (quadF b)) -
        (4 * b) • (zCoord ^ q * zBarCoord ^ (p + 1) * psiZero a (quadF b)) := by
  rw [bpOp_apply, Derivation.leibniz, dzBar_psiZero, Derivation.leibniz, dzBar_zCoord_pow,
    dzBar_zBarCoord_pow]; ext z
  simp only [quadF_derivative, polyZBar_apply, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, smul_eq_mul, mul_zero, add_zero, SmoothPlane.coe_sub, SmoothPlane.coe_add,
    SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_neg, SmoothPlane.coe_pow,
    zCoord_apply, zBarCoord_apply, pow_succ]
  ring

private def TriSpan (T : ℕ → ℕ → SmoothPlane) (N : ℕ) (f : SmoothPlane) : Prop :=
  ∃ coeff : ℕ → ℕ → ℂ,
    f = ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1), coeff n i • T n i

private lemma triSpan_zero (T : ℕ → ℕ → SmoothPlane) (N : ℕ) : TriSpan T N 0 :=
  ⟨fun _ _ ↦ 0, by simp⟩

private lemma triSpan_mono {T : ℕ → ℕ → SmoothPlane} {N M : ℕ} {f : SmoothPlane} (hNM : N ≤ M)
    (hf : TriSpan T N f) : TriSpan T M f := by
  rcases hf with ⟨coeff, rfl⟩
  refine ⟨fun n i ↦ if n ≤ N then coeff n i else 0, ?_⟩
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNM)) (fun n _ hn ↦
    Finset.sum_eq_zero fun i _ ↦ by rw [Finset.mem_range] at hn; simp [show ¬ n ≤ N by omega])]
  exact Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun i _ ↦ by
    simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)]

private lemma triSpan_smul {T : ℕ → ℕ → SmoothPlane} {N : ℕ} (α : ℂ) {f : SmoothPlane}
    (hf : TriSpan T N f) : TriSpan T N (α • f) := by
  rcases hf with ⟨coeff, rfl⟩
  exact ⟨fun n i ↦ α * coeff n i, by simp only [Finset.smul_sum, smul_smul]⟩

private lemma triSpan_add {T : ℕ → ℕ → SmoothPlane} {N : ℕ} {f₁ f₂ : SmoothPlane}
    (h₁ : TriSpan T N f₁) (h₂ : TriSpan T N f₂) : TriSpan T N (f₁ + f₂) := by
  rcases h₁ with ⟨c₁, rfl⟩; rcases h₂ with ⟨c₂, rfl⟩
  refine ⟨fun n i ↦ c₁ n i + c₂ n i, ?_⟩
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm

private lemma triSpan_sub {T : ℕ → ℕ → SmoothPlane} {N : ℕ} {f₁ f₂ : SmoothPlane}
    (h₁ : TriSpan T N f₁) (h₂ : TriSpan T N f₂) : TriSpan T N (f₁ - f₂) := by
  rw [sub_eq_add_neg, show -f₂ = (-1 : ℂ) • f₂ by ext z; simp]
  exact triSpan_add h₁ (triSpan_smul (-1) h₂)

private lemma triSpan_sum {T : ℕ → ℕ → SmoothPlane} {N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → SmoothPlane) (hg : ∀ x ∈ s, TriSpan T N (g x)) : TriSpan T N (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using triSpan_zero T N
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact triSpan_add (hg x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))

private lemma apOp_pow_bpOp_pow_inHoSpan {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (c : ℕ → ℂ) (hc : ∀ k, c k ≠ 0) (n i : ℕ) (hi : i ≤ n) :
    TriSpan (fun k m ↦ hoAssoc a b (c k) k m) n
      (((apOp a ^ i) * (bpOp a (quadF b) ^ (n - i))) (psiZero a (quadF b))) := by
  set D : Module.End ℂ SmoothPlane := b • apOp a - a • bpOp a (quadF b)
  let u : Module.End ℂ SmoothPlane := -(b / a) • (-apOp a)
  let v : Module.End ℂ SmoothPlane := -(1 / a) • D
  have hbp : bpOp a (quadF b) = u + v := by
    dsimp only [u, v, D]; ext f z
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.sub_apply, SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_neg,
      SmoothPlane.coe_smul]
    field_simp [ha]; ring
  have hcomm_ap_D : Commute (apOp a) D :=
    ((Commute.refl _).smul_right b).sub_right ((commute_apOp_bpOp a (quadF b)).smul_right a)
  have hcomm_uv : Commute u v :=
    ((hcomm_ap_D.neg_left).smul_left (-(b / a))).smul_right (-(1 / a))
  have hbin : bpOp a (quadF b) ^ (n - i) =
      ∑ m ∈ Finset.range (n - i + 1),
        u ^ (n - i - m) * v ^ m * (((n - i).choose m : ℕ) : Module.End ℂ SmoothPlane) := by
    rw [hbp]; have h := hcomm_uv.add_pow (n - i); rw [← Finset.sum_flip] at h; rw [h]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp [Nat.choose_symm hm_le, show n - i - (n - i - m) = m by omega]
  have hterm : ∀ m ∈ Finset.range (n - i + 1),
      ∃ α : ℂ,
        ((apOp a ^ i) * (u ^ (n - i - m) * v ^ m *
            (((n - i).choose m : ℕ) : Module.End ℂ SmoothPlane))) (psiZero a (quadF b)) =
          α • hoAssoc a b (c n) n m := by
    intro m hm
    have hm_le : m ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hap_i : apOp a ^ i = (-1 : ℂ) ^ i • ((-apOp a) ^ i) := by
      conv_lhs => rw [show apOp a = (-1 : ℂ) • (-apOp a) by ext f z; simp, smul_pow]
    have hu_pow : u ^ (n - i - m) = (-(b / a)) ^ (n - i - m) • ((-apOp a) ^ (n - i - m)) := by
      dsimp only [u]; rw [smul_pow]
    have hv_pow : v ^ m = (-(1 / a)) ^ m • (D ^ m) := by dsimp only [v]; rw [smul_pow]
    have hden_ne : c n / (2 ^ (n + 3 * m) * a ^ (n + m) * b ^ m * (Nat.factorial m : ℂ)) ≠ 0 :=
      div_ne_zero (hc n) (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ ha)) (pow_ne_zero _ hb))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
    refine ⟨((-1 : ℂ) ^ i * (-(b / a)) ^ (n - i - m) * (-(1 / a)) ^ m *
        ((n - i).choose m : ℂ)) /
      (c n / (2 ^ (n + 3 * m) * a ^ (n + m) * b ^ m * (Nat.factorial m : ℂ))), ?_⟩
    have hnat : ((((n - i).choose m : ℕ) : Module.End ℂ SmoothPlane) (psiZero a (quadF b))) =
        ((n - i).choose m : ℂ) • psiZero a (quadF b) := by ext z; simp
    rw [hoAssoc_def, smul_smul, div_mul_cancel₀ _ hden_ne, hap_i, hu_pow, hv_pow]
    simp only [smul_mul_assoc, mul_smul_comm, LinearMap.smul_apply, smul_smul]
    rw [mul_apply_eq_comp ((-apOp a) ^ i),
      mul_apply_eq_comp ((-apOp a) ^ (n - i - m) * D ^ m), hnat, map_smul, map_smul,
      ← mul_apply_eq_comp ((-apOp a) ^ i), ← mul_assoc, ← pow_add,
      show i + (n - i - m) = n - m by omega, smul_smul]
    congr 1; ring
  choose α hα using hterm
  let coeff : ℕ → ℕ → ℂ := fun k m ↦
    if k = n then (if hm : m ∈ Finset.range (n - i + 1) then α m hm else 0) else 0
  refine ⟨coeff, ?_⟩
  rw [hbin, Finset.mul_sum]; simp only [LinearMap.sum_apply]
  rw [Finset.sum_eq_single n (fun k _ hkn ↦ Finset.sum_eq_zero fun m _ ↦ by simp [coeff, hkn])
    (fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn)]
  have hsub : Finset.range (n - i + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun m _ hm_not ↦ by
    simp only [coeff, ↓reduceIte, dite_eq_right_iff.mpr (fun hm_in ↦ absurd hm_in hm_not),
      zero_smul])]
  exact Finset.sum_congr rfl fun m hm ↦ by simp only [coeff, ↓reduceIte, hm, ↓reduceDIte, hα m hm]

private lemma monomial_inHoSpan {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (c : ℕ → ℂ) (hc : ∀ k, c k ≠ 0) (d : ℕ) :
    ∀ q p : ℕ, q + p ≤ d →
      TriSpan (fun k m ↦ hoAssoc a b (c k) k m) d
        (zCoord ^ q * zBarCoord ^ p * psiZero a (quadF b)) := by
  let hoT : ℕ → ℕ → SmoothPlane := fun k m ↦ hoAssoc a b (c k) k m
  let apBpT : ℕ → ℕ → SmoothPlane :=
    fun n i ↦ ((apOp a ^ i) * (bpOp a (quadF b) ^ (n - i))) (psiZero a (quadF b))
  have h_to_Ho : ∀ {N : ℕ} {f : SmoothPlane}, TriSpan apBpT N f → TriSpan hoT N f := by
    rintro N f ⟨coeff, rfl⟩
    refine triSpan_sum (Finset.range (N + 1)) _ fun n hn ↦ ?_
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    refine triSpan_sum (Finset.range (n + 1)) _ fun i hi ↦ ?_
    exact triSpan_mono hnN (triSpan_smul _ (apOp_pow_bpOp_pow_inHoSpan ha hb c hc n i
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  have hApBp_ap : ∀ {N : ℕ} {f : SmoothPlane},
      TriSpan apBpT N f → TriSpan apBpT (N + 1) (apOp a f) := by
    rintro N f ⟨coeff, rfl⟩
    refine ⟨fun n i ↦ if 1 ≤ n ∧ 1 ≤ i then coeff (n - 1) (i - 1) else 0, ?_⟩
    rw [map_sum]; conv_rhs => rw [Finset.sum_range_succ']
    have hz0 : (∑ i ∈ Finset.range 1, (if 1 ≤ 0 ∧ 1 ≤ i then coeff (0 - 1) (i - 1) else 0) •
        apBpT 0 i) = 0 := by simp
    rw [hz0, add_zero]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_sum]; conv_rhs => rw [Finset.sum_range_succ']
    have hz1 : (if 1 ≤ n + 1 ∧ 1 ≤ 0 then coeff (n + 1 - 1) (0 - 1) else 0) •
        apBpT (n + 1) 0 = 0 := by simp
    rw [hz1, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Nat.le_add_left, and_self, ↓reduceIte, Nat.add_sub_cancel, map_smul, apBpT,
      ← mul_apply_eq_comp (apOp a), ← mul_assoc, ← pow_succ']
    congr 2; rw [show n + 1 - (i + 1) = n - i by omega]
  have hApBp_bp : ∀ {N : ℕ} {f : SmoothPlane},
      TriSpan apBpT N f → TriSpan apBpT (N + 1) (bpOp a (quadF b) f) := by
    rintro N f ⟨coeff, rfl⟩
    refine ⟨fun n i ↦ if 1 ≤ n ∧ i < n then coeff (n - 1) i else 0, ?_⟩
    rw [map_sum]; conv_rhs => rw [Finset.sum_range_succ']
    have hz0 : (∑ i ∈ Finset.range 1, (if 1 ≤ 0 ∧ i < 0 then coeff (0 - 1) i else 0) •
        apBpT 0 i) = 0 := by simp
    rw [hz0, add_zero]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_sum]; conv_rhs => rw [Finset.sum_range_succ (n := n + 1)]
    have hlast : (if 1 ≤ n + 1 ∧ n + 1 < n + 1 then coeff (n + 1 - 1) (n + 1) else 0) •
        apBpT (n + 1) (n + 1) = 0 := by simp
    rw [hlast, add_zero]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n + 1 := Finset.mem_range.mp hi
    have hcomm : Commute (apOp a ^ i) (bpOp a (quadF b)) :=
      (commute_apOp_bpOp a (quadF b)).pow_left i
    have hstep : bpOp a (quadF b) (apBpT n i) = apBpT (n + 1) i := by
      dsimp only [apBpT]
      rw [← mul_apply_eq_comp (bpOp a (quadF b)), ← mul_assoc, ← hcomm.eq, mul_assoc,
        ← pow_succ', show n + 1 - i = n - i + 1 by omega]
    simp only [Nat.le_add_left, hin, and_self, ↓reduceIte, Nat.add_sub_cancel, map_smul, hstep]
  have h_mem : ∀ d q p : ℕ, q + p ≤ d →
      TriSpan apBpT d (zCoord ^ q * zBarCoord ^ p * psiZero a (quadF b)) := by
    intro d; induction d with
    | zero =>
      intro q p hqp; have hq0 : q = 0 := by omega
      have hp0 : p = 0 := by omega
      subst hq0 hp0; exact ⟨fun _ _ ↦ 1, by simp [apBpT]⟩
    | succ d ih =>
      have hp_pos : ∀ q p : ℕ, q + (p + 1) ≤ d + 1 →
          TriSpan apBpT (d + 1) (zCoord ^ q * zBarCoord ^ (p + 1) * psiZero a (quadF b)) := by
        intro q p hqp
        have h_ap := hApBp_ap (ih q p (by omega))
        have h_low : TriSpan apBpT (d + 1) ((q : ℂ) • (zCoord ^ (q - 1) * zBarCoord ^ p *
            psiZero a (quadF b))) := by
          by_cases hq0 : q = 0
          · subst hq0; simpa using triSpan_zero apBpT (d + 1)
          · exact triSpan_smul _ (triSpan_mono (Nat.le_succ d) (ih (q - 1) p (by omega)))
        have h_eq : zCoord ^ q * zBarCoord ^ (p + 1) * psiZero a (quadF b) =
            -(1 / (2 * a)) • (apOp a (zCoord ^ q * zBarCoord ^ p * psiZero a (quadF b)) -
              (q : ℂ) • (zCoord ^ (q - 1) * zBarCoord ^ p * psiZero a (quadF b))) := by
          rw [apOp_monomial_psiZero]; ext z
          simp only [sub_sub_cancel_left, SmoothPlane.coe_smul, SmoothPlane.coe_neg]
          field_simp [ha]
        rw [h_eq]; exact triSpan_smul _ (triSpan_sub h_ap h_low)
      intro q p hqp; cases p with
      | zero =>
        cases q with
        | zero => exact triSpan_mono (Nat.zero_le (d + 1)) ⟨fun _ _ ↦ 1, by simp [apBpT]⟩
        | succ q' =>
          have h_bp := hApBp_bp (ih q' 0 (by omega)); have h_z1 := hp_pos q' 0 (by omega)
          have h_eq : zCoord ^ (q' + 1) * zBarCoord ^ 0 * psiZero a (quadF b) =
              -(1 / (2 * a)) • (bpOp a (quadF b) (zCoord ^ q' * zBarCoord ^ 0 *
                psiZero a (quadF b)) + (4 * b) • (zCoord ^ q' * zBarCoord ^ 1 *
                psiZero a (quadF b))) := by
            rw [bpOp_monomial_psiZero]; ext z
            simp only [CharP.cast_eq_zero, zero_smul, zero_sub, zero_add, SmoothPlane.coe_add,
              SmoothPlane.coe_sub, SmoothPlane.coe_neg, SmoothPlane.coe_smul]
            field_simp [ha]; ring
          rw [h_eq]; exact triSpan_smul _ (triSpan_add h_bp (triSpan_smul _ h_z1))
      | succ p' => exact hp_pos q p' hqp
  intro q p hqp; exact h_to_Ho (h_mem d q p hqp)

/-- Completeness of `{hoAssoc a b (c n) n m | m ≤ n}` on all polynomial-Gaussian functions
`IsPolyGaussian a (quadF b)` (when `a ≠ 0`, `b ≠ 0`, and `∀ k, c k ≠ 0`). -/
theorem ho_basis_span {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {c : ℕ → ℂ}
    (hc : ∀ k, c k ≠ 0) {f : SmoothPlane} (hf : IsPolyGaussian a (quadF b) f) :
    ∃ N : ℕ, ∃ coeff : ℕ → ℕ → ℂ,
      f = ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (n + 1),
        coeff n m • hoAssoc a b (c n) n m := by
  let hoT : ℕ → ℕ → SmoothPlane := fun k m ↦ hoAssoc a b (c k) k m
  suffices h : ∃ N : ℕ, TriSpan hoT N f from h
  rcases (isPolyGaussian_iff a (quadF b) f).mp hf with ⟨P, rfl⟩
  clear hf
  induction P using MvPolynomial.induction_on' with
  | monomial d α =>
    rw [evalBivar_monomial, smul_mul_assoc]
    exact ⟨d 0 + d 1, triSpan_smul α (monomial_inHoSpan ha hb c hc (d 0 + d 1) (d 0) (d 1)
      (le_refl _))⟩
  | add P Q hP hQ =>
    rcases hP with ⟨N₁, hP⟩; rcases hQ with ⟨N₂, hQ⟩
    rw [evalBivar_add, add_mul]
    exact ⟨max N₁ N₂, triSpan_add (triSpan_mono (le_max_left N₁ N₂) hP)
      (triSpan_mono (le_max_right N₁ N₂) hQ)⟩

private lemma ho_basis_coeff_eq_polarBilinear {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    {c : ℕ → ℂ}
    (hc : ∀ k, c k ^ 2 = (16 * a * b) ^ k /
      polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)))
    {f : SmoothPlane} {N : ℕ} {coeff : ℕ → ℕ → ℂ}
    (hf : f = ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (n + 1),
      coeff n m • hoAssoc a b (c n) n m)
    {n' m' : ℕ} (hm' : m' ≤ n') :
    polarBilinear (hoAssoc a b (c n') n' (n' - m')) f =
      if n' ≤ N then coeff n' m' else 0 := by
  have hpg : ∀ n ∈ Finset.range (N + 1),
      IsPolyGaussian a (quadF b)
        (∑ m ∈ Finset.range (n + 1), coeff n m • hoAssoc a b (c n) n m) := fun n _ ↦
    isPolyGaussian_sum _ a (quadF b) _ fun m _ ↦
      isPolyGaussian_smul _ (isPolyGaussian_hoAssoc a b (c n) n m)
  rw [hf, polarBilinear_sum_right _ ha (isPolyGaussian_hoAssoc a b (c n') n' (n' - m')) _ hpg]
  have hinner : ∀ n ∈ Finset.range (N + 1),
      polarBilinear (hoAssoc a b (c n') n' (n' - m'))
          (∑ m ∈ Finset.range (n + 1), coeff n m • hoAssoc a b (c n) n m) =
        if n = n' then coeff n' m' else 0 := by
    intro n _
    rw [polarBilinear_sum_right _ ha (isPolyGaussian_hoAssoc a b (c n') n' (n' - m')) _
      fun m _ ↦ isPolyGaussian_smul _ (isPolyGaussian_hoAssoc a b (c n) n m)]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        polarBilinear (hoAssoc a b (c n') n' (n' - m')) (coeff n m • hoAssoc a b (c n) n m) =
          if n = n' ∧ m = m' then coeff n' m' else 0 := by
      intro m hm; have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [polarBilinear_smul_right, hoAssoc_polarBilinear_biorth ha hb hc (Nat.sub_le n' m') hmn]
      by_cases hcond : n' = n ∧ n' - m' = n' - m
      · have heq : n = n' ∧ m = m' := ⟨hcond.1.symm, by omega⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
          ite_eq_left_iff.mpr (fun h ↦ absurd heq h), mul_one, heq.1, heq.2]
      · have hne : ¬ (n = n' ∧ m = m') := by rintro ⟨rfl, rfl⟩; exact hcond ⟨rfl, rfl⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hnn' : n = n'
    · subst hnn'; simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single m' (fun m _ hne ↦ by simp [hne])
        (fun hm_not ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm')) hm_not),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · simp only [hnn', false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner]
  by_cases hn'N : n' ≤ N
  · simp only [hn'N, ↓reduceIte]
    rw [Finset.sum_eq_single n' (fun n _ hne ↦ by simp [hne])
      (fun hn_not ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn'N)) hn_not),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · simp only [hn'N, ↓reduceIte]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_lt : n < N + 1 := Finset.mem_range.mp hn
    simp [show n ≠ n' by omega]

/-- Finite-support resolution of identity (Eq. (24)) on all polynomial-Gaussian functions
`IsPolyGaussian a (quadF b)`. -/
theorem ho_resolution_of_identity {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) {c : ℕ → ℂ}
    (hc : ∀ k, c k ^ 2 = (16 * a * b) ^ k /
      polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)))
    {f : SmoothPlane} (hf : IsPolyGaussian a (quadF b) f) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      f = ∑ n ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (n + 1),
        (polarBilinear (hoAssoc a b (c n) n (n - m)) f) • hoAssoc a b (c n) n m := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hpsi_ne := polarBilinear_quad_psiZero_self_ne_zero ha b
  have hc_ne : ∀ k, c k ≠ 0 := fun k hk ↦ by
    have h0 := hc k; rw [hk, zero_pow (by norm_num)] at h0
    exact div_ne_zero (pow_ne_zero k (mul_ne_zero (mul_ne_zero (by norm_num) ha_ne) hb))
      hpsi_ne h0.symm
  obtain ⟨N, coeff, hspan⟩ := ho_basis_span ha_ne hb hc_ne hf
  refine ⟨N, fun M hNM ↦ ?_⟩
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNM)) (fun n _ hn_not ↦
    Finset.sum_eq_zero fun m hm ↦ by
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hn_gt : ¬ n ≤ N := by rw [Finset.mem_range] at hn_not; omega
      rw [ho_basis_coeff_eq_polarBilinear ha hb hc hspan hmn,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hn_gt), zero_smul])]
  conv_lhs => rw [hspan]
  refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [ho_basis_coeff_eq_polarBilinear ha hb hc hspan hmn,
    ite_eq_left_iff.mpr (fun h ↦ absurd hnN h)]

/-- Finite-support Jordan-block decomposition of `hamiltonianOp a (quadF b)` (Eq. (25)) on all
polynomial-Gaussian functions `IsPolyGaussian a (quadF b)`. -/
theorem ho_hamiltonianOp_decomposition {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) {c : ℕ → ℂ}
    (hc : ∀ k, c k ^ 2 = (16 * a * b) ^ k /
      polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)))
    {f : SmoothPlane} (hf : IsPolyGaussian a (quadF b) f) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      hamiltonianOp a (quadF b) f =
        ∑ n ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (n + 1),
          (energyLevel a n * polarBilinear (hoAssoc a b (c n) n (n - m)) f) •
            hoAssoc a b (c n) n m +
        ∑ n ∈ Finset.range (M + 1), ∑ m ∈ Finset.range n,
          (polarBilinear (hoAssoc a b (c n) n (n - m - 1)) f) • hoAssoc a b (c n) n m := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  obtain ⟨N, hres⟩ := ho_resolution_of_identity ha hb hc hf
  refine ⟨N, fun M hNM ↦ ?_⟩
  have hdecomp : ∀ n : ℕ,
      hamiltonianOp a (quadF b)
          (∑ m ∈ Finset.range (n + 1),
            (polarBilinear (hoAssoc a b (c n) n (n - m)) f) • hoAssoc a b (c n) n m) =
        ∑ m ∈ Finset.range (n + 1),
          (energyLevel a n * polarBilinear (hoAssoc a b (c n) n (n - m)) f) •
            hoAssoc a b (c n) n m +
        ∑ m ∈ Finset.range n,
          (polarBilinear (hoAssoc a b (c n) n (n - m - 1)) f) • hoAssoc a b (c n) n m := by
    intro n; rw [map_sum]
    have hH_term : ∀ m ∈ Finset.range (n + 1),
        hamiltonianOp a (quadF b)
            ((polarBilinear (hoAssoc a b (c n) n (n - m)) f) • hoAssoc a b (c n) n m) =
          (energyLevel a n * polarBilinear (hoAssoc a b (c n) n (n - m)) f) •
              hoAssoc a b (c n) n m +
            (if m = 0 then 0 else
              (polarBilinear (hoAssoc a b (c n) n (n - m)) f) • hoAssoc a b (c n) n (m - 1)) := by
      intro m hm; have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); rw [map_smul]
      cases m with
      | zero =>
        simp only [↓reduceIte, add_zero, hoAssoc_zero ha_ne, hamiltonianOp_psiEig, smul_smul,
          mul_comm]
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hstep := hoAssoc_jordan_step ha_ne hb (c n) (n := n) (m := k) (by omega)
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hstep
        rw [eq_add_of_sub_eq' hstep, smul_add, smul_smul, mul_comm (polarBilinear _ f)]
    rw [Finset.sum_congr rfl hH_term, Finset.sum_add_distrib]
    congr 1
    cases n with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [show k + 1 - (m + 1) = k + 1 - m - 1 by omega]
  conv_lhs => rw [hres M hNM, map_sum]
  rw [Finset.sum_congr rfl fun n _ ↦ hdecomp n, Finset.sum_add_distrib]

/-- `P₂T` pairing version of the resolution of identity (Eq. (24)) for real parameters
`a, b, c k` (`0 < a.re`, `b ≠ 0`). -/
theorem ho_resolution_of_identity_polarPairing {a b : ℂ} (ha_pos : 0 < a.re) (ha_im : a.im = 0)
    (hb_ne : b ≠ 0) (hb_im : b.im = 0) {c : ℕ → ℂ} (hc_im : ∀ k, (c k).im = 0)
    (hc : ∀ k, c k ^ 2 = (16 * a * b) ^ k /
      polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)))
    {f : SmoothPlane} (hf : IsPolyGaussian a (quadF b) f) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      f = ∑ n ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (n + 1),
        (polarPairing (hoAssoc a b (c n) n (n - m)) f) • hoAssoc a b (c n) n m := by
  obtain ⟨N, hres⟩ := ho_resolution_of_identity ha_pos hb_ne hc hf
  refine ⟨N, fun M hNM ↦ ?_⟩; conv_lhs => rw [hres M hNM]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [polarPairing_eq_polarBilinear_of_p2TOp (p2TOp_hoAssoc ha_im hb_im (hc_im n) n (n - m))]

/-- `P₂T` pairing version of the Jordan-block decomposition of `hamiltonianOp a (quadF b)`
(Eq. (25)) for real parameters `a, b, c k` (`0 < a.re`, `b ≠ 0`). -/
theorem ho_hamiltonianOp_decomposition_polarPairing {a b : ℂ} (ha_pos : 0 < a.re)
    (ha_im : a.im = 0) (hb_ne : b ≠ 0) (hb_im : b.im = 0) {c : ℕ → ℂ}
    (hc_im : ∀ k, (c k).im = 0)
    (hc : ∀ k, c k ^ 2 = (16 * a * b) ^ k /
      polarBilinear (psiZero a (quadF b)) (psiZero a (quadF b)))
    {f : SmoothPlane} (hf : IsPolyGaussian a (quadF b) f) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      hamiltonianOp a (quadF b) f =
        ∑ n ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (n + 1),
          (energyLevel a n * polarPairing (hoAssoc a b (c n) n (n - m)) f) •
            hoAssoc a b (c n) n m +
        ∑ n ∈ Finset.range (M + 1), ∑ m ∈ Finset.range n,
          (polarPairing (hoAssoc a b (c n) n (n - m - 1)) f) • hoAssoc a b (c n) n m := by
  obtain ⟨N, hdec⟩ := ho_hamiltonianOp_decomposition ha_pos hb_ne hc hf
  refine ⟨N, fun M hNM ↦ ?_⟩; rw [hdec M hNM]; congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [polarPairing_eq_polarBilinear_of_p2TOp (p2TOp_hoAssoc ha_im hb_im (hc_im n) n (n - m))]
  · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [polarPairing_eq_polarBilinear_of_p2TOp
      (p2TOp_hoAssoc ha_im hb_im (hc_im n) n (n - m - 1))]

end Papers.arxiv_2111_01617
