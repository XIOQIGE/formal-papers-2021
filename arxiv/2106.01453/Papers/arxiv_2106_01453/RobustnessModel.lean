module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Chen, Jean-Bernard Lasserre, Victor
   Magron, and Edouard Pauwels, "Semialgebraic Representation of Monotone Deep Equilibrium Models
   and Applications to Certification", arXiv:2106.01453 (v1), https://arxiv.org/abs/2106.01453.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01453.MonDEQ
public import Papers.arxiv_2106_01453.POP

/-!
# Robustness Model (`CertMON-i`) and Shor Certification Criterion

Formalization of Section 3.1 (`Robustness Model`, lines 148–158) and the Robustness Model column
of Table 1 (lines 225–237) of Chen–Lasserre–Magron–Pauwels (`arXiv:2106.01453v1`):

1. **Score-gap vector & objectives (`\eqref{certmon}`)**: `scoreGapVec`, `certMonRawObj`,
   `certMonObj`, and evaluation identities `eval_certMonRawObj_sumElim`, `eval_certMonObj_sumElim`,
   `eval_certMonObj_hidden`.
2. **Semialgebraic constraints & POPs**: `certMonAffineLayer`, `certMonFixedConstraint`,
   `CertMonBallIdx`, `certMonBallConstraint`, `CertMonConstraintIdx`, `certMonConstraints`,
   `certMonPOP`, and `certMonRawPOP`.
3. **Feasible set equivalence & optimal value (`δ_i`)**: `mem_certMonPOP_feasibleSet_top_iff`,
   `mem_certMonPOP_feasibleSet_even_iff`, `mem_certMonPOP_feasibleSet_iff`,
   `certMonPOP_optVal_eq_sSup`, and `certMonRawPOP_optVal_add_bias`.
4. **Lasserre & Shor relaxations (`\tilde{\delta}_i`) & Certification Criterion**:
   `certMonLasserreBound`, `certMonShorBound`, `optVal_le_certMonLasserreBound`,
   `optVal_le_certMonShorBound`, `isPutinarCert_certMonPOP_one_iff_gram`,
   `isEpsRobust_of_forall_certMon_putinarCert`, and `isEpsRobust_of_certMonShorBound_neg`.
5. **Table 1 dimensions & witness**: `card_certMon_vars` (`p₀ + p`), `card_certMon_shorMatrix`
   (`1 + p₀ + p`), `witnessMonDEQ_certMon_isPutinarCert`, and
   `witnessMonDEQ_isEpsRobust_via_certMon`.

## Source correspondence

- Section 3.1, `\eqref{certmon}` (lines 148–153): `scoreGapVec`, `certMonRawObj`, `certMonObj`,
  `certMonFixedConstraint`, `certMonBallConstraint`, `certMonPOP`, `certMonRawPOP`,
  `mem_certMonPOP_feasibleSet_iff`, `certMonPOP_optVal_eq_sSup`, `certMonRawPOP_optVal_add_bias`.
- Section 3.1, Shor relaxation `\tilde{\delta}_i` & Certification Criterion (lines 153–158):
  `certMonLasserreBound`, `certMonShorBound`, `optVal_le_certMonShorBound`,
  `isPutinarCert_certMonPOP_one_iff_gram`, `isEpsRobust_of_forall_certMon_putinarCert`,
  `isEpsRobust_of_certMonShorBound_neg`.
- Section 3.4, Table 1, Robustness Model column (lines 225–237): `card_certMon_vars`,
  `card_certMon_shorMatrix`.

## Formalization Notes

None.
-/

public section

open Matrix MvPolynomial

namespace Papers.arxiv_2106_01453.MonDEQ

/-! ### Score-gap vector and objective polynomials (`\eqref{certmon}`) -/

section Objectives

/-- Score-gap weight vector `ξ_i = (C_{i,:} - C_{y₀,:})^T ∈ ℝ^p` between competing label `i` and
target label `y₀`. -/
@[expose] def scoreGapVec {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (y₀ i : Fin K) : Fin p → ℝ :=
  fun j ↦ N.C i j - N.C y₀ j

/-- Definitional expansion of `scoreGapVec`. -/
theorem scoreGapVec_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (y₀ i : Fin K) :
    scoreGapVec N y₀ i = fun j ↦ N.C i j - N.C y₀ j := rfl

/-- Coordinatewise evaluation of `scoreGapVec`. -/
@[simp, grind =] theorem scoreGapVec_apply {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (y₀ i : Fin K) (j : Fin p) : scoreGapVec N y₀ i j = N.C i j - N.C y₀ j := rfl

/-- Bias-free linear score-gap objective polynomial `ξ_i^T z` on `Fin p₀ ⊕ Fin p`. -/
@[expose] noncomputable def certMonRawObj {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (y₀ i : Fin K) : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  ∑ j : Fin p, MvPolynomial.C (scoreGapVec N y₀ i j) * MvPolynomial.X (Sum.inr j)

/-- Definitional expansion of `certMonRawObj`. -/
theorem certMonRawObj_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (y₀ i : Fin K) :
    certMonRawObj N y₀ i =
      ∑ j : Fin p, MvPolynomial.C (scoreGapVec N y₀ i j) * MvPolynomial.X (Sum.inr j) := rfl

/-- Evaluation of `certMonRawObj` at `Sum.elim x z` equals `scoreGapVec N y₀ i ⬝ᵥ z`. -/
@[simp, grind =] theorem eval_certMonRawObj_sumElim {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (y₀ i : Fin K) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (certMonRawObj N y₀ i) = scoreGapVec N y₀ i ⬝ᵥ z := by
  simp [certMonRawObj_def, dotProduct]

/-- Exact score-gap objective polynomial `ξ_i^T z + (c_i - c_{y₀})` on `Fin p₀ ⊕ Fin p`. -/
@[expose] noncomputable def certMonObj {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (y₀ i : Fin K) :
    MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  certMonRawObj N y₀ i + MvPolynomial.C (N.c i - N.c y₀)

/-- Definitional expansion of `certMonObj`. -/
theorem certMonObj_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (y₀ i : Fin K) :
    certMonObj N y₀ i = certMonRawObj N y₀ i + MvPolynomial.C (N.c i - N.c y₀) := rfl

/-- Evaluation of `certMonObj` at `Sum.elim x z`. -/
@[simp, grind =] theorem eval_certMonObj_sumElim {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (y₀ i : Fin K) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (certMonObj N y₀ i) =
      scoreGapVec N y₀ i ⬝ᵥ z + (N.c i - N.c y₀) := by
  simp [certMonObj_def]

/-- At `z = N.hidden x`, `certMonObj N y₀ i` evaluates to `N.eval x i - N.eval x y₀`. -/
theorem eval_certMonObj_hidden {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (y₀ i : Fin K) (x : Fin p₀ → ℝ) :
    MvPolynomial.eval (Sum.elim x (N.hidden x)) (certMonObj N y₀ i) =
      N.eval x i - N.eval x y₀ := by
  rw [eval_certMonObj_sumElim]
  simp only [MonDEQ.eval_apply, Matrix.mulVec, dotProduct, scoreGapVec_apply, sub_mul]
  rw [Finset.sum_sub_distrib]; ring

end Objectives

/-! ### Semialgebraic fixed-point constraints, perturbation ball constraints, and POPs -/

section ConstraintsAndPOP

/-- Pre-activation affine polynomial `(W z + U x + u)_j` on `Fin p₀ ⊕ Fin p`. -/
@[expose] noncomputable def certMonAffineLayer {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (j : Fin p) : MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  (∑ k : Fin p, MvPolynomial.C (N.W j k) * MvPolynomial.X (Sum.inr k)) +
    (∑ k : Fin p₀, MvPolynomial.C (N.U j k) * MvPolynomial.X (Sum.inl k)) + MvPolynomial.C (N.u j)

/-- Definitional expansion of `certMonAffineLayer`. -/
theorem certMonAffineLayer_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (j : Fin p) :
    certMonAffineLayer N j =
      (∑ k : Fin p, MvPolynomial.C (N.W j k) * MvPolynomial.X (Sum.inr k)) +
        (∑ k : Fin p₀, MvPolynomial.C (N.U j k) * MvPolynomial.X (Sum.inl k)) +
        MvPolynomial.C (N.u j) := rfl

/-- Evaluation of `certMonAffineLayer` at `Sum.elim x z`. -/
@[simp, grind =] theorem eval_certMonAffineLayer_sumElim {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (j : Fin p) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (certMonAffineLayer N j) =
      (N.W *ᵥ z + N.U *ᵥ x + N.u) j := by
  simp [certMonAffineLayer_def, Matrix.mulVec, dotProduct]

/-- The `4 * p` polynomial inequality constraints `g(x, z) ≥ 0` encoding the semialgebraic ReLU
fixed-point system `z = reluVec (W z + U x + u)` (`\eqref{eq:mainEquivalence}`):
- `(0, j)`: `z_j * (z_j - (W z + U x + u)_j) ≥ 0`
- `(1, j)`: `-(z_j * (z_j - (W z + U x + u)_j)) ≥ 0`
- `(2, j)`: `z_j - (W z + U x + u)_j ≥ 0`
- `(3, j)`: `z_j ≥ 0`. -/
@[expose] noncomputable def certMonFixedConstraint {p₀ p K : ℕ} (N : MonDEQ p₀ p K) :
    Fin 4 × Fin p → MvPolynomial (Fin p₀ ⊕ Fin p) ℝ
  | (0, j) => MvPolynomial.X (Sum.inr j) * (MvPolynomial.X (Sum.inr j) - certMonAffineLayer N j)
  | (1, j) => -(MvPolynomial.X (Sum.inr j) * (MvPolynomial.X (Sum.inr j) - certMonAffineLayer N j))
  | (2, j) => MvPolynomial.X (Sum.inr j) - certMonAffineLayer N j
  | (3, j) => MvPolynomial.X (Sum.inr j)

theorem certMonFixedConstraint_two {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (j : Fin p) :
    certMonFixedConstraint N (2, j) = MvPolynomial.X (Sum.inr j) - certMonAffineLayer N j := rfl

@[simp, grind =] theorem eval_certMonFixedConstraint_zero {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (j : Fin p) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (certMonFixedConstraint N (0, j)) =
      z j * (z j - (N.W *ᵥ z + N.U *ᵥ x + N.u) j) := by simp [certMonFixedConstraint]

@[simp, grind =] theorem eval_certMonFixedConstraint_one {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (j : Fin p) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (certMonFixedConstraint N (1, j)) =
      -(z j * (z j - (N.W *ᵥ z + N.U *ᵥ x + N.u) j)) := by simp [certMonFixedConstraint]

@[simp, grind =] theorem eval_certMonFixedConstraint_two {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (j : Fin p) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (certMonFixedConstraint N (2, j)) =
      z j - (N.W *ᵥ z + N.U *ᵥ x + N.u) j := by simp [certMonFixedConstraint]

@[simp, grind =] theorem eval_certMonFixedConstraint_three {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (j : Fin p) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (certMonFixedConstraint N (3, j)) = z j := by
  simp [certMonFixedConstraint]

/-- Nonnegativity of all `4 * p` fixed-point constraint polynomials at `Sum.elim x z` holds if and
only if `z = N.hidden x`. -/
theorem forall_eval_certMonFixedConstraint_nonneg_iff {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    (∀ c : Fin 4 × Fin p, 0 ≤ MvPolynomial.eval (Sum.elim x z) (certMonFixedConstraint N c)) ↔
      z = N.hidden x := by
  rw [N.hidden_fixedPoint_iff_poly x z]
  have hsub (j : Fin p) :
      z j - (N.W *ᵥ z) j - (N.U *ᵥ x) j - N.u j = z j - (N.W *ᵥ z + N.U *ᵥ x + N.u) j := by
    simp only [Pi.add_apply]; ring
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ⟨r, j⟩ ↦ ?_⟩
  · ext j; have h0 := h (0, j); have h1 := h (1, j)
    rw [eval_certMonFixedConstraint_zero] at h0; rw [eval_certMonFixedConstraint_one] at h1
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, hsub j]; linarith
  · intro j; have h2 := h (2, j); rw [eval_certMonFixedConstraint_two] at h2; linarith
  · intro j; have h3 := h (3, j); rwa [eval_certMonFixedConstraint_three] at h3
  · fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [eval_certMonFixedConstraint_zero]
      have hj := congrFun h1 j; simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, hsub j] at hj
      exact hj.ge
    · rw [eval_certMonFixedConstraint_one]
      have hj := congrFun h1 j; simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, hsub j] at hj
      linarith
    · rw [eval_certMonFixedConstraint_two]; have hj := h2 j; linarith
    · rw [eval_certMonFixedConstraint_three]; exact h3 j

/-- Index type for the polynomial inequalities defining the $L_q$ perturbation ball
`lpBall q x₀ ε`: `Fin p₀` coordinatewise bounds for `q = ⊤` and a single degree-`k` norm
inequality `Fin 1` for `q = (k : ℕ)`. -/
abbrev CertMonBallIdx (p₀ : ℕ) : WithTop ℕ → Type
  | ⊤ => Fin p₀
  | (_ : ℕ) => Fin 1

instance instFintypeCertMonBallIdx (p₀ : ℕ) (q : WithTop ℕ) :
    Fintype (CertMonBallIdx p₀ q) :=
  match q with
  | ⊤ => inferInstanceAs (Fintype (Fin p₀))
  | (_ : ℕ) => inferInstanceAs (Fintype (Fin 1))

/-- Polynomial inequality constraints `g(x, z) ≥ 0` representing `x ∈ lpBall q x₀ ε`:
`ε ^ 2 - (x_k - x₀_k) ^ 2 ≥ 0` for `q = ⊤`, and `ε ^ k - ∑ j, (x_j - x₀_j) ^ k ≥ 0` for
`q = (k : ℕ)`. -/
@[expose] noncomputable def certMonBallConstraint {p₀ p : ℕ} (q : WithTop ℕ)
    (x₀ : Fin p₀ → ℝ) (ε : ℝ) : CertMonBallIdx p₀ q → MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  match q with
  | ⊤ => fun k ↦
      MvPolynomial.C (ε ^ 2) - (MvPolynomial.X (Sum.inl k) - MvPolynomial.C (x₀ k)) ^ 2
  | (k : ℕ) => fun _ ↦
      MvPolynomial.C (ε ^ k) -
        ∑ j : Fin p₀, (MvPolynomial.X (Sum.inl j) - MvPolynomial.C (x₀ j)) ^ k

/-- Evaluation of `certMonBallConstraint` at `q = ⊤`. -/
@[simp, grind =] theorem eval_certMonBallConstraint_top {p₀ p : ℕ}
    (x₀ : Fin p₀ → ℝ) (ε : ℝ) (k : Fin p₀) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (certMonBallConstraint (p := p) ⊤ x₀ ε k) =
      ε ^ 2 - (x k - x₀ k) ^ 2 := by
  dsimp only [certMonBallConstraint]; simp

/-- Evaluation of `certMonBallConstraint` at finite exponent `q = (k : ℕ)`. -/
@[simp, grind =] theorem eval_certMonBallConstraint_coe {p₀ p k : ℕ}
    (x₀ : Fin p₀ → ℝ) (ε : ℝ) (idx : Fin 1) (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x z) (certMonBallConstraint (p := p) (k : ℕ) x₀ ε idx) =
      ε ^ k - ∑ j : Fin p₀, (x j - x₀ j) ^ k := by
  dsimp only [certMonBallConstraint]; simp

/-- Combined constraint index type for `\eqref{certmon}`: `4 * p` ReLU fixed-point constraints
together with the `L_q` ball constraints. -/
abbrev CertMonConstraintIdx (p₀ p : ℕ) (q : WithTop ℕ) : Type :=
  (Fin 4 × Fin p) ⊕ CertMonBallIdx p₀ q

/-- Full constraint polynomial family of `\eqref{certmon}`. -/
@[expose] noncomputable def certMonConstraints {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) :
    CertMonConstraintIdx p₀ p q → MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  Sum.elim (certMonFixedConstraint N) (certMonBallConstraint q x₀ ε)

/-- Definitional expansion of `certMonConstraints`. -/
theorem certMonConstraints_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) :
    certMonConstraints N q x₀ ε =
      Sum.elim (certMonFixedConstraint N) (certMonBallConstraint q x₀ ε) := rfl

@[simp, grind =] theorem certMonConstraints_inl {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (c : Fin 4 × Fin p) :
    certMonConstraints N q x₀ ε (.inl c) = certMonFixedConstraint N c := rfl

@[simp, grind =] theorem certMonConstraints_inr {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (c : CertMonBallIdx p₀ q) :
    certMonConstraints N q x₀ ε (.inr c) = certMonBallConstraint q x₀ ε c := rfl

/-- The Robustness Model polynomial optimization problem `\eqref{certmon}` (`CertMON-i`)
maximizing the exact score gap `F(x)_i - F(x)_{y₀}` over `x ∈ lpBall q x₀ ε` and
`z = reluVec (W z + U x + u)`. -/
@[expose] noncomputable def certMonPOP {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) :
    MonDEQ.PolynomialOpt (Fin p₀ ⊕ Fin p) (CertMonConstraintIdx p₀ p q) where
  obj := certMonObj N y₀ i
  constraints := certMonConstraints N q x₀ ε

/-- Definitional expansion of `certMonPOP`. -/
theorem certMonPOP_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) :
    certMonPOP N q x₀ ε y₀ i =
      { obj := certMonObj N y₀ i, constraints := certMonConstraints N q x₀ ε } := rfl

@[simp, grind =] theorem certMonPOP_obj {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) :
    (certMonPOP N q x₀ ε y₀ i).obj = certMonObj N y₀ i := rfl

@[simp, grind =] theorem certMonPOP_constraints {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) :
    (certMonPOP N q x₀ ε y₀ i).constraints = certMonConstraints N q x₀ ε := rfl

/-- The bias-free version of `\eqref{certmon}` maximizing `ξ_i^T z`. -/
@[expose] noncomputable def certMonRawPOP {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) :
    MonDEQ.PolynomialOpt (Fin p₀ ⊕ Fin p) (CertMonConstraintIdx p₀ p q) where
  obj := certMonRawObj N y₀ i
  constraints := certMonConstraints N q x₀ ε

/-- Definitional expansion of `certMonRawPOP`. -/
theorem certMonRawPOP_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) :
    certMonRawPOP N q x₀ ε y₀ i =
      { obj := certMonRawObj N y₀ i, constraints := certMonConstraints N q x₀ ε } := rfl

@[simp, grind =] theorem certMonRawPOP_obj {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) :
    (certMonRawPOP N q x₀ ε y₀ i).obj = certMonRawObj N y₀ i := rfl

@[simp, grind =] theorem certMonRawPOP_constraints {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) :
    (certMonRawPOP N q x₀ ε y₀ i).constraints = certMonConstraints N q x₀ ε := rfl

end ConstraintsAndPOP

/-! ### Feasible set equivalence and exact optimal value (`δ_i`) -/

section FeasibleAndOptVal

/-- Feasible set characterization for `certMonPOP` under the $L_\infty$ norm (`q = ⊤`, `0 ≤ ε`). -/
theorem mem_certMonPOP_feasibleSet_top_iff {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (y₀ i : Fin K)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    Sum.elim x z ∈ (certMonPOP N ⊤ x₀ ε y₀ i).feasibleSet ↔
      x ∈ MonDEQ.lpBall ⊤ x₀ ε ∧ z = N.hidden x := by
  rw [MonDEQ.PolynomialOpt.mem_feasibleSet_iff, Sum.forall]
  simp only [certMonPOP_constraints, certMonConstraints_def, Sum.elim_inl, Sum.elim_inr]
  rw [forall_eval_certMonFixedConstraint_nonneg_iff, MonDEQ.lpBall_top_iff hε, and_comm]
  refine and_congr (forall_congr' fun k ↦ ?_) Iff.rfl
  rw [eval_certMonBallConstraint_top, sub_nonneg]

/-- Feasible set characterization for `certMonPOP` under an even finite $L_k$ norm (`Even k`,
`1 ≤ k`, `0 ≤ ε`). -/
theorem mem_certMonPOP_feasibleSet_even_iff {p₀ p K k : ℕ} (N : MonDEQ p₀ p K)
    (hk : Even k) (hk1 : 1 ≤ k) {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (y₀ i : Fin K)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    Sum.elim x z ∈ (certMonPOP N (k : ℕ) x₀ ε y₀ i).feasibleSet ↔
      x ∈ MonDEQ.lpBall k x₀ ε ∧ z = N.hidden x := by
  rw [MonDEQ.PolynomialOpt.mem_feasibleSet_iff, Sum.forall]
  simp only [certMonPOP_constraints, certMonConstraints_def, Sum.elim_inl, Sum.elim_inr]
  rw [forall_eval_certMonFixedConstraint_nonneg_iff, MonDEQ.lpBall_even_iff hk hk1 hε,
    and_comm]
  refine and_congr ?_ Iff.rfl
  simp only [eval_certMonBallConstraint_coe, sub_nonneg, Fin.forall_fin_one]

/-- Unified feasible set characterization for `certMonPOP` when `q = ⊤` or `q = (k : ℕ)` is an even
positive integer (`0 ≤ ε`). -/
theorem mem_certMonPOP_feasibleSet_iff {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ))
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (y₀ i : Fin K)
    (x : Fin p₀ → ℝ) (z : Fin p → ℝ) :
    Sum.elim x z ∈ (certMonPOP N q x₀ ε y₀ i).feasibleSet ↔
      x ∈ MonDEQ.lpBall q x₀ ε ∧ z = N.hidden x := by
  rcases hq with rfl | ⟨k, hk, hk1, rfl⟩
  · exact mem_certMonPOP_feasibleSet_top_iff N hε y₀ i x z
  · exact mem_certMonPOP_feasibleSet_even_iff N hk hk1 hε y₀ i x z

private lemma sumElim_comp_inl_inr {α β γ : Type*} (w : α ⊕ β → γ) :
    Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by ext (a | b) <;> rfl

/-- Nonemptiness of the feasible set of `certMonPOP` whenever `0 ≤ ε` and `q = ⊤` or even
`q = (k : ℕ)` (`1 ≤ k`). -/
theorem certMonPOP_feasibleSet_nonempty {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ))
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (y₀ i : Fin K) :
    (certMonPOP N q x₀ ε y₀ i).feasibleSet.Nonempty :=
  ⟨Sum.elim x₀ (N.hidden x₀),
    (mem_certMonPOP_feasibleSet_iff N hq hε y₀ i x₀ (N.hidden x₀)).mpr
      ⟨MonDEQ.mem_lpBall_self q x₀ hε, rfl⟩⟩

/-- **Exact Optimal Value (`δ_i`) of `\eqref{certmon}`**: `(certMonPOP N q x₀ ε y₀ i).optVal`
equals the supremum of `N.eval x i - N.eval x y₀` over `x ∈ lpBall q x₀ ε`. -/
theorem certMonPOP_optVal_eq_sSup {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ))
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (y₀ i : Fin K) :
    (certMonPOP N q x₀ ε y₀ i).optVal =
      sSup ((fun x ↦ N.eval x i - N.eval x y₀) '' MonDEQ.lpBall q x₀ ε) := by
  rw [MonDEQ.PolynomialOpt.optVal_def]
  congr 1; ext r; simp only [Set.mem_image, certMonPOP_obj]
  refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun ⟨x, hx, h⟩ ↦ ?_⟩
  · rw [← sumElim_comp_inl_inr w] at hw h
    obtain ⟨hx, hz⟩ :=
      (mem_certMonPOP_feasibleSet_iff N hq hε y₀ i (w ∘ Sum.inl) (w ∘ Sum.inr)).mp hw
    exact ⟨w ∘ Sum.inl, hx, by rw [← h, hz, eval_certMonObj_hidden]⟩
  · exact ⟨Sum.elim x (N.hidden x),
      (mem_certMonPOP_feasibleSet_iff N hq hε y₀ i x (N.hidden x)).mpr ⟨hx, rfl⟩,
      by rw [eval_certMonObj_hidden, h]⟩

private lemma one_le_of_top_or_even {q : WithTop ℕ}
    (hq : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ)) : 1 ≤ q := by
  rcases hq with rfl | ⟨k, _, hk1, rfl⟩
  · exact le_top
  · exact WithTop.coe_le_coe.mpr hk1

private lemma bddAbove_scoreGap_image {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ))
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (y₀ i : Fin K) :
    BddAbove ((fun x ↦ N.eval x i - N.eval x y₀) '' MonDEQ.lpBall q x₀ ε) := by
  have hq1 := one_le_of_top_or_even hq
  refine ⟨(N.eval x₀ i - N.eval x₀ y₀) + 2 * (ε * N.ubF q), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have htop : MonDEQ.lpNorm ⊤ (N.eval x - N.eval x₀) ≤ ε * N.ubF q :=
    (MonDEQ.lpNorm_top_le_lpNorm hq1 _).trans <|
      (N.eval_lpNorm_sub_le hq1 x x₀).trans <| by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((MonDEQ.mem_lpBall_iff q).mp hx) (N.ubF_nonneg hq1)
  have hcoord (j : Fin K) : |N.eval x j - N.eval x₀ j| ≤ ε * N.ubF q := by
    have hj : ‖(N.eval x - N.eval x₀) j‖ ≤ ‖N.eval x - N.eval x₀‖ :=
      norm_le_pi_norm (N.eval x - N.eval x₀) j
    rw [← MonDEQ.lpNorm_top] at hj
    simpa [Real.norm_eq_abs] using hj.trans htop
  linarith [(le_abs_self _).trans (hcoord i), (neg_le_abs _).trans (hcoord y₀)]

private lemma sSup_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) (b : ℝ) :
    sSup ((fun r ↦ r + b) '' S) = sSup S + b := by
  have hbdd' : BddAbove ((fun r ↦ r + b) '' S) := by
    obtain ⟨u, hu⟩ := hbdd
    exact ⟨u + b, by rintro _ ⟨r, hr, rfl⟩; exact add_le_add_left (hu hr) b⟩
  refine le_antisymm
    (csSup_le (hne.image _) fun _ ⟨r, hr, h⟩ ↦ h ▸ add_le_add_left (le_csSup hbdd hr) b) ?_
  have h1 : sSup S ≤ sSup ((fun r ↦ r + b) '' S) - b :=
    csSup_le hne fun r hr ↦ le_sub_iff_add_le.mpr (le_csSup hbdd' ⟨r, hr, rfl⟩)
  linarith

/-- Exact relation between `certMonPOP` and the bias-free `certMonRawPOP`: adding the readout
bias difference `N.c i - N.c y₀` shifts `optVal` by `N.c i - N.c y₀`. -/
theorem certMonRawPOP_optVal_add_bias {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ))
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (y₀ i : Fin K) :
    (certMonPOP N q x₀ ε y₀ i).optVal =
      (certMonRawPOP N q x₀ ε y₀ i).optVal + (N.c i - N.c y₀) := by
  let S : Set ℝ :=
    (fun w ↦ MvPolynomial.eval w (certMonRawObj N y₀ i)) ''
      (certMonPOP N q x₀ ε y₀ i).feasibleSet
  have hfeas : (certMonPOP N q x₀ ε y₀ i).feasibleSet.Nonempty :=
    certMonPOP_feasibleSet_nonempty N hq hε y₀ i
  have himg_pop :
      (fun w ↦ MvPolynomial.eval w (certMonObj N y₀ i)) ''
        (certMonPOP N q x₀ ε y₀ i).feasibleSet =
      (fun r ↦ r + (N.c i - N.c y₀)) '' S := by
    ext r; simp only [S, Set.mem_image, certMonObj_def, map_add, eval_C]
    exact ⟨fun ⟨w, hw, hr⟩ ↦ ⟨_, ⟨w, hw, rfl⟩, hr⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, hr⟩ ↦ ⟨w, hw, hr⟩⟩
  have hbdd_pop : BddAbove ((fun r ↦ r + (N.c i - N.c y₀)) '' S) := by
    rw [← himg_pop]
    have hset :
        (fun w ↦ MvPolynomial.eval w (certMonObj N y₀ i)) ''
          (certMonPOP N q x₀ ε y₀ i).feasibleSet =
        (fun x ↦ N.eval x i - N.eval x y₀) '' MonDEQ.lpBall q x₀ ε := by
      ext r; simp only [Set.mem_image]
      refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun ⟨x, hx, h⟩ ↦ ?_⟩
      · rw [← sumElim_comp_inl_inr w] at hw h
        obtain ⟨hx, hz⟩ :=
          (mem_certMonPOP_feasibleSet_iff N hq hε y₀ i (w ∘ Sum.inl) (w ∘ Sum.inr)).mp hw
        exact ⟨w ∘ Sum.inl, hx, by rw [← h, hz, eval_certMonObj_hidden]⟩
      · exact ⟨Sum.elim x (N.hidden x),
          (mem_certMonPOP_feasibleSet_iff N hq hε y₀ i x (N.hidden x)).mpr ⟨hx, rfl⟩,
          by rw [eval_certMonObj_hidden, h]⟩
    rw [hset]; exact bddAbove_scoreGap_image N hq y₀ i
  have hbdd_S : BddAbove S := by
    obtain ⟨u, hu⟩ := hbdd_pop
    exact ⟨u - (N.c i - N.c y₀), fun r hr ↦ by linarith [hu ⟨r, hr, rfl⟩]⟩
  rw [MonDEQ.PolynomialOpt.optVal_def, certMonPOP_obj, himg_pop]
  exact sSup_image_add_const (hfeas.image _) hbdd_S (N.c i - N.c y₀)

end FeasibleAndOptVal

/-! ### Order-$d$ Lasserre and order-1 Shor relaxations (`\tilde{\delta}_i`) & Certification -/

section RelaxationAndCertification

/-- Order-`d` Lasserre relaxation upper bound on `\eqref{certmon}`. -/
@[expose] noncomputable def certMonLasserreBound {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) (d : ℕ) : ℝ :=
  (certMonPOP N q x₀ ε y₀ i).lasserreVal d

/-- Definitional expansion of `certMonLasserreBound`. -/
theorem certMonLasserreBound_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) (d : ℕ) :
    certMonLasserreBound N q x₀ ε y₀ i d = (certMonPOP N q x₀ ε y₀ i).lasserreVal d := rfl

/-- Order-1 Lasserre (Shor) relaxation upper bound `\tilde{\delta}_i` on `\eqref{certmon}`
(Section 3.1, line 153). -/
@[expose] noncomputable def certMonShorBound {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) : ℝ :=
  (certMonPOP N q x₀ ε y₀ i).lasserreVal 1

/-- Definitional expansion of `certMonShorBound`. -/
theorem certMonShorBound_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) :
    certMonShorBound N q x₀ ε y₀ i = (certMonPOP N q x₀ ε y₀ i).lasserreVal 1 := rfl

/-- `certMonLasserreBound` at order `1` equals `certMonShorBound`. -/
@[simp, grind =] theorem certMonLasserreBound_one {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ i : Fin K) :
    certMonLasserreBound N q x₀ ε y₀ i 1 = certMonShorBound N q x₀ ε y₀ i := rfl

/-- Weak duality (`δ_i ≤ ρ_d`) for the order-`d` Lasserre relaxation of `\eqref{certmon}`. -/
theorem optVal_le_certMonLasserreBound {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ))
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (y₀ i : Fin K) {d : ℕ}
    (hne : {lam : ℝ | (certMonPOP N q x₀ ε y₀ i).IsPutinarCert d lam}.Nonempty) :
    (certMonPOP N q x₀ ε y₀ i).optVal ≤ certMonLasserreBound N q x₀ ε y₀ i d :=
  MonDEQ.PolynomialOpt.optVal_le_lasserreVal
    (certMonPOP_feasibleSet_nonempty N hq hε y₀ i) hne

/-- Weak duality (`δ_i ≤ \tilde{\delta}_i`, line 153) for Shor's relaxation of `\eqref{certmon}`.
-/
theorem optVal_le_certMonShorBound {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ))
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (y₀ i : Fin K)
    (hne : {lam : ℝ | (certMonPOP N q x₀ ε y₀ i).IsPutinarCert 1 lam}.Nonempty) :
    (certMonPOP N q x₀ ε y₀ i).optVal ≤ certMonShorBound N q x₀ ε y₀ i :=
  optVal_le_certMonLasserreBound N hq hε y₀ i hne

/-- Any order-1 Putinar certificate with bound `lam` upper-bounds `certMonShorBound`. -/
theorem certMonShorBound_le_of_isPutinarCert {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ))
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (y₀ i : Fin K) {lam : ℝ}
    (hcert : (certMonPOP N q x₀ ε y₀ i).IsPutinarCert 1 lam) :
    certMonShorBound N q x₀ ε y₀ i ≤ lam :=
  csInf_le (MonDEQ.PolynomialOpt.bddBelow_setOf_isPutinarCert
    (certMonPOP N q x₀ ε y₀ i) (certMonPOP_feasibleSet_nonempty N hq hε y₀ i) 1) hcert

private lemma totalDegree_neg_le {σ : Type*} (f : MvPolynomial σ ℝ) :
    (-f).totalDegree ≤ f.totalDegree := by
  have hf : -f = MvPolynomial.C (-1) * f := by simp
  rw [hf]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

private lemma totalDegree_sub_le {σ : Type*} (f g : MvPolynomial σ ℝ) :
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ (totalDegree_neg_le g))

private lemma totalDegree_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hf a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_certMonAffineLayer_le_one {p₀ p K : ℕ}
    (N : MonDEQ p₀ p K) (j : Fin p) : (certMonAffineLayer N j).totalDegree ≤ 1 := by
  rw [certMonAffineLayer_def]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine totalDegree_sum_le Finset.univ _ 1 fun k _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by simp [MvPolynomial.totalDegree_X (Sum.inr k)])
  · refine totalDegree_sum_le Finset.univ _ 1 fun k _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by simp [MvPolynomial.totalDegree_X (Sum.inl k)])

private lemma totalDegree_certMonFixedConstraint_le_two {p₀ p K : ℕ}
    (N : MonDEQ p₀ p K) (c : Fin 4 × Fin p) :
    (certMonFixedConstraint N c).totalDegree ≤ 2 := by
  rcases c with ⟨r, j⟩
  have hlin : (MvPolynomial.X (Sum.inr j) - certMonAffineLayer N j).totalDegree ≤ 1 :=
    (totalDegree_sub_le _ _).trans
      (max_le (MvPolynomial.totalDegree_X (Sum.inr j)).le
        (totalDegree_certMonAffineLayer_le_one N j))
  have hquad :
      (MvPolynomial.X (Sum.inr j) *
        (MvPolynomial.X (Sum.inr j) - certMonAffineLayer N j)).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (add_le_add (MvPolynomial.totalDegree_X (Sum.inr j)).le hlin)
  fin_cases r
  · exact hquad
  · exact (totalDegree_neg_le _).trans hquad
  · exact hlin.trans (by decide)
  · exact (MvPolynomial.totalDegree_X (Sum.inr j)).le.trans (by decide)

/-- Every constraint polynomial of `certMonPOP` has `totalDegree ≤ 2` whenever `q = ⊤` or
`q = (k : ℕ)` with `k ≤ 2` (in particular for `q = ⊤` and `q = 2`). -/
theorem totalDegree_certMonConstraints_le_two {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ ∃ k : ℕ, k ≤ 2 ∧ q = (k : ℕ))
    (x₀ : Fin p₀ → ℝ) (ε : ℝ) (c : CertMonConstraintIdx p₀ p q) :
    (certMonConstraints N q x₀ ε c).totalDegree ≤ 2 := by
  cases c with
  | inl c => exact totalDegree_certMonFixedConstraint_le_two N c
  | inr c =>
      rcases hq with rfl | ⟨k, hk2, rfl⟩
      · dsimp only [certMonConstraints, Sum.elim_inr, certMonBallConstraint]
        refine (totalDegree_sub_le _ _).trans
          (max_le ((MvPolynomial.totalDegree_C (ε ^ 2)).le.trans (Nat.zero_le 2)) ?_)
        have hlin : (MvPolynomial.X (Sum.inl c) - MvPolynomial.C (x₀ c) :
            MvPolynomial (Fin p₀ ⊕ Fin p) ℝ).totalDegree ≤ 1 :=
          (totalDegree_sub_le _ _).trans
            (max_le (MvPolynomial.totalDegree_X (Sum.inl c)).le
              ((MvPolynomial.totalDegree_C (x₀ c)).le.trans (Nat.zero_le 1)))
        exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
      · refine (totalDegree_sub_le _ _).trans
          (max_le ((MvPolynomial.totalDegree_C (ε ^ k)).le.trans (Nat.zero_le 2)) ?_)
        refine totalDegree_sum_le Finset.univ _ 2 fun j _ ↦ ?_
        have hlin : (MvPolynomial.X (Sum.inl j) - MvPolynomial.C (x₀ j) :
            MvPolynomial (Fin p₀ ⊕ Fin p) ℝ).totalDegree ≤ 1 :=
          (totalDegree_sub_le _ _).trans
            (max_le (MvPolynomial.totalDegree_X (Sum.inl j)).le
              ((MvPolynomial.totalDegree_C (x₀ j)).le.trans (Nat.zero_le 1)))
        have hpow := MvPolynomial.totalDegree_pow
          (MvPolynomial.X (Sum.inl j) - MvPolynomial.C (x₀ j) :
            MvPolynomial (Fin p₀ ⊕ Fin p) ℝ) k
        nlinarith

/-- **Shor Gram-Matrix SDP Reformulation** for `\eqref{certmon}` when `q = ⊤` or `q = 2` and
`0 ≤ ε`: an order-1 Putinar certificate `(certMonPOP N q x₀ ε y₀ i).IsPutinarCert 1 lam` holds if
and only if `C lam - certMonObj N y₀ i` decomposes as `gramPoly M + ∑ c, C (s c) * g_c` for a PSD
matrix `M` of size `(1 + p₀ + p) × (1 + p₀ + p)` and nonnegative multipliers `s c ≥ 0`. -/
theorem isPutinarCert_certMonPOP_one_iff_gram {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ q = 2)
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (y₀ i : Fin K) (lam : ℝ) :
    (certMonPOP N q x₀ ε y₀ i).IsPutinarCert 1 lam ↔
      ∃ (M : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin p₀ ⊕ Fin p) 1)
          (Optimization.SumOfSquares.BoundedDegreeIndex (Fin p₀ ⊕ Fin p) 1) ℝ)
        (s : CertMonConstraintIdx p₀ p q → ℝ),
        M.PosSemidef ∧ (∀ c, 0 ≤ s c) ∧
          MvPolynomial.C lam - certMonObj N y₀ i =
            Optimization.SumOfSquares.gramPoly M +
              ∑ c, MvPolynomial.C (s c) * certMonConstraints N q x₀ ε c := by
  have hq_even : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ) := by
    rcases hq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨2, even_two, by decide, rfl⟩
  have hq_le2 : q = ⊤ ∨ ∃ k : ℕ, k ≤ 2 ∧ q = (k : ℕ) := by
    rcases hq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨2, le_rfl, rfl⟩
  exact MonDEQ.PolynomialOpt.isPutinarCert_one_iff_gram
    (certMonPOP N q x₀ ε y₀ i) (certMonPOP_feasibleSet_nonempty N hq_even hε y₀ i)
    (totalDegree_certMonConstraints_le_two N hq_le2 x₀ ε) lam

/-- **Certification Criterion (Putinar certificate form, Section 3.1 line 155)**: if `0 ≤ ε` and
every competing label `i ≠ y₀` admits some order-`d` Putinar certificate for `\eqref{certmon}`
with strictly negative upper bound `lam < 0`, then `N` is `ε`-robust at `x₀` with label `y₀`. -/
theorem isEpsRobust_of_forall_certMon_putinarCert {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ))
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {y₀ : Fin K}
    (hcert : ∀ i : Fin K, i ≠ y₀ →
      ∃ (d : ℕ) (lam : ℝ), lam < 0 ∧ (certMonPOP N q x₀ ε y₀ i).IsPutinarCert d lam) :
    MonDEQ.IsEpsRobust N q x₀ ε y₀ := by
  rw [MonDEQ.isEpsRobust_iff_score_gap]
  intro x hx i hi
  obtain ⟨d, lam, hlam_neg, hpi⟩ := hcert i hi
  have hfeas : Sum.elim x (N.hidden x) ∈ (certMonPOP N q x₀ ε y₀ i).feasibleSet :=
    (mem_certMonPOP_feasibleSet_iff N hq hε y₀ i x (N.hidden x)).mpr ⟨hx, rfl⟩
  have hev := MonDEQ.PolynomialOpt.eval_le_of_isPutinarCert hpi hfeas
  rw [certMonPOP_obj, eval_certMonObj_hidden] at hev
  exact lt_of_le_of_lt hev hlam_neg

/-- **Certification Criterion (Shor relaxation form, Section 3.1 line 155)**: if `0 ≤ ε` and for
every competing label `i ≠ y₀` the Shor relaxation of `\eqref{certmon}` is feasible and satisfies
`\tilde{\delta}_i = certMonShorBound N q x₀ ε y₀ i < 0`, then `N` is `ε`-robust at `x₀` with
label `y₀`. -/
theorem isEpsRobust_of_certMonShorBound_neg {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : q = ⊤ ∨ ∃ k : ℕ, Even k ∧ 1 ≤ k ∧ q = (k : ℕ))
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {y₀ : Fin K}
    (hne : ∀ i : Fin K, i ≠ y₀ →
      {lam : ℝ | (certMonPOP N q x₀ ε y₀ i).IsPutinarCert 1 lam}.Nonempty)
    (hneg : ∀ i : Fin K, i ≠ y₀ → certMonShorBound N q x₀ ε y₀ i < 0) :
    MonDEQ.IsEpsRobust N q x₀ ε y₀ := by
  refine isEpsRobust_of_forall_certMon_putinarCert N hq hε fun i hi ↦ ?_
  have hlt : sInf {lam : ℝ | (certMonPOP N q x₀ ε y₀ i).IsPutinarCert 1 lam} < 0 := hneg i hi
  obtain ⟨lam, hcert, hlam_neg⟩ := (csInf_lt_iff
    (MonDEQ.PolynomialOpt.bddBelow_setOf_isPutinarCert
      (certMonPOP N q x₀ ε y₀ i) (certMonPOP_feasibleSet_nonempty N hq hε y₀ i) 1)
    (hne i hi)).mp hlt
  exact ⟨1, lam, hlam_neg, hcert⟩

end RelaxationAndCertification

/-! ### Table 1 dimensions and non-degenerate Shor certificate witness -/

section Table1AndWitness

/-- **Table 1 (Row 1, Robustness Model column, line 233)**: the number of scalar decision
variables `(x, z) ∈ ℝ^{p₀} × ℝ^p` in `\eqref{certmon}` equals `p₀ + p`. -/
theorem card_certMon_vars (p₀ p : ℕ) : Fintype.card (Fin p₀ ⊕ Fin p) = p₀ + p := by simp

/-- **Table 1 (Row 2, Robustness Model column, line 234)**: the maximum size of the positive
semidefinite Gram matrix in Shor's relaxation of `\eqref{certmon}` equals `1 + p₀ + p`. -/
theorem card_certMon_shorMatrix (p₀ p : ℕ) :
    Fintype.card (Optimization.SumOfSquares.BoundedDegreeIndex (Fin p₀ ⊕ Fin p) 1) =
      1 + p₀ + p := by
  rw [MonDEQ.card_boundedDegreeIndex_one_eq, card_certMon_vars, add_assoc]

/-- Explicit order-1 (Shor) Putinar certificate witnessing
`(certMonPOP witnessMonDEQ ⊤ ![1, 0] (1 / 4) 0 1).IsPutinarCert 1 (-5)` via
`C (-5) - certMonObj = ((X (.inl 0) - 1) + C (1 / 2))^2 + C (11 / 16) +
1 * g_{lin, 0} + 1 * g_{ball, 0}`. -/
theorem witnessMonDEQ_certMon_isPutinarCert :
    (certMonPOP MonDEQ.witnessMonDEQ ⊤ ![1, 0] (1 / 4) 0 1).IsPutinarCert 1 (-5) := by
  classical
  let P := certMonPOP MonDEQ.witnessMonDEQ ⊤ ![1, 0] (1 / 4) 0 1
  have hdeg : ∀ c : CertMonConstraintIdx 2 2 ⊤, MonDEQ.ceilHalfDeg (P.constraints c) ≤ 1 :=
    fun c ↦ MonDEQ.ceilHalfDeg_le_iff.mpr
      (totalDegree_certMonConstraints_le_two MonDEQ.witnessMonDEQ (Or.inl rfl)
        ![1, 0] (1 / 4) c)
  let linPoly : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
    (MvPolynomial.X (Sum.inl 0) - 1) + MvPolynomial.C (1 / 2)
  have hlin_deg : linPoly.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le ((totalDegree_sub_le _ _).trans
      (max_le (MvPolynomial.totalDegree_X (Sum.inl 0)).le (by simp))) (by simp))
  let σ₀ : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := linPoly ^ 2 + MvPolynomial.C (11 / 16)
  have hσ₀ : Optimization.SumOfSquares.IsBoundedDegreeSOS 1 σ₀ :=
    (Optimization.SumOfSquares.isBoundedDegreeSOS_sq hlin_deg).add
      (Optimization.SumOfSquares.isBoundedDegreeSOS_C 1 (by norm_num))
  let cLin : CertMonConstraintIdx 2 2 ⊤ := Sum.inl (2, 0)
  let cBall : CertMonConstraintIdx 2 2 ⊤ := Sum.inr (0 : Fin 2)
  let s : CertMonConstraintIdx 2 2 ⊤ → ℝ := fun c ↦ if c = cLin ∨ c = cBall then 1 else 0
  have hs_nonneg : ∀ c, 0 ≤ s c := fun c ↦ by dsimp [s]; split_ifs <;> norm_num
  refine MonDEQ.PolynomialOpt.isPutinarCert_iff.mpr
    ⟨hdeg, σ₀, fun c ↦ MvPolynomial.C (s c), hσ₀,
      fun c ↦ (Optimization.SumOfSquares.isBoundedDegreeSOS_C 0 (hs_nonneg c)).mono
        (Nat.zero_le _), ?_⟩
  have hc_ne : cLin ≠ cBall := by decide
  have hsum : (∑ c : CertMonConstraintIdx 2 2 ⊤, MvPolynomial.C (s c) * P.constraints c) =
      P.constraints cLin + P.constraints cBall := by
    rw [← Finset.sum_subset (s₁ := {cLin, cBall}) (Finset.subset_univ _) fun c _ hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc; simp [s, hc]]
    rw [Finset.sum_pair hc_ne]; simp [s]
  have hobj : P.obj =
      -(MvPolynomial.X (Sum.inr 0)) + MvPolynomial.X (Sum.inr 1) + MvPolynomial.C (-4) := by
    simp only [P, certMonPOP_obj, certMonObj_def, certMonRawObj_def, Fin.sum_univ_two,
      scoreGapVec_apply, MonDEQ.witnessMonDEQ_C, MonDEQ.witnessMonDEQ_c,
      Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; norm_num
  have hconLin : P.constraints cLin =
      MvPolynomial.X (Sum.inr 0) -
        (MvPolynomial.X (Sum.inr 1) + MvPolynomial.X (Sum.inl 0) + 1) := by
    simp only [P, cLin, certMonPOP_constraints, certMonConstraints_def, Sum.elim_inl,
      certMonFixedConstraint_two, certMonAffineLayer_def, Fin.sum_univ_two,
      MonDEQ.witnessMonDEQ_W, MonDEQ.witnessMonDEQ_U, MonDEQ.witnessMonDEQ_u,
      Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Fin.isValue]; norm_num
  have hconBall : P.constraints cBall =
      MvPolynomial.C ((1 / 4 : ℝ) ^ 2) - (MvPolynomial.X (Sum.inl 0) - 1) ^ 2 := by
    dsimp only [P, cBall, certMonPOP, certMonConstraints, certMonBallConstraint]
    rw [Sum.elim_inr]; simp
  rw [hsum, hobj, hconLin, hconBall]; dsimp [σ₀, linPoly]
  have hhalf2 : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) * 2 = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num
  have hlin_sq : (((MvPolynomial.X (Sum.inl 0) - 1) +
      MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ)) ^ 2 =
      (MvPolynomial.X (Sum.inl 0) - 1) ^ 2 + (MvPolynomial.X (Sum.inl 0) - 1) +
        MvPolynomial.C (1 / 2 : ℝ) ^ 2 := by
    calc (((MvPolynomial.X (Sum.inl 0) - 1) +
            MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ)) ^ 2
        = (MvPolynomial.X (Sum.inl 0) - 1) ^ 2 +
            (MvPolynomial.X (Sum.inl 0) - 1) * (MvPolynomial.C (1 / 2 : ℝ) * 2) +
            MvPolynomial.C (1 / 2 : ℝ) ^ 2 := by ring
      _ = (MvPolynomial.X (Sum.inl 0) - 1) ^ 2 + (MvPolynomial.X (Sum.inl 0) - 1) +
            MvPolynomial.C (1 / 2 : ℝ) ^ 2 := by rw [hhalf2, mul_one]
  have hconst : (MvPolynomial.C (-5) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) - MvPolynomial.C (-4) =
      MvPolynomial.C (11 / 16) + MvPolynomial.C ((1 / 4 : ℝ) ^ 2) +
        MvPolynomial.C (1 / 2) ^ 2 - 2 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_pow, ← map_sub, ← map_add, ← map_add, ← map_sub]
    norm_num
  calc (MvPolynomial.C (-5) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) -
        (-(MvPolynomial.X (Sum.inr 0)) + MvPolynomial.X (Sum.inr 1) + MvPolynomial.C (-4))
      = (MvPolynomial.C (-5) - MvPolynomial.C (-4)) +
          MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inr 1) := by ring
    _ = ((MvPolynomial.X (Sum.inl 0) - 1) + MvPolynomial.C (1 / 2)) ^ 2 +
          MvPolynomial.C (11 / 16) +
          ((MvPolynomial.X (Sum.inr 0) -
            (MvPolynomial.X (Sum.inr 1) + MvPolynomial.X (Sum.inl 0) + 1)) +
           (MvPolynomial.C ((1 / 4 : ℝ) ^ 2) -
            (MvPolynomial.X (Sum.inl 0) - 1) ^ 2)) := by
        rw [hlin_sq, hconst]; ring

/-- The Shor relaxation upper bound `\tilde{\delta}_1` on `witnessMonDEQ` at `![1, 0]` with
$L_\infty$ radius `1 / 4` is at most `-5`. -/
theorem witnessMonDEQ_certMonShorBound_le :
    certMonShorBound MonDEQ.witnessMonDEQ ⊤ ![1, 0] (1 / 4) 0 1 ≤ -5 :=
  certMonShorBound_le_of_isPutinarCert MonDEQ.witnessMonDEQ (Or.inl rfl)
    (by norm_num) 0 1 witnessMonDEQ_certMon_isPutinarCert

/-- End-to-end Shor robustness certification (`isEpsRobust_of_certMonShorBound_neg`) for
`witnessMonDEQ` at `![1, 0]` with $L_\infty$ radius `1 / 4`. -/
theorem witnessMonDEQ_isEpsRobust_via_certMon :
    MonDEQ.IsEpsRobust MonDEQ.witnessMonDEQ ⊤ ![1, 0] (1 / 4) 0 := by
  refine isEpsRobust_of_certMonShorBound_neg MonDEQ.witnessMonDEQ (Or.inl rfl)
    (by norm_num) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · fin_cases i
    · exact (hi rfl).elim
    · exact ⟨-5, witnessMonDEQ_certMon_isPutinarCert⟩
  · fin_cases i
    · exact (hi rfl).elim
    · exact lt_of_le_of_lt witnessMonDEQ_certMonShorBound_le (by norm_num)

end Table1AndWitness

end Papers.arxiv_2106_01453.MonDEQ
