module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly A. Krasikov, Andrey V. Nesterov,
   "Computational aspects of finding a solution asymptotics for a singularly perturbed system of
   differential equations", arXiv:2110.05082, https://arxiv.org/abs/2110.05082. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05082.TwoEqReaction

/-!
# Two-Equation Dispersion Matrix, Spectrum, Rank, and Section 3 Errata

Formalizes the remainder of Section 3 (lines 160–204) and the $n = 2$ specialization of Section 2
(lines 128–130, `[b2]`) of Krasikov and Nesterov (`arXiv:2110.05082v1`), bridged
directly to the general `DispersionMatrix.dispersionMatrix`:

1. **Exact $n = 2$ dispersion matrix vs. printed prefactor ((9),
   (6)–(7), (8)–(9))**: proves that for every
   hyperplane pseudo-inverse $G$ of `twoEqReactionMatrix a b k` (when $a + b k \neq 0$),
   `dispersionMatrix (twoEqTransportMatrix V₁ V₂) G (twoEqRightNullvec a b)`
   `(twoEqLeftNullvec a b k)` equals `twoEqDispersionMatrix a b k V₁ V₂` with scale factor
   `twoEqScaleFactor a b k = a * b * k / (a + b * k)^3`, compares it to the printed prefactor
   $P = a b (a + b k)^{-2}$ (`twoEqScaleFactor_eq_printed_iff`), and proves the explicit
   $a = b = k = 1$ discrepancy witness (`errata_twoEq_scaleFactor_discrepancy`).
2. **Rank-one negative-semidefinite outer products and general-$K$ spectrum**: closed-form
   characteristic polynomial $X^{K - 1} (X + c \sum_{i = 1}^K \Delta_i^2)$, positive
   semidefiniteness of `-rankOneNegMatrix c Δ` for $c \ge 0$, rank $1$, zero-eigenvalue
   multiplicity $K - 1$, and simple negative eigenvalue $-c \sum_i \Delta_i^2 < 0$ for $c > 0$
   and $V_1 \neq V_2$.
3. **Explicit specializations for $K = 2, 3, 4, 5$ and $K = 2$ equal-velocity erratum**: spectral
   and rank theorems for both `twoEqDispersionMatrix` and `printedTwoEqDispersionMatrix`, plus the
   $V_1 = V_2$ witness `errata_twoEq_fin_two_equalVelocities`.

## Main declarations

* `Papers.arxiv_2110_05082.twoEqTransportMatrix`,
  `Papers.arxiv_2110_05082.twoEqScaleFactor`,
  `Papers.arxiv_2110_05082.printedTwoEqScaleFactor`,
  `Papers.arxiv_2110_05082.dispersionMatrix_twoEq_eq`,
  `Papers.arxiv_2110_05082.twoEq_dispersion_entry_eq`,
  `Papers.arxiv_2110_05082.twoEqScaleFactor_eq_printed_iff`,
  `Papers.arxiv_2110_05082.errata_twoEq_scaleFactor_discrepancy`.
* `Papers.arxiv_2110_05082.rankOneNegMatrix`,
  `Papers.arxiv_2110_05082.posSemidef_neg_rankOneNegMatrix`,
  `Papers.arxiv_2110_05082.charpoly_rankOneNegMatrix`,
  `Papers.arxiv_2110_05082.twoEqDispersionMatrix`,
  `Papers.arxiv_2110_05082.printedTwoEqDispersionMatrix`,
  `Papers.arxiv_2110_05082.posSemidef_neg_twoEqDispersionMatrix`,
  `Papers.arxiv_2110_05082.twoEqDispersionMatrix_spectrum_and_rank`,
  `Papers.arxiv_2110_05082.twoEqDispersionMatrix_fin_two_spectrum_and_rank`,
  `Papers.arxiv_2110_05082.errata_twoEq_fin_two_equalVelocities`,
  `Papers.arxiv_2110_05082.twoEqDispersionMatrix_fin_three_spectrum_and_rank`,
  `Papers.arxiv_2110_05082.twoEqDispersionMatrix_fin_four_spectrum_and_rank`,
  `Papers.arxiv_2110_05082.twoEqDispersionMatrix_fin_five_spectrum_and_rank`.

## Source correspondence

Anchored to `210111_CMMF_LLNCS_eng_preprint.tex`
(`arXiv:2110.05082v1`):
* Section 1, (4) (line 106), (6)–(7) (lines 116–122):
  `Papers.arxiv_2110_05082.dispersionMatrix_twoEq_eq`,
  `Papers.arxiv_2110_05082.twoEq_dispersion_entry_eq`,
  `Papers.arxiv_2110_05082.posSemidef_neg_twoEqDispersionMatrix`.
* Section 2 (lines 128–130) and Theorem 1 (lines 138–146) for $n = 2$, $K = 2, 3, 4, 5$:
  `Papers.arxiv_2110_05082.twoEqDispersionMatrix_spectrum_and_rank`,
  `Papers.arxiv_2110_05082.printedTwoEqDispersionMatrix_spectrum_and_rank`.
* Section 3, (8)–(9) and lines 162–204:
  `Papers.arxiv_2110_05082.twoEqTransportMatrix`,
  `Papers.arxiv_2110_05082.twoEqScaleFactor`,
  `Papers.arxiv_2110_05082.printedTwoEqScaleFactor`,
  `Papers.arxiv_2110_05082.twoEqDispersionMatrix_fin_two_spectrum_and_rank`,
  `Papers.arxiv_2110_05082.twoEqDispersionMatrix_fin_three_spectrum_and_rank`,
  `Papers.arxiv_2110_05082.twoEqDispersionMatrix_fin_four_spectrum_and_rank`,
  `Papers.arxiv_2110_05082.twoEqDispersionMatrix_fin_five_spectrum_and_rank`.

## Formalization Notes

Two statement discrepancies in Section 3 of `arXiv:2110.05082v1` are formalized together with
counterexamples on genuine carriers and sharp repaired theorems:
1. **Prefactor $P$ on lines 176–179**: Under the normalization $(h_1, h_1^*) = 1$ (line 121),
   evaluating (6)–(7) for (8) yields
   $M_{ij} = -\frac{a b k}{(a + b k)^3} \Delta_i \Delta_j$ (`twoEq_dispersion_entry_eq`),
   whereas line 176 prints $P = a b (a + b k)^{-2}$ (`twoEqScaleFactor_eq_printed_iff`,
   `errata_twoEq_scaleFactor_discrepancy`).
2. **Omitted $V_1 \neq V_2$ hypothesis for $K = 2$ on lines 160–192**: Line 197 states
   $V_1 \neq V_2$ for $K = 3$, whereas lines 160–192 omit $(d_{x1}, d_{y1}) \neq (d_{x2}, d_{y2})$
   while claiming $\Lambda_2 < 0$ (`errata_twoEq_fin_two_equalVelocities`).
-/

public section

namespace Papers.arxiv_2110_05082

open Matrix Polynomial

/-! ### 1. Exact $n = 2$ dispersion entries vs. printed prefactor -/

section TwoEqDispersionEntries

/-- Diagonal $2 \times 2$ transport velocity matrix $\mathrm{diag}(V_1(i), V_2(i))$ in spatial
direction $i$. -/
@[expose, nolint defsWithUnderscore]
def twoEqTransportMatrix {κ : Type*} (V₁ V₂ : κ → ℝ) (i : κ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![V₁ i, V₂ i]

theorem twoEqTransportMatrix_def {κ : Type*} (V₁ V₂ : κ → ℝ) (i : κ) :
    twoEqTransportMatrix V₁ V₂ i = Matrix.diagonal ![V₁ i, V₂ i] := rfl

@[simp, grind =]
theorem twoEqTransportMatrix_zero_zero {κ : Type*} (V₁ V₂ : κ → ℝ) (i : κ) :
    twoEqTransportMatrix V₁ V₂ i 0 0 = V₁ i := rfl

@[simp, grind =]
theorem twoEqTransportMatrix_zero_one {κ : Type*} (V₁ V₂ : κ → ℝ) (i : κ) :
    twoEqTransportMatrix V₁ V₂ i 0 1 = 0 := rfl

@[simp, grind =]
theorem twoEqTransportMatrix_one_zero {κ : Type*} (V₁ V₂ : κ → ℝ) (i : κ) :
    twoEqTransportMatrix V₁ V₂ i 1 0 = 0 := rfl

@[simp, grind =]
theorem twoEqTransportMatrix_one_one {κ : Type*} (V₁ V₂ : κ → ℝ) (i : κ) :
    twoEqTransportMatrix V₁ V₂ i 1 1 = V₂ i := rfl

/-- Exact dispersion prefactor $\frac{a b k}{(a + b k)^3}$ arising from the asymptotic dispersion
formula applied to `twoEqReactionMatrix a b k` and `twoEqTransportMatrix V₁ V₂`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoEqScaleFactor (a b k : ℝ) : ℝ :=
  a * b * k / (a + b * k) ^ 3

theorem twoEqScaleFactor_def (a b k : ℝ) :
    twoEqScaleFactor a b k = a * b * k / (a + b * k) ^ 3 := rfl

/-- Strict positivity of `twoEqScaleFactor a b k` for $a, b, k > 0$. -/
theorem twoEqScaleFactor_pos {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    0 < twoEqScaleFactor a b k := by
  rw [twoEqScaleFactor_def]
  have habk : 0 < a + b * k := add_pos ha (mul_pos hb hk)
  positivity

/-- Printed prefactor $P = a b (a + b k)^{-2}$ from Section 3 of `arXiv:2110.05082v1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def printedTwoEqScaleFactor (a b k : ℝ) : ℝ :=
  a * b * (a + b * k) ^ (-2 : ℤ)

theorem printedTwoEqScaleFactor_def (a b k : ℝ) :
    printedTwoEqScaleFactor a b k = a * b * (a + b * k) ^ (-2 : ℤ) := rfl

/-- Rational-expression form $a b / (a + b k)^2$ of `printedTwoEqScaleFactor a b k`. -/
theorem printedTwoEqScaleFactor_eq_div (a b k : ℝ) :
    printedTwoEqScaleFactor a b k = a * b / (a + b * k) ^ 2 := by
  rw [printedTwoEqScaleFactor_def, _root_.zpow_neg, zpow_ofNat, div_eq_mul_inv]

/-- Strict positivity of `printedTwoEqScaleFactor a b k` for $a, b, k > 0$. -/
theorem printedTwoEqScaleFactor_pos {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    0 < printedTwoEqScaleFactor a b k := by
  rw [printedTwoEqScaleFactor_eq_div]
  have habk : 0 < a + b * k := add_pos ha (mul_pos hb hk)
  positivity

private lemma twoEq_single_dispersion_bilinear {κ : Type*} {a b k : ℝ} (habk : a + b * k ≠ 0)
    {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : IsHyperplaneInverse (twoEqReactionMatrix a b k) (twoEqLeftNullvec a b k) G)
    (V₁ V₂ : κ → ℝ) (i j : κ) :
    let Ψ := shiftedTransportMatrix (twoEqTransportMatrix V₁ V₂)
      (twoEqRightNullvec a b) (twoEqLeftNullvec a b k)
    ((Ψ i * G * Ψ j) *ᵥ twoEqRightNullvec a b) ⬝ᵥ twoEqLeftNullvec a b k =
      -twoEqScaleFactor a b k * (V₁ i - V₂ i) * (V₁ j - V₂ j) := by
  intro Ψ
  let v := driftVelocity (twoEqTransportMatrix V₁ V₂)
    (twoEqRightNullvec a b) (twoEqLeftNullvec a b k)
  have hv : ∀ l : κ, v l = (b * k * V₁ l + a * V₂ l) / (a + b * k) := fun l ↦ by
    simp only [v, driftVelocity_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      twoEqTransportMatrix_zero_zero, twoEqTransportMatrix_zero_one, twoEqTransportMatrix_one_zero,
      twoEqTransportMatrix_one_one, twoEqRightNullvec_zero, twoEqRightNullvec_one,
      twoEqLeftNullvec_zero, twoEqLeftNullvec_one]
    field_simp
    ring
  set w := Ψ j *ᵥ twoEqRightNullvec a b
  have hw_orth : w ⬝ᵥ twoEqLeftNullvec a b k = 0 :=
    shiftedTransportMatrix_mulVec_dotProduct (twoEqTransportMatrix V₁ V₂)
      (twoEqRightNullvec_dotProduct_twoEqLeftNullvec habk) j
  have hAGw : twoEqReactionMatrix a b k *ᵥ (G *ᵥ w) = w := hG.mulVec_eq hw_orth
  have hΨT : (Ψ i)ᵀ *ᵥ twoEqLeftNullvec a b k =
      (k * (V₁ i - V₂ i) / (a + b * k) ^ 2) •
        ((twoEqReactionMatrix a b k)ᵀ *ᵥ ![-1, 0]) := by
    ext r
    revert r
    rw [Fin.forall_fin_two]
    constructor
    · simp only [Ψ, shiftedTransportMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne one_ne_zero, twoEqTransportMatrix_zero_zero,
        twoEqTransportMatrix_one_zero, twoEqLeftNullvec_zero, twoEqLeftNullvec_one,
        Pi.smul_apply, smul_eq_mul, twoEqReactionMatrix_zero_zero, twoEqReactionMatrix_one_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, show driftVelocity (twoEqTransportMatrix V₁ V₂)
          (twoEqRightNullvec a b) (twoEqLeftNullvec a b k) i = v i from rfl, hv]
      field_simp
      ring
    · simp only [Ψ, shiftedTransportMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne zero_ne_one, twoEqTransportMatrix_zero_one,
        twoEqTransportMatrix_one_one, twoEqLeftNullvec_zero, twoEqLeftNullvec_one,
        Pi.smul_apply, smul_eq_mul, twoEqReactionMatrix_zero_one, twoEqReactionMatrix_one_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, show driftVelocity (twoEqTransportMatrix V₁ V₂)
          (twoEqRightNullvec a b) (twoEqLeftNullvec a b k) i = v i from rfl, hv]
      field_simp
      ring
  have hw_dot : w ⬝ᵥ ![-1, 0] = -(a * b * (V₁ j - V₂ j) / (a + b * k)) := by
    simp only [w, Ψ, shiftedTransportMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
      Matrix.one_apply_ne one_ne_zero, twoEqTransportMatrix_zero_zero,
      twoEqTransportMatrix_zero_one, twoEqTransportMatrix_one_zero, twoEqTransportMatrix_one_one,
      twoEqRightNullvec_zero, twoEqRightNullvec_one, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, show driftVelocity (twoEqTransportMatrix V₁ V₂)
        (twoEqRightNullvec a b) (twoEqLeftNullvec a b k) j = v j from rfl, hv]
    field_simp
    ring
  have hadj : ∀ x : Fin 2 → ℝ, x ⬝ᵥ ((twoEqReactionMatrix a b k)ᵀ *ᵥ ![-1, 0]) =
      (twoEqReactionMatrix a b k *ᵥ x) ⬝ᵥ ![-1, 0] := fun x ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  calc ((Ψ i * G * Ψ j) *ᵥ twoEqRightNullvec a b) ⬝ᵥ twoEqLeftNullvec a b k
      = (Ψ i *ᵥ (G *ᵥ w)) ⬝ᵥ twoEqLeftNullvec a b k := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (G *ᵥ w) ⬝ᵥ ((Ψ i)ᵀ *ᵥ twoEqLeftNullvec a b k) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = (k * (V₁ i - V₂ i) / (a + b * k) ^ 2) *
          ((twoEqReactionMatrix a b k *ᵥ (G *ᵥ w)) ⬝ᵥ ![-1, 0]) := by
          rw [hΨT, dotProduct_smul, smul_eq_mul, hadj]
    _ = (k * (V₁ i - V₂ i) / (a + b * k) ^ 2) * (w ⬝ᵥ ![-1, 0]) := by rw [hAGw]
    _ = -twoEqScaleFactor a b k * (V₁ i - V₂ i) * (V₁ j - V₂ j) := by
          rw [hw_dot, twoEqScaleFactor_def]
          field_simp

/-- **Exact two-equation dispersion entry formula.** Whenever $a + b k \neq 0$ and $G$ satisfies
`IsHyperplaneInverse (twoEqReactionMatrix a b k) (twoEqLeftNullvec a b k) G`, the `(i, j)`
entry of `dispersionMatrix` evaluates to
$-\frac{a b k}{(a + b k)^3} (V_1(i) - V_2(i)) (V_1(j) - V_2(j))$, independent of $G$. -/
theorem twoEq_dispersion_entry_eq {κ : Type*} {a b k : ℝ} (habk : a + b * k ≠ 0)
    {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : IsHyperplaneInverse (twoEqReactionMatrix a b k) (twoEqLeftNullvec a b k) G)
    (V₁ V₂ : κ → ℝ) (i j : κ) :
    dispersionMatrix (twoEqTransportMatrix V₁ V₂) G
      (twoEqRightNullvec a b) (twoEqLeftNullvec a b k) i j =
      -twoEqScaleFactor a b k * (V₁ i - V₂ i) * (V₁ j - V₂ j) := by
  rw [dispersionMatrix_apply, Matrix.add_mulVec, add_dotProduct]
  rw [twoEq_single_dispersion_bilinear habk hG V₁ V₂ i j,
    twoEq_single_dispersion_bilinear habk hG V₁ V₂ j i]
  ring

/-- Specialization of `twoEq_dispersion_entry_eq` to `twoEqGroupInverse a b k` for $a, b, k > 0$. -/
theorem twoEq_dispersion_entry_eq_of_groupInverse {κ : Type*} {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (V₁ V₂ : κ → ℝ) (i j : κ) :
    dispersionMatrix (twoEqTransportMatrix V₁ V₂) (twoEqGroupInverse a b k)
      (twoEqRightNullvec a b) (twoEqLeftNullvec a b k) i j =
      -twoEqScaleFactor a b k * (V₁ i - V₂ i) * (V₁ j - V₂ j) := by
  have habk : a + b * k ≠ 0 := (add_pos ha (mul_pos hb hk)).ne'
  exact twoEq_dispersion_entry_eq habk (isHyperplaneInverse_twoEqGroupInverse habk) V₁ V₂ i j

/-- Specialization of `twoEq_dispersion_entry_eq` to `twoEqMoorePenrose a b k` for $a, b, k > 0$. -/
theorem twoEq_dispersion_entry_eq_of_moorePenrose {κ : Type*} {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (V₁ V₂ : κ → ℝ) (i j : κ) :
    dispersionMatrix (twoEqTransportMatrix V₁ V₂) (twoEqMoorePenrose a b k)
      (twoEqRightNullvec a b) (twoEqLeftNullvec a b k) i j =
      -twoEqScaleFactor a b k * (V₁ i - V₂ i) * (V₁ j - V₂ j) := by
  have habk : a + b * k ≠ 0 := (add_pos ha (mul_pos hb hk)).ne'
  exact twoEq_dispersion_entry_eq habk (isHyperplaneInverse_twoEqMoorePenrose habk) V₁ V₂ i j

/-- For $a, b, k > 0$, the exact prefactor $\frac{a b k}{(a + b k)^3}$ equals the printed prefactor
$a b (a + b k)^{-2}$ if and only if $a + b k = k$. -/
theorem twoEqScaleFactor_eq_printed_iff {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    twoEqScaleFactor a b k = printedTwoEqScaleFactor a b k ↔ a + b * k = k := by
  have hab : a * b ≠ 0 := mul_ne_zero ha.ne' hb.ne'
  have habk : a + b * k ≠ 0 := (add_pos ha (mul_pos hb hk)).ne'
  rw [twoEqScaleFactor_def, printedTwoEqScaleFactor_eq_div, div_eq_div_iff (pow_ne_zero 3 habk)
    (pow_ne_zero 2 habk)]
  constructor
  · intro h
    have h' : (a * b * (a + b * k) ^ 2) * k = (a * b * (a + b * k) ^ 2) * (a + b * k) := by
      linear_combination h
    exact (mul_left_cancel₀ (mul_ne_zero hab (pow_ne_zero 2 habk)) h').symm
  · intro h
    linear_combination -(a * b * (a + b * k) ^ 2) * h

end TwoEqDispersionEntries

/-! ### 2. Rank-one negative-semidefinite outer products and $K = 2, 3, 4, 5$ spectra -/

section RankOneNeg

/-- Negative scalar multiple $-c \, (\Delta \otimes \Delta)$ of a symmetric rank-one outer
product. -/
@[expose, nolint defsWithUnderscore]
def rankOneNegMatrix {κ : Type*} (c : ℝ) (Δ : κ → ℝ) : Matrix κ κ ℝ :=
  -(c • Matrix.vecMulVec Δ Δ)

theorem rankOneNegMatrix_def {κ : Type*} (c : ℝ) (Δ : κ → ℝ) :
    rankOneNegMatrix c Δ = -(c • Matrix.vecMulVec Δ Δ) := rfl

@[simp, grind =]
theorem rankOneNegMatrix_apply {κ : Type*} (c : ℝ) (Δ : κ → ℝ) (i j : κ) :
    rankOneNegMatrix c Δ i j = -c * Δ i * Δ j := by
  simp only [rankOneNegMatrix_def, Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  ring

/-- Representation of `rankOneNegMatrix c Δ` as the single outer product
`Matrix.vecMulVec ((-c) • Δ) Δ`. -/
theorem rankOneNegMatrix_eq_vecMulVec {κ : Type*} (c : ℝ) (Δ : κ → ℝ) :
    rankOneNegMatrix c Δ = Matrix.vecMulVec ((-c) • Δ) Δ := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_assoc]

@[simp, grind =]
theorem transpose_rankOneNegMatrix {κ : Type*} (c : ℝ) (Δ : κ → ℝ) :
    (rankOneNegMatrix c Δ)ᵀ = rankOneNegMatrix c Δ := by
  ext i j
  simp only [Matrix.transpose_apply, rankOneNegMatrix_apply]
  ring

@[simp, grind =]
theorem rankOneNegMatrix_zero_right {κ : Type*} (c : ℝ) :
    rankOneNegMatrix c (0 : κ → ℝ) = 0 := by
  ext i j
  simp

/-- Parabolicity (negative semidefiniteness) of `rankOneNegMatrix c Δ` for `0 ≤ c`:
`-rankOneNegMatrix c Δ` is positive semidefinite. -/
theorem posSemidef_neg_rankOneNegMatrix {κ : Type*} [Finite κ] {c : ℝ} (hc : 0 ≤ c)
    (Δ : κ → ℝ) :
    (-rankOneNegMatrix c Δ).PosSemidef := by
  let _ := Fintype.ofFinite κ
  rw [rankOneNegMatrix_def, neg_neg]
  exact (Matrix.posSemidef_vecMulVec_self_star Δ).smul hc

@[simp, grind =]
theorem trace_rankOneNegMatrix {κ : Type*} [Fintype κ] (c : ℝ) (Δ : κ → ℝ) :
    (rankOneNegMatrix c Δ).trace = -(c * ∑ i : κ, (Δ i) ^ 2) := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOneNegMatrix_apply]
  calc ∑ i : κ, -c * Δ i * Δ i = ∑ i : κ, (-c) * (Δ i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = (-c) * ∑ i : κ, (Δ i) ^ 2 := (Finset.mul_sum Finset.univ _ (-c)).symm
    _ = -(c * ∑ i : κ, (Δ i) ^ 2) := neg_mul c _

@[grind =]
theorem rank_rankOneNegMatrix_eq_one_iff {κ : Type*} [Fintype κ] {c : ℝ} {Δ : κ → ℝ} :
    (rankOneNegMatrix c Δ).rank = 1 ↔ c ≠ 0 ∧ Δ ≠ 0 := by
  constructor
  · intro hr
    refine ⟨?_, ?_⟩
    · rintro rfl
      have h0 : rankOneNegMatrix 0 Δ = 0 := by ext i j; simp
      rw [h0, Matrix.rank_zero] at hr
      exact zero_ne_one hr
    · rintro rfl
      rw [rankOneNegMatrix_zero_right, Matrix.rank_zero] at hr
      exact zero_ne_one hr
  · rintro ⟨hc, hΔ⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hΔ
    have hle : (rankOneNegMatrix c Δ).rank ≤ 1 := by
      rw [rankOneNegMatrix_eq_vecMulVec]
      exact Matrix.rank_vecMulVec_le ((-c) • Δ) Δ
    have hne : rankOneNegMatrix c Δ ≠ 0 := by
      intro h0
      have hentry : -c * Δ i₀ * Δ i₀ = 0 := by simpa using congrFun (congrFun h0 i₀) i₀
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) hi₀) hi₀ hentry
    have hpos : 0 < (rankOneNegMatrix c Δ).rank :=
      Nat.pos_of_ne_zero (mt (matrix_rank_eq_zero_iff _).mp hne)
    omega

/-- For $c > 0$ and $\Delta \neq 0$, `rankOneNegMatrix c Δ` has rank $1$. -/
theorem rank_rankOneNegMatrix {κ : Type*} [Fintype κ] {c : ℝ} {Δ : κ → ℝ}
    (hc : 0 < c) (hΔ : Δ ≠ 0) :
    (rankOneNegMatrix c Δ).rank = 1 :=
  rank_rankOneNegMatrix_eq_one_iff.mpr ⟨hc.ne', hΔ⟩

/-- Closed-form characteristic polynomial
$X^{K - 1} \bigl(X + c \sum_{i = 1}^K \Delta_i^2\bigr)$ of `rankOneNegMatrix c Δ` on `Fin K` for
every $K \ge 1$. -/
theorem charpoly_rankOneNegMatrix {K : ℕ} (hK : 1 ≤ K) (c : ℝ) (Δ : Fin K → ℝ) :
    (rankOneNegMatrix c Δ).charpoly =
      X ^ (K - 1) * (X + C (c * ∑ i : Fin K, (Δ i) ^ 2)) := by
  rw [rankOneNegMatrix_eq_vecMulVec, Matrix.charpoly_vecMulVec, Fintype.card_fin]
  have hdot : ((-c) • Δ) ⬝ᵥ Δ = -(c * ∑ i : Fin K, (Δ i) ^ 2) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    calc ∑ i : Fin K, -c * Δ i * Δ i = ∑ i : Fin K, (-c) * (Δ i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (-c) * ∑ i : Fin K, (Δ i) ^ 2 := (Finset.mul_sum Finset.univ _ (-c)).symm
      _ = -(c * ∑ i : Fin K, (Δ i) ^ 2) := neg_mul c _
  have hpow : (X : ℝ[X]) ^ K = X ^ (K - 1) * X := by
    conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ]
  rw [hdot, hpow, smul_eq_C_mul, map_neg]
  ring

private lemma rankOneNeg_sum_sq_pos {K : ℕ} {Δ : Fin K → ℝ} (hΔ : Δ ≠ 0) :
    0 < ∑ i : Fin K, (Δ i) ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hΔ
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (Δ i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

private lemma rankOneNeg_one_le_of_ne_zero {K : ℕ} {Δ : Fin K → ℝ} (hΔ : Δ ≠ 0) :
    1 ≤ K := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hΔ
  exact Nat.one_le_of_lt i₀.isLt

/-- For $c > 0$ and $\Delta \neq 0$ on `Fin K`, the trace
$-c \sum_{i = 1}^K \Delta_i^2$ of `rankOneNegMatrix c Δ` is strictly negative. -/
theorem trace_rankOneNegMatrix_neg {K : ℕ} {c : ℝ} {Δ : Fin K → ℝ}
    (hc : 0 < c) (hΔ : Δ ≠ 0) :
    (rankOneNegMatrix c Δ).trace < 0 := by
  rw [trace_rankOneNegMatrix, neg_lt_zero]
  exact mul_pos hc (rankOneNeg_sum_sq_pos hΔ)

/-- For $c > 0$ and $\Delta \neq 0$ on `Fin K`, the eigenvalue $0$ of `rankOneNegMatrix c Δ` has
algebraic multiplicity $K - 1$. -/
theorem rootMultiplicity_zero_charpoly_rankOneNegMatrix {K : ℕ} {c : ℝ} {Δ : Fin K → ℝ}
    (hc : 0 < c) (hΔ : Δ ≠ 0) :
    (rankOneNegMatrix c Δ).charpoly.rootMultiplicity 0 = K - 1 := by
  have hK : 1 ≤ K := rankOneNeg_one_le_of_ne_zero hΔ
  have hs : c * ∑ i : Fin K, (Δ i) ^ 2 ≠ 0 := (mul_pos hc (rankOneNeg_sum_sq_pos hΔ)).ne'
  rw [charpoly_rankOneNegMatrix hK]
  exact rootMultiplicity_zero_X_pow_mul_add_C hs

/-- For $c > 0$ and $\Delta \neq 0$ on `Fin K`, the nonzero root
$-c \sum_{i = 1}^K \Delta_i^2$ of `(rankOneNegMatrix c Δ).charpoly` has algebraic multiplicity $1$
and is strictly negative. -/
theorem rootMultiplicity_neg_charpoly_rankOneNegMatrix {K : ℕ} {c : ℝ} {Δ : Fin K → ℝ}
    (hc : 0 < c) (hΔ : Δ ≠ 0) :
    (rankOneNegMatrix c Δ).charpoly.rootMultiplicity (-(c * ∑ i : Fin K, (Δ i) ^ 2)) = 1 ∧
      -(c * ∑ i : Fin K, (Δ i) ^ 2) < 0 := by
  have hK : 1 ≤ K := rankOneNeg_one_le_of_ne_zero hΔ
  have hpos : 0 < c * ∑ i : Fin K, (Δ i) ^ 2 := mul_pos hc (rankOneNeg_sum_sq_pos hΔ)
  refine ⟨?_, neg_lt_zero.mpr hpos⟩
  rw [charpoly_rankOneNegMatrix hK]
  exact rootMultiplicity_neg_X_pow_mul_add_C hpos.ne'

/-- Exact $K \times K$ dispersion matrix
$M_{ij} = -\frac{a b k}{(a + b k)^3} (V_1(i) - V_2(i)) (V_1(j) - V_2(j))$ of a two-equation
mass-transfer system. -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoEqDispersionMatrix {κ : Type*} (a b k : ℝ) (V₁ V₂ : κ → ℝ) :
    Matrix κ κ ℝ :=
  rankOneNegMatrix (twoEqScaleFactor a b k) (V₁ - V₂)

theorem twoEqDispersionMatrix_def {κ : Type*} (a b k : ℝ) (V₁ V₂ : κ → ℝ) :
    twoEqDispersionMatrix a b k V₁ V₂ =
      rankOneNegMatrix (twoEqScaleFactor a b k) (V₁ - V₂) := rfl

@[simp, grind =]
theorem twoEqDispersionMatrix_apply {κ : Type*} (a b k : ℝ) (V₁ V₂ : κ → ℝ) (i j : κ) :
    twoEqDispersionMatrix a b k V₁ V₂ i j =
      -twoEqScaleFactor a b k * (V₁ i - V₂ i) * (V₁ j - V₂ j) := by
  simp [twoEqDispersionMatrix_def]

@[simp, grind =]
theorem twoEqDispersionMatrix_self {κ : Type*} (a b k : ℝ) (V : κ → ℝ) :
    twoEqDispersionMatrix a b k V V = 0 := by
  simp [twoEqDispersionMatrix_def]

/-- Bridge connecting `DispersionMatrix.dispersionMatrix` on `(twoEqReactionMatrix a b k,
twoEqTransportMatrix V₁ V₂)` to the closed-form `twoEqDispersionMatrix a b k V₁ V₂` for every
hyperplane pseudo-inverse $G$ whenever $a + b k \neq 0$. -/
theorem dispersionMatrix_twoEq_eq {κ : Type*} {a b k : ℝ} (habk : a + b * k ≠ 0)
    {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : IsHyperplaneInverse (twoEqReactionMatrix a b k) (twoEqLeftNullvec a b k) G)
    (V₁ V₂ : κ → ℝ) :
    dispersionMatrix (twoEqTransportMatrix V₁ V₂) G
      (twoEqRightNullvec a b) (twoEqLeftNullvec a b k) =
      twoEqDispersionMatrix a b k V₁ V₂ := by
  ext i j
  rw [twoEq_dispersion_entry_eq habk hG V₁ V₂ i j, twoEqDispersionMatrix_apply]

/-- Parabolicity (`(-M).PosSemidef`) of `twoEqDispersionMatrix a b k V₁ V₂` for $a, b, k > 0$. -/
theorem posSemidef_neg_twoEqDispersionMatrix {κ : Type*} [Finite κ] {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (V₁ V₂ : κ → ℝ) :
    (-twoEqDispersionMatrix a b k V₁ V₂).PosSemidef :=
  posSemidef_neg_rankOneNegMatrix (twoEqScaleFactor_pos ha hb hk).le (V₁ - V₂)

/-- Printed $K \times K$ dispersion matrix
$M^{\mathrm{printed}}_{ij} = -a b (a + b k)^{-2} (V_1(i) - V_2(i)) (V_1(j) - V_2(j))$ from
Section 3 of `arXiv:2110.05082v1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def printedTwoEqDispersionMatrix {κ : Type*} (a b k : ℝ) (V₁ V₂ : κ → ℝ) :
    Matrix κ κ ℝ :=
  rankOneNegMatrix (printedTwoEqScaleFactor a b k) (V₁ - V₂)

theorem printedTwoEqDispersionMatrix_def {κ : Type*} (a b k : ℝ) (V₁ V₂ : κ → ℝ) :
    printedTwoEqDispersionMatrix a b k V₁ V₂ =
      rankOneNegMatrix (printedTwoEqScaleFactor a b k) (V₁ - V₂) := rfl

@[simp, grind =]
theorem printedTwoEqDispersionMatrix_apply {κ : Type*} (a b k : ℝ) (V₁ V₂ : κ → ℝ) (i j : κ) :
    printedTwoEqDispersionMatrix a b k V₁ V₂ i j =
      -printedTwoEqScaleFactor a b k * (V₁ i - V₂ i) * (V₁ j - V₂ j) := by
  simp [printedTwoEqDispersionMatrix_def]

@[simp, grind =]
theorem printedTwoEqDispersionMatrix_self {κ : Type*} (a b k : ℝ) (V : κ → ℝ) :
    printedTwoEqDispersionMatrix a b k V V = 0 := by
  simp [printedTwoEqDispersionMatrix_def]

/-- **Prefactor discrepancy witness (`errata_twoEq_scaleFactor_discrepancy`).** At
$a = b = k = 1$ and $V_1 = (1, 0), V_2 = (0, 0)$ (satisfying $a, b, k > 0$ and $V_1 \neq V_2$),
the exact asymptotic dispersion matrix gives $M_{11} = -1 / 8$, whereas the printed formula
$-P \Delta_x^2$ gives $-1 / 4 \neq -1 / 8$. -/
theorem errata_twoEq_scaleFactor_discrepancy :
    let V₁ : Fin 2 → ℝ := ![1, 0]
    let V₂ : Fin 2 → ℝ := ![0, 0]
    (0 : ℝ) < 1 ∧ V₁ ≠ V₂ ∧
      dispersionMatrix (twoEqTransportMatrix V₁ V₂) (twoEqGroupInverse 1 1 1)
        (twoEqRightNullvec 1 1) (twoEqLeftNullvec 1 1 1) 0 0 = -1 / 8 ∧
      twoEqDispersionMatrix 1 1 1 V₁ V₂ 0 0 = -1 / 8 ∧
      printedTwoEqDispersionMatrix 1 1 1 V₁ V₂ 0 0 = -1 / 4 ∧
      twoEqDispersionMatrix 1 1 1 V₁ V₂ 0 0 ≠
        printedTwoEqDispersionMatrix 1 1 1 V₁ V₂ 0 0 := by
  intro V₁ V₂
  have hV : V₁ ≠ V₂ := by
    intro h
    have h0 : (1 : ℝ) = 0 := congrFun h 0
    norm_num at h0
  have hform : dispersionMatrix (twoEqTransportMatrix V₁ V₂) (twoEqGroupInverse 1 1 1)
      (twoEqRightNullvec 1 1) (twoEqLeftNullvec 1 1 1) 0 0 = -1 / 8 := by
    rw [twoEq_dispersion_entry_eq_of_groupInverse zero_lt_one zero_lt_one zero_lt_one V₁ V₂ 0 0]
    simp only [twoEqScaleFactor_def, V₁, V₂, Matrix.cons_val_zero]
    norm_num
  have hexact : twoEqDispersionMatrix 1 1 1 V₁ V₂ 0 0 = -1 / 8 := by
    simp only [twoEqDispersionMatrix_apply, twoEqScaleFactor_def, V₁, V₂, Matrix.cons_val_zero]
    norm_num
  have hprinted : printedTwoEqDispersionMatrix 1 1 1 V₁ V₂ 0 0 = -1 / 4 := by
    simp only [printedTwoEqDispersionMatrix_apply, printedTwoEqScaleFactor_eq_div, V₁, V₂,
      Matrix.cons_val_zero]
    norm_num
  refine ⟨zero_lt_one, hV, hform, hexact, hprinted, ?_⟩
  rw [hexact, hprinted]
  norm_num

private lemma rankOneNegMatrix_spectrum_and_rank_aux {K : ℕ} {c : ℝ} (hc : 0 < c)
    {V₁ V₂ : Fin K → ℝ} (hV : V₁ ≠ V₂) :
    let M := rankOneNegMatrix c (V₁ - V₂)
    let Λ := -c * ∑ i : Fin K, (V₁ i - V₂ i) ^ 2
    M.charpoly = X ^ (K - 1) * (X - C Λ) ∧
      M.charpoly.rootMultiplicity 0 = K - 1 ∧
      M.charpoly.rootMultiplicity Λ = 1 ∧
      Λ < 0 ∧
      M.rank = 1 := by
  intro M Λ
  have hΔ : V₁ - V₂ ≠ 0 := sub_ne_zero.mpr hV
  have hK : 1 ≤ K := rankOneNeg_one_le_of_ne_zero hΔ
  have hΛ : Λ = -(c * ∑ i : Fin K, ((V₁ - V₂) i) ^ 2) := by simp [Λ, neg_mul]
  rcases rootMultiplicity_neg_charpoly_rankOneNegMatrix hc hΔ with ⟨hmult, hneg⟩
  refine ⟨?_, rootMultiplicity_zero_charpoly_rankOneNegMatrix hc hΔ, ?_, ?_,
    rank_rankOneNegMatrix hc hΔ⟩
  · dsimp only [M]
    rw [charpoly_rankOneNegMatrix hK, hΛ, map_neg, sub_neg_eq_add]
  · rwa [hΛ]
  · rwa [hΛ]

/-- General-$K$ spectral and rank theorem for `twoEqDispersionMatrix a b k V₁ V₂` whenever
$a, b, k > 0$ and $V_1 \neq V_2$. -/
theorem twoEqDispersionMatrix_spectrum_and_rank {K : ℕ} {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {V₁ V₂ : Fin K → ℝ} (hV : V₁ ≠ V₂) :
    let M := twoEqDispersionMatrix a b k V₁ V₂
    let Λ := -twoEqScaleFactor a b k * ∑ i : Fin K, (V₁ i - V₂ i) ^ 2
    M.charpoly = X ^ (K - 1) * (X - C Λ) ∧
      M.charpoly.rootMultiplicity 0 = K - 1 ∧
      M.charpoly.rootMultiplicity Λ = 1 ∧
      Λ < 0 ∧
      M.rank = 1 :=
  rankOneNegMatrix_spectrum_and_rank_aux (twoEqScaleFactor_pos ha hb hk) hV

/-- General-$K$ spectral and rank theorem for `printedTwoEqDispersionMatrix a b k V₁ V₂` whenever
$a, b, k > 0$ and $V_1 \neq V_2$. -/
theorem printedTwoEqDispersionMatrix_spectrum_and_rank {K : ℕ} {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {V₁ V₂ : Fin K → ℝ} (hV : V₁ ≠ V₂) :
    let M := printedTwoEqDispersionMatrix a b k V₁ V₂
    let Λ := -printedTwoEqScaleFactor a b k * ∑ i : Fin K, (V₁ i - V₂ i) ^ 2
    M.charpoly = X ^ (K - 1) * (X - C Λ) ∧
      M.charpoly.rootMultiplicity 0 = K - 1 ∧
      M.charpoly.rootMultiplicity Λ = 1 ∧
      Λ < 0 ∧
      M.rank = 1 :=
  rankOneNegMatrix_spectrum_and_rank_aux (printedTwoEqScaleFactor_pos ha hb hk) hV

/-! ### 3. Explicit specializations for $K = 2, 3, 4, 5$ and equal-velocity erratum -/

private lemma rankOneNegMatrix_fin_two_aux {c : ℝ} (hc : 0 < c)
    {V₁ V₂ : Fin 2 → ℝ} (hV : V₁ ≠ V₂) :
    let M := rankOneNegMatrix c (V₁ - V₂)
    let Δ := V₁ - V₂
    M.charpoly = X * (X - C (M 0 0 + M 1 1)) ∧
      M 0 0 + M 1 1 = -c * (Δ 0 ^ 2 + Δ 1 ^ 2) ∧
      M.charpoly.rootMultiplicity 0 = 1 ∧
      M.charpoly.rootMultiplicity (M 0 0 + M 1 1) = 1 ∧
      M 0 0 + M 1 1 < 0 ∧
      M.rank = 1 := by
  intro M Δ
  have htr : M 0 0 + M 1 1 = -c * (Δ 0 ^ 2 + Δ 1 ^ 2) := by
    simp only [M, rankOneNegMatrix_apply]
    ring
  have hcp : M.charpoly = X * (X - C (M 0 0 + M 1 1)) := by
    dsimp only [M]
    rw [charpoly_rankOneNegMatrix (by decide : 1 ≤ 2), htr]
    simp only [Fin.sum_univ_two, map_neg, map_mul]
    ring
  rcases rankOneNegMatrix_spectrum_and_rank_aux hc hV with ⟨_, hm0, hmΛ, hΛneg, hrk⟩
  have hsum : -c * ∑ i : Fin 2, (V₁ i - V₂ i) ^ 2 = M 0 0 + M 1 1 := by
    rw [Fin.sum_univ_two]
    exact htr.symm
  rw [hsum] at hmΛ hΛneg
  exact ⟨hcp, htr, hm0, hmΛ, hΛneg, hrk⟩

private lemma rankOneNegMatrix_fin_sum_aux {K : ℕ} {c s : ℝ} (hc : 0 < c)
    {V₁ V₂ : Fin K → ℝ} (hV : V₁ ≠ V₂)
    (hs : c * ∑ i : Fin K, (V₁ i - V₂ i) ^ 2 = s) :
    let M := rankOneNegMatrix c (V₁ - V₂)
    M.charpoly = X ^ (K - 1) * (X + C s) ∧
      M.charpoly.rootMultiplicity 0 = K - 1 ∧
      M.charpoly.rootMultiplicity (-s) = 1 ∧
      -s < 0 ∧
      M.rank = 1 := by
  intro M
  rcases rankOneNegMatrix_spectrum_and_rank_aux hc hV with ⟨hcp, hm0, hmΛ, hΛneg, hrk⟩
  have hΛ : -c * ∑ i : Fin K, (V₁ i - V₂ i) ^ 2 = -s := by rw [← hs, neg_mul]
  rw [hΛ] at hcp hmΛ hΛneg
  refine ⟨?_, hm0, hmΛ, hΛneg, hrk⟩
  simpa only [map_neg, sub_neg_eq_add] using hcp

/-- Explicit $K = 2$ spectrum and rank of `twoEqDispersionMatrix a b k V₁ V₂` under $a, b, k > 0$
and $V_1 \neq V_2$: characteristic polynomial $X (X - (M_{00} + M_{11}))$, simple zero eigenvalue,
simple negative eigenvalue $M_{00} + M_{11} = -S (\Delta_0^2 + \Delta_1^2) < 0$, and rank $1$. -/
theorem twoEqDispersionMatrix_fin_two_spectrum_and_rank {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {V₁ V₂ : Fin 2 → ℝ} (hV : V₁ ≠ V₂) :
    let M := twoEqDispersionMatrix a b k V₁ V₂
    let Δ := V₁ - V₂
    M.charpoly = X * (X - C (M 0 0 + M 1 1)) ∧
      M 0 0 + M 1 1 = -twoEqScaleFactor a b k * (Δ 0 ^ 2 + Δ 1 ^ 2) ∧
      M.charpoly.rootMultiplicity 0 = 1 ∧
      M.charpoly.rootMultiplicity (M 0 0 + M 1 1) = 1 ∧
      M 0 0 + M 1 1 < 0 ∧
      M.rank = 1 :=
  rankOneNegMatrix_fin_two_aux (twoEqScaleFactor_pos ha hb hk) hV

/-- Explicit $K = 2$ spectrum and rank of `printedTwoEqDispersionMatrix a b k V₁ V₂` under
$a, b, k > 0$ and $V_1 \neq V_2$. -/
theorem printedTwoEqDispersionMatrix_fin_two_spectrum_and_rank {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {V₁ V₂ : Fin 2 → ℝ} (hV : V₁ ≠ V₂) :
    let M := printedTwoEqDispersionMatrix a b k V₁ V₂
    let Δ := V₁ - V₂
    M.charpoly = X * (X - C (M 0 0 + M 1 1)) ∧
      M 0 0 + M 1 1 = -printedTwoEqScaleFactor a b k * (Δ 0 ^ 2 + Δ 1 ^ 2) ∧
      M.charpoly.rootMultiplicity 0 = 1 ∧
      M.charpoly.rootMultiplicity (M 0 0 + M 1 1) = 1 ∧
      M 0 0 + M 1 1 < 0 ∧
      M.rank = 1 :=
  rankOneNegMatrix_fin_two_aux (printedTwoEqScaleFactor_pos ha hb hk) hV

/-- **Equal-velocity degeneracy witness for $K = 2$ (`errata_twoEq_fin_two_equalVelocities`).** At
$a = b = k = 1$ and $V_1 = V_2 = (1, 1)$ (satisfying $a, b, k > 0$), both `twoEqDispersionMatrix`
and `printedTwoEqDispersionMatrix` vanish identically, so $\Lambda_2 = M_{00} + M_{11} = 0$ is not
strictly negative and the matrix rank is $0 \neq 1$. -/
theorem errata_twoEq_fin_two_equalVelocities :
    let V : Fin 2 → ℝ := ![1, 1]
    let M := twoEqDispersionMatrix 1 1 1 V V
    let M' := printedTwoEqDispersionMatrix 1 1 1 V V
    (0 : ℝ) < 1 ∧
      M 0 0 + M 1 1 = 0 ∧ ¬ (M 0 0 + M 1 1 < 0) ∧ M.rank = 0 ∧
      M' 0 0 + M' 1 1 = 0 ∧ ¬ (M' 0 0 + M' 1 1 < 0) ∧ M'.rank = 0 := by
  simp [twoEqDispersionMatrix_self, printedTwoEqDispersionMatrix_self]

/-- Explicit $K = 3$ spectrum and rank of `twoEqDispersionMatrix a b k V₁ V₂` under $a, b, k > 0$
and $V_1 \neq V_2$: characteristic polynomial
$X^2 (X + S (\Delta_0^2 + \Delta_1^2 + \Delta_2^2))$, zero-eigenvalue multiplicity $2$, simple
negative eigenvalue $\Lambda_1 = -S (\Delta_0^2 + \Delta_1^2 + \Delta_2^2) < 0$, and rank $1$. -/
theorem twoEqDispersionMatrix_fin_three_spectrum_and_rank {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {V₁ V₂ : Fin 3 → ℝ} (hV : V₁ ≠ V₂) :
    let M := twoEqDispersionMatrix a b k V₁ V₂
    let Δ := V₁ - V₂
    let s := twoEqScaleFactor a b k * (Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2)
    M.charpoly = X ^ 2 * (X + C s) ∧
      M.charpoly.rootMultiplicity 0 = 2 ∧
      M.charpoly.rootMultiplicity (-s) = 1 ∧
      -s < 0 ∧
      M.rank = 1 :=
  rankOneNegMatrix_fin_sum_aux (twoEqScaleFactor_pos ha hb hk) hV
    (by simp only [Fin.sum_univ_three, Pi.sub_apply])

/-- Explicit $K = 3$ spectrum and rank of `printedTwoEqDispersionMatrix a b k V₁ V₂` under
$a, b, k > 0$ and $V_1 \neq V_2$. -/
theorem printedTwoEqDispersionMatrix_fin_three_spectrum_and_rank {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {V₁ V₂ : Fin 3 → ℝ} (hV : V₁ ≠ V₂) :
    let M := printedTwoEqDispersionMatrix a b k V₁ V₂
    let Δ := V₁ - V₂
    let s := printedTwoEqScaleFactor a b k * (Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2)
    M.charpoly = X ^ 2 * (X + C s) ∧
      M.charpoly.rootMultiplicity 0 = 2 ∧
      M.charpoly.rootMultiplicity (-s) = 1 ∧
      -s < 0 ∧
      M.rank = 1 :=
  rankOneNegMatrix_fin_sum_aux (printedTwoEqScaleFactor_pos ha hb hk) hV
    (by simp only [Fin.sum_univ_three, Pi.sub_apply])

/-- Explicit $K = 4$ spectrum and rank of `twoEqDispersionMatrix a b k V₁ V₂` under $a, b, k > 0$
and $V_1 \neq V_2$: characteristic polynomial
$X^3 (X + S (\Delta_0^2 + \Delta_1^2 + \Delta_2^2 + \Delta_3^2))$, zero-eigenvalue multiplicity
$3$, simple negative eigenvalue $\Lambda_1 < 0$, and rank $1$. -/
theorem twoEqDispersionMatrix_fin_four_spectrum_and_rank {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {V₁ V₂ : Fin 4 → ℝ} (hV : V₁ ≠ V₂) :
    let M := twoEqDispersionMatrix a b k V₁ V₂
    let Δ := V₁ - V₂
    let s := twoEqScaleFactor a b k * (Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2 + Δ 3 ^ 2)
    M.charpoly = X ^ 3 * (X + C s) ∧
      M.charpoly.rootMultiplicity 0 = 3 ∧
      M.charpoly.rootMultiplicity (-s) = 1 ∧
      -s < 0 ∧
      M.rank = 1 :=
  rankOneNegMatrix_fin_sum_aux (twoEqScaleFactor_pos ha hb hk) hV
    (by simp only [Fin.sum_univ_four, Pi.sub_apply])

/-- Explicit $K = 4$ spectrum and rank of `printedTwoEqDispersionMatrix a b k V₁ V₂` under
$a, b, k > 0$ and $V_1 \neq V_2$. -/
theorem printedTwoEqDispersionMatrix_fin_four_spectrum_and_rank {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {V₁ V₂ : Fin 4 → ℝ} (hV : V₁ ≠ V₂) :
    let M := printedTwoEqDispersionMatrix a b k V₁ V₂
    let Δ := V₁ - V₂
    let s := printedTwoEqScaleFactor a b k * (Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2 + Δ 3 ^ 2)
    M.charpoly = X ^ 3 * (X + C s) ∧
      M.charpoly.rootMultiplicity 0 = 3 ∧
      M.charpoly.rootMultiplicity (-s) = 1 ∧
      -s < 0 ∧
      M.rank = 1 :=
  rankOneNegMatrix_fin_sum_aux (printedTwoEqScaleFactor_pos ha hb hk) hV
    (by simp only [Fin.sum_univ_four, Pi.sub_apply])

/-- Explicit $K = 5$ spectrum and rank of `twoEqDispersionMatrix a b k V₁ V₂` under $a, b, k > 0$
and $V_1 \neq V_2$: characteristic polynomial
$X^4 (X + S (\Delta_0^2 + \Delta_1^2 + \Delta_2^2 + \Delta_3^2 + \Delta_4^2))$, zero-eigenvalue
multiplicity $4$, simple negative eigenvalue $\Lambda_1 < 0$, and rank $1$. -/
theorem twoEqDispersionMatrix_fin_five_spectrum_and_rank {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {V₁ V₂ : Fin 5 → ℝ} (hV : V₁ ≠ V₂) :
    let M := twoEqDispersionMatrix a b k V₁ V₂
    let Δ := V₁ - V₂
    let s := twoEqScaleFactor a b k * (Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2 + Δ 3 ^ 2 + Δ 4 ^ 2)
    M.charpoly = X ^ 4 * (X + C s) ∧
      M.charpoly.rootMultiplicity 0 = 4 ∧
      M.charpoly.rootMultiplicity (-s) = 1 ∧
      -s < 0 ∧
      M.rank = 1 :=
  rankOneNegMatrix_fin_sum_aux (twoEqScaleFactor_pos ha hb hk) hV
    (by simp only [Fin.sum_univ_five, Pi.sub_apply])

/-- Explicit $K = 5$ spectrum and rank of `printedTwoEqDispersionMatrix a b k V₁ V₂` under
$a, b, k > 0$ and $V_1 \neq V_2$. -/
theorem printedTwoEqDispersionMatrix_fin_five_spectrum_and_rank {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {V₁ V₂ : Fin 5 → ℝ} (hV : V₁ ≠ V₂) :
    let M := printedTwoEqDispersionMatrix a b k V₁ V₂
    let Δ := V₁ - V₂
    let s := printedTwoEqScaleFactor a b k * (Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2 + Δ 3 ^ 2 + Δ 4 ^ 2)
    M.charpoly = X ^ 4 * (X + C s) ∧
      M.charpoly.rootMultiplicity 0 = 4 ∧
      M.charpoly.rootMultiplicity (-s) = 1 ∧
      -s < 0 ∧
      M.rank = 1 :=
  rankOneNegMatrix_fin_sum_aux (printedTwoEqScaleFactor_pos ha hb hk) hV
    (by simp only [Fin.sum_univ_five, Pi.sub_apply])

end RankOneNeg

end Papers.arxiv_2110_05082
