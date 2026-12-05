module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Rajesh Kannan, Navish Kumar,
   Shivaramakrishna Pragada, "Bounds for the extremal eigenvalues of gain Laplacian matrices",
   arXiv:2102.07560, https://arxiv.org/abs/2102.07560, DOI:
   https://doi.org/10.1016/j.laa.2021.05.009. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianExtremal

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Courant–Fischer Characterizations, Diagonal Bounds, and Closed Gershgorin Localization

Formalizes the matrix-theoretic preliminaries from Section 2 (`\label{sec:prelim}`,
`lines 163–186`) of M. Rajesh Kannan, Navish Kumar, and Shivaramakrishna Pragada,
*Bounds for the extremal eigenvalues of gain Laplacian matrices*
(`Extremal-eig-lap-03-05.tex`, `arXiv:2102.07560`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2102.07560»`.

- **Rayleigh quotient and Theorem 2.3 (`\label{theorem:CF}`)**:
  `rayleighQuotientFun`, `rayleighQuotientFun_def`, `rayleighQuotientFun_zero`,
  `rayleighQuotientFun_smul`, `rayleighQuotientFun_neg`,
  `rayleighQuotientFun_eq_re_inner_div_sq_norm`, `coe_rayleighQuotientFun`,
  `eigenvaluesInc_zero_le_rayleighQuotientFun`, `rayleighQuotientFun_le_eigenvaluesInc_last`,
  `orthoRayleighSet`, `orthoRayleighSet_def`,
  `eigenvaluesInc_eq_sSup_sInf_rayleighQuotientFun`,
  `eigenvaluesInc_eq_sInf_sSup_rayleighQuotientFun`,
  `eigenvaluesInc_eq_sSup_sInf_rayleighQuotientFun_linearIndependent`,
  `eigenvaluesInc_eq_sInf_sSup_rayleighQuotientFun_linearIndependent`.
- **Corollary 2.4 (`\label{corollary:max-diag-element}`)**:
  `sup'_re_diag_le_maxEigenvalue`.
- **Repaired closed Gershgorin Theorem 2.5 (`lines 179–185`)**:
  `eigenvalue_mem_closedGershgorin`, `mem_closedGershgorin_of_mem_spectrum`.

## Source correspondence

Corresponds to `Extremal-eig-lap-03-05.tex`, Section 2
(`\label{sec:prelim}`, `lines 163–186`):
- Theorem 2.3 (`\label{theorem:CF}`, `lines 164–171`): `rayleighQuotientFun`, `orthoRayleighSet`,
  `eigenvaluesInc_eq_sSup_sInf_rayleighQuotientFun`,
  `eigenvaluesInc_eq_sInf_sSup_rayleighQuotientFun`,
  `eigenvaluesInc_eq_sSup_sInf_rayleighQuotientFun_linearIndependent`,
  `eigenvaluesInc_eq_sInf_sSup_rayleighQuotientFun_linearIndependent`.
- Corollary 2.4 (`\label{corollary:max-diag-element}`, `lines 173–175`):
  `sup'_re_diag_le_maxEigenvalue`.
- Theorem 2.5 (`lines 179–185`, repaired closed-disk Gershgorin theorem):
  `eigenvalue_mem_closedGershgorin`, `mem_closedGershgorin_of_mem_spectrum`.

## Formalization notes

- In Theorem 2.5 (`lines 179–185`), the Gershgorin disk $D_i$ is written with strict inequality
  `<` rather than `≤`, which fails whenever an eigenvalue lies on the boundary (for example, `0`
  on `(K_2, 1)`); `eigenvalue_mem_closedGershgorin` formalizes the repaired closed-disk statement.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2102_07560

open Matrix

/-! ### 1. Complex-Vector Courant–Fischer Characterizations -/

section CourantFischerComplex

variable {n : Type*} [Fintype n]

/-- Complex-vector Rayleigh quotient `(star x ⬝ᵥ (H *ᵥ x)).re / (star x ⬝ᵥ x).re` of a matrix
`H : Matrix n n ℂ` at `x : n → ℂ` (evaluating to `0` at `x = 0` by totalized real division). -/
noncomputable def rayleighQuotientFun (H : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (H *ᵥ x)).re / (star x ⬝ᵥ x).re

/-- Definitional expansion of `rayleighQuotientFun`. -/
theorem rayleighQuotientFun_def (H : Matrix n n ℂ) (x : n → ℂ) :
    rayleighQuotientFun H x = (star x ⬝ᵥ (H *ᵥ x)).re / (star x ⬝ᵥ x).re := by
  rfl

/-- At `x = 0`, `rayleighQuotientFun` evaluates to `0`. -/
@[simp, grind =]
theorem rayleighQuotientFun_zero (H : Matrix n n ℂ) : rayleighQuotientFun H 0 = 0 := by
  simp [rayleighQuotientFun_def]

/-- Scale invariance of `rayleighQuotientFun` under nonzero complex scalars. -/
theorem rayleighQuotientFun_smul (H : Matrix n n ℂ) {c : ℂ} (hc : c ≠ 0) (x : n → ℂ) :
    rayleighQuotientFun H (c • x) = rayleighQuotientFun H x := by
  rw [rayleighQuotientFun_def, rayleighQuotientFun_def, mulVec_smul]
  have hstar : star (c • x) = star c • star x := by ext i; simp
  rw [hstar, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hnum : (star c * (c * (star x ⬝ᵥ (H *ᵥ x)))).re = ‖c‖ ^ 2 * (star x ⬝ᵥ (H *ᵥ x)).re := by
    rw [← mul_assoc, hcc, Complex.re_ofReal_mul]
  have hden : (star c * (c * (star x ⬝ᵥ x))).re = ‖c‖ ^ 2 * (star x ⬝ᵥ x).re := by
    rw [← mul_assoc, hcc, Complex.re_ofReal_mul]
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))

/-- Negating the matrix negates `rayleighQuotientFun`. -/
@[simp, grind =]
theorem rayleighQuotientFun_neg (H : Matrix n n ℂ) (x : n → ℂ) :
    rayleighQuotientFun (-H) x = -rayleighQuotientFun H x := by
  simp [rayleighQuotientFun_def, neg_mulVec, dotProduct_neg, neg_div]

/-- Bridge between `rayleighQuotientFun` on `(x : EuclideanSpace ℂ n).ofLp` and the Euclidean
inner product form `RCLike.re ⟪x, H.toEuclideanLin x⟫_ℂ / ‖x‖ ^ 2`. -/
theorem rayleighQuotientFun_eq_re_inner_div_sq_norm [DecidableEq n] (H : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) :
    rayleighQuotientFun H x.ofLp = RCLike.re ⟪x, H.toEuclideanLin x⟫_ℂ / ‖x‖ ^ 2 := by
  have hnum : (star x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)).re = RCLike.re ⟪x, H.toEuclideanLin x⟫_ℂ := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, Complex.re_sum,
      dotProduct, Pi.star_apply, Complex.star_def, RCLike.re_to_complex]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring_nf
  have hden : (star x.ofLp ⬝ᵥ x.ofLp).re = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [rayleighQuotientFun_def, hnum, hden]

/-- For a Hermitian complex matrix `H`, `rayleighQuotientFun H x` coerced to `ℂ` equals the
complex Rayleigh quotient `(star x ⬝ᵥ (H *ᵥ x)) / (star x ⬝ᵥ x)`. -/
theorem coe_rayleighQuotientFun {H : Matrix n n ℂ} (hH : H.IsHermitian) (x : n → ℂ) :
    ((rayleighQuotientFun H x : ℝ) : ℂ) = (star x ⬝ᵥ (H *ᵥ x)) / (star x ⬝ᵥ x) := by
  have hnum_star : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
    calc
      star (star x ⬝ᵥ (H *ᵥ x)) = star (H *ᵥ x) ⬝ᵥ x := by simp [dotProduct, mul_comm]
      _ = (star x ᵥ* Hᴴ) ⬝ᵥ x := by rw [star_mulVec]
      _ = star x ⬝ᵥ (Hᴴ *ᵥ x) := (dotProduct_mulVec _ _ _).symm
      _ = star x ⬝ᵥ (H *ᵥ x) := by rw [hH.eq]
  have hnum_real : ((star x ⬝ᵥ (H *ᵥ x)).re : ℂ) = star x ⬝ᵥ (H *ᵥ x) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · simp only [Complex.ofReal_im]
      have him := congrArg Complex.im hnum_star
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
  have hden_real : ((star x ⬝ᵥ x).re : ℂ) = star x ⬝ᵥ x := by
    have hsum : star x ⬝ᵥ x = ∑ i : n, ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_pow]
    rw [hsum, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [rayleighQuotientFun_def, Complex.ofReal_div, hnum_real, hden_real]

/-- Lower Rayleigh quotient bound for `rayleighQuotientFun` on nonzero vectors. -/
theorem eigenvaluesInc_zero_le_rayleighQuotientFun [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {x : n → ℂ} (hx : x ≠ 0) :
    hH.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ rayleighQuotientFun H x := by
  let xe : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hxe : xe ≠ 0 := fun h0 ↦ hx (by simpa [xe] using congrArg WithLp.ofLp h0)
  rw [show x = xe.ofLp from rfl, rayleighQuotientFun_eq_re_inner_div_sq_norm]
  exact IsHermitian.eigenvaluesInc_zero_le_re_inner_div_norm_sq hH hxe

/-- Upper Rayleigh quotient bound for `rayleighQuotientFun` on nonzero vectors. -/
theorem rayleighQuotientFun_le_eigenvaluesInc_last [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {x : n → ℂ} (hx : x ≠ 0) :
    rayleighQuotientFun H x ≤
      hH.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let xe : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hxe : xe ≠ 0 := fun h0 ↦ hx (by simpa [xe] using congrArg WithLp.ofLp h0)
  rw [show x = xe.ofLp from rfl, rayleighQuotientFun_eq_re_inner_div_sq_norm]
  exact IsHermitian.re_inner_div_norm_sq_le_eigenvaluesInc_last hH hxe

/-- Set of Rayleigh quotients of `H : Matrix n n ℂ` over all nonzero vectors orthogonal to every
member of `y : Fin m → (n → ℂ)`. -/
def orthoRayleighSet (H : Matrix n n ℂ) {m : ℕ} (y : Fin m → (n → ℂ)) : Set ℝ :=
  {r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ (∀ j : Fin m, star (y j) ⬝ᵥ x = 0) ∧
    rayleighQuotientFun H x = r}

/-- Definitional expansion of `orthoRayleighSet`. -/
theorem orthoRayleighSet_def (H : Matrix n n ℂ) {m : ℕ} (y : Fin m → (n → ℂ)) :
    orthoRayleighSet H y =
      {r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ (∀ j : Fin m, star (y j) ⬝ᵥ x = 0) ∧
        rayleighQuotientFun H x = r} := by
  rfl

private lemma inner_eq_zero_iff_dotProduct_star_eq_zero (u v : EuclideanSpace ℂ n) :
    ⟪u, v⟫_ℂ = 0 ↔ star u.ofLp ⬝ᵥ v.ofLp = 0 := by
  have h : ⟪u, v⟫_ℂ = star u.ofLp ⬝ᵥ v.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, dotProduct, Pi.star_apply,
      mul_comm]
  rw [h]

private lemma orthoRayleighSet_bddBelow [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {m : ℕ} (y : Fin m → (n → ℂ)) :
    BddBelow (orthoRayleighSet H y) := by
  classical
  exact ⟨hH.eigenvaluesInc ⟨0, Fintype.card_pos⟩,
    fun _ ⟨x, hx0, _, hr⟩ ↦ hr ▸ eigenvaluesInc_zero_le_rayleighQuotientFun hH hx0⟩

private lemma orthoRayleighSet_bddAbove [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {m : ℕ} (y : Fin m → (n → ℂ)) :
    BddAbove (orthoRayleighSet H y) := by
  classical
  exact ⟨hH.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
    fun _ ⟨x, hx0, _, hr⟩ ↦ hr ▸ rayleighQuotientFun_le_eigenvaluesInc_last hH hx0⟩

private lemma exists_sInf_orthoRayleighSet_le [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (k : Fin (Fintype.card n)) (y : Fin k.1 → (n → ℂ)) :
    sInf (orthoRayleighSet H y) ≤ hH.eigenvaluesInc k := by
  have : Nonempty n := Fintype.card_pos_iff.mp k.pos
  obtain ⟨x, hx0, hx1, hperp, hle⟩ :=
    hH.exists_unit_ortho_re_inner_le_eigenvaluesInc k (fun j ↦ WithLp.toLp 2 (y j))
  have hx0' : x.ofLp ≠ 0 := fun h0 ↦ hx0 (WithLp.ofLp_injective 2 h0)
  have hperp' : ∀ j : Fin k.1, star (y j) ⬝ᵥ x.ofLp = 0 := fun j ↦
    (inner_eq_zero_iff_dotProduct_star_eq_zero (WithLp.toLp 2 (y j)) x).mp (hperp j)
  have hray : rayleighQuotientFun H x.ofLp ≤ hH.eigenvaluesInc k := by
    rw [rayleighQuotientFun_eq_re_inner_div_sq_norm, hx1, one_pow, div_one]
    exact hle
  exact (csInf_le (orthoRayleighSet_bddBelow hH y) ⟨x.ofLp, hx0', hperp', rfl⟩).trans hray

private lemma exists_linearIndependent_eigenvaluesInc_le_sInf [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (k : Fin (Fintype.card n)) :
    ∃ y : Fin k.1 → (n → ℂ), LinearIndependent ℂ y ∧
      hH.eigenvaluesInc k ≤ sInf (orthoRayleighSet H y) := by
  have : Nonempty n := Fintype.card_pos_iff.mp k.pos
  obtain ⟨y₀, hy₀_lin, hy₀_bound⟩ :=
    hH.exists_linearIndependent_ortho_eigenvaluesInc_le_re_inner k
  let e : EuclideanSpace ℂ n ≃ₗ[ℂ] (n → ℂ) := WithLp.linearEquiv 2 ℂ (n → ℂ)
  let y : Fin k.1 → (n → ℂ) := fun j ↦ e (y₀ j)
  have hy_lin : LinearIndependent ℂ y := by
    change LinearIndependent ℂ (e ∘ y₀)
    exact hy₀_lin.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨x₀, hx₀0, _, hx₀_perp, _⟩ := hH.exists_unit_ortho_re_inner_le_eigenvaluesInc k y₀
  have hne : (orthoRayleighSet H y).Nonempty := by
    refine ⟨rayleighQuotientFun H x₀.ofLp, x₀.ofLp,
      fun h0 ↦ hx₀0 (WithLp.ofLp_injective 2 h0), fun j ↦ ?_, rfl⟩
    exact (inner_eq_zero_iff_dotProduct_star_eq_zero (y₀ j) x₀).mp (hx₀_perp j)
  refine ⟨y, hy_lin, le_csInf hne fun r ⟨x, hx0, hperp, hr⟩ ↦ ?_⟩
  rw [← hr]
  let xe : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hxe0 : xe ≠ 0 := fun h0 ↦ hx0 (by simpa [xe] using congrArg WithLp.ofLp h0)
  have hperp' : ∀ j : Fin k.1, ⟪y₀ j, xe⟫_ℂ = 0 := fun j ↦
    (inner_eq_zero_iff_dotProduct_star_eq_zero (y₀ j) xe).mpr (hperp j)
  rw [show x = xe.ofLp from rfl, rayleighQuotientFun_eq_re_inner_div_sq_norm]
  exact hy₀_bound xe hxe0 hperp'

/-- **Courant–Fischer max-min theorem** over arbitrary `(k.1)`-tuples of complex vectors. -/
theorem eigenvaluesInc_eq_sSup_sInf_rayleighQuotientFun [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : Fin (Fintype.card n)) :
    hH.eigenvaluesInc k =
      sSup {r : ℝ | ∃ y : Fin k.1 → (n → ℂ), sInf (orthoRayleighSet H y) = r} := by
  obtain ⟨y₀, _, hy₀_le⟩ := exists_linearIndependent_eigenvaluesInc_le_sInf hH k
  have hbdd : BddAbove {r : ℝ | ∃ y : Fin k.1 → (n → ℂ), sInf (orthoRayleighSet H y) = r} :=
    ⟨hH.eigenvaluesInc k, fun _ ⟨y, hy⟩ ↦ hy ▸ exists_sInf_orthoRayleighSet_le hH k y⟩
  exact le_antisymm (hy₀_le.trans (le_csSup hbdd ⟨y₀, rfl⟩))
    (csSup_le ⟨_, y₀, rfl⟩ fun _ ⟨y, hy⟩ ↦ hy ▸ exists_sInf_orthoRayleighSet_le hH k y)

/-- **Courant–Fischer max-min theorem** over linearly independent `(k.1)`-tuples of complex
vectors. -/
theorem eigenvaluesInc_eq_sSup_sInf_rayleighQuotientFun_linearIndependent
    [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : Fin (Fintype.card n)) :
    hH.eigenvaluesInc k =
      sSup {r : ℝ | ∃ y : Fin k.1 → (n → ℂ),
        LinearIndependent ℂ y ∧ sInf (orthoRayleighSet H y) = r} := by
  obtain ⟨y₀, hy₀_lin, hy₀_le⟩ := exists_linearIndependent_eigenvaluesInc_le_sInf hH k
  have hbdd : BddAbove {r : ℝ | ∃ y : Fin k.1 → (n → ℂ),
      LinearIndependent ℂ y ∧ sInf (orthoRayleighSet H y) = r} :=
    ⟨hH.eigenvaluesInc k, fun _ ⟨y, _, hy⟩ ↦ hy ▸ exists_sInf_orthoRayleighSet_le hH k y⟩
  exact le_antisymm (hy₀_le.trans (le_csSup hbdd ⟨y₀, hy₀_lin, rfl⟩))
    (csSup_le ⟨_, y₀, hy₀_lin, rfl⟩ fun _ ⟨y, _, hy⟩ ↦ hy ▸ exists_sInf_orthoRayleighSet_le hH k y)

private lemma exists_eigenvaluesInc_le_sSup_orthoRayleighSet [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (k : Fin (Fintype.card n))
    (y : Fin (Fintype.card n - 1 - k.1) → (n → ℂ)) :
    hH.eigenvaluesInc k ≤ sSup (orthoRayleighSet H y) := by
  have : Nonempty n := Fintype.card_pos_iff.mp k.pos
  obtain ⟨x, hx0, hx1, hperp, hle⟩ :=
    hH.exists_unit_ortho_eigenvaluesInc_le_re_inner k (fun j ↦ WithLp.toLp 2 (y j))
  have hx0' : x.ofLp ≠ 0 := fun h0 ↦ hx0 (WithLp.ofLp_injective 2 h0)
  have hperp' : ∀ j, star (y j) ⬝ᵥ x.ofLp = 0 := fun j ↦
    (inner_eq_zero_iff_dotProduct_star_eq_zero (WithLp.toLp 2 (y j)) x).mp (hperp j)
  have hray : hH.eigenvaluesInc k ≤ rayleighQuotientFun H x.ofLp := by
    rw [rayleighQuotientFun_eq_re_inner_div_sq_norm, hx1, one_pow, div_one]
    exact hle
  exact hray.trans (le_csSup (orthoRayleighSet_bddAbove hH y) ⟨x.ofLp, hx0', hperp', rfl⟩)

private lemma exists_linearIndependent_sSup_le_eigenvaluesInc [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (k : Fin (Fintype.card n)) :
    ∃ y : Fin (Fintype.card n - 1 - k.1) → (n → ℂ), LinearIndependent ℂ y ∧
      sSup (orthoRayleighSet H y) ≤ hH.eigenvaluesInc k := by
  have : Nonempty n := Fintype.card_pos_iff.mp k.pos
  obtain ⟨y₀, hy₀_lin, hy₀_bound⟩ :=
    hH.exists_linearIndependent_ortho_re_inner_le_eigenvaluesInc k
  let e : EuclideanSpace ℂ n ≃ₗ[ℂ] (n → ℂ) := WithLp.linearEquiv 2 ℂ (n → ℂ)
  let y : Fin (Fintype.card n - 1 - k.1) → (n → ℂ) := fun j ↦ e (y₀ j)
  have hy_lin : LinearIndependent ℂ y := by
    change LinearIndependent ℂ (e ∘ y₀)
    exact hy₀_lin.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨x₀, hx₀0, _, hx₀_perp, _⟩ := hH.exists_unit_ortho_eigenvaluesInc_le_re_inner k y₀
  have hne : (orthoRayleighSet H y).Nonempty := by
    refine ⟨rayleighQuotientFun H x₀.ofLp, x₀.ofLp,
      fun h0 ↦ hx₀0 (WithLp.ofLp_injective 2 h0), fun j ↦ ?_, rfl⟩
    exact (inner_eq_zero_iff_dotProduct_star_eq_zero (y₀ j) x₀).mp (hx₀_perp j)
  refine ⟨y, hy_lin, csSup_le hne fun r ⟨x, hx0, hperp, hr⟩ ↦ ?_⟩
  rw [← hr]
  let xe : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hxe0 : xe ≠ 0 := fun h0 ↦ hx0 (by simpa [xe] using congrArg WithLp.ofLp h0)
  have hperp' : ∀ j, ⟪y₀ j, xe⟫_ℂ = 0 := fun j ↦
    (inner_eq_zero_iff_dotProduct_star_eq_zero (y₀ j) xe).mpr (hperp j)
  rw [show x = xe.ofLp from rfl, rayleighQuotientFun_eq_re_inner_div_sq_norm]
  exact hy₀_bound xe hxe0 hperp'

/-- **Courant–Fischer min-max theorem** over arbitrary `(|n| - 1 - k.1)`-tuples of complex
vectors. -/
theorem eigenvaluesInc_eq_sInf_sSup_rayleighQuotientFun [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : Fin (Fintype.card n)) :
    hH.eigenvaluesInc k =
      sInf {r : ℝ | ∃ y : Fin (Fintype.card n - 1 - k.1) → (n → ℂ),
        sSup (orthoRayleighSet H y) = r} := by
  obtain ⟨y₀, _, hy₀_le⟩ := exists_linearIndependent_sSup_le_eigenvaluesInc hH k
  have hbdd : BddBelow {r : ℝ | ∃ y : Fin (Fintype.card n - 1 - k.1) → (n → ℂ),
      sSup (orthoRayleighSet H y) = r} :=
    ⟨hH.eigenvaluesInc k,
      fun _ ⟨y, hy⟩ ↦ hy ▸ exists_eigenvaluesInc_le_sSup_orthoRayleighSet hH k y⟩
  exact le_antisymm
    (le_csInf ⟨_, y₀, rfl⟩
      fun _ ⟨y, hy⟩ ↦ hy ▸ exists_eigenvaluesInc_le_sSup_orthoRayleighSet hH k y)
    ((csInf_le hbdd ⟨y₀, rfl⟩).trans hy₀_le)

/-- **Courant–Fischer min-max theorem** over linearly independent `(|n| - 1 - k.1)`-tuples of
complex vectors. -/
theorem eigenvaluesInc_eq_sInf_sSup_rayleighQuotientFun_linearIndependent
    [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : Fin (Fintype.card n)) :
    hH.eigenvaluesInc k =
      sInf {r : ℝ | ∃ y : Fin (Fintype.card n - 1 - k.1) → (n → ℂ),
        LinearIndependent ℂ y ∧ sSup (orthoRayleighSet H y) = r} := by
  obtain ⟨y₀, hy₀_lin, hy₀_le⟩ := exists_linearIndependent_sSup_le_eigenvaluesInc hH k
  have hbdd : BddBelow {r : ℝ | ∃ y : Fin (Fintype.card n - 1 - k.1) → (n → ℂ),
      LinearIndependent ℂ y ∧ sSup (orthoRayleighSet H y) = r} :=
    ⟨hH.eigenvaluesInc k,
      fun _ ⟨y, _, hy⟩ ↦ hy ▸ exists_eigenvaluesInc_le_sSup_orthoRayleighSet hH k y⟩
  exact le_antisymm
    (le_csInf ⟨_, y₀, hy₀_lin, rfl⟩ fun _ ⟨y, _, hy⟩ ↦
      hy ▸ exists_eigenvaluesInc_le_sSup_orthoRayleighSet hH k y)
    ((csInf_le hbdd ⟨y₀, hy₀_lin, rfl⟩).trans hy₀_le)

end CourantFischerComplex

/-! ### 2. Maximum Diagonal Bound and Closed Gershgorin Theorem -/

section MaxDiagAndGershgorin

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The largest eigenvalue of a complex Hermitian matrix `H` on a nonempty finite index type is at
least the maximum of the real parts of its diagonal entries. -/
theorem sup'_re_diag_le_maxEigenvalue [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (H i i).re) ≤
      hH.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  hH.sup'_re_diag_le_eigenvaluesInc_last

/-- **Repaired Gershgorin closed-disk theorem**: every eigenvalue `μ` of a square complex matrix `A`
witnessed by a nonzero eigenvector `v` (`A *ᵥ v = μ • v`) lies in some closed Gershgorin disk
`‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖`. -/
theorem eigenvalue_mem_closedGershgorin {A : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (hAv : A *ᵥ v = μ • v) :
    ∃ i : n, ‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  simpa using exists_norm_sub_diag_le_similarity_of_mulVec_eq_smul hv hAv (c := 1)
    fun _ ↦ one_ne_zero

/-- **Repaired Gershgorin closed-disk theorem** in terms of `spectrum ℂ A`. -/
theorem mem_closedGershgorin_of_mem_spectrum {A : Matrix n n ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ A) :
    ∃ i : n, ‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  obtain ⟨v, hv, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact eigenvalue_mem_closedGershgorin hv hAv

end MaxDiagAndGershgorin

end Papers.arxiv_2102_07560
