module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yun Gao, Sui-Chung Ng, "On the rank of Hermitian polynomials and the SOS Conjecture",
arXiv:2112.11655 (v1), https://arxiv.org/abs/2112.11655 (published in Int. Math. Res. Not. IMRN,
https://doi.org/10.1093/imrn/rnac145). Original paper copyright (c) 2021-2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.MvPolynomial.HermitianPolynomial.SOSConjecture
public import Papers.arxiv_2112_11655.OrthogonalRational

/-!
# Generalized SOS Rank-Gap Theorems for Hermitian Polynomials

This module completes the formalization of Yun Gao and Sui-Chung Ng, *"On the rank of Hermitian
polynomials and the SOS Conjecture"* (`arXiv:2112.11655`,
`main.tex`), proving all results on the rank of Hermitian
polynomials multiplied by quadratic Hermitian forms of arbitrary signature:

1. **Threshold invariants (`bihomogeneousSOSBound`, `generalSOSBound`, `nondegenerateSOSBound`)**:
   the quadratic gap-count thresholds $k_0$ and $\kappa_0$ governing Theorem 2.8, Theorem 1.2, and
   Corollary 1.3, together with exact maximality characterizations and the homogenization shift
   identity `generalSOSBound n τ = bihomogeneousSOSBound (n + 1) (τ + 1)`.
2. **Polarized orthogonal rational map bridge
   (`exists_orthogonal_rationalMap_of_isBihomogeneous`)**:
   minimal homogeneous signed-SOS diagonalization and polarization of
   $B(z, \bar z) \|z\|_\star^2$ into an orthogonal rational map
   $F : \mathbb{P}^m \dashrightarrow \mathbb{P}^{R-1}$ with linearly independent components.
3. **Proposition 2.3 (`add_le_hermitianRank_of_isBihomogeneous`,
   `add_le_hermitianRank_mul_canonicalHermitianForm`)**:
   the sharp rank lower bound $R \ge r + s$ for nonzero Hermitian bihomogeneous polynomials
   $B(z, \bar z) \|z\|_{r,s,t}^2$, proved via radical-graph restriction to $t = 0$ followed by
   hyperplane-point orthogonality and holomorphic Green hyperplane restriction.
4. **Theorem 2.8 (`hermitianRank_mul_gap_of_isBihomogeneous`)**:
   the Generalized SOS rank-gap theorem for nonzero Hermitian bihomogeneous polynomials
   $B(z, \bar z) \|z\|_\star^2$ on $\mathbb{C}^n$ for a Hermitian form of arbitrary signature with
   zero-eigenvalue multiplicity
   $\tau = \dim_{\mathbb{C}} \mathrm{rad}(\langle \cdot, \cdot \rangle_\star)$.
5. **Theorem 1.2 (`hermitianRank_mul_gap`)**:
   the main Generalized SOS rank-gap theorem for arbitrary nonzero Hermitian polynomials
   $A(z, \bar z) \|z\|_\star^2$ on $\mathbb{C}^n$, deduced from Theorem 2.8 via rank-preserving
   bihomogeneous homogenization `hermitianHomogenize` on $\mathbb{C}^{n+1}$ (which increments the
   zero-eigenvalue multiplicity from $\tau$ to $\tau + 1$).
6. **Corollary 1.3 (`hermitianRank_mul_gap_of_nondegenerate`, `hermitianRank_mul_normSqPoly_gap`)
   and post-Corollary Remark (`hermitianRank_mul_gap_of_isBihomogeneous_of_nondegenerate`)**:
   the nondegenerate ($\tau = 0$, $n \ge 2$) specialization and its sharp bihomogeneous
   improvement $\kappa n - \kappa(\kappa - 1) \le R \le \kappa n$, plus direct comparison with
   `MvPolynomial.EbenfeltSOSConjecture` (Conjecture 1.1).
7. **Counterexamples and multi-band sharpness witnesses**:
   genuine counterexamples demonstrating that the $B \ne 0$ / $A \ne 0$ hypothesis is essential in
   Theorem 2.8, Theorem 1.2, and Corollary 1.3 (`zero_poly_counterexample_bihomogeneous`,
   `zero_poly_counterexample_general`, `zero_poly_counterexample_nondegenerate`), an indefinite
   degenerate witness (`general_thm_indefinite_degenerate_witness`) for Theorem 1.2, and an
   infinite family of exact rank-$(2n - 1)$ witnesses (`hermitianRank_two_coord_mul_normSqPoly`,
   `bihomogeneous_second_band_witness`) inhabiting the $k = 2$ band.

## Main declarations

* `Papers.arxiv_2112_11655.bihomogeneousSOSBound`,
  `Papers.arxiv_2112_11655.bihomogeneousSOSBound_spec`,
  `Papers.arxiv_2112_11655.generalSOSBound`, `Papers.arxiv_2112_11655.generalSOSBound_spec`,
  `Papers.arxiv_2112_11655.generalSOSBound_eq_bihomogeneousSOSBound_succ`,
  `Papers.arxiv_2112_11655.nondegenerateSOSBound`,
  `Papers.arxiv_2112_11655.nondegenerateSOSBound_spec`,
  `Papers.arxiv_2112_11655.nondegenerateSOSBound_eq_generalSOSBound`.
* `Papers.arxiv_2112_11655.polarized_signedSOS_identity`,
  `Papers.arxiv_2112_11655.exists_orthogonal_rationalMap_of_isBihomogeneous`.
* `Papers.arxiv_2112_11655.add_le_hermitianRank_of_isBihomogeneous`,
  `Papers.arxiv_2112_11655.add_le_hermitianRank_mul_indefiniteHermitianForm`,
  `Papers.arxiv_2112_11655.add_le_hermitianRank_mul_canonicalHermitianForm`.
* `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous`,
  `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous_signature`.
* `Papers.arxiv_2112_11655.hermitianRank_mul_gap`,
  `Papers.arxiv_2112_11655.hermitianRank_mul_gap_signature`.
* `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_nondegenerate`,
  `Papers.arxiv_2112_11655.hermitianRank_mul_normSqPoly_gap`,
  `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous_of_nondegenerate_strong`,
  `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous_of_nondegenerate`,
  `Papers.arxiv_2112_11655.ebenfeltSOSConjecture_partial_confirmation`.
* `Papers.arxiv_2112_11655.zero_poly_counterexample_bihomogeneous`,
  `Papers.arxiv_2112_11655.zero_poly_counterexample_general`,
  `Papers.arxiv_2112_11655.zero_poly_counterexample_nondegenerate`,
  `Papers.arxiv_2112_11655.general_thm_indefinite_degenerate_witness`,
  `Papers.arxiv_2112_11655.hermitianRank_two_coord_mul_normSqPoly`,
  `Papers.arxiv_2112_11655.bihomogeneous_second_band_witness`.

## Source correspondence

* `main.tex`:
  * Conjecture 1.1 (`\label{sos conjecture}`): `MvPolynomial.EbenfeltSOSConjecture` (imported from
    `PaperLib.Analysis.MvPolynomial.HermitianPolynomial.SOSConjecture`) and
    `Papers.arxiv_2112_11655.ebenfeltSOSConjecture_partial_confirmation`.
  * Theorem 1.2 (`\label{general thm}`): `Papers.arxiv_2112_11655.hermitianRank_mul_gap`,
    `Papers.arxiv_2112_11655.hermitianRank_mul_gap_signature`.
  * Corollary 1.3 (`\label{sos cor}`):
    `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_nondegenerate`,
    `Papers.arxiv_2112_11655.hermitianRank_mul_normSqPoly_gap`.
  * Remark after Corollary 1.3 (lines 120–123):
    `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous_of_nondegenerate`,
    `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous_of_nondegenerate_strong`.
  * Equations (2)–(3) (`\label{decomposition}`, `\label{polarized eq}`, lines 146–160):
    `Papers.arxiv_2112_11655.polarized_signedSOS_identity`,
    `Papers.arxiv_2112_11655.exists_orthogonal_rationalMap_of_isBihomogeneous`.
  * Proposition 2.3 (`\label{lower bound}`):
    `Papers.arxiv_2112_11655.add_le_hermitianRank_of_isBihomogeneous`,
    `Papers.arxiv_2112_11655.add_le_hermitianRank_mul_indefiniteHermitianForm`,
    `Papers.arxiv_2112_11655.add_le_hermitianRank_mul_canonicalHermitianForm`.
  * Theorem 2.8 (`\label{homo thm}`):
    `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous`,
    `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous_signature`.
-/

@[expose] public section

namespace Papers.arxiv_2112_11655

open MvPolynomial
open scoped LinearAlgebra.Projectivization

/-! ### 1. Quadratic rank-gap thresholds -/

section Thresholds

/-- Largest natural number `k` satisfying `k ^ 2 + k * (1 + 2 * τ) + 2 + τ ≤ n` (or `0` when
`n < 2 + τ`), giving the band-count threshold for bihomogeneous Hermitian rank-gap bounds in
dimension `n` with radical dimension `τ`. -/
def bihomogeneousSOSBound (n τ : ℕ) : ℕ :=
  Nat.findGreatest (fun k ↦ k ^ 2 + k * (1 + 2 * τ) + 2 + τ ≤ n) n

/-- Unfolding lemma for `Papers.arxiv_2112_11655.bihomogeneousSOSBound`. -/
theorem bihomogeneousSOSBound_def (n τ : ℕ) :
    bihomogeneousSOSBound n τ =
      Nat.findGreatest (fun k ↦ k ^ 2 + k * (1 + 2 * τ) + 2 + τ ≤ n) n := rfl

/-- When `n < 2 + τ`, `bihomogeneousSOSBound n τ = 0`. -/
theorem bihomogeneousSOSBound_eq_zero_of_lt {n τ : ℕ} (h : n < 2 + τ) :
    bihomogeneousSOSBound n τ = 0 :=
  Nat.findGreatest_eq_zero_iff.mpr fun _ _ hk ↦ by nlinarith

/-- Exact maximality characterization of `bihomogeneousSOSBound n τ` whenever `2 + τ ≤ n`. -/
theorem bihomogeneousSOSBound_spec {n τ : ℕ} (h : 2 + τ ≤ n) :
    let k₀ := bihomogeneousSOSBound n τ
    k₀ ^ 2 + k₀ * (1 + 2 * τ) + 2 + τ ≤ n ∧
      ∀ k : ℕ, k ^ 2 + k * (1 + 2 * τ) + 2 + τ ≤ n → k ≤ k₀ := by
  refine ⟨Nat.findGreatest_spec (P := fun k ↦ k ^ 2 + k * (1 + 2 * τ) + 2 + τ ≤ n)
      (m := 0) (Nat.zero_le n) (by simpa using h), fun k hk ↦ ?_⟩
  exact Nat.le_findGreatest (by nlinarith) hk

/-- Membership characterization `k ≤ bihomogeneousSOSBound n τ` when `2 + τ ≤ n`. -/
theorem le_bihomogeneousSOSBound_iff {n τ k : ℕ} (h : 2 + τ ≤ n) :
    k ≤ bihomogeneousSOSBound n τ ↔ k ^ 2 + k * (1 + 2 * τ) + 2 + τ ≤ n := by
  obtain ⟨h₀, hmax⟩ := bihomogeneousSOSBound_spec h
  exact ⟨fun hk ↦ by nlinarith, hmax k⟩

/-- Strict failure above `bihomogeneousSOSBound n τ`: for every `a ≥ bihomogeneousSOSBound n τ`,
`n < (a + 1) ^ 2 + (a + 1) * (1 + 2 * τ) + 2 + τ`. -/
theorem lt_of_bihomogeneousSOSBound_le {n τ a : ℕ} (ha : bihomogeneousSOSBound n τ ≤ a) :
    n < (a + 1) ^ 2 + (a + 1) * (1 + 2 * τ) + 2 + τ := by
  by_contra hle; push Not at hle
  have hmax : a + 1 ≤ bihomogeneousSOSBound n τ :=
    Nat.le_findGreatest (by nlinarith) hle
  omega

/-- Largest natural number `k` satisfying `k ^ 2 + k * (3 + 2 * τ) + 2 + τ ≤ n` (or `0` when
`n < 2 + τ`), giving the band-count threshold for general Hermitian rank-gap bounds in dimension
`n` with radical dimension `τ`. -/
def generalSOSBound (n τ : ℕ) : ℕ :=
  Nat.findGreatest (fun k ↦ k ^ 2 + k * (3 + 2 * τ) + 2 + τ ≤ n) n

/-- Unfolding lemma for `Papers.arxiv_2112_11655.generalSOSBound`. -/
theorem generalSOSBound_def (n τ : ℕ) :
    generalSOSBound n τ =
      Nat.findGreatest (fun k ↦ k ^ 2 + k * (3 + 2 * τ) + 2 + τ ≤ n) n := rfl

/-- When `n < 2 + τ`, `generalSOSBound n τ = 0`. -/
theorem generalSOSBound_eq_zero_of_lt {n τ : ℕ} (h : n < 2 + τ) :
    generalSOSBound n τ = 0 :=
  Nat.findGreatest_eq_zero_iff.mpr fun _ _ hk ↦ by nlinarith

/-- Exact maximality characterization of `generalSOSBound n τ` whenever `2 + τ ≤ n`. -/
theorem generalSOSBound_spec {n τ : ℕ} (h : 2 + τ ≤ n) :
    let k₀ := generalSOSBound n τ
    k₀ ^ 2 + k₀ * (3 + 2 * τ) + 2 + τ ≤ n ∧
      ∀ k : ℕ, k ^ 2 + k * (3 + 2 * τ) + 2 + τ ≤ n → k ≤ k₀ := by
  refine ⟨Nat.findGreatest_spec (P := fun k ↦ k ^ 2 + k * (3 + 2 * τ) + 2 + τ ≤ n)
      (m := 0) (Nat.zero_le n) (by simpa using h), fun k hk ↦ ?_⟩
  exact Nat.le_findGreatest (by nlinarith) hk

private lemma findGreatest_congr_pred {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ k, P k ↔ Q k) : ∀ m, Nat.findGreatest P m = Nat.findGreatest Q m
  | 0 => rfl
  | m + 1 => by
    rw [Nat.findGreatest_succ, Nat.findGreatest_succ, findGreatest_congr_pred hPQ m]
    by_cases h : P (m + 1)
    · rw [ite_eq_left h, ite_eq_left ((hPQ (m + 1)).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hq ↦ h ((hPQ (m + 1)).mpr hq))]

/-- Homogenization shift identity: `generalSOSBound n τ = bihomogeneousSOSBound (n + 1) (τ + 1)`. -/
theorem generalSOSBound_eq_bihomogeneousSOSBound_succ (n τ : ℕ) :
    generalSOSBound n τ = bihomogeneousSOSBound (n + 1) (τ + 1) := by
  rw [generalSOSBound_def, bihomogeneousSOSBound_def, Nat.findGreatest_succ,
    ite_eq_right (show ¬ ((n + 1) ^ 2 + (n + 1) * (1 + 2 * (τ + 1)) + 2 + (τ + 1) ≤ n + 1) by
      nlinarith)]
  exact findGreatest_congr_pred (fun k ↦ ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩) n

/-- Largest natural number `κ` satisfying `(κ + 2) * (κ + 1) ≤ n` (or `0` when `n < 2`), giving
the band-count threshold for nondegenerate Hermitian rank-gap bounds in dimension `n`. -/
def nondegenerateSOSBound (n : ℕ) : ℕ :=
  Nat.findGreatest (fun κ ↦ (κ + 2) * (κ + 1) ≤ n) n

/-- Unfolding lemma for `Papers.arxiv_2112_11655.nondegenerateSOSBound`. -/
theorem nondegenerateSOSBound_def (n : ℕ) :
    nondegenerateSOSBound n = Nat.findGreatest (fun κ ↦ (κ + 2) * (κ + 1) ≤ n) n := rfl

/-- Exact equality `nondegenerateSOSBound n = generalSOSBound n 0`. -/
@[simp, grind =] theorem nondegenerateSOSBound_eq_generalSOSBound (n : ℕ) :
    nondegenerateSOSBound n = generalSOSBound n 0 := by
  rw [nondegenerateSOSBound_def, generalSOSBound_def]
  exact findGreatest_congr_pred (fun κ ↦ ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩) n

/-- Exact maximality characterization of `nondegenerateSOSBound n` for `2 ≤ n`. -/
theorem nondegenerateSOSBound_spec {n : ℕ} (hn : 2 ≤ n) :
    let κ₀ := nondegenerateSOSBound n
    (κ₀ + 2) * (κ₀ + 1) ≤ n ∧ ∀ κ : ℕ, (κ + 2) * (κ + 1) ≤ n → κ ≤ κ₀ := by
  refine ⟨Nat.findGreatest_spec (P := fun κ ↦ (κ + 2) * (κ + 1) ≤ n)
      (m := 0) (Nat.zero_le n) (by simpa using hn), fun κ hκ ↦ ?_⟩
  exact Nat.le_findGreatest (by nlinarith) hκ

/-- Monotonicity comparison `nondegenerateSOSBound n ≤ bihomogeneousSOSBound n 0`. -/
theorem nondegenerateSOSBound_le_bihomogeneousSOSBound_zero (n : ℕ) :
    nondegenerateSOSBound n ≤ bihomogeneousSOSBound n 0 := by
  by_cases hn : 2 ≤ n
  · obtain ⟨hκ₀, _⟩ := nondegenerateSOSBound_spec hn
    exact (bihomogeneousSOSBound_spec (τ := 0) (by omega)).2 _ (by nlinarith)
  · rw [bihomogeneousSOSBound_eq_zero_of_lt (by omega), nondegenerateSOSBound_eq_generalSOSBound,
      generalSOSBound_eq_zero_of_lt (by omega)]

/-- Comparison with Ebenfelt's SOS threshold: for every `n ≥ 1`,
`nondegenerateSOSBound n ≤ ebenfeltSOSBound n`. -/
theorem nondegenerateSOSBound_le_ebenfeltSOSBound {n : ℕ} (hn : 1 ≤ n) :
    nondegenerateSOSBound n ≤ ebenfeltSOSBound n := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨hκ₀, _⟩ := nondegenerateSOSBound_spec hn2
    refine Nat.le_findGreatest (by nlinarith) ?_
    have : nondegenerateSOSBound n * (nondegenerateSOSBound n + 1) < 2 * n := by nlinarith
    omega
  · rw [nondegenerateSOSBound_eq_generalSOSBound, generalSOSBound_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

end Thresholds

/-! ### 2. Polarized identity and orthogonal rational maps from bihomogeneous Hermitian products -/

section PolarizedBridge

/-- If `H` has Hermitian signature `(r, s, t)` with `1 ≤ r + s`, then `hermitianFormPoly H ≠ 0`. -/
theorem hermitianFormPoly_ne_zero_of_hasHermitianSignature {n r s t : ℕ}
    {H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ}
    (hH : H.HasHermitianSignature r s t) (hrs : 1 ≤ r + s) :
    hermitianFormPoly H ≠ 0 := by
  rw [ne_eq, hermitianFormPoly_eq_zero_iff]
  obtain ⟨e, he⟩ := hH
  intro h0
  apply hermitianFormPoly_indefiniteHermitianForm_ne_zero (t := t) hrs
  rw [hermitianFormPoly_eq_zero_iff]
  refine LinearMap.ext fun z ↦ LinearMap.ext fun w ↦ ?_
  have := congrArg (fun f ↦ f (e z) (e w)) h0
  simpa [he z w] using this

/-- Polarized signed-SOS identity: if
`B * hermitianFormPoly H = ∑ i, hermitianSq (hPos i) - ∑ j, hermitianSq (hNeg j)`, then for all
`z w : Fin n → ℂ`, evaluating at `Sum.elim z (star w)` yields
`eval (Sum.elim z (star w)) B * H w z =
  LinearMap.indefiniteHermitianForm p q 0 (F_tilde w) (F_tilde z)`
where `F_tilde u k = Sum.elim (fun i ↦ eval u (hPos i)) (fun j ↦ eval u (hNeg j))
  (finSumFinEquiv.symm k)`. -/
theorem polarized_signedSOS_identity {n p q : ℕ}
    {H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ}
    {B : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    {hPos : Fin p → MvPolynomial (Fin n) ℂ} {hNeg : Fin q → MvPolynomial (Fin n) ℂ}
    (hdecomp : B * hermitianFormPoly H = ∑ i, hermitianSq (hPos i) - ∑ j, hermitianSq (hNeg j))
    (z w : Fin n → ℂ) :
    let F_tilde : (Fin n → ℂ) → (Fin (p + q + 0) → ℂ) := fun u k ↦
      Sum.elim (fun i ↦ eval u (hPos i)) (fun j ↦ eval u (hNeg j)) (finSumFinEquiv.symm k)
    eval (Sum.elim z (star w)) B * H w z =
      LinearMap.indefiniteHermitianForm p q 0 (F_tilde w) (F_tilde z) := by
  intro F_tilde
  have hev := congrArg (eval (Sum.elim z (star w))) hdecomp
  rw [map_mul, eval_hermitianFormPoly, map_sub, map_sum, map_sum] at hev
  rw [hev, LinearMap.indefiniteHermitianForm_apply]
  have hsplit :
      ∑ k : Fin (p + q),
        (if k.val < p then (1 : ℂ) else if k.val < p + q then -1 else 0) *
          star (F_tilde w k) * F_tilde z k =
      ∑ x : Fin p ⊕ Fin q,
        (match x with | Sum.inl _ => (1 : ℂ) | Sum.inr _ => -1) *
          star (Sum.elim (fun i ↦ eval w (hPos i)) (fun j ↦ eval w (hNeg j)) x) *
          Sum.elim (fun i ↦ eval z (hPos i)) (fun j ↦ eval z (hNeg j)) x := by
    rw [← finSumFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases x with
    | inl i =>
      simp [F_tilde, finSumFinEquiv_apply_left]
    | inr j =>
      simp [F_tilde, finSumFinEquiv_apply_right, show ¬ p + j.val < p by omega]
  change ∑ i, eval (Sum.elim z (star w)) (hermitianSq (hPos i)) -
      ∑ j, eval (Sum.elim z (star w)) (hermitianSq (hNeg j)) =
    ∑ k : Fin (p + q),
      (if k.val < p then (1 : ℂ) else if k.val < p + q then -1 else 0) *
        star (F_tilde w k) * F_tilde z k
  rw [hsplit, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_hermitianSq, Sum.elim_inl, Sum.elim_inl]; dsimp only; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_hermitianSq, Sum.elim_inr, Sum.elim_inr]; dsimp only; ring

/-- Orthogonal rational map induced by a bihomogeneous Hermitian product: for any Hermitian form
`H` of signature `(r, s, t)` on `Fin (m + 1) → ℂ` with `1 ≤ r + s` and any nonzero
`(d, d)`-bihomogeneous Hermitian polynomial `B`, letting
`R := hermitianRank (B * hermitianFormPoly H)`, we have `1 ≤ R` and there exist `p q : ℕ` with
`p + q = R`, a Hermitian form `B₂` of signature `(p, q, 0)` on `Fin ((R - 1) + 1) → ℂ`, and a
rational map `F : Papers.arxiv_2112_11655.RationalMap m (R - 1)` of degree `d + 1` with linearly
independent components `LinearIndependent ℂ F.polys` satisfying `F.IsOrthogonal H B₂`. -/
theorem exists_orthogonal_rationalMap_of_isBihomogeneous {m r s t d : ℕ}
    {H : (Fin (m + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (m + 1) → ℂ) →ₗ[ℂ] ℂ}
    (hH : H.HasHermitianSignature r s t) (hrs : 1 ≤ r + s)
    {B : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ}
    (hB_ne : B ≠ 0) (hB_herm : IsHermitianPoly B) (hB_bi : IsBihomogeneous d d B) :
    let R := hermitianRank (B * hermitianFormPoly H)
    1 ≤ R ∧
      ∃ (p q : ℕ)
        (B₂ : (Fin ((R - 1) + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin ((R - 1) + 1) → ℂ) →ₗ[ℂ] ℂ)
        (F : RationalMap m (R - 1)),
        p + q = R ∧
        B₂.HasHermitianSignature p q 0 ∧
        F.deg = d + 1 ∧
        LinearIndependent ℂ F.polys ∧
        F.IsOrthogonal H B₂ := by
  set P := B * hermitianFormPoly H
  set R := hermitianRank P
  have hH_ne : hermitianFormPoly H ≠ 0 :=
    hermitianFormPoly_ne_zero_of_hasHermitianSignature hH hrs
  have hP_ne : P ≠ 0 := mul_ne_zero hB_ne hH_ne
  have hR_pos : 1 ≤ R := hermitianRank_pos_iff.mpr hP_ne
  have hP_herm : IsHermitianPoly P := hB_herm.mul (isHermitianPoly_hermitianFormPoly hH.isSymm)
  have hP_bi : IsBihomogeneous (d + 1) (d + 1) P :=
    hB_bi.mul (isBihomogeneous_hermitianFormPoly H)
  obtain ⟨p, q, hPos, hNeg, hli, hhomPos, hhomNeg, hdecomp, hrank⟩ :=
    hP_herm.exists_homogeneous_signedSOS_decomposition hP_bi
  have hR_eq : p + q = (R - 1) + 1 := by omega
  let idx : Fin ((R - 1) + 1) ≃ Fin p ⊕ Fin q :=
    (finCongr hR_eq.symm).trans finSumFinEquiv.symm
  let polys : Fin ((R - 1) + 1) → MvPolynomial (Fin (m + 1)) ℂ :=
    Sum.elim hPos hNeg ∘ idx
  have hpolys_li : LinearIndependent ℂ polys := hli.comp idx idx.injective
  have hpolys_hom : ∀ k, (polys k).IsHomogeneous (d + 1) := fun k ↦ by
    dsimp [polys]
    cases idx k with
    | inl i => exact hhomPos i
    | inr j => exact hhomNeg j
  have hpolys_ne : ∃ k, polys k ≠ 0 :=
    ⟨0, hpolys_li.ne_zero 0⟩
  let F : RationalMap m (R - 1) :=
    { deg := d + 1
      polys := polys
      homogeneous := hpolys_hom
      ne_zero := hpolys_ne }
  let B₂ := RationalMap.canonicalHermitianForm p q 0 hR_eq
  have hB₂_sig : B₂.HasHermitianSignature p q 0 :=
    RationalMap.hasHermitianSignature_canonicalHermitianForm p q 0 hR_eq
  have hF_orth : F.IsOrthogonal H B₂ := by
    refine RationalMap.isOrthogonal_of_evalVec fun u v huv ↦ ?_
    have hvu : H v u = 0 := hH.isRefl.eq_zero huv
    have hpol := polarized_signedSOS_identity hdecomp u v
    rw [hvu, mul_zero] at hpol
    have hB₂_vu : B₂ (F.evalVec v) (F.evalVec u) = 0 := by
      dsimp only [B₂]
      rw [RationalMap.canonicalHermitianForm_def]
      change LinearMap.indefiniteHermitianForm p q 0
          (F.evalVec v ∘ finCongr hR_eq) (F.evalVec u ∘ finCongr hR_eq) = 0
      have heq_vec (x : Fin (m + 1) → ℂ) :
          (F.evalVec x ∘ finCongr hR_eq : Fin (p + q + 0) → ℂ) =
            fun k ↦ Sum.elim (fun i ↦ eval x (hPos i)) (fun j ↦ eval x (hNeg j))
              (finSumFinEquiv.symm k) := by
        ext k
        simp only [Function.comp_apply, RationalMap.evalVec_apply, F, polys, idx,
          Equiv.trans_apply]
        have hcast : finCongr hR_eq.symm (finCongr hR_eq k) = k :=
          (finCongr hR_eq).symm_apply_apply k
        rw [hcast]
        cases (@finSumFinEquiv p q).symm k <;> rfl
      rw [heq_vec v, heq_vec u]
      exact hpol.symm
    exact hB₂_sig.isRefl.eq_zero hB₂_vu
  exact ⟨hR_pos, p, q, B₂, F, hrank, hB₂_sig, rfl, hpolys_li, hF_orth⟩

end PolarizedBridge

/-! ### 3. Proposition 2.3: sharp rank lower bound `R ≥ r + s` -/

section LowerBound

/-- Radical-graph pullback: for `1 ≤ r + s` and any nonzero polynomial
`B : MvPolynomial (Fin (r + s + t) ⊕ Fin (r + s + t)) ℂ`, there exists a `ℂ`-linear map
`L : (Fin (r + s + 0) → ℂ) →ₗ[ℂ] (Fin (r + s + t) → ℂ)` whose pullback leaves `B` nonzero and
restricts `LinearMap.indefiniteHermitianForm r s t` identically to
`LinearMap.indefiniteHermitianForm r s 0`. -/
private lemma exists_radicalGraph_pullback_ne_zero {r s t : ℕ} (hrs : 1 ≤ r + s)
    {B : MvPolynomial (Fin (r + s + t) ⊕ Fin (r + s + t)) ℂ} (hB_ne : B ≠ 0) :
    ∃ L : (Fin (r + s + 0) → ℂ) →ₗ[ℂ] (Fin (r + s + t) → ℂ),
      pullbackHermitian L B ≠ 0 ∧
      ((LinearMap.indefiniteHermitianForm r s t).comp L).compl₂ L =
        LinearMap.indefiniteHermitianForm r s 0 := by
  have hex_pt : ∃ u : Fin (r + s + t) → ℂ, u ⟨0, by omega⟩ ≠ 0 ∧ evalConj u B ≠ 0 := by
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin (r + s + t) → ℂ, evalConj u₀ B ≠ 0 := by
      by_contra hall; push Not at hall
      exact hB_ne (eq_zero_of_forall_evalConj_eq_zero hall)
    let i₀ : Fin (r + s + t) := ⟨0, by omega⟩
    by_cases hu₀0 : u₀ i₀ ≠ 0
    · exact ⟨u₀, hu₀0, hu₀⟩
    · push Not at hu₀0
      let γ : ℝ → Fin (r + s + t) → ℂ := fun δ ↦ Function.update u₀ i₀ (δ : ℂ)
      have hγ0 : γ 0 = u₀ := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp [γ, hu₀0]
        · simp [γ, Function.update_of_ne hi]
      have hcont_eval : Continuous (fun z : Fin (r + s + t) → ℂ ↦ evalConj z B) := by
        have hcd : ∀ P : MvPolynomial (Fin (r + s + t) ⊕ Fin (r + s + t)) ℂ,
            Continuous (fun z : Fin (r + s + t) → ℂ ↦ evalConj z P) := fun P ↦ by
          induction P using MvPolynomial.induction_on with
          | C c =>
            have hfn : (fun z : Fin (r + s + t) → ℂ ↦ evalConj z (C c)) = fun _ ↦ c := by
              ext z; exact evalConj_C z c
            rw [hfn]; exact continuous_const
          | add P Q hP hQ =>
            have hfn : (fun z : Fin (r + s + t) → ℂ ↦ evalConj z (P + Q)) =
                fun z ↦ evalConj z P + evalConj z Q := by ext z; exact map_add _ P Q
            rw [hfn]; exact hP.add hQ
          | mul_X P s hP =>
            cases s with
            | inl j =>
              have hfn : (fun z : Fin (r + s + t) → ℂ ↦ evalConj z (P * X (Sum.inl j))) =
                  fun z ↦ evalConj z P * z j := by ext z; simp
              rw [hfn]; exact hP.mul (continuous_apply j)
            | inr j =>
              have hfn : (fun z : Fin (r + s + t) → ℂ ↦ evalConj z (P * X (Sum.inr j))) =
                  fun z ↦ evalConj z P * star (z j) := by ext z; simp
              rw [hfn]; exact hP.mul (continuous_star.comp (continuous_apply j))
        exact hcd B
      have hγ_cont : Continuous γ := continuous_pi fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; simpa [γ] using Complex.continuous_ofReal
        · simpa [γ, Function.update_of_ne hj] using continuous_const
      have hopen : IsOpen {δ : ℝ | evalConj (γ δ) B ≠ 0} :=
        isOpen_ne.preimage (hcont_eval.comp hγ_cont)
      have h0_mem : (0 : ℝ) ∈ {δ : ℝ | evalConj (γ δ) B ≠ 0} := by
        simpa [hγ0] using hu₀
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
      have hhalf_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith
      refine ⟨γ (ε / 2), ?_, hε_sub hhalf_mem⟩
      change Function.update u₀ i₀ ((ε / 2 : ℝ) : ℂ) i₀ ≠ 0
      rw [Function.update_self, ne_eq, Complex.ofReal_eq_zero]
      linarith
  obtain ⟨u₁, hu₁0, hu₁B⟩ := hex_pt
  let j₀ : Fin (r + s + 0) := ⟨0, by omega⟩
  let L : (Fin (r + s + 0) → ℂ) →ₗ[ℂ] (Fin (r + s + t) → ℂ) :=
    { toFun := fun x i ↦
        if h : i.val < r + s then x ⟨i.val, h⟩
        else (x j₀ / u₁ ⟨0, by omega⟩) * u₁ i
      map_add' := fun x y ↦ by
        ext i; simp only [Pi.add_apply]; split_ifs with h
        · rfl
        · ring
      map_smul' := fun c x ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs with h
        · rfl
        · ring }
  let x₁ : Fin (r + s + 0) → ℂ := fun k ↦ u₁ ⟨k.val, by omega⟩
  have hLx₁ : L x₁ = u₁ := by
    ext i; dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · rfl
    · dsimp only [x₁, j₀]; rw [div_self hu₁0, one_mul]
  refine ⟨L, fun h0 ↦ hu₁B ?_, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  · have := congrArg (evalConj x₁) h0
    rwa [evalConj_pullbackHermitian, hLx₁, map_zero] at this
  · change LinearMap.indefiniteHermitianForm r s t (L x) (L y) =
      LinearMap.indefiniteHermitianForm r s 0 x y
    rw [LinearMap.indefiniteHermitianForm_apply, LinearMap.indefiniteHermitianForm_apply,
      Fin.sum_univ_add]
    have htail : ∑ k : Fin t,
        (if (Fin.natAdd (r + s) k).val < r then (1 : ℂ)
         else if (Fin.natAdd (r + s) k).val < r + s then -1 else 0) *
          star (L x (Fin.natAdd (r + s) k)) * L y (Fin.natAdd (r + s) k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right (show ¬ (Fin.natAdd (r + s) k).val < r by simp; omega),
          ite_eq_right (show ¬ (Fin.natAdd (r + s) k).val < r + s by simp),
          zero_mul, zero_mul]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.val < r + s := k.isLt
    have hLx : L x (Fin.castAdd t k) = x ⟨k.val, hk⟩ := by simp [L, hk]
    have hLy : L y (Fin.castAdd t k) = y ⟨k.val, hk⟩ := by simp [L, hk]
    rw [Fin.val_castAdd, hLx, hLy]; rfl

/-- Generic hyperplane span bound when `N < m`: for `F : RationalMap m N` with `N < m` and
`LinearIndependent ℂ F.polys`, `N ≤ F.genericSpanProjDim (m - 1)`. -/
private lemma le_genericSpanProjDim_pred_of_lt {m N : ℕ} (hNm : N < m)
    (F : RationalMap m N) (hli : LinearIndependent ℂ F.polys) :
    N ≤ F.genericSpanProjDim (m - 1) := by
  have hspan_fin : N + 1 ≤ Projectivization.spanFinrank (F.toFun '' F.dom) := by
    rw [← F.spanFinrank_def, F.spanFinrank_eq_of_linearIndependent hli]
  obtain ⟨_, hgen⟩ := Projectivization.hyperplane_restriction_holomorphic (by omega : 1 ≤ m)
    F.isOpen_dom F.isPreconnected_dom F.mdifferentiableOn_toFun hspan_fin
  let lastRow (g : GL (Fin (m + 1)) ℂ) : Fin (m + 1) → ℂ := fun j ↦ g⁻¹.1 (Fin.last m) j
  have hlast_ne (g : GL (Fin (m + 1)) ℂ) : lastRow g ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hmul : (g⁻¹.1 * g.1) (Fin.last m) (Fin.last m) = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [show g⁻¹.1 (Fin.last m) j = 0 from congrFun h0 j, zero_mul]
    have hone : (g⁻¹.1 * g.1) (Fin.last m) (Fin.last m) = 1 := by
      rw [Units.inv_mul, Matrix.one_apply_eq]
    exact hmul.symm.trans hone
  let π (g : GL (Fin (m + 1)) ℂ) : ℙ ℂ (Fin (m + 1) → ℂ) :=
    Projectivization.mk ℂ (lastRow g) (hlast_ne g)
  have hsub_eq (g : GL (Fin (m + 1)) ℂ) :
      Projectivization.glSubspace m (m - 1) g = Projectivization.hyperplane (π g).rep := by
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (lastRow g) (hlast_ne g)
    rw [← hc, Units.smul_def, Projectivization.hyperplane_smul (Units.ne_zero c)]
    apply Projectivization.Subspace.submodule.injective
    refine _root_.Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Projectivization.submodule_glSubspace, _root_.Submodule.map_le_iff_le_comap,
        _root_.Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, _root_.Submodule.mem_comap, Projectivization.submodule_hyperplane,
        LinearMap.mem_ker]
      simp only [Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul]
      change ∑ k : Fin (m + 1), g⁻¹.1 (Fin.last m) k * (g.1.mulVec (Pi.single i 1)) k = 0
      simp_rw [show ∀ k : Fin (m + 1), (g.1.mulVec (Pi.single i 1)) k = g.1 k i from fun k ↦ by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]]
      rw [← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply_ne (fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega)]
    · rw [Projectivization.finrank_submodule_glSubspace _ (by omega : m - 1 ≤ m),
        Projectivization.finrank_submodule_hyperplane (hlast_ne g)]; omega
  have hπ_open : IsOpenMap π := fun W hW ↦ by
    rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage, Metric.isOpen_iff]
    rintro ⟨v₀, hv₀⟩ ⟨g₀, hg₀W, hg₀_eq⟩
    rw [Projectivization.mk'_eq_mk] at hg₀_eq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ (hlast_ne g₀) hv₀).mp hg₀_eq
    let u₀ := lastRow g₀
    obtain ⟨j₀, hj₀_raw⟩ := Function.ne_iff.mp (hlast_ne g₀)
    have hj₀ : u₀ j₀ ≠ 0 := hj₀_raw
    have hv₀j₀ : v₀ j₀ ≠ 0 := fun h0 ↦ hj₀ <| by
      have hcj := congrFun hc j₀; simp [h0] at hcj; exact hcj.symm
    have hc_eq : (c : ℂ) = u₀ j₀ / v₀ j₀ :=
      eq_div_of_mul_eq hv₀j₀ (by simpa [Units.smul_def] using congrFun hc j₀)
    let M (v : Fin (m + 1) → ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun k j ↦ if k = Fin.last m then (u₀ j₀ / v j₀) * v j else g₀⁻¹.1 k j
    have hMv₀ : M v₀ = g₀⁻¹.1 := by
      ext k j; simp only [M, Matrix.of_apply]; split_ifs with hk
      · subst hk
        have hcj := congrFun hc j
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hc_eq] at hcj
        exact hcj
      · rfl
    have hM_cont : ContinuousOn M {v | v j₀ ≠ 0} :=
      continuousOn_pi.mpr fun k ↦ continuousOn_pi.mpr fun j ↦ by
        by_cases hk : k = Fin.last m
        · subst hk
          have h1 : ContinuousOn (fun v : Fin (m + 1) → ℂ ↦ (u₀ j₀ / v j₀) * v j)
              {v | v j₀ ≠ 0} :=
            (continuousOn_const.div (continuous_apply j₀).continuousOn (fun _ hv ↦ hv)).mul
              (continuous_apply j).continuousOn
          simpa [M] using h1
        · simpa [M, hk] using continuousOn_const
    let Ω : Set (Fin (m + 1) → ℂ) := {v | v j₀ ≠ 0 ∧ (M v).det ≠ 0}
    have hΩ_open : IsOpen Ω :=
      (continuous_id.matrix_det.comp_continuousOn hM_cont).isOpen_inter_preimage
        (isOpen_ne.preimage (continuous_apply j₀)) isOpen_ne
    let liftGL (v : Ω) : GL (Fin (m + 1)) ℂ :=
      (⟨M v.1, (M v.1)⁻¹, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr v.2.2),
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr v.2.2)⟩ : GL (Fin (m + 1)) ℂ)⁻¹
    have hM_sub : Continuous (fun v : Ω ↦ M v.1) :=
      (hM_cont.mono fun _ (hv : _ ∈ Ω) ↦ hv.1).comp_continuous continuous_subtype_val (·.2)
    have hlift_cont : Continuous liftGL := continuous_inv.comp <| Units.continuous_iff.mpr
      ⟨hM_sub, by
        change Continuous (fun v : Ω ↦ (M v.1)⁻¹)
        rw [show (fun v : Ω ↦ (M v.1)⁻¹) = fun v ↦ ((M v.1).det)⁻¹ • (M v.1).adjugate by
          ext v i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']]
        exact ((continuous_id.matrix_det.comp hM_sub).inv₀ (·.2.2)).smul
          (continuous_id.matrix_adjugate.comp hM_sub)⟩
    have hv₀Ω : v₀ ∈ Ω := ⟨hv₀j₀, hMv₀ ▸ ((Matrix.isUnit_iff_isUnit_det _).mp g₀⁻¹.isUnit).ne_zero⟩
    have hlift_v₀ : liftGL ⟨v₀, hv₀Ω⟩ = g₀ :=
      inv_injective (Units.ext (by change M v₀ = g₀⁻¹.1; exact hMv₀))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      (hΩ_open.isOpenEmbedding_subtypeVal.isOpenMap _ (hW.preimage hlift_cont)) v₀
      ⟨⟨v₀, hv₀Ω⟩, by simp [hlift_v₀, hg₀W], rfl⟩
    refine ⟨ε, hε, fun w hw ↦ ?_⟩
    obtain ⟨⟨v, hvΩ⟩, hvW, hvw⟩ := hball (by simpa [Subtype.dist_eq] using hw)
    refine ⟨liftGL ⟨v, hvΩ⟩, hvW, ?_⟩
    rw [Projectivization.mk'_eq_mk]
    refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ w.2).mpr
      ⟨Units.mk0 (u₀ j₀ / v j₀) (div_ne_zero hj₀ hvΩ.1), ?_⟩
    ext j
    have hl : lastRow (liftGL ⟨v, hvΩ⟩) j = (u₀ j₀ / v j₀) * v j := by
      change M v (Fin.last m) j = _; simp [M]
    have hvw' : v = w.1 := hvw
    rw [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0, hl, ← hvw']
  rw [RationalMap.genericSpanProjDim_def]
  refine le_csSup ?_ (dense_iff_inter_open.mpr fun V hV ⟨⟨g₀, hg₀_ne⟩, hg₀V⟩ ↦ ?_)
  · refine ⟨N, fun d hd ↦ ?_⟩
    have : Nonempty {g : GL (Fin (m + 1)) ℂ |
        ((Projectivization.glSubspace m (m - 1) g : Set _) ∩ F.dom).Nonempty} :=
      let ⟨g, hg⟩ := (F.dense_glSubspace_inter_dom_nonempty (m - 1)).nonempty; ⟨⟨g, hg⟩⟩
    obtain ⟨g, hg⟩ := hd.nonempty
    have hle := Projectivization.spanFinrank_le_finrank
      (F.toFun '' ((Projectivization.glSubspace m (m - 1) g.1 : Set _) ∩ F.dom))
    rw [Module.finrank_fin_fun] at hle
    have hg' : d ≤ _ := hg
    rw [Projectivization.spanProjDim_def, Projectivization.projDim_def,
      ← Projectivization.spanFinrank_def] at hg'; omega
  · rw [isOpen_induced_iff] at hV; obtain ⟨W_g, hWg_open, rfl⟩ := hV
    let W' := W_g ∩ {g | ((Projectivization.glSubspace m (m - 1) g : Set _) ∩ F.dom).Nonempty}
    obtain ⟨_, ⟨g₁, ⟨hg₁W, hg₁_ne⟩, rfl⟩, _, hrank⟩ := hgen (π '' W')
      (hπ_open W' (hWg_open.inter (F.isOpen_glSubspace_inter_dom_nonempty (m - 1))))
      ⟨π g₀, ⟨g₀, ⟨hg₀V, hg₀_ne⟩, rfl⟩, by
        change ((Projectivization.hyperplane (π g₀).rep : Set _) ∩ F.dom).Nonempty
        rwa [← hsub_eq g₀]⟩
    rw [← hsub_eq g₁, Nat.macaulayLowerDual_eq_self_of_lt hNm] at hrank
    exact ⟨⟨g₁, hg₁_ne⟩, hg₁W, (Projectivization.le_spanProjDim_iff (hg₁_ne.image F.toFun) _).mpr
      hrank⟩

/-- For any Hermitian form `H` of signature `(r, s, t)` on `Fin n → ℂ` and any nonzero Hermitian
`(j, k)`-bihomogeneous polynomial `B : MvPolynomial (Fin n ⊕ Fin n) ℂ`, the Hermitian rank of
`B * hermitianFormPoly H` satisfies `r + s ≤ hermitianRank (B * hermitianFormPoly H)`. -/
theorem add_le_hermitianRank_of_isBihomogeneous {n r s t j k : ℕ}
    {H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ}
    (hH : H.HasHermitianSignature r s t)
    {B : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hB_ne : B ≠ 0) (hB_herm : IsHermitianPoly B) (hB_bi : IsBihomogeneous j k B) :
    r + s ≤ hermitianRank (B * hermitianFormPoly H) := by
  rcases eq_or_ne (r + s) 0 with hrs0 | hrs_ne
  · omega
  rcases eq_or_ne (r + s) 1 with hrs1 | hrs_ge2
  · have hH_ne : hermitianFormPoly H ≠ 0 :=
      hermitianFormPoly_ne_zero_of_hasHermitianSignature hH (by omega)
    have hP_ne : B * hermitianFormPoly H ≠ 0 := mul_ne_zero hB_ne hH_ne
    have hpos : 1 ≤ hermitianRank (B * hermitianFormPoly H) := hermitianRank_pos_iff.mpr hP_ne
    omega
  have hrs2 : 2 ≤ r + s := by omega
  have hjk : j = k := hB_herm.eq_of_isBihomogeneous hB_ne hB_bi
  subst hjk
  obtain ⟨e, he⟩ := hH
  let B_e := pullbackHermitian e.toLinearMap B
  have hBe_ne : B_e ≠ 0 := fun h0 ↦ hB_ne <| by
    have hrk := hermitianRank_pullbackHermitian_eq_of_equiv e B
    rw [show pullbackHermitian e.toLinearMap B = B_e from rfl, h0, hermitianRank_zero,
      eq_comm, hermitianRank_eq_zero_iff] at hrk
    exact hrk
  have he_form : ((H.comp e.toLinearMap).compl₂ e.toLinearMap) =
      LinearMap.indefiniteHermitianForm r s t :=
    LinearMap.ext fun z ↦ LinearMap.ext fun w ↦ he z w
  have hrk_e : hermitianRank (B_e * hermitianFormPoly (LinearMap.indefiniteHermitianForm r s t)) =
      hermitianRank (B * hermitianFormPoly H) := by
    rw [← he_form, ← pullbackHermitian_hermitianFormPoly, ← map_mul]
    exact hermitianRank_pullbackHermitian_eq_of_equiv e (B * hermitianFormPoly H)
  rw [← hrk_e]
  obtain ⟨L, hBL_ne, hL_form⟩ :=
    exists_radicalGraph_pullback_ne_zero (t := t) (by omega : 1 ≤ r + s) hBe_ne
  let B₀ := pullbackHermitian L B_e
  have hrk_L : hermitianRank (B₀ * hermitianFormPoly (LinearMap.indefiniteHermitianForm r s 0)) ≤
      hermitianRank (B_e * hermitianFormPoly (LinearMap.indefiniteHermitianForm r s t)) := by
    rw [← hL_form, ← pullbackHermitian_hermitianFormPoly, ← map_mul]
    exact hermitianRank_pullbackHermitian_le L _
  refine le_trans ?_ hrk_L
  have hB₀_herm : IsHermitianPoly B₀ :=
    isHermitianPoly_pullbackHermitian L (isHermitianPoly_pullbackHermitian e.toLinearMap hB_herm)
  have hB₀_bi : IsBihomogeneous j j B₀ :=
    isBihomogeneous_pullbackHermitian L (isBihomogeneous_pullbackHermitian e.toLinearMap hB_bi)
  let m : ℕ := r + s - 1
  have hm1 : 1 ≤ m := by omega
  have hm_eq : r + s + 0 = m + 1 := by omega
  let e_m : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (r + s + 0) → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (finCongr hm_eq)
  let H₀ := ((LinearMap.indefiniteHermitianForm r s 0).comp e_m.toLinearMap).compl₂ e_m.toLinearMap
  have hH₀_sig : H₀.HasHermitianSignature r s 0 :=
    (LinearMap.hasHermitianSignature_compl₁₂_equiv_iff e_m r s 0).mpr
      (LinearMap.hasHermitianSignature_indefiniteHermitianForm r s 0)
  let B₁ := pullbackHermitian e_m.toLinearMap B₀
  have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ hBL_ne <| by
    have hrk := hermitianRank_pullbackHermitian_eq_of_equiv e_m B₀
    rw [show pullbackHermitian e_m.toLinearMap B₀ = B₁ from rfl, h0, hermitianRank_zero,
      eq_comm, hermitianRank_eq_zero_iff] at hrk
    exact hrk
  have hB₁_herm : IsHermitianPoly B₁ := isHermitianPoly_pullbackHermitian e_m.toLinearMap hB₀_herm
  have hB₁_bi : IsBihomogeneous j j B₁ :=
    isBihomogeneous_pullbackHermitian e_m.toLinearMap hB₀_bi
  have hrk_m : hermitianRank (B₁ * hermitianFormPoly H₀) =
      hermitianRank (B₀ * hermitianFormPoly (LinearMap.indefiniteHermitianForm r s 0)) := by
    rw [show hermitianFormPoly H₀ =
      pullbackHermitian e_m.toLinearMap
        (hermitianFormPoly (LinearMap.indefiniteHermitianForm r s 0)) from
      (pullbackHermitian_hermitianFormPoly e_m.toLinearMap _).symm, ← map_mul]
    exact hermitianRank_pullbackHermitian_eq_of_equiv e_m _
  rw [← hrk_m]
  set R := hermitianRank (B₁ * hermitianFormPoly H₀)
  obtain ⟨hR1, p, q, B₂, F, _, hB₂_sig, _, hF_li, hF_orth⟩ :=
    exists_orthogonal_rationalMap_of_isBihomogeneous hH₀_sig (by omega) hB₁_ne hB₁_herm hB₁_bi
  have hortho_bound := F.genericSpanProjDim_add_two_le hH₀_sig hB₂_sig hF_orth
    (m₁ := m - 1) (m₂ := 0) (by omega)
  by_contra hlt; push Not at hlt
  have hRm : R - 1 < m := by omega
  have hmacaulay := le_genericSpanProjDim_pred_of_lt hRm F hF_li
  omega

/-- For any nonzero Hermitian `(j, k)`-bihomogeneous polynomial
`B : MvPolynomial (Fin (r + s + t) ⊕ Fin (r + s + t)) ℂ`, the Hermitian rank of
`B * hermitianFormPoly (LinearMap.indefiniteHermitianForm r s t)` is at least `r + s`. -/
theorem add_le_hermitianRank_mul_indefiniteHermitianForm {r s t j k : ℕ}
    {B : MvPolynomial (Fin (r + s + t) ⊕ Fin (r + s + t)) ℂ}
    (hB_ne : B ≠ 0) (hB_herm : IsHermitianPoly B) (hB_bi : IsBihomogeneous j k B) :
    r + s ≤
      hermitianRank (B * hermitianFormPoly (LinearMap.indefiniteHermitianForm r s t)) :=
  add_le_hermitianRank_of_isBihomogeneous
    (LinearMap.hasHermitianSignature_indefiniteHermitianForm r s t) hB_ne hB_herm hB_bi

/-- For `h : r + s + t = n + 1` and any nonzero Hermitian `(j, k)`-bihomogeneous polynomial
`B : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ`, the Hermitian rank of the product with
`Papers.arxiv_2112_11655.RationalMap.canonicalHermitianForm r s t h` is at least `r + s`. -/
theorem add_le_hermitianRank_mul_canonicalHermitianForm {n r s t j k : ℕ}
    (h : r + s + t = n + 1)
    {B : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hB_ne : B ≠ 0) (hB_herm : IsHermitianPoly B) (hB_bi : IsBihomogeneous j k B) :
    r + s ≤ hermitianRank
      (B * hermitianFormPoly (RationalMap.canonicalHermitianForm r s t h)) :=
  add_le_hermitianRank_of_isBihomogeneous
    (RationalMap.hasHermitianSignature_canonicalHermitianForm r s t h)
    hB_ne hB_herm hB_bi

end LowerBound

/-! ### 4. Theorem 2.8: bihomogeneous Generalized SOS rank-gap theorem -/

section BihomogeneousGapTheorem

/-- Complement-of-gaps arithmetic bound: if `n - τ ≤ R`, `1 ≤ R`, and for every `a : ℕ` the value
`R - 1` avoids the interval `[(a + 1) * (n + τ), (a + 2) * (n - 1 - a - τ) - 2]`, then letting
`k₀ := bihomogeneousSOSBound n τ`, either `(k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R` or there exists
`k` with `1 ≤ k ≤ k₀` such that `k * n - k * (k - 1 + τ) ≤ R ≤ k * n + k * τ`. -/
private lemma bihomogeneous_complement_of_gaps {n τ R : ℕ}
    (hR_lo : n - τ ≤ R) (hR_pos : 1 ≤ R)
    (havoid : ∀ a : ℕ,
      ¬ ((a + 1) * (n + τ) ≤ R - 1 ∧ R - 1 ≤ (a + 2) * (n - 1 - a - τ) - 2)) :
    let k₀ := bihomogeneousSOSBound n τ
    (k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ k * n - k * (k - 1 + τ) ≤ R ∧ R ≤ k * n + k * τ := by
  set k₀ := bihomogeneousSOSBound n τ
  rcases eq_or_ne k₀ 0 with hk₀0 | hk₀_pos
  · left
    rw [hk₀0]
    omega
  have hk₀1 : 1 ≤ k₀ := Nat.pos_of_ne_zero hk₀_pos
  have hn_2τ : 2 + τ ≤ n := by
    by_contra hlt
    exact hk₀_pos (bihomogeneousSOSBound_eq_zero_of_lt (by omega))
  obtain ⟨hk₀_ineq, _⟩ := bihomogeneousSOSBound_spec hn_2τ
  have htop_lo : (k₀ + 1) * (k₀ + τ) ≤ (k₀ + 1) * n := by
    have : k₀ + τ ≤ n := by nlinarith
    exact Nat.mul_le_mul_left (k₀ + 1) this
  by_cases htop : (k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R
  · exact Or.inl htop
  right
  push Not at htop
  -- Let `k` be the smallest `j ∈ [1, k₀]` such that `R < (j + 1) * n - (j + 1) * (j + τ)`.
  -- We prove by induction on `m ≤ k₀`: if `R < (m + 1) * n - (m + 1) * (m + τ)`, then some
  -- `1 ≤ k ≤ m` satisfies the band inequality.
  suffices hind : ∀ m : ℕ, m ≤ k₀ → R < (m + 1) * n - (m + 1) * (m + τ) →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ k * n - k * (k - 1 + τ) ≤ R ∧ R ≤ k * n + k * τ by
    exact hind k₀ le_rfl htop
  intro m
  induction m with
  | zero =>
    intro _ hlt0
    omega
  | succ m ih =>
    intro hm_le hlt_succ
    have hm_ineq : (m + 1) ^ 2 + (m + 1) * (1 + 2 * τ) + 2 + τ ≤ n := by nlinarith
    have hgap_m := havoid m
    have hsub_ge2 : m + 1 + τ + 2 ≤ n := by nlinarith
    have hhi_eq : (m + 2) * (n - 1 - m - τ) = (m + 2) * n - (m + 2) * (m + 1 + τ) := by
      rw [show n - 1 - m - τ = n - (m + 1 + τ) by omega, Nat.mul_sub]
    have hmul2 : 2 ≤ (m + 2) * (n - 1 - m - τ) := by
      have : 2 ≤ n - 1 - m - τ := by omega
      nlinarith
    have hR_le_hi : R - 1 ≤ (m + 2) * (n - 1 - m - τ) - 2 := by
      have hlt' : R < (m + 2) * n - (m + 2) * (m + 1 + τ) := by
        simpa [Nat.add_assoc] using hlt_succ
      omega
    have hR_lt_lo : R - 1 < (m + 1) * (n + τ) := by
      by_contra hge; push Not at hge
      exact hgap_m ⟨hge, hR_le_hi⟩
    have hR_ub : R ≤ (m + 1) * n + (m + 1) * τ := by
      have : R ≤ (m + 1) * (n + τ) := by omega
      nlinarith
    by_cases hR_lb : (m + 1) * n - (m + 1) * (m + τ) ≤ R
    · exact ⟨m + 1, by omega, le_rfl, by simpa using hR_lb, hR_ub⟩
    · push Not at hR_lb
      obtain ⟨k, hk1, hkm, hk_lo, hk_hi⟩ := ih (by omega) hR_lb
      exact ⟨k, hk1, by omega, hk_lo, hk_hi⟩

/-- Bihomogeneous Hermitian rank-gap theorem: let `H` be a Hermitian form (`H.IsSymm`) on
`Fin n → ℂ`, let `τ := Module.finrank ℂ (TauCeti.leftRadical H)` be its radical dimension, and let
`k₀ := bihomogeneousSOSBound n τ`. For any nonzero Hermitian `(j, k)`-bihomogeneous polynomial
`B : MvPolynomial (Fin n ⊕ Fin n) ℂ`, letting `R := hermitianRank (B * hermitianFormPoly H)`,
either `(k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R`, or there exists `k` with `1 ≤ k ≤ k₀` such that
`k * n - k * (k - 1 + τ) ≤ R ≤ k * n + k * τ`. -/
theorem hermitianRank_mul_gap_of_isBihomogeneous {n j k : ℕ}
    (H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) (hH : H.IsSymm)
    {B : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hB_ne : B ≠ 0) (hB_herm : IsHermitianPoly B) (hB_bi : IsBihomogeneous j k B) :
    let τ := Module.finrank ℂ (TauCeti.leftRadical H)
    let k₀ := bihomogeneousSOSBound n τ
    let R := hermitianRank (B * hermitianFormPoly H)
    (k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ k * n - k * (k - 1 + τ) ≤ R ∧ R ≤ k * n + k * τ := by
  intro τ k₀ R
  obtain ⟨ρ, σ, τ₀, e, he⟩ := hH.exists_hasHermitianSignature
  have hH_sig : H.HasHermitianSignature ρ σ τ₀ := ⟨e, he⟩
  have hτ_eq : τ₀ = τ := hH_sig.finrank_leftRadical_eq.symm
  have hn_sum : ρ + σ + τ = n := by
    have hfin := hH_sig.finrank_eq
    rw [Module.finrank_fin_fun] at hfin; omega
  have hR_lo_rs : ρ + σ ≤ R :=
    add_le_hermitianRank_of_isBihomogeneous hH_sig hB_ne hB_herm hB_bi
  have hR_lo : n - τ ≤ R := by omega
  rcases eq_or_ne k₀ 0 with hk₀0 | hk₀_pos
  · left
    rw [hk₀0]
    omega
  have hk₀1 : 1 ≤ k₀ := Nat.pos_of_ne_zero hk₀_pos
  have hn_2τ : 2 + τ ≤ n := by
    by_contra hlt
    exact hk₀_pos (bihomogeneousSOSBound_eq_zero_of_lt (by omega))
  obtain ⟨hk₀_ineq, _⟩ := bihomogeneousSOSBound_spec hn_2τ
  have hn4 : 4 ≤ n := by nlinarith
  have hjk : j = k := hB_herm.eq_of_isBihomogeneous hB_ne hB_bi
  subst hjk
  let m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hm_eq : n = m + 1 := by omega
  let e_m : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (finCongr hm_eq)
  let H_m := ((H.comp e_m.toLinearMap).compl₂ e_m.toLinearMap)
  have hHm_sig : H_m.HasHermitianSignature ρ σ τ := by
    rw [← hτ_eq]
    exact (LinearMap.hasHermitianSignature_compl₁₂_equiv_iff e_m ρ σ τ₀).mpr hH_sig
  let B_m := pullbackHermitian e_m.toLinearMap B
  have hBm_ne : B_m ≠ 0 := fun h0 ↦ hB_ne <| by
    have hrk := hermitianRank_pullbackHermitian_eq_of_equiv e_m B
    rw [show pullbackHermitian e_m.toLinearMap B = B_m from rfl, h0, hermitianRank_zero,
      eq_comm, hermitianRank_eq_zero_iff] at hrk
    exact hrk
  have hBm_herm : IsHermitianPoly B_m := isHermitianPoly_pullbackHermitian e_m.toLinearMap hB_herm
  have hBm_bi : IsBihomogeneous j j B_m := isBihomogeneous_pullbackHermitian e_m.toLinearMap hB_bi
  have hrk_m : hermitianRank (B_m * hermitianFormPoly H_m) = R := by
    rw [show hermitianFormPoly H_m = pullbackHermitian e_m.toLinearMap (hermitianFormPoly H) from
      (pullbackHermitian_hermitianFormPoly e_m.toLinearMap H).symm, ← map_mul]
    exact hermitianRank_pullbackHermitian_eq_of_equiv e_m (B * hermitianFormPoly H)
  obtain ⟨hR1_m, p, q, B₂, F, _, hB₂_sig, _, hF_li, hF_orth⟩ :=
    exists_orthogonal_rationalMap_of_isBihomogeneous hHm_sig (by omega : 1 ≤ ρ + σ)
      hBm_ne hBm_herm hBm_bi
  refine bihomogeneous_complement_of_gaps hR_lo (by omega) fun a ⟨hlo, hhi⟩ ↦ ?_
  have hlo' : (a + 1) * (m + τ + 1) ≤ hermitianRank (B_m * hermitianFormPoly H_m) - 1 := by
    rw [hrk_m, show m + τ + 1 = n + τ by omega]; exact hlo
  have hhi' : hermitianRank (B_m * hermitianFormPoly H_m) - 1 ≤ (a + 2) * (m - a - τ) - 2 := by
    rw [hrk_m, show m - a - τ = n - 1 - a - τ by omega]; exact hhi
  exact F.not_linearIndependent_of_isOrthogonal hHm_sig hB₂_sig hF_orth hlo' hhi' hF_li

/-- Bihomogeneous Hermitian rank-gap theorem for a Hermitian form `H` on `Fin n → ℂ` of signature
`(ρ, σ, τ)`: for any nonzero Hermitian `(j, k)`-bihomogeneous polynomial
`B : MvPolynomial (Fin n ⊕ Fin n) ℂ`, letting `k₀ := bihomogeneousSOSBound n τ` and
`R := hermitianRank (B * hermitianFormPoly H)`, either `(k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R`,
or there exists `k` with `1 ≤ k ≤ k₀` such that `k * n - k * (k - 1 + τ) ≤ R ≤ k * n + k * τ`. -/
theorem hermitianRank_mul_gap_of_isBihomogeneous_signature {n ρ σ τ j k : ℕ}
    {H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ}
    (hH : H.HasHermitianSignature ρ σ τ)
    {B : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hB_ne : B ≠ 0) (hB_herm : IsHermitianPoly B) (hB_bi : IsBihomogeneous j k B) :
    let k₀ := bihomogeneousSOSBound n τ
    let R := hermitianRank (B * hermitianFormPoly H)
    (k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ k * n - k * (k - 1 + τ) ≤ R ∧ R ≤ k * n + k * τ := by
  have h := hermitianRank_mul_gap_of_isBihomogeneous H hH.isSymm hB_ne hB_herm hB_bi
  rwa [hH.finrank_leftRadical_eq] at h

end BihomogeneousGapTheorem

/-! ### 5. Theorem 1.2: main Generalized SOS rank-gap theorem for arbitrary Hermitian polynomials -/

section GeneralGapTheorem

private lemma bidegree_le_totalDegree {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    {s : (Fin n ⊕ Fin n) →₀ ℕ} (hs : s ∈ P.support) :
    holoDeg s ≤ P.totalDegree ∧ antiHoloDeg s ≤ P.totalDegree := by
  have hdeg : s.degree ≤ P.totalDegree := Finset.le_sup hs
  have hsum := holoDeg_add_antiHoloDeg s
  omega

/-- General Hermitian rank-gap theorem: let `H` be a Hermitian form (`H.IsSymm`) on `Fin n → ℂ`,
let `τ := Module.finrank ℂ (TauCeti.leftRadical H)` be its radical dimension, and let
`k₀ := generalSOSBound n τ`. For any nonzero Hermitian polynomial
`A : MvPolynomial (Fin n ⊕ Fin n) ℂ`, letting `R := hermitianRank (A * hermitianFormPoly H)`,
either `(k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R`, or there exists `k` with `1 ≤ k ≤ k₀` such that
`k * n - k * (k - 1 + τ) ≤ R ≤ k * n + k * (2 + τ)`. -/
theorem hermitianRank_mul_gap {n : ℕ}
    (H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) (hH : H.IsSymm)
    {A : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hA_ne : A ≠ 0) (hA_herm : IsHermitianPoly A) :
    let τ := Module.finrank ℂ (TauCeti.leftRadical H)
    let k₀ := generalSOSBound n τ
    let R := hermitianRank (A * hermitianFormPoly H)
    (k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ k * n - k * (k - 1 + τ) ≤ R ∧ R ≤ k * n + k * (2 + τ) := by
  intro τ k₀ R
  obtain ⟨ρ, σ, τ₀, e, he⟩ := hH.exists_hasHermitianSignature
  have hH_sig : H.HasHermitianSignature ρ σ τ₀ := ⟨e, he⟩
  have hτ_eq : τ₀ = τ := hH_sig.finrank_leftRadical_eq.symm
  let d : ℕ := A.totalDegree
  have hdA : ∀ s ∈ A.support, holoDeg s ≤ d ∧ antiHoloDeg s ≤ d :=
    fun _ hs ↦ bidegree_le_totalDegree A hs
  have hdH : ∀ s ∈ (hermitianFormPoly H).support, holoDeg s ≤ 1 ∧ antiHoloDeg s ≤ 1 :=
    fun s hs ↦ by
      obtain ⟨h1, h2⟩ := isBihomogeneous_hermitianFormPoly H s hs; omega
  have hdAH : ∀ s ∈ (A * hermitianFormPoly H).support,
      holoDeg s ≤ d + 1 ∧ antiHoloDeg s ≤ d + 1 := fun s hs ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul A (hermitianFormPoly H) hs)
    refine ⟨?_, ?_⟩
    · simp only [holoDeg_def, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      exact Nat.add_le_add (hdA a ha).1 (hdH b hb).1
    · simp only [antiHoloDeg_def, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      exact Nat.add_le_add (hdA a ha).2 (hdH b hb).2
  let H' := (H.comp (projCastSucc n)).compl₂ (projCastSucc n)
  have hH'_sig : H'.HasHermitianSignature ρ σ (τ + 1) := by
    rw [← hτ_eq]; exact hH_sig.compl₁₂_projCastSucc
  let A_tilde := hermitianHomogenize d A
  have hAt_ne : A_tilde ≠ 0 := hermitianHomogenize_ne_zero hA_ne
  have hAt_herm : IsHermitianPoly A_tilde := isHermitianPoly_hermitianHomogenize hA_herm
  have hAt_bi : IsBihomogeneous d d A_tilde := isBihomogeneous_hermitianHomogenize hdA
  have hprod_eq : hermitianHomogenize (d + 1) (A * hermitianFormPoly H) =
      A_tilde * hermitianFormPoly H' := by
    rw [hermitianHomogenize_mul hdA hdH, hermitianHomogenize_one_hermitianFormPoly]
  have hrk_eq : hermitianRank (A_tilde * hermitianFormPoly H') = R := by
    rw [← hprod_eq]; exact hermitianRank_hermitianHomogenize_eq hdAH
  have hgap := hermitianRank_mul_gap_of_isBihomogeneous_signature hH'_sig hAt_ne hAt_herm hAt_bi
  dsimp only at hgap
  rw [hrk_eq, ← generalSOSBound_eq_bihomogeneousSOSBound_succ] at hgap
  rcases hgap with htop | ⟨k, hk1, hk_le, hk_lo, hk_hi⟩
  · left
    have heq : (k₀ + 1) * (n + 1) - (k₀ + 1) * (k₀ + (τ + 1)) =
        (k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) := by
      rw [← Nat.mul_sub, ← Nat.mul_sub,
        show n + 1 - (k₀ + (τ + 1)) = n - (k₀ + τ) by omega]
    rwa [← heq]
  · right
    refine ⟨k, hk1, hk_le, ?_, ?_⟩
    · have heq : k * (n + 1) - k * (k - 1 + (τ + 1)) = k * n - k * (k - 1 + τ) := by
        rw [← Nat.mul_sub, ← Nat.mul_sub,
          show n + 1 - (k - 1 + (τ + 1)) = n - (k - 1 + τ) by omega]
      rwa [← heq]
    · have heq : k * (n + 1) + k * (τ + 1) = k * n + k * (2 + τ) := by ring
      rwa [← heq]

/-- General Hermitian rank-gap theorem for a Hermitian form `H` on `Fin n → ℂ` of signature
`(ρ, σ, τ)`: for any nonzero Hermitian polynomial `A : MvPolynomial (Fin n ⊕ Fin n) ℂ`, letting
`k₀ := generalSOSBound n τ` and `R := hermitianRank (A * hermitianFormPoly H)`, either
`(k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R`, or there exists `k` with `1 ≤ k ≤ k₀` such that
`k * n - k * (k - 1 + τ) ≤ R ≤ k * n + k * (2 + τ)`. -/
theorem hermitianRank_mul_gap_signature {n ρ σ τ : ℕ}
    {H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ}
    (hH : H.HasHermitianSignature ρ σ τ)
    {A : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hA_ne : A ≠ 0) (hA_herm : IsHermitianPoly A) :
    let k₀ := generalSOSBound n τ
    let R := hermitianRank (A * hermitianFormPoly H)
    (k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ k * n - k * (k - 1 + τ) ≤ R ∧ R ≤ k * n + k * (2 + τ) := by
  have h := hermitianRank_mul_gap H hH.isSymm hA_ne hA_herm
  rwa [hH.finrank_leftRadical_eq] at h

end GeneralGapTheorem

/-! ### 6. Corollary 1.3, post-Corollary bihomogeneous Remark, and Ebenfelt's SOS Conjecture -/

section NondegenerateAndSOS

/-- Nondegenerate Hermitian rank-gap theorem: suppose `2 ≤ n` and `H` is a nondegenerate Hermitian
form (`H.IsSymm` and `H.Nondegenerate`) on `Fin n → ℂ`. Let `κ₀ := nondegenerateSOSBound n`. For
any nonzero Hermitian polynomial `A : MvPolynomial (Fin n ⊕ Fin n) ℂ`, letting
`R := hermitianRank (A * hermitianFormPoly H)`, we have `(κ₀ + 2) * (κ₀ + 1) ≤ n`, and either
`(κ₀ + 1) * n - (κ₀ + 1) * κ₀ ≤ R` or there exists `κ` with `1 ≤ κ ≤ κ₀` such that
`κ * n - κ * (κ - 1) ≤ R ≤ κ * n + 2 * κ`. -/
theorem hermitianRank_mul_gap_of_nondegenerate {n : ℕ} (hn : 2 ≤ n)
    (H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (hH : H.IsSymm) (hnd : H.Nondegenerate)
    {A : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hA_ne : A ≠ 0) (hA_herm : IsHermitianPoly A) :
    let κ₀ := nondegenerateSOSBound n
    let R := hermitianRank (A * hermitianFormPoly H)
    (κ₀ + 2) * (κ₀ + 1) ≤ n ∧
      ((κ₀ + 1) * n - (κ₀ + 1) * κ₀ ≤ R ∨
        ∃ κ : ℕ, 1 ≤ κ ∧ κ ≤ κ₀ ∧ κ * n - κ * (κ - 1) ≤ R ∧ R ≤ κ * n + 2 * κ) := by
  obtain ⟨ρ, σ, τ₀, e, he⟩ := hH.exists_hasHermitianSignature
  have hH_sig : H.HasHermitianSignature ρ σ τ₀ := ⟨e, he⟩
  have hτ0 : τ₀ = 0 := hH_sig.nondegenerate_iff.mp hnd
  subst hτ0
  have hgap := hermitianRank_mul_gap_signature hH_sig hA_ne hA_herm
  dsimp only at hgap
  rw [← nondegenerateSOSBound_eq_generalSOSBound] at hgap
  refine ⟨(nondegenerateSOSBound_spec hn).1, ?_⟩
  rcases hgap with htop | ⟨κ, hκ1, hκ_le, hκ_lo, hκ_hi⟩
  · exact Or.inl (by simpa using htop)
  · exact Or.inr ⟨κ, hκ1, hκ_le, by simpa using hκ_lo, by simpa [mul_comm κ 2] using hκ_hi⟩

/-- Euclidean Hermitian rank-gap bound: for `2 ≤ n` and any nonzero Hermitian polynomial
`A : MvPolynomial (Fin n ⊕ Fin n) ℂ`, letting `κ₀ := nondegenerateSOSBound n` and
`R := hermitianRank (A * normSqPoly n)`, either `(κ₀ + 1) * n - (κ₀ + 1) * κ₀ ≤ R` or there exists
`κ` with `1 ≤ κ ≤ κ₀` such that `κ * n - κ * (κ - 1) ≤ R ≤ κ * n + 2 * κ`. -/
theorem hermitianRank_mul_normSqPoly_gap {n : ℕ} (hn : 2 ≤ n)
    {A : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hA_ne : A ≠ 0) (hA_herm : IsHermitianPoly A) :
    let κ₀ := nondegenerateSOSBound n
    let R := hermitianRank (A * normSqPoly n)
    (κ₀ + 1) * n - (κ₀ + 1) * κ₀ ≤ R ∨
      ∃ κ : ℕ, 1 ≤ κ ∧ κ ≤ κ₀ ∧ κ * n - κ * (κ - 1) ≤ R ∧ R ≤ κ * n + 2 * κ := by
  have hsig : (LinearMap.indefiniteHermitianForm n 0 0).HasHermitianSignature n 0 0 :=
    LinearMap.hasHermitianSignature_indefiniteHermitianForm n 0 0
  have h := (hermitianRank_mul_gap_of_nondegenerate (n := n + 0 + 0) hn
    (LinearMap.indefiniteHermitianForm n 0 0)
    (LinearMap.isSymm_indefiniteHermitianForm n 0 0)
    (hsig.nondegenerate_iff.mpr rfl) hA_ne hA_herm).2
  rwa [hermitianFormPoly_indefiniteHermitianForm_zero] at h

/-- Bihomogeneous nondegenerate Hermitian rank-gap bound up to `bihomogeneousSOSBound n 0`: for
any nondegenerate Hermitian form `H` (`H.IsSymm` and `H.Nondegenerate`) on `Fin n → ℂ` and any
nonzero Hermitian `(j, k)`-bihomogeneous polynomial `B : MvPolynomial (Fin n ⊕ Fin n) ℂ`, letting
`k₀ := bihomogeneousSOSBound n 0` and `R := hermitianRank (B * hermitianFormPoly H)`, either
`(k₀ + 1) * n - (k₀ + 1) * k₀ ≤ R` or there exists `κ` with `1 ≤ κ ≤ k₀` such that
`κ * n - κ * (κ - 1) ≤ R ≤ κ * n`. -/
theorem hermitianRank_mul_gap_of_isBihomogeneous_of_nondegenerate_strong {n j k : ℕ}
    (H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (hH : H.IsSymm) (hnd : H.Nondegenerate)
    {B : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hB_ne : B ≠ 0) (hB_herm : IsHermitianPoly B) (hB_bi : IsBihomogeneous j k B) :
    let k₀ := bihomogeneousSOSBound n 0
    let R := hermitianRank (B * hermitianFormPoly H)
    (k₀ + 1) * n - (k₀ + 1) * k₀ ≤ R ∨
      ∃ κ : ℕ, 1 ≤ κ ∧ κ ≤ k₀ ∧ κ * n - κ * (κ - 1) ≤ R ∧ R ≤ κ * n := by
  obtain ⟨ρ, σ, τ₀, e, he⟩ := hH.exists_hasHermitianSignature
  have hH_sig : H.HasHermitianSignature ρ σ τ₀ := ⟨e, he⟩
  have hτ0 : τ₀ = 0 := hH_sig.nondegenerate_iff.mp hnd
  subst hτ0
  have hgap := hermitianRank_mul_gap_of_isBihomogeneous_signature hH_sig hB_ne hB_herm hB_bi
  dsimp only at hgap
  rcases hgap with htop | ⟨κ, hκ1, hκ_le, hκ_lo, hκ_hi⟩
  · exact Or.inl (by simpa using htop)
  · exact Or.inr ⟨κ, hκ1, hκ_le, by simpa using hκ_lo, by simpa using hκ_hi⟩

/-- Bihomogeneous nondegenerate Hermitian rank-gap bound up to `nondegenerateSOSBound n`: for
`2 ≤ n`, any nondegenerate Hermitian form `H` (`H.IsSymm` and `H.Nondegenerate`) on `Fin n → ℂ`,
and any nonzero Hermitian `(j, k)`-bihomogeneous polynomial `B : MvPolynomial (Fin n ⊕ Fin n) ℂ`,
letting `κ₀ := nondegenerateSOSBound n` and `R := hermitianRank (B * hermitianFormPoly H)`, either
`(κ₀ + 1) * n - (κ₀ + 1) * κ₀ ≤ R` or there exists `κ` with `1 ≤ κ ≤ κ₀` such that
`κ * n - κ * (κ - 1) ≤ R ≤ κ * n`. -/
theorem hermitianRank_mul_gap_of_isBihomogeneous_of_nondegenerate {n j k : ℕ} (hn : 2 ≤ n)
    (H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (hH : H.IsSymm) (hnd : H.Nondegenerate)
    {B : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hB_ne : B ≠ 0) (hB_herm : IsHermitianPoly B) (hB_bi : IsBihomogeneous j k B) :
    let κ₀ := nondegenerateSOSBound n
    let R := hermitianRank (B * hermitianFormPoly H)
    (κ₀ + 1) * n - (κ₀ + 1) * κ₀ ≤ R ∨
      ∃ κ : ℕ, 1 ≤ κ ∧ κ ≤ κ₀ ∧ κ * n - κ * (κ - 1) ≤ R ∧ R ≤ κ * n := by
  intro κ₀ R
  let k₀ := bihomogeneousSOSBound n 0
  have hκ_le_k : κ₀ ≤ k₀ := nondegenerateSOSBound_le_bihomogeneousSOSBound_zero n
  have hk₀_ineq : k₀ ^ 2 + k₀ + 2 ≤ n := by
    simpa [k₀] using (bihomogeneousSOSBound_spec (n := n) (τ := 0) (by omega)).1
  have h2k₀ : 2 * k₀ + 2 ≤ n := by nlinarith
  have hstrong := hermitianRank_mul_gap_of_isBihomogeneous_of_nondegenerate_strong
    H hH hnd hB_ne hB_herm hB_bi
  dsimp only at hstrong
  change (k₀ + 1) * n - (k₀ + 1) * k₀ ≤ R ∨
    ∃ κ : ℕ, 1 ≤ κ ∧ κ ≤ k₀ ∧ κ * n - κ * (κ - 1) ≤ R ∧ R ≤ κ * n at hstrong
  rcases hstrong with htop | ⟨κ, hκ1, hκ_k₀, hκ_lo, hκ_hi⟩
  · left
    have hmon : (κ₀ + 1) * (n - κ₀) ≤ (k₀ + 1) * (n - k₀) := by
      zify [show k₀ ≤ n by omega, show κ₀ ≤ n by omega]
      have h1 : (0 : ℤ) ≤ (k₀ : ℤ) - κ₀ := by omega
      have h2 : (0 : ℤ) ≤ (n : ℤ) - 1 - k₀ - κ₀ := by omega
      nlinarith
    rw [← Nat.mul_sub] at htop ⊢
    exact le_trans hmon htop
  · by_cases hκ_κ₀ : κ ≤ κ₀
    · exact Or.inr ⟨κ, hκ1, hκ_κ₀, hκ_lo, hκ_hi⟩
    · left
      have hmon : (κ₀ + 1) * (n - κ₀) ≤ κ * (n - (κ - 1)) := by
        zify [show κ - 1 ≤ n by omega, show κ₀ ≤ n by omega, hκ1]
        have h1 : (0 : ℤ) ≤ (κ : ℤ) - (κ₀ + 1) := by omega
        have h2 : (0 : ℤ) ≤ (n : ℤ) - κ - κ₀ := by omega
        nlinarith
      rw [← Nat.mul_sub] at hκ_lo ⊢
      exact le_trans hmon hκ_lo

/-- Partial confirmation of `MvPolynomial.EbenfeltSOSConjecture`: for `2 ≤ n` and any nonzero
Hermitian polynomial `A : MvPolynomial (Fin n ⊕ Fin n) ℂ` such that `A * normSqPoly n` is a
Hermitian sum of squares (`IsHermitianSOS (A * normSqPoly n)`), letting
`κ₀ := nondegenerateSOSBound n` and `R := hermitianRank (A * normSqPoly n)`, we have
`κ₀ ≤ ebenfeltSOSBound n`, `A * normSqPoly n` decomposes as the sum of Hermitian squares of `R`
linearly independent holomorphic polynomials, and either `(κ₀ + 1) * n - (κ₀ + 1) * κ₀ ≤ R` or
there exists `κ` with `1 ≤ κ ≤ κ₀` such that `κ * n - κ * (κ - 1) ≤ R ≤ κ * n + 2 * κ`. -/
theorem ebenfeltSOSConjecture_partial_confirmation {n : ℕ} (hn : 2 ≤ n)
    {A : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hA_herm : IsHermitianPoly A) (hA_ne : A ≠ 0) (hSOS : IsHermitianSOS (A * normSqPoly n)) :
    let κ₀ := nondegenerateSOSBound n
    let R := hermitianRank (A * normSqPoly n)
    κ₀ ≤ ebenfeltSOSBound n ∧
      (∃ h : Fin R → MvPolynomial (Fin n) ℂ,
        LinearIndependent ℂ h ∧ A * normSqPoly n = ∑ i, hermitianSq (h i)) ∧
      ((κ₀ + 1) * n - (κ₀ + 1) * κ₀ ≤ R ∨
        ∃ κ : ℕ, 1 ≤ κ ∧ κ ≤ κ₀ ∧ κ * n - κ * (κ - 1) ≤ R ∧ R ≤ κ * n + 2 * κ) :=
  ⟨nondegenerateSOSBound_le_ebenfeltSOSBound (by omega),
    hSOS.exists_linearIndependent_sos,
    hermitianRank_mul_normSqPoly_gap hn hA_ne hA_herm⟩

end NondegenerateAndSOS

/-! ### 7. Counterexamples for `A = 0` / `B = 0` and multi-band sharpness witnesses -/

section CounterexamplesAndWitnesses

/-- Necessity of the nonzero hypothesis `B ≠ 0` in
`hermitianRank_mul_gap_of_isBihomogeneous`: for any Hermitian form `H` (`H.IsSymm`)
on `Fin n → ℂ` with radical dimension `τ := Module.finrank ℂ (TauCeti.leftRadical H) < n`, the
zero polynomial `B := 0` satisfies `hermitianFormPoly H ≠ 0`, `IsHermitianPoly B`, and
`IsBihomogeneous 0 0 B`, yet `R := hermitianRank (B * hermitianFormPoly H) = 0` satisfies neither
`(k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R` nor `k * n - k * (k - 1 + τ) ≤ R ≤ k * n + k * τ` for
any `1 ≤ k ≤ k₀`, where `k₀ := bihomogeneousSOSBound n τ`. -/
theorem zero_poly_counterexample_bihomogeneous {n : ℕ}
    (H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) (hH : H.IsSymm)
    (hτ_lt : Module.finrank ℂ (TauCeti.leftRadical H) < n) :
    let B : MvPolynomial (Fin n ⊕ Fin n) ℂ := 0
    let τ := Module.finrank ℂ (TauCeti.leftRadical H)
    let k₀ := bihomogeneousSOSBound n τ
    let R := hermitianRank (B * hermitianFormPoly H)
    hermitianFormPoly H ≠ 0 ∧ IsHermitianPoly B ∧ IsBihomogeneous 0 0 B ∧ R = 0 ∧
      ¬ ((k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R ∨
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ k * n - k * (k - 1 + τ) ≤ R ∧ R ≤ k * n + k * τ) := by
  intro B τ k₀ R
  obtain ⟨ρ, σ, τ₀, e, he⟩ := hH.exists_hasHermitianSignature
  have hsig : H.HasHermitianSignature ρ σ τ₀ := ⟨e, he⟩
  have hτ_eq : τ₀ = τ := hsig.finrank_leftRadical_eq.symm
  have hfin := hsig.finrank_eq
  rw [Module.finrank_fin_fun] at hfin
  have hH_ne : hermitianFormPoly H ≠ 0 :=
    hermitianFormPoly_ne_zero_of_hasHermitianSignature hsig (by omega)
  have hB_bi : IsBihomogeneous 0 0 B := fun s hs ↦ by simp [B] at hs
  have hR0 : R = 0 := by simp [R, B]
  refine ⟨hH_ne, isHermitianPoly_zero, hB_bi, hR0, ?_⟩
  rw [hR0]
  have hk₀_τ_lt : k₀ + τ < n := by
    rcases eq_or_ne k₀ 0 with hk0 | hkpos
    · omega
    · have hn2 : 2 + τ ≤ n := by
        by_contra hlt; exact hkpos (bihomogeneousSOSBound_eq_zero_of_lt (by omega))
      obtain ⟨hineq, _⟩ := bihomogeneousSOSBound_spec hn2
      nlinarith
  rintro (htop | ⟨k, hk1, hk_le, hk_lo, _⟩)
  · have hpos : 0 < (k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) := by
      rw [← Nat.mul_sub]; exact Nat.mul_pos (by omega) (by omega)
    omega
  · have hpos : 0 < k * n - k * (k - 1 + τ) := by
      rw [← Nat.mul_sub]; exact Nat.mul_pos (by omega) (by omega)
    omega

/-- Necessity of the nonzero hypothesis `A ≠ 0` in `hermitianRank_mul_gap`: for any
Hermitian form `H` (`H.IsSymm`) on `Fin n → ℂ` with radical dimension
`τ := Module.finrank ℂ (TauCeti.leftRadical H) < n`, the zero polynomial `A := 0` satisfies
`hermitianFormPoly H ≠ 0` and `IsHermitianPoly A`, yet
`R := hermitianRank (A * hermitianFormPoly H) = 0` satisfies neither
`(k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R` nor
`k * n - k * (k - 1 + τ) ≤ R ≤ k * n + k * (2 + τ)` for any `1 ≤ k ≤ k₀`, where
`k₀ := generalSOSBound n τ`. -/
theorem zero_poly_counterexample_general {n : ℕ}
    (H : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) (hH : H.IsSymm)
    (hτ_lt : Module.finrank ℂ (TauCeti.leftRadical H) < n) :
    let A : MvPolynomial (Fin n ⊕ Fin n) ℂ := 0
    let τ := Module.finrank ℂ (TauCeti.leftRadical H)
    let k₀ := generalSOSBound n τ
    let R := hermitianRank (A * hermitianFormPoly H)
    hermitianFormPoly H ≠ 0 ∧ IsHermitianPoly A ∧ R = 0 ∧
      ¬ ((k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) ≤ R ∨
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ k * n - k * (k - 1 + τ) ≤ R ∧ R ≤ k * n + k * (2 + τ)) := by
  intro A τ k₀ R
  obtain ⟨ρ, σ, τ₀, e, he⟩ := hH.exists_hasHermitianSignature
  have hsig : H.HasHermitianSignature ρ σ τ₀ := ⟨e, he⟩
  have hτ_eq : τ₀ = τ := hsig.finrank_leftRadical_eq.symm
  have hfin := hsig.finrank_eq
  rw [Module.finrank_fin_fun] at hfin
  have hH_ne : hermitianFormPoly H ≠ 0 :=
    hermitianFormPoly_ne_zero_of_hasHermitianSignature hsig (by omega)
  have hR0 : R = 0 := by simp [R, A]
  refine ⟨hH_ne, isHermitianPoly_zero, hR0, ?_⟩
  rw [hR0]
  have hk₀_τ_lt : k₀ + τ < n := by
    rcases eq_or_ne k₀ 0 with hk0 | hkpos
    · omega
    · have hn2 : 2 + τ ≤ n := by
        by_contra hlt; exact hkpos (generalSOSBound_eq_zero_of_lt (by omega))
      obtain ⟨hineq, _⟩ := generalSOSBound_spec hn2
      nlinarith
  rintro (htop | ⟨k, hk1, hk_le, hk_lo, _⟩)
  · have hpos : 0 < (k₀ + 1) * n - (k₀ + 1) * (k₀ + τ) := by
      rw [← Nat.mul_sub]; exact Nat.mul_pos (by omega) (by omega)
    omega
  · have hpos : 0 < k * n - k * (k - 1 + τ) := by
      rw [← Nat.mul_sub]; exact Nat.mul_pos (by omega) (by omega)
    omega

/-- Necessity of the nonzero hypothesis `A ≠ 0` in
`hermitianRank_mul_gap_of_nondegenerate`: on `Fin 2 → ℂ` with the nondegenerate
Hermitian form `H := LinearMap.indefiniteHermitianForm 2 0 0`, the zero polynomial `A := 0` is
Hermitian with `R := hermitianRank (A * hermitianFormPoly H) = 0`, violating the rank-gap
disjunction at `κ₀ := nondegenerateSOSBound 2`. -/
theorem zero_poly_counterexample_nondegenerate :
    let H := LinearMap.indefiniteHermitianForm 2 0 0
    let A : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ := 0
    let κ₀ := nondegenerateSOSBound 2
    let R := hermitianRank (A * hermitianFormPoly H)
    2 ≤ 2 ∧ H.IsSymm ∧ H.Nondegenerate ∧ IsHermitianPoly A ∧ R = 0 ∧
      ¬ ((κ₀ + 1) * 2 - (κ₀ + 1) * κ₀ ≤ R ∨
          ∃ κ : ℕ, 1 ≤ κ ∧ κ ≤ κ₀ ∧ κ * 2 - κ * (κ - 1) ≤ R ∧ R ≤ κ * 2 + 2 * κ) := by
  let H := LinearMap.indefiniteHermitianForm 2 0 0
  have hsig : H.HasHermitianSignature 2 0 0 :=
    LinearMap.hasHermitianSignature_indefiniteHermitianForm 2 0 0
  have hnd : H.Nondegenerate := hsig.nondegenerate_iff.mpr rfl
  have hτ : Module.finrank ℂ (TauCeti.leftRadical H) = 0 := hsig.finrank_leftRadical_eq
  obtain ⟨_, hA_herm, hR0, hnot⟩ := zero_poly_counterexample_general H hsig.isSymm (by omega)
  refine ⟨le_rfl, hsig.isSymm, hnd, hA_herm, hR0, fun hcor ↦ hnot ?_⟩
  dsimp only [H] at hcor ⊢
  rw [hτ, ← nondegenerateSOSBound_eq_generalSOSBound]
  rcases hcor with htop | ⟨κ, hκ1, hκ_le, hκ_lo, hκ_hi⟩
  · exact Or.inl (by simpa using htop)
  · exact Or.inr ⟨κ, hκ1, hκ_le, by simpa using hκ_lo, by omega⟩

private lemma evalConj_smul_of_isBihomogeneous {n j k : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hbi : IsBihomogeneous j k P) (r : ℝ) (z : Fin n → ℂ) :
    evalConj ((r : ℂ) • z) P = (r : ℂ) ^ (j + k) * evalConj z P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hj, hk⟩ := hbi s hs
  simp only [evalConj_def, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    star_mul', Complex.star_def, Complex.conj_ofReal, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [show ∑ i : Fin n, s (Sum.inl i) = j from hj,
    show ∑ i : Fin n, s (Sum.inr i) = k from hk, pow_add]
  ring

/-- Indefinite degenerate witness for `hermitianRank_mul_gap`: on `Fin 9 → ℂ`
equipped with the indefinite degenerate Hermitian form
`H := LinearMap.indefiniteHermitianForm 4 4 1` of radical dimension `τ = 1`, the threshold is
`k₀ := generalSOSBound 9 τ = 1` and the non-bihomogeneous nonzero Hermitian polynomial
`A := 1 + normSqPoly 9` has product rank `R := hermitianRank (A * hermitianFormPoly H)` satisfying
`14 ≤ R ∨ (8 ≤ R ∧ R ≤ 12)`. -/
theorem general_thm_indefinite_degenerate_witness :
    let H := LinearMap.indefiniteHermitianForm 4 4 1
    let A : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ := 1 + normSqPoly 9
    let τ := Module.finrank ℂ (TauCeti.leftRadical H)
    let k₀ := generalSOSBound 9 τ
    let R := hermitianRank (A * hermitianFormPoly H)
    H.IsSymm ∧ ¬ H.Nondegenerate ∧ τ = 1 ∧ k₀ = 1 ∧
      A ≠ 0 ∧ IsHermitianPoly A ∧ (∀ j k, ¬ IsBihomogeneous j k A) ∧
      (14 ≤ R ∨ (8 ≤ R ∧ R ≤ 12)) := by
  intro H A τ k₀ R
  have hsig : H.HasHermitianSignature 4 4 1 :=
    LinearMap.hasHermitianSignature_indefiniteHermitianForm 4 4 1
  have hτ : τ = 1 := hsig.finrank_leftRadical_eq
  have hnot_nd : ¬ H.Nondegenerate := by rw [hsig.nondegenerate_iff]; omega
  have hk₀_val : generalSOSBound 9 1 = 1 := by decide
  have hk₀ : k₀ = 1 := by dsimp [k₀]; rw [hτ, hk₀_val]
  have hA_ne : A ≠ 0 := fun h0 ↦ by have := congrArg (evalConj 0) h0; simp [A] at this
  have hA_herm : IsHermitianPoly A :=
    isHermitianPoly_one.add (isHermitianSOS_normSqPoly 9).isHermitianPoly
  have hnot_bi : ∀ j k, ¬ IsBihomogeneous j k A := fun j k hbi ↦ by
    have h0 := evalConj_smul_of_isBihomogeneous hbi 0 (Pi.single 0 1)
    have h2 := evalConj_smul_of_isBihomogeneous hbi 2 (Pi.single 0 1)
    have hsmul0 : (((0 : ℝ) : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 9 → ℂ)) = 0 := by simp
    have hev0 : evalConj (0 : Fin 9 → ℂ) A = 1 := by simp [A]
    have hev1 : evalConj (Pi.single 0 (1 : ℂ) : Fin 9 → ℂ) A = 2 := by
      rw [map_add, map_one, evalConj_normSqPoly, Finset.sum_eq_single (0 : Fin 9)
        (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]
      norm_num
    have hev2 : evalConj (((2 : ℝ) : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 9 → ℂ)) A = 5 := by
      rw [map_add, map_one, evalConj_normSqPoly, Finset.sum_eq_single (0 : Fin 9)
        (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]
      norm_num
    rw [hsmul0, hev0, hev1] at h0
    rw [hev2, hev1] at h2
    rcases eq_or_ne (j + k) 0 with hjk0 | hjk_ne
    · rw [hjk0] at h2; norm_num at h2
    · rw [Complex.ofReal_zero, zero_pow hjk_ne, zero_mul] at h0; norm_num at h0
  have hgap := hermitianRank_mul_gap H hsig.isSymm hA_ne hA_herm
  dsimp only at hgap
  change (generalSOSBound 9 τ + 1) * 9 - (generalSOSBound 9 τ + 1) * (generalSOSBound 9 τ + τ) ≤ R ∨
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ generalSOSBound 9 τ ∧
      k * 9 - k * (k - 1 + τ) ≤ R ∧ R ≤ k * 9 + k * (2 + τ) at hgap
  rw [hτ, hk₀_val] at hgap
  refine ⟨hsig.isSymm, hnot_nd, hτ, hk₀, hA_ne, hA_herm, hnot_bi, ?_⟩
  rcases hgap with htop | ⟨k, hk1, hk_le, hk_lo, hk_hi⟩
  · exact Or.inl (by omega)
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    exact Or.inr ⟨by norm_num at hk_lo; exact hk_lo, by norm_num at hk_hi; exact hk_hi⟩

/-- For every `2 ≤ n`, letting `i₀, i₁ : Fin n` be the first two coordinate indices, the
polynomial `B := hermitianSq (X i₀) + hermitianSq (X i₁)` is nonzero, Hermitian, and
`(1, 1)`-bihomogeneous, its product `B * normSqPoly n` is a Hermitian sum of squares, and
`hermitianRank (B * normSqPoly n) = 2 * n - 1`. -/
theorem hermitianRank_two_coord_mul_normSqPoly {n : ℕ} (hn : 2 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let B : MvPolynomial (Fin n ⊕ Fin n) ℂ := hermitianSq (X i₀) + hermitianSq (X i₁)
    IsHermitianPoly B ∧ IsBihomogeneous 1 1 B ∧ B ≠ 0 ∧
      IsHermitianSOS (B * normSqPoly n) ∧
      hermitianRank (B * normSqPoly n) = 2 * n - 1 := by
  intro i₀ i₁ B
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hB_sos : IsHermitianSOS B :=
    (isHermitianSOS_hermitianSq (X i₀)).add (isHermitianSOS_hermitianSq (X i₁))
  have hB_bi : IsBihomogeneous 1 1 B := by
    rw [← mem_bihomogeneousSubmodule_iff]
    exact Submodule.add_mem _
      (mem_bihomogeneousSubmodule_iff.mpr (isHomogeneous_X ℂ i₀).isBihomogeneous_hermitianSq)
      (mem_bihomogeneousSubmodule_iff.mpr (isHomogeneous_X ℂ i₁).isBihomogeneous_hermitianSq)
  have hB_ne : B ≠ 0 := fun h0 ↦ by
    have hev := congrArg (evalConj (Pi.single i₀ 1)) h0
    simp [B, hi₀₁.symm] at hev
  let m : ℕ := 2 * n - 1
  let hfull : Fin (n + n) → MvPolynomial (Fin n) ℂ := fun k ↦
    Sum.elim (fun j ↦ X i₀ * X j) (fun j ↦ X i₁ * X j) (finSumFinEquiv.symm k)
  have hprod : B * normSqPoly n = ∑ k : Fin (n + n), hermitianSq (hfull k) := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [hfull, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rw [show B = hermitianSq (X i₀) + hermitianSq (X i₁) from rfl,
      add_mul, normSqPoly_def, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;>
      rw [hermitianSq_mul, hermitianSq_X, hermitianSq_X]
  let expFn : Fin m → (Fin n →₀ ℕ) := fun k ↦
    if hk : k.val < n then Finsupp.single i₀ 1 + Finsupp.single ⟨k.val, hk⟩ 1
    else Finsupp.single i₁ 1 + Finsupp.single ⟨k.val - n + 1, by omega⟩ 1
  have hexp_inj : Function.Injective expFn := by
    intro a b hab
    by_cases ha : a.val < n <;> by_cases hb : b.val < n
    · simp only [expFn, ha, hb, ↓reduceDIte, add_right_inj] at hab
      have h1 := Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) hab
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    · simp only [expFn, ha, hb, ↓reduceDIte] at hab
      have hev := Finsupp.ext_iff.mp hab i₀
      have hne_b : (⟨b.val - n + 1, by omega⟩ : Fin n) ≠ i₀ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [i₀] at this; omega
      simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true,
        ite_eq_right hi₀₁.symm, ite_eq_right hne_b, add_zero] at hev
      omega
    · simp only [expFn, ha, hb, ↓reduceDIte] at hab
      have hev := Finsupp.ext_iff.mp hab i₀
      have hne_a : (⟨a.val - n + 1, by omega⟩ : Fin n) ≠ i₀ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [i₀] at this; omega
      simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true,
        ite_eq_right hi₀₁.symm, ite_eq_right hne_a, add_zero] at hev
      omega
    · simp only [expFn, ha, hb, ↓reduceDIte, add_right_inj] at hab
      have h1 := Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) hab
      have hv := congrArg Fin.val h1; dsimp at hv
      exact Fin.ext (by omega)
  let hred : Fin m → MvPolynomial (Fin n) ℂ := fun k ↦ monomial (expFn k) 1
  have hhred_eq (k : Fin m) :
      hred k = if hk : k.val < n then X i₀ * X ⟨k.val, hk⟩
        else X i₁ * X ⟨k.val - n + 1, by omega⟩ := by
    dsimp only [hred, expFn]
    split_ifs with hk <;> rw [X, X, monomial_mul_monomial, one_mul]
  have hhred_li : LinearIndependent ℂ hred := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff (expFn k)) hc
    rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      Finset.sum_eq_single k
        (fun l _ hlk ↦ by
          rw [coeff_smul, smul_eq_mul, coeff_monomial, ite_eq_right (hexp_inj.ne hlk), mul_zero])
        (fun hk_not ↦ (hk_not (Finset.mem_univ k)).elim)] at hcoeff
    simpa [hred, coeff_smul, coeff_monomial] using hcoeff
  have hspan_eq : Submodule.span ℂ (Set.range hfull) = Submodule.span ℂ (Set.range hred) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      dsimp only [hfull]
      cases finSumFinEquiv.symm k with
      | inl j =>
        exact Submodule.subset_span ⟨⟨j.val, by omega⟩, by
          rw [hhred_eq, dite_eq_left j.isLt]; rfl⟩
      | inr j =>
        by_cases hj0 : j.val = 0
        · have hj_eq : j = i₀ := Fin.ext hj0
          exact Submodule.subset_span ⟨⟨1, by omega⟩, by
            rw [hhred_eq, dite_eq_left (by omega : 1 < n), hj_eq]
            exact mul_comm (X i₀) (X i₁)⟩
        · exact Submodule.subset_span ⟨⟨n + j.val - 1, by omega⟩, by
            rw [hhred_eq, dite_eq_right (show ¬ n + j.val - 1 < n by omega)]
            dsimp only [Sum.elim_inr]; congr 2; ext; dsimp; omega⟩
    · rintro _ ⟨k, rfl⟩
      rw [hhred_eq]
      split_ifs with hk
      · exact Submodule.subset_span ⟨finSumFinEquiv (Sum.inl ⟨k.val, hk⟩), by
          dsimp only [hfull]; rw [Equiv.symm_apply_apply]; rfl⟩
      · exact Submodule.subset_span ⟨finSumFinEquiv (Sum.inr ⟨k.val - n + 1, by omega⟩), by
          dsimp only [hfull]; rw [Equiv.symm_apply_apply]; rfl⟩
  have hrank : hermitianRank (B * normSqPoly n) = 2 * n - 1 := by
    rw [hermitianRank_eq_finrank_span_of_sos hprod, hspan_eq, finrank_span_eq_card hhred_li,
      Fintype.card_fin]
  exact ⟨hB_sos.isHermitianPoly, hB_bi, hB_ne, hB_sos.mul (isHermitianSOS_normSqPoly n), hrank⟩

/-- Second-band sharpness witness in dimension `12`: with `κ₀ := nondegenerateSOSBound 12 = 2` and
`B := hermitianSq (X 0) + hermitianSq (X 1)`, the product `B * normSqPoly 12` is a Hermitian sum
of squares of exact Hermitian rank `R = 23`, lying in the `κ = 2` band `[22, 24]` strictly above
`1 * 12 = 12` and strictly below `(κ₀ + 1) * 12 - (κ₀ + 1) * κ₀ = 30`. -/
theorem bihomogeneous_second_band_witness :
    let B : MvPolynomial (Fin 12 ⊕ Fin 12) ℂ :=
      hermitianSq (X 0) + hermitianSq (X 1)
    let κ₀ := nondegenerateSOSBound 12
    let R := hermitianRank (B * normSqPoly 12)
    κ₀ = 2 ∧ IsHermitianPoly B ∧ IsBihomogeneous 1 1 B ∧ B ≠ 0 ∧
      IsHermitianSOS (B * normSqPoly 12) ∧ R = 23 ∧
      2 * 12 - 2 * (2 - 1) ≤ R ∧ R ≤ 2 * 12 ∧
      1 * 12 < R ∧ R < (κ₀ + 1) * 12 - (κ₀ + 1) * κ₀ := by
  intro B κ₀ R
  obtain ⟨hB_herm, hB_bi, hB_ne, hSOS, hR_raw⟩ :=
    hermitianRank_two_coord_mul_normSqPoly (n := 12) (by omega)
  have hR : R = 23 := hR_raw
  have hκ₀ : κ₀ = 2 := by decide
  exact ⟨hκ₀, hB_herm, hB_bi, hB_ne, hSOS, hR,
    by omega, by omega, by omega, by rw [hκ₀, hR]; omega⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2112_11655
