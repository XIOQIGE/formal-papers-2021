module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Salin, Dennis Fokin, "Mission
   Impossible: Securing Master Keys", arXiv:2107.00580 (v1), https://arxiv.org/abs/2107.00580.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Defs
public import Cslib.Crypto.Protocols.SecretSharing.Scheme
public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Rat.Defs

/-!
# Shamir Threshold Secret Sharing and Polynomial Interpolation (`arXiv:2107.00580v1`, §§3.1, 6.2)

This module formalizes the threshold secret-sharing definitions, polynomial interpolation theorem,
`(k, 2k - 1)` fault-tolerance property, and concrete `ℤ_p` Shamir construction from Section 3.1
(`main.tex:362-380`) of Salin and Fokin (`arXiv:2107.00580v1`), together with the `(n - 1)`-party
access-key sharing instantiation referenced in Section 6.2 (`main.tex:479`).

Every construction reuses the canonical upstream `Mathlib.LinearAlgebra.Lagrange`,
`Cslib.Crypto.Protocols.SecretSharing.Shamir`, and
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear` interfaces.

## Main definitions

- `Papers.arxiv_2107_00580.IsThresholdScheme`: `(k, n)`-threshold secret sharing predicate on
  `Cslib.Crypto.Protocols.SecretSharing.Scheme` (`main.tex:363-368`).
- `Papers.arxiv_2107_00580.shamirEvalParams`: `Shamir.Params (ZMod p) (Fin n)` with evaluation
  points `1, 2, ..., n ∈ ℤ_p` for `1 ≤ k ≤ n < p` (`main.tex:374-378`).
- `Papers.arxiv_2107_00580.shamirPoly`: degree `< k` sharing polynomial `q(x)` with `q(0) = D`.
- `Papers.arxiv_2107_00580.shamirPrimeScheme`: canonical Shamir `(k, n)`-threshold scheme over
  `ℤ_p`.
- `Papers.arxiv_2107_00580.shamirRobustPrimeScheme`: `(k, 2k - 1)` robust key management
  instance (`main.tex:370`).
- `Papers.arxiv_2107_00580.subnetAccessKeyScheme`: `(k, n - 1)` threshold access-key sharing
  across `n - 1` segmented subnetworks (`main.tex:479`).

## Main results

- `Papers.arxiv_2107_00580.IsThresholdScheme.reconstruct_of_card_ge` and
  `Papers.arxiv_2107_00580.IsThresholdScheme.posteriorSecretDist_eq_prior_of_card_lt`: threshold
  reconstruction and privacy (`main.tex:366-367`).
- `Papers.arxiv_2107_00580.IsThresholdScheme.reconstruct_surviving_of_destroyed_le` and
  `Papers.arxiv_2107_00580.IsThresholdScheme.surviving_not_authorized_of_destroyed_ge`:
  `(k, 2k - 1)` fault tolerance and sharp threshold (`main.tex:370`).
- `Papers.arxiv_2107_00580.existsUnique_polynomial_degree_lt_of_eval`: uniqueness of degree `< k`
  interpolation through `k` distinct points (`main.tex:372`).
- `Papers.arxiv_2107_00580.not_exists_exact_degree_pred_on_collinear`: counterexample showing
  exact degree `k - 1` (rather than degree `< k`) fails on collinear points.
- `Papers.arxiv_2107_00580.shamirPrimeScheme_interpolate_eq_poly`,
  `Papers.arxiv_2107_00580.shamirPrimeScheme_reconstruct_eq_eval_zero`,
  `Papers.arxiv_2107_00580.shamirPrimeScheme_viewDist_eq_uniform`, and
  `Papers.arxiv_2107_00580.shamirPrimeScheme_perfectlyPrivate`: full polynomial recovery,
  secret evaluation at `0`, uniform unauthorized views, and perfect posterior privacy
  (`main.tex:374-380`).
-/

public section

namespace Papers.arxiv_2107_00580

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF

section ThresholdSchemes

variable {Secret Randomness Share : Type*} {n k : ℕ}

/-- A `(k, n)`-threshold secret sharing scheme over `n` parties (`Fin n`): a coalition is
authorized if and only if it holds at least `k` shares (`main.tex:363-368`). -/
@[nolint defsWithUnderscore]
def IsThresholdScheme (k : ℕ)
    (scheme : Scheme Secret Randomness (Fin n) Share) : Prop :=
  ∀ s : Finset (Fin n), scheme.authorized s ↔ k ≤ s.card

/-- Property (1) of a `(k, n)`-threshold scheme: any coalition of `k` or more shares
deterministically reconstructs the secret `D` (`main.tex:366`). -/
theorem IsThresholdScheme.reconstruct_of_card_ge
    {scheme : Scheme Secret Randomness (Fin n) Share}
    (h : IsThresholdScheme k scheme) (r : Randomness) (D : Secret)
    {s : Finset (Fin n)} (hs : k ≤ s.card) :
    scheme.reconstruct s (scheme.view s r D) = D :=
  scheme.reconstruct_view_eq_secret r D ((h s).mpr hs)

/-- Property (2) of a `(k, n)`-threshold scheme (distributional form): any coalition of strictly
fewer than `k` shares observes a view distribution independent of the secret (`main.tex:367`). -/
theorem IsThresholdScheme.viewDist_eq_of_card_lt
    {scheme : Scheme Secret Randomness (Fin n) Share}
    (h : IsThresholdScheme k scheme) {s : Finset (Fin n)} (hs : s.card < k)
    (D₀ D₁ : Secret) :
    scheme.viewDist s D₀ = scheme.viewDist s D₁ := by
  have hunauth : ¬ scheme.authorized s := fun hauth => Nat.not_le.mpr hs ((h s).mp hauth)
  exact scheme.viewDist_eq_of_not_authorized hunauth D₀ D₁

/-- Property (2) of a `(k, n)`-threshold scheme (posterior form): conditioning on the shares of
any coalition of size `< k` leaves the prior distribution over secrets unchanged
(`main.tex:367`). -/
theorem IsThresholdScheme.posteriorSecretDist_eq_prior_of_card_lt
    {scheme : Scheme Secret Randomness (Fin n) Share}
    (h : IsThresholdScheme k scheme) {s : Finset (Fin n)} (hs : s.card < k)
    (secretDist : PMF Secret) (v : s → Share)
    (hv : v ∈ (secretDist.bind (scheme.viewDist s)).support) :
    scheme.posteriorSecretDist s secretDist v hv = secretDist := by
  have hunauth : ¬ scheme.authorized s := fun hauth => Nat.not_le.mpr hs ((h s).mp hauth)
  exact scheme.perfectlyPrivate s hunauth secretDist v hv

/-- Integer-division identity for Shamir's robust choice `n = 2k - 1`: `⌊(2k - 1) / 2⌋ = k - 1`
for every `k ≥ 1` (`main.tex:370`). -/
theorem robust_half_destroyed (k : ℕ) (hk : 1 ≤ k) :
    (2 * k - 1) / 2 = k - 1 := by
  omega

/-- In a `(k, 2k - 1)`-threshold scheme (`k ≥ 1`), destroying at most `k - 1` shares leaves an
authorized surviving coalition `destroyedᶜ` (`main.tex:370`). -/
theorem IsThresholdScheme.surviving_authorized_of_destroyed_le
    {scheme : Scheme Secret Randomness (Fin (2 * k - 1)) Share}
    (h : IsThresholdScheme k scheme) (hk : 1 ≤ k)
    {destroyed : Finset (Fin (2 * k - 1))} (hd : destroyed.card ≤ k - 1) :
    scheme.authorized destroyedᶜ := by
  rw [h destroyedᶜ, Finset.card_compl, Fintype.card_fin]
  omega

/-- Fault-tolerant recovery in a `(k, 2k - 1)`-threshold scheme: even if up to `k - 1`
(`= (2k - 1) / 2`) shares are destroyed, the surviving shares reconstruct the secret `D`
(`main.tex:370`). -/
theorem IsThresholdScheme.reconstruct_surviving_of_destroyed_le
    {scheme : Scheme Secret Randomness (Fin (2 * k - 1)) Share}
    (h : IsThresholdScheme k scheme) (hk : 1 ≤ k) (r : Randomness) (D : Secret)
    {destroyed : Finset (Fin (2 * k - 1))} (hd : destroyed.card ≤ k - 1) :
    scheme.reconstruct destroyedᶜ (scheme.view destroyedᶜ r D) = D :=
  scheme.reconstruct_view_eq_secret r D (h.surviving_authorized_of_destroyed_le hk hd)

/-- In a `(k, 2k - 1)`-threshold scheme, any set of at most `k - 1` compromised or destroyed
shares is unauthorized (`main.tex:370`). -/
theorem IsThresholdScheme.destroyed_not_authorized_of_le
    {scheme : Scheme Secret Randomness (Fin (2 * k - 1)) Share}
    (h : IsThresholdScheme k scheme) (hk : 1 ≤ k)
    {destroyed : Finset (Fin (2 * k - 1))} (hd : destroyed.card ≤ k - 1) :
    ¬ scheme.authorized destroyed := by
  rw [h destroyed]
  omega

/-- Sharpness of `(k, 2k - 1)` fault tolerance: if `k` or more shares are destroyed, the
surviving coalition `destroyedᶜ` has fewer than `k` shares and is unauthorized. -/
theorem IsThresholdScheme.surviving_not_authorized_of_destroyed_ge
    {scheme : Scheme Secret Randomness (Fin (2 * k - 1)) Share}
    (h : IsThresholdScheme k scheme) (hk : 1 ≤ k)
    {destroyed : Finset (Fin (2 * k - 1))} (hd : k ≤ destroyed.card) :
    ¬ scheme.authorized destroyedᶜ := by
  rw [h destroyedᶜ, Finset.card_compl, Fintype.card_fin]
  omega

end ThresholdSchemes

section PolynomialInterpolation

/-- Uniqueness of polynomial interpolation (`main.tex:372`): given `k` points `(x_i, y_i)` over a
field `F` with distinct abscissas `x_i`, there is a unique polynomial `q ∈ F[X]` of degree `< k`
(i.e. degree at most `k - 1` for `k ≥ 1`) satisfying `q(x_i) = y_i` for all `i : Fin k`. -/
theorem existsUnique_polynomial_degree_lt_of_eval {F : Type*} [Field F] {k : ℕ}
    (x y : Fin k → F) (hx : Function.Injective x) :
    ∃! q : Polynomial F, q.degree < k ∧ ∀ i : Fin k, q.eval (x i) = y i := by
  refine ⟨Lagrange.interpolate Finset.univ x y, ⟨?_, ?_⟩, ?_⟩
  · have hlt := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin k)))
      (v := x) y hx.injOn
    simpa [Finset.card_univ, Fintype.card_fin] using hlt
  · intro i
    exact Lagrange.eval_interpolate_at_node y hx.injOn (Finset.mem_univ i)
  · rintro q ⟨hdeg, heval⟩
    have hdeg' : q.degree < (Finset.univ : Finset (Fin k)).card := by
      simpa [Finset.card_univ, Fintype.card_fin] using hdeg
    have hinterp : Lagrange.interpolate Finset.univ x (fun i ↦ q.eval (x i)) =
        Lagrange.interpolate Finset.univ x y := by
      congr 1
      funext i
      exact heval i
    exact (Lagrange.eq_interpolate hx.injOn hdeg').trans hinterp

/-- Formalization-note counterexample for the literal wording "of degree `k - 1`" in
`main.tex:372`: for `k = 2` and collinear points `(0, 0)` and `(1, 0)` over `ℚ`, no polynomial of
exact degree `1` passes through both points (the unique degree `< 2` interpolant is `0`, whose
degree is `⊥`). -/
theorem not_exists_exact_degree_pred_on_collinear :
    ¬ ∃ q : Polynomial ℚ, q.degree = (1 : ℕ) ∧ q.eval 0 = 0 ∧ q.eval 1 = 0 := by
  rintro ⟨q, hdeg, h0, h1⟩
  have hlt : q.degree < ({(0 : ℚ), 1} : Finset ℚ).card := by
    have hcard : ({(0 : ℚ), 1} : Finset ℚ).card = 2 := by decide
    rw [hcard, hdeg]
    exact_mod_cast (by decide : 1 < 2)
  have hzero : q = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero ({(0 : ℚ), 1} : Finset ℚ) hlt (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h0
      · exact h1)
  rw [hzero, Polynomial.degree_zero] at hdeg
  exact absurd hdeg (by decide)

end PolynomialInterpolation

section ShamirOverPrimeField

/-- Shamir public parameters over `ℤ_p` (`p` prime) for `n` parties `Fin n` with threshold `k`
(`1 ≤ k ≤ n < p`) and concrete evaluation points `1, 2, ..., n ∈ ℤ_p` (`main.tex:374-378`). -/
@[expose, nolint defsWithUnderscore]
def shamirEvalParams (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p) :
    Shamir.Params (ZMod p) (Fin n) where
  threshold := k - 1
  threshold_lt_card := by
    rw [Fintype.card_fin]
    omega
  point i := ((i.1 + 1 : ℕ) : ZMod p)
  point_injective := by
    intro i j hij
    have hi : i.1 + 1 < p := by omega
    have hj : j.1 + 1 < p := by omega
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext (by omega)
  point_nonzero i := by
    intro hzero
    have hi : i.1 + 1 < p := by omega
    have hval := congrArg ZMod.val hzero
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_zero] at hval
    omega

/-- The Shamir sharing polynomial `q(x) = D + a₁ x + ... + a_{k-1} x^{k-1}` over `ℤ_p` with
constant term `D` (`main.tex:374`). -/
@[nolint defsWithUnderscore]
noncomputable def shamirPoly (p k : ℕ) [Fact p.Prime]
    (D : ZMod p) (coeffs : Fin (k - 1) → ZMod p) : Polynomial (ZMod p) :=
  Shamir.Polynomial.sharingPolynomial D (Shamir.Polynomial.tailPolynomial (k - 1) coeffs)

/-- Evaluating the Shamir sharing polynomial at `0` recovers the secret `D` (`main.tex:380`). -/
@[simp]
theorem shamirPoly_eval_zero (p k : ℕ) [Fact p.Prime]
    (D : ZMod p) (coeffs : Fin (k - 1) → ZMod p) :
    (shamirPoly p k D coeffs).eval 0 = D := by
  simp [shamirPoly]

/-- The constant coefficient `a₀` of `shamirPoly` is the secret `D` (`main.tex:374`). -/
@[simp]
theorem shamirPoly_coeff_zero (p k : ℕ) [Fact p.Prime]
    (D : ZMod p) (coeffs : Fin (k - 1) → ZMod p) :
    (shamirPoly p k D coeffs).coeff 0 = D := by
  exact Shamir.Polynomial.coeff_zero_sharingPolynomial D _

/-- For `1 ≤ k`, `shamirPoly` has degree strictly less than `k` (at most `k - 1`)
(`main.tex:374`). -/
theorem shamirPoly_degree_lt (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (D : ZMod p) (coeffs : Fin (k - 1) → ZMod p) :
    (shamirPoly p k D coeffs).degree < k := by
  have hlt := Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ D (k - 1) coeffs
  have hEq : ((k - 1 : ℕ) : WithBot ℕ) + 1 = (k : WithBot ℕ) := by
    exact_mod_cast Nat.sub_add_cancel hk
  rw [shamirPoly]
  rwa [hEq] at hlt

/-- Canonical Shamir `(k, n)`-threshold secret sharing scheme over `ℤ_p` (`p` prime,
`1 ≤ k ≤ n < p`) evaluated at `1, ..., n` (`main.tex:374-380`), constructed via
`Cslib.Crypto.Protocols.SecretSharing.Shamir.scheme`. -/
@[nolint defsWithUnderscore]
noncomputable def shamirPrimeScheme (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p) :
    Scheme (ZMod p) (Shamir.Randomness (shamirEvalParams p k n hk hkn hnp))
      (Fin n) (ZMod p) :=
  Shamir.scheme (shamirEvalParams p k n hk hkn hnp)

/-- `shamirPrimeScheme` is a `(k, n)`-threshold secret sharing scheme (`main.tex:363-368`). -/
theorem shamirPrimeScheme_isThreshold (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p) :
    IsThresholdScheme k (shamirPrimeScheme p k n hk hkn hnp) := by
  intro s
  rw [shamirPrimeScheme, Shamir.scheme_authorized_iff]
  change k - 1 + 1 ≤ s.card ↔ k ≤ s.card
  rw [Nat.sub_add_cancel hk]

/-- Each share `D_i` equals `q(i + 1)` for the sharing polynomial `q` (`main.tex:377`:
`D₁ = q(1), ..., Dₙ = q(n)`). -/
theorem shamirPrimeScheme_share_eq (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p)
    (coeffs : Shamir.Randomness (shamirEvalParams p k n hk hkn hnp))
    (D : ZMod p) (i : Fin n) :
    (shamirPrimeScheme p k n hk hkn hnp).share coeffs D i =
      (shamirPoly p k D coeffs).eval ((i.1 + 1 : ℕ) : ZMod p) := by
  rfl

/-- Given any subset `s` of at least `k` shares, Lagrange interpolation recovers the entire
sharing polynomial `q(x)` (and therefore all its coefficients `a₀, ..., a_{k-1}`)
(`main.tex:380`). -/
theorem shamirPrimeScheme_interpolate_eq_poly (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p)
    (coeffs : Shamir.Randomness (shamirEvalParams p k n hk hkn hnp))
    (D : ZMod p) {s : Finset (Fin n)} (hs : k ≤ s.card) :
    Lagrange.interpolate s (shamirEvalParams p k n hk hkn hnp).point
        ((shamirPrimeScheme p k n hk hkn hnp).share coeffs D) =
      shamirPoly p k D coeffs := by
  have hdeg : (shamirPoly p k D coeffs).degree < s.card :=
    lt_of_lt_of_le (shamirPoly_degree_lt p k hk D coeffs) (by exact_mod_cast hs)
  have hinj : Set.InjOn (shamirEvalParams p k n hk hkn hnp).point (s : Set (Fin n)) :=
    (shamirEvalParams p k n hk hkn hnp).point_injective.injOn
  exact (Lagrange.eq_interpolate hinj hdeg).symm

/-- Reconstructing from any coalition of at least `k` shares yields `q(0) = D`
(`main.tex:380`). -/
theorem shamirPrimeScheme_reconstruct_eq_eval_zero (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p)
    (coeffs : Shamir.Randomness (shamirEvalParams p k n hk hkn hnp))
    (D : ZMod p) {s : Finset (Fin n)} (hs : k ≤ s.card) :
    (shamirPrimeScheme p k n hk hkn hnp).reconstruct s
        ((shamirPrimeScheme p k n hk hkn hnp).view s coeffs D) = D ∧
      (Lagrange.interpolate s (shamirEvalParams p k n hk hkn hnp).point
        ((shamirPrimeScheme p k n hk hkn hnp).share coeffs D)).eval 0 = D := by
  refine ⟨(shamirPrimeScheme_isThreshold p k n hk hkn hnp).reconstruct_of_card_ge coeffs D hs, ?_⟩
  rw [shamirPrimeScheme_interpolate_eq_poly p k n hk hkn hnp coeffs D hs]
  exact shamirPoly_eval_zero p k D coeffs

/-- Perfect posterior privacy of `shamirPrimeScheme`: coalitions of `< k` parties learn nothing
about the secret `D` (`main.tex:367`). -/
theorem shamirPrimeScheme_perfectlyPrivate (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p) :
    (shamirPrimeScheme p k n hk hkn hnp).PerfectlyPrivate :=
  (shamirPrimeScheme p k n hk hkn hnp).perfectlyPrivate

/-- Uniform unauthorized view distribution for `shamirPrimeScheme` via
`CslibFrontier`'s `Shamir.uniformOfFintype_map_restrict_share`: any coalition of strictly fewer
than `k` parties observes a uniform distribution on `s → ZMod p`, independent of `D`
(`main.tex:367`). -/
theorem shamirPrimeScheme_viewDist_eq_uniform (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p)
    {s : Finset (Fin n)} (hs : s.card < k) (D : ZMod p) :
    (shamirPrimeScheme p k n hk hkn hnp).viewDist s D =
      uniformOfFintype (s → ZMod p) := by
  have hle : s.card ≤ (shamirEvalParams p k n hk hkn hnp).threshold := by
    change s.card ≤ k - 1
    omega
  exact Shamir.uniformOfFintype_map_restrict_share
    (shamirEvalParams p k n hk hkn hnp) s hle D

/-- Shamir's robust `(k, 2k - 1)` key management scheme over `ℤ_p` (`1 ≤ k`, `2k - 1 < p`)
(`main.tex:370`). -/
@[nolint defsWithUnderscore]
noncomputable def shamirRobustPrimeScheme (p k : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkp : 2 * k - 1 < p) :
    Scheme (ZMod p)
      (Shamir.Randomness (shamirEvalParams p k (2 * k - 1) hk (by omega) hkp))
      (Fin (2 * k - 1)) (ZMod p) :=
  shamirPrimeScheme p k (2 * k - 1) hk (by omega) hkp

/-- In `shamirRobustPrimeScheme`, destroying up to `k - 1` (`= (2k - 1) / 2`) shares preserves
exact secret recovery while those `≤ k - 1` shares remain unauthorized (`main.tex:370`). -/
theorem shamirRobustPrimeScheme_faultTolerant (p k : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkp : 2 * k - 1 < p)
    (coeffs : Shamir.Randomness (shamirEvalParams p k (2 * k - 1) hk (by omega) hkp))
    (D : ZMod p) {destroyed : Finset (Fin (2 * k - 1))}
    (hd : destroyed.card ≤ (2 * k - 1) / 2) :
    (shamirRobustPrimeScheme p k hk hkp).reconstruct destroyedᶜ
        ((shamirRobustPrimeScheme p k hk hkp).view destroyedᶜ coeffs D) = D ∧
      ¬ (shamirRobustPrimeScheme p k hk hkp).authorized destroyed := by
  have hthresh := shamirPrimeScheme_isThreshold p k (2 * k - 1) hk (by omega) hkp
  have hd' : destroyed.card ≤ k - 1 := by
    rwa [robust_half_destroyed k hk] at hd
  exact ⟨hthresh.reconstruct_surviving_of_destroyed_le hk coeffs D hd',
    hthresh.destroyed_not_authorized_of_le hk hd'⟩

/-- Section 6.2 (`main.tex:479`) `(k, n - 1)` threshold access-key sharing across `n - 1`
segmented subnetworks holding shares `k_1, ..., k_{n-1}` of the HSM access key `k_n ∈ ℤ_p`. -/
@[nolint defsWithUnderscore]
noncomputable def subnetAccessKeyScheme (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hnp : n - 1 < p) :
    Scheme (ZMod p)
      (Shamir.Randomness (shamirEvalParams p k (n - 1) hk hkn hnp))
      (Fin (n - 1)) (ZMod p) :=
  shamirPrimeScheme p k (n - 1) hk hkn hnp

/-- Any coalition of at least `k` of the `n - 1` subnetworks reconstructs the access key `k_n`,
while any coalition of strictly fewer than `k` subnetworks observes a secret-independent view
(`main.tex:479`). -/
theorem subnetAccessKeyScheme_threshold_security (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hnp : n - 1 < p) :
    IsThresholdScheme k (subnetAccessKeyScheme p k n hk hkn hnp) ∧
      (subnetAccessKeyScheme p k n hk hkn hnp).PerfectlyPrivate :=
  ⟨shamirPrimeScheme_isThreshold p k (n - 1) hk hkn hnp,
    shamirPrimeScheme_perfectlyPrivate p k (n - 1) hk hkn hnp⟩

/-- Non-degenerate ground witness for `shamirRobustPrimeScheme` with `p = 11`, `k = 3`,
`n = 2k - 1 = 5`, secret `D = 7 ∈ ℤ_11`, tail coefficients `(2, 4)` (`q(x) = 7 + 2x + 4x²`),
and destroyed coalition `{0, 4}` of size `2 = 5 / 2`: the surviving coalition `{1, 2, 3}`
reconstructs `7` while `{0, 4}` is unauthorized. -/
theorem shamirRobustPrime_witness_eleven :
    ∃ (hp : Fact (Nat.Prime 11))
      (coeffs : Shamir.Randomness (shamirEvalParams 11 3 5 (by decide) (by decide) (by decide))),
      let D : ZMod 11 := 7
      let destroyed : Finset (Fin 5) := {0, 4}
      IsThresholdScheme 3 (shamirRobustPrimeScheme 11 3 (by decide) (by decide)) ∧
        (shamirRobustPrimeScheme 11 3 (by decide) (by decide)).reconstruct destroyedᶜ
          ((shamirRobustPrimeScheme 11 3 (by decide) (by decide)).view destroyedᶜ coeffs D) = D ∧
        ¬ (shamirRobustPrimeScheme 11 3 (by decide) (by decide)).authorized destroyed := by
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩
  let coeffs : Shamir.Randomness (shamirEvalParams 11 3 5 (by decide) (by decide) (by decide)) :=
    fun i => if i.1 = 0 then (2 : ZMod 11) else (4 : ZMod 11)
  refine ⟨hp, coeffs, ?_, ?_⟩
  · exact shamirPrimeScheme_isThreshold 11 3 5 (by decide) (by decide) (by decide)
  · exact shamirRobustPrimeScheme_faultTolerant 11 3 (by decide) (by decide) coeffs 7 (by decide)

end ShamirOverPrimeField

end Papers.arxiv_2107_00580
