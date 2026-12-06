module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silun Zhang, Thomas Ohlson Timoudas,
and Munther Dahleh, "Network Consensus with Privacy: A Secret Sharing Method",
arXiv:2103.03432 (v1), https://arxiv.org/abs/2103.03432.
Original paper copyright (c) 2021 Silun Zhang, Thomas Ohlson Timoudas, Munther Dahleh,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2103_03432.VandermondeProjection

/-!
# Lagrange Reconstruction, Shamir Non-Disclosure, and Privacy Degree

This module formalizes Lagrange state reconstruction at zero, Shamir information-theoretic
non-disclosure fiber bijections, the privacy degree and exact privacy degree definitions, the
privacy-preserving consensus problem formulation, and the exact privacy degree of polynomial
secret-sharing encoding from Sections II.B, III, and IV.C of Silun Zhang, Thomas Ohlson Timoudas,
and Munther Dahleh, *"Network Consensus with Privacy: A Secret Sharing Method"*
(`arXiv:2103.03432v1`).

## Main declarations

* `lagrangeZeroWeight`, `reconstructState`, `reconstructState_encodeState`: Lagrange weights at
  $\theta = 0$ and exact state reconstruction from any subset of at least $p + 1$ shares.
* `existsUnique_coeff_of_card_eq`, `exists_coeff_of_card_le`, `coeffFiberEquiv`,
  `shamir_secret_sharing_scheme`: Shamir non-disclosure showing that for at most $p$ non-zero
  keys, every candidate state has an affine-isomorphic fiber of consistent coefficients, and the
  $(n, p)$-threshold Shamir secret sharing scheme.
* `HasPrivacyDegree`, `HasExactPrivacyDegree`, `SolvesPrivacyPreservingConsensus`,
  `SolvesPrivacyPreservingAverageConsensus`: privacy degree, exact privacy degree, and consensus
  problem predicates on communication graphs, together with `confidential_incident_edges` and
  `not_hasPrivacyDegree_plaintext_of_adj`.
* `hasPrivacyDegree_encodeState`, `hasExactPrivacyDegree_encodeState`: exact privacy degree $p$ of
  polynomial secret-sharing encoding under distinct non-zero channel keys.
* `HasPrivacyDegreeVec`, `HasExactPrivacyDegreeVec`, `SolvesPrivacyPreservingConsensusVec`,
  `SolvesPrivacyPreservingAverageConsensusVec`, `hasPrivacyDegreeVec_encodeState`,
  `hasExactPrivacyDegreeVec_encodeState`: vector-valued ($\mathbb{R}^d$) extensions for Remark 7.

## Source correspondence

* `shamir_secret_sharing_scheme` ↔ Section II.B, $(n, p)$-threshold Shamir secret sharing
  scheme (lines 380–392)
* `reconstructState`, `reconstructState_encodeState` ↔ Section IV.C, Lemma 5, eq. (11)
* `existsUnique_coeff_of_card_eq`, `exists_coeff_of_card_le`, `coeffFiberEquiv` ↔ Section IV.C,
  proof of Lemma 5 (lines 838–852)
* `HasPrivacyDegree` ↔ Section III.A, Definition 2
* `HasPrivacyDegree.confidential_singleton`, `HasPrivacyDegree.eq_neighborFinset_of_card_gt`,
  `HasPrivacyDegree.confidential_of_ssubset_neighborFinset`,
  `HasPrivacyDegree.confidential_neighborFinset`,
  `HasPrivacyDegree.confidential_incident_edges` ↔ Section III.A, Remark 1 (lines 447–452)
* `not_hasPrivacyDegree_plaintext_of_adj` ↔ Section III.A, sharpness of positive privacy degree
* `HasExactPrivacyDegree` ↔ Section III.A, Definition 3
* `SolvesPrivacyPreservingConsensus`, `SolvesPrivacyPreservingAverageConsensus` ↔ Section III.B,
  Problem 1, eq. (4) (lines 486–515)
* `hasPrivacyDegree_encodeState`, `hasExactPrivacyDegree_encodeState` ↔ Section IV.C, Lemma 5
* `HasPrivacyDegreeVec`, `HasExactPrivacyDegreeVec`, `SolvesPrivacyPreservingConsensusVec`,
  `SolvesPrivacyPreservingAverageConsensusVec`,
  `SolvesPrivacyPreservingAverageConsensusVec.solvesPrivacyPreservingConsensusVec`,
  `hasPrivacyDegreeVec_encodeState`, `hasExactPrivacyDegreeVec_encodeState` ↔ Section III.A–B &
  Section IV.A, Remark 7 (lines 539, 1356–1358)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_03432

open scoped BigOperators Matrix Polynomial

/-! ### Lagrange Reconstruction and Shamir Non-Disclosure -/

section LagrangeAndShamir

variable {M p : ℕ}

/-- The Lagrange interpolation weight at $\theta = 0$ for channel $k \in \mathcal{I}$:
$\frac{\prod_{\ell \in \mathcal{I} \setminus \{k\}} (-s_\ell)}
{\prod_{\ell \in \mathcal{I} \setminus \{k\}} (s_k - s_\ell)}$. -/
noncomputable def lagrangeZeroWeight (s : Fin M → ℝ) (I : Finset (Fin M)) (k : Fin M) : ℝ :=
  (∏ ℓ ∈ I.erase k, (-s ℓ)) / (∏ ℓ ∈ I.erase k, (s k - s ℓ))

theorem lagrangeZeroWeight_def (s : Fin M → ℝ) (I : Finset (Fin M)) (k : Fin M) :
    lagrangeZeroWeight s I k =
      (∏ ℓ ∈ I.erase k, (-s ℓ)) / (∏ ℓ ∈ I.erase k, (s k - s ℓ)) := by rfl

/-- The Lagrange state reconstruction functional evaluating the interpolating polynomial on
channel subset $\mathcal{I}$ at $\theta = 0$. -/
noncomputable def reconstructState (s : Fin M → ℝ) (I : Finset (Fin M)) (r : Fin M → ℝ) : ℝ :=
  ∑ k ∈ I, r k * lagrangeZeroWeight s I k

theorem reconstructState_def (s : Fin M → ℝ) (I : Finset (Fin M)) (r : Fin M → ℝ) :
    reconstructState s I r = ∑ k ∈ I, r k * lagrangeZeroWeight s I k := by rfl

/-- Evaluating `Lagrange.interpolate I s r` at $0$ coincides with `reconstructState s I r`. -/
theorem eval_zero_interpolate_eq_reconstructState (s : Fin M → ℝ) (I : Finset (Fin M))
    (r : Fin M → ℝ) : (Lagrange.interpolate I s r).eval 0 = reconstructState s I r := by
  rw [Lagrange.interpolate_eq_sum, Polynomial.eval_finsetSum, reconstructState_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
    lagrangeZeroWeight_def, div_mul_eq_mul_div, mul_div_assoc]

/-- Lagrange reconstruction formula: if the key sequence $s$ is injective and
$|\mathcal{I}| \ge p + 1$, then `reconstructState s I` exactly recovers the secret state $x$ from
the encoded share vector `encodeState s x a`. -/
theorem reconstructState_encodeState {s : Fin M → ℝ} (hs : Function.Injective s)
    {I : Finset (Fin M)} (hI : p + 1 ≤ I.card) (x : ℝ) (a : Fin p → ℝ) :
    reconstructState s I (encodeState s x a) = x := by
  have hdeg : (encodingPoly x a).degree < ↑I.card :=
    (degree_encodingPoly_lt x a).trans_le (WithBot.coe_le_coe.mpr hI)
  have hinterp : encodingPoly x a = Lagrange.interpolate I s (encodeState s x a) :=
    Lagrange.eq_interpolate_of_eval_eq (encodeState s x a) hs.injOn hdeg
      (fun k _ ↦ (eval_encodingPoly x a (s k)).trans (encodeState_apply s x a k).symm)
  rw [← eval_zero_interpolate_eq_reconstructState, ← hinterp, eval_encodingPoly,
    encodingEval_zero]

/-- Special case of `reconstructState_encodeState` over the full channel set $\mathcal{I} = [M]$
when $p + 1 \le M$. -/
theorem reconstructState_univ_encodeState {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (x : ℝ) (a : Fin p → ℝ) :
    reconstructState s Finset.univ (encodeState s x a) = x :=
  reconstructState_encodeState hs (by simpa using hp) x a

/-- Applying `reconstructState s I` to any vector $\Phi v$ in the column space of
`vandermondeRect s p` (with $|\mathcal{I}| \ge p + 1$) extracts the initial coordinate $v_0$. -/
theorem reconstructState_vandermondeRect_mulVec {s : Fin M → ℝ} (hs : Function.Injective s)
    {I : Finset (Fin M)} (hI : p + 1 ≤ I.card) (v : Fin (p + 1) → ℝ) :
    reconstructState s I ((vandermondeRect s p).mulVec v) = v 0 := by
  have hv : (vandermondeRect s p).mulVec v = encodeState s (v 0) (Fin.tail v) := by
    rw [← vandermondeRect_mulVec_cons, Fin.cons_self_tail]
  rw [hv, reconstructState_encodeState hs hI]

/-- Special case of `reconstructState_vandermondeRect_mulVec` over $\mathcal{I} = [M]$ when
$p + 1 \le M$. -/
theorem reconstructState_univ_vandermondeRect_mulVec {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (v : Fin (p + 1) → ℝ) :
    reconstructState s Finset.univ ((vandermondeRect s p).mulVec v) = v 0 :=
  reconstructState_vandermondeRect_mulVec hs (by simpa using hp) v

/-- Evaluating `reconstructState s I` on the constant-one column `vandermondeCol s 0` over any
non-empty subset $I$ ($1 \le |I|$) yields $1$ when $s$ is injective. -/
theorem reconstructState_vandermondeCol_zero {s : Fin M → ℝ} (hs : Function.Injective s)
    {I : Finset (Fin M)} (hI : 1 ≤ I.card) :
    reconstructState s I (vandermondeCol s 0) = 1 := by
  have hcol : vandermondeCol s 0 = encodeState s 1 (Fin.elim0 : Fin 0 → ℝ) := by
    ext k
    simp [encodingEval_def]
  rw [hcol]
  exact reconstructState_encodeState hs hI 1 Fin.elim0

/-- Evaluating `reconstructState s Finset.univ` on the constant-one column `vandermondeCol s 0`
yields $1$ whenever $s$ is injective and $1 \le M$. -/
theorem reconstructState_univ_vandermondeCol_zero {s : Fin M → ℝ} (hs : Function.Injective s)
    (hM : 1 ≤ M) :
    reconstructState s Finset.univ (vandermondeCol s 0) = 1 :=
  reconstructState_vandermondeCol_zero hs (by simpa using hM)

/-- Linearity of `reconstructState` with respect to vector addition. -/
theorem reconstructState_add (s : Fin M → ℝ) (I : Finset (Fin M)) (r₁ r₂ : Fin M → ℝ) :
    reconstructState s I (r₁ + r₂) = reconstructState s I r₁ + reconstructState s I r₂ := by
  simp only [reconstructState_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `reconstructState` with respect to scalar multiplication. -/
theorem reconstructState_smul (s : Fin M → ℝ) (I : Finset (Fin M)) (c : ℝ) (r : Fin M → ℝ) :
    reconstructState s I (c • r) = c * reconstructState s I r := by
  simp only [reconstructState_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Limit preservation of `reconstructState s I` along convergent channel share sequences. -/
theorem tendsto_reconstructState (s : Fin M → ℝ) (I : Finset (Fin M))
    {r : ℕ → Fin M → ℝ} {rInf : Fin M → ℝ}
    (h : ∀ k ∈ I, Filter.Tendsto (fun t ↦ r t k) Filter.atTop (nhds (rInf k))) :
    Filter.Tendsto (fun t ↦ reconstructState s I (r t)) Filter.atTop
      (nhds (reconstructState s I rInf)) := by
  simp_rw [reconstructState_def]
  have hsum : ∀ J : Finset (Fin M),
      (∀ k ∈ J, Filter.Tendsto (fun t ↦ r t k) Filter.atTop (nhds (rInf k))) →
      Filter.Tendsto (fun t ↦ ∑ k ∈ J, r t k * lagrangeZeroWeight s I k) Filter.atTop
        (nhds (∑ k ∈ J, rInf k * lagrangeZeroWeight s I k)) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | insert k J hk ih =>
      intro hJ
      simp_rw [Finset.sum_insert hk]
      exact ((hJ k (Finset.mem_insert_self k J)).mul tendsto_const_nhds).add
        (ih fun j hj ↦ hJ j (Finset.mem_insert_of_mem hj))
  exact hsum I h

/-- For an index set $I \subseteq \mathrm{Fin}\,M$ of cardinality $p$ with injective non-zero keys
$s_k \ne 0$, the unique coefficient vector $a' \in \mathbb{R}^p$ whose encoding polynomial with
constant term $x'$ interpolates $r_k$ on $k \in I$. -/
noncomputable def uniqueCoeffOfCardEq (s : Fin M → ℝ) {I : Finset (Fin M)} (hI : I.card = p)
    (r : Fin M → ℝ) (x' : ℝ) : Fin p → ℝ :=
  let e : Fin p ≃ I := (I.equivFinOfCardEq hI).symm
  let u : Fin p → ℝ := fun i ↦ s (e i).1
  (Matrix.vandermonde u)⁻¹.mulVec (fun i ↦ (r (e i).1 - x') / u i)

theorem uniqueCoeffOfCardEq_def (s : Fin M → ℝ) {I : Finset (Fin M)} (hI : I.card = p)
    (r : Fin M → ℝ) (x' : ℝ) :
    uniqueCoeffOfCardEq s hI r x' =
      let e : Fin p ≃ I := (I.equivFinOfCardEq hI).symm
      let u : Fin p → ℝ := fun i ↦ s (e i).1
      (Matrix.vandermonde u)⁻¹.mulVec (fun i ↦ (r (e i).1 - x') / u i) := by rfl

private lemma encodingEval_eq_iff_vandermonde_mulVec {s : Fin M → ℝ} (hs : Function.Injective s)
    {I : Finset (Fin M)} (hs0 : ∀ k ∈ I, s k ≠ 0) (hI : I.card = p)
    (r : Fin M → ℝ) (x' : ℝ) (a' : Fin p → ℝ) :
    (∀ k ∈ I, encodingEval x' a' (s k) = r k) ↔ a' = uniqueCoeffOfCardEq s hI r x' := by
  let e : Fin p ≃ I := (I.equivFinOfCardEq hI).symm
  let u : Fin p → ℝ := fun i ↦ s (e i).1
  have hu_inj : Function.Injective u := fun i j hij ↦ e.injective (Subtype.ext (hs hij))
  have hu0 : ∀ i : Fin p, u i ≠ 0 := fun i ↦ hs0 (e i).1 (e i).2
  have hdet : IsUnit (Matrix.vandermonde u).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hu_inj)
  have hpoint : ∀ i : Fin p, encodingEval x' a' (u i) = r (e i).1 ↔
      (Matrix.vandermonde u).mulVec a' i = (r (e i).1 - x') / u i := by
    intro i
    rw [encodingEval_def, Matrix.mulVec, dotProduct]
    have hsum : (∑ ℓ : Fin p, a' ℓ * u i ^ (ℓ.1 + 1)) =
        u i * ∑ ℓ : Fin p, Matrix.vandermonde u i ℓ * a' ℓ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Matrix.vandermonde_apply, pow_succ]
      ring
    rw [hsum, eq_div_iff (hu0 i)]
    constructor <;> intro h <;> linarith
  have hall : (∀ k ∈ I, encodingEval x' a' (s k) = r k) ↔
      ∀ i : Fin p, encodingEval x' a' (u i) = r (e i).1 :=
    ⟨fun h i ↦ h (e i).1 (e i).2, fun h k hk ↦ by simpa [u] using h (e.symm ⟨k, hk⟩)⟩
  rw [hall]
  simp_rw [hpoint, ← funext_iff]
  rw [uniqueCoeffOfCardEq_def]
  dsimp only [e, u]
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Shamir non-disclosure for $|\mathcal{I}| = p$: if the key sequence $s$ is injective,
$s_k \ne 0$ for all $k \in \mathcal{I}$, and $|\mathcal{I}| = p$, then for every observed share
vector $r \in \mathbb{R}^M$ and every candidate state $x' \in \mathbb{R}$, there exists a unique
coefficient vector $a' \in \mathbb{R}^p$ whose encoding polynomial with constant term $x'$
evaluates to $r_k$ at $s_k$ for all $k \in \mathcal{I}$. -/
theorem existsUnique_coeff_of_card_eq {s : Fin M → ℝ} (hs : Function.Injective s)
    {I : Finset (Fin M)} (hs0 : ∀ k ∈ I, s k ≠ 0) (hI : I.card = p)
    (r : Fin M → ℝ) (x' : ℝ) :
    ∃! a' : Fin p → ℝ, ∀ k ∈ I, encodingEval x' a' (s k) = r k :=
  ⟨uniqueCoeffOfCardEq s hI r x',
    (encodingEval_eq_iff_vandermonde_mulVec hs hs0 hI r x' _).mpr rfl,
    fun a' ha' ↦ (encodingEval_eq_iff_vandermonde_mulVec hs hs0 hI r x' a').mp ha'⟩

/-- Zero-padded canonical coefficient vector in $\mathbb{R}^p$ for an index set
$I \subseteq \mathrm{Fin}\,M$ of cardinality $|I| \le p$, interpolating $r_k$ on $k \in I$ with
constant term $x'$. -/
noncomputable def canonicalCoeffOfCardLe (s : Fin M → ℝ) (I : Finset (Fin M)) (p : ℕ)
    (r : Fin M → ℝ) (x' : ℝ) : Fin p → ℝ :=
  fun ℓ ↦ if h : ℓ.1 < I.card then uniqueCoeffOfCardEq s rfl r x' ⟨ℓ.1, h⟩ else 0

theorem canonicalCoeffOfCardLe_def (s : Fin M → ℝ) (I : Finset (Fin M)) (p : ℕ)
    (r : Fin M → ℝ) (x' : ℝ) :
    canonicalCoeffOfCardLe s I p r x' =
      fun ℓ ↦ if h : ℓ.1 < I.card then uniqueCoeffOfCardEq s rfl r x' ⟨ℓ.1, h⟩ else 0 := by rfl

@[simp, grind =]
theorem canonicalCoeffOfCardLe_apply (s : Fin M → ℝ) (I : Finset (Fin M)) (p : ℕ)
    (r : Fin M → ℝ) (x' : ℝ) (ℓ : Fin p) :
    canonicalCoeffOfCardLe s I p r x' ℓ =
      if h : ℓ.1 < I.card then uniqueCoeffOfCardEq s rfl r x' ⟨ℓ.1, h⟩ else 0 := by rfl

/-- The canonical coefficient vector `canonicalCoeffOfCardLe` evaluates to $r_k$ at every $s_k$
for $k \in I$ whenever $I.\mathrm{card} \le p$. -/
theorem encodingEval_canonicalCoeffOfCardLe {s : Fin M → ℝ} (hs : Function.Injective s)
    {I : Finset (Fin M)} (hs0 : ∀ k ∈ I, s k ≠ 0) (hI : I.card ≤ p)
    (r : Fin M → ℝ) (x' : ℝ) :
    ∀ k ∈ I, encodingEval x' (canonicalCoeffOfCardLe s I p r x') (s k) = r k := by
  intro k hk
  have hspec :=
    (encodingEval_eq_iff_vandermonde_mulVec hs hs0 (rfl : I.card = I.card) r x'
      (uniqueCoeffOfCardEq s rfl r x')).mpr rfl k hk
  rw [← hspec, encodingEval_def, encodingEval_def]
  congr 1
  let S : Finset (Fin p) := Finset.univ.image (Fin.castLE hI)
  have hsub : (∑ ℓ : Fin p, canonicalCoeffOfCardLe s I p r x' ℓ * s k ^ (ℓ.1 + 1)) =
      ∑ ℓ ∈ S, canonicalCoeffOfCardLe s I p r x' ℓ * s k ^ (ℓ.1 + 1) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun ℓ _ hnot ↦ ?_
    have hge : ¬ ℓ.1 < I.card := fun hlt ↦
      hnot (Finset.mem_image.mpr ⟨⟨ℓ.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [hge]
  rw [hsub, Finset.sum_image (fun i _ j _ hij ↦ Fin.castLE_injective hI hij)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.2]

/-- Shamir non-disclosure existence for $|\mathcal{I}| \le p$: if the key sequence $s$ is
injective, $s_k \ne 0$ for all $k \in \mathcal{I}$, and $|\mathcal{I}| \le p$, then for every
observed share vector $r \in \mathbb{R}^M$ and every candidate state $x' \in \mathbb{R}$, there
exists a coefficient vector $a' \in \mathbb{R}^p$ whose encoding polynomial with constant term
$x'$ evaluates to $r_k$ at $s_k$ for all $k \in \mathcal{I}$. -/
theorem exists_coeff_of_card_le {s : Fin M → ℝ} (hs : Function.Injective s)
    {I : Finset (Fin M)} (hs0 : ∀ k ∈ I, s k ≠ 0) (hI : I.card ≤ p)
    (r : Fin M → ℝ) (x' : ℝ) :
    ∃ a' : Fin p → ℝ, ∀ k ∈ I, encodingEval x' a' (s k) = r k :=
  ⟨canonicalCoeffOfCardLe s I p r x', encodingEval_canonicalCoeffOfCardLe hs hs0 hI r x'⟩

/-- Explicit affine-translation bijection between the fiber of degree-$\le p$ polynomial
coefficients consistent with candidate state $x_1'$ and the fiber consistent with candidate state
$x_2'$ given shares $r$ on $I$ ($|I| \le p$). -/
noncomputable def coeffFiberEquiv {s : Fin M → ℝ} (hs : Function.Injective s)
    {I : Finset (Fin M)} (hs0 : ∀ k ∈ I, s k ≠ 0) (hI : I.card ≤ p)
    (r : Fin M → ℝ) (x₁' x₂' : ℝ) :
    {a' : Fin p → ℝ // ∀ k ∈ I, encodingEval x₁' a' (s k) = r k} ≃
      {a' : Fin p → ℝ // ∀ k ∈ I, encodingEval x₂' a' (s k) = r k} :=
  let δ : Fin p → ℝ := canonicalCoeffOfCardLe s I p 0 (x₂' - x₁')
  have hδ : ∀ k ∈ I, encodingEval (x₂' - x₁') δ (s k) = 0 :=
    encodingEval_canonicalCoeffOfCardLe hs hs0 hI 0 (x₂' - x₁')
  { toFun := fun a ↦
      ⟨a.1 + δ, fun k hk ↦ by
        have h1 := a.2 k hk
        have h2 := hδ k hk
        have hadd := encodingEval_add x₁' (x₂' - x₁') a.1 δ (s k)
        rw [add_sub_cancel] at hadd
        linarith⟩
    invFun := fun a ↦
      ⟨a.1 - δ, fun k hk ↦ by
        have h1 := a.2 k hk
        have h2 := hδ k hk
        have hadd := encodingEval_add x₁' (x₂' - x₁') (a.1 - δ) δ (s k)
        rw [add_sub_cancel, sub_add_cancel] at hadd
        linarith⟩
    left_inv := fun a ↦ Subtype.ext (add_sub_cancel_right a.1 δ)
    right_inv := fun a ↦ Subtype.ext (sub_add_cancel a.1 δ) }

@[simp, grind =]
theorem coeffFiberEquiv_apply_coe {s : Fin M → ℝ} (hs : Function.Injective s)
    {I : Finset (Fin M)} (hs0 : ∀ k ∈ I, s k ≠ 0) (hI : I.card ≤ p)
    (r : Fin M → ℝ) (x₁' x₂' : ℝ)
    (a : {a' : Fin p → ℝ // ∀ k ∈ I, encodingEval x₁' a' (s k) = r k}) :
    (coeffFiberEquiv hs hs0 hI r x₁' x₂' a : Fin p → ℝ) =
      a.1 + canonicalCoeffOfCardLe s I p 0 (x₂' - x₁') := by rfl

@[simp, grind =]
theorem coeffFiberEquiv_symm_apply_coe {s : Fin M → ℝ} (hs : Function.Injective s)
    {I : Finset (Fin M)} (hs0 : ∀ k ∈ I, s k ≠ 0) (hI : I.card ≤ p)
    (r : Fin M → ℝ) (x₁' x₂' : ℝ)
    (a : {a' : Fin p → ℝ // ∀ k ∈ I, encodingEval x₂' a' (s k) = r k}) :
    ((coeffFiberEquiv hs hs0 hI r x₁' x₂').symm a : Fin p → ℝ) =
      a.1 - canonicalCoeffOfCardLe s I p 0 (x₂' - x₁') := by rfl

/-- The $(n, p)$-threshold Shamir secret sharing scheme for $1 \le p \le n$ with distinct
non-zero evaluation points $s : \mathrm{Fin}\,n \to \mathbb{R}$, secret $S \in \mathbb{R}$, and
random polynomial coefficients $a : \mathrm{Fin}\,(p - 1) \to \mathbb{R}$:
(1) Reconstructability: any $p$ shares reconstruct $S$ via Lagrange interpolation at $0$;
(2) Information-theoretic non-disclosure: any fewer than $p$ shares admit a consistent coefficient
vector for every candidate secret $S' \in \mathbb{R}$, and any two candidate secrets $S_1', S_2'$
have bijective fibers of consistent coefficient vectors. -/
theorem shamir_secret_sharing_scheme {n p : ℕ} (hp1 : 1 ≤ p) (_hpn : p ≤ n)
    {s : Fin n → ℝ} (hs : Function.Injective s) (hs0 : ∀ k : Fin n, s k ≠ 0)
    (S : ℝ) (a : Fin (p - 1) → ℝ) :
    (∀ I : Finset (Fin n), I.card = p → reconstructState s I (encodeState s S a) = S) ∧
    (∀ I : Finset (Fin n), I.card < p →
      (∀ S' : ℝ,
        ∃ a' : Fin (p - 1) → ℝ, ∀ k ∈ I, encodeState s S' a' k = encodeState s S a k) ∧
      ∀ S₁' S₂' : ℝ,
        Nonempty
          ({a' : Fin (p - 1) → ℝ // ∀ k ∈ I, encodeState s S₁' a' k = encodeState s S a k} ≃
            {a' : Fin (p - 1) → ℝ // ∀ k ∈ I, encodeState s S₂' a' k = encodeState s S a k})) := by
  refine ⟨fun I hI ↦ reconstructState_encodeState hs (by omega) S a, fun I hI ↦ ⟨fun S' ↦ ?_, ?_⟩⟩
  · obtain ⟨a', ha'⟩ := exists_coeff_of_card_le (I := I) (p := p - 1) hs
      (fun k _ ↦ hs0 k) (Nat.le_sub_one_of_lt hI) (encodeState s S a) S'
    exact ⟨a', fun k hk ↦ by simpa only [encodeState_apply] using ha' k hk⟩
  · intro S₁' S₂'
    have h1 : ∀ a' : Fin (p - 1) → ℝ,
        (∀ k ∈ I, encodeState s S₁' a' k = encodeState s S a k) ↔
          (∀ k ∈ I, encodingEval S₁' a' (s k) = encodeState s S a k) := fun a' ↦ by
      simp_rw [encodeState_apply]
    have h2 : ∀ a' : Fin (p - 1) → ℝ,
        (∀ k ∈ I, encodingEval S₂' a' (s k) = encodeState s S a k) ↔
          (∀ k ∈ I, encodeState s S₂' a' k = encodeState s S a k) := fun a' ↦ by
      simp_rw [encodeState_apply]
    exact ⟨(Equiv.subtypeEquivRight h1).trans
      ((coeffFiberEquiv (I := I) (p := p - 1) hs (fun k _ ↦ hs0 k)
        (Nat.le_sub_one_of_lt hI) (encodeState s S a) S₁' S₂').trans
        (Equiv.subtypeEquivRight h2))⟩

end LagrangeAndShamir

/-! ### Privacy Degree, Exact Privacy Degree, and Consensus Problem Predicates -/

section PrivacyDegreeAndProblem1

variable {N M d : ℕ}

/-- Definition 2 (Section III.A, `privacy.tex:436–440`): a distributed algorithm with edge-message
encoding family `R` has privacy degree $p \in \mathbb{N}^N$ on the communication graph $G$ if for
every agent $i$ and every colluding neighbor subset $I \subseteq \mathcal{N}_i$ with
$|I| \le p_i$, every candidate state $x'$ is consistent with any valid message profile on $I$ and
any two candidate states $x_1', x_2'$ have bijective fibers of consistent secret parameters. -/
def HasPrivacyDegree (G : SimpleGraph (Fin N)) (p : Fin N → ℕ) {α : Fin N → Type*}
    (R : ∀ i : Fin N, ℝ → α i → Fin N → ℝ) : Prop :=
  ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → I.card ≤ p i →
    (∀ (x : ℝ) (a : α i) (x' : ℝ), ∃ a' : α i, ∀ ℓ ∈ I, R i x' a' ℓ = R i x a ℓ) ∧
    ∀ (m : Fin N → ℝ) (x₁' x₂' : ℝ),
      Nonempty ({a' : α i // ∀ ℓ ∈ I, R i x₁' a' ℓ = m ℓ} ≃
        {a' : α i // ∀ ℓ ∈ I, R i x₂' a' ℓ = m ℓ})

theorem hasPrivacyDegree_def (G : SimpleGraph (Fin N)) (p : Fin N → ℕ) {α : Fin N → Type*}
    (R : ∀ i : Fin N, ℝ → α i → Fin N → ℝ) :
    HasPrivacyDegree G p R ↔
      ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → I.card ≤ p i →
        (∀ (x : ℝ) (a : α i) (x' : ℝ), ∃ a' : α i, ∀ ℓ ∈ I, R i x' a' ℓ = R i x a ℓ) ∧
        ∀ (m : Fin N → ℝ) (x₁' x₂' : ℝ),
          Nonempty ({a' : α i // ∀ ℓ ∈ I, R i x₁' a' ℓ = m ℓ} ≃
            {a' : α i // ∀ ℓ ∈ I, R i x₂' a' ℓ = m ℓ}) := by rfl

@[simp, grind =]
theorem hasPrivacyDegree_iff (G : SimpleGraph (Fin N)) (p : Fin N → ℕ) {α : Fin N → Type*}
    (R : ∀ i : Fin N, ℝ → α i → Fin N → ℝ) :
    HasPrivacyDegree G p R ↔
      ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → I.card ≤ p i →
        (∀ (x : ℝ) (a : α i) (x' : ℝ), ∃ a' : α i, ∀ ℓ ∈ I, R i x' a' ℓ = R i x a ℓ) ∧
        ∀ (m : Fin N → ℝ) (x₁' x₂' : ℝ),
          Nonempty ({a' : α i // ∀ ℓ ∈ I, R i x₁' a' ℓ = m ℓ} ≃
            {a' : α i // ∀ ℓ ∈ I, R i x₂' a' ℓ = m ℓ}) := by rfl

/-- For an algorithm of privacy degree $p$, if $p_i > 0$, then the state of agent $i$ stays
confidential to each individual neighbor $j$ of $i$. -/
theorem HasPrivacyDegree.confidential_singleton {G : SimpleGraph (Fin N)} {p : Fin N → ℕ}
    {α : Fin N → Type*} {R : ∀ i : Fin N, ℝ → α i → Fin N → ℝ}
    (hpriv : HasPrivacyDegree G p R) {i j : Fin N} (hp : 0 < p i) (hadj : G.Adj i j) :
    (∀ (x : ℝ) (a : α i) (x' : ℝ), ∃ a' : α i, R i x' a' j = R i x a j) ∧
      ∀ (m : Fin N → ℝ) (x₁' x₂' : ℝ),
        Nonempty ({a' : α i // ∀ ℓ ∈ ({j} : Finset (Fin N)), R i x₁' a' ℓ = m ℓ} ≃
          {a' : α i // ∀ ℓ ∈ ({j} : Finset (Fin N)), R i x₂' a' ℓ = m ℓ}) := by
  have h := hpriv i {j} (fun ℓ hℓ ↦ (Finset.mem_singleton.mp hℓ) ▸ hadj)
    (by simp [Nat.succ_le_of_lt hp])
  refine ⟨fun x a x' ↦ ?_, h.2⟩
  obtain ⟨a', ha'⟩ := h.1 x a x'
  exact ⟨a', ha' j (Finset.mem_singleton_self j)⟩

/-- If $p_i = |\mathcal{N}_i| - 1$, any neighbor subset $I \subseteq \mathcal{N}_i$ exceeding the
threshold $|I| > p_i$ must equal the entire neighborhood $\mathcal{N}_i$. -/
theorem HasPrivacyDegree.eq_neighborFinset_of_card_gt (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {p : Fin N → ℕ} {i : Fin N}
    (hp : p i = (G.neighborFinset i).card - 1) {I : Finset (Fin N)}
    (hI_sub : I ⊆ G.neighborFinset i) (hI_gt : p i < I.card) :
    I = G.neighborFinset i := by
  apply Finset.eq_of_subset_of_card_le hI_sub
  have hle : I.card ≤ (G.neighborFinset i).card := Finset.card_le_card hI_sub
  omega

/-- If $p_i = |\mathcal{N}_i| - 1$, then for any proper subset $I \subsetneq \mathcal{N}_i$, the
messages on $I$ do not disclose the state of agent $i$. -/
theorem HasPrivacyDegree.confidential_of_ssubset_neighborFinset {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] {p : Fin N → ℕ} {α : Fin N → Type*}
    {R : ∀ i : Fin N, ℝ → α i → Fin N → ℝ} (hpriv : HasPrivacyDegree G p R)
    {i : Fin N} (hp : p i = (G.neighborFinset i).card - 1)
    {I : Finset (Fin N)} (hI : I ⊂ G.neighborFinset i) :
    (∀ (x : ℝ) (a : α i) (x' : ℝ), ∃ a' : α i, ∀ ℓ ∈ I, R i x' a' ℓ = R i x a ℓ) ∧
      ∀ (m : Fin N → ℝ) (x₁' x₂' : ℝ),
        Nonempty ({a' : α i // ∀ ℓ ∈ I, R i x₁' a' ℓ = m ℓ} ≃
          {a' : α i // ∀ ℓ ∈ I, R i x₂' a' ℓ = m ℓ}) := by
  have hlt : I.card < (G.neighborFinset i).card := Finset.card_lt_card hI
  exact hpriv i I (fun ℓ hℓ ↦ (G.mem_neighborFinset i ℓ).mp (hI.1 hℓ)) (by omega)

/-- If $p_i \ge |\mathcal{N}_i|$, then the state of agent $i$ stays confidential even when all
neighbors in $\mathcal{N}_i$ collude. -/
theorem HasPrivacyDegree.confidential_neighborFinset {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] {p : Fin N → ℕ} {α : Fin N → Type*}
    {R : ∀ i : Fin N, ℝ → α i → Fin N → ℝ} (hpriv : HasPrivacyDegree G p R)
    {i : Fin N} (hp : (G.neighborFinset i).card ≤ p i) :
    (∀ (x : ℝ) (a : α i) (x' : ℝ),
      ∃ a' : α i, ∀ ℓ ∈ G.neighborFinset i, R i x' a' ℓ = R i x a ℓ) ∧
      ∀ (m : Fin N → ℝ) (x₁' x₂' : ℝ),
        Nonempty ({a' : α i // ∀ ℓ ∈ G.neighborFinset i, R i x₁' a' ℓ = m ℓ} ≃
          {a' : α i // ∀ ℓ ∈ G.neighborFinset i, R i x₂' a' ℓ = m ℓ}) :=
  hpriv i (G.neighborFinset i) (fun ℓ hℓ ↦ (G.mem_neighborFinset i ℓ).mp hℓ) hp

/-- Eavesdropping protection along incident edges: if an adversary wiretaps any finset $E'$ of
at most $p_i$ edges incident to agent $i$, the corresponding neighbor subset $I$ satisfies
$|I| \le p_i$ and the messages on $I$ do not disclose the state of agent $i$. -/
theorem HasPrivacyDegree.confidential_incident_edges {G : SimpleGraph (Fin N)} {p : Fin N → ℕ}
    {α : Fin N → Type*} {R : ∀ i : Fin N, ℝ → α i → Fin N → ℝ}
    (hpriv : HasPrivacyDegree G p R) {i : Fin N} {E' : Finset G.edgeSet}
    (hE' : ∀ e ∈ E', i ∈ (e : Sym2 (Fin N))) (hcard : E'.card ≤ p i) :
    let I : Finset (Fin N) := E'.attach.image (fun e ↦ Sym2.Mem.other (hE' e.1 e.2))
    (∀ (x : ℝ) (a : α i) (x' : ℝ), ∃ a' : α i, ∀ ℓ ∈ I, R i x' a' ℓ = R i x a ℓ) ∧
      ∀ (m : Fin N → ℝ) (x₁' x₂' : ℝ),
        Nonempty ({a' : α i // ∀ ℓ ∈ I, R i x₁' a' ℓ = m ℓ} ≃
          {a' : α i // ∀ ℓ ∈ I, R i x₂' a' ℓ = m ℓ}) := by
  intro I
  have hI_adj : ∀ ℓ ∈ I, G.Adj i ℓ := by
    intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨⟨e, he⟩, _, rfl⟩
    rw [← G.mem_edgeSet, Sym2.other_spec (hE' e he)]
    exact e.2
  have hI_card : I.card ≤ p i :=
    (Finset.card_image_le.trans Finset.card_attach.le).trans hcard
  exact hpriv i I hI_adj hI_card

/-- Sharpness / non-vacuity: if agent $i$ has at least one neighbor $j$ and $p_i \ge 1$, the
plaintext encoding sending $x_i$ directly to every neighbor does not have privacy degree $p$. -/
theorem not_hasPrivacyDegree_plaintext_of_adj {G : SimpleGraph (Fin N)} {p : Fin N → ℕ}
    {i j : Fin N} (hadj : G.Adj i j) (hp : 1 ≤ p i) :
    ¬ HasPrivacyDegree G p (fun (_ : Fin N) (x : ℝ) (_ : Unit) (_ : Fin N) ↦ x) := by
  intro hpriv
  obtain ⟨hnd, _⟩ :=
    hpriv i {j} (fun ℓ hℓ ↦ (Finset.mem_singleton.mp hℓ) ▸ hadj) (by simp [hp])
  obtain ⟨_, ha'⟩ := hnd 0 () 1
  have h10 := ha' j (Finset.mem_singleton_self j)
  norm_num at h10

/-- Definition 3 (Section III.A, `privacy.tex:461–468`): a distributed algorithm with edge-message
encoding family `R` has exact privacy degree $p \in \mathbb{N}^N$ on $G$ if it has privacy degree
$p$ and any neighbor subset $I \subseteq \mathcal{N}_i$ with $|I| \ge p_i + 1$ admits a state
reconstruction functional depending only on the messages on $I$. -/
def HasExactPrivacyDegree (G : SimpleGraph (Fin N)) (p : Fin N → ℕ) {α : Fin N → Type*}
    (R : ∀ i : Fin N, ℝ → α i → Fin N → ℝ) : Prop :=
  HasPrivacyDegree G p R ∧
    ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → p i + 1 ≤ I.card →
      ∃ reconstruct : (Fin N → ℝ) → ℝ,
        (∀ m₁ m₂ : Fin N → ℝ, (∀ ℓ ∈ I, m₁ ℓ = m₂ ℓ) → reconstruct m₁ = reconstruct m₂) ∧
        ∀ (x : ℝ) (a : α i), reconstruct (R i x a) = x

theorem hasExactPrivacyDegree_def (G : SimpleGraph (Fin N)) (p : Fin N → ℕ) {α : Fin N → Type*}
    (R : ∀ i : Fin N, ℝ → α i → Fin N → ℝ) :
    HasExactPrivacyDegree G p R ↔
      HasPrivacyDegree G p R ∧
        ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → p i + 1 ≤ I.card →
          ∃ reconstruct : (Fin N → ℝ) → ℝ,
            (∀ m₁ m₂ : Fin N → ℝ, (∀ ℓ ∈ I, m₁ ℓ = m₂ ℓ) → reconstruct m₁ = reconstruct m₂) ∧
            ∀ (x : ℝ) (a : α i), reconstruct (R i x a) = x := by rfl

@[simp, grind =]
theorem hasExactPrivacyDegree_iff (G : SimpleGraph (Fin N)) (p : Fin N → ℕ) {α : Fin N → Type*}
    (R : ∀ i : Fin N, ℝ → α i → Fin N → ℝ) :
    HasExactPrivacyDegree G p R ↔
      HasPrivacyDegree G p R ∧
        ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → p i + 1 ≤ I.card →
          ∃ reconstruct : (Fin N → ℝ) → ℝ,
            (∀ m₁ m₂ : Fin N → ℝ, (∀ ℓ ∈ I, m₁ ℓ = m₂ ℓ) → reconstruct m₁ = reconstruct m₂) ∧
            ∀ (x : ℝ) (a : α i), reconstruct (R i x a) = x := by rfl

/-- Problem 1 (Section III.B, eq. (4), `privacy.tex:486–501`): a time-indexed distributed consensus
algorithm solves the privacy-preserving consensus problem with exact privacy degree
$p \in \mathbb{N}^N$ and non-constant consensus function $g : \mathbb{R}^N \to \mathbb{R}$ if
`R t` has exact privacy degree $p$ at every time $t$ and every agent's state trajectory converges to
$g(x_0)$. -/
def SolvesPrivacyPreservingConsensus (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, ℝ → α i → Fin N → ℝ)
    (x : (Fin N → ℝ) → ℕ → Fin N → ℝ) (g : (Fin N → ℝ) → ℝ) : Prop :=
  (∀ t : ℕ, HasExactPrivacyDegree G p (R t)) ∧ (¬ ∃ c : ℝ, ∀ x₀ : Fin N → ℝ, g x₀ = c) ∧
    ∀ (x₀ : Fin N → ℝ) (i : Fin N), Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop (nhds (g x₀))

theorem solvesPrivacyPreservingConsensus_def (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, ℝ → α i → Fin N → ℝ)
    (x : (Fin N → ℝ) → ℕ → Fin N → ℝ) (g : (Fin N → ℝ) → ℝ) :
    SolvesPrivacyPreservingConsensus G p R x g ↔
      (∀ t : ℕ, HasExactPrivacyDegree G p (R t)) ∧ (¬ ∃ c : ℝ, ∀ x₀ : Fin N → ℝ, g x₀ = c) ∧
        ∀ (x₀ : Fin N → ℝ) (i : Fin N),
          Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop (nhds (g x₀)) := by rfl

@[simp, grind =]
theorem solvesPrivacyPreservingConsensus_iff (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, ℝ → α i → Fin N → ℝ)
    (x : (Fin N → ℝ) → ℕ → Fin N → ℝ) (g : (Fin N → ℝ) → ℝ) :
    SolvesPrivacyPreservingConsensus G p R x g ↔
      (∀ t : ℕ, HasExactPrivacyDegree G p (R t)) ∧ (¬ ∃ c : ℝ, ∀ x₀ : Fin N → ℝ, g x₀ = c) ∧
        ∀ (x₀ : Fin N → ℝ) (i : Fin N),
          Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop (nhds (g x₀)) := by rfl

/-- Problem 1 (Section III.B, `privacy.tex:510–514`), average-consensus specialization: a
distributed consensus algorithm reaches privacy-preserving average consensus with exact privacy
degree $p \in \mathbb{N}^N$ if `R t` has exact privacy degree $p$ at every time $t$ and every
agent's state converges to $\frac{1}{N} \sum_{j=1}^N x_0(j)$. -/
def SolvesPrivacyPreservingAverageConsensus (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, ℝ → α i → Fin N → ℝ)
    (x : (Fin N → ℝ) → ℕ → Fin N → ℝ) : Prop :=
  (∀ t : ℕ, HasExactPrivacyDegree G p (R t)) ∧
    ∀ (x₀ : Fin N → ℝ) (i : Fin N),
      Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop (nhds ((∑ j : Fin N, x₀ j) / (N : ℝ)))

theorem solvesPrivacyPreservingAverageConsensus_def (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, ℝ → α i → Fin N → ℝ)
    (x : (Fin N → ℝ) → ℕ → Fin N → ℝ) :
    SolvesPrivacyPreservingAverageConsensus G p R x ↔
      (∀ t : ℕ, HasExactPrivacyDegree G p (R t)) ∧
        ∀ (x₀ : Fin N → ℝ) (i : Fin N),
          Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop
            (nhds ((∑ j : Fin N, x₀ j) / (N : ℝ))) := by rfl

@[simp, grind =]
theorem solvesPrivacyPreservingAverageConsensus_iff (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, ℝ → α i → Fin N → ℝ)
    (x : (Fin N → ℝ) → ℕ → Fin N → ℝ) :
    SolvesPrivacyPreservingAverageConsensus G p R x ↔
      (∀ t : ℕ, HasExactPrivacyDegree G p (R t)) ∧
        ∀ (x₀ : Fin N → ℝ) (i : Fin N),
          Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop
            (nhds ((∑ j : Fin N, x₀ j) / (N : ℝ))) := by rfl

/-- In a non-empty network ($N > 0$), solving privacy-preserving average consensus implies solving
privacy-preserving consensus with consensus function
$g(x_0) = \frac{1}{N} \sum_{j=1}^N x_0(j)$. -/
theorem SolvesPrivacyPreservingAverageConsensus.solvesPrivacyPreservingConsensus
    {G : SimpleGraph (Fin N)} {p : Fin N → ℕ} {α : Fin N → Type*}
    {R : ℕ → ∀ i : Fin N, ℝ → α i → Fin N → ℝ} {x : (Fin N → ℝ) → ℕ → Fin N → ℝ}
    (hN : 0 < N) (havg : SolvesPrivacyPreservingAverageConsensus G p R x) :
    SolvesPrivacyPreservingConsensus G p R x (fun x₀ ↦ (∑ j : Fin N, x₀ j) / (N : ℝ)) := by
  refine ⟨havg.1, ?_, havg.2⟩
  rintro ⟨c, hc⟩
  have h0 := hc 0
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_div] at h0
  have h1 := hc (fun _ ↦ 1)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_self hN_ne] at h1
  linarith

/-- Neighbor-indexed Lagrange reconstruction functional on a subset of neighbors
$I \subseteq \mathcal{N}_i$ assigned channels by $c_i : \mathrm{Fin}\,N \to \mathrm{Fin}\,M$. -/
noncomputable def reconstructNeighborState (s : Fin M → ℝ) (ci : Fin N → Fin M)
    (I : Finset (Fin N)) (m : Fin N → ℝ) : ℝ :=
  ∑ ℓ ∈ I, m ℓ * lagrangeZeroWeight s (I.image ci) (ci ℓ)

theorem reconstructNeighborState_def (s : Fin M → ℝ) (ci : Fin N → Fin M)
    (I : Finset (Fin N)) (m : Fin N → ℝ) :
    reconstructNeighborState s ci I m =
      ∑ ℓ ∈ I, m ℓ * lagrangeZeroWeight s (I.image ci) (ci ℓ) := by rfl

/-- If $c_i$ assigns distinct channels to the neighbors in $I$ and $|I| \ge p + 1$, then
`reconstructNeighborState` recovers $x$ from the neighbor messages
$\ell \mapsto \mathrm{encodeState}\,s\,x\,a\,(c_i\,\ell)$. -/
theorem reconstructNeighborState_encodeState {p : ℕ} {s : Fin M → ℝ} (hs : Function.Injective s)
    {ci : Fin N → Fin M} {I : Finset (Fin N)} (hci : Set.InjOn ci I) (hI : p + 1 ≤ I.card)
    (x : ℝ) (a : Fin p → ℝ) :
    reconstructNeighborState s ci I (fun ℓ ↦ encodeState s x a (ci ℓ)) = x := by
  rw [reconstructNeighborState_def]
  have himg : (∑ ℓ ∈ I, encodeState s x a (ci ℓ) * lagrangeZeroWeight s (I.image ci) (ci ℓ)) =
      reconstructState s (I.image ci) (encodeState s x a) := by
    rw [reconstructState_def]
    exact (Finset.sum_image
      (f := fun k ↦ encodeState s x a k * lagrangeZeroWeight s (I.image ci) k) hci).symm
  rw [himg]
  refine reconstructState_encodeState hs ?_ x a
  rwa [Finset.card_image_of_injOn hci]

/-- Under injective non-zero channel keys $s : \mathrm{Fin}\,M \to \mathbb{R}$ and any channel
assignment $c : \mathrm{Fin}\,N \to \mathrm{Fin}\,N \to \mathrm{Fin}\,M$ that assigns distinct
channels to edges incident to each agent $i$, the polynomial secret-sharing encoding
$\ell \mapsto \mathrm{encodeState}\,s\,x_i\,a\,(c_i\,\ell)$ has privacy degree $p$. -/
theorem hasPrivacyDegree_encodeState (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {s : Fin M → ℝ} (hs : Function.Injective s) (hs0 : ∀ k : Fin M, s k ≠ 0)
    {c : Fin N → Fin N → Fin M} (hc : ∀ i : Fin N, Set.InjOn (c i) (G.neighborSet i)) :
    HasPrivacyDegree G p (fun i x (a : Fin (p i) → ℝ) ℓ ↦ encodeState s x a (c i ℓ)) := by
  intro i I hI_adj hI_card
  have hI_sub : (I : Set (Fin N)) ⊆ G.neighborSet i := fun ℓ hℓ ↦
    (G.mem_neighborSet i ℓ).mpr (hI_adj ℓ hℓ)
  have hci : Set.InjOn (c i) I := (hc i).mono hI_sub
  let J : Finset (Fin M) := I.image (c i)
  have hJ_card : J.card ≤ p i := by
    rw [Finset.card_image_of_injOn hci]
    exact hI_card
  have hJ0 : ∀ k ∈ J, s k ≠ 0 := fun k _ ↦ hs0 k
  have hpull : ∀ m : Fin N → ℝ, ∃ r : Fin M → ℝ, ∀ ℓ ∈ I, r (c i ℓ) = m ℓ := by
    intro m
    classical
    refine ⟨fun k ↦ if h : ∃ ℓ ∈ I, c i ℓ = k then m h.choose else 0, fun ℓ hℓ ↦ ?_⟩
    have hex : ∃ ℓ' ∈ I, c i ℓ' = c i ℓ := ⟨ℓ, hℓ, rfl⟩
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg m (hci hex.choose_spec.1 hℓ hex.choose_spec.2)
  have hiff : ∀ (m : Fin N → ℝ) (r : Fin M → ℝ),
      (∀ ℓ ∈ I, r (c i ℓ) = m ℓ) →
        ∀ (x' : ℝ) (a' : Fin (p i) → ℝ),
          (∀ ℓ ∈ I, encodeState s x' a' (c i ℓ) = m ℓ) ↔
            (∀ k ∈ J, encodingEval x' a' (s k) = r k) := by
    intro m r hr x' a'
    refine ⟨fun h k hk ↦ ?_, fun h ℓ hℓ ↦ ?_⟩
    · rcases Finset.mem_image.mp hk with ⟨ℓ, hℓ, rfl⟩
      rw [hr ℓ hℓ, ← encodeState_apply]
      exact h ℓ hℓ
    · rw [← hr ℓ hℓ, encodeState_apply]
      exact h (c i ℓ) (Finset.mem_image_of_mem (c i) hℓ)
  refine ⟨fun x a x' ↦ ?_, fun m x₁' x₂' ↦ ?_⟩
  · obtain ⟨a', ha'⟩ := exists_coeff_of_card_le hs hJ0 hJ_card (encodeState s x a) x'
    exact ⟨a', fun ℓ hℓ ↦ by
      simpa only [encodeState_apply] using ha' (c i ℓ) (Finset.mem_image_of_mem (c i) hℓ)⟩
  · obtain ⟨r, hr⟩ := hpull m
    have e₁ : {a' : Fin (p i) → ℝ // ∀ ℓ ∈ I, encodeState s x₁' a' (c i ℓ) = m ℓ} ≃
        {a' : Fin (p i) → ℝ // ∀ k ∈ J, encodingEval x₁' a' (s k) = r k} :=
      Equiv.subtypeEquivRight (fun a' ↦ hiff m r hr x₁' a')
    have e₂ : {a' : Fin (p i) → ℝ // ∀ k ∈ J, encodingEval x₂' a' (s k) = r k} ≃
        {a' : Fin (p i) → ℝ // ∀ ℓ ∈ I, encodeState s x₂' a' (c i ℓ) = m ℓ} :=
      Equiv.subtypeEquivRight (fun a' ↦ (hiff m r hr x₂' a').symm)
    exact ⟨e₁.trans ((coeffFiberEquiv hs hJ0 hJ_card r x₁' x₂').trans e₂)⟩

/-- Lemma 5 (Section IV.C, eq. (11), `privacy.tex:828–835`): under injective non-zero channel keys
$s : \mathrm{Fin}\,M \to \mathbb{R}$ and any channel assignment
$c : \mathrm{Fin}\,N \to \mathrm{Fin}\,N \to \mathrm{Fin}\,M$ that assigns distinct channels to
edges incident to each agent $i$, the polynomial secret-sharing encoding
$\ell \mapsto \mathrm{encodeState}\,s\,x_i\,a\,(c_i\,\ell)$ has exact privacy degree $p$. -/
theorem hasExactPrivacyDegree_encodeState (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {s : Fin M → ℝ} (hs : Function.Injective s) (hs0 : ∀ k : Fin M, s k ≠ 0)
    {c : Fin N → Fin N → Fin M} (hc : ∀ i : Fin N, Set.InjOn (c i) (G.neighborSet i)) :
    HasExactPrivacyDegree G p (fun i x (a : Fin (p i) → ℝ) ℓ ↦ encodeState s x a (c i ℓ)) := by
  refine ⟨hasPrivacyDegree_encodeState G p hs hs0 hc, fun i I hI_adj hI_card ↦ ?_⟩
  have hI_sub : (I : Set (Fin N)) ⊆ G.neighborSet i := fun ℓ hℓ ↦
    (G.mem_neighborSet i ℓ).mpr (hI_adj ℓ hℓ)
  have hci : Set.InjOn (c i) I := (hc i).mono hI_sub
  refine ⟨reconstructNeighborState s (c i) I, fun m₁ m₂ hm ↦ ?_,
    fun x a ↦ reconstructNeighborState_encodeState hs hci hI_card x a⟩
  rw [reconstructNeighborState_def, reconstructNeighborState_def]
  exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hm ℓ hℓ]

/-! ### Multi-Dimensional Vector Extensions (Remark 7) -/

/-- Vector-valued ($\mathbb{R}^d$) privacy degree predicate: an edge-message encoding family `R`
has privacy degree $p \in \mathbb{N}^N$ on $G$ if for every agent $i$ and every colluding neighbor
subset $I \subseteq \mathcal{N}_i$ with $|I| \le p_i$, every candidate vector state $x'$ is
consistent with any observed vector message profile on $I$ and any two candidate vector states
$x_1', x_2'$ have bijective fibers of consistent secret parameters. -/
def HasPrivacyDegreeVec (G : SimpleGraph (Fin N)) (p : Fin N → ℕ) {α : Fin N → Type*}
    (R : ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ) : Prop :=
  ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → I.card ≤ p i →
    (∀ (x : Fin d → ℝ) (a : α i) (x' : Fin d → ℝ),
      ∃ a' : α i, ∀ ℓ ∈ I, R i x' a' ℓ = R i x a ℓ) ∧
    ∀ (m : Fin N → Fin d → ℝ) (x₁' x₂' : Fin d → ℝ),
      Nonempty ({a' : α i // ∀ ℓ ∈ I, R i x₁' a' ℓ = m ℓ} ≃
        {a' : α i // ∀ ℓ ∈ I, R i x₂' a' ℓ = m ℓ})

theorem hasPrivacyDegreeVec_def (G : SimpleGraph (Fin N)) (p : Fin N → ℕ) {α : Fin N → Type*}
    (R : ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ) :
    HasPrivacyDegreeVec G p R ↔
      ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → I.card ≤ p i →
        (∀ (x : Fin d → ℝ) (a : α i) (x' : Fin d → ℝ),
          ∃ a' : α i, ∀ ℓ ∈ I, R i x' a' ℓ = R i x a ℓ) ∧
        ∀ (m : Fin N → Fin d → ℝ) (x₁' x₂' : Fin d → ℝ),
          Nonempty ({a' : α i // ∀ ℓ ∈ I, R i x₁' a' ℓ = m ℓ} ≃
            {a' : α i // ∀ ℓ ∈ I, R i x₂' a' ℓ = m ℓ}) := by rfl

@[simp, grind =]
theorem hasPrivacyDegreeVec_iff (G : SimpleGraph (Fin N)) (p : Fin N → ℕ) {α : Fin N → Type*}
    (R : ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ) :
    HasPrivacyDegreeVec G p R ↔
      ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → I.card ≤ p i →
        (∀ (x : Fin d → ℝ) (a : α i) (x' : Fin d → ℝ),
          ∃ a' : α i, ∀ ℓ ∈ I, R i x' a' ℓ = R i x a ℓ) ∧
        ∀ (m : Fin N → Fin d → ℝ) (x₁' x₂' : Fin d → ℝ),
          Nonempty ({a' : α i // ∀ ℓ ∈ I, R i x₁' a' ℓ = m ℓ} ≃
            {a' : α i // ∀ ℓ ∈ I, R i x₂' a' ℓ = m ℓ}) := by rfl

/-- Vector-valued ($\mathbb{R}^d$) exact privacy degree predicate: `R` has vector privacy degree
$p \in \mathbb{N}^N$ and every neighbor subset $I \subseteq \mathcal{N}_i$ with $|I| \ge p_i + 1$
admits a vector state reconstruction functional depending only on the messages on $I$. -/
def HasExactPrivacyDegreeVec (G : SimpleGraph (Fin N)) (p : Fin N → ℕ) {α : Fin N → Type*}
    (R : ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ) : Prop :=
  HasPrivacyDegreeVec G p R ∧
    ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → p i + 1 ≤ I.card →
      ∃ reconstruct : (Fin N → Fin d → ℝ) → (Fin d → ℝ),
        (∀ m₁ m₂ : Fin N → Fin d → ℝ,
          (∀ ℓ ∈ I, m₁ ℓ = m₂ ℓ) → reconstruct m₁ = reconstruct m₂) ∧
        ∀ (x : Fin d → ℝ) (a : α i), reconstruct (R i x a) = x

theorem hasExactPrivacyDegreeVec_def (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ) :
    HasExactPrivacyDegreeVec G p R ↔
      HasPrivacyDegreeVec G p R ∧
        ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → p i + 1 ≤ I.card →
          ∃ reconstruct : (Fin N → Fin d → ℝ) → (Fin d → ℝ),
            (∀ m₁ m₂ : Fin N → Fin d → ℝ,
              (∀ ℓ ∈ I, m₁ ℓ = m₂ ℓ) → reconstruct m₁ = reconstruct m₂) ∧
            ∀ (x : Fin d → ℝ) (a : α i), reconstruct (R i x a) = x := by rfl

@[simp, grind =]
theorem hasExactPrivacyDegreeVec_iff (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ) :
    HasExactPrivacyDegreeVec G p R ↔
      HasPrivacyDegreeVec G p R ∧
        ∀ (i : Fin N) (I : Finset (Fin N)), (∀ ℓ ∈ I, G.Adj i ℓ) → p i + 1 ≤ I.card →
          ∃ reconstruct : (Fin N → Fin d → ℝ) → (Fin d → ℝ),
            (∀ m₁ m₂ : Fin N → Fin d → ℝ,
              (∀ ℓ ∈ I, m₁ ℓ = m₂ ℓ) → reconstruct m₁ = reconstruct m₂) ∧
            ∀ (x : Fin d → ℝ) (a : α i), reconstruct (R i x a) = x := by rfl

/-- Vector-valued ($\mathbb{R}^d$) privacy-preserving consensus predicate with exact privacy degree
$p \in \mathbb{N}^N$ and non-constant consensus function
$g : (\mathrm{Fin}\,N \to \mathbb{R}^d) \to \mathbb{R}^d$. -/
def SolvesPrivacyPreservingConsensusVec (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ)
    (x : (Fin N → Fin d → ℝ) → ℕ → Fin N → Fin d → ℝ)
    (g : (Fin N → Fin d → ℝ) → Fin d → ℝ) : Prop :=
  (∀ t : ℕ, HasExactPrivacyDegreeVec G p (R t)) ∧
    (¬ ∃ c : Fin d → ℝ, ∀ x₀ : Fin N → Fin d → ℝ, g x₀ = c) ∧
    ∀ (x₀ : Fin N → Fin d → ℝ) (i : Fin N),
      Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop (nhds (g x₀))

theorem solvesPrivacyPreservingConsensusVec_def (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ)
    (x : (Fin N → Fin d → ℝ) → ℕ → Fin N → Fin d → ℝ)
    (g : (Fin N → Fin d → ℝ) → Fin d → ℝ) :
    SolvesPrivacyPreservingConsensusVec G p R x g ↔
      (∀ t : ℕ, HasExactPrivacyDegreeVec G p (R t)) ∧
        (¬ ∃ c : Fin d → ℝ, ∀ x₀ : Fin N → Fin d → ℝ, g x₀ = c) ∧
        ∀ (x₀ : Fin N → Fin d → ℝ) (i : Fin N),
          Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop (nhds (g x₀)) := by rfl

@[simp, grind =]
theorem solvesPrivacyPreservingConsensusVec_iff (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ)
    (x : (Fin N → Fin d → ℝ) → ℕ → Fin N → Fin d → ℝ)
    (g : (Fin N → Fin d → ℝ) → Fin d → ℝ) :
    SolvesPrivacyPreservingConsensusVec G p R x g ↔
      (∀ t : ℕ, HasExactPrivacyDegreeVec G p (R t)) ∧
        (¬ ∃ c : Fin d → ℝ, ∀ x₀ : Fin N → Fin d → ℝ, g x₀ = c) ∧
        ∀ (x₀ : Fin N → Fin d → ℝ) (i : Fin N),
          Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop (nhds (g x₀)) := by rfl

/-- Vector-valued ($\mathbb{R}^d$) privacy-preserving average consensus predicate with exact
privacy degree $p \in \mathbb{N}^N$: every agent's vector state converges coordinate-wise to
$\frac{1}{N} \sum_{j=1}^N x_0(j)$. -/
def SolvesPrivacyPreservingAverageConsensusVec (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ)
    (x : (Fin N → Fin d → ℝ) → ℕ → Fin N → Fin d → ℝ) : Prop :=
  (∀ t : ℕ, HasExactPrivacyDegreeVec G p (R t)) ∧
    ∀ (x₀ : Fin N → Fin d → ℝ) (i : Fin N),
      Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop
        (nhds (fun coord : Fin d ↦ (∑ j : Fin N, x₀ j coord) / (N : ℝ)))

theorem solvesPrivacyPreservingAverageConsensusVec_def (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ)
    (x : (Fin N → Fin d → ℝ) → ℕ → Fin N → Fin d → ℝ) :
    SolvesPrivacyPreservingAverageConsensusVec G p R x ↔
      (∀ t : ℕ, HasExactPrivacyDegreeVec G p (R t)) ∧
        ∀ (x₀ : Fin N → Fin d → ℝ) (i : Fin N),
          Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop
            (nhds (fun coord : Fin d ↦ (∑ j : Fin N, x₀ j coord) / (N : ℝ))) := by rfl

@[simp, grind =]
theorem solvesPrivacyPreservingAverageConsensusVec_iff (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} (R : ℕ → ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ)
    (x : (Fin N → Fin d → ℝ) → ℕ → Fin N → Fin d → ℝ) :
    SolvesPrivacyPreservingAverageConsensusVec G p R x ↔
      (∀ t : ℕ, HasExactPrivacyDegreeVec G p (R t)) ∧
        ∀ (x₀ : Fin N → Fin d → ℝ) (i : Fin N),
          Filter.Tendsto (fun t ↦ x x₀ t i) Filter.atTop
            (nhds (fun coord : Fin d ↦ (∑ j : Fin N, x₀ j coord) / (N : ℝ))) := by rfl

/-- In a non-empty network ($N > 0$) with positive state dimension ($d > 0$), solving
vector-valued privacy-preserving average consensus implies solving vector-valued privacy-preserving
consensus with consensus function $g(x_0) = \frac{1}{N} \sum_{j=1}^N x_0(j)$. -/
theorem SolvesPrivacyPreservingAverageConsensusVec.solvesPrivacyPreservingConsensusVec
    {G : SimpleGraph (Fin N)} {p : Fin N → ℕ} {α : Fin N → Type*}
    {R : ℕ → ∀ i : Fin N, (Fin d → ℝ) → α i → Fin N → Fin d → ℝ}
    {x : (Fin N → Fin d → ℝ) → ℕ → Fin N → Fin d → ℝ}
    (hN : 0 < N) (hd : 0 < d) (havg : SolvesPrivacyPreservingAverageConsensusVec G p R x) :
    SolvesPrivacyPreservingConsensusVec G p R x
      (fun x₀ coord ↦ (∑ j : Fin N, x₀ j coord) / (N : ℝ)) := by
  refine ⟨havg.1, ?_, havg.2⟩
  rintro ⟨c, hc⟩
  have h0 := congrFun (hc 0) ⟨0, hd⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_div] at h0
  have h1 := congrFun (hc (fun _ _ ↦ 1)) ⟨0, hd⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_self hN_ne] at h1
  linarith

/-- Under injective non-zero channel keys $s : \mathrm{Fin}\,M \to \mathbb{R}$ and any channel
assignment $c : \mathrm{Fin}\,N \to \mathrm{Fin}\,N \to \mathrm{Fin}\,M$ assigning distinct
channels to edges incident to each agent $i$, the coordinate-wise polynomial secret-sharing
encoding has vector privacy degree $p$. -/
theorem hasPrivacyDegreeVec_encodeState (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {s : Fin M → ℝ} (hs : Function.Injective s) (hs0 : ∀ k : Fin M, s k ≠ 0)
    {c : Fin N → Fin N → Fin M} (hc : ∀ i : Fin N, Set.InjOn (c i) (G.neighborSet i)) :
    HasPrivacyDegreeVec G p
      (fun i (x : Fin d → ℝ) (a : Fin d → Fin (p i) → ℝ) ℓ coord ↦
        encodeState s (x coord) (a coord) (c i ℓ)) := by
  have hscalar := hasPrivacyDegree_encodeState G p hs hs0 hc
  intro i I hI_adj hI_card
  obtain ⟨h1, h2⟩ := hscalar i I hI_adj hI_card
  refine ⟨fun x a x' ↦ ?_, fun m x₁' x₂' ↦ ?_⟩
  · choose a' ha' using fun coord ↦ h1 (x coord) (a coord) (x' coord)
    exact ⟨a', fun ℓ hℓ ↦ funext fun coord ↦ ha' coord ℓ hℓ⟩
  · have hiff : ∀ (x' : Fin d → ℝ) (a' : Fin d → Fin (p i) → ℝ),
        (∀ ℓ ∈ I, (fun coord ↦ encodeState s (x' coord) (a' coord) (c i ℓ)) = m ℓ) ↔
          ∀ coord : Fin d, ∀ ℓ ∈ I, encodeState s (x' coord) (a' coord) (c i ℓ) = m ℓ coord := by
      intro x' a'
      simp_rw [funext_iff]
      exact ⟨fun h coord ℓ hℓ ↦ h ℓ hℓ coord, fun h ℓ hℓ coord ↦ h coord ℓ hℓ⟩
    have ecoord : ∀ coord : Fin d,
        {a' : Fin (p i) → ℝ // ∀ ℓ ∈ I, encodeState s (x₁' coord) a' (c i ℓ) = m ℓ coord} ≃
          {a' : Fin (p i) → ℝ // ∀ ℓ ∈ I, encodeState s (x₂' coord) a' (c i ℓ) = m ℓ coord} :=
      fun coord ↦ Classical.choice (h2 (fun ℓ ↦ m ℓ coord) (x₁' coord) (x₂' coord))
    exact ⟨(Equiv.subtypeEquivRight (hiff x₁')).trans
      (Equiv.subtypePiEquivPi.trans
        ((Equiv.piCongrRight ecoord).trans
          (Equiv.subtypePiEquivPi.symm.trans (Equiv.subtypeEquivRight (hiff x₂')).symm)))⟩

/-- Under injective non-zero channel keys $s : \mathrm{Fin}\,M \to \mathbb{R}$ and any channel
assignment $c : \mathrm{Fin}\,N \to \mathrm{Fin}\,N \to \mathrm{Fin}\,M$ assigning distinct
channels to edges incident to each agent $i$, the coordinate-wise polynomial secret-sharing
encoding has vector exact privacy degree $p$. -/
theorem hasExactPrivacyDegreeVec_encodeState (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {s : Fin M → ℝ} (hs : Function.Injective s) (hs0 : ∀ k : Fin M, s k ≠ 0)
    {c : Fin N → Fin N → Fin M} (hc : ∀ i : Fin N, Set.InjOn (c i) (G.neighborSet i)) :
    HasExactPrivacyDegreeVec G p
      (fun i (x : Fin d → ℝ) (a : Fin d → Fin (p i) → ℝ) ℓ coord ↦
        encodeState s (x coord) (a coord) (c i ℓ)) := by
  refine ⟨hasPrivacyDegreeVec_encodeState G p hs hs0 hc, fun i I hI_adj hI_card ↦ ?_⟩
  obtain ⟨recScalar, hloc, hrec⟩ :=
    (hasExactPrivacyDegree_encodeState G p hs hs0 hc).2 i I hI_adj hI_card
  refine ⟨fun m coord ↦ recScalar (fun ℓ ↦ m ℓ coord), fun m₁ m₂ hm ↦ funext fun coord ↦ ?_,
    fun x a ↦ funext fun coord ↦ hrec (x coord) (a coord)⟩
  exact hloc (fun ℓ ↦ m₁ ℓ coord) (fun ℓ ↦ m₂ ℓ coord) fun ℓ hℓ ↦ congrFun (hm ℓ hℓ) coord

end PrivacyDegreeAndProblem1

end Papers.arxiv_2103_03432
