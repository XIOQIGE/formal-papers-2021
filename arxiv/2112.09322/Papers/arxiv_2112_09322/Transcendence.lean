module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashi Chourasiya, Md Kashif Jamal,
   Bibekananda Maji, "A new Ramanujan-type identity for $L(2k+1,\chi_1)$", arXiv:2112.09322,
   https://arxiv.org/abs/2112.09322, DOI: https://doi.org/10.1007/s11139-022-00661-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.ElementaryValues
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2112_09322.RamanujanCorollaries

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Transcendence of Zeta, Hyperbolic-Tangent, and Character-Weighted Grosswald Values

This module formalizes under standard Lean axioms the transcendence corollaries and
Gun-Murty-Rath-type results of Chourasiya, Jamal, and Maji (`arXiv:2112.09322`):

* transcendence over $\mathbb{Q}$ of all even Riemann zeta values $\zeta(2k)$ ($k \ge 1$) and of
  the hyperbolic-tangent series $\sum_{n=0}^\infty \tanh((2n+1)\pi/2)/(2n+1)^{4k+3}$ ($k \ge 0$);
* the normalized Grosswald quotient `grosswaldQuotientG p k z` ($\mathfrak{G}_{2k+1, \chi_1}(z)$),
  the modular difference `grosswaldDiff p k z`
  ($(z p)^{2k} \mathfrak{F}_{2k+1, \chi_1}(-1/(p^2 z)) - \mathfrak{F}_{2k+1, \chi_1}(z)$), and the
  parity indicator `parityDelta k` ($\delta_k \in \{0, 1\}$);
* unconditional proof that as $z$ ranges over algebraic points in the upper half-plane with
  $(p z)^{2k} \ne 1$, the values $\mathfrak{G}_{2k+1, \chi_1}(z)$ include at most one algebraic
  number over $\mathbb{Q}$;
* unconditional proof for every integer $k \ge 0$ and prime $p$ (combining Lindemann-Weierstrass
  transcendence of $i \pi$ and principal logarithms of algebraic numbers with the unconditional
  common-root theorem `ramanujanTypePoly_common_roots_uhp_prime` from `RamanujanPolynomials.lean`)
  that at most $2k + \delta_k$ algebraic points $z \in \mathbb{H}$ fail to make
  $(z p)^{2k} \mathfrak{F}_{2k+1, \chi_1}(-1/(p^2 z)) - \mathfrak{F}_{2k+1, \chi_1}(z)$
  transcendental over $\mathbb{Q}$, and hence at most $2k + \delta_k$ algebraic points
  $z \in \mathbb{H}$ make both $\mathfrak{F}_{2k+1, \chi_1}(z)$ and
  $\mathfrak{F}_{2k+1, \chi_1}(-1/(p^2 z))$ algebraic over $\mathbb{Q}$;
* intended-domain sharpness and non-vacuity witnesses: exact identification of the $k = 0$
  exceptional locus as the singleton $\{i / p\}$ (attaining $2 \cdot 0 + \delta_0 = 1$),
  membership of $i / p$ in the exceptional set for every even $k \ge 0$, and concrete joint
  inhabitation of the quotient domain at $(p, k, z) = (3, 2, 2 i / 3)$.

## Main declarations

In `namespace Papers.arxiv_2112_09322`:
* `transcendental_riemannZeta_even`, `transcendental_tsum_tanh_odd_pi_div_two`: transcendence over
  $\mathbb{Q}$ of $\zeta(2k)$ ($k \ge 1$) and
  $\sum_{n=0}^\infty \tanh((2n+1)\pi/2)/(2n+1)^{4k+3}$ ($k \ge 0$).
* `grosswaldDiff`, `grosswaldQuotientG`, `grosswaldQuotientG_eq`: modular difference and quotient
  $\mathfrak{G}_{2k+1, \chi_1}(z)$ and its $L$-value plus rational-function expansion.
* `parityDelta`, `parityDelta_zero`, `parityDelta_of_dvd`, `parityDelta_of_not_dvd`: parity
  indicator $\delta_k$.
* `subsingleton_algebraic_grosswaldQuotientG`,
  `finite_and_ncard_algebraic_grosswaldQuotientG_le_one`: at most one algebraic value of
  $\mathfrak{G}_{2k+1, \chi_1}(z)$ on $\{z \in \mathbb{H} \cap \overline{\mathbb{Q}} \mid
  (p z)^{2k} \ne 1\}$.
* `finite_and_ncard_grosswald_diff_not_transcendental_le`,
  `finite_and_ncard_grosswald_diff_isAlgebraic_le`,
  `finite_and_ncard_grosswald_both_algebraic_le`: unconditional $2k + \delta_k$ finiteness and
  cardinality bounds on algebraic exceptions in $\mathbb{H} \cap \overline{\mathbb{Q}}$.
* `grosswald_diff_isAlgebraic_zero_eq_singleton`, `ncard_grosswald_diff_isAlgebraic_zero`,
  `grosswaldDiff_I_div_prime_of_even`, `mem_grosswald_diff_isAlgebraic_of_even`,
  `nonempty_prop_domain_three_two`: sharpness and intended-domain non-vacuity witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09322`):
* Section 1, p. 2 (line 148, transcendence of $\zeta(2k)$): `transcendental_riemannZeta_even`.
* Section 2, p. 5 (line 274, transcendence of the Corollary 2.2 $\tanh$ series):
  `transcendental_tsum_tanh_odd_pi_div_two`.
* Section 2.1, Eq. (2.15) and Section 4, Eqs. (4.26)-(4.27)
  (lines 682-684): `grosswaldQuotientG`, `grosswaldQuotientG_eq`.
* Section 2.1, Proposition 2.11 and Section 4 proof (lines 679-691):
  `subsingleton_algebraic_grosswaldQuotientG`,
  `finite_and_ncard_algebraic_grosswaldQuotientG_le_one`.
* Section 2.1, Theorem 2.12 (`\label{thm_gmr_exception}`, Eq. (2.17)) and Section 4 proof
  (lines 695-718), rendered unconditional via Conjecture 2.10's proof in
  `RamanujanPolynomials.lean`: `parityDelta`, `grosswaldDiff`,
  `finite_and_ncard_grosswald_diff_not_transcendental_le`,
  `finite_and_ncard_grosswald_diff_isAlgebraic_le`,
  `finite_and_ncard_grosswald_both_algebraic_le`,
  `grosswald_diff_isAlgebraic_zero_eq_singleton`.

## Formalization Notes

None (note that in the proof of Theorem 2.12 on lines 696, 709, and 715 of `main.tex`,
$\mathbb{H} \cup \overline{\mathbb{Q}}$ is a harmless typographical slip for the statement's
$\mathbb{H} \cap \overline{\mathbb{Q}}$ on lines 422-426 and 697-700; Theorem 2.12's statement
itself is proved unconditionally as written, including the $k = 0$ boundary case via
Corollary 2.7).
-/

@[expose] public section

namespace Papers.arxiv_2112_09322

/-! ### Section 1: Private algebraicity, transcendence, and root-counting helpers -/

private lemma isAlgebraic_div {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (a / b) :=
  div_eq_mul_inv a b ▸ ha.mul hb.inv

private lemma isAlgebraic_aeval_rat {z : ℂ} (hz : IsAlgebraic ℚ z) (P : Polynomial ℚ) :
    IsAlgebraic ℚ (Polynomial.aeval z P) := by
  let z' : Subalgebra.algebraicClosure ℚ ℂ := ⟨z, hz⟩
  have hcoe : (↑(Polynomial.aeval z' P) : ℂ) = Polynomial.aeval z P :=
    (Subalgebra.aeval_coe (Subalgebra.algebraicClosure ℚ ℂ) z' P).symm
  exact hcoe ▸ (Polynomial.aeval z' P).2

private lemma isAlgebraic_complex_I : IsAlgebraic ℚ Complex.I :=
  (Complex.isIntegral_I ℚ).isAlgebraic

private lemma transcendental_two_pi_I_odd_pow (k : ℕ) :
    Transcendental ℚ ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1)) := by
  intro hpow
  have hu : IsAlgebraic ℚ (2 * (Real.pi : ℂ) * Complex.I) :=
    hpow.of_pow (by omega : 0 < 2 * k + 1)
  have hIpi : Complex.I * (Real.pi : ℂ) = (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp
  exact Complex.transcendental_rat_I_mul_pi (hIpi ▸ (isAlgebraic_natCast 2).inv.mul hu)

private lemma ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ≠ 0 :=
  fun h ↦ by simp [h] at hz

private lemma im_I_div_natCast_pos {p : ℕ} (hp : 0 < p) :
    0 < (Complex.I / (p : ℂ)).im := by
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.I_im]
  exact div_pos one_pos (Nat.cast_pos.mpr hp)

private lemma finite_and_ncard_le_of_subset_isRoot {P : Polynomial ℂ} (hP : P ≠ 0) {S : Set ℂ}
    (hS : ∀ z ∈ S, P.IsRoot z) :
    S.Finite ∧ S.ncard ≤ P.natDegree := by
  classical
  have hsub : S ⊆ (P.roots.toFinset : Set ℂ) := fun z hz ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hS z hz
  have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  refine ⟨hfin.subset hsub, ?_⟩
  calc S.ncard
      ≤ (P.roots.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub hfin
    _ = P.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P

/-! ### Section 2: Grosswald modular difference, Grosswald quotient, and parity indicator -/

/-- The modular difference
$(z p)^{2k} \mathfrak{F}_{2k+1, \chi_1}(-1/(p^2 z)) - \mathfrak{F}_{2k+1, \chi_1}(z)$ associated
with modulus $p$ and nonnegative integer parameter $k$. -/
noncomputable def grosswaldDiff (p k : ℕ) (z : ℂ) : ℂ :=
  (z * (p : ℂ)) ^ (2 * k) *
      grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
    grosswaldCharSeries p (2 * (k : ℂ) + 1) z

/-- Definitional unfolding of `grosswaldDiff`. -/
theorem grosswaldDiff_def (p k : ℕ) (z : ℂ) :
    grosswaldDiff p k z =
      (z * (p : ℂ)) ^ (2 * k) *
          grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
        grosswaldCharSeries p (2 * (k : ℂ) + 1) z := rfl

/-- Normalized Grosswald quotient
$$\mathfrak{G}_{2k+1, \chi_1}(z) =
  \frac{(z p)^{2k} \mathfrak{F}_{2k+1, \chi_1}(-1/(p^2 z)) - \mathfrak{F}_{2k+1, \chi_1}(z)}
       {(p z)^{2k} - 1}$$
associated with modulus $p$ and parameter $k$. -/
noncomputable def grosswaldQuotientG (p k : ℕ) (z : ℂ) : ℂ :=
  ((z * (p : ℂ)) ^ (2 * k) *
      grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
    grosswaldCharSeries p (2 * (k : ℂ) + 1) z) /
  (((p : ℂ) * z) ^ (2 * k) - 1)

/-- Definitional unfolding of `grosswaldQuotientG`. -/
theorem grosswaldQuotientG_def (p k : ℕ) (z : ℂ) :
    grosswaldQuotientG p k z =
      ((z * (p : ℂ)) ^ (2 * k) *
          grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
        grosswaldCharSeries p (2 * (k : ℂ) + 1) z) /
      (((p : ℂ) * z) ^ (2 * k) - 1) := rfl

/-- Quotient relation expressing `grosswaldQuotientG` in terms of `grosswaldDiff`. -/
theorem grosswaldQuotientG_eq_div (p k : ℕ) (z : ℂ) :
    grosswaldQuotientG p k z = grosswaldDiff p k z / (((p : ℂ) * z) ^ (2 * k) - 1) := rfl

/-- For a prime $p$, integer $k \ge 1$, and $z$ in the upper half-plane $\mathrm{Im}(z) > 0$ with
$(p z)^{2k} \ne 1$, the normalized Grosswald quotient decomposes as
$$\mathfrak{G}_{2k+1, \chi_1}(z) =
  \frac{p - 1}{2}\,L(2k + 1, \chi_1)
  + \frac{(2\pi i)^{2k+1}}{2 z p^{2k+2}}\,\frac{\mathfrak{R}_{2k+1, p}(z)}{(p z)^{2k} - 1}.$$ -/
theorem grosswaldQuotientG_eq {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : 0 < z.im) (hpz : ((p : ℂ) * z) ^ (2 * k) ≠ 1) :
    grosswaldQuotientG p k z =
      ((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1) +
        (2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z * (p : ℂ) ^ (2 * k + 2)) *
          (Polynomial.aeval z (ramanujanTypePoly p k) / (((p : ℂ) * z) ^ (2 * k) - 1)) := by
  have hsub : ((p : ℂ) * z) ^ (2 * k) - 1 ≠ 0 := sub_ne_zero.mpr hpz
  rw [grosswaldQuotientG_def, grosswald_char_analogue hk hz, mul_comm z (p : ℂ), add_div,
    mul_div_cancel_right₀ _ hsub, mul_div_assoc]

/-- Parity indicator $\delta_k$, equal to $0$ when $\gcd(k, 2) = 1$ (odd $k$) and $1$ when
$\gcd(k, 2) = 2$ (even $k$). -/
def parityDelta (k : ℕ) : ℕ :=
  if Nat.gcd k 2 = 1 then 0 else 1

/-- Definitional unfolding of `parityDelta`. -/
theorem parityDelta_def (k : ℕ) :
    parityDelta k = if Nat.gcd k 2 = 1 then 0 else 1 := rfl

/-- At $k = 0$, the parity indicator evaluates to $1$. -/
@[simp, grind =]
theorem parityDelta_zero : parityDelta 0 = 1 := rfl

/-- When $2 \mid k$, the parity indicator $\delta_k$ equals $1$. -/
theorem parityDelta_of_dvd {k : ℕ} (h : 2 ∣ k) : parityDelta k = 1 := by
  have hgcd : Nat.gcd k 2 = 2 := Nat.gcd_eq_right h
  simp [parityDelta, hgcd]

/-- When $2 \nmid k$, the parity indicator $\delta_k$ equals $0$. -/
theorem parityDelta_of_not_dvd {k : ℕ} (h : ¬ 2 ∣ k) : parityDelta k = 0 := by
  have hcop : Nat.Coprime k 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm
  simp [parityDelta, hcop.gcd_eq_one]

/-! ### Section 3: At most one algebraic value of $\mathfrak{G}_{2k+1, \chi_1}$ -/

/-- For any prime $p$ and natural number $k$, the set of values over $\mathbb{Q}$-algebraic points
$z$ in the upper half-plane $\mathrm{Im}(z) > 0$ with $(p z)^{2k} \ne 1$ at which
`grosswaldQuotientG p k z` is algebraic over $\mathbb{Q}$ contains at most one element. -/
theorem subsingleton_algebraic_grosswaldQuotientG {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ({w : ℂ | IsAlgebraic ℚ w ∧
      ∃ z : ℂ, 0 < z.im ∧ IsAlgebraic ℚ z ∧ ((p : ℂ) * z) ^ (2 * k) ≠ 1 ∧
        grosswaldQuotientG p k z = w}).Subsingleton := by
  rintro w₁ ⟨hw₁_alg, z₁, hz₁_im, hz₁_alg, hpz₁, rfl⟩
    w₂ ⟨hw₂_alg, z₂, hz₂_im, hz₂_alg, hpz₂, rfl⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact False.elim (hpz₁ (by simp))
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  by_contra hw_ne
  let B : ℂ → ℂ := fun z ↦
    (1 / (2 * z * (p : ℂ) ^ (2 * k + 2))) *
      (Polynomial.aeval z (ramanujanTypePoly p k) / (((p : ℂ) * z) ^ (2 * k) - 1))
  have hB_alg : ∀ {z : ℂ}, IsAlgebraic ℚ z → IsAlgebraic ℚ (B z) := fun {z} hz ↦ by
    have hden1 : IsAlgebraic ℚ (2 * z * (p : ℂ) ^ (2 * k + 2)) :=
      ((isAlgebraic_natCast 2).mul hz).mul ((isAlgebraic_natCast p).pow (2 * k + 2))
    have hden2 : IsAlgebraic ℚ (((p : ℂ) * z) ^ (2 * k) - 1) :=
      (((isAlgebraic_natCast p).mul hz).pow (2 * k)).sub isAlgebraic_one
    exact (isAlgebraic_div isAlgebraic_one hden1).mul
      (isAlgebraic_div (isAlgebraic_aeval_rat hz (ramanujanTypePoly p k)) hden2)
  have hdiff : grosswaldQuotientG p k z₁ - grosswaldQuotientG p k z₂ =
      (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) * (B z₁ - B z₂) := by
    rw [grosswaldQuotientG_eq hk hz₁_im hpz₁, grosswaldQuotientG_eq hk hz₂_im hpz₂]
    dsimp only [B]
    ring
  have hB_sub_ne : B z₁ - B z₂ ≠ 0 := fun h0 ↦ hw_ne <| sub_eq_zero.mp <| by
    rw [hdiff, h0, mul_zero]
  have hpow_eq : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) =
      (grosswaldQuotientG p k z₁ - grosswaldQuotientG p k z₂) / (B z₁ - B z₂) :=
    (eq_div_iff hB_sub_ne).mpr hdiff.symm
  exact transcendental_two_pi_I_odd_pow k
    (hpow_eq ▸ isAlgebraic_div (hw₁_alg.sub hw₂_alg) ((hB_alg hz₁_alg).sub (hB_alg hz₂_alg)))

/-- For any prime $p$ and natural number $k$, the intersection of the image of
$\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0,\; z \in \overline{\mathbb{Q}},\; (p z)^{2k} \ne 1\}$
under `grosswaldQuotientG p k` with the set of complex numbers algebraic over $\mathbb{Q}$ is
finite and has cardinality at most $1$. -/
theorem finite_and_ncard_algebraic_grosswaldQuotientG_le_one {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ((grosswaldQuotientG p k ''
        {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ ((p : ℂ) * z) ^ (2 * k) ≠ 1}) ∩
      {w : ℂ | IsAlgebraic ℚ w}).Finite ∧
    ((grosswaldQuotientG p k ''
        {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ ((p : ℂ) * z) ^ (2 * k) ≠ 1}) ∩
      {w : ℂ | IsAlgebraic ℚ w}).ncard ≤ 1 := by
  have hset_eq :
      ((grosswaldQuotientG p k ''
          {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ ((p : ℂ) * z) ^ (2 * k) ≠ 1}) ∩
        {w : ℂ | IsAlgebraic ℚ w}) =
      {w : ℂ | IsAlgebraic ℚ w ∧
        ∃ z : ℂ, 0 < z.im ∧ IsAlgebraic ℚ z ∧ ((p : ℂ) * z) ^ (2 * k) ≠ 1 ∧
          grosswaldQuotientG p k z = w} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
    tauto
  have hsub :
      ((grosswaldQuotientG p k ''
          {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ ((p : ℂ) * z) ^ (2 * k) ≠ 1}) ∩
        {w : ℂ | IsAlgebraic ℚ w}).Subsingleton :=
    hset_eq ▸ subsingleton_algebraic_grosswaldQuotientG k
  exact ⟨hsub.finite, (Set.ncard_le_one hsub.finite).mpr hsub⟩

/-! ### Section 4: Unconditional $2k + \delta_k$ exception bounds and $k = 0$ sharpness -/

/-- At $k = 0$, the set of algebraic points $z$ in the upper half-plane $\mathrm{Im}(z) > 0$ at
which $\mathfrak{F}_{1, \chi_1}(-1/(p^2 z)) - \mathfrak{F}_{1, \chi_1}(z)$ is algebraic over
$\mathbb{Q}$ is the singleton $\{i / p\}$ for every prime $p$. -/
theorem grosswald_diff_isAlgebraic_zero_eq_singleton {p : ℕ} [Fact p.Prime] :
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
      IsAlgebraic ℚ
        ((z * (p : ℂ)) ^ (2 * 0) *
            grosswaldCharSeries p (2 * ((0 : ℕ) : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
          grosswaldCharSeries p (2 * ((0 : ℕ) : ℂ) + 1) z)} =
      {Complex.I / (p : ℂ)} := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  ext z
  simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz_im, hz_alg, hdiff_alg⟩
    rw [grosswaldCharSeries_one_neg_inv_sub hz_im] at hdiff_alg
    have hp1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
    let c : ℂ := ((p : ℂ) - 1) ^ 2 / (2 * (p : ℂ))
    have hc_ne : c ≠ 0 := div_ne_zero (pow_ne_zero 2 hp1) (mul_ne_zero two_ne_zero hp0)
    have hc_alg : IsAlgebraic ℚ c :=
      isAlgebraic_div (((isAlgebraic_natCast p).sub isAlgebraic_one).pow 2)
        ((isAlgebraic_natCast 2).mul (isAlgebraic_natCast p))
    have hlog_eq : Complex.log (-Complex.I * (p : ℂ) * z) =
        c⁻¹ * (c * Complex.log (-Complex.I * (p : ℂ) * z)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have hlog_alg : IsAlgebraic ℚ (Complex.log (-Complex.I * (p : ℂ) * z)) :=
      hlog_eq ▸ hc_alg.inv.mul hdiff_alg
    have hα_ne : -Complex.I * (p : ℂ) * z ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hp0) (ne_zero_of_im_pos hz_im)
    have hα_alg : IsAlgebraic ℚ (-Complex.I * (p : ℂ) * z) :=
      (isAlgebraic_complex_I.neg.mul (isAlgebraic_natCast p)).mul hz_alg
    have hα_one : -Complex.I * (p : ℂ) * z = 1 := by
      by_contra hne1
      exact Complex.transcendental_rat_log_of_isAlgebraic hα_ne hne1 hα_alg hlog_alg
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hp0)
    rw [hα_one]
    calc (1 : ℂ)
        = -(Complex.I * Complex.I) := by rw [Complex.I_mul_I, neg_neg]
      _ = -Complex.I * (p : ℂ) * (Complex.I / (p : ℂ)) := by field_simp [hp0]
  · rintro rfl
    have hz_im : 0 < (Complex.I / (p : ℂ)).im := im_I_div_natCast_pos hp.pos
    refine ⟨hz_im, isAlgebraic_div isAlgebraic_complex_I (isAlgebraic_natCast p), ?_⟩
    rw [grosswaldCharSeries_one_neg_inv_sub hz_im]
    have harg : -Complex.I * (p : ℂ) * (Complex.I / (p : ℂ)) = 1 := by
      calc -Complex.I * (p : ℂ) * (Complex.I / (p : ℂ))
          = -(Complex.I * Complex.I) * ((p : ℂ) / (p : ℂ)) := by ring
        _ = 1 := by rw [Complex.I_mul_I, div_self hp0]; ring
    rw [harg, Complex.log_one, mul_zero]
    exact isAlgebraic_zero

/-- At $k = 0$, the cardinality of the algebraic exceptional set in $\mathbb{H} \cap
\overline{\mathbb{Q}}$ equals $1 = 2 \cdot 0 + \delta_0$ for every prime $p$. -/
theorem ncard_grosswald_diff_isAlgebraic_zero {p : ℕ} [Fact p.Prime] :
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
      IsAlgebraic ℚ
        ((z * (p : ℂ)) ^ (2 * 0) *
            grosswaldCharSeries p (2 * ((0 : ℕ) : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
          grosswaldCharSeries p (2 * ((0 : ℕ) : ℂ) + 1) z)}.ncard = 1 := by
  rw [grosswald_diff_isAlgebraic_zero_eq_singleton, Set.ncard_singleton]

private lemma finite_and_ncard_off_roots_le {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ IsAlgebraic ℚ (grosswaldDiff p k z) ∧
      ((p : ℂ) * z) ^ (2 * k) ≠ 1}.Finite ∧
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ IsAlgebraic ℚ (grosswaldDiff p k z) ∧
      ((p : ℂ) * z) ^ (2 * k) ≠ 1}.ncard ≤ 2 * k := by
  set E₁ : Set ℂ :=
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ IsAlgebraic ℚ (grosswaldDiff p k z) ∧
      ((p : ℂ) * z) ^ (2 * k) ≠ 1}
  rcases E₁.eq_empty_or_nonempty with h_empty | ⟨z₀, hz₀⟩
  · rw [h_empty]
    exact ⟨Set.finite_empty, by simp⟩
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let A : ℂ := grosswaldQuotientG p k z₀
  have hG_alg : ∀ {z : ℂ}, z ∈ E₁ → IsAlgebraic ℚ (grosswaldQuotientG p k z) := by
    rintro z ⟨_, hz_alg, hdiff_alg, _⟩
    exact isAlgebraic_div hdiff_alg
      ((((isAlgebraic_natCast p).mul hz_alg).pow (2 * k)).sub isAlgebraic_one)
  have hG_eq_A : ∀ {z : ℂ}, z ∈ E₁ → grosswaldQuotientG p k z = A := fun {z} hz ↦
    subsingleton_algebraic_grosswaldQuotientG k
      ⟨hG_alg hz, z, hz.1, hz.2.1, hz.2.2.2, rfl⟩
      ⟨hG_alg hz₀, z₀, hz₀.1, hz₀.2.1, hz₀.2.2.2, rfl⟩
  obtain ⟨Q, hRQ, hQ_ne, hQ_deg⟩ := exists_eq_X_mul_ramanujanTypePoly hp.two_le hk
  let C₁ : ℂ := A - ((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1)
  let C₂ : ℂ := (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * (p : ℂ) ^ (2 * k + 2))
  have hC₂_ne : C₂ ≠ 0 := by
    have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact div_ne_zero (pow_ne_zero _ h2piI) (mul_ne_zero two_ne_zero (pow_ne_zero _ hp0))
  let QC : Polynomial ℂ := Q.map (algebraMap ℚ ℂ)
  have hQC_ne : QC ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hQ_ne
  have hQC_deg : QC.natDegree = 2 * k - 1 :=
    (Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective Q).trans hQ_deg
  let P : Polynomial ℂ :=
    Polynomial.C C₁ * (Polynomial.C ((p : ℂ) ^ (2 * k)) * Polynomial.X ^ (2 * k) - 1) -
      Polynomial.C C₂ * QC
  have hP_ne : P ≠ 0 := by
    rcases eq_or_ne C₁ 0 with hC₁ | hC₁
    · have hP_eq : P = -(Polynomial.C C₂ * QC) := by simp [P, hC₁]
      rw [hP_eq]
      exact neg_ne_zero.mpr (mul_ne_zero (Polynomial.C_ne_zero.mpr hC₂_ne) hQC_ne)
    · intro hP0
      have hcoeff : P.coeff (2 * k) = C₁ * (p : ℂ) ^ (2 * k) := by
        have hQC_c : QC.coeff (2 * k) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : QC.natDegree < 2 * k)
        have h1_c : (1 : Polynomial ℂ).coeff (2 * k) = 0 := by
          rw [Polynomial.coeff_one]
          exact ite_eq_right (by omega : 2 * k ≠ 0)
        dsimp only [P]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, Polynomial.coeff_C_mul,
          hQC_c, h1_c]
        ring
      rw [hP0, Polynomial.coeff_zero] at hcoeff
      exact mul_ne_zero hC₁ (pow_ne_zero _ hp0) hcoeff.symm
  have hP_deg : P.natDegree ≤ 2 * k := by
    have hdeg1 :
        (Polynomial.C C₁ *
            (Polynomial.C ((p : ℂ) ^ (2 * k)) * Polynomial.X ^ (2 * k) - 1)).natDegree ≤ 2 * k := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact Polynomial.natDegree_C_mul_X_pow_le _ _
    have hdeg2 : (Polynomial.C C₂ * QC).natDegree ≤ 2 * k :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg1 hdeg2)
  have hP_root : ∀ z ∈ E₁, P.IsRoot z := by
    intro z hz
    have hz_im : 0 < z.im := hz.1
    have hz0 : z ≠ 0 := ne_zero_of_im_pos hz_im
    have hsub_ne : ((p : ℂ) * z) ^ (2 * k) - 1 ≠ 0 := sub_ne_zero.mpr hz.2.2.2
    have hdiff_A : grosswaldDiff p k z = A * (((p : ℂ) * z) ^ (2 * k) - 1) := by
      have hq := hG_eq_A hz
      rwa [grosswaldQuotientG_eq_div, div_eq_iff hsub_ne] at hq
    have hga := grosswald_char_analogue (p := p) hk hz_im
    rw [← grosswaldDiff_def, hdiff_A, mul_comm z (p : ℂ), hRQ, map_mul, Polynomial.aeval_X] at hga
    have hcancel :
        (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z * (p : ℂ) ^ (2 * k + 2)) *
            (z * Polynomial.aeval z Q) =
          C₂ * Polynomial.aeval z Q := by
      dsimp only [C₂]
      field_simp [hz0, hp0]
    rw [hcancel] at hga
    rw [Polynomial.IsRoot.def]
    have heval : P.eval z =
        C₁ * (((p : ℂ) * z) ^ (2 * k) - 1) - C₂ * Polynomial.aeval z Q := by
      simp only [P, QC, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_map_algebraMap, mul_pow]
    rw [heval]
    dsimp only [C₁]
    linear_combination hga
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_le_of_subset_isRoot hP_ne hP_root
  exact ⟨hfin, hcard.trans hP_deg⟩

private lemma finite_and_ncard_on_roots_le {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ IsAlgebraic ℚ (grosswaldDiff p k z) ∧
      ((p : ℂ) * z) ^ (2 * k) = 1}.Finite ∧
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ IsAlgebraic ℚ (grosswaldDiff p k z) ∧
      ((p : ℂ) * z) ^ (2 * k) = 1}.ncard ≤ parityDelta k := by
  set E₂ : Set ℂ :=
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ IsAlgebraic ℚ (grosswaldDiff p k z) ∧
      ((p : ℂ) * z) ^ (2 * k) = 1}
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmem : ∀ {z : ℂ}, z ∈ E₂ → 2 ∣ k ∧ z = Complex.I / (p : ℂ) := by
    rintro z ⟨hz_im, hz_alg, hdiff_alg, hpz⟩
    have hz0 : z ≠ 0 := ne_zero_of_im_pos hz_im
    have hga := grosswald_char_analogue (p := p) hk hz_im
    rw [← grosswaldDiff_def, mul_comm z (p : ℂ), hpz, sub_self, mul_zero, zero_add] at hga
    have hpoly0 : Polynomial.aeval z (ramanujanTypePoly p k) = 0 := by
      by_contra hne
      have hden_ne : 2 * z * (p : ℂ) ^ (2 * k + 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hz0) (pow_ne_zero _ hp0)
      have hpow_eq : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) =
          grosswaldDiff p k z * (2 * z * (p : ℂ) ^ (2 * k + 2)) /
            Polynomial.aeval z (ramanujanTypePoly p k) := by
        rw [hga]
        field_simp [hden_ne, hne]
      have hden_alg : IsAlgebraic ℚ (2 * z * (p : ℂ) ^ (2 * k + 2)) :=
        ((isAlgebraic_natCast 2).mul hz_alg).mul ((isAlgebraic_natCast p).pow (2 * k + 2))
      exact transcendental_two_pi_I_odd_pow k
        (hpow_eq ▸ isAlgebraic_div (hdiff_alg.mul hden_alg)
          (isAlgebraic_aeval_rat hz_alg (ramanujanTypePoly p k)))
    exact (ramanujanTypePoly_common_roots_uhp_prime hk hz_im).mp ⟨hpoly0, sub_eq_zero.mpr hpz⟩
  by_cases hdvd : 2 ∣ k
  · have hsub : E₂ ⊆ {Complex.I / (p : ℂ)} := fun z hz ↦
      Set.mem_singleton_iff.mpr (hmem hz).2
    refine ⟨(Set.finite_singleton _).subset hsub, ?_⟩
    rw [parityDelta_of_dvd hdvd]
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
  · have hemp : E₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hdvd (hmem hz).1
    rw [hemp, parityDelta_of_not_dvd hdvd]
    exact ⟨Set.finite_empty, by simp⟩

/-- For every integer $k \ge 0$ and prime $p$, the set of algebraic numbers $z$ in the upper
half-plane $\mathrm{Im}(z) > 0$ at which
$(z p)^{2k} \mathfrak{F}_{2k+1, \chi_1}(-1/(p^2 z)) - \mathfrak{F}_{2k+1, \chi_1}(z)$ is algebraic
over $\mathbb{Q}$ is finite and has cardinality at most $2k + \delta_k$. -/
theorem finite_and_ncard_grosswald_diff_isAlgebraic_le (k : ℕ) {p : ℕ} [Fact p.Prime] :
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
      IsAlgebraic ℚ
        ((z * (p : ℂ)) ^ (2 * k) *
            grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
          grosswaldCharSeries p (2 * (k : ℂ) + 1) z)}.Finite ∧
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
      IsAlgebraic ℚ
        ((z * (p : ℂ)) ^ (2 * k) *
            grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
          grosswaldCharSeries p (2 * (k : ℂ) + 1) z)}.ncard ≤
      2 * k + parityDelta k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [grosswald_diff_isAlgebraic_zero_eq_singleton]
    exact ⟨Set.finite_singleton _, by simp⟩
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  let E₁ : Set ℂ :=
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ IsAlgebraic ℚ (grosswaldDiff p k z) ∧
      ((p : ℂ) * z) ^ (2 * k) ≠ 1}
  let E₂ : Set ℂ :=
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧ IsAlgebraic ℚ (grosswaldDiff p k z) ∧
      ((p : ℂ) * z) ^ (2 * k) = 1}
  have hunion :
      {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
        IsAlgebraic ℚ
          ((z * (p : ℂ)) ^ (2 * k) *
              grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
            grosswaldCharSeries p (2 * (k : ℂ) + 1) z)} = E₁ ∪ E₂ := by
    ext z
    simp only [E₁, E₂, grosswaldDiff_def, Set.mem_union, Set.mem_ofPred_eq]
    by_cases h : ((p : ℂ) * z) ^ (2 * k) = 1 <;> simp [h]
  obtain ⟨hfin1, hcard1⟩ := finite_and_ncard_off_roots_le (p := p) hk
  obtain ⟨hfin2, hcard2⟩ := finite_and_ncard_on_roots_le (p := p) hk
  rw [hunion]
  exact ⟨hfin1.union hfin2, (Set.ncard_union_le E₁ E₂).trans (Nat.add_le_add hcard1 hcard2)⟩

/-- For every integer $k \ge 0$ and prime $p$, with at most $2k + \delta_k$ exceptions, the
modular difference
$(z p)^{2k} \mathfrak{F}_{2k+1, \chi_1}(-1/(p^2 z)) - \mathfrak{F}_{2k+1, \chi_1}(z)$ is
transcendental over $\mathbb{Q}$ for every algebraic number $z$ in the upper half-plane
$\mathrm{Im}(z) > 0$: the set of algebraic exceptions in $\mathbb{H}$ is finite and has
cardinality at most $2k + \delta_k$. -/
theorem finite_and_ncard_grosswald_diff_not_transcendental_le (k : ℕ) {p : ℕ} [Fact p.Prime] :
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
      ¬ Transcendental ℚ
        ((z * (p : ℂ)) ^ (2 * k) *
            grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
          grosswaldCharSeries p (2 * (k : ℂ) + 1) z)}.Finite ∧
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
      ¬ Transcendental ℚ
        ((z * (p : ℂ)) ^ (2 * k) *
            grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
          grosswaldCharSeries p (2 * (k : ℂ) + 1) z)}.ncard ≤
      2 * k + parityDelta k := by
  have hset :
      {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
        ¬ Transcendental ℚ
          ((z * (p : ℂ)) ^ (2 * k) *
              grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
            grosswaldCharSeries p (2 * (k : ℂ) + 1) z)} =
      {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
        IsAlgebraic ℚ
          ((z * (p : ℂ)) ^ (2 * k) *
              grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
            grosswaldCharSeries p (2 * (k : ℂ) + 1) z)} := by
    ext z
    simp [Transcendental]
  rw [hset]
  exact finite_and_ncard_grosswald_diff_isAlgebraic_le k

/-- For every integer $k \ge 0$ and prime $p$, the set of algebraic numbers $z$ in the upper
half-plane $\mathrm{Im}(z) > 0$ at which both $\mathfrak{F}_{2k+1, \chi_1}(z)$ and
$\mathfrak{F}_{2k+1, \chi_1}(-1/(p^2 z))$ are algebraic over $\mathbb{Q}$ is finite and has
cardinality at most $2k + \delta_k$. -/
theorem finite_and_ncard_grosswald_both_algebraic_le (k : ℕ) {p : ℕ} [Fact p.Prime] :
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
      IsAlgebraic ℚ (grosswaldCharSeries p (2 * (k : ℂ) + 1) z) ∧
      IsAlgebraic ℚ
        (grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)))}.Finite ∧
    {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
      IsAlgebraic ℚ (grosswaldCharSeries p (2 * (k : ℂ) + 1) z) ∧
      IsAlgebraic ℚ
        (grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)))}.ncard ≤
      2 * k + parityDelta k := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_grosswald_diff_isAlgebraic_le (p := p) k
  have hsub :
      {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
        IsAlgebraic ℚ (grosswaldCharSeries p (2 * (k : ℂ) + 1) z) ∧
        IsAlgebraic ℚ
          (grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)))} ⊆
      {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
        IsAlgebraic ℚ
          ((z * (p : ℂ)) ^ (2 * k) *
              grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
            grosswaldCharSeries p (2 * (k : ℂ) + 1) z)} := by
    rintro z ⟨hz_im, hz_alg, hF1, hF2⟩
    refine ⟨hz_im, hz_alg, ?_⟩
    exact (((hz_alg.mul (isAlgebraic_natCast p)).pow (2 * k)).mul hF2).sub hF1
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

/-! ### Section 5: Intended-domain sharpness and joint non-vacuity witnesses -/

/-- For every prime $p$ and even integer $k \ge 0$, the modular difference `grosswaldDiff p k`
vanishes identically at the fixed point $z = i / p$. -/
theorem grosswaldDiff_I_div_prime_of_even {p k : ℕ} [Fact p.Prime] (heven : 2 ∣ k) :
    grosswaldDiff p k (Complex.I / (p : ℂ)) = 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ := heven
  have hpz : (Complex.I / (p : ℂ) * (p : ℂ)) ^ (2 * (2 * m)) = 1 := by
    rw [div_mul_cancel₀ _ hp0, pow_mul Complex.I 2 (2 * m), Complex.I_sq, pow_mul (-1 : ℂ) 2 m]
    norm_num
  have hinv : -1 / ((p : ℂ) ^ 2 * (Complex.I / (p : ℂ))) = Complex.I / (p : ℂ) := by
    have hden : (p : ℂ) ^ 2 * (Complex.I / (p : ℂ)) = (p : ℂ) * Complex.I := by
      field_simp [hp0]
    rw [hden, div_eq_div_iff (mul_ne_zero hp0 Complex.I_ne_zero) hp0]
    calc (-1 : ℂ) * (p : ℂ)
        = Complex.I ^ 2 * (p : ℂ) := by rw [Complex.I_sq]
      _ = Complex.I * ((p : ℂ) * Complex.I) := by ring
  rw [grosswaldDiff_def, hpz, hinv, one_mul, sub_self]

/-- For every prime $p$ and even natural number $k$, the upper-half-plane algebraic point $i / p$
lies in the algebraic exceptional set of `grosswaldDiff p k` (contributing the parity term
$\delta_k = 1$). -/
theorem mem_grosswald_diff_isAlgebraic_of_even {p k : ℕ} [Fact p.Prime] (heven : 2 ∣ k) :
    Complex.I / (p : ℂ) ∈
      {z : ℂ | 0 < z.im ∧ IsAlgebraic ℚ z ∧
        IsAlgebraic ℚ
          ((z * (p : ℂ)) ^ (2 * k) *
              grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
            grosswaldCharSeries p (2 * (k : ℂ) + 1) z)} := by
  have hp : p.Prime := Fact.out
  refine ⟨im_I_div_natCast_pos hp.pos,
    isAlgebraic_div isAlgebraic_complex_I (isAlgebraic_natCast p), ?_⟩
  rw [← grosswaldDiff_def, grosswaldDiff_I_div_prime_of_even heven]
  exact isAlgebraic_zero

/-- Concrete intended-domain witness at $(p, k) = (3, 2)$ and $z = 2 i / 3$ jointly inhabiting
primality of $p$, upper-half-plane membership $\mathrm{Im}(z) > 0$, algebraicity over $\mathbb{Q}$,
and non-vanishing denominator $(p z)^{2k} \ne 1$. -/
theorem nonempty_prop_domain_three_two :
    Fact (Nat.Prime 3) ∧
      0 < (2 * Complex.I / 3).im ∧
      IsAlgebraic ℚ (2 * Complex.I / 3 : ℂ) ∧
      ((3 : ℂ) * (2 * Complex.I / 3)) ^ (2 * 2) ≠ 1 := by
  refine ⟨⟨Nat.prime_three⟩, ?_, ?_, ?_⟩
  · have h : (2 * Complex.I / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    norm_num
  · exact isAlgebraic_div ((isAlgebraic_natCast 2).mul isAlgebraic_complex_I)
      (isAlgebraic_natCast 3)
  · have hmul : (3 : ℂ) * (2 * Complex.I / 3) = 2 * Complex.I := by ring
    rw [hmul, show (2 * Complex.I) ^ (2 * 2) = (16 : ℂ) from ?_]
    · norm_num
    · rw [mul_pow, show 2 * 2 = 4 by rfl, show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring,
        Complex.I_sq]
      norm_num

/-! ### Section 6: Transcendence of even zeta values and odd-multiple $\tanh$ Dirichlet series -/

private lemma isAlgebraic_ratCast_val {K : Type*} [Field K] [Algebra ℚ K] (q : ℚ) :
    IsAlgebraic ℚ (q : K) :=
  ⟨Polynomial.X - Polynomial.C q, Polynomial.X_sub_C_ne_zero q, by simp⟩

private lemma transcendental_real_pi : Transcendental ℚ Real.pi := fun hpi ↦
  Complex.transcendental_rat_I_mul_pi
    (isAlgebraic_complex_I.mul (hpi.algebraMap (A := ℂ)))

/-- Every even Riemann zeta value $\zeta(2k)$ ($k \ge 1$) is transcendental over $\mathbb{Q}$. -/
theorem transcendental_riemannZeta_even {k : ℕ} (hk : 1 ≤ k) :
    Transcendental ℚ (riemannZeta (2 * (k : ℂ))) := by
  intro hzeta
  have hb_pos := mul_bernoulli_even_pos hk
  have hb_ne : (bernoulli (2 * k) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr fun h ↦ by rw [h, mul_zero] at hb_pos; exact lt_irrefl 0 hb_pos
  have hfac_ne : ((2 * k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  let q : ℚ := (-1 : ℚ) ^ (k + 1) * bernoulli (2 * k) / (2 * (2 * k).factorial)
  let c : ℂ := (q : ℂ)
  have hc_eq :
      c = (-1 : ℂ) ^ (k + 1) * (bernoulli (2 * k) : ℂ) / (2 * ((2 * k).factorial : ℂ)) := by
    dsimp only [c, q]
    push_cast
    rfl
  have hc_alg : IsAlgebraic ℚ c := isAlgebraic_ratCast_val q
  have heq : (2 * (Real.pi : ℂ)) ^ (2 * k) = riemannZeta (2 * (k : ℂ)) / c := by
    rw [euler_zeta_even hk, hc_eq]
    field_simp [hb_ne, hfac_ne]
  have hpow_alg : IsAlgebraic ℚ ((2 * (Real.pi : ℂ)) ^ (2 * k)) :=
    heq ▸ isAlgebraic_div hzeta hc_alg
  have h2pi_alg : IsAlgebraic ℚ (2 * (Real.pi : ℂ)) :=
    hpow_alg.of_pow (by omega : 0 < 2 * k)
  have hIpi : Complex.I * (Real.pi : ℂ) = (Complex.I / 2) * (2 * (Real.pi : ℂ)) := by field_simp
  exact Complex.transcendental_rat_I_mul_pi
    (hIpi ▸ (isAlgebraic_div isAlgebraic_complex_I (isAlgebraic_natCast 2)).mul h2pi_alg)

private lemma real_tanh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.tanh u := by
  have hsinh : 0 < Real.sinh u := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
    linarith
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos hsinh (Real.cosh_pos u)

private lemma real_tanh_le_one (u : ℝ) : Real.tanh u ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos u), Real.sinh_eq, Real.cosh_eq]
  have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
  linarith

/-- For every integer $k \ge 0$, the hyperbolic-tangent series
$\sum_{n=0}^\infty \frac{\tanh((2n + 1)\pi / 2)}{(2n + 1)^{4k+3}}$ converges to a transcendental
real number over $\mathbb{Q}$. -/
theorem transcendental_tsum_tanh_odd_pi_div_two (k : ℕ) :
    Transcendental ℚ
      (∑' n : ℕ,
        Real.tanh ((2 * (n : ℝ) + 1) * (Real.pi / 2)) / (2 * (n : ℝ) + 1) ^ (4 * k + 3)) := by
  intro halg
  let f : ℕ → ℝ := fun n ↦
    Real.tanh ((2 * (n : ℝ) + 1) * (Real.pi / 2)) / (2 * (n : ℝ) + 1) ^ (4 * k + 3)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp only [f]
    have hu : 0 < (2 * (n : ℝ) + 1) * (Real.pi / 2) :=
      mul_pos (by positivity) Real.pi_div_two_pos
    exact div_nonneg (real_tanh_pos_of_pos hu).le (by positivity)
  have hf_sum : Summable f := by
    have hdom : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (4 * k + 3) := by
      have hcast : (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (4 * k + 3)) =
          fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (4 * k + 3) :=
        funext fun n ↦ by push_cast; rfl
      rw [hcast, summable_nat_add_iff (f := fun m : ℕ ↦ 1 / (m : ℝ) ^ (4 * k + 3)) 1]
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < 4 * k + 3)
    refine hdom.of_nonneg_of_le hf_nonneg fun n ↦ ?_
    dsimp only [f]
    calc Real.tanh ((2 * (n : ℝ) + 1) * (Real.pi / 2)) / (2 * (n : ℝ) + 1) ^ (4 * k + 3)
        ≤ 1 / (2 * (n : ℝ) + 1) ^ (4 * k + 3) :=
          div_le_div_of_nonneg_right (real_tanh_le_one _) (by positivity)
      _ ≤ 1 / ((n : ℝ) + 1) ^ (4 * k + 3) :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hf0_pos : 0 < f 0 := by
    dsimp only [f]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, one_pow, div_one]
    exact real_tanh_pos_of_pos Real.pi_div_two_pos
  have hS_pos : 0 < ∑' n : ℕ, f n :=
    lt_of_lt_of_le (by simpa using hf0_pos)
      (Summable.sum_le_tsum ({0} : Finset ℕ) (fun n _ ↦ hf_nonneg n) hf_sum)
  let q : ℚ := (1 / 2 : ℚ) * ∑ j ∈ Finset.Icc 1 (2 * k + 1),
    (-1 : ℚ) ^ (j - 1) * ((2 : ℚ) ^ (2 * j) - 1) * ((2 : ℚ) ^ (4 * k + 4 - 2 * j) - 1) *
      (bernoulli (2 * j) / (2 * j).factorial) *
      (bernoulli (4 * k + 4 - 2 * j) / (4 * k + 4 - 2 * j).factorial)
  have heval : (∑' n : ℕ, f n) = Real.pi ^ (4 * k + 3) * (q : ℝ) := by
    dsimp only [f, q]
    rw [tsum_tanh_odd_pi_div_two k]
    push_cast
    ring
  have hq_ne : (q : ℝ) ≠ 0 := fun hq0 ↦ by
    rw [heval, hq0, mul_zero] at hS_pos
    exact lt_irrefl 0 hS_pos
  have hpi_pow : Real.pi ^ (4 * k + 3) = (∑' n : ℕ, f n) * ((q⁻¹ : ℚ) : ℝ) := by
    rw [heval, Rat.cast_inv, mul_assoc, mul_inv_cancel₀ hq_ne, mul_one]
  have hpow_alg : IsAlgebraic ℚ (Real.pi ^ (4 * k + 3)) :=
    hpi_pow ▸ halg.mul (isAlgebraic_ratCast_val q⁻¹)
  exact transcendental_real_pi (hpow_alg.of_pow (by omega : 0 < 4 * k + 3))

end Papers.arxiv_2112_09322
