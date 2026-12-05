module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jaklitsch, Thomas C. Martinez,
   Steven J. Miller, Sagnik Mukherjee, "Connections of Class Numbers to the Group Structure of
   Generalized Pythagorean Triples", arXiv:2112.03663, https://arxiv.org/abs/2112.03663.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Finsupp
public import Papers.arxiv_2112_03663.ExistenceAndClassGroup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Factorization of $G_D(\mathbb{Q})$ and Direct Product Decomposition $U \times F$

This module formalizes Sections 3.2 and 3.3 of Jaklitsch–Martinez–Miller–Mukherjee:

1. **Unique divisibility in $\mathbb{Z}[\sqrt{-D}]$ (`zsqrtd_xor_dvd_of_prime_pow`)**: Lemma 3.4
   (`lem:division`) showing that when $p$ is an odd prime with $p \nmid D$, $\alpha \ge 1$,
   $x_0^2 + D y_0^2 = p^{2\alpha}$ with $\gcd(x_0, y_0) = 1$, and $p^{2\alpha} \mid c^2 + D d^2$
   with $\gcd(c, d) = 1$, then **exactly one** of $x_0 + y_0\sqrt{-D}$ or $x_0 - y_0\sqrt{-D}$
   divides $c + d\sqrt{-D}$ in $\mathbb{Z}[\sqrt{-D}]$.
2. **Uniqueness of prime-hypotenuse solutions and elementary generators (`elemTriple`,
   `elemZeta`)**: Lemma 3.5 (`lem:definezeta`) proving that for $D > 1$ squarefree and $p$ an odd
   prime, there is at most one normalized solution $(a, b, p)$, and a unique one when
   $p \in S = \{\text{odd prime } q : \leg{-D}{q} = 1\}$ under elementary-$2$ class group,
   defining $\zeta_q = (x_0 + y_0\sqrt{-D})/q \in G_D(\mathbb{Q})$.
3. **Multiplicative composition and denominator retrieval (`coprime_ellipse_mul`,
   `finsupp_prod_elemZeta_reduced_repr`, `retrieve_denom_of_eq_finsupp_prod`)**: Lemma 3.7
   (`lem:multsols`) and Theorem 3.8 (`thm:retrievesols`).
4. **Prime-power factorization and direct product structure (`exists_factorization_pellCircle`,
   `pellCircleMulEquiv`)**: Theorem 3.6 (`thm:factorgdq`) and the multiplicative group
   isomorphism $G_D(\mathbb{Q}) \simeq^* U \times \bigoplus_{q \in S} \mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2112_03663.zsqrtd_dvd_iff_mod_pow`,
  `Papers.arxiv_2112_03663.zsqrtd_conj_dvd_iff_mod_pow`,
  `Papers.arxiv_2112_03663.zsqrtd_xor_dvd_of_prime_pow`
- `Papers.arxiv_2112_03663.zsqrtd_associated_iff_eq_or_neg`,
  `Papers.arxiv_2112_03663.unique_isNormalizedSolution_prime`,
  `Papers.arxiv_2112_03663.existsUnique_isNormalizedSolution_prime`
- `Papers.arxiv_2112_03663.IsSplitOddPrime`,
  `Papers.arxiv_2112_03663.SplitOddPrime`,
  `Papers.arxiv_2112_03663.elemTriple`, `Papers.arxiv_2112_03663.elemZeta`
- `Papers.arxiv_2112_03663.coprime_ellipse_mul`,
  `Papers.arxiv_2112_03663.isNormalizedSolution_ellipse_mul`,
  `Papers.arxiv_2112_03663.finsupp_prod_elemZeta_reduced_repr`,
  `Papers.arxiv_2112_03663.retrieve_denom_of_eq_finsupp_prod`
- `Papers.arxiv_2112_03663.exists_factorization_pellCircle`,
  `Papers.arxiv_2112_03663.pellCircleMulEquiv`

## Source correspondence

- `generalizedpellstructure10.tex`:
  - `\label{lem:division}`: `zsqrtd_xor_dvd_of_prime_pow`
  - `\label{lem:definezeta}`: `unique_isNormalizedSolution_prime`,
    `existsUnique_isNormalizedSolution_prime`
  - Eq. (3.11)–(3.12): `IsSplitOddPrime`, `SplitOddPrime`, `elemTriple`, `elemZeta`
  - `\label{thm:factorgdq}`: `exists_factorization_pellCircle`, `pellCircleMulEquiv`
  - `\label{lem:multsols}`: `coprime_ellipse_mul`, `isNormalizedSolution_ellipse_mul`
  - `\label{thm:retrievesols}`: `finsupp_prod_elemZeta_reduced_repr`,
    `retrieve_denom_of_eq_finsupp_prod`

## Formalization Notes

- In `\label{lem:division}` (line 469), the source writes `\leg{-D}{p_i} = 1` (a typographical
  subscript for $p$) and implicitly assumes $\alpha \ge 1$ (since at $\alpha = 0$, $p^{2\alpha} = 1$
  and both $1 \pm 0\sqrt{-D}$ divide $c + d\sqrt{-D}$). Our theorem states `1 ≤ α` explicitly.
- In `\label{lem:definezeta}` (line 499), the source writes that $x^2 + Dy^2 = z^2$ has a unique
  normalized solution $(a, b, p)$ for any odd prime $p$; when $\leg{-D}{p} \ne 1$, zero solutions
  exist, while for $D > 1$ squarefree at most one normalized solution exists (and a unique one
  when $\leg{-D}{p} = 1$). Both statements are formalized separately.
-/

@[expose] public section

open scoped MatrixGroups NumberField

namespace Papers.arxiv_2112_03663

/-! ### Lemma 3.4 (`lem:division`): Unique Divisibility in $\mathbb{Z}[\sqrt{-D}]$ -/

/-- When `x₀² + D y₀² = p ^ (2 * α)` (`p` prime) and `p ^ (2 * α) ∣ c² + D d²`, divisibility
`⟨x₀, y₀⟩ ∣ ⟨c, d⟩` in `ℤ[√(-D)]` is equivalent to `p ^ (2 * α) ∣ d * x₀ - c * y₀`. -/
theorem zsqrtd_dvd_iff_mod_pow {D p α : ℕ} (hp : p.Prime) {x₀ y₀ c d : ℤ}
    (hxy_eq : x₀ ^ 2 + (D : ℤ) * y₀ ^ 2 = (p : ℤ) ^ (2 * α))
    (hcd_dvd : (p : ℤ) ^ (2 * α) ∣ c ^ 2 + (D : ℤ) * d ^ 2) :
    ((⟨x₀, y₀⟩ : ℤ√(-D)) ∣ ⟨c, d⟩) ↔ (p : ℤ) ^ (2 * α) ∣ d * x₀ - c * y₀ := by
  constructor
  · rintro ⟨⟨u, v⟩, hmul⟩
    have hc_eq : c = u * x₀ - (D : ℤ) * v * y₀ := by
      have hre := congrArg Zsqrtd.re hmul
      simp only [Zsqrtd.re_mul] at hre
      linear_combination hre
    have hd_eq : d = u * y₀ + v * x₀ := by
      have him := congrArg Zsqrtd.im hmul
      simp only [Zsqrtd.im_mul] at him
      linear_combination him
    refine ⟨v, ?_⟩
    calc
      d * x₀ - c * y₀ = (u * y₀ + v * x₀) * x₀ - (u * x₀ - (D : ℤ) * v * y₀) * y₀ := by
        rw [hc_eq, hd_eq]
      _ = (x₀ ^ 2 + (D : ℤ) * y₀ ^ 2) * v := by ring
      _ = (p : ℤ) ^ (2 * α) * v := by rw [hxy_eq]
  · rintro ⟨v, hv⟩
    have hp_ne : (p : ℤ) ^ (2 * α) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hbrahma := sq_add_mul_sq_mul_sq_add_mul_sq_add (D : ℤ) x₀ y₀ c d
    have hlhs_dvd :
        (p : ℤ) ^ (4 * α) ∣ (x₀ ^ 2 + (D : ℤ) * y₀ ^ 2) * (c ^ 2 + (D : ℤ) * d ^ 2) := by
      obtain ⟨k, hk⟩ := hcd_dvd
      refine ⟨k, ?_⟩
      calc
        (x₀ ^ 2 + (D : ℤ) * y₀ ^ 2) * (c ^ 2 + (D : ℤ) * d ^ 2)
            = (p : ℤ) ^ (2 * α) * ((p : ℤ) ^ (2 * α) * k) := by rw [hxy_eq, hk]
        _ = (p : ℤ) ^ (2 * α + 2 * α) * k := by rw [pow_add, mul_assoc]
        _ = (p : ℤ) ^ (4 * α) * k := by ring_nf
    have hrhs2_dvd : (p : ℤ) ^ (4 * α) ∣ (D : ℤ) * (d * x₀ - c * y₀) ^ 2 := by
      refine ⟨(D : ℤ) * v ^ 2, ?_⟩
      calc
        (D : ℤ) * (d * x₀ - c * y₀) ^ 2 = (D : ℤ) * ((p : ℤ) ^ (2 * α) * v) ^ 2 := by rw [hv]
        _ = (p : ℤ) ^ (2 * α + 2 * α) * ((D : ℤ) * v ^ 2) := by rw [pow_add]; ring
        _ = (p : ℤ) ^ (4 * α) * ((D : ℤ) * v ^ 2) := by ring_nf
    have hsq_dvd : (p : ℤ) ^ (4 * α) ∣ (c * x₀ + (D : ℤ) * d * y₀) ^ 2 := by
      have hsub : (c * x₀ + (D : ℤ) * d * y₀) ^ 2 =
          (x₀ ^ 2 + (D : ℤ) * y₀ ^ 2) * (c ^ 2 + (D : ℤ) * d ^ 2) -
            (D : ℤ) * (d * x₀ - c * y₀) ^ 2 := by
        linear_combination -hbrahma
      rw [hsub]
      exact dvd_sub hlhs_dvd hrhs2_dvd
    have hdvd_u : (p : ℤ) ^ (2 * α) ∣ c * x₀ + (D : ℤ) * d * y₀ := by
      have hnat_sq : ((p ^ (2 * α)) ^ 2) ∣ (c * x₀ + (D : ℤ) * d * y₀).natAbs ^ 2 := by
        rw [← Int.natCast_dvd_natCast]
        push_cast
        rw [sq_abs, ← pow_mul]
        have heq_exp : 2 * α * 2 = 4 * α := by ring
        rw [heq_exp]
        exact hsq_dvd
      have hnat : p ^ (2 * α) ∣ (c * x₀ + (D : ℤ) * d * y₀).natAbs :=
        (Nat.pow_dvd_pow_iff two_ne_zero).mp hnat_sq
      exact Int.natCast_dvd.mpr hnat
    obtain ⟨u, hu⟩ := hdvd_u
    refine ⟨⟨u, v⟩, ?_⟩
    ext
    · simp only [Zsqrtd.re_mul]
      apply mul_right_cancel₀ hp_ne
      calc
        c * (p : ℤ) ^ (2 * α) = c * (x₀ ^ 2 + (D : ℤ) * y₀ ^ 2) := by rw [hxy_eq]
        _ = (c * x₀ + (D : ℤ) * d * y₀) * x₀ - (D : ℤ) * (d * x₀ - c * y₀) * y₀ := by ring
        _ = ((p : ℤ) ^ (2 * α) * u) * x₀ - (D : ℤ) * ((p : ℤ) ^ (2 * α) * v) * y₀ := by
          rw [← hu, ← hv]
        _ = (x₀ * u + -(D : ℤ) * y₀ * v) * (p : ℤ) ^ (2 * α) := by ring
    · simp only [Zsqrtd.im_mul]
      apply mul_right_cancel₀ hp_ne
      calc
        d * (p : ℤ) ^ (2 * α) = d * (x₀ ^ 2 + (D : ℤ) * y₀ ^ 2) := by rw [hxy_eq]
        _ = (c * x₀ + (D : ℤ) * d * y₀) * y₀ + (d * x₀ - c * y₀) * x₀ := by ring
        _ = ((p : ℤ) ^ (2 * α) * u) * y₀ + ((p : ℤ) ^ (2 * α) * v) * x₀ := by rw [← hu, ← hv]
        _ = (x₀ * v + y₀ * u) * (p : ℤ) ^ (2 * α) := by ring

/-- Conjugate version of `zsqrtd_dvd_iff_mod_pow`: `⟨x₀, -y₀⟩ ∣ ⟨c, d⟩` in `ℤ[√(-D)]` if and only
if `p ^ (2 * α) ∣ d * x₀ + c * y₀`. -/
theorem zsqrtd_conj_dvd_iff_mod_pow {D p α : ℕ} (hp : p.Prime) {x₀ y₀ c d : ℤ}
    (hxy_eq : x₀ ^ 2 + (D : ℤ) * y₀ ^ 2 = (p : ℤ) ^ (2 * α))
    (hcd_dvd : (p : ℤ) ^ (2 * α) ∣ c ^ 2 + (D : ℤ) * d ^ 2) :
    ((⟨x₀, -y₀⟩ : ℤ√(-D)) ∣ ⟨c, d⟩) ↔ (p : ℤ) ^ (2 * α) ∣ d * x₀ + c * y₀ := by
  have hxy' : x₀ ^ 2 + (D : ℤ) * (-y₀) ^ 2 = (p : ℤ) ^ (2 * α) := by
    linear_combination hxy_eq
  rw [zsqrtd_dvd_iff_mod_pow hp hxy' hcd_dvd]
  have heq : d * x₀ - c * (-y₀) = d * x₀ + c * y₀ := by ring
  rw [heq]

/-- **Lemma 3.4 (`lem:division`)**: if `p` is an odd prime with `¬ p ∣ D`, `1 ≤ α`,
`x₀² + D y₀² = p ^ (2 * α)` with `gcd(x₀, y₀) = 1`, and `p ^ (2 * α) ∣ c² + D d²` with
`gcd(c, d) = 1`, then **exactly one** of `⟨x₀, y₀⟩` or `⟨x₀, -y₀⟩` divides `⟨c, d⟩` in
`ℤ[√(-D)]`. -/
theorem zsqrtd_xor_dvd_of_prime_pow {D p α : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hp_not_D : ¬ p ∣ D) (hα : 1 ≤ α) {x₀ y₀ c d : ℤ}
    (hxy_eq : x₀ ^ 2 + (D : ℤ) * y₀ ^ 2 = (p : ℤ) ^ (2 * α))
    (hxy_cop : Int.gcd x₀ y₀ = 1)
    (hcd_dvd : (p : ℤ) ^ (2 * α) ∣ c ^ 2 + (D : ℤ) * d ^ 2)
    (hcd_cop : Int.gcd c d = 1) :
    Xor ((⟨x₀, y₀⟩ : ℤ√(-D)) ∣ ⟨c, d⟩) ((⟨x₀, -y₀⟩ : ℤ√(-D)) ∣ ⟨c, d⟩) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_not_two : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have h2nat : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) h2nat
    have hge2 : 2 ≤ p := hp.two_le
    have hp2 : p = 2 := by omega
    subst hp2
    exact (by decide : ¬ Odd 2) hp_odd
  have hp_not_DZ : ¬ (p : ℤ) ∣ (D : ℤ) := fun h ↦ hp_not_D (Int.natCast_dvd_natCast.mp h)
  have hp_dvd_pow : (p : ℤ) ∣ (p : ℤ) ^ (2 * α) := dvd_pow_self (p : ℤ) (by omega)
  have hprod_dvd : (p : ℤ) ^ (2 * α) ∣ (d * x₀ + c * y₀) * (d * x₀ - c * y₀) := by
    have hid : (d * x₀ + c * y₀) * (d * x₀ - c * y₀) =
        (x₀ ^ 2 + (D : ℤ) * y₀ ^ 2) * d ^ 2 - y₀ ^ 2 * (c ^ 2 + (D : ℤ) * d ^ 2) := by ring
    rw [hid]
    refine dvd_sub ?_ ?_
    · rw [hxy_eq]
      exact dvd_mul_of_dvd_left dvd_rfl _
    · exact dvd_mul_of_dvd_right hcd_dvd _
  have hnot_both : ¬ ((p : ℤ) ∣ d * x₀ + c * y₀ ∧ (p : ℤ) ∣ d * x₀ - c * y₀) := by
    rintro ⟨hplus, hminus⟩
    have h2dx : (p : ℤ) ∣ 2 * (d * x₀) := by
      have : 2 * (d * x₀) = (d * x₀ + c * y₀) + (d * x₀ - c * y₀) := by ring
      rw [this]
      exact dvd_add hplus hminus
    have h2cy : (p : ℤ) ∣ 2 * (c * y₀) := by
      have : 2 * (c * y₀) = (d * x₀ + c * y₀) - (d * x₀ - c * y₀) := by ring
      rw [this]
      exact dvd_sub hplus hminus
    have hdx : (p : ℤ) ∣ d * x₀ := (hpZ.dvd_or_dvd h2dx).resolve_left hp_not_two
    have hcy : (p : ℤ) ∣ c * y₀ := (hpZ.dvd_or_dvd h2cy).resolve_left hp_not_two
    have hp_x0_or_y0_contra : (p : ℤ) ∣ x₀ → (p : ℤ) ∣ y₀ → False := by
      intro hpx hpy
      have hpg : p ∣ Int.gcd x₀ y₀ := Int.dvd_gcd hpx hpy
      rw [hxy_cop] at hpg
      exact hp.not_dvd_one hpg
    rcases hpZ.dvd_or_dvd hdx with hpd | hpx
    · have hpc_not : ¬ (p : ℤ) ∣ c := by
        intro hpc
        have hpg : p ∣ Int.gcd c d := Int.dvd_gcd hpc hpd
        rw [hcd_cop] at hpg
        exact hp.not_dvd_one hpg
      have hpy : (p : ℤ) ∣ y₀ := (hpZ.dvd_or_dvd hcy).resolve_left hpc_not
      have hpx2 : (p : ℤ) ∣ x₀ ^ 2 := by
        have hsum : x₀ ^ 2 = (x₀ ^ 2 + (D : ℤ) * y₀ ^ 2) - (D : ℤ) * y₀ ^ 2 := by ring
        rw [hsum, hxy_eq]
        exact dvd_sub hp_dvd_pow (dvd_mul_of_dvd_right (dvd_pow hpy two_ne_zero) _)
      exact hp_x0_or_y0_contra (hpZ.dvd_of_dvd_pow hpx2) hpy
    · have hpDy2 : (p : ℤ) ∣ (D : ℤ) * y₀ ^ 2 := by
        have hsum : (D : ℤ) * y₀ ^ 2 = (x₀ ^ 2 + (D : ℤ) * y₀ ^ 2) - x₀ ^ 2 := by ring
        rw [hsum, hxy_eq]
        exact dvd_sub hp_dvd_pow (dvd_pow hpx two_ne_zero)
      have hpy2 : (p : ℤ) ∣ y₀ ^ 2 := (hpZ.dvd_or_dvd hpDy2).resolve_left hp_not_DZ
      exact hp_x0_or_y0_contra hpx (hpZ.dvd_of_dvd_pow hpy2)
  rw [zsqrtd_dvd_iff_mod_pow hp hxy_eq hcd_dvd, zsqrtd_conj_dvd_iff_mod_pow hp hxy_eq hcd_dvd]
  by_cases hp_plus : (p : ℤ) ∣ d * x₀ + c * y₀
  · right
    refine ⟨?_, fun hminus ↦ hnot_both ⟨hp_plus, dvd_trans hp_dvd_pow hminus⟩⟩
    have hp_not_minus : ¬ (p : ℤ) ∣ d * x₀ - c * y₀ := fun hm ↦ hnot_both ⟨hp_plus, hm⟩
    have hcop : IsCoprime ((p : ℤ) ^ (2 * α)) (d * x₀ - c * y₀) :=
      (hpZ.irreducible.coprime_iff_not_dvd.mpr hp_not_minus).pow_left
    exact hcop.dvd_of_dvd_mul_right hprod_dvd
  · left
    refine ⟨?_, fun hplus ↦ hp_plus (dvd_trans hp_dvd_pow hplus)⟩
    have hcop : IsCoprime ((p : ℤ) ^ (2 * α)) (d * x₀ + c * y₀) :=
      (hpZ.irreducible.coprime_iff_not_dvd.mpr hp_plus).pow_left
    exact hcop.dvd_of_dvd_mul_left hprod_dvd

/-! ### Lemma 3.5 (`lem:definezeta`) and Elementary Generators $\zeta_q$ -/

/-- For `1 < D`, associates in `ℤ[√(-D)]` differ only by sign `± 1`. -/
theorem zsqrtd_associated_iff_eq_or_neg {D : ℕ} (hD : 1 < D) (z w : ℤ√(-D)) :
    Associated z w ↔ z = w ∨ z = -w := by
  constructor
  · rintro ⟨u, rfl⟩
    have hnorm : u.1.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by omega) u.1).mpr u.isUnit
    rw [Zsqrtd.norm_def] at hnorm
    have him0 : u.1.im = 0 := by
      by_contra him
      have him2 : 1 ≤ u.1.im * u.1.im := by
        have hpos : 0 < u.1.im * u.1.im := mul_self_pos.mpr him
        omega
      have hre2 : 0 ≤ u.1.re * u.1.re := mul_self_nonneg u.1.re
      have hD2 : (2 : ℤ) ≤ D := by exact_mod_cast hD
      nlinarith
    have hre : u.1.re = 1 ∨ u.1.re = -1 := by
      rw [him0] at hnorm
      have hre1 : u.1.re * u.1.re = 1 := by linear_combination hnorm
      exact Int.eq_one_or_neg_one_of_mul_eq_one hre1
    have hu_val : u.1 = ⟨u.1.re, u.1.im⟩ := by ext <;> rfl
    rcases hre with h1 | hm1
    · left
      have hu1 : u.1 = 1 := by rw [hu_val, h1, him0]; rfl
      rw [hu1, mul_one]
    · right
      have hum1 : u.1 = -1 := by rw [hu_val, hm1, him0]; rfl
      rw [hum1, mul_neg_one, neg_neg]
  · rintro (h | h)
    · rw [h]
    · rw [h]; exact ⟨-1, by simp⟩

/-- **Uniqueness part of Lemma 3.5 (`lem:definezeta`)**: for `1 < D` squarefree and `p` an odd
prime, there is at most one normalized solution `(a, b, p)` to `x² + D y² = z²`. -/
theorem unique_isNormalizedSolution_prime {D p a₁ b₁ a₂ b₂ : ℕ} (hD : 1 < D)
    (hsf : Squarefree D) (hp : p.Prime) (hp_odd : Odd p)
    (h₁ : IsNormalizedSolution D a₁ b₁ p) (h₂ : IsNormalizedSolution D a₂ b₂ p) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hcop_pD : Nat.gcd p D = 1 := h₁.coprime_c_D hsf
  have hp_not_D : ¬ p ∣ D := by
    intro hpD
    have : p ∣ Nat.gcd p D := Nat.dvd_gcd dvd_rfl hpD
    rw [hcop_pD] at this
    exact hp.not_dvd_one this
  have hxy_eq : (a₁ : ℤ) ^ 2 + (D : ℤ) * (b₁ : ℤ) ^ 2 = (p : ℤ) ^ (2 * 1) := by
    have : a₁ ^ 2 + D * b₁ ^ 2 = p ^ 2 := h₁.2.2.2.1
    zify at this
    simpa [pow_two] using this
  have hcd_eq : (a₂ : ℤ) ^ 2 + (D : ℤ) * (b₂ : ℤ) ^ 2 = (p : ℤ) ^ (2 * 1) := by
    have : a₂ ^ 2 + D * b₂ ^ 2 = p ^ 2 := h₂.2.2.2.1
    zify at this
    simpa [pow_two] using this
  have hxy_cop : Int.gcd (a₁ : ℤ) (b₁ : ℤ) = 1 := by exact_mod_cast h₁.coprime_ab
  have hcd_cop : Int.gcd (a₂ : ℤ) (b₂ : ℤ) = 1 := by exact_mod_cast h₂.coprime_ab
  have hxor := zsqrtd_xor_dvd_of_prime_pow hp hp_odd hp_not_D le_rfl hxy_eq hxy_cop
    (hcd_eq ▸ dvd_rfl) hcd_cop
  have hunit_of_mul : ∀ (s : ℤ) (hs : s ^ 2 = 1) (u v : ℤ),
      (⟨(a₂ : ℤ), (b₂ : ℤ)⟩ : ℤ√(-D)) = ⟨u, v⟩ * ⟨(a₁ : ℤ), s * (b₁ : ℤ)⟩ →
        (⟨u, v⟩ : ℤ√(-D)) = 1 ∨ (⟨u, v⟩ : ℤ√(-D)) = -1 := by
    intro s hs u v hmul
    have hnorm := congrArg Zsqrtd.norm hmul
    rw [Zsqrtd.norm_mul] at hnorm
    simp only [Zsqrtd.norm_def] at hnorm
    have hnorm1 : (a₁ : ℤ) ^ 2 + (D : ℤ) * (b₁ : ℤ) ^ 2 = (p : ℤ) ^ 2 := by
      have : a₁ ^ 2 + D * b₁ ^ 2 = p ^ 2 := h₁.2.2.2.1
      zify at this
      exact this
    have hnorm2 : (a₂ : ℤ) ^ 2 + (D : ℤ) * (b₂ : ℤ) ^ 2 = (p : ℤ) ^ 2 := by
      have : a₂ ^ 2 + D * b₂ ^ 2 = p ^ 2 := h₂.2.2.2.1
      zify at this
      exact this
    have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero)
    have huv_norm : u ^ 2 + (D : ℤ) * v ^ 2 = 1 := by
      apply mul_right_cancel₀ hp2_ne
      calc
        (u ^ 2 + (D : ℤ) * v ^ 2) * (p : ℤ) ^ 2
            = (u * u - -(D : ℤ) * v * v) *
                ((a₁ : ℤ) * (a₁ : ℤ) - -(D : ℤ) * (s * (b₁ : ℤ)) * (s * (b₁ : ℤ))) := by
              have : (a₁ : ℤ) * (a₁ : ℤ) - -(D : ℤ) * (s * (b₁ : ℤ)) * (s * (b₁ : ℤ)) =
                  (a₁ : ℤ) ^ 2 + (D : ℤ) * s ^ 2 * (b₁ : ℤ) ^ 2 := by ring
              rw [this, hs, mul_one, hnorm1]
              ring
        _ = (a₂ : ℤ) * (a₂ : ℤ) - -(D : ℤ) * (b₂ : ℤ) * (b₂ : ℤ) := hnorm.symm
        _ = 1 * (p : ℤ) ^ 2 := by linear_combination hnorm2
    have hunit : IsUnit (⟨u, v⟩ : ℤ√(-D)) := by
      refine (Zsqrtd.norm_eq_one_iff' (by omega) ⟨u, v⟩).mp ?_
      rw [Zsqrtd.norm_def]
      linear_combination huv_norm
    obtain ⟨w, hw⟩ := hunit
    have hassoc : Associated (1 : ℤ√(-D)) ⟨u, v⟩ := ⟨w, by rw [one_mul, hw]⟩
    rcases (zsqrtd_associated_iff_eq_or_neg hD 1 ⟨u, v⟩).mp hassoc with h1 | hm1
    · left; exact h1.symm
    · right; exact neg_eq_iff_eq_neg.mp hm1.symm
  rcases hxor with ⟨⟨⟨u, v⟩, hmul⟩, _⟩ | ⟨⟨⟨u, v⟩, hmul⟩, _⟩
  · have hmul' : (⟨(a₂ : ℤ), (b₂ : ℤ)⟩ : ℤ√(-D)) = ⟨u, v⟩ * ⟨(a₁ : ℤ), 1 * (b₁ : ℤ)⟩ := by
      simpa [mul_comm] using hmul
    rcases hunit_of_mul 1 (by ring) u v hmul' with hu1 | hum1
    · rw [hu1, one_mul] at hmul'
      have haZ : (a₂ : ℤ) = (a₁ : ℤ) := congrArg Zsqrtd.re hmul'
      have hbZ : (b₂ : ℤ) = (b₁ : ℤ) := by simpa using congrArg Zsqrtd.im hmul'
      exact ⟨(Int.ofNat_inj.mp haZ).symm, (Int.ofNat_inj.mp hbZ).symm⟩
    · rw [hum1, neg_one_mul] at hmul'
      have haZ : (a₂ : ℤ) = -(a₁ : ℤ) := congrArg Zsqrtd.re hmul'
      have ha1 : 0 < a₁ := h₁.1
      have ha2 : 0 < a₂ := h₂.1
      omega
  · have hmul' : (⟨(a₂ : ℤ), (b₂ : ℤ)⟩ : ℤ√(-D)) = ⟨u, v⟩ * ⟨(a₁ : ℤ), (-1) * (b₁ : ℤ)⟩ := by
      simpa [mul_comm] using hmul
    rcases hunit_of_mul (-1) (by ring) u v hmul' with hu1 | hum1
    · rw [hu1, one_mul] at hmul'
      have hbZ : (b₂ : ℤ) = -(b₁ : ℤ) := by simpa using congrArg Zsqrtd.im hmul'
      have hb1 : 0 < b₁ := h₁.2.1
      have hb2 : 0 < b₂ := h₂.2.1
      omega
    · rw [hum1, neg_one_mul] at hmul'
      have haZ : (a₂ : ℤ) = -(a₁ : ℤ) := congrArg Zsqrtd.re hmul'
      have ha1 : 0 < a₁ := h₁.1
      have ha2 : 0 < a₂ := h₂.1
      omega

/-- **Existence and uniqueness for $p \in S$ (Lemma 3.5, `lem:definezeta`)**: when `1 < D` is
squarefree, `PosDefProperClass (4 * D)` is an elementary `2`-group, and `p` is an odd prime with
`legendreSym p (-D) = 1`, there exists a unique pair `(a, b) : ℕ × ℕ` such that
`IsNormalizedSolution D a b p`. -/
theorem existsUnique_isNormalizedSolution_prime (D : ℕ) {p : ℕ}
    [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (hp : p.Prime) (hp_odd : Odd p) [Fact p.Prime] (hleg : legendreSym p (-(D : ℤ)) = 1) :
    ∃! ab : ℕ × ℕ, IsNormalizedSolution D ab.1 ab.2 p := by
  have hp_gt : 1 < p := hp.one_lt
  obtain ⟨a, b, hsol⟩ := exists_isNormalizedSolution_of_forall_legendreSym D hp_gt hp_odd hC
    fun q hq _ ↦ by
      rw [hp.primeFactors, Finset.mem_singleton] at hq
      subst hq
      exact hleg
  refine ⟨(a, b), hsol, ?_⟩
  rintro ⟨a', b'⟩ hsol'
  obtain ⟨ha, hb⟩ := unique_isNormalizedSolution_prime hD hsf hp hp_odd hsol' hsol
  exact Prod.ext ha hb

/-- The set $S = \{\text{odd prime } q : \leg{-D}{q} = 1\}$ of split odd primes. -/
def IsSplitOddPrime (D q : ℕ) : Prop :=
  q.Prime ∧ Odd q ∧ ∀ [Fact q.Prime], legendreSym q (-(D : ℤ)) = 1

/-- Definitional formula for `IsSplitOddPrime`. -/
theorem isSplitOddPrime_def (D q : ℕ) :
    IsSplitOddPrime D q = (q.Prime ∧ Odd q ∧ ∀ [Fact q.Prime], legendreSym q (-(D : ℤ)) = 1) :=
  rfl

/-- Unfolding characterization of `IsSplitOddPrime`. -/
@[simp]
theorem isSplitOddPrime_iff {D q : ℕ} :
    IsSplitOddPrime D q ↔ q.Prime ∧ Odd q ∧ ∀ [Fact q.Prime], legendreSym q (-(D : ℤ)) = 1 :=
  Iff.rfl

/-- Subtype $S$ of odd primes $q$ satisfying $\leg{-D}{q} = 1$. -/
abbrev SplitOddPrime (D : ℕ) :=
  {q : ℕ // IsSplitOddPrime D q}

/-- Unique positive normalized triple `(x₀, y₀)` with `x₀² + D y₀² = q²` for `q ∈ S`. -/
noncomputable def elemTriple (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (q : SplitOddPrime D) : ℕ × ℕ :=
  have : Fact q.1.Prime := ⟨q.2.1⟩
  Classical.choose (existsUnique_isNormalizedSolution_prime D hD hsf hC q.2.1 q.2.2.1 q.2.2.2)

/-- Specification of `elemTriple`: `(x₀, y₀, q)` is a normalized solution. -/
theorem elemTriple_spec (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (q : SplitOddPrime D) :
    IsNormalizedSolution D (elemTriple D hD hsf hC q).1 (elemTriple D hD hsf hC q).2 q.1 := by
  have : Fact q.1.Prime := ⟨q.2.1⟩
  exact (Classical.choose_spec
    (existsUnique_isNormalizedSolution_prime D hD hsf hC q.2.1 q.2.2.1 q.2.2.2)).1

/-- Uniqueness characterization of `elemTriple`. -/
theorem elemTriple_eq_of_isNormalizedSolution (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (q : SplitOddPrime D) {a b : ℕ} (h : IsNormalizedSolution D a b q.1) :
    (a, b) = elemTriple D hD hsf hC q := by
  have : Fact q.1.Prime := ⟨q.2.1⟩
  exact (Classical.choose_spec
    (existsUnique_isNormalizedSolution_prime D hD hsf hC q.2.1 q.2.2.1 q.2.2.2)).2 (a, b) h

/-- The elementary solution $\zeta_q = (x_0 + y_0\sqrt{-D})/q \in G_D(\mathbb{Q})$ for $q \in S$. -/
noncomputable def elemZeta (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (q : SplitOddPrime D) : PellCircle D :=
  ofNormalizedSolution (elemTriple_spec D hD hsf hC q)

/-- Coordinate formula for `elemZeta`. -/
@[simp]
theorem elemZeta_val (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (q : SplitOddPrime D) :
    (elemZeta D hD hsf hC q).1 =
      ⟨((elemTriple D hD hsf hC q).1 : ℚ) / q.1, ((elemTriple D hD hsf hC q).2 : ℚ) / q.1⟩ :=
  rfl

/-- Powers of a primitive prime-norm element `⟨x₀, y₀⟩ ^ n` in `ℤ[√(-D)]` have norm `p ^ (2 * n)`
and coprime coordinates. -/
theorem zsqrtd_pow_coprime_of_prime {D p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hp_not_D : ¬ p ∣ D) {x₀ y₀ : ℤ}
    (hxy_eq : x₀ ^ 2 + (D : ℤ) * y₀ ^ 2 = (p : ℤ) ^ 2) (hxy_cop : Int.gcd x₀ y₀ = 1) (n : ℕ) :
    ((⟨x₀, y₀⟩ : ℤ√(-D)) ^ n).re ^ 2 + (D : ℤ) * ((⟨x₀, y₀⟩ : ℤ√(-D)) ^ n).im ^ 2 =
      (p : ℤ) ^ (2 * n) ∧
    Int.gcd ((⟨x₀, y₀⟩ : ℤ√(-D)) ^ n).re ((⟨x₀, y₀⟩ : ℤ√(-D)) ^ n).im = 1 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    obtain ⟨hnorm_n, hcop_n⟩ := ih
    let w : ℤ√(-D) := (⟨x₀, y₀⟩ : ℤ√(-D)) ^ n
    have hw_succ : (⟨x₀, y₀⟩ : ℤ√(-D)) ^ (n + 1) = w * ⟨x₀, y₀⟩ := pow_succ _ n
    have hnorm_succ : (w * ⟨x₀, y₀⟩).re ^ 2 + (D : ℤ) * (w * ⟨x₀, y₀⟩).im ^ 2 =
        (p : ℤ) ^ (2 * (n + 1)) := by
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      have hbrahma := sq_add_mul_sq_mul_sq_add_mul_sq_sub (D : ℤ) w.re w.im x₀ y₀
      calc
        (w.re * x₀ + -(D : ℤ) * w.im * y₀) ^ 2 + (D : ℤ) * (w.re * y₀ + w.im * x₀) ^ 2
            = (w.re ^ 2 + (D : ℤ) * w.im ^ 2) * (x₀ ^ 2 + (D : ℤ) * y₀ ^ 2) := by
              linear_combination -hbrahma
        _ = (p : ℤ) ^ (2 * n) * (p : ℤ) ^ 2 := by rw [hnorm_n, hxy_eq]
        _ = (p : ℤ) ^ (2 * (n + 1)) := by rw [← pow_add]; ring_nf
    refine ⟨hw_succ ▸ hnorm_succ, ?_⟩
    rw [hw_succ]
    by_contra hne
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    have hq_re : (q : ℤ) ∣ (w * ⟨x₀, y₀⟩).re :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hqdvd) (Int.gcd_dvd_left _ _)
    have hq_im : (q : ℤ) ∣ (w * ⟨x₀, y₀⟩).im :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hqdvd) (Int.gcd_dvd_right _ _)
    have hq_norm : (q : ℤ) ∣ (p : ℤ) ^ (2 * (n + 1)) := by
      rw [← hnorm_succ]
      exact dvd_add (dvd_pow hq_re two_ne_zero) (dvd_mul_of_dvd_right (dvd_pow hq_im two_ne_zero) _)
    have hq_eq_p : q = p := by
      have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hq_norm)
      exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p
    rw [hq_eq_p] at hq_re hq_im
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [w, pow_zero, one_mul] at hq_re hq_im
      have hpg : p ∣ Int.gcd x₀ y₀ := Int.dvd_gcd hq_re hq_im
      rw [hxy_cop] at hpg
      exact hp.not_dvd_one hpg
    · have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_not_two : ¬ (p : ℤ) ∣ 2 := by
        intro h2
        have h2nat : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
        have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) h2nat
        have hge2 : 2 ≤ p := hp.two_le
        have hp2 : p = 2 := by omega
        subst hp2
        exact (by decide : ¬ Odd 2) hp_odd
      have hp_not_DZ : ¬ (p : ℤ) ∣ (D : ℤ) := fun h ↦ hp_not_D (Int.natCast_dvd_natCast.mp h)
      have hp_plus : (p : ℤ) ∣ w.re * y₀ + w.im * x₀ := by
        simpa [Zsqrtd.im_mul] using hq_im
      have hp_minus : (p : ℤ) ∣ w.im * x₀ - w.re * y₀ := by
        have hdvd_self : (⟨x₀, y₀⟩ : ℤ√(-D)) ∣ ⟨w.re, w.im⟩ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          refine ⟨(⟨x₀, y₀⟩ : ℤ√(-D)) ^ m, ?_⟩
          dsimp [w]
          rw [pow_succ']
        have hxy_eq1 : x₀ ^ 2 + (D : ℤ) * y₀ ^ 2 = (p : ℤ) ^ (2 * 1) := by simpa using hxy_eq
        have hw_dvd : (p : ℤ) ^ (2 * 1) ∣ w.re ^ 2 + (D : ℤ) * w.im ^ 2 := by
          rw [hnorm_n]
          exact pow_dvd_pow (p : ℤ) (by omega)
        have hpow2_dvd := (zsqrtd_dvd_iff_mod_pow hp hxy_eq1 hw_dvd).mp hdvd_self
        exact dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hpow2_dvd
      have h2wy0 : (p : ℤ) ∣ 2 * (w.re * y₀) := by
        have : 2 * (w.re * y₀) = (w.re * y₀ + w.im * x₀) - (w.im * x₀ - w.re * y₀) := by ring
        rw [this]
        exact dvd_sub hp_plus hp_minus
      have h2wx0 : (p : ℤ) ∣ 2 * (w.im * x₀) := by
        have : 2 * (w.im * x₀) = (w.re * y₀ + w.im * x₀) + (w.im * x₀ - w.re * y₀) := by ring
        rw [this]
        exact dvd_add hp_plus hp_minus
      have hwy0 : (p : ℤ) ∣ w.re * y₀ := (hpZ.dvd_or_dvd h2wy0).resolve_left hp_not_two
      have hwx0 : (p : ℤ) ∣ w.im * x₀ := (hpZ.dvd_or_dvd h2wx0).resolve_left hp_not_two
      have hp_dvd_pow_n : (p : ℤ) ∣ (p : ℤ) ^ (2 * n) := dvd_pow_self (p : ℤ) (by omega)
      have hp_w_contra : (p : ℤ) ∣ w.re → (p : ℤ) ∣ w.im → False := by
        intro hpw1 hpw2
        have hpg : p ∣ Int.gcd w.re w.im := Int.dvd_gcd hpw1 hpw2
        rw [hcop_n] at hpg
        exact hp.not_dvd_one hpg
      have hp_xy_contra : (p : ℤ) ∣ x₀ → (p : ℤ) ∣ y₀ → False := by
        intro hpx hpy
        have hpg : p ∣ Int.gcd x₀ y₀ := Int.dvd_gcd hpx hpy
        rw [hxy_cop] at hpg
        exact hp.not_dvd_one hpg
      rcases hpZ.dvd_or_dvd hwy0 with hpw1 | hpy
      · have hpw2_not : ¬ (p : ℤ) ∣ w.im := fun hpw2 ↦ hp_w_contra hpw1 hpw2
        have hpx : (p : ℤ) ∣ x₀ := (hpZ.dvd_or_dvd hwx0).resolve_left hpw2_not
        have hpy2 : (p : ℤ) ∣ y₀ ^ 2 := by
          have hpDy2 : (p : ℤ) ∣ (D : ℤ) * y₀ ^ 2 := by
            have hsum : (D : ℤ) * y₀ ^ 2 = (x₀ ^ 2 + (D : ℤ) * y₀ ^ 2) - x₀ ^ 2 := by ring
            rw [hsum, hxy_eq]
            exact dvd_sub (dvd_pow_self (p : ℤ) two_ne_zero) (dvd_pow hpx two_ne_zero)
          exact (hpZ.dvd_or_dvd hpDy2).resolve_left hp_not_DZ
        exact hp_xy_contra hpx (hpZ.dvd_of_dvd_pow hpy2)
      · have hpx_not : ¬ (p : ℤ) ∣ x₀ := fun hpx ↦ hp_xy_contra hpx hpy
        have hpw2 : (p : ℤ) ∣ w.im := (hpZ.dvd_or_dvd hwx0).resolve_right hpx_not
        have hpw1_2 : (p : ℤ) ∣ w.re ^ 2 := by
          have hsum : w.re ^ 2 = (w.re ^ 2 + (D : ℤ) * w.im ^ 2) - (D : ℤ) * w.im ^ 2 := by ring
          rw [hsum, hnorm_n]
          exact dvd_sub hp_dvd_pow_n (dvd_mul_of_dvd_right (dvd_pow hpw2 two_ne_zero) _)
        exact hp_w_contra (hpZ.dvd_of_dvd_pow hpw1_2) hpw2

/-- Reduced rational representation of `elemZeta ... q ^ e` for any `e : ℤ`. -/
theorem elemZeta_zpow_repr (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (q : SplitOddPrime D) (e : ℤ) :
    ∃ a b : ℤ, Int.gcd a b = 1 ∧
      a ^ 2 + (D : ℤ) * b ^ 2 = ((q.1 ^ e.natAbs : ℕ) : ℤ) ^ 2 ∧
      (elemZeta D hD hsf hC q ^ e).1 =
        ⟨(a : ℚ) / (q.1 ^ e.natAbs : ℕ), (b : ℚ) / (q.1 ^ e.natAbs : ℕ)⟩ := by
  have hspec := elemTriple_spec D hD hsf hC q
  let x₀ : ℤ := (elemTriple D hD hsf hC q).1
  let y₀ : ℤ := (elemTriple D hD hsf hC q).2
  have hxy_eq : x₀ ^ 2 + (D : ℤ) * y₀ ^ 2 = (q.1 : ℤ) ^ 2 := by
    have : (elemTriple D hD hsf hC q).1 ^ 2 + D * (elemTriple D hD hsf hC q).2 ^ 2 = q.1 ^ 2 :=
      hspec.2.2.2.1
    zify at this
    exact this
  have hxy_cop : Int.gcd x₀ y₀ = 1 := by exact_mod_cast hspec.coprime_ab
  have hq_not_D : ¬ q.1 ∣ D := by
    have hcop := hspec.coprime_c_D hsf
    intro hqd
    have : q.1 ∣ Nat.gcd q.1 D := Nat.dvd_gcd dvd_rfl hqd
    rw [hcop] at this
    exact q.2.1.not_dvd_one this
  have hpow_npow : ∀ (s : ℤ) (hs : s ^ 2 = 1) (n : ℕ),
      let w : ℤ√(-D) := (⟨x₀, s * y₀⟩ : ℤ√(-D)) ^ n
      w.re ^ 2 + (D : ℤ) * w.im ^ 2 = ((q.1 ^ n : ℕ) : ℤ) ^ 2 ∧
      Int.gcd w.re w.im = 1 ∧
      ((⟨⟨(x₀ : ℚ) / q.1, (s * y₀ : ℚ) / q.1⟩, by
        rw [mem_pellCircle_iff]
        have hq_ne : (q.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.2.1.ne_zero
        have hxyQ : (x₀ : ℚ) ^ 2 + (D : ℚ) * (y₀ : ℚ) ^ 2 = (q.1 : ℚ) ^ 2 := by
          exact_mod_cast hxy_eq
        have hsQ : (s : ℚ) ^ 2 = 1 := by exact_mod_cast hs
        dsimp only
        field_simp
        linear_combination hxyQ + (D : ℚ) * (y₀ : ℚ) ^ 2 * hsQ⟩ : PellCircle D) ^ n).1 =
        ⟨(w.re : ℚ) / (q.1 ^ n : ℕ), (w.im : ℚ) / (q.1 ^ n : ℕ)⟩ := by
    intro s hs n
    have hxy_s : x₀ ^ 2 + (D : ℤ) * (s * y₀) ^ 2 = (q.1 : ℤ) ^ 2 := by
      calc
        x₀ ^ 2 + (D : ℤ) * (s * y₀) ^ 2 = x₀ ^ 2 + (D : ℤ) * y₀ ^ 2 * s ^ 2 := by ring
        _ = (q.1 : ℤ) ^ 2 := by rw [hs, mul_one, hxy_eq]
    have hcop_s : Int.gcd x₀ (s * y₀) = 1 := by
      have habs : (s * y₀).natAbs = y₀.natAbs := by
        rw [Int.natAbs_mul]
        have hs1 : s.natAbs = 1 := by
          rcases Int.eq_one_or_neg_one_of_mul_eq_one (by linear_combination hs : s * s = 1) with
            rfl | rfl <;> rfl
        rw [hs1, one_mul]
      change x₀.natAbs.gcd (s * y₀).natAbs = 1
      rw [habs]
      exact hxy_cop
    obtain ⟨hnorm, hcop⟩ := zsqrtd_pow_coprime_of_prime q.2.1 q.2.2.1 hq_not_D hxy_s hcop_s n
    refine ⟨?_, hcop, ?_⟩
    · push_cast
      rw [← pow_mul, mul_comm n 2]
      exact hnorm
    · induction n with
      | zero =>
        simp only [pow_zero, OneMemClass.coe_one, Nat.cast_one, div_one]
        ext <;> rfl
      | succ n ih =>
        obtain ⟨hnorm_n, hcop_n⟩ :=
          zsqrtd_pow_coprime_of_prime q.2.1 q.2.2.1 hq_not_D hxy_s hcop_s n
        rw [pow_succ, Submonoid.coe_mul, ih hnorm_n hcop_n]
        have hq_ne : (q.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.2.1.ne_zero
        have hqn_ne : ((q.1 ^ n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n q.2.1.ne_zero)
        let wn : ℤ√(-D) := (⟨x₀, s * y₀⟩ : ℤ√(-D)) ^ n
        have hsucc_w : (⟨x₀, s * y₀⟩ : ℤ√(-D)) ^ (n + 1) = wn * ⟨x₀, s * y₀⟩ := pow_succ _ n
        rw [hsucc_w]
        ext
        · simp only [QuadraticAlgebra.re_mul, Int.cast_neg, Int.cast_natCast,
            Zsqrtd.re_mul, Nat.pow_succ, Nat.cast_mul, Int.cast_add, Int.cast_mul]
          field_simp
          ring
        · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero, Zsqrtd.im_mul, Nat.pow_succ,
            Nat.cast_mul, Int.cast_add, Int.cast_mul]
          field_simp
          ring
  rcases le_or_gt 0 e with he | he
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he
    simp only [Int.natAbs_natCast, zpow_natCast]
    obtain ⟨hnorm, hcop, hval⟩ := hpow_npow 1 (by ring) n
    refine ⟨((⟨x₀, 1 * y₀⟩ : ℤ√(-D)) ^ n).re, ((⟨x₀, 1 * y₀⟩ : ℤ√(-D)) ^ n).im, hcop, hnorm, ?_⟩
    have hzeta1 : elemZeta D hD hsf hC q =
        ⟨⟨(x₀ : ℚ) / q.1, ((1 : ℤ) * y₀ : ℚ) / q.1⟩, by
          rw [mem_pellCircle_iff]
          have hq_ne : (q.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.2.1.ne_zero
          have hxyQ : (x₀ : ℚ) ^ 2 + (D : ℚ) * (y₀ : ℚ) ^ 2 = (q.1 : ℚ) ^ 2 := by
            exact_mod_cast hxy_eq
          dsimp only
          field_simp
          linear_combination hxyQ⟩ := by
      apply Subtype.ext
      ext <;> simp [elemZeta, x₀, y₀]
    rw [hzeta1]
    exact hval
  · have he_eq : e = -(e.natAbs : ℤ) := by omega
    have hzpow : elemZeta D hD hsf hC q ^ e = ((elemZeta D hD hsf hC q)⁻¹) ^ e.natAbs := by
      conv_lhs => rw [he_eq]
      rw [zpow_neg, zpow_natCast, ← inv_pow]
    obtain ⟨hnorm, hcop, hval⟩ := hpow_npow (-1) (by ring) e.natAbs
    refine ⟨((⟨x₀, (-1) * y₀⟩ : ℤ√(-D)) ^ e.natAbs).re,
      ((⟨x₀, (-1) * y₀⟩ : ℤ√(-D)) ^ e.natAbs).im, hcop, hnorm, ?_⟩
    rw [hzpow]
    have hzeta_inv : (elemZeta D hD hsf hC q)⁻¹ =
        ⟨⟨(x₀ : ℚ) / q.1, (((-1 : ℤ) : ℚ) * (y₀ : ℚ)) / q.1⟩, by
          rw [mem_pellCircle_iff]
          have hq_ne : (q.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.2.1.ne_zero
          have hxyQ : (x₀ : ℚ) ^ 2 + (D : ℚ) * (y₀ : ℚ) ^ 2 = (q.1 : ℚ) ^ 2 := by
            exact_mod_cast hxy_eq
          dsimp only
          field_simp
          push_cast
          linear_combination hxyQ⟩ := by
      apply Subtype.ext
      change star (elemZeta D hD hsf hC q).1 = _
      ext
      · rw [QuadraticAlgebra.re_star]
        simp [elemZeta, x₀]
      · rw [QuadraticAlgebra.im_star]
        simp [elemZeta, y₀, neg_div]
    rw [hzeta_inv]
    exact hval

/-! ### Lemma 3.7 (`lem:multsols`) and Theorem 3.8 (`thm:retrievesols`) -/

/-- **Lemma 3.7 (`lem:multsols`)**: if `D` is squarefree, `Nat.Coprime c₁ c₂`, `Int.gcd a₁ b₁ = 1`,
`Int.gcd a₂ b₂ = 1`, `a₁² + D b₁² = c₁²`, and `a₂² + D b₂² = c₂²`, then
`a₁ a₂ - D b₁ b₂` and `a₁ b₂ + a₂ b₁` are coprime. -/
theorem coprime_ellipse_mul {D : ℕ} (hsf : Squarefree D) {a₁ b₁ a₂ b₂ : ℤ} {c₁ c₂ : ℕ}
    (hcop_c : Nat.Coprime c₁ c₂) (hg₁ : Int.gcd a₁ b₁ = 1) (hg₂ : Int.gcd a₂ b₂ = 1)
    (heq₁ : a₁ ^ 2 + (D : ℤ) * b₁ ^ 2 = (c₁ : ℤ) ^ 2)
    (heq₂ : a₂ ^ 2 + (D : ℤ) * b₂ ^ 2 = (c₂ : ℤ) ^ 2) :
    Int.gcd (a₁ * a₂ - (D : ℤ) * b₁ * b₂) (a₁ * b₂ + a₂ * b₁) = 1 := by
  by_contra hne
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq_re : (q : ℤ) ∣ a₁ * a₂ - (D : ℤ) * b₁ * b₂ :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hqdvd) (Int.gcd_dvd_left _ _)
  have hq_im : (q : ℤ) ∣ a₁ * b₂ + a₂ * b₁ :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hqdvd) (Int.gcd_dvd_right _ _)
  have hq_b1c2 : (q : ℤ) ∣ b₁ * (c₂ : ℤ) ^ 2 := by
    have hid : b₁ * (c₂ : ℤ) ^ 2 =
        (-b₂) * (a₁ * a₂ - (D : ℤ) * b₁ * b₂) + a₂ * (a₁ * b₂ + a₂ * b₁) := by
      linear_combination -b₁ * heq₂
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hq_re _) (dvd_mul_of_dvd_right hq_im _)
  have hq_not_b1 : ¬ (q : ℤ) ∣ b₁ := by
    intro hqb1
    have hqa1a2 : (q : ℤ) ∣ a₁ * a₂ := by
      have : a₁ * a₂ = (a₁ * a₂ - (D : ℤ) * b₁ * b₂) + (D : ℤ) * b₂ * b₁ := by ring
      rw [this]
      exact dvd_add hq_re (dvd_mul_of_dvd_right hqb1 _)
    have hqa1b2 : (q : ℤ) ∣ a₁ * b₂ := by
      have : a₁ * b₂ = (a₁ * b₂ + a₂ * b₁) - a₂ * b₁ := by ring
      rw [this]
      exact dvd_sub hq_im (dvd_mul_of_dvd_right hqb1 _)
    have hq_not_a1 : ¬ (q : ℤ) ∣ a₁ := by
      intro hqa1
      have hqg : q ∣ Int.gcd a₁ b₁ := Int.dvd_gcd hqa1 hqb1
      rw [hg₁] at hqg
      exact hq.not_dvd_one hqg
    have hqa2 : (q : ℤ) ∣ a₂ := (hqZ.dvd_or_dvd hqa1a2).resolve_left hq_not_a1
    have hqb2 : (q : ℤ) ∣ b₂ := (hqZ.dvd_or_dvd hqa1b2).resolve_left hq_not_a1
    have hqg2 : q ∣ Int.gcd a₂ b₂ := Int.dvd_gcd hqa2 hqb2
    rw [hg₂] at hqg2
    exact hq.not_dvd_one hqg2
  have hq_c2 : q ∣ c₂ :=
    hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp ((hqZ.dvd_or_dvd hq_b1c2).resolve_left hq_not_b1))
  have hq_a2c1 : (q : ℤ) ∣ a₂ * (c₁ : ℤ) ^ 2 := by
    have hid : a₂ * (c₁ : ℤ) ^ 2 =
        a₁ * (a₁ * a₂ - (D : ℤ) * b₁ * b₂) + (D : ℤ) * b₁ * (a₁ * b₂ + a₂ * b₁) := by
      linear_combination -a₂ * heq₁
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hq_re _) (dvd_mul_of_dvd_right hq_im _)
  have hq_not_a2 : ¬ (q : ℤ) ∣ a₂ := by
    intro hqa2
    have hqDb1b2 : (q : ℤ) ∣ (D : ℤ) * b₁ * b₂ := by
      have : (D : ℤ) * b₁ * b₂ = a₁ * a₂ - (a₁ * a₂ - (D : ℤ) * b₁ * b₂) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hqa2 _) hq_re
    have hqa1b2 : (q : ℤ) ∣ a₁ * b₂ := by
      have : a₁ * b₂ = (a₁ * b₂ + a₂ * b₁) - b₁ * a₂ := by ring
      rw [this]
      exact dvd_sub hq_im (dvd_mul_of_dvd_right hqa2 _)
    have hq_not_b2 : ¬ (q : ℤ) ∣ b₂ := by
      intro hqb2
      have hqg2 : q ∣ Int.gcd a₂ b₂ := Int.dvd_gcd hqa2 hqb2
      rw [hg₂] at hqg2
      exact hq.not_dvd_one hqg2
    have hq_not_D : ¬ (q : ℤ) ∣ (D : ℤ) := by
      intro hqD
      have hq2_c2 : (q : ℤ) ^ 2 ∣ (c₂ : ℤ) ^ 2 :=
        pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hq_c2) 2
      have hq2_Db2 : (q : ℤ) ^ 2 ∣ (D : ℤ) * b₂ ^ 2 := by
        have : (D : ℤ) * b₂ ^ 2 = (c₂ : ℤ) ^ 2 - a₂ ^ 2 := by linear_combination heq₂
        rw [this]
        exact dvd_sub hq2_c2 (pow_dvd_pow_of_dvd hqa2 2)
      have hq2_D : q ^ 2 ∣ D := by
        have hcop_qb2 : IsCoprime ((q : ℤ) ^ 2) (b₂ ^ 2) :=
          (hqZ.irreducible.coprime_iff_not_dvd.mpr hq_not_b2).pow_left.pow_right
        exact Int.natCast_dvd_natCast.mp (hcop_qb2.dvd_of_dvd_mul_right hq2_Db2)
      exact hq.not_isUnit (hsf q (by simpa [sq] using hq2_D))
    have hqDb1 : (q : ℤ) ∣ (D : ℤ) * b₁ := (hqZ.dvd_or_dvd hqDb1b2).resolve_right hq_not_b2
    have hqb1 : (q : ℤ) ∣ b₁ := (hqZ.dvd_or_dvd hqDb1).resolve_left hq_not_D
    have hqa1 : (q : ℤ) ∣ a₁ := (hqZ.dvd_or_dvd hqa1b2).resolve_right hq_not_b2
    have hqg1 : q ∣ Int.gcd a₁ b₁ := Int.dvd_gcd hqa1 hqb1
    rw [hg₁] at hqg1
    exact hq.not_dvd_one hqg1
  have hq_c1 : q ∣ c₁ :=
    hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp ((hqZ.dvd_or_dvd hq_a2c1).resolve_left hq_not_a2))
  have hqg_c : q ∣ Nat.gcd c₁ c₂ := Nat.dvd_gcd hq_c1 hq_c2
  rw [hcop_c] at hqg_c
  exact hq.not_dvd_one hqg_c

/-- Corollary of Lemma 3.7 (`lem:multsols`): multiplying two coprime-denominator reduced
rational points on `x² + D y² = 1` for `1 < D` squarefree yields a normalized solution
with denominator `c₁ * c₂` whenever `1 < c₁ * c₂`. -/
theorem isNormalizedSolution_ellipse_mul {D : ℕ} (hD : 1 < D) (hsf : Squarefree D)
    {a₁ b₁ a₂ b₂ : ℤ} {c₁ c₂ : ℕ} (hc : 1 < c₁ * c₂) (hcop_c : Nat.Coprime c₁ c₂)
    (hg₁ : Int.gcd a₁ b₁ = 1) (hg₂ : Int.gcd a₂ b₂ = 1)
    (heq₁ : a₁ ^ 2 + (D : ℤ) * b₁ ^ 2 = (c₁ : ℤ) ^ 2)
    (heq₂ : a₂ ^ 2 + (D : ℤ) * b₂ ^ 2 = (c₂ : ℤ) ^ 2) :
    IsNormalizedSolution D (a₁ * a₂ - (D : ℤ) * b₁ * b₂).natAbs
      (a₁ * b₂ + a₂ * b₁).natAbs (c₁ * c₂) := by
  have hcop_ab := coprime_ellipse_mul hsf hcop_c hg₁ hg₂ heq₁ heq₂
  have hbrahma := sq_add_mul_sq_mul_sq_add_mul_sq_sub (D : ℤ) a₁ b₁ a₂ b₂
  have heq12 : (a₁ * a₂ - (D : ℤ) * b₁ * b₂) ^ 2 + (D : ℤ) * (a₁ * b₂ + a₂ * b₁) ^ 2 =
      ((c₁ * c₂ : ℕ) : ℤ) ^ 2 := by
    calc
      (a₁ * a₂ - (D : ℤ) * b₁ * b₂) ^ 2 + (D : ℤ) * (a₁ * b₂ + a₂ * b₁) ^ 2
          = (a₁ ^ 2 + (D : ℤ) * b₁ ^ 2) * (a₂ ^ 2 + (D : ℤ) * b₂ ^ 2) := hbrahma.symm
      _ = (c₁ : ℤ) ^ 2 * (c₂ : ℤ) ^ 2 := by rw [heq₁, heq₂]
      _ = ((c₁ * c₂ : ℕ) : ℤ) ^ 2 := by push_cast; ring
  have heq_nat : (a₁ * a₂ - (D : ℤ) * b₁ * b₂).natAbs ^ 2 +
      D * (a₁ * b₂ + a₂ * b₁).natAbs ^ 2 = (c₁ * c₂) ^ 2 := by
    zify
    rw [sq_abs, sq_abs]
    push_cast at heq12
    exact heq12
  have hgcd_nat : Nat.gcd (a₁ * a₂ - (D : ℤ) * b₁ * b₂).natAbs
      (Nat.gcd (a₁ * b₂ + a₂ * b₁).natAbs (c₁ * c₂)) = 1 := by
    have hgab : (a₁ * a₂ - (D : ℤ) * b₁ * b₂).natAbs.gcd (a₁ * b₂ + a₂ * b₁).natAbs = 1 := hcop_ab
    exact Nat.dvd_one.mp (hgab ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  exact (isNormalizedSolution_iff_of_one_lt_of_squarefree hD hsf hc).mpr ⟨heq_nat, hgcd_nat⟩

/-- Reduced rational representation of any product `u * ∏_{q ∈ f.support} ζ_q ^ (f q)`:
its reduced denominator is `∏_{q ∈ f.support} q ^ |f q|`. -/
theorem finsupp_prod_elemZeta_reduced_repr (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (u : pellUnits D) (f : SplitOddPrime D →₀ ℤ) :
    let c : ℕ := f.prod fun q e ↦ q.1 ^ e.natAbs
    ∃ a b : ℤ, 0 < c ∧ Int.gcd a b = 1 ∧
      a ^ 2 + (D : ℤ) * b ^ 2 = (c : ℤ) ^ 2 ∧
      (u.1 * f.prod fun q e ↦ elemZeta D hD hsf hC q ^ e).1 = ⟨(a : ℚ) / c, (b : ℚ) / c⟩ := by
  suffices hprod : ∀ g : SplitOddPrime D →₀ ℤ,
      let c : ℕ := g.prod fun q e ↦ q.1 ^ e.natAbs
      ∃ a b : ℤ, 0 < c ∧ Int.gcd a b = 1 ∧
        a ^ 2 + (D : ℤ) * b ^ 2 = (c : ℤ) ^ 2 ∧
        (g.prod fun q e ↦ elemZeta D hD hsf hC q ^ e).1 = ⟨(a : ℚ) / c, (b : ℚ) / c⟩ by
    obtain ⟨a₀, b₀, hc_pos, hgcd₀, heq₀, hval₀⟩ := hprod f
    rcases (mem_pellUnits_iff_eq_one_or_neg_one hD u.1).mp u.2 with hu1 | hum1
    · refine ⟨a₀, b₀, hc_pos, hgcd₀, heq₀, ?_⟩
      rw [hu1, one_mul]
      exact hval₀
    · refine ⟨-a₀, -b₀, hc_pos, by simpa using hgcd₀, by linear_combination heq₀, ?_⟩
      rw [hum1, neg_one_mul, Unitary.coe_neg, hval₀]
      ext <;> simp [neg_div] <;> rfl
  intro g
  induction g using Finsupp.induction with
  | zero =>
    refine ⟨1, 0, Nat.one_pos, by simp, by simp, ?_⟩
    simp only [Finsupp.prod_zero_index, OneMemClass.coe_one, Nat.cast_one, Int.cast_one, div_one,
      Int.cast_zero]
    ext <;> rfl
  | single_add q e g' hq_not_mem he_ne ih =>
    obtain ⟨a₂, b₂, hc₂_pos, hgcd₂, heq₂, hval₂⟩ := ih
    obtain ⟨a₁, b₁, hgcd₁, heq₁, hval₁⟩ := elemZeta_zpow_repr D hD hsf hC q e
    let c₁ : ℕ := q.1 ^ e.natAbs
    let c₂ : ℕ := g'.prod fun r k ↦ r.1 ^ k.natAbs
    have hc₁_pos : 0 < c₁ := pow_pos q.2.1.pos _
    have hcop_c : Nat.Coprime c₁ c₂ := by
      refine Nat.Coprime.pow_left _ ?_
      dsimp [c₂, Finsupp.prod]
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      refine Nat.Coprime.pow_right _ ?_
      have hne_qr : q.1 ≠ r.1 := fun h ↦ hq_not_mem (Subtype.ext h ▸ hr)
      exact (Nat.coprime_primes q.2.1 r.2.1).mpr hne_qr
    have hdisj : Disjoint (Finsupp.single q e).support g'.support :=
      Finset.disjoint_left.mpr fun r hr1 hr2 ↦
        hq_not_mem (Finset.mem_singleton.mp (Finsupp.support_single_subset hr1) ▸ hr2)
    have hprod_denom : (Finsupp.single q e + g').prod (fun r k ↦ r.1 ^ k.natAbs) = c₁ * c₂ := by
      rw [Finsupp.prod_add_index_of_disjoint hdisj, Finsupp.prod_single_index (by simp)]
    have hprod_zeta :
        (Finsupp.single q e + g').prod (fun r k ↦ elemZeta D hD hsf hC r ^ k) =
          elemZeta D hD hsf hC q ^ e * g'.prod (fun r k ↦ elemZeta D hD hsf hC r ^ k) := by
      rw [Finsupp.prod_add_index_of_disjoint hdisj, Finsupp.prod_single_index (zpow_zero _)]
    have hc₁_ne : ((q.1 ^ e.natAbs : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₁_pos.ne'
    have hc₂_ne : ((g'.prod fun r k ↦ r.1 ^ k.natAbs : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hc₂_pos.ne'
    dsimp only
    rw [hprod_denom, hprod_zeta]
    refine ⟨a₁ * a₂ - (D : ℤ) * b₁ * b₂, a₁ * b₂ + a₂ * b₁, Nat.mul_pos hc₁_pos hc₂_pos,
      coprime_ellipse_mul hsf hcop_c hgcd₁ hgcd₂ heq₁ heq₂, ?_, ?_⟩
    · have hbrahma := sq_add_mul_sq_mul_sq_add_mul_sq_sub (D : ℤ) a₁ b₁ a₂ b₂
      calc
        (a₁ * a₂ - (D : ℤ) * b₁ * b₂) ^ 2 + (D : ℤ) * (a₁ * b₂ + a₂ * b₁) ^ 2
            = (a₁ ^ 2 + (D : ℤ) * b₁ ^ 2) * (a₂ ^ 2 + (D : ℤ) * b₂ ^ 2) := hbrahma.symm
        _ = (c₁ : ℤ) ^ 2 * (c₂ : ℤ) ^ 2 := by rw [heq₁, heq₂]
        _ = ((c₁ * c₂ : ℕ) : ℤ) ^ 2 := by push_cast; ring
    · rw [Submonoid.coe_mul, hval₁, hval₂]
      ext
      · simp only [QuadraticAlgebra.re_mul, Int.cast_neg, Int.cast_natCast,
          Nat.cast_mul, Int.cast_sub, Int.cast_mul]
        dsimp [c₁, c₂]
        field_simp
        ring
      · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero, Nat.cast_mul, Int.cast_add,
          Int.cast_mul]
        dsimp [c₁, c₂]
        field_simp

/-- **Theorem 3.8 (`thm:retrievesols`)**: if `z = ofNormalizedSolution hsol` for a normalized
triple `(a, b, c)` and `z = u * ∏_{q ∈ f.support} ζ_q ^ (f q)`, then
`c = ∏_{q ∈ f.support} q ^ |f q|`. -/
theorem retrieve_denom_of_eq_finsupp_prod (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    {a b c : ℕ} (hsol : IsNormalizedSolution D a b c)
    (u : pellUnits D) (f : SplitOddPrime D →₀ ℤ)
    (hz : ofNormalizedSolution hsol = u.1 * f.prod fun q e ↦ elemZeta D hD hsf hC q ^ e) :
    c = f.prod fun q e ↦ q.1 ^ e.natAbs := by
  obtain ⟨a', b', hc'_pos, hgcd', _, hval'⟩ :=
    finsupp_prod_elemZeta_reduced_repr D hD hsf hC u f
  have hval_eq : (⟨(a : ℚ) / c, (b : ℚ) / c⟩ : QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0) =
      ⟨(a' : ℚ) / (f.prod fun q e ↦ q.1 ^ e.natAbs),
        (b' : ℚ) / (f.prod fun q e ↦ q.1 ^ e.natAbs)⟩ := by
    have h1 := congrArg Subtype.val hz
    rw [hval'] at h1
    exact h1
  have hre : ((a : ℤ) : ℚ) / c = (a' : ℚ) / (f.prod fun q e ↦ q.1 ^ e.natAbs) := by
    simpa using congrArg QuadraticAlgebra.re hval_eq
  have him : ((b : ℤ) : ℚ) / c = (b' : ℚ) / (f.prod fun q e ↦ q.1 ^ e.natAbs) := by
    simpa using congrArg QuadraticAlgebra.im hval_eq
  have hgcd_ab : Int.gcd (a : ℤ) (b : ℤ) = 1 := by exact_mod_cast hsol.coprime_ab
  exact (unique_reduced_rat_repr hsol.2.2.1 hc'_pos hgcd_ab hgcd' hre him).2.2

/-! ### Theorem 3.6 (`thm:factorgdq`) and Direct Product $G_D(\mathbb{Q}) \simeq^* U \times F$ -/

/-- **Theorem 3.6 (`thm:factorgdq`)**: every `z ∈ PellCircle D` factors as
`u * ∏_{q ∈ f.support} ζ_q ^ (f q)` for `u ∈ pellUnits D = {±1}` and `f : SplitOddPrime D →₀ ℤ`
whose multiplicities `(f q).natAbs` equal the prime-power exponents `c.factorization q.1` of the
reduced denominator `c` of `z`. -/
theorem exists_factorization_pellCircle (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (z : PellCircle D) :
    ∃ (u : pellUnits D) (f : SplitOddPrime D →₀ ℤ),
      z = u.1 * f.prod (fun q e ↦ elemZeta D hD hsf hC q ^ e) ∧
      ∃ (a b : ℤ) (c : ℕ), 0 < c ∧ Int.gcd a b = 1 ∧
        z.1 = ⟨(a : ℚ) / c, (b : ℚ) / c⟩ ∧
        ∀ q : SplitOddPrime D, (f q).natAbs = c.factorization q.1 := by
  obtain ⟨a₀, b₀, c₀, hc₀_pos, hgcd₀, hval₀, heq₀⟩ := exists_reduced_rat_repr D z
  suffices h_ind : ∀ (c : ℕ) (a b : ℤ) (hc_pos : 0 < c) (hgcd : Int.gcd a b = 1)
      (heq : a ^ 2 + (D : ℤ) * b ^ 2 = (c : ℤ) ^ 2),
      ∃ (u : pellUnits D) (f : SplitOddPrime D →₀ ℤ),
        (⟨⟨(a : ℚ) / c, (b : ℚ) / c⟩, by
          rw [mem_pellCircle_iff]
          have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
          have heqQ : (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 = (c : ℚ) ^ 2 := by exact_mod_cast heq
          dsimp only
          field_simp
          linarith⟩ : PellCircle D) =
          u.1 * f.prod (fun q e ↦ elemZeta D hD hsf hC q ^ e) ∧
        ∀ q : SplitOddPrime D, (f q).natAbs = c.factorization q.1 by
    obtain ⟨u, f, hfac, hexp⟩ := h_ind c₀ a₀ b₀ hc₀_pos hgcd₀ heq₀
    refine ⟨u, f, ?_, a₀, b₀, c₀, hc₀_pos, hgcd₀, hval₀, hexp⟩
    have hz_eq : z = ⟨⟨(a₀ : ℚ) / c₀, (b₀ : ℚ) / c₀⟩, by
        rw [mem_pellCircle_iff]
        have hc_ne : (c₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₀_pos.ne'
        have heqQ : (a₀ : ℚ) ^ 2 + (D : ℚ) * (b₀ : ℚ) ^ 2 = (c₀ : ℚ) ^ 2 := by exact_mod_cast heq₀
        dsimp only
        field_simp
        linarith⟩ := Subtype.ext hval₀
    rw [hz_eq]
    exact hfac
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro a b hc_pos hgcd heq
    rcases eq_or_ne c 1 with rfl | hc1
    · have hb0 : b = 0 := by
        by_contra hb
        have hb2 : 1 ≤ b ^ 2 := by
          have : 0 < b * b := mul_self_pos.mpr hb
          nlinarith
        have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
        have hD2 : (2 : ℤ) ≤ D := by exact_mod_cast hD
        nlinarith [show a ^ 2 + (D : ℤ) * b ^ 2 = 1 by simpa using heq]
      have ha1 : a = 1 ∨ a = -1 := by
        rw [hb0] at heq
        have : a * a = 1 := by linear_combination heq
        exact Int.eq_one_or_neg_one_of_mul_eq_one this
      rcases ha1 with rfl | rfl
      · refine ⟨⟨1, (pellUnits D).one_mem⟩, 0, ?_, fun q ↦ by simp⟩
        simp only [one_mul, Finsupp.prod_zero_index, Nat.cast_one, Int.cast_one, div_one, hb0,
          Int.cast_zero]
        ext <;> rfl
      · refine ⟨⟨-1, (mem_pellUnits_iff_eq_one_or_neg_one hD _).mpr (Or.inr rfl)⟩, 0, ?_,
          fun q ↦ by simp⟩
        simp only [neg_mul, one_mul, Finsupp.prod_zero_index, Nat.cast_one, Int.cast_neg,
          Int.cast_one, div_one, hb0, Int.cast_zero]
        ext <;> rfl
    · have hc_gt : 1 < c := by omega
      have ha_ne : a ≠ 0 := by
        intro ha0
        rw [ha0, zero_pow two_ne_zero, zero_add] at heq
        rw [ha0, Int.gcd_zero_left] at hgcd
        have hb2 : b ^ 2 = 1 := by
          have : (b.natAbs : ℤ) = 1 := by exact_mod_cast hgcd
          nlinarith [sq_abs b, Int.natCast_natAbs b]
        have hDc : (D : ℤ) = (c : ℤ) ^ 2 := by linear_combination heq - (D : ℤ) * hb2
        have hDc_nat : D = c ^ 2 := by exact_mod_cast hDc
        have hu : IsUnit c := hsf c (by rw [hDc_nat, sq])
        have : c = 1 := Nat.isUnit_iff.mp hu
        omega
      have hb_ne : b ≠ 0 := by
        intro hb0
        rw [hb0, zero_pow two_ne_zero, mul_zero, add_zero] at heq
        rw [hb0, Int.gcd_zero_right] at hgcd
        have ha2 : a ^ 2 = 1 := by
          have : (a.natAbs : ℤ) = 1 := by exact_mod_cast hgcd
          nlinarith [sq_abs a, Int.natCast_natAbs a]
        have hc1' : (c : ℤ) ^ 2 = 1 := by linarith
        have : c ≤ 1 := by nlinarith
        omega
      have hsol : IsNormalizedSolution D a.natAbs b.natAbs c :=
        isNormalizedSolution_natAbs hc_pos ha_ne hb_ne heq hgcd
      have hc_odd : Odd c := odd_c_of_isNormalizedSolution hmod hsol
      let p : ℕ := c.minFac
      have hp : p.Prime := Nat.minFac_prime hc1
      have hp_dvd : p ∣ c := Nat.minFac_dvd c
      have hp_odd : Odd p := hc_odd.of_dvd_nat hp_dvd
      have hsplit_p : IsSplitOddPrime D p := ⟨hp, hp_odd,
        legendreSym_eq_one_of_isNormalizedSolution hsf hsol hp hp_dvd⟩
      let q : SplitOddPrime D := ⟨p, hsplit_p⟩
      let α : ℕ := c.factorization p
      have hα_pos : 1 ≤ α := (hp.dvd_iff_one_le_factorization hc_pos.ne').mp hp_dvd
      let c' : ℕ := c / p ^ c.factorization p
      have hc_split : p ^ α * c' = c := Nat.ordProj_mul_ordCompl_eq_self c p
      have hc'_pos : 0 < c' := Nat.ordCompl_pos p hc_pos.ne'
      have hc'_lt : c' < c := by
        have hpα_gt : 1 < p ^ α := one_lt_pow₀ hp.one_lt (by omega)
        calc
          c' = 1 * c' := (one_mul c').symm
          _ < p ^ α * c' := Nat.mul_lt_mul_of_pos_right hpα_gt hc'_pos
          _ = c := hc_split
      have hp_not_c' : ¬ p ∣ c' := Nat.not_dvd_ordCompl hp hc_pos.ne'
      let x₀ : ℤ := (elemTriple D hD hsf hC q).1
      let y₀ : ℤ := (elemTriple D hD hsf hC q).2
      have hq_spec := elemTriple_spec D hD hsf hC q
      have hxy_eq : x₀ ^ 2 + (D : ℤ) * y₀ ^ 2 = (p : ℤ) ^ 2 := by
        have hsq :
            (elemTriple D hD hsf hC q).1 ^ 2 + D * (elemTriple D hD hsf hC q).2 ^ 2 = p ^ 2 :=
          hq_spec.2.2.2.1
        zify at hsq
        exact hsq
      have hxy_cop : Int.gcd x₀ y₀ = 1 := by exact_mod_cast hq_spec.coprime_ab
      have hp_not_D : ¬ p ∣ D := by
        have hcop := hq_spec.coprime_c_D hsf
        intro hpd
        have : p ∣ Nat.gcd p D := Nat.dvd_gcd dvd_rfl hpd
        rw [hcop] at this
        exact hp.not_dvd_one this
      obtain ⟨hw_norm, hw_cop⟩ := zsqrtd_pow_coprime_of_prime hp hp_odd hp_not_D hxy_eq hxy_cop α
      let w : ℤ√(-D) := (⟨x₀, y₀⟩ : ℤ√(-D)) ^ α
      have hp2α_dvd : (p : ℤ) ^ (2 * α) ∣ a ^ 2 + (D : ℤ) * b ^ 2 := by
        rw [heq, ← hc_split]
        refine ⟨(c' : ℤ) ^ 2, ?_⟩
        push_cast
        rw [mul_pow, ← pow_mul, mul_comm α 2]
      have hxor := zsqrtd_xor_dvd_of_prime_pow hp hp_odd hp_not_D hα_pos hw_norm hw_cop
        hp2α_dvd hgcd
      have hstep : ∀ (s : ℤ) (hs : s ^ 2 = 1),
          ((⟨w.re, s * w.im⟩ : ℤ√(-D)) ∣ ⟨a, b⟩) →
          ∃ (u : pellUnits D) (f : SplitOddPrime D →₀ ℤ),
            (⟨⟨(a : ℚ) / c, (b : ℚ) / c⟩, by
              rw [mem_pellCircle_iff]
              have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
              have heqQ : (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 = (c : ℚ) ^ 2 := by
                exact_mod_cast heq
              dsimp only
              field_simp
              linarith⟩ : PellCircle D) =
              u.1 * f.prod (fun r e ↦ elemZeta D hD hsf hC r ^ e) ∧
            ∀ r : SplitOddPrime D, (f r).natAbs = c.factorization r.1 := by
        intro s hs hdvd
        obtain ⟨⟨a', b'⟩, hmul⟩ := hdvd
        have hcop' : Int.gcd a' b' = 1 := by
          have hdvd' : (⟨a', b'⟩ : ℤ√(-D)) ∣ ⟨a, b⟩ := ⟨⟨w.re, s * w.im⟩, by rw [mul_comm, hmul]⟩
          exact Int.isCoprime_iff_gcd_eq_one.mp
            (Zsqrtd.isCoprime_of_dvd_isCoprime (Int.isCoprime_iff_gcd_eq_one.mpr hgcd) hdvd')
        have heq' : a' ^ 2 + (D : ℤ) * b' ^ 2 = (c' : ℤ) ^ 2 := by
          have hp2α_ne : (p : ℤ) ^ (2 * α) ≠ 0 :=
            pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
          have hnorm_mul := congrArg Zsqrtd.norm hmul
          rw [Zsqrtd.norm_mul] at hnorm_mul
          simp only [Zsqrtd.norm_def] at hnorm_mul
          apply mul_right_cancel₀ hp2α_ne
          calc
            (a' ^ 2 + (D : ℤ) * b' ^ 2) * (p : ℤ) ^ (2 * α)
                = ((w.re * w.re - -(D : ℤ) * (s * w.im) * (s * w.im)) *
                    (a' * a' - -(D : ℤ) * b' * b')) := by
                  have : w.re * w.re - -(D : ℤ) * (s * w.im) * (s * w.im) =
                      w.re ^ 2 + (D : ℤ) * s ^ 2 * w.im ^ 2 := by ring
                  rw [this, hs, mul_one, hw_norm]
                  ring
            _ = a * a - -(D : ℤ) * b * b := hnorm_mul.symm
            _ = (c : ℤ) ^ 2 := by linear_combination heq
            _ = (c' : ℤ) ^ 2 * (p : ℤ) ^ (2 * α) := by
              rw [← hc_split]
              push_cast
              rw [mul_pow, ← pow_mul, mul_comm α 2, mul_comm]
        obtain ⟨u, f', hfac', hexp'⟩ := ih c' hc'_lt a' b' hc'_pos hcop' heq'
        have hq_not_f' : q ∉ f'.support := by
          rw [Finsupp.mem_support_iff, ne_eq, ← Int.natAbs_eq_zero, hexp' q,
            Nat.factorization_eq_zero_of_not_dvd hp_not_c']
          simp
        let e_q : ℤ := s * (α : ℤ)
        let f : SplitOddPrime D →₀ ℤ := Finsupp.single q e_q + f'
        refine ⟨u, f, ?_, ?_⟩
        · have hdisj_f : Disjoint (Finsupp.single q e_q).support f'.support :=
            Finset.disjoint_left.mpr fun r hr1 hr2 ↦
              hq_not_f' (Finset.mem_singleton.mp (Finsupp.support_single_subset hr1) ▸ hr2)
          have hprod_f :
              f.prod (fun r e ↦ elemZeta D hD hsf hC r ^ e) =
                elemZeta D hD hsf hC q ^ e_q * f'.prod (fun r e ↦ elemZeta D hD hsf hC r ^ e) := by
            rw [Finsupp.prod_add_index_of_disjoint hdisj_f, Finsupp.prod_single_index (zpow_zero _)]
          have hz_q :
              (elemZeta D hD hsf hC q ^ e_q).1 =
                ⟨(w.re : ℚ) / (p ^ α : ℕ), ((s * w.im : ℤ) : ℚ) / (p ^ α : ℕ)⟩ := by
            have hpow_z : ∀ (m : ℕ),
                (elemZeta D hD hsf hC q ^ (m : ℤ)).1 =
                  ⟨(((⟨x₀, y₀⟩ : ℤ√(-D)) ^ m).re : ℚ) / (p ^ m : ℕ),
                    (((⟨x₀, y₀⟩ : ℤ√(-D)) ^ m).im : ℚ) / (p ^ m : ℕ)⟩ := by
              intro m
              induction m with
              | zero =>
                simp only [Nat.cast_zero, zpow_zero, OneMemClass.coe_one, pow_zero, Nat.cast_one,
                  div_one]
                ext <;> rfl
              | succ m ihm =>
                rw [Nat.cast_succ, zpow_add_one, Submonoid.coe_mul, ihm, elemZeta_val]
                have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
                have hpm_ne : ((p ^ m : ℕ) : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (pow_ne_zero m hp.ne_zero)
                let wm : ℤ√(-D) := (⟨x₀, y₀⟩ : ℤ√(-D)) ^ m
                have hsucc_m : (⟨x₀, y₀⟩ : ℤ√(-D)) ^ (m + 1) = wm * ⟨x₀, y₀⟩ := pow_succ _ m
                rw [hsucc_m]
                dsimp only [q, wm, x₀, y₀]
                ext
                · simp only [QuadraticAlgebra.re_mul, Int.cast_neg, Int.cast_natCast,
                    Zsqrtd.re_mul, Nat.pow_succ, Nat.cast_mul, Int.cast_add, Int.cast_mul]
                  field_simp
                · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero, Zsqrtd.im_mul,
                    Nat.pow_succ, Nat.cast_mul, Int.cast_add, Int.cast_mul]
                  field_simp
                  push_cast
                  ring
            rcases Int.eq_one_or_neg_one_of_mul_eq_one (by linear_combination hs : s * s = 1) with
              rfl | rfl
            · simpa [e_q, w] using hpow_z α
            · have he_neg : e_q = -(α : ℤ) := by dsimp [e_q]; ring
              rw [he_neg, zpow_neg]
              change star (elemZeta D hD hsf hC q ^ (α : ℤ)).1 = _
              ext
              · rw [QuadraticAlgebra.re_star]
                have hre := congrArg QuadraticAlgebra.re (hpow_z α)
                rw [hre]
                dsimp [w]
                ring
              · rw [QuadraticAlgebra.im_star]
                have him := congrArg QuadraticAlgebra.im (hpow_z α)
                rw [him]
                dsimp [w]
                push_cast
                ring
          have hLHS :
              (⟨⟨(a : ℚ) / c, (b : ℚ) / c⟩, by
                rw [mem_pellCircle_iff]
                have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
                have heqQ : (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 = (c : ℚ) ^ 2 := by
                  exact_mod_cast heq
                dsimp only
                field_simp
                linarith⟩ : PellCircle D) =
                elemZeta D hD hsf hC q ^ e_q *
                  (⟨⟨(a' : ℚ) / c', (b' : ℚ) / c'⟩, by
                    rw [mem_pellCircle_iff]
                    have hc'_ne : (c' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc'_pos.ne'
                    have heq'Q : (a' : ℚ) ^ 2 + (D : ℚ) * (b' : ℚ) ^ 2 = (c' : ℚ) ^ 2 := by
                      exact_mod_cast heq'
                    dsimp only
                    field_simp
                    linarith⟩ : PellCircle D) := by
            apply Subtype.ext
            rw [Submonoid.coe_mul, hz_q]
            have ha_eq : a = w.re * a' - (D : ℤ) * (s * w.im) * b' := by
              have hre := congrArg Zsqrtd.re hmul
              simp only [Zsqrtd.re_mul] at hre
              linear_combination hre
            have hb_eq : b = w.re * b' + (s * w.im) * a' := by
              have him := congrArg Zsqrtd.im hmul
              simp only [Zsqrtd.im_mul] at him
              exact him
            have hpα_ne : ((p ^ α : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero α hp.ne_zero)
            have hc'_ne : (c' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc'_pos.ne'
            ext
            · simp only [QuadraticAlgebra.re_mul, Int.cast_neg, Int.cast_natCast,
                ← hc_split, Nat.cast_mul, ha_eq, Int.cast_sub, Int.cast_mul]
              field_simp
              ring
            · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero, ← hc_split, Nat.cast_mul,
                hb_eq, Int.cast_add, Int.cast_mul]
              field_simp
          rw [hLHS, hfac', hprod_f]
          ac_rfl
        · intro r
          dsimp [f]
          rw [Finsupp.single_apply]
          by_cases hrq : q = r
          · subst hrq
            have hfr' : f' q = 0 := Finsupp.notMem_support_iff.mp hq_not_f'
            simp only [↓reduceIte, hfr', add_zero]
            have hs_abs : s.natAbs = 1 := by
              rcases Int.eq_one_or_neg_one_of_mul_eq_one (by linear_combination hs : s * s = 1) with
                rfl | rfl <;> rfl
            have he_abs : e_q.natAbs = α := by
              dsimp [e_q]
              rw [Int.natAbs_mul, hs_abs, one_mul, Int.natAbs_natCast]
            rw [he_abs, ← hc_split, Nat.factorization_mul (pow_ne_zero α hp.ne_zero) hc'_pos.ne',
              Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp_not_c', add_zero]
            simp [hp.factorization, q]
          · have hne_pr : p ≠ r.1 := fun h ↦ hrq (Subtype.ext h)
            simp only [hrq, ↓reduceIte, zero_add]
            rw [hexp' r, ← hc_split,
              Nat.factorization_mul (pow_ne_zero α hp.ne_zero) hc'_pos.ne', Finsupp.add_apply,
              Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply]
            simp [hp.factorization, hne_pr]
      rcases hxor with ⟨hdvd, _⟩ | ⟨hdvd, _⟩
      · exact hstep 1 (by ring) (by simpa using hdvd)
      · exact hstep (-1) (by ring) (by simpa using hdvd)

/-- **Direct product decomposition $G_D(\mathbb{Q}) \simeq^* U \times \bigoplus_{q \in S}
\mathbb{Z}$** (Theorem 1.2 & Section 3): for squarefree `1 < D` with `-D ≡ 2, 3 (mod 4)` and
elementary-$2$ class group `C(-4D)`, `PellCircle D` is multiplicatively isomorphic to the direct
product of the unit group `pellUnits D` (`{±1}`) and the free abelian group on `SplitOddPrime D`. -/
noncomputable def pellCircleMulEquiv (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D))) :
    pellUnits D × Multiplicative (SplitOddPrime D →₀ ℤ) ≃* PellCircle D :=
  MulEquiv.ofBijective
    ({ toFun := fun p ↦ p.1.1 * (Multiplicative.toAdd p.2).prod fun q e ↦ elemZeta D hD hsf hC q ^ e
       map_one' := by
         simp only [Prod.fst_one, Subgroup.coe_one, Prod.snd_one, toAdd_one,
           Finsupp.prod_zero_index, mul_one]
       map_mul' := fun p₁ p₂ ↦ by
         simp only [Prod.fst_mul, Subgroup.coe_mul, Prod.snd_mul, toAdd_mul]
         rw [Finsupp.prod_add_index (fun _ _ ↦ zpow_zero _) (fun _ _ _ _ ↦ zpow_add _ _ _)]
         ac_rfl } : pellUnits D × Multiplicative (SplitOddPrime D →₀ ℤ) →* PellCircle D)
    ⟨by
      rintro ⟨u₁, m₁⟩ ⟨u₂, m₂⟩ heq
      let f₁ : SplitOddPrime D →₀ ℤ := Multiplicative.toAdd m₁
      let f₂ : SplitOddPrime D →₀ ℤ := Multiplicative.toAdd m₂
      have heq' :
          u₁.1 * f₁.prod (fun q e ↦ elemZeta D hD hsf hC q ^ e) =
            u₂.1 * f₂.prod (fun q e ↦ elemZeta D hD hsf hC q ^ e) := heq
      have hone_eq :
          (1 : PellCircle D) =
            (u₁⁻¹ * u₂).1 * (f₂ - f₁).prod fun q e ↦ elemZeta D hD hsf hC q ^ e := by
        have hmul :
            (u₁.1 * f₁.prod fun q e ↦ elemZeta D hD hsf hC q ^ e)⁻¹ *
              (u₂.1 * f₂.prod fun q e ↦ elemZeta D hD hsf hC q ^ e) = 1 := by
          rw [heq', inv_mul_cancel]
        have hf_sub :
            (f₂ - f₁).prod (fun q e ↦ elemZeta D hD hsf hC q ^ e) =
              (f₂.prod fun q e ↦ elemZeta D hD hsf hC q ^ e) *
                (f₁.prod fun q e ↦ elemZeta D hD hsf hC q ^ e)⁻¹ := by
          rw [sub_eq_add_neg,
            Finsupp.prod_add_index (fun _ _ ↦ zpow_zero _) (fun _ _ _ _ ↦ zpow_add _ _ _)]
          congr 1
          rw [Finsupp.prod_neg_index (fun _ ↦ zpow_zero _), Finsupp.prod, Finsupp.prod,
            ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun q _ ↦ zpow_neg _ _
        calc
          (1 : PellCircle D)
              = (u₁.1 * f₁.prod fun q e ↦ elemZeta D hD hsf hC q ^ e)⁻¹ *
                  (u₂.1 * f₂.prod fun q e ↦ elemZeta D hD hsf hC q ^ e) := hmul.symm
          _ = (u₁⁻¹ * u₂).1 * (f₂ - f₁).prod (fun q e ↦ elemZeta D hD hsf hC q ^ e) := by
              rw [hf_sub, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev,
                mul_comm (f₁.prod fun q e ↦ elemZeta D hD hsf hC q ^ e)⁻¹ (u₁.1)⁻¹,
                mul_assoc (u₁.1)⁻¹ (f₁.prod fun q e ↦ elemZeta D hD hsf hC q ^ e)⁻¹,
                mul_comm (f₁.prod fun q e ↦ elemZeta D hD hsf hC q ^ e)⁻¹
                  (u₂.1 * f₂.prod fun q e ↦ elemZeta D hD hsf hC q ^ e),
                ← mul_assoc (u₁.1)⁻¹,
                ← mul_assoc (u₁.1)⁻¹ u₂.1 (f₂.prod fun q e ↦ elemZeta D hD hsf hC q ^ e),
                mul_assoc ((u₁.1)⁻¹ * u₂.1)]
      obtain ⟨a, b, hc_pos, hgcd, _, hval⟩ :=
        finsupp_prod_elemZeta_reduced_repr D hD hsf hC (u₁⁻¹ * u₂) (f₂ - f₁)
      have hval1 : (1 : PellCircle D).1 =
          ⟨(1 : ℚ) / (1 : ℕ), (0 : ℚ) / (1 : ℕ)⟩ := by
        rw [Submonoid.coe_one]
        change (⟨1, 0⟩ : QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0) = _
        ext <;> norm_num
      have hone_val := congrArg Subtype.val hone_eq
      rw [hval1, hval] at hone_val
      have hre :
          ((1 : ℤ) : ℚ) / (1 : ℕ) = (a : ℚ) / ((f₂ - f₁).prod fun q e ↦ q.1 ^ e.natAbs) := by
        simpa using congrArg QuadraticAlgebra.re hone_val
      have him :
          ((0 : ℤ) : ℚ) / (1 : ℕ) = (b : ℚ) / ((f₂ - f₁).prod fun q e ↦ q.1 ^ e.natAbs) := by
        simpa using congrArg QuadraticAlgebra.im hone_val
      have hc_one : 1 = (f₂ - f₁).prod fun q e ↦ q.1 ^ e.natAbs :=
        (unique_reduced_rat_repr Nat.one_pos hc_pos (by simp) hgcd hre him).2.2
      have hf_eq : f₂ = f₁ := by
        rw [← sub_eq_zero]
        ext q
        by_contra hne
        have hmem : q ∈ (f₂ - f₁).support := Finsupp.mem_support_iff.mpr hne
        have hdvd : q.1 ^ ((f₂ - f₁) q).natAbs ∣ (f₂ - f₁).prod fun r e ↦ r.1 ^ e.natAbs :=
          Finset.dvd_prod_of_mem _ hmem
        rw [← hc_one] at hdvd
        have hle : q.1 ^ ((f₂ - f₁) q).natAbs ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
        have hgt : 1 < q.1 ^ ((f₂ - f₁) q).natAbs :=
          one_lt_pow₀ q.2.1.one_lt (Int.natAbs_ne_zero.mpr hne)
        omega
      have hm_eq : m₁ = m₂ := by
        change Multiplicative.ofAdd f₁ = Multiplicative.ofAdd f₂
        rw [hf_eq]
      subst hm_eq
      have hu_eq : u₁ = u₂ := by
        apply Subtype.ext
        exact mul_right_cancel heq'
      rw [hu_eq],
    by
      intro z
      obtain ⟨u, f, hfac, -⟩ := exists_factorization_pellCircle D hD hsf hmod hC z
      exact ⟨(u, Multiplicative.ofAdd f), hfac.symm⟩⟩

/-- Evaluation formula for `pellCircleMulEquiv`. -/
theorem pellCircleMulEquiv_apply (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (u : pellUnits D) (m : Multiplicative (SplitOddPrime D →₀ ℤ)) :
    pellCircleMulEquiv D hD hsf hmod hC (u, m) =
      u.1 * (Multiplicative.toAdd m).prod fun q e ↦ elemZeta D hD hsf hC q ^ e :=
  rfl

end Papers.arxiv_2112_03663
