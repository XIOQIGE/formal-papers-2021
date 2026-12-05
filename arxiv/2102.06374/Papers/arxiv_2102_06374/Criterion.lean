module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "On the equality of
   Dedekind sums", arXiv:2102.06374v2, https://arxiv.org/abs/2102.06374. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06374.Defs

/-!
# Equality Criterion for Dedekind Sums

This module formalizes Section 2 of Kurt Girstmair's *On the equality of Dedekind sums*
(`arXiv:2102.06374`), under standard Lean axioms:

- `normalizedDedekindSum_dvd_of_eq`: equality $S(c, b) = S(d, b)$ implies the necessary
  divisibility condition $b \mid (c - d)(c d - 1)$.
- `proposition1`: identity relating $S(1 + d^* t, b t)$ to $S(d, b) - S(c, b)$ for $t > 0$ with
  $t \equiv c - d \pmod b$, deduced from Dieter's three-term relation.
- `lemma1`: under $b \mid (c - d)(c d - 1)$, the congruence $c - d \equiv d^* - c^* \pmod b$
  relating arguments and their modular inverses.
- `theorem1`: Girstmair's criterion reducing $S(c, b) = S(d, b)$ to evaluating
  $S(1 + c t, b t) = (2 + t^2) / (b t) - 3$.

## Source correspondence

- `main.tex` (Sections 1 and 2):
  - Necessary integrality condition (Eq. (2), `\label{1.2}`) applied to equality:
    `normalizedDedekindSum_dvd_of_eq`.
  - Proposition 1 (`p1`, Eq. (4), `\label{2.0}`): `proposition1`.
  - Lemma 1 (`l1`, unnumbered displaymath `\label{2.10}`): `lemma1`.
  - Theorem 1 (`t1`, unnumbered displaymath `\label{1.4}`): `theorem1`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06374

/-- Equality of normalized Dedekind sums $S(c, b) = S(d, b)$ implies the necessary divisibility
condition $b \mid (c - d)(c d - 1)$ for $b > 0$ and $\gcd(c, b) = \gcd(d, b) = 1$. -/
theorem normalizedDedekindSum_dvd_of_eq {b : ℕ} (hb : 0 < b) {c d : ℤ}
    (hc : IsCoprime c (b : ℤ)) (hd : IsCoprime d (b : ℤ))
    (heq : normalizedDedekindSum c b = normalizedDedekindSum d b) :
    (b : ℤ) ∣ (c - d) * (c * d - 1) :=
  (normalizedDedekindSum_sub_mem_int_iff hb hc hd).mp ⟨0, by simp [heq]⟩

/-- Three-term relation identity for normalized Dedekind sums: for $b > 0$, $\gcd(c, b) = 1$,
$d d^* \equiv 1 \pmod b$, and $t > 0$ with $t \equiv c - d \pmod b$,
$S(1 + d^* t, b t) - ((t^2 + 2)/(b t) - 3) = S(d, b) - S(c, b)$.
This holds for all such $c, d \in \mathbb{Z}$ once $t > 0$ and $t \equiv c - d \pmod b$
(without requiring $c \not\equiv d \pmod b$). -/
theorem proposition1 {b : ℕ} (hb : 0 < b) {c d dStar : ℤ}
    (hc : IsCoprime c (b : ℤ)) (hdStar : d * dStar ≡ 1 [ZMOD (b : ℤ)])
    {t : ℕ} (ht : 0 < t) (ht_mod : (t : ℤ) ≡ c - d [ZMOD (b : ℤ)]) :
    normalizedDedekindSum (1 + dStar * (t : ℤ)) (b * t) -
        (((t : ℝ) ^ 2 + 2) / ((b : ℝ) * (t : ℝ)) - 3) =
      normalizedDedekindSum d b - normalizedDedekindSum c b := by
  set c' : ℤ := d + (t : ℤ)
  have hc'_mod : c' ≡ c [ZMOD (b : ℤ)] := by
    have hadd := Int.ModEq.add_left d ht_mod
    have hcd : d + (c - d) = c := by ring
    rwa [hcd] at hadd
  have hc'_cop : IsCoprime c' (b : ℤ) := by
    obtain ⟨u, v, huv⟩ := hc
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hc'_mod
    exact ⟨u, u * q + v, by linear_combination huv - u * hq⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hdStar
  have hjk : -d * (-dStar) + (b : ℤ) * k = 1 := by linear_combination -hk
  have hQ_pos : 0 < b * t := Nat.mul_pos hb ht
  have hQ_eq : ((b * t : ℕ) : ℤ) = c' * (b : ℤ) - (b : ℤ) * d := by
    change ((b * t : ℕ) : ℤ) = (d + (t : ℤ)) * (b : ℤ) - (b : ℤ) * d
    push_cast
    ring
  have hthree := normalizedDedekindSum_three_term hb hb hQ_pos hc'_cop hjk hQ_eq
  have hR : c' * (-dStar) - (b : ℤ) * k = -(1 + dStar * (t : ℤ)) := by
    change (d + (t : ℤ)) * (-dStar) - (b : ℤ) * k = -(1 + dStar * (t : ℤ))
    linear_combination hk
  have hSc' : normalizedDedekindSum c' b = normalizedDedekindSum c b :=
    normalizedDedekindSum_congr hc'_mod
  have hSR : normalizedDedekindSum (c' * (-dStar) - (b : ℤ) * k) (b * t) =
      -normalizedDedekindSum (1 + dStar * (t : ℤ)) (b * t) := by
    rw [hR, normalizedDedekindSum_neg_left]
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hfrac : ((b : ℝ) ^ 2 + (b : ℝ) ^ 2 + ((b * t : ℕ) : ℝ) ^ 2) /
        ((b : ℝ) * (b : ℝ) * ((b * t : ℕ) : ℝ)) =
      ((t : ℝ) ^ 2 + 2) / ((b : ℝ) * (t : ℝ)) := by
    push_cast
    field_simp
    ring
  rw [hSc', hSR, hfrac] at hthree
  linarith

/-- Modular inverse difference congruence: if $c c^* \equiv 1 \pmod b$,
$d d^* \equiv 1 \pmod b$, and $b \mid (c - d)(c d - 1)$, then
$c - d \equiv d^* - c^* \pmod b$. -/
theorem lemma1 {b : ℕ} {c d cStar dStar : ℤ}
    (hcStar : c * cStar ≡ 1 [ZMOD (b : ℤ)]) (hdStar : d * dStar ≡ 1 [ZMOD (b : ℤ)])
    (h12 : (b : ℤ) ∣ (c - d) * (c * d - 1)) :
    c - d ≡ dStar - cStar [ZMOD (b : ℤ)] := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hcStar
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hdStar
  have hc_cop : IsCoprime c (b : ℤ) := ⟨cStar, u, by linear_combination -hu⟩
  have hd_cop : IsCoprime d (b : ℤ) := ⟨dStar, v, by linear_combination -hv⟩
  have hcd_cop : IsCoprime (c * d) (b : ℤ) := hc_cop.mul_left hd_cop
  have h1 : c * (1 - cStar * d) = (c - d) + (b : ℤ) * (d * u) := by linear_combination d * hu
  have h2 : d * (c - dStar) = (c * d - 1) + (b : ℤ) * v := by linear_combination hv
  have hmul_id : (c * d) * ((c - dStar) * (1 - cStar * d)) =
      (c - d) * (c * d - 1) +
        (b : ℤ) * ((c - d) * v + (d * u) * (c * d - 1) + (b : ℤ) * (d * u * v)) := by
    calc (c * d) * ((c - dStar) * (1 - cStar * d))
        = (c * (1 - cStar * d)) * (d * (c - dStar)) := by ring
      _ = ((c - d) + (b : ℤ) * (d * u)) * ((c * d - 1) + (b : ℤ) * v) := by rw [h1, h2]
      _ = _ := by ring
  have hdvd_prod : (b : ℤ) ∣ (c * d) * ((c - dStar) * (1 - cStar * d)) := by
    rw [hmul_id]
    exact dvd_add h12 (dvd_mul_right (b : ℤ) _)
  have hdvd_fac : (b : ℤ) ∣ (c - dStar) * (1 - cStar * d) :=
    hcd_cop.symm.dvd_of_dvd_mul_left hdvd_prod
  have hdiff_id : (dStar - cStar) - (c - d) =
      (b : ℤ) * (d * u - cStar * v) - (c - dStar) * (1 - cStar * d) := by
    linear_combination d * hu - cStar * hv
  exact Int.modEq_iff_dvd.mpr (by rw [hdiff_id]; exact dvd_sub (dvd_mul_right (b : ℤ) _) hdvd_fac)

/-- Girstmair's equality criterion: for $b > 0$, $\gcd(c, b) = \gcd(d, b) = 1$,
$b \mid (c - d)(c d - 1)$, and $t > 0$ with $t \equiv c - d \pmod b$, we have
$S(c, b) = S(d, b) \iff S(1 + c t, b t) = (2 + t^2) / (b t) - 3$. -/
theorem theorem1 {b : ℕ} (hb : 0 < b) {c d : ℤ}
    (hc : IsCoprime c (b : ℤ)) (hd : IsCoprime d (b : ℤ))
    (h12 : (b : ℤ) ∣ (c - d) * (c * d - 1))
    {t : ℕ} (ht : 0 < t) (ht_mod : (t : ℤ) ≡ c - d [ZMOD (b : ℤ)]) :
    normalizedDedekindSum c b = normalizedDedekindSum d b ↔
      normalizedDedekindSum (1 + c * (t : ℤ)) (b * t) =
        (2 + (t : ℝ) ^ 2) / ((b : ℝ) * (t : ℝ)) - 3 := by
  obtain ⟨cStar, u, hcu⟩ := hc
  obtain ⟨dStar, v, hdv⟩ := hd
  have hcStar : c * cStar ≡ 1 [ZMOD (b : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨u, by linear_combination -hcu⟩
  have hcStar_comm : cStar * c ≡ 1 [ZMOD (b : ℤ)] := by rwa [mul_comm]
  have hdStar : d * dStar ≡ 1 [ZMOD (b : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -hdv⟩
  have hdStar_cop : IsCoprime dStar (b : ℤ) := ⟨d, v, by linear_combination hdv⟩
  have hmod_inv : (t : ℤ) ≡ dStar - cStar [ZMOD (b : ℤ)] :=
    ht_mod.trans (lemma1 hcStar hdStar h12)
  have hprop := proposition1 hb hdStar_cop hcStar_comm ht hmod_inv
  have hSc : normalizedDedekindSum cStar b = normalizedDedekindSum c b :=
    (normalizedDedekindSum_eq_of_mul_modEq_one hcStar).symm
  have hSd : normalizedDedekindSum dStar b = normalizedDedekindSum d b :=
    (normalizedDedekindSum_eq_of_mul_modEq_one hdStar).symm
  rw [hSc, hSd] at hprop
  have hadd : (2 + (t : ℝ) ^ 2) / ((b : ℝ) * (t : ℝ)) - 3 =
      ((t : ℝ) ^ 2 + 2) / ((b : ℝ) * (t : ℝ)) - 3 := by ring
  rw [hadd]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2102_06374
