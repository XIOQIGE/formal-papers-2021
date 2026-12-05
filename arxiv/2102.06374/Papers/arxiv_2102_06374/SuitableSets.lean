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

public import Papers.arxiv_2102_06374.Criterion

/-!
# Suitable Sets and Infinite Sequences of Equal Dedekind Sums

This module formalizes the suitable-set propagation theorem, general recursive suitable
sequences, the canonical infinite sequence and Remark 4 cascade of pairwise equal normalized
Dedekind sums, and concrete examples from Kurt Girstmair's
*On the equality of Dedekind sums* (`arXiv:2102.06374`), under standard Lean axioms:

- `theorem2_gcd_gt_one`, `theorem2_dedekindSum_eq`, `theorem2`, `theorem2_witness_77`: propagation
  from `(b, c, d)` and `t > 0` (`t ≡ d - c^* [ZMOD b]`) to `(b t, 1 + c t, 1 + d t)` with
  `S(1 + c t, b t) = S(1 + d t, b t) = (2 + t^2)/(b t) - 3` (witnessed at `(77, 16, 60)`).
- `IsSuitablePair.inv_right`, `IsSuitablePair.inv_left`, `IsSuitablePair.inv_both`: companion
  suitable pairs `{c, d*}`, `{c*, d}`, `{c*, d*}` under modular inversion.
- `suitableRec_isSuitablePair`, `suitableRec_strictMono`, `suitableRec_eq_dedekind_ne_zero`,
  `suitableRec_step_dvd_succ`, `suitableRec_dedekindSum_succ`: general recursive sequence results
  (including Remark 1 divisibility `t_i ∣ t_{i+1}` and Remark 3 value formula).
- `suitableSeqState`, `suitableSeqMod`, `suitableSeqLeft`, `suitableSeqRight`, `suitableSeqStep`,
  `suitableSeq_isSuitablePair`, `suitableSeqMod_strictMono`, `suitableSeq_eq_dedekind_ne_zero`,
  `suitableSeqStep_dvd_succ`, `suitableSeq_dedekindSum_succ`: canonical sequence (`1 ≤ t_i < b_i`).
- `suitableCascadePair`, `suitableCascadeState`, `suitableCascadeMod`, `suitableCascadeLeft`,
  `suitableCascadeRight`, `suitableCascadeStep`, `suitableCascade_isSuitablePair`,
  `suitableCascadeMod_strictMono`, `suitableCascade_eq_dedekind_ne_zero`,
  `suitableCascadeStep_dvd_succ`: Remark 4 cascade indexed by `sel : ℕ → Fin 4`.
- `example_77_seq` and `remark2_suitable_table`: exact verification for `(77, 16, 60)` up to
  `i = 4` and the eight small-modulus positive-sum suitable pairs.

## Source correspondence

- `main.tex` (Sections 1 and 3):
  - Theorem 2 (`\label{t2}`, lines 242–246): `theorem2`, `theorem2_gcd_gt_one`, Eq. (6)
    (`\label{3.2}`) in
    `theorem2_dedekindSum_eq`, `theorem2_witness_77`.
  - Infinite sequence (Section 1, lines 249–256): general `suitableRec_*` and canonical
    `suitableSeq*`.
  - Example `(77, 16, 60)` (lines 259–270): `example_77_seq`.
  - Remark 1 (`t_i ∣ t_{i+1}`, lines 461–463): `suitableRec_step_dvd_succ`,
    `suitableSeqStep_dvd_succ`, `suitableCascadeStep_dvd_succ`.
  - Remark 2 (table for `77 ≤ b ≤ 143`, lines 465–473): `remark2_suitable_table`.
  - Remark 3 (value of `S(c_{i+1}, b_{i+1})`, lines 475–476): `suitableRec_dedekindSum_succ`,
    `suitableSeq_dedekindSum_succ`.
  - Remark 4 (modular-inverse companions and cascade, lines 479–481): `IsSuitablePair.inv_*`,
    `suitableCascadePair`, `suitableCascadeState`, `suitableCascadeMod`, `suitableCascadeLeft`,
    `suitableCascadeRight`, `suitableCascadeStep`, `suitableCascade_isSuitablePair`,
    `suitableCascadeMod_strictMono`, `suitableCascade_eq_dedekind_ne_zero`,
    `suitableCascadeStep_dvd_succ`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06374

/-! ### 1. Propagation of suitable pairs -/

section Theorem2

private lemma isCoprime_of_modEq {x y : ℤ} {b : ℕ} (hxy : x ≡ y [ZMOD (b : ℤ)])
    (hy : IsCoprime y (b : ℤ)) : IsCoprime x (b : ℤ) := by
  obtain ⟨u, v, huv⟩ := hy
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hxy
  exact ⟨u, v + u * q, by linear_combination huv - u * hq⟩

private lemma exists_inv_of_isCoprime {b : ℕ} {x : ℤ} (hx : IsCoprime x (b : ℤ)) :
    ∃ xStar : ℤ, x * xStar ≡ 1 [ZMOD (b : ℤ)] ∧ IsCoprime xStar (b : ℤ) := by
  obtain ⟨xStar, u, hu⟩ := hx
  refine ⟨xStar, Int.modEq_iff_dvd.mpr ⟨u, by linear_combination -hu⟩, ⟨x, u, ?_⟩⟩
  linear_combination hu

private lemma modEq_sub_inv_symm {b : ℕ} {c d cStar dStar : ℤ}
    (hcStar : c * cStar ≡ 1 [ZMOD (b : ℤ)]) (hdStar : d * dStar ≡ 1 [ZMOD (b : ℤ)])
    (h12 : (b : ℤ) ∣ (c - d) * (c * d - 1)) :
    d - cStar ≡ c - dStar [ZMOD (b : ℤ)] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (lemma1 hcStar hdStar h12)
  exact Int.modEq_iff_dvd.mpr ⟨-k, by linear_combination -hk⟩

private lemma mul_modEq_mul_sub_one_of_sub_inv {b : ℕ} {x y xStar : ℤ}
    (hxStar : x * xStar ≡ 1 [ZMOD (b : ℤ)]) {t : ℕ}
    (ht_mod : (t : ℤ) ≡ y - xStar [ZMOD (b : ℤ)]) :
    (t : ℤ) * x ≡ x * y - 1 [ZMOD (b : ℤ)] := by
  calc (t : ℤ) * x ≡ (y - xStar) * x [ZMOD (b : ℤ)] := ht_mod.mul_right x
    _ = x * y - x * xStar := by ring
    _ ≡ x * y - 1 [ZMOD (b : ℤ)] := Int.ModEq.sub_left (x * y) hxStar

/-- For a suitable pair $(c, d)$ modulo $b$, $c c^* \equiv 1 \pmod b$, and $t > 0$ with
$t \equiv d - c^* \pmod b$, we have $\gcd(t, b) > 1$. -/
theorem theorem2_gcd_gt_one {b : ℕ} {c d cStar : ℤ} (hcd : IsSuitablePair b c d)
    (hcStar : c * cStar ≡ 1 [ZMOD (b : ℤ)]) {t : ℕ} (ht : 0 < t)
    (ht_mod : (t : ℤ) ≡ d - cStar [ZMOD (b : ℤ)]) :
    1 < Nat.gcd t b := by
  obtain ⟨dStar, hdStar, _⟩ := exists_inv_of_isCoprime hcd.coprime_right
  have h12 : (b : ℤ) ∣ (c - d) * (c * d - 1) :=
    normalizedDedekindSum_dvd_of_eq hcd.pos hcd.coprime_left hcd.coprime_right hcd.eq_dedekind
  have ht_mod' : (t : ℤ) ≡ c - dStar [ZMOD (b : ℤ)] :=
    ht_mod.trans (modEq_sub_inv_symm hcStar hdStar h12)
  have htc : (t : ℤ) * c ≡ c * d - 1 [ZMOD (b : ℤ)] :=
    mul_modEq_mul_sub_one_of_sub_inv hcStar ht_mod
  have htd : (t : ℤ) * d ≡ c * d - 1 [ZMOD (b : ℤ)] := by
    have h := mul_modEq_mul_sub_one_of_sub_inv hdStar ht_mod'
    rwa [mul_comm d c] at h
  have htcd : (t : ℤ) * c ≡ (t : ℤ) * d [ZMOD (b : ℤ)] := htc.trans htd.symm
  have hg_pos : 0 < Nat.gcd t b := Nat.gcd_pos_of_pos_left b ht
  have hg_ne_one : Nat.gcd t b ≠ 1 := by
    intro hg1
    have hcop : IsCoprime (t : ℤ) (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hg1
    have hdvd : (b : ℤ) ∣ (t : ℤ) * (d - c) := by
      have h := Int.modEq_iff_dvd.mp htcd
      rwa [show (t : ℤ) * d - (t : ℤ) * c = (t : ℤ) * (d - c) by ring] at h
    exact hcd.not_modEq (Int.modEq_iff_dvd.mpr (hcop.symm.dvd_of_dvd_mul_left hdvd))
  omega

/-- Value formula for propagated normalized Dedekind sums: under the hypotheses of suitability
propagation, $S(1 + c t, b t) = S(1 + d t, b t) = (2 + t^2) / (b t) - 3$. -/
theorem theorem2_dedekindSum_eq {b : ℕ} {c d cStar : ℤ} (hcd : IsSuitablePair b c d)
    (hcStar : c * cStar ≡ 1 [ZMOD (b : ℤ)]) {t : ℕ} (ht : 0 < t)
    (ht_mod : (t : ℤ) ≡ d - cStar [ZMOD (b : ℤ)]) :
    normalizedDedekindSum (1 + c * (t : ℤ)) (b * t) =
        (2 + (t : ℝ) ^ 2) / ((b : ℝ) * (t : ℝ)) - 3 ∧
      normalizedDedekindSum (1 + d * (t : ℤ)) (b * t) =
        (2 + (t : ℝ) ^ 2) / ((b : ℝ) * (t : ℝ)) - 3 := by
  obtain ⟨dStar, hdStar, hdStar_cop⟩ := exists_inv_of_isCoprime hcd.coprime_right
  have hcStar_cop : IsCoprime cStar (b : ℤ) := by
    obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hcStar
    exact ⟨c, u, by linear_combination -hu⟩
  have h12 : (b : ℤ) ∣ (c - d) * (c * d - 1) :=
    normalizedDedekindSum_dvd_of_eq hcd.pos hcd.coprime_left hcd.coprime_right hcd.eq_dedekind
  have ht_mod' : (t : ℤ) ≡ c - dStar [ZMOD (b : ℤ)] :=
    ht_mod.trans (modEq_sub_inv_symm hcStar hdStar h12)
  have hSc_eq : normalizedDedekindSum c b = normalizedDedekindSum dStar b :=
    hcd.eq_dedekind.trans (normalizedDedekindSum_eq_of_mul_modEq_one hdStar)
  have hSd_eq : normalizedDedekindSum d b = normalizedDedekindSum cStar b :=
    hcd.eq_dedekind.symm.trans (normalizedDedekindSum_eq_of_mul_modEq_one hcStar)
  have h12_c : (b : ℤ) ∣ (c - dStar) * (c * dStar - 1) :=
    normalizedDedekindSum_dvd_of_eq hcd.pos hcd.coprime_left hdStar_cop hSc_eq
  have h12_d : (b : ℤ) ∣ (d - cStar) * (d * cStar - 1) :=
    normalizedDedekindSum_dvd_of_eq hcd.pos hcd.coprime_right hcStar_cop hSd_eq
  have hc_val := (theorem1 hcd.pos hcd.coprime_left hdStar_cop h12_c ht ht_mod').mp hSc_eq
  have hd_val := (theorem1 hcd.pos hcd.coprime_right hcStar_cop h12_d ht ht_mod).mp hSd_eq
  exact ⟨hc_val, hd_val⟩

private lemma isCoprime_one_add_mul_mul {b t : ℕ} {x y xStar : ℤ}
    (hx : IsCoprime x (b : ℤ)) (hy : IsCoprime y (b : ℤ))
    (hxStar : x * xStar ≡ 1 [ZMOD (b : ℤ)])
    (ht_mod : (t : ℤ) ≡ y - xStar [ZMOD (b : ℤ)]) :
    IsCoprime (1 + x * (t : ℤ)) ((b * t : ℕ) : ℤ) := by
  have hmod : 1 + x * (t : ℤ) ≡ x * y [ZMOD (b : ℤ)] := by
    calc 1 + x * (t : ℤ) ≡ 1 + x * (y - xStar) [ZMOD (b : ℤ)] :=
          Int.ModEq.add_left 1 (Int.ModEq.mul_left x ht_mod)
      _ = (1 - x * xStar) + x * y := by ring
      _ ≡ (1 - 1) + x * y [ZMOD (b : ℤ)] :=
          Int.ModEq.add_right (x * y) (Int.ModEq.sub_left 1 hxStar)
      _ = x * y := by ring
  have hcop_b : IsCoprime (1 + x * (t : ℤ)) (b : ℤ) :=
    isCoprime_of_modEq hmod (hx.mul_left hy)
  have hcop_t : IsCoprime (1 + x * (t : ℤ)) (t : ℤ) := ⟨1, -x, by ring⟩
  push_cast
  exact hcop_b.mul_right hcop_t

/-- Propagation of suitable pairs: if $\{c, d\}$ is suitable for $b$, $c c^* \equiv 1 \pmod b$,
and $t > 0$ satisfies $t \equiv d - c^* \pmod b$, then $b < b t$, $1 < t$, and
$\{1 + c t, 1 + d t\}$ is suitable for $b t$. -/
theorem theorem2 {b : ℕ} {c d cStar : ℤ} (hcd : IsSuitablePair b c d)
    (hcStar : c * cStar ≡ 1 [ZMOD (b : ℤ)]) {t : ℕ} (ht : 0 < t)
    (ht_mod : (t : ℤ) ≡ d - cStar [ZMOD (b : ℤ)]) :
    b < b * t ∧ 1 < t ∧ IsSuitablePair (b * t) (1 + c * (t : ℤ)) (1 + d * (t : ℤ)) := by
  obtain ⟨dStar, hdStar, _⟩ := exists_inv_of_isCoprime hcd.coprime_right
  have h12 : (b : ℤ) ∣ (c - d) * (c * d - 1) :=
    normalizedDedekindSum_dvd_of_eq hcd.pos hcd.coprime_left hcd.coprime_right hcd.eq_dedekind
  have ht_mod' : (t : ℤ) ≡ c - dStar [ZMOD (b : ℤ)] :=
    ht_mod.trans (modEq_sub_inv_symm hcStar hdStar h12)
  have hgcd : 1 < Nat.gcd t b := theorem2_gcd_gt_one hcd hcStar ht ht_mod
  have ht1 : 1 < t := lt_of_lt_of_le hgcd (Nat.le_of_dvd ht (Nat.gcd_dvd_left t b))
  have hbt_gt : b < b * t := by simpa using Nat.mul_lt_mul_of_pos_left ht1 hcd.pos
  have hpos : 0 < b * t := Nat.mul_pos hcd.pos ht
  have hcop_c1 : IsCoprime (1 + c * (t : ℤ)) ((b * t : ℕ) : ℤ) :=
    isCoprime_one_add_mul_mul hcd.coprime_left hcd.coprime_right hcStar ht_mod
  have hcop_d1 : IsCoprime (1 + d * (t : ℤ)) ((b * t : ℕ) : ℤ) :=
    isCoprime_one_add_mul_mul hcd.coprime_right hcd.coprime_left hdStar ht_mod'
  have htZ : (t : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr ht.ne'
  have hnot_eq : ¬ (1 + c * (t : ℤ)) ≡ (1 + d * (t : ℤ)) [ZMOD ((b * t : ℕ) : ℤ)] := by
    intro hmod
    have hdvd_bt : ((b : ℤ) * (t : ℤ)) ∣ (d - c) * (t : ℤ) := by
      have h := Int.modEq_iff_dvd.mp hmod
      push_cast at h
      rwa [show (1 + d * (t : ℤ)) - (1 + c * (t : ℤ)) = (d - c) * (t : ℤ) by ring] at h
    have hdvd_b : (b : ℤ) ∣ d - c := (Int.mul_dvd_mul_iff_right htZ).mp hdvd_bt
    exact hcd.not_modEq (Int.modEq_iff_dvd.mpr hdvd_b)
  have hnot_inv : ¬ (1 + c * (t : ℤ)) * (1 + d * (t : ℤ)) ≡ 1 [ZMOD ((b * t : ℕ) : ℤ)] := by
    intro hmod
    have hdvd_bt : ((b : ℤ) * (t : ℤ)) ∣ (c * d * (t : ℤ) + c + d) * (t : ℤ) := by
      have h := Int.modEq_iff_dvd.mp hmod
      push_cast at h
      rw [show 1 - (1 + c * (t : ℤ)) * (1 + d * (t : ℤ)) =
          -((c * d * (t : ℤ) + c + d) * (t : ℤ)) by ring] at h
      exact dvd_neg.mp h
    have hdvd_b1 : (b : ℤ) ∣ c * d * (t : ℤ) + c + d :=
      (Int.mul_dvd_mul_iff_right htZ).mp hdvd_bt
    obtain ⟨q1, hq1⟩ := Int.modEq_iff_dvd.mp ht_mod'
    obtain ⟨q2, hq2⟩ := Int.modEq_iff_dvd.mp hdStar
    have hdvd_mul : (b : ℤ) ∣ d * (c ^ 2 + 1) := by
      obtain ⟨q0, hq0⟩ := hdvd_b1
      refine ⟨q0 + c * d * q1 - c * q2, ?_⟩
      linear_combination hq0 + c * d * hq1 - c * hq2
    have hdvd_sq : (b : ℤ) ∣ c ^ 2 + 1 := hcd.coprime_right.symm.dvd_of_dvd_mul_left hdvd_mul
    have hsq_mod : c ^ 2 ≡ -1 [ZMOD (b : ℤ)] :=
      Int.modEq_iff_dvd.mpr (by
        rw [show -1 - c ^ 2 = -(c ^ 2 + 1) by ring]
        exact dvd_neg.mpr hdvd_sq)
    exact hcd.ne_zero (normalizedDedekindSum_eq_zero_of_sq_modEq_neg_one hsq_mod)
  obtain ⟨hSc1, hSd1⟩ := theorem2_dedekindSum_eq hcd hcStar ht ht_mod
  have hS_eq : normalizedDedekindSum (1 + c * (t : ℤ)) (b * t) =
      normalizedDedekindSum (1 + d * (t : ℤ)) (b * t) := hSc1.trans hSd1.symm
  have hS_ne : normalizedDedekindSum (1 + c * (t : ℤ)) (b * t) ≠ 0 := by
    intro h0
    rw [h0] at hSc1
    have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcd.pos.ne'
    have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    have heqR : (2 : ℝ) + (t : ℝ) ^ 2 = 3 * (b : ℝ) * (t : ℝ) := by
      have hdiv : (2 + (t : ℝ) ^ 2) / ((b : ℝ) * (t : ℝ)) = 3 := by linarith
      field_simp at hdiv
      linarith
    have heqZ : (2 : ℤ) + (t : ℤ) ^ 2 = 3 * (b : ℤ) * (t : ℤ) := by exact_mod_cast heqR
    have ht_dvdZ : (t : ℤ) ∣ 2 := ⟨3 * (b : ℤ) - (t : ℤ), by linear_combination heqZ⟩
    have ht_dvd : t ∣ 2 := Int.ofNat_dvd.mp ht_dvdZ
    have ht_le2 : t ≤ 2 := Nat.le_of_dvd (by decide) ht_dvd
    have ht2 : t = 2 := by omega
    have heqN : 2 + t ^ 2 = 3 * b * t := by exact_mod_cast heqR
    rw [ht2] at heqN
    have hb1 : b = 1 := by omega
    have h1b := hcd.one_lt_mod
    omega
  exact ⟨hbt_gt, ht1, ⟨hpos, hcop_c1, hcop_d1, hnot_eq, hnot_inv, hS_eq, hS_ne⟩⟩

/-- Intended-domain non-vacuity witness instantiating `theorem2` on `(b, c, d) = (77, 16, 60)`
with `cStar = 53` and `t = 7`, yielding `(539, 113, 421)`. -/
theorem theorem2_witness_77 :
    77 < 539 ∧ IsSuitablePair 539 113 421 := by
  have h := theorem2 (cStar := 53) (t := 7) isSuitablePair_77_16_60.1
    (Int.modEq_iff_dvd.mpr ⟨-11, by norm_num⟩) (by decide) (by decide)
  exact ⟨h.1, h.2.2⟩

end Theorem2

/-! ### 2. Companion suitable pairs via modular inversion -/

namespace IsSuitablePair

/-- Replacing $d$ by a modular inverse $d^*$ modulo $b$ preserves suitability. -/
theorem inv_right {b : ℕ} {c d dStar : ℤ} (h : IsSuitablePair b c d)
    (hdStar : d * dStar ≡ 1 [ZMOD (b : ℤ)]) : IsSuitablePair b c dStar := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hdStar
  have hdStar_cop : IsCoprime dStar (b : ℤ) := ⟨d, k, by linear_combination -hk⟩
  have hnot_eq : ¬ c ≡ dStar [ZMOD (b : ℤ)] :=
    h.symm.not_modEq_of_mul_modEq_one hdStar
  have hnot_inv : ¬ c * dStar ≡ 1 [ZMOD (b : ℤ)] := by
    intro hmul
    apply h.not_modEq
    calc c ≡ c * 1 [ZMOD (b : ℤ)] := by rw [mul_one]
      _ ≡ c * (d * dStar) [ZMOD (b : ℤ)] := Int.ModEq.mul_left c hdStar.symm
      _ = d * (c * dStar) := by ring
      _ ≡ d * 1 [ZMOD (b : ℤ)] := Int.ModEq.mul_left d hmul
      _ = d := by rw [mul_one]
  exact ⟨h.pos, h.coprime_left, hdStar_cop, hnot_eq, hnot_inv,
    h.eq_dedekind.trans (normalizedDedekindSum_eq_of_mul_modEq_one hdStar), h.ne_zero⟩

/-- Replacing $c$ by a modular inverse $c^*$ modulo $b$ preserves suitability. -/
theorem inv_left {b : ℕ} {c d cStar : ℤ} (h : IsSuitablePair b c d)
    (hcStar : c * cStar ≡ 1 [ZMOD (b : ℤ)]) : IsSuitablePair b cStar d :=
  (h.symm.inv_right hcStar).symm

/-- Replacing both $c$ and $d$ by modular inverses $c^*$ and $d^*$ modulo $b$ preserves
suitability. -/
theorem inv_both {b : ℕ} {c d cStar dStar : ℤ} (h : IsSuitablePair b c d)
    (hcStar : c * cStar ≡ 1 [ZMOD (b : ℤ)]) (hdStar : d * dStar ≡ 1 [ZMOD (b : ℤ)]) :
    IsSuitablePair b cStar dStar :=
  (h.inv_left hcStar).inv_right hdStar

end IsSuitablePair

/-! ### 3. Canonical infinite sequence construction -/

section SuitableSequence

/-- Canonical step size $t \in \{0, \dots, b - 1\}$ congruent to $d - c^*$ modulo $b$. -/
def canonicalSuitableStep (b : ℕ) (c d : ℤ) : ℕ :=
  ((d - (((c : ZMod b)⁻¹).val : ℤ)) % (b : ℤ)).toNat

/-- Definitional unfolding of `canonicalSuitableStep`. -/
theorem canonicalSuitableStep_def (b : ℕ) (c d : ℤ) :
    canonicalSuitableStep b c d = ((d - (((c : ZMod b)⁻¹).val : ℤ)) % (b : ℤ)).toNat := rfl

private lemma canonicalInv_mul_modEq_one {b : ℕ} (hb : 0 < b) {c : ℤ}
    (hc : IsCoprime c (b : ℤ)) :
    c * (((c : ZMod b)⁻¹).val : ℤ) ≡ 1 [ZMOD (b : ℤ)] := by
  have : NeZero b := ⟨hb.ne'⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.intCast_mul_inv_eq_one hc]

private lemma canonicalSuitableStep_spec {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) :
    0 < canonicalSuitableStep b c d ∧ canonicalSuitableStep b c d < b ∧
      (canonicalSuitableStep b c d : ℤ) ≡ d - (((c : ZMod b)⁻¹).val : ℤ) [ZMOD (b : ℤ)] := by
  have hbZ : (b : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr h.pos.ne'
  have hb_pos : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr h.pos
  set cStar : ℤ := (((c : ZMod b)⁻¹).val : ℤ)
  have hnonneg : 0 ≤ (d - cStar) % (b : ℤ) := Int.emod_nonneg _ hbZ
  have hltZ : (d - cStar) % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos _ hb_pos
  have hcast : (canonicalSuitableStep b c d : ℤ) = (d - cStar) % (b : ℤ) := by
    rw [canonicalSuitableStep_def, Int.toNat_of_nonneg hnonneg]
  have hmod : (canonicalSuitableStep b c d : ℤ) ≡ d - cStar [ZMOD (b : ℤ)] := by
    rw [hcast]
    exact Int.mod_modEq (d - cStar) (b : ℤ)
  have hlt : canonicalSuitableStep b c d < b := by omega
  have hne0 : canonicalSuitableStep b c d ≠ 0 := by
    intro h0
    have h0' : (0 : ℤ) ≡ d - cStar [ZMOD (b : ℤ)] := by
      simpa [h0] using hmod
    have hdvd : (b : ℤ) ∣ d - cStar := by
      have hd := Int.modEq_iff_dvd.mp h0'
      simpa using hd
    have hinv : c * cStar ≡ 1 [ZMOD (b : ℤ)] :=
      canonicalInv_mul_modEq_one h.pos h.coprime_left
    exact h.not_modEq_of_mul_modEq_one hinv (Int.modEq_iff_dvd.mpr (dvd_neg.mp
      (by simpa [neg_sub] using hdvd)))
  exact ⟨Nat.pos_of_ne_zero hne0, hlt, hmod⟩

/-- State `(b_i, c_i, d_i)` at step $i$ of the canonical infinite sequence of suitable pairs
starting from $(b, c, d)$. -/
def suitableSeqState (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) : ℕ → ℕ × ℤ × ℤ
  | 0 => (b, c, d)
  | i + 1 =>
    let s := suitableSeqState b c d h i
    let t := canonicalSuitableStep s.1 s.2.1 s.2.2
    (s.1 * t, 1 + s.2.1 * (t : ℤ), 1 + s.2.2 * (t : ℤ))

/-- Modulus $b_i$ at index $i$ of the canonical suitable sequence. -/
def suitableSeqMod (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) (i : ℕ) : ℕ :=
  (suitableSeqState b c d h i).1

/-- Left argument $c_i$ at index $i$ of the canonical suitable sequence. -/
def suitableSeqLeft (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) (i : ℕ) : ℤ :=
  (suitableSeqState b c d h i).2.1

/-- Right argument $d_i$ at index $i$ of the canonical suitable sequence. -/
def suitableSeqRight (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) (i : ℕ) : ℤ :=
  (suitableSeqState b c d h i).2.2

/-- Canonical multiplier $t_i \in \{1, \dots, b_i - 1\}$ at step $i$ of the sequence. -/
def suitableSeqStep (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) (i : ℕ) : ℕ :=
  canonicalSuitableStep (suitableSeqMod b c d h i) (suitableSeqLeft b c d h i)
    (suitableSeqRight b c d h i)

/-- Definitional unfolding of `suitableSeqMod`. -/
theorem suitableSeqMod_def (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) (i : ℕ) :
    suitableSeqMod b c d h i = (suitableSeqState b c d h i).1 := rfl

/-- Definitional unfolding of `suitableSeqLeft`. -/
theorem suitableSeqLeft_def (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) (i : ℕ) :
    suitableSeqLeft b c d h i = (suitableSeqState b c d h i).2.1 := rfl

/-- Definitional unfolding of `suitableSeqRight`. -/
theorem suitableSeqRight_def (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) (i : ℕ) :
    suitableSeqRight b c d h i = (suitableSeqState b c d h i).2.2 := rfl

/-- Definitional unfolding of `suitableSeqStep`. -/
theorem suitableSeqStep_def (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) (i : ℕ) :
    suitableSeqStep b c d h i =
      canonicalSuitableStep (suitableSeqMod b c d h i) (suitableSeqLeft b c d h i)
        (suitableSeqRight b c d h i) := rfl

/-- Initial modulus $b_0 = b$. -/
@[simp, grind =]
theorem suitableSeqMod_zero (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) :
    suitableSeqMod b c d h 0 = b := rfl

/-- Initial left argument $c_0 = c$. -/
@[simp, grind =]
theorem suitableSeqLeft_zero (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) :
    suitableSeqLeft b c d h 0 = c := rfl

/-- Initial right argument $d_0 = d$. -/
@[simp, grind =]
theorem suitableSeqRight_zero (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) :
    suitableSeqRight b c d h 0 = d := rfl

/-- Modulus recurrence $b_{i+1} = b_i t_i$. -/
@[simp, grind =]
theorem suitableSeqMod_succ (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) (i : ℕ) :
    suitableSeqMod b c d h (i + 1) = suitableSeqMod b c d h i * suitableSeqStep b c d h i := rfl

/-- Left argument recurrence $c_{i+1} = 1 + c_i t_i$. -/
@[simp, grind =]
theorem suitableSeqLeft_succ (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) (i : ℕ) :
    suitableSeqLeft b c d h (i + 1) =
      1 + suitableSeqLeft b c d h i * (suitableSeqStep b c d h i : ℤ) := rfl

/-- Right argument recurrence $d_{i+1} = 1 + d_i t_i$. -/
@[simp, grind =]
theorem suitableSeqRight_succ (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d) (i : ℕ) :
    suitableSeqRight b c d h (i + 1) =
      1 + suitableSeqRight b c d h i * (suitableSeqStep b c d h i : ℤ) := rfl

/-- Every term `(c_i, d_i)` in the canonical sequence is a suitable pair for `b_i`. -/
theorem suitableSeq_isSuitablePair {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) :
    ∀ i, IsSuitablePair (suitableSeqMod b c d h i) (suitableSeqLeft b c d h i)
      (suitableSeqRight b c d h i)
  | 0 => h
  | i + 1 => by
    have ih := suitableSeq_isSuitablePair h i
    have hinv := canonicalInv_mul_modEq_one ih.pos ih.coprime_left
    obtain ⟨ht_pos, _, ht_mod⟩ := canonicalSuitableStep_spec ih
    exact (theorem2 ih hinv ht_pos ht_mod).2.2

/-- Each multiplier $t_i$ satisfies $0 < t_i < b_i$. -/
theorem suitableSeqStep_pos_lt {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) (i : ℕ) :
    0 < suitableSeqStep b c d h i ∧ suitableSeqStep b c d h i < suitableSeqMod b c d h i := by
  have hs := canonicalSuitableStep_spec (suitableSeq_isSuitablePair h i)
  exact ⟨hs.1, hs.2.1⟩

/-- The moduli $b_i$ of the canonical sequence are strictly increasing. -/
theorem suitableSeqMod_strictMono {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) :
    StrictMono (suitableSeqMod b c d h) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have hi := suitableSeq_isSuitablePair h i
  have hinv := canonicalInv_mul_modEq_one hi.pos hi.coprime_left
  obtain ⟨ht_pos, _, ht_mod⟩ := canonicalSuitableStep_spec hi
  exact (theorem2 hi hinv ht_pos ht_mod).1

/-- Every term of the canonical sequence yields equal, non-zero normalized Dedekind sums
$S(c_i, b_i) = S(d_i, b_i) \ne 0$. -/
theorem suitableSeq_eq_dedekind_ne_zero {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) :
    ∀ i, normalizedDedekindSum (suitableSeqLeft b c d h i) (suitableSeqMod b c d h i) =
        normalizedDedekindSum (suitableSeqRight b c d h i) (suitableSeqMod b c d h i) ∧
      normalizedDedekindSum (suitableSeqLeft b c d h i) (suitableSeqMod b c d h i) ≠ 0 :=
  fun i ↦ ⟨(suitableSeq_isSuitablePair h i).eq_dedekind, (suitableSeq_isSuitablePair h i).ne_zero⟩

/-- Divisibility chain of canonical multipliers: $t_i \mid t_{i+1}$ for every $i \ge 0$. -/
theorem suitableSeqStep_dvd_succ {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) :
    ∀ i, suitableSeqStep b c d h i ∣ suitableSeqStep b c d h (i + 1) := by
  intro i
  have hsucc := suitableSeq_isSuitablePair h (i + 1)
  have hinv := canonicalInv_mul_modEq_one hsucc.pos hsucc.coprime_left
  obtain ⟨_, _, ht_mod⟩ := canonicalSuitableStep_spec hsucc
  set ti : ℤ := (suitableSeqStep b c d h i : ℤ)
  set cStar : ℤ :=
    (((suitableSeqLeft b c d h (i + 1) : ZMod (suitableSeqMod b c d h (i + 1)))⁻¹).val : ℤ)
  have hti_dvd_b : ti ∣ (suitableSeqMod b c d h (i + 1) : ℤ) := by
    rw [suitableSeqMod_succ]
    push_cast
    exact dvd_mul_left ti _
  have hdvd_inv : ti ∣ 1 - suitableSeqLeft b c d h (i + 1) * cStar :=
    hti_dvd_b.trans (Int.modEq_iff_dvd.mp hinv)
  have hdvd_t : ti ∣ suitableSeqRight b c d h (i + 1) - cStar -
      (suitableSeqStep b c d h (i + 1) : ℤ) :=
    hti_dvd_b.trans (Int.modEq_iff_dvd.mp ht_mod)
  have hdvd_c : ti ∣ suitableSeqLeft b c d h (i + 1) - 1 := by
    rw [suitableSeqLeft_succ]
    exact ⟨suitableSeqLeft b c d h i, by ring⟩
  have hdvd_d : ti ∣ suitableSeqRight b c d h (i + 1) - 1 := by
    rw [suitableSeqRight_succ]
    exact ⟨suitableSeqRight b c d h i, by ring⟩
  have hdvd_cStar : ti ∣ 1 - cStar := by
    have hmul : ti ∣ (suitableSeqLeft b c d h (i + 1) - 1) * cStar :=
      dvd_mul_of_dvd_left hdvd_c cStar
    have hsum := dvd_add hdvd_inv hmul
    rwa [show (1 - suitableSeqLeft b c d h (i + 1) * cStar) +
        (suitableSeqLeft b c d h (i + 1) - 1) * cStar = 1 - cStar by ring] at hsum
  have hdvd_tiZ : ti ∣ (suitableSeqStep b c d h (i + 1) : ℤ) := by
    have h1 := dvd_sub (dvd_add hdvd_d hdvd_cStar) hdvd_t
    rwa [show (suitableSeqRight b c d h (i + 1) - 1) + (1 - cStar) -
        (suitableSeqRight b c d h (i + 1) - cStar - (suitableSeqStep b c d h (i + 1) : ℤ)) =
        (suitableSeqStep b c d h (i + 1) : ℤ) by ring] at h1
  exact Int.ofNat_dvd.mp hdvd_tiZ

private lemma dvd_step_of_dvd_mod_of_sub_one {t_i t_next b_next : ℕ}
    {c_next d_next cStar_next : ℤ} (hti_b : (t_i : ℤ) ∣ (b_next : ℤ))
    (hti_c : (t_i : ℤ) ∣ c_next - 1) (hti_d : (t_i : ℤ) ∣ d_next - 1)
    (hcStar_next : c_next * cStar_next ≡ 1 [ZMOD (b_next : ℤ)])
    (ht_mod_next : (t_next : ℤ) ≡ d_next - cStar_next [ZMOD (b_next : ℤ)]) :
    t_i ∣ t_next := by
  have hdvd_cStar : (t_i : ℤ) ∣ 1 - cStar_next := by
    have hsum := dvd_add (hti_b.trans (Int.modEq_iff_dvd.mp hcStar_next))
      (dvd_mul_of_dvd_left hti_c cStar_next)
    rwa [show (1 - c_next * cStar_next) + (c_next - 1) * cStar_next = 1 - cStar_next by ring]
      at hsum
  have h1 := dvd_sub (dvd_add hti_d hdvd_cStar) (hti_b.trans (Int.modEq_iff_dvd.mp ht_mod_next))
  rw [show (d_next - 1) + (1 - cStar_next) - (d_next - cStar_next - (t_next : ℤ)) =
    (t_next : ℤ) by ring] at h1
  exact Int.ofNat_dvd.mp h1

/-- General recursive sequence of suitable pairs: sequences `(b_i)`, `(c_i)`, `(d_i)` starting
from `(b_0, c_0, d_0)` with `b_{i+1} = b_i t_i`, `c_{i+1} = 1 + c_i t_i`, `d_{i+1} = 1 + d_i t_i`,
`t_i > 0`, and `t_i ≡ d_i - c_i^* [ZMOD b_i]` remain suitable pairs at every `i`. -/
theorem suitableRec_isSuitablePair {bSeq tSeq : ℕ → ℕ} {cSeq dSeq cStarSeq : ℕ → ℤ}
    (h0 : IsSuitablePair (bSeq 0) (cSeq 0) (dSeq 0))
    (hcStar : ∀ i, cSeq i * cStarSeq i ≡ 1 [ZMOD (bSeq i : ℤ)]) (ht_pos : ∀ i, 0 < tSeq i)
    (ht_mod : ∀ i, (tSeq i : ℤ) ≡ dSeq i - cStarSeq i [ZMOD (bSeq i : ℤ)])
    (hb_rec : ∀ i, bSeq (i + 1) = bSeq i * tSeq i)
    (hc_rec : ∀ i, cSeq (i + 1) = 1 + cSeq i * (tSeq i : ℤ))
    (hd_rec : ∀ i, dSeq (i + 1) = 1 + dSeq i * (tSeq i : ℤ)) :
    ∀ i, IsSuitablePair (bSeq i) (cSeq i) (dSeq i)
  | 0 => h0
  | i + 1 => by
    rw [hb_rec i, hc_rec i, hd_rec i]
    exact (theorem2 (suitableRec_isSuitablePair h0 hcStar ht_pos ht_mod hb_rec hc_rec hd_rec i)
      (hcStar i) (ht_pos i) (ht_mod i)).2.2

/-- Strict monotonicity of the moduli `b_i` for any general recursive suitable sequence. -/
theorem suitableRec_strictMono {bSeq tSeq : ℕ → ℕ} {cSeq dSeq cStarSeq : ℕ → ℤ}
    (h0 : IsSuitablePair (bSeq 0) (cSeq 0) (dSeq 0))
    (hcStar : ∀ i, cSeq i * cStarSeq i ≡ 1 [ZMOD (bSeq i : ℤ)]) (ht_pos : ∀ i, 0 < tSeq i)
    (ht_mod : ∀ i, (tSeq i : ℤ) ≡ dSeq i - cStarSeq i [ZMOD (bSeq i : ℤ)])
    (hb_rec : ∀ i, bSeq (i + 1) = bSeq i * tSeq i)
    (hc_rec : ∀ i, cSeq (i + 1) = 1 + cSeq i * (tSeq i : ℤ))
    (hd_rec : ∀ i, dSeq (i + 1) = 1 + dSeq i * (tSeq i : ℤ)) : StrictMono bSeq :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [hb_rec i]
    exact (theorem2 (suitableRec_isSuitablePair h0 hcStar ht_pos ht_mod hb_rec hc_rec hd_rec i)
      (hcStar i) (ht_pos i) (ht_mod i)).1

/-- Pairwise equality and non-vanishing $S(c_i, b_i) = S(d_i, b_i) \ne 0$ for any general
recursive suitable sequence. -/
theorem suitableRec_eq_dedekind_ne_zero {bSeq tSeq : ℕ → ℕ} {cSeq dSeq cStarSeq : ℕ → ℤ}
    (h0 : IsSuitablePair (bSeq 0) (cSeq 0) (dSeq 0))
    (hcStar : ∀ i, cSeq i * cStarSeq i ≡ 1 [ZMOD (bSeq i : ℤ)]) (ht_pos : ∀ i, 0 < tSeq i)
    (ht_mod : ∀ i, (tSeq i : ℤ) ≡ dSeq i - cStarSeq i [ZMOD (bSeq i : ℤ)])
    (hb_rec : ∀ i, bSeq (i + 1) = bSeq i * tSeq i)
    (hc_rec : ∀ i, cSeq (i + 1) = 1 + cSeq i * (tSeq i : ℤ))
    (hd_rec : ∀ i, dSeq (i + 1) = 1 + dSeq i * (tSeq i : ℤ)) :
    ∀ i, normalizedDedekindSum (cSeq i) (bSeq i) = normalizedDedekindSum (dSeq i) (bSeq i) ∧
      normalizedDedekindSum (cSeq i) (bSeq i) ≠ 0 :=
  fun i ↦
    let hi := suitableRec_isSuitablePair h0 hcStar ht_pos ht_mod hb_rec hc_rec hd_rec i
    ⟨hi.eq_dedekind, hi.ne_zero⟩

/-- Remark 1 for general recursive suitable sequences: $t_i \mid t_{i+1}$ for every $i \ge 0$
(following directly from the recurrence and congruences). -/
theorem suitableRec_step_dvd_succ {bSeq tSeq : ℕ → ℕ} {cSeq dSeq cStarSeq : ℕ → ℤ}
    (hcStar : ∀ i, cSeq i * cStarSeq i ≡ 1 [ZMOD (bSeq i : ℤ)])
    (ht_mod : ∀ i, (tSeq i : ℤ) ≡ dSeq i - cStarSeq i [ZMOD (bSeq i : ℤ)])
    (hb_rec : ∀ i, bSeq (i + 1) = bSeq i * tSeq i)
    (hc_rec : ∀ i, cSeq (i + 1) = 1 + cSeq i * (tSeq i : ℤ))
    (hd_rec : ∀ i, dSeq (i + 1) = 1 + dSeq i * (tSeq i : ℤ)) :
    ∀ i, tSeq i ∣ tSeq (i + 1) := by
  intro i
  have hti_b : (tSeq i : ℤ) ∣ (bSeq (i + 1) : ℤ) := by
    rw [hb_rec i]; push_cast; exact dvd_mul_left (tSeq i : ℤ) _
  exact dvd_step_of_dvd_mod_of_sub_one hti_b (by rw [hc_rec i]; exact ⟨cSeq i, by ring⟩)
    (by rw [hd_rec i]; exact ⟨dSeq i, by ring⟩) (hcStar (i + 1)) (ht_mod (i + 1))

/-- Remark 3 for general recursive suitable sequences: for every $i \ge 0$,
$S(c_{i+1}, b_{i+1}) = t_i / b_i + 2 / (b_i t_i) - 3$. -/
theorem suitableRec_dedekindSum_succ {bSeq tSeq : ℕ → ℕ} {cSeq dSeq cStarSeq : ℕ → ℤ}
    (h0 : IsSuitablePair (bSeq 0) (cSeq 0) (dSeq 0))
    (hcStar : ∀ i, cSeq i * cStarSeq i ≡ 1 [ZMOD (bSeq i : ℤ)]) (ht_pos : ∀ i, 0 < tSeq i)
    (ht_mod : ∀ i, (tSeq i : ℤ) ≡ dSeq i - cStarSeq i [ZMOD (bSeq i : ℤ)])
    (hb_rec : ∀ i, bSeq (i + 1) = bSeq i * tSeq i)
    (hc_rec : ∀ i, cSeq (i + 1) = 1 + cSeq i * (tSeq i : ℤ))
    (hd_rec : ∀ i, dSeq (i + 1) = 1 + dSeq i * (tSeq i : ℤ)) :
    ∀ i, normalizedDedekindSum (cSeq (i + 1)) (bSeq (i + 1)) =
      (tSeq i : ℝ) / (bSeq i : ℝ) + 2 / ((bSeq i : ℝ) * (tSeq i : ℝ)) - 3 := by
  intro i
  have hpair := suitableRec_isSuitablePair h0 hcStar ht_pos ht_mod hb_rec hc_rec hd_rec i
  rw [hb_rec i, hc_rec i, (theorem2_dedekindSum_eq hpair (hcStar i) (ht_pos i) (ht_mod i)).1]
  have hbR : (bSeq i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpair.pos.ne'
  have htR : (tSeq i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ht_pos i).ne'
  field_simp; ring

/-- Remark 3 specialization for the canonical suitable sequence: for every $i \ge 0$,
$S(c_{i+1}, b_{i+1}) = t_i / b_i + 2 / (b_i t_i) - 3$. -/
theorem suitableSeq_dedekindSum_succ {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) :
    ∀ i, normalizedDedekindSum (suitableSeqLeft b c d h (i + 1))
        (suitableSeqMod b c d h (i + 1)) =
      (suitableSeqStep b c d h i : ℝ) / (suitableSeqMod b c d h i : ℝ) +
        2 / ((suitableSeqMod b c d h i : ℝ) * (suitableSeqStep b c d h i : ℝ)) - 3 :=
  suitableRec_dedekindSum_succ (dSeq := suitableSeqRight b c d h) h
    (fun i ↦ canonicalInv_mul_modEq_one (suitableSeq_isSuitablePair h i).pos
      (suitableSeq_isSuitablePair h i).coprime_left)
    (fun i ↦ (suitableSeqStep_pos_lt h i).1)
    (fun i ↦ (canonicalSuitableStep_spec (suitableSeq_isSuitablePair h i)).2.2)
    (suitableSeqMod_succ b c d h) (suitableSeqLeft_succ b c d h) (suitableSeqRight_succ b c d h)

/-- Companion pair selected at a Remark 4 cascade step from `(c, d)` modulo `b` (`0 ↦ (c, d)`,
`1 ↦ (c, d*)`, `2 ↦ (c*, d)`, `3 ↦ (c*, d*)`). -/
def suitableCascadePair (b : ℕ) (c d : ℤ) : Fin 4 → ℤ × ℤ
  | ⟨0, _⟩ => (c, d)
  | ⟨1, _⟩ => (c, (((d : ZMod b)⁻¹).val : ℤ))
  | ⟨2, _⟩ => ((((c : ZMod b)⁻¹).val : ℤ), d)
  | ⟨3, _⟩ => ((((c : ZMod b)⁻¹).val : ℤ), (((d : ZMod b)⁻¹).val : ℤ))

/-- State `(b_i, c_i, d_i)` at index $i$ of the Remark 4 suitable cascade. -/
def suitableCascadeState (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) : ℕ → ℕ × ℤ × ℤ
  | 0 => (b, c, d)
  | i + 1 =>
    let s := suitableCascadeState b c d h sel i
    let p := suitableCascadePair s.1 s.2.1 s.2.2 (sel i)
    let t := canonicalSuitableStep s.1 p.1 p.2
    (s.1 * t, 1 + p.1 * (t : ℤ), 1 + p.2 * (t : ℤ))

/-- Modulus $b_i$ at index $i$ of the Remark 4 suitable cascade. -/
def suitableCascadeMod (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) (i : ℕ) : ℕ := (suitableCascadeState b c d h sel i).1
/-- Left argument $c_i$ at index $i$ of the Remark 4 suitable cascade. -/
def suitableCascadeLeft (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) (i : ℕ) : ℤ := (suitableCascadeState b c d h sel i).2.1
/-- Right argument $d_i$ at index $i$ of the Remark 4 suitable cascade. -/
def suitableCascadeRight (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) (i : ℕ) : ℤ := (suitableCascadeState b c d h sel i).2.2
/-- Multiplier $t_i \in \{1, \dots, b_i - 1\}$ at step $i$ of the Remark 4 suitable cascade. -/
def suitableCascadeStep (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) (i : ℕ) : ℕ :=
  let s := suitableCascadeState b c d h sel i
  let p := suitableCascadePair s.1 s.2.1 s.2.2 (sel i)
  canonicalSuitableStep s.1 p.1 p.2

/-- Initial modulus $b_0 = b$ of the Remark 4 cascade. -/
@[simp, grind =] theorem suitableCascadeMod_zero (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) : suitableCascadeMod b c d h sel 0 = b := rfl
/-- Initial left argument $c_0 = c$ of the Remark 4 cascade. -/
@[simp, grind =] theorem suitableCascadeLeft_zero (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) : suitableCascadeLeft b c d h sel 0 = c := rfl
/-- Initial right argument $d_0 = d$ of the Remark 4 cascade. -/
@[simp, grind =] theorem suitableCascadeRight_zero (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) : suitableCascadeRight b c d h sel 0 = d := rfl

/-- Modulus recurrence $b_{i+1} = b_i t_i$ of the Remark 4 cascade. -/
@[simp, grind =] theorem suitableCascadeMod_succ (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) (i : ℕ) : suitableCascadeMod b c d h sel (i + 1) =
    suitableCascadeMod b c d h sel i * suitableCascadeStep b c d h sel i := rfl
/-- Left argument recurrence $c_{i+1} = 1 + c'_i t_i$ of the Remark 4 cascade. -/
@[simp, grind =] theorem suitableCascadeLeft_succ (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) (i : ℕ) : suitableCascadeLeft b c d h sel (i + 1) =
    1 + (suitableCascadePair (suitableCascadeMod b c d h sel i)
      (suitableCascadeLeft b c d h sel i) (suitableCascadeRight b c d h sel i)
      (sel i)).1 * (suitableCascadeStep b c d h sel i : ℤ) := rfl
/-- Right argument recurrence $d_{i+1} = 1 + d'_i t_i$ of the Remark 4 cascade. -/
@[simp, grind =] theorem suitableCascadeRight_succ (b : ℕ) (c d : ℤ) (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) (i : ℕ) : suitableCascadeRight b c d h sel (i + 1) =
    1 + (suitableCascadePair (suitableCascadeMod b c d h sel i)
      (suitableCascadeLeft b c d h sel i) (suitableCascadeRight b c d h sel i)
      (sel i)).2 * (suitableCascadeStep b c d h sel i : ℤ) := rfl

private lemma isSuitablePair_suitableCascadePair {b : ℕ} {c d : ℤ}
    (h : IsSuitablePair b c d) (k : Fin 4) :
    IsSuitablePair b (suitableCascadePair b c d k).1 (suitableCascadePair b c d k).2 := by
  fin_cases k
  · exact h
  · exact h.inv_right (canonicalInv_mul_modEq_one h.pos h.coprime_right)
  · exact h.inv_left (canonicalInv_mul_modEq_one h.pos h.coprime_left)
  · exact h.inv_both (canonicalInv_mul_modEq_one h.pos h.coprime_left)
      (canonicalInv_mul_modEq_one h.pos h.coprime_right)

/-- Every term `(c_i, d_i)` in the Remark 4 cascade is a suitable pair for `b_i`. -/
theorem suitableCascade_isSuitablePair {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) : ∀ i, IsSuitablePair (suitableCascadeMod b c d h sel i)
      (suitableCascadeLeft b c d h sel i) (suitableCascadeRight b c d h sel i)
  | 0 => h
  | i + 1 => by
    have hp := isSuitablePair_suitableCascadePair (suitableCascade_isSuitablePair h sel i) (sel i)
    obtain ⟨ht_pos, _, ht_mod⟩ := canonicalSuitableStep_spec hp
    exact (theorem2 hp (canonicalInv_mul_modEq_one hp.pos hp.coprime_left) ht_pos ht_mod).2.2

/-- The moduli `b_i` of the Remark 4 cascade are strictly increasing. -/
theorem suitableCascadeMod_strictMono {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) : StrictMono (suitableCascadeMod b c d h sel) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    have hp := isSuitablePair_suitableCascadePair (suitableCascade_isSuitablePair h sel i) (sel i)
    obtain ⟨ht_pos, _, ht_mod⟩ := canonicalSuitableStep_spec hp
    exact (theorem2 hp (canonicalInv_mul_modEq_one hp.pos hp.coprime_left) ht_pos ht_mod).1

/-- Every term of the Remark 4 cascade yields equal, non-zero normalized Dedekind sums
$S(c_i, b_i) = S(d_i, b_i) \ne 0$. -/
theorem suitableCascade_eq_dedekind_ne_zero {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) : ∀ i,
    normalizedDedekindSum (suitableCascadeLeft b c d h sel i) (suitableCascadeMod b c d h sel i) =
      normalizedDedekindSum (suitableCascadeRight b c d h sel i)
        (suitableCascadeMod b c d h sel i) ∧
    normalizedDedekindSum (suitableCascadeLeft b c d h sel i)
      (suitableCascadeMod b c d h sel i) ≠ 0 :=
  fun i ↦ ⟨(suitableCascade_isSuitablePair h sel i).eq_dedekind,
    (suitableCascade_isSuitablePair h sel i).ne_zero⟩

private lemma dvd_sub_one_suitableCascadePair {t_i b1 : ℕ} {c1 d1 : ℤ}
    (h1 : IsSuitablePair b1 c1 d1) (hti_b : (t_i : ℤ) ∣ (b1 : ℤ))
    (hti_c1 : (t_i : ℤ) ∣ c1 - 1) (hti_d1 : (t_i : ℤ) ∣ d1 - 1) (k : Fin 4) :
    (t_i : ℤ) ∣ (suitableCascadePair b1 c1 d1 k).1 - 1 ∧
      (t_i : ℤ) ∣ (suitableCascadePair b1 c1 d1 k).2 - 1 := by
  have inv_dvd : ∀ {x : ℤ}, IsCoprime x (b1 : ℤ) → (t_i : ℤ) ∣ x - 1 →
      (t_i : ℤ) ∣ (((x : ZMod b1)⁻¹).val : ℤ) - 1 := fun {x} hx hti_x ↦ by
    set xStar : ℤ := (((x : ZMod b1)⁻¹).val : ℤ)
    have hsum := dvd_add (hti_b.trans (Int.modEq_iff_dvd.mp
      (canonicalInv_mul_modEq_one h1.pos hx))) (dvd_mul_of_dvd_left hti_x xStar)
    rw [show (1 - x * xStar) + (x - 1) * xStar = -(xStar - 1) by ring] at hsum
    exact dvd_neg.mp hsum
  fin_cases k
  · exact ⟨hti_c1, hti_d1⟩
  · exact ⟨hti_c1, inv_dvd h1.coprime_right hti_d1⟩
  · exact ⟨inv_dvd h1.coprime_left hti_c1, hti_d1⟩
  · exact ⟨inv_dvd h1.coprime_left hti_c1, inv_dvd h1.coprime_right hti_d1⟩

/-- Remark 1 divisibility chain for the Remark 4 cascade: $t_i \mid t_{i+1}$ for all $i \ge 0$
and every branch selector `sel : ℕ → Fin 4`. -/
theorem suitableCascadeStep_dvd_succ {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d)
    (sel : ℕ → Fin 4) :
    ∀ i, suitableCascadeStep b c d h sel i ∣ suitableCascadeStep b c d h sel (i + 1) := by
  intro i
  have h1 := suitableCascade_isSuitablePair h sel (i + 1)
  have hp1 := isSuitablePair_suitableCascadePair h1 (sel (i + 1))
  obtain ⟨_, _, ht_mod⟩ := canonicalSuitableStep_spec hp1
  have hti_b : (suitableCascadeStep b c d h sel i : ℤ) ∣
      (suitableCascadeMod b c d h sel (i + 1) : ℤ) := by
    rw [suitableCascadeMod_succ]; push_cast; exact dvd_mul_left _ _
  obtain ⟨hti_c, hti_d⟩ := dvd_sub_one_suitableCascadePair h1 hti_b
    (by rw [suitableCascadeLeft_succ]; exact ⟨_, by ring⟩)
    (by rw [suitableCascadeRight_succ]; exact ⟨_, by ring⟩) (sel (i + 1))
  exact dvd_step_of_dvd_mod_of_sub_one hti_b hti_c hti_d
    (canonicalInv_mul_modEq_one hp1.pos hp1.coprime_left) ht_mod

end SuitableSequence

/-! ### 4. Concrete sequences and small-modulus table -/

section Examples

private lemma canonicalSuitableStep_eq_of_witness {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d)
    {cStar : ℤ} (hcStar : c * cStar ≡ 1 [ZMOD (b : ℤ)])
    {t : ℕ} (ht_lt : t < b) (ht_mod : (t : ℤ) ≡ d - cStar [ZMOD (b : ℤ)]) :
    canonicalSuitableStep b c d = t := by
  have hc0 : c * (((c : ZMod b)⁻¹).val : ℤ) ≡ 1 [ZMOD (b : ℤ)] :=
    canonicalInv_mul_modEq_one h.pos h.coprime_left
  set c0 : ℤ := (((c : ZMod b)⁻¹).val : ℤ)
  have hc0_eq : c0 ≡ cStar [ZMOD (b : ℤ)] := by
    calc c0 ≡ c0 * 1 [ZMOD (b : ℤ)] := by rw [mul_one]
      _ ≡ c0 * (c * cStar) [ZMOD (b : ℤ)] := Int.ModEq.mul_left c0 hcStar.symm
      _ = (c * c0) * cStar := by ring
      _ ≡ 1 * cStar [ZMOD (b : ℤ)] := Int.ModEq.mul_right cStar hc0
      _ = cStar := by rw [one_mul]
  obtain ⟨_, hstep_lt, hstep_mod⟩ := canonicalSuitableStep_spec h
  have hmodZ : (canonicalSuitableStep b c d : ℤ) ≡ (t : ℤ) [ZMOD (b : ℤ)] := by
    calc (canonicalSuitableStep b c d : ℤ) ≡ d - c0 [ZMOD (b : ℤ)] := hstep_mod
      _ ≡ d - cStar [ZMOD (b : ℤ)] := Int.ModEq.sub_left d hc0_eq
      _ ≡ (t : ℤ) [ZMOD (b : ℤ)] := ht_mod.symm
  have hmodN : canonicalSuitableStep b c d ≡ t [MOD b] := Int.natCast_modEq_iff.mp hmodZ
  exact hmodN.eq_of_lt_of_lt hstep_lt ht_lt

private lemma suitableSeq_step_witness {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d)
    {i b_i : ℕ} {c_i d_i : ℤ} (j b_j : ℕ) (c_j d_j cStar : ℤ) (t_i : ℕ)
    (hb : suitableSeqMod b c d h i = b_i)
    (hc : suitableSeqLeft b c d h i = c_i)
    (hd : suitableSeqRight b c d h i = d_i)
    (hj : i + 1 = j) (hb_next : b_i * t_i = b_j)
    (hc_next : 1 + c_i * (t_i : ℤ) = c_j) (hd_next : 1 + d_i * (t_i : ℤ) = d_j)
    (hcStar : c_i * cStar ≡ 1 [ZMOD (b_i : ℤ)])
    (ht_lt : t_i < b_i)
    (ht_mod : (t_i : ℤ) ≡ d_i - cStar [ZMOD (b_i : ℤ)]) :
    suitableSeqStep b c d h i = t_i ∧
      suitableSeqMod b c d h j = b_j ∧
      suitableSeqLeft b c d h j = c_j ∧
      suitableSeqRight b c d h j = d_j := by
  subst hj
  have hi : IsSuitablePair b_i c_i d_i := by
    simpa [hb, hc, hd] using suitableSeq_isSuitablePair h i
  have ht_eq : suitableSeqStep b c d h i = t_i := by
    rw [suitableSeqStep_def, hb, hc, hd]
    exact canonicalSuitableStep_eq_of_witness hi hcStar ht_lt ht_mod
  refine ⟨ht_eq, ?_, ?_, ?_⟩
  · rw [suitableSeqMod_succ, hb, ht_eq, hb_next]
  · rw [suitableSeqLeft_succ, hc, ht_eq, hc_next]
  · rw [suitableSeqRight_succ, hd, ht_eq, hd_next]

/-- Exact values of the canonical suitable sequence starting at `(77, 16, 60)` for indices
`i = 0, 1, 2, 3, 4`. -/
theorem example_77_seq :
    let h := isSuitablePair_77_16_60.1
    suitableSeqMod 77 16 60 h 0 = 77 ∧
      suitableSeqLeft 77 16 60 h 0 = 16 ∧
      suitableSeqRight 77 16 60 h 0 = 60 ∧
      suitableSeqStep 77 16 60 h 0 = 7 ∧
      suitableSeqMod 77 16 60 h 1 = 539 ∧
      suitableSeqLeft 77 16 60 h 1 = 113 ∧
      suitableSeqRight 77 16 60 h 1 = 421 ∧
      suitableSeqStep 77 16 60 h 1 = 483 ∧
      suitableSeqMod 77 16 60 h 2 = 260337 ∧
      suitableSeqLeft 77 16 60 h 2 = 54580 ∧
      suitableSeqRight 77 16 60 h 2 = 203344 ∧
      suitableSeqStep 77 16 60 h 2 = 24633 ∧
      suitableSeqMod 77 16 60 h 3 = 6412881321 ∧
      suitableSeqLeft 77 16 60 h 3 = 1344469141 ∧
      suitableSeqRight 77 16 60 h 3 = 5008972753 ∧
      suitableSeqStep 77 16 60 h 3 = 5746657203 ∧
      suitableSeqMod 77 16 60 h 4 = 36852630635308805163 ∧
      suitableSeqLeft 77 16 60 h 4 = 7726203273338872624 ∧
      suitableSeqRight 77 16 60 h 4 = 28784849350658189860 := by
  dsimp only
  set h := isSuitablePair_77_16_60.1
  have hb0 : suitableSeqMod 77 16 60 h 0 = 77 := rfl
  have hc0 : suitableSeqLeft 77 16 60 h 0 = 16 := rfl
  have hd0 : suitableSeqRight 77 16 60 h 0 = 60 := rfl
  obtain ⟨ht0, hb1, hc1, hd1⟩ := suitableSeq_step_witness h 1 539 113 421 53 7
    hb0 hc0 hd0 rfl (by norm_num) (by norm_num) (by norm_num)
    (Int.modEq_iff_dvd.mpr ⟨-11, by norm_num⟩) (by decide)
    (Int.modEq_iff_dvd.mpr ⟨0, by norm_num⟩)
  obtain ⟨ht1, hb2, hc2, hd2⟩ := suitableSeq_step_witness h 2 260337 54580 203344 477 483
    hb1 hc1 hd1 rfl (by norm_num) (by norm_num) (by norm_num)
    (Int.modEq_iff_dvd.mpr ⟨-100, by norm_num⟩) (by decide)
    (Int.modEq_iff_dvd.mpr ⟨-1, by norm_num⟩)
  obtain ⟨ht2, hb3, hc3, hd3⟩ := suitableSeq_step_witness h 3 6412881321 1344469141
    5008972753 178711 24633 hb2 hc2 hd2 rfl (by norm_num) (by norm_num) (by norm_num)
    (Int.modEq_iff_dvd.mpr ⟨-37467, by norm_num⟩) (by decide)
    (Int.modEq_iff_dvd.mpr ⟨0, by norm_num⟩)
  obtain ⟨ht3, hb4, hc4, hd4⟩ := suitableSeq_step_witness h 4 36852630635308805163
    7726203273338872624 28784849350658189860 5675196871 5746657203 hb3 hc3 hd3 rfl
    (by norm_num) (by norm_num) (by norm_num)
    (Int.modEq_iff_dvd.mpr ⟨-1189812610, by norm_num⟩) (by decide)
    (Int.modEq_iff_dvd.mpr ⟨-1, by norm_num⟩)
  exact ⟨hb0, hc0, hd0, ht0, hb1, hc1, hd1, ht1, hb2, hc2, hd2, ht2, hb3, hc3, hd3, ht3,
    hb4, hc4, hd4⟩

private lemma isSuitablePair_pos_of_eval {b c d : ℕ} (hb : 0 < b)
    (hc : Nat.Coprime c b) (hd : Nat.Coprime d b)
    (hdiff : ¬ (c : ℤ) ≡ (d : ℤ) [ZMOD (b : ℤ)])
    (hmul : ¬ (c : ℤ) * (d : ℤ) ≡ 1 [ZMOD (b : ℤ)])
    {q : ℚ} (hq_pos : 0 < q)
    (hqc : dedekindRec c b = q) (hqd : dedekindRec d b = q) :
    IsSuitablePair b c d ∧ 0 < normalizedDedekindSum c b := by
  have hSc : normalizedDedekindSum (c : ℤ) b = ((12 * q : ℚ) : ℝ) := by
    rw [normalizedDedekindSum_natCast_eq_dedekindRec hb hc, hqc]
  have hSd : normalizedDedekindSum (d : ℤ) b = ((12 * q : ℚ) : ℝ) := by
    rw [normalizedDedekindSum_natCast_eq_dedekindRec hb hd, hqd]
  have hpos : 0 < normalizedDedekindSum (c : ℤ) b := by
    rw [hSc]
    exact_mod_cast (by positivity : (0 : ℚ) < 12 * q)
  exact ⟨⟨hb, Int.isCoprime_iff_nat_coprime.mpr hc, Int.isCoprime_iff_nat_coprime.mpr hd,
    hdiff, hmul, hSc.trans hSd.symm, hpos.ne'⟩, hpos⟩

/-- Small-modulus table of suitable sets `{c, d}` for square-free two-prime moduli
`b ∈ {77, 85, 91, 95, 115, 119, 133, 143}`, each having positive Dedekind sum `S(c, b) > 0`. -/
theorem remark2_suitable_table :
    (IsSuitablePair 77 9 16 ∧ 0 < normalizedDedekindSum 9 77) ∧
      (IsSuitablePair 85 7 22 ∧ 0 < normalizedDedekindSum 7 85) ∧
      (IsSuitablePair 91 5 31 ∧ 0 < normalizedDedekindSum 5 91) ∧
      (IsSuitablePair 95 33 52 ∧ 0 < normalizedDedekindSum 33 95) ∧
      (IsSuitablePair 115 18 78 ∧ 0 < normalizedDedekindSum 18 115) ∧
      (IsSuitablePair 119 31 45 ∧ 0 < normalizedDedekindSum 31 119) ∧
      (IsSuitablePair 133 54 73 ∧ 0 < normalizedDedekindSum 54 133) ∧
      (IsSuitablePair 143 8 73 ∧ 0 < normalizedDedekindSum 8 143) := by
  refine ⟨isSuitablePair_pos_of_eval (by decide) (by decide) (by decide) (by decide) (by decide)
      (q := 25 / 77) (by norm_num) (by repeat (rw [dedekindRec_def]; norm_num))
      (by repeat (rw [dedekindRec_def]; norm_num)),
    isSuitablePair_pos_of_eval (by decide) (by decide) (by decide) (by decide) (by decide)
      (q := 7 / 17) (by norm_num) (by repeat (rw [dedekindRec_def]; norm_num))
      (by repeat (rw [dedekindRec_def]; norm_num)),
    isSuitablePair_pos_of_eval (by decide) (by decide) (by decide) (by decide) (by decide)
      (q := 15 / 14) (by norm_num) (by repeat (rw [dedekindRec_def]; norm_num))
      (by repeat (rw [dedekindRec_def]; norm_num)),
    isSuitablePair_pos_of_eval (by decide) (by decide) (by decide) (by decide) (by decide)
      (q := 13 / 38) (by norm_num) (by repeat (rw [dedekindRec_def]; norm_num))
      (by repeat (rw [dedekindRec_def]; norm_num)),
    isSuitablePair_pos_of_eval (by decide) (by decide) (by decide) (by decide) (by decide)
      (q := 17 / 46) (by norm_num) (by repeat (rw [dedekindRec_def]; norm_num))
      (by repeat (rw [dedekindRec_def]; norm_num)),
    isSuitablePair_pos_of_eval (by decide) (by decide) (by decide) (by decide) (by decide)
      (q := 41 / 238) (by norm_num) (by repeat (rw [dedekindRec_def]; norm_num))
      (by repeat (rw [dedekindRec_def]; norm_num)),
    isSuitablePair_pos_of_eval (by decide) (by decide) (by decide) (by decide) (by decide)
      (q := 24 / 133) (by norm_num) (by repeat (rw [dedekindRec_def]; norm_num))
      (by repeat (rw [dedekindRec_def]; norm_num)),
    isSuitablePair_pos_of_eval (by decide) (by decide) (by decide) (by decide) (by decide)
      (q := 37 / 22) (by norm_num) (by repeat (rw [dedekindRec_def]; norm_num))
      (by repeat (rw [dedekindRec_def]; norm_num))⟩

end Examples

end Papers.arxiv_2102_06374
