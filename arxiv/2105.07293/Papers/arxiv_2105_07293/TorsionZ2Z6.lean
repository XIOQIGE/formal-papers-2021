module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293,
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07293.Descent

/-!
# Torsion $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$

This module formalizes Section 4 of `arXiv:2105.07293v1` on elliptic curves induced by rational
Diophantine quadruples with torsion subgroup
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$:

1. **Lasić parametrization and regularity**:
   the three-parameter family `(lasicA, lasicB, lasicC, lasicD)` from `[KNL]` / Section 4,
   verification of all six rational Diophantine square identities (`ab + 1, ..., cd + 1`), and
   proof of `IsRegularQuadruple` away from `(t₁ * t₂ * t₃)^2 = 1`.
2. **One-parameter specialization (`sec4A..D`)**:
   the rational substitutions `(sec4T3, sec4M, sec4T2, sec4T1)` yielding `sec4A k`, `sec4B k`,
   `sec4C k`, `sec4D k`, proof that the four rational-root-free cubics appearing in the
   coordinates and pairwise differences never vanish on `ℚ`, and deduction of
   `IsRegularQuadruple` and `IsRationalDiophantineQuadruple` for all
   `k ∉ {0, 1, -1, 2, 1/2}`.
3. **Order-$3$ point $Q$, order-$6$ point $P$, and infinite family**:
   identification `sec4PointQ = pointPd`, general identity `pointP + pointA = -pointPd`, hence
   `2 • pointP = sec4PointQ`, `3 • pointP = pointA ≠ 0`, `3 • sec4PointQ = 0`,
   `addOrderOf pointP = 6`, and exact torsion
   $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$ for all `k ∉ {0, 1, -1, 2, 1/2}`,
   together with the strictly monotone specialization `k = n + 3` giving
   `infinite_quadrupleFinset_torsion_z2_prod_z6`.
4. **Rank-$3$ examples (`rank3Z6Quad1` and `rank3Z6Quad2`)**:
   exact evaluations at `k = 23` and `k = -22/13` and verification of
   `IsRationalDiophantineQuadruple` and torsion
   $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$ (exact Mordell–Weil rank $3$ is proved in
   `RanksZ2Z6`).

## Source correspondence

* `arXiv:2105.07293v1`, Abstract, Section 1 (main result for $k = 6$), and Section 4
  (`[D-irr, Proposition 1]`, `[DP-racsam2]`, `[KNL]`).

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

/-! ### Private arithmetic and polynomial non-vanishing helpers -/

section Helpers

private lemma inducedCurve_diffs_ne {a b c d : ℚ} (hE : (inducedCurve a b c d).IsElliptic) :
    a ≠ d ∧ b ≠ d ∧ c ≠ d ∧ (b - a) * (d - c) ≠ 0 ∧ (b - a) * (c - a) * (d - a) ≠ 0 := by
  have hΔ : 16 * (b - a) ^ 2 * (d - c) ^ 2 * (c - a) ^ 2 * (d - b) ^ 2 *
      (b - c) ^ 2 * (d - a) ^ 2 ≠ 0 :=
    inducedCurve_Δ a b c d ▸ isUnit_iff_ne_zero.mp ((isElliptic_iff _).mp hE)
  refine ⟨fun h ↦ hΔ (by simp [h]), fun h ↦ hΔ (by simp [h]), fun h ↦ hΔ (by simp [h]),
    fun h ↦ hΔ ?_, fun h ↦ hΔ ?_⟩
  · linear_combination
      16 * (c - a) ^ 2 * (d - b) ^ 2 * (b - c) ^ 2 * (d - a) ^ 2 * ((b - a) * (d - c)) * h
  · linear_combination
      16 * (d - c) ^ 2 * (d - b) ^ 2 * (b - c) ^ 2 * ((b - a) * (c - a) * (d - a)) * h

private lemma pos_k2_k_1 (k : ℚ) : 0 < k ^ 2 - k + 1 := by nlinarith
private lemma pos_2k2_k_2 (k : ℚ) : 0 < 2 * k ^ 2 + k + 2 := by nlinarith
private lemma pos_4k2_k_4 (k : ℚ) : 0 < 4 * k ^ 2 - k + 4 := by nlinarith

private lemma sec4_ne_1 {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    (k - 1 ≠ 0) ∧ (k + 1 ≠ 0) ∧ (1 + k ≠ 0) :=
  ⟨sub_ne_zero.mpr hk1, fun h ↦ hkm1 (by linear_combination h),
    fun h ↦ hkm1 (by linear_combination h)⟩
private lemma sec4_denA_ne {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    (1 + k) * (k - 1) * (2 * k ^ 2 + 1) * (2 * k ^ 2 + k + 2) ≠ 0 :=
  have ⟨h1, _, h2'⟩ := sec4_ne_1 hk1 hkm1
  mul_ne_zero (mul_ne_zero (mul_ne_zero h2' h1) (by positivity)) (pos_2k2_k_2 k).ne'
private lemma sec4_denB_ne (k : ℚ) :
    2 * (k ^ 2 + 2) * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + 1) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 (pos_k2_k_1 k).ne')) (by positivity)
private lemma sec4_denC_ne {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    (1 + k) * (k - 1) * (2 * k ^ 2 + k + 2) * (k ^ 2 + 2) ≠ 0 :=
  have ⟨h1, _, h2'⟩ := sec4_ne_1 hk1 hkm1
  mul_ne_zero (mul_ne_zero (mul_ne_zero h2' h1) (pos_2k2_k_2 k).ne') (by positivity)
private lemma sec4_denD_ne (k : ℚ) : 2 * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + k + 2) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (pos_k2_k_1 k).ne')) (pos_2k2_k_2 k).ne'
private lemma sec4_denDA_ne {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    2 * (k - 1) * (k + 1) * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + k + 2) ≠ 0 :=
  have ⟨h1, h2, _⟩ := sec4_ne_1 hk1 hkm1
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)
    (by positivity)) (pow_ne_zero 2 (pos_k2_k_1 k).ne')) (pos_2k2_k_2 k).ne'
private lemma sec4_denDB_ne (k : ℚ) :
    (k ^ 2 + 2) * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + k + 2) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 (pos_k2_k_1 k).ne'))
    (pos_2k2_k_2 k).ne'
private lemma sec4_denDC_ne {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    2 * (k - 1) * (k + 1) * (k ^ 2 + 2) * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + k + 2) ≠ 0 :=
  have ⟨h1, h2, _⟩ := sec4_ne_1 hk1 hkm1
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)
    (by positivity)) (pow_ne_zero 2 (pos_k2_k_1 k).ne')) (pos_2k2_k_2 k).ne'

private lemma div_eq_div_of_mul {a₁ d₁ a₂ d₂ : ℚ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (h : a₁ * d₂ = a₂ * d₁) : a₁ / d₁ = a₂ / d₂ := by field_simp; linear_combination h
private lemma div_mul_div_eq {a₁ d₁ a₂ d₂ a₃ d₃ : ℚ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hd₃ : d₃ ≠ 0) (h : a₁ * a₂ * d₃ = a₃ * (d₁ * d₂)) :
    (a₁ / d₁) * (a₂ / d₂) = a₃ / d₃ := by field_simp; linear_combination h
private lemma div_sub_div_eq {a₁ d₁ a₂ d₂ a₃ d₃ : ℚ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hd₃ : d₃ ≠ 0) (h : (a₁ * d₂ - a₂ * d₁) * d₃ = a₃ * (d₁ * d₂)) :
    a₁ / d₁ - a₂ / d₂ = a₃ / d₃ := by field_simp; linear_combination h
private lemma div_sq_eq_mul_add_one {a₁ d₁ a₂ d₂ a₃ d₃ : ℚ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hd₃ : d₃ ≠ 0) (h : a₁ ^ 2 * (d₂ * d₃) = (a₂ * a₃ + d₂ * d₃) * d₁ ^ 2) :
    (a₁ / d₁) ^ 2 = (a₂ / d₂) * (a₃ / d₃) + 1 := by field_simp; linear_combination h
private lemma one_add_mul_one_add_eq {a₁ d₁ a₂ d₂ a₃ d₃ : ℚ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hd₃ : d₃ ≠ 0) (h : (d₁ * d₂ + a₁ * (d₂ + a₂)) * d₃ = a₃ * (d₁ * d₂)) :
    1 + (a₁ / d₁) * (1 + a₂ / d₂) = a₃ / d₃ := by field_simp; linear_combination h
private lemma one_sub_add_div_eq {a₁ d₁ a₂ d₂ a₃ d₃ : ℚ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hd₃ : d₃ ≠ 0) (h : (d₁ * d₂ - a₁ * d₂ + a₂ * d₁) * d₃ = a₃ * (d₁ * d₂)) :
    1 - a₁ / d₁ + a₂ / d₂ = a₃ / d₃ := by field_simp; linear_combination h
private lemma two_mul_div_mul_div_div_eq {n₁ d₁ n₂ d₂ m a d : ℚ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hm : m ≠ 0) (hd : d ≠ 0)
    (h : 2 * n₁ * n₂ * d = a * (d₁ * d₂ * m)) :
    2 * (n₁ / d₁) * (n₂ / d₂) / m = a / d := by field_simp; linear_combination h
private lemma lasicD_div_eq {n₁ d₁ n₂ d₂ n₃ d₃ m₁ m₂ a d : ℚ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0) (hm₂ : m₂ ≠ 0) (hd : d ≠ 0)
    (h : -2 * n₁ * n₂ * n₃ * m₁ * d = a * (d₁ * d₂ * d₃ * m₂ ^ 3)) :
    -2 * (n₁ / d₁) * (n₂ / d₂) * (n₃ / d₃) * m₁ / m₂ ^ 3 = a / d := by
  field_simp; linear_combination h
private lemma prod_div_sq_eq_mul_div {a₁ d₁ a₂ d₂ a₃ d₃ a₄ d₄ : ℚ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0) (hd₄ : d₄ ≠ 0)
    (h : a₁ ^ 2 * a₂ ^ 2 * (d₃ * d₄) = a₃ * a₄ * (d₁ ^ 2 * d₂ ^ 2)) :
    (a₁ / d₁) ^ 2 * (a₂ / d₂) ^ 2 = (a₃ / d₃) * (a₄ / d₄) := by
  field_simp; linear_combination h
private lemma six_prod_div_eq_three {a₁ d₁ a₂ d₂ a₃ d₃ a₄ d₄ a₅ d₅ a₆ d₆ b₁ e₁ b₂ e₂ b₃ e₃ : ℚ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0) (hd₄ : d₄ ≠ 0) (hd₅ : d₅ ≠ 0) (hd₆ : d₆ ≠ 0)
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0)
    (h : a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * (e₁ * e₂ * e₃) =
      b₁ * b₂ * b₃ * (d₁ * d₂ * d₃ * d₄ * d₅ * d₆)) :
    (a₁ / d₁) * (a₂ / d₂) * (a₃ / d₃) * (a₄ / d₄) * (a₅ / d₅) * (a₆ / d₆) =
      (b₁ / e₁) * (b₂ / e₂) * (b₃ / e₃) := by field_simp; linear_combination h

private lemma cubic_ne_zero_rat (c₃ c₂ c₁ c₀ : ℤ) (hc₃ : c₃ ≠ 0) (hc₀ : c₀ ≠ 0)
    (hcheck : ∀ p ∈ Finset.Icc (-(c₀.natAbs : ℤ)) (c₀.natAbs : ℤ),
      ∀ d ∈ Finset.Icc (1 : ℕ) c₃.natAbs,
        c₃ * p ^ 3 + c₂ * p ^ 2 * d + c₁ * p * (d : ℤ) ^ 2 + c₀ * (d : ℤ) ^ 3 ≠ 0) (k : ℚ) :
    (c₃ : ℚ) * k ^ 3 + (c₂ : ℚ) * k ^ 2 + (c₁ : ℚ) * k + (c₀ : ℚ) ≠ 0 := by
  intro hk
  set p : ℤ := k.num; set d : ℕ := k.den
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.den_nz
  have hk' : (c₃ : ℚ) * ((p : ℚ) / (d : ℚ)) ^ 3 + (c₂ : ℚ) * ((p : ℚ) / (d : ℚ)) ^ 2 +
      (c₁ : ℚ) * ((p : ℚ) / (d : ℚ)) + (c₀ : ℚ) = 0 := by rwa [Rat.num_div_den]
  have hint : c₃ * p ^ 3 + c₂ * p ^ 2 * d + c₁ * p * (d : ℤ) ^ 2 + c₀ * (d : ℤ) ^ 3 = 0 := by
    exact_mod_cast (show ((c₃ * p ^ 3 + c₂ * p ^ 2 * d + c₁ * p * (d : ℤ) ^ 2 +
      c₀ * (d : ℤ) ^ 3 : ℤ) : ℚ) = 0 by
      push_cast; field_simp [hd_q] at hk'; linear_combination hk')
  have hcop : IsCoprime p (d : ℤ) := Int.isCoprime_iff_nat_coprime.mpr k.reduced
  have hp_mul : p ∣ c₀ * (d : ℤ) ^ 3 :=
    ⟨-(c₃ * p ^ 2 + c₂ * p * d + c₁ * (d : ℤ) ^ 2), by linear_combination hint⟩
  have hp_dvd : p ∣ c₀ := hcop.pow_right.dvd_of_dvd_mul_right hp_mul
  have hd_mul : (d : ℤ) ∣ c₃ * p ^ 3 :=
    ⟨-(c₂ * p ^ 2 + c₁ * p * d + c₀ * (d : ℤ) ^ 2), by linear_combination hint⟩
  have hd_dvd : (d : ℤ) ∣ c₃ := hcop.symm.pow_right.dvd_of_dvd_mul_right hd_mul
  have hp_le : p.natAbs ≤ c₀.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hc₀) (Int.natAbs_dvd_natAbs.mpr hp_dvd)
  have hd_le : d ≤ c₃.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hc₃) (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd_dvd)
  exact hcheck p (Finset.mem_Icc.mpr (by omega)) d
    (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero k.den_nz, hd_le⟩) hint

private lemma recip_quartic_id {u₀ u₁ u₂ : ℚ} (h : u₀ * u₁ + u₀ * u₂ - u₁ * u₂ = 0) :
    (u₀ ^ 2 * u₁ ^ 2 + u₀ ^ 2 * u₂ ^ 2 + u₁ ^ 2 * u₂ ^ 2) ^ 2 -
      4 * u₀ ^ 2 * u₁ ^ 2 * u₂ ^ 2 * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) = 0 := by
  have hfac : (u₀ ^ 2 * u₁ ^ 2 + u₀ ^ 2 * u₂ ^ 2 + u₁ ^ 2 * u₂ ^ 2) ^ 2 -
      4 * u₀ ^ 2 * u₁ ^ 2 * u₂ ^ 2 * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) =
      (u₀ * u₁ - u₀ * u₂ - u₁ * u₂) * (u₀ * u₁ - u₀ * u₂ + u₁ * u₂) *
        (u₀ * u₁ + u₀ * u₂ - u₁ * u₂) * (u₀ * u₁ + u₀ * u₂ + u₁ * u₂) := by ring
  rw [hfac, h]; ring

end Helpers

/-! ### Lasić parametrization and regularity (`[KNL]`, Section 4) -/

section LasicParametrization

/-- First coordinate `a(t₁, t₂, t₃)` in Lasić's parametrization of Diophantine triples
(`arXiv:2105.07293v1`, Section 4). -/
def lasicA (t₁ t₂ t₃ : ℚ) : ℚ :=
  2 * t₁ * (1 + t₁ * t₂ * (1 + t₂ * t₃)) / ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃))
theorem lasicA_def (t₁ t₂ t₃ : ℚ) : lasicA t₁ t₂ t₃ =
    2 * t₁ * (1 + t₁ * t₂ * (1 + t₂ * t₃)) / ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃)) := by
  rw [lasicA]

/-- Second coordinate `b(t₁, t₂, t₃)` in Lasić's parametrization of Diophantine triples
(`arXiv:2105.07293v1`, Section 4). -/
def lasicB (t₁ t₂ t₃ : ℚ) : ℚ :=
  2 * t₂ * (1 + t₂ * t₃ * (1 + t₃ * t₁)) / ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃))
theorem lasicB_def (t₁ t₂ t₃ : ℚ) : lasicB t₁ t₂ t₃ =
    2 * t₂ * (1 + t₂ * t₃ * (1 + t₃ * t₁)) / ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃)) := by
  rw [lasicB]

/-- Third coordinate `c(t₁, t₂, t₃)` in Lasić's parametrization of Diophantine triples
(`arXiv:2105.07293v1`, Section 4). -/
def lasicC (t₁ t₂ t₃ : ℚ) : ℚ :=
  2 * t₃ * (1 + t₃ * t₁ * (1 + t₁ * t₂)) / ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃))
theorem lasicC_def (t₁ t₂ t₃ : ℚ) : lasicC t₁ t₂ t₃ =
    2 * t₃ * (1 + t₃ * t₁ * (1 + t₁ * t₂)) / ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃)) := by
  rw [lasicC]

/-- Regular fourth element `d(t₁, t₂, t₃)` extending Lasić's triple (`arXiv:2105.07293v1`,
Section 4). -/
def lasicD (t₁ t₂ t₃ : ℚ) : ℚ :=
  -2 * (1 - t₁ + t₃ * t₁) * (-t₃ + t₂ * t₃ + 1) * (-t₂ + 1 + t₁ * t₂) *
    (-1 + t₁ * t₂ * t₃) / (1 + t₁ * t₂ * t₃) ^ 3
theorem lasicD_def (t₁ t₂ t₃ : ℚ) : lasicD t₁ t₂ t₃ =
    -2 * (1 - t₁ + t₃ * t₁) * (-t₃ + t₂ * t₃ + 1) * (-t₂ + 1 + t₁ * t₂) *
      (-1 + t₁ * t₂ * t₃) / (1 + t₁ * t₂ * t₃) ^ 3 := by rw [lasicD]

/-- Explicit rational square root for `lasicA * lasicB + 1`. -/
def lasicRab (t₁ t₂ t₃ : ℚ) : ℚ :=
  (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 + 2 * t₁ * t₂ ^ 2 * t₃ + 2 * t₁ * t₂ + 1) /
    ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃))
theorem lasicRab_def (t₁ t₂ t₃ : ℚ) : lasicRab t₁ t₂ t₃ =
    (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 + 2 * t₁ * t₂ ^ 2 * t₃ + 2 * t₁ * t₂ + 1) /
      ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃)) := by rw [lasicRab]

/-- Explicit rational square root for `lasicA * lasicC + 1`. -/
def lasicRac (t₁ t₂ t₃ : ℚ) : ℚ :=
  (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 + 2 * t₁ ^ 2 * t₂ * t₃ + 2 * t₁ * t₃ + 1) /
    ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃))
theorem lasicRac_def (t₁ t₂ t₃ : ℚ) : lasicRac t₁ t₂ t₃ =
    (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 + 2 * t₁ ^ 2 * t₂ * t₃ + 2 * t₁ * t₃ + 1) /
      ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃)) := by rw [lasicRac]

/-- Explicit rational square root for `lasicA * lasicD + 1`. -/
def lasicRad (t₁ t₂ t₃ : ℚ) : ℚ :=
  (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 - 2 * t₁ ^ 2 * t₂ ^ 2 * t₃ + 2 * t₁ ^ 2 * t₂ * t₃ - 2 * t₁ ^ 2 * t₂ +
    2 * t₁ * t₂ ^ 2 * t₃ - 2 * t₁ * t₂ * t₃ + 2 * t₁ * t₂ + 2 * t₁ * t₃ - 2 * t₁ + 1) /
    (1 + t₁ * t₂ * t₃) ^ 2
theorem lasicRad_def (t₁ t₂ t₃ : ℚ) : lasicRad t₁ t₂ t₃ =
    (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 - 2 * t₁ ^ 2 * t₂ ^ 2 * t₃ + 2 * t₁ ^ 2 * t₂ * t₃ -
      2 * t₁ ^ 2 * t₂ + 2 * t₁ * t₂ ^ 2 * t₃ - 2 * t₁ * t₂ * t₃ + 2 * t₁ * t₂ + 2 * t₁ * t₃ -
      2 * t₁ + 1) / (1 + t₁ * t₂ * t₃) ^ 2 := by rw [lasicRad]

/-- Explicit rational square root for `lasicB * lasicC + 1`. -/
def lasicRbc (t₁ t₂ t₃ : ℚ) : ℚ :=
  (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 + 2 * t₁ * t₂ * t₃ ^ 2 + 2 * t₂ * t₃ + 1) /
    ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃))
theorem lasicRbc_def (t₁ t₂ t₃ : ℚ) : lasicRbc t₁ t₂ t₃ =
    (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 + 2 * t₁ * t₂ * t₃ ^ 2 + 2 * t₂ * t₃ + 1) /
      ((-1 + t₁ * t₂ * t₃) * (1 + t₁ * t₂ * t₃)) := by rw [lasicRbc]

/-- Explicit rational square root for `lasicB * lasicD + 1`. -/
def lasicRbd (t₁ t₂ t₃ : ℚ) : ℚ :=
  (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 - 2 * t₁ * t₂ ^ 2 * t₃ ^ 2 + 2 * t₁ * t₂ ^ 2 * t₃ +
    2 * t₁ * t₂ * t₃ ^ 2 - 2 * t₁ * t₂ * t₃ + 2 * t₁ * t₂ - 2 * t₂ ^ 2 * t₃ + 2 * t₂ * t₃ -
    2 * t₂ + 1) / (1 + t₁ * t₂ * t₃) ^ 2
theorem lasicRbd_def (t₁ t₂ t₃ : ℚ) : lasicRbd t₁ t₂ t₃ =
    (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 - 2 * t₁ * t₂ ^ 2 * t₃ ^ 2 + 2 * t₁ * t₂ ^ 2 * t₃ +
      2 * t₁ * t₂ * t₃ ^ 2 - 2 * t₁ * t₂ * t₃ + 2 * t₁ * t₂ - 2 * t₂ ^ 2 * t₃ + 2 * t₂ * t₃ -
      2 * t₂ + 1) / (1 + t₁ * t₂ * t₃) ^ 2 := by rw [lasicRbd]

/-- Explicit rational square root for `lasicC * lasicD + 1`. -/
def lasicRcd (t₁ t₂ t₃ : ℚ) : ℚ :=
  (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 - 2 * t₁ ^ 2 * t₂ * t₃ ^ 2 + 2 * t₁ ^ 2 * t₂ * t₃ +
    2 * t₁ * t₂ * t₃ ^ 2 - 2 * t₁ * t₂ * t₃ - 2 * t₁ * t₃ ^ 2 + 2 * t₁ * t₃ + 2 * t₂ * t₃ -
    2 * t₃ + 1) / (1 + t₁ * t₂ * t₃) ^ 2
theorem lasicRcd_def (t₁ t₂ t₃ : ℚ) : lasicRcd t₁ t₂ t₃ =
    (t₁ ^ 2 * t₂ ^ 2 * t₃ ^ 2 - 2 * t₁ ^ 2 * t₂ * t₃ ^ 2 + 2 * t₁ ^ 2 * t₂ * t₃ +
      2 * t₁ * t₂ * t₃ ^ 2 - 2 * t₁ * t₂ * t₃ - 2 * t₁ * t₃ ^ 2 + 2 * t₁ * t₃ + 2 * t₂ * t₃ -
      2 * t₃ + 1) / (1 + t₁ * t₂ * t₃) ^ 2 := by rw [lasicRcd]

/-- All six Diophantine square identities `a * b + 1 = lasicRab^2, ..., c * d + 1 = lasicRcd^2`
hold whenever `(t₁ * t₂ * t₃)^2 ≠ 1`. -/
theorem lasic_squares {t₁ t₂ t₃ : ℚ} (hm : -1 + t₁ * t₂ * t₃ ≠ 0) (hp : 1 + t₁ * t₂ * t₃ ≠ 0) :
    lasicRab t₁ t₂ t₃ ^ 2 = lasicA t₁ t₂ t₃ * lasicB t₁ t₂ t₃ + 1 ∧
      lasicRac t₁ t₂ t₃ ^ 2 = lasicA t₁ t₂ t₃ * lasicC t₁ t₂ t₃ + 1 ∧
      lasicRad t₁ t₂ t₃ ^ 2 = lasicA t₁ t₂ t₃ * lasicD t₁ t₂ t₃ + 1 ∧
      lasicRbc t₁ t₂ t₃ ^ 2 = lasicB t₁ t₂ t₃ * lasicC t₁ t₂ t₃ + 1 ∧
      lasicRbd t₁ t₂ t₃ ^ 2 = lasicB t₁ t₂ t₃ * lasicD t₁ t₂ t₃ + 1 ∧
      lasicRcd t₁ t₂ t₃ ^ 2 = lasicC t₁ t₂ t₃ * lasicD t₁ t₂ t₃ + 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lasicRab_def, lasicA_def, lasicB_def]; field_simp [hm, hp]; ring
  · rw [lasicRac_def, lasicA_def, lasicC_def]; field_simp [hm, hp]; ring
  · rw [lasicRad_def, lasicA_def, lasicD_def]; field_simp [hm, hp]; ring
  · rw [lasicRbc_def, lasicB_def, lasicC_def]; field_simp [hm, hp]; ring
  · rw [lasicRbd_def, lasicB_def, lasicD_def]; field_simp [hm, hp]; ring
  · rw [lasicRcd_def, lasicC_def, lasicD_def]; field_simp [hm, hp]; ring

/-- Lasić's quadruple `(lasicA, lasicB, lasicC, lasicD)` is regular whenever
`(-1 + t₁ * t₂ * t₃) ≠ 0` and `(1 + t₁ * t₂ * t₃) ≠ 0` (`arXiv:2105.07293v1`, Section 4). -/
theorem isRegularQuadruple_lasic {t₁ t₂ t₃ : ℚ}
    (hm : -1 + t₁ * t₂ * t₃ ≠ 0) (hp : 1 + t₁ * t₂ * t₃ ≠ 0) :
    IsRegularQuadruple (lasicA t₁ t₂ t₃) (lasicB t₁ t₂ t₃)
      (lasicC t₁ t₂ t₃) (lasicD t₁ t₂ t₃) := by
  rw [isRegularQuadruple_def, lasicA_def, lasicB_def, lasicC_def, lasicD_def]
  field_simp [hm, hp]; ring

end LasicParametrization

/-! ### Rational specialization `(k, m, t₃)` and rational Diophantine quadruples -/

section Sec4Family

/-- Parameter `t₃(k) = -(2k^2 + 1) / (k(k^2 + 2))` (`arXiv:2105.07293v1`, Section 4). -/
def sec4T3 (k : ℚ) : ℚ := -(2 * k ^ 2 + 1) / (k * (k ^ 2 + 2))
theorem sec4T3_def (k : ℚ) : sec4T3 k = -(2 * k ^ 2 + 1) / (k * (k ^ 2 + 2)) := by rw [sec4T3]

/-- Parameter `m(k) = 3k(-2 + k - 2k^2 + k^3) / (2(2k^2 + 1)(k^2 - k + 1))`
(`arXiv:2105.07293v1`, Section 4). -/
def sec4M (k : ℚ) : ℚ :=
  3 * k * (-2 + k - 2 * k ^ 2 + k ^ 3) / (2 * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1))
theorem sec4M_def (k : ℚ) : sec4M k =
    3 * k * (-2 + k - 2 * k ^ 2 + k ^ 3) / (2 * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1)) := by
  rw [sec4M]

/-- Parameter `t₂(k) = m(k) - 1 / t₃(k)` (`arXiv:2105.07293v1`, Section 4). -/
def sec4T2 (k : ℚ) : ℚ := sec4M k - 1 / sec4T3 k
theorem sec4T2_def (k : ℚ) : sec4T2 k = sec4M k - 1 / sec4T3 k := by rw [sec4T2]

/-- Parameter `t₁(k) = k / (t₂(k) * t₃(k))` (`arXiv:2105.07293v1`, Section 4). -/
def sec4T1 (k : ℚ) : ℚ := k / (sec4T2 k * sec4T3 k)
theorem sec4T1_def (k : ℚ) : sec4T1 k = k / (sec4T2 k * sec4T3 k) := by rw [sec4T1]

/-- First quadruple coordinate `a(k)` in Section 4 of `arXiv:2105.07293v1`. -/
def sec4A (k : ℚ) : ℚ :=
  -2 * k * (k ^ 2 + 2) * (3 * k ^ 3 - 2 * k ^ 2 + 2 * k - 2) /
    ((1 + k) * (k - 1) * (2 * k ^ 2 + 1) * (2 * k ^ 2 + k + 2))
theorem sec4A_def (k : ℚ) : sec4A k =
    -2 * k * (k ^ 2 + 2) * (3 * k ^ 3 - 2 * k ^ 2 + 2 * k - 2) /
      ((1 + k) * (k - 1) * (2 * k ^ 2 + 1) * (2 * k ^ 2 + k + 2)) := by rw [sec4A]

/-- Second quadruple coordinate `b(k)` in Section 4 of `arXiv:2105.07293v1`. -/
def sec4B (k : ℚ) : ℚ :=
  -k * (1 + k) * (k - 1) * (2 * k ^ 2 + k + 2) * (4 * k ^ 2 - k + 4) /
    (2 * (k ^ 2 + 2) * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + 1))
theorem sec4B_def (k : ℚ) : sec4B k =
    -k * (1 + k) * (k - 1) * (2 * k ^ 2 + k + 2) * (4 * k ^ 2 - k + 4) /
      (2 * (k ^ 2 + 2) * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + 1)) := by rw [sec4B]

/-- Third quadruple coordinate `c(k)` in Section 4 of `arXiv:2105.07293v1`. -/
def sec4C (k : ℚ) : ℚ :=
  2 * (2 * k ^ 2 + 1) * (2 * k ^ 3 - 2 * k ^ 2 + 2 * k - 3) /
    ((1 + k) * (k - 1) * (2 * k ^ 2 + k + 2) * (k ^ 2 + 2))
theorem sec4C_def (k : ℚ) : sec4C k =
    2 * (2 * k ^ 2 + 1) * (2 * k ^ 3 - 2 * k ^ 2 + 2 * k - 3) /
      ((1 + k) * (k - 1) * (2 * k ^ 2 + k + 2) * (k ^ 2 + 2)) := by rw [sec4C]

/-- Fourth quadruple coordinate `d(k)` in Section 4 of `arXiv:2105.07293v1`. -/
def sec4D (k : ℚ) : ℚ :=
  (2 * k ^ 2 + 1) * (1 + k) * (k ^ 2 + 2) * (k - 1) /
    (2 * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + k + 2))
theorem sec4D_def (k : ℚ) : sec4D k =
    (2 * k ^ 2 + 1) * (1 + k) * (k ^ 2 + 2) * (k - 1) /
      (2 * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + k + 2)) := by rw [sec4D]

/-- `sec4T3 k` solves `2 + t₃ * k = 3 / (k^2 + 2)` when `k ≠ 0` (`arXiv:2105.07293v1`,
Section 4). -/
theorem sec4T3_eq {k : ℚ} (hk0 : k ≠ 0) : 2 + sec4T3 k * k = 3 / (k ^ 2 + 2) := by
  rw [sec4T3_def]; field_simp [hk0]; ring

/-- `sec4M k` annihilates the Section 4 linear factor in `m`. -/
theorem sec4M_eq (k : ℚ) :
    4 * k ^ 4 * sec4M k - 4 * k ^ 3 * sec4M k + 6 * k ^ 2 * sec4M k - 2 * k * sec4M k +
      2 * sec4M k + 6 * k - 3 * k ^ 2 + 6 * k ^ 3 - 3 * k ^ 4 = 0 := by
  rw [sec4M_def]
  have hden : 2 * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1) ≠ 0 :=
    mul_ne_zero (by positivity) (pos_k2_k_1 k).ne'
  generalize hD : 2 * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1) = D at hden ⊢
  field_simp; rw [← hD]; ring

/-- Simplified rational form of `sec4T2 k` for `k ≠ 0`. -/
theorem sec4T2_eq {k : ℚ} (hk0 : k ≠ 0) :
    sec4T2 k =
      k * (k - 1) * (k + 1) * (2 * k ^ 2 + k + 2) / (2 * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1)) := by
  rw [sec4T2_def, sec4M_def, sec4T3_def, one_div_div]
  exact div_sub_div_eq (mul_ne_zero (by positivity) (pos_k2_k_1 k).ne')
    (neg_ne_zero.mpr (by positivity)) (mul_ne_zero (by positivity) (pos_k2_k_1 k).ne') (by ring)

/-- Simplified rational form of `sec4T1 k` for `k ∉ {0, 1, -1}`. -/
theorem sec4T1_eq {k : ℚ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    sec4T1 k =
      -2 * k * (k ^ 2 + 2) * (k ^ 2 - k + 1) / ((k - 1) * (k + 1) * (2 * k ^ 2 + k + 2)) := by
  have ⟨h1, h2, _⟩ := sec4_ne_1 hk1 hkm1
  have hq2 := (pos_k2_k_1 k).ne'; have hq4 := (pos_2k2_k_2 k).ne'
  have hden1 : (k - 1) * (k + 1) * (2 * k ^ 2 + k + 2) ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) hq4
  have hprod : sec4T2 k * sec4T3 k =
      -(k - 1) * (k + 1) * (2 * k ^ 2 + k + 2) / (2 * (k ^ 2 + 2) * (k ^ 2 - k + 1)) := by
    rw [sec4T2_eq hk0, sec4T3_def]
    exact div_mul_div_eq (mul_ne_zero (by positivity) hq2) (mul_ne_zero hk0 (by positivity))
      (mul_ne_zero (by positivity) hq2) (by ring)
  rw [sec4T1_def, hprod, div_div_eq_mul_div]
  exact div_eq_div_of_mul (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1) h2) hq4) hden1 (by ring)

/-- Product relation `sec4T1 k * sec4T2 k * sec4T3 k = k` for `k ∉ {0, 1, -1}`. -/
theorem sec4T1_mul_sec4T2_mul_sec4T3 {k : ℚ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    sec4T1 k * sec4T2 k * sec4T3 k = k := by
  have ⟨h1, h2, _⟩ := sec4_ne_1 hk1 hkm1
  have hne : sec4T2 k * sec4T3 k ≠ 0 := by
    rw [sec4T2_eq hk0, sec4T3_def]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hk0 h1) h2)
        (pos_2k2_k_2 k).ne') (mul_ne_zero (by positivity) (pos_k2_k_1 k).ne'))
      (div_ne_zero (neg_ne_zero.mpr (by positivity)) (mul_ne_zero hk0 (by positivity)))
  rw [sec4T1_def, mul_assoc, div_mul_cancel₀ k hne]

/-- Substituting `(sec4T1 k, sec4T2 k, sec4T3 k)` into `lasicA..D` produces `(sec4A..D k)` for
`k ∉ {0, 1, -1}` (`arXiv:2105.07293v1`, Section 4). -/
theorem lasic_sec4 {k : ℚ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    lasicA (sec4T1 k) (sec4T2 k) (sec4T3 k) = sec4A k ∧
      lasicB (sec4T1 k) (sec4T2 k) (sec4T3 k) = sec4B k ∧
      lasicC (sec4T1 k) (sec4T2 k) (sec4T3 k) = sec4C k ∧
      lasicD (sec4T1 k) (sec4T2 k) (sec4T3 k) = sec4D k := by
  have ⟨h1, h2, h2'⟩ := sec4_ne_1 hk1 hkm1
  have hq1 : 2 * k ^ 2 + 1 ≠ 0 := by positivity
  have hq2 := (pos_k2_k_1 k).ne'; have hq4 := (pos_2k2_k_2 k).ne'
  have hprod := sec4T1_mul_sec4T2_mul_sec4T3 hk0 hk1 hkm1
  have ht1 := sec4T1_eq hk0 hk1 hkm1; have ht2 := sec4T2_eq hk0; have ht3 := sec4T3_def k
  have hd1 : (k - 1) * (k + 1) * (2 * k ^ 2 + k + 2) ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) hq4
  have hd2 : 2 * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1) ≠ 0 := mul_ne_zero (by positivity) hq2
  have hd3 : k * (k ^ 2 + 2) ≠ 0 := mul_ne_zero hk0 (by positivity)
  have hd23 : 2 * (k ^ 2 + 2) * (k ^ 2 - k + 1) ≠ 0 := mul_ne_zero (by positivity) hq2
  have ht12 : sec4T1 k * sec4T2 k = -k ^ 2 * (k ^ 2 + 2) / (2 * k ^ 2 + 1) := by
    rw [ht1, ht2]; exact div_mul_div_eq hd1 hd2 hq1 (by ring)
  have ht23 : sec4T2 k * sec4T3 k =
      -(k - 1) * (k + 1) * (2 * k ^ 2 + k + 2) / (2 * (k ^ 2 + 2) * (k ^ 2 - k + 1)) := by
    rw [ht2, ht3]; exact div_mul_div_eq hd2 hd3 hd23 (by ring)
  have ht31 : sec4T3 k * sec4T1 k =
      2 * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1) / ((k - 1) * (k + 1) * (2 * k ^ 2 + k + 2)) := by
    rw [ht3, ht1]; exact div_mul_div_eq hd3 hd1 hd1 (by ring)
  have hfA : 1 + sec4T1 k * sec4T2 k * (1 + sec4T2 k * sec4T3 k) =
      (k - 1) * (k + 1) * (3 * k ^ 3 - 2 * k ^ 2 + 2 * k - 2) /
        (2 * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1)) := by
    rw [ht12, ht23]; exact one_add_mul_one_add_eq hq1 hd23 hd2 (by ring)
  have hfB : 1 + sec4T2 k * sec4T3 k * (1 + sec4T3 k * sec4T1 k) =
      -(k - 1) * (k + 1) * (4 * k ^ 2 - k + 4) / (2 * (k ^ 2 + 2) * (k ^ 2 - k + 1)) := by
    rw [ht23, ht31]; exact one_add_mul_one_add_eq hd23 hd1 hd23 (by ring)
  have hfC : 1 + sec4T3 k * sec4T1 k * (1 + sec4T1 k * sec4T2 k) =
      -k * (2 * k ^ 3 - 2 * k ^ 2 + 2 * k - 3) / (2 * k ^ 2 + k + 2) := by
    rw [ht31, ht12]; exact one_add_mul_one_add_eq hd1 hq1 hq4 (by ring)
  have hdA : 1 - sec4T1 k + sec4T3 k * sec4T1 k =
      k * (k + 1) * (2 * k ^ 2 + 1) / ((k - 1) * (2 * k ^ 2 + k + 2)) := by
    rw [ht31, ht1]; exact one_sub_add_div_eq hd1 hd1 (mul_ne_zero h1 hq4) (by ring)
  have hdB : -sec4T3 k + sec4T2 k * sec4T3 k + 1 = (k + 1) ^ 2 / (2 * k * (k ^ 2 - k + 1)) := by
    rw [show -sec4T3 k + sec4T2 k * sec4T3 k + 1 = 1 - sec4T3 k + sec4T2 k * sec4T3 k by ring,
      ht23, ht3]
    exact one_sub_add_div_eq hd3 hd23 (mul_ne_zero (mul_ne_zero two_ne_zero hk0) hq2) (by ring)
  have hdC : -sec4T2 k + 1 + sec4T1 k * sec4T2 k =
      -(k - 1) * (k + 1) * (k ^ 2 + 2) / (2 * (k ^ 2 - k + 1)) := by
    rw [show -sec4T2 k + 1 + sec4T1 k * sec4T2 k = 1 - sec4T2 k + sec4T1 k * sec4T2 k by ring,
      ht12, ht2]
    exact one_sub_add_div_eq hd2 hq1 (mul_ne_zero two_ne_zero hq2) (by ring)
  have hm : (-1 + k) * (1 + k) ≠ 0 := mul_ne_zero (fun h ↦ h1 (by linear_combination h)) h2'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lasicA_def, hprod, hfA, ht1, sec4A_def]
    exact two_mul_div_mul_div_div_eq hd1 hd2 hm (sec4_denA_ne hk1 hkm1) (by ring)
  · rw [lasicB_def, hprod, hfB, ht2, sec4B_def]
    exact two_mul_div_mul_div_div_eq hd2 hd23 hm (sec4_denB_ne k) (by ring)
  · rw [lasicC_def, hprod, hfC, ht3, sec4C_def]
    exact two_mul_div_mul_div_div_eq hd3 hq4 hm (sec4_denC_ne hk1 hkm1) (by ring)
  · rw [lasicD_def, hprod, hdA, hdB, hdC, sec4D_def]
    exact lasicD_div_eq (mul_ne_zero h1 hq4) (mul_ne_zero (mul_ne_zero two_ne_zero hk0) hq2)
      (mul_ne_zero two_ne_zero hq2) h2' (sec4_denD_ne k) (by ring)

/-- The four rational-root-free cubics appearing in Section 4 never vanish on `ℚ`. -/
theorem sec4_cubic1_ne_zero (k : ℚ) : 3 * k ^ 3 - 2 * k ^ 2 + 2 * k - 2 ≠ 0 :=
  have h := cubic_ne_zero_rat 3 (-2) 2 (-2) (by decide) (by decide) (by decide) k
  fun hk ↦ h (by push_cast; linear_combination hk)
theorem sec4_cubic2_ne_zero (k : ℚ) : 2 * k ^ 3 - 2 * k ^ 2 + 2 * k - 3 ≠ 0 :=
  have h := cubic_ne_zero_rat 2 (-2) 2 (-3) (by decide) (by decide) (by decide) k
  fun hk ↦ h (by push_cast; linear_combination hk)
theorem sec4_cubic3_ne_zero (k : ℚ) : 2 * k ^ 3 + 3 * k - 4 ≠ 0 :=
  have h := cubic_ne_zero_rat 2 0 3 (-4) (by decide) (by decide) (by decide) k
  fun hk ↦ h (by push_cast; linear_combination hk)
theorem sec4_cubic4_ne_zero (k : ℚ) : 4 * k ^ 3 - 3 * k ^ 2 - 2 ≠ 0 :=
  have h := cubic_ne_zero_rat 4 (-3) 0 (-2) (by decide) (by decide) (by decide) k
  fun hk ↦ h (by push_cast; linear_combination hk)

/-- Explicit square root `r_ab` for `sec4A k * sec4B k + 1`. -/
def sec4Rab (k : ℚ) : ℚ :=
  (k + 1) * (2 * k - 1) * (k ^ 2 + 1) / ((2 * k ^ 2 + 1) * (k ^ 2 - k + 1))
theorem sec4Rab_def (k : ℚ) : sec4Rab k =
    (k + 1) * (2 * k - 1) * (k ^ 2 + 1) / ((2 * k ^ 2 + 1) * (k ^ 2 - k + 1)) := by rw [sec4Rab]

/-- Explicit square root `r_ac` for `sec4A k * sec4C k + 1`. -/
def sec4Rac (k : ℚ) : ℚ :=
  (k - 2) * (2 * k - 1) * (k ^ 2 + 1) / ((k - 1) * (k + 1) * (2 * k ^ 2 + k + 2))
theorem sec4Rac_def (k : ℚ) : sec4Rac k =
    (k - 2) * (2 * k - 1) * (k ^ 2 + 1) / ((k - 1) * (k + 1) * (2 * k ^ 2 + k + 2)) := by
  rw [sec4Rac]

/-- Explicit square root `r_ad` for `sec4A k * sec4D k + 1`. -/
def sec4Rad (k : ℚ) : ℚ :=
  (k - 2) * (k + 1) * (k ^ 2 + 1) / ((k ^ 2 - k + 1) * (2 * k ^ 2 + k + 2))
theorem sec4Rad_def (k : ℚ) : sec4Rad k =
    (k - 2) * (k + 1) * (k ^ 2 + 1) / ((k ^ 2 - k + 1) * (2 * k ^ 2 + k + 2)) := by rw [sec4Rad]

/-- Explicit square root `r_bc` for `sec4B k * sec4C k + 1`. -/
def sec4Rbc (k : ℚ) : ℚ :=
  (k - 2) * (k + 1) * (k ^ 2 + 1) / ((k ^ 2 + 2) * (k ^ 2 - k + 1))
theorem sec4Rbc_def (k : ℚ) : sec4Rbc k =
    (k - 2) * (k + 1) * (k ^ 2 + 1) / ((k ^ 2 + 2) * (k ^ 2 - k + 1)) := by rw [sec4Rbc]

/-- Explicit square root `r_bd` for `sec4B k * sec4D k + 1`. -/
def sec4Rbd (k : ℚ) : ℚ :=
  (k - 2) * (2 * k - 1) * (k ^ 2 + 1) / (2 * (k ^ 2 - k + 1) ^ 2)
theorem sec4Rbd_def (k : ℚ) : sec4Rbd k =
    (k - 2) * (2 * k - 1) * (k ^ 2 + 1) / (2 * (k ^ 2 - k + 1) ^ 2) := by rw [sec4Rbd]

/-- Explicit square root `r_cd` for `sec4C k * sec4D k + 1`. -/
def sec4Rcd (k : ℚ) : ℚ :=
  (k + 1) * (2 * k - 1) * (k ^ 2 + 1) / ((k ^ 2 - k + 1) * (2 * k ^ 2 + k + 2))
theorem sec4Rcd_def (k : ℚ) : sec4Rcd k =
    (k + 1) * (2 * k - 1) * (k ^ 2 + 1) / ((k ^ 2 - k + 1) * (2 * k ^ 2 + k + 2)) := by
  rw [sec4Rcd]

theorem sec4Rab_sq {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    sec4Rab k ^ 2 = sec4A k * sec4B k + 1 := by
  rw [sec4Rab_def, sec4A_def, sec4B_def]
  exact div_sq_eq_mul_add_one (mul_ne_zero (by positivity) (pos_k2_k_1 k).ne')
    (sec4_denA_ne hk1 hkm1) (sec4_denB_ne k) (by ring)

theorem sec4Rac_sq {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    sec4Rac k ^ 2 = sec4A k * sec4C k + 1 := by
  have ⟨h1, h2, _⟩ := sec4_ne_1 hk1 hkm1
  rw [sec4Rac_def, sec4A_def, sec4C_def]
  exact div_sq_eq_mul_add_one (mul_ne_zero (mul_ne_zero h1 h2) (pos_2k2_k_2 k).ne')
    (sec4_denA_ne hk1 hkm1) (sec4_denC_ne hk1 hkm1) (by ring)

theorem sec4Rad_sq {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    sec4Rad k ^ 2 = sec4A k * sec4D k + 1 := by
  rw [sec4Rad_def, sec4A_def, sec4D_def]
  exact div_sq_eq_mul_add_one (mul_ne_zero (pos_k2_k_1 k).ne' (pos_2k2_k_2 k).ne')
    (sec4_denA_ne hk1 hkm1) (sec4_denD_ne k) (by ring)

theorem sec4Rbc_sq {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    sec4Rbc k ^ 2 = sec4B k * sec4C k + 1 := by
  rw [sec4Rbc_def, sec4B_def, sec4C_def]
  exact div_sq_eq_mul_add_one (mul_ne_zero (by positivity) (pos_k2_k_1 k).ne')
    (sec4_denB_ne k) (sec4_denC_ne hk1 hkm1) (by ring)

theorem sec4Rbd_sq (k : ℚ) : sec4Rbd k ^ 2 = sec4B k * sec4D k + 1 := by
  rw [sec4Rbd_def, sec4B_def, sec4D_def]
  exact div_sq_eq_mul_add_one (mul_ne_zero two_ne_zero (pow_ne_zero 2 (pos_k2_k_1 k).ne'))
    (sec4_denB_ne k) (sec4_denD_ne k) (by ring)

theorem sec4Rcd_sq {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    sec4Rcd k ^ 2 = sec4C k * sec4D k + 1 := by
  rw [sec4Rcd_def, sec4C_def, sec4D_def]
  exact div_sq_eq_mul_add_one (mul_ne_zero (pos_k2_k_1 k).ne' (pos_2k2_k_2 k).ne')
    (sec4_denC_ne hk1 hkm1) (sec4_denD_ne k) (by ring)

/-- Factored differences `sec4D k - sec4A k`, `sec4D k - sec4B k`, and `sec4D k - sec4C k`. -/
theorem sec4D_sub_sec4A {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    sec4D k - sec4A k = (2 * k - 1) ^ 4 * (k ^ 2 + 1) ^ 2 * (k ^ 2 + 2) /
      (2 * (k - 1) * (k + 1) * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + k + 2)) := by
  rw [sec4D_def, sec4A_def]
  exact div_sub_div_eq (sec4_denD_ne k) (sec4_denA_ne hk1 hkm1) (sec4_denDA_ne hk1 hkm1) (by ring)

theorem sec4D_sub_sec4B (k : ℚ) :
    sec4D k - sec4B k =
      2 * (k - 1) * (k + 1) ^ 5 * (k ^ 2 + 1) ^ 2 /
        ((k ^ 2 + 2) * (2 * k ^ 2 + 1) * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + k + 2)) := by
  rw [sec4D_def, sec4B_def]
  exact div_sub_div_eq (sec4_denD_ne k) (sec4_denB_ne k) (sec4_denDB_ne k) (by ring)

theorem sec4D_sub_sec4C {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    sec4D k - sec4C k = (k - 2) ^ 4 * (k ^ 2 + 1) ^ 2 * (2 * k ^ 2 + 1) /
      (2 * (k - 1) * (k + 1) * (k ^ 2 + 2) * (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + k + 2)) := by
  rw [sec4D_def, sec4C_def]
  exact div_sub_div_eq (sec4_denD_ne k) (sec4_denC_ne hk1 hkm1) (sec4_denDC_ne hk1 hkm1) (by ring)

/-- For all `k ∉ {0, 1, -1}`, `(sec4A k, sec4B k, sec4C k, sec4D k)` is a regular quadruple
(`arXiv:2105.07293v1`, Section 4). -/
theorem sec4_isRegularQuadruple {k : ℚ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    IsRegularQuadruple (sec4A k) (sec4B k) (sec4C k) (sec4D k) := by
  have ⟨h1, h2, _⟩ := sec4_ne_1 hk1 hkm1
  obtain ⟨hA, hB, hC, hD⟩ := lasic_sec4 hk0 hk1 hkm1
  rw [← hA, ← hB, ← hC, ← hD]
  have hprod := sec4T1_mul_sec4T2_mul_sec4T3 hk0 hk1 hkm1
  exact isRegularQuadruple_lasic (by rw [hprod]; exact fun h ↦ h1 (by linear_combination h))
    (by rw [hprod]; exact fun h ↦ h2 (by linear_combination h))

/-- For all `k ∉ {0, 1, -1, 2, 1/2}`, `(sec4A k, sec4B k, sec4C k, sec4D k)` is a rational
Diophantine quadruple (`arXiv:2105.07293v1`, Section 4). -/
theorem sec4_isRationalDiophantineQuadruple {k : ℚ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk2 : k ≠ 2) (hk21 : 2 * k ≠ 1) :
    IsRationalDiophantineQuadruple (sec4A k) (sec4B k) (sec4C k) (sec4D k) := by
  have ⟨h1, h2, h2'⟩ := sec4_ne_1 hk1 hkm1
  have hkm2 : k - 2 ≠ 0 := sub_ne_zero.mpr hk2
  have h2km1 : 2 * k - 1 ≠ 0 := sub_ne_zero.mpr hk21
  have hq1 : 2 * k ^ 2 + 1 ≠ 0 := by positivity
  have hq3 : k ^ 2 + 2 ≠ 0 := by positivity
  have hq4 := (pos_2k2_k_2 k).ne'; have hq5 := (pos_4k2_k_4 k).ne'
  have hq6 : k ^ 2 + 1 ≠ 0 := by positivity
  have ha : sec4A k ≠ 0 := by
    rw [sec4A_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk0) hq3)
      (sec4_cubic1_ne_zero k)) (sec4_denA_ne hk1 hkm1)
  have hb : sec4B k ≠ 0 := by
    rw [sec4B_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk0)
      h2') h1) hq4) hq5) (sec4_denB_ne k)
  have hc : sec4C k ≠ 0 := by
    rw [sec4C_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq1) (sec4_cubic2_ne_zero k))
      (sec4_denC_ne hk1 hkm1)
  have hd : sec4D k ≠ 0 := by
    rw [sec4D_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq1 h2') hq3) h1) (sec4_denD_ne k)
  have hab : sec4A k ≠ sec4B k := by
    have heq : sec4A k - sec4B k = -3 * k * (k - 2) ^ 2 * (k ^ 2 + 1) ^ 2 *
        (2 * k ^ 3 + 3 * k - 4) / (2 * (k - 1) * (k + 1) * (k ^ 2 + 2) *
          (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + k + 2)) := by
      rw [sec4A_def, sec4B_def]
      exact div_sub_div_eq (sec4_denA_ne hk1 hkm1) (sec4_denB_ne k) (sec4_denDC_ne hk1 hkm1)
        (by ring)
    rw [← sub_ne_zero, heq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk0)
      (pow_ne_zero 2 hkm2)) (pow_ne_zero 2 hq6)) (sec4_cubic3_ne_zero k))
      (sec4_denDC_ne hk1 hkm1)
  have hac : sec4A k ≠ sec4C k := by
    have hdenAC : (k ^ 2 + 2) * (2 * k ^ 2 + 1) * (2 * k ^ 2 + k + 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hq3 hq1) hq4
    have heq : sec4A k - sec4C k = -6 * (k + 1) ^ 2 * (k ^ 2 + 1) ^ 2 /
        ((k ^ 2 + 2) * (2 * k ^ 2 + 1) * (2 * k ^ 2 + k + 2)) := by
      rw [sec4A_def, sec4C_def]
      exact div_sub_div_eq (sec4_denA_ne hk1 hkm1) (sec4_denC_ne hk1 hkm1) hdenAC (by ring)
    rw [← sub_ne_zero, heq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h2))
      (pow_ne_zero 2 hq6)) hdenAC
  have had : sec4A k ≠ sec4D k := by
    rw [← sub_ne_zero, ← neg_ne_zero, neg_sub, sec4D_sub_sec4A hk1 hkm1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2km1) (pow_ne_zero 2 hq6)) hq3)
      (sec4_denDA_ne hk1 hkm1)
  have hbc : sec4B k ≠ sec4C k := by
    have heq : sec4B k - sec4C k = -3 * (2 * k - 1) ^ 2 * (k ^ 2 + 1) ^ 2 *
        (4 * k ^ 3 - 3 * k ^ 2 - 2) / (2 * (k - 1) * (k + 1) * (2 * k ^ 2 + 1) *
          (k ^ 2 - k + 1) ^ 2 * (2 * k ^ 2 + k + 2)) := by
      rw [sec4B_def, sec4C_def]
      exact div_sub_div_eq (sec4_denB_ne k) (sec4_denC_ne hk1 hkm1) (sec4_denDA_ne hk1 hkm1)
        (by ring)
    rw [← sub_ne_zero, heq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h2km1))
      (pow_ne_zero 2 hq6)) (sec4_cubic4_ne_zero k)) (sec4_denDA_ne hk1 hkm1)
  have hbd : sec4B k ≠ sec4D k := by
    rw [← sub_ne_zero, ← neg_ne_zero, neg_sub, sec4D_sub_sec4B]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) (pow_ne_zero 5 h2))
      (pow_ne_zero 2 hq6)) (sec4_denDB_ne k)
  have hcd : sec4C k ≠ sec4D k := by
    rw [← sub_ne_zero, ← neg_ne_zero, neg_sub, sec4D_sub_sec4C hk1 hkm1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hkm2) (pow_ne_zero 2 hq6)) hq1)
      (sec4_denDC_ne hk1 hkm1)
  exact isRationalDiophantineQuadruple_of_witnesses ha hb hc hd hab hac had hbc hbd hcd
    (sec4Rab_sq hk1 hkm1) (sec4Rac_sq hk1 hkm1) (sec4Rad_sq hk1 hkm1)
    (sec4Rbc_sq hk1 hkm1) (sec4Rbd_sq k) (sec4Rcd_sq hk1 hkm1)

end Sec4Family

/-! ### Order-3 point $Q$, order-6 point $P$, and $2 \times 6$ torsion -/

section TorsionZ2Z6

/-- General identity `pointP + pointA = -pointPd` on `inducedCurve a b c d` whenever
`a ≠ b` and `a ≠ c`. -/
theorem pointP_add_pointA {a b c d : ℚ} (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hac : a ≠ c) :
    pointP a b c d hE + pointA a b c d hE = -pointPd a b c d hE := by
  have hne : (b - a) * (c - a) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm)
  rw [pointP_def, pointA_def, pointPd_def, Point.neg_some, Point.add_of_X_ne hne,
    Point.some.injEq]
  simp only [addX, addY, negAddY, negY, Affine.slope_of_X_ne hne, inducedCurve_a₁,
    inducedCurve_a₂, inducedCurve_a₃]
  constructor <;> field_simp [hne] <;> ring

private lemma two_nsmul_pointQ_eq_neg_of_rel {a b c d r_ab r_ac r_ad r_bc r_bd r_cd : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : r_ab ^ 2 = a * b + 1) (hac : r_ac ^ 2 = a * c + 1) (had : r_ad ^ 2 = a * d + 1)
    (hbc : r_bc ^ 2 = b * c + 1) (hbd : r_bd ^ 2 = b * d + 1) (hcd : r_cd ^ 2 = c * d + 1)
    (hyQ : r_ab * r_ac * r_ad * r_bc * r_bd * r_cd ≠ 0)
    (hrel : (r_ad * r_bc) * (r_ac * r_bd) + (r_ad * r_bc) * (r_ab * r_cd) -
      (r_ac * r_bd) * (r_ab * r_cd) = 0) :
    2 • pointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd =
      -pointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd := by
  set xQ := (a * d + 1) * (b * c + 1); set yQ := r_ab * r_ac * r_ad * r_bc * r_bd * r_cd
  have hy_ne : yQ ≠ (inducedCurve a b c d).toAffine.negY xQ yQ := by
    simp only [negY, inducedCurve_a₁, inducedCurve_a₃]
    exact fun h0 ↦ hyQ (by linear_combination (1 / 2 : ℚ) * h0)
  have h2y : yQ - (inducedCurve a b c d).toAffine.negY xQ yQ = 2 * yQ := by
    simp only [negY, inducedCurve_a₁, inducedCurve_a₃]; ring
  set u₀ := r_ad * r_bc; set u₁ := r_ac * r_bd; set u₂ := r_ab * r_cd
  have hu₀ : u₀ ^ 2 = xQ := by dsimp only [u₀, xQ]; rw [mul_pow, had, hbc]
  have hu₁ : u₁ ^ 2 = xQ + (b - a) * (d - c) := by
    dsimp only [u₁, xQ]; rw [mul_pow, hac, hbd]; ring
  have hu₂ : u₂ ^ 2 = xQ + (c - a) * (d - b) := by
    dsimp only [u₂, xQ]; rw [mul_pow, hab, hcd]; ring
  have hy_prod : yQ = u₀ * u₁ * u₂ := by dsimp only [yQ, u₀, u₁, u₂]; ring
  have hp1 : (b - a) * (d - c) = u₁ ^ 2 - u₀ ^ 2 := by linear_combination -hu₁ + hu₀
  have hp2 : (c - a) * (d - b) = u₂ ^ 2 - u₀ ^ 2 := by linear_combination -hu₂ + hu₀
  have hx_eq : (inducedCurve a b c d).toAffine.addX xQ xQ
      ((inducedCurve a b c d).toAffine.slope xQ xQ yQ yQ) = xQ := by
    rw [Affine.slope_of_Y_ne rfl hy_ne, inducedCurve_a₁, zero_mul, sub_zero, h2y]
    simp only [addX, inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₄]
    have hnum_eq : 3 * xQ ^ 2 + 2 * ((b - a) * (d - c) + (c - a) * (d - b)) * xQ +
        (b - a) * (d - c) * ((c - a) * (d - b)) =
        u₀ ^ 2 * u₁ ^ 2 + u₀ ^ 2 * u₂ ^ 2 + u₁ ^ 2 * u₂ ^ 2 := by rw [hp1, hp2, hu₀]; ring
    have ha2_eq : (b - a) * (d - c) + (c - a) * (d - b) + 3 * xQ = u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 := by
      rw [hp1, hp2, hu₀]; ring
    have hzero : (3 * xQ ^ 2 + 2 * ((b - a) * (d - c) + (c - a) * (d - b)) * xQ +
        (b - a) * (d - c) * ((c - a) * (d - b))) ^ 2 -
        (2 * yQ) ^ 2 * ((b - a) * (d - c) + (c - a) * (d - b) + 3 * xQ) = 0 := by
      rw [hnum_eq, ha2_eq, mul_pow, hy_prod]; linear_combination recip_quartic_id hrel
    rw [div_pow, sub_eq_iff_eq_add]; field_simp [hyQ]; linear_combination hzero
  rw [two_nsmul, pointQ_def, Point.neg_some, Point.add_self_of_Y_ne hy_ne, Point.some.injEq]
  refine ⟨hx_eq, ?_⟩
  simp only [addY, negAddY, negY, inducedCurve_a₁, inducedCurve_a₃]; rw [hx_eq]; ring

private lemma sec4_yQ_eq_yPd {k : ℚ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    sec4Rab k * sec4Rac k * sec4Rad k * sec4Rbc k * sec4Rbd k * sec4Rcd k =
      (sec4D k - sec4A k) * (sec4D k - sec4B k) * (sec4D k - sec4C k) := by
  have ⟨h1, h2, _⟩ := sec4_ne_1 hk1 hkm1
  have hq2 := (pos_k2_k_1 k).ne'; have hq4 := (pos_2k2_k_2 k).ne'
  rw [sec4D_sub_sec4A hk1 hkm1, sec4D_sub_sec4B, sec4D_sub_sec4C hk1 hkm1,
    sec4Rab_def, sec4Rac_def, sec4Rad_def, sec4Rbc_def, sec4Rbd_def, sec4Rcd_def]
  exact six_prod_div_eq_three (mul_ne_zero (by positivity) hq2)
    (mul_ne_zero (mul_ne_zero h1 h2) hq4) (mul_ne_zero hq2 hq4)
    (mul_ne_zero (by positivity) hq2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hq2))
    (mul_ne_zero hq2 hq4) (sec4_denDA_ne hk1 hkm1) (sec4_denDB_ne k)
    (sec4_denDC_ne hk1 hkm1) (by ring)

/-- The canonical point `Q` on the Section 4 induced elliptic curve (`arXiv:2105.07293v1`,
Section 4). -/
def sec4PointQ (k : ℚ) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hE : (inducedCurve (sec4A k) (sec4B k) (sec4C k) (sec4D k)).IsElliptic) :
    (inducedCurve (sec4A k) (sec4B k) (sec4C k) (sec4D k)).toAffine.Point :=
  pointQ (sec4A k) (sec4B k) (sec4C k) (sec4D k)
    (sec4Rab k) (sec4Rac k) (sec4Rad k) (sec4Rbc k) (sec4Rbd k) (sec4Rcd k)
    hE (sec4Rab_sq hk1 hkm1) (sec4Rac_sq hk1 hkm1) (sec4Rad_sq hk1 hkm1)
    (sec4Rbc_sq hk1 hkm1) (sec4Rbd_sq k) (sec4Rcd_sq hk1 hkm1)

theorem sec4PointQ_def (k : ℚ) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hE : (inducedCurve (sec4A k) (sec4B k) (sec4C k) (sec4D k)).IsElliptic) :
    sec4PointQ k hk1 hkm1 hE =
      pointQ (sec4A k) (sec4B k) (sec4C k) (sec4D k)
        (sec4Rab k) (sec4Rac k) (sec4Rad k) (sec4Rbc k) (sec4Rbd k) (sec4Rcd k)
        hE (sec4Rab_sq hk1 hkm1) (sec4Rac_sq hk1 hkm1) (sec4Rad_sq hk1 hkm1)
        (sec4Rbc_sq hk1 hkm1) (sec4Rbd_sq k) (sec4Rcd_sq hk1 hkm1) := by rw [sec4PointQ]

/-- In the Section 4 family, `sec4PointQ` coincides identically with `pointPd`. -/
theorem sec4PointQ_eq_pointPd (k : ℚ) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hE : (inducedCurve (sec4A k) (sec4B k) (sec4C k) (sec4D k)).IsElliptic) :
    sec4PointQ k hk1 hkm1 hE = pointPd (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE := by
  have hq2 := (pos_k2_k_1 k).ne'; have hq4 := (pos_2k2_k_2 k).ne'
  rw [sec4PointQ_def, pointQ_def, pointPd_def, Point.some.injEq]
  refine ⟨?_, sec4_yQ_eq_yPd hk1 hkm1⟩
  rw [← sec4Rad_sq hk1 hkm1, ← sec4Rbc_sq hk1 hkm1, sec4D_sub_sec4B, sec4D_sub_sec4C hk1 hkm1,
    sec4Rad_def, sec4Rbc_def]
  exact prod_div_sq_eq_mul_div (mul_ne_zero hq2 hq4) (mul_ne_zero (by positivity) hq2)
    (sec4_denDB_ne k) (sec4_denDC_ne hk1 hkm1) (by ring)

theorem sec4PointQ_ne_zero (k : ℚ) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hE : (inducedCurve (sec4A k) (sec4B k) (sec4C k) (sec4D k)).IsElliptic) :
    sec4PointQ k hk1 hkm1 hE ≠ 0 := by rw [sec4PointQ_def, pointQ_def]; exact Point.some_ne_zero _

/-- In the Section 4 family, `2 • sec4PointQ = -sec4PointQ`, and hence `3 • sec4PointQ = 0`
(`arXiv:2105.07293v1`, Section 4). -/
theorem two_nsmul_sec4PointQ_eq_neg (k : ℚ) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hE : (inducedCurve (sec4A k) (sec4B k) (sec4C k) (sec4D k)).IsElliptic) :
    2 • sec4PointQ k hk1 hkm1 hE = -sec4PointQ k hk1 hkm1 hE := by
  have hyQ : sec4Rab k * sec4Rac k * sec4Rad k * sec4Rbc k * sec4Rbd k * sec4Rcd k ≠ 0 := by
    rw [sec4_yQ_eq_yPd hk1 hkm1]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (inducedCurve_diffs_ne hE).1.symm)
      (sub_ne_zero.mpr (inducedCurve_diffs_ne hE).2.1.symm))
      (sub_ne_zero.mpr (inducedCurve_diffs_ne hE).2.2.1.symm)
  have hrel : (sec4Rad k * sec4Rbc k) * (sec4Rac k * sec4Rbd k) +
      (sec4Rad k * sec4Rbc k) * (sec4Rab k * sec4Rcd k) -
      (sec4Rac k * sec4Rbd k) * (sec4Rab k * sec4Rcd k) = 0 := by
    have ⟨h1, h2, _⟩ := sec4_ne_1 hk1 hkm1
    have hq2 := (pos_k2_k_1 k).ne'; have hq4 := (pos_2k2_k_2 k).ne'
    rw [sec4Rab_def, sec4Rac_def, sec4Rad_def, sec4Rbc_def, sec4Rbd_def, sec4Rcd_def]
    generalize hd1 : k - 1 = d₁; generalize hd2 : k + 1 = d₂
    generalize hq2' : k ^ 2 - k + 1 = q₂; generalize hq4' : 2 * k ^ 2 + k + 2 = q₄
    have hd1_ne : d₁ ≠ 0 := hd1 ▸ h1; have hd2_ne : d₂ ≠ 0 := hd2 ▸ h2
    have hq2_ne : q₂ ≠ 0 := hq2' ▸ hq2; have hq4_ne : q₄ ≠ 0 := hq4' ▸ hq4
    field_simp; rw [← hd1, ← hd2, ← hq2', ← hq4']; ring
  rw [sec4PointQ_def]
  exact two_nsmul_pointQ_eq_neg_of_rel hE (sec4Rab_sq hk1 hkm1) (sec4Rac_sq hk1 hkm1)
    (sec4Rad_sq hk1 hkm1) (sec4Rbc_sq hk1 hkm1) (sec4Rbd_sq k) (sec4Rcd_sq hk1 hkm1) hyQ hrel

theorem three_nsmul_sec4PointQ_eq_zero (k : ℚ) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hE : (inducedCurve (sec4A k) (sec4B k) (sec4C k) (sec4D k)).IsElliptic) :
    3 • sec4PointQ k hk1 hkm1 hE = 0 := by
  calc (3 : ℕ) • sec4PointQ k hk1 hkm1 hE
      = 2 • sec4PointQ k hk1 hkm1 hE + sec4PointQ k hk1 hkm1 hE := by module
    _ = -sec4PointQ k hk1 hkm1 hE + sec4PointQ k hk1 hkm1 hE := by
        rw [two_nsmul_sec4PointQ_eq_neg]
    _ = 0 := neg_add_cancel _

/-- In the Section 4 family, `2 • pointP = sec4PointQ` and `3 • pointP = pointA` identically for
all `k ∉ {0, 1, -1, 2, 1/2}` (`arXiv:2105.07293v1`, Section 4). -/
theorem two_nsmul_pointP_sec4 {k : ℚ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hk2 : k ≠ 2) (hk21 : 2 * k ≠ 1) :
    let hE := (sec4_isRationalDiophantineQuadruple hk0 hk1 hkm1 hk2 hk21).isElliptic
    2 • pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE = sec4PointQ k hk1 hkm1 hE ∧
      3 • pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE =
        pointA (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE := by
  dsimp only
  have hq := sec4_isRationalDiophantineQuadruple hk0 hk1 hkm1 hk2 hk21
  have hE := hq.isElliptic
  rw [isRationalDiophantineQuadruple_def] at hq
  obtain ⟨_, _, _, _, hab, hac, had, _, _, _, _⟩ := hq
  have h2P_cases : 2 • pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE =
      sec4PointQ k hk1 hkm1 hE ∨
      2 • pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE = -sec4PointQ k hk1 hkm1 hE := by
    rw [sec4PointQ_def]
    exact (isRegularQuadruple_iff_two_nsmul_pointP hE hab hac had
      (sec4Rab_sq hk1 hkm1) (sec4Rac_sq hk1 hkm1) (sec4Rad_sq hk1 hkm1)
      (sec4Rbc_sq hk1 hkm1) (sec4Rbd_sq k) (sec4Rcd_sq hk1 hkm1)).mp
      (sec4_isRegularQuadruple hk0 hk1 hkm1)
  have hPA : pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE +
      pointA (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE = -sec4PointQ k hk1 hkm1 hE := by
    rw [sec4PointQ_eq_pointPd]; exact pointP_add_pointA hE hab hac
  have h2P : 2 • pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE =
      sec4PointQ k hk1 hkm1 hE := by
    rcases h2P_cases with h | h
    · exact h
    · exfalso
      have hP_eq_A : pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE =
          pointA (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE := by
        apply add_left_cancel (a := pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE)
        rw [← two_nsmul, h, hPA]
      rw [pointP_def, pointA_def, Point.some.injEq] at hP_eq_A
      exact (inducedCurve_diffs_ne hE).2.2.2.2 hP_eq_A.2
  refine ⟨h2P, ?_⟩
  have h_negA : -pointA (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE =
      pointA (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE :=
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_nsmul, two_nsmul_pointA])
  have h_sum : pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE + sec4PointQ k hk1 hkm1 hE =
      -pointA (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE := by
    apply eq_neg_of_add_eq_zero_left
    calc (pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE + sec4PointQ k hk1 hkm1 hE) +
          pointA (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE
        = (pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE +
            pointA (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE) + sec4PointQ k hk1 hkm1 hE := by
          abel
      _ = 0 := by rw [hPA, neg_add_cancel]
  calc (3 : ℕ) • pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE
      = pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE + sec4PointQ k hk1 hkm1 hE := by
        rw [show (3 : ℕ) • pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE =
          pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE +
            2 • pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE by module, h2P]
    _ = pointA (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE := h_sum.trans h_negA

/-- In the Section 4 family, `pointP` has exact order `6` (`arXiv:2105.07293v1`, Section 4). -/
theorem addOrderOf_pointP_sec4 {k : ℚ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hk2 : k ≠ 2) (hk21 : 2 * k ≠ 1) :
    let hE := (sec4_isRationalDiophantineQuadruple hk0 hk1 hkm1 hk2 hk21).isElliptic
    addOrderOf (pointP (sec4A k) (sec4B k) (sec4C k) (sec4D k) hE) = 6 := by
  dsimp only
  have hE := (sec4_isRationalDiophantineQuadruple hk0 hk1 hkm1 hk2 hk21).isElliptic
  obtain ⟨h2P, h3P⟩ := two_nsmul_pointP_sec4 hk0 hk1 hkm1 hk2 hk21
  exact addOrderOf_eq_six_of_two_nsmul_eq_or_neg (Or.inl h2P)
    (three_nsmul_sec4PointQ_eq_zero k hk1 hkm1 hE)
    (sec4PointQ_ne_zero k hk1 hkm1 hE) (h3P ▸ pointA_ne_zero _ _ _ _ hE)

/-- For all `k ∉ {0, 1, -1, 2, 1/2}`, the elliptic curve induced by
`(sec4A k, sec4B k, sec4C k, sec4D k)` has rational torsion subgroup isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$ (`arXiv:2105.07293v1`, Section 4). -/
theorem sec4_torsion {k : ℚ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hk2 : k ≠ 2) (hk21 : 2 * k ≠ 1) :
    Nonempty (AddCommGroup.torsion (inducedCurve
      (sec4A k) (sec4B k) (sec4C k) (sec4D k)).toAffine.Point ≃+ ZMod 2 × ZMod 6) := by
  have hq := sec4_isRationalDiophantineQuadruple hk0 hk1 hkm1 hk2 hk21
  rw [isRationalDiophantineQuadruple_def] at hq
  obtain ⟨_, _, _, _, hab, hac, had, hbc, hbd, hcd, _⟩ := hq
  exact torsion_addEquiv_z2_prod_z6_of_order_six
    (exists_k_mem_two_four_six_eight_torsion_addEquiv hab hac had hbc hbd hcd)
    (addOrderOf_pointP_sec4 hk0 hk1 hkm1 hk2 hk21)

end TorsionZ2Z6

/-! ### Infinite family with torsion $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$ -/

section InfiniteFamily

/-- At `k = n + 3`, `sec4D (n + 3)` is strictly larger than `sec4A (n + 3)`, `sec4B (n + 3)`,
and `sec4C (n + 3)`. -/
theorem sec4Inf_strict_max (n : ℕ) :
    let k : ℚ := (n : ℚ) + 3
    sec4A k < sec4D k ∧ sec4B k < sec4D k ∧ sec4C k < sec4D k := by
  dsimp only; set k : ℚ := (n : ℚ) + 3
  have hk3 : (3 : ℚ) ≤ k := by dsimp only [k]; linarith
  have hk1 : k ≠ 1 := by linarith
  have hkm1 : k ≠ -1 := by linarith
  have hkm2 : 0 < k - 2 := by linarith
  have hk1_pos : 0 < k - 1 := by linarith
  have hkp1_pos : 0 < k + 1 := by linarith
  have h2km1_pos : 0 < 2 * k - 1 := by linarith
  have hq2 : 0 < k ^ 2 - k + 1 := pos_k2_k_1 k
  have hq4 : 0 < 2 * k ^ 2 + k + 2 := pos_2k2_k_2 k
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_pos, sec4D_sub_sec4A hk1 hkm1]; positivity
  · rw [← sub_pos, sec4D_sub_sec4B]; positivity
  · rw [← sub_pos, sec4D_sub_sec4C hk1 hkm1]; positivity

/-- `n ↦ sec4D (n + 3)` is strictly decreasing on `ℕ`. -/
theorem strictAnti_sec4D_add_three : StrictAnti (fun n : ℕ ↦ sec4D ((n : ℚ) + 3)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  set t : ℚ := (n : ℚ)
  have ht0 : 0 ≤ t := Nat.cast_nonneg n
  rw [show ((n + 1 : ℕ) : ℚ) + 3 = t + 4 by push_cast; ring, ← sub_pos]
  have hd1 : 0 < t ^ 2 + 5 * t + 7 := by positivity
  have hd2 : 0 < 2 * t ^ 2 + 13 * t + 23 := by positivity
  have hd3 : 0 < t ^ 2 + 7 * t + 13 := by positivity
  have hd4 : 0 < 2 * t ^ 2 + 17 * t + 38 := by positivity
  have hdiff : sec4D (t + 3) - sec4D (t + 4) =
      (6 * t ^ 10 + 198 * t ^ 9 + 2943 * t ^ 8 + 25896 * t ^ 7 + 149086 * t ^ 6 +
        585468 * t ^ 5 + 1583946 * t ^ 4 + 2904588 * t ^ 3 + 3437211 * t ^ 2 +
        2351058 * t + 696014) /
        (2 * (t ^ 2 + 5 * t + 7) ^ 2 * (t ^ 2 + 7 * t + 13) ^ 2 *
          (2 * t ^ 2 + 13 * t + 23) * (2 * t ^ 2 + 17 * t + 38)) := by
    rw [sec4D_def, sec4D_def,
      show (t + 3) ^ 2 - (t + 3) + 1 = t ^ 2 + 5 * t + 7 by ring,
      show 2 * (t + 3) ^ 2 + (t + 3) + 2 = 2 * t ^ 2 + 13 * t + 23 by ring,
      show (t + 4) ^ 2 - (t + 4) + 1 = t ^ 2 + 7 * t + 13 by ring,
      show 2 * (t + 4) ^ 2 + (t + 4) + 2 = 2 * t ^ 2 + 17 * t + 38 by ring]
    field_simp [hd1.ne', hd2.ne', hd3.ne', hd4.ne']; ring
  rw [hdiff]; positivity

/-- For every `n : ℕ`, `k = n + 3` yields a rational Diophantine quadruple whose induced elliptic
curve has torsion subgroup `ZMod 2 × ZMod 6`. -/
theorem sec4Inf_quadruple_and_torsion (n : ℕ) :
    let k : ℚ := (n : ℚ) + 3
    IsRationalDiophantineQuadruple (sec4A k) (sec4B k) (sec4C k) (sec4D k) ∧
      Nonempty (AddCommGroup.torsion (inducedCurve
        (sec4A k) (sec4B k) (sec4C k) (sec4D k)).toAffine.Point ≃+ ZMod 2 × ZMod 6) := by
  set k : ℚ := (n : ℚ) + 3
  have hk3 : (3 : ℚ) ≤ k := by change (3 : ℚ) ≤ (n : ℚ) + 3; linarith
  exact ⟨sec4_isRationalDiophantineQuadruple (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith),
    sec4_torsion (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)⟩

/-- There exist infinitely many rational Diophantine quadruples whose induced elliptic curve has
rational torsion subgroup isomorphic to `ℤ/2ℤ × ℤ/6ℤ` (`arXiv:2105.07293v1`, Abstract, Section 1,
and Section 4). -/
theorem infinite_quadrupleFinset_torsion_z2_prod_z6 :
    Set.Infinite {S : Finset ℚ | ∃ a b c d : ℚ,
      S = quadrupleFinset a b c d ∧ IsRationalDiophantineQuadruple a b c d ∧
      Nonempty (AddCommGroup.torsion
        (inducedCurve a b c d).toAffine.Point ≃+ ZMod 2 × ZMod 6)} := by
  have hinj := quadrupleFinset_injective_of_strict_max
    (fun n ↦ sec4Inf_strict_max n) strictAnti_sec4D_add_three.injective
  refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_
  obtain ⟨hq, htor⟩ := sec4Inf_quadruple_and_torsion n
  refine ⟨sec4A ((n : ℚ) + 3), sec4B ((n : ℚ) + 3), sec4C ((n : ℚ) + 3),
    sec4D ((n : ℚ) + 3), ?_, hq, htor⟩
  rw [quadrupleFinset_def, quadrupleFinset_def]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

end InfiniteFamily

/-! ### Section 4 rank-3 examples (`k = 23` and `k = -22/13`) -/

section Rank3Examples

/-- First rank-$3$ quadruple in Section 4 (`k = 23`, `arXiv:2105.07293v1`, Section 4; the paper
computes exact rank $3$ using `mwrank` and `magma`). -/
def rank3Z6Quad1 : ℚ × ℚ × ℚ × ℚ :=
  (-16051953 / 11214104, -170244712 / 1784519841, 914623 / 5622936, 5498328 / 10310521)

theorem rank3Z6Quad1_def : rank3Z6Quad1 =
    (-16051953 / 11214104, -170244712 / 1784519841, 914623 / 5622936, 5498328 / 10310521) := by
  rw [rank3Z6Quad1]

/-- `rank3Z6Quad1` equals `(sec4A 23, sec4B 23, sec4C 23, sec4D 23)`. -/
theorem rank3Z6Quad1_eq_sec4 :
    rank3Z6Quad1 = (sec4A 23, sec4B 23, sec4C 23, sec4D 23) := by
  rw [rank3Z6Quad1_def, sec4A_def, sec4B_def, sec4C_def, sec4D_def]; norm_num

/-- `rank3Z6Quad1` is a rational Diophantine quadruple (`arXiv:2105.07293v1`, Section 4). -/
theorem isRationalDiophantineQuadruple_rank3Z6Quad1 :
    IsRationalDiophantineQuadruple
      rank3Z6Quad1.1 rank3Z6Quad1.2.1 rank3Z6Quad1.2.2.1 rank3Z6Quad1.2.2.2 := by
  rw [rank3Z6Quad1_eq_sec4]
  exact sec4_isRationalDiophantineQuadruple
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The elliptic curve induced by `rank3Z6Quad1` has rational torsion subgroup isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$. -/
theorem rank3Z6Quad1_torsion :
    Nonempty (AddCommGroup.torsion (inducedCurve rank3Z6Quad1.1 rank3Z6Quad1.2.1
      rank3Z6Quad1.2.2.1 rank3Z6Quad1.2.2.2).toAffine.Point ≃+ ZMod 2 × ZMod 6) := by
  rw [rank3Z6Quad1_eq_sec4]
  exact sec4_torsion (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Second rank-$3$ quadruple in Section 4 (`k = -22/13`, `arXiv:2105.07293v1`, Section 4; the
paper computes exact rank $3$ using `mwrank` and `magma`). -/
def rank3Z6Quad2 : ℚ × ℚ × ℚ × ℚ :=
  (-18873668 / 3382575, 821921100 / 5086844387, -26226421 / 4890900, 1090383 / 6661892)

theorem rank3Z6Quad2_def : rank3Z6Quad2 =
    (-18873668 / 3382575, 821921100 / 5086844387, -26226421 / 4890900, 1090383 / 6661892) := by
  rw [rank3Z6Quad2]

/-- `rank3Z6Quad2` equals `(sec4A (-22/13), sec4B (-22/13), sec4C (-22/13), sec4D (-22/13))`. -/
theorem rank3Z6Quad2_eq_sec4 :
    rank3Z6Quad2 =
      (sec4A (-22 / 13), sec4B (-22 / 13), sec4C (-22 / 13), sec4D (-22 / 13)) := by
  rw [rank3Z6Quad2_def, sec4A_def, sec4B_def, sec4C_def, sec4D_def]; norm_num

/-- `rank3Z6Quad2` is a rational Diophantine quadruple (`arXiv:2105.07293v1`, Section 4). -/
theorem isRationalDiophantineQuadruple_rank3Z6Quad2 :
    IsRationalDiophantineQuadruple
      rank3Z6Quad2.1 rank3Z6Quad2.2.1 rank3Z6Quad2.2.2.1 rank3Z6Quad2.2.2.2 := by
  rw [rank3Z6Quad2_eq_sec4]
  exact sec4_isRationalDiophantineQuadruple
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The elliptic curve induced by `rank3Z6Quad2` has rational torsion subgroup isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$. -/
theorem rank3Z6Quad2_torsion :
    Nonempty (AddCommGroup.torsion (inducedCurve rank3Z6Quad2.1 rank3Z6Quad2.2.1
      rank3Z6Quad2.2.2.1 rank3Z6Quad2.2.2.2).toAffine.Point ≃+ ZMod 2 × ZMod 6) := by
  rw [rank3Z6Quad2_eq_sec4]
  exact sec4_torsion (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Rank3Examples

end Papers.arxiv_2105_07293

end
