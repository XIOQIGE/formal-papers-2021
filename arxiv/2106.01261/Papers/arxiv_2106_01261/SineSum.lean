module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Integral mixed circulant graph", arXiv:2106.01261, https://arxiv.org/abs/2106.01261. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_01261.Basic
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.Cyclotomic.RamanujanSum

/-!
# Ramanujan Sums and Basic Properties of the Oriented Sine Sum `s_n(q)`

Formalization of Section 6 (Part 1) of Monu Kadyan and Bikash Bhattacharjya, *Integral mixed
circulant graphs* (`arXiv:2106.01261`):

1. **Ramanujan sum bridges and Hölder's formula**: skew-symmetric subsets `IsSkewSymmInUnitSet`
   of `G_n(1)` (with cardinality `φ(n) / 2`), exponential and cosine expansions of
   `Nat.ramanujanSum` over `G_n(1)` and over any skew-symmetric subset of `G_n(1)`, and Hölder's
   closed-form identity `c_m(t) = μ(m / gcd(m, t)) * φ(m) / φ(m / gcd(m, t))`.
2. **Basic properties of `s_n(q)`**: `n`-periodicity and congruence invariance, antisymmetry
   `s_n(n - t) = -s_n(t)`, vanishing at `0` and `n / 2`, and evaluations `s_n(n / 4) = φ(n)` and
   `s_n(3n / 4) = -φ(n)` for `4 ∣ n`.
3. **Affine unit-set translations in `ZMod n`**: for `n = 2^t * m` with `m` odd and `t ≥ 2`,
   identification of `G_n^1(1)` and `G_n^3(1)` with `m + 2 G_{n/2}(1)` and `3m + 2 G_{n/2}(1)`
   depending on `m mod 4`, and their union `G_n(1)`.
4. **Reduction of `s_n(q)` to `c_{n/2}(q)`**: for `n = 2^t * m` with `m` odd and `t ≥ 2`,
   `s_n(q) = 2 sin(3π q / 2^{t-1}) c_{n/2}(q)` if `m ≡ 1 (mod 4)` and
   `2 sin(π q / 2^{t-1}) c_{n/2}(q)` if `m ≡ 3 (mod 4)`.
5. **Prime-power-of-two evaluation of `s_{2^k}(t)`**: explicit evaluation of `s_{2^k}(t)` for
   `k ≥ 2` via the alternating geometric progression with ratio `-w_n^{2t}`.

## Main declarations

- `Papers.arxiv_2106_01261.IsSkewSymmInUnitSet`,
  `Papers.arxiv_2106_01261.card_of_isSkewSymmInUnitSet`,
  `Papers.arxiv_2106_01261.isSkewSymmInUnitSet_gSetModZMod_one`,
  `Papers.arxiv_2106_01261.isSkewSymmInUnitSet_gSetModZMod_three`
- `Papers.arxiv_2106_01261.ramanujanSum_eq_sum_primRoot`,
  `Papers.arxiv_2106_01261.ramanujanSum_eq_sum_cos`,
  `Papers.arxiv_2106_01261.ramanujanSum_eq_sum_skewSymm_cos`,
  `Papers.arxiv_2106_01261.ramanujanSum_eq_holder`
- `Papers.arxiv_2106_01261.orientRamanujanSum_eq_of_modEq`,
  `Papers.arxiv_2106_01261.orientRamanujanSum_periodic`,
  `Papers.arxiv_2106_01261.orientRamanujanSum_sub`,
  `Papers.arxiv_2106_01261.orientRamanujanSum_zero`,
  `Papers.arxiv_2106_01261.orientRamanujanSum_div_two`,
  `Papers.arxiv_2106_01261.orientRamanujanSum_div_four`,
  `Papers.arxiv_2106_01261.orientRamanujanSum_three_mul_div_four`
- `Papers.arxiv_2106_01261.affineUnitImage`,
  `Papers.arxiv_2106_01261.gSetModZMod_one_eq_affine`,
  `Papers.arxiv_2106_01261.gSetModZMod_three_eq_affine`,
  `Papers.arxiv_2106_01261.gSetZMod_one_eq_affine_union`
- `Papers.arxiv_2106_01261.orientRamanujanSum_two_pow_mul_odd`
- `Papers.arxiv_2106_01261.orientRamanujanSum_two_pow`

## Source correspondence

- `Mixed_circulant_20May.tex` (Section 6, lines 511–545 and
  616–706):
  - Equations `\label{ramasum}` (line 516) and `\label{ramasum2}` (line 524), plus skew-symmetric
    unit sets (line 519): `IsSkewSymmInUnitSet`, `card_of_isSkewSymmInUnitSet`,
    `ramanujanSum_eq_sum_primRoot`, `ramanujanSum_eq_sum_cos`,
    `ramanujanSum_eq_sum_skewSymm_cos`.
  - Lemma `\label{murty2008problems}` (line 528): `ramanujanSum_eq_holder`.
  - Theorem (lines 618–626): `orientRamanujanSum_eq_of_modEq`, `orientRamanujanSum_periodic`,
    `orientRamanujanSum_sub`, `orientRamanujanSum_zero`, `orientRamanujanSum_div_two`,
    `orientRamanujanSum_div_four`, `orientRamanujanSum_three_mul_div_four`.
  - Lemma `\label{NewLemmaEquivaTrans1}` (lines 629–648): `affineUnitImage`,
    `gSetModZMod_one_eq_affine`, `gSetModZMod_three_eq_affine`,
    `gSetZMod_one_eq_affine_union`.
  - Proposition (lines 650–684): `orientRamanujanSum_two_pow_mul_odd`.
  - Proposition (lines 688–705): `orientRamanujanSum_two_pow`.

## Formalization Notes

None for the theorem statements in Section 6 (lines 511–545 and 616–706).
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2106_01261

private lemma two_pow_eq_two_mul {t : ℕ} (ht : 1 ≤ t) : 2 ^ t = 2 * 2 ^ (t - 1) := by
  conv_lhs => rw [show t = t - 1 + 1 by omega, pow_succ']

private lemma two_pow_eq_four_mul {t : ℕ} (ht : 2 ≤ t) : 2 ^ t = 4 * 2 ^ (t - 2) := by
  conv_lhs => rw [show t = 2 + (t - 2) by omega, pow_add]
  norm_num

/-! ### 1. Ramanujan Sum Bridges and Hölder's Formula -/

section RamanujanSumBridges

/-- A subset `C` of `ZMod n` is **skew-symmetric in `G_n(1)`** if `C ⊆ G_n(1)`, `C` is
skew-symmetric (`a ∈ C → -a ∉ C`), and `C ∪ (-C) = G_n(1)`. -/
def IsSkewSymmInUnitSet (n : ℕ) (C : Finset (ZMod n)) : Prop :=
  C ⊆ gSetZMod n 1 ∧ IsSkewSymmZMod C ∧ C ∪ C.image Neg.neg = gSetZMod n 1

theorem isSkewSymmInUnitSet_def (n : ℕ) (C : Finset (ZMod n)) :
    IsSkewSymmInUnitSet n C =
      (C ⊆ gSetZMod n 1 ∧ IsSkewSymmZMod C ∧ C ∪ C.image Neg.neg = gSetZMod n 1) := by
  unfold IsSkewSymmInUnitSet; rfl

@[simp, grind =]
theorem isSkewSymmInUnitSet_iff (n : ℕ) (C : Finset (ZMod n)) :
    IsSkewSymmInUnitSet n C ↔
      C ⊆ gSetZMod n 1 ∧ IsSkewSymmZMod C ∧ C ∪ C.image Neg.neg = gSetZMod n 1 := by
  rw [isSkewSymmInUnitSet_def]

private lemma card_gSetZMod_one {n : ℕ} (hn : 2 ≤ n) :
    (gSetZMod n 1).card = n.totient := by
  have : NeZero n := ⟨by omega⟩
  rw [gSetZMod_def, Finset.card_image_of_injOn, card_gSet_one hn]
  intro a ha b hb hab
  have hval := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt (mem_gSet.mp ha).2.1,
    ZMod.val_natCast_of_lt (mem_gSet.mp hb).2.1] at hval

private lemma disjoint_image_neg_of_isSkewSymm {n : ℕ} {C : Finset (ZMod n)}
    (hC : IsSkewSymmZMod C) : Disjoint C (C.image Neg.neg) := by
  rw [Finset.disjoint_left]
  intro x hx hxneg
  rcases Finset.mem_image.mp hxneg with ⟨y, hy, rfl⟩
  exact (isSkewSymmZMod_iff C).mp hC y hy (by simpa using hx)

private lemma two_mul_card_of_isSkewSymmInUnitSet {n : ℕ} (hn : 2 ≤ n) {C : Finset (ZMod n)}
    (hC : IsSkewSymmInUnitSet n C) : 2 * C.card = n.totient := by
  rcases (isSkewSymmInUnitSet_iff n C).mp hC with ⟨_, hskew, hunion⟩
  have hcard : (gSetZMod n 1).card = C.card + (C.image Neg.neg).card := by
    rw [← hunion, Finset.card_union_of_disjoint (disjoint_image_neg_of_isSkewSymm hskew)]
  rw [card_gSetZMod_one hn, Finset.card_image_of_injective C neg_injective] at hcard
  omega

/-- Every skew-symmetric subset `C` of `G_n(1)` has cardinality `φ(n) / 2` (for `n ≥ 2`). -/
theorem card_of_isSkewSymmInUnitSet {n : ℕ} (hn : 2 ≤ n) {C : Finset (ZMod n)}
    (hC : IsSkewSymmInUnitSet n C) : C.card = n.totient / 2 := by
  have h := two_mul_card_of_isSkewSymmInUnitSet hn hC
  omega

private lemma gSetZMod_one_eq_mod_union {n : ℕ} [NeZero n] (h4 : 4 ∣ n) :
    gSetZMod n 1 = gSetModZMod n 1 1 ∪ gSetModZMod n 1 3 := by
  ext x
  simp only [Finset.mem_union, mem_gSetZMod, mem_gSetModZMod, mem_gSet, mem_gSetMod, Nat.div_one]
  constructor
  · rintro ⟨hx0, hxn, hgcd⟩
    have hodd : x.val % 2 = 1 := by
      by_contra hev
      have h2g : 2 ∣ Nat.gcd x.val n :=
        Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (dvd_trans ⟨2, rfl⟩ h4)
      rw [hgcd] at h2g
      omega
    omega
  · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩

/-- When `4 ∣ n`, the residue class subset `G_n^1(1)` is skew-symmetric in `G_n(1)`. -/
theorem isSkewSymmInUnitSet_gSetModZMod_one {n : ℕ} [NeZero n] (h4 : 4 ∣ n) :
    IsSkewSymmInUnitSet n (gSetModZMod n 1 1) := by
  have h41 : 4 * 1 ∣ n := by simpa using h4
  rw [isSkewSymmInUnitSet_iff]
  refine ⟨gSetModZMod_subset_gSetZMod, isSkewSymmZMod_gSetModZMod_one h41, ?_⟩
  rw [gSetZMod_one_eq_mod_union h4]
  congr 1
  ext x
  simp only [Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (neg_mem_gSetModZMod_three_iff h41).mpr hy,
    fun hx ↦ ⟨-x, (neg_mem_gSetModZMod_one_iff h41).mpr hx, neg_neg x⟩⟩

/-- When `4 ∣ n`, the residue class subset `G_n^3(1)` is skew-symmetric in `G_n(1)`. -/
theorem isSkewSymmInUnitSet_gSetModZMod_three {n : ℕ} [NeZero n] (h4 : 4 ∣ n) :
    IsSkewSymmInUnitSet n (gSetModZMod n 1 3) := by
  have h41 : 4 * 1 ∣ n := by simpa using h4
  rw [isSkewSymmInUnitSet_iff]
  refine ⟨gSetModZMod_subset_gSetZMod, isSkewSymmZMod_gSetModZMod_three h41, ?_⟩
  rw [gSetZMod_one_eq_mod_union h4, Finset.union_comm]
  congr 1
  ext x
  simp only [Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (neg_mem_gSetModZMod_one_iff h41).mpr hy,
    fun hx ↦ ⟨-x, (neg_mem_gSetModZMod_three_iff h41).mpr hx, neg_neg x⟩⟩

private lemma re_primRoot_pow (n a q : ℕ) :
    (primRoot n ^ (a * q)).re = Real.cos (2 * Real.pi * (a : ℝ) * (q : ℝ) / (n : ℝ)) := by
  have hθ : primRoot n ^ (a * q) =
      Complex.exp (((2 * Real.pi * (a : ℝ) * (q : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [primRoot_def, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

private lemma val_neg_of_ne_zero {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    (-a).val = n - a.val := by
  have hpos1 : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ ha ((ZMod.val_eq_zero a).mp h)
  have hpos2 : 0 < (-a).val := Nat.pos_of_ne_zero fun h ↦
    ha (neg_eq_zero.mp ((ZMod.val_eq_zero (-a)).mp h))
  have hlt1 : a.val < n := ZMod.val_lt a
  have hlt2 : (-a).val < n := ZMod.val_lt (-a)
  have hsum : ((a.val + (-a).val : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ n).mp hsum
  have hk1 : k = 1 := by nlinarith
  subst hk1
  omega

private lemma cos_neg_val_eq {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) (q : ℕ) :
    Real.cos (2 * Real.pi * ((-a).val : ℝ) * (q : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (a.val : ℝ) * (q : ℝ) / (n : ℝ)) := by
  rw [← re_primRoot_pow, ← re_primRoot_pow, val_neg_of_ne_zero ha]
  have hpow : primRoot n ^ ((n - a.val) * q) = starRingEnd ℂ (primRoot n ^ (a.val * q)) := by
    rw [pow_mul, primRoot_pow_sub_eq_inv (NeZero.pos n) (ZMod.val_lt a).le, inv_pow, ← pow_mul,
      conj_primRoot_pow]
  rw [hpow, Complex.conj_re]

/-- Exponential representation of Ramanujan's sum over `G_n(1)`: for `n ≥ 2`,
`c_n(q) = ∑_{a ∈ G_n(1)} w_n^{a q}`. -/
theorem ramanujanSum_eq_sum_primRoot {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    (Nat.ramanujanSum n q : ℂ) = ∑ a ∈ gSet n 1, primRoot n ^ (a * q) := by
  rw [← Complex.ramanujanExpSum_eq_ramanujanSum, Complex.ramanujanExpSum_def,
    ← gSet_one_eq_Icc_filter hn]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [primRoot_def]

/-- Cosine representation of Ramanujan's sum over `G_n(1)`: for `n ≥ 2`,
`c_n(q) = ∑_{a ∈ G_n(1)} cos(2π a q / n)`. -/
theorem ramanujanSum_eq_sum_cos {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    (Nat.ramanujanSum n q : ℝ) =
      ∑ a ∈ gSet n 1, Real.cos (2 * Real.pi * (a : ℝ) * (q : ℝ) / (n : ℝ)) := by
  have h := congrArg Complex.re (ramanujanSum_eq_sum_primRoot hn q)
  rw [Complex.intCast_re, Complex.re_sum] at h
  rw [h]
  exact Finset.sum_congr rfl fun a _ ↦ re_primRoot_pow n a q

/-- Cosine representation of Ramanujan's sum over any skew-symmetric subset `C` of `G_n(1)`:
for `n ≥ 2`, `c_n(q) = ∑_{a ∈ C} 2 cos(2π a q / n)`. -/
theorem ramanujanSum_eq_sum_skewSymm_cos {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {C : Finset (ZMod n)} (hC : IsSkewSymmInUnitSet n C) (q : ℕ) :
    (Nat.ramanujanSum n q : ℝ) =
      ∑ a ∈ C, 2 * Real.cos (2 * Real.pi * (a.val : ℝ) * (q : ℝ) / (n : ℝ)) := by
  rcases (isSkewSymmInUnitSet_iff n C).mp hC with ⟨hsub, hskew, hunion⟩
  have hcos_zmod : (Nat.ramanujanSum n q : ℝ) =
      ∑ a ∈ gSetZMod n 1, Real.cos (2 * Real.pi * (a.val : ℝ) * (q : ℝ) / (n : ℝ)) := by
    rw [ramanujanSum_eq_sum_cos hn q, gSetZMod_def, Finset.sum_image]
    · exact Finset.sum_congr rfl fun a ha ↦ by rw [ZMod.val_natCast_of_lt (mem_gSet.mp ha).2.1]
    · intro a ha b hb hab
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (mem_gSet.mp ha).2.1,
        ZMod.val_natCast_of_lt (mem_gSet.mp hb).2.1] at hval
  rw [hcos_zmod, ← hunion, Finset.sum_union (disjoint_image_neg_of_isSkewSymm hskew),
    Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h)]
  have hneg_sum :
      ∑ a ∈ C, Real.cos (2 * Real.pi * ((-a).val : ℝ) * (q : ℝ) / (n : ℝ)) =
        ∑ a ∈ C, Real.cos (2 * Real.pi * (a.val : ℝ) * (q : ℝ) / (n : ℝ)) :=
    Finset.sum_congr rfl fun a ha ↦ cos_neg_val_eq (fun h0 ↦ zero_notMem_gSetZMod (h0 ▸ hsub ha)) q
  rw [hneg_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Hölder's formula** for Ramanujan's sum: for `m > 0` and any `t : ℕ`,
`c_m(t) = μ(m / gcd(m, t)) * φ(m) / φ(m / gcd(m, t))`. -/
theorem ramanujanSum_eq_holder {m : ℕ} (hm : 0 < m) (t : ℕ) :
    (Nat.ramanujanSum m t : ℚ) =
      (ArithmeticFunction.moebius (m / Nat.gcd m t) : ℚ) * (m.totient : ℚ) /
        ((m / Nat.gcd m t).totient : ℚ) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hbridge : Nat.ramanujanSum m t = ZMod.intRamanujanSum m (t : ℤ) := by
    rw [Nat.ramanujanSum_def, ZMod.intRamanujanSum_def, Int.gcd_natCast_natCast, Nat.gcd_comm]
  have hhold := ZMod.intRamanujanSum_eq_holder (N := m) (t : ℤ)
  rw [Int.gcd_natCast_natCast, Nat.gcd_comm] at hhold
  rw [hbridge, hhold]
  set k := m / Nat.gcd m t
  have hk_dvd : k ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m t)
  have hk_pos : 0 < k :=
    Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m t)) (Nat.gcd_pos_of_pos_left t hm)
  have htot_dvd : k.totient ∣ m.totient := Nat.totient_dvd_of_dvd hk_dvd
  have htot_ne : (k.totient : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hk_pos).ne'
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div htot_dvd htot_ne, mul_div_assoc]

end RamanujanSumBridges

/-! ### 2. Basic Properties of `s_n(q)` -/

section BasicProperties

/-- Congruence invariance of `s_n(q)`: if `t₁ ≡ t₂ (mod n)` with `n > 0`, then
`s_n(t₁) = s_n(t₂)`. -/
theorem orientRamanujanSum_eq_of_modEq {n t₁ t₂ : ℕ} (hn : 0 < n) (h : t₁ ≡ t₂ [MOD n]) :
    orientRamanujanSum n t₁ = orientRamanujanSum n t₂ := by
  apply Complex.ofReal_injective
  rw [ofReal_orientRamanujanSum_eq_sum_primRoot, ofReal_orientRamanujanSum_eq_sum_primRoot]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [primRoot_pow_eq_of_modEq hn (h.mul_left a)]

/-- The oriented Ramanujan sine sum `q ↦ s_n(q)` is `n`-periodic for every `n : ℕ`. -/
theorem orientRamanujanSum_periodic (n : ℕ) : Function.Periodic (orientRamanujanSum n) n := by
  intro t
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact orientRamanujanSum_eq_of_modEq (Nat.pos_of_ne_zero hn0) (Nat.add_mod_right t n)

/-- Antisymmetry of `s_n(q)`: for `n > 0` and `t ≤ n`, `s_n(n - t) = -s_n(t)`. -/
theorem orientRamanujanSum_sub {n t : ℕ} (hn : 0 < n) (ht : t ≤ n) :
    orientRamanujanSum n (n - t) = -orientRamanujanSum n t := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ofReal_orientRamanujanSum_eq_sum_primRoot,
    ofReal_orientRamanujanSum_eq_sum_primRoot, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpow : primRoot n ^ (a * (n - t)) = (primRoot n ^ (a * t))⁻¹ := by
    rw [mul_comm a (n - t), pow_mul, primRoot_pow_sub_eq_inv hn ht, inv_pow, ← pow_mul, mul_comm]
  rw [hpow, inv_inv]
  ring

/-- At `q = 0`, `s_n(0) = 0` for all `n : ℕ`. -/
@[simp, grind =]
theorem orientRamanujanSum_zero (n : ℕ) : orientRamanujanSum n 0 = 0 := by
  simp [orientRamanujanSum_def]

/-- For positive even `n`, `s_n(n / 2) = 0`. -/
theorem orientRamanujanSum_div_two {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) :
    orientRamanujanSum n (n / 2) = 0 := by
  have hsub := orientRamanujanSum_sub hn (Nat.div_le_self n 2)
  have hhalf : n - n / 2 = n / 2 := by obtain ⟨k, rfl⟩ := h2; omega
  rw [hhalf] at hsub
  linarith

private lemma card_gSetModZMod {n d r : ℕ} :
    (gSetModZMod n d r).card = (gSetMod n d r).card := by
  rw [gSetModZMod_def, Finset.card_image_of_injOn]
  intro a ha b hb hab
  have hval := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt (mem_gSetMod.mp ha).2.1,
    ZMod.val_natCast_of_lt (mem_gSetMod.mp hb).2.1] at hval

/-- For `n > 0` divisible by `4`, `s_n(n / 4) = φ(n)`. -/
theorem orientRamanujanSum_div_four {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    orientRamanujanSum n (n / 4) = (n.totient : ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 4) (Nat.le_of_dvd hn h4)
  apply Complex.ofReal_injective
  rw [ofReal_orientRamanujanSum_eq_sum_primRoot]
  have hterm : ∀ a ∈ gSetMod n 1 1,
      (primRoot n ^ (a * (n / 4)) - (primRoot n ^ (a * (n / 4)))⁻¹) / Complex.I = 2 := by
    intro a ha
    have hmod : a % 4 = 1 := by simpa using (mem_gSetMod.mp ha).2.2.2
    have hpow : primRoot n ^ (a * (n / 4)) = Complex.I := by
      rw [mul_comm, pow_mul, primRoot_pow_div_four hn h4, show a = 4 * (a / 4) + 1 by omega,
        pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, pow_one]
    rw [hpow, Complex.inv_I]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have h2card : 2 * (gSetMod n 1 1).card = n.totient := by
    rw [← card_gSetModZMod]
    exact two_mul_card_of_isSkewSymmInUnitSet hn2 (isSkewSymmInUnitSet_gSetModZMod_one h4)
  have h2C : ((gSetMod n 1 1).card : ℂ) * 2 = (n.totient : ℂ) := by
    exact_mod_cast (mul_comm _ 2).trans h2card
  simpa using h2C

/-- For `n > 0` divisible by `4`, `s_n(3 * (n / 4)) = -φ(n)`. -/
theorem orientRamanujanSum_three_mul_div_four {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    orientRamanujanSum n (3 * (n / 4)) = -(n.totient : ℝ) := by
  have h3 : 3 * (n / 4) = n - n / 4 := by obtain ⟨k, rfl⟩ := h4; omega
  rw [h3, orientRamanujanSum_sub hn (Nat.div_le_self n 4), orientRamanujanSum_div_four hn h4]

end BasicProperties

/-! ### 3. Affine Unit-Set Translations in `ZMod n` -/

section AffineUnitImage

/-- The affine translation image `c + 2 G_{n/2}(1)` inside `ZMod n`. -/
def affineUnitImage (n c : ℕ) : Finset (ZMod n) :=
  (gSet (n / 2) 1).image (fun r ↦ ((c + 2 * r : ℕ) : ZMod n))

theorem affineUnitImage_def (n c : ℕ) :
    affineUnitImage n c = (gSet (n / 2) 1).image (fun r ↦ ((c + 2 * r : ℕ) : ZMod n)) := by
  unfold affineUnitImage; rfl

@[simp, grind =]
theorem mem_affineUnitImage {n c : ℕ} {x : ZMod n} :
    x ∈ affineUnitImage n c ↔ ∃ r ∈ gSet (n / 2) 1, ((c + 2 * r : ℕ) : ZMod n) = x := by
  rw [affineUnitImage_def, Finset.mem_image]

private lemma affineUnitImage_injOn {n : ℕ} [NeZero n] (h2 : 2 ∣ n) (c : ℕ) :
    Set.InjOn (fun r ↦ ((c + 2 * r : ℕ) : ZMod n)) (gSet (n / 2) 1 : Set ℕ) := by
  intro r₁ hr₁ r₂ hr₂ hab
  obtain ⟨k, rfl⟩ := h2
  have hr₁_lt : 2 * r₁ < 2 * k := by have := (mem_gSet.mp hr₁).2.1; omega
  have hr₂_lt : 2 * r₂ < 2 * k := by have := (mem_gSet.mp hr₂).2.1; omega
  dsimp only at hab
  rw [Nat.cast_add, Nat.cast_add] at hab
  have hval := congrArg ZMod.val (add_left_cancel hab)
  rw [ZMod.val_natCast_of_lt hr₁_lt, ZMod.val_natCast_of_lt hr₂_lt] at hval
  omega

private lemma totient_div_two_eq_half {n t m : ℕ} (hn : n = 2 ^ t * m) (hm : Odd m)
    (ht : 2 ≤ t) : (n / 2).totient = n.totient / 2 := by
  have h2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  have hn2 : n / 2 = 2 ^ (t - 1) * m := by
    rw [hn, two_pow_eq_two_mul (by omega), mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  rw [hn2, hn, Nat.totient_mul (h2m.pow_left (t - 1)), Nat.totient_mul (h2m.pow_left t),
    Nat.totient_prime_pow Nat.prime_two (by omega),
    Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp only [Nat.reduceSub, mul_one]
  rw [two_pow_eq_two_mul (t := t - 1) (by omega), mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

private lemma affineUnitImage_eq_gSetModZMod {n t m k s : ℕ} [NeZero n]
    (hn : n = 2 ^ t * m) (hm : Odd m) (ht : 2 ≤ t) (hk : Odd k)
    (hs : s = 1 ∨ s = 3) (hmod : (k * m + 2) % 4 = s) :
    affineUnitImage n (k * m) = gSetModZMod n 1 s := by
  have h4 : 4 ∣ n := ⟨2 ^ (t - 2) * m, by rw [hn, two_pow_eq_four_mul ht, mul_assoc]⟩
  have h2 : 2 ∣ n := dvd_trans ⟨2, rfl⟩ h4
  have hn2 : n / 2 = 2 ^ (t - 1) * m := by
    rw [hn, two_pow_eq_two_mul (by omega), mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have h2_n2 : 2 ∣ n / 2 :=
    ⟨2 ^ (t - 2) * m, by rw [hn2, two_pow_eq_two_mul (by omega), show t - 1 - 1 = t - 2 by omega,
      mul_assoc]⟩
  have hm_pos : 0 < m := by rcases hm with ⟨j, rfl⟩; omega
  have hn2_ge : 2 ≤ n / 2 := by
    have h2p : 2 ≤ 2 ^ (t - 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ t - 1 by omega)
    rw [hn2]
    exact le_trans h2p (Nat.le_mul_of_pos_right _ hm_pos)
  have hsub : affineUnitImage n (k * m) ⊆ gSetModZMod n 1 s := by
    intro x hx
    rcases mem_affineUnitImage.mp hx with ⟨r, hr, rfl⟩
    rw [mem_gSet] at hr
    rw [mem_gSetModZMod, mem_gSetMod, Nat.div_one, ZMod.val_natCast]
    have hr_odd : r % 2 = 1 := by
      by_contra hev
      have h2g : 2 ∣ Nat.gcd r (n / 2) :=
        Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) h2_n2
      rw [hr.2.2] at h2g
      omega
    have hxmod : (k * m + 2 * r) % n % 4 = s := by rw [Nat.mod_mod_of_dvd _ h4]; omega
    refine ⟨by omega, Nat.mod_lt _ (NeZero.pos n), ?_, hxmod⟩
    rw [← Nat.gcd_rec n (k * m + 2 * r), Nat.gcd_comm, hn]
    have hcop_2t : Nat.Coprime (k * m + 2 * r) (2 ^ t) := by
      have hodd : Odd (k * m + 2 * r) := by
        rcases hk.mul hm with ⟨j, hj⟩
        exact ⟨j + r, by omega⟩
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).symm.pow_right t
    have hcop_m : Nat.Coprime (k * m + 2 * r) m := by
      rw [Nat.Coprime, add_comm, Nat.gcd_add_mul_right_left]
      have hcop2m : Nat.Coprime 2 m :=
        Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
      have hm_dvd : m ∣ n / 2 := ⟨2 ^ (t - 1), by rw [hn2, mul_comm]⟩
      have hcoprm : Nat.Coprime r m :=
        (Nat.coprime_iff_gcd_eq_one.mpr hr.2.2).coprime_dvd_right hm_dvd
      exact (hcop2m.mul_left hcoprm).gcd_eq_one
    exact (hcop_2t.mul_right hcop_m).gcd_eq_one
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [affineUnitImage_def, Finset.card_image_of_injOn (affineUnitImage_injOn h2 (k * m)),
    card_gSet_one hn2_ge, totient_div_two_eq_half hn hm ht, card_gSetModZMod]
  have h41 : 4 * 1 ∣ n := by simpa using h4
  rcases hs with rfl | rfl
  · rw [card_gSetMod_one h41 (NeZero.pos n), Nat.div_one]
  · rw [card_gSetMod_three h41 (NeZero.pos n), Nat.div_one]

/-- For `n = 2^t * m` with `m` odd and `t ≥ 2`, `G_n^1(1)` equals `3m + 2 G_{n/2}(1)` if
`m ≡ 1 (mod 4)` and `m + 2 G_{n/2}(1)` if `m ≡ 3 (mod 4)`. -/
theorem gSetModZMod_one_eq_affine {n t m : ℕ} [NeZero n] (hn : n = 2 ^ t * m)
    (hm : Odd m) (ht : 2 ≤ t) :
    gSetModZMod n 1 1 =
      if m % 4 = 1 then affineUnitImage n (3 * m) else affineUnitImage n m := by
  have hm_odd : m % 2 = 1 := Nat.odd_iff.mp hm
  split_ifs with hm1
  · exact (affineUnitImage_eq_gSetModZMod hn hm ht (by decide) (Or.inl rfl) (by omega)).symm
  · have h := affineUnitImage_eq_gSetModZMod (k := 1) hn hm ht (by decide) (Or.inl rfl) (by omega)
    simpa only [one_mul] using h.symm

/-- For `n = 2^t * m` with `m` odd and `t ≥ 2`, `G_n^3(1)` equals `m + 2 G_{n/2}(1)` if
`m ≡ 1 (mod 4)` and `3m + 2 G_{n/2}(1)` if `m ≡ 3 (mod 4)`. -/
theorem gSetModZMod_three_eq_affine {n t m : ℕ} [NeZero n] (hn : n = 2 ^ t * m)
    (hm : Odd m) (ht : 2 ≤ t) :
    gSetModZMod n 1 3 =
      if m % 4 = 1 then affineUnitImage n m else affineUnitImage n (3 * m) := by
  have hm_odd : m % 2 = 1 := Nat.odd_iff.mp hm
  split_ifs with hm1
  · have h := affineUnitImage_eq_gSetModZMod (k := 1) hn hm ht (by decide) (Or.inr rfl) (by omega)
    simpa only [one_mul] using h.symm
  · exact (affineUnitImage_eq_gSetModZMod hn hm ht (by decide) (Or.inr rfl) (by omega)).symm

/-- For `n = 2^t * m` with `m` odd and `t ≥ 2`,
`G_n(1) = (m + 2 G_{n/2}(1)) ∪ (3m + 2 G_{n/2}(1))`. -/
theorem gSetZMod_one_eq_affine_union {n t m : ℕ} [NeZero n] (hn : n = 2 ^ t * m)
    (hm : Odd m) (ht : 2 ≤ t) :
    gSetZMod n 1 = affineUnitImage n m ∪ affineUnitImage n (3 * m) := by
  have h4 : 4 ∣ n := ⟨2 ^ (t - 2) * m, by rw [hn, two_pow_eq_four_mul ht, mul_assoc]⟩
  rw [gSetZMod_one_eq_mod_union h4, gSetModZMod_one_eq_affine hn hm ht,
    gSetModZMod_three_eq_affine hn hm ht]
  split_ifs
  · exact Finset.union_comm _ _
  · rfl

end AffineUnitImage

/-! ### 4. Reduction of `s_n(q)` to `c_{n/2}(q)` -/

section ReductionToRamanujanSum

private lemma orientRamanujanSum_eq_two_sin_mul_of_affine {n c : ℕ} [NeZero n]
    (h2 : 2 ∣ n) (hn2 : 2 ≤ n / 2) (hset : gSetModZMod n 1 1 = affineUnitImage n c) (q : ℕ) :
    orientRamanujanSum n q =
      2 * Real.sin (2 * Real.pi * (c : ℝ) * (q : ℝ) / (n : ℝ)) *
        (Nat.ramanujanSum (n / 2) q : ℝ) := by
  have hn : 0 < n := NeZero.pos n
  apply Complex.ofReal_injective
  rw [orientRamanujanSum_eq_sineSum, hset, ofReal_sineSum_eq_sum_primRoot, affineUnitImage_def,
    Finset.sum_image (affineUnitImage_injOn h2 c)]
  have hterm : ∀ r ∈ gSet (n / 2) 1,
      (primRoot n ^ ((((c + 2 * r : ℕ) : ZMod n).val) * q) -
        (primRoot n ^ ((((c + 2 * r : ℕ) : ZMod n).val) * q))⁻¹) / Complex.I =
      (primRoot n ^ (c * q) * primRoot (n / 2) ^ (r * q) -
        (primRoot n ^ (c * q))⁻¹ * (primRoot (n / 2) ^ (r * q))⁻¹) / Complex.I := by
    intro r _
    have hmod : (((c + 2 * r : ℕ) : ZMod n).val) * q ≡ (c + 2 * r) * q [MOD n] := by
      rw [ZMod.val_natCast]
      exact (Nat.mod_modEq (c + 2 * r) n).mul_right q
    rw [primRoot_pow_eq_of_modEq hn hmod]
    have hsplit : primRoot n ^ ((c + 2 * r) * q) =
        primRoot n ^ (c * q) * primRoot (n / 2) ^ (r * q) := by
      rw [add_mul, pow_add, mul_assoc]
      congr 1
      rw [pow_mul, primRoot_pow_mul_div hn h2]
    rw [hsplit, mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hpos_sum : ∑ r ∈ gSet (n / 2) 1, primRoot (n / 2) ^ (r * q) =
      (Nat.ramanujanSum (n / 2) q : ℂ) := (ramanujanSum_eq_sum_primRoot hn2 q).symm
  have hinv_sum : ∑ r ∈ gSet (n / 2) 1, (primRoot (n / 2) ^ (r * q))⁻¹ =
      (Nat.ramanujanSum (n / 2) q : ℂ) := by
    calc ∑ r ∈ gSet (n / 2) 1, (primRoot (n / 2) ^ (r * q))⁻¹
        = ∑ r ∈ gSet (n / 2) 1, starRingEnd ℂ (primRoot (n / 2) ^ (r * q)) :=
          Finset.sum_congr rfl fun r _ ↦ (conj_primRoot_pow (n / 2) (r * q)).symm
      _ = starRingEnd ℂ (∑ r ∈ gSet (n / 2) 1, primRoot (n / 2) ^ (r * q)) :=
          (map_sum (starRingEnd ℂ) _ _).symm
      _ = starRingEnd ℂ (Nat.ramanujanSum (n / 2) q : ℂ) := by rw [hpos_sum]
      _ = (Nat.ramanujanSum (n / 2) q : ℂ) := by simp
  rw [hpos_sum, hinv_sum, Complex.ofReal_mul, two_mul_sin_eq_primRoot_div_I]
  push_cast
  ring

/-- Reduction of `s_n(q)` to the ordinary Ramanujan sum `c_{n/2}(q)`: for `n = 2^t * m` with `m`
odd and `t ≥ 2`, `s_n(q)` equals `2 sin(3π q / 2^{t-1}) c_{n/2}(q)` if `m ≡ 1 (mod 4)` and
`2 sin(π q / 2^{t-1}) c_{n/2}(q)` if `m ≡ 3 (mod 4)`. -/
theorem orientRamanujanSum_two_pow_mul_odd {n t m : ℕ} (hn : n = 2 ^ t * m)
    (hm : Odd m) (ht : 2 ≤ t) (q : ℕ) :
    orientRamanujanSum n q =
      if m % 4 = 1 then
        2 * Real.sin (3 * Real.pi * (q : ℝ) / (2 ^ (t - 1) : ℝ)) *
          (Nat.ramanujanSum (n / 2) q : ℝ)
      else
        2 * Real.sin (Real.pi * (q : ℝ) / (2 ^ (t - 1) : ℝ)) *
          (Nat.ramanujanSum (n / 2) q : ℝ) := by
  have hm_pos : 0 < m := by rcases hm with ⟨j, rfl⟩; omega
  have hpow1 : 2 ^ t = 2 * 2 ^ (t - 1) := two_pow_eq_two_mul (by omega)
  have hn_pos : 0 < n := by rw [hn]; exact Nat.mul_pos (by positivity) hm_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have h2 : 2 ∣ n := ⟨2 ^ (t - 1) * m, by rw [hn, hpow1, mul_assoc]⟩
  have hn2_ge : 2 ≤ n / 2 := by
    have hn2_eq : n / 2 = 2 ^ (t - 1) * m := by
      rw [hn, hpow1, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have h2p : 2 ≤ 2 ^ (t - 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ t - 1 by omega)
    rw [hn2_eq]
    exact le_trans h2p (Nat.le_mul_of_pos_right _ hm_pos)
  have hset := gSetModZMod_one_eq_affine hn hm ht
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have h2R : (2 ^ (t - 1) : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) = 2 * (2 ^ (t - 1) : ℝ) * (m : ℝ) := by rw [hn, hpow1]; push_cast; ring
  split_ifs with hm1
  · rw [ite_eq_left hm1] at hset
    rw [orientRamanujanSum_eq_two_sin_mul_of_affine h2 hn2_ge hset q]
    congr 2; rw [hnR]; push_cast; field_simp [hmR, h2R]
  · rw [ite_eq_right hm1] at hset
    rw [orientRamanujanSum_eq_two_sin_mul_of_affine h2 hn2_ge hset q]
    congr 2; rw [hnR]; field_simp [hmR, h2R]

end ReductionToRamanujanSum

/-! ### 5. Explicit Evaluation of `s_{2^k}(t)` -/

section PowerOfTwoEvaluation

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma gSetMod_two_pow_one {k : ℕ} (hk : 2 ≤ k) :
    gSetMod (2 ^ k) 1 1 = (Finset.range (2 ^ (k - 2))).image (fun m ↦ 4 * m + 1) := by
  have hpow4 : 2 ^ k = 4 * 2 ^ (k - 2) := two_pow_eq_four_mul hk
  ext a
  simp only [mem_gSetMod, Nat.div_one, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, halt, _, hmod⟩
    exact ⟨a / 4, by omega, by omega⟩
  · rintro ⟨m, hm, rfl⟩
    have hodd : Odd (4 * m + 1) := ⟨2 * m, by omega⟩
    have hcop : Nat.Coprime (4 * m + 1) (2 ^ k) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).symm.pow_right k
    exact ⟨by omega, by omega, hcop.gcd_eq_one, by omega⟩

private lemma ofReal_orientRamanujanSum_two_pow_eq_geom {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    (orientRamanujanSum (2 ^ k) t : ℂ) =
      (primRoot (2 ^ k) ^ t / Complex.I) *
        ∑ j ∈ Finset.range (2 ^ (k - 1)), (-primRoot (2 ^ k) ^ (2 * t)) ^ j := by
  set M := 2 ^ (k - 2)
  have hn_pos : 0 < 2 ^ k := by positivity
  have hpow4 : 2 ^ k = 4 * M := two_pow_eq_four_mul hk
  have hpow2 : 2 ^ (k - 1) = 2 * M := by
    rw [two_pow_eq_two_mul (by omega), show k - 1 - 1 = k - 2 by omega]
  rw [ofReal_orientRamanujanSum_eq_sum_primRoot, gSetMod_two_pow_one hk,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), ← Finset.sum_div, Finset.sum_sub_distrib]
  have hinv_eq :
      ∑ m ∈ Finset.range M, (primRoot (2 ^ k) ^ ((4 * m + 1) * t))⁻¹ =
        ∑ m ∈ Finset.range M, primRoot (2 ^ k) ^ ((4 * m + 3) * t) := by
    rw [← Finset.sum_range_reflect (fun m ↦ primRoot (2 ^ k) ^ ((4 * m + 3) * t)) M]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < M := Finset.mem_range.mp hm
    have hidx : 4 * (M - 1 - m) + 3 = 2 ^ k - (4 * m + 1) := by omega
    symm
    rw [hidx, pow_mul, primRoot_pow_sub_eq_inv hn_pos (by omega), inv_pow, ← pow_mul]
  rw [hinv_eq, ← Finset.sum_sub_distrib, hpow2, sum_range_two_mul]
  have hgeom :
      ∑ m ∈ Finset.range M,
          ((-primRoot (2 ^ k) ^ (2 * t)) ^ (2 * m) +
            (-primRoot (2 ^ k) ^ (2 * t)) ^ (2 * m + 1)) * primRoot (2 ^ k) ^ t =
        ∑ m ∈ Finset.range M,
          (primRoot (2 ^ k) ^ ((4 * m + 1) * t) - primRoot (2 ^ k) ^ ((4 * m + 3) * t)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [neg_pow, Even.neg_one_pow ⟨m, by omega⟩, one_mul, neg_pow,
      Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul, ← pow_mul, ← pow_mul, add_mul, neg_mul,
      ← pow_add, ← pow_add]
    rw [show 2 * t * (2 * m) + t = (4 * m + 1) * t by ring,
      show 2 * t * (2 * m + 1) + t = (4 * m + 3) * t by ring, sub_eq_add_neg]
  rw [← hgeom, ← Finset.sum_mul]
  ring

/-- Explicit evaluation of `s_{2^k}(t)` for `k ≥ 2`: it equals `2^{k-1}` when
`t ≡ 2^{k-2} (mod 2^k)`, `-2^{k-1}` when `t ≡ 3 · 2^{k-2} (mod 2^k)`, and `0` otherwise. -/
theorem orientRamanujanSum_two_pow {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    orientRamanujanSum (2 ^ k) t =
      if t % 2 ^ k = 2 ^ (k - 2) then (2 ^ (k - 1) : ℝ)
      else if t % 2 ^ k = 3 * 2 ^ (k - 2) then -(2 ^ (k - 1) : ℝ)
      else 0 := by
  have hn_pos : 0 < 2 ^ k := by positivity
  have hpow4 : 2 ^ k = 4 * 2 ^ (k - 2) := two_pow_eq_four_mul hk
  have hpow2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [two_pow_eq_two_mul (by omega), show k - 1 - 1 = k - 2 by omega]
  have h4 : 4 ∣ 2 ^ k := ⟨2 ^ (k - 2), hpow4⟩
  have hdiv4 : 2 ^ k / 4 = 2 ^ (k - 2) := by rw [hpow4, Nat.mul_div_cancel_left _ (by decide)]
  have htot : (2 ^ k).totient = 2 ^ (k - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
  have hM_pos : 0 < 2 ^ (k - 2) := by positivity
  split_ifs with h1 h3
  · have hmod : t ≡ 2 ^ k / 4 [MOD 2 ^ k] := by
      rw [Nat.ModEq, h1, hdiv4, Nat.mod_eq_of_lt (by omega)]
    rw [orientRamanujanSum_eq_of_modEq hn_pos hmod, orientRamanujanSum_div_four hn_pos h4, htot]
    norm_cast
  · have hmod : t ≡ 3 * (2 ^ k / 4) [MOD 2 ^ k] := by
      rw [Nat.ModEq, h3, hdiv4, Nat.mod_eq_of_lt (by omega)]
    rw [orientRamanujanSum_eq_of_modEq hn_pos hmod,
      orientRamanujanSum_three_mul_div_four hn_pos h4, htot]
    norm_cast
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ofReal_orientRamanujanSum_two_pow_eq_geom hk t]
    set r : ℂ := -primRoot (2 ^ k) ^ (2 * t)
    have hr_ne : r ≠ 1 := by
      intro hr1
      set u := t % 2 ^ k
      have hneg1 : primRoot (2 ^ k) ^ (2 * u) = -1 := by
        rw [primRoot_pow_eq_of_modEq hn_pos ((Nat.mod_modEq t (2 ^ k)).mul_left 2)]
        linear_combination -hr1
      have hsq : primRoot (2 ^ k) ^ (4 * u) = 1 := by
        rw [show 4 * u = (2 * u) * 2 by ring, pow_mul, hneg1]; norm_num
      have hdvdM : 2 ^ (k - 2) ∣ u := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp
        (hpow4 ▸ (primRoot_pow_eq_one_iff hn_pos (4 * u)).mp hsq)
      have hndvd2M : ¬ (2 ^ (k - 1) ∣ u) := fun h2Md ↦ by
        have h2d : 2 ^ k ∣ 2 * u := by
          rw [two_pow_eq_two_mul (t := k) (by omega)]; exact Nat.mul_dvd_mul_left 2 h2Md
        have h1eq := (primRoot_pow_eq_one_iff hn_pos (2 * u)).mpr h2d
        rw [hneg1] at h1eq; norm_num at h1eq
      obtain ⟨c, hc⟩ := hdvdM
      have hc_lt : c < 4 := by
        have hlt : u < 4 * 2 ^ (k - 2) := hpow4 ▸ Nat.mod_lt t hn_pos
        rw [hc] at hlt; nlinarith
      have hc_odd : ¬ (2 ∣ c) := fun ⟨d, hd⟩ ↦ hndvd2M ⟨d, by rw [hc, hd, hpow2]; ring⟩
      interval_cases c
      · exact hc_odd (dvd_zero 2)
      · exact h1 (by simpa [u] using hc)
      · exact hc_odd (dvd_refl 2)
      · exact h3 (by rw [hc, mul_comm])
    have hr_pow : r ^ (2 ^ (k - 1)) = 1 := by
      rw [neg_pow, Even.neg_one_pow ⟨2 ^ (k - 2), by omega⟩, one_mul, ← pow_mul,
        show 2 * t * 2 ^ (k - 1) = 2 ^ k * t by rw [two_pow_eq_two_mul (t := k) (by omega)]; ring,
        pow_mul, primRoot_pow_self hn_pos, one_pow]
    have hgeom : (∑ j ∈ Finset.range (2 ^ (k - 1)), r ^ j) * (r - 1) = 0 := by
      rw [geom_sum_mul, hr_pow, sub_self]
    rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne), mul_zero]

end PowerOfTwoEvaluation

end Papers.arxiv_2106_01261
