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

/-!
# Sufficient Integrality Condition for Oriented and Mixed Circulant Graphs

Arithmetic divisor-set partitions and cyclotomic root-of-unity integrality theorems for
$n \equiv 0 \pmod 4$, formalizing the arithmetic and algebraic core of Section 3 of Monu Kadyan
and Bikash Bhattacharjya, *Integral mixed circulant graphs* (`arXiv:2106.01261`):

1. **Mod-4 partitions of multiples** (`mSetMod`): disjointness of $M_n^{r_1}(d)$ and
   $M_n^{r_2}(d)$, partition of $M_n^1(d) \cup M_n^3(d)$ into $G_n(hd)$, partition of $M_n^2(d)$
   into $G_n(2hd)$, and $M_n^0(d) = M_n(4d) \cup \{0\}$.
2. **Even-residue integrality**: $\sum_{q \in M_n^r(d)} x^q \in \mathbb{Z}$ for $r \in \{0, 2\}$
   and $x^n = 1$, via exponential Ramanujan sums.
3. **Signed odd-residue integrality**:
   $i \sum_{q \in M_n^1(d)} x^q - i \sum_{q \in M_n^3(d)} x^q \in \mathbb{Z}$ for $x^n = 1$, via
   the telescoping factorization of $x^n - 1$ by $x^d - i$.
4. **Mod-4 gcd-fiber refinement** (`gSetMod`): $G_n(d) = G_n^1(d) \cup G_n^3(d)$, refinement of
   $M_n^1(d)$ and $M_n^3(d)$ into disjoint unions over $D_g^1$ and $D_g^3$, and disjointness API.
5. **Mod-4 gcd-fiber integrality**:
   $\sum_{q \in G_n^1(d)} i x^q - \sum_{q \in G_n^3(d)} i x^q \in \mathbb{Z}$ for $4 \mid n$,
   $d \mid n/4$, and $x^n = 1$, by strong induction on $g = n / (4d)$.

## Main declarations

- `Papers.arxiv_2106_01261.disjoint_mSetMod_of_ne`,
  `Papers.arxiv_2106_01261.mSetMod_one_union_three`,
  `Papers.arxiv_2106_01261.mSetMod_two_eq_biUnion`,
  `Papers.arxiv_2106_01261.mSetMod_zero_eq_insert`
- `Papers.arxiv_2106_01261.pairwiseDisjoint_gSet_mul_set`,
  `Papers.arxiv_2106_01261.pairwiseDisjoint_gSet_two_mul`
- `Papers.arxiv_2106_01261.sum_mSetMod_zero_mem_range_intCast`,
  `Papers.arxiv_2106_01261.sum_mSetMod_two_mem_range_intCast`
- `Papers.arxiv_2106_01261.I_mul_sum_mSetMod_one_sub_three_mem_range_intCast`
- `Papers.arxiv_2106_01261.disjoint_gSetMod_of_ne_divisor`,
  `Papers.arxiv_2106_01261.disjoint_gSetMod_one_three`,
  `Papers.arxiv_2106_01261.pairwiseDisjoint_gSetMod_mul`,
  `Papers.arxiv_2106_01261.disjoint_biUnion_gSetMod_one_three`,
  `Papers.arxiv_2106_01261.gSet_eq_gSetMod_one_union_three`,
  `Papers.arxiv_2106_01261.mSetMod_one_eq_biUnion_gSetMod`,
  `Papers.arxiv_2106_01261.mSetMod_three_eq_biUnion_gSetMod`
- `Papers.arxiv_2106_01261.I_mul_sum_gSetMod_one_sub_three_mem_range_intCast`

## Source correspondence

- `Mixed_circulant_20May.tex` (Section 3, `arXiv:2106.01261`):
  - `\label{iocg1}`: `mSetMod_one_union_three`, `mSetMod_two_eq_biUnion`,
    `mSetMod_zero_eq_insert`.
  - `\label{iocg2}`: `sum_mSetMod_zero_mem_range_intCast`, `sum_mSetMod_two_mem_range_intCast`.
  - `\label{iocg3}`: `I_mul_sum_mSetMod_one_sub_three_mem_range_intCast`.
  - `\label{iocg4}`: `disjoint_gSetMod_one_three`, `gSet_eq_gSetMod_one_union_three`,
    `mSetMod_one_eq_biUnion_gSetMod`, `mSetMod_three_eq_biUnion_gSetMod`,
    `pairwiseDisjoint_gSetMod_mul`, `disjoint_biUnion_gSetMod_one_three`.
  - `\label{iocg5}`: `I_mul_sum_gSetMod_one_sub_three_mem_range_intCast`.

## Formalization Notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2106_01261

open scoped BigOperators

/-! ### 1. Mod-4 Partitions of Multiples -/

section ModFourPartitions

private lemma odd_of_dvd_odd {a b : ℕ} (hab : a ∣ b) (hb : Odd b) : Odd a := by
  rw [Nat.odd_iff] at hb ⊢
  by_contra h
  have : 2 ∣ b := dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) hab
  omega

private lemma gcd_mul_two_of_odd {k g : ℕ} (hk : Odd k) : Nat.gcd k (2 * g) = Nat.gcd k g := by
  rw [Nat.gcd_comm k (2 * g), (Nat.coprime_two_right.mpr hk).symm.gcd_mul_left_cancel g,
    Nat.gcd_comm]

private lemma gcd_mul_four_of_odd {k g : ℕ} (hk : Odd k) : Nat.gcd k (4 * g) = Nat.gcd k g := by
  have hcop : Nat.Coprime 4 k := ((Nat.coprime_two_right.mpr hk).pow_right 2).symm
  rw [Nat.gcd_comm k (4 * g), hcop.gcd_mul_left_cancel g, Nat.gcd_comm]

private lemma odd_of_gcd_even_eq_one {x m : ℕ} (h2 : 2 ∣ m) (hgcd : Nat.gcd x m = 1) : Odd x := by
  rw [Nat.odd_iff]
  by_contra h
  have : 2 ∣ 1 := hgcd ▸ Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) h2
  omega

/-- Distinct mod-4 residue classes `M_n^{r₁}(d)` and `M_n^{r₂}(d)` are disjoint. -/
theorem disjoint_mSetMod_of_ne {n d r₁ r₂ : ℕ} (h : r₁ ≠ r₂) :
    Disjoint (mSetMod n d r₁) (mSetMod n d r₂) :=
  Finset.disjoint_left.mpr fun _ hm₁ hm₂ ↦
    h ((mem_mSetMod.mp hm₁).2.2.symm.trans (mem_mSetMod.mp hm₂).2.2)

/-- For `d > 0`, the gcd fibers `G_n(h * d)` are pairwise disjoint as `h` varies over any set. -/
theorem pairwiseDisjoint_gSet_mul_set {n d : ℕ} (hd : 0 < d) (S : Set ℕ) :
    S.PairwiseDisjoint (fun h ↦ gSet n (h * d)) := fun _ _ _ _ hne ↦
  disjoint_gSet fun heq ↦ hne (Nat.eq_of_mul_eq_mul_right hd heq)

/-- For `d > 0`, the gcd fibers `G_n(2 * h * d)` are pairwise disjoint as `h` varies over any
set. -/
theorem pairwiseDisjoint_gSet_two_mul {n d : ℕ} (hd : 0 < d) (S : Set ℕ) :
    S.PairwiseDisjoint (fun h ↦ gSet n (2 * h * d)) := fun _ _ _ _ hne ↦
  disjoint_gSet fun heq ↦ hne (Nat.eq_of_mul_eq_mul_right (show 0 < 2 * d by omega) (by linarith))

/-- For `n = 4 * d * g` with `d, g > 0`, the odd-multiple sets `M_n^1(d)` and `M_n^3(d)` partition
as the union of `G_n(h * d)` over all odd divisors `h ∈ D_g`. -/
theorem mSetMod_one_union_three {n d g : ℕ} (hn : n = 4 * d * g) (hd : 0 < d) (hg : 0 < g) :
    mSetMod n d 1 ∪ mSetMod n d 3 = (oddDivisors g).biUnion (fun h ↦ gSet n (h * d)) := by
  ext m
  simp only [Finset.mem_union, mem_mSetMod, Finset.mem_biUnion, mem_oddDivisors, mem_gSet]
  constructor
  · intro hm
    have hlt : m < n := hm.elim (·.1) (·.1)
    obtain ⟨k, rfl⟩ : d ∣ m := hm.elim (·.2.1) (·.2.1)
    have hmod : k % 4 = 1 ∨ k % 4 = 3 := by
      simpa [Nat.mul_div_cancel_left k hd] using
        hm.elim (fun h ↦ Or.inl h.2.2) (fun h ↦ Or.inr h.2.2)
    have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    refine ⟨Nat.gcd k g, ⟨Nat.gcd_dvd_right k g, hg.ne',
      odd_of_dvd_odd (Nat.gcd_dvd_left k g) hk_odd⟩, Nat.mul_pos hd (by omega), hlt, ?_⟩
    rw [show n = d * (4 * g) by rw [hn]; ring, Nat.gcd_mul_left, gcd_mul_four_of_odd hk_odd,
      mul_comm]
  · rintro ⟨h, ⟨⟨g', hg'⟩, _, hh_odd⟩, _, hmn, hgcd⟩
    obtain ⟨x₀, rfl⟩ : h * d ∣ m := hgcd ▸ Nat.gcd_dvd_left m n
    have hh0 : 0 < h := by obtain ⟨t, rfl⟩ := hh_odd; omega
    rw [show n = (h * d) * (4 * g') by rw [hn, hg']; ring, Nat.gcd_mul_left] at hgcd
    have hx₀_odd : Odd x₀ := odd_of_gcd_even_eq_one (m := 4 * g') ⟨2 * g', by ring⟩
      (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hh0 hd) (by simpa using hgcd))
    have hdiv : h * d * x₀ / d = h * x₀ := by
      rw [show h * d * x₀ = d * (h * x₀) by ring, Nat.mul_div_cancel_left _ hd]
    have hprod_odd : (h * x₀) % 2 = 1 := Nat.odd_iff.mp (hh_odd.mul hx₀_odd)
    rcases (show (h * x₀) % 4 = 1 ∨ (h * x₀) % 4 = 3 by omega) with h1 | h3
    · exact Or.inl ⟨hmn, ⟨h * x₀, by ring⟩, hdiv ▸ h1⟩
    · exact Or.inr ⟨hmn, ⟨h * x₀, by ring⟩, hdiv ▸ h3⟩

/-- For `n = 4 * d * g` with `d, g > 0`, the residue set `M_n^2(d)` equals the union of
`G_n(2 * h * d)` over all odd divisors `h ∈ D_g`. -/
theorem mSetMod_two_eq_biUnion {n d g : ℕ} (hn : n = 4 * d * g) (hd : 0 < d) (hg : 0 < g) :
    mSetMod n d 2 = (oddDivisors g).biUnion (fun h ↦ gSet n (2 * h * d)) := by
  ext m
  simp only [mem_mSetMod, Finset.mem_biUnion, mem_oddDivisors, mem_gSet]
  constructor
  · rintro ⟨hmn, ⟨k, rfl⟩, hmod⟩
    rw [Nat.mul_div_cancel_left k hd] at hmod
    have hk_eq : k = 2 * (k / 2) := by omega
    have hk'_odd : Odd (k / 2) := Nat.odd_iff.mpr (by omega)
    refine ⟨Nat.gcd (k / 2) g, ⟨Nat.gcd_dvd_right _ g, hg.ne',
      odd_of_dvd_odd (Nat.gcd_dvd_left _ g) hk'_odd⟩, Nat.mul_pos hd (by omega), hmn, ?_⟩
    have hm_eq : d * k = (2 * d) * (k / 2) := by
      calc d * k = d * (2 * (k / 2)) := by rw [← hk_eq]
        _ = (2 * d) * (k / 2) := by ring
    rw [hm_eq, show n = (2 * d) * (2 * g) by rw [hn]; ring, Nat.gcd_mul_left,
      gcd_mul_two_of_odd hk'_odd]
    ring
  · rintro ⟨h, ⟨⟨g', hg'⟩, _, hh_odd⟩, _, hmn, hgcd⟩
    obtain ⟨x₀, rfl⟩ : 2 * h * d ∣ m := hgcd ▸ Nat.gcd_dvd_left m n
    have hh0 : 0 < h := by obtain ⟨t, rfl⟩ := hh_odd; omega
    rw [show n = (2 * h * d) * (2 * g') by rw [hn, hg']; ring, Nat.gcd_mul_left] at hgcd
    have hx₀_odd : Odd x₀ := odd_of_gcd_even_eq_one (dvd_mul_right 2 g')
      (Nat.eq_of_mul_eq_mul_left (show 0 < 2 * h * d by positivity) (by simpa using hgcd))
    have hdiv : 2 * h * d * x₀ / d = 2 * (h * x₀) := by
      rw [show 2 * h * d * x₀ = d * (2 * (h * x₀)) by ring, Nat.mul_div_cancel_left _ hd]
    have hprod_odd : (h * x₀) % 2 = 1 := Nat.odd_iff.mp (hh_odd.mul hx₀_odd)
    exact ⟨hmn, ⟨2 * h * x₀, by ring⟩, by rw [hdiv]; omega⟩

/-- For `n = 4 * d * g` with `d, g > 0`, the zero-residue set `M_n^0(d)` equals
`{0} ∪ M_n(4 * d)`. -/
theorem mSetMod_zero_eq_insert {n d g : ℕ} (hn : n = 4 * d * g) (hd : 0 < d) (hg : 0 < g) :
    mSetMod n d 0 = insert 0 (mSet n (4 * d)) := by
  have hn0 : 0 < n := by rw [hn]; positivity
  ext m
  simp only [mem_mSetMod, Finset.mem_insert, mem_mSet]
  constructor
  · rintro ⟨hmn, ⟨k, rfl⟩, hmod⟩
    rcases Nat.eq_zero_or_pos (d * k) with h0 | hm0
    · exact Or.inl h0
    · rw [Nat.mul_div_cancel_left k hd] at hmod
      obtain ⟨α, rfl⟩ : 4 ∣ k := Nat.dvd_iff_mod_eq_zero.mpr hmod
      exact Or.inr ⟨hm0, hmn, ⟨α, by ring⟩⟩
  · rintro (rfl | ⟨_, hmn, ⟨α, rfl⟩⟩)
    · exact ⟨hn0, dvd_zero d, by simp⟩
    · have hdiv : 4 * d * α / d = 4 * α := by
        rw [show 4 * d * α = d * (4 * α) by ring, Nat.mul_div_cancel_left _ hd]
      exact ⟨hmn, ⟨4 * α, by ring⟩, by rw [hdiv]; omega⟩

end ModFourPartitions

/-! ### 2. Integrality of Even-Residue Root-of-Unity Sums -/

section EvenResidueIntegrality

private lemma mSet_eq_biUnion_gSet {n a b : ℕ} (hn : n = a * b) (hb : 0 < b) :
    mSet n a = b.divisors.biUnion (fun h ↦ gSet n (h * a)) := by
  ext m
  simp only [mem_mSet, Finset.mem_biUnion, Nat.mem_divisors, mem_gSet]
  constructor
  · rintro ⟨hm0, hmn, ⟨k, rfl⟩⟩
    exact ⟨Nat.gcd k b, ⟨Nat.gcd_dvd_right k b, hb.ne'⟩, hm0, hmn,
      by rw [hn, Nat.gcd_mul_left, mul_comm]⟩
  · rintro ⟨h, _, hm0, hmn, hgcd⟩
    exact ⟨hm0, hmn, dvd_trans (dvd_mul_left a h) (hgcd ▸ Nat.gcd_dvd_left m n)⟩

private lemma sum_gSet_pow_int {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) {x : ℂ} (hx : x ^ n = 1) :
    (∑ q ∈ gSet n d, x ^ q) ∈ (Int.castRingHom ℂ).range := by
  rcases eq_or_lt_of_le (Nat.le_of_dvd hn hd) with rfl | hdn
  · simp [gSet_self]
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hm2 : 2 ≤ n / d := by
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    by_contra h
    have hle : d * (n / d) ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
    omega
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r, _, hr⟩ := (isPrimitiveRoot_primRoot hn.ne').eq_pow_of_pow_eq_one hx
  have hsum : ∑ q ∈ gSet n d, x ^ q = Complex.ramanujanExpSum (n / d) r := by
    rw [gSet_eq_image_mul hd hd0,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd0 h),
      gSet_one_eq_Icc_filter hm2, Complex.ramanujanExpSum_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hr, primRoot_def, ← pow_mul, mul_comm r (d * a)]
    conv_lhs => rw [(Nat.div_div_self hd hn.ne').symm]
    exact Complex.exp_two_pi_I_div_pow_mul_div hn (Nat.div_dvd_of_dvd hd) a r
  rw [hsum]
  exact Complex.ramanujanExpSum_mem_range_intCast (n / d) r

/-- For `n = 4 * d * g` (`d, g > 0`) and any complex `n`-th root of unity `x`, the sum
`∑ q ∈ M_n^0(d), x ^ q` is an integer. -/
theorem sum_mSetMod_zero_mem_range_intCast {n d g : ℕ} (hn : n = 4 * d * g) (hd : 0 < d)
    (hg : 0 < g) {x : ℂ} (hx : x ^ n = 1) :
    (∑ q ∈ mSetMod n d 0, x ^ q) ∈ (Int.castRingHom ℂ).range := by
  have hn0 : 0 < n := by rw [hn]; positivity
  have h0_notMem : 0 ∉ mSet n (4 * d) := by simp [mem_mSet]
  rw [mSetMod_zero_eq_insert hn hd hg, Finset.sum_insert h0_notMem, pow_zero,
    mSet_eq_biUnion_gSet hn hg,
    Finset.sum_biUnion (pairwiseDisjoint_gSet_mul_set (by omega) (g.divisors : Set ℕ))]
  refine Subring.add_mem _ (Subring.one_mem _) (Subring.sum_mem _ fun h hh ↦ ?_)
  obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp hh).1
  exact sum_gSet_pow_int hn0 ⟨k, by rw [hn, hk]; ring⟩ hx

/-- For `n = 4 * d * g` (`d, g > 0`) and any complex `n`-th root of unity `x`, the sum
`∑ q ∈ M_n^2(d), x ^ q` is an integer. -/
theorem sum_mSetMod_two_mem_range_intCast {n d g : ℕ} (hn : n = 4 * d * g) (hd : 0 < d)
    (hg : 0 < g) {x : ℂ} (hx : x ^ n = 1) :
    (∑ q ∈ mSetMod n d 2, x ^ q) ∈ (Int.castRingHom ℂ).range := by
  have hn0 : 0 < n := by rw [hn]; positivity
  rw [mSetMod_two_eq_biUnion hn hd hg,
    Finset.sum_biUnion (pairwiseDisjoint_gSet_two_mul hd (oddDivisors g : Set ℕ))]
  refine Subring.sum_mem _ fun h hh ↦ ?_
  obtain ⟨k, hk⟩ := (mem_oddDivisors.mp hh).1
  exact sum_gSet_pow_int hn0 ⟨2 * k, by rw [hn, hk]; ring⟩ hx

end EvenResidueIntegrality

/-! ### 3. Integrality of Signed Odd-Residue Root-of-Unity Sums -/

section OddResidueIntegrality

private lemma I_pow_mod_four (k : ℕ) : Complex.I ^ k = Complex.I ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma pow_sub_one_eq_mul_sum_Icc {n d g : ℕ} (hn : n = 4 * d * g) (x : ℂ) :
    x ^ n - 1 =
      (x ^ d - Complex.I) *
        ∑ k ∈ Finset.Icc 1 (4 * g), Complex.I ^ (k - 1) * x ^ (n - d * k) := by
  have htele : x ^ n - 1 =
      ∑ j ∈ Finset.range (4 * g),
        (Complex.I ^ j * x ^ (n - d * j) - Complex.I ^ (j + 1) * x ^ (n - d * (j + 1))) := by
    rw [Finset.sum_range_sub' (fun j ↦ Complex.I ^ j * x ^ (n - d * j)) (4 * g),
      mul_zero, Nat.sub_zero, pow_zero, one_mul, show d * (4 * g) = n by rw [hn]; ring,
      Nat.sub_self, pow_zero, mul_one, pow_mul, Complex.I_pow_four, one_pow]
  have hterm : ∑ j ∈ Finset.range (4 * g),
      (Complex.I ^ j * x ^ (n - d * j) - Complex.I ^ (j + 1) * x ^ (n - d * (j + 1))) =
      (x ^ d - Complex.I) *
        ∑ j ∈ Finset.range (4 * g), Complex.I ^ j * x ^ (n - d * (j + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : d * (j + 1) ≤ n :=
      (Nat.mul_le_mul_left d (Finset.mem_range.mp hj)).trans_eq (by rw [hn]; ring)
    have hsub : n - d * j = d + (n - d * (j + 1)) := by
      have : d * (j + 1) = d * j + d := by ring
      omega
    rw [hsub, pow_add, pow_succ]
    ring
  rw [htele, hterm]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
    (fun _ _ _ _ hab ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun j _ ↦ by simp)

private lemma sum_Icc_I_pow_eq_mSetMod {n d g : ℕ} (hn : n = 4 * d * g) (hd : 0 < d) (x : ℂ) :
    ∑ k ∈ Finset.Icc 1 (4 * g), Complex.I ^ k * x ^ (n - d * k) =
      (∑ q ∈ mSetMod n d 0, x ^ q) - Complex.I * (∑ q ∈ mSetMod n d 1, x ^ q) -
        (∑ q ∈ mSetMod n d 2, x ^ q) + Complex.I * (∑ q ∈ mSetMod n d 3, x ^ q) := by
  let U := (mSetMod n d 0 ∪ mSetMod n d 1) ∪ (mSetMod n d 2 ∪ mSetMod n d 3)
  have hdk_le : ∀ k ≤ 4 * g, d * k ≤ n := fun k hk ↦
    (Nat.mul_le_mul_left d hk).trans_eq (by rw [hn]; ring)
  have hsub_eq : ∀ k, n - d * k = d * (4 * g - k) := fun k ↦ by
    rw [hn, Nat.mul_sub_left_distrib]; ring_nf
  have hbij : ∑ k ∈ Finset.Icc 1 (4 * g), Complex.I ^ k * x ^ (n - d * k) =
      ∑ q ∈ U, Complex.I ^ (4 * g - q / d) * x ^ q := by
    refine Finset.sum_bij (fun k _ ↦ n - d * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hdk : 0 < d * k := Nat.mul_pos hd (by omega)
      have hlt : n - d * k < n := by have := hdk_le k hk.2; omega
      have hdiv : (n - d * k) / d = 4 * g - k := by rw [hsub_eq k, Nat.mul_div_cancel_left _ hd]
      have hdvd : d ∣ n - d * k := hsub_eq k ▸ dvd_mul_right d _
      simp only [U, Finset.mem_union, mem_mSetMod, hlt, hdvd, true_and, hdiv]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := hdk_le k₁ (Finset.mem_Icc.mp hk₁).2
      have h2 := hdk_le k₂ (Finset.mem_Icc.mp hk₂).2
      exact Nat.eq_of_mul_eq_mul_left hd (by omega)
    · intro q hq
      have hmem : q < n ∧ d ∣ q := by
        simp only [U, Finset.mem_union, mem_mSetMod] at hq
        rcases hq with (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) | (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ := hmem.2
      have hj_lt : j < 4 * g := Nat.lt_of_mul_lt_mul_left (a := d)
        (hmem.1.trans_eq (by rw [hn]; ring))
      exact ⟨4 * g - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by have := hsub_eq j; omega⟩
    · intro k hk
      rw [hsub_eq k, Nat.mul_div_cancel_left _ hd, Nat.sub_sub_self (Finset.mem_Icc.mp hk).2]
  have hdisj0123 : Disjoint (mSetMod n d 0 ∪ mSetMod n d 1) (mSetMod n d 2 ∪ mSetMod n d 3) := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨disjoint_mSetMod_of_ne (by decide), disjoint_mSetMod_of_ne (by decide)⟩,
      ⟨disjoint_mSetMod_of_ne (by decide), disjoint_mSetMod_of_ne (by decide)⟩⟩
  have hsum_mod : ∀ r < 4,
      ∑ q ∈ mSetMod n d r, Complex.I ^ (4 * g - q / d) * x ^ q =
        Complex.I ^ ((4 - r) % 4) * ∑ q ∈ mSetMod n d r, x ^ q := fun r hr ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hqn, ⟨j, rfl⟩, hmod⟩ := mem_mSetMod.mp hq
    rw [Nat.mul_div_cancel_left j hd] at hmod ⊢
    have hj_lt : j < 4 * g := Nat.lt_of_mul_lt_mul_left (a := d) (hqn.trans_eq (by rw [hn]; ring))
    rw [I_pow_mod_four, show (4 * g - j) % 4 = (4 - r) % 4 by omega]
  rw [hbij, Finset.sum_union hdisj0123,
    Finset.sum_union (disjoint_mSetMod_of_ne (by decide)),
    Finset.sum_union (disjoint_mSetMod_of_ne (by decide)),
    hsum_mod 0 (by decide), hsum_mod 1 (by decide),
    hsum_mod 2 (by decide), hsum_mod 3 (by decide)]
  norm_num only
  rw [pow_zero, Complex.I_pow_three, Complex.I_sq, pow_one]
  ring

/-- For `n = 4 * d * g` (`d, g > 0`) and any complex `n`-th root of unity `x`,
`i * ∑ q ∈ M_n^1(d), x ^ q - i * ∑ q ∈ M_n^3(d), x ^ q` is an integer. -/
theorem I_mul_sum_mSetMod_one_sub_three_mem_range_intCast {n d g : ℕ} (hn : n = 4 * d * g)
    (hd : 0 < d) (hg : 0 < g) {x : ℂ} (hx : x ^ n = 1) :
    (Complex.I * (∑ q ∈ mSetMod n d 1, x ^ q) - Complex.I * (∑ q ∈ mSetMod n d 3, x ^ q)) ∈
      (Int.castRingHom ℂ).range := by
  by_cases hxd : x ^ d = Complex.I
  · have hsum_const : ∀ r, ∑ q ∈ mSetMod n d r, x ^ q =
        ((mSetMod n d r).card : ℂ) * Complex.I ^ r := fun r ↦ by
      have heq : ∑ q ∈ mSetMod n d r, x ^ q = ∑ _q ∈ mSetMod n d r, Complex.I ^ r := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        obtain ⟨_, ⟨k, rfl⟩, hmod⟩ := mem_mSetMod.mp hq
        rw [Nat.mul_div_cancel_left k hd] at hmod
        rw [pow_mul, hxd, I_pow_mod_four, hmod]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_const 1, hsum_const 3, pow_one, Complex.I_pow_three]
    refine ⟨-((mSetMod n d 1).card : ℤ) - ((mSetMod n d 3).card : ℤ), ?_⟩
    simp only [eq_intCast, Int.cast_sub, Int.cast_neg, Int.cast_natCast]
    linear_combination -(((mSetMod n d 1).card : ℂ) + ((mSetMod n d 3).card : ℂ)) * Complex.I_mul_I
  · have hshift : ∑ k ∈ Finset.Icc 1 (4 * g), Complex.I ^ (k - 1) * x ^ (n - d * k) =
        (-Complex.I) * ∑ k ∈ Finset.Icc 1 (4 * g), Complex.I ^ k * x ^ (n - d * k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hIk : (-Complex.I) * Complex.I ^ k = Complex.I ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1, pow_succ]
        linear_combination -(Complex.I ^ (k - 1)) * Complex.I_mul_I
      rw [← mul_assoc, hIk]
    have hfac : x ^ n - 1 =
        Complex.I * (x ^ d - Complex.I) *
          (Complex.I * (∑ q ∈ mSetMod n d 1, x ^ q) - Complex.I * (∑ q ∈ mSetMod n d 3, x ^ q) -
            (∑ q ∈ mSetMod n d 0, x ^ q) + (∑ q ∈ mSetMod n d 2, x ^ q)) := by
      rw [pow_sub_one_eq_mul_sum_Icc hn x, hshift, sum_Icc_I_pow_eq_mSetMod hn hd x]
      ring
    rw [hx, sub_self] at hfac
    have hzero := (mul_eq_zero.mp hfac.symm).resolve_left
      (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hxd))
    have heq : Complex.I * (∑ q ∈ mSetMod n d 1, x ^ q) -
        Complex.I * (∑ q ∈ mSetMod n d 3, x ^ q) =
        (∑ q ∈ mSetMod n d 0, x ^ q) - (∑ q ∈ mSetMod n d 2, x ^ q) := by
      linear_combination hzero
    rw [heq]
    exact Subring.sub_mem _ (sum_mSetMod_zero_mem_range_intCast hn hd hg hx)
      (sum_mSetMod_two_mem_range_intCast hn hd hg hx)

end OddResidueIntegrality

/-! ### 4. Mod-4 Refinement of GCD Fibers -/

section ModFourGcdFibers

/-- Mod-4 gcd fibers `G_n^{r₁}(d₁)` and `G_n^{r₂}(d₂)` for distinct divisors `d₁ ≠ d₂` are
disjoint. -/
theorem disjoint_gSetMod_of_ne_divisor {n d₁ d₂ r₁ r₂ : ℕ} (h : d₁ ≠ d₂) :
    Disjoint (gSetMod n d₁ r₁) (gSetMod n d₂ r₂) :=
  (disjoint_gSet h).mono (gSetMod_subset_gSet n d₁ r₁) (gSetMod_subset_gSet n d₂ r₂)

/-- The mod-4 gcd fibers `G_n^1(d)` and `G_n^3(d)` are disjoint. -/
theorem disjoint_gSetMod_one_three (n d : ℕ) : Disjoint (gSetMod n d 1) (gSetMod n d 3) := by
  refine Finset.disjoint_left.mpr fun _ h1 h3 ↦ ?_
  have hm1 := (mem_gSetMod.mp h1).2.2.2
  have hm3 := (mem_gSetMod.mp h3).2.2.2
  omega

/-- For `d > 0`, the mod-4 gcd fibers `G_n^r(h * d)` are pairwise disjoint as `h` varies over any
set. -/
theorem pairwiseDisjoint_gSetMod_mul {n d : ℕ} (hd : 0 < d) (S : Set ℕ) (r : ℕ) :
    S.PairwiseDisjoint (fun h ↦ gSetMod n (h * d) r) := fun _ _ _ _ hne ↦
  disjoint_gSetMod_of_ne_divisor fun heq ↦ hne (Nat.eq_of_mul_eq_mul_right hd heq)

/-- For `d > 0` and any `r₁, r₂`, the biUnions of `G_n^{r₁}(h * d)` over `h ∈ D_g^1` and of
`G_n^{r₂}(h * d)` over `h ∈ D_g^3` are disjoint. -/
theorem disjoint_biUnion_gSetMod_one_three {n d g : ℕ} (hd : 0 < d) (r₁ r₂ : ℕ) :
    Disjoint ((oddDivisorsMod g 1).biUnion (fun h ↦ gSetMod n (h * d) r₁))
      ((oddDivisorsMod g 3).biUnion (fun h ↦ gSetMod n (h * d) r₂)) := by
  refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_
  rcases Finset.mem_biUnion.mp hm₁ with ⟨h₁, hh₁, hmg₁⟩
  rcases Finset.mem_biUnion.mp hm₂ with ⟨h₂, hh₂, hmg₂⟩
  have hne : h₁ ≠ h₂ := fun heq ↦
    Finset.disjoint_left.mp (disjoint_oddDivisorsMod_one_three g) hh₁ (heq ▸ hh₂)
  exact Finset.disjoint_left.mp
    (disjoint_gSetMod_of_ne_divisor fun heq ↦ hne (Nat.eq_of_mul_eq_mul_right hd heq)) hmg₁ hmg₂

/-- For `n = 4 * d * g` (`d, g > 0`), `G_n(d)` is the union of `G_n^1(d)` and `G_n^3(d)`. -/
theorem gSet_eq_gSetMod_one_union_three {n d g : ℕ} (hn : n = 4 * d * g) (hd : 0 < d)
    (hg : 0 < g) :
    gSet n d = gSetMod n d 1 ∪ gSetMod n d 3 := by
  ext m
  simp only [Finset.mem_union, mem_gSetMod, mem_gSet]
  constructor
  · intro hm
    have h1 : 1 ∈ oddDivisors g := mem_oddDivisors.mpr ⟨one_dvd g, hg.ne', odd_one⟩
    have hm_union : m ∈ mSetMod n d 1 ∪ mSetMod n d 3 := by
      rw [mSetMod_one_union_three hn hd hg]
      exact Finset.mem_biUnion.mpr ⟨1, h1, by rw [one_mul, mem_gSet]; exact hm⟩
    rcases Finset.mem_union.mp hm_union with h1m | h3m
    · exact Or.inl ⟨hm.1, hm.2.1, hm.2.2, (mem_mSetMod.mp h1m).2.2⟩
    · exact Or.inr ⟨hm.1, hm.2.1, hm.2.2, (mem_mSetMod.mp h3m).2.2⟩
  · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩

private lemma mem_mSetMod_of_mem_gSetMod_mul {n d g h r₁ r₂ m : ℕ} (hd : 0 < d) (hr₁ : 0 < r₁)
    (hh : h ∈ oddDivisorsMod g r₁) (hmg : m ∈ gSetMod n (h * d) r₂) :
    m ∈ mSetMod n d ((r₁ * r₂) % 4) := by
  obtain ⟨_, _, hh_mod⟩ := mem_oddDivisorsMod.mp hh
  obtain ⟨_, hmn, hgcd, hα_mod⟩ := mem_gSetMod.mp hmg
  obtain ⟨α, rfl⟩ : h * d ∣ m := hgcd ▸ Nat.gcd_dvd_left m n
  rw [Nat.mul_div_cancel_left α (Nat.mul_pos (by omega) hd)] at hα_mod
  have hdiv_d : h * d * α / d = h * α := by
    rw [show h * d * α = d * (h * α) by ring, Nat.mul_div_cancel_left _ hd]
  exact mem_mSetMod.mpr ⟨hmn, ⟨h * α, by ring⟩, by rw [hdiv_d, Nat.mul_mod, hh_mod, hα_mod]⟩

private lemma mSetMod_odd_eq_biUnion_gSetMod {n d g r r' : ℕ} (hn : n = 4 * d * g) (hd : 0 < d)
    (hg : 0 < g) (hr : r = 1 ∨ r = 3) (hrr' : r + r' = 4) :
    mSetMod n d r = (oddDivisorsMod g 1).biUnion (fun h ↦ gSetMod n (h * d) r) ∪
      (oddDivisorsMod g 3).biUnion (fun h ↦ gSetMod n (h * d) r') := by
  ext m
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · intro hm
    have hm13 : m ∈ (oddDivisors g).biUnion (fun h ↦ gSet n (h * d)) := by
      rw [← mSetMod_one_union_three hn hd hg]
      rcases hr with rfl | rfl
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ hm
    rcases Finset.mem_biUnion.mp hm13 with ⟨h, hh, hmg⟩
    obtain ⟨⟨g', hg'⟩, _, hh_odd⟩ := mem_oddDivisors.mp hh
    obtain ⟨hm0, hmn, hgcd⟩ := mem_gSet.mp hmg
    have hh0 : 0 < h := by obtain ⟨t, rfl⟩ := hh_odd; omega
    have hhd0 : 0 < h * d := Nat.mul_pos hh0 hd
    have hmg13 := (gSet_eq_gSetMod_one_union_three
      (show n = 4 * (h * d) * g' by rw [hn, hg']; ring) hhd0
      (Nat.pos_of_mul_pos_left (hg' ▸ hg))) ▸ hmg
    obtain ⟨α, rfl⟩ : h * d ∣ m := hgcd ▸ Nat.gcd_dvd_left m n
    have hdiv_hd : h * d * α / (h * d) = α := Nat.mul_div_cancel_left α hhd0
    have hdiv_d : h * d * α / d = h * α := by
      rw [show h * d * α = d * (h * α) by ring, Nat.mul_div_cancel_left _ hd]
    have hm_mod : (h * α) % 4 = r := hdiv_d ▸ (mem_mSetMod.mp hm).2.2
    have hmul_mod : (h * α) % 4 = (h % 4 * (α % 4)) % 4 := Nat.mul_mod h α 4
    have hα13 : α % 4 = 1 ∨ α % 4 = 3 := (Finset.mem_union.mp hmg13).imp
      (fun h1 ↦ hdiv_hd ▸ (mem_gSetMod.mp h1).2.2.2)
      (fun h3 ↦ hdiv_hd ▸ (mem_gSetMod.mp h3).2.2.2)
    rcases Finset.mem_union.mp ((oddDivisors_eq_union g) ▸ hh) with hh1 | hh3
    · have hh1_mod := (mem_oddDivisorsMod.mp hh1).2.2
      exact Or.inl ⟨h, hh1, mem_gSetMod.mpr ⟨hm0, hmn, hgcd,
        by rw [hdiv_hd]; rcases hα13 with hα | hα <;> (rw [hh1_mod, hα] at hmul_mod; omega)⟩⟩
    · have hh3_mod := (mem_oddDivisorsMod.mp hh3).2.2
      exact Or.inr ⟨h, hh3, mem_gSetMod.mpr ⟨hm0, hmn, hgcd,
        by rw [hdiv_hd]; rcases hα13 with hα | hα <;> (rw [hh3_mod, hα] at hmul_mod; omega)⟩⟩
  · rintro (⟨h, hh, hmg⟩ | ⟨h, hh, hmg⟩)
    · have hmem := mem_mSetMod_of_mem_gSetMod_mul hd (by decide) hh hmg
      rwa [show (1 * r) % 4 = r by omega] at hmem
    · have hmem := mem_mSetMod_of_mem_gSetMod_mul hd (by decide) hh hmg
      rwa [show (3 * r') % 4 = r by omega] at hmem

/-- For `n = 4 * d * g` (`d, g > 0`), `M_n^1(d)` decomposes as the disjoint union of `G_n^1(h * d)`
over `h ∈ D_g^1` and `G_n^3(h * d)` over `h ∈ D_g^3`. -/
theorem mSetMod_one_eq_biUnion_gSetMod {n d g : ℕ} (hn : n = 4 * d * g) (hd : 0 < d)
    (hg : 0 < g) :
    mSetMod n d 1 = (oddDivisorsMod g 1).biUnion (fun h ↦ gSetMod n (h * d) 1) ∪
      (oddDivisorsMod g 3).biUnion (fun h ↦ gSetMod n (h * d) 3) :=
  mSetMod_odd_eq_biUnion_gSetMod hn hd hg (Or.inl rfl) (by decide)

/-- For `n = 4 * d * g` (`d, g > 0`), `M_n^3(d)` decomposes as the disjoint union of `G_n^3(h * d)`
over `h ∈ D_g^1` and `G_n^1(h * d)` over `h ∈ D_g^3`. -/
theorem mSetMod_three_eq_biUnion_gSetMod {n d g : ℕ} (hn : n = 4 * d * g) (hd : 0 < d)
    (hg : 0 < g) :
    mSetMod n d 3 = (oddDivisorsMod g 1).biUnion (fun h ↦ gSetMod n (h * d) 3) ∪
      (oddDivisorsMod g 3).biUnion (fun h ↦ gSetMod n (h * d) 1) :=
  mSetMod_odd_eq_biUnion_gSetMod hn hd hg (Or.inr rfl) (by decide)

end ModFourGcdFibers

/-! ### 5. Integrality of Signed Mod-4 GCD-Fiber Root Sums -/

section SufficientIntegrality

private lemma I_mul_sum_gSetMod_one_sub_three_aux {n : ℕ} {x : ℂ} (hx : x ^ n = 1) :
    ∀ g : ℕ, 0 < g → ∀ d : ℕ, 0 < d → n = 4 * d * g →
      (∑ q ∈ gSetMod n d 1, Complex.I * x ^ q - ∑ q ∈ gSetMod n d 3, Complex.I * x ^ q) ∈
        (Int.castRingHom ℂ).range := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro hg d hd hn
    let f : ℕ → ℂ := fun d' ↦
      ∑ q ∈ gSetMod n d' 1, Complex.I * x ^ q - ∑ q ∈ gSetMod n d' 3, Complex.I * x ^ q
    have hM1 : ∑ q ∈ mSetMod n d 1, Complex.I * x ^ q =
        (∑ h ∈ oddDivisorsMod g 1, ∑ q ∈ gSetMod n (h * d) 1, Complex.I * x ^ q) +
          (∑ h ∈ oddDivisorsMod g 3, ∑ q ∈ gSetMod n (h * d) 3, Complex.I * x ^ q) := by
      rw [mSetMod_one_eq_biUnion_gSetMod hn hd hg,
        Finset.sum_union (disjoint_biUnion_gSetMod_one_three hd 1 3),
        Finset.sum_biUnion (pairwiseDisjoint_gSetMod_mul hd _ 1),
        Finset.sum_biUnion (pairwiseDisjoint_gSetMod_mul hd _ 3)]
    have hM3 : ∑ q ∈ mSetMod n d 3, Complex.I * x ^ q =
        (∑ h ∈ oddDivisorsMod g 1, ∑ q ∈ gSetMod n (h * d) 3, Complex.I * x ^ q) +
          (∑ h ∈ oddDivisorsMod g 3, ∑ q ∈ gSetMod n (h * d) 1, Complex.I * x ^ q) := by
      rw [mSetMod_three_eq_biUnion_gSetMod hn hd hg,
        Finset.sum_union (disjoint_biUnion_gSetMod_one_three hd 3 1),
        Finset.sum_biUnion (pairwiseDisjoint_gSetMod_mul hd _ 3),
        Finset.sum_biUnion (pairwiseDisjoint_gSetMod_mul hd _ 1)]
    have h1_mem : 1 ∈ oddDivisorsMod g 1 :=
      mem_oddDivisorsMod.mpr ⟨one_dvd g, hg.ne', by decide⟩
    have hfd : f d =
        (Complex.I * (∑ q ∈ mSetMod n d 1, x ^ q) - Complex.I * (∑ q ∈ mSetMod n d 3, x ^ q)) -
          (∑ h ∈ (oddDivisorsMod g 1).erase 1, f (h * d)) +
          (∑ h ∈ oddDivisorsMod g 3, f (h * d)) := by
      have hsplit : ∑ h ∈ oddDivisorsMod g 1, f (h * d) =
          f d + ∑ h ∈ (oddDivisorsMod g 1).erase 1, f (h * d) := by
        rw [← Finset.add_sum_erase _ _ h1_mem, one_mul]
      have hdiff : ∑ q ∈ mSetMod n d 1, Complex.I * x ^ q -
          ∑ q ∈ mSetMod n d 3, Complex.I * x ^ q =
          (∑ h ∈ oddDivisorsMod g 1, f (h * d)) - ∑ h ∈ oddDivisorsMod g 3, f (h * d) := by
        rw [hM1, hM3]
        simp only [f, Finset.sum_sub_distrib]
        ring
      rw [Finset.mul_sum, Finset.mul_sum, hdiff, hsplit]
      ring
    have hrec : ∀ h, h ∣ g → 1 < h → f (h * d) ∈ (Int.castRingHom ℂ).range := fun h hhg hh_gt ↦ by
      have hn' : n = 4 * (h * d) * (g / h) := by
        calc n = 4 * d * g := hn
          _ = 4 * d * (h * (g / h)) := by rw [Nat.mul_div_cancel' hhg]
          _ = 4 * (h * d) * (g / h) := by ring
      exact ih (g / h) (Nat.div_lt_self hg hh_gt)
        (Nat.div_pos (Nat.le_of_dvd hg hhg) (by omega)) (h * d) (Nat.mul_pos (by omega) hd) hn'
    change f d ∈ (Int.castRingHom ℂ).range
    rw [hfd]
    refine Subring.add_mem _ (Subring.sub_mem _
      (I_mul_sum_mSetMod_one_sub_three_mem_range_intCast hn hd hg hx) ?_) ?_
    · refine Subring.sum_mem _ fun h hh ↦ ?_
      rw [Finset.mem_erase] at hh
      obtain ⟨hhg, _, hh_mod⟩ := mem_oddDivisorsMod.mp hh.2
      exact hrec h hhg (by omega)
    · refine Subring.sum_mem _ fun h hh ↦ ?_
      obtain ⟨hhg, _, hh_mod⟩ := mem_oddDivisorsMod.mp hh
      exact hrec h hhg (by omega)

/-- For any positive multiple `n` of `4`, any divisor `d` of `n / 4`, and any complex `n`-th root
of unity `x`, the signed mod-4 gcd-fiber sum
`∑ q ∈ G_n^1(d), i * x ^ q - ∑ q ∈ G_n^3(d), i * x ^ q` is an integer. -/
theorem I_mul_sum_gSetMod_one_sub_three_mem_range_intCast {n d : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hd : d ∣ n / 4) {x : ℂ} (hx : x ^ n = 1) :
    (∑ q ∈ gSetMod n d 1, Complex.I * x ^ q - ∑ q ∈ gSetMod n d 3, Complex.I * x ^ q) ∈
      (Int.castRingHom ℂ).range := by
  have hn4_pos : 0 < n / 4 := Nat.div_pos (Nat.le_of_dvd hn h4) (by decide)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn4_pos
  have hg_pos : 0 < (n / 4) / d := Nat.div_pos (Nat.le_of_dvd hn4_pos hd) hd_pos
  have hn_eq : n = 4 * d * ((n / 4) / d) := by
    calc n = 4 * (n / 4) := (Nat.mul_div_cancel' h4).symm
      _ = 4 * (d * ((n / 4) / d)) := by rw [Nat.mul_div_cancel' hd]
      _ = 4 * d * ((n / 4) / d) := by ring
  exact I_mul_sum_gSetMod_one_sub_three_aux hx ((n / 4) / d) hg_pos d hd_pos hn_eq

end SufficientIntegrality

end Papers.arxiv_2106_01261
