module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijing Zheng, Haibin Kan, Yanjun Li, Jie
   Peng, Deng Tang, "Constructing New APN Functions Through Relative Trace Functions",
   arXiv:2101.11535v1, https://arxiv.org/abs/2101.11535v1, DOI:
   https://doi.org/10.1109/tit.2022.3186899. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11535.GoldType.Theorem31

/-!
# Remarks on BHK Quadrinomials, Property `P_{m-2}`, Open Problem 1, and Family F10

Formalization of the mathematical remarks following Theorem 3.3 in
`arXiv:2101.11535v1` (Section 3.1, Remarks 3.5–3.7, lines 539–561):

1. **Budaghyan–Helleseth–Kaleyski quadrinomials** (Remark 3.5, lines 539–541):
   `bhkQuadrinomial_eq_goldPairFn`, `isAPN_bhkQuadrinomial_of_not_isCube`, and
   `isAPN_bhkQuadrinomial_of_primitive`.
2. **Property `P_{m-2}` and Open Problem 1** (Remark 3.6,
   lines 543–554): `PropPMSubTwo`, `goldType_isAPN_of_propPMSubTwo`, `propPCandidateSet`,
   coset/Frobenius invariance (`propPMSubTwo_of_mem_subFieldHalf_mul`, `propPMSubTwo_sq`),
   universal candidate-set reduction (`propPMSubTwo_of_mem_propPCandidateSet`), and
   `OpenProblemOne`.
3. **Generalized `s = m` family and EA-equivalence to Family F10** (Remark 3.7,
   lines 556–561): `goldTypeGeneralM_isAPN` and `isEAEquiv_goldTypeGeneralM_f10`.

## Main declarations

- `bhkQuadrinomial_eq_goldPairFn`, `isAPN_bhkQuadrinomial_of_not_isCube`,
  `isAPN_bhkQuadrinomial_of_primitive`
- `PropPMSubTwo`, `propPMSubTwo_def`, `propPMSubTwo_iff`, `goldType_isAPN_of_propPMSubTwo`,
  `propPMSubTwo_of_mem_subFieldHalf_mul`, `propPMSubTwo_sq`
- `propPCandidateSet`, `propPCandidateSet_def`, `mem_propPCandidateSet`,
  `propPMSubTwo_of_mem_propPCandidateSet`
- `OpenProblemOne`, `openProblemOne_def`, `openProblemOne_iff`
- `goldTypeGeneralM_isAPN`, `isEAEquiv_goldTypeGeneralM_f10`

## Source correspondence

- `main.tex` (`arXiv:2101.11535v1`):
  - Section 3.1, Remark 3.5 (lines 539–541): `bhkQuadrinomial_eq_goldPairFn`,
    `isAPN_bhkQuadrinomial_of_not_isCube`, `isAPN_bhkQuadrinomial_of_primitive`.
  - Section 3.1, Remark 3.6 (lines 543–554): `PropPMSubTwo`,
    `goldType_isAPN_of_propPMSubTwo`, `propPCandidateSet`, `propPMSubTwo_of_mem_propPCandidateSet`,
    `OpenProblemOne`.
  - Section 3.1, Remark 3.7 (equation `(10)`, lines 556–561):
    `goldTypeGeneralM_isAPN`, `isEAEquiv_goldTypeGeneralM_f10`.

## Formalization notes

- `main.tex`, Section 3.1, Remark 3.5, line 540: writes `b = ω`
  in the prose sentence following `g_s(x) = ω Tr_m^n(ω^2 x^3) + ω^2 Tr_m^n(ω^2 x^{2^s+1})`,
  whereas the identity immediately preceding it (and line 176) uses `b = c = ω^2`
  (`bhkQuadrinomial_eq_goldPairFn`).
-/

public section

namespace Papers.arxiv_2101_11535

open FiniteField

section BHKRemark

private lemma pow_three_eq_one_of_sq_add_self_add_one_eq_zero {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω

private lemma pow_two_pow_of_odd_of_sq_add_self_add_one {R : Type*} [CommRing R]
    {ω : R} (hω : ω ^ 2 + ω + 1 = 0) {k : ℕ} (hk : Odd k) : ω ^ (2 ^ k) = ω ^ 2 := by
  have hω3 : ω ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  rcases hk with ⟨t, rfl⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [mul_add, mul_one, add_right_comm, pow_add, pow_mul, ih,
      show (ω ^ 2) ^ (2 ^ 2) = (ω ^ 3) ^ 2 * ω ^ 2 by ring, hω3, one_pow, one_mul]

private lemma two_pow_odd_mod_three' {k : ℕ} : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih => rw [mul_add, mul_one, add_right_comm, pow_add, pow_two]; omega

private lemma two_pow_even_mod_three' {k : ℕ} : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_two]; omega

private lemma three_dvd_two_pow_two_mul_sub_one' (m : ℕ) : 3 ∣ 2 ^ (2 * m) - 1 := by
  set a := 2 ^ (2 * m); have ha : a % 3 = 1 := two_pow_even_mod_three'
  have h1 : 1 ≤ a := Nat.one_le_pow _ 2 (by decide); rw [Nat.dvd_iff_mod_eq_zero]; omega

private lemma odd_of_bhk_cond {m s : ℕ} (hm : Odd m)
    (hcond : (s = m - 2 ∧ 3 ≤ m) ∨ (s : ZMod (2 * m)) * ((m : ZMod (2 * m)) - 2) = 1) :
    Odd s := by
  rcases hcond with ⟨rfl, hm3⟩ | hsinv
  · rcases hm with ⟨k, rfl⟩
    refine ⟨k - 1, ?_⟩
    omega
  · have hcop : Nat.Coprime s (2 * m) :=
      (ZMod.isUnit_iff_coprime s (2 * m)).mp (IsUnit.of_mul_eq_one _ hsinv)
    rw [Nat.odd_iff]
    by_contra hne
    have h2s : 2 ∣ s := by omega
    have h2m : 2 ∣ 2 * m := dvd_mul_right 2 m
    have h2g := Nat.dvd_gcd h2s h2m
    rw [hcop.gcd_eq_one] at h2g
    omega

/-- Over any commutative ring, when `Odd m`, `Odd s`, and `ω ^ 2 + ω + 1 = 0`,
`bhkQuadrinomial m ω s` equals `goldPairFn m ω (ω ^ 2) (ω ^ 2) s`. -/
theorem bhkQuadrinomial_eq_goldPairFn {E : Type*} [CommRing E] {m s : ℕ}
    (hm : Odd m) (hs : Odd s) {ω : E} (hω : ω ^ 2 + ω + 1 = 0) :
    bhkQuadrinomial m ω s = goldPairFn m ω (ω ^ 2) (ω ^ 2) s := by
  have hω3 : ω ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hωm : ω ^ (2 ^ m) = ω ^ 2 := pow_two_pow_of_odd_of_sq_add_self_add_one hω hm
  have hωs : ω ^ (2 ^ s) = ω ^ 2 := pow_two_pow_of_odd_of_sq_add_self_add_one hω hs
  have hω2m : (ω ^ 2) ^ (2 ^ m) = ω := by
    rw [← pow_mul, mul_comm 2, pow_mul, hωm, show (ω ^ 2) ^ 2 = ω ^ 3 * ω by ring, hω3, one_mul]
  have hωs1 : ω ^ (2 ^ s + 1) = 1 := by rw [pow_succ, hωs, ← pow_succ, hω3]
  ext x
  rw [bhkQuadrinomial_apply, goldPairFn_apply, relativeTracePairFn_apply, relTraceHalf_apply,
    relTraceHalf_apply, mul_pow, mul_pow, hωm, hω2m, ← pow_mul, ← pow_mul]
  calc x ^ 3 + ω * x ^ (2 ^ s + 1) + ω ^ 2 * x ^ (3 * 2 ^ m) + x ^ ((2 ^ s + 1) * 2 ^ m)
      = ω ^ 3 * x ^ 3 + (ω * ω ^ (2 ^ s + 1)) * x ^ (2 ^ s + 1) + ω ^ 2 * x ^ (3 * 2 ^ m) +
          ω ^ 3 * x ^ ((2 ^ s + 1) * 2 ^ m) := by rw [hω3, hωs1, one_mul, mul_one, one_mul]
    _ = ω * (ω ^ 2 * x ^ 3 + ω * x ^ (3 * 2 ^ m)) +
          ω ^ 2 * (ω ^ 2 * x ^ (2 ^ s + 1) + ω * x ^ ((2 ^ s + 1) * 2 ^ m)) := by
          rw [show ω ^ (2 ^ s + 1) = ω ^ (2 ^ s) * ω from pow_succ ω (2 ^ s), hωs]; ring

/-- If `ω ^ 2 + ω + 1 = 0`, `¬ IsCube ω`, `Odd m`, `Nat.card E = 2 ^ (2 * m)`, and either
`s = m - 2` (`3 ≤ m`) or `(s : ZMod (2 * m)) * (m - 2) = 1`, then `bhkQuadrinomial m ω s` is APN.
-/
theorem isAPN_bhkQuadrinomial_of_not_isCube {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m s : ℕ} (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {ω : E}
    (hω : ω ^ 2 + ω + 1 = 0) (hω_nc : ¬ IsCube ω)
    (hcond : (s = m - 2 ∧ 3 ≤ m) ∨ (s : ZMod (2 * m)) * ((m : ZMod (2 * m)) - 2) = 1) :
    Function.IsAPN (bhkQuadrinomial m ω s) := by
  have hs : Odd s := odd_of_bhk_cond hm hcond
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [bhkQuadrinomial_eq_goldPairFn hm hs hω]
  have hω0 : ω ≠ 0 := fun h ↦ hω_nc (h ▸ IsCube.zero)
  have hω1 : ω ≠ 1 := fun h ↦ hω_nc (h ▸ IsCube.one)
  have hω3 : ω ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hω_not : ω ∉ subFieldHalf E m := by
    intro hmem
    have hpow := mem_subFieldHalf.mp hmem
    rw [pow_two_pow_of_odd_of_sq_add_self_add_one hω hm] at hpow
    exact hω1 (mul_left_cancel₀ hω0 (by rw [← pow_two, hpow, mul_one]))
  have hω2_nc : ¬ IsCube (ω ^ 2) := (isCube_sq_iff ω).not.mpr hω_nc
  have hω2_0 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  rcases hcond with ⟨hsm, _⟩ | hsinv
  · refine goldType_isAPN_i hm hE hω_not hω2_0 hω2_0 hs hsm hω2_nc ?_
    rw [show (ω ^ 2) ^ 4 = (ω ^ 3) ^ 2 * ω ^ 2 by ring, hω3, one_pow, one_mul, div_self hω2_0]
    exact one_mem _
  · refine goldType_isAPN_ii hm hE hω_not hω2_0 hω2_0 hs hsinv hω2_nc ?_
    have heq1 : (ω ^ 2) ^ (2 ^ s - 1) = ω ^ 2 := by
      rcases hs with ⟨k, rfl⟩; set a := 2 ^ (2 * k + 1)
      have hmod : a % 3 = 2 := two_pow_odd_mod_three'
      have hge : 2 ≤ a := Nat.le_self_pow (by omega) 2
      obtain ⟨q, hq⟩ : 3 ∣ a - 2 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      rw [show a - 1 = 3 * q + 1 by omega, pow_add, pow_mul, pow_one,
        show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow, one_pow, one_mul]
    have heq2 : (ω ^ 2) ^ (2 ^ (2 * s)) = ω ^ 2 := by
      set a := 2 ^ (2 * s); have hmod : a % 3 = 1 := two_pow_even_mod_three'
      have hge : 1 ≤ a := Nat.one_le_pow _ 2 (by decide)
      obtain ⟨q, hq⟩ : 3 ∣ a - 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      rw [show a = 3 * q + 1 by omega, pow_add, pow_mul, pow_one,
        show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow, one_pow, one_mul]
    rw [heq1, heq2, div_self hω2_0]; exact one_mem _

private lemma not_nine_dvd_two_pow_two_mul_sub_one_of_coprime {m : ℕ} (hm3 : Nat.Coprime m 3) :
    ¬ 9 ∣ 2 ^ (2 * m) - 1 := by
  have hmod9 : ∀ n : ℕ, 2 ^ (2 * n) % 9 = 2 ^ (2 * (n % 3)) % 9 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < 3
      · rw [Nat.mod_eq_of_lt hlt]
      · have h3 : 2 ^ (2 * n) = 2 ^ (2 * (n - 3)) * 64 := by
          rw [show 64 = 2 ^ 6 by decide, ← pow_add, show 2 * (n - 3) + 6 = 2 * n by omega]
        rw [h3, Nat.mul_mod, ih (n - 3) (by omega), show n % 3 = (n - 3) % 3 by omega]; omega
  have hm_mod : m % 3 = 1 ∨ m % 3 = 2 := by
    have hnd : ¬ 3 ∣ m := Nat.prime_three.coprime_iff_not_dvd.mp hm3.symm; omega
  set a := 2 ^ (2 * m); have h1 : 1 ≤ a := Nat.one_le_pow _ 2 (by decide)
  have hpow_mod : a % 9 = 4 ∨ a % 9 = 7 := by
    dsimp only [a]; rw [hmod9 m]; rcases hm_mod with h | h <;> rw [h] <;> decide
  rw [Nat.dvd_iff_mod_eq_zero]; omega

/-- If `z : E` is a primitive `(2 ^ (2 * m) - 1)`-st root of unity with `Odd m` and
`Nat.Coprime m 3`, then for `s = m - 2` (`3 ≤ m`) or `(s : ZMod (2 * m)) * (m - 2) = 1`,
`bhkQuadrinomial m (z ^ ((2 ^ (2 * m) - 1) / 3)) s` is APN. -/
theorem isAPN_bhkQuadrinomial_of_primitive {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m s : ℕ} (hm : Odd m) (hm3 : Nat.Coprime m 3) (hE : Nat.card E = 2 ^ (2 * m))
    {z : E} (hz : IsPrimitiveRoot z (2 ^ (2 * m) - 1))
    (hcond : (s = m - 2 ∧ 3 ≤ m) ∨ (s : ZMod (2 * m)) * ((m : ZMod (2 * m)) - 2) = 1) :
    Function.IsAPN (bhkQuadrinomial m (z ^ ((2 ^ (2 * m) - 1) / 3)) s) := by
  have hm_pos : 0 < m := hm.pos
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  let _ := Fintype.ofFinite E
  have hfc : Fintype.card E = 2 ^ (2 * m) := Nat.card_eq_fintype_card.symm.trans hE
  have h4 : 4 ≤ 2 ^ (2 * m) :=
    (by decide : 4 = 2 ^ (2 * 1)) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  let k : ℕ := (2 ^ (2 * m) - 1) / 3
  have hk_mul : 3 * k = 2 ^ (2 * m) - 1 :=
    Nat.mul_div_cancel' (three_dvd_two_pow_two_mul_sub_one' m)
  have hk_pos : 0 < k := Nat.div_pos (by omega) (by decide)
  have hk_lt : k < 2 ^ (2 * m) - 1 := Nat.div_lt_self (by omega) (by decide)
  let ω : E := z ^ k
  have hω3 : ω ^ 3 = 1 := by dsimp only [ω]; rw [← pow_mul, mul_comm k 3, hk_mul, hz.pow_eq_one]
  have hω1 : ω ≠ 1 := fun h1 ↦
    absurd (Nat.le_of_dvd hk_pos (hz.dvd_of_pow_eq_one k h1)) (not_le_of_gt hk_lt)
  have hω : ω ^ 2 + ω + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hω3 : (ω - 1) * (ω ^ 2 + ω + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hω1)
  have hω_nc : ¬ IsCube ω := by
    rintro ⟨y, hy⟩
    have hω0 : ω ≠ 0 :=
      fun h ↦ by rw [h, zero_pow two_ne_zero, zero_add, zero_add] at hω; exact one_ne_zero hω
    have hy0 : y ≠ 0 := fun h ↦ hω0 (by rw [← hy, h, zero_pow (by decide)])
    have hy_pow : y ^ (2 ^ (2 * m) - 1) = 1 := by
      simpa [hfc] using FiniteField.pow_card_sub_one_eq_one y hy0
    have hz_kk : z ^ (k * k) = 1 := by
      rw [show z ^ (k * k) = ω ^ k by dsimp only [ω]; rw [← pow_mul],
        ← hy, ← pow_mul, hk_mul, hy_pow]
    have hd := hz.dvd_of_pow_eq_one (k * k) hz_kk
    rw [← hk_mul] at hd
    have h3k : 3 ∣ k := (Nat.mul_dvd_mul_iff_left hk_pos).mp (by simpa [mul_comm 3 k] using hd)
    have h9 : 9 ∣ 2 ^ (2 * m) - 1 := by
      rcases h3k with ⟨r, hr⟩; exact ⟨r, by rw [← hk_mul, hr]; ring⟩
    exact not_nine_dvd_two_pow_two_mul_sub_one_of_coprime hm3 h9
  exact isAPN_bhkQuadrinomial_of_not_isCube hm hE hω hω_nc hcond

end BHKRemark

section PropP

private lemma add_sq_ne_zero_of_ne' {E : Type*} [Field E] [CharP E 2] {x : E}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) : x + x ^ 2 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (by linear_combination h : x * (x + 1) = 0) with rfl | h1
  · exact hx0 rfl
  · exact hx1 (CharTwo.add_eq_zero.mp h1)

private lemma add_pow_two_pow' {R : Type*} [CommSemiring R] [CharP R 2] (a : ℕ) (x y : R) :
    (x + y) ^ (2 ^ a) = x ^ (2 ^ a) + y ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

private lemma pow_two_pow_add_one_mem_subFieldHalf' {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hE : Nat.card E = 2 ^ (2 * m)) (x : E) :
    x ^ (2 ^ m + 1) ∈ subFieldHalf E m := by
  rw [mem_subFieldHalf, pow_succ, mul_pow, ← pow_mul, ← pow_add 2 m m, ← two_mul,
    pow_two_pow_mul_two_eq_self hE, mul_comm]

private lemma div_pow_four_of_system' {E : Type*} [Field E] [CharP E 2] {m s : ℕ}
    (hsm : s + 2 = m) {d x β b c : E} (hd0 : d ≠ 0) (hb0 : b ≠ 0) (hxx0 : x + x ^ 2 ≠ 0)
    (heq1 : d ^ 3 * b * (x ^ 2 + x) = 1) (heq2 : d ^ (2 ^ s + 1) * c * (x ^ (2 ^ s) + x) = β) :
    (c ^ 4 / b) * ((x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2)) = β ^ 4 / d ^ (2 ^ m + 1) := by
  have hpow4 : (x ^ (2 ^ s) + x) ^ 4 = x ^ (2 ^ m) + x ^ 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, add_pow_two_pow', ← pow_mul, ← pow_add, hsm]
  have hd_pow4 : (d ^ (2 ^ s + 1)) ^ 4 = d ^ (2 ^ m + 1) * d ^ 3 := by
    rw [← pow_mul, show (2 ^ s + 1) * 4 = (2 ^ m + 1) + 3 by rw [← hsm, pow_add]; ring, pow_add]
  have heq2_4 := congrArg (fun z : E ↦ z ^ 4) heq2
  rw [mul_pow, mul_pow, hd_pow4, hpow4] at heq2_4
  have hsub1 : d ^ 3 = (b * (x + x ^ 2))⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero hb0 hxx0)
    rw [inv_mul_cancel₀ (mul_ne_zero hb0 hxx0)]; linear_combination heq1
  rw [← heq2_4, hsub1]; field_simp [hb0, hd0, hxx0]

/-- Non-cubeness criterion characterizing property `P_{m-2}`: `b ≠ 0` is a cube, `c ≠ 0`, and for
every `x ∉ {0, 1}`, `(c ^ 4 / b) * ((x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2)) ∈ subFieldHalf E m`
implies `¬ IsCube (x + x ^ 2)`. -/
@[expose]
def PropPMSubTwo (E : Type*) [Field E] [Algebra (ZMod 2) E] (m : ℕ) (b c : E) : Prop :=
  b ≠ 0 ∧ IsCube b ∧ c ≠ 0 ∧ ∀ x : E, x ≠ 0 → x ≠ 1 →
    (c ^ 4 / b) * ((x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2)) ∈ subFieldHalf E m → ¬ IsCube (x + x ^ 2)
theorem propPMSubTwo_def (E : Type*) [Field E] [Algebra (ZMod 2) E] (m : ℕ) (b c : E) :
    PropPMSubTwo E m b c = (b ≠ 0 ∧ IsCube b ∧ c ≠ 0 ∧ ∀ x : E, x ≠ 0 → x ≠ 1 →
      (c ^ 4 / b) * ((x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2)) ∈ subFieldHalf E m →
        ¬ IsCube (x + x ^ 2)) := rfl
@[simp, grind =]
theorem propPMSubTwo_iff (E : Type*) [Field E] [Algebra (ZMod 2) E] (m : ℕ) (b c : E) :
    PropPMSubTwo E m b c ↔ b ≠ 0 ∧ IsCube b ∧ c ≠ 0 ∧ ∀ x : E, x ≠ 0 → x ≠ 1 →
      (c ^ 4 / b) * ((x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2)) ∈ subFieldHalf E m →
        ¬ IsCube (x + x ^ 2) := Iff.rfl

/-- If `Odd m`, `3 ≤ m`, `Nat.card E = 2 ^ (2 * m)`, `a ∉ subFieldHalf E m`, and
`PropPMSubTwo E m b c`, then `goldPairFn m a b c (m - 2)` is APN. -/
theorem goldType_isAPN_of_propPMSubTwo {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hE : Nat.card E = 2 ^ (2 * m)) {a b c : E}
    (ha : a ∉ subFieldHalf E m) (hp : PropPMSubTwo E m b c) :
    Function.IsAPN (goldPairFn m a b c (m - 2)) := by
  by_contra hnot
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  obtain ⟨hb0, hb_cube, _, hP⟩ := (propPMSubTwo_iff E m b c).mp hp
  obtain ⟨d, x, β, hd0, hx0, hx1, hβ_mem, heq1, heq2⟩ :=
    goldType_contra_system hm hE ha hb0 hnot
  have hxx0 : x + x ^ 2 ≠ 0 := add_sq_ne_zero_of_ne' hx0 hx1
  have hdiv := div_pow_four_of_system' (by omega : (m - 2) + 2 = m) hd0 hb0 hxx0 heq1 heq2
  have hmem : (c ^ 4 / b) * ((x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2)) ∈ subFieldHalf E m := by
    rw [hdiv]; exact div_mem (pow_mem hβ_mem 4) (pow_two_pow_add_one_mem_subFieldHalf' hE d)
  have hcube_xx : IsCube (x + x ^ 2) := by
    have heq : x + x ^ 2 = (d ^ 3 * b)⁻¹ := by
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 hd0) hb0)
      rw [inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 3 hd0) hb0)]; linear_combination heq1
    rw [heq]; exact (IsCube.mul ⟨d, rfl⟩ hb_cube).inv
  exact hP x hx0 hx1 hmem hcube_xx

/-- Dependence of `PropPMSubTwo E m` on the `(subFieldHalf E m)ˣ`-coset of `c ^ 4 / b`: if
`b' ≠ 0` is a cube, `c' ≠ 0`, `t ∈ subFieldHalf E m`, `t ≠ 0`, and `c' ^ 4 / b' = t * (c ^ 4 / b)`,
then `PropPMSubTwo E m b c → PropPMSubTwo E m b' c'`. -/
theorem propPMSubTwo_of_mem_subFieldHalf_mul {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    {b c b' c' t : E} (ht_mem : t ∈ subFieldHalf E m) (ht0 : t ≠ 0)
    (hb'0 : b' ≠ 0) (hb'_cube : IsCube b') (hc'0 : c' ≠ 0)
    (hcoset : c' ^ 4 / b' = t * (c ^ 4 / b)) (hp : PropPMSubTwo E m b c) :
    PropPMSubTwo E m b' c' := by
  refine (propPMSubTwo_iff E m b' c').mpr ⟨hb'0, hb'_cube, hc'0, fun x hx0 hx1 hmem ↦ ?_⟩
  apply ((propPMSubTwo_iff E m b c).mp hp).2.2.2 x hx0 hx1
  rw [hcoset, mul_assoc] at hmem
  simpa [ht0] using (subFieldHalf E m).div_mem hmem ht_mem

/-- Invariance of `PropPMSubTwo E m` under Frobenius squaring of `c ^ 4 / b` when
`Nat.card E = 2 ^ (2 * m)`: if `b' ≠ 0` is a cube, `c' ≠ 0`, and `c' ^ 4 / b' = (c ^ 4 / b) ^ 2`,
then `PropPMSubTwo E m b c → PropPMSubTwo E m b' c'`. -/
theorem propPMSubTwo_sq {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {b c b' c' : E}
    (hb'0 : b' ≠ 0) (hb'_cube : IsCube b') (hc'0 : c' ≠ 0)
    (hsq : c' ^ 4 / b' = (c ^ 4 / b) ^ 2) (hp : PropPMSubTwo E m b c) :
    PropPMSubTwo E m b' c' := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hm_pos : 0 < m := by
    have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
    have hlt : 1 < Nat.card E := Finite.one_lt_card
    rw [hE] at hlt
    by_contra hm0
    rw [Nat.eq_zero_of_not_pos hm0, mul_zero, pow_zero] at hlt
    omega
  refine (propPMSubTwo_iff E m b' c').mpr ⟨hb'0, hb'_cube, hc'0, fun x hx0 hx1 hmem ↦ ?_⟩
  rw [hsq] at hmem
  let y : E := x ^ (2 ^ (2 * m - 1))
  have hy_sq : y ^ 2 = x := by
    dsimp only [y]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), pow_two_pow_mul_two_eq_self hE]
  have hy0 : y ≠ 0 := fun hy ↦ hx0 (by rw [← hy_sq, hy, zero_pow two_ne_zero])
  have hy1 : y ≠ 1 := fun hy ↦ hx1 (by rw [← hy_sq, hy, one_pow])
  have hratio : (c ^ 4 / b) ^ 2 * ((x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2)) =
      ((c ^ 4 / b) * ((y ^ (2 ^ m) + y ^ 4) / (y + y ^ 2))) ^ 2 := by
    rw [← hy_sq]
    have hnum : (y ^ 2) ^ (2 ^ m) + (y ^ 2) ^ 4 = (y ^ (2 ^ m) + y ^ 4) ^ 2 := by
      rw [CharTwo.add_sq, ← pow_mul, mul_comm 2 (2 ^ m), pow_mul]; ring
    have hden : y ^ 2 + (y ^ 2) ^ 2 = (y + y ^ 2) ^ 2 := by
      rw [CharTwo.add_sq]
    rw [hnum, hden, mul_pow, div_pow, div_pow]
  rw [hratio] at hmem
  set u : E := (c ^ 4 / b) * ((y ^ (2 ^ m) + y ^ 4) / (y + y ^ 2))
  have hu_mem : u ∈ subFieldHalf E m := by
    rw [mem_subFieldHalf] at hmem ⊢
    apply CharTwo.sq_inj.mp
    rw [← pow_mul, mul_comm (2 ^ m) 2, pow_mul]
    exact hmem
  intro hcube
  apply ((propPMSubTwo_iff E m b c).mp hp).2.2.2 y hy0 hy1 hu_mem
  rw [← isCube_sq_iff (y + y ^ 2), CharTwo.add_sq, hy_sq]
  exact hcube

/-- The candidate set `U = {(z ^ ((2 ^ m + 1) / 3)) ^ i | gcd 3 i = 1, 1 ≤ i ≤ 2 ^ (2 * m) - 1}`
associated with a base element `z`. -/
@[expose]
def propPCandidateSet (E : Type*) [Field E] (m : ℕ) (z : E) : Set E :=
  {u : E | ∃ i : ℕ, Nat.Coprime 3 i ∧ 1 ≤ i ∧ i ≤ 2 ^ (2 * m) - 1 ∧
    u = (z ^ ((2 ^ m + 1) / 3)) ^ i}
theorem propPCandidateSet_def (E : Type*) [Field E] (m : ℕ) (z : E) :
    propPCandidateSet E m z =
      {u : E | ∃ i : ℕ, Nat.Coprime 3 i ∧ 1 ≤ i ∧ i ≤ 2 ^ (2 * m) - 1 ∧
        u = (z ^ ((2 ^ m + 1) / 3)) ^ i} := rfl
@[simp, grind =]
theorem mem_propPCandidateSet (E : Type*) [Field E] (m : ℕ) (z u : E) :
    u ∈ propPCandidateSet E m z ↔
      ∃ i : ℕ, Nat.Coprime 3 i ∧ 1 ≤ i ∧ i ≤ 2 ^ (2 * m) - 1 ∧
        u = (z ^ ((2 ^ m + 1) / 3)) ^ i := Iff.rfl

private lemma three_dvd_two_pow_odd_add_one {m : ℕ} (hm : Odd m) : 3 ∣ 2 ^ m + 1 := by
  rcases hm with ⟨k, rfl⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_odd_mod_three']

/-- Universal transfer across all primitive roots `z` and all candidate pairs `(b, c)`: when
`Odd m` and `Nat.card E = 2 ^ (2 * m)`, if `PropPMSubTwo E m 1 (z₀ ^ ((2 ^ m + 1) / 3))` holds
for one primitive `(2 ^ (2 * m) - 1)`-st root `z₀`, then `PropPMSubTwo E m b c` holds for every
primitive `(2 ^ (2 * m) - 1)`-st root `z` and every cube `b ≠ 0` with
`c ^ 4 / b ∈ propPCandidateSet E m z`. -/
theorem propPMSubTwo_of_mem_propPCandidateSet {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {z₀ : E}
    (hz₀ : IsPrimitiveRoot z₀ (2 ^ (2 * m) - 1))
    (hp : PropPMSubTwo E m 1 (z₀ ^ ((2 ^ m + 1) / 3)))
    {z b c : E} (hz : IsPrimitiveRoot z (2 ^ (2 * m) - 1))
    (hb0 : b ≠ 0) (hb_cube : IsCube b) (hu : c ^ 4 / b ∈ propPCandidateSet E m z) :
    PropPMSubTwo E m b c := by
  have hm_pos : 0 < m := hm.pos
  have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ 2 (by decide)
  have h4 : 4 ≤ 2 ^ (2 * m) :=
    (by decide : 4 = 2 ^ (2 * 1)) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have hz₀_ne0 : z₀ ≠ 0 := fun h0 ↦ by
    have hpow := hz₀.pow_eq_one
    rw [h0, zero_pow (by omega)] at hpow; exact zero_ne_one hpow
  have hz_ne0 : z ≠ 0 := fun h0 ↦ by
    have hpow := hz.pow_eq_one
    rw [h0, zero_pow (by omega)] at hpow; exact zero_ne_one hpow
  obtain ⟨i, hi_cop, _, _, hu_eq⟩ := (mem_propPCandidateSet E m z (c ^ 4 / b)).mp hu
  have hc4_ne0 : c ^ 4 / b ≠ 0 := by
    rw [hu_eq]; exact pow_ne_zero _ (pow_ne_zero _ hz_ne0)
  have hc0 : c ≠ 0 := fun hc ↦ hc4_ne0 (by simp [hc])
  have : NeZero (2 ^ (2 * m) - 1) := ⟨by omega⟩
  obtain ⟨k, _, hzk⟩ := hz₀.eq_pow_of_pow_eq_one hz.pow_eq_one
  have hk_cop : Nat.Coprime k (2 ^ (2 * m) - 1) :=
    (hz₀.pow_iff_coprime (by omega) k).mp (hzk.symm ▸ hz)
  have hk3 : Nat.Coprime 3 k := (hk_cop.of_dvd_right (three_dvd_two_pow_two_mul_sub_one' m)).symm
  have hik3 : Nat.Coprime 3 (i * k) := hi_cop.mul_right hk3
  set j : ℕ := (2 ^ m + 1) / 3
  have hj3 : 3 * j = 2 ^ m + 1 := Nat.mul_div_cancel' (three_dvd_two_pow_odd_add_one hm)
  have hw_mem : z₀ ^ (2 ^ m + 1) ∈ subFieldHalf E m := pow_two_pow_add_one_mem_subFieldHalf' hE z₀
  have hw0 : z₀ ^ (2 ^ m + 1) ≠ 0 := pow_ne_zero _ hz₀_ne0
  have hbase_mem : (z₀ ^ j) ^ 3 = z₀ ^ (2 ^ m + 1) := by rw [← pow_mul, mul_comm j 3, hj3]
  have hpow_eq : c ^ 4 / b = (z₀ ^ j) ^ (i * k) := by
    rw [hu_eq, ← hzk, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k (j * i)]; ring
  have hmod : i * k % 3 = 1 ∨ i * k % 3 = 2 := by
    have hnd : ¬ 3 ∣ i * k := Nat.prime_three.coprime_iff_not_dvd.mp hik3
    omega
  let q : ℕ := (i * k) / 3
  have hdiv_mod : i * k = 3 * q + i * k % 3 := (Nat.div_add_mod (i * k) 3).symm
  rcases hmod with h1m | h2m
  · have hcoset : c ^ 4 / b =
        ((z₀ ^ (2 ^ m + 1)) ^ q * (z₀ ^ (2 ^ m + 1))⁻¹) * ((z₀ ^ j) ^ 4 / 1) := by
      have hsub : ((z₀ ^ (2 ^ m + 1)) ^ q * (z₀ ^ (2 ^ m + 1))⁻¹) * ((z₀ ^ j) ^ 4 / 1) =
          (z₀ ^ (2 ^ m + 1)) ^ q * z₀ ^ j := by
        rw [div_one, show (z₀ ^ j) ^ 4 = (z₀ ^ j) ^ 3 * z₀ ^ j by ring, hbase_mem]
        field_simp [hw0]
      have h3q1 : q * 3 + 1 = i * k := by omega
      rw [hsub, ← hbase_mem, ← pow_mul, mul_comm 3 q, ← pow_succ, h3q1, hpow_eq]
    have ht_mem : (z₀ ^ (2 ^ m + 1)) ^ q * (z₀ ^ (2 ^ m + 1))⁻¹ ∈ subFieldHalf E m :=
      mul_mem (pow_mem hw_mem q) (inv_mem hw_mem)
    have ht0 : (z₀ ^ (2 ^ m + 1)) ^ q * (z₀ ^ (2 ^ m + 1))⁻¹ ≠ 0 :=
      mul_ne_zero (pow_ne_zero q hw0) (inv_ne_zero hw0)
    exact propPMSubTwo_of_mem_subFieldHalf_mul ht_mem ht0 hb0 hb_cube hc0 hcoset hp
  · have hcoset : c ^ 4 / b =
        ((z₀ ^ (2 ^ m + 1)) ^ q * (z₀ ^ (2 ^ m + 1))⁻¹ ^ 2) * ((z₀ ^ j) ^ 4 / 1) ^ 2 := by
      have hsq_j4 : ((z₀ ^ j) ^ 4 / 1) ^ 2 = (z₀ ^ (2 ^ m + 1)) ^ 2 * (z₀ ^ j) ^ 2 := by
        rw [div_one, ← pow_mul, show 4 * 2 = 3 * 2 + 2 by decide, pow_add, pow_mul, hbase_mem]
      rw [hsq_j4]
      calc c ^ 4 / b = (z₀ ^ j) ^ (3 * q + 2) := by rw [hpow_eq, ← h2m, ← hdiv_mod]
        _ = (z₀ ^ (2 ^ m + 1)) ^ q * (z₀ ^ j) ^ 2 := by
            rw [pow_add, pow_mul, hbase_mem]
        _ = ((z₀ ^ (2 ^ m + 1)) ^ q * (z₀ ^ (2 ^ m + 1))⁻¹ ^ 2) *
              ((z₀ ^ (2 ^ m + 1)) ^ 2 * (z₀ ^ j) ^ 2) := by
            field_simp [hw0]
    have ht_mem : (z₀ ^ (2 ^ m + 1)) ^ q * (z₀ ^ (2 ^ m + 1))⁻¹ ^ 2 ∈ subFieldHalf E m :=
      mul_mem (pow_mem hw_mem q) (pow_mem (inv_mem hw_mem) 2)
    have ht0 : (z₀ ^ (2 ^ m + 1)) ^ q * (z₀ ^ (2 ^ m + 1))⁻¹ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero q hw0) (pow_ne_zero 2 (inv_ne_zero hw0))
    have hpm_sq : PropPMSubTwo E m 1 ((z₀ ^ j) ^ 2) := by
      refine propPMSubTwo_sq hE one_ne_zero IsCube.one (pow_ne_zero 2 (pow_ne_zero j hz₀_ne0))
        ?_ hp
      rw [div_one, div_one]; ring
    refine propPMSubTwo_of_mem_subFieldHalf_mul ht_mem ht0 hb0 hb_cube hc0 ?_ hpm_sq
    rw [hcoset, div_one, div_one]; ring

/-- Existential statement of whether infinitely many odd integers `m ≥ 3` admit a pair `(b, c)`
satisfying `PropPMSubTwo (GaloisField 2 (2 * m)) m b c`. -/
@[expose]
def OpenProblemOne : Prop :=
  Set.Infinite {m : ℕ | Odd m ∧ 3 ≤ m ∧ ∃ b c : GaloisField 2 (2 * m),
    PropPMSubTwo (GaloisField 2 (2 * m)) m b c}
theorem openProblemOne_def :
    OpenProblemOne =
      Set.Infinite {m : ℕ | Odd m ∧ 3 ≤ m ∧ ∃ b c : GaloisField 2 (2 * m),
        PropPMSubTwo (GaloisField 2 (2 * m)) m b c} := rfl
@[simp, grind =]
theorem openProblemOne_iff :
    OpenProblemOne ↔
      Set.Infinite {m : ℕ | Odd m ∧ 3 ≤ m ∧ ∃ b c : GaloisField 2 (2 * m),
        PropPMSubTwo (GaloisField 2 (2 * m)) m b c} := Iff.rfl

end PropP

section RemarkFm

private lemma three_dvd_two_pow_add_one_of_odd' {s : ℕ} (hs : Odd s) : 3 ∣ 2 ^ s + 1 := by
  rcases hs with ⟨k, rfl⟩; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_odd_mod_three']

/-- Over `E` of order `2 ^ (2 * m)` with `Odd m`, `Odd i`, `Nat.Coprime i m`,
`a ∉ subFieldHalf E m`, `¬ IsCube b`, and `c ∉ subFieldHalf E m`, the relative trace pair
`relativeTracePairFn m a (fun y ↦ b * y ^ (2 ^ i + 1)) (fun y ↦ c * y ^ (2 ^ m + 1))` is APN. -/
theorem goldTypeGeneralM_isAPN {E : Type*} [Field E] [Algebra (ZMod 2) E] {m i : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) (hi_odd : Odd i) (hi_cop : Nat.Coprime i m)
    {a b c : E} (ha : a ∉ subFieldHalf E m) (hb_nc : ¬ IsCube b)
    (hc_not : c ∉ subFieldHalf E m) :
    Function.IsAPN
      (relativeTracePairFn m a (fun y ↦ b * y ^ (2 ^ i + 1)) (fun y ↦ c * y ^ (2 ^ m + 1))) := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [isAPN_relativeTracePairFn_iff hE ha
    (algebraicDegree_monomial_two_pow_add_one_le hE b i)
    (algebraicDegree_monomial_two_pow_add_one_le hE c m)
    (by simp [zero_pow (Nat.succ_ne_zero _)]) (by simp [zero_pow (Nat.succ_ne_zero _)])]
  intro d hd0 x hmemF hmemG
  have hqd : ∀ (k : ℕ) (u : E),
      quadDelta (fun y : E ↦ u * y ^ (2 ^ k + 1)) d x =
        u * d ^ (2 ^ k + 1) * (x + x ^ (2 ^ k)) := fun k u ↦ by
    simp only [quadDelta_apply, pow_succ, mul_pow, add_pow_two_pow']
    linear_combination (u * d ^ (2 ^ k) * d * (x ^ (2 ^ k) * x + 1)) * CharTwo.two_eq_zero (R := E)
  rw [hqd i b] at hmemF; rw [hqd m c] at hmemG
  have hx_mem : x ∈ subFieldHalf E m := by
    by_contra hx_not
    have hxq0 : x + x ^ (2 ^ m) ≠ 0 :=
      fun h ↦ hx_not (mem_subFieldHalf.mpr (CharTwo.add_eq_zero.mp h).symm)
    have hc_eq : c = (c * d ^ (2 ^ m + 1) * (x + x ^ (2 ^ m))) /
        (d ^ (2 ^ m + 1) * (x + x ^ (2 ^ m))) := by
      field_simp [pow_ne_zero (2 ^ m + 1) hd0, hxq0]
    exact hc_not (hc_eq ▸ div_mem hmemG
      (mul_mem (pow_two_pow_add_one_mem_subFieldHalf' hE d) (relTraceHalf_mem_subFieldHalf hE x)))
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hx0, hx1⟩
  have hxi0 : x + x ^ (2 ^ i) ≠ 0 := by
    intro h
    rcases pow_two_pow_subFieldHalf_coprime hx_mem hi_cop
        (CharTwo.add_eq_zero.mp h).symm with rfl | rfl
    · exact hx0 rfl
    · exact hx1 rfl
  have hxi_cube : IsCube (x + x ^ (2 ^ i)) :=
    isCube_of_mem_subFieldHalf hm hE (add_mem hx_mem (pow_mem hx_mem (2 ^ i)))
  have hd_cube : IsCube (d ^ (2 ^ i + 1)) := by
    obtain ⟨t, ht⟩ := three_dvd_two_pow_add_one_of_odd' hi_odd
    exact ⟨d ^ t, by rw [← pow_mul, mul_comm t 3, ← ht]⟩
  have hb_eq : b = (b * d ^ (2 ^ i + 1) * (x + x ^ (2 ^ i))) /
      (d ^ (2 ^ i + 1) * (x + x ^ (2 ^ i))) := by
    field_simp [pow_ne_zero (2 ^ i + 1) hd0, hxi0]
  exact hb_nc (hb_eq ▸ (isCube_of_mem_subFieldHalf hm hE hmemF).div (hd_cube.mul hxi_cube))

/-- `relativeTracePairFn m a (fun y ↦ b * y ^ (2 ^ i + 1)) (fun y ↦ c * y ^ (2 ^ m + 1))` is
EA-equivalent over `ZMod 2` to `f10FamilyFn m d₀ b i` with
`d₀ = a ^ (2 ^ m - 1) * (c + c ^ (2 ^ m)) ∉ subFieldHalf E m`. -/
theorem isEAEquiv_goldTypeGeneralM_f10 {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (i : ℕ) {a b c : E}
    (ha : a ∉ subFieldHalf E m) (hc : c ∉ subFieldHalf E m) :
    Function.IsEAEquiv
        (relativeTracePairFn m a (fun y ↦ b * y ^ (2 ^ i + 1)) (fun y ↦ c * y ^ (2 ^ m + 1)))
        (f10FamilyFn m (a ^ (2 ^ m - 1) * (c + c ^ (2 ^ m))) b i) ∧
      a ^ (2 ^ m - 1) * (c + c ^ (2 ^ m)) ∉ subFieldHalf E m := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ zero_mem _)
  have ha_pow : a ^ (2 ^ m) = a * a ^ (2 ^ m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow m 2 (by decide))]
  have hfn_eq : ∀ x : E,
      relativeTracePairFn m a (fun y ↦ b * y ^ (2 ^ i + 1)) (fun y ↦ c * y ^ (2 ^ m + 1)) x =
        a * f10FamilyFn m (a ^ (2 ^ m - 1) * (c + c ^ (2 ^ m))) b i x := fun x ↦ by
    have htr_c : relTraceHalf m (c * x ^ (2 ^ m + 1)) = (c + c ^ (2 ^ m)) * x ^ (2 ^ m + 1) := by
      rw [mul_comm c, relTraceHalf_mul_of_mem (pow_two_pow_add_one_mem_subFieldHalf' hE x),
        relTraceHalf_apply, mul_comm]
    rw [relativeTracePairFn_apply, f10FamilyFn_apply, htr_c, ha_pow]; ring
  refine ⟨?_, ?_⟩
  · let lin : E ≃ₗ[ZMod 2] E :=
      { toFun := fun y ↦ a * y, invFun := fun y ↦ a⁻¹ * y
        left_inv := fun y ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
        right_inv := fun y ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
        map_add' := fun x y ↦ mul_add a x y
        map_smul' := fun k y ↦ by rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]; ring }
    refine ⟨AffineEquiv.refl (ZMod 2) E, lin.toAffineEquiv, 0, fun x ↦ ?_⟩
    simpa [lin] using hfn_eq x
  · intro hmem
    have htr_mem : c + c ^ (2 ^ m) ∈ subFieldHalf E m := relTraceHalf_mem_subFieldHalf hE c
    have htr0 : c + c ^ (2 ^ m) ≠ 0 :=
      fun h0 ↦ hc (mem_subFieldHalf.mpr (CharTwo.add_eq_zero.mp h0).symm)
    have ha_sub_mem : a ^ (2 ^ m - 1) ∈ subFieldHalf E m := by
      rw [← mul_div_cancel_right₀ (a ^ (2 ^ m - 1)) htr0]; exact div_mem hmem htr_mem
    have hq_inv : (a ^ (2 ^ m - 1)) ^ (2 ^ m) * a ^ (2 ^ m - 1) = 1 := by
      have ha_sub_eq : a ^ (2 ^ m - 1) = a ^ (2 ^ m) / a := by
        rw [eq_div_iff ha0, mul_comm, ← ha_pow]
      rw [ha_sub_eq, div_pow, ← pow_mul, ← pow_add, ← two_mul, pow_two_pow_mul_two_eq_self hE]
      field_simp [ha0, pow_ne_zero (2 ^ m) ha0]
    rw [mem_subFieldHalf.mp ha_sub_mem, ← pow_two] at hq_inv
    have ha_sub_one : a ^ (2 ^ m - 1) = 1 := CharTwo.sq_inj.mp (by simpa using hq_inv)
    exact ha (mem_subFieldHalf.mpr (by rw [ha_pow, ha_sub_one, mul_one]))

end RemarkFm

end Papers.arxiv_2101_11535
