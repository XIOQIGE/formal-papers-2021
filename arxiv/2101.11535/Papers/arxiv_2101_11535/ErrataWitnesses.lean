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

public import Papers.arxiv_2101_11535.ConcreteFields
public import Papers.arxiv_2101_11535.GoldType.Theorem31
public import Papers.arxiv_2101_11535.GoldType.Remarks

/-!
# Explicit Counterexamples for Compiled-Source Discrepancies (`GF(2^{14})` and `GF(2^{2m})`)

Machine-checked counterexamples for compiled-source discrepancies in `arXiv:2101.11535v1`:

- `not_goldType_iv_literal_galoisField_two_fourteen`: counterexample over `GaloisField 2 14`
  (`m = 7, s = 5`) disproving the literal condition
  `c / b ^ (2 ^ (2 * s) - 2 ^ s + 1) ∈ subFieldHalf` in Theorem 3.3(iv) (`main.tex`, line 403).
- `not_bhk_remark_literal_params_of_odd` and `not_bhk_remark_literal_params_galoisField_two_two`:
  counterexamples showing that taking `(b, c) = (ω, ω ^ 2)` rather than `(b, c) = (ω ^ 2, ω ^ 2)`
  gives `c ^ 4 / b = ω ∉ subFieldHalf E m` (Remark 3.5, `main.tex`, line 540).
-/

public section

namespace Papers.arxiv_2101_11535

open Polynomial FiniteField

section ConcreteFourteenAndTwo

private def p14 : ℕ := 0x402b

private lemma p14_fermat : gfPow p14 14 2 16384 = 2 :=
  gfPow_of_checkPowTrace [(1, 2), (2, 4), (4, 16), (8, 256), (16, 172), (32, 1147),
    (64, 8069), (128, 4016), (256, 9975), (512, 11328), (1024, 206), (2048, 4223),
    (4096, 14595), (8192, 14065), (16384, 2)] (by decide) rfl (by decide)

private lemma p14_witness_f :
    let z := 2
    let d := 2
    let x := 3184
    let v := gfMul p14 14 (gfMul p14 14 (gfPow p14 14 d 3) z) (x ^^^ gfMul p14 14 x x)
    gfPow p14 14 v 128 = v := by
  dsimp only
  have hv : gfMul p14 14 (gfMul p14 14 (gfPow p14 14 2 3) 2)
      (3184 ^^^ gfMul p14 14 3184 3184) = 2722 := by decide
  rw [hv]
  exact gfPow_of_checkPowTrace [(1, 2722), (2, 11679), (4, 4380), (8, 11690), (16, 5133),
    (32, 9927), (64, 10560), (128, 2722)] (by decide) rfl (by decide)

private lemma p14_witness_g :
    let z := 2
    let c := gfPow p14 14 z 993
    let d := 2
    let x := 3184
    let v := gfMul p14 14 (gfMul p14 14 (gfPow p14 14 d 33) c) (x ^^^ gfPow p14 14 x 32)
    gfPow p14 14 v 128 = v := by
  dsimp only
  have hc : gfPow p14 14 2 993 = 6008 :=
    gfPow_of_checkPowTrace [(1, 2), (3, 8), (7, 128), (15, 86), (31, 8744), (62, 14334),
      (124, 251), (248, 5486), (496, 12910), (993, 6008)] (by decide) rfl (by decide)
  have hd33 : gfPow p14 14 2 33 = 2294 :=
    gfPow_of_checkPowTrace [(1, 2), (2, 4), (4, 16), (8, 256), (16, 172), (33, 2294)]
      (by decide) rfl (by decide)
  have hx32 : gfPow p14 14 3184 32 = 1949 :=
    gfPow_of_checkPowTrace [(1, 3184), (2, 13504), (4, 1971), (8, 3570), (16, 13379),
      (32, 1949)] (by decide) rfl (by decide)
  rw [hc, hd33, hx32]
  have hv : gfMul p14 14 (gfMul p14 14 2294 6008) (3184 ^^^ 1949) = 9970 := by decide
  rw [hv]
  exact gfPow_of_checkPowTrace [(1, 9970), (2, 11345), (4, 463), (8, 4306), (16, 15737),
    (32, 10613), (64, 4019), (128, 9970)] (by decide) rfl (by decide)

private lemma p14_bezout_mask :
    polyMulNat 4111 p14 ^^^ polyMulNat 8648 (gfPow p14 14 2 5461 ^^^ 1) = 1 := by
  have hc : gfPow p14 14 2 5461 = 8648 :=
    gfPow_of_checkPowTrace [(1, 2), (2, 4), (5, 32), (10, 1024), (21, 5504), (42, 9745),
      (85, 12501), (170, 3170), (341, 11171), (682, 7228), (1365, 4492), (2730, 11393),
      (5461, 8648)] (by decide) rfl (by decide)
  rw [hc]; decide

private lemma p199_bezout_mask :
    polyMulNat 82 p14 ^^^ polyMulNat 12321 199 = 1 := by decide

private lemma p3185_bezout_mask :
    polyMulNat 382 p14 ^^^ polyMulNat 3363 3185 = 1 := by decide

/-- Over `GaloisField 2 14` (`m = 7`, `s = 5`, `3 * 5 ≡ 1 [MOD 14]`), there exist
`a ∉ subFieldHalf (GaloisField 2 14) 7`, `b ≠ 0`, `c ≠ 0` with `¬ IsCube b` and
`c / b ^ (2 ^ (2 * 5) - 2 ^ 5 + 1) ∈ subFieldHalf (GaloisField 2 14) 7` for which
`goldPairFn 7 a b c 5` is not APN, refuting the uninverted ratio
`c / b ^ (2 ^ (2 * s) - 2 ^ s + 1)`. -/
theorem not_goldType_iv_literal_galoisField_two_fourteen :
    ∃ a b c : GaloisField 2 14,
      a ∉ subFieldHalf (GaloisField 2 14) 7 ∧
      b ≠ 0 ∧ c ≠ 0 ∧ ¬ IsCube b ∧
      c / b ^ (2 ^ (2 * 5) - 2 ^ 5 + 1) ∈ subFieldHalf (GaloisField 2 14) 7 ∧
      ¬ Function.IsAPN (goldPairFn 7 a b c 5) := by
  have hd14 : (14 : ℕ) ≤ 14 := le_rfl
  have hp14_lt : p14 < 2 ^ (14 + 1) := by decide
  have hp14_bit : p14.testBit 14 = true := by decide
  have h2_14 : (2 : ℕ) < 2 ^ 14 := by omega
  have h3184_14 : (3184 : ℕ) < 2 ^ 14 := by omega
  obtain ⟨z, hz⟩ := exists_root_polyOfMask (p := p14) (d := 14) hd14 (by omega)
    hp14_lt hp14_bit p14_fermat
  have hz0 : z ≠ 0 := by
    intro hz0'
    rw [hz0'] at hz
    have h1 : Polynomial.aeval (0 : GaloisField 2 14) (polyOfMask p14) = 1 :=
      evalMask_zero_eq_one_of_testBit_zero (by decide : p14.testBit 0 = true)
    rw [hz] at h1; exact zero_ne_one h1
  let _ : Fintype (GaloisField 2 14) := Fintype.ofFinite (GaloisField 2 14)
  have hfc : Fintype.card (GaloisField 2 14) = 2 ^ 14 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 14 (by omega)
  have hz_not_cube : ¬ IsCube z := by
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hz0 (by rw [← hy, h0, zero_pow (by omega)])
    have hy16383 : y ^ 16383 = 1 := by
      simpa [hfc] using FiniteField.pow_card_sub_one_eq_one y hy0
    have hz5461 : z ^ 5461 = 1 := by
      rw [← hy, ← pow_mul, show 3 * 5461 = 16383 by rfl, hy16383]
    have hpow := evalMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 hz (n := 5461) (by omega)
    rw [evalMask_two, hz5461] at hpow
    have hlt5461 :=
      (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 (n := 5461) (by omega)).2
    have hxor_lt : (gfPow p14 14 2 5461 ^^^ 1) < 2 ^ 15 :=
      lt_trans (Nat.xor_lt_two_pow hlt5461 (by omega)) (by decide)
    have hne0 := evalMask_ne_zero_of_bezout hp14_lt hxor_lt (by omega) (by omega) p14_bezout_mask hz
    apply hne0
    rw [evalMask_xor, evalMask_one, ← hpow, CharTwo.add_self_eq_zero]
  have hz_not_sub : z ∉ subFieldHalf (GaloisField 2 14) 7 := by
    rw [mem_subFieldHalf]
    intro h128
    have h127 : z ^ 127 = 1 := by
      have h128' : z ^ 127 * z = 1 * z := by simpa [pow_succ, one_mul] using h128
      exact mul_right_cancel₀ hz0 h128'
    have h5461 : z ^ 5461 = 1 := by
      rw [show 5461 = 127 * 43 by rfl, pow_mul, h127, one_pow]
    refine hz_not_cube ⟨z ^ 3641, ?_⟩
    rw [← pow_mul, show 3641 * 3 = 5461 * 2 + 1 by rfl, pow_add, pow_mul, h5461,
      one_pow, one_mul, pow_one]
  let c : GaloisField 2 14 := z ^ (2 ^ (2 * 5) - 2 ^ 5 + 1)
  have hc0 : c ≠ 0 := pow_ne_zero _ hz0
  refine ⟨z, z, c, hz_not_sub, hz0, hc0, hz_not_cube, ?_, ?_⟩
  · rw [div_self (pow_ne_zero _ hz0)]
    exact one_mem _
  · intro hapn
    have hE : Nat.card (GaloisField 2 14) = 2 ^ (2 * 7) := GaloisField.card 2 14 (by omega)
    rw [isAPN_goldPairFn_iff hE hz_not_sub z c 5] at hapn
    let x : GaloisField 2 14 := evalMask z 3184
    have hF : z * z ^ 3 * (x + x ^ 2) ∈ subFieldHalf (GaloisField 2 14) 7 := by
      rw [mem_subFieldHalf, show (2 ^ 7 : ℕ) = 128 by rfl, mul_comm z (z ^ 3)]
      let v := gfMul p14 14 (gfMul p14 14 (gfPow p14 14 2 3) 2) (3184 ^^^ gfMul p14 14 3184 3184)
      have hv_lt : v < 2 ^ 14 := gfMul_lt hd14 hp14_lt hp14_bit
        (gfMul_lt hd14 hp14_lt hp14_bit
          (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 (n := 3) (by omega)).2 h2_14)
        (Nat.xor_lt_two_pow h3184_14 (gfMul_lt hd14 hp14_lt hp14_bit h3184_14 h3184_14))
      have hv_eq : z ^ 3 * z * (x + x ^ 2) = evalMask z v := by
        dsimp only [v, x]
        rw [evalMask_gfMul hd14 hp14_lt hp14_bit
            (gfMul_lt hd14 hp14_lt hp14_bit
              (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 (n := 3) (by omega)).2 h2_14)
            (Nat.xor_lt_two_pow h3184_14 (gfMul_lt hd14 hp14_lt hp14_bit h3184_14 h3184_14)) hz,
          evalMask_gfMul hd14 hp14_lt hp14_bit
            (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14
              (n := 3) (by omega)).2 h2_14 hz,
          evalMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 hz (n := 3) (by omega),
          evalMask_xor,
          evalMask_gfMul hd14 hp14_lt hp14_bit h3184_14 h3184_14 hz,
          evalMask_two, sq]
      rw [hv_eq, ← evalMask_gfPow (by omega) hd14 hp14_lt hp14_bit hv_lt hz (n := 128) (by omega),
        p14_witness_f]
    have hG : c * z ^ (2 ^ 5 + 1) * (x + x ^ (2 ^ 5)) ∈ subFieldHalf (GaloisField 2 14) 7 := by
      rw [mem_subFieldHalf, show (2 ^ 7 : ℕ) = 128 by rfl, show (2 ^ 5 : ℕ) = 32 by rfl,
        mul_comm c (z ^ (32 + 1))]
      have hc_eq : c = z ^ 993 := rfl
      let v := gfMul p14 14 (gfMul p14 14 (gfPow p14 14 2 33) (gfPow p14 14 2 993))
        (3184 ^^^ gfPow p14 14 3184 32)
      have hv_lt : v < 2 ^ 14 := gfMul_lt hd14 hp14_lt hp14_bit
        (gfMul_lt hd14 hp14_lt hp14_bit
          (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 (n := 33) (by omega)).2
          (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 (n := 993) (by omega)).2)
        (Nat.xor_lt_two_pow h3184_14
          (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h3184_14 (n := 32) (by omega)).2)
      have hv_eq : z ^ (32 + 1) * c * (x + x ^ 32) = evalMask z v := by
        dsimp only [v, x]
        rw [hc_eq,
          evalMask_gfMul hd14 hp14_lt hp14_bit
            (gfMul_lt hd14 hp14_lt hp14_bit
              (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 (n := 33) (by omega)).2
              (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 (n := 993) (by omega)).2)
            (Nat.xor_lt_two_pow h3184_14
              (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h3184_14
                (n := 32) (by omega)).2) hz,
          evalMask_gfMul hd14 hp14_lt hp14_bit
            (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 (n := 33) (by omega)).2
            (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 (n := 993) (by omega)).2 hz,
          evalMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 hz (n := 33) (by omega),
          evalMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 hz (n := 993) (by omega),
          evalMask_xor,
          evalMask_gfPow (by omega) hd14 hp14_lt hp14_bit h3184_14 hz (n := 32) (by omega),
          evalMask_two]
      rw [hv_eq, ← evalMask_gfPow (by omega) hd14 hp14_lt hp14_bit hv_lt hz (n := 128) (by omega),
        p14_witness_g]
    rcases hapn z hz0 x hF hG with hx0 | hx1
    · have h3184_eq : evalMask z 3184 = z ^ 4 * evalMask z 199 := by
        have hmul199 : gfMul p14 14 (gfPow p14 14 2 4) 199 = 3184 := by decide
        rw [← hmul199,
          evalMask_gfMul hd14 hp14_lt hp14_bit
            (polyOfMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 (n := 4) (by omega)).2
            (by omega) hz,
          evalMask_gfPow (by omega) hd14 hp14_lt hp14_bit h2_14 hz (n := 4) (by omega),
          evalMask_two]
      have hx0' : evalMask z 3184 = 0 := hx0
      rw [h3184_eq] at hx0'
      rcases mul_eq_zero.mp hx0' with hz4 | h199
      · exact pow_ne_zero 4 hz0 hz4
      · exact evalMask_ne_zero_of_bezout hp14_lt (by omega) (by omega) (by omega)
          p199_bezout_mask hz h199
    · have h3185_zero : evalMask z 3185 = 0 := by
        have h3185 : (3185 : ℕ) = 3184 ^^^ 1 := rfl
        rw [h3185, evalMask_xor, evalMask_one]
        change x + 1 = 0
        rw [hx1]
        exact CharTwo.add_self_eq_zero 1
      exact evalMask_ne_zero_of_bezout hp14_lt (by omega) (by omega) (by omega)
        p3185_bezout_mask hz h3185_zero

private lemma exists_omega_galoisField_two_two :
    ∃ ω : GaloisField 2 2,
      ω ^ 2 + ω + 1 = 0 ∧
      ω ∉ subFieldHalf (GaloisField 2 2) 1 ∧
      ¬ IsCube ω := by
  obtain ⟨ω, hω_root⟩ := exists_root_polyOfMask (p := 7) (d := 2) (by omega) (by omega)
    (by decide) (by decide) (by decide)
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have h7 : polyOfMask 7 = X ^ 2 + X + 1 := by
      have h3 : (7 : ℕ) = 4 ^^^ (2 ^^^ 1) := rfl
      have h4 : polyOfMask 4 = X ^ 2 := by
        have h4s : (4 : ℕ) = 2 <<< 1 := rfl
        rw [h4s, polyOfMask_shiftLeft_one (by omega), polyOfMask_two, sq]
      rw [h3, polyOfMask_xor, polyOfMask_xor, h4, polyOfMask_two, polyOfMask_one, ← add_assoc]
    have hev := hω_root
    rw [h7, map_add, map_add, map_pow, aeval_X, map_one] at hev
    exact hev
  have hω0 : ω ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_add, zero_add] at hω; exact one_ne_zero hω
  have hω1 : ω ≠ 1 := fun h1 ↦ by
    rw [h1, one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hω; exact one_ne_zero hω
  have hω_not : ω ∉ subFieldHalf (GaloisField 2 2) 1 := by
    rw [mem_subFieldHalf, pow_one]
    intro h2
    have h2' : ω ^ 2 + ω = 0 := CharTwo.add_eq_zero.mpr h2
    rw [h2', zero_add] at hω
    exact one_ne_zero hω
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hfc : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by omega)
  have hω_nc : ¬ IsCube ω := by
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hω0 (by rw [← hy, h0, zero_pow (by omega)])
    have hy3 : y ^ 3 = 1 := by
      simpa [hfc] using FiniteField.pow_card_sub_one_eq_one y hy0
    exact hω1 (by rw [← hy, hy3])
  exact ⟨ω, hω, hω_not, hω_nc⟩

/-- In any field `E` of characteristic `2` containing `ω` with `ω ^ 2 + ω + 1 = 0`, for any `Odd m`
one has `(ω ^ 2) ^ 4 / ω ∉ subFieldHalf E m` (whereas taking `b = c = ω ^ 2` gives `c ^ 4 / b = 1`).
-/
theorem not_bhk_remark_literal_params_of_odd {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : Odd m) {ω : E} (hω : ω ^ 2 + ω + 1 = 0) :
    (ω ^ 2) ^ 4 / ω ∉ subFieldHalf E m := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hω0 : ω ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_add, zero_add] at hω; exact one_ne_zero hω
  have hω1 : ω ≠ 1 := fun h1 ↦ by
    rw [h1, one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hω; exact one_ne_zero hω
  have hω3 : ω ^ 3 = 1 :=
    sub_eq_zero.mp (by linear_combination (ω - 1) * hω : ω ^ 3 - 1 = 0)
  have hcalc : (ω ^ 2) ^ 4 / ω = ω := by
    apply mul_right_cancel₀ hω0
    rw [div_mul_cancel₀ _ hω0]
    calc (ω ^ 2) ^ 4 = (ω ^ 3) ^ 2 * ω ^ 2 := by ring
      _ = ω ^ 2 := by rw [hω3, one_pow, one_mul]
      _ = ω * ω := sq ω
  rw [hcalc, mem_subFieldHalf]
  have hpow : ∀ k : ℕ, ω ^ (2 ^ (2 * k + 1)) = ω ^ 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, add_right_comm, pow_add, pow_mul, ih,
        show (ω ^ 2) ^ (2 ^ 2) = (ω ^ 3) ^ 2 * ω ^ 2 by ring, hω3, one_pow, one_mul]
  rcases hm with ⟨k, rfl⟩
  rw [hpow k]
  exact fun h ↦ hω1 (mul_left_cancel₀ hω0 (by rw [← sq, h, mul_one]))

/-- Over `GaloisField 2 2`, there exist non-cube `b` and `c = b ^ 2` with
`c ^ 4 / b ∉ subFieldHalf (GaloisField 2 2) 1`. -/
theorem not_bhk_remark_literal_params_galoisField_two_two :
    ∃ b c : GaloisField 2 2,
      ¬ IsCube b ∧ c = b ^ 2 ∧ c ^ 4 / b ∉ subFieldHalf (GaloisField 2 2) 1 := by
  obtain ⟨ω, hω, _, hω_nc⟩ := exists_omega_galoisField_two_two
  exact ⟨ω, ω ^ 2, hω_nc, rfl, not_bhk_remark_literal_params_of_odd ⟨0, rfl⟩ hω⟩

end ConcreteFourteenAndTwo

end Papers.arxiv_2101_11535
