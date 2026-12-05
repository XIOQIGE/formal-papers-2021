module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Celis, Paulo Almeida, "Binary
   quadratic forms and the factorization method of Gauss", arXiv:2103.17036 (v1),
   https://arxiv.org/abs/2103.17036. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17036.Defs

import Papers.arxiv_2103_17036.Composition
import Papers.arxiv_2103_17036.Equivalence
import Papers.arxiv_2103_17036.Genus
import Papers.arxiv_2103_17036.PosReduction

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Genus Quadratic Residues and Composition Power Classes (`arXiv:2103.17036v1`, Section 2)

This module formalizes the theoretical core of Section 2 of Celis and Almeida: existence of
characteristic numbers for primitive Gauss forms of nonzero determinant, the genus quadratic-residue
theorem (`AA₁, AC₁, A₁C, CC₁` are quadratic residues modulo `m ∣ D`), period quadratic residues,
coprime representations by properly primitive forms, genus and character multiplication under Gauss
composition, and the class-power genus theorem for `n C`.

## Main declarations

* `Papers.arxiv_2103_17036.exists_isCharacteristicNumber`: existence of a characteristic number.
* `Papers.arxiv_2103_17036.isQuadRes_mul_of_sameGenus` and
  `Papers.arxiv_2103_17036.isQuadRes_a_mul_reductionStep_iterate`: genus and period quadratic
  residues (`main.tex:1088-1090`).
* `Papers.arxiv_2103_17036.exists_eval_isCoprime_of_isPrimitive`: every properly primitive form
  represents an integer coprime to any nonzero modulus.
* `Papers.arxiv_2103_17036.isGaussForm_of_isCompositeOf`,
  `Papers.arxiv_2103_17036.genus_comp_laws`, `Papers.arxiv_2103_17036.InPowerClass`,
  `Papers.arxiv_2103_17036.genus_of_inPowerClass`,
  `Papers.arxiv_2103_17036.isQuadRes_of_inPowerClass`, and
  `Papers.arxiv_2103_17036.not_exists_same_det_composite_two_one_two`: character multiplication,
  class-power genus law, and the improperly primitive `(2, 1, 2)` counterexample
  (`main.tex:641-643, 1245-1249`).
* `Papers.arxiv_2103_17036.exists_gaussForm_three_of_mod_three_eq_two` and
  `Papers.arxiv_2103_17036.ex_det_neg_two_principal`: existence of primitive `(3, 1, c)` forms
  when `D ≡ 2 (mod 3)` and the `D = 2` principal-class boundary witness (`main.tex:1249`).

## Source correspondence

* `main.tex` (`arXiv:2103.17036v1`), lines 1088–1092 and 1245–1250
  (including the `kM ≡ 2 (mod 3)` remark at line 1249).
-/

public section

namespace Papers.arxiv_2103_17036

open Matrix TauCeti TauCeti.BinaryQuadraticForm

/-! ### Private arithmetic and character helpers -/

private theorem isQuadRes_of_dvd_mod {d m a : ℤ} (hd : d ∣ m) (ha : IsQuadRes m a) :
    IsQuadRes d a := by
  obtain ⟨x, hx⟩ := isQuadRes_iff.mp ha
  exact isQuadRes_iff.mpr ⟨x, hx.of_dvd hd⟩

private theorem isQuadRes_strip_sq_coprime {m p a : ℤ} (hcop : IsCoprime p m)
    (h : IsQuadRes m (p ^ 2 * a)) : IsQuadRes m a := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨x, hx⟩ := isQuadRes_iff.mp h
  refine isQuadRes_iff.mpr ⟨u * x, ?_⟩
  have hup : u * p ≡ 1 [ZMOD m] := Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -huv⟩
  calc (u * x) ^ 2 = u ^ 2 * x ^ 2 := by ring
    _ ≡ u ^ 2 * (p ^ 2 * a) [ZMOD m] := hx.mul_left (u ^ 2)
    _ = (u * p) ^ 2 * a := by ring
    _ ≡ 1 ^ 2 * a [ZMOD m] := (hup.pow 2).mul_right a
    _ = a := by ring

private theorem isQuadRes_prime_iff_isSquare' {p : ℕ} (hp : p.Prime) (a : ℤ) :
    IsQuadRes (p : ℤ) a ↔ IsSquare (a : ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [isQuadRes_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, by rw [← (ZMod.intCast_eq_intCast_iff _ a p).2 hx, Int.cast_pow, sq]⟩,
    fun ⟨r, hr⟩ ↦ ⟨r.val, (ZMod.intCast_eq_intCast_iff _ a p).1
      (by push_cast; rw [ZMod.natCast_zmod_val, sq, ← hr])⟩⟩

private theorem isQuadRes_prime_iff_legendreSym' {p : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : IsQuadRes (p : ℤ) a ↔ legendreSym p a = 1 :=
  (isQuadRes_prime_iff_isSquare' Fact.out a).trans
    (legendreSym.eq_one_iff p fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)).symm

private theorem isQuadRes_mul_prime_iff' {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    IsQuadRes (p : ℤ) (a * b) ↔ (IsQuadRes (p : ℤ) a ↔ IsQuadRes (p : ℤ) b) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isQuadRes_prime_iff_legendreSym' (fun hd ↦ (Int.Prime.dvd_mul' hp hd).elim ha hb),
    isQuadRes_prime_iff_legendreSym' ha, isQuadRes_prime_iff_legendreSym' hb, legendreSym.mul]
  have h1 : (a : ZMod p) ≠ 0 := fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have h2 : (b : ZMod p) ≠ 0 := fun h ↦ hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
  rcases legendreSym.eq_one_or_neg_one p h1 with r1 | r1 <;>
    rcases legendreSym.eq_one_or_neg_one p h2 with r2 | r2 <;> simp [r1, r2]

private theorem dvd_of_modEq_of_dvd {a b m d : ℤ} (hm : a ≡ b [ZMOD m]) (hdm : d ∣ m)
    (hda : d ∣ a) : d ∣ b := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm
  have hdm' : d ∣ b - a := hdm.trans ⟨k, by linarith⟩
  simpa using dvd_add hdm' hda

private theorem isProperlyEquiv_reductionStep {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet : gaussDet f ≠ 0) : IsProperlyEquiv f f.reductionStep :=
  (isProperlyEquiv_iff_exists_specialLinearGroup hf hdet).mpr
    (MulAction.mem_orbit_iff.mp (reductionStep_mem_orbit f))

private theorem iterate_reductionStep_isProperlyEquiv' {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hdet : gaussDet f ≠ 0) :
    ∀ n : ℕ, IsProperlyEquiv f (reductionStep^[n] f)
  | 0 => IsProperlyEquiv.refl f
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have hn := iterate_reductionStep_isGaussForm hf n
    have hdn := iterate_reductionStep_gaussDet hf n
    exact (iterate_reductionStep_isProperlyEquiv' hf hdet n).trans
      (isProperlyEquiv_reductionStep hn (hdn.symm ▸ hdet))

private theorem isEquiv_of_isProperlyEquiv {f g : BinaryQuadraticForm ℤ}
    (heq : IsProperlyEquiv f g) : IsEquiv f g := by
  rw [isProperlyEquiv_iff] at heq
  rw [isEquiv_iff]
  obtain ⟨M₁, _, hM₁⟩ := isProperlyContainedIn_iff.mp heq.1
  obtain ⟨M₂, _, hM₂⟩ := isProperlyContainedIn_iff.mp heq.2
  exact ⟨isContainedIn_iff.mpr ⟨M₁, hM₁⟩, isContainedIn_iff.mpr ⟨M₂, hM₂⟩⟩

/-! ### Existence of characteristic numbers and the Genus QR theorem (`main.tex:1088-1090`) -/

private noncomputable def nonSquareZMod (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ZMod p :=
  have : Fact p.Prime := ⟨hp⟩
  Classical.choose (FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2))

private theorem nonSquareZMod_spec (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ IsSquare (nonSquareZMod p hp hp2) :=
  have : Fact p.Prime := ⟨hp⟩
  Classical.choose_spec (FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2))

/-- Every primitive Gauss form of nonzero determinant admits a characteristic number `M`. -/
theorem exists_isCharacteristicNumber {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hprim : IsGaussPrimitive f) (hdet : gaussDet f ≠ 0) :
    ∃ M : ℤ, IsCharacteristicNumber M f := by
  classical
  let D : ℕ := (gaussDet f).natAbs
  have hD0 : D ≠ 0 := Int.natAbs_ne_zero.mpr hdet
  let sNat (p : ℕ) : ℕ := if p = 2 then 8 else p
  have hs_pos (p : ℕ) (hp : p ∈ D.primeFactors) : 0 < sNat p := by
    by_cases hp2 : p = 2
    · simp [sNat, hp2]
    · simp [sNat, hp2, (Nat.prime_of_mem_primeFactors hp).pos]
  have hpair : (D.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime sNat) := by
    intro p hp q hq hpq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    by_cases hp2 : p = 2
    · have hq2 : q ≠ 2 := fun h ↦ hpq (hp2.trans h.symm)
      simp only [Function.onFun, sNat, hp2, hq2, ↓reduceIte]
      exact Nat.Coprime.pow_left 3 (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun hd ↦ hq2 ((Nat.dvd_prime hqp).mp hd |>.resolve_left (by decide)).symm))
    · by_cases hq2 : q = 2
      · simp only [Function.onFun, sNat, hp2, hq2, ↓reduceIte]
        exact (Nat.Coprime.pow_left 3 (Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun hd ↦ hp2 ((Nat.dvd_prime hpp).mp hd |>.resolve_left (by decide)).symm))).symm
      · simp only [Function.onFun, sNat, hp2, hq2, ↓reduceIte]
        exact hpp.coprime_iff_not_dvd.mpr fun hd ↦
          hpq ((Nat.dvd_prime hqp).mp hd |>.resolve_left hpp.ne_one)
  have odd_witness (h2 : (2 : ℤ) ∣ gaussDet f) :
      ∃ a₀ : ℤ, (∃ x y : ℤ, f.eval x y = a₀) ∧ Odd a₀ := by
    rcases not_dvd_a_or_not_dvd_c_of_prime_dvd_det hprim Nat.prime_two h2 with ha | hc
    · exact ⟨f.a, ⟨1, 0, eval_one_zero f⟩, Int.not_even_iff_odd.mp fun he ↦
        ha (even_iff_two_dvd.mp he)⟩
    · exact ⟨f.c, ⟨0, 1, eval_zero_one f⟩, Int.not_even_iff_odd.mp fun he ↦
        hc (even_iff_two_dvd.mp he)⟩
  let w (p : ℕ) : ℕ :=
    if hp : p ∈ D.primeFactors then
      if hp2 : p = 2 then
        let h2d : (2 : ℤ) ∣ gaussDet f :=
          Int.natCast_dvd.mpr (by simpa [hp2] using Nat.dvd_of_mem_primeFactors hp)
        let a₀ := Classical.choose (odd_witness h2d)
        (a₀ % 8).toNat
      else if HasPrimeCharRp f p then 1 else
        (nonSquareZMod p (Nat.prime_of_mem_primeFactors hp) hp2).val
    else 0
  let crt := Nat.chineseRemainderOfFinset w sNat D.primeFactors
    (fun p hp ↦ (hs_pos p hp).ne') hpair
  let M : ℤ := crt.1
  have hM_mod (p : ℕ) (hp : p ∈ D.primeFactors) : M ≡ (w p : ℤ) [ZMOD (sNat p : ℤ)] :=
    Int.natCast_modEq_iff.mpr (crt.2 p hp)
  have hcop : IsCoprime M (gaussDet f) := by
    refine Int.isCoprime_iff_nat_coprime.mpr ?_
    change Nat.Coprime crt.1 D
    rw [Nat.coprime_comm]
    refine Nat.coprime_of_dvd fun p hp hdD hdM ↦ ?_
    have hmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdD, hD0⟩
    have hm := hM_mod p hmem
    by_cases hp2 : p = 2
    · subst hp2
      have h2d : (2 : ℤ) ∣ gaussDet f := Int.natCast_dvd.mpr hdD
      have hspec := Classical.choose_spec (odd_witness h2d)
      have hw_odd : Odd (w 2 : ℤ) := by
        have hw_eq : (w 2 : ℤ) = (Classical.choose (odd_witness h2d) % 8 : ℤ) := by
          dsimp only [w]; simp only [hmem, ↓reduceDIte]
          exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
        rw [hw_eq]
        obtain ⟨k, hk⟩ := hspec.2
        exact ⟨(Classical.choose (odd_witness h2d) % 8 - 1) / 2, by omega⟩
      have h2m : (2 : ℤ) ∣ M := Int.natCast_dvd.mpr hdM
      have h2w : (2 : ℤ) ∣ (w 2 : ℤ) :=
        dvd_of_modEq_of_dvd hm (by simp [sNat]) h2m
      exact Int.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2w) hw_odd
    · have hpm : (p : ℤ) ∣ M := Int.natCast_dvd.mpr hdM
      have hpw : (p : ℤ) ∣ (w p : ℤ) :=
        dvd_of_modEq_of_dvd hm (by simp [sNat, hp2]) hpm
      by_cases hRp : HasPrimeCharRp f p
      · have hw1 : w p = 1 := by
          dsimp only [w]; simp only [hmem, hp2, hRp, ↓reduceDIte, ↓reduceIte]
        rw [hw1, Nat.cast_one] at hpw
        exact hp.not_dvd_one (Int.natCast_dvd.mp hpw)
      · have : NeZero p := ⟨hp.ne_zero⟩
        let x := nonSquareZMod p hp hp2
        have hx : ¬ IsSquare x := nonSquareZMod_spec p hp hp2
        have hwx : w p = x.val := by
          dsimp only [w]; simp only [hmem, hp2, hRp, ↓reduceDIte, ↓reduceIte]; rfl
        rw [hwx] at hpw
        have hxz : x = 0 := by
          have : ((x.val : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff x.val p).mpr (Int.natCast_dvd.mp hpw)
          simpa [ZMod.natCast_zmod_val] using this
        exact hx ⟨0, by simp [hxz]⟩
  refine ⟨M, isCharacteristicNumber_iff.mpr ⟨hf, hprim, hdet, hcop, ?_, ?_, ?_⟩⟩
  · intro p hp hp2 hdvd
    have hmem : p ∈ D.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hdvd, hD0⟩
    have hm : M ≡ (w p : ℤ) [ZMOD p] := by simpa [sNat, hp2] using hM_mod p hmem
    have hqr_eq : IsQuadRes p M ↔ IsQuadRes p (w p : ℤ) := by
      rw [isQuadRes_iff, isQuadRes_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.trans hm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.trans hm.symm⟩⟩
    rw [hqr_eq]
    by_cases hRp : HasPrimeCharRp f p
    · have hw1 : w p = 1 := by
        dsimp only [w]; simp only [hmem, hp2, hRp, ↓reduceDIte, ↓reduceIte]
      rw [hw1, Nat.cast_one]
      exact iff_of_true hRp (isQuadRes_iff.mpr ⟨1, by simp [Int.ModEq]⟩)
    · have : NeZero p := ⟨hp.ne_zero⟩
      let x := nonSquareZMod p hp hp2
      have hx : ¬ IsSquare x := nonSquareZMod_spec p hp hp2
      have hwx : w p = x.val := by
        dsimp only [w]; simp only [hmem, hp2, hRp, ↓reduceDIte, ↓reduceIte]; rfl
      rw [hwx]
      refine iff_of_false hRp fun hq ↦ hx ?_
      have hs := (isQuadRes_prime_iff_isSquare' hp (x.val : ℤ)).mp hq
      simpa [ZMod.natCast_zmod_val] using hs
  · intro hd4
    have hd2 : (2 : ℤ) ∣ gaussDet f := dvd_trans (by decide : (2 : ℤ) ∣ 4) hd4
    have hmem : 2 ∈ D.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, Int.natCast_dvd.mp hd2, hD0⟩
    have h2d : (2 : ℤ) ∣ gaussDet f := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hmem)
    have ha0 := Classical.choose_spec (odd_witness h2d)
    let a₀ := Classical.choose (odd_witness h2d)
    have hw2 : (w 2 : ℤ) = a₀ % 8 := by
      dsimp only [w]; simp only [hmem, ↓reduceDIte]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have hM4 : M % 4 = a₀ % 4 := by
      have hm8 : M % 8 = (w 2 : ℤ) % 8 := by simpa [Int.ModEq, sNat] using hM_mod 2 hmem
      rw [hw2] at hm8; omega
    rw [hM4]
    refine ⟨fun h1 ↦ (hasMod4Char_iff.mp h1) a₀ ha0.1 ha0.2, fun ha4 ↦ ?_⟩
    rcases mod4_char_of_four_dvd hf hd4 with h1 | h3
    · exact h1
    · have := (hasMod4Char_iff.mp h3) a₀ ha0.1 ha0.2; omega
  · intro hd8 r hr
    have hd2 : (2 : ℤ) ∣ gaussDet f := dvd_trans (by decide : (2 : ℤ) ∣ 8) hd8
    have hmem : 2 ∈ D.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, Int.natCast_dvd.mp hd2, hD0⟩
    have h2d : (2 : ℤ) ∣ gaussDet f := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hmem)
    have ha0 := Classical.choose_spec (odd_witness h2d)
    let a₀ := Classical.choose (odd_witness h2d)
    have hw2 : (w 2 : ℤ) = a₀ % 8 := by
      dsimp only [w]; simp only [hmem, ↓reduceDIte]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have hM8 : M % 8 = a₀ % 8 := by
      have hm8 : M % 8 = (w 2 : ℤ) % 8 := by simpa [Int.ModEq, sNat] using hM_mod 2 hmem
      rw [hw2] at hm8; omega
    have hr8 : r % 8 = r := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> norm_num
    rw [hM8]
    refine ⟨fun hr' ↦ by simpa [hr8] using (hasMod8Char_iff.mp hr') a₀ ha0.1 ha0.2,
      fun ha8 ↦ ?_⟩
    rcases mod8_char_of_eight_dvd hf hd8 with h1 | h3 | h5 | h7
    · exact hasMod8Char_iff.mpr fun m hm ho ↦ by
        have := (hasMod8Char_iff.mp h1) m hm ho
        have := (hasMod8Char_iff.mp h1) a₀ ha0.1 ha0.2; omega
    · exact hasMod8Char_iff.mpr fun m hm ho ↦ by
        have := (hasMod8Char_iff.mp h3) m hm ho
        have := (hasMod8Char_iff.mp h3) a₀ ha0.1 ha0.2; omega
    · exact hasMod8Char_iff.mpr fun m hm ho ↦ by
        have := (hasMod8Char_iff.mp h5) m hm ho
        have := (hasMod8Char_iff.mp h5) a₀ ha0.1 ha0.2; omega
    · exact hasMod8Char_iff.mpr fun m hm ho ↦ by
        have := (hasMod8Char_iff.mp h7) m hm ho
        have := (hasMod8Char_iff.mp h7) a₀ ha0.1 ha0.2; omega

/-- Section 2 Genus QR Theorem (`main.tex:1088`): if two Gauss forms `f₁, f₂` lie in the same
genus and `m ∣ gaussDet f₁` (e.g. `gaussDet f₁ = ± k M`), then `f₁.a * f₂.a`, `f₁.a * f₂.c`,
`f₂.a * f₁.c`, and `f₁.c * f₂.c` are quadratic residues modulo `m`. -/
theorem isQuadRes_mul_of_sameGenus {f₁ f₂ : BinaryQuadraticForm ℤ} (hf₁ : IsGaussForm f₁)
    (hf₂ : IsGaussForm f₂) (hgen : SameGenus f₁ f₂) {m : ℤ} (hm : m ∣ gaussDet f₁) :
    IsQuadRes m (f₁.a * f₂.a) ∧ IsQuadRes m (f₁.a * f₂.c) ∧
      IsQuadRes m (f₂.a * f₁.c) ∧ IsQuadRes m (f₁.c * f₂.c) := by
  have hprim₁ := (sameGenus_iff.mp hgen).2.2.2.2.1
  have hdet₁ := (sameGenus_iff.mp hgen).2.2.2.1
  have hdeq := (sameGenus_iff.mp hgen).2.2.1
  obtain ⟨M, hchar₁⟩ := exists_isCharacteristicNumber hf₁ hprim₁ hdet₁
  have hchar₂ : IsCharacteristicNumber M f₂ :=
    (isCharacteristicNumber_iff_of_sameGenus hgen).mp hchar₁
  obtain ⟨_, hcop₁, hform₁⟩ :=
    scaledFormIsQuadResMod_iff.mp (scaledFormIsQuadResMod_of_isCharacteristicNumber hf₁ hchar₁)
  obtain ⟨_, _, hform₂⟩ :=
    scaledFormIsQuadResMod_iff.mp (scaledFormIsQuadResMod_of_isCharacteristicNumber hf₂ hchar₂)
  obtain ⟨_, g₁, h₁, hg₁, _, hh₁⟩ := formIsQuadResMod_iff.mp hform₁
  obtain ⟨_, g₂, h₂, hg₂, _, hh₂⟩ := formIsQuadResMod_iff.mp hform₂
  rw [smul_a', smul_eq_mul] at hg₁ hg₂
  rw [smul_c', smul_eq_mul] at hh₁ hh₂
  have hg₂' : g₂ ^ 2 ≡ M * f₂.a [ZMOD gaussDet f₁] := hdeq ▸ hg₂
  have hh₂' : h₂ ^ 2 ≡ M * f₂.c [ZMOD gaussDet f₁] := hdeq ▸ hh₂
  have finish {u v A B : ℤ} (hu : u ^ 2 ≡ M * A [ZMOD gaussDet f₁])
      (hv : v ^ 2 ≡ M * B [ZMOD gaussDet f₁]) : IsQuadRes m (A * B) := by
    have hprod : (u * v) ^ 2 ≡ M ^ 2 * (A * B) [ZMOD gaussDet f₁] := by
      rw [show (u * v) ^ 2 = u ^ 2 * v ^ 2 by ring,
        show M ^ 2 * (A * B) = (M * A) * (M * B) by ring]
      exact hu.mul hv
    exact isQuadRes_of_dvd_mod hm
      (isQuadRes_strip_sq_coprime hcop₁ (isQuadRes_iff.mpr ⟨u * v, hprod⟩))
  exact ⟨finish hg₁ hg₂', finish hg₁ hh₂',
    by rw [mul_comm]; exact finish hh₁ hg₂', finish hh₁ hh₂'⟩

/-- Section 2 Period QR Theorem (`main.tex:1090`): if `f` is a Gauss-primitive form of nonzero
determinant `D` and `m ∣ D`, every iterate `f' = reductionStep^[n] f` lies in `SameGenus f f'`,
making `f.a * f'.a` and `f.a * f'.c` quadratic residues modulo `m`. -/
theorem isQuadRes_a_mul_reductionStep_iterate {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hprim : IsGaussPrimitive f) (hdet : gaussDet f ≠ 0) {m : ℤ} (hm : m ∣ gaussDet f) (n : ℕ) :
    SameGenus f (reductionStep^[n] f) ∧
      IsQuadRes m (f.a * (reductionStep^[n] f).a) ∧
      IsQuadRes m (f.a * (reductionStep^[n] f).c) := by
  have heqv := isEquiv_of_isProperlyEquiv (iterate_reductionStep_isProperlyEquiv' hf hdet n)
  have hgen := sameGenus_of_isEquiv hf hdet hprim heqv
  have hqr := isQuadRes_mul_of_sameGenus hf (iterate_reductionStep_isGaussForm hf n) hgen hm
  exact ⟨hgen, hqr.1, hqr.2.1⟩

/-! ### Character multiplication under composition and class powers (`main.tex:1245-1249`) -/

/-- Any properly primitive form (`f.IsPrimitive`, i.e., `gcd(f.a, f.b, f.c) = 1`) represents an
integer coprime to any given positive natural modulus `q`. -/
theorem exists_eval_isCoprime_of_isPrimitive {f : BinaryQuadraticForm ℤ} (hprim : f.IsPrimitive)
    {q : ℕ} (hq : q ≠ 0) : ∃ x y : ℤ, IsCoprime (f.eval x y) (q : ℤ) := by
  classical
  have hgcd : Int.gcd f.a (Int.gcd f.b f.c) = 1 := by
    simpa [isPrimitive_iff, content_def] using hprim
  have hpair : (q.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp r hr hpr
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr fun hd ↦ hpr
      ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hr)).mp hd |>.resolve_left
        (Nat.prime_of_mem_primeFactors hp).ne_one)
  have loc (p : ℕ) (hp : p ∈ q.primeFactors) :
      ∃ xy : ℕ × ℕ, ¬ (p : ℤ) ∣ f.eval xy.1 xy.2 := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases ha : (p : ℤ) ∣ f.a
    · by_cases hc : (p : ℤ) ∣ f.c
      · have hb : ¬ (p : ℤ) ∣ f.b := fun hb ↦ hpp.ne_one (Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd
          (Int.natCast_dvd.mp ha) (Nat.dvd_gcd (Int.natCast_dvd.mp hb)
            (Int.natCast_dvd.mp hc))))
        refine ⟨(1, 1), fun hdv ↦ hb ?_⟩
        rw [eval_def] at hdv
        have hsum : (p : ℤ) ∣ f.a * 1 ^ 2 + f.b * 1 * 1 + f.c * 1 ^ 2 - (f.a + f.c) :=
          dvd_sub hdv (dvd_add ha hc)
        simpa [show f.a * 1 ^ 2 + f.b * 1 * 1 + f.c * 1 ^ 2 - (f.a + f.c) = f.b by ring] using
          hsum
      · exact ⟨(0, 1), by simpa [eval_zero_one] using hc⟩
    · exact ⟨(1, 0), by simpa [eval_one_zero] using ha⟩
  let wx (p : ℕ) := if hp : p ∈ q.primeFactors then (loc p hp).choose.1 else 0
  let wy (p : ℕ) := if hp : p ∈ q.primeFactors then (loc p hp).choose.2 else 0
  let cx := Nat.chineseRemainderOfFinset wx id q.primeFactors
    (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero) hpair
  let cy := Nat.chineseRemainderOfFinset wy id q.primeFactors
    (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero) hpair
  refine ⟨cx.1, cy.1, Int.isCoprime_iff_nat_coprime.mpr ?_⟩
  rw [Nat.coprime_comm]
  refine Nat.coprime_of_dvd fun p hp hdq hdv ↦ ?_
  have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdq, hq⟩
  have hwx : wx p = (loc p hmem).choose.1 := by dsimp only [wx]; simp only [hmem, ↓reduceDIte]
  have hwy : wy p = (loc p hmem).choose.2 := by dsimp only [wy]; simp only [hmem, ↓reduceDIte]
  have hx : ((cx.1 : ℕ) : ZMod p) = ((loc p hmem).choose.1 : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (by simpa using (cx.2 p hmem).trans (hwx ▸ Nat.ModEq.refl _))
  have hy : ((cy.1 : ℕ) : ZMod p) = ((loc p hmem).choose.2 : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (by simpa using (cy.2 p hmem).trans (hwy ▸ Nat.ModEq.refl _))
  have h0 : ((f.eval cx.1 cy.1 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr (by simpa using hdv))
  have hev : ((f.eval cx.1 cy.1 : ℤ) : ZMod p) =
      ((f.eval (loc p hmem).choose.1 (loc p hmem).choose.2 : ℤ) : ZMod p) := by
    rw [eval_def, eval_def]; push_cast; rw [hx, hy]
  rw [hev, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact (loc p hmem).choose_spec h0

private theorem bqf_ext_eval {f g : BinaryQuadraticForm ℤ}
    (h : ∀ x y : ℤ, f.eval x y = g.eval x y) : f = g := by
  have h10 := h 1 0; have h01 := h 0 1; have h11 := h 1 1
  simp only [eval_def] at h10 h01 h11; ext <;> linarith

/-- Every composite `F` of two Gauss forms `f₁, f₂` is itself a Gauss form (`2 ∣ F.b`). -/
theorem isGaussForm_of_isCompositeOf {F f₁ f₂ : BinaryQuadraticForm ℤ} (hf₁ : IsGaussForm f₁)
    (hf₂ : IsGaussForm f₂) (hcomp : IsCompositeOf F f₁ f₂) : IsGaussForm F := by
  obtain ⟨p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, htrans, hgcd⟩ := isCompositeOf_iff.mp hcomp
  rw [isGaussForm_iff]
  by_contra hodd
  have hFd : F.discrim % 2 = 1 := by
    have hb1 : F.b % 2 = 1 := Int.emod_two_ne_zero.mp fun h ↦ hodd (Int.dvd_of_emod_eq_zero h)
    rw [discrim_def, _root_.discrim,
      show F.b = 2 * (F.b / 2) + 1 by omega,
      show (2 * (F.b / 2) + 1) ^ 2 - 4 * F.a * F.c =
        2 * (2 * (F.b / 2) ^ 2 + 2 * (F.b / 2) - 2 * F.a * F.c) + 1 by ring]
    omega
  have h4_left (x₁ y₁ : ℤ) : (2 : ℤ) ∣
      compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * x₁ ^ 2 +
        (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * x₁ * y₁ +
        compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * y₁ ^ 2 := by
    let M : Matrix (Fin 2) (Fin 2) ℤ :=
      !![p₁ * x₁ + p₃ * y₁, p₂ * x₁ + p₄ * y₁; q₁ * x₁ + q₃ * y₁, q₂ * x₁ + q₄ * y₁]
    have heq : substForm M F = f₁.eval x₁ y₁ • f₂ := bqf_ext_eval fun x₂ y₂ ↦ by
      rw [substForm_eval, eval_smul', ← isTransformableWith_iff.mp htrans x₁ y₁ x₂ y₂]
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1 <;> ring
    have hd : F.discrim * M.det ^ 2 = (f₁.eval x₁ y₁) ^ 2 * f₂.discrim := by
      have h1 := congrArg BinaryQuadraticForm.discrim heq
      rw [substForm_def, BinaryQuadraticForm.discrim_adjAct, Matrix.det_adjugate,
        Fintype.card_fin, BinaryQuadraticForm.discrim_smul'] at h1
      simpa [pow_one, mul_comm] using h1
    have h4f2 : (4 : ℤ) ∣ f₂.discrim := by
      rw [← four_mul_gaussDet_eq_discrim hf₂]; exact dvd_mul_right 4 _
    have h4mul : (4 : ℤ) ∣ F.discrim * M.det ^ 2 := hd ▸ dvd_mul_of_dvd_right h4f2 _
    have hm2 : (2 : ℤ) ∣ M.det := by
      by_contra hnd
      have hm1 : M.det % 2 = 1 := Int.emod_two_ne_zero.mp fun h ↦ hnd (Int.dvd_of_emod_eq_zero h)
      have hdm := Int.mul_emod F.discrim (M.det ^ 2) 2
      have hmsq : M.det ^ 2 % 2 = 1 := by
        rw [sq, Int.mul_emod, hm1]; norm_num
      rw [hFd, hmsq] at hdm
      obtain ⟨t, ht⟩ := h4mul
      omega
    rwa [show M.det = compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * x₁ ^ 2 +
        (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * x₁ * y₁ +
        compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * y₁ ^ 2 by
      rw [Matrix.det_fin_two]; simp only [M, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, compP_def, compR_def, compS_def, compU_def]
      ring] at hm2
  have h4_right (x₂ y₂ : ℤ) : (2 : ℤ) ∣
      compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * x₂ ^ 2 +
        (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * x₂ * y₂ +
        compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * y₂ ^ 2 := by
    let M : Matrix (Fin 2) (Fin 2) ℤ :=
      !![p₁ * x₂ + p₂ * y₂, p₃ * x₂ + p₄ * y₂; q₁ * x₂ + q₂ * y₂, q₃ * x₂ + q₄ * y₂]
    have heq : substForm M F = f₂.eval x₂ y₂ • f₁ := bqf_ext_eval fun x₁ y₁ ↦ by
      rw [substForm_eval, eval_smul', mul_comm (f₂.eval x₂ y₂),
        ← isTransformableWith_iff.mp htrans x₁ y₁ x₂ y₂]
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1 <;> ring
    have hd : F.discrim * M.det ^ 2 = (f₂.eval x₂ y₂) ^ 2 * f₁.discrim := by
      have h1 := congrArg BinaryQuadraticForm.discrim heq
      rw [substForm_def, BinaryQuadraticForm.discrim_adjAct, Matrix.det_adjugate,
        Fintype.card_fin, BinaryQuadraticForm.discrim_smul'] at h1
      simpa [pow_one, mul_comm] using h1
    have h4f1 : (4 : ℤ) ∣ f₁.discrim := by
      rw [← four_mul_gaussDet_eq_discrim hf₁]; exact dvd_mul_right 4 _
    have h4mul : (4 : ℤ) ∣ F.discrim * M.det ^ 2 := hd ▸ dvd_mul_of_dvd_right h4f1 _
    have hm2 : (2 : ℤ) ∣ M.det := by
      by_contra hnd
      have hm1 : M.det % 2 = 1 := Int.emod_two_ne_zero.mp fun h ↦ hnd (Int.dvd_of_emod_eq_zero h)
      have hdm := Int.mul_emod F.discrim (M.det ^ 2) 2
      have hmsq : M.det ^ 2 % 2 = 1 := by
        rw [sq, Int.mul_emod, hm1]; norm_num
      rw [hFd, hmsq] at hdm
      obtain ⟨t, ht⟩ := h4mul
      omega
    rwa [show M.det = compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * x₂ ^ 2 +
        (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * x₂ * y₂ +
        compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * y₂ ^ 2 by
      rw [Matrix.det_fin_two]; simp only [M, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, compQ_def, compR_def, compS_def, compT_def]
      ring] at hm2
  have hP : (2 : ℤ) ∣ compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by simpa using h4_left 1 0
  have hU : (2 : ℤ) ∣ compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by simpa using h4_left 0 1
  have hRS1 : (2 : ℤ) ∣ compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by
    have h11 := h4_left 1 1; simp only [one_pow, mul_one] at h11
    have hs := dvd_sub h11 (dvd_add hP hU)
    simpa [show compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
        (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
        compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ -
        (compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) =
      compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ by ring] using hs
  have hQ : (2 : ℤ) ∣ compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by simpa using h4_right 1 0
  have hT : (2 : ℤ) ∣ compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by simpa using h4_right 0 1
  have hpl := plucker_identity p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  have hRS_mul : (2 : ℤ) ∣ compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by
    have : compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ =
        compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ -
        compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by
      linear_combination hpl
    rw [this]; exact dvd_sub (hQ.mul_right _) (hP.mul_right _)
  have hRS : (2 : ℤ) ∣ compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ∧
      (2 : ℤ) ∣ compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by
    rcases Int.Prime.dvd_mul' Nat.prime_two hRS_mul with hR | hS
    · exact ⟨hR, by simpa using dvd_sub hR hRS1⟩
    · exact ⟨by simpa using dvd_add hRS1 hS, hS⟩
  have hdvd2 : 2 ∣ compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by
    rw [compMinorGcd_def]
    simp only [compP_def, compQ_def, compR_def, compS_def, compT_def, compU_def] at hP hQ hRS hT hU
    exact Nat.dvd_gcd (Int.natCast_dvd.mp hP) (Nat.dvd_gcd (Int.natCast_dvd.mp hQ)
      (Nat.dvd_gcd (Int.natCast_dvd.mp hRS.1) (Nat.dvd_gcd (Int.natCast_dvd.mp hRS.2)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hT) (Int.natCast_dvd.mp hU)))))
  rw [hgcd] at hdvd2
  omega

private theorem isGaussForm_of_isPrimitive_same_det {F f₁ f₂ : BinaryQuadraticForm ℤ}
    (hf₁ : IsGaussForm f₁) (hf₂ : IsGaussForm f₂) (hp₁ : f₁.IsPrimitive) (hp₂ : f₂.IsPrimitive)
    (hdet₁ : gaussDet f₁ = gaussDet f₂) (hdet0 : gaussDet f₁ ≠ 0) (hcomp : IsCompositeOf F f₁ f₂) :
    IsGaussForm F ∧ F.IsPrimitive ∧ gaussDet F = gaussDet f₁ := by
  have hF2 : IsGaussForm F := isGaussForm_of_isCompositeOf hf₁ hf₂ hcomp
  obtain ⟨p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, htrans, hgcd⟩ := isCompositeOf_iff.mp hcomp
  have hD_ne : gaussDet F ≠ 0 := by
    intro h0
    obtain ⟨x₁, y₁, hcop₁⟩ := exists_eval_isCoprime_of_isPrimitive hp₁ (q := 2) (by decide)
    have hodd : Odd (f₁.eval x₁ y₁) :=
      Int.isCoprime_two_right.mp (by simpa using hcop₁)
    have heval0 : f₁.eval x₁ y₁ ≠ 0 := by obtain ⟨k, hk⟩ := hodd; omega
    have hsq := comp_det_sq_left hF2 hf₂ htrans x₁ y₁
    rw [h0, zero_mul, ← hdet₁] at hsq
    exact mul_ne_zero hdet0 (pow_ne_zero 2 heval0) hsq.symm
  have hp_F : F.IsPrimitive := (isPrimitive_iff (f := F)).mpr (by
    rw [content_eq_mul_of_isCompositeOf hF2 hf₁ hf₂ hcomp,
      (isPrimitive_iff (f := f₁)).mp hp₁, (isPrimitive_iff (f := f₂)).mp hp₂, mul_one])
  obtain ⟨α₁, β₁, γ₁, hbez₁⟩ := exists_linearCombination_eq_content f₁
  obtain ⟨α₂, β₂, γ₂, hbez₂⟩ := exists_linearCombination_eq_content f₂
  have hsc := conclusion3_compMinorGcd hF2 hf₁ hf₂ htrans hD_ne hbez₁ hbez₂
  rw [hgcd] at hsc
  have hc1 := conclusion1 hF2 hf₁ hf₂ htrans hD_ne hbez₁ hbez₂
  dsimp only at hc1
  simp only [(isPrimitive_iff (f := f₁)).mp hp₁, (isPrimitive_iff (f := f₂)).mp hp₂,
    Nat.cast_one, one_pow, one_mul] at hc1
  have hk21 : (α₁ * compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
        β₁ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
        γ₁ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) ^ 2 =
      (α₂ * compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
        β₂ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
        γ₂ * compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) ^ 2 := by
    have h1 := hc1.2.2.2.2.2.2.1.symm
    have h2 : gaussDet f₂ = gaussDet F *
        (α₂ * compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
          β₂ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
          γ₂ * compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) ^ 2 := by
      rw [← hdet₁]; exact hc1.2.2.2.2.2.2.2
    exact mul_left_cancel₀ hD_ne (h1.trans h2)
  have habs : (α₁ * compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
        β₁ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
        γ₁ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄).natAbs =
      (α₂ * compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
        β₂ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
        γ₂ * compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄).natAbs :=
    Nat.pow_left_injective (by decide : 2 ≠ 0) (by
      zify; simpa only [Int.natAbs_sq, sq_abs] using hk21)
  have hK1 : (α₁ * compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
        β₁ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
        γ₁ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄).natAbs = 1 := by
    simpa [Int.gcd_eq_natAbs_gcd_natAbs, habs, Nat.gcd_self] using hsc.symm
  have hKsq : (α₁ * compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
        β₁ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
        γ₁ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) ^ 2 = 1 := by
    have hpm : (α₁ * compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
          β₁ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
          γ₁ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) = 1 ∨
        (α₁ * compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
          β₁ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
          γ₁ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) = -1 := by omega
    rcases hpm with h | h <;> simp [h]
  have hdet_eq : gaussDet F = gaussDet f₁ := by
    have := hc1.2.2.2.2.2.2.1; rw [hKsq, mul_one, ← hdet₁] at this; exact this.symm
  exact ⟨hF2, hp_F, hdet_eq⟩

private theorem odd_mod8_cases {z : ℤ} (hz : Odd z) :
    z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by
  obtain ⟨k, rfl⟩ := hz; omega

private theorem mod4_val (g : BinaryQuadraticForm ℤ) (hg : IsGaussForm g)
    (h4 : 4 ∣ gaussDet g ∨ gaussDet g % 4 = 3) (m : ℤ) (hm : ∃ x y, g.eval x y = m)
    (ho : Odd m) : HasMod4Char g 1 ↔ m % 4 = 1 := by
  refine ⟨fun h ↦ (hasMod4Char_iff.mp h) m hm ho, fun hmod ↦ ?_⟩
  rcases h4.elim (mod4_char_of_four_dvd hg) (mod4_char_of_mod_four_eq_three hg) with h1 | h3
  · exact h1
  · have := (hasMod4Char_iff.mp h3) m hm ho; omega

private theorem mod8_val (g : BinaryQuadraticForm ℤ) (hg : IsGaussForm g) (h8 : 8 ∣ gaussDet g)
    (m : ℤ) (hm : ∃ x y, g.eval x y = m) (ho : Odd m) (r : ℤ)
    (hr : r ∈ ({1, 3, 5, 7} : Finset ℤ)) : HasMod8Char g r ↔ m % 8 = r := by
  have hr8 : r % 8 = r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨fun h ↦ by simpa [hr8] using (hasMod8Char_iff.mp h) m hm ho, fun hmod ↦ ?_⟩
  rcases mod8_char_of_eight_dvd hg h8 with h1 | h3 | h5 | h7
  · exact hasMod8Char_iff.mpr fun z hz hoz ↦ by
      have := (hasMod8Char_iff.mp h1) z hz hoz
      have := (hasMod8Char_iff.mp h1) m hm ho; omega
  · exact hasMod8Char_iff.mpr fun z hz hoz ↦ by
      have := (hasMod8Char_iff.mp h3) z hz hoz
      have := (hasMod8Char_iff.mp h3) m hm ho; omega
  · exact hasMod8Char_iff.mpr fun z hz hoz ↦ by
      have := (hasMod8Char_iff.mp h5) z hz hoz
      have := (hasMod8Char_iff.mp h5) m hm ho; omega
  · exact hasMod8Char_iff.mpr fun z hz hoz ↦ by
      have := (hasMod8Char_iff.mp h7) z hz hoz
      have := (hasMod8Char_iff.mp h7) m hm ho; omega

private theorem mod8p_val2 (g : BinaryQuadraticForm ℤ) (hg : IsGaussForm g)
    (h8 : gaussDet g % 8 = 2) (m : ℤ) (hm : ∃ x y, g.eval x y = m) (ho : Odd m) :
    HasMod8PairChar g 1 7 ↔ m % 8 = 1 ∨ m % 8 = 7 := by
  refine ⟨fun h ↦ by simpa using (hasMod8PairChar_iff.mp h) m hm ho, fun hmod ↦ ?_⟩
  rcases mod8_pair_char_of_mod_eight_eq_two hg h8 with h17 | h35
  · exact h17
  · have := (hasMod8PairChar_iff.mp h35) m hm ho; omega

private theorem mod8p_val6 (g : BinaryQuadraticForm ℤ) (hg : IsGaussForm g)
    (h8 : gaussDet g % 8 = 6) (m : ℤ) (hm : ∃ x y, g.eval x y = m) (ho : Odd m) :
    HasMod8PairChar g 1 3 ↔ m % 8 = 1 ∨ m % 8 = 3 := by
  refine ⟨fun h ↦ by simpa using (hasMod8PairChar_iff.mp h) m hm ho, fun hmod ↦ ?_⟩
  rcases mod8_pair_char_of_mod_eight_eq_six hg h8 with h13 | h57
  · exact h13
  · have := (hasMod8PairChar_iff.mp h57) m hm ho; omega

private theorem mod8_pair2_mul {x y : ℤ} (hx : Odd x) (hy : Odd y) :
    ((x * y) % 8 = 1 ∨ (x * y) % 8 = 7) ↔
      ((x % 8 = 1 ∨ x % 8 = 7) ↔ (y % 8 = 1 ∨ y % 8 = 7)) := by
  have hm := (Int.mul_emod x y 8).symm
  rcases odd_mod8_cases hx with h | h | h | h <;>
    rcases odd_mod8_cases hy with k | k | k | k <;>
    simp [← hm, h, k]

private theorem mod8_pair6_mul {x y : ℤ} (hx : Odd x) (hy : Odd y) :
    ((x * y) % 8 = 1 ∨ (x * y) % 8 = 3) ↔
      ((x % 8 = 1 ∨ x % 8 = 3) ↔ (y % 8 = 1 ∨ y % 8 = 3)) := by
  have hm := (Int.mul_emod x y 8).symm
  rcases odd_mod8_cases hx with h | h | h | h <;>
    rcases odd_mod8_cases hy with k | k | k | k <;>
    simp [← hm, h, k]

/-- Character multiplication law for `IsCompositeOf`: for properly primitive Gauss forms `f₁, f₂`
of nonzero determinant `D` with `IsCompositeOf F f₁ f₂`, if `SameGenus f₁ f₂` then
`IsPrincipalGenus F`, and if `IsPrincipalGenus f₂` then `SameGenus F f₁`. -/
theorem genus_comp_laws {F f₁ f₂ : BinaryQuadraticForm ℤ} (hf₁ : IsGaussForm f₁)
    (hf₂ : IsGaussForm f₂) (hp₁ : f₁.IsPrimitive) (hp₂ : f₂.IsPrimitive)
    (hdet₁ : gaussDet f₁ = gaussDet f₂) (hdet0 : gaussDet f₁ ≠ 0) (hcomp : IsCompositeOf F f₁ f₂) :
    (SameGenus f₁ f₂ → IsPrincipalGenus F) ∧ (IsPrincipalGenus f₂ → SameGenus F f₁) := by
  obtain ⟨hF, hpF, hdetF⟩ :=
    isGaussForm_of_isPrimitive_same_det hf₁ hf₂ hp₁ hp₂ hdet₁ hdet0 hcomp
  have hpr₁ := isGaussPrimitive_of_isPrimitive hf₁ hp₁
  have hpr₂ := isGaussPrimitive_of_isPrimitive hf₂ hp₂
  have hprF := isGaussPrimitive_of_isPrimitive hF hpF
  let q : ℕ := 8 * (gaussDet f₁).natAbs
  have hq : q ≠ 0 := mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hdet0)
  obtain ⟨x₁, y₁, hcop₁⟩ := exists_eval_isCoprime_of_isPrimitive hp₁ hq
  obtain ⟨x₂, y₂, hcop₂⟩ := exists_eval_isCoprime_of_isPrimitive hp₂ hq
  set m₁ := f₁.eval x₁ y₁; set m₂ := f₂.eval x₂ y₂
  have hrepF : ∃ X Y : ℤ, F.eval X Y = m₁ * m₂ := by
    obtain ⟨p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, htrans, _⟩ := isCompositeOf_iff.mp hcomp
    exact ⟨_, _, isTransformableWith_iff.mp htrans x₁ y₁ x₂ y₂⟩
  have hm₁ : ∃ x y : ℤ, f₁.eval x y = m₁ := ⟨x₁, y₁, rfl⟩
  have hm₂ : ∃ x y : ℤ, f₂.eval x y = m₂ := ⟨x₂, y₂, rfl⟩
  have ndvd_p (p : ℕ) (hp : p.Prime) (hdD : (p : ℤ) ∣ gaussDet f₁) :
      ¬ (p : ℤ) ∣ m₁ ∧ ¬ (p : ℤ) ∣ m₂ ∧ ¬ (p : ℤ) ∣ m₁ * m₂ := by
    have hpdq : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd.mpr
      (dvd_mul_of_dvd_right (Int.natCast_dvd.mp hdD) 8)
    have h1 : ¬ (p : ℤ) ∣ m₁ := fun hd ↦ hp.not_dvd_one (Int.natCast_dvd_natCast.mp
      (hcop₁.isUnit_of_dvd' hd hpdq).dvd)
    have h2 : ¬ (p : ℤ) ∣ m₂ := fun hd ↦ hp.not_dvd_one (Int.natCast_dvd_natCast.mp
      (hcop₂.isUnit_of_dvd' hd hpdq).dvd)
    exact ⟨h1, h2, fun hd ↦ (Int.Prime.dvd_mul' hp hd).elim h1 h2⟩
  have h8dvd : (8 : ℤ) ∣ (q : ℤ) := ⟨(gaussDet f₁).natAbs, by simp [q]⟩
  have h2_1 : Odd m₁ := Int.isCoprime_two_right.mp (hcop₁.of_isCoprime_of_dvd_right
    (dvd_trans (by decide : (2 : ℤ) ∣ 8) h8dvd))
  have h2_2 : Odd m₂ := Int.isCoprime_two_right.mp (hcop₂.of_isCoprime_of_dvd_right
    (dvd_trans (by decide : (2 : ℤ) ∣ 8) h8dvd))
  have h2_prod : Odd (m₁ * m₂) := h2_1.mul h2_2
  let P0 := gaussForm 1 0 (-gaussDet F)
  have hP0_1 : ∃ x y : ℤ, P0.eval x y = 1 := ⟨1, 0, by simp [P0]⟩
  have hRp_P0 (p : ℕ) (hd : (p : ℤ) ∣ gaussDet F) : HasPrimeCharRp P0 p :=
    hasPrimeCharRp_iff.mpr fun m hm _ ↦ by
      obtain ⟨x, y, rfl⟩ := hm
      have hev : P0.eval x y = x ^ 2 - gaussDet F * y ^ 2 := by simp [P0]; ring
      rw [hev]
      obtain ⟨k, hk⟩ := hd
      exact isQuadRes_iff.mpr ⟨x, Int.modEq_iff_dvd.mpr ⟨-k * y ^ 2, by rw [hk]; ring⟩⟩
  have hRp_char (p : ℕ) (hp : p.Prime) (hdD : (p : ℤ) ∣ gaussDet f₁) :
      HasPrimeCharRp F p ↔ (HasPrimeCharRp f₁ p ↔ HasPrimeCharRp f₂ p) := by
    obtain ⟨hpm₁, hpm₂, hpm₁₂⟩ := ndvd_p p hp hdD
    have hF_iff : HasPrimeCharRp F p ↔ IsQuadRes p (m₁ * m₂) :=
      ⟨fun h ↦ (hasPrimeCharRp_iff.mp h) (m₁ * m₂) hrepF hpm₁₂,
       fun hqr ↦ hasPrimeCharRp_iff.mpr fun m hm hpm ↦
         (prime_char_dichotomy hF hp (hdetF ▸ hdD) hm hrepF hpm hpm₁₂).mpr hqr⟩
    have hf₁_iff : HasPrimeCharRp f₁ p ↔ IsQuadRes p m₁ :=
      ⟨fun h ↦ (hasPrimeCharRp_iff.mp h) m₁ hm₁ hpm₁,
       fun hqr ↦ hasPrimeCharRp_iff.mpr fun m hm hpm ↦
         (prime_char_dichotomy hf₁ hp hdD hm hm₁ hpm hpm₁).mpr hqr⟩
    have hf₂_iff : HasPrimeCharRp f₂ p ↔ IsQuadRes p m₂ :=
      ⟨fun h ↦ (hasPrimeCharRp_iff.mp h) m₂ hm₂ hpm₂,
       fun hqr ↦ hasPrimeCharRp_iff.mpr fun m hm hpm ↦
         (prime_char_dichotomy hf₂ hp (hdet₁ ▸ hdD) hm hm₂ hpm hpm₂).mpr hqr⟩
    rw [hF_iff, hf₁_iff, hf₂_iff, isQuadRes_mul_prime_iff' hp hpm₁ hpm₂]
  have hm4_char (h4 : 4 ∣ gaussDet f₁ ∨ gaussDet f₁ % 4 = 3) :
      HasMod4Char F 1 ↔ (HasMod4Char f₁ 1 ↔ HasMod4Char f₂ 1) := by
    rw [mod4_val F hF (hdetF ▸ h4) (m₁ * m₂) hrepF h2_prod,
      mod4_val f₁ hf₁ h4 m₁ hm₁ h2_1, mod4_val f₂ hf₂ (hdet₁ ▸ h4) m₂ hm₂ h2_2]
    have hmul : (m₁ * m₂) % 4 = (m₁ % 4 * (m₂ % 4)) % 4 := Int.mul_emod m₁ m₂ 4
    obtain ⟨_, _⟩ := h2_1; obtain ⟨_, _⟩ := h2_2
    have h14 : m₁ % 4 = 1 ∨ m₁ % 4 = 3 := by omega
    have h24 : m₂ % 4 = 1 ∨ m₂ % 4 = 3 := by omega
    rcases h14 with ha | ha <;> rcases h24 with hb | hb <;> simp [hmul, ha, hb]
  have hprP0 : IsGaussPrimitive P0 :=
    isGaussPrimitive_iff.mpr ⟨isGaussForm_gaussForm _ _ _, by
      rw [gaussForm_a, gaussB_gaussForm, gaussForm_c]; exact Int.gcd_one_left _⟩
  have hm4_P0 (h4 : 4 ∣ gaussDet F ∨ gaussDet F % 4 = 3) : HasMod4Char P0 1 :=
    (mod4_val P0 (isGaussForm_gaussForm _ _ _) (by simpa [P0] using h4) 1 hP0_1 odd_one).mpr
      (by norm_num)
  have hm8_P0 (h8 : 8 ∣ gaussDet F) (r : ℤ) (hr : r ∈ ({1, 3, 5, 7} : Finset ℤ)) :
      HasMod8Char P0 r ↔ r = 1 := by
    rw [mod8_val P0 (isGaussForm_gaussForm _ _ _) (by simpa [P0] using h8) 1 hP0_1 odd_one r hr]
    norm_num; exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  have hm8p2_P0 (h8 : gaussDet F % 8 = 2) : HasMod8PairChar P0 1 7 :=
    (mod8p_val2 P0 (isGaussForm_gaussForm _ _ _) (by simpa [P0] using h8) 1 hP0_1 odd_one).mpr
      (Or.inl (by norm_num))
  have hm8p6_P0 (h8 : gaussDet F % 8 = 6) : HasMod8PairChar P0 1 3 :=
    (mod8p_val6 P0 (isGaussForm_gaussForm _ _ _) (by simpa [P0] using h8) 1 hP0_1 odd_one).mpr
      (Or.inl (by norm_num))
  constructor
  · intro hgen
    obtain ⟨_, _, _, _, _, _, hpr, hm4, hm8, hm82, hm86⟩ := sameGenus_iff.mp hgen
    rw [isPrincipalGenus_iff, sameGenus_iff]
    refine ⟨hF, isGaussForm_gaussForm _ _ _, by simp, hdetF ▸ hdet0, hprF, hprP0,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp hp2 hdF
      have hdF' : (p : ℤ) ∣ gaussDet F := hdF
      rw [hdetF] at hdF
      rw [hRp_char p hp hdF, hpr p hp hp2 hdF]
      exact iff_of_true Iff.rfl (hRp_P0 p hdF')
    · intro h4
      have h4₁ : 4 ∣ gaussDet f₁ ∨ gaussDet f₁ % 4 = 3 := hdetF ▸ h4
      rw [hm4_char h4₁, hm4 h4₁]
      exact iff_of_true Iff.rfl (hm4_P0 h4)
    · intro h8 r hr
      have h8₁ : 8 ∣ gaussDet f₁ := hdetF ▸ h8
      have hs1 : m₁ % 8 = m₂ % 8 := by
        rcases odd_mod8_cases h2_1 with e | e | e | e
        · have h₁ := (mod8_val f₁ hf₁ h8₁ m₁ hm₁ h2_1 1 (by simp)).mpr e
          have := (mod8_val f₂ hf₂ (hdet₁ ▸ h8₁) m₂ hm₂ h2_2 1 (by simp)).mp
            ((hm8 h8₁ 1 (by simp)).mp h₁); omega
        · have h₁ := (mod8_val f₁ hf₁ h8₁ m₁ hm₁ h2_1 3 (by simp)).mpr e
          have := (mod8_val f₂ hf₂ (hdet₁ ▸ h8₁) m₂ hm₂ h2_2 3 (by simp)).mp
            ((hm8 h8₁ 3 (by simp)).mp h₁); omega
        · have h₁ := (mod8_val f₁ hf₁ h8₁ m₁ hm₁ h2_1 5 (by simp)).mpr e
          have := (mod8_val f₂ hf₂ (hdet₁ ▸ h8₁) m₂ hm₂ h2_2 5 (by simp)).mp
            ((hm8 h8₁ 5 (by simp)).mp h₁); omega
        · have h₁ := (mod8_val f₁ hf₁ h8₁ m₁ hm₁ h2_1 7 (by simp)).mpr e
          have := (mod8_val f₂ hf₂ (hdet₁ ▸ h8₁) m₂ hm₂ h2_2 7 (by simp)).mp
            ((hm8 h8₁ 7 (by simp)).mp h₁); omega
      have hsq : (m₁ * m₂) % 8 = 1 := by
        have hm := (Int.mul_emod m₁ m₂ 8).symm
        rcases odd_mod8_cases h2_2 with e | e | e | e <;> [skip; skip; skip; skip] <;>
          (rw [← hm, hs1, e]; norm_num)
      rw [mod8_val F hF h8 (m₁ * m₂) hrepF h2_prod r hr, hm8_P0 h8 r hr, hsq]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    · intro h2
      have h2₁ : gaussDet f₁ % 8 = 2 := hdetF ▸ h2
      rw [mod8p_val2 F hF h2 (m₁ * m₂) hrepF h2_prod]
      refine iff_of_true ?_ (hm8p2_P0 h2)
      have heq := (mod8p_val2 f₁ hf₁ h2₁ m₁ hm₁ h2_1).symm.trans
        ((hm82 h2₁).trans (mod8p_val2 f₂ hf₂ (hdet₁ ▸ h2₁) m₂ hm₂ h2_2))
      exact (mod8_pair2_mul h2_1 h2_2).mpr heq
    · intro h6
      have h6₁ : gaussDet f₁ % 8 = 6 := hdetF ▸ h6
      rw [mod8p_val6 F hF h6 (m₁ * m₂) hrepF h2_prod]
      refine iff_of_true ?_ (hm8p6_P0 h6)
      have heq := (mod8p_val6 f₁ hf₁ h6₁ m₁ hm₁ h2_1).symm.trans
        ((hm86 h6₁).trans (mod8p_val6 f₂ hf₂ (hdet₁ ▸ h6₁) m₂ hm₂ h2_2))
      exact (mod8_pair6_mul h2_1 h2_2).mpr heq
  · intro hprinc
    rw [isPrincipalGenus_iff, sameGenus_iff] at hprinc
    obtain ⟨_, _, _, _, _, _, hpr, hm4, hm8, hm82, hm86⟩ := hprinc
    rw [sameGenus_iff]
    refine ⟨hF, hf₁, hdetF, hdetF ▸ hdet0, hprF, hpr₁, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp hp2 hdF
      rw [hdetF] at hdF
      rw [hRp_char p hp hdF]
      have h2t : HasPrimeCharRp f₂ p := (hpr p hp hp2 (hdet₁ ▸ hdF)).mpr
        (hasPrimeCharRp_iff.mpr fun m hm _ ↦ by
          obtain ⟨x, y, rfl⟩ := hm
          have hev : (gaussForm 1 0 (-gaussDet f₂)).eval x y = x ^ 2 - gaussDet f₂ * y ^ 2 := by
            simp; ring
          rw [hev]
          obtain ⟨k, hk⟩ := hdet₁ ▸ hdF
          exact isQuadRes_iff.mpr ⟨x, Int.modEq_iff_dvd.mpr ⟨-k * y ^ 2, by rw [hk]; ring⟩⟩)
      exact ⟨fun h1 ↦ h1.mpr h2t, fun h1 ↦ iff_of_true h1 h2t⟩
    · intro h4
      have h4₁ : 4 ∣ gaussDet f₁ ∨ gaussDet f₁ % 4 = 3 := hdetF ▸ h4
      have h2t : HasMod4Char f₂ 1 := (hm4 (hdet₁ ▸ h4₁)).mpr
        ((mod4_val (gaussForm 1 0 (-gaussDet f₂)) (isGaussForm_gaussForm _ _ _)
          (by simpa using hdet₁ ▸ h4₁) 1 ⟨1, 0, by simp⟩ odd_one).mpr (by norm_num))
      rw [hm4_char h4₁]
      exact ⟨fun h1 ↦ h1.mpr h2t, fun h1 ↦ iff_of_true h1 h2t⟩
    · intro h8 r hr
      have h8₂ : 8 ∣ gaussDet f₂ := hdet₁ ▸ hdetF ▸ h8
      have hp2_1 : HasMod8Char (gaussForm 1 0 (-gaussDet f₂)) 1 :=
        (mod8_val (gaussForm 1 0 (-gaussDet f₂)) (isGaussForm_gaussForm _ _ _)
          (by simpa using h8₂) 1 ⟨1, 0, by simp⟩ odd_one 1 (by simp)).mpr (by norm_num)
      have h2_1mod : m₂ % 8 = 1 :=
        (mod8_val f₂ hf₂ h8₂ m₂ hm₂ h2_2 1 (by simp)).mp ((hm8 h8₂ 1 (by simp)).mpr hp2_1)
      have hprod8 : (m₁ * m₂) % 8 = m₁ % 8 := by rw [Int.mul_emod, h2_1mod]; omega
      rw [mod8_val F hF h8 (m₁ * m₂) hrepF h2_prod r hr,
        mod8_val f₁ hf₁ (hdetF ▸ h8) m₁ hm₁ h2_1 r hr, hprod8]
    · intro h2
      have h2₂ : gaussDet f₂ % 8 = 2 := hdet₁ ▸ hdetF ▸ h2
      have hp2_17 : HasMod8PairChar (gaussForm 1 0 (-gaussDet f₂)) 1 7 :=
        (mod8p_val2 (gaussForm 1 0 (-gaussDet f₂)) (isGaussForm_gaussForm _ _ _)
          (by simpa using h2₂) 1 ⟨1, 0, by simp⟩ odd_one).mpr (Or.inl (by norm_num))
      have hm2_17 := (mod8p_val2 f₂ hf₂ h2₂ m₂ hm₂ h2_2).mp ((hm82 h2₂).mpr hp2_17)
      rw [mod8p_val2 F hF h2 (m₁ * m₂) hrepF h2_prod,
        mod8p_val2 f₁ hf₁ (hdetF ▸ h2) m₁ hm₁ h2_1, mod8_pair2_mul h2_1 h2_2]
      exact ⟨fun h1 ↦ h1.mpr hm2_17, fun h1 ↦ iff_of_true h1 hm2_17⟩
    · intro h6
      have h6₂ : gaussDet f₂ % 8 = 6 := hdet₁ ▸ hdetF ▸ h6
      have hp2_13 : HasMod8PairChar (gaussForm 1 0 (-gaussDet f₂)) 1 3 :=
        (mod8p_val6 (gaussForm 1 0 (-gaussDet f₂)) (isGaussForm_gaussForm _ _ _)
          (by simpa using h6₂) 1 ⟨1, 0, by simp⟩ odd_one).mpr (Or.inl (by norm_num))
      have hm2_13 := (mod8p_val6 f₂ hf₂ h6₂ m₂ hm₂ h2_2).mp ((hm86 h6₂).mpr hp2_13)
      rw [mod8p_val6 F hF h6 (m₁ * m₂) hrepF h2_prod,
        mod8p_val6 f₁ hf₁ (hdetF ▸ h6) m₁ hm₁ h2_1, mod8_pair6_mul h2_1 h2_2]
      exact ⟨fun h1 ↦ h1.mpr hm2_13, fun h1 ↦ iff_of_true h1 hm2_13⟩

private theorem isPrimitive_of_isProperlyEquiv {a b : BinaryQuadraticForm ℤ}
    (he : IsProperlyEquiv a b) (hpa : a.IsPrimitive) : b.IsPrimitive := by
  obtain ⟨B, _, hB⟩ := isProperlyContainedIn_iff.mp (isProperlyEquiv_iff.mp he).2
  rw [isPrimitive_iff] at hpa ⊢
  have hdv : b.content ∣ a.content := (dvd_content_iff_forall_eval a b.content).mpr fun x y ↦ by
    rw [← hB, substForm_eval]
    exact (b.dvd_content_iff_forall_eval b.content).mp dvd_rfl _ _
  exact Nat.dvd_one.mp (hpa ▸ hdv)

private theorem isCompositeOf_symm {F f₁ f₂ : BinaryQuadraticForm ℤ} (h : IsCompositeOf F f₁ f₂) :
    IsCompositeOf F f₂ f₁ := by
  obtain ⟨p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, htrans, hgcd⟩ := isCompositeOf_iff.mp h
  refine isCompositeOf_iff.mpr ⟨p₁, p₃, p₂, p₄, q₁, q₃, q₂, q₄, ?_, ?_⟩
  · rw [isTransformableWith_iff]; intro x₂ y₂ x₁ y₁
    have ht := isTransformableWith_iff.mp htrans x₁ y₁ x₂ y₂
    rw [mul_comm (f₁.eval x₁ y₁)] at ht
    convert ht using 2 <;> ring
  · rw [compMinorGcd_def] at hgcd ⊢
    let d := Int.gcd (p₁ * q₃ - q₁ * p₃) (Int.gcd (p₁ * q₂ - q₁ * p₂)
      (Int.gcd (p₁ * q₄ - q₁ * p₄) (Int.gcd (p₃ * q₂ - q₃ * p₂)
        (Int.gcd (p₃ * q₄ - q₃ * p₄) (p₂ * q₄ - q₂ * p₄)))))
    have hdQ : (d : ℤ) ∣ p₁ * q₃ - q₁ * p₃ := Int.gcd_dvd_left _ _
    have hd_rest1 := Int.gcd_dvd_right (p₁ * q₃ - q₁ * p₃)
      (Int.gcd (p₁ * q₂ - q₁ * p₂) (Int.gcd (p₁ * q₄ - q₁ * p₄)
        (Int.gcd (p₃ * q₂ - q₃ * p₂) (Int.gcd (p₃ * q₄ - q₃ * p₄) (p₂ * q₄ - q₂ * p₄)))))
    have hdP : (d : ℤ) ∣ p₁ * q₂ - q₁ * p₂ := hd_rest1.trans (Int.gcd_dvd_left _ _)
    have hd_rest2 := hd_rest1.trans (Int.gcd_dvd_right _ _)
    have hdR : (d : ℤ) ∣ p₁ * q₄ - q₁ * p₄ := hd_rest2.trans (Int.gcd_dvd_left _ _)
    have hd_rest3 := hd_rest2.trans (Int.gcd_dvd_right _ _)
    have hdS : (d : ℤ) ∣ p₂ * q₃ - q₂ * p₃ := by
      rw [show p₂ * q₃ - q₂ * p₃ = -(p₃ * q₂ - q₃ * p₂) by ring]
      exact (hd_rest3.trans (Int.gcd_dvd_left _ _)).neg_right
    have hd_rest4 := hd_rest3.trans (Int.gcd_dvd_right _ _)
    have hdU : (d : ℤ) ∣ p₃ * q₄ - q₃ * p₄ := hd_rest4.trans (Int.gcd_dvd_left _ _)
    have hdT : (d : ℤ) ∣ p₂ * q₄ - q₂ * p₄ := hd_rest4.trans (Int.gcd_dvd_right _ _)
    have hd_orig : d ∣ Int.gcd (p₁ * q₂ - q₁ * p₂) (Int.gcd (p₁ * q₃ - q₁ * p₃)
        (Int.gcd (p₁ * q₄ - q₁ * p₄) (Int.gcd (p₂ * q₃ - q₂ * p₃)
          (Int.gcd (p₂ * q₄ - q₂ * p₄) (p₃ * q₄ - q₃ * p₄))))) :=
      Int.dvd_gcd hdP (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hdQ
        (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hdR
          (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hdS
            (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hdT hdU))))))))
    rw [hgcd] at hd_orig
    exact Nat.dvd_one.mp hd_orig

private theorem inPowerClass_invariants {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hp : f.IsPrimitive) (hdet : gaussDet f ≠ 0) {n : ℕ} {g : BinaryQuadraticForm ℤ}
    (hg : InPowerClass f n g) : IsGaussForm g ∧ g.IsPrimitive ∧ gaussDet g = gaussDet f := by
  induction hg with
  | one => exact ⟨hf, hp, rfl⟩
  | @equiv _ g g' _ heqv ih =>
    obtain ⟨M, _, hMeq⟩ := isProperlyContainedIn_iff.mp (isProperlyEquiv_iff.mp heqv).1
    have hdet1 : M.det ^ 2 = 1 :=
      det_sq_eq_one_of_isEquiv ih.1 (ih.2.2 ▸ hdet) (isEquiv_of_isProperlyEquiv heqv) hMeq
    have hg' : IsGaussForm g' := hMeq ▸ isGaussForm_substForm M ih.1
    have hdeq : gaussDet g' = gaussDet f := by
      rw [← hMeq, gaussDet_substForm M ih.1, hdet1, mul_one, ih.2.2]
    exact ⟨hg', isPrimitive_of_isProperlyEquiv heqv ih.2.1, hdeq⟩
  | comp _ _ hcomp _ ih1 ih2 =>
    have hres := isGaussForm_of_isPrimitive_same_det ih1.1 ih2.1 ih1.2.1 ih2.2.1
      (ih1.2.2.trans ih2.2.2.symm) (ih1.2.2 ▸ hdet) hcomp
    exact ⟨hres.1, hres.2.1, hres.2.2.trans ih1.2.2⟩

/-- Section 2 Class-Power Genus Theorem (`main.tex:1245-1248`): every form `g` in `InPowerClass f n`
lies in `IsPrincipalGenus` when `n` is even and in `SameGenus g f` when `n` is odd. -/
theorem genus_of_inPowerClass {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hp : f.IsPrimitive) (hdet : gaussDet f ≠ 0) {n : ℕ} {g : BinaryQuadraticForm ℤ}
    (hg : InPowerClass f n g) :
    (Even n → IsPrincipalGenus g) ∧ (Odd n → SameGenus g f) := by
  induction hg with
  | one =>
    exact ⟨fun ⟨k, hk⟩ ↦ by omega,
      fun _ ↦ SameGenus.refl hdet (isGaussPrimitive_of_isPrimitive hf hp)⟩
  | @equiv n g g' hg_prev heqv ih =>
    have inv_g := inPowerClass_invariants hf hp hdet hg_prev
    have hgen_gg' : SameGenus g g' := sameGenus_of_isEquiv inv_g.1 (inv_g.2.2 ▸ hdet)
      (isGaussPrimitive_of_isPrimitive inv_g.1 inv_g.2.1) (isEquiv_of_isProperlyEquiv heqv)
    constructor
    · intro hn
      have hp_g := ih.1 hn
      rw [isPrincipalGenus_iff] at hp_g ⊢
      have hdeq : gaussDet g' = gaussDet g := (sameGenus_iff.mp hgen_gg').2.2.1.symm
      simpa [hdeq] using hgen_gg'.symm.trans hp_g
    · intro hn
      exact hgen_gg'.symm.trans (ih.2 hn)
  | @comp n m g h F hg_in hh_in hcomp _ ihg ihh =>
    have inv_g := inPowerClass_invariants hf hp hdet hg_in
    have inv_h := inPowerClass_invariants hf hp hdet hh_in
    have hlaw := genus_comp_laws inv_g.1 inv_h.1 inv_g.2.1 inv_h.2.1
      (inv_g.2.2.trans inv_h.2.2.symm) (inv_g.2.2 ▸ hdet) hcomp
    constructor
    · intro hnm
      rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd m with hm | hm
      · have hPg := ihg.1 hn; have hPh := ihh.1 hm
        rw [isPrincipalGenus_iff] at hPg hPh
        have hgh : SameGenus g h := hPg.trans (by simpa [inv_g.2.2, inv_h.2.2] using hPh.symm)
        exact hlaw.1 hgh
      · obtain ⟨k, hk⟩ := hnm; obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hm; omega
      · obtain ⟨k, hk⟩ := hnm; obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hm; omega
      · exact hlaw.1 ((ihg.2 hn).trans (ihh.2 hm).symm)
    · intro hnm
      rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd m with hm | hm
      · obtain ⟨k, hk⟩ := hnm; obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hm; omega
      · exact ((genus_comp_laws inv_h.1 inv_g.1 inv_h.2.1 inv_g.2.1
          (inv_h.2.2.trans inv_g.2.2.symm) (inv_h.2.2 ▸ hdet) (isCompositeOf_symm hcomp)).2
          (ihg.1 hn)).trans (ihh.2 hm)
      · exact (hlaw.2 (ihh.1 hm)).trans (ihg.2 hn)
      · obtain ⟨k, hk⟩ := hnm; obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hm; omega

/-- Section 2 Class-Power QR Corollary (`main.tex:1246-1248`): if `m ∣ gaussDet f` and
`InPowerClass f n g`, then `g.a, g.c` are quadratic residues mod `m` when `n` is even, and
`f.a * g.a, f.a * g.c, g.a * f.c, f.c * g.c` are quadratic residues mod `m` when `n` is odd. -/
theorem isQuadRes_of_inPowerClass {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hp : f.IsPrimitive) (hdet : gaussDet f ≠ 0) {m : ℤ} (hm : m ∣ gaussDet f)
    {n : ℕ} {g : BinaryQuadraticForm ℤ} (hg : InPowerClass f n g) :
    (Even n → IsQuadRes m g.a ∧ IsQuadRes m g.c) ∧
      (Odd n → IsQuadRes m (f.a * g.a) ∧ IsQuadRes m (f.a * g.c) ∧
        IsQuadRes m (g.a * f.c) ∧ IsQuadRes m (f.c * g.c)) := by
  have inv_g := inPowerClass_invariants hf hp hdet hg
  have hgen := genus_of_inPowerClass hf hp hdet hg
  constructor
  · intro hn
    have hP := hgen.1 hn
    rw [isPrincipalGenus_iff] at hP
    have hqr := isQuadRes_mul_of_sameGenus inv_g.1 (isGaussForm_gaussForm 1 0 (-gaussDet g))
      hP (inv_g.2.2.symm ▸ hm)
    exact ⟨by simpa using hqr.1, by simpa using hqr.2.2.1⟩
  · intro hn
    exact isQuadRes_mul_of_sameGenus hf inv_g.1 (hgen.2 hn).symm hm

/-- Counterexample showing `IsGaussPrimitive` (`gcd(a, b, c) = 1`) does not suffice for
same-determinant composition and genus laws (`main.tex:641-643, 1245-1248`): `f = (2, 1, 2)` has
`IsGaussForm f`, `IsGaussPrimitive f`, `gaussDet f = -3`, and `¬ f.IsPrimitive` (`f.content = 2`),
so any Gauss composite `F` of `f` with itself satisfies `4 ∣ gaussDet F` and therefore cannot have
determinant `-3`. -/
theorem not_exists_same_det_composite_two_one_two :
    let f := gaussForm 2 1 2
    IsGaussForm f ∧ IsGaussPrimitive f ∧ ¬ f.IsPrimitive ∧ gaussDet f = -3 ∧
      ¬ ∃ F : BinaryQuadraticForm ℤ, IsGaussForm F ∧ gaussDet F = -3 ∧ IsCompositeOf F f f := by
  intro f
  have hgf : IsGaussForm f := isGaussForm_gaussForm 2 1 2
  have hgp : IsGaussPrimitive f :=
    isGaussPrimitive_iff.mpr ⟨hgf, by rw [gaussForm_a, gaussB_gaussForm, gaussForm_c]; decide⟩
  have hnp : ¬ f.IsPrimitive := by
    intro hp
    rw [isPrimitive_iff, content_def, gaussForm_a, gaussForm_b, gaussForm_c] at hp
    exact absurd hp (by decide)
  have hdet : gaussDet f = -3 := by norm_num [f, gaussDet_gaussForm]
  refine ⟨hgf, hgp, hnp, hdet, ?_⟩
  rintro ⟨F, hF, hdetF, hcomp⟩
  have hcf : f.content = 2 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]
    decide
  have hcF := content_eq_mul_of_isCompositeOf hF hgf hgf hcomp
  rw [hcf] at hcF
  have ha4 : (4 : ℤ) ∣ F.a := by simpa [hcF] using F.content_dvd_a
  have hb4 : (4 : ℤ) ∣ F.b := by simpa [hcF] using F.content_dvd_b
  have hc4 : (4 : ℤ) ∣ F.c := by simpa [hcF] using F.content_dvd_c
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hF
  have hgb : gaussB F = b := by simp [gaussB_def, hb]
  rw [hb] at hb4
  have hb2 : (2 : ℤ) ∣ b := by
    obtain ⟨k, hk⟩ := hb4
    rw [show (4 : ℤ) * k = 2 * (2 * k) by ring] at hk
    exact ⟨k, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hk⟩
  have hd4 : (4 : ℤ) ∣ gaussDet F := by
    rw [gaussDet_def, hgb]
    exact dvd_sub (by obtain ⟨k, hk⟩ := hb2; exact ⟨k ^ 2, by rw [hk]; ring⟩)
      (dvd_mul_of_dvd_left ha4 F.c)
  omega

/-- Existence of a properly primitive Gauss form `(3, 1, c)` of determinant `-D` whenever
`D ≡ 2 [ZMOD 3]` (`main.tex:1249`): taking `c = (D + 1) / 3` gives `3 c = D + 1`, so
`gaussDet (gaussForm 3 1 c) = 1 - 3 c = -D` and `content = gcd(3, 2, c) = 1`. -/
theorem exists_gaussForm_three_of_mod_three_eq_two {D : ℤ} (hD : D % 3 = 2) :
    ∃ c : ℤ,
      let f := gaussForm 3 1 c
      IsGaussForm f ∧ f.IsPrimitive ∧ gaussDet f = -D ∧ f.a = 3 := by
  refine ⟨(D + 1) / 3, isGaussForm_gaussForm 3 1 _, ?_, ?_, gaussForm_a _ _ _⟩
  · rw [isPrimitive_iff]
    have h := ((gaussForm 3 1 ((D + 1) / 3)).dvd_content_iff _).mp dvd_rfl
    have h3 : ((gaussForm 3 1 ((D + 1) / 3)).content : ℤ) ∣ 3 := by simpa using h.1
    have h2 : ((gaussForm 3 1 ((D + 1) / 3)).content : ℤ) ∣ 2 := by simpa using h.2.1
    have hd1 : ((gaussForm 3 1 ((D + 1) / 3)).content : ℤ) ∣ ((1 : ℕ) : ℤ) := by
      simpa using dvd_sub h3 h2
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hd1)
  · simp only [gaussDet_gaussForm]
    omega

/-- Boundary witness for `D = 2` (`2 % 3 = 2`, `main.tex:1249`): `gaussForm 3 1 1` is a properly
primitive Gauss form of determinant `-2`, yet it is properly equivalent to the principal form
`gaussForm 1 0 2`. -/
theorem ex_det_neg_two_principal :
    let f := gaussForm 3 1 1
    IsGaussForm f ∧ f.IsPrimitive ∧ gaussDet f = -2 ∧
      IsProperlyEquiv f (gaussForm 1 0 2) := by
  refine ⟨isGaussForm_gaussForm 3 1 1, ?_, by norm_num [gaussDet_gaussForm], ?_⟩
  · rw [isPrimitive_iff, content_def, gaussForm_a, gaussForm_b, gaussForm_c]
    decide
  · rw [isProperlyEquiv_iff]
    refine ⟨isProperlyContainedIn_iff.mpr ⟨!![0, -1; 1, 1], by decide, ?_⟩,
      isProperlyContainedIn_iff.mpr ⟨!![1, 1; -1, 0], by decide, ?_⟩⟩ <;>
      (ext <;> simp [substForm_gaussForm])

end Papers.arxiv_2103_17036
