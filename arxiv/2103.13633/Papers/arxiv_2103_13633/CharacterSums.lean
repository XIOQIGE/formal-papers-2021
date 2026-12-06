module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziling Heng, Dexiang Li, Jiao Du, Fuling
   Chen, "A family of projective two-weight linear codes", arXiv:2103.13633 (v1),
   https://arxiv.org/abs/2103.13633. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GaussSum.QuadraticFiniteField
public import Papers.arxiv_2103_13633.Defs

/-!
# Exponential Sums, Defining-Set Cardinality, and Triple Character Sums

Formalizes Section 2 (Preliminaries) and Lemmas 4–6 of Heng, Li, Du, and Chen
(`arXiv:2103.13633v1`, Section 3):

1. **Additive character orthogonality and relative-norm sums**:
   derives complete and punctured additive character orthogonality over `K` from
   `AddChar.FiniteField.stdAddChar`, and evaluates the relative-norm sum
   `∑ x ∈ Eˣ, stdAddChar F_s (w * N_{E / F_s}(x)) = -(q^s + 1)` (`w ∈ F_sˣ`) via
   `FiniteField.natCard_norm_fiber_of_ne_zero` together with completing the Hermitian square in
   `E / F_s`.
2. **Exponential sum `\Delta(a, b, c)` (`deltaSum`, Lemma 4)**:
   evaluates
   `\Delta(a, b, c) =`
   `∑_{y ∈ Kˣ} \varphi(y c) ∑_{x ∈ Eˣ} \varphi(y (\mathrm{Tr}_{F_s/K}(a x^{q^s+1}) +`
   `\mathrm{Tr}_{E/K}(b x)))`
   for `a ∈ F_sˣ`, `b ∈ E`, and `c ∈ K`, as well as the specialization `\Delta(1, 0, c)`.
3. **Defining-set cardinality `n = |D|` (`card_definingCoord_of_zero`,
   `card_definingCoord_of_ne_zero`, Lemma 5)**:
   proves `|D| = (q^s + 1)(q^{s-1} - 1)` when `c = 0` and `|D| = q^{s-1}(q^s + 1)` when `c ≠ 0`.
4. **Triple exponential sum `S_c(b)` (`charTripleSum`, Lemma 6)**:
   evaluates
   `S_c(b) = ∑_{x ∈ Eˣ} ∑_{y ∈ Kˣ} ∑_{z ∈ Kˣ} \varphi(z c) \varphi(y \mathrm{Tr}_{E/K}(b x) +`
   `z \mathrm{Tr}_{F_s/K}(x^{q^s+1}))`
   for `b ∈ Eˣ` in all three regimes (`c = 0`, `c ≠ 0` with `q` even, and `c ≠ 0` with `q` odd).

## Main declarations

* `Papers.arxiv_2103_13633.quadraticGaussSum_eq`,
  `Papers.arxiv_2103_13633.quadraticGaussSum_mod_four_eq_one`,
  `Papers.arxiv_2103_13633.quadraticGaussSum_mod_four_eq_three`,
  `Papers.arxiv_2103_13633.sum_addChar_quadratic_of_odd`,
  `Papers.arxiv_2103_13633.sum_mulShift_stdAddChar_quadratic_of_charTwo`.
* `Papers.arxiv_2103_13633.deltaSum`, `Papers.arxiv_2103_13633.deltaSum_eval`,
  `Papers.arxiv_2103_13633.deltaSum_one_zero`.
* `Papers.arxiv_2103_13633.card_definingCoord_of_zero`,
  `Papers.arxiv_2103_13633.card_definingCoord_of_ne_zero`.
* `Papers.arxiv_2103_13633.charTripleSum`,
  `Papers.arxiv_2103_13633.charTripleSum_eq_sub_sum_sq`,
  `Papers.arxiv_2103_13633.charTripleSum_of_zero`,
  `Papers.arxiv_2103_13633.charTripleSum_of_ne_zero_of_charTwo`,
  `Papers.arxiv_2103_13633.charTripleSum_of_ne_zero_of_odd`.

## Source correspondence

* `main.tex` (`arXiv:2103.13633v1`):
  * Lemma 1 (`main.tex:270-278`): `quadraticGaussSum_eq`,
    `quadraticGaussSum_mod_four_eq_one`, `quadraticGaussSum_mod_four_eq_three`
    (recalled from `PaperLib.NumberTheory.GaussSum.QuadraticFiniteField`).
  * Lemma 2 (`main.tex:281-284`): `sum_addChar_quadratic_of_odd`
    (recalled from `PaperLib.NumberTheory.GaussSum.QuadraticFiniteField`).
  * Lemma 3 (`main.tex:287-293`): `sum_mulShift_stdAddChar_quadratic_of_charTwo`
    (recalled from `PaperLib.NumberTheory.GaussSum.QuadraticFiniteField`).
  * Lemma 4 (`main.tex:299-313`): `deltaSum`, `deltaSum_eval`, `deltaSum_one_zero`.
  * Lemma 5 (`main.tex:317-325`): `card_definingCoord_of_zero`, `card_definingCoord_of_ne_zero`.
  * Lemma 6 (`main.tex:336-359`):
    `charTripleSum`, `charTripleSum_eq_sub_sum_sq`, `charTripleSum_of_zero`,
    `charTripleSum_of_ne_zero_of_charTwo`, `charTripleSum_of_ne_zero_of_odd`.
-/

public section

namespace Papers.arxiv_2103_13633

open Finset AddChar

section SectionTwoRecalls

/-- Explicit evaluation of the quadratic Gauss sum over a finite field of odd characteristic. -/
theorem quadraticGaussSum_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p e : ℕ}
    [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (hF : Fintype.card F = p ^ e) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar F) =
      (-1 : ℂ) ^ (e - 1) * Complex.I ^ (((p - 1) / 2) ^ 2 * e) *
        (Real.sqrt (Fintype.card F) : ℂ) :=
  FiniteField.gaussSum_quadraticChar_stdAddChar_of_card_eq_pow hp hF

/-- Quadratic Gauss sum evaluation in the congruence branch `p % 4 = 1`. -/
theorem quadraticGaussSum_mod_four_eq_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p e : ℕ} [Fact p.Prime] [CharP F p] (hp : p % 4 = 1) (hF : Fintype.card F = p ^ e) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar F) =
      (-1 : ℂ) ^ (e - 1) * (Real.sqrt (Fintype.card F) : ℂ) :=
  FiniteField.gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one hp hF

/-- Quadratic Gauss sum evaluation in the congruence branch `p % 4 = 3`. -/
theorem quadraticGaussSum_mod_four_eq_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p e : ℕ} [Fact p.Prime] [CharP F p] (hp : p % 4 = 3) (hF : Fintype.card F = p ^ e) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar F) =
      (-1 : ℂ) ^ (e - 1) * Complex.I ^ e * (Real.sqrt (Fintype.card F) : ℂ) :=
  FiniteField.gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three hp hF

/-- Evaluation of a quadratic exponential sum against a nontrivial additive character in odd
characteristic. -/
theorem sum_addChar_quadratic_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {φ : AddChar F ℂ} (hφ : φ ≠ 1) {a₂ : F} (ha₂ : a₂ ≠ 0)
    (a₁ a₀ : F) :
    ∑ c : F, φ (a₂ * c ^ 2 + a₁ * c + a₀) =
      φ (a₀ - a₁ ^ 2 * (4 * a₂)⁻¹) * (quadraticChar F a₂ : ℂ) *
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) φ :=
  FiniteField.sum_addChar_quadratic_of_odd_of_ne_one hF hφ ha₂ a₁ a₀

/-- Evaluation of a shifted canonical quadratic exponential sum in characteristic `2`. -/
theorem sum_mulShift_stdAddChar_quadratic_of_charTwo {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F = 2) {b : F} (hb : b ≠ 0) (a₂ a₁ a₀ : F) :
    ∑ c : F, (AddChar.FiniteField.stdAddChar F).mulShift b (a₂ * c ^ 2 + a₁ * c + a₀) =
      if a₂ = b * a₁ ^ 2 then
        (AddChar.FiniteField.stdAddChar F).mulShift b a₀ * (Fintype.card F : ℂ)
      else 0 :=
  FiniteField.sum_mulShift_stdAddChar_quadratic_of_charTwo hF hb a₂ a₁ a₀

end SectionTwoRecalls

/-! ### 1. Character Orthogonality and Hermitian Square Completion -/

section CharacterHelpers

private lemma sum_stdAddChar_mul_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u : F) :
    ∑ y : F, AddChar.FiniteField.stdAddChar F (y * u) =
      if u = 0 then (Fintype.card F : ℂ) else 0 := by
  have h := AddChar.sum_mulShift u (AddChar.FiniteField.isPrimitive_stdAddChar F)
  simpa only [AddChar.mulShift_apply, apply_ite Nat.cast, Nat.cast_zero] using h

private lemma sum_erase_zero_stdAddChar_mul_eq_ite {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (u : F) :
    ∑ y ∈ Finset.univ.erase (0 : F), AddChar.FiniteField.stdAddChar F (y * u) =
      if u = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  have hfull := sum_stdAddChar_mul_eq_ite u
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_mul,
    AddChar.map_zero_eq_one] at hfull
  split_ifs at hfull ⊢ <;> linear_combination hfull

private lemma sum_erase_zero_stdAddChar_norm_ne_zero {K E : Type*} [Field K] [Fintype K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s)
    {w : intermediateSubfield K E s} (hw : w ≠ 0) :
    ∑ x ∈ Finset.univ.erase (0 : E),
        AddChar.FiniteField.stdAddChar (intermediateSubfield K E s)
          (w * Algebra.norm (intermediateSubfield K E s) x) =
      -((Fintype.card K : ℂ) ^ s + 1) := by
  classical
  have hcardFs : Fintype.card (intermediateSubfield K E s) = Fintype.card K ^ s := by
    rw [Fintype.card_eq_nat_card, natCard_intermediateSubfield hm, ← Fintype.card_eq_nat_card]
  have hcardE : Fintype.card E = Fintype.card K ^ (2 * s) := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K), hm,
      ← Fintype.card_eq_nat_card]
  have hfiber : ∀ u ∈ Finset.univ.erase (0 : intermediateSubfield K E s),
      (Finset.univ.filter fun x : E ↦ Algebra.norm (intermediateSubfield K E s) x = u).card =
        Fintype.card K ^ s + 1 := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hnc := FiniteField.natCard_norm_fiber_of_ne_zero
      (K := intermediateSubfield K E s) (L := E) hu0
    simp_rw [← Fintype.card_eq_nat_card] at hnc
    rw [Fintype.card_subtype, hcardE, hcardFs] at hnc
    have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
    have hqs : 1 < Fintype.card K ^ s := Nat.one_lt_pow hs.ne' hq1
    have hdiv : (Fintype.card K ^ (2 * s) - 1) / (Fintype.card K ^ s - 1) =
        Fintype.card K ^ s + 1 := by
      refine Nat.div_eq_of_eq_mul_left (by omega) ?_
      zify [Nat.one_le_pow (2 * s) (Fintype.card K) Fintype.card_pos,
        Nat.one_le_pow s (Fintype.card K) Fintype.card_pos]
      rw [mul_comm 2 s, pow_mul]
      ring
    omega
  have hgroup :
      ∑ x ∈ Finset.univ.erase (0 : E),
          AddChar.FiniteField.stdAddChar (intermediateSubfield K E s)
            (w * Algebra.norm (intermediateSubfield K E s) x) =
        ∑ u ∈ Finset.univ.erase (0 : intermediateSubfield K E s),
          ((Finset.univ.filter fun x : E ↦
            Algebra.norm (intermediateSubfield K E s) x = u).card : ℂ) *
            AddChar.FiniteField.stdAddChar (intermediateSubfield K E s) (w * u) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun x : E ↦ Algebra.norm (intermediateSubfield K E s) x)
      (t := Finset.univ.erase (0 : intermediateSubfield K E s)) (fun x hx ↦ ?_)]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hcongr :
          ∑ x ∈ (Finset.univ.erase (0 : E)).filter
              (fun x : E ↦ Algebra.norm (intermediateSubfield K E s) x = u),
              AddChar.FiniteField.stdAddChar (intermediateSubfield K E s)
                (w * Algebra.norm (intermediateSubfield K E s) x) =
            ∑ _ ∈ (Finset.univ.erase (0 : E)).filter
              (fun x : E ↦ Algebra.norm (intermediateSubfield K E s) x = u),
              AddChar.FiniteField.stdAddChar (intermediateSubfield K E s) (w * u) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 3
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hx0 ↦ (Finset.mem_erase.mp hu).1
        (by rw [← h, hx0, Algebra.norm_zero]), h⟩⟩
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      exact Algebra.norm_ne_zero_iff.mpr hx
  rw [hgroup]
  have hconst :
      ∑ u ∈ Finset.univ.erase (0 : intermediateSubfield K E s),
          ((Finset.univ.filter fun x : E ↦
            Algebra.norm (intermediateSubfield K E s) x = u).card : ℂ) *
            AddChar.FiniteField.stdAddChar (intermediateSubfield K E s) (w * u) =
        ((Fintype.card K : ℂ) ^ s + 1) *
          ∑ u ∈ Finset.univ.erase (0 : intermediateSubfield K E s),
            AddChar.FiniteField.stdAddChar (intermediateSubfield K E s) (w * u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [hfiber u hu]
    push_cast
    ring
  rw [hconst]
  have horth := sum_erase_zero_stdAddChar_mul_eq_ite w
  simp_rw [mul_comm _ w] at horth
  rw [horth]
  simp only [hw, ↓reduceIte]
  ring

private lemma hermitian_complete_square {K E : Type*} [Field K] [Fintype K] [Field E] [Finite E]
    [Algebra K E] {s : ℕ} (hm : Module.finrank K E = 2 * s) (hs : 0 < s)
    {a : intermediateSubfield K E s} (ha : a ≠ 0) (β x : E) :
    a * Algebra.norm (intermediateSubfield K E s) x +
        Algebra.trace (intermediateSubfield K E s) E (β * x) =
      a * Algebra.norm (intermediateSubfield K E s)
          (x + β ^ (Fintype.card K ^ s) *
            (algebraMap (intermediateSubfield K E s) E a)⁻¹) -
        Algebra.norm (intermediateSubfield K E s) β * a⁻¹ := by
  have hq : Nat.card K = Fintype.card K := Fintype.card_eq_nat_card.symm
  have haE : algebraMap (intermediateSubfield K E s) E a ≠ 0 := (map_ne_zero _).mpr ha
  have ha_fix : (algebraMap (intermediateSubfield K E s) E a) ^ (Fintype.card K ^ s) =
      algebraMap (intermediateSubfield K E s) E a := by
    have hmem : algebraMap (intermediateSubfield K E s) E a ∈ intermediateSubfield K E s := a.2
    rw [mem_intermediateSubfield_iff, hq] at hmem
    exact hmem
  have hβ_inv : (β ^ (Fintype.card K ^ s)) ^ (Fintype.card K ^ s) = β := by
    have h := pow_natCard_pow_twice hm β
    rwa [hq] at h
  have _ : CharP E (ringChar E) := ringChar.charP E
  have _ : CharP K (ringChar K) := ringChar.charP K
  have hchar : (ringChar E).Prime := CharP.char_is_prime E (ringChar E)
  have _ : Fact (ringChar E).Prime := ⟨hchar⟩
  have hq_pow : ∃ k : ℕ, Fintype.card K ^ s = ringChar E ^ k := by
    obtain ⟨e, _, he⟩ := FiniteField.card K (ringChar K)
    rw [Algebra.ringChar_eq K E] at he
    exact ⟨e * s, by rw [he, ← pow_mul]⟩
  obtain ⟨k, hk⟩ := hq_pow
  have hfrob_add : ∀ u v : E,
      (u + v) ^ (Fintype.card K ^ s) =
        u ^ (Fintype.card K ^ s) + v ^ (Fintype.card K ^ s) := fun u v ↦ by
    rw [hk, add_pow_char_pow]
  have hfrob_mul : ∀ u v : E,
      (u * v) ^ (Fintype.card K ^ s) =
        u ^ (Fintype.card K ^ s) * v ^ (Fintype.card K ^ s) := fun u v ↦
    mul_pow u v (Fintype.card K ^ s)
  have hfrob_inv : ∀ u : E,
      (u⁻¹) ^ (Fintype.card K ^ s) = (u ^ (Fintype.card K ^ s))⁻¹ := fun u ↦
    inv_pow u (Fintype.card K ^ s)
  have hnorm_formula : ∀ u : E,
      algebraMap (intermediateSubfield K E s) E
          (Algebra.norm (intermediateSubfield K E s) u) =
        u * u ^ (Fintype.card K ^ s) := fun u ↦ by
    rw [algebraMap_norm_intermediateSubfield hm hs u, hq, pow_succ']
  have htrace_formula : ∀ u : E,
      algebraMap (intermediateSubfield K E s) E
          (Algebra.trace (intermediateSubfield K E s) E u) =
        u + u ^ (Fintype.card K ^ s) := fun u ↦ by
    rw [algebraMap_trace_intermediateSubfield hm hs u, hq]
  apply (algebraMap (intermediateSubfield K E s) E).injective
  simp only [map_add, map_sub, map_mul, map_inv₀, hnorm_formula, htrace_formula, hfrob_add,
    hfrob_mul, hfrob_inv, hβ_inv, ha_fix]
  field_simp [haE]
  ring

private lemma sum_erase_zero_stdAddChar_hermitian_quad {K E : Type*} [Field K] [Fintype K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) {z : K} (hz : z ≠ 0)
    {a : intermediateSubfield K E s} (ha : a ≠ 0) (β : E) :
    ∑ x ∈ Finset.univ.erase (0 : E),
        AddChar.FiniteField.stdAddChar K
          (z * (Algebra.trace K (intermediateSubfield K E s)
            (a * Algebra.norm (intermediateSubfield K E s) x) +
            Algebra.trace K E (β * x))) =
      -((Fintype.card K : ℂ) ^ s) *
        AddChar.FiniteField.stdAddChar K
          (-z * Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) β * a⁻¹)) - 1 := by
  classical
  let shift : E := β ^ (Fintype.card K ^ s) * (algebraMap (intermediateSubfield K E s) E a)⁻¹
  let zFs : intermediateSubfield K E s := algebraMap K (intermediateSubfield K E s) z
  have hzFs : zFs ≠ 0 := (map_ne_zero _).mpr hz
  have hza : zFs * a ≠ 0 := mul_ne_zero hzFs ha
  have hterm : ∀ x : E,
      AddChar.FiniteField.stdAddChar K
        (z * (Algebra.trace K (intermediateSubfield K E s)
          (a * Algebra.norm (intermediateSubfield K E s) x) + Algebra.trace K E (β * x))) =
      AddChar.FiniteField.stdAddChar K
          (-z * Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) β * a⁻¹)) *
        AddChar.FiniteField.stdAddChar (intermediateSubfield K E s)
          ((zFs * a) * Algebra.norm (intermediateSubfield K E s) (x + shift)) := fun x ↦ by
    have htr_eq : Algebra.trace K E (β * x) =
        Algebra.trace K (intermediateSubfield K E s)
          (Algebra.trace (intermediateSubfield K E s) E (β * x)) :=
      trace_eq_trace_intermediateSubfield (β * x)
    rw [htr_eq, ← map_add, hermitian_complete_square hm hs ha β x, map_sub, mul_sub,
      sub_eq_add_neg, AddChar.map_add_eq_mul,
      mul_comm (AddChar.FiniteField.stdAddChar K (z * _))]
    congr 1
    · congr 1
      ring
    · have htr_z : z * Algebra.trace K (intermediateSubfield K E s)
          (a * Algebra.norm (intermediateSubfield K E s)
            (x + β ^ Fintype.card K ^ s *
              ((algebraMap (intermediateSubfield K E s) E) a)⁻¹)) =
          Algebra.trace K (intermediateSubfield K E s)
            (zFs * a * Algebra.norm (intermediateSubfield K E s) (x + shift)) := by
        dsimp only [zFs, shift]
        rw [← Algebra.smul_def z, Algebra.smul_def, mul_assoc, ← Algebra.smul_def z, map_smul,
          smul_eq_mul]
      rw [htr_z, ← AddChar.traceLift_apply, AddChar.FiniteField.traceLift_stdAddChar]
  have hfull :
      ∑ x : E,
          AddChar.FiniteField.stdAddChar K
            (z * (Algebra.trace K (intermediateSubfield K E s)
              (a * Algebra.norm (intermediateSubfield K E s) x) + Algebra.trace K E (β * x))) =
        AddChar.FiniteField.stdAddChar K
            (-z * Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) β * a⁻¹)) *
          (1 + ∑ u ∈ Finset.univ.erase (0 : E),
            AddChar.FiniteField.stdAddChar (intermediateSubfield K E s)
              ((zFs * a) * Algebra.norm (intermediateSubfield K E s) u)) := by
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hshift : ∑ x : E,
        AddChar.FiniteField.stdAddChar (intermediateSubfield K E s)
          ((zFs * a) * Algebra.norm (intermediateSubfield K E s) (x + shift)) =
        ∑ u : E, AddChar.FiniteField.stdAddChar (intermediateSubfield K E s)
          ((zFs * a) * Algebra.norm (intermediateSubfield K E s) u) :=
      Equiv.sum_comp (Equiv.addRight shift)
        (fun u ↦ AddChar.FiniteField.stdAddChar (intermediateSubfield K E s)
          ((zFs * a) * Algebra.norm (intermediateSubfield K E s) u))
    rw [hshift, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : E)), Algebra.norm_zero, mul_zero,
      AddChar.map_zero_eq_one]
  rw [sum_erase_zero_stdAddChar_norm_ne_zero hm hs hza] at hfull
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : E))] at hfull
  simp only [Algebra.norm_zero, mul_zero, map_zero, add_zero,
    AddChar.map_zero_eq_one] at hfull
  linear_combination hfull

end CharacterHelpers

/-! ### 2. Exponential Sum `\Delta(a, b, c)` (Lemma 4) and Defining-Set Size (Lemma 5) -/

section LengthAndDelta

/-- The exponential sum `\Delta(a, b, c)` of Lemma 4 (`main.tex:299-313`):
`∑_{y ∈ Kˣ} \varphi(y c) ∑_{x ∈ Eˣ} \varphi(y (\mathrm{Tr}_{F_s/K}(a \mathrm{N}_{E/F_s}(x)) +`
`\mathrm{Tr}_{E/K}(b x)))`. -/
@[expose] noncomputable def deltaSum (K E : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] (s : ℕ)
    (a : intermediateSubfield K E s) (b : E) (c : K) : ℂ :=
  ∑ y ∈ Finset.univ.erase (0 : K), AddChar.FiniteField.stdAddChar K (y * c) *
    ∑ x ∈ Finset.univ.erase (0 : E),
      AddChar.FiniteField.stdAddChar K
        (y * (Algebra.trace K (intermediateSubfield K E s)
          (a * Algebra.norm (intermediateSubfield K E s) x) + Algebra.trace K E (b * x)))

/-- Definitional expansion of `deltaSum`. -/
theorem deltaSum_def (K E : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] (s : ℕ)
    (a : intermediateSubfield K E s) (b : E) (c : K) :
    deltaSum K E s a b c =
      ∑ y ∈ Finset.univ.erase (0 : K), AddChar.FiniteField.stdAddChar K (y * c) *
        ∑ x ∈ Finset.univ.erase (0 : E),
          AddChar.FiniteField.stdAddChar K
            (y * (Algebra.trace K (intermediateSubfield K E s)
              (a * Algebra.norm (intermediateSubfield K E s) x) +
              Algebra.trace K E (b * x))) := rfl

/-- **Evaluation of `\Delta(a, b, c)` (Lemma 4)**:
for `0 < s`, `[E : K] = 2 * s`, `a ≠ 0`, `b : E`, and `c : K`, writing
`T = \mathrm{Tr}_{F_s/K}(\mathrm{N}_{E/F_s}(b) / a)`, `\Delta(a, b, c)` equals:
- `(q^s + 1)(1 - q)` if `c = 0` and `T = 0`;
- `q^s + 1 - q` if `c = 0` and `T ≠ 0`;
- `q^s + 1 - q^{s+1}` if `c ≠ 0` and `c = T`;
- `q^s + 1` if `c ≠ 0` and `c ≠ T`. -/
theorem deltaSum_eval {K E : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s)
    {a : intermediateSubfield K E s} (ha : a ≠ 0) (b : E) (c : K) :
    let T : K := Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b * a⁻¹)
    deltaSum K E s a b c =
      if c = 0 then
        if T = 0 then ((Fintype.card K : ℂ) ^ s + 1) * (1 - (Fintype.card K : ℂ))
        else (Fintype.card K : ℂ) ^ s + 1 - (Fintype.card K : ℂ)
      else
        if c = T then (Fintype.card K : ℂ) ^ s + 1 - (Fintype.card K : ℂ) ^ (s + 1)
        else (Fintype.card K : ℂ) ^ s + 1 := by
  intro T
  unfold deltaSum
  have hinner : ∀ y ∈ Finset.univ.erase (0 : K),
      AddChar.FiniteField.stdAddChar K (y * c) *
        ∑ x ∈ Finset.univ.erase (0 : E),
          AddChar.FiniteField.stdAddChar K
            (y * (Algebra.trace K (intermediateSubfield K E s)
              (a * Algebra.norm (intermediateSubfield K E s) x) + Algebra.trace K E (b * x))) =
      -((Fintype.card K : ℂ) ^ s) * AddChar.FiniteField.stdAddChar K (y * (c - T)) -
        AddChar.FiniteField.stdAddChar K (y * c) := fun y hy ↦ by
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    rw [sum_erase_zero_stdAddChar_hermitian_quad hm hs hy0 ha b, mul_sub, mul_one, ← mul_assoc,
      mul_comm (AddChar.FiniteField.stdAddChar K (y * c)), mul_assoc, ← AddChar.map_add_eq_mul]
    congr 3
    dsimp [T]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_erase_zero_stdAddChar_mul_eq_ite (c - T), sum_erase_zero_stdAddChar_mul_eq_ite c]
  simp only [sub_eq_zero]
  by_cases hc0 : c = 0
  · have h0T : (0 = T) ↔ (T = 0) := eq_comm
    simp only [hc0, ↓reduceIte, h0T]
    by_cases hT0 : T = 0
    · simp only [hT0, ↓reduceIte]
      ring
    · simp only [eq_false hT0, ↓reduceIte]
      ring
  · simp only [hc0, ↓reduceIte]
    by_cases hcT : c = T
    · simp only [hcT, ↓reduceIte, pow_succ]
      ring
    · simp only [hcT, ↓reduceIte]
      ring

/-- Specialization `\Delta(1, 0, c)` used in Lemma 5 and Theorem 7. -/
theorem deltaSum_one_zero {K E : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (c : K) :
    deltaSum K E s 1 0 c =
      if c = 0 then ((Fintype.card K : ℂ) ^ s + 1) * (1 - (Fintype.card K : ℂ))
      else (Fintype.card K : ℂ) ^ s + 1 := by
  have h := deltaSum_eval hm hs (one_ne_zero : (1 : intermediateSubfield K E s) ≠ 0) (0 : E) c
  dsimp only at h
  have hT : Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) (0 : E) * (1 : intermediateSubfield K E s)⁻¹) =
      0 := by simp
  rw [hT] at h
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte] at h ⊢
    exact h
  · simp only [hc, ↓reduceIte] at h ⊢
    exact h

/-- **Exact cardinality of the defining set `D` (Lemma 5)**:
for `0 < s` and `[E : K] = 2 * s`,
`|D| = (q^s + 1)(q^{s-1} - 1)` when `c = 0`, and `|D| = q^{s-1}(q^s + 1)` when `c ≠ 0`. -/
theorem card_definingCoord_eq {K E : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (c : K)
    [Fintype (DefiningCoord K E s c)] :
    Fintype.card (DefiningCoord K E s c) =
      if c = 0 then (Fintype.card K ^ s + 1) * (Fintype.card K ^ (s - 1) - 1)
      else Fintype.card K ^ (s - 1) * (Fintype.card K ^ s + 1) := by
  classical
  have := Fintype.ofFinite E
  let q : ℕ := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hcardE : Fintype.card E = q ^ (2 * s) := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K), hm,
      ← Fintype.card_eq_nat_card]
  have hsum_ind :
      (q : ℂ) * (Fintype.card (DefiningCoord K E s c) : ℂ) =
        ∑ x ∈ Finset.univ.erase (0 : E),
          ∑ y : K, AddChar.FiniteField.stdAddChar K
            (y * (Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) x) + c)) := by
    simp_rw [sum_stdAddChar_mul_eq_ite]
    rw [← Finset.sum_filter]
    have hcard_filt :
        ((Finset.univ.erase (0 : E)).filter fun x : E ↦
          Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) x) + c = 0).card =
        Fintype.card (DefiningCoord K E s c) := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp [mem_definingSet_iff, and_comm]
    rw [Finset.sum_const, hcard_filt, nsmul_eq_mul, mul_comm]
  have hsplit :
      ∑ x ∈ Finset.univ.erase (0 : E),
          ∑ y : K, AddChar.FiniteField.stdAddChar K
            (y * (Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) x) + c)) =
        ((q : ℂ) ^ (2 * s) - 1) + deltaSum K E s 1 0 c := by
    have hterm : ∀ x ∈ Finset.univ.erase (0 : E),
        ∑ y : K, AddChar.FiniteField.stdAddChar K
            (y * (Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) x) + c)) =
          1 + ∑ y ∈ Finset.univ.erase (0 : K),
            AddChar.FiniteField.stdAddChar K (y * c) *
              AddChar.FiniteField.stdAddChar K
                (y * Algebra.trace K (intermediateSubfield K E s)
                  (Algebra.norm (intermediateSubfield K E s) x)) := by
      intro x _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), zero_mul,
        AddChar.map_zero_eq_one]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_add, AddChar.map_add_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : E)), Finset.card_univ, hcardE, nsmul_eq_mul,
      mul_one, Nat.cast_sub (Nat.one_le_pow (2 * s) q hq_pos), Nat.cast_one, Nat.cast_pow]
    congr 1
    rw [Finset.sum_comm]
    unfold deltaSum
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  have hmain : (q : ℂ) * (Fintype.card (DefiningCoord K E s c) : ℂ) =
      ((q : ℂ) ^ (2 * s) - 1) + deltaSum K E s 1 0 c := hsum_ind.trans hsplit
  rw [deltaSum_one_zero hm hs c] at hmain
  have h2s : 2 * s = s + (s - 1 + 1) := by omega
  have hpow2s : (q : ℂ) ^ (2 * s) = (q : ℂ) * ((q : ℂ) ^ s * (q : ℂ) ^ (s - 1)) := by
    rw [h2s, pow_add, pow_add, pow_one]; ring
  have hpows : (q : ℂ) ^ s = (q : ℂ) * (q : ℂ) ^ (s - 1) := by
    have : s = s - 1 + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte] at hmain ⊢
    have halg : (q : ℂ) * (Fintype.card (DefiningCoord K E s 0) : ℂ) =
        (q : ℂ) * (((q : ℂ) ^ s + 1) * ((q : ℂ) ^ (s - 1) - 1)) := by
      calc (q : ℂ) * (Fintype.card (DefiningCoord K E s 0) : ℂ)
          = ((q : ℂ) ^ (2 * s) - 1) + ((q : ℂ) ^ s + 1) * (1 - (q : ℂ)) := hmain
        _ = ((q : ℂ) * ((q : ℂ) ^ s * (q : ℂ) ^ (s - 1)) - 1) +
              ((q : ℂ) ^ s + 1) * (1 - (q : ℂ)) := by rw [hpow2s]
        _ = (q : ℂ) * ((q : ℂ) ^ s * (q : ℂ) ^ (s - 1)) -
              ((q : ℂ) * (q : ℂ) ^ (s - 1)) * (q : ℂ) + (q : ℂ) ^ s - (q : ℂ) := by
            linear_combination -(q : ℂ) * hpows
        _ = (q : ℂ) * (((q : ℂ) ^ s + 1) * ((q : ℂ) ^ (s - 1) - 1)) := by
            linear_combination ((q : ℂ) + 1) * hpows
    have hcancel := mul_left_cancel₀ hq_ne halg
    have hnat : ((Fintype.card (DefiningCoord K E s 0) : ℕ) : ℂ) =
        (((q ^ s + 1) * (q ^ (s - 1) - 1) : ℕ) : ℂ) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
        Nat.cast_sub (Nat.one_le_pow (s - 1) q hq_pos)] using hcancel
    exact Nat.cast_injective hnat
  · simp only [hc, ↓reduceIte] at hmain ⊢
    have halg : (q : ℂ) * (Fintype.card (DefiningCoord K E s c) : ℂ) =
        (q : ℂ) * ((q : ℂ) ^ (s - 1) * ((q : ℂ) ^ s + 1)) := by
      linear_combination hmain + hpow2s + hpows
    have hcancel := mul_left_cancel₀ hq_ne halg
    have hnat : ((Fintype.card (DefiningCoord K E s c) : ℕ) : ℂ) =
        ((q ^ (s - 1) * (q ^ s + 1) : ℕ) : ℂ) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hcancel
    exact Nat.cast_injective hnat

/-- Length `n = (q^s + 1)(q^{s-1} - 1)` when `c = 0`. -/
theorem card_definingCoord_of_zero {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s)
    [Fintype (DefiningCoord K E s 0)] :
    Fintype.card (DefiningCoord K E s 0) =
      (Fintype.card K ^ s + 1) * (Fintype.card K ^ (s - 1) - 1) := by
  classical
  simpa using card_definingCoord_eq hm hs (0 : K)

/-- Length `n = q^{s-1}(q^s + 1)` when `c ≠ 0`. -/
theorem card_definingCoord_of_ne_zero {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) {c : K} (hc : c ≠ 0)
    [Fintype (DefiningCoord K E s c)] :
    Fintype.card (DefiningCoord K E s c) =
      Fintype.card K ^ (s - 1) * (Fintype.card K ^ s + 1) := by
  classical
  simpa [hc] using card_definingCoord_eq hm hs c

end LengthAndDelta

/-! ### 3. Triple Exponential Sum `S_c(b)` (Lemma 6) -/

section TripleSum

/-- The triple exponential sum `S_c(b)` of Lemma 6 (`main.tex:336-359`):
`∑_{x ∈ Eˣ} ∑_{y ∈ Kˣ} ∑_{z ∈ Kˣ} \varphi(z c) \varphi(y \mathrm{Tr}_{E/K}(b x) +`
`z \mathrm{Tr}_{F_s/K}(\mathrm{N}_{E/F_s}(x)))`. -/
@[expose] noncomputable def charTripleSum (K E : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] (s : ℕ) (c : K) (b : E) : ℂ :=
  ∑ x ∈ Finset.univ.erase (0 : E),
    ∑ y ∈ Finset.univ.erase (0 : K),
      ∑ z ∈ Finset.univ.erase (0 : K),
        AddChar.FiniteField.stdAddChar K (z * c) *
          AddChar.FiniteField.stdAddChar K
            (y * Algebra.trace K E (b * x) +
              z * Algebra.trace K (intermediateSubfield K E s)
                (Algebra.norm (intermediateSubfield K E s) x))

/-- Reduction of `charTripleSum` to a quadratic character sum over `K` (`main.tex:386`):
`S_c(b) = -∑_{y ∈ Kˣ} ∑_{z ∈ Kˣ} \varphi(z c) + q^s ∑_{z ∈ Kˣ} \varphi(z c) -`
`q^s ∑_{z ∈ Kˣ} \varphi(z c) ∑_{y ∈ K}`
`\varphi(-\mathrm{Tr}_{F_s/K}(\mathrm{N}_{E/F_s}(b) / z) y^2)`. -/
theorem charTripleSum_eq_sub_sum_sq {K E : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (c : K) (b : E) :
    charTripleSum K E s c b =
      -(∑ _ ∈ Finset.univ.erase (0 : K), ∑ z ∈ Finset.univ.erase (0 : K),
          AddChar.FiniteField.stdAddChar K (z * c)) +
        (Fintype.card K : ℂ) ^ s *
          ∑ z ∈ Finset.univ.erase (0 : K), AddChar.FiniteField.stdAddChar K (z * c) -
        (Fintype.card K : ℂ) ^ s *
          ∑ z ∈ Finset.univ.erase (0 : K), AddChar.FiniteField.stdAddChar K (z * c) *
            ∑ y : K, AddChar.FiniteField.stdAddChar K
              (-Algebra.trace K (intermediateSubfield K E s)
                (Algebra.norm (intermediateSubfield K E s) b *
                  (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) := by
  unfold charTripleSum
  have hswap :
      ∑ x ∈ Finset.univ.erase (0 : E),
          ∑ y ∈ Finset.univ.erase (0 : K),
            ∑ z ∈ Finset.univ.erase (0 : K),
              AddChar.FiniteField.stdAddChar K (z * c) *
                AddChar.FiniteField.stdAddChar K
                  (y * Algebra.trace K E (b * x) +
                    z * Algebra.trace K (intermediateSubfield K E s)
                      (Algebra.norm (intermediateSubfield K E s) x)) =
        ∑ y ∈ Finset.univ.erase (0 : K),
          ∑ z ∈ Finset.univ.erase (0 : K),
            AddChar.FiniteField.stdAddChar K (z * c) *
              ∑ x ∈ Finset.univ.erase (0 : E),
                AddChar.FiniteField.stdAddChar K
                  (z * (Algebra.trace K (intermediateSubfield K E s)
                      (Algebra.norm (intermediateSubfield K E s) x) +
                    Algebra.trace K E ((algebraMap K E (y * z⁻¹) * b) * x))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2
    rw [mul_assoc (algebraMap K E (y * z⁻¹)), ← Algebra.smul_def, LinearMap.map_smul,
      smul_eq_mul]
    have hzz : z * (y * z⁻¹) = y := by field_simp [hz0]
    have hlin : y * Algebra.trace K E (b * x) +
          z * Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) x) =
        z * (Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) x) +
            (y * z⁻¹) * Algebra.trace K E (b * x)) := by
      rw [mul_add, ← mul_assoc, hzz]
      ring
    exact hlin
  rw [hswap]
  have hinner : ∀ y ∈ Finset.univ.erase (0 : K), ∀ z ∈ Finset.univ.erase (0 : K),
      AddChar.FiniteField.stdAddChar K (z * c) *
        ∑ x ∈ Finset.univ.erase (0 : E),
          AddChar.FiniteField.stdAddChar K
            (z * (Algebra.trace K (intermediateSubfield K E s)
                (Algebra.norm (intermediateSubfield K E s) x) +
              Algebra.trace K E ((algebraMap K E (y * z⁻¹) * b) * x))) =
      -((Fintype.card K : ℂ) ^ s) *
        (AddChar.FiniteField.stdAddChar K (z * c) *
          AddChar.FiniteField.stdAddChar K
            (-Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b *
                (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2)) -
        AddChar.FiniteField.stdAddChar K (z * c) := by
    intro y _ z hz
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
    have h1 : (1 : intermediateSubfield K E s) ≠ 0 := one_ne_zero
    have hnorm1 : ∀ x : E,
        Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) x) =
        Algebra.trace K (intermediateSubfield K E s)
          (1 * Algebra.norm (intermediateSubfield K E s) x) := fun x ↦ by rw [one_mul]
    simp_rw [hnorm1]
    rw [sum_erase_zero_stdAddChar_hermitian_quad hm hs hz0 h1 (algebraMap K E (y * z⁻¹) * b)]
    have hnorm_scale :
        Algebra.norm (intermediateSubfield K E s) (algebraMap K E (y * z⁻¹) * b) *
            (1 : intermediateSubfield K E s)⁻¹ =
          (algebraMap K (intermediateSubfield K E s) (y * z⁻¹)) ^ 2 *
            Algebra.norm (intermediateSubfield K E s) b := by
      have htower : algebraMap K E (y * z⁻¹) =
          algebraMap (intermediateSubfield K E s) E
            (algebraMap K (intermediateSubfield K E s) (y * z⁻¹)) :=
        (IsScalarTower.algebraMap_apply K (intermediateSubfield K E s) E (y * z⁻¹)).symm
      rw [inv_one, mul_one, map_mul, htower, Algebra.norm_algebraMap,
        finrank_over_intermediateSubfield hm hs]
    rw [hnorm_scale, ← map_pow (algebraMap K (intermediateSubfield K E s)),
      ← Algebra.smul_def ((y * z⁻¹) ^ 2), LinearMap.map_smul, smul_eq_mul]
    have harg : -z * ((y * z⁻¹) ^ 2 *
        Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b)) =
        -Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b *
            (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2 := by
      rw [mul_comm (Algebra.norm (intermediateSubfield K E s) b),
        ← map_inv₀ (algebraMap K (intermediateSubfield K E s)) z,
        ← Algebra.smul_def z⁻¹, LinearMap.map_smul, smul_eq_mul]
      field_simp [hz0]
    rw [harg]
    ring
  have hsum_yz :
      ∑ y ∈ Finset.univ.erase (0 : K),
          ∑ z ∈ Finset.univ.erase (0 : K),
            AddChar.FiniteField.stdAddChar K (z * c) *
              ∑ x ∈ Finset.univ.erase (0 : E),
                AddChar.FiniteField.stdAddChar K
                  (z * (Algebra.trace K (intermediateSubfield K E s)
                      (Algebra.norm (intermediateSubfield K E s) x) +
                    Algebra.trace K E ((algebraMap K E (y * z⁻¹) * b) * x))) =
        -(∑ _ ∈ Finset.univ.erase (0 : K), ∑ z ∈ Finset.univ.erase (0 : K),
            AddChar.FiniteField.stdAddChar K (z * c)) -
          (Fintype.card K : ℂ) ^ s *
            ∑ z ∈ Finset.univ.erase (0 : K), AddChar.FiniteField.stdAddChar K (z * c) *
              ∑ y ∈ Finset.univ.erase (0 : K),
                AddChar.FiniteField.stdAddChar K
                  (-Algebra.trace K (intermediateSubfield K E s)
                    (Algebra.norm (intermediateSubfield K E s) b *
                      (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) := by
    have h1 :
        ∑ y ∈ Finset.univ.erase (0 : K),
            ∑ z ∈ Finset.univ.erase (0 : K),
              AddChar.FiniteField.stdAddChar K (z * c) *
                ∑ x ∈ Finset.univ.erase (0 : E),
                  AddChar.FiniteField.stdAddChar K
                    (z * (Algebra.trace K (intermediateSubfield K E s)
                        (Algebra.norm (intermediateSubfield K E s) x) +
                      Algebra.trace K E ((algebraMap K E (y * z⁻¹) * b) * x))) =
          ∑ y ∈ Finset.univ.erase (0 : K),
            ∑ z ∈ Finset.univ.erase (0 : K),
              (-((Fintype.card K : ℂ) ^ s) *
                  (AddChar.FiniteField.stdAddChar K (z * c) *
                    AddChar.FiniteField.stdAddChar K
                      (-Algebra.trace K (intermediateSubfield K E s)
                        (Algebra.norm (intermediateSubfield K E s) b *
                          (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2)) -
                AddChar.FiniteField.stdAddChar K (z * c)) :=
      Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ hinner y hy z hz
    rw [h1]
    simp_rw [Finset.sum_sub_distrib]
    rw [sub_eq_add_neg, add_comm, sub_eq_add_neg]
    congr 1
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm, neg_mul]
    congr 2
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  rw [hsum_yz]
  have herase_y : ∀ z : K,
      ∑ y ∈ Finset.univ.erase (0 : K),
          AddChar.FiniteField.stdAddChar K
            (-Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b *
                (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) =
        (∑ y : K, AddChar.FiniteField.stdAddChar K
          (-Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) b *
              (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2)) - 1 := fun z ↦ by
    have h0 := Finset.add_sum_erase (Finset.univ : Finset K)
      (fun y ↦ AddChar.FiniteField.stdAddChar K
        (-Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b *
            (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2))
      (Finset.mem_univ (0 : K))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      AddChar.map_zero_eq_one] at h0
    linear_combination h0
  simp_rw [herase_y, mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

private lemma trace_norm_mul_algebraMap_inv {K E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] (s : ℕ) (b : E) (z : K) :
    Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b *
        (algebraMap K (intermediateSubfield K E s) z)⁻¹) =
      z⁻¹ * Algebra.trace K (intermediateSubfield K E s)
        (Algebra.norm (intermediateSubfield K E s) b) := by
  rw [mul_comm, ← map_inv₀ (algebraMap K (intermediateSubfield K E s)) z,
    ← Algebra.smul_def z⁻¹, LinearMap.map_smul, smul_eq_mul]

private lemma sum_quad_stdAddChar_of_trace_norm_eq_zero {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Algebra K E] (s : ℕ) (c : K) (b : E)
    (htb : Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b) = 0) :
    ∑ z ∈ Finset.univ.erase (0 : K), AddChar.FiniteField.stdAddChar K (z * c) *
        ∑ y : K, AddChar.FiniteField.stdAddChar K
          (-Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) b *
              (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) =
      (∑ z ∈ Finset.univ.erase (0 : K), AddChar.FiniteField.stdAddChar K (z * c)) *
        (Fintype.card K : ℂ) := by
  have hinner0 : ∀ z ∈ Finset.univ.erase (0 : K),
      ∑ y : K, AddChar.FiniteField.stdAddChar K
        (-Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b *
            (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) =
      (Fintype.card K : ℂ) := fun z _ ↦ by
    simp only [trace_norm_mul_algebraMap_inv s b z, htb, mul_zero, neg_zero, zero_mul,
      AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun z hz ↦ by rw [hinner0 z hz]

private lemma neg_trace_norm_mul_algebraMap_inv_ne_zero {K E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] (s : ℕ) (b : E)
    {z : K} (hz0 : z ≠ 0)
    (htb : Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b) ≠ 0) :
    -Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b *
        (algebraMap K (intermediateSubfield K E s) z)⁻¹) ≠ 0 := by
  rw [trace_norm_mul_algebraMap_inv s b z]
  exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hz0) htb)

private lemma sum_quad_stdAddChar_of_charTwo_of_trace_norm_ne_zero {K E : Type*} [Field K]
    [Fintype K] [Field E] [Algebra K E] (s : ℕ)
    (hchar2 : ringChar K = 2) (b : E)
    (htb : Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b) ≠ 0)
    {z : K} (hz0 : z ≠ 0) :
    ∑ y : K, AddChar.FiniteField.stdAddChar K
      (-Algebra.trace K (intermediateSubfield K E s)
        (Algebra.norm (intermediateSubfield K E s) b *
          (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) = 0 := by
  classical
  have ha2 := neg_trace_norm_mul_algebraMap_inv_ne_zero s b hz0 htb
  have h2 := FiniteField.sum_stdAddChar_quadratic_of_charTwo hchar2
    (-Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b *
        (algebraMap K (intermediateSubfield K E s) z)⁻¹)) 0 0
  simpa [ha2] using h2

/-- **Evaluation of `S_0(b)` (Lemma 6, case `c = 0`)**:
for `0 < s`, `[E : K] = 2 * s`, `b : E`, and any finite field `K` of order `q`,
`S_0(b) = -(q - 1)^2 (q^s + 1)` if `\mathrm{Tr}_{F_s/K}(\mathrm{N}_{E/F_s}(b)) = 0`, and
`(q - 1)(q^s - q + 1)` otherwise. -/
theorem charTripleSum_of_zero {K E : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (b : E) :
    let Fs := intermediateSubfield K E s
    charTripleSum K E s 0 b =
      if Algebra.trace K Fs (Algebra.norm Fs b) = 0 then
        -(((Fintype.card K : ℂ) - 1) ^ 2 * ((Fintype.card K : ℂ) ^ s + 1))
      else
        ((Fintype.card K : ℂ) - 1) * ((Fintype.card K : ℂ) ^ s - (Fintype.card K : ℂ) + 1) := by
  dsimp only
  have hbase := charTripleSum_eq_sub_sum_sq hm hs (0 : K) b
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ, nsmul_eq_mul] at hbase
  have hcardK : ((Fintype.card K - 1 : ℕ) : ℂ) = (Fintype.card K : ℂ) - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hcardK] at hbase
  by_cases htb : Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b) = 0
  · simp only [htb, ↓reduceIte] at hbase ⊢
    have hsum0 := sum_quad_stdAddChar_of_trace_norm_eq_zero s (0 : K) b htb
    simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ, nsmul_eq_mul,
      hcardK] at hsum0
    rw [hsum0] at hbase
    rw [hbase]; ring
  · simp only [htb, ↓reduceIte] at hbase ⊢
    by_cases hchar2 : ringChar K = 2
    · have hinner2 : ∀ z ∈ Finset.univ.erase (0 : K),
          ∑ y : K, AddChar.FiniteField.stdAddChar K
            (-Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b *
                (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) = 0 := fun z hz ↦
        sum_quad_stdAddChar_of_charTwo_of_trace_norm_ne_zero s hchar2 b htb
          (Finset.mem_erase.mp hz).1
      rw [Finset.sum_congr rfl hinner2, Finset.sum_const_zero] at hbase
      rw [hbase]; ring
    · have hinner_odd : ∀ z ∈ Finset.univ.erase (0 : K),
          ∑ y : K, AddChar.FiniteField.stdAddChar K
            (-Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b *
                (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) =
          (quadraticChar K (-z⁻¹ * Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b)) : ℂ) *
            gaussSum ((quadraticChar K).ringHomComp (Int.castRingHom ℂ))
              (AddChar.FiniteField.stdAddChar K) := by
        intro z hz
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
        have ha2 := neg_trace_norm_mul_algebraMap_inv_ne_zero s b hz0 htb
        have hodd := FiniteField.sum_addChar_quadratic_of_odd hchar2
          (AddChar.FiniteField.isPrimitive_stdAddChar K) ha2 0 0
        simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_self, AddChar.map_zero_eq_one, one_mul] at hodd
        rw [hodd, trace_norm_mul_algebraMap_inv s b z, neg_mul]
      rw [Finset.sum_congr rfl hinner_odd, ← Finset.sum_mul] at hbase
      have hquad_sum :
          ∑ z ∈ Finset.univ.erase (0 : K),
              (quadraticChar K (-z⁻¹ * Algebra.trace K (intermediateSubfield K E s)
                (Algebra.norm (intermediateSubfield K E s) b)) : ℂ) = 0 := by
        let ψ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        have hne1 : ψ ≠ 1 :=
          (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar2)
        let a₀ : K := -Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b)
        have ha₀ : a₀ ≠ 0 := neg_ne_zero.mpr htb
        have herase_full :
            ∑ z ∈ Finset.univ.erase (0 : K), (quadraticChar K (z⁻¹ * a₀) : ℂ) =
              ∑ z : K, (quadraticChar K (z⁻¹ * a₀) : ℂ) := by
          rw [← Finset.add_sum_erase (Finset.univ : Finset K)
            (fun z : K ↦ (quadraticChar K (z⁻¹ * a₀) : ℂ)) (Finset.mem_univ (0 : K))]
          simp only [inv_zero, zero_mul, MulChar.map_zero, Int.cast_zero, zero_add]
        let invEquiv : K ≃ K :=
          { toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv }
        have hinv_comp :
            ∑ z : K, (quadraticChar K (z⁻¹ * a₀) : ℂ) =
              ∑ z : K, (quadraticChar K (z * a₀) : ℂ) :=
          Equiv.sum_comp invEquiv (fun z : K ↦ (quadraticChar K (z * a₀) : ℂ))
        have hmul_comp :
            ∑ z : K, (quadraticChar K (z * a₀) : ℂ) =
              ∑ w : K, (quadraticChar K w : ℂ) :=
          Equiv.sum_comp (Equiv.mulRight₀ a₀ ha₀) (fun w : K ↦ (quadraticChar K w : ℂ))
        have hzero : ∑ w : K, (quadraticChar K w : ℂ) = 0 := MulChar.sum_eq_zero_of_ne_one hne1
        have hrew :
            ∑ z ∈ Finset.univ.erase (0 : K),
                (quadraticChar K (-z⁻¹ * Algebra.trace K (intermediateSubfield K E s)
                  (Algebra.norm (intermediateSubfield K E s) b)) : ℂ) =
              ∑ z ∈ Finset.univ.erase (0 : K), (quadraticChar K (z⁻¹ * a₀) : ℂ) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          dsimp only [a₀]
          congr 2
          ring
        rw [hrew, herase_full, hinv_comp, hmul_comp, hzero]
      rw [hquad_sum, zero_mul, mul_zero, sub_zero] at hbase
      rw [hbase]; ring

/-- **Evaluation of `S_c(b)` for `c ≠ 0` and even `q` (Lemma 6, even-`q` branch)**:
for `0 < s`, `[E : K] = 2 * s`, `ringChar K = 2`, `c ≠ 0`, and `b : E`,
`S_c(b) = (q^s + 1)(q - 1)` if `\mathrm{Tr}_{F_s/K}(\mathrm{N}_{E/F_s}(b)) = 0`, and
`q - 1 - q^s` otherwise. -/
theorem charTripleSum_of_ne_zero_of_charTwo {K E : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) (b : E) :
    let Fs := intermediateSubfield K E s
    charTripleSum K E s c b =
      if Algebra.trace K Fs (Algebra.norm Fs b) = 0 then
        ((Fintype.card K : ℂ) ^ s + 1) * ((Fintype.card K : ℂ) - 1)
      else
        (Fintype.card K : ℂ) - 1 - (Fintype.card K : ℂ) ^ s := by
  dsimp only
  have hbase := charTripleSum_eq_sub_sum_sq hm hs c b
  have hsum_zc :
      ∑ z ∈ Finset.univ.erase (0 : K), AddChar.FiniteField.stdAddChar K (z * c) = -1 := by
    rw [sum_erase_zero_stdAddChar_mul_eq_ite c]
    simp only [hc, ↓reduceIte]
  have hsum_yzc :
      ∑ _ ∈ Finset.univ.erase (0 : K), ∑ z ∈ Finset.univ.erase (0 : K),
          AddChar.FiniteField.stdAddChar K (z * c) =
        -((Fintype.card K : ℂ) - 1) := by
    rw [hsum_zc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    ring
  rw [hsum_yzc, hsum_zc] at hbase
  have htr_z : ∀ z ∈ Finset.univ.erase (0 : K),
      Algebra.trace K (intermediateSubfield K E s)
        (Algebra.norm (intermediateSubfield K E s) b *
          (algebraMap K (intermediateSubfield K E s) z)⁻¹) =
        z⁻¹ * Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b) := fun z _ ↦
    trace_norm_mul_algebraMap_inv s b z
  by_cases htb : Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b) = 0
  · simp only [htb, ↓reduceIte] at hbase ⊢
    rw [sum_quad_stdAddChar_of_trace_norm_eq_zero s c b htb, hsum_zc] at hbase
    rw [hbase]; ring
  · simp only [htb, ↓reduceIte] at hbase ⊢
    have hinner2 : ∀ z ∈ Finset.univ.erase (0 : K),
        ∑ y : K, AddChar.FiniteField.stdAddChar K
          (-Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) b *
              (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) = 0 := fun z hz ↦
      sum_quad_stdAddChar_of_charTwo_of_trace_norm_ne_zero s hchar2 b htb
        (Finset.mem_erase.mp hz).1
    have hsum2 :
        ∑ z ∈ Finset.univ.erase (0 : K), AddChar.FiniteField.stdAddChar K (z * c) *
            ∑ y : K, AddChar.FiniteField.stdAddChar K
              (-Algebra.trace K (intermediateSubfield K E s)
                (Algebra.norm (intermediateSubfield K E s) b *
                  (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by rw [hinner2 z hz, mul_zero]
    rw [hsum2] at hbase
    rw [hbase]; ring

/-- **Evaluation of `S_c(b)` for `c ≠ 0` and odd `q` (Lemma 6, odd-`q` branch)**:
for `0 < s`, `[E : K] = 2 * s`, `ringChar K ≠ 2`, `c ≠ 0`, and `b : E`, writing
`p = ringChar K` and `e = Module.finrank (ZMod p) K`,
`S_c(b) = (q^s + 1)(q - 1)` if `\mathrm{Tr}_{F_s/K}(\mathrm{N}_{E/F_s}(b)) = 0`, and
`(q - 1) - q^s (1 + (-1)^{((p-1)/2)^2 e} q \eta(-c \mathrm{Tr}_{F_s/K}(\mathrm{N}_{E/F_s}(b))))`
otherwise. -/
theorem charTripleSum_of_ne_zero_of_odd {K E : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar : ringChar K ≠ 2)
    {c : K} (hc : c ≠ 0) (b : E) :
    let _ := ZMod.algebra K (ringChar K)
    let Fs := intermediateSubfield K E s
    charTripleSum K E s c b =
      if Algebra.trace K Fs (Algebra.norm Fs b) = 0 then
        ((Fintype.card K : ℂ) ^ s + 1) * ((Fintype.card K : ℂ) - 1)
      else
        ((Fintype.card K : ℂ) - 1) -
          (Fintype.card K : ℂ) ^ s *
            (1 + (-1 : ℂ) ^ (((ringChar K - 1) / 2) ^ 2 *
                Module.finrank (ZMod (ringChar K)) K) *
              (Fintype.card K : ℂ) *
              (quadraticChar K (-c * Algebra.trace K Fs (Algebra.norm Fs b)) : ℂ)) := by
  intro _
  dsimp only
  have hbase := charTripleSum_eq_sub_sum_sq hm hs c b
  have hsum_zc :
      ∑ z ∈ Finset.univ.erase (0 : K), AddChar.FiniteField.stdAddChar K (z * c) = -1 := by
    rw [sum_erase_zero_stdAddChar_mul_eq_ite c]
    simp only [hc, ↓reduceIte]
  have hsum_yzc :
      ∑ _ ∈ Finset.univ.erase (0 : K), ∑ z ∈ Finset.univ.erase (0 : K),
          AddChar.FiniteField.stdAddChar K (z * c) =
        -((Fintype.card K : ℂ) - 1) := by
    rw [hsum_zc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    ring
  rw [hsum_yzc, hsum_zc] at hbase
  have htr_z : ∀ z ∈ Finset.univ.erase (0 : K),
      Algebra.trace K (intermediateSubfield K E s)
        (Algebra.norm (intermediateSubfield K E s) b *
          (algebraMap K (intermediateSubfield K E s) z)⁻¹) =
        z⁻¹ * Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b) := fun z _ ↦
    trace_norm_mul_algebraMap_inv s b z
  by_cases htb : Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b) = 0
  · simp only [htb, ↓reduceIte] at hbase ⊢
    rw [sum_quad_stdAddChar_of_trace_norm_eq_zero s c b htb, hsum_zc] at hbase
    rw [hbase]; ring
  · simp only [htb, ↓reduceIte] at hbase ⊢
    let G := gaussSum ((quadraticChar K).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar K)
    have hinner_odd : ∀ z ∈ Finset.univ.erase (0 : K),
        AddChar.FiniteField.stdAddChar K (z * c) *
          ∑ y : K, AddChar.FiniteField.stdAddChar K
            (-Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b *
                (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) =
        (G * (quadraticChar K (-c * Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) b)) : ℂ)) *
          (AddChar.FiniteField.stdAddChar K (z * c) * (quadraticChar K (z * c) : ℂ)) := by
      intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
      have ha2 := neg_trace_norm_mul_algebraMap_inv_ne_zero s b hz0 htb
      have hodd := FiniteField.sum_addChar_quadratic_of_odd hchar
        (AddChar.FiniteField.isPrimitive_stdAddChar K) ha2 0 0
      simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_self, AddChar.map_zero_eq_one, one_mul] at hodd
      rw [hodd, htr_z z hz]
      have hquad_id :
          quadraticChar K (-(z⁻¹ * Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b))) =
            quadraticChar K (-c * Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b)) *
              quadraticChar K (z * c) := by
        have hinv_eq : quadraticChar K (z⁻¹) = quadraticChar K z := by
          have hsq : quadraticChar K z * quadraticChar K z = 1 := by
            rw [← sq]; exact quadraticChar_sq_one hz0
          have hmul1 : quadraticChar K (z⁻¹) * quadraticChar K z = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hz0, map_one]
          calc quadraticChar K (z⁻¹)
              = quadraticChar K (z⁻¹) * 1 := (mul_one _).symm
            _ = quadraticChar K (z⁻¹) * (quadraticChar K z * quadraticChar K z) := by rw [hsq]
            _ = (quadraticChar K (z⁻¹) * quadraticChar K z) * quadraticChar K z := by ring
            _ = quadraticChar K z := by rw [hmul1, one_mul]
        have hcsq : quadraticChar K c * quadraticChar K c = 1 := by
          rw [← sq]; exact quadraticChar_sq_one hc
        have harg1 : -(z⁻¹ * Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b)) =
            z⁻¹ * (-Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b)) := by ring
        have harg2 : -c * Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b) =
            c * (-Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) b)) := by ring
        rw [harg1, harg2, map_mul, map_mul, map_mul (quadraticChar K) z c, hinv_eq]
        calc quadraticChar K z *
              quadraticChar K (-Algebra.trace K (intermediateSubfield K E s)
                (Algebra.norm (intermediateSubfield K E s) b))
            = (quadraticChar K c * quadraticChar K c) *
                (quadraticChar K z *
                  quadraticChar K (-Algebra.trace K (intermediateSubfield K E s)
                    (Algebra.norm (intermediateSubfield K E s) b))) := by rw [hcsq, one_mul]
          _ = quadraticChar K c *
                quadraticChar K (-Algebra.trace K (intermediateSubfield K E s)
                  (Algebra.norm (intermediateSubfield K E s) b)) *
                (quadraticChar K z * quadraticChar K c) := by ring
      rw [hquad_id]
      push_cast
      dsimp [G]
      ring
    have hsum_G :
        ∑ z ∈ Finset.univ.erase (0 : K),
            AddChar.FiniteField.stdAddChar K (z * c) *
              ∑ y : K, AddChar.FiniteField.stdAddChar K
                (-Algebra.trace K (intermediateSubfield K E s)
                  (Algebra.norm (intermediateSubfield K E s) b *
                    (algebraMap K (intermediateSubfield K E s) z)⁻¹) * y ^ 2) =
          G ^ 2 * (quadraticChar K (-c * Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) b)) : ℂ) := by
      rw [Finset.sum_congr rfl hinner_odd, ← Finset.mul_sum]
      have hgauss_c :
          ∑ z ∈ Finset.univ.erase (0 : K),
              AddChar.FiniteField.stdAddChar K (z * c) * (quadraticChar K (z * c) : ℂ) = G := by
        have hshift := Equiv.sum_comp (Equiv.mulRight₀ c hc)
          (fun w : K ↦ AddChar.FiniteField.stdAddChar K w * (quadraticChar K w : ℂ))
        have herase_shift :
            ∑ z ∈ Finset.univ.erase (0 : K),
                AddChar.FiniteField.stdAddChar K (z * c) * (quadraticChar K (z * c) : ℂ) =
              ∑ w ∈ Finset.univ.erase (0 : K),
                AddChar.FiniteField.stdAddChar K w * (quadraticChar K w : ℂ) := by
          have h0 := hshift
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
            ← Finset.add_sum_erase (Finset.univ : Finset K)
              (fun w ↦ AddChar.FiniteField.stdAddChar K w * (quadraticChar K w : ℂ))
              (Finset.mem_univ (0 : K))] at h0
          simp only [Equiv.mulRight₀_apply, zero_mul, AddChar.map_zero_eq_one] at h0
          linear_combination h0
        rw [herase_shift]
        dsimp [G]
        rw [gaussSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
        simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom, MulChar.map_zero,
          zero_mul, zero_add]
        refine Finset.sum_congr rfl fun w _ ↦
          mul_comm (AddChar.FiniteField.stdAddChar K w) _
      rw [hgauss_c]
      ring
    rw [hsum_G] at hbase
    have hGsq := FiniteField.gaussSum_quadraticChar_stdAddChar_sq hchar
    dsimp only at hGsq
    change G ^ 2 = _ at hGsq
    rw [hGsq] at hbase
    rw [hbase]; ring

end TripleSum

end Papers.arxiv_2103_13633
