module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On the Jacobian Conjecture
   and ideal membership for degree $d$-linear maps", arXiv:2111.03771,
   https://arxiv.org/abs/2111.03771. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03771.FernSymmetry

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Variable Non-Membership, Dual Annihilators, and Nilpotent/Characteristic Ideals

Section 5 (``, `main.tex:427-488`) of Mario DeFranco, *"On the Jacobian Conjecture
and ideal membership for degree $d$-linear maps"* (`arXiv:2111.03771`): span of `jacGenList`,
universal dual annihilator and $S_3$-orbit non-membership, `nil2Ideal` and `charPolyIdeal`
(`= jacobianIdeal 1 n`) with `d = 2, 3` certificates, and Section 5 errata and non-vacuity.
-/

public section

namespace Papers.arxiv_2111_03771

private theorem poly_coeff_add {R σ : Type*} [CommSemiring R] (p q : MvPolynomial σ R)
    (α : σ →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) α
private theorem monDigit_eq (m k : ℕ) : monDigit m k = (m / 64 ^ k) % 64 := rfl
private theorem varMon_eq (i j : Fin 3) : varMon i j = 64 ^ (3 * i.1 + j.1) := rfl
private theorem monMaxDigit_eq (m b : ℕ) :
    monMaxDigit m b = ((m < 64 ^ 9) && (List.finRange 9).all fun k ↦ monDigit m k.1 ≤ b) := rfl
private theorem monDigit_mod_pow64 (m n k : ℕ) :
    monDigit (m % 64 ^ n) k = if k < n then monDigit m k else 0 := by
  rw [monDigit_eq, monDigit_eq]; split_ifs with hk
  · rw [show 64 ^ n = 64 ^ k * (64 * 64 ^ (n - k - 1)) by
      rw [← pow_succ', ← pow_add, show k + (n - k - 1 + 1) = n by omega],
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  · rw [Nat.div_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega))), Nat.zero_mod]
private theorem eq_mod_add_digit_mul_pow64 {m n : ℕ} (hm : m < 64 ^ (n + 1)) :
    m = m % 64 ^ n + monDigit m n * 64 ^ n := by
  rw [monDigit_eq, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by simpa [pow_succ'] using hm)), add_comm, mul_comm]; exact (Nat.div_add_mod _ _).symm
private theorem eq_of_monDigit_eq : ∀ (n m₁ m₂ : ℕ), m₁ < 64 ^ n → m₂ < 64 ^ n →
    (∀ k < n, monDigit m₁ k = monDigit m₂ k) → m₁ = m₂
  | 0, _, _, h₁, h₂, _ => by simp at h₁ h₂; omega
  | n + 1, m₁, m₂, h₁, h₂, hd => by
    rw [eq_mod_add_digit_mul_pow64 h₁, eq_mod_add_digit_mul_pow64 h₂, hd n (Nat.lt_succ_self n),
      eq_of_monDigit_eq n (m₁ % 64 ^ n) (m₂ % 64 ^ n) (Nat.mod_lt _ (by positivity))
        (Nat.mod_lt _ (by positivity)) fun k hk ↦ by
          simp [monDigit_mod_pow64, hk, hd k (by omega)]]

/-! ### 1. Exact Span of `jacGenList d` (`2 ≤ d ≤ 10`) -/
section JacGenSpan

private theorem digit3_eq (a k : ℕ) : digit3 a k = (a / 64 ^ k) % 64 := rfl
private theorem mon3MaxDigit_eq (a b : ℕ) : mon3MaxDigit a b =
    ((a < 64 ^ 3) && (digit3 a 0 ≤ b) && (digit3 a 1 ≤ b) && (digit3 a 2 ≤ b)) := rfl
private theorem unpack3_zero : unpack3 0 = 0 := by
  simpa using (unpack3_add (by decide : mon3MaxDigit 0 0 = true)
    (by decide : mon3MaxDigit 0 0 = true) (by omega)).symm
private theorem mon3MaxDigit_d {a b : ℕ} (ha : mon3MaxDigit a b = true) :
    a < 64 ^ 3 ∧ digit3 a 0 ≤ b ∧ digit3 a 1 ≤ b ∧ digit3 a 2 ≤ b := by
  rw [mon3MaxDigit_eq] at ha; simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using ha
private theorem poly3Bound_mem : ∀ {bx ba : ℕ} {P : Poly3}, poly3Bound bx ba P = true →
    ∀ {a p}, (a, p) ∈ P → mon3MaxDigit a bx = true ∧ polyMaxDigit ba p = true
  | _, _, [], _, _, _, h => by simp at h
  | _, _, _ :: _, hP, _, _, h => by
    rw [poly3Bound_cons] at hP
    exact (List.mem_cons.mp h).elim (by rintro rfl; exact ⟨hP.1, hP.2.1⟩) (poly3Bound_mem hP.2.2)
private theorem evalMon3_unit {c0 c1 c2 : ℕ} (h0 : c0 ≤ 1) (h1 : c1 ≤ 1) (h2 : c2 ≤ 1) :
    let s := c0 * 64 ^ (0 : Fin 3).1 + c1 * 64 ^ (1 : Fin 3).1 + c2 * 64 ^ (2 : Fin 3).1
    mon3MaxDigit s 1 = true ∧ evalMon3 s = MvPolynomial.monomial (unpack3 s) 1 ∧
      unpack3 s = Finsupp.single 0 c0 + Finsupp.single 1 c1 + Finsupp.single 2 c2 := by
  have hb : ∀ j : Fin 3, ∀ c ≤ 1, mon3MaxDigit (c * 64 ^ j.1) 1 = true ∧
      evalMon3 (c * 64 ^ j.1) = MvPolynomial.monomial (unpack3 (c * 64 ^ j.1)) 1 ∧
      unpack3 (c * 64 ^ j.1) = Finsupp.single j c := fun j c hc ↦ by
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · simp [evalMon3_zero, unpack3_zero, show mon3MaxDigit 0 1 = true by decide]
    · exact ⟨by fin_cases j <;> decide, by rw [one_mul, evalMon3_single, unpack3_single]; rfl,
        by simpa using unpack3_single j⟩
  obtain ⟨b0, e0, u0⟩ := hb 0 _ h0; obtain ⟨b1, e1, u1⟩ := hb 1 _ h1
  obtain ⟨b2, e2, u2⟩ := hb 2 _ h2; have b01 := mon3MaxDigit_add b0 b1 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [mon3MaxDigit_eq]; simp [digit3_eq]; omega
  · rw [evalMon3_add b01 b2 (by omega), evalMon3_add b0 b1 (by omega), e0, e1, e2,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
      ← unpack3_add b0 b1 (by omega), ← unpack3_add b01 b2 (by omega)]
  · rw [unpack3_add b01 b2 (by omega), unpack3_add b0 b1 (by omega), u0, u1, u2]
private theorem evalMon3_and_unpack3_bound : ∀ (b a : ℕ), b ≤ 63 → mon3MaxDigit a b = true →
    evalMon3 a = MvPolynomial.monomial (unpack3 a) 1 ∧ ∀ j : Fin 3, unpack3 a j = digit3 a j.1
  | 0, a, _, ha => by
    obtain ⟨_, d0, d1, d2⟩ := mon3MaxDigit_d ha; simp only [digit3_eq] at d0 d1 d2
    obtain rfl : a = 0 := by omega
    exact ⟨by simp [evalMon3_zero, unpack3_zero],
      fun j ↦ by fin_cases j <;> simp [unpack3_zero, digit3_eq]⟩
  | b + 1, a, hb, ha => by
    obtain ⟨_, _, _, _⟩ := mon3MaxDigit_d ha
    let c (k : ℕ) := if digit3 a k = 0 then 0 else 1
    let s := c 0 * 64 ^ (0 : Fin 3).1 + c 1 * 64 ^ (1 : Fin 3).1 + c 2 * 64 ^ (2 : Fin 3).1
    have hc : ∀ k, c k ≤ 1 := fun k ↦ by dsimp [c]; split_ifs <;> omega
    have hsub : a = (a - s) + s ∧ a - s < 64 ^ 3 ∧ digit3 (a - s) 0 = digit3 a 0 - c 0 ∧
        digit3 (a - s) 1 = digit3 a 1 - c 1 ∧ digit3 (a - s) 2 = digit3 a 2 - c 2 := by
      dsimp [s, c]; simp only [digit3_eq] at *; norm_num at *; split_ifs <;> omega
    have ha' : mon3MaxDigit (a - s) b = true := by
      rw [mon3MaxDigit_eq, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      dsimp [c] at *; split_ifs <;> exact ⟨⟨⟨hsub.2.1, by omega⟩, by omega⟩, by omega⟩
    obtain ⟨hs_bd, hes, hus⟩ := evalMon3_unit (hc 0) (hc 1) (hc 2)
    obtain ⟨hea, hua⟩ := evalMon3_and_unpack3_bound b (a - s) (by omega) ha'
    refine ⟨?_, fun j ↦ ?_⟩ <;> (conv_lhs => rw [hsub.1])
    · rw [evalMon3_add ha' hs_bd (by omega), hea, hes, MvPolynomial.monomial_mul_monomial,
        mul_one, ← unpack3_add ha' hs_bd (by omega), ← hsub.1]
    · rw [unpack3_add ha' hs_bd (by omega), Finsupp.add_apply, hua, hus]
      fin_cases j <;> simp [hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2, c] <;> split_ifs <;> omega
private theorem unpack3_eq_iff63 {a₁ a₂ : ℕ} (h₁ : mon3MaxDigit a₁ 63 = true)
    (h₂ : mon3MaxDigit a₂ 63 = true) : unpack3 a₁ = unpack3 a₂ ↔ a₁ = a₂ :=
  ⟨fun heq ↦ eq_of_monDigit_eq 3 a₁ a₂ (mon3MaxDigit_d h₁).1 (mon3MaxDigit_d h₂).1 fun k hk ↦ by
    have hk0 := DFunLike.congr_fun heq ⟨k, hk⟩
    rwa [(evalMon3_and_unpack3_bound 63 a₁ le_rfl h₁).2,
      (evalMon3_and_unpack3_bound 63 a₂ le_rfl h₂).2] at hk0, fun h ↦ by rw [h]⟩

/-- If no term of bounded `Poly3` unpacks to `α`, then `(evalPoly3 P).coeff α = 0`. -/
theorem coeff_evalPoly3_eq_zero_of_forall_unpack3_ne {P : Poly3} {bx ba : ℕ}
    (hP : poly3Bound bx ba P = true) (hbx : bx ≤ 63) {α : Fin 3 →₀ ℕ}
    (hne : ∀ ap ∈ P, unpack3 ap.1 ≠ α) : (evalPoly3 P).coeff α = 0 := by
  induction P with
  | nil => simp
  | cons ap t ih =>
    rcases ap with ⟨a, p⟩; rw [poly3Bound_cons] at hP
    rw [evalPoly3_cons, poly_coeff_add, (evalMon3_and_unpack3_bound 63 a le_rfl
      (mon3MaxDigit_mono hbx hP.1)).1, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h (hne (a, p) (by simp)),
      zero_add, ih hP.2.2 fun ap' h ↦ hne ap' (by simp [h])]

private theorem isStrictlySorted3_head_lt : ∀ {a' : ℕ} {p' : SparsePoly} {t : Poly3},
    isStrictlySorted3 ((a', p') :: t) = true →
    (∀ a'' p'', (a'', p'') ∈ t → a' < a'') ∧ isStrictlySorted3 t = true
  | _, _, [], _ => ⟨fun _ _ h ↦ by simp at h, rfl⟩
  | a', _, (a'', p'') :: t', hs => by
    change (decide (a' < a'') && isStrictlySorted3 ((a'', p'') :: t')) = true at hs
    rw [Bool.and_eq_true, decide_eq_true_eq] at hs
    have ⟨ih, _⟩ := isStrictlySorted3_head_lt hs.2
    exact ⟨fun _ _ h ↦ (List.mem_cons.mp h).elim
      (fun e ↦ by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; exact hs.1)
      fun hm ↦ hs.1.trans (ih _ _ hm), hs.2⟩
private theorem coeff_evalPoly3_eq_of_isStrictlySorted3 {P : Poly3} {bx ba a : ℕ} {p : SparsePoly}
    (hP : poly3Bound bx ba P = true) (hbx : bx ≤ 63) (hs : isStrictlySorted3 P = true)
    (hmem : (a, p) ∈ P) : (evalPoly3 P).coeff (unpack3 a) = evalPoly p := by
  induction P with
  | nil => simp at hmem
  | cons ap t ih =>
    rcases ap with ⟨a', p'⟩; rw [poly3Bound_cons] at hP
    obtain ⟨hlt, hts⟩ := isStrictlySorted3_head_lt hs
    rw [evalPoly3_cons, poly_coeff_add, (evalMon3_and_unpack3_bound 63 a' le_rfl
      (mon3MaxDigit_mono hbx hP.1)).1, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    rcases List.mem_cons.mp hmem with h1 | h2
    · cases h1
      rw [coeff_evalPoly3_eq_zero_of_forall_unpack3_ne hP.2.2 hbx fun ⟨a'', p''⟩ hm hu ↦
        (hlt a'' p'' hm).ne ((unpack3_eq_iff63 (mon3MaxDigit_mono hbx
          (poly3Bound_mem hP.2.2 hm).1) (mon3MaxDigit_mono hbx hP.1)).mp hu).symm,
        add_zero]; simp
    · have hu : unpack3 a' ≠ unpack3 a := fun hu ↦ (hlt a p h2).ne ((unpack3_eq_iff63
        (mon3MaxDigit_mono hbx hP.1) (mon3MaxDigit_mono hbx (poly3Bound_mem hP.2.2 h2).1)).mp hu)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, zero_add]; exact ih hP.2.2 hts h2

/-- For `2 ≤ d ≤ 10` with strictly sorted `degLinearJacPoly3 d`, `jacobianIdeal d 3` equals
the ideal generated by `(jacGenList d).map (fun ap ↦ evalPoly ap.2)`. -/
theorem jacobianIdeal_three_eq_span_jacGenList {d : ℕ} (hd : 2 ≤ d) (hd10 : d ≤ 10)
    (hs : isStrictlySorted3 (degLinearJacPoly3 d) = true) : jacobianIdeal d 3 =
      Ideal.span (Set.image evalPoly { g | g ∈ (jacGenList d).map Prod.snd }) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨g, hg, h⟩ ↦
    h ▸ (jacGenList_spec hd hd10 hs).1 g hg)
  rw [jacobianIdeal_of_two_le hd 3, Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
  rw [SetLike.mem_coe, jacobianCoeff_def]
  obtain ⟨hev, hbd⟩ := evalPoly3_degLinearJacPoly3 (d := d) (by omega) (by omega); rw [← hev]
  by_cases hex : ∃ ap ∈ degLinearJacPoly3 d, unpack3 ap.1 = α
  · rcases hex with ⟨⟨a, q⟩, hmem, rfl⟩
    have ha0 : a ≠ 0 := fun ha0 ↦ by subst ha0; exact hα unpack3_zero
    rw [coeff_evalPoly3_eq_of_isStrictlySorted3 hbd (by omega) hs hmem]
    by_cases hq : q.isEmpty
    · rw [List.isEmpty_iff.mp hq, evalPoly_nil]; exact Submodule.zero_mem _
    · exact Ideal.subset_span ⟨q, List.mem_map.mpr ⟨(a, q), List.mem_filter.mpr
        ⟨hmem, by simp [ha0, hq]⟩, rfl⟩, rfl⟩
  · push Not at hex; rw [coeff_evalPoly3_eq_zero_of_forall_unpack3_ne hbd (by omega) hex]
    exact Submodule.zero_mem _

end JacGenSpan

/-! ### 2. Universal Dual Functional and 6-Element $S_3$-Orbit Non-Membership (`d = 2, 3, 4`) -/
section DualAnnihilator

private noncomputable def unpackMon (m : ℕ) : (Fin 3 × Fin 3) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ij ↦ monDigit m (3 * ij.1.1 + ij.2.1)
private theorem unpackMon_apply (m : ℕ) (i j : Fin 3) :
    unpackMon m (i, j) = monDigit m (3 * i.1 + j.1) := by simp [unpackMon]
private theorem unpackMon_zero : unpackMon 0 = 0 := by
  ext ⟨i, j⟩; simp [unpackMon_apply, monDigit_eq]
private theorem monMaxDigit_d {m b : ℕ} (hm : monMaxDigit m b = true) :
    m < 64 ^ 9 ∧ ∀ k : Fin 9, monDigit m k.1 ≤ b := by
  rw [monMaxDigit_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
  exact ⟨hm.1, fun k ↦ decide_eq_true_eq.mp (hm.2 k (List.mem_finRange k))⟩
private theorem unpackMon_add {m₁ m₂ b₁ b₂ : ℕ} (h₁ : monMaxDigit m₁ b₁ = true)
    (h₂ : monMaxDigit m₂ b₂ = true) (hb : b₁ + b₂ < 64) :
    unpackMon (m₁ + m₂) = unpackMon m₁ + unpackMon m₂ := by
  ext ⟨i, j⟩; simp only [Finsupp.add_apply, unpackMon_apply]
  exact monDigit_add_of_lt fun r _ ↦ by
    have d1 := (monMaxDigit_d h₁).2 ⟨r, by omega⟩
    have d2 := (monMaxDigit_d h₂).2 ⟨r, by omega⟩; dsimp at d1 d2; omega
private theorem unpackMon_eq_iff {m₁ m₂ : ℕ} (h₁ : monMaxDigit m₁ 63 = true)
    (h₂ : monMaxDigit m₂ 63 = true) : unpackMon m₁ = unpackMon m₂ ↔ m₁ = m₂ :=
  ⟨fun h ↦ eq_of_monDigit_eq 9 m₁ m₂ (monMaxDigit_d h₁).1 (monMaxDigit_d h₂).1 fun k hk ↦ by
    simpa [unpackMon_apply, show 3 * (k / 3) + k % 3 = k by omega] using
      DFunLike.congr_fun h (⟨k / 3, by omega⟩, ⟨k % 3, by omega⟩), fun h ↦ h ▸ rfl⟩
private theorem monDigit_pow64 (k j : ℕ) : monDigit (64 ^ k) j = if j = k then 1 else 0 := by
  rw [monDigit_eq]; rcases lt_trichotomy j k with h | rfl | h
  · rw [ite_eq_right_iff.mpr fun e ↦ absurd e h.ne,
      show 64 ^ k = 64 ^ (k - j - 1) * 64 * 64 ^ j by
        rw [← Nat.pow_succ, ← pow_add, show k - j - 1 + 1 + j = k by omega],
      Nat.mul_div_cancel _ (by positivity), Nat.mul_mod_left]
  · simp [Nat.div_self (Nat.pow_pos (by omega : 0 < 64))]
  · rw [ite_eq_right_iff.mpr fun e ↦ absurd e h.ne',
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right (a := 64) (by omega) h), Nat.zero_mod]
private theorem mul_pow64_spec : ∀ d : ℕ, d ≤ 31 → ∀ i j : Fin 3,
    monMaxDigit (d * varMon i j) d = true ∧
    evalMon (d * varMon i j) = MvPolynomial.monomial (unpackMon (d * varMon i j)) 1 ∧
    unpackMon (d * varMon i j) = Finsupp.single (i, j) d
  | 0, _, _, _ => ⟨by simpa using monMaxDigit_zero, by simp [evalMon_zero, unpackMon_zero],
      by simp [unpackMon_zero]⟩
  | d + 1, hd, i, j => by
    have hadd : (d + 1) * varMon i j = d * varMon i j + varMon i j := by ring
    obtain ⟨hbd, hev, hun⟩ := mul_pow64_spec d (by omega) i j; have hv := monMaxDigit_varMon i j
    have huv : unpackMon (varMon i j) = Finsupp.single (i, j) 1 := by
      ext ⟨u, v⟩; rw [unpackMon_apply, varMon_eq, Finsupp.single_apply, monDigit_pow64]
      simp [show 3 * u.1 + v.1 = 3 * i.1 + j.1 ↔ (i, j) = (u, v) by
        simp [Prod.mk.injEq, Fin.ext_iff]; omega]
    have hun' : unpackMon ((d + 1) * varMon i j) = Finsupp.single (i, j) (d + 1) := by
      rw [hadd, unpackMon_add hbd hv (by omega), hun, huv, Finsupp.single_add]
    refine ⟨hadd ▸ monMaxDigit_add hbd hv (by omega), ?_, hun'⟩; (conv_lhs => rw [hadd])
    rw [evalMon_add hbd hv (by omega), hev, evalMon_varMon, paramVar_def,
      show MvPolynomial.X (i, j) = MvPolynomial.monomial (Finsupp.single (i, j) 1) (1 : ℚ)
        from rfl, MvPolynomial.monomial_mul_monomial, mul_one, hun, ← Finsupp.single_add, ← hun']
private theorem evalMon_eq_monomial_unpackMon_aux : ∀ n m : ℕ, n ≤ 9 → m < 64 ^ n →
    monMaxDigit m 31 = true → evalMon m = MvPolynomial.monomial (unpackMon m) 1
  | 0, m, _, hm, _ => by obtain rfl : m = 0 := (by omega); simp [evalMon_zero, unpackMon_zero]
  | n + 1, m, hn, hm_lt, hm_bd => by
    let m₀ := m % 64 ^ n; have hd := (monMaxDigit_d hm_bd).2 ⟨n, by omega⟩
    have h0 : monMaxDigit m₀ 31 = true := by
      rw [monMaxDigit_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨(Nat.mod_le m _).trans_lt (monMaxDigit_d hm_bd).1, fun k _ ↦ ?_⟩
      rw [decide_eq_true_eq, monDigit_mod_pow64]
      split_ifs <;> [exact (monMaxDigit_d hm_bd).2 k; exact Nat.zero_le _]
    obtain ⟨h1', he1, _⟩ :=
      mul_pow64_spec (monDigit m n) hd ⟨n / 3, by omega⟩ ⟨n % 3, by omega⟩
    rw [varMon_eq, show 3 * (n / 3) + n % 3 = n by omega] at h1' he1
    have h1 := monMaxDigit_mono hd h1'; have hs := eq_mod_add_digit_mul_pow64 hm_lt
    have ih := evalMon_eq_monomial_unpackMon_aux n m₀ (by omega) (Nat.mod_lt _ (by positivity)) h0
    (conv_lhs => rw [hs]); rw [evalMon_add h0 h1 (by omega), ih, he1,
      MvPolynomial.monomial_mul_monomial, mul_one, ← unpackMon_add h0 h1 (by omega), ← hs]
private theorem evalMon_eq_monomial_unpackMon {m : ℕ} (hm : monMaxDigit m 31 = true) :
    evalMon m = MvPolynomial.monomial (unpackMon m) 1 :=
  evalMon_eq_monomial_unpackMon_aux 9 m (le_refl 9) (monMaxDigit_d hm).1 hm

/-- Packed base-64 monomial $a_{0,1}^d a_{1,2}^d a_{2,0}^d$. -/
@[expose] def mPlus (d : ℕ) : ℕ := d * varMon 0 1 + d * varMon 1 2 + d * varMon 2 0
/-- Packed base-64 monomial $a_{0,2}^d a_{1,0}^d a_{2,1}^d$. -/
@[expose] def mMinus (d : ℕ) : ℕ := d * varMon 0 2 + d * varMon 1 0 + d * varMon 2 1
/-- Unpacked `Finsupp` exponent for $a_{0,1}^d a_{1,2}^d a_{2,0}^d$. -/
noncomputable def mPlusExp (d : ℕ) : (Fin 3 × Fin 3) →₀ ℕ :=
  Finsupp.single (0, 1) d + Finsupp.single (1, 2) d + Finsupp.single (2, 0) d
/-- Definitional characterization of `mPlusExp`. -/
theorem mPlusExp_def (d : ℕ) : mPlusExp d =
    Finsupp.single (0, 1) d + Finsupp.single (1, 2) d + Finsupp.single (2, 0) d := by rfl
/-- Unpacked `Finsupp` exponent for $a_{0,2}^d a_{1,0}^d a_{2,1}^d$. -/
noncomputable def mMinusExp (d : ℕ) : (Fin 3 × Fin 3) →₀ ℕ :=
  Finsupp.single (0, 2) d + Finsupp.single (1, 0) d + Finsupp.single (2, 1) d
/-- Definitional characterization of `mMinusExp`. -/
theorem mMinusExp_def (d : ℕ) : mMinusExp d =
    Finsupp.single (0, 2) d + Finsupp.single (1, 0) d + Finsupp.single (2, 1) d := by rfl
/-- Universal dual `ℚ`-linear functional subtracting `mMinusExp d` from `mPlusExp d`. -/
noncomputable def dualAnnihilator3 (d : ℕ) : ParamRing 3 →ₗ[ℚ] ℚ :=
  MvPolynomial.lcoeff ℚ (mPlusExp d) - MvPolynomial.lcoeff ℚ (mMinusExp d)
/-- Definitional characterization of `dualAnnihilator3`. -/
theorem dualAnnihilator3_def (d : ℕ) : dualAnnihilator3 d =
    MvPolynomial.lcoeff ℚ (mPlusExp d) - MvPolynomial.lcoeff ℚ (mMinusExp d) := by rfl
/-- Evaluation formula for `dualAnnihilator3`. -/
@[simp, grind =] theorem dualAnnihilator3_apply (d : ℕ) (p : ParamRing 3) :
    dualAnnihilator3 d p = p.coeff (mPlusExp d) - p.coeff (mMinusExp d) := by
  simp [dualAnnihilator3_def]
/-- Monomial multiplication shifts coefficients by subtraction on dominating exponents. -/
theorem coeff_monomial_mul_one (β γ : (Fin 3 × Fin 3) →₀ ℕ) (p : ParamRing 3) :
    (MvPolynomial.monomial β 1 * p).coeff γ = if β ≤ γ then p.coeff (γ - β) else 0 := by
  simpa using MvPolynomial.coeff_monomial_mul' γ β 1 p
/-- Computable divisibility check `m₁ ≤ m₂` in base-64 coordinates. -/
@[expose] def divides64 (m₁ m₂ : ℕ) : Bool :=
  (List.finRange 9).all fun k ↦ monDigit m₁ k.1 ≤ monDigit m₂ k.1
/-- Computable integer coefficient of packed monomial `m` in a `SparsePoly`. -/
@[expose] def coeffPoly (g : SparsePoly) (m : ℕ) : ℤ :=
  g.foldl (fun acc mc ↦ if mc.1 == m then acc + mc.2 else acc) 0
/-- Computable verifier ensuring `evalPoly g` and its multiples lie in
`ker (dualAnnihilator3 d)`. -/
@[expose] def checkDualGen (d : ℕ) (g : SparsePoly) : Bool :=
  (coeffPoly g (mPlus d) == coeffPoly g (mMinus d)) && g.all fun mc ↦
    (mc.1 == mPlus d) || (mc.1 == mMinus d) ||
      ((!divides64 mc.1 (mPlus d) && !divides64 mc.1 (mMinus d)) || (coeffPoly g mc.1 == 0))

private theorem coeffPoly_aux (g : SparsePoly) (m : ℕ) (acc : ℤ) :
    g.foldl (fun a mc ↦ if mc.1 == m then a + mc.2 else a) acc =
      acc + (g.map fun mc ↦ if mc.1 == m then mc.2 else 0).sum := by
  induction g generalizing acc with
  | nil => simp
  | cons mc t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; split_ifs <;> omega
private theorem coeff_evalPoly_eq_coeffPoly {g : SparsePoly} {m₀ : ℕ}
    (hg : polyMaxDigit 31 g = true) (hm₀ : monMaxDigit m₀ 31 = true) :
    (evalPoly g).coeff (unpackMon m₀) = (coeffPoly g m₀ : ℚ) := by
  rw [coeffPoly, coeffPoly_aux, zero_add]; induction g with
  | nil => simp
  | cons mc t ih =>
    rcases mc with ⟨m, c⟩; rw [polyMaxDigit_cons] at hg
    rw [evalPoly_cons, poly_coeff_add, ih hg.2, evalMon_eq_monomial_unpackMon hg.1,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, List.map_cons,
      List.sum_cons, Int.cast_add]; congr 1
    by_cases heq : m = m₀
    · subst heq; simp
    · have hne : unpackMon m ≠ unpackMon m₀ := fun hu ↦ heq ((unpackMon_eq_iff
        (monMaxDigit_mono (by omega) hg.1) (monMaxDigit_mono (by omega) hm₀)).mp hu)
      simp [heq, hne]
private theorem exists_mem_coeff_ne_zero : ∀ {g : SparsePoly} {α : (Fin 3 × Fin 3) →₀ ℕ},
    (evalPoly g).coeff α ≠ 0 → ∃ mc ∈ g, (MvPolynomial.C (mc.2 : ℚ) * evalMon mc.1).coeff α ≠ 0
  | [], _, h => by simp at h
  | mc :: _, α, h => by
    rw [evalPoly_cons, poly_coeff_add] at h
    by_cases h0 : (MvPolynomial.C (mc.2 : ℚ) * evalMon mc.1).coeff α = 0
    · obtain ⟨x, hx, he⟩ := exists_mem_coeff_ne_zero (by rwa [h0, zero_add] at h)
      exact ⟨x, by simp [hx], he⟩
    · exact ⟨mc, by simp, h0⟩
private theorem unpackMon_triple {d : ℕ} (hd : d ≤ 10) (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 3) :
    unpackMon (d * varMon a₁ b₁ + d * varMon a₂ b₂ + d * varMon a₃ b₃) =
      Finsupp.single (a₁, b₁) d + Finsupp.single (a₂, b₂) d + Finsupp.single (a₃, b₃) d ∧
    monMaxDigit (d * varMon a₁ b₁ + d * varMon a₂ b₂ + d * varMon a₃ b₃) 31 = true := by
  have h1 := mul_pow64_spec d (by omega) a₁ b₁; have h2 := mul_pow64_spec d (by omega) a₂ b₂
  have h3 := mul_pow64_spec d (by omega) a₃ b₃; have h12 := monMaxDigit_add h1.1 h2.1 (by omega)
  exact ⟨by rw [unpackMon_add h12 h3.1 (by omega), unpackMon_add h1.1 h2.1 (by omega),
    h1.2.2, h2.2.2, h3.2.2], monMaxDigit_mono (by omega) (monMaxDigit_add h12 h3.1 (by omega))⟩
private theorem unpackMon_mPlus {d : ℕ} (hd : d ≤ 10) :
    unpackMon (mPlus d) = mPlusExp d ∧ monMaxDigit (mPlus d) 31 = true := by
  simpa [mPlus, mPlusExp_def] using unpackMon_triple hd 0 1 1 2 2 0
private theorem unpackMon_mMinus {d : ℕ} (hd : d ≤ 10) :
    unpackMon (mMinus d) = mMinusExp d ∧ monMaxDigit (mMinus d) 31 = true := by
  simpa [mMinus, mMinusExp_def] using unpackMon_triple hd 0 2 1 0 2 1
private theorem divides64_of_le {m₁ m₂ : ℕ} (hle : unpackMon m₁ ≤ unpackMon m₂) :
    divides64 m₁ m₂ = true := by
  rw [divides64, List.all_eq_true]; intro k _; rw [decide_eq_true_eq]
  simpa [unpackMon_apply, show 3 * (k.1 / 3) + k.1 % 3 = k.1 by omega] using
    hle (⟨k.1 / 3, Nat.div_lt_of_lt_mul k.2⟩, ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩)
private theorem dualAnnihilator3_mul_eq_zero_of_checkDualGen {d : ℕ} (hd1 : 1 ≤ d)
    (hd10 : d ≤ 10) {g : SparsePoly} (hg_bd : polyMaxDigit 31 g = true)
    (hchk : checkDualGen d g = true) (p : ParamRing 3) :
    dualAnnihilator3 d (p * evalPoly g) = 0 := by
  obtain ⟨hp_un, hp_bd⟩ := unpackMon_mPlus hd10; obtain ⟨hm_un, hm_bd⟩ := unpackMon_mMinus hd10
  rw [checkDualGen, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  have hmon (β : (Fin 3 × Fin 3) →₀ ℕ) :
      dualAnnihilator3 d (MvPolynomial.monomial β 1 * evalPoly g) = 0 := by
    rw [dualAnnihilator3_apply, coeff_monomial_mul_one, coeff_monomial_mul_one]
    by_cases hβ : β = 0
    · subst hβ; simp [← hp_un, ← hm_un, coeff_evalPoly_eq_coeffPoly hg_bd hp_bd,
        coeff_evalPoly_eq_coeffPoly hg_bd hm_bd, hchk.1]
    · have hprop : ∀ α, (α ≤ mPlusExp d ∨ α ≤ mMinusExp d) → α ≠ mPlusExp d →
          α ≠ mMinusExp d → (evalPoly g).coeff α = 0 := fun α hα hnp hnm ↦ by_contra fun hnz ↦ by
        obtain ⟨⟨m, c⟩, hm, hmnz⟩ := exists_mem_coeff_ne_zero hnz
        have hmb := List.all_eq_true.mp hg_bd (m, c) hm
        rw [evalMon_eq_monomial_unpackMon hmb, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial] at hmnz
        have hma : unpackMon m = α :=
          of_not_not fun h ↦ hmnz (ite_eq_right_iff.mpr fun e ↦ absurd e h)
        have hf := hchk.2 (m, c) hm
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hf
        rcases hf with ((rfl | rfl) | (⟨h1, h2⟩ | h0))
        · exact hnp (hma ▸ hp_un)
        · exact hnm (hma ▸ hm_un)
        · exact Bool.false_ne_true (hα.elim
            (fun h ↦ h1.symm.trans (divides64_of_le (hma.symm ▸ hp_un.symm ▸ h)))
            (fun h ↦ h2.symm.trans (divides64_of_le (hma.symm ▸ hm_un.symm ▸ h))))
        · exact hnz (by rw [← hma, coeff_evalPoly_eq_coeffPoly hg_bd hmb, h0, Int.cast_zero])
      have hself e (hl : β ≤ e) (he : e - β = e) : False := hβ (add_left_cancel
        ((he ▸ tsub_add_cancel_of_le hl).trans (add_zero _).symm))
      have hcross (e₀ e₁ : (Fin 3 × Fin 3) →₀ ℕ) ij (hz : e₀ ij = 0) (hd' : e₁ ij = d)
          (he : e₀ - β = e₁) : False := by
        have := tsub_le_self (a := e₀) (b := β) ij; rw [he, hd', hz] at this; omega
      rw [ite_eq_right_iff.mpr fun hl ↦ hprop _ (Or.inl tsub_le_self) (hself _ hl)
          (hcross _ _ (0, 2) (by simp [mPlusExp_def]) (by simp [mMinusExp_def])),
        ite_eq_right_iff.mpr fun hl ↦ hprop _ (Or.inr tsub_le_self)
          (hcross _ _ (0, 1) (by simp [mMinusExp_def]) (by simp [mPlusExp_def])) (hself _ hl),
        sub_zero]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
  | monomial β c =>
    rw [show MvPolynomial.monomial β c = MvPolynomial.C c * MvPolynomial.monomial β 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one], mul_assoc, ← MvPolynomial.smul_eq_C_mul,
      map_smul, hmon β, smul_zero]

/-- For `d ∈ {2, 3, 4}`, `dualAnnihilator3 d` vanishes identically on `jacobianIdeal d 3`. -/
theorem dualAnnihilator3_mem_jacobianIdeal_eq_zero {d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 4)
    {p : ParamRing 3} (hp : p ∈ jacobianIdeal d 3) : dualAnnihilator3 d p = 0 := by
  have go d (hd2 : 2 ≤ d) (hd10 : d ≤ 10) (hs : isStrictlySorted3 (degLinearJacPoly3 d) = true)
      (hdual : (jacGenList d).all (fun ap ↦ checkDualGen d ap.2) = true)
      (hp : p ∈ jacobianIdeal d 3) : dualAnnihilator3 d p = 0 := by
    let K : Ideal (ParamRing 3) :=
      { carrier := { x | ∀ r : ParamRing 3, dualAnnihilator3 d (r * x) = 0 }
        zero_mem' := fun _ ↦ by simp
        add_mem' := fun ha hb r ↦ by rw [mul_add, map_add, ha r, hb r, add_zero]
        smul_mem' := fun c x hx r ↦ by rw [smul_eq_mul, ← mul_assoc, hx (r * c)] }
    simpa using (show jacobianIdeal d 3 ≤ K by
      rw [jacobianIdeal_three_eq_span_jacGenList hd2 hd10 hs, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩; rcases List.mem_map.mp hg with ⟨⟨a, q⟩, hap, rfl⟩
      exact fun r ↦ dualAnnihilator3_mul_eq_zero_of_checkDualGen (by omega) hd10
        ((jacGenList_spec hd2 hd10 hs).2 q (List.mem_map.mpr ⟨(a, q), hap, rfl⟩))
        (List.all_eq_true.mp hdual (a, q) hap) r) hp 1
  rcases hd with rfl | rfl | rfl <;> exact go _ (by omega) (by omega) rfl (by decide +kernel) hp

/-- Constant `(d - 1)`-tuple `(a, b, c)` on the three leftmost vertices of `fernTree d 3`. -/
@[expose] def tripleT (a b c : Fin 3) (d : ℕ) : Fin 3 → Fin (d - 1) → Fin 3
  | 0, _ => a | 1, _ => b | 2, _ => c
/-- Exceptional `(d - 1)`-tuple triple `(1, 2, 0)` on `fernTree d 3`. -/
@[expose] def exceptionalT (d : ℕ) : Fin 3 → Fin (d - 1) → Fin 3 := tripleT 1 2 0 d
/-- Canonical exceptional labeling `(0, [1]^*, [2]^*, (0, [0]^*))` of `fernTree d 3`. -/
def exceptionalTuple (d : ℕ) : RootLeafLabeledTree (fernTree d 3) 3 :=
  fernTupleRootLeaf d 3 0 (exceptionalT d) 0
/-- Definitional characterization of `exceptionalTuple`. -/
theorem exceptionalTuple_def (d : ℕ) :
    exceptionalTuple d = fernTupleRootLeaf d 3 0 (exceptionalT d) 0 := by rfl
/-- Conjugated exceptional `(d - 1)`-tuple triple `(2, 1, 0)` under `Equiv.swap 1 2`. -/
@[expose] def exceptionalSwapT (d : ℕ) : Fin 3 → Fin (d - 1) → Fin 3 := tripleT 2 1 0 d
/-- Conjugated exceptional labeling `(0, [2]^*, [1]^*, (0, [0]^*))` of `fernTree d 3`. -/
def exceptionalConj (d : ℕ) : RootLeafLabeledTree (fernTree d 3) 3 :=
  fernTupleRootLeaf d 3 0 (exceptionalSwapT d) 0
/-- Definitional characterization of `exceptionalConj`. -/
theorem exceptionalConj_def (d : ℕ) :
    exceptionalConj d = fernTupleRootLeaf d 3 0 (exceptionalSwapT d) 0 := by rfl

/-- For `d ∈ {2, 3, 4}`, `dualAnnihilator3 d` evaluates to `1` on `exceptionalTuple d`. -/
theorem dualAnnihilator3_exceptional {d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 4) :
    dualAnnihilator3 d
      (rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalTuple d)) = 1 := by
  have hev := evalPoly_fernTripleProdSparse (d := d) (by omega) (by omega) 0 0 (exceptionalT d)
  obtain ⟨hp_un, hp_bd⟩ := unpackMon_mPlus (d := d) (by omega)
  obtain ⟨hm_un, hm_bd⟩ := unpackMon_mMinus (d := d) (by omega)
  rw [exceptionalTuple_def, ← hev.1, dualAnnihilator3_apply, ← hp_un, ← hm_un,
    coeff_evalPoly_eq_coeffPoly (polyMaxDigit_mono (by omega : 3 * d ≤ 31) hev.2) hp_bd,
    coeff_evalPoly_eq_coeffPoly (polyMaxDigit_mono (by omega : 3 * d ≤ 31) hev.2) hm_bd]
  have hval : coeffPoly (fernTripleProdSparse 0 0 (List.ofFn (exceptionalT d 0))
      (List.ofFn (exceptionalT d 1)) (List.ofFn (exceptionalT d 2))) (mPlus d) = 1 ∧
    coeffPoly (fernTripleProdSparse 0 0 (List.ofFn (exceptionalT d 0))
      (List.ofFn (exceptionalT d 1)) (List.ofFn (exceptionalT d 2))) (mMinus d) = 0 := by
    rcases hd with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  rw [hval.1, hval.2]; norm_num

/-- For `d ∈ {2, 3, 4}` and every `σ : Equiv.Perm (Fin 3)`, the `σ`-conjugate of the exceptional
fern element lies outside `jacobianIdeal d 3`. -/
theorem permParamRing_exceptional_not_mem_jacobianIdeal {d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 4)
    (σ : Equiv.Perm (Fin 3)) :
    permParamRing σ (rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalTuple d)) ∉
      jacobianIdeal d 3 := by
  rw [permParamRing_mem_jacobianIdeal_iff (by omega : 1 ≤ d)]; intro hmem
  have hz := dualAnnihilator3_mem_jacobianIdeal_eq_zero hd hmem
  rw [dualAnnihilator3_exceptional hd] at hz; exact one_ne_zero hz

/-- All 6 elements of the `S_3`-orbit of `exceptionalTuple d` (the 2 listed `r = 0` tuples and
the 4 omitted `r ∈ {1, 2}` conjugates) lie outside `jacobianIdeal d 3` for `d = 2, 3, 4`. -/
theorem exceptional_orbit_not_mem_jacobianIdeal {d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 4) :
    rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalTuple d) ∉ jacobianIdeal d 3 ∧
    rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalConj d) ∉ jacobianIdeal d 3 ∧
    rootLeafSum (genericMatrix 3) (fernTree d 3)
      (fernTupleRootLeaf d 3 1 (tripleT 0 2 1 d) 1) ∉ jacobianIdeal d 3 ∧
    rootLeafSum (genericMatrix 3) (fernTree d 3)
      (fernTupleRootLeaf d 3 1 (tripleT 2 0 1 d) 1) ∉ jacobianIdeal d 3 ∧
    rootLeafSum (genericMatrix 3) (fernTree d 3)
      (fernTupleRootLeaf d 3 2 (tripleT 0 1 2 d) 2) ∉ jacobianIdeal d 3 ∧
    rootLeafSum (genericMatrix 3) (fernTree d 3)
      (fernTupleRootLeaf d 3 2 (tripleT 1 0 2 d) 2) ∉ jacobianIdeal d 3 := by
  have hp (σ : Equiv.Perm (Fin 3)) r a b (h012 : σ 0 = r ∧ σ 1 = a ∧ σ 2 = b) :
      rootLeafSum (genericMatrix 3) (fernTree d 3)
        (fernTupleRootLeaf d 3 r (tripleT a b r d) r) ∉ jacobianIdeal d 3 := by
    have h := permParamRing_exceptional_not_mem_jacobianIdeal hd σ
    rwa [exceptionalTuple_def, permParamRing_fernTupleRootLeaf, h012.1, show (fun k q ↦
      σ (exceptionalT d k q)) = tripleT a b r d from funext fun k ↦ funext fun _ ↦ by
      fin_cases k <;> simp [exceptionalT, tripleT, h012.1, h012.2.1, h012.2.2]] at h
  refine ⟨by simpa [permParamRing_def] using permParamRing_exceptional_not_mem_jacobianIdeal hd 1,
    ?_, hp (Equiv.swap 0 1) _ _ _ (by decide),
    hp (Equiv.swap 0 1 * Equiv.swap 1 2) _ _ _ (by decide),
    hp (Equiv.swap 0 2 * Equiv.swap 1 2) _ _ _ (by decide),
    hp (Equiv.swap 0 2) _ _ _ (by decide)⟩
  rw [exceptionalConj_def]; exact hp (Equiv.swap 1 2) _ _ _ (by decide)

end DualAnnihilator

/-! ### 3. `I_{nil-2}`, `I_{char}`, and `d = 2, 3` Ideal-Sum Certificates -/
section NilAndCharIdeals

/-- Ideal $I_{\mathrm{nil-2}} \subseteq \mathrm{ParamRing}\,n$ generated by `((A ^ 2) i j)`. -/
noncomputable def nil2Ideal (n : ℕ) : Ideal (ParamRing n) :=
  Ideal.span { p : ParamRing n | ∃ i j : Fin n, p = ((genericMatrix n) ^ 2) i j }
/-- Definitional characterization of `nil2Ideal`. -/
theorem nil2Ideal_def (n : ℕ) : nil2Ideal n =
    Ideal.span { p : ParamRing n | ∃ i j : Fin n, p = ((genericMatrix n) ^ 2) i j } := by rfl
/-- Ideal $I_{\mathrm{char}} \subseteq \mathrm{ParamRing}\,n$ generated by positive-order
reversed characteristic coefficients `charpolyRevCoeff (genericMatrix n) m` (`1 ≤ m ≤ n`). -/
noncomputable def charPolyIdeal (n : ℕ) : Ideal (ParamRing n) := Ideal.span
  { p : ParamRing n | ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ p = charpolyRevCoeff (genericMatrix n) m }
/-- Definitional characterization of `charPolyIdeal`. -/
theorem charPolyIdeal_def (n : ℕ) : charPolyIdeal n = Ideal.span { p : ParamRing n |
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ p = charpolyRevCoeff (genericMatrix n) m } := by rfl
/-- `charPolyIdeal n` equals the span of non-leading coefficients
`(genericMatrix n).charpoly.coeff m` (`m < n`). -/
theorem charPolyIdeal_eq_span_charpoly_coeff (n : ℕ) : charPolyIdeal n = Ideal.span
    { p : ParamRing n | ∃ m : ℕ, m < n ∧ p = (genericMatrix n).charpoly.coeff m } := by
  have hc k (hk : k ≤ n) :
      (genericMatrix n).charpoly.coeff (n - k) = charpolyRevCoeff (genericMatrix n) k := by
    simpa [charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum] using
      Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (genericMatrix n)
        (k := k) (by simp; omega)
  rw [charPolyIdeal_def]; congr 1; ext p
  exact ⟨fun ⟨m, _, h, e⟩ ↦ ⟨n - m, by omega, e ▸ (hc m h).symm⟩, fun ⟨m, h, e⟩ ↦ ⟨n - m,
    by omega, by omega, e ▸ (hc (n - m) (by omega)).symm ▸ by simp [Nat.sub_sub_self h.le]⟩⟩
/-- `charPolyIdeal n` equals `jacobianIdeal 1 n`. -/
theorem charPolyIdeal_eq_jacobianIdeal_one (n : ℕ) : charPolyIdeal n = jacobianIdeal 1 n := by
  refine le_antisymm (by rw [charPolyIdeal_def, Ideal.span_le]; exact fun _ ⟨m, hm1, _, h⟩ ↦
    h ▸ charpolyRevCoeff_genericMatrix_mem_jacobianIdeal_one hm1) ?_
  rw [jacobianIdeal_one, Ideal.span_le]; rintro _ ⟨m, hm0, rfl⟩
  rw [SetLike.mem_coe, homogeneousComponent_det_one_sub_genericMatrix]
  by_cases hmn : m ≤ n
  · exact Ideal.subset_span ⟨m, Nat.pos_of_ne_zero hm0, hmn, rfl⟩
  · rw [charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum,
      Matrix.principalMinorSum_eq_zero_of_card_lt (genericMatrix n) (by simp; omega), mul_zero]
    exact (charPolyIdeal n).zero_mem
private theorem permParamRing_mem_nil2Ideal_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : ParamRing n) : permParamRing σ p ∈ nil2Ideal n ↔ p ∈ nil2Ideal n := by
  have hp (τ : Equiv.Perm (Fin n)) {q} (hq : q ∈ nil2Ideal n) : permParamRing τ q ∈ nil2Ideal n :=
    (show nil2Ideal n ≤ Ideal.comap (permParamRing τ).toRingHom (nil2Ideal n) by
      rw [nil2Ideal_def, Ideal.span_le]; rintro _ ⟨i, j, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      refine Ideal.subset_span ⟨τ i, τ j, ?_⟩
      simp only [sq, Matrix.mul_apply, map_sum, map_mul, genericMatrix_apply,
        permParamRing_apply_paramVar]
      exact Equiv.sum_comp τ (fun x ↦ paramVar (τ i) x * paramVar x (τ j))) hq
  exact ⟨fun h ↦ by simpa using hp σ⁻¹ h, hp σ⟩
private theorem permParamRing_mem_charPolyIdeal_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : ParamRing n) : permParamRing σ p ∈ charPolyIdeal n ↔ p ∈ charPolyIdeal n := by
  rw [charPolyIdeal_eq_jacobianIdeal_one]; exact permParamRing_mem_jacobianIdeal_iff le_rfl σ p
/-- Computable `(i, j)` entry of `(genericMatrix 3) ^ 2` as a `SparsePoly`. -/
@[expose] def nil2EntrySparse (i j : Fin 3) : SparsePoly :=
  sumPolys ((List.finRange 3).map fun k ↦ [(varMon i k + varMon k j, 1)])
/-- Computable list of the 9 entries generating `nil2Ideal 3`. -/
@[expose] def nil2GenList : List SparsePoly :=
  (List.finRange 3).flatMap fun i ↦ (List.finRange 3).map fun j ↦ nil2EntrySparse i j
/-- Computable `SparsePoly` representing `-trace (genericMatrix 3)`. -/
@[expose] def char1Sparse : SparsePoly :=
  sumPolys ((List.finRange 3).map fun i ↦ [(varMon i i, -1)])
/-- Computable `SparsePoly` for the degree-2 reversed characteristic coefficient. -/
@[expose] def char2Sparse : SparsePoly := sumPolys [
  subPoly [(varMon 0 0 + varMon 1 1, 1)] [(varMon 0 1 + varMon 1 0, 1)],
  subPoly [(varMon 0 0 + varMon 2 2, 1)] [(varMon 0 2 + varMon 2 0, 1)],
  subPoly [(varMon 1 1 + varMon 2 2, 1)] [(varMon 1 2 + varMon 2 1, 1)]]
/-- Computable `SparsePoly` representing `-(genericMatrix 3).det`. -/
@[expose] def char3Sparse : SparsePoly := sumPolys [
  [(varMon 0 0 + varMon 1 1 + varMon 2 2, -1)], [(varMon 0 0 + varMon 1 2 + varMon 2 1, 1)],
  [(varMon 0 1 + varMon 1 0 + varMon 2 2, 1)], [(varMon 0 1 + varMon 1 2 + varMon 2 0, -1)],
  [(varMon 0 2 + varMon 1 0 + varMon 2 1, -1)], [(varMon 0 2 + varMon 1 1 + varMon 2 0, 1)]]
/-- Computable list of the 3 positive-order reversed characteristic coefficients. -/
@[expose] def charGenList : List SparsePoly := [char1Sparse, char2Sparse, char3Sparse]
/-- Every entry of `nil2GenList` evaluates into `nil2Ideal 3` and has digit bound at most `31`. -/
theorem nil2GenList_spec :
    (∀ g ∈ nil2GenList, evalPoly g ∈ nil2Ideal 3) ∧
      (∀ g ∈ nil2GenList, polyMaxDigit 31 g = true) := by
  refine ⟨fun g hg ↦ ?_,
    fun g hg ↦ List.all_eq_true.mp (by decide : nil2GenList.all (polyMaxDigit 31) = true) g hg⟩
  simp only [nil2GenList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, j, rfl⟩; rw [nil2Ideal_def]
  exact Ideal.subset_span ⟨i, j, by
    rw [nil2EntrySparse, evalPoly_sumPolys, List.map_map, List.finRange_succ, List.finRange_succ,
      List.finRange_succ, List.finRange_zero, sq, Matrix.mul_apply, Fin.sum_univ_three]
    simp [evalMon_add (monMaxDigit_varMon _ _) (monMaxDigit_varMon _ _) (by omega),
      evalMon_varMon, genericMatrix_apply, add_assoc]⟩
private theorem charpolyRevCoeff_three_eq {K : Type*} [CommRing K]
    (A : Matrix (Fin 3) (Fin 3) K) :
    charpolyRevCoeff A 1 = -(A 0 0 + A 1 1 + A 2 2) ∧
    charpolyRevCoeff A 2 = (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
      (A 0 0 * A 2 2 - A 0 2 * A 2 0) + (A 1 1 * A 2 2 - A 1 2 * A 2 1) ∧
    charpolyRevCoeff A 3 = -A.det := by
  have hp (a b : Fin 3) (h : a ≠ b) :
      A.principalMinor {a, b} = A a a * A b b - A a b * A b a := by
    let e : Fin 2 ≃ ({a, b} : Finset (Fin 3)) := ⟨fun i ↦ ⟨if i = 0 then a else b, by
        fin_cases i <;> simp⟩, fun x ↦ if x.1 = a then 0 else 1,
      fun i ↦ by fin_cases i <;> simp [h.symm], fun ⟨_, x⟩ ↦ by rcases by simpa using x with
        rfl | rfl <;> simp [h.symm]⟩
    rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e,
      Matrix.submatrix_submatrix, Matrix.det_fin_two]; simp [e]
  have hpc := Matrix.principalMinorSum_card A; simp only [Fintype.card_fin] at hpc
  refine ⟨?_, ?_, ?_⟩
  · rw [charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum, pow_one,
      Matrix.principalMinorSum_one, Matrix.trace, Fin.sum_univ_three]; simp [Matrix.diag]
  · rw [charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum, neg_one_sq, one_mul,
      Matrix.principalMinorSum_def, show (Finset.univ : Finset (Fin 3)).powersetCard 2 =
        {{0, 1}, {0, 2}, {1, 2}} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hp 0 1 (by decide),
      hp 0 2 (by decide), hp 1 2 (by decide)]; ring
  · rw [charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum, hpc]; ring
/-- Every entry of `charGenList` evaluates in `charPolyIdeal 3` with digit bound at most `31`. -/
theorem charGenList_spec :
    (∀ g ∈ charGenList, evalPoly g ∈ charPolyIdeal 3) ∧
      (∀ g ∈ charGenList, polyMaxDigit 31 g = true) := by
  refine ⟨fun g hg ↦ ?_,
    fun g hg ↦ List.all_eq_true.mp (by decide : charGenList.all (polyMaxDigit 31) = true) g hg⟩
  obtain ⟨hc1, hc2, hc3⟩ := charpolyRevCoeff_three_eq (genericMatrix 3)
  simp only [charGenList, List.mem_cons, List.not_mem_nil, or_false] at hg
  rw [charPolyIdeal_def]; rcases hg with rfl | rfl | rfl
  · refine Ideal.subset_span ⟨1, by omega, by omega, ?_⟩
    rw [char1Sparse, evalPoly_sumPolys, List.map_map, List.finRange_succ, List.finRange_succ,
      List.finRange_succ, List.finRange_zero, hc1]
    simp [evalMon_varMon, genericMatrix_apply]; ring
  · refine Ideal.subset_span ⟨2, by omega, by omega, ?_⟩
    rw [char2Sparse, evalPoly_sumPolys, hc2]; simp [evalPoly_subPoly, evalMon_add
      (monMaxDigit_varMon _ _) (monMaxDigit_varMon _ _) (by omega), evalMon_varMon,
      genericMatrix_apply]; ring
  · refine Ideal.subset_span ⟨3, by omega, by omega, ?_⟩
    have hb (i j k l : Fin 3) : monMaxDigit (varMon i j + varMon k l) 2 = true :=
      monMaxDigit_add (monMaxDigit_varMon i j) (monMaxDigit_varMon k l) (by omega)
    rw [char3Sparse, evalPoly_sumPolys, hc3, Matrix.det_fin_three]; simp [evalMon_add (hb _ _ _ _)
      (monMaxDigit_varMon _ _) (by omega), evalMon_add (monMaxDigit_varMon _ _)
      (monMaxDigit_varMon _ _) (by omega), evalMon_varMon, genericMatrix_apply]; ring
private theorem exceptionalTuple_mem_sup {d : ℕ} (hd : d = 2 ∨ d = 3) (J : Ideal (ParamRing 3))
    (aux : List SparsePoly) (haux_m : ∀ g ∈ aux, evalPoly g ∈ J)
    (haux_b : ∀ g ∈ aux, polyMaxDigit 31 g = true)
    (hperm : ∀ (σ : Equiv.Perm (Fin 3)) (p : ParamRing 3), p ∈ J → permParamRing σ p ∈ J)
    (t0 t1 t2 : List (Fin 3)) (ht0 : t0 = List.ofFn (exceptionalT d 0))
    (ht1 : t1 = List.ofFn (exceptionalT d 1)) (ht2 : t2 = List.ofFn (exceptionalT d 2))
    (sc : ℤ) (terms : List (ℤ × ℕ × ℕ))
    (hb : checkIdealBatch ((jacGenList d).map Prod.snd ++ aux).toArray
      [(fernTripleProdSparse 0 0 t0 t1 t2, sc, terms)] = true) :
    rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalTuple d) ∈ jacobianIdeal d 3 ⊔ J ∧
    rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalConj d) ∈ jacobianIdeal d 3 ⊔ J := by
  have hs : isStrictlySorted3 (degLinearJacPoly3 d) = true := by rcases hd with rfl | rfl <;> rfl
  have hJ := jacGenList_spec (by omega) (by omega) hs
  have hz1 : rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalTuple d) ∈
      jacobianIdeal d 3 ⊔ J := by
    rw [exceptionalTuple_def, ← (evalPoly_fernTripleProdSparse (by omega) (by omega) 0 0
      (exceptionalT d)).1, ← ht0, ← ht1, ← ht2]
    exact evalPoly_mem_of_checkIdealBatch (I := jacobianIdeal d 3 ⊔ J)
      ((jacGenList d).map Prod.snd ++ aux).toArray
      (fun g hg ↦ (List.mem_append.mp (by simpa using hg)).elim
        (fun h ↦ Ideal.mem_sup_left (hJ.1 g h)) (fun h ↦ Ideal.mem_sup_right (haux_m g h)))
      (fun g hg ↦ (List.mem_append.mp (by simpa using hg)).elim (hJ.2 g) (haux_b g))
      [(fernTripleProdSparse 0 0 t0 t1 t2, sc, terms)] hb
      (fernTripleProdSparse 0 0 t0 t1 t2, sc, terms) (by simp)
  refine ⟨hz1, ?_⟩; rcases Submodule.mem_sup.mp hz1 with ⟨x, hx, y, hy, hxy⟩
  rw [← show permParamRing (Equiv.swap 1 2) (rootLeafSum (genericMatrix 3) (fernTree d 3)
      (exceptionalTuple d)) = rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalConj d) by
    rw [exceptionalTuple_def, exceptionalConj_def, permParamRing_fernTupleRootLeaf,
      show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide, show (fun k q ↦ Equiv.swap (1 : Fin 3) 2
        (exceptionalT d k q)) = exceptionalSwapT d from funext fun k ↦ funext fun _ ↦ by
          fin_cases k <;> rfl], ← hxy, map_add]
  exact Submodule.add_mem _ (Ideal.mem_sup_left ((permParamRing_mem_jacobianIdeal_iff
    (by omega) _ x).mpr hx)) (Ideal.mem_sup_right (hperm _ y hy))

/-- At `d = 2`, both `z₁` and `z₂` lie in `jacobianIdeal 2 3 ⊔ nil2Ideal 3`. -/
theorem exceptional_mem_jacobianIdeal_sup_nil2Ideal_deg2 :
    rootLeafSum (genericMatrix 3) (fernTree 2 3) (exceptionalTuple 2) ∈
      jacobianIdeal 2 3 ⊔ nil2Ideal 3 ∧
    rootLeafSum (genericMatrix 3) (fernTree 2 3) (exceptionalConj 2) ∈
      jacobianIdeal 2 3 ⊔ nil2Ideal 3 :=
  exceptionalTuple_mem_sup (Or.inl rfl) (nil2Ideal 3) nil2GenList nil2GenList_spec.1
    nil2GenList_spec.2 (fun σ p h ↦ (permParamRing_mem_nil2Ideal_iff σ p).mpr h)
    [1] [2] [0] rfl rfl rfl 4 [(-2, 4162, 0), (-2, 1074004096, 0), (-2, 281543696191552, 0),
    (-1, 4160, 1), (-4, 69793480768, 20), (4, 69793218688, 22), (4, 285873023483968, 24),
    (-4, 281476050714688, 26)] (by decide +kernel)

/-- At `d = 2`, both `z₁` and `z₂` lie in `jacobianIdeal 2 3 ⊔ charPolyIdeal 3`. -/
theorem exceptional_mem_jacobianIdeal_sup_charPolyIdeal_deg2 :
    rootLeafSum (genericMatrix 3) (fernTree 2 3) (exceptionalTuple 2) ∈
      jacobianIdeal 2 3 ⊔ charPolyIdeal 3 ∧
    rootLeafSum (genericMatrix 3) (fernTree 2 3) (exceptionalConj 2) ∈
      jacobianIdeal 2 3 ⊔ charPolyIdeal 3 :=
  exceptionalTuple_mem_sup (Or.inl rfl) (charPolyIdeal 3) charGenList charGenList_spec.1
    charGenList_spec.2 (fun σ p h ↦ (permParamRing_mem_charPolyIdeal_iff σ p).mpr h)
    [1] [2] [0] rfl rfl rfl 4 [(1, 4160, 1), (-2, 67, 9), (-2, 524416, 9),
    (-2, 137438957632, 9), (-1, 65, 10), (-4, 69793218624, 21), (-4, 281474976972864, 21)]
    (by decide +kernel)

/-- At `d = 3`, both `z₁` and `z₂` lie in `jacobianIdeal 3 3 ⊔ nil2Ideal 3`. -/
theorem exceptional_mem_jacobianIdeal_sup_nil2Ideal_deg3 :
    rootLeafSum (genericMatrix 3) (fernTree 3 3) (exceptionalTuple 3) ∈
      jacobianIdeal 3 3 ⊔ nil2Ideal 3 ∧
    rootLeafSum (genericMatrix 3) (fernTree 3 3) (exceptionalConj 3) ∈
      jacobianIdeal 3 3 ⊔ nil2Ideal 3 :=
  exceptionalTuple_mem_sup (Or.inr rfl) (nil2Ideal 3) nil2GenList nil2GenList_spec.1
    nil2GenList_spec.2 (fun σ p h ↦ (permParamRing_mem_nil2Ideal_iff σ p).mpr h)
    [1, 1] [2, 2] [0, 0] rfl rfl rfl 54
  [(-9,2147745984,0),(-9,563018672902272,0),(-9,4227,15),(-9,786624,27),(-9,206158434432,27),
   (-1,129,28),(-36,1074008194,49),(18,1090785409,49),(-9,2147745985,49),(9,2164260994,49),
   (9,70866964609,49),(-18,137438961793,49),(-18,4399120523329,49),(-18,4466766258304,49),
   (-18,4467839733889,49),(27,4537632952384,49),(-18,8796110331904,49),(-9,281543712968833,49),
   (36,281544786968704,49),(-18,281612415672448,49),(-27,281614563147904,49),
   (9,285873023225923,49),(-18,285873040527424,49),(-9,285874096963714,49),
   (-9,285941742706753,49),(-36,285943890182209,49),(9,290271069741058,49),
   (-9,562949970722944,49),(-9,567347999936578,49),(-27,844424930656384,49),(-9,1074270337,50),
   (-9,1090785346,50),(-9,2147745922,50),(18,69793488961,50),(-9,70866964546,50),
   (-27,208305918016,50),(-36,4467840258112,50),(54,4468913733697,50),(18,4538706690112,50),
   (72,8797167292417,50),(18,8866960248832,50),(-9,281476050718786,50),(-9,281543696453761,50),
   (9,281543712968770,50),(36,281543713493056,50),(-18,281544786968641,50),
   (9,281612415672385,50),(27,281614563147841,50),(-9,285873023225860,50),
   (-9,285873023488066,50),(-9,285941742706690,50),(36,285943890182146,50),
   (-9,562949954207872,50),(9,562949970722881,50),(-18,567348017238016,50),
   (27,844424930656321,50),(36,1074004099,51),(9,1074266305,51),(54,208305913984,51),
   (9,4399120519234,51),(18,4466766254209,51),(18,4466783293504,51),(9,4537632948289,51),
   (-18,8796110327809,51),(-18,8866960244800,51),(-18,281543713489024,51),
   (-18,281612415668353,51),(9,285873023484034,51),(18,285873040523329,51),
   (9,285941742702658,51),(-36,285942833217538,51),(27,270466,52),(-27,17047681,52),
   (-9,69793226881,52),(9,4399120261186,52),(18,4467839996032,52),(-54,4468913471617,52),
   (54,8796093554752,52),(36,8796110069761,52),(-72,8797167030337,52),(-18,8866959986752,52),
   (-18,13195213545472,52),(18,281543696191681,52),(-36,281543713230976,52),
   (-18,281544786706561,52),(9,285873023225986,52),(-36,290272160256001,52),
   (18,562949953945792,52),(27,532609,53),(18,4467839995969,53),(-54,8796093554689,53),
   (-9,281543696191618,53),(-9,562949953945729,53),(18,567348000460864,53),(-27,266371,54),
   (-9,528577,54),(9,17043586,54),(-18,4466783031361,54),(-18,4537632948352,54),
   (-18,281543696711872,54),(36,281543713226881,54),(18,68719747264,55),(18,137438965888,55),
   (-27,139586441344,55),(-36,4398063820864,55),(18,4469987213440,55),(18,8798240772160,55),
   (36,8798257287169,55),(-18,281474976714883,55),(36,285874113744898,55),(27,562949953949824,55),
   (18,4398063820801,56),(-36,4468913475586,56),(9,281474976714820,56),(18,281474977501312,56),
   (36,285874114007041,56),(-27,562949953949761,56),(18,68719480963,57),(18,137438961793,57),
   (18,4398063816769,57),(18,8796110331904,57),(-18,8797167292480,57),(-36,8797183807489,57),
   (9,281474976710788,57),(-18,281474994012289,57)] (by decide +kernel)

/-- At `d = 3`, both `z₁` and `z₂` lie in `jacobianIdeal 3 3 ⊔ charPolyIdeal 3`. -/
theorem exceptional_mem_jacobianIdeal_sup_charPolyIdeal_deg3 :
    rootLeafSum (genericMatrix 3) (fernTree 3 3) (exceptionalTuple 3) ∈
      jacobianIdeal 3 3 ⊔ charPolyIdeal 3 ∧
    rootLeafSum (genericMatrix 3) (fernTree 3 3) (exceptionalConj 3) ∈
      jacobianIdeal 3 3 ⊔ charPolyIdeal 3 :=
  exceptionalTuple_mem_sup (Or.inr rfl) (charPolyIdeal 3) charGenList charGenList_spec.1
    charGenList_spec.2 (fun σ p h ↦ (permParamRing_mem_charPolyIdeal_iff σ p).mpr h)
    [1, 1] [2, 2] [0, 0] rfl rfl rfl 18
  [(84,33824832,0),(-54,50339841,0),(168,1090785408,0),(-270,1107300417,0),(72,2147745984,0),
   (54,8864812511232,0),(54,13197360758784,0),(252,285941742706752,0),(-54,290271069741057,0),
   (162,290273233993728,0),(18,563018672902272,0),(-270,567347999936577,0),
   (-162,567349107228672,0),(-54,844424980463616,0),(-15,8259,3),(27,1090785345,3),
   (-27,2147745921,3),(-18,2164260930,3),(-24,281612415672384,3),(27,563018672902209,3),
   (-18,844424930132034,3),(-1,8256,4),(-30,794688,6),(36,2147745858,6),(24,281612415668352,15),
   (-27,563018672898177,15),(24,4164,18),(24,790656,18),(6,206158438464,18),
   (18,563018672898114,18),(1,4161,19),(-24,132,27),(-24,786624,27),(-18,206158434432,27),
   (-1,66,30),(-18,3,32),(-18,17301504,32),(-18,281612415664128,32),(36,138529476672,51),
   (-18,139586437248,51),(18,4467839995968,51),(-18,4468913471553,51),(-36,281543713230912,51),
   (-72,281544770191488,51),(-144,281544786706497,51),(90,285873023750208,51),
   (72,285874097225793,51),(-72,562949953945728,51),(90,562949970460737,51)] (by decide +kernel)

end NilAndCharIdeals

/-! ### 4. Section 5 Errata Counterexamples and Non-Vacuity Witnesses -/
section ErrataAndNonVacuity

/-- Evaluation ring homomorphism `ParamRing n →+* ℚ` at a concrete rational matrix `M`. -/
noncomputable def evalMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : ParamRing n →+* ℚ :=
  MvPolynomial.eval (fun uv : Fin n × Fin n ↦ M uv.1 uv.2)
/-- Definitional characterization of `evalMat`. -/
theorem evalMat_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    evalMat M = MvPolynomial.eval (fun uv : Fin n × Fin n ↦ M uv.1 uv.2) := by rfl
/-- Entry evaluation of `evalMat` on `paramVar`. -/
@[simp, grind =] theorem evalMat_paramVar {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    evalMat M (paramVar i j) = M i j := by simp [evalMat_def, paramVar_def]
private theorem evalMat_mem_charPolyIdeal_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ n → charpolyRevCoeff M m = 0)
    {p : ParamRing n} (hp : p ∈ charPolyIdeal n) : evalMat M p = 0 :=
  RingHom.mem_ker.mp ((show charPolyIdeal n ≤ RingHom.ker (evalMat M) by
    rw [charPolyIdeal_def, Ideal.span_le]; rintro _ ⟨m, hm1, hmn, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum,
      map_mul, map_pow, map_neg, map_one, ← Matrix.principalMinorSum_map, show
        (genericMatrix n).map (evalMat M) = M by ext i j; simp,
      ← charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum]; exact hchar m hm1 hmn) hp)
private theorem evalMat_char3_zero {M : Matrix (Fin 3) (Fin 3) ℚ} (h1 : M 0 0 + M 1 1 + M 2 2 = 0)
    (h2 : (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = 0) (h3 : M.det = 0) {p : ParamRing 3}
    (hp : p ∈ charPolyIdeal 3) : evalMat M p = 0 :=
  evalMat_mem_charPolyIdeal_eq_zero (fun m _ _ ↦ by
    obtain ⟨hc1, hc2, hc3⟩ := charpolyRevCoeff_three_eq M
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl <;> simp [*]) hp
private theorem evalMat_mem_nil2Ideal_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hsq : M ^ 2 = 0) {p : ParamRing n} (hp : p ∈ nil2Ideal n) : evalMat M p = 0 :=
  RingHom.mem_ker.mp ((show nil2Ideal n ≤ RingHom.ker (evalMat M) by
    rw [nil2Ideal_def, Ideal.span_le]; rintro _ ⟨i, j, rfl⟩
    simpa [SetLike.mem_coe, RingHom.mem_ker, sq, Matrix.mul_apply] using
      congrFun (congrFun hsq i) j) hp)
private theorem evalMat_mem_jacobianIdeal_eq_zero_of_det_eq_one {d n : ℕ} (hd : 2 ≤ d)
    {M : Matrix (Fin n) (Fin n) ℚ} (hdet : degLinearJacobian M d = 1)
    {p : ParamRing n} (hp : p ∈ jacobianIdeal d n) : evalMat M p = 0 := by
  have hmap :
      (degLinearJacobian (genericMatrix n) d).map (evalMat M) = degLinearJacobian M d := by
    rw [degLinearJacobian_def, degLinearJacobian_def, RingHom.map_det]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jacobianMatrix_degLinearPolyMap_apply,
      genericMatrix_apply, map_sub, map_mul, map_pow, map_sum, MvPolynomial.map_C,
      MvPolynomial.map_X, map_natCast, evalMat_paramVar]; split_ifs <;> simp
  exact RingHom.mem_ker.mp ((show jacobianIdeal d n ≤ RingHom.ker (evalMat M) by
    rw [jacobianIdeal_of_two_le hd n, Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, jacobianCoeff_def, ← MvPolynomial.coeff_map, hmap,
      hdet, MvPolynomial.coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hα) hp)
private theorem evalMat_sup_zero {d : ℕ} (hd : 2 ≤ d) {M : Matrix (Fin 3) (Fin 3) ℚ}
    {J : Ideal (ParamRing 3)} (hdet : degLinearJacobian M d = 1)
    (hJ : ∀ p ∈ J, evalMat M p = 0) : ∀ p ∈ jacobianIdeal d 3 ⊔ J, evalMat M p = 0 := by
  rintro p hp; rcases Submodule.mem_sup.mp hp with ⟨x, hx, y, hy, rfl⟩
  rw [map_add, evalMat_mem_jacobianIdeal_eq_zero_of_det_eq_one hd hdet hx, hJ y hy, add_zero]
private theorem evalMat_fernMu {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℚ) (i j l : Fin n) :
    evalMat M (rootLeafSum (genericMatrix n) (fernTree d n) (fernMu d n i j l)) =
      (rowScaledMatrix M d l ^ n) i j := by
  have hr : (evalMat M).mapMatrix (rowScaledMatrix (genericMatrix n) d l) =
      rowScaledMatrix M d l := by ext u v; simp [rowScaledMatrix_apply]
  rw [rootLeafSum_fernMu hd hn]; change ((evalMat M).mapMatrix (_ ^ n)) i j = _; rw [map_pow, hr]
private theorem evalMat_tripleT (M : Matrix (Fin 3) (Fin 3) ℚ) {d : ℕ} (hd : 1 ≤ d)
    (a b c : Fin 3) : evalMat M (rootLeafSum (genericMatrix 3) (fernTree d 3)
      (fernTupleRootLeaf d 3 0 (tripleT a b c d) 0)) =
      (rowScaledMatrix M d a * rowScaledMatrix M d b * rowScaledMatrix M d c) 0 0 := by
  have hr x : (evalMat M).mapMatrix (rowScaledMatrix (genericMatrix 3) d x) =
      rowScaledMatrix M d x := by ext u v; simp [rowScaledMatrix_apply]
  rw [rootLeafSum_fernTupleRootLeaf hd (by omega)]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show tripleT a b c d 0 = fun _ ↦ a from rfl, show tripleT a b c d 1 = fun _ ↦ b from rfl,
    show tripleT a b c d 2 = fun _ ↦ c from rfl, tupleScaledMatrix_const, ← mul_assoc]
  change ((evalMat M).mapMatrix (_ * _ * _)) 0 0 = _; rw [map_mul, map_mul, hr, hr, hr]
/-- Counterexample matrix `A2` for the literal `J_{1,2}` claim. -/
def errataMat2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 4], ![-1, -2]]
/-- Definitional characterization of `errataMat2`. -/
theorem errataMat2_def : errataMat2 = Matrix.of ![![2, 4], ![-1, -2]] := by rfl
/-- All elements of `jacobianIdeal 1 2` vanish at `errataMat2`. -/
theorem evalMat_jacobianIdeal_one_A2 {p : ParamRing 2} (hp : p ∈ jacobianIdeal 1 2) :
    evalMat errataMat2 p = 0 := by
  rw [← charPolyIdeal_eq_jacobianIdeal_one] at hp
  refine evalMat_mem_charPolyIdeal_eq_zero (fun m _ _ ↦ ?_) hp
  rw [charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum]
  rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
  · simp [Matrix.principalMinorSum_one, Matrix.trace, errataMat2_def]
  · have hpc := Matrix.principalMinorSum_card errataMat2; simp only [Fintype.card_fin] at hpc
    rw [hpc, Matrix.det_fin_two]; simp [errataMat2_def]; norm_num
/-- Literal `J_{1,2}` counterexample for `d = 2, 3`: `fernMu d 2 0 0 0 ∉ jacobianIdeal 1 2`. -/
theorem rootLeafSum_fernMu_not_mem_jacobianIdeal_one_two {d : ℕ} (hd : d = 2 ∨ d = 3) :
    rootLeafSum (genericMatrix 2) (fernTree d 2) (fernMu d 2 0 0 0) ∉ jacobianIdeal 1 2 := by
  intro hmem; have hz := evalMat_jacobianIdeal_one_A2 hmem
  rw [evalMat_fernMu (by omega) (by omega), sq, Matrix.mul_apply, Fin.sum_univ_two] at hz
  rcases hd with rfl | rfl <;>
    · simp [rowScaledMatrix_apply, errataMat2_def] at hz; norm_num at hz
/-- Counterexample matrix `A3` for the literal `J_{1,3}` claims. -/
def errataMat3 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 2, 5], ![2, 4, 10], ![-1, -2, -5]]
/-- Definitional characterization of `errataMat3`. -/
theorem errataMat3_def :
    errataMat3 = Matrix.of ![![1, 2, 5], ![2, 4, 10], ![-1, -2, -5]] := by rfl
/-- `errataMat3` satisfies `errataMat3 ^ 2 = 0` and annihilates `jacobianIdeal 1 3`. -/
theorem evalMat_jacobianIdeal_one_A3 :
    errataMat3 ^ 2 = 0 ∧ ∀ p ∈ jacobianIdeal 1 3, evalMat errataMat3 p = 0 := by
  refine ⟨?_, fun p hp ↦ ?_⟩
  · ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [errataMat3_def] <;> norm_num
  · rw [← charPolyIdeal_eq_jacobianIdeal_one] at hp
    exact evalMat_char3_zero (by simp [errataMat3_def]; norm_num)
      (by simp [errataMat3_def]; norm_num)
      (by rw [Matrix.det_fin_three]; simp [errataMat3_def]; norm_num) hp
/-- Literal `J_{1,3}` counterexamples at `d = 2, 3, 4` for `z(μ₁)`, `z(0)`, `z₁ + z₂`, and
`z₁ ^ 2`. -/
theorem errata_J13_counterexamples {d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 4) :
    rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalTuple d) ∉ jacobianIdeal 1 3 ∧
    rootLeafSum (genericMatrix 3) (fernTree d 3) (fernMu d 3 0 0 0) ∉ jacobianIdeal 1 3 ∧
    (rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalTuple d) +
      rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalConj d)) ∉ jacobianIdeal 1 3 ∧
    (rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalTuple d)) ^ 2 ∉
      jacobianIdeal 1 3 := by
  have hA := evalMat_jacobianIdeal_one_A3.2
  have h12 : evalMat errataMat3
        (rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalTuple d)) ≠ 0 ∧
      evalMat errataMat3 (rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalConj d)) =
        evalMat errataMat3
          (rootLeafSum (genericMatrix 3) (fernTree d 3) (exceptionalTuple d)) := by
    rw [exceptionalTuple_def, exceptionalT, exceptionalConj_def, exceptionalSwapT,
      evalMat_tripleT errataMat3 (by omega), evalMat_tripleT errataMat3 (by omega)]
    rcases hd with rfl | rfl | rfl <;>
    · simp only [errataMat3_def, Fin.isValue, Matrix.mul_apply, rowScaledMatrix_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Nat.add_one_sub_one, Matrix.cons_val, Fin.sum_univ_three]
      exact ⟨by norm_num, by norm_num⟩
  have he0 : evalMat errataMat3
      (rootLeafSum (genericMatrix 3) (fernTree d 3) (fernMu d 3 0 0 0)) ≠ 0 := by
    rw [evalMat_fernMu (by omega) (by omega), pow_succ, sq]
    rcases hd with rfl | rfl | rfl <;>
    · simp only [errataMat3_def, Fin.isValue, Matrix.mul_apply, rowScaledMatrix_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Nat.add_one_sub_one, Matrix.cons_val, Fin.sum_univ_three]
      norm_num
  refine ⟨fun h ↦ h12.1 (hA _ h), fun h ↦ he0 (hA _ h), fun h ↦ ?_, fun h ↦ ?_⟩
  · have hz := hA _ h; rw [map_add, h12.2, ← two_mul, mul_eq_zero] at hz
    exact h12.1 (hz.resolve_left (by norm_num))
  · have hz := hA _ h; rw [map_pow, sq_eq_zero_iff] at hz; exact h12.1 hz
/-- Nilpotent matrix separating `I_{nil-2}`, `I_{char}`, and `J_{2,3} ∪ I_*` from `z₁(2)`. -/
def errataMatNil : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 1, 1], ![0, 0, 0], ![-1, -1, -1]]
/-- Definitional characterization of `errataMatNil`. -/
theorem errataMatNil_def :
    errataMatNil = Matrix.of ![![1, 1, 1], ![0, 0, 0], ![-1, -1, -1]] := by rfl
/-- `errataMatNil ^ 2 = 0`, `charPolyIdeal 3` vanishes on `errataMatNil`, and `z₁(2) ↦ 4`. -/
theorem errataMatNil_eval :
    errataMatNil ^ 2 = 0 ∧ (∀ p ∈ charPolyIdeal 3, evalMat errataMatNil p = 0) ∧
    evalMat errataMatNil
      (rootLeafSum (genericMatrix 3) (fernTree 2 3) (exceptionalTuple 2)) = 4 := by
  refine ⟨?_, fun p hp ↦ evalMat_char3_zero (by simp [errataMatNil_def])
    (by simp [errataMatNil_def]) (by rw [Matrix.det_fin_three]; simp [errataMatNil_def]) hp, ?_⟩
  · ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [errataMatNil_def]
  · rw [exceptionalTuple_def, exceptionalT, evalMat_tripleT errataMatNil (by omega)]
    simp [Matrix.mul_apply, Fin.sum_univ_three, rowScaledMatrix_apply, errataMatNil_def]; norm_num
/-- `z₁(2) ∉ nil2Ideal 3`. -/
theorem exceptional_not_mem_nil2Ideal_deg2 :
    rootLeafSum (genericMatrix 3) (fernTree 2 3) (exceptionalTuple 2) ∉ nil2Ideal 3 := fun h ↦ by
  have hz := evalMat_mem_nil2Ideal_eq_zero errataMatNil_eval.1 h
  rw [errataMatNil_eval.2.2] at hz; norm_num at hz
/-- `z₁(2) ∉ charPolyIdeal 3`. -/
theorem exceptional_not_mem_charPolyIdeal_deg2 :
    rootLeafSum (genericMatrix 3) (fernTree 2 3) (exceptionalTuple 2) ∉
      charPolyIdeal 3 := fun h ↦ by
  have hz := errataMatNil_eval.2.1 _ h; rw [errataMatNil_eval.2.2] at hz; norm_num at hz
/-- Literal set-union counterexample `z₁(2) ∉ jacobianIdeal 2 3 ∪ nil2Ideal 3`. -/
theorem exceptional_not_mem_jacobianIdeal_union_nil2Ideal_deg2 :
    rootLeafSum (genericMatrix 3) (fernTree 2 3) (exceptionalTuple 2) ∉
      (jacobianIdeal 2 3 : Set (ParamRing 3)) ∪ (nil2Ideal 3 : Set (ParamRing 3)) := fun h ↦
  h.elim (fun h ↦ permParamRing_exceptional_not_mem_jacobianIdeal (Or.inl rfl) 1
    (by simpa [permParamRing_def] using h)) exceptional_not_mem_nil2Ideal_deg2
/-- Literal set-union counterexample `z₁(2) ∉ jacobianIdeal 2 3 ∪ charPolyIdeal 3`. -/
theorem exceptional_not_mem_jacobianIdeal_union_charPolyIdeal_deg2 :
    rootLeafSum (genericMatrix 3) (fernTree 2 3) (exceptionalTuple 2) ∉
      (jacobianIdeal 2 3 : Set (ParamRing 3)) ∪ (charPolyIdeal 3 : Set (ParamRing 3)) := fun h ↦
  h.elim (fun h ↦ permParamRing_exceptional_not_mem_jacobianIdeal (Or.inl rfl) 1
    (by simpa [permParamRing_def] using h)) exceptional_not_mem_charPolyIdeal_deg2
/-- Non-vacuity witness `A_nil2 ≠ 0` with `degLinearJacobian A_nil2 d = 1` (`d = 2, 3, 4`) and
`A_nil2 ^ 2 = 0`. -/
def nonVacNil2 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
/-- Definitional characterization of `nonVacNil2`. -/
theorem nonVacNil2_def : nonVacNil2 = Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]] := by rfl
/-- `nonVacNil2` is nonzero, satisfies `nonVacNil2 ^ 2 = 0`, has `degLinearJacobian` equal to `1`
(`d = 2, 3, 4`), and annihilates `jacobianIdeal d 3 ⊔ nil2Ideal 3`. -/
theorem nonVacNil2_witness {d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 4) :
    nonVacNil2 ≠ 0 ∧ nonVacNil2 ^ 2 = 0 ∧ degLinearJacobian nonVacNil2 d = 1 ∧
      ∀ p ∈ jacobianIdeal d 3 ⊔ nil2Ideal 3, evalMat nonVacNil2 p = 0 := by
  have hsq : nonVacNil2 ^ 2 = 0 := by
    ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [nonVacNil2_def]
  have hdet : degLinearJacobian nonVacNil2 d = 1 := by
    rw [degLinearJacobian_def, Matrix.det_fin_three]
    simp_rw [jacobianMatrix_degLinearPolyMap_apply]; simp [nonVacNil2_def, Fin.sum_univ_three]
  exact ⟨fun h ↦ by simpa [nonVacNil2_def] using congrFun (congrFun h 0) 1, hsq, hdet,
    evalMat_sup_zero (by omega) hdet fun _ h ↦ evalMat_mem_nil2Ideal_eq_zero hsq h⟩
/-- Non-vacuity witness `A_char0 ≠ 0` with `degLinearJacobian A_char0 d = 1` (`d = 2, 3`),
`charPolyIdeal 3 = 0`, and `A_char0 ^ 2 ≠ 0`. -/
def nonVacChar0 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
/-- Definitional characterization of `nonVacChar0`. -/
theorem nonVacChar0_def : nonVacChar0 = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]] := by rfl
/-- `nonVacChar0` is nonzero with `nonVacChar0 ^ 2 ≠ 0`, `degLinearJacobian nonVacChar0 d = 1`
(`d = 2, 3`), and vanishes on `jacobianIdeal d 3 ⊔ charPolyIdeal 3`. -/
theorem nonVacChar0_witness {d : ℕ} (hd : d = 2 ∨ d = 3) :
    nonVacChar0 ≠ 0 ∧ nonVacChar0 ^ 2 ≠ 0 ∧ degLinearJacobian nonVacChar0 d = 1 ∧
      ∀ p ∈ jacobianIdeal d 3 ⊔ charPolyIdeal 3, evalMat nonVacChar0 p = 0 := by
  have hsq : nonVacChar0 ^ 2 ≠ 0 := fun h ↦ by
    have h02 := congrFun (congrFun h 0) 2
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three] at h02; simp [nonVacChar0_def] at h02
  have hdet : degLinearJacobian nonVacChar0 d = 1 := by
    rw [degLinearJacobian_def, Matrix.det_fin_three]
    simp_rw [jacobianMatrix_degLinearPolyMap_apply]; simp [nonVacChar0_def, Fin.sum_univ_three]
  exact ⟨fun h ↦ by simpa [nonVacChar0_def] using congrFun (congrFun h 0) 1, hsq, hdet,
    evalMat_sup_zero (by omega) hdet fun _ h ↦ evalMat_char3_zero (by simp [nonVacChar0_def])
      (by simp [nonVacChar0_def]) (by rw [Matrix.det_fin_three]; simp [nonVacChar0_def]) h⟩
/-- Non-vacuity witness `A_charnz ≠ 0` with `degLinearJacobian A_charnz 2 = 1` yet
`charpolyRevCoeff A_charnz 1 = -2 ≠ 0`. -/
def nonVacCharNz : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, -1, 0], ![-1, 1, 0], ![0, 0, 0]]
/-- Definitional characterization of `nonVacCharNz`. -/
theorem nonVacCharNz_def :
    nonVacCharNz = Matrix.of ![![1, -1, 0], ![-1, 1, 0], ![0, 0, 0]] := by rfl
/-- `nonVacCharNz` is nonzero, satisfies `degLinearJacobian nonVacCharNz 2 = 1` and vanishes on
`jacobianIdeal 2 3`, while `charpolyRevCoeff nonVacCharNz 1 = -2 ≠ 0`. -/
theorem nonVacCharNz_witness :
    nonVacCharNz ≠ 0 ∧ degLinearJacobian nonVacCharNz 2 = 1 ∧
      (∀ p ∈ jacobianIdeal 2 3, evalMat nonVacCharNz p = 0) ∧
      charpolyRevCoeff nonVacCharNz 1 = -2 := by
  have hdet : degLinearJacobian nonVacCharNz 2 = 1 := by
    rw [degLinearJacobian_def, Matrix.det_fin_three]
    simp_rw [jacobianMatrix_degLinearPolyMap_apply]; simp [nonVacCharNz_def, Fin.sum_univ_three]
    ring
  exact ⟨fun h ↦ by simpa [nonVacCharNz_def] using congrFun (congrFun h 0) 0, hdet,
    fun p hp ↦ evalMat_mem_jacobianIdeal_eq_zero_of_det_eq_one (by omega) hdet hp,
    by rw [(charpolyRevCoeff_three_eq nonVacCharNz).1]; simp [nonVacCharNz_def]; norm_num⟩

end ErrataAndNonVacuity

end Papers.arxiv_2111_03771

end
