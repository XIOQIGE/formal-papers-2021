module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2107_00787.CuspConstantTerms
public import Papers.arxiv_2107_00787.EisensteinSeries
import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.LValues

/-!
# Explicit Modular Identities (Section 4, Propositions 4.1–4.4)

Evaluates cusp constant terms of `paperEis`, `psi8Eis`, and `phiEis` on `cuspsR48` and `cuspsR12`,
proves cuspidality of `psi8ModForm - psi8Eis` and `phiModForm - phiEis`, and establishes
Propositions 4.1–4.4 (`thchi1`–`thchi12`) of Akbary and Aygin (`arXiv:2107.00787`). In Proposition
4.4 (`thchi12`), `C_7, C_8` lie in `cuspFormCharSpace` (`S_{2k}`).
-/

public section

open Complex Real Filter Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open CongruenceSubgroup
open scoped BigOperators MatrixGroups ModularForm Pointwise UpperHalfPlane

namespace Papers.arxiv_2107_00787

private lemma constantTermAt_restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    [Γ.IsArithmetic] [Γ'.HasDetOne] [Γ'.IsArithmetic] (h : Γ' ≤ Γ) {k : ℤ} (γ : SL(2, ℤ))
    (f : ModularForm Γ k) :
    ModularForm.constantTermAt γ (f.restrict h) = ModularForm.constantTermAt γ f :=
  tendsto_nhds_unique (ModularForm.tendsto_translate_constantTermAt γ (f.restrict h)) <|
    (by ext τ; rw [ModularForm.coe_translate, ModularForm.coe_translate,
      ModularForm.coe_restrict] : ⇑(ModularForm.translate (f.restrict h) (mapGL ℝ γ)) =
      ⇑(ModularForm.translate f (mapGL ℝ γ))) ▸
    ModularForm.tendsto_translate_constantTermAt γ f
private lemma constantTermAt_mcast {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic]
    {k₁ k₂ : ℤ} (h : k₁ = k₂) (γ : SL(2, ℤ)) (f : ModularForm Γ k₁) :
    ModularForm.constantTermAt γ (ModularForm.mcast h f) = ModularForm.constantTermAt γ f := by
  subst h; rfl
private lemma sqrt_three_sqC : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)
private lemma sqrt_three_ne_zeroC : (Real.sqrt 3 : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
private lemma chi12_intCast_eq (n : ℤ) :
    chi12 (n : ZMod 12) = chiNeg3 (n : ZMod 3) * chiNeg4 (n : ZMod 4) := by
  rw [chi12_intCast, chiNeg3_intCast, chiNeg4_intCast]; norm_cast
  have h := TauCeti.kroneckerSym_mul_left (by decide : (-3 : ℤ) ≠ 0) (by decide : (-4 : ℤ) ≠ 0) n
  rwa [show (-3 : ℤ) * -4 = 12 by decide, show (-3 : ℤ) = Int.negSucc 2 by decide,
    show (-4 : ℤ) = Int.negSucc 3 by decide] at h
private lemma chi1_apply (x : ZMod 1) : chi1 x = 1 := by
  rw [chi1_eq_one, Subsingleton.elim x 1, map_one]
private lemma chiNeg3_nat (m : ℕ) :
    chiNeg3 (m : ZMod 3) = if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1 := by
  rw [← ZMod.natCast_mod m 3]; rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h|h|h <;>
    simp [h, MulChar.map_nonunit _ (by decide : ¬ IsUnit (0 : ZMod 3)), chiNeg3_two]
private lemma chiNeg3_neg_nat (m : ℕ) :
    chiNeg3 (-(m : ZMod 3)) = if m % 3 = 0 then 0 else if m % 3 = 1 then -1 else 1 := by
  rw [neg_eq_neg_one_mul, map_mul, chiNeg3_neg_one, chiNeg3_nat]; split_ifs <;> ring
private lemma chiNeg4_nat (m : ℕ) :
    chiNeg4 (m : ZMod 4) = if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0 := by
  rw [← ZMod.natCast_mod m 4]
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
    simp [h, MulChar.map_nonunit _ (by decide : ¬ IsUnit (0 : ZMod 4)),
      MulChar.map_nonunit _ (by decide : ¬ IsUnit (2 : ZMod 4)), chiNeg4_three]
private lemma chiNeg4_neg_nat (m : ℕ) :
    chiNeg4 (-(m : ZMod 4)) = if m % 4 = 1 then -1 else if m % 4 = 3 then 1 else 0 := by
  rw [neg_eq_neg_one_mul, map_mul, chiNeg4_neg_one, chiNeg4_nat]; split_ifs <;> ring
private lemma chi12_nat_eq (m : ℕ) :
    chi12 (m : ZMod 12) = chiNeg3 (m : ZMod 3) * chiNeg4 (m : ZMod 4) := by
  simpa using chi12_intCast_eq m
private lemma chi12_neg_nat_eq (m : ℕ) :
    chi12 (-(m : ZMod 12)) = chiNeg3 (-(m : ZMod 3)) * chiNeg4 (-(m : ZMod 4)) := by
  simpa using chi12_intCast_eq (-m)
private lemma chiNeg3_ne_one : chiNeg3 ≠ 1 := fun h ↦ by
  have := congrArg (· (-1)) h; rw [chiNeg3_neg_one, MulChar.one_apply (by decide)] at this
  norm_num at this
private lemma chi12_ne_one : chi12 ≠ 1 := fun h ↦ by
  have := congrArg (· (5 : ZMod 12)) h
  rw [show (5 : ZMod 12) = ((5 : ℕ) : ZMod 12) by rfl, chi12_nat_eq, chiNeg3_nat, chiNeg4_nat,
    MulChar.one_apply (by decide)] at this; norm_num at this
private lemma neg_nat_cpow_half {n : ℕ} (hn : 0 < n) :
    ((-(n : ℤ) : ℤ) : ℂ) ^ (1 / 2 : ℂ) = I * (Real.sqrt n : ℂ) := by
  rw [cpow_def_of_ne_zero (by push_cast; exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')),
    show ((-(n : ℤ) : ℤ) : ℂ) = ((n : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring,
    log_ofReal_mul (Nat.cast_pos.mpr hn) (by norm_num), log_neg_one,
    show (↑(Real.log n) + ↑Real.pi * I) * (1 / 2 : ℂ) =
      ((Real.log n * (1 / 2) : ℝ) : ℂ) + Real.pi / 2 * I by push_cast; ring,
    Complex.exp_add, ← ofReal_exp, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr hn),
    ← Real.sqrt_eq_rpow, exp_pi_div_two_mul_I, mul_comm]
private lemma gaussSum_of_kronecker {u : ℕ} [NeZero u] (D : ℤ) (hD : D.IsFundamentalDiscr)
    (hu : u = D.natAbs) (χ : DirichletCharacter ℂ u)
    (hχ : ∀ a : ℤ, χ a = (TauCeti.kroneckerSym D a : ℂ)) :
    gaussSum χ ZMod.stdAddChar = (D : ℂ) ^ (1 / 2 : ℂ) := by
  subst hu; rw [gaussSum]; refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
    (TauCeti.sum_kroneckerSym_mul_stdAddChar_of_isFundamentalDiscr hD)
  have hx := hχ x.val; rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hx; rw [hx]
private lemma gaussSum_chiNeg3 : gaussSum chiNeg3 ZMod.stdAddChar = I * Real.sqrt 3 := by
  rw [gaussSum_of_kronecker (-3) ((Int.isFundamentalDiscr_iff_squarefree).mpr (Or.inl ⟨by decide,
    Prime.squarefree (Int.prime_iff_natAbs_prime.mpr (by decide))⟩)) (by decide) chiNeg3
    chiNeg3_intCast, show (-3 : ℤ) = -(3 : ℕ) by decide, neg_nat_cpow_half (by decide)]; norm_cast
private lemma gaussSum_chiNeg4 : gaussSum chiNeg4 ZMod.stdAddChar = 2 * I := by
  have hd : (-4 : ℤ).IsFundamentalDiscr := by
    rw [show (-4 : ℤ) = 4 * (-1) by decide, Int.isFundamentalDiscr_four_mul]
    exact ⟨IsUnit.squarefree (by decide), by decide⟩
  rw [gaussSum_of_kronecker (-4) hd (by decide) chiNeg4 chiNeg4_intCast,
    show (-4 : ℤ) = -(4 : ℕ) by decide, neg_nat_cpow_half (by decide),
    show Real.sqrt ((4 : ℕ) : ℝ) = 2 by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  push_cast; ring
private lemma gaussSum_chi12 : gaussSum chi12 ZMod.stdAddChar = 2 * Real.sqrt 3 := by
  have hd : (12 : ℤ).IsFundamentalDiscr := by
    rw [show (12 : ℤ) = 4 * 3 by decide, Int.isFundamentalDiscr_four_mul]
    exact ⟨Prime.squarefree (Int.prime_iff_natAbs_prime.mpr (by decide)), by decide⟩
  rw [gaussSum_of_kronecker 12 hd (by decide) chi12 chi12_intCast,
    show ((12 : ℤ) : ℂ) = ((12 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by norm_num),
    ← Real.sqrt_eq_rpow, show Real.sqrt 12 = 2 * Real.sqrt 3 by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]]; push_cast; rfl

/-! ### Cusp Constant Terms of `paperEis` -/

private lemma constantTermAt_paperEis {N u v w : ℕ} [NeZero N] [NeZero u] [NeZero v] [NeZero w]
    (hw : u * v = w) (m t : ℕ) (hm : 2 ≤ m) (ε : DirichletCharacter ℂ u)
    (ψ : DirichletCharacter ℂ v) (htuv : t * (u * v) ∣ N) (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1)
    {χ : DirichletCharacter ℂ w} (hχ : χ.IsPrimitive) (hχ_par : χ (-1) = (-1 : ℂ) ^ m)
    (hψ : ψ.IsPrimitive)
    (hmul : ∀ n : ℤ, ε (n : ZMod u) * ψ⁻¹ (n : ZMod v) = χ⁻¹ (n : ZMod w)) (γ : SL(2, ℤ)) :
    ModularForm.constantTermAt γ (paperEis m t hm ε ψ htuv (χ.generalizedBernoulli m)) =
      ((Int.gcd (γ 1 0) t : ℂ) / t) ^ m * (if (v : ℤ) ∣ γ 1 0 / Int.gcd (γ 1 0) t then
        ε ((-(γ 1 0 / Int.gcd (γ 1 0) t / v) : ℤ) : ZMod u) *
          ψ⁻¹ (((t : ℤ) * γ 0 0 / Int.gcd (γ 1 0) t : ℤ) : ZMod v) *
          ((-1 : ℂ) ^ m * ((v : ℂ) / (u : ℂ) ^ (m - 1)) /
            (gaussSum ψ⁻¹ ZMod.stdAddChar * gaussSum χ ZMod.stdAddChar)) else 0) := by
  subst hw
  have hB := generalizedBernoulli_ne_zero_of_isPrimitive hχ hm hχ_par
  have hτψ := DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hψ
    (ZMod.isPrimitive_stdAddChar v)
  have hτχ := DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hχ
    (ZMod.isPrimitive_stdAddChar (u * v))
  have htsum : ∑' n : ℤ, ε (n : ZMod u) * ψ⁻¹ (n : ZMod v) * (n : ℂ) ^ (-(m : ℤ)) =
      (-(2 * Real.pi * I) ^ m / ((m.factorial : ℂ) * ((u * v : ℕ) : ℂ) ^ (m - 1)) *
        χ.generalizedBernoulli m) / gaussSum χ ZMod.stdAddChar := by
    rw [tsum_congr fun n ↦ by rw [hmul n]]; exact eq_div_of_mul_eq hτχ
      (by rw [mul_comm]; exact χ.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli hχ hm)
  have hval : -(2 * (m : ℂ) / χ.generalizedBernoulli m) * ((2 * (-2 * Real.pi * I) ^ m /
        (((m - 1).factorial : ℂ) * (v : ℂ) ^ m) * gaussSum ψ⁻¹ ZMod.stdAddChar)⁻¹ *
        ∑' n : ℤ, ε (n : ZMod u) * ψ⁻¹ (n : ZMod v) * (n : ℂ) ^ (-(m : ℤ))) =
      (-1 : ℂ) ^ m * ((v : ℂ) / (u : ℂ) ^ (m - 1)) /
        (gaussSum ψ⁻¹ ZMod.stdAddChar * gaussSum χ ZMod.stdAddChar) := by
    have hfac : (m.factorial : ℂ) = (m : ℂ) * ((m - 1).factorial : ℂ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
    rw [htsum, hfac, show (-2 * Real.pi * I : ℂ) ^ m = (-1 : ℂ) ^ m * (2 * Real.pi * I) ^ m by
        rw [← mul_pow]; congr 1; ring,
      show (v : ℂ) ^ m = (v : ℂ) ^ (m - 1) * v by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
      show ((u * v : ℕ) : ℂ) ^ (m - 1) = (u : ℂ) ^ (m - 1) * (v : ℂ) ^ (m - 1) by
        rw [Nat.cast_mul, mul_pow]]
    field_simp [hB, hτψ, hτχ, (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)),
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))), (Nat.cast_ne_zero.mpr (NeZero.ne u)),
      (Nat.cast_ne_zero.mpr (NeZero.ne v)),
      (by simp [Real.pi_ne_zero, I_ne_zero] : (2 * Real.pi * I : ℂ) ≠ 0)]
    ring_nf; rw [show (-1 : ℂ) ^ (m * 2) = 1 by rw [mul_comm, pow_mul, neg_one_sq, one_pow]]
  have hrearr (a b c d e : ℂ) : a * (b * (c * (d * e))) = c * (d * (a * (b * e))) := by ring
  by_cases hm3 : 3 ≤ (m : ℤ)
  · rw [paperEis_of_three_le m t hm hm3, map_smul, smul_eq_mul,
      TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMFRaise_eq_smul, map_smul, smul_eq_mul,
      TauCeti.EisensteinSeries.constantTermAt_charEisensteinSeriesMFRaise ε ψ hm3 htuv γ,
      zpow_natCast]
    split_ifs; · rw [hrearr, ← zpow_natCast _ m, hval, zpow_natCast]
    · simp
  · obtain rfl : m = 2 := by omega
    have h2c : -8 * Real.pi ^ 2 / (v : ℂ) ^ 2 = 2 * (-2 * Real.pi * I) ^ 2 /
        (((2 - 1).factorial : ℂ) * (v : ℂ) ^ 2) := by norm_num; ring_nf; rw [I_sq]; ring
    have hv : -(4 / χ.generalizedBernoulli 2) * ((2 * (-2 * Real.pi * I) ^ 2 /
          (((2 - 1).factorial : ℂ) * (v : ℂ) ^ 2) * gaussSum ψ⁻¹ ZMod.stdAddChar)⁻¹ *
          ∑' n : ℤ, ε (n : ZMod u) * ψ⁻¹ (n : ZMod v) * (n : ℂ) ^ (-(2 : ℤ))) =
        (-1 : ℂ) ^ 2 * ((v : ℂ) / (u : ℂ) ^ (2 - 1)) /
          (gaussSum ψ⁻¹ ZMod.stdAddChar * gaussSum χ ZMod.stdAddChar) := by
      simpa [show (2 : ℂ) * 2 = 4 by norm_num] using hval
    rw [paperEis_two, map_smul, smul_eq_mul,
      TauCeti.EisensteinSeries.normalizedCharG2MFRaise_eq_smul, map_smul, smul_eq_mul,
      TauCeti.EisensteinSeries.constantTermAt_charG2MFRaise ε ψ htuv (h2 rfl) γ]
    split_ifs
    · rw [hrearr, h2c, hv]; congr 1
    · simp

private lemma constantTermAt_paperEis_left_one {N v : ℕ} [NeZero N] [NeZero v] (m t : ℕ)
    (hm : 2 ≤ m) (ψ : DirichletCharacter ℂ v) (htuv : t * (1 * v) ∣ N)
    (h2 : m = 2 → chi1 ≠ 1 ∨ ψ ≠ 1) (hψ : ψ.IsPrimitive) (hψ_par : ψ (-1) = (-1 : ℂ) ^ m)
    (hψ_quad : ψ.IsQuadratic) (c : ℕ) : ModularForm.constantTermAt (cuspMat1 c)
      (paperEis m t hm chi1 ψ htuv (ψ.generalizedBernoulli m)) = ((Nat.gcd c t : ℂ) / t) ^ m *
        (if v ∣ c / Nat.gcd c t then ψ ((t / Nat.gcd c t : ℕ) : ZMod v) else 0) := by
  have hτ : gaussSum ψ ZMod.stdAddChar ^ 2 = (-1 : ℂ) ^ m * v := by
    rw [DirichletCharacter.gaussSum_sq_of_isPrimitive_of_isQuadratic hψ hψ_quad
      (ZMod.isPrimitive_stdAddChar v), ZMod.card, hψ_par]
  rw [constantTermAt_paperEis (one_mul v) m t hm chi1 ψ htuv h2 hψ hψ_par hψ
    (fun n ↦ by rw [chi1_apply, one_mul]) (cuspMat1 c), cuspMat1_one_zero, cuspMat1_zero_zero,
    Int.gcd_natCast_natCast, ← Int.natCast_div]; simp only [Int.natCast_dvd_natCast]; split_ifs
  · rw [chi1_apply, one_mul, mul_one, ← Int.natCast_div, Int.cast_natCast, hψ_quad.inv, ← sq, hτ,
      Nat.cast_one, one_pow, div_one, div_self (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (NeZero.ne v))), mul_one]
  · rfl
private lemma constantTermAt_paperEis_chi1 {N k t : ℕ} [NeZero N] (hk2 : 2 ≤ k) {hm : 2 ≤ 2 * k}
    (htuv : t * (1 * 1) ∣ N) (c : ℕ) : ModularForm.constantTermAt (cuspMat1 c)
      (paperEis (2 * k) t hm chi1 chi1 htuv (chi1.generalizedBernoulli (2 * k))) =
      ((Nat.gcd c t : ℂ) / t) ^ (2 * k) := by
  rw [constantTermAt_paperEis_left_one (2 * k) t hm chi1 htuv (fun h ↦ absurd h (by omega))
    chi1_isPrimitive (by rw [chi1_apply, pow_mul, neg_one_sq, one_pow])
    (fun x ↦ Or.inr (Or.inl (chi1_apply x))) c,
    ite_eq_left_iff.mpr (fun h ↦ absurd (one_dvd _) h), chi1_apply, mul_one]
private lemma constantTermAt_paperEis_right_one {N u : ℕ} [NeZero N] [NeZero u] (m t : ℕ)
    (hm : 2 ≤ m) (ε : DirichletCharacter ℂ u) (htuv : t * (u * 1) ∣ N)
    (h2 : m = 2 → ε ≠ 1 ∨ chi1 ≠ 1) (hε : ε.IsPrimitive) (hε_par : ε (-1) = (-1 : ℂ) ^ m)
    (hε_quad : ε.IsQuadratic) (c : ℕ) : ModularForm.constantTermAt (cuspMat1 c)
      (paperEis m t hm ε chi1 htuv (ε.generalizedBernoulli m)) = ((Nat.gcd c t : ℂ) / t) ^ m *
        ε (-((c / Nat.gcd c t : ℕ) : ZMod u)) *
        ((-1 : ℂ) ^ m / ((u : ℂ) ^ (m - 1) * gaussSum ε ZMod.stdAddChar)) := by
  have chi1_inv : chi1⁻¹ = chi1 := by rw [chi1_eq_one, inv_one]
  have hg1 : gaussSum chi1 ZMod.stdAddChar = 1 := by
    rw [gaussSum, Fintype.sum_eq_single 0 (fun x hx ↦ absurd (Subsingleton.elim x 0) hx),
      chi1_apply, AddChar.map_zero_eq_one, mul_one]
  rw [constantTermAt_paperEis (mul_one u) m t hm ε chi1 htuv h2 hε hε_par chi1_isPrimitive
    (fun n ↦ by rw [chi1_inv, chi1_apply, mul_one, hε_quad.inv]) (cuspMat1 c), cuspMat1_one_zero,
    Int.gcd_natCast_natCast, ← Int.natCast_div, ite_eq_left_iff.mpr fun h ↦ absurd (by
      simp : ((1 : ℕ) : ℤ) ∣ _) h, Nat.cast_one, Int.ediv_one, Int.cast_neg, Int.cast_natCast,
    chi1_inv, chi1_apply, mul_one, hg1, one_mul]; ring
private lemma constantTermAt_paperEis_chi12_pair {N u v : ℕ} [NeZero N] [NeZero u] [NeZero v]
    (hw : u * v = 12) (m t : ℕ) (hm : 2 ≤ m) (heven : Even m) (ε : DirichletCharacter ℂ u)
    (ψ : DirichletCharacter ℂ v) (htuv : t * (u * v) ∣ N) (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1)
    (hψ : ψ.IsPrimitive) (hψq : ψ.IsQuadratic)
    (hmul : ∀ n : ℤ, ε (n : ZMod u) * ψ⁻¹ (n : ZMod v) = chi12⁻¹ (n : ZMod 12)) (c : ℕ) :
    ModularForm.constantTermAt (cuspMat1 c)
        (paperEis m t hm ε ψ htuv (chi12.generalizedBernoulli m)) =
      ((Nat.gcd c t : ℂ) / t) ^ m * (if v ∣ c / Nat.gcd c t then
        ε (-((c / Nat.gcd c t / v : ℕ) : ZMod u)) * ψ ((t / Nat.gcd c t : ℕ) : ZMod v) *
          ((v : ℂ) / ((u : ℂ) ^ (m - 1) * gaussSum ψ ZMod.stdAddChar * (2 * Real.sqrt 3)))
      else 0) := by
  have hct := constantTermAt_paperEis hw m t hm ε ψ htuv h2 chi12_isPrimitive
    (by rw [chi12_neg_one, heven.neg_one_pow]) hψ hmul (cuspMat1 c)
  simp only [cuspMat1_one_zero, cuspMat1_zero_zero, Int.gcd_natCast_natCast, mul_one] at hct
  rw [← Int.natCast_div c, ← Int.natCast_div t, ← Int.natCast_div (c / Nat.gcd c t) v] at hct
  simp only [Int.natCast_dvd_natCast, Int.cast_neg, Int.cast_natCast] at hct
  rw [hct, hψq.inv, heven.neg_one_pow, gaussSum_chi12]; split_ifs <;> simp [div_div, mul_assoc]
private lemma constantTermAt_paperEis_neg3_neg4 {N : ℕ} [NeZero N] (m t : ℕ) (hm : 2 ≤ m)
    (heven : Even m) (htuv : t * (3 * 4) ∣ N) (c : ℕ) : ModularForm.constantTermAt (cuspMat1 c)
      (paperEis m t hm chiNeg3 chiNeg4 htuv (chi12.generalizedBernoulli m)) =
      ((Nat.gcd c t : ℂ) / t) ^ m * (if 4 ∣ c / Nat.gcd c t then
        (if (c / Nat.gcd c t / 4) % 3 = 0 then (0 : ℂ) else
          if (c / Nat.gcd c t / 4) % 3 = 1 then -1 else 1) *
        (if (t / Nat.gcd c t) % 4 = 1 then (1 : ℂ) else
          if (t / Nat.gcd c t) % 4 = 3 then -1 else 0) * (-I * Real.sqrt 3 / (3 : ℂ) ^ m)
      else 0) := by
  rw [constantTermAt_paperEis_chi12_pair rfl m t hm heven chiNeg3 chiNeg4 htuv
    (fun _ ↦ Or.inl chiNeg3_ne_one) chiNeg4_isPrimitive chiNeg4_isQuadratic
    (fun n ↦ by rw [chiNeg4_isQuadratic.inv, chi12_isQuadratic.inv, ← chi12_intCast_eq n]) c,
    chiNeg3_neg_nat, chiNeg4_nat, gaussSum_chiNeg4]
  congr 1; by_cases h4 : 4 ∣ c / Nat.gcd c t
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h4 hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h4 hn)]
    congr 1; rw [show (3 : ℂ) ^ m = (3 : ℂ) ^ (m - 1) * 3 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp [pow_ne_zero (m - 1) (by norm_num : (3 : ℂ) ≠ 0), sqrt_three_ne_zeroC]
    rw [sqrt_three_sqC, I_sq]; ring
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h4), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h4)]
private lemma constantTermAt_paperEis_neg4_neg3 {N : ℕ} [NeZero N] (m t : ℕ) (hm : 2 ≤ m)
    (heven : Even m) (htuv : t * (4 * 3) ∣ N) (c : ℕ) : ModularForm.constantTermAt (cuspMat1 c)
      (paperEis m t hm chiNeg4 chiNeg3 htuv (chi12.generalizedBernoulli m)) =
      ((Nat.gcd c t : ℂ) / t) ^ m * (if 3 ∣ c / Nat.gcd c t then
        (if (c / Nat.gcd c t / 3) % 4 = 1 then (-1 : ℂ) else
          if (c / Nat.gcd c t / 3) % 4 = 3 then 1 else 0) *
        (if (t / Nat.gcd c t) % 3 = 0 then (0 : ℂ) else
          if (t / Nat.gcd c t) % 3 = 1 then 1 else -1) * (-2 * I / (4 : ℂ) ^ m) else 0) := by
  rw [constantTermAt_paperEis_chi12_pair rfl m t hm heven chiNeg4 chiNeg3 htuv
    (fun _ ↦ Or.inr chiNeg3_ne_one) chiNeg3_isPrimitive chiNeg3_isQuadratic (fun n ↦ by
      rw [chiNeg3_isQuadratic.inv, chi12_isQuadratic.inv, mul_comm, ← chi12_intCast_eq n]) c,
    chiNeg4_neg_nat, chiNeg3_nat, gaussSum_chiNeg3]
  congr 1; by_cases h3 : 3 ∣ c / Nat.gcd c t
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h3 hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h3 hn)]
    congr 1; rw [show (4 : ℂ) ^ m = (4 : ℂ) ^ (m - 1) * 4 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp [pow_ne_zero (m - 1) (by norm_num : (4 : ℂ) ≠ 0), sqrt_three_ne_zeroC]
    rw [sqrt_three_sqC, I_sq]; ring
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h3), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h3)]


private lemma exists_cuspForm_of_sub_mem {N : ℕ} {w : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    {f E : ModularForm ((Gamma1 N).map (mapGL ℝ)) w} (hf : f ∈ TauCeti.modFormCharSpace w χ)
    (hE : E ∈ TauCeti.modFormCharSpace w χ)
    (hcusp : f - E ∈ ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) w) :
    ∃ C ∈ TauCeti.cuspFormCharSpace w χ,
      f = E + (C : ModularForm ((Gamma1 N).map (mapGL ℝ)) w) := by
  obtain ⟨C, hC⟩ := (TauCeti.mem_range_cuspToModFormCharSpace_iff w χ
    ⟨f - E, Submodule.sub_mem _ hf hE⟩).mpr hcusp
  refine ⟨C.1, C.2, ?_⟩
  have hval : ((C : CuspForm ((Gamma1 N).map (mapGL ℝ)) w) :
      ModularForm ((Gamma1 N).map (mapGL ℝ)) w) = f - E := by
    simpa [TauCeti.coe_cuspToModFormCharSpace] using congrArg Subtype.val hC
  rw [hval, add_sub_cancel]



private lemma two_pow_sub_one_ne_zeroC {k : ℕ} (hk : 0 < k) : (2 : ℂ) ^ k - 1 ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (Nat.one_lt_pow hk.ne' (by decide : 1 < 2)).ne')
private lemma three_pow_sub_one_ne_zeroC {k : ℕ} (hk : 0 < k) : (3 : ℂ) ^ k - 1 ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (Nat.one_lt_pow hk.ne' (by decide : 1 < 3)).ne')
private lemma two_pow_add_one_ne_zeroC (k : ℕ) : (2 : ℂ) ^ k + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero (2 ^ k)

/-! ### Cusp Constant-Term Verification & Propositions 4.1–4.4 (`thchi1`–`thchi12`) -/

private noncomputable abbrev ct1 {N : ℕ} [NeZero N] {w : ℤ} (c : ℕ)
    (E : ModularForm ((Gamma1 N).map (mapGL ℝ)) w) : ℂ :=
  ModularForm.constantTermAt (cuspMat1 c) E

private lemma ct_paperEis_eq_cuspMat1 {N u v w : ℕ} [NeZero N] [NeZero u] [NeZero v] [NeZero w]
    (hw : u * v = w) (m t : ℕ) (hm : 2 ≤ m) (ε : DirichletCharacter ℂ u)
    (ψ : DirichletCharacter ℂ v) (htuv : t * (u * v) ∣ N) (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1)
    {χ : DirichletCharacter ℂ w} (hχ : χ.IsPrimitive) (hχ_par : χ (-1) = (-1 : ℂ) ^ m)
    (hψ : ψ.IsPrimitive) (hmul : ∀ n : ℤ, ε (n : ZMod u) * ψ⁻¹ (n : ZMod v) = χ⁻¹ (n : ZMod w))
    {γ : SL(2, ℤ)} {c : ℕ} (hc : γ 1 0 = (c : ℤ))
    (ha : (v : ℤ) ∣ (c : ℤ) / Int.gcd (c : ℤ) t → (γ 0 0 : ZMod v) = 1) :
    ModularForm.constantTermAt γ (paperEis m t hm ε ψ htuv (χ.generalizedBernoulli m)) =
      ct1 c (paperEis m t hm ε ψ htuv (χ.generalizedBernoulli m)) := by
  rw [constantTermAt_paperEis hw m t hm ε ψ htuv h2 hχ hχ_par hψ hmul γ,
    ct1, constantTermAt_paperEis hw m t hm ε ψ htuv h2 hχ hχ_par hψ hmul (cuspMat1 c),
    cuspMat1_one_zero, cuspMat1_zero_zero, hc, mul_one]
  split_ifs with hdvd
  · rw [mul_comm (t : ℤ) (γ 0 0), Int.mul_ediv_assoc _ (Int.gcd_dvd_right (c : ℤ) t),
      Int.cast_mul, ha hdvd, one_mul]
  · rfl
private lemma ct_eq_l {N v : ℕ} [NeZero N] [NeZero v] (m t : ℕ) (hm : 2 ≤ m)
    (ψ : DirichletCharacter ℂ v) (ht : t * (1 * v) ∣ N) (h2 : m = 2 → chi1 ≠ 1 ∨ ψ ≠ 1)
    (hψ : ψ.IsPrimitive) (hpar : ψ (-1) = (-1 : ℂ) ^ m) {γ : SL(2, ℤ)} {c : ℕ}
    (hc : γ 1 0 = (c : ℤ)) (ha : (v : ℤ) ∣ (c : ℤ) / Int.gcd (c : ℤ) t → (γ 0 0 : ZMod v) = 1) :
    ModularForm.constantTermAt γ (paperEis m t hm chi1 ψ ht (ψ.generalizedBernoulli m)) =
      ct1 c (paperEis m t hm chi1 ψ ht (ψ.generalizedBernoulli m)) :=
  ct_paperEis_eq_cuspMat1 (one_mul v) m t hm chi1 ψ ht h2 hψ hpar hψ
    (fun _ ↦ by rw [chi1_apply, one_mul]) hc ha
private lemma ct_eq_r {N u : ℕ} [NeZero N] [NeZero u] (m t : ℕ) (hm : 2 ≤ m)
    (ε : DirichletCharacter ℂ u) (ht : t * (u * 1) ∣ N) (h2 : m = 2 → ε ≠ 1 ∨ chi1 ≠ 1)
    (hε : ε.IsPrimitive) (hεq : ε.IsQuadratic) (hpar : ε (-1) = (-1 : ℂ) ^ m) {γ : SL(2, ℤ)}
    {c : ℕ} (hc : γ 1 0 = (c : ℤ)) :
    ModularForm.constantTermAt γ (paperEis m t hm ε chi1 ht (ε.generalizedBernoulli m)) =
      ct1 c (paperEis m t hm ε chi1 ht (ε.generalizedBernoulli m)) :=
  ct_paperEis_eq_cuspMat1 (mul_one u) m t hm ε chi1 ht h2 hε hpar chi1_isPrimitive
    (fun _ ↦ by rw [show chi1⁻¹ = chi1 by rw [chi1_eq_one, inv_one], chi1_apply, mul_one,
      hεq.inv]) hc (fun _ ↦ Subsingleton.elim _ _)

private lemma ct_psi8Eis_eq_cuspMat1 (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    {γ : SL(2, ℤ)} {c : ℕ} (hc : γ 1 0 = (c : ℤ))
    (hcase : (c = 4 ∧ γ 0 0 = 3) ∨ (c = 12 ∧ γ 0 0 = 7)) :
    ModularForm.constantTermAt γ (psi8Eis a b hab4 hab) = ct1 c (psi8Eis a b hab4 hab) := by
  have h3ok (t : ℕ) (h : (3 : ℤ) ∣ (c : ℤ) / Int.gcd (c : ℤ) t) : (γ 0 0 : ZMod 3) = 1 := by
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, h0⟩
    · exact absurd (h.trans (Int.ediv_dvd_of_dvd (Int.gcd_dvd_left 4 t))) (by decide)
    · rw [h0]; decide
  rw [psi8Eis_def]; split_ifs with ha h4 h4
  · by_cases h8 : 8 ≤ a + b
    · have hct (t) (ht : t * (1 * 1) ∣ 48) := ct_eq_l (2 * ((a + b) / 4)) t (by omega) chi1 ht
        (by omega) chi1_isPrimitive (by rw [chi1_apply, (even_two_mul _).neg_one_pow]) hc
        (fun _ ↦ Subsingleton.elim _ _)
      simp only [psi8Eis1_def, dite_eq_left h8, psi8Eis1_ge4_def, constantTermAt_mcast, map_add,
        map_smul, smul_eq_mul, ct1] at *
      rw [hct 4 _, hct 12 _, hct 8 _, hct 24 _, hct 16 _, hct 48 _]
    · simp only [psi8Eis1_def, dite_eq_right h8, psi8Eis1_wt2_def, constantTermAt_mcast, map_add,
        map_smul, smul_eq_mul, constantTermAt_correctedE2At, cuspMat1_one_zero, hc, ct1]
  · have hm : 2 ≤ 2 * ((a + b - 2) / 4) + 1 := by have := odd_weight_ge_three hab4 hab h4; omega
    have h4n : ∀ t ∈ ([2, 4, 6, 12] : List ℕ), ¬ (4 : ℤ) ∣ (c : ℤ) / Int.gcd (c : ℤ) t := by
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hL (t) (ht : t * (1 * 4) ∣ 48) (htL : t ∈ ([2, 4, 6, 12] : List ℕ)) :=
      ct_eq_l _ t hm chiNeg4 ht (by omega) chiNeg4_isPrimitive
        (by rw [chiNeg4_neg_one, (by exact ⟨_, rfl⟩ : Odd _).neg_one_pow]) hc (absurd · (h4n t htL))
    have hR (t) (ht : t * (4 * 1) ∣ 48) := ct_eq_r _ t hm chiNeg4 ht (by omega)
      chiNeg4_isPrimitive chiNeg4_isQuadratic
      (by rw [chiNeg4_neg_one, (by exact ⟨_, rfl⟩ : Odd _).neg_one_pow]) hc
    simp only [psi8Eis4_def, constantTermAt_mcast, map_add, map_sub, map_smul, smul_eq_mul, ct1]
    rw [hL 2 _ (by decide), hL 4 _ (by decide), hL 6 _ (by decide), hL 12 _ (by decide),
      hR 2 _, hR 4 _, hR 6 _, hR 12 _]
  · have hm : 2 ≤ 2 * ((a + b) / 4) := even_weight_ge_two hab4 h4
    have h12n : ∀ t ∈ ([2, 4] : List ℕ), ¬ (12 : ℤ) ∣ (c : ℤ) / Int.gcd (c : ℤ) t := by
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have h4n : ∀ t ∈ ([2, 4] : List ℕ), ¬ (4 : ℤ) ∣ (c : ℤ) / Int.gcd (c : ℤ) t := by
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hc12 : chi12 (-1) = (-1 : ℂ) ^ (2 * ((a + b) / 4)) := by
      rw [chi12_neg_one, (even_two_mul _).neg_one_pow]
    have h1 (t) (ht : t * (1 * 12) ∣ 48) (htL : t ∈ ([2, 4] : List ℕ)) :=
      ct_eq_l _ t hm chi12 ht (fun _ ↦ Or.inr chi12_ne_one) chi12_isPrimitive hc12 hc
        (absurd · (h12n t htL))
    have h34 (t) (ht : t * (3 * 4) ∣ 48) (htL : t ∈ ([2, 4] : List ℕ)) :=
      ct_paperEis_eq_cuspMat1 (rfl : 3 * 4 = 12) _ t hm chiNeg3 chiNeg4 ht
        (fun _ ↦ Or.inl chiNeg3_ne_one) chi12_isPrimitive hc12 chiNeg4_isPrimitive
        (fun n ↦ by rw [chiNeg4_isQuadratic.inv, chi12_isQuadratic.inv, ← chi12_intCast_eq n]) hc
        (absurd · (h4n t htL))
    have h43 (t) (ht : t * (4 * 3) ∣ 48) :=
      ct_paperEis_eq_cuspMat1 (rfl : 4 * 3 = 12) _ t hm chiNeg4 chiNeg3 ht
        (fun _ ↦ Or.inr chiNeg3_ne_one) chi12_isPrimitive hc12 chiNeg3_isPrimitive
        (fun n ↦ by rw [chiNeg3_isQuadratic.inv, chi12_isQuadratic.inv, mul_comm,
          ← chi12_intCast_eq n]) hc (h3ok t)
    have h12 (t) (ht : t * (12 * 1) ∣ 48) := ct_eq_r _ t hm chi12 ht
      (fun _ ↦ Or.inl chi12_ne_one) chi12_isPrimitive chi12_isQuadratic hc12 hc
    simp only [psi8Eis12_def, constantTermAt_mcast, map_add, map_sub, map_smul, smul_eq_mul, ct1]
    rw [h1 2 _ (by decide), h1 4 _ (by decide), h34 2 _ (by decide), h34 4 _ (by decide),
      h43 2 _, h43 4 _, h12 2 _, h12 4 _]
  · have hm : 2 ≤ 2 * ((a + b - 2) / 4) + 1 := by have := odd_weight_ge_three hab4 hab h4; omega
    have hL (t) (ht : t * (1 * 3) ∣ 48) := ct_eq_l _ t hm chiNeg3 ht (by omega) chiNeg3_isPrimitive
      (by rw [chiNeg3_neg_one, (by exact ⟨_, rfl⟩ : Odd _).neg_one_pow]) hc (h3ok t)
    have hR (t) (ht : t * (3 * 1) ∣ 48) := ct_eq_r _ t hm chiNeg3 ht (by omega)
      chiNeg3_isPrimitive chiNeg3_isQuadratic
      (by rw [chiNeg3_neg_one, (by exact ⟨_, rfl⟩ : Odd _).neg_one_pow]) hc
    simp only [psi8Eis3_def, constantTermAt_mcast, map_add, map_sub, map_smul, smul_eq_mul, ct1]
    rw [hL 4 _, hL 8 _, hL 16 _, hR 4 _, hR 8 _, hR 16 _]

private lemma mem_cusp_R48 (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (hc : ∀ c ∈ ([1, 2, 3, 4, 6, 8, 12, 16, 24, 48] : List ℕ),
      ct1 c (psi8ModForm a b hab - psi8Eis a b hab4 hab) = 0) :
    psi8ModForm a b hab - psi8Eis a b hab4 hab ∈
      ModularForm.cuspFormSubmodule ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) := by
  refine (mem_cuspFormSubmodule_of_cuspsR48 (Submodule.sub_mem _
    (psi8ModForm_mem_modFormCharSpace a b hab) (psi8Eis_mem_modFormCharSpace a b hab4 hab))).mpr ?_
  rw [cuspsR48_def]; simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro γ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals first
    | (rw [map_sub, constantTermAt_psi8ModForm_three_four, ← constantTermAt_psi8ModForm_one_four,
        ct_psi8Eis_eq_cuspMat1 a b hab4 hab cuspMat_3_4_one_zero
          (Or.inl ⟨rfl, cuspMat_3_4_zero_zero⟩), ct1, ← map_sub]; exact hc 4 (by decide))
    | (rw [map_sub, constantTermAt_psi8ModForm_seven_twelve,
        ← constantTermAt_psi8ModForm_one_twelve, ct_psi8Eis_eq_cuspMat1 a b hab4 hab
          cuspMat_7_12_one_zero (Or.inr ⟨rfl, cuspMat_7_12_zero_zero⟩), ct1, ← map_sub]
       exact hc 12 (by decide))
    | exact hc _ (by decide)

private lemma mem_cusp_R12 (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (hc : ∀ c ∈ ([1, 2, 3, 4, 6, 12] : List ℕ),
      ct1 c (phiModForm a b hab - phiEis a b hab4 hab) = 0) :
    phiModForm a b hab - phiEis a b hab4 hab ∈
      ModularForm.cuspFormSubmodule ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) := by
  refine (mem_cuspFormSubmodule_of_cuspsR12 (Submodule.sub_mem _
    (phiModForm_mem_modFormCharSpace a b hab) (phiEis_mem_modFormCharSpace a b hab4 hab))).mpr ?_
  rw [cuspsR12_def]; simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro γ (rfl|rfl|rfl|rfl|rfl|rfl) <;> exact hc _ (by decide)

private lemma ct_psi8Eis1 (a b : ℕ) (hab4 : 4 ≤ a + b) (ha : Even a) (h4 : 4 ∣ a + b) (c : ℕ) :
    ct1 c (psi8Eis1 a b hab4 h4) = let k := (a + b) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4)
      let t : ℂ := (-3 : ℂ) ^ (a / 2); let den : ℂ := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)
      let g d : ℂ := ((Nat.gcd c d : ℂ) / d) ^ (2 * k)
      ((s - 1) / (2 ^ (4 * k) * den)) * ((t - 1) * g 4 + (3 ^ (2 * k) - t) * g 12) +
      ((2 ^ (2 * k) + 1 - s) / (2 ^ (4 * k) * den)) * ((t - 1) * g 8 + (3 ^ (2 * k) - t) * g 24) +
      (-(2 ^ (2 * k)) / (2 ^ (4 * k) * den)) * ((t - 1) * g 16 + (3 ^ (2 * k) - t) * g 48) := by
  by_cases h8 : 8 ≤ a + b
  · have hk2 : 2 ≤ (a + b) / 4 := by omega
    rw [ct1, psi8Eis1_def, dite_eq_left h8, psi8Eis1_ge4_def, constantTermAt_mcast]
    simp only [map_add, map_smul, smul_eq_mul, constantTermAt_paperEis_chi1 hk2]
  · have hdiv : (a + b) / 4 = 1 := by omega
    rw [ct1, psi8Eis1_def, dite_eq_right h8, psi8Eis1_wt2_def, constantTermAt_mcast]
    obtain ⟨h0, -, -, -⟩ := wt2_annihilate a b ha (by omega)
    simp only [map_add, map_smul, smul_eq_mul, constantTermAt_correctedE2At, cuspMat1_one_zero,
      Int.gcd_natCast_natCast, hdiv, mul_one, div_pow]; norm_num; linear_combination -h0
private lemma ct_phiEis1 (a b : ℕ) (hab4 : 4 ≤ a + b) (ha : Even a) (h4 : 4 ∣ a + b) (c : ℕ) :
    ct1 c (phiEis1 a b hab4 h4) = let k := (a + b) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4)
      let t : ℂ := (-3 : ℂ) ^ (a / 2); let den : ℂ := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)
      let g d : ℂ := ((Nat.gcd c d : ℂ) / d) ^ (2 * k)
      (s / den) * ((t - 1) * g 1 + (3 ^ (2 * k) - t) * g 3) +
      (-(1 + s) / den) * ((t - 1) * g 2 + (3 ^ (2 * k) - t) * g 6) +
      (2 ^ (2 * k) / den) * ((t - 1) * g 4 + (3 ^ (2 * k) - t) * g 12) := by
  by_cases h8 : 8 ≤ a + b
  · have hk2 : 2 ≤ (a + b) / 4 := by omega
    rw [ct1, phiEis1_def, dite_eq_left h8, phiEis1_ge4_def, constantTermAt_mcast]
    simp only [map_add, map_smul, smul_eq_mul, constantTermAt_paperEis_chi1 hk2]
  · have hdiv : (a + b) / 4 = 1 := by omega
    rw [ct1, phiEis1_def, dite_eq_right h8, phiEis1_wt2_def, constantTermAt_mcast]
    obtain ⟨-, -, h2, -⟩ := wt2_annihilate a b ha (by omega)
    simp only [map_add, map_smul, smul_eq_mul, constantTermAt_correctedE2At, cuspMat1_one_zero,
      Int.gcd_natCast_natCast, hdiv, mul_one, div_pow]; norm_num; linear_combination -h2
private lemma ct_3_l {N k t} [NeZero N] {hk : 2 ≤ 2 * k + 1} {ht : t * (1 * 3) ∣ N} (c : ℕ) :
    ct1 c (paperEis (N := N) (2 * k + 1) t hk chi1 chiNeg3 ht
      (chiNeg3.generalizedBernoulli (2 * k + 1))) = ((Nat.gcd c t : ℂ) / t) ^ (2 * k + 1) *
        (if 3 ∣ c / Nat.gcd c t then (if (t / Nat.gcd c t) % 3 = 0 then (0 : ℂ) else
          if (t / Nat.gcd c t) % 3 = 1 then 1 else -1) else 0) := by
  rw [ct1, constantTermAt_paperEis_left_one _ t hk chiNeg3 ht (by omega) chiNeg3_isPrimitive
    (by rw [chiNeg3_neg_one, (by exact ⟨k, rfl⟩ : Odd (2 * k + 1)).neg_one_pow])
    chiNeg3_isQuadratic c, chiNeg3_nat]
private lemma ct_3_r {N k t} [NeZero N] {hk : 2 ≤ 2 * k + 1} {ht : t * (3 * 1) ∣ N} (c : ℕ) :
    ct1 c (paperEis (N := N) (2 * k + 1) t hk chiNeg3 chi1 ht
      (chiNeg3.generalizedBernoulli (2 * k + 1))) = ((Nat.gcd c t : ℂ) / t) ^ (2 * k + 1) *
        (if (c / Nat.gcd c t) % 3 = 0 then (0 : ℂ) else
          if (c / Nat.gcd c t) % 3 = 1 then -1 else 1) * (I * Real.sqrt 3 / 3 ^ (2 * k + 1)) := by
  rw [ct1, constantTermAt_paperEis_right_one _ t hk chiNeg3 ht (by omega) chiNeg3_isPrimitive
    (by rw [chiNeg3_neg_one, (by exact ⟨k, rfl⟩ : Odd (2 * k + 1)).neg_one_pow])
    chiNeg3_isQuadratic c, chiNeg3_neg_nat, gaussSum_chiNeg3,
    (by exact ⟨k, rfl⟩ : Odd (2 * k + 1)).neg_one_pow, Nat.add_sub_cancel]
  congr 1; field_simp [pow_ne_zero (2 * k) (by norm_num : (3 : ℂ) ≠ 0), I_ne_zero,
    sqrt_three_ne_zeroC]; rw [pow_succ, sqrt_three_sqC, I_sq]; ring
private lemma ct_4_l {N k t} [NeZero N] {hk : 2 ≤ 2 * k + 1} {ht : t * (1 * 4) ∣ N} (c : ℕ) :
    ct1 c (paperEis (N := N) (2 * k + 1) t hk chi1 chiNeg4 ht
      (chiNeg4.generalizedBernoulli (2 * k + 1))) = ((Nat.gcd c t : ℂ) / t) ^ (2 * k + 1) *
        (if 4 ∣ c / Nat.gcd c t then (if (t / Nat.gcd c t) % 4 = 1 then (1 : ℂ) else
          if (t / Nat.gcd c t) % 4 = 3 then -1 else 0) else 0) := by
  rw [ct1, constantTermAt_paperEis_left_one _ t hk chiNeg4 ht (by omega) chiNeg4_isPrimitive
    (by rw [chiNeg4_neg_one, (by exact ⟨k, rfl⟩ : Odd (2 * k + 1)).neg_one_pow])
    chiNeg4_isQuadratic c, chiNeg4_nat]
private lemma ct_4_r {N k t} [NeZero N] {hk : 2 ≤ 2 * k + 1} {ht : t * (4 * 1) ∣ N} (c : ℕ) :
    ct1 c (paperEis (N := N) (2 * k + 1) t hk chiNeg4 chi1 ht
      (chiNeg4.generalizedBernoulli (2 * k + 1))) = ((Nat.gcd c t : ℂ) / t) ^ (2 * k + 1) *
        (if (c / Nat.gcd c t) % 4 = 1 then (-1 : ℂ) else
          if (c / Nat.gcd c t) % 4 = 3 then 1 else 0) * (2 * I / 4 ^ (2 * k + 1)) := by
  rw [ct1, constantTermAt_paperEis_right_one _ t hk chiNeg4 ht (by omega) chiNeg4_isPrimitive
    (by rw [chiNeg4_neg_one, (by exact ⟨k, rfl⟩ : Odd (2 * k + 1)).neg_one_pow])
    chiNeg4_isQuadratic c, chiNeg4_neg_nat, gaussSum_chiNeg4,
    (by exact ⟨k, rfl⟩ : Odd (2 * k + 1)).neg_one_pow, Nat.add_sub_cancel]
  congr 1; field_simp [pow_ne_zero (2 * k) (by norm_num : (4 : ℂ) ≠ 0), I_ne_zero]
  rw [pow_succ, I_sq]; ring
private lemma ct_12_1 {N k t} [NeZero N] {hk : 2 ≤ 2 * k} {ht : t * (1 * 12) ∣ N} (c : ℕ) :
    ct1 c (paperEis (N := N) (2 * k) t hk chi1 chi12 ht (chi12.generalizedBernoulli (2 * k))) =
      ((Nat.gcd c t : ℂ) / t) ^ (2 * k) * (if 12 ∣ c / Nat.gcd c t then
        (if (t / Nat.gcd c t) % 3 = 0 then (0 : ℂ) else
          if (t / Nat.gcd c t) % 3 = 1 then 1 else -1) *
        (if (t / Nat.gcd c t) % 4 = 1 then (1 : ℂ) else
          if (t / Nat.gcd c t) % 4 = 3 then -1 else 0) else 0) := by
  rw [ct1, constantTermAt_paperEis_left_one _ t hk chi12 ht (fun _ ↦ Or.inr chi12_ne_one)
    chi12_isPrimitive (by rw [chi12_neg_one, (even_two_mul k).neg_one_pow]) chi12_isQuadratic c,
    chi12_nat_eq, chiNeg3_nat, chiNeg4_nat]
private lemma ct_12_121 {N k t} [NeZero N] {hk : 2 ≤ 2 * k} {ht : t * (12 * 1) ∣ N} (c : ℕ) :
    ct1 c (paperEis (N := N) (2 * k) t hk chi12 chi1 ht (chi12.generalizedBernoulli (2 * k))) =
      ((Nat.gcd c t : ℂ) / t) ^ (2 * k) *
        ((if (c / Nat.gcd c t) % 3 = 0 then (0 : ℂ) else if (c / Nat.gcd c t) % 3 = 1 then -1 else
          1) * (if (c / Nat.gcd c t) % 4 = 1 then (-1 : ℂ) else if (c / Nat.gcd c t) % 4 = 3 then
            1 else 0)) * (2 * Real.sqrt 3 / 12 ^ (2 * k)) := by
  rw [ct1, constantTermAt_paperEis_right_one _ t hk chi12 ht (fun _ ↦ Or.inl chi12_ne_one)
    chi12_isPrimitive (by rw [chi12_neg_one, (even_two_mul k).neg_one_pow])
    chi12_isQuadratic c, chi12_neg_nat_eq, chiNeg3_neg_nat, chiNeg4_neg_nat, gaussSum_chi12,
    (even_two_mul k).neg_one_pow]
  have h12 : (12 : ℂ) ^ (2 * k) = (12 : ℂ) ^ (2 * k - 1) * 12 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  congr 1; field_simp [pow_ne_zero (2 * k - 1) (by norm_num : (12 : ℂ) ≠ 0), sqrt_three_ne_zeroC]
  rw [h12, sqrt_three_sqC]; ring

private lemma p20 (n : ℕ) : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
private lemma p30 (n : ℕ) : (3 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
private lemma neg_one_pow_mul_two (n : ℕ) : (-1 : ℂ) ^ (n * 2) = 1 := by
  rw [mul_comm, pow_mul, neg_one_sq, one_pow]
private lemma neg_one_pow_mul_three (n : ℕ) : (-1 : ℂ) ^ (n * 3) = (-1 : ℂ) ^ n := by
  rw [mul_comm, pow_mul, show (-1 : ℂ) ^ 3 = -1 by norm_num]
private lemma neg_one_pow_two_mul (n : ℕ) : (-1 : ℂ) ^ (2 * n) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]
private lemma inv_sqrt3_eq : (1 / (Real.sqrt 3 : ℂ)) = (Real.sqrt 3 : ℂ) / 3 := by
  field_simp [sqrt_three_ne_zeroC]; rw [sqrt_three_sqC]
private lemma inv_I_sqrt3_eq : (1 / (I * Real.sqrt 3 : ℂ)) = (-I * Real.sqrt 3) / 3 := by
  field_simp [sqrt_three_ne_zeroC, I_ne_zero]; rw [sqrt_three_sqC, I_sq]; ring
private lemma inv_sqrt3_pow2 (v : ℕ) : (1 / (Real.sqrt 3 : ℂ)) ^ (2 * v) = 1 / (3 : ℂ) ^ v := by
  rw [pow_mul, div_pow, one_pow, sqrt_three_sqC, div_pow, one_pow]
private lemma inv_I_sqrt3_pow2 (v : ℕ) :
    (1 / (I * Real.sqrt 3 : ℂ)) ^ (2 * v) = (-1 : ℂ) ^ v / (3 : ℂ) ^ v := by
  rw [pow_mul, div_pow, one_pow, mul_pow, I_sq, sqrt_three_sqC,
    show (1 : ℂ) / (-1 * 3) = (-1) / 3 by ring, div_pow]
private lemma I_pow_two_mul (n : ℕ) : (I : ℂ) ^ (2 * n) = (-1 : ℂ) ^ n := by rw [pow_mul, I_sq]
private lemma neg_I_pow_two_mul (n : ℕ) : (-I : ℂ) ^ (2 * n) = (-1 : ℂ) ^ n := by
  rw [pow_mul, neg_sq, I_sq]
private lemma neg_three_pow (u : ℕ) : (-3 : ℂ) ^ u = (-1 : ℂ) ^ u * (3 : ℂ) ^ u := by
  rw [show (-3 : ℂ) = -1 * 3 by ring, mul_pow]
private lemma neg_one_pow_eq_of_even_sum {u v k : ℕ} (h : u + v = 2 * k) :
    (-1 : ℂ) ^ u = (-1 : ℂ) ^ v := by
  have h1 : (-1 : ℂ) ^ u * (-1 : ℂ) ^ v = 1 := by rw [← pow_add, h, neg_one_pow_two_mul]
  have h2 : (-1 : ℂ) ^ v * (-1 : ℂ) ^ v = 1 := by rw [← pow_add, ← two_mul, neg_one_pow_two_mul]
  linear_combination (-1 : ℂ) ^ v * h1 - (-1 : ℂ) ^ u * h2
private lemma neg_one_pow_eq_neg_of_odd_sum {u v k : ℕ} (h : u + v = 2 * k + 1) :
    (-1 : ℂ) ^ u = -(-1 : ℂ) ^ v := by
  have h1 : (-1 : ℂ) ^ u * (-1 : ℂ) ^ v = -1 := by
    rw [← pow_add, h, pow_succ', neg_one_pow_two_mul, mul_one]
  have h2 : (-1 : ℂ) ^ v * (-1 : ℂ) ^ v = 1 := by rw [← pow_add, ← two_mul, neg_one_pow_two_mul]
  linear_combination (-1 : ℂ) ^ v * h1 - (-1 : ℂ) ^ u * h2
private lemma three_pow_div_of_sum {u v k : ℕ} (h : u + v = 2 * k) :
    (3 : ℂ) ^ v = (3 : ℂ) ^ (2 * k) / (3 : ℂ) ^ u :=
  eq_div_of_mul_eq (p30 u) (by rw [mul_comm, ← pow_add, h])
private lemma three_pow_div_of_sum_succ {u v k : ℕ} (h : u + v = 2 * k + 1) :
    (3 : ℂ) ^ v = 3 * (3 : ℂ) ^ (2 * k) / (3 : ℂ) ^ u :=
  eq_div_of_mul_eq (p30 u) (by rw [mul_comm, ← pow_add, h, pow_succ'])
private lemma two_three_pows_rw (k : ℕ) :
    ((4 : ℂ) ^ (2 * k) = ((2 : ℂ) ^ (2 * k)) ^ 2) ∧ ((8 : ℂ) ^ (2 * k) = ((2 : ℂ) ^ (2 * k)) ^ 3) ∧
    ((16 : ℂ) ^ (2 * k) = ((2 : ℂ) ^ (2 * k)) ^ 4) ∧
    ((6 : ℂ) ^ (2 * k) = (2 : ℂ) ^ (2 * k) * (3 : ℂ) ^ (2 * k)) ∧
    ((12 : ℂ) ^ (2 * k) = ((2 : ℂ) ^ (2 * k)) ^ 2 * (3 : ℂ) ^ (2 * k)) ∧
    ((24 : ℂ) ^ (2 * k) = ((2 : ℂ) ^ (2 * k)) ^ 3 * (3 : ℂ) ^ (2 * k)) ∧
    ((48 : ℂ) ^ (2 * k) = ((2 : ℂ) ^ (2 * k)) ^ 4 * (3 : ℂ) ^ (2 * k)) := by
  have p2 (r : ℕ) : ((2 : ℂ) ^ r) ^ (2 * k) = ((2 : ℂ) ^ (2 * k)) ^ r := by
    rw [← pow_mul, mul_comm, pow_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> [rw [show (4 : ℂ) = 2 ^ 2 by norm_num, p2];
    rw [show (8 : ℂ) = 2 ^ 3 by norm_num, p2]; rw [show (16 : ℂ) = 2 ^ 4 by norm_num, p2];
    rw [show (6 : ℂ) = 2 * 3 by norm_num, mul_pow];
    rw [show (12 : ℂ) = 2 ^ 2 * 3 by norm_num, mul_pow, p2];
    rw [show (24 : ℂ) = 2 ^ 3 * 3 by norm_num, mul_pow, p2];
    rw [show (48 : ℂ) = 2 ^ 4 * 3 by norm_num, mul_pow, p2]]
private lemma pow4_sub {x s : ℂ} (d : ℕ) (h4 : x ^ 4 = s / (2 : ℂ) ^ (2 * d)) (k : ℕ) :
    x ^ (4 * k) = s ^ k / ((2 : ℂ) ^ (2 * k)) ^ d ∧
      x ^ (4 * k + 2) = x ^ 2 * (s ^ k / ((2 : ℂ) ^ (2 * k)) ^ d) :=
  ⟨by rw [pow_mul, h4, div_pow, ← pow_mul, ← pow_mul, mul_right_comm 2 d k],
   by rw [pow_add, pow_mul, h4, div_pow, ← pow_mul, ← pow_mul, mul_right_comm 2 d k]; ring⟩
private lemma psi8_pows_aux (k : ℕ) :
    ((1 + I : ℂ) / 8) ^ 2 = I / 32 ∧ ((I - 1 : ℂ) / 8) ^ 2 = -I / 32 ∧
    ((1 + I : ℂ) / (4 * Real.sqrt 2)) ^ 2 = I / 16 ∧ ((I - 1 : ℂ) / 4) ^ 2 = -I / 8 ∧
    (I / 2 : ℂ) ^ 2 = -1 / 4 ∧ (-I / 2 : ℂ) ^ (2 * k) = (-1 : ℂ) ^ k / (2 : ℂ) ^ (2 * k) ∧
    (Real.sqrt 2 : ℂ) ^ (4 * k) = (2 : ℂ) ^ (2 * k) ∧
    (Real.sqrt 2 : ℂ) ^ (4 * k + 2) = 2 * (2 : ℂ) ^ (2 * k) := by
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hr2s : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hr24 : (Real.sqrt 2 : ℂ) ^ (4 * k) = (2 : ℂ) ^ (2 * k) := by
    rw [pow_mul, show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, hr2s,
      ← pow_mul, mul_comm 2 k]
  refine ⟨by ring_nf; rw [I_sq]; ring, by ring_nf; rw [I_sq]; ring,
    by field_simp [hr2]; rw [hr2s]; ring_nf; rw [I_sq]; ring,
    by ring_nf; rw [I_sq]; ring, by ring_nf; rw [I_sq]; ring,
    by rw [pow_mul, show (-I / 2 : ℂ) ^ 2 = -1 / 2 ^ 2 by ring_nf; rw [I_sq]; ring,
        div_pow, ← pow_mul, mul_comm 2 k], hr24, by rw [pow_add, hr24, hr2s, mul_comm]⟩

private lemma psi8_sub_ct_eq_zero {a b : ℕ} (hpos : 0 < a + b) (hab : Even (a + b))
    {E : ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2)}
    (h1 : ct1 1 E = (-1 : ℂ) ^ ((a + b) / 2) * ((1 + I) / 8) ^ (a + b) *
      (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h2 : ct1 2 E = (-1 : ℂ) ^ ((a + b) / 2) * ((1 + I) / (4 * Real.sqrt 2)) ^ (a + b) *
      (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h3 : ct1 3 E = (-1 : ℂ) ^ ((a + b) / 2) * (-I) ^ b * ((I - 1) / 8) ^ (a + b))
    (h4 : ct1 4 E = (-1 : ℂ) ^ ((a + 3 * b) / 2) * ((I - 1) / 4) ^ (a + b) *
      (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h6 : ct1 6 E = (-1 : ℂ) ^ ((a + 3 * b) / 2) * (Real.sqrt 2 : ℂ) ^ (a + b) * (-I) ^ b *
      ((I - 1) / 8) ^ (a + b))
    (h8 : ct1 8 E = (-1 : ℂ) ^ ((a + 3 * b) / 2) * I ^ a * (1 / (2 : ℂ)) ^ (a + b) *
      (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h12 : ct1 12 E = (-1 : ℂ) ^ ((a + b) / 2) * (-I) ^ a * ((I - 1) / 4) ^ (a + b))
    (h16 : ct1 16 E = 0) (h24 : ct1 24 E = (-1 : ℂ) ^ ((a + b) / 2) * (I / 2) ^ (a + b))
    (h48 : ct1 48 E = 0) :
    ∀ c ∈ ([1, 2, 3, 4, 6, 8, 12, 16, 24, 48] : List ℕ), ct1 c (psi8ModForm a b hab - E) = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp only [ct1] at *
  rintro c (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [map_sub, sub_eq_zero]
  · rw [constantTermAt_psi8ModForm_one_one, h1]
  · rw [constantTermAt_psi8ModForm_one_two, h2]
  · rw [constantTermAt_psi8ModForm_one_three, show ((I + 1 : ℂ) / 8) = (-I) * ((I - 1) / 8) by
      ring_nf; rw [I_sq]; ring, mul_pow, h3]; ring_nf
  · rw [constantTermAt_psi8ModForm_one_four, h4]
  · rw [constantTermAt_psi8ModForm_one_six, show ((I + 1 : ℂ) / 8) = (-I) * ((I - 1) / 8) by
      ring_nf; rw [I_sq]; ring, mul_pow, h6]; ring_nf
  · rw [constantTermAt_psi8ModForm_one_eight, show (1 / (2 * Real.sqrt 3 : ℂ)) =
      (1 / 2) * (1 / Real.sqrt 3) by ring, show (I / 2 : ℂ) = I * (1 / 2) by ring,
      mul_pow, mul_pow, h8, pow_add]; ring
  · rw [constantTermAt_psi8ModForm_one_twelve, show ((I + 1 : ℂ) / 4) = (-I) * ((I - 1) / 4) by
      ring_nf; rw [I_sq]; ring, mul_pow, h12]; ring_nf
  · rw [constantTermAt_psi8ModForm_one_sixteen hpos, h16]
  · rw [constantTermAt_psi8ModForm_one_twentyFour, h24]
  · rw [constantTermAt_psi8ModForm_one_fortyEight hpos, h48]

private lemma phi_sub_ct_eq_zero {a b : ℕ} (hpos : 0 < a + b) (hab : Even (a + b))
    {E : ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2)}
    (h1 : ct1 1 E = (-I / 2) ^ ((a + b) / 2) * (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h2 : ct1 2 E = 0) (h3 : ct1 3 E = I ^ a * (-I / 2) ^ ((a + b) / 2))
    (h4 : ct1 4 E = (1 / (I * Real.sqrt 3)) ^ b) (h6 : ct1 6 E = 0) (h12 : ct1 12 E = 1) :
    ∀ c ∈ ([1, 2, 3, 4, 6, 12] : List ℕ), ct1 c (phiModForm a b hab - E) = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp only [ct1] at *
  rintro c (rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [map_sub, sub_eq_zero]
  · rw [constantTermAt_phiModForm_one_one, h1]
  · rw [constantTermAt_phiModForm_one_two hpos, h2]
  · rw [constantTermAt_phiModForm_one_three, h3]
  · rw [constantTermAt_phiModForm_one_four, h4]
  · rw [constantTermAt_phiModForm_one_six hpos, h6]
  · rw [constantTermAt_phiModForm_one_twelve, h12]

private lemma psi8_pow4s (k : ℕ) :
    (((1 + I : ℂ) / 8) ^ (4 * k) = (-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 5 ∧
     ((1 + I : ℂ) / 8) ^ (4 * k + 2) = ((1 + I : ℂ) / 8) ^ 2 *
       ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 5)) ∧
    (((1 + I : ℂ) / (4 * Real.sqrt 2)) ^ (4 * k) = (-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 4 ∧
     ((1 + I : ℂ) / (4 * Real.sqrt 2)) ^ (4 * k + 2) = ((1 + I : ℂ) / (4 * Real.sqrt 2)) ^ 2 *
       ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 4)) ∧
    (((I - 1 : ℂ) / 8) ^ (4 * k) = (-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 5 ∧
     ((I - 1 : ℂ) / 8) ^ (4 * k + 2) = ((I - 1 : ℂ) / 8) ^ 2 *
       ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 5)) ∧
    (((I - 1 : ℂ) / 4) ^ (4 * k) = (-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 3 ∧
     ((I - 1 : ℂ) / 4) ^ (4 * k + 2) = ((I - 1 : ℂ) / 4) ^ 2 *
       ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 3)) ∧
    ((I / 2 : ℂ) ^ (4 * k) = (1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 2 ∧
     (I / 2 : ℂ) ^ (4 * k + 2) = (I / 2 : ℂ) ^ 2 * ((1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 2)) ∧
    ((1 / 2 : ℂ) ^ (4 * k) = (1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 2 ∧
     (1 / 2 : ℂ) ^ (4 * k + 2) = (1 / 2 : ℂ) ^ 2 * ((1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 2)) := by
  obtain ⟨s1, s2, s3, s4, s5, _, _, _⟩ := psi8_pows_aux k
  have f {x t : ℂ} (h : x ^ 2 = t) : x ^ 4 = t ^ 2 := by rw [← h]; ring
  refine ⟨pow4_sub 5 (by rw [f s1]; ring_nf; rw [I_sq]; norm_num) k,
    pow4_sub 4 (by rw [f s3]; ring_nf; rw [I_sq]; norm_num) k,
    pow4_sub 5 (by rw [f s2]; ring_nf; rw [I_sq]; norm_num) k,
    pow4_sub 3 (by rw [f s4]; ring_nf; rw [I_sq]; norm_num) k,
    pow4_sub 2 (by rw [f s5]; norm_num) k, pow4_sub 2 (by norm_num) k⟩

private lemma psi8_sub_ct_4k {a b k : ℕ} (hk : 0 < k) (hab : Even (a + b)) (h4k : a + b = 4 * k)
    {E : ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2)}
    (h1 : ct1 1 E = (-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 5 * (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h2 : ct1 2 E = (-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 4 * (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h3 : ct1 3 E = (-I) ^ b * ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 5))
    (h4 : ct1 4 E = (-1 : ℂ) ^ ((a + 3 * b) / 2) * ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 3) *
      (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h6 : ct1 6 E = (-1 : ℂ) ^ ((a + 3 * b) / 2) * (2 : ℂ) ^ (2 * k) * (-I) ^ b *
      ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 5))
    (h8 : ct1 8 E = (-1 : ℂ) ^ ((a + 3 * b) / 2) * I ^ a * (1 / ((2 : ℂ) ^ (2 * k)) ^ 2) *
      (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h12 : ct1 12 E = (-I) ^ a * ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 3))
    (h16 : ct1 16 E = 0) (h24 : ct1 24 E = 1 / ((2 : ℂ) ^ (2 * k)) ^ 2) (h48 : ct1 48 E = 0) :
    ∀ c ∈ ([1, 2, 3, 4, 6, 8, 12, 16, 24, 48] : List ℕ), ct1 c (psi8ModForm a b hab - E) = 0 := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := psi8_pow4s k
  have sr4 := (psi8_pows_aux k).2.2.2.2.2.2.1; have hhalf : (a + b) / 2 = 2 * k := by omega
  refine psi8_sub_ct_eq_zero (by omega) hab ?_ ?_ ?_ ?_ ?_ ?_ ?_ h16 ?_ h48
  · rw [hhalf, neg_one_pow_two_mul, one_mul, h4k, p1.1, h1]
  · rw [hhalf, neg_one_pow_two_mul, one_mul, h4k, p2.1, h2]
  · rw [hhalf, neg_one_pow_two_mul, one_mul, h4k, p3.1, h3]
  · rw [h4k, p4.1, h4]
  · rw [h4k, sr4, p3.1, h6]
  · rw [h4k, p6.1, one_pow, h8]
  · rw [hhalf, neg_one_pow_two_mul, one_mul, h4k, p4.1, h12]
  · rw [hhalf, neg_one_pow_two_mul, one_mul, h4k, p5.1, one_pow, h24]

private lemma psi8_sub_ct_4k2 {a b k : ℕ} (hab : Even (a + b)) (h4k : a + b = 4 * k + 2)
    {E : ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2)}
    (h1 : ct1 1 E = -(I / 32) * ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 5) *
      (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h2 : ct1 2 E = -(I / 16) * ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 4) *
      (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h3 : ct1 3 E = (-I) ^ b * (I / 32) * ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 5))
    (h4 : ct1 4 E = (-1 : ℂ) ^ ((a + 3 * b) / 2) *
      ((-I / 8) * ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 3)) * (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h6 : ct1 6 E = (-1 : ℂ) ^ ((a + 3 * b) / 2) * (2 * (2 : ℂ) ^ (2 * k)) * (-I) ^ b *
      ((-I / 32) * ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 5)))
    (h8 : ct1 8 E = (-1 : ℂ) ^ ((a + 3 * b) / 2) * I ^ a *
      (1 / 4 * (1 / ((2 : ℂ) ^ (2 * k)) ^ 2)) * (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h12 : ct1 12 E = (-I) ^ a * (I / 8) * ((-1 : ℂ) ^ k / ((2 : ℂ) ^ (2 * k)) ^ 3))
    (h16 : ct1 16 E = 0) (h24 : ct1 24 E = 1 / 4 * (1 / ((2 : ℂ) ^ (2 * k)) ^ 2))
    (h48 : ct1 48 E = 0) :
    ∀ c ∈ ([1, 2, 3, 4, 6, 8, 12, 16, 24, 48] : List ℕ), ct1 c (psi8ModForm a b hab - E) = 0 := by
  obtain ⟨s1, s2, s3, s4, s5, _, _, sr4⟩ := psi8_pows_aux k
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := psi8_pow4s k
  have hhalf : (-1 : ℂ) ^ ((a + b) / 2) = -1 := by
    rw [show (a + b) / 2 = 2 * k + 1 by omega, pow_succ', neg_one_pow_two_mul, mul_one]
  refine psi8_sub_ct_eq_zero (by omega) hab ?_ ?_ ?_ ?_ ?_ ?_ ?_ h16 ?_ h48
  · rw [hhalf, h4k, p1.2, s1, h1]; ring
  · rw [hhalf, h4k, p2.2, s3, h2]; ring
  · rw [hhalf, h4k, p3.2, s2, h3]; ring
  · rw [h4k, p4.2, s4, h4]
  · rw [h4k, sr4, p3.2, s2, h6]
  · rw [h4k, p6.2, one_pow, show (1 / 2 : ℂ) ^ 2 = 1 / 4 by norm_num, h8]
  · rw [hhalf, h4k, p4.2, s4, h12]; ring
  · rw [hhalf, h4k, p5.2, s5, one_pow, h24]; ring

private lemma phi_sub_ct_4k {a b k : ℕ} (hk : 0 < k) (hab : Even (a + b)) (h4k : a + b = 4 * k)
    {E : ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2)}
    (h1 : ct1 1 E = (-1 : ℂ) ^ k / (2 : ℂ) ^ (2 * k) * (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h2 : ct1 2 E = 0) (h3 : ct1 3 E = I ^ a * ((-1 : ℂ) ^ k / (2 : ℂ) ^ (2 * k)))
    (h4 : ct1 4 E = (1 / (I * Real.sqrt 3)) ^ b) (h6 : ct1 6 E = 0) (h12 : ct1 12 E = 1) :
    ∀ c ∈ ([1, 2, 3, 4, 6, 12] : List ℕ), ct1 c (phiModForm a b hab - E) = 0 := by
  have hp := (psi8_pows_aux k).2.2.2.2.2.1; have hhalf : (a + b) / 2 = 2 * k := by omega
  exact phi_sub_ct_eq_zero (by omega) hab (by rw [hhalf, hp, h1]) h2 (by rw [hhalf, hp, h3]) h4
    h6 h12

private lemma phi_sub_ct_4k2 {a b k : ℕ} (hab : Even (a + b)) (h4k : a + b = 4 * k + 2)
    {E : ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2)}
    (h1 : ct1 1 E = (-I / 2) * ((-1 : ℂ) ^ k / (2 : ℂ) ^ (2 * k)) * (1 / (Real.sqrt 3 : ℂ)) ^ b)
    (h2 : ct1 2 E = 0)
    (h3 : ct1 3 E = I ^ a * ((-I / 2) * ((-1 : ℂ) ^ k / (2 : ℂ) ^ (2 * k))))
    (h4 : ct1 4 E = (1 / (I * Real.sqrt 3)) ^ b) (h6 : ct1 6 E = 0) (h12 : ct1 12 E = 1) :
    ∀ c ∈ ([1, 2, 3, 4, 6, 12] : List ℕ), ct1 c (phiModForm a b hab - E) = 0 := by
  have hp : (-I / 2 : ℂ) ^ (2 * k + 1) = (-I / 2) * ((-1 : ℂ) ^ k / (2 : ℂ) ^ (2 * k)) := by
    rw [pow_succ', (psi8_pows_aux k).2.2.2.2.2.1]
  have hhalf : (a + b) / 2 = 2 * k + 1 := by omega
  exact phi_sub_ct_eq_zero (by omega) hab (by rw [hhalf, hp, h1]) h2 (by rw [hhalf, hp, h3]) h4
    h6 h12

private lemma ct_case1 {a b : ℕ} (hab4 : 4 ≤ a + b) (ha : Even a) (h4 : 4 ∣ a + b) :
    (∀ c ∈ ([1, 2, 3, 4, 6, 8, 12, 16, 24, 48] : List ℕ), ct1 c (psi8ModForm a b
      (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)) - psi8Eis1 a b hab4 h4) = 0) ∧
    (∀ c ∈ ([1, 2, 3, 4, 6, 12] : List ℕ), ct1 c (phiModForm a b
      (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)) - phiEis1 a b hab4 h4) = 0) := by
  have hab := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := (Nat.even_add.mp hab).mp ⟨u, rfl⟩
  obtain ⟨k, hk4⟩ := h4; have hk1 : 1 ≤ k := by omega
  have ⟨hk0, huv, h2, h3, h4'⟩ : (u + u + (v + v)) / 4 = k ∧ u + v = 2 * k ∧
      (u + u + 3 * (v + v)) / 2 = 2 * (k + v) ∧ (u + u + 3 * (v + v)) / 4 = k + v ∧
      (u + u) / 2 = u := by omega
  have hus := neg_one_pow_eq_of_even_sum huv; have h3v := three_pow_div_of_sum huv
  have hs : (-1 : ℂ) ^ (k + v) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ v := pow_add _ k v
  have h2k : (2 : ℂ) ^ (4 * k) = ((2 : ℂ) ^ (2 * k)) ^ 2 := by rw [← pow_mul]; congr 1; ring
  have ⟨hp4, hp8, hp16, hp6, hp12, hp24, hp48⟩ := two_three_pows_rw k
  constructor
  · refine psi8_sub_ct_4k hk1 hab hk4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · rw [ct_psi8Eis1 _ _ _ ⟨u, rfl⟩]; dsimp only
        repeat (first | rw [h2] | rw [h3] | rw [h4'] | rw [hk0] | rw [← two_mul u])
        repeat (first | rw [← two_mul v] | rw [inv_sqrt3_pow2] | rw [I_pow_two_mul])
        repeat (first | rw [neg_I_pow_two_mul] | rw [neg_one_pow_two_mul] | rw [neg_three_pow])
        repeat (first | rw [hus] | rw [hs] | rw [h2k])
        norm_num
        repeat (first | rw [div_pow] | rw [one_pow] | rw [hp4] | rw [hp8] | rw [hp16] | rw [hp6])
        repeat (first | rw [hp12] | rw [hp24] | rw [hp48] | rw [h3v])
        first
          | done
          | field_simp [two_pow_sub_one_ne_zeroC (by omega : 0 < 2 * k),
              three_pow_sub_one_ne_zeroC (by omega : 0 < 2 * k), p20 (2 * k), p30 u]
            first | done | (ring_nf; (repeat rw [neg_one_pow_mul_two]); first | done | ring)
  · refine phi_sub_ct_4k hk1 hab hk4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · rw [ct_phiEis1 _ _ _ ⟨u, rfl⟩]; dsimp only
        repeat (first | rw [h3] | rw [h4'] | rw [hk0] | rw [← two_mul u] | rw [← two_mul v])
        repeat (first | rw [inv_sqrt3_pow2] | rw [inv_I_sqrt3_pow2] | rw [I_pow_two_mul])
        repeat (first | rw [neg_three_pow] | rw [hus] | rw [hs])
        norm_num
        repeat (first | rw [div_pow] | rw [one_pow] | rw [hp4] | rw [hp6] | rw [hp12] | rw [h3v])
        first
          | done
          | field_simp [two_pow_sub_one_ne_zeroC (by omega : 0 < 2 * k),
              three_pow_sub_one_ne_zeroC (by omega : 0 < 2 * k), p20 (2 * k), p30 u]
            first | done | (ring_nf; (repeat rw [neg_one_pow_mul_two]); first | done | ring)

private lemma ct_case3 {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (ha : Odd a)
    (h4 : ¬ 4 ∣ a + b) :
    (∀ c ∈ ([1, 2, 3, 4, 6, 8, 12, 16, 24, 48] : List ℕ),
      ct1 c (psi8ModForm a b hab - psi8Eis3 a b hab4 hab h4) = 0) ∧
    (∀ c ∈ ([1, 2, 3, 4, 6, 12] : List ℕ),
      ct1 c (phiModForm a b hab - phiEis3 a b hab4 hab h4) = 0) := by
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := Nat.not_even_iff_odd.mp fun h ↦
    (Nat.not_even_iff_odd.mpr ⟨u, rfl⟩) ((Nat.even_add.mp hab).mpr h)
  obtain ⟨k, hk4⟩ : ∃ k, 2 * u + 1 + (2 * v + 1) = 4 * k + 2 :=
    ⟨(2 * u + 1 + (2 * v + 1) - 2) / 4, by
      rcases Nat.even_or_odd (u + v) with ⟨m, _⟩ | ⟨m, _⟩; · omega
      · exact False.elim (h4 ⟨m + 1, by omega⟩)⟩
  have ⟨hk0, huv, h2, h3, h4'⟩ : (2 * u + 1 + (2 * v + 1) - 2) / 4 = k ∧ u + v = 2 * k ∧
      (2 * u + 1 + 3 * (2 * v + 1)) / 2 = 2 * (k + v + 1) ∧
      (2 * u + 1 + 3 * (2 * v + 1)) / 4 = k + v + 1 ∧ (2 * u + 1 - 1) / 2 = u := by omega
  have hus := neg_one_pow_eq_of_even_sum huv; have h3v := three_pow_div_of_sum huv
  have hs : (-1 : ℂ) ^ (k + v + 1) = -((-1 : ℂ) ^ k * (-1 : ℂ) ^ v) := by
    rw [pow_succ, pow_add]; ring
  have h2k : (2 : ℂ) ^ (4 * k + 2) = 4 * ((2 : ℂ) ^ (2 * k)) ^ 2 := by
    rw [pow_add, ← pow_mul]; norm_num; ring
  have hden3 : 2 * (2 : ℂ) ^ (2 * k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * 2 ^ (2 * k))
  have hden3' : (2 : ℂ) ^ (2 * k) * 2 + 1 ≠ 0 := by rw [mul_comm]; exact hden3
  have ⟨hp4, hp8, hp16, _, _, _, _⟩ := two_three_pows_rw k
  constructor
  · refine psi8_sub_ct_4k2 hab hk4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · rw [ct1, psi8Eis3_def, constantTermAt_mcast]
        simp only [map_add, map_sub, map_smul, smul_eq_mul, ct_3_l, ct_3_r]
        repeat (first | rw [h2] | rw [h3] | rw [h4'] | rw [hk0] | rw [pow_succ' _ (2 * u)])
        repeat (first | rw [pow_succ' _ (2 * v)] | rw [pow_succ' _ (2 * k)] | rw [inv_sqrt3_pow2])
        repeat (first | rw [inv_sqrt3_eq] | rw [I_pow_two_mul] | rw [neg_I_pow_two_mul])
        repeat (first | rw [neg_one_pow_two_mul] | rw [neg_three_pow] | rw [hus] | rw [hs])
        rw [h2k]; norm_num
        repeat (first | rw [div_pow] | rw [one_pow] | rw [hp4] | rw [hp8] | rw [hp16] | rw [h3v])
        first
          | done
          | field_simp [hden3, hden3', two_pow_add_one_ne_zeroC (2 * k),
              two_pow_add_one_ne_zeroC (2 * k + 1), p20 (2 * k), p30 u, p30 (2 * k),
              sqrt_three_ne_zeroC]
            first
              | done
              | ring_nf
                (repeat (first | rw [I_sq] | rw [neg_one_pow_mul_two] | rw [neg_one_pow_mul_three]))
                first | done | ring
  · refine phi_sub_ct_4k2 hab hk4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · rw [ct1, phiEis3_def, constantTermAt_mcast]
        simp only [map_add, map_sub, map_smul, smul_eq_mul, ct_3_l, ct_3_r]
        repeat (first | rw [h3] | rw [h4'] | rw [hk0] | rw [pow_succ' _ (2 * u)])
        repeat (first | rw [pow_succ' _ (2 * v)] | rw [pow_succ' _ (2 * k)] | rw [inv_sqrt3_pow2])
        repeat (first | rw [inv_sqrt3_eq] | rw [inv_I_sqrt3_pow2] | rw [inv_I_sqrt3_eq])
        repeat (first | rw [I_pow_two_mul] | rw [neg_three_pow] | rw [hus] | rw [hs])
        norm_num
        repeat (first | rw [div_pow] | rw [one_pow] | rw [hp4] | rw [h3v])
        first
          | done
          | field_simp [hden3, hden3', two_pow_add_one_ne_zeroC (2 * k),
              two_pow_add_one_ne_zeroC (2 * k + 1), p20 (2 * k), p30 u, p30 (2 * k),
              sqrt_three_ne_zeroC]
            first
              | done
              | ring_nf
                (repeat (first | rw [I_sq] | rw [neg_one_pow_mul_two] | rw [neg_one_pow_mul_three]))
                first | done | ring

private lemma ct_case4 {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (ha : Even a)
    (h4 : ¬ 4 ∣ a + b) :
    (∀ c ∈ ([1, 2, 3, 4, 6, 8, 12, 16, 24, 48] : List ℕ),
      ct1 c (psi8ModForm a b hab - psi8Eis4 a b hab4 hab h4) = 0) ∧
    (∀ c ∈ ([1, 2, 3, 4, 6, 12] : List ℕ),
      ct1 c (phiModForm a b hab - phiEis4 a b hab4 hab h4) = 0) := by
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := (Nat.even_add.mp hab).mp ⟨u, rfl⟩
  obtain ⟨k, hk4⟩ : ∃ k, u + u + (v + v) = 4 * k + 2 := ⟨(u + u + (v + v) - 2) / 4, by
    have : ¬ 2 ∣ u + v := fun ⟨m, _⟩ ↦ h4 ⟨m, by omega⟩; omega⟩
  have ⟨hk0, huv, h2, h3, h4'⟩ : (u + u + (v + v) - 2) / 4 = k ∧ u + v = 2 * k + 1 ∧
      (u + u + 3 * (v + v)) / 2 = 2 * (k + v) + 1 ∧
      (u + u + 3 * (v + v) - 2) / 4 = k + v ∧ (u + u) / 2 = u := by omega
  have hus := neg_one_pow_eq_neg_of_odd_sum huv; have h3v := three_pow_div_of_sum_succ huv
  have hs : (-1 : ℂ) ^ (k + v) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ v := pow_add _ k v
  have h2k : (2 : ℂ) ^ (4 * k + 2) = 4 * ((2 : ℂ) ^ (2 * k)) ^ 2 := by
    rw [pow_add, ← pow_mul]; norm_num; ring
  have hden4 : 3 * (3 : ℂ) ^ (2 * k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (3 * 3 ^ (2 * k))
  have ⟨hp4, _, _, hp6, hp12, _, _⟩ := two_three_pows_rw k
  constructor
  · refine psi8_sub_ct_4k2 hab hk4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · rw [ct1, psi8Eis4_def, constantTermAt_mcast]
        simp only [map_add, map_sub, map_smul, smul_eq_mul, ct_4_l, ct_4_r]
        repeat (first | rw [h2] | rw [h3] | rw [h4'] | rw [hk0] | rw [← two_mul u])
        repeat (first | rw [← two_mul v] | rw [pow_succ' _ (2 * (k + v))])
        repeat (first | rw [pow_succ' _ (2 * k)] | rw [inv_sqrt3_pow2] | rw [I_pow_two_mul])
        repeat (first | rw [neg_I_pow_two_mul] | rw [neg_one_pow_two_mul] | rw [neg_three_pow])
        repeat (first | rw [hus] | rw [hs] | rw [h2k])
        norm_num
        repeat (first | rw [div_pow] | rw [one_pow] | rw [hp4] | rw [hp6] | rw [hp12] | rw [h3v])
        first
          | done
          | field_simp [hden4, p20 (2 * k), p30 u, p30 (2 * k)]
            first | done | (ring_nf; (repeat rw [neg_one_pow_mul_two]); first | done | ring)
  · refine phi_sub_ct_4k2 hab hk4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · rw [ct1, phiEis4_def, constantTermAt_mcast]
        simp only [map_add, map_sub, map_smul, smul_eq_mul, ct_4_l, ct_4_r]
        repeat (first | rw [h3] | rw [h4'] | rw [hk0] | rw [← two_mul u] | rw [← two_mul v])
        repeat rw [pow_succ' _ (2 * k)]
        repeat (first | rw [inv_sqrt3_pow2] | rw [inv_I_sqrt3_pow2] | rw [I_pow_two_mul])
        repeat (first | rw [neg_three_pow] | rw [hus] | rw [hs])
        norm_num
        repeat (first | rw [div_pow] | rw [one_pow] | rw [hp4] | rw [h3v])
        first
          | done
          | field_simp [hden4, p20 (2 * k), p30 u, p30 (2 * k)]
            first | done | (ring_nf; (repeat rw [neg_one_pow_mul_two]); first | done | ring)

private lemma ct_case12 {a b : ℕ} (hab4 : 4 ≤ a + b) (ha : Odd a) (h4 : 4 ∣ a + b) :
    (∀ c ∈ ([1, 2, 3, 4, 6, 8, 12, 16, 24, 48] : List ℕ), ct1 c (psi8ModForm a b
      (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)) - psi8Eis12 a b hab4 h4) = 0) ∧
    (∀ c ∈ ([1, 2, 3, 4, 6, 12] : List ℕ), ct1 c (phiModForm a b
      (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)) - phiEis12 a b hab4 h4) = 0) := by
  have hab := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := Nat.not_even_iff_odd.mp fun h ↦
    (Nat.not_even_iff_odd.mpr ⟨u, rfl⟩) ((Nat.even_add.mp hab).mpr h)
  obtain ⟨k, hk4⟩ := h4; have hk1 : 1 ≤ k := by omega
  have ⟨hk0, h2, h3, h4'⟩ : (2 * u + 1 + (2 * v + 1)) / 4 = k ∧
      (2 * u + 1 + 3 * (2 * v + 1)) / 2 = 2 * (k + v) + 1 ∧
      (2 * u + 1 + 3 * (2 * v + 1) - 2) / 4 = k + v ∧ (2 * u + 1 - 1) / 2 = u := by omega
  have hus := neg_one_pow_eq_neg_of_odd_sum (by omega : u + v = 2 * (k - 1) + 1)
  have hs : (-1 : ℂ) ^ (k + v) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ v := pow_add _ k v
  have h3v : (3 : ℂ) ^ v = (3 : ℂ) ^ (2 * k) / (3 * (3 : ℂ) ^ u) :=
    eq_div_of_mul_eq (mul_ne_zero (by norm_num) (p30 u))
      (by rw [mul_comm, ← pow_succ', ← pow_add, show u + 1 + v = 2 * k by omega])
  have h2k : (2 : ℂ) ^ (4 * k) = ((2 : ℂ) ^ (2 * k)) ^ 2 := by rw [← pow_mul]; congr 1; ring
  have h2k1 : (2 : ℂ) ^ (2 * k + 1) = 2 * (2 : ℂ) ^ (2 * k) := by rw [pow_succ']
  have h2km : (2 : ℂ) ^ (2 * k - 1) = (2 : ℂ) ^ (2 * k) / 2 :=
    eq_div_of_mul_eq (by norm_num) (by rw [← pow_succ, Nat.sub_add_cancel (by omega)])
  have ⟨hp4, _, _, _, hp12, _, _⟩ := two_three_pows_rw k
  constructor
  · refine psi8_sub_ct_4k hk1 hab hk4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · rw [ct1, psi8Eis12_def, constantTermAt_mcast]
        simp only [map_add, map_sub, map_smul, smul_eq_mul, ct_12_1, ct_12_121,
          constantTermAt_paperEis_neg3_neg4 _ _ _ (even_two_mul _),
          constantTermAt_paperEis_neg4_neg3 _ _ _ (even_two_mul _)]
        repeat (first | rw [h2] | rw [h3] | rw [h4'] | rw [hk0] | rw [pow_succ' _ (2 * u)])
        repeat (first | rw [pow_succ' _ (2 * v)] | rw [pow_succ' _ (2 * (k + v))])
        repeat (first | rw [inv_sqrt3_pow2] | rw [inv_sqrt3_eq] | rw [I_pow_two_mul])
        repeat (first | rw [neg_I_pow_two_mul] | rw [neg_one_pow_two_mul] | rw [neg_three_pow])
        repeat (first | rw [hus] | rw [hs] | rw [h2k] | rw [h2k1])
        norm_num; repeat (first | rw [div_pow] | rw [one_pow] | rw [hp4] | rw [hp12] | rw [h3v])
        first
          | done
          | field_simp [p20 (2 * k), p30 u, p30 (2 * k), sqrt_three_ne_zeroC]
            first | done | (ring_nf; (repeat rw [neg_one_pow_mul_two]))
  · refine phi_sub_ct_4k hk1 hab hk4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · rw [ct1, phiEis12_def, constantTermAt_mcast]
        simp only [map_add, map_smul, smul_eq_mul, ct_12_1, ct_12_121,
          constantTermAt_paperEis_neg3_neg4 _ _ _ (even_two_mul _),
          constantTermAt_paperEis_neg4_neg3 _ _ _ (even_two_mul _)]
        repeat (first | rw [h3] | rw [h4'] | rw [hk0] | rw [pow_succ' _ (2 * u)])
        repeat (first | rw [pow_succ' _ (2 * v)] | rw [inv_sqrt3_pow2] | rw [inv_sqrt3_eq])
        repeat (first | rw [inv_I_sqrt3_pow2] | rw [inv_I_sqrt3_eq] | rw [I_pow_two_mul])
        repeat (first | rw [neg_three_pow] | rw [hus] | rw [hs] | rw [h2km])
        norm_num; repeat (first | rw [hp4] | rw [hp12] | rw [h3v])
        first
          | done
          | field_simp [p20 (2 * k), p30 u, p30 (2 * k), sqrt_three_ne_zeroC]
            first | done | (ring_nf; (repeat rw [neg_one_pow_mul_two]))

/-- Unified cuspidality of `Ψ₈(z)^a Ψ₈(3z)^b - psi8Eis a b hab4 hab` on `Γ₁(48)`. -/
theorem psi8ModForm_sub_psi8Eis_mem_cuspFormSubmodule (a b : ℕ) (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) :
    psi8ModForm a b hab - psi8Eis a b hab4 hab ∈
      ModularForm.cuspFormSubmodule ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) := by
  refine mem_cusp_R48 a b hab4 hab ?_; rw [psi8Eis_def]; split_ifs with ha h4 h4
  · exact (ct_case1 hab4 ha h4).1
  · exact (ct_case4 hab4 hab ha h4).1
  · exact (ct_case12 hab4 (Nat.not_even_iff_odd.mp ha) h4).1
  · exact (ct_case3 hab4 hab (Nat.not_even_iff_odd.mp ha) h4).1

/-- Unified cuspidality of `φ(z)^a φ(3z)^b - phiEis a b hab4 hab` on `Γ₁(12)`. -/
theorem phiModForm_sub_phiEis_mem_cuspFormSubmodule (a b : ℕ) (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) :
    phiModForm a b hab - phiEis a b hab4 hab ∈
      ModularForm.cuspFormSubmodule ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) := by
  refine mem_cusp_R12 a b hab4 hab ?_; rw [phiEis_def]; split_ifs with ha h4 h4
  · exact (ct_case1 hab4 ha h4).2
  · exact (ct_case4 hab4 hab ha h4).2
  · exact (ct_case12 hab4 (Nat.not_even_iff_odd.mp ha) h4).2
  · exact (ct_case3 hab4 hab (Nat.not_even_iff_odd.mp ha) h4).2

private lemma thchi_split {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    {χ₄₈ : (ZMod 48)ˣ →* ℂˣ} {χ₁₂ : (ZMod 12)ˣ →* ℂˣ}
    {E₄₈ : ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2)}
    {E₁₂ : ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2)}
    (hc48 : (targetChar48 a b).toUnitHom = χ₄₈) (hc12 : (targetChar12 a b).toUnitHom = χ₁₂)
    (he48 : E₄₈ = psi8Eis a b hab4 hab) (he12 : E₁₂ = phiEis a b hab4 hab) :
    (∃ C₁ ∈ TauCeti.cuspFormCharSpace ((a + b : ℤ) / 2) χ₄₈,
      psi8ModForm a b hab =
        E₄₈ + (C₁ : ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2))) ∧
    (∃ C₂ ∈ TauCeti.cuspFormCharSpace ((a + b : ℤ) / 2) χ₁₂,
      phiModForm a b hab =
        E₁₂ + (C₂ : ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2))) :=
  ⟨exists_cuspForm_of_sub_mem (hc48 ▸ psi8ModForm_mem_modFormCharSpace a b hab)
    (hc48 ▸ he48 ▸ psi8Eis_mem_modFormCharSpace a b hab4 hab)
    (he48 ▸ psi8ModForm_sub_psi8Eis_mem_cuspFormSubmodule a b hab4 hab),
   exists_cuspForm_of_sub_mem (hc12 ▸ phiModForm_mem_modFormCharSpace a b hab)
    (hc12 ▸ he12 ▸ phiEis_mem_modFormCharSpace a b hab4 hab)
    (he12 ▸ phiModForm_sub_phiEis_mem_cuspFormSubmodule a b hab4 hab)⟩

/-- **Proposition 4.1 (`thchi1`)**: for `a, b` even and `4 ∣ a + b` (`a + b = 4k ≥ 4`),
`Ψ₈(z)^a Ψ₈(3z)^b - psi8Eis1` and `φ(z)^a φ(3z)^b - phiEis1` are cusp forms of weight `(a+b)/2`
and trivial nebentypus `χ₁` at levels `48` and `12`. -/
theorem prop_thchi1 {a b : ℕ} (hab4 : 4 ≤ a + b) (ha : Even a) (h4 : 4 ∣ a + b) :
    let hab : Even (a + b) := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
    (∃ C₁ ∈ TauCeti.cuspFormCharSpace ((a + b : ℤ) / 2) (1 : (ZMod 48)ˣ →* ℂˣ),
      psi8ModForm a b hab = psi8Eis1 a b hab4 h4 +
        (C₁ : ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2))) ∧
    (∃ C₂ ∈ TauCeti.cuspFormCharSpace ((a + b : ℤ) / 2) (1 : (ZMod 12)ˣ →* ℂˣ),
      phiModForm a b hab = phiEis1 a b hab4 h4 +
        (C₂ : ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2))) :=
  thchi_split hab4 _ (targetChar48_toUnitHom_case1 ha h4) (targetChar12_toUnitHom_case1 ha h4)
    (by rw [psi8Eis_def, ite_eq_left_iff.mpr fun h ↦ absurd ha h]; simp [h4])
    (by rw [phiEis_def, ite_eq_left_iff.mpr fun h ↦ absurd ha h]; simp [h4])

/-- **Proposition 4.2 (`thchi3`)**: for `a, b` odd and `¬ 4 ∣ a + b` (`a + b = 4k + 2 ≥ 6`),
`Ψ₈(z)^a Ψ₈(3z)^b - psi8Eis3` and `φ(z)^a φ(3z)^b - phiEis3` are cusp forms of weight `(a+b)/2`
and character `χ₋₃` at levels `48` and `12`. -/
theorem prop_thchi3 {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (ha : Odd a)
    (h4 : ¬ 4 ∣ a + b) :
    (∃ C₃ ∈ TauCeti.cuspFormCharSpace ((a + b : ℤ) / 2)
        (chiNeg3.changeLevel (by decide : 3 ∣ 48)).toUnitHom,
      psi8ModForm a b hab = psi8Eis3 a b hab4 hab h4 +
        (C₃ : ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2))) ∧
    (∃ C₄ ∈ TauCeti.cuspFormCharSpace ((a + b : ℤ) / 2)
        (chiNeg3.changeLevel (by decide : 3 ∣ 12)).toUnitHom,
      phiModForm a b hab = phiEis3 a b hab4 hab h4 +
        (C₄ : ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2))) :=
  thchi_split hab4 hab (targetChar48_toUnitHom_case3 ha hab h4)
    (targetChar12_toUnitHom_case3 ha hab h4)
    (by rw [psi8Eis_def, ite_eq_right_iff.mpr (by simp [Nat.not_even_iff_odd.mpr ha])]; simp [h4])
    (by rw [phiEis_def, ite_eq_right_iff.mpr (by simp [Nat.not_even_iff_odd.mpr ha])]; simp [h4])

/-- **Proposition 4.3 (`thchi4`)**: for `a, b` even and `¬ 4 ∣ a + b` (`a + b = 4k + 2 ≥ 6`),
`Ψ₈(z)^a Ψ₈(3z)^b - psi8Eis4` and `φ(z)^a φ(3z)^b - phiEis4` are cusp forms of weight `(a+b)/2`
and character `χ₋₄` at levels `48` and `12`. -/
theorem prop_thchi4 {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (ha : Even a)
    (h4 : ¬ 4 ∣ a + b) :
    (∃ C₅ ∈ TauCeti.cuspFormCharSpace ((a + b : ℤ) / 2)
        (chiNeg4.changeLevel (by decide : 4 ∣ 48)).toUnitHom,
      psi8ModForm a b hab = psi8Eis4 a b hab4 hab h4 +
        (C₅ : ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2))) ∧
    (∃ C₆ ∈ TauCeti.cuspFormCharSpace ((a + b : ℤ) / 2)
        (chiNeg4.changeLevel (by decide : 4 ∣ 12)).toUnitHom,
      phiModForm a b hab = phiEis4 a b hab4 hab h4 +
        (C₆ : ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2))) :=
  thchi_split hab4 hab (targetChar48_toUnitHom_case4 ha hab h4)
    (targetChar12_toUnitHom_case4 ha hab h4)
    (by rw [psi8Eis_def, ite_eq_left_iff.mpr fun h ↦ absurd ha h]; simp [h4])
    (by rw [phiEis_def, ite_eq_left_iff.mpr fun h ↦ absurd ha h]; simp [h4])

/-- **Proposition 4.4 (`thchi12`)**: for `a, b` odd and `4 ∣ a + b` (`a + b = 4k ≥ 4`),
`Ψ₈(z)^a Ψ₈(3z)^b - psi8Eis12` and `φ(z)^a φ(3z)^b - phiEis12` are cusp forms of weight `(a+b)/2`
and character `χ₁₂` at levels `48` and `12` (`S_{2k}`, sharpening `main.tex:1214,1230`). -/
theorem prop_thchi12 {a b : ℕ} (hab4 : 4 ≤ a + b) (ha : Odd a) (h4 : 4 ∣ a + b) :
    let hab : Even (a + b) := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
    (∃ C₇ ∈ TauCeti.cuspFormCharSpace ((a + b : ℤ) / 2)
        (chi12.changeLevel (by decide : 12 ∣ 48)).toUnitHom,
      psi8ModForm a b hab = psi8Eis12 a b hab4 h4 +
        (C₇ : ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2))) ∧
    (∃ C₈ ∈ TauCeti.cuspFormCharSpace ((a + b : ℤ) / 2) chi12.toUnitHom,
      phiModForm a b hab = phiEis12 a b hab4 h4 +
        (C₈ : ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2))) :=
  thchi_split hab4 _ (targetChar48_toUnitHom_case12 ha h4) (targetChar12_toUnitHom_case12 ha h4)
    (by rw [psi8Eis_def, ite_eq_right_iff.mpr (by simp [Nat.not_even_iff_odd.mpr ha])]; simp [h4])
    (by rw [phiEis_def, ite_eq_right_iff.mpr (by simp [Nat.not_even_iff_odd.mpr ha])]; simp [h4])

end Papers.arxiv_2107_00787
