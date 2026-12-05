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

public import Papers.arxiv_2107_00787.ModularIdentities
import Mathlib.NumberTheory.BernoulliPolynomials
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-!
# Cusp-Form Vanishing for Small Pairs via the Sturm Bound

Proves that the cusp components `Ψ₈(z)^a Ψ₈(3z)^b - psi8Eis` and `φ(z)^a φ(3z)^b - phiEis` vanish
identically for the eight small pairs `(a, b) ∈ {(4,0), (2,2), (3,1), (1,3), (6,0), (5,1), (1,5),
(8,0)}`. Using quadraticity of the nebentypus `χ` (`χ ^ 2 = 1`), any form `f ∈ M_k(Γ₁(N), χ)`
descends directly (`χ = 1`) or via `f² ∈ M_{2k}(Γ₀(N))` to `Γ₀(N)`, where the Sturm bound
(`ModularForm.sturm_bound_finiteIndex_SL2Z`) reduces vanishing to checking finitely many initial
`q`-expansion coefficients (`≤ 32` on `Γ₀(48)` and `≤ 8` on `Γ₀(12)`).
-/

public section

open Complex Real Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped BigOperators ModularForm UpperHalfPlane

namespace Papers.arxiv_2107_00787

/-! ### Sturm-Bound Vanishing on `Γ₁(N)` for Quadratic Nebentypus -/

private lemma index_Gamma0_12 : (Gamma0 12).index = 24 := by
  have h1 : (Gamma0 (4 * 3)).index = (Gamma0 4).index * (Gamma0 3).index :=
    Gamma0_index_mul_of_coprime (by decide)
  have h4 : (Gamma0 (2 ^ 2)).index = 2 ^ (2 - 1) * (2 + 1) :=
    Gamma0_prime_power_index 2 Nat.prime_two 2 (by decide)
  have h3 : (Gamma0 3).index = 3 + 1 := Gamma0_prime_index (p := 3) (by decide)
  change (Gamma0 (4 * 3)).index = 24
  rw [h1, show (4 : ℕ) = 2 ^ 2 by rfl, h4, h3]
  decide

private lemma index_Gamma0_48 : (Gamma0 48).index = 96 := by
  have h1 : (Gamma0 (16 * 3)).index = (Gamma0 16).index * (Gamma0 3).index :=
    Gamma0_index_mul_of_coprime (by decide)
  have h16 : (Gamma0 (2 ^ 4)).index = 2 ^ (4 - 1) * (2 + 1) :=
    Gamma0_prime_power_index 2 Nat.prime_two 4 (by decide)
  have h3 : (Gamma0 3).index = 3 + 1 := Gamma0_prime_index (p := 3) (by decide)
  change (Gamma0 (16 * 3)).index = 96
  rw [h1, show (16 : ℕ) = 2 ^ 4 by rfl, h16, h3]
  decide

private lemma mul_mem_modFormCharSpace {N : ℕ} {k₁ k₂ : ℤ} {χ₁ χ₂ : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k₁}
    {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k₂}
    (hf : f ∈ TauCeti.modFormCharSpace k₁ χ₁) (hg : g ∈ TauCeti.modFormCharSpace k₂ χ₂) :
    f.mul g ∈ TauCeti.modFormCharSpace (k₁ + k₂) (χ₁ * χ₂) := by
  rw [TauCeti.mem_modFormCharSpace_iff_nebentypus] at hf hg ⊢
  intro A
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.coe_mul, ModularForm.mul_slash_SL2, ModularForm.SL_slash, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, hf A, hg A]
  ext τ; simp [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma toUnitHom_sq_eq_one_of_isQuadratic {M N : ℕ} (hMN : M ∣ N)
    {χ : DirichletCharacter ℂ M} (hq : χ.IsQuadratic) :
    (χ.changeLevel hMN).toUnitHom * (χ.changeLevel hMN).toUnitHom = 1 := by
  have hsq : χ * χ = 1 := MulChar.ext' fun x ↦ by
    by_cases hx : IsUnit x
    · rcases hq x with h | h | h
      · exact absurd h (MulChar.apply_ne_zero_iff.mpr hx)
      · simp [h, MulChar.one_apply hx]
      · simp [h, MulChar.one_apply hx]
    · simp [MulChar.map_nonunit _ hx]
  ext x
  have h := congrArg (· (x : ZMod N)) (congrArg (DirichletCharacter.changeLevel hMN) hsq)
  simpa [map_mul, map_one, MulChar.one_apply x.isUnit] using h

private lemma targetChar12_toUnitHom_sq {a b : ℕ} (hab : Even (a + b)) :
    (targetChar12 a b).toUnitHom * (targetChar12 a b).toUnitHom = 1 := by
  by_cases ha : Even a
  · by_cases h4 : 4 ∣ a + b
    · rw [targetChar12_toUnitHom_case1 ha h4, mul_one]
    · rw [targetChar12_toUnitHom_case4 ha hab h4]
      exact toUnitHom_sq_eq_one_of_isQuadratic (by decide) chiNeg4_isQuadratic
  · have ha' := Nat.not_even_iff_odd.mp ha
    by_cases h4 : 4 ∣ a + b
    · rw [targetChar12_toUnitHom_case12 ha' h4]
      simpa using toUnitHom_sq_eq_one_of_isQuadratic (dvd_refl 12) chi12_isQuadratic
    · rw [targetChar12_toUnitHom_case3 ha' hab h4]
      exact toUnitHom_sq_eq_one_of_isQuadratic (by decide) chiNeg3_isQuadratic

private lemma targetChar48_toUnitHom_sq {a b : ℕ} (hab : Even (a + b)) :
    (targetChar48 a b).toUnitHom * (targetChar48 a b).toUnitHom = 1 := by
  rw [targetChar48_eq_changeLevel, DirichletCharacter.changeLevel_toUnitHom,
    ← MonoidHom.mul_comp, targetChar12_toUnitHom_sq hab, MonoidHom.one_comp]

private lemma eq_zero_of_qExpansion_le_of_char_one {N : ℕ} [NeZero N] {k : ℤ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ TauCeti.modFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ))
    (hcoeff : ∀ i ≤ (k * (Gamma0 N).index).toNat / 12, (qExpansion 1 f).coeff i = 0) :
    f = 0 := by
  let g : ModularForm ((Gamma0 N).map (mapGL ℝ)) k :=
    TauCeti.modFormCharSpaceOneEquiv N k ⟨f, hf⟩
  have hcoe : (g : ℍ → ℂ) = (f : ℍ → ℂ) :=
    TauCeti.coe_modFormCharSpaceOneEquiv_apply ⟨f, hf⟩
  have hw : ((Gamma0 N).map (mapGL ℝ)).strictWidthInfty = 1 :=
    CongruenceSubgroup.strictWidthInfty_Gamma0 N
  have hg0 : g = 0 := ModularForm.sturm_bound_finiteIndex_SL2Z g <| by
    rw [hw, hcoe]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _)
      (PowerSeries.nat_le_order _ _ fun i hi ↦ hcoeff i (Nat.lt_succ_iff.mp hi))
  ext τ
  have hτ := congrFun hcoe τ
  rw [hg0, FunLike.coe_zero, Pi.zero_apply] at hτ
  exact hτ.symm

private lemma eq_zero_of_qExpansion_le_of_char_sq_one {N : ℕ} [NeZero N] {k : ℤ}
    {χ : (ZMod N)ˣ →* ℂˣ} (hχ : χ * χ = 1)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ TauCeti.modFormCharSpace k χ) (M : ℕ)
    (hM : ((k + k) * (Gamma0 N).index).toNat / 12 ≤ 2 * M + 1)
    (hcoeff : ∀ i ≤ M, (qExpansion 1 f).coeff i = 0) : f = 0 := by
  have hff_mem : f.mul f ∈ TauCeti.modFormCharSpace (k + k) (1 : (ZMod N)ˣ →* ℂˣ) :=
    hχ ▸ mul_mem_modFormCharSpace hf hf
  have hff0 : f.mul f = 0 := eq_zero_of_qExpansion_le_of_char_one hff_mem fun j hj ↦ by
    rw [ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
      PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hpq' : pq.1 + pq.2 = j := Finset.mem_antidiagonal.mp hpq
    by_cases h1 : pq.1 ≤ M
    · rw [hcoeff pq.1 h1, zero_mul]
    · rw [hcoeff pq.2 (by omega), mul_zero]
  ext τ
  have hτ : f τ * f τ = 0 := by
    have := congrArg (fun h : ModularForm ((Gamma1 N).map (mapGL ℝ)) (k + k) ↦ h τ) hff0
    simpa [ModularForm.coe_mul] using this
  exact mul_self_eq_zero.mp hτ

/-! ### Exact Rational Values of Small Generalized Bernoulli Numbers -/

private lemma bernoulli_poly_two_eval (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Polynomial.eval_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two]
  ring

private lemma bernoulli_poly_three_eval (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.eval_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, hb3]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two]
  ring

private lemma chi1Rat_generalizedBernoulli_four :
    chi1Rat.generalizedBernoulli 4 = -1 / 30 := by
  simp [DirichletCharacter.generalizedBernoulli_modOne, bernoulli'_four]

private lemma chiNeg3Rat_two : chiNeg3Rat 2 = -1 := by
  apply Rat.cast_injective (α := ℂ)
  have h := congrArg (· (2 : ZMod 3)) chiNeg3Rat_ringHomComp
  simpa [MulChar.ringHomComp_apply, chiNeg3_two] using h

private lemma chiNeg4Rat_three : chiNeg4Rat 3 = -1 := by
  apply Rat.cast_injective (α := ℂ)
  have h := congrArg (· (3 : ZMod 4)) chiNeg4Rat_ringHomComp
  simpa [MulChar.ringHomComp_apply, chiNeg4_three] using h

private lemma chiNeg3Rat_nat (m : ℕ) :
    chiNeg3Rat (m : ZMod 3) = if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1 := by
  rw [← ZMod.natCast_mod m 3]
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
  · simp [h, MulChar.map_nonunit _ (by decide : ¬ IsUnit (0 : ZMod 3))]
  · simp [h]
  · simp [h, chiNeg3Rat_two]

private lemma chiNeg4Rat_nat (m : ℕ) :
    chiNeg4Rat (m : ZMod 4) = if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0 := by
  rw [← ZMod.natCast_mod m 4]
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h
  · simp [h, MulChar.map_nonunit _ (by decide : ¬ IsUnit (0 : ZMod 4))]
  · simp [h]
  · simp [h, MulChar.map_nonunit _ (by decide : ¬ IsUnit (2 : ZMod 4))]
  · simp [h, chiNeg4Rat_three]

private lemma chi12Rat_nat (m : ℕ) :
    chi12Rat (m : ZMod 12) = chiNeg3Rat (m : ZMod 3) * chiNeg4Rat (m : ZMod 4) := by
  rw [show (m : ZMod 12) = ((m : ℤ) : ZMod 12) by simp,
    show (m : ZMod 3) = ((m : ℤ) : ZMod 3) by simp,
    show (m : ZMod 4) = ((m : ℤ) : ZMod 4) by simp,
    chi12Rat_intCast, chiNeg3Rat_intCast, chiNeg4Rat_intCast]
  norm_cast
  exact TauCeti.kroneckerSym_mul_left (by decide : (-3 : ℤ) ≠ 0) (by decide : (-4 : ℤ) ≠ 0) m

private lemma sum_zmod_eq_sum_range (N : ℕ) [NeZero N] (f : ZMod N → ℚ) :
    ∑ a : ZMod N, f a = ∑ i ∈ Finset.range N, f (i : ZMod N) := by
  refine Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr a.val_lt)
    (fun a₁ _ a₂ _ h ↦ ZMod.val_injective N h)
    (fun i hi ↦ ⟨(i : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩)
    (fun a _ ↦ by simp)

private lemma chiNeg3Rat_generalizedBernoulli_three :
    chiNeg3Rat.generalizedBernoulli 3 = 2 / 3 := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, sum_zmod_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, chiNeg3Rat_nat,
    bernoulli_poly_three_eval, ZMod.val_natCast]
  norm_num

private lemma chiNeg4Rat_generalizedBernoulli_three :
    chiNeg4Rat.generalizedBernoulli 3 = 3 / 2 := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, sum_zmod_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, chiNeg4Rat_nat,
    bernoulli_poly_three_eval, ZMod.val_natCast]
  norm_num

private lemma chi12Rat_generalizedBernoulli_two :
    chi12Rat.generalizedBernoulli 2 = 4 := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, sum_zmod_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, chi12Rat_nat, chiNeg3Rat_nat,
    chiNeg4Rat_nat, bernoulli_poly_two_eval, ZMod.val_natCast]
  norm_num

/-! ### Fast Convolution Evaluation of `N`, `NStar`, `alpha`, and `beta` -/

private def isSqAux : ℕ → ℕ → Bool
  | 0, m => m == 0
  | k + 1, m => (k + 1) * (k + 1) == m || isSqAux k m

private def isSqNat (m : ℕ) : Bool := isSqAux m m

private lemma isSqAux_eq_true_iff (n m : ℕ) :
    isSqAux n m = true ↔ ∃ k ≤ n, k ^ 2 = m := by
  induction n with
  | zero =>
    simp only [isSqAux, beq_iff_eq, Nat.le_zero, exists_eq_left, zero_pow two_ne_zero]
    exact eq_comm
  | succ n ih =>
    simp only [isSqAux, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (h | ⟨k, hk, hsq⟩)
      · exact ⟨n + 1, le_rfl, by simpa [sq] using h⟩
      · exact ⟨k, Nat.le_succ_of_le hk, hsq⟩
    · rintro ⟨k, hk, hsq⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact Or.inl (by simpa [sq] using hsq)
      · exact Or.inr ⟨k, Nat.lt_succ_iff.mp hlt, hsq⟩

private lemma isSqNat_eq_true_iff (m : ℕ) : isSqNat m = true ↔ ∃ k : ℕ, k ^ 2 = m := by
  rw [isSqNat, isSqAux_eq_true_iff]
  constructor
  · rintro ⟨k, _, h⟩; exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    refine ⟨k, ?_, h⟩
    calc k ≤ k * k := Nat.le_mul_self k
      _ = k ^ 2 := (sq k).symm
      _ = m := h

private def addLists : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addLists xs ys

private def scaleList (x : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _, [] => []
  | k + 1, y :: ys => (x * y) :: scaleList x k ys

private def mulListAux (v : List ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _, 0 => []
  | x :: xs, fuel + 1 =>
      if x == 0 then 0 :: mulListAux v xs fuel
      else addLists (scaleList x (fuel + 1) v) (0 :: mulListAux v xs fuel)

private def convList (u v : List ℕ) (M : ℕ) : List ℕ :=
  mulListAux v u (M + 1)

private def powList (u : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [1]
  | k + 1, M => convList (powList u k M) u M

private def phi1Coeff (m : ℕ) : ℕ :=
  if m == 0 then 1 else if isSqNat m then 2 else 0

private def phi3Coeff (m : ℕ) : ℕ :=
  if m == 0 then 1 else if m % 3 == 0 && isSqNat (m / 3) then 2 else 0

private def psi1Coeff (m : ℕ) : ℕ :=
  if m % 2 == 1 && isSqNat m then 2 else 0

private def psi3Coeff (m : ℕ) : ℕ :=
  if m % 3 == 0 && (m / 3) % 2 == 1 && isSqNat (m / 3) then 2 else 0

private def phiList (a b M : ℕ) : List ℕ :=
  convList
    (powList ((List.range (M + 1)).map phi1Coeff) a M)
    (powList ((List.range (M + 1)).map phi3Coeff) b M) M

private def psiList (a b M : ℕ) : List ℕ :=
  convList
    (powList ((List.range (M + 1)).map psi1Coeff) a M)
    (powList ((List.range (M + 1)).map psi3Coeff) b M) M

private lemma getD_addLists (xs ys : List ℕ) (n : ℕ) :
    (addLists xs ys).getD n 0 = xs.getD n 0 + ys.getD n 0 := by
  induction xs generalizing ys n with
  | nil => simp [addLists]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addLists]
    | cons y ys =>
      cases n with
      | zero => simp [addLists]
      | succ n => simpa [addLists] using ih ys n

private lemma getD_scaleList (x k : ℕ) (v : List ℕ) (n : ℕ) (hn : n < k) :
    (scaleList x k v).getD n 0 = x * v.getD n 0 := by
  induction k generalizing v n with
  | zero => omega
  | succ k ih =>
    cases v with
    | nil => simp [scaleList]
    | cons y ys =>
      cases n with
      | zero => simp [scaleList]
      | succ n => simpa [scaleList] using ih ys n (by omega)

private lemma getD_mulListAux (v u : List ℕ) (fuel n : ℕ) (hn : n < fuel) :
    (mulListAux v u fuel).getD n 0 =
      (Finset.range (n + 1)).sum fun j ↦ u.getD j 0 * v.getD (n - j) 0 := by
  induction u generalizing fuel n with
  | nil => simp [mulListAux]
  | cons x xs ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [mulListAux]
      by_cases hx : (x == 0) = true
      · have hx0 : x = 0 := beq_iff_eq.mp hx
        simp only [hx, ite_true]
        cases n with
        | zero => simp [hx0]
        | succ n =>
          simp only [List.getD_cons_succ, ih fuel n (by omega), Finset.sum_range_succ']
          simp [hx0]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), getD_addLists, getD_scaleList _ _ _ _ hn]
        cases n with
        | zero => simp
        | succ n =>
          rw [List.getD_cons_succ, ih fuel n (by omega)]
          symm
          rw [Finset.sum_range_succ']
          simp [add_comm]

private lemma getD_convList (u v : List ℕ) (M n : ℕ) (hn : n ≤ M) :
    (convList u v M).getD n 0 =
      (Finset.range (n + 1)).sum fun j ↦ u.getD j 0 * v.getD (n - j) 0 :=
  getD_mulListAux v u (M + 1) n (Nat.lt_succ_of_le hn)

private lemma N_add (a₁ a₂ b₁ b₂ n : ℕ) :
    N (a₁ + a₂) (b₁ + b₂) n =
      (Finset.range (n + 1)).sum fun j ↦ N a₁ b₁ j * N a₂ b₂ (n - j) := by
  let S (a b m : ℕ) := { p : (Fin a → ℤ) × (Fin b → ℤ) //
    ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (m : ℤ) }
  have hcard : ∀ a b m, N a b m = Nat.card (S a b m) := fun a b m ↦ N_def a b m
  have hfin : ∀ a b m, Finite (S a b m) := fun a b m ↦ (finite_N_set a b m).to_subtype
  have hprod : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → ∀ (p₁ : S a₁ b₁ k₁ × S a₂ b₂ (n - k₁))
      (p₂ : S a₁ b₁ k₂ × S a₂ b₂ (n - k₂)),
      p₁.1.1 = p₂.1.1 → p₁.2.1 = p₂.2.1 → HEq p₁ p₂ := by
    rintro k _ rfl ⟨⟨u₁, _⟩, ⟨v₁, _⟩⟩ ⟨⟨u₂, _⟩, ⟨v₂, _⟩⟩ hu hv
    subst hu; subst hv; rfl
  have heq : S (a₁ + a₂) (b₁ + b₂) n ≃
      Σ j : Fin (n + 1), S a₁ b₁ j.1 × S a₂ b₂ (n - j.1) :=
    { toFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
        let x₁ : Fin a₁ → ℤ := fun i ↦ x (Fin.castAdd a₂ i)
        let x₂ : Fin a₂ → ℤ := fun i ↦ x (Fin.natAdd a₁ i)
        let y₁ : Fin b₁ → ℤ := fun i ↦ y (Fin.castAdd b₂ i)
        let y₂ : Fin b₂ → ℤ := fun i ↦ y (Fin.natAdd b₁ i)
        have h1 : 0 ≤ ∑ i, x₁ i ^ 2 + 3 * ∑ i, y₁ i ^ 2 := by positivity
        have h2 : 0 ≤ ∑ i, x₂ i ^ 2 + 3 * ∑ i, y₂ i ^ 2 := by positivity
        have hsum : (∑ i, x₁ i ^ 2 + 3 * ∑ i, y₁ i ^ 2) +
            (∑ i, x₂ i ^ 2 + 3 * ∑ i, y₂ i ^ 2) = (n : ℤ) := by
          rw [← hxy, Fin.sum_univ_add, Fin.sum_univ_add]; ring
        let j : ℕ := (∑ i, x₁ i ^ 2 + 3 * ∑ i, y₁ i ^ 2).toNat
        have hj1 : ∑ i, x₁ i ^ 2 + 3 * ∑ i, y₁ i ^ 2 = (j : ℤ) := (Int.toNat_of_nonneg h1).symm
        have hjle : j ≤ n := by omega
        have hj2 : ∑ i, x₂ i ^ 2 + 3 * ∑ i, y₂ i ^ 2 = ((n - j : ℕ) : ℤ) := by omega
        ⟨⟨j, Nat.lt_succ_of_le hjle⟩, ⟨⟨x₁, y₁⟩, hj1⟩, ⟨⟨x₂, y₂⟩, hj2⟩⟩
      invFun := fun ⟨j, ⟨⟨x₁, y₁⟩, h1⟩, ⟨⟨x₂, y₂⟩, h2⟩⟩ ↦
        ⟨⟨Fin.append x₁ x₂, Fin.append y₁ y₂⟩, by
          rw [Fin.sum_univ_add, Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right]
          have hjle : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
          linarith [h1, h2, (by omega : (j.1 : ℤ) + ((n - j.1 : ℕ) : ℤ) = (n : ℤ))]⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by
        ext i <;> refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
      right_inv := fun ⟨j, ⟨⟨x₁, y₁⟩, h1⟩, ⟨⟨x₂, y₂⟩, _⟩⟩ ↦ by
        dsimp only
        have hsum1 : (∑ i, Fin.append x₁ x₂ (Fin.castAdd a₂ i) ^ 2 +
            3 * ∑ i, Fin.append y₁ y₂ (Fin.castAdd b₂ i) ^ 2).toNat = j.1 := by
          simp only [Fin.append_left]; rw [h1]; simp
        exact Sigma.ext (Fin.ext hsum1) (hprod hsum1 _ _
          (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))
          (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))) }
  rw [hcard, Nat.card_congr heq, Nat.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Nat.card (S a₁ b₁ j × S a₂ b₂ (n - j)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.card_prod, hcard, hcard]

private lemma NStar_add (a₁ a₂ b₁ b₂ n : ℕ) :
    NStar (a₁ + a₂) (b₁ + b₂) n =
      (Finset.range (n + 1)).sum fun j ↦ NStar a₁ b₁ j * NStar a₂ b₂ (n - j) := by
  let S (a b m : ℕ) := { p : (Fin a → ℤ) × (Fin b → ℤ) //
    (∀ i, Odd (p.1 i)) ∧ (∀ j, Odd (p.2 j)) ∧
      ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (m : ℤ) }
  have hcard : ∀ a b m, NStar a b m = Nat.card (S a b m) := fun a b m ↦ NStar_def a b m
  have hfin : ∀ a b m, Finite (S a b m) := fun a b m ↦ (finite_NStar_set a b m).to_subtype
  have hprod : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → ∀ (p₁ : S a₁ b₁ k₁ × S a₂ b₂ (n - k₁))
      (p₂ : S a₁ b₁ k₂ × S a₂ b₂ (n - k₂)),
      p₁.1.1 = p₂.1.1 → p₁.2.1 = p₂.2.1 → HEq p₁ p₂ := by
    rintro k _ rfl ⟨⟨u₁, _⟩, ⟨v₁, _⟩⟩ ⟨⟨u₂, _⟩, ⟨v₂, _⟩⟩ hu hv
    subst hu; subst hv; rfl
  have heq : S (a₁ + a₂) (b₁ + b₂) n ≃
      Σ j : Fin (n + 1), S a₁ b₁ j.1 × S a₂ b₂ (n - j.1) :=
    { toFun := fun ⟨⟨x, y⟩, hx, hy, hxy⟩ ↦
        let x₁ : Fin a₁ → ℤ := fun i ↦ x (Fin.castAdd a₂ i)
        let x₂ : Fin a₂ → ℤ := fun i ↦ x (Fin.natAdd a₁ i)
        let y₁ : Fin b₁ → ℤ := fun i ↦ y (Fin.castAdd b₂ i)
        let y₂ : Fin b₂ → ℤ := fun i ↦ y (Fin.natAdd b₁ i)
        have h1 : 0 ≤ ∑ i, x₁ i ^ 2 + 3 * ∑ i, y₁ i ^ 2 := by positivity
        have h2 : 0 ≤ ∑ i, x₂ i ^ 2 + 3 * ∑ i, y₂ i ^ 2 := by positivity
        have hsum : (∑ i, x₁ i ^ 2 + 3 * ∑ i, y₁ i ^ 2) +
            (∑ i, x₂ i ^ 2 + 3 * ∑ i, y₂ i ^ 2) = (n : ℤ) := by
          rw [← hxy, Fin.sum_univ_add, Fin.sum_univ_add]; ring
        let j : ℕ := (∑ i, x₁ i ^ 2 + 3 * ∑ i, y₁ i ^ 2).toNat
        have hj1 : ∑ i, x₁ i ^ 2 + 3 * ∑ i, y₁ i ^ 2 = (j : ℤ) := (Int.toNat_of_nonneg h1).symm
        have hjle : j ≤ n := by omega
        have hj2 : ∑ i, x₂ i ^ 2 + 3 * ∑ i, y₂ i ^ 2 = ((n - j : ℕ) : ℤ) := by omega
        ⟨⟨j, Nat.lt_succ_of_le hjle⟩,
          ⟨⟨x₁, y₁⟩, fun _ ↦ hx _, fun _ ↦ hy _, hj1⟩,
          ⟨⟨x₂, y₂⟩, fun _ ↦ hx _, fun _ ↦ hy _, hj2⟩⟩
      invFun := fun ⟨j, ⟨⟨x₁, y₁⟩, hx₁, hy₁, h1⟩, ⟨⟨x₂, y₂⟩, hx₂, hy₂, h2⟩⟩ ↦
        ⟨⟨Fin.append x₁ x₂, Fin.append y₁ y₂⟩,
          fun i ↦ Fin.addCases (fun _ ↦ by simpa using hx₁ _) (fun _ ↦ by simpa using hx₂ _) i,
          fun i ↦ Fin.addCases (fun _ ↦ by simpa using hy₁ _) (fun _ ↦ by simpa using hy₂ _) i, by
          rw [Fin.sum_univ_add, Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right]
          have hjle : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
          linarith [h1, h2, (by omega : (j.1 : ℤ) + ((n - j.1 : ℕ) : ℤ) = (n : ℤ))]⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by
        ext i <;> refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
      right_inv := fun ⟨j, ⟨⟨x₁, y₁⟩, _, _, h1⟩, ⟨⟨x₂, y₂⟩, _, _, _⟩⟩ ↦ by
        dsimp only
        have hsum1 : (∑ i, Fin.append x₁ x₂ (Fin.castAdd a₂ i) ^ 2 +
            3 * ∑ i, Fin.append y₁ y₂ (Fin.castAdd b₂ i) ^ 2).toNat = j.1 := by
          simp only [Fin.append_left]; rw [h1]; simp
        exact Sigma.ext (Fin.ext hsum1) (hprod hsum1 _ _
          (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))
          (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))) }
  rw [hcard, Nat.card_congr heq, Nat.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Nat.card (S a₁ b₁ j × S a₂ b₂ (n - j)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.card_prod, hcard, hcard]

private lemma card_sq_eq (m : ℕ) :
    Nat.card { x : ℤ // x ^ 2 = (m : ℤ) } = phi1Coeff m := by
  unfold phi1Coeff
  by_cases h0 : m = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true]
    have : Unique { x : ℤ // x ^ 2 = (0 : ℤ) } :=
      ⟨⟨⟨0, by simp⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (sq_eq_zero_iff.mp hx)⟩
    exact Nat.card_unique
  · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ite_false]
    by_cases hsq : isSqNat m = true
    · simp only [hsq, ite_true]
      obtain ⟨k, hk_sq⟩ := (isSqNat_eq_true_iff m).mp hsq
      have hk : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        rw [hk'] at hk_sq; exact h0 (by simpa using hk_sq.symm)
      have hpos : (0 : ℤ) < k := by omega
      have heq : { x : ℤ // x ^ 2 = (m : ℤ) } ≃ Bool :=
        { toFun := fun ⟨x, _⟩ ↦ decide (0 ≤ x)
          invFun := fun b ↦ if b then ⟨(k : ℤ), by exact_mod_cast hk_sq⟩
            else ⟨-(k : ℤ), by rw [neg_sq]; exact_mod_cast hk_sq⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            have hx' : x ^ 2 = (k : ℤ) ^ 2 := by rw [hx]; exact_mod_cast hk_sq.symm
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx' with rfl | rfl
            · simp [hpos.le]
            · simp [show k ≠ 0 by omega]
          right_inv := fun b ↦ by
            cases b
            · simp [show k ≠ 0 by omega]
            · simp [hpos.le] }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsq)]
      have : IsEmpty { x : ℤ // x ^ 2 = (m : ℤ) } := ⟨fun ⟨x, hx⟩ ↦ by
        have hna : x.natAbs ^ 2 = m := by
          have := congrArg Int.natAbs hx; simpa [Int.natAbs_pow] using this
        exact hsq ((isSqNat_eq_true_iff m).mpr ⟨x.natAbs, hna⟩)⟩
      exact Nat.card_of_isEmpty

private lemma card_odd_sq_eq (m : ℕ) :
    Nat.card { x : ℤ // Odd x ∧ x ^ 2 = (m : ℤ) } = psi1Coeff m := by
  unfold psi1Coeff
  by_cases h : (m % 2 == 1 && isSqNat m) = true
  · simp only [h, ite_true]
    rw [Bool.and_eq_true, beq_iff_eq, isSqNat_eq_true_iff] at h
    obtain ⟨hodd, k, hk_sq⟩ := h
    have hk_odd : Odd (k : ℤ) := by
      have : k % 2 = 1 := by
        by_contra hne
        have hk2 : k % 2 = 0 := by omega
        have : (k ^ 2) % 2 = 0 := by rw [Nat.pow_mod, hk2]
        omega
      exact ⟨k / 2, by omega⟩
    have hk : 0 < k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      rw [hk'] at hk_sq; omega
    have hpos : (0 : ℤ) < k := by omega
    have heq : { x : ℤ // Odd x ∧ x ^ 2 = (m : ℤ) } ≃ Bool :=
      { toFun := fun ⟨x, _⟩ ↦ decide (0 ≤ x)
        invFun := fun b ↦ if b then ⟨(k : ℤ), hk_odd, by exact_mod_cast hk_sq⟩
          else ⟨-(k : ℤ), hk_odd.neg, by rw [neg_sq]; exact_mod_cast hk_sq⟩
        left_inv := fun ⟨x, _, hx⟩ ↦ by
          have hx' : x ^ 2 = (k : ℤ) ^ 2 := by rw [hx]; exact_mod_cast hk_sq.symm
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx' with rfl | rfl
          · simp [hpos.le]
          · simp [show k ≠ 0 by omega]
        right_inv := fun b ↦ by
          cases b
          · simp [show k ≠ 0 by omega]
          · simp [hpos.le] }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    have : IsEmpty { x : ℤ // Odd x ∧ x ^ 2 = (m : ℤ) } := ⟨fun ⟨x, hxodd, hx⟩ ↦ by
      have hna : x.natAbs ^ 2 = m := by
        have := congrArg Int.natAbs hx; simpa [Int.natAbs_pow] using this
      have hm_odd : m % 2 = 1 := by
        obtain ⟨r, rfl⟩ := hxodd
        have : (2 * r + 1) ^ 2 = 2 * (2 * r ^ 2 + 2 * r) + 1 := by ring
        omega
      exact h (by
        rw [Bool.and_eq_true, beq_iff_eq, isSqNat_eq_true_iff]
        exact ⟨hm_odd, x.natAbs, hna⟩)⟩
    exact Nat.card_of_isEmpty

private lemma N_zero_zero (n : ℕ) : N 0 0 n = if n = 0 then 1 else 0 := by
  rw [N_def]
  split_ifs with h0
  · subst h0
    have : Unique { p : (Fin 0 → ℤ) × (Fin 0 → ℤ) //
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (0 : ℤ) } :=
      ⟨⟨⟨(Fin.elim0, Fin.elim0), by simp⟩⟩, fun ⟨⟨x, y⟩, _⟩ ↦
        Subtype.ext (Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun j ↦ Fin.elim0 j))⟩
    exact Nat.card_unique
  · have : IsEmpty { p : (Fin 0 → ℤ) × (Fin 0 → ℤ) //
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) } := ⟨fun ⟨_, hp⟩ ↦ by
      simp at hp; exact h0 (Int.natCast_eq_zero.mp hp.symm)⟩
    exact Nat.card_of_isEmpty

private lemma NStar_zero_zero (n : ℕ) : NStar 0 0 n = if n = 0 then 1 else 0 := by
  rw [NStar_def]
  split_ifs with h0
  · subst h0
    have : Unique { p : (Fin 0 → ℤ) × (Fin 0 → ℤ) //
        (∀ i, Odd (p.1 i)) ∧ (∀ j, Odd (p.2 j)) ∧
          ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (0 : ℤ) } :=
      ⟨⟨⟨(Fin.elim0, Fin.elim0), fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, by simp⟩⟩,
        fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (funext fun i ↦ Fin.elim0 i)
          (funext fun j ↦ Fin.elim0 j))⟩
    exact Nat.card_unique
  · have : IsEmpty { p : (Fin 0 → ℤ) × (Fin 0 → ℤ) //
        (∀ i, Odd (p.1 i)) ∧ (∀ j, Odd (p.2 j)) ∧
          ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) } := ⟨fun ⟨_, _, _, hp⟩ ↦ by
      simp at hp; exact h0 (Int.natCast_eq_zero.mp hp.symm)⟩
    exact Nat.card_of_isEmpty

private lemma N_one_zero (n : ℕ) : N 1 0 n = phi1Coeff n := by
  rw [N_def, ← card_sq_eq]
  refine Nat.card_congr
    { toFun := fun ⟨⟨x, _⟩, h⟩ ↦ ⟨x 0, by simpa using h⟩
      invFun := fun ⟨x, h⟩ ↦ ⟨⟨fun _ ↦ x, Fin.elim0⟩, by simpa using h⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (funext fun i ↦ by
        fin_cases i; rfl) (funext fun j ↦ Fin.elim0 j))
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma N_zero_one (n : ℕ) : N 0 1 n = phi3Coeff n := by
  unfold phi3Coeff
  by_cases h0 : n = 0
  · subst h0
    have h := N_zero_left_mul_three 1 0
    simpa [N_one_zero, phi1Coeff] using h
  · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ite_false]
    by_cases h3 : 3 ∣ n
    · obtain ⟨m, rfl⟩ := h3
      have hm0 : m ≠ 0 := fun hm ↦ h0 (by simp [hm])
      rw [N_zero_left_mul_three, N_one_zero, phi1Coeff]
      simp [hm0]
    · rw [N_zero_left_of_not_dvd h3]
      have hmod : n % 3 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp h3
      simp [hmod]

private lemma NStar_one_zero (n : ℕ) : NStar 1 0 n = psi1Coeff n := by
  rw [NStar_def, ← card_odd_sq_eq]
  refine Nat.card_congr
    { toFun := fun ⟨⟨x, _⟩, hx, _, h⟩ ↦ ⟨x 0, hx 0, by simpa using h⟩
      invFun := fun ⟨x, hx, h⟩ ↦ ⟨⟨fun _ ↦ x, Fin.elim0⟩, fun _ ↦ hx,
        fun j ↦ Fin.elim0 j, by simpa using h⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (funext fun i ↦ by
        fin_cases i; rfl) (funext fun j ↦ Fin.elim0 j))
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma NStar_zero_one (n : ℕ) : NStar 0 1 n = psi3Coeff n := by
  unfold psi3Coeff
  by_cases h3 : 3 ∣ n
  · obtain ⟨m, rfl⟩ := h3
    rw [NStar_zero_left_mul_three, NStar_one_zero, psi1Coeff]
    simp
  · rw [NStar_zero_left_of_not_dvd h3]
    have hmod : n % 3 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp h3
    simp [hmod]

private lemma N_eq_phiList_getD (a b M n : ℕ) (hn : n ≤ M) :
    N a b n = (phiList a b M).getD n 0 := by
  have h1 : ∀ k n, n ≤ M →
      N k 0 n = (powList ((List.range (M + 1)).map phi1Coeff) k M).getD n 0 := by
    intro k
    induction k with
    | zero =>
      intro n _
      rw [N_zero_zero, powList]
      cases n <;> simp
    | succ k ih =>
      intro n hn
      rw [N_add k 1 0 0 n, powList, getD_convList _ _ M n hn]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ M := by have := Finset.mem_range.mp hj; omega
      have hlt : n - j < ((List.range (M + 1)).map phi1Coeff).length := by simp; omega
      rw [ih j hjle, N_one_zero, List.getD_eq_getElem _ _ hlt, List.getElem_map,
        List.getElem_range]
  have h2 : ∀ k n, n ≤ M →
      N 0 k n = (powList ((List.range (M + 1)).map phi3Coeff) k M).getD n 0 := by
    intro k
    induction k with
    | zero =>
      intro n _
      rw [N_zero_zero, powList]
      cases n <;> simp
    | succ k ih =>
      intro n hn
      rw [N_add 0 0 k 1 n, powList, getD_convList _ _ M n hn]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ M := by have := Finset.mem_range.mp hj; omega
      have hlt : n - j < ((List.range (M + 1)).map phi3Coeff).length := by simp; omega
      rw [ih j hjle, N_zero_one, List.getD_eq_getElem _ _ hlt, List.getElem_map,
        List.getElem_range]
  rw [phiList, getD_convList _ _ M n hn, ← add_zero a, ← zero_add b, N_add a 0 0 b n]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ M := by have := Finset.mem_range.mp hj; omega
  rw [h1 a j hjle, h2 b (n - j) (by omega), add_zero, zero_add]

private lemma NStar_eq_psiList_getD (a b M n : ℕ) (hn : n ≤ M) :
    NStar a b n = (psiList a b M).getD n 0 := by
  have h1 : ∀ k n, n ≤ M →
      NStar k 0 n = (powList ((List.range (M + 1)).map psi1Coeff) k M).getD n 0 := by
    intro k
    induction k with
    | zero =>
      intro n _
      rw [NStar_zero_zero, powList]
      cases n <;> simp
    | succ k ih =>
      intro n hn
      rw [NStar_add k 1 0 0 n, powList, getD_convList _ _ M n hn]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ M := by have := Finset.mem_range.mp hj; omega
      have hlt : n - j < ((List.range (M + 1)).map psi1Coeff).length := by simp; omega
      rw [ih j hjle, NStar_one_zero, List.getD_eq_getElem _ _ hlt, List.getElem_map,
        List.getElem_range]
  have h2 : ∀ k n, n ≤ M →
      NStar 0 k n = (powList ((List.range (M + 1)).map psi3Coeff) k M).getD n 0 := by
    intro k
    induction k with
    | zero =>
      intro n _
      rw [NStar_zero_zero, powList]
      cases n <;> simp
    | succ k ih =>
      intro n hn
      rw [NStar_add 0 0 k 1 n, powList, getD_convList _ _ M n hn]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ M := by have := Finset.mem_range.mp hj; omega
      have hlt : n - j < ((List.range (M + 1)).map psi3Coeff).length := by simp; omega
      rw [ih j hjle, NStar_zero_one, List.getD_eq_getElem _ _ hlt, List.getElem_map,
        List.getElem_range]
  rw [psiList, getD_convList _ _ M n hn, ← add_zero a, ← zero_add b, NStar_add a 0 0 b n]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ M := by have := Finset.mem_range.mp hj; omega
  rw [h1 a j hjle, h2 b (n - j) (by omega), add_zero, zero_add]

/-! ### Computable `sigmaComp`, `alphaSmall`, and `betaSmall` for Weights `2, 3, 4` -/

private def c1 (_ : ℕ) : ℤ := 1
private def c3 (n : ℕ) : ℤ := if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1
private def c4 (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
private def c12 (n : ℕ) : ℤ := c3 n * c4 n

private def sigmaZ (m : ℕ) (ε ψ : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else
  (((List.range (n + 1)).filter (fun d ↦ decide (0 < d ∧ d ∣ n))).map
    fun d ↦ ε (n / d) * ψ d * (d : ℤ) ^ m).sum

private def sdZ (m d : ℕ) (ε ψ : ℕ → ℤ) (n : ℕ) : ℤ :=
  if d ∣ n then sigmaZ m ε ψ (n / d) else 0

private lemma sigmaTwistedRat_eq_sigmaZ {u v : ℕ} (m : ℕ) (ε : DirichletCharacter ℚ u)
    (ψ : DirichletCharacter ℚ v) (εI ψI : ℕ → ℤ)
    (hε : ∀ k : ℕ, ε (k : ZMod u) = (εI k : ℚ))
    (hψ : ∀ k : ℕ, ψ (k : ZMod v) = (ψI k : ℚ)) (n : ℕ) :
    sigmaTwistedRat m ε ψ n = (sigmaZ m εI ψI n : ℚ) := by
  rw [sigmaTwistedRat_def, sigmaZ]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ite_eq_right_iff.mpr (absurd · hn)]
  have hnd : ((List.range (n + 1)).filter (fun d ↦ decide (0 < d ∧ d ∣ n))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hto : ((List.range (n + 1)).filter (fun d ↦ decide (0 < d ∧ d ∣ n))).toFinset =
      n.divisors := by
    ext d
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Nat.mem_divisors]
    constructor
    · rintro ⟨_, _, hd⟩; exact ⟨hd, hn⟩
    · rintro ⟨hd, _⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd),
        Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn), hd⟩
  rw [← hto, Int.cast_list_sum, List.map_map,
    ← List.sum_toFinset (f := (Int.cast : ℤ → ℚ) ∘ fun d : ℕ ↦ εI (n / d) * ψI d * (d : ℤ) ^ m)
      hnd]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [hε, hψ]; simp

private lemma c1_eq (k : ℕ) : chi1Rat (k : ZMod 1) = (c1 k : ℚ) := by
  rw [chi1Rat_eq_one, Subsingleton.elim (k : ZMod 1) 1, map_one]; rfl
private lemma c3_eq (k : ℕ) : chiNeg3Rat (k : ZMod 3) = (c3 k : ℚ) := by
  rw [chiNeg3Rat_nat, c3]; split_ifs <;> simp
private lemma c4_eq (k : ℕ) : chiNeg4Rat (k : ZMod 4) = (c4 k : ℚ) := by
  rw [chiNeg4Rat_nat, c4]; split_ifs <;> simp
private lemma c12_eq (k : ℕ) : chi12Rat (k : ZMod 12) = (c12 k : ℚ) := by
  rw [chi12Rat_nat, c3_eq, c4_eq, c12]; push_cast; rfl

/-- Integer `(numerator, denominator)` pair for `2^(a+b) * alpha a b n` at `a + b ∈ {4, 6, 8}`. -/
private def alphaScaledPair (a b n : ℕ) : ℤ × ℤ :=
  if n = 0 then (0, 1) else
  if a % 2 = 0 then
    if 4 ∣ a + b then
      let k := (a + b) / 4; let s : ℤ := (-1) ^ ((a + 3 * b) / 4)
      let t : ℤ := (-3) ^ (a / 2); let den : ℤ := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)
      let cB : ℤ := if k = 1 then -24 else 240
      let sum := (s - 1) * ((t - 1) * sdZ (2 * k - 1) 4 c1 c1 n +
            (3 ^ (2 * k) - t) * sdZ (2 * k - 1) 12 c1 c1 n) +
        (2 ^ (2 * k) + 1 - s) * ((t - 1) * sdZ (2 * k - 1) 8 c1 c1 n +
            (3 ^ (2 * k) - t) * sdZ (2 * k - 1) 24 c1 c1 n) +
        (-(2 ^ (2 * k))) * ((t - 1) * sdZ (2 * k - 1) 16 c1 c1 n +
            (3 ^ (2 * k) - t) * sdZ (2 * k - 1) 48 c1 c1 n)
      (cB * sum, den)
    else
      let k := (a + b - 2) / 4; let s : ℤ := (-1) ^ ((a + 3 * b - 2) / 4)
      let t : ℤ := (-3) ^ (a / 2); let den : ℤ := 3 ^ (2 * k + 1) + 1
      let sum := (-(t - 1)) * (sdZ (2 * k) 2 c1 c4 n + s * sdZ (2 * k) 2 c4 c1 n) +
        (t - 1) * (sdZ (2 * k) 4 c1 c4 n + s * 2 ^ (2 * k) * sdZ (2 * k) 4 c4 c1 n) +
        (3 ^ (2 * k + 1) + t) * (sdZ (2 * k) 6 c1 c4 n - s * sdZ (2 * k) 6 c4 c1 n) +
        (-(3 ^ (2 * k + 1) + t)) *
          (sdZ (2 * k) 12 c1 c4 n - s * 2 ^ (2 * k) * sdZ (2 * k) 12 c4 c1 n)
      (-4 * sum, den)
  else
    if 4 ∣ a + b then
      let k := (a + b) / 4; let s : ℤ := (-1) ^ ((a + 3 * b - 2) / 4)
      let t : ℤ := (-3) ^ ((a - 1) / 2)
      let sum := (sdZ (2 * k - 1) 2 c1 c12 n - t * sdZ (2 * k - 1) 2 c3 c4 n) -
        (sdZ (2 * k - 1) 4 c1 c12 n + t * sdZ (2 * k - 1) 4 c3 c4 n) +
        s * (sdZ (2 * k - 1) 2 c4 c3 n - t * sdZ (2 * k - 1) 2 c12 c1 n) +
        s * 2 ^ (2 * k - 1) * (sdZ (2 * k - 1) 4 c4 c3 n + t * sdZ (2 * k - 1) 4 c12 c1 n)
      (-sum, 1)
    else
      let k := (a + b - 2) / 4; let s : ℤ := (-1) ^ ((a + 3 * b) / 4)
      let t : ℤ := (-3) ^ ((a - 1) / 2); let den : ℤ := 2 ^ (2 * k + 1) + 1
      let sum := (1 - s) * (sdZ (2 * k) 4 c1 c3 n - s * t * sdZ (2 * k) 4 c3 c1 n) +
        (2 ^ (2 * k + 1) - (1 - s)) * (sdZ (2 * k) 8 c1 c3 n - t * sdZ (2 * k) 8 c3 c1 n) -
        2 ^ (2 * k + 1) * (sdZ (2 * k) 16 c1 c3 n + t * sdZ (2 * k) 16 c3 c1 n)
      (-9 * sum, den)

/-- Integer `(numerator, denominator)` pair for `beta a b n` at `a + b ∈ {4, 6, 8}`. -/
private def betaPair (a b n : ℕ) : ℤ × ℤ :=
  if n = 0 then (1, 1) else
  if a % 2 = 0 then
    if 4 ∣ a + b then
      let k := (a + b) / 4; let s : ℤ := (-1) ^ ((a + 3 * b) / 4)
      let t : ℤ := (-3) ^ (a / 2); let den : ℤ := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)
      let cB : ℤ := if k = 1 then -24 else 240
      let sum := s * ((t - 1) * sigmaZ (2 * k - 1) c1 c1 n +
            (3 ^ (2 * k) - t) * sdZ (2 * k - 1) 3 c1 c1 n) +
        (-(1 + s)) * ((t - 1) * sdZ (2 * k - 1) 2 c1 c1 n +
            (3 ^ (2 * k) - t) * sdZ (2 * k - 1) 6 c1 c1 n) +
        2 ^ (2 * k) * ((t - 1) * sdZ (2 * k - 1) 4 c1 c1 n +
            (3 ^ (2 * k) - t) * sdZ (2 * k - 1) 12 c1 c1 n)
      (cB * sum, den)
    else
      let k := (a + b - 2) / 4; let s : ℤ := (-1) ^ ((a + 3 * b - 2) / 4)
      let t : ℤ := (-3) ^ (a / 2); let den : ℤ := 3 ^ (2 * k + 1) + 1
      let sum := (-(t - 1)) * (sigmaZ (2 * k) c1 c4 n + s * 2 ^ (2 * k) * sigmaZ (2 * k) c4 c1 n) +
        (3 ^ (2 * k + 1) + t) * (sdZ (2 * k) 3 c1 c4 n - s * 2 ^ (2 * k) * sdZ (2 * k) 3 c4 c1 n)
      (-4 * sum, den)
  else
    if 4 ∣ a + b then
      let k := (a + b) / 4; let s : ℤ := (-1) ^ ((a + 3 * b - 2) / 4)
      let t : ℤ := (-3) ^ ((a - 1) / 2)
      let sum := (sigmaZ (2 * k - 1) c1 c12 n + t * sigmaZ (2 * k - 1) c3 c4 n) +
        (-s * 2 ^ (2 * k - 1)) * (sigmaZ (2 * k - 1) c4 c3 n + t * sigmaZ (2 * k - 1) c12 c1 n)
      (-sum, 1)
    else
      let k := (a + b - 2) / 4; let s : ℤ := (-1) ^ ((a + 3 * b) / 4)
      let t : ℤ := (-3) ^ ((a - 1) / 2); let den : ℤ := 2 ^ (2 * k + 1) + 1
      let sum := (-s) * (sigmaZ (2 * k) c1 c3 n + t * sigmaZ (2 * k) c3 c1 n) +
        (1 + s) * (sdZ (2 * k) 2 c1 c3 n - s * t * sdZ (2 * k) 2 c3 c1 n) +
        2 ^ (2 * k + 1) * (sdZ (2 * k) 4 c1 c3 n + t * sdZ (2 * k) 4 c3 c1 n)
      (-9 * sum, den)

private lemma two_pow_mul_alpha_eq_pair {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hdom : (a + b = 4) ∨ (a + b = 6) ∨ (a + b = 8 ∧ Even a)) (n : ℕ) :
    (2 : ℚ) ^ (a + b) * alpha a b n =
      ((alphaScaledPair a b n).1 : ℚ) / ((alphaScaledPair a b n).2 : ℚ) := by
  have hab : Even (a + b) := by
    rcases hdom with h | h | ⟨h, _⟩ <;> rw [h] <;> decide
  rcases eq_or_ne n 0 with rfl | hn
  · simp [alpha_zero, alphaScaledPair]
  have hs1 (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chi1Rat chi1Rat (n / d) else 0) =
      (sdZ m d c1 c1 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chi1Rat chi1Rat c1 c1 c1_eq c1_eq]; split_ifs <;> simp
  have hs3l (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chi1Rat chiNeg3Rat (n / d) else 0) =
      (sdZ m d c1 c3 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chi1Rat chiNeg3Rat c1 c3 c1_eq c3_eq]; split_ifs <;> simp
  have hs3r (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chiNeg3Rat chi1Rat (n / d) else 0) =
      (sdZ m d c3 c1 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chiNeg3Rat chi1Rat c3 c1 c3_eq c1_eq]; split_ifs <;> simp
  have hs4l (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chi1Rat chiNeg4Rat (n / d) else 0) =
      (sdZ m d c1 c4 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chi1Rat chiNeg4Rat c1 c4 c1_eq c4_eq]; split_ifs <;> simp
  have hs4r (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chiNeg4Rat chi1Rat (n / d) else 0) =
      (sdZ m d c4 c1 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chiNeg4Rat chi1Rat c4 c1 c4_eq c1_eq]; split_ifs <;> simp
  have hs12_1 (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chi1Rat chi12Rat (n / d) else 0) =
      (sdZ m d c1 c12 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chi1Rat chi12Rat c1 c12 c1_eq c12_eq]; split_ifs <;> simp
  have hs12_34 (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chiNeg3Rat chiNeg4Rat (n / d) else 0) =
      (sdZ m d c3 c4 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chiNeg3Rat chiNeg4Rat c3 c4 c3_eq c4_eq]
    split_ifs <;> simp
  have hs12_43 (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chiNeg4Rat chiNeg3Rat (n / d) else 0) =
      (sdZ m d c4 c3 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chiNeg4Rat chiNeg3Rat c4 c3 c4_eq c3_eq]
    split_ifs <;> simp
  have hs12_12 (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chi12Rat chi1Rat (n / d) else 0) =
      (sdZ m d c12 c1 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chi12Rat chi1Rat c12 c1 c12_eq c1_eq]; split_ifs <;> simp
  by_cases ha : Even a
  · have ha2 : a % 2 = 0 := Nat.even_iff.mp ha
    by_cases h4 : 4 ∣ a + b
    · rw [alpha_of_even_four_dvd hab4 ha h4 hn, alphaScaledPair,
        ite_eq_right_iff.mpr (absurd · hn), ite_eq_left_iff.mpr (fun h ↦ absurd ha2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h4 h)]
      simp only [hs1]
      rcases hdom with h | h | ⟨h, _⟩
      · simp only [h, ite_true]
        rw [show (4 : ℕ) / 4 = 1 by rfl, mul_one, chi1Rat_generalizedBernoulli_two]
        push_cast; ring
      · omega
      · simp only [h, show (8 : ℕ) / 4 = 2 by rfl, show 2 * 2 = 4 by rfl,
          show (2 : ℕ) ≠ 1 by decide, ite_false, chi1Rat_generalizedBernoulli_four]
        push_cast; ring
    · have hab6 : a + b = 6 := by rcases hdom with h | h | ⟨h, _⟩ <;> omega
      rw [alpha_of_even_not_four_dvd hab4 hab ha h4 hn, alphaScaledPair,
        ite_eq_right_iff.mpr (absurd · hn), ite_eq_left_iff.mpr (fun h ↦ absurd ha2 h),
        ite_eq_right_iff.mpr (absurd · h4)]
      simp only [hs4l, hs4r, hab6, show (6 - 2 : ℕ) / 4 = 1 by rfl, show 2 * 1 + 1 = 3 by rfl,
        chiNeg4Rat_generalizedBernoulli_three]
      push_cast; ring
  · have ha' := Nat.not_even_iff_odd.mp ha
    have ha2 : a % 2 ≠ 0 := fun h ↦ ha (Nat.even_iff.mpr h)
    by_cases h4 : 4 ∣ a + b
    · have hab4' : a + b = 4 := by
        rcases hdom with h | h | ⟨_, hae⟩
        · exact h
        · omega
        · exact absurd hae ha
      rw [alpha_of_odd_four_dvd hab4 ha' h4 hn, alphaScaledPair,
        ite_eq_right_iff.mpr (absurd · hn), ite_eq_right_iff.mpr (absurd · ha2),
        ite_eq_left_iff.mpr (fun h ↦ absurd h4 h)]
      simp only [hs12_1, hs12_34, hs12_43, hs12_12, hab4']
      rw [show (4 : ℕ) / 4 = 1 by rfl, mul_one, chi12Rat_generalizedBernoulli_two]
      push_cast; ring
    · have hab6 : a + b = 6 := by rcases hdom with h | h | ⟨h, _⟩ <;> omega
      rw [alpha_of_odd_not_four_dvd hab4 hab ha' h4 hn, alphaScaledPair,
        ite_eq_right_iff.mpr (absurd · hn), ite_eq_right_iff.mpr (absurd · ha2),
        ite_eq_right_iff.mpr (absurd · h4)]
      simp only [hs3l, hs3r, hab6, show (6 - 2 : ℕ) / 4 = 1 by rfl, show 2 * 1 + 1 = 3 by rfl,
        chiNeg3Rat_generalizedBernoulli_three]
      push_cast; ring

private lemma beta_eq_pair {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hdom : (a + b = 4) ∨ (a + b = 6) ∨ (a + b = 8 ∧ Even a)) (n : ℕ) :
    beta a b n = ((betaPair a b n).1 : ℚ) / ((betaPair a b n).2 : ℚ) := by
  have hab : Even (a + b) := by
    rcases hdom with h | h | ⟨h, _⟩ <;> rw [h] <;> decide
  rcases eq_or_ne n 0 with rfl | hn
  · simp [beta_zero hab4 hab, betaPair]
  have hs1 (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chi1Rat chi1Rat (n / d) else 0) =
      (sdZ m d c1 c1 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chi1Rat chi1Rat c1 c1 c1_eq c1_eq]; split_ifs <;> simp
  have hs3l (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chi1Rat chiNeg3Rat (n / d) else 0) =
      (sdZ m d c1 c3 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chi1Rat chiNeg3Rat c1 c3 c1_eq c3_eq]; split_ifs <;> simp
  have hs3r (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chiNeg3Rat chi1Rat (n / d) else 0) =
      (sdZ m d c3 c1 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chiNeg3Rat chi1Rat c3 c1 c3_eq c1_eq]; split_ifs <;> simp
  have hs4l (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chi1Rat chiNeg4Rat (n / d) else 0) =
      (sdZ m d c1 c4 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chi1Rat chiNeg4Rat c1 c4 c1_eq c4_eq]; split_ifs <;> simp
  have hs4r (m d : ℕ) : (if d ∣ n then sigmaTwistedRat m chiNeg4Rat chi1Rat (n / d) else 0) =
      (sdZ m d c4 c1 n : ℚ) := by
    rw [sdZ, sigmaTwistedRat_eq_sigmaZ m chiNeg4Rat chi1Rat c4 c1 c4_eq c1_eq]; split_ifs <;> simp
  have hg1 (m : ℕ) := sigmaTwistedRat_eq_sigmaZ m chi1Rat chi1Rat c1 c1 c1_eq c1_eq n
  have hg3l (m : ℕ) := sigmaTwistedRat_eq_sigmaZ m chi1Rat chiNeg3Rat c1 c3 c1_eq c3_eq n
  have hg3r (m : ℕ) := sigmaTwistedRat_eq_sigmaZ m chiNeg3Rat chi1Rat c3 c1 c3_eq c1_eq n
  have hg4l (m : ℕ) := sigmaTwistedRat_eq_sigmaZ m chi1Rat chiNeg4Rat c1 c4 c1_eq c4_eq n
  have hg4r (m : ℕ) := sigmaTwistedRat_eq_sigmaZ m chiNeg4Rat chi1Rat c4 c1 c4_eq c1_eq n
  have hg12_1 (m : ℕ) := sigmaTwistedRat_eq_sigmaZ m chi1Rat chi12Rat c1 c12 c1_eq c12_eq n
  have hg12_34 (m : ℕ) := sigmaTwistedRat_eq_sigmaZ m chiNeg3Rat chiNeg4Rat c3 c4 c3_eq c4_eq n
  have hg12_43 (m : ℕ) := sigmaTwistedRat_eq_sigmaZ m chiNeg4Rat chiNeg3Rat c4 c3 c4_eq c3_eq n
  have hg12_12 (m : ℕ) := sigmaTwistedRat_eq_sigmaZ m chi12Rat chi1Rat c12 c1 c12_eq c1_eq n
  by_cases ha : Even a
  · have ha2 : a % 2 = 0 := Nat.even_iff.mp ha
    by_cases h4 : 4 ∣ a + b
    · rw [beta_of_even_four_dvd hab4 ha h4 hn, betaPair, ite_eq_right_iff.mpr (absurd · hn),
        ite_eq_left_iff.mpr (fun h ↦ absurd ha2 h), ite_eq_left_iff.mpr (fun h ↦ absurd h4 h)]
      simp only [hs1, hg1]
      rcases hdom with h | h | ⟨h, _⟩
      · have hk : (a + b) / 4 = 1 := by omega
        simp only [hk, mul_one, ite_true, chi1Rat_generalizedBernoulli_two]
        push_cast; ring
      · omega
      · have hk : (a + b) / 4 = 2 := by omega
        simp only [hk, show 2 * 2 = 4 by rfl, show (2 : ℕ) ≠ 1 by decide, ite_false,
          chi1Rat_generalizedBernoulli_four]
        push_cast; ring
    · have hk : (a + b - 2) / 4 = 1 := by rcases hdom with h | h | ⟨h, _⟩ <;> omega
      rw [beta_of_even_not_four_dvd hab4 hab ha h4 hn, betaPair,
        ite_eq_right_iff.mpr (absurd · hn), ite_eq_left_iff.mpr (fun h ↦ absurd ha2 h),
        ite_eq_right_iff.mpr (absurd · h4)]
      simp only [hs4l, hs4r, hg4l, hg4r, hk, show 2 * 1 + 1 = 3 by rfl,
        chiNeg4Rat_generalizedBernoulli_three]
      push_cast; ring
  · have ha' := Nat.not_even_iff_odd.mp ha
    have ha2 : a % 2 ≠ 0 := fun h ↦ ha (Nat.even_iff.mpr h)
    by_cases h4 : 4 ∣ a + b
    · have hk : (a + b) / 4 = 1 := by
        rcases hdom with h | h | ⟨_, hae⟩
        · omega
        · omega
        · exact absurd hae ha
      rw [beta_of_odd_four_dvd hab4 ha' h4 hn, betaPair,
        ite_eq_right_iff.mpr (absurd · hn), ite_eq_right_iff.mpr (absurd · ha2),
        ite_eq_left_iff.mpr (fun h ↦ absurd h4 h)]
      simp only [hg12_1, hg12_34, hg12_43, hg12_12, hk, mul_one, one_mul,
        chi12Rat_generalizedBernoulli_two]
      push_cast; ring
    · have hk : (a + b - 2) / 4 = 1 := by rcases hdom with h | h | ⟨h, _⟩ <;> omega
      rw [beta_of_odd_not_four_dvd hab4 hab ha' h4 hn, betaPair,
        ite_eq_right_iff.mpr (absurd · hn), ite_eq_right_iff.mpr (absurd · ha2),
        ite_eq_right_iff.mpr (absurd · h4)]
      simp only [hs3l, hs3r, hg3l, hg3r, hk, show 2 * 1 + 1 = 3 by rfl,
        chiNeg3Rat_generalizedBernoulli_three]
      push_cast; ring

/-! ### Vanishing of Cusp Parts for the Eight Small Pairs -/

private def checkCoeffs (f : ℕ → ℤ × ℤ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, i, [] =>
      let p := f i
      decide (p.2 ≠ 0) && decide (p.1 = 0) && checkCoeffs f fuel (i + 1) []
  | fuel + 1, i, c :: cs =>
      let p := f i
      decide (p.2 ≠ 0) && decide ((c : ℤ) * p.2 = p.1) && checkCoeffs f fuel (i + 1) cs

private lemma checkCoeffs_spec (f : ℕ → ℤ × ℤ) (fuel i : ℕ) (L : List ℕ)
    (h : checkCoeffs f fuel i L = true) (j : ℕ) (hj : j < fuel) :
    (f (i + j)).2 ≠ 0 ∧ (L.getD j 0 : ℤ) * (f (i + j)).2 = (f (i + j)).1 := by
  induction fuel generalizing i L j with
  | zero => omega
  | succ fuel ih =>
    cases L with
    | nil =>
      simp only [checkCoeffs, Bool.and_eq_true, decide_eq_true_eq] at h
      cases j with
      | zero => simpa using And.intro h.1.1 (by simp [h.1.2])
      | succ k =>
        have hrec := ih (i + 1) [] h.2 k (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
    | cons c cs =>
      simp only [checkCoeffs, Bool.and_eq_true, decide_eq_true_eq] at h
      cases j with
      | zero => simpa using h.1
      | succ k =>
        have hrec := ih (i + 1) cs h.2 k (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private lemma psi8ModForm_eq_psi8Eis_of_check {a b M : ℕ} (hab4 : 4 ≤ a + b)
    (hdom : (a + b = 4) ∨ (a + b = 6) ∨ (a + b = 8 ∧ Even a))
    (hab : Even (a + b))
    (hM : (((a + b : ℤ) / 2 + (a + b : ℤ) / 2) * 96).toNat / 12 ≤ 2 * M + 1)
    (hchk : checkCoeffs (alphaScaledPair a b) (M + 1) 0 (psiList a b M) = true) :
    psi8ModForm a b hab = psi8Eis a b hab4 hab := by
  rw [← sub_eq_zero]
  refine eq_zero_of_qExpansion_le_of_char_sq_one (targetChar48_toUnitHom_sq hab)
    (Submodule.sub_mem _ (psi8ModForm_mem_modFormCharSpace a b hab)
      (psi8Eis_mem_modFormCharSpace a b hab4 hab)) M (by rw [index_Gamma0_48]; exact hM)
    fun i hi ↦ ?_
  have h2 : (2 : ℂ) ^ (a + b) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h2
  rw [mul_zero, ← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map 48), map_sub,
    TauCeti.ModularForm.qExpansionLinearMap_apply,
    TauCeti.ModularForm.qExpansionLinearMap_apply, map_sub, mul_sub, sub_eq_zero,
    qExpansion_psi8ModForm_coeff, qExpansion_psi8Eis_coeff,
    NStar_eq_psiList_getD a b M i hi]
  obtain ⟨hden, heq⟩ := by simpa using checkCoeffs_spec _ (M + 1) 0 _ hchk i (Nat.lt_succ_of_le hi)
  have hrat : ((psiList a b M).getD i 0 : ℚ) = (2 : ℚ) ^ (a + b) * alpha a b i := by
    rw [two_pow_mul_alpha_eq_pair hab4 hdom i]
    have hden' : ((alphaScaledPair a b i).2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden
    exact (eq_div_iff hden').mpr (by exact_mod_cast heq)
  exact_mod_cast hrat

private lemma phiModForm_eq_phiEis_of_check {a b M : ℕ} (hab4 : 4 ≤ a + b)
    (hdom : (a + b = 4) ∨ (a + b = 6) ∨ (a + b = 8 ∧ Even a))
    (hab : Even (a + b))
    (hM : (((a + b : ℤ) / 2 + (a + b : ℤ) / 2) * 24).toNat / 12 ≤ 2 * M + 1)
    (hchk : checkCoeffs (betaPair a b) (M + 1) 0 (phiList a b M) = true) :
    phiModForm a b hab = phiEis a b hab4 hab := by
  rw [← sub_eq_zero]
  refine eq_zero_of_qExpansion_le_of_char_sq_one (targetChar12_toUnitHom_sq hab)
    (Submodule.sub_mem _ (phiModForm_mem_modFormCharSpace a b hab)
      (phiEis_mem_modFormCharSpace a b hab4 hab)) M (by rw [index_Gamma0_12]; exact hM)
    fun i hi ↦ ?_
  rw [← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map 12), map_sub,
    TauCeti.ModularForm.qExpansionLinearMap_apply,
    TauCeti.ModularForm.qExpansionLinearMap_apply, map_sub, sub_eq_zero,
    qExpansion_phiModForm_coeff, qExpansion_phiEis_coeff,
    N_eq_phiList_getD a b M i hi]
  obtain ⟨hden, heq⟩ := by simpa using checkCoeffs_spec _ (M + 1) 0 _ hchk i (Nat.lt_succ_of_le hi)
  have hrat : ((phiList a b M).getD i 0 : ℚ) = beta a b i := by
    rw [beta_eq_pair hab4 hdom i]
    have hden' : ((betaPair a b i).2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden
    exact (eq_div_iff hden').mpr (by exact_mod_cast heq)
  exact_mod_cast hrat

/-- The cusp part of `Ψ₈(z)^4` vanishes identically. -/
theorem psi8ModForm_eq_psi8Eis_4_0 :
    psi8ModForm 4 0 (by decide) = psi8Eis 4 0 (by decide) (by decide) :=
  psi8ModForm_eq_psi8Eis_of_check (M := 16) (by decide) (Or.inl rfl) (by decide) (by decide)
    (by decide)

/-- The cusp part of `φ(z)^4` vanishes identically. -/
theorem phiModForm_eq_phiEis_4_0 :
    phiModForm 4 0 (by decide) = phiEis 4 0 (by decide) (by decide) :=
  phiModForm_eq_phiEis_of_check (M := 4) (by decide) (Or.inl rfl) (by decide) (by decide)
    (by decide)

/-- The cusp part of `Ψ₈(z)^2 Ψ₈(3z)^2` vanishes identically. -/
theorem psi8ModForm_eq_psi8Eis_2_2 :
    psi8ModForm 2 2 (by decide) = psi8Eis 2 2 (by decide) (by decide) :=
  psi8ModForm_eq_psi8Eis_of_check (M := 16) (by decide) (Or.inl rfl) (by decide) (by decide)
    (by decide)

/-- The cusp part of `φ(z)^2 φ(3z)^2` vanishes identically. -/
theorem phiModForm_eq_phiEis_2_2 :
    phiModForm 2 2 (by decide) = phiEis 2 2 (by decide) (by decide) :=
  phiModForm_eq_phiEis_of_check (M := 4) (by decide) (Or.inl rfl) (by decide) (by decide)
    (by decide)

/-- The cusp part of `Ψ₈(z)^3 Ψ₈(3z)` vanishes identically. -/
theorem psi8ModForm_eq_psi8Eis_3_1 :
    psi8ModForm 3 1 (by decide) = psi8Eis 3 1 (by decide) (by decide) :=
  psi8ModForm_eq_psi8Eis_of_check (M := 16) (by decide) (Or.inl rfl) (by decide) (by decide)
    (by decide)

/-- The cusp part of `φ(z)^3 φ(3z)` vanishes identically. -/
theorem phiModForm_eq_phiEis_3_1 :
    phiModForm 3 1 (by decide) = phiEis 3 1 (by decide) (by decide) :=
  phiModForm_eq_phiEis_of_check (M := 4) (by decide) (Or.inl rfl) (by decide) (by decide)
    (by decide)

/-- The cusp part of `Ψ₈(z) Ψ₈(3z)^3` vanishes identically. -/
theorem psi8ModForm_eq_psi8Eis_1_3 :
    psi8ModForm 1 3 (by decide) = psi8Eis 1 3 (by decide) (by decide) :=
  psi8ModForm_eq_psi8Eis_of_check (M := 16) (by decide) (Or.inl rfl) (by decide) (by decide)
    (by decide)

/-- The cusp part of `φ(z) φ(3z)^3` vanishes identically. -/
theorem phiModForm_eq_phiEis_1_3 :
    phiModForm 1 3 (by decide) = phiEis 1 3 (by decide) (by decide) :=
  phiModForm_eq_phiEis_of_check (M := 4) (by decide) (Or.inl rfl) (by decide) (by decide)
    (by decide)

/-- The cusp part of `Ψ₈(z)^6` vanishes identically. -/
theorem psi8ModForm_eq_psi8Eis_6_0 :
    psi8ModForm 6 0 (by decide) = psi8Eis 6 0 (by decide) (by decide) :=
  psi8ModForm_eq_psi8Eis_of_check (M := 24) (by decide) (Or.inr (Or.inl rfl)) (by decide)
    (by decide) (by decide)

/-- The cusp part of `φ(z)^6` vanishes identically. -/
theorem phiModForm_eq_phiEis_6_0 :
    phiModForm 6 0 (by decide) = phiEis 6 0 (by decide) (by decide) :=
  phiModForm_eq_phiEis_of_check (M := 6) (by decide) (Or.inr (Or.inl rfl)) (by decide) (by decide)
    (by decide)

/-- The cusp part of `Ψ₈(z)^5 Ψ₈(3z)` vanishes identically. -/
theorem psi8ModForm_eq_psi8Eis_5_1 :
    psi8ModForm 5 1 (by decide) = psi8Eis 5 1 (by decide) (by decide) :=
  psi8ModForm_eq_psi8Eis_of_check (M := 24) (by decide) (Or.inr (Or.inl rfl)) (by decide)
    (by decide) (by decide)

/-- The cusp part of `φ(z)^5 φ(3z)` vanishes identically. -/
theorem phiModForm_eq_phiEis_5_1 :
    phiModForm 5 1 (by decide) = phiEis 5 1 (by decide) (by decide) :=
  phiModForm_eq_phiEis_of_check (M := 6) (by decide) (Or.inr (Or.inl rfl)) (by decide) (by decide)
    (by decide)

/-- The cusp part of `Ψ₈(z) Ψ₈(3z)^5` vanishes identically. -/
theorem psi8ModForm_eq_psi8Eis_1_5 :
    psi8ModForm 1 5 (by decide) = psi8Eis 1 5 (by decide) (by decide) :=
  psi8ModForm_eq_psi8Eis_of_check (M := 24) (by decide) (Or.inr (Or.inl rfl)) (by decide)
    (by decide) (by decide)

/-- The cusp part of `φ(z) φ(3z)^5` vanishes identically. -/
theorem phiModForm_eq_phiEis_1_5 :
    phiModForm 1 5 (by decide) = phiEis 1 5 (by decide) (by decide) :=
  phiModForm_eq_phiEis_of_check (M := 6) (by decide) (Or.inr (Or.inl rfl)) (by decide) (by decide)
    (by decide)

/-- The cusp part of `Ψ₈(z)^8` vanishes identically. -/
theorem psi8ModForm_eq_psi8Eis_8_0 :
    psi8ModForm 8 0 (by decide) = psi8Eis 8 0 (by decide) (by decide) :=
  psi8ModForm_eq_psi8Eis_of_check (M := 32) (by decide) (Or.inr (Or.inr ⟨rfl, by decide⟩))
    (by decide) (by decide) (by decide)

/-- The cusp part of `φ(z)^8` vanishes identically. -/
theorem phiModForm_eq_phiEis_8_0 :
    phiModForm 8 0 (by decide) = phiEis 8 0 (by decide) (by decide) :=
  phiModForm_eq_phiEis_of_check (M := 8) (by decide) (Or.inr (Or.inr ⟨rfl, by decide⟩))
    (by decide) (by decide) (by decide)

/-- Extracting the exact identity `N*(a, b; m) = 2^{a+b} αₘ` from `psi8ModForm = psi8Eis`. -/
theorem NStar_eq_two_pow_mul_alpha_of_eq {a b : ℕ} {hab4 : 4 ≤ a + b} {hab : Even (a + b)}
    (h : psi8ModForm a b hab = psi8Eis a b hab4 hab) (m : ℕ) :
    (NStar a b m : ℚ) = (2 : ℚ) ^ (a + b) * alpha a b m := by
  have hq := congrArg (fun f : ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) ↦
    (2 : ℂ) ^ (a + b) * (qExpansion 1 f).coeff m) h
  rw [qExpansion_psi8ModForm_coeff, qExpansion_psi8Eis_coeff] at hq
  exact_mod_cast hq

/-- Extracting the exact identity `N(a, b; m) = βₘ` from `phiModForm = phiEis`. -/
theorem N_eq_beta_of_eq {a b : ℕ} {hab4 : 4 ≤ a + b} {hab : Even (a + b)}
    (h : phiModForm a b hab = phiEis a b hab4 hab) (m : ℕ) :
    (N a b m : ℚ) = beta a b m := by
  have hq := congrArg
    (fun f : ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) ↦ (qExpansion 1 f).coeff m)
    h
  rw [qExpansion_phiModForm_coeff, qExpansion_phiEis_coeff] at hq
  exact_mod_cast hq

end Papers.arxiv_2107_00787
