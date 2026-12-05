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

public import Papers.arxiv_2107_00787.ThetaModular
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.Twist.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# General `(a, b)` Generating Modular Forms and Proposition 1.3 (`gen`)

This module constructs the general `(a, b)` modular forms `φ(z)^a φ(3z)^b` and
`Ψ₈(z)^a Ψ₈(3z)^b` for even `a + b`, computes their `q`-expansions, proves that additive
`ZMod 8` twists preserve nebentypus characters (because `d² = 1` in `(ZMod 8)ˣ`), and establishes
Proposition 1.3 (`gen`) of Akbary and Aygin (`arXiv:2107.00787`).

## Main declarations

* `Papers.arxiv_2107_00787.targetChar12`, `Papers.arxiv_2107_00787.targetChar48`:
  nebentypus characters at levels `12` and `48` matching `(2.4)` and `(2.5)`.
* `Papers.arxiv_2107_00787.phiModForm`, `Papers.arxiv_2107_00787.psi8ModForm`:
  general `(a, b)` modular forms of weight `(a + b) / 2` for even `a + b`, with `q`-expansions
  `qExpansion_phiModForm_coeff` and `qExpansion_psi8ModForm_coeff`.
* `Papers.arxiv_2107_00787.twist_modFormCharSpace_zmod8`: any `ZMod 8` additive twist preserves
  the nebentypus character (pulled back to level `L`), bypassing the multiplicative-character
  step at `main.tex:1010` via Fourier inversion on `ZMod 8`.
* `Papers.arxiv_2107_00787.fNStarModForm`, `Papers.arxiv_2107_00787.fNModForm`,
  `Papers.arxiv_2107_00787.fNTildeModForm`, `Papers.arxiv_2107_00787.prop_gen_i`,
  `Papers.arxiv_2107_00787.prop_gen_ii`, `Papers.arxiv_2107_00787.prop_gen_iii`:
  generating modular forms and Proposition 1.3 (`gen`).
-/

public section

open Complex Real Filter Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open CongruenceSubgroup
open scoped BigOperators MatrixGroups ModularForm Pointwise UpperHalfPlane

namespace Papers.arxiv_2107_00787

/-! ### Helper lemmas for characters and modular operations -/

private lemma sq_eq_one_of_isQuadratic {n : ℕ} {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsQuadratic) : χ ^ 2 = 1 := by
  refine MulChar.ext' fun x ↦ ?_
  by_cases hx : IsUnit x
  · have hne : χ x ≠ 0 := MulChar.apply_ne_zero_iff.mpr hx
    rcases hχ x with h | h | h
    · exact absurd h hne
    · rw [sq, MulChar.mul_apply, h, mul_one, MulChar.one_apply hx]
    · rw [sq, MulChar.mul_apply, h, MulChar.one_apply hx]; norm_num
  · simp [MulChar.map_nonunit _ hx]

private lemma toUnitHom_mul {n : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ n) :
    (χ₁ * χ₂).toUnitHom = χ₁.toUnitHom * χ₂.toUnitHom := by
  ext x; simp

private lemma toUnitHom_pow {n : ℕ} (χ : DirichletCharacter ℂ n) (k : ℕ) :
    (χ ^ k).toUnitHom = χ.toUnitHom ^ k := by
  induction k with
  | zero => ext x; simp
  | succ k ih => rw [pow_succ, pow_succ, toUnitHom_mul, ih]

private lemma chiNeg4_changeLevel_pow_toUnitHom {N : ℕ} (h4 : 4 ∣ N) (k : ℕ) :
    (chiNeg4.changeLevel h4).toUnitHom ^ k =
      if Even k then 1 else (chiNeg4.changeLevel h4).toUnitHom := by
  have hsq : (chiNeg4.changeLevel h4).toUnitHom ^ 2 = 1 := by
    rw [← toUnitHom_pow, ← map_pow, sq_eq_one_of_isQuadratic chiNeg4_isQuadratic, map_one]
    ext x; simp
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    obtain ⟨m, rfl⟩ := hk
    rw [← two_mul m, pow_mul, hsq, one_pow]
  · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    obtain ⟨m, rfl⟩ := hk
    rw [pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]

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
  ext τ
  simp [mul_assoc, mul_left_comm]

private lemma pow_mem_modFormCharSpace {N : ℕ} {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ TauCeti.modFormCharSpace k χ) (n : ℕ) :
    f.pow n ∈ TauCeti.modFormCharSpace ((n : ℤ) * k) (χ ^ n) := by
  rw [TauCeti.mem_modFormCharSpace_iff_nebentypus] at hf ⊢
  intro A
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.coe_pow, ModularForm.pow_slash_SL2, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, hf A]
  ext τ
  simp [mul_pow]

private lemma mcast_mem_modFormCharSpace {N : ℕ} {k₁ k₂ : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    (h : k₁ = k₂) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k₁}
    (hf : f ∈ TauCeti.modFormCharSpace k₁ χ) :
    ModularForm.mcast h f ∈ TauCeti.modFormCharSpace k₂ χ := by
  subst h
  exact hf

private lemma even_add_weight_eq {a b : ℕ} (ha : Even a) (hab : Even (a + b)) :
    (a / 2 : ℤ) * 1 + (b / 2 : ℤ) * 1 = (a + b : ℤ) / 2 := by
  have hb : Even b := (Nat.even_add.mp hab).mp ha
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  omega

private lemma odd_add_weight_eq {a b : ℕ} (ha : ¬ Even a) (hab : Even (a + b)) :
    1 + ((↑((a - 1) / 2) : ℤ) * 1 + (↑((b - 1) / 2) : ℤ) * 1) = (a + b : ℤ) / 2 := by
  have hao : Odd a := Nat.not_even_iff_odd.mp ha
  have hbo : Odd b := Nat.not_even_iff_odd.mp (fun hb ↦ ha ((Nat.even_add.mp hab).mpr hb))
  obtain ⟨u, rfl⟩ := hao
  obtain ⟨v, rfl⟩ := hbo
  omega

/-! ### General `(a, b)` modular forms (equations (2.4) and (2.5)) -/

/-- Nebentypus character at level `12` matching `(2.5)` (`main.tex:997-1003`). -/
noncomputable def targetChar12 (a b : ℕ) : DirichletCharacter ℂ 12 :=
  if Even a then
    if 4 ∣ a + b then chi1.changeLevel (by decide : 1 ∣ 12)
    else chiNeg4.changeLevel (by decide : 4 ∣ 12)
  else
    if 4 ∣ a + b then chi12
    else chiNeg3.changeLevel (by decide : 3 ∣ 12)

/-- Nebentypus character at level `48` matching `(2.4)` (`main.tex:987-993`). -/
noncomputable def targetChar48 (a b : ℕ) : DirichletCharacter ℂ 48 :=
  (targetChar12 a b).changeLevel (by decide : 12 ∣ 48)

/-- `targetChar48` is the level change of `targetChar12` from `12` to `48`. -/
theorem targetChar48_eq_changeLevel (a b : ℕ) :
    targetChar48 a b = (targetChar12 a b).changeLevel (by decide : 12 ∣ 48) := by
  rw [targetChar48]

private lemma general_modForm_apply {N : ℕ} {F1 F3 F13 : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1}
    {z : ℍ} {v1 v3 : ℂ} (hF1 : F1 z = v1 ^ 2) (hF3 : F3 z = v3 ^ 2) (hF13 : F13 z = v1 * v3)
    (a b : ℕ) (hab : Even (a + b)) :
    (if ha : Even a then
      ((F1.pow (a / 2)).mul (F3.pow (b / 2))).mcast (even_add_weight_eq ha hab)
    else
      (F13.mul ((F1.pow ((a - 1) / 2)).mul (F3.pow ((b - 1) / 2)))).mcast
        (odd_add_weight_eq ha hab)) z = v1 ^ a * v3 ^ b := by
  split_ifs with ha
  · have hb : Even b := (Nat.even_add.mp hab).mp ha
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    rw [ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, ModularForm.coe_pow,
      ModularForm.coe_pow]
    simp only [Pi.pow_apply, hF1, hF3, show (u + u) / 2 = u by omega,
      show (v + v) / 2 = v by omega]
    rw [← pow_mul, ← pow_mul, ← two_mul u, ← two_mul v]
  · have hao : Odd a := Nat.not_even_iff_odd.mp ha
    have hbo : Odd b := Nat.not_even_iff_odd.mp (fun hb ↦ ha ((Nat.even_add.mp hab).mpr hb))
    obtain ⟨u, rfl⟩ := hao
    obtain ⟨v, rfl⟩ := hbo
    rw [ModularForm.mcast_apply, ModularForm.coe_mul, ModularForm.coe_mul, Pi.mul_apply,
      Pi.mul_apply, ModularForm.coe_pow, ModularForm.coe_pow]
    simp only [Pi.pow_apply, hF1, hF3, hF13, show (2 * u + 1 - 1) / 2 = u by omega,
      show (2 * v + 1 - 1) / 2 = v by omega]
    rw [← pow_mul, ← pow_mul, pow_succ', pow_succ']
    ring

private lemma general_modForm_mem_modFormCharSpace {N : ℕ} (h3 : 3 ∣ N) (h4 : 4 ∣ N)
    (h12 : 12 ∣ N) {F1 F3 F13 : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1}
    (hF1 : F1 ∈ TauCeti.modFormCharSpace 1 (chiNeg4.changeLevel h4).toUnitHom)
    (hF3 : F3 ∈ TauCeti.modFormCharSpace 1 (chiNeg4.changeLevel h4).toUnitHom)
    (hF13 : F13 ∈ TauCeti.modFormCharSpace 1 (chiNeg3.changeLevel h3).toUnitHom)
    (a b : ℕ) (hab : Even (a + b)) :
    (if ha : Even a then
      ((F1.pow (a / 2)).mul (F3.pow (b / 2))).mcast (even_add_weight_eq ha hab)
    else
      (F13.mul ((F1.pow ((a - 1) / 2)).mul (F3.pow ((b - 1) / 2)))).mcast
        (odd_add_weight_eq ha hab)) ∈
      TauCeti.modFormCharSpace ((a + b : ℤ) / 2)
        ((targetChar12 a b).changeLevel h12).toUnitHom := by
  rw [targetChar12]
  split_ifs with ha h4ab h4ab
  · refine mcast_mem_modFormCharSpace _ ?_
    have hmem := mul_mem_modFormCharSpace (pow_mem_modFormCharSpace hF1 (a / 2))
      (pow_mem_modFormCharSpace hF3 (b / 2))
    have hev : Even (a / 2 + b / 2) := by
      have hb : Even b := (Nat.even_add.mp hab).mp ha
      obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb
      rw [Nat.even_iff] at *; omega
    have hchar : (chiNeg4.changeLevel h4).toUnitHom ^ (a / 2) *
        (chiNeg4.changeLevel h4).toUnitHom ^ (b / 2) =
        ((chi1.changeLevel (by decide : 1 ∣ 12)).changeLevel h12).toUnitHom := by
      rw [← pow_add, chiNeg4_changeLevel_pow_toUnitHom _ _,
        ite_eq_left_iff.mpr (fun h ↦ absurd hev h), chi1_eq_one, map_one, map_one]
      ext x; simp
    rwa [hchar] at hmem
  · refine mcast_mem_modFormCharSpace _ ?_
    have hmem := mul_mem_modFormCharSpace (pow_mem_modFormCharSpace hF1 (a / 2))
      (pow_mem_modFormCharSpace hF3 (b / 2))
    have hodd : ¬ Even (a / 2 + b / 2) := by
      have hb : Even b := (Nat.even_add.mp hab).mp ha
      obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb
      intro he; obtain ⟨w, hw⟩ := he; apply h4ab; refine ⟨w, by omega⟩
    have hchar : (chiNeg4.changeLevel h4).toUnitHom ^ (a / 2) *
        (chiNeg4.changeLevel h4).toUnitHom ^ (b / 2) =
        ((chiNeg4.changeLevel (by decide : 4 ∣ 12)).changeLevel h12).toUnitHom := by
      rw [← pow_add, chiNeg4_changeLevel_pow_toUnitHom _ _,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), ← DirichletCharacter.changeLevel_trans]
    rwa [hchar] at hmem
  · refine mcast_mem_modFormCharSpace _ ?_
    have hmem := mul_mem_modFormCharSpace hF13 (mul_mem_modFormCharSpace
      (pow_mem_modFormCharSpace hF1 ((a - 1) / 2)) (pow_mem_modFormCharSpace hF3 ((b - 1) / 2)))
    have hodd : ¬ Even ((a - 1) / 2 + (b - 1) / 2) := by
      have hao := Nat.not_even_iff_odd.mp ha
      have hbo := Nat.not_even_iff_odd.mp (fun hb ↦ ha ((Nat.even_add.mp hab).mpr hb))
      obtain ⟨u, rfl⟩ := hao; obtain ⟨v, rfl⟩ := hbo
      obtain ⟨w, hw⟩ := h4ab
      intro he; obtain ⟨z, hz⟩ := he; omega
    have hchar : (chiNeg3.changeLevel h3).toUnitHom * ((chiNeg4.changeLevel h4).toUnitHom ^
          ((a - 1) / 2) * (chiNeg4.changeLevel h4).toUnitHom ^ ((b - 1) / 2)) =
        (chi12.changeLevel h12).toUnitHom := by
      rw [← pow_add, chiNeg4_changeLevel_pow_toUnitHom _ _,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), ← toUnitHom_mul,
        ← chiNeg3_mul_chiNeg4, map_mul, ← DirichletCharacter.changeLevel_trans,
        ← DirichletCharacter.changeLevel_trans]
    rwa [hchar] at hmem
  · refine mcast_mem_modFormCharSpace _ ?_
    have hmem := mul_mem_modFormCharSpace hF13 (mul_mem_modFormCharSpace
      (pow_mem_modFormCharSpace hF1 ((a - 1) / 2)) (pow_mem_modFormCharSpace hF3 ((b - 1) / 2)))
    have hev : Even ((a - 1) / 2 + (b - 1) / 2) := by
      have hao := Nat.not_even_iff_odd.mp ha
      have hbo := Nat.not_even_iff_odd.mp (fun hb ↦ ha ((Nat.even_add.mp hab).mpr hb))
      obtain ⟨u, rfl⟩ := hao; obtain ⟨v, rfl⟩ := hbo
      rcases Nat.even_or_odd (u + v) with h | h
      · simpa [show (2 * u + 1 - 1) / 2 = u by omega,
          show (2 * v + 1 - 1) / 2 = v by omega] using h
      · exfalso; apply h4ab; obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩
    have hchar : (chiNeg3.changeLevel h3).toUnitHom * ((chiNeg4.changeLevel h4).toUnitHom ^
          ((a - 1) / 2) * (chiNeg4.changeLevel h4).toUnitHom ^ ((b - 1) / 2)) =
        ((chiNeg3.changeLevel (by decide : 3 ∣ 12)).changeLevel h12).toUnitHom := by
      rw [← pow_add, chiNeg4_changeLevel_pow_toUnitHom _ _,
        ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
        mul_one, ← DirichletCharacter.changeLevel_trans]
    rwa [hchar] at hmem

/-- Modular form `φ(z)^a φ(3z)^b` on `Γ₁(12)` of weight `(a + b) / 2` for even `a + b`. -/
noncomputable def phiModForm (a b : ℕ) (hab : Even (a + b)) :
    ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  if ha : Even a then
    ((P1Form.pow (a / 2)).mul (P3Form.pow (b / 2))).mcast (even_add_weight_eq ha hab)
  else
    (P13Form.mul ((P1Form.pow ((a - 1) / 2)).mul (P3Form.pow ((b - 1) / 2)))).mcast
      (odd_add_weight_eq ha hab)

/-- Pointwise evaluation `phiModForm a b hab z = φ(z)^a φ(3z)^b`. -/
theorem phiModForm_apply (a b : ℕ) (hab : Even (a + b)) (z : ℍ) :
    phiModForm a b hab z =
      phi z ^ a * phi ⟨3 * (z : ℂ), by simp [z.im_pos]⟩ ^ b := by
  rw [phiModForm]
  exact general_modForm_apply (P1Form_apply z) (P3Form_apply z) (P13Form_apply z) a b hab

/-- Nebentypus membership of `phiModForm a b hab` matching `(2.5)`. -/
theorem phiModForm_mem_modFormCharSpace (a b : ℕ) (hab : Even (a + b)) :
    phiModForm a b hab ∈
      TauCeti.modFormCharSpace ((a + b : ℤ) / 2) (targetChar12 a b).toUnitHom := by
  have h := general_modForm_mem_modFormCharSpace (by decide : 3 ∣ 12) (by decide : 4 ∣ 12)
    (dvd_refl 12) P1Form_mem_modFormCharSpace P3Form_mem_modFormCharSpace
    P13Form_mem_modFormCharSpace a b hab
  rw [DirichletCharacter.changeLevel_self] at h
  exact h

/-- Modular form `Ψ₈(z)^a Ψ₈(3z)^b` on `Γ₁(48)` of weight `(a + b) / 2` for even `a + b`. -/
noncomputable def psi8ModForm (a b : ℕ) (hab : Even (a + b)) :
    ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  if ha : Even a then
    ((B1Form.pow (a / 2)).mul (B3Form.pow (b / 2))).mcast (even_add_weight_eq ha hab)
  else
    (B13Form.mul ((B1Form.pow ((a - 1) / 2)).mul (B3Form.pow ((b - 1) / 2)))).mcast
      (odd_add_weight_eq ha hab)

/-- Pointwise evaluation `psi8ModForm a b hab z = Ψ₈(z)^a Ψ₈(3z)^b`. -/
theorem psi8ModForm_apply (a b : ℕ) (hab : Even (a + b)) (z : ℍ) :
    psi8ModForm a b hab z =
      psi8 z ^ a * psi8 ⟨3 * (z : ℂ), by simp [z.im_pos]⟩ ^ b := by
  rw [psi8ModForm]
  exact general_modForm_apply (B1Form_apply z) (B3Form_apply z) (B13Form_apply z) a b hab

/-- Nebentypus membership of `psi8ModForm a b hab` matching `(2.4)`. -/
theorem psi8ModForm_mem_modFormCharSpace (a b : ℕ) (hab : Even (a + b)) :
    psi8ModForm a b hab ∈
      TauCeti.modFormCharSpace ((a + b : ℤ) / 2) (targetChar48 a b).toUnitHom := by
  have h := general_modForm_mem_modFormCharSpace (by decide : 3 ∣ 48) (by decide : 4 ∣ 48)
    (by decide : 12 ∣ 48) B1Form_mem_modFormCharSpace B3Form_mem_modFormCharSpace
    B13Form_mem_modFormCharSpace a b hab
  rwa [← targetChar48_eq_changeLevel] at h

/-! ### `q`-expansions of `phiModForm` and `psi8ModForm` -/

private lemma summable_theta_term (z : ℍ) :
    Summable fun m : ℤ ↦ cexp (2 * π * I * (m : ℂ) ^ 2 * z) := by
  have h : (fun m : ℤ ↦ cexp (2 * π * I * (m : ℂ) ^ 2 * z)) =
      fun m : ℤ ↦ jacobiTheta₂_term m 0 (2 * (z : ℂ)) := by
    ext m
    rw [jacobiTheta₂_term]
    congr 1
    ring
  rw [h, summable_jacobiTheta₂_term_iff]
  simp [z.im_pos]

private lemma odd_two_mul_add_one (q : ℤ) : Odd (2 * q + 1) :=
  ⟨q, rfl⟩

private lemma hasSum_odd_theta_term (z : ℍ) :
    HasSum (fun t : {x : ℤ // Odd x} ↦ cexp (2 * π * I * (t.1 : ℂ) ^ 2 * z)) (2 * psi8 z) := by
  let e : ℤ ≃ {x : ℤ // Odd x} :=
    { toFun := fun q ↦ ⟨2 * q + 1, odd_two_mul_add_one q⟩
      invFun := fun x ↦ (x.1 - 1) / 2
      left_inv := fun q ↦ by
        dsimp only
        rw [show 2 * q + 1 - 1 = 2 * q by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        dsimp only
        obtain ⟨k, rfl⟩ := hx
        rw [show 2 * k + 1 - 1 = 2 * k by ring, Int.mul_ediv_cancel_left _ two_ne_zero]) }
  rw [← e.hasSum_iff]
  let g : ℤ → ℂ := fun q ↦ cexp (2 * π * I * (2 * (q : ℂ) + 1) ^ 2 * z)
  have hsum : Summable g := by
    have hinj : Function.Injective (fun q : ℤ ↦ 2 * q + 1) := fun a b hab ↦ by
      dsimp only at hab; linarith
    exact ((summable_theta_term z).comp_injective hinj).congr fun q ↦ by
      simp only [Function.comp_apply, g]; push_cast; rfl
  have hpos : HasSum (fun m : ℕ ↦ g m) (psi8 z) := by
    have hm : (fun m : ℕ ↦ g m) = fun m : ℕ ↦ cexp (2 * π * I * (2 * (m : ℂ) + 1) ^ 2 * z) := by
      ext m; simp [g]
    rw [hm, psi8_eq_tsum]
    exact (hsum.comp_injective Nat.cast_injective).hasSum
  have hneg : HasSum (fun m : ℕ ↦ g (-(m + 1 : ℕ))) (psi8 z) := by
    refine hpos.congr_fun fun m ↦ ?_
    simp only [g]
    congr 1
    push_cast
    ring
  rw [two_mul (psi8 z)]
  refine (hpos.of_nat_of_neg_add_one hneg).congr_fun fun q ↦ ?_
  simp only [g, e, Equiv.coe_fn_mk, Function.comp_apply]
  push_cast
  rfl

private lemma hasSum_fin_prod {P : ℤ → Prop} (z : ℍ) (S : ℂ)
    (hz : HasSum (fun t : {x : ℤ // P x} ↦ cexp (2 * π * I * (t.1 : ℂ) ^ 2 * z)) S) :
    ∀ n : ℕ,
      HasSum (fun x : Fin n → {t : ℤ // P t} ↦
        ∏ i : Fin n, cexp (2 * π * I * ((x i).1 : ℂ) ^ 2 * z)) (S ^ n) := by
  intro n
  induction n with
  | zero =>
    simp [pow_zero]
  | succ n ih =>
    have hnorm1 : Summable fun t : {x : ℤ // P x} ↦
        ‖cexp (2 * π * I * (t.1 : ℂ) ^ 2 * z)‖ := hz.summable.norm
    have hnorm2 : Summable fun x : Fin n → {t : ℤ // P t} ↦
        ‖∏ i : Fin n, cexp (2 * π * I * ((x i).1 : ℂ) ^ 2 * z)‖ := ih.summable.norm
    have hprod := summable_mul_of_summable_norm hnorm1 hnorm2
    have hmul : HasSum (fun p : {x : ℤ // P x} × (Fin n → {t : ℤ // P t}) ↦
        cexp (2 * π * I * (p.1.1 : ℂ) ^ 2 * z) *
          ∏ i : Fin n, cexp (2 * π * I * ((p.2 i).1 : ℂ) ^ 2 * z)) (S * S ^ n) :=
      hz.mul ih hprod
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ {t : ℤ // P t})).symm.hasSum_iff] at hmul
    rw [pow_succ']
    refine hmul.congr_fun fun x ↦ ?_
    simp [Fin.prod_univ_succ, Fin.tail]

private lemma sum_mul_three_ident {R : Type*} [CommSemiring R] {α β : Type*}
    (s : Finset α) (t : Finset β) (f : α → R) (g : β → R) (c z : R) :
    (∑ i ∈ s, c * f i * z) + (∑ j ∈ t, c * g j * (3 * z)) =
      (∑ i ∈ s, f i + 3 * ∑ j ∈ t, g j) * (c * z) := by
  have h1 : ∑ i ∈ s, c * f i * z = (∑ i ∈ s, f i) * (c * z) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ j ∈ t, c * g j * (3 * z) = (3 * ∑ j ∈ t, g j) * (c * z) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, add_mul]

private lemma tsum_const_complex (α : Type*) (x : ℂ) :
    (∑' _ : α, x) = (Nat.card α : ℂ) • x := by
  rw [tsum_const, nsmul_eq_mul, smul_eq_mul]

private def qPair {P : ℤ → Prop} {a b : ℕ}
    (p : (Fin a → {t : ℤ // P t}) × (Fin b → {t : ℤ // P t})) : ℕ :=
  Int.natAbs (∑ i, (p.1 i).1 ^ 2 + 3 * ∑ j, (p.2 j).1 ^ 2)

private lemma qPair_cast {P : ℤ → Prop} {a b : ℕ}
    (p : (Fin a → {t : ℤ // P t}) × (Fin b → {t : ℤ // P t})) :
    (qPair p : ℤ) = ∑ i, (p.1 i).1 ^ 2 + 3 * ∑ j, (p.2 j).1 ^ 2 := by
  refine Int.natAbs_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma card_q_fiber_eq {P : ℤ → Prop} (a b m : ℕ) :
    Nat.card (qPair (P := P) (a := a) (b := b) ⁻¹' {m}) =
      Nat.card { p : (Fin a → ℤ) × (Fin b → ℤ) //
        (∀ i, P (p.1 i)) ∧ (∀ j, P (p.2 j)) ∧
          ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (m : ℤ) } := by
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨(fun i ↦ (p.1.1 i).1, fun j ↦ (p.1.2 j).1),
        fun i ↦ (p.1.1 i).2, fun j ↦ (p.1.2 j).2, ?_⟩
      invFun := fun r ↦ ⟨(fun i ↦ ⟨r.1.1 i, r.2.1 i⟩, fun j ↦ ⟨r.1.2 j, r.2.2.1 j⟩), ?_⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext
        (funext fun _ ↦ Subtype.ext rfl) (funext fun _ ↦ Subtype.ext rfl))
      right_inv := fun _ ↦ Subtype.ext (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)) }
  · have hp : qPair p.1 = m := p.2
    rw [← qPair_cast p.1, hp]
  · change Int.natAbs (∑ i, r.1.1 i ^ 2 + 3 * ∑ j, r.1.2 j ^ 2) = m
    rw [r.2.2.2, Int.natAbs_natCast]

private lemma prod_cexp_eq_qParam_pow {P : ℤ → Prop} {a b : ℕ} (z z3 : ℍ)
    (hz3 : (z3 : ℂ) = 3 * (z : ℂ))
    (p : (Fin a → {t : ℤ // P t}) × (Fin b → {t : ℤ // P t})) :
    (∏ i, cexp (2 * π * I * ((p.1 i).1 : ℂ) ^ 2 * z)) *
      (∏ j, cexp (2 * π * I * ((p.2 j).1 : ℂ) ^ 2 * (z3 : ℂ))) =
      Function.Periodic.qParam 1 (z : ℂ) ^ qPair p := by
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, Function.Periodic.qParam,
    Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  refine congrArg Complex.exp ?_
  have hqC : ((qPair p : ℕ) : ℂ) = ∑ i : Fin a, ((p.1 i).1 : ℂ) ^ 2 +
      3 * ∑ j : Fin b, ((p.2 j).1 : ℂ) ^ 2 := by
    have h := congrArg (Int.cast : ℤ → ℂ) (qPair_cast p)
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
      Int.cast_pow] using h
  rw [hqC, hz3, sum_mul_three_ident]

private lemma hasSum_mul_of_norm {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ} {s t : ℂ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (s * t) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

private lemma hasSum_fiber_const {α : Type*} (f : α → ℂ) (q : α → ℕ) (x : ℕ → ℂ) (S : ℂ)
    (hf : HasSum f S) (hq : ∀ a : α, f a = x (q a)) :
    HasSum (fun m : ℕ ↦ (Nat.card (q ⁻¹' {m}) : ℂ) • x m) S := by
  refine ((hf.congr_fun fun a ↦ (hq a).symm).tsum_fiberwise q).congr_fun fun m ↦ ?_
  symm
  rw [tsum_congr fun p : q ⁻¹' {m} ↦ congrArg x p.2, tsum_const_complex]

private lemma hasSum_power_pair_fiber {P : ℤ → Prop} (a b : ℕ) (z z3 : ℍ)
    (hz3 : (z3 : ℂ) = 3 * (z : ℂ)) (S₁ S₂ : ℂ)
    (hz1 : HasSum (fun t : {x : ℤ // P x} ↦ cexp (2 * π * I * (t.1 : ℂ) ^ 2 * z)) S₁)
    (hz2 : HasSum (fun t : {x : ℤ // P x} ↦ cexp (2 * π * I * (t.1 : ℂ) ^ 2 * (z3 : ℂ))) S₂) :
    HasSum (fun m : ℕ ↦
      (Nat.card { p : (Fin a → ℤ) × (Fin b → ℤ) //
        (∀ i, P (p.1 i)) ∧ (∀ j, P (p.2 j)) ∧
          ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (m : ℤ) } : ℂ) •
        Function.Periodic.qParam 1 (z : ℂ) ^ m) (S₁ ^ a * S₂ ^ b) := by
  have hprod := hasSum_mul_of_norm (hasSum_fin_prod z S₁ hz1 a) (hasSum_fin_prod z3 S₂ hz2 b)
  have hfib := hasSum_fiber_const _ qPair (fun m ↦ Function.Periodic.qParam 1 (z : ℂ) ^ m) _
    hprod (prod_cexp_eq_qParam_pow z z3 hz3)
  exact hfib.congr_fun fun m ↦ by rw [card_q_fiber_eq a b m]

/-- The `m`-th `q`-expansion coefficient of `phiModForm a b hab` is `N(a, b; m)`. -/
theorem qExpansion_phiModForm_coeff (a b : ℕ) (hab : Even (a + b)) (m : ℕ) :
    (qExpansion 1 (phiModForm a b hab)).coeff m = (N a b m : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (f := phiModForm a b hab)
    (c := fun m ↦ (N a b m : ℂ)) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 12) (fun z ↦ ?_) m
  let z3 : ℍ := ⟨3 * (z : ℂ), by simp [z.im_pos]⟩
  let e : ℤ ≃ {x : ℤ // True} := ⟨fun x ↦ ⟨x, trivial⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h1 : HasSum (fun t : {x : ℤ // True} ↦ cexp (2 * π * I * (t.1 : ℂ) ^ 2 * z))
      (phi z) := by
    rw [phi_def, ← e.hasSum_iff]
    exact (summable_theta_term z).hasSum
  have h2 : HasSum (fun t : {x : ℤ // True} ↦
      cexp (2 * π * I * (t.1 : ℂ) ^ 2 * (z3 : ℂ)))
      (phi z3) := by
    rw [phi_def, ← e.hasSum_iff]
    exact (summable_theta_term z3).hasSum
  have hs := hasSum_power_pair_fiber a b z z3 rfl _ _ h1 h2
  rw [← phiModForm_apply a b hab z] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hcard : Nat.card { p : (Fin a → ℤ) × (Fin b → ℤ) //
      (∀ _ : Fin a, True) ∧ (∀ _ : Fin b, True) ∧ ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) } =
      N a b n := by
    rw [N_def]
    exact Nat.card_congr
      { toFun := fun p ↦ ⟨p.1, p.2.2.2⟩
        invFun := fun q ↦ ⟨q.1, fun _ ↦ trivial, fun _ ↦ trivial, q.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  rw [hcard]

/-- The `m`-th `q`-expansion coefficient of `2^{a+b} Ψ₈(z)^a Ψ₈(3z)^b` is `N*(a, b; m)`. -/
theorem qExpansion_psi8ModForm_coeff (a b : ℕ) (hab : Even (a + b)) (m : ℕ) :
    (2 : ℂ) ^ (a + b) * (qExpansion 1 (psi8ModForm a b hab)).coeff m = (NStar a b m : ℂ) := by
  let F : ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
    (2 : ℂ) ^ (a + b) • psi8ModForm a b hab
  have hq : (qExpansion 1 F).coeff m =
      (2 : ℂ) ^ (a + b) * (qExpansion 1 (psi8ModForm a b hab)).coeff m := by
    rw [← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map 48),
      show F = (2 : ℂ) ^ (a + b) • psi8ModForm a b hab from rfl, map_smul,
      TauCeti.ModularForm.qExpansionLinearMap_apply, PowerSeries.coeff_smul, smul_eq_mul]
  rw [← hq]
  symm
  refine ModularFormClass.qExpansion_coeff_unique (f := F) (c := fun m ↦ (NStar a b m : ℂ)) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 48) (fun z ↦ ?_) m
  let z3 : ℍ := ⟨3 * (z : ℂ), by simp [z.im_pos]⟩
  have hs := hasSum_power_pair_fiber a b z z3 rfl _ _
    (hasSum_odd_theta_term z) (hasSum_odd_theta_term z3)
  have hval : (2 * psi8 z) ^ a * (2 * psi8 z3) ^ b = F z := by
    change _ = ((2 : ℂ) ^ (a + b) • psi8ModForm a b hab) z
    rw [smul_apply, smul_eq_mul, psi8ModForm_apply, mul_pow, mul_pow, pow_add]
    ring
  rw [hval] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [← NStar_def]

private lemma NStar_eq_zero_of_not_modEq {a b m : ℕ} (hm : ¬ m ≡ a + 3 * b [MOD 8]) :
    NStar a b m = 0 := by
  rw [NStar_def]
  have hempty : IsEmpty { p : (Fin a → ℤ) × (Fin b → ℤ) //
      (∀ i, Odd (p.1 i)) ∧ (∀ j, Odd (p.2 j)) ∧
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (m : ℤ) } := by
    refine ⟨fun p ↦ hm ?_⟩
    have hsq_mod (x : ℤ) (hx : Odd x) : (x ^ 2 : ZMod 8) = 1 := by
      obtain ⟨k, rfl⟩ := hx
      have hev : (8 : ℤ) ∣ 4 * k * (k + 1) := by
        rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (2 * t + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
      have h0 : ((4 * k * (k + 1) : ℤ) : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hev
      rw [show ((2 * k + 1 : ℤ) : ZMod 8) ^ 2 = ((4 * k * (k + 1) + 1 : ℤ) : ZMod 8) by
        push_cast; ring, Int.cast_add, h0, zero_add, Int.cast_one]
    have hsum := congrArg (Int.cast : ℤ → ZMod 8) p.2.2.2
    push_cast at hsum
    have h1 : (∑ i : Fin a, (p.1.1 i : ZMod 8) ^ 2) = (a : ZMod 8) := by
      simp [Finset.sum_congr rfl fun i _ ↦ hsq_mod _ (p.2.1 i)]
    have h2 : (∑ j : Fin b, (p.1.2 j : ZMod 8) ^ 2) = (b : ZMod 8) := by
      simp [Finset.sum_congr rfl fun j _ ↦ hsq_mod _ (p.2.2.1 j)]
    rw [h1, h2] at hsum
    exact (ZMod.natCast_eq_natCast_iff m (a + 3 * b) 8).mp (by push_cast; exact hsum.symm)
  exact Nat.card_of_isEmpty

private lemma NStar_eq_zero_of_lt {a b m : ℕ} (hm : m < a + 3 * b) : NStar a b m = 0 := by
  rw [NStar_def]
  have hempty : IsEmpty { p : (Fin a → ℤ) × (Fin b → ℤ) //
      (∀ i, Odd (p.1 i)) ∧ (∀ j, Odd (p.2 j)) ∧
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (m : ℤ) } := by
    refine ⟨fun p ↦ ?_⟩
    have h1 : (a : ℤ) ≤ ∑ i : Fin a, p.1.1 i ^ 2 := by
      calc (a : ℤ) = ∑ _ : Fin a, (1 : ℤ) := by simp
        _ ≤ ∑ i : Fin a, p.1.1 i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi : p.1.1 i ≠ 0 := by obtain ⟨k, hk⟩ := p.2.1 i; omega
            have hpos : 0 < p.1.1 i ^ 2 := sq_pos_of_ne_zero hi
            omega
    have h2 : (b : ℤ) ≤ ∑ j : Fin b, p.1.2 j ^ 2 := by
      calc (b : ℤ) = ∑ _ : Fin b, (1 : ℤ) := by simp
        _ ≤ ∑ j : Fin b, p.1.2 j ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hj : p.1.2 j ≠ 0 := by obtain ⟨k, hk⟩ := p.2.2.1 j; omega
            have hpos : 0 < p.1.2 j ^ 2 := sq_pos_of_ne_zero hj
            omega
    have hsum := p.2.2.2
    omega
  exact Nat.card_of_isEmpty

/-- Vanishing of the `m`-th `q`-expansion coefficient of `psi8ModForm a b hab` outside
`m ≡ a + 3b (mod 8)`. -/
theorem qExpansion_psi8ModForm_coeff_eq_zero_of_not_modEq {a b m : ℕ} (hab : Even (a + b))
    (hm : ¬ m ≡ a + 3 * b [MOD 8]) :
    (qExpansion 1 (psi8ModForm a b hab)).coeff m = 0 := by
  have h := qExpansion_psi8ModForm_coeff a b hab m
  rw [NStar_eq_zero_of_not_modEq hm, Nat.cast_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ two_ne_zero)

/-- `q`-expansion coefficient of `2^{a+b} Ψ₈(z)^a Ψ₈(3z)^b` at `m = 8n + a + 3b`. -/
theorem qExpansion_psi8ModForm_coeff_eight_mul_add (a b : ℕ) (hab : Even (a + b)) (n : ℕ) :
    (2 : ℂ) ^ (a + b) * (qExpansion 1 (psi8ModForm a b hab)).coeff (8 * n + a + 3 * b) =
      (NStar a b (8 * n + a + 3 * b) : ℂ) :=
  qExpansion_psi8ModForm_coeff a b hab (8 * n + a + 3 * b)

/-! ### Additive `ZMod 8` twist and Proposition 1.3 (`gen`) -/

private lemma zmod8_sq_eq_one_of_isUnit {x : ZMod 8} (hx : IsUnit x) : x ^ 2 = 1 := by
  have h : ∀ u : (ZMod 8)ˣ, (u : ZMod 8) ^ 2 = 1 := by decide
  rw [← hx.unit_spec]
  exact h hx.unit

/-- Twisting by ANY function `Φ : ZMod 8 → ℂ` preserves the nebentypus character `χ` (pulled
back to level `L`), because `d² = 1` for every unit `d ∈ (ZMod 8)ˣ`. This repairs the
multiplicative-character proof step at `main.tex:1010` via additive Fourier inversion. -/
theorem twist_modFormCharSpace_zmod8 {N L : ℕ} {k : ℤ} (Φ : ZMod 8 → ℂ)
    (hNL : N * 8 ∣ L) (hML : 8 * 8 ∣ L) {χ : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ TauCeti.modFormCharSpace k χ) :
    ModularForm.twist Φ hNL hML f ∈
      TauCeti.modFormCharSpace k (χ.comp (ZMod.unitsMap (dvd_of_mul_right_dvd hNL))) := by
  rw [TauCeti.mem_modFormCharSpace_iff_nebentypus] at hf ⊢
  intro g
  have hNL' : N ∣ L := dvd_of_mul_right_dvd hNL
  have hML' : 8 ∣ L := dvd_of_mul_left_dvd hML
  have hg8 : (g : SL(2, ℤ)) ∈ Gamma0 8 := Gamma0_le_Gamma0_of_dvd hML' g.2
  have hunit8 : IsUnit (((g : SL(2, ℤ)) 1 1 : ℤ) : ZMod 8) :=
    IsUnit.of_mul_eq_one_right _ (intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 hg8)
  have hsq8 : (((g : SL(2, ℤ)) 1 1 : ℤ) : ZMod 8) ^ 2 = 1 := zmod8_sq_eq_one_of_isUnit hunit8
  have hsmul (c : ℂ) (F : ℍ → ℂ) :
      (c • F) ∣[k] mapGL ℝ (g : SL(2, ℤ)) = c • F ∣[k] mapGL ℝ (g : SL(2, ℤ)) :=
    ModularForm.SL_smul_slash k g F c
  have hcoe : ⇑(ModularForm.twist Φ hNL hML f) = (8 : ℂ)⁻¹ • ∑ a : ZMod 8,
      ZMod.dft Φ a • (⇑f ∣[k] Matrix.GeneralLinearGroup.upperRightHom ((a.val : ℝ) / 8)) := by
    ext τ
    simp only [ModularForm.twist_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      TauCeti.ModularForm.slash_upperRightHom_apply]
    norm_num
  rw [hcoe, hsmul, SlashAction.sum_slash]
  have hterm (a : ZMod 8) :
      (ZMod.dft Φ a • (⇑f ∣[k] Matrix.GeneralLinearGroup.upperRightHom ((a.val : ℝ) / 8))) ∣[k]
          mapGL ℝ (g : SL(2, ℤ)) =
        (χ (ZMod.unitsMap hNL' ((Gamma0Map L).toHomUnits g)) : ℂ) •
          (ZMod.dft Φ a •
            (⇑f ∣[k] Matrix.GeneralLinearGroup.upperRightHom ((a.val : ℝ) / 8))) := by
    obtain ⟨c, hc, hNc⟩ := CongruenceSubgroup.exists_eq_mul_mul_of_mem_Gamma0 hNL hML g.2
    obtain ⟨γ', -, hC', hD', heq⟩ :=
      TauCeti.exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom (M := 8)
        (g : SL(2, ℤ)) (a := a.val) (a' := a.val) hc (by simp [hsq8])
    simp only [Int.cast_natCast, Nat.cast_ofNat] at heq
    have hγ' : γ' ∈ Gamma0 N := by
      rw [Gamma0_mem, hC']
      simpa using congrArg (ZMod.castHom hNL' (ZMod N)) (Gamma0_mem.mp g.2)
    have hD_mod : ((γ' 1 1 : ℤ) : ZMod N) = ZMod.cast (((g : SL(2, ℤ)) 1 1 : ℤ) : ZMod L) := by
      rw [hD', ZMod.cast_intCast hNL', Int.cast_sub]
      have hN0 : (((a.val : ℤ) * (8 : ℕ) * c : ℤ) : ZMod N) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
          (by simpa only [Nat.cast_ofNat, mul_assoc] using hNc.mul_left (a.val : ℤ))
      rw [hN0, sub_zero]
    have hχ : (Gamma0Map N).toHomUnits ⟨γ', hγ'⟩ =
        ZMod.unitsMap hNL' ((Gamma0Map L).toHomUnits g) := by
      ext
      simpa only [MonoidHom.coe_toHomUnits, Gamma0Map_apply, ZMod.unitsMap_val] using hD_mod
    rw [hsmul, ← SlashAction.slash_mul, heq, SlashAction.slash_mul, hf ⟨γ', hγ'⟩, hχ]
    ext τ
    simp only [Pi.smul_apply, smul_eq_mul, TauCeti.ModularForm.slash_upperRightHom_apply]
    ring
  simp_rw [hterm, ← Finset.smul_sum, smul_comm (8 : ℂ)⁻¹]
  rw [← hcoe]
  rfl

/-- Additive indicator on `ZMod 8` selecting the residue class `r (mod 8)`. -/
def indicatorMod8 (r : ℕ) : ZMod 8 → ℂ :=
  fun m ↦ if m = (r : ZMod 8) then 1 else 0

@[simp]
theorem indicatorMod8_natCast (r m : ℕ) :
    indicatorMod8 r (m : ZMod 8) = if m ≡ r [MOD 8] then 1 else 0 := by
  simp only [indicatorMod8, ZMod.natCast_eq_natCast_iff]

/-- The generating modular form `f_{N^*}(z) = ∑_{n=0}^∞ N*(a, b; 8n+a+3b) q^{8n+a+3b}` on
`Γ₁(48)` of weight `(a + b) / 2`. -/
noncomputable def fNStarModForm (a b : ℕ) (hab : Even (a + b)) :
    ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  (2 : ℂ) ^ (a + b) • psi8ModForm a b hab

/-- Unfolding lemma for `fNStarModForm`. -/
theorem fNStarModForm_def (a b : ℕ) (hab : Even (a + b)) :
    fNStarModForm a b hab = (2 : ℂ) ^ (a + b) • psi8ModForm a b hab := by
  rw [fNStarModForm]

/-- Nebentypus membership of `fNStarModForm`. -/
theorem fNStarModForm_mem_modFormCharSpace (a b : ℕ) (hab : Even (a + b)) :
    fNStarModForm a b hab ∈
      TauCeti.modFormCharSpace ((a + b : ℤ) / 2) (targetChar48 a b).toUnitHom :=
  Submodule.smul_mem _ _ (psi8ModForm_mem_modFormCharSpace a b hab)

/-- `q`-expansion coefficient of `fNStarModForm` at every `m : ℕ`. -/
theorem qExpansion_fNStarModForm_coeff (a b : ℕ) (hab : Even (a + b)) (m : ℕ) :
    (qExpansion 1 (fNStarModForm a b hab)).coeff m =
      if m ≡ a + 3 * b [MOD 8] then (NStar a b m : ℂ) else 0 := by
  rw [← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 48), fNStarModForm_def, map_smul,
    TauCeti.ModularForm.qExpansionLinearMap_apply]
  simp only [PowerSeries.coeff_smul, smul_eq_mul, qExpansion_psi8ModForm_coeff a b hab m]
  split_ifs with hm
  · rfl
  · rw [NStar_eq_zero_of_not_modEq hm, Nat.cast_zero]

/-- The generating modular form `f_N(z) = ∑_{m ≡ a + 3b (mod 8)} N(a, b; m) q^m` on `Γ₁(768)`
of weight `(a + b) / 2`. -/
noncomputable def fNModForm (a b : ℕ) (hab : Even (a + b)) :
    ModularForm ((Gamma1 768).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  ModularForm.twist (indicatorMod8 (a + 3 * b))
    (by decide : 12 * 8 ∣ 768) (by decide : 8 * 8 ∣ 768) (phiModForm a b hab)

/-- Unfolding lemma for `fNModForm`. -/
theorem fNModForm_def (a b : ℕ) (hab : Even (a + b)) :
    fNModForm a b hab = ModularForm.twist (indicatorMod8 (a + 3 * b))
      (by decide : 12 * 8 ∣ 768) (by decide : 8 * 8 ∣ 768) (phiModForm a b hab) := by
  rw [fNModForm]

/-- Nebentypus membership of `fNModForm`. -/
theorem fNModForm_mem_modFormCharSpace (a b : ℕ) (hab : Even (a + b)) :
    fNModForm a b hab ∈ TauCeti.modFormCharSpace ((a + b : ℤ) / 2)
      ((targetChar12 a b).changeLevel (by decide : 12 ∣ 768)).toUnitHom := by
  have h := twist_modFormCharSpace_zmod8 (indicatorMod8 (a + 3 * b))
    (by decide : 12 * 8 ∣ 768) (by decide : 8 * 8 ∣ 768)
    (phiModForm_mem_modFormCharSpace a b hab)
  rwa [← DirichletCharacter.changeLevel_toUnitHom] at h

/-- `q`-expansion coefficient of `fNModForm` at every `m : ℕ`. -/
theorem qExpansion_fNModForm_coeff (a b : ℕ) (hab : Even (a + b)) (m : ℕ) :
    (qExpansion 1 (fNModForm a b hab)).coeff m =
      if m ≡ a + 3 * b [MOD 8] then (N a b m : ℂ) else 0 := by
  rw [fNModForm_def, ModularForm.qExpansion_twist_coeff, qExpansion_phiModForm_coeff a b hab m,
    indicatorMod8_natCast]
  split_ifs <;> simp

/-- The generating modular form `f_{\widetilde{N}}(z)` on `Γ₁(3072)` of weight `(a + b) / 2`. -/
noncomputable def fNTildeModForm (a b : ℕ) (hab : Even (a + b)) :
    ModularForm ((Gamma1 3072).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  ModularForm.twist (indicatorMod8 (a + 3 * b))
    (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072)
    ((phiModForm a b hab).restrict
        (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)) -
      TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
        (phiModForm a b hab))

/-- Unfolding lemma for `fNTildeModForm`. -/
theorem fNTildeModForm_def (a b : ℕ) (hab : Even (a + b)) :
    fNTildeModForm a b hab = ModularForm.twist (indicatorMod8 (a + 3 * b))
      (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072)
      ((phiModForm a b hab).restrict
          (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)) -
        TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
          (phiModForm a b hab)) := by
  rw [fNTildeModForm]

/-- Nebentypus membership of `fNTildeModForm`. -/
theorem fNTildeModForm_mem_modFormCharSpace (a b : ℕ) (hab : Even (a + b)) :
    fNTildeModForm a b hab ∈ TauCeti.modFormCharSpace ((a + b : ℤ) / 2)
      ((targetChar12 a b).changeLevel (by decide : 12 ∣ 3072)).toUnitHom := by
  have h1 := TauCeti.ModularForm.restrict_mem_modFormCharSpace (targetChar12 a b).toUnitHom
    (by decide : 12 ∣ 48) (phiModForm_mem_modFormCharSpace a b hab)
  have h2 := TauCeti.ModularForm.levelRaise_mem_modFormCharSpace_of_dvd (by decide : 4 * 12 ∣ 48)
    (targetChar12 a b).toUnitHom (phiModForm_mem_modFormCharSpace a b hab)
  have hdiff : ((phiModForm a b hab).restrict
        (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)) -
      TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
        (phiModForm a b hab)) ∈
      TauCeti.modFormCharSpace ((a + b : ℤ) / 2)
        ((targetChar12 a b).toUnitHom.comp (ZMod.unitsMap (by decide : 12 ∣ 48))) :=
    Submodule.sub_mem _ h1 h2
  have h := twist_modFormCharSpace_zmod8 (indicatorMod8 (a + 3 * b))
    (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072) hdiff
  rw [MonoidHom.comp_assoc, ZMod.unitsMap_comp, ← DirichletCharacter.changeLevel_toUnitHom] at h
  exact h

/-- `q`-expansion coefficient of `fNTildeModForm` at every `m : ℕ`. -/
theorem qExpansion_fNTildeModForm_coeff (a b : ℕ) (hab : Even (a + b)) (m : ℕ) :
    (qExpansion 1 (fNTildeModForm a b hab)).coeff m =
      if m ≡ a + 3 * b [MOD 8] then (NTilde a b m : ℂ) else 0 := by
  rw [fNTildeModForm_def, ModularForm.qExpansion_twist_coeff,
    ← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map 48), map_sub,
    TauCeti.ModularForm.qExpansionLinearMap_apply,
    TauCeti.ModularForm.qExpansionLinearMap_apply, map_sub (PowerSeries.coeff m),
    indicatorMod8_natCast]
  have hres : (qExpansion 1 ⇑((phiModForm a b hab).restrict
      (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)))).coeff m =
      (N a b m : ℂ) := by
    rw [ModularForm.coe_restrict]
    exact qExpansion_phiModForm_coeff a b hab m
  have hlev : (qExpansion 1 ⇑(TauCeti.ModularForm.levelRaise 4
      (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4) (phiModForm a b hab))).coeff m =
      if 4 ∣ m then (N a b (m / 4) : ℂ) else 0 := by
    rw [TauCeti.ModularForm.qExpansion_levelRaise_coeff_Gamma1,
      qExpansion_phiModForm_coeff a b hab (m / 4)]
  have hsub : (NTilde a b m : ℂ) =
      (N a b m : ℂ) - if 4 ∣ m then (N a b (m / 4) : ℂ) else 0 := by
    rw [NTilde_eq_sub]
    split_ifs with h4
    · rw [Nat.cast_sub (N_div_four_le a b h4)]
    · simp
  rw [hres, hlev, ← hsub]
  split_ifs <;> simp

private lemma hasSum_progression_of_qExpansion_modEq {N : ℕ} {k : ℤ}
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (c : ℕ → ℂ) (r : ℕ)
    (hf : ∀ m : ℕ, (qExpansion 1 f).coeff m = if m ≡ r [MOD 8] then c m else 0) (z : ℍ) :
    HasSum (fun n : ℕ ↦ c (8 * n + r) * Function.Periodic.qParam 1 (z : ℂ) ^ (8 * n + r))
      (f z - ∑ m ∈ (Finset.range r).filter (fun m ↦ m ≡ r [MOD 8]),
        c m * Function.Periodic.qParam 1 (z : ℂ) ^ m) := by
  have : Fact (IsCusp OnePoint.infty ((Gamma1 N).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)⟩
  have hsum := ModularForm.hasSum_qExpansion f one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) z
  have hshift := (hasSum_nat_add_iff' r).mpr hsum
  have hfin : ∑ m ∈ Finset.range r, (qExpansion 1 f).coeff m *
        Function.Periodic.qParam 1 (z : ℂ) ^ m =
      ∑ m ∈ (Finset.range r).filter (fun m ↦ m ≡ r [MOD 8]),
        c m * Function.Periodic.qParam 1 (z : ℂ) ^ m := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hf m]
    split_ifs <;> simp
  rw [hfin] at hshift
  have hinj := ((Function.Injective.hasSum_iff (mul_right_injective₀ (by decide : 8 ≠ 0)) ?_).mpr
    hshift)
  · refine hinj.congr_fun fun n ↦ ?_
    have hmod : (8 * n + r) ≡ r [MOD 8] :=
      ((Nat.modEq_iff_dvd' (by omega : r ≤ 8 * n + r)).mpr ⟨n, by omega⟩).symm
    simp only [Function.comp_apply, hf (8 * n + r), ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
  · intro n hn
    have hnd : ¬ 8 ∣ n := fun ⟨j, hj⟩ ↦ hn ⟨j, hj.symm⟩
    have hnm : ¬ (n + r) ≡ r [MOD 8] := by
      intro hmod
      apply hnd
      have hd := (Nat.modEq_iff_dvd' (by omega : r ≤ n + r)).mp hmod.symm
      simpa using hd
    rw [hf (n + r), ite_eq_right_iff.mpr (fun h ↦ absurd h hnm), zero_mul]

/-- **Proposition 1.3 (i)** (`gen`, `main.tex:651-655`): for `0 < a + b` even, `f_{N^*}` is a
modular form of positive weight `(a + b) / 2`, level `48`, and character `targetChar48 a b` whose
`q`-expansion is `∑_{n=0}^∞ N*(a, b; 8n + a + 3b) q^{8n + a + 3b}`. -/
theorem prop_gen_i {a b : ℕ} (hab_pos : 0 < a + b) (hab : Even (a + b)) :
    0 < (a + b : ℤ) / 2 ∧
      fNStarModForm a b hab ∈
        TauCeti.modFormCharSpace ((a + b : ℤ) / 2) (targetChar48 a b).toUnitHom ∧
      ∀ z : ℍ, HasSum (fun n : ℕ ↦
        (NStar a b (8 * n + a + 3 * b) : ℂ) *
          Function.Periodic.qParam 1 (z : ℂ) ^ (8 * n + a + 3 * b))
        (fNStarModForm a b hab z) := by
  have ⟨k, hk⟩ := hab
  refine ⟨by omega, fNStarModForm_mem_modFormCharSpace a b hab, fun z ↦ ?_⟩
  have h := hasSum_progression_of_qExpansion_modEq (fNStarModForm a b hab)
    (fun m ↦ (NStar a b m : ℂ)) (a + 3 * b) (qExpansion_fNStarModForm_coeff a b hab) z
  have h0 : ∑ m ∈ (Finset.range (a + 3 * b)).filter (fun m ↦ m ≡ a + 3 * b [MOD 8]),
      (NStar a b m : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hlt : m < a + 3 * b := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    rw [NStar_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  rw [h0, sub_zero] at h
  simpa only [add_assoc] using h

/-- **Proposition 1.3 (ii)** (`gen`, `main.tex:657-665`): for `0 < a + b` even, `f_N` is a
modular form of positive weight `(a + b) / 2`, level `768`, and character `targetChar12 a b`
(lifted to `768`), satisfying the tail identity `(1.14)`. -/
theorem prop_gen_ii {a b : ℕ} (hab_pos : 0 < a + b) (hab : Even (a + b)) :
    0 < (a + b : ℤ) / 2 ∧
      fNModForm a b hab ∈ TauCeti.modFormCharSpace ((a + b : ℤ) / 2)
        ((targetChar12 a b).changeLevel (by decide : 12 ∣ 768)).toUnitHom ∧
      ∀ z : ℍ, HasSum (fun n : ℕ ↦
        (N a b (8 * n + a + 3 * b) : ℂ) *
          Function.Periodic.qParam 1 (z : ℂ) ^ (8 * n + a + 3 * b))
        (fNModForm a b hab z -
          ∑ m ∈ (Finset.range (a + 3 * b)).filter (fun m ↦ m ≡ a + 3 * b [MOD 8]),
            (N a b m : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ m) := by
  have ⟨k, hk⟩ := hab
  refine ⟨by omega, fNModForm_mem_modFormCharSpace a b hab, fun z ↦ ?_⟩
  simpa only [add_assoc] using hasSum_progression_of_qExpansion_modEq (fNModForm a b hab)
    (fun m ↦ (N a b m : ℂ)) (a + 3 * b) (qExpansion_fNModForm_coeff a b hab) z

/-- **Proposition 1.3 (iii)** (`gen`, `main.tex:667`): for `0 < a + b` even, `f_{\widetilde{N}}`
is a modular form of positive weight `(a + b) / 2`, level `3072`, and character `targetChar12 a b`
(lifted to `3072`), satisfying the `\widetilde{N}` tail identity analogous to `(1.14)`. -/
theorem prop_gen_iii {a b : ℕ} (hab_pos : 0 < a + b) (hab : Even (a + b)) :
    0 < (a + b : ℤ) / 2 ∧
      fNTildeModForm a b hab ∈ TauCeti.modFormCharSpace ((a + b : ℤ) / 2)
        ((targetChar12 a b).changeLevel (by decide : 12 ∣ 3072)).toUnitHom ∧
      ∀ z : ℍ, HasSum (fun n : ℕ ↦
        (NTilde a b (8 * n + a + 3 * b) : ℂ) *
          Function.Periodic.qParam 1 (z : ℂ) ^ (8 * n + a + 3 * b))
        (fNTildeModForm a b hab z -
          ∑ m ∈ (Finset.range (a + 3 * b)).filter (fun m ↦ m ≡ a + 3 * b [MOD 8]),
            (NTilde a b m : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ m) := by
  have ⟨k, hk⟩ := hab
  refine ⟨by omega, fNTildeModForm_mem_modFormCharSpace a b hab, fun z ↦ ?_⟩
  simpa only [add_assoc] using hasSum_progression_of_qExpansion_modEq (fNTildeModForm a b hab)
    (fun m ↦ (NTilde a b m : ℂ)) (a + 3 * b) (qExpansion_fNTildeModForm_coeff a b hab) z

end Papers.arxiv_2107_00787
